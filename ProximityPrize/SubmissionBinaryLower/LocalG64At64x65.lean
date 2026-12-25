import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem cLocalG64At64x65_0:MixRules62 .psi 64 ⟨17262774,17943671,-16855596,4005504,9920880,6729994,-3190586,0,668629,50,253361,1477427,-5111687,0,459481,0,168007⟩ 293625:=by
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
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.pay.pos,h.pay.pole.1,ur,ezr,kz,z0x0,z0x1,z0x3,d0x3]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.pay.pos,h.pay.pole.1,ur,ezr,kz,z0x0,z0x1,z0x3,d0x4]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
  ·rcases mix with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.pay.pos,um,ut,erz,az,z0x0,z0x1,d0x1,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.b0,h.pay.floor,ezr,erz,z0x0,z0x1,d0x1,d1x1]
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,av,ezr,erz,z0x0,z0x1,d0x1,d1x0,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.b0,h.limit,h.pay.pole.1,un,uv,ezr,z0x0,z0x1,d0x1,d1x0,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.limit,ut,erz,z0x0,z0x1,d0x1,d2x0,d2x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d0x1,d2x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.q.ha,h.b0,ut,erz,z0x0,z0x1,d0x1,d2x0,d2x2,d2x3]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 k (17) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.limit,ut,z0x0,z0x1,d0x1,d2x0,d2x3,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.b0,ut,z0x0,z0x1,d0x1,d1x0,d2x0,d2x3,d3x0,d4x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.pay.pole.1,z0x0,z0x1,d0x1,d1x0,d2x3,d3x0,d3x1,d3x5,vr]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.limit,ut,erz,z0x0,z0x1,d0x1,d2x0,d2x3,d3x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.pay.pole.1,z0x0,z0x1,d0x1,d2x3,d3x0,d3x1,d3x5,vr,vw]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.pay.floor,ut,rb,ezr,erz,az,z0x0,z0x1,d0x2]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases mix with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·linarith only[d0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.b0,h.limit,un,uv,rb,ezr,z0x0,z0x1,d0x0,d1x1,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.limit,ut,erz,z0x0,z0x1,d0x0,d1x1,d2x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d1x1,d2x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.q.ha,h.b0,ut,erz,z0x0,z0x1,d0x0,d1x1,d2x2,d2x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.limit,h.pay.pole.1,un,uv,rb,ezr,z0x0,z0x1,d1x1,d2x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.limit,h.pay.pole.1,un,uv,ezr,erz,z0x0,z0x1,d1x1,d2x3]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
   ·rcases mix with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.b0,h.pay.floor,ezr,erz,z0x0,z0x1,d0x2,d1x1]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d0x0]
   ·rcases mix with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.pay.floor,ezr,erz,az,z0x0,z0x1,d0x1,d1x1]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
   ·rcases mix with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.pay.pole.1,av,ezr,erz,hz.hw,z0x0,z0x1,d0x0,d1x1]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
  ·rcases mix with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.pay.pos,ut,uv,uk,kz,kwz,z0x0,z0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.pay.pos,ut,uv,uk,kz,kwz,z0x0,z0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.pay.pos,ut,uv,uk,kz,kwz,z0x1,d0x0,d0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.q.hK,h.b0,h.so,h.pay.pos,ut,uv,cm,hg,ie,z0x1,d0x0,d1x1]
    ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.pay.pos,um,ut,uv,cm,hg,ie,z0x1,d0x0,d1x0,d1x2]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[h.q.hL,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,un,ut,av,cm,hg,ie,z0x0,z0x1,d0x0,d1x1]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,cm,hg,z0x0,z0x1,d0x0,d1x2]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[z0x0,d1x0]
    ·rcases hf with d2x0|d2x0
     ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,cm,hg,ie,z0x0,z0x1,d1x2,d2x0]
     ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,cm,hg,z0x0,z0x1,d1x2,d2x0]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
   ·rcases hf with d1x0|d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·linarith only[d0x0,d2x0]
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[z0x0,d3x0]
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,ie,z0x0,z0x1,d0x0,d1x0,d2x1,d3x2]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[z0x0,d3x0]
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,ie,z0x0,z0x1,d1x0,d2x0,d2x1,d3x2]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[z0x0,d3x0]
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,ie,z0x0,z0x1,d1x0,d2x0,d2x1,d3x2]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·linarith only[d0x0,d2x0]
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[z0x0,d3x0]
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,z0x0,z0x1,d0x0,d1x0,d2x1,d3x2]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[z0x0,d3x0]
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,z0x0,z0x1,d1x0,d2x0,d2x1,d3x2]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[z0x0,d3x0]
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,z0x0,z0x1,d1x0,d2x0,d2x1,d3x2]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[z0x0,d0x0]
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x1]
    ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,cm,hg,ie,gr,z0x0,z0x2,d0x1,d1x2]
    ·linarith only[d0x0,d1x0]
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[d0x0,d1x0]
    ·linarith only[d0x0,d1x1]
    ·linarith only[d0x0,d1x0]
    ·linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.b0,h.pay.pole.1,h.pay.floor,uv,av,cm,ie,gr,her,hw,z0x2,d0x0,d1x1]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x1]
   ·linarith only[z0x0,d0x0]
   ·linarith only[h.q.hL,h.q.hi,h.b0,h.pay.pole.1,h.pay.floor,un,uv,av,cm,ie,gr,her,hw,z0x0,z0x2,d0x1]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x1]
   ·linarith only[z0x0,d0x0]
   ·linarith only[h.q.hL,h.q.hi,h.b0,h.pay.pole.1,h.pay.floor,un,uv,av,cm,ie,gr,her,hw,z0x0,z0x1,d0x1]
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
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,hk,hL,wax1,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax1,d1x0,d2x1,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax1,d1x0,d2x1,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax1,d1x0,d2x0,d2x2]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,hg,ie,hk,hL,wax0,wax1,d1x0,d2x1]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,hg,ie,hk,wax0,wax1,d1x0,d2x1,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,hg,ie,hk,wax0,wax1,d1x0,d2x1,d2x3]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pos,um,ut,uv,hg,ie,hk,wax0,wax1,d1x0,d2x0,d2x2]
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,hg,ie,hk,hL,wax1,d0x0,d3x0,d3x1]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax1,d2x0,d3x1,d3x3]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax1,d2x0,d3x1,d3x3]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax1,d2x0,d3x0,d3x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,hg,ie,hk,hL,wax1,d0x0,d3x0,d3x1]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,hg,ie,hk,wax0,wax1,d2x0,d3x1,d3x3]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,hg,ie,hk,wax0,wax1,d2x0,d3x1,d3x3]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,hg,ie,hk,wax0,wax1,d2x0,d3x0,d3x2]
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax1,d1x0,d2x0,d3x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,hg,ie,hk,wax0,wax1,d1x0,d2x0,d3x2]
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,hk,wax1,wax3,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,hk,wax1,wax3,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax1,wax3,d1x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax3,d1x0,d2x0,d2x2]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,hk,wax1,wax3,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,hg,ie,hk,wax0,wax1,wax3,d1x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,hg,ie,hk,wax0,wax1,wax3,d1x0,d2x3]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pos,um,ut,uv,hg,ie,hk,wax0,wax3,d1x0,d2x0,d2x2]
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,hg,ie,hk,wax1,wax3,d0x0,d3x0,d3x1]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,hg,ie,hk,wax1,wax3,d0x0,d3x0,d3x3]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax1,wax3,d2x0,d3x3]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax3,d2x0,d3x0,d3x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,hg,ie,hk,wax1,wax3,d0x0,d3x0,d3x1]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,hg,ie,hk,wax1,wax3,d0x0,d3x0,d3x3]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,hg,ie,hk,wax0,wax1,wax3,d2x0,d3x3]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,hg,ie,hk,wax0,wax3,d2x0,d3x0,d3x2]
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax3,d1x0,d2x0,d3x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,hg,ie,hk,wax0,wax3,d1x0,d2x0,d3x2]
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,hk,wax1,wax3,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,hk,wax1,wax3,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,hk,wax1,wax3,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax3,d1x0,d2x0,d2x2]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,hk,wax1,wax3,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,hk,wax1,wax3,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,hk,wax1,wax3,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pos,um,ut,uv,hg,ie,hk,wax0,wax3,d1x0,d2x0,d2x2]
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,hg,ie,hk,wax1,wax3,d0x0,d3x0,d3x1]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,hg,ie,hk,wax1,wax3,d0x0,d3x0,d3x3]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax1,wax3,d2x0,d3x3]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax3,d2x0,d3x0,d3x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,hg,ie,hk,wax1,wax3,d0x0,d3x0,d3x1]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,hg,ie,hk,wax1,wax3,d0x0,d3x0,d3x3]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,ie,hk,g0x0,wax1,wax3,d0x0,d1x0,d3x3]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,ie,hk,g0x0,wax3,d0x0,d1x0,d3x0,d3x2]
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax3,d1x0,d2x0,d3x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,hg,ie,hk,wax0,wax3,d1x0,d2x0,d3x2]
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax2,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax2,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax2,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ur,ie,hk,lmu2,g0x0,wax2,d0x0,d2x2]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax2,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax2,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax2,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ur,ie,hk,lmu2,g0x0,wax2,d0x0,d2x2]
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pos,um,ut,uv,hg,ie,hk,wax0,wax2,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pos,um,ut,uv,hg,ie,hk,wax0,wax2,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pos,um,ut,uv,hg,ie,hk,wax0,wax2,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ur,ie,hk,lmu,g0x0,wax2,d1x0,d2x2]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,hg,ie,hk,wax0,wax2,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,hg,ie,hk,wax0,wax2,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,hg,ie,hk,wax0,wax2,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ur,ue,ie,hk,g0x0,wax0,wax2,d2x2]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,cm,hs,hL,lmu2,g0x0,y2,y,d0x0,d1x0]
    ·linarith only[h.q.he.1,h.q.hi,h.q.hr,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,uk,cm,hs,lmu2,g0x0,y2,y,d0x0,d1x0]
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,cm,hs,lmu,g0x0,y2,y,d0x0,d1x0,d2x0]
     ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,cm,ie,hs,lmu2,g0x0,y2,y,d0x0,d1x0,d2x0]
    ·rcases nu with d2x0|d2x0
     ·linarith only[h.q.he.1,h.q.hi,h.q.ha,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,cm,hs,rv,lmu,g0x0,y2,y,d0x0,d2x0]
     ·linarith only[h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ur,cm,ie,hk,rv,g0x0,y2,y,d0x0,d1x0,d2x0]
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
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,ie,la,hw,high.eq,wax0,wax1,wax2,d0x2]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·rcases step53 w (70) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.ha,h.b0,h.pay.pos,h.pay.pole.1,un,av,hg,ie,high.eq,wax0,wax1,d0x1,d1x0]
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.so,h.pay.pos,ie,g0x0,wax0,wax1,d0x1,d1x0,d2x0,d3x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,d0x1,d1x0,d2x0,d3x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,hg,high.eq,wax0,wax1,d0x1,d2x0,d3x1]
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,hw,high.eq,wax0,d3x2]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,um,hg,high.eq,wax0,wax1,d0x1,d2x1,d2x2]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,wax3,d0x3]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·rcases splitGap53 h.q.hp (by decide) (22) with d1x0|d1x0
     ·rcases step53 r (44) with d2x0|d2x0
      ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d2x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.b0,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax2,d0x2,d1x0,d2x0]
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,wax2,d0x2,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,um,hg,high.eq,wax0,wax2,d0x2,d2x1,d2x2]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (21) with d2x0|d2x0
      ·rcases step53 r (42) with d3x0|d3x0
       ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,ie,lm,d3x0]
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
         ·rcases step53 k (52) with d6x0|d6x0
          ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d6x0]
          ·rcases splitGap53 h.modT (by decide) (5) with d7x0|d7x0
           ·rcases step53 i (0) with d8x0|d8x0
            ·linarith only[h.q.hc,h.b0,lm,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x1,d2x0,d3x0,d4x0,d5x0,d7x0,d8x0]
            ·linarith only[h.q.hc,h.b0,ie,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x1,d3x0,d4x0,d5x0,d6x0,d7x0,d8x0]
           ·rcases step53 p (27) with d8x0|d8x0
            ·rcases step53 i (0) with d9x0|d9x0
             ·linarith only[h.pay.floor,high.eq,high.w5,g0x0,wax0,d2x0,d6x0,d8x0,d9x0]
             ·linarith only[h.q.hc,h.b0,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,wax2,d0x2,d3x0,d4x0,d5x0,d6x0,d7x0,d9x0]
            ·rcases step53 i (0) with d9x0|d9x0
             ·rcases step53 k (53) with d10x0|d10x0
              ·linarith only[lm,high.eq,g0x0,wax0,d2x0,d3x0,d9x0,d10x0]
              ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.b0,h.pay.floor,g0x0,wax1,wax2,d0x0,d0x2,d2x0,d3x0,d4x0,d5x0,d7x0,d10x0]
             ·linarith only[h.q.hc,h.b0,ie,g0x0,wax0,wax1,wax2,d0x2,d3x0,d4x0,d5x0,d6x0,d7x0,d8x0,d9x0]
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,d2x0,d5x2]
        ·linarith only[d1x0,d4x4]
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
        ·rcases step53 p (48) with d5x0|d5x0
         ·rcases step53 k (53) with d6x0|d6x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
           ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,g0x0,wax0,d2x0,d6x0,d7x0]
           ·rcases step53 r (44) with d8x0|d8x0
            ·linarith only[h.q.hv.1,ya,hg,ie,lm,d2x0,d7x0,d8x0]
            ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.pay.floor,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,d0x2,d1x1,d4x0,d6x0,d8x0]
          ·linarith only[h.q.hc,h.b0,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x1,d2x0,d3x0,d4x0,d5x0,d6x0]
         ·rcases step53 k (53) with d6x0|d6x0
          ·linarith only[h.q.hc,h.q.hv.1,h.b0,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,d0x2,d1x1,d2x0,d4x0,d5x0,d6x0]
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d7x0|d7x0
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.pay.floor,ay,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x1,d2x0,d3x0,d4x0,d7x0]
           ·rcases splitGap53 h.modT (by decide) (5) with d8x0|d8x0
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x1,d2x0,d3x0,d4x0,d6x0,d8x0]
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.pay.floor,ya,hg,high.eq,wax0,wax1,wax2,d0x2,d3x0,d4x0,d6x0,d7x0,d8x0]
        ·rcases splitGap53 h.modT (by decide) (4) with d5x0|d5x0
         ·rcases step53 p (97) with d6x0|d6x0
          ·rcases step53 k (53) with d7x0|d7x0
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d8x0|d8x0
            ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,g0x0,wax0,d2x0,d7x0,d8x0]
            ·rcases step53 r (44) with d9x0|d9x0
             ·linarith only[h.q.hv.1,ya,hg,ie,lm,d2x0,d8x0,d9x0]
             ·linarith only[h.q.hc,h.q.hv.1,h.b0,um,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,d0x2,d1x1,d5x0,d7x0,d9x0]
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,um,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x1,d3x0,d5x0,d6x0,d7x0]
          ·rcases step53 k (53) with d7x0|d7x0
           ·linarith only[h.q.hc,h.q.hv.1,h.b0,um,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,d0x2,d1x1,d2x0,d6x0,d7x0]
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,um,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x1,d3x0,d4x2,d5x0,d7x0]
         ·rcases step53 k (53) with d6x0|d6x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
           ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,g0x0,wax0,d2x0,d6x0,d7x0]
           ·rcases step53 r (44) with d8x0|d8x0
            ·linarith only[h.q.hv.1,ya,hg,ie,lm,d2x0,d7x0,d8x0]
            ·rcases step53 e (0) with d9x0|d9x0
             ·linarith only[h.q.hv.1,ie,high.w5,g0x0,wax0,d6x0,d8x0,d9x0]
             ·linarith only[h.q.hc,h.q.hv.2,h.b0,h.pay.floor,um,high.eq,high.w5,g0x0,wax0,wax1,wax2,d0x2,d3x0,d5x0,d8x0,d9x0]
          ·rcases step53 r (44) with d7x0|d7x0
           ·linarith only[hg,high.eq,wax0,d4x2,d6x0,d7x0]
           ·rcases splitGap53 h.q.hp (by decide) (22) with d8x0|d8x0
            ·linarith only[h.q.hc,h.q.hi,h.b0,h.pay.floor,um,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x1,d3x0,d6x0,d7x0,d8x0]
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.pay.floor,um,high.eq,g0x0,wax0,wax1,wax2,d0x2,d3x0,d5x0,d6x0,d8x0]
       ·linarith only[d1x0,d3x4]
     ·rcases splitGap53 h.q.hp (by decide) (21) with d2x0|d2x0
      ·rcases step53 r (42) with d3x0|d3x0
       ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,d1x1,d3x0]
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·linarith only[h.q.hc,h.q.ha,h.b0,ut,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d1x2,d1x3,d2x0,d3x0,d4x0]
        ·linarith only[h.q.he.2,h.q.hv.2,hg,high.eq,high.w2,d2x0,d4x0,d4x1]
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases h.highCash64 high with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
        ·linarith only[d1x0,d4x0]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,ut,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d1x3,d2x0,d3x0,d4x0]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
         ·linarith only[ay,d4x1,d5x0]
         ·rcases step53 p (189) with d6x0|d6x0
          ·linarith only[h.q.hc,h.b0,ut,ie,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d1x1,d2x0,d3x0,d4x3,d6x0]
          ·linarith only[h.q.hc,h.q.hi,h.b0,ut,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d1x1,d2x0,d3x0,d4x1,d6x0]
        ·linarith only[h.q.hc,h.q.hi,h.b0,ut,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d1x1,d2x0,d3x0,d4x2,d4x3]
       ·linarith only[h.q.hc,h.q.hi,h.b0,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x3,d2x0,d3x0,d3x1,d3x5]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 k (53) with d3x0|d3x0
       ·linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,d1x1,d2x0,d3x0]
       ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.b0,ut,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d1x2,d1x3,d2x0,d3x0]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,d1x2,d2x0,d2x1]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d1x1,d1x3]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d1x1,d1x3]
    ·linarith only[wax0,d0x0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·rcases splitGap53 h.q.hp (by decide) (21) with d2x0|d2x0
       ·rcases step53 r (42) with d3x0|d3x0
        ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,ie,lm,d3x0]
        ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.b0,h.pay.floor,av,lm,high.eq,g0x0,wax0,y7,d0x1,d1x1,d2x0,d3x0,d4x0]
         ·linarith only[d0x0,d4x4]
       ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
        ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
         ·rcases step53 p (176) with d5x0|d5x0
          ·rcases step53 k (69) with d6x0|d6x0
           ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.pay.floor,ie,high.eq,high.w5,g0x0,wax0,y7,d0x1,d1x1,d2x0,d4x0,d6x0]
           ·linarith only[h.q.hc,h.q.hL,h.b0,h.pay.floor,ie,high.eq,g0x0,eq7,y7,d0x1,d1x1,d2x0,d3x0,d4x0,d5x0,d6x0]
          ·rcases step53 k (69) with d6x0|d6x0
           ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,ie,high.eq,high.w5,g0x0,wax0,y7,d0x1,d1x1,d2x0,d4x0,d5x0,d6x0]
           ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.pay.floor,high.eq,g0x0,eq7,y7,d0x1,d1x1,d2x0,d3x0,d4x0,d6x0]
         ·rcases step53 k (69) with d5x0|d5x0
          ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.pay.floor,um,ie,high.eq,high.w5,g0x0,wax0,y7,d0x1,d1x1,d2x0,d5x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.pay.floor,um,high.eq,g0x0,eq7,y7,d0x1,d1x1,d3x0,d4x2,d5x0]
        ·linarith only[d0x0,d3x4]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,ut,high.eq,high.w2,g0x0,wax0,y7,d0x0,d0x1,d0x3,d1x1]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,ut,ie,lm,high.w2,high.w5,g0x0,wax0,y7,d0x0,d0x1,d0x3,d1x1]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.b0,ut,ie,lm,high.eq,g0x0,wax0,y7,d0x0,d0x1,d0x3,d1x1]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.b0,ut,ie,lm,high.eq,g0x0,wax0,y7,d0x0,d0x1,d0x3,d1x1]
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8,d0x1,d1x1]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,ut,high.eq,high.w2,g0x0,wax1,ge8,d0x0,d0x1,d0x3,d1x1]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,ut,ie,lm,high.w2,high.w5,g0x0,wax1,ge8,d0x0,d0x1,d0x3,d1x1]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.b0,ut,ie,lm,high.eq,g0x0,wax1,ge8,d0x0,d0x1,d0x3,d1x1]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.b0,ut,ie,lm,high.eq,g0x0,wax1,ge8,d0x0,d0x1,d0x3,d1x1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,la,high.eq,g0x0,g0x1,y,y2,d0x0]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,la,high.eq,g0x0,g0x1,y,y2,d0x0,d0x1]
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.b0,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,y2,d0x0,d1x1]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,ut,high.eq,high.w2,g0x0,g0x1,y,y2,d0x0,d1x0,d1x1,d1x3]
    ·linarith only[h.q.hL,h.q.hi,h.b0,ut,ie,lm,high.w2,high.w5,g0x0,g0x1,y,y2,d0x0,d1x0,d1x1,d1x3]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.b0,ut,ie,lm,high.eq,g0x0,g0x1,y,y2,d0x0,d1x0,d1x1,d1x3]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.b0,ut,ie,lm,high.eq,g0x0,g0x1,y,y2,d0x0,d1x0,d1x1,d1x3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,la,high.eq,g0x0,g0x1,y,y2,d0x0]
   ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,av,lm,high.w2,g0x0,g0x1,y,y2,d0x0,d0x1]
   ·linarith only[h.q.hL,h.q.he.1,h.b0,h.pay.pole.1,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,y2,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,cm,high.eq,high.w2,g0x1,y,y2]
theorem cLocalG64At64x65_1:MixRules62 .psi 64 ⟨1725581112,1794589299,-1685754554,404936034,987831305,-1392760320,-316883044,0,62423058,1810318387,25338872,146107243,-510848014,10000,45014103,0,16058330⟩ 31045773:=by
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
   ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,z0x0,z0x1,z0x3,d0x3]
   ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,z0x0,z0x1,z0x3,d0x3,d0x4]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
  ·rcases mix with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.cz,h.pay.pos,um,ut,ez,az,hz.hw,z0x0,z0x1,d0x1,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.b0,h.cz,h.pay.floor,av,ez,ezr,erz,hz.hw,z0x0,z0x1,d0x1,d1x1]
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.cz,un,ez,ezr,erz,az,hz.hw,z0x0,z0x1,d0x1,d1x0,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x1,d1x0,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d2x0,d2x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d0x1,d2x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.b0,h.cz,re,ut,ue,erz,z0x0,z0x1,d0x1,d2x0,d2x2,d2x3]
     ·rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·rcases h.zero66 with d4x0|d4x0|d4x0|d4x0
       ·linarith only[d2x0,d4x0]
       ·linarith only[d2x1,d4x0]
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hr,h.b0,h.cz,h.limit,ut,z0x0,z0x1,d0x1,d2x0,d2x3,d3x0,d4x0,d5x0]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d5x0
         linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pole.1,z0x1,d0x0,d0x1,d2x3,d3x0,d4x0,d5x0,d5x1,d5x5,vr]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,ut,ez,erz,z0x0,z0x1,d0x1,d2x0,d2x3,d3x0,d4x0]
      ·rcases h.zero66 with d4x0|d4x0|d4x0|d4x0
       ·linarith only[d2x0,d4x0]
       ·linarith only[d2x1,d4x0]
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases step53 k (17) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hr,h.b0,h.cz,h.limit,ut,z0x1,d0x0,d0x1,d2x0,d2x3,d4x0,d5x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hr,h.b0,h.cz,ut,z0x0,z0x1,d0x1,d1x0,d2x0,d2x3,d4x0,d5x0,d6x0]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d5x0
         linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pole.1,z0x0,z0x1,d0x1,d1x0,d2x3,d4x0,d5x0,d5x1,d5x5,vr]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x1,d1x0,d2x3,d4x0]
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·linarith only[d2x0,d3x0]
      ·linarith only[d2x1,d3x0]
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hr,h.b0,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d2x0,d2x3,d3x0,d4x0]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pole.1,z0x0,z0x1,d0x1,d2x3,d3x0,d4x0,d4x1,d4x5,vr,vw]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pole.1,un,ez,ezr,erz,z0x0,z0x1,d0x1,d2x3,d3x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.pay.floor,ut,rb,ez,ezr,erz,az,hz.hw,z0x0,z0x1,d0x1,d0x2]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases mix with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·linarith only[d0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.limit,ut,uv,rb,ez,ezr,z0x0,z0x1,d0x0,d1x1,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.cz,h.limit,ut,ezr,erz,z0x0,z0x1,d0x0,d1x1,d2x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d1x1,d2x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.b0,h.cz,re,ut,ue,erz,z0x0,z0x1,d0x0,d1x1,d2x2,d2x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.limit,h.pay.pole.1,un,rb,ez,ezr,z0x0,z0x1,d1x1,d2x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,z0x0,z0x1,d1x1,d2x3]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
   ·rcases mix with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.b0,h.cz,h.pay.floor,ezr,erz,z0x0,z0x1,d0x2,d1x1]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d0x0]
   ·rcases mix with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.floor,av,ezr,erz,z0x0,z0x1,d0x1,d1x1]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
   ·rcases mix with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,av,ezr,erz,z0x0,z0x1,d0x0,d1x1]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
  ·rcases mix with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uk,ez,kwz,z0x0,z0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,ut,uk,ez,kwz,z0x0,z0x1,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,ut,uk,ez,kz,kwz,z0x1,d0x0,d0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.q.hK,h.b0,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,uv,av,cm,hg,ie,z0x1,d0x0,d1x1]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,ie,z0x1,d0x0,d1x0,d1x2]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[h.q.hL,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hg,ie,z0x0,z0x1,d0x0,d1x1]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,z0x0,z0x1,d0x0,d1x2]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[z0x0,d1x0]
    ·rcases hf with d2x0|d2x0
     ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,ie,z0x0,z0x1,d1x2,d2x0]
     ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,z0x0,z0x1,d1x2,d2x0]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
   ·rcases hf with d1x0|d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·linarith only[d0x0,d2x0]
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[z0x0,d3x0]
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,ie,z0x0,z0x1,d0x0,d1x0,d2x1,d3x2]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[z0x0,d3x0]
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,ie,z0x0,z0x1,d1x0,d2x0,d2x1,d3x2]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[z0x0,d3x0]
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,ie,z0x0,z0x1,d1x0,d2x0,d2x1,d3x2]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·linarith only[d0x0,d2x0]
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[z0x0,d3x0]
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,z0x0,z0x1,d0x0,d1x0,d2x1,d3x2]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[z0x0,d3x0]
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,z0x0,z0x1,d1x0,d2x0,d2x1,d3x2]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[z0x0,d3x0]
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,z0x0,z0x1,d1x0,d2x0,d2x1,d3x2]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[z0x0,d0x0]
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x1]
    ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,ie,gr,z0x0,z0x2,d0x1,d1x2]
    ·linarith only[d0x0,d1x0]
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[d0x0,d1x0]
    ·linarith only[d0x0,d1x1]
    ·linarith only[d0x0,d1x0]
    ·linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.b0,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,ie,gr,her,hw,z0x2,d0x0,d1x1]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x1]
   ·linarith only[z0x0,d0x0]
   ·linarith only[h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pole.1,h.pay.floor,un,uv,av,cm,ie,gr,her,hw,z0x0,z0x2,d0x1]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x1]
   ·linarith only[z0x0,d0x0]
   ·linarith only[h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pole.1,h.pay.floor,un,uv,av,cm,ie,gr,her,hw,z0x0,z0x1,d0x1]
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
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,hL,wax1,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax1,d1x0,d2x1,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax1,d1x0,d2x1,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax1,d1x0,d2x0,d2x2]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hk,hL,wax0,wax1,d1x0,d2x1]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hk,wax0,wax1,d1x0,d2x1,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hk,wax0,wax1,d1x0,d2x1,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hk,wax0,wax1,d1x0,d2x0,d2x2]
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hk,hL,wax1,d0x0,d3x0,d3x1]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax1,d2x0,d3x1,d3x3]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax1,d2x0,d3x1,d3x3]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax1,d2x0,d3x0,d3x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hk,hL,wax1,d0x0,d3x0,d3x1]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hk,wax0,wax1,d2x0,d3x1,d3x3]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hk,wax0,wax1,d2x0,d3x1,d3x3]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hk,wax0,wax1,d2x0,d3x0,d3x2]
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax1,d1x0,d2x0,d3x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hk,wax0,wax1,d1x0,d2x0,d3x2]
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax1,wax3,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax1,wax3,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax1,wax3,d1x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax3,d1x0,d2x0,d2x2]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax1,wax3,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hk,wax0,wax1,wax3,d1x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hk,wax0,wax1,wax3,d1x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hk,wax0,wax3,d1x0,d2x0,d2x2]
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hk,wax1,wax3,d0x0,d3x0,d3x1]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hk,wax1,wax3,d0x0,d3x0,d3x3]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax1,wax3,d2x0,d3x3]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax3,d2x0,d3x0,d3x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hk,wax1,wax3,d0x0,d3x0,d3x1]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hk,wax1,wax3,d0x0,d3x0,d3x3]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hk,wax0,wax1,wax3,d2x0,d3x3]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hk,wax0,wax3,d2x0,d3x0,d3x2]
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax3,d1x0,d2x0,d3x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hk,wax0,wax3,d1x0,d2x0,d3x2]
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax1,wax3,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax1,wax3,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax1,wax3,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax3,d1x0,d2x0,d2x2]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax1,wax3,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax1,wax3,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax1,wax3,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hk,wax0,wax3,d1x0,d2x0,d2x2]
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hk,wax1,wax3,d0x0,d3x0,d3x1]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hk,wax1,wax3,d0x0,d3x0,d3x3]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax1,wax3,d2x0,d3x3]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax3,d2x0,d3x0,d3x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hk,wax1,wax3,d0x0,d3x0,d3x1]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hk,wax1,wax3,d0x0,d3x0,d3x3]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,ie,hk,g0x0,wax1,wax3,d0x0,d1x0,d3x3]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,ie,hk,g0x0,wax3,d0x0,d1x0,d3x0,d3x2]
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax3,d1x0,d2x0,d3x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hk,wax0,wax3,d1x0,d2x0,d3x2]
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax2,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax2,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax2,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ur,hk,rv,lmu2,g0x0,wax2,d0x0,d2x2]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax2,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax2,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax2,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ur,hk,rv,lmu2,g0x0,wax2,d0x0,d2x2]
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hk,wax0,wax2,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hk,wax0,wax2,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hk,wax0,wax2,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ur,hk,rv,lmu,g0x0,wax2,d1x0,d2x2]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hk,wax0,wax2,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hk,wax0,wax2,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hk,wax0,wax2,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ur,hk,rv,g0x0,wax0,wax2,d2x2]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hs,hL,lmu2,g0x0,y2,y,d0x0,d1x0]
    ·linarith only[h.q.he.1,h.q.hi,h.q.hr,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,uk,cm,hs,lmu2,g0x0,y2,y,d0x0,d1x0]
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·linarith only[h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hs,lmu,g0x0,y2,y,d0x0,d1x0,d2x0]
     ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,ie,hs,lmu2,g0x0,y2,y,d0x0,d1x0,d2x0]
    ·rcases nu with d2x0|d2x0
     ·linarith only[h.q.he.1,h.q.hi,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hs,rv,lmu,g0x0,y2,y,d0x0,d2x0]
     ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ur,cm,ie,hk,rv,g0x0,y2,y,d0x0,d1x0,d2x0]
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
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,la,hw,high.eq,wax0,wax1,wax2,d0x2]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·rcases step53 w (70) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,ie,high.eq,wax0,wax1,d0x1,d1x0]
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ie,g0x0,wax0,wax1,d0x1,d1x0,d2x0,d3x0]
       ·rcases step53 e (0) with d4x0|d4x0
        ·linarith only[h.q.hv.1,h.b0,h.so,ie,high.eq,g0x0,wax0,d1x0,d3x0,d4x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,hg,la,high.eq,wax0,wax1,d0x1,d1x0,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,high.eq,wax0,wax1,d0x1,d2x0,d3x1]
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,hw,high.eq,wax0,d3x2]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax1,d0x1,d2x1,d2x2]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,wax3,d0x3]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·rcases splitGap53 h.q.hp (by decide) (22) with d1x0|d1x0
     ·rcases step53 r (44) with d2x0|d2x0
      ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d2x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax2,d0x2,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,av,ie,high.eq,g0x0,wax0,wax2,d0x2,d1x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (21) with d2x0|d2x0
      ·rcases step53 r (42) with d3x0|d3x0
       ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,ie,lm,d3x0]
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
         ·rcases step53 k (52) with d6x0|d6x0
          ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d6x0]
          ·rcases splitGap53 h.modT (by decide) (5) with d7x0|d7x0
           ·rcases step53 i (0) with d8x0|d8x0
            ·rcases step53 p (86) with d9x0|d9x0
             ·linarith only[lm,high.eq,g0x0,wax0,d1x1,d2x0,d3x0,d5x0,d7x0,d8x0,d9x0]
             ·rcases step53 k (53) with d10x0|d10x0
              ·linarith only[lm,high.eq,g0x0,wax0,d2x0,d3x0,d8x0,d10x0]
              ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.b0,h.cz,g0x0,wax1,wax2,d0x0,d0x2,d1x1,d2x0,d3x0,d4x0,d5x0,d7x0,d10x0]
            ·linarith only[h.q.hc,h.b0,h.cz,ie,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x1,d3x0,d4x0,d5x0,d6x0,d7x0,d8x0]
           ·rcases step53 p (27) with d8x0|d8x0
            ·rcases step53 i (0) with d9x0|d9x0
             ·linarith only[h.pay.floor,high.eq,high.w5,g0x0,wax0,d2x0,d6x0,d8x0,d9x0]
             ·linarith only[h.q.hc,h.b0,h.cz,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,wax2,d0x2,d3x0,d4x0,d5x0,d6x0,d7x0,d9x0]
            ·rcases step53 i (0) with d9x0|d9x0
             ·rcases step53 k (53) with d10x0|d10x0
              ·linarith only[lm,high.eq,g0x0,wax0,d2x0,d3x0,d9x0,d10x0]
              ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.floor,g0x0,wax1,wax2,d0x0,d0x2,d2x0,d3x0,d4x0,d5x0,d7x0,d10x0]
             ·linarith only[h.q.hc,h.b0,h.cz,ie,g0x0,wax0,wax1,wax2,d0x2,d3x0,d4x0,d5x0,d6x0,d7x0,d8x0,d9x0]
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,d2x0,d5x2]
        ·linarith only[d1x0,d4x4]
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
        ·rcases step53 p (48) with d5x0|d5x0
         ·rcases step53 k (53) with d6x0|d6x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
           ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,g0x0,wax0,d2x0,d6x0,d7x0]
           ·rcases step53 r (44) with d8x0|d8x0
            ·linarith only[h.q.hv.1,ya,hg,ie,lm,d2x0,d7x0,d8x0]
            ·linarith only[h.q.hc,h.b0,h.cz,h.pay.floor,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,d0x2,d1x1,d3x0,d4x0,d6x0,d8x0]
          ·linarith only[h.q.hc,h.b0,h.cz,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x1,d2x0,d3x0,d4x0,d5x0,d6x0]
         ·rcases step53 k (53) with d6x0|d6x0
          ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.cz,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,d0x2,d1x1,d2x0,d4x0,d5x0,d6x0]
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d7x0|d7x0
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.floor,ay,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x1,d2x0,d3x0,d4x0,d7x0]
           ·rcases splitGap53 h.modT (by decide) (5) with d8x0|d8x0
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.cz,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x1,d2x0,d3x0,d4x0,d6x0,d8x0]
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.floor,high.eq,g0x0,wax0,wax1,wax2,d0x2,d2x0,d3x0,d4x0,d6x0,d8x0]
        ·rcases splitGap53 h.modT (by decide) (4) with d5x0|d5x0
         ·rcases step53 p (97) with d6x0|d6x0
          ·rcases step53 k (53) with d7x0|d7x0
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d8x0|d8x0
            ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,g0x0,wax0,d2x0,d7x0,d8x0]
            ·rcases step53 r (44) with d9x0|d9x0
             ·linarith only[h.q.hv.1,ya,hg,ie,lm,d2x0,d8x0,d9x0]
             ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.cz,um,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,d0x2,d1x1,d5x0,d7x0,d9x0]
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.cz,um,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x1,d3x0,d5x0,d6x0,d7x0]
          ·rcases step53 k (53) with d7x0|d7x0
           ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.cz,um,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,d0x2,d1x1,d2x0,d6x0,d7x0]
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.cz,um,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x1,d3x0,d4x2,d5x0,d7x0]
         ·rcases step53 k (53) with d6x0|d6x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
           ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,g0x0,wax0,d2x0,d6x0,d7x0]
           ·rcases step53 r (44) with d8x0|d8x0
            ·linarith only[h.q.hv.1,ya,hg,ie,lm,d2x0,d7x0,d8x0]
            ·rcases step53 e (0) with d9x0|d9x0
             ·linarith only[h.q.hv.1,ie,high.w5,g0x0,wax0,d6x0,d8x0,d9x0]
             ·linarith only[h.q.hc,h.q.hv.2,h.b0,h.cz,h.pay.floor,um,high.eq,high.w5,g0x0,wax0,wax1,wax2,d0x2,d3x0,d5x0,d8x0,d9x0]
          ·rcases step53 r (44) with d7x0|d7x0
           ·linarith only[hg,high.eq,wax0,d4x2,d6x0,d7x0]
           ·rcases splitGap53 h.q.hp (by decide) (22) with d8x0|d8x0
            ·linarith only[h.q.hc,h.q.hi,h.b0,h.cz,h.pay.floor,um,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x1,d3x0,d6x0,d7x0,d8x0]
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.floor,um,high.eq,g0x0,wax0,wax1,wax2,d0x2,d3x0,d5x0,d6x0,d8x0]
       ·linarith only[d1x0,d3x4]
     ·rcases splitGap53 h.q.hp (by decide) (21) with d2x0|d2x0
      ·rcases step53 r (42) with d3x0|d3x0
       ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,d1x1,d3x0]
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·rcases step53 p (194) with d5x0|d5x0
         ·rcases step53 k (53) with d6x0|d6x0
          ·linarith only[h.q.hc,h.b0,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d1x2,d1x3,d2x0,d3x0,d4x0,d6x0]
          ·linarith only[h.q.hc,h.q.he.2,h.q.ha,h.b0,h.cz,ut,g0x0,wax1,wax2,d0x0,d0x2,d1x0,d1x3,d2x0,d4x0,d5x0,d6x0]
         ·linarith only[h.q.ha,h.b0,h.cz,ut,cm,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d1x2,d2x0,d3x0,d4x0,d5x0]
        ·linarith only[h.q.he.2,h.q.hv.2,hg,high.eq,high.w2,d2x0,d4x0,d4x1]
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases h.highCash64 high with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
        ·linarith only[d1x0,d4x0]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d1x3,d2x0,d3x0,d4x0]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d1x1,d2x0,d3x0,d4x3]
        ·linarith only[h.q.hc,h.q.hi,h.b0,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d1x1,d2x0,d3x0,d4x2,d4x3]
       ·linarith only[h.q.hc,h.q.hi,h.b0,h.cz,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x3,d2x0,d3x0,d3x1,d3x5]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 k (53) with d3x0|d3x0
       ·linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,d1x1,d2x0,d3x0]
       ·rcases step53 p (194) with d4x0|d4x0
        ·rcases step53 a (0) with d5x0|d5x0
         ·linarith only[h.q.he.2,high.eq,g0x0,wax0,d1x2,d1x3,d2x0,d3x0,d4x0,d5x0]
         ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d1x3,d2x0,d3x0,d5x0]
        ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.b0,h.cz,ut,hg,high.eq,wax0,wax1,wax2,d0x2,d1x0,d1x2,d2x0,d3x0,d4x0]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,d1x2,d2x0,d2x1]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d1x1,d1x3]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d1x1,d1x3]
    ·linarith only[wax0,d0x0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·rcases splitGap53 h.q.hp (by decide) (21) with d2x0|d2x0
       ·rcases step53 r (42) with d3x0|d3x0
        ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,ie,lm,d3x0]
        ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
         ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
          ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.b0,h.cz,h.pay.floor,lm,high.eq,g0x0,wax0,y7,d0x1,d1x1,d2x0,d3x0,d4x0,d5x0]
          ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,d2x0,d5x2]
         ·linarith only[d0x0,d4x4]
       ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
        ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
         ·rcases step53 p (176) with d5x0|d5x0
          ·rcases step53 k (69) with d6x0|d6x0
           ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.cz,h.pay.floor,ie,high.eq,high.w5,g0x0,wax0,y7,d0x1,d1x1,d2x0,d4x0,d6x0]
           ·linarith only[h.q.hc,h.q.hL,h.b0,h.cz,h.pay.floor,ie,high.eq,g0x0,eq7,y7,d0x1,d1x1,d2x0,d3x0,d4x0,d5x0,d6x0]
          ·rcases step53 k (69) with d6x0|d6x0
           ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.cz,ie,high.eq,high.w5,g0x0,wax0,y7,d0x1,d1x1,d2x0,d4x0,d5x0,d6x0]
           ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.floor,high.eq,g0x0,eq7,y7,d0x1,d1x1,d2x0,d3x0,d4x0,d6x0]
         ·rcases step53 k (69) with d5x0|d5x0
          ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.cz,h.pay.floor,um,ie,high.eq,high.w5,g0x0,wax0,y7,d0x1,d1x1,d2x0,d5x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.floor,um,high.eq,g0x0,eq7,y7,d0x1,d1x1,d3x0,d4x2,d5x0]
        ·linarith only[d0x0,d3x4]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.cz,ut,high.eq,high.w2,g0x0,wax0,y7,d0x0,d0x1,d0x3,d1x1]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,ut,ie,lm,high.eq,high.w2,high.w5,g0x0,wax0,y7,d0x0,d0x3,d1x1]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,d0x0,d0x1,d0x3,d1x1]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,d0x0,d0x1,d0x3,d1x1]
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8,d0x1,d1x1]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.cz,ut,high.eq,high.w2,g0x0,wax1,ge8,d0x0,d0x1,d0x3,d1x1]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,ut,ie,lm,high.eq,high.w2,high.w5,g0x0,wax1,ge8,d0x0,d0x3,d1x1]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,d0x0,d0x1,d0x3,d1x1]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,d0x0,d0x1,d0x3,d1x1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,la,high.eq,g0x0,g0x1,y,y2,d0x0]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,la,high.eq,g0x0,g0x1,y,y2,d0x0,d0x1]
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,y2,d0x0,d1x1]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.cz,ut,high.eq,high.w2,g0x0,g0x1,y,y2,d0x0,d1x0,d1x1,d1x3]
    ·linarith only[h.q.hL,h.q.hi,h.b0,h.cz,ut,ie,lm,high.eq,high.w2,high.w5,g0x0,g0x1,y,y2,d0x0,d1x0,d1x3]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y,y2,d0x0,d1x0,d1x1,d1x3]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y,y2,d0x0,d1x0,d1x1,d1x3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,la,high.eq,g0x0,g0x1,y,y2,d0x0]
   ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,lm,high.w2,g0x0,g0x1,y,y2,d0x0,d0x1]
   ·linarith only[h.q.hL,h.q.he.1,h.b0,h.cz,h.pay.pole.1,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,y2,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,high.eq,high.w2,g0x1,y,y2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
