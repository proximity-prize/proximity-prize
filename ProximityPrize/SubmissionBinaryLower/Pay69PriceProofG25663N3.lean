import ProximityPrize.SubmissionBinaryLower.CompatibleRows67
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53

set_option Elab.async false

set_option linter.all false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
theorem cashG2048x68p9336dbb5f7R:MixRules62 .psi 2048 ⟨346630365,254732129,-353239459,71062008,218855836,-289901844,-53847765,0,6312689,255078839,5891027,8824642,-117262171,692310635,11641922,0,1063463⟩ 10271552:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases compatibleZero67x0 (mix) z0x0 (by omega) with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,re,ezr,erz,z0x0,z0x1,z0x3,d0x3]
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,re,hmin,ezr,erz,z0x0,z0x1,z0x3,d0x3,d0x4]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,hmin,az,hz.hw,z0x0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[d0x0,d1x0]
    ·rcases compatibleZero67x1 (mix) z0x0 (by omega) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.floor,av,hmin,ezr,erz,z0x0,z0x1,d1x1,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.pay.floor,av,hmin,ezr,erz,z0x0,z0x1,d1x1,d2x1,d2x2]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[d1x0,d2x0]
     ·rcases compatibleZero67x1 (mix) z0x0 (by omega) with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,av,hmin,ezr,erz,z0x0,z0x1,d0x0,d2x1,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,av,hmin,ezr,erz,z0x0,z0x1,d0x0,d2x1,d3x1,d3x2]
    ·rcases compatibleZero67x1 (mix) z0x0 (by omega) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,hmin,ez,ezr,z0x0,z0x1,d0x0,d1x1,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.limit,h.pay.pole.1,un,hmin,ez,ezr,z0x0,z0x1,d0x0,d1x1,d2x1,d2x2]
    ·rcases compatibleZero67x1 (mix) z0x0 (by omega) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,h.limit,ut,hmin,ez,ezr,erz,hz.hw,z0x0,z0x1,d1x0,d1x3,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.limit,ut,hmin,ez,ezr,erz,hz.hw,z0x0,z0x1,d1x0,d1x3,d2x1,d2x2]
    ·rcases compatibleZero67x1 (mix) z0x0 (by omega) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,hmin,ez,ezr,erz,z0x0,z0x1,d1x3,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.limit,h.pay.pole.1,un,hmin,ez,ezr,erz,z0x0,z0x1,d1x3,d2x1,d2x2]
    ·rcases compatibleZero67x1 (mix) z0x0 (by omega) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,hmin,ez,erz,z0x0,z0x1,d1x0,d1x2,d1x3,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,ut,hmin,ez,erz,z0x0,z0x1,d1x0,d1x2,d1x3,d2x1,d2x2]
    ·rcases compatibleZero67x1 (mix) z0x0 (by omega) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d1x0,d3x0]
      ·linarith only[d1x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,hmin,erz,z0x0,z0x1,d1x0,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,re,ut,hmin,erz,z0x0,z0x1,d1x0,d2x1,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,hmin,erz,z0x0,z0x1,d1x0,d1x3,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,re,ut,hmin,erz,z0x0,z0x1,d1x0,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,hmin,erz,z0x0,z0x1,d1x0,d2x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.limit,h.pay.pole.1,un,hmin,ez,ezr,z0x0,z0x1,d0x0,d1x3,d2x1,d2x2]
    ·rcases compatibleZero67x1 (mix) z0x0 (by omega) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,hmin,ez,ezr,erz,z0x0,z0x1,d1x3,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.limit,h.pay.pole.1,un,hmin,ez,ezr,erz,z0x0,z0x1,d1x3,d2x1,d2x2]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,hmin,az,hz.hw,z0x0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[d0x0,d1x0]
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by omega)
     linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.floor,av,hmin,ezr,erz,z0x0,z0x1,d1x1,d2x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[d1x0,d2x0]
     ·obtain ⟨d3x0,d3x1⟩:=compatibleZero67x2 (mix) z0x0 (by omega)
      linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,av,hmin,ezr,erz,z0x0,z0x1,d0x0,d2x1,d3x1]
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by omega)
     linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,hmin,ez,ezr,z0x0,z0x1,d0x0,d1x1,d2x1]
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by omega)
     linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,h.limit,ut,hmin,ez,ezr,erz,hz.hw,z0x0,z0x1,d1x0,d1x3,d2x1]
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by omega)
     linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,hmin,ez,ezr,erz,z0x0,z0x1,d1x3,d2x1]
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by omega)
     linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,hmin,ez,erz,z0x0,z0x1,d1x0,d1x2,d1x3,d2x1]
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by omega)
     linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,hmin,ez,ezr,z0x0,z0x1,d0x0,d1x3,d2x1]
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by omega)
     linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,hmin,ez,ezr,erz,z0x0,z0x1,d1x3,d2x1]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,hmin,az,hz.hw,z0x0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[d0x0,d1x0]
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by omega)
     linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.floor,av,hmin,ezr,erz,z0x0,z0x1,d1x1,d2x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[d1x0,d2x0]
     ·obtain ⟨d3x0,d3x1⟩:=compatibleZero67x3 (mix) z0x0 (by omega)
      linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,av,hmin,ezr,erz,z0x0,z0x1,d0x0,d2x1,d3x1]
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by omega)
     linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,hmin,ez,ezr,z0x0,z0x1,d0x0,d1x1,d2x1]
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by omega)
     linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,h.limit,ut,hmin,ez,ezr,erz,hz.hw,z0x0,z0x1,d1x0,d1x3,d2x1]
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by omega)
     linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,hmin,ez,ezr,erz,z0x0,z0x1,d1x3,d2x1]
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by omega)
     linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,hmin,ez,erz,hz.hw,z0x0,z0x1,d1x0,d1x2,d1x3,d2x1]
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by omega)
     linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,hmin,ez,ezr,z0x0,z0x1,d0x0,d1x3,d2x1]
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by omega)
     linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,hmin,ez,ezr,erz,z0x0,z0x1,d1x3,d2x1]
  ·rcases compatibleZero67x4 (mix) z0x0 (by omega) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,uk,hmin,ez,kz,kwz,z0x0,z0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.pay.pos,ut,uv,uk,hmin,ez,kz,kwz,z0x0,z0x1,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,uk,hmin,ez,kz,kwz,z0x1,d0x0,d0x1]

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by omega) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hK,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hmin,hg,z0x1,d0x0,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,hmin,hg,z0x1,d0x0,d1x0,d1x2]
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by omega) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,z0x0,z0x1,d0x0,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,z0x0,z0x1,d0x0,d1x2]
  ·rcases hf with d0x0|d0x0
   ·obtain ⟨d1x0,d1x1,d1x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by omega)
    linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,hmin,hg,z0x0,z0x1,d0x0,d1x2]
   ·obtain ⟨d1x0,d1x1,d1x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by omega)
    linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,z0x0,z0x1,d0x0,d1x2]
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[hmin,z0x0,d0x0]
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by omega) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,cm,hmin,ie,ef,gr,her,z0x0,z0x2,d0x1,d1x2]
    ·linarith only[hmin,d0x0,d1x0]
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by omega) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[hmin,d0x0,d1x0]
    ·linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,hmin,ie,gr,her,hw,z0x2,d0x0,d1x1]
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x3 (costs53 mix hp) z0x0 (by omega)
   linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,hmin,ie,gr,her,hw,z0x0,z0x2,d0x1]
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x4 (costs53 mix hp) z0x0 (by omega)
   linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,hmin,ie,gr,her,hw,z0x0,z0x1,d0x1]

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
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
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearPsi67 eqn eqn2 um67 ur67 (by omega) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,hs,lmu2,wax0,wax1,d0x0,d1x0,d2x1]
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,uv,hmin,hg,hk,hs,hL,wax0,wax1,d1x0,d2x1]
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,uv,hmin,hg,hk,hs,hL,wax1,d0x0,d3x0,d3x1]
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,uv,hmin,hg,hk,hs,hL,wax0,wax1,d2x0,d3x1]
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       linarith only[hmin,hg,d1x1,d3x0]
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       linarith only[hmin,hg,d1x1,d3x0]
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,hs,wax0,wax1,wax3,d1x0,d2x3]
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,uv,hmin,hg,hk,hs,wax0,wax1,wax3,d1x0,d2x3]
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,uv,hmin,hg,hk,hs,wax1,wax3,d0x0,d3x0,d3x3]
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,uv,hmin,hg,hk,hs,wax0,wax1,wax3,d2x0,d3x3]
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       linarith only[hmin,hg,d1x1,d3x0]
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       linarith only[hmin,hg,d1x1,d3x0]
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,hs,lmu2,wax0,wax3,d0x0,d1x0,d2x3]
     ·rcases nearDiv53 nuq2 with d2x0|⟨d2x0,d2x1⟩
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,hs,lmu2,wax3,d0x0,d2x0,d3x3]
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       linarith only[hmin,hg,d2x1,d3x0]
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,hs,lmu,wax0,wax3,d2x0,d3x3]
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,uv,hmin,hg,hk,hs,lmu2,wax0,wax3,d0x0,d2x0,d3x3]
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       linarith only[hmin,hg,d1x1,d3x0]
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       linarith only[hmin,hg,d1x1,d3x0]
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,ur,ue,hmin,hs,rv,lmu2,g0x0,wax2,d0x0,d2x2]
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,ur,ue,hmin,hs,rv,lmu2,g0x0,wax2,d0x0,d2x2]
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,ur,ue,hmin,hs,rv,lmu,g0x0,wax2,d1x0,d2x2]
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ur,ue,hmin,hs,rv,g0x0,wax0,wax2,d2x2]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with dy|dy
    ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,hmin,ut,av,cm,hk,hL,lmu2,g0x0,y2,y,d0x0,dy]
    ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,hmin,ut,av,cm,hk,lmu2,lmu,g0x0,y2,y,d0x0,dy]
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with dy|dy
     ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,hmin,un,ut,uv,av,cm,hk,lmu,g0x0,y2,y,d0x0,dy,d1x0]
     ·linarith only[h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,hmin,ut,uv,cm,hk,lmu,g0x0,y2,y,d0x0,dy,d1x0]
    ·rcases nu with d2x0|d2x0
     ·linarith only[h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,ue,cm,hmin,ie,hs,rv,lmu,g0x0,y2,y,d0x0,d2x0]
     ·linarith only[h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ur,ue,cm,hmin,hs,rv,g0x0,y2,y,d0x0,d1x0,d1x1,d2x0]

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=high.eq;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have extra:=mainY g0x0
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x2 (extra) wax0 (by omega)
    linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,la,hw,high.eq,wax0,wax1,wax2,d0x2]
   ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x3 (extra) wax0 (by omega)
    linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,la,high.eq,wax0,wax1,d0x1]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=compatibleMain67x4 (extra) wax0 (by omega)
    linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,la,high.eq,wax0,wax1,wax3,d0x3]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x5 (extra) wax0 (by omega)
    linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,la,high.eq,wax0,wax2,d0x2]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·linarith only[d0x0,d1x0]
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=compatibleMain67x6 (extra) wax0 (by omega)
      linarith only[h.q.hc,h.q.hv.2,h.bi,h.cz,h.pay.floor,uv,av,hmin,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d1x1,d2x2]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by omega)
     linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,hmin,ie,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0,d0x2,d0x3,d1x2]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by omega)
     linarith only[h.q.hc,h.q.he.2,h.bi,h.cz,ut,hmin,ie,lm,high.eq,high.w2,high.w5,g0x0,wax0,wax1,wax2,d0x0,d0x3,d1x2]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by omega)
     linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,d1x2]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by omega)
     linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,d1x2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·linarith only[d0x0,d1x0]
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by omega)
       linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,h.pay.floor,uv,av,hmin,ie,lm,high.eq,high.w2,g0x0,wax0,y7,d1x1,d2x1]
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by omega)
      linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,hmin,ie,high.eq,high.w2,g0x0,wax0,y7,d0x0,d0x2,d0x3,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by omega)
      linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,ut,hmin,lm,high.eq,high.w2,high.w5,g0x0,wax0,y7,d0x0,d0x3,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by omega)
      linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,y7,d0x0,d0x1,d0x3,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by omega)
      linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,y7,d0x0,d0x1,d0x3,d1x1]
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·linarith only[d0x0,d1x0]
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by omega)
       linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,h.pay.floor,uv,av,hmin,ie,lm,high.eq,high.w2,g0x0,wax1,ge8,d1x1,d2x1]
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by omega)
      linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,hmin,high.eq,high.w2,g0x0,wax1,ge8,d0x0,d0x1,d0x3,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by omega)
      linarith only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.cz,ut,hmin,ie,lm,high.eq,high.w2,high.w5,g0x0,wax1,ge8,d0x0,d0x3,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by omega)
      linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax1,ge8,d0x0,d0x1,d0x3,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by omega)
      linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax1,ge8,d0x0,d0x1,d0x3,d1x1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hL,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,la,high.eq,g0x0,g0x1,y,y2,d0x0]
   ·linarith only[h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,la,high.eq,g0x0,g0x1,y,y2,d0x0,d0x1]
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[d1x0,d2x0]
     ·linarith only[h.q.hL,h.q.hv.2,h.bi,h.cz,h.pay.floor,uv,av,hmin,ie,lm,high.eq,high.w2,g0x0,g0x1,y,y2,d0x0,d2x1]
    ·linarith only[h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,hmin,ie,high.eq,high.w2,g0x0,g0x1,y,y2,d0x0,d1x0,d1x2,d1x3]
    ·linarith only[h.q.hL,h.q.he.2,h.bi,h.cz,ut,hmin,ie,lm,high.eq,high.w2,high.w5,g0x0,g0x1,y,y2,d0x0,d1x0,d1x3]
    ·linarith only[h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,g0x1,y,y2,d0x0,d1x0,d1x1,d1x3]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,g0x1,y,y2,d0x0,d1x0,d1x1,d1x3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hL,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hmin,la,high.eq,g0x0,y,y2,d0x0]
   ·linarith only[h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hmin,la,high.eq,high.w2,g0x0,y,y2,d0x0,d0x1]
   ·linarith only[h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,av,cm,hmin,ie,lm,high.eq,high.w2,g0x0,y,y2,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,lm,la,high.eq,high.w2,g0x0,g0x1,y,y2]

theorem cashG512x68pd064f59e48:MixRules62 .psi 512 ⟨346687878,254712948,-353221312,71223179,218679732,-289886911,-53791087,0,6915982,579778823,5890756,8815699,-118299994,607655,11933907,0,1124029⟩ 10075684:=by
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
  ·rcases compatibleZero67x0 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,kwz,z0x0,z0x1,z0x3,d0x3]
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,kwz,z0x0,z0x1,z0x3,d0x3,d0x4]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[d0x0,d1x0]
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.floor,av,ezr,erz,z0x0,z0x1,d1x1,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.pay.floor,av,ezr,erz,z0x0,z0x1,d1x1,d2x1,d2x2]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[d1x0,d2x0]
     ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,av,ez,ezr,erz,z0x0,z0x1,d0x0,d2x1,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,av,ez,ezr,erz,z0x0,z0x1,d0x0,d2x1,d3x1,d3x2]
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x0,d1x1,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x0,d1x1,d2x1,d2x2]
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d1x0,d3x0]
      ·linarith only[d1x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,z0x0,z0x1,d1x0,d1x2,d1x3,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d2x1,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d1x0,d1x2,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d2x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,z0x0,z0x1,d1x0,d1x3,d2x1,d2x2]
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·linarith only[d1x0,d3x0]
      ·linarith only[d1x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d1x0,d4x0]
       ·linarith only[d1x1,d4x0]
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·linarith only[d1x0,d5x0]
        ·linarith only[d1x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,z0x0,z0x1,d1x0,d1x3,d2x1,d3x0,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,ezr,erz,z0x0,z0x1,d1x0,d1x3,d2x1,d3x0,d4x0,d5x1]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,ezr,erz,z0x0,z0x1,d1x0,d1x3,d2x1,d3x0,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,ezr,erz,z0x0,z0x1,d1x0,d1x3,d2x1,d3x0,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,ezr,erz,z0x0,z0x1,d1x0,d1x3,d2x1,d3x0,d4x0,d5x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x1,d3x0,d4x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d1x0,d1x3,d2x1,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x1,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x1,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d1x3,d2x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.limit,h.pay.pole.1,un,ez,ezr,erz,z0x0,z0x1,d1x3,d2x1,d2x2]
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,erz,z0x0,z0x1,d1x0,d1x2,d1x3,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,ut,ez,erz,z0x0,z0x1,d1x0,d1x2,d1x3,d2x1,d2x2]
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d1x0,d3x0]
      ·linarith only[d1x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d1x0,d4x0]
       ·linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d1x0,d1x3,d2x1,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d2x1,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,z0x0,z0x1,d1x0,d1x3,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d2x1,d4x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d1x0,d4x0]
       ·linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,re,ut,ezr,erz,z0x0,z0x1,d1x0,d2x1,d3x0,d3x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d2x1,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d1x0,d1x3,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x1,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,z0x0,z0x1,d1x0,d1x3,d2x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d1x0,d4x0]
       ·linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,re,ut,ezr,erz,z0x0,z0x1,d1x0,d1x3,d2x1,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d2x1,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,z0x0,z0x1,d1x0,d1x3,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,z0x0,z0x1,d1x0,d2x1,d4x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d1x0,d4x0]
       ·linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,re,ut,ezr,erz,z0x0,z0x1,d1x0,d1x3,d2x1,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d2x1,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d1x0,d1x3,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,z0x0,z0x1,d1x0,d2x1,d4x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x0,d1x3,d2x1,d2x2]
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d1x0,d3x0]
      ·linarith only[d1x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d1x0,d4x0]
       ·linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d1x0,d1x3,d2x1,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d2x1,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,z0x0,z0x1,d1x0,d1x3,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d2x1,d4x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d1x0,d4x0]
       ·linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,re,ut,ezr,erz,z0x0,z0x1,d1x0,d1x3,d2x1,d3x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d2x1,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,z0x0,z0x1,d1x0,d1x3,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x1,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,z0x0,z0x1,d1x0,d1x3,d2x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d1x0,d4x0]
       ·linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,re,ut,ezr,erz,z0x0,z0x1,d1x0,d1x3,d2x1,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d2x1,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,z0x0,z0x1,d1x0,d1x3,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x1,d4x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d1x0,d4x0]
       ·linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,re,ut,ezr,erz,z0x0,z0x1,d1x0,d1x3,d2x1,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d2x1,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d1x0,d1x3,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x1,d4x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.limit,h.pay.pole.1,un,ez,ezr,erz,z0x0,z0x1,d1x3,d2x1,d2x2]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[d0x0,d1x0]
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.floor,av,ez,ezr,erz,z0x0,z0x1,d1x1,d2x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[d1x0,d2x0]
     ·obtain ⟨d3x0,d3x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
      linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,av,ez,ezr,erz,z0x0,z0x1,d0x0,d2x1,d3x1]
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x0,d1x1,d2x1]
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d1x3,d2x1]
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,z0x0,z0x1,d1x3,d2x1]
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,erz,z0x0,z0x1,d1x0,d1x2,d1x3,d2x1]
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x0,d1x3,d2x1]
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,z0x0,z0x1,d1x3,d2x1]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[d0x0,d1x0]
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.floor,ez,ezr,erz,hz.hw,z0x0,z0x1,d1x1,d2x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[d1x0,d2x0]
     ·obtain ⟨d3x0,d3x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
      linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ez,ezr,erz,az,z0x0,z0x1,d0x0,d2x1,d3x1]
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x0,d1x1,d2x1]
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d1x3,d2x1]
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,z0x0,z0x1,d1x3,d2x1]
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,erz,z0x0,z0x1,d1x0,d1x2,d1x3,d2x1]
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x0,d1x3,d2x1]
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,z0x0,z0x1,d1x3,d2x1]
  ·rcases compatibleZero67x4 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,z0x0,z0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.pay.pos,ut,uv,uk,ez,kz,kwz,z0x0,z0x1,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,z0x1,d0x0,d0x1]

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
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,uk,cm,hg,ie,z0x1,d0x0,d1x1]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,cm,hg,ie,z0x1,d0x0,d1x0,d1x2]
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,z0x0,z0x1,d0x0,d1x1]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,z0x0,z0x1,d0x0,d1x2]
  ·rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     linarith only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,cm,hg,ie,z0x0,z0x1,d0x0,d2x2]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·linarith only[d1x0,d2x0]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      linarith only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,ie,z0x0,z0x1,d0x0,d1x0,d2x1,d3x2]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      linarith only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,ie,z0x0,z0x1,d0x0,d2x0,d2x1,d3x2]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      linarith only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,ie,z0x0,z0x1,d0x0,d2x0,d2x1,d3x2]
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,z0x0,z0x1,d0x0,d2x2]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·linarith only[d1x0,d2x0]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,z0x0,z0x1,d0x0,d1x0,d2x1,d3x2]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,z0x0,z0x1,d0x0,d2x0,d2x1,d3x2]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,z0x0,z0x1,d0x0,d2x0,d2x1,d3x2]
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[z0x0,d0x0]
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[h.q.he.1,h.b0,h.bi,h.so,h.cz,h.pay.pos,um,ut,cm,hg,ie,gr,z0x0,z0x2,d0x1,d1x2]
    ·linarith only[d0x0,d1x0]
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[d0x0,d1x0]
    ·linarith only[h.q.hL,h.b0,h.bi,h.cz,h.pay.floor,um,ut,uv,av,cm,ie,gr,her,hw,z0x2,d0x0,d1x1]
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x3 (costs53 mix hp) z0x0 (by decide)
   linarith only[h.q.hL,h.b0,h.bi,h.cz,h.pay.floor,um,ut,uv,av,cm,ie,gr,her,hw,z0x0,z0x2,d0x1]
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x4 (costs53 mix hp) z0x0 (by decide)
   linarith only[h.q.hL,h.q.hi,h.bi,h.cz,h.pay.floor,um,ut,uv,av,cm,ie,gr,her,hw,z0x0,z0x1,d0x1]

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
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearPsi67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,hL,wax1,d0x0,d2x0,d2x1]
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hs,hL,wax0,wax1,d1x0,d2x1]
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hs,hL,wax1,d0x0,d3x0,d3x1]
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hs,hL,wax1,d0x0,d3x0,d3x1]
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       linarith only[hg,d1x1,d3x0]
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       linarith only[hg,d1x1,d3x0]
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax1,wax3,d0x0,d2x0,d2x3]
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hs,wax0,wax1,wax3,d1x0,d2x3]
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hs,wax1,wax3,d0x0,d3x0,d3x3]
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hs,wax1,wax3,d0x0,d3x0,d3x3]
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       linarith only[hg,d1x1,d3x0]
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       linarith only[hg,d1x1,d3x0]
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax1,wax3,d0x0,d2x0,d2x3]
     ·rcases nearDiv53 nuq2 with d2x0|⟨d2x0,d2x1⟩
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax1,wax3,d0x0,d2x0,d3x3]
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       linarith only[hg,d2x1,d3x0]
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,wax3,d2x0,d3x3]
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,ie,hs,g0x0,wax1,wax3,d0x0,d1x0,d3x3]
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       linarith only[hg,d1x1,d3x0]
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       linarith only[hg,d1x1,d3x0]
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ur,ie,hs,lmu2,g0x0,wax2,d0x0,d2x2]
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ur,ie,hs,lmu2,g0x0,wax2,d0x0,d2x2]
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ur,ie,hs,lmu,g0x0,wax2,d1x0,d2x2]
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ur,ie,hs,g0x0,wax0,wax2,d2x2]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hs,hL,lmu2,g0x0,y2,y,d0x0,d1x0]
    ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hs,lmu2,lmu,g0x0,y2,y,d0x0,d1x0]
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·linarith only[h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,ie,hs,lmu,g0x0,y2,y,d0x0,d1x0,d2x0]
     ·linarith only[h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,cm,ie,hs,lmu2,g0x0,y2,y,d0x0,d1x0,d2x0]
    ·rcases nu with d2x0|d2x0
     ·linarith only[h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ur,cm,ie,hs,lmu,g0x0,y2,y,d0x0,d2x0]
     ·linarith only[h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ur,cm,ie,hs,g0x0,y2,y,d0x0,d1x0,d2x0]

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
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,la,hw,high.eq,wax0,wax1,wax2,d0x2]
   ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (230) with d1x0|d1x0
    ·rcases step53 r (460) with d2x0|d2x0
     ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax1,d0x1,d1x0,d2x0]
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,wax1,d0x1,d1x0,d2x0]
     ·rcases step53 r (462) with d3x0|d3x0
      ·linarith only[h.q.hv.1,h.b0,h.so,hg,ie,high.eq,wax0,d1x0,d2x2,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,uv,g0x0,wax0,wax1,d0x1,d2x0,d2x1,d3x0]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,wax3,d0x3]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases step53 r (358) with d1x0|d1x0
    ·rcases splitGap53 h.q.hp (by decide) (178) with d2x0|d2x0
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d2x0]
     ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,d1x0,d2x0]
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (179) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,hg,la,high.eq,wax0,wax2,d0x2,d1x0,d2x0,d3x0,d4x0]
       ·linarith only[h.q.he.2,hg,high.eq,wax0,d3x0,d4x1,d4x3]
      ·rcases step53 w (666) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,wax2,d0x2,d2x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,wax2,d0x2,d2x0,d4x0]
     ·rcases step53 k (333) with d3x0|d3x0
      ·rcases step53 e (0) with d4x0|d4x0
       ·linarith only[h.q.hv.1,h.b0,h.so,hg,ie,high.eq,wax0,d2x2,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax2,d0x2,d2x1,d2x2,d3x0,d4x0]
      ·rcases h.fix with d4x0|⟨d4x0,d4x1,d4x2⟩
       ·linarith only[d2x1,d4x0]
       ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
        ·linarith only[d2x1,d5x0]
        ·rcases step53 r (360) with d6x0|d6x0
         ·linarith only[hg,high.eq,wax0,d2x2,d3x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,um,high.eq,g0x0,wax0,wax2,d0x2,d3x0,d4x1,d5x1,d6x0]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·linarith only[d0x0,d1x0]
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
      rcases splitGap53 h.q.hp (by decide) (170) with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.floor,av,ie,lm,high.w2,g0x0,wax0,wax1,wax2,d1x1,d2x2,d3x0]
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·rcases splitGap53 h.modT (by decide) (170) with d5x0|d5x0
        ·rcases step53 p (658) with d6x0|d6x0
         ·rcases step53 a (1) with d7x0|d7x0
          ·linarith only[h.q.he.1,h.q.hi,un,high.eq,g0x0,wax0,d1x1,d3x0,d5x0,d6x0,d7x0]
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d8x0|d8x0
           ·linarith only[ay,d7x0,d8x0]
           ·rcases step53 k (426) with d9x0|d9x0
            ·linarith only[h.q.hv.1,un,ie,lm,high.eq,high.w5,g0x0,wax0,d1x1,d5x0,d6x0,d9x0]
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,ie,high.eq,g0x0,wax0,wax1,wax2,d1x1,d2x2,d4x0,d5x0,d6x0,d9x0]
         ·rcases step53 k (426) with d7x0|d7x0
          ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.cz,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,d1x1,d2x2,d3x0,d4x0,d5x0,d7x0]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,ie,high.eq,g0x0,wax0,wax1,wax2,d1x1,d2x2,d3x0,d4x0,d5x0,d7x0]
        ·rcases step53 k (426) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.cz,h.pay.floor,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,d1x1,d2x2,d3x0,d4x0,d6x0]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,wax2,d1x1,d2x2,d3x0,d4x0,d6x0]
       ·rcases splitGap53 h.q.hp (by decide) (171) with d5x0|d5x0
        ·linarith only[h.q.hc,h.bi,h.cz,h.pay.floor,um,uv,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d1x1,d2x2,d4x2,d5x0]
        ·linarith only[h.q.hc,h.q.he.1,h.bi,h.cz,h.pay.floor,uv,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,d1x1,d2x2,d4x0,d5x0]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases splitGap53 h.q.hp (by decide) (170) with d2x0|d2x0
     ·linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.bi,h.cz,ut,ie,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0,d0x3,d1x2,d2x0]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,d1x2,d2x0]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,d1x2,d2x0]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d2x0,d2x1]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,d1x2]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,d1x2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·linarith only[d0x0,d1x0]
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,y7,d1x1,d2x1]
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,high.w2,g0x0,wax0,y7,d0x0,d0x1,d0x3,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,ut,ie,lm,high.w2,high.w5,g0x0,wax0,y7,d0x0,d0x1,d0x3,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,d0x0,d0x1,d0x3,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,d0x0,d0x1,d0x3,d1x1]
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·linarith only[d0x0,d1x0]
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8,d1x1,d2x1]
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,high.w2,g0x0,wax1,ge8,d0x0,d0x1,d0x3,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,ut,ie,lm,high.w2,high.w5,g0x0,wax1,ge8,d0x0,d0x1,d0x3,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,d0x0,d0x1,d0x3,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,d0x0,d0x1,d0x3,d1x1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,la,high.eq,g0x0,g0x1,y,y2,d0x0]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,la,high.eq,g0x0,g0x1,y,y2,d0x0,d0x1]
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[d1x0,d2x0]
     ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,y2,d0x0,d2x1]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,high.w2,g0x0,g0x1,y,y2,d0x0,d1x0,d1x1,d1x3]
    ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,ut,ie,lm,high.w2,high.w5,g0x0,g0x1,y,y2,d0x0,d1x0,d1x1,d1x3]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y,y2,d0x0,d1x0,d1x1,d1x3]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y,y2,d0x0,d1x0,d1x1,d1x3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,la,high.eq,g0x0,g0x1,y,y2,d0x0]
   ·linarith only[h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,lm,la,high.eq,high.w2,g0x0,g0x1,y,y2,d0x1]
   ·linarith only[h.q.hL,h.q.he.1,h.q.ha,h.bi,h.cz,h.pay.pole.1,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,y2,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,lm,la,high.eq,high.w2,g0x0,g0x1,y,y2]

theorem cashG1024x68pd56d6aff98:MixRules62 .psi 1024 ⟨345928984,254966047,-353460754,71059999,219039946,-290083945,-53029616,0,5650332,5000,5894338,8706626,-118215744,100,11885160,0,984813⟩ 10302964:=by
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
  ·rcases compatibleZero67x0 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,kwz,z0x0,z0x1,z0x3,d0x3]
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,kwz,z0x0,z0x1,z0x3,d0x3,d0x4]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[d0x0,d1x0]
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases splitGap53 h.modT (by decide) (514) with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.floor,ezr,erz,hz.hw,z0x0,z0x1,d1x1,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.floor,ez,ezr,erz,az,hz.hw,z0x0,z0x1,d2x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.pay.floor,av,ez,ezr,erz,z0x0,z0x1,d1x1,d2x1,d2x2]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[d1x0,d2x0]
     ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ez,ezr,erz,az,z0x0,z0x1,d0x0,d2x1,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,ez,ezr,erz,az,z0x0,z0x1,d0x0,d2x1,d3x1,d3x2]
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x0,d1x1,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x0,d1x1,d2x1,d2x2]
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d1x3,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,z0x0,z0x1,d1x0,d1x3,d2x1,d2x2]
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,z0x0,z0x1,d1x3,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.limit,h.pay.pole.1,un,ez,ezr,erz,z0x0,z0x1,d1x3,d2x1,d2x2]
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,erz,z0x0,z0x1,d1x0,d1x2,d1x3,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,ut,ez,erz,z0x0,z0x1,d1x0,d1x2,d1x3,d2x1,d2x2]
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d1x0,d3x0]
      ·linarith only[d1x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d2x1,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,z0x0,z0x1,d1x0,d1x3,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x0,d1x3,d2x1,d2x2]
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,z0x0,z0x1,d1x3,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.limit,h.pay.pole.1,un,ez,ezr,erz,z0x0,z0x1,d1x3,d2x1,d2x2]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[d0x0,d1x0]
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.floor,av,ez,ezr,erz,z0x0,z0x1,d1x1,d2x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[d1x0,d2x0]
     ·obtain ⟨d3x0,d3x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
      linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ez,ezr,erz,az,z0x0,z0x1,d0x0,d2x1,d3x1]
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x0,d1x1,d2x1]
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d1x3,d2x1]
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,z0x0,z0x1,d1x3,d2x1]
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,erz,z0x0,z0x1,d1x0,d1x2,d1x3,d2x1]
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x0,d1x3,d2x1]
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,z0x0,z0x1,d1x3,d2x1]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[d0x0,d1x0]
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.floor,ez,ezr,erz,hz.hw,z0x0,z0x1,d1x1,d2x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[d1x0,d2x0]
     ·obtain ⟨d3x0,d3x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
      linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ez,ezr,erz,az,z0x0,z0x1,d0x0,d2x1,d3x1]
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x0,d1x1,d2x1]
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d1x3,d2x1]
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,z0x0,z0x1,d1x3,d2x1]
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,erz,z0x0,z0x1,d1x0,d1x2,d1x3,d2x1]
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x0,d1x3,d2x1]
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,z0x0,z0x1,d1x3,d2x1]
  ·rcases compatibleZero67x4 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,z0x0,z0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.pay.pos,ut,uv,uk,ez,kz,kwz,z0x0,z0x1,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,z0x1,d0x0,d0x1]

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
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,uk,cm,hg,z0x1,d0x0,d1x1]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,cm,hg,z0x1,d0x0,d1x0,d1x2]
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,z0x0,z0x1,d0x0,d1x1]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,z0x0,z0x1,d0x0,d1x2]
  ·rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,cm,hg,z0x0,z0x1,d0x0,d2x2]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·linarith only[d1x0,d2x0]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,z0x0,z0x1,d0x0,d1x0,d2x1,d3x2]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,z0x0,z0x1,d0x0,d2x0,d2x1,d3x2]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      linarith only[h.q.hL,h.q.he.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,ie,z0x0,z0x1,d0x0,d2x0,d2x1,d3x2]
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,z0x0,z0x1,d0x0,d2x2]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·linarith only[d1x0,d2x0]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,z0x0,z0x1,d0x0,d1x0,d2x1,d3x2]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,z0x0,z0x1,d0x0,d2x0,d2x1,d3x2]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,z0x0,z0x1,d0x0,d2x0,d2x1,d3x2]
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[z0x0,d0x0]
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,cm,gr,her,z0x0,z0x2,d0x1,d1x2]
    ·linarith only[d0x0,d1x0]
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[d0x0,d1x0]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.b0,h.bi,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,gr,her,hw,z0x2,d0x0,d1x1]
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x3 (costs53 mix hp) z0x0 (by decide)
   linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.b0,h.bi,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,gr,her,hw,z0x0,z0x2,d0x1]
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x4 (costs53 mix hp) z0x0 (by decide)
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,gr,her,hw,z0x0,z0x1,d0x1]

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
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearPsi67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,hL,wax1,d0x0,d2x0,d2x1]
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      linarith only[h.q.hc,h.q.he.2,h.bi,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hk,hs,hL,wax0,wax1,d1x0,d2x1]
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       linarith only[h.q.hc,h.q.he.2,h.bi,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hk,hs,hL,wax1,d0x0,d3x0,d3x1]
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       linarith only[h.q.hc,h.q.he.2,h.bi,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hk,hs,hL,wax1,d0x0,d3x0,d3x1]
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       linarith only[hg,d1x1,d3x0]
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       linarith only[hg,d1x1,d3x0]
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax1,wax3,d0x0,d2x0,d2x3]
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      linarith only[h.q.hc,h.q.he.2,h.bi,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hk,hs,wax0,wax1,wax3,d1x0,d2x3]
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       linarith only[h.q.hc,h.q.he.2,h.bi,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hk,hs,wax1,wax3,d0x0,d3x0,d3x3]
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       linarith only[h.q.hc,h.q.he.2,h.bi,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hk,hs,wax1,wax3,d0x0,d3x0,d3x3]
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       linarith only[hg,d1x1,d3x0]
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       linarith only[hg,d1x1,d3x0]
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax1,wax3,d0x0,d2x0,d2x3]
     ·rcases nearDiv53 nuq2 with d2x0|⟨d2x0,d2x1⟩
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax1,wax3,d0x0,d2x0,d3x3]
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       linarith only[hg,d2x1,d3x0]
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,wax3,d2x0,d3x3]
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       linarith only[h.q.hc,h.q.he.2,h.bi,h.so,h.cz,h.pay.pos,ut,uv,ie,hk,hs,g0x0,wax1,wax3,d0x0,d1x0,d3x3]
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       linarith only[hg,d1x1,d3x0]
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       linarith only[hg,d1x1,d3x0]
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,ue,hs,rv,lmu2,g0x0,wax2,d0x0,d2x2]
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,ue,hs,rv,lmu2,g0x0,wax2,d0x0,d2x2]
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,ue,hs,rv,lmu,g0x0,wax2,d1x0,d2x2]
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 w (0) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,re,uk,ue,hk,g0x0,wax0,wax2,d2x2,d3x0,d4x0]
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·rcases step53 i (0) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,hs,g0x0,wax0,wax2,d2x2,d4x0,d5x0,d6x0]
         ·linarith only[h.q.hc,h.q.he.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,re,hk,g0x0,wax0,wax2,d2x2,d3x0,d5x0,d6x0]
        ·rcases h.cash67 with d6x0|⟨d6x0,d6x1⟩
         ·linarith only[d5x1,d6x0]
         ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pos,uk,ur,hk,g0x0,wax0,wax2,d2x2,d3x0,d5x0,d5x2,d6x1]
      ·have vr:=hv d3x0
       rcases nearDiv53 nuq2 with d4x0|⟨d4x0,d4x1⟩
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,hs,g0x0,wax0,wax2,d0x0,d2x2,d3x0,d3x5,d4x0]
       ·rcases splitGap53 h.q.hp (by decide) (0) with d5x0|d5x0
        ·linarith only[h.q.he.2,vr,d5x0]
        ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,hs,g0x0,wax0,wax2,d2x2,d3x0,d3x5,d5x0]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hs,hL,lmu2,g0x0,y2,y,d0x0,d1x0]
    ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hs,lmu2,lmu,g0x0,y2,y,d0x0,d1x0]
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,ie,hs,lmu,g0x0,y2,y,d0x0,d1x0,d2x0]
     ·linarith only[h.q.he.2,h.bi,h.so,h.cz,h.pay.pos,ut,uv,cm,ie,hk,hs,lmu2,g0x0,y2,y,d0x0,d1x0,d2x0]
    ·rcases nu with d2x0|d2x0
     ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,ue,cm,hs,rv,lmu,g0x0,y2,y,d1x1,d2x0]
     ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,uv,ue,cm,hs,rv,g0x0,y2,y,d1x0,d1x1,d2x0]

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
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,la,hw,high.eq,wax0,wax1,wax2,d0x2]
   ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax1,d0x1]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax1,wax3,d0x3]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax2,d0x2]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·linarith only[d0x0,d1x0]
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
      linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,uv,av,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d1x1,d2x2]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0,d0x2,d0x3,d1x2]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     linarith only[h.q.hc,h.q.he.2,h.bi,h.cz,ut,ie,lm,high.eq,high.w2,high.w5,g0x0,wax0,wax1,wax2,d0x0,d0x3,d1x2]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,d1x2]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,d1x2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·linarith only[d0x0,d1x0]
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,uv,av,lm,high.eq,high.w2,g0x0,wax0,y7,d1x1,d2x1]
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax0,y7,d0x0,d0x2,d0x3,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.cz,ut,ie,lm,high.eq,high.w2,high.w5,g0x0,wax0,y7,d0x0,d0x3,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,d0x0,d0x1,d0x3,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,d0x0,d0x1,d0x3,d1x1]
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·linarith only[d0x0,d1x0]
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,uv,av,lm,high.eq,high.w2,g0x0,wax1,ge8,d1x1,d2x1]
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax1,ge8,d0x0,d0x2,d0x3,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.cz,ut,ie,lm,high.eq,high.w2,high.w5,g0x0,wax1,ge8,d0x0,d0x3,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,d0x0,d0x1,d0x3,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,d0x0,d0x1,d0x3,d1x1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,g0x0,g0x1,y,y2,d0x0]
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,g0x0,g0x1,y,y2,d0x0,d0x1]
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[d1x0,d2x0]
     ·linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,uv,av,lm,high.eq,high.w2,g0x0,g0x1,y,y2,d0x0,d2x1]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,high.w2,g0x0,g0x1,y,y2,d0x0,d1x0,d1x2,d1x3]
    ·linarith only[h.q.hL,h.q.he.2,h.bi,h.cz,ut,ie,lm,high.eq,high.w2,high.w5,g0x0,g0x1,y,y2,d0x0,d1x0,d1x3]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y,y2,d0x0,d1x0,d1x1,d1x3]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y,y2,d0x0,d1x0,d1x1,d1x3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,g0x0,g0x1,y,y2,d0x0]
   ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,av,lm,la,high.eq,g0x0,g0x1,y,y2,d0x0,d0x1]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.q.ha,h.bi,h.cz,h.pay.pole.1,h.pay.floor,av,lm,high.eq,high.w2,g0x0,g0x1,y,y2,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y,y2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
