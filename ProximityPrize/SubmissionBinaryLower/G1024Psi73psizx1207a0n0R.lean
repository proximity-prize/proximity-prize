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
theorem G1024Psi73psizx1207a0n0R:JRulesB72 .z .psi 1024 ⟨152765399040000,140356638760960,-145234332876800,29716005781816,88208161898184,-117924167680000,-18393760243400,0,90599800631443,0,2153724116992,10399800414208,-52847256446202,0,4219240506964,375910196338,131839727744⟩ 4202920877618 0:=by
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
   ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.bi,h.q.hi,h.pay.pos,h.pay.pole.1,h.q.hv.1,z0x1,z0x2,z0x3,d0x3,bzero]
   ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.bi,h.q.hi,h.pay.pos,h.pay.pole.1,h.q.hv.1,z0x1,z0x2,z0x3,d0x4,bzero]
  ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[d1x1,hz.hw,ez,az,h.q.hr,h.q.hc,h.bi,erz,h.q.hv.1,bone,ezr,h.q.hL,h.q.hX,z0x1,d0x1,d1x0,z0x0]
    ·linarith only[rb,h.limit,ez,ezr,h.q.hv.2,h.q.hc,h.bi,d1x1,d1x0,ut,h.q.hL,h.q.hX,z0x1,d0x1,h.q.hi,bzero,z0x0]
    ·linarith only[d1x3,erz,h.q.hv.1,h.q.hi,h.q.hc,h.bi,hz.hw,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,d0x1,h.limit,bzero,z0x0]
    ·rcases h.zero66 with d2x0|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d2x0,d1x0]
     ·exfalso;linarith only[d1x1,d2x0]
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·linarith only[h.limit,erz,h.q.he.1,h.q.hr,d1x0,h.q.hc,h.bi,h.q.hi,d3x0,h.q.hv.1,ut,h.q.hL,h.q.hX,z0x1,d0x1,bzero,z0x0]
      ·linarith only[h.limit,d3x1,re,erz,h.q.hi,h.q.hc,h.bi,d1x0,ezr,ut,h.q.hL,h.q.hX,z0x1,d0x1,h.q.hr,bzero,z0x0]
      ·linarith only[d1x3,d3x0,erz,h.q.hi,h.q.hc,h.bi,d1x0,h.q.ha,h.q.hv.1,ut,h.q.hL,h.q.hX,z0x1,d0x1,h.q.hr,bzero,z0x0]
      ·linarith only[d3x0,erz,re,h.q.hi,h.q.hc,h.bi,d1x0,h.limit,ezr,ut,h.q.hL,h.q.hX,z0x1,d0x1,h.q.hr,bzero,z0x0]
      ·linarith only[d3x0,erz,h.q.hi,h.limit,re,h.q.hc,h.bi,d1x0,h.q.hv.1,ut,h.q.hL,h.q.hX,z0x1,d0x1,h.q.hr,bzero,z0x0]
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·linarith only[d2x0,d1x0,h.q.he.1,h.q.hv.1,h.q.hc,h.bi,h.q.hr,d3x0,h.q.hi,ut,h.q.hL,h.q.hX,z0x1,d0x1,erz,bzero,z0x0]
      ·linarith only[d2x0,d3x1,h.q.hv.1,h.q.hi,h.q.hr,h.q.hc,h.bi,h.q.he.1,ezr,ut,h.q.hL,h.q.hX,z0x1,d0x1,erz,bzero,z0x0]
      ·linarith only[d1x3,d3x0,h.q.hr,h.q.hv.1,h.q.hi,h.q.hc,h.bi,h.q.he.1,ezr,ut,h.q.hL,h.q.hX,z0x1,d0x1,erz,bzero,z0x0]
      ·linarith only[d3x0,h.q.hi,h.q.hv.1,h.q.hr,h.q.hc,h.bi,h.q.he.1,d2x0,ezr,ut,h.q.hL,h.q.hX,z0x1,d0x1,erz,bzero,z0x0]
      ·linarith only[d3x0,d2x0,h.q.hi,h.q.hv.1,re,h.q.hc,h.bi,d1x0,h.q.hr,ut,h.q.hL,h.q.hX,z0x1,d0x1,erz,bzero,z0x0]
    ·linarith only[d1x3,d1x0,h.q.hv.1,re,d1x2,h.q.hc,h.bi,erz,h.q.hi,ut,h.q.hL,h.q.hX,z0x1,d0x1,bzero,z0x0]
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·exfalso;linarith only[h.so,hz.hw,h.q.he.1,d2x0,h.q.hv.2,h.b0,az,h.q.hv.1,z0x0]
     ·exfalso;linarith only[d2x0,d1x0]
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d3x0,d1x1]
      ·linarith only[h.limit,h.q.hi,h.q.hv.1,h.q.hr,h.q.hc,h.bi,d3x0,erz,d1x0,ut,h.q.hL,h.q.hX,z0x1,d0x1,h.q.he.1,bzero,z0x0]
      ·linarith only[h.limit,d3x1,erz,h.q.hi,h.q.he.1,h.q.hc,h.bi,ut,ezr,h.q.hr,h.q.hv.1,h.q.hL,h.q.hX,z0x1,d0x1,bzero,z0x0]
      ·linarith only[d1x3,d3x0,h.q.hv.1,h.q.hr,h.q.hc,h.bi,erz,h.q.hi,hz.hw,d1x0,ut,h.q.hL,h.q.hX,z0x1,d0x1,bzero,z0x0]
      ·linarith only[d3x0,ezr,h.q.hi,h.q.hr,h.q.hc,h.bi,erz,h.limit,re,d1x0,ut,h.q.hL,h.q.hX,z0x1,d0x1,bzero,z0x0]
      ·linarith only[d3x0,h.limit,h.q.hr,h.q.hv.1,h.q.hc,h.bi,erz,h.q.hi,re,d1x0,ut,h.q.hL,h.q.hX,z0x1,d0x1,bzero,z0x0]
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d1x0,d2x0]
     ·exfalso;linarith only[d2x0,d1x1]
     ·linarith only[h.limit,d2x0,h.q.he.1,h.q.hi,h.q.hc,h.bi,d1x0,h.q.hr,h.q.hv.1,ut,h.q.hL,h.q.hX,z0x1,d0x1,erz,bzero,z0x0]
     ·linarith only[h.limit,d2x1,h.q.he.1,ut,h.q.hc,h.bi,ezr,erz,h.q.hi,h.q.hr,h.q.hv.1,h.q.hL,h.q.hX,z0x1,d0x1,bzero,z0x0]
     ·linarith only[d1x3,d2x0,hz.hw,h.q.hr,h.q.hc,h.bi,erz,h.q.hi,d1x0,ut,h.q.hL,h.q.hX,z0x1,d0x1,h.q.hv.1,bzero,z0x0]
     ·linarith only[d2x0,h.q.hi,re,h.q.hr,h.q.hc,h.bi,erz,h.limit,d1x0,ut,h.q.hL,h.q.hX,z0x1,d0x1,ezr,bzero,z0x0]
     ·linarith only[d2x0,re,h.limit,h.q.hr,h.q.hc,h.bi,erz,h.q.hi,d1x0,ut,h.q.hL,h.q.hX,z0x1,d0x1,h.q.hv.1,bzero,z0x0]
   ·linarith only[hz.hw,ezr,h.q.hc,h.bi,h.q.hv.1,erz,um,bone,rb,h.q.hL,h.q.hX,z0x1,d0x2,ez,bzero,z0x0]
  ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[d1x1,hz.hw,ez,az,h.q.hr,h.q.hc,h.bi,erz,h.q.hv.1,bone,ezr,h.q.hL,h.q.hX,z0x1,d0x1,d1x0,z0x0]
    ·linarith only[rb,h.limit,ez,ezr,h.q.hv.2,h.q.hc,h.bi,d1x1,d1x0,ut,h.q.hL,h.q.hX,z0x1,d0x1,h.q.hi,bzero,z0x0]
    ·linarith only[d1x3,erz,h.q.hv.1,h.q.hi,h.q.hc,h.bi,hz.hw,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,d0x1,h.limit,bzero,z0x0]
    ·linarith only[d1x3,ezr,ez,erz,h.q.hc,h.bi,h.q.hi,h.pay.pole.1,un,re,h.q.hL,h.q.hX,z0x1,d0x1,h.limit,bzero,z0x0]
    ·linarith only[d1x3,d1x0,h.q.hv.1,re,d1x2,h.q.hc,h.bi,erz,h.q.hi,ut,h.q.hL,h.q.hX,z0x1,d0x1,bzero,z0x0]
    ·linarith only[d1x3,rb,ez,ezr,h.pay.pole.1,h.q.hc,h.bi,h.limit,un,re,h.q.hL,h.q.hX,z0x1,d0x1,h.q.hi,bzero,z0x0]
    ·linarith only[d1x3,erz,ez,ezr,un,h.q.hc,h.bi,h.limit,h.pay.pole.1,re,h.q.hL,h.q.hX,z0x1,d0x1,h.q.hi,bzero,z0x0]
  ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·linarith only[rb,hz.hw,ezr,h.q.hc,h.bi,h.q.hv.1,erz,um,bone,h.q.hL,h.q.hX,z0x1,d0x1,ez,bzero,z0x0]
  ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[ez,kwz,h.q.hc,h.bi,h.q.hi,uk,h.pay.pos,uv,ut,h.q.hL,d0x1,z0x1,d0x2,kz,bzero,z0x0]
   ·linarith only[ez,kwz,h.q.hc,h.bi,h.q.hi,uk,h.pay.pos,uv,ut,h.q.hL,h.q.hX,z0x1,d0x2,kz,bzero,z0x0]
   ·linarith only[ez,kwz,h.q.hc,h.bi,h.q.hi,uk,h.pay.pos,uv,ut,h.q.hL,h.q.hX,z0x1,d0x1,kz,bzero,d0x0]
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
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.q.hi,d1x0,h.q.he.2,h.q.hK,h.q.hc,h.bi,h.q.hv.2,h.pay.pos,uv,ut,h.q.hL,h.q.hX,z0x1,d0x1,bzero,hg]
    ·linarith only[z0x0,d1x0,h.q.he.2,h.so,h.q.hv.1,h.q.hc,h.b0,h.q.hi,av,h.pay.pos,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,d0x1,bzero,hg]
   ·linarith only[h.so,z0x0,h.q.hv.2,h.q.hi,her,h.q.hc,h.b0,h.q.he.2,h.pay.pos,uv,ut,h.q.hL,h.q.hX,z0x1,d0x2,bzero,cm]
   ·exfalso;linarith only[z0x0,d0x0]
   ·exfalso;linarith only[z0x0,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[z0x0,d0x0]
   ·linarith only[h.so,z0x0,h.q.hv.2,h.q.hi,her,h.q.hc,h.b0,h.q.he.2,h.pay.pos,uv,ut,h.q.hL,h.q.hX,z0x1,d0x2,bzero,cm]
   ·exfalso;linarith only[z0x0,d0x0]
   ·exfalso;linarith only[z0x0,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·linarith only[h.pay.pos,h.so,ie,h.q.he.2,her,h.q.hc,h.b0,cm,h.q.hi,uv,ut,d0x1,h.q.hX,z0x2,d0x2,bzero,d0x0]
   ·linarith only[hw,h.pay.floor,ie,h.q.he.2,her,h.q.hc,h.bi,av,cm,h.q.hi,uv,ut,h.q.hL,h.q.hX,z0x2,d0x1,bzero,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·exfalso;linarith only[d0x0,z0x0]
   ·linarith only[hw,h.pay.floor,ie,av,h.q.he.2,her,h.q.hc,h.bi,ut,cm,uv,h.q.hi,h.q.hL,h.q.hX,z0x2,d0x1,bzero,z0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·exfalso;linarith only[d0x0,z0x0]
   ·linarith only[hw,h.pay.floor,ie,av,h.q.he.2,her,h.q.hc,h.bi,uv,cm,h.q.hi,ut,h.q.hL,h.q.hX,z0x1,d0x1,bzero,z0x0]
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
   have jlz : L<0 ∨ (2*1024≤L ∧ L<4*1024) ∨ 6*1024≤L:=by
     have hh:=jlog rfl g0x0
     clear * - hh
     omega
   simp only[TSpec62,psiSpec,JSpec72,zSpec72,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·obtain ⟨d0x0,d0x1⟩:=mixCell
    rcases nu with d1x0|d1x0
    ·have d2x0:=d1x0
     linarith only[hk,h.q.hi,h.so,h.q.hv.1,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pos,h.pay.pole.1,un,d0x0,hX,wax1,d0x1,lmu,bzero,hg]
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·have d3x0:=d1x0
      linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,h.q.he.2,h.pay.pos,uv,ut,d0x0,hX,wax1,d0x1,lmu,bzero,hg]
     ·have d3x0:=d1x0
      exfalso;linarith only[d2x1,d0x0,hg]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    rcases nu with d1x0|d1x0
    ·have d2x0:=d1x0
     linarith only[hk,h.q.hi,h.so,h.q.hv.1,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pos,h.pay.pole.1,un,wax3,d0x0,hg,d0x3,xmu,bzero,wax1]
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·have d3x0:=d1x0
      linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,h.q.he.2,h.pay.pos,uv,ut,wax3,d0x0,hg,d0x3,xmu,bzero,wax1]
     ·have d3x0:=d1x0
      exfalso;linarith only[d2x1,d0x0,hg]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    rcases nu with d1x0|d1x0
    ·have d2x0:=d1x0
     linarith only[hk,h.q.hi,h.so,h.q.hv.1,d0x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pos,h.pay.pole.1,un,hg,d1x0,xmu,d0x3,lmu,bzero,wax3]
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·have d3x0:=d1x0
      have d4x0:=d1x0
      rcases splitGap53 h.q.hp (by decide) (255) with d5x0|d5x0
      ·rcases step53 k (169) with d6x0|d6x0
       ·exfalso;linarith only[hk,d6x0,h.b0,h.q.hv.2,d2x0,d1x0,h.so,h.q.hv.1]
       ·rcases h.cash67 with d7x0|⟨d7x0,d7x1⟩
        ·linarith only[d6x0,hk,h.q.he.2,lmu,wax0,h.q.hc,h.bi,d5x0,h.pay.pos,d7x0,ut,hg,d1x0,xmu,d0x3,h.q.hv.2,bzero,wax3]
        ·linarith only[d7x1,hk,h.q.he.2,d5x0,lmu,wax0,h.q.hc,h.bi,h.q.hv.2,av,d6x0,hg,d1x0,xmu,d0x3,ut,um,bzero,wax3]
      ·rcases step53 k (172) with d6x0|d6x0
       ·rcases h.vCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4,d7x5⟩
        ·linarith only[hk,d5x0,ut,wax2,h.q.hc,h.b0,h.so,h.pay.pos,h.q.he.2,cm,d7x0,wax1,d0x3,h.q.hi,uv,bzero,wax3]
        ·have vr:=hv d7x0
         exfalso;linarith only[d7x3,hk,d7x0,h.q.hi,ie,d6x0,d5x0]
       ·linarith only[d6x0,hk,h.q.hv.2,h.q.hi,wax2,h.q.hc,h.bi,h.q.he.2,h.pay.pos,uv,ut,cm,wax1,d0x3,d5x0,bzero,wax3]
     ·have d3x0:=d1x0
      exfalso;linarith only[d2x1,d0x0,hg]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    rcases nu with d1x0|d1x0
    ·linarith only[hk,h.q.hi,h.so,rv,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pos,h.pay.pole.1,ut,re,cm,d0x2,xmu,lmu,bzero,wax2]
    ·have d2x0:=d1x0
     have d3x0:=d1x0
     rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
     ·rcases jlz with d5x0|⟨d5x0,d5x1⟩|d5x0
      ·exfalso;linarith only[d5x0,wax0]
      ·exfalso;linarith only[d5x1,wax0]
      ·rcases nearDiv53 nuq with d6x0|⟨d6x0,d6x1⟩
       ·linarith only[h.so,hk,h.q.hi,d4x0,d1x0,h.q.hc,h.b0,h.q.he.2,h.pay.pos,ut,wax1,cm,d0x2,d5x0,d6x0,um,bzero,wax2]
       ·have d7x0:=d6x0
        have d7x1:=d6x1
        have d8x0:=d6x0
        have d8x1:=d6x1
        rcases step53 k (0) with d9x0|d9x0
        ·rcases h.uCases with d10x0|⟨d10x0,d10x1,d10x2,d10x3,d10x4⟩
         ·linarith only[re,d10x0,h.q.hv.1,h.q.hi,h.q.hc,hk,h.so,h.pay.pos,ut,wax1,cm,d0x2,d5x0,d9x0,h.b0,bzero,wax2]
         ·linarith only[um,d10x4,d10x1,h.q.hc,h.bi,h.q.he.2,ie,h.pay.pos,d10x3,d9x0,wax1,cm,d0x2,d5x0,hk,bzero,wax2]
        ·linarith only[hk,re,d4x0,h.q.hc,h.bi,h.q.hi,h.pay.pos,ut,wax1,cm,d0x2,d5x0,d9x0,h.q.he.2,ue,bzero,wax2]
     ·have vr:=hv d4x0
      rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
      ·linarith only[h.so,hk,h.q.hv.2,d1x0,h.q.hc,h.b0,h.q.hi,h.q.he.2,h.pay.pos,uv,ut,wax1,cm,d0x2,wax0,d5x0,bzero,wax2]
      ·have d6x0:=d5x0
       have d6x1:=d5x1
       have d7x0:=d5x0
       have d7x1:=d5x1
       rcases jlz with d8x0|⟨d8x0,d8x1⟩|d8x0
       ·exfalso;linarith only[d8x0,wax0]
       ·exfalso;linarith only[d8x1,wax0]
       ·rcases splitGap53 h.q.hp (by decide) (0) with d9x0|d9x0
        ·exfalso;linarith only[vr,h.q.he.2,d9x0]
        ·linarith only[d9x0,ie,h.q.hi,h.q.hc,h.b0,h.so,h.pay.pos,uv,ut,wax1,cm,d0x2,d8x0,hk,h.q.he.2,bzero,wax2]
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·linarith only[hk,h.q.hi,h.so,h.q.hv.1,d0x0,av,h.b0,h.q.he.2,cm,h.pay.pos,h.pay.pole.1,un,y2,hX,y,hL,lmu2,d1x0,bzero,g0x0]
    ·linarith only[cm,hk,d1x0,h.q.hv.1,d0x0,h.so,h.b0,h.pay.pole.1,h.q.he.2,h.q.hi,un,y,h.pay.pos,xmu,lmu2,xmu2,y2,av,bzero,g0x0]
   ·rcases nu with d1x0|d1x0
    ·linarith only[cm,hk,d0x0,rv,d1x0,h.so,h.b0,h.pay.pole.1,h.q.he.2,h.q.hi,ut,y2,h.pay.pos,lmu,re,y,xmu,av,bzero,g0x0]
    ·linarith only[h.so,hk,h.q.hi,d0x0,h.q.he.2,h.b0,cm,h.pay.pos,uv,ut,y2,rv,xmu2,y,lmu2,d1x0,ue,bzero,g0x0]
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
  ·have jlz : L<0 ∨ (2*1024≤L ∧ L<4*1024) ∨ 6*1024≤L:=by
     have hh:=jlog rfl g0x0
     clear * - hh
     omega
   have oneAll:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainJ g0x0)
   simp only[JSpec72,zSpec72,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.q.hv.2,wax0,h.b0,hw,h.so,high.eq,hg]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    linarith only[hw,h.q.hv.1,ut,av,la,h.q.he.2,h.q.hc,h.b0,h.so,hg,high.eq,h.pay.pos,wax1,h.q.hX,wax2,d0x2,bzero,wax0]
   ·obtain ⟨d0x0,d0x1⟩:=mixCell
    rcases splitGap53 h.q.hp (by decide) (460) with d1x0|d1x0
    ·linarith only[d1x0,high.eq,h.q.he.2,h.q.hv.1,h.q.ha,h.q.hc,h.b0,h.pay.pos,hg,la,av,ut,h.q.hL,h.q.hX,wax1,d0x1,bzero,wax0]
    ·linarith only[h.pay.pos,d1x0,high.eq,h.q.hi,h.q.he.2,la,h.q.hc,h.b0,wax0,av,hg,ut,h.q.hL,h.q.hX,wax1,d0x1,bzero]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    linarith only[h.b0,high.eq,h.q.hv.1,la,h.q.hi,h.q.hc,h.q.he.2,h.pay.pos,hg,av,h.pay.pole.1,ut,wax1,wax2,wax3,d0x3,bzero,wax0]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    linarith only[h.q.hv.1,h.q.hi,av,la,high.eq,h.q.hc,h.b0,h.pay.pos,hg,h.q.he.2,h.pay.pole.1,ut,h.q.hL,wax1,wax2,d0x2,bzero,wax0]
   ·obtain ⟨d0x0,d0x1,d0x2,_⟩:=mixCell
    rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·linarith only[d1x1,av,h.q.hv.2,high.w2,lm,g0x0,h.bi,h.q.he.2,cm,high.eq,bone,wax1,h.q.hX,wax2,d0x2,uv,d1x0,wax0]
    ·rcases jlz with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·exfalso;linarith only[d2x0,wax1]
     ·linarith only[d1x3,d1x2,h.q.hv.1,h.q.he.2,av,high.eq,g0x0,h.bi,cm,d2x0,h.pay.pole.1,h.q.hv.2,h.q.hX,wax2,d0x2,high.w2,bzero,wax0]
     ·linarith only[d2x0,d1x2,h.q.hv.1,h.q.he.2,av,high.eq,g0x0,h.bi,cm,h.pay.pole.1,h.q.hv.2,d1x3,h.q.hX,wax2,d0x2,high.w2,bzero,wax0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases jlz with d3x0|⟨d3x0,d3x1⟩|d3x0
      ·exfalso;linarith only[d3x0,wax1]
      ·linarith only[d1x3,cm,h.q.ha,lm,g0x0,h.bi,h.q.he.2,d3x0,d2x0,d1x0,ut,h.q.hi,h.q.hX,wax2,d0x2,high.eq,bzero,wax0]
      ·linarith only[d3x0,cm,h.q.ha,lm,g0x0,h.bi,h.q.he.2,h.q.hi,d2x0,d1x0,ut,d1x3,h.q.hX,wax2,d0x2,high.eq,bzero,wax0]
     ·exfalso;linarith only[h.q.hi,d1x2,high.w2,h.q.he.2,d2x0,d2x1]
    ·linarith only[d1x3,h.q.hv.1,h.q.he.2,high.eq,lm,g0x0,h.bi,d1x1,cm,d1x0,ut,wax1,h.q.hX,wax2,d0x2,ie,bzero,wax0]
    ·linarith only[d1x3,h.q.he.2,cm,d1x1,high.eq,g0x0,h.bi,h.q.hv.1,lm,d1x0,ut,wax1,h.q.hX,wax2,d0x2,ie,bzero,wax0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨d0x0,d0x1⟩:=mixCell
     rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·linarith only[d1x1,av,h.q.hv.2,high.w2,h.q.he.2,g0x0,h.bi,lm,cm,high.eq,bone,h.q.hL,h.q.hX,y7,d0x1,uv,d1x0,wax0]
     ·linarith only[d1x3,high.eq,h.q.hv.1,h.q.he.2,av,d1x2,g0x0,h.bi,cm,h.pay.pole.1,h.q.hv.2,h.q.hL,h.q.hX,y7,d0x1,high.w2,bzero,wax0]
     ·linarith only[d1x3,d1x0,cm,high.w5,high.w2,g0x0,h.bi,h.q.he.2,h.q.hi,lm,ut,h.q.hL,h.q.hX,y7,d0x1,high.eq,bzero,wax0]
     ·linarith only[d1x3,h.q.hv.1,h.q.he.2,high.eq,lm,g0x0,h.bi,d1x1,cm,d1x0,ut,h.q.hL,h.q.hX,y7,d0x1,ie,bzero,wax0]
     ·linarith only[d1x3,h.q.hv.1,cm,d1x1,h.q.he.2,g0x0,h.bi,high.eq,lm,d1x0,ut,h.q.hL,h.q.hX,y7,d0x1,ie,bzero,wax0]
    ·obtain ⟨d0x0,d0x1⟩:=mixCell
     linarith only[ge8,h.pay.floor,lm,ut,h.q.hv.1,h.q.hv.2,h.q.hc,h.bi,h.q.he.2,cm,high.w2,av,high.eq,h.q.hL,h.q.hX,wax1,d0x1,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,la,g0x1,high.w2,lm,h.b0,h.q.he.2,h.pay.pole.1,h.pay.pos,h.q.hi,ut,h.q.hL,h.q.hX,y,y2,bzero,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,g0x1,la,high.w2,lm,high.eq,h.b0,h.q.he.2,h.pay.pole.1,h.pay.pos,h.q.hi,ut,h.q.hL,h.q.hX,y,y2,bzero,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,la,high.w2,g0x1,lm,h.b0,h.q.he.2,h.pay.pole.1,h.pay.pos,h.q.hi,ut,h.q.hL,h.q.hX,y,y2,bzero,g0x0]
