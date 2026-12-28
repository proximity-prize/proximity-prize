import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.PointF1665
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 12000
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.AP73
open FQ
noncomputable section
def pc73 := C.mk
def vw0:E:=.v 0
def vw1:E:=.v 1
def vw2:E:=.v 2
def vw3:E:=.v 3
def vw4:E:=.v 4
def vw5:E:=.v 5
def vw6:E:=.v 6
def vw7:E:=.v 7
def vw8:E:=.v 8
def vw9:E:=.v 9
def vw10:E:=.v 10
def vw11:E:=.v 11
def vw12:E:=.v 12
def vw13:E:=.v 13
def vw14:E:=.v 14
def vw15:E:=.v 15
def vw16:E:=.v 16
def vw17:E:=.v 17
def vw18:E:=.v 18
def vw19:E:=.v 19
def vw20:E:=.v 20
def kw0:E:=.k 0
def kw1:E:=.k 1
def kw2:E:=.k 2
def kw3:E:=.k 3
def kw4:E:=.k 4
def kw6:E:=.k 6
def kw8:E:=.k 8
def kw10:E:=.k 10
def kw11:E:=.k 11
end
end ProximityPrize.SubmissionBinaryLower.AP73
end
section
namespace ProximityPrize.SubmissionBinaryLower.uib
variable {H t L d e y : ℤ}
theorem low (hy : d*H+e*min 0 (4*t)≤y) (h : 4*t≤0) :
    4*t≤0 ∧ d*H+e*(4*t)≤y := by
  rw [min_eq_right h] at hy
  exact ⟨h,hy⟩

theorem one (hy : d*H+e*min 0 (4*t)≤y) (h : 4*t=H) (hp : 0<H) :
    0≤4*t ∧ 4*t≤H ∧ d*H≤y := by
  have hn : 0≤4*t := h.symm ▸ hp.le
  rw [min_eq_left hn, mul_zero, add_zero] at hy
  exact ⟨hn,h.le,hy⟩

theorem middle (hy : d*H+e*min 0 (4*t)≤y) (h : 2*H≤4*t) (hp : 0<H)
    (b : 4*t≤H ∨ (4*t=2*H ∧ 0≤L) ∨ 3*H≤4*t) :
    (4*t=2*H ∧ 0≤L ∧ d*H≤y) ∨ (3*H≤4*t ∧ d*H≤y) := by
  rw [min_eq_left (by omega : 0≤4*t), mul_zero, add_zero] at hy
  rcases b with h'|⟨j,k⟩|j
  · omega
  · exact .inl ⟨j,k,hy⟩
  · exact .inr ⟨j,hy⟩

theorem high {n : ℤ} (hy : d*H+e*min 0 (4*t)≤y) (h : n*H≤4*t) (hp : 0<H) (hn : 3≤n) :
    3*H≤4*t ∧ d*H≤y := by
  have hz := (mul_le_mul_of_nonneg_right hn hp.le).trans h
  rw [min_eq_left (by omega : 0≤4*t), mul_zero, add_zero] at hy
  exact ⟨hz,hy⟩
end ProximityPrize.SubmissionBinaryLower.uib
end
section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000
variable {db dt back δ R z K U y low b v a:ℚ}
/- The second valuation is summed on the same sites as the first.
   Its coefficients of the three degrees discarded below are nonpositive. -/
theorem uCSK (h:upH .f 16 db dt back δ R z K U y low b v a)
    (db0:0≤db) (dt0:0≤dt) (δ0:0≤δ):
    uAF4 R z K U y low b v:=by
 obtain ⟨j,c,x,S,band,fee,all⟩:=h
 have row:=all ⟨600496274,300248277,-281846351,100000200,132931248,-232930848,-48721459,0,31234555,160425736,0,42104884,-89588448,16708008,9382748,0,1735250⟩ ⟨by decide,by decide,by decide,uC7R⟩
 norm_num[Line53.total,Line53.offset] at row
 simp only[Fee53] at fee
 unfold uAF4
 linarith only[db0,dt0,δ0,band.cap,band.cc,band.xx,fee,row]
theorem uCSL (h:upH .p 16 db dt back δ R z K U y low b v a)
    (db0:0≤db) (dt0:0≤dt) (δ0:0≤δ):
    u7e R z K U y low b v a:=by
 obtain ⟨j,c,x,S,band,fee,all⟩:=h
 have row:=all ⟨560588055,280249196,-263977135,100000200,118268338,-218267938,-71822490,5514864,17966444,160792812,0,23222914,-57733685,15812170,5450237,3166738,4405429⟩ ⟨by decide,by decide,by decide,uC7V⟩
 norm_num[Line53.total,Line53.offset] at row
 simp only[Fee53] at fee
 unfold u7e
 linarith only[db0,dt0,δ0,band.cap,band.cc,band.xx,fee,row]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
section
section ProofsAlignPay73
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf.uba
set_option autoImplicit false
set_option maxHeartbeats 70000000
variable {k r e w a H c b v i p T u z L xT:ℤ}


theorem ufO (h:uba k r e w a H 0 c b v i p T u z L xT)
 (ht:T≤0) (hk:a-2*w+1≤k):
 (0≤2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*a+20*(3*(1-e)+v-2*i) ∧ (a≤1 ∨ 0≤2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+21+15*a+20*(3*(1-e)+v-2*i))) ∨
 ((0≤2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*a+20*(a+3*(1-e)+e-4*w) ∧
  0≤2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*a+20*(2*(1-e)+r+1-2*w)) ∧ (a≤1 ∨ (0≤2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+21+15*a+20*(a+3*(1-e)+e-4*w) ∧
  0≤2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+21+15*a+20*(2*(1-e)+r+1-2*w)))) ∨
 (0≤2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*a+20*(3*r-2*a+2*(1-e)-e+1) ∧ (a≤1 ∨ 0≤2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+21+15*a+20*(3*r-2*a+2*(1-e)-e+1))) ∨
 (0≤6*(2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*a)+20*(-a-12*w+8*r+10*(1-e)-3*e+i+8) ∧ (a≤1 ∨ 0≤6*(2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+21+15*a)+20*(-a-12*w+8*r+10*(1-e)-3*e+i+8))) ∨
 (0≤12*(2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*a)+20*(-4*a-20*w+16*r+19*(1-e)-7*e+16) ∧ (a≤1 ∨ 0≤12*(2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+21+15*a)+20*(-4*a-20*w+16*r+19*(1-e)-7*e+16))):=by
 by_cases ab:a≤1
 ·rcases h.zero67 with h0|h0|h0|h0|h0|h0|h0
  ·omega
  ·omega
  ·exact .inl ⟨h0,.inl ab⟩
  ·exact .inr (.inl ⟨h0,.inl ab⟩)
  ·exact .inr (.inr (.inl ⟨h0,.inl ab⟩))
  ·exact .inr (.inr (.inr (.inl ⟨h0,.inl ab⟩)))
  ·exact .inr (.inr (.inr (.inr (⟨h0,.inl ab⟩))))
 rcases h.ucM with h0|h0|h0|h0|h0|h0|h0|h0
 ·omega
 ·omega
 ·contradiction
 ·exact .inl ⟨by omega,.inr h0⟩
 ·exact .inr (.inl ⟨by omega,.inr h0⟩)
 ·exact .inr (.inr (.inl ⟨by omega,.inr h0⟩))
 ·exact .inr (.inr (.inr (.inl ⟨by omega,.inr h0⟩)))
 ·exact .inr (.inr (.inr (.inr (⟨by omega,.inr h0⟩))))
end ProximityPrize.SubmissionBinaryLower.ube.ubf.uba
end ProofsAlignPay73
end
section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uCRG:EvenRules53 256 ⟨9170945234,4130241303,-6155168893,2475753207,1788544950,-584855471,-2430304100,-181801621,596326042,5000,0,1800000006000,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.oddLimit,un,ut,ezr,erz]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩;obtain d1x0|d1x0:=step53 k 0;obtain d2x0|d2x0:=ubV hb0 (by decide) 0;linarith only[h.q.hc,h.q.hv.1,h.q.hr,h.bi,h.so,h.oddLimit,re,un,ut,hg,d1x0,d2x0];linarith only[h.q.hv.1,h.q.hv.2,hw,d1x0,d2x0];obtain d2x0|d2x0:=h.byR74 0;linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.oddLimit,un,ut,hg,hw,d0x0,d1x0,d2x0];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.oddLimit,un,ut,hg,hw,d0x0,d2x0];obtain d1x0|d1x0:=ubS (ubj a) (by decide) 0;obtain d2x0|d2x0:=step53 k 2;linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,d0x0,d0x2,d0x3,d1x0,d2x0];obtain d3x0|d3x0:=h.byR74 0;linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,hw,d0x0,d1x0,d2x0,d3x0];linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pole.1,un,hg,ie,hw,d0x0,d1x0,d3x0];linarith only[ya,d0x1,d1x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩;obtain d1x0|d1x0:=ubV hb0 (by decide) 2;obtain d2x0|d2x0:=ubS (ubj a) (by decide) 0;obtain d3x0|d3x0:=h.byR74 102;linarith only[h.q.hv.1,h.bi,h.so,un,ut,ay,cm,hg,la,high.eq,d1x0,d2x0,d3x0];linarith only[h.q.he.1,h.q.hi,h.bi,h.so,un,ut,ay,cm,high.eq,d0x0,d1x0,d2x0,d3x0];linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,ya,cm,hg,high.eq,d1x0,d2x0];rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩;linarith only[h.q.hc,h.q.he.1,h.bi,un,ut,ya,ie,lm,high.eq,high.w5,d0x0,d1x0,d2x0];linarith only[h.q.hi,h.bi,h.so,un,ut,ya,lm,la,high.eq,high.w2,d0x0,d2x0,d2x1];linarith only[h.q.hi,h.bi,h.so,un,ut,ya,lm,la,high.eq,high.w2,d0x0,d2x0,d2x1];linarith only[h.q.hi,h.bi,h.so,un,ut,ya,cm,lm,la,high.eq,high.w2,d0x0,d2x1];obtain d1x0|d1x0:=ubS (ubj a) (by decide) 0;obtain d2x0|d2x0:=ubV hb0 (by decide) 2;linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,cm,hg,high.eq,d0x0,d0x1,d1x0,d2x0];rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩;linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,high.w2,d0x0,d0x1,d1x0,d2x0,d3x0];linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,high.eq,high.w2,d0x0,d0x1,d1x0,d3x0,d3x1];linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,high.eq,high.w2,d0x0,d0x1,d1x0,d3x0,d3x1];linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,cm,high.eq,high.w2,d0x0,d0x1,d1x0,d3x1];linarith only[ya,d0x1,d1x0]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
section
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.ujz
theorem zero0 {H t:ℤ} {P0 P1 P2 P3 P4 P5 P6 P7:Prop}
  (s:(t=0 ∧ P0) ∨ (t=0 ∧ P1) ∨ (4*t=H ∧ P2) ∨ (4*t=H ∧ P3) ∨ (2*H≤4*t ∧ P4) ∨ (4*t= -H ∧ P5) ∨ (4*t= -H ∧ P6) ∨ (4*t≤ -2*H ∧ P7))
  (row:t=0) (hp:0<H) :
  (t=0 ∧ P0) ∨ (t=0 ∧ P1):=by
 rcases s with e|e|e|e|e|e|e|e
 ·exact Or.inl e
 ·exact Or.inr (e)
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
theorem zero1 {H t:ℤ} {P0 P1 P2 P3 P4 P5 P6 P7:Prop}
  (s:(t=0 ∧ P0) ∨ (t=0 ∧ P1) ∨ (4*t=H ∧ P2) ∨ (4*t=H ∧ P3) ∨ (2*H≤4*t ∧ P4) ∨ (4*t= -H ∧ P5) ∨ (4*t= -H ∧ P6) ∨ (4*t≤ -2*H ∧ P7))
  (row:4*t=H) (hp:0<H) :
  (4*t=H ∧ P2) ∨ (4*t=H ∧ P3):=by
 rcases s with e|e|e|e|e|e|e|e
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·exact Or.inl e
 ·exact Or.inr (e)
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
theorem zero2 {H t:ℤ} {P0 P1 P2 P3 P4 P5 P6 P7:Prop}
  (s:(t=0 ∧ P0) ∨ (t=0 ∧ P1) ∨ (4*t=H ∧ P2) ∨ (4*t=H ∧ P3) ∨ (2*H≤4*t ∧ P4) ∨ (4*t= -H ∧ P5) ∨ (4*t= -H ∧ P6) ∨ (4*t≤ -2*H ∧ P7))
  (row:4*t=2*H) (hp:0<H) :
  (2*H≤4*t ∧ P4):=by
 rcases s with e|e|e|e|e|e|e|e
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·exact e
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
theorem zero3 {H t:ℤ} {P0 P1 P2 P3 P4 P5 P6 P7:Prop}
  (s:(t=0 ∧ P0) ∨ (t=0 ∧ P1) ∨ (4*t=H ∧ P2) ∨ (4*t=H ∧ P3) ∨ (2*H≤4*t ∧ P4) ∨ (4*t= -H ∧ P5) ∨ (4*t= -H ∧ P6) ∨ (4*t≤ -2*H ∧ P7))
  (row:3*H≤4*t) (hp:0<H) :
  (2*H≤4*t ∧ P4):=by
 rcases s with e|e|e|e|e|e|e|e
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·exact e
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
theorem zero4 {H t:ℤ} {P0 P1 P2 P3 P4 P5 P6 P7:Prop}
  (s:(t=0 ∧ P0) ∨ (t=0 ∧ P1) ∨ (4*t=H ∧ P2) ∨ (4*t=H ∧ P3) ∨ (2*H≤4*t ∧ P4) ∨ (4*t= -H ∧ P5) ∨ (4*t= -H ∧ P6) ∨ (4*t≤ -2*H ∧ P7))
  (row:4*t≤ -H) (hp:0<H) :
  (4*t= -H ∧ P5) ∨ (4*t= -H ∧ P6) ∨ (4*t≤ -2*H ∧ P7):=by
 rcases s with e|e|e|e|e|e|e|e
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·exact Or.inl e
 ·exact Or.inr (Or.inl e)
 ·exact Or.inr (Or.inr (e))
theorem main2 {H t:ℤ} {P0 P1 P2 P3 P4 P5 P6 P7:Prop}
  (s:(4*t=0*H ∧ P0) ∨ (4*t=1*H ∧ P1) ∨ (4*t=2*H ∧ P2) ∨ (4*t=3*H ∧ P3) ∨ (4*t=4*H ∧ P4) ∨ (4*t=5*H ∧ P5) ∨ (4*t=6*H ∧ P6) ∨ (7*H≤4*t ∧ P7))
  (row:4*t=2*H) (hp:0<H) :
  (4*t=2*H ∧ P2):=by
 rcases s with e|e|e|e|e|e|e|e
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·exact e
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
theorem main3 {H t:ℤ} {P0 P1 P2 P3 P4 P5 P6 P7:Prop}
  (s:(4*t=0*H ∧ P0) ∨ (4*t=1*H ∧ P1) ∨ (4*t=2*H ∧ P2) ∨ (4*t=3*H ∧ P3) ∨ (4*t=4*H ∧ P4) ∨ (4*t=5*H ∧ P5) ∨ (4*t=6*H ∧ P6) ∨ (7*H≤4*t ∧ P7))
  (row:4*t=3*H) (hp:0<H) :
  (4*t=3*H ∧ P3):=by
 rcases s with e|e|e|e|e|e|e|e
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·exact e
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
theorem main4 {H t:ℤ} {P0 P1 P2 P3 P4 P5 P6 P7:Prop}
  (s:(4*t=0*H ∧ P0) ∨ (4*t=1*H ∧ P1) ∨ (4*t=2*H ∧ P2) ∨ (4*t=3*H ∧ P3) ∨ (4*t=4*H ∧ P4) ∨ (4*t=5*H ∧ P5) ∨ (4*t=6*H ∧ P6) ∨ (7*H≤4*t ∧ P7))
  (row:4*t=4*H) (hp:0<H) :
  (4*t=4*H ∧ P4):=by
 rcases s with e|e|e|e|e|e|e|e
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·exact e
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
theorem main5 {H t:ℤ} {P0 P1 P2 P3 P4 P5 P6 P7:Prop}
  (s:(4*t=0*H ∧ P0) ∨ (4*t=1*H ∧ P1) ∨ (4*t=2*H ∧ P2) ∨ (4*t=3*H ∧ P3) ∨ (4*t=4*H ∧ P4) ∨ (4*t=5*H ∧ P5) ∨ (4*t=6*H ∧ P6) ∨ (7*H≤4*t ∧ P7))
  (row:4*t=5*H) (hp:0<H) :
  (4*t=5*H ∧ P5):=by
 rcases s with e|e|e|e|e|e|e|e
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·exact e
 ·have h:=e.1;omega
 ·have h:=e.1;omega
theorem main6 {H t:ℤ} {P0 P1 P2 P3 P4 P5 P6 P7:Prop}
  (s:(4*t=0*H ∧ P0) ∨ (4*t=1*H ∧ P1) ∨ (4*t=2*H ∧ P2) ∨ (4*t=3*H ∧ P3) ∨ (4*t=4*H ∧ P4) ∨ (4*t=5*H ∧ P5) ∨ (4*t=6*H ∧ P6) ∨ (7*H≤4*t ∧ P7))
  (row:4*t=6*H) (hp:0<H) :
  (4*t=6*H ∧ P6):=by
 rcases s with e|e|e|e|e|e|e|e
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·exact e
 ·have h:=e.1;omega
theorem main7 {H t:ℤ} {P0 P1 P2 P3 P4 P5 P6 P7:Prop}
  (s:(4*t=0*H ∧ P0) ∨ (4*t=1*H ∧ P1) ∨ (4*t=2*H ∧ P2) ∨ (4*t=3*H ∧ P3) ∨ (4*t=4*H ∧ P4) ∨ (4*t=5*H ∧ P5) ∨ (4*t=6*H ∧ P6) ∨ (7*H≤4*t ∧ P7))
  (row:7*H≤4*t) (hp:0<H) :
  (7*H≤4*t ∧ P7):=by
 rcases s with e|e|e|e|e|e|e|e
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·have h:=e.1;omega
 ·exact e
end ProximityPrize.SubmissionBinaryLower.ujz
end
section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uCRE:EvenRules53 32 ⟨33329659264,10980515155,-21632463749,6114180757,4702073118,-6131975375,-6149775033,-298143942,1483303212,6102309341,0,676682936,8000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨M,C,f,I,N,g,j,l,m,n,O,o,s,t⟩,E,_,_,F,_,J,K,U,_,V,_,W,d,_,_,_,_,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with A|A|A
  ·rcases h.vCases with B|⟨B,L,P,Q,R,S⟩
   ·linarith only[E,J,F,K,h.oddLimit,M,C,I,erz,A,B]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv B
    obtain D|D:=ubS (ubj a) (by decide) 0;linarith only[E,J,F,W,C,kz,B,ve,vr,vw,D];linarith only[O,L,D]
  ·linarith only[E,V,J,F,K,h.oddLimit,C,I,N,erz,A]
  ·linarith only[E,U,d,F,K,h.oddLimit,C,I,ez,kwz,A]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨l,E,m,V,n,o,s,t,W,x,d,y,z,rb⟩,F,_,_,I,_,K,S,L,_,_,Q,J,_,_,j,_,_,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases h.vCases with B|⟨B,U,R,P,f,g⟩;linarith only[F,K,j,I,S,h.oddLimit,E,V,W,hg,hw,B];obtain C|C:=ubS (ubj a) (by decide) 0;obtain O|O:=step53 k 2;obtain M|M:=ubV hb0 (by decide) 0;obtain D|D:=step53 w (-1);obtain A|A:=step53 k 1;linarith only[F,L,K,I,J,E,hg,B,R,P,C,A];linarith only[F,L,K,I,J,E,hg,B,R,C,D,A];obtain A|A:=h.byR74 0;linarith only[L,P,M,D,A];linarith only[F,K,I,S,J,E,hg,ie,B,C,O,A];linarith only[Q,hw,B,O,M];obtain M|M:=h.byR74 0;obtain D|D:=ubV hb0 (by decide) 0;linarith only[F,L,K,I,J,E,hg,B,C,O,M,D];linarith only[F,L,Q,I,J,E,hg,hw,B,C,M,D];obtain D|D:=step53 k 3;obtain A|A:=ubV hb0 (by decide) 0;linarith only[F,L,K,I,J,E,hg,B,P,C,O,A];linarith only[Q,hw,B,D,A];obtain A|A:=h.byR74 1;obtain N|N:=ubV hb0 (by decide) 0;linarith only[F,L,K,I,J,E,hg,B,C,D,A,N];linarith only[F,L,Q,I,J,E,hg,hw,B,C,A,N];obtain N|N:=step53 k 4;linarith only[F,K,I,J,E,hg,ie,B,P,C,A,N];linarith only[F,L,K,I,S,J,E,hg,hw,B,C,N];linarith only[d,U,C]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,E,um,z,uv,av,uk,ur,ue,yn,F,l,cm,rb⟩,I,_,_,D,f,L,n,x,_,S,y,M,_,_,_,_,J0,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with C|⟨C,o,E0,F0,G0,H0⟩
  ·obtain B|B:=ubV hb0 (by decide) 2
   ·linarith only[L,J0,D,n,E,z,F,cm,hg,la,high.eq,C,B]
   ·rcases h.bucket hg with A|⟨A,s⟩|⟨A,s⟩|⟨A,s⟩
    ·rcases h.ueM high.toHigh53 with ⟨P,U⟩|P|⟨P,U,m,C0⟩|⟨P,U,m,C0⟩
     ·obtain J|J:=h.byT74 0;obtain K|K:=h.byR74 11;linarith only[I,D,av,F,ie,lm,high.eq,C,B,A,P,J,K];obtain N|N:=ubS (ubj a) (by decide) 2;linarith only[I,S,L,D,l,high.eq,C,B,A,P,J,K,N];obtain R|R:=step53 r 24;linarith only[f,F,hg,ie,high.eq,high.w5,K,N,R];obtain V|V:=h.byR74 12;linarith only[I,D,F,ie,high.eq,high.w5,C,B,A,P,J,R,V];linarith only[I,S,D,F,ie,high.eq,high.w5,C,B,A,P,J,V];rcases h.cash67 with K|⟨K,I0⟩;clear * - P K;omega;obtain N|N:=h.byR74 11;obtain R|R:=ubS (ubj a) (by decide) 0;linarith only[I,S,D,E,l,ie,lm,high.eq,C,B,A,J,R];linarith only[I,D,E,F,ie,lm,high.eq,C,B,A,J,N,R];obtain R|R:=ubS (ubj a) (by decide) 2;linarith only[I,S,L,D,E,l,high.eq,C,B,A,J,N,R];obtain V|V:=step53 r 24;linarith only[f,F,hg,ie,high.eq,high.w5,N,R,V];obtain d|d:=h.byR74 12;linarith only[I,D,E,F,ie,high.eq,high.w5,C,B,A,J,V,d];obtain Q|Q:=ubS (ubj a) (by decide) 4;obtain W|W:=step53 k 27;linarith only[f,l,ie,high.eq,high.w5,B,A,d,Q,W];linarith only[I,S,L,D,E,l,high.eq,high.w5,C,A,J,Q,W];obtain W|W:=h.byR74 13;linarith only[I,D,E,F,ie,high.eq,high.w5,C,B,A,J,Q,W];obtain B0|B0:=step53 k 27;linarith only[f,y,ie,high.w5,B,A,W,B0];linarith only[I,S,L,D,E,F,high.eq,high.w5,C,B,A,J,B0]
     ·rcases h.ubv high.toHigh53 with ⟨J,O⟩|⟨J,O,g,j⟩|⟨J,O,g,j⟩|⟨J,O,g,j,t⟩|⟨J,O,g,j,t⟩;linarith only[I,S,D,E,F,ie,lm,high.eq,C,B,A,P,J];linarith only[I,L,D,M,E,F,lm,high.eq,high.w2,C,B,A,O];linarith only[I,L,D,M,E,F,lm,high.eq,C,B,A,P,O];linarith only[f,ie,lm,high.eq,P,O];linarith only[f,ie,lm,high.eq,P,O]
     ·rcases h.ubv high.toHigh53 with ⟨J,O⟩|⟨J,O,g,j⟩|⟨J,O,g,j⟩|⟨J,O,g,j,t⟩|⟨J,O,g,j,t⟩;clear * - P J;omega;linarith only[I,L,D,M,E,F,high.eq,C,B,A,U,m,O];linarith only[I,L,D,M,E,F,high.eq,C,B,A,U,m,O];obtain K|K:=step53 k 26;linarith only[f,ie,high.eq,B,A,U,m,K];linarith only[I,S,L,D,M,E,F,lm,high.eq,C,A,m,K];obtain K|K:=step53 k 26;linarith only[f,ie,high.eq,B,A,U,m,K];linarith only[I,S,L,D,M,E,F,lm,high.eq,C,A,m,K]
     ·rcases h.ubv high.toHigh53 with ⟨J,O⟩|⟨J,O,g,j⟩|⟨J,O,g,j⟩|⟨J,O,g,j,t⟩|⟨J,O,g,j,t⟩;clear * - P J;omega;linarith only[I,L,D,M,E,F,high.eq,C,B,A,U,O,g];linarith only[I,L,D,M,E,F,lm,high.eq,high.w5,C,B,A,O];obtain K|K:=h.byR74 11;obtain N|N:=step53 k 26;linarith only[I,D,M,E,F,ie,lm,high.eq,C,B,A,K,N];linarith only[I,D,M,E,F,lm,high.eq,C,A,U,O,K,N];obtain N|N:=ubS (ubj a) (by decide) 2;linarith only[I,S,L,D,M,E,l,high.eq,C,B,A,K,N];obtain R|R:=step53 r 24;linarith only[f,F,hg,ie,high.eq,high.w5,K,N,R];obtain V|V:=h.byR74 12;linarith only[I,y,D,M,E,F,high.eq,high.w5,C,B,A,R,V];obtain d|d:=ubS (ubj a) (by decide) 4;obtain Q|Q:=step53 k 27;linarith only[f,l,ie,high.eq,high.w5,B,A,V,d,Q];linarith only[I,S,L,D,M,E,l,high.eq,high.w5,C,A,d,Q];obtain Q|Q:=h.byR74 13;linarith only[I,D,M,E,F,ie,high.eq,high.w5,C,B,A,d,Q];obtain W|W:=step53 k 27;linarith only[f,y,ie,high.w5,B,A,Q,W];linarith only[I,S,L,D,M,E,F,high.eq,high.w5,C,B,A,W];obtain K|K:=h.byR74 11;obtain N|N:=step53 k 26;linarith only[I,D,M,E,F,ie,lm,high.eq,C,B,A,K,N];linarith only[I,D,M,E,F,lm,high.eq,C,A,U,O,K,N];obtain N|N:=ubS (ubj a) (by decide) 2;linarith only[I,S,L,D,M,E,l,high.eq,C,B,A,K,N];obtain R|R:=step53 r 24;linarith only[f,F,hg,ie,high.eq,high.w5,K,N,R];obtain V|V:=h.byR74 12;linarith only[I,y,D,M,E,F,high.eq,high.w5,C,B,A,R,V];obtain d|d:=ubS (ubj a) (by decide) 4;obtain Q|Q:=step53 k 27;linarith only[f,l,ie,high.eq,high.w5,B,A,V,d,Q];linarith only[I,S,L,D,M,E,l,high.eq,high.w5,C,A,d,Q];obtain Q|Q:=h.byR74 13;linarith only[I,D,M,E,F,ie,high.eq,high.w5,C,B,A,d,Q];obtain W|W:=step53 k 27;linarith only[f,y,ie,high.w5,B,A,Q,W];linarith only[I,S,L,D,M,E,F,high.eq,high.w5,C,B,A,W]
    ·linarith only[S,L,D,n,E,z,F,lm,high.eq,high.w2,C,A,s]
    ·linarith only[S,L,D,n,E,z,F,lm,high.eq,high.w2,C,A,s]
    ·linarith only[S,L,D,n,E,z,F,cm,lm,high.eq,high.w2,C,s]
  ·obtain B|B:=ubS (ubj a) (by decide) 0;obtain A|A:=ubV hb0 (by decide) 2;linarith only[x,L,D,n,M,E,cm,hg,high.eq,C,o,B,A];rcases h.bucket hg with P|⟨P,U⟩|⟨P,U⟩|⟨P,U⟩;linarith only[I,x,L,D,M,E,high.eq,high.w2,C,o,B,A,P];linarith only[x,L,D,n,M,E,high.eq,high.w2,C,o,B,P,U];linarith only[x,L,D,n,M,E,high.eq,high.w2,C,o,B,P,U];linarith only[x,L,D,n,M,E,cm,high.eq,high.w2,C,o,B,U];linarith only[F,o,B]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uCRH:EvenRules53 512 ⟨9170945234,4130241303,-6155168893,2475753207,1788544950,-584855471,-2430304100,-181801621,596326042,5000,0,1800000006000,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.oddLimit,un,ut,ezr,erz]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨S,D,g,L,j,l,m,n,o,s,U,t,x,y⟩,E,_,_,F,R,I,M,K,_,_,d,N,_,_,f,_,_,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases h.vCases with C|⟨C,O,P,Q,V,W⟩;obtain B|B:=step53 k 0;obtain A|A:=ubV hb0 (by decide) 0;linarith only[E,R,f,F,M,h.oddLimit,S,D,L,hg,B,A];linarith only[R,d,hw,B,A];obtain A|A:=h.byR74 0;linarith only[E,K,I,F,h.oddLimit,D,L,hg,hw,C,B,A];linarith only[E,K,I,F,M,h.oddLimit,D,L,hg,hw,C,A];obtain B|B:=ubS (ubj a) (by decide) 0;obtain A|A:=step53 k 2;linarith only[E,K,I,F,N,D,hg,C,P,Q,B,A];obtain J|J:=h.byR74 0;linarith only[E,K,I,F,N,D,hg,hw,C,B,A,J];linarith only[E,I,F,M,N,D,hg,ie,hw,C,B,J];linarith only[U,O,B]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,B,um,z,uv,av,uk,ur,ue,yn,K,ay,g,rb⟩,d,_,_,A,R,E,F,M,_,x,y,J,n,_,_,_,I0,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with C|⟨C,D0,L0,M0,N0,O0⟩
  ·obtain f|f:=h.byR74 170
   ·obtain W|W:=ubV hb0 (by decide) 2;linarith only[M,R,y,I0,n,F,hg,high.eq,f,W];linarith only[M,R,y,A,B,z,K,g,hg,lm,high.w2,f,W]
   ·rcases h.ueM high.toHigh53 with ⟨W,S⟩|W|⟨W,S,V,J0⟩|⟨W,S,V,J0⟩
    ·linarith only[x,E,A,F,B,K,g,hg,lm,high.eq,C,f,W]
    ·rcases h.bucket hg with O|⟨O,D⟩|⟨O,D⟩|⟨O,D⟩;obtain L|L:=ubS (ubj a) (by decide) 0;obtain I|I:=step53 k 341;obtain N|N:=ubV hb0 (by decide) 2;obtain Q|Q:=step53 w 614;linarith only[d,x,E,I0,A,B,z,hg,la,high.eq,C,L,Q];linarith only[d,R,A,F,B,z,hg,la,high.eq,W,L,N,Q];linarith only[R,y,ie,high.w5,f,O,I,N];obtain N|N:=ubV hb0 (by decide) 2;linarith only[d,M,E,A,B,z,high.eq,C,W,O,L,I,N];linarith only[d,x,E,A,B,z,high.eq,C,f,W,O,L,N];linarith only[K,W,L];linarith only[E,A,F,B,z,K,lm,la,high.eq,high.w2,C,O,D];linarith only[E,A,F,B,z,K,lm,la,high.eq,high.w2,C,O,D];linarith only[E,I0,A,F,B,z,K,g,lm,la,high.eq,C,D]
    ·obtain O|O:=ubV hb0 (by decide) 2;linarith only[M,E,R,A,F,J,B,K,g,hg,high.eq,S,O];rcases h.bucket hg with L|⟨L,F0⟩|⟨L,F0⟩|⟨L,F0⟩;linarith only[d,x,A,J,B,K,ie,lm,high.eq,C,V,O,L];linarith only[x,R,A,F,J,B,K,ie,high.eq,S,V,L,F0];linarith only[x,R,A,F,J,B,K,ie,high.eq,S,V,L,F0];linarith only[x,R,A,F,J,B,K,g,ie,high.eq,S,V,F0]
    ·rcases h.ubv high.toHigh53 with ⟨O,D⟩|⟨O,D,A0,G0⟩|⟨O,D,A0,G0⟩|⟨O,D,A0,G0,K0⟩|⟨O,D,A0,G0,K0⟩
     ·clear * - W O;omega
     ·obtain L|L:=step53 w 683;obtain I|I:=step53 k 341;linarith only[M,R,n,F,hg,high.eq,f,V,L,I];obtain N|N:=ubV hb0 (by decide) 2;linarith only[M,E,n,F,hg,high.eq,V,L,I,N];linarith only[M,E,A,J,B,K,g,hg,high.eq,C,S,L,N];rcases h.bucket hg with I|⟨I,P⟩|⟨I,P⟩|⟨I,P⟩;obtain N|N:=ubV hb0 (by decide) 2;linarith only[d,M,E,R,A,F,J,B,K,hg,high.eq,V,N];linarith only[d,E,A,J,B,K,high.eq,C,D,A0,L,I,N];linarith only[E,A,F,J,B,K,high.eq,C,S,D,A0,I,P];linarith only[E,A,F,J,B,K,high.eq,C,S,D,A0,I,P];linarith only[E,A,F,J,B,K,g,high.eq,C,S,D,A0,P]
     ·obtain L|L:=step53 a 2;rcases h.bucket hg with I|⟨I,P⟩|⟨I,P⟩|⟨I,P⟩;obtain N|N:=ubV hb0 (by decide) 2;linarith only[M,E,R,n,F,hg,high.eq,V,L,N];linarith only[d,E,A,J,B,K,high.eq,C,f,D,L,I,N];linarith only[M,E,A,F,J,B,K,lm,high.eq,C,S,I,P];linarith only[M,E,A,F,J,B,K,lm,high.eq,C,S,I,P];linarith only[M,E,A,F,J,B,K,g,lm,high.eq,C,S,P];obtain I|I:=ubS (ubj a) (by decide) 1;obtain N|N:=ubV hb0 (by decide) 2;linarith only[M,E,R,n,F,ay,hg,high.eq,V,I,N];rcases h.bucket hg with Q|⟨Q,o⟩|⟨Q,o⟩|⟨Q,o⟩;linarith only[d,E,A,J,B,ay,lm,high.eq,C,D,I,N,Q];linarith only[M,E,A,F,J,B,lm,high.eq,C,L,I,Q,o];linarith only[M,E,A,F,J,B,lm,high.eq,C,L,I,Q,o];linarith only[E,A,F,J,B,g,lm,high.eq,high.w5,C,L,I,o];obtain N|N:=h.byR74 171;linarith only[M,K,hg,lm,C,D,I,N];rcases h.bucket hg with Q|⟨Q,o⟩|⟨Q,o⟩|⟨Q,o⟩;obtain s|s:=step53 w 685;obtain t|t:=step53 k 342;obtain j|j:=step53 b 0;obtain l|l:=ubS (ubj a) (by decide) 2;obtain U|U:=ubV hb0 (by decide) 2;linarith only[M,E,R,n,F,ay,hg,high.eq,V,l,U];linarith only[ie,lm,high.w5,D,L,N,s,t,U];obtain U|U:=ubV hb0 (by decide) 2;linarith only[M,E,R,n,F,hg,high.eq,V,s,U];linarith only[ie,lm,high.w5,D,L,N,s,t,U];linarith only[M,A,C,D,j];obtain j|j:=ubV hb0 (by decide) 2;linarith only[M,E,n,F,hg,high.eq,V,s,t,j];linarith only[d,E,A,J,B,K,hg,high.eq,C,D,N,s,j];obtain t|t:=ubS (ubj a) (by decide) 3;obtain j|j:=step53 b 0;obtain l|l:=step53 k 342;linarith only[M,R,n,F,D,s,l];obtain U|U:=ubV hb0 (by decide) 2;linarith only[M,E,n,F,ay,V,s,t,l,U];linarith only[d,J,B,ay,high.eq,high.w5,C,D,Q,s,t,j,U];linarith only[M,A,C,D,j];obtain j|j:=h.byR74 172;linarith only[M,K,hg,high.eq,high.w5,C,D,t,j];obtain l|l:=step53 k 343;obtain U|U:=step53 b 0;obtain m|m:=ubV hb0 (by decide) 2;linarith only[M,R,y,n,F,hg,high.eq,V,l,m];linarith only[R,y,high.w5,D,Q,j,l,m];linarith only[M,A,C,D,U];obtain U|U:=h.byR74 173;obtain m|m:=ubV hb0 (by decide) 2;linarith only[M,s,l,U,m];linarith only[d,E,A,J,B,K,high.eq,high.w5,C,D,Q,j,m];obtain m|m:=ubS (ubj a) (by decide) 6;obtain B0|B0:=ubV hb0 (by decide) 2;linarith only[M,E,n,F,ay,V,s,l,m,B0];linarith only[d,E,A,J,B,ay,high.eq,C,D,Q,U,m,B0];obtain B0|B0:=step53 k 344;obtain E0|E0:=step53 b 0;obtain H0|H0:=ubV hb0 (by decide) 2;linarith only[M,R,y,n,F,hg,high.eq,V,B0,H0];linarith only[R,y,high.w5,D,Q,U,B0,H0];linarith only[M,A,C,D,E0];obtain E0|E0:=ubV hb0 (by decide) 2;linarith only[d,M,E,R,A,F,J,B,K,hg,high.eq,V,E0];linarith only[d,E,A,J,B,K,high.eq,high.w5,C,D,Q,m,E0];linarith only[E,A,F,J,B,K,high.eq,high.w5,C,D,I,Q,o];linarith only[E,A,F,J,B,K,high.eq,high.w5,C,D,I,Q,o];linarith only[E,A,F,J,B,K,g,high.eq,high.w5,C,D,I,o]
     ·obtain L|L:=ubV hb0 (by decide) 2;linarith only[R,y,F,J,B,K,g,hg,ie,hw,high.eq,D,L];rcases h.bucket hg with I|⟨I,P⟩|⟨I,P⟩|⟨I,P⟩;linarith only[d,x,A,J,B,K,ie,lm,high.eq,high.w5,C,L,I];linarith only[E,A,F,J,B,K,lm,high.eq,C,S,D,I,P];linarith only[E,A,F,J,B,K,lm,high.eq,C,S,D,I,P];linarith only[E,A,F,J,B,K,g,lm,high.eq,C,S,D,P]
     ·obtain L|L:=ubV hb0 (by decide) 2;linarith only[R,y,F,J,B,K,g,hg,ie,hw,high.eq,D,L];rcases h.bucket hg with I|⟨I,P⟩|⟨I,P⟩|⟨I,P⟩;linarith only[d,x,A,J,B,K,ie,lm,high.eq,high.w5,C,L,I];linarith only[E,A,F,J,B,K,lm,high.eq,C,S,D,I,P];linarith only[E,A,F,J,B,K,lm,high.eq,C,S,D,I,P];linarith only[E,A,F,J,B,K,g,lm,high.eq,C,S,D,P]
  ·obtain f|f:=ubS (ubj a) (by decide) 0;obtain W|W:=ubV hb0 (by decide) 2;linarith only[M,E,A,F,J,B,g,hg,high.eq,C,D0,f,W];rcases h.bucket hg with O|⟨O,D⟩|⟨O,D⟩|⟨O,D⟩;linarith only[d,M,E,A,J,B,high.eq,high.w2,C,D0,f,W,O];linarith only[M,E,A,F,J,B,high.eq,high.w2,C,D0,f,O,D];linarith only[M,E,A,F,J,B,high.eq,high.w2,C,D0,f,O,D];linarith only[M,E,A,F,J,B,g,high.eq,high.w2,C,D0,f,D];linarith only[K,D0,f]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uCRI:Rules53 .p 256 ⟨227275727,3000,-214840750,88521965,89050853,-44120268,-57757872,0,7442177,5000,0,15648490,-42288581,100,1611854,2800336,4591072⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨x,d,um,K,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩,D,V,m,I,J,t,O,_,n,g,N,U,_,_,l,_,_,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨A,B,C,E⟩|⟨A,B,C,E,W⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B,C⟩|⟨A,B⟩
  ·rcases h.ucJ with ⟨P,F⟩|⟨P,F⟩|⟨P,F,Q,f⟩|⟨P,F,Q,f⟩|⟨P,F,Q,f⟩|⟨P,F,Q,f⟩|⟨P,F,Q,f⟩
   ·obtain R|R:=h.byT74 0;linarith only[D,g,J,N,I,O,V,ezr,A,B,C,E,P,R];obtain S|S:=step53 k (-1);linarith only[D,g,J,l,O,V,d,ez,A,B,C,E,R,S];linarith only[D,g,N,I,O,V,d,ezr,A,B,C,E,R,S]
   ·obtain R|R:=step53 k (-1)
    ·linarith only[D,J,N,l,O,V,U,K,ez,A,B,C,E,R]
    ·rcases h.vCases with S|⟨S,o,A0,B0,C0,s⟩
     ·obtain j|j:=step53 r 0;linarith only[D,t,I,V,U,x,K,A,B,C,E,R,S,j];linarith only[D,I,V,U,K,ez,erz,A,B,C,E,R,S,j]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv S
      linarith only[D,t,I,V,U,A,B,C,E,F,S,o,s,ve,vr]
   ·linarith only[D,J,N,I,O,V,U,K,ez,A,B,C,E,F,Q]
   ·linarith only[D,J,N,I,O,V,U,K,ez,A,B,C,E,F,Q]
   ·linarith only[D,J,N,I,O,V,U,K,ez,A,B,C,E,F,Q]
   ·linarith only[D,J,N,I,O,V,U,K,ez,A,B,C,E,F,Q]
   ·linarith only[D,J,N,I,O,V,U,K,ez,A,B,C,E,F,Q]
  ·rcases h.ucJ with ⟨P,F⟩|⟨P,F⟩|⟨P,F,Q,f⟩|⟨P,F,Q,f⟩|⟨P,F,Q,f⟩|⟨P,F,Q,f⟩|⟨P,F,Q,f⟩
   ·obtain R|R:=h.byT74 0;linarith only[D,g,J,N,I,O,ezr,A,B,C,E,W,P,R];obtain S|S:=step53 k (-1);linarith only[D,g,J,l,O,d,ez,A,B,C,E,W,R,S];linarith only[D,g,N,I,O,d,ezr,A,B,C,E,W,R,S]
   ·obtain R|R:=step53 k (-1)
    ·linarith only[D,J,N,l,O,U,K,ez,A,B,C,E,W,R]
    ·rcases h.vCases with S|⟨S,o,A0,B0,C0,s⟩
     ·obtain j|j:=step53 r 0;linarith only[D,t,I,U,x,K,A,B,C,E,W,R,S,j];linarith only[D,I,U,K,ez,erz,A,B,C,E,W,R,S,j]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv S
      linarith only[D,t,I,U,A,B,C,E,W,F,S,o,s,ve,vr]
   ·linarith only[D,J,N,I,O,U,K,ez,A,B,C,E,W,F,Q]
   ·linarith only[D,J,N,I,O,U,K,ez,A,B,C,E,W,F,Q]
   ·linarith only[D,J,N,I,O,U,K,ez,A,B,C,E,W,F,Q]
   ·linarith only[D,J,N,I,O,U,K,ez,A,B,C,E,W,F,Q]
   ·linarith only[D,J,N,I,O,U,K,ez,A,B,C,E,W,F,Q]
  ·linarith only[D,m,n,g,J,N,l,I,V,d,K,erz,A,B]
  ·linarith only[D,m,n,g,J,N,l,I,d,K,erz,A,B,C]
  ·linarith only[D,m,n,g,J,N,l,I,V,d,K,erz,A,B]
  ·linarith only[D,m,J,N,I,O,V,d,K,ez,kwz,A,B,C]
  ·linarith only[D,m,n,J,N,I,O,d,K,ez,kwz,A,B,C]
  ·obtain P|P:=h.byR74 63;linarith only[J,ez,kwz,A,P];linarith only[D,m,n,g,J,N,I,O,V,d,K,kwz,B,P]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨t,F,x,I,d,av,uk,ur,ue,yn,ya,ay,U,rb⟩,m,C,V,D,S,_,P,Q,E,_,O,n,_,_,_,_,o,_,_,s⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨B,A⟩|⟨B,A,J⟩|⟨B,A,J⟩|⟨B,A⟩;rcases hf with K|K;linarith only[V,E,Q,S,O,s,D,P,C,F,I,U,hg,A,K];linarith only[V,E,Q,S,O,o,D,P,C,F,I,U,hg,B,A,K];linarith only[V,E,S,O,D,P,C,F,I,U,ie,gr,her,A,J];rcases h.vCases with K|⟨K,f,g,j,l,W⟩;rcases h.bucket hg with N|⟨N,R⟩|⟨N,R⟩|⟨N,R⟩;linarith only[m,E,Q,D,C,F,I,ef,her,hw,B,A,J,K,N];linarith only[E,Q,S,O,D,P,C,F,I,gr,B,A,J,N,R];linarith only[E,Q,S,O,D,P,C,F,I,gr,B,A,J,N,R];linarith only[E,Q,S,O,D,P,C,F,I,gr,B,A,J,N,R];linarith only[E,O,D,P,C,n,U,ie,gr,her,B,A,J,K,W];linarith only[V,E,Q,O,D,C,F,I,d,U,ef,gr,hw,B,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨d,I,t,J,x,av,uk,ur,ue,yn,ya,ay,f,rb⟩,O,D,_,E,N,_,F,P,_,_,Q,o,_,_,_,_,W,_,s,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain R|R:=h.step hg
  ·specialize eqn R
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨B,C⟩|⟨B,C,K,S⟩|⟨B,C,K,S⟩|⟨B,C,K⟩
   ·rcases nu with A|A;linarith only[O,P,N,Q,W,E,F,D,I,J,hg,hk,hL,hX,B,C,A];linarith only[O,P,N,Q,E,F,D,I,J,hg,hk,hL,hX,B,C,A]
   ·rcases nu with A|A;linarith only[O,P,N,Q,W,E,F,D,I,J,hg,hk,B,C,K,S,A];linarith only[O,P,N,Q,E,F,D,I,J,hg,hk,B,C,K,S,A]
   ·rcases nu with A|A;linarith only[O,P,N,Q,W,E,F,D,I,J,hg,hk,B,C,K,S,A];linarith only[O,P,N,Q,E,F,D,I,J,hg,hk,B,C,K,S,A]
   ·obtain A|A:=step53 w 1
    ·rcases h.vCases with U|⟨U,j,l,m,n,g⟩
     ·obtain V|V:=step53 k (-1);linarith only[N,s,d,ie,hk,A,V];linarith only[O,E,F,D,d,I,J,hk,R,B,C,K,A,U,V]
     ·have vr:=hv U
      linarith only[O,P,Q,E,F,D,o,hs,R,B,C,K,U,g,vr]
    ·linarith only[O,P,N,E,F,D,I,J,ie,hk,R,B,C,K,A]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with A|A;linarith only[P,N,Q,W,E,F,D,I,J,f,hk,hL,lmu,xmu,R,y,A];linarith only[N,Q,E,F,D,d,I,J,f,ie,hk,lmu,xmu,R,y,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,P,um,J,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩,m,F,d,I,B,G0,K,R,U,_,C,t,x,_,_,_,n,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with A|⟨A,N⟩|⟨A,N⟩|⟨A,N⟩
  ·specialize one A
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨E,O,V,A0⟩|⟨E,O,V⟩|⟨E,O,V⟩|⟨E,O⟩|⟨E,O,V,A0⟩|⟨E,O,V⟩|⟨E,O,V,_⟩|⟨E,O⟩
   ·linarith only[B,C,n,x,K,hg,hw,high.eq,E]
   ·linarith only[B,C,n,x,K,hg,hw,high.eq,E]
   ·obtain D|D:=h.byR74 127;linarith only[R,B,C,n,x,K,hg,high.eq,E,D];linarith only[B,C,x,K,ie,hw,E,D]
   ·linarith only[m,d,U,B,C,I,K,F,P,J,hg,ie,la,high.eq,E,O]
   ·linarith only[m,B,C,I,K,F,P,J,hg,ie,la,high.eq,E,O,V,A0]
   ·linarith only[m,d,B,C,I,K,F,P,J,hg,ie,la,high.eq,E,O,V]
   ·linarith only[m,U,R,B,C,I,F,P,J,lm,high.eq,high.w2,A,E,O,V]
   ·rcases se A E with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[m,d,U,R,B,C,I,F,P,J,lm,high.eq,high.w2,A,E,O]
    ·linarith only[m,d,U,R,B,C,I,F,P,J,lm,high.eq,high.w2,A,O,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 A with D|⟨D,W⟩|D;linarith only[d,U,B,C,I,K,F,P,J,ie,la,high.eq,A,N,y,D];linarith only[U,B,C,I,K,F,P,J,ie,la,high.eq,A,N,y,D,W];linarith only[d,U,R,B,C,I,F,P,J,lm,high.eq,high.w2,A,N,y,D]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 A with D|⟨D,W,g⟩|D;linarith only[d,U,B,C,I,K,F,P,J,ie,la,high.eq,A,N,y,D];rcases h.ubv high with ⟨j,S⟩|⟨j,S,l,o⟩|⟨j,S,l,o⟩|⟨j,S,l,o,D0⟩|⟨j,S,l,o,D0⟩;rcases h.uCases with Q|⟨Q,B0,C0,E0,F0⟩;obtain f|f:=h.byT74 0;linarith only[j,Q,f];obtain s|s:=h.byR74 255;linarith only[R,B,C,n,lm,A,s];linarith only[B,C,I,K,F,P,ie,A,N,y,D,W,g,f,s];linarith only[R,B,C,I,K,F,um,high.eq,A,N,y,D,W,g,j,C0];obtain Q|Q:=h.byR74 255;linarith only[R,B,C,n,lm,A,Q];linarith only[I,K,F,t,J,ie,high.eq,A,N,y,D,W,g,S,l,Q];rcases h.vCases with Q|⟨Q,B0,C0,E0,F0,J0⟩;obtain f|f:=step53 b 0;linarith only[G0,F,t,J,lm,la,high.eq,A,N,y,D,W,g,S,Q,f];linarith only[R,I,S,Q,f];linarith only[R,G0,high.w2,l,Q,B0];linarith only[B,C,I,K,F,t,J,ie,high.eq,A,N,y,D,W,g,S];linarith only[B,C,I,K,F,t,J,ie,high.eq,A,N,y,D,W,g,S];linarith only[d,U,R,B,C,I,F,P,J,lm,high.eq,high.w2,A,N,y,D]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[d,U,B,C,I,K,F,P,J,cm,ie,lm,la,high.eq,N,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uBQ4:Rules53 .p 128 ⟨8192,8192,-19584,4808,4984,-9792,-3384,0,656,19584,0,0,-2226,0,45,268,207⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨V,J,W,d,K,f,g,j,l,R,m,n,o,s⟩,D,_,E,_,_,F,O,P,I,U,_,_,Q,_,_,_,_,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨A,B,C,N⟩|⟨A,B,C,N,S⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B,C⟩|⟨A,B⟩;linarith only[D,J,ezr,erz,A,B,C,N];linarith only[D,J,ezr,erz,A,B,C,S];linarith only[D,E,I,J,ezr,erz,A,B];linarith only[D,E,I,U,F,h.oddLimit,R,ez,ezr,erz,A,C];linarith only[D,E,I,U,F,h.oddLimit,R,ez,ezr,erz,A,B];linarith only[D,E,P,F,Q,O,K,ez,kwz,A,B,C];linarith only[D,E,I,P,F,Q,O,K,ez,kwz,A,C];linarith only[D,E,I,P,F,Q,O,K,ez,kwz,A,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨d,Q,R,f,O,S,U,g,j,l,m,n,o,s⟩,D,_,P,_,_,E,N,_,F,I,V,_,J,_,_,_,W,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨B,A⟩|⟨B,A,C⟩|⟨B,A,C⟩|⟨B,A⟩;linarith only[D,P,F,I,E,J,N,O,U,hg,ie,gr,A];linarith only[D,P,F,I,E,V,J,N,R,hg,gr,A,C];rcases hf with K|K;linarith only[D,F,I,E,J,N,O,hg,ie,B,A,C,K];linarith only[D,F,I,E,W,J,N,S,ie,her,B,A,C,K];linarith only[D,P,F,I,E,J,Q,O,ef,gr,hw,B,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨n,o,W,s,S,O,t,d,x,f,ya,ay,R,rb⟩,J,_,_,_,_,D,K,U,g,E,j,_,N,_,_,l,Q,_,V,m⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain F|F:=h.step hg
  ·specialize eqn F
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨B,C⟩|⟨B,C,P,I⟩|⟨B,C,P,I⟩|⟨B,C,P⟩;rcases nu with A|A;linarith only[J,E,D,Q,N,K,O,hg,ie,hs,hL,hX,B,C,A];linarith only[J,E,D,j,V,S,hg,hk,hL,hX,B,C,A];rcases nu with A|A;linarith only[J,E,D,Q,N,K,O,hg,ie,hs,xmu,B,C,I,A];linarith only[J,E,D,N,K,S,hg,ie,hs,xmu,B,C,I,A];rcases nu with A|A;linarith only[J,E,D,Q,N,K,O,hg,ie,hs,lmu,xmu,B,I,A];linarith only[J,U,D,m,W,hg,ie,hs,lmu,xmu,B,I,A];linarith only[E,D,N,K,d,R,ie,hs,rv,F,B,C,P]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with A|A;linarith only[g,U,D,Q,V,O,R,ie,hs,hL,xmu,F,y,A];linarith only[E,D,N,K,l,h.oddLimit,O,f,R,ie,hs,lmu,xmu,F,y,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,un,um,ut,t,P,uk,ur,ue,yn,ya,ay,N,rb⟩,f,_,J,_,g,O,S,l,K,Q,C0,_,U,_,_,C1,W,_,D1,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with D|⟨D,m⟩|⟨D,m⟩|⟨D,m⟩
  ·specialize one D
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨B,A,R,n⟩|⟨B,A,R⟩|⟨B,A,R⟩|⟨B,A⟩|⟨B,A,R,n⟩|⟨B,A,R⟩|⟨B,A,R,_⟩|⟨B,A⟩
   ·linarith only[l,g,W,D1,hg,ie,hw,high.eq,B]
   ·linarith only[f,J,Q,W,U,S,P,hg,ie,hw,high.eq,B,A,R]
   ·linarith only[f,K,g,W,U,S,P,hg,ie,hw,high.eq,B,A,R]
   ·obtain E|E:=h.byR74 57;linarith only[f,J,K,g,C0,W,U,S,P,hg,high.eq,B,A,E];linarith only[J,K,Q,O,U,S,P,N,ie,high.eq,D,B,A,E]
   ·obtain E|E:=step53 r 102;obtain F|F:=h.byR74 50;linarith only[l,g,W,U,S,hg,ie,high.eq,B,F];linarith only[g,W,U,S,hg,ie,high.eq,B,E,F];rcases h.uCases with F|⟨F,o,x,E0,D0⟩;obtain I|I:=h.byR74 51;rcases h.vCases with C|⟨C,H0,K0,L0,R0,S0⟩;linarith only[U,S,N,D,B,A,R,n,E,F,I,C];linarith only[l,hg,high.eq,B,I,H0,L0];obtain C|C:=step53 k 77;linarith only[g,U,S,N,ie,D,B,A,R,n,F,I,C];rcases h.vCases with V|⟨V,M0,T0,N0,U0,X0⟩;linarith only[O,N,ie,D,B,A,R,n,F,I,C,V];linarith only[l,O,t,N,ie,high.eq,D,A,R,n,I,M0,N0];obtain I|I:=step53 k 77;obtain C|C:=step53 e 0;linarith only[g,U,S,hg,ie,high.eq,B,x,I,C];linarith only[f,C0,U,S,P,hg,high.eq,B,A,R,n,x,I,C];rcases h.fix with C|⟨C,H0,K0⟩;clear * - o C;omega;obtain V|V:=step53 r 104;linarith only[f,Q,O,P,hg,high.eq,B,A,R,n,F,I,V];linarith only[O,t,N,ie,D,B,A,R,n,F,I,V]
   ·obtain E|E:=step53 r 89;linarith only[f,J,g,W,U,S,P,hg,ie,high.eq,B,A,R,E];rcases h.uCases with F|⟨F,o,x,E0,D0⟩;obtain I|I:=step53 k 83;obtain C|C:=step53 e 0;linarith only[g,U,S,ie,B,E,I,C];linarith only[J,C0,U,S,P,N,la,high.eq,B,A,R,E,I,C];rcases h.vCases with C|⟨C,H0,K0,L0,R0,S0⟩;linarith only[f,J,O,un,P,N,ie,high.eq,B,A,R,I,C];linarith only[f,J,O,U,S,un,P,hg,ie,high.eq,B,A,R,C];obtain I|I:=step53 r 91;linarith only[f,J,g,U,S,P,hg,ie,high.eq,B,A,R,F,I];linarith only[J,Q,O,U,S,t,N,ie,D,B,A,R,I]
   ·linarith only[K,l,O,W,P,N,ie,lm,high.eq,D,B,A,R]
   ·rcases se D B with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨E,d⟩|⟨E,d,A0,I0⟩|⟨E,d,A0,I0⟩|⟨E,d,A0,I0,V0⟩|⟨E,d,A0,I0,V0⟩;rcases h.vCases with F|⟨F,o,x,E0,D0,J0⟩;obtain I|I:=h.byT74 0;obtain C|C:=h.byR74 43;linarith only[f,J,K,l,t,P,ie,high.eq,high.w5,B,A,E,I,C];obtain V|V:=step53 k 138;linarith only[J,K,Q,um,N,ie,lm,high.eq,D,B,A,C,V];linarith only[J,K,Q,O,t,N,D,A,eq7,F,C,V];obtain C|C:=h.byR74 42;linarith only[f,J,K,Q,g,C0,W,P,lm,high.w2,B,A,C];rcases h.uCases with V|⟨V,M0,T0,N0,U0⟩;obtain s|s:=step53 T 96;obtain j|j:=step53 k 138;linarith only[J,K,Q,N,ie,lm,high.eq,D,B,A,C,V,j];linarith only[J,K,O,N,ie,D,A,eq7,F,C,V,j];obtain j|j:=step53 k 138;linarith only[J,K,Q,N,ie,lm,high.eq,D,B,A,C,V,j];linarith only[J,K,O,N,ie,D,A,eq7,F,C,V,j];obtain s|s:=h.byR74 43;linarith only[f,J,K,l,t,P,ie,high.eq,high.w5,B,A,V,s];obtain j|j:=h.byT74 23;obtain B0|B0:=step53 k 138;linarith only[l,g,ie,high.w5,D,B,s,B0];linarith only[J,K,Q,O,t,N,D,A,eq7,F,s,B0];obtain B0|B0:=step53 k 138;linarith only[J,K,Q,um,N,ie,lm,high.eq,D,B,A,s,B0];linarith only[J,K,Q,O,t,N,D,A,eq7,F,s,B0];clear * - E D0;omega;obtain F|F:=h.byR74 42;linarith only[f,J,K,l,C0,W,P,hg,lm,high.eq,B,A,F];rcases h.vCases with I|⟨I,W0,Y0,Z0,A1,B1⟩;linarith only[J,K,O,ut,N,ie,high.eq,D,B,A,E,d,F,I];linarith only[J,K,O,P,N,ie,high.eq,high.w2,D,B,A,I,W0];rcases h.vCases with F|⟨F,o,x,E0,D0,J0⟩;linarith only[J,K,O,P,N,lm,high.eq,high.w2,D,B,A,d,F];linarith only[J,K,O,P,N,high.eq,high.w2,D,B,A,A0,F,o];rcases h.vCases with F|⟨F,o,x,E0,D0,J0⟩;obtain I|I:=ubS (ubj a) (by decide) 0;linarith only[g,ay,ie,lm,high.eq,d,I];obtain C|C:=step53 k 138;linarith only[J,K,l,ut,ya,N,ie,lm,high.eq,D,B,A,E,I,C];linarith only[f,J,K,Q,O,ut,hg,high.eq,A,eq7,E,d,F,C];linarith only[Q,ie,A0,F];rcases h.vCases with F|⟨F,o,x,E0,D0,J0⟩;obtain I|I:=ubS (ubj a) (by decide) 0;linarith only[J,K,Q,ut,ay,N,ie,lm,high.eq,D,B,A,E,d,I];obtain C|C:=step53 k 138;linarith only[J,K,Q,um,ya,N,ie,lm,high.w5,D,B,A,I,C];linarith only[f,J,K,Q,O,ut,hg,high.eq,A,eq7,E,d,F,C];linarith only[ie,high.w2,d,F,o]
    ·linarith only[J,K,Q,O,C0,C1,P,N,high.w2,high.w5,D,A,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 D with E|⟨E,d⟩|E;linarith only[J,K,Q,O,W,U,S,P,ie,high.eq,D,m,y,E];linarith only[K,Q,O,W,U,S,P,ie,high.eq,D,m,y,E,d];linarith only[J,K,Q,O,C0,W,um,high.eq,high.w5,D,m,y,E]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 D with E|⟨E,d,A0⟩|E;linarith only[J,K,Q,O,W,U,S,P,ie,high.eq,D,m,y,E];linarith only[Q,O,W,U,S,P,N,ie,high.eq,high.w2,y,E,d,A0];linarith only[J,K,Q,O,C0,W,um,high.eq,high.w5,D,m,y,E]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[J,K,Q,O,W,U,S,P,N,ie,high.eq,high.w2,m,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uBSd:Rules53 .f 32 ⟨7936,7936,-22912,5516,5940,-11456,-2420,0,818,0,0,1760,-3838,0,358,272,53⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,l,s,E,uv,av,uk,ur,ue,yn,ya,t,cm,rb⟩,B,_,C,_,n,j,Q,K,D,_,G0,o,R,_,_,_,_,_,_,H0⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -32 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[t0,erz,ezr,B,o,l,l0,x0,y0]
  ·linarith only[erz,B,ezr,o,l,C,D,y0,t0]
  ·have tf:4*(k-r+w)≤ -32:=by omega
   obtain N|N:=h.byR74 3
   ·linarith only[N,n,kwz,ez,tf]
   ·obtain O|O:=ubV hb0 (by decide) (-2)
    ·linarith only[K,ez,kwz,B,j,kz,E,C,D,y0,O]
    ·rcases h.vCases with A|⟨A,x,A0,B0,C0,D0⟩
     ·rcases h.uCases with S|⟨S,d,E0,F0,m⟩;rcases h.ucJ with ⟨I,F⟩|⟨I,F⟩|⟨I,F,J,V⟩|⟨I,F,J,V⟩|⟨I,F,J,V⟩|⟨I,F,J,V⟩|⟨I,F,J,V⟩;obtain U|U:=h.byT74 0;linarith only[U,S,I];linarith only[Q,N,A,B,R,U,C,D,y0,K,O];obtain U|U:=ubS (ubj a) (by decide) 0;obtain P|P:=step53 r 8;linarith only[P,N,A,B,H0,E,C,D,y0,tf];linarith only[t,K,P,F,B,A,j,E,C,D,y0,U,O];obtain P|P:=step53 k 0;obtain W|W:=step53 r 8;linarith only[N,W,B,A,E,C,D,y0,kz,tf];obtain g|g:=step53 e 0;linarith only[A,Q,g,W,B,R,E,C,D,y0,O];linarith only[g,Q,n,W,R,P,ez,O];linarith only[j,N,B,P,A,E,C,D,y0,ez,tf];linarith only[K,F,B,R,J,Q,E,C,D,y0,A,tf];linarith only[F,Q,B,R,J,K,E,C,D,y0,A,tf];linarith only[K,F,B,R,J,Q,E,C,D,y0,A,tf];linarith only[K,Q,F,B,R,J,E,C,D,y0,A,tf];linarith only[K,Q,F,B,R,J,E,C,D,y0,A,tf];linarith only[d,K,N,B,m,A,C,D,y0,s,tf]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv A
      rcases h.neg hz with S|⟨S,d⟩;linarith only[S,kz,ve,B,A,G0,E,C,D,y0,tf];obtain I|I:=h.byR74 4;linarith only[A,d,I,ve,tf];linarith only[E,I,j,B,S,A,C,D,y0,O]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨V,P,W,Q,d,R,g,j,l,m,n,o,s,t⟩,C,_,D,_,_,E,O,F,I,_,J,S,K,_,_,_,_,_,_,U⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨N,B⟩|⟨N,B⟩;rcases hf with A|A;linarith only[E,A,F,U,O,C,K,J,Q,D,I,B,hg];linarith only[F,A,U,O,E,C,K,J,R,S,P,D,I,B,hg];rcases hf with A|A;linarith only[O,N,F,E,J,C,K,A,Q,D,I,B,hg];linarith only[her,ef,F,J,E,C,K,R,A,S,P,D,I,B,hg]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨W,m,um,I,uv,n,uk,ur,ue,yn,ya,ay,g,rb⟩,l,_,_,_,t,R,E,A,_,_,O,o,F,_,_,_,_,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain P|P:=h.step hg
  ·specialize eqn P
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨N,Q⟩|⟨N,Q,V,j⟩|⟨N,Q,V,j⟩|⟨N,Q,V⟩
   ·rcases nu with B|B;linarith only[hk,O,E,B,l,F,A,n,o,m,N,hX,Q,lmu,hg];linarith only[E,hk,O,R,B,l,F,A,I,N,hX,Q,lmu,hg]
   ·rcases nu with B|B;linarith only[hk,O,E,B,l,F,A,n,o,m,hg,N,j,xmu,Q];linarith only[E,hk,O,R,B,l,F,A,I,hg,N,j,xmu,Q]
   ·rcases nu with B|B;linarith only[hk,O,E,N,l,F,A,n,o,m,hg,B,xmu,lmu,j];obtain K|K:=h.byR74 7;linarith only[E,hk,A,lmu,N,l,F,K,I,hg,B,xmu,O,j];linarith only[E,hk,O,R,V,P,F,A,I,g,Q,K,j]
   ·rcases nu with B|B
    ·linarith only[hk,O,E,rv,B,l,F,A,n,o,m,hg,xmu,lmu,V]
    ·rcases uca nuq with K|⟨K,S⟩
     ·linarith only[E,hk,O,R,B,P,F,A,I,Q,g,N,K,V]
     ·rcases h.vCases with J|⟨J,d,F0,A0,G0,H0⟩
      ·obtain D|D:=step53 k (-1);linarith only[O,W,t,ie,F,E,hk,D];obtain C|C:=step53 i 0;obtain U|U:=step53 k 0;linarith only[W,F,C,t,P,hk,E,U,I,Q,g,N,V];linarith only[hk,W,J,A,P,R,I,Q,g,N,U,V];linarith only[W,D,ie,P,A,hk,I,Q,g,N,C,V]
      ·have vr:=hv J
       obtain D|D:=h.byR74 0;linarith only[vr,A,D];obtain C|C:=step53 k 2;linarith only[A0,D,C,R,J,ie,hk];linarith only[D,A,I,P,hk,J,R,Q,g,N,C,V]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with B|B
   ·linarith only[hk,O,E,rv,B,n,F,A,g,o,m,y,xmu,lmu,P]
   ·rcases h.bucket hg with K|⟨K,S⟩|⟨K,S⟩|⟨K,S⟩
    ·clear * - K P;omega
    ·rcases uca nuq with J|⟨J,d⟩
     ·linarith only[E,hk,O,R,B,A,F,S,I,y,J,xmu,lmu,P]
     ·rcases h.vCases with D|⟨D,B0,C0,x,D0,E0⟩
      ·linarith only[J,W,D,hk,F,E,A,I,d,S,xmu,y,P]
      ·have vr:=hv D
       obtain C|C:=h.byR74 0;linarith only[vr,A,C];linarith only[J,C,ie,R,A,hk,F,E,I,d,S,xmu,y,P]
    ·rcases uca nuq with J|⟨J,d⟩
     ·linarith only[E,S,O,R,B,hk,F,A,I,y,J,xmu,lmu,K]
     ·rcases h.vCases with D|⟨D,B0,C0,x,D0,E0⟩
      ·obtain C|C:=step53 k (-1);linarith only[O,W,t,ie,F,E,hk,C];obtain U|U:=step53 i 0;obtain s|s:=step53 k 0;linarith only[J,W,F,U,t,xmu,hk,E,s,I,d,S,y,K];linarith only[hk,J,W,D,A,xmu,R,I,d,s,S,y,K];linarith only[J,W,C,ie,xmu,A,hk,I,d,U,S,y,K]
      ·have vr:=hv D
       obtain C|C:=h.byR74 0;linarith only[vr,A,C];obtain U|U:=step53 k 2;linarith only[x,C,U,R,D,ie,hk];linarith only[J,C,A,I,xmu,hk,D,R,d,U,S,y,K]
    ·linarith only[E,hk,O,R,S,B,F,A,I,y,rv,xmu,lmu,g]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,m,um,S,uv,V,uk,ur,ue,yn,ya,ay,P,rb⟩,G0,_,O,_,U,j,I,B,K,_,J,l,E,_,_,_,x,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with D|⟨D,W⟩|⟨D,W⟩|⟨D,W⟩
  ·specialize one D
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨A,C,N,A0⟩|⟨A,C,N⟩|⟨A,C,N⟩|⟨A,C⟩|⟨A,C,N,A0⟩|⟨A,C,N⟩|⟨A,C,N,_⟩|⟨A,C⟩
   ·linarith only[hw,high.eq,E,J,U,I,x,A,hg]
   ·linarith only[U,hw,J,x,I,E,A,high.eq,hg]
   ·linarith only[high.eq,I,V,J,B,G0,E,l,hg,la,C,K,N,A]
   ·obtain F|F:=h.byR74 14;rcases h.vCases with Q|⟨Q,d,B0,n,C0,D0⟩;obtain R|R:=h.byR74 13;linarith only[R,high.eq,J,U,x,I,E,B,hg,A];obtain s|s:=step53 k 17;rcases h.uCases with E0|⟨E0,K0,H0,L0,M0⟩;obtain o|o:=step53 i 0;linarith only[s,U,high.eq,F,o,E,hg,la];rcases h.ueM high with ⟨g,t⟩|g|⟨g,t,F0,I0⟩|⟨g,t,F0,I0⟩;linarith only[E0,J,R,o,I,D,g,P,B,E,O,K,C,A];linarith only[R,high.eq,P,o,D,ie,B,S,O,K,C,g,A];linarith only[U,high.eq,J,t,B,E,I,hg,F,A];linarith only[E,U,I,high.eq,F,F0,hg,B,A];linarith only[E,high.eq,F,H0,U,A,B,hg,J,I];linarith only[high.eq,Q,s,R,G0,E,B,j,la,S,O,K,C,A];linarith only[high.eq,d,n,F,hg,B,A];rcases h.vCases with Q|⟨Q,d,B0,n,C0,D0⟩;linarith only[F,B,A,D,E,Q,S,O,K,C,I,P];linarith only[Q,high.eq,j,ie,F,D,A,S,O,K,C,d,P]
   ·linarith only[V,high.eq,E,I,J,G0,B,hg,l,m,C,N,A0,A]
   ·obtain F|F:=h.byR74 11;rcases h.vCases with Q|⟨Q,d,B0,n,C0,D0⟩;obtain R|R:=h.byR74 10;linarith only[J,U,R,x,high.eq,B,E,hg,I,A];linarith only[P,Q,B,I,D,E,R,S,O,C,N,A];linarith only[F,d,high.eq,n,B,hg,A];linarith only[F,I,j,J,D,E,B,P,S,O,C,N,A]
   ·rcases h.vCases with F|⟨F,J0,N0,O0,P0,Q0⟩;linarith only[J,lm,F,high.eq,D,V,P,B,l,m,C,K,N,A];linarith only[F,j,high.eq,D,B,P,high.w2,S,C,K,N,J0,A]
   ·rcases se D A with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[j,J,B,D,high.w5,P,high.w2,S,O,K,y7,A]
    ·linarith only[ge8,B,J,j,D,high.w5,P,high.w2,S,O,K,C]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[V,high.eq,J,W,high.w2,E,B,I,l,m,O,K,y,D]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[V,W,J,high.w2,high.eq,E,B,I,l,m,O,K,y,D]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[V,high.eq,J,high.w2,W,E,B,I,l,m,O,K,y,D]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
section
section ProofsPrice73bill73F606r0gen71
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uASI {P:ℤ} (hp0:128≤P):Rules53 .f P ⟨40000003000,12558142535,-39999997000,9147287022,10852713378,-20000000000,-3410852713,0,3488372093,26976744306,0,40000000200,-7984495924,10,542635659,0,193798450⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨⟨re,g,um,I,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩,B,C,E,D,m,K,S,U,_,n,_,N,E0,_,_,_,_,_,F0,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[B,F0,E0,D,C,re,g,I,ezr,erz,t0,l0,y0]
  ·linarith only[B,E,K,m,D,C,h.oddLimit,g,I,yn,hmin,ezr,erz,t0,y0]
  ·have tf:4*(k-r+w)≤ -H:=by omega
   obtain Q|Q:=ubV hwke (by decide) (-1)
   ·linarith only[m,ez,kwz,Q]
   ·rcases h.neg hz with V|⟨V,o⟩
    ·rcases h.vCases with A|⟨A,s,t,j,x,d⟩
     ·rcases h.ucJ with ⟨J,F⟩|⟨J,F⟩|⟨J,F,O,W⟩|⟨J,F,O,W⟩|⟨J,F,O,W⟩|⟨J,F,O,W⟩|⟨J,F,O,W⟩;linarith only[B,E,U,K,D,S,C,uk,hmin,tf,y0,Q,A,J];obtain l|l:=ubS (ubj a) (by decide) 0;obtain R|R:=step53 e 0;linarith only[B,E,D,S,C,N,I,hmin,tf,y0,Q,V,A,R];linarith only[B,E,K,D,C,N,I,ay,hmin,tf,y0,Q,A,F,l,R];obtain R|R:=step53 w 0;linarith only[B,E,n,K,D,C,N,I,hmin,tf,y0,Q,A,R];linarith only[B,E,U,m,D,S,C,N,I,hmin,ez,tf,y0,R];linarith only[B,E,U,K,D,S,C,N,I,hmin,tf,y0,A,F,O];linarith only[B,E,U,K,D,S,C,N,I,hmin,tf,y0,A,F,O];linarith only[B,E,U,K,D,S,C,N,I,hmin,tf,y0,A,F,O];linarith only[B,E,U,K,D,S,C,N,I,hmin,tf,y0,A,F,O];linarith only[B,E,U,K,D,S,C,N,I,hmin,tf,y0,A,F,O]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv A
      linarith only[B,E,K,D,C,N,hmin,tf,y0,V,A,j,d,ve]
    ·rcases h.vCases with A|⟨A,s,t,j,x,d⟩
     ·linarith only[B,E,n,K,D,C,g,I,hmin,tf,y0,Q,V,A]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv A
      obtain J|J:=ubV hwke (by decide) 0;linarith only[o,A,ve,J];linarith only[B,E,n,K,D,C,N,hmin,tf,y0,V,A,d,J]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨⟨d,D,g,E,N,S,j,l,m,n,o,s,V,t⟩,O,F,I,J,_,R,K,_,_,W,U,_,_,_,_,_,_,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨C,B⟩|⟨C,B⟩;rcases hf with Q|Q;rcases more (by omega) with A|A;linarith only[O,I,R,J,K,F,D,E,N,S,hmin,hg,ie,B,Q,A];linarith only[O,I,U,J,K,F,D,E,N,hmin,hg,ie,C,B,A];rcases more (by omega) with A|A;linarith only[O,I,W,R,J,K,F,D,E,S,hmin,hg,ie,C,B,A];linarith only[O,I,U,J,K,F,D,E,N,hmin,hg,ie,C,B,A];linarith only[I,R,J,K,F,D,E,N,V,hmin,ie,gr,her,C,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨⟨re,B,um,C,U,g,uk,ur,ue,yn,ya,ay,j,rb⟩,I,D,_,E,_,S,F,V,_,D0,W,_,F0,_,_,_,E0,_,H0,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain N|N:=h.step hg
  ·specialize eqn N
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨J,O⟩|⟨J,O,l,K⟩|⟨J,O,l,K⟩|⟨J,O,l⟩;rcases nu with A|A;linarith only[I,S,E0,E,F,D,B,C,g,hmin,hg,ie,hk,hL,J,O,A];linarith only[I,W,E,F,D,B,C,U,hmin,hg,ie,hk,hL,J,O,A];rcases nu with A|A;linarith only[I,S,E0,E,F,D,B,C,g,hmin,hg,ie,hk,J,O,K,A];linarith only[I,V,E,F,D,B,C,U,hmin,hg,ie,hk,J,O,K,A];rcases nu with A|A;linarith only[I,S,E0,E,F,D,B,C,g,hmin,hg,ie,hk,lmu,J,K,A];obtain Q|Q:=h.byR74 31;linarith only[I,V,W,E,F,D,B,C,hmin,hg,hk,lmu,J,K,A,Q];obtain R|R:=h.byH74 8;linarith only[I,S,E,F,D,B,C,U,ie,hk,N,O,K,Q,R];obtain m|m:=h.byR74 35;linarith only[I,V,W,E,F,D,B,C,hg,hk,lmu,J,K,A,R,m];obtain n|n:=h.byH74 9;linarith only[I,S,E,F,D,B,C,U,ie,hk,N,O,K,m,n];obtain o|o:=h.byR74 39;linarith only[I,V,W,E,F,D,B,C,hg,hk,lmu,J,K,A,n,o];obtain s|s:=h.byH74 10;linarith only[I,S,E,F,D,B,C,U,ie,hk,N,O,K,o,s];obtain t|t:=h.byR74 43;linarith only[I,V,W,E,F,D,B,C,hg,hk,lmu,J,K,A,s,t];obtain x|x:=h.byH74 11;linarith only[I,S,E,F,D,B,C,U,ie,hk,N,O,K,t,x];obtain A0|A0:=h.byR74 47;linarith only[I,V,W,E,F,D,B,C,hg,hk,lmu,J,K,A,x,A0];obtain B0|B0:=h.byH74 12;linarith only[I,S,E,F,D,B,C,U,ie,hk,N,O,K,A0,B0];obtain C0|C0:=h.byR74 51;linarith only[I,V,W,E,F,D,B,C,hg,hk,lmu,J,K,A,B0,C0];linarith only[I,W,E,F,D,B,C,U,hg,ie,hk,lmu,J,K,A,C0];linarith only[I,D0,S,H0,E,F,D,B,C,hmin,hk,rv,N,J,l]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with A|A;linarith only[S,E0,E,F,D,B,C,g,j,hmin,ie,hk,rv,lmu,N,y,A];rcases uca nuq with Q|⟨Q,G0⟩;linarith only[V,E,F,D,B,C,U,j,hmin,ie,hk,lmu,N,y,A,Q];rcases h.bucket hg with R|⟨R,d⟩|⟨R,d⟩|⟨R,d⟩;linarith only[hmin,N,R];linarith only[D0,F0,E,F,D,B,C,hmin,ie,hk,rv,N,y,A,Q,d];linarith only[D0,F0,E,F,D,B,C,j,hmin,ie,hk,rv,y,A,Q,R];linarith only[D0,F0,E,F,D,B,C,j,hmin,ie,hk,rv,y,A,Q,d]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨⟨re,N,um,F,uv,R,uk,ur,ue,yn,ya,ay,cm,rb⟩,K,D,U,J,n,E,Q,x,_,d,A0,l,B0,_,_,_,o,_,_,_⟩:=h.udq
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
  rcases h.bucket hg with C|⟨C,W⟩|⟨C,W⟩|⟨C,W⟩
  ·specialize one C
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨A,B,I,m⟩|⟨A,B,I⟩|⟨A,B,I⟩|⟨A,B⟩|⟨A,B,I,m⟩|⟨A,B,I⟩|⟨A,B,I,_⟩|⟨A,B⟩
   ·linarith only[n,A0,o,B0,Q,hmin,hg,hw,high.eq,A]
   ·linarith only[n,A0,o,B0,Q,hmin,hg,hw,high.eq,A]
   ·linarith only[K,x,n,Q,D,N,F,hmin,hg,ie,la,hw,high.eq,A,B,I]
   ·linarith only[K,U,d,E,J,Q,D,N,F,R,hmin,hg,ie,high.eq,A,B]
   ·linarith only[K,d,E,J,Q,D,N,F,R,hmin,hg,ie,high.eq,A,B,m]
   ·linarith only[K,U,d,E,J,Q,D,N,F,R,hmin,hg,ie,high.eq,A,I]
   ·rcases h.ubv high with ⟨V,O⟩|⟨V,O,S,g⟩|⟨V,O,S,g⟩|⟨V,O,S,g,s⟩|⟨V,O,S,g,s⟩;linarith only[K,E,J,D,uv,R,hmin,ie,lm,high.eq,high.w2,C,A,B,I,V];linarith only[K,d,E,J,D,l,F,hmin,ie,high.eq,high.w2,C,A,B,I,O];rcases h.vCases with j|⟨j,t,E0,F0,G0,H0⟩;linarith only[K,E,o,J,D,l,F,hmin,lm,high.eq,C,A,B,I,O,j];linarith only[x,E,high.w2,S,j,t];linarith only[K,E,J,D,l,F,hmin,ie,lm,high.eq,C,A,B,I,O,S];linarith only[K,E,J,D,l,F,hmin,ie,lm,high.eq,C,A,B,I,O,S]
   ·rcases se C A with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     linarith only[K,U,E,J,D,N,F,hmin,ie,lm,high.eq,high.w2,high.w5,C,A,y7]
    ·linarith only[K,U,E,J,D,N,F,hmin,ie,lm,high.eq,high.w2,high.w5,C,B,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[U,E,J,Q,D,N,F,R,hmin,ie,lm,high.eq,high.w2,C,W,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[U,d,E,J,Q,D,N,F,R,cm,hmin,ie,high.eq,high.w2,C,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[U,E,J,D,N,F,R,hmin,ie,lm,la,high.eq,high.w2,C,W,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsPrice73bill73F606r0gen71
end
