-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Sky080

set_option autoImplicit false
set_option Elab.async true
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzRoundBundle -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable {P Q : Panel} {A D : I → Frame} {q : I → ℕ} {E S h u μ ν : ℕ} {d : Plan}
open Congruence Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {z : K} {s n o : ℕ}
variable {m : Bool}
namespace Adjust
namespace Round
variable (p : Round)
variable {b e : ℕ} (R : Cards P A q)
theorem const_all {ι : Type} [Fintype ι] (hc : Fintype.card ι = sites) (k : ℕ) :
    (∑ _ : ι, k) = sites*k := by
  rw [sum_const,smul_eq_mul,card_univ,hc]
theorem bundle (hs : p.Sound) (he : e ≤ E) :
    (p.s*E+p.d.B)*
      ((primary p.boost p.d R.tags).fullFee + (secondary p.d R.tags).fullFee) +
      (Pulse.prices (R.mobile p.d) p.d.B p.d.w (p.s*E) E +
        ∑ i, Cards.slopeFee p.d (p.s*E) E (R.tags i)) ≤
    E*(profile R a b).charge p + (p.s*E-e-p.d.B)*
      ((primary p.boost p.d R.tags).subFee q + (secondary p.d R.tags).subFee R.second) +
        sites*((p.d.B+1)*10000000) := by
  have h := sum_le_sum (s := (univ : Finset I)) fun i _ => p.per_site (R.tags i) hs he
  simp only [sum_add_distrib,← mul_sum] at h
  rw [const_all (ι := I) (by rw [IRSProfile.card_index]),sum_charge (a := a) R b p] at h
  simp only [primary,secondary,Scheme.fullFee,Scheme.subFee,Pulse.prices,Cards.mobile,
    Cards.second,Cards.tags,allFee,main,shadow,Entry.main,sum_add_distrib] at h ⊢
  rw [Nat.mul_left_comm sites (p.d.B+1) 10000000]
  exact h
theorem bank_fee (hs : p.Sound) (he : e ≤ E) :
    Congruence.fee p.u p.d.w (p.s*E+p.d.B) a ≤ E*(p.bank*a) +
      Congruence.rebate p.u p.d.w (p.s*E-e) a +
      p.d.B*(p.d.w+1)*a*tri p.u + (p.d.w+1)*p.u*(p.u*100000000) := by
  have h₁ := hs.match_eq.2.2.2.2.2.1
  have h₂ : (p.s-1)*E ≤ p.s*E-e := by
    have := p.delta (E := E) hs.safe
    omega
  unfold Congruence.fee Congruence.rebate
  linarith only [congrArg ((E*a)*·) h₁,Nat.mul_le_mul_right (p.d.w*a*tri (p.u-4)) h₂]
theorem slack {M : ℕ} (hs : p.Sound) (ha : a ≤ 21100)
    (he : 1000000000 ≤ E) (hM : M ≤ 10000*80000000) :
    4*M + sites*((p.d.B+1)*10000000) + p.d.B*(p.d.w+1)*a*tri p.u +
      (p.d.w+1)*p.u*(p.u*100000000) < 1000000*E := by
  obtain ⟨_,hB,_,hw,_,_,hu,_⟩ := hs.safe
  have ht := hs.match_eq.2.2.2.2.2.2.1
  have hw' : p.d.w+1 ≤ 46 := by omega
  have h₁ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB hw') ha) ht
  have h₂ := Nat.mul_le_mul (Nat.mul_le_mul hw' hu) (Nat.mul_le_mul_right 100000000 hu)
  unfold sites
  omega
end Round
end Adjust
end Deck
end Pressure
end Quartz71
end
end

/- QuartzRoundYield -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable {P Q : Panel} {A D : I → Frame} {q : I → ℕ} {E S h u μ ν : ℕ} {d : Plan}
open Congruence Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {z : K} {s n o : ℕ}
variable {m : Bool}
namespace Adjust
namespace Round
variable (p : Round)
variable (v : Profile)
def height := p.income v-p.debt v
theorem room (hr : p.Ready v) :
    d₀*p.d.B+v.x ≤ p.height v ∧ p.height v ≤ 80000000 ∧
    p.height v + p.debt v = p.income v := by
  obtain ⟨_,hf,_,hc⟩ := hr
  unfold floor at hf
  unfold ceiling at hc
  unfold height
  omega
theorem produce (hs : p.Sound) (hr : p.Ready v) :
    let H := p.height v
    let M := layers (p.d.B-4) (p.d.w-1) (H-(4*d₀+v.x))
    M ≤ 10000*80000000 ∧
    (p.s-1)*M + v.charge p + p.bank*v.a + 1000000 ≤
      p.s*layers p.d.B p.d.w H := by
  dsimp only
  obtain ⟨h₁,h₂,h₃⟩ := p.room v hr
  obtain ⟨hB,_,hw,_⟩ := hs.safe
  obtain ⟨hF,hG,hS,hT,hP,_,_,hZ⟩ := hs.match_eq
  have hl := Axis.linear (w := p.d.w) ((Nat.le_add_right _ v.x).trans h₁)
  have hm := Axis.cut hB hw h₁ (Nat.zero_le _) (H := 4*d₀+v.x) (by omega)
  rw [hF,hG] at hl
  rw [hS,hT,Nat.add_zero,Nat.mul_zero,Nat.add_zero] at hm
  constructor
  · exact le_trans ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hm))
      (Nat.mul_le_mul hZ h₂)
  · have h₀ := hr.1
    unfold balance at h₀
    linarith only [h₀,congrArg (p.s*·) hl,Nat.mul_le_mul_left (p.s-1) hm,
      congrArg (· * p.height v) hP,congrArg (p.primaryRate*·) h₃]
theorem drop_le (hr : p.Ready v) {m : ℕ} (hm : m ≤ v.M) :
    (2*v.n+p.μ)/(p.μ+1) + (m*(p.d.bM+4)+p.ν)/(p.ν+1) ≤ p.drop := by
  have hl := hr.2.2.1
  unfold loss at hl
  have h₁ := Nat.div_mul_le_self (2*v.n+p.μ) (p.μ+1)
  have h₂ := Nat.div_mul_le_self (m*(p.d.bM+4)+p.ν) (p.ν+1)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (p.μ+1)*(p.ν+1) by positivity)
  linarith only [hl,Nat.mul_le_mul_right (p.ν+1) h₁,Nat.mul_le_mul_right (p.μ+1) h₂,
    Nat.mul_le_mul_right ((p.d.bM+4)*(p.μ+1)) hm,Nat.zero_le p.μ,Nat.zero_le p.ν]
end Round
end Adjust
end Deck
end Pressure
end Quartz71
end
end

/- QuartzRoundStack -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable {P Q : Panel} {A D : I → Frame} {q : I → ℕ} {E S h u μ ν : ℕ} {d : Plan}
open Congruence Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {z : K} {s n o : ℕ}
variable {m : Bool}
namespace Adjust
namespace Round
variable (p : Round)
variable (v : Profile) {b e : ℕ}
theorem stack {f x g : ℕ} (hs : p.Sound) (hr : p.Ready v)
    (ha : v.a ≤ 21100) (he : 1000000000 ≤ e) (he' : E = e+4)
    (hb : (p.s*E+p.d.B)*f+x ≤ E*v.charge p + (p.s*E-e-p.d.B)*g +
      sites*((p.d.B+1)*10000000)) :
    (p.s*E-e)*layers (p.d.B-4) (p.d.w-1) (p.height v-(4*d₀+v.x)) +
      (p.s*E+p.d.B)*f + Congruence.fee p.u p.d.w (p.s*E+p.d.B) v.a + x <
    p.s*E*layers p.d.B p.d.w (p.height v) + (p.s*E-e-p.d.B)*g +
      Congruence.rebate p.u p.d.w (p.s*E-e) v.a := by
  obtain ⟨ht,hm⟩ := p.produce v hs hr
  have hx := p.slack (E := E) hs ha (by omega) ht
  have hp := p.bank_fee (E := E) (a := v.a) (e := e) hs (by omega)
  have hw : p.s*E-e = (p.s-1)*E+4 := by
    have := p.delta (E := E) hs.safe
    omega
  rw [hw] at hp ⊢
  rw [hw] at hb
  linarith only [hp,hx,hb,Nat.mul_le_mul_left E hm]
theorem fit_actual (R : Cards P A q) (hs : p.Sound) (hr : p.Ready (profile R a b))
    (ha : a ≤ 21100) (he : 1000000000 ≤ degreeOf 3 P) (hP : 4*d₀ ≤ ht P) :
    let E := degreeOf 3 P+4
    fit R p.boost p.d (p.s*E) (p.height (profile R a b)) a p.u E := by
  have h := p.stack (profile R a b) hs hr ha he rfl
    (p.bundle (a := a) (b := b) R hs (Nat.le_add_right _ _))
  have hh : 4*d₀+(profile R a b).x = ht P := Nat.add_sub_of_le hP
  rw [hh] at h
  simp only [fit,Discount.combined,primary,secondary,profile] at h ⊢
  exact h
end Round
end Adjust
end Deck
end Pressure
end Quartz71
end
end

/- QuartzRoundUse -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
open Sheet
namespace Shared
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {P : Panel} {q : I → ℕ} {z y : K} {E : ℕ}
namespace Fixed
variable {h : Input r g t B V F a w} (C₀ : Fixed h E)
open Projection Deck Deck.Adjust
variable (R : Cards C₀.P (frame r B V F w) C₀.q)
theorem valid {p : Round} (hs : 1000000000 ≤ degreeOf 3 C₀.P)
    (he : p.boost = true → C₀.Exceptional R) (h₁ : p.Sound) (h₂ : p.Ready (C₀.facts R)) :
    Valid C₀ R p.boost p.d p.s (p.height (C₀.facts R)) p.u p.μ p.ν := by
  obtain ⟨hB,_,hw,_,hsize,hmin,hmax,hM,hb,_,hpaid⟩ := h₁.safe
  obtain ⟨_,hgt,hi⟩ := p.room (C₀.facts R) h₂
  have hP : 4*d₀ ≤ ht C₀.P := by
    have hh := C₀.height
    clear * - hh
    omega
  have hx : ht C₀.P ≤ 900000 := by
    have := C₀.ceiling
    clear * - this
    unfold d₀ at *
    omega
  have ha : a ≤ 21100 := by
    have h₃ := h.cap
    have h₄ := h.lower
    clear * - h₃ h₄
    omega
  refine ⟨he,hb,⟨⟨hB,hw⟩,hsize,hmin,hmax.trans (by decide),?_,hx,hgt⟩,?_,
    p.fit_actual R h₁ h₂ ha hs hP,hM,?_⟩
  · have hm := Nat.le_mul_of_pos_left (degreeOf 3 C₀.P+4) (show 0 < p.s from lt_of_lt_of_le (by decide) (p.width h₁.safe))
    clear * - hs hm hmax
    simp only [primary]
    omega
  · have hc := sum_credit (a := a) R B.natDegree h₁.safe
    have hh : 4*d₀+(C₀.facts R).x = ht C₀.P := Nat.add_sub_of_le hP
    rw [Round.income,Round.debt,hh] at hi
    rw [hc]
    clear * - hi
    simp only [facts,profile] at hi ⊢
    omega
  · have hd := p.drop_le (C₀.facts R) h₂ (mobile_le (a := a) R B.natDegree)
    simp only [facts,profile] at hd
    unfold outside
    exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 10000 (Nat.add_le_add_right hd 1)) _) hpaid
end Fixed
end Shared
end Axis
end Pressure
end Quartz71
end
end

/- QuartzRoundRow -/
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable {P Q : Panel} {A D : I → Frame} {q : I → ℕ} {E S h u μ ν : ℕ} {d : Plan}
open Congruence Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {z : K} {s n o : ℕ}
variable {m : Bool}
namespace Adjust
namespace Round
structure Row where
  a : ℤ
  b : ℤ
  m : ℤ
  n : ℤ
  j : ℤ
  x : ℤ
  M : ℤ
  R : ℤ
  c : ℤ
  deriving DecidableEq
namespace Row
variable (r s : Row) (v : Profile)
def dot :=
  r.a*v.a + r.b*v.b + r.m*v.m + r.n*v.n + r.j*v.j + r.x*v.x + r.M*v.M + r.R*v.R + r.c
def Holds := r.dot v ≤ 0
def add :=
  mk (r.a+s.a) (r.b+s.b) (r.m+s.m) (r.n+s.n) (r.j+s.j) (r.x+s.x)
    (r.M+s.M) (r.R+s.R) (r.c+s.c)
def times (k : ℕ) :=
  mk (k*r.a) (k*r.b) (k*r.m) (k*r.n) (k*r.j) (k*r.x) (k*r.M) (k*r.R) (k*r.c)
def check := decide (262144 * ((-r.a).toNat + (-r.b).toNat + (-r.m).toNat +
  (-r.n).toNat + (-r.j).toNat + (-r.x).toNat + (-r.M).toNat + (-r.R).toNat) < r.c)
variable {r s v}
theorem sum (h₁ : r.Holds v) (h₂ : s.Holds v) : (r.add s).Holds v := by
  unfold Holds dot at *
  simp only [add]
  linarith only [h₁,h₂]
theorem mul (h₁ : r.Holds v) (k : ℕ) : (r.times k).Holds v := by
  unfold Holds dot at *
  simp only [times]
  linarith only [mul_le_mul_of_nonneg_left h₁ (Int.natCast_nonneg k)]
theorem term (a : ℤ) {n : ℕ} (hn : n ≤ 262144) :
    0 ≤ a*(n : ℤ) + 262144*((-a).toNat : ℤ) := by
  by_cases ha : 0 ≤ a
  · positivity
  · have hp : ((-a).toNat : ℤ) = -a := by omega
    rw [hp]
    have h : (n : ℤ) ≤ 262144 := by omega
    linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ -a by omega)]
def Bounded (v : Profile) := v.a ≤ 262144 ∧ v.b ≤ 262144 ∧ v.m ≤ 262144 ∧
    v.n ≤ 262144 ∧ v.j ≤ 262144 ∧ v.x ≤ 262144 ∧ v.M ≤ 262144 ∧ v.R ≤ 262144
theorem bounded (h : v.Condition) : Bounded v := by
  unfold Profile.Condition sites d₀ at h
  unfold Bounded
  omega
theorem reject (hc : Bounded v) (h : r.Holds v) (ht : r.check = true) : False := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := hc
  unfold Holds dot at h
  unfold check at ht
  have hm := of_decide_eq_true ht
  push_cast at hm
  linarith only [hm,h,term r.a h₀,term r.b h₁,term r.m h₂,term r.n h₃,
    term r.j h₄,term r.x h₅,term r.M h₆,term r.R h₇]
end Row
end Round
end Adjust
end Deck
end Pressure
end Quartz71
end
end

/- QuartzRoundLine -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable {P Q : Panel} {A D : I → Frame} {q : I → ℕ} {E S h u μ ν : ℕ} {d : Plan}
open Congruence Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {z : K} {s n o : ℕ}
variable {m : Bool}
namespace Adjust
namespace Round
variable (p : Round)
variable (v : Profile)
def yieldRow : Row :=
  let c : ℤ := gain p.boost p.d .once
  ⟨p.u,0,0,c,(p.d.b₅ : ℤ)-c,-(p.d.k : ℤ),
    (gain p.boost p.d .mobile : ℤ)-c,(gain p.boost p.d .twice : ℤ)-c,
    (p.d.m : ℤ)*target - p.d.k*(4*(d₀ : ℤ)) - limit p.boost p.d*p.μ - p.d.bM*p.ν⟩
def invoice : Row :=
  let b := p.bill
  ⟨0,0,(b.third : ℤ)-b.low,(b.once : ℤ)-b.third,(b.fifth : ℤ)-b.once,0,
    (b.mobile : ℤ)-b.once,(b.twice : ℤ)-b.once,b.low*sites⟩
theorem yield_dot (h : v.Condition) :
    p.yieldRow.dot v = (p.income v : ℤ)-p.debt v := by
  obtain ⟨_,_,_,_,_,ht,_⟩ := h
  unfold yieldRow Row.dot income debt Profile.credit
  simp only
  zify at ht
  push_cast
  rw [← ht]
  ring
theorem invoice_dot (h : v.Condition) : p.invoice.dot v = v.charge p := by
  obtain ⟨_,_,_,h₁,h₂,h₃,_⟩ := h
  unfold Row.dot invoice Profile.charge
  simp only
  zify at h₁ h₂ h₃
  push_cast
  rw [← h₁,← h₂,← h₃]
  ring
def margin : Row :=
  let c : ℤ := (p.s-1 : ℕ)
  ((p.yieldRow.times p.primaryRate).add (Row.mk (-(p.bank : ℤ)) 0 0 0 0
    (c*p.sub) 0 0
    (c*(d₀*p.small+p.sub*(4*(d₀ : ℤ))) - p.s*(d₀ : ℤ)*p.big - 1000000))).add
    ⟨-p.invoice.a,-p.invoice.b,-p.invoice.m,-p.invoice.n,-p.invoice.j,-p.invoice.x,
      -p.invoice.M,-p.invoice.R,-p.invoice.c⟩
def floorRow : Row := p.yieldRow.add ⟨0,0,0,0,0,-1,0,0,-((d₀ : ℤ)*p.d.B)⟩
def lossRow : Row :=
  let μ : ℤ := p.μ+1
  let ν : ℤ := p.ν+1
  ⟨0,0,0,-(2*ν),0,0,-((p.d.bM+4 : ℤ)*μ),0,(p.drop : ℤ)*μ*ν-2*μ*ν⟩
def ceilingRow : Row :=
  let y := p.yieldRow
  ⟨-y.a,-y.b,-y.m,-y.n,-y.j,-y.x,-y.M,-y.R,80000000-y.c⟩
theorem margin_dot :
    p.margin.dot v = p.primaryRate*p.yieldRow.dot v - p.invoice.dot v -
      p.bank*(v.a : ℤ) + (p.s-1 : ℕ)*((d₀ : ℤ)*p.small+p.sub*(4*(d₀ : ℤ)+v.x)) -
      p.s*(d₀ : ℤ)*p.big - 1000000 := by
  simp only [Row.dot,margin,Row.add,Row.times]
  push_cast
  ring
theorem floor_dot :
    p.floorRow.dot v = p.yieldRow.dot v - (d₀ : ℤ)*p.d.B - v.x := by
  simp only [Row.dot,floorRow,Row.add]
  ring
theorem ceiling_dot :
    p.ceilingRow.dot v = 80000000 - p.yieldRow.dot v := by
  simp only [Row.dot,ceilingRow]
  ring
end Round
end Adjust
end Deck
end Pressure
end Quartz71
end
end

/- QuartzRoundConflict -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable {P Q : Panel} {A D : I → Frame} {q : I → ℕ} {E S h u μ ν : ℕ} {d : Plan}
open Congruence Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {z : K} {s n o : ℕ}
variable {m : Bool}
namespace Adjust
namespace Round
variable (p : Round)
variable (v : Profile)
def Conflict := p.margin.Holds v ∨ p.floorRow.Holds v ∨ p.lossRow.Holds v ∨ p.ceilingRow.Holds v
theorem conflict (hc : v.Condition) (h : ¬p.Ready v) : p.Conflict v := by
  rcases p.failure v h with h₀ | h₁ | h₂ | h₃
  · left
    rw [Row.Holds,p.margin_dot,p.yield_dot v hc,p.invoice_dot v hc]
    unfold balance at h₀
    zify at h₀
    push_cast
    linarith only [h₀]
  · right; left
    rw [Row.Holds,p.floor_dot,p.yield_dot v hc]
    unfold floor at h₁
    zify at h₁
    push_cast
    linarith only [h₁]
  · right; right; left
    simp only [Row.Holds,Row.dot,lossRow]
    unfold loss at h₂
    zify at h₂
    push_cast
    linarith only [h₂]
  · right; right; right
    rw [Row.Holds,p.ceiling_dot,p.yield_dot v hc]
    unfold ceiling at h₃
    zify at h₃
    linarith only [h₃]
def Covered (v : Profile) (b : Bool) :=
  ∃ p : Round, p.Sound ∧ p.boost = b ∧ p.Ready v
theorem omitted {b : Bool} (hc : v.Condition) (h : ¬Covered v b)
    (hs : p.Sound) (hb : p.boost = b) : p.Conflict v :=
  p.conflict v hc (fun ht => h ⟨p,hs,hb,ht⟩)
end Round
end Adjust
end Deck
end Pressure
end Quartz71
end
end

/- QuartzRoundBase -/
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable {P Q : Panel} {A D : I → Frame} {q : I → ℕ} {E S h u μ ν : ℕ} {d : Plan}
open Congruence Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {z : K} {s n o : ℕ}
variable {m : Bool}
namespace Adjust
namespace Round
variable (v : Profile)
structure Base : Prop where
  h0 : Row.Holds ⟨1,-1,0,0,0,0,0,0,891⟩ v
  h1 : Row.Holds ⟨-1,1,0,0,0,0,0,0,-5310⟩ v
  h2 : Row.Holds ⟨0,1,0,0,0,0,0,0,-21100⟩ v
  h3 : Row.Holds ⟨0,0,1,0,0,0,0,0,-262144⟩ v
  h4 : Row.Holds ⟨0,0,-1,1,0,0,0,0,0⟩ v
  h5 : Row.Holds ⟨0,0,0,-1,1,0,1,1,0⟩ v
  h6 : Row.Holds ⟨0,0,-1,-2,-1,3,0,0,131071⟩ v
  h7 : Row.Holds ⟨0,3,0,1,0,-1,0,0,0⟩ v
  h8 : Row.Holds ⟨0,6,2,1,3,-3,0,0,-393213⟩ v
  h9 : Row.Holds ⟨0,8,3,1,4,-5,0,0,-524284⟩ v
  h10 : Row.Holds ⟨3,1,-2,-1,-2,2,0,0,393213⟩ v
  h11 : Row.Holds ⟨6,2,-3,-3,-4,5,0,0,524280⟩ v
  h12 : Row.Holds ⟨0,0,-1476,-1452,-1428,2052,0,0,302580000⟩ v
  h13 : Row.Holds ⟨0,0,0,-1,0,0,0,0,6200⟩ v
  h14 : Row.Holds ⟨0,0,0,0,0,-1,0,0,32000⟩ v
  h15 : Row.Holds ⟨0,0,0,0,0,0,1,0,-262144⟩ v
  h16 : Row.Holds ⟨0,0,0,0,0,0,-1,0,0⟩ v
theorem base (h : v.Condition) : Base v := by
  unfold Profile.Condition sites d₀ at h
  constructor <;> simp only [Row.Holds,Row.dot] <;> omega
theorem ordinary_row (h : v.ordinary) : Row.Holds ⟨0,6,3,2,4,-5,-1,0,-524284⟩ v := by
  unfold Profile.ordinary d₀ at h
  simp only [Row.Holds,Row.dot]
  omega
theorem balanced_row (h : v.balanced) : Row.Holds ⟨0,2,2,2,2,-3,0,0,-393213⟩ v := by
  unfold Profile.balanced d₀ at h
  simp only [Row.Holds,Row.dot]
  omega
theorem cubic_row (h : v.cubic) : Row.Holds ⟨0,4,2,1,3,-3,0,1,-393213⟩ v := by
  unfold Profile.cubic d₀ at h
  simp only [Row.Holds,Row.dot]
  omega
theorem second_row (h : v.second) : Row.Holds ⟨0,4,5,3,4,-5,0,0,-1048568⟩ v := by
  unfold Profile.second d₀ at h
  simp only [Row.Holds,Row.dot]
  omega
theorem thirdBound_row (h : v.thirdBound) : Row.Holds ⟨0,2,3,2,2,-3,0,0,-655355⟩ v := by
  unfold Profile.thirdBound d₀ at h
  simp only [Row.Holds,Row.dot]
  omega
end Round
end Adjust
end Deck
end Pressure
end Quartz71
end
end

/- QuartzRoundFast -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable {P Q : Panel} {A D : I → Frame} {q : I → ℕ} {E S h u μ ν : ℕ} {d : Plan}
open Congruence Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {z : K} {s n o : ℕ}
variable {m : Bool}
namespace Adjust
namespace Round
variable (p : Round)
theorem stairs (m z : ℕ) :
    ∑ i ∈ range z, (m-2*i) =
      min z ((m+1)/2) * (m+1) - min z ((m+1)/2)*min z ((m+1)/2) := by
  induction z with
  | zero => simp
  | succ z ih =>
    rw [sum_range_succ,ih]
    by_cases h : z < (m+1)/2
    · rw [min_eq_left h.le,min_eq_left h]
      have hx := Nat.mul_le_mul_left z (show z ≤ m+1 by omega)
      have ht : (z+1)*(m+1)+z*z+2*z = z*(m+1)+m+(z+1)*(z+1) := by ring
      omega
    · have hx : (m+1)/2 ≤ z := by omega
      rw [min_eq_right hx,min_eq_right (Nat.le_succ_of_le hx)]
      rw [Nat.sub_eq_zero_of_le (by omega : m ≤ 2*z),add_zero]
def row (w m l : ℕ) :=
  let v := m + min l w - l + 1
  let k := min (min l w + 1) (v/2)
  k*v-k*k
def rows (w m : ℕ) : ℕ → ℕ
  | 0 => 0
  | l+1 => rows w m l + row w m l
theorem rows_sum (w m l : ℕ) :
    ∑ k ∈ range l, (∑ j ∈ range (min k w + 1), (m + min k w - k - 2*j)) =
      rows w m l := by
  induction l with
  | zero => simp [rows]
  | succ l ih =>
    rw [sum_range_succ,ih,stairs,rows,row]
theorem quick (B w m : ℕ) : area B w m = rows w m (B+1) := rows_sum w m (B+1)
end Round
end Adjust
end Deck
end Pressure
end Quartz71
end
end

/- QuartzRoundChecker -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable {P Q : Panel} {A D : I → Frame} {q : I → ℕ} {E S h u μ ν : ℕ} {d : Plan}
open Congruence Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {z : K} {s n o : ℕ}
variable {m : Bool}
namespace Adjust
namespace Round
variable (p : Round)
def due (t : Tag) := p.d.m+(p.d.bonus t+p.d.k*contact p.boost t)-p.d.k*t.main
def goodTest (t : Tag) : Bool :=
  let a := rows p.d.w (p.due t) (p.d.B+1)+rows p.d.w (backup p.d t) (p.d.B+1)
  let b := rows (p.d.w-1) (p.due t-t.main) (p.d.B-4+1) +
    rows (p.d.w-1) (backup p.d t-t.second) (p.d.B-4+1)
  let v := pulse p.d t
  let e := v*(p.s+p.d.B)+(v*(v-1)+v*p.d.w)*(v+3)
  let l := p.plus t*(p.s+p.d.w)
  let r := p.minus t*(p.s+p.d.w-2)
  decide (p.s*a+(e+l-r) ≤ p.bill.atTag t + (p.s-1)*b ∧
    a+b+v+p.plus t ≤ 10000000 ∧ r ≤ l)
theorem by_test {t : Tag} (h : p.goodTest t) : p.Good t := by
  rw [goodTest] at h
  simpa only [Good,allFee,shadow,main,need,gain,charge_eq,extra,mobileFee,
    pulse_eq,quick,due] using of_decide_eq_true h
def tests :=
  p.goodTest .n₀ && p.goodTest .n₁ && p.goodTest .n₂ && p.goodTest .n₃ &&
  p.goodTest .mobile && p.goodTest .once && p.goodTest .twice && p.goodTest .forced && p.goodTest .five
theorem by_tests (h : p.tests) : p.Checked := by
  simp only [tests,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩,i⟩,j⟩ := h
  exact ⟨p.by_test a,p.by_test b,p.by_test c,p.by_test d,p.by_test e,p.by_test f,
    p.by_test g,p.by_test i,p.by_test j⟩
end Round
end Adjust
end Deck
end Pressure
end Quartz71
end
end

/- QuartzRoundSet1 -/
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable {P Q : Panel} {A D : I → Frame} {q : I → ℕ} {E S h u μ ν : ℕ} {d : Plan}
open Congruence Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {z : K} {s n o : ℕ}
variable {m : Bool}
namespace Adjust
namespace Round
def r2 : Round := ⟨⟨84,20,58,0,24,15,6,24,18⟩,false,157,61,22,50,74417,1575,73640,1430,63660,24195,1077267,⟨474497,619577,1301108,1092367,904012,1325835⟩⟩
theorem sound2 : r2.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r2.by_tests (by decide +kernel)
def r3 : Round := ⟨⟨113,26,80,0,23,23,9,23,22⟩,false,124,75,21,85,46062,2727,170982,2535,153270,26343,1367712,⟨719961,929430,1691601,1700022,1368546,1901203⟩⟩
theorem sound3 : r3.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r3.by_tests (by decide +kernel)
def r4 : Round := ⟨⟨104,25,84,4,0,17,13,0,16⟩,false,113,14,63,18,81104,2405,139360,2225,123950,22565,154490,⟨597413,708789,797173,1214359,1240773,1196645⟩⟩
theorem sound4 : r4.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r4.by_tests (by decide +kernel)
end Round
end Adjust
end Deck
end Pressure
end Quartz71
end
end

/- QuartzRoundMiss1 -/
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable {P Q : Panel} {A D : I → Frame} {q : I → ℕ} {E S h u μ ν : ℕ} {d : Plan}
open Congruence Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {z : K} {s n o : ℕ}
variable {m : Bool}
namespace Adjust
namespace Round
theorem miss2 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨398628,0,-145080,-109865,-160883,223080,9014,-29400,29248739872⟩ v ∨
    Row.Holds ⟨61,0,0,15,3,-1,9,-9,-661012⟩ v ∨
    Row.Holds ⟨0,0,0,-102,0,0,-644,0,87288795⟩ v ∨
    Row.Holds ⟨-61,0,0,-15,-3,0,-9,9,69651048⟩ v := by
  have hh := r2.omitted v hc h sound2 rfl
  unfold Conflict at hh
  rw [show r2.margin = ⟨398628,0,-145080,-109865,-160883,223080,9014,-29400,29248739872⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r2.floorRow = ⟨61,0,0,15,3,-1,9,-9,-661012⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r2.lossRow = ⟨0,0,0,-102,0,0,-644,0,87288795⟩ by
        decide +kernel,
      show r2.ceilingRow = ⟨-61,0,0,-15,-3,0,-9,9,69651048⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
theorem miss3 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨608013,0,-209469,-164703,-227524,311805,8421,-37326,42810517784⟩ v ∨
    Row.Holds ⟨75,0,0,23,-1,-1,0,-14,-536661⟩ v ∨
    Row.Holds ⟨0,0,0,-172,0,0,-594,0,87145520⟩ v ∨
    Row.Holds ⟨-75,0,0,-23,1,0,0,14,65725638⟩ v := by
  have hh := r3.omitted v hc h sound3 rfl
  unfold Conflict at hh
  rw [show r3.margin = ⟨608013,0,-209469,-164703,-227524,311805,8421,-37326,42810517784⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r3.floorRow = ⟨75,0,0,23,-1,-1,0,-14,-536661⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r3.lossRow = ⟨0,0,0,-172,0,0,-594,0,87145520⟩ by
        decide +kernel,
      show r3.ceilingRow = ⟨-75,0,0,-23,1,0,0,14,65725638⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
theorem miss4 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨161420,0,-111376,-31705,-95111,158940,-56679,-26414,20470288713⟩ v ∨
    Row.Holds ⟨14,0,0,21,-5,-5,-21,0,-739203⟩ v ∨
    Row.Holds ⟨0,0,0,-38,0,0,-256,0,98620032⟩ v ∨
    Row.Holds ⟨-14,0,0,-21,5,4,21,0,67107819⟩ v := by
  have hh := r4.omitted v hc h sound4 rfl
  unfold Conflict at hh
  rw [show r4.margin = ⟨161420,0,-111376,-31705,-95111,158940,-56679,-26414,20470288713⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r4.floorRow = ⟨14,0,0,21,-5,-5,-21,0,-739203⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r4.lossRow = ⟨0,0,0,-38,0,0,-256,0,98620032⟩ by
        decide +kernel,
      show r4.ceilingRow = ⟨-14,0,0,-21,5,4,21,0,67107819⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
end Round
end Adjust
end Deck
end Pressure
end Quartz71
end
end

/- QuartzRoundSet2 -/
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable {P Q : Panel} {A D : I → Frame} {q : I → ℕ} {E S h u μ ν : ℕ} {d : Plan}
open Congruence Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {z : K} {s n o : ℕ}
variable {m : Bool}
namespace Adjust
namespace Round
def r5 : Round := ⟨⟨102,25,73,0,18,18,8,18,15⟩,false,114,76,52,41,81993,2353,133978,2175,118975,22467,1248564,⟨563464,730139,1261079,1265624,1072128,1382184⟩⟩
theorem sound5 : r5.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r5.by_tests (by decide +kernel)
def r6 : Round := ⟨⟨75,18,80,10,33,21,6,33,33⟩,false,206,65,55,114,44457,1273,53181,1143,45192,27923,1417740,⟨623986,609414,1376761,1309631,1158044,1242398⟩⟩
theorem sound6 : r6.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r6.by_tests (by decide +kernel)
def r7 : Round := ⟨⟨96,23,76,3,24,21,10,24,26⟩,false,136,45,69,25,67626,2052,109720,1886,96623,24462,704835,⟨597469,723739,1366073,1368308,1196365,1526557⟩⟩
theorem sound7 : r7.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r7.by_tests (by decide +kernel)
end Round
end Adjust
end Deck
end Pressure
end Quartz71
end
end

/- QuartzRoundMiss2 -/
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable {P Q : Panel} {A D : I → Frame} {q : I → ℕ} {E S h u μ ν : ℕ} {d : Plan}
open Congruence Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {z : K} {s n o : ℕ}
variable {m : Bool}
namespace Adjust
namespace Round
theorem miss5 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨458928,0,-166675,-131079,-183961,245775,4545,-31174,34028814879⟩ v ∨
    Row.Holds ⟨76,0,0,18,-3,-1,0,-10,-343336⟩ v ∨
    Row.Holds ⟨0,0,0,-84,0,0,-1166,0,182511966⟩ v ∨
    Row.Holds ⟨-76,0,0,-18,3,0,0,10,66974094⟩ v := by
  have hh := r5.omitted v hc h sound5 rfl
  unfold Conflict at hh
  rw [show r5.margin = ⟨458928,0,-166675,-131079,-183961,245775,4545,-31174,34028814879⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r5.floorRow = ⟨76,0,0,18,-3,-1,0,-10,-343336⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r5.lossRow = ⟨0,0,0,-84,0,0,-1166,0,182511966⟩ by
        decide +kernel,
      show r5.ceilingRow = ⟨-76,0,0,-18,3,0,0,10,66974094⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
theorem miss6 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨397255,0,14572,165396,123079,-44915,-11284,11972,-10259403761⟩ v ∨
    Row.Holds ⟨65,0,0,31,2,-11,2,-5,-801942⟩ v ∨
    Row.Holds ⟨0,0,0,-230,0,0,-2072,0,286290200⟩ v ∨
    Row.Holds ⟨-65,0,0,-31,-2,10,-2,5,70971617⟩ v := by
  have hh := r6.omitted v hc h sound6 rfl
  unfold Conflict at hh
  rw [show r6.margin = ⟨397255,0,14572,165396,123079,-44915,-11284,11972,-10259403761⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r6.floorRow = ⟨65,0,0,31,2,-11,2,-5,-801942⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r6.lossRow = ⟨0,0,0,-230,0,0,-2072,0,286290200⟩ by
        decide +kernel,
      show r6.ceilingRow = ⟨-65,0,0,-31,-2,10,-2,5,70971617⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
theorem miss7 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨395955,0,-126270,-57481,-109325,181224,2235,-23753,23980405707⟩ v ∨
    Row.Holds ⟨45,0,0,24,2,-4,0,-8,-595102⟩ v ∨
    Row.Holds ⟨0,0,0,-52,0,0,-1960,0,123075680⟩ v ∨
    Row.Holds ⟨-45,0,0,-24,-2,3,0,8,68012286⟩ v := by
  have hh := r7.omitted v hc h sound7 rfl
  unfold Conflict at hh
  rw [show r7.margin = ⟨395955,0,-126270,-57481,-109325,181224,2235,-23753,23980405707⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r7.floorRow = ⟨45,0,0,24,2,-4,0,-8,-595102⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r7.lossRow = ⟨0,0,0,-52,0,0,-1960,0,123075680⟩ by
        decide +kernel,
      show r7.ceilingRow = ⟨-45,0,0,-24,-2,3,0,8,68012286⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
end Round
end Adjust
end Deck
end Pressure
end Quartz71
end
end

/- QuartzRoundSet3 -/
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable {P Q : Panel} {A D : I → Frame} {q : I → ℕ} {E S h u μ ν : ℕ} {d : Plan}
open Congruence Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {z : K} {s n o : ℕ}
variable {m : Bool}
namespace Adjust
namespace Round
def r8 : Round := ⟨⟨90,21,65,1,26,18,8,26,6⟩,false,149,129,31,71,69716,1771,88550,1617,77231,24563,3010530,⟨527282,669095,1395847,1228896,1036247,1063235⟩⟩
theorem sound8 : r8.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r8.by_tests (by decide +kernel)
def r10 : Round := ⟨⟨82,20,69,4,25,21,5,25,14⟩,false,174,11,64,62,56217,1533,70133,1390,60480,26272,144284,⟨567974,666232,1336560,1345056,1039377,1122914⟩⟩
theorem sound10 : r10.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r10.by_tests (by decide +kernel)
def r11 : Round := ⟨⟨103,24,76,1,22,21,9,22,11⟩,false,116,35,36,25,82918,2300,131600,2124,116776,22540,458040,⟨575440,726840,1325660,1329314,1108213,1241592⟩⟩
theorem sound11 : r11.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r11.by_tests (by decide +kernel)
end Round
end Adjust
end Deck
end Pressure
end Quartz71
end
end

/- QuartzRoundMiss3 -/
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable {P Q : Panel} {A D : I → Frame} {q : I → ℕ} {E S h u μ ν : ℕ} {d : Plan}
open Congruence Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {z : K} {s n o : ℕ}
variable {m : Bool}
namespace Adjust
namespace Round
theorem miss8 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨158097,0,-141813,-93104,-153658,214753,4990,-28418,28051902766⟩ v ∨
    Row.Holds ⟨129,0,0,19,-13,-2,7,-9,-723426⟩ v ∨
    Row.Holds ⟨0,0,0,-144,0,0,-960,0,160621056⟩ v ∨
    Row.Holds ⟨-129,0,0,-19,13,1,-7,9,68927036⟩ v := by
  have hh := r8.omitted v hc h sound8 rfl
  unfold Conflict at hh
  rw [show r8.margin = ⟨158097,0,-141813,-93104,-153658,214753,4990,-28418,28051902766⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r8.floorRow = ⟨129,0,0,19,-13,-2,7,-9,-723426⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r8.lossRow = ⟨0,0,0,-144,0,0,-960,0,160621056⟩ by
        decide +kernel,
      show r8.ceilingRow = ⟨-129,0,0,-19,13,1,-7,9,68927036⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
theorem miss10 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨144708,0,-98258,-22024,-66850,135382,8496,-9585,17433551470⟩ v ∨
    Row.Holds ⟨11,0,0,25,-11,-5,0,-12,-534368⟩ v ∨
    Row.Holds ⟨0,0,0,-126,0,0,-1885,0,230200425⟩ v ∨
    Row.Holds ⟨-11,0,0,-25,11,4,0,12,69786546⟩ v := by
  have hh := r10.omitted v hc h sound10 rfl
  unfold Conflict at hh
  rw [show r10.margin = ⟨144708,0,-98258,-22024,-66850,135382,8496,-9585,17433551470⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r10.floorRow = ⟨11,0,0,25,-11,-5,0,-12,-534368⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r10.lossRow = ⟨0,0,0,-126,0,0,-1885,0,230200425⟩ by
        decide +kernel,
      show r10.ceilingRow = ⟨-11,0,0,-25,11,4,0,12,69786546⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
theorem miss11 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨330860,0,-151400,-106594,-160218,221720,3654,-26839,30380433280⟩ v ∨
    Row.Holds ⟨35,0,0,22,-11,-2,0,-11,-462979⟩ v ∨
    Row.Holds ⟨0,0,0,-52,0,0,-962,0,79765192⟩ v ∨
    Row.Holds ⟨-35,0,0,-22,11,1,0,11,66962666⟩ v := by
  have hh := r11.omitted v hc h sound11 rfl
  unfold Conflict at hh
  rw [show r11.margin = ⟨330860,0,-151400,-106594,-160218,221720,3654,-26839,30380433280⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r11.floorRow = ⟨35,0,0,22,-11,-2,0,-11,-462979⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r11.lossRow = ⟨0,0,0,-52,0,0,-962,0,79765192⟩ by
        decide +kernel,
      show r11.ceilingRow = ⟨-35,0,0,-22,11,1,0,11,66962666⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
end Round
end Adjust
end Deck
end Pressure
end Quartz71
end
end

/- QuartzRoundSet4 -/
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable {P Q : Panel} {A D : I → Frame} {q : I → ℕ} {E S h u μ ν : ℕ} {d : Plan}
open Congruence Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {z : K} {s n o : ℕ}
variable {m : Bool}
namespace Adjust
namespace Round
def r14 : Round := ⟨⟨102,24,94,8,28,19,9,28,28⟩,false,116,36,63,57,84164,2275,129025,2100,114400,22400,474120,⟨628120,680940,1265191,1222207,1186110,1241243⟩⟩
theorem sound14 : r14.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r14.by_tests (by decide +kernel)
def r16 : Round := ⟨⟨84,21,60,0,16,16,15,16,14⟩,false,195,35,84,194,18975,1639,77000,1491,66710,30351,681996,⟨629171,824723,1451850,1466188,1495207,1621840⟩⟩
theorem sound16 : r16.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r16.by_tests (by decide +kernel)
def r17 : Round := ⟨⟨75,18,49,0,26,18,7,26,18⟩,false,190,64,53,143,62700,1273,53181,1143,45192,25843,1283140,⟨415228,546205,1296168,1104722,850623,1250243⟩⟩
theorem sound17 : r17.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r17.by_tests (by decide +kernel)
end Round
end Adjust
end Deck
end Pressure
end Quartz71
end
end

/- QuartzRoundMiss4 -/
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable {P Q : Panel} {A D : I → Frame} {q : I → ℕ} {E S h u μ ν : ℕ} {d : Plan}
open Congruence Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {z : K} {s n o : ℕ}
variable {m : Bool}
namespace Adjust
namespace Round
theorem miss14 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨332280,0,-52820,63533,3364,62300,-20584,-8703,6337642020⟩ v ∨
    Row.Holds ⟨36,0,0,27,1,-9,1,-2,-791634⟩ v ∨
    Row.Holds ⟨0,0,0,-116,0,0,-2048,0,312409344⟩ v ∨
    Row.Holds ⟨-36,0,0,-27,-1,8,-1,2,67422392⟩ v := by
  have hh := r14.omitted v hc h sound14 rfl
  unfold Conflict at hh
  rw [show r14.margin = ⟨332280,0,-52820,63533,3364,62300,-20584,-8703,6337642020⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r14.floorRow = ⟨36,0,0,27,1,-9,1,-2,-791634⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r14.lossRow = ⟨0,0,0,-116,0,0,-2048,0,312409344⟩ by
        decide +kernel,
      show r14.ceilingRow = ⟨-36,0,0,-27,-1,8,-1,2,67422392⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
theorem miss16 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨380289,0,-195552,-155849,-216354,289254,14338,-59370,39823946404⟩ v ∨
    Row.Holds ⟨35,0,0,16,-2,-1,0,-1,-306812⟩ v ∨
    Row.Holds ⟨0,0,0,-390,0,0,-1700,0,314477475⟩ v ∨
    Row.Holds ⟨-35,0,0,-16,2,0,0,1,69296848⟩ v := by
  have hh := r16.omitted v hc h sound16 rfl
  unfold Conflict at hh
  rw [show r16.margin = ⟨380289,0,-195552,-155849,-216354,289254,14338,-59370,39823946404⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r16.floorRow = ⟨35,0,0,16,-2,-1,0,-1,-306812⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r16.lossRow = ⟨0,0,0,-390,0,0,-1700,0,314477475⟩ by
        decide +kernel,
      show r16.ceilingRow = ⟨-35,0,0,-16,2,0,0,1,69296848⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
theorem miss17 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨370812,0,-130977,-93343,-145521,216027,15298,-30174,25385079886⟩ v ∨
    Row.Holds ⟨64,0,0,18,0,-1,8,-11,-1090881⟩ v ∨
    Row.Holds ⟨0,0,0,-288,0,0,-1620,0,487539648⟩ v ∨
    Row.Holds ⟨-64,0,0,-18,0,0,-8,11,71260556⟩ v := by
  have hh := r17.omitted v hc h sound17 rfl
  unfold Conflict at hh
  rw [show r17.margin = ⟨370812,0,-130977,-93343,-145521,216027,15298,-30174,25385079886⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r17.floorRow = ⟨64,0,0,18,0,-1,8,-11,-1090881⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r17.lossRow = ⟨0,0,0,-288,0,0,-1620,0,487539648⟩ by
        decide +kernel,
      show r17.ceilingRow = ⟨-64,0,0,-18,0,0,-8,11,71260556⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
end Round
end Adjust
end Deck
end Pressure
end Quartz71
end
end

/- QuartzRoundSet6 -/
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable {P Q : Panel} {A D : I → Frame} {q : I → ℕ} {E S h u μ ν : ℕ} {d : Plan}
open Congruence Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {z : K} {s n o : ℕ}
variable {m : Bool}
namespace Adjust
namespace Round
def r21 : Round := ⟨⟨103,25,71,0,18,21,6,18,16⟩,false,136,45,37,27,46077,2379,136656,2200,121450,26544,753885,⟨633591,825966,1440658,1529214,1169144,1611253⟩⟩
theorem sound21 : r21.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r21.by_tests (by decide +kernel)
def r22 : Round := ⟨⟨118,28,107,9,29,25,8,29,13⟩,false,124,102,28,52,27797,3045,199955,2842,180264,28014,2182944,⟨886856,965372,1713522,1829348,1613864,1273186⟩⟩
theorem sound22 : r22.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r22.by_tests (by decide +kernel)
def r23 : Round := ⟨⟨105,25,71,0,26,21,10,26,15⟩,false,143,87,23,99,32053,2431,142090,2250,126475,28133,1857204,⟨663908,866258,1736084,1605596,1340973,1665361⟩⟩
theorem sound23 : r23.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r23.by_tests (by decide +kernel)
end Round
end Adjust
end Deck
end Pressure
end Quartz71
end
end

/- QuartzRoundMiss6 -/
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable {P Q : Panel} {A D : I → Frame} {q : I → ℕ} {E S h u μ ν : ℕ} {d : Plan}
open Congruence Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {z : K} {s n o : ℕ}
variable {m : Bool}
namespace Adjust
namespace Round
theorem miss21 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨440595,0,-192375,-145824,-214759,297000,8924,-38090,38940244778⟩ v ∨
    Row.Holds ⟨45,0,0,21,-5,-1,-3,-15,-830916⟩ v ∨
    Row.Holds ⟨0,0,0,-56,0,0,-836,0,49023800⟩ v ∨
    Row.Holds ⟨-45,0,0,-21,5,0,3,15,67330603⟩ v := by
  have hh := r21.omitted v hc h sound21 rfl
  unfold Conflict at hh
  rw [show r21.margin = ⟨440595,0,-192375,-145824,-214759,297000,8924,-38090,38940244778⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r21.floorRow = ⟨45,0,0,21,-5,-1,-3,-15,-830916⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r21.lossRow = ⟨0,0,0,-56,0,0,-836,0,49023800⟩ by
        decide +kernel,
      show r21.ceilingRow = ⟨-45,0,0,-21,5,0,3,15,67330603⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
theorem miss22 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨674484,0,-78516,88500,-32132,97440,-24244,-8628,9804486028⟩ v ∨
    Row.Holds ⟨102,0,0,34,-21,-10,-5,-8,-1092174⟩ v ∨
    Row.Holds ⟨0,0,0,-106,0,0,-957,0,42720915⟩ v ∨
    Row.Holds ⟨-102,0,0,-34,21,9,5,8,65625796⟩ v := by
  have hh := r22.omitted v hc h sound22 rfl
  unfold Conflict at hh
  rw [show r22.margin = ⟨674484,0,-78516,88500,-32132,97440,-24244,-8628,9804486028⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r22.floorRow = ⟨102,0,0,34,-21,-10,-5,-8,-1092174⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r22.lossRow = ⟨0,0,0,-106,0,0,-957,0,42720915⟩ by
        decide +kernel,
      show r22.ceilingRow = ⟨-102,0,0,-34,21,9,5,8,65625796⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
theorem miss23 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨590367,0,-202350,-148545,-228563,319500,10177,-44840,40591140332⟩ v ∨
    Row.Holds ⟨87,0,0,21,-6,-1,5,-11,-1094967⟩ v ∨
    Row.Holds ⟨0,0,0,-200,0,0,-720,0,76922400⟩ v ∨
    Row.Holds ⟨-87,0,0,-21,6,0,-5,11,67332512⟩ v := by
  have hh := r23.omitted v hc h sound23 rfl
  unfold Conflict at hh
  rw [show r23.margin = ⟨590367,0,-202350,-148545,-228563,319500,10177,-44840,40591140332⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r23.floorRow = ⟨87,0,0,21,-6,-1,5,-11,-1094967⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r23.lossRow = ⟨0,0,0,-200,0,0,-720,0,76922400⟩ by
        decide +kernel,
      show r23.ceilingRow = ⟨-87,0,0,-21,6,0,-5,11,67332512⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
end Round
end Adjust
end Deck
end Pressure
end Quartz71
end
end

/- QuartzRound37 -/
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable {P Q : Panel} {A D : I → Frame} {q : I → ℕ} {E S h u μ ν : ℕ} {d : Plan}
open Congruence Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {z : K} {s n o : ℕ}
variable {m : Bool}
namespace Adjust
namespace Round
def r37 : Round := ⟨⟨128,30,95,1,14,17,12,14,43⟩,false,116,48,60,200,17746,3534,251441,3315,228440,28719,813396,⟨925226,1169138,1754806,1864103,1792919,2830743⟩⟩
theorem sound37 : r37.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r37.by_tests (by decide +kernel)
end Round
end Adjust
end Deck
end Pressure
end Quartz71
end
end

/- QuartzRoundMiss11 -/
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable {P Q : Panel} {A D : I → Frame} {q : I → ℕ} {E S h u μ ν : ℕ} {d : Plan}
open Congruence Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {z : K} {s n o : ℕ}
variable {m : Bool}
namespace Adjust
namespace Round
theorem miss37 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨565116,0,-243912,-178023,-248665,352506,-5579,-43692,49354121764⟩ v ∨
    Row.Holds ⟨48,0,0,18,25,-2,-4,-4,-353052⟩ v ∨
    Row.Holds ⟨0,0,0,-402,0,0,-1098,0,217559184⟩ v ∨
    Row.Holds ⟨-48,0,0,-18,-25,1,4,4,63575964⟩ v := by
  have hh := r37.omitted v hc h sound37 rfl
  unfold Conflict at hh
  rw [show r37.margin = ⟨565116,0,-243912,-178023,-248665,352506,-5579,-43692,49354121764⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r37.floorRow = ⟨48,0,0,18,25,-2,-4,-4,-353052⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r37.lossRow = ⟨0,0,0,-402,0,0,-1098,0,217559184⟩ by
        decide +kernel,
      show r37.ceilingRow = ⟨-48,0,0,-18,-25,1,4,4,63575964⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
end Round
end Adjust
end Deck
end Pressure
end Quartz71
end
end
