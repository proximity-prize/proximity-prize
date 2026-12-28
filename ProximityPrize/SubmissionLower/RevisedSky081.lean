import ProximityPrize.SubmissionLower.RevisedSky077

set_option linter.all false
set_option Elab.async false

section UnitRevisedSky081
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzRoundBundle -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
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
end Quartz72
end
end

/- QuartzRoundYield -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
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
end Quartz72
end
end

/- QuartzRoundStack -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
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
end Quartz72
end
end

/- QuartzRoundUse -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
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
end Quartz72
end
end

/- QuartzRoundRow -/
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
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
end Quartz72
end
end

/- QuartzRoundLine -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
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
end Quartz72
end
end

/- QuartzRoundConflict -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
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
end Quartz72
end
end

/- QuartzRoundBase -/
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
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
  h0 : Row.Holds ⟨1,-1,0,0,0,0,0,0,1008⟩ v
  h1 : Row.Holds ⟨-1,1,0,0,0,0,0,0,-5473⟩ v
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
  h12 : Row.Holds ⟨0,0,-1476,-1452,-1428,2052,0,0,302946048⟩ v
  h13 : Row.Holds ⟨0,0,0,-1,0,0,0,0,5400⟩ v
  h14 : Row.Holds ⟨0,0,0,0,0,-1,0,0,31000⟩ v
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
end Quartz72
end
end

/- QuartzRoundFast -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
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
end Quartz72
end
end

/- QuartzRoundChecker -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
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
end Quartz72
end
end
end UnitRevisedSky081

section UnitRevisedQuartzPlans0
set_option autoImplicit false
set_option maxHeartbeats 68000000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72.Pressure.Deck.Adjust.Round
private theorem confirm {p : Round}
    (safe : p.Safe := by simp only [Safe,gain,charge_eq]; decide +kernel)
    (eq : p.Match := by unfold Match; decide +kernel)
    (ht : p.tests := by decide +kernel) : p.Sound :=
  ⟨safe,eq,p.by_tests ht⟩

private theorem deriveRows {p : Round} {v : Profile} {a b c d : Row}
    (h : p.Conflict v)
    (ha : p.margin = a := by simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel)
    (hb : p.floorRow = b := by simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel)
    (hc : p.lossRow = c := by decide +kernel)
    (hd : p.ceilingRow = d := by simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel) :
    a.Holds v ∨ b.Holds v ∨ c.Holds v ∨ d.Holds v := by
  unfold Conflict at h
  rw [ha,hb,hc,hd] at h
  exact h

def r0 : Round := ⟨⟨125,30,90,0,19,20,9,19,39⟩,false,165,18,59,59,20270,3441,239630,3225,217370,38865,358065,⟨1208930,1570550,2586641,2637314,2274442,3769544⟩⟩
theorem sound0 : r0.Sound := confirm (p := r0)
theorem miss0 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨341505,0,-361620,-289464,-393795,528900,11808,-64643,74165046880⟩ v ∨
    Row.Holds ⟨18,0,0,20,19,-1,-1,-11,-336337⟩ v ∨
    Row.Holds ⟨0,0,0,-120,0,0,-1380,0,72964800⟩ v ∨
    Row.Holds ⟨-18,0,0,-20,-19,0,1,11,63952462⟩ v :=
  deriveRows (r0.omitted v hc h sound0 rfl)
def r3 : Round := ⟨⟨106,25,73,0,24,21,10,24,24⟩,false,173,29,15,28,74468,2457,144846,2275,129025,33761,559130,⟨830498,1084198,2068114,1986138,1667900,2368982⟩⟩
theorem sound3 : r3.Sound := confirm (p := r3)
theorem miss3 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨419939,0,-253700,-192959,-281561,391300,19307,-53133,51287572250⟩ v ∨
    Row.Holds ⟨29,0,0,21,3,-1,3,-11,-875446⟩ v ∨
    Row.Holds ⟨0,0,0,-58,0,0,-448,0,34552224⟩ v ∨
    Row.Holds ⟨-29,0,0,-21,-3,0,-3,11,66981920⟩ v :=
  deriveRows (r3.omitted v hc h sound3 rfl)
def r6 : Round := ⟨⟨126,30,89,0,28,21,13,28,26⟩,false,161,75,15,28,26192,3472,243536,3255,221030,38192,1955550,⟨1160225,1508225,2834210,2582071,2348077,3157975⟩⟩
theorem sound6 : r6.Sound := confirm (p := r6)
theorem miss6 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨908850,0,-348000,-271814,-384944,520800,15205,-71542,71159116688⟩ v ∨
    Row.Holds ⟨75,0,0,21,5,-1,7,-8,-643534⟩ v ∨
    Row.Holds ⟨0,0,0,-58,0,0,-512,0,12152160⟩ v ∨
    Row.Holds ⟨-75,0,0,-21,-5,0,-7,8,64128588⟩ v :=
  deriveRows (r6.omitted v hc h sound6 rfl)
def r9 : Round := ⟨⟨126,30,88,0,23,20,14,23,23⟩,false,157,75,73,45,33850,3472,243536,3255,221030,37324,1908870,⟨1112667,1447287,2548113,2451366,2299646,2935764⟩⟩
theorem sound9 : r9.Sound := confirm (p := r9)
theorem miss9 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨890430,0,-334620,-257599,-372426,507780,15225,-72224,68110262752⟩ v ∨
    Row.Holds ⟨75,0,0,20,3,-1,3,-6,-823388⟩ v ∨
    Row.Holds ⟨0,0,0,-92,0,0,-1998,0,115218592⟩ v ∨
    Row.Holds ⟨-75,0,0,-20,-3,0,-3,6,64308442⟩ v :=
  deriveRows (r9.omitted v hc h sound9 rfl)
def r12 : Round := ⟨⟨102,24,94,8,26,18,10,26,26⟩,false,214,36,159,189,25175,2275,129025,2100,114400,39550,863964,⟨1113514,1221998,2156682,2152758,2175160,2165274⟩⟩
theorem sound12 : r12.Sound := confirm (p := r12)
theorem miss12 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨559836,0,-108484,97540,-12516,130900,-3924,-22402,14184417334⟩ v ∨
    Row.Holds ⟨36,0,0,26,0,-9,0,0,-808226⟩ v ∨
    Row.Holds ⟨0,0,0,-380,0,0,-4800,0,765259200⟩ v ∨
    Row.Holds ⟨-36,0,0,-26,0,8,0,0,67438984⟩ v :=
  deriveRows (r12.omitted v hc h sound12 rfl)
def r15 : Round := ⟨⟨104,26,71,0,25,23,8,25,15⟩,false,151,17,26,26,106555,2484,144495,2301,128700,29934,268881,⟨710592,930942,1831517,1786368,1382262,1794172⟩⟩
theorem sound15 : r15.Sound := confirm (p := r15)
theorem miss15 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨239997,0,-220350,-166944,-247276,345150,14719,-44904,44197208273⟩ v ∨
    Row.Holds ⟨17,0,0,23,-8,-1,2,-15,-970260⟩ v ∨
    Row.Holds ⟨0,0,0,-54,0,0,-783,0,77677137⟩ v ∨
    Row.Holds ⟨-17,0,0,-23,8,0,-2,15,67338876⟩ v :=
  deriveRows (r15.omitted v hc h sound15 rfl)
def r18 : Round := ⟨⟨102,24,94,8,26,18,10,26,26⟩,false,206,36,31,37,37501,2275,129025,2100,114400,38150,832140,⟨1073890,1177830,2080034,2074950,2096360,2086274⟩⟩
theorem sound18 : r18.Sound := confirm (p := r18)
theorem miss18 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨541260,0,-103940,94780,-11324,125300,-5084,-21410,13791256590⟩ v ∨
    Row.Holds ⟨36,0,0,26,0,-9,0,0,-800946⟩ v ∨
    Row.Holds ⟨0,0,0,-76,0,0,-960,0,45598784⟩ v ∨
    Row.Holds ⟨-36,0,0,-26,0,8,0,0,67431704⟩ v :=
  deriveRows (r18.omitted v hc h sound18 rfl)
def r21 : Round := ⟨⟨125,30,90,0,19,20,9,19,39⟩,false,159,18,11,11,31703,3441,239630,3225,217370,37569,345159,⟨1168160,1516550,2498111,2546480,2195536,3639170⟩⟩
theorem sound21 : r21.Sound := confirm (p := r21)
theorem miss21 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨331083,0,-348390,-278550,-378879,509550,10800,-62315,71520587968⟩ v ∨
    Row.Holds ⟨18,0,0,20,19,-1,-1,-11,-333553⟩ v ∨
    Row.Holds ⟨0,0,0,-24,0,0,-276,0,4564944⟩ v ∨
    Row.Holds ⟨-18,0,0,-20,-19,0,1,11,63949678⟩ v :=
  deriveRows (r21.omitted v hc h sound21 rfl)
def r24 : Round := ⟨⟨118,29,107,9,28,25,7,28,19⟩,false,179,94,11,7,14009,3135,206570,2929,186441,39803,2838660,⟨1262298,1391003,2410237,2633448,2291001,2073314⟩⟩
theorem sound24 : r24.Sound := confirm (p := r24)
theorem miss24 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨902822,0,-128705,110857,-36911,163135,-15607,-15780,17456793770⟩ v ∨
    Row.Holds ⟨94,0,0,34,-15,-10,-6,-9,-1102696⟩ v ∨
    Row.Holds ⟨0,0,0,-16,0,0,-384,0,1344672⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,15,9,6,9,65636318⟩ v :=
  deriveRows (r24.omitted v hc h sound24 rfl)
def r27 : Round := ⟨⟨118,29,80,0,27,26,11,27,24⟩,false,177,75,9,4,17642,3135,206570,2929,186441,39391,2087676,⟨1049515,1376171,2659964,2646229,2124979,2932247⟩⟩
theorem sound27 : r27.Sound := confirm (p := r27)
theorem miss27 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨866649,0,-326656,-245892,-364800,515504,25656,-69615,65722400601⟩ v ∨
    Row.Holds ⟨75,0,0,26,-2,-1,1,-15,-1199209⟩ v ∨
    Row.Holds ⟨0,0,0,-10,0,0,-310,0,882000⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,2,0,-1,15,65732831⟩ v :=
  deriveRows (r27.omitted v hc h sound27 rfl)
def r30 : Round := ⟨⟨118,29,80,0,26,26,10,26,24⟩,false,179,75,14,14,14009,3135,206570,2929,186441,39803,2110428,⟨1060635,1391003,2648361,2674659,2106924,2964127⟩⟩
theorem sound30 : r30.Sound := confirm (p := r30)
theorem miss30 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨874797,0,-330368,-248778,-369074,521362,26298,-69113,66465026572⟩ v ∨
    Row.Holds ⟨75,0,0,26,-2,-1,0,-16,-1199586⟩ v ∨
    Row.Holds ⟨0,0,0,-30,0,0,-450,0,3151575⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,2,0,0,16,65733208⟩ v :=
  deriveRows (r30.omitted v hc h sound30 rfl)
def r33 : Round := ⟨⟨118,29,80,0,27,25,14,27,22⟩,false,180,83,25,17,12192,3135,206570,2929,186441,40009,2420840,⟨1066195,1398419,2702192,2647452,2285611,2901084⟩⟩
theorem sound33 : r33.Sound := confirm (p := r33)
theorem miss33 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨899907,0,-332224,-248808,-373659,524291,25278,-78258,66827521107⟩ v ∨
    Row.Holds ⟨83,0,0,25,-3,-1,2,-11,-1199992⟩ v ∨
    Row.Holds ⟨0,0,0,-36,0,0,-806,0,5704920⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,3,0,-2,11,65733614⟩ v :=
  deriveRows (r33.omitted v hc h sound33 rfl)
def r36 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,182,94,13,7,8559,3135,206570,2929,186441,40421,2884245,⟨1282056,1413251,2448064,2675460,2411961,2693293⟩⟩
theorem sound36 : r36.Sound := confirm (p := r36)
theorem miss36 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨915329,0,-131195,112105,-17833,166360,-15130,-19448,17843258497⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1102764⟩ v ∨
    Row.Holds ⟨0,0,0,-16,0,0,-448,0,958384⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65636386⟩ v :=
  deriveRows (r36.omitted v hc h sound36 rfl)
def r39 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,176,94,7,6,19459,3135,206570,2929,186441,39185,2793075,⟨1242540,1368755,2372410,2591436,2335725,2607541⟩⟩
theorem sound39 : r39.Sound := confirm (p := r39)
theorem miss39 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨890315,0,-126215,109609,-16105,159910,-16084,-18584,17074006755⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1102532⟩ v ∨
    Row.Holds ⟨0,0,0,-14,0,0,-256,0,1089592⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65636154⟩ v :=
  deriveRows (r39.omitted v hc h sound39 rfl)
def r42 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,176,94,8,7,19459,3135,206570,2929,186441,39185,2793075,⟨1242540,1368755,2372410,2591436,2335725,2607541⟩⟩
theorem sound42 : r42.Sound := confirm (p := r42)
theorem miss42 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨890315,0,-126215,109609,-16105,159910,-16084,-18584,17071577285⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1102594⟩ v ∨
    Row.Holds ⟨0,0,0,-16,0,0,-288,0,1400904⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65636216⟩ v :=
  deriveRows (r42.omitted v hc h sound42 rfl)
def r45 : Round := ⟨⟨118,29,80,0,25,26,8,25,20⟩,false,182,83,17,7,8559,3135,206570,2929,186441,40421,2446720,⟨1077315,1413251,2649957,2717304,2058208,2852426⟩⟩
theorem sound45 : r45.Sound := confirm (p := r45)
theorem miss45 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨908223,0,-335936,-253107,-377648,530149,26926,-68482,67605727870⟩ v ∨
    Row.Holds ⟨83,0,0,26,-6,-1,-1,-18,-1199475⟩ v ∨
    Row.Holds ⟨0,0,0,-16,0,0,-522,0,1232208⟩ v ∨
    Row.Holds ⟨-83,0,0,-26,6,0,1,18,65733097⟩ v :=
  deriveRows (r45.omitted v hc h sound45 rfl)
def r48 : Round := ⟨⟨118,29,80,0,24,26,11,24,20⟩,false,178,83,14,4,15825,3135,206570,2929,186441,39597,2394960,⟨1055075,1383587,2556222,2660444,2136509,2791962⟩⟩
theorem sound48 : r48.Sound := confirm (p := r48)
theorem miss48 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨891591,0,-328512,-247335,-369100,518433,25028,-70020,66096900379⟩ v ∨
    Row.Holds ⟨83,0,0,26,-6,-1,-2,-15,-1199318⟩ v ∨
    Row.Holds ⟨0,0,0,-10,0,0,-420,0,1186725⟩ v ∨
    Row.Holds ⟨-83,0,0,-26,6,0,2,15,65732940⟩ v :=
  deriveRows (r48.omitted v hc h sound48 rfl)
def r51 : Round := ⟨⟨118,29,107,9,29,25,8,29,19⟩,false,180,94,11,9,12192,3135,206570,2929,186441,40009,2853855,⟨1268884,1398419,2462545,2647452,2344703,2084552⟩⟩
theorem sound51 : r51.Sound := confirm (p := r51)
theorem miss51 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨906991,0,-129535,111273,-37235,164210,-15138,-17323,17583930970⟩ v ∨
    Row.Holds ⟨94,0,0,34,-15,-10,-5,-8,-1102761⟩ v ∨
    Row.Holds ⟨0,0,0,-20,0,0,-396,0,1462800⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,15,9,5,8,65636383⟩ v :=
  deriveRows (r51.omitted v hc h sound51 rfl)
def r54 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,176,94,9,6,19459,3135,206570,2929,186441,39185,2793075,⟨1242540,1368755,2372410,2591436,2335725,2607541⟩⟩
theorem sound54 : r54.Sound := confirm (p := r54)
theorem miss54 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨890315,0,-126215,109609,-16105,159910,-16084,-18584,17071342175⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1102600⟩ v ∨
    Row.Holds ⟨0,0,0,-14,0,0,-320,0,1361990⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65636222⟩ v :=
  deriveRows (r54.omitted v hc h sound54 rfl)
def r57 : Round := ⟨⟨118,29,80,0,29,25,14,29,20⟩,false,180,83,14,19,12192,3135,206570,2929,186441,40009,2420840,⟨1066195,1398419,2783172,2647452,2285611,2822194⟩⟩
theorem sound57 : r57.Sound := confirm (p := r57)
theorem miss57 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨899907,0,-332224,-248808,-374787,524291,24316,-78258,66834602700⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,4,-11,-1199815⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-495,0,3657000⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-4,11,65733437⟩ v :=
  deriveRows (r57.omitted v hc h sound57 rfl)
def r60 : Round := ⟨⟨118,29,80,0,27,25,13,27,20⟩,false,180,83,24,14,12192,3135,206570,2929,186441,40009,2420840,⟨1066195,1398419,2702192,2647452,2243256,2822194⟩⟩
theorem sound60 : r60.Sound := confirm (p := r60)
theorem miss60 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨899907,0,-332224,-248808,-374787,524291,25278,-75912,66831842079⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-12,-1199884⟩ v ∨
    Row.Holds ⟨0,0,0,-30,0,0,-775,0,4571250⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,12,65733506⟩ v :=
  deriveRows (r60.omitted v hc h sound60 rfl)
def r63 : Round := ⟨⟨118,29,80,0,27,25,14,27,22⟩,false,180,83,21,21,12192,3135,206570,2929,186441,40009,2420840,⟨1066195,1398419,2702192,2647452,2285611,2901084⟩⟩
theorem sound63 : r63.Sound := confirm (p := r63)
theorem miss63 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨899907,0,-332224,-248808,-373659,524291,25278,-78258,66827521107⟩ v ∨
    Row.Holds ⟨83,0,0,25,-3,-1,2,-11,-1199992⟩ v ∨
    Row.Holds ⟨0,0,0,-44,0,0,-682,0,5899960⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,3,0,-2,11,65733614⟩ v :=
  deriveRows (r63.omitted v hc h sound63 rfl)
def r66 : Round := ⟨⟨118,28,80,0,28,25,12,28,20⟩,false,183,83,19,19,14193,3045,199955,2842,180264,39991,2396842,⟨1066554,1395246,2734745,2641070,2192918,2810527⟩⟩
theorem sound66 : r66.Sound := confirm (p := r66)
theorem miss66 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨922411,0,-328692,-246049,-369412,517244,26298,-71731,66185292509⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,3,-13,-1199922⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-640,0,5676400⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-3,13,65733544⟩ v :=
  deriveRows (r66.omitted v hc h sound66 rfl)
def r69 : Round := ⟨⟨118,29,80,0,27,25,10,27,20⟩,false,173,83,11,11,24908,3135,206570,2929,186441,38567,2330260,⟨1027275,1346507,2603660,2549424,2039046,2716382⟩⟩
theorem sound69 : r69.Sound := confirm (p := r69)
theorem miss69 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨870801,0,-319232,-238742,-359793,503788,22898,-68127,64197765416⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-15,-1199452⟩ v ∨
    Row.Holds ⟨0,0,0,-24,0,0,-372,0,3586464⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,15,65733074⟩ v :=
  deriveRows (r69.omitted v hc h sound69 rfl)
def r72 : Round := ⟨⟨118,29,80,0,27,25,11,27,20⟩,false,178,83,19,29,15825,3135,206570,2929,186441,39597,2394960,⟨1055075,1383587,2674040,2619444,2136509,2791962⟩⟩
theorem sound72 : r72.Sound := confirm (p := r72)
theorem miss72 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨891591,0,-328512,-245932,-370503,518433,24598,-71423,66063797287⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-14,-1200154⟩ v ∨
    Row.Holds ⟨0,0,0,-60,0,0,-620,0,9493800⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,14,65733776⟩ v :=
  deriveRows (r72.omitted v hc h sound72 rfl)
def r75 : Round := ⟨⟨118,29,80,0,27,25,10,27,20⟩,false,179,83,24,29,14009,3135,206570,2929,186441,39803,2407900,⟨1060635,1391003,2688116,2633448,2106924,2807078⟩⟩
theorem sound75 : r75.Sound := confirm (p := r75)
theorem miss75 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨895749,0,-330368,-247370,-372645,521362,24938,-70521,66437045063⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-15,-1200289⟩ v ∨
    Row.Holds ⟨0,0,0,-60,0,0,-775,0,10505250⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,15,65733911⟩ v :=
  deriveRows (r75.omitted v hc h sound75 rfl)
def r78 : Round := ⟨⟨118,29,80,0,27,25,9,27,20⟩,false,179,83,29,29,14009,3135,206570,2929,186441,39803,2407900,⟨1060635,1391003,2688116,2633448,2066046,2807078⟩⟩
theorem sound78 : r78.Sound := confirm (p := r78)
theorem miss78 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨895749,0,-330368,-247370,-372645,521362,24938,-69446,66431671658⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-16,-1200424⟩ v ∨
    Row.Holds ⟨0,0,0,-60,0,0,-930,0,12606300⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,16,65734046⟩ v :=
  deriveRows (r78.omitted v hc h sound78 rfl)
def r81 : Round := ⟨⟨118,28,80,0,25,25,8,25,20⟩,false,177,75,9,21,24932,3045,199955,2842,180264,38773,2033082,⟨1033674,1351530,2534144,2558522,1964432,2721613⟩⟩
theorem sound81 : r81.Sound := confirm (p := r81)
theorem miss81 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨874893,0,-317856,-237667,-356956,500192,24378,-65051,63985642141⟩ v ∨
    Row.Holds ⟨75,0,0,25,-5,-1,0,-17,-1199608⟩ v ∨
    Row.Holds ⟨0,0,0,-44,0,0,-290,0,5484600⟩ v ∨
    Row.Holds ⟨-75,0,0,-25,5,0,0,17,65733230⟩ v :=
  deriveRows (r81.omitted v hc h sound81 rfl)
def r84 : Round := ⟨⟨118,28,80,0,26,25,8,26,20⟩,false,180,75,24,34,19562,3045,199955,2842,180264,39382,2066328,⟨1050114,1373388,2613560,2599796,1996448,2766070⟩⟩
theorem sound84 : r84.Sound := confirm (p := r84)
theorem miss84 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨887322,0,-323274,-241858,-363184,508718,25618,-66146,65061894356⟩ v ∨
    Row.Holds ⟨75,0,0,25,-5,-1,1,-17,-1200366⟩ v ∨
    Row.Holds ⟨0,0,0,-70,0,0,-750,0,17115000⟩ v ∨
    Row.Holds ⟨-75,0,0,-25,5,0,-1,17,65733988⟩ v :=
  deriveRows (r84.omitted v hc h sound84 rfl)
def r87 : Round := ⟨⟨105,25,71,0,26,21,11,26,15⟩,false,204,87,6,42,26813,2431,142090,2250,126475,39174,2612262,⟨928099,1217374,2422761,2255124,1929462,2348622⟩⟩
theorem sound87 : r87.Sound := confirm (p := r87)
theorem miss87 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨795876,0,-289275,-215096,-328542,456750,28233,-66078,58060408983⟩ v ∨
    Row.Holds ⟨87,0,0,21,-6,-1,5,-10,-1101279⟩ v ∨
    Row.Holds ⟨0,0,0,-86,0,0,-210,0,8070111⟩ v ∨
    Row.Holds ⟨-87,0,0,-21,6,0,-5,10,67338824⟩ v :=
  deriveRows (r87.omitted v hc h sound87 rfl)
def r90 : Round := ⟨⟨118,29,80,0,26,25,14,26,20⟩,false,179,83,24,14,14009,3135,206570,2929,186441,39803,2407900,⟨1060635,1391003,2648361,2633448,2273420,2807078⟩⟩
theorem sound90 : r90.Sound := confirm (p := r90)
theorem miss90 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨895749,0,-330368,-247370,-372645,521362,24890,-77805,66454677792⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,1,-11,-1199846⟩ v ∨
    Row.Holds ⟨0,0,0,-30,0,0,-750,0,5252625⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-1,11,65733468⟩ v :=
  deriveRows (r90.omitted v hc h sound90 rfl)
def r93 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,176,94,8,5,19459,3135,206570,2929,186441,39185,2793075,⟨1242540,1368755,2372410,2591436,2335725,2607541⟩⟩
theorem sound93 : r93.Sound := confirm (p := r93)
theorem miss93 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨890315,0,-126215,109609,-16105,159910,-16084,-18584,17073771645⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1102538⟩ v ∨
    Row.Holds ⟨0,0,0,-12,0,0,-288,0,1050678⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65636160⟩ v :=
  deriveRows (r93.omitted v hc h sound93 rfl)
def r96 : Round := ⟨⟨118,29,80,0,30,25,14,30,20⟩,false,180,83,14,19,12192,3135,206570,2929,186441,40009,2420840,⟨1066195,1398419,2824222,2647452,2285611,2822194⟩⟩
theorem sound96 : r96.Sound := confirm (p := r96)
theorem miss96 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨899907,0,-332224,-248808,-374787,524291,23275,-78258,66833282403⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,5,-11,-1199848⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-510,0,3657000⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-5,11,65733470⟩ v :=
  deriveRows (r96.omitted v hc h sound96 rfl)
def r99 : Round := ⟨⟨118,29,80,0,26,25,14,26,20⟩,false,173,83,9,5,24908,3135,206570,2929,186441,38567,2330260,⟨1027275,1346507,2565021,2549424,2200274,2716382⟩⟩
theorem sound99 : r99.Sound := confirm (p := r99)
theorem miss99 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨870801,0,-319232,-238742,-359793,503788,22970,-75087,64206635826⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,1,-11,-1199222⟩ v ∨
    Row.Holds ⟨0,0,0,-12,0,0,-300,0,1494360⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-1,11,65732844⟩ v :=
  deriveRows (r99.omitted v hc h sound99 rfl)
def r102 : Round := ⟨⟨118,29,80,0,27,25,12,27,20⟩,false,174,83,11,11,23092,3135,206570,2929,186441,38773,2343200,⟨1032835,1353923,2617736,2563428,2130800,2731498⟩⟩
theorem sound102 : r102.Sound := confirm (p := r102)
theorem miss102 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨874959,0,-321088,-240180,-361935,506717,23238,-71421,64576531209⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-13,-1199452⟩ v ∨
    Row.Holds ⟨0,0,0,-24,0,0,-372,0,3324960⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,13,65733074⟩ v :=
  deriveRows (r102.omitted v hc h sound102 rfl)
def r105 : Round := ⟨⟨118,29,80,0,27,25,10,27,20⟩,false,173,83,15,11,24908,3135,206570,2929,186441,38567,2330260,⟨1027275,1346507,2603660,2549424,2039046,2716382⟩⟩
theorem sound105 : r105.Sound := confirm (p := r105)
theorem miss105 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨870801,0,-319232,-238742,-359793,503788,22898,-68127,64193600180⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-15,-1199560⟩ v ∨
    Row.Holds ⟨0,0,0,-24,0,0,-496,0,4781952⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,15,65733182⟩ v :=
  deriveRows (r105.omitted v hc h sound105 rfl)
def r108 : Round := ⟨⟨118,29,107,9,28,25,7,28,19⟩,false,173,94,11,7,24908,3135,206570,2929,186441,38567,2747490,⟨1222782,1346507,2334583,2549424,2217381,2005886⟩⟩
theorem sound108 : r108.Sound := confirm (p := r108)
theorem miss108 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨877808,0,-123725,108361,-34967,156685,-16561,-15060,16678367060⟩ v ∨
    Row.Holds ⟨94,0,0,34,-15,-10,-6,-9,-1102696⟩ v ∨
    Row.Holds ⟨0,0,0,-16,0,0,-384,0,2390976⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,15,9,6,9,65636318⟩ v :=
  deriveRows (r108.omitted v hc h sound108 rfl)
def r111 : Round := ⟨⟨118,29,107,9,29,25,7,29,31⟩,false,175,94,14,24,21275,3135,206570,2929,186441,38979,2777880,⟨1235954,1361339,2398585,2577432,2241921,2478499⟩⟩
theorem sound111 : r111.Sound := confirm (p := r111)
theorem miss111 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨886146,0,-125385,109193,-18004,158835,-16048,-15300,16914377272⟩ v ∨
    Row.Holds ⟨94,0,0,34,-3,-10,-5,-9,-1103298⟩ v ∨
    Row.Holds ⟨0,0,0,-50,0,0,-495,0,7977375⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,3,9,5,9,65636920⟩ v :=
  deriveRows (r111.omitted v hc h sound111 rfl)
def r114 : Round := ⟨⟨75,18,79,10,26,23,11,26,19⟩,false,306,75,12,104,22437,1273,53181,1143,45192,40923,2537460,⟨890019,871005,1673142,1979541,1895660,1239600⟩⟩
theorem sound114 : r114.Sound := confirm (p := r114)
theorem miss114 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨531765,0,19014,241923,167019,-60615,19938,2035,-14993110894⟩ v ∨
    Row.Holds ⟨75,0,0,33,-14,-11,-7,-2,-987089⟩ v ∨
    Row.Holds ⟨0,0,0,-210,0,0,-390,0,30623775⟩ v ∨
    Row.Holds ⟨-75,0,0,-33,14,10,7,2,71156764⟩ v :=
  deriveRows (r114.omitted v hc h sound114 rfl)
def r117 : Round := ⟨⟨105,25,71,0,25,21,7,25,15⟩,false,207,87,19,44,22030,2431,142090,2250,126475,39717,2649396,⟨941092,1234642,2416911,2287068,1792971,2382225⟩⟩
theorem sound117 : r117.Sound := confirm (p := r117)
theorem miss117 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨805983,0,-293550,-218369,-333459,463500,29025,-61941,58915299105⟩ v ∨
    Row.Holds ⟨87,0,0,21,-6,-1,4,-14,-1101606⟩ v ∨
    Row.Holds ⟨0,0,0,-90,0,0,-580,0,19825200⟩ v ∨
    Row.Holds ⟨-87,0,0,-21,6,0,-4,14,67339151⟩ v :=
  deriveRows (r117.omitted v hc h sound117 rfl)
def r120 : Round := ⟨⟨118,29,80,0,25,26,11,25,24⟩,false,179,75,14,14,14009,3135,206570,2929,186441,39803,2110428,⟨1060635,1391003,2608845,2674659,2148039,2964127⟩⟩
theorem sound120 : r120.Sound := confirm (p := r120)
theorem miss120 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨874797,0,-330368,-248778,-369074,521362,26011,-70425,66465583814⟩ v ∨
    Row.Holds ⟨75,0,0,26,-2,-1,-1,-15,-1199572⟩ v ∨
    Row.Holds ⟨0,0,0,-30,0,0,-435,0,3151575⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,2,0,1,15,65733194⟩ v :=
  deriveRows (r120.omitted v hc h sound120 rfl)
def r123 : Round := ⟨⟨117,28,80,0,25,25,11,25,23⟩,false,184,76,9,4,14290,3016,196533,2814,177072,39982,2147264,⟨1072034,1402532,2626797,2653300,2162456,2941913⟩⟩
theorem sound123 : r123.Sound := confirm (p := r123)
theorem miss123 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨891368,0,-330498,-251218,-368577,514962,26503,-68904,66837860186⟩ v ∨
    Row.Holds ⟨76,0,0,25,-2,-1,0,-14,-1068112⟩ v ∨
    Row.Holds ⟨0,0,0,-10,0,0,-290,0,714400⟩ v ∨
    Row.Holds ⟨-76,0,0,-25,2,0,0,14,65732805⟩ v :=
  deriveRows (r123.omitted v hc h sound123 rfl)
def r126 : Round := ⟨⟨126,30,87,0,21,26,10,21,25⟩,false,157,127,11,12,33850,3472,243536,3255,221030,37324,3869296,⟨1091996,1421936,2442483,2644466,2112286,2972559⟩⟩
theorem sound126 : r126.Sound := confirm (p := r126)
theorem miss126 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨870852,0,-329940,-252106,-365417,507780,15363,-65004,66953746944⟩ v ∨
    Row.Holds ⟨127,0,0,26,-1,-1,-5,-16,-999556⟩ v ∨
    Row.Holds ⟨0,0,0,-26,0,0,-300,0,5280288⟩ v ∨
    Row.Holds ⟨-127,0,0,-26,1,0,5,16,64484610⟩ v :=
  deriveRows (r126.omitted v hc h sound126 rfl)
def r129 : Round := ⟨⟨104,26,71,0,25,23,8,25,15⟩,false,206,17,26,26,17901,2484,144495,2301,128700,39999,365956,⟨952702,1253847,2453457,2403963,1865492,2423812⟩⟩
theorem sound129 : r129.Sound := confirm (p := r129)
theorem miss129 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨314027,0,-301145,-230139,-339841,471705,30504,-61514,60649844638⟩ v ∨
    Row.Holds ⟨17,0,0,23,-8,-1,2,-15,-970260⟩ v ∨
    Row.Holds ⟨0,0,0,-54,0,0,-783,0,13048371⟩ v ∨
    Row.Holds ⟨-17,0,0,-23,8,0,-2,15,67338876⟩ v :=
  deriveRows (r129.omitted v hc h sound129 rfl)
def r132 : Round := ⟨⟨117,28,80,0,25,25,11,25,23⟩,false,184,76,19,9,14290,3016,196533,2814,177072,39982,2147264,⟨1072034,1402532,2626797,2653300,2162456,2941913⟩⟩
theorem sound132 : r132.Sound := confirm (p := r132)
theorem miss132 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨891368,0,-330498,-251218,-368577,514962,26503,-68904,66822866936⟩ v ∨
    Row.Holds ⟨76,0,0,25,-2,-1,0,-14,-1068487⟩ v ∨
    Row.Holds ⟨0,0,0,-20,0,0,-580,0,2857600⟩ v ∨
    Row.Holds ⟨-76,0,0,-25,2,0,0,14,65733180⟩ v :=
  deriveRows (r132.omitted v hc h sound132 rfl)
def r135 : Round := ⟨⟨117,28,80,0,25,25,10,25,23⟩,false,178,76,7,5,24976,3016,196533,2814,177072,38770,2079644,⟨1039154,1358816,2546097,2570800,2054492,2849423⟩⟩
theorem sound135 : r135.Sound := confirm (p := r135)
theorem miss135 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨866876,0,-319662,-242734,-356163,498078,24703,-65242,64618909146⟩ v ∨
    Row.Holds ⟨76,0,0,25,-2,-1,0,-15,-1068087⟩ v ∨
    Row.Holds ⟨0,0,0,-12,0,0,-232,0,1198752⟩ v ∨
    Row.Holds ⟨-76,0,0,-25,2,0,0,15,65732780⟩ v :=
  deriveRows (r135.omitted v hc h sound135 rfl)
def r138 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,176,94,15,13,19459,3135,206570,2929,186441,39185,2793075,⟨1242540,1368755,2372410,2591436,2335725,2607541⟩⟩
theorem sound138 : r138.Sound := confirm (p := r138)
theorem miss138 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨890315,0,-126215,109609,-16105,159910,-16084,-18584,17055668175⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1103000⟩ v ∨
    Row.Holds ⟨0,0,0,-28,0,0,-512,0,4358368⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65636622⟩ v :=
  deriveRows (r138.omitted v hc h sound138 rfl)
def r141 : Round := ⟨⟨106,25,73,0,24,21,10,24,24⟩,false,208,29,15,28,18363,2457,144846,2275,129025,40131,670605,⟨988908,1294233,2462319,2370403,1993050,2831262⟩⟩
theorem sound141 : r141.Sound := confirm (p := r141)
theorem miss141 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨493194,0,-305325,-233419,-340466,470925,28477,-64088,61854024125⟩ v ∨
    Row.Holds ⟨29,0,0,21,3,-1,3,-11,-875446⟩ v ∨
    Row.Holds ⟨0,0,0,-58,0,0,-448,0,8519504⟩ v ∨
    Row.Holds ⟨-29,0,0,-21,-3,0,-3,11,66981920⟩ v :=
  deriveRows (r141.omitted v hc h sound141 rfl)
def r144 : Round := ⟨⟨118,29,80,0,25,27,10,25,25⟩,false,180,65,14,19,12192,3135,206570,2929,186441,40009,1766819,⟨1066195,1398419,2622549,2730542,2118237,3019592⟩⟩
theorem sound144 : r144.Sound := confirm (p := r144)
theorem miss144 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨833766,0,-332224,-251880,-369068,524291,27975,-67848,66838763636⟩ v ∨
    Row.Holds ⟨65,0,0,27,-2,-1,-2,-17,-1199711⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-435,0,3657000⟩ v ∨
    Row.Holds ⟨-65,0,0,-27,2,0,2,17,65733333⟩ v :=
  deriveRows (r144.omitted v hc h sound144 rfl)
def r147 : Round := ⟨⟨118,29,80,0,25,27,12,25,25⟩,false,174,65,14,19,23092,3135,206570,2929,186441,38773,1709753,⟨1032835,1353923,2540325,2643980,2130800,2922716⟩⟩
theorem sound147 : r147.Sound := confirm (p := r147)
theorem miss147 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨810492,0,-321088,-243186,-356282,506717,26109,-68415,64566489002⟩ v ∨
    Row.Holds ⟨65,0,0,27,-2,-1,-2,-15,-1199711⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-435,0,6927000⟩ v ∨
    Row.Holds ⟨-65,0,0,-27,2,0,2,15,65733333⟩ v :=
  deriveRows (r147.omitted v hc h sound147 rfl)
def r150 : Round := ⟨⟨118,29,80,0,25,27,12,25,25⟩,false,177,65,19,19,17642,3135,206570,2929,186441,39391,1738286,⟨1049515,1376171,2581437,2687261,2166047,2971154⟩⟩
theorem sound150 : r150.Sound := confirm (p := r150)
theorem miss150 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨822129,0,-326656,-247533,-362675,515504,27042,-69651,65697308534⟩ v ∨
    Row.Holds ⟨65,0,0,27,-2,-1,-2,-15,-1199846⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-580,0,7056000⟩ v ∨
    Row.Holds ⟨-65,0,0,-27,2,0,2,15,65733468⟩ v :=
  deriveRows (r150.omitted v hc h sound150 rfl)
def r153 : Round := ⟨⟨117,28,80,0,22,26,9,22,18⟩,false,163,75,5,7,51691,3016,196533,2814,177072,35740,1877934,⟨956954,1249526,2238592,2401796,1851374,2442145⟩⟩
theorem sound153 : r153.Sound := confirm (p := r153)
theorem miss153 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨802566,0,-292572,-223030,-326269,455868,20244,-57158,59069604511⟩ v ∨
    Row.Holds ⟨75,0,0,26,-8,-1,-4,-17,-1068071⟩ v ∨
    Row.Holds ⟨0,0,0,-16,0,0,-156,0,2481072⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,8,0,4,17,65732764⟩ v :=
  deriveRows (r153.omitted v hc h sound153 rfl)
def r156 : Round := ⟨⟨118,29,80,0,25,26,9,25,20⟩,false,174,83,9,9,23092,3135,206570,2929,186441,38773,2343200,⟨1032835,1353923,2540325,2603584,2010561,2731498⟩⟩
theorem sound156 : r156.Sound := confirm (p := r156)
theorem miss156 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨874959,0,-321088,-241563,-360552,506717,24486,-66118,64581765564⟩ v ∨
    Row.Holds ⟨83,0,0,26,-6,-1,-1,-17,-1199317⟩ v ∨
    Row.Holds ⟨0,0,0,-20,0,0,-290,0,2309000⟩ v ∨
    Row.Holds ⟨-83,0,0,-26,6,0,1,17,65732939⟩ v :=
  deriveRows (r156.omitted v hc h sound156 rfl)
def r159 : Round := ⟨⟨118,29,107,9,30,25,8,30,25⟩,false,172,94,9,8,26725,3135,206570,2929,186441,38361,2732295,⟨1216196,1339091,2398704,2535420,2244807,2212961⟩⟩
theorem sound159 : r159.Sound := confirm (p := r159)
theorem miss159 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨873639,0,-122895,107945,-22790,155610,-16728,-16275,16549549939⟩ v ∨
    Row.Holds ⟨94,0,0,34,-9,-10,-4,-8,-1102672⟩ v ∨
    Row.Holds ⟨0,0,0,-18,0,0,-340,0,2405070⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,9,9,4,8,65636294⟩ v :=
  deriveRows (r159.omitted v hc h sound159 rfl)
def r162 : Round := ⟨⟨118,29,80,0,25,27,10,25,25⟩,false,180,65,29,39,12192,3135,206570,2929,186441,40009,1766819,⟨1066195,1398419,2622549,2730542,2118237,3019592⟩⟩
theorem sound162 : r162.Sound := confirm (p := r162)
theorem miss162 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨833766,0,-332224,-251880,-369068,524291,27975,-67848,66802555491⟩ v ∨
    Row.Holds ⟨65,0,0,27,-2,-1,-2,-17,-1200616⟩ v ∨
    Row.Holds ⟨0,0,0,-80,0,0,-870,0,14628000⟩ v ∨
    Row.Holds ⟨-65,0,0,-27,2,0,2,17,65734238⟩ v :=
  deriveRows (r162.omitted v hc h sound162 rfl)
def r165 : Round := ⟨⟨118,28,80,0,27,25,12,27,20⟩,false,176,83,19,29,26722,3045,199955,2842,180264,38570,2308544,⟨1028194,1344244,2597718,2544764,2112257,2706794⟩⟩
theorem sound165 : r165.Sound := confirm (p := r165)
theorem miss165 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨892766,0,-316050,-236270,-354880,497350,24186,-68903,63595881664⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-13,-1200154⟩ v ∨
    Row.Holds ⟨0,0,0,-60,0,0,-620,0,16032000⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,13,65733776⟩ v :=
  deriveRows (r165.omitted v hc h sound165 rfl)
def r168 : Round := ⟨⟨118,29,80,0,27,26,11,27,24⟩,false,171,75,39,19,28542,3135,206570,2929,186441,38155,2019420,⟨1016155,1331675,2575508,2560939,2055799,2836607⟩⟩
theorem sound168 : r168.Sound := confirm (p := r168)
theorem miss168 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨842205,0,-315520,-237234,-351978,497930,23586,-67185,63403147170⟩ v ∨
    Row.Holds ⟨75,0,0,26,-2,-1,1,-15,-1200424⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-1240,0,22832000⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,2,0,-1,15,65734046⟩ v :=
  deriveRows (r168.omitted v hc h sound168 rfl)
def r171 : Round := ⟨⟨118,29,80,0,27,25,14,27,22⟩,false,172,83,12,8,26725,3135,206570,2929,186441,38361,2317320,⟨1021715,1339091,2589584,2535420,2188083,2776860⟩⟩
theorem sound171 : r171.Sound := confirm (p := r171)
theorem miss171 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨866643,0,-317376,-237304,-356523,500859,22558,-74634,63821071117⟩ v ∨
    Row.Holds ⟨83,0,0,25,-3,-1,2,-11,-1199398⟩ v ∨
    Row.Holds ⟨0,0,0,-18,0,0,-403,0,3126591⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,3,0,-2,11,65733020⟩ v :=
  deriveRows (r171.omitted v hc h sound171 rfl)
def r174 : Round := ⟨⟨118,29,80,0,27,25,7,27,20⟩,false,179,83,44,29,14009,3135,206570,2929,186441,39803,2407900,⟨1060635,1391003,2688116,2633448,1985488,2807078⟩⟩
theorem sound174 : r174.Sound := confirm (p := r174)
theorem miss174 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨895749,0,-330368,-247370,-372645,521362,24938,-68494,66415551443⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-18,-1200829⟩ v ∨
    Row.Holds ⟨0,0,0,-60,0,0,-1395,0,18909450⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,18,65734451⟩ v :=
  deriveRows (r174.omitted v hc h sound174 rfl)
def r177 : Round := ⟨⟨118,29,80,0,27,25,8,27,20⟩,false,179,83,44,29,14009,3135,206570,2929,186441,39803,2407900,⟨1060635,1391003,2688116,2633448,2025559,2807078⟩⟩
theorem sound177 : r177.Sound := confirm (p := r177)
theorem miss177 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨895749,0,-330368,-247370,-372645,521362,24938,-68762,66415551443⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-17,-1200829⟩ v ∨
    Row.Holds ⟨0,0,0,-60,0,0,-1395,0,18909450⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,17,65734451⟩ v :=
  deriveRows (r177.omitted v hc h sound177 rfl)
def r180 : Round := ⟨⟨75,18,49,0,26,18,7,26,18⟩,false,241,64,53,143,96550,1273,53181,1143,45192,32473,1618720,⟨522685,689005,1625067,1392668,1073901,1578479⟩⟩
theorem sound180 : r180.Sound := confirm (p := r180)
theorem miss180 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨459552,0,-166320,-119149,-185811,274320,27385,-38436,32132459309⟩ v ∨
    Row.Holds ⟨64,0,0,18,0,-1,8,-11,-1096565⟩ v ∨
    Row.Holds ⟨0,0,0,-288,0,0,-1620,0,750757248⟩ v ∨
    Row.Holds ⟨-64,0,0,-18,0,0,-8,11,71266240⟩ v :=
  deriveRows (r180.omitted v hc h sound180 rfl)
def r183 : Round := ⟨⟨75,18,49,0,26,18,7,26,18⟩,false,227,64,53,143,112513,1273,53181,1143,45192,30653,1526600,⟨493187,649805,1534781,1313624,1012609,1488375⟩⟩
theorem sound183 : r183.Sound := confirm (p := r183)
theorem miss183 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨435192,0,-156618,-112065,-174751,258318,24067,-36168,30239914319⟩ v ∨
    Row.Holds ⟨64,0,0,18,0,-1,8,-11,-1096565⟩ v ∨
    Row.Holds ⟨0,0,0,-288,0,0,-1620,0,874885536⟩ v ∨
    Row.Holds ⟨-64,0,0,-18,0,0,-8,11,71266240⟩ v :=
  deriveRows (r183.omitted v hc h sound183 rfl)
def r186 : Round := ⟨⟨126,29,89,0,25,21,11,25,25⟩,false,170,75,51,69,16189,3375,235970,3161,213933,39541,2008044,⟨1203024,1560797,2809707,2670747,2344446,3224887⟩⟩
theorem sound186 : r186.Sound := confirm (p := r186)
theorem miss186 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨957531,0,-357773,-279589,-395976,534209,19204,-69109,73140805323⟩ v ∨
    Row.Holds ⟨75,0,0,21,4,-1,4,-10,-645330⟩ v ∨
    Row.Holds ⟨0,0,0,-140,0,0,-1508,0,58920680⟩ v ∨
    Row.Holds ⟨-75,0,0,-21,-4,0,-4,10,64130384⟩ v :=
  deriveRows (r186.omitted v hc h sound186 rfl)
def r189 : Round := ⟨⟨126,31,87,0,28,27,15,28,25⟩,false,121,127,9,19,96799,3568,251072,3348,228098,29968,3102896,⟨872760,1133160,2164961,2140257,1837342,2365636⟩⟩
theorem sound189 : r189.Sound := confirm (p := r189)
theorem miss189 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨703040,0,-260400,-197961,-285315,401760,5264,-56701,52549101200⟩ v ∨
    Row.Holds ⟨127,0,0,27,-2,-1,1,-12,-999802⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-320,0,19359400⟩ v ∨
    Row.Holds ⟨-127,0,0,-27,2,0,-1,12,64484856⟩ v :=
  deriveRows (r189.omitted v hc h sound189 rfl)
def r192 : Round := ⟨⟨118,29,80,0,25,26,8,25,20⟩,false,180,83,19,24,12192,3135,206570,2929,186441,40009,2420840,⟨1066195,1398419,2622549,2688874,2036442,2822194⟩⟩
theorem sound192 : r192.Sound := confirm (p := r192)
theorem miss192 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨899907,0,-332224,-250221,-373374,524291,26316,-67730,66829121467⟩ v ∨
    Row.Holds ⟨83,0,0,26,-6,-1,-1,-18,-1199952⟩ v ∨
    Row.Holds ⟨0,0,0,-50,0,0,-580,0,6095000⟩ v ∨
    Row.Holds ⟨-83,0,0,-26,6,0,1,18,65733574⟩ v :=
  deriveRows (r192.omitted v hc h sound192 rfl)
def r195 : Round := ⟨⟨118,29,80,0,27,26,9,27,24⟩,false,174,75,14,9,23092,3135,206570,2929,186441,38773,2053548,⟨1032835,1353923,2617736,2603584,2010561,2884427⟩⟩
theorem sound195 : r195.Sound := confirm (p := r195)
theorem miss195 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨854427,0,-321088,-241563,-358389,506717,24621,-66118,64575484338⟩ v ∨
    Row.Holds ⟨75,0,0,26,-2,-1,1,-17,-1199479⟩ v ∨
    Row.Holds ⟨0,0,0,-20,0,0,-465,0,3463500⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,2,0,-1,17,65733101⟩ v :=
  deriveRows (r195.omitted v hc h sound195 rfl)
def r198 : Round := ⟨⟨118,29,80,0,25,26,13,25,20⟩,false,180,83,24,4,12192,3135,206570,2929,186441,40009,2420840,⟨1066195,1398419,2622549,2688874,2243256,2822194⟩⟩
theorem sound198 : r198.Sound := confirm (p := r198)
theorem miss198 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨899907,0,-332224,-250221,-373374,524291,26316,-74499,66843924797⟩ v ∨
    Row.Holds ⟨83,0,0,26,-6,-1,-1,-13,-1199582⟩ v ∨
    Row.Holds ⟨0,0,0,-10,0,0,-725,0,1523750⟩ v ∨
    Row.Holds ⟨-83,0,0,-26,6,0,1,13,65733204⟩ v :=
  deriveRows (r198.omitted v hc h sound198 rfl)
def r201 : Round := ⟨⟨118,29,80,0,24,27,13,24,25⟩,false,172,65,3,7,26725,3135,206570,2929,186441,38361,1690731,⟨1021715,1339091,2475108,2615126,2147504,2890424⟩⟩
theorem sound201 : r201.Sound := confirm (p := r201)
theorem miss201 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨802734,0,-317376,-240288,-352020,500859,24935,-69432,63832234168⟩ v ∨
    Row.Holds ⟨65,0,0,27,-2,-1,-3,-14,-1199107⟩ v ∨
    Row.Holds ⟨0,0,0,-16,0,0,-112,0,855136⟩ v ∨
    Row.Holds ⟨-65,0,0,-27,2,0,3,14,65732729⟩ v :=
  deriveRows (r201.omitted v hc h sound201 rfl)
def r204 : Round := ⟨⟨117,28,80,0,22,26,9,22,18⟩,false,177,75,5,7,26757,3016,196533,2814,177072,38568,2033082,⟨1033674,1351530,2419262,2597208,2003722,2643815⟩⟩
theorem sound204 : r204.Sound := confirm (p := r204)
theorem miss204 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨859518,0,-317856,-242910,-355151,495264,23674,-62170,64249534469⟩ v ∨
    Row.Holds ⟨75,0,0,26,-8,-1,-4,-17,-1068071⟩ v ∨
    Row.Holds ⟨0,0,0,-16,0,0,-156,0,1284240⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,8,0,4,17,65732764⟩ v :=
  deriveRows (r204.omitted v hc h sound204 rfl)
def r207 : Round := ⟨⟨118,29,80,0,24,27,13,24,25⟩,false,164,65,9,19,41258,3135,206570,2929,186441,36713,1614643,⟨977235,1279763,2366956,2499710,2051752,2761256⟩⟩
theorem sound207 : r207.Sound := confirm (p := r207)
theorem miss207 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨771702,0,-302528,-228696,-334972,477427,22615,-66024,60785018414⟩ v ∨
    Row.Holds ⟨65,0,0,27,-2,-1,-3,-14,-1199557⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-280,0,8251200⟩ v ∨
    Row.Holds ⟨-65,0,0,-27,2,0,3,14,65733179⟩ v :=
  deriveRows (r207.omitted v hc h sound207 rfl)
def r210 : Round := ⟨⟨118,29,80,0,32,25,14,32,22⟩,false,173,83,23,15,24908,3135,206570,2929,186441,38567,2330260,⟨1027275,1346507,2802185,2549424,2200274,2792388⟩⟩
theorem sound210 : r210.Sound := confirm (p := r210)
theorem miss210 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨870801,0,-319232,-238742,-358665,503788,17208,-75087,64173776742⟩ v ∨
    Row.Holds ⟨83,0,0,25,-3,-1,7,-11,-1200074⟩ v ∨
    Row.Holds ⟨0,0,0,-32,0,0,-864,0,9563904⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,3,0,-7,11,65733696⟩ v :=
  deriveRows (r210.omitted v hc h sound210 rfl)
def r213 : Round := ⟨⟨118,29,80,0,26,26,10,26,24⟩,false,173,75,14,14,24908,3135,206570,2929,186441,38567,2042172,⟨1027275,1346507,2565021,2589369,2039046,2868487⟩⟩
theorem sound213 : r213.Sound := confirm (p := r213)
theorem miss213 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨850353,0,-319232,-240120,-356252,503788,24348,-66749,64192597438⟩ v ∨
    Row.Holds ⟨75,0,0,26,-2,-1,0,-16,-1199586⟩ v ∨
    Row.Holds ⟨0,0,0,-30,0,0,-450,0,5603850⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,2,0,0,16,65733208⟩ v :=
  deriveRows (r213.omitted v hc h sound213 rfl)
def r216 : Round := ⟨⟨118,29,80,0,30,25,14,30,20⟩,false,180,83,29,39,12192,3135,206570,2929,186441,40009,2420840,⟨1066195,1398419,2824222,2647452,2285611,2822194⟩⟩
theorem sound216 : r216.Sound := confirm (p := r216)
theorem miss216 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨899907,0,-332224,-248808,-374787,524291,23275,-78258,66791272953⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,5,-11,-1200898⟩ v ∨
    Row.Holds ⟨0,0,0,-80,0,0,-1020,0,14628000⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-5,11,65734520⟩ v :=
  deriveRows (r216.omitted v hc h sound216 rfl)
def r219 : Round := ⟨⟨118,29,80,0,26,26,9,26,24⟩,false,174,75,29,19,23092,3135,206570,2929,186441,38773,2053548,⟨1032835,1353923,2578911,2603584,2010561,2884427⟩⟩
theorem sound219 : r219.Sound := confirm (p := r219)
theorem miss219 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨854427,0,-321088,-241563,-358389,506717,24673,-66118,64551173667⟩ v ∨
    Row.Holds ⟨75,0,0,26,-2,-1,0,-17,-1200106⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-900,0,13854000⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,2,0,0,17,65733728⟩ v :=
  deriveRows (r219.omitted v hc h sound219 rfl)
def r222 : Round := ⟨⟨126,31,87,0,28,27,15,28,25⟩,false,161,127,9,19,19151,3568,251072,3348,228098,38768,4050496,⟨1133760,1480960,2813281,2794657,2406422,3101876⟩⟩
theorem sound222 : r222.Sound := confirm (p := r222)
theorem miss222 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨873040,0,-347200,-266961,-384755,535680,20144,-76981,70425891520⟩ v ∨
    Row.Holds ⟨127,0,0,27,-2,-1,1,-12,-999802⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-320,0,3829800⟩ v ∨
    Row.Holds ⟨-127,0,0,-27,2,0,-1,12,64484856⟩ v :=
  deriveRows (r222.omitted v hc h sound222 rfl)
def r225 : Round := ⟨⟨106,25,73,0,24,21,10,24,24⟩,false,143,29,15,28,122558,2457,144846,2275,129025,28301,463580,⟨694718,904168,1730224,1656768,1389200,1972742⟩⟩
theorem sound225 : r225.Sound := confirm (p := r225)
theorem miss225 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨357149,0,-209450,-158279,-231071,323050,11447,-43743,42230613500⟩ v ∨
    Row.Holds ⟨29,0,0,21,3,-1,3,-11,-875446⟩ v ∨
    Row.Holds ⟨0,0,0,-58,0,0,-448,0,56865984⟩ v ∨
    Row.Holds ⟨-29,0,0,-21,-3,0,-3,11,66981920⟩ v :=
  deriveRows (r225.omitted v hc h sound225 rfl)
def r228 : Round := ⟨⟨84,21,60,0,16,16,15,16,14⟩,false,232,35,84,194,62860,1639,77000,1491,66710,35827,809424,⟨743501,976349,1716881,1735659,1770820,1922169⟩⟩
theorem sound228 : r228.Sound := confirm (p := r228)
theorem miss228 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨444521,0,-232848,-186078,-258164,344421,18778,-70988,47234640914⟩ v ∨
    Row.Holds ⟨35,0,0,16,-2,-1,0,-1,-313772⟩ v ∨
    Row.Holds ⟨0,0,0,-390,0,0,-1700,0,1041871350⟩ v ∨
    Row.Holds ⟨-35,0,0,-16,2,0,0,1,69303808⟩ v :=
  deriveRows (r228.omitted v hc h sound228 rfl)
def r231 : Round := ⟨⟨118,29,80,0,30,25,14,30,20⟩,false,174,83,29,29,23092,3135,206570,2929,186441,38773,2343200,⟨1032835,1353923,2736394,2563428,2212465,2731498⟩⟩
theorem sound231 : r231.Sound := confirm (p := r231)
theorem miss231 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨874959,0,-321088,-240180,-361935,506717,20899,-75540,64532097351⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,5,-11,-1200598⟩ v ∨
    Row.Holds ⟨0,0,0,-60,0,0,-1020,0,20781000⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-5,11,65734220⟩ v :=
  deriveRows (r231.omitted v hc h sound231 rfl)
def r234 : Round := ⟨⟨110,26,75,0,23,22,9,23,20⟩,false,187,10,62,41,37153,2646,161910,2457,144846,37800,176139,⟨949626,1242204,2307939,2293635,1863328,2546587⟩⟩
theorem sound234 : r234.Sound := confirm (p := r234)
theorem miss234 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨201861,0,-292578,-219831,-328552,457002,23496,-61093,58946293430⟩ v ∨
    Row.Holds ⟨10,0,0,22,-2,-1,1,-13,-1044379⟩ v ∨
    Row.Holds ⟨0,0,0,-84,0,0,-1701,0,98301546⟩ v ∨
    Row.Holds ⟨-10,0,0,-22,2,0,-1,13,66626569⟩ v :=
  deriveRows (r234.omitted v hc h sound234 rfl)
def r237 : Round := ⟨⟨102,24,94,8,26,18,10,26,26⟩,false,214,36,69,79,25175,2275,129025,2100,114400,39550,863964,⟨1113514,1221998,2156682,2152758,2175160,2165274⟩⟩
theorem sound237 : r237.Sound := confirm (p := r237)
theorem miss237 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨559836,0,-108484,97540,-12516,130900,-3924,-22402,14390077334⟩ v ∨
    Row.Holds ⟨36,0,0,26,0,-9,0,0,-803026⟩ v ∨
    Row.Holds ⟨0,0,0,-160,0,0,-2100,0,140968800⟩ v ∨
    Row.Holds ⟨-36,0,0,-26,0,8,0,0,67433784⟩ v :=
  deriveRows (r237.omitted v hc h sound237 rfl)
def r240 : Round := ⟨⟨102,24,94,8,26,18,10,26,27⟩,false,182,36,10,10,74477,2275,129025,2100,114400,33950,736668,⟨955018,1045326,1850090,1841526,1859960,1882672⟩⟩
theorem sound240 : r240.Sound := confirm (p := r240)
theorem miss240 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨485532,0,-90308,86500,-7196,108500,-8564,-18434,11790032458⟩ v ∨
    Row.Holds ⟨36,0,0,26,1,-9,0,0,-799708⟩ v ∨
    Row.Holds ⟨0,0,0,-22,0,0,-330,0,9011475⟩ v ∨
    Row.Holds ⟨-36,0,0,-26,-1,8,0,0,67430466⟩ v :=
  deriveRows (r240.omitted v hc h sound240 rfl)
def r243 : Round := ⟨⟨125,30,90,0,19,20,9,19,39⟩,false,151,18,11,11,46948,3441,239630,3225,217370,35841,327951,⟨1113800,1444550,2380071,2425368,2090328,3465338⟩⟩
theorem sound243 : r243.Sound := confirm (p := r243)
theorem miss243 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨317187,0,-330750,-263998,-358991,483750,9456,-59211,67850375872⟩ v ∨
    Row.Holds ⟨18,0,0,20,19,-1,-1,-11,-333553⟩ v ∨
    Row.Holds ⟨0,0,0,-24,0,0,-276,0,6760224⟩ v ∨
    Row.Holds ⟨-18,0,0,-20,-19,0,1,11,63949678⟩ v :=
  deriveRows (r243.omitted v hc h sound243 rfl)
def r246 : Round := ⟨⟨110,26,75,0,23,22,9,23,20⟩,false,181,10,125,83,47144,2646,161910,2457,144846,36666,170505,⟨920826,1203966,2237805,2223135,1805602,2467531⟩⟩
theorem sound246 : r246.Sound := confirm (p := r246)
theorem miss246 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨196155,0,-283140,-212517,-317728,442260,21996,-59125,56932600022⟩ v ∨
    Row.Holds ⟨10,0,0,22,-2,-1,1,-13,-1046794⟩ v ∨
    Row.Holds ⟨0,0,0,-168,0,0,-3402,0,498950928⟩ v ∨
    Row.Holds ⟨-10,0,0,-22,2,0,-1,13,66628984⟩ v :=
  deriveRows (r246.omitted v hc h sound246 rfl)
def r249 : Round := ⟨⟨123,29,96,3,20,8,2,32,22⟩,true,176,74,31,131,10336,3285,224720,3074,203406,40210,2040625,⟨1265630,1557300,2953789,2501486,2294984,2887435⟩⟩
theorem sound249 : r249.Sound := confirm (p := r249)
theorem miss249 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨934915,0,-291670,-139986,-305529,417320,30217,-34758,56964473110⟩ v ∨
    Row.Holds ⟨74,0,0,20,2,-4,12,-6,-577173⟩ v ∨
    Row.Holds ⟨0,0,0,-264,0,0,-768,0,43650816⟩ v ∨
    Row.Holds ⟨-74,0,0,-20,-2,3,-12,6,64455440⟩ v :=
  deriveRows (r249.omitted v hc h sound249 rfl)
def r252 : Round := ⟨⟨122,29,97,3,9,8,5,21,14⟩,true,176,74,9,4,12161,3255,221030,3045,199955,40005,2040625,⟨1288925,1585055,2570500,2535810,2451233,2610722⟩⟩
theorem sound252 : r252.Sound := confirm (p := r252)
theorem miss252 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨919745,0,-296130,-150655,-314942,412860,5315,-35438,58246297750⟩ v ∨
    Row.Holds ⟨74,0,0,20,-6,-4,1,-3,-264371⟩ v ∨
    Row.Holds ⟨0,0,0,-10,0,0,-130,0,607950⟩ v ∨
    Row.Holds ⟨-74,0,0,-20,6,3,-1,3,64273709⟩ v :=
  deriveRows (r252.omitted v hc h sound252 rfl)
def r255 : Round := ⟨⟨122,29,97,3,15,8,4,27,14⟩,true,175,74,9,89,14013,3255,221030,3045,199955,39795,2029440,⟨1282100,1576499,2779475,2522067,2397119,2596412⟩⟩
theorem sound255 : r255.Sound := confirm (p := r255)
theorem miss255 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨915390,0,-294399,-149668,-313115,410445,21157,-34232,57844943350⟩ v ∨
    Row.Holds ⟨74,0,0,20,-6,-4,7,-4,-265724⟩ v ∨
    Row.Holds ⟨0,0,0,-180,0,0,-190,0,12609900⟩ v ∨
    Row.Holds ⟨-74,0,0,-20,6,3,-7,4,64275062⟩ v :=
  deriveRows (r255.omitted v hc h sound255 rfl)
end Quartz72.Pressure.Deck.Adjust.Round
end
end UnitRevisedQuartzPlans0

section UnitRevisedQuartzPlans1
set_option autoImplicit false
set_option maxHeartbeats 68000000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72.Pressure.Deck.Adjust.Round
def r1 : Round := ⟨⟨102,24,94,8,26,18,10,26,27⟩,false,212,36,54,54,28256,2275,129025,2100,114400,39200,856008,⟨1103608,1210956,2137520,2133306,2155460,2184172⟩⟩
theorem sound1 : r1.Sound := confirm (p := r1)
theorem miss1 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨555192,0,-107348,96850,-11666,129500,-4214,-22154,14259185348⟩ v ∨
    Row.Holds ⟨36,0,0,26,1,-9,0,0,-802040⟩ v ∨
    Row.Holds ⟨0,0,0,-110,0,0,-1650,0,85468350⟩ v ∨
    Row.Holds ⟨-36,0,0,-26,-1,8,0,0,67432798⟩ v :=
  deriveRows (r1.omitted v hc h sound1 rfl)
def r4 : Round := ⟨⟨126,30,88,0,23,20,14,23,23⟩,false,165,75,73,45,18534,3472,243536,3255,221030,39060,2002230,⟨1165115,1516895,2669337,2569446,2411078,3078612⟩⟩
theorem sound4 : r4.Sound := confirm (p := r4)
theorem miss4 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨927270,0,-351780,-271351,-391986,533820,17289,-75992,71655162880⟩ v ∨
    Row.Holds ⟨75,0,0,20,3,-1,3,-6,-823388⟩ v ∨
    Row.Holds ⟨0,0,0,-92,0,0,-1998,0,63082928⟩ v ∨
    Row.Holds ⟨-75,0,0,-20,-3,0,-3,6,64308442⟩ v :=
  deriveRows (r4.omitted v hc h sound4 rfl)
def r7 : Round := ⟨⟨126,29,89,0,24,21,14,24,24⟩,false,169,75,9,9,18077,3375,235970,3161,213933,39327,1996668,⟨1196438,1552094,2755202,2655840,2455044,3167858⟩⟩
theorem sound7 : r7.Sound := confirm (p := r7)
theorem miss7 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨952857,0,-355656,-277879,-394037,531048,18619,-74493,72803329522⟩ v ∨
    Row.Holds ⟨75,0,0,21,3,-1,3,-7,-642762⟩ v ∨
    Row.Holds ⟨0,0,0,-20,0,0,-280,0,1807500⟩ v ∨
    Row.Holds ⟨-75,0,0,-21,-3,0,-3,7,64127816⟩ v :=
  deriveRows (r7.omitted v hc h sound7 rfl)
def r10 : Round := ⟨⟨106,25,73,0,24,21,10,24,24⟩,false,183,29,15,28,58438,2457,144846,2275,129025,35581,590980,⟨875758,1144208,2180744,2095928,1760800,2501062⟩⟩
theorem sound10 : r10.Sound := confirm (p := r10)
theorem miss10 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨440869,0,-268450,-204519,-298391,414050,21927,-56263,54306558500⟩ v ∨
    Row.Holds ⟨29,0,0,21,3,-1,3,-11,-875446⟩ v ∨
    Row.Holds ⟨0,0,0,-58,0,0,-448,0,27114304⟩ v ∨
    Row.Holds ⟨-29,0,0,-21,-3,0,-3,11,66981920⟩ v :=
  deriveRows (r10.omitted v hc h sound10 rfl)
def r13 : Round := ⟨⟨125,29,90,0,12,12,12,12,38⟩,false,166,10,13,3,25476,3345,232190,3132,210395,38490,173415,⟨1198580,1552670,2304010,2308672,2364959,3683984⟩⟩
theorem sound13 : r13.Sound := confirm (p := r13)
theorem miss13 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨211485,0,-354090,-294122,-374572,516780,4662,-56287,72731351785⟩ v ∨
    Row.Holds ⟨10,0,0,12,26,-1,0,0,-333445⟩ v ∨
    Row.Holds ⟨0,0,0,-8,0,0,-224,0,1426544⟩ v ∨
    Row.Holds ⟨-10,0,0,-12,-26,0,0,0,63949570⟩ v :=
  deriveRows (r13.omitted v hc h sound13 rfl)
def r16 : Round := ⟨⟨116,28,79,0,22,24,10,22,19⟩,false,148,15,28,20,79972,2987,193140,2786,173908,32534,243384,⟨856964,1118330,2015101,2094288,1693890,2224722⟩⟩
theorem sound16 : r16.Sound := confirm (p := r16)
theorem miss16 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨244626,0,-261366,-195142,-293104,409542,14119,-55078,52542019964⟩ v ∨
    Row.Holds ⟨15,0,0,24,-5,-1,-2,-14,-1116172⟩ v ∨
    Row.Holds ⟨0,0,0,-42,0,0,-754,0,48701730⟩ v ∨
    Row.Holds ⟨-15,0,0,-24,5,0,2,14,65911936⟩ v :=
  deriveRows (r16.omitted v hc h sound16 rfl)
def r19 : Round := ⟨⟨110,26,75,0,23,22,9,23,20⟩,false,187,10,125,83,37153,2646,161910,2457,144846,37800,176139,⟨949626,1242204,2307939,2293635,1863328,2546587⟩⟩
theorem sound19 : r19.Sound := confirm (p := r19)
theorem miss19 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨201861,0,-292578,-219831,-328552,457002,23496,-61093,58855006430⟩ v ∨
    Row.Holds ⟨10,0,0,22,-2,-1,1,-13,-1046794⟩ v ∨
    Row.Holds ⟨0,0,0,-168,0,0,-3402,0,393206184⟩ v ∨
    Row.Holds ⟨-10,0,0,-22,2,0,-1,13,66628984⟩ v :=
  deriveRows (r19.omitted v hc h sound19 rfl)
def r22 : Round := ⟨⟨106,25,73,0,24,21,10,24,24⟩,false,151,29,15,28,109734,2457,144846,2275,129025,29757,489060,⟨730926,952176,1820328,1744600,1463520,2078406⟩⟩
theorem sound22 : r22.Sound := confirm (p := r22)
theorem miss22 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨373893,0,-221250,-167527,-244535,341250,13543,-46247,44645802500⟩ v ∨
    Row.Holds ⟨29,0,0,21,3,-1,3,-11,-875446⟩ v ∨
    Row.Holds ⟨0,0,0,-58,0,0,-448,0,50915648⟩ v ∨
    Row.Holds ⟨-29,0,0,-21,-3,0,-3,11,66981920⟩ v :=
  deriveRows (r22.omitted v hc h sound22 rfl)
def r25 : Round := ⟨⟨118,29,80,0,24,26,10,24,20⟩,false,181,75,17,9,10376,3135,206570,2929,186441,40215,2133180,⟨1071755,1405835,2596779,2703089,2129550,2837310⟩⟩
theorem sound25 : r25.Sound := confirm (p := r25)
theorem miss25 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨882945,0,-334080,-251664,-375511,527220,25880,-69901,67225318000⟩ v ∨
    Row.Holds ⟨75,0,0,26,-6,-1,-2,-16,-1199516⟩ v ∨
    Row.Holds ⟨0,0,0,-20,0,0,-504,0,1867320⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,6,0,2,16,65733138⟩ v :=
  deriveRows (r25.omitted v hc h sound25 rfl)
def r28 : Round := ⟨⟨118,29,80,0,26,26,9,26,24⟩,false,180,75,14,9,12192,3135,206570,2929,186441,40009,2121804,⟨1066195,1398419,2662251,2688874,2077143,2980067⟩⟩
theorem sound28 : r28.Sound := confirm (p := r28)
theorem miss28 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨878871,0,-332224,-250221,-371211,524291,26623,-68422,66848965931⟩ v ∨
    Row.Holds ⟨75,0,0,26,-2,-1,0,-17,-1199456⟩ v ∨
    Row.Holds ⟨0,0,0,-20,0,0,-450,0,1828500⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,2,0,0,17,65733078⟩ v :=
  deriveRows (r28.omitted v hc h sound28 rfl)
def r31 : Round := ⟨⟨118,29,80,0,25,26,9,25,20⟩,false,180,83,14,19,12192,3135,206570,2929,186441,40009,2420840,⟨1066195,1398419,2622549,2688874,2077143,2822194⟩⟩
theorem sound31 : r31.Sound := confirm (p := r31)
theorem miss31 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨899907,0,-332224,-250221,-373374,524291,26316,-68422,66839323762⟩ v ∨
    Row.Holds ⟨83,0,0,26,-6,-1,-1,-17,-1199697⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-435,0,3657000⟩ v ∨
    Row.Holds ⟨-83,0,0,-26,6,0,1,17,65733319⟩ v :=
  deriveRows (r31.omitted v hc h sound31 rfl)
def r34 : Round := ⟨⟨118,29,80,0,25,26,9,25,20⟩,false,181,75,11,5,10376,3135,206570,2929,186441,40215,2133180,⟨1071755,1405835,2636253,2703089,2088240,2837310⟩⟩
theorem sound34 : r34.Sound := confirm (p := r34)
theorem miss34 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨882945,0,-334080,-251664,-375511,527220,26621,-68806,67235251105⟩ v ∨
    Row.Holds ⟨75,0,0,26,-6,-1,-1,-17,-1199269⟩ v ∨
    Row.Holds ⟨0,0,0,-12,0,0,-348,0,746928⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,6,0,1,17,65732891⟩ v :=
  deriveRows (r34.omitted v hc h sound34 rfl)
def r37 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,180,94,13,3,12192,3135,206570,2929,186441,40009,2853855,⟨1268884,1398419,2422846,2647452,2386549,2664709⟩⟩
theorem sound37 : r37.Sound := confirm (p := r37)
theorem miss37 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨906991,0,-129535,111273,-17257,164210,-15448,-19160,17588291951⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1102652⟩ v ∨
    Row.Holds ⟨0,0,0,-8,0,0,-448,0,682640⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65636274⟩ v :=
  deriveRows (r37.omitted v hc h sound37 rfl)
def r40 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,176,94,7,7,19459,3135,206570,2929,186441,39185,2793075,⟨1242540,1368755,2372410,2591436,2335725,2607541⟩⟩
theorem sound40 : r40.Sound := confirm (p := r40)
theorem miss40 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨890315,0,-126215,109609,-16105,159910,-16084,-18584,17072909575⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1102560⟩ v ∨
    Row.Holds ⟨0,0,0,-16,0,0,-256,0,1245248⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65636182⟩ v :=
  deriveRows (r40.omitted v hc h sound40 rfl)
def r43 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,176,94,8,8,19459,3135,206570,2929,186441,39185,2793075,⟨1242540,1368755,2372410,2591436,2335725,2607541⟩⟩
theorem sound43 : r43.Sound := confirm (p := r43)
theorem miss43 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨890315,0,-126215,109609,-16105,159910,-16084,-18584,17070480105⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1102622⟩ v ∨
    Row.Holds ⟨0,0,0,-18,0,0,-288,0,1576017⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65636244⟩ v :=
  deriveRows (r43.omitted v hc h sound43 rfl)
def r46 : Round := ⟨⟨118,29,80,0,27,26,9,27,24⟩,false,174,75,5,3,23092,3135,206570,2929,186441,38773,2053548,⟨1032835,1353923,2617736,2603584,2010561,2884427⟩⟩
theorem sound46 : r46.Sound := confirm (p := r46)
theorem miss46 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨854427,0,-321088,-241563,-358389,506717,24621,-66118,64591187403⟩ v ∨
    Row.Holds ⟨75,0,0,26,-2,-1,1,-17,-1199074⟩ v ∨
    Row.Holds ⟨0,0,0,-8,0,0,-186,0,554160⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,2,0,-1,17,65732696⟩ v :=
  deriveRows (r46.omitted v hc h sound46 rfl)
def r49 : Round := ⟨⟨118,29,80,0,27,26,9,27,24⟩,false,180,75,14,9,12192,3135,206570,2929,186441,40009,2121804,⟨1066195,1398419,2702192,2688874,2077143,2980067⟩⟩
theorem sound49 : r49.Sound := confirm (p := r49)
theorem miss49 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨878871,0,-332224,-250221,-371211,524291,26691,-68422,66848045724⟩ v ∨
    Row.Holds ⟨75,0,0,26,-2,-1,1,-17,-1199479⟩ v ∨
    Row.Holds ⟨0,0,0,-20,0,0,-465,0,1828500⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,2,0,-1,17,65733101⟩ v :=
  deriveRows (r49.omitted v hc h sound49 rfl)
def r52 : Round := ⟨⟨118,29,80,0,28,25,14,28,20⟩,false,174,83,7,5,23092,3135,206570,2929,186441,38773,2343200,⟨1032835,1353923,2656979,2563428,2212465,2731498⟩⟩
theorem sound52 : r52.Sound := confirm (p := r52)
theorem miss52 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨874959,0,-321088,-240180,-361935,506717,22768,-75540,64586534643⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,3,-11,-1199194⟩ v ∨
    Row.Holds ⟨0,0,0,-12,0,0,-256,0,1108320⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-3,11,65732816⟩ v :=
  deriveRows (r52.omitted v hc h sound52 rfl)
def r55 : Round := ⟨⟨118,29,80,0,27,25,14,27,20⟩,false,174,83,9,5,23092,3135,206570,2929,186441,38773,2343200,⟨1032835,1353923,2617736,2563428,2212465,2731498⟩⟩
theorem sound55 : r55.Sound := confirm (p := r55)
theorem miss55 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨874959,0,-321088,-240180,-361935,506717,23238,-75540,64584906177⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-11,-1199236⟩ v ∨
    Row.Holds ⟨0,0,0,-12,0,0,-310,0,1385400⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,11,65732858⟩ v :=
  deriveRows (r55.omitted v hc h sound55 rfl)
def r58 : Round := ⟨⟨118,29,80,0,28,25,14,28,20⟩,false,180,83,19,14,12192,3135,206570,2929,186441,40009,2420840,⟨1066195,1398419,2742557,2647452,2285611,2822194⟩⟩
theorem sound58 : r58.Sound := confirm (p := r58)
theorem miss58 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨899907,0,-332224,-248808,-374787,524291,24922,-78258,66835922997⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,3,-11,-1199782⟩ v ∨
    Row.Holds ⟨0,0,0,-30,0,0,-640,0,3657000⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-3,11,65733404⟩ v :=
  deriveRows (r58.omitted v hc h sound58 rfl)
def r61 : Round := ⟨⟨118,29,80,0,28,25,14,28,20⟩,false,180,83,14,19,12192,3135,206570,2929,186441,40009,2420840,⟨1066195,1398419,2742557,2647452,2285611,2822194⟩⟩
theorem sound61 : r61.Sound := confirm (p := r61)
theorem miss61 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨899907,0,-332224,-248808,-374787,524291,24922,-78258,66835922997⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,3,-11,-1199782⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-480,0,3657000⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-3,11,65733404⟩ v :=
  deriveRows (r61.omitted v hc h sound61 rfl)
def r64 : Round := ⟨⟨118,29,107,9,29,25,8,29,19⟩,false,172,94,11,9,26725,3135,206570,2929,186441,38361,2732295,⟨1216196,1339091,2360209,2535420,2244807,1994648⟩⟩
theorem sound64 : r64.Sound := confirm (p := r64)
theorem miss64 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨873639,0,-122895,107945,-34643,155610,-16594,-16275,16546135810⟩ v ∨
    Row.Holds ⟨94,0,0,34,-15,-10,-5,-8,-1102761⟩ v ∨
    Row.Holds ⟨0,0,0,-20,0,0,-396,0,3206760⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,15,9,5,8,65636383⟩ v :=
  deriveRows (r64.omitted v hc h sound64 rfl)
def r67 : Round := ⟨⟨118,28,107,9,29,25,8,29,13⟩,false,183,94,21,23,14193,3045,199955,2842,180264,39991,2827635,⟨1270179,1395246,2454444,2641070,2336791,1855162⟩⟩
theorem sound67 : r67.Sound := confirm (p := r67)
theorem miss67 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨931519,0,-125067,113870,-53903,157325,-13329,-15649,16661952774⟩ v ∨
    Row.Holds ⟨94,0,0,34,-21,-10,-5,-8,-1103507⟩ v ∨
    Row.Holds ⟨0,0,0,-48,0,0,-726,0,7492848⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,21,9,5,8,65637129⟩ v :=
  deriveRows (r67.omitted v hc h sound67 rfl)
def r70 : Round := ⟨⟨118,29,80,0,27,25,12,27,20⟩,false,180,83,24,29,12192,3135,206570,2929,186441,40009,2420840,⟨1066195,1398419,2702192,2647452,2201294,2822194⟩⟩
theorem sound70 : r70.Sound := confirm (p := r70)
theorem miss70 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨899907,0,-332224,-248808,-374787,524291,25278,-73959,66815638434⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-13,-1200289⟩ v ∨
    Row.Holds ⟨0,0,0,-60,0,0,-775,0,9142500⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,13,65733911⟩ v :=
  deriveRows (r70.omitted v hc h sound70 rfl)
def r73 : Round := ⟨⟨118,29,80,0,27,25,9,27,20⟩,false,173,83,15,11,24908,3135,206570,2929,186441,38567,2330260,⟨1027275,1346507,2603660,2549424,1999464,2716382⟩⟩
theorem sound73 : r73.Sound := confirm (p := r73)
theorem miss73 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨870801,0,-319232,-238742,-359793,503788,22898,-67112,64193600180⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-16,-1199560⟩ v ∨
    Row.Holds ⟨0,0,0,-24,0,0,-496,0,4781952⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,16,65733182⟩ v :=
  deriveRows (r73.omitted v hc h sound73 rfl)
def r76 : Round := ⟨⟨118,29,80,0,27,25,8,27,20⟩,false,173,83,21,11,24908,3135,206570,2929,186441,38567,2330260,⟨1027275,1346507,2603660,2549424,1960261,2716382⟩⟩
theorem sound76 : r76.Sound := confirm (p := r76)
theorem miss76 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨870801,0,-319232,-238742,-359793,503788,22898,-66476,64187352326⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-17,-1199722⟩ v ∨
    Row.Holds ⟨0,0,0,-24,0,0,-682,0,6575184⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,17,65733344⟩ v :=
  deriveRows (r76.omitted v hc h sound76 rfl)
def r79 : Round := ⟨⟨118,28,80,0,26,25,8,26,20⟩,false,175,75,11,13,28512,3045,199955,2842,180264,38367,2010918,⟨1022714,1336958,2545355,2531006,1943088,2691975⟩⟩
theorem sound79 : r79.Sound := confirm (p := r79)
theorem miss79 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨866607,0,-314244,-234873,-352804,494508,24018,-64321,63253073869⟩ v ∨
    Row.Holds ⟨75,0,0,25,-5,-1,1,-17,-1199482⟩ v ∨
    Row.Holds ⟨0,0,0,-28,0,0,-360,0,4789680⟩ v ∨
    Row.Holds ⟨-75,0,0,-25,5,0,-1,17,65733104⟩ v :=
  deriveRows (r79.omitted v hc h sound79 rfl)
def r82 : Round := ⟨⟨118,29,80,0,27,25,8,27,20⟩,false,179,83,34,29,14009,3135,206570,2929,186441,39803,2407900,⟨1060635,1391003,2688116,2633448,2025559,2807078⟩⟩
theorem sound82 : r82.Sound := confirm (p := r82)
theorem miss82 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨895749,0,-330368,-247370,-372645,521362,24938,-68762,66426298253⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-17,-1200559⟩ v ∨
    Row.Holds ⟨0,0,0,-60,0,0,-1085,0,14707350⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,17,65734181⟩ v :=
  deriveRows (r82.omitted v hc h sound82 rfl)
def r85 : Round := ⟨⟨118,28,80,0,25,25,7,25,20⟩,false,177,75,13,21,24932,3045,199955,2842,180264,38773,2033082,⟨1033674,1351530,2534144,2558522,1925552,2721613⟩⟩
theorem sound85 : r85.Sound := confirm (p := r85)
theorem miss85 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨874893,0,-317856,-237667,-356956,500192,24378,-64944,63981764841⟩ v ∨
    Row.Holds ⟨75,0,0,25,-5,-1,0,-18,-1199708⟩ v ∨
    Row.Holds ⟨0,0,0,-44,0,0,-406,0,7678440⟩ v ∨
    Row.Holds ⟨-75,0,0,-25,5,0,0,18,65733330⟩ v :=
  deriveRows (r85.omitted v hc h sound85 rfl)
def r88 : Round := ⟨⟨105,25,71,0,26,21,11,26,15⟩,false,194,87,6,42,42754,2431,142090,2250,126475,37364,2488482,⟨884789,1159814,2310191,2148644,1837782,2236612⟩⟩
theorem sound88 : r88.Sound := confirm (p := r88)
theorem miss88 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨762186,0,-275025,-204186,-312152,434250,25273,-62778,55167483713⟩ v ∨
    Row.Holds ⟨87,0,0,21,-6,-1,5,-10,-1101279⟩ v ∨
    Row.Holds ⟨0,0,0,-86,0,0,-210,0,12868352⟩ v ∨
    Row.Holds ⟨-87,0,0,-21,6,0,-5,10,67338824⟩ v :=
  deriveRows (r88.omitted v hc h sound88 rfl)
def r91 : Round := ⟨⟨118,29,80,0,27,25,13,27,20⟩,false,174,83,14,14,23092,3135,206570,2929,186441,38773,2343200,⟨1032835,1353923,2617736,2563428,2171442,2731498⟩⟩
theorem sound91 : r91.Sound := confirm (p := r91)
theorem miss91 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨874959,0,-321088,-240180,-361935,506717,23238,-73290,64570249983⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-12,-1199614⟩ v ∨
    Row.Holds ⟨0,0,0,-30,0,0,-465,0,5195250⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,12,65733236⟩ v :=
  deriveRows (r91.omitted v hc h sound91 rfl)
def r94 : Round := ⟨⟨118,28,80,0,26,25,8,26,20⟩,false,174,75,9,13,30302,3045,199955,2842,180264,38164,1999836,⟨1017234,1329672,2531714,2517248,1932416,2677156⟩⟩
theorem sound94 : r94.Sound := confirm (p := r94)
theorem miss94 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨862464,0,-312438,-233476,-350728,491666,23698,-63956,62886331562⟩ v ∨
    Row.Holds ⟨75,0,0,25,-5,-1,1,-17,-1199430⟩ v ∨
    Row.Holds ⟨0,0,0,-28,0,0,-300,0,4242000⟩ v ∨
    Row.Holds ⟨-75,0,0,-25,5,0,-1,17,65733052⟩ v :=
  deriveRows (r94.omitted v hc h sound94 rfl)
def r97 : Round := ⟨⟨118,29,80,0,29,25,14,29,22⟩,false,180,83,23,13,12192,3135,206570,2929,186441,40009,2420840,⟨1066195,1398419,2783172,2647452,2285611,2901084⟩⟩
theorem sound97 : r97.Sound := confirm (p := r97)
theorem miss97 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨899907,0,-332224,-248808,-373659,524291,24316,-78258,66831121917⟩ v ∨
    Row.Holds ⟨83,0,0,25,-3,-1,4,-11,-1199902⟩ v ∨
    Row.Holds ⟨0,0,0,-28,0,0,-792,0,4095840⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,3,0,-4,11,65733524⟩ v :=
  deriveRows (r97.omitted v hc h sound97 rfl)
def r100 : Round := ⟨⟨118,29,80,0,26,25,13,26,20⟩,false,180,83,24,14,12192,3135,206570,2929,186441,40009,2420840,⟨1066195,1398419,2662251,2647452,2243256,2822194⟩⟩
theorem sound100 : r100.Sound := confirm (p := r100)
theorem miss100 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨899907,0,-332224,-248808,-374787,524291,25210,-75912,66833362421⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,1,-12,-1199846⟩ v ∨
    Row.Holds ⟨0,0,0,-30,0,0,-750,0,4571250⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-1,12,65733468⟩ v :=
  deriveRows (r100.omitted v hc h sound100 rfl)
def r103 : Round := ⟨⟨118,29,80,0,27,25,11,27,20⟩,false,174,83,13,11,23092,3135,206570,2929,186441,38773,2343200,⟨1032835,1353923,2617736,2563428,2090389,2731498⟩⟩
theorem sound103 : r103.Sound := confirm (p := r103)
theorem miss103 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨874959,0,-321088,-240180,-361935,506717,23238,-69783,64574437467⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-14,-1199506⟩ v ∨
    Row.Holds ⟨0,0,0,-24,0,0,-434,0,3879120⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,14,65733128⟩ v :=
  deriveRows (r103.omitted v hc h sound103 rfl)
def r106 : Round := ⟨⟨118,29,80,0,27,25,9,27,20⟩,false,173,83,17,11,24908,3135,206570,2929,186441,38567,2330260,⟨1027275,1346507,2603660,2549424,1999464,2716382⟩⟩
theorem sound106 : r106.Sound := confirm (p := r106)
theorem miss106 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨870801,0,-319232,-238742,-359793,503788,22898,-67112,64191517562⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-16,-1199614⟩ v ∨
    Row.Holds ⟨0,0,0,-24,0,0,-558,0,5379696⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,16,65733236⟩ v :=
  deriveRows (r106.omitted v hc h sound106 rfl)
def r109 : Round := ⟨⟨118,29,107,9,28,25,7,28,19⟩,false,174,94,9,17,23092,3135,206570,2929,186441,38773,2762685,⟨1229368,1353923,2347192,2563428,2229651,2017124⟩⟩
theorem sound109 : r109.Sound := confirm (p := r109)
theorem miss109 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨881977,0,-124555,108777,-35291,157760,-16402,-15180,16799884969⟩ v ∨
    Row.Holds ⟨94,0,0,34,-15,-10,-6,-9,-1102908⟩ v ∨
    Row.Holds ⟨0,0,0,-36,0,0,-320,0,4156200⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,15,9,6,9,65636530⟩ v :=
  deriveRows (r109.omitted v hc h sound109 rfl)
def r112 : Round := ⟨⟨118,29,107,9,29,25,7,29,25⟩,false,174,94,19,24,23092,3135,206570,2929,186441,38773,2762685,⟨1229368,1353923,2385793,2563428,2229651,2237843⟩⟩
theorem sound112 : r112.Sound := confirm (p := r112)
theorem miss112 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨881977,0,-124555,108777,-23372,157760,-16230,-15180,16778172089⟩ v ∨
    Row.Holds ⟨94,0,0,34,-9,-10,-5,-9,-1103468⟩ v ∨
    Row.Holds ⟨0,0,0,-50,0,0,-660,0,11545000⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,9,9,5,9,65637090⟩ v :=
  deriveRows (r112.omitted v hc h sound112 rfl)
def r115 : Round := ⟨⟨105,25,71,0,25,21,8,25,15⟩,false,206,87,14,49,23624,2431,142090,2250,126475,39536,2637018,⟨936761,1228886,2405819,2276420,1824740,2371024⟩⟩
theorem sound115 : r115.Sound := confirm (p := r115)
theorem miss115 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨802614,0,-292125,-217278,-331820,461250,28745,-62288,58626065765⟩ v ∨
    Row.Holds ⟨87,0,0,21,-6,-1,4,-13,-1101606⟩ v ∨
    Row.Holds ⟨0,0,0,-100,0,0,-435,0,17716500⟩ v ∨
    Row.Holds ⟨-87,0,0,-21,6,0,-4,13,67339151⟩ v :=
  deriveRows (r115.omitted v hc h sound115 rfl)
def r118 : Round := ⟨⟨118,29,80,0,25,27,11,25,25⟩,false,180,65,14,9,12192,3135,206570,2929,186441,40009,1766819,⟨1066195,1398419,2622549,2730542,2159569,3019592⟩⟩
theorem sound118 : r118.Sound := confirm (p := r118)
theorem miss118 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨833766,0,-332224,-251880,-369068,524291,27975,-69171,66848765886⟩ v ∨
    Row.Holds ⟨65,0,0,27,-2,-1,-2,-16,-1199461⟩ v ∨
    Row.Holds ⟨0,0,0,-20,0,0,-435,0,1828500⟩ v ∨
    Row.Holds ⟨-65,0,0,-27,2,0,2,16,65733083⟩ v :=
  deriveRows (r118.omitted v hc h sound118 rfl)
def r121 : Round := ⟨⟨118,29,80,0,25,26,12,25,24⟩,false,174,75,5,1,23092,3135,206570,2929,186441,38773,2053548,⟨1032835,1353923,2540325,2603584,2130800,2884427⟩⟩
theorem sound121 : r121.Sound := confirm (p := r121)
theorem miss121 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨854427,0,-321088,-241563,-358389,506717,24486,-70038,64593552556⟩ v ∨
    Row.Holds ⟨75,0,0,26,-2,-1,-1,-14,-1199013⟩ v ∨
    Row.Holds ⟨0,0,0,-4,0,0,-174,0,277080⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,2,0,1,14,65732635⟩ v :=
  deriveRows (r121.omitted v hc h sound121 rfl)
def r124 : Round := ⟨⟨117,28,80,0,22,26,9,22,18⟩,false,155,75,5,7,65939,3016,196533,2814,177072,34124,1789278,⟨913114,1191238,2135352,2290132,1764318,2326905⟩⟩
theorem sound124 : r124.Sound := confirm (p := r124)
theorem miss124 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨770022,0,-278124,-211670,-309765,433356,18284,-54294,56109644535⟩ v ∨
    Row.Holds ⟨75,0,0,26,-8,-1,-4,-17,-1068071⟩ v ∨
    Row.Holds ⟨0,0,0,-16,0,0,-156,0,3164976⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,8,0,4,17,65732764⟩ v :=
  deriveRows (r124.omitted v hc h sound124 rfl)
def r127 : Round := ⟨⟨117,28,80,0,25,25,11,25,23⟩,false,181,76,9,4,19633,3016,196533,2814,177072,39376,2113454,⟨1055594,1380674,2586447,2612050,2128535,2895668⟩⟩
theorem sound127 : r127.Sound := confirm (p := r127)
theorem miss127 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨879122,0,-325080,-246976,-362370,506520,25603,-67749,65727900041⟩ v ∨
    Row.Holds ⟨76,0,0,25,-2,-1,0,-14,-1068112⟩ v ∨
    Row.Holds ⟨0,0,0,-10,0,0,-290,0,981550⟩ v ∨
    Row.Holds ⟨-76,0,0,-25,2,0,0,14,65732805⟩ v :=
  deriveRows (r127.omitted v hc h sound127 rfl)
def r130 : Round := ⟨⟨118,29,80,0,24,27,13,24,25⟩,false,164,65,3,7,41258,3135,206570,2929,186441,36713,1614643,⟨977235,1279763,2366956,2499710,2051752,2761256⟩⟩
theorem sound130 : r130.Sound := confirm (p := r130)
theorem miss130 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨771702,0,-302528,-228696,-334972,477427,22615,-66024,60801539264⟩ v ∨
    Row.Holds ⟨65,0,0,27,-2,-1,-3,-14,-1199107⟩ v ∨
    Row.Holds ⟨0,0,0,-16,0,0,-112,0,1320192⟩ v ∨
    Row.Holds ⟨-65,0,0,-27,2,0,3,14,65732729⟩ v :=
  deriveRows (r130.omitted v hc h sound130 rfl)
def r133 : Round := ⟨⟨117,28,80,0,25,25,10,25,23⟩,false,184,76,19,14,14290,3016,196533,2814,177072,39982,2147264,⟨1072034,1402532,2626797,2653300,2121056,2941913⟩⟩
theorem sound133 : r133.Sound := confirm (p := r133)
theorem miss133 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨891368,0,-330498,-251218,-368577,514962,26503,-67486,66817869186⟩ v ∨
    Row.Holds ⟨76,0,0,25,-2,-1,0,-15,-1068612⟩ v ∨
    Row.Holds ⟨0,0,0,-30,0,0,-580,0,4286400⟩ v ∨
    Row.Holds ⟨-76,0,0,-25,2,0,0,15,65733305⟩ v :=
  deriveRows (r133.omitted v hc h sound133 rfl)
def r136 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,178,94,12,10,15825,3135,206570,2929,186441,39597,2823465,⟨1255712,1383587,2397628,2619444,2361137,2636125⟩⟩
theorem sound136 : r136.Sound := confirm (p := r136)
theorem miss136 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨898653,0,-127875,110441,-16681,162060,-15766,-18872,17322383539⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1102814⟩ v ∨
    Row.Holds ⟨0,0,0,-22,0,0,-416,0,2262689⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65636436⟩ v :=
  deriveRows (r136.omitted v hc h sound136 rfl)
def r139 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,176,94,15,15,19459,3135,206570,2929,186441,39185,2793075,⟨1242540,1368755,2372410,2591436,2335725,2607541⟩⟩
theorem sound139 : r139.Sound := confirm (p := r139)
theorem miss139 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨890315,0,-126215,109609,-16105,159910,-16084,-18584,17053473815⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1103056⟩ v ∨
    Row.Holds ⟨0,0,0,-32,0,0,-512,0,4980992⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65636678⟩ v :=
  deriveRows (r139.omitted v hc h sound139 rfl)
def r142 : Round := ⟨⟨104,26,71,0,25,23,8,25,15⟩,false,206,17,53,53,17901,2484,144495,2301,128700,39999,365956,⟨952702,1253847,2453457,2403963,1865492,2423812⟩⟩
theorem sound142 : r142.Sound := confirm (p := r142)
theorem miss142 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨314027,0,-301145,-230139,-339841,471705,30504,-61514,60595845988⟩ v ∨
    Row.Holds ⟨17,0,0,23,-8,-1,2,-15,-971610⟩ v ∨
    Row.Holds ⟨0,0,0,-108,0,0,-1566,0,52193484⟩ v ∨
    Row.Holds ⟨-17,0,0,-23,8,0,-2,15,67340226⟩ v :=
  deriveRows (r142.omitted v hc h sound142 rfl)
def r145 : Round := ⟨⟨118,29,80,0,24,27,13,24,25⟩,false,178,65,9,19,15825,3135,206570,2929,186441,39597,1747797,⟨1055075,1383587,2556222,2701688,2219318,2987300⟩⟩
theorem sound145 : r145.Sound := confirm (p := r145)
theorem miss145 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨826008,0,-328512,-248982,-364806,518433,26675,-71988,66087436696⟩ v ∨
    Row.Holds ⟨65,0,0,27,-2,-1,-3,-14,-1199557⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-280,0,3164600⟩ v ∨
    Row.Holds ⟨-65,0,0,-27,2,0,3,14,65733179⟩ v :=
  deriveRows (r145.omitted v hc h sound145 rfl)
def r148 : Round := ⟨⟨117,28,80,0,25,25,10,25,23⟩,false,182,76,14,14,17852,3016,196533,2814,177072,39578,2124724,⟨1061074,1387960,2599897,2625800,2098868,2911083⟩⟩
theorem sound148 : r148.Sound := confirm (p := r148)
theorem miss148 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨883204,0,-326886,-248390,-364439,509334,25903,-66738,66083045006⟩ v ∨
    Row.Holds ⟨76,0,0,25,-2,-1,0,-15,-1068487⟩ v ∨
    Row.Holds ⟨0,0,0,-30,0,0,-435,0,4016250⟩ v ∨
    Row.Holds ⟨-76,0,0,-25,2,0,0,15,65733180⟩ v :=
  deriveRows (r148.omitted v hc h sound148 rfl)
def r151 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,176,94,17,15,19459,3135,206570,2929,186441,39185,2793075,⟨1242540,1368755,2372410,2591436,2335725,2607541⟩⟩
theorem sound151 : r151.Sound := confirm (p := r151)
theorem miss151 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨890315,0,-126215,109609,-16105,159910,-16084,-18584,17050809235⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1103124⟩ v ∨
    Row.Holds ⟨0,0,0,-32,0,0,-576,0,5603616⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65636746⟩ v :=
  deriveRows (r151.omitted v hc h sound151 rfl)
def r154 : Round := ⟨⟨118,29,80,0,25,27,11,25,25⟩,false,174,65,14,9,23092,3135,206570,2929,186441,38773,1709753,⟨1032835,1353923,2540325,2643980,2090389,2922716⟩⟩
theorem sound154 : r154.Sound := confirm (p := r154)
theorem miss154 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨810492,0,-321088,-243186,-356282,506717,26109,-66777,64576182252⟩ v ∨
    Row.Holds ⟨65,0,0,27,-2,-1,-2,-16,-1199461⟩ v ∨
    Row.Holds ⟨0,0,0,-20,0,0,-435,0,3463500⟩ v ∨
    Row.Holds ⟨-65,0,0,-27,2,0,2,16,65733083⟩ v :=
  deriveRows (r154.omitted v hc h sound154 rfl)
def r157 : Round := ⟨⟨118,29,80,0,25,26,9,25,20⟩,false,180,83,19,19,12192,3135,206570,2929,186441,40009,2420840,⟨1066195,1398419,2622549,2688874,2077143,2822194⟩⟩
theorem sound157 : r157.Sound := confirm (p := r157)
theorem miss157 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨899907,0,-332224,-250221,-373374,524291,26316,-68422,66834122592⟩ v ∨
    Row.Holds ⟨83,0,0,26,-6,-1,-1,-17,-1199827⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-580,0,4876000⟩ v ∨
    Row.Holds ⟨-83,0,0,-26,6,0,1,17,65733449⟩ v :=
  deriveRows (r157.omitted v hc h sound157 rfl)
def r160 : Round := ⟨⟨118,29,80,0,28,25,14,28,22⟩,false,172,83,10,8,26725,3135,206570,2929,186441,38361,2317320,⟨1021715,1339091,2628453,2535420,2188083,2776860⟩⟩
theorem sound160 : r160.Sound := confirm (p := r160)
theorem miss160 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨866643,0,-317376,-237304,-356523,500859,22050,-74634,63822452113⟩ v ∨
    Row.Holds ⟨83,0,0,25,-3,-1,3,-11,-1199362⟩ v ∨
    Row.Holds ⟨0,0,0,-18,0,0,-352,0,2645577⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,3,0,-3,11,65732984⟩ v :=
  deriveRows (r160.omitted v hc h sound160 rfl)
def r163 : Round := ⟨⟨118,28,80,0,28,25,12,28,20⟩,false,177,83,19,19,24932,3045,199955,2842,180264,38773,2321158,⟨1033674,1351530,2650691,2558522,2123780,2721613⟩⟩
theorem sound163 : r163.Sound := confirm (p := r163)
theorem miss163 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨897001,0,-317856,-237667,-356956,500192,24150,-69307,63973467419⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,3,-13,-1199922⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-640,0,9972000⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-3,13,65733544⟩ v :=
  deriveRows (r163.omitted v hc h sound163 rfl)
def r166 : Round := ⟨⟨118,28,80,0,27,25,11,27,20⟩,false,176,75,17,21,26722,3045,199955,2842,180264,38570,2022000,⟨1028194,1344244,2597718,2544764,2072176,2706794⟩⟩
theorem sound166 : r166.Sound := confirm (p := r166)
theorem miss166 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨870750,0,-316050,-236270,-354880,497350,24186,-67392,63606295564⟩ v ∨
    Row.Holds ⟨75,0,0,25,-5,-1,2,-14,-1199884⟩ v ∨
    Row.Holds ⟨0,0,0,-44,0,0,-558,0,10581120⟩ v ∨
    Row.Holds ⟨-75,0,0,-25,5,0,-2,14,65733506⟩ v :=
  deriveRows (r166.omitted v hc h sound166 rfl)
def r169 : Round := ⟨⟨110,26,75,0,23,22,9,23,20⟩,false,181,10,62,41,47144,2646,161910,2457,144846,36666,170505,⟨920826,1203966,2237805,2223135,1805602,2467531⟩⟩
theorem sound169 : r169.Sound := confirm (p := r169)
theorem miss169 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨196155,0,-283140,-212517,-317728,442260,21996,-59125,57021148412⟩ v ∨
    Row.Holds ⟨10,0,0,22,-2,-1,1,-13,-1044379⟩ v ∨
    Row.Holds ⟨0,0,0,-84,0,0,-1701,0,124737732⟩ v ∨
    Row.Holds ⟨-10,0,0,-22,2,0,-1,13,66626569⟩ v :=
  deriveRows (r169.omitted v hc h sound169 rfl)
def r172 : Round := ⟨⟨118,29,80,0,27,25,14,27,22⟩,false,172,83,10,10,26725,3135,206570,2929,186441,38361,2317320,⟨1021715,1339091,2589584,2535420,2188083,2776860⟩⟩
theorem sound172 : r172.Sound := confirm (p := r172)
theorem miss172 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨866643,0,-317376,-237304,-356523,500859,22558,-74634,63821071117⟩ v ∨
    Row.Holds ⟨83,0,0,25,-3,-1,2,-11,-1199398⟩ v ∨
    Row.Holds ⟨0,0,0,-22,0,0,-341,0,3233483⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,3,0,-2,11,65733020⟩ v :=
  deriveRows (r172.omitted v hc h sound172 rfl)
def r175 : Round := ⟨⟨118,28,80,0,26,25,9,26,20⟩,false,176,75,19,27,26722,3045,199955,2842,180264,38570,2022000,⟨1028194,1344244,2558996,2544764,1992840,2706794⟩⟩
theorem sound175 : r175.Sound := confirm (p := r175)
theorem miss175 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨870750,0,-316050,-236270,-354880,497350,24338,-65196,63599738664⟩ v ∨
    Row.Holds ⟨75,0,0,25,-5,-1,1,-16,-1200054⟩ v ∨
    Row.Holds ⟨0,0,0,-56,0,0,-600,0,14963200⟩ v ∨
    Row.Holds ⟨-75,0,0,-25,5,0,-1,16,65733676⟩ v :=
  deriveRows (r175.omitted v hc h sound175 rfl)
def r178 : Round := ⟨⟨118,28,80,0,26,25,8,26,20⟩,false,181,75,29,34,17772,3045,199955,2842,180264,39585,2077410,⟨1055594,1380674,2627201,2613554,2007120,2780889⟩⟩
theorem sound178 : r178.Sound := confirm (p := r178)
theorem miss178 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨891465,0,-325080,-243255,-365260,511560,25938,-66511,65425295689⟩ v ∨
    Row.Holds ⟨75,0,0,25,-5,-1,1,-17,-1200496⟩ v ∨
    Row.Holds ⟨0,0,0,-70,0,0,-900,0,18658500⟩ v ∨
    Row.Holds ⟨-75,0,0,-25,5,0,-1,17,65734118⟩ v :=
  deriveRows (r178.omitted v hc h sound178 rfl)
def r181 : Round := ⟨⟨118,29,80,0,31,26,11,31,24⟩,false,172,75,19,9,26725,3135,206570,2929,186441,38361,2030796,⟨1021715,1339091,2746925,2575154,2067329,2852547⟩⟩
theorem sound181 : r181.Sound := confirm (p := r181)
theorem miss181 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨846279,0,-317376,-238677,-354115,500859,20034,-67590,63808488709⟩ v ∨
    Row.Holds ⟨75,0,0,26,-2,-1,5,-15,-1199726⟩ v ∨
    Row.Holds ⟨0,0,0,-20,0,0,-700,0,5344600⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,2,0,-5,15,65733348⟩ v :=
  deriveRows (r181.omitted v hc h sound181 rfl)
def r184 : Round := ⟨⟨126,31,87,0,28,27,15,28,25⟩,false,143,127,3,7,54093,3568,251072,3348,228098,34808,3624076,⟨1016310,1324450,2521537,2500177,2150336,2770568⟩⟩
theorem sound184 : r184.Sound := confirm (p := r184)
theorem miss184 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨796540,0,-308140,-235911,-340007,475416,13448,-67855,62398879108⟩ v ∨
    Row.Holds ⟨127,0,0,27,-2,-1,1,-12,-999298⟩ v ∨
    Row.Holds ⟨0,0,0,-16,0,0,-128,0,1730912⟩ v ∨
    Row.Holds ⟨-127,0,0,-27,2,0,-1,12,64484352⟩ v :=
  deriveRows (r184.omitted v hc h sound184 rfl)
def r187 : Round := ⟨⟨126,31,87,0,28,27,15,28,25⟩,false,129,127,3,7,81270,3568,251072,3348,228098,31728,3292416,⟨924960,1202720,2294625,2271137,1951158,2512884⟩⟩
theorem sound187 : r187.Sound := confirm (p := r187)
theorem miss187 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨737040,0,-277760,-211761,-305203,428544,8240,-60757,56140450176⟩ v ∨
    Row.Holds ⟨127,0,0,27,-2,-1,1,-12,-999298⟩ v ∨
    Row.Holds ⟨0,0,0,-16,0,0,-128,0,2600576⟩ v ∨
    Row.Holds ⟨-127,0,0,-27,2,0,-1,12,64484352⟩ v :=
  deriveRows (r187.omitted v hc h sound187 rfl)
def r190 : Round := ⟨⟨118,29,107,9,30,25,8,30,25⟩,false,180,94,9,8,12192,3135,206570,2929,186441,40009,2853855,⟨1268884,1398419,2502504,2647452,2344703,2312489⟩⟩
theorem sound190 : r190.Sound := confirm (p := r190)
theorem miss190 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨906991,0,-129535,111273,-25118,164210,-15088,-17323,17587491771⟩ v ∨
    Row.Holds ⟨94,0,0,34,-9,-10,-4,-8,-1102672⟩ v ∨
    Row.Holds ⟨0,0,0,-18,0,0,-340,0,1097100⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,9,9,4,8,65636294⟩ v :=
  deriveRows (r190.omitted v hc h sound190 rfl)
def r193 : Round := ⟨⟨118,29,80,0,31,26,11,31,24⟩,false,178,75,19,9,15825,3135,206570,2929,186441,39597,2099052,⟨1055075,1383587,2835881,2660444,2136509,2948187⟩⟩
theorem sound193 : r193.Sound := confirm (p := r193)
theorem miss193 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨870723,0,-328512,-247335,-366937,518433,22548,-70020,66080744803⟩ v ∨
    Row.Holds ⟨75,0,0,26,-2,-1,5,-15,-1199726⟩ v ∨
    Row.Holds ⟨0,0,0,-20,0,0,-700,0,3164600⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,2,0,-5,15,65733348⟩ v :=
  deriveRows (r193.omitted v hc h sound193 rfl)
def r196 : Round := ⟨⟨118,29,80,0,26,26,9,26,24⟩,false,174,75,14,9,23092,3135,206570,2929,186441,38773,2053548,⟨1032835,1353923,2578911,2603584,2010561,2884427⟩⟩
theorem sound196 : r196.Sound := confirm (p := r196)
theorem miss196 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨854427,0,-321088,-241563,-358389,506717,24673,-66118,64576376117⟩ v ∨
    Row.Holds ⟨75,0,0,26,-2,-1,0,-17,-1199456⟩ v ∨
    Row.Holds ⟨0,0,0,-20,0,0,-450,0,3463500⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,2,0,0,17,65733078⟩ v :=
  deriveRows (r196.omitted v hc h sound196 rfl)
def r199 : Round := ⟨⟨118,29,80,0,24,26,9,24,20⟩,false,182,83,15,7,8559,3135,206570,2929,186441,40421,2446720,⟨1077315,1413251,2610298,2717304,2099337,2852426⟩⟩
theorem sound199 : r199.Sound := confirm (p := r199)
theorem miss199 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨908223,0,-335936,-253107,-377648,530149,26164,-69190,67608112709⟩ v ∨
    Row.Holds ⟨83,0,0,26,-6,-1,-2,-17,-1199416⟩ v ∨
    Row.Holds ⟨0,0,0,-16,0,0,-448,0,1095296⟩ v ∨
    Row.Holds ⟨-83,0,0,-26,6,0,2,17,65733038⟩ v :=
  deriveRows (r199.omitted v hc h sound199 rfl)
def r202 : Round := ⟨⟨117,28,80,0,25,25,10,25,23⟩,false,184,76,7,5,14290,3016,196533,2814,177072,39982,2147264,⟨1072034,1402532,2626797,2653300,2121056,2941913⟩⟩
theorem sound202 : r202.Sound := confirm (p := r202)
theorem miss202 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨891368,0,-330498,-251218,-368577,514962,26503,-67486,66838859736⟩ v ∨
    Row.Holds ⟨76,0,0,25,-2,-1,0,-15,-1068087⟩ v ∨
    Row.Holds ⟨0,0,0,-12,0,0,-232,0,685824⟩ v ∨
    Row.Holds ⟨-76,0,0,-25,2,0,0,15,65732780⟩ v :=
  deriveRows (r202.omitted v hc h sound202 rfl)
def r205 : Round := ⟨⟨117,28,80,0,25,25,10,25,23⟩,false,187,76,19,4,8947,3016,196533,2814,177072,40588,2181074,⟨1088474,1424390,2667147,2694550,2154338,2988158⟩⟩
theorem sound205 : r205.Sound := confirm (p := r205)
theorem miss205 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨903614,0,-335916,-255460,-374784,523404,27403,-68608,67937673331⟩ v ∨
    Row.Holds ⟨76,0,0,25,-2,-1,0,-15,-1068362⟩ v ∨
    Row.Holds ⟨0,0,0,-10,0,0,-580,0,894500⟩ v ∨
    Row.Holds ⟨-76,0,0,-25,2,0,0,15,65733055⟩ v :=
  deriveRows (r205.omitted v hc h sound205 rfl)
def r208 : Round := ⟨⟨118,29,80,0,25,27,11,25,25⟩,false,180,65,29,19,12192,3135,206570,2929,186441,40009,1766819,⟨1066195,1398419,2622549,2730542,2159569,3019592⟩⟩
theorem sound208 : r208.Sound := confirm (p := r208)
theorem miss208 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨833766,0,-332224,-251880,-369068,524291,27975,-69171,66822559991⟩ v ∨
    Row.Holds ⟨65,0,0,27,-2,-1,-2,-16,-1200116⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-870,0,7314000⟩ v ∨
    Row.Holds ⟨-65,0,0,-27,2,0,2,16,65733738⟩ v :=
  deriveRows (r208.omitted v hc h sound208 rfl)
def r211 : Round := ⟨⟨118,29,80,0,32,25,14,32,22⟩,false,174,83,12,10,23092,3135,206570,2929,186441,38773,2343200,⟨1032835,1353923,2817200,2563428,2212465,2807916⟩⟩
theorem sound211 : r211.Sound := confirm (p := r211)
theorem miss211 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨874959,0,-321088,-240180,-360807,506717,17639,-75540,64572266179⟩ v ∨
    Row.Holds ⟨83,0,0,25,-3,-1,7,-11,-1199562⟩ v ∨
    Row.Holds ⟨0,0,0,-22,0,0,-468,0,3301870⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,3,0,-7,11,65733184⟩ v :=
  deriveRows (r211.omitted v hc h sound211 rfl)
def r214 : Round := ⟨⟨118,29,80,0,31,25,14,31,22⟩,false,172,83,21,13,26725,3135,206570,2929,186441,38361,2317320,⟨1021715,1339091,2746925,2535420,2188083,2776860⟩⟩
theorem sound214 : r214.Sound := confirm (p := r214)
theorem miss214 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨866643,0,-317376,-237304,-356523,500859,18661,-74634,63801353563⟩ v ∨
    Row.Holds ⟨83,0,0,25,-3,-1,6,-11,-1199912⟩ v ∨
    Row.Holds ⟨0,0,0,-28,0,0,-770,0,8230684⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,3,0,-6,11,65733534⟩ v :=
  deriveRows (r214.omitted v hc h sound214 rfl)
def r217 : Round := ⟨⟨118,29,80,0,28,25,14,28,20⟩,false,174,83,14,19,23092,3135,206570,2929,186441,38773,2343200,⟨1032835,1353923,2656979,2563428,2212465,2731498⟩⟩
theorem sound217 : r217.Sound := confirm (p := r217)
theorem miss217 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨874959,0,-321088,-240180,-361935,506717,22768,-75540,64563736119⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,3,-11,-1199782⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-480,0,6927000⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-3,11,65733404⟩ v :=
  deriveRows (r217.omitted v hc h sound217 rfl)
def r220 : Round := ⟨⟨126,31,87,0,27,27,15,27,25⟩,false,161,127,9,9,19151,3568,251072,3348,228098,38768,4050496,⟨1133760,1480960,2774056,2794657,2406422,3101876⟩⟩
theorem sound220 : r220.Sound := confirm (p := r220)
theorem miss220 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨873040,0,-347200,-266961,-384755,535680,20601,-76981,70437444384⟩ v ∨
    Row.Holds ⟨127,0,0,27,-2,-1,0,-12,-999504⟩ v ∨
    Row.Holds ⟨0,0,0,-20,0,0,-310,0,1914900⟩ v ∨
    Row.Holds ⟨-127,0,0,-27,2,0,0,12,64484558⟩ v :=
  deriveRows (r220.omitted v hc h sound220 rfl)
def r223 : Round := ⟨⟨126,31,87,0,27,27,15,27,25⟩,false,161,127,19,19,19151,3568,251072,3348,228098,38768,4050496,⟨1133760,1480960,2774056,2794657,2406422,3101876⟩⟩
theorem sound223 : r223.Sound := confirm (p := r223)
theorem miss223 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨873040,0,-347200,-266961,-384755,535680,20601,-76981,70416509664⟩ v ∨
    Row.Holds ⟨127,0,0,27,-2,-1,0,-12,-1000044⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-620,0,7659600⟩ v ∨
    Row.Holds ⟨-127,0,0,-27,2,0,0,12,64485098⟩ v :=
  deriveRows (r223.omitted v hc h sound223 rfl)
def r226 : Round := ⟨⟨118,28,80,0,28,25,12,28,20⟩,false,183,83,39,39,14193,3045,199955,2842,180264,39991,2396842,⟨1066554,1395246,2734745,2641070,2192918,2810527⟩⟩
theorem sound226 : r226.Sound := confirm (p := r226)
theorem miss226 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨922411,0,-328692,-246049,-369412,517244,26298,-71731,66140502589⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,3,-13,-1201042⟩ v ∨
    Row.Holds ⟨0,0,0,-80,0,0,-1280,0,22705600⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-3,13,65734664⟩ v :=
  deriveRows (r226.omitted v hc h sound226 rfl)
def r229 : Round := ⟨⟨125,30,90,0,19,20,9,19,39⟩,false,159,18,23,23,31703,3441,239630,3225,217370,37569,345159,⟨1168160,1516550,2498111,2546480,2195536,3639170⟩⟩
theorem sound229 : r229.Sound := confirm (p := r229)
theorem miss229 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨331083,0,-348390,-278550,-378879,509550,10800,-62315,71494439944⟩ v ∨
    Row.Holds ⟨18,0,0,20,19,-1,-1,-11,-334249⟩ v ∨
    Row.Holds ⟨0,0,0,-48,0,0,-552,0,18259776⟩ v ∨
    Row.Holds ⟨-18,0,0,-20,-19,0,1,11,63950374⟩ v :=
  deriveRows (r229.omitted v hc h sound229 rfl)
def r232 : Round := ⟨⟨118,28,80,0,28,25,12,28,20⟩,false,177,83,39,39,24932,3045,199955,2842,180264,38773,2321158,⟨1033674,1351530,2650691,2558522,2123780,2721613⟩⟩
theorem sound232 : r232.Sound := confirm (p := r232)
theorem miss232 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨897001,0,-317856,-237667,-356956,500192,24150,-69307,63930041659⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,3,-13,-1201042⟩ v ∨
    Row.Holds ⟨0,0,0,-80,0,0,-1280,0,39888000⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-3,13,65734664⟩ v :=
  deriveRows (r232.omitted v hc h sound232 rfl)
def r235 : Round := ⟨⟨118,29,80,0,27,26,9,27,24⟩,false,174,75,29,19,23092,3135,206570,2929,186441,38773,2053548,⟨1032835,1353923,2617736,2603584,2010561,2884427⟩⟩
theorem sound235 : r235.Sound := confirm (p := r235)
theorem miss235 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨854427,0,-321088,-241563,-358389,506717,24621,-66118,64549312563⟩ v ∨
    Row.Holds ⟨75,0,0,26,-2,-1,1,-17,-1200154⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-930,0,13854000⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,2,0,-1,17,65733776⟩ v :=
  deriveRows (r235.omitted v hc h sound235 rfl)
def r238 : Round := ⟨⟨75,18,49,0,26,18,7,26,18⟩,false,266,64,53,143,68045,1273,53181,1143,45192,35723,1783220,⟨575360,759005,1786292,1533818,1183351,1739379⟩⟩
theorem sound238 : r238.Sound := confirm (p := r238)
theorem miss238 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨503052,0,-183645,-131799,-205561,302895,33310,-42486,35512003934⟩ v ∨
    Row.Holds ⟨64,0,0,18,0,-1,8,-11,-1096565⟩ v ∨
    Row.Holds ⟨0,0,0,-288,0,0,-1620,0,529102368⟩ v ∨
    Row.Holds ⟨-64,0,0,-18,0,0,-8,11,71266240⟩ v :=
  deriveRows (r238.omitted v hc h sound238 rfl)
def r241 : Round := ⟨⟨125,30,90,0,19,20,9,19,39⟩,false,165,18,11,11,20270,3441,239630,3225,217370,38865,358065,⟨1208930,1570550,2586641,2637314,2274442,3769544⟩⟩
theorem sound241 : r241.Sound := confirm (p := r241)
theorem miss241 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨341505,0,-361620,-289464,-393795,528900,11808,-64643,74273247040⟩ v ∨
    Row.Holds ⟨18,0,0,20,19,-1,-1,-11,-333553⟩ v ∨
    Row.Holds ⟨0,0,0,-24,0,0,-276,0,2918592⟩ v ∨
    Row.Holds ⟨-18,0,0,-20,-19,0,1,11,63949678⟩ v :=
  deriveRows (r241.omitted v hc h sound241 rfl)
def r244 : Round := ⟨⟨106,25,73,0,24,21,10,24,24⟩,false,198,29,31,57,34393,2457,144846,2275,129025,38311,638755,⟨943648,1234223,2349689,2260613,1900150,2699182⟩⟩
theorem sound244 : r244.Sound := confirm (p := r244)
theorem miss244 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨472264,0,-290575,-221859,-323636,448175,25857,-60958,58793661995⟩ v ∨
    Row.Holds ⟨29,0,0,21,3,-1,3,-11,-876526⟩ v ∨
    Row.Holds ⟨0,0,0,-116,0,0,-896,0,63829696⟩ v ∨
    Row.Holds ⟨-29,0,0,-21,-3,0,-3,11,66983000⟩ v :=
  deriveRows (r244.omitted v hc h sound244 rfl)
def r247 : Round := ⟨⟨124,30,104,5,0,15,0,20,22⟩,true,146,11,12,2000000,58042,3410,235755,3195,213740,34585,176916,⟨1160485,1375475,2127635,2613232,2127635,2395012⟩⟩
theorem sound247 : r247.Sound := confirm (p := r247)
theorem miss247 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨203519,0,-214990,-27282,-231385,290350,-33178,-33178,40168773790⟩ v ∨
    Row.Holds ⟨11,0,0,35,-13,-6,-15,-15,-326868⟩ v ∨
    Row.Holds ⟨0,0,0,-4000002,0,0,-52,0,1509040754520⟩ v ∨
    Row.Holds ⟨-11,0,0,-35,13,5,15,15,64074064⟩ v :=
  deriveRows (r247.omitted v hc h sound247 rfl)
def r250 : Round := ⟨⟨122,29,96,3,20,8,2,32,14⟩,true,170,74,16,59,23274,3255,221030,3045,199955,38745,1973515,⟨1225400,1506840,2856858,2419239,2219778,2486929⟩⟩
theorem sound250 : r250.Sound := confirm (p := r250)
theorem miss250 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨893615,0,-281440,-137499,-300160,398370,27321,-33009,55112350765⟩ v ∨
    Row.Holds ⟨74,0,0,20,-6,-4,12,-6,-444182⟩ v ∨
    Row.Holds ⟨0,0,0,-120,0,0,-408,0,23737440⟩ v ∨
    Row.Holds ⟨-74,0,0,-20,6,3,-12,6,64453520⟩ v :=
  deriveRows (r250.omitted v hc h sound250 rfl)
def r253 : Round := ⟨⟨122,29,97,3,9,8,5,21,14⟩,true,176,74,19,9,12161,3255,221030,3045,199955,40005,2040625,⟨1288925,1585055,2570500,2535810,2451233,2610722⟩⟩
theorem sound253 : r253.Sound := confirm (p := r253)
theorem miss253 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨919745,0,-296130,-150655,-314942,412860,5315,-35438,58236096475⟩ v ∨
    Row.Holds ⟨74,0,0,20,-6,-4,1,-3,-264626⟩ v ∨
    Row.Holds ⟨0,0,0,-20,0,0,-260,0,2431800⟩ v ∨
    Row.Holds ⟨-74,0,0,-20,6,3,-1,3,64273964⟩ v :=
  deriveRows (r253.omitted v hc h sound253 rfl)
end Quartz72.Pressure.Deck.Adjust.Round
end
end UnitRevisedQuartzPlans1

section UnitRevisedQuartzPlans2
set_option autoImplicit false
set_option maxHeartbeats 68000000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72.Pressure.Deck.Adjust.Round
def r2 : Round := ⟨⟨104,26,71,0,25,23,8,25,15⟩,false,191,17,53,53,42079,2484,144495,2301,128700,37254,339481,⟨886672,1165782,2283837,2235528,1733702,2252092⟩⟩
theorem sound2 : r2.Sound := confirm (p := r2)
theorem miss2 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨293837,0,-279110,-212904,-314596,437190,26199,-56984,56112469093⟩ v ∨
    Row.Holds ⟨17,0,0,23,-8,-1,2,-15,-971610⟩ v ∨
    Row.Holds ⟨0,0,0,-108,0,0,-1566,0,122696532⟩ v ∨
    Row.Holds ⟨-17,0,0,-23,8,0,-2,15,67340226⟩ v :=
  deriveRows (r2.omitted v hc h sound2 rfl)
def r5 : Round := ⟨⟨126,29,89,0,25,21,11,25,25⟩,false,170,75,25,34,16189,3375,235970,3161,213933,39541,2008044,⟨1203024,1560797,2809707,2670747,2344446,3224887⟩⟩
theorem sound5 : r5.Sound := confirm (p := r5)
theorem miss5 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨957531,0,-357773,-279589,-395976,534209,19204,-69109,73201105348⟩ v ∨
    Row.Holds ⟨75,0,0,21,4,-1,4,-10,-643805⟩ v ∨
    Row.Holds ⟨0,0,0,-70,0,0,-754,0,14730170⟩ v ∨
    Row.Holds ⟨-75,0,0,-21,-4,0,-4,10,64128859⟩ v :=
  deriveRows (r5.omitted v hc h sound5 rfl)
def r8 : Round := ⟨⟨126,29,89,0,25,21,11,25,25⟩,false,162,75,25,34,31292,3375,235970,3161,213933,37829,1917036,⟨1150336,1491173,2685955,2551491,2239038,3079575⟩⟩
theorem sound8 : r8.Sound := confirm (p := r8)
theorem miss8 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨920139,0,-340837,-265909,-376768,508921,16852,-65837,69690754252⟩ v ∨
    Row.Holds ⟨75,0,0,21,4,-1,4,-10,-643805⟩ v ∨
    Row.Holds ⟨0,0,0,-70,0,0,-754,0,28473900⟩ v ∨
    Row.Holds ⟨-75,0,0,-21,-4,0,-4,10,64128859⟩ v :=
  deriveRows (r8.omitted v hc h sound8 rfl)
def r11 : Round := ⟨⟨102,24,94,8,26,18,10,26,27⟩,false,212,36,109,109,28256,2275,129025,2100,114400,39200,856008,⟨1103608,1210956,2137520,2133306,2155460,2184172⟩⟩
theorem sound11 : r11.Sound := confirm (p := r11)
theorem miss11 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨555192,0,-107348,96850,-11666,129500,-4214,-22154,14144917348⟩ v ∨
    Row.Holds ⟨36,0,0,26,1,-9,0,0,-804955⟩ v ∨
    Row.Holds ⟨0,0,0,-220,0,0,-3300,0,341873400⟩ v ∨
    Row.Holds ⟨-36,0,0,-26,-1,8,0,0,67435713⟩ v :=
  deriveRows (r11.omitted v hc h sound11 rfl)
def r14 : Round := ⟨⟨125,29,90,0,12,12,12,12,38⟩,false,144,10,13,3,66812,3345,232190,3132,210395,33804,150513,⟨1051070,1357948,2014204,2017414,2066045,3219146⟩⟩
theorem sound14 : r14.Sound := confirm (p := r14)
theorem miss14 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨187527,0,-306878,-253818,-322828,447876,3210,-48631,62909867299⟩ v ∨
    Row.Holds ⟨10,0,0,12,26,-1,0,0,-333445⟩ v ∨
    Row.Holds ⟨0,0,0,-8,0,0,-224,0,3741360⟩ v ∨
    Row.Holds ⟨-10,0,0,-12,-26,0,0,0,63949570⟩ v :=
  deriveRows (r14.omitted v hc h sound14 rfl)
def r17 : Round := ⟨⟨102,24,94,8,26,18,10,26,26⟩,false,214,36,27,31,25175,2275,129025,2100,114400,39550,863964,⟨1113514,1221998,2156682,2152758,2175160,2165274⟩⟩
theorem sound17 : r17.Sound := confirm (p := r17)
theorem miss17 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨559836,0,-108484,97540,-12516,130900,-3924,-22402,14482624334⟩ v ∨
    Row.Holds ⟨36,0,0,26,0,-9,0,0,-800686⟩ v ∨
    Row.Holds ⟨0,0,0,-64,0,0,-840,0,22555008⟩ v ∨
    Row.Holds ⟨-36,0,0,-26,0,8,0,0,67431444⟩ v :=
  deriveRows (r17.omitted v hc h sound17 rfl)
def r20 : Round := ⟨⟨104,26,71,0,25,23,8,25,15⟩,false,191,17,134,134,42079,2484,144495,2301,128700,37254,339481,⟨886672,1165782,2283837,2235528,1733702,2252092⟩⟩
theorem sound20 : r20.Sound := confirm (p := r20)
theorem miss20 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨293837,0,-279110,-212904,-314596,437190,26199,-56984,55961590393⟩ v ∨
    Row.Holds ⟨17,0,0,23,-8,-1,2,-15,-975660⟩ v ∨
    Row.Holds ⟨0,0,0,-270,0,0,-3915,0,766853325⟩ v ∨
    Row.Holds ⟨-17,0,0,-23,8,0,-2,15,67344276⟩ v :=
  deriveRows (r20.omitted v hc h sound20 rfl)
def r23 : Round := ⟨⟨116,28,79,0,22,24,10,22,19⟩,false,188,15,28,20,9088,2987,193140,2786,173908,40574,308664,⟨1071844,1404330,2523861,2628528,2130690,2800562⟩⟩
theorem sound23 : r23.Sound := confirm (p := r23)
theorem miss23 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨299946,0,-332486,-250422,-374904,520982,23519,-70198,67076461884⟩ v ∨
    Row.Holds ⟨15,0,0,24,-5,-1,-2,-14,-1116172⟩ v ∨
    Row.Holds ⟨0,0,0,-42,0,0,-754,0,5533374⟩ v ∨
    Row.Holds ⟨-15,0,0,-24,5,0,2,14,65911936⟩ v :=
  deriveRows (r23.omitted v hc h sound23 rfl)
def r26 : Round := ⟨⟨118,29,80,0,31,26,11,31,24⟩,false,178,75,9,4,15825,3135,206570,2929,186441,39597,2099052,⟨1055075,1383587,2835881,2660444,2136509,2948187⟩⟩
theorem sound26 : r26.Sound := confirm (p := r26)
theorem miss26 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨870723,0,-328512,-247335,-366937,518433,22548,-70020,66099157408⟩ v ∨
    Row.Holds ⟨75,0,0,26,-2,-1,5,-15,-1199261⟩ v ∨
    Row.Holds ⟨0,0,0,-10,0,0,-350,0,791150⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,2,0,-5,15,65732883⟩ v :=
  deriveRows (r26.omitted v hc h sound26 rfl)
def r29 : Round := ⟨⟨118,29,80,0,25,26,9,25,20⟩,false,181,75,23,11,10376,3135,206570,2929,186441,40215,2133180,⟨1071755,1405835,2636253,2703089,2088240,2837310⟩⟩
theorem sound29 : r29.Sound := confirm (p := r29)
theorem miss29 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨882945,0,-334080,-251664,-375511,527220,26621,-68806,67216671775⟩ v ∨
    Row.Holds ⟨75,0,0,26,-6,-1,-1,-17,-1199731⟩ v ∨
    Row.Holds ⟨0,0,0,-24,0,0,-696,0,2987712⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,6,0,1,17,65733353⟩ v :=
  deriveRows (r29.omitted v hc h sound29 rfl)
def r32 : Round := ⟨⟨118,29,80,0,28,25,14,28,22⟩,false,180,83,21,17,12192,3135,206570,2929,186441,40009,2420840,⟨1066195,1398419,2742557,2647452,2285611,2901084⟩⟩
theorem sound32 : r32.Sound := confirm (p := r32)
theorem miss32 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨899907,0,-332224,-248808,-373659,524291,24922,-78258,66830321737⟩ v ∨
    Row.Holds ⟨83,0,0,25,-3,-1,3,-11,-1199922⟩ v ∨
    Row.Holds ⟨0,0,0,-36,0,0,-704,0,4827240⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,3,0,-3,11,65733544⟩ v :=
  deriveRows (r32.omitted v hc h sound32 rfl)
def r35 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,178,94,7,1,15825,3135,206570,2929,186441,39597,2823465,⟨1255712,1383587,2397628,2619444,2361137,2636125⟩⟩
theorem sound35 : r35.Sound := confirm (p := r35)
theorem miss35 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨898653,0,-127875,110441,-16681,162060,-15766,-18872,17339093473⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1102392⟩ v ∨
    Row.Holds ⟨0,0,0,-4,0,0,-256,0,253168⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65636014⟩ v :=
  deriveRows (r35.omitted v hc h sound35 rfl)
def r38 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,176,94,7,3,19459,3135,206570,2929,186441,39185,2793075,⟨1242540,1368755,2372410,2591436,2335725,2607541⟩⟩
theorem sound38 : r38.Sound := confirm (p := r38)
theorem miss38 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨890315,0,-126215,109609,-16105,159910,-16084,-18584,17077298295⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1102448⟩ v ∨
    Row.Holds ⟨0,0,0,-8,0,0,-256,0,622624⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65636070⟩ v :=
  deriveRows (r38.omitted v hc h sound38 rfl)
def r41 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,176,94,8,6,19459,3135,206570,2929,186441,39185,2793075,⟨1242540,1368755,2372410,2591436,2335725,2607541⟩⟩
theorem sound41 : r41.Sound := confirm (p := r41)
theorem miss41 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨890315,0,-126215,109609,-16105,159910,-16084,-18584,17072674465⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1102566⟩ v ∨
    Row.Holds ⟨0,0,0,-14,0,0,-288,0,1225791⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65636188⟩ v :=
  deriveRows (r41.omitted v hc h sound41 rfl)
def r44 : Round := ⟨⟨118,29,107,9,30,25,8,30,25⟩,false,180,94,19,17,12192,3135,206570,2929,186441,40009,2853855,⟨1268884,1398419,2502504,2647452,2344703,2312489⟩⟩
theorem sound44 : r44.Sound := confirm (p := r44)
theorem miss44 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨906991,0,-129535,111273,-25118,164210,-15088,-17323,17563086281⟩ v ∨
    Row.Holds ⟨94,0,0,34,-9,-10,-4,-8,-1103282⟩ v ∨
    Row.Holds ⟨0,0,0,-36,0,0,-680,0,4388400⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,9,9,4,8,65636904⟩ v :=
  deriveRows (r44.omitted v hc h sound44 rfl)
def r47 : Round := ⟨⟨118,29,80,0,26,26,10,26,24⟩,false,173,75,5,5,24908,3135,206570,2929,186441,38567,2042172,⟨1027275,1346507,2565021,2589369,2039046,2868487⟩⟩
theorem sound47 : r47.Sound := confirm (p := r47)
theorem miss47 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨850353,0,-319232,-240120,-356252,503788,24348,-66749,64210646794⟩ v ∨
    Row.Holds ⟨75,0,0,26,-2,-1,0,-16,-1199118⟩ v ∨
    Row.Holds ⟨0,0,0,-12,0,0,-180,0,896616⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,2,0,0,16,65732740⟩ v :=
  deriveRows (r47.omitted v hc h sound47 rfl)
def r50 : Round := ⟨⟨118,29,80,0,25,26,9,25,20⟩,false,174,83,7,7,23092,3135,206570,2929,186441,38773,2343200,⟨1032835,1353923,2540325,2603584,2010561,2731498⟩⟩
theorem sound50 : r50.Sound := confirm (p := r50)
theorem miss50 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨874959,0,-321088,-241563,-360552,506717,24486,-66118,64585720410⟩ v ∨
    Row.Holds ⟨83,0,0,26,-6,-1,-1,-17,-1199215⟩ v ∨
    Row.Holds ⟨0,0,0,-16,0,0,-232,0,1477760⟩ v ∨
    Row.Holds ⟨-83,0,0,-26,6,0,1,17,65732837⟩ v :=
  deriveRows (r50.omitted v hc h sound50 rfl)
def r53 : Round := ⟨⟨118,29,80,0,29,25,14,29,20⟩,false,180,83,19,9,12192,3135,206570,2929,186441,40009,2420840,⟨1066195,1398419,2783172,2647452,2285611,2822194⟩⟩
theorem sound53 : r53.Sound := confirm (p := r53)
theorem miss53 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨899907,0,-332224,-248808,-374787,524291,24316,-78258,66840404005⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,4,-11,-1199670⟩ v ∨
    Row.Holds ⟨0,0,0,-20,0,0,-660,0,2438000⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-4,11,65733292⟩ v :=
  deriveRows (r53.omitted v hc h sound53 rfl)
def r56 : Round := ⟨⟨118,29,80,0,25,25,14,25,20⟩,false,174,83,11,5,23092,3135,206570,2929,186441,38773,2343200,⟨1032835,1353923,2540325,2563428,2212465,2731498⟩⟩
theorem sound56 : r56.Sound := confirm (p := r56)
theorem miss56 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨874959,0,-321088,-240180,-361935,506717,23103,-75540,64584053171⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,0,-11,-1199258⟩ v ∨
    Row.Holds ⟨0,0,0,-12,0,0,-348,0,1662480⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,0,11,65732880⟩ v :=
  deriveRows (r56.omitted v hc h sound56 rfl)
def r59 : Round := ⟨⟨118,29,107,9,29,25,8,29,19⟩,false,180,94,23,19,12192,3135,206570,2929,186441,40009,2853855,⟨1268884,1398419,2462545,2647452,2344703,2084552⟩⟩
theorem sound59 : r59.Sound := confirm (p := r59)
theorem miss59 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨906991,0,-129535,111273,-37235,164210,-15138,-17323,17556004688⟩ v ∨
    Row.Holds ⟨94,0,0,34,-15,-10,-5,-8,-1103459⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-792,0,5851200⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,15,9,5,8,65637081⟩ v :=
  deriveRows (r59.omitted v hc h sound59 rfl)
def r62 : Round := ⟨⟨118,29,80,0,27,25,12,27,20⟩,false,174,83,9,11,23092,3135,206570,2929,186441,38773,2343200,⟨1032835,1353923,2617736,2563428,2130800,2731498⟩⟩
theorem sound62 : r62.Sound := confirm (p := r62)
theorem miss62 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨874959,0,-321088,-240180,-361935,506717,23238,-71421,64578624951⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-13,-1199398⟩ v ∨
    Row.Holds ⟨0,0,0,-24,0,0,-310,0,2770800⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,13,65733020⟩ v :=
  deriveRows (r62.omitted v hc h sound62 rfl)
def r65 : Round := ⟨⟨118,29,80,0,27,25,11,27,20⟩,false,180,83,24,19,12192,3135,206570,2929,186441,40009,2420840,⟨1066195,1398419,2702192,2647452,2159569,2822194⟩⟩
theorem sound65 : r65.Sound := confirm (p := r65)
theorem miss65 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨899907,0,-332224,-248808,-374787,524291,25278,-72243,66826440864⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-14,-1200019⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-775,0,6095000⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,14,65733641⟩ v :=
  deriveRows (r65.omitted v hc h sound65 rfl)
def r68 : Round := ⟨⟨118,29,80,0,27,25,11,27,20⟩,false,174,83,11,11,23092,3135,206570,2929,186441,38773,2343200,⟨1032835,1353923,2617736,2563428,2090389,2731498⟩⟩
theorem sound68 : r68.Sound := confirm (p := r68)
theorem miss68 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨874959,0,-321088,-240180,-361935,506717,23238,-69783,64576531209⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-14,-1199452⟩ v ∨
    Row.Holds ⟨0,0,0,-24,0,0,-372,0,3324960⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,14,65733074⟩ v :=
  deriveRows (r68.omitted v hc h sound68 rfl)
def r71 : Round := ⟨⟨118,29,80,0,27,25,9,27,20⟩,false,173,83,13,11,24908,3135,206570,2929,186441,38567,2330260,⟨1027275,1346507,2603660,2549424,1999464,2716382⟩⟩
theorem sound71 : r71.Sound := confirm (p := r71)
theorem miss71 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨870801,0,-319232,-238742,-359793,503788,22898,-67112,64195682798⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-16,-1199506⟩ v ∨
    Row.Holds ⟨0,0,0,-24,0,0,-434,0,4184208⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,16,65733128⟩ v :=
  deriveRows (r71.omitted v hc h sound71 rfl)
def r74 : Round := ⟨⟨118,29,80,0,27,25,8,27,20⟩,false,173,83,17,11,24908,3135,206570,2929,186441,38567,2330260,⟨1027275,1346507,2603660,2549424,1960261,2716382⟩⟩
theorem sound74 : r74.Sound := confirm (p := r74)
theorem miss74 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨870801,0,-319232,-238742,-359793,503788,22898,-66476,64191517562⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-17,-1199614⟩ v ∨
    Row.Holds ⟨0,0,0,-24,0,0,-558,0,5379696⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,17,65733236⟩ v :=
  deriveRows (r74.omitted v hc h sound74 rfl)
def r77 : Round := ⟨⟨118,29,80,0,27,25,7,27,20⟩,false,173,83,25,11,24908,3135,206570,2929,186441,38567,2330260,⟨1027275,1346507,2603660,2549424,1921462,2716382⟩⟩
theorem sound77 : r77.Sound := confirm (p := r77)
theorem miss77 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨870801,0,-319232,-238742,-359793,503788,22898,-66244,64183187090⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-18,-1199830⟩ v ∨
    Row.Holds ⟨0,0,0,-24,0,0,-806,0,7770672⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,18,65733452⟩ v :=
  deriveRows (r77.omitted v hc h sound77 rfl)
def r80 : Round := ⟨⟨118,28,80,0,26,25,8,26,20⟩,false,175,75,13,13,28512,3045,199955,2842,180264,38367,2010918,⟨1022714,1336958,2545355,2531006,1943088,2691975⟩⟩
theorem sound80 : r80.Sound := confirm (p := r80)
theorem miss80 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨866607,0,-314244,-234873,-352804,494508,24018,-64321,63251078785⟩ v ∨
    Row.Holds ⟨75,0,0,25,-5,-1,1,-17,-1199534⟩ v ∨
    Row.Holds ⟨0,0,0,-28,0,0,-420,0,5587960⟩ v ∨
    Row.Holds ⟨-75,0,0,-25,5,0,-1,17,65733156⟩ v :=
  deriveRows (r80.omitted v hc h sound80 rfl)
def r83 : Round := ⟨⟨118,28,80,0,25,25,7,25,20⟩,false,177,75,11,21,24932,3045,199955,2842,180264,38773,2033082,⟨1033674,1351530,2534144,2558522,1925552,2721613⟩⟩
theorem sound83 : r83.Sound := confirm (p := r83)
theorem miss83 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨874893,0,-317856,-237667,-356956,500192,24378,-64944,63983703491⟩ v ∨
    Row.Holds ⟨75,0,0,25,-5,-1,0,-18,-1199658⟩ v ∨
    Row.Holds ⟨0,0,0,-44,0,0,-348,0,6581520⟩ v ∨
    Row.Holds ⟨-75,0,0,-25,5,0,0,18,65733280⟩ v :=
  deriveRows (r83.omitted v hc h sound83 rfl)
def r86 : Round := ⟨⟨118,28,80,0,25,25,7,25,20⟩,false,177,75,15,21,24932,3045,199955,2842,180264,38773,2033082,⟨1033674,1351530,2534144,2558522,1925552,2721613⟩⟩
theorem sound86 : r86.Sound := confirm (p := r86)
theorem miss86 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨874893,0,-317856,-237667,-356956,500192,24378,-64944,63979826191⟩ v ∨
    Row.Holds ⟨75,0,0,25,-5,-1,0,-18,-1199758⟩ v ∨
    Row.Holds ⟨0,0,0,-44,0,0,-464,0,8775360⟩ v ∨
    Row.Holds ⟨-75,0,0,-25,5,0,0,18,65733380⟩ v :=
  deriveRows (r86.omitted v hc h sound86 rfl)
def r89 : Round := ⟨⟨118,29,107,9,28,25,7,28,19⟩,false,179,94,17,7,14009,3135,206570,2929,186441,39803,2838660,⟨1262298,1391003,2410237,2633448,2291001,2073314⟩⟩
theorem sound89 : r89.Sound := confirm (p := r89)
theorem miss89 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨902822,0,-128705,110857,-36911,163135,-15607,-15780,17448673958⟩ v ∨
    Row.Holds ⟨94,0,0,34,-15,-10,-6,-9,-1102900⟩ v ∨
    Row.Holds ⟨0,0,0,-16,0,0,-576,0,2017008⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,15,9,6,9,65636522⟩ v :=
  deriveRows (r89.omitted v hc h sound89 rfl)
def r92 : Round := ⟨⟨118,29,80,0,30,25,14,30,20⟩,false,180,83,14,14,12192,3135,206570,2929,186441,40009,2420840,⟨1066195,1398419,2824222,2647452,2285611,2822194⟩⟩
theorem sound92 : r92.Sound := confirm (p := r92)
theorem miss92 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨899907,0,-332224,-248808,-374787,524291,23275,-78258,66839283753⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,5,-11,-1199698⟩ v ∨
    Row.Holds ⟨0,0,0,-30,0,0,-510,0,2742750⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-5,11,65733320⟩ v :=
  deriveRows (r92.omitted v hc h sound92 rfl)
def r95 : Round := ⟨⟨118,29,107,9,29,25,7,29,25⟩,false,174,94,7,9,23092,3135,206570,2929,186441,38773,2762685,⟨1229368,1353923,2385793,2563428,2229651,2237843⟩⟩
theorem sound95 : r95.Sound := confirm (p := r95)
theorem miss95 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨881977,0,-124555,108777,-23372,157760,-16230,-15180,16810857728⟩ v ∨
    Row.Holds ⟨94,0,0,34,-9,-10,-5,-9,-1102625⟩ v ∨
    Row.Holds ⟨0,0,0,-20,0,0,-264,0,1847200⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,9,9,5,9,65636247⟩ v :=
  deriveRows (r95.omitted v hc h sound95 rfl)
def r98 : Round := ⟨⟨118,29,80,0,31,25,14,31,20⟩,false,180,83,14,14,12192,3135,206570,2929,186441,40009,2420840,⟨1066195,1398419,2865533,2647452,2285611,2822194⟩⟩
theorem sound98 : r98.Sound := confirm (p := r98)
theorem miss98 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨899907,0,-332224,-248808,-374787,524291,21973,-78258,66838163501⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,6,-11,-1199726⟩ v ∨
    Row.Holds ⟨0,0,0,-30,0,0,-525,0,2742750⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-6,11,65733348⟩ v :=
  deriveRows (r98.omitted v hc h sound98 rfl)
def r101 : Round := ⟨⟨118,29,80,0,25,26,8,25,20⟩,false,180,83,19,19,12192,3135,206570,2929,186441,40009,2420840,⟨1066195,1398419,2622549,2688874,2036442,2822194⟩⟩
theorem sound101 : r101.Sound := confirm (p := r101)
theorem miss101 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨899907,0,-332224,-250221,-373374,524291,26316,-67730,66834122592⟩ v ∨
    Row.Holds ⟨83,0,0,26,-6,-1,-1,-18,-1199827⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-580,0,4876000⟩ v ∨
    Row.Holds ⟨-83,0,0,-26,6,0,1,18,65733449⟩ v :=
  deriveRows (r101.omitted v hc h sound101 rfl)
def r104 : Round := ⟨⟨118,29,80,0,27,25,10,27,20⟩,false,173,83,13,11,24908,3135,206570,2929,186441,38567,2330260,⟨1027275,1346507,2603660,2549424,2039046,2716382⟩⟩
theorem sound104 : r104.Sound := confirm (p := r104)
theorem miss104 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨870801,0,-319232,-238742,-359793,503788,22898,-68127,64195682798⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-15,-1199506⟩ v ∨
    Row.Holds ⟨0,0,0,-24,0,0,-434,0,4184208⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,15,65733128⟩ v :=
  deriveRows (r104.omitted v hc h sound104 rfl)
def r107 : Round := ⟨⟨118,28,80,0,26,25,7,26,20⟩,false,175,75,19,13,28512,3045,199955,2842,180264,38367,2010918,⟨1022714,1336958,2545355,2531006,1904624,2691975⟩⟩
theorem sound107 : r107.Sound := confirm (p := r107)
theorem miss107 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨866607,0,-314244,-234873,-352804,494508,24018,-64224,63245093533⟩ v ∨
    Row.Holds ⟨75,0,0,25,-5,-1,1,-18,-1199690⟩ v ∨
    Row.Holds ⟨0,0,0,-28,0,0,-600,0,7982800⟩ v ∨
    Row.Holds ⟨-75,0,0,-25,5,0,-1,18,65733312⟩ v :=
  deriveRows (r107.omitted v hc h sound107 rfl)
def r110 : Round := ⟨⟨118,29,107,9,28,25,7,28,19⟩,false,176,94,19,19,19459,3135,206570,2929,186441,39185,2793075,⟨1242540,1368755,2372410,2591436,2254191,2039600⟩⟩
theorem sound110 : r110.Sound := confirm (p := r110)
theorem miss110 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨890315,0,-126215,109609,-35939,159910,-16084,-15420,17043755935⟩ v ∨
    Row.Holds ⟨94,0,0,34,-15,-10,-6,-9,-1103304⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-640,0,7782800⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,15,9,6,9,65636926⟩ v :=
  deriveRows (r110.omitted v hc h sound110 rfl)
def r113 : Round := ⟨⟨118,28,107,9,29,25,7,29,13⟩,false,177,94,9,44,24932,3045,199955,2842,180264,38773,2738685,⟨1231197,1351530,2379096,2558522,2223088,1795978⟩⟩
theorem sound113 : r113.Sound := confirm (p := r113)
theorem miss113 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨905977,0,-120333,111290,-51689,151235,-14439,-13523,15924503529⟩ v ∨
    Row.Holds ⟨94,0,0,34,-21,-10,-5,-9,-1103708⟩ v ∨
    Row.Holds ⟨0,0,0,-90,0,0,-330,0,11218500⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,21,9,5,9,65637330⟩ v :=
  deriveRows (r113.omitted v hc h sound113 rfl)
def r116 : Round := ⟨⟨75,18,49,0,26,18,7,26,18⟩,false,276,64,53,143,56643,1273,53181,1143,45192,37023,1849020,⟨596430,787005,1850782,1590278,1227131,1803739⟩⟩
theorem sound116 : r116.Sound := confirm (p := r116)
theorem miss116 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨520452,0,-190575,-136859,-213461,314325,35680,-44106,36863821784⟩ v ∨
    Row.Holds ⟨64,0,0,18,0,-1,8,-11,-1096565⟩ v ∨
    Row.Holds ⟨0,0,0,-288,0,0,-1620,0,440440416⟩ v ∨
    Row.Holds ⟨-64,0,0,-18,0,0,-8,11,71266240⟩ v :=
  deriveRows (r116.omitted v hc h sound116 rfl)
def r119 : Round := ⟨⟨118,29,80,0,25,26,12,25,24⟩,false,180,75,14,4,12192,3135,206570,2929,186441,40009,2121804,⟨1066195,1398419,2622549,2688874,2201294,2980067⟩⟩
theorem sound119 : r119.Sound := confirm (p := r119)
theorem miss119 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨878871,0,-332224,-250221,-371211,524291,26316,-72546,66854327137⟩ v ∨
    Row.Holds ⟨75,0,0,26,-2,-1,-1,-14,-1199322⟩ v ∨
    Row.Holds ⟨0,0,0,-10,0,0,-435,0,914250⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,2,0,1,14,65732944⟩ v :=
  deriveRows (r119.omitted v hc h sound119 rfl)
def r122 : Round := ⟨⟨118,29,80,0,29,25,14,29,22⟩,false,180,83,23,15,12192,3135,206570,2929,186441,40009,2420840,⟨1066195,1398419,2783172,2647452,2285611,2901084⟩⟩
theorem sound122 : r122.Sound := confirm (p := r122)
theorem miss122 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨899907,0,-332224,-248808,-373659,524291,24316,-78258,66828801395⟩ v ∨
    Row.Holds ⟨83,0,0,25,-3,-1,4,-11,-1199960⟩ v ∨
    Row.Holds ⟨0,0,0,-32,0,0,-792,0,4680960⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,3,0,-4,11,65733582⟩ v :=
  deriveRows (r122.omitted v hc h sound122 rfl)
def r125 : Round := ⟨⟨126,30,87,0,21,26,10,21,25⟩,false,172,127,23,25,5133,3472,243536,3255,221030,40579,4217116,⟨1188566,1550231,2661048,2882516,2304556,3243654⟩⟩
theorem sound125 : r125.Sound := confirm (p := r125)
theorem miss125 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨936417,0,-361665,-277231,-401717,556605,18573,-71304,73467264009⟩ v ∨
    Row.Holds ⟨127,0,0,26,-1,-1,-5,-16,-1000141⟩ v ∨
    Row.Holds ⟨0,0,0,-52,0,0,-600,0,3201744⟩ v ∨
    Row.Holds ⟨-127,0,0,-26,1,0,5,16,64485195⟩ v :=
  deriveRows (r125.omitted v hc h sound125 rfl)
def r128 : Round := ⟨⟨117,28,80,0,22,26,9,22,18⟩,false,147,75,5,7,80187,3016,196533,2814,177072,32508,1700622,⟨869274,1132950,2032112,2178468,1677262,2211665⟩⟩
theorem sound128 : r128.Sound := confirm (p := r128)
theorem miss128 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨737478,0,-263676,-200310,-293261,410844,16324,-51430,53149684559⟩ v ∨
    Row.Holds ⟨75,0,0,26,-8,-1,-4,-17,-1068071⟩ v ∨
    Row.Holds ⟨0,0,0,-16,0,0,-156,0,3848880⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,8,0,4,17,65732764⟩ v :=
  deriveRows (r128.omitted v hc h sound128 rfl)
def r131 : Round := ⟨⟨117,28,80,0,24,25,9,24,23⟩,false,185,76,14,18,12509,3016,196533,2814,177072,40184,2158534,⟨1077514,1409818,2600714,2667050,2090778,2957328⟩⟩
theorem sound131 : r131.Sound := confirm (p := r131)
theorem miss131 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨895450,0,-332304,-252632,-370646,517776,26152,-66672,67189482813⟩ v ∨
    Row.Holds ⟨76,0,0,25,-2,-1,-1,-16,-1068569⟩ v ∨
    Row.Holds ⟨0,0,0,-38,0,0,-420,0,3564495⟩ v ∨
    Row.Holds ⟨-76,0,0,-25,2,0,1,16,65733262⟩ v :=
  deriveRows (r131.omitted v hc h sound131 rfl)
def r134 : Round := ⟨⟨118,29,80,0,24,27,13,24,25⟩,false,172,65,9,19,26725,3135,206570,2929,186441,38361,1690731,⟨1021715,1339091,2475108,2615126,2147504,2890424⟩⟩
theorem sound134 : r134.Sound := confirm (p := r134)
theorem miss134 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨802734,0,-317376,-240288,-352020,500859,24935,-69432,63814971718⟩ v ∨
    Row.Holds ⟨65,0,0,27,-2,-1,-3,-14,-1199557⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-280,0,5344600⟩ v ∨
    Row.Holds ⟨-65,0,0,-27,2,0,3,14,65733179⟩ v :=
  deriveRows (r134.omitted v hc h sound134 rfl)
def r137 : Round := ⟨⟨118,29,107,9,31,25,8,31,31⟩,false,174,94,12,10,23092,3135,206570,2929,186441,38773,2762685,⟨1229368,1353923,2463954,2563428,2269781,2464825⟩⟩
theorem sound137 : r137.Sound := confirm (p := r137)
theorem miss137 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨881977,0,-124555,108777,-17716,157760,-16845,-16537,16802366441⟩ v ∨
    Row.Holds ⟨94,0,0,34,-3,-10,-3,-8,-1102844⟩ v ∨
    Row.Holds ⟨0,0,0,-22,0,0,-455,0,3301870⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,3,9,3,8,65636466⟩ v :=
  deriveRows (r137.omitted v hc h sound137 rfl)
def r140 : Round := ⟨⟨117,28,80,0,22,26,9,22,18⟩,false,169,75,5,7,41005,3016,196533,2814,177072,36952,1944426,⟨989834,1293242,2316022,2485544,1916666,2528575⟩⟩
theorem sound140 : r140.Sound := confirm (p := r140)
theorem miss140 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨826974,0,-303408,-231550,-338647,472752,21714,-59306,61289574493⟩ v ∨
    Row.Holds ⟨75,0,0,26,-8,-1,-4,-17,-1068071⟩ v ∨
    Row.Holds ⟨0,0,0,-16,0,0,-156,0,1968144⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,8,0,4,17,65732764⟩ v :=
  deriveRows (r140.omitted v hc h sound140 rfl)
def r143 : Round := ⟨⟨104,26,71,0,25,23,8,25,15⟩,false,191,17,26,26,42079,2484,144495,2301,128700,37254,339481,⟨886672,1165782,2283837,2235528,1733702,2252092⟩⟩
theorem sound143 : r143.Sound := confirm (p := r143)
theorem miss143 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨293837,0,-279110,-212904,-314596,437190,26199,-56984,56162761993⟩ v ∨
    Row.Holds ⟨17,0,0,23,-8,-1,2,-15,-970260⟩ v ∨
    Row.Holds ⟨0,0,0,-54,0,0,-783,0,30674133⟩ v ∨
    Row.Holds ⟨-17,0,0,-23,8,0,-2,15,67338876⟩ v :=
  deriveRows (r143.omitted v hc h sound143 rfl)
def r146 : Round := ⟨⟨118,29,80,0,25,27,12,25,25⟩,false,168,65,5,7,33991,3135,206570,2929,186441,37537,1652687,⟨999475,1309427,2458101,2557418,2060306,2825840⟩⟩
theorem sound146 : r146.Sound := confirm (p := r146)
theorem miss146 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨787218,0,-309952,-234492,-343496,489143,24243,-65943,62314596959⟩ v ∨
    Row.Holds ⟨65,0,0,27,-2,-1,-2,-15,-1199168⟩ v ∨
    Row.Holds ⟨0,0,0,-16,0,0,-174,0,1631472⟩ v ∨
    Row.Holds ⟨-65,0,0,-27,2,0,2,15,65732790⟩ v :=
  deriveRows (r146.omitted v hc h sound146 rfl)
def r149 : Round := ⟨⟨118,29,80,0,25,27,12,25,25⟩,false,171,65,7,7,28542,3135,206570,2929,186441,38155,1681220,⟨1016155,1331675,2499213,2600699,2095553,2874278⟩⟩
theorem sound149 : r149.Sound := confirm (p := r149)
theorem miss149 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨798855,0,-315520,-238839,-349889,497930,25176,-67179,63449009480⟩ v ∨
    Row.Holds ⟨65,0,0,27,-2,-1,-2,-15,-1199222⟩ v ∨
    Row.Holds ⟨0,0,0,-16,0,0,-232,0,1826560⟩ v ∨
    Row.Holds ⟨-65,0,0,-27,2,0,2,15,65732844⟩ v :=
  deriveRows (r149.omitted v hc h sound149 rfl)
def r152 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,176,94,14,19,19459,3135,206570,2929,186441,39185,2793075,⟨1242540,1368755,2372410,2591436,2335725,2607541⟩⟩
theorem sound152 : r152.Sound := confirm (p := r152)
theorem miss152 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨890315,0,-126215,109609,-16105,159910,-16084,-18584,17050417385⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1103134⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-480,0,5837100⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65636756⟩ v :=
  deriveRows (r152.omitted v hc h sound152 rfl)
def r155 : Round := ⟨⟨118,29,107,9,28,25,7,28,19⟩,false,173,94,13,7,24908,3135,206570,2929,186441,38567,2747490,⟨1222782,1346507,2334583,2549424,2217381,2005886⟩⟩
theorem sound155 : r155.Sound := confirm (p := r155)
theorem miss155 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨877808,0,-123725,108361,-34967,156685,-16561,-15060,16675744504⟩ v ∨
    Row.Holds ⟨94,0,0,34,-15,-10,-6,-9,-1102764⟩ v ∨
    Row.Holds ⟨0,0,0,-16,0,0,-448,0,2789472⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,15,9,6,9,65636386⟩ v :=
  deriveRows (r155.omitted v hc h sound155 rfl)
def r158 : Round := ⟨⟨118,29,80,0,25,26,9,25,20⟩,false,180,83,19,24,12192,3135,206570,2929,186441,40009,2420840,⟨1066195,1398419,2622549,2688874,2077143,2822194⟩⟩
theorem sound158 : r158.Sound := confirm (p := r158)
theorem miss158 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨899907,0,-332224,-250221,-373374,524291,26316,-68422,66829121467⟩ v ∨
    Row.Holds ⟨83,0,0,26,-6,-1,-1,-17,-1199952⟩ v ∨
    Row.Holds ⟨0,0,0,-50,0,0,-580,0,6095000⟩ v ∨
    Row.Holds ⟨-83,0,0,-26,6,0,1,17,65733574⟩ v :=
  deriveRows (r158.omitted v hc h sound158 rfl)
def r161 : Round := ⟨⟨118,29,80,0,25,27,10,25,25⟩,false,174,65,14,19,23092,3135,206570,2929,186441,38773,1709753,⟨1032835,1353923,2540325,2643980,2050359,2922716⟩⟩
theorem sound161 : r161.Sound := confirm (p := r161)
theorem miss161 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨810492,0,-321088,-243186,-356282,506717,26109,-65520,64566489002⟩ v ∨
    Row.Holds ⟨65,0,0,27,-2,-1,-2,-17,-1199711⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-435,0,6927000⟩ v ∨
    Row.Holds ⟨-65,0,0,-27,2,0,2,17,65733333⟩ v :=
  deriveRows (r161.omitted v hc h sound161 rfl)
def r164 : Round := ⟨⟨118,29,80,0,27,25,12,27,20⟩,false,174,83,24,29,23092,3135,206570,2929,186441,38773,2343200,⟨1032835,1353923,2617736,2563428,2130800,2731498⟩⟩
theorem sound164 : r164.Sound := confirm (p := r164)
theorem miss164 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨874959,0,-321088,-240180,-361935,506717,23238,-71421,64544078208⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-13,-1200289⟩ v ∨
    Row.Holds ⟨0,0,0,-60,0,0,-775,0,17317500⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,13,65733911⟩ v :=
  deriveRows (r164.omitted v hc h sound164 rfl)
def r167 : Round := ⟨⟨118,29,80,0,27,25,10,27,20⟩,false,173,83,24,29,24908,3135,206570,2929,186441,38567,2330260,⟨1027275,1346507,2603660,2549424,2039046,2716382⟩⟩
theorem sound167 : r167.Sound := confirm (p := r167)
theorem miss167 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨870801,0,-319232,-238742,-359793,503788,22898,-68127,64165484837⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-15,-1200289⟩ v ∨
    Row.Holds ⟨0,0,0,-60,0,0,-775,0,18679500⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,15,65733911⟩ v :=
  deriveRows (r167.omitted v hc h sound167 rfl)
def r170 : Round := ⟨⟨116,28,79,0,22,24,10,22,19⟩,false,178,15,28,20,26809,2987,193140,2786,173908,38564,292344,⟨1018124,1332830,2396671,2494968,2021490,2656602⟩⟩
theorem sound170 : r170.Sound := confirm (p := r170)
theorem miss170 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨286116,0,-314706,-236602,-354454,493122,21169,-66418,63442851404⟩ v ∨
    Row.Holds ⟨15,0,0,24,-5,-1,-2,-14,-1116172⟩ v ∨
    Row.Holds ⟨0,0,0,-42,0,0,-754,0,16325463⟩ v ∨
    Row.Holds ⟨-15,0,0,-24,5,0,2,14,65911936⟩ v :=
  deriveRows (r170.omitted v hc h sound170 rfl)
def r173 : Round := ⟨⟨118,29,80,0,27,25,8,27,20⟩,false,179,83,39,29,14009,3135,206570,2929,186441,39803,2407900,⟨1060635,1391003,2688116,2633448,2025559,2807078⟩⟩
theorem sound173 : r173.Sound := confirm (p := r173)
theorem miss173 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨895749,0,-330368,-247370,-372645,521362,24938,-68762,66420924848⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-17,-1200694⟩ v ∨
    Row.Holds ⟨0,0,0,-60,0,0,-1240,0,16808400⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,17,65734316⟩ v :=
  deriveRows (r173.omitted v hc h sound173 rfl)
def r176 : Round := ⟨⟨118,29,80,0,27,25,9,27,20⟩,false,179,83,34,29,14009,3135,206570,2929,186441,39803,2407900,⟨1060635,1391003,2688116,2633448,2066046,2807078⟩⟩
theorem sound176 : r176.Sound := confirm (p := r176)
theorem miss176 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨895749,0,-330368,-247370,-372645,521362,24938,-69446,66426298253⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-16,-1200559⟩ v ∨
    Row.Holds ⟨0,0,0,-60,0,0,-1085,0,14707350⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,16,65734181⟩ v :=
  deriveRows (r176.omitted v hc h sound176 rfl)
def r179 : Round := ⟨⟨118,28,107,9,29,25,8,29,13⟩,false,176,94,27,33,26722,3045,199955,2842,180264,38570,2723860,⟨1224700,1344244,2366538,2544764,2251020,1786114⟩⟩
theorem sound179 : r179.Sound := confirm (p := r179)
theorem miss179 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨901720,0,-119544,110860,-51320,150220,-14624,-14816,15791634010⟩ v ∨
    Row.Holds ⟨94,0,0,34,-21,-10,-5,-8,-1104001⟩ v ∨
    Row.Holds ⟨0,0,0,-68,0,0,-924,0,25437440⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,21,9,5,8,65637623⟩ v :=
  deriveRows (r179.omitted v hc h sound179 rfl)
def r182 : Round := ⟨⟨110,26,75,0,23,22,9,23,20⟩,false,195,10,62,41,23830,2646,161910,2457,144846,39312,183651,⟨988026,1293188,2401451,2387635,1940296,2651995⟩⟩
theorem sound182 : r182.Sound := confirm (p := r182)
theorem miss182 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨209469,0,-305162,-229583,-342984,476658,25496,-63717,61513153454⟩ v ∨
    Row.Holds ⟨10,0,0,22,-2,-1,1,-13,-1044379⟩ v ∨
    Row.Holds ⟨0,0,0,-84,0,0,-1701,0,63048888⟩ v ∨
    Row.Holds ⟨-10,0,0,-22,2,0,-1,13,66626569⟩ v :=
  deriveRows (r182.omitted v hc h sound182 rfl)
def r185 : Round := ⟨⟨126,30,89,0,28,21,13,28,26⟩,false,169,75,15,28,10876,3472,243536,3255,221030,39928,2048910,⟨1213625,1579025,2964858,2703407,2459157,3307767⟩⟩
theorem sound185 : r185.Sound := confirm (p := r185)
theorem miss185 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨945690,0,-365400,-285894,-404720,546840,18045,-75174,74766682272⟩ v ∨
    Row.Holds ⟨75,0,0,21,5,-1,7,-8,-643534⟩ v ∨
    Row.Holds ⟨0,0,0,-58,0,0,-512,0,5045536⟩ v ∨
    Row.Holds ⟨-75,0,0,-21,-5,0,-7,8,64128588⟩ v :=
  deriveRows (r185.omitted v hc h sound185 rfl)
def r188 : Round := ⟨⟨126,31,87,0,28,27,15,28,25⟩,false,121,127,3,7,96799,3568,251072,3348,228098,29968,3102896,⟨872760,1133160,2164961,2140257,1837342,2365636⟩⟩
theorem sound188 : r188.Sound := confirm (p := r188)
theorem miss188 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨703040,0,-260400,-197961,-285315,401760,5264,-56701,52564205072⟩ v ∨
    Row.Holds ⟨127,0,0,27,-2,-1,1,-12,-999298⟩ v ∨
    Row.Holds ⟨0,0,0,-16,0,0,-128,0,3097504⟩ v ∨
    Row.Holds ⟨-127,0,0,-27,2,0,-1,12,64484352⟩ v :=
  deriveRows (r188.omitted v hc h sound188 rfl)
def r191 : Round := ⟨⟨118,29,80,0,27,26,11,27,24⟩,false,177,75,19,9,17642,3135,206570,2929,186441,39391,2087676,⟨1049515,1376171,2659964,2646229,2124979,2932247⟩⟩
theorem sound191 : r191.Sound := confirm (p := r191)
theorem miss191 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨866649,0,-326656,-245892,-364800,515504,25656,-69615,65706447246⟩ v ∨
    Row.Holds ⟨75,0,0,26,-2,-1,1,-15,-1199614⟩ v ∨
    Row.Holds ⟨0,0,0,-20,0,0,-620,0,3528000⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,2,0,-1,15,65733236⟩ v :=
  deriveRows (r191.omitted v hc h sound191 rfl)
def r194 : Round := ⟨⟨118,29,80,0,25,26,9,25,20⟩,false,180,83,14,9,12192,3135,206570,2929,186441,40009,2420840,⟨1066195,1398419,2622549,2688874,2077143,2822194⟩⟩
theorem sound194 : r194.Sound := confirm (p := r194)
theorem miss194 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨899907,0,-332224,-250221,-373374,524291,26316,-68422,66849326012⟩ v ∨
    Row.Holds ⟨83,0,0,26,-6,-1,-1,-17,-1199447⟩ v ∨
    Row.Holds ⟨0,0,0,-20,0,0,-435,0,1828500⟩ v ∨
    Row.Holds ⟨-83,0,0,-26,6,0,1,17,65733069⟩ v :=
  deriveRows (r194.omitted v hc h sound194 rfl)
def r197 : Round := ⟨⟨118,29,80,0,27,25,14,27,20⟩,false,180,83,24,14,12192,3135,206570,2929,186441,40009,2420840,⟨1066195,1398419,2702192,2647452,2285611,2822194⟩⟩
theorem sound197 : r197.Sound := confirm (p := r197)
theorem miss197 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨899907,0,-332224,-248808,-374787,524291,25278,-78258,66831842079⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-11,-1199884⟩ v ∨
    Row.Holds ⟨0,0,0,-30,0,0,-775,0,4571250⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,11,65733506⟩ v :=
  deriveRows (r197.omitted v hc h sound197 rfl)
def r200 : Round := ⟨⟨118,29,80,0,25,26,9,25,20⟩,false,180,83,9,9,12192,3135,206570,2929,186441,40009,2420840,⟨1066195,1398419,2622549,2688874,2077143,2822194⟩⟩
theorem sound200 : r200.Sound := confirm (p := r200)
theorem miss200 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨899907,0,-332224,-250221,-373374,524291,26316,-68422,66854527182⟩ v ∨
    Row.Holds ⟨83,0,0,26,-6,-1,-1,-17,-1199317⟩ v ∨
    Row.Holds ⟨0,0,0,-20,0,0,-290,0,1219000⟩ v ∨
    Row.Holds ⟨-83,0,0,-26,6,0,1,17,65732939⟩ v :=
  deriveRows (r200.omitted v hc h sound200 rfl)
def r203 : Round := ⟨⟨117,28,80,0,22,26,9,22,18⟩,false,187,75,11,15,8947,3016,196533,2814,177072,40588,2143902,⟨1088474,1424390,2548312,2736788,2112542,2787865⟩⟩
theorem sound203 : r203.Sound := confirm (p := r203)
theorem miss203 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨900198,0,-335916,-257110,-375781,523404,26124,-65750,67936009223⟩ v ∨
    Row.Holds ⟨75,0,0,26,-8,-1,-4,-17,-1068403⟩ v ∨
    Row.Holds ⟨0,0,0,-32,0,0,-312,0,1717440⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,8,0,4,17,65733096⟩ v :=
  deriveRows (r203.omitted v hc h sound203 rfl)
def r206 : Round := ⟨⟨117,28,80,0,25,25,11,25,23⟩,false,162,76,3,1,53472,3016,196533,2814,177072,35538,1899324,⟨951474,1242240,2330897,2350800,1913702,2602783⟩⟩
theorem sound206 : r206.Sound := confirm (p := r206)
theorem miss206 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨801564,0,-290766,-220110,-323059,453054,19903,-60434,58706148506⟩ v ∨
    Row.Holds ⟨76,0,0,25,-2,-1,0,-14,-1067887⟩ v ∨
    Row.Holds ⟨0,0,0,-4,0,0,-116,0,427760⟩ v ∨
    Row.Holds ⟨-76,0,0,-25,2,0,0,14,65732580⟩ v :=
  deriveRows (r206.omitted v hc h sound206 rfl)
def r209 : Round := ⟨⟨118,29,80,0,31,26,11,31,24⟩,false,178,75,39,19,15825,3135,206570,2929,186441,39597,2099052,⟨1055075,1383587,2835881,2660444,2136509,2948187⟩⟩
theorem sound209 : r209.Sound := confirm (p := r209)
theorem miss209 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨870723,0,-328512,-247335,-366937,518433,22548,-70020,66043919593⟩ v ∨
    Row.Holds ⟨75,0,0,26,-2,-1,5,-15,-1200656⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-1400,0,12658400⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,2,0,-5,15,65734278⟩ v :=
  deriveRows (r209.omitted v hc h sound209 rfl)
def r212 : Round := ⟨⟨118,29,80,0,31,25,14,31,20⟩,false,174,83,14,14,23092,3135,206570,2929,186441,38773,2343200,⟨1032835,1353923,2776577,2563428,2212465,2731498⟩⟩
theorem sound212 : r212.Sound := confirm (p := r212)
theorem miss212 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨874959,0,-321088,-240180,-361935,506717,19489,-75540,64565907407⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,6,-11,-1199726⟩ v ∨
    Row.Holds ⟨0,0,0,-30,0,0,-525,0,5195250⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-6,11,65733348⟩ v :=
  deriveRows (r212.omitted v hc h sound212 rfl)
def r215 : Round := ⟨⟨118,29,80,0,30,25,14,30,20⟩,false,174,83,14,19,23092,3135,206570,2929,186441,38773,2343200,⟨1032835,1353923,2736394,2563428,2212465,2731498⟩⟩
theorem sound215 : r215.Sound := confirm (p := r215)
theorem miss215 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨874959,0,-321088,-240180,-361935,506717,20899,-75540,64561177101⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,5,-11,-1199848⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-510,0,6927000⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-5,11,65733470⟩ v :=
  deriveRows (r215.omitted v hc h sound215 rfl)
def r218 : Round := ⟨⟨118,29,80,0,26,26,10,26,24⟩,false,179,75,29,29,14009,3135,206570,2929,186441,39803,2110428,⟨1060635,1391003,2648361,2674659,2106924,2964127⟩⟩
theorem sound218 : r218.Sound := confirm (p := r218)
theorem miss218 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨874797,0,-330368,-248778,-369074,521362,26298,-69113,66433980232⟩ v ∨
    Row.Holds ⟨75,0,0,26,-2,-1,0,-16,-1200366⟩ v ∨
    Row.Holds ⟨0,0,0,-60,0,0,-900,0,12606300⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,2,0,0,16,65733988⟩ v :=
  deriveRows (r218.omitted v hc h sound218 rfl)
def r221 : Round := ⟨⟨117,28,80,0,22,26,9,22,18⟩,false,177,75,11,15,26757,3016,196533,2814,177072,38568,2033082,⟨1033674,1351530,2419262,2597208,2003722,2643815⟩⟩
theorem sound221 : r221.Sound := confirm (p := r221)
theorem miss221 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨859518,0,-317856,-242910,-355151,495264,23674,-62170,64236729893⟩ v ∨
    Row.Holds ⟨75,0,0,26,-8,-1,-4,-17,-1068403⟩ v ∨
    Row.Holds ⟨0,0,0,-32,0,0,-312,0,5136960⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,8,0,4,17,65733096⟩ v :=
  deriveRows (r221.omitted v hc h sound221 rfl)
def r224 : Round := ⟨⟨126,31,87,0,28,27,15,28,25⟩,false,161,127,19,39,19151,3568,251072,3348,228098,38768,4050496,⟨1133760,1480960,2813281,2794657,2406422,3101876⟩⟩
theorem sound224 : r224.Sound := confirm (p := r224)
theorem miss224 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨873040,0,-347200,-266961,-384755,535680,20144,-76981,70393326400⟩ v ∨
    Row.Holds ⟨127,0,0,27,-2,-1,1,-12,-1000642⟩ v ∨
    Row.Holds ⟨0,0,0,-80,0,0,-640,0,15319200⟩ v ∨
    Row.Holds ⟨-127,0,0,-27,2,0,-1,12,64485696⟩ v :=
  deriveRows (r224.omitted v hc h sound224 rfl)
def r227 : Round := ⟨⟨113,26,80,0,23,23,9,23,22⟩,false,200,75,59,129,9470,2727,170982,2535,153270,40935,2165256,⟨1124281,1463178,2646845,2674494,2162366,3006775⟩⟩
theorem sound227 : r227.Sound := confirm (p := r227)
theorem miss227 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨904869,0,-338897,-269811,-373216,504465,27649,-60962,69227175286⟩ v ∨
    Row.Holds ⟨75,0,0,23,-1,-1,0,-14,-547827⟩ v ∨
    Row.Holds ⟨0,0,0,-260,0,0,-1620,0,73850400⟩ v ∨
    Row.Holds ⟨-75,0,0,-23,1,0,0,14,65736804⟩ v :=
  deriveRows (r227.omitted v hc h sound227 rfl)
def r230 : Round := ⟨⟨104,26,71,0,25,23,8,25,15⟩,false,167,17,26,26,80765,2484,144495,2301,128700,32862,297121,⟨781024,1024878,2012445,1966032,1522838,1977340⟩⟩
theorem sound230 : r230.Sound := confirm (p := r230)
theorem miss230 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨261533,0,-243854,-185328,-274204,381966,19311,-49736,48983429761⟩ v ∨
    Row.Holds ⟨17,0,0,23,-8,-1,2,-15,-970260⟩ v ∨
    Row.Holds ⟨0,0,0,-54,0,0,-783,0,58876227⟩ v ∨
    Row.Holds ⟨-17,0,0,-23,8,0,-2,15,67338876⟩ v :=
  deriveRows (r230.omitted v hc h sound230 rfl)
def r233 : Round := ⟨⟨118,29,80,0,29,25,14,29,20⟩,false,174,83,29,39,23092,3135,206570,2929,186441,38773,2343200,⟨1032835,1353923,2696472,2563428,2212465,2731498⟩⟩
theorem sound233 : r233.Sound := confirm (p := r233)
theorem miss233 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨874959,0,-321088,-240180,-361935,506717,22048,-75540,64523102015⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,4,-11,-1200830⟩ v ∨
    Row.Holds ⟨0,0,0,-80,0,0,-990,0,27708000⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-4,11,65734452⟩ v :=
  deriveRows (r233.omitted v hc h sound233 rfl)
def r236 : Round := ⟨⟨84,21,60,0,16,16,15,16,14⟩,false,216,35,84,194,83667,1639,77000,1491,66710,33459,754320,⟨694061,910781,1602273,1619131,1651636,1792297⟩⟩
theorem sound236 : r236.Sound := confirm (p := r236)
theorem miss236 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨416745,0,-216720,-173006,-240084,320565,16858,-65964,43938667954⟩ v ∨
    Row.Holds ⟨35,0,0,16,-2,-1,0,-1,-313772⟩ v ∨
    Row.Holds ⟨0,0,0,-390,0,0,-1700,0,1386747375⟩ v ∨
    Row.Holds ⟨-35,0,0,-16,2,0,0,1,69303808⟩ v :=
  deriveRows (r236.omitted v hc h sound236 rfl)
def r239 : Round := ⟨⟨75,18,80,10,33,21,6,33,33⟩,false,292,65,55,114,38400,1273,53181,1143,45192,39103,1995402,⟨874590,857610,1911337,1840767,1630012,1751174⟩⟩
theorem sound239 : r239.Sound := confirm (p := r239)
theorem miss239 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨546293,0,16980,229036,167799,-58417,7636,15240,-13896078839⟩ v ∨
    Row.Holds ⟨65,0,0,31,2,-11,2,-5,-811222⟩ v ∨
    Row.Holds ⟨0,0,0,-230,0,0,-2072,0,247283120⟩ v ∨
    Row.Holds ⟨-65,0,0,-31,-2,10,-2,5,70980897⟩ v :=
  deriveRows (r239.omitted v hc h sound239 rfl)
def r242 : Round := ⟨⟨125,29,90,0,12,12,12,12,38⟩,false,144,10,6,1,66812,3345,232190,3132,210395,33804,150513,⟨1051070,1357948,2014204,2017414,2066045,3219146⟩⟩
theorem sound242 : r242.Sound := confirm (p := r242)
theorem miss242 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨187527,0,-306878,-253818,-322828,447876,3210,-48631,62919670459⟩ v ∨
    Row.Holds ⟨10,0,0,12,26,-1,0,0,-333155⟩ v ∨
    Row.Holds ⟨0,0,0,-4,0,0,-112,0,935340⟩ v ∨
    Row.Holds ⟨-10,0,0,-12,-26,0,0,0,63949280⟩ v :=
  deriveRows (r242.omitted v hc h sound242 rfl)
def r245 : Round := ⟨⟨110,26,75,0,23,22,9,23,20⟩,false,173,10,62,41,60467,2646,161910,2457,144846,35154,162993,⟨882426,1152982,2144293,2129135,1728634,2362123⟩⟩
theorem sound245 : r245.Sound := confirm (p := r245)
theorem miss245 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨188547,0,-270556,-202765,-303296,422604,19996,-56501,54454288388⟩ v ∨
    Row.Holds ⟨10,0,0,22,-2,-1,1,-13,-1044379⟩ v ∨
    Row.Holds ⟨0,0,0,-84,0,0,-1701,0,159990390⟩ v ∨
    Row.Holds ⟨-10,0,0,-22,2,0,-1,13,66626569⟩ v :=
  deriveRows (r245.omitted v hc h sound245 rfl)
def r248 : Round := ⟨⟨118,29,95,3,0,0,0,12,14⟩,true,176,66,10,1000000,19459,3135,206570,2929,186441,39185,1762605,⟨1242540,1529750,2179333,2179333,2179333,2530602⟩⟩
theorem sound248 : r248.Sound := confirm (p := r248)
theorem miss248 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨823605,0,-287210,-179363,-272899,395020,0,0,56487925525⟩ v ∨
    Row.Holds ⟨66,0,0,12,2,-4,0,0,-96690⟩ v ∨
    Row.Holds ⟨0,0,0,-2000002,0,0,-44,0,214027214027⟩ v ∨
    Row.Holds ⟨-66,0,0,-12,-2,3,0,0,64630312⟩ v :=
  deriveRows (r248.omitted v hc h sound248 rfl)
def r251 : Round := ⟨⟨124,30,104,5,0,1,1,20,21⟩,true,169,11,17,2000000,14418,3410,235755,3195,213740,39530,204654,⟨1328040,1579025,2444460,2479339,2484379,2716763⟩⟩
theorem sound251 : r251.Sound := confirm (p := r251)
theorem miss251 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨230176,0,-250985,-70184,-237424,339110,-4651,-5040,47161344025⟩ v ∨
    Row.Holds ⟨11,0,0,21,0,-6,-1,0,-326805⟩ v ∨
    Row.Holds ⟨0,0,0,-4000002,0,0,-72,0,518976259488⟩ v ∨
    Row.Holds ⟨-11,0,0,-21,0,5,1,0,64074001⟩ v :=
  deriveRows (r251.omitted v hc h sound251 rfl)
def r254 : Round := ⟨⟨122,29,97,3,15,8,4,27,14⟩,true,169,74,3,35,25126,3255,221030,3045,199955,38535,1962330,⟨1241150,1525163,2689235,2439609,2318573,2510552⟩⟩
theorem sound254 : r254.Sound := confirm (p := r254)
theorem miss254 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨889260,0,-284013,-143746,-302153,395955,20119,-33104,55799033560⟩ v ∨
    Row.Holds ⟨74,0,0,20,-6,-4,7,-4,-264752⟩ v ∨
    Row.Holds ⟨0,0,0,-72,0,0,-76,0,3617856⟩ v ∨
    Row.Holds ⟨-74,0,0,-20,6,3,-7,4,64274090⟩ v :=
  deriveRows (r254.omitted v hc h sound254 rfl)
end Quartz72.Pressure.Deck.Adjust.Round
end
end UnitRevisedQuartzPlans2

section UnitRevisedSky082
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72.Pressure.Deck.Adjust.Round
theorem pay1 {v : Profile} {r1 : Row} (hc : v.Condition)
    (h1 : r1.Holds v) (k1 : ℕ)
    (ok : (r1.times k1).check = true := by decide +kernel) : False :=
  Row.reject (Row.bounded hc) (Row.mul h1 k1) ok

theorem pay2 {v : Profile} {r1 r2 : Row} (hc : v.Condition)
    (h1 : r1.Holds v) (k1 : ℕ) (h2 : r2.Holds v) (k2 : ℕ)
    (ok : (Row.add (r1.times k1) (r2.times k2)).check = true := by decide +kernel) : False :=
  Row.reject (Row.bounded hc) (Row.sum (Row.mul h1 k1) (Row.mul h2 k2)) ok

theorem pay3 {v : Profile} {r1 r2 r3 : Row} (hc : v.Condition)
    (h1 : r1.Holds v) (k1 : ℕ) (h2 : r2.Holds v) (k2 : ℕ) (h3 : r3.Holds v) (k3 : ℕ)
    (ok : (Row.add (r1.times k1) (Row.add (r2.times k2) (r3.times k3))).check = true := by decide +kernel) : False :=
  Row.reject (Row.bounded hc) (Row.sum (Row.mul h1 k1) (Row.sum (Row.mul h2 k2) (Row.mul h3 k3))) ok

theorem pay4 {v : Profile} {r1 r2 r3 r4 : Row} (hc : v.Condition)
    (h1 : r1.Holds v) (k1 : ℕ) (h2 : r2.Holds v) (k2 : ℕ) (h3 : r3.Holds v) (k3 : ℕ) (h4 : r4.Holds v) (k4 : ℕ)
    (ok : (Row.add (Row.add (r1.times k1) (r2.times k2)) (Row.add (r3.times k3) (r4.times k4))).check = true := by decide +kernel) : False :=
  Row.reject (Row.bounded hc) (Row.sum (Row.sum (Row.mul h1 k1) (Row.mul h2 k2)) (Row.sum (Row.mul h3 k3) (Row.mul h4 k4))) ok

theorem pay5 {v : Profile} {r1 r2 r3 r4 r5 : Row} (hc : v.Condition)
    (h1 : r1.Holds v) (k1 : ℕ) (h2 : r2.Holds v) (k2 : ℕ) (h3 : r3.Holds v) (k3 : ℕ) (h4 : r4.Holds v) (k4 : ℕ) (h5 : r5.Holds v) (k5 : ℕ)
    (ok : (Row.add (Row.add (r1.times k1) (r2.times k2)) (Row.add (r3.times k3) (Row.add (r4.times k4) (r5.times k5)))).check = true := by decide +kernel) : False :=
  Row.reject (Row.bounded hc) (Row.sum (Row.sum (Row.mul h1 k1) (Row.mul h2 k2)) (Row.sum (Row.mul h3 k3) (Row.sum (Row.mul h4 k4) (Row.mul h5 k5)))) ok

theorem pay6 {v : Profile} {r1 r2 r3 r4 r5 r6 : Row} (hc : v.Condition)
    (h1 : r1.Holds v) (k1 : ℕ) (h2 : r2.Holds v) (k2 : ℕ) (h3 : r3.Holds v) (k3 : ℕ) (h4 : r4.Holds v) (k4 : ℕ) (h5 : r5.Holds v) (k5 : ℕ) (h6 : r6.Holds v) (k6 : ℕ)
    (ok : (Row.add (Row.add (r1.times k1) (Row.add (r2.times k2) (r3.times k3))) (Row.add (r4.times k4) (Row.add (r5.times k5) (r6.times k6)))).check = true := by decide +kernel) : False :=
  Row.reject (Row.bounded hc) (Row.sum (Row.sum (Row.mul h1 k1) (Row.sum (Row.mul h2 k2) (Row.mul h3 k3))) (Row.sum (Row.mul h4 k4) (Row.sum (Row.mul h5 k5) (Row.mul h6 k6)))) ok

theorem pay7 {v : Profile} {r1 r2 r3 r4 r5 r6 r7 : Row} (hc : v.Condition)
    (h1 : r1.Holds v) (k1 : ℕ) (h2 : r2.Holds v) (k2 : ℕ) (h3 : r3.Holds v) (k3 : ℕ) (h4 : r4.Holds v) (k4 : ℕ) (h5 : r5.Holds v) (k5 : ℕ) (h6 : r6.Holds v) (k6 : ℕ) (h7 : r7.Holds v) (k7 : ℕ)
    (ok : (Row.add (Row.add (r1.times k1) (Row.add (r2.times k2) (r3.times k3))) (Row.add (Row.add (r4.times k4) (r5.times k5)) (Row.add (r6.times k6) (r7.times k7)))).check = true := by decide +kernel) : False :=
  Row.reject (Row.bounded hc) (Row.sum (Row.sum (Row.mul h1 k1) (Row.sum (Row.mul h2 k2) (Row.mul h3 k3))) (Row.sum (Row.sum (Row.mul h4 k4) (Row.mul h5 k5)) (Row.sum (Row.mul h6 k6) (Row.mul h7 k7)))) ok

theorem pay8 {v : Profile} {r1 r2 r3 r4 r5 r6 r7 r8 : Row} (hc : v.Condition)
    (h1 : r1.Holds v) (k1 : ℕ) (h2 : r2.Holds v) (k2 : ℕ) (h3 : r3.Holds v) (k3 : ℕ) (h4 : r4.Holds v) (k4 : ℕ) (h5 : r5.Holds v) (k5 : ℕ) (h6 : r6.Holds v) (k6 : ℕ) (h7 : r7.Holds v) (k7 : ℕ) (h8 : r8.Holds v) (k8 : ℕ)
    (ok : (Row.add (Row.add (Row.add (r1.times k1) (r2.times k2)) (Row.add (r3.times k3) (r4.times k4))) (Row.add (Row.add (r5.times k5) (r6.times k6)) (Row.add (r7.times k7) (r8.times k8)))).check = true := by decide +kernel) : False :=
  Row.reject (Row.bounded hc) (Row.sum (Row.sum (Row.sum (Row.mul h1 k1) (Row.mul h2 k2)) (Row.sum (Row.mul h3 k3) (Row.mul h4 k4))) (Row.sum (Row.sum (Row.mul h5 k5) (Row.mul h6 k6)) (Row.sum (Row.mul h7 k7) (Row.mul h8 k8)))) ok

theorem pay9 {v : Profile} {r1 r2 r3 r4 r5 r6 r7 r8 r9 : Row} (hc : v.Condition)
    (h1 : r1.Holds v) (k1 : ℕ) (h2 : r2.Holds v) (k2 : ℕ) (h3 : r3.Holds v) (k3 : ℕ) (h4 : r4.Holds v) (k4 : ℕ) (h5 : r5.Holds v) (k5 : ℕ) (h6 : r6.Holds v) (k6 : ℕ) (h7 : r7.Holds v) (k7 : ℕ) (h8 : r8.Holds v) (k8 : ℕ) (h9 : r9.Holds v) (k9 : ℕ)
    (ok : (Row.add (Row.add (Row.add (r1.times k1) (r2.times k2)) (Row.add (r3.times k3) (r4.times k4))) (Row.add (Row.add (r5.times k5) (r6.times k6)) (Row.add (r7.times k7) (Row.add (r8.times k8) (r9.times k9))))).check = true := by decide +kernel) : False :=
  Row.reject (Row.bounded hc) (Row.sum (Row.sum (Row.sum (Row.mul h1 k1) (Row.mul h2 k2)) (Row.sum (Row.mul h3 k3) (Row.mul h4 k4))) (Row.sum (Row.sum (Row.mul h5 k5) (Row.mul h6 k6)) (Row.sum (Row.mul h7 k7) (Row.sum (Row.mul h8 k8) (Row.mul h9 k9))))) ok
end Quartz72.Pressure.Deck.Adjust.Round
end
end UnitRevisedSky082
