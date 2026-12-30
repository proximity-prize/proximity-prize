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
  h0 : Row.Holds ⟨1,-1,0,0,0,0,0,0,1033⟩ v
  h1 : Row.Holds ⟨-1,1,0,0,0,0,0,0,-5516⟩ v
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
  h12 : Row.Holds ⟨0,0,-1476,-1452,-1428,2052,0,0,302544576⟩ v
  h13 : Row.Holds ⟨0,0,0,-1,0,0,0,0,5945⟩ v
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
-- Adaptive order split from iwantaname21, Yukon c9671749.
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
namespace Quartz72.Pressure.Deck.Adjust.Round
variable (p : Round) (v : Profile) (A B : ℕ)

/-- Split the allowed drop into two positive parts. The truncation orders
are chosen after seeing the profile, so they need no separate case split. -/
def selectOrders : Round :=
  { p with μ := (2*v.n)/A, ν := (v.M*(p.d.bM+4))/B }

def toll (k : ℕ) : Row :=
  ⟨0,0,0,-((k:ℤ)*2*limit p.boost p.d*B),0,0,
    -((k:ℤ)*p.d.bM*(p.d.bM+4)*A),0,0⟩

def marginAt : Row := (p.margin.times (A*B)).add (p.toll A B p.primaryRate)
def floorAt : Row := (p.floorRow.times (A*B)).add (p.toll A B 1)

private theorem below_next (n d : ℕ) (hd : 0 < d) : n < d*(n/d+1) := by
  rw [mul_add,mul_one]
  have := Nat.mod_add_div n d
  have := Nat.mod_lt n hd
  omega

theorem loss_strict (ha : 0 < A) (hb : 0 < B) (hd : p.drop = A+B+2) :
    ¬(p.selectOrders v A B).lossRow.Holds v := by
  let μ := (2*v.n)/A
  let ν := (v.M*(p.d.bM+4))/B
  have x := Nat.mul_lt_mul_of_pos_right (below_next (2*v.n) A ha) (Nat.succ_pos ν)
  have y := Nat.mul_lt_mul_of_pos_right (below_next (v.M*(p.d.bM+4)) B hb) (Nat.succ_pos μ)
  have q : 2*v.n*(ν+1) + v.M*(p.d.bM+4)*(μ+1) + 2*(μ+1)*(ν+1) <
      p.drop*(μ+1)*(ν+1) := by
    rw [hd]
    calc
      _ < A*(μ+1)*(ν+1) + B*(ν+1)*(μ+1) + 2*(μ+1)*(ν+1) :=
        Nat.add_lt_add_right (Nat.add_lt_add x y) _
      _ = _ := by ring
  zify at q
  simp only [selectOrders,lossRow,Row.Holds,Row.dot]
  change ¬ (0:ℤ)*v.a + 0*v.b + 0*v.m + -(2*((ν:ℤ)+1))*v.n + 0*v.j +
    0*v.x + -(((p.d.bM:ℤ)+4)*((μ:ℤ)+1))*v.M + 0*v.R +
    ((p.drop:ℤ)*((μ:ℤ)+1)*((ν:ℤ)+1)-2*((μ:ℤ)+1)*((ν:ℤ)+1)) ≤ 0
  ring_nf at q ⊢
  omega

private theorem debit (x y r s A B : ℕ) :
    (A*B:ℕ) * (r*(x/A)+s*(y/B)) ≤ r*x*B+s*y*A := by
  calc
    _ = r*(x/A*A)*B+s*(y/B*B)*A := by ring
    _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)))
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)))

private theorem adjust_dot (r : Row) (k : ℕ) :
    ((r.times (A*B)).add (p.toll A B k)).dot v =
      (A:ℤ)*B*r.dot v - k*(limit p.boost p.d*(2*(v.n:ℤ))*B+
        p.d.bM*((v.M:ℤ)*(p.d.bM+4))*A) := by
  simp only [Row.dot,Row.add,Row.times,toll]
  push_cast
  ring

private theorem shift_yield (h₀ : p.μ = 0 ∧ p.ν = 0) :
    (p.selectOrders v A B).yieldRow.dot v =
      p.yieldRow.dot v - ((limit p.boost p.d:ℤ)*↑((2*v.n)/A) +
        (p.d.bM:ℤ)*↑((v.M*(p.d.bM+4))/B)) := by
  simp only [selectOrders,yieldRow,Row.dot,h₀.1,h₀.2]
  push_cast
  ring

private theorem adjust_nonpos (r : Row) (k : ℕ)
    (h : r.dot v - k*((limit p.boost p.d:ℤ)*↑((2*v.n)/A) +
          (p.d.bM:ℤ)*↑((v.M*(p.d.bM+4))/B)) ≤ 0) :
    ((r.times (A*B)).add (p.toll A B k)).Holds v := by
  rw [Row.Holds,adjust_dot]
  have a := mul_le_mul_of_nonneg_left h (show 0 ≤ (A:ℤ)*B by positivity)
  have d := debit (2*v.n) (v.M*(p.d.bM+4)) (limit p.boost p.d) p.d.bM A B
  have d := Int.ofNat_le.mpr d
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at d
  have b := mul_le_mul_of_nonneg_left d (Int.natCast_nonneg k)
  ring_nf at a b ⊢
  omega

theorem split_orders {b : Bool} (hc : v.Condition) (h : ¬Covered v b)
    (hs : p.Sound) (hm : p.boost = b)
    (hp : 0 < A ∧ 0 < B ∧ p.drop = A+B+2 ∧ p.μ = 0 ∧ p.ν = 0) :
    (p.marginAt A B).Holds v ∨ (p.floorAt A B).Holds v ∨ p.ceilingRow.Holds v := by
  have hh : (p.selectOrders v A B).Sound := ⟨hs.safe,hs.match_eq,hs.checked⟩
  rcases (p.selectOrders v A B).omitted v hc h hh hm with h₁|h₁|h₁|h₁
  · left
    apply adjust_nonpos
    rw [Row.Holds,margin_dot,shift_yield _ _ _ _ hp.2.2.2] at h₁
    rw [margin_dot]
    simp only [selectOrders,invoice] at h₁ ⊢
    ring_nf at h₁ ⊢
    exact h₁
  · right; left
    apply adjust_nonpos
    rw [Row.Holds,floor_dot,shift_yield _ _ _ _ hp.2.2.2] at h₁
    rw [floor_dot]
    simp only [selectOrders] at h₁
    ring_nf at h₁ ⊢
    exact h₁
  · exact (p.loss_strict v A B hp.1 hp.2.1 hp.2.2.1 h₁).elim
  · right; right
    rw [Row.Holds,ceiling_dot,shift_yield _ _ _ _ hp.2.2.2] at h₁
    rw [Row.Holds,ceiling_dot]
    have hx := Int.natCast_nonneg (limit p.boost p.d*((2*v.n)/A)+p.d.bM*((v.M*(p.d.bM+4))/B))
    simp only [Nat.cast_add,Nat.cast_mul] at hx
    omega
end Quartz72.Pressure.Deck.Adjust.Round
end
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72.Pressure.Deck.Adjust.Round
private theorem confirm {p : Round}
    (safe : p.Safe := by simp only [Safe,gain,charge_eq]; decide +kernel)
    (eq : p.Match := by unfold Match; decide +kernel)
    (ht : p.tests := by decide +kernel) : p.Sound :=
  ⟨safe,eq,p.by_tests ht⟩

private theorem splitRows {p : Round} {v : Profile} {A B : ℕ} {a b c : Row}
    (h : (p.marginAt A B).Holds v ∨ (p.floorAt A B).Holds v ∨ p.ceilingRow.Holds v)
    (ha : p.marginAt A B = a := by simp only [marginAt,toll,margin,yieldRow,limit,gain,charge_eq]; decide +kernel)
    (hb : p.floorAt A B = b := by simp only [floorAt,toll,floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel)
    (hc : p.ceilingRow = c := by simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel) :
    a.Holds v ∨ b.Holds v ∨ c.Holds v := by
  rwa [ha,hb,hc] at h

def r4 : Round := ⟨⟨118,29,80,0,30,25,14,30,20⟩,false,158,83,0,0,52157,3135,206570,2929,186441,35477,2136160,⟨943875,1235267,2502186,2339364,2017409,2489642⟩⟩
theorem sound4 : r4.Sound := confirm (p := r4)
theorem miss4 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨472981640080716,0,-170482163680512,-127135172298852,-191702919771468,269042164558308,7929248208588,-39955001928912,34199781006264030684⟩ v ∨
    Row.Holds ⟨48560082588,0,0,14624381520,-2925306180,-585061236,2908647540,-6435673596,-702762685336008⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-5,11,65734800⟩ v :=
  splitRows (r4.split_orders v 16332 35823 hc h sound4 rfl (by decide +kernel))
def r5 : Round := ⟨⟨118,29,80,0,32,25,14,32,22⟩,false,152,83,0,0,63057,3135,206570,2929,186441,34241,2058520,⟨910515,1190771,2486870,2255340,1944263,2466300⟩⟩
theorem sound5 : r5.Sound := confirm (p := r5)
theorem miss5 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨662756781459312,0,-237071595101184,-176505391685120,-265347857552112,374128611019056,6136466927760,-55469758995936,47527149823200670608⟩ v ∨
    Row.Holds ⟨70210601712,0,0,21144975056,-2537732592,-845910864,5899074480,-9305019504,-1016089519797792⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,3,0,-7,11,65734800⟩ v :=
  splitRows (r5.split_orders v 19359 43696 hc h sound5 rfl (by decide +kernel))
def r6 : Round := ⟨⟨126,29,87,0,27,26,15,27,25⟩,false,142,127,0,0,69048,3375,235970,3161,213933,33549,3442566,⟨981041,1271360,2384561,2364398,2058229,2650143⟩⟩
theorem sound6 : r6.Sound := confirm (p := r6)
theorem miss6 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨853136017210353,0,-302731132753851,-230287081652274,-332944913359126,464756246058729,13331736914025,-65557908081230,61275582780793958392⟩ v ∨
    Row.Holds ⟨132429685483,0,0,27109065572,-1042753429,-1042753429,1024077448,-11470287719,-1044360312034089⟩ v ∨
    Row.Holds ⟨-127,0,0,-26,1,0,-1,11,64486595⟩ v :=
  splitRows (r6.split_orders v 22313 46733 hc h sound6 rfl (by decide +kernel))
def r7 : Round := ⟨⟨126,29,87,0,27,25,16,27,25⟩,false,142,127,0,0,69048,3375,235970,3161,213933,33549,3442566,⟨981041,1271360,2384561,2329789,2093863,2650143⟩⟩
theorem sound7 : r7.Sound := confirm (p := r7)
theorem miss7 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨853136017210353,0,-302731132753851,-229181763017534,-334050231993866,464756246058729,12226418279285,-68837367615435,61275582780793958392⟩ v ∨
    Row.Holds ⟨132429685483,0,0,26066312143,0,-1042753429,2066830877,-9384780861,-1044360312034089⟩ v ∨
    Row.Holds ⟨-127,0,0,-25,0,0,-2,9,64486595⟩ v :=
  splitRows (r7.split_orders v 22313 46733 hc h sound7 rfl (by decide +kernel))
def r8 : Round := ⟨⟨102,24,94,8,26,18,10,26,26⟩,false,184,36,0,0,71396,2275,129025,2100,114400,34300,744624,⟨964924,1056368,1869252,1860978,1879660,1869024⟩⟩
theorem sound8 : r8.Sound := confirm (p := r8)
theorem miss8 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨549626333442048,0,-102534661907712,97678990751520,-9021848231808,123229072915200,-9901618215552,-20947821111936,13326920529375117312⟩ v ∨
    Row.Holds ⟨40366211328,0,0,29150875416,0,-10091552832,-18195840,0,-899161842465792⟩ v ∨
    Row.Holds ⟨-36,0,0,-26,0,8,0,0,67432662⟩ v :=
  splitRows (r8.split_orders v 23328 48066 hc h sound8 rfl (by decide +kernel))
def r10 : Round := ⟨⟨126,29,89,0,24,21,14,24,24⟩,false,139,75,0,0,74711,3375,235970,3161,213933,32907,1655388,⟨998858,1291004,2296952,2208630,2039184,2629358⟩⟩
theorem sound10 : r10.Sound := confirm (p := r10)
theorem miss10 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨1009522622473218,0,-362927107755444,-281553086220878,-400022828267398,541904859525252,12366029268758,-75658573602342,73992800104155945026⟩ v ∨
    Row.Holds ⟨93170993550,0,0,26085491298,3726839742,-1242279914,3710051838,-8695959398,-801159981617654⟩ v ∨
    Row.Holds ⟨-75,0,0,-21,-3,0,-3,7,64129965⟩ v :=
  splitRows (r10.split_orders v 24982 49727 hc h sound10 rfl (by decide +kernel))
def r11 : Round := ⟨⟨126,30,89,0,28,21,13,28,26⟩,false,139,75,0,0,68311,3472,243536,3255,221030,33418,1698810,⟨1013375,1313525,2474928,2248397,2042607,2746047⟩⟩
theorem sound11 : r11.Sound := confirm (p := r11)
theorem miss11 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨819518804482920,0,-304602334454700,-236638612202780,-335463427210880,455853148804620,6850810270246,-62467073446692,62100002766189150708⟩ v ∨
    Row.Holds ⟨76112527350,0,0,21308905282,5074168490,-1014833698,7084269038,-8118669584,-654477415010878⟩ v ∨
    Row.Holds ⟨-75,0,0,-21,-5,0,-7,8,64129965⟩ v :=
  splitRows (r11.split_orders v 21838 46471 hc h sound11 rfl (by decide +kernel))
def r12 : Round := ⟨⟨127,30,92,1,26,22,13,26,25⟩,false,165,75,0,0,16799,3503,247473,3285,224720,39255,2002230,⟨1208930,1543625,2786840,2683109,2437997,3119667⟩⟩
theorem sound12 : r12.Sound := confirm (p := r12)
theorem miss12 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨65096949893670,0,-23131690522470,-16372966570434,-24745680479808,34520779935810,749288483964,-4763803356288,4658739279790848930⟩ v ∨
    Row.Holds ⟨5183455950,0,0,1589094426,138225492,-138225492,201717558,-552901968,-52893435881466⟩ v ∨
    Row.Holds ⟨-75,0,0,-23,-2,1,-3,8,64119304⟩ v :=
  splitRows (r12.split_orders v 7206 9591 hc h sound12 rfl (by decide +kernel))
def r14 : Round := ⟨⟨110,26,75,0,23,22,9,23,20⟩,false,165,10,0,0,73789,2646,161910,2457,144846,33642,155481,⟨844026,1101998,2050781,2035135,1651666,2256715⟩⟩
theorem sound14 : r14.Sound := confirm (p := r14)
theorem miss14 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨220570435028658,0,-314476128779384,-235364568889334,-352134466003008,491206515200856,21415972293326,-65677788249294,63260392785952192064⟩ v ∨
    Row.Holds ⟨12190320220,0,0,26816459040,-2438064044,-1219032022,1203523789,-15847416286,-1272894951892070⟩ v ∨
    Row.Holds ⟨-10,0,0,-22,2,0,-1,13,66626375⟩ v :=
  splitRows (r14.split_orders v 24973 48814 hc h sound14 rfl (by decide +kernel))
def r17 : Round := ⟨⟨123,30,89,2,26,28,10,26,29⟩,false,172,75,0,0,10526,3379,231911,3165,210140,39973,2083920,⟨1144290,1441967,2639675,2817156,2235548,3076779⟩⟩
theorem sound17 : r17.Sound := confirm (p := r17)
theorem miss17 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨19880399182125,0,-6474378004975,-3834696473825,-6516115631300,10032450837575,142508374515,-1260611163000,1258997517615552825⟩ v ∨
    Row.Holds ⟨1631225625,0,0,652320750,-21749675,-65249025,-93003920,-347994800,-28280362913550⟩ v ∨
    Row.Holds ⟨-75,0,0,-30,1,2,4,16,65178533⟩ v :=
  splitRows (r17.split_orders v 7699 2825 hc h sound17 rfl (by decide +kernel))
def r20 : Round := ⟨⟨118,29,104,8,31,25,8,31,30⟩,false,179,94,0,0,14009,3135,206570,2929,186441,39803,2838660,⟨1239059,1391003,2564929,2633448,2297717,2572242⟩⟩
theorem sound20 : r20.Sound := confirm (p := r20)
theorem miss20 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨38997425180304,0,-6563225942208,3057137644896,-2514080447496,8765913404016,-885847400649,-971715439872,994505026620896928⟩ v ∨
    Row.Holds ⟨4060333008,0,0,1425133512,-129585096,-388755288,-96614019,-388755288,-48200904258480⟩ v ∨
    Row.Holds ⟨-94,0,0,-33,3,8,2,9,65649512⟩ v :=
  splitRows (r20.split_orders v 9423 4584 hc h sound20 rfl (by decide +kernel))
def r22 : Round := ⟨⟨118,29,80,0,27,26,11,27,20⟩,false,179,83,0,0,14009,3135,206570,2929,186441,39803,2407900,⟨1060635,1391003,2688116,2674659,2148039,2807078⟩⟩
theorem sound22 : r22.Sound := confirm (p := r22)
theorem miss22 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨39003553919550,0,-14385197305600,-10842537593934,-16164754129150,22701639497900,835686272850,-3066512253750,2891324169831418200⟩ v ∨
    Row.Holds ⟨3614064850,0,0,1131865222,-261257700,-43542950,35717000,-653144250,-52302833595100⟩ v ∨
    Row.Holds ⟨-83,0,0,-26,6,0,-1,15,65734800⟩ v :=
  splitRows (r22.split_orders v 9350 4657 hc h sound22 rfl (by decide +kernel))
def r24 : Round := ⟨⟨118,29,104,8,27,25,9,27,33⟩,false,180,94,0,0,12192,3135,206570,2929,186441,40009,2853855,⟨1245527,1398419,2418490,2647452,2351665,2704042⟩⟩
theorem sound24 : r24.Sound := confirm (p := r24)
theorem miss24 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨25992211584339,0,-4381522213068,2033857543542,-1621735225110,5852432336751,-619559605665,-695950520265,664328265763655493⟩ v ∨
    Row.Holds ⟨2693817126,0,0,945491811,0,-257918661,-179486307,-229261032,-31978761624810⟩ v ∨
    Row.Holds ⟨-94,0,0,-33,0,8,6,8,65649512⟩ v :=
  splitRows (r24.split_orders v 9009 3181 hc h sound24 rfl (by decide +kernel))
def r27 : Round := ⟨⟨118,29,80,0,25,27,10,25,25⟩,false,180,65,0,0,12192,3135,206570,2929,186441,40009,1766819,⟨1066195,1398419,2622549,2730542,2118237,3019592⟩⟩
theorem sound27 : r27.Sound := confirm (p := r27)
theorem miss27 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨26489799700224,0,-10555176411136,-8010703971456,-11725756861952,16657387773824,644740209050,-2155616719872,2121687247665437312⟩ v ∨
    Row.Holds ⟨2065132160,0,0,857620224,-63542528,-31771264,-69642678,-540111488,-38162943348992⟩ v ∨
    Row.Holds ⟨-65,0,0,-27,2,0,2,17,65734800⟩ v :=
  splitRows (r27.split_orders v 8414 3776 hc h sound27 rfl (by decide +kernel))
def r32 : Round := ⟨⟨118,29,80,0,23,27,12,23,25⟩,false,181,65,0,0,10376,3135,206570,2929,186441,40215,1776330,⟨1071755,1405835,2557533,2744969,2213043,3035738⟩⟩
theorem sound32 : r32.Sound := confirm (p := r32)
theorem miss32 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨10976285642880,0,-4377698795520,-3322754973696,-4864096669056,6908555911680,125930870014,-934283843456,880027538128628480⟩ v ∨
    Row.Holds ⟨851743360,0,0,353721600,-26207488,-13103744,-57943118,-196556160,-15739929010432⟩ v ∨
    Row.Holds ⟨-65,0,0,-27,2,0,4,15,65734800⟩ v :=
  splitRows (r32.split_orders v 8902 1472 hc h sound32 rfl (by decide +kernel))
def r34 : Round := ⟨⟨125,30,86,0,23,26,11,23,25⟩,false,146,75,0,0,56476,3441,239630,3225,217370,34761,1780500,⟨1001981,1304306,2318412,2437423,1977288,2737109⟩⟩
theorem sound34 : r34.Sound := confirm (p := r34)
theorem miss34 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨601544823123600,0,-220018798839600,-166963102919544,-243395773473936,340316847126000,10288902102888,-44596880816640,44466358741298830848⟩ v ∨
    Row.Holds ⟨54581691600,0,0,18919751032,-727755888,-727755888,-2195623080,-10916338320,-763259458996080⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,1,0,3,15,64664910⟩ v :=
  splitRows (r34.split_orders v 19896 36578 hc h sound34 rfl (by decide +kernel))
def r36 : Round := ⟨⟨105,25,71,0,25,21,6,25,15⟩,false,170,87,0,0,81012,2431,142090,2250,126475,33020,2191410,⟨780845,1021670,2006507,1893092,1448760,1967788⟩⟩
theorem sound36 : r36.Sound := confirm (p := r36)
theorem miss36 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨989350572657330,0,-349698900180825,-258563971239402,-396152621828016,552156158180250,26462275373165,-74009980460568,69987239829168967845⟩ v ∨
    Row.Holds ⟨126331586487,0,0,30491119371,-8712523206,-1452087201,5788938379,-21781308015,-1600330783350090⟩ v ∨
    Row.Holds ⟨-87,0,0,-21,6,0,-4,15,67339635⟩ v :=
  splitRows (r36.split_orders v 26773 54237 hc h sound36 rfl (by decide +kernel))
def r38 : Round := ⟨⟨118,29,80,0,28,26,14,28,26⟩,false,180,83,0,0,12192,3135,206570,2929,186441,40009,2420840,⟨1066195,1398419,2742557,2688874,2285611,3059139⟩⟩
theorem sound38 : r38.Sound := confirm (p := r38)
theorem miss38 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨31098018705975,0,-11480639851200,-8656916990865,-12795219835125,18117884765175,633847286755,-2655526901625,2307713885447898525⟩ v ∨
    Row.Holds ⟨2868224775,0,0,898228890,0,-34556925,62210170,-414683100,-41509018057650⟩ v ∨
    Row.Holds ⟨-83,0,0,-26,0,0,-2,12,65734800⟩ v :=
  splitRows (r38.split_orders v 7705 4485 hc h sound38 rfl (by decide +kernel))
def r43 : Round := ⟨⟨126,31,87,0,28,27,15,28,25⟩,false,121,127,0,0,96799,3568,251072,3348,228098,29968,3102896,⟨872760,1133160,2164961,2140257,1837342,2365636⟩⟩
theorem sound43 : r43.Sound := confirm (p := r43)
theorem miss43 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨1432672520339840,0,-530649641978400,-403520395606214,-581422052999490,818716590480960,9896169845856,-115546717933246,106979674638386995008⟩ v ∨
    Row.Holds ⟨258803780842,0,0,55017588586,-4075650092,-2037825046,2010097430,-24453900552,-2040965334395886⟩ v ∨
    Row.Holds ⟨-127,0,0,-27,2,0,-1,12,64486595⟩ v :=
  splitRows (r43.split_orders v 30946 65851 hc h sound43 rfl (by decide +kernel))
def r44 : Round := ⟨⟨125,30,90,0,19,20,9,19,39⟩,false,143,18,0,0,62193,3441,239630,3225,217370,34113,310743,⟨1059440,1372550,2262031,2304256,1985120,3291506⟩⟩
theorem sound44 : r44.Sound := confirm (p := r44)
theorem miss44 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨289401201483624,0,-298770521369040,-238114369298226,-323573121611592,436977293158800,7330124871000,-53537471311848,61176718885251968160⟩ v ∨
    Row.Holds ⟨17175655152,0,0,19081357566,18129858216,-954203064,-966232800,-10496233704,-320158983048600⟩ v ∨
    Row.Holds ⟨-18,0,0,-20,-19,0,1,11,63951650⟩ v :=
  splitRows (r44.split_orders v 27528 34663 hc h sound44 rfl (by decide +kernel))
def r45 : Round := ⟨⟨84,21,60,0,16,16,15,16,14⟩,false,216,35,0,0,83667,1639,77000,1491,66710,33459,754320,⟨694061,910781,1602273,1619131,1651636,1792297⟩⟩
theorem sound45 : r45.Sound := confirm (p := r45)
theorem miss45 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨682093431961830,0,-354709207248480,-283217963963316,-392949452348856,524674035721710,27257809036092,-107964369448776,72063442251415826484⟩ v ∨
    Row.Holds ⟨57285078690,0,0,26185785376,-3273433068,-1636716534,-9981120,-1636716534,-509123591932176⟩ v ∨
    Row.Holds ⟨-35,0,0,-16,2,0,0,1,69301100⟩ v :=
  splitRows (r45.split_orders v 31191 52474 hc h sound45 rfl (by decide +kernel))
def r46 : Round := ⟨⟨125,29,90,0,12,12,12,12,38⟩,false,144,10,0,0,66812,3345,232190,3132,210395,33804,150513,⟨1051070,1357948,2014204,2017414,2066045,3219146⟩⟩
theorem sound46 : r46.Sound := confirm (p := r46)
theorem miss46 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨207795293214000,0,-340045987996000,-281329797349440,-357719895896000,496283333832000,3321991898400,-53887135742000,69631379760240278000⟩ v ∨
    Row.Holds ⟨11080820000,0,0,13294657640,28810132000,-1108082000,-6950400,0,-371789213050000⟩ v ∨
    Row.Holds ⟨-10,0,0,-12,-26,0,0,0,63951650⟩ v :=
  splitRows (r46.split_orders v 36200 30610 hc h sound46 rfl (by decide +kernel))
def r47 : Round := ⟨⟨124,30,104,5,0,1,1,20,21⟩,true,147,11,0,0,56146,3410,235755,3195,213740,34800,178122,⟨1167770,1384325,2141410,2172087,2176467,2376643⟩⟩
theorem sound47 : r47.Sound := confirm (p := r47)
theorem miss47 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨11491236954,0,-12158047365,-3199479166,-11484387508,16420143210,-231477589,-245906340,2267186248259215⟩ v ∨
    Row.Holds ⟨617573,0,0,1178961,0,-336858,-56143,0,-18497097352⟩ v ∨
    Row.Holds ⟨-11,0,0,-21,0,5,1,0,64076660⟩ v :=
  splitRows (r47.split_orders v 56143 1 hc h sound47 rfl (by decide +kernel))
def r49 : Round := ⟨⟨118,29,95,3,0,0,0,12,14⟩,true,154,66,0,0,59424,3135,206570,2929,186441,34653,1549359,⟨1097648,1347920,1918435,1918435,1918435,2225242⟩⟩
theorem sound49 : r49.Sound := confirm (p := r49)
theorem miss49 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨43837189119,0,-14871412512,-9192151143,-14112546921,20451400938,0,0,2910669794606028⟩ v ∨
    Row.Holds ⟨3921786,0,0,713024,118842,-237684,0,0,-5900802405⟩ v ∨
    Row.Holds ⟨-66,0,0,-12,-2,3,0,0,64632927⟩ v :=
  splitRows (r49.split_orders v 59421 1 hc h sound49 rfl (by decide +kernel))
def r50 : Round := ⟨⟨126,31,92,0,0,7,7,0,7⟩,true,170,74,0,0,1680,3568,251072,3348,228098,40748,2077085,⟨1306650,1699575,2087261,2333847,2370134,2746979⟩⟩
theorem sound50 : r50.Sound := confirm (p := r50)
theorem miss50 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨1573473759,0,-658935225,-585903844,-692822364,948866724,-64816050,-60853299,135467283398070⟩ v ∨
    Row.Holds ⟨124098,0,0,11725,0,-1677,-11739,0,-184412982⟩ v ∨
    Row.Holds ⟨-74,0,0,-7,0,0,7,0,63595020⟩ v :=
  splitRows (r50.split_orders v 1677 1 hc h sound50 rfl (by decide +kernel))
def r51 : Round := ⟨⟨122,29,97,3,15,8,4,27,14⟩,true,153,74,0,0,54761,3255,221030,3045,199955,35175,1783370,⟨1131950,1388267,2448595,2219721,2109117,2281592⟩⟩
theorem sound51 : r51.Sound := confirm (p := r51)
theorem miss51 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨608245653372120,0,-190223896551138,-95017385744406,-202546440815994,265178866778910,12629892201264,-22335539158944,37227749692412810070⟩ v ∨
    Row.Holds ⟨54918590436,0,0,14841235962,-4452858684,-2968572456,5187978828,-2968572456,-198121783570326⟩ v ∨
    Row.Holds ⟨-74,0,0,-20,6,3,-7,4,64276297⟩ v :=
  splitRows (r51.split_orders v 24642 30117 hc h sound51 rfl (by decide +kernel))
def r52 : Round := ⟨⟨119,27,95,3,19,8,2,31,14⟩,true,144,74,0,0,88832,2982,196644,2781,177165,31725,1594215,⟨1001772,1220310,2291072,1959007,1794224,2001177⟩⟩
theorem sound52 : r52.Sound := confirm (p := r52)
theorem miss52 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨1442868530419035,0,-418512018821418,-199645151903567,-445288300507720,579319083132588,31873051470535,-48962179507487,81461604563653622398⟩ v ∨
    Row.Holds ⟨141713978314,0,0,38297850786,-11490322566,-7660215044,21049499720,-11490322566,-441182425244136⟩ v ∨
    Row.Holds ⟨-74,0,0,-20,6,3,-11,6,64632927⟩ v :=
  splitRows (r52.split_orders v 36823 52007 hc h sound52 rfl (by decide +kernel))
def r53 : Round := ⟨⟨126,30,89,0,25,21,12,25,24⟩,false,166,75,0,0,16620,3472,243536,3255,221030,39277,2013900,⟨1193600,1552475,2797035,2657906,2376296,3173987⟩⟩
theorem sound53 : r53.Sound := confirm (p := r53)
theorem miss53 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨63825871606875,0,-24580023793875,-19237551573584,-27276891608250,36785276988075,1015882009074,-4923401881923,5024548003408978869⟩ v ∨
    Row.Holds ⟨5136891075,0,0,1437877051,205475643,-68491881,268479999,-616426929,-44171167467591⟩ v ∨
    Row.Holds ⟨-75,0,0,-21,-3,0,-4,9,64129965⟩ v :=
  splitRows (r53.split_orders v 7569 9049 hc h sound53 rfl (by decide +kernel))
def r54 : Round := ⟨⟨126,30,89,0,27,21,12,27,26⟩,false,166,75,0,0,16620,3472,243536,3255,221030,39277,2013900,⟨1193600,1552475,2875900,2657906,2376296,3251595⟩⟩
theorem sound54 : r54.Sound := confirm (p := r54)
theorem miss54 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨63969819270000,0,-24635459574000,-19279420619484,-27273470235008,36868239500400,919074096472,-4934505720816,5035879959011637648⟩ v ∨
    Row.Holds ⟨5148476400,0,0,1441158564,343231760,-68646352,404398680,-617817168,-44270787514672⟩ v ∨
    Row.Holds ⟨-75,0,0,-21,-5,0,-6,9,64129965⟩ v :=
  splitRows (r54.split_orders v 8936 7682 hc h sound54 rfl (by decide +kernel))
def r55 : Round := ⟨⟨123,30,89,2,26,28,10,26,29⟩,false,172,75,0,0,10526,3379,231911,3165,210140,39973,2083920,⟨1144290,1441967,2639675,2817156,2235548,3076779⟩⟩
theorem sound55 : r55.Sound := confirm (p := r55)
theorem miss55 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨24005833777440,0,-7817893432416,-4637747086272,-7868292144768,12114311437152,335104119792,-1522203943680,1520255446443103392⟩ v ∨
    Row.Holds ⟨1969725600,0,0,787502880,-26263008,-78789024,-108225072,-420208128,-34148896360128⟩ v ∨
    Row.Holds ⟨-75,0,0,-30,1,2,4,16,65178533⟩ v :=
  splitRows (r55.split_orders v 4068 6456 hc h sound55 rfl (by decide +kernel))
def r56 : Round := ⟨⟨123,30,89,2,26,28,8,26,29⟩,false,170,75,0,0,14302,3379,231911,3165,210140,39545,2060580,⟨1131880,1426025,2610945,2786134,2129854,3042447⟩⟩
theorem sound56 : r56.Sound := confirm (p := r56)
theorem miss56 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨45444884693805,0,-14765778677955,-8737209032361,-14851769528982,22880443633305,603649827711,-2787549303870,2870568537231907275⟩ v ∨
    Row.Holds ⟨3764923425,0,0,1505598030,-50198979,-150596937,-207122496,-903581622,-65272025628414⟩ v ∨
    Row.Holds ⟨-75,0,0,-30,1,2,4,18,65178533⟩ v :=
  splitRows (r56.split_orders v 8111 6189 hc h sound56 rfl (by decide +kernel))
def r58 : Round := ⟨⟨123,30,89,2,26,28,9,26,29⟩,false,171,75,0,0,12414,3379,231911,3165,210140,39759,2072250,⟨1138085,1433996,2625310,2801645,2182375,3059613⟩⟩
theorem sound58 : r58.Sound := confirm (p := r58)
theorem miss58 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨31713558332625,0,-10316201676165,-6106967654985,-10379512003405,15985578727980,351362080645,-1974368811995,2005808028899811430⟩ v ∨
    Row.Holds ⟨2614688625,0,0,1045617750,-34862515,-104587545,-145781320,-592662755,-45330542928990⟩ v ∨
    Row.Holds ⟨-75,0,0,-30,1,2,4,17,65178533⟩ v :=
  splitRows (r58.split_orders v 8117 4295 hc h sound58 rfl (by decide +kernel))
def r60 : Round := ⟨⟨123,30,89,2,27,28,10,27,29⟩,false,170,75,0,0,14302,3379,231911,3165,210140,39545,2060580,⟨1131880,1426025,2650234,2786134,2210660,3042447⟩⟩
theorem sound60 : r60.Sound := confirm (p := r60)
theorem miss60 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨45020410879500,0,-14627860264500,-8655217464900,-14713047925800,22666730929500,582874132050,-2846849304600,2843756252759572500⟩ v ∨
    Row.Holds ⟨3729757500,0,0,1491544800,-49730100,-149190300,-156162510,-795681600,-64662358206600⟩ v ∨
    Row.Holds ⟨-75,0,0,-30,1,2,3,16,65178533⟩ v :=
  splitRows (r60.split_orders v 8330 5970 hc h sound60 rfl (by decide +kernel))
def r61 : Round := ⟨⟨123,30,89,2,29,28,10,29,29⟩,false,171,75,0,0,12414,3379,231911,3165,210140,39759,2072250,⟨1138085,1433996,2744676,2801645,2223104,3059613⟩⟩
theorem sound61 : r61.Sound := confirm (p := r61)
theorem miss61 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨26886706344225,0,-8746060033557,-5176456142193,-8799734432349,13552549243884,158649330033,-1702536560361,1700520985071501894⟩ v ∨
    Row.Holds ⟨2216729025,0,0,886498830,-29556387,-88669161,-38359830,-472902192,-38431165098942⟩ v ∨
    Row.Holds ⟨-75,0,0,-30,1,2,1,16,65178533⟩ v :=
  splitRows (r61.split_orders v 9199 3213 hc h sound61 rfl (by decide +kernel))
def r66 : Round := ⟨⟨127,31,92,2,26,28,10,26,29⟩,false,164,102,0,0,11592,3600,255136,3379,231911,39623,3055641,⟨1175052,1480470,2678517,2850988,2276826,3120727⟩⟩
theorem sound66 : r66.Sound := confirm (p := r66)
theorem miss66 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨29549569307625,0,-9153995931450,-5459013256800,-9272205598050,14132738920275,181157729175,-1792506927150,1785245043427081875⟩ v ∨
    Row.Holds ⟨3057146550,0,0,898927050,-29972025,-89916075,-125890200,-479552400,-38652073300125⟩ v ∨
    Row.Holds ⟨-102,0,0,-30,1,2,4,16,64643588⟩ v :=
  splitRows (r66.split_orders v 7695 3895 hc h sound66 rfl (by decide +kernel))
def r67 : Round := ⟨⟨127,31,92,2,27,28,10,27,26⟩,false,163,93,0,0,13542,3600,255136,3379,231911,39402,2686026,⟨1168408,1471924,2702440,2834591,2263582,2986195⟩⟩
theorem sound67 : r67.Sound := confirm (p := r67)
theorem miss67 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨43591808160000,0,-13523458896000,-8060459128800,-13777249872000,20878674264000,360795575400,-2647651188000,2637011094809688000⟩ v ∨
    Row.Holds ⟨4143708000,0,0,1336341600,-178224000,-133668000,-140280300,-712896000,-57459640380000⟩ v ∨
    Row.Holds ⟨-93,0,0,-30,4,2,3,16,64643588⟩ v :=
  splitRows (r67.split_orders v 7900 5640 hc h sound67 rfl (by decide +kernel))
def r70 : Round := ⟨⟨127,31,92,2,26,28,11,26,26⟩,false,164,93,0,0,11592,3600,255136,3379,231911,39623,2701743,⟨1175052,1480470,2678517,2850988,2317682,3003733⟩⟩
theorem sound70 : r70.Sound := confirm (p := r70)
theorem miss70 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨30129283375884,0,-9359299132722,-5581680958392,-9537617901273,14449703944599,196302973731,-1870493093931,1825284008400981975⟩ v ∨
    Row.Holds ⟨2849913297,0,0,919082010,-122576916,-91932687,-128433936,-459663435,-39518950939545⟩ v ∨
    Row.Holds ⟨-93,0,0,-30,4,2,4,15,64643588⟩ v :=
  splitRows (r70.split_orders v 7509 4081 hc h sound70 rfl (by decide +kernel))
def r71 : Round := ⟨⟨127,31,92,2,24,28,12,24,26⟩,false,165,93,0,0,9642,3600,255136,3379,231911,39844,2717460,⟨1181696,1489016,2615715,2867385,2372448,3021271⟩⟩
theorem sound71 : r71.Sound := confirm (p := r71)
theorem miss71 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨15438825994752,0,-4802131919520,-2865223153644,-4894980637032,7413959155248,-5922934488,-982536941844,936663007098810672⟩ v ∨
    Row.Holds ⟨1453202748,0,0,468651360,-62503344,-46877508,-98847432,-218761704,-20151156234780⟩ v ∨
    Row.Holds ⟨-93,0,0,-30,4,2,6,14,64643588⟩ v :=
  splitRows (r71.split_orders v 7578 2062 hc h sound71 rfl (by decide +kernel))
def r73 : Round := ⟨⟨128,31,87,0,30,27,10,30,25⟩,false,163,127,0,0,11816,3632,259232,3410,235755,39596,4097876,⟨1146810,1498350,2929733,2830464,2230163,3143846⟩⟩
theorem sound73 : r73.Sound := confirm (p := r73)
theorem miss73 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨32455692288000,0,-12257496720000,-9184711716000,-13688270232000,19261780560000,435676145120,-2539471308000,2468189508233592000⟩ v ∨
    Row.Holds ⟨4428236000,0,0,941091000,-69736000,-34868000,98418720,-592756000,-44062098844000⟩ v ∨
    Row.Holds ⟨-127,0,0,-27,2,0,-3,17,64486595⟩ v :=
  splitRows (r73.split_orders v 6064 5750 hc h sound73 rfl (by decide +kernel))
def r76 : Round := ⟨⟨127,31,92,2,27,28,11,27,30⟩,false,163,117,0,0,13542,3600,255136,3379,231911,39402,3659346,⟨1168408,1471924,2702440,2834591,2304205,3141352⟩⟩
theorem sound76 : r76.Sound := confirm (p := r76)
theorem miss76 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨43464819349728,0,-13876548467796,-8272439597877,-14024907696891,21423804190614,403170949077,-2772603109164,2705861906236567638⟩ v ∨
    Row.Holds ⟨5349161727,0,0,1371193950,0,-137157993,-143106552,-685789965,-58959877854255⟩ v ∨
    Row.Holds ⟨-117,0,0,-30,0,2,3,15,64643588⟩ v :=
  splitRows (r76.split_orders v 7107 6433 hc h sound76 rfl (by decide +kernel))
def r77 : Round := ⟨⟨121,30,82,0,27,27,8,27,20⟩,false,173,95,0,0,12252,3317,224316,3105,203030,39781,2855520,⟨1085254,1423234,2726476,2751856,2064772,2853179⟩⟩
theorem sound77 : r77.Sound := confirm (p := r77)
theorem miss77 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨34064044987175,0,-12464303921580,-9398394026133,-14006207427590,19695503143260,705471443649,-2535603337855,2504030959737189946⟩ v ∨
    Row.Holds ⟨3503487995,0,0,995440509,-258151747,-36878821,-5794551,-700697599,-45647166359781⟩ v ∨
    Row.Holds ⟨-95,0,0,-27,7,0,0,19,65378170⟩ v :=
  splitRows (r77.split_orders v 6923 5327 hc h sound77 rfl (by decide +kernel))
def r78 : Round := ⟨⟨121,30,82,0,28,27,8,28,28⟩,false,172,89,0,0,14122,3317,224316,3105,203030,39569,2604510,⟨1079391,1415406,2751670,2736774,2053321,3149534⟩⟩
theorem sound78 : r78.Sound := confirm (p := r78)
theorem miss78 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨45106915551661,0,-16526101755465,-12457294058563,-18354515245521,26113763842605,934355098311,-3362026289898,3319733477797701544⟩ v ∨
    Row.Holds ⟨4377254159,0,0,1327581205,49182631,-49182631,42128423,-934469989,-60876342529191⟩ v ∨
    Row.Holds ⟨-89,0,0,-27,-1,0,-1,19,65378170⟩ v :=
  splitRows (r78.split_orders v 7873 6247 hc h sound78 rfl (by decide +kernel))
def r79 : Round := ⟨⟨124,30,84,0,26,28,8,26,27⟩,false,170,103,0,0,12522,3410,235755,3195,213740,39745,3129620,⟨1110275,1452500,2717951,2823279,2096509,3162517⟩⟩
theorem sound79 : r79.Sound := confirm (p := r79)
theorem miss79 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨37029643113765,0,-13144147341975,-9918097693649,-14555945334513,20738543584005,770942747118,-2616730976430,2642496682706748030⟩ v ∨
    Row.Holds ⟨3956014833,0,0,1075120396,-38407911,-38407911,-82387362,-768158220,-48944890935384⟩ v ∨
    Row.Holds ⟨-103,0,0,-28,1,0,2,20,65021540⟩ v :=
  splitRows (r79.split_orders v 7143 5377 hc h sound79 rfl (by decide +kernel))
def r80 : Round := ⟨⟨127,31,95,3,27,28,11,27,26⟩,false,163,85,0,0,13542,3600,255136,3379,231911,39402,2386418,⟨1190200,1471924,2667526,2834591,2337847,2908769⟩⟩
theorem sound80 : r80.Sound := confirm (p := r80)
theorem miss80 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨42011200817152,0,-12293470737024,-6174620896192,-11833715772288,18728469326592,140524479784,-2394949837184,2351645770671295872⟩ v ∨
    Row.Holds ⟨3709108960,0,0,1352406000,-218182880,-174546304,-181453228,-610912064,-55808737055744⟩ v ∨
    Row.Holds ⟨-85,0,0,-31,5,3,4,14,64632927⟩ v :=
  splitRows (r80.split_orders v 8252 5288 hc h sound80 rfl (by decide +kernel))
def r82 : Round := ⟨⟨121,30,82,0,22,27,10,22,27⟩,false,175,78,0,0,8512,3317,224316,3105,203030,40205,2228925,⟨1096980,1438890,2558606,2782020,2169660,3162468⟩⟩
theorem sound82 : r82.Sound := confirm (p := r82)
theorem miss82 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨8480462715360,0,-3196634207040,-2411157974400,-3556939226112,5051170082880,43420229176,-664972092000,642304542307072320⟩ v ∨
    Row.Holds ⟨729248832,0,0,252362304,0,-9349344,-50873128,-158938848,-11572253378784⟩ v ∨
    Row.Holds ⟨-78,0,0,-27,0,0,5,17,65378170⟩ v :=
  splitRows (r82.split_orders v 7214 1296 hc h sound82 rfl (by decide +kernel))
def r83 : Round := ⟨⟨127,31,95,3,23,28,12,23,26⟩,false,165,85,0,0,9642,3600,255136,3379,231911,39844,2414436,⟨1203728,1489016,2542343,2867385,2406666,2942961⟩⟩
theorem sound83 : r83.Sound := confirm (p := r83)
theorem miss83 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨11183221839600,0,-3281318386200,-1650557796435,-3160641762900,4998947457600,-131660892630,-658511124075,627910025162812200⟩ v ∨
    Row.Holds ⟨977650875,0,0,356468535,-57508875,-46007100,-97134345,-149523075,-14710126125600⟩ v ∨
    Row.Holds ⟨-85,0,0,-31,5,3,8,13,64632927⟩ v :=
  splitRows (r83.split_orders v 8245 1395 hc h sound83 rfl (by decide +kernel))
def r86 : Round := ⟨⟨127,31,95,3,27,28,12,27,26⟩,false,164,85,0,0,11592,3600,255136,3379,231911,39623,2400427,⟨1196964,1480470,2682754,2850988,2392763,2925865⟩⟩
theorem sound86 : r86.Sound := confirm (p := r86)
theorem miss86 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨28812524264200,0,-8442674014650,-4244243079595,-8129572088800,12862015083700,33253459555,-1693680704850,1615301970329443750⟩ v ∨
    Row.Holds ⟨2531259625,0,0,922926885,-148897625,-119118100,-125600665,-387133825,-38086344821600⟩ v ∨
    Row.Holds ⟨-85,0,0,-31,5,3,4,13,64632927⟩ v :=
  splitRows (r86.split_orders v 7745 3845 hc h sound86 rfl (by decide +kernel))
def r87 : Round := ⟨⟨118,29,80,0,28,26,11,28,20⟩,false,180,83,0,0,12192,3135,206570,2929,186441,40009,2420840,⟨1066195,1398419,2742557,2688874,2159569,2822194⟩⟩
theorem sound87 : r87.Sound := confirm (p := r87)
theorem miss87 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨30851310101832,0,-11389560973824,-8588133192104,-12800297206224,17974150911816,623652183528,-2428249024080,2289406195918762008⟩ v ∨
    Row.Holds ⟨2845470408,0,0,891105664,-205696656,-34282776,61587504,-514241640,-41179716310128⟩ v ∨
    Row.Holds ⟨-83,0,0,-26,6,0,-2,15,65734800⟩ v :=
  splitRows (r87.split_orders v 7788 4402 hc h sound87 rfl (by decide +kernel))
def r92 : Round := ⟨⟨118,29,80,0,25,26,12,25,26⟩,false,180,83,0,0,12192,3135,206570,2929,186441,40009,2420840,⟨1066195,1398419,2622549,2688874,2201294,3059139⟩⟩
theorem sound92 : r92.Sound := confirm (p := r92)
theorem miss92 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨30566573227683,0,-11284442974656,-8508067715097,-12576557617785,17808261569379,665316556129,-2464124205474,2268276514173267777⟩ v ∨
    Row.Holds ⟨2819208627,0,0,882901422,0,-33966369,-39678644,-475529166,-40799655182682⟩ v ∨
    Row.Holds ⟨-83,0,0,-26,0,0,1,14,65734800⟩ v :=
  splitRows (r92.split_orders v 7879 4311 hc h sound92 rfl (by decide +kernel))
def r93 : Round := ⟨⟨118,29,80,0,25,26,13,25,26⟩,false,180,83,0,0,12192,3135,206570,2929,186441,40009,2420840,⟨1066195,1398419,2622549,2688874,2243256,3059139⟩⟩
theorem sound93 : r93.Sound := confirm (p := r93)
theorem miss93 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨27895879627875,0,-10298487192000,-7764027837945,-11477705885625,16252300099875,567028863625,-2309366563875,2070090360826154625⟩ v ∨
    Row.Holds ⟨2572885875,0,0,805776270,0,-30998625,-37215500,-402982125,-37234866380250⟩ v ∨
    Row.Holds ⟨-83,0,0,-26,0,0,1,13,65734800⟩ v :=
  splitRows (r93.split_orders v 8575 3615 hc h sound93 rfl (by decide +kernel))
def r95 : Round := ⟨⟨124,30,84,0,15,28,11,15,28⟩,false,172,83,0,0,8728,3410,235755,3195,213740,40175,2376552,⟨1122455,1468730,2327791,2854705,2242932,3237858⟩⟩
theorem sound95 : r95.Sound := confirm (p := r95)
theorem miss95 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨3076324325305,0,-1111987713375,-839252404375,-1230413481605,1754469503325,-80606256260,-228649914570,223594665535718400⟩ v ∨
    Row.Holds ⟨266536655,0,0,89894420,0,-3211285,-44123890,-54591845,-4092281772040⟩ v ∨
    Row.Holds ⟨-83,0,0,-28,0,0,13,17,65021540⟩ v :=
  splitRows (r95.split_orders v 8341 385 hc h sound95 rfl (by decide +kernel))
def r96 : Round := ⟨⟨124,30,87,1,15,28,11,15,29⟩,false,172,92,0,0,8728,3410,235755,3195,213740,40175,2721216,⟨1144290,1468730,2293216,2854705,2277077,3198167⟩⟩
theorem sound96 : r96.Sound := confirm (p := r96)
theorem miss96 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨3084058207492,0,-1026370157720,-699703148550,-1086546502006,1601275375210,-98612242618,-206172469236,203515680393172275⟩ v ∨
    Row.Holds ⟨291043196,0,0,91719895,0,-6327026,-46668077,-50616208,-3997677598379⟩ v ∨
    Row.Holds ⟨-92,0,0,-29,0,1,14,16,65010879⟩ v :=
  splitRows (r96.split_orders v 8347 379 hc h sound96 rfl (by decide +kernel))
def r97 : Round := ⟨⟨118,29,80,0,23,27,9,23,25⟩,false,181,65,0,0,10376,3135,206570,2929,186441,40215,1776330,⟨1071755,1405835,2557533,2744969,2088240,3035738⟩⟩
theorem sound97 : r97.Sound := confirm (p := r97)
theorem miss97 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨12357586539585,0,-4928606403840,-3740999139927,-5476214584827,7777956981060,175474399653,-990515931993,990773820349397910⟩ v ∨
    Row.Holds ⟨958930245,0,0,398233017,-29505546,-14752773,-64397025,-265549914,-17720706366594⟩ v ∨
    Row.Holds ⟨-65,0,0,-27,2,0,4,18,65734800⟩ v :=
  splitRows (r97.split_orders v 8673 1701 hc h sound97 rfl (by decide +kernel))
def r99 : Round := ⟨⟨118,29,80,0,15,27,13,15,25⟩,false,182,65,0,0,8559,3135,206570,2929,186441,40421,1785841,⟨1077315,1413251,2266597,2759396,2267194,3051884⟩⟩
theorem sound99 : r99.Sound := confirm (p := r99)
theorem miss99 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨1351554865920,0,-539540090880,-409612935168,-599597846400,851461705920,-83922372765,-118355247360,108469649747914560⟩ v ∨
    Row.Holds ⟨104395200,0,0,43353792,-3212160,-1606080,-21656985,-22485120,-1929187962240⟩ v ∨
    Row.Holds ⟨-65,0,0,-27,2,0,12,14,65734800⟩ v :=
  splitRows (r99.split_orders v 8365 192 hc h sound99 rfl (by decide +kernel))
def r101 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,176,94,0,0,19459,3135,206570,2929,186441,39185,2793075,⟨1242540,1368755,2372410,2591436,2335725,2607541⟩⟩
theorem sound101 : r101.Sound := confirm (p := r101)
theorem miss101 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨76332467068680,0,-10821228813480,9379519031928,-1380785881560,13710119237520,-1825335794528,-1593326595648,1454804304959470320⟩ v ∨
    Row.Holds ⟨8059228368,0,0,2914581456,0,-857364720,-525809680,-600155304,-94758435212088⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65638851⟩ v :=
  splitRows (r101.split_orders v 12713 6744 hc h sound101 rfl (by decide +kernel))
def r102 : Round := ⟨⟨118,29,80,0,25,27,12,25,25⟩,false,180,65,0,0,12192,3135,206570,2929,186441,40009,1766819,⟨1066195,1398419,2622549,2730542,2201294,3019592⟩⟩
theorem sound102 : r102.Sound := confirm (p := r102)
theorem miss102 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨28123113943584,0,-11205989938176,-8505142244676,-12448746311232,17684452871184,713175181800,-2391034388688,2252506734440866992⟩ v ∨
    Row.Holds ⟨2192464560,0,0,910486764,-67460448,-33730224,-73219848,-505953360,-40516003003872⟩ v ∨
    Row.Holds ⟨-65,0,0,-27,2,0,2,15,65734800⟩ v :=
  splitRows (r102.split_orders v 7944 4246 hc h sound102 rfl (by decide +kernel))
def r103 : Round := ⟨⟨118,29,80,0,27,27,12,27,25⟩,false,176,65,0,0,19459,3135,206570,2929,186441,39185,1728775,⟨1043955,1368755,2645888,2672834,2154298,2955008⟩⟩
theorem sound103 : r103.Sound := confirm (p := r103)
theorem miss103 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨70153868214000,0,-27847206105600,-21112644212208,-30911770560768,43946372135400,1893295971027,-5936307584808,5595713404080676920⟩ v ∨
    Row.Holds ⟨5572870680,0,0,2314520568,-171472944,-85736472,-10640781,-1286047080,-102984763964016⟩ v ∨
    Row.Holds ⟨-65,0,0,-27,2,0,0,15,65734800⟩ v :=
  splitRows (r103.split_orders v 12713 6744 hc h sound103 rfl (by decide +kernel))
def r104 : Round := ⟨⟨133,32,99,3,26,30,15,26,23⟩,false,156,89,0,0,10184,3894,288607,3664,263360,39544,2488940,⟨1245364,1539780,2710315,2995555,2582850,2886461⟩⟩
theorem sound104 : r104.Sound := confirm (p := r104)
theorem miss104 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨23112398845932,0,-6603414362512,-3391199219903,-6422413486522,10077016303816,-25525500656,-1386619226311,1265439940187028188⟩ v ∨
    Row.Holds ⟨1996168273,0,0,739939563,-224288570,-89715428,-162430019,-269146284,-30326281838270⟩ v ∨
    Row.Holds ⟨-89,0,0,-33,10,3,7,12,63919667⟩ v :=
  splitRows (r104.split_orders v 6959 3223 hc h sound104 rfl (by decide +kernel))
def r105 : Round := ⟨⟨118,29,80,0,25,27,13,25,25⟩,false,180,65,0,0,12192,3135,206570,2929,186441,40009,1766819,⟨1066195,1398419,2622549,2730542,2243256,3019592⟩⟩
theorem sound105 : r105.Sound := confirm (p := r105)
theorem miss105 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨28159993081296,0,-11220684870144,-8516309326668,-12465070927008,17707643310696,714760650300,-2460131375040,2255460550516259448⟩ v ∨
    Row.Holds ⟨2195339640,0,0,911680380,-67548912,-33774456,-73299612,-472842384,-40569133509168⟩ v ∨
    Row.Holds ⟨-65,0,0,-27,2,0,2,14,65734800⟩ v :=
  splitRows (r105.split_orders v 7932 4258 hc h sound105 rfl (by decide +kernel))
def r114 : Round := ⟨⟨125,31,86,0,24,25,9,24,25⟩,false,167,75,0,0,9266,3536,247040,3317,224316,39890,2077224,⟨1151034,1506108,2713720,2773118,2207300,3170048⟩⟩
theorem sound114 : r114.Sound := confirm (p := r114)
theorem miss114 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨15729348783330,0,-6107079284670,-4644848851300,-6826979673150,9470398311010,156060262540,-1245618930010,1235912915470573340⟩ v ∨
    Row.Holds ⟨1289959125,0,0,429857925,0,-17199455,-21698495,-275191280,-18038530412175⟩ v ∨
    Row.Holds ⟨-75,0,0,-25,0,0,1,16,64664910⟩ v :=
  splitRows (r114.split_orders v 6695 2569 hc h sound114 rfl (by decide +kernel))
def r115 : Round := ⟨⟨122,31,97,3,3,5,2,15,14⟩,true,172,74,0,0,5025,3440,235136,3224,213156,40376,2100615,⟨1297429,1604575,2388717,2460550,2363418,2655575⟩⟩
theorem sound115 : r115.Sound := confirm (p := r115)
theorem miss115 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨62216418334,0,-21538920396,-11911396434,-22170545278,30166522176,-4872564858,-1682743496,4230387489292552⟩ v ∨
    Row.Holds ⟨5189324,0,0,1191666,-210378,-280504,-245441,-210378,-18720766834⟩ v ∨
    Row.Holds ⟨-74,0,0,-17,3,3,2,3,64276297⟩ v :=
  splitRows (r115.split_orders v 5009 14 hc h sound115 rfl (by decide +kernel))
def rN2 : Round := ⟨⟨133,32,102,4,26,29,10,26,33⟩,false,156,4,0,0,10123,3894,288607,3664,263360,39544,51480,⟨1267468,1539780,2675685,2954218,2410825,3196643⟩⟩
theorem soundN2 : rN2.Sound := confirm (p := rN2)
theorem missN2 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨2410236392784,0,-6151461091248,-2481934517436,-5476321113450,9256016162976,-170712361710,-1124224287318,1153146362575980168⟩ v ∨
    Row.Holds ⟨90359016,0,0,745242564,0,-112948770,-163430718,-338846310,-30303002913546⟩ v ∨
    Row.Holds ⟨-4,0,0,-33,0,4,7,15,63909006⟩ v :=
  splitRows (rN2.split_orders v 6798 3323 hc h soundN2 rfl (by decide +kernel))
def rN4 : Round := ⟨⟨133,32,99,3,30,29,11,30,32⟩,false,156,208,0,0,10182,3894,288607,3664,263360,39544,8183328,⟨1245364,1539780,2868596,2954218,2417703,3235537⟩⟩
theorem soundN4 : rN4.Sound := confirm (p := rN4)
theorem missN4 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨1023253394976,0,-7203093236784,-3655965465394,-6882665976981,10992144972312,-93887852814,-1385859519855,1380358913483368116⟩ v ∨
    Row.Holds ⟨5088865392,0,0,782653472,0,-97862796,-55348218,-366985485,-33080316274890⟩ v ∨
    Row.Holds ⟨-208,0,0,-32,0,3,2,15,63919667⟩ v :=
  splitRows (rN4.split_orders v 6291 3889 hc h soundN4 rfl (by decide +kernel))
def rN5 : Round := ⟨⟨133,32,99,3,17,29,12,17,30⟩,false,156,4,0,0,10022,3894,288607,3664,263360,39544,51480,⟨1245364,1539780,2372888,2954218,2458520,3157775⟩⟩
theorem soundN5 : rN5.Sound := confirm (p := rN5)
theorem missN5 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨576612498176,0,-1591099434496,-806843898432,-1527485937120,2428067369728,-197311729664,-313003699008,304909045940031104⟩ v ∨
    Row.Holds ⟨21617024,0,0,172899584,-10808512,-21617024,-84436776,-75659584,-7307148580160⟩ v ∨
    Row.Holds ⟨-4,0,0,-32,2,3,15,14,63919667⟩ v :=
  splitRows (rN5.split_orders v 9448 572 hc h soundN5 rfl (by decide +kernel))
def rM1 : Round := ⟨⟨118,28,109,9,30,15,9,30,24⟩,false,177,4,0,0,24920,3045,199955,2842,180264,38773,51330,⟨1277522,1403845,2486617,2241803,2371610,2265486⟩⟩
theorem soundM1 : rM1.Sound := confirm (p := rM1)
theorem missM1 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨16105305936944,0,-19607087005576,14343155480248,-3675931077896,23473775981320,-2387087831632,-2093525245056,2723899228822493232⟩ v ∨
    Row.Holds ⟨620855648,0,0,3724393128,0,-1552139120,918460032,465641736,-116192979309288⟩ v ∨
    Row.Holds ⟨-4,0,0,-24,0,9,-6,-3,65282221⟩ v :=
  splitRows (rM1.split_orders v 12572 12346 hc h soundM1 rfl (by decide +kernel))
def rM2 : Round := ⟨⟨118,29,107,9,30,25,6,30,34⟩,false,176,185,0,0,19450,3135,206570,2929,186441,39185,7252075,⟨1242540,1368755,2450604,2591436,2213832,2607541⟩⟩
theorem soundM2 : rM2.Sound := confirm (p := rM2)
theorem missM2 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨-265277860350,0,-11748086015465,10173252508539,-1499052610855,14884414964410,-1820809528808,-1326016981946,1579410841866884310⟩ v ∨
    Row.Holds ⟨17219790935,0,0,3163974482,0,-930799510,-380998984,-930799510,-102874661163779⟩ v ∨
    Row.Holds ⟨-185,0,0,-34,0,9,4,10,65638851⟩ v :=
  splitRows (rM2.split_orders v 8509 10939 hc h soundM2 rfl (by decide +kernel))
def rM3 : Round := ⟨⟨133,32,99,3,28,30,11,28,33⟩,false,156,210,0,0,10182,3894,288607,3664,263360,39544,8301780,⟨1245364,1539780,2788777,2995555,2417703,3274456⟩⟩
theorem soundM3 : rM3.Sound := confirm (p := rM3)
theorem missM3 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨57373192560,0,-6866498317376,-3526647450556,-6504650722836,10478490625568,-26065052664,-1279282259472,1315855819886666224⟩ v ∨
    Row.Holds ⟨4897711560,0,0,769410576,0,-93289744,-122613588,-373158976,-31534498939960⟩ v ∨
    Row.Holds ⟨-210,0,0,-33,0,3,5,16,63919667⟩ v :=
  splitRows (rM3.split_orders v 6698 3482 hc h soundM3 rfl (by decide +kernel))
def rM4 : Round := ⟨⟨131,31,89,0,21,29,16,21,29⟩,false,162,4,0,0,8539,3728,271712,3503,247473,39953,51840,⟨1183436,1542788,2634203,2971889,2533142,3368021⟩⟩
theorem soundM4 : rM4.Sound := confirm (p := rM4)
theorem missM4 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨828559420592,0,-2757608314272,-2077862316658,-3039852002352,4327913048788,-19045716868,-618833482712,555553006559934152⟩ v ∨
    Row.Holds ⟨30695344,0,0,222482026,0,-7673836,-65336588,-99759868,-9978028040376⟩ v ∨
    Row.Holds ⟨-4,0,0,-29,0,0,8,13,64129965⟩ v :=
  splitRows (rM4.split_orders v 7516 1021 hc h soundM4 rfl (by decide +kernel))
def rM5 : Round := ⟨⟨118,30,80,0,28,27,13,28,28⟩,false,173,4,0,0,17601,3224,213156,3015,192590,39172,53630,⟨1042775,1370435,2690202,2676137,2201041,3078918⟩⟩
theorem soundM5 : rM5.Sound := confirm (p := rM5)
theorem missM5 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨7597414942284,0,-24155029012680,-18301862485020,-26805182030982,38229612846840,1474420619074,-5404545830976,4846233913370814696⟩ v ∨
    Row.Holds ⟨294879192,0,0,1990049658,73719798,-73719798,64109302,-1032077172,-88550599522044⟩ v ∨
    Row.Holds ⟨-4,0,0,-27,-1,0,-1,14,65734800⟩ v :=
  splitRows (rM5.split_orders v 10726 6873 hc h soundM5 rfl (by decide +kernel))
def rM6 : Round := ⟨⟨133,33,90,0,22,32,16,22,32⟩,false,151,4,0,0,13342,3995,296990,3762,271249,38945,51340,⟨1161019,1517419,2624486,3034545,2488357,3422493⟩⟩
theorem soundM6 : rM6.Sound := confirm (p := rM6)
theorem missM6 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨1384036686760,0,-4723005315600,-3592469954274,-5141078749092,7478091749700,21931351,-1019501248428,947380258534943246⟩ v ∨
    Row.Holds ⟨53007916,0,0,423994144,0,-13251979,-139531938,-212031664,-18341971370047⟩ v ∨
    Row.Holds ⟨-4,0,0,-32,0,0,10,16,63951650⟩ v :=
  splitRows (rM6.split_orders v 12259 1081 hc h soundM6 rfl (by decide +kernel))
def rM7 : Round := ⟨⟨131,31,94,0,39,42,11,39,52⟩,false,153,4,0,0,26376,3728,271712,3503,247473,37928,48960,⟨1228280,1591104,3378866,3535181,2363817,4244172⟩⟩
theorem soundM7 : rM7.Sound := confirm (p := rM7)
theorem missM7 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨3821768676960,0,-13494913952520,-13064784505045,-12263305553655,19804224371880,-532684269,-163802838420,2766614855877470520⟩ v ∨
    Row.Holds ⟨148776420,0,0,1561996930,371941050,-37194105,-153304398,-1153017255,-15200895966555⟩ v ∨
    Row.Holds ⟨-4,0,0,-42,-10,0,3,31,63238390⟩ v :=
  splitRows (rM7.split_orders v 24879 1495 hc h soundM7 rfl (by decide +kernel))
def rM8 : Round := ⟨⟨117,29,85,0,23,18,8,23,44⟩,true,164,4,0,0,42839,3105,203030,2900,183135,36520,49200,⟨1078790,1404953,2493076,2326217,2017868,3629190⟩⟩
theorem soundM8 : rM8.Sound := confirm (p := rM8)
theorem missM8 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨44220223222560,0,-148874903663706,-120521153225088,-161331240283686,215760729947400,6664664320182,-25949255887962,30534054584102422650⟩ v ∨
    Row.Holds ⟨1825773048,0,0,8214227604,11867524812,-456443262,2267971812,-4564432620,-81489728451384⟩ v ∨
    Row.Holds ⟨-4,0,0,-18,-26,0,-5,10,64843225⟩ v :=
  splitRows (rM8.split_orders v 22938 19899 hc h soundM8 rfl (by decide +kernel))
end Quartz72.Pressure.Deck.Adjust.Round
end
end UnitRevisedQuartzPlans0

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
