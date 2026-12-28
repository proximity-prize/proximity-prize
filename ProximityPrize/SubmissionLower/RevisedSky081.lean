-- Optimized O(1) closed-form / pure-Nat kernel evaluators over iwantaname21's 71.12
-- submission be9d010b (commit 31573dfd5); all mathematical theorems preserved.
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.RevisedSky080
set_option linter.all false
set_option Elab.async false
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
def negPart : ℤ → ℕ
  | .ofNat _ => 0
  | .negSucc k => k + 1

private theorem negPart_eq (z : ℤ) : negPart z = (-z).toNat := by
  cases z with
  | ofNat n => cases n <;> rfl
  | negSucc k => rfl

def intAdd : ℤ → ℤ → ℤ
  | .ofNat a, .ofNat b => .ofNat (a + b)
  | .negSucc a, .negSucc b => .negSucc (a + b + 1)
  | .ofNat a, .negSucc b => cond (Nat.ble (b + 1) a) (.ofNat (a - (b + 1))) (.negSucc (b - a))
  | .negSucc a, .ofNat b => cond (Nat.ble (a + 1) b) (.ofNat (b - (a + 1))) (.negSucc (a - b))

private theorem intAdd_eq (x y : ℤ) : intAdd x y = x + y := by
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b => rfl
    | negSucc b =>
      dsimp only [intAdd]
      by_cases h : b + 1 ≤ a
      · rw [Nat.ble_eq.mpr h, cond_true]; simp only [Int.ofNat_eq_coe, Int.negSucc_eq]; omega
      · rw [Bool.eq_false_iff.mpr fun ht => h (Nat.ble_eq.mp ht), cond_false]
        simp only [Int.ofNat_eq_coe, Int.negSucc_eq]; omega
  | negSucc a =>
    cases y with
    | ofNat b =>
      dsimp only [intAdd]
      by_cases h : a + 1 ≤ b
      · rw [Nat.ble_eq.mpr h, cond_true]; simp only [Int.ofNat_eq_coe, Int.negSucc_eq]; omega
      · rw [Bool.eq_false_iff.mpr fun ht => h (Nat.ble_eq.mp ht), cond_false]
        simp only [Int.ofNat_eq_coe, Int.negSucc_eq]; omega
    | negSucc b => rfl

def intMulNat (k : ℕ) : ℤ → ℤ
  | .ofNat a => .ofNat (k * a)
  | .negSucc a => cond (Nat.beq k 0) (.ofNat 0) (.negSucc (k * (a + 1) - 1))

private theorem intMulNat_eq (k : ℕ) (x : ℤ) : intMulNat k x = (k : ℤ) * x := by
  cases x with
  | ofNat a => rfl
  | negSucc a =>
    cases k with
    | zero => simp [intMulNat]
    | succ k =>
      dsimp only [intMulNat]
      have hf : Nat.beq (k + 1) 0 = false :=
        Bool.eq_false_iff.mpr fun ht => by rw [Nat.beq_eq] at ht; omega
      rw [hf, cond_false]
      have hpos : 1 ≤ (k + 1) * (a + 1) := Nat.succ_le_of_lt (by positivity)
      simp only [Int.negSucc_eq, Nat.cast_sub hpos]
      push_cast; ring

def add :=
  mk (intAdd r.a s.a) (intAdd r.b s.b) (intAdd r.m s.m) (intAdd r.n s.n)
    (intAdd r.j s.j) (intAdd r.x s.x) (intAdd r.M s.M) (intAdd r.R s.R) (intAdd r.c s.c)

private theorem add_eq :
    r.add s = mk (r.a+s.a) (r.b+s.b) (r.m+s.m) (r.n+s.n) (r.j+s.j) (r.x+s.x)
      (r.M+s.M) (r.R+s.R) (r.c+s.c) := by
  simp only [add, intAdd_eq]

def times (k : ℕ) :=
  mk (intMulNat k r.a) (intMulNat k r.b) (intMulNat k r.m) (intMulNat k r.n)
    (intMulNat k r.j) (intMulNat k r.x) (intMulNat k r.M) (intMulNat k r.R) (intMulNat k r.c)

private theorem times_eq (k : ℕ) :
    r.times k = mk (k*r.a) (k*r.b) (k*r.m) (k*r.n) (k*r.j) (k*r.x) (k*r.M) (k*r.R) (k*r.c) := by
  simp only [times, intMulNat_eq]

def check : Bool :=
  match r.c with
  | .negSucc _ => false
  | .ofNat c =>
    Nat.blt (262144 * (negPart r.a + negPart r.b + negPart r.m + negPart r.n +
      negPart r.j + negPart r.x + negPart r.M + negPart r.R)) c

variable {r s v}
theorem sum (h₁ : r.Holds v) (h₂ : s.Holds v) : (r.add s).Holds v := by
  unfold Holds dot at *
  rw [add_eq]
  linarith only [h₁,h₂]
theorem mul (h₁ : r.Holds v) (k : ℕ) : (r.times k).Holds v := by
  unfold Holds dot at *
  rw [times_eq]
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
  cases hrc : r.c with
  | negSucc _ => rw [hrc] at ht; exact Bool.false_ne_true ht
  | ofNat c =>
    rw [hrc, Nat.blt_eq] at ht
    simp only [negPart_eq] at ht
    have hm : (262144 : ℤ) * (((-r.a).toNat : ℤ) + (-r.b).toNat + (-r.m).toNat +
        (-r.n).toNat + (-r.j).toNat + (-r.x).toNat + (-r.M).toNat + (-r.R).toNat) < r.c := by
      rw [hrc]
      have hcast : ((262144 * ((-r.a).toNat + (-r.b).toNat + (-r.m).toNat + (-r.n).toNat +
          (-r.j).toNat + (-r.x).toNat + (-r.M).toNat + (-r.R).toNat) : ℕ) : ℤ) < (c : ℤ) :=
        Int.ofNat_lt.mpr ht
      simpa [Nat.cast_mul, Nat.cast_add] using hcast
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
  simp only [Row.dot,margin,Row.add,Row.times,Row.intAdd_eq,Row.intMulNat_eq]
  push_cast
  ring
theorem floor_dot :
    p.floorRow.dot v = p.yieldRow.dot v - (d₀ : ℤ)*p.d.B - v.x := by
  simp only [Row.dot,floorRow,Row.add,Row.intAdd_eq]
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
  h0 : Row.Holds ⟨1,-1,0,0,0,0,0,0,970⟩ v
  h1 : Row.Holds ⟨-1,1,0,0,0,0,0,0,-5460⟩ v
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
  h12 : Row.Holds ⟨0,0,-1476,-1452,-1428,2052,0,0,303067080⟩ v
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

def qSum (N : ℕ) : ℕ := (N * (N + 1) * (2 * N + 1) / 6 - (N + 1) / 2) / 4

def tailSum (w N : ℕ) : ℕ :=
  let cut := 2 * w + 1
  cond (Nat.ble N cut) (qSum N)
    (let c := N - cut
     qSum cut + c * (w + 1) * (N + cut + 1) / 2 - c * (w + 1) * (w + 1))

def rowsLeft (w m n : ℕ) : ℕ :=
  let n1 := cond (Nat.ble n (w + 1)) n (w + 1)
  let h := (m + 1) / 2
  let p1 := cond (Nat.ble n1 h) n1 h
  p1 * (p1 + 1) / 2 * (m + 1) - p1 * (p1 + 1) * (2 * p1 + 1) / 6 +
    (n1 - p1) * (h * (m + 1) - h * h)

def rowsRight (w m n : ℕ) : ℕ :=
  cond (Nat.ble n (w + 1)) 0
    (let hi := cond (Nat.ble n (m + w + 1)) n (m + w + 1)
     tailSum w m - tailSum w (m + w + 1 - hi))

def rowsFast (w m n : ℕ) : ℕ := rowsLeft w m n + rowsRight w m n

private theorem ble_false' {a b : ℕ} (h : ¬ a ≤ b) : Nat.ble a b = false :=
  Bool.eq_false_iff.mpr fun ht => h (Nat.ble_eq.mp ht)

private theorem dvd2_consec (n : ℕ) : 2 ∣ n * (n + 1) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (k + k + 1), by ring⟩
  · exact ⟨(2 * k + 1) * (k + 1), by ring⟩

private theorem dvd6_sq (n : ℕ) : 6 ∣ n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => exact ⟨0, rfl⟩
  | succ n ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨q + (n + 1) * (n + 1), ?_⟩
    have : (n + 1) * (n + 1 + 1) * (2 * (n + 1) + 1) =
        n * (n + 1) * (2 * n + 1) + 6 * ((n + 1) * (n + 1)) := by ring
    omega

private theorem dvd4_qSum (N : ℕ) : 4 ∣ (N * (N + 1) * (2 * N + 1) / 6 - (N + 1) / 2) := by
  induction N with
  | zero => exact ⟨0, rfl⟩
  | succ N ih =>
    obtain ⟨q, hq⟩ := ih
    have hdN := dvd6_sq N
    have hsqN : (N + 1) * (N + 1 + 1) * (2 * (N + 1) + 1) / 6 =
        N * (N + 1) * (2 * N + 1) / 6 + (N + 1) * (N + 1) := by
      have : (N + 1) * (N + 1 + 1) * (2 * (N + 1) + 1) =
          N * (N + 1) * (2 * N + 1) + 6 * ((N + 1) * (N + 1)) := by ring
      omega
    rw [hsqN]
    have hgeN : (N + 1) / 2 ≤ N * (N + 1) * (2 * N + 1) / 6 := by
      have : 3 * (N + 1) ≤ N * (N + 1) * (2 * N + 1) ∨ N = 0 := by
        cases N with
        | zero => exact Or.inr rfl
        | succ k => left; nlinarith
      rcases this with h | rfl <;> omega
    rcases Nat.even_or_odd (N + 1) with ⟨t, ht⟩ | ⟨t, ht⟩
    · refine ⟨q + t * t, ?_⟩
      have h1 : (N + 1 + 1) / 2 = (N + 1) / 2 := by omega
      have h2 : (N + 1) * (N + 1) = 4 * (t * t) := by rw [ht]; ring
      omega
    · refine ⟨q + t * (t + 1), ?_⟩
      have h1 : (N + 1 + 1) / 2 = (N + 1) / 2 + 1 := by omega
      have h2 : (N + 1) * (N + 1) = 4 * (t * (t + 1)) + 1 := by rw [ht]; ring
      omega

private theorem qSum_succ (N : ℕ) :
    qSum (N + 1) = qSum N + (N + 1) / 2 * (N + 1) - (N + 1) / 2 * ((N + 1) / 2) := by
  unfold qSum
  have hd0 := dvd6_sq N
  have hsq : (N + 1) * (N + 1 + 1) * (2 * (N + 1) + 1) / 6 =
      N * (N + 1) * (2 * N + 1) / 6 + (N + 1) * (N + 1) := by
    have : (N + 1) * (N + 1 + 1) * (2 * (N + 1) + 1) =
        N * (N + 1) * (2 * N + 1) + 6 * ((N + 1) * (N + 1)) := by ring
    omega
  rw [hsq]
  have hmod := dvd4_qSum N
  have hge : (N + 1) / 2 ≤ N * (N + 1) * (2 * N + 1) / 6 := by
    have : 3 * (N + 1) ≤ N * (N + 1) * (2 * N + 1) ∨ N = 0 := by
      cases N with
      | zero => exact Or.inr rfl
      | succ k => left; nlinarith
    rcases this with h | rfl <;> omega
  rcases Nat.even_or_odd (N + 1) with ⟨t, ht⟩ | ⟨t, ht⟩
  · have hdiv : (N + 1) / 2 = t := by omega
    have hdiv2 : (N + 1 + 1) / 2 = (N + 1) / 2 := by omega
    have hmul : (N + 1) * (N + 1) = 4 * (t * t) := by rw [ht]; ring
    have hstep : t * (N + 1) = t * t + t * t := by rw [ht]; ring
    rw [hdiv2, hdiv]
    omega
  · have hdiv : (N + 1) / 2 = t := by omega
    have hdiv2 : (N + 1 + 1) / 2 = (N + 1) / 2 + 1 := by omega
    have hmul : (N + 1) * (N + 1) = 4 * (t * (t + 1)) + 1 := by rw [ht]; ring
    have hstep : t * (N + 1) = t * t + t * (t + 1) := by rw [ht]; ring
    rw [hdiv2, hdiv]
    omega

private theorem tailSum_succ (w N : ℕ) :
    tailSum w (N + 1) = tailSum w N +
      (min (w + 1) ((N + 1) / 2) * (N + 1) - min (w + 1) ((N + 1) / 2) * min (w + 1) ((N + 1) / 2)) := by
  unfold tailSum; dsimp only
  by_cases h1 : N + 1 ≤ 2 * w + 1
  · have h0 : N ≤ 2 * w + 1 := by omega
    rw [Nat.ble_eq.mpr h1, Nat.ble_eq.mpr h0, cond_true, cond_true]
    have hm : min (w + 1) ((N + 1) / 2) = (N + 1) / 2 := Nat.min_eq_right (by omega)
    rw [hm, qSum_succ]
    have hle : (N + 1) / 2 * ((N + 1) / 2) ≤ (N + 1) / 2 * (N + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  · rw [ble_false' h1, cond_false]
    have hm : min (w + 1) ((N + 1) / 2) = w + 1 := Nat.min_eq_left (by omega)
    rw [hm]
    by_cases h0 : N ≤ 2 * w + 1
    · have heq : N = 2 * w + 1 := by omega
      subst heq
      rw [Nat.ble_eq.mpr (le_refl _), cond_true]
      have hc : 2 * w + 1 + 1 - (2 * w + 1) = 1 := by omega
      rw [hc]
      have hdiv : 1 * (w + 1) * (2 * w + 1 + 1 + (2 * w + 1) + 1) / 2 = (w + 1) * (2 * w + 1 + 1) := by
        have : 1 * (w + 1) * (2 * w + 1 + 1 + (2 * w + 1) + 1) = 2 * ((w + 1) * (2 * w + 1 + 1)) := by ring
        rw [this, Nat.mul_div_cancel_left _ (by decide)]
      rw [hdiv]
      have hle : (w + 1) * (w + 1) ≤ (w + 1) * (2 * w + 1 + 1) := Nat.mul_le_mul_left _ (by omega)
      have hle2 : 1 * (w + 1) * (w + 1) = (w + 1) * (w + 1) := by ring
      rw [hle2]; omega
    · rw [ble_false' h0, cond_false]
      set c := N - (2 * w + 1)
      have hc1 : N + 1 - (2 * w + 1) = c + 1 := by omega
      have hN : N = 2 * w + 1 + c := by omega
      rw [hc1]
      have hd0 : 2 ∣ c * (w + 1) * (N + (2 * w + 1) + 1) := by
        rcases Nat.even_or_odd c with ⟨k, hk⟩ | ⟨k, hk⟩
        · exact ⟨k * (w + 1) * (N + (2 * w + 1) + 1), by rw [hk]; ring⟩
        · exact ⟨(2 * k + 1) * (w + 1) * (2 * w + 2 + k), by rw [hN, hk]; ring⟩
      have hnum : (c + 1) * (w + 1) * (N + 1 + (2 * w + 1) + 1) =
          c * (w + 1) * (N + (2 * w + 1) + 1) + 2 * ((w + 1) * (N + 1)) := by
        rw [hN]; ring
      have hdiv : (c + 1) * (w + 1) * (N + 1 + (2 * w + 1) + 1) / 2 =
          c * (w + 1) * (N + (2 * w + 1) + 1) / 2 + (w + 1) * (N + 1) := by
        rw [hnum]; omega
      rw [hdiv]
      have hsub1 : c * (w + 1) * (w + 1) ≤ c * (w + 1) * (N + (2 * w + 1) + 1) / 2 := by
        have hle2 : 2 * (w + 1) ≤ N + (2 * w + 1) + 1 := by omega
        have hmul2 : c * (w + 1) * (2 * (w + 1)) ≤ c * (w + 1) * (N + (2 * w + 1) + 1) :=
          Nat.mul_le_mul_left (c * (w + 1)) hle2
        have hring : c * (w + 1) * (2 * (w + 1)) = 2 * (c * (w + 1) * (w + 1)) := by ring
        omega
      have hsub2 : (w + 1) * (w + 1) ≤ (w + 1) * (N + 1) := Nat.mul_le_mul_left _ (by omega)
      have hmul : (c + 1) * (w + 1) * (w + 1) = c * (w + 1) * (w + 1) + (w + 1) * (w + 1) := by ring
      rw [hmul]; omega

private theorem tailSum_mono {w a b : ℕ} (h : a ≤ b) : tailSum w a ≤ tailSum w b := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => rw [tailSum_succ]; omega

private theorem rowsLeft_succ (w m n : ℕ) :
    rowsLeft w m (n + 1) = rowsLeft w m n + if n < w + 1 then row w m n else 0 := by
  unfold rowsLeft; dsimp only
  by_cases hn : n + 1 ≤ w + 1
  · have hn0 : n ≤ w + 1 := by omega
    rw [Nat.ble_eq.mpr hn, Nat.ble_eq.mpr hn0, cond_true, cond_true, if_pos (by omega)]
    unfold row; dsimp only
    have hmin : min n w = n := Nat.min_eq_left (by omega)
    rw [hmin, show m + n - n + 1 = m + 1 by omega]
    set h := (m + 1) / 2
    by_cases hp : n + 1 ≤ h
    · have hp0 : n ≤ h := by omega
      rw [Nat.ble_eq.mpr hp, Nat.ble_eq.mpr hp0, cond_true, cond_true]
      have hmk : min (n + 1) h = n + 1 := Nat.min_eq_left hp
      rw [hmk]; simp only [Nat.sub_self, zero_mul, add_zero]
      have hd2 := dvd2_consec n
      have hd6 := dvd6_sq n
      have h1 : (n + 1) * (n + 1 + 1) / 2 = n * (n + 1) / 2 + (n + 1) := by
        have : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
        omega
      have h2 : (n + 1) * (n + 1 + 1) * (2 * (n + 1) + 1) / 6 =
          n * (n + 1) * (2 * n + 1) / 6 + (n + 1) * (n + 1) := by
        have : (n + 1) * (n + 1 + 1) * (2 * (n + 1) + 1) =
            n * (n + 1) * (2 * n + 1) + 6 * ((n + 1) * (n + 1)) := by ring
        omega
      rw [h1, h2, Nat.add_mul]
      have hle0 : n * (n + 1) * (2 * n + 1) / 6 ≤ n * (n + 1) / 2 * (m + 1) := by
        have h3 : 2 * n + 1 ≤ 3 * (m + 1) := by omega
        have h2e : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.mul_div_cancel' hd2
        have h6e : 6 * (n * (n + 1) * (2 * n + 1) / 6) = n * (n + 1) * (2 * n + 1) := Nat.mul_div_cancel' hd6
        have hmul6 : 6 * (n * (n + 1) / 2 * (m + 1)) = n * (n + 1) * (3 * (m + 1)) := by
          calc 6 * (n * (n + 1) / 2 * (m + 1))
              = (2 * (n * (n + 1) / 2)) * (3 * (m + 1)) := by ring
            _ = n * (n + 1) * (3 * (m + 1)) := by rw [h2e]
        have hle6 : n * (n + 1) * (2 * n + 1) ≤ n * (n + 1) * (3 * (m + 1)) :=
          Nat.mul_le_mul_left (n * (n + 1)) h3
        omega
      have hle1 : (n + 1) * (n + 1) ≤ (n + 1) * (m + 1) := Nat.mul_le_mul_left _ (by omega)
      omega
    · rw [ble_false' hp, cond_false]
      have hmk : min (n + 1) h = h := Nat.min_eq_right (by omega)
      rw [hmk]
      by_cases hp0 : n ≤ h
      · have heq : n = h := by omega
        subst heq
        rw [Nat.ble_eq.mpr (le_refl _), cond_true, Nat.sub_self, zero_mul, add_zero]
        have : h + 1 - h = 1 := by omega
        rw [this, one_mul]
      · rw [ble_false' hp0, cond_false]
        have : n + 1 - h = (n - h) + 1 := by omega
        rw [this, Nat.add_mul, one_mul]; omega
  · rw [ble_false' hn, cond_false, if_neg (by omega), add_zero]
    have hn0 : ¬ n ≤ w + 1 ∨ n = w + 1 := by omega
    rcases hn0 with hgt | rfl
    · rw [ble_false' hgt, cond_false]
    · rw [Nat.ble_eq.mpr (le_refl _), cond_true]

private theorem rowsRight_succ (w m n : ℕ) :
    rowsRight w m (n + 1) = rowsRight w m n + if w + 1 ≤ n then row w m n else 0 := by
  unfold rowsRight; dsimp only
  by_cases hn : n + 1 ≤ w + 1
  · have hn0 : n ≤ w + 1 := by omega
    rw [Nat.ble_eq.mpr hn, Nat.ble_eq.mpr hn0, cond_true, cond_true, if_neg (by omega)]
  · rw [ble_false' hn, cond_false]
    by_cases hlt : n < w + 1
    · have heq : n = w := by omega
      have hn0 : n ≤ w + 1 := by omega
      rw [Nat.ble_eq.mpr hn0, cond_true, if_neg (by omega), zero_add]
      have hhi : cond (Nat.ble (n + 1) (m + w + 1)) (n + 1) (m + w + 1) = n + 1 := by
        rw [Nat.ble_eq.mpr (by omega), cond_true]
      rw [hhi, show m + w + 1 - (n + 1) = m by omega, Nat.sub_self]
    · rw [if_pos (by omega)]
      have hw : w + 1 ≤ n := by omega
      by_cases heq : n = w + 1
      · rw [heq, Nat.ble_eq.mpr (le_refl _), cond_true, zero_add]
        by_cases hm0 : m = 0
        · subst hm0
          have hhi : cond (Nat.ble (w + 1 + 1) (0 + w + 1)) (w + 1 + 1) (0 + w + 1) = w + 1 := by
            rw [ble_false' (by omega), cond_false]; omega
          rw [hhi, show 0 + w + 1 - (w + 1) = 0 by omega, Nat.sub_self]
          unfold row; dsimp only
          rw [Nat.min_eq_right (show w ≤ w + 1 by omega), show 0 + w - (w + 1) + 1 = 1 by omega]
          simp
        · have hhi : cond (Nat.ble (w + 1 + 1) (m + w + 1)) (w + 1 + 1) (m + w + 1) = w + 2 := by
            rw [Nat.ble_eq.mpr (by omega), cond_true]
          rw [hhi, show m + w + 1 - (w + 2) = m - 1 by omega]
          have hm1 : m = (m - 1) + 1 := by omega
          conv_lhs => rw [hm1, tailSum_succ, Nat.add_sub_cancel]
          unfold row; dsimp only
          rw [Nat.min_eq_right (show w ≤ w + 1 by omega),
            show m + w - (w + 1) + 1 = (m - 1) + 1 by omega]
          omega
      · rw [ble_false' (show ¬ n ≤ w + 1 by omega), cond_false]
        by_cases hcap : n + 1 ≤ m + w + 1
        · have hcap0 : n ≤ m + w + 1 := by omega
          rw [Nat.ble_eq.mpr hcap, Nat.ble_eq.mpr hcap0, cond_true, cond_true]
          set v := m + w + 1 - (n + 1)
          have hv0 : m + w + 1 - n = v + 1 := by omega
          have hmono : tailSum w (v + 1) ≤ tailSum w m := tailSum_mono (by omega)
          rw [tailSum_succ] at hmono
          rw [hv0, tailSum_succ]
          have hrow : row w m n =
              min (w + 1) ((v + 1) / 2) * (v + 1) -
                min (w + 1) ((v + 1) / 2) * min (w + 1) ((v + 1) / 2) := by
            unfold row; dsimp only
            rw [Nat.min_eq_right (show w ≤ n by omega),
              show m + w - n + 1 = v + 1 by omega]
          rw [hrow]
          omega
        · rw [ble_false' hcap, cond_false]
          have hcap0 : ¬ n ≤ m + w + 1 ∨ n = m + w + 1 := by omega
          have hrow0 : row w m n = 0 := by
            unfold row; dsimp only
            rw [Nat.min_eq_right (show w ≤ n by omega),
              show m + w - n + 1 = 1 by omega]
            simp
          rw [hrow0, add_zero]
          rcases hcap0 with hgt | rfl
          · rw [ble_false' hgt, cond_false]
          · rw [Nat.ble_eq.mpr (le_refl _), cond_true]

theorem rowsFast_eq (w m n : ℕ) : rowsFast w m n = rows w m n := by
  induction n with
  | zero =>
    unfold rowsFast rowsLeft rowsRight rows; dsimp only
    simp [show Nat.ble 0 (w + 1) = true from rfl, show Nat.ble 0 ((m + 1) / 2) = true from rfl]
  | succ n ih =>
    rw [rows, ← ih, rowsFast, rowsLeft_succ, rowsRight_succ]
    unfold rowsFast
    by_cases h : n < w + 1
    · rw [if_pos h, if_neg (by omega)]; omega
    · rw [if_neg h, if_pos (by omega)]; omega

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
  let a := rowsFast p.d.w (p.due t) (p.d.B + 1) + rowsFast p.d.w (backup p.d t) (p.d.B + 1)
  let b := rowsFast (p.d.w - 1) (p.due t - t.main) (p.d.B - 4 + 1) +
    rowsFast (p.d.w - 1) (backup p.d t - t.second) (p.d.B - 4 + 1)
  let v := pulse p.d t
  let e := v * (p.s + p.d.B) + (v * (v - 1) + v * p.d.w) * (v + 3)
  let l := p.plus t * (p.s + p.d.w)
  let r := p.minus t * (p.s + p.d.w - 2)
  Nat.ble (p.s * a + (e + l - r)) (p.bill.atTag t + (p.s - 1) * b) &&
    Nat.ble (a + b + v + p.plus t) 10000000 && Nat.ble r l
theorem by_test {t : Tag} (h : p.goodTest t) : p.Good t := by
  unfold goodTest at h; dsimp only at h
  simp only [rowsFast_eq, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  simpa only [Good,allFee,shadow,main,need,gain,charge_eq,extra,mobileFee,
    pulse_eq,quick,due] using (⟨h1, h2, h3⟩ : _ ∧ _ ∧ _)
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
