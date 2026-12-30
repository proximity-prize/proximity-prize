-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.RevisedSky077

set_option Elab.async false
-- Source module RevisedSky081
section
set_option Elab.async false
set_option linter.all false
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
  obtain ⟨_,hf,hc⟩ := hr
  unfold floor at hf
  unfold ceiling at hc
  unfold height
  omega
theorem produce (hs : p.Sound) (hr : p.Ready v) :
    let H := p.height v
    let M := layers (p.d.B-4) (p.d.w-1) (H-(4*d₀+v.x))
    M ≤ 10000*80000000 ∧
    (p.s-1)*M + (v.charge p + v.penalty p) + p.bank*v.a + 1000000 ≤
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
    (hb : (p.s*E+p.d.B)*f+x ≤ E*(v.charge p + v.penalty p) + (p.s*E-e-p.d.B)*g +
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
private theorem add_penalty {l x c r w E a b : ℕ}
    (h : l + x ≤ E*c + r + w) (hk : a ≤ b) :
    l + (x + E*a) ≤ E*(c+b) + r + w := by
  rw [Nat.mul_add]
  have := Nat.mul_le_mul_left E hk
  omega
theorem fit_actual (R : Cards P A q) (hs : p.Sound) (hr : p.Ready (profile R a b))
    (ha : a ≤ 21100) (he : 1000000000 ≤ degreeOf 3 P) (hP : 4*d₀ ≤ ht P) :
    let E := degreeOf 3 P+4
    fit R p.boost p.d (p.s*E) (p.height (profile R a b)) a p.u E := by
  have hy : 2*cnt q 4*limit p.boost p.d +
      Cards.count R.tags Tag.moving * p.d.bM * (p.d.bM+4) ≤ (profile R a b).penalty p := by
    have hx := mobile_le (a:=a) R b
    simp only [Profile.penalty,profile] at hx ⊢
    exact Nat.add_le_add_left (Nat.mul_le_mul_right (p.d.bM+4)
      (Nat.mul_le_mul_right p.d.bM hx)) (2*cnt q 4*limit p.boost p.d)
  have h := p.stack (profile R a b) hs hr ha he rfl
    (add_penalty (p.bundle (a := a) (b := b) R hs (Nat.le_add_right _ _)) hy)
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
  · have hd : outside p.d R.tags C₀.q p.μ p.ν ≤ p.drop := Nat.zero_le _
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
  ⟨0,0,(b.third : ℤ)-b.low,(b.once : ℤ)-b.third+2*limit p.boost p.d,(b.fifth : ℤ)-b.once,0,
    (b.mobile : ℤ)-b.once+(p.d.bM:ℤ)*(p.d.bM+4),(b.twice : ℤ)-b.once,b.low*sites⟩
theorem yield_dot (h : v.Condition) :
    p.yieldRow.dot v = (p.income v : ℤ)-p.debt v := by
  obtain ⟨_,_,_,_,_,ht,_⟩ := h
  unfold yieldRow Row.dot income debt Profile.credit
  simp only
  zify at ht
  push_cast
  rw [← ht]
  ring
theorem invoice_dot (h : v.Condition) : p.invoice.dot v = (v.charge p:ℤ) + v.penalty p := by
  obtain ⟨_,_,_,h₁,h₂,h₃,_⟩ := h
  unfold Row.dot invoice Profile.charge Profile.penalty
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
def Conflict := p.margin.Holds v ∨ p.floorRow.Holds v ∨ p.ceilingRow.Holds v
theorem conflict (hc : v.Condition) (h : ¬p.Ready v) : p.Conflict v := by
  rcases p.failure v h with h₀ | h₁ | h₃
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
  · right; right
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
  h0 : Row.Holds ⟨1,-1,0,0,0,0,0,0,1004⟩ v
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
  h12 : Row.Holds ⟨0,0,-1476,-1452,-1428,2052,0,0,302668560⟩ v
  h13 : Row.Holds ⟨0,0,0,-1,0,0,0,0,5400⟩ v
  h14 : Row.Holds ⟨0,0,0,0,0,-1,0,0,31000⟩ v
  h15 : Row.Holds ⟨0,0,0,0,0,0,1,0,-262144⟩ v
  h16 : Row.Holds ⟨0,0,0,0,0,0,-1,0,0⟩ v
  h17 : Row.Holds ⟨-1,-1,0,0,0,0,0,0,1004⟩ v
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
end

-- Source module RevisedQuartzPlans0
section
set_option Elab.async false
set_option linter.all false
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
namespace Quartz72.Pressure.Deck.Adjust.Round
private theorem confirm {p : Round}
    (safe : p.Safe := by simp only [Safe,gain,charge_eq]; decide +kernel)
    (eq : p.Match := by unfold Match; decide +kernel)
    (ht : p.tests := by decide +kernel) : p.Sound :=
  ⟨safe,eq,p.by_tests ht⟩

private theorem splitRows {p : Round} {v : Profile} {a b c : Row}
    (h : p.margin.Holds v ∨ p.floorRow.Holds v ∨ p.ceilingRow.Holds v)
    (ha : p.margin = a := by simp only [margin,invoice,yieldRow,limit,gain,charge_eq]; decide +kernel)
    (hb : p.floorRow = b := by simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel)
    (hc : p.ceilingRow = c := by simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel) :
    a.Holds v ∨ b.Holds v ∨ c.Holds v := by
  rwa [ha,hb,hc] at h

def r0 : Round := ⟨⟨126,33,87,0,26,26,15,26,25⟩,false,163,127,0,0,4,3757,266050,3531,242143,40369,4276780,⟨1179112,1547986,2860395,2879673,2521633,3251954⟩⟩
theorem sound0 : r0.Sound := confirm (p := r0)
theorem miss0 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨850083,0,-368874,-282145,-412650,572022,18498,-86019,74563720701⟩ v ∨
    Row.Holds ⟨127,0,0,26,-1,-1,0,-11,-1001541⟩ v ∨
    Row.Holds ⟨-127,0,0,-26,1,0,0,11,64486595⟩ v :=
  splitRows (p:=r0) (v:=v) (r0.omitted v hc h sound0 rfl)
def r1 : Round := ⟨⟨126,30,87,0,33,22,16,33,25⟩,false,174,127,0,0,4,3472,243536,3255,221030,41013,4263492,⟨1201442,1567337,3184057,2747585,2588328,3279800⟩⟩
theorem sound1 : r1.Sound := confirm (p := r1)
theorem miss1 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨945159,0,-365895,-278028,-409176,563115,13450,-86821,74281226023⟩ v ∨
    Row.Holds ⟨127,0,0,22,3,-1,11,-6,-1001541⟩ v ∨
    Row.Holds ⟨-127,0,0,-22,-3,0,-11,6,64486595⟩ v :=
  splitRows (p:=r1) (v:=v) (r1.omitted v hc h sound1 rfl)
def r2 : Round := ⟨⟨126,31,89,0,26,22,14,26,24⟩,false,170,75,0,0,4,3568,251072,3348,228098,40748,2113116,⟨1237548,1614756,2950441,2806685,2561639,3307749⟩⟩
theorem sound2 : r2.Sound := confirm (p := r2)
theorem miss2 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨942984,0,-377208,-295525,-419568,565812,18456,-80938,77096272738⟩ v ∨
    Row.Holds ⟨75,0,0,22,2,-1,4,-8,-644911⟩ v ∨
    Row.Holds ⟨-75,0,0,-22,-2,0,-4,8,64129965⟩ v :=
  splitRows (p:=r2) (v:=v) (r2.omitted v hc h sound2 rfl)
def r3 : Round := ⟨⟨119,29,80,0,31,27,13,31,24⟩,false,185,93,0,0,4,3165,210140,2958,189776,41253,2888370,⟨1093995,1435499,2941839,2804414,2303473,3062399⟩⟩
theorem sound3 : r3.Sound := confirm (p := r3)
theorem miss3 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨948159,0,-341504,-255146,-381744,544272,26502,-76601,68387020332⟩ v ∨
    Row.Holds ⟨93,0,0,27,-3,-1,4,-14,-1332249⟩ v ∨
    Row.Holds ⟨-93,0,0,-27,3,0,-4,14,65734800⟩ v :=
  splitRows (p:=r3) (v:=v) (r3.omitted v hc h sound3 rfl)
def r4 : Round := ⟨⟨143,35,97,0,27,31,16,27,24⟩,false,143,112,0,0,4,4554,363516,4305,334005,39912,3323124,⟨1281924,1669584,3018972,3194851,2681981,3348499⟩⟩
theorem sound4 : r4.Sound := confirm (p := r4)
theorem miss4 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨1147020,0,-387660,-288057,-433032,611310,15394,-85810,77882912606⟩ v ∨
    Row.Holds ⟨112,0,0,31,-7,-1,-4,-15,-1446598⟩ v ∨
    Row.Holds ⟨-112,0,0,-31,7,0,4,15,62703445⟩ v :=
  splitRows (p:=r4) (v:=v) (r4.omitted v hc h sound4 rfl)
def r5 : Round := ⟨⟨126,31,87,0,26,27,14,26,25⟩,false,170,127,0,0,4,3568,251072,3348,228098,40748,4263706,⟨1192485,1559215,2877371,2941897,2491203,3267530⟩⟩
theorem sound5 : r5.Sound := confirm (p := r5)
theorem miss5 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨911290,0,-366730,-282540,-407129,565812,22998,-79030,74377308570⟩ v ∨
    Row.Holds ⟨127,0,0,27,-2,-1,-1,-13,-1001541⟩ v ∨
    Row.Holds ⟨-127,0,0,-27,2,0,1,13,64486595⟩ v :=
  splitRows (p:=r5) (v:=v) (r5.omitted v hc h sound5 rfl)
def r6 : Round := ⟨⟨127,32,90,0,26,31,12,26,24⟩,false,166,75,0,0,4,3696,262768,3472,239072,40656,2116620,⟨1249930,1632730,2972801,3207316,2498971,3334948⟩⟩
theorem sound6 : r6.Sound := confirm (p := r6)
theorem miss6 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨932580,0,-382800,-314312,-412224,572880,30455,-64119,78242982432⟩ v ∨
    Row.Holds ⟨75,0,0,31,-7,-1,-5,-19,-597667⟩ v ∨
    Row.Holds ⟨-75,0,0,-31,7,0,5,19,63951650⟩ v :=
  splitRows (p:=r6) (v:=v) (r6.omitted v hc h sound6 rfl)
def r7 : Round := ⟨⟨125,31,91,0,20,20,9,20,7⟩,true,171,74,0,0,4,3536,247040,3317,224316,40766,2088850,⟨1290422,1680402,2797688,2811944,2431834,2721943⟩⟩
theorem sound7 : r7.Sound := confirm (p := r7)
theorem miss7 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨927834,0,-389980,-316262,-439957,563890,13776,-68316,80139806862⟩ v ∨
    Row.Holds ⟨74,0,0,20,-13,-1,0,-11,-157210⟩ v ∨
    Row.Holds ⟨-74,0,0,-20,13,0,0,11,63773335⟩ v :=
  splitRows (p:=r7) (v:=v) (r7.omitted v hc h sound7 rfl)
def r8 : Round := ⟨⟨119,29,80,0,32,27,13,32,32⟩,false,185,93,0,0,4,3165,210140,2958,189776,41253,2888370,⟨1093995,1435499,2984553,2804414,2303473,3388969⟩⟩
theorem sound8 : r8.Sound := confirm (p := r8)
theorem miss8 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨948159,0,-341504,-255148,-378290,544272,24974,-76601,68387020332⟩ v ∨
    Row.Holds ⟨93,0,0,27,5,-1,5,-14,-1332249⟩ v ∨
    Row.Holds ⟨-93,0,0,-27,-5,0,-5,14,65734800⟩ v :=
  splitRows (p:=r8) (v:=v) (r8.omitted v hc h sound8 rfl)
def r9 : Round := ⟨⟨126,31,87,0,71,28,12,71,25⟩,false,170,127,0,0,4,3568,251072,3348,228098,40748,4263706,⟨1192485,1559215,5119424,2984305,2405682,3267530⟩⟩
theorem sound9 : r9.Sound := confirm (p := r9)
theorem miss9 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨911290,0,-366730,-284288,-405469,565812,-388280,-73345,74377308570⟩ v ∨
    Row.Holds ⟨127,0,0,28,-3,-1,43,-16,-1001541⟩ v ∨
    Row.Holds ⟨-127,0,0,-28,3,0,-43,16,64486595⟩ v :=
  splitRows (p:=r9) (v:=v) (r9.omitted v hc h sound9 rfl)
def r10 : Round := ⟨⟨117,29,80,0,25,25,11,25,23⟩,false,187,76,0,0,4,3105,203030,2900,183135,41235,2239428,⟨1105115,1450331,2716892,2744490,2240091,3048042⟩⟩
theorem sound10 : r10.Sound := confirm (p := r10)
theorem miss10 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨894432,0,-345216,-263334,-386022,539400,26873,-72891,69688396540⟩ v ∨
    Row.Holds ⟨76,0,0,25,-2,-1,0,-14,-1070107⟩ v ∨
    Row.Holds ⟨-76,0,0,-25,2,0,0,14,65734800⟩ v :=
  splitRows (p:=r10) (v:=v) (r10.omitted v hc h sound10 rfl)
def r11 : Round := ⟨⟨122,30,97,3,14,14,3,26,14⟩,true,178,74,0,0,4,3348,228098,3135,206570,41049,2117100,⟨1321038,1630008,2836347,2843993,2440051,2692459⟩⟩
theorem sound11 : r11.Sound := confirm (p := r11)
theorem miss11 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨920526,0,-308970,-146763,-341054,431748,7394,-47597,60724357821⟩ v ∨
    Row.Holds ⟨74,0,0,26,-12,-4,0,-11,-266959⟩ v ∨
    Row.Holds ⟨-74,0,0,-26,12,3,0,11,64276297⟩ v :=
  splitRows (p:=r11) (v:=v) (r11.omitted v hc h sound11 rfl)
def r12 : Round := ⟨⟨102,25,94,8,28,19,9,28,26⟩,false,225,36,0,0,4,2353,133978,2175,118975,42225,939300,⟨1187449,1309625,2394306,2350567,2288925,2328850⟩⟩
theorem sound12 : r12.Sound := confirm (p := r12)
theorem miss12 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨580800,0,-122176,99077,-20508,149400,-2410,-22808,16756111044⟩ v ∨
    Row.Holds ⟨36,0,0,27,-1,-9,1,-2,-801904⟩ v ∨
    Row.Holds ⟨-36,0,0,-27,1,8,-1,2,67432662⟩ v :=
  splitRows (p:=r12) (v:=v) (r12.omitted v hc h sound12 rfl)
def r13 : Round := ⟨⟨122,30,85,1,32,28,13,32,25⟩,false,178,95,0,0,4,3348,228098,3135,206570,41049,2934420,⟨1136678,1462374,2973813,2871669,2368056,3055566⟩⟩
theorem sound13 : r13.Sound := confirm (p := r13)
theorem miss13 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨965235,0,-325696,-218938,-348093,513846,19851,-71073,64260064273⟩ v ∨
    Row.Holds ⟨95,0,0,29,-4,-2,3,-14,-1358171⟩ v ∨
    Row.Holds ⟨-95,0,0,-29,4,1,-3,14,65367509⟩ v :=
  splitRows (p:=r13) (v:=v) (r13.omitted v hc h sound13 rfl)
def r14 : Round := ⟨⟨145,35,104,2,28,32,15,28,34⟩,false,141,114,0,0,4,4626,373920,4375,343840,39766,3358680,⟨1330710,1674246,2987202,3233063,2707699,3580181⟩⟩
theorem sound14 : r14.Sound := confirm (p := r14)
theorem miss14 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨1174644,0,-343536,-206841,-347118,532968,6369,-71126,67062615312⟩ v ∨
    Row.Holds ⟨114,0,0,34,0,-3,-6,-15,-1509103⟩ v ∨
    Row.Holds ⟨-114,0,0,-34,0,2,6,15,62503808⟩ v :=
  splitRows (p:=r14) (v:=v) (r14.omitted v hc h sound14 rfl)
def r15 : Round := ⟨⟨126,31,87,0,34,28,11,34,25⟩,false,170,127,0,0,4,3568,251072,3348,228098,40748,4263706,⟨1192485,1559215,3212841,2984305,2363424,3267530⟩⟩
theorem sound15 : r15.Sound := confirm (p := r15)
theorem miss15 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨911290,0,-366730,-284214,-405469,565812,14660,-71835,74377308570⟩ v ∨
    Row.Holds ⟨127,0,0,28,-3,-1,6,-17,-1001541⟩ v ∨
    Row.Holds ⟨-127,0,0,-28,3,0,-6,17,64486595⟩ v :=
  splitRows (p:=r15) (v:=v) (r15.omitted v hc h sound15 rfl)
def r16 : Round := ⟨⟨127,29,88,0,26,22,13,26,63⟩,false,177,75,0,0,4,3405,239780,3190,217500,41245,2087676,⟨1226123,1593611,2923415,2780866,2487401,4874157⟩⟩
theorem sound16 : r16.Sound := confirm (p := r16)
theorem miss16 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨1005699,0,-367488,-279991,-402246,561440,21651,-77740,74742917388⟩ v ∨
    Row.Holds ⟨75,0,0,22,41,-1,4,-9,-954297⟩ v ∨
    Row.Holds ⟨-75,0,0,-22,-41,0,-4,9,64308280⟩ v :=
  splitRows (p:=r16) (v:=v) (r16.omitted v hc h sound16 rfl)
def r17 : Round := ⟨⟨123,30,102,5,19,16,1,39,21⟩,true,177,11,0,0,4,3379,231911,3165,210140,41043,214302,⟨1337981,1592996,3207520,3097220,2523244,2758829⟩⟩
theorem sound17 : r17.Sound := confirm (p := r17)
theorem miss17 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨237171,0,-255015,-26754,-277254,351825,12392,-41669,47585913529⟩ v ∨
    Row.Holds ⟨11,0,0,36,-15,-6,3,-15,-555023⟩ v ∨
    Row.Holds ⟨-11,0,0,-36,15,5,-3,15,64433290⟩ v :=
  splitRows (p:=r17) (v:=v) (r17.omitted v hc h sound17 rfl)
def r18 : Round := ⟨⟨143,35,97,0,27,32,10,27,24⟩,false,143,112,0,0,4,4554,363516,4305,334005,39912,3323124,⟨1281924,1669584,3018972,3236569,2436169,3348499⟩⟩
theorem sound18 : r18.Sound := confirm (p := r18)
theorem miss18 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨1147020,0,-387660,-289865,-431226,611310,17200,-77664,77882912606⟩ v ∨
    Row.Holds ⟨112,0,0,32,-8,-1,-5,-22,-1446598⟩ v ∨
    Row.Holds ⟨-112,0,0,-32,8,0,5,22,62703445⟩ v :=
  splitRows (p:=r18) (v:=v) (r18.omitted v hc h sound18 rfl)
def r19 : Round := ⟨⟨118,29,80,0,27,27,9,27,25⟩,false,186,65,0,0,4,3135,206570,2929,186441,41245,1823885,⟨1099555,1442915,2786648,2817104,2143725,3116468⟩⟩
theorem sound19 : r19.Sound := confirm (p := r19)
theorem miss19 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨857040,0,-343360,-260628,-381854,541865,29619,-69031,69050531855⟩ v ∨
    Row.Holds ⟨65,0,0,27,-2,-1,0,-18,-1201178⟩ v ∨
    Row.Holds ⟨-65,0,0,-27,2,0,0,18,65734800⟩ v :=
  splitRows (p:=r19) (v:=v) (r19.omitted v hc h sound19 rfl)
def r20 : Round := ⟨⟨125,31,86,0,25,25,11,25,25⟩,false,171,75,0,0,4,3536,247040,3317,224316,40766,2125080,⟨1176662,1540292,2814668,2835946,2341599,3242728⟩⟩
theorem sound20 : r20.Sound := confirm (p := r20)
theorem miss20 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨932370,0,-363630,-276554,-406782,563890,20553,-76377,73615361852⟩ v ∨
    Row.Holds ⟨75,0,0,25,0,-1,0,-14,-1048785⟩ v ∨
    Row.Holds ⟨-75,0,0,-25,0,0,0,14,64664910⟩ v :=
  splitRows (p:=r20) (v:=v) (r20.omitted v hc h sound20 rfl)
def r21 : Round := ⟨⟨125,32,90,0,38,23,8,38,38⟩,false,168,10,0,0,4,3630,254419,3408,231232,40704,192696,⟨1263880,1651320,3518579,2898169,2357087,3931504⟩⟩
theorem sound21 : r21.Sound := confirm (p := r21)
theorem miss21 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨214344,0,-387440,-310733,-422775,569136,-11446,-69478,79417498296⟩ v ∨
    Row.Holds ⟨10,0,0,23,15,-1,15,-15,-335525⟩ v ∨
    Row.Holds ⟨-10,0,0,-23,-15,0,-15,15,63951650⟩ v :=
  splitRows (p:=r21) (v:=v) (r21.omitted v hc h sound21 rfl)
def r22 : Round := ⟨⟨125,30,90,0,39,34,11,39,38⟩,false,175,10,0,0,4,3441,239630,3225,217370,41025,188755,⟨1276880,1660550,3580436,3392187,2491127,3946005⟩⟩
theorem sound22 : r22.Sound := confirm (p := r22)
theorem miss22 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨221495,0,-383670,-336865,-389718,561150,15199,-42515,78780110860⟩ v ∨
    Row.Holds ⟨10,0,0,34,4,-1,5,-23,-335525⟩ v ∨
    Row.Holds ⟨-10,0,0,-34,-4,0,-5,23,63951650⟩ v :=
  splitRows (p:=r22) (v:=v) (r22.omitted v hc h sound22 rfl)
def r23 : Round := ⟨⟨138,33,99,2,32,31,15,32,26⟩,false,153,109,0,0,4,4165,320110,3927,293029,40341,3271950,⟨1283914,1616050,3095429,3145776,2650936,3203147⟩⟩
theorem sound23 : r23.Sound := confirm (p := r23)
theorem miss23 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨1125219,0,-332136,-198539,-339758,516222,8854,-69934,64736451555⟩ v ∨
    Row.Holds ⟨109,0,0,33,-7,-3,-1,-14,-1483181⟩ v ∨
    Row.Holds ⟨-109,0,0,-33,7,2,1,14,63395383⟩ v :=
  splitRows (p:=r23) (v:=v) (r23.omitted v hc h sound23 rfl)
def r24 : Round := ⟨⟨125,30,90,0,24,21,12,24,17⟩,false,175,10,0,0,4,3441,239630,3225,217370,41025,188755,⟨1276880,1660550,2933249,2829629,2534213,3092655⟩⟩
theorem sound24 : r24.Sound := confirm (p := r24)
theorem miss24 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨221495,0,-383670,-307602,-427126,561150,18783,-73809,78780110860⟩ v ∨
    Row.Holds ⟨10,0,0,21,-4,-1,3,-9,-335525⟩ v ∨
    Row.Holds ⟨-10,0,0,-21,4,0,-3,9,63951650⟩ v :=
  splitRows (p:=r24) (v:=v) (r24.omitted v hc h sound24 rfl)
def r25 : Round := ⟨⟨138,34,126,11,30,31,11,30,42⟩,false,150,108,0,0,4,4270,329140,4029,301546,40179,3241140,⟨1483309,1611169,2689641,3136588,2790097,3119631⟩⟩
theorem sound25 : r25.Sound := confirm (p := r25)
theorem miss25 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨1098192,0,-127860,162015,16957,158352,-36221,-15120,14869270116⟩ v ∨
    Row.Holds ⟨108,0,0,42,0,-12,-12,-9,-1387232⟩ v ∨
    Row.Holds ⟨-108,0,0,-42,0,11,12,9,63299434⟩ v :=
  splitRows (p:=r25) (v:=v) (r25.omitted v hc h sound25 rfl)
def r26 : Round := ⟨⟨123,30,102,5,16,16,4,36,21⟩,true,177,11,0,0,4,3379,231911,3165,210140,41043,214302,⟨1337981,1592996,3087178,3097220,2649058,2758829⟩⟩
theorem sound26 : r26.Sound := confirm (p := r26)
theorem miss26 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨237171,0,-255015,-26748,-277254,351825,9722,-44354,47585913529⟩ v ∨
    Row.Holds ⟨11,0,0,36,-15,-6,0,-12,-555023⟩ v ∨
    Row.Holds ⟨-11,0,0,-36,15,5,0,12,64433290⟩ v :=
  splitRows (p:=r26) (v:=v) (r26.omitted v hc h sound26 rfl)
def r27 : Round := ⟨⟨127,30,92,1,32,22,13,32,25⟩,false,173,75,0,0,4,3503,247473,3285,224720,40999,2095590,⟨1263290,1614425,3163733,2806229,2550621,3264371⟩⟩
theorem sound27 : r27.Sound := confirm (p := r27)
theorem miss27 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨979335,0,-351135,-248891,-376144,524021,10335,-72384,70773718005⟩ v ∨
    Row.Holds ⟨75,0,0,23,2,-2,9,-8,-765321⟩ v ∨
    Row.Holds ⟨-75,0,0,-23,-2,1,-9,8,64119304⟩ v :=
  splitRows (p:=r27) (v:=v) (r27.omitted v hc h sound27 rfl)
def r28 : Round := ⟨⟨143,35,97,0,27,33,11,27,24⟩,false,143,112,0,0,4,4554,363516,4305,334005,39912,3323124,⟨1281924,1669584,3018972,3278510,2476436,3348499⟩⟩
theorem sound28 : r28.Sound := confirm (p := r28)
theorem miss28 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨1147020,0,-387660,-291896,-429197,611310,19229,-75990,77882912606⟩ v ∨
    Row.Holds ⟨112,0,0,33,-9,-1,-6,-22,-1446598⟩ v ∨
    Row.Holds ⟨-112,0,0,-33,9,0,6,22,62703445⟩ v :=
  splitRows (p:=r28) (v:=v) (r28.omitted v hc h sound28 rfl)
def r29 : Round := ⟨⟨125,30,86,0,26,26,9,26,25⟩,false,175,75,0,0,4,3441,239630,3225,217370,41025,2118930,⟨1185290,1548080,2867353,2891766,2265925,3254498⟩⟩
theorem sound29 : r29.Sound := confirm (p := r29)
theorem miss29 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨957945,0,-362790,-277088,-403757,561150,23633,-71584,73528388320⟩ v ∨
    Row.Holds ⟨75,0,0,26,-1,-1,0,-17,-1048785⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,1,0,0,17,64664910⟩ v :=
  splitRows (p:=r29) (v:=v) (r29.omitted v hc h sound29 rfl)
def r30 : Round := ⟨⟨143,34,97,0,27,33,13,27,24⟩,false,146,112,0,0,4,4445,353815,4199,324836,40115,3318100,⟨1289720,1676725,3029500,3292230,2565807,3358254⟩⟩
theorem sound30 : r30.Sound := confirm (p := r30)
theorem miss30 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨1174780,0,-387005,-291776,-427059,608855,21203,-75877,77841549295⟩ v ∨
    Row.Holds ⟨112,0,0,33,-9,-1,-6,-20,-1446598⟩ v ∨
    Row.Holds ⟨-112,0,0,-33,9,0,6,20,62703445⟩ v :=
  splitRows (p:=r30) (v:=v) (r30.omitted v hc h sound30 rfl)
def r31 : Round := ⟨⟨125,30,86,0,25,25,8,25,25⟩,false,175,75,0,0,4,3441,239630,3225,217370,41025,2118930,⟨1185290,1548080,2826692,2849545,2224304,3254498⟩⟩
theorem sound31 : r31.Sound := confirm (p := r31)
theorem miss31 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨957945,0,-362790,-275890,-404953,561150,22128,-72184,73528388320⟩ v ∨
    Row.Holds ⟨75,0,0,25,0,-1,0,-17,-1048785⟩ v ∨
    Row.Holds ⟨-75,0,0,-25,0,0,0,17,64664910⟩ v :=
  splitRows (p:=r31) (v:=v) (r31.omitted v hc h sound31 rfl)
def r32 : Round := ⟨⟨102,25,94,8,29,19,10,29,26⟩,false,225,36,0,0,4,2353,133978,2175,118975,42225,939300,⟨1187449,1309625,2436289,2350567,2334235,2328850⟩⟩
theorem sound32 : r32.Sound := confirm (p := r32)
theorem miss32 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨580800,0,-122176,99075,-20508,149400,-2229,-25893,16756111044⟩ v ∨
    Row.Holds ⟨36,0,0,27,-1,-9,2,-1,-801904⟩ v ∨
    Row.Holds ⟨-36,0,0,-27,1,8,-2,1,67432662⟩ v :=
  splitRows (p:=r32) (v:=v) (r32.omitted v hc h sound32 rfl)

def r33 : Round := ⟨⟨101,24,93,8,27,18,11,27,26⟩,false,231,36,0,0,4,2250,126475,2076,112048,42270,931590,⟨1172605,1287265,2322239,2279400,2349645,2290969⟩⟩
theorem sound33 : r33.Sound := confirm (p := r33)
theorem miss33 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨590130,0,-114660,106831,-11569,139320,-1406,-27975,15128453775⟩ v ∨
    Row.Holds ⟨36,0,0,26,0,-9,1,1,-849148⟩ v ∨
    Row.Holds ⟨-36,0,0,-26,0,8,-1,-1,67610977⟩ v :=
  splitRows (p:=r33) (v:=v) (r33.omitted v hc h sound33 rfl)
end Quartz72.Pressure.Deck.Adjust.Round
end
end

-- Source module RevisedSky082
section
set_option Elab.async false
set_option linter.all false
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
end

-- Source module RevisedSky083
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72.Pressure.Deck.Adjust.Round
theorem cover_ordinary {v : Profile} (hc : v.Condition) (hs : v.ordinary) :
    Covered v false := by
  by_contra h
  have b := base v hc
  have t := ordinary_row v hs
  rcases miss24 hc h with p24 | p24 | p24
  · rcases miss12 hc h with p12 | p12 | p12
    · rcases miss8 hc h with p8 | p8 | p8
      · exact pay6 hc b.h0 25843997 b.h5 2966839 b.h9 493225 t 3649699 p12 29 p8 30
      · rcases miss16 hc h with p16 | p16 | p16
        · exact pay6 hc b.h0 2447176313 b.h5 333931152 t 407862719 p12 2586 p8 3258597 p16 2950
        · rcases miss1 hc h with p1 | p1 | p1
          · exact pay6 hc b.h0 2476249076 b.h5 360309619 t 412708179 p12 2623 p16 4669682 p1 2977
          · rcases miss27 hc h with p27 | p27 | p27
            · exact pay6 hc b.h0 23639345 b.h5 3085106 t 3939891 p12 20 p1 52144 p27 32
            · rcases miss6 hc h with p6 | p6 | p6
              · exact pay6 hc b.h0 2504730388 b.h5 290320754 t 417455065 p12 2727 p27 4876543 p6 2949
              · rcases miss2 hc h with p2 | p2 | p2
                · exact pay6 hc b.h0 24578299 b.h5 3863543 t 4096383 p12 28 p6 46677 p2 29
                · exact pay5 hc b.h0 2264964100 b.h5 570534712 t 377494017 p24 3434 p2 39632461
                · exact pay1 hc p2 1
              · exact pay1 hc p6 1
            · exact pay2 hc p16 620 p27 12713
          · exact pay5 hc b.h0 2246 b.h5 24767 b.h11 1123 p16 5614 p1 4293
        · exact pay1 hc p16 1
      · exact pay1 hc p8 1
    · rcases miss33 hc h with p33 | p33 | p33
      · rcases miss15 hc h with p15 | p15 | p15
        · exact pay6 hc b.h0 25205158 b.h5 3397678 t 4200860 p12 222524 p33 3 p15 40
        · rcases miss1 hc h with p1 | p1 | p1
          · exact pay6 hc b.h0 2487969302 b.h5 363565072 t 414661550 p12 9113412 p33 2006 p1 3331
          · rcases miss27 hc h with p27 | p27 | p27
            · exact pay6 hc b.h0 23670074 b.h5 3175193 t 3945012 p33 22 p1 42693 p27 32
            · rcases miss6 hc h with p6 | p6 | p6
              · exact pay6 hc b.h0 2494676584 b.h5 297927894 t 415779431 p33 2882 p27 3594691 p6 2940
              · rcases miss2 hc h with p2 | p2 | p2
                · exact pay6 hc b.h0 819106056 b.h5 125226803 t 136517676 p33 988 p6 1025695 p2 965
                · exact pay5 hc b.h0 2264964100 b.h5 570534712 t 377494017 p24 3434 p2 39632461
                · exact pay1 hc p2 1
              · exact pay1 hc p6 1
            · exact pay1 hc p27 1
          · exact pay6 hc b.h0 2231 b.h5 27271 b.h11 1115 p12 1331 p15 2791 p1 4114
        · exact pay5 hc b.h0 8388 b.h5 16314 b.h11 4194 p12 7381 p15 3873
      · rcases miss1 hc h with p1 | p1 | p1
        · exact pay6 hc b.h0 2477504304 b.h5 333990177 t 412917384 p12 2074761 p33 22300060 p1 4056
        · rcases miss27 hc h with p27 | p27 | p27
          · exact pay6 hc b.h0 2352029048 b.h5 295787142 t 392004841 p33 17002719 p1 3406655 p27 4039
          · rcases miss6 hc h with p6 | p6 | p6
            · exact pay6 hc b.h0 2489185798 b.h5 249571831 t 414864300 p33 24311027 p27 2094846 p6 4010
            · rcases miss2 hc h with p2 | p2 | p2
              · exact pay5 hc b.h5 492663402 b.h17 1000000000 t 166666667 p6 19508761 p2 1507
              · exact pay5 hc b.h0 2264964100 b.h5 570534712 t 377494017 p24 3434 p2 39632461
              · exact pay1 hc p2 1
            · exact pay1 hc p6 1
          · exact pay1 hc p27 1
        · exact pay5 hc b.h0 25764 b.h5 44372 b.h11 12882 p33 7157 p1 4684
      · exact pay1 hc p33 1
    · exact pay1 hc p12 1
  · exact pay5 hc b.h0 282723 b.h5 57760 b.h12 118 t 47121 p24 6418
  · exact pay1 hc p24 1

theorem cover_balanced {v : Profile} (hc : v.Condition) (hs : v.balanced) :
    Covered v false := by
  by_contra h
  have b := base v hc
  have t := balanced_row v hs
  rcases miss12 hc h with p12 | p12 | p12
  · exact pay6 hc b.h0 24091510 b.h5 182479 b.h6 189781 b.h12 16751 t 12045755 p12 8
  · exact pay6 hc b.h0 12083122 b.h5 70958 b.h6 658895 b.h12 8025 t 6041561 p12 35479
  · exact pay1 hc p12 1

theorem cover_cubic {v : Profile} (hc : v.Condition) (hs : v.cubic) :
    Covered v false := by
  by_contra h
  have b := base v hc
  have t := cubic_row v hs
  rcases miss24 hc h with p24 | p24 | p24
  · rcases miss12 hc h with p12 | p12 | p12
    · rcases miss5 hc h with p5 | p5 | p5
      · rcases miss25 hc h with p25 | p25 | p25
        · rcases miss3 hc h with p3 | p3 | p3
          · exact pay5 hc b.h0 2725744563 b.h9 218170164 t 245095813 p25 1663 p3 2871
          · rcases miss19 hc h with p19 | p19 | p19
            · rcases miss4 hc h with p4 | p4 | p4
              · exact pay6 hc b.h0 2662956283 b.h9 195485591 t 274767890 p25 1351 p3 2224933 p4 2601
              · rcases miss28 hc h with z | z | z
                · exact pay6 hc b.h9 53454414663 b.h17 1000000000000 t 143091170674 p25 89188 p4 3763007436 z 1122484
                · exact pay6 hc b.h9 49069675 b.h17 1000000000 t 151860651 p25 180 p19 1246 z 2868665
                · exact pay3 hc p12 7 p3 1000000 z 865067
              · exact pay2 hc p3 157 p4 144
            · rcases miss30 hc h with p30 | p30 | p30
              · exact pay6 hc b.h0 2687574026 b.h9 126202538 t 419488430 p25 370 p19 10247075 p30 3024
              · rcases miss10 hc h with p10 | p10 | p10
                · exact pay6 hc b.h9 42095607471 b.h17 1000000000000 t 165808785058 p25 97923 p30 3514355795 p10 1290160
                · rcases miss20 hc h with p20 | p20 | p20
                  · exact pay5 hc b.h0 2768579995 b.h9 103203013 t 485738973 p10 15455568 p20 3527
                  · rcases miss29 hc h with z | z | z
                    · exact pay5 hc b.h9 39251582 b.h17 1000000000 t 171496835 p20 5721373 z 1277
                    · exact pay6 hc b.h7 759961 b.h9 28023610 b.h17 1000000000 t 193382810 p5 1284 z 5406939
                    · exact pay5 hc p12 7 p3 3988 p19 307794 p20 677046 z 1000000
                  · exact pay1 hc p20 1
                · exact pay1 hc p10 1
              · exact pay3 hc p3 1590 p19 4130 p30 4857
            · exact pay1 hc p19 1
          · exact pay1 hc p3 1
        · rcases miss13 hc h with p13 | p13 | p13
          · exact pay6 hc b.h0 2763327695 b.h9 182203749 t 326424427 p12 463 p25 6001426 p13 3684
          · rcases miss18 hc h with p18 | p18 | p18
            · rcases miss23 hc h with p23 | p23 | p23
              · exact pay6 hc b.h0 2650750693 b.h9 169958282 t 322771110 p25 3375824 p13 2844738 p23 3611
              · rcases miss14 hc h with p14 | p14 | p14
                · exact pay6 hc b.h0 2629756402 b.h9 165314251 t 326810599 p25 1422696 p23 4901171 p14 3450
                · rcases miss4 hc h with z | z | z
                  · exact pay7 hc b.h0 1000000000000 b.h9 45761376761 t 158477246478 p25 23810159 p23 1159585128 p14 2765422295 z 1171745
                  · exact pay7 hc b.h0 1000000000 b.h9 49690028 t 150619944 p25 493824 p13 129045 p18 1162 z 3610238
                  · exact pay5 hc p12 3 p13 190465 p18 4 p14 771038 z 1000000
                · exact pay3 hc p25 2550 p13 1147 p14 4591
              · exact pay3 hc p25 601 p13 1657 p23 2339
            · rcases miss28 hc h with p28 | p28 | p28
              · rcases miss4 hc h with z | z | z
                · exact pay7 hc b.h9 40761664 b.h17 1000000000 t 168476671 p25 912504 p13 976108 p18 2042931 z 1185
                · exact pay7 hc b.h9 48061642237 b.h17 1000000000000 t 153876715526 p25 591391694 p18 772812204 p28 1165811 z 2864155404
                · exact pay5 hc p12 27 p25 255562 p13 303837 p18 355952 z 1000000
              · rcases miss31 hc h with p31 | p31 | p31
                · exact pay6 hc b.h9 33350047578 b.h17 1000000000000 t 183299904844 p25 89322436 p28 4074867346 p31 1286281
                · rcases miss20 hc h with p20 | p20 | p20
                  · exact pay6 hc b.h0 2769744526 b.h9 86903780 t 518628572 p25 690143 p31 14105379 p20 3569
                  · rcases miss29 hc h with z | z | z
                    · exact pay5 hc b.h9 39251582 b.h17 1000000000 t 171496835 p20 5721373 z 1277
                    · exact pay6 hc b.h7 759961 b.h9 28023610 b.h17 1000000000 t 193382810 p5 1284 z 5406939
                    · exact pay3 hc p12 6 p31 950720 z 1000000
                  · exact pay1 hc p20 1
                · exact pay1 hc p31 1
              · exact pay4 hc p25 995 p13 44 p18 2948 p28 4464
            · exact pay3 hc p25 1115 p13 635 p18 2342
          · exact pay1 hc p13 1
        · exact pay3 hc t 5750 p12 1 p25 4523
      · rcases miss2 hc h with p2 | p2 | p2
        · exact pay5 hc b.h9 34556456 b.h17 1000000000 t 180887089 p5 5976138 p2 1275
        · exact pay5 hc b.h0 29873770 b.h9 1322171 t 4824100 p24 38 p2 252228
        · exact pay1 hc p2 1
      · exact pay3 hc t 3218 p12 1 p5 3886
    · rcases miss0 hc h with p0 | p0 | p0
      · rcases miss28 hc h with p28 | p28 | p28
        · exact pay5 hc b.h0 2769248897 b.h9 201801810 t 288708605 p12 17832900 p28 3330
        · rcases miss10 hc h with p10 | p10 | p10
          · rcases miss30 hc h with z | z | z
            · exact pay6 hc b.h0 1000000000 b.h9 42344993 t 165310013 p12 1000606 p28 3344546 z 1183
            · exact pay6 hc b.h0 1000000000 b.h9 38414225 t 173171549 p12 658036 p10 1337 z 3719673
            · exact pay5 hc b.h5 806508 p12 163345 p28 919134 p10 4 z 1000000
          · rcases miss20 hc h with p20 | p20 | p20
            · exact pay5 hc b.h0 2768579995 b.h9 103203013 t 485738973 p10 15455568 p20 3527
            · rcases miss29 hc h with p29 | p29 | p29
              · exact pay5 hc b.h0 27380787 b.h9 1074739 t 4695718 p20 156656 p29 35
              · exact pay6 hc b.h0 2885586143 b.h9 82770437 t 555855662 p12 1526604 p0 3687 p29 13862005
              · exact pay1 hc p29 1
            · exact pay1 hc p20 1
          · exact pay1 hc p10 1
        · exact pay2 hc p12 7921 p28 5601
      · rcases miss2 hc h with p2 | p2 | p2
        · rcases miss9 hc h with p9 | p9 | p9
          · rcases miss15 hc h with p15 | p15 | p15
            · exact pay5 hc b.h0 2570689192 b.h9 122340638 t 397991023 p0 15165323 p15 3218
            · exact pay6 hc b.h0 2553190065 b.h9 66754797 t 504787921 p2 2933 p9 359 p15 14182953
            · exact pay4 hc b.h5 3227 p12 1182 p0 3405 p15 3924
          · exact pay5 hc b.h0 2544879055 b.h9 70777558 t 494664649 p2 3274 p9 14356659
          · exact pay3 hc b.h5 97788 p12 8845 p9 3552
        · exact pay5 hc b.h0 29873770 b.h9 1322171 t 4824100 p24 38 p2 252228
        · exact pay1 hc p2 1
      · exact pay4 hc b.h0 23091 b.h11 11545 p12 6414 p0 5329
    · exact pay1 hc p12 1
  · rcases miss22 hc h with p22 | p22 | p22
    · exact pay5 hc b.h0 34039457 b.h9 1685628 t 5138608 p24 367142 p22 43
    · exact pay5 hc b.h0 330310 b.h9 8412 b.h12 118 t 65754 p22 2859
    · exact pay1 hc p22 1
  · exact pay1 hc p24 1

theorem cover_second {v : Profile} (hc : v.Condition) (hs : v.second) :
    Covered v false := by
  by_contra h
  have b := base v hc
  have t := second_row v hs
  rcases miss32 hc h with p32 | p32 | p32
  · rcases miss21 hc h with p21 | p21 | p21
    · exact pay8 hc b.h0 508379370950 b.h5 125990205008 b.h7 253550965830 b.h9 33806567365 b.h17 1000000000000 t 119318483635 p32 205488 p21 1736801
    · rcases miss22 hc h with p22 | p22 | p22
      · exact pay7 hc b.h0 3519784139 b.h5 224695446 b.h7 646932753 b.h9 50226291 t 294293888 p21 2996197 p22 4228
      · rcases miss24 hc h with p24 | p24 | p24
        · exact pay6 hc b.h0 2288713831 b.h5 1594757519 b.h9 241284401 t 89609655 p22 59535282 p24 3054
        · exact pay6 hc b.h0 279574 b.h5 61861 b.h9 27369 b.h12 107 t 15155 p24 6873
        · exact pay1 hc p24 1
      · exact pay1 hc p22 1
    · exact pay1 hc p21 1
  · rcases miss21 hc h with p21 | p21 | p21
    · rcases miss16 hc h with p16 | p16 | p16
      · exact pay6 hc b.h0 3012716431 b.h5 269905018 b.h7 532734812 b.h9 70322959 t 212982080 p16 3472
      · exact pay7 hc b.h0 34769178 b.h5 3003380 b.h7 6288738 b.h9 570995 t 2833752 p21 41 p16 17264
      · exact pay2 hc p32 22 p16 27
    · rcases miss22 hc h with p22 | p22 | p22
      · exact pay7 hc b.h0 3519784139 b.h5 224695446 b.h7 646932753 b.h9 50226291 t 294293888 p21 2996197 p22 4228
      · rcases miss24 hc h with p24 | p24 | p24
        · exact pay6 hc b.h0 2288713831 b.h5 1594757519 b.h9 241284401 t 89609655 p22 59535282 p24 3054
        · exact pay6 hc b.h0 279574 b.h5 61861 b.h9 27369 b.h12 107 t 15155 p24 6873
        · exact pay1 hc p24 1
      · exact pay1 hc p22 1
    · exact pay1 hc p21 1
  · exact pay1 hc p32 1

theorem cover_thirdBound {v : Profile} (hc : v.Condition) (hs : v.thirdBound) :
    Covered v true := by
  by_contra h
  have b := base v hc
  have t := thirdBound_row v hs
  rcases miss17 hc h with p17 | p17 | p17
  · exact pay6 hc b.h0 34433567 b.h5 2203269 b.h9 3630685 b.h12 3720 t 2694043 p17 53
  · rcases miss11 hc h with p11 | p11 | p11
    · rcases miss26 hc h with p26 | p26 | p26
      · exact pay6 hc b.h5 88814063 b.h9 106112749 b.h17 1000000000 t 75549003 p11 973 p26 959
      · exact pay6 hc b.h0 2475454296 b.h5 318922733 b.h9 255530989 t 215603192 p11 4575 p26 8432274
      · exact pay1 hc p26 1
    · rcases miss7 hc h with p7 | p7 | p7
      · exact pay6 hc b.h0 1867336500 b.h5 605916493 b.h9 183273564 t 200573992 p11 36744664 p7 2953
      · exact pay7 hc b.h0 17476946 b.h5 6569224 b.h6 636096 b.h9 1933379 b.h12 5541 t 1004956 p7 597202
      · exact pay1 hc p7 1
    · exact pay1 hc p11 1
  · exact pay1 hc p17 1

end Quartz72.Pressure.Deck.Adjust.Round
end
end

