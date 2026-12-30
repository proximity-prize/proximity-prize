import ProximityPrize.SubmissionLower.RevisedSky080
set_option Elab.async false
set_option linter.all false

section
-- Source module RevisedSky081
section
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
  h1 : Row.Holds ⟨-1,1,0,0,0,0,0,0,-5505⟩ v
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
  h12 : Row.Holds ⟨0,0,-1476,-1452,-1428,2052,0,0,302827968⟩ v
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

-- Source module RevisedQuartzFinish
section
set_option autoImplicit false
/- QuartzQuartic -/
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
theorem pick (hs : 1000000000 ≤ degreeOf 3 C₀.P) :
    Round.Covered (C₀.facts R) false ∨
      C₀.Exceptional R ∧ Round.Covered (C₀.facts R) true := by
  have hc := C₀.condition R
  by_cases h₀ : Ordinary C₀ R
  · exact Or.inl (Round.cover_ordinary hc (C₀.ordinary_profile R h₀))
  by_cases h₁ : Balanced C₀
  · left
    apply Round.cover_balanced hc
    simpa only [facts,profile,Profile.balanced,Balanced] using h₁
  by_cases h₂ : CubicBound C₀ R
  · exact Or.inl (Round.cover_cubic hc (C₀.cubic_profile R h₂))
  by_cases h₃ : SecondBound C₀
  · left
    apply Round.cover_second hc
    simpa only [facts,profile,Profile.second,SecondBound] using h₃
  have ht := ((((C₀.limits R hs).resolve_left h₀).resolve_left h₁).resolve_left h₂).resolve_left h₃
  right
  refine ⟨⟨h₀,h₁,h₂,h₃⟩, Round.cover_thirdBound hc ?_⟩
  simpa only [facts,profile,Profile.thirdBound,ThirdBound] using ht
theorem approved : Adjust.Approved h E := by
  intro C hs R
  rcases C.pick R hs with ⟨p,hp,hb,hr⟩ | ⟨he,p,hp,hb,hr⟩
  · exact ⟨_,_,_,_,_,_,_,C.valid R hs (by simp [hb]) hp hr⟩
  · exact ⟨_,_,_,_,_,_,_,C.valid R hs (fun _ => he) hp hr⟩
end Fixed
end Shared
end Axis
end Pressure
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {H : Law} {b : ℕ}
theorem Input.wide_quartic (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (hn : Irreducible H) (hx : jetDegree H ≤ 4) (hv : degreeOf 1 H = 1)
    (ha : degreeOf 2 H ≤ 450000) (hw : 0 < degreeOf 3 H) (hb : degreeOf 3 H ≤ b)
    (hc : Counts g Γ H) : Γ.card ≤ 392000*(p*b+(degreeOf 2 H+100)) :=
  h.quartic_of_adjusted hΓ hn hx hv ha hw hb hc Pressure.Axis.Shared.Fixed.approved
theorem Input.quartic (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (hn : Irreducible H) (hx : jetDegree H ≤ 4) (hv : degreeOf 1 H = 1)
    (ha : degreeOf 2 H ≤ 30000) (hw : 0 < degreeOf 3 H) (hb : degreeOf 3 H ≤ b)
    (hc : Counts g Γ H) : Γ.card ≤ 392000*(p*b+30100) :=
  (h.wide_quartic hΓ hn hx hv (ha.trans (by decide)) hw hb hc).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left (by omega) _))
end Quartz72
end
end
end

-- Source module RibbonTiny
section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false

/- QuartzAxis -/
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
abbrev Spot (e : ℕ) := Fin 5 × Fin (e+1)
variable {e : ℕ}
section Algebra
variable {R : Type} [CommRing R]
def jets (u v : R) : Fin 5 → R := ![1,u,u^2,v,u*v]
def entry (e : ℕ) (u v z : R) (i : Spot e) := z^(i.2 : ℕ) * jets u v i.1
def coef (P : Spot e → R) (z : R) (i : Fin 5) := ∑ k : Fin (e+1), P (i,k) * z^(k:ℕ)
def value5 (P : Spot e → R) (u v z : R) :=
  coef P z 0 + coef P z 1 * u + coef P z 2 * u^2 + coef P z 3 * v + coef P z 4 * (u*v)
theorem entry_eq (P : Spot e → R) (u v z : R) :
    ∑ i, P i * entry e u v z i = value5 P u v z := by
  rw [Fintype.sum_prod_type]
  have h (i : Fin 5) :
      (∑ k, P (i,k) * entry e u v z (i,k)) = coef P z i * jets u v i := by
    simp only [entry,coef,sum_mul,mul_assoc]
  simp_rw [h]
  rw [Fin.sum_univ_five]
  change coef P z 0 * 1 + _ + _ + _ + _ = _
  rw [mul_one]
  rfl
theorem entry_map {S : Type} [CommRing S] (j : R →+* S) (u v z : R) (i : Spot e) :
    j (entry e u v z i) = entry e (j u) (j v) (j z) i := by
  have h (a : Fin 5) : j (jets u v a) = jets (j u) (j v) a := by
    fin_cases a <;> simp [jets]
  rw [entry,entry,map_mul,map_pow,h]
def center (P : Spot e → R) (y : R) (i : Spot e) :=
  ![P (0,i.2) + P (1,i.2)*y + P (2,i.2)*y^2,
    P (1,i.2) + 2*P (2,i.2)*y, P (2,i.2), P (3,i.2) + P (4,i.2)*y,P (4,i.2)] i.1
theorem center_ne {P : Spot e → R} (hn : P ≠ 0) (y : R) : center P y ≠ 0 := by
  intro hz
  apply hn
  funext i
  obtain ⟨a,k⟩ := i
  have h₂ : P (2,k) = 0 := congrFun hz (2,k)
  have h₄ : P (4,k) = 0 := congrFun hz (4,k)
  have h₁ : P (1,k) + 2*P (2,k)*y = 0 := congrFun hz (1,k)
  have h₃ : P (3,k) + P (4,k)*y = 0 := congrFun hz (3,k)
  simp only [h₂,h₄,mul_zero,zero_mul,add_zero] at h₁ h₃
  have h₀ : P (0,k) + P (1,k)*y + P (2,k)*y^2 = 0 := congrFun hz (0,k)
  simp only [h₁,h₂,zero_mul,add_zero] at h₀
  fin_cases a
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄
theorem center_eq (P : Spot e → R) (y u v z : R) :
    value5 (center P y) (u-y) v z = value5 P u v z := by
  have h₀ : coef (center P y) z 0 = coef P z 0 + coef P z 1*y + coef P z 2*y^2 := by
    simp only [coef,sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    change (P (0,i) + P (1,i)*y + P (2,i)*y^2) * z^(i:ℕ) = _
    ring
  have h₁ : coef (center P y) z 1 = coef P z 1 + 2*coef P z 2*y := by
    simp only [coef,mul_sum,sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    change (P (1,i) + 2*P (2,i)*y) * z^(i:ℕ) = _
    ring
  have h₃ : coef (center P y) z 3 = coef P z 3 + coef P z 4*y := by
    simp only [coef,sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    change (P (3,i) + P (4,i)*y) * z^(i:ℕ) = _
    ring
  have h₂ : coef (center P y) z 2 = coef P z 2 := rfl
  have h₄ : coef (center P y) z 4 = coef P z 4 := rfl
  rw [value5,value5,h₀,h₁,h₂,h₃,h₄]
  ring
end Algebra
theorem produce_primitive {κ : Type} (x y : L)
    (f : κ → Polynomial L) (a : κ → L) (P : Spot e → XField)
    (hn : P ≠ 0) (h : ∀ z, value5 P
      (algebraMap (Polynomial L) XField (f z))
      (algebraMap (Polynomial L) XField (f z).derivative) (RatFunc.C (a z)) = 0) :
    ∃ Q : Spot e → Polynomial L, (∃ i, (Q i).eval x ≠ 0) ∧
    ∀ z, value5 Q (f z - Polynomial.C y) (f z).derivative (Polynomial.C (a z)) = 0 := by
  let M (z : κ) := entry e (f z - Polynomial.C y) (f z).derivative (Polynomial.C (a z))
  let P' := center P (RatFunc.C y)
  have hv (z : κ) : ∑ j, P' j * algebraMap (Polynomial L) XField (M z j) = 0 := by
    simp only [M,P',entry_map,map_sub,RatFunc.algebraMap_C]
    rw [entry_eq,center_eq]
    exact h z
  obtain ⟨Q,hQ,hw⟩ := normalize M x P' (center_ne hn _) hv
  refine ⟨Q,hQ,fun z => ?_⟩
  rw [← entry_eq]
  exact hw z
end Sheet
end Quartz72
end
end

/- QuartzCast -/
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
def jetsPair : Fin 5 → ℕ × ℕ := ![(0,0),(1,0),(2,0),(0,1),(1,1)]
def jetsSmall : Finset (ℕ × ℕ) := {(0,0),(1,0),(2,0),(0,1),(1,1)}
variable {e : ℕ} {H : Law}
theorem jetsSmall_index (hx : jetDegree H ≤ 2) (hv : degreeOf 1 H ≤ 1) :
    ∀ d ∈ H.support, jetIndex d ∈ jetsSmall := by
  intro d hd
  have h₀ := (jet_index hd).trans hx
  have h₁ := (le_degreeOf_of_mem_support 1 hd).trans hv
  simp only [jetsSmall,jetIndex,mem_insert,mem_singleton,Prod.mk.injEq]
  omega
theorem jetsSmall_exists (d : ℕ × ℕ) (hd : d ∈ jetsSmall) : ∃ i : Fin 5, jetsPair i = d := by
  simp only [jetsSmall,mem_insert,mem_singleton] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩
  · exact ⟨4,rfl⟩
def entries (e : ℕ) (H : Law) (j : Spot e) :=
  (slice H (jetsPair j.1).1 (jetsPair j.1).2).coeff j.2
theorem entries_ne (hn : H ≠ 0) (hm : degreeOf 2 H < p) (he : seedDegree H ≤ e)
    (hx : jetDegree H ≤ 2) (hv : degreeOf 1 H ≤ 1) : entries e H ≠ 0 := by
  intro hz
  obtain ⟨d,hd⟩ := support_nonempty.mpr hn
  obtain ⟨i,hi⟩ := jetsSmall_exists _ (jetsSmall_index hx hv d hd)
  have hh := slice_ne hm hd
  let P := slice H (d 0) (d 1)
  have ht : P.natDegree < e+1 := Nat.lt_succ_of_le ((slice_degree ..).trans he)
  apply Polynomial.leadingCoeff_ne_zero.mpr hh
  have hv' : entries e H (i,⟨P.natDegree,ht⟩) = 0 := congrFun hz _
  simp only [entries,hi,jetIndex] at hv'
  exact hv'
theorem entries_coef (he : seedDegree H ≤ e) (i : Fin 5) (z : K) :
    coef (entries e H) (seed z) i = atom H (jetsPair i).1 (jetsPair i).2 z := by
  rw [atom,Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le ((slice_degree ..).trans he)),
    ← Fin.sum_univ_eq_sum_range]
  rfl
theorem entries_eval (he : seedDegree H ≤ e) (hx : jetDegree H ≤ 2) (hv : degreeOf 1 H ≤ 1)
    (u v : XField) (z : K) : value5 (entries e H) u v (seed z) =
    eval ![u,v,seed z,seed (σ z)] H := by
  rw [value5,eval_slices _ (jetsSmall_index hx hv)]
  simp only [entries_coef he,jetsSmall,sum_insert (by decide : (0,0) ∉
    ({(1,0),(2,0),(0,1),(1,1)} : Finset (ℕ × ℕ))),
    sum_insert (by decide : (1,0) ∉ ({(2,0),(0,1),(1,1)} : Finset (ℕ × ℕ))),
    sum_insert (by decide : (2,0) ∉ ({(0,1),(1,1)} : Finset (ℕ × ℕ))),
    sum_insert (by decide : (0,1) ∉ ({(1,1)} : Finset (ℕ × ℕ))),sum_singleton]
  change atom H 0 0 z + atom H 1 0 z * u + atom H 2 0 z * u^2 +
    atom H 0 1 z * v + atom H 1 1 z * (u*v) = _
  unfold atom
  ring
theorem entries_apply (he : seedDegree H ≤ e) (hx : jetDegree H ≤ 2) (hv : degreeOf 1 H ≤ 1)
    {g : Decoders} {z : K} (hz : eval (point g z) H = 0) :
    value5 (entries e H) (algebraMap (Polynomial L) XField (liftPoly (g z)))
      (algebraMap (Polynomial L) XField (liftPoly (g z)).derivative)
      (RatFunc.C (algebraMap K L z)) = 0 := by
  change value5 (entries e H) _ _ (seed z) = 0
  have hh : (liftPoly (g z)).derivative = liftPoly (g z).derivative := Polynomial.derivative_map ..
  rw [entries_eval he hx hv,hh]
  exact hz
end Sheet
end Quartz72
end
end

/- QuartzLocal -/
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
variable {e : ℕ}
def sp (Q : Spot e → Polynomial L) (x : L) (i : Fin 5) : Vec e :=
  fun k => (Q (i,k)).eval x
def spD (Q : Spot e → Polynomial L) (x : L) (i : Fin 5) : Vec e :=
  fun k => (Q (i,k)).derivative.eval x
theorem coef_sp (Q : Spot e → Polynomial L) (x z : L) (i : Fin 5) :
    (coef Q (Polynomial.C z) i).eval x = atZ (sp Q x i) z := by
  rw [coef,Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,atZ,sp]
theorem coef_spD (Q : Spot e → Polynomial L) (x z : L) (i : Fin 5) :
    (coef Q (Polynomial.C z) i).derivative.eval x = atZ (spD Q x i) z := by
  rw [coef,Polynomial.derivative_sum,Polynomial.eval_finsetSum]
  refine sum_congr rfl fun j _ => ?_
  rw [← map_pow,Polynomial.derivative_mul,Polynomial.derivative_C,mul_zero,add_zero,
    Polynomial.eval_mul,Polynomial.eval_C]
  rfl
variable {Q : Spot e → Polynomial L} {f : Polynomial L} {x y z : L}
theorem hit₀ (hh : f.eval x = y)
    (he : value5 Q (f - Polynomial.C y) f.derivative (Polynomial.C z) = 0) :
    form (b := 2) ![sp Q x 0,sp Q x 3,0] (f.derivative.eval x) z = 0 := by
  have ha : (value5 Q (f - Polynomial.C y) f.derivative (Polynomial.C z)).eval x = 0 := by
    rw [he,Polynomial.eval_zero]
  rw [form2,atZ_zero,zero_mul,add_zero]
  simpa only [value5,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_pow,
    Polynomial.eval_C,hh,sub_self,mul_zero,zero_mul,add_zero,zero_pow (by decide : 2 ≠ 0),
    coef_sp] using ha
theorem hit₁ (hh : f.eval x = y) (hd : sp Q x 3 = 0)
    (he : value5 Q (f - Polynomial.C y) f.derivative (Polynomial.C z) = 0) :
    form (b := 2) ![spD Q x 0,sp Q x 1 + spD Q x 3,sp Q x 4] (f.derivative.eval x) z = 0 := by
  have ha : (value5 Q (f - Polynomial.C y) f.derivative (Polynomial.C z)).derivative.eval x = 0 := by
    rw [he,map_zero,Polynomial.eval_zero]
  rw [form2,atZ_add]
  simp only [value5,pow_two,map_add,Polynomial.derivative_mul,map_sub,Polynomial.derivative_C,
    Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_C,
    hh,sub_self,sub_zero,mul_zero,zero_mul,add_zero,zero_add,coef_spD,coef_sp,hd,atZ_zero] at ha
  linear_combination ha
theorem miss₀ (hh : f.eval x ≠ y) (ha : sp Q x 0 = 0) (hd : sp Q x 3 = 0)
    (hr : sp Q x 4 = 0)
    (he : value5 Q (f - Polynomial.C y) f.derivative (Polynomial.C z) = 0) :
    form (b := 1) ![sp Q x 1 - y • sp Q x 2,sp Q x 2] (f.eval x) z = 0 := by
  have hv : (value5 Q (f - Polynomial.C y) f.derivative (Polynomial.C z)).eval x = 0 := by
    rw [he,Polynomial.eval_zero]
  simp only [value5,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_pow,
    Polynomial.eval_C,coef_sp,ha,hd,hr,atZ_zero,zero_mul,zero_add,add_zero] at hv
  rw [form1,atZ_sub,atZ_smul]
  apply (mul_eq_zero.mp (show (f.eval x-y)*(atZ (sp Q x 1) z - y*atZ (sp Q x 2) z +
    atZ (sp Q x 2) z * f.eval x) = 0 from ?_)).resolve_left (sub_ne_zero.mpr hh)
  linear_combination hv
end Sheet
end Quartz72
end
end

/- QuartzChoose -/
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
variable {e : ℕ} {κ : Type}
def Allowed (f : κ → Polynomial L) (a : κ → L) (x y : L) (e : ℕ) : Prop :=
  ∃ A : Station 2 1 e, A.x = x ∧ A.y = y ∧ ∀ z, A.covers (f z) (a z)
variable {f : κ → Polynomial L} {a : κ → L} {x y : L}
theorem of_slope {P : Mat 2 e} (hn : P ≠ 0)
    (hh : ∀ z, (f z).eval x = y → form P ((f z).derivative.eval x) (a z) = 0) :
    Allowed f a x y e := by
  refine ⟨⟨x,y,true,poly P,poly_ne hn,(poly_deg P).1,(poly_deg P).2⟩,rfl,rfl,?_⟩
  intro z hz
  change eval ![(f z).derivative.eval x,a z] (poly P) = 0
  rw [poly_eval]
  exact hh z hz
theorem of_value {P : Mat 1 e} (hn : P ≠ 0)
    (hh : ∀ z, (f z).eval x ≠ y → form P ((f z).eval x) (a z) = 0) :
    Allowed f a x y e := by
  refine ⟨⟨x,y,false,poly P,poly_ne hn,(poly_deg P).1,(poly_deg P).2⟩,rfl,rfl,?_⟩
  intro z hz
  change eval ![(f z).eval x,a z] (poly P) = 0
  rw [poly_eval]
  exact hh z hz
theorem allowed_of_primitive {Q : Spot e → Polynomial L}
    (hn : ∃ i, (Q i).eval x ≠ 0)
    (hq : ∀ z, value5 Q (f z - Polynomial.C y) (f z).derivative (Polynomial.C (a z)) = 0) :
    Allowed f a x y e := by
  by_contra hall
  have h₀ : (![sp Q x 0,sp Q x 3,0] : Mat 2 e) = 0 := by
    by_contra hn'
    exact hall (of_slope hn' fun z hz => hit₀ hz (hq z))
  have ha : sp Q x 0 = 0 := congrFun h₀ 0
  have hd : sp Q x 3 = 0 := congrFun h₀ 1
  have h₁ : (![spD Q x 0,sp Q x 1 + spD Q x 3,sp Q x 4] : Mat 2 e) = 0 := by
    by_contra hn'
    exact hall (of_slope hn' fun z hz => hit₁ hz hd (hq z))
  have hr : sp Q x 4 = 0 := congrFun h₁ 2
  have h₂ : (![sp Q x 1 - y • sp Q x 2,sp Q x 2] : Mat 1 e) = 0 := by
    by_contra hn'
    exact hall (of_value hn' fun z hz => miss₀ hz ha hd hr (hq z))
  have hc : sp Q x 2 = 0 := congrFun h₂ 1
  have hb : sp Q x 1 - y • sp Q x 2 = 0 := congrFun h₂ 0
  rw [hc,smul_zero,sub_zero] at hb
  obtain ⟨⟨i,j⟩,hh⟩ := hn
  apply hh
  fin_cases i
  · exact congrFun ha j
  · exact congrFun hb j
  · exact congrFun hc j
  · exact congrFun hd j
  · exact congrFun hr j
theorem allowed_of_value5 {P : Spot e → XField} (hn : P ≠ 0)
    (hp : ∀ z, value5 P (algebraMap (Polynomial L) XField (f z))
      (algebraMap (Polynomial L) XField (f z).derivative) (RatFunc.C (a z)) = 0)
    (x y : L) : Allowed f a x y e := by
  obtain ⟨Q,hu,hw⟩ := produce_primitive x y f a P hn hp
  exact allowed_of_primitive hu hw
end Sheet
end Quartz72
end
end

/- QuartzQuadratic -/
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
open Sheet
theorem Input.quadratic (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    {H : Law} (hn : H ≠ 0) (hv : degreeOf 1 H ≤ 1)
    (hm : degreeOf 2 H < p) (hx : jetDegree H ≤ 2)
    (hc : Counts g Γ H) : Γ.card ≤ 4449 * seedDegree H + 23 := by
  let f (z : Γ) := liftPoly (g z)
  let l (z : Γ) := algebraMap K L z
  have ht (i : I) : Allowed f l (anchor i) (symbol r i) (seedDegree H) := by
    exact allowed_of_value5 (f := f) (a := l) (entries_ne hn hm le_rfl hx hv)
      (fun z => entries_apply le_rfl hx hv (hc z z.property)) _ _
  unfold Allowed at ht
  choose A hx hy hw using ht
  exact h.station_count hΓ A hx hy fun z hz i => hw i ⟨z,hz⟩
theorem Input.quadratic_direct (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    {H : Law} {N : ℕ} (hir : Irreducible H) (hv : degreeOf 1 H = 1)
    (hx : jetDegree H ≤ 2)
    (hf : Fee (jetDegree H) (degreeOf 2 H) (degreeOf 3 H) N)
    (hc : Counts g Γ H) : Γ.card ≤ N := by
  have caps : degreeOf 2 H ≤ 750 ∧ degreeOf 3 H ≤ 30 ∧ 397*10^12 ≤ N := by
    generalize jetDegree H = x at hx hf
    generalize degreeOf 2 H = b at hf ⊢
    generalize degreeOf 3 H = c at hf ⊢
    cases hf <;> omega
  have hc' := h.quadratic hΓ hir.ne_zero hv.le (caps.1.trans_lt (by decide)) hx hc
  unfold seedDegree Soft.Twist.p at hc'
  omega
end Quartz72
end
end

section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzTinyLineLaw -/
section
noncomputable section
namespace Quartz72
open MvPolynomial
open scoped Classical
def OnLine (H : Law) {T : Type} [Field T] (ρ : Law →+* T) : Prop :=
  ∃ c b : T, ρ (MvPolynomial.X 1) = c * ρ (MvPolynomial.X 0) + b ∧
    ∀ u : T, eval₂Hom (ρ.comp MvPolynomial.C) ![u, c*u+b, ρ (MvPolynomial.X 2), ρ (MvPolynomial.X 3)] H = 0
def LineLaw : Prop :=
  ∀ {H : Law}, Irreducible H → jetDegree H = 5 → degreeOf 1 H = 3 →
    degreeOf 2 H ≤ 11000 →
    ∃ R : Law, ¬H ∣ R ∧ degreeOf 1 R ≤ 20 ∧ degreeOf 2 R ≤ 1000000 ∧
      ∀ {T : Type} [Field T] (ρ : Law →+* T), OnLine H ρ → ρ R = 0
end Quartz72
end
end

/- QuartzTinyBoard -/
section
set_option maxHeartbeats 3200000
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
namespace Tiny
structure Board where
  d : ℕ
  y : ℕ
  B : ℕ
  w : ℕ
  need : I → ℕ
namespace Board
variable (p : Board)
def regular : Prop := p.d ≤ p.B ∧ p.y ≤ p.w
def fullFee := ∑ i, area p.B p.w (p.need i)
def subFee (q : I → ℕ) := ∑ i, area (p.B-p.d) (p.w-p.y) (p.need i-q i)
end Board
end Tiny
variable {d y B w S h m n : ℕ} {P Q : Panel}
theorem strip_product_flex (hu : jdeg P ≤ d) (hv : degreeOf 1 P ≤ y) (hl : d ≤ B)
    (hw : y ≤ w) (hq : Q ∈ strip (B-d) (w-y) (S-degreeOf 3 P-B+(B-d)))
    (hs : degreeOf 3 P + B ≤ S) : P*Q ∈ strip B w S := by
  by_cases hn : Q = 0
  · rw [hn,mul_zero]; exact Submodule.zero_mem _
  obtain ⟨h₀,h₁,h₃⟩ := strip_caps hq hn
  exact strip_of ((weightedTotalDegree_mul_le ..).trans
      (show jdeg P+jdeg Q ≤ B by omega))
    ((degreeOf_mul_le ..).trans (by omega)) ((degreeOf_mul_le ..).trans_lt (by omega))
namespace Frame
variable (A : Frame)
abbrev Small_flex (P : Panel) (d y B w S m n : ℕ) :=
  Local (B-d) (w-y) (S-degreeOf 3 P-B) (m-n)
def multiplier_flex (P : Panel) (d y B w S m n : ℕ) : (Small_flex P d y B w S m n → L) →ₗ[L] Panel :=
  mix A.restore
theorem multiplier_flex_room (hu : jdeg P ≤ d) (hv : degreeOf 1 P ≤ y) (hl : d ≤ B)
    (hw : y ≤ w) (f : Small_flex P d y B w S m n → L) :
    P*A.multiplier_flex P d y B w S m n f ∈ strip B w S := by
  rw [multiplier_flex,mix_apply,Finset.mul_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [mul_smul_comm]
  have hi := i.hk
  exact Submodule.smul_mem _ _ (strip_product_flex hu hv hl hw
    (A.reverse.move_strip i.base_mem) (by omega))
theorem multiplier_flex_test (h : xVar^n ∣ A.shift P) (hn : ¬xVar^(n+1) ∣ A.shift P)
    {f : Small_flex P d y B w S m n → L}
    (hz : trim m (A.shift (P*A.multiplier_flex P d y B w S m n f)) = 0) : f = 0 := by
  rw [map_mul,trim_zero] at hz
  have hd := divide_product h hn hz
  simp only [multiplier_flex,mix_apply,map_sum,map_smul,A.shift_restore] at hd
  exact funext (Slot.out_test hd)
end Frame
open Module
namespace Tiny
namespace Board
variable (p : Board) (P : Panel) (A : I → Frame) (q : I → ℕ) (S : ℕ)
abbrev Extra := (i : I) → Frame.Small_flex P p.d p.y p.B p.w S (p.need i) (q i) → L
abbrev Report := (i : I) → hub p.B p.w (S+p.B) (p.need i)
theorem extra_rank : finrank L (p.Extra P q S) = (S-degreeOf 3 P-p.B)*p.subFee q := by
  rw [finrank_pi_fintype,subFee,mul_sum]
  exact sum_congr rfl fun i _ => (finrank_pi L).trans (Slot.local_card ..)
theorem report_rank : finrank L (p.Report S) ≤ (S+p.B)*p.fullFee := by
  let _ : ∀ i : I, Module.Free L (hub p.B p.w (S+p.B) (p.need i)) := fun _ => by infer_instance
  rw [finrank_pi_fintype,fullFee,mul_sum]
  exact sum_le_sum fun i _ => hub_rank ..
end Board
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyGate -/
section
set_option maxHeartbeats 3200000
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
namespace Tiny
namespace Board
variable (p : Board) (P : Panel) (A : I → Frame) (q : I → ℕ) (S h : ℕ)
abbrev Grid := (box p.B p.w S h) × (p.Extra P q S)
def adjust (i : I) : p.Grid P q S h →ₗ[L] Panel :=
  ((box p.B p.w S h).subtype.comp (LinearMap.fst L _ _)) -
    (LinearMap.mulLeft L P).comp
      (((A i).multiplier_flex P p.d p.y p.B p.w S (p.need i) (q i)).comp
        ((LinearMap.proj i).comp (LinearMap.snd L _ _)))
def gate (i : I) : p.Grid P q S h →ₗ[L] Panel ⧸ curtain (p.need i) :=
  (trim _).comp ((A i).shift.toLinearMap.comp (p.adjust P A q S h i))
theorem gate_value (i : I) (x : p.Grid P q S h) :
    p.gate P A q S h i x =
      trim (p.need i) ((A i).shift
        (x.1.val-P*(A i).multiplier_flex P p.d p.y p.B p.w S (p.need i) (q i) (x.2 i))) := rfl
variable {p P q A S h}
theorem gate_room (hp : p.regular) (hu : jdeg P ≤ p.d) (hv : degreeOf 1 P ≤ p.y)
    (i : I) (x : p.Grid P q S h) :
    p.gate P A q S h i x ∈ hub p.B p.w (S+p.B) (p.need i) := by
  rw [gate_value]
  exact (A i).shift_room (Submodule.sub_mem _ (box_strip x.1.property)
    ((A i).multiplier_flex_room hu hv hp.1 hp.2 (x.2 i))) _
def gridMap (hp : p.regular) (hu : jdeg P ≤ p.d) (hv : degreeOf 1 P ≤ p.y) (A : I → Frame)
    (q : I → ℕ) (S h : ℕ) : p.Grid P q S h →ₗ[L] p.Report S :=
  LinearMap.pi fun i => (p.gate P A q S h i).codRestrict _ (gate_room hp hu hv i)
theorem gate_zero {hp : p.regular} {hu : jdeg P ≤ p.d} {hv : degreeOf 1 P ≤ p.y}
    {x : p.Grid P q S h} (hx : gridMap hp hu hv A q S h x = 0) (i : I) :
    p.gate P A q S h i x = 0 := congrArg Subtype.val (congrFun hx i)
theorem gate_test (hh : Exact A P q) {hp : p.regular} {hu : jdeg P ≤ p.d}
    {hv : degreeOf 1 P ≤ p.y} (f : p.Extra P q S)
    (hx : gridMap hp hu hv A q S h (0,f) = 0) : f = 0 := by
  funext i
  have he := gate_zero hx i
  rw [gate_value] at he
  apply (A i).multiplier_flex_test (hh.vanish i) (hh.exactOrder i)
  simpa only [Submodule.coe_zero,zero_sub,map_neg,neg_eq_zero] using he
end Board
open Module
variable {P Q : Panel} {B w S h E : ℕ} {p : Board} {A : I → Frame} {q : I → ℕ}
instance (p : Board) (S : ℕ) : Module.Finite L (p.Report S) := by
  unfold Board.Report
  infer_instance
instance (P : Panel) (p : Board) (q : I → ℕ) (S : ℕ) : Module.Finite L (p.Extra P q S) := by
  unfold Board.Extra
  infer_instance
theorem fit_rank_flex (hu : jdeg P = p.d) (hv : degreeOf 1 P = p.y)
    (hc : (S-degreeOf 3 P)*layers (p.B-p.d) (p.w-p.y) (h-ht P) + (S+p.B)*p.fullFee <
      S*layers p.B p.w h + (S-degreeOf 3 P-p.B)*p.subFee q) :
    (S-degreeOf 3 P)*layers (p.B-jdeg P) (p.w-degreeOf 1 P) (h-ht P) +
      finrank L (p.Report S) < S*layers p.B p.w h + finrank L (p.Extra P q S) := by
  rw [hu,hv,p.extra_rank]
  exact lt_of_le_of_lt (Nat.add_le_add_left (p.report_rank S) _) hc
theorem fit_grid_flex (hp : p.regular) (hn : P ≠ 0) (hu : jdeg P = p.d) (hv : degreeOf 1 P = p.y)
    (hh : Exact A P q)
    (hc : (S-degreeOf 3 P)*layers (p.B-p.d) (p.w-p.y) (h-ht P) + (S+p.B)*p.fullFee <
      S*layers p.B p.w h + (S-degreeOf 3 P-p.B)*p.subFee q) :
    ∃ Q : box p.B p.w S h, ∃ f : p.Extra P q S,
      Board.gridMap hp hu.le hv.le A q S h (Q,f) = 0 ∧ ¬P ∣ Q.val :=
  escape (B := p.B) (w := p.w) (S := S) (h := h)
    (M := p.Extra P q S) (N := p.Report S) (Board.gridMap hp hu.le hv.le A q S h) hn
    (Board.gate_test hh (hp := hp) (hu := hu.le) (hv := hv.le)) (fit_rank_flex hu hv hc)
def trained_flex (A : I → Frame) (q : I → ℕ) (p : Board) (P Q : Panel) : Prop :=
  ∀ i, ∃ M : Panel, xVar^(p.need i) ∣ (A i).shift (Q-P*M)
theorem train_flex (hp : p.regular) (hn : P ≠ 0) (hu : jdeg P = p.d) (hv : degreeOf 1 P = p.y)
    (hh : Exact A P q)
    (hc : (S-degreeOf 3 P)*layers (p.B-p.d) (p.w-p.y) (h-ht P) + (S+p.B)*p.fullFee <
      S*layers p.B p.w h + (S-degreeOf 3 P-p.B)*p.subFee q) :
    ∃ Q ∈ box p.B p.w S h, ¬P ∣ Q ∧ trained_flex A q p P Q := by
  obtain ⟨Q,f,hf,hnd⟩ := fit_grid_flex hp hn hu hv hh hc
  refine ⟨Q,Q.property,hnd,fun i => ?_⟩
  have hz := Board.gate_zero (x := (Q,f)) (hp := hp) (hu := hu.le) (hv := hv.le) hf i
  rw [Board.gate_value,trim_zero] at hz
  exact ⟨(A i).multiplier_flex P p.d p.y p.B p.w S (p.need i) (q i) (f i),hz⟩
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyParts -/
section
set_option maxHeartbeats 3200000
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
namespace Tiny
variable {i : Fin 4} {F : Panel} {n : ℕ} {d : Fin 4 →₀ ℕ}
def parts (i : Fin 4) : Panel →ₐ[L] Polynomial Panel :=
  aeval (fun j => if j = i then Polynomial.X else Polynomial.C (MvPolynomial.X j))
theorem parts_free (hw : degreeOf i F = 0) : parts i F = Polynomial.C F := by
  apply MvPolynomial.hom_congr_vars (f₁:=(parts i).toRingHom)
    (f₂:=(Polynomial.C : Panel →+* Polynomial Panel)) (p₁:=F) _ _ rfl
  · ext c : 1
    exact (parts i).commutes c
  intro j hj _
  have h : j ≠ i := by rintro rfl;exact mem_vars_iff_degreeOf_ne_zero.mp hj hw
  change parts i (MvPolynomial.X j) = Polynomial.C (MvPolynomial.X j)
  rw [parts,aeval_X,ite_eq_right h]
theorem parts_at (i : Fin 4) (F : Panel) :
    (parts i F).eval (MvPolynomial.X i) = F := by
  induction F using MvPolynomial.induction_on with
  | C c => rw [parts_free (degreeOf_C _ _),Polynomial.eval_C]
  | add f g hf hg => rw [map_add,Polynomial.eval_add,hf,hg]
  | mul_X f j hf =>
    rw [map_mul,Polynomial.eval_mul,hf,parts,aeval_X]
    split
    · subst j;rw [Polynomial.eval_X]
    rw [Polynomial.eval_C]
theorem parts_mono (i : Fin 4) (d : Fin 4 →₀ ℕ) (c : L) :
    parts i (monomial d c) =
      Polynomial.C (monomial (d.erase i) c) * Polynomial.X^(d i) := by
  by_cases h : c = 0
  · rw [h,map_zero,map_zero,map_zero,map_zero,zero_mul]
  have he : d = d.erase i + Finsupp.single i (d i) := by
    ext j;by_cases hj : j = i
    · subst j;simp
    simp [Finsupp.erase_ne hj,hj]
  have hw : degreeOf i (monomial (d.erase i) c) = 0 := by
    rw [degreeOf_monomial_eq _ _ h,Finsupp.erase_same]
  conv_lhs => rw [he,monomial_add_single,map_mul,parts_free hw,map_pow,parts,aeval_X,ite_eq_left rfl]
theorem slot_sum {ι : Type} (s : Finset ι) (p : ι → Polynomial Panel) (n : ℕ) :
    (∑ i ∈ s, p i).coeff n = ∑ i ∈ s, (p i).coeff n := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi,sum_insert hi,Polynomial.coeff_add,ih]
theorem parts_support (h : d ∈ ((parts i F).coeff n).support) :
    ∃ e ∈ F.support, e i = n ∧ d = e.erase i := by
  by_contra! hc
  apply mem_support_iff.mp h
  conv_lhs => rw [as_sum F,map_sum,slot_sum,coeff_sum]
  refine sum_eq_zero (fun e he => ?_)
  rw [parts_mono,Polynomial.coeff_C_mul_X_pow]
  split
  next h =>
    rw [coeff_monomial,ite_eq_right]
    exact (hc e he h.symm).symm
  rfl
theorem parts_clean (i : Fin 4) (F : Panel) (n : ℕ) :
    degreeOf i ((parts i F).coeff n) = 0 := by
  rw [degreeOf_eq_sup]
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  intro d hd
  obtain ⟨e,_,_,rfl⟩ := parts_support hd
  exact Finsupp.erase_same.le
theorem parts_degree (i : Fin 4) (F : Panel) : (parts i F).natDegree ≤ degreeOf i F := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_contra hc
  obtain ⟨d,hd⟩ := support_nonempty.mpr hc
  obtain ⟨e,he,rfl,_⟩ := parts_support hd
  exact hn.not_ge (monomial_le_degreeOf i he)
theorem parts_other (F : Panel) (i e : Fin 4) (n : ℕ) :
    degreeOf e ((parts i F).coeff n) ≤ degreeOf e F := by
  apply degreeOf_le_iff.mpr
  intro d hd
  obtain ⟨f,hf,_,rfl⟩ := parts_support hd
  by_cases h : e = i
  · rw [h,Finsupp.erase_same]; omega
  rw [Finsupp.erase_ne h]
  exact monomial_le_degreeOf e hf
theorem parts_nonzero {F : Panel} {i : Fin 4} (h : F ≠ 0) :
    ∃ n, (parts i F).coeff n ≠ 0 := by
  by_contra! hh
  have he : parts i F = 0 := by apply Polynomial.ext; intro n; simp only [hh,Polynomial.coeff_zero]
  exact h ((parts_at i F).symm.trans (by rw [he,Polynomial.eval_zero]))
theorem parts_add (F G : Panel) (i : Fin 4) (n : ℕ) :
    (parts i (F+G)).coeff n = (parts i F).coeff n + (parts i G).coeff n := by
  rw [map_add,Polynomial.coeff_add]
theorem parts_mul {G : Panel} (F : Panel) (h : degreeOf i G = 0) (n : ℕ) :
    (parts i (F*G)).coeff n = (parts i F).coeff n * G := by
  rw [map_mul,parts_free h,Polynomial.coeff_mul_C]
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyMatrix -/
section
set_option maxHeartbeats 3200000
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
namespace Tiny
open Matrix
open scoped Matrix
namespace Syl
variable {P Q : Panel} {x w d y n m : ℕ}
abbrev Cells (w y : ℕ) := Fin w ⊕ Fin y
def spin (P Q : Panel) (i : Cells w y) : Panel :=
  match i with
  | .inl a => vVar^a.val*P
  | .inr a => vVar^a.val*Q
def ix (i : Cells w y) := (finSumFinEquiv i).val
def mat (P Q : Panel) (w y : ℕ) : Matrix (Cells w y) (Cells w y) Panel :=
  Matrix.of fun i j => (parts 1 (spin P Q i)).coeff (ix j)
theorem entry (i j : Cells w y) :
    mat P Q w y i j = (parts 1 (spin P Q i)).coeff (ix j) := rfl
theorem rank_v (P : Panel) (n : ℕ) : degreeOf 1 (vVar^n*P) ≤ n+degreeOf 1 P := by
  refine (degreeOf_mul_le ..).trans ?_
  refine Nat.add_le_add_right ((degreeOf_pow_le ..).trans ?_) _
  simp [vVar]
theorem short (hp : degreeOf 1 P ≤ y) (hq : degreeOf 1 Q ≤ w) (i : Cells w y) :
    (parts 1 (spin P Q i)).natDegree < w+y := by
  refine lt_of_le_of_lt (parts_degree ..) ?_
  cases i with
  | inl a => exact lt_of_le_of_lt (rank_v ..) (by omega)
  | inr a => exact lt_of_le_of_lt (rank_v ..) (by omega)
theorem write_row (hp : degreeOf 1 P ≤ y) (hq : degreeOf 1 Q ≤ w) (i : Cells w y) :
    (∑ j : Cells w y, mat P Q w y i j * vVar^(ix j)) = spin P Q i := by
  have hh := Polynomial.as_sum_range_C_mul_X_pow' (parts 1 (spin P Q i)) (short hp hq i)
  have he := congrArg (Polynomial.eval vVar) hh
  rw [parts_at] at he
  simp only [Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_pow,Polynomial.eval_X] at he
  rw [← Fin.sum_univ_eq_sum_range] at he
  rw [← Equiv.sum_comp finSumFinEquiv] at he
  exact he.symm
theorem dependence (hd : (mat P Q w y).det = 0) :
    ∃ u : Cells w y → Panel, u ≠ 0 ∧ (∀ i, degreeOf 1 (u i) = 0) ∧
      u ᵥ* mat P Q w y = 0 := by
  obtain ⟨z,hz,hz'⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hd
  have ⟨i,hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra! hh
    exact hz (funext hh)
  obtain ⟨n,hn⟩ := parts_nonzero (i := 1) hi
  refine ⟨fun j => (parts 1 (z j)).coeff n,fun h => hn (congrFun h i),
    fun _ => parts_clean ..,?_⟩
  ext j : 1
  have ht := congrArg (fun f => (parts 1 f).coeff n) (congrFun hz' j)
  simp only [vecMul,dotProduct,Pi.zero_apply,map_sum,slot_sum,map_zero,Polynomial.coeff_zero] at ht ⊢
  rw [← ht]
  exact sum_congr rfl fun k _ => (parts_mul (z k) (parts_clean ..) n).symm
end Syl
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyInvert -/
section
set_option maxHeartbeats 3200000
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
namespace Tiny
open Matrix
open scoped Matrix
namespace Syl
variable {P Q : Panel} {x w d y n m : ℕ}
def collapse (u : Fin n → Panel) := ∑ i, u i * vVar^i.val
theorem read_collapse {u : Fin n → Panel} (h : ∀ i, degreeOf 1 (u i) = 0)
    (j : Fin n) : (parts 1 (collapse u)).coeff j.val = u j := by
  rw [collapse,map_sum,slot_sum,sum_eq_single_of_mem j (mem_univ _)]
  · rw [map_mul,parts_free (h _),map_pow,vVar,parts,aeval_X,ite_eq_left rfl,
      Polynomial.coeff_C_mul_X_pow,ite_eq_left rfl]
  intro i _ hi
  rw [map_mul,parts_free (h _),map_pow,vVar,parts,aeval_X,ite_eq_left rfl,
      Polynomial.coeff_C_mul_X_pow]
  split
  next he => exact False.elim (hi (by omega))
  rfl
theorem collapse_zero {u : Fin n → Panel} (h : ∀ i, degreeOf 1 (u i) = 0)
    (hh : collapse u = 0) (j : Fin n) : u j = 0 := by
  rw [← read_collapse h j,hh,map_zero,Polynomial.coeff_zero]
theorem collapse_degree {u : Fin n → Panel} (h : ∀ i, degreeOf 1 (u i) = 0)
    (hn : 0 < n) : degreeOf 1 (collapse u) < n := by
  rw [collapse,degreeOf_eq_sup]
  apply lt_of_le_of_lt (b := n-1) _ (by omega)
  refine Finset.sup_le_iff.mpr fun t ht => ?_
  obtain ⟨i,_,hm⟩ := mem_biUnion.mp (support_sum ht)
  have he := rank_v (u i) i.val
  rw [mul_comm, h i] at he
  exact (monomial_le_degreeOf 1 hm).trans (by omega)
theorem det_ne (hi : Irreducible P) (hp : degreeOf 1 P = y) (hy : 0 < y)
    (hq : degreeOf 1 Q ≤ w) (hn : ¬P ∣ Q) : (mat P Q w y).det ≠ 0 := by
  intro hd
  obtain ⟨u,hu,hv,hm⟩ := dependence hd
  have h₀ : ∑ i, u i * spin P Q i = 0 := by
    simp_rw [← write_row hp.le hq,mul_sum,← mul_assoc]
    rw [sum_comm]
    refine sum_eq_zero fun j _ => ?_
    rw [← sum_mul]
    exact mul_eq_zero_of_left (congrFun hm j) _
  have he : collapse (u ∘ Sum.inl)*P + collapse (u ∘ Sum.inr)*Q = 0 := by
    rw [Fintype.sum_sum_type] at h₀
    simpa only [collapse,sum_mul,mul_assoc,Function.comp_apply,spin] using h₀
  have hl : P ∣ collapse (u ∘ Sum.inr)*Q := by
    rw [show collapse (u ∘ Sum.inr)*Q = -(collapse (u ∘ Sum.inl)*P) from
      eq_neg_of_add_eq_zero_right he]
    exact dvd_neg.mpr (dvd_mul_left ..)
  have hr := (irreducible_iff_prime.mp hi).dvd_or_dvd hl |>.resolve_right hn
  have h₂ (i : Fin y) : degreeOf 1 ((u ∘ Sum.inr) i) = 0 := hv _
  have hz : collapse (u ∘ Sum.inr) = 0 := by
    by_contra h
    have hh : degreeOf 1 P ≤ degreeOf 1 (collapse (u ∘ Sum.inr)) := by
      obtain ⟨G,hG⟩ := hr
      rw [hG] at h ⊢
      rw [degreeOf_mul_eq hi.ne_zero (right_ne_zero_of_mul h)]
      omega
    rw [hp] at hh
    exact (collapse_degree h₂ hy).not_ge hh
  rw [hz,zero_mul,add_zero] at he
  have hz' := (mul_eq_zero.mp he).resolve_right hi.ne_zero
  exact hu (funext fun i => by
    cases i with
    | inl j => exact collapse_zero (u := u ∘ Sum.inl) (fun _ => hv _) hz' j
    | inr j => exact collapse_zero h₂ hz j)
end Syl
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyWitness -/
section
set_option maxHeartbeats 3200000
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
namespace Tiny
open Matrix
open scoped Matrix
namespace Syl
variable {P Q : Panel} {x w d y n m : ℕ}
theorem det_zero {R : Type} [CommRing R] [IsDomain R] (f : Panel →+* R)
    (hy : 0 < y) (hp : degreeOf 1 P ≤ y) (hq : degreeOf 1 Q ≤ w) (h₀ : f P = 0)
    (h₁ : f Q = 0) : f (mat P Q w y).det = 0 := by
  rw [RingHom.map_det]
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨fun j => f vVar ^ ix j,?_,?_⟩
  · intro he
    have hh := congrFun he (finSumFinEquiv.symm ⟨0,by omega⟩)
    simp [ix] at hh
  ext i : 1
  have hz := congrArg f (write_row hp hq i)
  have hs : f (spin P Q i) = 0 := by cases i <;> simp [spin,h₀,h₁]
  simp only [Function.comp_apply,Matrix.mulVec,dotProduct,Matrix.map_apply,Pi.zero_apply,
      map_sum,map_mul,map_pow,hs] at hz
  exact hz
def raw (P Q : Panel) (i : Cells w y) : Panel := Sum.elim (fun _ => P) (fun _ => Q) i
def tilt (i : Cells w y) : ℕ := Sum.elim Fin.val Fin.val i
theorem spin_eq (i : Cells w y) : spin P Q i = vVar^(tilt i) * raw P Q i := by
  cases i <;> rfl
theorem entry_bound (i j : Cells w y) (hh : mat P Q w y i j ≠ 0) :
    degreeOf 0 (mat P Q w y i j) + ix j ≤ jdeg (raw P Q i) + tilt i := by
  rw [entry,spin_eq] at hh ⊢
  obtain ⟨d,hd⟩ := support_nonempty.mpr hh
  obtain ⟨g,hg,he,_⟩ := parts_support hd
  have hs : jdeg (vVar^(tilt i)*raw P Q i) ≤ jdeg (raw P Q i) + tilt i := by
    unfold jdeg
    refine (weightedTotalDegree_mul_le ..).trans ?_
    refine (Nat.add_le_add_right (weightedTotalDegree_pow_le ..) _).trans ?_
    rw [vVar,wt_var]
    simp [Nat.add_comm]
  have hl := (jdeg_index hg).trans hs
  have hU : degreeOf 0 ((parts 1 (vVar^(tilt i)*raw P Q i)).coeff (ix j)) ≤
      jdeg (raw P Q i) + tilt i - ix j := by
    apply degreeOf_le_iff.mpr
    intro e he'
    obtain ⟨b,hb,hm,rfl⟩ := parts_support he'
    rw [Finsupp.erase_ne (by decide : (0 : Fin 4) ≠ 1)]
    have := (jdeg_index hb).trans hs
    omega
  omega
theorem seed_bound (i j : Cells w y) :
    degreeOf 3 (mat P Q w y i j) ≤ degreeOf 3 (raw P Q i) := by
  rw [entry,spin_eq]
  refine (parts_other ..).trans ((degreeOf_mul_le ..).trans ?_)
  refine (Nat.add_le_add_right (degreeOf_pow_le ..) _).trans ?_
  simp [vVar,degreeOf_X_of_ne]
end Syl
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyDet -/
section
set_option maxHeartbeats 3200000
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
namespace Tiny
open Matrix
open scoped Matrix
namespace Syl
variable {P Q : Panel} {x w d y n m : ℕ}
variable {i : Fin 4} {B J : ℕ}
theorem term_degree (h : ∀ σ : Equiv.Perm (Cells w y),
    (∀ j, mat P Q w y (σ j) j ≠ 0) → ∑ j, degreeOf i (mat P Q w y (σ j) j) ≤ n) :
    degreeOf i (mat P Q w y).det ≤ n := by
  rw [Matrix.det_apply']
  refine (degreeOf_sum_le ..).trans (Finset.sup_le fun σ _ => ?_)
  by_cases hh : ∀ j, mat P Q w y (σ j) j ≠ 0
  · refine (degreeOf_mul_le ..).trans ?_
    rw [← map_intCast (MvPolynomial.C : L →+* Panel),degreeOf_C,zero_add]
    exact (degreeOf_prod_le ..).trans (h σ hh)
  push Not at hh
  obtain ⟨j,hj⟩ := hh
  rw [prod_eq_zero (f := fun i => mat P Q w y (σ i) i) (mem_univ j) hj,mul_zero,degreeOf_zero]
  exact Nat.zero_le _
theorem weight (w y : ℕ) : ∑ i : Cells w y, ix i = (∑ i : Cells w y, tilt i) + y*w := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [ix,tilt,sum_add_distrib]
  ring
theorem term_raw (c : Panel → ℕ) (P Q : Panel) (w y : ℕ) :
    ∑ i : Cells w y, c (raw P Q i) = w*c P + y*c Q := by
  rw [Fintype.sum_sum_type]
  simp [raw]
theorem degree_U (hp : jdeg P = d) (hq : jdeg Q ≤ B) (hy : y ≤ d) :
    degreeOf 0 (mat P Q w y).det ≤ y*B+(d-y)*w := by
  refine term_degree fun σ hs => ?_
  have hh := sum_le_sum (s := (univ : Finset (Cells w y))) fun j _ => entry_bound _ _ (hs j)
  rw [sum_add_distrib,sum_add_distrib,Equiv.sum_comp σ (fun i => jdeg (raw P Q i)),
    Equiv.sum_comp σ tilt,weight,term_raw jdeg,hp] at hh
  rw [Nat.sub_mul]
  have hm := Nat.mul_le_mul_right w hy
  rw [Nat.mul_comm w d] at hh
  have := Nat.mul_le_mul_left y hq
  omega
theorem degree_V (P Q : Panel) (w y : ℕ) : degreeOf 1 (mat P Q w y).det = 0 := by
  refine Nat.eq_zero_of_le_zero (term_degree fun σ _ => ?_)
  simp only [entry,parts_clean,sum_const_zero,le_refl]
theorem degree_Z (hp : degreeOf 3 P ≤ n) (hq : degreeOf 3 Q ≤ m) :
    degreeOf 3 (mat P Q w y).det ≤ y*m+w*n := by
  refine term_degree fun σ _ => ?_
  have hh := sum_le_sum (s := (univ : Finset (Cells w y))) fun j _ =>
    seed_bound (P := P) (Q := Q) (σ j) j
  rw [Equiv.sum_comp σ (fun i => degreeOf 3 (raw P Q i)),term_raw] at hh
  rw [Nat.add_comm]
  exact hh.trans (Nat.add_le_add (Nat.mul_le_mul_left w hp) (Nat.mul_le_mul_left y hq))
end Syl
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyReach -/
section
set_option maxHeartbeats 3200000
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
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
theorem sum_const_push {ι : Type} [Fintype ι] (hc : Fintype.card ι = sites) (n : ℕ) :
    ∑ _ : ι, n = sites*n := by
  rw [sum_const,smul_eq_mul,card_univ,hc]
theorem at_hit (ha : Function.Injective fun i => (A i).α)
    {F : Polynomial L} {z : L} (hf : F.natDegree ≤ d₀)
    (hh : target ≤ score A F z) (hx : ht Q < m*target)
    (hn : ∀ i, (A i).hit F z → (Polynomial.X - Polynomial.C (A i).α)^m ∣ sample F z Q) :
    sample F z Q = 0 := by
  by_contra h
  have hc := degree_floor ha hf h (fun i => if (A i).hit F z then m else 0) (by
    intro i
    split
    · exact hn i (by assumption)
    rw [pow_zero]; exact one_dvd _)
  rw [← sum_filter,sum_const,smul_eq_mul,mul_comm] at hc
  exact hx.not_ge ((Nat.mul_le_mul_left _ hh).trans hc)
def savings (q : I → ℕ) (d y B w m : ℕ) :=
  ∑ i, area (B-d) (w-y) (m-q i)
def budget (P : Panel) (q : I → ℕ) (d y B w m S : ℕ) :=
    (S-degreeOf 3 P)*layers (B-d) (w-y) (m*target-ht P) + (S+B)*(sites*area B w m) <
      S*layers B w (m*target) + (S-degreeOf 3 P-B)*savings q d y B w m
theorem reach (hg : GridData A f Γ) (hi : Irreducible P) (hu : jdeg P = d)
    (hv : degreeOf 1 P = y) (hy : 0 < y) (hh : Exact A P q) (hz : Solves f Γ P)
    (he : degreeOf 3 P ≤ E) (hB : d ≤ B) (hw : y ≤ w)
    (hn : 2 ≤ y*B+(d-y)*w) (hd : y*B+(d-y)*w ≤ 448)
    (hc : budget P q d y B w m S) :
    let n := y*B+(d-y)*w
    let c := y*S+w*E+n
    10000*Γ.card ≤ 10000*n + 10000*c + 89000*(n-1)*c := by
  let p : Board := ⟨d,y,B,w,fun _ => m⟩
  have hp : p.regular := ⟨hB,hw⟩
  have hfull : p.fullFee = sites*area B w m := by
    simp only [p,Board.fullFee]
    exact sum_const_push (ι := I) (by rw [IRSProfile.card_index]) (area B w m)
  unfold budget at hc
  rw [← hfull] at hc
  simp only [savings,p,Board.fullFee] at hc
  obtain ⟨Q,hQ,hnd,hq⟩ := train_flex (S := S) (h := m*target) hp hi.ne_zero hu hv hh hc
  have hne : Q ≠ 0 := fun hz => hnd (hz ▸ dvd_zero _)
  obtain ⟨h₀,h₁,hz',hx⟩ := box_caps hQ hne
  have hxy := degree1 P
  rw [hv,hu] at hxy
  refine hg.values (Subset.refl _) (Syl.det_ne hi hv hy h₁ hnd) (Syl.degree_V ..)
    (Syl.degree_U hu h₀ hxy) (Syl.degree_Z he hz'.le) hn hd ?_
  intro z h
  refine Syl.det_zero _ hy hv.le h₁ (hz _ h)
    (at_hit hg.injective (hg.degree _ h) (hg.hits _ h) hx ?_)
  intro i hh
  obtain ⟨M,hM⟩ := hq i
  have ht := (A i).contact_at hh hM
  rw [map_sub,map_mul,hz _ h,zero_mul,sub_zero] at ht
  exact ht
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyOrigin -/
section
set_option maxHeartbeats 3200000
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
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {l r j k a : ℕ} {D : Submodule L Panel}
theorem origin_step (hj : j ≤ r) (hr : r < l) (a k : ℕ) :
    origin l r j a k = origin l (r+1) j (a+1) k - origin l (r+1) (j+1) a k := by
  have h : uVar^(l-r) = uVar^(l-(r+1))*uVar := by rw [← pow_succ]; congr 1; omega
  unfold origin
  rw [h,pow_succ xVar,show r+1-j=r-j+1 by omega,
    show r+1-(j+1)=r-j by omega,pow_succ vVar,pow_succ (xVar*vVar-uVar)]
  ring
theorem origin_in (hc : ∀ l ≤ B, ∀ j ≤ min l w, ∀ a k, k < S →
      origin l (min l w) j a k ∈ D)
    (hl : l ≤ B) (hj : j ≤ r) (hr : r ≤ min l w) (hk : k < S) (a : ℕ) :
    origin l r j a k ∈ D := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le hr
  clear hr
  induction n generalizing j r a with
  | zero =>
    simp only [add_zero] at hn
    subst r
    exact hc _ hl _ hj _ _ hk
  | succ n ih =>
    have hb : r < l := by omega
    rw [origin_step hj hb]
    exact Submodule.sub_mem _ (ih (by omega : j ≤ r+1) _ (by omega))
      (ih (by omega : j+1 ≤ r+1) _ (by omega))
theorem all_in (hc : ∀ l ≤ B, ∀ j ≤ min l w, ∀ a k, k < S →
      origin l (min l w) j a k ∈ D)
    (hp : P ∈ strip B w S) : P ∈ D := by
  rw [P.as_sum]
  refine Submodule.sum_mem _ fun e he => ?_
  obtain ⟨hl,hj,hk⟩ := mem_strip.mp hp e he
  have hm := origin_in hc hl (Nat.zero_le _) (le_min (Nat.le_add_left ..) hj) hk (e 2)
  have hi : monomial e (P.coeff e) = P.coeff e • origin (e 0+e 1) (e 1) 0 (e 2) (e 3) := by
    rw [monomial4,smul_eq_C_mul,origin,pow_zero,Nat.add_sub_cancel,Nat.sub_zero]
    ring
  rw [hi]
  exact Submodule.smul_mem _ _ hm
theorem origin_rule (hu : jdeg P ≤ B) (hv : degreeOf 1 P ≤ w) (hh : xVar^m ∣ scale P)
    (hc : ∀ l ≤ B, ∀ j ≤ min l w, ∀ a k, m ≤ a+(l-min l w)+2*j →
      origin l (min l w) j a k ∈ D) : P ∈ D := by
  let S := degreeOf 3 P+1
  let F := mix (Slot.base : Local B w S m → Panel)
  let W := D ⊓ (curtain m).comap scale.toLinearMap
  have hm : P ∈ W ⊔ LinearMap.range F := by
    refine all_in ?_ (strip_of hu hv (Nat.lt_succ_self _))
    intro l hl j hj a k hk
    by_cases ha : a < spanAt w m l j
    · exact Submodule.mem_sup_right (in_mix _ (⟨l,j,a,k,hl,hj,ha,hk⟩ : Local B w S m))
    have hx : m ≤ a+(l-min l w)+2*j := by unfold spanAt at ha; omega
    apply Submodule.mem_sup_left
    refine ⟨hc _ hl _ hj _ _ hx,mem_curtain.mpr ?_⟩
    rw [AlgHom.toLinearMap_apply,scale_origin,wave]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (pow_dvd_pow _ hx) _) _) _) _
  obtain ⟨R,hR,_,⟨f,rfl⟩,he⟩ := Submodule.mem_sup.mp hm
  have hr : xVar^m ∣ scale R := mem_curtain.mp hR.2
  have hd := dvd_sub hh hr
  rw [← map_sub,← he,add_sub_cancel_left] at hd
  simp only [F,mix_apply,map_sum,map_smul,Slot.scale_base] at hd
  have hf : f = 0 := funext (Slot.out_test hd)
  rw [← he,hf,map_zero,add_zero]
  exact hR.1
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyOrders -/
section
set_option maxHeartbeats 3200000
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
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {e : Exp} {l r j k a n : ℕ}
theorem origin_weight (_hl : r ≤ l) (hd : e ∈ (origin l r j a k).support) :
    e 0 + e 2 = a+(l-r)+j := by
  let b : Fin 4 → ℕ := ![1,0,1,0]
  have h (i : Fin 4) : IsWeightedHomogeneous b (MvPolynomial.X i : Panel) (b i) :=
    isWeightedHomogeneous_X ..
  have h₀ : IsWeightedHomogeneous b (xVar*vVar-uVar) 1 :=
    ((h 2).mul (h 1)).sub (h 0)
  have ht := (((((h 2).pow a).mul ((h 3).pow k)).mul (h₀.pow j)).mul
    ((h 0).pow (l-r))).mul ((h 1).pow (r-j))
  have he := ht (mem_support_iff.mp hd)
  simp [b,exp_weight] at he
  omega
theorem origin_lower (_hl : l ≤ d) (hr : r = min l y) (hj : j ≤ r)
    (hh : m ≤ a+(l-r)+2*j) (hd : e ∈ (origin l r j a k).support) :
    m ≤ e 0+e 2+y ∧ m+e 1 ≤ e 0+2*e 2+y := by
  have hw := origin_weight (show r ≤ l by omega) hd
  have hJ := origin_wt ![1,1,0,0] l r j a k
  change jdeg _ ≤ _ at hJ
  have h₁ := (jdeg_index hd).trans hJ
  simp at h₁
  omega
theorem shift_lower (hu : jdeg P ≤ d) (hv : degreeOf 1 P ≤ y)
    (h : xVar^m ∣ scale P) (he : e ∈ P.support) :
    m ≤ e 0+e 2+y ∧ m+e 1 ≤ e 0+2*e 2+y := by
  let D := restrictSupport L {e : Exp | m ≤ e 0+e 2+y ∧ m+e 1 ≤ e 0+2*e 2+y}
  have hp : P ∈ D := by
    refine origin_rule hu hv h ?_
    intro l hl j hj a k hh
    unfold D
    rw [mem_restrictSupport_iff]
    exact fun {_} hd => origin_lower hl rfl hj hh hd
  unfold D at hp
  rw [mem_restrictSupport_iff] at hp
  exact hp he
def cost (a y m : ℕ) := max ((m+1-a)/2) (m-a-y)
theorem cost_le (hu : jdeg P ≤ d) (hv : degreeOf 1 P ≤ y)
    (h : xVar^m ∣ scale P) (he : e ∈ P.support) (ha : e 0 = a) (hy : e 1 = y) :
    cost a y m ≤ e 2 := by
  obtain ⟨h₀,h₁⟩ := shift_lower hu hv h he
  unfold cost
  omega
theorem residue_order (hu : jdeg P ≤ d) (hv : degreeOf 1 P ≤ y)
    (h : xVar^m ∣ scale P) (he : e ∈ P.support) (hz : e 2 = 0) :
    m+2*e 1 ≤ d+y ∧ m ≤ e 0+y := by
  have := shift_lower hu hv h he
  have := (jdeg_index he).trans hu
  omega
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyLead -/
section
set_option maxHeartbeats 3200000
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
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {i : Fin 4} {a : ℕ} {e : Exp}
theorem parts_at_exp (i : Fin 4) (he : e ∈ P.support) :
    ((parts i P).coeff (e i)).coeff (e.erase i) = P.coeff e := by
  conv_lhs => rw [as_sum P,map_sum,slot_sum,coeff_sum]
  rw [sum_eq_single_of_mem e he]
  · rw [parts_mono,Polynomial.coeff_C_mul_X_pow,ite_eq_left rfl,coeff_monomial,ite_eq_left rfl]
  intro t _ ht
  rw [parts_mono,Polynomial.coeff_C_mul_X_pow]
  split
  next h =>
    rw [coeff_monomial,ite_eq_right]
    intro hh
    apply ht
    ext j
    by_cases hj : j = i
    · subst j;exact h.symm
    simpa only [Finsupp.erase_ne hj] using DFunLike.congr_fun hh j
  rfl
theorem part_exists (i : Fin 4) (hn : P ≠ 0) :
    ((parts i P).coeff (degreeOf i P)) ≠ 0 := by
  obtain ⟨e,he,hw⟩ := Finset.exists_mem_eq_sup P.support (support_nonempty.mpr hn)
    (fun d => d i)
  rw [degreeOf_eq_sup,hw]
  intro h
  apply mem_support_iff.mp he
  rw [← parts_at_exp i he,h]
  rfl
theorem parts_degree_exact (i : Fin 4) (hn : P ≠ 0) :
    (parts i P).natDegree = degreeOf i P :=
  le_antisymm (parts_degree i P) (Polynomial.le_natDegree_of_ne_zero (part_exists i hn))
variable (R : Frame)
theorem parts_move_v (P : Panel) :
    parts 1 (R.move P) = (parts 1 P).map R.move.toRingHom := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [Frame.move_C,parts_free (degreeOf_C _ _),Polynomial.map_C]
           exact congrArg Polynomial.C (R.move_C c).symm
  | add P Q hP hQ => rw [map_add,map_add,map_add,Polynomial.map_add,hP,hQ]
  | mul_X P j hP =>
    rw [map_mul,map_mul,map_mul,Polynomial.map_mul,hP]
    congr 1
    fin_cases j <;> simp [parts,Frame.center,uVar,vVar,xVar,zVar]
theorem parts_move_u (P : Panel) :
    parts 0 (R.move P) = Polynomial.taylor R.center ((parts 0 P).map R.move.toRingHom) := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [Frame.move_C,parts_free (degreeOf_C _ _),Polynomial.map_C,Polynomial.taylor_C]
           exact congrArg Polynomial.C (R.move_C c).symm
  | add P Q hP hQ => rw [map_add,map_add,map_add,Polynomial.map_add,map_add,hP,hQ]
  | mul_X P j hP =>
    rw [map_mul,map_mul,map_mul,Polynomial.map_mul,Polynomial.taylor_mul,hP]
    congr 1
    fin_cases j <;> simp [parts,Frame.center,uVar,vVar,xVar,zVar]
theorem part_move_top (hn : P ≠ 0) (ha : degreeOf 0 P = a) :
    (parts 0 (R.move P)).coeff a = R.move ((parts 0 P).coeff a) := by
  have hin : Function.Injective R.move.toRingHom := Function.LeftInverse.injective R.move_back
  have hd := (Polynomial.natDegree_map_eq_of_injective hin (parts 0 P)).trans
    ((parts_degree_exact 0 hn).trans ha)
  rw [parts_move_u,← hd,Polynomial.coeff_taylor_natDegree,Polynomial.leadingCoeff,
    Polynomial.coeff_map]
  rfl
def tip₂ (a y : ℕ) (P : Panel) : Panel := (parts 0 ((parts 1 P).coeff y)).coeff a
theorem tip₂_move (hn : P ≠ 0) (hy : degreeOf 1 P = y)
    (ha : degreeOf 0 ((parts 1 P).coeff y) = a) :
    tip₂ a y (R.move P) = R.move (tip₂ a y P) := by
  have hc : (parts 1 P).coeff y ≠ 0 := hy ▸ part_exists 1 hn
  unfold tip₂
  rw [parts_move_v,Polynomial.coeff_map]
  exact part_move_top R hc ha
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyHeight -/
section
set_option maxHeartbeats 3200000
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
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a : ℕ} {e : Exp} {R : Frame}
theorem tip₂_support (he : e ∈ (tip₂ a y P).support) :
    ∃ t ∈ P.support, t 0 = a ∧ t 1 = y ∧ e 0 = 0 ∧ e 1 = 0 ∧ e 2 = t 2 ∧ e 3 = t 3 := by
  obtain ⟨b,hb,hb',rfl⟩ := parts_support he
  obtain ⟨c,hc,hc',rfl⟩ := parts_support hb
  exact ⟨c,hc,by simpa using hb',hc',by simp⟩
theorem tip₂_fixed (a y : ℕ) (P : Panel) : jdeg (tip₂ a y P) = 0 := by
  apply Nat.eq_zero_of_le_zero;apply jdeg_le.mpr
  intro e he
  obtain ⟨_,_,_,_,h₀,h₁,_⟩ := tip₂_support he
  rw [h₀,h₁]
theorem tip₂_height (a y : ℕ) (P : Panel) :
    ht (tip₂ a y P) ≤ ht P-d₀*(a+y) := by
  apply ht_le.mpr
  intro e he
  obtain ⟨t,ht',h₀,h₁,hh₀,hh₁,hh₂,_⟩ := tip₂_support he
  have h := height_index ht'
  simp only [grade,h₀,h₁] at h
  simp only [grade,hh₀,hh₁,hh₂,add_zero,mul_zero,zero_add]
  omega
theorem tip₂_dvd (hn : P ≠ 0) (hy : degreeOf 1 P = y)
    (ha : degreeOf 0 ((parts 1 P).coeff y) = a) (hh : xVar^m ∣ R.shift P) :
    xVar^(cost a y m) ∣ R.shift (tip₂ a y P) := by
  rw [R.shift_scale] at hh ⊢
  rw [← tip₂_move R hn hy ha]
  have hd : xVar^(cost a y m) ∣ tip₂ a y (R.move P) := by
    apply divide_iff.mpr
    intro e he
    obtain ⟨t,ht',h₀,h₁,_,_,h₂,_⟩ := tip₂_support he
    rw [h₂]
    exact cost_le (R.move_jdeg P) ((R.move_slope P).trans hy.le) hh ht' h₀ h₁
  simpa only [map_pow,scale_x] using map_dvd scale hd
theorem total_cost (hg : GridData A f Γ) (hh : Exact A P q)
    (hn : P ≠ 0) (hy : degreeOf 1 P = y) (he : degreeOf 3 P ≤ E)
    (hs : 10*E+30 < Γ.card) :
    ∃ a : ℕ, a+y ≤ jdeg P ∧ ∑ i, cost a y (q i) ≤ ht P-d₀*(a+y) := by
  let a := degreeOf 0 ((parts 1 P).coeff y)
  have hc : (parts 1 P).coeff y ≠ 0 := hy ▸ part_exists 1 hn
  have hne := part_exists 0 hc
  change tip₂ a y P ≠ 0 at hne
  have hfix := tip₂_fixed a y P
  refine ⟨a,?_,?_⟩
  · obtain ⟨e,he'⟩ := support_nonempty.mpr hne
    obtain ⟨t,ht',h₀,h₁,_⟩ := tip₂_support he'
    simpa only [h₀,h₁] using jdeg_index ht'
  have he' : degreeOf 3 (tip₂ a y P) ≤ E :=
    (parts_other _ _ _ _).trans ((parts_other _ _ _ _).trans he)
  by_cases hv : Solves f Γ (tip₂ a y P)
  · have hi := hg.values (Subset.refl _) hne
      (Nat.eq_zero_of_le_zero ((degree1 _).trans hfix.le))
      ((degree0 _).trans (hfix.le.trans (show 0 ≤ 2 by decide))) he' (by decide) (by decide) hv
    omega
  unfold Solves at hv
  push Not at hv
  obtain ⟨z,hz,hv⟩ := hv
  refine le_trans ?_ (tip₂_height a y P)
  apply degree_floor hg.injective (hg.degree z hz) hv
  intro i
  exact (A i).contact_fixed (tip₂_dvd hn hy rfl (hh.vanish i)) hfix
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyResidual -/
section
set_option maxHeartbeats 3200000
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
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {e : Exp} {R : Frame} {n : ℕ}
theorem base_nonempty (A : Frame) (hi : Irreducible P) (hv : 0 < degreeOf 1 P) :
    ∃ d ∈ (A.move P).support, d 2 = 0 := by
  by_contra! hn
  have hh : xVar ^ 1 ∣ A.move P := divide_iff.mpr fun d hd => Nat.pos_of_ne_zero (hn d hd)
  rw [pow_one] at hh
  have hc := map_dvd A.reverse.move hh
  rw [A.move_back] at hc
  rcases hi.dvd_iff.mp hc with hu|hu
  · have hx := hu.map A.move
    have he : A.move (A.reverse.move xVar) = xVar := by
      simpa only [Frame.reverse_reverse] using A.reverse.move_back xVar
    rw [he] at hx
    exact (prime_X (i := (2 : Fin 4))).not_isUnit hx
  · have hz := (deg_dvd 1 hu.dvd (A.reverse.move_nonzero (X_ne_zero 2))).trans
      (A.reverse.move_slope xVar)
    rw [xVar] at hz
    simp [degreeOf_X] at hz
    omega
theorem order_bound (R : Frame) (hi : Irreducible P) (hu : jdeg P ≤ d)
    (hv : 0 < degreeOf 1 P) : ¬xVar^(d+degreeOf 1 P+1) ∣ R.shift P := by
  intro hh
  rw [R.shift_scale] at hh
  obtain ⟨e,he,hz⟩ := base_nonempty R hi hv
  have h := residue_order ((R.move_jdeg P).trans hu) (R.move_slope P) hh he hz
  omega
theorem exact_profile (A : I → Frame) (hi : Irreducible P) (hu : jdeg P ≤ d)
    (hv : 0 < degreeOf 1 P) : ∃ q, (∀ i, q i ≤ d + degreeOf 1 P) ∧ Exact A P q := by
  have hh (i : I) : ∃ n, ¬xVar^(n+1) ∣ (A i).shift P := ⟨d+degreeOf 1 P,order_bound (A i) hi hu hv⟩
  refine ⟨fun i => Nat.find (hh i),fun i => Nat.find_min' (hh i) (order_bound (A i) hi hu hv),?_,
    fun i => Nat.find_spec (hh i)⟩
  intro i
  cases he : Nat.find (hh i) with
  | zero => rw [pow_zero]; exact one_dvd _
  | succ n => exact not_not.mp (Nat.find_min (hh i) (show n < Nat.find (hh i) by omega))
theorem base_ne_zero (R : Frame) (hi : Irreducible P) (hv : 0 < degreeOf 1 P) :
    (parts 2 (R.move P)).coeff 0 ≠ 0 := by
  obtain ⟨e,he,hz⟩ := base_nonempty R hi hv
  intro h
  apply mem_support_iff.mp he
  rw [← parts_at_exp 2 he,hz,h]
  rfl
theorem residue_shape (h : m+2 > d+y) (hu : jdeg P ≤ d) (hv : degreeOf 1 P ≤ y)
    (hh : xVar^m ∣ scale P) (he : e ∈ ((parts 2 P).coeff 0).support) :
    m-y ≤ e 0 ∧ e 0 ≤ d ∧ e 1 = 0 := by
  obtain ⟨t,ht,hx,rfl⟩ := parts_support he
  have hq := residue_order hu hv hh ht hx
  have hu' := (jdeg_index ht).trans hu
  simp
  omega
theorem divide_u (h : ∀ e ∈ P.support, n ≤ e 0) : uVar^n ∣ P := by
  rw [P.as_sum]
  refine Finset.dvd_sum fun d hd => ?_
  rw [monomial4]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (pow_dvd_pow _ (h d hd)) _) _) _) _
theorem x_dvd_rest (P : Panel) : xVar ∣ P - (parts 2 P).coeff 0 := by
  have hh : Polynomial.X ∣ parts 2 P - Polynomial.C ((parts 2 P).coeff 0) := by
    rw [Polynomial.X_dvd_iff,Polynomial.coeff_sub,Polynomial.coeff_C_zero,sub_self]
  have hd := map_dvd (Polynomial.evalRingHom xVar) hh
  rw [map_sub,Polynomial.coe_evalRingHom,Polynomial.eval_X,Polynomial.eval_C] at hd
  rw [xVar,parts_at] at hd
  exact hd
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyChip -/
section
set_option maxHeartbeats 3200000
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
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
open Germ
variable {e : Exp} {R : Frame} {n k l v r h : ℕ} {F : Polynomial L} {z : L}
theorem at_zero (R : Frame) (F : Polynomial L) (z : L) :
    Polynomial.X ∣ delta R F z ↔ R.hit F z := by
  rw [Polynomial.X_dvd_iff,delta,Polynomial.coeff_sub,Polynomial.taylor_coeff_zero,
    Polynomial.coeff_C_zero,sub_eq_zero,Frame.hit]
theorem at_miss (hs : sample F z P = 0) (hm : ¬ R.hit F z)
    (he : (parts 2 (R.move P)).coeff 0 = uVar^n*Q) :
    Polynomial.X ∣ sample (delta R F z) z Q := by
  have h := map_dvd (sample (delta R F z) z) (x_dvd_rest (R.move P))
  rw [map_sub,moved,hs,map_zero,zero_sub,he,map_mul,map_pow] at h
  rw [show sample (delta R F z) z xVar = Polynomial.X from insert_X ..,
    show sample (delta R F z) z uVar = delta R F z from insert_U ..] at h
  rw [dvd_neg] at h
  rcases Polynomial.prime_X.dvd_or_dvd h with hc|hc
  · exact (hm ((at_zero ..).mp (Polynomial.prime_X.dvd_of_dvd_pow hc))).elim
  exact hc
structure Chip (F : K → Polynomial L) (Γ : Finset K) (R : Frame) (E r : ℕ) where
  W : Panel
  nonzero : W ≠ 0
  valCap : degreeOf 0 W ≤ 2-r
  freeV : degreeOf 1 W = 0
  freeX : degreeOf 2 W = 0
  seed : degreeOf 3 W ≤ E
  miss : ∀ z ∈ Γ, 0 < r → ¬ R.hit (F z) (label z) →
    Polynomial.X ∣ sample (delta R (F z) (label z)) (label z) W
def rho (d y m : ℕ) := m+2-(d+y)
theorem make_chip (hi : Irreducible P) (hu : jdeg P ≤ d)
    (hv : degreeOf 1 P = y) (hy : 0 < y) (he : degreeOf 3 P+d ≤ E)
    (hz : Solves f Γ P) (hh : xVar^m ∣ R.shift P) :
    Nonempty (Chip f Γ R E (rho d y m)) := by
  by_cases ha : m+2 ≤ d+y
  · refine ⟨1,one_ne_zero,?_,?_,?_,?_,?_⟩
    · simp
    · simp
    · simp
    · simp
    intro z hz hs
    unfold rho at hs
    omega
  rw [R.shift_scale] at hh
  let U := (parts 2 (R.move P)).coeff 0
  have hs (e : Exp) (he : e ∈ U.support) : m-y ≤ e 0 ∧ e 0 ≤ d ∧ e 1 = 0 :=
    residue_shape (by omega) ((R.move_jdeg P).trans hu) ((R.move_slope P).trans hv.le) hh he
  obtain ⟨Q,hQ⟩ := divide_u (P := U) (n := m-y) (fun e he => (hs e he).1)
  have hn : U ≠ 0 := base_ne_zero R hi (by omega)
  have hq : Q ≠ 0 := right_ne_zero_of_mul (hQ ▸ hn : uVar^(m-y)*Q ≠ 0)
  have hbound (i : Fin 4) := deg_dvd i (show Q ∣ U from hQ ▸ dvd_mul_left _ _) hn
  refine ⟨Q,hq,?_,?_,?_,?_,?_⟩
  · have hud : degreeOf 0 U ≤ d := degreeOf_le_iff.mpr fun e he => (hs e he).2.1
    rw [hQ,degreeOf_mul_eq (pow_ne_zero _ (X_ne_zero _)) hq,degreeOf_X_self_pow] at hud
    unfold rho
    omega
  · apply Nat.eq_zero_of_le_zero
    exact (hbound _).trans (degreeOf_le_iff.mpr fun e he => (hs e he).2.2.le)
  · exact Nat.eq_zero_of_le_zero ((hbound _).trans (parts_clean 2 _ _).le)
  · exact (hbound _).trans ((parts_other _ _ _ _).trans ((R.move_seed P).trans (by omega)))
  intro z hz' _ hm
  exact at_miss (hz z hz') hm hQ
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyTile -/
section
set_option maxHeartbeats 3200000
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
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
open Germ
variable {e : Exp} {R : Frame} {n k l v r h : ℕ} {F : Polynomial L} {z : L}
open Module
variable {C : Chip f Γ R E r}
abbrev tile (u S : ℕ) := Congruence.plane u 1 S 1
theorem tile_rank (u S : ℕ) : finrank L (tile u S) = S*u := by
  rw [Congruence.plane_rank,one_mul,mul_one]
theorem tile_row (R : Frame) (k : ℕ) (hp : P ∈ box B 0 S h) :
    (parts 2 (R.move P)).coeff k ∈ tile (B+1) (S+B) := by
  apply Congruence.shelf_mem.mpr
  intro e he
  obtain ⟨t,ht,_,rfl⟩ := parts_support he
  obtain ⟨hu,hv,hz⟩ := mem_strip.mp (R.move_strip (box_strip hp)) t ht
  simp
  omega
theorem tile_cap (hp : P ∈ tile u S) (hn : P ≠ 0) :
    degreeOf 0 P < u ∧ degreeOf 1 P = 0 ∧ degreeOf 2 P = 0 ∧ degreeOf 3 P < S := by
  obtain ⟨e,he⟩ := support_nonempty.mpr hn
  have hs := Congruence.shelf_mem.mp hp
  obtain ⟨hu,_,_,hz⟩ := hs e he
  refine ⟨(degreeOf_lt_iff (Nat.zero_lt_of_lt hu)).mpr (fun e he => (hs e he).1),
    Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr ?_),
    Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr ?_),
    (degreeOf_lt_iff (Nat.zero_lt_of_lt hz)).mpr (fun e he => (hs e he).2.2.2)⟩
  · exact fun e he => Nat.le_of_lt_succ (hs e he).2.1
  exact fun e he => Nat.le_of_lt_succ (hs e he).2.2.1
theorem tile_mem (hu : degreeOf 0 P < u) (hv : degreeOf 1 P ≤ 0)
    (hx : degreeOf 2 P ≤ 0) (hz : degreeOf 3 P < S) : P ∈ tile u S := by
  apply Congruence.shelf_mem.mpr
  intro e he
  exact ⟨(monomial_le_degreeOf 0 he).trans_lt hu,
    Nat.lt_succ_of_le ((monomial_le_degreeOf 1 he).trans hv),
    Nat.lt_succ_of_le ((monomial_le_degreeOf 2 he).trans hx),
    (monomial_le_degreeOf 3 he).trans_lt hz⟩
def Chip.piece (C : Chip f Γ R E r) (l k : ℕ) := uVar^l * C.W^k
theorem Chip.piece_ne (C : Chip f Γ R E r) (l k : ℕ) : C.piece l k ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (X_ne_zero _)) (pow_ne_zero _ C.nonzero)
abbrev room (r E B S l k : ℕ) := tile (B+1-(l+k*(2-r))) (S-k*E)
theorem room_fit (C : Chip f Γ R E r) (hp : P ∈ room r E B S l k) :
    C.piece l k * P ∈ tile (B+1) (S+B) := by
  by_cases hn : P = 0
  · rw [hn,mul_zero]; exact Submodule.zero_mem _
  obtain ⟨hu,hv,hx,hz⟩ := tile_cap hp hn
  have ht (i : Fin 4) : degreeOf i (C.piece l k * P) ≤
      l*degreeOf i uVar+k*degreeOf i C.W+degreeOf i P :=
    (degreeOf_mul_le ..).trans (Nat.add_le_add_right
      ((degreeOf_mul_le ..).trans (Nat.add_le_add (degreeOf_pow_le ..) (degreeOf_pow_le ..))) _)
  apply tile_mem
  · refine (ht 0).trans_lt ?_
    rw [uVar,degreeOf_X_self,mul_one]
    have := Nat.mul_le_mul_left k C.valCap
    omega
  · refine (ht 1).trans ?_
    simp [C.freeV,hv,uVar,degreeOf_X]
  · refine (ht 2).trans ?_
    simp [C.freeX,hx,uVar,degreeOf_X]
  · refine (ht 3).trans_lt ?_
    simp [uVar,degreeOf_X]
    have := Nat.mul_le_mul_left k C.seed
    omega
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyPort -/
section
set_option maxHeartbeats 3200000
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
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
open Germ
variable {e : Exp} {R : Frame} {n k l v r h : ℕ} {F : Polynomial L} {z : L}
open Module
variable {C : Chip f Γ R E r}
def row (R : Frame) (j : ℕ) : Panel →ₗ[L] Panel where
  toFun P := (parts 2 (R.move P)).coeff j
  map_add' P Q := by rw [map_add,map_add,Polynomial.coeff_add]
  map_smul' a P := by rw [map_smul,map_smul,AddMonoidAlgebra.coeff_smul_apply,RingHom.id_apply]
def rowMap (R : Frame) (B S h j : ℕ) :
    box B 0 S h →ₗ[L] tile (B+1) (S+B) :=
  ((row R j).comp (box B 0 S h).subtype).codRestrict _ (fun Q => tile_row R j Q.property)
namespace Chip
variable (C : Chip f Γ R E r)
def multiples (B S l k : ℕ) :
    room r E B S l k →ₗ[L] tile (B+1) (S+B) :=
  ((LinearMap.mulLeft L (C.piece l k)).comp (room r E B S l k).subtype).codRestrict _
    (fun P => room_fit C P.property)
theorem multiples_inj (B S l k : ℕ) : Function.Injective (C.multiples B S l k) := by
  intro x y he
  exact Subtype.ext (mul_left_cancel₀ (C.piece_ne l k) (congrArg Subtype.val he))
abbrev Port (B S l k : ℕ) := tile (B+1) (S+B) ⧸ LinearMap.range (C.multiples B S l k)
def test (B S l k h j : ℕ) : box B 0 S h →ₗ[L] C.Port B S l k :=
  (LinearMap.range (C.multiples B S l k)).mkQ.comp (rowMap R B S h j)
theorem test_zero {j : ℕ} {x : box B 0 S h} (hx : C.test B S l k h j x = 0) :
    C.piece l k ∣ (parts 2 (R.move x.val)).coeff j := by
  change (LinearMap.range (C.multiples B S l k)).mkQ (rowMap R B S h j x) = 0 at hx
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at hx
  obtain ⟨y,hy⟩ := hx
  exact ⟨y.val,congrArg Subtype.val hy.symm⟩
def fee (r E B S l k : ℕ) := (S+B)*(B+1) - (S-k*E)*(B+1-(l+k*(2-r)))
theorem port_rank (B S l k : ℕ) :
    finrank L (C.Port B S l k) = fee r E B S l k := by
  have hc := Submodule.finrank_quotient_add_finrank (LinearMap.range (C.multiples B S l k))
  rw [LinearMap.finrank_range_of_inj (C.multiples_inj B S l k),tile_rank (B+1) (S+B),
    tile_rank (B+1-(l+k*(2-r))) (S-k*E)] at hc
  unfold fee
  rw [← hc,Nat.add_sub_cancel]
abbrev Site (B S m v : ℕ) := ∀ j : Fin (m+v*r), C.Port B S (m+v*r-j.val) (v*r-j.val)
def siteMap (B S m v h : ℕ) : box B 0 S h →ₗ[L] C.Site B S m v :=
  LinearMap.pi fun j => C.test B S (m+v*r-j.val) (v*r-j.val) h j.val
def siteFee (r E B S m v : ℕ) :=
  ∑ j ∈ range (m+v*r), fee r E B S (m+v*r-j) (v*r-j)
theorem site_rank (B S m v : ℕ) :
    finrank L (C.Site B S m v) = siteFee r E B S m v := by
  unfold Site siteFee
  let _ : ∀ j : Fin (m+v*r), Module.Free L (C.Port B S (m+v*r-j.val) (v*r-j.val)) :=
    fun _ => inferInstance
  rw [finrank_pi_fintype,← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl (fun j _ => C.port_rank ..)
end Chip
end Tiny
end Pressure
end Quartz72
end
end
end

section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzTinyContact -/
section
set_option maxHeartbeats 3200000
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
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
open Germ
variable {e : Exp} {R : Frame} {n k l v r h : ℕ} {F : Polynomial L} {z : L}
open Module
variable {C : Chip f Γ R E r}
theorem slot_order (P : Panel) (F : Polynomial L) (z : L) (n : ℕ)
    (hh : ∀ j < n, Polynomial.X^(n-j) ∣ sample F z ((parts 2 P).coeff j)) :
    Polynomial.X^n ∣ sample F z P := by
  conv_rhs => rw [← parts_at 2 P,Polynomial.eval_eq_sum_range' (Nat.lt_succ_self _),map_sum]
  refine Finset.dvd_sum fun j _ => ?_
  rw [map_mul,map_pow]
  have hX : sample F z (MvPolynomial.X 2) = Polynomial.X := insert_X ..
  rw [hX]
  by_cases hj : j < n
  · have hd := mul_dvd_mul (hh j hj) (dvd_refl (Polynomial.X^j))
    rw [← pow_add,Nat.sub_add_cancel hj.le] at hd
    exact hd
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
theorem Chip.order (C : Chip f Γ R E r) {x : box B 0 S h} (y : K) (hy : y ∈ Γ)
    (hx : C.siteMap B S m v h x = 0) :
    (Polynomial.X - Polynomial.C R.α)^((if R.hit (f y) (label y) then m else 0)+v*r) ∣
      sample (f y) (label y) x.val := by
  apply Sheet.remove_taylor
  rw [← moved]
  apply slot_order
  intro j hj
  have hj' : j < m+v*r := by split at hj <;> omega
  have hd := C.test_zero (l := m+v*r-j) (k := v*r-j) (x := x) (j := j)
    (congrFun hx ⟨j,hj'⟩)
  have hs := map_dvd (sample (delta R (f y) (label y)) (label y)) hd
  rw [piece,map_mul,map_pow,map_pow,show sample (delta R (f y) (label y)) (label y)
    uVar = delta R (f y) (label y) from insert_U ..] at hs
  split
  next hh =>
    exact dvd_trans (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd ((at_zero ..).mpr hh) _) _) hs
  next hh =>
    rw [zero_add]
    have hr : 0 < r := by
      by_contra! hn
      simp [Nat.eq_zero_of_le_zero hn,hh] at hj
    exact dvd_trans (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (C.miss y hy hr hh) _) _) hs
variable {D : I → ℕ}
abbrev SiteTable (T : ∀ i, Chip f Γ (A i) E (D i)) (B S m v : ℕ) :=
  ∀ i, (T i).Site B S m v
def report (T : ∀ i, Chip f Γ (A i) E (D i)) (B S m v h : ℕ) :
    box B 0 S h →ₗ[L] SiteTable T B S m v :=
  LinearMap.pi fun i => (T i).siteMap B S m v h
set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 180000
instance Chip.site_free (C : Chip f Γ R E r) (B S m v : ℕ) : Module.Free L (C.Site B S m v) := by
  let _ : ∀ j : Fin (m+v*r), Module.Free L (C.Port B S (m+v*r-j.val) (v*r-j.val)) :=
    fun _ => inferInstance
  unfold Site
  infer_instance
instance Chip.site_finite (C : Chip f Γ R E r) (B S m v : ℕ) : Module.Finite L (C.Site B S m v) := by
  let _ : ∀ j : Fin (m+v*r), Module.Finite L (C.Port B S (m+v*r-j.val) (v*r-j.val)) :=
    fun _ => inferInstance
  unfold Site
  infer_instance
theorem table_rank (T : ∀ i, Chip f Γ (A i) E (D i)) (B S m v : ℕ) :
    finrank L (SiteTable T B S m v) = ∑ i, Chip.siteFee (D i) E B S m v := by
  let _ : ∀ i : I, Module.Free L ((T i).Site B S m v) := fun _ => inferInstance
  rw [finrank_pi_fintype]
  exact sum_congr rfl (fun i _ => (T i).site_rank ..)
theorem table_solves (T : ∀ i, Chip f Γ (A i) E (D i)) (hg : GridData A f Γ)
    {x : box B 0 S h} (hn : x.val ≠ 0) (hx : report T B S m v h x = 0)
    (hh : h ≤ m*target + v*∑ i, D i) : Solves f Γ x.val := by
  intro y hy
  by_contra hs
  have hz i := (T i).order (m:=m) (v:=v) y hy (x:=x) (congrFun hx i)
  have hd := degree_floor hg.injective (hg.degree y hy) hs _ hz
  rw [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_comm,← mul_sum] at hd
  exact (box_caps x.property hn).2.2.2.not_ge
    ((hh.trans (Nat.add_le_add_right (Nat.mul_le_mul_left m (hg.hits y hy)) _)).trans hd)
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyPrice -/
section
set_option maxHeartbeats 3200000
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
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
open Germ
variable {e : Exp} {R : Frame} {n k l v r h : ℕ} {F : Polynomial L} {z : L}
open Module
variable {C : Chip f Γ R E r}
variable {s a b c : ℕ} {D : I → ℕ}
/- Measure the interpolation width in units of ceil(E/2). The bound
E ≤ 2*W allows the same site calculation at a half-integral multiple
of the seed degree. The rounding cost is charged in residual_price. -/
def pureFee (r s B l k : ℕ) :=
  s*(B+1) - (s-2*k)*(B+1-(l+k*(2-r)))
def pureSite (r s B m v : ℕ) :=
  ∑ j ∈ range (m+v*r), pureFee r s B (m+v*r-j) (v*r-j)
theorem fee_scale (r s B l k E W : ℕ) (hw : E ≤ 2*W) :
    Chip.fee r E B (s*W) l k ≤ pureFee r s B l k*W+B*(B+1) := by
  have h : k*E ≤ 2*k*W := by
    rw [mul_comm 2 k,mul_assoc]
    exact Nat.mul_le_mul_left _ hw
  have hh := Nat.mul_le_mul_right (B+1-(l+k*(2-r))) (Nat.sub_le_sub_left h (s*W))
  rw [← Nat.sub_mul] at hh
  unfold Chip.fee pureFee
  rw [add_mul,Nat.sub_mul (s*(B+1)),mul_right_comm s W]
  rw [mul_right_comm (s-2*k) W] at hh
  omega
theorem site_scale (hr : r ≤ 2) (hs : pureSite r s B m v ≤ a+b*r) (E W : ℕ) (hw : E ≤ 2*W) :
    Chip.siteFee r E B (s*W) m v ≤ (a+b*r)*W+(m+2*v)*(B*(B+1)) := by
  unfold Chip.siteFee
  refine (sum_le_sum (s:=range (m+v*r)) (fun j _ => fee_scale r s B (m+v*r-j) (v*r-j) E W hw)).trans ?_
  rw [sum_add_distrib,← sum_mul,sum_const,smul_eq_mul,card_range]
  have := Nat.mul_le_mul_left v hr
  exact Nat.add_le_add (Nat.mul_le_mul_right _ hs) (Nat.mul_le_mul_right _ (by omega))
theorem site_total (hD : ∀ i, D i ≤ 2)
    (hs : ∀ r ≤ 2, pureSite r s B m v ≤ a+b*r) (E W : ℕ) (hw : E ≤ 2*W) :
    ∑ i, Chip.siteFee (D i) E B (s*W) m v ≤
      (sites*a+b*∑ i,D i)*W + sites*((m+2*v)*(B*(B+1))) := by
  refine (sum_le_sum (s:=univ) (fun i _ => site_scale (hD i) (hs _ (hD i)) E W hw)).trans ?_
  have hi : Fintype.card I = sites := by rw [IRSProfile.card_index]
  rw [sum_add_distrib,← sum_mul,sum_add_distrib,sum_const_push hi,sum_const_push hi,← mul_sum]
theorem residual_room (hf : 1000000 ≤ E)
    (ht : (sites*a+b*c) + 1 ≤ s*(cols B 0*(m*target+v*c)-d₀*weights B 0))
    (he : sites*((m+2*v)*(B*(B+1))) < 1000000*n)
    (hh : (sites*a+b*c)+n ≤ s*(cols B 0*(m*target+v*c)-d₀*weights B 0))
    (hz : b ≤ s*cols B 0*v)
    (hd : c ≤ l) :
    (sites*a+b*l)*E+sites*((m+2*v)*(B*(B+1))) <
      s*E*layers B 0 (m*target+v*l) := by
  have h₀ : sites*((m+2*v)*(B*(B+1))) < n*E :=
    he.trans_le (by rw [mul_comm n]; exact Nat.mul_le_mul_right _ hf)
  have h₁ : d₀*weights B 0 ≤ cols B 0*(m*target+v*c) := by
    by_contra! he
    rw [Nat.sub_eq_zero_of_le he.le,mul_zero] at ht
    omega
  rw [Nat.mul_sub,Nat.le_sub_iff_add_le (Nat.mul_le_mul_left _ h₁)] at hh
  have h₂ := Nat.mul_le_mul_right (l-c) hz
  have h₃ := Nat.mul_le_mul_left s (Miss.layer_floor B 0 (m*target+v*l))
  rw [Nat.mul_sub,Nat.mul_sub] at h₂
  have h₄ : sites*a+b*l+n ≤ s*layers B 0 (m*target+v*l) := by
    rw [mul_add (cols B 0),mul_add s] at hh h₃
    rw [← mul_assoc (cols B 0) v,← mul_assoc s _ c,← mul_assoc s _ v] at hh
    rw [mul_add s,← mul_assoc (cols B 0) v,← mul_assoc s _ l,← mul_assoc s _ v] at h₃
    have hd' := Nat.mul_le_mul_left (s*cols B 0*v) hd
    omega
  rw [mul_right_comm s E]
  refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_right _ h₄)
  rw [add_mul _ n]
  exact Nat.add_lt_add_left h₀ _
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyReg -/
section
set_option maxHeartbeats 3200000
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
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
open Germ
variable {e : Exp} {R : Frame} {n k l v r h : ℕ} {F : Polynomial L} {z : L}
open Module
variable {C : Chip f Γ R E r}
variable {s a b c : ℕ} {D : I → ℕ}
instance table_finite (T : ∀ i, Chip f Γ (A i) E (D i)) (B S m v : ℕ) :
    Module.Finite L (SiteTable T B S m v) := by
  unfold SiteTable
  infer_instance
theorem choices {M : Type} [AddCommMonoid M] [Module L M] [Module.Finite L M]
    (F : box B 0 S h →ₗ[L] M) (hc : finrank L M < finrank L (box B 0 S h)) :
    ∃ x : box B 0 S h, x.val ≠ 0 ∧ F x = 0 := by
  let _ : AddCommGroup M := Module.addCommMonoidToAddCommGroup L
  obtain ⟨x,hx,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := F) hc)
  exact ⟨x,fun he => hn (Subtype.ext he),hx⟩
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 300000
theorem table_choose (T : ∀ i, Chip f Γ (A i) E (D i))
    (hc : (∑ i, Chip.siteFee (D i) E B S m v) < S*layers B 0 h) :
    ∃ x : box B 0 S h, x.val ≠ 0 ∧ report T B S m v h x = 0 := by
  exact @choices B S h (SiteTable T B S m v) inferInstance _
    (table_finite T B S m v) (report T B S m v h)
    ((table_rank T B S m v).trans_lt (hc.trans_eq (box_rank B 0 S h).symm))
theorem residual_test (T : ∀ i, Chip f Γ (A i) E (D i)) (hg : GridData A f Γ)
    (hB : 2 ≤ B) (hd : B ≤ 448)
    (hh : h ≤ m*target+v*∑ i, D i)
    (hc : (∑ i, Chip.siteFee (D i) E B S m v) < S*layers B 0 h) :
    10000*Γ.card ≤ 10000*B + 10000*(S+B) + 89000*(B-1)*(S+B) := by
  obtain ⟨x,hne,hx⟩ := table_choose T hc
  obtain ⟨hu,hv,he,_⟩ := box_caps x.property hne
  exact hg.values (Subset.refl _) hne (Nat.eq_zero_of_le_zero hv) ((degree0 _).trans hu)
    he.le hB hd (table_solves (x := x) (m := m) (v := v) T hg hne hx hh)
theorem residual_price (T : ∀ i, Chip f Γ (A i) E (D i)) (hg : GridData A f Γ)
    (hD : ∀ i, D i ≤ 2) (hf : 2000000 ≤ E) (hB : 2 ≤ B) (hd : B ≤ 448)
    (hs : ∀ r ≤ 2, pureSite r s B m v ≤ a+b*r)
    (ht : (sites*a+b*c) + 1 ≤ s*(cols B 0*(m*target+v*c)-d₀*weights B 0))
    (he : sites*((m+2*v)*(B*(B+1))) < 1000000*n)
    (hh : (sites*a+b*c)+n ≤ s*(cols B 0*(m*target+v*c)-d₀*weights B 0))
    (hz : b ≤ s*cols B 0*v)
    (hc : c ≤ ∑ i, D i) :
    10000*Γ.card ≤ 10000*B + 10000*(s*((E+1)/2)+B) + 89000*(B-1)*(s*((E+1)/2)+B) :=
  residual_test T hg hB hd le_rfl ((site_total hD hs E ((E+1)/2) (by omega)).trans_lt
    (residual_room (by omega : 1000000 ≤ (E+1)/2) ht he hh hz hc))
theorem pure_31 (T : ∀ i, Chip f Γ (A i) E (D i)) (hg : GridData A f Γ)
    (hD : ∀ i, D i ≤ 2) (hf : 2000000 ≤ E) (hc : 175094 ≤ ∑ i, D i) :
    Γ.card ≤ 14356*E := by
  have hs : ∀ r ≤ 2, pureSite r 107 31 17 7 ≤ 16371+19005*r := by
    intro r hr
    interval_cases r <;> decide +kernel
  have ht := residual_price (n := 8062) T hg hD hf (by decide) (by decide) hs
    (by decide +kernel) (by decide) (by decide +kernel) (by decide) hc
  omega
theorem pure_109 (T : ∀ i, Chip f Γ (A i) E (D i)) (hg : GridData A f Γ)
    (hD : ∀ i, D i ≤ 2) (hf : 2000000 ≤ E) (hc : 150770 ≤ ∑ i, D i) :
    Γ.card ≤ 398470*E := by
  have hs : ∀ r ≤ 2, pureSite r 828 109 61 24 ≤ 1565748+1718792*r := by
    intro r hr
    interval_cases r <;> decide +kernel
  have ht := residual_price (n := 342599) T hg hD hf (by decide) (by decide) hs
    (by decide +kernel) (by decide) (by decide +kernel) (by decide) hc
  omega
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyLine -/
section
set_option maxHeartbeats 3200000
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
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z h k c e n lo hi : ℕ}
theorem trunc_line (h : ℕ) (hh : (a+b)*x = a*lo + b*hi) :
    (a+b)*(h-x) ≤ a*(h-lo)+b*(h-hi) := by
  rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_sub,hh,add_mul]
  omega
theorem layers_line (B w h k : ℕ) (hh : (a+b)*x = a*lo + b*hi) :
    (a+b)*layers B w (h-(k+x)) ≤ a*layers B w (h-(k+lo)) + b*layers B w (h-(k+hi)) := by
  unfold layers
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm (a+b),mul_left_comm a,mul_left_comm b,← mul_add,
    show h-(k+x)-d₀*i = h-k-d₀*i-x by omega,
    show h-(k+lo)-d₀*i = h-k-d₀*i-lo by omega,
    show h-(k+hi)-d₀*i = h-k-d₀*i-hi by omega]
  exact Nat.mul_le_mul_left _ (trunc_line _ hh)
theorem line_lift (B w h k : ℕ) (hlo : lo ≤ x) (hhi : x ≤ hi)
    (h₀ : a*lo + b*layers B w (h-(k+lo)) + c ≤ z)
    (h₁ : a*hi + b*layers B w (h-(k+hi)) + c ≤ z) :
    a*x + b*layers B w (h-(k+x)) + c ≤ z := by
  by_cases he : lo = hi
  · rwa [show x = lo by omega]
  let u := hi-x
  let v := x-lo
  have hv : 0 < u+v := by unfold u v;omega
  have hm : (u+v)*x = u*lo+v*hi := by
    conv_rhs => rw [show hi = x+u by unfold u;omega, mul_add v,← add_assoc,
      mul_comm v u, add_right_comm (u*lo),← mul_add, show lo+v = x by unfold v;omega]
    rw [add_mul]
  have hf := layers_line B w h k hm
  obtain hh := Nat.add_le_add (Nat.mul_le_mul_left u h₀) (Nat.mul_le_mul_left v h₁)
  apply Nat.le_of_mul_le_mul_left _ hv
  refine le_trans ?_ ((add_mul u v z).symm ▸ hh : _ ≤ (u+v)*z)
  rw [mul_add (u+v),mul_add (u+v),mul_left_comm (u+v) a,hm,mul_left_comm (u+v) b]
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left b hf) _) _) ?_
  exact le_of_eq (by ring)
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyBlend -/
section
set_option maxHeartbeats 3200000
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
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z h k c e n lo hi : ℕ}
theorem mix_width (he : e ≤ E) (hs : 1 ≤ k) (hE : 2000000 ≤ E)
    (hl : (k-1)*a+k*b+c ≤ k*d+(k-1)*y)
    (hh : k*a+k*b+c ≤ k*d+k*y)
    (hc : B*(b+y) < c*2000000) :
    (k*E-e)*a+(k*E+B)*b < k*E*d+(k*E-e-B)*y := by
  have hm := Nat.add_le_add (Nat.mul_le_mul_left e hl) (Nat.mul_le_mul_left (E-e) hh)
  have hm' : (k*E-e)*a+k*E*b+c*E ≤ k*E*d+(k*E-e)*y := by
    have ha : e*(k-1)+(E-e)*k=k*E-e := by
      rw [Nat.mul_sub,Nat.sub_mul,mul_one,mul_comm E k]
      have h₁ := Nat.mul_le_mul_left e hs
      rw [mul_one] at h₁
      have h₂ := Nat.mul_le_mul_right k he
      rw [mul_comm E k] at h₂
      omega
    have hf : e*k+(E-e)*k=k*E := by rw [← add_mul,Nat.add_sub_of_le he,mul_comm]
    conv_lhs => rw [← ha, ← hf, show c*E = e*c+(E-e)*c by rw [← add_mul,Nat.add_sub_of_le he,mul_comm]]
    conv_rhs => rw [← ha, ← hf]
    convert hm using 1 <;> ring
  have h₀ := hc.trans_le (Nat.mul_le_mul_left c hE)
  rw [mul_add] at h₀
  rw [add_mul,Nat.sub_mul (k*E-e) B]
  omega
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyRay -/
section
set_option maxHeartbeats 3200000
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
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z k c e lo hi : ℕ}
def extra (d y a : ℕ) := (d-y-a)*d₀
def limit (d y a : ℕ) := (d-a)*sites - extra d y a
structure Fare where
  base : ℕ
  cost : ℕ
  rho : ℕ
structure Rule where
  d : ℕ
  y : ℕ
  a : ℕ
  cap : ℕ
  B : ℕ
  w : ℕ
  m : ℕ
  s : ℕ
  lo : ℕ
  hi : ℕ
  lower : Fare
  upper : Fare
namespace Rule
variable (R : Rule)
def h := R.m*target
def n := R.y*R.B+(R.d-R.y)*R.w
def columns := layers R.B R.w R.h
def left (x : ℕ) := layers (R.B-R.d) (R.w-R.y) (R.h-(R.d*d₀+x))
def full := sites*area R.B R.w R.m
def sub := sites*area (R.B-R.d) (R.w-R.y) R.m
def margin := R.B*(R.full+R.sub)/(if R.s=271 then 250000 else 2000000)+1
def slot (T : Fare) (u j : ℕ) : Prop :=
  1000*(R.s*area R.B R.w R.m) ≤
    T.base+T.cost*cost R.a R.y j+T.rho*rho R.d R.y j+
    1000*(u*area (R.B-R.d) (R.w-R.y) (R.m-j))
def edge (T : Fare) (u x : ℕ) : Prop :=
  T.cost*x + (1000*u)*R.left x +
    (sites*T.base + T.cost*extra R.d R.y R.a + T.rho*R.cap + 1000*R.margin) ≤
      1000*(R.s*R.columns)
def good (T : Fare) (u : ℕ) : Prop :=
  (∀ j ≤ R.d+R.y, R.slot T u j) ∧ R.edge T u R.lo ∧ R.edge T u R.hi
def regular (z : ℕ) : Prop :=
  R.d ≤ R.B ∧ R.y ≤ R.w ∧ 1 ≤ R.s ∧ 2 ≤ R.n ∧ R.n ≤ 448 ∧
  10000*R.n + 10000*R.n + 89000*(R.n-1)*R.n ≤ 10000*2000000 ∧
  if R.s=271 then R.y=3 ∧ R.w=24 ∧ R.n=369 ∧ z=421701 else
  10000*(R.y*R.s+R.w) + 89000*(R.n-1)*(R.y*R.s+R.w) + 10000 ≤ 10000*z
structure Checked (z : ℕ) : Prop where
  valid : R.regular z
  low : R.good R.lower (R.s-(if R.s=271 then 8 else 1))
  high : R.good R.upper R.s
variable {R} {T : Fare}
theorem good.interior (hc : R.good T u)
    (hlo : R.lo ≤ x) (hhi : x ≤ R.hi) : R.edge T u x :=
  line_lift (R.B-R.d) (R.w-R.y) R.h (R.d*d₀) hlo hhi hc.2.1 hc.2.2
theorem good.upper_bound (hc : R.good T u)
    (hq : ∀ i, q i ≤ R.d+R.y)
    (hr : ∑ i, rho R.d R.y (q i) ≤ R.cap)
    (hk : ∑ i, cost R.a R.y (q i) ≤ x+extra R.d R.y R.a)
    (hlo : R.lo ≤ x) (hhi : x ≤ R.hi) :
    u*R.left x+R.s*R.full+R.margin ≤ R.s*R.columns+u*savings q R.d R.y R.B R.w R.m := by
  have hs := sum_le_sum (s:=univ) (fun i _ => hc.1 _ (hq i))
  have hi : Fintype.card I = sites := by rw [IRSProfile.card_index]
  rw [sum_const_push hi,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    sum_const_push hi,← mul_sum,← mul_sum,← mul_sum,← mul_sum] at hs
  have he := hc.interior hlo hhi
  unfold edge at he
  have hk' := Nat.mul_le_mul_left T.cost hk
  rw [mul_add] at hk'
  have hr' := Nat.mul_le_mul_left T.rho hr
  rw [mul_left_comm sites 1000,mul_left_comm sites R.s] at hs
  rw [mul_assoc 1000 u] at he
  unfold full savings
  omega
end Rule
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyRing -/
section
set_option maxHeartbeats 3200000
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
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z k c e lo hi : ℕ}
namespace Rule
variable {R : Rule}
theorem savings_sub (q : I → ℕ) (R : Rule) :
    savings q R.d R.y R.B R.w R.m ≤ R.sub := by
  have hi : Fintype.card I = sites := by rw [IRSProfile.card_index]
  rw [savings,sub,← sum_const_push hi]
  exact sum_le_sum fun i _ => Plan.area_mono (Nat.sub_le _ _)
theorem below_margin (R : Rule) (q : I → ℕ) :
    R.B*(R.full+savings q R.d R.y R.B R.w R.m) < R.margin*(if R.s=271 then 250000 else 2000000) := by
  refine lt_of_le_of_lt (Nat.mul_le_mul_left R.B (Nat.add_le_add_left (savings_sub q R) _)) ?_
  unfold margin
  split <;> omega
def units (R : Rule) (E : ℕ) := if R.s=271 then (E+7)/8 else E
theorem mix8 (he : e ≤ E) (hE : 2000000 ≤ E)
    (hl : 263*a+271*b+c ≤ 271*d+263*y)
    (hh : 271*a+271*b+c ≤ 271*d+271*y)
    (hc : B*(b+y) < c*250000) :
    let W := 271*((E+7)/8)
    (W-e)*a+(W+B)*b < W*d+(W-e-B)*y := by
  let V := (E+7)/8
  have ha : e ≤ 8*V := by unfold V; omega
  have hm := Nat.add_le_add (Nat.mul_le_mul_left e hl) (Nat.mul_le_mul_left (8*V-e) hh)
  have h1 : 8*((271*V-e)*a+271*V*b+c*V) ≤ 8*(271*V*d+(271*V-e)*y) := by
    have h2 : e*263+(8*V-e)*271=8*(271*V-e) := by omega
    have h3 : e*271+(8*V-e)*271=8*(271*V) := by omega
    have h4 : e*c+(8*V-e)*c=8*(c*V) := by rw [← add_mul,Nat.add_sub_of_le ha]; ring
    calc
      _ = (e*263+(8*V-e)*271)*a + (e*271+(8*V-e)*271)*b + (e*c+(8*V-e)*c) := by rw [h2,h3,h4]; ring
      _ ≤ (e*271+(8*V-e)*271)*d + (e*263+(8*V-e)*271)*y := by convert hm using 1 <;> ring
      _ = _ := by rw [h2,h3]; ring
  have h0 := hc.trans_le (Nat.mul_le_mul_left c (show 250000 ≤ V by unfold V; omega))
  rw [mul_add] at h0
  change (271*V-e)*a+(271*V+B)*b < 271*V*d+(271*V-e-B)*y
  rw [add_mul,Nat.sub_mul (271*V-e) B]
  omega
theorem Checked.pays (hc : R.Checked z)
    (hq : ∀ i, q i ≤ R.d+R.y)
    (hr : ∑ i, rho R.d R.y (q i) ≤ R.cap)
    (hk : ∑ i, cost R.a R.y (q i) ≤ x+extra R.d R.y R.a)
    (hlo : R.lo ≤ x) (hhi : x ≤ R.hi) (hx : R.d*d₀+x ≤ ht P)
    (he : degreeOf 3 P ≤ E) (hE : 2000000 ≤ E) :
    budget P q R.d R.y R.B R.w R.m (R.s*(R.units E)) := by
  have low := hc.low.upper_bound hq hr hk hlo hhi
  have high := hc.high.upper_bound hq hr hk hlo hhi
  have marg := R.below_margin q
  unfold units
  split
  next h =>
    rw [if_pos h,h] at low
    rw [h] at high ⊢
    rw [if_pos h] at marg
    have hh := mix8 he hE low high marg
    exact lt_of_le_of_lt (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (layers_mono (Nat.sub_le_sub_left hx R.h))) _) hh
  next h =>
    rw [if_neg h] at low marg
    have hh := mix_width he hc.valid.2.2.1 hE low high marg
    exact lt_of_le_of_lt (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (layers_mono (Nat.sub_le_sub_left hx R.h))) _) hh
theorem regular.price (hr : R.regular z) (hE : 2000000 ≤ E)
    (hc : let t := R.y*(R.s*(R.units E))+R.w*E+R.n
          10000*k ≤ 10000*R.n+10000*t+89000*(R.n-1)*t) :
    k ≤ z*E := by
  obtain ⟨_,_,_,_,_,ha,hb⟩ := hr
  unfold units at hc
  by_cases h : R.s=271
  · rw [if_pos h] at hb hc
    obtain ⟨hy,hw,hn,hz⟩ := hb
    rw [hy,hw,hn,h] at hc
    rw [hz]
    dsimp only at hc
    omega
  rw [if_neg h] at hb hc
  have hh := Nat.mul_le_mul_right E hb
  have he := ha.trans (Nat.mul_le_mul_left 10000 hE)
  rw [add_mul,add_mul,mul_assoc 10000,mul_assoc _ (R.y*R.s+R.w),
    mul_assoc 10000 z,add_mul,mul_assoc R.y] at hh
  dsimp only at hc
  rw [mul_add 10000 _ R.n,mul_add _ _ R.n] at hc
  omega
theorem Checked.apply (hc : R.Checked z) (hg : GridData A f Γ)
    (hi : Irreducible P) (hu : jdeg P = R.d) (hv : degreeOf 1 P = R.y)
    (hy : 0 < R.y) (hh : Exact A P q) (hz : Solves f Γ P)
    (hq : ∀ i, q i ≤ R.d+R.y)
    (hr : ∑ i, rho R.d R.y (q i) ≤ R.cap)
    (hk : ∑ i, cost R.a R.y (q i) ≤ x+extra R.d R.y R.a)
    (hlo : R.lo ≤ x) (hhi : x ≤ R.hi) (hx : R.d*d₀+x ≤ ht P)
    (he : degreeOf 3 P ≤ E) (hE : 2000000 ≤ E) :
    Γ.card ≤ z*E := by
  have h := hc.valid
  exact h.price hE (reach hg hi hu hv hy hh hz he h.1 h.2.1 h.2.2.2.1 h.2.2.2.2.1
    (hc.pays hq hr hk hlo hhi hx he hE))
end Rule
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyCheck -/
section
set_option maxHeartbeats 3200000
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
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z k c e lo hi : ℕ}
namespace Rule
variable {R : Rule}
open Deck.Adjust.Round
def slotTest (R : Rule) (T : Fare) (u j : ℕ) : Bool :=
  decide (1000*(R.s*rows R.w R.m (R.B+1)) ≤
    T.base+T.cost*cost R.a R.y j+T.rho*rho R.d R.y j+
    1000*(u*rows (R.w-R.y) (R.m-j) (R.B-R.d+1)))
def edgeTest (R : Rule) (T : Fare) (u x : ℕ) : Bool :=
  let b := rows R.w R.m (R.B+1)
  let w := rows (R.w-R.y) R.m (R.B-R.d+1)
  let k := R.B*(sites*b+sites*w)/(if R.s=271 then 250000 else 2000000)+1
  decide (T.cost*x + (1000*u)*R.left x +
    (sites*T.base + T.cost*extra R.d R.y R.a + T.rho*R.cap + 1000*k) ≤
      1000*(R.s*R.columns))
def test (R : Rule) (T : Fare) (u : ℕ) : Bool :=
  (List.range (R.d+R.y+1)).all (R.slotTest T u) && R.edgeTest T u R.lo && R.edgeTest T u R.hi
theorem edge_test {T : Fare} (hc : R.edgeTest T u x) : R.edge T u x := by
  rw [edgeTest] at hc
  simpa only [edge,margin,full,sub,quick] using of_decide_eq_true hc
theorem by_test {T : Fare} (hc : R.test T u) : R.good T u := by
  simp only [test,Bool.and_eq_true,List.all_eq_true] at hc
  refine ⟨?_,edge_test hc.1.2,edge_test hc.2⟩
  intro j hj
  have hh := hc.1.1 j (List.mem_range.mpr (Nat.lt_succ_of_le hj))
  rw [slotTest] at hh
  simpa only [slot,quick] using of_decide_eq_true hh
theorem by_tests (hv : R.regular z)
    (h₁ : R.test R.lower (R.s-(if R.s=271 then 8 else 1))) (h₂ : R.test R.upper R.s) : R.Checked z :=
  ⟨hv,by_test h₁,by_test h₂⟩
end Rule
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyDuo -/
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
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z k c e lo hi : ℕ}
namespace Rule
variable {R : Rule}
def c220 : Rule := ⟨2,2,0,175094,29,7,22,10,0,524288,⟨5052184,1292816,271592⟩,⟨3893538,1436462,301769⟩⟩
theorem c220_ok : c220.Checked 14356 := by
  apply by_tests
  · unfold regular; decide +kernel
  · decide +kernel
  · decide +kernel
def c320 : Rule := ⟨3,2,0,175094,33,7,25,7,0,655361,⟨5129312,954688,485312⟩,⟨3604197,1113803,566197⟩⟩
theorem c320_ok : c320.Checked 14356 := by
  apply by_tests
  · unfold regular; decide +kernel
  · decide +kernel
  · decide +kernel
def c321a : Rule := ⟨3,2,1,175094,32,7,24,8,0,350000,⟨5550000,1512000,0⟩,⟨4208000,1728000,0⟩⟩
theorem c321a_ok : c321a.Checked 14356 := by
  apply by_tests
  · unfold regular; decide +kernel
  · decide +kernel
  · decide +kernel
def c321b : Rule := ⟨3,2,1,175094,32,7,24,8,350001,524288,⟨7020000,42000,735000⟩,⟨5936000,0,888000⟩⟩
theorem c321b_ok : c321b.Checked 14356 := by
  apply by_tests
  · unfold regular; decide +kernel
  · decide +kernel
  · decide +kernel
end Rule
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyTri -/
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
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z k c e lo hi : ℕ}
namespace Rule
variable {R : Rule}
def c330 : Rule := ⟨3,3,0,150770,47,14,36,38,0,786432,⟨65834126,16795937,3146032⟩,⟨60196238,17249881,3231060⟩⟩
theorem c330_ok : c330.Checked 398470 := by
  apply by_tests
  · unfold regular; decide +kernel
  · decide +kernel
  · decide +kernel
def c430 : Rule := ⟨4,3,0,150770,47,12,36,35,0,917505,⟨61850398,12699801,5660199⟩,⟨56978352,13073324,5826676⟩⟩
theorem c430_ok : c430.Checked 398470 := by
  apply by_tests
  · unfold regular; decide +kernel
  · decide +kernel
  · decide +kernel
def c431 : Rule := ⟨4,3,1,150770,47,12,35,35,0,786432,⟨67049238,12455381,2272310⟩,⟨62731568,12821716,2339142⟩⟩
theorem c431_ok : c431.Checked 398470 := by
  apply by_tests
  · unfold regular; decide +kernel
  · decide +kernel
  · decide +kernel
def c440 : Rule := ⟨4,4,0,150770,47,12,36,21,0,1048576,⟨50140137,6726621,1226690⟩,⟨45822144,7062952,1288024⟩⟩
theorem c440_ok : c440.Checked 398470 := by
  apply by_tests
  · unfold regular; decide +kernel
  · decide +kernel
  · decide +kernel
end Rule
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyTall -/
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
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z k c e lo hi : ℕ}
namespace Rule
variable {R : Rule}
def c530 : Rule := ⟨5,3,0,150770,112,25,83,29,0,1048578,⟨331106456,60187848,0⟩,⟨271274758,62337414,0⟩⟩
theorem c530_ok : c530.Checked 421701 := by
  apply by_tests
  · unfold regular; decide +kernel
  · decide +kernel
  · decide +kernel
def c531 : Rule := ⟨5,3,1,150770,112,25,83,29,0,917505,⟨347502294,60509853,25142147⟩,⟨288256160,62670920,26040080⟩⟩
theorem c531_ok : c531.Checked 421701 := by
  apply by_tests
  · unfold regular; decide +kernel
  · decide +kernel
  · decide +kernel
end Rule
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyHigh -/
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
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z k c e lo hi : ℕ}
namespace Rule
variable {R : Rule}
def c532a : Rule := ⟨5,3,2,150770,111,25,82,33,0,598000,⟨373081000,94944000,0⟩,⟨315282000,97911000,0⟩⟩
theorem c532a_ok : c532a.Checked 421701 := by
  apply by_tests
  · unfold regular; decide +kernel
  · decide +kernel
  · decide +kernel
def c532b : Rule := ⟨5,3,2,150770,111,25,82,33,600500,786432,⟨561497000,736000,47104000⟩,⟨509586000,759000,48576000⟩⟩
theorem c532b_ok : c532b.Checked 421701 := by
  apply by_tests
  · unfold regular; decide +kernel
  · decide +kernel
  · decide +kernel
end Rule
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyEnd -/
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
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z k c e lo hi : ℕ}
namespace Rule
variable {R : Rule}
def c540 : Rule := ⟨5,4,0,150770,47,11,35,19,0,1179649,⟨43642346,5059218,2140782⟩,⟨39991142,5340286,2259714⟩⟩
theorem c540_ok : c540.Checked 398470 := by
  apply by_tests
  · unfold regular; decide +kernel
  · decide +kernel
  · decide +kernel
def c541 : Rule := ⟨5,4,1,150770,75,19,56,29,0,1048576,⟨188978849,26963717,4886142⟩,⟨171129882,27926706,5060647⟩⟩
theorem c541_ok : c541.Checked 398470 := by
  apply by_tests
  · unfold regular; decide +kernel
  · decide +kernel
  · decide +kernel
end Rule
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyChoose -/
section
set_option maxHeartbeats 3200000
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
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z h k c e n lo hi : ℕ}
def Small (d y : ℕ) : Prop :=
  (y=2 ∧ 2 ≤ d ∧ d ≤ 3) ∨ (3 ≤ y ∧ y ≤ 4 ∧ y ≤ d ∧ d ≤ 5)
def cap (y : ℕ) := if y = 2 then 175094 else 150770
def charge (d y : ℕ) := if y = 2 then 14356 else if d = 5 ∧ y = 3 then 421701 else 398470
/- A contact of order eight yields a nonzero equation independent of the
value and the slope. This lets us add one order at each such site. -/
namespace Eight
def need (j : ℕ) := 82 + (if 8 ≤ j then 1 else 0)
def base (q : I → ℕ) : Board := ⟨5,3,111,25,fun i => need (q i)⟩
def liftHeight (q : I → ℕ) := 14620710 + cnt q 8

theorem slots {j : ℕ} (hj : j ≤ 8) :
    32*area 111 25 (need j) ≤ 31*area 106 22 (need j-j) +
      371855 + 87813*cost 2 3 j + (if 8 ≤ j then 17188 else 0) ∧
    32*area 111 25 (need j) ≤ 32*area 106 22 (need j-j) +
      312768 + 91424*cost 2 3 j + (if 8 ≤ j then 15072 else 0) ∧
    area 111 25 (need j)+area 106 22 (need j-j) ≤ 140000 ∧
    (if 8 ≤ j then 2 else 0) ≤ rho 5 3 j := by
  interval_cases j <;> decide +kernel

theorem fees (hq : ∀ i, q i ≤ 8) (hc : ∑ i, cost 2 3 (q i) ≤ 600500)
    (hr : ∑ i, rho 5 3 (q i) ≤ 150770) :
    32*(base q).fullFee ≤ 31*(base q).subFee q +
      (262144*371855+87813*600500) + 17188*cnt q 8 ∧
    32*(base q).fullFee ≤ 32*(base q).subFee q +
      (262144*312768+91424*600500) + 15072*cnt q 8 ∧
    (base q).fullFee+(base q).subFee q ≤ 262144*140000 ∧
    cnt q 8 ≤ 100000 := by
  have h₁ := sum_le_sum (s := univ) fun i _ => (slots (hq i)).1
  have h₂ := sum_le_sum (s := univ) fun i _ => (slots (hq i)).2.1
  have h₃ := sum_le_sum (s := univ) fun i _ => (slots (hq i)).2.2.1
  have h₄ := sum_le_sum (s := univ) fun i _ => (slots (hq i)).2.2.2
  simp only [sum_add_distrib,← mul_sum,← sum_filter,sum_const,smul_eq_mul,card_univ,
    IRSProfile.card_index] at h₁ h₂ h₃ h₄
  simp only [Board.fullFee,Board.subFee,base,cnt,Nat.reduceSub]
  omega

theorem bottom (q : I → ℕ) :
    16981390634 + 2587*cnt q 8 ≤ layers 111 25 (liftHeight q) := by
  have h := Miss.layer_floor 111 25 (liftHeight q)
  rw [show cols 111 25 = 2587 by decide +kernel,
    show weights 111 25 = 159016 by decide +kernel] at h
  unfold d₀ at h
  unfold liftHeight at *
  omega

theorem top (h : 5*d₀+598000 ≤ ht P) (hn : cnt q 8 ≤ 100000) :
    layers 106 22 (liftHeight q-ht P) ≤ 12682254073 + 2116*cnt q 8 := by
  let n := cnt q 8
  have hstep : (100000-n+n)*(100000-n) = (100000-n)*100000+n*0 := by
    rw [Nat.sub_add_cancel hn,mul_zero,add_zero,mul_comm]
  have hs := layers_line 106 22 13467655 0 hstep
  rw [Nat.sub_add_cancel hn,show layers 106 22 (13467655-(0+100000)) = 12682254073
      by decide +kernel,
    show layers 106 22 (13467655-(0+0)) = 12893817572 by decide +kernel] at hs
  refine (layers_mono (show liftHeight q-ht P ≤ 13467655-(0+(100000-n)) from ?_)).trans ?_
  · unfold liftHeight
    unfold d₀ at h
    dsimp [n]
    omega
  · dsimp [n] at *
    omega

theorem room_price (hq : ∀ i, q i ≤ 8) (hc : ∑ i, cost 2 3 (q i) ≤ 600500)
    (hr : ∑ i, rho 5 3 (q i) ≤ 150770) (hx : 5*d₀+598000 ≤ ht P)
    (he : degreeOf 3 P ≤ E) (hE : 2000000 ≤ E) :
    (32*E-degreeOf 3 P)*layers 106 22 (liftHeight q-ht P) + (32*E+111)*(base q).fullFee <
      32*E*layers 111 25 (liftHeight q) + (32*E-degreeOf 3 P-111)*(base q).subFee q := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := fees hq hc hr
  have h₅ := bottom q
  have h₆ := top hx h₄
  exact mix_width (c := 4000000) he (by decide) hE (by omega) (by omega) (by omega)

def loss (A : I → Frame) (f : Polynomial L) (z : L) (q : I → ℕ) :=
  (univ.filter fun i => 8 ≤ q i ∧ ¬(A i).hit f z).card

theorem filter_price (hg : GridData A f Γ) (hi : Irreducible P)
    (hu : jdeg P = 5) (hv : degreeOf 1 P = 3)
    (he : degreeOf 3 P+5 ≤ E) (hE : 2000000 ≤ E)
    (hh : Exact A P q) (hz : Solves f Γ P) :
    ∃ Δ ⊆ Γ, Γ.card ≤ Δ.card + 8800*E ∧
      ∀ z ∈ Δ, loss A (f z) (label z) q ≤ 300 := by
  let R (z : K) (i : I) := 8 ≤ q i ∧ ¬(A i).hit (f z) (label z)
  let Δ := Γ.filter fun z => ¬300 < (univ.filter (R z)).card
  have bound (i : I) : (Γ.filter fun z => R z i).card ≤ 10*E := by
    by_cases hq : 8 ≤ q i
    · obtain ⟨C⟩ := make_chip hi hu.le hv (by decide) he hz
        ((pow_dvd_pow _ hq).trans (hh.vanish i))
      have h₀ : degreeOf 0 C.W = 0 := Nat.eq_zero_of_le_zero C.valCap
      have hJ : jdeg C.W = 0 := by
        apply Nat.eq_zero_of_le_zero
        refine jdeg_le.mpr fun e he' => ?_
        have h₁ := (le_degreeOf_of_mem_support 0 he').trans h₀.le
        have h₂ := (le_degreeOf_of_mem_support 1 he').trans C.freeV.le
        omega
      have hH : ht C.W ≤ 0 := by
        refine ht_le.mpr fun e he' => ?_
        have h₁ := (jdeg_index he').trans hJ.le
        have h₂ := (le_degreeOf_of_mem_support 2 he').trans C.freeX.le
        unfold grade
        rw [Nat.eq_zero_of_le_zero h₁, mul_zero, zero_add]
        exact h₂
      have sol : Solves f (Γ.filter fun z => R z i) C.W := by
        intro z hz'
        obtain ⟨hz',_,hm⟩ := mem_filter.mp hz'
        have hd := C.miss z hz' (by decide) hm
        rw [sample_fixed hJ _ (f z)] at hd
        by_contra hn
        have hl := (Polynomial.natDegree_le_of_dvd hd hn).trans
          ((sample_degree (hg.degree z hz') (label z) C.W).trans hH)
        rw [Polynomial.natDegree_X] at hl
        omega
      have hs := hg.values (filter_subset ..) C.nonzero C.freeV
        (show degreeOf 0 C.W ≤ 2 by omega) C.seed (by decide) (by decide) sol
      omega
    · simp [R,hq]
  refine ⟨Δ,filter_subset ..,?_,fun z hz' => le_of_not_gt (mem_filter.mp hz').2⟩
  have ht := charge_generic Γ R (m := 300) bound
  rw [IRSProfile.card_index] at ht
  have hsize : (Γ.filter fun z => 300 < (univ.filter (R z)).card).card + Δ.card =
      Γ.card := card_filter_add_card_filter_not _
  omega

theorem credit {F : Polynomial L} {z : L} (hs : target ≤ score A F z)
    (hl : loss A F z q ≤ 300) :
    liftHeight q ≤ ∑ i, if (A i).hit F z then (base q).need i else 0 := by
  have h (i : I) :
      (if (A i).hit F z then 82 else 0)+(if 8 ≤ q i then 1 else 0) =
      (if (A i).hit F z then (base q).need i else 0) +
        (if 8 ≤ q i ∧ ¬(A i).hit F z then 1 else 0) := by
    by_cases h₁ : (A i).hit F z <;> by_cases h₂ : 8 ≤ q i <;> simp [base,need,h₁,h₂]
  have ht := sum_congr (s₁ := univ) (s₂ := univ) rfl fun i _ => h i
  simp only [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_one] at ht ⊢
  unfold liftHeight cnt
  unfold target score at hs
  unfold loss at hl
  omega

theorem price (hg : GridData A f Γ) (hi : Irreducible P)
    (hu : jdeg P = 5) (hv : degreeOf 1 P = 3)
    (he : degreeOf 3 P+5 ≤ E) (hE : 2000000 ≤ E)
    (hh : Exact A P q) (hz : Solves f Γ P) (hq : ∀ i, q i ≤ 8)
    (hr : ∑ i, rho 5 3 (q i) ≤ 150770) (hx : 5*d₀+598000 ≤ ht P)
    (hc : ∑ i, cost 2 3 (q i) ≤ 600500) :
    Γ.card ≤ 421701*E := by
  obtain ⟨Δ,hΔ,hpay,hgood⟩ := filter_price hg hi hu hv he hE hh hz
  have hp : (base q).regular := ⟨by change 5 ≤ 111; decide,by change 3 ≤ 25; decide⟩
  have he' : degreeOf 3 P ≤ E := by omega
  obtain ⟨Q,hQ,hnd,ht⟩ := train_flex (p := base q) (S := 32*E) (h := liftHeight q)
    hp hi.ne_zero hu hv hh (room_price hq hc hr hx he' hE)
  have hne : Q ≠ 0 := fun hzero => hnd (hzero ▸ dvd_zero _)
  obtain ⟨h₀,h₁,hz',hH⟩ := box_caps hQ hne
  have hxy : 3 ≤ 5 := by decide
  have hv' : degreeOf 1 Q ≤ 25 := h₁
  have hu' : jdeg Q ≤ 111 := h₀
  have heQ : degreeOf 3 Q ≤ 32*E := hz'.le
  have hsol : Solves f Δ (Syl.mat P Q 25 3).det := by
    intro z h
    refine Syl.det_zero _ (by decide) hv.le hv' (hz z (hΔ h)) ?_
    by_contra hn
    have hf := degree_floor hg.injective (hg.degree z (hΔ h)) hn
      (fun i => if (A i).hit (f z) (label z) then (base q).need i else 0) (by
        intro i
        split
        · rename_i hit
          obtain ⟨M,hM⟩ := ht i
          have hd := (A i).contact_at hit hM
          rw [map_sub,map_mul,hz z (hΔ h),zero_mul,sub_zero] at hd
          exact hd
        · rw [pow_zero]; exact one_dvd _)
    exact hH.not_ge ((credit (hg.hits z (hΔ h)) (hgood z h)).trans hf)
  have hb := hg.values hΔ (Syl.det_ne hi hv (by decide) hv' hnd) (Syl.degree_V ..)
    (Syl.degree_U hu hu' hxy) (Syl.degree_Z he' heQ) (by decide) (by decide) hsol
  omega
end Eight

theorem choose_rule (hgap : ¬(d = 5 ∧ y = 3 ∧ a = 2 ∧ 598000 < x ∧ x < 600500))
    (hs : Small d y) (ha : a+y ≤ d) (hx : x ≤ limit d y a) :
    ∃ R : Rule, R.Checked (charge d y) ∧ R.d = d ∧ R.y = y ∧ R.a = a ∧
      R.cap = cap y ∧ R.lo ≤ x ∧ x ≤ R.hi := by
  unfold Small at hs
  have hy : y = 2 ∨ y = 3 ∨ y = 4 := by omega
  rcases hy with rfl | rfl | rfl
  · have h₀ : (d = 2 ∧ a = 0) ∨ (d = 3 ∧ a = 0) ∨ (d = 3 ∧ a = 1) := by omega
    rcases h₀ with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨Rule.c220,Rule.c220_ok,rfl,rfl,rfl,rfl,Nat.zero_le _,hx⟩
    · exact ⟨Rule.c320,Rule.c320_ok,rfl,rfl,rfl,rfl,Nat.zero_le _,hx⟩
    · by_cases hh : x ≤ 350000
      · exact ⟨Rule.c321a,Rule.c321a_ok,rfl,rfl,rfl,rfl,Nat.zero_le _,hh⟩
      exact ⟨Rule.c321b,Rule.c321b_ok,rfl,rfl,rfl,rfl,Nat.lt_of_not_ge hh,hx⟩
  · have h₀ : (d = 3 ∧ a = 0) ∨ (d = 4 ∧ a = 0) ∨ (d = 4 ∧ a = 1) ∨ (d = 5 ∧ a = 0) ∨ (d = 5 ∧ a = 1) ∨ (d = 5 ∧ a = 2) := by omega
    rcases h₀ with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨Rule.c330,Rule.c330_ok,rfl,rfl,rfl,rfl,Nat.zero_le _,hx⟩
    · exact ⟨Rule.c430,Rule.c430_ok,rfl,rfl,rfl,rfl,Nat.zero_le _,hx⟩
    · exact ⟨Rule.c431,Rule.c431_ok,rfl,rfl,rfl,rfl,Nat.zero_le _,hx⟩
    · exact ⟨Rule.c530,Rule.c530_ok,rfl,rfl,rfl,rfl,Nat.zero_le _,hx⟩
    · exact ⟨Rule.c531,Rule.c531_ok,rfl,rfl,rfl,rfl,Nat.zero_le _,hx⟩
    · by_cases hh : x ≤ 598000
      · exact ⟨Rule.c532a,Rule.c532a_ok,rfl,rfl,rfl,rfl,Nat.zero_le _,hh⟩
      exact ⟨Rule.c532b,Rule.c532b_ok,rfl,rfl,rfl,rfl,(by change 600500 ≤ x; omega),hx⟩
  · have h₀ : (d = 4 ∧ a = 0) ∨ (d = 5 ∧ a = 0) ∨ (d = 5 ∧ a = 1) := by omega
    rcases h₀ with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨Rule.c440,Rule.c440_ok,rfl,rfl,rfl,rfl,Nat.zero_le _,hx⟩
    · exact ⟨Rule.c540,Rule.c540_ok,rfl,rfl,rfl,rfl,Nat.zero_le _,hx⟩
    · exact ⟨Rule.c541,Rule.c541_ok,rfl,rfl,rfl,rfl,Nat.zero_le _,hx⟩
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyPiece -/
section
set_option maxHeartbeats 3200000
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
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z h k c e n lo hi : ℕ}
theorem height_ge (P : Panel) : jdeg P*d₀ ≤ ht P := by
  by_contra! h
  have he : jdeg P ≤ jdeg P - 1 := by
    refine jdeg_le.mpr fun d hd => ?_
    have hm := height_index hd
    unfold grade at hm
    unfold d₀ at *
    omega
  unfold d₀ at h
  omega
theorem cost_cap (hq : ∀ i, q i ≤ d+y) (ha : a+y ≤ d) :
    ∑ i, cost a y (q i) ≤ (d-a)*sites := by
  have hi : Fintype.card I = sites := by rw [IRSProfile.card_index]
  rw [mul_comm,← sum_const_push hi]
  refine sum_le_sum fun i _ => ?_
  have := hq i
  unfold cost
  omega
theorem level_arithmetic (ha : a+y ≤ d) {L T : ℕ}
    (hh : T ≤ L-d₀*(a+y)) (hx : d*d₀ ≤ L) (hc : T ≤ (d-a)*sites) :
    ∃ x ≤ limit d y a, d*d₀+x ≤ L ∧ T ≤ x+extra d y a := by
  refine ⟨min (L-d*d₀) (limit d y a),min_le_right ..,?_,?_⟩
  · exact (Nat.add_le_add_left (min_le_left ..) _).trans (Nat.add_sub_of_le hx).le
  unfold limit extra d₀ at *
  omega
theorem cost_level (ha : a+y ≤ d) (hq : ∀ i, q i ≤ d+y)
    (hh : ∑ i, cost a y (q i) ≤ ht P-d₀*(a+y)) (hu : jdeg P = d) :
    ∃ x ≤ limit d y a, d*d₀+x ≤ ht P ∧
      ∑ i, cost a y (q i) ≤ x+extra d y a := by
  have hx := height_ge P
  rw [hu] at hx
  exact level_arithmetic ha hh hx (cost_cap hq ha)
theorem via_rule (hg : GridData A f Γ) (hi : Irreducible P) (hs : Small d y)
    (hu : jdeg P = d) (hv : degreeOf 1 P = y) (hy : 0 < y)
    (he : degreeOf 3 P+d ≤ E) (hE : 2000000 ≤ E)
    (hh : Exact A P q) (hz : Solves f Γ P) (hq : ∀ i, q i ≤ d+y)
    (hr : ∑ i, rho d y (q i) ≤ cap y)
    (ha : a+y ≤ d) (hk : ∑ i, cost a y (q i) ≤ ht P-d₀*(a+y)) :
    Γ.card ≤ charge d y*E := by
  obtain ⟨x,hx,hd,hc⟩ := cost_level ha hq hk hu
  by_cases hgap : d = 5 ∧ y = 3 ∧ a = 2 ∧ 598000 < x ∧ x < 600500
  · obtain ⟨rfl,rfl,rfl,hlo,hhi⟩ := hgap
    have hstep : 5*d₀+598000 ≤ ht P := by omega
    change ∑ i, cost 2 3 (q i) ≤ x+0 at hc
    exact Eight.price hg hi hu hv he hE hh hz hq hr hstep (by omega)
  obtain ⟨R,hR,hd',hy',ha',hc',hlo,hhi⟩ := choose_rule hgap hs ha hx
  refine hR.apply hg hi (hu.trans hd'.symm) (hv.trans hy'.symm)
    (hy.trans_eq hy'.symm) hh hz ?_ ?_ ?_ hlo hhi ?_ (Nat.le_of_add_right_le he) hE
  · rw [hd',hy']; exact hq
  · rw [hd',hy',hc']; exact hr
  · rw [ha',hy',hd']; exact hc
  · rw [hd']; exact hd
theorem via_chip (hg : GridData A f Γ) (hi : Irreducible P)
    (hu : jdeg P = d) (hv : degreeOf 1 P = y) (hy : 0 < y)
    (he : degreeOf 3 P+d ≤ E) (hE : 2000000 ≤ E)
    (hh : Exact A P q) (hz : Solves f Γ P) (hq : ∀ i, q i ≤ d+y)
    (hr : cap y ≤ ∑ i, rho d y (q i)) :
    Γ.card ≤ charge d y*E := by
  let D i := rho d y (q i)
  let T : ∀ i, Chip f Γ (A i) E (D i) := fun i =>
    Classical.choice (make_chip hi hu.le hv hy he hz (hh.vanish i))
  have hD (i : I) : D i ≤ 2 := by unfold D rho; have := hq i; omega
  unfold cap at hr
  unfold charge
  split
  next he =>
    rw [ite_eq_left he] at hr
    exact pure_31 T hg hD (by omega) hr
  next he =>
    rw [ite_eq_right he] at hr
    exact (pure_109 T hg hD (by omega) hr).trans (Nat.mul_le_mul_right _ (by split <;> decide))
theorem piece (hg : GridData A f Γ) (hi : Irreducible P)
    (hs : Small (jdeg P) (degreeOf 1 P))
    (he : degreeOf 3 P+jdeg P ≤ E) (hE : 2000000 ≤ E)
    (hz : Solves f Γ P) : Γ.card ≤ charge (jdeg P) (degreeOf 1 P)*E := by
  have hy : 0 < degreeOf 1 P := by unfold Small at hs; omega
  by_cases hs' : Γ.card ≤ 10*E+30
  · unfold charge
    split_ifs <;> omega
  obtain ⟨q,hq,hh⟩ := exact_profile A hi le_rfl hy
  rcases le_total (cap (degreeOf 1 P)) (∑ i, rho (jdeg P) (degreeOf 1 P) (q i)) with hr|hr
  · exact via_chip hg hi rfl rfl hy he hE hh hz hq hr
  obtain ⟨a,ha,hk⟩ := total_cost hg hh hi.ne_zero rfl (Nat.le_of_add_right_le he)
    (not_le.mp hs')
  exact via_rule hg hi hs rfl rfl hy he hE hh hz hq hr ha hk
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyShift -/
section
set_option maxHeartbeats 3200000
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
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z h k c e n lo hi : ℕ}
open Switch
variable {J : Switch} {n : ℕ}
theorem rev_spec (h : J.Base) : J.rev.map2.Respects inc J.back := by
  refine ⟨fun a => (h.back_spec.ground a).symm,h.back_spec.x.symm,h.back_spec.z.symm,?_,?_⟩
  · change inc (J.B * uVar + -J.G) = inc J.F * J.back uVar
    rw [back_u,backU,map_add,map_mul,map_neg,← sub_eq_add_neg,mul_div_cancel₀ _ (inc_ne h.fn)]
  · change inc (J.F * (pderiv 2 J.B * uVar + J.B * vVar + pderiv 2 (-J.G)) -
      pderiv 2 J.F * (J.B * uVar + -J.G)) = inc J.F ^ 2 * J.back vVar
    rw [back_v,backV,backU]
    simp only [map_sub,map_add,map_mul,map_neg]
    have hf := inc_ne h.fn
    field_simp
    ring
theorem recover (h : J.Base) (hx : jdeg P+degreeOf 1 P ≤ n) :
    J.rev.map2.lift n (J.map2.lift n P) = J.F^n * (J.B^n * P) := by
  apply IsFractionRing.injective Panel FieldP
  have he := h.base_linear
  have hx' : jdeg (J.map2.lift n P)+degreeOf 1 (J.map2.lift n P) ≤ n :=
    (Nat.add_le_add (he.jet n P) (he.slope n P)).trans hx
  change inc _ = inc _
  rw [(rev_spec h).read hx',h.back_spec.read hx,map_mul,map_mul,map_pow,map_pow]
  change inc J.F ^ n * (J.back J.B^n * inc P) = _
  rw [fixed_base _ h.b]
theorem exact_slope (h : J.Base) (hn : P ≠ 0) (hx : jdeg P+degreeOf 1 P ≤ n) :
    degreeOf 1 (J.map2.lift n P) = degreeOf 1 P := by
  apply le_antisymm (h.base_linear.slope _ _)
  refine le_trans ?_ (h.revBase.base_linear.slope n _)
  rw [recover h hx,degreeOf_mul_eq (pow_ne_zero _ h.fn)
    (mul_ne_zero (pow_ne_zero _ h.bn) hn),degreeOf_mul_eq (pow_ne_zero _ h.bn) hn]
  omega
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyLawRow -/
section
set_option maxHeartbeats 3200000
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
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
namespace LawRow
abbrev vLaw : Law := MvPolynomial.X 1
variable {i : Fin 4} {F : Law} {n : ℕ} {d : Fin 4 →₀ ℕ}
def parts (i : Fin 4) : Law →ₐ[XField] Polynomial Law :=
  aeval (fun j => if j = i then Polynomial.X else Polynomial.C (MvPolynomial.X j))
theorem parts_free (hw : degreeOf i F = 0) : parts i F = Polynomial.C F := by
  apply MvPolynomial.hom_congr_vars (f₁:=(parts i).toRingHom)
    (f₂:=(Polynomial.C : Law →+* Polynomial Law)) (p₁:=F) _ _ rfl
  · ext c : 1
    exact (parts i).commutes c
  intro j hj _
  have h : j ≠ i := by rintro rfl;exact mem_vars_iff_degreeOf_ne_zero.mp hj hw
  change parts i (MvPolynomial.X j) = Polynomial.C (MvPolynomial.X j)
  rw [parts,aeval_X,ite_eq_right h]
theorem parts_at (i : Fin 4) (F : Law) :
    (parts i F).eval (MvPolynomial.X i) = F := by
  induction F using MvPolynomial.induction_on with
  | C c => rw [parts_free (degreeOf_C _ _),Polynomial.eval_C]
  | add f g hf hg => rw [map_add,Polynomial.eval_add,hf,hg]
  | mul_X f j hf =>
    rw [map_mul,Polynomial.eval_mul,hf,parts,aeval_X]
    split
    · subst j;rw [Polynomial.eval_X]
    rw [Polynomial.eval_C]
theorem parts_mono (i : Fin 4) (d : Fin 4 →₀ ℕ) (c : XField) :
    parts i (monomial d c) =
      Polynomial.C (monomial (d.erase i) c) * Polynomial.X^(d i) := by
  by_cases h : c = 0
  · rw [h,map_zero,map_zero,map_zero,map_zero,zero_mul]
  have he : d = d.erase i + Finsupp.single i (d i) := by
    ext j;by_cases hj : j = i
    · subst j;simp
    simp [Finsupp.erase_ne hj,hj]
  have hw : degreeOf i (monomial (d.erase i) c) = 0 := by
    rw [degreeOf_monomial_eq _ _ h,Finsupp.erase_same]
  conv_lhs => rw [he,monomial_add_single,map_mul,parts_free hw,map_pow,parts,aeval_X,ite_eq_left rfl]
theorem slot_sum {ι : Type} (s : Finset ι) (p : ι → Polynomial Law) (n : ℕ) :
    (∑ i ∈ s, p i).coeff n = ∑ i ∈ s, (p i).coeff n := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi,sum_insert hi,Polynomial.coeff_add,ih]
theorem parts_support (h : d ∈ ((parts i F).coeff n).support) :
    ∃ e ∈ F.support, e i = n ∧ d = e.erase i := by
  by_contra! hc
  apply mem_support_iff.mp h
  conv_lhs => rw [as_sum F,map_sum,slot_sum,coeff_sum]
  refine sum_eq_zero (fun e he => ?_)
  rw [parts_mono,Polynomial.coeff_C_mul_X_pow]
  split
  next h =>
    rw [coeff_monomial,ite_eq_right]
    exact (hc e he h.symm).symm
  rfl
theorem parts_clean (i : Fin 4) (F : Law) (n : ℕ) :
    degreeOf i ((parts i F).coeff n) = 0 := by
  rw [degreeOf_eq_sup]
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  intro d hd
  obtain ⟨e,_,_,rfl⟩ := parts_support hd
  exact Finsupp.erase_same.le
theorem parts_degree (i : Fin 4) (F : Law) : (parts i F).natDegree ≤ degreeOf i F := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_contra hc
  obtain ⟨d,hd⟩ := support_nonempty.mpr hc
  obtain ⟨e,he,rfl,_⟩ := parts_support hd
  exact hn.not_ge (monomial_le_degreeOf i he)
theorem parts_other (F : Law) (i e : Fin 4) (n : ℕ) :
    degreeOf e ((parts i F).coeff n) ≤ degreeOf e F := by
  apply degreeOf_le_iff.mpr
  intro d hd
  obtain ⟨f,hf,_,rfl⟩ := parts_support hd
  by_cases h : e = i
  · rw [h,Finsupp.erase_same]; omega
  rw [Finsupp.erase_ne h]
  exact monomial_le_degreeOf e hf
theorem parts_nonzero {F : Law} {i : Fin 4} (h : F ≠ 0) :
    ∃ n, (parts i F).coeff n ≠ 0 := by
  by_contra! hh
  have he : parts i F = 0 := by apply Polynomial.ext; intro n; simp only [hh,Polynomial.coeff_zero]
  exact h ((parts_at i F).symm.trans (by rw [he,Polynomial.eval_zero]))
theorem parts_add (F G : Law) (i : Fin 4) (n : ℕ) :
    (parts i (F+G)).coeff n = (parts i F).coeff n + (parts i G).coeff n := by
  rw [map_add,Polynomial.coeff_add]
theorem parts_mul {G : Law} (F : Law) (h : degreeOf i G = 0) (n : ℕ) :
    (parts i (F*G)).coeff n = (parts i F).coeff n * G := by
  rw [map_mul,parts_free h,Polynomial.coeff_mul_C]
open Matrix
open scoped Matrix
namespace Syl
variable {P Q : Law} {x w d y n m : ℕ}
abbrev Cells (w y : ℕ) := Fin w ⊕ Fin y
def spin (P Q : Law) (i : Cells w y) : Law :=
  match i with
  | .inl a => vLaw^a.val*P
  | .inr a => vLaw^a.val*Q
def ix (i : Cells w y) := (finSumFinEquiv i).val
def mat (P Q : Law) (w y : ℕ) : Matrix (Cells w y) (Cells w y) Law :=
  Matrix.of fun i j => (parts 1 (spin P Q i)).coeff (ix j)
theorem entry (i j : Cells w y) :
    mat P Q w y i j = (parts 1 (spin P Q i)).coeff (ix j) := rfl
theorem rank_v (P : Law) (n : ℕ) : degreeOf 1 (vLaw^n*P) ≤ n+degreeOf 1 P := by
  refine (degreeOf_mul_le ..).trans ?_
  refine Nat.add_le_add_right ((degreeOf_pow_le ..).trans ?_) _
  simp [vLaw]
theorem short (hp : degreeOf 1 P ≤ y) (hq : degreeOf 1 Q ≤ w) (i : Cells w y) :
    (parts 1 (spin P Q i)).natDegree < w+y := by
  refine lt_of_le_of_lt (parts_degree ..) ?_
  cases i with
  | inl a => exact lt_of_le_of_lt (rank_v ..) (by omega)
  | inr a => exact lt_of_le_of_lt (rank_v ..) (by omega)
theorem write_row (hp : degreeOf 1 P ≤ y) (hq : degreeOf 1 Q ≤ w) (i : Cells w y) :
    (∑ j : Cells w y, mat P Q w y i j * vLaw^(ix j)) = spin P Q i := by
  have hh := Polynomial.as_sum_range_C_mul_X_pow' (parts 1 (spin P Q i)) (short hp hq i)
  have he := congrArg (Polynomial.eval vLaw) hh
  rw [parts_at] at he
  simp only [Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_pow,Polynomial.eval_X] at he
  rw [← Fin.sum_univ_eq_sum_range] at he
  rw [← Equiv.sum_comp finSumFinEquiv] at he
  exact he.symm
theorem dependence (hd : (mat P Q w y).det = 0) :
    ∃ u : Cells w y → Law, u ≠ 0 ∧ (∀ i, degreeOf 1 (u i) = 0) ∧
      u ᵥ* mat P Q w y = 0 := by
  obtain ⟨z,hz,hz'⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hd
  have ⟨i,hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra! hh
    exact hz (funext hh)
  obtain ⟨n,hn⟩ := parts_nonzero (i := 1) hi
  refine ⟨fun j => (parts 1 (z j)).coeff n,fun h => hn (congrFun h i),
    fun _ => parts_clean ..,?_⟩
  ext j : 1
  have ht := congrArg (fun f => (parts 1 f).coeff n) (congrFun hz' j)
  simp only [vecMul,dotProduct,Pi.zero_apply,map_sum,slot_sum,map_zero,Polynomial.coeff_zero] at ht ⊢
  rw [← ht]
  exact sum_congr rfl fun k _ => (parts_mul (z k) (parts_clean ..) n).symm
def collapse (u : Fin n → Law) := ∑ i, u i * vLaw^i.val
theorem read_collapse {u : Fin n → Law} (h : ∀ i, degreeOf 1 (u i) = 0)
    (j : Fin n) : (parts 1 (collapse u)).coeff j.val = u j := by
  rw [collapse,map_sum,slot_sum,sum_eq_single_of_mem j (mem_univ _)]
  · rw [map_mul,parts_free (h _),map_pow,vLaw,parts,aeval_X,ite_eq_left rfl,
      Polynomial.coeff_C_mul_X_pow,ite_eq_left rfl]
  intro i _ hi
  rw [map_mul,parts_free (h _),map_pow,vLaw,parts,aeval_X,ite_eq_left rfl,
      Polynomial.coeff_C_mul_X_pow]
  split
  next he => exact False.elim (hi (by omega))
  rfl
theorem collapse_zero {u : Fin n → Law} (h : ∀ i, degreeOf 1 (u i) = 0)
    (hh : collapse u = 0) (j : Fin n) : u j = 0 := by
  rw [← read_collapse h j,hh,map_zero,Polynomial.coeff_zero]
theorem collapse_degree {u : Fin n → Law} (h : ∀ i, degreeOf 1 (u i) = 0)
    (hn : 0 < n) : degreeOf 1 (collapse u) < n := by
  rw [collapse,degreeOf_eq_sup]
  apply lt_of_le_of_lt (b := n-1) _ (by omega)
  refine Finset.sup_le_iff.mpr fun t ht => ?_
  obtain ⟨i,_,hm⟩ := mem_biUnion.mp (support_sum ht)
  have he := rank_v (u i) i.val
  rw [mul_comm, h i] at he
  exact (monomial_le_degreeOf 1 hm).trans (by omega)
theorem det_ne (hi : Irreducible P) (hp : degreeOf 1 P = y) (hy : 0 < y)
    (hq : degreeOf 1 Q ≤ w) (hn : ¬P ∣ Q) : (mat P Q w y).det ≠ 0 := by
  intro hd
  obtain ⟨u,hu,hv,hm⟩ := dependence hd
  have h₀ : ∑ i, u i * spin P Q i = 0 := by
    simp_rw [← write_row hp.le hq,mul_sum,← mul_assoc]
    rw [sum_comm]
    refine sum_eq_zero fun j _ => ?_
    rw [← sum_mul]
    exact mul_eq_zero_of_left (congrFun hm j) _
  have he : collapse (u ∘ Sum.inl)*P + collapse (u ∘ Sum.inr)*Q = 0 := by
    rw [Fintype.sum_sum_type] at h₀
    simpa only [collapse,sum_mul,mul_assoc,Function.comp_apply,spin] using h₀
  have hl : P ∣ collapse (u ∘ Sum.inr)*Q := by
    rw [show collapse (u ∘ Sum.inr)*Q = -(collapse (u ∘ Sum.inl)*P) from
      eq_neg_of_add_eq_zero_right he]
    exact dvd_neg.mpr (dvd_mul_left ..)
  have hr := (irreducible_iff_prime.mp hi).dvd_or_dvd hl |>.resolve_right hn
  have h₂ (i : Fin y) : degreeOf 1 ((u ∘ Sum.inr) i) = 0 := hv _
  have hz : collapse (u ∘ Sum.inr) = 0 := by
    by_contra h
    have hh : degreeOf 1 P ≤ degreeOf 1 (collapse (u ∘ Sum.inr)) := by
      obtain ⟨G,hG⟩ := hr
      rw [hG] at h ⊢
      rw [degreeOf_mul_eq hi.ne_zero (right_ne_zero_of_mul h)]
      omega
    rw [hp] at hh
    exact (collapse_degree h₂ hy).not_ge hh
  rw [hz,zero_mul,add_zero] at he
  have hz' := (mul_eq_zero.mp he).resolve_right hi.ne_zero
  exact hu (funext fun i => by
    cases i with
    | inl j => exact collapse_zero (u := u ∘ Sum.inl) (fun _ => hv _) hz' j
    | inr j => exact collapse_zero h₂ hz j)
theorem det_zero {R : Type} [CommRing R] [IsDomain R] (f : Law →+* R)
    (hy : 0 < y) (hp : degreeOf 1 P ≤ y) (hq : degreeOf 1 Q ≤ w) (h₀ : f P = 0)
    (h₁ : f Q = 0) : f (mat P Q w y).det = 0 := by
  rw [RingHom.map_det]
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨fun j => f vLaw ^ ix j,?_,?_⟩
  · intro he
    have hh := congrFun he (finSumFinEquiv.symm ⟨0,by omega⟩)
    simp [ix] at hh
  ext i : 1
  have hz := congrArg f (write_row hp hq i)
  have hs : f (spin P Q i) = 0 := by cases i <;> simp [spin,h₀,h₁]
  simp only [Function.comp_apply,Matrix.mulVec,dotProduct,Matrix.map_apply,Pi.zero_apply,
      map_sum,map_mul,map_pow,hs] at hz
  exact hz
def raw (P Q : Law) (i : Cells w y) : Law := Sum.elim (fun _ => P) (fun _ => Q) i
def tilt (i : Cells w y) : ℕ := Sum.elim Fin.val Fin.val i
theorem spin_eq (i : Cells w y) : spin P Q i = vLaw^(tilt i) * raw P Q i := by
  cases i <;> rfl
theorem seed_bound (i j : Cells w y) :
    degreeOf 2 (mat P Q w y i j) ≤ degreeOf 2 (raw P Q i) := by
  rw [entry,spin_eq]
  refine (parts_other ..).trans ((degreeOf_mul_le ..).trans ?_)
  refine (Nat.add_le_add_right (degreeOf_pow_le ..) _).trans ?_
  simp [vLaw,degreeOf_X_of_ne]
variable {i : Fin 4} {B J : ℕ}
theorem term_degree (h : ∀ σ : Equiv.Perm (Cells w y),
    (∀ j, mat P Q w y (σ j) j ≠ 0) → ∑ j, degreeOf i (mat P Q w y (σ j) j) ≤ n) :
    degreeOf i (mat P Q w y).det ≤ n := by
  rw [Matrix.det_apply']
  refine (degreeOf_sum_le ..).trans (Finset.sup_le fun σ _ => ?_)
  by_cases hh : ∀ j, mat P Q w y (σ j) j ≠ 0
  · refine (degreeOf_mul_le ..).trans ?_
    rw [← map_intCast (MvPolynomial.C : XField →+* Law),degreeOf_C,zero_add]
    exact (degreeOf_prod_le ..).trans (h σ hh)
  push Not at hh
  obtain ⟨j,hj⟩ := hh
  rw [prod_eq_zero (f := fun i => mat P Q w y (σ i) i) (mem_univ j) hj,mul_zero,degreeOf_zero]
  exact Nat.zero_le _
theorem term_raw (c : Law → ℕ) (P Q : Law) (w y : ℕ) :
    ∑ i : Cells w y, c (raw P Q i) = w*c P + y*c Q := by
  rw [Fintype.sum_sum_type]
  simp [raw]
theorem degree_V (P Q : Law) (w y : ℕ) : degreeOf 1 (mat P Q w y).det = 0 := by
  refine Nat.eq_zero_of_le_zero (term_degree fun σ _ => ?_)
  simp only [entry,parts_clean,sum_const_zero,le_refl]
theorem degree_Z (hp : degreeOf 2 P ≤ n) (hq : degreeOf 2 Q ≤ m) :
    degreeOf 2 (mat P Q w y).det ≤ y*m+w*n := by
  refine term_degree fun σ _ => ?_
  have hh := sum_le_sum (s := (univ : Finset (Cells w y))) fun j _ =>
    seed_bound (P := P) (Q := Q) (σ j) j
  rw [Equiv.sum_comp σ (fun i => degreeOf 2 (raw P Q i)),term_raw] at hh
  rw [Nat.add_comm]
  exact hh.trans (Nat.add_le_add (Nat.mul_le_mul_left w hp) (Nat.mul_le_mul_left y hq))
end Syl
end LawRow
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyAffine -/
section
set_option maxHeartbeats 3200000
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
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z h k c e n lo hi : ℕ}
namespace Line
variable {H G : Law} {J : Switch} {n : ℕ}
abbrev FieldL := FractionRing Law
abbrev readLaw := algebraMap Law FieldL
abbrev scalar : XField →+* FieldL := readLaw.comp MvPolynomial.C
def symbol (i : Fin 4) := readLaw (MvPolynomial.X i)
abbrev read : Panel →+* FieldL := readLaw.comp embed
theorem readLaw_ne (h : H ≠ 0) : readLaw H ≠ 0 :=
  (map_ne_zero_iff readLaw (IsFractionRing.injective ..)).mpr h
theorem read_ne (h : P ≠ 0) : read P ≠ 0 := readLaw_ne (embed_ne h)
theorem read_u : read uVar = symbol 0 := by rw [read,RingHom.comp_apply,embed_U]; rfl
theorem read_v : read vVar = symbol 1 := by rw [read,RingHom.comp_apply,embed_V]; rfl
theorem read_z : read zVar = symbol 3 := by rw [read,RingHom.comp_apply,embed_Z]; rfl
def lawAt (u v : FieldL) : Law →+* FieldL :=
  eval₂Hom scalar ![u,v,symbol 2,symbol 3]
def seedAt (u v : FieldL) : Law →+* FieldL :=
  eval₂Hom scalar ![u,v,symbol 3,symbol 3^p]
def panelAt (u v : FieldL) : Panel →+* FieldL := (lawAt u v).comp embed
@[simp] theorem lawAt_C (u v : FieldL) (a : XField) :
    lawAt u v (MvPolynomial.C a) = scalar a := eval₂Hom_C ..
@[simp] theorem lawAt_X (u v : FieldL) (j : Fin 4) :
    lawAt u v (MvPolynomial.X j) = ![u,v,symbol 2,symbol 3] j := eval₂Hom_X' ..
@[simp] theorem seedAt_C (u v : FieldL) (a : XField) :
    seedAt u v (MvPolynomial.C a) = scalar a := eval₂Hom_C ..
@[simp] theorem seedAt_X (u v : FieldL) (j : Fin 4) :
    seedAt u v (MvPolynomial.X j) = ![u,v,symbol 3,symbol 3^p] j := eval₂Hom_X' ..
theorem panelAt_u (u v : FieldL) : panelAt u v uVar = u := by
  rw [panelAt,RingHom.comp_apply,embed_U,lawAt_X]; rfl
theorem panelAt_v (u v : FieldL) : panelAt u v vVar = v := by
  rw [panelAt,RingHom.comp_apply,embed_V,lawAt_X]; rfl
theorem panelAt_x (u v : FieldL) : panelAt u v xVar = read xVar := by
  rw [panelAt,read,RingHom.comp_apply,RingHom.comp_apply,embed_X,lawAt_C];rfl
theorem panelAt_z (u v : FieldL) : panelAt u v zVar = read zVar := by
  rw [panelAt,RingHom.comp_apply,embed_Z,lawAt_X,read_z];rfl
theorem panelAt_C (u v : FieldL) (a : L) : panelAt u v (MvPolynomial.C a) = read (MvPolynomial.C a) := by
  rw [panelAt,read,RingHom.comp_apply,RingHom.comp_apply,embed_C,lawAt_C];rfl
theorem panelAt_fixed (u v : FieldL) (hp : jdeg P = 0) : panelAt u v P = read P := by
  rw [P.as_sum,map_sum,map_sum]
  refine sum_congr rfl fun d hd => ?_
  have hx := (jdeg_index hd).trans hp.le
  rw [monomial4,show d 0 = 0 by omega,show d 1 = 0 by omega,pow_zero,pow_zero]
  simp only [map_mul,map_one,map_pow,panelAt_x,panelAt_z,panelAt_C]
end Line
end Tiny
end Pressure
end Quartz72
end
end
end

section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzTinyPack -/
section
set_option maxHeartbeats 3200000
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
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z h k c e n lo hi : ℕ}
namespace Line
variable {H G : Law} {J : Switch} {n : ℕ}
variable {u v c b : FieldL}
theorem law_monomial {T : Type} [CommRing T] (f : XField →+* T) (d : Exp) (a : XField)
    (u v x z : T) : eval₂Hom f ![u,v,x,z] (monomial d a) =
    f a * (u^d 0*v^d 1*x^d 2*z^d 3) := by
  rw [eval₂Hom_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),Fin.prod_univ_four]
  rfl
theorem pack_row {T : Type} [CommRing T] (f : XField →+* T) (d : Exp) (a : XField)
    (u v x z : T) : eval₂Hom f ![u,v,x,z] (monomial (packExp d) a) =
    eval₂Hom f ![u,v,z,z^p] (monomial d a) := by
  rw [law_monomial,law_monomial,packExp0,packExp1,packExp2,packExp3,pow_zero,mul_one,
    tag,pow_add,pow_mul,mul_assoc (u ^ d 0 * v ^ d 1)]
theorem law_pack (H : Law) (u v : FieldL) :
    lawAt u v (pack H) = seedAt u v H := by
  rw [pack,reindex,map_sum]
  conv_rhs => rw [H.as_sum,map_sum]
  exact sum_congr rfl fun d _ => pack_row scalar d (H.coeff d) u v (symbol 2) (symbol 3)
theorem law_fixed (v : FieldL) (hv : degreeOf 1 H = 0) :
    lawAt (symbol 0) v H = readLaw H := by
  apply MvPolynomial.hom_congr_vars (f₁:=lawAt (symbol 0) v)
    (f₂:=readLaw) (p₁:=H) _ _ rfl
  · ext c : 1
    exact lawAt_C _ _ c
  intro j hj _
  have h : j ≠ 1 := by rintro rfl;exact mem_vars_iff_degreeOf_ne_zero.mp hj hv
  rw [lawAt_X]
  fin_cases j <;> first | rfl | contradiction
theorem seed_ne (v : FieldL) (hn : H ≠ 0) (hv : degreeOf 1 H = 0)
    (ha : degreeOf 2 H < p) : seedAt (symbol 0) v H ≠ 0 := by
  rw [← law_pack,law_fixed _ (Nat.eq_zero_of_le_zero ((pack_degree1 H).trans hv.le))]
  exact readLaw_ne (pack_ne ha hn)
theorem along_aux {T : Type} [Field T] (f : XField →+* T) (a c b x z : T)
    (hh : ∀ u, eval₂Hom f ![u,c*u+b,x,z] H = 0) :
    OnLine H (eval₂Hom f ![a,c*a+b,x,z]) := by
  let ρ : Law →+* T := eval₂Hom f ![a,c*a+b,x,z]
  have hm : ρ.comp MvPolynomial.C = f := by
    ext t : 1
    exact eval₂Hom_C ..
  refine ⟨c,b,?_,?_⟩
  · rw [eval₂Hom_X',eval₂Hom_X'];rfl
  intro u
  rw [hm,eval₂Hom_X',eval₂Hom_X']
  exact hh u
theorem along (hh : ∀ u, seedAt u (c*u+b) H = 0) :
    OnLine H (seedAt (symbol 0) (c*symbol 0+b)) :=
  along_aux scalar (symbol 0) c b (symbol 3) (symbol 3 ^ p) hh
end Line
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyObstruct -/
section
set_option maxHeartbeats 3200000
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
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z h k c e n lo hi : ℕ}
namespace Line
variable {H G : Law} {J : Switch} {n : ℕ}
variable {u v c b : FieldL}
theorem eliminated (hi : Irreducible H) (hv : degreeOf 1 H = y) (hy : 0 < y)
    (ha : degreeOf 2 H ≤ a) (hR : ¬H ∣ G) (hvR : degreeOf 1 G ≤ w)
    (haR : degreeOf 2 G ≤ n) :
    ∃ D : Law, D ≠ 0 ∧ degreeOf 1 D = 0 ∧ degreeOf 2 D ≤ y*n+w*a ∧
      ∀ ρ : Law →+* FieldL, ρ H = 0 → ρ G = 0 → ρ D = 0 :=
  ⟨(LawRow.Syl.mat H G w y).det,LawRow.Syl.det_ne hi hv hy hvR hR,
    LawRow.Syl.degree_V ..,LawRow.Syl.degree_Z ha haR,
    fun ρ => LawRow.Syl.det_zero ρ hy hv.le hvR⟩
theorem obstruction (line : LineLaw) (hi : Irreducible H)
    (hx : jetDegree H = 5) (hv : degreeOf 1 H = 3) (ha : degreeOf 2 H ≤ 11000)
    (hh : ∀ u, seedAt u (c*u+b) H = 0) : False := by
  obtain ⟨R,hR,hvR,haR,hG⟩ := line hi hx hv ha
  obtain ⟨D,hn,hd,he,hf⟩ := eliminated hi hv (by decide) ha hR hvR haR
  let ρ := seedAt (symbol 0) (c*symbol 0+b)
  exact seed_ne _ hn hd (he.trans_lt (by decide)) (hf ρ
    (hh (symbol 0)) (hG ρ (along hh)))
end Line
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyRoot -/
section
set_option maxHeartbeats 3200000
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
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z h k c e n lo hi : ℕ}
namespace Line
variable {H G : Law} {J : Switch} {n : ℕ}
theorem piece_linear {i : Fin 4} (hi : degreeOf i P ≤ 1) :
    P = (parts i P).coeff 0 + (parts i P).coeff 1 * MvPolynomial.X i := by
  have hh : (parts i P).natDegree < 2 := Nat.lt_succ_of_le ((parts_degree i P).trans hi)
  conv_lhs => rw [← parts_at i P,Polynomial.eval_eq_sum_range' hh]
  simp only [sum_range_succ,sum_range_zero,zero_add,pow_zero,pow_one,mul_one]
theorem coeff_free {i : Fin 4} (hi : i = 0 ∨ i = 1) (hp : jdeg P ≤ 1) :
    jdeg ((parts i P).coeff 1) = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply jdeg_le.mpr
  intro t ht
  obtain ⟨e,he,hv,rfl⟩ := parts_support ht
  have hh := (jdeg_index he).trans hp
  rcases hi with rfl|rfl <;> simp <;> omega
theorem constant_low (hp : jdeg P ≤ 1) : jdeg ((parts 1 P).coeff 0) ≤ 1 := by
  apply jdeg_le.mpr
  intro t ht
  obtain ⟨e,he,hv,rfl⟩ := parts_support ht
  have hh := (jdeg_index he).trans hp
  simp
  omega
theorem line_root (hp : jdeg P ≤ 1) (hv : degreeOf 1 P = 1) :
    ∃ c b : FieldL, ∀ u, panelAt u (c*u+b) P = 0 := by
  let R := (parts 1 P).coeff 0
  let V := (parts 1 P).coeff 1
  let U := (parts 0 R).coeff 1
  let T₀ := (parts 0 R).coeff 0
  have hR : jdeg R ≤ 1 := constant_low hp
  have hV : jdeg V = 0 := coeff_free (Or.inr rfl) hp
  have hU : jdeg U = 0 := coeff_free (Or.inl rfl) hR
  have hZ : jdeg T₀ = 0 := by
    have h₀ := parts_clean 0 R 0
    have h₁ := (parts_other R 0 1 0).trans (parts_clean 1 P 0).le
    apply Nat.eq_zero_of_le_zero
    apply jdeg_le.mpr
    intro e he
    exact Nat.add_le_add (degreeOf_le_iff.mp h₀.le e he) (degreeOf_le_iff.mp h₁ e he)
  have hne : P ≠ 0 := by rintro rfl; simp at hv
  have hnv : read V ≠ 0 := read_ne (show V ≠ 0 by unfold V;rw [← hv];exact part_exists _ hne)
  have hs : P = R + V * vVar := piece_linear hv.le
  have hr : R = T₀ + U * uVar := piece_linear ((degree0 R).trans hR)
  refine ⟨-read U / read V,-read T₀ / read V,?_⟩
  intro u
  rw [hs,hr,map_add,map_mul,map_add,map_mul,panelAt_u,panelAt_v,
    panelAt_fixed _ _ hZ,panelAt_fixed _ _ hU,panelAt_fixed _ _ hV]
  field_simp
  ring
end Line
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyProduct -/
section
set_option maxHeartbeats 3200000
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
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z h k c e n lo hi : ℕ}
namespace Line
variable {H G : Law} {J : Switch} {n : ℕ}
open Switch
theorem rev_rev (J : Switch) : J.rev.rev = J := by
  cases J
  simp [Switch.rev]
theorem product (hj : J.Base) (hp : P ≠ 0) (hq : Q ≠ 0)
    (hb : jdeg (P*Q)+degreeOf 1 (P*Q) ≤ n) :
    J.map2.lift (jdeg P+degreeOf 1 P) P ∣ J.map2.lift n (P*Q) := by
  have ha : J.map2.Respects inc J.rev.back := by simpa only [rev_rev] using rev_spec hj.revBase
  let i := jdeg P+degreeOf 1 P
  have h : i + (jdeg Q+degreeOf 1 Q) ≤ n := by
    rw [show jdeg (P*Q) = jdeg P+jdeg Q from weightedTotalDegree_mul _ _ _ hp hq,
      degreeOf_mul_eq hp hq] at hb
    unfold i
    omega
  have hQ : jdeg Q+degreeOf 1 Q ≤ n-i := by omega
  refine ⟨J.map2.lift (n-i) Q, ?_⟩
  apply IsFractionRing.injective Panel FieldP
  change inc _ = inc _
  rw [ha.read hb,map_mul,map_mul,ha.read le_rfl,ha.read hQ,
    show inc J.map2.D^n = inc J.map2.D^i * inc J.map2.D^(n-i)
      by rw [← pow_add,Nat.add_sub_of_le (by omega)]]
  unfold i
  ring
def legal (P : Panel) : Prop :=
  ∀ C : Panel, C ∣ P → jdeg C ≤ 1 → degreeOf 1 C = 1 → False
theorem raw_vanish {b : XField} (hb : b ≠ 0)
    (he : embed P = MvPolynomial.C b * pack H)
    (hj : J.Base) {u v : FieldL}
    (hs : panelAt u v (J.F^n * (J.B^n*P)) = 0) : seedAt u v H = 0 := by
  rw [map_mul,map_mul,map_pow,map_pow,panelAt_fixed _ _ hj.f,panelAt_fixed _ _ hj.b] at hs
  have hh := (mul_eq_zero.mp ((mul_eq_zero.mp hs).resolve_left
    (pow_ne_zero _ (read_ne hj.fn)))).resolve_left (pow_ne_zero _ (read_ne hj.bn))
  rw [panelAt,RingHom.comp_apply,he,map_mul,law_pack,lawAt_C] at hh
  exact (mul_eq_zero.mp hh).resolve_left (readLaw_ne (C_ne_zero.mpr hb))
end Line
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyExclude -/
section
set_option maxHeartbeats 3200000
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
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z h k c e n lo hi : ℕ}
namespace Line
variable {H G : Law} {J : Switch} {n : ℕ}
theorem no_line (line : LineLaw) (hi : Irreducible H)
    (hx : jetDegree H = 5) (hv : degreeOf 1 H = 3) (ha : degreeOf 2 H ≤ 11000)
    {b : XField} (hb : b ≠ 0) (he : embed P = MvPolynomial.C b * pack H)
    (hj : J.Base) (hn : P ≠ 0) (hk : jdeg P + degreeOf 1 P ≤ n) :
    legal (J.map2.lift n P) := by
  intro Q hq hu hv'
  let U := J.rev.map2.lift (jdeg Q+degreeOf 1 Q) Q
  have hd := hj.lift_ne hn hk
  obtain ⟨W,hW⟩ := hq
  have hq' : Q*W ≠ 0 := hW ▸ hd
  have hm := hj.base_linear
  have hc : jdeg (Q*W)+degreeOf 1 (Q*W) ≤ n := by
    rw [← hW]
    exact (Nat.add_le_add (hm.jet _ _) (hm.slope _ _)).trans hk
  have h₁ : U ∣ J.F^n * (J.B^n*P) := by
    rw [← recover hj hk,hW]
    exact product hj.revBase (left_ne_zero_of_mul hq') (right_ne_zero_of_mul hq') hc
  have h₂ : degreeOf 1 U = 1 :=
    (exact_slope hj.revBase (left_ne_zero_of_mul hq') le_rfl).trans hv'
  obtain ⟨c,t,hct⟩ := line_root ((hj.revBase.base_linear.jet _ _).trans hu) h₂
  apply obstruction (c := c) (b := t) line hi hx hv ha
  intro u
  apply raw_vanish hb he hj (n := n)
  have hm := map_dvd (panelAt u (c*u+t)) h₁
  rwa [hct u,zero_dvd_iff] at hm
end Line
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyExact -/
section
set_option maxHeartbeats 3200000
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
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z h k c e n lo hi : ℕ}
namespace Line
variable {H G : Law} {J : Switch} {n : ℕ}
theorem tag_unique (hm : degreeOf 2 H < p) :
    Set.InjOn packExp (H.support : Set Exp4) := by
  intro u hu v hv he
  have hs (j : Fin 4) := DFunLike.congr_fun he j
  have h₀ := hs 0
  have h₁ := hs 1
  have h₃ := hs 3
  simp only [packExp0,packExp1,packExp3] at h₀ h₁ h₃
  exact tag_inj (i := v 0) (j := v 1) hm (mem_filter.mpr ⟨hu,h₀,h₁⟩)
    (mem_filter.mpr ⟨hv,rfl,rfl⟩) h₃
theorem exact_pack (hm : degreeOf 2 H < p) : degreeOf 1 (pack H) = degreeOf 1 H := by
  apply le_antisymm (pack_degree1 H)
  apply degreeOf_le_iff.mpr
  intro u hu
  have hc := reindex_coeff (H := H) (tag_unique hm) hu
  have he : packExp u ∈ (pack H).support :=
    mem_support_iff.mpr (hc.trans_ne (mem_support_iff.mp hu))
  simpa only [packExp1] using monomial_le_degreeOf 1 he
theorem lifted_slope {b : XField} (hb : b ≠ 0) (he : embed P = MvPolynomial.C b * pack H)
    (hm : degreeOf 2 H < p) (hn : H ≠ 0) (hs : degreeOf 1 P ≤ degreeOf 1 (pack H)) :
    degreeOf 1 P = degreeOf 1 H := by
  have hv := embed_deg P 1
  rw [he,degreeOf_mul_eq (C_ne_zero.mpr hb) (pack_ne hm hn),degreeOf_C,zero_add] at hv
  exact (le_antisymm hs hv).trans (exact_pack hm)
end Line
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyLight -/
section
set_option maxHeartbeats 3200000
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
namespace Tiny
open Sheet
variable {P Q : Panel} {H : Law} {J : Switch}
variable {r : I → K} {g F f : Decoders} {t Γ Δ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {E z d y n b e : ℕ}
theorem entries_five_low (hn : H ≠ 0) (hm : degreeOf 3 H = 0) (he : seedDegree H ≤ e)
    (hx : jetDegree H ≤ 2) (hv : degreeOf 1 H ≤ 1) : entries e H ≠ 0 := by
  intro hz
  obtain ⟨d,hd⟩ := support_nonempty.mpr hn
  obtain ⟨i,hi⟩ := jetsSmall_exists _ (jetsSmall_index hx hv d hd)
  have hh := slice_low_ne hm hd
  let P := slice H (d 0) (d 1)
  have ht : P.natDegree < e+1 := Nat.lt_succ_of_le ((slice_degree ..).trans he)
  apply Polynomial.leadingCoeff_ne_zero.mpr hh
  have hv' : entries e H (i,⟨P.natDegree,ht⟩) = 0 := congrFun hz _
  simp only [entries,hi,jetIndex] at hv'
  exact hv'
theorem low_quadratic (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (hn : H ≠ 0) (hv : degreeOf 1 H ≤ 1)
    (hm : degreeOf 3 H = 0) (hx : jetDegree H ≤ 2)
    (hc : Counts g Γ H) : Γ.card ≤ 4449 * seedDegree H + 23 := by
  let f (z : Γ) := liftPoly (g z)
  let l (z : Γ) := algebraMap K L z
  have ht (i : I) : Allowed f l (anchor i) (symbol r i) (seedDegree H) := by
    exact allowed_of_value5 (f := f) (a := l) (entries_five_low hn hm le_rfl hx hv)
      (fun z => entries_apply le_rfl hx hv (hc z z.property)) _ _
  unfold Allowed at ht
  choose A hx hy hw using ht
  exact h.station_count hΓ A hx hy fun z hz i => hw i ⟨z,hz⟩
def Light (f : K → Polynomial L) (Γ : Finset K) : Prop :=
  ∀ {Δ : Finset K}, Δ ⊆ Γ → ∀ {P : Panel}, P ≠ 0 → degreeOf 1 P ≤ 1 → jdeg P ≤ 2 →
    Solves f Δ P → Δ.card ≤ 4449*(degreeOf 3 P+2)+23
theorem light (ht : Transfer J f g t) (h : Input r g t B V F a w) :
    Light (raw f) t := by
  intro Δ hs P hn hv hu hf
  let Q := J.map2.lift (jdeg P+degreeOf 1 P) P
  have hc := ht.toBase.base_linear
  have hd : degreeOf 3 Q ≤ degreeOf 3 P+2 :=
    (ht.toBase.out_seed ht.degreeB ht.degreeF ht.degreeG _ P).trans
      (Nat.add_le_add_left hu _)
  have hq : Q ≠ 0 := ht.toBase.lift_ne hn le_rfl
  have he := low_quadratic h hs (place_ne hq)
    ((place_deg₁ _).trans ((hc.slope _ _).trans hv)) (place_deg₃ _)
    ((place_jdeg _).trans ((hc.jet _ _).trans hu)) (place_count (ht.back hs hf))
  exact he.trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ ((place_seed _).trans hd)) _)
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyCost -/
section
set_option maxHeartbeats 3200000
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
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {Δ Ω : Finset K} {n z a b h e : ℕ}
structure FieldData (A : I → Frame) (f : K → Polynomial L) (Γ : Finset K) : Prop where
  grid : GridData A f Γ
  low : Light f Γ
  weak : ∀ E, 42614129160 ≤ E → WeakPrices f Γ E
theorem FieldData.mono (h : FieldData A f Γ) (hΔ : Δ ⊆ Γ) : FieldData A f Δ :=
  ⟨h.grid.mono hΔ,fun {_} hs => h.low (hs.trans hΔ),
    fun E hE {_} hs => h.weak E hE (hs.trans hΔ)⟩
def weight (P : Panel) := degreeOf 3 P + 2000000*degreeOf 1 P
theorem weight_mul (hp : P ≠ 0) (hq : Q ≠ 0) : weight (P*Q) = weight P+weight Q := by
  rw [weight,weight,weight,degreeOf_mul_eq hp hq,degreeOf_mul_eq hp hq]
  omega
theorem find_slope (hv : 0 < degreeOf 1 P) :
    ∃ Q : Panel, Q ∣ P ∧ Irreducible Q ∧ 0 < degreeOf 1 Q := by
  induction P using WfDvdMonoid.induction_on_irreducible with
  | zero => simp at hv
  | unit u hu =>
    have he := deg_dvd 1 (hu.dvd : u ∣ (1 : Panel)) one_ne_zero
    simp at he
    omega
  | mul Q J hQ hJ ih =>
    rw [degreeOf_mul_eq hJ.ne_zero hQ] at hv
    by_cases he : 0 < degreeOf 1 J
    · exact ⟨J,dvd_mul_right ..,hJ,he⟩
    obtain ⟨R,hR,hi,hr⟩ := ih (by omega)
    exact ⟨R,dvd_mul_of_dvd_right hR _,hi,hr⟩
theorem split_solves (hs : Solves f Γ (P*Q)) :
    ∃ Δ ⊆ Γ, ∃ Ω ⊆ Γ, Solves f Δ P ∧ Solves f Ω Q ∧ Δ.card+Ω.card=Γ.card := by
  let Δ := Γ.filter fun z => sample (f z) (label z) P = 0
  let Ω := Γ.filter fun z => ¬sample (f z) (label z) P = 0
  have hΔ : Δ ⊆ Γ := filter_subset ..
  have hΩ : Ω ⊆ Γ := filter_subset ..
  refine ⟨Δ,hΔ,Ω,hΩ,fun _ hz => (mem_filter.mp hz).2,?_,card_filter_add_card_filter_not _⟩
  intro z hz
  have he := hs z (hΩ hz)
  rw [map_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (mem_filter.mp hz).2
theorem scalar (hg : FieldData A f Γ) (hn : P ≠ 0) (hf : Solves f Γ P)
    (hu : jdeg P ≤ 5) (hv : degreeOf 1 P = 0) (hz : 14356 ≤ z) :
    Γ.card ≤ z*weight P+1024 := by
  have hc := hg.grid.values (Subset.refl _) hn hv ((degree0 P).trans hu) le_rfl
    (by decide) (by decide) hf
  have hh := Nat.mul_le_mul_right (weight P) hz
  unfold weight at *
  omega
theorem strong (hg : FieldData A f Γ) (hi : Irreducible P) (hf : Solves f Γ P)
    (hs : Small (jdeg P) (degreeOf 1 P)) (hz : 14356 ≤ z)
    (hh : 2 < degreeOf 1 P → 398470 ≤ z)
    (hw : jdeg P = 5 → degreeOf 1 P = 3 → 421701 ≤ z) :
    Γ.card ≤ z*weight P := by
  have hp : 2 ≤ degreeOf 1 P ∧ jdeg P ≤ 5 := by unfold Small at hs;omega
  have hc : charge (jdeg P) (degreeOf 1 P) ≤ z := by unfold charge;split_ifs <;> omega
  refine (piece hg.grid hi hs ?_ ?_ hf).trans (Nat.mul_le_mul_right _ hc)
  · unfold weight;omega
  unfold weight;omega
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyNear -/
section
set_option maxHeartbeats 3200000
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
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {Δ Ω : Finset K} {n z a b h e : ℕ}
theorem near_prime (hg : FieldData A f Γ) (hi : Irreducible P) (hf : Solves f Γ P)
    (hp : 0 < degreeOf 1 P) (hv : degreeOf 1 P ≤ 4)
    (hu : jdeg P ≤ degreeOf 1 P+1) (hz : 14356 ≤ z)
    (hh : 2 < degreeOf 1 P → 398470 ≤ z) :
    Γ.card ≤ z*weight P := by
  by_cases h₁ : degreeOf 1 P = 1
  · have hc := hg.low (Subset.refl _) hi.ne_zero h₁.le (by omega) hf
    refine le_trans ?_ (Nat.mul_le_mul_right (weight P) hz)
    unfold weight;omega
  have hm := degree1 P
  exact strong hg hi hf (by unfold Small; omega) hz hh (by omega)
theorem near_count (n : ℕ) (hg : FieldData A f Γ) (hn : P ≠ 0) (hf : Solves f Γ P)
    (he : degreeOf 1 P = n) (hv : n ≤ 4) (hu : jdeg P ≤ n+1) (hz : 14356 ≤ z)
    (hh : 2 < n → 398470 ≤ z) : Γ.card ≤ z*weight P+1024 := by
  induction n using Nat.strong_induction_on generalizing Γ P with
  | ind n ih =>
    by_cases hp : 0 < degreeOf 1 P
    · obtain ⟨Q,⟨R,rfl⟩,hi,hQ⟩ := find_slope hp
      have hR := right_ne_zero_of_mul hn
      have hm := degree1 Q
      have hk := degree1 R
      rw [degreeOf_mul_eq hi.ne_zero hR] at he
      rw [show jdeg (Q*R) = jdeg Q+jdeg R from weightedTotalDegree_mul _ _ _ hi.ne_zero hR] at hu
      obtain ⟨Δ,hΔ,Ω,hΩ,h₁,h₂,hΓ⟩ := split_solves hf
      have hc := near_prime (hg.mono hΔ) hi h₁ hQ (by omega) (by omega) hz (by omega)
      have hd := ih (degreeOf 1 R) (by omega) (hg.mono hΩ) hR h₂ rfl (by omega)
        (by omega) (by omega)
      rw [weight_mul hi.ne_zero hR,mul_add]
      omega
    exact scalar hg hn hf (by omega) (by omega) hz
theorem near_pair (hg : FieldData A f Γ) (hn : P ≠ 0) (hf : Solves f Γ P)
    (hv : degreeOf 1 P ≤ 2) (hu : jdeg P ≤ 3) :
    Γ.card ≤ 14356*weight P+(if degreeOf 1 P ≤ 1 then 413200000000000 else 1024) := by
  by_cases hp : degreeOf 1 P ≤ 1
  · let E := max 42614129160 (degreeOf 3 P + 3)
    have ht : 42614129160 ≤ E := le_max_left ..
    have hc := hg.grid.full ht (hg.weak E ht) hn hp hu (le_max_right ..) hf
    unfold E at hc
    rw [ite_eq_left hp]
    unfold weight;omega
  rw [ite_eq_right hp]
  exact (near_count _ hg hn hf rfl (by omega) (by omega) le_rfl (by omega)).trans
    (Nat.add_le_add_left (by decide) _)
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyWhole -/
section
set_option maxHeartbeats 3200000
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
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {Δ Ω : Finset K} {n z a b h e : ℕ}
def whole (d y m : ℕ) := if y = 2 then 14356*m+1024 else if d = 5 ∧ y = 3 then
  max (421701*m+1024) (14356*m+413200000001024) else 398470*m+1024
theorem fifth (hg : FieldData A f Γ) (hn : P ≠ 0) (hf : Solves f Γ P)
    (hv : degreeOf 1 P = 3) (hu : jdeg P ≤ 5) (hl : Line.legal P) :
    Γ.card ≤ whole 5 3 (weight P) := by
  obtain ⟨Q,⟨R,rfl⟩,hi,hQ⟩ := find_slope (show 0 < degreeOf 1 P by omega)
  have hR := right_ne_zero_of_mul hn
  have hm := degree1 Q
  have hk := degree1 R
  rw [degreeOf_mul_eq hi.ne_zero hR] at hv
  rw [show jdeg (Q*R) = jdeg Q+jdeg R from weightedTotalDegree_mul _ _ _ hi.ne_zero hR] at hu
  obtain ⟨Δ,hΔ,Ω,hΩ,h₁,h₂,hΓ⟩ := split_solves hf
  rw [whole,ite_eq_right (by decide),ite_eq_left (by decide),weight_mul hi.ne_zero hR,mul_add,mul_add]
  by_cases hz : degreeOf 1 Q = 3
  · have hc := strong (hg.mono hΔ) hi h₁ (by unfold Small;omega)
      (show 14356 ≤ 421701 by decide) (by omega) (by omega)
    have hd := scalar (hg.mono hΩ) hR h₂ (by omega) (by omega) (show 14356 ≤ 421701 by decide)
    omega
  have hl₁ : ¬(jdeg Q ≤ 1 ∧ degreeOf 1 Q = 1) := fun he => hl Q (dvd_mul_right ..) he.1 he.2
  have hl₂ : ¬(jdeg R ≤ 1 ∧ degreeOf 1 R = 1) := fun he => hl R (dvd_mul_left ..) he.1 he.2
  have hc := near_pair (hg.mono hΔ) hi.ne_zero h₁ (by omega) (by omega)
  have hd := near_pair (hg.mono hΩ) hR h₂ (by omega) (by omega)
  -- The positive degrees add to three, so the large constant for a
  -- linear factor is charged only once.
  split at hc <;> split at hd <;> omega
theorem all_count (hg : FieldData A f Γ) (hn : P ≠ 0) (hf : Solves f Γ P)
    (hv : degreeOf 1 P = y) (hu : jdeg P ≤ d) (hs : Small d y)
    (hl : d = 5 → y = 3 → Line.legal P) :
    Γ.card ≤ whole d y (weight P) := by
  unfold Small at hs
  by_cases hy : y = 2
  · rw [whole,ite_eq_left hy]
    exact near_count y hg hn hf hv (by omega) (by omega) le_rfl (by omega)
  by_cases hx : d = 5 ∧ y = 3
  · rw [hx.1,hx.2]
    exact fifth hg hn hf (by omega) (by omega) (hl hx.1 hx.2)
  rw [whole,ite_eq_right hy,ite_eq_right hx]
  exact near_count y hg hn hf hv (by omega) (by omega) (by decide) (by omega)

theorem whole_mono (d y : ℕ) {a b : ℕ} (h : a ≤ b) : whole d y a ≤ whole d y b := by
  unfold whole;split_ifs <;> omega
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyAngular -/
section
set_option maxHeartbeats 3200000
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
namespace Tiny
open Sheet
variable {P Q : Panel} {H : Law} {J : Switch}
variable {r : I → K} {g F f : Decoders} {t Γ Δ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {E z d y n b e : ℕ}
theorem angular (line : LineLaw) (ht : Transfer J f g t) (hΓ : Γ ⊆ t)
    (hi : Irreducible H) (hs : Small (jetDegree H) (degreeOf 1 H))
    (ha : degreeOf 2 H ≤ 11000) (hc : Counts g Γ H) :
    ∃ Q : Panel, Q ≠ 0 ∧ Solves (raw f) Γ Q ∧ degreeOf 1 Q = degreeOf 1 H ∧
      jdeg Q ≤ jetDegree H ∧ degreeOf 3 Q ≤ seedDegree H+10 ∧
      (jetDegree H = 5 → degreeOf 1 H = 3 → Line.legal Q) := by
  have hm : degreeOf 2 H < p := ha.trans_lt (by decide)
  obtain ⟨P,b,hb,h₀,h₁,h₂,h₃⟩ := clear_exists (pack H) (pack_degree2 H)
  have hp : P ≠ 0 := by
    intro hz
    rw [hz,map_zero] at h₀
    exact mul_ne_zero (C_ne_zero.mpr hb) (pack_ne hm hi.ne_zero) h₀.symm
  have hv := Line.lifted_slope hb h₀ hm hi.ne_zero h₂
  have hu := h₁.trans (pack_jdeg H)
  have hx : jdeg P+degreeOf 1 P ≤ 10 := by unfold Small at hs; omega
  have hr := ht.toBase.revBase
  let Q := J.rev.map2.lift 10 P
  have he : degreeOf 3 Q ≤ degreeOf 3 P+10 :=
    ht.toBase.in_seed ht.degreeB ht.degreeF ht.degreeG hx
  refine ⟨Q,hr.lift_ne hp hx,?_,(exact_slope hr hp hx).trans hv,
    (hr.base_linear.jet _ _).trans hu,
    he.trans (Nat.add_le_add_right (h₃.trans (pack_degree3 H)) _),
    fun hl hv' => Line.no_line line hi hl hv' ha hb h₀ hr hp hx⟩
  intro z hz
  have hh := ht.toBase.fit_rev (ht.fit z (hΓ hz))
  apply (hr.fit_spec hh).zero hx
  apply RatFunc.algebraMap_injective L
  rw [raw,← embed_eval,map_zero,h₀,map_mul,lifted,pack_eval]
  exact mul_eq_zero_of_right _ (hc z hz)
theorem field_data (ho : Output B V F g f w t)
    (h : Input r g t B V F a w) : FieldData (frame r B V F w) (raw f) t := by
  have ht := bank_transfer h ho
  refine ⟨?_,light ht h,fun _ hE => ht.weakPrices h hE⟩
  exact ⟨(algebraMap K L).injective.comp P1.node.injective,fun _ hz => ho.degree h hz,
    fun _ hz => ho.hits h hz,ht.valuePrices h⟩
theorem direct (line : LineLaw) (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (hi : Irreducible H) (hs : Small (jetDegree H) (degreeOf 1 H))
    (ha : degreeOf 2 H ≤ 11000) (hb : 1 ≤ b) (he : degreeOf 3 H ≤ b)
    (hc : Counts g Γ H) :
    Γ.card ≤ whole (jetDegree H) (degreeOf 1 H) (2130706433*b+11010+2000000*degreeOf 1 H) := by
  obtain ⟨f,ho⟩ := output_exists h
  obtain ⟨Q,hq,hf,hv,hu,hd,hl⟩ := angular line (bank_transfer h ho) hΓ hi hs ha hc
  have hg := (field_data ho h).mono hΓ
  have hw := all_count hg hq hf hv hu hs hl
  refine hw.trans (whole_mono _ _ ?_)
  unfold seedDegree Soft.Twist.p at hd
  unfold weight
  omega
end Tiny
end Pressure
end Quartz72
end
end

/- IrisLineParts -/
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Line
open Quartz72 Finset MvPolynomial
open scoped Classical
variable {i : Fin 4} {F : Law} {n : ℕ} {d : Fin 4 →₀ ℕ}
def parts (i : Fin 4) : Law →ₐ[XField] Polynomial Law :=
  aeval (fun j => if j = i then Polynomial.X else Polynomial.C (MvPolynomial.X j))
theorem parts_free (hw : degreeOf i F = 0) : parts i F = Polynomial.C F := by
  apply MvPolynomial.hom_congr_vars (f₁:=(parts i).toRingHom)
    (f₂:=(Polynomial.C : Law →+* Polynomial Law)) (p₁:=F) _ _ rfl
  · ext c : 1
    exact (parts i).commutes c
  intro j hj _
  have h : j ≠ i := by rintro rfl;exact mem_vars_iff_degreeOf_ne_zero.mp hj hw
  change parts i (MvPolynomial.X j) = Polynomial.C (MvPolynomial.X j)
  rw [parts,aeval_X,ite_eq_right h]
theorem parts_at (i : Fin 4) (F : Law) :
    (parts i F).eval (MvPolynomial.X i) = F := by
  induction F using MvPolynomial.induction_on with
  | C c => rw [parts_free (degreeOf_C _ _),Polynomial.eval_C]
  | add f g hf hg => rw [map_add,Polynomial.eval_add,hf,hg]
  | mul_X f j hf =>
    rw [map_mul,Polynomial.eval_mul,hf,parts,aeval_X]
    split
    · subst j;rw [Polynomial.eval_X]
    rw [Polynomial.eval_C]
theorem parts_mono (i : Fin 4) (d : Fin 4 →₀ ℕ) (c : XField) :
    parts i (monomial d c) =
      Polynomial.C (monomial (d.erase i) c) * Polynomial.X^(d i) := by
  by_cases h : c = 0
  · rw [h,map_zero,map_zero,map_zero,map_zero,zero_mul]
  have he : d = d.erase i + Finsupp.single i (d i) := by
    ext j;by_cases hj : j = i
    · subst j;simp
    simp [Finsupp.erase_ne hj,hj]
  have hw : degreeOf i (monomial (d.erase i) c) = 0 := by
    rw [degreeOf_monomial_eq _ _ h,Finsupp.erase_same]
  conv_lhs => rw [he,monomial_add_single,map_mul,parts_free hw,map_pow,parts,aeval_X,ite_eq_left rfl]
theorem slot_sum {ι : Type} (s : Finset ι) (p : ι → Polynomial Law) (n : ℕ) :
    (∑ i ∈ s, p i).coeff n = ∑ i ∈ s, (p i).coeff n := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi,sum_insert hi,Polynomial.coeff_add,ih]
theorem parts_support (h : d ∈ ((parts i F).coeff n).support) :
    ∃ e ∈ F.support, e i = n ∧ d = e.erase i := by
  by_contra! hc
  apply mem_support_iff.mp h
  conv_lhs => rw [as_sum F,map_sum,slot_sum,coeff_sum]
  refine sum_eq_zero (fun e he => ?_)
  rw [parts_mono,Polynomial.coeff_C_mul_X_pow]
  split
  next h =>
    rw [coeff_monomial,ite_eq_right]
    exact (hc e he h.symm).symm
  rfl
theorem parts_clean (i : Fin 4) (F : Law) (n : ℕ) :
    degreeOf i ((parts i F).coeff n) = 0 := by
  rw [degreeOf_eq_sup]
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  intro d hd
  obtain ⟨e,_,_,rfl⟩ := parts_support hd
  exact Finsupp.erase_same.le
theorem parts_degree (i : Fin 4) (F : Law) : (parts i F).natDegree ≤ degreeOf i F := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_contra hc
  obtain ⟨d,hd⟩ := support_nonempty.mpr hc
  obtain ⟨e,he,rfl,_⟩ := parts_support hd
  exact hn.not_ge (monomial_le_degreeOf i he)
theorem parts_other (F : Law) (i e : Fin 4) (n : ℕ) :
    degreeOf e ((parts i F).coeff n) ≤ degreeOf e F := by
  apply degreeOf_le_iff.mpr
  intro d hd
  obtain ⟨f,hf,_,rfl⟩ := parts_support hd
  by_cases h : e = i
  · rw [h,Finsupp.erase_same]; omega
  rw [Finsupp.erase_ne h]
  exact monomial_le_degreeOf e hf
variable {P : Law} {e : Fin 4 →₀ ℕ}
theorem parts_at_exp (i : Fin 4) (he : e ∈ P.support) :
    ((parts i P).coeff (e i)).coeff (e.erase i) = P.coeff e := by
  conv_lhs => rw [as_sum P,map_sum,slot_sum,coeff_sum]
  rw [sum_eq_single_of_mem e he]
  · rw [parts_mono,Polynomial.coeff_C_mul_X_pow,ite_eq_left rfl,coeff_monomial,ite_eq_left rfl]
  intro t _ ht
  rw [parts_mono,Polynomial.coeff_C_mul_X_pow]
  split
  next h =>
    rw [coeff_monomial,ite_eq_right]
    intro hh
    apply ht
    ext j
    by_cases hj : j = i
    · subst j;exact h.symm
    simpa only [Finsupp.erase_ne hj] using DFunLike.congr_fun hh j
  rfl
theorem part_exists (i : Fin 4) (hn : P ≠ 0) :
    ((parts i P).coeff (degreeOf i P)) ≠ 0 := by
  obtain ⟨e,he,hw⟩ := Finset.exists_mem_eq_sup P.support (support_nonempty.mpr hn)
    (fun d => d i)
  rw [degreeOf_eq_sup,hw]
  intro h
  apply mem_support_iff.mp he
  rw [← parts_at_exp i he,h]
  rfl
theorem parts_degree_exact (i : Fin 4) (hn : P ≠ 0) :
    (parts i P).natDegree = degreeOf i P :=
  le_antisymm (parts_degree i P) (Polynomial.le_natDegree_of_ne_zero (part_exists i hn))
end Iris71.Line
end
end

/- IrisLineSlice -/
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Line
open Quartz72 Finset MvPolynomial
open scoped Classical
variable {H F J : Law} {i : Fin 4} {a b : XField} {n : ℕ}
variable {T : Type} [Field T] {ρ : Law →+* T} {c d : T}
def specialize (a : XField) : Law →+* Law :=
  (Polynomial.evalRingHom (C a)).comp (parts 0).toRingHom
def atSite (H : Law) (a : XField) (n : ℕ) : Law :=
  specialize a ((parts 1 H).coeff n)
theorem spec_C (a b : XField) : specialize a (C b) = C b :=
  by rw [specialize,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom,parts_free (degreeOf_C ..),Polynomial.coe_evalRingHom,Polynomial.eval_C]
theorem spec_X (a : XField) (j : Fin 4) :
    specialize a (MvPolynomial.X j) = if j = 0 then C a else MvPolynomial.X j := by
  by_cases h : j = 0 <;> simp [specialize,parts,h]
theorem spec_degree (a : XField) (i : Fin 4) (H : Law) :
    degreeOf i (specialize a H) ≤ if i = 0 then 0 else degreeOf i H := by
  change degreeOf i ((parts 0 H).eval _) ≤ _
  rw [Polynomial.eval_eq_sum_range]
  refine (degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun k _ =>
    (degreeOf_mul_le ..).trans ?_)
  rw [← map_pow,degreeOf_C,add_zero]
  split
  next h => subst i; exact (parts_clean ..).le
  exact parts_other ..
theorem site_free (H : Law) (a : XField) (n : ℕ) :
    degreeOf 0 (atSite H a n) = 0 ∧ degreeOf 1 (atSite H a n) = 0 := by
  unfold atSite
  exact ⟨Nat.eq_zero_of_le_zero (spec_degree _ 0 _),
    Nat.eq_zero_of_le_zero ((spec_degree _ 1 _).trans_eq (by simp [parts_clean]))⟩
theorem site_height (H : Law) (a : XField) (n : ℕ) :
    degreeOf 2 (atSite H a n) ≤ degreeOf 2 H :=
  (spec_degree a 2 _).trans (by rw [ite_eq_right (by decide)]; exact parts_other ..)
theorem somewhere {P : Polynomial Law} (hp : P ≠ 0) : ∃ a : XField, P.eval (C a) ≠ 0 := by
  by_contra! h
  apply hp
  apply Polynomial.eq_zero_of_infinite_isRoot
  let _ : Infinite XField := Infinite.of_injective _ (RatFunc.algebraMap_injective K1_14.L)
  exact (Set.infinite_range_of_injective
    (C_injective _ _ : Function.Injective (C : XField →+* Law))).mono (by
      rintro _ ⟨a,rfl⟩;exact h a)
theorem two_sites (hn : H ≠ 0) (hy : degreeOf 1 H = 3) :
    ∃ a b : XField, b ≠ a ∧ atSite H a 3 ≠ 0 ∧ atSite H b 3 ≠ 0 := by
  let P := parts 0 ((parts 1 H).coeff 3)
  have hp : P ≠ 0 := by
    intro h
    apply part_exists 1 hn
    rw [hy,←parts_at 0 ((parts 1 H).coeff 3),show parts 0 _ = 0 from h,Polynomial.eval_zero]
  obtain ⟨a,ha⟩ := somewhere hp
  obtain ⟨b,hb⟩ := somewhere (mul_ne_zero hp (Polynomial.X_sub_C_ne_zero (C a)))
  rw [Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C] at hb
  exact ⟨a,b,fun h => sub_ne_zero.mp (right_ne_zero_of_mul hb) (congrArg C h),ha,
    left_ne_zero_of_mul hb⟩
end Iris71.Line
end
end

/- IrisLineStem -/
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Line
open Quartz72 Finset MvPolynomial
open scoped Classical
variable {H F J : Law} {i : Fin 4} {a b : XField} {n : ℕ}
variable {T : Type} [Field T] {ρ : Law →+* T} {c d : T}
def rootAt (ρ : Law →+* T) (a : XField) (c d : T) := c * ρ (C a) + d
def lineMap (ρ : Law →+* T) (v w : T) : Law →+* T :=
  eval₂Hom (ρ.comp MvPolynomial.C)
    ![v,w,ρ (MvPolynomial.X 2),ρ (MvPolynomial.X 3)]
theorem specialize_eval (ρ : Law →+* T) (a : XField) (w : T) (H : Law) :
    (parts 1 H).eval₂ (ρ.comp (specialize a)) w = lineMap ρ (ρ (C a)) w H := by
  have he : (Polynomial.eval₂RingHom (ρ.comp (specialize a)) w).comp
      (parts 1).toRingHom = lineMap ρ (ρ (C a)) w := by
    ext i
    · simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
        parts_free (degreeOf_C ..),Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,spec_C,
        lineMap,eval₂Hom_C]
    fin_cases i <;> simp [lineMap,parts,spec_X]
  exact DFunLike.congr_fun he H
def stem (H : Law) (a : XField) (i j : Fin 3) : Law :=
  if i = 2 then -atSite H a j else if j.val = i.val+1 then atSite H a 3 else 0
theorem stem_eval (hy : degreeOf 1 H = 3)
    (h : ∀ u : T, lineMap ρ u (c*u+d) H = 0) (a : XField) (i : Fin 3) :
    (∑ j : Fin 3, ρ (stem H a i j) * (rootAt ρ a c d)^j.val) =
      ρ (atSite H a 3) * rootAt ρ a c d * (rootAt ρ a c d)^i.val := by
  have hh := h (ρ (C a))
  rw [← specialize_eval,Polynomial.eval₂_eq_sum_range' _ (n:=4)
    ((parts_degree 1 H).trans_lt (by omega))] at hh
  change (∑ j ∈ range 4, ρ (atSite H a j) * (rootAt ρ a c d)^j) = 0 at hh
  rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_zero] at hh
  fin_cases i <;> simp [Fin.sum_univ_three,stem]
  · ring
  · linear_combination -hh
end Iris71.Line
end
end

/- IrisLineMatrix -/
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Line
open Quartz72 Finset MvPolynomial
open scoped Classical
variable {H F J : Law} {i : Fin 4} {a b : XField} {n : ℕ}
variable {T : Type} [Field T] {ρ : Law →+* T} {c d : T}
abbrev Pair := Fin 3 × Fin 3
def lead (H : Law) (a b : XField) :=
  (C b-C a) * atSite H a 3 * atSite H b 3
def side (H : Law) (a b : XField) (i j : Pair) : Law :=
  if j.2 = i.2 then (C b-MvPolynomial.X 0)*atSite H b 3*stem H a i.1 j.1 else 0
def traceAt (H : Law) (a b : XField) (i j : Pair) :=
  side H a b i j - side H b a i.swap j.swap
def block (H : Law) (a b : XField) : Matrix Pair Pair Law :=
  Matrix.of fun i j => (if j = i then lead H a b * MvPolynomial.X 1 else 0) - traceAt H a b i j
def pairVec (u v : T) (i : Pair) := u^i.1.val * v^i.2.val
theorem side_sum (ρ : Law →+* T) (u v : T) (H : Law) (a b : XField) (i : Pair) :
    ∑ j : Pair, ρ (side H a b i j) * pairVec u v j =
      (ρ (C b)-ρ (MvPolynomial.X 0))*ρ (atSite H b 3)*
      (∑ j : Fin 3, ρ (stem H a i.1 j)*u^j.val)*v^i.2.val := by
  rw [Fintype.sum_prod_type,Finset.mul_sum,Finset.sum_mul]
  apply sum_congr rfl
  intro j _
  simp [side,pairVec,ite_mul,apply_ite]
  ring
theorem swap_sum (ρ : Law →+* T) (u v : T) (H : Law) (a b : XField) (i : Pair) :
    ∑ j : Pair, ρ (side H b a i.swap j.swap) * pairVec u v j =
    ∑ j : Pair, ρ (side H b a i.swap j) * pairVec v u j := by
  rw [← Equiv.sum_comp (Equiv.prodComm (Fin 3) (Fin 3))
    (fun j : Pair => ρ (side H b a i.swap j) * pairVec v u j)]
  apply sum_congr rfl
  intro j _
  simp [pairVec,mul_comm]
theorem vanish (hy : degreeOf 1 H = 3) (a b : XField)
    (h : OnLine H ρ) : ρ (block H a b).det = 0 := by
  obtain ⟨c,d,he,h⟩ := h
  have hs (w : XField) := stem_eval (ρ:=ρ) (c:=c) (d:=d) hy h w
  let s := rootAt ρ a c d
  let t := rootAt ρ b c d
  rw [RingHom.map_det,← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨pairVec s t,fun h => ?_,?_⟩
  · have hh := congrFun h (0,0)
    simp [pairVec] at hh
  ext i
  simp only [Matrix.mulVec,dotProduct,RingHom.mapMatrix_apply,Matrix.map_apply,
    block,Matrix.of_apply,traceAt,map_sub,sub_mul,sum_sub_distrib,Pi.zero_apply]
  rw [swap_sum,side_sum,side_sum]
  have hb : (∑ j : Pair, ρ (if j = i then lead H a b * MvPolynomial.X 1 else 0)*pairVec s t j)
      = ρ (lead H a b * MvPolynomial.X 1)*pairVec s t i := by simp [ite_mul,apply_ite]
  rw [hb]
  change _ - (_ * (∑ j : Fin 3, ρ (stem H a i.1 j)*s^j.val)*_ -
     _ * (∑ j : Fin 3, ρ (stem H b i.swap.1 j)*t^j.val)*_) = 0
  rw [show (∑ j : Fin 3, ρ (stem H a i.1 j)*s^j.val) = ρ (atSite H a 3)*s*s^i.1.val
        from hs a i.1,
      show (∑ j : Fin 3, ρ (stem H b i.swap.1 j)*t^j.val) = ρ (atSite H b 3)*t*t^i.swap.1.val
        from hs b i.swap.1]
  simp only [lead,map_mul,map_sub,he,pairVec,s,t,rootAt,Prod.fst_swap,Prod.snd_swap]
  ring
end Iris71.Line
end
end

/- IrisLineDegree -/
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Line
open Quartz72 Finset MvPolynomial
open scoped Classical
variable {H F J : Law} {i : Fin 4} {a b : XField} {n : ℕ}
variable {T : Type} [Field T] {ρ : Law →+* T} {c d : T}
variable {x y s x' y' s' : ℕ}
structure Cap (H : Law) (x y s : ℕ) : Prop where
  jet : jetDegree H ≤ x
  slope : degreeOf 1 H ≤ y
  tag : degreeOf 2 H ≤ s
theorem Cap.of_degrees (hx : degreeOf 0 H ≤ x) (hy : degreeOf 1 H ≤ y)
    (hs : degreeOf 2 H ≤ s) : Cap H (x+y) y s :=
  ⟨jetDegree_le fun d hd => Nat.add_le_add (degreeOf_le_iff.mp hx _ hd)
    (degreeOf_le_iff.mp hy _ hd),hy,hs⟩
theorem Cap.relax (h : Cap H x y s) (hx : x ≤ x') (hy : y ≤ y') (hs : s ≤ s') :
    Cap H x' y' s' := ⟨h.jet.trans hx,h.slope.trans hy,h.tag.trans hs⟩
theorem Cap.C (a : XField) : Cap (MvPolynomial.C a) 0 0 0 :=
  Cap.of_degrees (degreeOf_C ..).le (degreeOf_C ..).le (degreeOf_C ..).le
theorem Cap.zero (x y s : ℕ) : Cap 0 x y s := by
  rw [←map_zero (MvPolynomial.C : XField →+* Law)]
  exact (Cap.C _).relax (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
theorem Cap.sub (h : Cap H x y s) (g : Cap F x y s) : Cap (H-F) x y s := by
  refine ⟨jetDegree_le ?_,(degreeOf_sub_le ..).trans (max_le h.slope g.slope),
    (degreeOf_sub_le ..).trans (max_le h.tag g.tag)⟩
  intro d hd
  rcases mem_union.mp (support_sub _ _ _ hd) with hh|hh
  · exact (jet_index hh).trans h.jet
  exact (jet_index hh).trans g.jet
theorem Cap.mul (h : Cap H x y s) (g : Cap F x' y' s') :
    Cap (H*F) (x+x') (y+y') (s+s') :=
  ⟨(weightedTotalDegree_mul_le ..).trans (Nat.add_le_add h.jet g.jet),
   (degreeOf_mul_le ..).trans (Nat.add_le_add h.slope g.slope),
   (degreeOf_mul_le ..).trans (Nat.add_le_add h.tag g.tag)⟩
theorem Cap.sum {ι : Type} {t : Finset ι} {f : ι → Law}
    (h : ∀ i ∈ t, Cap (f i) x y s) : Cap (∑ i ∈ t, f i) x y s := by
  refine ⟨jetDegree_le ?_,(degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun i hi =>
    (h i hi).slope),(degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun i hi => (h i hi).tag)⟩
  intro d hd
  obtain ⟨i,hi,he⟩ := mem_biUnion.mp (support_sum hd)
  exact (jet_index he).trans (h i hi).jet
theorem Cap.prod {ι : Type} (t : Finset ι) {f : ι → Law}
    (h : ∀ i, Cap (f i) x y s) :
    Cap (∏ i ∈ t, f i) (x*t.card) (y*t.card) (s*t.card) := by
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty,card_empty,Nat.mul_zero]
    simpa only [map_one] using Cap.C 1
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi,card_insert_of_notMem hi,Nat.mul_succ,Nat.mul_succ,Nat.mul_succ,
      mul_comm]
    exact ih.mul (h i)
theorem site_cap (hh : degreeOf 2 H ≤ 11000) (a : XField) (n : ℕ) :
    Cap (atSite H a n) 0 0 11000 :=
  Cap.of_degrees (site_free ..).1.le (site_free ..).2.le ((site_height ..).trans hh)
theorem stem_cap (hh : degreeOf 2 H ≤ 11000) (a : XField) (i j : Fin 3) :
    Cap (stem H a i j) 0 0 11000 := by
  unfold stem
  split
  · rw [←zero_sub];exact (Cap.zero ..).sub (site_cap hh ..)
  split
  · exact site_cap hh ..
  exact Cap.zero ..
theorem lead_cap (hh : degreeOf 2 H ≤ 11000) (a b : XField) :
    Cap (lead H a b) 0 0 22000 :=
  (((Cap.C b).sub (Cap.C a)).mul (site_cap hh ..)).mul (site_cap hh ..)
theorem side_cap (hh : degreeOf 2 H ≤ 11000) (a b : XField) (i j : Pair) :
    Cap (side H a b i j) 1 0 22000 := by
  have hx : Cap (MvPolynomial.X 0) 1 0 0 :=
    Cap.of_degrees (degreeOf_X_self 0).le (degreeOf_X_of_ne (by decide)).le
      (degreeOf_X_of_ne (by decide)).le
  unfold side
  split
  · exact ((((Cap.C b).relax (by decide) le_rfl le_rfl).sub hx).mul
      (site_cap hh ..)).mul (stem_cap hh ..)
  exact Cap.zero ..
theorem trace_cap (hh : degreeOf 2 H ≤ 11000) (a b : XField) (i j : Pair) :
    Cap (traceAt H a b i j) 1 0 22000 :=
  (side_cap hh ..).sub (side_cap hh ..)
theorem block_cap (hh : degreeOf 2 H ≤ 11000) (a b : XField) (i j : Pair) :
    Cap (block H a b i j) 1 1 22000 := by
  have hy : Cap (MvPolynomial.X 1) 1 1 0 :=
    Cap.of_degrees (degreeOf_X_of_ne (by decide)).le (degreeOf_X_self 1).le
      (degreeOf_X_of_ne (by decide)).le
  rw [block,Matrix.of_apply]
  refine Cap.sub ?_ ((trace_cap hh ..).relax le_rfl (by decide) le_rfl)
  split
  · exact (lead_cap hh ..).mul hy
  exact Cap.zero ..
end Iris71.Line
end
end

/- IrisLineDet -/
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Line
open Quartz72 Finset MvPolynomial
open scoped Classical
variable {H F J : Law} {i : Fin 4} {a b : XField} {n : ℕ}
variable {T : Type} [Field T] {ρ : Law →+* T} {c d : T}
variable {x y s x' y' s' : ℕ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem integer_cap (z : ℤ) : Cap (z:Law) 0 0 0 := by
  simpa only [map_intCast] using Cap.C (z:XField)
theorem det_cap {M : Matrix ι ι Law} (h : ∀ i j, Cap (M i j) 1 1 22000) :
    Cap M.det (Fintype.card ι) (Fintype.card ι) (22000*Fintype.card ι) := by
  rw [Matrix.det_apply']
  apply Cap.sum
  intro σ _
  simpa only [card_univ,Nat.one_mul,Nat.zero_add] using
    (integer_cap (Equiv.Perm.sign σ)).mul
      (Cap.prod (f:=fun i => M (σ i) i) univ (fun i => h _ _))
theorem diagonal_degree {M : Matrix ι ι Law}
    (hd : ∀ i, degreeOf 1 (M i i) = 1) (hoff : ∀ i j, i ≠ j → degreeOf 1 (M i j) = 0) :
    degreeOf 1 M.det = Fintype.card ι := by
  have hne (i : ι) : M i i ≠ 0 := by
    intro h
    have := hd i
    rw [h,degreeOf_zero] at this
    contradiction
  have he : degreeOf 1 (∏ i, M i i) = Fintype.card ι := by
    rw [degreeOf_prod_eq _ _ (fun i _ => hne i)]
    simp [hd]
  let term (σ : Equiv.Perm ι) := ((Equiv.Perm.sign σ : ℤ) : Law) * ∏ i, M (σ i) i
  have h₁ : degreeOf 1 (term 1) = Fintype.card ι := by simpa [term] using he
  have hp (σ : Equiv.Perm ι) (hs : σ ≠ 1) :
      degreeOf 1 (term σ) < Fintype.card ι := by
    have hx := (integer_cap (Equiv.Perm.sign σ : ℤ)).slope
    unfold term
    apply (degreeOf_mul_le ..).trans_lt
    rw [Nat.eq_zero_of_le_zero hx,zero_add]
    refine (degreeOf_prod_le ..).trans_lt ?_
    have hh : ∑ i : ι, degreeOf 1 (M (σ i) i) < ∑ _ : ι, 1 := by
      apply sum_lt_sum
      · intro i _
        by_cases h : σ i = i
        · rw [h,hd]
        rw [hoff _ _ h];decide
      obtain ⟨i,hi⟩ : ∃ i, σ i ≠ i := by
        by_contra! hh
        exact hs (Equiv.ext hh)
      exact ⟨i,mem_univ _,by rw [hoff _ _ hi];decide⟩
    simpa using hh
  by_cases hn : Nonempty ι
  · have hpos : 0 < Fintype.card ι := Fintype.card_pos
    have ht : degreeOf 1 (∑ σ ∈ univ.erase (1:Equiv.Perm ι), term σ) < degreeOf 1 (term 1) := by
      rw [h₁]
      refine (degreeOf_sum_le ..).trans_lt (lt_of_le_of_lt ?_ (show Fintype.card ι-1 < Fintype.card ι by omega))
      exact Finset.sup_le fun σ hs => Nat.le_sub_one_of_lt (hp σ (mem_erase.mp hs).1)
    rw [Matrix.det_apply']
    change degreeOf 1 (∑ σ, term σ) = _
    rw [← add_sum_erase _ _ (mem_univ (1:Equiv.Perm ι)),degreeOf_add_eq_of_degreeOf_lt ht,h₁]
  let _ : IsEmpty ι := not_nonempty_iff.mp hn
  simp
theorem lead_ne (ha : atSite H a 3 ≠ 0) (hb : atSite H b 3 ≠ 0) (hab : b ≠ a) :
    lead H a b ≠ 0 :=
  mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (fun h => hab (C_injective _ _ h))) ha) hb
theorem block_degree (hh : degreeOf 2 H ≤ 11000)
    (ha : atSite H a 3 ≠ 0) (hb : atSite H b 3 ≠ 0) (hab : b ≠ a) :
    degreeOf 1 (block H a b).det = 9 := by
  rw [show 9 = Fintype.card Pair by simp [Pair]]
  apply diagonal_degree
  · intro i
    rw [block,Matrix.of_apply,ite_eq_left rfl,sub_eq_add_neg]
    have hl : degreeOf 1 (lead H a b * MvPolynomial.X 1) = 1 := by
      rw [degreeOf_mul_eq (lead_ne ha hb hab) (X_ne_zero _),
        Nat.eq_zero_of_le_zero (lead_cap hh a b).slope,degreeOf_X_self]
    rw [degreeOf_add_eq_of_degreeOf_lt,hl]
    rw [degreeOf_neg,hl]
    exact (trace_cap hh ..).slope.trans_lt (by decide)
  intro i j h
  rw [block,Matrix.of_apply,ite_eq_right h.symm,zero_sub,degreeOf_neg]
  exact Nat.eq_zero_of_le_zero (trace_cap hh ..).slope
end Iris71.Line
end
end

/- IrisLineReady -/
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Line
open Quartz72 Finset MvPolynomial
open scoped Classical
variable {H F J : Law} {i : Fin 4} {a b : XField} {n : ℕ}
variable {T : Type} [Field T] {ρ : Law →+* T} {c d : T}
theorem slope_le_jet (H : Law) : degreeOf 1 H ≤ jetDegree H :=
  degreeOf_le_iff.mpr fun e he => (Nat.le_add_left _ _).trans (jet_index he)
theorem exceeds (hx : jetDegree H = 5) (hy : degreeOf 1 H = 3)
    (ht : jetDegree F ≤ 9) (hu : degreeOf 1 F = 9) : ¬ H ∣ F := by
  have hn : F ≠ 0 := by rintro rfl; simp at hu
  rintro ⟨Q,rfl⟩
  have hh := left_ne_zero_of_mul hn
  have hq := right_ne_zero_of_mul hn
  have he : jetDegree (H*Q) = jetDegree H + jetDegree Q :=
    weightedTotalDegree_mul _ H Q hh hq
  rw [degreeOf_mul_eq hh hq] at hu
  have hs := slope_le_jet Q
  omega
theorem line_law : Quartz72.LineLaw := by
  intro H hi hx hy hh
  obtain ⟨a,b,hab,ha,hb⟩ := two_sites hi.ne_zero hy
  have hc := det_cap (block_cap hh a b)
  rw [show Fintype.card Pair = 9 by simp [Pair]] at hc
  have hd := block_degree hh ha hb hab
  refine ⟨_,exceeds hx hy hc.jet hd,hd.trans_le (by decide),hc.tag.trans (by decide),?_⟩
  intro T _ ρ h
  exact vanish hy a b h
end Iris71.Line
end
end

end
end
end

section
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z h k c e n lo hi : ℕ}
namespace Rule
def p4200 : Rule := ⟨4,2,0,158792,69,15,51,26,0,268000,⟨57586000,29400000,0⟩,⟨42900000,30576000,0⟩⟩
theorem p4200_ok : p4200.Checked 100000 := by
  apply by_tests
  · unfold regular; decide +kernel
  · decide +kernel
  · decide +kernel
def p4201 : Rule := ⟨4,2,0,158792,69,15,51,26,268001,786434,⟨88036000,14175000,0⟩,⟨74568000,14742000,0⟩⟩
theorem p4201_ok : p4201.Checked 100000 := by
  apply by_tests
  · unfold regular; decide +kernel
  · decide +kernel
  · decide +kernel
def p4210 : Rule := ⟨4,2,1,158792,69,15,51,26,0,289865,⟨73161000,28700000,0⟩,⟨59098000,29848000,0⟩⟩
theorem p4210_ok : p4210.Checked 100000 := by
  apply by_tests
  · unfold regular; decide +kernel
  · decide +kernel
  · decide +kernel
def p4211 : Rule := ⟨4,2,1,158792,69,15,51,26,289866,655361,⟨87336000,14525000,14175000⟩,⟨73840000,15106000,14742000⟩⟩
theorem p4211_ok : p4211.Checked 100000 := by
  apply by_tests
  · unfold regular; decide +kernel
  · decide +kernel
  · decide +kernel
def p4220 : Rule := ⟨4,2,2,158792,69,15,51,26,0,280000,⟨88386000,28000000,0⟩,⟨74932000,29120000,0⟩⟩
theorem p4220_ok : p4220.Checked 100000 := by
  apply by_tests
  · unfold regular; decide +kernel
  · decide +kernel
  · decide +kernel
def p4221 : Rule := ⟨4,2,2,158792,67,16,50,26,385000,524288,⟨115271000,375000,14250000⟩,⟨102856000,390000,14820000⟩⟩
theorem p4221_ok : p4221.Checked 100000 := by
  apply by_tests
  · unfold regular; decide +kernel
  · decide +kernel
  · decide +kernel
end Rule
theorem choose42 (hgap : ¬(a = 2 ∧ 280000 < x ∧ x < 385000)) (ha : a+2 ≤ 4) (hx : x ≤ limit 4 2 a) :
    ∃ R : Rule, R.Checked 100000 ∧ R.d = 4 ∧ R.y = 2 ∧ R.a = a ∧ R.cap = 158792 ∧ R.lo ≤ x ∧ x ≤ R.hi := by
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl|rfl|rfl
  · by_cases h : x ≤ 268000
    · exact ⟨_,Rule.p4200_ok,rfl,rfl,rfl,rfl,Nat.zero_le _,h⟩
    exact ⟨_,Rule.p4201_ok,rfl,rfl,rfl,rfl,Nat.lt_of_not_ge h,hx⟩
  · by_cases h : x ≤ 289865
    · exact ⟨_,Rule.p4210_ok,rfl,rfl,rfl,rfl,Nat.zero_le _,h⟩
    exact ⟨_,Rule.p4211_ok,rfl,rfl,rfl,rfl,Nat.lt_of_not_ge h,hx⟩
  · by_cases h : x ≤ 280000
    · exact ⟨_,Rule.p4220_ok,rfl,rfl,rfl,rfl,Nat.zero_le _,h⟩
    exact ⟨_,Rule.p4221_ok,rfl,rfl,rfl,rfl,(by change 385000 ≤ x; omega),hx⟩
end Tiny
end Pressure
end Quartz72
end
end
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z h k c e n lo hi : ℕ}

open Germ
theorem pure_67 {D : I → ℕ} (T : ∀ i, Chip f Γ (A i) E (D i)) (hg : GridData A f Γ)
    (hD : ∀ i, D i ≤ 2) (hf : 2000000 ≤ E) (hc : 158792 ≤ ∑ i, D i) :
    Γ.card ≤ 100000*E := by
  have hs : ∀ r ≤ 2, pureSite r 339 67 37 15 ≤ 238317+271985*r := by
    intro r hr
    interval_cases r <;> decide +kernel
  have ht := residual_price (n := 80020) T hg hD hf (by decide) (by decide) hs
    (by decide +kernel) (by decide) (by decide +kernel) (by decide) hc
  omega
namespace Sixth
def need (j : ℕ) := 52 + (if 6 ≤ j then 8 else 0)
def base (q : I → ℕ) : Board := ⟨4,2,72,15,fun i => need (q i)⟩
def liftHeight (q : I → ℕ) := 9261880 + 8*cnt q 6

theorem slots {j : ℕ} (hj : j ≤ 6) :
    23*area 72 15 (need j) ≤ 22*area 68 13 (need j-j) +
      90707 + 17267*cost 2 2 j + (if 6 ≤ j then 43760 else 0) ∧
    23*area 72 15 (need j) ≤ 23*area 68 13 (need j-j) +
      74796 + 20263*cost 2 2 j + (if 6 ≤ j then 36984 else 0) ∧
    area 72 15 (need j)+area 68 13 (need j-j) ≤ 44283 ∧
    (if 6 ≤ j then 2 else 0) ≤ rho 4 2 j := by
  interval_cases j <;> decide +kernel

theorem fees (hq : ∀ i, q i ≤ 6) (hc : ∑ i, cost 2 2 (q i) ≤ x)
    (hr : ∑ i, rho 4 2 (q i) ≤ 158792) :
    23*(base q).fullFee ≤ 22*(base q).subFee q +
      (262144*90707+17267*x) + 43760*cnt q 6 ∧
    23*(base q).fullFee ≤ 23*(base q).subFee q +
      (262144*74796+20263*x) + 36984*cnt q 6 ∧
    (base q).fullFee+(base q).subFee q ≤ 262144*44283 ∧
    cnt q 6 ≤ 79396 := by
  have h₁ := sum_le_sum (s := univ) fun i _ => (slots (hq i)).1
  have h₂ := sum_le_sum (s := univ) fun i _ => (slots (hq i)).2.1
  have h₃ := sum_le_sum (s := univ) fun i _ => (slots (hq i)).2.2.1
  have h₄ := sum_le_sum (s := univ) fun i _ => (slots (hq i)).2.2.2
  simp only [sum_add_distrib,← mul_sum,← sum_filter,sum_const,smul_eq_mul,card_univ,
    IRSProfile.card_index] at h₁ h₂ h₃ h₄
  simp only [Board.fullFee,Board.subFee,base,cnt,Nat.reduceSub]
  omega

theorem bottom (q : I → ℕ) :
    4268576592 + 1048*8*cnt q 6 ≤ layers 72 15 (liftHeight q) := by
  have h := Miss.layer_floor 72 15 (liftHeight q)
  rw [show cols 72 15 = 1048 by decide +kernel,
    show weights 72 15 = 41488 by decide +kernel] at h
  unfold d₀ at h
  unfold liftHeight at *
  omega

theorem top (hlo : 280000 ≤ x) (hhi : x ≤ 385000) (h : 4*d₀+x ≤ ht P) (hn₀ : cnt q 6 ≤ 79396) :
    layers 68 13 (liftHeight q-ht P) ≤ 3072201720 + 847*(8*cnt q 6+(385000-x)) := by
  let n := 8*cnt q 6+(385000-x)
  have hn : n ≤ 740168 := by unfold n;omega
  have hstep : (740168-n+n)*(740168-n) = (740168-n)*740168+n*0 := by
    rw [Nat.sub_add_cancel hn,mul_zero,add_zero,mul_comm]
  have hs := layers_line 68 13 9092764 0 hstep
  rw [Nat.sub_add_cancel hn,show layers 68 13 (9092764-(0+740168)) = 3072201720
      by decide +kernel,
    show layers 68 13 (9092764-(0+0)) = 3698982420 by decide +kernel] at hs
  refine (layers_mono (show liftHeight q-ht P ≤ 9092764-(0+(740168-n)) from ?_)).trans ?_
  · unfold liftHeight
    unfold d₀ at h
    dsimp [n]
    omega
  · dsimp [n] at *
    omega

theorem room_price (hq : ∀ i, q i ≤ 6) (hc : ∑ i, cost 2 2 (q i) ≤ x)
    (hr : ∑ i, rho 4 2 (q i) ≤ 158792) (hx : 4*d₀+x ≤ ht P) (hlo : 280000 ≤ x) (hhi : x ≤ 385000)
    (he : degreeOf 3 P ≤ E) (hE : 2000000 ≤ E) :
    (23*E-degreeOf 3 P)*layers 68 13 (liftHeight q-ht P) + (23*E+72)*(base q).fullFee <
      23*E*layers 72 15 (liftHeight q) + (23*E-degreeOf 3 P-72)*(base q).subFee q := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := fees hq hc hr
  have h₅ := bottom q
  have h₆ := top hlo hhi hx h₄
  exact mix_width (c := 4000000) he (by decide) hE (by omega) (by omega) (by omega)

def loss (A : I → Frame) (f : Polynomial L) (z : L) (q : I → ℕ) :=
  (univ.filter fun i => 6 ≤ q i ∧ ¬(A i).hit f z).card

theorem filter_price (hg : GridData A f Γ) (hi : Irreducible P)
    (hu : jdeg P = 4) (hv : degreeOf 1 P = 2)
    (he : degreeOf 3 P+4 ≤ E) (hE : 2000000 ≤ E)
    (hh : Exact A P q) (hz : Solves f Γ P) :
    ∃ Δ ⊆ Γ, Γ.card ≤ Δ.card + 6013*E ∧
      ∀ z ∈ Δ, loss A (f z) (label z) q ≤ 435 := by
  let R (z : K) (i : I) := 6 ≤ q i ∧ ¬(A i).hit (f z) (label z)
  let Δ := Γ.filter fun z => ¬435 < (univ.filter (R z)).card
  have bound (i : I) : (Γ.filter fun z => R z i).card ≤ 10*E := by
    by_cases hq : 6 ≤ q i
    · obtain ⟨C⟩ := make_chip hi hu.le hv (by decide) he hz
        ((pow_dvd_pow _ hq).trans (hh.vanish i))
      have h₀ : degreeOf 0 C.W = 0 := Nat.eq_zero_of_le_zero C.valCap
      have hJ : jdeg C.W = 0 := by
        apply Nat.eq_zero_of_le_zero
        refine jdeg_le.mpr fun e he' => ?_
        have h₁ := (le_degreeOf_of_mem_support 0 he').trans h₀.le
        have h₂ := (le_degreeOf_of_mem_support 1 he').trans C.freeV.le
        omega
      have hH : ht C.W ≤ 0 := by
        refine ht_le.mpr fun e he' => ?_
        have h₁ := (jdeg_index he').trans hJ.le
        have h₂ := (le_degreeOf_of_mem_support 2 he').trans C.freeX.le
        unfold grade
        rw [Nat.eq_zero_of_le_zero h₁, mul_zero, zero_add]
        exact h₂
      have sol : Solves f (Γ.filter fun z => R z i) C.W := by
        intro z hz'
        obtain ⟨hz',_,hm⟩ := mem_filter.mp hz'
        have hd := C.miss z hz' (by decide) hm
        rw [sample_fixed hJ _ (f z)] at hd
        by_contra hn
        have hl := (Polynomial.natDegree_le_of_dvd hd hn).trans
          ((sample_degree (hg.degree z hz') (label z) C.W).trans hH)
        rw [Polynomial.natDegree_X] at hl
        omega
      have hs := hg.values (filter_subset ..) C.nonzero C.freeV
        (show degreeOf 0 C.W ≤ 2 by omega) C.seed (by decide) (by decide) sol
      omega
    · simp [R,hq]
  refine ⟨Δ,filter_subset ..,?_,fun z hz' => le_of_not_gt (mem_filter.mp hz').2⟩
  have ht := charge_generic Γ R (m := 435) bound
  rw [IRSProfile.card_index] at ht
  have hsize : (Γ.filter fun z => 435 < (univ.filter (R z)).card).card + Δ.card =
      Γ.card := card_filter_add_card_filter_not _
  omega

theorem credit {F : Polynomial L} {z : L} (hs : target ≤ score A F z)
    (hl : loss A F z q ≤ 435) :
    liftHeight q ≤ ∑ i, if (A i).hit F z then (base q).need i else 0 := by
  have h (i : I) :
      (if (A i).hit F z then 52 else 0)+(if 6 ≤ q i then 8 else 0) =
      (if (A i).hit F z then (base q).need i else 0) +
        (if 6 ≤ q i ∧ ¬(A i).hit F z then 8 else 0) := by
    by_cases h₁ : (A i).hit F z <;> by_cases h₂ : 6 ≤ q i <;> simp [base,need,h₁,h₂]
  have ht := sum_congr (s₁ := univ) (s₂ := univ) rfl fun i _ => h i
  simp only [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_one] at ht ⊢
  unfold liftHeight cnt
  unfold target score at hs
  unfold loss at hl
  omega

theorem price (hg : GridData A f Γ) (hi : Irreducible P)
    (hu : jdeg P = 4) (hv : degreeOf 1 P = 2)
    (he : degreeOf 3 P+4 ≤ E) (hE : 2000000 ≤ E)
    (hh : Exact A P q) (hz : Solves f Γ P) (hq : ∀ i, q i ≤ 6)
    (hr : ∑ i, rho 4 2 (q i) ≤ 158792) (hx : 4*d₀+x ≤ ht P) (hlo : 280000 ≤ x) (hhi : x ≤ 385000)
    (hc : ∑ i, cost 2 2 (q i) ≤ x) :
    Γ.card ≤ 100000*E := by
  obtain ⟨Δ,hΔ,hpay,hgood⟩ := filter_price hg hi hu hv he hE hh hz
  have hp : (base q).regular := ⟨by change 4 ≤ 72; decide,by change 2 ≤ 15; decide⟩
  have he' : degreeOf 3 P ≤ E := by omega
  obtain ⟨Q,hQ,hnd,ht⟩ := train_flex (p := base q) (S := 23*E) (h := liftHeight q)
    hp hi.ne_zero hu hv hh (room_price hq hc hr hx hlo hhi he' hE)
  have hne : Q ≠ 0 := fun hzero => hnd (hzero ▸ dvd_zero _)
  obtain ⟨h₀,h₁,hz',hH⟩ := box_caps hQ hne
  have hxy : 2 ≤ 4 := by decide
  have hv' : degreeOf 1 Q ≤ 15 := h₁
  have hu' : jdeg Q ≤ 72 := h₀
  have heQ : degreeOf 3 Q ≤ 23*E := hz'.le
  have hsol : Solves f Δ (Syl.mat P Q 15 2).det := by
    intro z h
    refine Syl.det_zero _ (by decide) hv.le hv' (hz z (hΔ h)) ?_
    by_contra hn
    have hf := degree_floor hg.injective (hg.degree z (hΔ h)) hn
      (fun i => if (A i).hit (f z) (label z) then (base q).need i else 0) (by
        intro i
        split
        · rename_i hit
          obtain ⟨M,hM⟩ := ht i
          have hd := (A i).contact_at hit hM
          rw [map_sub,map_mul,hz z (hΔ h),zero_mul,sub_zero] at hd
          exact hd
        · rw [pow_zero]; exact one_dvd _)
    exact hH.not_ge ((credit (hg.hits z (hΔ h)) (hgood z h)).trans hf)
  have hb := hg.values hΔ (Syl.det_ne hi hv (by decide) hv' hnd) (Syl.degree_V ..)
    (Syl.degree_U hu hu' hxy) (Syl.degree_Z he' heQ) (by decide) (by decide) hsol
  omega
end Sixth

theorem pair42 (hg : GridData A f Γ) (hi : Irreducible P) (hu : jdeg P = 4)
    (hv : degreeOf 1 P = 2) (he : degreeOf 3 P + 4 ≤ E) (hE : 2000000 ≤ E)
    (hz : Solves f Γ P) : Γ.card ≤ 100000*E := by
  by_cases hs : Γ.card ≤ 10*E+30
  · omega
  obtain ⟨q,hq,hh⟩ := exact_profile A hi hu.le (by omega)
  rw [hv] at hq
  rcases le_total 158792 (∑ i, rho 4 2 (q i)) with hr|hr
  · let D i := rho 4 2 (q i)
    let T : ∀ i, Chip f Γ (A i) E (D i) := fun i =>
      Classical.choice (make_chip hi hu.le hv (by decide) he hz (hh.vanish i))
    have hD (i : I) : D i ≤ 2 := by unfold D rho; have := hq i; omega
    exact pure_67 T hg hD hE hr
  obtain ⟨a,ha,hk⟩ := total_cost hg hh hi.ne_zero hv (Nat.le_of_add_right_le he) (not_le.mp hs)
  rw [hu] at ha
  obtain ⟨x,hx,hd,hc⟩ := cost_level ha hq hk hu
  by_cases hgap : a = 2 ∧ 280000 < x ∧ x < 385000
  · obtain ⟨rfl,hlo,hhi⟩ := hgap
    change ∑ i, cost 2 2 (q i) ≤ x+0 at hc
    exact Sixth.price hg hi hu hv he hE hh hz hq hr hd hlo.le hhi.le (by omega)
  obtain ⟨R,hR,hd',hy',ha',hc',hlo,hhi⟩ := choose42 hgap ha hx
  refine hR.apply hg hi (hu.trans hd'.symm) (hv.trans hy'.symm)
    (by omega) hh hz ?_ ?_ ?_ hlo hhi ?_ (Nat.le_of_add_right_le he) hE
  · rw [hd',hy']; exact hq
  · rw [hd',hy',hc']; exact hr
  · rw [ha',hy',hd']; exact hc
  · rw [hd']; exact hd

theorem pair_count (hg : FieldData A f Γ) (hn : P ≠ 0) (hf : Solves f Γ P)
    (hv : degreeOf 1 P = 2) (hu : jdeg P ≤ 4) :
    Γ.card ≤ 100000*weight P+826400000000000 := by
  obtain ⟨Q,⟨R,rfl⟩,hi,hQ⟩ := find_slope (show 0 < degreeOf 1 P by omega)
  have hR := right_ne_zero_of_mul hn
  have hm := degree1 Q
  have hk := degree1 R
  rw [degreeOf_mul_eq hi.ne_zero hR] at hv
  rw [show jdeg (Q*R) = jdeg Q+jdeg R from weightedTotalDegree_mul _ _ _ hi.ne_zero hR] at hu
  obtain ⟨Δ,hΔ,Ω,hΩ,h₁,h₂,hΓ⟩ := split_solves hf
  rw [weight_mul hi.ne_zero hR,mul_add]
  by_cases hz : degreeOf 1 Q = 2
  · have hc : Δ.card ≤ 100000 * weight Q := by
      by_cases h : jdeg Q = 4
      · exact pair42 (hg.mono hΔ).grid hi h hz (by unfold weight;omega) (by unfold weight;omega) h₁
      exact strong (hg.mono hΔ) hi h₁ (by unfold Small;omega) (by decide) (by omega) (by omega)
    have hd := scalar (hg.mono hΩ) hR h₂ (by omega) (by omega) (show 14356 ≤ 100000 by decide)
    omega
  have hc := near_pair (hg.mono hΔ) hi.ne_zero h₁ (by omega) (by omega)
  have hd := near_pair (hg.mono hΩ) hR h₂ (by omega) (by omega)
  split at hc <;> split at hd <;> omega
end Tiny
end Pressure
end Quartz72
end

noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
open Sheet
variable {P Q : Panel} {H : Law} {J : Switch}
variable {r : I → K} {g F f : Decoders} {t Γ Δ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {E z d y n b e : ℕ}
theorem convert42 (ht : Transfer J f g t) (hΓ : Γ ⊆ t)
    (hi : Irreducible H) (hx : jetDegree H = 4) (hy : degreeOf 1 H = 2)
    (ha : degreeOf 2 H ≤ 11000) (hc : Counts g Γ H) :
    ∃ Q : Panel, Q ≠ 0 ∧ Solves (raw f) Γ Q ∧ degreeOf 1 Q = degreeOf 1 H ∧
      jdeg Q ≤ jetDegree H ∧ degreeOf 3 Q ≤ seedDegree H+10 := by
  have hm : degreeOf 2 H < p := ha.trans_lt (by decide)
  obtain ⟨P,b,hb,h₀,h₁,h₂,h₃⟩ := clear_exists (pack H) (pack_degree2 H)
  have hp : P ≠ 0 := by
    intro hz
    rw [hz,map_zero] at h₀
    exact mul_ne_zero (C_ne_zero.mpr hb) (pack_ne hm hi.ne_zero) h₀.symm
  have hv := Line.lifted_slope hb h₀ hm hi.ne_zero h₂
  have hu := h₁.trans (pack_jdeg H)
  have hx : jdeg P+degreeOf 1 P ≤ 10 := by omega
  have hr := ht.toBase.revBase
  let Q := J.rev.map2.lift 10 P
  have he : degreeOf 3 Q ≤ degreeOf 3 P+10 :=
    ht.toBase.in_seed ht.degreeB ht.degreeF ht.degreeG hx
  refine ⟨Q,hr.lift_ne hp hx,?_,(exact_slope hr hp hx).trans hv,
    (hr.base_linear.jet _ _).trans hu,
    he.trans (Nat.add_le_add_right (h₃.trans (pack_degree3 H)) _)⟩
  intro z hz
  have hh := ht.toBase.fit_rev (ht.fit z (hΓ hz))
  apply (hr.fit_spec hh).zero hx
  apply RatFunc.algebraMap_injective L
  rw [raw,← embed_eval,map_zero,h₀,map_mul,lifted,pack_eval]
  exact mul_eq_zero_of_right _ (hc z hz)
theorem price42_all (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (hi : Irreducible H) (hx : jetDegree H = 4) (hy : degreeOf 1 H = 2)
    (ha : degreeOf 2 H ≤ 11000) (he : degreeOf 3 H ≤ b)
    (hc : Counts g Γ H) : Γ.card ≤ 100000*(2130706433*b+4011010)+826400000000000 := by
  obtain ⟨f,ho⟩ := output_exists h
  obtain ⟨Q,hq,hf,hv,hu,hd⟩ := convert42 (bank_transfer h ho) hΓ hi hx hy ha hc
  have hg := (field_data ho h).mono hΓ
  have hw := pair_count hg hq hf (hv.trans hy) (hu.trans hx.le)
  unfold seedDegree Soft.Twist.p at hd
  unfold weight at hw
  omega
theorem price42 (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (hi : Irreducible H) (hx : jetDegree H = 4) (hy : degreeOf 1 H = 2)
    (ha : degreeOf 2 H ≤ 11000) (he : degreeOf 3 H ≤ 9)
    (hc : Counts g Γ H) : Γ.card ≤ 68000000000000000 := by
  have hz := price42_all h hΓ hi hx hy ha he hc
  omega
end Tiny
end Pressure
end Quartz72
end
end
end
