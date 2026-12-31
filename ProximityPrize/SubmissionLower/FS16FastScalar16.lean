import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.MvPolynomial.Localization
import ProximityPrize.SubmissionLower.FS16FastScalar15
set_option Elab.async false

/- Arc019 -/
set_option linter.all false
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.

set_option linter.all false
set_option Elab.async false
section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/- AsterExtract71 -/
section
/-! An exact filtration by successive powers of one factor.
Multiplication identifies each kernel with the next residual space. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

def extract (F : MvPolynomial Coord E) (V : Submodule E (MvPolynomial Coord E)) :=
  V.comap (LinearMap.mul E _ F)

theorem mem_extract : G ∈ extract F V ↔ F*G ∈ V := Iff.rfl

theorem extract_mul (F G : MvPolynomial Coord E) (V : Submodule E (MvPolynomial Coord E)) :
    extract G (extract F V) = extract (F*G) V := by
  ext H
  rw [mem_extract,mem_extract,mem_extract,mul_assoc]

theorem extract_le (hF : F ≠ 0) (hV : V ≤ flat.frame E a w) :
    extract F V ≤ flat.frame E a w :=
  fun _ h => factor_small (hV (mem_extract.mp h)) hF

theorem extract_eq (hF : F ≠ 0) (hV : ∀ p ∈ V,F ∣ p) :
    finrank E (extract F V) = finrank E V := by
  have hh : (extract F V).map (LinearMap.mul E _ F) = V := by
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact hq
    intro hp
    obtain ⟨q,rfl⟩ := hV _ hp
    exact ⟨q,hp,rfl⟩
  have he := (Submodule.equivMapOfInjective (LinearMap.mul E _ F)
    (fun _ _ he => mul_left_cancel₀ hF he) (extract F V)).finrank_eq
  rwa [hh] at he

theorem extract_one (V : Submodule E (MvPolynomial Coord E)) : extract 1 V = V := by
  ext F
  rw [mem_extract,one_mul]

theorem extract_step [FiniteDimensional E V] (hH : H ≠ 0) :
    Box.imageDim (Ideal.span {H}) V + finrank E (extract H V) = finrank E V := by
  have hh : V ⊓ LinearMap.ker (Ideal.Quotient.mkₐ E (Ideal.span {H})).toLinearMap =
      (extract H V).map (LinearMap.mul E _ H) := by
    ext p
    rw [Submodule.mem_inf,LinearMap.mem_ker]
    change p ∈ V ∧ Ideal.Quotient.mk _ p = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
    constructor
    · rintro ⟨hp,q,rfl⟩
      exact ⟨q,hp,rfl⟩
    rintro ⟨q,hq,rfl⟩
    exact ⟨hq,q,rfl⟩
  have hs := filtered_rank (Ideal.Quotient.mkₐ E (Ideal.span {H})).toLinearMap V
  rw [hh,(Submodule.equivMapOfInjective (LinearMap.mul E _ H)
    (fun _ _ he => mul_left_cancel₀ hH he) _).finrank_eq.symm] at hs
  exact hs

theorem extract_sum (hV : V ≤ flat.frame E a w) (hH : H ≠ 0) (hF : F ≠ 0)
    (hdiv : ∀ p ∈ V,F ∣ p) (j : ℕ) :
    (∑ i ∈ range j,Box.imageDim (Ideal.span {H}) (extract (F*H^i) V)) +
      finrank E (extract (F*H^j) V) = finrank E V := by
  induction j with
  | zero => rw [range_zero,sum_empty,zero_add,pow_zero,mul_one,extract_eq hF hdiv]
  | succ j ih =>
    have _ := Submodule.finiteDimensional_of_le
      (extract_le (mul_ne_zero hF (pow_ne_zero j hH)) hV)
    rw [sum_range_succ,add_assoc,pow_succ,←mul_assoc,←extract_mul (F*H^j) H,extract_step hH]
    exact ih

end FS16Aster71.Layers
end
end

/- AsterEnvelope71 -/
section
/-! The residual box after removing the prescribed powers
and the tested factor. Empty boxes have zero rank. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

def debit (a w c d : ℕ) :=
  if c ≤ a ∧ d ≤ w then flat.count (a-c) (w-d) else 0

theorem idx_pow (h : F ≠ 0) (n : ℕ) : idx (F^n) = n*idx F := by
  induction n with
  | zero =>
    rw [pow_zero,zero_mul]
    exact Nat.eq_zero_of_le_zero (cap_equiv.mpr WeightCap.one)
  | succ n ih =>
    rw [pow_succ,Nat.succ_mul,idx,weight_mul _ (pow_ne_zero _ h) h]
    exact congrArg (· + idx F) ih

structure Envelope (V : Submodule E (MvPolynomial Coord E))
    (a w c d : ℕ) : Prop where
  frame : V ≤ flat.frame E (a-c) (w-d)
  fit : V ≠ ⊥ → c ≤ a ∧ d ≤ w

namespace Envelope

theorem rank (h : Envelope V a w r t) : finrank E V ≤ debit a w r t := by
  unfold debit
  split
  · exact (Submodule.finrank_mono h.frame).trans_eq (flat.frame_rank _ _ _)
  rename_i he
  have hh : V = ⊥ := Classical.byContradiction (fun hn => he (h.fit hn))
  rw [hh,finrank_bot]

theorem of_extraction (hV : V ≤ flat.frame E a w) (hF : F ≠ 0)
    (hr : r ≤ F.totalDegree) (ht : t ≤ idx F) :
    Envelope (extract F V) a w r t := by
  have h₀ {G : MvPolynomial Coord E} (hg : G ∈ extract F V) (hG : G ≠ 0) :
      r ≤ a ∧ t ≤ w ∧ G ∈ flat.frame E (a-r) (w-t) := by
    have hh := flat_mem.mp (hV (mem_extract.mp hg))
    rw [totalDegree_mul_of_isDomain hF hG,idx,weight_mul _ hF hG] at hh
    rw [flat_mem]
    unfold idx at *
    omega
  refine ⟨fun G hg => ?_,fun hn => ?_⟩
  · by_cases hG : G = 0
    · rw [hG];exact Submodule.zero_mem _
    exact (h₀ hg hG).2.2
  by_contra h
  apply hn
  apply eq_bot_iff.mpr
  intro G hg
  apply (Submodule.mem_bot _).mpr
  by_contra hG
  exact h ⟨(h₀ hg hG).1,(h₀ hg hG).2.1⟩

end Envelope

def residual (D H : MvPolynomial Coord E) (V : Submodule E (MvPolynomial Coord E))
    (j z i : ℕ) := extract (D^(j-z)*H^i) V

theorem envelope (hV : V ≤ flat.frame E a w)
    (hp : Prior D T y a w r t z) (h : TypeCap H b u) (j i : ℕ) :
    Envelope (residual D H V j z i) a w ((j-z)*r+i*b) ((j-z)*t+i*u) := by
  have hd := pow_ne_zero (j-z) hp.ne
  have hh := pow_ne_zero i h.prime.ne_zero
  refine Envelope.of_extraction hV (mul_ne_zero hd hh) ?_ ?_
  · rw [totalDegree_mul_of_isDomain hd hh,pow_degree hp.ne,pow_degree h.prime.ne_zero,h.degree]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hp.degree) _
  change _ ≤ weightedTotalDegree Fin.val (D^(j-z)*H^i)
  rw [weight_mul _ hd hh,←idx,←idx,idx_pow hp.ne,idx_pow h.prime.ne_zero,h.index]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hp.index) _

end FS16Aster71.Layers
end
end

/- AsterLayerStage71 -/
section
/-! A physical layer has high ambient contact at the initial
points. Passing to a complementary factor preserves this contact before
we remove its own powers. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

structure Stage (T : Finset J) (y : J → Coord → E) (a w j : ℕ)
    (V : Submodule E (MvPolynomial Coord E)) : Prop where
  cap : V ≤ flat.frame E a w
  contact : ∀ F ∈ V,∀ x ∈ T,F ∈ thick (y x) j

def roomAt (a w b u r t z j : ℕ) := debit a w ((j-z)*r+j*b) ((j-z)*t+j*u)

def partAt (H D : MvPolynomial Coord E) (V : Submodule E (MvPolynomial Coord E))
    (j z i : ℕ) := Box.imageDim (Ideal.span {H}) (residual D H V j z i)

/-- The smallest degree in a window controls the number of factors
    that can be removed, including the prior powers already extracted. -/
def depthBound (a r z L : ℕ) := (a + z*r)/(L+r) + 1

namespace Stage
variable (h : Stage T y a w j V) (hp : Prior D T y a w r t z)
  (hH : TypeCap H b u)
include h

theorem small (h₀ : j > a) (ht : T.Nonempty) : V = ⊥ := by
  apply eq_bot_iff.mpr
  intro F hF
  apply (Submodule.mem_bot _).mpr
  by_contra hn
  obtain ⟨x,hx⟩ := ht
  obtain ⟨n,he⟩ := Exact.of_ne (y x) hn
  exact h₀.not_ge (((he.order.mp (h.contact _ hF _ hx)).trans he.upper).trans
    (flat_mem.mp (h.cap hF)).1)

include hp hH

theorem rank :
    finrank E V ≤ roomAt a w b u r t z j + ∑ i ∈ range j,partAt H D V j z i := by
  have he := extract_sum h.cap hH.prime.ne_zero (pow_ne_zero (j-z) hp.ne)
    (fun F hF => hp.divides (h.cap hF) (h.contact F hF)) j
  rw [←he,add_comm]
  exact Nat.add_le_add_right (envelope h.cap hp hH j j).rank _

theorem rank_trim {L : ℕ} (hl : 0 < L) (hb : L ≤ b) :
    finrank E V ≤ roomAt a w b u r t z j +
      ∑ i ∈ range (min j (depthBound a r z L)),partAt H D V j z i := by
  let R := depthBound a r z L
  by_cases hj : j ≤ R
  · rw [min_eq_left hj]
    exact h.rank hp hH
  have hs : a+z*r < R*(L+r) := by
    rw [show R = (a+z*r)/(L+r)+1 from rfl]
    exact (Nat.div_lt_iff_lt_mul (show 0 < L+r by omega)).mp (by omega)
  have hj' : R ≤ j := by omega
  have h₁ := Nat.mul_le_mul_right r (show R ≤ j-z+z by omega)
  rw [Nat.add_mul] at h₁
  rw [Nat.mul_add] at hs
  have h₂ := Nat.mul_le_mul_left R hb
  have hbad : ¬ ((j-z)*r+R*b ≤ a ∧ (j-z)*t+R*u ≤ w) := by omega
  have hzero := (envelope h.cap hp hH j R).rank
  rw [debit, if_neg hbad] at hzero
  have he := extract_sum h.cap hH.prime.ne_zero (pow_ne_zero (j-z) hp.ne)
    (fun F hF => hp.divides (h.cap hF) (h.contact F hF)) R
  rw [min_eq_right hj',←he,add_comm]
  exact Nat.add_le_add_right (hzero.trans (Nat.zero_le _)) _

theorem forced (hc : IsRelPrime D H) (hf : ∀ p ∈ V,H^j ∣ p) :
    finrank E V ≤ roomAt a w b u r t z j := by
  have he : ∀ p ∈ V,D^(j-z)*H^j ∣ p :=
    fun p hp' => hc.pow.mul_dvd (hp.divides (h.cap hp') (h.contact p hp')) (hf p hp')
  rw [←extract_eq (mul_ne_zero (pow_ne_zero (j-z) hp.ne)
    (pow_ne_zero j hH.prime.ne_zero)) he]
  exact (envelope h.cap hp hH j j).rank

omit hH hp in
theorem residual_contact (hS : S ⊆ T)
    (hd : ∀ x ∈ S,eval (y x) D ≠ 0)
    (he : ∀ x ∈ S,Exact (y x) H (e x))
    (hF : F ∈ residual D H V j z i) (x) (hx : x ∈ S) :
    F ∈ thick (y x) (j-i*e x) := by
  have hr := ((Exact.absent (hd x hx)).pow (j-z)).mul ((he _ hx).pow i)
  rw [mul_zero,zero_add] at hr
  exact hr.divide (h.contact _ (mem_extract.mp hF) _ (hS hx))

end Stage
end FS16Aster71.Layers
end
end

/- AsterLayerCost71 -/
section
/-! Normalize the leading and mixed coefficients by the tile
scale. A factor of 720 clears the numerical denominators. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

variable {l : ℕ}

def strength (B : Box Coord) (l b u : ℕ) : ℚ :=
  720 * volume B.a B.b b u / (l:ℚ)^3

def charge (B : Box Coord) (l b u a w : ℕ) : ℚ :=
  720 * mixed B.a B.b b u a w / (l:ℚ)^2

theorem charge_add (B : Box Coord) (l b u a w r t : ℕ) :
    charge B l b u (a+r) (w+t) = charge B l b u a w + charge B l b u r t := by
  unfold charge mixed
  push_cast
  ring

theorem charge_mul (B : Box Coord) (l b u i a w : ℕ) :
    charge B l b u (i*a) (i*w) = i * charge B l b u a w := by
  unfold charge mixed
  push_cast
  ring

theorem charge_nonneg (hB : Room B) (l b u a w : ℕ) : 0 ≤ charge B l b u a w := by
  have hh : (B.b:ℚ) ≤ B.a := by exact_mod_cast hB.flat.le
  unfold charge mixed
  apply div_nonneg _ (sq_nonneg _)
  apply mul_nonneg (by norm_num)
  apply div_nonneg _ (by norm_num)
  apply mul_nonneg _ (by positivity)
  have h₁ := mul_le_mul_of_nonneg_left hh (show 0 ≤ (u:ℚ)*w by positivity)
  linarith only [h₁,(show 0 ≤ (u:ℚ)*w*B.b by positivity),
    (show 0 ≤ (u:ℚ)*a*B.b by positivity),(show 0 ≤ (w:ℚ)*b*B.b by positivity)]

theorem charge_mono (hB : Room B) (l b u : ℕ) (ha : a ≤ r) (hw : w ≤ t) :
    charge B l b u a w ≤ charge B l b u r t := by
  have he := charge_add B l b u a w (r-a) (t-w)
  rw [Nat.add_sub_of_le ha,Nat.add_sub_of_le hw] at he
  exact (le_add_of_nonneg_right (charge_nonneg hB _ _ _ _ _)).trans_eq he.symm

theorem charge_balance (hB : Room B) (l : ℕ)
    (ha : (j-z)*r+i*b ≤ a) (hw : (j-z)*t+i*u ≤ w) :
    charge B l b u (a-((j-z)*r+i*b)+3) (w-((j-z)*t+i*u)+3) ≤
      charge B l b u (a+3) (w+3) + z*charge B l b u r t -
      i*charge B l b u b u - j*charge B l b u r t := by
  have hh := charge_add B l b u ((j-z)*r+i*b) ((j-z)*t+i*u)
    (a-((j-z)*r+i*b)+3) (w-((j-z)*t+i*u)+3)
  rw [←add_assoc,←add_assoc,Nat.add_sub_of_le ha,Nat.add_sub_of_le hw,
    charge_add B l b u ((j-z)*r),charge_mul,charge_mul] at hh
  have hz : (j:ℚ) ≤ ((j-z:ℕ):ℚ)+z := by exact_mod_cast (show j ≤ j-z+z by omega)
  linarith only [hh,mul_le_mul_of_nonneg_right hz (charge_nonneg hB l b u r t)]

theorem renormalize (hl : 0 < l) (B : Box Coord) (b u a w : ℕ) (f : ℚ) :
    2*(f/(l:ℚ)^2)*(mixed B.a B.b b u a w/2) = (f/720)*charge B l b u a w := by
  unfold charge
  ring

end FS16Aster71.Layers
end
end

/- AsterGauge71 -/
section
/-! A scalar chart with rational slope s/20. Only the tile scale depends on the denominator. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

variable {s : ℚ} {l : ℕ}

def vRate (u : ℕ) := 2*u-5
def sRate (b u : ℕ) := max (33*vRate u/20) (2*(b-1))
def originRate (b u : ℕ) := max (33*vRate u) (40*(b-1))

def costH (b u : ℕ) (s : ℚ) : ℚ :=
  let v : ℚ := vRate u
  ((6*b-11*u)*20*v+18*u*s)*v^2

def costM (b u : ℕ) (s : ℚ) (a w : ℕ) : ℚ :=
  let v : ℚ := vRate u
  v*(20*v*(6*u*a+6*w*b-11*u*w)+12*u*w*s)

structure Gauge (B : Box Coord) (b u l : ℕ) (s : ℚ) : Prop extends Room B where
  speed : Speeds B l (sRate b u) (vRate u)
  scale : l ≤ 49584
  multiple : 3 ∣ l
  hor : (B.a:ℚ)*20 = l*s
  vert : B.b = l*vRate u
  low : 3 ≤ u
  high : b ≤ 251

namespace Gauge
variable (h : Gauge B b u l s)
include h

theorem band (hH : TypeCap H b u) (hi : 3 ∈ H.vars) :
    Band B H b u (sRate b u) (vRate u) l :=
  ⟨hH.model h.toRoom,hi,h.high,h.speed,h.scale,h.multiple,le_max_right ..,
    by have := h.low;unfold vRate;omega⟩

theorem volume_eq : strength B l b u = costH b u s := by
  have hl : 0 < (l:ℚ) := Nat.cast_pos.mpr h.speed.pos
  have he : (B.a:ℚ) = l*s/20 := by linarith only [h.hor]
  unfold strength Census.volume costH
  rw [he,h.vert,Nat.cast_mul]
  field_simp
  ring

theorem mixed_eq (a w : ℕ) : charge B l b u a w = costM b u s a w := by
  have hl : 0 < (l:ℚ) := Nat.cast_pos.mpr h.speed.pos
  have he : (B.a:ℚ) = l*s/20 := by linarith only [h.hor]
  unfold charge mixed costM
  rw [he,h.vert,Nat.cast_mul]
  field_simp
  ring

end Gauge

theorem gauge {j : ℕ} (hu : 3 ≤ u) (hb : b ≤ 251)
    (hv : 33*(vRate u:ℚ) ≤ s) (hs : 40*((b-1:ℕ):ℚ) ≤ s)
    (hl : 1 ≤ l) (hl' : l ≤ 251) (he : l*s = j) :
    ∃ B : Box Coord,∃ l, Gauge B b u l s := by
  have h₁ : 33*(l*vRate u) ≤ j := by
    have hh := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg l)
    exact_mod_cast (show 33*((l:ℚ)*vRate u) ≤ (j:ℚ) by linarith only [hh,he])
  have h₂ : 40*(l*(b-1)) ≤ j := by
    have hh := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg l)
    exact_mod_cast (show 40*((l:ℚ)*((b-1:ℕ):ℚ)) ≤ (j:ℚ) by linarith only [hh,he])
  have hv' : 0 < vRate u := by unfold vRate;omega
  have hp : 0 < l*vRate u := by positivity
  have hm : 120*l*vRate u < 6*j := by rw [mul_assoc];omega
  have hn : 6*(20*l*vRate u) = 120*l*vRate u := by ring
  have hd : 6*(20*l*vRate u) ≤ 6*j := hn.le.trans hm.le
  have hq : 120*l*sRate b u ≤ 6*j := by
    unfold sRate
    rw [mul_max_of_nonneg _ _ (show 0 ≤ 120*l by omega)]
    refine max_le ?_ ?_
    · have h₃ : 20*(33*vRate u/20) ≤ 33*vRate u := by omega
      have h₄ := Nat.mul_le_mul_left l h₃
      rw [show 120*l*(33*vRate u/20) = 6*(l*(20*(33*vRate u/20))) by ring]
      rw [show l*(33*vRate u) = 33*(l*vRate u) by ring] at h₄
      omega
    rw [show 120*l*(2*(b-1))=240*(l*(b-1)) by ring]
    omega
  have h₀ := standard (show 0 < 20*l*vRate u by positivity) hd
  refine ⟨scalarBox _ _ (by positivity) hd,120*l,
    ⟨h₀,hn.trans_lt hm,dvd_mul_right ..⟩,
    ⟨h₀.first,h₀.second,by positivity,by unfold sRate;omega,hv',hq,hn.ge⟩,
    by omega,by omega,?_,hn,hu,hb⟩
  change ((6*j:ℕ):ℚ)*20 = ((120*l:ℕ):ℚ)*s
  push_cast
  linarith only [he]

end FS16Aster71.Layers
end
end

/- AsterLayerScale71 -/
section
/-! Rescaling the moving-part inequality and the error estimate.
No rounding is needed in the algebraic part of the proof. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

variable {f h M g l τ X₀ S₀ Y₀ ε κ : ℚ}

def cube (x : ℚ) := (max 0 x)^3

theorem cube_pos (x : ℚ) : 0 ≤ cube x := pow_nonneg (le_max_left ..) _

theorem cube_mono {x y : ℚ} (h : x ≤ y) : cube x ≤ cube y :=
  pow_le_pow_left₀ (le_max_left ..) (max_le_max le_rfl h) _

theorem cube_smul (hc : 0 ≤ C) (x : ℚ) : cube (C*x) = C^3*cube x := by
  unfold cube
  rw [←mul_pow,mul_max_of_nonneg _ _ hc,mul_zero]

theorem cube_bound (hl : 0 < l) (hf : 0 < f)
    (hh : 27*(h/6)^2*g*(2*(f/l^2))^3 ≤ (max 0 ((f/720)*M+(f/720)*ε-S₀))^3) :
    6*720*(720*h/l^3)^2*g ≤ cube (M+ε-(720/f)*S₀) := by
  apply le_of_mul_le_mul_left _ (show 0 < (f/720)^3 by positivity)
  rw [←cube_smul (by positivity)]
  rw [show f/720*(M+ε-720/f*S₀)=f/720*M+f/720*ε-S₀ by field_simp <;> ring]
  apply le_trans _ hh
  exact le_of_eq (by field_simp <;> ring)

theorem cube_error (hl : 0 < l) (hf : 0 < f)
    (hτ : 0 ≤ τ) (hy : 0 ≤ Y₀)
    (hs : S₀ ≤ (f/720)*M)
    (hε : 117532*Y₀*τ*M ≤ ε^2*f) :
    2*(117532/l*(τ/l))*(Y₀*l^2/(2*720))*S₀ ≤ ((f/720)*ε)^2 := by
  calc
    _ ≤ 2*(117532/l*(τ/l))*(Y₀*l^2/(2*720))*((f/720)*M) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = f/720^2 * (117532*Y₀*τ*M) := by field_simp <;> ring
    _ ≤ f/720^2 * (ε^2*f) := mul_le_mul_of_nonneg_left hε (by positivity)
    _ = _ := by ring

theorem charge_le {l : ℕ} (hl : 0 < l)
    (hy : charge B l b u a w ≤ Y₀) :
    mixed B.a B.b b u a w / 2 ≤ Y₀*(l:ℚ)^2/(2*720) := by
  unfold charge at hy
  have hh := (div_le_iff₀ (by positivity : 0 < (l:ℚ)^2)).mp hy
  linarith only [hh]

end FS16Aster71.Layers
end
end

/- AsterLayerBudget71 -/
section
/-! The multiplicity budget and the maximum error allowed for
the moving part, uniform over all residual layers. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

variable {l : ℕ} {f τ Y₀ ε κ : ℚ}

structure Tested (B : Box Coord) (H : MvPolynomial Coord E) (b u l : ℕ)
    (T : Finset J) (y : J → Coord → E) (e : J → ℕ) (f κ : ℚ) : Prop where
  model : Model B H b u
  chart : Accessible (Ideal.span {H})
  sep : pderiv 3 H ≠ 0
  scale : 0 < l
  price : 0 < f
  scene : B.Scene H T y e (f/(l:ℚ)^2) (117532/(l:ℚ))
  orders : ∀ x ∈ T,Exact (y x) H (e x)
  positive : ∀ x ∈ T,0 < e x
  top : charge B l b u b u ≤ κ

structure Margin (B : Box Coord) (b u l a w : ℕ) (N : ℕ) (f κ ε : ℚ) : Prop where
  pos : 0 < ε
  window : ∃ τ : ℚ,0 ≤ τ ∧ ((a+3:ℕ):ℚ) ≤ (τ/l)*B.a ∧ ((w+3:ℕ):ℚ) ≤ (τ/l)*B.b ∧
    117532*charge B l b u (a+3) (w+3)*τ*min ((720/f)*N+κ/2) (2*((720/f)*N)+κ/6) ≤ ε^2*f

namespace Tested
variable (h : Tested B H b u l T y e f κ)
include h

theorem singular : ((∑ x ∈ T,(e x-1)*e x:ℕ):ℚ) ≤ (f/720)*κ := by
  have hf := B.mem_frame.mp h.model.frame
  have hf' : pderiv 3 H ∈ B.frame E b u := B.mem_frame.mpr
    ⟨(hf.1.pd 3).mono (Nat.sub_le ..),(hf.2.pd 3).mono (Nat.sub_le ..)⟩
  have hh := h.scene.proper (v:=fun x => e x-1) (partial_out h.sep) hf' (h.model.cost b u)
    (fun x hx => Ideal.mem_sup_right (Box.diff_thick 3 (h.scene.orders x hx)))
  rw [renormalize h.scale] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left h.top (div_nonneg h.price.le (by norm_num)))

theorem total : ((∑ x ∈ T,e x:ℕ):ℚ) ≤ T.card+(f/720)*κ/2 := by
  linarith only [Box.sum_extra e T,h.singular]

theorem total_min : ((∑ x ∈ T,e x:ℕ):ℚ) ≤ (f/720) *
    min ((720/f)*T.card+κ/2) (2*((720/f)*T.card)+κ/6) := by
  have hf := h.price
  have one : f/720*(720/f) = 1 := by field_simp
  have hi (n : ℕ) : 6*n ≤ (n-1)*n + 12 := by
    by_cases he : n ≤ 3
    · interval_cases n <;> decide
    have hn : (n-1)*n+n = n*n := by
      rw [← Nat.succ_mul,show Nat.succ (n-1) = n by omega]
    nlinarith
  have hn := Finset.sum_le_sum (s:=T) (fun x _ => hi (e x))
  rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul] at hn
  have hr : 6*((∑ x ∈ T,e x:ℕ):ℚ) ≤
      ((∑ x ∈ T,(e x-1)*e x:ℕ):ℚ)+T.card*12 := by exact_mod_cast hn
  rw [mul_min_of_nonneg _ _ (show 0 ≤ f/720 by positivity)]
  refine le_min ?_ ?_
  · rw [mul_add,←mul_assoc,one,one_mul]
    linarith only [h.total]
  rw [mul_add,mul_left_comm (f/720) 2,←mul_assoc (f/720) (720/f),one,one_mul]
  linarith only [hr,h.singular]

theorem error (hm : Margin B b u l a w T.card f κ ε) :
    ∃ L : ℚ, 0 ≤ L ∧ ((a+3:ℕ):ℚ) ≤ L*B.a ∧ ((w+3:ℕ):ℚ) ≤ L*B.b ∧
      2*(117532/l*L)*(charge B l b u (a+3) (w+3)*(l:ℚ)^2/(2*720))*((∑ x ∈ T,e x:ℕ):ℚ) ≤
      ((f/720)*ε)^2 := by
  obtain ⟨τ,hτ,h₁,h₂,hε⟩ := hm.window
  exact ⟨τ/l,div_nonneg hτ (Nat.cast_nonneg _),h₁,h₂,
    cube_error (Nat.cast_pos.mpr h.scale) h.price hτ
      (charge_nonneg h.model.room _ _ _ _ _) h.total_min hε⟩

end Tested
end FS16Aster71.Layers
end
end

/- AsterLayerBound71 -/
section
/-! The normalized positive-part cube bounds the rank surviving
each power of the tested factor. A missing box contributes zero. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

variable {l a₀ w₀ : ℕ} {f τ Y₀ ε κ : ℚ} {v : J → ℕ}

namespace Tested
variable (h : Tested B H b u l S y e f κ)
include h

theorem bound [Infinite E] (hm : Margin B b u l a w S.card f κ ε)
    (ha : a₀ ≤ a) (hw : w₀ ≤ w) (hV : V ≤ flat.frame E a₀ w₀)
    (hv : ∀ F ∈ V,∀ x ∈ S,F ∈ thick (y x) (v x)) :
    6*720*(strength B l b u)^2*Box.imageDim (Ideal.span {H}) V ≤
      cube (charge B l b u (a₀+3) (w₀+3)+ε -
        (720/f)*((∑ x ∈ S,v x*e x:ℕ):ℚ)) := by
  obtain ⟨L,hL,h₁,h₂,h₃⟩ := h.error hm
  have ha' := Nat.add_le_add_right ha 3
  have hw' := Nat.add_le_add_right hw 3
  rw [←cap_eq h.model.room.toStandard] at hV
  have he := h.scene.bound h.chart hV (h.model.cost _ _) (h.model.cost _ _)
    (charge_le h.scale (charge_mono h.model.room _ _ _ ha' hw'))
    hL ((Nat.cast_le.mpr ha').trans h₁) ((Nat.cast_le.mpr hw').trans h₂)
    (mul_pos (div_pos h.price (by norm_num)) hm.pos) h₃
    (v:=v) (fun F hF x hx => Ideal.mem_sup_right (hv F hF x hx))
  rw [h.model.leading,renormalize h.scale] at he
  exact cube_bound (Nat.cast_pos.mpr h.scale) h.price he

theorem residual_bound [Infinite E] (hm : Margin B b u l a w S.card f κ ε)
    (hp : Prior D T y a w r t z) (hV : Stage T y a w j V)
    (hS : S ⊆ T) (hd : ∀ x ∈ S,eval (y x) D ≠ 0) (i : ℕ) :
    6*720*(strength B l b u)^2*partAt H D V j z i ≤
      cube (charge B l b u (a+3) (w+3)+ε + z*charge B l b u r t -
        i*charge B l b u b u - j*charge B l b u r t -
        (720/f)*((∑ x ∈ S,(j-i*e x)*e x:ℕ):ℚ)) := by
  have hH : TypeCap H b u := by
    have h₁ := h.model.degree
    have h₂ := h.model.index
    rw [h.model.room.first,one_weight] at h₁
    rw [h.model.room.second] at h₂
    exact ⟨h.model.prime,h₁,h₂⟩
  have hh := envelope hV.cap hp hH j i
  by_cases h₀ : residual D H V j z i = ⊥
  · rw [partAt,h₀,Box.imageDim,Submodule.map_bot,finrank_bot,Nat.cast_zero,mul_zero]
    exact cube_pos _
  have h₁ := h.bound hm (Nat.sub_le ..) (Nat.sub_le ..) hh.frame
    (v:=fun x => j-i*e x) (fun F hF x hx => hV.residual_contact hS hd h.orders hF _ hx)
  refine h₁.trans (cube_mono (sub_le_sub ?_ le_rfl))
  obtain ⟨ha,hw⟩ := hh.fit h₀
  linarith only [charge_balance h.model.room l ha hw]

end Tested
end FS16Aster71.Layers
end
end

/- AsterLayerConvex71 -/
section
/-! A supporting-plane proof of both convexity estimates.
The second permits the numerical checks on an interval to use only
its two endpoints. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

variable {p x₀ x₁ x₂ c d g h s : ℚ}

theorem support_cube (hp : 0 ≤ p) (x : ℚ) :
    3*p^2*x - 2*p^3 ≤ cube x := by
  unfold cube
  rcases le_total x 0 with hx|hx
  · rw [max_eq_left hx,zero_pow (by decide : 3≠0)]
    exact sub_nonpos_of_le ((mul_nonpos_of_nonneg_of_nonpos (by positivity) hx).trans
      (by positivity))
  rw [max_eq_right hx]
  have hh : 0 ≤ (x-p)^2*(x+2*p) := by positivity
  linarith only [hh]

theorem contact_cube (x : ℚ) :
    3*(max 0 x)^2*x - 2*(max 0 x)^3 = cube x := by
  unfold cube
  rcases le_total x 0 with hx|hx
  · rw [max_eq_left hx];ring
  rw [max_eq_right hx];ring

theorem jensen (h : J → ℚ) (T : Finset J) (x : ℚ) (he : ∑ z ∈ T,h z = T.card*x) :
    T.card*cube x ≤ ∑ z ∈ T,cube (h z) := by
  have hh := sum_le_sum (s:=T) (fun z _ => support_cube (le_max_left 0 x) (h z))
  rw [sum_sub_distrib,←mul_sum,he,sum_const,nsmul_eq_mul] at hh
  rw [←contact_cube]
  exact (le_of_eq (by ring)).trans hh

def scaled (h x : ℚ) := cube x / (6*720*h^2)

theorem scaled_pos (h x : ℚ) : 0 ≤ scaled h x :=
  div_nonneg (cube_pos _) (by positivity)

theorem scaled_lower (hp : 0 ≤ p) (hh : 0 < h) (x : ℚ) :
    3*p^2*x - 2*p^3*h ≤ (6*720)*scaled h x := by
  have he := support_cube (mul_nonneg hp hh.le) x
  unfold scaled
  field_simp
  linarith only [he]

theorem scaled_exact (hh : 0 < h) (x : ℚ) :
    3*(max 0 x/h)^2*x - 2*(max 0 x/h)^3*h = (6*720)*scaled h x := by
  unfold scaled
  rw [←contact_cube]
  field_simp

theorem scaled_chord (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hh : 0 < h) (hg : 0 < g) (hs : 0 < s)
    (he : h = c*g+d*s) (hx : x₀ = c*x₁+d*x₂) :
    scaled h x₀ ≤ c*scaled g x₁ + d*scaled s x₂ := by
  let p := max 0 x₀ / h
  have hp : 0 ≤ p := div_nonneg (le_max_left ..) hh.le
  have h₁ := mul_le_mul_of_nonneg_left (scaled_lower hp hg x₁) hc
  have h₂ := mul_le_mul_of_nonneg_left (scaled_lower hp hs x₂) hd
  have h₀ : 3*p^2*x₀ - 2*p^3*h = 6*720*scaled h x₀ := scaled_exact hh x₀
  have ht : 3*p^2*x₀-2*p^3*h = 3*p^2*(c*x₁+d*x₂)-2*p^3*(c*g+d*s) := by
    rw [←he,←hx]
  linarith only [ht,h₀,h₁,h₂]

end FS16Aster71.Layers
end
end

/- AsterLayerAverage71 -/
section
/-! Jensen's inequality over the sample multiplicities, before
summing over either of the layer indices. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

variable {g h d k c p Z₀ : ℚ} {l : ℕ} {f κ ε : ℚ}

def debt (j i e : ℕ) : ℚ := (↑((j-i*e)*e:ℕ):ℚ)

def cell (h k c Z₀ d : ℚ) (e i j : ℕ) :=
  scaled h (Z₀-i*k-j*c-d*debt j i e)

theorem cell_pos (h k c Z₀ d : ℚ) (e i j : ℕ) : 0 ≤ cell h k c Z₀ d e i j :=
  scaled_pos _ _

theorem average (hh : 0 < h)
    (hg : 6*720*h^2*g ≤ cube (Z₀-i*k-j*c-p*((∑ x ∈ S,(j-i*e x)*e x:ℕ):ℚ))) :
    S.card*g ≤ ∑ x ∈ S,cell h k c Z₀ (p*S.card) (e x) i j := by
  have he : ∑ x ∈ S,(Z₀-i*k-j*c-(p*S.card)*debt j i (e x)) =
      S.card*(Z₀-i*k-j*c-p*((∑ x ∈ S,(j-i*e x)*e x:ℕ):ℚ)) := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,←mul_sum]
    simp only [debt,←Nat.cast_sum]
    ring
  have hj := jensen _ _ _ he
  have h₀ := mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg S.card)
  unfold cell scaled
  rw [←sum_div,le_div_iff₀ (by positivity)]
  linarith only [h₀,hj]

def center (B : Box Coord) (l b u a w r t z : ℕ) (ε : ℚ) :=
  charge B l b u (a+3) (w+3)+ε + z*charge B l b u r t

def density (f : ℚ) (n : ℕ) := (720/f)*n

theorem Tested.average_bound [Infinite E]
    (h : Tested B H b u l S y e f κ)
    (hm : Margin B b u l a w S.card f κ ε)
    (hp : Prior D T y a w r t z) (hV : Stage T y a w j V)
    (hS : S ⊆ T) (hd : ∀ x ∈ S,eval (y x) D ≠ 0)
    (h₀ : 0 < strength B l b u) (i : ℕ) :
    (S.card:ℚ)*partAt H D V j z i ≤
      ∑ x ∈ S,cell (strength B l b u) (charge B l b u b u) (charge B l b u r t)
        (center B l b u a w r t z ε) (density f S.card) (e x) i j :=
  average h₀ (h.residual_bound hm hp hV hS hd i)

theorem Tested.budget (h : Tested B H b u l S y e f κ) :
    density f S.card * (∑ x ∈ S,((e x:ℚ)-1)*e x) ≤ S.card*κ := by
  have he : (∑ x ∈ S,((e x:ℚ)-1)*e x) = ((∑ x ∈ S,(e x-1)*e x:ℕ):ℚ) := by
    rw [Nat.cast_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [Nat.cast_mul,Nat.cast_sub (h.positive x hx),Nat.cast_one]
  rw [he,density]
  have hf := h.price
  refine (mul_le_mul_of_nonneg_left h.singular (by positivity : 0 ≤ (720/f)*(S.card:ℚ))).trans ?_
  exact le_of_eq (by field_simp)

end FS16Aster71.Layers
end
end

/- AsterLayerTriangle71 -/
section
/-! Reindex the triangular sum by the power removed and the
positive excess of the layer above this power. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

variable {N : ℕ} {h k c Z₀ d : ℚ}

theorem reindex_row (F : ℕ → ℚ) (hi : i ≤ N) :
    (∑ j ∈ range N,if i < j+1 then F (j+1) else 0) =
      ∑ x ∈ range (N-i),F (i+x+1) := by
  conv_lhs => rw [←Nat.add_sub_of_le hi,sum_range_add]
  rw [sum_eq_zero,zero_add]
  · exact sum_congr rfl fun x _ => if_pos (by omega)
  intro j hj
  rw [mem_range] at hj
  exact if_neg (by omega)

theorem triangle (F : ℕ → ℕ → ℚ) (hF : ∀ i j,0 ≤ F i j) (N : ℕ) :
    (∑ j ∈ range N, ∑ i ∈ range (j+1), F i (j+1)) ≤
      ∑ i ∈ range N, ∑ x ∈ range N, F i (i+x+1) := by
  have hh (j) (hj : j ∈ range N) :
      (∑ i ∈ range (j+1),F i (j+1)) =
      ∑ i ∈ range N, if i < j+1 then F i (j+1) else 0 := by
    rw [←sum_filter]
    have he : (range N).filter (fun i => i < j+1) = range (j+1) := by
      ext i
      simp only [mem_filter,mem_range]
      rw [mem_range] at hj
      omega
    rw [he]
  rw [sum_congr rfl hh,sum_comm]
  refine sum_le_sum fun i hi => ?_
  rw [reindex_row _ (le_of_lt (mem_range.mp hi))]
  exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le _ _))
    (fun x _ _ => hF _ _)

theorem triangle_trim (F : ℕ → ℕ → ℚ) (hF : ∀ i j,0 ≤ F i j)
    (N R : ℕ) (hn : N ≤ 144500) :
    (∑ j ∈ range N, ∑ i ∈ range (min (j+1) R), F i (j+1)) ≤
      ∑ i ∈ range R, ∑ x ∈ range 144500, F i (i+x+1) := by
  have hh (j) (_ : j ∈ range N) :
      (∑ i ∈ range (min (j+1) R),F i (j+1)) =
      ∑ i ∈ range R, if i < j+1 then F i (j+1) else 0 := by
    rw [←sum_filter]
    have he : (range R).filter (fun i => i < j+1) = range (min (j+1) R) := by
      ext i
      rw [mem_filter,mem_range,mem_range]
      omega
    rw [he]
  rw [sum_congr rfl hh,sum_comm]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : i ≤ N
  · rw [reindex_row _ hi]
    exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      (fun x _ _ => hF _ _)
  rw [sum_eq_zero]
  · exact sum_nonneg fun _ _ => hF _ _
  intro j hj
  rw [mem_range] at hj
  exact if_neg (by omega)

def row (h k c Z₀ d : ℚ) (N e i : ℕ) :=
  ∑ x ∈ range N,cell h k c Z₀ d e i (i+x+1)

def bill (h k c Z₀ d : ℚ) (N e : ℕ) :=
  ∑ i ∈ range N,row h k c Z₀ d 144500 e i

def occupancy (a w b u r t z N : ℕ) :=
  ∑ j ∈ range N,roomAt a w b u r t z (j+1)

end FS16Aster71.Layers
end
end

/- AsterPrimitive71 -/
section
/-! Discrete fourth-power primitives bound both the midpoint
estimate and the estimate at a breakpoint. No improper integral occurs. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Layers
open Finset
open scoped Classical
variable {i j x n m N e : ℕ} {h k c d p q y r s z a b t : ℚ}

def fourth (y : ℚ) := (max 0 y)^4
def tail (y q : ℚ) := fourth y/(4*q)

theorem fourth_pos (y : ℚ) : 0 ≤ fourth y := by
  unfold fourth
  positivity

theorem fourth_le (y : ℚ) : fourth y ≤ y^4 := by
  unfold fourth
  rcases le_total 0 y with h|h
  · rw [max_eq_right h]
  rw [max_eq_left h,zero_pow (by decide : 4≠0)]
  positivity

theorem fourth_mono (h : y ≤ z) : fourth y ≤ fourth z :=
  pow_le_pow_left₀ (le_max_left ..) (max_le_max le_rfl h) _

theorem tail_pos (y : ℚ) (hq : 0 < q) : 0 ≤ tail y q :=
  div_nonneg (fourth_pos _) (by positivity)

theorem tail_mono (h : y ≤ z) (hq : 0 < q) : tail y q ≤ tail z q :=
  div_le_div_of_nonneg_right (fourth_mono h) (by positivity)

theorem midpoint (y : ℚ) (hq : 0 < q) :
    cube y ≤ tail (y+q/2) q - tail (y-q/2) q := by
  rcases le_total y 0 with hy|hy
  · exact le_trans (by rw [cube,max_eq_left hy,zero_pow (by decide : 3≠0)])
      (sub_nonneg.mpr (tail_mono (by linarith) hq))
  unfold tail
  rw [cube,max_eq_right hy,←sub_div,le_div_iff₀ (by positivity)]
  have hs : fourth (y+q/2) = (y+q/2)^4 := by
    rw [fourth,max_eq_right (by positivity)]
  rw [hs]
  linarith only [fourth_le (y-q/2),(show 0 ≤ q^3*y by positivity)]

theorem right_end (y : ℚ) (hq : 0 < q) :
    cube y ≤ tail (y+q) q - tail y q := by
  have hh := (cube_mono (show y ≤ y+q/2 by linarith)).trans (midpoint _ hq)
  rwa [add_sub_cancel_right,add_assoc,add_halves] at hh

theorem telescope {F P : ℕ → ℚ} (hp : ∀ n,0 ≤ P n)
    (h : ∀ n,F n ≤ P n-P (n+1)) (N : ℕ) :
    ∑ n ∈ range N,F n ≤ P 0 := by
  refine (sum_le_sum (s:=range N) (fun n _ => h n)).trans ?_
  rw [sum_range_sub']
  exact sub_le_self _ (hp _)

end FS16Aster71.Layers
end
end

/- AsterCentered71 -/
section
/-! A row has one kink, at the multiplicity surplus times
the extracted power. The first estimate uses the ordinary and shifted
midpoint bounds on the two pieces. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Layers
open Finset
open scoped Classical
variable {i j x n m N e : ℕ} {h k c d p q y r s z a b t : ℚ}

def excess (y c p : ℚ) (m x : ℕ) :=
  cube (y-c*((x:ℚ)+1)-p*(↑(x+1-m:ℕ)))

def centered (y q : ℚ) (m x : ℕ) :=
  (↑(m-x:ℕ):ℚ)*cube y + tail (y-q*((↑(x-m:ℕ):ℚ)+1/2)) q

theorem centered_step (hc : 0 ≤ c) (hq : 0 < c+p) (y : ℚ) (m x : ℕ) :
    excess y c p m x ≤ centered y (c+p) m x - centered y (c+p) m (x+1) := by
  rcases lt_or_ge x m with hx|hx
  · unfold excess centered
    rw [Nat.sub_eq_zero_of_le hx.le,Nat.sub_eq_zero_of_le (show x+1 ≤ m from hx),
      Nat.cast_zero,mul_zero,sub_zero,show m-x=m-(x+1)+1 by omega,Nat.cast_add,Nat.cast_one]
    have hh := cube_mono (sub_le_self y (show 0 ≤ c*((x:ℚ)+1) by positivity))
    linarith only [hh]
  unfold excess centered
  rw [Nat.sub_eq_zero_of_le hx,Nat.sub_eq_zero_of_le (show m ≤ x+1 by omega),Nat.cast_zero,
    zero_mul,zero_add,zero_add,show x+1-m=x-m+1 by omega,Nat.cast_add,Nat.cast_one]
  let z := y-(c+p)*((↑(x-m:ℕ):ℚ)+1)
  have h₁ : y-c*((x:ℚ)+1)-p*((↑(x-m:ℕ):ℚ)+1) ≤ z := by
    unfold z
    rw [Nat.cast_sub hx]
    linarith only [mul_nonneg hc (Nat.cast_nonneg m : (0:ℚ) ≤ _)]
  have ht := (cube_mono h₁).trans (midpoint z hq)
  convert ht using 1
  unfold z
  congr 2 <;> ring

theorem centered_sum (hc : 0 ≤ c) (hq : 0 < c+p) (y : ℚ) (m N : ℕ) :
    (∑ x ∈ range N,excess y c p m x) ≤ m*cube y+tail (y-(c+p)/2) (c+p) := by
  have hh := telescope (P:=centered y (c+p) m)
    (fun n => add_nonneg (mul_nonneg (Nat.cast_nonneg _) (cube_pos _)) (tail_pos _ hq))
    (centered_step hc hq _ _) N
  simpa [centered,div_eq_mul_inv] using hh

end FS16Aster71.Layers
end
end

/- AsterSplitTail71 -/
section
/-! An alternative row estimate accounts for the decay along
the entire initial interval, even before the multiplicity breakpoint. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Layers
open Finset
open scoped Classical
variable {i j x n m N e : ℕ} {h k c d p q y r s z a b t : ℚ}

def splitTail (y c q : ℚ) (m x : ℕ) :=
  tail (y-c*min x m) c-tail (y-c*m) c+tail (y-c*m-q*(↑(x-m:ℕ))) q

theorem splitTail_nonneg (hc : 0 < c) (hq : 0 < q) (y : ℚ) (m x : ℕ) :
    0 ≤ splitTail y c q m x := by
  have he : (((min x m):ℕ):ℚ) ≤ m := Nat.cast_le.mpr (min_le_right _ _)
  exact add_nonneg (sub_nonneg.mpr (tail_mono
    (sub_le_sub_left (mul_le_mul_of_nonneg_left he hc.le) y) hc)) (tail_pos _ hq)

theorem splitTail_step (hc : 0 < c) (hq : 0 < c+p) (y : ℚ) (m x : ℕ) :
    excess y c p m x ≤ splitTail y c (c+p) m x - splitTail y c (c+p) m (x+1) := by
  rcases lt_or_ge x m with hx|hx
  · unfold excess splitTail
    have hx' : x+1 ≤ m := hx
    rw [min_eq_left hx.le,min_eq_left hx',Nat.sub_eq_zero_of_le hx.le,Nat.sub_eq_zero_of_le hx',
      Nat.cast_zero,mul_zero,sub_zero,Nat.cast_add,Nat.cast_one]
    have hh := right_end (y-c*((x:ℚ)+1)) hc
    rw [show y-c*((x:ℚ)+1)+c=y-c*x by ring] at hh
    linarith only [hh]
  unfold excess splitTail
  rw [min_eq_right hx,min_eq_right (show m ≤ x+1 by omega),sub_self,zero_add,zero_add,
    show x+1-m=x-m+1 by omega,Nat.cast_add,Nat.cast_one,Nat.cast_sub hx]
  have hh := right_end (y-c*((x:ℚ)+1)-p*((x:ℚ)-m+1)) hq
  exact hh.trans_eq (by congr 2 <;> ring)

theorem splitTail_sum (hc : 0 < c) (hq : 0 < c+p) (y : ℚ) (m N : ℕ) :
    (∑ x ∈ range N,excess y c p m x) ≤
      fourth y/(4*c)-p*fourth (y-c*m)/(4*c*(c+p)) := by
  have hh := telescope (splitTail_nonneg hc hq y m) (splitTail_step hc hq _ _) N
  apply hh.trans_eq
  simp only [splitTail,tail,Nat.zero_min,Nat.zero_sub,Nat.cast_zero,mul_zero,sub_zero]
  field_simp
  ring

end FS16Aster71.Layers
end
end

/- AsterRowCost71 -/
section
/-! Rewrite one row of the triangular sum in terms of the
two row estimates, with all numerical denominators displayed. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Layers
open Finset
open scoped Classical
variable {i j x n m N e : ℕ} {h k c d p q y r s z a b t : ℚ}

theorem row_eq (he : 1 ≤ e) (h k c z d : ℚ) (N i : ℕ) :
    row h k c z d N e i =
      (∑ x ∈ range N,excess (z-i*(k+c)) c (e*d) (i*(e-1)) x)/(6*720*h^2) := by
  rw [row,sum_div]
  refine sum_congr rfl fun x _ => ?_
  unfold cell scaled debt excess
  rw [show i+x+1-i*e=x+1-i*(e-1) by
    have h₀ : i*e=i*(e-1)+i := by rw [←mul_add_one,Nat.sub_add_cancel he]
    omega]
  push_cast
  congr 2
  ring

theorem row_centered (he : 1 ≤ e) (hc : 0 ≤ c) (hd : 0 < d) (h k z : ℚ) (N i : ℕ) :
    row h k c z d N e i ≤
      ((e:ℚ)-1)*i*cube (z-i*(k+c))/(6*720*h^2) +
      fourth (z-(c+d)/2-i*(k+c))/(24*720*h^2*(c+e*d)) := by
  have he' : (1:ℚ) ≤ e := by exact_mod_cast he
  have hq : 0 < c+e*d := by positivity
  rw [row_eq he]
  refine (div_le_div_of_nonneg_right (centered_sum hc hq _ _ _) (by positivity)).trans ?_
  have h₁ := mul_le_mul_of_nonneg_right he' hd.le
  have h₂ := tail_mono
    (show z-i*(k+c)-(c+e*d)/2 ≤ z-(c+d)/2-i*(k+c) by linarith only [h₁]) hq
  refine (div_le_div_of_nonneg_right (add_le_add le_rfl h₂) (by positivity)).trans_eq ?_
  rw [Nat.cast_mul,Nat.cast_sub he,Nat.cast_one,tail]
  by_cases hh : h=0
  · simp [hh]
  field_simp
  ring

theorem row_split (he : 1 ≤ e) (hc : 0 < c) (hd : 0 < d)
    (hh : 0 < h) (k z : ℚ) (N i : ℕ) :
    row h k c z d N e i ≤
      fourth (z-i*(k+c))/(24*720*h^2*c) -
      (e*d)*fourth (z-i*(k+e*c))/(24*720*h^2*c*(c+e*d)) := by
  have hq : 0 < c+e*d := by positivity
  rw [row_eq he]
  refine (div_le_div_of_nonneg_right (splitTail_sum hc hq _ _ _) (by positivity)).trans_eq ?_
  rw [Nat.cast_mul,Nat.cast_sub he,Nat.cast_one,
    show z-i*(k+c)-c*(i*((e:ℚ)-1))=z-i*(k+e*c) by ring]
  field_simp
  ring

end FS16Aster71.Layers
end
end

/- AsterLayerBill71 -/
section
/-! Closed sums of the two row estimates. The first moment
with respect to row index is recovered from the cubic and quartic sums. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Layers
open Finset
open scoped Classical
variable {i j x n m N e : ℕ} {h k c d p q y r s z a b t : ℚ}

def powers (z k : ℚ) (N m : ℕ) := ∑ i ∈ range N,(max 0 (z-i*k))^m

def gross (h z k : ℚ) (N : ℕ) := powers z k N 4/(24*720*h^2)

def premium (h z k : ℚ) (N : ℕ) :=
  (z*powers z k N 3-powers z k N 4)/(6*720*k*h^2)

def basic (h z k q : ℚ) (N : ℕ) := gross h (z-q/2) k N / q

theorem gross_pos (h z k : ℚ) (N : ℕ) : 0 ≤ gross h z k N :=
  div_nonneg (sum_nonneg fun _ _ => fourth_pos _) (by positivity)

theorem moment (hk : 0 < k) (z : ℚ) (N : ℕ) :
    ∑ i ∈ range N,(i:ℚ)*cube (z-i*k) =
      (z*powers z k N 3-powers z k N 4)/k := by
  unfold powers
  rw [eq_div_iff hk.ne',sum_mul,mul_sum,←sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold cube
  rcases le_total 0 (z-i*k) with h|h
  · rw [max_eq_right h];ring
  rw [max_eq_left h];ring

theorem premium_pos (hk : 0 < k) (z h : ℚ) (N : ℕ) : 0 ≤ premium h z k N := by
  have he := (eq_div_iff hk.ne').mp (moment hk z N)
  rw [premium,←he]
  exact div_nonneg (mul_nonneg (sum_nonneg (fun _ _ =>
    mul_nonneg (Nat.cast_nonneg _) (cube_pos _))) hk.le) (by positivity)

theorem bill_centered (he : 1 ≤ e) (hc : 0 ≤ c) (hd : 0 < d)
    (hh : 0 < h) (hk : 0 < k+c) (z : ℚ) (N : ℕ) :
    bill h k c z d N e ≤
      ((e:ℚ)-1)*premium h z (k+c) N + basic h z (k+c) (c+d) N * (c+d)/(c+e*d) := by
  have hq : 0 < c+e*d := by positivity
  refine (sum_le_sum (s:=range N) (fun i _ => row_centered he hc hd h k z 144500 i)).trans_eq ?_
  simp only [sum_add_distrib,←sum_div,mul_assoc ((e:ℚ)-1),←mul_sum]
  rw [moment hk]
  unfold basic gross premium
  rw [show (∑ i ∈ range N,fourth (z-(c+d)/2-i*(k+c)))=powers (z-(c+d)/2) (k+c) N 4 from rfl]
  generalize powers z (k+c) N 3 = x₁
  generalize powers z (k+c) N 4 = x₂
  generalize powers (z-(c+d)/2) (k+c) N 4 = x₃
  have hq' : 0 < c+d := by positivity
  field_simp

theorem bill_split (he : 1 ≤ e) (hc : 0 < c) (hd : 0 < d)
    (hh : 0 < h) (k z : ℚ) (N : ℕ) :
    bill h k c z d N e ≤
      gross h z (k+c) N / c - e*d*gross h z (k+e*c) N/(c*(c+e*d)) := by
  have hq : 0 < c+e*d := by positivity
  refine (sum_le_sum (s:=range N) (fun i _ => row_split he hc hd hh k z 144500 i)).trans_eq ?_
  rw [sum_sub_distrib,←sum_div,←sum_div,←mul_sum]
  unfold gross
  rw [show (∑ i ∈ range N,fourth (z-i*(k+c)))=powers z (k+c) N 4 from rfl,
      show (∑ i ∈ range N,fourth (z-i*(k+e*c)))=powers z (k+e*c) N 4 from rfl]
  generalize powers z (k+c) N 4 = x₁
  generalize powers z (k+e*c) N 4 = x₂
  field_simp

end FS16Aster71.Layers
end
end

/- AsterLayerPremium71 -/
section
/-! Two uniform ways to pay for the excess at a singular
sample. The second completes a square before averaging. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Layers
open Finset
open scoped Classical
variable {i j x n m N e : ℕ} {h k c d p q y r s z a b t : ℚ}

def Bound (h k c z d : ℚ) (N m : ℕ) (a t : ℚ) :=
  0 ≤ t ∧ ∀ e : ℕ,1 ≤ e → e ≤ m → bill h k c z d N e ≤ a+((e:ℚ)-1)*e*t

theorem square_bound {A B q E : ℚ} (ht : 0 ≤ t) (hb : 0 ≤ B)
    (he : 0 ≤ E) (hq : 0 < q)
    (h : A^2*q ≤ 4*B*t*E) : A ≤ E*t+B/q := by
  have h₁ := mul_le_mul_of_nonneg_right h hq.le
  have h₂ : (A*q)^2 ≤ (E*t*q+B)^2 := by
    linarith only [h₁,sq_nonneg (E*t*q-B)]
  have h₄ : A*q ≤ E*t*q+B := by
    by_cases hA : A*q < 0
    · exact hA.le.trans (by positivity)
    exact (sq_le_sq₀ (le_of_not_gt hA) (by positivity)).mp h₂
  rw [←sub_le_iff_le_add',le_div_iff₀ hq]
  linarith only [h₄]

theorem excess_bound {A B E : ℚ}
    (hc : 0 ≤ c) (hd : 0 < d) (he : 1 ≤ E) (ht : 0 ≤ t) (hb : 0 ≤ B)
    (h : A ≤ t ∨ A^2*(c+d) ≤ 4*B*t*d) :
    (E-1)*A+B*(c+d)/(c+E*d) ≤ B+(E-1)*E*t := by
  have hq : 0 < c+E*d := by positivity
  have h₀ : A ≤ E*t+(B*d)/(c+E*d) := by
    rcases h with h|h
    · exact h.trans ((le_mul_of_one_le_left ht he).trans (le_add_of_nonneg_right (by positivity)))
    apply square_bound ht (by positivity) (by positivity) hq
    have h₁ := mul_le_mul_of_nonneg_left h (show 0 ≤ E by positivity)
    have h₂ := mul_le_mul_of_nonneg_left (show c+E*d ≤ E*(c+d) by
      linarith only [mul_le_mul_of_nonneg_right he hc]) (sq_nonneg A)
    linarith only [h₁,h₂]
  refine (add_le_add (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr he)) le_rfl).trans_eq ?_
  field_simp
  ring

theorem centered_bound (hc : 0 ≤ c) (hd : 0 < d) (hh : 0 < h) (hk : 0 < k+c)
    (ht : 0 ≤ t)
    (hp : premium h z (k+c) N ≤ t ∨
      (premium h z (k+c) N)^2*(c+d) ≤ 4*basic h z (k+c) (c+d) N*t*d) (m : ℕ) :
    Bound h k c z d N m (basic h z (k+c) (c+d) N) t := by
  refine ⟨ht,fun e he _ => ?_⟩
  exact (bill_centered he hc hd hh hk z N).trans (excess_bound hc hd
    (by exact_mod_cast he) ht (div_nonneg (gross_pos ..) (by positivity)) hp)

end FS16Aster71.Layers
end
end

/- AsterGrossChord71 -/
section
/-! The marginal saving from increasing the order controls all larger orders. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Layers
open Finset
open scoped Classical
variable {i j x n m N e : ℕ} {h k c d p q y r s z a b t : ℚ}

theorem support_fourth (hp : 0 ≤ p) (x : ℚ) :
    4*p^3*x - 3*p^4 ≤ fourth x := by
  unfold fourth
  rcases le_total x 0 with hx|hx
  · rw [max_eq_left hx,zero_pow (by decide : 4≠0)]
    exact sub_nonpos_of_le ((mul_nonpos_of_nonneg_of_nonpos (by positivity) hx).trans
      (by positivity))
  rw [max_eq_right hx]
  have hh : 0 ≤ (x-p)^2*(x^2+2*p*x+3*p^2) := by positivity
  linarith only [hh]

theorem contact_fourth (x : ℚ) :
    4*(max 0 x)^3*x - 3*(max 0 x)^4 = fourth x := by
  unfold fourth
  rcases le_total x 0 with hx|hx
  · rw [max_eq_left hx];ring
  rw [max_eq_right hx];ring

theorem fourth_chord (hp : 1 ≤ p) (hq : p ≤ q) (x : ℚ) :
    (p-1)*(fourth (x-c) - fourth (x-q*c)) ≤
      (q-1)*(fourth (x-c) - fourth (x-p*c)) := by
  have hh := mul_le_mul_of_nonneg_left
    (support_fourth (le_max_left 0 (x-p*c)) (x-c)) (sub_nonneg.mpr hq)
  have hg := mul_le_mul_of_nonneg_left
    (support_fourth (le_max_left 0 (x-p*c)) (x-q*c)) (sub_nonneg.mpr hp)
  have he := congrArg (fun t : ℚ => (q-1)*t) (contact_fourth (x-p*c))
  linarith only [hh,hg,he]

theorem gross_chord (hp : 1 ≤ p) (hq : p ≤ q) (h z k c : ℚ) (N : ℕ) :
    (p-1)*(gross h z (k+c) N - gross h z (k+q*c) N) ≤
      (q-1)*(gross h z (k+c) N - gross h z (k+p*c) N) := by
  unfold gross powers
  rw [←sub_div,←sub_div,←mul_div_assoc,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [←sum_sub_distrib,←sum_sub_distrib,mul_sum,mul_sum]
  refine sum_le_sum fun j _ => ?_
  have ht := fourth_chord (c:=(j:ℚ)*c) hp hq (z-j*k)
  rw [show z-j*k-j*c = z-j*(k+c) by ring,
      show z-j*k-q*(j*c) = z-j*(k+q*c) by ring,
      show z-j*k-p*(j*c) = z-j*(k+p*c) by ring] at ht
  exact ht

end FS16Aster71.Layers
end
end

/- AsterGrossSplit71 -/
section
/-! Singular samples of order at least m are paid for by a single quartic comparison. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Layers
open Finset
open scoped Classical
variable {i j x n m N e : ℕ} {h k c d p q y r s z a b t : ℚ}

theorem gross_tail (hc : 0 < c) (hd : 0 < d) (hp : 1 < p) (hq : p ≤ q) (ht : 0 ≤ t)
    (h₀ : d*(gross h z (k+c) N-gross h z (k+p*c) N) ≤ t*c*(c+d)*p*(p-1)) :
    d*(gross h z (k+c) N/(c+d)-q*gross h z (k+q*c) N/(c+q*d)) ≤ t*c*q*(q-1) := by
  have hq' : 1 ≤ q := hp.le.trans hq
  have ha := gross_pos h z (k+q*c) N
  have hb : gross h z (k+q*c) N/(c+d) ≤ q*gross h z (k+q*c) N/(c+q*d) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq' ha) hc.le
    linarith only [hh]
  refine (mul_le_mul_of_nonneg_left (sub_le_sub_left hb _) hd.le).trans ?_
  rw [←sub_div,←mul_div_assoc,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hp)
  have h₁ := mul_le_mul_of_nonneg_left (gross_chord hp.le hq h z k c N) hd.le
  have h₂ := mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hq')
  have h₃ := mul_le_mul_of_nonneg_left hq
    (show 0 ≤ t*c*(c+d)*(q-1)*(p-1) by
      have := sub_nonneg.mpr hq'
      have := sub_nonneg.mpr hp.le
      positivity)
  linarith only [h₁,h₂,h₃]

theorem split_price {A B : ℚ} (hc : 0 < c) (hd : 0 < d) (hq : 1 ≤ q)
    (h₀ : d*(A/(c+d)-q*B/(c+q*d)) ≤ t*c*q*(q-1)) :
    A/c-q*d*B/(c*(c+q*d)) ≤ A/(c+d)+(q-1)*q*t := by
  have hp : 0 < c+q*d := by positivity
  have hg : 0 < c+d := by positivity
  have he : A/c-q*d*B/(c*(c+q*d)) = A/(c+d)+d*(A/(c+d)-q*B/(c+q*d))/c := by
    field_simp
    ring
  rw [he]
  exact add_le_add le_rfl ((div_le_iff₀ hc).mpr (by linarith only [h₀]))

theorem split_bound {l : ℕ} (hc : 0 < c) (hd : 0 < d) (hh : 0 < h)
    (hm : 2 ≤ m) (ht : 0 ≤ t)
    (hs : ∀ e : ℕ,2 ≤ e → e < m →
      d*(gross h z (k+c) N/(c+d)-e*gross h z (k+e*c) N/(c+e*d)) ≤ t*c*e*((e:ℚ)-1))
    (hb : m ≤ l →
      d*(gross h z (k+c) N-gross h z (k+m*c) N) ≤ t*c*(c+d)*m*((m:ℚ)-1)) :
    Bound h k c z d N l (gross h z (k+c) N/(c+d)) t := by
  refine ⟨ht,fun e he hl => (bill_split he hc hd hh k z N).trans
    (split_price hc hd (by exact_mod_cast he) ?_)⟩
  rcases lt_or_ge e m with hem|hem
  · by_cases he' : 2 ≤ e
    · exact hs e he' hem
    have he' : e = 1 := by omega
    simp [he']
  exact gross_tail hc hd (by exact_mod_cast (show 1 < m from hm))
    (by exact_mod_cast hem) ht (hb (hem.trans hl))

end FS16Aster71.Layers
end
end

/- AsterValid71 -/
section
/-! A uniform test over all sample multiplicity distributions. Anchor values can be combined without recomputing an interior optimum. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Layers
open Finset
open scoped Classical
variable {i j x n m N e : ℕ} {h k c d p q y r s z a b t : ℚ}

variable {A κ σ : ℚ}


def meanDebt {J : Type} (S : Finset J) (w : J → ℕ) (i j : ℕ) :=
  (∑ x ∈ S, debt j i (w x))/(S.card:ℚ)

def meanCell {J : Type} (h k c z d : ℚ) (S : Finset J) (w : J → ℕ) (i j : ℕ) :=
  scaled h (z-i*k-j*c-d*meanDebt S w i j)

def meanBill {J : Type} (h k c z d : ℚ) (N : ℕ) (S : Finset J) (w : J → ℕ) :=
  ∑ i ∈ range N,∑ j ∈ range 144500,meanCell h k c z d S w i (i+j+1)

theorem mean_bill_le {J : Type} (S : Finset J) (w : J → ℕ) (hS : S.Nonempty)
    (h k c z d : ℚ) (N : ℕ) :
    (S.card:ℚ)*meanBill h k c z d N S w ≤ ∑ x ∈ S,bill h k c z d N (w x) := by
  have hs : (0:ℚ) < S.card := Nat.cast_pos.mpr (card_pos.mpr hS)
  unfold bill row meanBill
  rw [mul_sum,sum_comm (s:=S)]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum,sum_comm (s:=S)]
  refine sum_le_sum fun j _ => ?_
  generalize i+j+1 = l
  have he : ∑ x ∈ S,(z-i*k-l*c-d*debt l i (w x)) =
      (S.card:ℚ)*(z-i*k-l*c-d*meanDebt S w i l) := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,←mul_sum,meanDebt]
    field_simp
  unfold meanCell cell scaled
  rw [←sum_div,←mul_div_assoc]
  exact div_le_div_of_nonneg_right (jensen _ _ _ he) (by positivity)

def Valid (h k c z d : ℚ) (N m : ℕ) (A κ σ : ℚ) : Prop :=
  ∀ {J : Type} (S : Finset J) (w : J → ℕ), S.Nonempty →
    (∀ x ∈ S,1 ≤ w x ∧ w x ≤ m) →
    d*(∑ x ∈ S,((w x:ℚ)-1)*w x) ≤ S.card*κ →
    A + meanBill h k c z d N S w < σ

theorem Bound.valid (hb : Bound h k c z d N m a t)
    (hd : 0 < d) (ht : A+a+κ*t/d < σ) :
    Valid h k c z d N m A κ σ := by
  intro J S w hS hw hbudget
  have hl := sum_le_sum (s:=S) (fun x hx => hb.2 _ (hw x hx).1 (hw x hx).2)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,←sum_mul] at hl
  have h₀ : (0:ℚ) < S.card := Nat.cast_pos.mpr (card_pos.mpr hS)
  have hu := mul_le_mul_of_nonneg_right hbudget hb.1
  have h₁ : (∑ x ∈ S,((w x:ℚ)-1)*w x)*t ≤ S.card*(κ*t/d) := by
    rw [←mul_div_assoc,le_div_iff₀ hd]
    linarith only [hu]
  apply lt_of_mul_lt_mul_left _ h₀.le
  linarith only [hl,h₁,mul_lt_mul_of_pos_left ht h₀,mean_bill_le S w hS h k c z d N]

theorem strict_blend (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p+q = 1)
    (hr : r < z) (ht : t < z) : p*r+q*t < z := by
  have he := congrArg (fun y => y*z) hs
  rcases hp.eq_or_lt with hh|hh
  · subst p
    simp only [zero_add] at hs
    simpa [hs] using ht
  linarith only [he,mul_lt_mul_of_pos_left hr hh,mul_le_mul_of_nonneg_left ht.le hq]

variable {h₁ k₁ c₁ z₁ A₁ h₂ k₂ c₂ z₂ A₂ : ℚ}

theorem Valid.blend (h₀ : Valid h₁ k₁ c₁ z₁ d N m A₁ κ σ)
    (h₃ : Valid h₂ k₂ c₂ z₂ d N m A₂ κ σ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p+q = 1)
    (hh : 0 < h) (ha : 0 < h₁) (hb : 0 < h₂)
    (eh : h = p*h₁+q*h₂) (ek : k = p*k₁+q*k₂)
    (ec : c = p*c₁+q*c₂) (ez : z = p*z₁+q*z₂)
    (eA : A ≤ p*A₁+q*A₂) :
    Valid h k c z d N m A κ σ := by
  intro J S w hS hw hbudget
  have h₄ : meanBill h k c z d N S w ≤
      p*meanBill h₁ k₁ c₁ z₁ d N S w + q*meanBill h₂ k₂ c₂ z₂ d N S w := by
    unfold meanBill meanCell
    rw [mul_sum,mul_sum,←sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum,mul_sum,←sum_add_distrib]
    refine sum_le_sum fun j _ => scaled_chord hp hq hh ha hb eh ?_
    rw [ez,ek,ec]
    linarith only [congrArg (fun y => y*d*meanDebt S w i (i+j+1)) hs]
  have h₅ := strict_blend hp hq hs (h₀ S w hS hw hbudget) (h₃ S w hS hw hbudget)
  linarith only [h₄,h₅,eA]

end FS16Aster71.Layers
end
end

/- AsterSupply71 -/
section
/-! Interface to physical interpolation. At each multiplicity
level retain the span of its physical rows and the sum of these ranks. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

variable {P : ℕ → MvPolynomial Coord E → Prop} {N l : ℕ} {f κ ε σ : ℚ}

structure Supply (T : Finset J) (y : J → Coord → E) (a w N : ℕ)
    (P : ℕ → MvPolynomial Coord E → Prop) (σ : ℚ) where
  spaces : ℕ → Submodule E (MvPolynomial Coord E)
  proper : ∀ j < N,Stage T y a w (j+1) (spaces j)
  rows : ∀ j < N,spaces j ≤ Submodule.span E {F | P (j+1) F}
  lower : σ ≤ ((∑ j ∈ range N,finrank E (spaces j):ℕ):ℚ)

namespace Supply
variable (h : Supply T y a w N P σ)
include h

theorem extra (hp : Prior D T y a w r t z)
    (hH : TypeCap H b u) (hc : IsRelPrime D H)
    (hs : (occupancy a w b u r t z N:ℚ) < σ) :
    ∃ j < N, ∃ F,P (j+1) F ∧ ¬H^(j+1) ∣ F := by
  by_contra! ht
  have hh (j) (hj : j < N) : ∀ F ∈ h.spaces j,H^(j+1) ∣ F := by
    have hm : Submodule.span E {F | P (j+1) F} ≤
        (Ideal.span {H^(j+1)}).restrictScalars E :=
      Submodule.span_le.mpr (fun F hF => Ideal.mem_span_singleton.mpr (ht j hj F hF))
    exact fun F hF => Ideal.mem_span_singleton.mp (hm (h.rows j hj hF))
  apply hs.not_ge
  refine h.lower.trans (Nat.cast_le.mpr (sum_le_sum fun j hj => ?_))
  exact (h.proper j (mem_range.mp hj)).forced hp hH hc (hh _ (mem_range.mp hj))

theorem layer [Infinite E] {L : ℕ} (hl : 0 < L) (hb : L ≤ b)
    (hd : Tested B H b u l S y e f κ)
    (hp : Prior D T y a w r t z) (hS : S ⊆ T) (hD : ∀ x ∈ S,eval (y x) D ≠ 0)
    (hm : Margin B b u l a w S.card f κ ε)
    (hS₀ : S.Nonempty) (hh : 0 < strength B l b u) (hj : j < N) :
    finrank E (h.spaces j) ≤
      roomAt a w b u r t z (j+1) +
      ∑ i ∈ range (min (j+1) (depthBound a r z L)),
        meanCell (strength B l b u) (charge B l b u b u) (charge B l b u r t)
          (center B l b u a w r t z ε) (density f S.card) S e i (j+1) := by
  have hH : TypeCap H b u := by
    have h₁ := hd.model.degree
    have h₂ := hd.model.index
    rw [hd.model.room.first,one_weight] at h₁
    rw [hd.model.room.second] at h₂
    exact ⟨hd.model.prime,h₁,h₂⟩
  refine (Nat.cast_le.mpr ((h.proper j hj).rank_trim hp hH hl hb)).trans ?_
  rw [Nat.cast_add,Nat.cast_sum]
  refine add_le_add le_rfl (sum_le_sum fun i _ => ?_)
  have hs : (0:ℚ) < S.card := Nat.cast_pos.mpr (card_pos.mpr hS₀)
  have hdens : density f S.card * meanDebt S e i (j+1) =
      (720/f)*((∑ x ∈ S,((j+1)-i*e x)*e x:ℕ):ℚ) := by
    unfold density meanDebt debt
    rw [←Nat.cast_sum]
    field_simp
  unfold meanCell scaled center
  rw [hdens,le_div_iff₀ (by positivity),mul_comm]
  exact hd.residual_bound hm hp (h.proper j hj) hS hD i

theorem account [Infinite E] {L : ℕ} (hl : 0 < L) (hb : L ≤ b) (hn : N ≤ 144500)
    (hd : Tested B H b u l S y e f κ)
    (hp : Prior D T y a w r t z) (hS : S ⊆ T) (hD : ∀ x ∈ S,eval (y x) D ≠ 0)
    (hm : Margin B b u l a w S.card f κ ε)
    (hS₀ : S.Nonempty) (hh : 0 < strength B l b u) :
    σ ≤ occupancy a w b u r t z N +
      meanBill (strength B l b u) (charge B l b u b u) (charge B l b u r t)
        (center B l b u a w r t z ε) (density f S.card) (depthBound a r z L) S e := by
  have h₀ := sum_le_sum (s:=range N) fun j hj =>
    h.layer hl hb hd hp hS hD hm hS₀ hh (mem_range.mp hj)
  rw [sum_add_distrib,←Nat.cast_sum,←Nat.cast_sum] at h₀
  have h₁ := triangle_trim
    (meanCell (strength B l b u) (charge B l b u b u) (charge B l b u r t)
      (center B l b u a w r t z ε) (density f S.card) S e)
    (fun i j => scaled_pos ..) N (depthBound a r z L) hn
  unfold meanBill occupancy
  exact h.lower.trans (h₀.trans (add_le_add le_rfl h₁))

end Supply
end FS16Aster71.Layers
end
end

end
end

/- Arc020 -/
set_option linter.all false
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.



set_option linter.all false
set_option Elab.async false
section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/- AsterOccupancy71 -/
section
/-! Occupancy is nonincreasing and convex in the width of the new equation. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Layers
open Finset
open scoped Classical
variable {i j x n m N e : ℕ} {h k c d p q y r s z a b t : ℚ}

open Census

def terms (a w c : ℕ) := ∑ g ∈ range (w/3+1),
  ∑ k ∈ range ((w-3*g)/2+1), ∑ j ∈ range (w-3*g-2*k+1),
    (a+1-(c+(1*g+k+j)))

theorem debit_eq (a w c d : ℕ) :
    debit a w c d = if d ≤ w then terms a (w-d) c else 0 := by
  unfold debit terms
  by_cases hd : d ≤ w
  · rw [if_pos hd]
    by_cases hc : c ≤ a
    · rw [if_pos ⟨hc,hd⟩,count_raw (standardS flat_standard) (standardT flat_standard)
        (show 0 < 3 by decide)]
      unfold raw
      refine sum_congr rfl fun g _ => sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
      omega
    rw [if_neg (by simp [hc])]
    symm
    refine sum_eq_zero fun g _ => sum_eq_zero fun k _ => sum_eq_zero fun j _ => ?_
    omega
  simp [hd]

theorem debit_width {c c' : ℕ} (h : c ≤ c') (a w d : ℕ) :
    debit a w c' d ≤ debit a w c d := by
  rw [debit_eq,debit_eq]
  split_ifs
  · exact sum_le_sum fun _ _ => sum_le_sum fun _ _ =>
      sum_le_sum fun _ _ => Nat.sub_le_sub_left (Nat.add_le_add_right h _) _
  exact le_rfl

theorem occupancy_width {b b' : ℕ} (h : b ≤ b') (a w u r t z N : ℕ) :
    occupancy a w b' u r t z N ≤ occupancy a w b u r t z N :=
  sum_le_sum fun j _ => debit_width (Nat.add_le_add_left (Nat.mul_le_mul_left (j+1) h) _) _ _ _

theorem sub_blend {c l v : ℕ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p+q = 1)
    (hb : (c:ℚ) = p*l+q*v) (a : ℕ) :
    ((a-c:ℕ):ℚ) ≤ p*((a-l:ℕ):ℚ)+q*((a-v:ℕ):ℚ) := by
  by_cases h : c ≤ a
  · rw [Nat.cast_sub h,hb]
    have h₁ : (a:ℚ) ≤ l+((a-l:ℕ):ℚ) := by
      exact_mod_cast (show a ≤ l+(a-l) by omega)
    have h₂ : (a:ℚ) ≤ v+((a-v:ℕ):ℚ) := by
      exact_mod_cast (show a ≤ v+(a-v) by omega)
    linarith only [mul_le_mul_of_nonneg_left h₁ hp,mul_le_mul_of_nonneg_left h₂ hq,
      congrArg (fun y => y*(a:ℚ)) hs]
  rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero]
  positivity

theorem debit_blend {c l v : ℕ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p+q = 1)
    (hb : (c:ℚ) = p*l+q*v) (a w d : ℕ) :
    (debit a w c d:ℚ) ≤ p*debit a w l d+q*debit a w v d := by
  rw [debit_eq,debit_eq,debit_eq]
  split_ifs
  · unfold terms
    simp only [Nat.cast_sum]
    rw [mul_sum,mul_sum,←sum_add_distrib]
    refine sum_le_sum fun g _ => ?_
    rw [mul_sum,mul_sum,←sum_add_distrib]
    refine sum_le_sum fun k _ => ?_
    rw [mul_sum,mul_sum,←sum_add_distrib]
    refine sum_le_sum fun j _ => sub_blend hp hq hs ?_ _
    simp only [Nat.cast_add,hb,Nat.cast_mul,Nat.cast_one,one_mul]
    linarith only [congrArg (fun y => y*((g:ℚ)+k+j)) hs]
  simp

theorem occupancy_blend {b l v : ℕ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p+q = 1)
    (hb : (b:ℚ) = p*l+q*v) (a w u r t z N : ℕ) :
    (occupancy a w b u r t z N:ℚ) ≤
      p*occupancy a w l u r t z N+q*occupancy a w v u r t z N := by
  unfold occupancy roomAt
  simp only [Nat.cast_sum]
  rw [mul_sum,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun j _ => debit_blend hp hq hs ?_ _ _ _
  simp only [Nat.cast_add,Nat.cast_mul,hb]
  linarith only [congrArg (fun y => y*((j+1-z:ℕ):ℚ)*r) hs]

end FS16Aster71.Layers
end
end

/- AsterRateBlend71 -/
section
/-! The normalized costs depend affinely on the jet degree and the slope. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

variable {v l : ℕ} {p₀ q₀ s s₁ s₂ h k h₁ h₂ k₁ k₂ : ℚ}
variable (hp : 0 ≤ p₀) (hq : 0 ≤ q₀) (hs : p₀+q₀ = 1)
  (hb : (b:ℚ) = p₀*l+q₀*v) (he : s = p₀*s₁+q₀*s₂)

theorem blend_pos (hh : 0 < h₁) (hg : 0 < h₂)
    (hp : 0 ≤ p₀) (hq : 0 ≤ q₀) (hs : p₀+q₀ = 1)
    (eh : h = p₀*h₁+q₀*h₂) : 0 < h := by
  rw [eh]
  rcases hp.eq_or_lt with h₀|h₀
  · subst p₀
    simp only [zero_add] at hs
    simpa [hs] using hg
  positivity

theorem blend_le (h₀ : h₁ ≤ k₁) (h₃ : h₂ ≤ k₂)
    (hp : 0 ≤ p₀) (hq : 0 ≤ q₀)
    (eh : h = p₀*h₁+q₀*h₂) (ek : k = p₀*k₁+q₀*k₂) : h ≤ k := by
  rw [eh,ek]
  exact add_le_add (mul_le_mul_of_nonneg_left h₀ hp) (mul_le_mul_of_nonneg_left h₃ hq)

include hs in
theorem blend_const (a : ℚ) : a = p₀*a+q₀*a := by rw [←add_mul,hs,one_mul]

include hs hb he

theorem costH_blend (u : ℕ) :
    costH b u s = p₀*costH l u s₁+q₀*costH v u s₂ := by
  unfold costH
  rw [hb,he]
  linear_combination -220*(u:ℚ)*(vRate u:ℚ)^3*hs.symm

theorem costM_blend (u a w : ℕ) :
    costM b u s a w = p₀*costM l u s₁ a w+q₀*costM v u s₂ a w := by
  unfold costM
  rw [hb,he]
  linear_combination 20*(vRate u:ℚ)^2*(6*(u:ℚ)*a-11*(u:ℚ)*w)*hs.symm

theorem self_blend (u : ℕ) :
    costM b u s b u = p₀*costM l u s₁ l u+q₀*costM v u s₂ v u := by
  unfold costM
  rw [hb,he]
  linear_combination -220*(u:ℚ)^2*(vRate u:ℚ)^2*hs.symm

theorem center_blend (u a w r t z : ℕ) (ε : ℚ) :
    costM b u s (a+3) (w+3) + ε + z*costM b u s r t =
      p₀*(costM l u s₁ (a+3) (w+3) + ε + z*costM l u s₁ r t)+
      q₀*(costM v u s₂ (a+3) (w+3) + ε + z*costM v u s₂ r t) := by
  rw [costM_blend hs hb he,costM_blend hs hb he]
  linear_combination ε*hs.symm

end FS16Aster71.Layers
end
end

/- AsterGate71 -/
section
/-! Every intermediate test follows from the two endpoint tests and the common error tolerance. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

variable {p₀ q₀ s s₁ s₂ κ ε τ f σ : ℚ} {l v : ℕ}

variable {L₀ : ℕ}

structure Gate (a w b u r t z n m L₀ : ℕ) (s f κ ε τ σ : ℚ) : Prop where
  first : 33*(vRate u:ℚ) ≤ s
  second : 40*(b:ℚ) ≤ s+40
  pos : 0 < costH b u s
  cap : costM b u s b u ≤ κ
  horizontal : ((a+3:ℕ):ℚ)*20 ≤ τ*s
  vertical : ((w+3:ℕ):ℚ) ≤ τ*vRate u
  margin : 117532*costM b u s (a+3) (w+3)*τ*min (density f n+κ/2) (2*density f n+κ/6) ≤ ε^2*f
  valid : Valid (costH b u s) (costM b u s b u) (costM b u s r t)
    (costM b u s (a+3) (w+3) + ε + z*costM b u s r t) (density f n)
    (depthBound a r z L₀) m (occupancy a w b u r t z a) κ σ
  size : a ≤ 144500

namespace Gate

theorem blend (h₁ : Gate a w l u r t z n m L₀ s₁ f κ ε τ σ)
    (h₂ : Gate a w v u r t z n m L₀ s₂ f κ ε τ σ)
    (hp : 0 ≤ p₀) (hq : 0 ≤ q₀) (hs : p₀+q₀ = 1)
    (hb : (b:ℚ) = p₀*l+q₀*v) (he : s = p₀*s₁+q₀*s₂) :
    Gate a w b u r t z n m L₀ s f κ ε τ σ := by
  have hh := costH_blend hs hb he u
  have hk := self_blend hs hb he u
  have hm := costM_blend hs hb he u (a+3) (w+3)
  have h₀ := blend_pos h₁.pos h₂.pos hp hq hs hh
  refine ⟨blend_le h₁.first h₂.first hp hq (blend_const hs _) he,
    blend_le h₁.second h₂.second hp hq ?_ ?_,h₀,
    blend_le h₁.cap h₂.cap hp hq hk (blend_const hs _),
    blend_le h₁.horizontal h₂.horizontal hp hq (blend_const hs _) ?_,h₁.vertical,
    blend_le h₁.margin h₂.margin hp hq ?_ (blend_const hs _),
    Valid.blend h₁.valid h₂.valid hp hq hs h₀ h₁.pos h₂.pos hh hk
      (costM_blend hs hb he ..) (center_blend hs hb he ..) (occupancy_blend hp hq hs hb ..),h₁.size⟩
  · rw [hb];ring
  · rw [he];linarith only [hs]
  · rw [he];ring
  rw [hm];ring

variable (h : Gate a w b u r t z n m L₀ s f κ ε τ σ)
include h

theorem gauge_for {j : ℕ} (hu : 3 ≤ u) (hb : b ≤ 251)
    (hl : 1 ≤ l) (hl' : l ≤ 251) (he : l*s = j) :
    ∃ B : Box Coord,∃ l, Gauge B b u l s := by
  apply gauge hu hb h.first _ hl hl' he
  rcases b with _|b
  · simp only [Nat.zero_sub,Nat.cast_zero,mul_zero]
    exact le_trans (by positivity) h.first
  have hh := h.second
  rw [Nat.add_sub_cancel]
  push_cast at hh
  linarith only [hh]

theorem fit (hg : Gauge B b u l s) (ht : 0 ≤ τ) (hε : 0 < ε) :
    Margin B b u l a w n f κ ε := by
  have hl : 0 < (l:ℚ) := Nat.cast_pos.mpr hg.speed.pos
  refine ⟨hε,τ,ht,?_,?_,?_⟩
  · rw [div_mul_eq_mul_div,le_div_iff₀ hl]
    have h₁ := mul_le_mul_of_nonneg_left h.horizontal hl.le
    have h₂ := congrArg (fun x => τ*x) hg.hor
    linarith only [h₁,h₂]
  · rw [hg.vert,Nat.cast_mul,←mul_assoc,div_mul_cancel₀ _ hl.ne']
    exact h.vertical
  rw [hg.mixed_eq]
  exact h.margin

end Gate

end FS16Aster71.Layers
end
end

/- AsterLicense71 -/
section
/-! The common-denominator interpolation for points of an integral interval. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

variable {s κ ε τ f σ : ℚ} {l v : ℕ}

def Licensed (a w b u r t z n : ℕ) (f σ : ℚ) : Prop :=
  ∃ (B : Box Coord) (l m L₀ : ℕ) (s κ ε τ : ℚ),
    b ≤ m ∧ 0 < L₀ ∧ L₀ ≤ b ∧ 0 < ε ∧ 0 ≤ τ ∧ Gauge B b u l s ∧ Gate a w b u r t z n m L₀ s f κ ε τ σ

theorem bracket {s₁ s₂ : ℕ} (hl : l ≤ b) (hv : b ≤ v) (hc : v ≤ 251) :
    ∃ (p q : ℚ) (i j : ℕ),0 ≤ p ∧ 0 ≤ q ∧ p+q=1 ∧ (b:ℚ)=p*l+q*v ∧
      1 ≤ i ∧ i ≤ 251 ∧ i*(p*s₁+q*s₂) = (j:ℚ) := by
  rcases lt_or_eq_of_le (hl.trans hv) with ht|ht
  · have h₀ : (0:ℚ) < (v:ℚ)-l := sub_pos.mpr (by exact_mod_cast ht)
    have h₁ : (l:ℚ) ≤ b := by exact_mod_cast hl
    have h₂ : (b:ℚ) ≤ v := by exact_mod_cast hv
    refine ⟨((v:ℚ)-b)/(v-l),((b:ℚ)-l)/(v-l),v-l,(v-b)*s₁+(b-l)*s₂,
      div_nonneg (sub_nonneg.mpr h₂) h₀.le,div_nonneg (sub_nonneg.mpr h₁) h₀.le,
      ?_,?_,by omega,by omega,?_⟩
    · field_simp
      ring
    · field_simp
      ring
    rw [Nat.cast_sub ht.le,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hv,
      Nat.cast_sub hl]
    field_simp
  have he : b=l := by omega
  exact ⟨1,0,1,s₁,by decide,by decide,by norm_num,by simp [he],
    by decide,by decide,by simp⟩

theorem Licensed.between {s₁ s₂ : ℕ} (hl₀ : 0 < l)
    (h₁ : Gate a w l u r t z n v l (s₁:ℚ) f κ ε τ σ)
    (h₂ : Gate a w v u r t z n v l (s₂:ℚ) f κ ε τ σ)
    (hε : 0 < ε) (hτ : 0 ≤ τ)
    (hu : 3 ≤ u) (hc : v ≤ 251) (hl : l ≤ b) (hv : b ≤ v) :
    Licensed a w b u r t z n f σ := by
  obtain ⟨p,q,i,j,hp,hq,hs,hb,hi,hi',he⟩ := bracket (s₁:=s₁) (s₂:=s₂) hl hv hc
  have hh := Gate.blend h₁ h₂ hp hq hs hb rfl
  obtain ⟨B,l,hg⟩ := hh.gauge_for hu (hv.trans hc) hi hi' he
  exact ⟨B,l,_,_,_,_,_,_,hv,hl₀,hl,hε,hτ,hg,hh⟩

theorem origin_gauge (hu : 3 ≤ u) (hb : b ≤ 251) :
    ∃ B : Box Coord,∃ l,Gauge B b u l (originRate b u) := by
  have h₁ : 33*vRate u ≤ originRate b u := le_max_left ..
  have h₂ : 40*(b-1) ≤ originRate b u := le_max_right ..
  exact gauge (l:=1) hu hb (by exact_mod_cast h₁) (by exact_mod_cast h₂)
    (by decide) (by decide) (j:=originRate b u) (by simp)

end FS16Aster71.Layers
end
end

/- AsterDeny71 -/
section
/-! Application of a licensed numerical interval to the full unaided layer bound. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

variable {s κ ε τ f σ : ℚ} {l : ℕ} {P : ℕ → MvPolynomial Coord E → Prop}
  [Infinite E]

theorem Gate.deny {L₀ : ℕ} (h : Gate a w b u r t z n m L₀ s f κ ε τ σ)
    (hh : Supply T y a w a P σ) (hp : Prior D T y a w r t z)
    (he : 0 < ε) (hτ : 0 ≤ τ) (hm : b ≤ m) (hl₀ : 0 < L₀) (hb₀ : L₀ ≤ b)
    (hg : Gauge B b u l s)
    (ht : Tested B H b u l S y e f κ)
    (hS : S ⊆ T) (hn : S.card = n) (hS' : S.Nonempty)
    (hD : ∀ x ∈ S,eval (y x) D ≠ 0) : False := by
  subst n
  have h₀ : 0 < strength B l b u := hg.volume_eq.symm ▸ h.pos
  have h₁ := hh.account hl₀ hb₀ h.size ht hp hS hD (h.fit hg hτ he) hS' h₀
  have h₂ := h.valid S e hS' (fun x hx =>
    ⟨ht.positive x hx,(ht.orders x hx).upper.trans (le_trans (by
      have hd := ht.model.degree
      rw [hg.first,one_weight] at hd
      exact hd.le) hm)⟩) ht.budget
  simp only [center,hg.volume_eq,hg.mixed_eq] at h₁
  exact h₂.not_ge h₁

theorem Licensed.deny (h : Licensed a w b u r t z n f σ)
    (hh : Supply T y a w a P σ) (hp : Prior D T y a w r t z)
    (hH : TypeCap H b u) (hi : 3 ∈ H.vars) (hd : pderiv 3 H ≠ 0)
    (ha : Accessible (Ideal.span {H})) (hf : 0 < f)
    (hS : S ⊆ T) (hn : S.card = n) (hS' : S.Nonempty)
    (hD : ∀ x ∈ S,eval (y x) D ≠ 0)
    (hX : ∀ x ∈ S,eval (y x) H = 0)
    (hc : ∀ {B : Box Coord} {l : ℕ}, Band B H b u (sRate b u) (vRate u) l →
      ∀ e : J → ℕ, (∀ x ∈ S,H ∈ thick (y x) (e x)) → 0 < ∑ x ∈ S,e x →
        B.Scene H S y e (f/(l:ℚ)^2) (117532/(l:ℚ))) : False := by
  obtain ⟨B,l,m,L₀,s,κ,ε,τ,hm,hl₀,hb₀,hε,hτ,hg,ha'⟩ := h
  choose e he using fun x => Exact.of_ne (y x) hH.prime.ne_zero
  have hv (x) (hx : x ∈ S) : 0 < e x := (he x).vanishes.mp (hX x hx)
  have hsum : 0 < ∑ x ∈ S,e x := sum_pos hv hS'
  have ht : Tested B H b u l S y e f κ :=
    ⟨hH.model hg.toRoom,ha,hd,hg.speed.pos,hf,
      hc (hg.band hH hi) e (fun x _ => (he x).contact) hsum,fun x _ => he x,hv,
      (hg.mixed_eq _ _).le.trans ha'.cap⟩
  exact ha'.deny hh hp hε hτ hm hl₀ hb₀ hg ht hS hn hS' hD

end FS16Aster71.Layers
end
end

/- AsterShortPartial71 -/
section
/-! Take an ordinary partial directly on the undivided auxiliary equation. This preserves contact on singular as well as regular samples. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

variable {k : Type} [Field k] [Algebra (Polynomial k) E]
  {R : MvPolynomial Coord (Polynomial k)} {p : ℕ}

theorem sheet_partial (h : Sheet Fin.val n m R) :
    Sheet Fin.val n m (pderiv 3 R) := by
  have hs (x) (hx : x ∈ (pderiv 3 R).support) :
      x+Finsupp.single 3 1 ∈ R.support := by
    rw [MvPolynomial.mem_support_iff,coeff_pderiv] at hx
    exact MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hx)
  constructor
  · intro x hx
    have hd := h.1 _ (hs _ hx)
    rw [map_add Finsupp.degree,Finsupp.degree_single] at hd
    rw [coeff_pderiv,←Nat.cast_one (R:=Polynomial k),←Nat.cast_add]
    exact Nat.add_le_add_right Polynomial.natDegree_mul_le _ |>.trans (by
      rw [Polynomial.natDegree_natCast];omega)
  intro x hx
  have h₂ := h.2 _ (hs _ hx)
  rw [map_add,map_add,Finsupp.degree_single] at h₂
  omega

theorem short_partial (h : ShortEq k F) : ShortEq k (pderiv 3 F) := by
  obtain ⟨R,n,m,hs,hn,rfl⟩ := h
  exact ⟨_,n,m,sheet_partial hs,hn,pderiv_map⟩

theorem drop_power [CharP E p] (h : Prime H) (hd : pderiv 3 H ≠ 0)
    (hj : 0 < j) (hp : j < p)
    (hF : ¬H^(j+1) ∣ F) (hj' : H^j ∣ F) :
    ¬ H^j ∣ pderiv 3 F := by
  obtain ⟨G,rfl⟩ := hj'
  have hG : ¬H ∣ G := by
    intro h₀
    exact hF (by rw [pow_succ];exact mul_dvd_mul_left _ h₀)
  have h₀ : (j:E) ≠ 0 :=
    fun hz => Nat.not_dvd_of_pos_of_lt hj hp ((CharP.cast_eq_zero_iff E p j).mp hz)
  have h₁ : ¬ H ∣ (j:MvPolynomial Coord E) := by
    intro he
    have hu : IsUnit (j:MvPolynomial Coord E) := by
      rw [←map_natCast (MvPolynomial.C (σ:=Coord) (R:=E))]
      exact (isUnit_iff_ne_zero.mpr h₀).map _
    exact h.not_isUnit (isUnit_of_dvd_unit he hu)
  intro hx
  rw [pderiv_mul,pderiv_pow] at hx
  have hy := (dvd_add_left (dvd_mul_right (H^j) (pderiv 3 G))).mp hx
  have hz : H^(j-1)*H ∣ H^(j-1)*((j:MvPolynomial Coord E)*pderiv 3 H*G) := by
    rw [←pow_succ,Nat.sub_add_cancel hj]
    convert hy using 1
    ring
  have hw := (mul_dvd_mul_iff_left (pow_ne_zero (j-1) h.ne_zero)).mp hz
  have hs := (h.dvd_or_dvd ((h.dvd_or_dvd hw).resolve_right hG)).resolve_left h₁
  exact partial_out hd (Ideal.mem_span_singleton.mpr hs)

end FS16Aster71.Layers
end
end

/- AsterAuxiliary71 -/
section
/-! The smaller interpolation scale produces an independent physical equation of degree at most 7619. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

variable {k : Type} [Field k] [Algebra (Polynomial k) E]
  [CharP E 2130706433] {σ : ℚ}

def brief (k : Type) [Field k] [Algebra (Polynomial k) E] (T : Finset J)
    (y : J → Coord → E) (a j : ℕ) (F : MvPolynomial Coord E) :=
  F.totalDegree ≤ a ∧ WeightCap Fin.val 3284 F ∧ ShortEq k F ∧ ∀ x ∈ T,F ∈ thick (y x) j

def aux (k : Type) [Field k] [Algebra (Polynomial k) E] (T : Finset J)
    (y : J → Coord → E) (a : ℕ) (H : MvPolynomial Coord E) :=
  ∃ F,F ∉ Ideal.span {H} ∧ F.totalDegree ≤ a ∧ WeightCap Fin.val 3284 F ∧ ShortEq k F ∧ ∀ x ∈ T,eval (y x) F = 0

theorem brief.lower (h : brief k T y a (j+1) F) : brief k T y a j F :=
  ⟨h.1,h.2.1,h.2.2.1,fun x hx => thick_anti _ (Nat.le_succ j) (h.2.2.2 _ hx)⟩

theorem brief.diff (h : brief k T y a (j+1) F) : brief k T y a j (pderiv 3 F) := by
  refine ⟨?_,((h.2.1.pd 3).mono (Nat.sub_le ..)),short_partial h.2.2.1,fun x hx => partial_thick 3 (h.2.2.2 x hx)⟩
  exact total_of_cap (((WeightCap.of_total h.1).pd _).mono (Nat.sub_le ..))

theorem brief.extract (h : brief k T y a (j+1) F) (hh : Prime H)
    (hd : pderiv 3 H ≠ 0) (hj : j < 2130706433) (hf : ¬H^(j+1) ∣ F) :
    aux k T y a H := by
  induction j generalizing F with
  | zero =>
    rw [zero_add,pow_one] at hf
    refine ⟨F,fun he => hf (Ideal.mem_span_singleton.mp he),h.1,h.2.1,h.2.2.1,fun x hx => ?_⟩
    rw [←aeval_eq_eval,←thick_one]
    exact h.2.2.2 x hx
  | succ j ih =>
    by_cases hn : H^(j+1) ∣ F
    · exact ih h.diff (by omega) (drop_power hh hd (by omega) hj hf hn)
    exact ih h.lower (by omega) hn

theorem Supply.auxiliary (h : Supply T y a w a (brief k T y a) σ)
    (hp : Prior D T y a w r t z) (hH : TypeCap H b u) (hd : pderiv 3 H ≠ 0)
    (hc : IsRelPrime D H) (ha : a ≤ 2130706433)
    (hs : (occupancy a w b u r t z a:ℚ) < σ) :
    aux k T y a H := by
  obtain ⟨j,hj,F,hF,hn⟩ := h.extra hp hH hc hs
  exact hF.extract hH.prime hd (hj.trans_le ha) hn

theorem aux.subset (h : aux k T y a H) (hS : S ⊆ T) :
    aux k S y a H := by
  obtain ⟨F,hF,h₁,h₂,h₂',h₃⟩ := h
  exact ⟨F,hF,h₁,h₂,h₂',fun x hx => h₃ x (hS hx)⟩

end FS16Aster71.Layers
end
end

/- AsterLowerCount71 -/
section
/-! A single upper bound for both projected indices, with
room to charge the worst allowed first degree in the test. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D : Ideal (MvPolynomial Coord E)} {G : Graph E} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  {i₀ : Coord} [Infinite E]

namespace Census
open MvPolynomial
variable {b₀ u₀ : ℕ} {w₀ : K → ℕ} {a₀ : ℚ}
  [CharP E 2130706433]

def projectedCost (b u : ℚ) (s v : ℕ) :=
  (planeFee s v:ℚ)*((2*b-u)*(v:ℚ)^2+2*u*v*(2*(s:ℚ)-v))/4

theorem TypeCap.lower_count
    (hc : TypeCap R b₀ u₀)
    (hj : JetData f ι (ν Polynomial.X) d j₀ T 3 n)
    (hr : r.Valid b.d) (hd : PhysicalBase k d ι n) (h₀ : ShortEq k R)
    (ht : T.Nonempty) (he : ∀ z ∈ T,eval (j₀ z) R = 0)
    (hu : 0 < u₀) (h3 : 3 ∉ R.vars)
    (hb : b₀ ≤ y) (hdeg : y ≤ 251) (hs : 2*(y-1) ≤ s)
    (hv : 2*u₀-1 ≤ v₀) (hw : v₀ < s) :
    (T.card:ℚ) ≤ projectedCost y u₀ s v₀ := by
  obtain ⟨i,hi,ha⟩ := hc.active_last
  have hi' := hc.variable_pos hu ha
  have hne : i ≠ 3 := by rintro rfl;exact h3 hi
  have h₃ : i < 3 := by fin_cases i <;> first | decide | contradiction
  let B₀ := scalarBox (6*s) v₀ (by omega) (by omega)
  have hR : Room B₀ := ⟨standard _ _,show 6*v₀ < 6*s by omega,dvd_mul_right _ _⟩
  have hsp : Speeds B₀ 6 s v₀ :=
    ⟨hR.first,hR.second,by decide,by omega,by omega,le_rfl,le_rfl⟩
  have hl := (hc.model hR).thin hj hr hd h₀ hi ha h₃ ht he hsp (by omega) (by omega) (by omega)
  refine hl.trans ?_
  change ((planeFee s v₀:ℚ)/(6:ℚ)^2) * mixed (↑(6*s:ℕ)) (↑(6*v₀:ℕ)) b₀ u₀ 1 3 ≤ _
  unfold mixed projectedCost
  push_cast
  have hb' : (b₀:ℚ) ≤ y := by exact_mod_cast hb
  linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb' (sq_nonneg (v₀:ℚ))) (Nat.cast_nonneg (planeFee s v₀) : (0:ℚ) ≤ _)]

end Census
end FS16Aster71
end
end

/- AsterSetup71 -/
section
/-! The general setup works after extension of scalars. The physical setup retains both scales and the constant subfield. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {E : Type} [Field E] [Infinite E] [CharP E 2130706433]
  {k : Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {b u i j m n a w q r t z l v : ℕ}
  {f : Family} {T S : Finset K} {y : K → Coord → E} {e : K → ℕ}
  {A C₀ σ s : ℚ}

local notation "ν" => algebraMap (Polynomial k) E

def longSum : ℚ := 40072934503933109390020988/46253
def shortSum : ℚ := 15152102265927410076/46253

structure Setup (f : Family) (y : K → Coord → E) where
  basis : f.Basis
  rate : Rate
  rates : rate.Valid basis.d
  ι : K →+* E
  base : E
  d : Derivation ℤ E E
  jets : JetData f ι base d y f.labels 3 2130706433
  supply : Supply f.labels y 144500 63000 144500 (fun _ _ => True) longSum

structure Concrete (k : Type) [Field k] [Algebra (Polynomial k) E]
    (f : Family) (y : K → Coord → E) extends Setup f y where
  base_eq : base = algebraMap (Polynomial k) E Polynomial.X
  properties : PhysicalBase k d ι 2130706433
  supply' : Supply f.labels y 7619 3284 7619 (brief k f.labels y 7619) shortSum

structure Incidence (f : Family) (y : K → Coord → E)
    (H : MvPolynomial Coord E) (b u : ℕ) (S : Finset K) : Prop extends TypeCap H b u where
  inside : S ⊆ f.labels
  nonempty : S.Nonempty
  vanishes : ∀ z ∈ S,eval (y z) H = 0

structure Full (f : Family) (y : K → Coord → E)
    (H : MvPolynomial Coord E) (b u : ℕ) (S : Finset K) : Prop
    extends Incidence f y H b u S where
  active : 3 ∈ H.vars
  small : b ≤ 251

theorem Incidence.restrict (h : Incidence f y H b u T) (hS : S ⊆ T) (hne : S.Nonempty) :
    Incidence f y H b u S :=
  ⟨h.toTypeCap,hS.trans h.inside,hne,fun z hz => h.vanishes z (hS hz)⟩

theorem Concrete.jets_at (g : Concrete k f y) (hS : S ⊆ f.labels) :
    JetData f g.ι (ν Polynomial.X) g.d y S 3 2130706433 := by
  rw [←g.base_eq]
  exact g.jets.sub hS le_rfl

theorem Incidence.projected (h : Incidence f y H b u T) (g : Concrete k f y)
    (hpoly : PolyBox k q H) (hq : q ≤ 1100000000)
    (hu : 0 < u) (h₀ : 3 ∉ H.vars) (hb : b ≤ m) (hm : m ≤ 251)
    (hw : 2*u-1 < 2*(m-1)) :
    (T.card:ℚ) ≤ projectedCost m u (↑(2*(m-1):ℕ)) (↑(2*u-1:ℕ)) :=
  h.toTypeCap.lower_count (g.jets_at h.inside) g.rates g.properties
    (hpoly.short hq (h.degree.le.trans (hb.trans hm)))
    h.nonempty h.vanishes hu h₀ hb hm le_rfl le_rfl hw

namespace Full
variable (h : Full f y H b u T)
include h

theorem restrict (hS : S ⊆ T) (hne : S.Nonempty) : Full f y H b u S :=
  ⟨h.toIncidence.restrict hS hne,h.active,h.small⟩

theorem low : 3 ≤ u := h.mem_index h.active

theorem derivative : pderiv 3 H ≠ 0 :=
  active_partial (h.degree.le.trans_lt (h.small.trans_lt (by decide : 251 < 2130706433))) h.active

theorem unit (g : Setup f y) (hg : Gauge B b u l s) :
    B.Scene H T y (fun _ => 1) (117532^2/(l:ℚ)^2) (117532/(l:ℚ)) :=
  (hg.band h.toTypeCap h.active).unit g.rates (by decide)
    (g.jets.sub h.inside le_rfl) h.vanishes h.nonempty

end Full
end FS16Aster71.Layers
end
end

/- AsterCuts71 -/
section
/-! Uniform cut, mandatory power, and graph estimates in the original slope. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {E : Type} [Field E] [Infinite E] [CharP E 2130706433]
  {k : Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {b u i j m n a w q r t z l v : ℕ}
  {f : Family} {T S : Finset K} {y : K → Coord → E} {e : K → ℕ}
  {A C₀ σ s : ℚ}

local notation "ν" => algebraMap (Polynomial k) E

def slice (b u a w : ℕ) : ℚ :=
  (117532^2/720)*costM b u (originRate b u) a w

def discard (b u : ℕ) : ℚ := slice b u b u

theorem Gauge.convert (h : Gauge B b u l (originRate b u)) (a w : ℕ) :
    (117532^2/(l:ℚ)^2)*mixed B.a B.b b u a w = slice b u a w := by
  rw [slice,←h.mixed_eq,←renormalize h.speed.pos]
  ring

theorem slice_pos (hu : 3 ≤ u) (hb : b ≤ 251) (a w : ℕ) : 0 ≤ slice b u a w := by
  obtain ⟨B,l,hg⟩ := origin_gauge hu hb
  rw [slice,←hg.mixed_eq]
  exact mul_nonneg (by positivity) (charge_nonneg hg.toRoom ..)

namespace Full
variable (h : Full f y H b u T)
include h

theorem singular (g : Setup f y) :
    ((T.filter (fun z => eval (y z) (pderiv 3 H) = 0)).card:ℚ) ≤ discard b u := by
  obtain ⟨B,l,hg⟩ := origin_gauge h.low h.small
  exact ((h.model hg.toRoom).derivative_bound (h.unit g hg) h.derivative).trans_eq
    (hg.convert ..)

theorem intersection (g : Setup f y) (hG : G ∈ flat.frame E a w) (hn : ¬H ∣ G)
    (hh : ∀ z ∈ T,eval (y z) G = 0) :
    (T.card:ℚ) ≤ slice b u a w := by
  obtain ⟨B,l,hg⟩ := origin_gauge h.low h.small
  rw [←cap_eq hg.toStandard] at hG
  have he := (h.model hg.toRoom).portion_bound (h.unit g hg)
    (fun h' => hn (Ideal.mem_span_singleton.mp h')) hG
  rw [filter_true_of_mem hh,hg.convert] at he
  exact he

theorem prior (g : Setup f y)
    (hh : slice b u a w < ((z:ℚ)+1)*((T.card:ℚ)-discard b u)) :
    Prior H f.labels y a w b u z := by
  obtain ⟨B,l,hg⟩ := origin_gauge h.low h.small
  apply Prior.of_model (h.model hg.toRoom) (h.unit g hg) h.derivative h.inside
  rw [hg.convert,hg.convert]
  exact hh

theorem graph_count (g : Concrete k f y) (hF : ShortEq k H) (hu : u = v+2)
    (hs : m ≤ 19) (hv : 0 < v) (hv' : v ≤ 3) (hy : b ≤ m+1) (hw : v ≤ m)
    (h₁ : firstCost m v ≤ A)
    (h₂ : pderiv 2 (pderiv 3 H) ≠ 0 → 3 ≤ v → secondCost m v ≤ A) :
    (T.card:ℚ) ≤ 566000000000000*A + discard b u := by
  subst u
  obtain ⟨B,l,hg⟩ := origin_gauge h.low h.small
  rw [discard,←hg.convert]
  exact (h.model hg.toRoom).graph_count g.properties (g.jets_at h.inside)
    g.rates (h.unit g.toSetup hg) hs hv hv' hy hw h.derivative hF h₁ h₂

end Full
end FS16Aster71.Layers
end
end

/- AsterAfford71 -/
section
/-! Connection from checked width intervals to the actual size of a factor, using either one or two physical scales. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {E : Type} [Field E] [Infinite E] [CharP E 2130706433]
  {k : Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {b u i j m n a w q r t z l v : ℕ}
  {f : Family} {T S : Finset K} {y : K → Coord → E} {e : K → ℕ}
  {A C₀ σ s : ℚ}

local notation "ν" => algebraMap (Polynomial k) E

def Plain (b u r t z n : ℕ) :=
  Licensed 144500 63000 b u r t z n (117532^2) longSum

def tierFee (u : ℕ) : ℕ :=
  if 15 ≤ u ∧ u ≤ 98 then max (Trace.price (vRate u)) 6102549800 else 7695000000

theorem tier_pos (u : ℕ) : 0 < (tierFee u:ℚ) := by
  unfold tierFee
  split
  · unfold Trace.price Trace.buffer
    positivity
  norm_num

def Afford (b u r t z n : ℕ) :=
  Plain b u r t z n ∨
    ((occupancy 7619 3284 b u r t z 7619:ℚ) < shortSum ∧
      Licensed 144500 63000 b u r t z n (if b ≤ 229 then tierFee u else 7695000000) longSum)

theorem Incidence.coprime (h : Incidence f y H b u T)
    (hd : ∀ z ∈ T,eval (y z) D ≠ 0) : IsRelPrime D H := by
  apply IsRelPrime.symm
  apply h.prime.irreducible.isRelPrime_iff_not_dvd.mpr
  rintro ⟨G,rfl⟩
  obtain ⟨z,hz⟩ := h.nonempty
  exact hd z hz (by rw [map_mul,h.vanishes z hz,zero_mul])

namespace Full
variable (h : Full f y H b u T)
include h

theorem plain (g : Setup f y) (hp : Prior D f.labels y 144500 63000 r t z)
    (hd : ∀ x ∈ T,eval (y x) D ≠ 0)
    (ha : Accessible (Ideal.span {H})) (h₀ : 0 < n)
    (he : Plain b u r t z n) : T.card < n := by
  by_contra! hn
  obtain ⟨S,hS,hs⟩ := exists_subset_card_eq hn
  refine Licensed.deny he g.supply hp h.toTypeCap h.active h.derivative ha
    (by positivity) (hS.trans h.inside) hs (card_pos.mp (hs.symm ▸ h₀))
    (fun x hx => hd x (hS hx)) (fun x hx => h.vanishes x (hS hx)) ?_
  intro B l hb e ho hw
  have hj := g.jets.sub (hS.trans h.inside) (le_refl (3 : Coord))
  exact hb.scene g.rates (by decide) hj ho hw (by positivity)
    (hb.ordinary g.rates (by decide) hj)

theorem afford (g : Concrete k f y) (hp : Prior D f.labels y 144500 63000 r t z)
    (hd : ∀ x ∈ T,eval (y x) D ≠ 0)
    (ha : Accessible (Ideal.span {H})) (hR : PolyBox k m H)
    (hm : m ≤ 1100000000) (h₀ : 0 < n) (he : Afford b u r t z n) :
    T.card < n := by
  rcases he with he|⟨hs₀,he⟩
  · exact h.plain g.toSetup hp hd ha h₀ he
  let cost : ℚ := if b ≤ 229 then tierFee u else 7695000000
  have hc : 0 < (cost:ℚ) := by
    unfold cost
    split
    · exact tier_pos u
    · norm_num
  have hx := g.supply'.auxiliary (hp.narrow (by decide) (by decide) le_rfl le_rfl le_rfl)
    h.toTypeCap h.derivative (h.coprime hd) (by decide) hs₀
  by_contra! hn
  obtain ⟨S,hS,hs⟩ := exists_subset_card_eq hn
  refine Licensed.deny he g.supply hp h.toTypeCap h.active h.derivative ha
    hc (hS.trans h.inside) hs (card_pos.mp (hs.symm ▸ h₀))
    (fun x hx => hd x (hS hx)) (fun x hx => h.vanishes x (hS hx)) ?_
  intro B l hb e ho hw
  have hj := g.jets_at (hS.trans h.inside)
  obtain ⟨F,hF,hdeg,hfw,hsf,hv⟩ := hx.subset (hS.trans h.inside)
  refine hb.scene g.rates (by decide) hj ho hw hc.le ?_
  split
  · rename_i hcap
    unfold tierFee
    split
    · rename_i hu
      obtain ⟨κ₀,hι⟩ := g.properties.inclusion
      have hn' := g.properties.length
      have hx' := g.rates.bounds.2.2.1
      have hs' := hcap
      refine (hj.wide_reduced (cut:=false) hb.speed hι g.properties.deriv g.properties.char g.rates
        (by omega) g.properties.upper g.rates.ceiling hb.scale hb.multiple
        (hb.speed.vertical.trans hb.room.flat.le)
        (by unfold sRate vRate;omega) (by unfold vRate;omega) (by unfold sRate vRate;omega)
        hb.law hb.deg hb.indexSpeed (by unfold sRate vRate;omega) hb.active hcap hu.2 hb.prime hR hm
        ⟨F,hF,hdeg.trans (by decide),hfw,(by simp),hsf,hv⟩).mono ?_
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr ((Trace.fresh_le _ _).trans (le_max_left _ _))) (by positivity)
    exact hb.solid g.rates g.properties hj hR hm ⟨F,hF,hdeg.trans (by decide),hsf,hv⟩
  
  · exact hb.solid g.rates g.properties hj hR hm ⟨F,hF,hdeg.trans (by decide),hsf,hv⟩

end Full
end FS16Aster71.Layers
end
end

/- AsterPaired71 -/
section
/-! The two degrees of a foreign prime together cost at most half of the original pair. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Factors
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical
local notation "Coord" => Fin 4

variable {E L : Type} [Field E] [Field L] [Algebra E L] [IsGalois E L]
  {H D : MvPolynomial Coord E}
  {F G P Q : MvPolynomial Coord L} {x : Coord → E}
  {a : Coord →₀ ℕ} {b u n m : ℕ}
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
local notation "Aut" => L ≃ₐ[E] L

theorem mapped_degree (ι : E →+* L) (H : MvPolynomial Coord E) :
    (MvPolynomial.map ι H).totalDegree = H.totalDegree := by
  rw [totalDegree,totalDegree,support_map_of_injective _ ι.injective]

theorem mapped_index (ι : E →+* L) (H : MvPolynomial Coord E) :
    idx (MvPolynomial.map ι H) = idx H := by
  unfold idx weightedTotalDegree
  rw [support_map_of_injective _ ι.injective]

theorem paired (h : TypeCap H b u) (hp : TypeCap P n m)
    (hd : P ∣ ρ H) (hn : ¬Prime (ρ H)) :
    2*n ≤ b ∧ 2*m ≤ u ∧
      ∃ Q : MvPolynomial Coord L,TypeCap Q n m ∧ Q ∣ ρ H ∧ ¬P ∣ Q := by
  obtain ⟨g,hg⟩ := moved h.prime hp.prime hd hn
  have hq : Prime (twist g P) := (MulEquiv.prime_iff _).mpr hp.prime
  have ht : TypeCap (twist g P) n m := ⟨hq,
    (mapped_degree g.toRingEquiv.toRingHom P).trans hp.degree,
    (mapped_index g.toRingEquiv.toRingHom P).trans hp.index⟩
  have h₀ := Covers.base hd g
  have hc := hp.prime.irreducible.isRelPrime_iff_not_dvd.mpr hg
  have hr := hc.mul_dvd hd h₀
  obtain ⟨W,hw⟩ := hr
  have hl := (map_ne_zero_iff ρ (MvPolynomial.map_injective _ (algebraMap E L).injective)).mpr
    h.prime.ne_zero
  have hw' : W ≠ 0 := right_ne_zero_of_mul (hw ▸ hl)
  have hp' := mul_ne_zero hp.prime.ne_zero hq.ne_zero
  have h₁ := (mapped_degree (algebraMap E L) H).trans h.degree
  have h₂ := (mapped_index (algebraMap E L) H).trans h.index
  rw [hw,totalDegree_mul_of_isDomain hp' hw',
    totalDegree_mul_of_isDomain hp.prime.ne_zero hq.ne_zero,hp.degree,ht.degree] at h₁
  rw [hw,idx,weight_mul _ hp' hw',weight_mul _ hp.prime.ne_zero hq.ne_zero,
    ←idx,←idx,hp.index,ht.index] at h₂
  exact ⟨by omega,by omega,_,ht,h₀,hg⟩

theorem first_factor (h : TypeCap H b u) :
    ∃ P : MvPolynomial Coord L,Prime P ∧ P ∣ ρ H := by
  have hn := (map_ne_zero_iff ρ (MvPolynomial.map_injective _ (algebraMap E L).injective)).mpr
    h.prime.ne_zero
  have hu : ¬IsUnit (ρ H) := by
    intro hu
    exact h.degree_pos.ne' <| ((mapped_degree (algebraMap E L) H).trans h.degree).symm.trans
      (isUnit_iff_totalDegree_of_isReduced.mp hu).2
  obtain ⟨Q,hQ,hd⟩ := WfDvdMonoid.exists_irreducible_factor hu hn
  exact ⟨Q,UniqueFactorizationMonoid.irreducible_iff_prime.mp hQ,hd⟩

end FS16Aster71.Factors
end
end

/- AsterExtendJets71 -/
section
/-! Extend the diagonal sample jets through a separable algebraic extension using the existing formally smooth lifting lemma. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Factors
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical
local notation "Coord" => Fin 4

variable {E L : Type} [Field E] [Field L] [Algebra E L] [IsGalois E L]
  {H D : MvPolynomial Coord E}
  {F G P Q : MvPolynomial Coord L} {x : Coord → E}
  {a : Coord →₀ ℕ} {b u n m : ℕ}
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
local notation "Aut" => L ≃ₐ[E] L

open Koala73.Protocol Layers

variable {f : Family} {y : K → Coord → E} {T : Finset K}
  {ι : K →+* E} {w : E} {d : Derivation ℤ E E}

def extended (L : Type) [Field L] [Algebra E L] (y : K → Coord → E) :=
  fun z => extPoint L (y z)

variable (L) in
theorem extend_jets (h : JetData f ι w d y T 3 n) :
    ∃ D : Derivation ℤ L L,JetData f ((algebraMap E L).comp ι)
      (algebraMap E L w) D (extended L y) T 3 n := by
  have := Algebra.FormallyEtale.of_isSeparable E L
  obtain ⟨D,hD⟩ := Koala73.Polar.prolong L d
  let j := algebraMap E L
  refine ⟨D,fun c => ?_,?_,fun i hi => ?_,fun a => ?_,h.inside,?_,fun z hz => ?_,
    fun z hz i hi => ?_⟩
  · rw [RingHom.comp_apply,hD,h.constant,map_zero]
  · rw [hD,h.unit,map_one]
  · simpa only [map_add,map_natCast,map_one] using
      ((map_ne_zero_iff j j.injective).mpr (h.char i hi))
  · simpa only [nodeAt,RingHom.comp_apply,map_sub] using
      ((map_ne_zero_iff j j.injective).mpr (h.fresh a))
  · intro x hx z hz he
    exact h.values hx hz (j.injective he)
  · change algebraMap E L (y z 0) = _
    rw [h.init z hz,translate,translate,←Polynomial.coeff_map,Polynomial.map_taylor,
      Polynomial.map_map]
  change D (algebraMap E L (y z i)) = algebraMap E L (y z _)
  rw [hD,h.aligned z hz i hi]

end FS16Aster71.Factors
end
end

/- AsterLiftSupply71 -/
section
/-! All ambient contact orders and the sum of ranks survive extension of the coefficient field. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Factors
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical
local notation "Coord" => Fin 4

variable {E L : Type} [Field E] [Field L] [Algebra E L]
  {H D : MvPolynomial Coord E}
  {F G P Q : MvPolynomial Coord L} {x : Coord → E}
  {a : Coord →₀ ℕ} {b u n m : ℕ}
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
local notation "Aut" => L ≃ₐ[E] L

open Koala73.Protocol Layers Module

variable {f : Family} {y : K → Coord → E} {T : Finset K}
  {V : Submodule E (MvPolynomial Coord E)} {j w : ℕ}

theorem map_around (x : Coord → E) (H : MvPolynomial Coord E) :
    around (extPoint L x) (ρ H) = ρ (around x H) := by
  induction H using MvPolynomial.induction_on with
  | C c => simp [around]
  | add H F ih ih' => rw [map_add,map_add,ih,ih',map_add,map_add]
  | mul_X H i ih => rw [map_mul,map_mul,ih,map_mul,map_mul];simp [around,extPoint]

theorem map_contact (h : H ∈ thick x j) : ρ H ∈ thick (extPoint L x) j := by
  refine in_thick.mpr fun i hi => ?_
  rw [map_around,coeff_map,in_thick.mp h i hi,map_zero]

def liftSpace (L : Type) [Field L] [Algebra E L] (V : Submodule E (MvPolynomial Coord E)) :=
  Submodule.span L (MvPolynomial.map (algebraMap E L) '' (V : Set (MvPolynomial Coord E)))

theorem lift_stage (h : Stage T y b w j V) :
    Stage T (extended L y) b w j (liftSpace L V) := by
  refine ⟨Submodule.span_le.mpr ?_,fun F hF z hz => ?_⟩
  · rintro _ ⟨G,hG,rfl⟩
    exact Extension.frame _ (h.cap hG)
  have he : liftSpace L V ≤ (thick (extended L y z) j).restrictScalars L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨G,hG,rfl⟩
    exact map_contact (h.contact _ hG z hz)
  exact he hF

theorem full_rank (V : Submodule E (MvPolynomial Coord E)) :
    Box.imageDim ⊥ V = finrank E V := by
  apply (Submodule.equivMapOfInjective _ _ _).finrank_eq.symm
  intro x y h
  exact sub_eq_zero.mp (Ideal.mem_bot.mp (Ideal.Quotient.eq_zero_iff_mem.mp
    ((map_sub (Ideal.Quotient.mk (⊥ : Ideal (MvPolynomial Coord E))) _ _).trans
      (sub_eq_zero.mpr h))))

theorem lift_rank (L : Type) [Field L] [Algebra E L] (h : Stage T y b w j V) :
    finrank E V ≤ finrank L (liftSpace L V) := by
  let _ := Submodule.finiteDimensional_of_le h.cap
  let _ := Submodule.finiteDimensional_of_le (lift_stage (L:=L) h).cap
  rw [←full_rank,←full_rank]
  exact Extension.rank bot_le (fun F hF => Submodule.subset_span ⟨_,hF,rfl⟩)

def long_lift (L : Type) [Field L] [Algebra E L] {σ : ℚ} (h : Supply T y b w n (fun _ _ => True) σ) :
    Supply T (extended L y) b w n (fun _ _ => True) σ where
  spaces j := liftSpace L (h.spaces j)
  proper j hj := lift_stage (h.proper j hj)
  rows _ _ := fun F _ => Submodule.subset_span (show True from trivial)
  lower := h.lower.trans (Nat.cast_le.mpr (sum_le_sum fun j hj =>
    lift_rank L (h.proper j (mem_range.mp hj))))

theorem setup_lift (L : Type) [Field L] [Algebra E L] [IsGalois E L] (g : Setup f y) :
    Nonempty (Setup f (extended L y)) := by
  obtain ⟨D,hD⟩ := extend_jets L g.jets
  exact ⟨g.basis,g.rate,g.rates,_,_,D,hD,long_lift L g.supply⟩

end FS16Aster71.Factors
end
end

/- AsterLiftPrior71 -/
section
/-! The prescribed factors survive extension of scalars. Coefficientwise linear projections commute with translation and detect ideal membership. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Factors
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical
local notation "Coord" => Fin 4

variable {E L : Type} [Field E] [Field L] [Algebra E L]
  {H D : MvPolynomial Coord E}
  {F G P Q : MvPolynomial Coord L} {x : Coord → E}
  {a : Coord →₀ ℕ} {b u n m : ℕ}
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
local notation "Aut" => L ≃ₐ[E] L

open Extension Layers Koala73.Protocol
variable {c : L} {ℓ : L →ₗ[E] E}
  {I : Ideal (MvPolynomial Coord E)} {r t z w j : ℕ}
  {y : K → Coord → E} {T : Finset K}

theorem project_C (ℓ : L →ₗ[E] E) (c : L) :
    project ℓ (MvPolynomial.C c) = MvPolynomial.C (ℓ c) := by
  ext a
  rw [project_coeff,coeff_C,coeff_C]
  split_ifs <;> simp

theorem project_shift (ℓ : L →ₗ[E] E) (x : Coord → E) (F : MvPolynomial Coord L) :
    project ℓ (around (extPoint L x) F) = around x (project ℓ F) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [around,project_C]
  | add F G ih ih' => rw [map_add,map_add,ih,ih',map_add,map_add]
  | mul_X F i ih =>
    have he : MvPolynomial.X i = ρ (MvPolynomial.X i) := (map_X ..).symm
    rw [map_mul,he,project_mul,map_mul (around x),map_around,project_mul,ih]

theorem project_contact (h : F ∈ thick (extPoint L x) j) :
    project ℓ F ∈ thick x j := by
  refine in_thick.mpr fun i hi => ?_
  rw [←project_shift,project_coeff,in_thick.mp h i hi,map_zero]

theorem support_project (ℓ : L →ₗ[E] E) (F : MvPolynomial Coord L) :
    (project ℓ F).support ⊆ F.support := by
  intro i hi
  rw [mem_support_iff,project_coeff] at hi
  exact mem_support_iff.mpr (fun h => hi (by rw [h,map_zero]))

theorem projected (h : ∀ ℓ : L →ₗ[E] E,project ℓ F ∈ I) : F ∈ I.map ρ := by
  induction F using WellFounded.induction (measure (fun g : MvPolynomial Coord L =>
    g.support.card)).wf with
  | h F ih =>
    by_cases hF : F = 0
    · rw [hF];exact Ideal.zero_mem _
    obtain ⟨a,ha⟩ := support_nonempty.mpr hF
    obtain ⟨ℓ,hℓ⟩ := Module.Projective.exists_dual_eq_one E (mem_support_iff.mp ha)
    let U := F.coeff a • ρ (project ℓ F)
    have hu : U ∈ I.map ρ :=
      ((I.map ρ).restrictScalars L).smul_mem (F.coeff a) (Ideal.mem_map_of_mem _ (h ℓ))
    have hs : (F-U).support ⊂ F.support := by
      constructor
      · intro i hi
        by_contra hn
        apply mem_support_iff.mp hi
        unfold U
        rw [coeff_sub,coeff_smul,coeff_map,project_coeff,
          notMem_support_iff.mp hn]
        simp
      intro he
      apply mem_support_iff.mp (he ha)
      unfold U
      rw [coeff_sub,coeff_smul,coeff_map,project_coeff,hℓ,map_one,smul_eq_mul,mul_one,sub_self]
    have hh : F-U ∈ I.map ρ := by
      refine ih _ (Finset.card_lt_card hs) ?_
      intro d
      unfold U
      rw [map_sub,project_smul]
      exact I.sub_mem (h d) ((I.restrictScalars E).smul_mem _ (h ℓ))
    exact (sub_add_cancel F U) ▸ (I.map ρ).add_mem hh hu

theorem lift_prior [IsGalois E L] (h : Prior D T y b w r t z) :
    Prior (ρ D) T (extended L y) b w r t z := by
  have hn := (map_ne_zero_iff ρ (MvPolynomial.map_injective _ (algebraMap E L).injective)).mpr h.ne
  refine ⟨hn,h.degree.trans_eq (mapped_degree _ _).symm,h.index.trans_eq
    (mapped_index _ _).symm,fun {j F} hF hc => ?_⟩
  rw [←map_pow,←Ideal.mem_span_singleton,←Set.image_singleton,←Ideal.map_span]
  apply projected
  intro ℓ
  apply Ideal.mem_span_singleton.mpr
  obtain ⟨h₁,h₂⟩ := flat.mem_frame.mp hF
  exact h.divides (flat.mem_frame.mpr
    ⟨h₁.via (support_project ℓ F),h₂.via (support_project ℓ F)⟩)
    (fun x hx => project_contact (hc x hx))

end FS16Aster71.Factors
end
end

/- AsterForeign71 -/
section
/-! Transfer of the active partial and the two simultaneous equations for an irreducible factor over a separable closure. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Factors
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical
local notation "Coord" => Fin 4

variable {E L : Type} [Field E] [Field L] [Algebra E L] [IsGalois E L]
  {H D : MvPolynomial Coord E}
  {F G P Q : MvPolynomial Coord L} {x : Coord → E}
  {a : Coord →₀ ℕ} {b u n m : ℕ}
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
local notation "Aut" => L ≃ₐ[E] L

open Layers Koala73.Protocol
variable [Infinite E] [Infinite L] [IsSepClosed L] [CharP L 2130706433] [CharP E 2130706433]
  {f : Family} {y : K → Coord → E} {T : Finset K}

theorem active (hH : Prime H) (hp : Prime P) (hd : P ∣ ρ H)
    (hx : pderiv 3 H ≠ 0) : 3 ∈ P.vars := by
  have hm : pderiv 3 (ρ H) ≠ 0 := by
    rw [pderiv_map]
    exact (map_ne_zero_iff _ (MvPolynomial.map_injective _ (algebraMap E L).injective)).mpr hx
  by_contra hn
  have hv := pderiv_eq_zero_of_notMem_vars hn
  apply partial_out hm
  apply Ideal.mem_span_singleton.mpr
  apply all_conjugates hH hp hd
  intro g
  obtain ⟨R,hr⟩ := Covers.base hd g
  have he : pderiv 3 (twist g P) = 0 := by
    rw [twist,mapEquiv_apply,pderiv_map,hv,map_zero]
  rw [hr,pderiv_mul,he,zero_mul,zero_add]
  exact dvd_mul_right ..

theorem accessible (hp : Prime P) (hd : pderiv 3 P ≠ 0) :
    Accessible (Ideal.span {P}) := by
  obtain ⟨x,hx⟩ := Projection.simple_point hp hd
  refine ⟨Ideal.isPrime_span_singleton_of_prime hp,⟨P,hp.ne_zero,rfl⟩,L,
    inferInstance,inferInstance,x,?_⟩
  rw [Ideal.map_span,Set.image_singleton]
  have he : MvPolynomial.map (algebraMap L L) P = P := by
    ext a
    rw [coeff_map]
    rfl
  rw [he]
  exact hx

theorem full (h : Full f y H b u T) (hp : TypeCap P n m) (hd : P ∣ ρ H)
    (hl : 2*n ≤ b) :
    Full f (extended L y) P n m T := by
  have h₀ := h.small
  exact ⟨⟨hp,h.inside,h.nonempty,fun x hx => through h.prime hp.prime hd (h.vanishes x hx)⟩,
    active h.prime hp.prime hd h.derivative,by omega⟩

theorem two_cost (h : Full f y H b u T) (g : Setup f y)
    (hp : TypeCap P n m) (hd : P ∣ ρ H)
    (hl : 2*n ≤ b) (hq : TypeCap Q n m) (hq' : Q ∣ ρ H) (he : ¬P ∣ Q) :
    (T.card:ℚ) ≤ discard n m := by
  obtain ⟨g'⟩ := setup_lift L g
  exact (full h hp hd hl).intersection g' (flat_mem.mpr ⟨hq.degree.le,hq.index.le⟩) he
    (fun z hz => through h.prime hq.prime hq' (h.vanishes z hz))

end FS16Aster71.Factors
end
end

/- AsterTrial71 -/
section
/-! Numerical requirements on an entire test. The width limits specify exactly where a further argument may be needed. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {E : Type} [Field E] [Infinite E] [CharP E 2130706433]
  {k : Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {b u i j m n a w q r t z l v : ℕ}
  {f : Family} {T S : Finset K} {y : K → Coord → E} {e : K → ℕ}
  {A C₀ σ s : ℚ}

local notation "ν" => algebraMap (Polynomial k) E

open Factors

structure Trial where
  c : ℕ
  r : ℕ
  t : ℕ
  z : ℕ
  limits : List ℕ
deriving DecidableEq

namespace Trial
variable {W : Trial}

def price (W : Trial) (u : ℕ) := W.c*u*1000000000000
def limit (W : Trial) (u : ℕ) := W.limits[u-3]?.getD 0
def width (W : Trial) := 251-W.r

def Conditions (W : Trial) (b u : ℕ) :=
  3 ≤ u ∧ u ≤ 3*b ∧ b+W.r ≤ 251 ∧ u+W.t ≤ 109

structure Checked (W : Trial) : Prop where
  rate : 0 < W.c
  project : ∀ u : ℕ,0 < u → u+W.t ≤ 109 →
    2*u-1 < 2*(W.width-1) ∧
    projectedCost W.width u (↑(2*(W.width-1):ℕ)) (↑(2*u-1:ℕ)) < W.price u
  localPrice : ∀ b u, W.Conditions b u → W.limit u < b →
    Afford b u W.r W.t W.z (W.price u)
  foreign : ∀ b u,3 ≤ u → u ≤ 3*b → 2*b+W.r ≤ 251 → 2*u+W.t ≤ 109 →
    discard b u < W.price (2*u) ∨ Plain b u W.r W.t W.z (W.price (2*u))

theorem price_mono (W : Trial) (hu : u ≤ v) : W.price u ≤ W.price v :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu)

theorem price_add (W : Trial) (u v : ℕ) : W.price (u+v) = W.price u + W.price v := by
  unfold price
  ring

theorem Checked.positive (h : Checked W) (hu : 0 < u) : 0 < W.price u := by
  have := h.rate
  unfold price
  positivity

theorem Checked.full (h : Checked W) (g : Concrete k f y)
    (hF : PolyBox k m H) (hm : m ≤ 1100000000)
    (hh : Incidence f y H b u T) (hu : 0 < u)
    (hb : b+W.r ≤ 251) (hw : u+W.t ≤ 109) (hx : W.price u ≤ T.card) :
    Full f y H b u T := by
  refine ⟨hh,?_,by omega⟩
  by_contra hn
  obtain ⟨h₁,h₂⟩ := h.project u hu hw
  exact h₂.not_ge ((Nat.cast_le.mpr hx).trans (hh.projected g hF hm hu hn
    (show b ≤ W.width by unfold width;omega) (Nat.sub_le ..) h₁))

end Trial
end FS16Aster71.Layers
end
end

/- AsterFocus71 -/
section
/-! Any factor exceeding the tested per-index cost is active, admits the required chart, and lies within the exceptional width. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {E : Type} [Field E] [Infinite E] [CharP E 2130706433]
  {k : Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {b u i j m n a w q r t z l v : ℕ}
  {f : Family} {T S : Finset K} {y : K → Coord → E} {e : K → ℕ}
  {A C₀ σ s : ℚ}

local notation "ν" => algebraMap (Polynomial k) E

open Factors
namespace Trial.Checked
variable {W : Trial}
  {L : Type} [Field L] [Algebra E L] [IsGalois E L] [IsSepClosed L]
  [CharP L 2130706433] [Infinite L]

local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)

theorem descent (h : W.Checked) (g : Setup f y) (hh : Full f y H b u T)
    (hp : Prior D f.labels y 144500 63000 W.r W.t W.z)
    (hd : ∀ x ∈ T,eval (y x) D ≠ 0)
    (hb : b+W.r ≤ 251) (hw : u+W.t ≤ 109) (hx : W.price u ≤ T.card) :
    Prime (ρ H) := by
  by_contra hn
  obtain ⟨P,hP,hp'⟩ := first_factor (L:=L) hh.toTypeCap
  have ht : TypeCap P P.totalDegree (idx P) := ⟨hP,rfl,rfl⟩
  obtain ⟨hb',hu',Q,hQ,hq,hq'⟩ := paired hh.toTypeCap ht hp' hn
  have hg := Factors.full hh ht hp' hb'
  have hx' := (W.price_mono hu').trans hx
  rcases h.foreign _ _ hg.low ht.index_le (by omega) (by omega) with he|he
  · exact he.not_ge ((Nat.cast_le.mpr hx').trans (two_cost hh g ht hp' hb' hQ hq hq'))
  obtain ⟨g'⟩ := setup_lift L g
  have hd' (x) (h₀ : x ∈ T) : eval (extended L y x) (ρ D) ≠ 0 := by
    rw [extended,eval_base]
    exact (map_ne_zero_iff _ (algebraMap E L).injective).mpr (hd x h₀)
  exact hx'.not_gt (hg.plain g' (lift_prior hp) hd'
    (accessible hP hg.derivative) (h.positive (by have := hg.low;omega)) he)

theorem focus (h : W.Checked) (g : Concrete k f y) (hh : Incidence f y H b u T)
    (hp : Prior D f.labels y 144500 63000 W.r W.t W.z)
    (hd : ∀ x ∈ T,eval (y x) D ≠ 0)
    (hu : 0 < u) (hb : b+W.r ≤ 251) (hw : u+W.t ≤ 109)
    (hF : PolyBox k m H) (hm : m ≤ 1100000000)
    (hx : W.price u ≤ T.card) :
    Full f y H b u T ∧ Accessible (Ideal.span {H}) ∧ b ≤ W.limit u := by
  have hf := h.full g hF hm hh hu hb hw hx
  let L := SeparableClosure E
  let _ : Infinite L := Infinite.of_injective (algebraMap E L) (algebraMap E L).injective
  let _ : CharP L 2130706433 := charP_of_injective_ringHom (algebraMap E L).injective _
  have hL := h.descent (L:=L) g.toSetup hf hp hd hb hw hx
  have ha := Accessible.of_map hh.prime hL hf.derivative
  refine ⟨hf,ha,le_of_not_gt fun hn => ?_⟩
  exact hx.not_gt (hf.afford g hp hd ha hF hm (h.positive hu)
    (h.localPrice _ _ ⟨hf.low,hh.index_le,hb,hw⟩ hn))

end Trial.Checked
end FS16Aster71.Layers
end
end

/- AsterLocalPrime71 -/
section
/-! A physical prime of positive jet degree remains prime over the rational function field. Its divisibility also contracts. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Raw
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical

local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {b u a w m n i j d : ℕ}
  {R S H F G Q : MvPolynomial Coord (Polynomial k)}
  {x : Coord → E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

attribute [local instance] MvPolynomial.algebraMvPolynomial

abbrev den (k : Type) [Field k] :=
  (nonZeroDivisors (Polynomial k)).map (MvPolynomial.C (σ:=Coord))

theorem base_inj : Function.Injective toE :=
  MvPolynomial.map_injective _ (IsFractionRing.injective ..)

theorem base_ne (h : H ≠ 0) : toE H ≠ 0 := (map_ne_zero_iff _ base_inj).mpr h

theorem base_support (H : MvPolynomial Coord (Polynomial k)) :
    (toE H).support = H.support := support_map_of_injective _ (IsFractionRing.injective ..)

theorem base_degree (H : MvPolynomial Coord (Polynomial k)) :
    (toE H).totalDegree = H.totalDegree := by rw [totalDegree,totalDegree,base_support]

def index (H : MvPolynomial Coord (Polynomial k)) := weightedTotalDegree Fin.val H

theorem base_index (H : MvPolynomial Coord (Polynomial k)) :
    idx (toE H) = index H := by
  unfold idx index weightedTotalDegree
  rw [base_support]

theorem disjoint (h : 0 < H.totalDegree) :
    Disjoint (den k : Set (MvPolynomial Coord (Polynomial k))) (Ideal.span {H}) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨p,hp,rfl⟩ hh
  have hn : MvPolynomial.C p ≠ (0 : MvPolynomial Coord (Polynomial k)) :=
    (map_ne_zero_iff _ (C_injective _ _)).mpr (nonZeroDivisors.ne_zero hp)
  obtain ⟨F,hF⟩ := Ideal.mem_span_singleton.mp hh
  have h' : H*F ≠ 0 := hF ▸ hn
  have he := congrArg MvPolynomial.totalDegree hF
  rw [totalDegree_C,totalDegree_mul_of_isDomain
    (left_ne_zero_of_mul h') (right_ne_zero_of_mul h')] at he
  omega

theorem local_prime (h : Prime H) (hd : 0 < H.totalDegree) : Prime (toE H) := by
  have hp := IsLocalization.isPrime_of_isPrime_disjoint (den k) (MvPolynomial Coord E)
    _ (Ideal.isPrime_span_singleton_of_prime h) (disjoint hd)
  rw [Ideal.map_span,Set.image_singleton,algebraMap_def] at hp
  exact (Ideal.span_singleton_prime (base_ne h.ne_zero)).mp hp

theorem local_dvd (h : Prime H) (hd : 0 < H.totalDegree) :
    toE H ∣ toE F ↔ H ∣ F := by
  have hc := IsLocalization.under_map_of_isPrime_disjoint (den k) (MvPolynomial Coord E)
    (Ideal.isPrime_span_singleton_of_prime h) (disjoint hd)
  rw [Ideal.map_span,Set.image_singleton] at hc
  rw [←Ideal.mem_span_singleton,←Ideal.mem_span_singleton,←hc]
  rfl

end FS16Aster71.Raw
end
end

/- AsterWide71 -/
section
/-! Introduce the physical variable as an additional monomial coordinate. This makes the exact weighted physical height a weighted total degree. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Raw
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical

local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {b u a w m n i j d : ℕ}
  {R S H F G Q : MvPolynomial Coord (Polynomial k)}
  {x : Coord → E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

def flip : MvPolynomial Coord (Polynomial k) →+* Polynomial (MvPolynomial Coord k) :=
  eval₂Hom (Polynomial.mapRingHom MvPolynomial.C) (fun i => Polynomial.C (MvPolynomial.X i))

theorem flip_C (p : Polynomial k) :
    flip (MvPolynomial.C p) = Polynomial.map MvPolynomial.C p :=
  eval₂Hom_C ..

theorem flip_X (i : Coord) :
    flip (MvPolynomial.X i : MvPolynomial Coord (Polynomial k)) =
      Polynomial.C (MvPolynomial.X i) :=
  by rw [flip,MvPolynomial.eval₂Hom_X']

theorem flip_coeff (F : MvPolynomial Coord (Polynomial k)) (n : ℕ) (a : Coord →₀ ℕ) :
    ((flip F).coeff n).coeff a = (F.coeff a).coeff n := by
  induction F using MvPolynomial.induction_on generalizing a with
  | C p =>
    rw [flip_C,Polynomial.coeff_map,coeff_C,coeff_C]
    split <;> simp
  | add F G ih ih' =>
    rw [map_add,Polynomial.coeff_add,MvPolynomial.coeff_add,ih,ih',MvPolynomial.coeff_add,Polynomial.coeff_add]
  | mul_X F i ih =>
    rw [map_mul,flip_X,Polynomial.coeff_mul_C,coeff_mul_X',coeff_mul_X']
    split <;> simp [ih]

def wide : MvPolynomial Coord (Polynomial k) →+* MvPolynomial (Option Coord) k :=
  (optionEquivLeft k Coord).symm.toRingEquiv.toRingHom.comp flip

theorem wide_coeff (F : MvPolynomial Coord (Polynomial k)) (n : ℕ) (a : Coord →₀ ℕ) :
    (wide F).coeff (a.optionElim n) = (F.coeff a).coeff n := by
  rw [←optionEquivLeft_coeff_coeff,←flip_coeff]
  change (((optionEquivLeft k Coord) ((optionEquivLeft k Coord).symm (flip F))).coeff n).coeff a = _
  rw [AlgEquiv.apply_symm_apply]

theorem wide_ne (h : F ≠ 0) : wide F ≠ 0 := by
  intro he
  apply h
  ext a n
  rw [←wide_coeff,he]
  simp

def weight (d : ℕ) (i : Option Coord) := i.elim 1 (fun _ => d)

theorem weight_eq (d n : ℕ) (a : Coord →₀ ℕ) :
    Finsupp.weight (weight d) (a.optionElim n) = n + d*a.degree := by
  rw [Finsupp.weight_eq_sum,Fintype.sum_option,Finsupp.degree_eq_weight_one,
    Finsupp.weight_eq_sum]
  simp only [weight,Finsupp.optionElim_apply_none,Finsupp.optionElim_apply_some,
    Option.elim_none,Option.elim_some,smul_eq_mul,mul_one,mul_sum]
  exact congrArg (n+·) (sum_congr rfl (fun i _ => Nat.mul_comm ..))

end FS16Aster71.Raw
end
end

end
end
