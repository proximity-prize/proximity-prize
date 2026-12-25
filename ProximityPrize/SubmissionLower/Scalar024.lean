-- Adapted from the Koala 71.01 proof for the scalar case of 71.03. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Scalar023

open Aster71

set_option Elab.async true
section
set_option autoImplicit false
set_option Elab.async true
set_option linter.unusedSectionVars false

/- AsterPhysicalRead71 -/
section
/-! Evaluate on actual jets before passing to the rational function field. Differentiation saves one jet degree in the physical height. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Scalar7103.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Aster71.Layers
open Aster71.Census
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

variable {P : Polynomial k}

theorem read_degree (hp : P.natDegree ≤ d) (F : Form k) :
    (eval (state P) F).natDegree ≤ altitude d F := by
  conv => lhs;rw [F.as_sum,map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro x hx
  rw [eval_monomial,Finsupp.prod]
  refine Polynomial.natDegree_mul_le.trans (le_trans ?_ (ceiling d F x hx))
  refine Nat.add_le_add_left ((Polynomial.natDegree_prod_le _ _).trans ?_) _
  rw [Finsupp.degree_eq_sum,mul_sum]
  have hh (i : Coord) := Polynomial.natDegree_pow_le_of_le (x i) (state_deg hp i)
  refine (sum_le_sum_of_subset (Finset.subset_univ x.support)).trans
    (sum_le_sum fun i _ => ?_)
  simpa only [mul_comm] using hh i

theorem partial_height (i : Coord) (hF : pderiv i F ≠ 0) (d : ℕ) :
    altitude d (pderiv i F)+d ≤ altitude d F := by
  have hh (x : Shape) (hx : x ∈ (pderiv i F).support) :
      ((pderiv i F).coeff x).natDegree+d*x.degree+d ≤ altitude d F := by
    have he := mem_support_iff.mp hx
    rw [coeff_pderiv] at he ⊢
    have hf := ceiling d F _ (mem_support_iff.mpr (left_ne_zero_of_mul he))
    rw [map_add Finsupp.degree,Finsupp.degree_single,mul_add,mul_one,←add_assoc] at hf
    refine (Nat.add_le_add_right (Nat.add_le_add_right ?_ _) _).trans hf
    have hx' : ((x i:Polynomial k)+1).natDegree = 0 := by
      rw [←map_natCast (Polynomial.C (R:=k)),←map_one (Polynomial.C (R:=k)),←map_add]
      exact Polynomial.natDegree_C _
    exact Polynomial.natDegree_mul_le.trans (by rw [hx',add_zero])
  obtain ⟨x,hx⟩ := support_nonempty.mpr hF
  have hd : d ≤ altitude d F := (Nat.le_add_left ..).trans (hh _ hx)
  apply (Nat.le_sub_iff_add_le hd).mp
  exact altitude_iff.mpr fun x hx => (Nat.le_sub_iff_add_le hd).mpr (hh _ hx)

theorem read_field (P : Polynomial k) (F : Form k) :
    eval (point E P) (toE F) = ν (eval (state P) F) := by
  induction F using MvPolynomial.induction_on with
  | C p => rw [map_C,eval_C,eval_C]
  | add F G hf hg => simp only [map_add,hf,hg]
  | mul_X F i hf => rw [map_mul,map_mul,hf,map_X,eval_X,map_mul,map_mul,eval_X];rfl

theorem read_zero :
    eval (point E P) (toE F) = 0 ↔ eval (state P) F = 0 := by
  rw [read_field,map_eq_zero_iff ν (IsFractionRing.injective ..)]

theorem read_order [CharP k 2130706433] (hp : P.eval α = β)
    (hh : lineX α^m ∣ tube α β F) : localX α^m ∣ eval (state P) F := by
  have ht := state_moves α P
  rw [hp] at ht
  exact moves.passes (RingHom.id (Polynomial k)) ht hh

end Scalar7103.Contact
end
end

/- AsterRootWeights71 -/
section
/-! A regular hit set has a controlled sum of contact orders, by evaluating the separant on the actual jets. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Scalar7103.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Aster71.Layers
open Aster71.Census
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {ι : Type} {pin msg : ι → k}

variable {J : Finset ι} {P : Polynomial k} {μ : ι → ℕ}

theorem roots_bound (hi : Function.Injective pin) (hn : P ≠ 0)
    (hh : ∀ i ∈ J,localX (pin i)^(μ i) ∣ P) :
    ∑ i ∈ J,μ i ≤ P.natDegree := by
  have hd : ∏ i ∈ J,localX (pin i)^(μ i) ∣ P := by
    refine prod_dvd_of_coprime ?_ hh
    exact fun _ _ _ _ he => (Polynomial.pairwise_coprime_X_sub_C hi he).pow_left.pow_right
  have ht := Polynomial.natDegree_le_of_dvd hd hn
  rw [Polynomial.natDegree_prod_of_monic _ _
    (fun i _ => (Polynomial.monic_X_sub_C _).pow _)] at ht
  simpa only [localX,Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,mul_one] using ht

theorem sum_shortfall (J : Finset ι) (μ : ι → ℕ) (e m : ℕ) :
    m*J.card ≤ (∑ i ∈ J,(m-e*μ i)) + e*∑ i ∈ J,μ i := by
  rw [mul_sum,←sum_add_distrib,mul_comm m,←smul_eq_mul,←sum_const]
  exact sum_le_sum fun i _ => by omega

theorem sum_adjust (J : Finset ι) (μ : ι → ℕ) :
    ∑ i ∈ J,μ i ≤ (∑ i ∈ J,(μ i-1)) + J.card := by
  have ht : J.card = ∑ _ ∈ J,(1:ℕ) := by simp
  rw [ht,←sum_add_distrib]
  exact sum_le_sum fun i _ => by omega

variable [CharP k 2130706433]

theorem regular_sum (hi : Function.Injective pin)
    (hp : P.natDegree ≤ d) (hits : ∀ i ∈ J,P.eval (pin i) = msg i)
    (hh : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hs : eval (state P) (pderiv 3 H) ≠ 0) :
    (∑ i ∈ J,μ i)+d ≤ altitude d H+J.card := by
  have hn : pderiv 3 H ≠ 0 := fun he => hs (by rw [he,map_zero])
  have ht := roots_bound (J:=J) (μ:=fun i => μ i-1) hi hs
    (fun i h => read_order (hits i h) (partial_drop (hh i).divides))
  have he := (Nat.add_le_add_right (ht.trans (read_degree hp _)) d).trans (partial_height 3 hn d)
  have hh' := sum_adjust J μ
  omega

end Scalar7103.Contact
end
end

/- AsterPhysicalQuotient71 -/
section
/-! The dimension charged for global multiples uses the exact physical height and both exact jet degrees. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Scalar7103.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Aster71.Layers
open Aster71.Census
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

def multiple (H : Form k) (a w d n : ℕ) :=
  (physical k (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H) d
    (n-altitude d H)).map (LinearMap.mulLeft k H)

instance multiple_finite : Module.Finite k (multiple H a w d n) := by
  unfold multiple
  infer_instance

theorem multiple_dim (H : Form k) (a w d n : ℕ) :
    finrank k (multiple H a w d n) ≤
      columns (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H) d (n-altitude d H) := by
  rw [←physical_dim k]
  exact Submodule.finrank_map_le ..

theorem factor_physical (hF : F ∈ physical k a w w d n) (hd : H ∣ F) :
    F ∈ multiple H a w d n := by
  by_cases h₀ : F = 0
  · rw [h₀]
    exact zero_mem _
  obtain ⟨x,hx⟩ := support_nonempty.mpr h₀
  have hn := (Nat.zero_le _).trans_lt (phys_mem.mp hF _ hx).2
  obtain ⟨G,rfl⟩ := hd
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp h₀
  obtain ⟨hb,hh⟩ := (physical_iff hn).mp hF
  rw [full_box,totalDegree_mul_of_isDomain h₁ h₂,index_mul h₁ h₂] at hb
  rw [altitude_mul h₁ h₂] at hh
  refine ⟨G,(physical_iff (by omega)).mpr ⟨full_box.mpr ⟨by omega,by omega⟩,by omega⟩,rfl⟩

variable {ι : Type} [Fintype ι] {pin msg : ι → k} {r₀ : ι → ℕ}

theorem quotient_pick {δ : ℕ} (h₁ : ∀ i,finrank k ((physical k a w w d n).map
    (modTest H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (r₀ i))) ≤ δ)
    (h₂ : Fintype.card ι*δ+columns (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H)
      d (n-altitude d H) < columns a w w d n) :
    ∃ F ∈ physical k a w w d n,¬H ∣ F ∧ ∀ i,∃ G,lineX (pin i)^(r₀ i) ∣
      tube (pin i) (msg i) (F-H*G) := by
  by_contra! h
  let f (i : ι) := modTest H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (r₀ i)
  have he : ∀ F ∈ physical k a w w d n,(∀ i,f i F=0) → F ∈ multiple H a w d n := by
    intro F hF hh
    apply factor_physical hF
    by_contra hn
    obtain ⟨i,hi⟩ := h F hF hn
    obtain ⟨G,_,hg⟩ := modTest_zero.mp (hh i)
    exact hi G hg
  let T (i : ι) := Image (pin i) (r₀ i) ⧸ shadow H (pin i) (msg i)
      (a-H.totalDegree) (w-Raw.index H) (r₀ i)
  let _ : ∀ i,AddCommGroup (T i) := fun i => by unfold T;infer_instance
  let _ : ∀ i,Module k (T i) := fun i => by unfold T;infer_instance
  have ht := simultaneous (V:=physical k a w w d n) (W:=multiple H a w d n)
    (P:=T) f he
  rw [physical_dim] at ht
  apply h₂.not_ge
  refine ht.trans (Nat.add_le_add ?_ (multiple_dim ..))
  rw [←card_univ,←smul_eq_mul,←sum_const]
  exact sum_le_sum fun i _ => h₁ i

end Scalar7103.Contact
end
end

/- AsterReadQuotient71 -/
section
/-! A local congruence modulo the common equation can be evaluated with its own representative at each pin. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Scalar7103.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Aster71.Layers
open Aster71.Census
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {ι : Type} {pin msg : ι → k}

variable {J : Finset ι} {P : Polynomial k} {μ : ι → ℕ}

def congruent (pin msg : ι → k) (μ : ι → ℕ) (H F : Form k) :=
  ∀ i,∃ G,lineX (pin i)^(μ i) ∣ tube (pin i) (msg i) (F-H*G)

def limitAt (d L m e : ℕ) := m*178440-e*(L+178440-d)

variable [CharP k 2130706433]

theorem read_congruent (hi : Function.Injective pin) (hp : P.natDegree ≤ d)
    (hits : ∀ i ∈ J,P.eval (pin i) = msg i)
    (hF : congruent pin msg μ H F) (hz : eval (state P) H = 0)
    (ht : altitude d F < ∑ i ∈ J,μ i) :
    eval (state P) F = 0 := by
  by_contra he
  refine ht.not_ge ((roots_bound hi he ?_).trans (read_degree hp F))
  intro i hi
  obtain ⟨G,hG⟩ := hF i
  have hh := read_order (hits i hi) hG
  rwa [map_sub,map_mul,hz,zero_mul,sub_zero] at hh

theorem regular_vanish (hi : Function.Injective pin) (hp : P.natDegree ≤ d)
    (hits : ∀ i ∈ J,P.eval (pin i) = msg i) (hc : J.card=178440)
    (hh : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hF : congruent pin msg (fun i => m-e*μ i) H F)
    (hz : eval (state P) H = 0) (hs : eval (state P) (pderiv 3 H) ≠ 0)
    (ht : altitude d F < limitAt d (altitude d H) m e) :
    eval (state P) F = 0 := by
  have he := regular_sum hi hp hits hh hs
  rw [hc] at he
  have hw := Nat.mul_le_mul_left e
    (show ∑ i ∈ J,μ i ≤ altitude d H+178440-d by omega)
  have hx := sum_shortfall J μ e m
  rw [hc] at hx
  apply read_congruent hi hp hits hF hz
  unfold limitAt at ht
  omega

end Scalar7103.Contact
end
end

/- AsterGridMeter71 -/
section
/-! A uniform tariff for the local quotients and its interpolation consequence. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Scalar7103.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Aster71.Layers
open Aster71.Census
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {ι : Type} {pin msg : ι → k}

structure Meter (b u a w m e δ : ℕ) : Prop where
  size : b ≤ a
  width : u ≤ w
  high : ∃ n,m ≤ n ∧ Balanced (a-b) (w-u) n
  localFee : ∀ j ≤ b+u,
    cost a w w (m-e*j) ≤ δ + cost (a-b) (w-u) (w-u) (m-(e+1)*j)

def Gain (d L b u a w m e δ : ℕ) :=
  let n := limitAt d L m e
  262144*δ+columns (a-b) (w-u) (w-u) d (n-L) < columns a w w d n

variable {δ : ℕ} [CharP k 2130706433]

theorem Meter.fee (h : Meter H.totalDegree (Raw.index H) a w m e δ)
    (hH : Atom R H) (hp : Precision α β H j) (d n : ℕ) :
    finrank k ((physical k a w w d n).map
      (modTest H α β (a-H.totalDegree) (w-Raw.index H) (m-e*j))) ≤ δ := by
  obtain ⟨t,ht,hb⟩ := h.high
  have hh := modTest_bound (H:=H) (full_box.mpr ⟨le_rfl,le_rfl⟩)
    h.size h.width hp hb (show m-e*j-j ≤ t by omega)
    (physical k a w w d n) phys_le
  have hl := h.localFee j (contact_bound hH hp.divides)
  rw [Nat.succ_mul,←Nat.sub_sub] at hl
  exact Nat.le_of_add_le_add_right (hh.trans hl)

theorem Meter.pick [Fintype ι] {μ : ι → ℕ} (h : Meter H.totalDegree (Raw.index H) a w m e δ)
    (hH : Atom R H) (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hc : Fintype.card ι=262144)
    (hg : Gain d (altitude d H) H.totalDegree (Raw.index H) a w m e δ) :
    ∃ F ∈ physical k a w w d (limitAt d (altitude d H) m e),
      ¬H ∣ F ∧ congruent pin msg (fun i => m-e*μ i) H F :=
  quotient_pick (r₀:=fun i => m-e*μ i) (fun i => h.fee hH (hp i) _ _) (by rw [hc];exact hg)

end Scalar7103.Contact
end
end

end
