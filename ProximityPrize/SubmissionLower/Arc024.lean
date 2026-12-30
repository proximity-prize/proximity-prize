import ProximityPrize.SubmissionLower.Arc022
import ProximityPrize.SubmissionLower.Arc021

set_option linter.all false
set_option Elab.async false

section UnitArc024
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.

section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/- AsterPhysicalRead71 -/
section
/-! Evaluate on actual jets before passing to the rational function field. Differentiation saves one jet degree in the physical height. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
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

end Aster71.Contact
end
end

/- AsterRootWeights71 -/
section
/-! A regular hit set has a controlled sum of contact orders, by evaluating the separant on the actual jets. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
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

end Aster71.Contact
end
end

/- AsterPhysicalQuotient71 -/
section
/-! The dimension charged for global multiples uses the exact physical height and both exact jet degrees. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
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

end Aster71.Contact
end
end

/- AsterReadQuotient71 -/
section
/-! A local congruence modulo the common equation can be evaluated with its own representative at each pin. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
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

def limitAt (d L m e : ℕ) := m*178315-e*(L+178315-d)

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
    (hits : ∀ i ∈ J,P.eval (pin i) = msg i) (hc : J.card=178315)
    (hh : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hF : congruent pin msg (fun i => m-e*μ i) H F)
    (hz : eval (state P) H = 0) (hs : eval (state P) (pderiv 3 H) ≠ 0)
    (ht : altitude d F < limitAt d (altitude d H) m e) :
    eval (state P) F = 0 := by
  have he := regular_sum hi hp hits hh hs
  rw [hc] at he
  have hw := Nat.mul_le_mul_left e
    (show ∑ i ∈ J,μ i ≤ altitude d H+178315-d by omega)
  have hx := sum_shortfall J μ e m
  rw [hc] at hx
  apply read_congruent hi hp hits hF hz
  unfold limitAt at ht
  omega

end Aster71.Contact
end
end

/- AsterGridMeter71 -/
section
/-! A uniform tariff for the local quotients and its interpolation consequence. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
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

end Aster71.Contact
end
end

/- AsterBannerReserve71 -/
section
/-! Remaining coefficient space after the independent grid conditions have been imposed. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R : Form k} {P Q S : Labels k} {D : Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

variable {ι : Type} {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}

def reserve (pin msg : ι → k) (μ : ι → ℕ) (H : Form k) (a w d n : ℕ) : Submodule k (Form k) where
  carrier := {F | F ∈ physical k a w w d n ∧ congruent pin msg μ H F}
  zero_mem' := ⟨zero_mem _,fun _ => ⟨0,by rw [mul_zero,sub_zero,map_zero];exact dvd_zero _⟩⟩
  add_mem' := by
    rintro F G ⟨hF,h₁⟩ ⟨hG,h₂⟩
    refine ⟨Submodule.add_mem _ hF hG,fun i => ?_⟩
    obtain ⟨F',hf⟩ := h₁ i
    obtain ⟨G',hg⟩ := h₂ i
    use F'+G'
    rw [mul_add,add_sub_add_comm,map_add]
    exact dvd_add hf hg
  smul_mem' := by
    rintro c F ⟨hF,hh⟩
    refine ⟨Submodule.smul_mem _ _ hF,fun i => ?_⟩
    obtain ⟨G,hg⟩ := hh i
    use c • G
    rw [mul_smul_comm,←smul_sub,AlgHom.map_smul_of_tower,Algebra.smul_def]
    exact dvd_mul_of_dvd_right hg _

theorem in_reserve : F ∈ reserve pin msg μ H a w d n ↔
    F ∈ physical k a w w d n ∧ congruent pin msg μ H F := Iff.rfl

theorem reserve_le : reserve pin msg μ H a w d n ≤ physical k a w w d n :=
  fun _ hf => hf.1

instance finite_reserve : Module.Finite k (reserve pin msg μ H a w d n) :=
  Submodule.finiteDimensional_of_le reserve_le

variable [Fintype ι]

theorem reserve_bound [CharP k 2130706433] (h : Meter H.totalDegree (Raw.index H) a w m e δ)
    (hH : Raw.Atom R H) (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hc : Fintype.card ι=262144) (d n : ℕ) :
    columns a w w d n ≤ 262144*δ+finrank k (reserve pin msg (fun i => m-e*μ i) H a w d n) := by
  let f (i : ι) := modTest H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (m-e*μ i)
  let T (i : ι) := Image (pin i) (m-e*μ i) ⧸ shadow H (pin i) (msg i)
    (a-H.totalDegree) (w-Raw.index H) (m-e*μ i)
  let _ : ∀ i,AddCommGroup (T i) := fun i => by unfold T;infer_instance
  let _ : ∀ i,Module k (T i) := fun i => by unfold T;infer_instance
  have ht := simultaneous (V:=physical k a w w d n)
    (W:=reserve pin msg (fun i => m-e*μ i) H a w d n) (P:=T) f (by
      intro F hF hh
      refine in_reserve.mpr ⟨hF,fun i => ?_⟩
      obtain ⟨G,_,hg⟩ := modTest_zero.mp (hh i)
      exact ⟨G,hg⟩)
  rw [physical_dim] at ht
  refine ht.trans (Nat.add_le_add_right ?_ _)
  rw [←hc,←card_univ,←smul_eq_mul,←sum_const]
  exact sum_le_sum fun i _ => h.fee hH (hp i) d n

end Aster71.Banner
end
end

/- AsterBannerCurtail71 -/
section
/-! Lower bound for the space satisfying the contracted constraint. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}

variable {M : Type} [AddCommGroup M] [Module k M]

def curtail (U W S : Submodule k M) (g f : M →ₗ[k] M) :=
  S ⊓ LinearMap.ker ((contraction U W g).comp f)

theorem in_curtail (U W S : Submodule k M) (g f : M →ₗ[k] M) (x : M) :
    x ∈ curtail U W S g f ↔ x ∈ S ∧ ∃ y ∈ W,f x-g y ∈ U := by
  rw [curtail,Submodule.mem_inf,LinearMap.mem_ker,LinearMap.comp_apply,contract_zero]

theorem curtail_bound (V U W S : Submodule k M) (g f : M →ₗ[k] M)
    (hv : Module.Finite k (V.map U.mkQ)) (hs : Module.Finite k S)
    (hS : ∀ x ∈ S,f x ∈ V) (hw : ∀ x ∈ W,g x ∈ V) (hg : ∀ x,g x ∈ U ↔ x ∈ U) :
    finrank k S+finrank k (W.map U.mkQ)
      ≤ finrank k (V.map U.mkQ)+finrank k (curtail U W S g f) := by
  have hr := contract_rank V U W S g f hv hS hw hg
  have hf : Module.Finite k (curtail U W S g f) :=
    Submodule.finiteDimensional_of_le (inf_le_left : curtail U W S g f ≤ S)
  have ht := Contact.cut_dim (V:=S) (W:=curtail U W S g f) ((contraction U W g).comp f)
    (fun _ hx he => ⟨hx,LinearMap.mem_ker.mpr he⟩)
  omega

end Aster71.Banner
end
end

/- AsterBannerArchive71 -/
section
/-! Interpolation on the grid and at the common pole, modulo local multiples. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R : Form k} {P Q S : Labels k} {D : Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable {ι : Type} {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}

def archive (pin msg : ι → k) (μ : ι → ℕ) (H : Form k) (D : Polynomial k)
    (π : Labels k →ₗ[k] Labels k) (l a w d n : ℕ) :=
  curtail (k:=k) (M:=Labels k) (atPole D a) (rack k l (a-H.totalDegree) (w-Raw.index H))
    (palette l (reserve pin msg μ H a w d n)) (LinearMap.mulLeft k (LC H)) π

theorem in_archive : P ∈ archive pin msg μ H D π l a w d n ↔
    P ∈ palette l (reserve pin msg μ H a w d n) ∧
      ∃ Q ∈ rack k l (a-H.totalDegree) (w-Raw.index H),π P-LC H*Q ∈ atPole D a := by
  unfold archive
  exact in_curtail (M:=Labels k) (atPole D a) (rack k l (a-H.totalDegree) (w-Raw.index H))
    (palette l (reserve pin msg μ H a w d n)) (LinearMap.mulLeft k (LC H)) π P

theorem archive_le : archive pin msg μ H D π l a w d n ≤ physically k l a w d n :=
  fun _ hp => palette_mono le_rfl reserve_le (in_archive.mp hp).1

instance finite_archive : Module.Finite k (archive pin msg μ H D π l a w d n) :=
  Submodule.finiteDimensional_of_le (K:=k) (V:=Labels k) archive_le

theorem archive_rank (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (ha : H.totalDegree≤a) (hw : Raw.index H≤w)
    (hp : ∀ P ∈ rack k l a w,π P ∈ rack k l a w)
    (pin msg : ι → k) (μ : ι → ℕ) (d n : ℕ) :
    (l+1)*finrank k (reserve pin msg μ H a w d n)+
        finrank k (poleImage D l (a-H.totalDegree) (w-Raw.index H) a) ≤
      finrank k (poleImage D l a w a)+finrank k (archive pin msg μ H D π l a w d n) := by
  have hs := @curtail_bound k _ (Labels k) _ _ (rack k l a w) (atPole D a)
    (rack k l (a-H.totalDegree) (w-Raw.index H)) (palette l (reserve pin msg μ H a w d n))
  have h₁ := hs (LinearMap.mulLeft k (LC H)) π
  have h₂ := h₁ (pole_finite hD l a w a) (palette_finite (l:=l) (V:=reserve pin msg μ H a w d n))
  have h₃ := h₂ (fun P hP => hp P (palette_mono le_rfl (reserve_le.trans phys_le) hP))
  have h₄ := h₃ (fun P hP => stretch (H:=H) (full_box.mpr ⟨le_rfl,le_rfl⟩) ha hw hP)
  have h₅ := h₄ (fun P => pole_cancel (P:=P) (b:=a) hh (Polynomial.ne_zero_of_natDegree_gt hD))
  rw [←palette_dim]
  exact h₅

end Aster71.Banner
end
end

/- AsterBannerMoney71 -/
section
/-! Accounting identity for the two local ranks and the two physical dimensions. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}

open Biv

def credit (l a w b u n L h : ℕ) :=
  (l+1)*(n*sizeBox a w+L*sizeBox (a-b) (w-u)+131071*degBox (a-b) (w-u)+
    h*derBox (a-b) (w-u))+h*poleBox (a-b) (w-u)

def debit (l a w b u n h δ c : ℕ) :=
  (l+1)*(n*sizeBox (a-b) (w-u)+131071*degBox a w+h*derBox a w+262144*δ+c)+h*poleBox a w

theorem paid (z a n L h δ c x y t s v r C₀ C₁ T₀ T₁ P₀ P₁ E₀ E₁ : ℕ)
    (h₁ : (n+h*a)*C₀ ≤ x+(131071+h)*T₀)
    (h₂ : (n+h*a)*C₁ = y+(131071+h)*T₁+L*C₁)
    (h₃ : t+h*(z*T₀)=h*(z*(a*C₀+P₀)+E₀))
    (h₄ : s+h*(z*T₁)=h*(z*(a*C₁+P₁)+E₁))
    (h₅ : x≤262144*δ+v) (h₆ : z*v+s≤t+r)
    (h₇ : z*(n*C₁+131071*T₀+h*P₀+262144*δ+c)+h*E₀ <
      z*(n*C₀+L*C₁+131071*T₁+h*P₁)+h*E₁) :
    z*c+z*y<r := by
  have hu := Nat.mul_le_mul_left z (h₁.trans (Nat.add_le_add_right h₅ _))
  have hv := congrArg (z * ·) h₂
  clear h₁ h₂ h₅
  ring_nf at hu hv h₃ h₄ h₆ h₇ ⊢
  omega

def sliverStep : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, s => if s = 0 then 0 else s + sliverStep k (s - 131071)

theorem sliverStep_eq (K s : ℕ) :
    sliverStep K s = ∑ k ∈ range K, (s - 131071 * k) := by
  induction K generalizing s with
  | zero => simp [sliverStep]
  | succ K ih =>
    rw [sliverStep, sum_range_succ']
    simp only [Nat.mul_zero, Nat.sub_zero]
    split_ifs with hs
    · subst hs; simp
    · rw [ih (s - 131071), add_comm]
      exact congrArg (· + s) (sum_congr rfl fun k _ => by omega)

def sliverAmt (a b w u n L : ℕ) : ℕ :=
  momentN 0 (w - u) * sliverStep 96 (L + 131071 * (a - b) - n)

theorem paidSliver (z a n L h δ c S x y t s v r C₀ C₁ T₀ T₁ P₀ P₁ E₀ E₁ : ℕ)
    (h₁ : (n+h*a)*C₀ ≤ x+(131071+h)*T₀)
    (h₂ : y+(131071+h)*T₁+L*C₁ ≤ (n+h*a)*C₁+S)
    (h₃ : t+h*(z*T₀)=h*(z*(a*C₀+P₀)+E₀))
    (h₄ : s+h*(z*T₁)=h*(z*(a*C₁+P₁)+E₁))
    (h₅ : x≤262144*δ+v) (h₆ : z*v+s≤t+r)
    (h₇ : z*(n*C₁+131071*T₀+h*P₀+262144*δ+c)+h*E₀+z*S <
      z*(n*C₀+L*C₁+131071*T₁+h*P₁)+h*E₁) :
    z*c+z*y<r := by
  have hu := Nat.mul_le_mul_left z (h₁.trans (Nat.add_le_add_right h₅ _))
  have hv := Nat.mul_le_mul_left z h₂
  clear h₁ h₂ h₅
  ring_nf at hu hv h₃ h₄ h₆ h₇ ⊢
  omega

end Aster71.Banner
end
end

/- AsterBannerSurplus71 -/
section
/-! Positive surplus over a prescribed layer budget after charging all global multiples. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R : Form k} {P Q S : Labels k} {D : Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable {ι : Type} {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}

open Raw

theorem slice_card_le {Q : Finset Shape} {w d : ℕ}
    (hQ : ∀ x ∈ Q, Contact.ord x ≤ w) :
    (Q.filter (fun x => x.degree = d)).card ≤ momentN 0 w := by
  have hcard : (sheets w).card = momentN 0 w := by
    have hm := moment_eq (by decide : 0 ≤ 3) w
    simpa using hm
  rw [← hcard]
  refine Finset.card_le_card_of_injOn (fun x => (x 1, x 2, x 3, w - Contact.ord x)) ?_ ?_
  · intro x hx
    simp only [Finset.mem_coe, mem_filter] at hx
    have hord := hQ x hx.1
    have hord_eq := Contact.ord_eq x
    rw [Finset.mem_coe, sheet_mem]
    omega
  · intro x hx y hy hxy
    simp only [Finset.mem_coe, mem_filter] at hx hy
    have h1 : x 1 = y 1 := congrArg Prod.fst hxy
    have h2 : x 2 = y 2 := congrArg (fun p => p.2.1) hxy
    have h3 : x 3 = y 3 := congrArg (fun p => p.2.2.1) hxy
    have hd : x.degree = y.degree := hx.2.trans hy.2.symm
    rw [Contact.deg_eq, Contact.deg_eq] at hd
    have h0 : x 0 = y 0 := by omega
    exact Finsupp.ext fun i => by fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3

theorem residual_sliver_any {Q : Finset Shape} {A w n L h a : ℕ}
    (hQ : ∀ x ∈ Q, x.degree ≤ A ∧ Contact.ord x ≤ w)
    (hA : A ≤ a) (hL : L ≤ n) (hK : L + 131071 * A ≤ n + 96 * 131071) :
    (∑ x ∈ Q, ((n + h * a - L) - (131071 + h) * x.degree)) +
      (131071 + h) * (∑ x ∈ Q, x.degree) + L * Q.card ≤
      (n + h * a) * Q.card + momentN 0 w * sliverStep 96 (L + 131071 * A - n) := by
  have hpoint : (∑ x ∈ Q, ((n + h * a - L) - (131071 + h) * x.degree)) +
      (131071 + h) * (∑ x ∈ Q, x.degree) + L * Q.card =
      (n + h * a) * Q.card +
        ∑ x ∈ Q, ((131071 + h) * x.degree - (n + h * a - L)) := by
    have h1 : L * Q.card = ∑ _ ∈ Q, L := by simp [mul_comm]
    have h2 : (n + h * a) * Q.card = ∑ _ ∈ Q, (n + h * a) := by simp [mul_comm]
    rw [h1, h2, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    omega
  rw [hpoint]
  refine Nat.add_le_add_left ?_ _
  have hstep1 : ∑ x ∈ Q, ((131071 + h) * x.degree - (n + h * a - L)) ≤
      ∑ x ∈ Q, ((L + 131071 * A - n) - 131071 * (A - x.degree)) := by
    refine sum_le_sum fun x hx => ?_
    have hdeg := (hQ x hx).1
    have hha := Nat.mul_le_mul_left h (hdeg.trans hA)
    have h131 := Nat.mul_le_mul_left 131071 hdeg
    rw [add_mul, Nat.mul_sub]
    omega
  refine hstep1.trans ?_
  have hsub : ∑ x ∈ Q, ((L + 131071 * A - n) - 131071 * (A - x.degree)) =
      ∑ x ∈ Q.filter (fun x => A - x.degree < 96),
        ((L + 131071 * A - n) - 131071 * (A - x.degree)) := by
    symm
    refine sum_subset (filter_subset _ _) ?_
    intro x hx hnx
    simp only [mem_filter, not_and, not_lt] at hnx
    have h96 := hnx hx
    have hm := Nat.mul_le_mul_left 131071 h96
    omega
  rw [hsub]
  have hmaps : ∀ x ∈ Q.filter (fun x => A - x.degree < 96), A - x.degree ∈ range 96 :=
    fun _ hx => mem_range.mpr (mem_filter.mp hx).2
  rw [← sum_fiberwise_of_maps_to hmaps, sliverStep_eq, mul_sum]
  refine sum_le_sum fun k _ => ?_
  have hinner : ∑ x ∈ (Q.filter (fun x => A - x.degree < 96)).filter (fun x => A - x.degree = k),
      ((L + 131071 * A - n) - 131071 * (A - x.degree)) ≤
      (Q.filter (fun x => A - x.degree = k)).card * ((L + 131071 * A - n) - 131071 * k) := by
    calc
      _ = ∑ _x ∈ (Q.filter (fun x => A - x.degree < 96)).filter (fun x => A - x.degree = k),
            ((L + 131071 * A - n) - 131071 * k) := by
          refine sum_congr rfl fun x hx => ?_
          rw [(mem_filter.mp hx).2]
      _ = ((Q.filter (fun x => A - x.degree < 96)).filter (fun x => A - x.degree = k)).card *
            ((L + 131071 * A - n) - 131071 * k) := by
          rw [sum_const, smul_eq_mul]
      _ ≤ (Q.filter (fun x => A - x.degree = k)).card * ((L + 131071 * A - n) - 131071 * k) :=
          Nat.mul_le_mul_right _ (card_le_card (filter_subset_filter _ (filter_subset _ _)))
  refine hinner.trans (Nat.mul_le_mul_right _ ?_)
  by_cases hkA : k ≤ A
  · have hsub2 : Q.filter (fun x => A - x.degree = k) ⊆ Q.filter (fun x => x.degree = A - k) := by
      intro x hx
      rw [mem_filter] at hx ⊢
      have := (hQ x hx.1).1
      exact ⟨hx.1, by omega⟩
    exact (card_le_card hsub2).trans (slice_card_le (fun x hx => (hQ x hx).2))
  · have hemp : Q.filter (fun x => A - x.degree = k) = ∅ := by
      ext x
      simp only [mem_filter, notMem_empty, iff_false, not_and]
      intro hx
      have := (hQ x hx).1
      omega
    rw [hemp, card_empty]
    exact Nat.zero_le _

theorem residual_columns {L : ℕ} (hn : L ≤ n ∧ L + 131071 * (a - b) ≤ n + 96 * 131071) (w h : ℕ) :
    columns (a-b) w w (131071+h) (n+h*a-L)+(131071+h)*degBox (a-b) w+L*sizeBox (a-b) w ≤
      (n+h*a)*sizeBox (a-b) w + momentN 0 w * sliverStep 96 (L + 131071 * (a - b) - n) :=
  residual_sliver_any (Q := Contact.entries (a-b) w w)
    (fun x hx => ⟨(Contact.entry.mp hx).1, (Contact.entry.mp hx).2.1⟩)
    (Nat.sub_le a b) hn.1 hn.2

variable [Fintype ι] [CharP k 2130706433]

theorem archive_surplus (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (ha : w≤a) (hw : w-Raw.index H≤a-H.totalDegree) (hl : a≤l)
    (hp : ∀ P ∈ rack k l a w,π P ∈ rack k l a w)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (hM : Meter H.totalDegree (Raw.index H) a w m e δ)
    (hn : altitude (131071+D.natDegree) H ≤ n ∧
      altitude (131071+D.natDegree) H+131071*(a-H.totalDegree)≤n+96*131071)
    (hg : debit l a w H.totalDegree (Raw.index H) n D.natDegree δ c +
      (l+1)*sliverAmt a H.totalDegree w (Raw.index H) n (altitude (131071+D.natDegree) H) <
      credit l a w H.totalDegree (Raw.index H) n (altitude (131071+D.natDegree) H) D.natDegree) :
    (l+1)*c+(l+1)*columns (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H)
      (131071+D.natDegree) (n+D.natDegree*a-altitude (131071+D.natDegree) H) <
      finrank k (archive pin msg (fun i => m-e*μ i) H D π l a w (131071+D.natDegree)
        (n+D.natDegree*a)) := by
  let h := D.natDegree
  let L := altitude (131071+h) H
  let b := H.totalDegree
  let u := Raw.index H
  have h₁ := linear_lower a w (131071+h) (n+h*a)
  have h₂ := residual_columns hn (w-u) h
  have h₃ := full_rank hD ha le_rfl hl
  have h₄ := full_rank hD hw (Nat.sub_le _ _) hl
  have h₅ := reserve_bound hM hh hf hc (131071+h) (n+h*a)
  have h₆ := archive_rank hh hD hM.size hM.width hp pin msg (fun i => m-e*μ i)
    (131071+h) (n+h*a)
  exact Aster71.Banner.paidSliver (l+1) a n L h δ c (sliverAmt a b w u n L) _ _ _ _ _ _
    (sizeBox a w) (sizeBox (a-b) (w-u))
    (degBox a w) (degBox (a-b) (w-u)) (derBox a w) (derBox (a-b) (w-u))
    (poleBox a w) (poleBox (a-b) (w-u)) h₁ h₂ h₃ h₄ h₅ h₆ hg

end Aster71.Banner
end
end

/- AsterBannerCeiling71 -/
section
/-! Physical height modulo any polynomial multiple of the static equation. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R : Form k} {P Q S : Labels k} {D : Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

theorem scale_column (D : Polynomial k) (hF : F ∈ physical k a w w d n)
    (hd : n=0 ∨ D.natDegree+n≤m) : cc D*F ∈ physical k a w w d m := by
  refine phys_mem.mpr fun x hx => ?_
  have h := MvPolynomial.mem_support_iff.mp hx
  rw [MvPolynomial.coeff_C_mul] at h
  obtain ⟨hb,hh⟩ := phys_mem.mp hF x (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul h))
  refine ⟨hb,?_⟩
  rw [MvPolynomial.coeff_C_mul]
  have := Polynomial.natDegree_mul_le (p:=D) (q:=F.coeff x)
  omega

theorem scale_palette (D : Polynomial k) (hP : P ∈ physically k l a w d n)
    (hd : n=0 ∨ D.natDegree+n≤m) : LC (cc D)*P ∈ physically k l a w d m := by
  obtain ⟨h₁,h₂⟩ := mem_palette.mp hP
  refine mem_palette.mpr ⟨(Polynomial.natDegree_C_mul_le ..).trans h₁,fun i => ?_⟩
  rw [Polynomial.coeff_C_mul]
  exact scale_column _ (h₂ i) hd

def ceiling (H : Form k) (l a w d n : ℕ) : Submodule k (Labels k) :=
  physically k l a w d n ⊔ (Ideal.span {LC H}).restrictScalars k

theorem in_ceiling : P ∈ ceiling H l a w d n ↔
    ∃ Q ∈ physically k l a w d n,LC H ∣ P-Q := by
  rw [ceiling,Submodule.mem_sup]
  constructor
  · rintro ⟨Q,hQ,R,hR,rfl⟩
    exact ⟨Q,hQ,by rw [add_sub_cancel_left Q R];exact Ideal.mem_span_singleton.mp hR⟩
  rintro ⟨Q,hQ,h⟩
  exact ⟨Q,hQ,P-Q,Ideal.mem_span_singleton.mpr h,add_sub_cancel Q P⟩

theorem scale_ceiling (D : Polynomial k) (hP : P ∈ ceiling H l a w d n)
    (hd : n=0 ∨ D.natDegree+n≤m) : LC (cc D)*P ∈ ceiling H l a w d m := by
  obtain ⟨Q,hQ,h⟩ := in_ceiling.mp hP
  refine in_ceiling.mpr ⟨_,scale_palette D hQ hd,?_⟩
  rw [←mul_sub (LC (cc D)) P Q]
  exact dvd_mul_of_dvd_right h _

theorem ceiling_mono (hn : n≤m) : ceiling H l a w d n ≤ ceiling H l a w d m := by
  intro P hP
  simpa only [map_one,one_mul] using scale_ceiling (m:=m) 1 hP (Or.inr (by simpa))

end Aster71.Banner
end
end

/- AsterBannerRetain71 -/
section
/-! The filtration at infinity using one cleared denominator, valid for every order even above the physical ceiling. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R : Form k} {P Q S : Labels k} {D : Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

variable {A B : Polynomial k}

def retain (H : Form k) (l a w d n r : ℕ) : Submodule k (Labels k) where
  carrier := {P | ∃ A : Polynomial k,A≠0 ∧ LC (cc A)*P ∈ ceiling H l a w d (A.natDegree+n-r)}
  zero_mem' := ⟨1,one_ne_zero,by rw [mul_zero];exact zero_mem _⟩
  add_mem' := by
    rintro P Q ⟨A,hA,hP⟩ ⟨B,hB,hQ⟩
    refine ⟨A*B,mul_ne_zero hA hB,?_⟩
    rw [Polynomial.natDegree_mul hA hB,map_mul,map_mul,mul_add,
      mul_comm (LC (cc A)) (LC (cc B)),mul_assoc,mul_comm (LC (cc B)) (LC (cc A)),mul_assoc]
    exact Submodule.add_mem _ (scale_ceiling B hP (by omega)) (scale_ceiling A hQ (by omega))
  smul_mem' := by
    rintro c P ⟨A,hA,hP⟩
    refine ⟨A,hA,?_⟩
    rw [mul_smul_comm c (LC (cc A)) P]
    exact Submodule.smul_mem _ _ hP

theorem in_retain : P ∈ retain H l a w d n r ↔
    ∃ A : Polynomial k,A≠0 ∧ LC (cc A)*P ∈ ceiling H l a w d (A.natDegree+n-r) := Iff.rfl

theorem retain_begin : physically k l a w d n ≤ retain H l a w d n 0 := by
  intro P hP
  refine ⟨1,one_ne_zero,?_⟩
  rw [map_one,map_one,one_mul,Polynomial.natDegree_one,zero_add,Nat.sub_zero]
  exact in_ceiling.mpr ⟨P,hP,by rw [sub_self P];exact dvd_zero _⟩

theorem retain_mono (hs : s≤r) : retain H l a w d n r ≤ retain H l a w d n s := by
  rintro P ⟨A,hA,hP⟩
  exact ⟨A,hA,ceiling_mono (by omega) hP⟩

theorem retain_multiple (hp : LC H ∣ P) : P ∈ retain H l a w d n r := by
  refine ⟨1,one_ne_zero,?_⟩
  rw [map_one,map_one,one_mul]
  exact in_ceiling.mpr ⟨0,zero_mem _,by rw [sub_zero P];exact hp⟩

theorem retain_scale (hP : P ∈ retain H l a w d n r) (he : B.natDegree+n+s ≤ m+r) :
    LC (cc B)*P ∈ retain H l a w d m s := by
  obtain ⟨A,hA,h⟩ := hP
  refine ⟨A,hA,?_⟩
  rw [mul_left_comm (LC (cc A)) (LC (cc B))]
  exact scale_ceiling B h (by omega)

theorem retain_cancel (hB : B≠0)
    (hp : LC (cc B)*P ∈ retain H l a w d (n+B.natDegree) r) :
    P ∈ retain H l a w d n r := by
  obtain ⟨A,hA,h⟩ := hp
  refine ⟨A*B,mul_ne_zero hA hB,?_⟩
  rw [map_mul,map_mul,mul_assoc,Polynomial.natDegree_mul hA hB,
    show A.natDegree+B.natDegree+n=A.natDegree+(n+B.natDegree) by omega]
  exact h

end Aster71.Banner
end
end

/- AsterBannerLower71 -/
section
/-! The top physical coefficient of a polynomial scalar after a common degree shift. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R : Form k} {P Q S : Labels k} {D : Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

variable {A : Polynomial k}

def lower (m : ℕ) (A : Polynomial k) :=
  Polynomial.C (A.coeff m)*Polynomial.X^m-A

theorem lower_degree (ha : A.natDegree≤m) (hz : lower m A≠0) :
    (lower m A).natDegree<m := by
  have hb : (lower m A).natDegree ≤ m := by
    refine Polynomial.natDegree_sub_le _ _ |>.trans (max_le ?_ ha)
    exact (Polynomial.natDegree_C_mul_le ..).trans (Polynomial.natDegree_X_pow (R:=k) m).le
  refine lt_of_le_of_ne hb fun he => ?_
  have hc : (lower m A).coeff m=0 := by
    rw [lower,Polynomial.coeff_sub,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow_self,
      mul_one,sub_self]
  apply Polynomial.leadingCoeff_ne_zero.mpr hz
  rw [←Polynomial.coeff_natDegree,he,hc]

theorem label_smul (β : k) (P : Labels k) :
    β • P = LC (cc (Polynomial.C β))*P := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  rw [AddMonoidAlgebra.coeff_smul_apply,Polynomial.coeff_C_mul,inner_smul]

theorem lower_eq (A : Polynomial k) (m : ℕ) (P : Labels k) :
    LC (cc (Polynomial.X^m))*(A.coeff m • P) =
      LC (cc (lower m A))*P+LC (cc A)*P := by
  rw [label_smul,←mul_assoc,←add_mul,←map_add,←map_add,lower,sub_add_cancel,
    mul_comm (Polynomial.C _),map_mul,map_mul]

theorem retain_lower (ha : A.natDegree≤m) (hp : P ∈ retain H l a w d n r) :
    LC (cc (lower m A))*P ∈ retain H l a w d (n+m) (r+1) := by
  by_cases hz : lower m A=0
  · rw [hz,map_zero,map_zero,zero_mul]
    exact zero_mem _
  have := lower_degree ha hz
  exact retain_scale hp (by omega)

end Aster71.Banner
end
end

/- AsterBannerIndependent71 -/
section
/-! A relation over the fraction field would lower at least one physical leading coefficient. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R : Form k} {P Q S : Labels k} {D : Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

variable {ι : Type} [Fintype ι] {p₀ : ι → Labels k}

theorem lower_combination (hP : ∀ i,p₀ i ∈ retain H l a w d n r) (A : ι → Polynomial k)
    (hm : ∀ i,(A i).natDegree≤m) (hh : LC H ∣ ∑ i,LC (cc (A i))*p₀ i) :
    ∑ i,(A i).coeff m • p₀ i ∈ retain H l a w d n (r+1) := by
  apply retain_cancel (pow_ne_zero m (Polynomial.X_ne_zero (R:=k)))
  rw [Polynomial.natDegree_X_pow,mul_sum]
  simp_rw [lower_eq]
  rw [sum_add_distrib]
  exact Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => retain_lower (hm i) (hP i))
    (retain_multiple hh)

theorem retain_relation (hP : ∀ i,p₀ i ∈ retain H l a w d n r)
    (hi : ∀ c : ι → k,∑ i,c i • p₀ i ∈ retain H l a w d n (r+1) → ∀ i,c i=0)
    (A : ι → Polynomial k) (hh : LC H ∣ ∑ i,LC (cc (A i))*p₀ i) (i : ι) : A i = 0 := by
  by_contra he
  let S := Finset.univ.filter (fun j => A j ≠ 0)
  obtain ⟨j,hj,hmax⟩ := exists_max_image S (fun j => (A j).natDegree)
    ⟨i,mem_filter.mpr ⟨mem_univ _,he⟩⟩
  have hle (i : ι) : (A i).natDegree ≤ (A j).natDegree := by
    by_cases h : A i = 0
    · rw [h,Polynomial.natDegree_zero]
      exact Nat.zero_le _
    exact hmax i (mem_filter.mpr ⟨mem_univ _,h⟩)
  apply Polynomial.leadingCoeff_ne_zero.mpr (mem_filter.mp hj).2
  rw [←Polynomial.coeff_natDegree]
  exact hi (fun i => (A i).coeff (A j).natDegree) (lower_combination hP A hle hh) j

variable {M : Type} [AddCommGroup M] [Module E M] {z : ι → M}

theorem retain_independent (hP : ∀ i,p₀ i ∈ retain H l a w d n r)
    (hi : ∀ c : ι → k,∑ i,c i • p₀ i ∈ retain H l a w d n (r+1) → ∀ i,c i=0)
    (hZ : ∀ A : ι → Polynomial k,∑ i,ν (A i) • z i = 0 → LC H ∣ ∑ i,LC (cc (A i))*p₀ i) :
    LinearIndependent E z := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  obtain ⟨q,hq,A,hA⟩ := clear_scalar (E:=k) c
  have hh : ∑ i,ν (A i) • z i = 0 := by
    simp_rw [hA,mul_smul,←Finset.smul_sum,hc,smul_zero]
  have he := retain_relation hP hi A (hZ A hh) i
  exact (mul_eq_zero.mp ((hA i).symm.trans (by rw [he,map_zero]))).resolve_left hq

end Aster71.Banner
end
end

/- AsterBannerGap71 -/
section
/-! Independent representatives for a single layer of an arbitrary pair of subspaces. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}

variable {M : Type} [AddCommGroup M] [Module k M]

theorem gap (V W : Submodule k M) (hv : Module.Finite k V) :
    ∃ t : ℕ,finrank k V=t+finrank k (V ⊓ W : Submodule k M) ∧ ∃ z : Fin t → M,
      (∀ i,z i ∈ V) ∧ (∀ c : Fin t → k,∑ i,c i • z i ∈ W → ∀ i,c i=0) := by
  let S := V.map W.mkQ
  let B := Module.finBasis k S
  have hm (i : Fin (finrank k S)) : ∃ x ∈ V,W.mkQ x = (B i).val := (B i).property
  choose z hz he using hm
  refine ⟨finrank k S,(image_kernel V W).symm,z,hz,?_⟩
  have hi : LinearIndependent k (fun i => W.mkQ (z i)) := by
    simp_rw [he]
    exact B.linearIndependent.map' S.subtype (LinearMap.ker_eq_bot.mpr S.subtype_injective)
  intro c hc
  have hh : W.mkQ (∑ i,c i • z i)=0 := by
    rw [←LinearMap.mem_ker,Submodule.ker_mkQ]
    exact hc
  simp_rw [map_sum,map_smul] at hh
  exact Fintype.linearIndependent_iff.mp hi c hh

end Aster71.Banner
end
end

/- AsterBannerLayer71 -/
section
/-! Comparison of one quotient-height step with rational-function dimension. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R : Form k} {P Q S : Labels k} {D : Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable {M : Type} [AddCommGroup M] [Module E M] {z : Labels k → M}
  {V : Submodule k (Labels k)} {bill : ℕ → ℕ}

def faithful (H : Form k) (E : Type) [Field E] [Algebra (Polynomial k) E]
    {M : Type} [AddCommGroup M] [Module E M] (z : Labels k → M) :=
  ∀ (t : ℕ) (p : Fin t → Labels k) (A : Fin t → Polynomial k),
    ∑ i,algebraMap (Polynomial k) E (A i) • z (p i) = 0 →
      LC H ∣ ∑ i,LC (cc (A i))*p i

def layer (V : Submodule k (Labels k)) (H : Form k) (l a w d n r : ℕ) :=
  V ⊓ retain H l a w d n r

instance layer_finite [Module.Finite k V] : Module.Finite k (layer V H l a w d n r) :=
  Submodule.finiteDimensional_of_le (K:=k) (V:=Labels k)
    (inf_le_left : layer V H l a w d n r ≤ V)

theorem layer_start (hv : V≤physically k l a w d n) : layer V H l a w d n 0=V :=
  inf_eq_left.mpr (hv.trans retain_begin)

theorem layer_gap [Module.Finite k V] (hz : faithful H E z) (l a w d n r : ℕ) :
    ∃ t : ℕ,finrank k (layer V H l a w d n r)=t+finrank k (layer V H l a w d n (r+1)) ∧
      ∃ p : Fin t → Labels k,(∀ i,p i ∈ layer V H l a w d n r) ∧
        LinearIndependent E (fun i => z (p i)) := by
  obtain ⟨t,ht,p,hp,hi⟩ := gap (M:=Labels k) (k:=k) (layer V H l a w d n r)
    (retain H l a w d n (r+1)) layer_finite
  refine ⟨t,?_,p,hp,retain_independent (p₀:=p) (fun i => (hp i).2) hi (hz t p)⟩
  unfold layer at ht ⊢
  rw [inf_assoc,inf_eq_right.mpr (retain_mono (Nat.le_succ r))] at ht
  exact ht

theorem layer_stop (hv : V≤physically k l a w d n)
    (hh : ∀ P ∈ layer V H l a w d n r,LC H ∣ P) :
    finrank k (layer V H l a w d n r) ≤ (l+1)*columns (a-H.totalDegree)
      (w-Raw.index H) (w-Raw.index H) d (n-Raw.altitude d H) := by
  have he : layer V H l a w d n r ≤ palette l (multiple H a w d n) := by
    intro P hP
    obtain ⟨hd,hf⟩ := mem_palette.mp (hv hP.1)
    have ht := (Polynomial.C_dvd_iff_dvd_coeff H P).mp (hh P hP)
    exact mem_palette.mpr ⟨hd,fun i => factor_physical (hf i) (ht i)⟩
  refine (Submodule.finrank_mono (R:=k) (M:=Labels k) he).trans ?_
  rw [palette_dim]
  exact Nat.mul_le_mul_left _ (multiple_dim ..)

end Aster71.Banner
end
end

/- AsterBannerBill71 -/
section
/-! Summing rational ranks independently of any height denominators. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R : Form k} {P Q S : Labels k} {D : Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable {M : Type} [AddCommGroup M] [Module E M] {z : Labels k → M}
  {V : Submodule k (Labels k)} {bill : ℕ → ℕ}

def layerLimit (E : Type) [Field E] {M : Type} [AddCommGroup M] [Module E M]
    (z : Labels k → M) (V : Submodule k (Labels k)) (c : ℕ) :=
  ∀ t : ℕ,∀ p : Fin t → Labels k,(∀ i,p i ∈ V) → LinearIndependent E (fun i => z (p i)) → t≤c

theorem layer_bill [Module.Finite k V] (hz : faithful H E z)
    (hh : ∀ r < m,layerLimit E z (layer V H l a w d n r) (bill r)) :
    finrank k (layer V H l a w d n 0) ≤ (∑ r ∈ range m,bill r)+finrank k (layer V H l a w d n m) := by
  induction m with
  | zero => rw [sum_range_zero,zero_add]
  | succ m ih =>
    obtain ⟨t,ht,p,hp,hi⟩ := layer_gap (V:=V) hz l a w d n m
    have h₁ := hh m (Nat.lt_succ_self m) t p hp hi
    have h₂ := ih (fun r hr => hh r (Nat.lt_succ_of_lt hr))
    rw [sum_range_succ]
    omega

theorem layer_due [Module.Finite k V] (hz : faithful H E z)
    (hv : V≤physically k l a w d n)
    (hh : ∀ r < m,layerLimit E z (layer V H l a w d n r) (bill r))
    (he : ∀ P ∈ layer V H l a w d n m,LC H ∣ P) (hg : ∑ r ∈ range m,bill r ≤ (l+1)*c) :
    finrank k V ≤ (l+1)*c+(l+1)*columns (a-H.totalDegree) (w-Raw.index H)
      (w-Raw.index H) d (n-Raw.altitude d H) := by
  have hb := layer_bill hz hh
  rw [layer_start hv] at hb
  exact hb.trans (Nat.add_le_add hg (layer_stop hv he))

end Aster71.Banner
end
end

/- AsterBannerSlices71 -/
section
/-! A second filtration by the last two jet variables. Thresholds may be nonmonotone. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}
variable {E M : Type} [Field E] [AddCommGroup M] [Module E M]
  {U V W : Submodule E M} {cap : ℕ → Submodule E M} {μ bdr : ℕ → ℕ}

theorem slice_cost (h : V≤W) (U : Submodule E M) (hw : Module.Finite E W)
    (hg : finrank E W=finrank E V+n) :
    finrank E (U ⊓ W : Submodule E M) ≤ finrank E (U ⊓ V : Submodule E M)+n := by
  have h₁ : Module.Finite E (U ⊓ W : Submodule E M) :=
    Submodule.finiteDimensional_of_le (inf_le_right : U ⊓ W ≤ W)
  have h₂ : Module.Finite E V := Submodule.finiteDimensional_of_le h
  have hh := Submodule.finrank_sup_add_finrank_inf_eq (U ⊓ W) V
  rw [inf_assoc,inf_eq_right.mpr h] at hh
  have hh' := Submodule.finrank_mono (sup_le (inf_le_right : U ⊓ W ≤ W) h)
  omega

theorem slice_bound (h₀ : cap 0=⊥) (hc : Monotone cap)
    (hf : ∀ t,Module.Finite E (cap t)) (hm : ∀ t≤w,finrank E (cap (t+1))=finrank E (cap t)+μ t)
    (hr : ∀ t≤w,bdr t≤r → Disjoint U (cap (t+1))) :
    finrank E (U ⊓ cap (w+1) : Submodule E M) ≤
      ∑ t ∈ range (w+1),if r < bdr t then μ t else 0 := by
  have hh (n : ℕ) (hn : n≤w+1) :
      finrank E (U ⊓ cap n : Submodule E M) ≤ ∑ t ∈ range n,if r<bdr t then μ t else 0 := by
    induction n with
    | zero => rw [h₀,inf_bot_eq,finrank_bot,sum_range_zero]
    | succ n ih =>
      rw [sum_range_succ]
      split
      · exact (slice_cost (hc (Nat.le_succ n)) U (hf _) (hm n (by omega))).trans
          (Nat.add_le_add_right (ih (by omega)) _)
      rw [disjoint_iff.mp (hr n (by omega) (by omega)),finrank_bot]
      exact Nat.zero_le _
  exact hh _ le_rfl

def due (w : ℕ) (μ bdr : ℕ → ℕ) (r : ℕ) :=
  ∑ t ∈ range (w+1),if r < bdr t then μ t else 0

theorem due_total (w m : ℕ) (μ bdr : ℕ → ℕ) :
    ∑ r ∈ range m,due w μ bdr r ≤ ∑ t ∈ range (w+1),μ t*bdr t := by
  unfold due
  rw [sum_comm]
  refine sum_le_sum fun t _ => ?_
  rw [←sum_filter,sum_const,smul_eq_mul,mul_comm]
  apply Nat.mul_le_mul_left
  apply le_trans _ (card_range (bdr t)).le
  exact card_le_card fun r hr => mem_range.mpr (mem_filter.mp hr).2

end Aster71.Banner
end
end

/- AsterBannerFleet71 -/
section
/-! At each height, pass to the full rational span of the admissible labels. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R : Form k} {P Q S : Labels k} {D : Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable {M : Type} [AddCommGroup M] [Module E M] {z : Labels k → M}
  {V : Submodule k (Labels k)} {bill : ℕ → ℕ}

variable {cap : ℕ → Submodule E M} {μ bdr : ℕ → ℕ}

def fleet (E : Type) [Field E] {M : Type} [AddCommGroup M] [Module E M]
    (z : Labels k → M) (V : Submodule k (Labels k)) := Submodule.span E (z '' (V : Set (Labels k)))

theorem enters (hP : P ∈ V) : z P ∈ fleet E z V := Submodule.subset_span ⟨P,hP,rfl⟩

theorem slower (hs : s ≤ r) : fleet E z (layer V H l a w d n r) ≤ fleet E z (layer V H l a w d n s) :=
  Submodule.span_mono (Set.image_mono fun _ h => ⟨h.1,retain_mono hs h.2⟩)

theorem fleet_le (hc : ∀ P ∈ V,z P ∈ cap (w+1)) (H : Form k) (l a d n r : ℕ) :
    fleet E z (layer V H l a w d n r) ≤ cap (w+1) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨P,hP,rfl⟩
  exact hc P hP.1

theorem zero_factor (hz : faithful H E z) (he : z P=0) : LC H ∣ P := by
  have hx := hz 1 (fun _ => P) (fun _ => 1) (by simp [he])
  simpa using hx

theorem fleet_limit (h₀ : cap 0=⊥) (hc : Monotone cap)
    (hf : ∀ t,Module.Finite E (cap t)) (hm : ∀ t≤w,finrank E (cap (t+1))=finrank E (cap t)+μ t)
    (hv : ∀ P ∈ V,z P ∈ cap (w+1))
    (hr : ∀ t≤w,Disjoint (fleet E z (layer V H l a w d n (bdr t))) (cap (t+1))) (r : ℕ) :
    layerLimit E z (layer V H l a w d n r) (due w μ bdr r) := by
  intro t p hp hi
  let U := fleet E z (layer V H l a w d n r)
  have he := fleet_le hv H l a d n r
  have hU : Module.Finite E U := by
    have := hf (w+1)
    exact Submodule.finiteDimensional_of_le he
  have hx : Submodule.span E (Set.range fun i => z (p i)) ≤ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact enters (hp i)
  have ht := Submodule.finrank_mono hx
  rw [finrank_span_eq_card hi,Fintype.card_fin] at ht
  have hb := slice_bound (U:=U) (bdr:=bdr) (r:=r) h₀ hc hf hm
    (fun i hi hs => (hr i hi).mono_left (slower hs))
  rw [inf_eq_left.mpr he] at hb
  exact ht.trans hb

end Aster71.Banner
end
end

/- AsterBannerSieve71 -/
section
/-! One last-two index must contain a nonzero class with the prescribed physical multiplicity. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R : Form k} {P Q S : Labels k} {D : Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable {M : Type} [AddCommGroup M] [Module E M] {z : Labels k → M}
  {V : Submodule k (Labels k)} {bill : ℕ → ℕ}

variable {cap : ℕ → Submodule E M} {μ bdr : ℕ → ℕ}

theorem sieve [Module.Finite k V] (hz : faithful H E z) (hv : V≤physically k l a w d n)
    (h₀ : cap 0=⊥) (hc : Monotone cap)
    (hf : ∀ t,Module.Finite E (cap t)) (hm : ∀ t≤w,finrank E (cap (t+1))=finrank E (cap t)+(l+1)*μ t)
    (hV : ∀ P ∈ V,z P ∈ cap (w+1))
    (hg : ∑ t ∈ range (w+1),μ t*bdr t ≤ c)
    (hp : (l+1)*c+(l+1)*columns (a-H.totalDegree) (w-Raw.index H)
      (w-Raw.index H) d (n-Raw.altitude d H) < finrank k V) :
    ∃ t≤w,∃ y ∈ fleet E z (layer V H l a w d n (bdr t)),y ∈ cap (t+1) ∧ y≠0 := by
  by_contra! hx
  have hr : ∀ t≤w,Disjoint (fleet E z (layer V H l a w d n (bdr t))) (cap (t+1)) :=
    fun t ht => Submodule.disjoint_def.mpr (hx t ht)
  have hs : ∀ P ∈ layer V H l a w d n (bdr w),LC H ∣ P :=
    fun P hP => zero_factor hz (hx w le_rfl _ (enters hP) (hV P hP.1))
  have hh : ∑ r ∈ range (bdr w),due w (fun t => (l+1)*μ t) bdr r ≤ (l+1)*c := by
    apply (due_total ..).trans
    simp_rw [Nat.mul_assoc]
    rw [←mul_sum]
    exact Nat.mul_le_mul_left _ hg
  exact hp.not_ge (layer_due hz hv (fun r _ => fleet_limit h₀ hc hf hm hV hr r) hs hh)

end Aster71.Banner
end
end

/- AsterBannerTailBox71 -/
section
/-! The extra grading restricted to the second and third derivatives. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}

open Contact Biv MvPolynomial Census Koala73.Geometry Koala73.Loom
local notation "Coord" => Fin 4
variable {E L : Type} [Field E] [Field L] [Algebra E L]
  {φ : MvPolynomial Coord E →ₐ[E] L} {x : Shape}
  {F G H : MvPolynomial Coord E}

def scale (i : Coord) := if 2≤ i.val then i.val else 0

def tail (x : Shape) := Finsupp.weight scale x

theorem tail_eq (x : Shape) : tail x=2*x 2+3*x 3 := by
  rw [tail,Finsupp.weight_eq_sum]
  simp [Fin.sum_univ_succ,smul_eq_mul,scale]
  omega

def width (F : MvPolynomial Coord E) := weightedTotalDegree scale F

theorem width_bound (F : MvPolynomial Coord E) : width F≤ idx F := by
  refine cap_equiv.mpr fun x hx => ?_
  have hh : ord x≤ idx F := highest Fin.val F _ hx
  change tail x ≤ _
  rw [tail_eq]
  rw [ord_eq] at hh
  omega

def strip (a w r : ℕ) := (Contact.entries a w w).filter (fun x => tail x<r)

def tailBox (E : Type) [Field E] (a w r : ℕ) :=
  restrictSupport E (↑(strip a w r) : Set Shape)

theorem strip_mem : x∈strip a w r ↔ x.degree≤a ∧ ord x≤w ∧ tail x<r := by
  rw [strip,mem_filter,entry,ord_eq]
  omega

theorem tail_mem : F∈tailBox E a w r ↔ ∀ x∈F.support,x∈strip a w r :=
  mem_restrictSupport_iff E

theorem tail_mono (a w : ℕ) : Monotone (tailBox E a w) := by
  intro r s hrs F hF
  refine tail_mem.mpr fun x hx => ?_
  obtain ⟨hx,hh,ht⟩ := strip_mem.mp (tail_mem.mp hF x hx)
  exact strip_mem.mpr ⟨hx,hh,ht.trans_le hrs⟩

theorem tail_iff (hn : F≠0) : F∈tailBox E a w r ↔
    F.totalDegree≤a ∧ idx F≤w ∧ width F<r := by
  rw [tail_mem]
  constructor
  · intro h
    obtain ⟨x,hx,hg⟩ := F.support.exists_mem_eq_sup (support_nonempty.mpr hn)
      (fun y => Finsupp.weight scale y)
    refine ⟨Finset.sup_le fun x hx => (strip_mem.mp (h x hx)).1,
      Finset.sup_le fun x hx => (strip_mem.mp (h x hx)).2.1,?_⟩
    rw [width,weightedTotalDegree,hg]
    exact (strip_mem.mp (h x hx)).2.2
  rintro ⟨ha,hw,hr⟩ x hx
  exact strip_mem.mpr ⟨(le_totalDegree hx).trans ha,(highest Fin.val F _ hx).trans hw,
    (highest scale F _ hx).trans_lt hr⟩

instance tail_finite_space : Module.Finite E (tailBox E a w r) :=
  Module.Finite.of_basis (basisRestrictSupport E _)

theorem tail_size (E : Type) [Field E] (a w r : ℕ) :
    finrank E (tailBox E a w r)=(strip a w r).card := by
  rw [tailBox,finrank_eq_card_basis (basisRestrictSupport E _)]
  exact Fintype.card_coe _

end Aster71.Banner
end
end

/- AsterBannerTailLaw71 -/
section
/-! Principal kernel of the extra index filtration and its exact cost. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}

open Contact Biv MvPolynomial Census Koala73.Geometry Koala73.Loom
local notation "Coord" => Fin 4
variable {E L : Type} [Field E] [Field L] [Algebra E L]
  {φ : MvPolynomial Coord E →ₐ[E] L} {x : Shape}
  {F G H : MvPolynomial Coord E}

def principal (φ : MvPolynomial Coord E →ₐ[E] L) (H : MvPolynomial Coord E) :=
  ∀ F,φ F=0 ↔ H ∣ F

def residualTail (H : MvPolynomial Coord E) (a w r : ℕ) :=
  tailBox E (a-H.totalDegree) (w-idx H) (r-width H)

def tailView (φ : MvPolynomial Coord E →ₐ[E] L) (a w r : ℕ) :=
  (tailBox E a w r).map φ.toLinearMap

instance view_finite : Module.Finite E (tailView φ a w r) := by
  unfold tailView
  infer_instance

theorem tail_product (hh : H≠0) (hb : H.totalDegree≤a) (hu : idx H≤w) :
    H*F ∈ tailBox E a w r ↔ F ∈ residualTail H a w r := by
  by_cases he : F=0
  · rw [he,mul_zero]
    exact iff_of_true (zero_mem _) (zero_mem _)
  rw [tail_iff (mul_ne_zero hh he),residualTail,tail_iff he,totalDegree_mul_of_isDomain hh he,
    idx,width,weight_mul _ hh he,weight_mul _ hh he]
  unfold idx width at *
  omega

theorem tail_kernel (hp : principal φ H) (hh : H≠0) (hb : H.totalDegree≤a) (hu : idx H≤w)
    (r : ℕ) : tailBox E a w r ⊓ LinearMap.ker φ.toLinearMap =
      (residualTail H a w r).map (LinearMap.mulLeft E H) := by
  ext F
  rw [Submodule.mem_inf,LinearMap.mem_ker]
  change F∈tailBox E a w r ∧ φ F = 0 ↔ _
  rw [hp F]
  constructor
  · rintro ⟨hF,G,rfl⟩
    exact ⟨G,(tail_product hh hb hu).mp hF,rfl⟩
  rintro ⟨G,hG,rfl⟩
  exact ⟨(tail_product hh hb hu).mpr hG,dvd_mul_right _ G⟩

theorem tail_rank_sum (hp : principal φ H) (hh : H≠0) (hb : H.totalDegree≤a) (hu : idx H≤w)
    (r : ℕ) : finrank E (tailView φ a w r)+(strip (a-H.totalDegree) (w-idx H) (r-width H)).card =
      (strip a w r).card := by
  have hx : Function.Injective (LinearMap.mulLeft E H) := fun _ _ he => mul_left_cancel₀ hh he
  have hg := (φ.toLinearMap.domRestrict (tailBox E a w r)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,←Submodule.finrank_map_subtype_eq,
    Submodule.map_comap_eq,Submodule.range_subtype,tail_kernel hp hh hb hu,inj_map_dim _ hx,
    residualTail,tail_size,tail_size] at hg
  exact hg

end Aster71.Banner
end
end

end
end UnitArc024

section UnitSpireTop
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Spire
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Contact
open scoped Classical
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

structure Slot where
  a : ℕ
  b : ℕ
  c : ℕ
  deriving DecidableEq

def Slot.load (s : Slot) := s.a + 2*s.b + 3*s.c
def Slot.size (s : Slot) := s.a+s.b+s.c
def triplet (x : Shape) : Slot := ⟨x 1,x 2,x 3⟩
def triple (u : ℕ) := ((range (u+1)) ×ˢ (range (u/2+1)) ×ˢ (range (u/3+1)))
def bins (u : ℕ) := ((triple u).image fun t => Slot.mk t.1 t.2.1 t.2.2).filter (fun s => s.load ≤ u)

variable {j₀ z₀ : Slot}

theorem mem_bins : j₀ ∈ bins u ↔ j₀.load ≤ u := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  apply mem_image.mpr
  refine ⟨(j₀.a,j₀.b,j₀.c),?_,rfl⟩
  simp only [triple,mem_product,mem_range]
  unfold Slot.load at h
  omega

theorem triplet_load (x : Shape) : (triplet x).load = ord x := (ord_eq x).symm
theorem triplet_degree (x : Shape) : (triplet x).size+x 0 = x.degree := by
  rw [deg_eq]
  simp only [Slot.size,triplet]
  omega

abbrev Curve (k : Type) [Field k] := Polynomial (Polynomial k)
def pencil (F : Form k) (s : Slot) : Curve k :=
  ∑ x ∈ F.support,if triplet x = s then Polynomial.monomial (x 0) (F.coeff x) else 0

theorem pencil_coeff (F : Form k) (x : Shape) :
    (pencil F (triplet x)).coeff (x 0) = F.coeff x := by
  rw [pencil,Polynomial.finsetSum_coeff]
  have h (y : Shape) : (if triplet y = triplet x then Polynomial.monomial (y 0) (F.coeff y)
      else (0 : Curve k)).coeff (x 0) = if y = x then F.coeff y else 0 := by
    by_cases h : y=x
    · simp [h]
    rw [if_neg h]
    split
    next ht =>
      have hn : y 0 ≠ x 0 := by
        intro he
        simp only [triplet,Slot.mk.injEq] at ht
        exact h (Finsupp.ext fun i => by fin_cases i <;> first | exact he | exact ht.1 | exact ht.2.1 | exact ht.2.2)
      simp [Polynomial.coeff_monomial,hn]
    simp
  simp_rw [h]
  rw [sum_ite_eq']
  split
  · rfl
  next hx => exact (not_not.mp (mt mem_support_iff.mpr hx)).symm

theorem pencil_ne (hx : x ∈ F.support) : pencil F (triplet x) ≠ 0 := by
  intro h
  have he := pencil_coeff F x
  rw [h,Polynomial.coeff_zero] at he
  exact mem_support_iff.mp hx he.symm

def recorded (j₀ : Slot) (i : ℕ) : Shape :=
  Finsupp.equivFunOnFinite.symm ![i,j₀.a,j₀.b,j₀.c]

theorem record_triplet (j₀ : Slot) (i : ℕ) : triplet (recorded j₀ i)=j₀ := rfl
theorem record_zero (j₀ : Slot) (i : ℕ) : recorded j₀ i 0 = i := rfl

theorem pencil_read (F : Form k) (j₀ : Slot) (i : ℕ) :
    (pencil F j₀).coeff i = F.coeff (recorded j₀ i) :=
  pencil_coeff F (recorded j₀ i)

theorem pencil_height (F : Form k) (j₀ : Slot) (d : ℕ) {i : ℕ}
    (hi : i ∈ (pencil F j₀).support) :
    ((pencil F j₀).coeff i).natDegree + d * (i+j₀.size) ≤ altitude d F := by
  rw [Polynomial.mem_support_iff,pencil_read] at hi
  have h := Raw.ceiling d F _ (mem_support_iff.mpr hi)
  have ht := triplet_degree (recorded j₀ i)
  rw [record_triplet,record_zero,Nat.add_comm] at ht
  rw [pencil_read,ht]
  exact h

theorem pencil_expand {A : Type} [CommRing A] [Algebra (Polynomial k) A] (ys : Coord → A)
    (hu : Raw.index F ≤ u) :
    MvPolynomial.aeval ys F = ∑ s ∈ bins u,Polynomial.aeval (ys 0) (pencil F s) *
      (ys 1 ^ s.a * ys 2 ^ s.b * ys 3 ^ s.c) := by
  conv => lhs;arg 2;rw [F.as_sum]
  simp only [pencil,map_sum,sum_mul]
  rw [Finset.sum_comm (s:=bins u)]
  refine sum_congr rfl fun x hx => ?_
  have hi : triplet x ∈ bins u := mem_bins.mpr ((triplet_load x).le.trans
    ((Finset.le_sup (f:=ord) hx).trans hu))
  rw [sum_eq_single_of_mem _ hi,if_pos rfl,Polynomial.aeval_monomial,aeval_monomial,Finsupp.prod_fintype,
    Fin.prod_univ_four]
  · simp only [triplet]
    ring
  · exact fun _ => pow_zero _
  intro y _ h
  rw [if_neg (Ne.symm h),map_zero,zero_mul]

end Aster71.Spire
end
end UnitSpireTop

section UnitSpireMatrix
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Spire
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Contact
open scoped Classical
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)


variable {A : Type} [CommRing A] {j₀ z₀ : Slot}
abbrev Window (A : Type) [CommRing A] := MvPolynomial (Fin 3) A
local notation "Z₀" => MvPolynomial.X (R:=A) (σ:=Fin 3) 0
local notation "Z₁" => MvPolynomial.X (R:=A) (σ:=Fin 3) 1
local notation "Z₂" => MvPolynomial.X (R:=A) (σ:=Fin 3) 2

def addr (s : Slot) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 s.a + Finsupp.single 1 s.b + Finsupp.single 2 s.c

theorem addr_inj : Function.Injective addr := by
  rintro ⟨a,b,c⟩ ⟨i,j,k⟩ h
  have ha := DFunLike.congr_fun h (0 : Fin 3)
  have hb := DFunLike.congr_fun h (1 : Fin 3)
  have hc := DFunLike.congr_fun h (2 : Fin 3)
  simp [addr,Finsupp.single_apply] at ha hb hc
  exact Slot.mk.injEq .. |>.mpr ⟨ha,hb,hc⟩

def row (x : A) (s : Slot) : Window A :=
  (C x * Z₀ + 1)^s.a * (C x * Z₁ + Z₀)^s.b * (C x * Z₂ + Z₁)^s.c

def entry (s h : Slot) :=
  ∑ i ∈ range (s.a+1),∑ j ∈ range (s.b+1),∑ l ∈ range (s.c+1),
    if Slot.mk (i+(s.b-j)) (j+(s.c-l)) l = h then
      s.a.choose i*s.b.choose j*s.c.choose l else 0

theorem display (x : A) (s : Slot) (i j l : ℕ) :
    ((C x*Z₀)^i * 1^(s.a-i) * (s.a.choose i : Window A)) *
    ((C x*Z₁)^j * Z₀^(s.b-j) * (s.b.choose j : Window A)) *
    ((C x*Z₂)^l * Z₁^(s.c-l) * (s.c.choose l : Window A)) =
    monomial (addr ⟨i+(s.b-j),j+(s.c-l),l⟩)
       (x^(i+j+l) * ((s.a.choose i*s.b.choose j*s.c.choose l : ℕ) : A)) := by
  have he (a b c : ℕ) (u : A) : monomial (addr ⟨a,b,c⟩) u =
      C u * (Z₀ ^ a * Z₁ ^ b * Z₂ ^ c) := by
    simp only [MvPolynomial.X_pow_eq_monomial,monomial_mul,C_mul_monomial,mul_one,addr]
  rw [he]
  simp only [Nat.cast_mul,map_mul,map_pow,C_eq_natCast,pow_add,mul_pow,one_pow]
  ring

theorem row_entry (x : A) (s h : Slot) :
    x^(s.b+2*s.c) * (row x s).coeff (addr h) = x^h.load * (entry s h : A) := by
  unfold row entry
  conv => lhs;rhs;arg 1;rw [mul_assoc]
  simp only [add_pow,sum_mul]
  simp only [mul_sum,coeff_sum,Nat.cast_sum]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => sum_congr rfl fun l hl => ?_
  rw [←mul_assoc,display,coeff_monomial]
  simp only [addr_inj.eq_iff]
  split
  next hh =>
    rw [←mul_assoc,←pow_add,←hh]
    have he : s.b+2*s.c+(i+j+l) = (Slot.mk (i+(s.b-j)) (j+(s.c-l)) l).load := by
      simp only [mem_range] at hj hl
      unfold Slot.load
      dsimp
      omega
    rw [he]
  simp

end Aster71.Spire
end
end UnitSpireMatrix

section UnitSpireWindow
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Spire
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Contact
open scoped Classical
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {j₀ z₀ : Slot}
local notation "WC" => MvPolynomial.C (σ:=Fin 3) (R:=Curve k)
local notation "Z₀" => MvPolynomial.X (R:=Curve k) (σ:=Fin 3) 0
local notation "Z₁" => MvPolynomial.X (R:=Curve k) (σ:=Fin 3) 1
local notation "Z₂" => MvPolynomial.X (R:=Curve k) (σ:=Fin 3) 2
local notation "Z" => Polynomial.X (R:=Polynomial k)

def pole (α : k) : Curve k := Polynomial.C (localX α)
def centre (α β : k) : Curve k :=
  Polynomial.C (Polynomial.C β) + pole α * Z

def splice (α : k) : Coord → Window (Curve k) :=
  ![WC Z * (WC (pole α) * Z₀ + 1), -(WC Z * (WC (pole α) * Z₁ + Z₀)),
    WC Z * (WC (pole α) * Z₂ + Z₁), -(WC Z * Z₂)]

def shifts (α β : k) : Coord → Window (Curve k) :=
  ![WC (centre α β),WC Z * (WC (pole α) * Z₀ + 1),WC (Z*2) * (WC (pole α) * Z₁ + Z₀),
    WC (Z*6) * (WC (pole α) * Z₂ + Z₁)]

theorem splice_at (α β : k) (F : Form k) :
    MvPolynomial.aeval (splice α) (tube α β F) = MvPolynomial.aeval (shifts α β) F := by
  suffices (MvPolynomial.aeval (splice α)).comp (tube α β) = MvPolynomial.aeval (shifts α β) by
    exact DFunLike.congr_fun this F
  apply MvPolynomial.algHom_ext
  intro i
  rw [AlgHom.comp_apply,tube_X,aeval_X]
  fin_cases i <;>
    simp [splice,shifts,lead,lineX,centre,pole,MvPolynomial.algebraMap_apply,
      Polynomial.algebraMap_apply,map_ofNat] <;> ring

def slide (α β : k) (f : Curve k) : Curve k := Polynomial.aeval (centre α β) f
def strand (α β : k) (F : Form k) (s : Slot) : Curve k :=
  slide α β (pencil F s) * (Z^s.size * 2^s.b * 6^s.c)

theorem aeval_slide (α β : k) (f : Curve k) :
    Polynomial.aeval (WC (centre α β)) f = WC (slide α β f) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    unfold slide at *
    rw [map_add,map_add,map_add,hf,hg]
  | monomial n a =>
    rw [slide,Polynomial.aeval_monomial,Polynomial.aeval_monomial,map_mul,map_pow]
    rfl

theorem shifts_expand (α β : k) (hu : Raw.index F ≤ u) :
    MvPolynomial.aeval (shifts α β) F =
      ∑ s ∈ bins u, WC (strand α β F s) * row (pole α) s := by
  rw [pencil_expand _ hu]
  refine sum_congr rfl fun s _ => ?_
  dsimp [shifts]
  rw [aeval_slide]
  unfold strand row Slot.size
  simp only [map_mul,map_pow,map_ofNat,pow_add,mul_pow]
  ring


def balance (α β : k) (F : Form k) (u : ℕ) (s : Slot) :=
  pole α^(u-s.load+s.size) * strand α β F s

theorem single_row (α β : k) (F : Form k) (h : Slot) (hs : j₀.load ≤ u) :
    pole α ^ u * (WC (strand α β F j₀) * row (pole α) j₀).coeff (addr h) =
    pole α ^ h.load * (balance α β F u j₀ * (entry j₀ h : Curve k)) := by
  rw [coeff_C_mul,balance]
  have he : u-j₀.load+j₀.size+(j₀.b+2*j₀.c)=u := by
    unfold Slot.load Slot.size at *
    omega
  calc
    _ = pole α^(u-j₀.load+j₀.size) * strand α β F j₀ *
          (pole α^(j₀.b+2*j₀.c)*(row (pole α) j₀).coeff (addr h)) := by
      conv => lhs;lhs;arg 2;rw [←he]
      rw [pow_add]
      ring
    _ = _ := by rw [row_entry];ring

theorem row_dvd (hu : Raw.index F ≤ u) (hf : lineX α ^ m ∣ tube α β F) (h : Slot) :
    pole α ^ (m+u) ∣ pole α ^ h.load *
      ∑ s ∈ bins u,balance α β F u s * (entry s h : Curve k) := by
  have hp := map_dvd (MvPolynomial.aeval (splice α)) hf
  rw [splice_at,lineX,map_pow,aeval_C] at hp
  change (WC (pole α)) ^ m ∣ MvPolynomial.aeval (shifts α β) F at hp
  rw [←map_pow,C_dvd_iff_dvd_coeff,shifts_expand α β hu] at hp
  have he := mul_dvd_mul (dvd_refl (pole α^u)) (hp (addr h))
  rw [←pow_add,Nat.add_comm u,coeff_sum,mul_sum] at he
  rw [mul_sum]
  convert he using 1
  exact sum_congr rfl fun s hs => (single_row α β F h (mem_bins.mp hs)).symm

def localCoeff (β : k) (f : Curve k) (i : ℕ) :=
  (Polynomial.taylor (Polynomial.C β) f).coeff i

theorem slide_coeff (α β : k) (f : Curve k) (i : ℕ) :
    (slide α β f).coeff i = localCoeff β f i * localX α^i := by
  rw [localCoeff,←Polynomial.comp_C_mul_X_coeff,Polynomial.taylor_apply,Polynomial.comp_assoc,
    Polynomial.add_comp,Polynomial.X_comp,Polynomial.C_comp,add_comm]
  rfl

def part (F : Form k) (β : k) (n : ℕ) (s : Slot) : Polynomial k :=
  if s.size ≤ n then
    localCoeff β (pencil F s) (n-s.size) * 2^s.b * 6^s.c
  else 0

def level (F : Form k) (α β : k) (u n : ℕ) (s : Slot) :=
  localX α^(u-s.load) * part F β n s

theorem balance_coeff (α β : k) (F : Form k) (u n : ℕ) (s : Slot) :
    (balance α β F u s).coeff n = localX α^n * level F α β u n s := by
  have he : balance α β F u s =
      Polynomial.C (localX α ^ (u-s.load+s.size)*2^s.b*6^s.c) *
        (slide α β (pencil F s)*Z^s.size) := by
    unfold balance strand pole
    simp only [map_mul,map_pow,map_ofNat]
    ring
  rw [he,Polynomial.coeff_C_mul,Polynomial.coeff_mul_X_pow',level,part]
  split
  next hs =>
    rw [slide_coeff,pow_add]
    have hn : localX α ^ s.size * localX α ^ (n-s.size) = localX α^n :=
      by rw [←pow_add,Nat.add_sub_of_le hs]
    linear_combination localX α^(u-s.load)*localCoeff β (pencil F s) (n-s.size)*2^s.b*6^s.c*hn
  simp

end Aster71.Spire
end
end UnitSpireWindow

section UnitSpireDual
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Spire
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Contact
open scoped Classical
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {j₀ z₀ : Slot}

def bill (F : Form k) (α β : k) (u n : ℕ) (h : Slot) :=
  ∑ s ∈ bins u,level F α β u n s * (entry s h : Polynomial k)

theorem level_dvd (hu : Raw.index F ≤ u) (hf : lineX α ^ m ∣ tube α β F)
    (h : Slot) (hi : h.load+n+i < m+u) :
    localX α ^ (i+1) ∣ bill F α β u n h := by
  have hd := row_dvd hu hf h
  rw [pole,←map_pow,←map_pow,Polynomial.C_dvd_iff_dvd_coeff] at hd
  specialize hd n
  rw [Polynomial.coeff_C_mul,Polynomial.finsetSum_coeff] at hd
  simp_rw [Polynomial.coeff_mul_natCast,balance_coeff,mul_assoc] at hd
  rw [←mul_sum,←mul_assoc,←pow_add] at hd
  have he := (pow_dvd_pow (localX α) (by omega : h.load+n+(i+1)≤m+u)).trans hd
  rw [pow_add _ (h.load+n) (i+1)] at he
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero α))).mp he

abbrev Test := List (Slot × ℤ)
def applyTo (s : Slot) : Test → ℤ
  | [] => 0
  | (x,v)::t => (entry s x : ℤ)*v+applyTo s t

def Narrow (u v i : ℕ) (y : Slot) (t : Test) :=
  (∀ p ∈ t, p.1.load ≤ v) ∧
  ∀ s ∈ bins u, u ≤ s.load+i → applyTo s t = if s=y then 1 else 0

instance (u v i : ℕ) (y : Slot) (t : Test) : Decidable (Narrow u v i y t) := by
  unfold Narrow
  infer_instance

theorem blended (hu : Raw.index F ≤ u) (hf : lineX α ^ m ∣ tube α β F)
    (t : Test) (ht : ∀ p ∈ t,p.1.load ≤ v) (hi : v+n+i < m+u) :
    localX α ^ (i+1) ∣ ∑ s ∈ bins u,level F α β u n s * (applyTo s t : Polynomial k) := by
  induction t with
  | nil => simp [applyTo]
  | cons p t ih =>
    obtain ⟨x,v₀⟩ := p
    have hl : x.load ≤ v := ht _ List.mem_cons_self
    have hb := level_dvd hu hf x (n:=n) (i:=i) (by omega)
    simp only [applyTo,Int.cast_add,Int.cast_mul,Int.cast_natCast,mul_add,←mul_assoc,
      sum_add_distrib,←sum_mul]
    exact dvd_add (dvd_mul_of_dvd_left hb _) (ih (fun _ hp => ht _ (List.mem_cons_of_mem _ hp)))

theorem extract (hu : Raw.index F ≤ u) (hf : lineX α ^ m ∣ tube α β F)
    {t : Test} (ht : Narrow u v i j₀ t) (hj : j₀.load=u) (hi : v+n+i < m+u) :
    localX α ^ (i+1) ∣ part F β n j₀ := by
  have hb := blended hu hf t ht.1 hi
  have hm : j₀ ∈ bins u := mem_bins.mpr hj.le
  let f := fun s => level F α β u n s * (applyTo s t : Polynomial k)
  change localX α ^ (i+1) ∣ ∑ s ∈ bins u,f s at hb
  rw [←add_sum_erase _ _ hm] at hb
  have hd : localX α ^ (i+1) ∣ ∑ s ∈ (bins u).erase j₀,f s := by
    refine Finset.dvd_sum fun s hs => ?_
    obtain ⟨hne,hs⟩ := mem_erase.mp hs
    by_cases hr : u ≤ s.load+i
    · simp [f,ht.2 _ hs hr,hne]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega : i+1≤u-s.load)) _) _
  have hx := (dvd_add_left hd).mp hb
  simpa only [f,ht.2 _ hm (by omega),if_true,level,hj,tsub_self,pow_zero,one_mul,
    Int.cast_one,mul_one] using hx


theorem picked_eq {s h : Slot} {i j l : ℕ} (h₁ : i≤s.a) (h₂ : j≤s.b) (h₃ : l≤s.c)
    (hu : s.load≤h.load) (he : Slot.mk (i+(s.b-j)) (j+(s.c-l)) l = h) :
    i=s.a ∧ j=s.b ∧ l=s.c ∧ h=s := by
  subst h
  simp only [Slot.load] at hu
  have ha : i=s.a := by omega
  have hb : j=s.b := by omega
  have hc : l=s.c := by omega
  simp [ha,hb,hc]

theorem entry_diag {s h : Slot} (hu : s.load≤h.load) :
    entry s h = if s=h then 1 else 0 := by
  unfold entry
  have hz (i) (hi : i ∈ range (s.a+1)) (j) (hj : j ∈ range (s.b+1))
      (l) (hl : l ∈ range (s.c+1)) :
      (if Slot.mk (i+(s.b-j)) (j+(s.c-l)) l=h then s.a.choose i*s.b.choose j*s.c.choose l else 0) =
      if i=s.a then if j=s.b then if l=s.c then if s=h then 1 else 0 else 0 else 0 else 0 := by
    simp only [mem_range] at hi hj hl
    split
    next he =>
      obtain ⟨rfl,rfl,rfl,rfl⟩ := picked_eq (by omega) (by omega) (by omega) hu he
      simp
    next he =>
      split_ifs <;> first | rfl | (subst_vars; simp at he)
  trans ∑ i ∈ range (s.a+1),∑ j ∈ range (s.b+1),∑ l ∈ range (s.c+1),
      if i=s.a then if j=s.b then if l=s.c then if s=h then 1 else 0 else 0 else 0 else 0
  · exact sum_congr rfl fun _ hi => sum_congr rfl fun _ hj => sum_congr rfl fun _ hl =>
      hz _ hi _ hj _ hl
  simp [←ite_sum_zero]

theorem diagonal (hj : j₀.load=u) (i : ℕ) : Narrow u u i j₀ [(j₀,1)] := by
  refine ⟨by simp [hj],fun s hs _ => ?_⟩
  have ht := entry_diag ((mem_bins.mp hs).trans hj.ge)
  simp [applyTo,ht,apply_ite]

end Aster71.Spire
end
end UnitSpireDual

section UnitSpireTests
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Spire
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Contact
open scoped Classical
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

theorem test600 : Narrow 6 4 0 ⟨0,0,2⟩ [⟨⟨0,2,0⟩,1⟩,⟨⟨2,0,0⟩,1⟩,⟨⟨0,0,0⟩,3⟩,⟨⟨1,0,0⟩,-3⟩,⟨⟨1,1,0⟩,-1⟩,⟨⟨0,1,0⟩,3⟩] := by decide +kernel
theorem test601 : Narrow 6 5 1 ⟨0,0,2⟩ [⟨⟨0,2,0⟩,-1⟩,⟨⟨2,0,0⟩,-1⟩,⟨⟨0,0,0⟩,-15⟩,⟨⟨1,0,0⟩,5⟩,⟨⟨1,1,0⟩,1⟩,⟨⟨0,1,0⟩,-5⟩,⟨⟨0,0,1⟩,5⟩,⟨⟨1,0,1⟩,-1⟩,⟨⟨0,1,1⟩,1⟩] := by decide +kernel
theorem test710 : Narrow 7 4 0 ⟨1,0,2⟩ [⟨⟨0,2,0⟩,1⟩,⟨⟨2,0,0⟩,1⟩,⟨⟨0,0,0⟩,7⟩,⟨⟨1,0,0⟩,-4⟩,⟨⟨1,1,0⟩,-1⟩,⟨⟨0,1,0⟩,4⟩] := by decide +kernel
theorem test711 : Narrow 7 5 1 ⟨1,0,2⟩ [⟨⟨0,2,0⟩,-4⟩,⟨⟨2,0,0⟩,-17⟩,⟨⟨0,0,0⟩,-42⟩,⟨⟨1,0,0⟩,27⟩,⟨⟨1,1,0⟩,9⟩,⟨⟨0,1,0⟩,-17⟩,⟨⟨0,0,1⟩,13⟩,⟨⟨0,1,1⟩,2⟩,⟨⟨1,0,1⟩,-6⟩,⟨⟨3,1,0⟩,1⟩,⟨⟨3,0,0⟩,9⟩,⟨⟨4,0,0⟩,-3⟩,⟨⟨1,2,0⟩,1⟩,⟨⟨2,1,0⟩,-4⟩,⟨⟨2,0,1⟩,2⟩] := by decide +kernel
theorem test712 : Narrow 7 6 2 ⟨1,0,2⟩ [⟨⟨0,2,0⟩,3⟩,⟨⟨2,0,0⟩,10⟩,⟨⟨0,0,0⟩,21⟩,⟨⟨1,0,0⟩,-15⟩,⟨⟨1,1,0⟩,-6⟩,⟨⟨0,1,0⟩,10⟩,⟨⟨0,0,1⟩,-10⟩,⟨⟨0,1,1⟩,-3⟩,⟨⟨1,0,1⟩,6⟩,⟨⟨3,1,0⟩,-1⟩,⟨⟨3,0,0⟩,-6⟩,⟨⟨4,0,0⟩,3⟩,⟨⟨1,2,0⟩,-1⟩,⟨⟨2,1,0⟩,3⟩,⟨⟨5,0,0⟩,-1⟩,⟨⟨0,0,2⟩,3⟩,⟨⟨2,0,1⟩,-3⟩,⟨⟨3,0,1⟩,1⟩,⟨⟨1,1,1⟩,1⟩] := by decide +kernel
theorem test700 : Narrow 7 4 0 ⟨0,2,1⟩ [⟨⟨2,1,0⟩,1⟩,⟨⟨1,0,0⟩,-7⟩,⟨⟨0,0,0⟩,7⟩,⟨⟨0,1,0⟩,2⟩,⟨⟨2,0,0⟩,7⟩,⟨⟨1,1,0⟩,-2⟩,⟨⟨3,0,0⟩,-3⟩] := by decide +kernel
theorem test701 : Narrow 7 5 1 ⟨0,2,1⟩ [⟨⟨2,1,0⟩,2⟩,⟨⟨1,0,0⟩,12⟩,⟨⟨0,0,0⟩,-42⟩,⟨⟨0,1,0⟩,-12⟩,⟨⟨2,0,0⟩,3⟩,⟨⟨1,1,0⟩,1⟩,⟨⟨3,0,0⟩,-6⟩,⟨⟨0,0,1⟩,10⟩,⟨⟨1,0,1⟩,-1⟩,⟨⟨0,1,1⟩,1⟩,⟨⟨0,2,0⟩,-2⟩,⟨⟨2,0,1⟩,-1⟩,⟨⟨3,1,0⟩,-1⟩,⟨⟨4,0,0⟩,3⟩] := by decide +kernel
theorem test702 : Narrow 7 6 2 ⟨0,2,1⟩ [⟨⟨0,0,0⟩,14⟩,⟨⟨0,1,0⟩,5⟩,⟨⟨2,0,0⟩,-5⟩,⟨⟨1,1,0⟩,1⟩,⟨⟨0,0,1⟩,-5⟩,⟨⟨1,0,1⟩,-1⟩,⟨⟨0,1,1⟩,-2⟩,⟨⟨0,2,0⟩,2⟩,⟨⟨2,0,1⟩,2⟩,⟨⟨5,0,0⟩,1⟩,⟨⟨0,0,2⟩,2⟩,⟨⟨0,3,0⟩,1⟩,⟨⟨3,0,0⟩,5⟩,⟨⟨2,1,0⟩,-2⟩,⟨⟨3,1,0⟩,1⟩,⟨⟨4,0,0⟩,-3⟩,⟨⟨3,0,1⟩,-1⟩] := by decide +kernel

theorem test6300 : Narrow 6 3 0 ⟨0,3,0⟩ [⟨⟨3,0,0⟩,1⟩,⟨⟨0,0,0⟩,-2⟩,⟨⟨1,0,0⟩,2⟩,⟨⟨2,0,0⟩,-2⟩] := by decide +kernel
theorem test6301 : Narrow 6 4 1 ⟨0,3,0⟩ [⟨⟨3,0,0⟩,1⟩,⟨⟨0,0,0⟩,10⟩,⟨⟨2,0,0⟩,1⟩,⟨⟨0,0,1⟩,-3⟩,⟨⟨0,1,0⟩,3⟩,⟨⟨1,0,1⟩,1⟩,⟨⟨1,0,0⟩,-5⟩,⟨⟨1,1,0⟩,-1⟩,⟨⟨4,0,0⟩,-1⟩] := by decide +kernel
theorem test6302 : Narrow 6 5 2 ⟨0,3,0⟩ [⟨⟨3,0,0⟩,-5⟩,⟨⟨0,0,0⟩,10⟩,⟨⟨2,0,0⟩,8⟩,⟨⟨0,0,1⟩,-5⟩,⟨⟨0,1,0⟩,6⟩,⟨⟨1,0,1⟩,4⟩,⟨⟨1,0,0⟩,-10⟩,⟨⟨1,1,0⟩,-5⟩,⟨⟨1,2,0⟩,-1⟩,⟨⟨2,1,0⟩,3⟩,⟨⟨0,1,1⟩,-1⟩,⟨⟨0,2,0⟩,2⟩,⟨⟨3,1,0⟩,-1⟩,⟨⟨4,0,0⟩,2⟩,⟨⟨2,0,1⟩,-2⟩] := by decide +kernel

end Aster71.Spire
end
end UnitSpireTests

section UnitSpirePeak
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Spire
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Contact
open scoped Classical
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {j₀ z₀ : Slot}

def Peak (j₀ : Slot) : Prop :=
  j₀ = ⟨0,0,2⟩ ∨ j₀ = ⟨1,0,2⟩ ∨ j₀ = ⟨0,2,1⟩ ∨ j₀ = ⟨0,3,0⟩

theorem Peak.inverse (hp : Peak j₀) (i : ℕ) :
    ∃ t, Narrow j₀.load (j₀.load-j₀.size+i) i j₀ t := by
  by_cases hi : j₀.size ≤ i
  · have hl : j₀.size ≤ j₀.load := by unfold Slot.size Slot.load;omega
    obtain ⟨hu,hv⟩ := diagonal (rfl : j₀.load=j₀.load) i
    exact ⟨_,fun p hp => (hu p hp).trans (by omega),hv⟩
  rcases hp with rfl|rfl|rfl|rfl
  · change ¬2 ≤ i at hi
    interval_cases i
    · exact ⟨_,test600⟩
    · exact ⟨_,test601⟩
  · change ¬3 ≤ i at hi
    interval_cases i
    · exact ⟨_,test710⟩
    · exact ⟨_,test711⟩
    · exact ⟨_,test712⟩
  · change ¬3 ≤ i at hi
    interval_cases i
    · exact ⟨_,test700⟩
    · exact ⟨_,test701⟩
    · exact ⟨_,test702⟩
  · change ¬3 ≤ i at hi
    interval_cases i
    · exact ⟨_,test6300⟩
    · exact ⟨_,test6301⟩
    · exact ⟨_,test6302⟩

variable [CharP k 2130706433]

theorem remove_units (j₀ : Slot) (he : localX α^i ∣ part F β (j+j₀.size) j₀) :
    localX α ^ i ∣ localCoeff β (pencil F j₀) j := by
  have two : (2:k) ≠ 0 := by
    rw [←Nat.cast_ofNat];exact mt (CharP.cast_eq_zero_iff k 2130706433 2).mp (by decide)
  have six : (6:k) ≠ 0 := by
    rw [←Nat.cast_ofNat];exact mt (CharP.cast_eq_zero_iff k 2130706433 6).mp (by decide)
  have hu : IsUnit (2 : Polynomial k) := by
    simpa only [map_ofNat] using Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr two)
  have hv : IsUnit (6 : Polynomial k) := by
    simpa only [map_ofNat] using Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr six)
  rwa [part,if_pos (by omega),Nat.add_sub_cancel_right,(hv.pow _).dvd_mul_right,
    (hu.pow _).dvd_mul_right] at he

theorem plain (hu : Raw.index F ≤ j₀.load) (hf : lineX α ^ m ∣ tube α β F)
    (j : ℕ) : localX α ^ (m-j₀.size-j) ∣ localCoeff β (pencil F j₀) j := by
  cases hi : m-j₀.size-j with
  | zero => rw [pow_zero];exact one_dvd _
  | succ i =>
    exact remove_units j₀ (extract hu hf (diagonal rfl i) rfl (by omega))

theorem steep (hu : Raw.index F ≤ j₀.load) (hf : lineX α ^ m ∣ tube α β F)
    (hp : Peak j₀) (j : ℕ) :
    localX α ^ ((m+1-j)/2) ∣ localCoeff β (pencil F j₀) j := by
  cases hi : (m+1-j)/2 with
  | zero => rw [pow_zero];exact one_dvd _
  | succ i =>
    have hl : j₀.size ≤ j₀.load := by unfold Slot.size Slot.load;omega
    obtain ⟨t,ht⟩ := hp.inverse i
    exact remove_units j₀ (extract hu hf ht rfl (by omega))

end Aster71.Spire
end
end UnitSpirePeak

section UnitSpireHeight
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Spire
open Polynomial Polynomial.Bivariate Finset
open Contact
open scoped Classical

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Curve k} {α β : k}
local notation "XX" => Polynomial.X (R:=k)
local notation "ZZ" => Polynomial.X (R:=Polynomial k)

theorem swap_coeff (F : Curve k) (i j : ℕ) :
    ((Bivariate.swap F).coeff i).coeff j = (F.coeff j).coeff i := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add,coeff_add,hp,hq]
  | monomial n p =>
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add,coeff_add,hp,hq]
    | monomial m a =>
      rw [swap_monomial_monomial]
      simp only [coeff_monomial,Finsupp.single_apply]
      split_ifs <;> simp_all [coeff_monomial,Finsupp.single_apply]

def frame (x : Polynomial k) (F : Curve k) := Bivariate.swap (F.comp (C x * ZZ))

theorem frame_coeff (x : Polynomial k) (F : Curve k) (i j : ℕ) :
    ((frame x F).coeff i).coeff j = (F.coeff j * x^j).coeff i := by
  rw [frame,swap_coeff,comp_C_mul_X_coeff]

theorem frame_mul (x : Polynomial k) (F G : Curve k) :
    frame x (F*G) = frame x F * frame x G := by
  rw [frame,mul_comp,map_mul]
  rfl

theorem frame_ne {x : Polynomial k} (hx : x≠0) (hn : F≠0) : frame x F ≠ 0 := by
  intro he
  apply hn
  apply Polynomial.ext
  intro j
  rw [coeff_zero,←mul_left_inj' (pow_ne_zero j hx),zero_mul]
  ext i
  rw [←frame_coeff,he,coeff_zero,coeff_zero,coeff_zero]

def ridge (d : ℕ) (F : Curve k) := (frame (XX^d) F).natDegree

theorem ridge_mul (d : ℕ) (hf : F≠0) (hg : G≠0) :
    ridge d (F*G) = ridge d F + ridge d G := by
  unfold ridge
  rw [frame_mul,natDegree_mul (frame_ne (pow_ne_zero _ X_ne_zero) hf)
    (frame_ne (pow_ne_zero _ X_ne_zero) hg)]

theorem ridge_iff :
    ridge d F ≤ n ↔ ∀ i,F.coeff i ≠ 0 → (F.coeff i).natDegree + d*i ≤ n := by
  have hh (i : ℕ) (h : F.coeff i≠0) :
      (F.coeff i*(XX^d)^i).natDegree=(F.coeff i).natDegree+d*i := by
    rw [←pow_mul,natDegree_mul h (pow_ne_zero _ X_ne_zero),natDegree_X_pow]
  rw [ridge,natDegree_le_iff_coeff_eq_zero]
  constructor
  · intro hn i hi
    rw [←hh i hi,natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [←frame_coeff,hn _ hj,coeff_zero]
  intro hn j hj
  ext i
  rw [frame_coeff,coeff_zero]
  by_cases hi : F.coeff i=0
  · rw [hi,zero_mul,coeff_zero]
  exact natDegree_le_iff_coeff_eq_zero.mp ((hh i hi).le.trans (hn i hi)) _ hj

theorem ridge_bound (d : ℕ) (hf : F≠0) : d*F.natDegree ≤ ridge d F :=
  (Nat.le_add_left _ _).trans ((ridge_iff (F:=F) (d:=d)).mp le_rfl F.natDegree (leadingCoeff_ne_zero.mpr hf))

theorem ridge_pencil (F : Form k) (d : ℕ) (j₀ : Slot) (hf : pencil F j₀ ≠ 0) :
    ridge d (pencil F j₀) + d*j₀.size ≤ Raw.altitude d F := by
  have h (i : ℕ) (hi : (pencil F j₀).coeff i ≠ 0) :=
    pencil_height F j₀ d (Polynomial.mem_support_iff.mpr hi)
  have he := h _ (show (pencil F j₀).coeff (pencil F j₀).natDegree ≠ 0 from
    leadingCoeff_ne_zero.mpr hf)
  rw [mul_add] at he
  have hl : ridge d (pencil F j₀) ≤ Raw.altitude d F - d*j₀.size := by
    refine ridge_iff.mpr fun i hi => ?_
    have ht := h i hi
    rw [mul_add] at ht
    omega
  omega

end Aster71.Spire
end
end UnitSpireHeight

section UnitSpireOrder
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Spire
open Polynomial Polynomial.Bivariate Finset
open Contact
open scoped Classical

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Curve k} {α β : k}
local notation "XX" => Polynomial.X (R:=k)
local notation "ZZ" => Polynomial.X (R:=Polynomial k)

def bend (w : ℕ) (α β : k) (F : Curve k) : Curve k :=
  frame XX ((Polynomial.taylor (C β) F).map
    (((Polynomial.expand k w).comp (Polynomial.taylorEquiv α).toAlgHom).toRingHom))

theorem bend_coeff (w : ℕ) (α β : k) (F : Curve k) (i j : ℕ) :
    ((bend w α β F).coeff i).coeff j =
    (Polynomial.expand k w (Polynomial.taylor α (localCoeff β F j)) * XX^j).coeff i := by
  rw [bend,frame_coeff,coeff_map]
  rfl

theorem bend_mul (w : ℕ) (α β : k) (F G : Curve k) :
    bend w α β (F*G) = bend w α β F * bend w α β G := by
  unfold bend
  rw [taylor_mul,Polynomial.map_mul,frame_mul]

theorem bend_ne (hw : 0<w) (α β : k) (hf : F ≠ 0) : bend w α β F ≠ 0 := by
  intro he
  apply hf
  apply Polynomial.taylor_injective (C β)
  rw [map_zero]
  apply Polynomial.ext
  intro j
  rw [coeff_zero]
  apply Polynomial.taylor_injective α
  rw [map_zero]
  ext i
  have hc := bend_coeff w α β F (i*w+j) j
  rw [he,coeff_zero,coeff_zero,coeff_mul_X_pow,coeff_expand_mul hw] at hc
  exact hc.symm

def pitch (w : ℕ) (α β : k) (F : Curve k) := Polynomial.rootMultiplicity 0 (bend w α β F)

theorem pitch_mul (hw : 0<w) (α β : k) (hf : F≠0) (hg : G≠0) :
    pitch w α β (F*G) = pitch w α β F + pitch w α β G := by
  unfold pitch
  rw [bend_mul,rootMultiplicity_mul (mul_ne_zero (bend_ne hw α β hf) (bend_ne hw α β hg))]

theorem pitch_iff (hw : 0<w) (hf : F ≠ 0) :
    n ≤ pitch w α β F ↔
      ∀ i j : ℕ, i*w+j<n → (Polynomial.taylor α (localCoeff β F j)).coeff i = 0 := by
  rw [pitch,le_rootMultiplicity_iff (bend_ne hw α β hf),map_zero,sub_zero,
    Polynomial.X_pow_dvd_iff]
  constructor
  · intro hn i j hij
    have hc := bend_coeff w α β F (i*w+j) j
    rw [hn _ hij,coeff_zero,coeff_mul_X_pow,coeff_expand_mul hw] at hc
    exact hc.symm
  intro hn i hi
  ext j
  rw [bend_coeff,coeff_zero,coeff_mul_X_pow']
  split
  next hj =>
    rw [coeff_expand hw]
    split
    next hd =>
      have he := Nat.div_mul_cancel hd
      exact hn _ _ (by omega)
    rfl
  rfl

theorem pitch_le (hw : 0<w) (hf : F ≠ 0) {i j : ℕ}
    (h : (Polynomial.taylor α (localCoeff β F j)).coeff i ≠ 0) :
    pitch w α β F ≤ i*w+j :=
  le_of_not_gt fun hlt => h ((pitch_iff hw hf).mp le_rfl _ _ hlt)

theorem pitch_dvd (hw : 0<w) (hf : F≠0) (hp : n ≤ pitch w α β F)
    (hj : (∀ i<m, i*w+j<n)) :
    localX α ^ m ∣ localCoeff β F j := by
  rw [localX,X_sub_C_pow_dvd_iff,←taylor_apply,X_pow_dvd_iff]
  exact fun i hi => (pitch_iff hw hf).mp hp i j (hj i hi)

theorem pitch_compare (hf : F ≠ 0) (α β : k) :
    pitch 1 α β F ≤ pitch 2 α β F ∧ pitch 2 α β F ≤ 2*pitch 1 α β F := by
  constructor
  · exact (pitch_iff (by decide : 0<2) hf).mpr fun i j h =>
      (pitch_iff (by decide : 0<1) hf).mp le_rfl i j (by omega)
  by_contra! h
  have ht : pitch 1 α β F + 1 ≤ pitch 1 α β F := by
    refine (pitch_iff (by decide) hf).mpr fun i j hij => ?_
    exact (pitch_iff (by decide : 0<2) hf).mp le_rfl i j (by omega)
  omega


theorem peak_valuations [CharP k 2130706433] {F : Form k} {j₀ : Slot}
    (hu : Raw.index F ≤ j₀.load) (hf : lineX α ^ m ∣ tube α β F)
    (hp : Peak j₀) (hn : pencil F j₀ ≠ 0) :
    m ≤ pitch 1 α β (pencil F j₀) + j₀.size ∧ m ≤ pitch 2 α β (pencil F j₀) := by
  constructor
  · rw [←Nat.sub_le_iff_le_add]
    refine (pitch_iff (by decide) hn).mpr fun i j h => ?_
    have he := plain hu hf j
    rw [localX,X_sub_C_pow_dvd_iff,←taylor_apply,X_pow_dvd_iff] at he
    exact he i (by omega)
  refine (pitch_iff (by decide) hn).mpr fun i j h => ?_
  have he := steep hu hf hp j
  rw [localX,X_sub_C_pow_dvd_iff,←taylor_apply,X_pow_dvd_iff] at he
  exact he i (by omega)


theorem pitch_top (hf : F ≠ 0) (hF : F.IsPrimitive) (α β : k) :
    pitch 2 α β F ≤ F.natDegree := by
  by_contra! h
  have he : C (localX α) ∣ Polynomial.taylor (C β) F := by
    refine (Polynomial.C_dvd_iff_dvd_coeff ..).mpr fun j => ?_
    by_cases hj : F.natDegree < j
    · rw [coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_taylor])]
      exact dvd_zero _
    simpa only [pow_one,localCoeff] using
      pitch_dvd (by decide : 0<2) hf h (j:=j) (m:=1) (fun i hi => by omega)
  obtain ⟨G,hg⟩ := he
  have hs := congrArg (Polynomial.taylor (-(C β))) hg
  rw [taylor_taylor,neg_add_cancel,taylor_zero,taylor_mul,taylor_C] at hs
  have ht := isPrimitive_iff_isUnit_of_C_dvd.mp hF (localX α) ⟨_,hs⟩
  exact not_isUnit_X_sub_C α ht

end Aster71.Spire
end
end UnitSpireOrder

section UnitSpireRamp
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Spire
open Polynomial Polynomial.Bivariate Finset
open Contact
open scoped Classical

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Curve k} {α β : k}
local notation "XX" => Polynomial.X (R:=k)
local notation "ZZ" => Polynomial.X (R:=Polynomial k)

def slope (p q i : ℕ) := (p-i)+(q-i)

theorem slope_add (a b c d i j : ℕ) :
    slope (a+c) (b+d) (i+j) ≤ slope a b i + slope c d j := by
  unfold slope
  omega

theorem ramp_sum (hp : p ≤ n) : (∑ i : Fin n,(p-i.val))*2 = p*(p+1) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => p-i) n]
  rw [←sum_subset (range_mono hp) (by
    intro i _ hi
    simp only [mem_range] at hi
    exact Nat.sub_eq_zero_of_le (by omega))]
  have he : (∑ i ∈ range p,(p-i)) + (∑ i ∈ range p,i) = p*p := by
    rw [←sum_add_distrib]
    calc
      _ = ∑ _ ∈ range p,p := sum_congr rfl fun i hi =>
        Nat.sub_add_cancel (mem_range.mp hi).le
      _ = _ := by simp
  cases p with
  | zero => simp
  | succ p =>
    have h := sum_range_id_mul_two (p+1)
    rw [Nat.add_sub_cancel] at h
    nlinarith only [he,h]

theorem slope_sum (hp : p ≤ n) (hq : q ≤ n) :
    (∑ i : Fin n,slope p q i.val)*2 = p*(p+1)+q*(q+1) := by
  unfold slope
  rw [sum_add_distrib,add_mul,ramp_sum hp,ramp_sum hq]

def offsets (a b c d m n : ℕ) (j : Fin (m+n)) : ℕ :=
  Fin.addCases (fun t : Fin m => slope a b t.val) (fun t : Fin n => slope c d t.val) j

theorem slope_gap (ha : a ≤ m) (hb : b ≤ m) (hc : c ≤ n) (hd : d ≤ n) :
    (∑ i : Fin (m+n),slope (a+c) (b+d) i.val) =
      (∑ j,offsets a b c d m n j) + (a*c + b*d) := by
  conv => rhs;lhs;rw [Fin.sum_univ_add]
  simp only [offsets,Fin.addCases_left,Fin.addCases_right]
  have h := slope_sum (Nat.add_le_add ha hc) (Nat.add_le_add hb hd)
  nlinarith only [h,slope_sum ha hb,slope_sum hc hd]

def Roof (α : k) (F : Curve k) (p q : ℕ) :=
  ∀ i,localX α ^ ((slope p q i + 1)/2) ∣ F.coeff i

theorem roof_site (hf : F ≠ 0) (α β : k) : Roof α (Polynomial.taylor (C β) F)
    (pitch 2 α β F) (2*pitch 1 α β F - pitch 2 α β F) := by
  intro i
  have hh := pitch_compare hf α β
  by_cases hi : i ≤ 2*pitch 1 α β F - pitch 2 α β F
  · exact pitch_dvd (by decide : 0<1) hf le_rfl (fun j hj => by unfold slope at hj;omega)
  exact pitch_dvd (by decide : 0<2) hf le_rfl (fun j hj => by unfold slope at hj;omega)

theorem roof_deriv (hf : Roof α F p q) : Roof α (derivative F) (p-1) (q-1) := by
  intro i
  rw [coeff_derivative]
  have he : slope (p-1) (q-1) i = slope p q (i+1) := by unfold slope;omega
  rw [he]
  exact dvd_mul_of_dvd_left (hf _) _

theorem roof_column (hf : Roof α F a b) (hi : j ≤ i) (c d : ℕ) :
    localX α ^ ((slope (a+c) (b+d) i - slope c d j + 1)/2) ∣ F.coeff (i-j) := by
  have h := slope_add a b c d (i-j) j
  rw [Nat.sub_add_cancel hi] at h
  exact (pow_dvd_pow _ (by omega : (slope (a+c) (b+d) i - slope c d j + 1)/2 ≤
    (slope a b (i-j) + 1)/2)).trans (hf _)

theorem roof_entry (hf : Roof α F a b) (hg : Roof α G c d) (i j : Fin (m+n)) :
    localX α ^ ((slope (a+c) (b+d) i.val - offsets a b c d m n j + 1)/2) ∣
      sylvester F G m n i j := by
  rw [sylvester,Matrix.of_apply]
  unfold offsets
  induction j using Fin.addCases with
  | left j =>
    rw [Fin.addCases_left,Fin.addCases_left]
    split
    next hj => rw [Nat.add_comm a c,Nat.add_comm b d];exact roof_column hg hj.1 _ _
    exact dvd_zero _
  | right j =>
    rw [Fin.addCases_right,Fin.addCases_right]
    split
    next hj => exact roof_column hf hj.1 _ _
    exact dvd_zero _

end Aster71.Spire
end
end UnitSpireRamp

section UnitSpirePrice
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Spire
open Polynomial Polynomial.Bivariate Finset
open Contact
open scoped Classical

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Curve k} {α β : k}
local notation "XX" => Polynomial.X (R:=k)
local notation "ZZ" => Polynomial.X (R:=Polynomial k)

theorem power_product {ι : Type} (s : Finset ι) (x : Polynomial k)
    (w : ι → ℕ) (u : ι → Polynomial k) (h : ∀ i,x^(w i) ∣ u i) :
    x^(∑ i ∈ s,w i) ∣ ∏ i ∈ s,u i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [prod_insert hi,sum_insert hi,pow_add];exact mul_dvd_mul (h i) ih

theorem roof_price (hf : Roof α F a b) (hg : Roof α G c d)
    (ha : a ≤ m) (hb : b ≤ m) (hc : c ≤ n) (hd : d ≤ n) :
    localX α ^ ((a*c + b*d + 1)/2) ∣ resultant F G m n := by
  rw [resultant,Matrix.det_apply]
  refine Finset.dvd_sum fun σ _ => ?_
  rw [Units.smul_def,zsmul_eq_mul]
  let I := Fin (m+n)
  let r := fun j : I => slope (a+c) (b+d) (σ j).val
  let l := offsets a b c d m n
  let w := fun j : I => (r j - l j + 1)/2
  have hh : ∑ j,w j * 2 + ∑ j,l j ≥ ∑ j,r j := by
    rw [←sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    unfold w
    omega
  have he : ∑ j,r j = (∑ j,l j) + (a*c + b*d) := by
    exact (Equiv.sum_comp σ (fun j => slope (a+c) (b+d) j.val)).trans (slope_gap ha hb hc hd)
  rw [←Finset.sum_mul,he] at hh
  refine dvd_mul_of_dvd_right ((pow_dvd_pow _ (by omega : (a*c+b*d+1)/2 ≤ ∑ j,w j)).trans ?_) _
  exact power_product _ _ _ _ (fun j => roof_entry hf hg (σ j) j)

def budget (d a b m n : ℕ) (j : Fin (m+n)) : ℕ :=
  Fin.addCases (fun t : Fin m => b+d*t.val) (fun t : Fin n => a+d*t.val) j

theorem budget_entry (hf : ridge d F≤a) (hg : ridge d G≤b) (i j : Fin (m+n))
    (hne : sylvester F G m n i j ≠ 0) :
    (sylvester F G m n i j).natDegree + d*i.val ≤ budget d a b m n j := by
  rw [sylvester,Matrix.of_apply] at hne ⊢
  unfold budget
  induction j using Fin.addCases with
  | left j =>
    rw [Fin.addCases_left] at hne
    rw [Fin.addCases_left,Fin.addCases_left]
    split at hne
    next hj =>
      rw [if_pos hj]
      have h := ridge_iff.mp hg _ hne
      conv => lhs;rhs;arg 2;rw [←Nat.sub_add_cancel hj.1]
      rw [mul_add,←add_assoc]
      exact Nat.add_le_add_right h _
    contradiction
  | right j =>
    rw [Fin.addCases_right] at hne
    rw [Fin.addCases_right,Fin.addCases_right]
    split at hne
    next hj =>
      rw [if_pos hj]
      have h := ridge_iff.mp hf _ hne
      conv => lhs;rhs;arg 2;rw [←Nat.sub_add_cancel hj.1]
      rw [mul_add,←add_assoc]
      exact Nat.add_le_add_right h _
    contradiction

theorem row_numbers (m : ℕ) : (∑ i : Fin m,i.val)*2 + m = m*m := by
  rw [Fin.sum_univ_eq_sum_range (fun i => i) m,sum_range_id_mul_two]
  cases m with
  | zero => rfl
  | succ m => rw [Nat.add_sub_cancel];ring

theorem budget_total (d a b m n : ℕ) :
    (∑ j,budget d a b m n j) + d*m*n = (∑ i : Fin (m+n),d*i.val) + (m*b+n*a) := by
  conv => lhs;lhs;rw [Fin.sum_univ_add]
  simp only [budget,Fin.addCases_left,Fin.addCases_right,sum_add_distrib,sum_const,
    card_univ,Fintype.card_fin,smul_eq_mul,←mul_sum]
  have h : (∑ i : Fin m,i.val) + (∑ i : Fin n,i.val) + m*n = ∑ i : Fin (m+n),i.val := by
    nlinarith only [row_numbers m,row_numbers n,row_numbers (m+n)]
  rw [←h]
  ring

theorem degree_price (hf : ridge d F≤a) (hg : ridge d G≤b) (h : resultant F G m n ≠ 0) :
    (resultant F G m n).natDegree + d*m*n ≤ m*b+n*a := by
  have hl : d*m*n ≤ m*b+n*a := by
    have := @budget_total d a b m n
    by_contra! hlt
    rw [resultant,Matrix.det_apply] at h
    apply h
    refine sum_eq_zero fun σ _ => ?_
    suffices ∏ i,sylvester F G m n (σ i) i = 0 by rw [this,smul_zero]
    by_contra hn
    have hi := sum_le_sum (s:=univ) (fun i hi =>
      budget_entry hf hg (σ i) i (prod_ne_zero_iff.mp hn i hi))
    have he := Equiv.sum_comp σ (fun i => d*i.val)
    rw [sum_add_distrib] at hi
    omega
  suffices (resultant F G m n).natDegree ≤ m*b+n*a - d*m*n by omega
  rw [resultant,Matrix.det_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => (natDegree_smul_le _ _).trans ?_
  by_cases hn : ∏ i,sylvester F G m n (σ i) i = 0
  · rw [hn,natDegree_zero];exact Nat.zero_le _
  refine (natDegree_prod_le ..).trans ?_
  have hi := sum_le_sum (s:=univ) (fun i hi =>
    budget_entry hf hg (σ i) i (prod_ne_zero_iff.mp hn i hi))
  have he := Equiv.sum_comp σ (fun i => d*i.val)
  rw [sum_add_distrib] at hi
  have := budget_total d a b m n
  omega

end Aster71.Spire
end
end UnitSpirePrice

section UnitThirdDual
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Spire
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Contact
open scoped Classical
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {j₀ z₀ : Slot}


def Ceiling (F : Form k) (u w : ℕ) :=
  ∀ s : Slot,s.load=u → pencil F s ≠ 0 → w ≤ s.size

def Near (u w v i : ℕ) (y : Slot) (t : Test) :=
  (∀ p ∈ t, p.1.load ≤ v) ∧
  (0 < applyTo y t ∧ applyTo y t < 2130706433) ∧
  ∀ s ∈ bins u, u ≤ s.load+i → (s.load=u → w≤s.size) →
    applyTo s t = if s=y then applyTo y t else 0

instance (u w v i : ℕ) (y : Slot) (t : Test) : Decidable (Near u w v i y t) := by
  unfold Near
  infer_instance

theorem extractNear [CharP k 2130706433] (htop : Ceiling F u w) (hu : Raw.index F ≤ u) (hf : lineX α ^ m ∣ tube α β F)
    {t : Test} (ht : Near u w v i j₀ t) (hj : j₀.load=u) (hw : j₀.size=w) (hi : v+n+i < m+u) :
    localX α ^ (i+1) ∣ part F β n j₀ := by
  have hb := blended hu hf t ht.1 hi
  have hm : j₀ ∈ bins u := mem_bins.mpr hj.le
  let f := fun s => level F α β u n s * (applyTo s t : Polynomial k)
  change localX α ^ (i+1) ∣ ∑ s ∈ bins u,f s at hb
  rw [←add_sum_erase _ _ hm] at hb
  have hd : localX α ^ (i+1) ∣ ∑ s ∈ (bins u).erase j₀,f s := by
    refine Finset.dvd_sum fun s hs => ?_
    obtain ⟨hne,hs⟩ := mem_erase.mp hs
    by_cases hr : u ≤ s.load+i
    · by_cases hp : pencil F s=0
      · simp [f,level,part,hp,localCoeff]
      simp [f,ht.2.2 _ hs hr (fun h => htop s h hp),hne]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega : i+1≤u-s.load)) _) _
  have hx := (dvd_add_left hd).mp hb
  have hx₀ := ht.2.1
  have hc : IsUnit ((applyTo j₀ t : ℤ) : Polynomial k) := by
    obtain ⟨c,hc⟩ : ∃ c : ℕ,applyTo j₀ t = (c:ℤ) := ⟨(applyTo j₀ t).toNat,by omega⟩
    rw [hc,Int.cast_natCast,←Polynomial.C_eq_natCast]
    exact (isUnit_iff_ne_zero.mpr (mt (CharP.cast_eq_zero_iff k 2130706433 c).mp
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)))).map Polynomial.C
  simpa only [f,level,hj,tsub_self,pow_zero,one_mul,hc.dvd_mul_right] using hx

def adjTwo (w : ℕ) := if w≤3 then 0 else max 1 (w-4)
def adjThree (w : ℕ) := if w≤5 then 0 else 1

def reach (u w i : ℕ) := u-w+i+min (adjTwo w) (i+adjThree w)
def Broad (s : Slot) := ∀ i<s.size, ∃ t,
  Near s.load s.size (reach s.load s.size i) i s t

theorem Broad.inverse (hp : Broad j₀) (i : ℕ) :
    ∃ t, Near j₀.load j₀.size (reach j₀.load j₀.size i) i j₀ t := by
  by_cases hi : j₀.size ≤ i
  · have hl : j₀.size ≤ j₀.load := by unfold Slot.size Slot.load;omega
    obtain ⟨hu,hv⟩ := diagonal (rfl : j₀.load=j₀.load) i
    exact ⟨_,fun p hp => (hu p hp).trans (by unfold reach;omega),by rw [hv j₀ (mem_bins.mpr le_rfl) (by omega),if_pos rfl];decide,
      fun s hs he _ => by rw [hv s hs he,hv j₀ (mem_bins.mpr le_rfl) (by omega),if_pos rfl]⟩
  exact hp i (by omega)

theorem Peak.broad (hp : Peak j₀) : Broad j₀ := by
  intro i _
  obtain ⟨t,hu,hv⟩ := hp.inverse i
  exact ⟨t,fun p hp => (hu p hp).trans (by unfold reach;omega),by rw [hv j₀ (mem_bins.mpr le_rfl) (by omega),if_pos rfl];decide,
    fun s hs he _ => by rw [hv s hs he,hv j₀ (mem_bins.mpr le_rfl) (by omega),if_pos rfl]⟩

theorem high [CharP k 2130706433] (hc : Ceiling F j₀.load j₀.size)
    (hu : Raw.index F ≤ j₀.load) (hf : lineX α ^ m ∣ tube α β F)
    (hb : Broad j₀) (j i : ℕ)
    (hi : 2*i+j+adjTwo j₀.size < m ∨ 3*i+j+adjThree j₀.size < m) :
    localX α ^ (i+1) ∣ localCoeff β (pencil F j₀) j := by
  have hl : j₀.size ≤ j₀.load := by unfold Slot.size Slot.load;omega
  obtain ⟨t,ht⟩ := hb.inverse i
  exact remove_units j₀ (extractNear hc hu hf ht rfl rfl (by unfold reach;omega))

end Aster71.Spire
end
end UnitThirdDual

section UnitCroppedPole
set_option autoImplicit false

section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Clipped
open Aster71.Contact MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {ι : Type} {pin msg : ι → k}

variable {μ : ι → ℕ}
structure MeterC (b u a w z m e δ : ℕ) : Prop where
  size : b ≤ a
  width : u ≤ w
  cap : 2 ≤ z
  high : ∃ n,m ≤ n ∧ BalancedC (a-b) (w-u) (z-2) n
  localFee : ∀ j ≤ b+u,
    cost a w z (m-e*j) ≤ δ + cost (a-b) (w-u) (z-2) (m-(e+1)*j)

variable {δ : ℕ}

theorem MeterC.fee [CharP k 2130706433] (h : MeterC H.totalDegree (Raw.index H) a w z m e δ)
    (hh : H ∈ box k H.totalDegree (Raw.index H) 2) (hH : Atom R H) (hp : Precision α β H j) (d n : ℕ) :
    finrank k ((physical k a w z d n).map
      (modTestC H α β (a-H.totalDegree) (w-Raw.index H) (z-2) (m-e*j))) ≤ δ := by
  obtain ⟨t,ht,hb⟩ := h.high
  have hh := modTest_boundC (H:=H) hh
    h.size h.width h.cap hp hb (show m-e*j-j ≤ t by omega)
    (physical k a w z d n) phys_le
  have hl := h.localFee j (contact_bound hH hp.divides)
  rw [Nat.succ_mul,←Nat.sub_sub] at hl
  exact Nat.le_of_add_le_add_right (hh.trans hl)


section
def reserveC (pin msg : ι → k) (μ : ι → ℕ) (H : Form k) (a w z d n : ℕ) : Submodule k (Form k) where
  carrier := {F | F ∈ physical k a w z d n ∧ congruent pin msg μ H F}
  zero_mem' := ⟨zero_mem _,fun _ => ⟨0,by rw [mul_zero,sub_zero,map_zero];exact dvd_zero _⟩⟩
  add_mem' := by
    rintro F G ⟨hF,h₁⟩ ⟨hG,h₂⟩
    refine ⟨Submodule.add_mem _ hF hG,fun i => ?_⟩
    obtain ⟨F',hf⟩ := h₁ i
    obtain ⟨G',hg⟩ := h₂ i
    use F'+G'
    rw [mul_add,add_sub_add_comm,map_add]
    exact dvd_add hf hg
  smul_mem' := by
    rintro c F ⟨hF,hh⟩
    refine ⟨Submodule.smul_mem _ _ hF,fun i => ?_⟩
    obtain ⟨G,hg⟩ := hh i
    use c • G
    rw [mul_smul_comm,←smul_sub,AlgHom.map_smul_of_tower,Algebra.smul_def]
    exact dvd_mul_of_dvd_right hg _

theorem in_reserveC : F ∈ reserveC pin msg μ H a w z d n ↔
    F ∈ physical k a w z d n ∧ congruent pin msg μ H F := Iff.rfl

theorem reserve_leC : reserveC pin msg μ H a w z d n ≤ physical k a w z d n :=
  fun _ hf => hf.1

instance finite_reserveC : Module.Finite k (reserveC pin msg μ H a w z d n) :=
  Submodule.finiteDimensional_of_le reserve_leC

variable [Fintype ι]

theorem reserve_boundC [CharP k 2130706433] (h : MeterC H.totalDegree (Raw.index H) a w z m e δ)
    (hh : H ∈ box k H.totalDegree (Raw.index H) 2) (hH : Raw.Atom R H) (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hc : Fintype.card ι=262144) (d n : ℕ) :
    columns a w z d n ≤ 262144*δ+finrank k (reserveC pin msg (fun i => m-e*μ i) H a w z d n) := by
  let f (i : ι) := modTestC H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (z-2) (m-e*μ i)
  let T (i : ι) := Image (pin i) (m-e*μ i) ⧸ shadowC H (pin i) (msg i)
    (a-H.totalDegree) (w-Raw.index H) (z-2) (m-e*μ i)
  let _ : ∀ i,AddCommGroup (T i) := fun i => by unfold T;infer_instance
  let _ : ∀ i,Module k (T i) := fun i => by unfold T;infer_instance
  have ht := simultaneous (V:=physical k a w z d n)
    (W:=reserveC pin msg (fun i => m-e*μ i) H a w z d n) (P:=T) f (by
      intro F hF hh
      refine in_reserveC.mpr ⟨hF,fun i => ?_⟩
      obtain ⟨G,_,hg⟩ := modTest_zeroC.mp (hh i)
      exact ⟨G,hg⟩)
  rw [physical_dim] at ht
  refine ht.trans (Nat.add_le_add_right ?_ _)
  rw [←hc,←card_univ,←smul_eq_mul,←sum_const]
  exact sum_le_sum fun i _ => h.fee hh hH (hp i) d n

end

end Aster71.Clipped
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Clipped
open Aster71.Contact Aster71.Banner MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)


def rackC (k : Type) [Field k] (l a w z : ℕ) := Banner.palette l (box k a w z)

theorem in_rackC : P ∈ rackC k l a w z ↔
    P.natDegree≤l ∧ ∀ i,P.coeff i ∈ box k a w z := mem_palette

theorem rackC_le : rackC k l a w z ≤ rack k l a w :=
  palette_mono le_rfl (fun _ h => (caps.mp h).1)

theorem rack_productC (hF : F ∈ box k b u r) (hP : P ∈ rackC k l a w z) :
    LC F * P ∈ rackC k l (b+a) (u+w) (r+z) := by
  obtain ⟨hd,h⟩ := in_rackC.mp hP
  refine in_rackC.mpr ⟨(Polynomial.natDegree_C_mul_le ..).trans hd,fun i => ?_⟩
  rw [Polynomial.coeff_C_mul]
  exact product hF (h i)

theorem rack_constC (D : Polynomial k) (hP : P ∈ rackC k l a w z) :
    LC (cc D) * P ∈ rackC k l a w z := by
  simpa only [zero_add] using rack_productC (const_box (a:=0) (w:=0) D) hP

theorem rack_cC (hF : F ∈ box k a w z) : LC F ∈ rackC k 0 a w z := by
  refine in_rackC.mpr ⟨by simp,fun i => ?_⟩
  cases i with
  | zero => rw [Polynomial.coeff_C_zero];exact hF
  | succ i => rw [Polynomial.coeff_C_succ];exact zero_mem _

theorem rack_xC (hP : P ∈ rackC k l a w z) : P*LV ∈ rackC k (l+1) a w z := by
  obtain ⟨hd,hf⟩ := in_rackC.mp hP
  refine in_rackC.mpr ⟨(Polynomial.natDegree_mul_le).trans
    (Nat.add_le_add hd Polynomial.natDegree_X_le),fun i => ?_⟩
  cases i with
  | zero => rw [Polynomial.coeff_mul_X_zero];exact zero_mem _
  | succ i => rw [Polynomial.coeff_mul_X];exact hf i

theorem rack_lineC (hP : P ∈ rackC k l a w z) (A B : Polynomial k) :
    P*line A B ∈ rackC k (l+1) a w z := by
  have h₁ := rack_constC A (rack_xC hP)
  have h₂ := rack_constC B hP
  rw [Banner.line,mul_add,mul_left_comm P (LC (cc A)) LV,mul_comm P (LC (cc B))]
  have h₃ : rackC k l a w z ≤ rackC k (l+1) a w z := palette_mono (Nat.le_succ l) le_rfl
  exact Submodule.add_mem _ h₁ (h₃ h₂)

theorem rack_line_powC (hP : P ∈ rackC k l a w z) (A B : Polynomial k) (i : ℕ) :
    P*line A B^i ∈ rackC k (l+i) a w z := by
  induction i with
  | zero => rwa [pow_zero,mul_one,add_zero]
  | succ i ih =>
    rw [pow_succ,←mul_assoc,←Nat.add_assoc]
    exact rack_lineC ih A B

theorem polar_rackC (hP : P ∈ rackC k l a w z) (A B C D : Polynomial k) :
    polar l (line A B) (line C D) P ∈ rackC k l a w z := by
  obtain ⟨hd,hf⟩ := in_rackC.mp hP
  rw [polar_sum hd]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hx := rack_line_powC (rack_line_powC (rack_cC (hf i)) A B i) C D (l-i)
  rwa [zero_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))] at hx

theorem stable_axis (A : Axis k) (P : Labels k) (hp : P ∈ rackC k l a w z) :
    A.swap l P ∈ rackC k l a w z :=
  polar_rackC hp _ _ _ _

end Aster71.Clipped
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Clipped
open Aster71.Contact Aster71.Banner MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)


theorem tag_past (hP : P ∈ rackC k l a w z) (i : ℕ) :
    WeightCap tag z ((Polynomial.taylor (xx 0) P).coeff i) := by
  rw [Polynomial.taylor_coeff,Polynomial.eval_eq_sum,Polynomial.sum_def]
  apply WeightCap.sum
  intro j _
  rw [Polynomial.hasseDeriv_coeff]
  have hf := (caps.mp ((in_rackC.mp hP).2 (j+i))).2
  have hc : WeightCap tag 0 (((j+i).choose i:ℕ):Form k) := by
    rw [← map_natCast (MvPolynomial.C (σ:=Coord) (R:=Polynomial k))]
    exact WeightCap.const _
  have hv : WeightCap tag 0 (xx 0 : Form k) := WeightCap.var 0
  exact ((hc.mul hf).mul (hv.pow j)).mono (by omega)

theorem divisible_x3 (F : Form k) (D : Polynomial k) (t : ℕ) :
    cc D ∣ (xx 3 : Form k)^t * F ↔ cc D ∣ F := by
  constructor
  · intro h
    rw [C_dvd_iff_dvd_coeff] at h ⊢
    intro x
    have hh := h (Finsupp.single 3 t+x)
    rwa [MvPolynomial.X_pow_eq_monomial,coeff_monomial_mul,one_mul] at hh
  · intro hd; exact dvd_mul_of_dvd_right hd _

theorem pole_raised (S : Labels k) (D : Polynomial k) (b t : ℕ) :
    LC (xx 3 ^ t)*S ∈ atPole D b ↔ S ∈ atPole D b := by
  rw [at_iff,at_iff]
  simp only [Polynomial.taylor_mul,Polynomial.taylor_C,Polynomial.coeff_C_mul,
    ←map_pow,divisible_x3]

theorem split_cancellation (hP : P ∈ rackC k l a w z)
    (he : P-LC (xx 3^(z+1))*S ∈ atPole D b) : P ∈ atPole D b := by
  rw [at_iff] at he ⊢
  intro i hi
  have hv := he i hi
  rw [map_sub,Polynomial.taylor_mul,Polynomial.taylor_C,Polynomial.coeff_sub,
    Polynomial.coeff_C_mul,←map_pow,C_dvd_iff_dvd_coeff] at hv
  rw [←map_pow,C_dvd_iff_dvd_coeff]
  intro x
  by_cases ht : x 3 ≤ z
  · specialize hv x
    have hn : ¬ Finsupp.single (3:Coord) (z+1) ≤ x := by
      intro h
      have hh := h 3
      simp only [Finsupp.single_eq_same] at hh
      omega
    rw [MvPolynomial.coeff_sub,X_pow_eq_monomial,coeff_monomial_mul',if_neg hn,sub_zero] at hv
    exact hv
  · have hh : x ∉ ((Polynomial.taylor (xx 0) P).coeff i).support :=
      fun hx => ht (by rw [←tag_eq];exact tag_past hP i x hx)
    rw [notMem_support_iff.mp hh]
    exact dvd_zero _

end Aster71.Clipped
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Clipped
open Aster71.Contact Aster71.Banner MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)


open Aster71.Trim

theorem mono_in_box (hx : x ∈ Contact.entries a w z) (A : Polynomial k) :
    MvPolynomial.monomial x A ∈ box k a w z := by
  refine mem_box.mpr fun y hy => ?_
  have he : y=x := mem_singleton.mp (support_monomial_subset hy)
  rwa [he]

theorem raise_rack (ha : z≤a) (hw : 3*z≤w) (hP : P ∈ rack k l (a-z) (w-3*z)) :
    LC (xx 3 ^ z)*P ∈ rack k l a w := by
  have hx : Finsupp.single 3 z ∈ Contact.entries z (3*z) (3*z) := by
    rw [entry,ord_eq,Finsupp.degree_single]
    norm_num [Finsupp.single_apply]
    omega
  have ht : (xx 3:Form k)^z ∈ box k z (3*z) (3*z) := by
    rw [MvPolynomial.X_pow_eq_monomial]
    exact mono_in_box hx _
  have hd := rack_product ht hP
  rwa [Nat.add_sub_of_le ha,Nat.add_sub_of_le hw] at hd

theorem const_power (hF : F ∈ box k a w z) (hi : i≤l) :
    LC F * LV^i ∈ rackC k l a w z := by
  have hh : LC F * LV^i ∈ rackC k (0+i) a w z := by
    clear hi
    induction i with
    | zero => rw [pow_zero,mul_one];exact rack_cC hF
    | succ i ih =>
      rw [pow_succ,←mul_assoc,←Nat.add_assoc]
      exact rack_xC ih
  exact palette_mono (by omega : 0+i≤l) le_rfl hh

theorem loose_eq : rackC k l a w w = rack k l a w := rfl

def raised (k : Type) [Field k] (l a w j : ℕ) : Submodule k (Labels k) :=
  (rack k l (a-j) (w-3*j)).map (LinearMap.mulLeft k (Polynomial.C ((MvPolynomial.X 3 : Form k)^j)))

theorem rack_sum (k : Type) [Field k] (l : ℕ) (ha : z+1≤a) (hw : 3*(z+1)≤w) :
    rack k l a w = rackC k l a w z ⊔ raised k l a w (z+1) := by
  apply le_antisymm
  · intro P hP
    obtain ⟨hd,hf⟩ := in_rack.mp hP
    rw [P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hd)]
    refine Submodule.sum_mem _ fun i hi => ?_
    have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
    have hh := hf i
    generalize P.coeff i = F at hh ⊢
    rw [F.as_sum,map_sum,sum_mul]
    refine Submodule.sum_mem _ fun x hx => ?_
    obtain ⟨hd',ho,_⟩ := entry.mp (mem_box.mp hh x hx)
    by_cases ht : x 3 ≤ z
    · exact Submodule.mem_sup_left (const_power
        (mono_in_box (entry.mpr ⟨hd',ho,ht⟩) _) hi')
    · apply Submodule.mem_sup_right
      let y := Trim.sub3 (z+1) x
      have hxy : Trim.add3 (z+1) y=x := Trim.add3_sub3 x (by omega)
      have hy : y ∈ Contact.entries (a-(z+1)) (w-3*(z+1)) (w-3*(z+1)) := by
        have h₁ := Trim.add3_degree y (z+1)
        have h₂ := Trim.add3_order y (z+1)
        rw [hxy] at h₁ h₂
        have := ord_eq y
        rw [entry]
        omega
      refine ⟨_,const_power (mono_in_box hy (F.coeff x)) hi',?_⟩
      rw [LinearMap.mulLeft_apply,←mul_assoc,←Polynomial.C_mul,mul_comm ((MvPolynomial.X 3 : Form k) ^ (z+1)),←monomial_add_single]
      unfold Trim.add3 at hxy
      rw [hxy]
  · refine sup_le rackC_le ?_
    rintro _ ⟨S,hS,rfl⟩
    exact raise_rack ha hw hS

end Aster71.Clipped
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Clipped
open Aster71.Contact Aster71.Banner MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)


def shortPole (D : Polynomial k) (l a w z b : ℕ) :=
  (rackC k l a w z).map (testPole D b)

def longPole (D : Polynomial k) (l a w z b : ℕ) :=
  (raised k l a w z).map (testPole D b)

theorem short_le : shortPole D l a w z b ≤ poleImage D l a w b :=
  Submodule.map_mono rackC_le

theorem long_le (ha : z≤a) (hw : 3*z≤w) : longPole D l a w z b ≤ poleImage D l a w b := by
  apply Submodule.map_mono
  rintro _ ⟨P,hP,rfl⟩
  exact raise_rack ha hw hP

theorem long_rank (D : Polynomial k) (l a w z b : ℕ) :
    finrank k (longPole D l a w z b) = finrank k (poleImage D l (a-z) (w-3*z) b) := by
  let V := rack k l (a-z) (w-3*z)
  let θ : Labels k →ₗ[k] Labels k := LinearMap.mulLeft k (LC (xx 3 ^ z))
  let f := testPole D b
  have h (S : Labels k) : (f.comp θ) S = 0 ↔ f S = 0 := by
    change testPole D b (LC (xx 3 ^ z) * S) = 0 ↔ testPole D b S = 0
    exact pole_eq_zero.trans ((pole_raised S D b z).trans pole_eq_zero.symm)
  have he := Contact.same_rank V (f.comp θ) f h
  rw [Submodule.map_comp] at he
  exact he

theorem short_separate (D : Polynomial k) (l a w z b : ℕ) :
    Disjoint (shortPole D l a w z b) (longPole D l a w (z+1) b) := by
  rw [Submodule.disjoint_def]
  rintro _ ⟨P,hP,rfl⟩ ⟨_,⟨S,hS,rfl⟩,he⟩
  rw [LinearMap.mulLeft_apply] at he
  rw [pole_eq_zero]
  apply split_cancellation (S:=S) hP
  rw [←pole_eq_zero,map_sub,he,sub_self]

theorem short_rank (hD : 0<D.natDegree) (ha : z+1≤a) (hw : 3*(z+1)≤w) (l b : ℕ) :
    finrank k (poleImage D l a w b) = finrank k (shortPole D l a w z b) +
      finrank k (poleImage D l (a-(z+1)) (w-3*(z+1)) b) := by
  haveI : Module.Finite k (poleImage D l a w b) := pole_finite hD l a w b
  haveI : Module.Finite k (shortPole D l a w z b) :=
    Submodule.finiteDimensional_of_le short_le
  haveI : Module.Finite k (longPole D l a w (z+1) b) :=
    Submodule.finiteDimensional_of_le (long_le ha hw)
  have hs : poleImage D l a w b =
      shortPole D l a w z b ⊔ longPole D l a w (z+1) b := by
    rw [poleImage,rack_sum k l ha hw,Submodule.map_sup];rfl
  rw [hs,add_dim _ _ (short_separate ..),long_rank]

end Aster71.Clipped
end
end
end UnitCroppedPole

section UnitCroppedReserve
set_option autoImplicit false

section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Clipped
open Aster71.Contact Aster71.Banner MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)


open Aster71.Biv

def mass (a w z : ℕ) := (Contact.entries a w z).card
def degC (a w z : ℕ) := ∑ x ∈ Contact.entries a w z,x.degree
def derC (a w z : ℕ) := ∑ x ∈ Contact.entries a w z,(x 1+x 2+x 3)
def poleC (a w z : ℕ) := poleBox a w - poleBox (a-(z+1)) (w-3*(z+1))

structure Fits (a w z : ℕ) : Prop where
  tall : w≤a
  deep : 3*(z+1)≤w
  proper : poleFast (a-(z+1)) (w-3*(z+1)) ≤ poleFast a w

theorem Fits.small (h : Fits a w z) : w-3*(z+1) ≤ a-(z+1) := by
  have := h.tall
  omega

theorem Fits.first (h : Fits a w z) : z<a := by
  have := h.deep
  have := h.tall
  omega

theorem Fits.mass_sum (h : Fits a w z) :
    sizeBox a w = mass a w z + sizeBox (a-(z+1)) (w-3*(z+1)) := by
  simpa only [sum_const,smul_eq_mul,mul_one,Nat.sub_sub,mass,sizeBox] using
    Trim.entries_split (w:=w) (n:=w-3*(z+1)) (by have := h.deep;omega) h.first
      (fun _ => (1:ℕ))

theorem Fits.deg_sum (h : Fits a w z) :
    degBox a w = degC a w z + (degBox (a-(z+1)) (w-3*(z+1)) +
      (z+1)*sizeBox (a-(z+1)) (w-3*(z+1))) := by
  rw [degBox,Trim.entries_split (w:=w) (n:=w-3*(z+1)) (by have := h.deep;omega) h.first]
  simp only [Trim.add3_degree,sum_add_distrib,sum_const,smul_eq_mul,Nat.sub_sub,degC,degBox,sizeBox]
  ring

theorem der_raise (x : Shape) (j : ℕ) :
    Trim.add3 j x 1 + Trim.add3 j x 2 + Trim.add3 j x 3 = x 1 + x 2 + x 3 + j := by
  rw [Trim.slot3]
  simp only [Trim.add3,Finsupp.add_apply,Finsupp.single_apply]
  norm_num
  omega

theorem Fits.der_sum (h : Fits a w z) :
    derBox a w = derC a w z + (derBox (a-(z+1)) (w-3*(z+1)) +
      (z+1)*sizeBox (a-(z+1)) (w-3*(z+1))) := by
  rw [derBox,Trim.entries_split (w:=w) (n:=w-3*(z+1)) (by have := h.deep;omega) h.first]
  simp only [der_raise,sum_add_distrib,sum_const,smul_eq_mul,Nat.sub_sub,derC,derBox,sizeBox]
  ring

theorem Fits.pole_sum (h : Fits a w z) :
    poleBox a w = poleC a w z + poleBox (a-(z+1)) (w-3*(z+1)) := by
  rw [poleC,pole_fast h.tall,pole_fast h.small,Nat.sub_add_cancel h.proper]

end Aster71.Clipped
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Clipped
open Aster71.Contact Aster71.Banner MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)


open Aster71.Biv

theorem rankC (hD : 0<D.natDegree) (h : Fits a w z) (ha : a≤b) (hb : b≤l) :
    finrank k (shortPole D l a w z b)+D.natDegree*((l+1)*degC a w z)=
      D.natDegree*((l+1)*(b*mass a w z+derC a w z)+poleC a w z) := by
  have hf := full_rank hD h.tall ha hb
  have ht := full_rank hD h.small ((Nat.sub_le _ _).trans ha) hb
  rw [short_rank hD h.first h.deep,h.deg_sum,h.mass_sum,h.der_sum,h.pole_sum] at hf
  ring_nf at hf ht ⊢
  omega

def massC (a w z : ℕ) :=
  massFast a w - massFast (a-(z+1)) (w-3*(z+1))
def fullC (a w z : ℕ) :=
  degFast a w - (degFast (a-(z+1)) (w-3*(z+1)) +
    (z+1)*massFast (a-(z+1)) (w-3*(z+1)))
def partC (a w z : ℕ) :=
  derFast a w - (derFast (a-(z+1)) (w-3*(z+1)) +
    (z+1)*massFast (a-(z+1)) (w-3*(z+1)))
def extraC (a w z : ℕ) :=
  poleFast a w - poleFast (a-(z+1)) (w-3*(z+1))

theorem Fits.massC (h : Fits a w z) : mass a w z = Clipped.massC a w z := by
  rw [Clipped.massC,←mass_fast h.tall,←mass_fast h.small,h.mass_sum,Nat.add_sub_cancel]

theorem Fits.fullC (h : Fits a w z) : degC a w z = Clipped.fullC a w z := by
  rw [Clipped.fullC,←deg_fast h.tall,←deg_fast h.small,←mass_fast h.small,h.deg_sum,Nat.add_sub_cancel]

theorem Fits.partC (h : Fits a w z) : derC a w z = Clipped.partC a w z := by
  rw [Clipped.partC,←der_fast h.tall,←der_fast h.small,←mass_fast h.small,h.der_sum,Nat.add_sub_cancel]

theorem Fits.extraC (h : Fits a w z) : poleC a w z = Clipped.extraC a w z := by
  rw [Clipped.extraC,poleC,pole_fast h.tall,pole_fast h.small]
theorem linear_lowerC (a w z d n : ℕ) :
    n*mass a w z ≤ Contact.columns a w z d n+d*degC a w z := by
  rw [mass,mul_comm,←smul_eq_mul,←sum_const,Contact.columns,degC,mul_sum,←sum_add_distrib]
  exact sum_le_sum fun x _ => by omega

theorem linear_exactC (hn : d*a≤n) (w z : ℕ) :
    n*mass a w z = Contact.columns a w z d n+d*degC a w z := by
  rw [mass,mul_comm,←smul_eq_mul,←sum_const,Contact.columns,degC,mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun x hx =>
    (Nat.sub_add_cancel ((Nat.mul_le_mul_left d (Contact.entry.mp hx).1).trans hn)).symm


end Aster71.Clipped
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Clipped
open Aster71.Contact Aster71.Banner MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)


theorem stretchC (hh : H ∈ box k c u 2) (hc : c≤a) (hu : u≤w) (hz : 2≤z)
    (hP : P ∈ rackC k l (a-c) (w-u) (z-2)) : LC H*P ∈ rackC k l a w z := by
  have hx := rack_productC hh hP
  rwa [Nat.add_sub_of_le hc,Nat.add_sub_of_le hu,Nat.add_sub_of_le hz] at hx

theorem phys_relax : physical k a w z d n ≤ physical k a w w d n :=
  fun _ hf => relax hf

def store (pin msg : ι → k) (μ : ι → ℕ) (H : Form k) (D : Polynomial k)
    (π : Labels k →ₗ[k] Labels k) (l a w z d n : ℕ) :=
  curtail (k:=k) (M:=Labels k) (atPole D a)
    (rackC k l (a-H.totalDegree) (w-Raw.index H) (z-2))
    (Banner.palette l (reserveC pin msg μ H a w z d n)) (LinearMap.mulLeft k (LC H)) π

theorem in_store : P ∈ store pin msg μ H D π l a w z d n ↔
    P ∈ Banner.palette l (reserveC pin msg μ H a w z d n) ∧
      ∃ S ∈ rackC k l (a-H.totalDegree) (w-Raw.index H) (z-2),π P-LC H*S ∈ atPole D a := by
  unfold store
  exact in_curtail (M:=Labels k) (atPole D a)
    (rackC k l (a-H.totalDegree) (w-Raw.index H) (z-2))
    (Banner.palette l (reserveC pin msg μ H a w z d n))
    (LinearMap.mulLeft k (LC H)) π P

theorem store_le : store pin msg μ H D π l a w z d n ≤ Banner.palette l (physical k a w z d n) :=
  fun _ hp => palette_mono le_rfl reserve_leC (in_store.mp hp).1

theorem store_sub : store pin msg μ H D π l a w z d n ≤ archive pin msg μ H D π l a w d n := by
  intro P hp
  obtain ⟨hP,S,hS,he⟩ := in_store.mp hp
  refine in_archive.mpr ⟨palette_mono le_rfl ?_ hP,S,rackC_le hS,he⟩
  intro F hF
  exact ⟨phys_relax hF.1,hF.2⟩

instance store_finite : Module.Finite k (store pin msg μ H D π l a w z d n) :=
  Submodule.finiteDimensional_of_le (K:=k) (V:=Labels k) store_sub

theorem short_finite (hD : 0<D.natDegree) (l a w z b : ℕ) :
    Module.Finite k (shortPole D l a w z b) := by
  haveI := pole_finite hD l a w b
  exact Submodule.finiteDimensional_of_le (K:=k) short_le

theorem store_rank (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (ha : H.totalDegree≤a) (hw : Raw.index H≤w) (hz : 2≤z)
    (ht : H ∈ box k H.totalDegree (Raw.index H) 2)
    (hp : ∀ P ∈ rackC k l a w z,π P ∈ rackC k l a w z)
    (pin msg : ι → k) (μ : ι → ℕ) (d n : ℕ) :
    (l+1)*finrank k (reserveC pin msg μ H a w z d n)+
        finrank k (shortPole D l (a-H.totalDegree) (w-Raw.index H) (z-2) a) ≤
      finrank k (shortPole D l a w z a)+finrank k (store pin msg μ H D π l a w z d n) := by
  have hs := @curtail_bound k _ (Labels k) _ _ (rackC k l a w z) (atPole D a)
    (rackC k l (a-H.totalDegree) (w-Raw.index H) (z-2))
    (Banner.palette l (reserveC pin msg μ H a w z d n))
  have h₁ := hs (LinearMap.mulLeft k (LC H)) π
  have h₂ := h₁ (short_finite hD l a w z a) (palette_finite (l:=l) (V:=reserveC pin msg μ H a w z d n))
  have h₃ := h₂ (fun P hP => hp P (palette_mono le_rfl (reserve_leC.trans phys_le) hP))
  have h₄ := h₃ (fun P hP => stretchC ht ha hw hz hP)
  have h₅ := h₄ (fun P => pole_cancel (P:=P) (b:=a) hh (Polynomial.ne_zero_of_natDegree_gt hD))
  rw [←palette_dim]
  exact h₅

end Aster71.Clipped
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Clipped
open Aster71.Contact Aster71.Banner MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

def creditC (l a w z b u n L h : ℕ) :=
  (l+1)*(n*mass a w z+L*mass (a-b) (w-u) (z-2)+131071*degC (a-b) (w-u) (z-2)+
    h*derC (a-b) (w-u) (z-2))+h*poleC (a-b) (w-u) (z-2)

def debitC (l a w z b u n h δ c : ℕ) :=
  (l+1)*(n*mass (a-b) (w-u) (z-2)+131071*degC a w z+h*derC a w z+262144*δ+c)+h*poleC a w z


theorem residual_columnsC {L : ℕ} (hn : L ≤ n ∧ L + 131071 * (a - b) ≤ n + 96 * 131071) (w z h : ℕ) :
    columns (a-b) w z (131071+h) (n+h*a-L)+(131071+h)*degC (a-b) w z+L*mass (a-b) w z ≤
      (n+h*a)*mass (a-b) w z + Biv.momentN 0 w * Banner.sliverStep 96 (L + 131071 * (a - b) - n) :=
  Banner.residual_sliver_any (Q := Contact.entries (a-b) w z)
    (fun x hx => ⟨(Contact.entry.mp hx).1, (Contact.entry.mp hx).2.1⟩)
    (Nat.sub_le a b) hn.1 hn.2

variable [Fintype ι] [CharP k 2130706433]

theorem archive_surplusC (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (ha : Fits a w z) (hw : Fits (a-H.totalDegree) (w-Raw.index H) (z-2)) (hl : a≤l)
    (ht : H ∈ box k H.totalDegree (Raw.index H) 2)
    (hp : ∀ P ∈ rackC k l a w z,π P ∈ rackC k l a w z)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (hM : MeterC H.totalDegree (Raw.index H) a w z m e δ)
    (hn : altitude (131071+D.natDegree) H ≤ n ∧
      altitude (131071+D.natDegree) H+131071*(a-H.totalDegree)≤n+96*131071)
    (hg : debitC l a w z H.totalDegree (Raw.index H) n D.natDegree δ c +
      (l+1)*Banner.sliverAmt a H.totalDegree w (Raw.index H) n (altitude (131071+D.natDegree) H) <
      creditC l a w z H.totalDegree (Raw.index H) n (altitude (131071+D.natDegree) H) D.natDegree) :
    (l+1)*c+(l+1)*columns (a-H.totalDegree) (w-Raw.index H) (z-2)
      (131071+D.natDegree) (n+D.natDegree*a-altitude (131071+D.natDegree) H) <
      finrank k (store pin msg (fun i => m-e*μ i) H D π l a w z (131071+D.natDegree)
        (n+D.natDegree*a)) := by
  let h := D.natDegree
  let L := altitude (131071+h) H
  let b := H.totalDegree
  let u := Raw.index H
  have h₁ := linear_lowerC a w z (131071+h) (n+h*a)
  have h₂ := residual_columnsC hn (w-u) (z-2) h
  have h₃ := rankC hD ha le_rfl hl
  have h₄ := rankC hD hw (Nat.sub_le _ _) hl
  have h₅ := reserve_boundC hM ht hh hf hc (131071+h) (n+h*a)
  have h₆ := store_rank hh hD hM.size hM.width hM.cap ht hp pin msg (fun i => m-e*μ i)
    (131071+h) (n+h*a)
  exact Aster71.Banner.paidSliver (l+1) a n L h δ c (Banner.sliverAmt a b w u n L) _ _ _ _ _ _
    (mass a w z) (mass (a-b) (w-u) (z-2))
    (degC a w z) (degC (a-b) (w-u) (z-2)) (derC a w z) (derC (a-b) (w-u) (z-2))
    (poleC a w z) (poleC (a-b) (w-u) (z-2)) h₁ h₂ h₃ h₄ h₅ h₆ hg

end Aster71.Clipped
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Clipped
open Aster71.Contact Aster71.Banner MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)


def endWeight {B : Type} [CommSemiring B] (F : MvPolynomial Coord B) := weightedTotalDegree tag F

theorem endWeight_eq {B : Type} [CommSemiring B] (F : MvPolynomial Coord B) :
    endWeight F = F.degreeOf 3 := by
  rw [endWeight,weightedTotalDegree,degreeOf_eq_sup]
  simp only [tag_eq]

theorem clipped_box : F ∈ box k a w z ↔
    F.totalDegree ≤ a ∧ Raw.index F ≤ w ∧ endWeight F ≤ z := by
  rw [caps,full_box,endWeight,weightedTotalDegree,Finset.sup_le_iff]
  exact and_assoc

def multipleC (H : Form k) (a w z d n : ℕ) :=
  (physical k (a-H.totalDegree) (w-Raw.index H) (z-2) d
    (n-altitude d H)).map (LinearMap.mulLeft k H)

instance multiple_finiteC : Module.Finite k (multipleC H a w z d n) := by
  unfold multipleC
  infer_instance

theorem multiple_dimC (H : Form k) (a w z d n : ℕ) :
    finrank k (multipleC H a w z d n) ≤
      columns (a-H.totalDegree) (w-Raw.index H) (z-2) d (n-altitude d H) := by
  rw [←physical_dim k]
  exact Submodule.finrank_map_le ..

theorem factor_physicalC (ht : endWeight H = 2) (hF : F ∈ physical k a w z d n) (hd : H ∣ F) :
    F ∈ multipleC H a w z d n := by
  by_cases h₀ : F = 0
  · rw [h₀]
    exact zero_mem _
  obtain ⟨x,hx⟩ := support_nonempty.mpr h₀
  have hn := (Nat.zero_le _).trans_lt (phys_mem.mp hF _ hx).2
  obtain ⟨G,rfl⟩ := hd
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp h₀
  obtain ⟨hb,hh⟩ := (physical_iff hn).mp hF
  rw [clipped_box,totalDegree_mul_of_isDomain h₁ h₂,index_mul h₁ h₂,
    endWeight_eq,degreeOf_mul_eq h₁ h₂,←endWeight_eq H,←endWeight_eq G,ht] at hb
  rw [altitude_mul h₁ h₂] at hh
  refine ⟨G,(physical_iff (by omega)).mpr ⟨clipped_box.mpr ⟨by omega,by omega,by omega⟩,by omega⟩,rfl⟩


variable {V : Submodule k (Labels k)}
theorem layer_stopC (htop : endWeight H = 2) (hv : V≤Banner.palette l (physical k a w z d n))
    (hh : ∀ P ∈ layer V H l a w d n r,LC H ∣ P) :
    finrank k (layer V H l a w d n r) ≤ (l+1)*columns (a-H.totalDegree)
      (w-Raw.index H) (z-2) d (n-Raw.altitude d H) := by
  have he : layer V H l a w d n r ≤ Banner.palette l (multipleC H a w z d n) := by
    intro P hP
    obtain ⟨hd,hf⟩ := mem_palette.mp (hv hP.1)
    have ht := (Polynomial.C_dvd_iff_dvd_coeff H P).mp (hh P hP)
    exact mem_palette.mpr ⟨hd,fun i => factor_physicalC htop (hf i) (ht i)⟩
  refine (Submodule.finrank_mono (R:=k) (M:=Labels k) he).trans ?_
  rw [palette_dim]
  exact Nat.mul_le_mul_left _ (multiple_dimC ..)

end Aster71.Clipped
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Clipped
open Aster71.Contact Aster71.Banner MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable {M : Type} [AddCommGroup M] [Module E M] {ρ : Labels k → M}
  {V : Submodule k (Labels k)} {bill : ℕ → ℕ}

variable {cap : ℕ → Submodule E M} {fees bdr : ℕ → ℕ}

theorem sieveC [Module.Finite k V] (hz : faithful H E ρ) (htop : endWeight H = 2) (hv : V≤Banner.palette l (physical k a w z d n))
    (h₀ : cap 0=⊥) (hc : Monotone cap)
    (hf : ∀ t,Module.Finite E (cap t)) (hm : ∀ t≤w,finrank E (cap (t+1))=finrank E (cap t)+(l+1)*fees t)
    (hV : ∀ P ∈ V,ρ P ∈ cap (w+1))
    (hg : ∑ t ∈ range (w+1),fees t*bdr t ≤ c)
    (hp : (l+1)*c+(l+1)*columns (a-H.totalDegree) (w-Raw.index H)
      (z-2) d (n-Raw.altitude d H) < finrank k V) :
    ∃ t≤w,∃ y ∈ fleet E ρ (layer V H l a w d n (bdr t)),y ∈ cap (t+1) ∧ y≠0 := by
  by_contra! hx
  have hr : ∀ t≤w,Disjoint (fleet E ρ (layer V H l a w d n (bdr t))) (cap (t+1)) :=
    fun t ht => Submodule.disjoint_def.mpr (hx t ht)
  have hs : ∀ P ∈ layer V H l a w d n (bdr w),LC H ∣ P :=
    fun P hP => zero_factor hz (hx w le_rfl _ (enters hP) (hV P hP.1))
  have hh : ∑ r ∈ range (bdr w),due w (fun t => (l+1)*fees t) bdr r ≤ (l+1)*c := by
    apply (due_total ..).trans
    simp_rw [Nat.mul_assoc]
    rw [←mul_sum]
    exact Nat.mul_le_mul_left _ hg
  have hv' : V ≤ physically k l a w d n := hv.trans (palette_mono le_rfl phys_relax)
  have hb := layer_bill (V:=V) (H:=H) (l:=l) (a:=a) (w:=w) (d:=d) (n:=n)
    (bill:=due w (fun t => (l+1)*fees t) bdr) (m:=bdr w) hz
    (fun r _ => fleet_limit h₀ hc hf hm hV hr r)
  rw [layer_start hv'] at hb
  exact hp.not_ge (hb.trans (Nat.add_le_add hh (layer_stopC htop hv hs)))


end Aster71.Clipped
end
end
end UnitCroppedReserve
