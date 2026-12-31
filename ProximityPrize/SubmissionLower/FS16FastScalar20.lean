import ProximityPrize.SubmissionLower.FS16FastScalar19
set_option Elab.async false

/- Arc024 -/
set_option linter.all false
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.

set_option linter.all false
set_option Elab.async false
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
namespace FS16Aster71.Contact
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

end FS16Aster71.Contact
end
end

/- AsterRootWeights71 -/
section
/-! A regular hit set has a controlled sum of contact orders, by evaluating the separant on the actual jets. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Contact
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

end FS16Aster71.Contact
end
end

/- AsterPhysicalQuotient71 -/
section
/-! The dimension charged for global multiples uses the exact physical height and both exact jet degrees. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Contact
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

end FS16Aster71.Contact
end
end

/- AsterReadQuotient71 -/
section
/-! A local congruence modulo the common equation can be evaluated with its own representative at each pin. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Contact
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

end FS16Aster71.Contact
end
end

/- AsterGridMeter71 -/
section
/-! A uniform tariff for the local quotients and its interpolation consequence. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Contact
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

end FS16Aster71.Contact
end
end

/- AsterBannerReserve71 -/
section
/-! Remaining coefficient space after the independent grid conditions have been imposed. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Banner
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

end FS16Aster71.Banner
end
end

/- AsterBannerCurtail71 -/
section
/-! Lower bound for the space satisfying the contracted constraint. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Banner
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

end FS16Aster71.Banner
end
end

/- AsterBannerArchive71 -/
section
/-! Interpolation on the grid and at the common pole, modulo local multiples. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Banner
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

end FS16Aster71.Banner
end
end

/- AsterBannerMoney71 -/
section
/-! Accounting identity for the two local ranks and the two physical dimensions. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Banner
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

end FS16Aster71.Banner
end
end

/- AsterBannerSurplus71 -/
section
/-! Positive surplus over a prescribed layer budget after charging all global multiples. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Banner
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

theorem residual_columns {L : ℕ} (hn : L+131071*(a-b)≤n) (w h : ℕ) :
    (n+h*a)*sizeBox (a-b) w =
      columns (a-b) w w (131071+h) (n+h*a-L)+(131071+h)*degBox (a-b) w+L*sizeBox (a-b) w := by
  have he : (131071+h)*(a-b) ≤ n+h*a-L := by
    rw [add_mul]
    have := Nat.mul_le_mul_left h (Nat.sub_le a b)
    omega
  rw [←linear_exact he,←add_mul,Nat.sub_add_cancel (by omega)]

variable [Fintype ι] [CharP k 2130706433]

theorem archive_surplus (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (ha : w≤a) (hw : w-Raw.index H≤a-H.totalDegree) (hl : a≤l)
    (hp : ∀ P ∈ rack k l a w,π P ∈ rack k l a w)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (hM : Meter H.totalDegree (Raw.index H) a w m e δ)
    (hn : altitude (131071+D.natDegree) H+131071*(a-H.totalDegree)≤n)
    (hg : debit l a w H.totalDegree (Raw.index H) n D.natDegree δ c <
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
  exact paid (l+1) a n L h δ c _ _ _ _ _ _ (sizeBox a w) (sizeBox (a-b) (w-u))
    (degBox a w) (degBox (a-b) (w-u)) (derBox a w) (derBox (a-b) (w-u))
    (poleBox a w) (poleBox (a-b) (w-u)) h₁ h₂ h₃ h₄ h₅ h₆ hg

end FS16Aster71.Banner
end
end

/- AsterBannerCeiling71 -/
section
/-! Physical height modulo any polynomial multiple of the static equation. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Banner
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

end FS16Aster71.Banner
end
end

/- AsterBannerRetain71 -/
section
/-! The filtration at infinity using one cleared denominator, valid for every order even above the physical ceiling. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Banner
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

end FS16Aster71.Banner
end
end

/- AsterBannerLower71 -/
section
/-! The top physical coefficient of a polynomial scalar after a common degree shift. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Banner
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

end FS16Aster71.Banner
end
end

/- AsterBannerIndependent71 -/
section
/-! A relation over the fraction field would lower at least one physical leading coefficient. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Banner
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

end FS16Aster71.Banner
end
end

/- AsterBannerGap71 -/
section
/-! Independent representatives for a single layer of an arbitrary pair of subspaces. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Banner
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

end FS16Aster71.Banner
end
end

/- AsterBannerLayer71 -/
section
/-! Comparison of one quotient-height step with rational-function dimension. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Banner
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

end FS16Aster71.Banner
end
end

/- AsterBannerBill71 -/
section
/-! Summing rational ranks independently of any height denominators. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Banner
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

end FS16Aster71.Banner
end
end

/- AsterBannerSlices71 -/
section
/-! A second filtration by the last two jet variables. Thresholds may be nonmonotone. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Banner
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

end FS16Aster71.Banner
end
end

/- AsterBannerFleet71 -/
section
/-! At each height, pass to the full rational span of the admissible labels. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Banner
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

end FS16Aster71.Banner
end
end

/- AsterBannerSieve71 -/
section
/-! One last-two index must contain a nonzero class with the prescribed physical multiplicity. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Banner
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

end FS16Aster71.Banner
end
end

/- AsterBannerTailBox71 -/
section
/-! The extra grading restricted to the second and third derivatives. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Banner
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

end FS16Aster71.Banner
end
end

/- AsterBannerTailLaw71 -/
section
/-! Principal kernel of the extra index filtration and its exact cost. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Banner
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

end FS16Aster71.Banner
end
end

end
end

/- CroppedPole -/
set_option linter.all false
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false

section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Clipped
open FS16Aster71.Contact MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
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

end FS16Aster71.Clipped
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Clipped
open FS16Aster71.Contact FS16Aster71.Banner MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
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

end FS16Aster71.Clipped
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Clipped
open FS16Aster71.Contact FS16Aster71.Banner MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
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

end FS16Aster71.Clipped
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Clipped
open FS16Aster71.Contact FS16Aster71.Banner MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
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


open FS16Aster71.Trim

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

end FS16Aster71.Clipped
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Clipped
open FS16Aster71.Contact FS16Aster71.Banner MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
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

end FS16Aster71.Clipped
end
end
end

/- BevelShadow -/
set_option linter.all false
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false

section BevelShadow
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Bevel
open FS16Aster71.Contact Koala73.Geometry.FS16Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



variable {L₀ L₁ t₀ : ℕ}
def shadowC (H : Form k) (α β : k) (a w z q₀ L₀ m : ℕ) : Submodule k (Image α m) :=
  (frame k a w z q₀ L₀).map ((channel α β m).comp (LinearMap.mulLeft k H))

def modTestC (H : Form k) (α β : k) (a w z q₀ L₀ m : ℕ) :=
  (shadowC H α β a w z q₀ L₀ m).mkQ.comp (channel α β m)

theorem shadow_leC (hb : H ∈ frame k b u t₀ r₀ L₁) (ha : b ≤ a) (hw : u ≤ w) (hz : t₀ ≤ z) (hr : r₀≤q₀) (hL : L₁≤L₀) :
    shadowC H α β (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) m ≤ area α β a w z q₀ L₀ m := by
  rintro _ ⟨F,hF,rfl⟩
  refine ⟨H*F,?_,rfl⟩
  have hg := product hb hF
  rwa [Nat.add_sub_of_le ha,Nat.add_sub_of_le hw,Nat.add_sub_of_le hz,Nat.add_sub_of_le hr,Nat.add_sub_of_le hL] at hg

theorem modTest_zeroC : modTestC H α β a w z q₀ L₀ m F = 0 ↔
    ∃ G ∈ frame k a w z q₀ L₀,lineX α^m ∣ tube α β (F-H*G) := by
  rw [modTestC,LinearMap.comp_apply,←LinearMap.mem_ker,Submodule.ker_mkQ]
  constructor
  · rintro ⟨G,hG,he⟩
    refine ⟨G,hG,?_⟩
    rw [←channel_zero,map_sub,sub_eq_zero]
    exact he.symm
  rintro ⟨G,hG,he⟩
  rw [←channel_zero,map_sub,sub_eq_zero] at he
  exact ⟨G,hG,he.symm⟩

theorem shadow_dimC (hp : Precision α β H j) (a w z q₀ L₀ m : ℕ) :
    finrank k (shadowC H α β a w z q₀ L₀ m) = finrank k (area α β a w z q₀ L₀ (m-j)) := by
  apply same_rank
  intro F
  change channel α β m (H*F) = 0 ↔ channel α β (m-j) F = 0
  rw [channel_zero,channel_zero,hp.cancel]

theorem modTest_boundC [CharP k 2130706433] (hb : H ∈ frame k b u t₀ r₀ L₁) (ha : b ≤ a)
    (hw : u ≤ w) (hz : t₀ ≤ z) (hr : r₀≤q₀) (hL : L₁≤L₀) (hp : Precision α β H j) (hB : DoubleCut.BalancedC (a-b) (w-u) (z-t₀) (q₀-r₀) n) (hm : m-j ≤ n)
    (P : Submodule k (Form k)) (hP : P ≤ frame k a w z q₀ L₀) :
    finrank k (P.map (modTestC H α β (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) m)) + bill (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) (m-j)
      ≤ bill a w z q₀ L₀ m := by
  let f := channel α β m
  let V := shadowC H α β (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) m
  have hl : V ≤ (frame k a w z q₀ L₀).map f := shadow_leC hb ha hw hz hr hL
  have h₁ : Module.Finite k ((frame k a w z q₀ L₀).map f) := area_finite
  have hg := cut_domain _ f _ hl
  rw [show finrank k V = bill (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) (m-j) from
    (shadow_dimC hp _ _ _ _ _ m).trans (rank hB hm α β _)] at hg
  have h₂ : Module.Finite k ((frame k a w z q₀ L₀).map (V.mkQ.comp f)) := by
    rw [Submodule.map_comp]
    infer_instance
  change finrank k (P.map (V.mkQ.comp f)) + _ ≤ _
  refine (Nat.add_le_add_right (Submodule.finrank_mono (Submodule.map_mono hP)) _).trans ?_
  exact hg.le.trans (area_bound ..)


end FS16Aster71.Bevel
end
end
end BevelShadow

section BevelReserve
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Bevel
open FS16Aster71.Contact Koala73.Geometry.FS16Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



variable {L₀ L₁ t₀ : ℕ}
def volume (a w z q₀ L₀ d n : ℕ) :=
  ∑ x ∈ tiles a w z q₀ L₀, (n-d*x.degree)

def stock (k : Type) [Field k] (a w l q₀ L₀ d n : ℕ) :=
  seriesSpace k (tiles a w l q₀ L₀) (fun x => n-d*x.degree)

instance stock_finite : Module.Finite k (stock k a w l q₀ L₀ d n) := space_finite

theorem stock_dim (k : Type) [Field k] (a w l q₀ L₀ d n : ℕ) :
    finrank k (stock k a w l q₀ L₀ d n) = volume a w l q₀ L₀ d n := series_dim ..

theorem stock_mem : F ∈ stock k a w l q₀ L₀ d n ↔
    ∀ x ∈ F.support,x ∈ tiles a w l q₀ L₀ ∧ (F.coeff x).natDegree + d*x.degree < n := by
  rw [stock,series_mem]
  exact forall_congr' fun x => forall_congr' fun _ => and_congr_right' (by omega)

theorem stock_le : stock k a w l q₀ L₀ d n ≤ frame k a w l q₀ L₀ :=
  fun _ hF => member.mpr fun x hx => (stock_mem.mp hF x hx).1

theorem stock_iff (hn : 0<n) :
    F ∈ stock k a w z q₀ L₀ d n ↔ F ∈ frame k a w z q₀ L₀ ∧ altitude d F < n := by
  constructor
  · intro h
    refine ⟨stock_le h,?_⟩
    have he : altitude d F ≤ n-1 := by
      refine altitude_iff.mpr fun x hx => ?_
      have := (stock_mem.mp h x hx).2
      omega
    omega
  rintro ⟨h₁,h₂⟩
  exact stock_mem.mpr fun x hx => ⟨member.mp h₁ x hx,(ceiling d F x hx).trans_lt h₂⟩

variable {ι : Type} {pin msg : ι → k}

variable {μ : ι → ℕ}
structure MeterC (b u a w z q₀ L₀ t₀ r₀ L₁ m e δ : ℕ) : Prop where
  size : b ≤ a
  width : u ≤ w
  cap : t₀ ≤ z
  joint : r₀≤q₀
  sloped : L₁≤L₀
  high : ∃ n,m ≤ n ∧ DoubleCut.BalancedC (a-b) (w-u) (z-t₀) (q₀-r₀) n
  /-- The shadow for a given contact order may be computed in a larger frame. -/
  localFee : ∀ j ≤ b+u, ∃ U, L₀ ≤ U ∧
    bill a w z q₀ U (m-e*j) ≤ δ + bill (a-b) (w-u) (z-t₀) (q₀-r₀) (U-L₁) (m-(e+1)*j)

variable {δ : ℕ}

theorem MeterC.fee [CharP k 2130706433] (h : MeterC H.totalDegree (Raw.index H) a w z q₀ L₀ t₀ r₀ L₁ m e δ)
    (hh : H ∈ frame k H.totalDegree (Raw.index H) t₀ r₀ L₁) (hH : Atom R H) (hp : Precision α β H j) (d n : ℕ) :
    ∃ B, finrank k ((stock k a w z q₀ L₀ d n).map
      (modTestC H α β (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) B (m-e*j))) ≤ δ := by
  obtain ⟨t,ht,hb⟩ := h.high
  obtain ⟨U,hu,hl⟩ := h.localFee j (contact_bound hH hp.divides)
  have he : stock k a w z q₀ L₀ d n ≤ frame k a w z q₀ U := by
    intro F hF
    obtain ⟨hs,hx⟩ := caps.mp (stock_le hF)
    exact caps.mpr ⟨hs,WeightCap.mono hx hu⟩
  refine ⟨U-L₁,?_⟩
  have hh := modTest_boundC (H:=H) hh
    h.size h.width h.cap h.joint (h.sloped.trans hu) hp hb (show m-e*j-j ≤ t by omega)
    (stock k a w z q₀ L₀ d n) he
  rw [Nat.succ_mul,←Nat.sub_sub] at hl
  exact Nat.le_of_add_le_add_right (hh.trans hl)


section
def reserveC (pin msg : ι → k) (μ : ι → ℕ) (H : Form k) (a w z q₀ L₀ d n : ℕ) : Submodule k (Form k) where
  carrier := {F | F ∈ stock k a w z q₀ L₀ d n ∧ congruent pin msg μ H F}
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

theorem in_reserveC : F ∈ reserveC pin msg μ H a w z q₀ L₀ d n ↔
    F ∈ stock k a w z q₀ L₀ d n ∧ congruent pin msg μ H F := Iff.rfl

theorem reserve_leC : reserveC pin msg μ H a w z q₀ L₀ d n ≤ stock k a w z q₀ L₀ d n :=
  fun _ hf => hf.1

instance finite_reserveC : Module.Finite k (reserveC pin msg μ H a w z q₀ L₀ d n) :=
  Submodule.finiteDimensional_of_le reserve_leC

variable [Fintype ι]

theorem reserve_boundC [CharP k 2130706433] (h : MeterC H.totalDegree (Raw.index H) a w z q₀ L₀ t₀ r₀ L₁ m e δ)
    (hh : H ∈ frame k H.totalDegree (Raw.index H) t₀ r₀ L₁) (hH : Raw.Atom R H) (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hc : Fintype.card ι=262144) (d n : ℕ) :
    volume a w z q₀ L₀ d n ≤ 262144*δ+finrank k (reserveC pin msg (fun i => m-e*μ i) H a w z q₀ L₀ d n) := by
  choose B hB using fun i => h.fee hh hH (hp i) d n
  let f (i : ι) := modTestC H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (B i) (m-e*μ i)
  let T (i : ι) := Image (pin i) (m-e*μ i) ⧸ shadowC H (pin i) (msg i)
    (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (B i) (m-e*μ i)
  let _ : ∀ i,AddCommGroup (T i) := fun i => by unfold T;infer_instance
  let _ : ∀ i,Module k (T i) := fun i => by unfold T;infer_instance
  have ht := simultaneous (V:=stock k a w z q₀ L₀ d n)
    (W:=reserveC pin msg (fun i => m-e*μ i) H a w z q₀ L₀ d n) (P:=T) f (by
      intro F hF hh
      refine in_reserveC.mpr ⟨hF,fun i => ?_⟩
      obtain ⟨G,_,hg⟩ := modTest_zeroC.mp (hh i)
      exact ⟨G,hg⟩)
  rw [stock_dim] at ht
  refine ht.trans (Nat.add_le_add_right ?_ _)
  rw [←hc,←card_univ,←smul_eq_mul,←sum_const]
  exact sum_le_sum fun i _ => hB i

end


end FS16Aster71.Bevel
end
end
end BevelReserve
end

/- BevelPile -/
set_option linter.all false
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false

section BevelPile
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Bevel
open FS16Aster71.Contact Koala73.Geometry.FS16Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



variable {L₀ L₁ t₀ : ℕ}

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

def count (a w z q₀ L₀ : ℕ) := (tiles a w z q₀ L₀).card
def shelf (k : Type) [Field k] (l a w z q₀ L₀ : ℕ) := Banner.palette l (frame k a w z q₀ L₀)
def stack (k : Type) [Field k] (l a w z q₀ L₀ h : ℕ) := Banner.palette l (stock k a w z q₀ L₀ 0 h)

theorem in_shelf : P ∈ shelf k l a w z q₀ L₀ ↔ P.natDegree≤l ∧ ∀ i,P.coeff i ∈ frame k a w z q₀ L₀ :=
  mem_palette

theorem in_stack : P ∈ stack k l a w z q₀ L₀ h ↔ P.natDegree≤l ∧ ∀ i,P.coeff i ∈ stock k a w z q₀ L₀ 0 h :=
  mem_palette

theorem stack_le : stack k l a w z q₀ L₀ h ≤ shelf k l a w z q₀ L₀ := palette_mono le_rfl stock_le

theorem stock_full : stock k a w z q₀ L₀ d n ≤ physical k a w w d n := by
  intro F hf
  refine DoubleCut.relax (q₀:=q₀) (z:=z) (series_mem.mpr fun x hx => ⟨?_,(series_mem.mp hf x hx).2⟩)
  exact (mem_filter.mp (series_mem.mp hf x hx).1).1

theorem stack_full : stack k l a w z q₀ L₀ h ≤ slab k l a w h := palette_mono le_rfl stock_full

theorem shelf_full : shelf k l a w z q₀ L₀ ≤ rack k l a w :=
  palette_mono le_rfl (fun _ hf => (Clipped.caps.mp (DoubleCut.caps.mp (caps.mp hf).1).1).1)

instance finite_stack : Module.Finite k (stack k l a w z q₀ L₀ h) :=
  Submodule.finiteDimensional_of_le stack_full

theorem stack_dim (k : Type) [Field k] (l a w z q₀ L₀ h : ℕ) :
    finrank k (stack k l a w z q₀ L₀ h)=(l+1)*(h*count a w z q₀ L₀) := by
  rw [stack,palette_dim,stock_dim,volume]
  simp [count,smul_eq_mul,mul_comm]

theorem cell_mono (ha : a≤b) (hs : L₀≤L₁) :
    frame k a w z q₀ L₀ ≤ frame k b w z q₀ L₁ := by
  intro F hF
  refine member.mpr fun x hx => ?_
  have h := member.mp hF x hx
  rw [tile] at h ⊢
  omega

theorem shelf_product (hF : F ∈ frame k b u r r₀ L₁) (hP : P ∈ shelf k l a w z q₀ L₀) :
    LC F * P ∈ shelf k l (b+a) (u+w) (r+z) (r₀+q₀) (L₁+L₀) := by
  obtain ⟨hd,h⟩ := in_shelf.mp hP
  refine in_shelf.mpr ⟨(Polynomial.natDegree_C_mul_le ..).trans hd,fun i => ?_⟩
  rw [Polynomial.coeff_C_mul]
  exact product hF (h i)

theorem shelf_const (D : Polynomial k) (hP : P ∈ shelf k l a w z q₀ L₀) :
    LC (cc D) * P ∈ shelf k l a w z q₀ L₀ := by
  have hc : cc D ∈ frame k 0 0 0 0 0 := caps.mpr ⟨DoubleCut.caps.mpr ⟨const_box D,WeightCap.const _⟩,WeightCap.const _⟩
  simpa only [zero_add] using shelf_product hc hP

theorem thin (hh : 0<h) :
    F ∈ stock k a w z q₀ L₀ 0 h ↔ F ∈ frame k a w z q₀ L₀ ∧ ∀ x,(F.coeff x).natDegree<h := by
  constructor
  · intro hF
    refine ⟨stock_le hF,fun x => ?_⟩
    by_cases hx : x ∈ F.support
    · simpa only [zero_mul,add_zero] using (stock_mem.mp hF _ hx).2
    rw [MvPolynomial.notMem_support_iff.mp hx,Polynomial.natDegree_zero]
    exact hh
  rintro ⟨hF,hg⟩
  exact stock_mem.mpr fun x hx => ⟨member.mp hF x hx,by simpa using hg x⟩

theorem paint (f : Polynomial k → Polynomial k) (hf : f 0=0)
    (hF : F ∈ frame k a w z q₀ L₀) : repaint f F ∈ frame k a w z q₀ L₀ := by
  refine member.mpr fun x hx => member.mp hF x ?_
  by_contra he
  exact mem_support_iff.mp hx (by rw [repaint_coeff f hf,notMem_support_iff.mp he,hf])

theorem divide_cell (hD : 0<D.natDegree) (hF : F ∈ frame k a w z q₀ L₀) :
    ∃ G ∈ stock k a w z q₀ L₀ 0 D.natDegree,∃ R ∈ frame k a w z q₀ L₀,F=G+cc D*R := by
  have hd : (0:Polynomial k)%D=0 := by simp
  have hq : (0:Polynomial k)/D=0 := by simp
  refine ⟨repaint (· % D) F,(thin hD).mpr ⟨paint _ hd hF,fun x => ?_⟩,
    repaint (· / D) F,paint _ hq hF,?_⟩
  · rw [repaint_coeff _ hd]
    exact Polynomial.natDegree_mod_lt _ hD.ne'
  ext x : 1
  rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,MvPolynomial.coeff_C_mul,repaint_coeff _ hd,repaint_coeff _ hq]
  exact (EuclideanDomain.mod_add_div _ _).symm

theorem divide_shelf (hD : 0<D.natDegree) (hP : P ∈ shelf k l a w z q₀ L₀) :
    ∃ Q ∈ stack k l a w z q₀ L₀ D.natDegree,∃ S ∈ shelf k l a w z q₀ L₀,P=Q+LC (cc D)*S := by
  obtain ⟨hd,h⟩ := in_shelf.mp hP
  have hp (i : Fin (l+1)) := divide_cell hD (h i.val)
  choose G hG R hR he using hp
  let v (i : Fin (l+1)) : stock k a w z q₀ L₀ 0 D.natDegree := ⟨G i,hG i⟩
  let rows₀ (i : Fin (l+1)) : frame k a w z q₀ L₀ := ⟨R i,hR i⟩
  refine ⟨collect l _ v,⟨v,rfl⟩,collect l _ rows₀,⟨rows₀,rfl⟩,?_⟩
  apply Polynomial.ext
  intro i
  rw [Polynomial.coeff_add,Polynomial.coeff_C_mul]
  rcases lt_or_ge i (l+1) with hi|hi
  · rw [collect_low v hi,collect_low rows₀ hi]
    exact he ⟨i,hi⟩
  rw [collect_high v hi,collect_high rows₀ hi,mul_zero,add_zero]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)


end FS16Aster71.Bevel
end
end
end BevelPile

section BevelTangent
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Bevel
open FS16Aster71.Contact Koala73.Geometry.FS16Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



variable {L₀ L₁ t₀ : ℕ}

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
theorem first_var : xx 0 ∈ frame k 1 0 0 0 1 := by
  refine member.mpr fun x hx => ?_
  rw [MvPolynomial.support_X,mem_singleton] at hx
  subst x
  rw [tile,ord_eq,deg_eq]
  simp [Finsupp.single_apply]

theorem raise_cell (hh : 0<h) (hF : F ∈ stock k a w z q₀ L₀ 0 h) :
    xx 0 * F ∈ stock k (a+1) w z q₀ (L₀+1) 0 h := by
  obtain ⟨hb,hf⟩ := (thin hh).mp hF
  refine (thin hh).mpr ⟨?_,?_⟩
  · simpa only [zero_add,add_comm 1] using product first_var hb
  rw [mul_comm]
  exact Light.mul_var hh hf _


theorem drop_cell (hh : 0<h) (hF : xx 0 * F ∈ stock k a w z q₀ L₀ 0 h) :
    F ∈ stock k (a-1) w z q₀ (L₀-1) 0 h ∧ (a=0 → F=0) := by
  have ht := Banner.drop_column hh (stock_full hF)
  refine ⟨stock_mem.mpr fun x hx => ?_,ht.2⟩
  have hz : Finsupp.single (0:Coord) 1 + x ∈ (xx 0 * F).support := by
    rw [MvPolynomial.mem_support_iff,MvPolynomial.coeff_X_mul]
    exact MvPolynomial.mem_support_iff.mp hx
  have he := (stock_mem.mp hF _ hz).1
  rw [tile,deg_eq] at he
  have hx' := (phys_mem.mp ht.1 x hx)
  have hy := entry.mp hx'.1
  simp only [Finsupp.add_apply,Finsupp.single_apply] at he
  norm_num at he
  exact ⟨tile.mpr ⟨hy.1,hy.2.1,by omega,by omega,by rw [deg_eq];omega⟩,hx'.2⟩

theorem stock_mono (ha : a≤b) (hs : L₀≤L₁) : stock k a w z q₀ L₀ 0 h ≤ stock k b w z q₀ L₁ 0 h := by
  intro F hF
  refine stock_mem.mpr fun x hx => ⟨?_,(stock_mem.mp hF x hx).2⟩
  exact member.mp (cell_mono ha hs (stock_le hF)) x hx

theorem raise_one (hh : 0<h) (hP : P ∈ stack k l a w z q₀ L₀ h) :
    tangent k*P ∈ stack k (l+1) (a+1) w z q₀ (L₀+1) h := by
  obtain ⟨hd,hc⟩ := in_stack.mp hP
  refine in_stack.mpr ⟨Polynomial.natDegree_mul_le.trans ?_,fun i => ?_⟩
  · rw [tangent_degree]
    omega
  rw [tangent_coeff]
  refine Submodule.sub_mem _ ?_ (raise_cell hh (hc i))
  cases i with
  | zero => rw [Polynomial.coeff_X_mul_zero];exact Submodule.zero_mem _
  | succ i => rw [Polynomial.coeff_X_mul];exact stock_mono (Nat.le_succ _) (Nat.le_succ _) (hc i)

theorem drop_coeff (hh : 0<h) (hP : tangent k*P ∈ stack k l a w z q₀ L₀ h) (i : ℕ) :
    P.coeff i ∈ stock k (a-1) w z q₀ (L₀-1) 0 h ∧ (a=0 → P.coeff i=0) := by
  induction i with
  | zero =>
    apply drop_cell hh
    have he := (in_stack.mp hP).2 0
    rw [tangent_coeff,Polynomial.coeff_X_mul_zero,zero_sub] at he
    exact (Submodule.neg_mem_iff _).mp he
  | succ i ih =>
    apply drop_cell hh
    have he := (in_stack.mp hP).2 (i+1)
    rw [tangent_coeff,Polynomial.coeff_X_mul] at he
    exact (Submodule.sub_mem_iff_right _ (stock_mono (Nat.sub_le _ _) (Nat.sub_le _ _) ih.1)).mp he

theorem drop_one (hh : 0<h) (hP : tangent k*P ∈ stack k l a w z q₀ L₀ h) :
    P ∈ stack k (l-1) (a-1) w z q₀ (L₀-1) h ∧ (a=0 → P=0) := by
  refine ⟨in_stack.mpr ⟨?_,fun i => (drop_coeff hh hP i).1⟩,fun ha => ?_⟩
  · by_cases he : P=0
    · rw [he,Polynomial.natDegree_zero];omega
    have hd := (in_stack.mp hP).1
    rw [Polynomial.natDegree_mul (tangent_ne _) he,tangent_degree] at hd
    omega
  apply Polynomial.ext
  intro i
  rw [Polynomial.coeff_zero]
  exact (drop_coeff hh hP i).2 ha

theorem raise_many (hh : 0<h) (hP : P ∈ stack k l a w z q₀ L₀ h) (b : ℕ) :
    tangent k ^ b * P ∈ stack k (l+b) (a+b) w z q₀ (L₀+b) h := by
  induction b with
  | zero => simpa only [pow_zero,one_mul,add_zero] using hP
  | succ b ih =>
    rw [pow_succ',mul_assoc]
    exact raise_one hh ih

theorem drop_many (hh : 0<h) (hP : tangent k ^ b * P ∈ stack k l a w z q₀ L₀ h) :
    P ∈ stack k (l-b) (a-b) w z q₀ (L₀-b) h ∧ (a < b → P=0) := by
  induction b generalizing l a L₀ with
  | zero =>
    rw [pow_zero,one_mul] at hP
    exact ⟨hP,by omega⟩
  | succ b ih =>
    rw [pow_succ',mul_assoc] at hP
    obtain ⟨hq,he⟩ := drop_one hh hP
    obtain ⟨hs,hz⟩ := ih hq
    simp only [Nat.sub_sub,add_comm 1] at hs
    refine ⟨hs,fun ha => ?_⟩
    by_cases h₀ : a=0
    · exact (mul_eq_zero.mp (he h₀)).resolve_left (pow_ne_zero _ (tangent_ne k))
    exact hz (by omega)

def remainderCell (k : Type) [Field k] (l a w z q₀ L₀ h b : ℕ) :=
  if b≤a then stack k (l-b) (a-b) w z q₀ (L₀-b) h else ⊥

theorem remainder_eq (hD : 0<D.natDegree) (hl : b≤l) (hs : a≤L₀) (w z q₀ : ℕ) :
    stack k l a w z q₀ L₀ D.natDegree ⊓ atPole D b =
      (remainderCell k l a w z q₀ L₀ D.natDegree b).map (LinearMap.mulLeft k (tangent k ^ b)) := by
  apply le_antisymm
  · intro P hP
    obtain ⟨hp,he⟩ := Submodule.mem_inf.mp hP
    obtain ⟨Q,rfl⟩ := (residue_pole hD (stack_full hp)).mp he
    refine ⟨Q,?_,rfl⟩
    obtain ⟨hq,hz⟩ := drop_many hD hp
    rw [remainderCell]
    split
    · exact hq
    change Q=0
    exact hz (by omega)
  rintro _ ⟨P,hP,rfl⟩
  change tangent k ^ b * P ∈ _
  refine Submodule.mem_inf.mpr ⟨?_,tangent_mem D b P⟩
  rw [remainderCell] at hP
  split at hP
  · rename_i ha
    have hh := raise_many hD hP b
    rwa [Nat.sub_add_cancel hl,Nat.sub_add_cancel ha,Nat.sub_add_cancel (ha.trans hs)] at hh
  change P=0 at hP
  rw [hP,mul_zero]
  exact Submodule.zero_mem _


end FS16Aster71.Bevel
end
end
end BevelTangent

section BevelDepth
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Bevel
open FS16Aster71.Contact Koala73.Geometry.FS16Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



variable {L₀ L₁ t₀ : ℕ}

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
def poleImg (D : Polynomial k) (l a w z q₀ L₀ b : ℕ) :=
  (shelf k l a w z q₀ L₀).map (testPole D b)

def topImg (D : Polynomial k) (l a w z q₀ L₀ b : ℕ) :=
  (stack k l a w z q₀ L₀ D.natDegree).map (testPole D b)

def endImg (D : Polynomial k) (l a w z q₀ L₀ b : ℕ) :=
  (shelf k l a w z q₀ L₀).map (liftPole D b)

theorem decompose (hD : 0 < D.natDegree) (l a w z q₀ L₀ b : ℕ) :
    poleImg D l a w z q₀ L₀ b=topImg D l a w z q₀ L₀ b ⊔ endImg D l a w z q₀ L₀ b := by
  apply le_antisymm
  · rintro _ ⟨P,hP,rfl⟩
    obtain ⟨Q,hQ,S,hS,rfl⟩ := divide_shelf hD hP
    rw [map_add]
    exact Submodule.add_mem_sup ⟨Q,hQ,rfl⟩ ⟨S,hS,rfl⟩
  refine sup_le (Submodule.map_mono stack_le) ?_
  rintro _ ⟨P,hP,rfl⟩
  exact ⟨_,shelf_const D hP,rfl⟩

theorem disjoint (hD : 0 < D.natDegree) (l a w z q₀ L₀ b : ℕ) :
    Disjoint (topImg D l a w z q₀ L₀ b) (endImg D l a w z q₀ L₀ b) := by
  rw [Submodule.disjoint_def]
  rintro _ ⟨P,hP,rfl⟩ ⟨Q,_,he⟩
  rw [lift_apply] at he
  rw [pole_eq_zero]
  apply pole_separate (Q:=Q) hD (stack_full hP)
  rw [←pole_eq_zero,map_sub,he,sub_self]

instance top_finite : Module.Finite k (topImg D l a w z q₀ L₀ b) := by
  unfold topImg
  infer_instance

def deficit (l a w z q₀ L₀ b : ℕ) :=
  if b≤a then (l-b+1)*count (a-b) w z q₀ (L₀-b) else 0

theorem end_finite (hn : D≠0) (ih : Module.Finite k (poleImg D l a w z q₀ L₀ b)) :
    Module.Finite k (endImg D l a w z q₀ L₀ (b+1)) := by
  have hs := @shift_finite k _ (Labels k) _ _ (shelf k l a w z q₀ L₀) (atPole D (b+1)) (atPole D b)
  have hh := hs (LinearMap.mulLeft k (LC (cc D)))
  have hp := hh (fun x => pole_shift (b:=b) (P:=x) hn)
  have ht := hp ih
  exact ht

theorem end_rank (hn : D≠0) (l a w z q₀ L₀ b : ℕ) :
    finrank k (endImg D l a w z q₀ L₀ (b+1))=finrank k (poleImg D l a w z q₀ L₀ b) := by
  have hs := @shift_rank k _ (Labels k) _ _ (shelf k l a w z q₀ L₀) (atPole D (b+1)) (atPole D b)
  have hh := hs (LinearMap.mulLeft k (LC (cc D)))
  have hp := hh (fun x => pole_shift (b:=b) (P:=x) hn)
  exact hp

theorem base_rank (D : Polynomial k) (l a w z q₀ L₀ : ℕ) : poleImg D l a w z q₀ L₀ 0=⊥ := by
  apply eq_bot_iff.mpr
  rintro _ ⟨P,hP,rfl⟩
  rw [Submodule.mem_bot,pole_eq_zero,pole_zero]
  exact Submodule.mem_top

theorem all_finite (hD : 0<D.natDegree) (l a w z q₀ L₀ b : ℕ) :
    Module.Finite k (poleImg D l a w z q₀ L₀ b) := by
  induction b with
  | zero => rw [base_rank];infer_instance
  | succ b ih =>
    have hn : D≠0 := Polynomial.ne_zero_of_natDegree_gt hD
    have ht : Module.Finite k (endImg D l a w z q₀ L₀ (b+1)) :=
      end_finite hn ih
    rw [decompose hD]
    exact finite_sup (topImg D l a w z q₀ L₀ (b+1)) (endImg D l a w z q₀ L₀ (b+1)) top_finite ht

theorem rank_step (hD : 0<D.natDegree) (l a w z q₀ L₀ b : ℕ) :
    finrank k (poleImg D l a w z q₀ L₀ (b+1))=
      finrank k (topImg D l a w z q₀ L₀ (b+1))+finrank k (poleImg D l a w z q₀ L₀ b) := by
  have hn := Polynomial.ne_zero_of_natDegree_gt hD
  have hi := all_finite hD l a w z q₀ L₀ b
  have ht : Module.Finite k (endImg D l a w z q₀ L₀ (b+1)) :=
    end_finite hn hi
  rw [decompose hD]
  have he := @add_dim k _ _ _ _ (topImg D l a w z q₀ L₀ (b+1)) (endImg D l a w z q₀ L₀ (b+1))
    top_finite ht (disjoint hD l a w z q₀ L₀ (b+1))
  rw [he]
  exact congrArg (finrank k (topImg D l a w z q₀ L₀ (b+1)) + ·) (end_rank hn l a w z q₀ L₀ b)

theorem top_rank (hD : 0<D.natDegree) (hl : b≤l) (hs : a≤L₀) (w z q₀ : ℕ) :
    finrank k (topImg D l a w z q₀ L₀ b)+D.natDegree*deficit l a w z q₀ L₀ b =
      D.natDegree*((l+1)*count a w z q₀ L₀) := by
  have hr := image_kernel (M:=Labels k) (stack k l a w z q₀ L₀ D.natDegree) (atPole D b)
  have hh : Function.Injective (LinearMap.mulLeft k (tangent k ^ b)) :=
    fun _ _ h => mul_left_cancel₀ (pow_ne_zero _ (tangent_ne k)) h
  rw [remainder_eq hD hl hs,inj_map_dim (k:=k) (M:=Labels k) (N:=Labels k) (remainderCell k l a w z q₀ L₀ D.natDegree b) (f:=LinearMap.mulLeft k (tangent k^b)) hh,stack_dim] at hr
  change finrank k (topImg D l a w z q₀ L₀ b)+finrank k (remainderCell k l a w z q₀ L₀ D.natDegree b)=_ at hr
  rw [mul_left_comm D.natDegree,←hr]
  apply congrArg (Nat.add _)
  rw [deficit,remainderCell]
  by_cases hh : b≤a
  · rw [ite_eq_left hh,ite_eq_left hh,stack_dim];ring
  rw [ite_eq_right hh,ite_eq_right hh,mul_zero,finrank_bot]

theorem rank_depth (hD : 0<D.natDegree) (hb : b≤l) (hs : a≤L₀) (w z q₀ : ℕ) :
    finrank k (poleImg D l a w z q₀ L₀ b)+D.natDegree*(∑ j ∈ range b,deficit l a w z q₀ L₀ (j+1))=
      D.natDegree*(b*((l+1)*count a w z q₀ L₀)) := by
  induction b with
  | zero => rw [base_rank,finrank_bot,sum_range_zero,zero_mul,mul_zero,zero_add]
  | succ b ih =>
    rw [rank_step hD,sum_range_succ,mul_add,add_comm (D.natDegree * _),add_add_add_comm,
      top_rank hD hb hs,ih (by omega)]
    ring


end FS16Aster71.Bevel
end
end
end BevelDepth

section BevelExact
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Bevel
open FS16Aster71.Contact Koala73.Geometry.FS16Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



variable {L₀ L₁ t₀ : ℕ}

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
def degree (a w z p L₀ : ℕ) := ∑ x ∈ tiles a w z p L₀,x.degree
def depth (a w z p L₀ : ℕ) := ∑ x ∈ tiles a w z p L₀,(x 1+x 2+x 3)
def poles (a w z p L₀ : ℕ) := ∑ x ∈ tiles a w z p L₀,(x 0+1).choose 2

def raise0 (v : ℕ) (x : Shape) : Shape := vec (x 0+v) (x 1) (x 2) (x 3)
def drop0 (v : ℕ) (x : Shape) : Shape := vec (x 0-v) (x 1) (x 2) (x 3)

theorem grow (v : ℕ) (x : Shape) : drop0 v (raise0 v x)=x := by
  ext i;fin_cases i
  · exact Nat.add_sub_cancel _ _
  all_goals rfl

theorem shrink (h : v≤x 0) : raise0 v (drop0 v x)=x := by
  ext i;fin_cases i
  · exact Nat.sub_add_cancel h
  all_goals rfl

theorem add_cap (x : Shape) (v a w z p L₀ : ℕ) :
    raise0 v x ∈ tiles (a+v) w z p (L₀+v) ↔ x ∈ tiles a w z p L₀ := by
  rw [tile,tile,ord_eq,deg_eq,ord_eq x,deg_eq x]
  change (x 0+v+x 1+x 2+x 3≤a+v ∧ x 1+2*x 2+3*x 3≤w ∧ x 3≤z ∧ x 2+x 3≤p ∧
    x 0+v+x 1+x 2+x 3+(x 1+x 2+x 3)≤L₀+v) ↔ _
  omega

theorem deficit_sum (hj : j<l) (hs : a≤L₀) (w z p : ℕ) :
    deficit l a w z p L₀ (j+1) = ∑ x ∈ tiles a w z p L₀,if j<x 0 then (l-j) else 0 := by
  rw [←sum_filter,sum_const,smul_eq_mul,mul_comm,deficit]
  split
  · rename_i he
    rw [show l-(j+1)+1=l-j by omega,count]
    apply congrArg ((l-j)*·)
    refine card_nbij' (raise0 (j+1)) (drop0 (j+1)) ?_ ?_ ?_ ?_
    · intro x hx
      have h := (add_cap x (j+1) _ _ _ _ _).mpr hx
      rw [Nat.sub_add_cancel he,Nat.sub_add_cancel (he.trans hs)] at h
      exact mem_filter.mpr ⟨h,show j<x 0+(j+1) by omega⟩
    · intro x hx
      obtain ⟨h,hx'⟩ := mem_filter.mp hx
      change drop0 (j+1) x ∈ tiles (a-(j+1)) w z p (L₀-(j+1))
      rw [←add_cap _ (j+1),shrink (by omega : j+1≤x 0),Nat.sub_add_cancel he,Nat.sub_add_cancel (he.trans hs)]
      exact h
    · exact fun x _ => grow _ _
    · exact fun _ hx => shrink (mem_filter.mp hx).2
  · rename_i he
    have hg : (tiles a w z p L₀).filter (fun x => j<x 0)=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hx,hy⟩ := mem_filter.mp hx
      have hz := (tile.mp hx).1
      rw [deg_eq] at hz;omega
    rw [hg,card_empty,mul_zero]

theorem penalty_sum (hv : v≤l) :
    (∑ j ∈ range v,(l-j))+(v+1).choose 2 = (l+1)*v := by
  induction v with
  | zero => simp
  | succ v ih =>
    specialize ih (by omega)
    rw [sum_range_succ,Nat.choose_succ_succ' (v+1) 1,Nat.choose_one_right,Nat.mul_succ,show 1+1=(2:ℕ) by rfl]
    omega

theorem total_loss (ha : a≤b) (hb : b≤l) (hs : a≤L₀) (w z p : ℕ) :
    (∑ j ∈ range b,deficit l a w z p L₀ (j+1))+poles a w z p L₀+(l+1)*depth a w z p L₀ =
    (l+1)*degree a w z p L₀ := by
  have hh : (∑ j ∈ range b,deficit l a w z p L₀ (j+1)) =
      ∑ x ∈ tiles a w z p L₀,∑ j ∈ range b,if j<x 0 then l-j else 0 := by
    rw [sum_comm (s:=tiles a w z p L₀)]
    exact sum_congr rfl fun j hj => deficit_sum ((mem_range.mp hj).trans_le hb) hs w z p
  rw [hh,poles,depth,degree,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  have hd := (tile.mp hx).1
  rw [deg_eq] at hd
  have hf : (range b).filter (fun j => j<x 0)=range (x 0) := by
    ext j
    rw [mem_filter,mem_range,mem_range];omega
  rw [←sum_filter,hf,penalty_sum (by omega),deg_eq,←Nat.mul_add]
  ring

theorem exact_rank (hD : 0<D.natDegree) (ha : a≤b) (hb : b≤l) (hs : a≤L₀) (w z p : ℕ) :
    finrank k (poleImg D l a w z p L₀ b)+D.natDegree*((l+1)*degree a w z p L₀)=
    D.natDegree*((l+1)*(b*count a w z p L₀+depth a w z p L₀)+poles a w z p L₀) := by
  rw [←total_loss ha hb hs,mul_add,mul_add,←add_assoc,←add_assoc,rank_depth hD hb hs]
  ring

end FS16Aster71.Bevel
end
end
end BevelExact
end

/- BevelLoose -/
set_option linter.all false
section
set_option linter.all false
set_option Elab.async false
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Bevel
open FS16Aster71.Contact Koala73.Geometry.FS16Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)


def bulk (a w z p m : ℕ) := ∑ x ∈ Hinge.pool a w z p,Hinge.charge w z p m x

theorem wide_pool (hp : w≤2*p+1) (a z : ℕ) : Hinge.pool a w z p = Contact.entries a w z := by
  ext x
  rw [Hinge.inside,entry,ord_eq]
  omega

theorem wide_bulk (hp : w≤2*p+1) (a z m : ℕ) : bulk a w z p m = cost a w z m := by
  rw [bulk,wide_pool hp,cost]
  refine sum_congr rfl fun x hx => ?_
  have hw := (entry.mp hx).2.1
  rw [ord_eq] at hw
  unfold Hinge.charge Tickets.Joint.fee Tickets.Joint.saved Contact.loss Tickets.fee Tickets.saved
  rw [Hinge.saturation (by omega : w-(x 1+2*x 2+3*x 3)+x 1≤2*(p-(x 2+x 3))+1)]

theorem wide_entries (hz : w≤z) (a : ℕ) : Contact.entries a w z = Contact.entries a w w := by
  ext x
  rw [entry,entry,ord_eq]
  omega

theorem saved_wide (hz : w≤z) (hw : b+2*c+3*d≤w) (a : ℕ) :
    Tickets.saved w z a b c d = Tickets.saved w w a b c d := by
  apply le_antisymm
  · rw [Tickets.unbounded hw,Tickets.saved]
    apply Nat.add_le_add_left
    exact le_min (le_trans (min_le_left ..) (min_le_left ..))
      (le_min (le_trans (min_le_right ..) (le_trans (min_le_left ..) (le_trans (min_le_left ..) (min_le_left ..))))
        (le_min (le_trans (min_le_right ..) (le_trans (min_le_left ..)
          (le_trans (min_le_right ..) (min_le_left ..))))
          (le_trans (min_le_right ..) (le_trans (min_le_right ..) (min_le_left ..)))))
  · unfold Tickets.saved Tickets.gain Tickets.limit
    gcongr

theorem full_bulk (hp : w≤2*p+1) (hz : w≤z) (a m : ℕ) :
    bulk a w z p m = cost a w w m := by
  rw [wide_bulk hp,cost,wide_entries hz,cost]
  refine sum_congr rfl fun x hx => ?_
  have hw := (entry.mp hx).2.1
  rw [ord_eq] at hw
  unfold Contact.loss Tickets.fee
  rw [saved_wide hz hw]

theorem crop_balance (hp : w≤2*p+1) (h : Clipped.BalancedC a w z n) :
    DoubleCut.BalancedC a w z p n := by
  refine ⟨h.1,?_⟩
  change bulk a w z p n ≤ _
  rw [wide_bulk hp,Hinge.space,wide_pool hp]
  exact h.2

theorem full_balance (hp : w≤2*p+1) (hz : w≤z) (h : Balanced a w n) :
    DoubleCut.BalancedC a w z p n := by
  refine ⟨h.1,?_⟩
  change bulk a w z p n ≤ _
  rw [full_bulk hp hz,Hinge.space,wide_pool hp,wide_entries hz]
  exact h.2

end FS16Aster71.Bevel
end
end
end

/- DoubleShadow -/
set_option linter.all false
section
set_option linter.all false
set_option Elab.async false
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.DoubleCut
open FS16Aster71.Contact Koala73.Geometry.FS16Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



open Hinge (pool inside charge space)
def shadowC (H : Form k) (α β : k) (a w z q₀ m : ℕ) : Submodule k (Image α m) :=
  (cell k a w z q₀).map ((channel α β m).comp (LinearMap.mulLeft k H))

def modTestC (H : Form k) (α β : k) (a w z q₀ m : ℕ) :=
  (shadowC H α β a w z q₀ m).mkQ.comp (channel α β m)

theorem shadow_leC (hb : H ∈ cell k b u 2 r₀) (ha : b ≤ a) (hw : u ≤ w) (hz : 2 ≤ z) (hr : r₀≤q₀) :
    shadowC H α β (a-b) (w-u) (z-2) (q₀-r₀) m ≤ area α β a w z q₀ m := by
  rintro _ ⟨F,hF,rfl⟩
  refine ⟨H*F,?_,rfl⟩
  have hg := product hb hF
  rwa [Nat.add_sub_of_le ha,Nat.add_sub_of_le hw,Nat.add_sub_of_le hz,Nat.add_sub_of_le hr] at hg

theorem modTest_zeroC : modTestC H α β a w z q₀ m F = 0 ↔
    ∃ G ∈ cell k a w z q₀,lineX α^m ∣ tube α β (F-H*G) := by
  rw [modTestC,LinearMap.comp_apply,←LinearMap.mem_ker,Submodule.ker_mkQ]
  constructor
  · rintro ⟨G,hG,he⟩
    refine ⟨G,hG,?_⟩
    rw [←channel_zero,map_sub,sub_eq_zero]
    exact he.symm
  rintro ⟨G,hG,he⟩
  rw [←channel_zero,map_sub,sub_eq_zero] at he
  exact ⟨G,hG,he.symm⟩

theorem shadow_dimC (hp : Precision α β H j) (a w z q₀ m : ℕ) :
    finrank k (shadowC H α β a w z q₀ m) = finrank k (area α β a w z q₀ (m-j)) := by
  apply same_rank
  intro F
  change channel α β m (H*F) = 0 ↔ channel α β (m-j) F = 0
  rw [channel_zero,channel_zero,hp.cancel]

theorem modTest_boundC [CharP k 2130706433] (hb : H ∈ cell k b u 2 r₀) (ha : b ≤ a)
    (hw : u ≤ w) (hz : 2 ≤ z) (hr : r₀≤q₀) (hp : Precision α β H j) (hB : BalancedC (a-b) (w-u) (z-2) (q₀-r₀) n) (hm : m-j ≤ n)
    (P : Submodule k (Form k)) (hP : P ≤ cell k a w z q₀) :
    finrank k (P.map (modTestC H α β (a-b) (w-u) (z-2) (q₀-r₀) m)) + amount (a-b) (w-u) (z-2) (q₀-r₀) (m-j)
      ≤ amount a w z q₀ m := by
  let f := channel α β m
  let V := shadowC H α β (a-b) (w-u) (z-2) (q₀-r₀) m
  have hl : V ≤ (cell k a w z q₀).map f := shadow_leC hb ha hw hz hr
  have h₁ : Module.Finite k ((cell k a w z q₀).map f) := area_finite
  have hg := cut_domain _ f _ hl
  rw [show finrank k V = amount (a-b) (w-u) (z-2) (q₀-r₀) (m-j) from
    (shadow_dimC hp _ _ _ _ m).trans (hB.rank hm α β)] at hg
  have h₂ : Module.Finite k ((cell k a w z q₀).map (V.mkQ.comp f)) := by
    rw [Submodule.map_comp]
    infer_instance
  change finrank k (P.map (V.mkQ.comp f)) + _ ≤ _
  refine (Nat.add_le_add_right (Submodule.finrank_mono (Submodule.map_mono hP)) _).trans ?_
  exact hg.le.trans (area_bound ..)


end FS16Aster71.DoubleCut
end
end
end
