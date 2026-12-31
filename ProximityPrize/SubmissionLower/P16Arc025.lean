import ProximityPrize.SubmissionLower.P16Arc022

section PackP16Arc024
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
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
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

end Pine71.Contact
end
end

/- AsterRootWeights71 -/
section
/-! A regular hit set has a controlled sum of contact orders, by evaluating the separant on the actual jets. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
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

end Pine71.Contact
end
end

/- AsterPhysicalQuotient71 -/
section
/-! The dimension charged for global multiples uses the exact physical height and both exact jet degrees. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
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

end Pine71.Contact
end
end

/- AsterReadQuotient71 -/
section
/-! A local congruence modulo the common equation can be evaluated with its own representative at each pin. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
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

def limitAt (d L m e : ℕ) := m*178305-e*(L+178305-d)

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
    (hits : ∀ i ∈ J,P.eval (pin i) = msg i) (hc : J.card=178305)
    (hh : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hF : congruent pin msg (fun i => m-e*μ i) H F)
    (hz : eval (state P) H = 0) (hs : eval (state P) (pderiv 3 H) ≠ 0)
    (ht : altitude d F < limitAt d (altitude d H) m e) :
    eval (state P) F = 0 := by
  have he := regular_sum hi hp hits hh hs
  rw [hc] at he
  have hw := Nat.mul_le_mul_left e
    (show ∑ i ∈ J,μ i ≤ altitude d H+178305-d by omega)
  have hx := sum_shortfall J μ e m
  rw [hc] at hx
  apply read_congruent hi hp hits hF hz
  unfold limitAt at ht
  omega

end Pine71.Contact
end
end

/- AsterGridMeter71 -/
section
/-! A uniform tariff for the local quotients and its interpolation consequence. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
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

end Pine71.Contact
end
end

/- AsterBannerReserve71 -/
section
/-! Remaining coefficient space after the independent grid conditions have been imposed. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Banner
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

end Pine71.Banner
end
end

/- AsterBannerCurtail71 -/
section
/-! Lower bound for the space satisfying the contracted constraint. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Banner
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

end Pine71.Banner
end
end

/- AsterBannerArchive71 -/
section
/-! Interpolation on the grid and at the common pole, modulo local multiples. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Banner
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

end Pine71.Banner
end
end

/- AsterBannerMoney71 -/
section
/-! Accounting identity for the two local ranks and the two physical dimensions. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Banner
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

end Pine71.Banner
end
end

/- AsterBannerSurplus71 -/
section
/-! Positive surplus over a prescribed layer budget after charging all global multiples. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Banner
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
  exact Pine71.Banner.paid (l+1) a n L h δ c _ _ _ _ _ _ (sizeBox a w) (sizeBox (a-b) (w-u))
    (degBox a w) (degBox (a-b) (w-u)) (derBox a w) (derBox (a-b) (w-u))
    (poleBox a w) (poleBox (a-b) (w-u)) h₁ h₂ h₃ h₄ h₅ h₆ hg

end Pine71.Banner
end
end

/- AsterBannerCeiling71 -/
section
/-! Physical height modulo any polynomial multiple of the static equation. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Banner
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

end Pine71.Banner
end
end

/- AsterBannerRetain71 -/
section
/-! The filtration at infinity using one cleared denominator, valid for every order even above the physical ceiling. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Banner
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

end Pine71.Banner
end
end

/- AsterBannerLower71 -/
section
/-! The top physical coefficient of a polynomial scalar after a common degree shift. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Banner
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

end Pine71.Banner
end
end

/- AsterBannerIndependent71 -/
section
/-! A relation over the fraction field would lower at least one physical leading coefficient. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Banner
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

end Pine71.Banner
end
end

/- AsterBannerGap71 -/
section
/-! Independent representatives for a single layer of an arbitrary pair of subspaces. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Banner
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

end Pine71.Banner
end
end

/- AsterBannerLayer71 -/
section
/-! Comparison of one quotient-height step with rational-function dimension. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Banner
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

end Pine71.Banner
end
end

/- AsterBannerBill71 -/
section
/-! Summing rational ranks independently of any height denominators. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Banner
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

end Pine71.Banner
end
end

/- AsterBannerSlices71 -/
section
/-! A second filtration by the last two jet variables. Thresholds may be nonmonotone. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Banner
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

end Pine71.Banner
end
end

/- AsterBannerFleet71 -/
section
/-! At each height, pass to the full rational span of the admissible labels. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Banner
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

end Pine71.Banner
end
end

/- AsterBannerSieve71 -/
section
/-! One last-two index must contain a nonzero class with the prescribed physical multiplicity. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Banner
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

end Pine71.Banner
end
end

/- AsterBannerTailBox71 -/
section
/-! The extra grading restricted to the second and third derivatives. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Banner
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

end Pine71.Banner
end
end

/- AsterBannerTailLaw71 -/
section
/-! Principal kernel of the extra index filtration and its exact cost. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Banner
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

end Pine71.Banner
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
namespace Pine71.Spire
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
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

end Pine71.Spire
end
end UnitSpireTop

section UnitSpireMatrix
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Spire
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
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

end Pine71.Spire
end
end UnitSpireMatrix

section UnitSpireWindow
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Spire
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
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

end Pine71.Spire
end
end UnitSpireWindow

section UnitSpireDual
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Spire
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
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

end Pine71.Spire
end
end UnitSpireDual

section UnitSpireTests
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Spire
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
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

end Pine71.Spire
end
end UnitSpireTests

section UnitSpirePeak
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Spire
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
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

end Pine71.Spire
end
end UnitSpirePeak

section UnitSpireHeight
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Spire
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

end Pine71.Spire
end
end UnitSpireHeight

section UnitSpireOrder
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Spire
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

end Pine71.Spire
end
end UnitSpireOrder

section UnitSpireRamp
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Spire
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

end Pine71.Spire
end
end UnitSpireRamp

section UnitSpirePrice
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Spire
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

end Pine71.Spire
end
end UnitSpirePrice

section UnitThirdDual
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Spire
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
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

end Pine71.Spire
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
namespace Pine71.Clipped
open Pine71.Contact MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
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

end Pine71.Clipped
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Clipped
open Pine71.Contact Pine71.Banner MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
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

end Pine71.Clipped
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Clipped
open Pine71.Contact Pine71.Banner MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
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

end Pine71.Clipped
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Clipped
open Pine71.Contact Pine71.Banner MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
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


open Pine71.Trim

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

end Pine71.Clipped
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Clipped
open Pine71.Contact Pine71.Banner MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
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

end Pine71.Clipped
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
namespace Pine71.Clipped
open Pine71.Contact Pine71.Banner MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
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


open Pine71.Biv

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

end Pine71.Clipped
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Clipped
open Pine71.Contact Pine71.Banner MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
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


open Pine71.Biv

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


end Pine71.Clipped
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Clipped
open Pine71.Contact Pine71.Banner MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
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

end Pine71.Clipped
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Clipped
open Pine71.Contact Pine71.Banner MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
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


theorem residual_columnsC {L : ℕ} (hn : L+131071*(a-b)≤n) (w z h : ℕ) :
    (n+h*a)*mass (a-b) w z =
      columns (a-b) w z (131071+h) (n+h*a-L)+(131071+h)*degC (a-b) w z+L*mass (a-b) w z := by
  have he : (131071+h)*(a-b) ≤ n+h*a-L := by
    rw [add_mul]
    have := Nat.mul_le_mul_left h (Nat.sub_le a b)
    omega
  rw [←linear_exactC he,←add_mul,Nat.sub_add_cancel (by omega)]

variable [Fintype ι] [CharP k 2130706433]

theorem archive_surplusC (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (ha : Fits a w z) (hw : Fits (a-H.totalDegree) (w-Raw.index H) (z-2)) (hl : a≤l)
    (ht : H ∈ box k H.totalDegree (Raw.index H) 2)
    (hp : ∀ P ∈ rackC k l a w z,π P ∈ rackC k l a w z)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (hM : MeterC H.totalDegree (Raw.index H) a w z m e δ)
    (hn : altitude (131071+D.natDegree) H+131071*(a-H.totalDegree)≤n)
    (hg : debitC l a w z H.totalDegree (Raw.index H) n D.natDegree δ c <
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
  exact Pine71.Banner.paid (l+1) a n L h δ c _ _ _ _ _ _ (mass a w z) (mass (a-b) (w-u) (z-2))
    (degC a w z) (degC (a-b) (w-u) (z-2)) (derC a w z) (derC (a-b) (w-u) (z-2))
    (poleC a w z) (poleC (a-b) (w-u) (z-2)) h₁ h₂ h₃ h₄ h₅ h₆ hg

end Pine71.Clipped
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Clipped
open Pine71.Contact Pine71.Banner MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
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

end Pine71.Clipped
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Clipped
open Pine71.Contact Pine71.Banner MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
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


end Pine71.Clipped
end
end
end UnitCroppedReserve
end PackP16Arc024

section PackP16Arc025
set_option linter.all false
set_option Elab.async false

section UnitArc025
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.

section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/- AsterBannerTailRows71 -/
section
/-! Increment in the quotient, expressed by shifted rows of the two boxes. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}

open Contact Biv MvPolynomial Census Koala73.Geometry Koala73.Loom
local notation "Coord" => Fin 4
variable {E L : Type} [Field E] [Field L] [Algebra E L]
  {φ : MvPolynomial Coord E →ₐ[E] L} {x : Shape}
  {F G H : MvPolynomial Coord E}

def row (a w q t : ℕ) := (Contact.entries a w w).filter (fun x => tail x+q=t)

theorem row_split (a w q t : ℕ) :
    (strip a w (t+1-q)).card=(strip a w (t-q)).card+(row a w q t).card := by
  have he : strip a w (t+1-q)=strip a w (t-q) ∪ row a w q t := by
    ext x
    by_cases hx : x ∈ Contact.entries a w w <;> simp [row,strip,hx] <;> omega
  rw [he,card_union_of_disjoint]
  rw [disjoint_left]
  intro x hx hx'
  have h₁ := (mem_filter.mp hx).2
  have h₂ := (mem_filter.mp hx').2
  omega

theorem view_mono (φ : MvPolynomial Coord E →ₐ[E] L) (a w : ℕ) :
    Monotone (tailView φ a w) :=
  fun _ _ hrs => Submodule.map_mono (tail_mono a w hrs)

theorem view_start (φ : MvPolynomial Coord E →ₐ[E] L) (a w : ℕ) :
    tailView φ a w 0=⊥ := by
  apply eq_bot_iff.mpr
  rintro _ ⟨F,hF,rfl⟩
  have hz : F=0 := by
    by_contra he
    exact Nat.not_lt_zero _ ((tail_iff he).mp hF).2.2
  rw [hz,map_zero]
  exact zero_mem _

def increment (a w b u q t : ℕ) := (row a w 0 t).card-(row (a-b) (w-u) q t).card

theorem view_increment (hp : principal φ H) (hh : H≠0) (hb : H.totalDegree≤a)
    (hu : idx H≤w) (t : ℕ) :
    finrank E (tailView φ a w (t+1)) = finrank E (tailView φ a w t)+
      increment a w H.totalDegree (idx H) (width H) t ∧
    (row (a-H.totalDegree) (w-idx H) (width H) t).card≤(row a w 0 t).card := by
  have hm := Submodule.finrank_mono (view_mono φ a w (Nat.le_succ t))
  rw [Nat.succ_eq_add_one] at hm
  have h₁ := tail_rank_sum hp hh hb hu t
  have h₂ := tail_rank_sum hp hh hb hu (t+1)
  have he := row_split a w 0 t
  rw [Nat.sub_zero,Nat.sub_zero] at he
  rw [row_split,he] at h₂
  unfold increment
  omega

def roof (φ : MvPolynomial Coord E →ₐ[E] L) (l a w t : ℕ) :=
  palette l (tailView φ a w t)

theorem roof_mono (φ : MvPolynomial Coord E →ₐ[E] L) (l a w : ℕ) :
    Monotone (roof φ l a w) := fun _ _ ht => palette_mono le_rfl (view_mono φ a w ht)

theorem roof_start (φ : MvPolynomial Coord E →ₐ[E] L) (l a w : ℕ) : roof φ l a w 0=⊥ := by
  apply eq_bot_iff.mpr
  intro P hP
  rw [Submodule.mem_bot]
  rw [roof,view_start] at hP
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  rw [Polynomial.coeff_zero]
  exact (mem_palette.mp hP).2 i

instance roof_finite : Module.Finite E (roof φ l a w t) := palette_finite

theorem roof_increment (hp : principal φ H) (hh : H≠0) (hb : H.totalDegree≤a)
    (hu : idx H≤w) (l t : ℕ) :
    finrank E (roof φ l a w (t+1)) = finrank E (roof φ l a w t)+
      (l+1)*increment a w H.totalDegree (idx H) (width H) t := by
  rw [roof,roof,palette_dim,palette_dim,(view_increment hp hh hb hu t).1,mul_add]

end Pine71.Banner
end
end

/- AsterBannerProjection71 -/
section
/-! Evaluate label coefficients on the function field of the prime hypersurface. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Banner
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

open Census Koala73.Geometry Koala73.Loom
variable {L : Type} [Field L] [Algebra E L] {φ : MvPolynomial Coord E →ₐ[E] L}

def castJet (k : Type) [Field k] {E L : Type} [Field E] [Field L] [Algebra E L]
    [Algebra (Polynomial k) E] (φ : MvPolynomial Coord E →ₐ[E] L) : Form k →+* L :=
  φ.toRingHom.comp (MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E))

def project (k : Type) [Field k] {E L : Type} [Field E] [Field L] [Algebra E L]
    [Algebra (Polynomial k) E] (φ : MvPolynomial Coord E →ₐ[E] L) : Labels k →+* Polynomial L :=
  Polynomial.mapRingHom (castJet k φ)

theorem project_coeff (P : Labels k) (φ : MvPolynomial Coord E →ₐ[E] L) (i : ℕ) :
    (project k φ P).coeff i=φ (toE (P.coeff i)) := Polynomial.coeff_map (p:=P) (castJet k φ) i

theorem project_zero (hp : principal φ (toE H)) (hh : Raw.Atom R H) :
    project k φ P=0 ↔ LC H ∣ P := by
  rw [Polynomial.C_dvd_iff_dvd_coeff]
  constructor
  · intro he i
    rw [←Raw.local_dvd (E:=E) hh.prime hh.degree_pos,←hp,←project_coeff,he,Polynomial.coeff_zero]
  intro he
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  rw [project_coeff,Polynomial.coeff_zero,hp,Raw.local_dvd hh.prime hh.degree_pos]
  exact he i

theorem project_constant (φ : MvPolynomial Coord E →ₐ[E] L) (A : Polynomial k) :
    project k φ (LC (cc A))=algebraMap E (Polynomial L) (ν A) := by
  change (LC (cc A)).map (castJet k φ)=_
  rw [Polynomial.map_C,castJet,RingHom.comp_apply,MvPolynomial.map_C]
  exact congrArg Polynomial.C (φ.commutes (ν A))

theorem project_faithful (hp : principal φ (toE H)) (hh : Raw.Atom R H) :
    faithful H E (project k φ) := by
  intro t p A h
  rw [←project_zero hp hh,map_sum]
  refine Eq.trans (sum_congr rfl fun i _ => ?_) h
  rw [map_mul,project_constant,Algebra.smul_def]

theorem project_cap (φ : MvPolynomial Coord E →ₐ[E] L) (hP : P ∈ rack k l a w) :
    project k φ P ∈ roof φ l a w (w+1) := by
  obtain ⟨hd,hf⟩ := in_rack.mp hP
  refine mem_palette.mpr ⟨(Polynomial.natDegree_map_le ..).trans hd,fun i => ?_⟩
  rw [project_coeff]
  refine ⟨toE (P.coeff i),?_,rfl⟩
  apply tail_mem.mpr
  intro x hx
  rw [Raw.base_support] at hx
  obtain ⟨ha,hw,_⟩ := entry.mp (mem_box.mp (hf i) _ hx)
  exact strip_mem.mpr ⟨ha,hw,by rw [tail_eq];rw [ord_eq] at hw;omega⟩

end Pine71.Banner
end
end

/- AsterBannerInterpolate71 -/
section
/-! The complete dimension comparison for grid and translated-pole interpolation. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Banner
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

open Census Koala73.Geometry Koala73.Loom
variable {L : Type} [Field L] [Algebra E L] {φ : MvPolynomial Coord E →ₐ[E] L}
variable {ι : Type} {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}

open Raw
variable {bdr : ℕ → ℕ}

def towerSpace (φ : MvPolynomial Coord E →ₐ[E] L) (pin msg : ι → k) (μ : ι → ℕ)
    (H : Form k) (D : Polynomial k) (π : Labels k →ₗ[k] Labels k)
    (l a w d n r : ℕ) :=
  fleet E (project k φ) (layer (archive pin msg μ H D π l a w d n) H l a w d n r)

structure Funding (b u L h l a w m e δ c : ℕ) : Prop where
  meter : Meter b u a w m e δ
  large : w≤a
  small : w-u≤a-b
  labels : a≤l
  whole : L+131071*(a-b)≤limitAt (131071+h) L m e
  extra : debit l a w b u (limitAt (131071+h) L m e) h δ c <
    credit l a w b u (limitAt (131071+h) L m e) L h

variable [Fintype ι] [CharP k 2130706433]

theorem interpolate (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hp : ∀ P ∈ rack k l a w,π P ∈ rack k l a w)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (hφ : principal φ (toE H))
    (hM : Funding H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree l a w m e δ c)
    (ht : ∑ t ∈ range (w+1),
      increment a w H.totalDegree (Raw.index H) (width (toE H)) t*bdr t ≤ c) :
    ∃ t≤w,∃ y ∈ towerSpace φ pin msg (fun i => m-e*μ i) H D π l a w
      (131071+D.natDegree)
      (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
      (bdr t),y ∈ roof φ l a w (t+1) ∧ y≠0 := by
  have h₁ := archive_surplus hh hD hM.large hM.small hM.labels hp hf hc hM.meter hM.whole hM.extra
  have hr (t : ℕ) := roof_increment hφ (base_ne hh.prime.ne_zero)
    ((base_degree _).le.trans hM.meter.size) ((base_index _).le.trans hM.meter.width) l t
  simp_rw [base_degree,base_index] at hr
  exact sieve (project_faithful hφ hh) archive_le (roof_start φ l a w) (roof_mono φ l a w)
    (fun _ => roof_finite) (fun t _ => hr t)
    (fun P hP => project_cap φ (physically_le (archive_le hP))) ht h₁

end Pine71.Banner
end
end

/- AsterBannerAt71 -/
section
/-! An evaluated label coefficient inherits physical height, all grid contacts, and its rationally reduced height. -/
set_option maxHeartbeats 180000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Banner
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

variable {V : Submodule k (Form k)}

theorem label_power (z : k) (i j : ℕ) : atLabel z i (LV^j)=
    cc (Polynomial.C ((Polynomial.taylor z (Polynomial.X^j)).coeff i)) := by
  let g : k →+* Form k := (cc).comp Polynomial.C
  have h := Polynomial.coeff_map (p:=Polynomial.taylor z (Polynomial.X^j)) g i
  rw [Polynomial.map_taylor,Polynomial.map_pow,Polynomial.map_X] at h
  exact h

theorem label_mem (hp : P∈palette l V) (z : k) (i : ℕ) : atLabel z i P ∈ V := by
  obtain ⟨hd,hf⟩ := mem_palette.mp hp
  rw [P.as_sum_range_C_mul_X_pow,map_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [label_mul,label_power,mul_comm,←inner_smul]
  exact Submodule.smul_mem _ _ (hf j)

theorem label_height (hp : P ∈ retain H l a w d n r) (z : k) (i : ℕ) :
    ∃ A : Polynomial k,A≠0 ∧ ∃ G ∈ physical k a w w d (A.natDegree+n-r),
      H ∣ cc A*atLabel z i P-G := by
  obtain ⟨A,hA,h₁⟩ := hp
  obtain ⟨Q,hQ,F,hF⟩ := in_ceiling.mp h₁
  have he := congrArg (atLabel z i) hF
  rw [map_sub,label_mul,label_mul] at he
  exact ⟨A,hA,_,label_mem hQ z i,_,he⟩

theorem label_grid (hp : P ∈ archive pin msg μ H D π l a w d n) (z : k) (i : ℕ) :
    congruent pin msg μ H (atLabel z i P) :=
  (in_reserve.mp (label_mem (in_archive.mp hp).1 z i)).2

theorem label_pole {T : Type} [CommRing T] {φ : Form k →+* T}
    {A : Axis k} {g₀ : Polynomial k} {z : k}
    (hr : A.residue D z g₀) (ht : φ (cc D) ∣ φ (xx 0)-φ (cc g₀))
    (hp : P ∈ archive pin msg μ H D (A.swap l) l a w d n) (i : ℕ) :
    ∃ G,φ (cc D)^(a-i) ∣ φ (cc (A.determinant^l)*atLabel z i P-H*G) := by
  obtain ⟨Q,hQ,hc⟩ := (in_archive.mp hp).2
  exact Axis.pull hr ht (physically_le (archive_le hp)) (in_rack.mp hQ).1 hc i

end Pine71.Banner
end
end

/- AsterSprigBound71 -/
section
/-! Signed degree bounds permit a negative offset after dividing by the hit locator. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {g : ℕ} {A B P D W : Polynomial k} {L M : ℤ}

def Under (L : ℤ) (A : Polynomial k) := A≠0 → (A.natDegree:ℤ)≤L

namespace Under

theorem zero (L : ℤ) : Under L (0 : Polynomial k) := fun h => (h rfl).elim

theorem mono (hA : Under L A) (hh : L≤M) : Under M A := fun hn => (hA hn).trans hh

theorem add (hA : Under L A) (hB : Under L B) : Under L (A+B) := by
  by_cases ha : A=0
  · rwa [ha,zero_add]
  by_cases hb : B=0
  · rwa [hb,add_zero]
  intro _
  have hh := Polynomial.natDegree_add_le A B
  have := hA ha
  have := hB hb
  omega

theorem neg (hA : Under L A) : Under L (-A) := by
  intro hn
  rw [Polynomial.natDegree_neg]
  exact hA (neg_ne_zero.mp hn)

theorem mul (hA : Under L A) (hB : Under M B) : Under (L+M) (A*B) := by
  intro hn
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hn
  rw [Polynomial.natDegree_mul ha hb,Nat.cast_add]
  exact add_le_add (hA ha) (hB hb)

theorem cancel (ha : A ≠ 0) (h : Under L (A*B)) : Under (L-A.natDegree) B := by
  intro hb
  have he := h (mul_ne_zero ha hb)
  rw [Polynomial.natDegree_mul ha hb] at he
  omega

theorem sum {ι : Type} {s : Finset ι} {f : ι → Polynomial k}
    (hh : ∀ i ∈ s,Under L (f i)) : Under L (∑ i∈s,f i) := by
  induction s using Finset.cons_induction with
  | empty => rw [sum_empty];exact zero _
  | cons i s hi ih =>
    rw [sum_cons]
    simp only [forall_mem_cons] at hh
    exact hh.1.add (ih hh.2)

end Under

def Slope (g : ℕ) (L : ℤ) (F : Form k) :=
  ∀ x : Shape,Under (L+g*(x.degree:ℤ)) (F.coeff x)

theorem slope_nat : Slope g h F ↔ TiltBound g h F := by
  constructor
  · intro he x
    by_cases hx : F.coeff x = 0
    · rw [hx,Polynomial.natDegree_zero];exact Nat.zero_le _
    exact_mod_cast he x hx
  intro he x _
  exact_mod_cast he x

namespace Slope

theorem mono (hf : Slope g L F) (hh : L≤M) : Slope g M F :=
  fun x => (hf x).mono (add_le_add_left hh _)

theorem add (hf : Slope g L F) (ht : Slope g L G) : Slope g L (F+G) := by
  intro x
  rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
  exact (hf x).add (ht x)

theorem neg (hf : Slope g L F) : Slope g L (-F) := by
  intro x
  rw [MvPolynomial.coeff_neg]
  exact (hf x).neg

theorem mul (hf : Slope g L F) (ht : Slope g M G) : Slope g (L+M) (F*G) := by
  intro x
  rw [MvPolynomial.coeff_mul]
  apply Under.sum
  rintro ⟨i,j⟩ hij
  have he : i+j=x := mem_antidiagonal.mp hij
  subst x
  rw [map_add,Nat.cast_add,mul_add]
  exact ((hf i).mul (ht j)).mono (by omega)

theorem cancel (ha : A≠0) (hf : Slope g L (cc A*F)) :
    Slope g (L-A.natDegree) F := by
  intro x
  have hx := hf x
  rw [MvPolynomial.coeff_C_mul] at hx
  exact (Under.cancel ha hx).mono (by omega)

theorem zero (g : ℕ) (L : ℤ) : Slope g L (0:Form k) := by
  intro x
  rw [MvPolynomial.coeff_zero]
  exact Under.zero _

end Slope
end Pine71.Sprig
end
end

/- AsterSprigCorrection71 -/
section
/-! Finite polynomial correction for an implicit equation with normalized linear term. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {g : ℕ} {A B P D W : Polynomial k} {L M : ℤ}

def Deep (n : ℕ) (F : Form k) := F ∈ idealOfVars Coord (Polynomial k)^n

theorem deep_iff : Deep n F ↔ ∀ x : Shape,x.degree<n → F.coeff x=0 :=
  mem_pow_idealOfVars_iff' ..

theorem deep_one : Deep 1 F ↔ constantCoeff F=0 := by
  rw [deep_iff]
  constructor
  · intro he
    exact he 0 (by simp)
  intro he x hx
  have hz : x=0 := (Finsupp.degree_eq_zero_iff x).mp (by omega)
  subst x
  exact he

theorem Deep.mul (hF : Deep m F) (hG : Deep n G) : Deep (m+n) (F*G) := by
  rw [Deep,pow_add]
  exact Ideal.mul_mem_mul hF hG

theorem Deep.right (hF : Deep n F) (G : Form k) : Deep n (F*G) :=
  Ideal.mul_mem_right _ _ hF

theorem Deep.left (hF : Deep n F) (G : Form k) : Deep n (G*F) :=
  Ideal.mul_mem_left _ _ hF

theorem Deep.cc (hF : Deep n F) (hn : 0<n) : constantCoeff F=0 :=
  deep_iff.mp hF 0 (by simpa)

theorem Slope.sub (hF : Slope g L F) (hG : Slope g L G) : Slope g L (F-G) := by
  rw [sub_eq_add_neg]
  exact hF.add hG.neg

theorem Slope.quad (hF : Slope g (-L) F) (hG : Slope g 0 G)
    (hH : Slope g L H) (hQ : Slope g (-L) Q) :
    Slope g (-L) (F+G*Q+H*Q^2) := by
  rw [sq,←mul_assoc]
  refine (hF.add ((hG.mul hQ).mono (by omega))).add ?_
  exact ((hH.mul hQ).mul hQ).mono (by omega)

theorem correct (hf : constantCoeff F=0) (hg : constantCoeff G=1)
    (hF : Slope g (-L) F) (hG : Slope g 0 G) (hH : Slope g L H) (n : ℕ) :
    ∃ Q : Form k,constantCoeff Q=0 ∧ Slope g (-L) Q ∧ Deep (n+1) (F+G*Q+H*Q^2) := by
  induction n with
  | zero =>
    refine ⟨0,map_zero _,Slope.zero _ _,deep_one.mpr ?_⟩
    simp [hf]
  | succ n ih =>
    obtain ⟨Q,hq,hQ,h⟩ := ih
    let V := F+G*Q+H*Q^2
    have hv : constantCoeff V=0 := h.cc (Nat.succ_pos _)
    refine ⟨Q-V,by rw [map_sub,hq,hv,sub_zero],hQ.sub (hF.quad hG hH hQ),?_⟩
    have hx : Deep 1 (1-G-2*H*Q+H*V) := by
      rw [deep_one]
      simp [hq,hg,hv]
    have he : F+G*(Q-V)+H*(Q-V)^2=V*(1-G-2*H*Q+H*V) := by unfold V;ring
    rw [he]
    exact h.mul hx

end Pine71.Sprig
end
end

/- AsterSprigDial71 -/
section
/-! Scale the perturbation parameters by a power of the normalized separant. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {g : ℕ} {A B P D W : Polynomial k} {L M : ℤ}

def dial (A : Polynomial k) : Form k →ₐ[Polynomial k] Form k :=
  aeval fun i : Coord => cc A*xx i

theorem dial_var (A : Polynomial k) (i : Coord) : dial A (xx i)=cc A*xx i := aeval_X ..

theorem dial_mon (A : Polynomial k) (x : Shape) (P : Polynomial k) :
    dial A (monomial x P) = monomial x (A^x.degree*P) := by
  rw [←C_mul_monomial,monomial_eq,Finsupp.prod_fintype _ _ (by simp),map_mul,
    algHom_C,algebraMap_eq,map_prod]
  simp_rw [map_pow (dial A),dial_var,mul_pow]
  rw [prod_mul_distrib,Finset.prod_pow_eq_pow_sum,map_pow,deg_eq]
  rw [show ∑ i,x i=x 0+x 1+x 2+x 3 by simp [Fin.sum_univ_succ,add_assoc]]
  ring

theorem dial_coeff (A : Polynomial k) (F : Form k) (x : Shape) :
    (dial A F).coeff x=A^x.degree*F.coeff x := by
  conv => lhs;rw [F.as_sum,map_sum,MvPolynomial.coeff_sum]
  simp_rw [dial_mon,MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split
  · rfl
  next h => rw [notMem_support_iff.mp h,mul_zero]

def shave (A : Polynomial k) (e c : ℕ) (F : Form k) :=
  ∑ x ∈ F.support,monomial x (A^(e*x.degree-c)*F.coeff x)

theorem shave_coeff (A : Polynomial k) (e c : ℕ) (F : Form k) (x : Shape) :
    (shave A e c F).coeff x=A^(e*x.degree-c)*F.coeff x := by
  rw [shave,MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split
  · rfl
  next h => rw [notMem_support_iff.mp h,mul_zero]

theorem shave_origin (A : Polynomial k) (e c : ℕ) (F : Form k) :
    constantCoeff (shave A e c F)=constantCoeff F := by
  change (shave A e c F).coeff 0=F.coeff 0
  rw [shave_coeff,map_zero,mul_zero,Nat.zero_sub,pow_zero,one_mul]

theorem degree_cut (hc : c≤e) (hf : c=0 ∨ constantCoeff F=0) (hx : F.coeff x≠0) :
    c ≤ e*x.degree := by
  rcases hf with rfl|hf
  · exact Nat.zero_le _
  have hh : x.degree ≠ 0 := fun he => hx (by rw [(Finsupp.degree_eq_zero_iff x).mp he];exact hf)
  exact hc.trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hh))

theorem shave_eq (A : Polynomial k) (hc : c≤e) (hf : c=0 ∨ constantCoeff F=0) :
    dial (A^e) F=cc (A^c)*shave A e c F := by
  ext x : 1
  rw [dial_coeff,MvPolynomial.coeff_C_mul,shave_coeff,←pow_mul,←mul_assoc,←pow_add]
  by_cases hx : F.coeff x=0
  · rw [hx,mul_zero,mul_zero]
  rw [Nat.add_sub_of_le (degree_cut hc hf hx)]

end Pine71.Sprig
end
end

/- AsterSprigRate71 -/
section
/-! The normalization saves exactly one separant on the linear term and e on the constant term. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {g : ℕ} {A B P D W : Polynomial k} {L M : ℤ}
variable {δ ε γ : ℕ}

theorem shave_rate (hA : A.natDegree≤δ) (hF : Slope g L F)
    (hc : c≤e) (hf : c=0 ∨ constantCoeff F=0) :
    Slope (g+e*δ) (L-(c:ℤ)*δ) (shave A e c F) := by
  intro x hx
  rw [shave_coeff] at hx ⊢
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hx
  rw [Polynomial.natDegree_mul h₁ h₂,Polynomial.natDegree_pow,Nat.cast_add]
  have h₃ := Nat.mul_le_mul_left (e*x.degree-c) hA
  have h₄ := degree_cut hc hf h₂
  refine (add_le_add (Int.ofNat_le.mpr h₃) (hF x h₂)).trans ?_
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub h₄]
  apply le_of_eq
  ring

theorem dial_rate (hA : A.natDegree≤δ) (hF : Slope g L F) (e : ℕ) :
    Slope (g+e*δ) L (dial (A^e) F) := by
  rw [shave_eq A (Nat.zero_le e) (Or.inl rfl),pow_zero,map_one,one_mul]
  simpa using shave_rate hA hF (Nat.zero_le e) (Or.inl rfl)

theorem origin_bound (hF : Slope g δ F) : (constantCoeff F).natDegree≤δ := by
  exact (slope_nat.mp hF 0).trans (by simp)

theorem normalize_linear (hG : Slope g δ G) (he : 1≤e) :
    ∃ R : Form k,constantCoeff R=1 ∧ Slope (g+e*δ) 0 R ∧
      dial (constantCoeff G^e) G=cc (constantCoeff G)*R := by
  let A := constantCoeff G
  have hA := origin_bound hG
  have hc : Slope g δ (cc A) := slope_nat.mpr (TiltBound.const hA g)
  have h₀ : constantCoeff (G-cc A)=0 := by simp [A]
  let T := shave A e 1 (G-cc A)
  refine ⟨1+T,?_,?_,?_⟩
  · rw [map_add,map_one,show constantCoeff T=_ from shave_origin ..,h₀,add_zero]
  · have h₁ : Slope (g+e*δ) 0 (1:Form k) := by
      simpa using slope_nat.mpr (TiltBound.num (k:=k) (g+e*δ) 1)
    have h₂ := shave_rate hA (hG.sub hc) he (Or.inr h₀)
    exact h₁.add (by simpa [T,A] using h₂)
  have hx := shave_eq A he (Or.inr h₀)
  rw [map_sub,algHom_C,algebraMap_eq,pow_one] at hx
  rw [mul_add,mul_one,add_comm]
  exact sub_eq_iff_eq_add.mp hx

end Pine71.Sprig
end
end

/- AsterSprigSolve71 -/
section
/-! Solve the scaled equation to arbitrary finite order at the full linear or quadratic rate. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {g : ℕ} {A B P D W : Polynomial k} {L M : ℤ}
variable {δ ε γ : ℕ}

theorem solve_mul (F G H Q : Form k) (A : Polynomial k) (he : e=0 ∧ H=0 ∨ e=1) :
    cc (A^(e+1))*F+(cc A*G)*(cc (A^e)*Q)+H*(cc (A^e)*Q)^2 =
      cc (A^(e+1))*(F+G*Q+H*Q^2) := by
  rcases he with ⟨rfl,rfl⟩|rfl
  · simp;ring
  rw [map_pow,map_pow]
  ring

theorem solve_aux (hF : Slope g ((δ:ℤ)-γ) F) (hf : constantCoeff F=0)
    (hG : Slope g δ G) (hH : Slope g ((γ:ℤ)+e*δ) H)
    (he : e=0 ∧ H=0 ∨ e=1) (hA : A=constantCoeff G) (n : ℕ) :
    ∃ Q : Form k,constantCoeff Q=0 ∧ Slope (g+(e+1)*δ) (-(γ:ℤ)) Q ∧
      Deep (n+1) (dial (A^(e+1)) F+dial (A^(e+1)) G*Q+dial (A^(e+1)) H*Q^2) := by
  have ha : A.natDegree≤δ := hA.symm ▸ origin_bound hG
  let L' : ℤ := γ+e*δ
  let U := shave A (e+1) (e+1) F
  have hu : constantCoeff U=0 := (shave_origin ..).trans hf
  have hU : Slope (g+(e+1)*δ) (-L') U := by
    have hx := shave_rate ha hF (le_rfl : e+1≤e+1) (Or.inr hf)
    apply hx.mono
    unfold L'
    push_cast
    linarith
  obtain ⟨V,hv,hV,hy⟩ := normalize_linear hG (show 1≤e+1 by omega)
  rw [←hA] at hy
  obtain ⟨Q,hq,hQ,h⟩ := correct hu hv hU hV (dial_rate ha hH (e+1)) n
  refine ⟨cc (A^e)*Q,by rw [map_mul,hq,mul_zero],?_,?_⟩
  · have hb : (A^e).natDegree≤e*δ := by
      rw [Polynomial.natDegree_pow]
      exact Nat.mul_le_mul_left _ ha
    have hz := slope_nat.mpr (TiltBound.const hb (g+(e+1)*δ))
    refine (hz.mul hQ).mono ?_
    unfold L'
    push_cast
    linarith
  have hh : e=0 ∧ dial (A^(e+1)) H=0 ∨ e=1 := by
    rcases he with ⟨he,hz⟩|he
    · exact Or.inl ⟨he,by rw [hz,map_zero]⟩
    exact Or.inr he
  rw [shave_eq A (le_rfl : e+1≤e+1) (Or.inr hf),hy,solve_mul _ _ _ _ _ hh]
  exact h.left _

theorem solve (hF : Slope g ((δ:ℤ)-γ) F) (hf : constantCoeff F=0)
    (hG : Slope g δ G) (hH : Slope g ((γ:ℤ)+δ) H)
    (he : e=1 ∧ H=0 ∨ e=2) (hA : A=constantCoeff G) (n : ℕ) :
    ∃ Q : Form k,constantCoeff Q=0 ∧ Slope (g+e*δ) (-(γ:ℤ)) Q ∧
      Deep (n+1) (dial (A^e) F+dial (A^e) G*Q+dial (A^e) H*Q^2) := by
  rcases he with ⟨rfl,rfl⟩|rfl
  · exact solve_aux (e:=0) hF hf hG (Slope.zero _ _) (Or.inl ⟨rfl,rfl⟩) hA n
  exact solve_aux (e:=1) hF hf hG (by simpa using hH) (Or.inr rfl) hA n

end Pine71.Sprig
end
end

/- AsterSprigTaylor71 -/
section
/-! An exact second-order Taylor identity in the highest derivative. Twice the expression avoids divisions. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {g : ℕ} {A B P D W : Polynomial k} {L M : ℤ}

def raise (v : Coord → Form k) (F : Form k) : Coord → Form k :=
  ![v 0,v 1,v 2,v 3+F]

def bottom (x : Shape) (P : Polynomial k) :=
  cc P*xx 0^x 0*xx 1^x 1*xx 2^x 2

theorem bottom_der (x : Shape) (P : Polynomial k) : pderiv 3 (bottom x P)=0 := by
  simp [bottom,pderiv_X]

theorem bottom_fix (x : Shape) (P : Polynomial k) (v : Coord → Form k) (F : Form k) :
    aeval (raise v F) (bottom x P)=aeval v (bottom x P) := by
  simp [bottom,raise]

theorem top_taylor (hF : pderiv 3 F=0)
    (v : Coord → Form k) (Q : Form k) (hf : aeval (raise v Q) F=aeval v F)
    (hi : i≤2) :
    2*aeval (raise v Q) (F*xx 3^i)=2*aeval v (F*xx 3^i)+
      (2*aeval v (pderiv 3 (F*xx 3^i)))*Q+
      aeval v (pderiv 3 (pderiv 3 (F*xx 3^i)))*Q^2 := by
  simp [raise] at hf
  interval_cases i <;> simp [sq,hF,raise,hf] <;> ring

theorem mono_taylor (x : Shape) (P : Polynomial k) (v : Coord → Form k) (Q : Form k)
    (hi : x 3≤2) :
    2*aeval (raise v Q) (monomial x P)=2*aeval v (monomial x P)+
      (2*aeval v (pderiv 3 (monomial x P)))*Q+
      aeval v (pderiv 3 (pderiv 3 (monomial x P)))*Q^2 := by
  rw [mono_eq]
  exact top_taylor (bottom_der x P) v Q (bottom_fix x P v Q) hi

theorem quadratic (hh : Raw.index H≤8) (v : Coord → Form k) (Q : Form k) :
    2*aeval (raise v Q) H=2*aeval v H+
      (2*aeval v (pderiv 3 H))*Q+
      aeval v (pderiv 3 (pderiv 3 H))*Q^2 := by
  rw [H.as_sum]
  simp only [map_sum,mul_sum,sum_mul,←sum_add_distrib]
  refine sum_congr rfl fun x hx => mono_taylor x _ v Q ?_
  have h₀ : ord x ≤8 := (Finset.le_sup (f:=Finsupp.weight Fin.val) hx).trans hh
  rw [ord_eq] at h₀
  omega

theorem second_zero (hh : Raw.index H≤5) : pderiv 3 (pderiv 3 H)=0 := by
  rw [H.as_sum,map_sum,map_sum]
  refine sum_eq_zero fun x hx => ?_
  have h₀ : ord x ≤5 := (Finset.le_sup (f:=Finsupp.weight Fin.val) hx).trans hh
  rw [ord_eq] at h₀
  have he : x 3=0 ∨ x 3=1 := by omega
  rw [mono_eq]
  change pderiv 3 (pderiv 3 (bottom x (H.coeff x)*xx 3^x 3))=0
  rcases he with he|he <;> simp [he,bottom_der]

end Pine71.Sprig
end
end

/- AsterSprigBundle71 -/
section
/-! A single polynomial recording all local contact orders at the designated hits. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {g : ℕ} {A B P D W : Polynomial k} {L M : ℤ}
variable {δ ε γ : ℕ}

variable {ι : Type} {pin msg : ι → k}
variable {J : Finset ι} {μ : ι → ℕ} {Z₀ : Polynomial k}

def bundle (pin : ι → k) (J : Finset ι) (μ : ι → ℕ) :=
  ∏ i ∈ J,localX (pin i)^μ i

theorem bundle_monic (pin : ι → k) (J : Finset ι) (μ : ι → ℕ) :
    (bundle pin J μ).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ => (Polynomial.monic_X_sub_C _).pow _

theorem bundle_degree (pin : ι → k) (J : Finset ι) (μ : ι → ℕ) :
    (bundle pin J μ).natDegree=∑ i ∈ J,μ i := by
  rw [bundle,Polynomial.natDegree_prod_of_monic _ _
    (fun i _ => (Polynomial.monic_X_sub_C _).pow _)]
  simp [localX,Polynomial.natDegree_pow]

theorem bundle_dvd (hi : Function.Injective pin)
    (hx : ∀ i ∈ J,localX (pin i)^μ i ∣ P) : bundle pin J μ ∣ P :=
  prod_dvd_of_coprime (fun _ _ _ _ he =>
    (Polynomial.pairwise_coprime_X_sub_C hi he).pow_left.pow_right) hx

theorem bundle_form (hi : Function.Injective pin)
    (hx : ∀ i ∈ J,lineX (pin i)^μ i ∣ F) : cc (bundle pin J μ) ∣ F := by
  rw [C_dvd_iff_dvd_coeff]
  refine fun x => bundle_dvd hi fun i hj => ?_
  have he := hx i hj
  rw [lineX,←map_pow,C_dvd_iff_dvd_coeff] at he
  exact he x

theorem local_factor {i : ι} (hi : i∈J) : localX (pin i) ∣ locator pin J :=
  dvd_prod_of_mem _ hi

theorem locator_contact (hi : Function.Injective pin)
    (hf : ∀ i ∈ J,lineX (pin i)^(μ i-j) ∣ F) :
    cc (bundle pin J μ) ∣ cc ((locator pin J)^j)*F := by
  apply bundle_form hi
  intro i hj
  have hx : lineX (pin i)^j ∣ cc ((locator pin J)^j) := by
    rw [map_pow]
    exact pow_dvd_pow_of_dvd (map_dvd cc (local_factor hj)) _
  have hd := mul_dvd_mul hx (hf i hj)
  rw [←pow_add] at hd
  exact (pow_dvd_pow _ (by omega)).trans hd

theorem Slope.twice (hf : Slope g L F) : Slope g L (2*F) := by
  rw [two_mul]
  exact hf.add hf

theorem strip_rate (hi : Function.Injective pin)
    (hf : ∀ i ∈ J,lineX (pin i)^(μ i-j) ∣ F) (hF : TiltBound g h F) :
    ∃ Q : Form k,cc (bundle pin J μ)*Q=cc ((locator pin J)^j)*F ∧
      Slope g ((j:ℤ)*J.card+h-↑(∑ i∈J,μ i)) Q := by
  obtain ⟨Q,hq⟩ := locator_contact hi hf
  refine ⟨Q,hq.symm,?_⟩
  have hl : ((locator pin J)^j).natDegree ≤ j*J.card := by
    rw [Polynomial.natDegree_pow,locator_degree]
  have he := slope_nat.mpr ((TiltBound.const hl g).mul hF)
  rw [hq] at he
  have hx := Slope.cancel (bundle_monic ..).ne_zero he
  rwa [bundle_degree,Nat.cast_add,Nat.cast_mul] at hx

end Pine71.Sprig
end
end

/- AsterSprigHit71 -/
section
/-! Regular hit data and the constant term of the perturbed physical substitution. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {g : ℕ} {A B P D W : Polynomial k} {L M : ℤ}
variable {δ ε γ : ℕ}

variable {ι : Type} {pin msg : ι → k}
variable {J : Finset ι} {μ : ι → ℕ} {Z₀ : Polynomial k}

theorem perturb_origin (P Z₀ : Polynomial k) (i : Coord) :
    constantCoeff (perturb P Z₀ i)=state P i := by
  rw [perturb,Pi.add_apply,arc_eq]
  fin_cases i <;> simp

theorem trial_origin (P Z₀ : Polynomial k) (F : Form k) :
    constantCoeff (aeval (perturb P Z₀) F)=eval (state P) F := by
  induction F using MvPolynomial.induction_on with
  | C p => rw [aeval_C,algebraMap_eq,constantCoeff_C,eval_C]
  | add F G h₁ h₂ => rw [map_add,map_add,map_add,h₁,h₂]
  | mul_X F i ih => rw [map_mul,map_mul,map_mul,ih,aeval_X,perturb_origin,eval_X]

theorem second_cost (h : pderiv 3 (pderiv 3 F)≠0) (d : ℕ) :
    altitude d (pderiv 3 (pderiv 3 F))+2*d ≤ altitude d F := by
  have h₁ := partial_height 3 h d
  have h₂ := partial_height 3 (show pderiv 3 F≠0 from fun he => h (by rw [he,map_zero])) d
  omega

structure Hit (pin msg : ι → k) (J : Finset ι) (μ : ι → ℕ) (H : Form k)
    (P Z₀ : Polynomial k) (d γ δ g : ℕ) : Prop where
  inj : Function.Injective pin
  count : J.card=d+γ
  degree : P.natDegree≤d
  reach : Z₀.natDegree≤d+g
  hits : ∀ i ∈ J,P.eval (pin i)=msg i
  zero : ∀ i ∈ J,Z₀.eval (pin i)=0
  contact : ∀ i,Precision (pin i) (msg i) H (μ i)
  mass : (∑ i ∈ J,μ i)+δ=altitude d H+γ
  vanish : eval (state P) H=0
  regular : eval (state P) (pderiv 3 H)≠0

namespace Hit
variable [CharP k 2130706433] (ctx : Hit pin msg J μ H P Z₀ d γ δ g)
include ctx

theorem cut (hf : ∀ i,lineX (pin i)^(μ i-j) ∣ tube (pin i) (msg i) F)
    (ht : F≠0 → altitude d F+j*d ≤ altitude d H) :
    ∃ Q : Form k,cc (bundle pin J μ)*Q=cc ((locator pin J)^j)*aeval (perturb P Z₀) F ∧
      Slope g ((δ:ℤ)-γ+j*γ) Q ∧ (F=0 → Q=0) := by
  by_cases he : F=0
  · exact ⟨0,by rw [he,map_zero,mul_zero,mul_zero],Slope.zero _ _,fun _ => rfl⟩
  have hx (i) (hi : i ∈ J) := perturb_pass (ctx.hits i hi) (ctx.zero i hi) (hf i)
  obtain ⟨Q,hq,hQ⟩ := strip_rate ctx.inj hx (perturb_total ctx.degree ctx.reach le_rfl)
  refine ⟨Q,hq,hQ.mono ?_,fun hz => (he hz).elim⟩
  have hh := ht he
  have hs := ctx.mass
  rw [ctx.count,Nat.cast_add,mul_add]
  have hh' := Int.ofNat_le.mpr hh
  rw [Nat.cast_add,Nat.cast_mul] at hh'
  omega

end Hit
end Pine71.Sprig
end
end

/- AsterSprigNormalize71 -/
section
/-! The three normalized coefficients after factoring out every hit multiplicity. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {g : ℕ} {A B P D W : Polynomial k} {L M : ℤ}
variable {δ ε γ : ℕ}

variable {ι : Type} {pin msg : ι → k}
variable {J : Finset ι} {μ : ι → ℕ} {Z₀ : Polynomial k}

theorem two_unit [CharP k 2130706433] {T : Type} [CommRing T] (φ : Polynomial k →+* T) :
    IsUnit (2:T) :=
  isUnit_of_dvd_unit ⟨3,by norm_num⟩ (six_unit φ)

namespace Hit
variable [CharP k 2130706433] (ctx : Hit pin msg J μ H P Z₀ d γ δ g)
include ctx

theorem low : ∃ F : Form k,cc (bundle pin J μ)*F=2*aeval (perturb P Z₀) H ∧
    Slope g ((δ:ℤ)-γ) F ∧ constantCoeff F=0 := by
  obtain ⟨F,hf,hF,_⟩ := ctx.cut (j:=0) (F:=H)
    (fun i => (ctx.contact i).divides) (fun _ => by simp)
  rw [pow_zero,map_one,one_mul] at hf
  have hx := congrArg constantCoeff hf
  rw [map_mul,constantCoeff_C,trial_origin,ctx.vanish] at hx
  have he := (mul_eq_zero.mp hx).resolve_left (bundle_monic pin J μ).ne_zero
  exact ⟨2*F,by rw [mul_left_comm,hf],by simpa using hF.twice,by rw [map_mul,he,mul_zero]⟩

theorem middle : ∃ G : Form k,cc (bundle pin J μ)*G=
    2*(cc (locator pin J)*aeval (perturb P Z₀) (pderiv 3 H)) ∧
    Slope g δ G ∧ constantCoeff G≠0 := by
  obtain ⟨G,hg,hG,_⟩ := ctx.cut (j:=1) (F:=pderiv 3 H)
    (fun i => partial_drop (ctx.contact i).divides)
    (fun hh => by rw [one_mul];exact partial_height _ hh d)
  rw [pow_one] at hg
  have hx := congrArg constantCoeff hg
  rw [map_mul,map_mul,constantCoeff_C,constantCoeff_C,trial_origin] at hx
  have he : constantCoeff G ≠0 := by
    intro hz
    rw [hz,mul_zero] at hx
    exact mul_ne_zero (locator_ne _ _) ctx.regular hx.symm
  refine ⟨2*G,by rw [mul_left_comm,hg],?_,?_⟩
  · apply hG.twice.mono
    simp
  rw [map_mul,map_ofNat]
  exact mul_ne_zero (two_unit (RingHom.id (Polynomial k))).ne_zero he

theorem high : ∃ F : Form k,cc (bundle pin J μ)*F=
    cc ((locator pin J)^2)*aeval (perturb P Z₀) (pderiv 3 (pderiv 3 H)) ∧
    Slope g ((γ:ℤ)+δ) F ∧ (Raw.index H≤5 → F=0) := by
  have hp (i : ι) : lineX (pin i)^(μ i-2) ∣ tube (pin i) (msg i) (pderiv 3 (pderiv 3 H)) := by
    have hx := partial_drop (partial_drop (ctx.contact i).divides)
    rw [Nat.sub_sub] at hx
    exact hx
  obtain ⟨F,hf,hF,he⟩ := ctx.cut hp (fun hh => second_cost hh d)
  exact ⟨F,hf,hF.mono (by push_cast;omega),fun h => he (second_zero h)⟩

end Hit
end Pine71.Sprig
end
end

/- AsterSprigScaled71 -/
section
/-! The corrected arc and the exact identity linking the normalized and unnormalized equations. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {g : ℕ} {A B P D W : Polynomial k} {L M : ℤ}
variable {δ ε γ : ℕ}

variable {ι : Type} {pin msg : ι → k}
variable {J : Finset ι} {μ : ι → ℕ} {Z₀ : Polynomial k}

def motion (P Z₀ A : Polynomial k) : Coord → Form k := fun i => dial A (perturb P Z₀ i)

def corrected (P Z₀ A W : Polynomial k) (Q : Form k) :=
  raise (motion P Z₀ A) (cc W*Q)

theorem motion_eval (P Z₀ A : Polynomial k) (F : Form k) :
    aeval (motion P Z₀ A) F=dial A (aeval (perturb P Z₀) F) := by
  induction F using MvPolynomial.induction_on with
  | C p => rw [aeval_C,aeval_C,algebraMap_eq,algHom_C,algebraMap_eq]
  | add F G h₁ h₂ => rw [map_add,map_add,map_add,h₁,h₂]
  | mul_X F i ih => rw [map_mul,map_mul,map_mul,ih,aeval_X,aeval_X];rfl

theorem cleared (hh : Raw.index H≤8)
    (hf : cc B*F=2*aeval (perturb P Z₀) H)
    (hg : cc B*G=2*(cc W*aeval (perturb P Z₀) (pderiv 3 H)))
    (hr : cc B*R=cc (W^2)*aeval (perturb P Z₀) (pderiv 3 (pderiv 3 H)))
    (A : Polynomial k) (Q : Form k) :
    2*aeval (corrected P Z₀ A W Q) H =
      cc B*(dial A F+dial A G*Q+dial A R*Q^2) := by
  have h₁ := congrArg (dial A) hf
  have h₂ := congrArg (dial A) hg
  have h₃ := congrArg (dial A) hr
  simp only [map_mul,map_ofNat,algHom_C,algebraMap_eq,map_pow] at h₁ h₂ h₃
  rw [corrected,quadratic hh]
  simp only [motion_eval]
  rw [mul_add (cc B),mul_add (cc B),←mul_assoc (cc B),←mul_assoc (cc B),
    h₁,h₂,h₃]
  ring

theorem deep_two [CharP k 2130706433] (hf : Deep n (2*F)) : Deep n F := by
  obtain ⟨u,hu⟩ := (two_unit (cc)).exists_left_inv
  have hx := hf.left u
  rwa [←mul_assoc,hu,one_mul] at hx

end Pine71.Sprig
end
end

/- AsterSprigLift71 -/
section
/-! At each regular hit set, a polynomial chart of arbitrary finite precision exists. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {g : ℕ} {A B P D W : Polynomial k} {L M : ℤ}
variable {δ ε γ : ℕ}

variable {ι : Type} {pin msg : ι → k}
variable {J : Finset ι} {μ : ι → ℕ} {Z₀ : Polynomial k}

structure Lift (P Z₀ W : Polynomial k) (H : Form k) (γ g p n : ℕ)
    (A : Polynomial k) (Q : Form k) : Prop where
  ne : A≠0
  height : A.natDegree≤p
  zero : constantCoeff Q=0
  slope : Slope (g+p) (-(γ:ℤ)) Q
  depth : Deep (n+1) (aeval (corrected P Z₀ A W Q) H)

namespace Hit
variable [CharP k 2130706433] (ctx : Hit pin msg J μ H P Z₀ d γ δ g)
include ctx

theorem lift (hh : Raw.index H≤8) (he : e=1 ∧ Raw.index H≤5 ∨ e=2) (n : ℕ) :
    ∃ A Q,Lift P Z₀ (locator pin J) H γ g (e*δ) n A Q := by
  obtain ⟨F,hf,hF,hf₀⟩ := ctx.low
  obtain ⟨G,hg,hG,hg₀⟩ := ctx.middle
  obtain ⟨R,hr,hR,hr₀⟩ := ctx.high
  have he' : e=1 ∧ R=0 ∨ e=2 := he.imp_left fun h => ⟨h.1,hr₀ h.2⟩
  obtain ⟨Q,hq,hQ,h⟩ := solve hF hf₀ hG hR he' rfl n
  refine ⟨constantCoeff G^e,Q,pow_ne_zero _ hg₀,?_,hq,hQ,?_⟩
  · rw [Polynomial.natDegree_pow]
    exact Nat.mul_le_mul_left _ (origin_bound hG)
  apply deep_two
  rw [cleared hh hf hg hr]
  exact h.left _

end Hit

theorem dial_tilt (hA : A.natDegree≤p) (hF : TiltBound g d F) : TiltBound (g+p) d (dial A F) := by
  simpa using slope_nat.mp (dial_rate hA (slope_nat.mpr hF) 1)

theorem motion_height (hp : P.natDegree≤d) (hz : Z₀.natDegree≤d+g)
    (ha : A.natDegree≤p) (i : Coord) : TiltBound (g+p) d (motion P Z₀ A i) :=
  dial_tilt ha (perturb_height hp hz i)

theorem Lift.height_top (hx : Lift P Z₀ W H γ g p n A Q) (hw : W.natDegree≤d+γ) :
    TiltBound (g+p) d (cc W*Q) := by
  refine slope_nat.mp ?_
  have he := (slope_nat.mpr (TiltBound.const hw (g+p))).mul hx.slope
  exact he.mono (by push_cast;omega)

theorem Lift.height_all (hx : Lift P Z₀ W H γ g p n A Q) (hp : P.natDegree≤d)
    (hz : Z₀.natDegree≤d+g) (hw : W.natDegree≤d+γ) (i : Coord) :
    TiltBound (g+p) d (corrected P Z₀ A W Q i) := by
  have ht := motion_height hp hz hx.height
  fin_cases i
  · exact ht 0
  · exact ht 1
  · exact ht 2
  · exact (ht 3).add (hx.height_top hw)

end Pine71.Sprig
end
end

/- AsterSprigTrial71 -/
section
/-! Trial substitution preserves the full grid chart and the pole residue. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {g : ℕ} {A B P D W : Polynomial k} {L M : ℤ}
variable {δ ε γ : ℕ}

variable {ι : Type} {pin msg : ι → k}
variable {J : Finset ι} {μ : ι → ℕ} {Z₀ : Polynomial k}

theorem raise_moves {v : Coord → Form k} (hv : moves (lineX α) (cc (Polynomial.C β)) v)
    (hf : lineX α ∣ F) : moves (lineX α) (cc (Polynomial.C β)) (raise v F) := by
  have he : Contact.defect (lineX α) (cc (Polynomial.C β)) (raise v F)=
      Contact.defect (lineX α) (cc (Polynomial.C β)) v-(lineX α)^3*F := by
    simp only [Contact.defect,raise,Matrix.cons_val]
    ring
  rw [moves,he]
  refine dvd_sub hv ?_
  rw [pow_succ]
  exact mul_dvd_mul_left _ hf

theorem motion_moves (hp : P.eval α=β) (hz : Z₀.eval α=0) (A : Polynomial k) :
    moves (lineX α) (cc (Polynomial.C β)) (motion P Z₀ A) := by
  have hh := (perturb_moves hp hz).map (dial A).toRingHom
  change moves (dial A (lineX α)) (dial A (cc (Polynomial.C β))) (motion P Z₀ A) at hh
  rwa [lineX,algHom_C,algHom_C,algebraMap_eq] at hh

theorem corrected_moves (hp : P.eval α=β) (hz : Z₀.eval α=0)
    (hw : localX α ∣ W) (A : Polynomial k) (Q : Form k) :
    moves (lineX α) (cc (Polynomial.C β)) (corrected P Z₀ A W Q) :=
  raise_moves (motion_moves hp hz A) (dvd_mul_of_dvd_left (map_dvd cc hw) _)

theorem corrected_pole (hd : D ∣ Z₀) (P A W : Polynomial k) (Q : Form k) :
    cc D ∣ corrected P Z₀ A W Q 0-cc P := by
  change cc D ∣ dial A (perturb P Z₀ 0)-cc P
  rw [perturb,Pi.add_apply,arc_eq]
  change cc D ∣ dial A (cc P+xx 0*cc Z₀)-cc P
  rw [map_add,map_mul,algHom_C,algHom_C,algebraMap_eq,add_sub_cancel_left]
  exact dvd_mul_of_dvd_right (map_dvd cc hd) _

theorem trial_total {v : Coord → Form k} (ht : ∀ i,TiltBound g d (v i))
    (hf : altitude d F ≤ h) : TiltBound g h (aeval v F) := by
  rw [F.as_sum,map_sum]
  refine TiltBound.sum fun x hx => ?_
  have he := altitude_iff.mp hf x hx
  rw [deg_eq,mul_add,mul_add,mul_add,←add_assoc,←add_assoc,←add_assoc] at he
  rw [mono_eq]
  simp only [map_mul,map_pow,aeval_C,aeval_X,algebraMap_eq]
  exact (((((TiltBound.const (P:=F.coeff x) le_rfl g).mul ((ht 0).pow _)).mul
    ((ht 1).pow _)).mul ((ht 2).pow _)).mul ((ht 3).pow _)).mono he

end Pine71.Sprig
end
end

/- AsterSprigCoefficient71 -/
section
/-! Actual corrected coefficients inherit all local divisibilities and the reduced height at infinity. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {g : ℕ} {A B P D W : Polynomial k} {L M : ℤ}
variable {δ ε γ : ℕ}

variable {ι : Type} {pin msg : ι → k}
variable {J : Finset ι} {μ : ι → ℕ} {Z₀ : Polynomial k}
open Banner
variable {v₀ : Coord → Form k} {T : Labels k} {S : Axis k} {z : k}

theorem trial_eq (hh : Deep (n+1) (aeval v₀ H)) (hx : x.degree≤n) (G : Form k) :
    (aeval v₀ (F-H*G)).coeff x=(aeval v₀ F).coeff x := by
  rw [map_sub,map_mul,MvPolynomial.coeff_sub,
    deep_iff.mp (hh.right _) _ (Nat.lt_succ_of_le hx),sub_zero]

theorem trial_congruent (hh : Deep (n+1) (aeval v₀ H)) (hx : x.degree≤n)
    (he : H ∣ F-G) : (aeval v₀ F).coeff x=(aeval v₀ G).coeff x := by
  obtain ⟨Q,hQ⟩ := he
  rw [←trial_eq (F:=F) hh hx Q,←hQ,sub_sub_cancel]

theorem trial_height (hh : Deep (n+1) (aeval v₀ H)) (hx : x.degree≤n)
    (ht : ∀ i,TiltBound g d (v₀ i)) (hp : T ∈ retain H l a w d b r)
    (z : k) (i : ℕ) (he : (aeval v₀ (atLabel z i T)).coeff x ≠ 0) :
    ((aeval v₀ (atLabel z i T)).coeff x).natDegree+r < b+g*x.degree := by
  obtain ⟨A,hA,G,hG,hd⟩ := label_height hp z i
  have hg := trial_congruent hh hx hd
  rw [map_mul,aeval_C,algebraMap_eq,MvPolynomial.coeff_C_mul] at hg
  have hG' : G≠0 := fun hz => mul_ne_zero hA he (hg.trans (by rw [hz,map_zero];rfl))
  obtain ⟨y,hy⟩ := support_nonempty.mpr hG'
  have hp' := (Nat.zero_le _).trans_lt (phys_mem.mp hG _ hy).2
  have hh' := ((physical_iff hp').mp hG).2
  have hh₁ := trial_total ht (F:=G) le_rfl x
  rw [←hg,Polynomial.natDegree_mul hA he] at hh₁
  omega

theorem trial_grid [CharP k 2130706433] (hh : Deep (n+1) (aeval v₀ H)) (hx : x.degree≤n)
    (hv : moves (lineX α) (cc (Polynomial.C β)) v₀)
    (hf : lineX α^m ∣ tube α β (F-H*G)) :
    localX α^m ∣ (aeval v₀ F).coeff x := by
  rw [←trial_eq (F:=F) hh hx G]
  have hd : lineX α^m ∣ aeval v₀ (F-H*G) := hv.passes cc hf
  rw [lineX,←map_pow,C_dvd_iff_dvd_coeff] at hd
  exact hd x

theorem trial_pole (hh : Deep (n+1) (aeval v₀ H)) (hx : x.degree≤n)
    (hc : IsCoprime D A) (hd : cc D^m ∣ aeval v₀ (cc (A^l)*F-H*G)) :
    D^m ∣ (aeval v₀ F).coeff x := by
  rw [←map_pow,C_dvd_iff_dvd_coeff] at hd
  have hu := hd x
  rw [trial_eq hh hx,map_mul,aeval_C,algebraMap_eq,MvPolynomial.coeff_C_mul] at hu
  exact hc.pow_left.pow_right.dvd_of_dvd_mul_left hu

end Pine71.Sprig
end
end

/- AsterSprigZero71 -/
section
/-! Direct root counting with the label loss and the separant slack included. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {g : ℕ} {A B P D W : Polynomial k} {L M : ℤ}
variable {δ ε γ : ℕ}

variable {ι : Type} {pin msg : ι → k}
variable {J : Finset ι} {μ : ι → ℕ} {Z₀ : Polynomial k}
open Banner
variable {v₀ : Coord → Form k} {T : Labels k} {S : Axis k} {z : k}

theorem trial_roots (hd : D≠0) (hi : Function.Injective pin)
    (hs : ∀ i ∈ J,IsCoprime D (localX (pin i))) (hp : P≠0)
    (hh : ∀ i ∈ J,localX (pin i)^(μ i) ∣ P) (hr : D^m ∣ P) :
    D.natDegree*m+(∑ i ∈ J,μ i)≤P.natDegree := by
  have hc : IsCoprime D (bundle pin J μ) :=
    IsCoprime.prod_right fun i hi => (hs i hi).pow_right
  have he := hc.pow_left.mul_dvd hr (bundle_dvd hi hh)
  have ht := Polynomial.natDegree_le_of_dvd he hp
  rwa [Polynomial.natDegree_mul (pow_ne_zero _ hd) (bundle_monic ..).ne_zero,
    Polynomial.natDegree_pow,mul_comm m,bundle_degree] at ht

theorem root_credit (L δ γ u N h b s x y : ℕ)
    (hs : s+δ=L+γ) (hb : b+e*(L+γ)=m*N+h*a)
    (hv : m*N ≤ y+e*s) (hf : h*(a-i)+y≤x)
    (ht : x+r<b+(g+u*δ)*j) (hj : g*j+h*i≤r) (hi : u*j≤e) : False := by
  rw [←hs,mul_add] at hb
  rw [add_mul,mul_right_comm u] at ht
  have h₁ := Nat.mul_le_mul_right δ hi
  have h₂ : h*a≤h*(a-i)+h*i := by
    rw [←mul_add]
    exact Nat.mul_le_mul_left h (by omega)
  omega

theorem pole_dvd (hh : Deep (n+1) (aeval v₀ H)) (hx : x.degree≤n)
    (hc : IsCoprime D S.determinant) (hr : S.residue D z P)
    (hv : cc D ∣ v₀ 0-cc P)
    (hp : T ∈ archive pin msg μ H D (S.swap l) l a w d b) (i : ℕ) :
    D^(a-i) ∣ (aeval v₀ (atLabel z i T)).coeff x := by
  have he : (aeval v₀).toRingHom (cc D) ∣
      (aeval v₀).toRingHom (xx 0)-(aeval v₀).toRingHom (cc P) := by
    simpa only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,aeval_C,algebraMap_eq,aeval_X]
      using hv
  obtain ⟨G,hG⟩ := label_pole hr he hp i
  apply trial_pole (G:=G) (l:=l) hh hx hc
  change (aeval v₀ (cc D))^(a-i) ∣ aeval v₀ _ at hG
  rwa [aeval_C,algebraMap_eq] at hG

end Pine71.Sprig
end
end

/- AsterSprigVanish71 -/
section
/-! Counting trial roots forces every coefficient in the indicated weighted triangle to vanish. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {g : ℕ} {A B P D W : Polynomial k} {L M : ℤ}
variable {δ ε γ : ℕ}

variable {ι : Type} {pin msg : ι → k}
variable {J : Finset ι} {μ : ι → ℕ} {Z₀ : Polynomial k}
open Banner
variable {v₀ : Coord → Form k} {T : Labels k} {S : Axis k} {z : k}

namespace Hit
variable [CharP k 2130706433] (ctx : Hit pin msg J μ H P Z₀ d γ δ g)
include ctx

theorem cancel (hl : Lift P Z₀ (locator pin J) H γ g (ε*δ) n A Q)
    (hd : D≠0) (hz : D∣Z₀) (hs : ∀ i∈J,IsCoprime D (localX (pin i)))
    (hc : IsCoprime D S.determinant) (hr : S.residue D z P)
    (hp : T ∈ layer (archive pin msg (fun i=>m-e*μ i) H D (S.swap l) l a w d b) H l a w d b r)
    (hb : b+e*(altitude d H+γ)=m*J.card+D.natDegree*a)
    (hx : x.degree≤n) (h₁ : g*x.degree+D.natDegree*i≤r) (h₂ : ε*x.degree≤e) :
    (aeval (corrected P Z₀ A (locator pin J) Q) (atLabel z i T)).coeff x=0 := by
  by_contra he
  have ht := trial_height hl.depth hx
    (hl.height_all ctx.degree ctx.reach (by rw [locator_degree,ctx.count])) hp.2 z i he
  have hg := label_grid hp.1 z i
  have hv := pole_dvd hl.depth hx hc hr (corrected_pole hz _ _ _ _) hp.1 i
  have hu (j) (hj:j∈J) : localX (pin j)^(m-e*μ j) ∣
      (aeval (corrected P Z₀ A (locator pin J) Q) (atLabel z i T)).coeff x := by
    obtain ⟨G,hG⟩ := hg j
    exact trial_grid hl.depth hx
      (corrected_moves (ctx.hits j hj) (ctx.zero j hj) (local_factor hj) A Q) hG
  exact root_credit _ _ _ _ _ _ _ _ _ _ ctx.mass hb (sum_shortfall J μ e m)
    (trial_roots hd ctx.inj hs he hu hv) ht h₁ h₂

end Hit
end Pine71.Sprig
end
end

/- AsterSprigArrange71 -/
section
/-! Invert the scaled motion on the uncorrected chart, carrying vanishing to ordinary sample order. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {g : ℕ} {A B P D W : Polynomial k} {L M : ℤ}

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

variable {Z₀ : Polynomial k} {y₀ y₁ : Coord → MvPolynomial Coord E}
  {ψ : MvPolynomial Coord E →ₐ[E] MvPolynomial Coord E}
  {u₀ : MvPolynomial Coord E} {Φ : Type} [Field Φ]
  {φ : MvPolynomial Coord E →+* Φ}

theorem reverse_dial (hy : ∀ i,CE (ν A)*y₁ i=y₀ i) (F : Form k) :
    aeval y₁ (toE (dial A F))=aeval y₀ (toE F) := by
  induction F using MvPolynomial.induction_on with
  | C p => rw [algHom_C,algebraMap_eq,map_C,aeval_C,aeval_C]
  | add F G h₁ h₂ => simp only [map_add,h₁,h₂]
  | mul_X F i ih =>
    simp only [map_mul,ih,dial_var,map_C,map_X,aeval_C,algebraMap_eq,aeval_X,hy]

theorem reverse_motion [CharP k 2130706433] (hz : Z₀ ≠ 0) (ha : A ≠ 0) (P : Polynomial k) :
    ∃ ψ : MvPolynomial Coord E →ₐ[E] MvPolynomial Coord E,
      (∀ n F,Deep n F → ψ (toE F) ∈ thick (point E P) n) ∧
      (∀ i,ψ (toE (motion P Z₀ A i))=XE i) := by
  obtain ⟨y,hy,he⟩ := Contact.inverse (E:=E) hz
  let t (i : Coord) := CE (ν A)⁻¹*y i
  have hu (i) : CE (ν A)*t i=y i := by
    have h : ν A ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr ha
    rw [show t i=_ from rfl,←mul_assoc,←map_mul,mul_inv_cancel₀ h,map_one,one_mul]
  refine ⟨(around (-point E P)).comp (aeval t),?_,?_⟩
  · intro n F hf
    change around (point E P) (around (-point E P) (aeval t (toE F))) ∈ idealOfVars Coord E ^ n
    rw [around_around]
    refine map_origin (F:=aeval t)
      (fun i => by rw [aeval_X];exact Ideal.mul_mem_left _ _ (hy i)) ?_
    rw [mem_pow_idealOfVars_iff']
    intro x hx
    rw [coeff_map,deep_iff.mp hf x hx,map_zero]
  intro i
  rw [AlgHom.comp_apply,motion,reverse_dial hu]
  have hi := Contact.arrange (P:=P) y he (xx i)
  rw [aeval_X,map_X] at hi
  rw [hi]
  simpa using around_around (-point E P) (XE i)

end Pine71.Sprig
end
end

end
end UnitArc025

section UnitCroppedInterpolation
set_option autoImplicit false

section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Clipped
open Pine71.Contact MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4


open Pine71.Banner
variable {a b c d e f g h i j l m n p q r s t u v w z : ℕ}
variable {E L : Type} [Field E] [Field L] [Algebra E L]
  {φ : MvPolynomial Coord E →ₐ[E] L} {x : Shape}
  {F G H : MvPolynomial Coord E}

def stripC (a w z r : ℕ) := (Contact.entries a w z).filter (fun x => Banner.tail x<r)

def tailBoxC (E : Type) [Field E] (a w z r : ℕ) :=
  restrictSupport E (↑(stripC a w z r) : Set Shape)

theorem strip_memC : x∈stripC a w z r ↔ x.degree≤a ∧ ord x≤w ∧ x 3≤z ∧ Banner.tail x<r := by
  rw [stripC,mem_filter,entry,ord_eq]
  omega

theorem tail_memC : F∈tailBoxC E a w z r ↔ ∀ x∈F.support,x∈stripC a w z r :=
  mem_restrictSupport_iff E

theorem tail_monoC (a w z : ℕ) : Monotone (tailBoxC E a w z) := by
  intro r s hrs F hF
  refine tail_memC.mpr fun x hx => ?_
  obtain ⟨hx,hh,hz,ht⟩ := strip_memC.mp (tail_memC.mp hF x hx)
  exact strip_memC.mpr ⟨hx,hh,hz,ht.trans_le hrs⟩

theorem tail_iffC (hn : F≠0) : F∈tailBoxC E a w z r ↔
    F.totalDegree≤a ∧ idx F≤w ∧ endWeight F≤z ∧ width F<r := by
  rw [tail_memC]
  constructor
  · intro h
    obtain ⟨x,hx,hg⟩ := F.support.exists_mem_eq_sup (support_nonempty.mpr hn)
      (fun y => Finsupp.weight scale y)
    refine ⟨Finset.sup_le fun x hx => (strip_memC.mp (h x hx)).1,
      Finset.sup_le fun x hx => (strip_memC.mp (h x hx)).2.1,?_,?_⟩
    · exact Finset.sup_le fun x hx => (tag_eq x).le.trans (strip_memC.mp (h x hx)).2.2.1
    rw [width,weightedTotalDegree,hg]
    exact (strip_memC.mp (h x hx)).2.2.2
  rintro ⟨ha,hw,hz,hr⟩ x hx
  exact strip_memC.mpr ⟨(le_totalDegree hx).trans ha,(highest Fin.val F _ hx).trans hw,
    (tag_eq x).symm.le.trans ((highest tag F _ hx).trans hz),
    (highest scale F _ hx).trans_lt hr⟩

instance tail_finite_spaceC : Module.Finite E (tailBoxC E a w z r) :=
  Module.Finite.of_basis (basisRestrictSupport E _)

theorem tail_sizeC (E : Type) [Field E] (a w z r : ℕ) :
    finrank E (tailBoxC E a w z r)=(stripC a w z r).card := by
  rw [tailBoxC,finrank_eq_card_basis (basisRestrictSupport E _)]
  exact Fintype.card_coe _

end Pine71.Clipped
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Clipped
open Pine71.Contact MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4


open Pine71.Banner
variable {a b c d e f g h i j l m n p q r s t u v w z : ℕ}
variable {E L : Type} [Field E] [Field L] [Algebra E L]
  {φ : MvPolynomial Coord E →ₐ[E] L} {x : Shape}
  {F G H : MvPolynomial Coord E}

def residualTailC (H : MvPolynomial Coord E) (a w z r : ℕ) :=
  tailBoxC E (a-H.totalDegree) (w-idx H) (z-2) (r-width H)

def tailViewC (φ : MvPolynomial Coord E →ₐ[E] L) (a w z r : ℕ) :=
  (tailBoxC E a w z r).map φ.toLinearMap

instance view_finiteC : Module.Finite E (tailViewC φ a w z r) := by
  unfold tailViewC
  infer_instance

theorem tail_productC (hh : H≠0) (hb : H.totalDegree≤a) (hu : idx H≤w) (ht : endWeight H=2) (hz : 2≤z) :
    H*F ∈ tailBoxC E a w z r ↔ F ∈ residualTailC H a w z r := by
  by_cases he : F=0
  · rw [he,mul_zero]
    exact iff_of_true (zero_mem _) (zero_mem _)
  rw [tail_iffC (mul_ne_zero hh he),residualTailC,tail_iffC he,totalDegree_mul_of_isDomain hh he,
    idx,width,endWeight,weight_mul _ hh he,weight_mul _ hh he,weight_mul _ hh he]
  simp only [idx,width,endWeight] at ht hu ⊢
  omega

theorem tail_kernelC (hp : principal φ H) (hh : H≠0) (hb : H.totalDegree≤a) (hu : idx H≤w) (ht : endWeight H=2) (hz : 2≤z)
    (r : ℕ) : tailBoxC E a w z r ⊓ LinearMap.ker φ.toLinearMap =
      (residualTailC H a w z r).map (LinearMap.mulLeft E H) := by
  ext F
  rw [Submodule.mem_inf,LinearMap.mem_ker]
  change F∈tailBoxC E a w z r ∧ φ F = 0 ↔ _
  rw [hp F]
  constructor
  · rintro ⟨hF,G,rfl⟩
    exact ⟨G,(tail_productC hh hb hu ht hz).mp hF,rfl⟩
  rintro ⟨G,hG,rfl⟩
  exact ⟨(tail_productC hh hb hu ht hz).mpr hG,dvd_mul_right _ G⟩

theorem tail_rank_sumC (hp : principal φ H) (hh : H≠0) (hb : H.totalDegree≤a) (hu : idx H≤w) (ht : endWeight H=2) (hz : 2≤z)
    (r : ℕ) : finrank E (tailViewC φ a w z r)+(stripC (a-H.totalDegree) (w-idx H) (z-2) (r-width H)).card =
      (stripC a w z r).card := by
  have hx : Function.Injective (LinearMap.mulLeft E H) := fun _ _ he => mul_left_cancel₀ hh he
  have hg := (φ.toLinearMap.domRestrict (tailBoxC E a w z r)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,←Submodule.finrank_map_subtype_eq,
    Submodule.map_comap_eq,Submodule.range_subtype,tail_kernelC hp hh hb hu ht hz,inj_map_dim _ hx,
    residualTailC,tail_sizeC,tail_sizeC] at hg
  exact hg

end Pine71.Clipped
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Clipped
open Pine71.Contact MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4


open Pine71.Banner
variable {a b c d e f g h i j l m n p q r s t u v w z : ℕ}
variable {E L : Type} [Field E] [Field L] [Algebra E L]
  {φ : MvPolynomial Coord E →ₐ[E] L} {x : Shape}
  {F G H : MvPolynomial Coord E}

def rowC (a w z q t : ℕ) := (Contact.entries a w z).filter (fun x => Banner.tail x+q=t)

theorem row_splitC (a w z q t : ℕ) :
    (stripC a w z (t+1-q)).card=(stripC a w z (t-q)).card+(rowC a w z q t).card := by
  have he : stripC a w z (t+1-q)=stripC a w z (t-q) ∪ rowC a w z q t := by
    ext x
    by_cases hx : x ∈ Contact.entries a w z <;> simp [rowC,stripC,hx] <;> omega
  rw [he,card_union_of_disjoint]
  rw [disjoint_left]
  intro x hx hx'
  have h₁ := (mem_filter.mp hx).2
  have h₂ := (mem_filter.mp hx').2
  omega

theorem view_monoC (φ : MvPolynomial Coord E →ₐ[E] L) (a w z : ℕ) :
    Monotone (tailViewC φ a w z) :=
  fun _ _ hrs => Submodule.map_mono (tail_monoC a w z hrs)

theorem view_startC (φ : MvPolynomial Coord E →ₐ[E] L) (a w z : ℕ) :
    tailViewC φ a w z 0=⊥ := by
  apply eq_bot_iff.mpr
  rintro _ ⟨F,hF,rfl⟩
  have hz : F=0 := by
    by_contra he
    exact Nat.not_lt_zero _ ((tail_iffC he).mp hF).2.2.2
  rw [hz,map_zero]
  exact zero_mem _

def incrementC (a w z b u q t : ℕ) := (rowC a w z 0 t).card-(rowC (a-b) (w-u) (z-2) q t).card

theorem view_incrementC (hp : principal φ H) (hh : H≠0) (hb : H.totalDegree≤a)
    (hu : idx H≤w) (ht : endWeight H=2) (hz : 2≤z) (t : ℕ) :
    finrank E (tailViewC φ a w z (t+1)) = finrank E (tailViewC φ a w z t)+
      incrementC a w z H.totalDegree (idx H) (width H) t ∧
    (rowC (a-H.totalDegree) (w-idx H) (z-2) (width H) t).card≤(rowC a w z 0 t).card := by
  have hm := Submodule.finrank_mono (view_monoC φ a w z (Nat.le_succ t))
  rw [Nat.succ_eq_add_one] at hm
  have h₁ := tail_rank_sumC hp hh hb hu ht hz t
  have h₂ := tail_rank_sumC hp hh hb hu ht hz (t+1)
  have he := row_splitC a w z 0 t
  rw [Nat.sub_zero,Nat.sub_zero] at he
  rw [row_splitC,he] at h₂
  unfold incrementC
  omega

def roofC (φ : MvPolynomial Coord E →ₐ[E] L) (l a w z t : ℕ) :=
  Banner.palette l (tailViewC φ a w z t)

theorem roof_monoC (φ : MvPolynomial Coord E →ₐ[E] L) (l a w z : ℕ) :
    Monotone (roofC φ l a w z) := fun _ _ ht => palette_mono le_rfl (view_monoC φ a w z ht)

theorem roof_startC (φ : MvPolynomial Coord E →ₐ[E] L) (l a w z : ℕ) : roofC φ l a w z 0=⊥ := by
  apply eq_bot_iff.mpr
  intro P hP
  rw [Submodule.mem_bot]
  rw [roofC,view_startC] at hP
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  rw [Polynomial.coeff_zero]
  exact (mem_palette.mp hP).2 i

instance roof_finiteC : Module.Finite E (roofC φ l a w z t) := palette_finite

theorem roof_incrementC (hp : principal φ H) (hh : H≠0) (hb : H.totalDegree≤a)
    (hu : idx H≤w) (ht : endWeight H=2) (hz : 2≤z) (l t : ℕ) :
    finrank E (roofC φ l a w z (t+1)) = finrank E (roofC φ l a w z t)+
      (l+1)*incrementC a w z H.totalDegree (idx H) (width H) t := by
  rw [roofC,roofC,palette_dim,palette_dim,(view_incrementC hp hh hb hu ht hz t).1,mul_add]

end Pine71.Clipped
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Clipped
open Pine71.Contact Pine71.Banner MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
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

open Census Koala73.Geometry Koala73.Loom
variable {L : Type} [Field L] [Algebra E L] {φ : MvPolynomial Coord E →ₐ[E] L}

variable {bdr : ℕ → ℕ}

theorem base_top (H : Form k) : endWeight (toE H) = endWeight H := by
  unfold endWeight weightedTotalDegree
  rw [base_support]

theorem top_width (ht : endWeight H = 2) (hu : Raw.index H = 6) :
    Banner.width (toE H) = 6 := by
  have hv : Banner.width (toE H) ≤ 6 := (width_bound _).trans ((Raw.base_index _).le.trans hu.le)
  apply le_antisymm hv
  have he : endWeight (toE H) = 2 := (base_top H).trans ht
  by_contra! hw
  have hu' : endWeight (toE H) ≤ 1 := by
    refine Finset.sup_le fun x hx => ?_
    rw [tag_eq]
    have hh : Banner.tail x ≤ Banner.width (toE H) := highest scale _ x hx
    rw [tail_eq] at hh
    omega
  omega

theorem project_capC (φ : MvPolynomial Coord E →ₐ[E] L) (hP : P ∈ rackC k l a w z) :
    Banner.project k φ P ∈ roofC φ l a w z (w+1) := by
  obtain ⟨hd,hf⟩ := in_rackC.mp hP
  refine mem_palette.mpr ⟨(Polynomial.natDegree_map_le ..).trans hd,fun i => ?_⟩
  rw [project_coeff]
  refine ⟨toE (P.coeff i),?_,rfl⟩
  apply tail_memC.mpr
  intro x hx
  rw [Raw.base_support] at hx
  obtain ⟨ha,hw,hz⟩ := entry.mp (mem_box.mp (hf i) _ hx)
  exact strip_memC.mpr ⟨ha,hw,hz,by rw [tail_eq];rw [ord_eq] at hw;omega⟩

theorem widen_roof (φ : MvPolynomial Coord E →ₐ[E] L) :
    roofC φ l a w z t ≤ roof φ l a w t := by
  refine palette_mono le_rfl (Submodule.map_mono ?_)
  intro F hF
  refine tail_mem.mpr fun x hx => ?_
  obtain ⟨hd,hw,_,ht⟩ := strip_memC.mp (tail_memC.mp hF _ hx)
  exact strip_mem.mpr ⟨hd,hw,ht⟩

structure Funded (b u L h l a w z m e δ c : ℕ) : Prop where
  meter : MeterC b u a w z m e δ
  large : Fits a w z
  small : Fits (a-b) (w-u) (z-2)
  labels : a≤l
  whole : L+131071*(a-b)≤limitAt (131071+h) L m e
  extra : debitC l a w z b u (limitAt (131071+h) L m e) h δ c <
    creditC l a w z b u (limitAt (131071+h) L m e) L h

variable [Fintype ι] [CharP k 2130706433]

theorem interpolateC (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hZ : endWeight H = 2)
    (hp : ∀ P ∈ rackC k l a w z,π P ∈ rackC k l a w z)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (hφ : principal φ (toE H))
    (hM : Funded H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree l a w z m e δ c)
    (ht : ∑ t ∈ range (w+1),
      incrementC a w z H.totalDegree (Raw.index H) (width (toE H)) t*bdr t ≤ c) :
    ∃ t≤w,∃ y ∈ towerSpace φ pin msg (fun i => m-e*μ i) H D π l a w
      (131071+D.natDegree)
      (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
      (bdr t),y ∈ roof φ l a w (t+1) ∧ y≠0 := by
  have hh' := clipped_box.mpr (show H.totalDegree≤H.totalDegree ∧
    Raw.index H≤Raw.index H ∧ endWeight H≤2 from ⟨le_rfl,le_rfl,hZ.le⟩)
  have h₁ := archive_surplusC hh hD hM.large hM.small hM.labels hh' hp hf hc hM.meter hM.whole hM.extra
  have hr (t : ℕ) := roof_incrementC hφ (base_ne hh.prime.ne_zero)
    ((base_degree _).le.trans hM.meter.size) ((base_index _).le.trans hM.meter.width)
    ((base_top H).trans hZ) hM.meter.cap l t
  simp_rw [base_degree,base_index] at hr
  obtain ⟨t,hw,y,hy,hs,hn⟩ := sieveC (project_faithful hφ hh) hZ store_le
    (roof_startC φ l a w z) (roof_monoC φ l a w z)
    (fun _ => roof_finiteC) (fun t _ => hr t)
    (fun P hP => project_capC φ (palette_mono le_rfl phys_le (store_le hP))) ht h₁
  refine ⟨t,hw,y,?_,widen_roof φ hs,hn⟩
  refine Submodule.span_mono (Set.image_mono ?_) hy
  intro P h
  exact ⟨store_sub h.1,h.2⟩

end Pine71.Clipped
end
end
end UnitCroppedInterpolation

section UnitBendStrip
set_option autoImplicit false
set_option linter.unusedSectionVars false
/- AsterBannerTailBox71 -/
section
/-! The extra grading restricted to the second and third derivatives. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}

open Contact Biv MvPolynomial Census Koala73.Geometry Koala73.Loom
local notation "Coord" => Fin 4
variable {E L : Type} [Field E] [Field L] [Algebra E L]
  {φ : MvPolynomial Coord E →ₐ[E] L} {x : Shape}
  {F G H : MvPolynomial Coord E}

def scaleLin (i : Coord) := i.val-1

def tailLin (x : Shape) := Finsupp.weight scaleLin x

theorem tail_eqLin (x : Shape) : tailLin x=x 2+2*x 3 := by
  rw [tailLin,Finsupp.weight_eq_sum]
  simp [Fin.sum_univ_succ,smul_eq_mul,scaleLin]
  omega

def widthLin (F : MvPolynomial Coord E) := weightedTotalDegree scaleLin F

def stripLin (a w r : ℕ) := (Contact.entries a w w).filter (fun x => tailLin x<r)

def tailBoxLin (E : Type) [Field E] (a w r : ℕ) :=
  restrictSupport E (↑(stripLin a w r) : Set Shape)

theorem strip_memLin : x∈stripLin a w r ↔ x.degree≤a ∧ ord x≤w ∧ tailLin x<r := by
  rw [stripLin,mem_filter,entry,ord_eq]
  omega

theorem tail_memLin : F∈tailBoxLin E a w r ↔ ∀ x∈F.support,x∈stripLin a w r :=
  mem_restrictSupport_iff E

theorem tail_monoLin (a w : ℕ) : Monotone (tailBoxLin E a w) := by
  intro r s hrs F hF
  refine tail_memLin.mpr fun x hx => ?_
  obtain ⟨hx,hh,ht⟩ := strip_memLin.mp (tail_memLin.mp hF x hx)
  exact strip_memLin.mpr ⟨hx,hh,ht.trans_le hrs⟩

theorem tail_iffLin (hn : F≠0) : F∈tailBoxLin E a w r ↔
    F.totalDegree≤a ∧ idx F≤w ∧ widthLin F<r := by
  rw [tail_memLin]
  constructor
  · intro h
    obtain ⟨x,hx,hg⟩ := F.support.exists_mem_eq_sup (support_nonempty.mpr hn)
      (fun y => Finsupp.weight scaleLin y)
    refine ⟨Finset.sup_le fun x hx => (strip_memLin.mp (h x hx)).1,
      Finset.sup_le fun x hx => (strip_memLin.mp (h x hx)).2.1,?_⟩
    rw [widthLin,weightedTotalDegree,hg]
    exact (strip_memLin.mp (h x hx)).2.2
  rintro ⟨ha,hw,hr⟩ x hx
  exact strip_memLin.mpr ⟨(le_totalDegree hx).trans ha,(highest Fin.val F _ hx).trans hw,
    (highest scaleLin F _ hx).trans_lt hr⟩

instance tail_finite_spaceLin : Module.Finite E (tailBoxLin E a w r) :=
  Module.Finite.of_basis (basisRestrictSupport E _)

theorem tail_sizeLin (E : Type) [Field E] (a w r : ℕ) :
    finrank E (tailBoxLin E a w r)=(stripLin a w r).card := by
  rw [tailBoxLin,finrank_eq_card_basis (basisRestrictSupport E _)]
  exact Fintype.card_coe _

end Pine71.Banner
end
end

/- AsterBannerTailLaw71 -/
section
/-! Principal kernel of the extra index filtration and its exact cost. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}

open Contact Biv MvPolynomial Census Koala73.Geometry Koala73.Loom
local notation "Coord" => Fin 4
variable {E L : Type} [Field E] [Field L] [Algebra E L]
  {φ : MvPolynomial Coord E →ₐ[E] L} {x : Shape}
  {F G H : MvPolynomial Coord E}

def residualTailLin (H : MvPolynomial Coord E) (a w r : ℕ) :=
  tailBoxLin E (a-H.totalDegree) (w-idx H) (r-widthLin H)

def tailViewLin (φ : MvPolynomial Coord E →ₐ[E] L) (a w r : ℕ) :=
  (tailBoxLin E a w r).map φ.toLinearMap

instance view_finiteLin : Module.Finite E (tailViewLin φ a w r) := by
  unfold tailViewLin
  infer_instance

theorem tail_productLin (hh : H≠0) (hb : H.totalDegree≤a) (hu : idx H≤w) :
    H*F ∈ tailBoxLin E a w r ↔ F ∈ residualTailLin H a w r := by
  by_cases he : F=0
  · rw [he,mul_zero]
    exact iff_of_true (zero_mem _) (zero_mem _)
  rw [tail_iffLin (mul_ne_zero hh he),residualTailLin,tail_iffLin he,totalDegree_mul_of_isDomain hh he,
    idx,widthLin,weight_mul _ hh he,weight_mul _ hh he]
  unfold idx widthLin at *
  omega

theorem tail_kernelLin (hp : principal φ H) (hh : H≠0) (hb : H.totalDegree≤a) (hu : idx H≤w)
    (r : ℕ) : tailBoxLin E a w r ⊓ LinearMap.ker φ.toLinearMap =
      (residualTailLin H a w r).map (LinearMap.mulLeft E H) := by
  ext F
  rw [Submodule.mem_inf,LinearMap.mem_ker]
  change F∈tailBoxLin E a w r ∧ φ F = 0 ↔ _
  rw [hp F]
  constructor
  · rintro ⟨hF,G,rfl⟩
    exact ⟨G,(tail_productLin hh hb hu).mp hF,rfl⟩
  rintro ⟨G,hG,rfl⟩
  exact ⟨(tail_productLin hh hb hu).mpr hG,dvd_mul_right _ G⟩

theorem tail_rank_sumLin (hp : principal φ H) (hh : H≠0) (hb : H.totalDegree≤a) (hu : idx H≤w)
    (r : ℕ) : finrank E (tailViewLin φ a w r)+(stripLin (a-H.totalDegree) (w-idx H) (r-widthLin H)).card =
      (stripLin a w r).card := by
  have hx : Function.Injective (LinearMap.mulLeft E H) := fun _ _ he => mul_left_cancel₀ hh he
  have hg := (φ.toLinearMap.domRestrict (tailBoxLin E a w r)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,←Submodule.finrank_map_subtype_eq,
    Submodule.map_comap_eq,Submodule.range_subtype,tail_kernelLin hp hh hb hu,inj_map_dim _ hx,
    residualTailLin,tail_sizeLin,tail_sizeLin] at hg
  exact hg

end Pine71.Banner
end
end
/- AsterBannerTailRows71 -/
section
/-! Increment in the quotient, expressed by shifted rows of the two boxes. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}

open Contact Biv MvPolynomial Census Koala73.Geometry Koala73.Loom
local notation "Coord" => Fin 4
variable {E L : Type} [Field E] [Field L] [Algebra E L]
  {φ : MvPolynomial Coord E →ₐ[E] L} {x : Shape}
  {F G H : MvPolynomial Coord E}

def rowLin (a w q t : ℕ) := (Contact.entries a w w).filter (fun x => tailLin x+q=t)

theorem row_splitLin (a w q t : ℕ) :
    (stripLin a w (t+1-q)).card=(stripLin a w (t-q)).card+(rowLin a w q t).card := by
  have he : stripLin a w (t+1-q)=stripLin a w (t-q) ∪ rowLin a w q t := by
    ext x
    by_cases hx : x ∈ Contact.entries a w w <;> simp [rowLin,stripLin,hx] <;> omega
  rw [he,card_union_of_disjoint]
  rw [disjoint_left]
  intro x hx hx'
  have h₁ := (mem_filter.mp hx).2
  have h₂ := (mem_filter.mp hx').2
  omega

theorem view_monoLin (φ : MvPolynomial Coord E →ₐ[E] L) (a w : ℕ) :
    Monotone (tailViewLin φ a w) :=
  fun _ _ hrs => Submodule.map_mono (tail_monoLin a w hrs)

theorem view_startLin (φ : MvPolynomial Coord E →ₐ[E] L) (a w : ℕ) :
    tailViewLin φ a w 0=⊥ := by
  apply eq_bot_iff.mpr
  rintro _ ⟨F,hF,rfl⟩
  have hz : F=0 := by
    by_contra he
    exact Nat.not_lt_zero _ ((tail_iffLin he).mp hF).2.2
  rw [hz,map_zero]
  exact zero_mem _

def incrementLin (a w b u q t : ℕ) := (rowLin a w 0 t).card-(rowLin (a-b) (w-u) q t).card

theorem view_incrementLin (hp : principal φ H) (hh : H≠0) (hb : H.totalDegree≤a)
    (hu : idx H≤w) (t : ℕ) :
    finrank E (tailViewLin φ a w (t+1)) = finrank E (tailViewLin φ a w t)+
      incrementLin a w H.totalDegree (idx H) (widthLin H) t ∧
    (rowLin (a-H.totalDegree) (w-idx H) (widthLin H) t).card≤(rowLin a w 0 t).card := by
  have hm := Submodule.finrank_mono (view_monoLin φ a w (Nat.le_succ t))
  rw [Nat.succ_eq_add_one] at hm
  have h₁ := tail_rank_sumLin hp hh hb hu t
  have h₂ := tail_rank_sumLin hp hh hb hu (t+1)
  have he := row_splitLin a w 0 t
  rw [Nat.sub_zero,Nat.sub_zero] at he
  rw [row_splitLin,he] at h₂
  unfold incrementLin
  omega

def roofLin (φ : MvPolynomial Coord E →ₐ[E] L) (l a w t : ℕ) :=
  palette l (tailViewLin φ a w t)

theorem roof_monoLin (φ : MvPolynomial Coord E →ₐ[E] L) (l a w : ℕ) :
    Monotone (roofLin φ l a w) := fun _ _ ht => palette_mono le_rfl (view_monoLin φ a w ht)

theorem roof_startLin (φ : MvPolynomial Coord E →ₐ[E] L) (l a w : ℕ) : roofLin φ l a w 0=⊥ := by
  apply eq_bot_iff.mpr
  intro P hP
  rw [Submodule.mem_bot]
  rw [roofLin,view_startLin] at hP
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  rw [Polynomial.coeff_zero]
  exact (mem_palette.mp hP).2 i

instance roof_finiteLin : Module.Finite E (roofLin φ l a w t) := palette_finite

theorem roof_incrementLin (hp : principal φ H) (hh : H≠0) (hb : H.totalDegree≤a)
    (hu : idx H≤w) (l t : ℕ) :
    finrank E (roofLin φ l a w (t+1)) = finrank E (roofLin φ l a w t)+
      (l+1)*incrementLin a w H.totalDegree (idx H) (widthLin H) t := by
  rw [roofLin,roofLin,palette_dim,palette_dim,(view_incrementLin hp hh hb hu t).1,mul_add]

end Pine71.Banner
end
end

/- AsterBannerProjection71 -/
section
/-! Evaluate label coefficients on the function field of the prime hypersurface. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Banner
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

open Census Koala73.Geometry Koala73.Loom
variable {L : Type} [Field L] [Algebra E L] {φ : MvPolynomial Coord E →ₐ[E] L}

theorem project_capLin (φ : MvPolynomial Coord E →ₐ[E] L) (hP : P ∈ rack k l a w) :
    project k φ P ∈ roofLin φ l a w (w+1) := by
  obtain ⟨hd,hf⟩ := in_rack.mp hP
  refine mem_palette.mpr ⟨(Polynomial.natDegree_map_le ..).trans hd,fun i => ?_⟩
  rw [project_coeff]
  refine ⟨toE (P.coeff i),?_,rfl⟩
  apply tail_memLin.mpr
  intro x hx
  rw [Raw.base_support] at hx
  obtain ⟨ha,hw,_⟩ := entry.mp (mem_box.mp (hf i) _ hx)
  exact strip_memLin.mpr ⟨ha,hw,by rw [tail_eqLin];rw [ord_eq] at hw;omega⟩

end Pine71.Banner
end
end
end UnitBendStrip

section UnitBendRows
set_option autoImplicit false
section
/-! Count tail slices by parametrizing the second and third derivative exponents. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.LinearRows
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

open Contact Biv Koala73.Geometry.HalyardP16

def tails (w t : ℕ) := (sheets w).filter (fun x => x.2.1+2*x.2.2.1=t)

theorem slices (a w q t : ℕ) :
    (Banner.rowLin a w q t).card =
      if q≤t then ∑ x ∈ tails w (t-q),(a+1-prefixDegree x) else 0 := by
  by_cases hq : q≤t
  · rw [ite_eq_left hq]
    let f (x : Shape) := if Banner.tailLin x+q=t then 1 else 0
    have he : (Banner.rowLin a w q t).card = ∑ x ∈ Contact.entries a w w,f x := by
      simp [f,Banner.rowLin]
    rw [he,tails,sum_filter]
    refine sheet_transfer a w _ _ fun b c d s _ => ?_
    simp_rw [f,Banner.tail_eqLin]
    change ∑ _ ∈ range (a+1-(b+c+d)),(if c+2*d+q=t then 1 else 0) =
      (if c+2*d=t-q then a+1-(b+c+d) else 0)
    simp [show (c+2*d+q=t)=(c+2*d=t-q) from propext (by omega)]
  · rw [ite_eq_right hq,card_eq_zero]
    exact eq_empty_of_forall_notMem fun x hx =>
      hq (by rw [←(mem_filter.mp hx).2];exact Nat.le_add_left ..)

theorem descending {f : ℕ → ℕ} (h : ∀ j<n,2*f j+2*j=k+(n-1)) :
    2*∑ j ∈ range n,f j = n*k := by
  have he : ∑ j ∈ range n,(2*f j+2*j) = ∑ _ ∈ range n,(k+(n-1)) :=
    sum_congr rfl fun j hj => h j (mem_range.mp hj)
  rw [sum_add_distrib,←mul_sum,←mul_sum,mul_comm 2 (∑ j ∈ range n,j),
    sum_range_id_mul_two,sum_const,card_range,smul_eq_mul,mul_add] at he
  exact Nat.add_right_cancel he


def length (w t : ℕ) := min (t/2+1) (w+t/2+1-2*t)
def rem (w t : ℕ) := w+t/2-2*t
def cut (t : ℕ) := t-t/2
def plot (w t : ℕ) (x : Σ _ : ℕ, ℕ) : Cell :=
  (x.2,t-2*(t/2-x.1),t/2-x.1,rem w t-x.1-x.2)
theorem tails_mem : (b,c,d,s) ∈ tails w t ↔ b+2*c+3*d+s=w ∧ c+2*d=t := by
  rw [tails,mem_filter,sheet_mem]
theorem slices_sum (a w t : ℕ) :
    ∑ x ∈ tails w t,(a+1-prefixDegree x) =
      ∑ i ∈ range (length w t), ∑ j ∈ range (rem w t-i+1),(a+1-(j+cut t+i)) := by
  symm
  rw [sum_sigma']
  refine sum_bij' (fun x _ => plot w t x) (fun y _ => ⟨t/2-y.2.2.1,y.1⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ hij
    simp only [mem_sigma,mem_range,length,rem] at hij
    rw [plot,tails_mem]
    simp only [rem];omega
  · rintro ⟨b,c,d,s⟩ h
    rw [tails_mem] at h
    simp only [mem_sigma,mem_range,length,rem];omega
  · rintro ⟨i,j⟩ hij
    simp only [mem_sigma,mem_range,length] at hij
    change (⟨t/2-(t/2-i),j⟩ : Σ _ : ℕ,ℕ)=⟨i,j⟩
    rw [show t/2-(t/2-i)=i by omega]
  · rintro ⟨b,c,d,s⟩ h
    rw [tails_mem] at h
    simp only [plot,rem,Prod.mk.injEq,true_and];omega
  · rintro ⟨i,j⟩ hij
    simp only [mem_sigma,mem_range,length] at hij
    change a+1-(j+cut t+i)=a+1-(j+(t-2*(t/2-i))+(t/2-i))
    unfold cut;omega

def integrated (z h n : ℤ) :=
  6*n*(z+1)*h-3*(z+1+h)*n*(n-1)+n*(n-1)*(2*n-1)
def vol (a w t : ℕ) :=
  (integrated (rem w t) (2*(a-cut t:ℕ)+2-(rem w t:ℤ)) (length w t)/12).toNat
theorem families (ha : w≤a) (hn : n≤length w t) :
    12*((∑ i ∈ range n,∑ j ∈ range (rem w t-i+1),(a+1-(j+cut t+i)):ℕ):ℤ) =
      integrated (rem w t) (2*(a-cut t:ℕ)+2-(rem w t:ℤ)) n := by
  induction n with
  | zero => simp [integrated]
  | succ n ih =>
    have hn' := hn
    unfold length at hn'
    have hm : rem w t + cut t ≤ a := by unfold rem cut;omega
    have hr : n≤rem w t := by unfold rem;omega
    have hf : 2*∑ j ∈ range (rem w t-n+1),(a+1-(j+cut t+n)) =
        (rem w t-n+1)*(2*(a-cut t)+2-rem w t-n) := by
      refine descending fun j hj => ?_
      omega
    have hg := congrArg (fun y : ℕ => (y:ℤ)) hf
    simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,
      Nat.cast_sub hr,Nat.cast_sub (by omega : n≤2*(a-cut t)+2-rem w t),
      Nat.cast_sub (by omega : rem w t≤2*(a-cut t)+2)] at hg
    rw [sum_range_succ,Nat.cast_add,mul_add,ih (by omega),Nat.cast_succ]
    unfold integrated
    linear_combination 6*hg

theorem volume (ha : w≤a) (t : ℕ) :
    ∑ x ∈ tails w t,(a+1-prefixDegree x)=vol a w t := by
  rw [slices_sum,vol,←families ha le_rfl,Int.mul_ediv_cancel_left _ (by decide),Int.toNat_natCast]

def count (a w b u q t : ℕ) :=
  vol a w t-(if q≤t then vol (a-b) (w-u) (t-q) else 0)

theorem count_eq (ha : w≤a) (ht : w-u≤a-b) (q t : ℕ) :
    Banner.incrementLin a w b u q t=count a w b u q t := by
  rw [Banner.incrementLin,slices,slices,ite_eq_left (Nat.zero_le _),Nat.sub_zero,volume ha,
    volume ht,count]
end Pine71.LinearRows
end
end
end UnitBendRows
end PackP16Arc025
