-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart018

set_option Elab.async false

section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable {ι : Type*} [Fintype σ] [Fintype ι] {b : σ → ι} {m n : ℕ}
def colour (b : σ → ι) (i : ι) : σ → ℕ := fun j => if b j = i then 1 else 0
abbrev Block (b : σ → ι) (i : ι) := {j : σ // b j = i}
def restrictExp (b : σ → ι) (a : σ →₀ ℕ) (i : ι) : Block b i →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j => a j.val)
def combineExp (b : σ → ι) (A : ∀ i, Block b i →₀ ℕ) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j => A (b j) ⟨j,rfl⟩)
omit [Fintype ι] in
theorem restrict_combine (A : ∀ i, Block b i →₀ ℕ) (i : ι) :
    restrictExp b (combineExp b A) i = A i := by
  ext ⟨j,hj⟩
  subst i
  rfl
omit [Fintype ι] in
theorem restrict_weight (a : σ →₀ ℕ) (i : ι) :
    Finsupp.weight (colour b i) a = Finsupp.degree (restrictExp b a i) := by
  rw [Finsupp.weight_eq_sum,Finsupp.degree_eq_sum]
  simp only [colour,smul_eq_mul,mul_ite,mul_one,mul_zero,←sum_filter]
  exact sum_subtype _ (fun j => mem_filter.trans (and_iff_right (mem_univ j))) (fun j => a j)
def InBox (b : σ → ι) (n : ℕ) (a : σ →₀ ℕ) : Prop :=
  ∀ i, Finsupp.weight (colour b i) a ≤ n
theorem exp_card (b : σ → ι) (n : ℕ) :
    Finite {a : σ →₀ ℕ // InBox b n a} ∧
    Nat.card {a : σ →₀ ℕ // InBox b n a} ≤
      ∏ i, (n + Fintype.card (Block b i)).choose (Fintype.card (Block b i)) := by
  let f : {a : σ →₀ ℕ // InBox b n a} →
      (∀ i, ↥(Finsupp.degreeLEFinset (Block b i) n)) := fun a i =>
    ⟨restrictExp b a.val i,Finsupp.mem_degreeLEFinset.mpr
      ((restrict_weight _ i).symm.le.trans (a.property i))⟩
  have hi : Function.Injective f := by
    intro a c h
    apply Subtype.ext
    ext j
    exact congrArg (fun u => (u : Block b (b j) →₀ ℕ) ⟨j,rfl⟩)
      (congrArg Subtype.val (congrFun h (b j)))
  refine ⟨Finite.of_injective f hi,?_⟩
  have hh := Nat.card_le_card_of_injective f hi
  rw [Nat.card_eq_fintype_card (α := (∀ i, ↥(Finsupp.degreeLEFinset (Block b i) n))),
    Fintype.card_pi] at hh
  simpa only [Fintype.card_coe,Finsupp.card_degreeLEFinset] using hh
abbrev BoxExps (b : σ → ι) (n : ℕ) := {a : σ →₀ ℕ // InBox b n a}
instance finite_box (b : σ → ι) (n : ℕ) : Fintype (BoxExps b n) :=
  let _ := (exp_card b n).1
  Fintype.ofFinite _
theorem split_exp {τ : Type*} (v : τ →₀ ℕ) (hv : Finsupp.degree v ≤ n+1) :
    ∃ x y : τ →₀ ℕ, x+y=v ∧ Finsupp.degree x ≤ n ∧ Finsupp.degree y ≤ 1 := by
  by_cases he : v = 0
  · exact ⟨0,0,by simp [he],by simp,by simp⟩
  obtain ⟨j,hj⟩ := Finsupp.support_nonempty_iff.mpr he
  obtain ⟨u,rfl⟩ := lower_term (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj))
  rw [map_add,Finsupp.degree_single] at hv
  exact ⟨u,_,rfl,by omega,by simp⟩
theorem InBox.split {a : σ →₀ ℕ} (ha : InBox b (n+1) a) :
    ∃ x y : σ →₀ ℕ, x+y=a ∧ InBox b n x ∧ InBox b 1 y := by
  have hd (i : ι) : Finsupp.degree (restrictExp b a i) ≤ n+1 := by
    rw [←restrict_weight]; exact ha i
  choose x y hx using fun i => split_exp _ (hd i)
  refine ⟨combineExp b x,combineExp b y,?_,?_,?_⟩
  · ext j
    exact congrArg (fun g : Block b (b j) →₀ ℕ => g ⟨j,rfl⟩) (hx (b j)).1
  · intro i; rw [restrict_weight,restrict_combine]; exact (hx i).2.1
  · intro i; rw [restrict_weight,restrict_combine]; exact (hx i).2.2
end Koala73.Geometry
end
end
