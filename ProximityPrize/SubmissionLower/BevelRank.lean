import ProximityPrize.SubmissionLower.BevelUpper
import ProximityPrize.SubmissionLower.DoubleUpper
set_option linter.all false
set_option Elab.async false

set_option autoImplicit false

section BevelRank
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)


def liftJet (β : k) (s₀ : Scales k) : Form k →ₐ[Polynomial k] Form k :=
  aeval ![xx 0-cc (Polynomial.C β),xx 1,cc s₀.A*xx 2,cc s₀.B*xx 3]

theorem lift_stable (β : k) (s₀ : Scales k) : Contact.Stable (liftJet β s₀) := by
  intro i
  rw [liftJet,aeval_X]
  fin_cases i
  · exact Submodule.sub_mem _ (var_box 0) (const_box _)
  · exact var_box 1
  · exact coeff_box _ (var_box 2)
  · exact coeff_box _ (var_box 3)

theorem lift_form (α β : k) (s₀ : Scales k) (x : Shape) (i : ℕ) :
    tube α β (liftJet β s₀ (monomial x (localX α^i))) = colForm α x i := by
  rw [mono_eq]
  simp only [liftJet,map_mul,map_pow,aeval_X,algHom_C,Matrix.cons_val,tube_X,tube_C,
    map_sub,algebraMap_eq,colForm,unitJet,Jet.raw,lineX]
  rw [show cc s₀.A * (-2*xx 1) = -xx 1 by linear_combination -(xx 1)*s₀.two,
      show cc s₀.B * (6*xx 2) = xx 2 by linear_combination (xx 2)*s₀.six]
  ring

theorem area_eq [CharP k 2130706433] (α β : k) (a w z q₀ L m : ℕ) :
    area α β a w z q₀ L m = targets α a w z q₀ L m := by
  apply le_antisymm (area_le ..)
  obtain ⟨s₀⟩ := scales_exist k
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  obtain ⟨hx,_⟩ := mem_sigma.mp j.property
  refine ⟨_,stable_cap (lift_stable β s₀) (F:=monomial j.val.1 (localX α ^ j.val.2)) ?_,
    congrArg (project α m) (lift_form α β s₀ j.val.1 j.val.2)⟩
  exact member.mpr fun y hy => (mem_singleton.mp (support_monomial_subset hy)).symm ▸ hx

def drop (i : ℕ) (x : Shape) := vec (x 0-i) (x 1) (x 2) (x 3)

theorem drop_ok (hx : x ∈ tiles a w z q₀ L) : offset L x.degree ≤ x 0 := by
  have h := (mem_filter.mp hx).2
  rw [slope_eq,deg_eq] at h
  rw [offset,deg_eq]
  omega

theorem drop_inj (hx : i ≤ x 0) (hy : i ≤ y 0) (he : drop i x = drop i y) : x = y := by
  have h (j : Coord) := DFunLike.congr_fun he j
  have h₀ : x 0-i = y 0-i := h 0
  ext j
  fin_cases j
  · change x 0 = y 0
    omega
  · exact h 1
  · exact h 2
  · exact h 3

theorem drop_form (α : k) (j : ℕ) (hx : i ≤ x 0) :
    colForm α x j = lead α ^ i * colForm α (drop i x) j := by
  change (unitJet α).raw j (x 0) (x 1) (x 2) (x 3) =
    lead α ^ i * (unitJet α).raw j (x 0-i) (x 1) (x 2) (x 3)
  simp only [Jet.raw,unitJet]
  conv => lhs; rw [←Nat.add_sub_of_le hx,pow_add]
  ring

theorem lead_cancel (h : lineX α ^ m ∣ lead α ^ i * F) : lineX α ^ (m-i) ∣ F := by
  let U := xx 0 + lineX α*xx 1 + lineX α^2*xx 2 + lineX α^3*xx 3
  have eu : lead α = lineX α * U := by unfold U lead;ring
  have hn : ¬lineX α ∣ U := by
    intro hd
    have h₀ : lineX α ∣ xx 0 := by
      have he : U = xx 0 + lineX α*(xx 1 + lineX α*xx 2 + lineX α^2*xx 3) := by
        unfold U; ring
      rw [he] at hd
      exact (dvd_add_left (dvd_mul_right _ _)).mp hd
    have ht := map_dvd (MvPolynomial.eval (fun _ : Coord => (1 : Polynomial k))) h₀
    rw [lineX,MvPolynomial.eval_C,MvPolynomial.eval_X] at ht
    exact (Polynomial.prime_X_sub_C α).not_isUnit (isUnit_of_dvd_one ht)
  rw [eu,mul_pow,mul_assoc] at h
  exact (line_prime α).pow_dvd_of_dvd_mul_left _ (fun hh => hn ((line_prime α).dvd_of_dvd_pow hh))
    (cancel_line h)

end Aster71.Bevel
end
end
end BevelRank

section BevelFree
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)


abbrev Idx (a w z q₀ L m : ℕ) := ↥(keys a w z q₀ L m)
def layer (a w z q₀ L m q : ℕ) := Finset.univ.filter fun j : Idx a w z q₀ L m =>
  q = j.val.1.degree

theorem degree_at (j : ↥(layer a w z q₀ L m q)) : q = j.val.val.1.degree :=
  (mem_filter.mp j.property).2

theorem enough (j : ↥(layer a w z q₀ L m q)) : offset L q ≤ j.val.val.1 0 := by
  rw [congrArg (offset L) (degree_at j)]
  exact drop_ok (mem_sigma.mp j.val.property).1

def smaller (j : ↥(layer a w z q₀ L m q)) :
    ↥(DoubleCut.marks a w z q₀ (m-offset L q)) :=
  ⟨⟨drop (offset L q) j.val.val.1,j.val.val.2⟩,by
    obtain ⟨hx,hi⟩ := mem_sigma.mp j.val.property
    obtain ⟨ha,hw,hd,hc,_⟩ := tile.mp hx
    refine mem_sigma.mpr ⟨Hinge.inside.mpr ⟨?_,?_,hd,hc⟩,?_⟩
    · rw [deg_eq] at ha ⊢
      exact le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.sub_le _ _) le_rfl) le_rfl) le_rfl) ha
    · rw [ord_eq] at hw ⊢
      exact hw
    rw [congrArg (offset L) (degree_at j)]
    exact hi⟩

theorem smaller_inj : Function.Injective (smaller (a:=a) (w:=w) (z:=z) (q₀:=q₀) (L:=L) (m:=m) (q:=q)) := by
  intro i j he
  have hx := drop_inj (enough i) (enough j) (congrArg (fun u => u.val.1) he)
  have ht : i.val.val.2 = j.val.val.2 := congrArg (fun u => u.val.2) he
  exact Subtype.ext (Subtype.ext (Sigma.ext hx (heq_of_eq ht)))

theorem cut_rows {ι : Type} [Fintype ι] (f : ι → Form k) (d : ι → ℕ) (c : ι → k)
    (hf : ∀ j, IsHomogeneous (f j) (d j)) (hr : lineX α ^ m ∣ ∑ j, c j • f j) (q : ℕ) :
    lineX α ^ m ∣ ∑ j : ↥(univ.filter (fun j => q = d j)), c j.val • f j.val := by
  let B := (homogeneousComponent (σ:=Coord) (R:=Polynomial k) q).restrictScalars k
  have he : lineX α ^ m ∣ B (∑ j, c j • f j) := by
    rw [line_coeff] at hr ⊢
    intro x
    rw [LinearMap.restrictScalars_apply,coeff_homogeneousComponent]
    split
    · exact hr x
    exact dvd_zero _
  rw [map_sum] at he
  rw [sum_coe_sort _ (fun j => c j • f j),sum_filter]
  refine Eq.mp (congrArg (fun v => lineX α ^ m ∣ v) (sum_congr rfl ?_)) he
  intro i _
  rw [map_smul,LinearMap.restrictScalars_apply,homogeneousComponent_of_mem (hf i)]
  split <;> simp

variable [CharP k 2130706433]

theorem independent (h : DoubleCut.BalancedC a w z q₀ n) (hm : m ≤ n) (α : k) (L : ℕ) :
    LinearIndependent k (fun j : Idx a w z q₀ L m => col α m j.val.1 j.val.2) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  let f (i : Idx a w z q₀ L m) := colForm α i.val.1 i.val.2
  let d (i : Idx a w z q₀ L m) := i.val.1.degree
  have hf (i) : IsHomogeneous (f i) (d i) := by
    rw [show d i = _ from deg_eq i.val.1]
    exact raw_hom ..
  let q := d j
  let I := layer a w z q₀ L m q
  let v (i : ↥I) := colForm α (smaller i).val.1 (smaller i).val.2
  let b (i : ↥I) := c i.val
  have hs : lineX α ^ m ∣ ∑ i : ↥I, b i • f i.val :=
    cut_rows f d c hf ((project_rows α m c f).mp hc) q
  have hh (i : ↥I) : f i.val = lead α ^ offset L q * v i := drop_form α _ (enough i)
  simp_rw [hh,←mul_smul_comm,←mul_sum] at hs
  have h₀ : lineX α ^ (m-offset L q) ∣ ∑ i, b i • v i := lead_cancel hs
  have hl : LinearIndependent k (fun i : ↥I =>
      DoubleCut.columnListC α a w z q₀ (m-offset L q) (smaller i)) :=
    (h.independent ((Nat.sub_le m _).trans hm) α).comp _ smaller_inj
  exact Fintype.linearIndependent_iff.mp hl b ((project_rows α _ b v).mpr h₀)
    ⟨j,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

theorem rank (h : DoubleCut.BalancedC a w z q₀ n) (hm : m ≤ n) (α β : k) (L : ℕ) :
    finrank k (area α β a w z q₀ L m) = bill a w z q₀ L m := by
  rw [area_eq]
  have he := finrank_span_eq_card (independent h hm α L)
  rw [Fintype.card_coe,keys_card] at he
  exact he

end Aster71.Bevel
end
end
end BevelFree
