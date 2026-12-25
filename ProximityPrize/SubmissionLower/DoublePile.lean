import ProximityPrize.SubmissionLower.DoubleReserve

set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.DoubleCut
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



open Hinge (pool inside charge space)

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

def count (a w z q₀ : ℕ) := (Hinge.pool a w z q₀).card
def shelf (k : Type) [Field k] (l a w z q₀ : ℕ) := Banner.palette l (cell k a w z q₀)
def stack (k : Type) [Field k] (l a w z q₀ h : ℕ) := Banner.palette l (stock k a w z q₀ 0 h)

theorem in_shelf : P ∈ shelf k l a w z q₀ ↔ P.natDegree≤l ∧ ∀ i,P.coeff i ∈ cell k a w z q₀ :=
  mem_palette

theorem in_stack : P ∈ stack k l a w z q₀ h ↔ P.natDegree≤l ∧ ∀ i,P.coeff i ∈ stock k a w z q₀ 0 h :=
  mem_palette

theorem stack_le : stack k l a w z q₀ h ≤ shelf k l a w z q₀ := palette_mono le_rfl stock_le

theorem stock_full : stock k a w z q₀ d n ≤ physical k a w w d n := fun _ hf => relax hf

theorem stack_full : stack k l a w z q₀ h ≤ slab k l a w h := palette_mono le_rfl stock_full

theorem shelf_full : shelf k l a w z q₀ ≤ rack k l a w :=
  palette_mono le_rfl (fun _ hf => (Clipped.caps.mp (caps.mp hf).1).1)

instance finite_stack : Module.Finite k (stack k l a w z q₀ h) :=
  Submodule.finiteDimensional_of_le stack_full

theorem stack_dim (k : Type) [Field k] (l a w z q₀ h : ℕ) :
    finrank k (stack k l a w z q₀ h)=(l+1)*(h*count a w z q₀) := by
  rw [stack,palette_dim,stock_dim,Hinge.space]
  simp [count,smul_eq_mul,mul_comm]

theorem cell_mono (ha : a≤b) : cell k a w z q₀ ≤ cell k b w z q₀ := by
  intro F hF
  exact caps.mpr ⟨box_mono ha le_rfl le_rfl (caps.mp hF).1,(caps.mp hF).2⟩

theorem shelf_product (hF : F ∈ cell k b u r r₀) (hP : P ∈ shelf k l a w z q₀) :
    LC F * P ∈ shelf k l (b+a) (u+w) (r+z) (r₀+q₀) := by
  obtain ⟨hd,h⟩ := in_shelf.mp hP
  refine in_shelf.mpr ⟨(Polynomial.natDegree_C_mul_le ..).trans hd,fun i => ?_⟩
  rw [Polynomial.coeff_C_mul]
  exact product hF (h i)

theorem shelf_const (D : Polynomial k) (hP : P ∈ shelf k l a w z q₀) :
    LC (cc D) * P ∈ shelf k l a w z q₀ := by
  have hc : cc D ∈ cell k 0 0 0 0 := caps.mpr ⟨const_box D,WeightCap.const _⟩
  simpa only [zero_add] using shelf_product hc hP

theorem thin (hh : 0<h) :
    F ∈ stock k a w z q₀ 0 h ↔ F ∈ cell k a w z q₀ ∧ ∀ x,(F.coeff x).natDegree<h := by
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
    (hF : F ∈ cell k a w z q₀) : repaint f F ∈ cell k a w z q₀ := by
  refine member.mpr fun x hx => member.mp hF x ?_
  by_contra he
  exact mem_support_iff.mp hx (by rw [repaint_coeff f hf,notMem_support_iff.mp he,hf])

theorem divide_cell (hD : 0<D.natDegree) (hF : F ∈ cell k a w z q₀) :
    ∃ G ∈ stock k a w z q₀ 0 D.natDegree,∃ R ∈ cell k a w z q₀,F=G+cc D*R := by
  have hd : (0:Polynomial k)%D=0 := by simp
  have hq : (0:Polynomial k)/D=0 := by simp
  refine ⟨repaint (· % D) F,(thin hD).mpr ⟨paint _ hd hF,fun x => ?_⟩,
    repaint (· / D) F,paint _ hq hF,?_⟩
  · rw [repaint_coeff _ hd]
    exact Polynomial.natDegree_mod_lt _ hD.ne'
  ext x : 1
  rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,MvPolynomial.coeff_C_mul,repaint_coeff _ hd,repaint_coeff _ hq]
  exact (EuclideanDomain.mod_add_div _ _).symm

theorem divide_shelf (hD : 0<D.natDegree) (hP : P ∈ shelf k l a w z q₀) :
    ∃ Q ∈ stack k l a w z q₀ D.natDegree,∃ S ∈ shelf k l a w z q₀,P=Q+LC (cc D)*S := by
  obtain ⟨hd,h⟩ := in_shelf.mp hP
  have hp (i : Fin (l+1)) := divide_cell hD (h i.val)
  choose G hG R hR he using hp
  let v (i : Fin (l+1)) : stock k a w z q₀ 0 D.natDegree := ⟨G i,hG i⟩
  let rows₀ (i : Fin (l+1)) : cell k a w z q₀ := ⟨R i,hR i⟩
  refine ⟨collect l _ v,⟨v,rfl⟩,collect l _ rows₀,⟨rows₀,rfl⟩,?_⟩
  apply Polynomial.ext
  intro i
  rw [Polynomial.coeff_add,Polynomial.coeff_C_mul]
  rcases lt_or_ge i (l+1) with hi|hi
  · rw [collect_low v hi,collect_low rows₀ hi]
    exact he ⟨i,hi⟩
  rw [collect_high v hi,collect_high rows₀ hi,mul_zero,add_zero]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)


end Aster71.DoubleCut
end
end
