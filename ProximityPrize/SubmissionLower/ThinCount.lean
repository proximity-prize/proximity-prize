import ProximityPrize.SubmissionLower.ThinCore
import ProximityPrize.SubmissionLower.ThinGrades
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 9000
set_option maxHeartbeats 1200000
namespace Koala6971.Order2.Thin
noncomputable section
open scoped BigOperators
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]

def Priced (W : Submodule K R) (m : ℕ) :=
  Module.Finite K W ∧ Module.finrank K W ≤ m

theorem Priced.add {W U : Submodule K R} {m n : ℕ}
    (h : Priced W m) (i : Priced U n) : Priced (W ⊔ U) (m+n) := by
  obtain ⟨hW,h₁⟩ := h
  obtain ⟨hU,h₂⟩ := i
  exact ⟨inferInstance,(Submodule.finrank_add_le_finrank_add_finrank W U).trans
    (Nat.add_le_add h₁ h₂)⟩

theorem Priced.total {ι : Type} (s : Finset ι) (V : ι → Submodule K R) (m : ι → ℕ)
    (h : ∀ i ∈ s, Priced (V i) (m i)) :
    Priced (s.sup V) (∑ i ∈ s,m i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty,Finset.sum_empty]
    exact ⟨inferInstance,by simp⟩
  | @insert a s ha ih =>
    rw [Finset.sup_insert,Finset.sum_insert ha]
    exact (h a (by simp)).add (ih (fun i hi => h i (by simp [hi])))

theorem pricedSpan (K : Type) [Field K] [Algebra K R] {ι : Type} [Fintype ι] (f : ι → R) :
    Priced (Submodule.span K (Set.range f)) (Fintype.card ι) := by
  exact ⟨Module.Finite.span_of_finite K (Set.finite_range f),finrank_range_le_card (R:=K) f⟩

theorem Priced.down {V W : Submodule K R} {m : ℕ}
    (p : Priced V m) (h : W ≤ V) : Priced W m := by
  obtain ⟨hV,h₁⟩ := p
  exact ⟨Submodule.finiteDimensional_of_le h, (Submodule.finrank_mono h).trans h₁⟩

theorem Priced.weak {W : Submodule K R} {m n : ℕ}
    (p : Priced W m) (h : m ≤ n) : Priced W n := ⟨p.1,p.2.trans h⟩

private theorem loss (q C : ℕ) :
    (∑ l ∈ Finset.range (C+1), (q-l)) ≤ q*(q+1)/2 := by
  calc
    _ ≤ ∑ i ∈ Finset.range (q+1), (q-i) := by
      rcases le_total C q with h|h
      · exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
      · exact le_of_eq (Eq.symm (Finset.sum_subset (Finset.range_mono (by omega)) (by
          intro i hi hn
          simp only [Finset.mem_range] at hn
          omega)))
    _ = _ := by
      have eq := Finset.sum_range_reflect id (q+1)
      simp only [id_eq,Nat.add_sub_cancel,Finset.sum_range_id] at eq
      rw [eq,Nat.mul_comm]

theorem count (B J C q a k : ℕ) (hq : q ≤ B) (ha : a+k = q) :
    (∑ l ∈ Finset.range (C+1), cut B J C l a k) ≤
      (C+1)*(B+J-q) + tax a k := by
  have eq (l : ℕ) : cut B J C l a k = (B+J-q)+((a-l)+(k-(C-l))) := by unfold cut; omega
  simp_rw [eq]
  have eq' := Finset.sum_range_reflect (fun i : ℕ => k-i) (C+1)
  simp only [Nat.add_sub_cancel] at eq'
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,
    smul_eq_mul,eq']
  exact Nat.add_le_add_left (Nat.add_le_add (loss a C) (loss k C)) _

variable (K) (t seed valY valP valQ : R) (B J C : ℕ) (g : K)

def atSeed (e : Fin 3 →₀ ℕ) (l : ℕ) : Submodule K R :=
  Submodule.span K (Set.range (fun i : Fin (cut B J C l (e 0) (e 1 + e 2)) =>
    basisTerm t seed valY valP valQ g B i.val l (e 0) (e 1) (e 2)))

def shortSpan : Submodule K R :=
  (Finset.range (B+1)).sup fun q =>
    (gradeExpFinset2 B J q).sup fun e =>
      (Finset.range (C+1)).sup (atSeed K t seed valY valP valQ B J C g e)

theorem priced :
    Priced (shortSpan K t seed valY valP valQ B J C g)
      ((C+1)*poleRows2 B J + momentN B J) := by
  unfold shortSpan poleRows2 momentN
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Priced.total
  intro q hq
  have hqb : q ≤ B := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
  have hrow (e : Fin 3 →₀ ℕ) (he : e ∈ gradeExpFinset2 B J q) :
      Priced ((Finset.range (C+1)).sup (atSeed K t seed valY valP valQ B J C g e))
        ((C+1)*(B+J-q) + tax (e 0) (e 1 + e 2)) := by
    have heq : e 0 + (e 1 + e 2) = q := by
      rw [← Nat.add_assoc]
      exact (Finset.mem_filter.mp he).2
    refine (Priced.total _ _ _ ?_).weak (count B J C q _ _ hqb heq)
    intro l _
    unfold atSeed
    simpa only [Fintype.card_fin] using pricedSpan K
      (fun i : Fin (cut B J C l (e 0) (e 1 + e 2)) =>
        basisTerm t seed valY valP valQ g B i.val l (e 0) (e 1) (e 2))
  refine (Priced.total _ _ _ hrow).weak ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,card_gradeExpFinset2 hqb,grade_tax B J q hqb]
  unfold tax
  exact le_of_eq (by ring)
theorem short_mem (ht : t^(B+J) = 0)
    (hy : ∃ y, valY - algebraMap K R g * seed = t*y)
    (hp : ∃ y, t*valP - valY + algebraMap K R g * seed = t^2*y)
    (hc : ∃ y, t^2*valQ - t*valP + valY - algebraMap K R g * seed = t^3*y)
    (i l a b c : ℕ) (hl : l ≤ C) (hq : a+b+c ≤ B) (hj : b+2*c ≤ J) :
    jetTerm t seed valY valP valQ i l a b c ∈ shortSpan K t seed valY valP valQ B J C g := by
  apply diagonal ht hy hp hc _ i l a b c hl hq hj
  intro i l a b c hl hq hj hi
  let e : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![a,b,c]
  have he : e ∈ gradeExpFinset2 B J (a+b+c) := by
    apply Finset.mem_filter.mpr
    exact ⟨mem_jetExpFinset.mpr ⟨hq,hj⟩,rfl⟩
  unfold shortSpan
  apply Finset.le_sup (f:=fun q => (gradeExpFinset2 B J q).sup fun e =>
    (Finset.range (C+1)).sup (atSeed K t seed valY valP valQ B J C g e))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hq))
  apply Finset.le_sup (f:=fun e => (Finset.range (C+1)).sup
    (atSeed K t seed valY valP valQ B J C g e)) he
  apply Finset.le_sup (f:=atSeed K t seed valY valP valQ B J C g e)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))
  exact Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩

end
end Koala6971.Order2.Thin
