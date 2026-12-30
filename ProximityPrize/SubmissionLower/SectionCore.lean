import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1400000
noncomputable section
namespace Koala29.Sections
open Module Finset
open scoped Classical
section
variable {K R T ι : Type*} [Field K] [CommRing R] [IsDomain R] [Algebra K R]
variable [CommRing T] [IsDomain T] [Algebra K T]

/-- Polynomials that lie in V after multiplication by the chosen product. -/
def slice (V : Submodule K R) (M : R) : Submodule K R :=
  V.comap (LinearMap.mulLeft K M)

theorem mem_slice {V : Submodule K R} {M p : R} : p ∈ slice V M ↔ M*p ∈ V := Iff.rfl

theorem slice_finite (V : Submodule K R) [Module.Finite K V] {M : R} (hM : M ≠ 0) :
    Module.Finite K (slice V M) := by
  let f : slice V M →ₗ[K] V :=
    ((LinearMap.mulLeft K M).domRestrict (slice V M)).codRestrict V (fun p => p.property)
  exact Module.Finite.of_injective f (fun x y e =>
    Subtype.ext (mul_left_cancel₀ hM (congrArg Subtype.val e)))

private theorem split_image (A : Submodule K R) [Module.Finite K A] (f : R →ₗ[K] T) :
    finrank K (A.map f) + finrank K (A ⊓ LinearMap.ker f : Submodule K R) = finrank K A := by
  have h := (f.domRestrict A).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, (A.equivSubtypeMap _).finrank_eq] at h
  have he : (LinearMap.ker (f.domRestrict A)).map A.subtype = A ⊓ LinearMap.ker f := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.property,hy⟩
    · rintro ⟨h₁,h₂⟩
      exact ⟨⟨x,h₁⟩,h₂,rfl⟩
  rwa [he] at h

private theorem slice_sum (s : Finset ι) (φ : ι → R →ₐ[K] T)
    (V W : Submodule K R) [Module.Finite K V] [Module.Finite K W]
    (h : ∀ p ∈ V, (∀ i ∈ s, φ i p = 0) → p ∈ W) :
    finrank K V ≤ finrank K W + ∑ i ∈ s, finrank K (V.map (φ i).toLinearMap) := by
  induction s using Finset.induction_on generalizing V with
  | empty =>
    rw [sum_empty, add_zero]
    exact Submodule.finrank_mono (show V ≤ W from fun p hp => h p hp (by simp))
  | @insert i s hi ih =>
    let U := V ⊓ LinearMap.ker (φ i).toLinearMap
    have hu : U ≤ V := inf_le_left
    letI : Module.Finite K U := Submodule.finiteDimensional_of_le hu
    have h' : ∀ p ∈ U, (∀ j ∈ s, φ j p = 0) → p ∈ W := by
      intro p hp hφ
      apply h p hp.1
      intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · exact hp.2
      exact hφ j hj
    have hl : (∑ j ∈ s, finrank K (U.map (φ j).toLinearMap)) ≤
        ∑ j ∈ s, finrank K (V.map (φ j).toLinearMap) :=
      Finset.sum_le_sum fun j _ => Submodule.finrank_mono
        (Submodule.map_mono (f := (φ j).toLinearMap) hu)
    have he : finrank K (V.map (φ i).toLinearMap) + finrank K U = finrank K V :=
      split_image V (φ i).toLinearMap
    rw [sum_insert hi, add_left_comm, ← he]
    exact Nat.add_le_add_left ((ih U h').trans (Nat.add_le_add_left hl _)) _

private theorem product_dvd (s : Finset ι) (φ : ι → R →ₐ[K] T) (g : ι → R)
    (hd : ∀ i ∈ s, ∀ p, φ i p = 0 → g i ∣ p)
    (hf : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → φ i (g j) ≠ 0)
    (p : R) (hp : ∀ i ∈ s, φ i p = 0) :
    (∏ i ∈ s, g i) ∣ p := by
  induction s using Finset.induction_on generalizing p with
  | empty => simp
  | @insert i s hi ih =>
    obtain ⟨q,rfl⟩ := hd i (mem_insert_self ..) p (hp _ (mem_insert_self ..))
    have hm : ∀ j ∈ s, φ j q = 0 := by
      intro j hj
      have hv := hp j (mem_insert_of_mem hj)
      rw [map_mul] at hv
      exact (mul_eq_zero.mp hv).resolve_left
        (hf j (mem_insert_of_mem hj) i (mem_insert_self ..) (by rintro rfl; contradiction))
    rw [prod_insert hi]
    exact mul_dvd_mul_left _
      (ih (fun j hj => hd j (mem_insert_of_mem hj))
        (fun j hj k hk => hf j (mem_insert_of_mem hj) k (mem_insert_of_mem hk)) q hm)

theorem product_rank (V : Submodule K R) [Module.Finite K V] (s : Finset ι)
    (φ : ι → R →ₐ[K] T) (g : ι → R)
    (hn : ∀ i ∈ s, g i ≠ 0)
    (hd : ∀ i ∈ s, ∀ p, φ i p = 0 → g i ∣ p)
    (hf : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → φ i (g j) ≠ 0) :
    finrank K V ≤ finrank K (slice V (∏ i ∈ s, g i)) +
      ∑ i ∈ s, finrank K (V.map (φ i).toLinearMap) := by
  let M := ∏ i ∈ s, g i
  have hm : M ≠ 0 := prod_ne_zero_iff.mpr hn
  let f := LinearMap.mulLeft K M
  have hi : Function.Injective f := fun _ _ h => mul_left_cancel₀ hm h
  letI := slice_finite V hm
  rw [((slice V M).equivMapOfInjective f hi).finrank_eq]
  apply slice_sum
  intro p hp h
  obtain ⟨q,rfl⟩ := product_dvd s φ g hd hf p h
  exact ⟨q,hp,rfl⟩
end
end Koala29.Sections
end
