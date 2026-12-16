import ProximityPrize.SubmissionBinaryLower.P64C7Truncation
import ProximityPrize.SubmissionBinaryLower.P64C6Weights
set_option Elab.async false

-- merged module P64C7Boxes
section Merged_P64C7Boxes
set_option Elab.async false

/-!
# Coefficient boxes in the bounded-pole rank comparison
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace P64C7Boxes

open P64C6Boxes P64Found

def inputBox (s h q e : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  box h (fun _ => s) (fun b => e + 1 - q * b)

def broadBox (s h q e : ℕ) : Finset (ℕ × ℕ × ℕ) := inputBox s (h + s) q (e + q * s)

def multiplesBox (s q d e : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  box s (fun _ => s) (fun b => e + q * s + 1 - (d + q * b))

lemma mem_input (s h q e a b l : ℕ) :
    (a, b, l) ∈ inputBox s h q e ↔ a < s ∧ b < h ∧ q * b + l ≤ e := by
  rw [inputBox, mem_box]
  omega

lemma mem_broad (s h q e a b l : ℕ) :
    (a, b, l) ∈ broadBox s h q e ↔ a < s ∧ b < h + s ∧ q * b + l ≤ e + q * s :=
  mem_input s (h + s) q (e + q * s) a b l

lemma mem_multiples (s q d e a b l : ℕ) :
    (a, b, l) ∈ multiplesBox s q d e ↔ a < s ∧ b < s ∧ d + q * b + l ≤ e + q * s := by
  rw [multiplesBox, mem_box]
  omega

lemma card_input (s h q e : ℕ) :
    (inputBox s h q e).card = ∑ b ∈ Finset.range h, s * (e + 1 - q * b) := card_box _ _ _

lemma card_multiples (s q d e : ℕ) :
    (multiplesBox s q d e).card =
      ∑ b ∈ Finset.range s, s * (e + q * s + 1 - (d + q * b)) := card_box _ _ _

private def liftTag (p : ℕ × ℕ) : ℕ ↪ ℕ × ℕ × ℕ where
  toFun l := (p.1, p.2, l)
  inj' _ _ he := congrArg (fun t : ℕ × ℕ × ℕ => t.2.2) he

def liftSlice (p : ℕ × ℕ) (L : ℕ) : Finset (ℕ × ℕ × ℕ) := (Finset.range L).map (liftTag p)

lemma mem_liftSlice (p : ℕ × ℕ) (L a b l : ℕ) :
    (a, b, l) ∈ liftSlice p L ↔ (a, b) = p ∧ l < L := by
  simp only [liftSlice, Finset.mem_map, Finset.mem_range]
  constructor
  · rintro ⟨l', hl, he⟩
    have h1 : p.1 = a := congrArg (fun t : ℕ × ℕ × ℕ => t.1) he
    have h2 : p.2 = b := congrArg (fun t : ℕ × ℕ × ℕ => t.2.1) he
    have h3 : l' = l := congrArg (fun t : ℕ × ℕ × ℕ => t.2.2) he
    exact ⟨Prod.ext h1.symm h2.symm, h3 ▸ hl⟩
  · rintro ⟨he, hl⟩
    subst p
    exact ⟨l, hl, rfl⟩

def lifted (Λ : Finset (ℕ × ℕ)) (q E : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  Λ.biUnion fun p => liftSlice p (E + 1 - q * p.2)

lemma mem_lifted (Λ : Finset (ℕ × ℕ)) (q E a b l : ℕ) :
    (a, b, l) ∈ lifted Λ q E ↔ (a, b) ∈ Λ ∧ q * b + l ≤ E := by
  simp only [lifted, Finset.mem_biUnion, mem_liftSlice]
  constructor
  · rintro ⟨p, hp, he, hl⟩
    subst p
    exact ⟨hp, by change l < E + 1 - q * b at hl; omega⟩
  · rintro ⟨hp, hl⟩
    exact ⟨(a, b), hp, rfl, by change l < E + 1 - q * b; omega⟩

theorem card_lifted (Λ : Finset (ℕ × ℕ)) (q E : ℕ) :
    (lifted Λ q E).card = ∑ p ∈ Λ, (E + 1 - q * p.2) := by
  rw [lifted, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro p _
    simp [liftSlice]
  · intro p _ p' _ hne
    apply Finset.disjoint_left.mpr
    rintro ⟨a, b, l⟩ h1 h2
    exact hne (((mem_liftSlice _ _ _ _ _).mp h1).1.symm.trans
      ((mem_liftSlice _ _ _ _ _).mp h2).1)

theorem lifted_lower (Λ : Finset (ℕ × ℕ)) (q E ν : ℕ)
    (hΛ : ∀ p ∈ Λ, p.2 < ν) :
    Λ.card * (E + 1 - q * (ν - 1)) ≤ (lifted Λ q E).card := by
  rw [card_lifted]
  calc Λ.card * (E + 1 - q * (ν - 1)) = ∑ _ ∈ Λ, (E + 1 - q * (ν - 1)) := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro p hp
      have hmul := Nat.mul_le_mul_left q (show p.2 ≤ ν - 1 by have := hΛ p hp; omega)
      omega

variable {F : Type*} [Field F]

lemma lifted_support (Λ : Finset (ℕ × ℕ)) (q E : ℕ)
    (R : Polynomial (Polynomial (Polynomial F))) (hR : R ∈ supp (lifted Λ q E))
    (a b : ℕ) (hp : (a, b) ∉ Λ) : (R.coeff b).coeff a = 0 := by
  ext l
  exact hR a b l (fun ht => hp ((mem_lifted Λ q E a b l).mp ht).1)

end P64C7Boxes
end ProximityPrize.SubmissionBinaryLower

end Merged_P64C7Boxes

-- merged module P64C7Lift
section Merged_P64C7Lift
set_option Elab.async false

/-!
# Lifting independent monomials from the fraction field

The WS/HS basis is chosen over `F(Z)`. Its independence implies that the
bounded `F[Z]`-span of the same monomials meets `(U^s,V^s,S)` only at zero.
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace P64C7Lift

open Polynomial P64Found P64C7 P64C7Boxes

variable {F : Type*} [Field F]

noncomputable local instance : CommRing (Polynomial F) := AddMonoidAlgebra.commRing
noncomputable local instance : CommRing (Polynomial (Polynomial F)) := AddMonoidAlgebra.commRing
noncomputable local instance : CommRing (Polynomial (Polynomial (Polynomial F))) := AddMonoidAlgebra.commRing

local notation "Tri" => Polynomial (Polynomial (Polynomial F))
local notation "Frac" => FractionRing (Polynomial F)

noncomputable def toFrac : Tri →+* Polynomial (Polynomial Frac) :=
  Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap (Polynomial F) Frac))

lemma toFrac_mem_boxIdeal (s : ℕ) (S R : Tri) (hR : R ∈ boxIdeal s S) :
    toFrac R ∈ boxIdeal s (toFrac S) := by
  classical
  have hmap : Ideal.map toFrac (boxIdeal s S) ≤ boxIdeal s (toFrac S) := by
    rw [boxIdeal, Ideal.map_span]
    apply Ideal.span_le.mpr
    rintro _ ⟨r, hr, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl
    · simpa [toFrac] using U_pow_mem s (toFrac S)
    · simpa [toFrac] using V_pow_mem s (toFrac S)
    · exact S_mem _ _
  exact hmap (Ideal.mem_map_of_mem toFrac hR)

lemma toFrac_atU0 (S : Tri) :
    (toFrac S).map (Polynomial.constantCoeff (R := Frac)) =
      (S.map (Polynomial.constantCoeff (R := Polynomial F))).map (algebraMap (Polynomial F) Frac) := by
  ext b
  simp [toFrac, Polynomial.coeff_map]

lemma toFrac_order (S : Tri) (μ : ℕ) (hS : OrdAtLeast μ S) : OrdAtLeast μ (toFrac S) := by
  intro a b hab
  simp [toFrac, Polynomial.coeff_map, hS a b hab]

lemma toFrac_eq_sum (R : Tri) (Λ : Finset (ℕ × ℕ))
    (hR : ∀ a b, (a, b) ∉ Λ → (R.coeff b).coeff a = 0) :
    toFrac R = ∑ p ∈ Λ, algebraMap (Polynomial F) Frac ((R.coeff p.2).coeff p.1) •
      mono (K := Frac) p.1 p.2 := by
  classical
  rw [← Finset.sum_coe_sort]
  apply Polynomial.ext
  intro b
  apply Polynomial.ext
  intro a
  rw [coeff_sum_mono]
  simp only [toFrac, Polynomial.coe_mapRingHom, Polynomial.coeff_map]
  by_cases hp : (a, b) ∈ Λ
  · simp [hp]
  · simp [hp, hR a b hp]

theorem exists_lifted_independent (s μ ν : ℕ) (S : Tri) (R'' : Polynomial (Polynomial F))
    (hS : OrdAtLeast μ S)
    (hS0 : S.map (Polynomial.constantCoeff (R := Polynomial F)) = Polynomial.X ^ ν * R'')
    (hu : R''.coeff 0 ≠ 0) :
    ∃ Λ : Finset (ℕ × ℕ), (∀ p ∈ Λ, p.1 < s ∧ p.2 < min ν s) ∧
      (tri s).card - (tri (s - μ)).card ≤ Λ.card ∧
      ∀ q E (R : Tri), R ∈ supp (lifted Λ q E) → R ∈ boxIdeal s S → R = 0 := by
  classical
  let f : Polynomial F →+* Frac := algebraMap (Polynomial F) Frac
  have hf : Function.Injective f := IsFractionRing.injective (Polynomial F) Frac
  have hS0' : (toFrac S).map (Polynomial.constantCoeff (R := Frac)) =
      Polynomial.X ^ ν * R''.map f := by
    rw [toFrac_atU0, hS0, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
  have hu' : (R''.map f).coeff 0 ≠ 0 := by
    intro hz
    apply hu
    apply hf
    simpa using hz
  obtain ⟨Λ, hΛ, hcard, hind⟩ := exists_indep_monomials s μ ν (toFrac S) (R''.map f)
    (toFrac_order S μ hS) hS0' hu'
  refine ⟨Λ, hΛ, hcard, ?_⟩
  intro q E R hRT hRJ
  have hm := toFrac_mem_boxIdeal s S R hRJ
  rw [toFrac_eq_sum R Λ (lifted_support Λ q E R hRT)] at hm
  have hz := hind (fun p => f ((R.coeff p.2).coeff p.1)) hm
  apply Polynomial.ext
  intro b
  apply Polynomial.ext
  intro a
  by_cases hp : (a, b) ∈ Λ
  · apply hf
    simpa using hz (a, b) hp
  · exact lifted_support Λ q E R hRT a b hp

end P64C7Lift
end ProximityPrize.SubmissionBinaryLower

end Merged_P64C7Lift
