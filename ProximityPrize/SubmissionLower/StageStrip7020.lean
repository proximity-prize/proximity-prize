import ProximityPrize.SubmissionLower.MiddlePrices7019

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

/-!
# Removing a common terminal factor from each earlier partner

At stage s, the entire terminal product occurs to power g + 1. Away
from its zeros, cancellation preserves the required Hasse vanishing.
At least one derivative of the remaining quotient gives a proper cut.
-/

namespace Koala7000.Cascade26A
open Polynomial MvPolynomial Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4)
open Koala7014.Bezout4Cap (Cap4 Class4 Chamber4 addCap4 scaleCap4 addClass4 scaleClass4
  leCap4 leClass4 leCap4_refl Support4Cap HasCap4 hasCap4_mono)
open Koala7000.StaticSurface (exactCap4 chamber4_exactCap4 exactCap4_mul)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.MiddleBanks (BankRow)
open Koala7014.CascadePair (coord5)
open Koala7014.ReverseCheck (rowClass4 residual19 stagePartner20)
open scoped Polynomial BigOperators

noncomputable section

/-- Exact 5-coordinate class `((d, t, u, w), deg_z)` of a `Poly4` polynomial. -/
def exactClass4 (f : Poly4) : Class4 := (exactCap4 f, f.degreeOf 3)

lemma chamber4_exactClass4 (f : Poly4) : Chamber4 (exactClass4 f).1 :=
  chamber4_exactCap4 f

lemma hasCap4_exactClass4 (f : Poly4) : HasCap4 f (exactClass4 f) := by
  intro m hm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [exactClass4, MvPolynomial.degreeOf_eq_sup]
    exact Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 3) hm
  · exact Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 2) hm
  · exact Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 1 + s 2) hm
  · exact Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 1 + 2 * s 2) hm
  · exact Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 0 + s 1 + s 2) hm

lemma leClass4_exactClass4_of_hasCap4 {f : Poly4} {c : Class4} (h : HasCap4 f c) :
    leClass4 (exactClass4 f) c := by
  refine ⟨⟨Finset.sup_le fun m hm => (h m hm).2.2.2.2,
    Finset.sup_le fun m hm => (h m hm).2.2.1,
    Finset.sup_le fun m hm => (h m hm).2.1,
    Finset.sup_le fun m hm => (h m hm).2.2.2.1⟩, ?_⟩
  rw [exactClass4, MvPolynomial.degreeOf_eq_sup]
  exact Finset.sup_le fun m hm => (h m hm).1

lemma leClass4_mk {c1 : Cap4} {a1 d2 t2 u2 w2 a2 : ℕ}
    (hd : c1.1 ≤ d2) (ht : c1.2.1 ≤ t2) (hu : c1.2.2.1 ≤ u2) (hw : c1.2.2.2 ≤ w2) (ha : a1 ≤ a2) :
    leClass4 (c1, a1) ((d2, t2, u2, w2), a2) :=
  ⟨⟨hd, ht, hu, hw⟩, ha⟩

lemma exactClass4_mul {f g : Poly4} (hf : f ≠ 0) (hg : g ≠ 0) :
    exactClass4 (f * g) = addClass4 (exactClass4 f) (exactClass4 g) := by
  unfold exactClass4 addClass4
  rw [exactCap4_mul hf hg, MvPolynomial.degreeOf_mul_eq hf hg]

lemma exactClass4_one : exactClass4 1 = ((0, 0, 0, 0), 0) := by
  have h0 : HasCap4 (1 : Poly4) ((0, 0, 0, 0), 0) := by
    intro m hm
    have hm0 : m = 0 := by
      rw [show (1 : Poly4) = MvPolynomial.C 1 from rfl] at hm
      exact Finset.mem_singleton.mp (MvPolynomial.support_C_subset hm)
    subst hm0; simp [Support4Cap]
  have hle := leClass4_exactClass4_of_hasCap4 h0
  rcases h : exactClass4 1 with ⟨⟨d, t, u, w⟩, a⟩
  rw [h] at hle; simp only [leClass4, leCap4] at hle
  have hd : d = 0 := Nat.eq_zero_of_le_zero hle.1.1
  have ht : t = 0 := Nat.eq_zero_of_le_zero hle.1.2.1
  have hu : u = 0 := Nat.eq_zero_of_le_zero hle.1.2.2.1
  have hw : w = 0 := Nat.eq_zero_of_le_zero hle.1.2.2.2
  have ha : a = 0 := Nat.eq_zero_of_le_zero hle.2
  subst hd; subst ht; subst hu; subst hw; subst ha; rfl

lemma exactClass4_prod {ι : Type*} (s : Finset ι) (f : ι → Poly4)
    (hne : ∀ i ∈ s, f i ≠ 0) :
    exactClass4 (∏ i ∈ s, f i) =
      ((∑ i ∈ s, (exactClass4 (f i)).1.1,
        ∑ i ∈ s, (exactClass4 (f i)).1.2.1,
        ∑ i ∈ s, (exactClass4 (f i)).1.2.2.1,
        ∑ i ∈ s, (exactClass4 (f i)).1.2.2.2),
       ∑ i ∈ s, (exactClass4 (f i)).2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [exactClass4_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, exactClass4_mul (hne a (Finset.mem_insert_self _ _))
      (Finset.prod_ne_zero_iff.mpr fun i hi => hne i (Finset.mem_insert_of_mem hi))]
    rw [ih (fun i hi => hne i (Finset.mem_insert_of_mem hi))]
    simp [addClass4, addCap4, Finset.sum_insert ha]

lemma exactClass4_pow {f : Poly4} (hf : f ≠ 0) (n : ℕ) :
    exactClass4 (f ^ n) = scaleClass4 n (exactClass4 f) := by
  induction n with
  | zero => simp [exactClass4_one, scaleClass4, scaleCap4]
  | succ n ih =>
    rw [pow_succ, exactClass4_mul (pow_ne_zero n hf) hf, ih]
    simp only [addClass4, addCap4, scaleClass4, scaleCap4, Prod.mk.injEq]
    refine ⟨⟨by ring, by ring, by ring, by ring⟩, by ring⟩

lemma exactClass4_le_of_dvd {f g : Poly4} (hg : g ≠ 0) (hdvd : f ∣ g) :
    leClass4 (exactClass4 f) (exactClass4 g) := by
  obtain ⟨q, rfl⟩ := hdvd
  have hf : f ≠ 0 := left_ne_zero_of_mul hg
  have hq : q ≠ 0 := right_ne_zero_of_mul hg
  rw [exactClass4_mul hf hq]
  simp only [leClass4, leCap4, addClass4, addCap4]
  exact ⟨⟨Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _⟩,
    Nat.le_add_right _ _⟩

lemma chamber_stagePartner20 (r : BankRow) (R : Cap4) : Chamber4 (stagePartner20 r R).1 := by
  simp only [Chamber4, stagePartner20, residual19]; omega

private lemma stage_cap20 {p q : Class4} {r : BankRow} {R : Cap4}
    (hq : Chamber4 q.1) (hp : leCap4 (scaleCap4 (r.g + 1) R) p.1)
    (hle : leClass4 (addClass4 p q) (rowClass4 r)) : leClass4 q (stagePartner20 r R) := by
  simp only [Chamber4, leClass4, leCap4, addClass4, addCap4, stagePartner20, residual19] at hq hp hle ⊢
  omega

private lemma stage_cancel20 {D Q : Poly4} (x : Fin 4 → BaseField)
    (hD : MvPolynomial.eval x D ≠ 0) (g : ℕ)
    (hv : ∀ i ≤ g, MvPolynomial.eval x (hasseZ4 i (D * Q)) = 0) :
    ∀ i ≤ g, MvPolynomial.eval x (hasseZ4 i Q) = 0 := by
  classical
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    have h := hv i hi
    rw [hasseZ4_mul, map_sum, Finset.sum_eq_single (0, i)] at h
    · simp only [map_mul, hasseZ4_zero] at h
      exact (mul_eq_zero.mp h).resolve_left hD
    · intro k hk hne
      have hsum : k.1 + k.2 = i := Finset.mem_antidiagonal.mp hk
      have hlt : k.2 < i := by
        by_contra h
        exact hne (Prod.ext (by omega) (by omega))
      rw [map_mul, ih k.2 hlt (by omega), mul_zero]
    · exact fun h => (h (Finset.mem_antidiagonal.mpr (by simp))).elim

theorem stripped_partner20 (B : Finset Poly4) (R : Cap4) (r : BankRow)
    (x : K → Fin 4 → BaseField) (P θ : Poly4) (S : Finset K)
    (hR : ∀ i : Fin 4, coord5 (R, 0) i.castSucc ≤ ∑ η ∈ B, coord5 (exactClass4 η) i.castSucc)
    (hB : ∀ η ∈ B, η ≠ 0) (hp : P ≠ 0) (hc : HasCap4 P (rowClass4 r))
    (hd : (∏ η ∈ B, η ^ (r.g + 1)) ∣ P)
    (hk : ∃ j ≤ r.g, ¬ θ ∣ hasseZ4 j P)
    (hv : ∀ j ≤ r.g, ∀ γ ∈ S, MvPolynomial.eval (x γ) (hasseZ4 j P) = 0)
    (hn : ∀ γ ∈ S, ∀ η ∈ B, MvPolynomial.eval (x γ) η ≠ 0) :
    ∃ G : Poly4, ¬ θ ∣ G ∧ HasCap4 G (stagePartner20 r R) ∧
      ∀ γ ∈ S, MvPolynomial.eval (x γ) G = 0 := by
  classical
  let D := ∏ η ∈ B, η
  have hd0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr hB
  rw [Finset.prod_pow] at hd
  obtain ⟨Q, hq⟩ := hd
  change P = D ^ (r.g + 1) * Q at hq
  have hq0 : Q ≠ 0 := right_ne_zero_of_mul (hq ▸ hp : D ^ (r.g + 1) * Q ≠ 0)
  have hcap : HasCap4 Q (stagePartner20 r R) := by
    have h := leClass4_exactClass4_of_hasCap4 hc
    rw [hq, exactClass4_mul (pow_ne_zero _ hd0) hq0, exactClass4_pow hd0] at h
    refine hasCap4_mono (stage_cap20 (chamber4_exactClass4 _) ?_ h) (hasCap4_exactClass4 Q)
    unfold D
    rw [exactClass4_prod B (fun η => η) hB]
    exact ⟨Nat.mul_le_mul_left _ (hR 0), Nat.mul_le_mul_left _ (hR 1),
      Nat.mul_le_mul_left _ (hR 2), Nat.mul_le_mul_left _ (hR 3)⟩
  have hk' : ∃ j ≤ r.g, ¬ θ ∣ hasseZ4 j Q := by
    by_contra! h
    obtain ⟨i, hi, hnd⟩ := hk
    apply hnd
    rw [hq, hasseZ4_mul]
    refine Finset.dvd_sum fun k hmem => ?_
    have hsum : k.1 + k.2 = i := Finset.mem_antidiagonal.mp hmem
    exact dvd_mul_of_dvd_right (h k.2 (by omega)) _
  obtain ⟨j, hj, hnd⟩ := hk'
  refine ⟨hasseZ4 j Q, hnd, hasCap4_mono ?_ (hasCap4_hasseZ4 j hcap), ?_⟩
  · exact ⟨leCap4_refl _, Nat.sub_le _ _⟩
  intro γ hγ
  have hn' : MvPolynomial.eval (x γ) (D ^ (r.g + 1)) ≠ 0 := by
    unfold D; rw [map_pow, map_prod]
    exact pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr (hn γ hγ))
  exact stage_cancel20 _ hn' r.g (fun i hi => by rw [← hq]; exact hv i hi γ hγ) j hj

end
end Koala7000.Cascade26A
