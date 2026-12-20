import ProximityPrize.SubmissionLower.ContactCharge7024
import ProximityPrize.SubmissionLower.WeightedBezout7024

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

/-! Isolation at a marked point with several possible incident surfaces. -/

namespace Koala7024.Contact

open Finset
open K1_14 (L)
open Koala7000.IsolatedJet22J (Poly4 BaseField)
open Koala7000.Bezout3Cap (DimLE4 dimLE4_after_section dimLE4_of_le)
open Koala7014.Bezout4Cap (Class4 HasCap4 hasCap4_C_mul hasCap4_sum)
open Koala7000.FloorBeforeFrob (exists_not_mem_finset_proper_subspace)
open Koala7014.CascadePair (minimalPrime_pair_dim2)
open scoped Classical

noncomputable section

/-- A single linear combination of the first r auxiliary equations misses
every prime in a finite list on which the string stops before r. -/
theorem avoid_low {D : ℕ → Poly4} {g r : ℕ} {y : Class4}
    (hcap : ∀ i < g, HasCap4 (D i) y) (hr : r ≤ g)
    (T : Finset (Ideal Poly4)) (hT : ∀ S ∈ T, weight D g S < r) :
    ∃ q : Poly4, HasCap4 q y ∧ (∀ S ∈ T, q ∉ S) ∧
      ∀ S : Ideal Poly4, (∀ i < r, D i ∈ S) → q ∈ S := by
  classical
  haveI : Infinite L := Koala7000.StaticDiff.infinite_L
  let ι : L →+* BaseField := algebraMap L BaseField
  let W (S : Ideal Poly4) : Submodule L (Fin r → L) :=
    { carrier := { c | (∑ i : Fin r, MvPolynomial.C (ι (c i)) * D i.val) ∈ S }
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        change (∑ i : Fin r, MvPolynomial.C (ι ((a+b) i)) * D i.val) ∈ S
        simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
        exact S.add_mem ha hb
      smul_mem' := fun t {a} ha => by
        change (∑ i : Fin r, MvPolynomial.C (ι ((t • a) i)) * D i.val) ∈ S
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum]
        exact S.mul_mem_left _ ha }
  have hproper : ∀ S ∈ T, W S ≠ ⊤ := by
    intro S hS htop
    obtain ⟨i, hi, hn⟩ := (weight_lt_iff hr).mp (hT S hS)
    let e : Fin r → L := Pi.single ⟨i, hi⟩ 1
    have he : e ∈ W S := htop ▸ Submodule.mem_top
    change (∑ j : Fin r, MvPolynomial.C (ι (e j)) * D j.val) ∈ S at he
    rw [Finset.sum_eq_single ⟨i, hi⟩ (fun k _ hne => by simp [e, Pi.single_eq_of_ne hne])
      (fun h => (h (Finset.mem_univ _)).elim)] at he
    exact hn (by simpa [e] using he)
  obtain ⟨c,hc⟩ := exists_not_mem_finset_proper_subspace T W hproper
  refine ⟨∑ i : Fin r, MvPolynomial.C (ι (c i)) * D i.val, ?_, hc, ?_⟩
  · exact hasCap4_sum _ _ fun i _ => hasCap4_C_mul _ (hcap _ (i.isLt.trans_le hr))
  · exact fun S hs => S.sum_mem fun i _ => S.mul_mem_left _ (hs i.val i.isLt)

private lemma prime_eq_of_dim {S R : Ideal Poly4} {d : ℕ} (hS : S.IsPrime)
    (hSd : DimLE4 S (d+1)) (hRd : ¬ DimLE4 R d) (hle : S ≤ R) : S = R := by
  haveI := hS
  apply le_antisymm hle
  intro f hf
  by_contra hn
  have hr : IsLeftRegular (Ideal.Quotient.mk S f) :=
    IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hn)
  exact hRd (dimLE4_of_le (sup_le hle ((Ideal.span_singleton_le_iff_mem R).mpr hf))
    (dimLE4_after_section hr hSd))

private lemma pair_min_of_dim {p q : Poly4} (hp : Irreducible p) (hnd : ¬p ∣ q)
    {S : Ideal Poly4} (hS : S.IsPrime) (hnd1 : ¬ DimLE4 S 1)
    (hps : p ∈ S) (hqs : q ∈ S) : (Ideal.span {p,q}).IsMinimalPrime S := by
  haveI := hS
  have hle : Ideal.span {p,q} ≤ S := by
    rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨hps,hqs⟩
  obtain ⟨R,hR,hRS⟩ := Ideal.exists_minimalPrimes_le hle
  exact prime_eq_of_dim hR.isPrime (minimalPrime_pair_dim2 hp hnd hR).1 hnd1 hRS ▸ hR

/-- It suffices to avoid the components through this curve. -/
lemma minimal_triple {p q t : Poly4} (hp : Irreducible p) (hnd : ¬p ∣ q)
    {C : Ideal Poly4} (hC : C.IsPrime) (hnd0 : ¬ DimLE4 C 0)
    (hpC : p ∈ C) (hqC : q ∈ C) (htC : t ∈ C)
    (ha : ∀ S, (Ideal.span {p,q}).IsMinimalPrime S → S ≤ C → t ∉ S) :
    (Ideal.span {p,q,t}).IsMinimalPrime C := by
  refine ⟨⟨hC, ?_⟩, fun Q ⟨hQP, hQ_ge⟩ hQ_le => ?_⟩
  · rw [Ideal.span_le, Set.insert_subset_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨hpC,hqC,htC⟩
  · haveI := hQP
    have hJ : Ideal.span {p,q} ≤ Q := by
      rw [Ideal.span_le]
      rintro f (rfl | rfl) <;> exact hQ_ge (Ideal.subset_span (by simp))
    obtain ⟨S,hS,hSQ⟩ := Ideal.exists_minimalPrimes_le hJ
    have hQt : t ∈ Q := hQ_ge (Ideal.subset_span (by simp))
    have hn := ha S hS (hSQ.trans hQ_le)
    haveI := hS.isPrime
    have hr : IsLeftRegular (Ideal.Quotient.mk S t) :=
      IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hn)
    have hdim : DimLE4 Q 1 :=
      dimLE4_of_le (sup_le hSQ ((Ideal.span_singleton_le_iff_mem Q).mpr hQt))
        (dimLE4_after_section hr (minimalPrime_pair_dim2 hp hnd hS).1)
    exact (prime_eq_of_dim hQP hdim hnd0 hQ_le).ge

/-- A lower-weight incident component can make the original triple fail
to isolate the curve. Keep p and the cut t, replacing q by a combination
with the same cap which avoids every component of the pair (p,t). -/
theorem isolate_weighted {p q t : Poly4} (hp : Irreducible p) (hnd : ¬p ∣ q)
    {D : ℕ → Poly4} {g r : ℕ} {y : Class4}
    (h0 : D 0 = q) (hcap : ∀ i < g, HasCap4 (D i) y) (hr : r ≤ g) (hr0 : 1 ≤ r)
    {C : Ideal Poly4} (hC : C.IsPrime) (hnd0 : ¬ DimLE4 C 0)
    (hpC : p ∈ C) (hDC : ∀ i < r, D i ∈ C) (htC : t ∈ C)
    (hnt : ¬ p ∣ t)
    (ha : ∀ S, (Ideal.span {p,q}).IsMinimalPrime S → S ≤ C → r ≤ weight D g S → t ∉ S) :
    ∃ Q : Poly4, HasCap4 Q y ∧ (Ideal.span {p,Q,t}).IsMinimalPrime C := by
  classical
  let T := (Ideal.span {p,t}).minimalPrimesFinset.filter fun S => S ≤ C
  have hT : ∀ S ∈ T, weight D g S < r := by
    intro S hS
    obtain ⟨hm,hle⟩ := Finset.mem_filter.mp hS
    have hmin := Ideal.mem_minimalPrimesFinset.mp hm
    have hdim := (minimalPrime_pair_dim2 hp hnt hmin).2
    by_contra! hge
    have hps : p ∈ S := hmin.le (Ideal.subset_span (by simp))
    have hqs : q ∈ S := h0 ▸ weight_spec D g S 0 (hr0.trans hge)
    exact ha S (pair_min_of_dim hp hnd hmin.isPrime hdim hps hqs) hle hge
      (hmin.le (Ideal.subset_span (by simp)))
  obtain ⟨Q,hQcap,hQavoid,hQ⟩ := avoid_low hcap hr T hT
  refine ⟨Q,hQcap,?_⟩
  rw [show ({p,Q,t} : Set Poly4) = {p,t,Q} by ext; simp [or_comm]]
  exact minimal_triple hp hnt hC hnd0 hpC htC (hQ C hDC)
    (fun S hS hle => hQavoid S (Finset.mem_filter.mpr ⟨Ideal.mem_minimalPrimesFinset.mpr hS,hle⟩))

end
end Koala7024.Contact
