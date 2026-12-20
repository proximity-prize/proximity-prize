import ProximityPrize.SubmissionLower.Bezout3Cap7000

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

/-! Lower bounds on a localized intersection length from a common direction of contact. -/

namespace Koala7024.Contact

open Koala7000.IsolatedJet22J (BaseField Poly4)
open Koala7000.Bezout3Cap (LengthAt4)

noncomputable section

variable (D : ℕ → Poly4 →ₗ[BaseField] Poly4)
  (h0 : ∀ f, D 0 f = f)
  (hmul : ∀ (k : ℕ) (f g : Poly4), D k (f * g) =
    ∑ ij ∈ Finset.antidiagonal k, D ij.1 f * D ij.2 g)

include hmul in
private lemma deriv_mem_mul {S : Ideal Poly4} {k : ℕ} {f : Poly4}
    (hf : ∀ i ≤ k, D i f ∈ S) (u : Poly4) : D k (u * f) ∈ S := by
  rw [hmul]
  refine S.sum_mem fun ij hij => S.mul_mem_left _ (hf _ ?_)
  have := Finset.mem_antidiagonal.mp hij
  omega

include hmul in
private lemma deriv_mem_pair {S : Ideal Poly4} {k : ℕ} {p q : Poly4}
    (hp : ∀ i ≤ k, D i p ∈ S) (hq : ∀ i ≤ k, D i q ∈ S)
    {v : Poly4} (hv : v ∈ Ideal.span {p,q}) : D k v ∈ S := by
  obtain ⟨a,b,h⟩ := Ideal.mem_span_pair.mp hv
  rw [← h, map_add]
  exact S.add_mem (deriv_mem_mul D hmul hp a) (deriv_mem_mul D hmul hq b)

include hmul h0 in
/-- The localized quotients by `I + (f^i)` form a strict sequence for `0 ≤ i ≤ r`.
The coefficient of order `i` of `u f^i` is `u (D₁ f)^i` modulo `S`, which
cannot vanish if the denominator `u` avoids the prime. -/
theorem length_of_contact {p q f : Poly4} {S : Ideal Poly4} (hS : S.IsPrime)
    (hf : f ∈ S) (hf' : D 1 f ∉ S)
    (hpow : ∀ m : ℕ, (∀ i < m, f ∣ D i (f ^ m)) ∧
        ∃ t : Poly4, D m (f ^ m) = (D 1 f) ^ m + f * t)
    (r : ℕ) (hp : ∀ i < r, D i p ∈ S) (hq : ∀ i < r, D i q ∈ S) :
    (r : ℕ∞) ≤ LengthAt4 (Ideal.span {p,q}) S hS := by
  classical
  have := hS
  let I : Ideal Poly4 := Ideal.span {p,q}
  let J (i : ℕ) := I ⊔ Ideal.span {f ^ i}
  let A := Localization.AtPrime S
  let ι : Poly4 →+* A := algebraMap Poly4 A
  have strict (i : ℕ) (hi : i < r) : (J (i+1)).map ι < (J i).map ι := by
    refine lt_of_le_not_ge (Ideal.map_mono (sup_le_sup le_rfl ?_)) ?_
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      exact pow_dvd_pow f (Nat.le_succ i)
    intro hle
    have hfmem : ι (f ^ i) ∈ (J (i+1)).map ι :=
      hle (Ideal.mem_map_of_mem _ (Ideal.mem_sup_right (Ideal.subset_span rfl)))
    obtain ⟨u,hu,huf⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
      S.primeCompl A (J (i+1)) (f ^ i)).mp hfmem
    have hu' : u ∉ S := hu
    have hder : D i (u * f ^ i) ∈ S := by
      obtain ⟨v,hv,w,hw,e⟩ := Submodule.mem_sup.mp huf
      rw [← e, map_add]
      refine S.add_mem (deriv_mem_pair D hmul (fun j hj => hp j (by omega))
        (fun j hj => hq j (by omega)) hv) ?_
      obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp hw
      rw [ha, mul_comm]
      exact deriv_mem_mul D hmul (fun j hj => S.mem_of_dvd ((hpow (i+1)).1 j (by omega)) hf) _
    have h0i : (0,i) ∈ Finset.antidiagonal i := Finset.mem_antidiagonal.mpr (zero_add i)
    rw [hmul, ← Finset.add_sum_erase _ _ h0i, h0] at hder
    have htail : ∑ ab ∈ (Finset.antidiagonal i).erase (0,i), D ab.1 u * D ab.2 (f ^ i) ∈ S := by
      refine S.sum_mem fun ab hab => S.mul_mem_left _ (S.mem_of_dvd ((hpow i).1 _ ?_) hf)
      obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hab
      have := Finset.mem_antidiagonal.mp hmem
      by_contra hn
      exact hne (Prod.ext (by omega) (by omega))
    have htop : u * D i (f ^ i) ∈ S := by
      simpa only [add_sub_cancel_right] using S.sub_mem hder htail
    have hcoeff := (hS.mem_or_mem htop).resolve_left hu'
    obtain ⟨t,ht⟩ := (hpow i).2
    rw [ht] at hcoeff
    have hfmem' : (D 1 f) ^ i ∈ S := by
      simpa only [add_sub_cancel_right] using S.sub_mem hcoeff (S.mul_mem_right t hf)
    exact hf' (hS.mem_of_pow_mem i hfmem')
  have chain : ∀ i ≤ r, (i : ℕ∞) ≤ Order.coheight ((J i).map ι) := by
    intro i
    induction i with
    | zero => intro; simp
    | succ i ih =>
      intro hi
      rw [Nat.cast_succ]
      exact (add_le_add_left (ih (by omega)) 1).trans (Order.coheight_add_one_le (strict i hi))
  have hchain : (r : ℕ∞) ≤ Order.coheight (I.map ι) :=
    (chain r le_rfl).trans (Order.coheight_anti (Ideal.map_mono le_sup_left))
  exact hchain.trans_eq (Module.length_quotient (R := A) (M := A) (N := I.map ι)).symm

end
end Koala7024.Contact
