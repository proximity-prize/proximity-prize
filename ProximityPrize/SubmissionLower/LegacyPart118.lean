-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart117

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
namespace Koala73.Slices
open ProximityPrize.Benchmark Koala73.Protocol ReedSolomon.HiddenDerivative
noncomputable section
open scoped Classical
def active (u : Words) (f : Decoders) (t : Finset K) : Finset I :=
  t.biUnion (zeros u f)
structure Spread (u : Words) (f : Decoders) (s : Finset K) : Prop where
  rankBound : ∀ t ⊆ s, ∀ W : Space, Within u f t W → Module.finrank K W ≤ 42 →
    t.card ≤ 83993527533674922
  coreBound : ∀ t ⊆ s, 80250 ≤ (common u f t).card → t.card ≤ 15967182661905
  at237780 : ∀ t ⊆ s, 0 ≤ (common u f t).card → (active u f t).card ≤ 237780 →
    t.card ≤ 120755205555423613
  at262144 : ∀ t ⊆ s, 79562 ≤ (common u f t).card → (active u f t).card ≤ 262144 →
    t.card ≤ 126816883145195756
  at238604 : ∀ t ⊆ s, 10000 ≤ (common u f t).card → (active u f t).card ≤ 238604 →
    t.card ≤ 9341365625884
  at241984 : ∀ t ⊆ s, 30000 ≤ (common u f t).card → (active u f t).card ≤ 241984 →
    t.card ≤ 10478670397933
  at247032 : ∀ t ⊆ s, 50000 ≤ (common u f t).card → (active u f t).card ≤ 247032 →
    t.card ≤ 12750265594399
  at252823 : ∀ t ⊆ s, 65000 ≤ (common u f t).card → (active u f t).card ≤ 252823 →
    t.card ≤ 16137856091811
  at257135 : ∀ t ⊆ s, 73000 ≤ (common u f t).card → (active u f t).card ≤ 257135 →
    t.card ≤ 19311676442571
  at259075 : ∀ t ⊆ s, 76000 ≤ (common u f t).card → (active u f t).card ≤ 259075 →
    t.card ≤ 20938029192411
  at261239 : ∀ t ⊆ s, 79000 ≤ (common u f t).card → (active u f t).card ≤ 261239 →
    t.card ≤ 22965875514215
theorem spread_of_family {u : Words} {f : Decoders} {s : Finset K} (h : Family u f s) :
    Spread u f s where
  rankBound _ ht _ hw hd := cap42 (h.sub ht) hw hd
  coreBound _ ht hc := shared80250 (h.sub ht) hc
  at237780 t ht hc ha := by
    refine shortened_active (N := 237780) (m := 4325) (j := 5825) (H := 16852439)
      (by decide) (by decide) (by decide) (by decide) ?_ ?_ (h.sub ht) hc _ ha
      (fun a ha i hi => Finset.mem_biUnion.mpr ⟨a,ha,hi⟩)
    · unfold IsJohnsonWeightedCertificate
      decide +kernel
    · norm_num [johnsonWeightedRefinedExceptionCount]
  at262144 t ht hc ha := by
    refine shortened_active (N := 262144) (m := 4485) (j := 8444) (H := 25292003)
      (by decide) (by decide) (by decide) (by decide) ?_ ?_ (h.sub ht) hc _ ha
      (fun a ha i hi => Finset.mem_biUnion.mpr ⟨a,ha,hi⟩)
    · unfold IsJohnsonWeightedCertificate
      decide +kernel
    · norm_num [johnsonWeightedRefinedExceptionCount]
  at238604 t ht hc ha := by
    refine shortened_active (N := 238604) (m := 185) (j := 254) (H := 32179)
      (by decide) (by decide) (by decide) (by decide) ?_ ?_ (h.sub ht) hc _ ha
      (fun a ha i hi => Finset.mem_biUnion.mpr ⟨a,ha,hi⟩)
    · unfold IsJohnsonWeightedCertificate
      decide +kernel
    · norm_num [johnsonWeightedRefinedExceptionCount]
  at241984 t ht hc ha := by
    refine shortened_active (N := 241984) (m := 197) (j := 285) (H := 37354)
      (by decide) (by decide) (by decide) (by decide) ?_ ?_ (h.sub ht) hc _ ha
      (fun a ha i hi => Finset.mem_biUnion.mpr ⟨a,ha,hi⟩)
    · unfold IsJohnsonWeightedCertificate
      decide +kernel
    · norm_num [johnsonWeightedRefinedExceptionCount]
  at247032 t ht hc ha := by
    refine shortened_active (N := 247032) (m := 210) (j := 327) (H := 47226)
      (by decide) (by decide) (by decide) (by decide) ?_ ?_ (h.sub ht) hc _ ha
      (fun a ha i hi => Finset.mem_biUnion.mpr ⟨a,ha,hi⟩)
    · unfold IsJohnsonWeightedCertificate
      decide +kernel
    · norm_num [johnsonWeightedRefinedExceptionCount]
  at252823 t ht hc ha := by
    refine shortened_active (N := 252823) (m := 229) (j := 386) (H := 59164)
      (by decide) (by decide) (by decide) (by decide) ?_ ?_ (h.sub ht) hc _ ha
      (fun a ha i hi => Finset.mem_biUnion.mpr ⟨a,ha,hi⟩)
    · unfold IsJohnsonWeightedCertificate
      decide +kernel
    · norm_num [johnsonWeightedRefinedExceptionCount]
  at257135 t ht hc ha := by
    refine shortened_active (N := 257135) (m := 241) (j := 429) (H := 69991)
      (by decide) (by decide) (by decide) (by decide) ?_ ?_ (h.sub ht) hc _ ha
      (fun a ha i hi => Finset.mem_biUnion.mpr ⟨a,ha,hi⟩)
    · unfold IsJohnsonWeightedCertificate
      decide +kernel
    · norm_num [johnsonWeightedRefinedExceptionCount]
  at259075 t ht hc ha := by
    refine shortened_active (N := 259075) (m := 248) (j := 452) (H := 74792)
      (by decide) (by decide) (by decide) (by decide) ?_ ?_ (h.sub ht) hc _ ha
      (fun a ha i hi => Finset.mem_biUnion.mpr ⟨a,ha,hi⟩)
    · unfold IsJohnsonWeightedCertificate
      decide +kernel
    · norm_num [johnsonWeightedRefinedExceptionCount]
  at261239 t ht hc ha := by
    refine shortened_active (N := 261239) (m := 254) (j := 475) (H := 81184)
      (by decide) (by decide) (by decide) (by decide) ?_ ?_ (h.sub ht) hc _ ha
      (fun a ha i hi => Finset.mem_biUnion.mpr ⟨a,ha,hi⟩)
    · unfold IsJohnsonWeightedCertificate
      decide +kernel
    · norm_num [johnsonWeightedRefinedExceptionCount]
abbrev criticalSize : ℕ := 137490364055697544
structure Critical (u : Words) (f : Decoders) (s : Finset K) : Prop extends Family u f s where
  size_eq : s.card = criticalSize
  high_rank : ∀ W : Space, Within u f s W → 43 ≤ Module.finrank K W
  small_core : (common u f s).card < 80250
  few_shared : (common u f s).card < 79562
  many_active : 237781 ≤ (active u f s).card
  spread : Spread u f s
theorem critical_of_size {u : Words} {f : Decoders} {s : Finset K}
    (h : Family u f s) (hs : s.card = criticalSize) : Critical u f s := by
  have he := spread_of_family h
  unfold criticalSize at hs
  refine ⟨h,hs,?_,?_,?_,?_,he⟩
  · intro W hw
    by_contra! hd
    have hx := he.rankBound s (Finset.Subset.refl s) W hw (by omega)
    omega
  · by_contra! hc
    have hx := he.coreBound s (Finset.Subset.refl s) hc
    omega
  · by_contra! hc
    have hx := he.at262144 s (Finset.Subset.refl s) hc (by
      exact (Finset.card_le_univ _).trans_eq IRSProfile.card_index)
    omega
  · by_contra! hu
    have hx := he.at237780 s (Finset.Subset.refl s) (Nat.zero_le _) (by omega)
    omega
end
end Koala73.Slices
end

section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 24000
noncomputable section
namespace Koala73.Slices
open Geometry PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f : Decoders} {s : Finset K} {E : Type} [Field E]
abbrev Generic := AlgebraicClosure (RatFunc K)
def toGeneric : K[X] →+* Generic :=
  (algebraMap (RatFunc K) Generic).comp (algebraMap K[X] (RatFunc K))
theorem injGeneric : Function.Injective toGeneric :=
  (algebraMap (RatFunc K) Generic).injective.comp (IsFractionRing.injective _ _)
end Koala73.Slices
end
end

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
variable [Finite σ] {P : Ideal (MvPolynomial σ k)} {f : MvPolynomial σ k}
omit [Finite σ] in
theorem prime_contains_factor (hp : P.IsPrime) (hf : f ≠ 0) (hm : f ∈ P) :
    ∃ h ∈ P, Prime h := by
  induction f using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hf rfl).elim
  | unit u hu => exact (hp.ne_top (P.eq_top_of_isUnit_mem hm hu)).elim
  | mul a i ha hi ih =>
    rcases hp.mem_or_mem hm with hi'|ha'
    · exact ⟨i,hi',hi.prime⟩
    · exact ih ha ha'
theorem top_factor (hp : P.IsPrime) (hf : f ≠ 0) (hm : f ∈ P)
    (hd : Nat.card σ - 2 < dim P) : ∃ h, Prime h ∧ ∀ g, g ∈ P ↔ h ∣ g := by
  obtain ⟨h,hh,hp'⟩ := prime_contains_factor hp hf hm
  let J := Ideal.span {h}
  have hj : J.IsPrime := (Ideal.span_singleton_prime hp'.ne_zero).mpr hp'
  have hJ : J ≤ P := (Ideal.span_singleton_le_iff_mem P).mpr hh
  have hd' : dim J ≤ Nat.card σ - 1 := natDegree_affineHilbertPolynomial_le_of_mem hp'.ne_zero
    (Ideal.mem_span_singleton.mpr dvd_rfl)
  refine ⟨h,hp',fun g => ⟨fun hg => ?_,fun hg => hJ (Ideal.mem_span_singleton.mpr hg)⟩⟩
  rw [←Ideal.mem_span_singleton]
  by_contra hn
  have hu := (principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
    hj (f := g) hn le_rfl).1
  have hv : dim P ≤ dim (J ⊔ Ideal.span {g}) :=
    natDegree_affineHilbertPolynomial_le_of_le (sup_le hJ ((Ideal.span_singleton_le_iff_mem _).mpr hg))
  exact hd.not_ge ((hv.trans hu).trans ((Nat.sub_le_sub_right hd' 1).trans_eq (by omega)))
end Koala73.Geometry
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices
open Geometry PolynomialDifferential MvPolynomial Finset
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f : Decoders} {s : Finset K} {b a j : ℕ}
def allowance (B : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => allowance B n * B (n+1)
theorem allowance_pos (B : ℕ → ℕ) (hp : ∀ i, 0 < B i) (n : ℕ) :
    0 < allowance B n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos ih (hp _)
end Koala73.Slices
end
end
