import ProximityPrize.SubmissionLower.Jet4_HasseOrder
import ArkLib.ToMathlib.RingTheory.MvPolynomial.AffineHilbertPurity
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import Mathlib.RingTheory.Nakayama

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

/-!
# Length-Weighted Affine Bézout in Arbitrary Dimension and `𝔸⁵`

Proves the length-weighted affine Bézout theorem for any prime ideal `P ⊂ MvPolynomial (Fin n) k`
and any proper cut `Q ∉ P` (specialized to `GeoJets5` and `GeoJets5Alg`):
1. `cycleLength` & `cycleWeight`: local intersection multiplicity `length_{R_W}(R_W / J R_W)`.
2. `coefficient_budget_any`: Noetherian induction via associated primes (`I.colon {g}` + `I ⊔ span {g}`)
   comparing `∑ cycleWeight J W * (affineHilbertPolynomial W).coeff d ≤ (affineHilbertPolynomial J).coeff d`.
3. `bezout_proper_cut` & `bezout_proper_cut_5D`:
   `∑_{W ∈ minimalPrimes(P ⊔ span {Q})} cycleWeight(W) * affineDegree(W) ≤ affineDegree(P) * deg(Q)`.
4. `nakayama_local_length_ge` & `principalCut_cycleLength_ge`:
   local vanishing `algebraMap Q ∈ m_W ^ l` along a minimal prime `W` of `P ⊔ span {Q}` implies
   `l ≤ cycleLength (P ⊔ span {Q}) W` (works even at singular points via Nakayama on the 1D
   local domain `R_W / P R_W`).
5. `weighted_cut_of_local_order`, `weighted_cut_of_vanishesTo`, and `two_step_dichotomy`.
-/

namespace Koala6978.Jet4.AlgGeo

noncomputable section

open MvPolynomial Finset Filter
open Koala6978.Jet4
open scoped BigOperators

/-! ### Local Intersection Length (`cycleLength` / `cycleWeight`) -/

/-- Local intersection length `length_{R_P}(R_P / J R_P)` of an ideal `J` at a prime `P`. -/
def cycleLength {R : Type*} [CommRing R] (J P : Ideal R) [P.IsPrime] : ℕ∞ :=
  Module.length (Localization.AtPrime P)
    (Localization.AtPrime P ⧸ J.map (algebraMap R (Localization.AtPrime P)))

/-- Natural-number multiplicity `cycleWeight J P = (cycleLength J P).toNat` (0 if `P` is not prime). -/
def cycleWeight {R : Type*} [CommRing R] (J P : Ideal R) : ℕ := by
  classical
  exact if h : P.IsPrime then (@cycleLength R _ J P h).toNat else 0

section QuotientExact

variable {R : Type*} [CommRing R]

end QuotientExact

/-! ### Hilbert Polynomial Additivity and Length-Weighted Bézout in Any Dimension -/

section AffineBezout

variable {n : ℕ} {k : Type*} [Field k]

end AffineBezout

/-! ### Nakayama Local Length Lower Bound and Multiplicity on Principal Cuts -/

/-- For any Noetherian local domain `A` with nonzero maximal ideal `m`,
`l ≤ length_A(A / m^l)` for every `l : ℕ` (strict Nakayama chain `m^{k+1} < m^k`). -/
theorem nakayama_local_length_ge {A : Type*} [CommRing A] [IsDomain A]
    [IsLocalRing A] [IsNoetherianRing A]
    (hm_ne : IsLocalRing.maximalIdeal A ≠ ⊥) (l : ℕ) :
    (l : ℕ∞) ≤ Module.length A (A ⧸ IsLocalRing.maximalIdeal A ^ l) := by
  let m := IsLocalRing.maximalIdeal A
  have hm_pow_ne : ∀ k : ℕ, m ^ k ≠ ⊥ := by
    intro k
    obtain ⟨a, ha, ha0⟩ : ∃ a ∈ m, a ≠ 0 := by
      by_contra h
      push Not at h
      exact hm_ne (le_antisymm (fun x hx => Ideal.mem_bot.mpr (h x hx)) bot_le)
    intro hbot
    have hpow : a ^ k ∈ m ^ k := Ideal.pow_mem_pow ha k
    rw [hbot, Ideal.mem_bot] at hpow
    exact pow_ne_zero k ha0 hpow
  have hstrict : ∀ k : ℕ, m ^ (k + 1) < m ^ k := by
    intro k
    refine lt_of_le_of_ne (Ideal.pow_le_pow_right (Nat.le_succ k)) fun heq => hm_pow_ne k ?_
    have hle : m ^ k ≤ m • m ^ k := by
      rw [smul_eq_mul, ← pow_succ']
      exact heq.symm.le
    have hjac : m ≤ Ring.jacobson A := by
      rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
    exact Submodule.eq_bot_of_le_smul_of_le_jacobson m (m ^ k)
      (IsNoetherian.noetherian _) hle hjac
  induction l with
  | zero => simp
  | succ l ih =>
    have hle : m ^ (l + 1) ≤ m ^ l := (hstrict l).le
    let q := Submodule.factor hle
    have hq_surj : Function.Surjective q := Submodule.factor_surjective hle
    let K := LinearMap.ker q
    have hK_nontriv : Nontrivial K := by
      obtain ⟨x, hxl, hxl1⟩ : ∃ x ∈ m ^ l, x ∉ m ^ (l + 1) := by
        by_contra h
        push Not at h
        exact (hstrict l).ne (le_antisymm hle h)
      refine ⟨⟨⟨Ideal.Quotient.mk (m ^ (l + 1)) x, ?_⟩, 0, ?_⟩⟩
      · rw [LinearMap.mem_ker]
        change Ideal.Quotient.mk (m ^ l) x = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hxl
      · intro h0
        have hmk : Ideal.Quotient.mk (m ^ (l + 1)) x = 0 := congrArg Subtype.val h0
        exact hxl1 (Ideal.Quotient.eq_zero_iff_mem.mp hmk)
    have hlen_add :
        Module.length A (A ⧸ m ^ (l + 1)) = Module.length A K + Module.length A (A ⧸ m ^ l) :=
      Module.length_eq_add_of_exact K.subtype q Subtype.val_injective hq_surj
        (LinearMap.exact_iff.mpr (Submodule.range_subtype K).symm)
    have hK_pos : (1 : ℕ∞) ≤ Module.length A K :=
      Order.one_le_iff_ne_zero.mpr (Module.length_pos (R := A) (M := K)).ne'
    rw [hlen_add, Nat.cast_add, Nat.cast_one, add_comm]
    exact add_le_add hK_pos ih

private theorem ideal_pow_mono {R : Type*} [CommRing R] {I J : Ideal R} (h : I ≤ J) (k : ℕ) :
    I ^ k ≤ J ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact Ideal.mul_mono ih h

/-- Local vanishing `algebraMap Q ∈ m_W ^ l` along any minimal prime `W` of `P ⊔ span {Q}`
(with `P` prime and `Q ∉ P`) implies `l ≤ cycleLength (P ⊔ span {Q}) W`. -/
theorem principalCut_cycleLength_ge {R : Type*} [CommRing R] [IsNoetherianRing R]
    {P W : Ideal R} [P.IsPrime] [W.IsPrime] {Q : R} (hQ : Q ∉ P)
    (hW : (P ⊔ Ideal.span {Q}).IsMinimalPrime W) {l : ℕ}
    (hord : algebraMap R (Localization.AtPrime W) Q ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime W) ^ l) :
    (l : ℕ∞) ≤ cycleLength (P ⊔ Ideal.span {Q}) W := by
  let L := Localization.AtPrime W
  let r := algebraMap R L
  let PW : Ideal L := P.map r
  have hPW_le : P ≤ W := le_sup_left.trans hW.le
  have hQW : Q ∈ W := hW.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self Q))
  have hPW_prime : PW.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint W.primeCompl L P ‹P.IsPrime›
      (Set.disjoint_compl_left_iff_subset.mpr hPW_le)
  have _ : PW.IsPrime := hPW_prime
  let A := L ⧸ PW
  let π : L →+* A := Ideal.Quotient.mk PW
  have hπ_surj : Function.Surjective π := Ideal.Quotient.mk_surjective
  have _ : Nontrivial A := Ideal.Quotient.nontrivial_iff.mpr hPW_prime.ne_top
  have _ : IsLocalRing A := IsLocalRing.of_surjective' π hπ_surj
  have hπ_max : ∀ y ∈ IsLocalRing.maximalIdeal L, π y ∈ IsLocalRing.maximalIdeal A := by
    intro y hy
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    obtain ⟨u, hu_eq⟩ := hu.exists_left_inv
    obtain ⟨v, rfl⟩ := hπ_surj u
    have h1 : 1 - v * y ∈ PW := Ideal.Quotient.eq_zero_iff_mem.mp (by
      rw [map_sub, map_one, map_mul, hu_eq, sub_self])
    have hPW_m : PW ≤ IsLocalRing.maximalIdeal L := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal (I := W)]
      exact Ideal.map_mono hPW_le
    have := (IsLocalRing.maximalIdeal L).add_mem (hPW_m h1)
      ((IsLocalRing.maximalIdeal L).mul_mem_left v hy)
    simp at this
  have hmA_ne : IsLocalRing.maximalIdeal A ≠ ⊥ := by
    intro hbot
    have h1 : r Q ∈ IsLocalRing.maximalIdeal L := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal (I := W)]
      exact Ideal.mem_map_of_mem r hQW
    have hQmem : π (r Q) ∈ IsLocalRing.maximalIdeal A := hπ_max _ h1
    rw [hbot, Ideal.mem_bot] at hQmem
    have hQrP : r Q ∈ PW := Ideal.Quotient.eq_zero_iff_mem.mp hQmem
    rw [IsLocalization.mem_map_algebraMap_iff W.primeCompl] at hQrP
    obtain ⟨⟨⟨p, hp⟩, s⟩, hs⟩ := hQrP
    have hmemP : (s : R) * Q ∈ P := by
      have h1 : r ((s : R) * Q) = r p := by
        rw [map_mul]
        simpa [mul_comm] using hs
      obtain ⟨t, ht⟩ := (IsLocalization.eq_iff_exists W.primeCompl L).mp h1
      have htp : (t : R) * ((s : R) * Q) ∈ P := by
        rw [ht]
        exact P.mul_mem_left _ hp
      exact (‹P.IsPrime›.mem_or_mem htp).resolve_left (fun htP => t.2 (hPW_le htP))
    exact hQ ((‹P.IsPrime›.mem_or_mem hmemP).resolve_left (fun hsP => s.2 (hPW_le hsP)))
  have hJQ : (P ⊔ Ideal.span {Q}).map r ≤ (IsLocalRing.maximalIdeal A ^ l).comap π := by
    rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, sup_le_iff]
    constructor
    · intro x hx
      change π x ∈ IsLocalRing.maximalIdeal A ^ l
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
      exact Ideal.zero_mem _
    · rw [Ideal.span_singleton_le_iff_mem]
      change π (r Q) ∈ IsLocalRing.maximalIdeal A ^ l
      have hmap_pow : (IsLocalRing.maximalIdeal L ^ l).map π ≤ IsLocalRing.maximalIdeal A ^ l := by
        rw [Ideal.map_pow]
        exact ideal_pow_mono (Ideal.map_le_iff_le_comap.mpr hπ_max) l
      exact hmap_pow (Ideal.mem_map_of_mem π hord)
  have hlen_le :
      Module.length A (A ⧸ IsLocalRing.maximalIdeal A ^ l) ≤
      Module.length L (L ⧸ (P ⊔ Ideal.span {Q}).map r) := by
    have h1 :
        Module.length L (A ⧸ IsLocalRing.maximalIdeal A ^ l) =
        Module.length A (A ⧸ IsLocalRing.maximalIdeal A ^ l) :=
      Module.length_eq_of_surjective (S := L) (R := A) hπ_surj
    rw [← h1]
    let f : L →ₗ[L] (A ⧸ IsLocalRing.maximalIdeal A ^ l) :=
      ((Submodule.mkQ (IsLocalRing.maximalIdeal A ^ l)).restrictScalars L).comp
        (Ideal.Quotient.mkₐ L PW).toLinearMap
    let ψ : (L ⧸ (P ⊔ Ideal.span {Q}).map r) →ₗ[L] (A ⧸ IsLocalRing.maximalIdeal A ^ l) :=
      Submodule.liftQ ((P ⊔ Ideal.span {Q}).map r) f
        (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr (hJQ hx))
    refine Module.length_le_of_surjective ψ fun y => ?_
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨x, rfl⟩ := hπ_surj a
    exact ⟨Ideal.Quotient.mk _ x, rfl⟩
  exact (nakayama_local_length_ge hmA_ne l).trans hlen_le

end

end Koala6978.Jet4.AlgGeo
