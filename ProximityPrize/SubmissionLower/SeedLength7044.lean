import ProximityPrize.SubmissionLower.SeedGeneric7044
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.Ideal.Span

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

namespace Koala7044.Seed

open Polynomial Finset
noncomputable section


open scoped ENat
variable {R : Type*} [CommRing R]

def localLength (I P : Ideal R) (hp : P.IsPrime) : ℕ∞ :=
  letI := hp
  let A := Localization.AtPrime P
  Module.length A (A ⧸ I.map (algebraMap R A))

lemma hasseDeriv_pow_mod (θ : R[X]) : ∀ m : ℕ,
    (∀ r < m, θ ∣ hasseDeriv r (θ ^ m)) ∧ ∃ q : R[X], hasseDeriv m (θ ^ m) = (hasseDeriv 1 θ) ^ m + θ * q := by
  intro m
  induction m with
  | zero => exact ⟨fun _ h => by omega, 0, by simp [hasseDeriv_zero]⟩
  | succ m ih =>
    obtain ⟨ih_lt, r, ihr⟩ := ih
    constructor
    · intro k hk
      rw [pow_succ', hasseDeriv_mul]
      refine Finset.dvd_sum fun ab hab => ?_
      have hsum : ab.1 + ab.2 = k := Finset.mem_antidiagonal.mp hab
      by_cases h0 : ab.1 = 0
      · rw [h0, hasseDeriv_zero]; exact dvd_mul_right θ _
      · exact dvd_mul_of_dvd_right (ih_lt ab.2 (by omega)) _
    · rw [pow_succ', hasseDeriv_mul]
      have h1m : (1, m) ∈ Finset.antidiagonal (m + 1) := Finset.mem_antidiagonal.mpr (by omega)
      rw [← Finset.add_sum_erase _ _ h1m]
      have hrest : θ ∣ ∑ x ∈ (Finset.antidiagonal (m + 1)).erase (1, m), hasseDeriv x.1 θ * hasseDeriv x.2 (θ ^ m) := by
        refine Finset.dvd_sum fun ab hab => ?_
        have hne : ab ≠ (1, m) := (Finset.mem_erase.mp hab).1
        have hsum : ab.1 + ab.2 = m + 1 := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hab).2
        by_cases h0 : ab.1 = 0
        · rw [h0, hasseDeriv_zero]; exact dvd_mul_right θ _
        · have hlt : ab.2 < m := by
            by_contra hge
            exact hne (Prod.ext (by omega) (by omega))
          exact dvd_mul_of_dvd_right (ih_lt ab.2 hlt) _
      obtain ⟨q, hq⟩ := hrest
      refine ⟨hasseDeriv 1 θ * r + q, ?_⟩
      rw [ihr, hq, pow_succ']; ring


lemma length_at_contact {f : R[X]} {I S : Ideal R[X]} (hS : S.IsPrime)
    (hf : f ∈ S) (hf' : hasseDeriv 1 f ∉ S)
    (r : ℕ) (hp : ∀ v ∈ I, ∀ i < r, hasseDeriv i v ∈ S) :
    (r : ℕ∞) ≤ localLength I S hS := by
  classical
  have := hS
  have hpow := hasseDeriv_pow_mod f
  let J (i : ℕ) := I ⊔ Ideal.span {f ^ i}
  let A := Localization.AtPrime S
  let ι : R[X] →+* A := algebraMap R[X] A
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
    have hder : hasseDeriv i (u * f ^ i) ∈ S := by
      obtain ⟨v,hv,w,hw,e⟩ := Submodule.mem_sup.mp huf
      rw [← e, map_add]
      refine S.add_mem (hp _ hv _ hi) ?_
      obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp hw
      rw [ha,mul_comm,hasseDeriv_mul]
      refine S.sum_mem fun ab hab => S.mul_mem_left _ (S.mem_of_dvd
        ((hpow (i+1)).1 _ ?_) hf)
      have := Finset.mem_antidiagonal.mp hab
      omega
    have h0i : (0,i) ∈ Finset.antidiagonal i := Finset.mem_antidiagonal.mpr (zero_add i)
    rw [hasseDeriv_mul, ← Finset.add_sum_erase _ _ h0i, hasseDeriv_zero,LinearMap.id_apply] at hder
    have htail : ∑ ab ∈ (Finset.antidiagonal i).erase (0,i), hasseDeriv ab.1 u * hasseDeriv ab.2 (f ^ i) ∈ S := by
      refine S.sum_mem fun ab hab => S.mul_mem_left _ (S.mem_of_dvd ((hpow i).1 _ ?_) hf)
      obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hab
      have := Finset.mem_antidiagonal.mp hmem
      by_contra hn
      exact hne (Prod.ext (by omega) (by omega))
    have htop : u * hasseDeriv i (f ^ i) ∈ S := by
      simpa only [add_sub_cancel_right] using S.sub_mem hder htail
    have hcoeff := (hS.mem_or_mem htop).resolve_left hu'
    obtain ⟨t,ht⟩ := (hpow i).2
    rw [ht] at hcoeff
    have hfmem' : (hasseDeriv 1 f) ^ i ∈ S := by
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

end Koala7044.Seed
