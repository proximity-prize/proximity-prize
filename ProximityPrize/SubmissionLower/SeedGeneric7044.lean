import ProximityPrize.SubmissionLower.SeedCenter7044
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

namespace Koala7044.Seed

open Polynomial Finset
noncomputable section


variable {R K : Type*} [CommRing R] [Field K] {S : Ideal R} {ρ : R →+* K}

/-- The coefficient field of a generic fibre. -/
structure Model (S : Ideal R) (ρ : R →+* K) : Prop where
  ker : ∀ r, ρ r = 0 ↔ r ∈ S
  clear : ∀ x : K, ∃ a b : R, ρ b ≠ 0 ∧ ρ a = ρ b * x

def fieldMap (S : Ideal R) [S.IsPrime] : R →+* FractionRing (R ⧸ S) :=
  (algebraMap _ _).comp (Ideal.Quotient.mk S)

lemma model_fieldMap (S : Ideal R) [S.IsPrime] : Model S (fieldMap S) := by
  have hin := IsFractionRing.injective (R ⧸ S) (FractionRing (R ⧸ S))
  have hk : ∀ r, fieldMap S r = 0 ↔ r ∈ S := by
    intro r
    exact (map_eq_zero_iff _ hin).trans Ideal.Quotient.eq_zero_iff_mem
  refine ⟨hk,fun x => ?_⟩
  obtain ⟨a,b,hb,h⟩ := IsFractionRing.div_surjective (R ⧸ S) x
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective b
  have he : fieldMap S b ≠ 0 := (map_ne_zero_iff _ hin).mpr (nonZeroDivisors.ne_zero hb)
  exact ⟨a,b,he, (div_eq_iff he).mp h |>.trans (mul_comm _ _)⟩

lemma Model.clearPoly (h : Model S ρ) (f : K[X]) :
    ∃ d : R, ρ d ≠ 0 ∧ ∃ p : R[X], p.map ρ = C (ρ d) * f := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨d,hd,a,ha⟩ := hp
    obtain ⟨e,he,b,hb⟩ := hq
    refine ⟨d*e,by rw [map_mul]; exact mul_ne_zero hd he,C e * a + C d * b,?_⟩
    rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,map_C,map_C,
      ha,hb,map_mul,map_mul]
    ring
  | monomial n x =>
    obtain ⟨a,b,hb,ha⟩ := h.clear x
    refine ⟨b,hb,monomial n a,?_⟩
    rw [map_monomial,ha,← C_mul_X_pow_eq_monomial,← C_mul_X_pow_eq_monomial,
      map_mul,mul_assoc]

lemma Model.zero (h : Model S ρ) {f : R[X]} :
    f.map ρ = 0 ↔ f ∈ S.map C := by
  rw [Ideal.mem_map_C_iff]
  constructor
  · intro hf i; rw [← h.ker,← coeff_map,hf,coeff_zero]
  · intro hc; ext i; rw [coeff_map,coeff_zero,h.ker]; apply hc

def liftPrime (ρ : R →+* K) (P : K[X]) : Ideal R[X] :=
  (Ideal.span {P}).comap (mapRingHom ρ)

lemma mem_liftPrime {P : K[X]} {f : R[X]} :
    f ∈ liftPrime ρ P ↔ P ∣ f.map ρ := Ideal.mem_span_singleton

lemma liftPrime_prime (ρ : R →+* K) {P : K[X]} (hp : Irreducible P) :
    (liftPrime ρ P).IsPrime := by
  have : (Ideal.span {P}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp.prime
  exact Ideal.IsPrime.comap (mapRingHom ρ)

lemma Model.comap_liftPrime (h : Model S ρ) {P : K[X]} (hp : Irreducible P) :
    (liftPrime ρ P).comap C = S := by
  ext r
  rw [Ideal.mem_comap,mem_liftPrime,map_C,← h.ker]
  refine ⟨fun hd => by_contra fun hn => hp.not_isUnit ?_,fun hz => ?_⟩
  · exact isUnit_of_dvd_unit hd ((isUnit_iff_ne_zero.mpr hn).map C)
  · rw [hz,map_zero]; exact dvd_zero _

lemma Model.inj (h : Model S ρ) {P Q : K[X]} (mp : P.Monic) (mq : Q.Monic)
    (hp : Irreducible P) (hq : Irreducible Q) (he : liftPrime ρ P = liftPrime ρ Q) :
    P = Q := by
  obtain ⟨d,hd,p,hp'⟩ := h.clearPoly P
  have hm : p ∈ liftPrime ρ P := mem_liftPrime.mpr (by rw [hp']; exact dvd_mul_left _ _)
  rw [he,mem_liftPrime,hp'] at hm
  rcases hq.prime.dvd_or_dvd hm with hu|hq'
  · exact (hq.not_isUnit (isUnit_of_dvd_unit hu ((isUnit_iff_ne_zero.mpr hd).map C))).elim
  · exact eq_of_monic_of_associated mp mq (hq.associated_of_dvd hp hq').symm


lemma Model.minimal (h : Model S ρ) {P : K[X]} (hp : Irreducible P) {F : R[X]}
    (hf : F.map ρ ≠ 0) (hd : P ∣ F.map ρ) :
    (S.map C ⊔ Ideal.span {F}).IsMinimalPrime (liftPrime ρ P) := by
  have hm : S.map C ≤ liftPrime ρ P := Ideal.map_le_iff_le_comap.mpr
    (h.comap_liftPrime hp).ge
  refine ⟨⟨liftPrime_prime ρ hp,sup_le hm (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
    (mem_liftPrime.mpr hd)))⟩,fun U hu hul t ht => ?_⟩
  have hsu : S.map C ≤ U := le_sup_left.trans hu.2
  have hfu : F ∈ U := (le_sup_right.trans hu.2 : Ideal.span {F} ≤ U) (Ideal.subset_span (Set.mem_singleton F))
  let m := multiplicity P (F.map ρ)
  obtain ⟨Q,hQ,hQ'⟩ := (hp.prime.finiteMultiplicity_iff_ne_zero.mpr hf).exists_eq_pow_mul_and_not_dvd
  obtain ⟨q,hq⟩ := mem_liftPrime.mp ht
  have he : Q * (t.map ρ)^m = F.map ρ * q^m := by
    rw [hQ,hq,mul_pow]; dsimp [m]; ring
  obtain ⟨d,hd',A,hA⟩ := h.clearPoly Q
  obtain ⟨e,he',B,hB⟩ := h.clearPoly (q^m)
  have hdU : C e * A * t^m - C d * F * B ∈ U := by
    apply hsu
    rw [← h.zero,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_mul,
      Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_pow,map_C,map_C,hA,hB]
    calc
      _ = C (ρ e) * C (ρ d) * (Q * (t.map ρ)^m - F.map ρ * q^m) := by ring
      _ = _ := by rw [he,sub_self,mul_zero]
  have huv : C e * A * t^m ∈ U :=
    (U.sub_mem_iff_left (U.mul_mem_right B (U.mul_mem_left _ hfu))).mp hdU
  rcases hu.1.mem_or_mem huv with hu'|ht'
  · rcases hu.1.mem_or_mem hu' with hu''|ha'
    · have hme : e ∈ (liftPrime ρ P).comap C := hul hu''
      rw [h.comap_liftPrime hp,←h.ker] at hme
      exact (he' hme).elim
    · have hdA := mem_liftPrime.mp (hul ha')
      rw [hA] at hdA
      rcases hp.prime.dvd_or_dvd hdA with he''|he''
      · exact (hp.not_isUnit (isUnit_of_dvd_unit he'' ((isUnit_iff_ne_zero.mpr hd').map C))).elim
      · exact (hQ' he'').elim
  · exact hu.1.mem_of_pow_mem m ht'

lemma hasse_dvd {P F : K[X]} {m : ℕ} (hd : P ^ m ∣ F) (j : ℕ) (hj : j < m) :
    P ∣ hasseDeriv j F := by
  induction m generalizing j F with
  | zero => omega
  | succ m ih =>
    obtain ⟨q,hq⟩ := hd
    rw [pow_succ',mul_assoc] at hq
    rw [hq,hasseDeriv_mul]
    apply Finset.dvd_sum
    intro ij hij
    by_cases hv : ij.1 = 0
    · rw [hv,hasseDeriv_zero]
      exact dvd_mul_right _ _
    · have ha := Finset.mem_antidiagonal.mp hij
      exact dvd_mul_of_dvd_right (ih (dvd_mul_right _ q) _ (by omega)) _


end

end Koala7044.Seed
