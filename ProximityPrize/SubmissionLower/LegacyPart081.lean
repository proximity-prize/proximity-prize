-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart080

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable {A L : Type*} [CommRing A] [IsDomain A]
    [Field L] [Algebra A L] [IsFractionRing A L]
local notation "ι" => algebraMap A L
variable {P Q U V : L[X]} {c : L}
def bounded (A : Type*) [CommRing A] [Algebra A L] (c : L) (P : L[X]) : Prop :=
  ∀ i : ℕ, c * P.coeff i ∈ (algebraMap A L).range
def dominates (A : Type*) [CommRing A] [Algebra A L] (P Q : L[X]) : Prop :=
  ∀ c : L, bounded A c P → bounded A c Q
variable (A) in
theorem clear_poly (P : L[X]) :
    ∃ (a : A) (q : A[X]), ι a ≠ 0 ∧ q.map ι = C (ι a) * P := by
  obtain ⟨a,ha,hq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) P
  refine ⟨a,_,IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors ha,hq.trans ?_⟩
  rw [← algebraMap_smul L,Polynomial.smul_eq_C_mul]
omit [IsDomain A] in
theorem product_dvd [NormalizedGCDMonoid A] {a : A} {p q : A[X]}
    (h : ∀ i : ℕ, a ∣ (p*q).coeff i) (i j : ℕ) :
    a ∣ p.coeff i * q.coeff j := by
  have hd : a ∣ (p*q).content :=
    dvd_content_iff_C_dvd.mpr ((C_dvd_iff_dvd_coeff ..).mpr h)
  exact (hd.trans (associated_content_mul p q).dvd).trans
    (mul_dvd_mul (content_dvd_coeff i) (content_dvd_coeff j))
theorem scaled_dvd {a x : A} {y : L} (ha : ι a ≠ 0) (hx : ι x = ι a * y) :
    a ∣ x ↔ y ∈ (ι).range := by
  constructor
  · rintro ⟨t,rfl⟩
    rw [map_mul] at hx
    exact RingHom.mem_range.mpr ⟨_,mul_left_cancel₀ ha hx⟩
  intro h
  obtain ⟨b,rfl⟩ := RingHom.mem_range.mp h
  exact ⟨b,IsFractionRing.injective A L (hx.trans (map_mul ..).symm)⟩
variable [NormalizedGCDMonoid A]
theorem split_product (hp : bounded A c (P*Q)) (i j : ℕ) :
    c * (P.coeff i * Q.coeff j) ∈ (ι).range := by
  obtain ⟨a,p,ha,he⟩ := clear_poly A (C c * P)
  obtain ⟨b,q,hb,hf⟩ := clear_poly A Q
  have hn : ι (a*b) ≠ 0 := by rw [map_mul];exact mul_ne_zero ha hb
  have hw : (p*q).map ι = C (ι (a*b)) * (C c * (P*Q)) := by
    rw [Polynomial.map_mul,he,hf,map_mul,map_mul]
    ring
  have hx (n : ℕ) : a*b ∣ (p*q).coeff n := by
    have hr := congrArg (fun v : L[X] => v.coeff n) hw
    rw [coeff_map,coeff_C_mul,coeff_C_mul] at hr
    exact (scaled_dvd hn hr).mpr (hp n)
  apply (scaled_dvd (x := p.coeff i * q.coeff j) hn _).mp (product_dvd hx i j)
  rw [map_mul,← coeff_map,← coeff_map,he,hf,coeff_C_mul,coeff_C_mul,
    coeff_C_mul,map_mul]
  ring
end Koala73.Polar
end
end
