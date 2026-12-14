import ProximityPrize.SubmissionLower.Fast050
namespace Pad64
open K1 K1_13 K1_13_4
noncomputable section
abbrev seedCap (a : K1_13.Shape) : ℕ := if a.b = 6789 then 24400 else 28800
def Caps27 {R : Type*} [CommSemiring R] (a : K1_13.Shape) (F : SeedRow R) : Prop :=
  Caps a F ∧ seedDegree F ≤ seedCap a
def Source27 {Γ s} (w : I → K) (P : K1_13.PoleData Γ s) (L : ResidueChart P)
    (a : K1_13.Shape) (t : ℕ) (F : PhysicalRow) : Prop :=
  Source w P L a t F ∧ seedDegree F ≤ seedCap a
end
end Pad64

set_option autoImplicit true
set_option Elab.async false

section Merged_Pad64

namespace Pad64
noncomputable section
open K1 K1_13
open K1_13_4 (SeedVar ResidueChart PhysicalRow Source Caps TrueCut PhysicalContact restore
  firstBox secondBox jetTotal jetIndex seedDegree)
open scoped Polynomial BigOperators
set_option maxHeartbeats 1000000

/-- Padding factor `H ^ 31`, constant in the seed variables. -/
def pad {Γ s} (P : PoleData Γ s) : PhysicalRow := MvPolynomial.C (P.H ^ 31)

theorem pad_ne_zero {Γ s} (P : PoleData Γ s) : pad P ≠ 0 := by
  have h : P.H ^ 31 ≠ 0 := pow_ne_zero _ P.monic.ne_zero
  simpa [pad] using h

theorem coeff_pad_mul {Γ s} (P : PoleData Γ s) (F : PhysicalRow) (m : SeedVar →₀ ℕ) :
    (pad P * F).coeff m = P.H ^ 31 * F.coeff m := by
  simp only [pad, MvPolynomial.coeff_C_mul]

theorem support_pad_mul {Γ s} (P : PoleData Γ s) (F : PhysicalRow) :
    (pad P * F).support ⊆ F.support := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, coeff_pad_mul] at hm
  rw [MvPolynomial.mem_support_iff]
  intro h
  exact hm (by rw [h, mul_zero])

theorem jetTotal_pad_mul {Γ s} (P : PoleData Γ s) (F : PhysicalRow) :
    jetTotal (pad P * F) ≤ jetTotal F := by
  simp only [jetTotal, MvPolynomial.weightedTotalDegree]
  exact Finset.sup_mono (support_pad_mul P F)

theorem jetIndex_pad_mul {Γ s} (P : PoleData Γ s) (F : PhysicalRow) :
    jetIndex (pad P * F) ≤ jetIndex F := by
  simp only [jetIndex, MvPolynomial.weightedTotalDegree]
  exact Finset.sup_mono (support_pad_mul P F)

theorem degreeOf_pad_mul {Γ s} (P : PoleData Γ s) (F : PhysicalRow) (i : SeedVar) :
    (pad P * F).degreeOf i ≤ F.degreeOf i := by
  simp only [MvPolynomial.degreeOf_eq_sup]
  exact Finset.sup_mono (support_pad_mul P F)

theorem seedDegree_pad_mul {Γ s} (P : PoleData Γ s) (F : PhysicalRow) :
    seedDegree (pad P * F) ≤ seedDegree F := degreeOf_pad_mul P F none

theorem caps_pad_mul {Γ s} (P : PoleData Γ s) {F : PhysicalRow}
    (h : Caps firstBox F) : Caps secondBox (pad P * F) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨(jetTotal_pad_mul P F).trans (h1.trans ?_), (jetIndex_pad_mul P F).trans h2,
    (degreeOf_pad_mul P F _).trans h3, (seedDegree_pad_mul P F).trans h4⟩
  simp [firstBox, secondBox]

theorem trueCut_pad_mul {Γ s} (P : PoleData Γ s) {F : PhysicalRow} {t : ℕ}
    (h : TrueCut P.H.natDegree (t + (firstBox.b + firstBox.j) * P.H.natDegree) F) :
    TrueCut P.H.natDegree (t + (secondBox.b + secondBox.j) * P.H.natDegree) (pad P * F) := by
  intro m hm
  have hm' : m ∈ F.support := support_pad_mul P F hm
  have h1 := h m hm'
  have hdeg : ((pad P * F).coeff m).natDegree ≤ 31 * P.H.natDegree + (F.coeff m).natDegree := by
    rw [coeff_pad_mul]
    exact (Polynomial.natDegree_mul_le).trans
      (Nat.add_le_add_right Polynomial.natDegree_pow_le _)
  have hb : (secondBox.b + secondBox.j) * P.H.natDegree =
      (firstBox.b + firstBox.j) * P.H.natDegree + 31 * P.H.natDegree := by
    simp only [firstBox, secondBox]; ring
  rw [hb]
  omega

theorem contact_pad_mul {Γ s} (P : PoleData Γ s) {w : I → K} {F : PhysicalRow}
    (h : PhysicalContact w F) : PhysicalContact w (pad P * F) := by
  intro i a
  have hmul : K1_13_4.backwardShift (embed (node i)) (embed (w i)) (pad P * F) =
      MvPolynomial.C (P.H ^ 31) * K1_13_4.backwardShift (embed (node i)) (embed (w i)) F := by
    simp only [K1_13_4.backwardShift, pad, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C]
  rw [hmul, MvPolynomial.coeff_C_mul]
  exact Dvd.dvd.mul_left (h i a) _

theorem pole_pad_mul {Γ s} (P : PoleData Γ s) (L : ResidueChart P) {F : PhysicalRow}
    (h : (MvPolynomial.C (K1_13_4.liftX P.H)) ^ (firstBox.b + firstBox.j) ∣ restore P L F) :
    (MvPolynomial.C (K1_13_4.liftX P.H)) ^ (secondBox.b + secondBox.j) ∣ restore P L (pad P * F) := by
  have hr : restore P L (pad P * F) =
      (MvPolynomial.C (K1_13_4.liftX P.H)) ^ 31 * restore P L F := by
    simp only [restore, pad, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C]
    simp [K1_13_4.liftX, Polynomial.map_pow, MvPolynomial.C_pow]
  have hb : secondBox.b + secondBox.j = 31 + (firstBox.b + firstBox.j) := by
    simp only [firstBox, secondBox]
  rw [hr, hb, pow_add]
  exact mul_dvd_mul_left _ h

/-- The padded row is a second-box source of seed degree at most 28800 and total degree at most 6789. -/
theorem source_pad_mul {Γ s} {w : I → K} (P : PoleData Γ s) (L : ResidueChart P) {t : ℕ}
    {F : PhysicalRow} (hF : Source w P L firstBox t F) (hs : seedDegree F ≤ 28800) :
    Source27 w P L secondBox t (pad P * F) ∧ jetTotal (pad P * F) ≤ 6789 := by
  obtain ⟨hc, hcut, hphys, hpole⟩ := hF
  have hcaps := caps_pad_mul P hc
  refine ⟨⟨⟨hcaps, trueCut_pad_mul P hcut, contact_pad_mul P hphys, pole_pad_mul P L hpole⟩, ?_⟩, ?_⟩
  · exact (seedDegree_pad_mul P F).trans (hs.trans (by simp [seedCap, secondBox]))
  · exact (jetTotal_pad_mul P F).trans hc.1

/-- Padding as a `Geom`-linear map. -/
def padMap {Γ s} (P : PoleData Γ s) : PhysicalRow →ₗ[Geom] PhysicalRow :=
  LinearMap.mulLeft Geom (pad P)

theorem padMap_injective {Γ s} (P : PoleData Γ s) : Function.Injective (padMap P) := by
  intro x y h
  exact mul_left_cancel₀ (pad_ne_zero P) h

theorem independent_pad {Γ s} (P : PoleData Γ s) {n : ℕ} (e : Fin n → PhysicalRow)
    (he : LinearIndependent Geom e) : LinearIndependent Geom (fun i => pad P * e i) :=
  he.map' (padMap P) (LinearMap.ker_eq_bot.mpr (padMap_injective P))

/-- Rank transfer: independent first-box rows of seed degree at most 28800 yield independent
second-box rows of total degree at most 6789. -/
theorem rank_pad {Γ s} {w : I → K} (P : PoleData Γ s) (L : ResidueChart P) {t n : ℕ}
    (e : Fin n → PhysicalRow) (he : LinearIndependent Geom e)
    (hsrc : ∀ i, Source w P L firstBox t (e i)) (hs : ∀ i, seedDegree (e i) ≤ 28800) :
    ∃ g : Fin n → PhysicalRow, LinearIndependent Geom g ∧
      ∀ i, Source27 w P L secondBox t (g i) ∧ jetTotal (g i) ≤ 6789 :=
  ⟨fun i => pad P * e i, independent_pad P e he, fun i => source_pad_mul P L (hsrc i) (hs i)⟩

/-- The requested single-row statement. -/
theorem pad_source {Γ s} {w : I → K} (P : PoleData Γ s) (L : ResidueChart P) {t : ℕ}
    {F : PhysicalRow} (hF : Source w P L firstBox t F) (hs : seedDegree F ≤ 28800) :
    ∃ G, Source27 w P L secondBox t G ∧ jetTotal G ≤ 6789 :=
  ⟨pad P * F, source_pad_mul P L hF hs⟩

end
end Pad64

end Merged_Pad64
