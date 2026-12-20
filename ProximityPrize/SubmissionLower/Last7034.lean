import ProximityPrize.SubmissionLower.Late7034

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

namespace Koala7034

noncomputable section
open MvPolynomial Finset
open Koala7000.IsolatedJet22J (BaseField Poly4 p7000 jetPoint)
open K1 (K I)
open K1_14 (L liftPoly)
open scoped Classical BigOperators

open Koala7000.FloorBeforeFrob (hasseZ4 coeff_hasseZ4 hasseZ4_zero σB σB_jetPoint_fixed)
open Koala7000.Cascade26A (prime_not_dvd_hasse pow_dvd_of_forall_hasseZ4_dvd exactClass4)
open Koala7000.StaticDiff (pderivX support_pderivX_subset dX dX_eval dX_C dX_algebraMap dX_pow dX_zero)
open scoped Pointwise

open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues residueAt
  otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X hasse2_add
  hasse2_mul hasse2_map hasse2_natDegree_le grade2 jetOrder2 coeffAt2 atPhysical2 physical2
  evalSeedAt evalAt2 sourceHasse2 coeffAt2_sourceHasse2 seedCoeff_coeff_eq forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triLayerCount triCount
  triDegreeSum triIndexSum triDegSqSum triRank LocalJet)
open Koala7000.Plucker (jetMon3 triSupportFinset mem_triSupportFinset card_triSupportFinset
  sum_deg_triSupportFinset sum_idx_triSupportFinset sum_degSq_triSupportFinset sourceCoeff2
  forward2Gen sourceHasse2Gen coeff_sourceHasse2Gen SingleSeedSlice SimplePoleKer
  singleLift TriWeightedAmbient triWeightedEligible)
open Koala7000.Anchor25Q (localVal t_pow_dvd_forward2Gen_iff IsPrimitiveX IsOnePole toPoly4 ofPoly4
  isOnePole_ofPoly4 toPoly4_ofPoly4 ofPoly4_toPoly4 gauss_lemma_onePole)
open scoped Polynomial

open Koala7000.Anchor25Q (toPoly5 coeff_toPoly5 coeff_toPoly4 toPoly5_ne_zero)

open Koala7000.Plucker (triWeightedAmbient_le_rect triWeightedAmbient_finite_and_finrank)

open Koala7024.Contact (Factors factors_exist)
open Koala7000.Cascade26A (CancelZ cancelZ_scale hasseZ4_mul_one)

lemma pack_dvd_of_all {P : Poly4} {A : Factors P} {S : Finset Poly4} (hs : S ⊆ A.s)
    {g : Poly4} (h : ∀ p ∈ S, p ∣ g) : pack S ∣ g := by
  simpa [pack] using A.prod_dvd hs (fun _ => 1) (G := g) (by simpa using h)

lemma pack_nondiv {P : Poly4} {A : Factors P} {S : Finset Poly4} (hs : S ⊆ A.s)
    (hm : ∀ p ∈ S, mov p) (hx : box (pack S) ≤ small) {p : Poly4} (hp : p ∈ S) :
    ¬ p ∣ hasseZ4 1 (pack S) := by
  have hi := A.irr _ (hs hp)
  have hu : (box p).a ≤ 10000 := ((box_dvd (pack_ne hs) (pack_mem hp)).trans hx).2.2.1
  have hn := prime_not_dvd_hasse hi (hm _ hp).1 (hu.trans_lt (by decide))
  have he : pack S = p * pack (S.erase p) := (Finset.mul_prod_erase S (fun p => p) hp).symm
  rw [he,hasseZ4_mul_one]
  intro hd
  have hd' := (dvd_add_right (dvd_mul_right p _)).mp hd
  have hprod := (hi.prime.dvd_or_dvd hd').resolve_left hn
  obtain ⟨q,hq,hdiv⟩ := (hi.prime.dvd_finsetProd_iff _).mp hprod
  obtain ⟨hne,hmem⟩ := mem_erase.mp hq
  exact A.not_dvd (hs hp) (hs hmem) hne.symm hdiv

lemma pack_cancel {P : Poly4} {A : Factors P} {S : Finset Poly4} (hs : S ⊆ A.s)
    (hm : ∀ p ∈ S, mov p) (hx : box (pack S) ≤ small) : CancelZ (pack S) := by
  intro B hd
  refine pack_dvd_of_all hs fun p hp => ?_
  exact ((A.irr _ (hs hp)).prime.dvd_or_dvd ((pack_mem hp).trans hd)).resolve_right
    (pack_nondiv hs hm hx hp)

lemma pack_move {P : Poly4} {A : Factors P} {S : Finset Poly4} (hs : S ⊆ A.s)
    (hn : S.Nonempty) (hm : ∀ p ∈ S, mov p) : mov (pack S) := by
  obtain ⟨p,hp⟩ := hn
  have he := box_dvd (pack_ne hs) (pack_mem hp)
  exact ⟨(hm _ hp).1.trans he.2.2.1,(hm _ hp).2.trans he.2.1⟩

lemma pack_erase_box {P : Poly4} {A : Factors P} {S : Finset Poly4} (hs : S ⊆ A.s)
    {p : Poly4} (hp : p ∈ S) :
    box (pack S) = box p + box (pack (S.erase p)) := by
  have he : pack S = p * pack (S.erase p) := (Finset.mul_prod_erase S (fun p => p) hp).symm
  rw [he,box_mul (A.irr _ (hs hp)).ne_zero (pack_ne (Subset.trans (erase_subset _ _) hs))]

lemma single_prime {P : Poly4} {A : Factors P} {S : Finset Poly4} (hs : S ⊆ A.s)
    (hm : ∀ p ∈ S, mov p) {p : Poly4} (hp : p ∈ S)
    (h1 : (box (pack S)).r = 1) : box p = box (pack S) := by
  have hb := pack_erase_box hs hp
  have he : S.erase p = ∅ := by
    by_contra h
    have ht := erase_subset p S
    have hk := (pack_move (Subset.trans ht hs) (nonempty_iff_ne_empty.mpr h)
      (fun q hq => hm _ (ht hq))).2
    have hl := (hm _ hp).2
    rw [hb,Box.add_eq] at h1
    dsimp only at h1
    omega
  rw [hb,he];simp [pack,box_one]

lemma get_offer {u del} (M : P1.ModelAt 35115 u del) {Γ : Finset K}
    (F : P1.FamilyAt 179050 M Γ) (h : LastStep M F)
    {P R : Poly4} (hht : LastHeight M R) (hd : P ^ 7 ∣ R)
    (hp : P ≠ 0) (hm : mov P) (hx : box P ≤ small) (hc : CancelZ P) :
    Offers M F P := by
  obtain ⟨T,c,hc0,hprim,he⟩ := exists_prim hp
  have hcap : box (toBase T) = box P := by rw [he,scal_box P hc0]
  have hcan : CancelZ (toBase T) := by rw [he];exact cancelZ_scale hc hc0
  have hm' : mov (toBase T) := by unfold mov; rw [hcap];exact hm
  have hd' : toBase T ^ 7 ∣ R := by
    rw [he,mul_pow]
    have hu : IsUnit ((MvPolynomial.C c : Poly4)^7) := ((isUnit_iff_ne_zero.mpr hc0).map _).pow _
    exact (show (MvPolynomial.C c)^7 * P^7 ∣ P^7 by
      simpa using mul_dvd_mul (show _ ∣ (1 : Poly4) from hu.dvd) (dvd_refl (P ^ 7))).trans hd
  have hoff := h T hprim hcan hm' (by rw [hcap];exact hx) (hht T hprim hd')
  rw [he] at hoff
  exact base_scaled M F hc0 hoff

lemma offer_count {u del} (M : P1.ModelAt 35115 u del) {Γ : Finset K}
    (F : P1.FamilyAt 179050 M Γ) (hlo : 3323 ≤ M.overhead) (hhi : M.overhead ≤ 3951)
    {P : Poly4} {A : Factors P} {S : Finset Poly4} (hS : S ⊆ A.s)
    (hm : ∀ p ∈ S, mov p) (hx : box (pack S) ≤ small)
    {p g : Poly4} (hp : p ∈ S) (hpg : ¬ p ∣ g)
    (hy : box g ≤ small ∨ ∃ y : Box, box g ≤ y ∧ Rates (box (pack S)) y)
    (hk : ∀ γ ∈ Γ, eval (labelJet M F γ) (pack S) = 0 →
      eval (labelJet M F γ) (hasseZ4 1 (pack S)) ≠ 0 → eval (labelJet M F γ) g = 0)
    {Δ : Finset K} (hs : Δ ⊆ Γ) (hv : ∀ γ ∈ Δ, eval (labelJet M F γ) p = 0) :
    10 * (Δ.card : ℤ) ≤ baseBill (box p) + 2*side (box p) +
      (premium (box (pack S)).d (box (pack S)).r -
       premium ((box (pack S)).d - (box p).d) ((box (pack S)).r - (box p).r)) := by
  let good (γ : K) := eval (labelJet M F γ) (hasseZ4 1 (pack S)) = 0
  let T := Δ.filter good
  let U := Δ.filter (fun γ => ¬ good γ)
  have ht : T ⊆ Δ := filter_subset _ _
  have hu : U ⊆ Δ := filter_subset _ _
  have hcard : T.card + U.card = Δ.card := card_filter_add_card_filter_not _
  have hpq := box_dvd (pack_ne hS) (pack_mem hp)
  have hpx := hpq.trans hx
  have hi := A.irr p (hS hp)
  have h₁ := side_count M F hlo hhi hi (pack_nondiv hS hm hx hp) hpx ((box_hasse 1 _).trans hx)
    (Subset.trans ht hs) (fun γ hγ => hv γ (ht hγ)) (fun _ hγ => (mem_filter.mp hγ).2)
  have hgue : ∀ γ ∈ U, eval (labelJet M F γ) g = 0 := by
    intro γ hγ
    apply hk _ (hs (hu hγ)) _ (mem_filter.mp hγ).2
    obtain ⟨q,he⟩ := pack_mem hp
    rw [he,map_mul,hv γ (hu hγ),zero_mul]
  have h₀ := side_nonneg (Box.rd p)
  rcases hy with h | ⟨y,hy,hr⟩
  · have h₂ := side_count M F hlo hhi hi hpg hpx h (Subset.trans hu hs)
      (fun γ hγ => hv γ (hu hγ)) hgue
    have h₃ := base_nonneg (box p)
    have h₄ : 0 ≤ premium (box (pack S)).d (box (pack S)).r -
        premium ((box (pack S)).d - (box p).d) ((box (pack S)).r - (box p).r) := by
      have hm' := premium_mono (Nat.sub_le (box (pack S)).d (box p).d) (Nat.sub_le (box (pack S)).r (box p).r)
      omega
    omega
  · have hrest : (box p).d-(box p).r ≤ (box (pack S)).d-(box (pack S)).r := by
      obtain ⟨q,he⟩ := pack_mem hp
      have hn : q ≠ 0 := fun hh => pack_ne hS (by rw [he,hh,mul_zero])
      rw [he,box_mul hi.ne_zero hn,Box.add_eq]
      have := Box.rd q
      dsimp only;omega
    have h₂ := rate_count M F hlo hhi hi hpg hx hpq (Box.rd _) (hm _ hp).2 hrest (single_prime hS hm hp)
      hy hr (Subset.trans hu hs) (fun γ hγ => hv γ (hu hγ)) hgue
    omega


theorem last_count {u del} (M : P1.ModelAt 35115 u del) {Γ : Finset K}
    (F : P1.FamilyAt 179050 M Γ) (hlo : 3323 ≤ M.overhead) (hhi : M.overhead ≤ 3951)
    (hl : LastStep M F) {R : Poly4} (hht : LastHeight M R)
    {P : Poly4} {A : Factors P} {S : Finset Poly4} (hS : S ⊆ A.s)
    (hm : ∀ p ∈ S, mov p) (hx : box (pack S) ≤ small) (hd : pack S ^ 7 ∣ R)
    {Δ : Finset K} (hs : Δ ⊆ Γ) (hv : ∀ γ ∈ Δ, eval (labelJet M F γ) (pack S) = 0) :
    10 * (Δ.card : ℤ) ≤ lateBill (box (pack S)) := by
  induction S using Finset.strongInductionOn generalizing Δ with
  | _ S ih =>
    by_cases hn : S.Nonempty
    case neg =>
      have he := Finset.not_nonempty_iff_eq_empty.mp hn
      have h0 : Δ = ∅ := eq_empty_iff_forall_notMem.mpr fun γ hγ => by simpa [he,pack] using hv γ hγ
      rw [h0,he];simp [pack,box_one,lateBill,baseBill,tariff,side,fee,zht,mix,premium]
    obtain ⟨g,hg,hy,hk⟩ := get_offer M F hl hht hd (pack_ne hS) (pack_move hS hn hm) hx
      (pack_cancel hS hm hx)
    have hex : ∃ p ∈ S, ¬ p ∣ g := by
      by_contra! h
      exact hg (pack_dvd_of_all hS h)
    obtain ⟨p,hp,hpg⟩ := hex
    let T := Δ.filter fun γ => eval (labelJet M F γ) p = 0
    let U := Δ.filter fun γ => ¬eval (labelJet M F γ) p = 0
    have ht : T ⊆ Δ := filter_subset _ _
    have hu : U ⊆ Δ := filter_subset _ _
    have hc : T.card + U.card = Δ.card := card_filter_add_card_filter_not _
    have h1 := offer_count M F hlo hhi hS hm hx hp hpg hy hk (Subset.trans ht hs)
      (fun _ hγ => (mem_filter.mp hγ).2)
    have he : pack S = p * pack (S.erase p) := (Finset.mul_prod_erase S (fun p => p) hp).symm
    have hd' : pack (S.erase p) ∣ pack S := ⟨p,he.trans (mul_comm _ _)⟩
    have ht' := erase_subset p S
    have h2 := ih _ (erase_ssubset hp) (Subset.trans ht' hS) (fun q hq => hm _ (ht' hq))
      ((box_dvd (pack_ne hS) hd').trans hx) ((pow_dvd_pow_of_dvd hd' _).trans hd) (Subset.trans hu hs)
      (by
        intro γ hγ
        have h0 := hv γ (hu hγ)
        rw [he,map_mul] at h0
        exact (mul_eq_zero.mp h0).resolve_left (mem_filter.mp hγ).2)
    have h3 := late_step (box p) (box (pack (S.erase p)))
    have hpe := pack_erase_box hS hp
    have hd_sub : (box (pack S)).d - (box p).d = (box (pack (S.erase p))).d := by
      have := congrArg Box.d hpe; simp only [Box.add_eq] at this; omega
    have hr_sub : (box (pack S)).r - (box p).r = (box (pack (S.erase p))).r := by
      have := congrArg Box.r hpe; simp only [Box.add_eq] at this; omega
    rw [← hpe] at h3
    rw [hd_sub, hr_sub] at h1
    omega

end
end Koala7034
