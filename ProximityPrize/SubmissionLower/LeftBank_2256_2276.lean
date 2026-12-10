import ProximityPrize.SubmissionLower.MasterBridge6974
import ProximityPrize.SubmissionLower.Left2276Anchor
import ProximityPrize.SubmissionLower.Left2276Lower
import ProximityPrize.SubmissionLower.Left2276Gate
import ProximityPrize.SubmissionLower.Left2276Table

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-!
# Complete Left-Bank Window Bound for `A = 179,691`, `2256 ≤ M.overhead ≤ 2276`

Assembles the unscaled dual-bank (`B = 4,024` + `B = 12,072`) proof for `1 ≤ M.overhead ≤ 2276`
against `budget2276 = windowBudget 2256 = 274,810,727,658,679,627`:
- `Left2276Anchor.anchor_of_family_2276` (`(146, 61, 16)` Euler anchor at `D = 133,347`, `m = 109`),
- `Left2276Base` (`Messages2276`, `SmallFactor2276`, `lower_of_anchor_2276`, `layer_budget_4`,
  `layer_budget_12`, `order_of_contact_4`, `order_of_contact_12`),
- `Left2276Lower.lower_count_2276` (unscaled lower-jet count),
- `Left2276Fat` (`fat_of_family_2276` with single-slope `(8, 57)` resultant order `24,972` and
  `fat_price_2276_plus_book` absorbing `book.card ≤ 59,600` directly into the isolated-point surplus),
- `Left2276Prices` (`price_of_witness_2276` + `shared_price_2276`),
- `Left2276Gate.gate_price_of_id` (all 43 verified dual-bank gate packets),
- `Left2276Alloc.total_2276` + `Left2276Table.pointTable_2276` (all 55 bands, 0 fails).

Exports `Koala6974.Closing.leftBank_2256_2276_cover : Koala6974.Closing.BandCover 2256 2276`,
connecting `Low6974Below2255` (`[1, 2255]`) seamlessly to `Band74M_Unified` (`[2277, 2290]`).
-/

namespace Koala6974.LeftBank2276

noncomputable section

open Polynomial Finset MvPolynomial
open P3 (I K node)
open K1_13 (Geom Row Shape shape InBox extend atJet OrderAt OnFactor FatEligible)
open K1_13_1 (indexDegree_eq index_bounds)
open K1_13_6_1_4 (FullChamber)
open K1_13_8 (zeroShape)
open Low6969Prices (TrueWeightLE)
open KoalaRetainedCut (anchor_factors priority_pieces)
open Low6969RetainedCut (sumShape shape_of_product retained_power_dvd)
open Koala6974.Left2276Anchor (anchor_of_family_2276)
open Koala6974.Left2276Base (Messages2276 SmallFactor2276 ProperCut4
  primaryBox4 primaryBox12 primaryCutoff4 primaryCutoff12 weightCutoff4 weightCutoff12
  requiredOrder4 requiredOrder12 availability4 availability12 available4 extremal4 extremal12
  order_of_contact_4 order_of_contact_12 layer_budget_4 layer_budget_12
  trueWeight2276_to_70 messages_of_family_2276 factor_small_2276 lower_of_anchor_2276)
open Koala6974.Left2276Lower (lowerCap2276 lower_count_2276)
open Koala6974.Left2276Fat (fatPrice2276 fat_of_family_2276 fat_price_2276_plus_book)
open Koala6974.Left2276Prices (bestSurfaceCapGen bestContractedSurfaceCapGen
  physicalPriceGen nonGatePrice2276 sharedPrice2276
  exists_divided_cut_2276 price_of_witness_2276 shared_price_2276)
open Koala6974.Left2276Gate (gate_price_of_id)
open Koala6974.Left2276Bands (budget2276 Fits2276 admits_floor_2276)
open Koala6974.Left2276Alloc (total_2276)
open Koala6974.Left2276Table (pointTable_2276)
open scoped BigOperators Polynomial

/-! ### Helper Bounds -/

private theorem trueWeightLE_mono {P : Row 4} {A B : ℕ} (h : TrueWeightLE P A) (hAB : A ≤ B) :
    TrueWeightLE P B :=
  fun m hm => (h m hm).trans hAB

private theorem bestContractedSurfaceCapGen_le_bestSurfaceCapGen (x h q : Shape) (l : ℕ) :
    bestContractedSurfaceCapGen x h q l ≤ bestSurfaceCapGen x q := by
  unfold bestContractedSurfaceCapGen bestSurfaceCapGen
  dsimp only
  set qh := Low6969RetainedCut.chamberHull (Koala6974.Left2276Prices.residualBoxGen q h l)
  set s0 := K1_13.ceilDiv (Koala6974.Left2276Shared.TallyOld2276.surfaceNumerator32Gen x.chamber q) 32
  set s1 := if 0 < qh.t then min s0 (K1_13.ceilDiv (Koala6974.Left2276Shared.TallyOld2276.surfaceNumerator32Gen x.chamber qh) 32) else s0
  have hs1 : s1 ≤ s0 := by
    dsimp only [s1]
    split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  split_ifs with ht hqt
  · exact (min_le_left _ _).trans (min_le_min_right _ hs1)
  · exact min_le_min_right _ hs1
  · exact hs1

private theorem nonGatePrice2276_le_physicalPriceGen (x h q : Shape) (l : ℕ) :
    nonGatePrice2276 x h q l ≤ physicalPriceGen x q l := by
  unfold nonGatePrice2276 physicalPriceGen
  have h1 := bestContractedSurfaceCapGen_le_bestSurfaceCapGen x h q l
  have h2 := Low6969Monotone.ceil_mono
    (Nat.add_le_add_right h1 (Koala6974.Left2276Prices.continuedCapGen x q)) l
  omega

private theorem primaryBox4_fullChamber : FullChamber primaryBox4 :=
  ⟨⟨by decide, by decide⟩, by decide⟩

private theorem primaryBox12_fullChamber : FullChamber primaryBox12 :=
  ⟨⟨by decide, by decide⟩, by decide⟩

private theorem primaryBox4_unit : InBox ⟨1, 3, 1⟩ primaryBox4 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

private theorem primaryBox12_unit : InBox ⟨1, 3, 1⟩ primaryBox12 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-! ### Bank-4 Proper Cut, Contracted Floor Price, and Bank-12 Physical Price -/

private theorem proper_cut4_2276 {w Γ s} (hm : Messages2276 w Γ s) {f : Row 4}
    (hsmall : SmallFactor2276 f) (hchar : f.degreeOf 3 < K1.p)
    {l : ℕ} (hlpos : 0 < l) (hle : l ≤ availability4 w f) :
    ProperCut4 f Γ s l := by
  obtain ⟨T, hT, P, hP, hle_req, a, ha_le, hdiv, hnext⟩ := extremal4 (hlpos.trans_le hle)
  have hP0 : P ≠ 0 := fun hz => hnext (hz ▸ dvd_zero _)
  have hweight : TrueWeightLE P weightCutoff4 :=
    trueWeightLE_mono (trueWeight2276_to_70 hP.1.1 hP.2.1) (Nat.add_le_add_right hT _)
  obtain ⟨Q, hQprop, hQbox, hQweight, hQord⟩ :=
    exists_divided_cut_2276 hP0 one_ne_zero hsmall.1 hsmall.2.1 hchar isRelPrime_one_right
      (by omega : l ≤ requiredOrder4 T - a) hP.1 hweight (by simp) hdiv hnext
  have hQbox' : InBox (shape Q) primaryBox4 :=
    ⟨hQbox.1.trans (Nat.sub_le _ _), hQbox.2.1.trans (Nat.sub_le _ _), hQbox.2.2.trans (Nat.sub_le _ _)⟩
  refine ⟨Q, hQprop, hQbox', hQweight, fun γ hγ => ?_⟩
  apply hQord (extend (s γ))
  · simp [atJet]
  · obtain ⟨S, hS, hval⟩ := hm.hits γ hγ
    exact order_of_contact_4 w P hT hP.2.1 hP.2.2.2
      (Polynomial.natDegree_map_le.trans (hm.degree γ hγ)) hS
      (fun j hj => by rw [Polynomial.eval_map, Polynomial.eval₂_hom, hval j hj])

private theorem companion_price_floor_2276 {w Γ s} (hm : Messages2276 w Γ s)
    {n : ℕ} (f : Fin n → Row 4) (hsmall : ∀ i, SmallFactor2276 (f i))
    (hdiff : ∀ i j, i ≠ j → ¬ Associated (f i) (f j))
    (z : Finset (Fin n)) (hz : ∀ j ∈ z, availability4 w (f j) = 0)
    {i : Fin n} (hi : i ∉ z) {l : ℕ} (hlpos : 0 < l) (hle : l ≤ availability4 w (f i))
    (hchar : (f i).degreeOf 3 < K1.p)
    (Δ : Finset K) (hsub : Δ ⊆ Γ)
    (hon : ∀ γ ∈ Δ, OnFactor (f i) (extend (s γ)))
    (hoff : ∀ γ ∈ Δ, atJet (∏ j ∈ z, f j) (extend (s γ)) ≠ 0)
    (h : Shape) (hfloor : InBox h (sumShape z (fun j => shape (f j)))) :
    Δ.card ≤ nonGatePrice2276 (shape (f i)) h primaryBox4 l := by
  obtain ⟨T, hT, P, hP, hle_req, a, ha_le, hdiv, hnext⟩ := extremal4 (hlpos.trans_le hle)
  have hP0 : P ≠ 0 := fun h0 => hnext (h0 ▸ dvd_zero _)
  let H : Row 4 := ∏ j ∈ z, f j
  have hH0 : H ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => (hsmall j).1.ne_zero
  have hrel : IsRelPrime (f i) H := by
    apply IsRelPrime.prod_right
    intro j hj
    exact (hsmall i).1.isRelPrime_iff_not_dvd.mpr fun hd =>
      hdiff i j (fun heq => hi (heq ▸ hj)) ((hsmall i).1.associated_of_dvd (hsmall j).1 hd)
  have hdivH : H ^ requiredOrder4 T ∣ P := by
    apply retained_power_dvd z f (fun j => (hsmall j).1) hdiff
    intro j hj
    have h0 := available4 (f j) hT P hP
    simpa only [hz j hj, Nat.sub_zero] using h0
  have hweight : TrueWeightLE P weightCutoff4 :=
    trueWeightLE_mono (trueWeight2276_to_70 hP.1.1 hP.2.1) (Nat.add_le_add_right hT _)
  have hord (γ : K) (hγ : γ ∈ Δ) : OrderAt P (extend (s γ)) (requiredOrder4 T) := by
    obtain ⟨S, hS, hval⟩ := hm.hits γ (hsub hγ)
    exact order_of_contact_4 w P hT hP.2.1 hP.2.2.2
      (Polynomial.natDegree_map_le.trans (hm.degree γ (hsub hγ))) hS
      (fun j hj => by rw [Polynomial.eval_map, Polynomial.eval₂_hom, hval j hj])
  have hfloor' : InBox h (shape H) := by
    rwa [shape_of_product z f (fun j _ => (hsmall j).1.ne_zero)]
  exact price_of_witness_2276 (hm.mono hsub) (hsmall i) hchar
    primaryBox4_fullChamber primaryBox4_unit (by decide) (by decide)
    hon hoff hP0 hH0 hrel hlpos (by omega : l ≤ requiredOrder4 T - a)
    hP.1 hweight hord hdivH hdiv hnext h hfloor'

private theorem phys12_price_2276 {w Γ s} (hm : Messages2276 w Γ s) {f : Row 4}
    (hsmall : SmallFactor2276 f) (hchar : f.degreeOf 3 < K1.p)
    (hon : ∀ γ ∈ Γ, OnFactor f (extend (s γ)))
    {l : ℕ} (hlpos : 0 < l) (hle : l ≤ availability12 w f) :
    Γ.card ≤ physicalPriceGen (shape f) primaryBox12 l := by
  obtain ⟨T, hT, P, hP, hle_req, a, ha_le, hdiv, hnext⟩ := extremal12 (hlpos.trans_le hle)
  have hP0 : P ≠ 0 := fun h0 => hnext (h0 ▸ dvd_zero _)
  have hweight : TrueWeightLE P weightCutoff12 :=
    trueWeightLE_mono (trueWeight2276_to_70 hP.1.1 hP.2.1) (Nat.add_le_add_right hT _)
  have hord (γ : K) (hγ : γ ∈ Γ) : OrderAt P (extend (s γ)) (requiredOrder12 T) := by
    obtain ⟨S, hS, hval⟩ := hm.hits γ hγ
    exact order_of_contact_12 w P hT hP.2.1 hP.2.2.2
      (Polynomial.natDegree_map_le.trans (hm.degree γ hγ)) hS
      (fun j hj => by rw [Polynomial.eval_map, Polynomial.eval₂_hom, hval j hj])
  have hfloor : InBox zeroShape (shape (1 : Row 4)) := ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  have hng := price_of_witness_2276 hm hsmall hchar
    primaryBox12_fullChamber primaryBox12_unit (by decide) (by decide)
    hon (fun _ _ => by simp [atJet]) hP0 one_ne_zero isRelPrime_one_right
    hlpos (by omega : l ≤ requiredOrder12 T - a) hP.1 hweight hord (by simp) hdiv hnext
    zeroShape hfloor
  exact hng.trans (nonGatePrice2276_le_physicalPriceGen _ _ _ _)

/-! ### Complete `[1, 2276]` Unscaled Family-Cardinality Theorem -/

theorem window_2256_2276_sharp {cap u del Γ} (M : P1.ModelAt cap u del)
    (F : P1.FamilyAt 179691 M Γ) (lo : 1 ≤ M.overhead) (hi : M.overhead ≤ 2276) :
    Γ.card ≤ budget2276 := by
  classical
  have hm := messages_of_family_2276 M F hi
  obtain ⟨P, hP, hbox, _, hw, _, hz⟩ := anchor_of_family_2276 M F hi
  obtain ⟨n, f, factors, different, prodDvd, covers⟩ := anchor_factors hP
  let top := (shape P).t
  have htop : top ≤ 16 := hbox.2.2
  have small (i : Fin n) : SmallFactor2276 (f i) := factor_small_2276 hP hbox hw
    (factors i).1 (factors i).2.1 (factors i).2.2
  have fits : Fits2276 top (fun i => shape (f i)) := by
    refine ⟨fun i => ⟨(factors i).2.1, index_bounds (f i)⟩, ?_, ?_, ?_⟩
    · have h := sum_weightedTotalDegree_le_of_prod_dvd (1 : Fin 4 → ℕ) Finset.univ f hP prodDvd
      simp only [weightedTotalDegree_one] at h
      exact h.trans hbox.1
    · have h := sum_weightedTotalDegree_le_of_prod_dvd Fin.val Finset.univ f hP prodDvd
      simp only [← indexDegree_eq] at h
      exact h.trans hbox.2.1
    · have h := sum_weightedTotalDegree_le_of_prod_dvd (Pi.single (3 : Fin 4) 1) Finset.univ f hP prodDvd
      change (∑ i, (f i).degreeOf 3) ≤ P.degreeOf 3
      simpa only [weightedTotalDegree_piSingle] using h
  have hchar (i : Fin n) : (f i).degreeOf 3 < K1.p :=
    (small i).2.2.1.2.2.trans_lt (by decide : 16 < K1.p)
  let l4 (i : Fin n) := availability4 M.word (f i)
  let l12 (i : Fin n) := availability12 M.word (f i)
  let z := Finset.univ.filter fun i => l4 i = 0
  have hzero (i : Fin n) : i ∈ z ↔ l4 i = 0 := by simp [z]
  have hlayers4 := layer_budget_4 (w := M.word) f (fun i => (factors i).1) different
  have hlayers12 := layer_budget_12 (w := M.word) f (fun i => (factors i).1) different
  by_cases hneed : ∃ i₀ : Fin n, l4 i₀ = 0 ∧ (shape (f i₀)).b ≤ 27 ∧ FatEligible (shape (f i₀))
  · obtain ⟨i₀, hi0_z, hi0_b, _⟩ := hneed
    obtain ⟨book, E, hbook, hE⟩ := fat_of_family_2276 M F lo hi
    obtain ⟨low, pieces, lowSub, lowOn, sub, on, off, total⟩ := priority_pieces
      (fun i => (factors i).2.2) F.scalar book z (fun γ hγ => covers _ (hz γ hγ))
    let cost (i : Fin n) : ℕ := if i = i₀ then (pieces i).card + book.card else (pieces i).card
    have hlow : low.card ≤ lowerCap2276 top :=
      lower_count_2276 htop (hm.mono lowSub) _ (lower_of_anchor_2276 P hP hbox hw) lowOn
    have hsum_cost : (∑ i : Fin n, cost i) = (∑ i : Fin n, (pieces i).card) + book.card := by
      have hsplit : ∀ i : Fin n, cost i = (pieces i).card + (if i = i₀ then book.card else 0) := by
        intro i; dsimp only [cost]; split_ifs <;> omega
      simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have halloc : low.card + (∑ i, cost i) ≤ budget2276 := by
      apply total_2276 pointTable_2276 htop hlow (fun i => shape (f i)) fits
        (fun i => Height2307Allocation.index_le (f i)) l4 l12 cost hlayers4 hlayers12
      · intro i m hp hl k hk
        have hne : i ≠ i₀ := fun heq => by subst heq; omega
        have hni : i ∉ z := fun h => (Nat.ne_of_gt (hp.trans_le hl)) ((hzero i).mp h)
        simp only [cost, hne, ↓reduceIte]
        exact companion_price_floor_2276 hm f small different z (fun j hj => (hzero j).mp hj)
          hni hp hl (hchar i) (pieces i) (sub i) (fun γ hγ => (on i γ hγ).2) (off i hni)
          _ (admits_floor_2276 hk)
      · intro i m u hp hl hu
        have hne : i ≠ i₀ := fun heq => by subst heq; omega
        simp only [cost, hne, ↓reduceIte]
        have hcut := proper_cut4_2276 (hm.mono (sub i)) (small i) (hchar i) hp hl
        exact shared_price_2276 (hm.mono (sub i)) (f i) (small i)
          (fun γ hγ => (on i γ hγ).2) m hp hcut u hu
      · intro i m pid hp hl hgm
        have hne : i ≠ i₀ := fun heq => by subst heq; omega
        simp only [cost, hne, ↓reduceIte]
        have hcut := proper_cut4_2276 (hm.mono (sub i)) (small i) (hchar i) hp hl
        exact gate_price_of_id (hm.mono (sub i)) (small i) (fun γ hγ => (on i γ hγ).2)
          hp hcut (hchar i) pid hgm
      · intro i m hguard hp hl
        have hne : i ≠ i₀ := by
          intro heq; subst heq
          rcases hguard with hpos | h28
          · omega
          · rw [h28] at hi0_b; change 28 ≤ 27 at hi0_b; omega
        simp only [cost, hne, ↓reduceIte]
        exact phys12_price_2276 (hm.mono (sub i)) (small i) (hchar i)
          (fun γ hγ => (on i γ hγ).2) hp hl
      · intro i _ _ helig
        have hfp := fat_price_2276_plus_book (hm.mono (sub i)) (f i) (small i)
          (fun γ hγ => (on i γ hγ).2) helig E (fun γ hγ => hE γ (sub i hγ) (on i γ hγ).1)
        dsimp only [cost]
        split_ifs <;> omega
    omega
  · obtain ⟨low, pieces, lowSub, lowOn, sub, on, off, total⟩ := priority_pieces
      (fun i => (factors i).2.2) F.scalar (∅ : Finset K) z (fun γ hγ => covers _ (hz γ hγ))
    have hlow : low.card ≤ lowerCap2276 top :=
      lower_count_2276 htop (hm.mono lowSub) _ (lower_of_anchor_2276 P hP hbox hw) lowOn
    have halloc : low.card + (∑ i, (pieces i).card) ≤ budget2276 := by
      apply total_2276 pointTable_2276 htop hlow (fun i => shape (f i)) fits
        (fun i => Height2307Allocation.index_le (f i)) l4 l12 (fun i => (pieces i).card)
        hlayers4 hlayers12
      · intro i m hp hl k hk
        have hni : i ∉ z := fun h => (Nat.ne_of_gt (hp.trans_le hl)) ((hzero i).mp h)
        exact companion_price_floor_2276 hm f small different z (fun j hj => (hzero j).mp hj)
          hni hp hl (hchar i) (pieces i) (sub i) (fun γ hγ => (on i γ hγ).2) (off i hni)
          _ (admits_floor_2276 hk)
      · intro i m u hp hl hu
        have hcut := proper_cut4_2276 (hm.mono (sub i)) (small i) (hchar i) hp hl
        exact shared_price_2276 (hm.mono (sub i)) (f i) (small i)
          (fun γ hγ => (on i γ hγ).2) m hp hcut u hu
      · intro i m pid hp hl hgm
        have hcut := proper_cut4_2276 (hm.mono (sub i)) (small i) (hchar i) hp hl
        exact gate_price_of_id (hm.mono (sub i)) (small i) (fun γ hγ => (on i γ hγ).2)
          hp hcut (hchar i) pid hgm
      · intro i m _ hp hl
        exact phys12_price_2276 (hm.mono (sub i)) (small i) (hchar i)
          (fun γ hγ => (on i γ hγ).2) hp hl
      · intro i hl0 hb27 helig
        exact (hneed ⟨i, hl0, hb27, helig⟩).elim
    simp only [Finset.card_empty, zero_add] at total
    exact total.trans halloc

end
end Koala6974.LeftBank2276

namespace Koala6974.Closing

noncomputable section

/-- Discharged left-bank window `[2256, 2276]` against `windowBudget 2256 = 274,810,727,658,679,627`. -/
theorem leftBank_2256_2276_window :
    WindowBound 2256 2276 (windowBudget 2256) := by
  intro _ _ M _ hFam hlo hhi
  rw [windowBudget_2256_eq]
  have h1 : 1 ≤ P1.ModelAt.overhead M := by
    have h2 : (2256 : ℤ) ≤ P1.ModelAt.overhead M := hlo
    omega
  exact Koala6974.LeftBank2276.window_2256_2276_sharp M hFam h1 hhi

/-- Flexible `BandCover 2256 2276`, connecting `Low6974Below2255` (`[1, 2255]`) to
`Band74M_Unified` (`[2277, 2290]`). -/
theorem leftBank_2256_2276_cover : BandCover 2256 2276 :=
  bandCover_of_window 2256 2276 leftBank_2256_2276_window

end
end Koala6974.Closing
