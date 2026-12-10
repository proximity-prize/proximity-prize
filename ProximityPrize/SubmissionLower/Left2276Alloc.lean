import ProximityPrize.SubmissionLower.Left2276GateSpecs

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

/-!
# LeftBank 2256-2276 Unscaled Allocation Theorem (`total_2276`)

Proves `lowCost + ∑ i, cost i ≤ budget2276` from:
- Bank-4 and Bank-12 layer budgets (`LayerBudget4`, `LayerBudget12`),
- 55-band partition (`Left2276Bands`),
- Bank-4 order thresholds (`Left2276OrderTable.order4Check_sound`) plus the single Bank-12
  order bound `order12_18_50` (for the 9 Band-0 points `(18..21, 50, 11..15)`),
- 27 linear companion rules (`Left2276Companion.companion_sound_2276`),
- The 55-band `PointTable2276` certificate.
-/

namespace Koala6974.Left2276Alloc

open K1_13 (Shape InBox FatEligible)
open K1_13_8 (Valid zeroShape)
open Low6969SharedPrice (Rate)
open Koala6974.Left2276Base (primaryBox4 primaryBox12 LayerBudget4 LayerBudget12)
open Koala6974.Left2276Lower (lowerCap2276)
open Koala6974.Left2276Fat (fatPrice2276)
open Koala6974.Left2276Shared.Slope12 (RateFits12)
open Koala6974.Left2276Prices (physicalPriceGen nonGatePrice2276 sharedPrice2276)
open Koala6974.Left2276Orders (no_cut_shape_2276)
open Koala6974.Left2276Bands (Band2276 start2276 reserve2276 budget2276 factorCap2276
  pricingWeight2276 pricingDenom2276 allowance2276 fullCap2276 Fits2276 Admits2276
  denom_pos_2276 reserve_fits_2276 lowerCap2276_le_budget factorCap_mono_2276
  allowance_mono_2276 pricingWeight2276_sum_le admits_floor_2276 empty_admits_2276
  choose_band_2276 retained_cost_2276)
open Koala6974.Left2276OrderTable (order4Check order4Check_sound order12_18_50)
open Koala6974.Left2276Companion (compDebt2276 companion_sound_2276)
open Koala6974.Left2276GateSpecs (gateMatch gateQuote)
open P3_6_8 (shapeSum shapeSum_empty shapeSum_insert shapeSum_union shapeSum_mono
  inBox_trans inBox_shapeSum)
open scoped BigOperators Classical

def residual2276 (k : Band2276) (x : Shape) : Shape :=
  ⟨146 - (start2276 k).b - x.b, 61 - (start2276 k).j - x.j, 16 - (start2276 k).t - x.t⟩

def Quote2276 (k : Band2276) (x : Shape) (m fee : ℕ) : Prop :=
  nonGatePrice2276 x (start2276 k) primaryBox4 m ≤ fee ∨
  (∃ u : Rate, RateFits12 x u ∧ sharedPrice2276 x m u ≤ fee) ∨
  (∃ pid : ℕ, gateMatch pid x = true ∧ gateQuote pid x m ≤ fee) ∨
  (k.val = 0 ∧ 18 ≤ x.b ∧ 50 ≤ x.j ∧ physicalPriceGen x primaryBox12 129 ≤ fee)

def PointTable2276 : Prop :=
  ∀ (k : Band2276) (x : Shape),
    Valid x → x.j ≤ 2 * x.b + x.t → InBox ((start2276 k).plus x) (fullCap2276 16) →
    ∃ m fee, 0 < m ∧ order4Check k x.b x.j m = true ∧ Quote2276 k x m fee ∧
      (fee ≤ allowance2276 k ((start2276 k).t + x.t) x.b x.j x.t ∨
        ∃ d, compDebt2276 k (residual2276 k x) = some d ∧
          fee + d + reserve2276 k + lowerCap2276 ((start2276 k).t + x.t) ≤ budget2276)

private theorem bandHi_le_27_alloc :
    ∀ k : Band2276, k.val ≠ 0 → k.val ≠ 44 → Left2276Bands.bandHi k ≤ 27 := by
  decide

theorem total_2276 (table : PointTable2276) {n top lowCost : ℕ} (htop : top ≤ 16)
    (hlow : lowCost ≤ lowerCap2276 top)
    (a : Fin n → Shape) (hfits : Fits2276 top a)
    (hstrong : ∀ i, (a i).j ≤ 2 * (a i).b + (a i).t)
    (l4 l12 cost : Fin n → ℕ)
    (hlayers4 : LayerBudget4 a l4) (hlayers12 : LayerBudget12 a l12)
    (hphys4 : ∀ i m, 0 < m → m ≤ l4 i → ∀ k : Band2276,
      Admits2276 k (shapeSum a (Finset.univ.filter (fun j => l4 j = 0))) →
      cost i ≤ nonGatePrice2276 (a i) (start2276 k) primaryBox4 m)
    (hshared : ∀ i m u, 0 < m → m ≤ l4 i → RateFits12 (a i) u →
      cost i ≤ sharedPrice2276 (a i) m u)
    (hgate : ∀ i m pid, 0 < m → m ≤ l4 i → gateMatch pid (a i) = true →
      cost i ≤ gateQuote pid (a i) m)
    (hphys12 : ∀ i m, (0 < l4 i ∨ a i = ⟨28, 3, 1⟩) → 0 < m → m ≤ l12 i →
      cost i ≤ physicalPriceGen (a i) primaryBox12 m)
    (hfat : ∀ i, l4 i = 0 → (a i).b ≤ 27 → FatEligible (a i) → cost i ≤ fatPrice2276 (a i)) :
    lowCost + (∑ i, cost i) ≤ budget2276 := by
  let z := Finset.univ.filter (fun i => l4 i = 0)
  let pos := Finset.univ.filter (fun i => ¬ l4 i = 0)
  let r := shapeSum a z
  have ha (i : Fin n) : Valid (a i) := hfits.1 i
  have hz (i : Fin n) (hi : i ∈ z) : l4 i = 0 := (Finset.mem_filter.mp hi).2
  have hpos (i : Fin n) (hi : i ∈ pos) : 0 < l4 i :=
    Nat.pos_of_ne_zero (Finset.mem_filter.mp hi).2
  have hdisj {s : Finset (Fin n)} (hs : s ⊆ pos) : Disjoint z s :=
    Finset.disjoint_left.mpr fun i hi his => (Nat.ne_of_gt (hpos i (hs his))) (hz i hi)
  have account : ∃ k : Band2276, Admits2276 k r ∧ (∑ i ∈ z, cost i) ≤ reserve2276 k := by
    rcases no_cut_shape_2276 a l4 ha hstrong hlayers4 z hz with hempty | hret
    · have hr0 : r = zeroShape := by simp [r, hempty, shapeSum_empty]
      refine ⟨⟨0, by decide⟩, hr0.symm ▸ empty_admits_2276, ?_⟩
      rw [hempty, Finset.sum_empty]
      exact Nat.zero_le _
    · obtain ⟨k, hk⟩ := choose_band_2276 r hret
      refine ⟨k, hk, ?_⟩
      have hk0 : k.val ≠ 0 := by
        intro h0
        have hk0' : k = ⟨0, by decide⟩ := Fin.ext h0
        rw [hk0'] at hk
        unfold Admits2276 at hk
        simp only [↓reduceIte] at hk
        have hrt : r.t = 0 := by rw [hk]; rfl
        have hpos_t : 1 ≤ r.t := hret.1.1
        omega
      have hk' : Left2276Bands.bandLo k ≤ r.b ∧ r.b ≤ Left2276Bands.bandHi k ∧
          r.j = Left2276Bands.bandJ k ∧ r.t = Left2276Bands.bandT k := by
        unfold Admits2276 at hk; rwa [ite_eq_right hk0] at hk
      by_cases h44 : k.val = 44
      · have hk44 : k = ⟨44, by decide⟩ := Fin.ext h44
        subst hk44
        have hrb : r.b = 28 := by
          have h1 : 28 ≤ r.b := hk'.1
          have h2 : r.b ≤ 28 := hk'.2.1
          omega
        have hrj : r.j = 3 := hk'.2.2.1
        have hrt : r.t = 1 := hk'.2.2.2
        have hcard1 : z.card = 1 := by
          have h1 : z.card ≤ r.t := by
            have hc : z.card = ∑ _i ∈ z, 1 := by simp
            rw [hc]; exact Finset.sum_le_sum fun i _ => (ha i).1
          have hpos : 0 < z.card := by
            by_contra hz0
            have hemp : z = ∅ := Finset.card_eq_zero.mp (by omega)
            have : r.t = 0 := by simp [r, hemp, shapeSum_empty, zeroShape]
            omega
          omega
        obtain ⟨i, hzi⟩ := Finset.card_eq_one.mp hcard1
        have hai : a i = ⟨28, 3, 1⟩ := by
          have hs : r = a i := by simp only [r, hzi, shapeSum, Finset.sum_singleton]
          rw [hs] at hrb hrj hrt
          cases h : a i with | mk b j t => simp only [h] at hrb hrj hrt; subst hrb; subst hrj; subst hrt; rfl
        rw [hzi, Finset.sum_singleton]
        have hl12 : 6 ≤ l12 i := Koala6974.Left2276Orders.order12_28_3_1 hlayers12 (i := i) (by rw [hai]) (by rw [hai])
        have hc := hphys12 i 6 (Or.inr hai) (by decide) hl12
        rw [hai] at hc
        exact hc.trans (by rw [← Koala6974.Left2276Companion.physicalPriceGenF_eq]; decide +kernel)
      · have hrb27 : r.b ≤ 27 := hk'.2.1.trans (bandHi_le_27_alloc k hk0 h44)
        let cost' (i : Fin n) : ℕ := if l4 i = 0 ∧ (a i).b ≤ 27 then cost i else 0
        have heq_sum : (∑ i ∈ z, cost i) = ∑ i ∈ z, cost' i := by
          apply Finset.sum_congr rfl
          intro i hi
          have hbi : (a i).b ≤ 27 :=
            (Finset.single_le_sum (f := fun j => (a j).b) (fun _ _ => Nat.zero_le _) hi).trans hrb27
          simp [cost', hz i hi, hbi]
        rw [heq_sum]
        refine retained_cost_2276 ha hk (fun i hfe => ?_) (fun i h28 => ?_)
        · dsimp only [cost']
          split_ifs with hc
          · exact hfat i hc.1 hc.2 hfe
          · exact Nat.zero_le _
        · dsimp only [cost']
          rw [h28]
          simp only [show ¬ ((⟨28, 3, 1⟩ : Shape).b ≤ 27) by decide, and_false, ↓reduceIte]
          exact Nat.zero_le _
  obtain ⟨k, hk, hcost⟩ := account
  let q := start2276 k
  have hqr : InBox q r := admits_floor_2276 hk
  have hreserve : reserve2276 k ≤ factorCap2276 top := reserve_fits_2276 top htop k
  have hall : InBox (shapeSum a Finset.univ) (fullCap2276 top) := hfits.2
  have member_cap {s : Finset (Fin n)} (hs : s ⊆ pos) :
      InBox (q.plus (shapeSum a s)) (fullCap2276 top) := by
    have hb := shapeSum_mono a (Finset.subset_univ (z ∪ s))
    rw [shapeSum_union a (hdisj hs)] at hb
    have hle : InBox (q.plus (shapeSum a s)) (r.plus (shapeSum a s)) :=
      ⟨Nat.add_le_add_right hqr.1 _, Nat.add_le_add_right hqr.2.1 _, Nat.add_le_add_right hqr.2.2 _⟩
    exact inBox_trans hle (inBox_trans hb hall)
  have hfits_pos := member_cap (s := pos) (Finset.Subset.rfl)
  have hDen : 0 < pricingDenom2276 k := denom_pos_2276 k
  have hweights : (∑ i ∈ pos, pricingWeight2276 k (a i).b (a i).j (a i).t) ≤ pricingDenom2276 k :=
    pricingWeight2276_sum_le htop a hfits k pos (by
      have h1 := hfits_pos.2.1
      change Left2276Bands.bandJ k + (∑ i ∈ pos, (a i).j) ≤ 61 at h1
      omega)
  let C := factorCap2276 top - reserve2276 k
  let M := pricingDenom2276 k
  have hp : lowCost + (∑ i ∈ pos, cost i) + reserve2276 k ≤ budget2276 := by
    by_cases positive_fee : ∀ i ∈ pos, cost i ≤ allowance2276 k top (a i).b (a i).j (a i).t
    · have fees (i : Fin n) (hi : i ∈ pos) : M * cost i ≤ C * pricingWeight2276 k (a i).b (a i).j (a i).t := by
        have h := Nat.mul_le_mul_left M (positive_fee i hi)
        change M * cost i ≤ M * (C * pricingWeight2276 k (a i).b (a i).j (a i).t / M) at h
        calc _ ≤ M * (C * pricingWeight2276 k (a i).b (a i).j (a i).t / M) := h
          _ = (C * pricingWeight2276 k (a i).b (a i).j (a i).t / M) * M := Nat.mul_comm _ _
          _ ≤ _ := Nat.div_mul_le_self _ _
      have hweighted : M * (∑ i ∈ pos, cost i) ≤ M * C := by
        rw [Finset.mul_sum, mul_comm M C]
        refine (Finset.sum_le_sum fees).trans ?_
        rw [← Finset.mul_sum]
        exact Nat.mul_le_mul_left _ hweights
      have hc : (∑ i ∈ pos, cost i) ≤ C := Nat.le_of_mul_le_mul_left hweighted hDen
      have hb := lowerCap2276_le_budget top htop
      dsimp [C, factorCap2276] at hc hreserve
      omega
    · push Not at positive_fee
      obtain ⟨i, hi, hgt⟩ := positive_fee
      have hone : shapeSum a {i} = a i := by
        unfold shapeSum; simp only [Finset.sum_singleton]
      have hsingle : ({i} : Finset (Fin n)) ⊆ pos := Finset.singleton_subset_iff.mpr hi
      have hc := member_cap hsingle
      rw [hone] at hc
      have htop' : q.t + (a i).t ≤ top := hc.2.2
      have goal : InBox (q.plus (a i)) (fullCap2276 16) := ⟨hc.1, hc.2.1, hc.2.2.trans htop⟩
      obtain ⟨m, fee, hmp, hord, hfee, paid⟩ := table k (a i) (ha i) (hstrong i) goal
      have hnotin : i ∉ z := Finset.disjoint_right.mp (hdisj (Finset.Subset.rfl)) hi
      have hml : m ≤ l4 i := order4Check_sound hlayers4 hz hk hnotin (hpos i hi) hord
      have charge : cost i ≤ fee := by
        rcases hfee with hw | ⟨u, hu, hw⟩ | ⟨pid, hgm, hw⟩ | ⟨_, hb18, hj50, hw⟩
        · exact (hphys4 i m hmp hml k hk).trans hw
        · exact (hshared i m u hmp hml hu).trans hw
        · exact (hgate i m pid hmp hml hgm).trans hw
        · have hl12 : 129 ≤ l12 i := order12_18_50 hlayers12 hb18 hj50
          exact (hphys12 i 129 (Or.inl (hpos i hi)) (by decide) hl12).trans hw
      rcases paid with p | ⟨d, hbook, hpaid⟩
      · exact (not_lt_of_ge (charge.trans (p.trans (allowance_mono_2276 k htop' htop))) hgt).elim
      · let partners := pos.erase i
        have hpart_sub : partners ⊆ pos := Finset.erase_subset i pos
        have bounds (g : Shape → ℕ) :
            (∑ v ∈ partners, g (a v)) + g (a i) = ∑ v ∈ pos, g (a v) :=
          Finset.sum_erase_add pos (fun v => g (a v)) hi
        have eb := bounds Shape.b
        have ej := bounds Shape.j
        have et := bounds Shape.t
        have hB := hfits_pos.1
        have hJ := hfits_pos.2.1
        have hT := hfits_pos.2.2
        change q.b + (∑ v ∈ pos, (a v).b) ≤ 146 at hB
        change q.j + (∑ v ∈ pos, (a v).j) ≤ 61 at hJ
        change q.t + (∑ v ∈ pos, (a v).t) ≤ top at hT
        have hfit : InBox (shapeSum a partners) (residual2276 k (a i)) := by
          refine ⟨?_, ?_, ?_⟩
          · change (∑ v ∈ partners, (a v).b) ≤ 146 - q.b - (a i).b; omega
          · change (∑ v ∈ partners, (a v).j) ≤ 61 - q.j - (a i).j; omega
          · change (∑ v ∈ partners, (a v).t) ≤ 16 - q.t - (a i).t; omega
        have hcosts : (∑ v ∈ partners, cost v) ≤ d :=
          companion_sound_2276 hlayers4 hlayers12 k (hdisj hpart_sub) hz
            (fun v hv => hpos v (hpart_sub hv)) hk (residual2276 k (a i)) d hbook
            (fun v _ => ha v) (fun v _ => hstrong v) hfit
            (fun v _ m' hm' hl' => hphys4 v m' hm' hl' k hk)
            (fun v hv _ hx28 hl12 => by
              rw [← hx28]; exact hphys12 v 6 (Or.inl (hpos v (hpart_sub hv))) (by decide) hl12)
        have ec := Finset.sum_erase_add pos cost hi
        have hcap := factorCap_mono_2276 htop' htop
        have hb := lowerCap2276_le_budget top htop
        have hb' := lowerCap2276_le_budget (q.t + (a i).t) (htop'.trans htop)
        change (∑ v ∈ partners, cost v) + cost i = ∑ v ∈ pos, cost v at ec
        change fee + d + reserve2276 k + lowerCap2276 (q.t + (a i).t) ≤ budget2276 at hpaid
        dsimp [factorCap2276] at hcap
        omega
  have hpartition : (∑ i ∈ z, cost i) + (∑ i ∈ pos, cost i) = ∑ i, cost i :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  omega

end Koala6974.Left2276Alloc
