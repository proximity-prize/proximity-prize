import ProximityPrize.SubmissionLower.AxisBook0
import ProximityPrize.SubmissionLower.RevisedService
import ProximityPrize.SubmissionLower.AxisBook1
import ProximityPrize.SubmissionLower.AxisBook2
import ProximityPrize.SubmissionLower.AxisBook3
import ProximityPrize.SubmissionLower.AxisBook4
import ProximityPrize.SubmissionLower.RibbonCases
import ProximityPrize.SubmissionLower.RevisedPrincipal
import ProximityPrize.SubmissionLower.RevisedRetain
import ProximityPrize.SubmissionLower.RevisedInvoice
import ProximityPrize.SubmissionLower.RevisedToll
set_option linter.all false
set_option Elab.async false

section AgMerge_FareBook0
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Certificate.Corridor.Auction
set_option maxHeartbeats 50000000
set_option maxRecDepth 50000
theorem audited0 : Licensed forest0 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
end Iris71.Certificate.Corridor.Auction
end AgMerge_FareBook0

section AgMerge_FareBook1
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Certificate.Corridor.Auction
set_option maxHeartbeats 50000000
set_option maxRecDepth 50000
theorem audited1 : Licensed forest1 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
end Iris71.Certificate.Corridor.Auction
end AgMerge_FareBook1

section AgMerge_FareBook2
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Certificate.Corridor.Auction
set_option maxHeartbeats 50000000
set_option maxRecDepth 50000
theorem audited2 : Licensed forest2 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
end Iris71.Certificate.Corridor.Auction
end AgMerge_FareBook2

section AgMerge_FareBook3
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Certificate.Corridor.Auction
set_option maxHeartbeats 50000000
set_option maxRecDepth 50000
theorem audited3 : Licensed forest3 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
end Iris71.Certificate.Corridor.Auction
end AgMerge_FareBook3

section AgMerge_FareBook4
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Certificate.Corridor.Auction
set_option maxHeartbeats 50000000
set_option maxRecDepth 50000
theorem audited4 : Licensed forest4 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
end Iris71.Certificate.Corridor.Auction
end AgMerge_FareBook4

section AgMerge_Fare7112
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Certificate.Corridor.Auction
set_option maxHeartbeats 45000000
set_option maxRecDepth 45000

def Surveyed (p : QuotePanel) := p.well = true ∧ Licensed p.sheet.book ∧ p.indexed = true

theorem consSurvey {k : ℕ} {l : List Bin} {i : Bin}
    (h : Surveyed (venue k i)) (ht : ∀ j ∈ l, Surveyed (venue k j)) :
    ∀ j ∈ i::l, Surveyed (venue k j) := by
  intro j hj
  rcases List.mem_cons.mp hj with rfl|h'
  · exact h
  exact ht j h'
theorem atPanel0 : Surveyed panel0 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel1 : Surveyed panel1 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel2 : Surveyed panel2 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel3 : Surveyed panel3 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel4 : Surveyed panel4 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel5 : Surveyed panel5 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel6 : Surveyed panel6 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel7 : Surveyed panel7 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel8 : Surveyed panel8 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel9 : Surveyed panel9 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel10 : Surveyed panel10 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel11 : Surveyed panel11 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel12 : Surveyed panel12 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel13 : Surveyed panel13 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel14 : Surveyed panel14 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel15 : Surveyed panel15 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel16 : Surveyed panel16 := ⟨by decide +kernel,audited1,by decide +kernel⟩
theorem atPanel17 : Surveyed panel17 := ⟨by decide +kernel,audited1,by decide +kernel⟩
theorem atPanel18 : Surveyed panel18 := ⟨by decide +kernel,audited1,by decide +kernel⟩
theorem atPanel19 : Surveyed panel19 := ⟨by decide +kernel,audited2,by decide +kernel⟩
theorem atPanel20 : Surveyed panel20 := ⟨by decide +kernel,audited2,by decide +kernel⟩
theorem atPanel21 : Surveyed panel21 := ⟨by decide +kernel,audited2,by decide +kernel⟩
theorem atPanel22 : Surveyed panel22 := ⟨by decide +kernel,audited3,by decide +kernel⟩
theorem atPanel23 : Surveyed panel23 := ⟨by decide +kernel,audited3,by decide +kernel⟩
theorem atPanel24 : Surveyed panel24 := ⟨by decide +kernel,audited3,by decide +kernel⟩
theorem atPanel25 : Surveyed panel25 := ⟨by decide +kernel,audited4,by decide +kernel⟩
theorem atPanel26 : Surveyed panel26 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel27 : Surveyed panel27 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel28 : Surveyed panel28 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel29 : Surveyed panel29 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel30 : Surveyed panel30 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel31 : Surveyed panel31 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel32 : Surveyed panel32 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel33 : Surveyed panel33 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel34 : Surveyed panel34 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel35 : Surveyed panel35 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel36 : Surveyed panel36 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel37 : Surveyed panel37 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel38 : Surveyed panel38 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel39 : Surveyed panel39 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel40 : Surveyed panel40 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel41 : Surveyed panel41 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel42 : Surveyed panel42 := ⟨by decide +kernel,audited1,by decide +kernel⟩
theorem atPanel43 : Surveyed panel43 := ⟨by decide +kernel,audited1,by decide +kernel⟩
theorem atPanel44 : Surveyed panel44 := ⟨by decide +kernel,audited1,by decide +kernel⟩
theorem atPanel45 : Surveyed panel45 := ⟨by decide +kernel,audited2,by decide +kernel⟩
theorem atPanel46 : Surveyed panel46 := ⟨by decide +kernel,audited2,by decide +kernel⟩
theorem atPanel47 : Surveyed panel47 := ⟨by decide +kernel,audited2,by decide +kernel⟩
theorem atPanel48 : Surveyed panel48 := ⟨by decide +kernel,audited3,by decide +kernel⟩
theorem atPanel49 : Surveyed panel49 := ⟨by decide +kernel,audited3,by decide +kernel⟩
theorem atPanel50 : Surveyed panel50 := ⟨by decide +kernel,audited3,by decide +kernel⟩
theorem atPanel51 : Surveyed panel51 := ⟨by decide +kernel,audited4,by decide +kernel⟩
theorem atPanel52 : Surveyed panel52 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel53 : Surveyed panel53 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel54 : Surveyed panel54 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel55 : Surveyed panel55 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel56 : Surveyed panel56 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel57 : Surveyed panel57 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel58 : Surveyed panel58 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel59 : Surveyed panel59 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel60 : Surveyed panel60 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel61 : Surveyed panel61 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel62 : Surveyed panel62 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel63 : Surveyed panel63 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel64 : Surveyed panel64 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel65 : Surveyed panel65 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel66 : Surveyed panel66 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel67 : Surveyed panel67 := ⟨by decide +kernel,audited1,by decide +kernel⟩
theorem atPanel68 : Surveyed panel68 := ⟨by decide +kernel,audited1,by decide +kernel⟩
theorem atPanel69 : Surveyed panel69 := ⟨by decide +kernel,audited1,by decide +kernel⟩
theorem atPanel70 : Surveyed panel70 := ⟨by decide +kernel,audited1,by decide +kernel⟩
theorem atPanel71 : Surveyed panel71 := ⟨by decide +kernel,audited2,by decide +kernel⟩
theorem atPanel72 : Surveyed panel72 := ⟨by decide +kernel,audited2,by decide +kernel⟩
theorem atPanel73 : Surveyed panel73 := ⟨by decide +kernel,audited3,by decide +kernel⟩
theorem atPanel74 : Surveyed panel74 := ⟨by decide +kernel,audited3,by decide +kernel⟩
theorem atPanel75 : Surveyed panel75 := ⟨by decide +kernel,audited3,by decide +kernel⟩
theorem atPanel76 : Surveyed panel76 := ⟨by decide +kernel,audited3,by decide +kernel⟩
theorem atPanel77 : Surveyed panel77 := ⟨by decide +kernel,audited4,by decide +kernel⟩
theorem atPanel78 : Surveyed panel78 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel79 : Surveyed panel79 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel80 : Surveyed panel80 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel81 : Surveyed panel81 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel82 : Surveyed panel82 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel83 : Surveyed panel83 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel84 : Surveyed panel84 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel85 : Surveyed panel85 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel86 : Surveyed panel86 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel87 : Surveyed panel87 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel88 : Surveyed panel88 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel89 : Surveyed panel89 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel90 : Surveyed panel90 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel91 : Surveyed panel91 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel92 : Surveyed panel92 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel93 : Surveyed panel93 := ⟨by decide +kernel,audited1,by decide +kernel⟩
theorem atPanel94 : Surveyed panel94 := ⟨by decide +kernel,audited1,by decide +kernel⟩
theorem atPanel95 : Surveyed panel95 := ⟨by decide +kernel,audited1,by decide +kernel⟩
theorem atPanel96 : Surveyed panel96 := ⟨by decide +kernel,audited2,by decide +kernel⟩
theorem atPanel97 : Surveyed panel97 := ⟨by decide +kernel,audited2,by decide +kernel⟩
theorem atPanel98 : Surveyed panel98 := ⟨by decide +kernel,audited2,by decide +kernel⟩
theorem atPanel99 : Surveyed panel99 := ⟨by decide +kernel,audited3,by decide +kernel⟩
theorem atPanel100 : Surveyed panel100 := ⟨by decide +kernel,audited3,by decide +kernel⟩
theorem atPanel101 : Surveyed panel101 := ⟨by decide +kernel,audited3,by decide +kernel⟩
theorem atPanel102 : Surveyed panel102 := ⟨by decide +kernel,audited4,by decide +kernel⟩
theorem atPanel103 : Surveyed panel103 := ⟨by decide +kernel,audited4,by decide +kernel⟩
theorem survey0 : ∀ i ∈ Settlement.lane 0, Surveyed (venue 0 i) :=
  consSurvey atPanel0 <|
  consSurvey atPanel26 <|
  consSurvey atPanel52 <|
  consSurvey atPanel78 <|
  consSurvey atPanel1 <|
  consSurvey atPanel27 <|
  consSurvey atPanel53 <|
  consSurvey atPanel79 <|
  consSurvey atPanel2 <|
  consSurvey atPanel28 <|
  consSurvey atPanel54 <|
  consSurvey atPanel80 <|
  consSurvey atPanel3 <|
  consSurvey atPanel29 <|
  consSurvey atPanel55 <|
  consSurvey atPanel81 <|
  consSurvey atPanel4 <|
  consSurvey atPanel30 <|
  consSurvey atPanel56 <|
  consSurvey atPanel82 <|
  consSurvey atPanel5 <|
  consSurvey atPanel31 <|
  consSurvey atPanel57 <|
  consSurvey atPanel83 <|
  consSurvey atPanel6 <|
  consSurvey atPanel32 <|
  consSurvey atPanel58 <|
  consSurvey atPanel84 <|
  consSurvey atPanel7 <|
  consSurvey atPanel33 <|
  consSurvey atPanel59 <|
  consSurvey atPanel85 <|
  consSurvey atPanel8 <|
  consSurvey atPanel34 <|
  consSurvey atPanel60 <|
  consSurvey atPanel86 <|
  consSurvey atPanel9 <|
  consSurvey atPanel35 <|
  consSurvey atPanel61 <|
  consSurvey atPanel87 <|
  consSurvey atPanel10 <|
  consSurvey atPanel36 <|
  consSurvey atPanel62 <|
  consSurvey atPanel88 <|
  consSurvey atPanel11 <|
  consSurvey atPanel37 <|
  consSurvey atPanel63 <|
  consSurvey atPanel89 <|
  consSurvey atPanel12 <|
  consSurvey atPanel38 <|
  consSurvey atPanel64 <|
  consSurvey atPanel90 <|
  consSurvey atPanel13 <|
  consSurvey atPanel39 <|
  consSurvey atPanel65 <|
  consSurvey atPanel91 <|
  consSurvey atPanel14 <|
  consSurvey atPanel40 <|
  consSurvey atPanel66 <|
  consSurvey atPanel92 <|
  consSurvey atPanel15 <|
  consSurvey atPanel41 <|
  (by simp)
theorem survey1 : ∀ i ∈ Settlement.lane 1, Surveyed (venue 1 i) :=
  consSurvey atPanel67 <|
  consSurvey atPanel93 <|
  consSurvey atPanel16 <|
  consSurvey atPanel42 <|
  consSurvey atPanel68 <|
  consSurvey atPanel94 <|
  consSurvey atPanel17 <|
  consSurvey atPanel43 <|
  consSurvey atPanel69 <|
  consSurvey atPanel95 <|
  consSurvey atPanel18 <|
  consSurvey atPanel44 <|
  consSurvey atPanel70 <|
  (by simp)
theorem survey2 : ∀ i ∈ Settlement.lane 2, Surveyed (venue 2 i) :=
  consSurvey atPanel96 <|
  consSurvey atPanel19 <|
  consSurvey atPanel45 <|
  consSurvey atPanel71 <|
  consSurvey atPanel97 <|
  consSurvey atPanel20 <|
  consSurvey atPanel46 <|
  consSurvey atPanel72 <|
  consSurvey atPanel98 <|
  consSurvey atPanel21 <|
  consSurvey atPanel47 <|
  (by simp)
theorem survey3 : ∀ i ∈ Settlement.lane 3, Surveyed (venue 3 i) :=
  consSurvey atPanel73 <|
  consSurvey atPanel99 <|
  consSurvey atPanel22 <|
  consSurvey atPanel48 <|
  consSurvey atPanel74 <|
  consSurvey atPanel100 <|
  consSurvey atPanel23 <|
  consSurvey atPanel49 <|
  consSurvey atPanel75 <|
  consSurvey atPanel101 <|
  consSurvey atPanel24 <|
  consSurvey atPanel50 <|
  consSurvey atPanel76 <|
  (by simp)
theorem survey4 : ∀ i ∈ Settlement.lane 4, Surveyed (venue 4 i) :=
  consSurvey atPanel102 <|
  consSurvey atPanel25 <|
  consSurvey atPanel51 <|
  consSurvey atPanel77 <|
  consSurvey atPanel103 <|
  (by simp)

theorem Item.atVenue {i : Bin} {k : ℕ} {e : Dual.Entry}
    (hk : k ≤ 4) (hi : i ∈ Settlement.lane k) (o : Observed (venue k i) e)
    (a : Item (venue k i) e) : (venue k i).Assessed e := by
  have h : Surveyed (venue k i) := by
    interval_cases k
    · exact survey0 i hi
    · exact survey1 i hi
    · exact survey2 i hi
    · exact survey3 i hi
    exact survey4 i hi
  exact a.assessed o h.1 h.2.1 h.2.2
end Iris71.Certificate.Corridor.Auction
end AgMerge_Fare7112

section AgMerge_RevisedCredit
set_option autoImplicit false
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
open Finset Settlement Iris71.Dual
open scoped Classical
variable {ι : Type} {I : Finset ι} {r : ι → Dual.Entry} {s : Scheme}

def spare (k : ℕ) := (lane k).all fun i => decide (100000000 ≤ (fees k i).main)
theorem spare_value {k : ℕ} (hk : k ≤ 4) {i : Bin} (hi : i ∈ lane k) : 1 ≤ value (fees k i).main := by
  have h : spare k = true := by interval_cases k <;> decide +kernel
  have hv : 100000000 ≤ (fees k i).main := of_decide_eq_true (List.all_eq_true.mp h i hi)
  exact (show (1:ℚ) ≤ value 100000000 by norm_num [value,rat]).trans (Dual.val_le.mpr hv)

theorem combined {upper : ℕ} {x : ℚ} {y : ℕ} (hc : s.Covers I r)
    (h₀ : 1 ≤ value s.main) (hx : 0 ≤ x)
    (hq : (∑ i ∈ I, (r i).Q)+x ≤ rat 200 upper)
    (hl : (∑ i ∈ I, (s.lots.map (fun a => a.collect (r i))).sum) ≤ budget y) :
    (∑ i ∈ I, (r i).N) + x ≤ budget (s.main * upper * 500000 + y) := by
  have hu := sum_le_sum hc.2
  unfold Scheme.charge at hu
  rw [sum_add_distrib,←mul_sum] at hu
  have hh := mul_le_mul_of_nonneg_left hq (show 0 ≤ value s.main from Dual.val_nn s.main)
  have he := mul_le_mul_of_nonneg_right h₀ hx
  have hy : value s.main * rat 200 upper + budget y = budget (s.main * upper * 500000 + y) := by
    unfold budget value rat;push_cast;ring
  rw [←hy]
  linarith only [hu,hh,he,hl]

theorem weighted {k M e : ℕ} {i j : Bin} {card : ℕ} {x : ℚ}
    (hk : k ≤ 4) (hi : i ∈ lane k) (hj : j ∈ lane k) (hadj : i=j ∨ i.hi=j.lo)
    (hs : (mkFrame M e i j).safe (price k i)) (ok : testWindow k M e = true)
    (hc : (fees k i).Covers I r)
    (hx : 0 ≤ x) (hq : (∑ a ∈ I, (r a).Q)+x ≤ rat 200 i.hi)
    (loss : (card:ℚ)/scale ≤ (∑ a ∈ I, (r a).N) + x + (mkFrame M e i j).bill ∨
      ((card:ℚ)/scale ≤ (∑ a ∈ I, (r a).N) + x + wide (mkFrame M e i j)) ∧
      (∀ b ∈ (fees k i).lots, b.Trim (group k i) I r)) :
    card < 250590000000000000 := by
  have hv := verified k hk i hi
  simp only [Scheme.valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hv
  have hu (y : ℕ) := combined (y:=y) hc (spare_value hk hi) hx hq
  apply (Nat.cast_lt (α:=ℚ)).mp
  push_cast
  rcases loss with he|⟨he,ht⟩
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,hb⟩ := hs
    have hr : (∑ a ∈ I, (r a).N) + x ≤ budget (price k i) := by
      rw [← hv.1]
      exact hu _ (Scheme.total_lots hc.1 hv.2)
    unfold budget at hr
    unfold Settlement.scale at he
    linarith only [hr,hb,he]
  have hw := adjust_of_test ok hi hj hadj
  have hr : (∑ a ∈ I, (r a).N) + x ≤ budget ((fees k i).thin (group k i) i.hi) :=
    hu _ (lots_trim hc.1 hv.2 ht)
  unfold adjust at hw
  unfold Settlement.scale at he
  linarith only [hr,he,hw]
end Iris71.Certificate.Corridor.Auction
end
end
end AgMerge_RevisedCredit

section AgMerge_RevisedStore
set_option autoImplicit false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Atlas71.Last
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable {N : Net Ω (Fin 5)} {G C M d b₁ : ℕ} {E z b t : ℚ} {rows : Layers (value M)}
variable {g : Decoders} {w₀ : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R} {P : Ideal R}
variable {r : I → K} {B₁ V₁ : Polynomial K} {a : ℕ} {F : R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R

variable {τ : ℚ} {z₀ : K} {J : Ideal R}
open Auction
variable {i j : Bin} {k f : ℕ} {L : Layers (value M)}
theorem quoted_at (hk : k ≤ 4) (hi : i ∈ Settlement.lane k) : Quoted k i := by
  interval_cases k
  · exact Auction.approved0 i hi
  · exact Auction.approved1 i hi
  · exact Auction.approved2 i hi
  · exact Auction.approved3 i hi
  · exact Auction.approved4 i hi

theorem Regular.quotes (q : Regular N C i j g w₀ Γ Δ cut)
    (s : Selection N G C E L f (Settlement.lane k) i j)
    (pick : Ideal R → Dual.Family)
    (p : QuotePanel) (hv : Verified p) (hi : p.sheet.law.hi = i.hi)
    (hf : p.sheet.rate = fees k i)
    (hs : ∀ P ∈ sponsors N C i Δ cut, p.Classified (registerRow N C i E Δ cut pick P)) :
    ∀ P ∈ sponsors N C i Δ cut, ∃ x : Quote,
      x.Applies (registerRow N C i E Δ cut pick P) ∧ 10000000000000000 ≤ x.score (fees k i) := by
  let row := registerRow N C i E Δ cut pick
  have positive (P) (hp : P ∈ sponsors N C i Δ cut) : 0 ≤ (row P).Q := by
    obtain ⟨x,hx,_⟩ := hv.covered (hs P hp)
    exact le_trans (mul_nonneg (Dual.val_nn _) hx.nonneg) hx.child
  intro P hp
  obtain ⟨x,hx,hc⟩ := hv.covered (hs P hp)
  unfold Auction.Sheet.earned at hc
  rw [hi,hf] at hc
  refine ⟨x.quote i.hi,hx.applies ?_,of_decide_eq_true hc⟩
  have hh : (row P).Q ≤ ∑ a ∈ sponsors N C i Δ cut, (row a).Q := single_le_sum positive hp
  exact hh.trans ((q.credit_total _ pick).le.trans (max_lt_iff.mp (q.children.both s)).1.le)
end Iris71.Certificate.Corridor.Section
end
end
end AgMerge_RevisedStore

section AgMerge_RevisedPick
set_option autoImplicit false
section
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Auction Settlement
open scoped Classical
variable {N : Net Ω (Fin 5)} {C G M k f e h : ℕ} {L : Layers (value M)}
variable {g : Decoders} {w : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {i j : Bin} {A : Ideal R} {E : ℚ}

/-- A projection can only be used if the residual count pays the required rate. -/
def assign (D : Certificate.Interval.Terms E) (P : Ideal R) (r : Dual.Entry) : Dual.Family :=
  if P = ⊥ then .base
  else if firstProjection.lens.Screen D.h P ∧ D.h.f*r.H ≤ r.N then
    if baseProjection.Screen D.g P ∧ D.g.f*r.G ≤ r.N then .full else .front
  else .base

theorem assign_ok (D : Certificate.Interval.Terms E) (P : Ideal R) (r : Dual.Entry) :
    let z := {r with family := assign D P r}
    (z.g ≠ 0 → baseProjection.Screen D.g P ∧ D.g.f*z.g ≤ z.N) ∧
    (z.h ≠ 0 → firstProjection.lens.Screen D.h P ∧ D.h.f*z.h ≤ z.N) := by
  dsimp only [Dual.Entry.g,Dual.Entry.h,assign]
  split_ifs <;> simp_all [Dual.Family.useG,Dual.Family.useH]

def choose (N : Net Ω (Fin 5)) (C : ℕ) (i : Bin) (D : Certificate.Interval.Terms E)
    (Δ : Finset K) (cut : K → Ideal R) (P : Ideal R) : Dual.Family :=
  assign D P (registerRow N C i E Δ cut (fun _ => .base) P)

def postedRow (N : Net Ω (Fin 5)) (C : ℕ) (i : Bin) (D : Certificate.Interval.Terms E)
    (Δ : Finset K) (cut : K → Ideal R) :=
  registerRow N C i E Δ cut (choose N C i D Δ cut)

theorem postings_active (N : Net Ω (Fin 5)) (C : ℕ) (i : Bin) (D : Certificate.Interval.Terms E)
    (Δ : Finset K) (cut : K → Ideal R) :
    ActiveDirections D (sponsors N C i Δ cut) (postedRow N C i D Δ cut) := by
  have hr (P : Ideal R) : postedRow N C i D Δ cut P =
      let z := registerRow N C i E Δ cut (fun _ => .base) P
      {z with family := assign D P z} := by
    by_cases hp : P = ⊥
    · simp only [postedRow,registerRow,assign,ite_eq_left hp]
    simp only [postedRow,choose,registerRow,ite_eq_right hp]
  constructor
  · intro P _
    rw [hr]
    exact (assign_ok D P _).1
  · intro P _
    rw [hr]
    exact (assign_ok D P _).2
end Iris71.Certificate.Corridor.Section
end
end
end AgMerge_RevisedPick

section AgMerge_RevisedSpot
set_option autoImplicit false
section
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Auction Settlement
open scoped Classical
variable {N : Net Ω (Fin 5)} {C G M k f e h : ℕ} {L : Layers (value M)}
variable {g : Decoders} {w : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {i j : Bin} {A : Ideal R} {E : ℚ}

open Iris71.Dual
variable {b : QuotePanel} {r : Entry} {D : Certificate.Interval.Terms E} {P : Ideal R}

structure Witness (b : QuotePanel) (r : Entry) : Prop where
  plain : b.sheet.law.Paid r (fun _ => 0)
  early : r.Q < val b.free.q*r.N → r.t < val b.stop →
    val b.sheet.law.tax.s * r.Q ≤ r.H ∧ Item b r ∧
    ∀ j ≤ b.sheet.n, r.t ≤ val (b.sheet.tick j) →
      let z := b.sheet.row j
      r.sG ≤ val z.G ∧ r.sH ≤ val z.H ∧ r.sJ ≤ val z.H ∧ r.g ≤ val z.g ∧
      r.h ≤ val z.h ∧ r.H ≤ val z.C ∧ r.J ≤ val z.C

theorem Witness.apply (ok : b.well = true) (hl : Auction.Licensed b.sheet.book)
    (ha : b.indexed = true) (hs : val 215000 ≤ r.t) (ht : r.t ≤ val b.stop)
    (hn : 0 ≤ r.N) (hc : r.N ≤ 251) (hq : 0 ≤ r.Q) (hm : r.Q ≤ rat 200 b.sheet.law.hi)
    (hg : 0 ≤ r.G) (h₁ : r.G/2 ≤ r.H) (h₂ : r.G/2 ≤ r.J)
    (w : 0 < r.N → Witness b r) : b.Assessed r := by
  have hH : 0 ≤ r.H := ((div_nonneg hg (by norm_num : (0:ℚ) ≤ 2))).trans h₁
  have hJ : 0 ≤ r.J := (div_nonneg hg (by norm_num)).trans h₂
  have free : val b.free.q*r.N ≤ r.Q → b.Assessed r := by
    intro h
    have hg' : 0 ≤ r.g := by unfold Entry.g;split <;> first | exact hg | exact le_rfl
    have hh' : 0 ≤ r.h := by unfold Entry.h;split <;> first | exact hH | exact le_rfl
    exact Or.inl ⟨hn,hc,ht,h,hg',hh',hH,hJ⟩
  rcases hn.eq_or_lt with u|u
  · exact free (by rw [← u,mul_zero];exact hq)
  rcases le_or_gt (val b.free.q*r.N) r.Q with z|z
  · exact free z
  have a := w u
  rcases ht.eq_or_lt with h|h
  · let z : Span := ⟨b.stop,b.stop,0,0,0,0,0⟩
    obtain ⟨_,_,hu,hc'⟩ := QuotePanel.setup ok
    have hv := a.plain.local (w:=z) (q:=0) hc' hn hq h.ge (fun _ => val_zero.le)
    rw [show z.r=b.stop-215000 from if_neg (not_le.mpr hu)] at hv
    apply free
    simp only [QuotePanel.free]
    exact hv
  obtain ⟨h₀,hp,hr⟩ := a.early z h
  exact hp.assessed ⟨hs,ht,hn,hc,hq,hm,h₀,hg,hH,hJ,h₁,h₂,a.plain,hr⟩ ok hl ha

theorem second_half (A : Ideal R) (axis : Bool) (he : 0 < E) (hp : Parent A axis) :
    (multiplier axis E * degreeG A) / 2 ≤ secondProjection.actual E axis A := by
  change multiplier axis E * degreeG A / 2 ≤
    multiplier axis E * (degreeG A / 2 + secondProjection.I A / (4*secondProjection.β))
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (mult_pos he _).le
  have hi : 0 ≤ secondProjection.I A := div_nonneg
    (mixed_nonneg ((repeat_pair jet_good secondProjection.gu).cons jet_good) hp.size.le) (by norm_num)
  exact le_add_of_nonneg_right (div_nonneg hi (mul_pos (by norm_num) secondProjection.β_pos).le)

theorem Regular.spot (q : Regular N C i j g w Γ Δ cut)
    (s : Selection N G C E L f (lane k) i j)
    (hn : 250590000000000000 = Γ.card) (hb : b.stop = i.stop)
    (hi : b.sheet.law.hi = i.hi) (ok : b.well = true) (hl : Auction.Licensed b.sheet.book)
    (ha : b.indexed = true) (hp : P ∈ sponsors N C i Δ cut)
    (hw : 0 < (postedRow N C i D Δ cut P).N → Witness b (postedRow N C i D Δ cut P)) :
    b.Assessed (postedRow N C i D Δ cut P) := by
  let pick := choose N C i D Δ cut
  let row := postedRow N C i D Δ cut
  have he := s.survey.scale.large
  have reg := q.register E pick s.located.gap
  have hq (A : Ideal R) (_ : A ∈ sponsors N C i Δ cut) : 0 ≤ (row A).Q := by
    apply sum_nonneg
    intro a ha
    have ha' : a ∈ q.children.nodes := (mem_filter.mp ha).1
    exact firstProjection.pay_nn he (rat_nonneg _ _) (q.children.nonneg a ha') (q.children.valid a ha')
  have degree : 0 ≤ (row P).G ∧ (row P).G/2 ≤ (row P).H ∧ (row P).G/2 ≤ (row P).J := by
    by_cases h : P = ⊥
    · simp [row,postedRow,registerRow,h]
    have u := reg.parent P hp h
    simp only [row,postedRow,registerRow,ite_eq_right h]
    exact ⟨mul_nonneg (mult_pos he _).le (degreeG_nn u),first_half P _ he u,second_half P _ he u⟩
  refine Witness.apply ok hl ha (reg.time P hp) ?_ (reg.samples P hp) ?_ (hq P hp) ?_
    degree.1 degree.2.1 degree.2.2 hw
  · rw [hb]; exact reg.stop P hp
  · refine (netSamples_le _ _).trans ?_
    have hc : (fiber Δ (home N C i cut) P).card ≤ 250590000000000000 :=
      (card_le_card (show fiber Δ (home N C i cut) P ⊆ Γ from
        fun z hz => q.sub (fiber_mem.mp hz).1)).trans_eq hn.symm
    have hc' := (Nat.cast_le (α:=ℚ)).mpr hc
    exact (div_le_div_of_nonneg_right hc' Frame.scale_pos.le).trans (by norm_num [Settlement.scale])
  rw [hi]
  exact (single_le_sum hq hp).trans ((q.credit_total E pick).le.trans (max_lt_iff.mp (q.children.both s)).1.le)
end Iris71.Certificate.Corridor.Section
end
end
end AgMerge_RevisedSpot

section AgMerge_RevisedClosing
set_option autoImplicit false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Atlas71.Last
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable {N : Net Ω (Fin 5)} {G C M d b₁ : ℕ} {E z b t : ℚ} {rows : Layers (value M)}
variable {g : Decoders} {w₀ : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R} {P : Ideal R}
variable {r : I → K} {B₁ V₁ : Polynomial K} {a : ℕ} {F : R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R

variable {τ : ℚ} {z₀ : K} {J : Ideal R}
open Settlement Auction
variable {i j : Bin} {h e f k : ℕ} {L : Layers (value M)}

def remain (N : Net Ω (Fin 5)) (C : ℕ) (i : Bin) (Γ : Finset K) (cut : K → Ideal R) (count : ℚ) : Prop :=
  ((keepOnly N C i Γ cut).card:ℚ) ≤ count*scale + (jobs N C i Γ cut + 945/1000*scale)

theorem Assignment.balance (sel : Assignment N C (gateTime j) g w₀ Γ cut)
    (s : Selection N G C ((e:ℚ)/1000) L f (lane k) i j)
    (hs : (mkFrame M e i j).safe (price k i)) (ok : check k M e = true)
    (u : Ruling.Tuned.Agreement g w₀ Γ h) (hh : Span72 h) (hn : 250590000000000000 = Γ.card)
    {count : ℚ} (short : remain N C i Γ cut count) :
    (Γ.card:ℚ)/scale ≤ count + spill Γ cut (e/1000) + (mkFrame M e i j).bill ∨
      (TagShadow N C (gateTime j) (304/100) ∧
        (Γ.card:ℚ)/scale ≤ count + spill Γ cut (e/1000) + Auction.wide (mkFrame M e i j)) := by
  let d := mkFrame M e i j
  have h₁ := sel.lines s.survey hs u hh
  have h₂ := sel.surfaces s hs ok u hh hn
  have summary (r : ℚ) (hr : d.trim ≤ r) (ht : TagShadow N C (gateTime j) (304/100) → ceilingFee d ≤ r) :
      (Γ.card:ℚ)/scale ≤ count + spill Γ cut (e/1000) + (d.bill - d.trim + r) := by
    have charge := cost_bound s hs ok sel u hh hn r hr ht
    have cover := sel.cover i
    change _ ≤ paid d+r at charge
    rw [div_le_iff₀ Frame.scale_pos] at charge ⊢
    rw [add_mul,add_mul]
    unfold remain at short
    unfold paid at charge
    unfold Frame.bill
    change _ ≤ (spill Γ cut (e/1000) + d.irregular)*scale at h₂
    linarith only [charge,short,cover,h₁,h₂]
  by_cases h₀ : TagShadow N C (gateTime j) (304/100)
  · exact Or.inr ⟨h₀,summary _ (le_max_left _ _) (fun _ => le_rfl)⟩
  have hl := summary d.trim le_rfl (fun ht => (h₀ ht).elim)
  rw [sub_add_cancel] at hl
  exact Or.inl hl

structure Report (N : Net Ω (Fin 5)) (C e k : ℕ) (i j : Bin) (Γ : Finset K) (cut : K → Ideal R) where
  kept : Finset K
  sub : kept ⊆ keepOnly N C i Γ cut
  pick : Ideal R → Dual.Family
  debit : remain N C i Γ cut (∑ P ∈ sponsors N C i kept cut, (registerRow N C i (e/1000) kept cut pick P).N)
  grid : ∀ a ∈ (fees k i).lots, GridBound (sponsors N C i kept cut) (registerRow N C i (e/1000) kept cut pick) a
  quotes : ∀ P ∈ sponsors N C i kept cut, ∃ x : Quote,
    x.Applies (registerRow N C i (e/1000) kept cut pick P) ∧ 10000000000000000 ≤ x.score (fees k i)
  trim : TagShadow N C (gateTime j) (304/100) → ∀ a ∈ (fees k i).lots,
    a.Trim (group k i) (sponsors N C i kept cut) (registerRow N C i (e/1000) kept cut pick)

theorem Report.bound (r : Report N C e k i j Γ cut) (sel : Assignment N C (gateTime j) g w₀ Γ cut)
    (s : Selection N G C ((e:ℚ)/1000) L f (lane k) i j)
    (hs : (mkFrame M e i j).safe (price k i)) (ok : check k M e = true)
    (hk : k ≤ 4) (hw : testWindow k M e = true)
    (u : Ruling.Tuned.Agreement g w₀ Γ h) (hh : Span72 h) (hn : 250590000000000000 = Γ.card) : False := by
  have ht : median < value i.stop := lt_of_eq_of_lt
    (show median=mid by norm_num [median,mid,value,rat]) hs.2.2.1
  have keep := sel.keep ht
  have reg : Regular N C i j g w₀ Γ r.kept cut :=
    ⟨sel,ht,r.sub.trans keep.sub,fun z hz => keep.ok z (r.sub hz)⟩
  have hv := verified k hk i s.located.row
  have cover : (fees k i).Covers (sponsors N C i r.kept cut) (registerRow N C i (e/1000) r.kept cut r.pick) := by
    constructor
    · intro b hb
      obtain ⟨n,w,ℓ,lo,hi,hg,hm,hc⟩ := r.grid b hb
      exact Lot.of_grid hg hm hc
    intro b hb
    obtain ⟨x,hx,hc⟩ := r.quotes b hb
    exact Quote.charge hx hv hc
  obtain ⟨hx,hq⟩ := reg.net_credit s
  rw [←reg.credit_total _ r.pick] at hq
  apply hn.le.not_gt
  apply weighted hk s.located.row s.located.chosen s.located.adjacent hs hw cover hx hq.le
  rcases sel.balance s hs ok u hh hn r.debit with h|⟨tag,h⟩
  · exact Or.inl h
  exact Or.inr ⟨h,r.trim tag⟩
end Iris71.Certificate.Corridor.Section
end
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Iris71 Iris71.Geo Iris71.Geo.Radial.Quintic
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Auction
open Iris71.Certificate.Corridor.Section
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical

variable {g f : Decoders} {w : K} {t : Finset K} {r : I → K}
variable {B V : Polynomial K} {a h m : ℕ}

def Reported72 : Prop :=
  ∀ {g w t h m N rows i j}, Scene g w t h m N rows i j →
    ∀ cut, Assignment N ((panel h m).cost h*1000) (gateTime j) g w t cut →
    Nonempty (Report N ((panel h m).cost h*1000) (panel h m).slope (band h m) i j t cut)

theorem exclude_reported (hcol : Reported72) (c : Chord r g t B V f a w)
    (hn : 250590000000000000 = t.card)
    (agree : ∀ z ∈ t, 178353 ≤ (marks r (g z)).card)
    (lo : a + 970 ≤ B.natDegree) (hi : B.natDegree ≤ a + 5460) : False := by
  let h := B.natDegree-a
  have hl : 970 ≤ h := by unfold h;omega
  have hu : h ≤ 5460 := by unfold h;omega
  have he : a+h=B.natDegree := by unfold h;omega
  obtain ⟨m,hm,pr,hd⟩ := passage hl hu c agree he
  obtain ⟨hk,N,L,i,j,hw,hf,hz⟩ := open_five hd
  have scene : Scene g w t h m N L i j :=
    ⟨⟨r,B,V,f,a,c,agree,he⟩,hn,hl,hu,hm,pr,hw,hz⟩
  obtain ⟨cut,sel⟩ := scene.assignment
  obtain ⟨ledger⟩ := hcol scene cut sel
  exact ledger.bound sel hw hf (certified h m) hk (adjusted h m) scene.data ⟨hl,hu⟩ hn
end Atlas71.Physical.Mixed.Numeric
end
end
end AgMerge_RevisedClosing

section AgMerge_RevisedPlan
set_option autoImplicit false
section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 21500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Auction
open scoped Classical
variable {N : Net Ω (Fin 5)} {C M G h k e f : ℕ} {i j : Bin} {L : Layers (value M)}
variable {g : Decoders} {w : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {pick : Ideal R → Dual.Family}

structure Allocation (N : Net Ω (Fin 5)) (C : ℕ) {M h e k : ℕ} (plan : Pricing h M e k)
    (L : Layers (value M)) (i j : Bin) (g : Decoders) (w : K) (Γ : Finset K) (cut : K → Ideal R) where
  remaining : Finset K
  full : remaining = keepOnly N C i Γ cut
  pick : Ideal R → Dual.Family
  active : ActiveDirections plan.terms (sponsors N C i remaining cut)
    (registerRow N C i (e/1000) remaining cut pick)
  prices : ∀ P ∈ sponsors N C i remaining cut,
    (venue k i).Assessed (registerRow N C i (e/1000) remaining cut pick P)
  moments : FourSources plan.terms N C L i (sponsors N C i remaining cut)
      (registerRow N C i (e/1000) remaining cut pick) →
    ∀ a ∈ (fees k i).lots, WindowRows.serves k i a.slot = false → GridBound (sponsors N C i remaining cut) (registerRow N C i (e/1000) remaining cut pick) a

theorem Allocation.report {plan : Pricing h M e k}
    (alloc : Allocation N C plan L i j g w Γ cut)
    (sel : Assignment N C (gateTime j) g w Γ cut)
    (s : Selection N G C ((e:ℚ)/1000) L f (Settlement.lane k) i j)
    (hs : (Settlement.mkFrame M e i j).safe (Settlement.price k i))
    (hk : k ≤ 4) (u : Ruling.Tuned.Agreement g w Γ h) (hh : Span72 h)
    (hn : 250590000000000000 = Γ.card) :
    Nonempty (Report N C e k i j Γ cut) := by
  have ht : median < value i.stop := lt_of_eq_of_lt
    (show median=Settlement.mid by norm_num [median,Settlement.mid,value,rat]) hs.2.2.1
  have keep := sel.keep ht
  have sub : alloc.remaining ⊆ keepOnly N C i Γ cut := alloc.full.subset
  have q : Regular N C i j g w Γ alloc.remaining cut :=
    ⟨sel,ht,sub.trans keep.sub,fun z hz => keep.ok z (sub hz)⟩
  obtain ⟨d,hc,hd⟩ := plan.bound
  have inv := q.invoices u hn hh hc _ plan.limit hd (e/1000) alloc.pick
  have reg := q.register (e/1000) alloc.pick s.located.gap
  have src := reg.sources s.survey s.located
    (show Screening plan.terms _ _ from ⟨inv,alloc.active.base,alloc.active.projected⟩)
  have paid := quoted_at hk s.located.row
  have paidCount := q.net_total s plan.limits hs.2.1 alloc.pick
  have debit : remain N C i Γ cut
      (∑ P ∈ sponsors N C i alloc.remaining cut, (registerRow N C i (e/1000) alloc.remaining cut alloc.pick P).N) := by
    unfold remain jobs
    rw [alloc.full] at paidCount ⊢
    exact paidCount
  refine ⟨⟨alloc.remaining,sub,alloc.pick,debit,?_,
    q.quotes s alloc.pick (venue k i) paid.verified paid.ceiling paid.sheet (fun _ hP => (alloc.prices _ hP).classified),?_⟩⟩
  · intro a ha
    by_cases he : WindowRows.serves k i a.slot = true
    · exact WindowRows.receipt (plan.booked i s.located.row) s.survey s.located src reg a ha he
    exact alloc.moments src a ha (Bool.eq_false_iff.mpr he)
  exact fun tag a _ => plan.trim reg s.survey s.located src tag a
end Iris71.Certificate.Corridor.Section
end
end

section
set_option maxHeartbeats 2000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Iris71 Iris71.Geo
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Section

def Allocated72 : Prop :=
  ∀ {g w t h m N rows i j}, (s : Scene g w t h m N rows i j) →
    ∀ cut, Assignment N ((panel h m).cost h*1000) (gateTime j) g w t cut →
    Nonempty (Allocation N ((panel h m).cost h*1000) (pricing72 h m s.high) rows i j g w t cut)

theorem reported (a : Allocated72) : Reported72 := by
  intro g w t h m N rows i j s cut sel
  obtain ⟨r⟩ := a s cut sel
  have hk : band h m ≤ 4 := by unfold Atlas71.Physical.Mixed.Numeric.band; split_ifs <;> decide
  exact r.report sel s.sel s.safe hk s.data ⟨s.low,s.high⟩ s.count
end Atlas71.Physical.Mixed.Numeric
end
end
end AgMerge_RevisedPlan

section AgMerge_RevisedAward
set_option autoImplicit false
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Iris71 Iris71.Geo
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction

def AllRows (k M : ℕ) :=
  ∀ i ∈ Settlement.lane k, (book72 k i).Complete k M i

structure Pressure72 : Prop where
  first : AllRows 0 11912438
  second : AllRows 1 12176043
  third : AllRows 2 12559854
  fourth : AllRows 3 12087628
  last : AllRows 4 13895017

theorem Pressure72.applies (u : Pressure72) (h m : ℕ) :
    AllRows (band h m) (panel h m).mass := by
  unfold Atlas71.Physical.Mixed.Numeric.panel Atlas71.Physical.Mixed.Numeric.band
  split_ifs
  · exact u.first
  · exact u.second
  · exact u.third
  · exact u.fourth
  exact u.last

def Prices72 : Prop :=
  ∀ {g w t h m N rows i j}, (s : Scene g w t h m N rows i j) →
    ∀ cut, Assignment N ((panel h m).cost h*1000) (gateTime j) g w t cut →
    let C := (panel h m).cost h*1000
    let Δ := keepOnly N C i t cut
    let plan := pricing72 h m s.high
    ∀ P ∈ sponsors N C i Δ cut, (venue (band h m) i).Assessed (postedRow N C i plan.terms Δ cut P)

theorem assembled (u : Pressure72) (p : Prices72) : Allocated72 := by
  intro g w t h m N rows i j s cut sel
  let C := (panel h m).cost h*1000
  let Δ := keepOnly N C i t cut
  let plan := pricing72 h m s.high
  let pick := choose N C i plan.terms Δ cut
  refine ⟨⟨Δ,rfl,pick,postings_active N C i plan.terms Δ cut,p s cut sel,?_⟩⟩
  intro src a ha hs
  have ht : median < value i.stop := lt_of_eq_of_lt
    (show median=Settlement.mid by norm_num [median,Settlement.mid,value,Iris71.Certificate.rat]) s.safe.2.2.1
  have keep := sel.keep ht
  have q : Regular N C i j g w t Δ cut := ⟨sel,ht,keep.sub,keep.ok⟩
  have loc := s.sel.located
  have reg := q.register ((panel h m).slope/1000) pick loc.gap
  exact (u.applies h m i loc.row).receipt (plan.ordered i loc.row) plan.limits loc.row
    s.sel.survey loc src reg a ha hs
end Atlas71.Physical.Mixed.Numeric
end
end
end AgMerge_RevisedAward

section AgMerge_RevisedField
set_option autoImplicit false
section
set_option maxHeartbeats 2200000
set_option maxRecDepth 25000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
theorem audited {k : ℕ} {i : Bin} (hk : k ≤ 4) (hi : i ∈ Settlement.lane k) :
    Surveyed (venue k i) := by
  interval_cases k
  · exact survey0 i hi
  · exact survey1 i hi
  · exact survey2 i hi
  · exact survey3 i hi
  exact survey4 i hi
end Iris71.Certificate.Corridor.Auction
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Iris71 Iris71.Geo
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction

def Field72 : Prop :=
  ∀ {g w t h m N rows i j}, (s : Scene g w t h m N rows i j) →
    ∀ cut, Assignment N ((panel h m).cost h*1000) (gateTime j) g w t cut →
    let C := (panel h m).cost h*1000
    let Δ := keepOnly N C i t cut
    let plan := pricing72 h m s.high
    ∀ P ∈ sponsors N C i Δ cut,
      let r := postedRow N C i plan.terms Δ cut P
      0 < r.N → Witness (venue (band h m) i) r

theorem prices72 (f : Field72) : Prices72 := by
  intro g w t h m N rows i j s cut sel
  let C := (panel h m).cost h*1000
  let Δ := keepOnly N C i t cut
  let plan := pricing72 h m s.high
  have ht : median < value i.stop := lt_of_eq_of_lt
    (show median=Settlement.mid by norm_num [median,Settlement.mid,value,Iris71.Certificate.rat]) s.safe.2.2.1
  have keep := sel.keep ht
  have q : Regular N C i j g w t Δ cut := ⟨sel,ht,keep.sub,keep.ok⟩
  have hk : band h m ≤ 4 := by unfold Atlas71.Physical.Mixed.Numeric.band;split_ifs <;> decide
  have hs := quoted_at hk s.sel.located.row
  have hc := audited hk s.sel.located.row
  intro _ _ _ P hp
  exact q.spot (D:=plan.terms) s.sel s.count hs.stop hs.ceiling hc.1 hc.2.1 hc.2.2 hp (f s cut sel P hp)
end Atlas71.Physical.Mixed.Numeric
end
end
end AgMerge_RevisedField

set_option autoImplicit false
section
set_option maxHeartbeats 10000000
set_option maxRecDepth 48000
namespace Iris71.Certificate.Corridor.Auction
def Enables (p : QuotePanel) (slope cap : ℕ) : Prop :=
  Qualified p ((slope:ℚ)/1000) cap ∧ Lines.Ready p.sheet.law ((slope:ℚ)/1000)
theorem morePanels {k slope cap : ℕ} {l : List Bin} {i : Bin}
    (h : Enables (venue k i) slope cap)
    (next : ∀ j ∈ l, Enables (venue k j) slope cap) :
    ∀ j ∈ i::l, Enables (venue k j) slope cap := by
  intro j hj
  rcases List.mem_cons.mp hj with rfl|u
  · exact h
  exact next j u
theorem enables0 : Enables panel0 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables26 : Enables panel26 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables52 : Enables panel52 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables78 : Enables panel78 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables1 : Enables panel1 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables27 : Enables panel27 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables53 : Enables panel53 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables79 : Enables panel79 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables2 : Enables panel2 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables28 : Enables panel28 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables54 : Enables panel54 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables80 : Enables panel80 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables3 : Enables panel3 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables29 : Enables panel29 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables55 : Enables panel55 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables81 : Enables panel81 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables4 : Enables panel4 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables30 : Enables panel30 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables56 : Enables panel56 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables82 : Enables panel82 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables5 : Enables panel5 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables31 : Enables panel31 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables57 : Enables panel57 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables83 : Enables panel83 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables6 : Enables panel6 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables32 : Enables panel32 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables58 : Enables panel58 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables84 : Enables panel84 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables7 : Enables panel7 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables33 : Enables panel33 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables59 : Enables panel59 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables85 : Enables panel85 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables8 : Enables panel8 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables34 : Enables panel34 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables60 : Enables panel60 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables86 : Enables panel86 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables9 : Enables panel9 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables35 : Enables panel35 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables61 : Enables panel61 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables87 : Enables panel87 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables10 : Enables panel10 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables36 : Enables panel36 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables62 : Enables panel62 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables88 : Enables panel88 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables11 : Enables panel11 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables37 : Enables panel37 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables63 : Enables panel63 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables89 : Enables panel89 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables12 : Enables panel12 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables38 : Enables panel38 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables64 : Enables panel64 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables90 : Enables panel90 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables13 : Enables panel13 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables39 : Enables panel39 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables65 : Enables panel65 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables91 : Enables panel91 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables14 : Enables panel14 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables40 : Enables panel40 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables66 : Enables panel66 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables92 : Enables panel92 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables15 : Enables panel15 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables41 : Enables panel41 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enablesBand0 : ∀ i ∈ Settlement.lane 0, Enables (venue 0 i) 15959 999 :=
  morePanels (i:=b0_0) enables0 <|
  morePanels (i:=b0_1) enables26 <|
  morePanels (i:=b0_2) enables52 <|
  morePanels (i:=b0_3) enables78 <|
  morePanels (i:=b0_4) enables1 <|
  morePanels (i:=b0_5) enables27 <|
  morePanels (i:=b0_6) enables53 <|
  morePanels (i:=b0_7) enables79 <|
  morePanels (i:=b0_8) enables2 <|
  morePanels (i:=b0_9) enables28 <|
  morePanels (i:=b0_10) enables54 <|
  morePanels (i:=b0_11) enables80 <|
  morePanels (i:=b0_12) enables3 <|
  morePanels (i:=b0_13) enables29 <|
  morePanels (i:=b0_14) enables55 <|
  morePanels (i:=b0_15) enables81 <|
  morePanels (i:=b0_16) enables4 <|
  morePanels (i:=b0_17) enables30 <|
  morePanels (i:=b0_18) enables56 <|
  morePanels (i:=b0_19) enables82 <|
  morePanels (i:=b0_20) enables5 <|
  morePanels (i:=b0_21) enables31 <|
  morePanels (i:=b0_22) enables57 <|
  morePanels (i:=b0_23) enables83 <|
  morePanels (i:=b0_24) enables6 <|
  morePanels (i:=b0_25) enables32 <|
  morePanels (i:=b0_26) enables58 <|
  morePanels (i:=b0_27) enables84 <|
  morePanels (i:=b0_28) enables7 <|
  morePanels (i:=b0_29) enables33 <|
  morePanels (i:=b0_30) enables59 <|
  morePanels (i:=b0_31) enables85 <|
  morePanels (i:=b0_32) enables8 <|
  morePanels (i:=b0_33) enables34 <|
  morePanels (i:=b0_34) enables60 <|
  morePanels (i:=b0_35) enables86 <|
  morePanels (i:=b0_36) enables9 <|
  morePanels (i:=b0_37) enables35 <|
  morePanels (i:=b0_38) enables61 <|
  morePanels (i:=b0_39) enables87 <|
  morePanels (i:=b0_40) enables10 <|
  morePanels (i:=b0_41) enables36 <|
  morePanels (i:=b0_42) enables62 <|
  morePanels (i:=b0_43) enables88 <|
  morePanels (i:=b0_44) enables11 <|
  morePanels (i:=b0_45) enables37 <|
  morePanels (i:=b0_46) enables63 <|
  morePanels (i:=b0_47) enables89 <|
  morePanels (i:=b0_48) enables12 <|
  morePanels (i:=b0_49) enables38 <|
  morePanels (i:=b0_50) enables64 <|
  morePanels (i:=b0_51) enables90 <|
  morePanels (i:=b0_52) enables13 <|
  morePanels (i:=b0_53) enables39 <|
  morePanels (i:=b0_54) enables65 <|
  morePanels (i:=b0_55) enables91 <|
  morePanels (i:=b0_56) enables14 <|
  morePanels (i:=b0_57) enables40 <|
  morePanels (i:=b0_58) enables66 <|
  morePanels (i:=b0_59) enables92 <|
  morePanels (i:=b0_60) enables15 <|
  morePanels (i:=b0_61) enables41 <|
  (by simp)
theorem enables67 : Enables panel67 16374 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables93 : Enables panel93 16374 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables16 : Enables panel16 16374 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables42 : Enables panel42 16374 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables68 : Enables panel68 16374 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables94 : Enables panel94 16374 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables17 : Enables panel17 16374 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables43 : Enables panel43 16374 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables69 : Enables panel69 16374 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables95 : Enables panel95 16374 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables18 : Enables panel18 16374 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables44 : Enables panel44 16374 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables70 : Enables panel70 16374 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enablesBand1 : ∀ i ∈ Settlement.lane 1, Enables (venue 1 i) 16374 999 :=
  morePanels (i:=b1_0) enables67 <|
  morePanels (i:=b1_1) enables93 <|
  morePanels (i:=b1_2) enables16 <|
  morePanels (i:=b1_3) enables42 <|
  morePanels (i:=b1_4) enables68 <|
  morePanels (i:=b1_5) enables94 <|
  morePanels (i:=b1_6) enables17 <|
  morePanels (i:=b1_7) enables43 <|
  morePanels (i:=b1_8) enables69 <|
  morePanels (i:=b1_9) enables95 <|
  morePanels (i:=b1_10) enables18 <|
  morePanels (i:=b1_11) enables44 <|
  morePanels (i:=b1_12) enables70 <|
  (by simp)
theorem enables96 : Enables panel96 17484 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables19 : Enables panel19 17484 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables45 : Enables panel45 17484 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables71 : Enables panel71 17484 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables97 : Enables panel97 17484 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables20 : Enables panel20 17484 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables46 : Enables panel46 17484 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables72 : Enables panel72 17484 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables98 : Enables panel98 17484 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables21 : Enables panel21 17484 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables47 : Enables panel47 17484 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enablesBand2 : ∀ i ∈ Settlement.lane 2, Enables (venue 2 i) 17484 999 :=
  morePanels (i:=b2_0) enables96 <|
  morePanels (i:=b2_1) enables19 <|
  morePanels (i:=b2_2) enables45 <|
  morePanels (i:=b2_3) enables71 <|
  morePanels (i:=b2_4) enables97 <|
  morePanels (i:=b2_5) enables20 <|
  morePanels (i:=b2_6) enables46 <|
  morePanels (i:=b2_7) enables72 <|
  morePanels (i:=b2_8) enables98 <|
  morePanels (i:=b2_9) enables21 <|
  morePanels (i:=b2_10) enables47 <|
  (by simp)
theorem enables73 : Enables panel73 16095 1467 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables99 : Enables panel99 16095 1467 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables22 : Enables panel22 16095 1467 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables48 : Enables panel48 16095 1467 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables74 : Enables panel74 16095 1467 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables100 : Enables panel100 16095 1467 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables23 : Enables panel23 16095 1467 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables49 : Enables panel49 16095 1467 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables75 : Enables panel75 16095 1467 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables101 : Enables panel101 16095 1467 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables24 : Enables panel24 16095 1467 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables50 : Enables panel50 16095 1467 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables76 : Enables panel76 16095 1467 := ⟨by decide +kernel, by decide +kernel⟩
theorem enablesBand3 : ∀ i ∈ Settlement.lane 3, Enables (venue 3 i) 16095 1467 :=
  morePanels (i:=b3_0) enables73 <|
  morePanels (i:=b3_1) enables99 <|
  morePanels (i:=b3_2) enables22 <|
  morePanels (i:=b3_3) enables48 <|
  morePanels (i:=b3_4) enables74 <|
  morePanels (i:=b3_5) enables100 <|
  morePanels (i:=b3_6) enables23 <|
  morePanels (i:=b3_7) enables49 <|
  morePanels (i:=b3_8) enables75 <|
  morePanels (i:=b3_9) enables101 <|
  morePanels (i:=b3_10) enables24 <|
  morePanels (i:=b3_11) enables50 <|
  morePanels (i:=b3_12) enables76 <|
  (by simp)
theorem enables102 : Enables panel102 11070 5460 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables25 : Enables panel25 11070 5460 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables51 : Enables panel51 11070 5460 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables77 : Enables panel77 11070 5460 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables103 : Enables panel103 11070 5460 := ⟨by decide +kernel, by decide +kernel⟩
theorem enablesBand4 : ∀ i ∈ Settlement.lane 4, Enables (venue 4 i) 11070 5460 :=
  morePanels (i:=b4_0) enables102 <|
  morePanels (i:=b4_1) enables25 <|
  morePanels (i:=b4_2) enables51 <|
  morePanels (i:=b4_3) enables77 <|
  morePanels (i:=b4_4) enables103 <|
  (by simp)
end Iris71.Certificate.Corridor.Auction
end

section
set_option maxHeartbeats 3500000
set_option maxRecDepth 33000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Iris71 Iris71.Geo
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction

theorem bandService (h m : ℕ) (hi : h ≤ 5460) :
    5411000 ≤ (panel h m).mass ∧ ∃ cap, h ≤ cap ∧
      ∀ i ∈ Settlement.lane (band h m), Enables (venue (band h m) i) (panel h m).slope cap := by
  unfold Atlas71.Physical.Mixed.Numeric.panel Atlas71.Physical.Mixed.Numeric.band
  split_ifs
  · exact ⟨by decide,999,by omega,enablesBand0⟩
  · exact ⟨by decide,999,by omega,enablesBand1⟩
  · exact ⟨by decide,999,by omega,enablesBand2⟩
  · exact ⟨by decide,1467,by omega,enablesBand3⟩
  · exact ⟨by decide,5460,by omega,enablesBand4⟩
theorem Scene.service {g w t h m N rows i j} (s : Scene g w t h m N rows i j) :
    Service g w t N ((panel h m).cost h*1000) i j ((panel h m).slope/1000)
      (venue (band h m) i) := by
  obtain ⟨hm,c,hc,ready⟩ := bandService h m s.high
  have hk : band h m ≤ 4 := by unfold Atlas71.Physical.Mixed.Numeric.band;split_ifs <;> decide
  have hq := quoted_at hk s.sel.located.row
  have a := audited hk s.sel.located.row
  have v := ready i s.sel.located.row
  exact v.1.service s.low s.high hc s.data s.sel
    ⟨hq.ceiling,hq.sheet,hq.stop,a.1,a.2.1,a.2.2,v.2,hq.verified⟩ hm
end Atlas71.Physical.Mixed.Numeric
end
end
