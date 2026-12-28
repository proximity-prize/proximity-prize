import ProximityPrize.SubmissionLower.PriceAtlas7112
import ProximityPrize.SubmissionLower.FareBook0
import ProximityPrize.SubmissionLower.FareBook1
import ProximityPrize.SubmissionLower.FareBook2
import ProximityPrize.SubmissionLower.FareBook3
import ProximityPrize.SubmissionLower.FareBook4
set_option linter.all false
set_option Elab.async false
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
