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
theorem atPanel16 : Surveyed panel16 := ⟨by decide +kernel,audited1,by decide +kernel⟩
theorem atPanel17 : Surveyed panel17 := ⟨by decide +kernel,audited1,by decide +kernel⟩
theorem atPanel18 : Surveyed panel18 := ⟨by decide +kernel,audited1,by decide +kernel⟩
theorem atPanel19 : Surveyed panel19 := ⟨by decide +kernel,audited2,by decide +kernel⟩
theorem atPanel20 : Surveyed panel20 := ⟨by decide +kernel,audited2,by decide +kernel⟩
theorem atPanel21 : Surveyed panel21 := ⟨by decide +kernel,audited2,by decide +kernel⟩
theorem atPanel22 : Surveyed panel22 := ⟨by decide +kernel,audited3,by decide +kernel⟩
theorem atPanel23 : Surveyed panel23 := ⟨by decide +kernel,audited3,by decide +kernel⟩
theorem atPanel24 : Surveyed panel24 := ⟨by decide +kernel,audited3,by decide +kernel⟩
theorem atPanel42 : Surveyed panel42 := ⟨by decide +kernel,audited1,by decide +kernel⟩
theorem atPanel43 : Surveyed panel43 := ⟨by decide +kernel,audited1,by decide +kernel⟩
theorem atPanel44 : Surveyed panel44 := ⟨by decide +kernel,audited1,by decide +kernel⟩
theorem atPanel45 : Surveyed panel45 := ⟨by decide +kernel,audited2,by decide +kernel⟩
theorem atPanel46 : Surveyed panel46 := ⟨by decide +kernel,audited2,by decide +kernel⟩
theorem atPanel47 : Surveyed panel47 := ⟨by decide +kernel,audited2,by decide +kernel⟩
theorem atPanel48 : Surveyed panel48 := ⟨by decide +kernel,audited3,by decide +kernel⟩
theorem atPanel49 : Surveyed panel49 := ⟨by decide +kernel,audited3,by decide +kernel⟩
theorem atPanel50 : Surveyed panel50 := ⟨by decide +kernel,audited3,by decide +kernel⟩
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
theorem survey0 : ∀ i ∈ Settlement.lane 0, Surveyed (venue 0 i) :=
  fun _ h => by simp [Settlement.lane] at h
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
  (by simp [lane4])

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
