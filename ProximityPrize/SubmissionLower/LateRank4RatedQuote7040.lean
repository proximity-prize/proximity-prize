import ProximityPrize.SubmissionLower.Anchor25Q
import ProximityPrize.SubmissionLower.FirstRated7040LateRank4_3101_3200_1
import ProximityPrize.SubmissionLower.FirstRated7040LateRank4_3201_3280_1
import ProximityPrize.SubmissionLower.FirstRated7040LateRank4_3101_3200_2
import ProximityPrize.SubmissionLower.FirstRated7040LateRank4_3201_3280_2
import ProximityPrize.SubmissionLower.FirstRated7040LateRank4_3281_3349_1
import ProximityPrize.SubmissionLower.FirstRated7040LateRank4_3281_3349_2

set_option autoImplicit false

namespace Koala7000.Anchor25QCert.LateRank4

theorem quote_3101_3200_1 {m H : ℕ} (hlo : 3101 ≤ m) (hhi : m ≤ 3200)
    (hH : H ≤ 6084920) : QuoteWithin true m 11 4 1 H (384, 129, 62, 4200000) := by
  intro _ _ _ _ _ _ _
  obtain ⟨count,book,ivs,hda,checked⟩ := LateRank4_3101_3200_1.p11.offer
  refine ⟨3101,3200,6084920,hlo,hhi,by decide,hH,by decide,by decide,?_⟩
  intro a lam ha htop hstart hend
  exact covers_book hda checked ha htop hstart hend

theorem quote_3201_3280_1 {m H : ℕ} (hlo : 3201 ≤ m) (hhi : m ≤ 3280)
    (hH : H ≤ 6084920) : QuoteWithin true m 11 4 1 H (384, 129, 62, 4200000) := by
  intro _ _ _ _ _ _ _
  obtain ⟨count,book,ivs,hda,checked⟩ := LateRank4_3201_3280_1.p11.offer
  refine ⟨3201,3280,6084920,hlo,hhi,by decide,hH,by decide,by decide,?_⟩
  intro a lam ha htop hstart hend
  exact covers_book hda checked ha htop hstart hend

theorem quote_3101_3200_2 {m H : ℕ} (hlo : 3101 ≤ m) (hhi : m ≤ 3200)
    (hH : H ≤ 6084920) : QuoteWithin true m 11 4 2 H (384, 129, 62, 4200000) := by
  intro _ _ _ _ _ _ _
  obtain ⟨count,book,ivs,hda,checked⟩ := LateRank4_3101_3200_2.p11.offer
  refine ⟨3101,3200,6084920,hlo,hhi,by decide,hH,by decide,by decide,?_⟩
  intro a lam ha htop hstart hend
  exact covers_book hda checked ha htop hstart hend

theorem quote_3201_3280_2 {m H : ℕ} (hlo : 3201 ≤ m) (hhi : m ≤ 3280)
    (hH : H ≤ 6084920) : QuoteWithin true m 11 4 2 H (384, 129, 62, 4200000) := by
  intro _ _ _ _ _ _ _
  obtain ⟨count,book,ivs,hda,checked⟩ := LateRank4_3201_3280_2.p11.offer
  refine ⟨3201,3280,6084920,hlo,hhi,by decide,hH,by decide,by decide,?_⟩
  intro a lam ha htop hstart hend
  exact covers_book hda checked ha htop hstart hend

theorem quote_3281_3349_1 {m H : ℕ} (hlo : 3281 ≤ m) (hhi : m ≤ 3349)
    (hH : H ≤ 6084920) : QuoteWithin true m 11 4 1 H (390, 132, 64, 4500000) := by
  intro _ _ _ _ _ _ _
  obtain ⟨count,book,ivs,hda,checked⟩ := LateRank4_3281_3349_1.p11.offer
  refine ⟨3281,3349,6084920,hlo,hhi,by decide,hH,by decide,by decide,?_⟩
  intro a lam ha htop hstart hend
  exact covers_book hda checked ha htop hstart hend

theorem quote_3281_3349_2 {m H : ℕ} (hlo : 3281 ≤ m) (hhi : m ≤ 3349)
    (hH : H ≤ 6084920) : QuoteWithin true m 11 4 2 H (390, 132, 64, 4500000) := by
  intro _ _ _ _ _ _ _
  obtain ⟨count,book,ivs,hda,checked⟩ := LateRank4_3281_3349_2.p11.offer
  refine ⟨3281,3349,6084920,hlo,hhi,by decide,hH,by decide,by decide,?_⟩
  intro a lam ha htop hstart hend
  exact covers_book hda checked ha htop hstart hend

end Koala7000.Anchor25QCert.LateRank4
