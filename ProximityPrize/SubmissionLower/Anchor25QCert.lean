import ProximityPrize.SubmissionLower.AnchorCover7024
import ProximityPrize.SubmissionLower.Anchor25QCertCore
import ProximityPrize.SubmissionLower.Anchor25QCertBanks
import ProximityPrize.SubmissionLower.Anchor25QCertL0a
import ProximityPrize.SubmissionLower.Anchor25QCertL0b
import ProximityPrize.SubmissionLower.Anchor25QCertL1
import ProximityPrize.SubmissionLower.Anchor25QCertL2
import ProximityPrize.SubmissionLower.Anchor25QCertL3
import ProximityPrize.SubmissionLower.Anchor25QCertL4
import ProximityPrize.SubmissionLower.Anchor25QCertL5
import ProximityPrize.SubmissionLower.Anchor25QCertL6
import ProximityPrize.SubmissionLower.Anchor25QCertL7
import ProximityPrize.SubmissionLower.Anchor25QCertL8
import ProximityPrize.SubmissionLower.Anchor25QCertL9
import ProximityPrize.SubmissionLower.Anchor25QCertH0a
import ProximityPrize.SubmissionLower.Anchor25QCertH0b
import ProximityPrize.SubmissionLower.Anchor25QCertH0c
import ProximityPrize.SubmissionLower.Anchor25QCertH1
import ProximityPrize.SubmissionLower.Anchor25QCertH2
import ProximityPrize.SubmissionLower.Anchor25QCertH3
import ProximityPrize.SubmissionLower.Anchor25QCertH4
import ProximityPrize.SubmissionLower.Anchor25QCertH5
import ProximityPrize.SubmissionLower.Anchor25QCertH6
import ProximityPrize.SubmissionLower.Anchor25QCertH7
import ProximityPrize.SubmissionLower.Anchor25QCertH8
import ProximityPrize.SubmissionLower.Anchor25QCertH9
import ProximityPrize.SubmissionLower.Anchor25QCertH10
import ProximityPrize.SubmissionLower.Anchor25QCertH11
import ProximityPrize.SubmissionLower.Anchor25QCertH12

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7000.Anchor25QCert

open Finset
open Koala7000.TriNodeRank (triLayerCount triLayerIndex triCount triDegreeSum triIndexSum
  triDegSqSum triLayerRank triRank)
open scoped BigOperators

/-! ### 1. Group Dispatch for LO (`859 ≤ m ≤ 2600`, 441 profiles) and HI (`2601 ≤ m ≤ 3747`, 696 profiles) -/

theorem lookupProfileLo_ok {d r h : ℕ} (hh1 : 1 ≤ h) (hh3 : h ≤ 3)
    (hr1 : 2 * h ≤ r) (hr9 : r ≤ 9) (hd1 : r - h ≤ d) (hd2 : d ≤ 28) :
    ∃ ivs : List AQInterval, checkProfileCanon false d r h ivs = true := by
  match h, r with
  | 1, 2 =>
    by_cases h7 : d ≤ 7
    · exact groupLo_2_1_a_ok d hd1 h7
    · exact groupLo_2_1_b_ok d (by omega) hd2
  | 1, 3 => exact groupLo_3_1_ok d hd1 hd2
  | 1, 4 => exact groupLo_4_1_ok d hd1 hd2
  | 1, 5 => exact groupLo_5_1_ok d hd1 hd2
  | 1, 6 => exact groupLo_6_1_ok d hd1 hd2
  | 1, 7 => exact groupLo_7_1_ok d hd1 hd2
  | 1, 8 => exact groupLo_8_1_ok d hd1 hd2
  | 1, 9 => exact groupLo_9_1_ok d hd1 hd2
  | 2, 4 => exact groupLo_4_2_ok d hd1 hd2
  | 2, 5 => exact groupLo_5_2_ok d hd1 hd2
  | 2, 6 => exact groupLo_6_2_ok d hd1 hd2
  | 2, 7 => exact groupLo_7_2_ok d hd1 hd2
  | 2, 8 => exact groupLo_8_2_ok d hd1 hd2
  | 2, 9 => exact groupLo_9_2_ok d hd1 hd2
  | 3, 6 => exact groupLo_6_3_ok d hd1 hd2
  | 3, 7 => exact groupLo_7_3_ok d hd1 hd2
  | 3, 8 => exact groupLo_8_3_ok d hd1 hd2
  | 3, 9 => exact groupLo_9_3_ok d hd1 hd2
  | 0, _ => omega
  | _ + 4, _ => omega
  | 1, 0 | 1, 1 | 1, _ + 10 => omega
  | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, _ + 10 => omega
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4 | 3, 5 | 3, _ + 10 => omega

theorem lookupProfileHi_ok {d r h : ℕ} (hh1 : 1 ≤ h) (hh4 : h ≤ 4)
    (hr1 : 2 * h ≤ r) (hr10 : r ≤ 10) (hd1 : r - h ≤ d) (hd2 : d ≤ 33) :
    ∃ ivs : List AQInterval, checkProfileCanon true d r h ivs = true := by
  match h, r with
  | 1, 2 =>
    by_cases h4 : d ≤ 4
    · exact groupHi_2_1_a_ok d hd1 h4
    · by_cases h7 : d ≤ 7
      · exact groupHi_2_1_b_ok d (by omega) h7
      · exact groupHi_2_1_c_ok d (by omega) hd2
  | 1, 3 => exact groupHi_3_1_ok d hd1 hd2
  | 1, 4 => exact groupHi_4_1_ok d hd1 hd2
  | 1, 5 => exact groupHi_5_1_ok d hd1 hd2
  | 1, 6 => exact groupHi_6_1_ok d hd1 hd2
  | 1, 7 => exact groupHi_7_1_ok d hd1 hd2
  | 1, 8 => exact groupHi_8_1_ok d hd1 hd2
  | 1, 9 => exact groupHi_9_1_ok d hd1 hd2
  | 1, 10 => exact groupHi_10_1_ok d hd1 hd2
  | 2, 4 => exact groupHi_4_2_ok d hd1 hd2
  | 2, 5 => exact groupHi_5_2_ok d hd1 hd2
  | 2, 6 => exact groupHi_6_2_ok d hd1 hd2
  | 2, 7 => exact groupHi_7_2_ok d hd1 hd2
  | 2, 8 => exact groupHi_8_2_ok d hd1 hd2
  | 2, 9 => exact groupHi_9_2_ok d hd1 hd2
  | 2, 10 => exact groupHi_10_2_ok d hd1 hd2
  | 3, 6 => exact groupHi_6_3_ok d hd1 hd2
  | 3, 7 => exact groupHi_7_3_ok d hd1 hd2
  | 3, 8 => exact groupHi_8_3_ok d hd1 hd2
  | 3, 9 => exact groupHi_9_3_ok d hd1 hd2
  | 3, 10 => exact groupHi_10_3_ok d hd1 hd2
  | 4, 8 => exact groupHi_8_4_ok d hd1 hd2
  | 4, 9 => exact groupHi_9_4_ok d hd1 hd2
  | 4, 10 => exact groupHi_10_4_ok d hd1 hd2
  | 0, _ => omega
  | _ + 5, _ => omega
  | 1, 0 | 1, 1 | 1, _ + 11 => omega
  | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, _ + 11 => omega
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4 | 3, 5 | 3, _ + 11 => omega
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 | 4, 5 | 4, 6 | 4, 7 | 4, _ + 11 => omega

theorem certifiedProfiles : Coverage := ⟨lookupProfileLo_ok,lookupProfileHi_ok⟩

end Koala7000.Anchor25QCert
