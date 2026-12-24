import ProximityPrize.SubmissionLower.Band7063R2616to2639
import ProximityPrize.SubmissionLower.Band7063R2640to2662
import ProximityPrize.SubmissionLower.Band7063R2663to2685
import ProximityPrize.SubmissionLower.Band7063R2686to2709
import ProximityPrize.SubmissionLower.Band7063R2710to2732
import ProximityPrize.SubmissionLower.Band7063R2733to2755
import ProximityPrize.SubmissionLower.Band7063R2756to2779
import ProximityPrize.SubmissionLower.Band7063R2780to2802
import ProximityPrize.SubmissionLower.Band7063R2803to2825
import ProximityPrize.SubmissionLower.Band7063R2826to2849
import ProximityPrize.SubmissionLower.Band7063R2850to2874
import ProximityPrize.SubmissionLower.Band7063R2875to2899
import ProximityPrize.SubmissionLower.Band7063R2900to2924
set_option maxHeartbeats 1700000
namespace Koala7054
open Columns.Range
theorem range2616 : Works 2616 2924 271049453323771183 := by
  constructor
  intro _ _ M g p jet hm
  obtain ⟨hlo,hhi,hbase,htop⟩ := hm
  by_cases h2639 : (P1.ModelAt.overhead M).toNat ≤ 2639
  · exact Scan2616to2639.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h2662 : (P1.ModelAt.overhead M).toNat ≤ 2662
  · exact Scan2640to2662.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h2685 : (P1.ModelAt.overhead M).toNat ≤ 2685
  · exact Scan2663to2685.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h2709 : (P1.ModelAt.overhead M).toNat ≤ 2709
  · exact Scan2686to2709.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h2732 : (P1.ModelAt.overhead M).toNat ≤ 2732
  · exact Scan2710to2732.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h2755 : (P1.ModelAt.overhead M).toNat ≤ 2755
  · exact Scan2733to2755.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h2779 : (P1.ModelAt.overhead M).toNat ≤ 2779
  · exact Scan2756to2779.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h2802 : (P1.ModelAt.overhead M).toNat ≤ 2802
  · exact Scan2780to2802.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h2825 : (P1.ModelAt.overhead M).toNat ≤ 2825
  · exact Scan2803to2825.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h2849 : (P1.ModelAt.overhead M).toNat ≤ 2849
  · exact Scan2826to2849.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h2874 : (P1.ModelAt.overhead M).toNat ≤ 2874
  · exact Scan2850to2874.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h2899 : (P1.ModelAt.overhead M).toNat ≤ 2899
  · exact Scan2875to2899.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  exact Scan2900to2924.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
#print axioms range2616
end Koala7054
