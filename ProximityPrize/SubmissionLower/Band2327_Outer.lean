import ProximityPrize.SubmissionLower.R6970Height2312Wide4
import ProximityPrize.SubmissionLower.Z6969Pack0589

set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 22000
set_option maxHeartbeats 4000000

namespace Koala6971.Band2327.Outer

section Computable
open _root_.Lower6960 _root_.Research6969
open Lower6960.HelperSource (WidthGuard surplus gain surplus_positive width_at_height crt_avoiding_row crt_supply nonzero_of_supply cutoffCount)
open Research6969.TransitionArithmetic (value value_eq)
open Research6966.FarSourceArithmetic (Request)
open Research6970.Height2313.Lower6960.Prefix6969Helper
  (bankAt helperBank checked helper_bank_checked helperCutoff)
open Research6970.Height2313.Lower6960.Prefix6969Wide
  (count reserve bank cutoff)
open P1_7 (debit)

private def helperRequest (test : Research6970.Height2313.Lower6960.Prefix6969Helper.HelperTest) : Request :=
  ⟨bankAt test.cap, 10, test.slope, test.excess, test.seed⟩

private abbrev compressedSurplus (h : ℕ) (test : Research6970.Height2313.Lower6960.Prefix6969Helper.HelperTest) : ℤ :=
  value (helperRequest test) h

private theorem compressedSurplus_eq (h : ℕ) (test : Research6970.Height2313.Lower6960.Prefix6969Helper.HelperTest) (hi : h ≤ 2335) :
    compressedSurplus h test = surplus (bankAt test.cap) 179720 h 10 test.slope test.excess test.seed :=
  value_eq (helperRequest test) h (by cases test <;> decide)
    (by change 170 < 131071 - h; omega)

private theorem twoSlopes_2326 : compressedSurplus 2326 .twoSlopes = 3741557793245623 := by decide +kernel
private theorem twoSlopes_2327 : compressedSurplus 2327 .twoSlopes = 5565430055599622 := by decide +kernel
private theorem seedBoundary_2326 : compressedSurplus 2326 .seedBoundary = 1413319075576013 := by decide +kernel
private theorem seedBoundary_2327 : compressedSurplus 2327 .seedBoundary = 2098311759669226 := by decide +kernel
private theorem mixedBoundary_2326 : compressedSurplus 2326 .mixedBoundary = 24602519774676417 := by decide +kernel
private theorem mixedBoundary_2327 : compressedSurplus 2327 .mixedBoundary = 25716556972211826 := by decide +kernel
private theorem jetBoundary_2326 : compressedSurplus 2326 .jetBoundary = 98309530796539963 := by decide +kernel
private theorem jetBoundary_2327 : compressedSurplus 2327 .jetBoundary = 100174059969041552 := by decide +kernel

theorem helper_surplus (test : Research6970.Height2313.Lower6960.Prefix6969Helper.HelperTest) {h : ℕ} (lo : 2326 ≤ h) (hi : h ≤ 33775) :
    debit h (bankAt test.cap) < gain (bankAt test.cap).shape 179720 h 10 test.slope test.excess test.seed := by
  apply surplus_positive _ _ 2326 _ _ _ _ _ lo (by omega)
  · rw [← compressedSurplus_eq _ _ (by decide)]
    cases test
    · rw [twoSlopes_2326]; decide
    · rw [seedBoundary_2326]; decide
    · rw [mixedBoundary_2326]; decide
    · rw [jetBoundary_2326]; decide
  · change surplus (bankAt test.cap) 179720 2326 10 test.slope test.excess test.seed ≤
      surplus (bankAt test.cap) 179720 2327 10 test.slope test.excess test.seed
    rw [← compressedSurplus_eq 2326 test (by decide), ← compressedSurplus_eq 2327 test (by decide)]
    cases test
    · rw [twoSlopes_2326, twoSlopes_2327]; decide
    · rw [seedBoundary_2326, seedBoundary_2327]; decide
    · rw [mixedBoundary_2326, mixedBoundary_2327]; decide
    · rw [jetBoundary_2326, jetBoundary_2327]; decide

theorem helper_width {h : ℕ} (lo : 2326 ≤ h) (hi : h ≤ 33775) :
    WidthGuard helperBank 179720 h 10 :=
  width_at_height _ _ 2326 _ _ lo (by omega) (by decide) (by unfold WidthGuard; decide +kernel)

theorem wideFree0 : Research6969.TransitionSources.Free 2326 0 Research6970.Height2313.Lower6960.Prefix6969Wide.bankwideFree0 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 0 Research6970.Height2313.Lower6960.Prefix6969Wide.bankwideFree0) 2326 = 2514086977290 := by decide +kernel
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 0 Research6970.Height2313.Lower6960.Prefix6969Wide.bankwideFree0) 2327 = 2894280784320 := by decide +kernel
  refine ⟨Research6969.TransitionBanks.rank2 1544, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

theorem wideFree1 : Research6969.TransitionSources.Free 2326 1 Research6970.Height2313.Lower6960.Prefix6969Wide.bankwideFree1 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 1 Research6970.Height2313.Lower6960.Prefix6969Wide.bankwideFree1) 2326 = 3610129472028 := by decide +kernel
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 1 Research6970.Height2313.Lower6960.Prefix6969Wide.bankwideFree1) 2327 = 4186501260336 := by decide +kernel
  refine ⟨Research6969.TransitionBanks.rank8 1713, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

theorem wideFree2 : Research6969.TransitionSources.Free 2326 2 Research6970.Height2313.Lower6960.Prefix6969Wide.bankwideFree2 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 2 Research6970.Height2313.Lower6960.Prefix6969Wide.bankwideFree2) 2326 = 5056597961100 := by decide +kernel
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 2 Research6970.Height2313.Lower6960.Prefix6969Wide.bankwideFree2) 2327 = 5903537058510 := by decide +kernel
  refine ⟨Research6969.TransitionBanks.rank14 1854, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

theorem wideFree3 : Research6969.TransitionSources.Free 2326 3 Research6970.Height2313.Lower6960.Prefix6969Wide.bankwideFree3 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 3 Research6970.Height2313.Lower6960.Prefix6969Wide.bankwideFree3) 2326 = 6809132964435 := by decide +kernel
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 3 Research6970.Height2313.Lower6960.Prefix6969Wide.bankwideFree3) 2327 = 8024559121305 := by decide +kernel
  refine ⟨Research6969.TransitionBanks.rank21 1989, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

theorem wideFree4 : Research6969.TransitionSources.Free 2326 5 Research6970.Height2313.Lower6960.Prefix6969Wide.bankwideFree4 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 5 Research6970.Height2313.Lower6960.Prefix6969Wide.bankwideFree4) 2326 = 11811007185168 := by decide +kernel
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 5 Research6970.Height2313.Lower6960.Prefix6969Wide.bankwideFree4) 2327 = 14135745412752 := by decide +kernel
  refine ⟨Research6969.TransitionBanks.rank32 2275, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

theorem wideFree5 : Research6969.TransitionSources.Free 2326 8 Research6970.Height2313.Lower6960.Prefix6969Wide.bankwideFree5 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 8 Research6970.Height2313.Lower6960.Prefix6969Wide.bankwideFree5) 2326 = 26647819834335 := by decide +kernel
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 8 Research6970.Height2313.Lower6960.Prefix6969Wide.bankwideFree5) 2327 = 32382276937815 := by decide +kernel
  refine ⟨Research6969.TransitionBanks.rank41 3044, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

theorem wideFree6 : Research6969.TransitionSources.Free 2326 11 Research6970.Height2313.Lower6960.Prefix6969Wide.bankwideFree6 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 11 Research6970.Height2313.Lower6960.Prefix6969Wide.bankwideFree6) 2326 = 60304834156868 := by decide +kernel
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 11 Research6970.Height2313.Lower6960.Prefix6969Wide.bankwideFree6) 2327 = 74137999640446 := by decide +kernel
  refine ⟨Research6969.TransitionBanks.rank47 4150, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

theorem wideFree7 : Research6969.TransitionSources.Free 2326 7 Research6970.Height2313.Lower6960.Prefix6969Wide.bankwideFree7 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 7 Research6970.Height2313.Lower6960.Prefix6969Wide.bankwideFree7) 2326 = 17862124085120 := by decide +kernel
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 7 Research6970.Height2313.Lower6960.Prefix6969Wide.bankwideFree7) 2327 = 21977310221440 := by decide +kernel
  refine ⟨Research6969.TransitionBanks.rank48 2239, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

theorem wideFree8 : Research6969.TransitionSources.Free 2326 10 Research6970.Height2313.Lower6960.Prefix6969Wide.bankwideFree8 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 10 Research6970.Height2313.Lower6960.Prefix6969Wide.bankwideFree8) 2326 = 34935396519324 := by decide +kernel
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 10 Research6970.Height2313.Lower6960.Prefix6969Wide.bankwideFree8) 2327 = 43781605787058 := by decide +kernel
  refine ⟨Research6969.TransitionBanks.rank61 2570, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

theorem wideFree9 : Research6969.TransitionSources.Free 2326 20 Research6970.Height2313.Lower6960.Prefix6969Wide.bankwideFree9 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 20 Research6970.Height2313.Lower6960.Prefix6969Wide.bankwideFree9) 2326 = 247011353335698 := by decide +kernel
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 20 Research6970.Height2313.Lower6960.Prefix6969Wide.bankwideFree9) 2327 = 319194944553576 := by decide +kernel
  refine ⟨Research6969.TransitionBanks.rank73 5816, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

theorem wideFree10 : Research6969.TransitionSources.Free 2326 14 Research6970.Height2313.Lower6960.Prefix6969Wide.bankwideFree10 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 14 Research6970.Height2313.Lower6960.Prefix6969Wide.bankwideFree10) 2326 = 72916768299860 := by decide +kernel
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 14 Research6970.Height2313.Lower6960.Prefix6969Wide.bankwideFree10) 2327 = 95125951296370 := by decide +kernel
  refine ⟨Research6969.TransitionBanks.rank86 2934, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

theorem wideFree11 : Research6969.TransitionSources.Free 2326 24 Research6970.Height2313.Lower6960.Prefix6969Wide.bankwideFree11 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 24 Research6970.Height2313.Lower6960.Prefix6969Wide.bankwideFree11) 2326 = 589062171978892 := by decide +kernel
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 24 Research6970.Height2313.Lower6960.Prefix6969Wide.bankwideFree11) 2327 = 771022574835974 := by decide +kernel
  refine ⟨Research6969.TransitionBanks.rank86 8401, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

theorem wideFree12 : Research6969.TransitionSources.Free 2326 21 Research6970.Height2313.Lower6960.Prefix6969Wide.bankwideFree12 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 21 Research6970.Height2313.Lower6960.Prefix6969Wide.bankwideFree12) 2326 = 215245587804520 := by decide +kernel
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 21 Research6970.Height2313.Lower6960.Prefix6969Wide.bankwideFree12) 2327 = 293252862661640 := by decide +kernel
  refine ⟨Research6969.TransitionBanks.rank116 3694, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

theorem wideFree13 : Research6969.TransitionSources.Free 2326 34 Research6970.Height2313.Lower6960.Prefix6969Wide.bankwideFree13 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 34 Research6970.Height2313.Lower6960.Prefix6969Wide.bankwideFree13) 2326 = 1399189466549826 := by decide +kernel
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 34 Research6970.Height2313.Lower6960.Prefix6969Wide.bankwideFree13) 2327 = 1926955200918132 := by decide +kernel
  refine ⟨Research6969.TransitionBanks.rank116 9611, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

theorem wideFree14 : Research6969.TransitionSources.Free 2326 43 Research6970.Height2313.Lower6960.Prefix6969Wide.bankwideFree14 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 43 Research6970.Height2313.Lower6960.Prefix6969Wide.bankwideFree14) 2326 = 1768366619954550 := by decide +kernel
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 43 Research6970.Height2313.Lower6960.Prefix6969Wide.bankwideFree14) 2327 = 2624597979607890 := by decide +kernel
  refine ⟨Research6969.TransitionBanks.rank150 7226, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

theorem wideFree15 : Research6969.TransitionSources.Free 2326 43 Research6970.Height2313.Lower6960.Prefix6969Wide.bankwideFree15 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 43 Research6970.Height2313.Lower6960.Prefix6969Wide.bankwideFree15) 2326 = 40747381343715149 := by decide +kernel
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 43 Research6970.Height2313.Lower6960.Prefix6969Wide.bankwideFree15) 2327 = 56722708279685998 := by decide +kernel
  refine ⟨Research6969.TransitionBanks.rank131 49285, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

theorem wideFree16 : Research6969.TransitionSources.Free 2326 64 Research6970.Height2313.Lower6960.Prefix6969Wide.bankwideFree16 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 64 Research6970.Height2313.Lower6960.Prefix6969Wide.bankwideFree16) 2326 = 7263356735237860 := by decide +kernel
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 64 Research6970.Height2313.Lower6960.Prefix6969Wide.bankwideFree16) 2327 = 11643540403208930 := by decide +kernel
  refine ⟨Research6969.TransitionBanks.rank198 9678, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

theorem wideFree17 : Research6969.TransitionSources.Free 2326 76 Research6970.Height2313.Lower6960.Prefix6969Wide.bankwideFree17 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 76 Research6970.Height2313.Lower6960.Prefix6969Wide.bankwideFree17) 2326 = 13633400697448515 := by decide +kernel
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 76 Research6970.Height2313.Lower6960.Prefix6969Wide.bankwideFree17) 2327 = 22678704867891540 := by decide +kernel
  refine ⟨Research6969.TransitionBanks.rank207 11669, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

theorem wideFree18 : Research6969.TransitionSources.Free 2326 76 Research6970.Height2313.Lower6960.Prefix6969Wide.bankwideFree18 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 76 Research6970.Height2313.Lower6960.Prefix6969Wide.bankwideFree18) 2326 = 261845372949367056 := by decide +kernel
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 76 Research6970.Height2313.Lower6960.Prefix6969Wide.bankwideFree18) 2327 = 404926501520021808 := by decide +kernel
  refine ⟨Research6969.TransitionBanks.rank180 73287, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

theorem wideFree19 : Research6969.TransitionSources.Free 2326 76 Research6970.Height2313.Lower6960.Prefix6969Wide.bankwideFree19 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 76 Research6970.Height2313.Lower6960.Prefix6969Wide.bankwideFree19) 2326 = 2477685455750894800 := by decide +kernel
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 76 Research6970.Height2313.Lower6960.Prefix6969Wide.bankwideFree19) 2327 = 3771595282816918340 := by decide +kernel
  refine ⟨Research6969.TransitionBanks.rank174 228054, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

theorem wideFree20 : Research6969.TransitionSources.Free 2326 62 Research6970.Height2313.Lower6960.Prefix6969Wide.bankwideFree20 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 62 Research6970.Height2313.Lower6960.Prefix6969Wide.bankwideFree20) 2326 = 213120983302473964 := by decide +kernel
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 62 Research6970.Height2313.Lower6960.Prefix6969Wide.bankwideFree20) 2327 = 316608142830632776 := by decide +kernel
  refine ⟨Research6969.TransitionBanks.rank147 81735, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

theorem free_checked (i : Fin count) : Research6969.TransitionSources.Free 2326 (reserve i) (bank i) := by
  fin_cases i
  · exact wideFree0
  · exact wideFree1
  · exact wideFree2
  · exact wideFree3
  · exact wideFree4
  · exact wideFree5
  · exact wideFree6
  · exact wideFree7
  · exact wideFree8
  · exact wideFree9
  · exact wideFree10
  · exact wideFree11
  · exact wideFree12
  · exact wideFree13
  · exact wideFree14
  · exact wideFree15
  · exact wideFree16
  · exact wideFree17
  · exact wideFree18
  · exact wideFree19
  · exact wideFree20

theorem cutoff_fit {h : ℕ} (lo : 2326 ≤ h) (hi : h ≤ 2433) (i : Fin count) :
    cutoff h i + 2 * h * reserve i < (bank i).shape.m * 179720 := by
  have cert := free_checked i
  have hw := width_at_height _ _ _ _ _ lo (hi.trans (by decide)) cert.reserve_fit cert.width
  exact Lower6960.FreeSource.buffered_fit (bank i) 179720 h (reserve i) hw

end Computable

noncomputable section
open Finset Polynomial
open K1_14 (Jet L)
open K1_14_1 (PoleData CRTLift MarkResidues evaluated evaluated_mono evaluated_shape nodeL)
open K1_14_2 (UsesSeed toJet jetMarkHom)
open K1_14_2_2_2_1 (seedDegree jetDegree jetDegree_le)
open _root_.Lower6960 _root_.Research6969 Research6966
open Far6969RescueGeometry (Model Family word contact_at_mark)
open Lower6960.HelperSource (WidthGuard surplus gain surplus_positive width_at_height crt_avoiding_row crt_supply nonzero_of_supply cutoffCount)
open Research6970.Height2313.Lower6960.Prefix6969Helper
  (bankAt helperBank checked helper_bank_checked helperCutoff)
open Research6970.Height2313.Lower6960.Prefix6969Wide
  (count reserve bank cutoff freeShape copies Rows)
open scoped Classical

theorem helper_avoids {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : 2326 ≤ h) (hi : h ≤ 33775) (test : Research6970.Height2313.Lower6960.Prefix6969Helper.HelperTest) {G : Jet} (irr : Irreducible G)
    (seeded : UsesSeed G) (slope : test.slope ≤ G.natDegree) (seed : test.seed ≤ seedDegree G)
    (excess : G.natDegree + test.excess ≤ jetDegree G) :
    ∃ Q ∈ evaluated Crt word helperBank.shape (helperCutoff h), ¬ G ∣ Q := by
  obtain ⟨Q, inside, avoids⟩ := crt_avoiding_row Crt word (bankAt test.cap) 179720 10 test.slope test.excess test.seed
    (by omega) (by omega) (by cases test <;> decide)
    (checked test.cap).nodes (checked test.cap).moment.1 (checked test.cap).moment.2
    (by cases test <;> decide) (helper_width lo hi) (helper_surplus test lo hi) irr seeded slope seed excess
  exact ⟨Q, K1_14_1.evaluated_mono Crt word (s := (bankAt test.cap).shape) (s' := helperBank.shape)
    rfl rfl rfl (by cases test <;> decide) le_rfl inside, avoids⟩

theorem helper_nonzero {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : 2326 ≤ h) (hi : h ≤ 33775) :
    ∃ P ∈ evaluated Crt word helperBank.shape (helperCutoff h), P ≠ 0 := by
  have sup := crt_supply Crt word helperBank 179720 10 2 0 1 (by omega) (by omega) (by decide)
    helper_bank_checked.nodes helper_bank_checked.moment.1 helper_bank_checked.moment.2
    (helper_width lo hi) (helper_surplus .twoSlopes lo hi)
  exact nonzero_of_supply Crt word helperBank.shape _ (lt_of_le_of_lt (Nat.zero_le _) sup)

private theorem shape_lower_bound {G : Jet} (nz : G ≠ 0) : G.natDegree ≤ jetDegree G := by
  have coeff : ((G.coeff G.natDegree).coeff G.leadingCoeff.natDegree) ≠ 0 := by
    rw [coeff_natDegree, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr nz)
  have cap := (jetDegree_le G _).1 le_rfl _ _ coeff
  omega

theorem helper_common_caps {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : 2326 ≤ h) (hi : h ≤ 33775) {G : Jet} (irr : Irreducible G)
    (seeded : UsesSeed G) (slope : 0 < G.natDegree)
    (common : ∀ Q ∈ evaluated Crt word helperBank.shape (helperCutoff h), G ∣ Q) :
    G.natDegree = 1 ∧ 1 ≤ jetDegree G ∧ jetDegree G ≤ 7 ∧
      1 ≤ seedDegree G ∧ seedDegree G ≤ 56 ∧ (2 ≤ jetDegree G → seedDegree G ≤ 56) := by
  have sb : 1 ≤ seedDegree G := by
    obtain ⟨j, i, hs⟩ := seeded
    have ge := (K1_14_2_2_2_1.seedDegree_le G _).1 le_rfl j i
    omega
  have jb := shape_lower_bound irr.ne_zero
  have not_test (test : Research6970.Height2313.Lower6960.Prefix6969Helper.HelperTest) (a : test.slope ≤ G.natDegree)
      (b : test.seed ≤ seedDegree G) (c : G.natDegree + test.excess ≤ jetDegree G) : False := by
    obtain ⟨Q, hQ, avoid⟩ := helper_avoids Crt word lo hi test irr seeded a b c
    exact avoid (common Q hQ)
  have linear : G.natDegree = 1 := by
    by_contra! bad
    exact not_test .twoSlopes (by change 2 ≤ G.natDegree; omega) sb (by simpa [Research6970.Height2313.Lower6960.Prefix6969Helper.HelperTest.excess] using jb)
  refine ⟨linear, by omega, ?_, sb, ?_, ?_⟩
  · by_contra! bad
    exact not_test .jetBoundary (by change 1 ≤ G.natDegree; omega) sb
      (by change G.natDegree + 7 ≤ jetDegree G; omega)
  · by_contra! bad
    exact not_test .seedBoundary (by change 1 ≤ G.natDegree; omega) (by change 57 ≤ seedDegree G; omega)
      (by simpa [Research6970.Height2313.Lower6960.Prefix6969Helper.HelperTest.excess] using jb)
  · intro j
    by_contra! bad
    exact not_test .mixedBoundary (by change 1 ≤ G.natDegree; omega) (by change 57 ≤ seedDegree G; omega)
      (by change G.natDegree + 1 ≤ jetDegree G; omega)

theorem helper_not_two {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : 2326 ≤ h) (hi : h ≤ 33775) {G H : Jet} (g : Irreducible G) (i : Irreducible H)
    (cop : IsRelPrime G H) (gs : 0 < G.natDegree) (hs : 0 < H.natDegree)
    (gu : UsesSeed G) (hu : UsesSeed H)
    (allG : ∀ Q ∈ evaluated Crt word helperBank.shape (helperCutoff h), G ∣ Q)
    (allH : ∀ Q ∈ evaluated Crt word helperBank.shape (helperCutoff h), H ∣ Q) : False := by
  have supply := crt_supply Crt word helperBank 179720 10 2 0 1 (by omega) (by omega) (by decide)
    helper_bank_checked.nodes helper_bank_checked.moment.1 helper_bank_checked.moment.2
    (helper_width lo hi) (helper_surplus .twoSlopes lo hi)
  obtain ⟨P, hP, np⟩ := helper_nonzero Crt word lo hi
  have hpc (j i : ℕ) : ((P.coeff j).coeff i).totalDegree ≤ helperBank.shape.U := by
    by_cases zero : ((P.coeff j).coeff i) = 0
    · simp [zero]
    · exact (evaluated_shape Crt word hP j i zero).2.2
  exact HelperPrefix.not_two_common helperBank.shape h (cutoffCount helperBank.shape 179720 h 10)
    (by omega) (evaluated Crt word helperBank.shape) G H P g i cop gs hs gu hu np hP
    (by decide) hpc (fun _ _ _ hR => evaluated_shape Crt word hR)
    (fun W _ R hR hnR => P0_10_1.leading_bound (by omega) (by omega) Crt word helperBank.shape W R hR hnR)
    (fun _ _ _ hR j a hshift => evaluated_mono Crt word rfl rfl rfl le_rfl hshift
      (P0_10_1.evaluated_shift Crt word hR j a))
    supply allG allH

theorem free_rows {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : 2326 ≤ h) (hi : h ≤ 2433) (i : Fin count) :
    ∃ P ∈ evaluated Crt word (bank i).shape (cutoff h i), P ≠ 0 :=
  (free_checked i).row Crt word ((by decide : 0 < 2326).trans_le lo) lo (hi.trans (by decide))

theorem rows {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2326 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2433)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ)) :
    Nonempty (Rows F Crt) := by
  have hiAll : M.overhead.toNat ≤ 33775 := hi.trans (by decide)
  choose P inside nz using free_rows Crt (word M) lo hi
  obtain ⟨out⟩ := PrefixRows.prepare P freeShape copies _ _ nz
    (fun i => evaluated_shape Crt (word M) (inside i))
    (helper_nonzero Crt (word M) lo hiAll)
    (fun Q hQ => evaluated_shape Crt (word M) hQ)
    (fun _ _ g h cop => helper_not_two Crt (word M) lo hiAll
      g.1 h.1 cop g.2.1 h.2.1 g.2.2.1 h.2.2.1 g.2.2.2 h.2.2.2)
  refine ⟨⟨P, out, ?_, ?_, ?_⟩⟩
  · intro i γ mem regular
    have fit : reserve i + 1 ≤ copies i * 11 := by
      change reserve i + 1 ≤ ((reserve i + 11) / 11) * 11
      omega
    refine out.contacts i _ (RingHom.ker_isPrime _) ?_ (reserve i + 1) 11 fit ?_ ?_
    · intro van
      apply regular
      simpa only [K1_14_2.eval_toJet] using RingHom.mem_ker.mp van
    · exact contact_at_mark F Crt noPole residues (inside i) (cutoff_fit lo hi i) γ mem
    · intro H hm
      have wh := helper_width lo hiAll
      have width : helperCutoff M.overhead.toNat + 2 * M.overhead.toNat * 10 < helperBank.shape.m * 179720 :=
        FreeSource.buffered_fit helperBank 179720 _ 10 wh
      exact contact_at_mark F Crt noPole residues hm width γ mem
  · intro i
    exact Classical.choice (K1_14_2_2_1.proof _ _ (out.free_ne i) (out.free_caps i))
  · intro i
    exact Classical.choice (K1_14_2_2_1.proof _ _ (pow_ne_zero _ out.helper_ne) (out.moving_caps i))

theorem split {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2326 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2335)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ)) :
    ∃ R : Rows F Crt, R.out.exception = 1 ∨
      ∃ phys : HelperPhysicalModel.Model Crt R.out.exception,
        PrefixRows.Common (evaluated Crt (word M) helperBank.shape
          (helperCutoff M.overhead.toNat)) R.out.exception ∧
        R.out.exception.natDegree = 1 ∧
        1 ≤ jetDegree R.out.exception ∧ jetDegree R.out.exception ≤ 7 ∧
        1 ≤ seedDegree R.out.exception ∧ seedDegree R.out.exception ≤ 56 ∧
        (2 ≤ jetDegree R.out.exception → seedDegree R.out.exception ≤ 56) ∧
        jetDegree R.out.exception * 128736 - 1 ≤ RawPhysicalDegree.weight
          (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw := by
  obtain ⟨R⟩ := rows F Crt lo (hi.trans (by decide)) noPole residues
  refine ⟨R, ?_⟩
  rcases R.out.kind with unit | common
  · exact Or.inl unit
  have hiAll : M.overhead.toNat ≤ 33775 := hi.trans (by decide)
  obtain ⟨line, jd, jmax, sd, smax, nonlinear⟩ :=
    helper_common_caps Crt (word M) lo hiAll
      common.1 common.2.2.1 common.2.1 common.2.2.2
  obtain ⟨phys⟩ := HelperPhysicalModel.exists_model Crt common.1 common.2.1
  have hraw : 0 < 131071 - M.overhead.toNat := by omega
  have lower := HelperWeightCap.weight_lower phys common.1.ne_zero _ hraw
  have endpoint : 128736 ≤ 131071 - M.overhead.toNat := by omega
  have m := Nat.mul_le_mul_left (jetDegree R.out.exception) endpoint
  rw [Nat.mul_comm (jetDegree R.out.exception) (131071 - M.overhead.toNat)] at m
  rw [line] at lower
  exact Or.inr ⟨phys, common, line, jd, jmax, sd, smax, nonlinear, by omega⟩

end
end Koala6971.Band2327.Outer
