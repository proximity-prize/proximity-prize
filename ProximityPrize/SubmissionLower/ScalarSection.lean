-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
import ProximityPrize.SubmissionLower.BevelSpan
import ProximityPrize.SubmissionLower.BevelCount
import ProximityPrize.SubmissionLower.BevelLedger
import ProximityPrize.SubmissionLower.BevelSieve
import ProximityPrize.SubmissionLower.Scalar033
set_option linter.all false

set_option autoImplicit false
set_option Elab.async true
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
set_option maxRecDepth 32000
open Aster71

noncomputable section
namespace Scalar7109.Tests
open Aster71.Layers (Prior flat flat_mem flat_standard)
open Aster71.Census
open Scalar7109.Layers Scalar7109.Raw Census Finset
theorem projection_checked : trials.all checkProjection = true := by decide +kernel
private def primary0g0 : List (List Window) := [
  [⟨15,17,560,640,532723764,1,1⟩,⟨18,19,680,720,564665158,1,1⟩,⟨20,24,760,920,637562105,1,1⟩,⟨25,34,960,1320,762757296,1,1⟩,⟨35,53,1360,2080,956569706,1,1⟩,⟨54,91,2120,3600,1257774714,1,1⟩],
  [⟨12,31,440,1200,1021112347,1,1⟩,⟨32,51,1240,2000,1314885809,1,1⟩,⟨52,91,2040,3600,1762584518,1,1⟩],
  [⟨6,16,200,600,1019927375,1,1⟩,⟨17,27,640,1040,1227049696,1,1⟩,⟨28,48,1080,1880,1642329804,1,1⟩,⟨49,91,1920,3600,2271513846,1,1⟩],
  [⟨2,24,231,920,1692986203,1,1⟩,⟨25,46,960,1800,1969867854,1,1⟩,⟨47,91,1840,3600,2787632078,1,1⟩]]
private theorem primary0g0_ok : scanChunk primary false 7 3 primary0g0 = true := by decide +kernel
private def primary0g4 : List (List Window) := [
  [⟨3,47,297,1840,2820537974,1,1⟩,⟨48,91,1880,3600,3313225775,1,1⟩],
  [⟨3,91,363,3600,4597426485,1,1⟩],
  [⟨3,91,429,3600,5254446081,1,1⟩],
  [⟨4,91,495,3600,5929177623,1,1⟩]]
private theorem primary0g4_ok : scanChunk primary false 11 7 primary0g4 = true := by decide +kernel
private def primary0g8 : List (List Window) := [
  [⟨4,91,561,3600,6623407633,1,1⟩],
  [⟨4,91,627,3600,7338780433,1,1⟩],
  [⟨5,91,693,3600,8076804610,1,1⟩],
  [⟨5,91,759,3600,8838858230,1,1⟩]]
private theorem primary0g8_ok : scanChunk primary false 15 11 primary0g8 = true := by decide +kernel
private def primary0g12 : List (List Window) := [
  [⟨5,91,825,3600,9626193941,1,1⟩],
  [⟨6,91,891,3600,10439944361,1,1⟩],
  [⟨6,91,957,3600,11281127858,1,1⟩],
  [⟨6,91,1023,3600,12150654669,1,1⟩]]
private theorem primary0g12_ok : scanChunk primary false 19 15 primary0g12 = true := by decide +kernel
private def primary0g16 : List (List Window) := [
  [⟨7,91,1089,3600,13049333240,1,1⟩],
  [⟨7,91,1155,3600,13977876679,1,1⟩],
  [⟨7,91,1221,3600,14936909199,1,1⟩],
  [⟨8,91,1287,3600,15926972449,1,1⟩]]
private theorem primary0g16_ok : scanChunk primary false 23 19 primary0g16 = true := by decide +kernel
private def primary0g20 : List (List Window) := [
  [⟨8,91,1353,3600,16948531651,1,1⟩],
  [⟨8,49,1419,1920,11992432215,1,1⟩,⟨50,91,1960,3600,15317344235,1,1⟩],
  [⟨9,50,1485,1960,12793846043,1,1⟩,⟨51,91,2000,3600,16447531595,1,1⟩],
  [⟨9,50,1551,1960,13458188110,1,1⟩,⟨51,91,2000,3600,17793738818,1,1⟩]]
private theorem primary0g20_ok : scanChunk primary false 27 23 primary0g20 = true := by decide +kernel
private def primary0g24 : List (List Window) := [
  [⟨9,50,1617,1960,14135568457,1,1⟩,⟨51,91,2000,3600,19203204789,1,1⟩],
  [⟨10,91,1683,3600,22540414378,1,1⟩],
  [⟨10,91,1749,3600,23757139808,1,1⟩],
  [⟨10,91,1815,3600,25006930903,1,1⟩]]
private theorem primary0g24_ok : scanChunk primary false 31 27 primary0g24 = true := by decide +kernel
private def primary0g28 : List (List Window) := [
  [⟨11,91,1881,3600,26289825474,1,1⟩],
  [⟨11,91,1947,3600,27605825819,1,1⟩],
  [⟨11,91,2013,3600,28954901634,1,1⟩],
  [⟨12,91,2079,3600,30336992663,1,1⟩]]
private theorem primary0g28_ok : scanChunk primary false 35 31 primary0g28 = true := by decide +kernel
private def primary0g32 : List (List Window) := [
  [⟨12,91,2145,3600,31752011083,1,1⟩],
  [⟨12,91,2211,3600,33199843667,1,1⟩],
  [⟨13,91,2277,3600,34680353727,1,1⟩]]
private theorem primary0g32_ok : scanChunk primary false 38 35 primary0g32 = true := by decide +kernel
def primary0 : List (List Window) := (primary0g0++(primary0g4++(primary0g8++(primary0g12++(primary0g16++(primary0g20++(primary0g24++(primary0g28++(primary0g32++[])))))))))
private def primary1g0 : List (List Window) := [
  [⟨1,45,33,1760,1,0,0⟩],
  [⟨2,45,99,1760,1,0,0⟩],
  [⟨2,45,165,1760,1,0,0⟩],
  [⟨2,45,231,1760,1,0,0⟩]]
private theorem primary1g0_ok : scanChunk primary true 7 3 primary1g0 = true := by decide +kernel
private def primary1g4 : List (List Window) := [
  [⟨3,45,297,1760,1,0,0⟩],
  [⟨3,45,363,1760,1,0,0⟩],
  [⟨3,45,429,1760,1,0,0⟩],
  [⟨4,45,495,1760,1,0,0⟩]]
private theorem primary1g4_ok : scanChunk primary true 11 7 primary1g4 = true := by decide +kernel
private def primary1g8 : List (List Window) := [
  [⟨4,45,561,1760,1,0,0⟩],
  [⟨4,45,627,1760,1,0,0⟩],
  [⟨5,45,693,1760,1,0,0⟩],
  [⟨5,45,759,1760,1,0,0⟩]]
private theorem primary1g8_ok : scanChunk primary true 15 11 primary1g8 = true := by decide +kernel
private def primary1g12 : List (List Window) := [
  [⟨5,45,825,1760,1,0,0⟩],
  [⟨6,45,891,1760,1,0,0⟩],
  [⟨6,45,957,1760,1,0,0⟩],
  [⟨6,45,1023,1760,1,0,0⟩]]
private theorem primary1g12_ok : scanChunk primary true 19 15 primary1g12 = true := by decide +kernel
def primary1 : List (List Window) := (primary1g0++(primary1g4++(primary1g8++(primary1g12++[]))))
theorem scan_primary : scans primary primary0 primary1 = true := by
  rw [scans,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,(scanJoin primary0g0_ok (scanJoin primary0g4_ok (scanJoin primary0g8_ok (scanJoin primary0g12_ok (scanJoin primary0g16_ok (scanJoin primary0g20_ok (scanJoin primary0g24_ok (scanJoin primary0g28_ok (scanJoin primary0g32_ok (by decide +kernel))))))))))⟩,(scanJoin primary1g0_ok (scanJoin primary1g4_ok (scanJoin primary1g8_ok (scanJoin primary1g12_ok (by decide +kernel)))))⟩
private def backup0g0 : List (List Window) := [
  [⟨1,12,33,440,131398046,4,1⟩,⟨13,23,480,880,278222993,1,1⟩,⟨24,45,920,1760,392889840,1,1⟩,⟨46,89,1800,3520,555846608,1,1⟩],
  [⟨2,45,99,1760,660624618,1,1⟩,⟨46,89,1800,3520,785749822,1,1⟩],
  [⟨2,89,165,3520,1225523195,4,1⟩],
  [⟨2,89,231,3520,1530631180,4,1⟩]]
private theorem backup0g0_ok : scanChunk backup false 7 3 backup0g0 = true := by decide +kernel
private def backup0g4 : List (List Window) := [
  [⟨3,89,297,3520,1857683675,1,1⟩],
  [⟨3,89,363,3520,2210121790,4,1⟩],
  [⟨3,89,429,3520,2590784468,4,1⟩],
  [⟨4,89,495,3520,3001977605,4,1⟩]]
private theorem backup0g4_ok : scanChunk backup false 11 7 backup0g4 = true := by decide +kernel
private def backup0g8 : List (List Window) := [
  [⟨4,89,561,3520,3445543814,4,1⟩],
  [⟨4,89,627,3520,3922931915,4,1⟩],
  [⟨5,89,693,3520,4435262403,4,1⟩],
  [⟨5,89,759,3520,4983386088,4,1⟩]]
private theorem backup0g8_ok : scanChunk backup false 15 11 backup0g8 = true := by decide +kernel
private def backup0g12 : List (List Window) := [
  [⟨5,89,825,3520,5567934622,4,1⟩],
  [⟨6,89,891,3520,6189362790,5,1⟩],
  [⟨6,89,957,3520,6847983190,5,1⟩],
  [⟨6,47,1023,1840,4556334699,4,1⟩,⟨48,89,1880,3520,6317953005,1,1⟩]]
private theorem backup0g12_ok : scanChunk backup false 19 15 backup0g12 = true := by decide +kernel
private def backup0g16 : List (List Window) := [
  [⟨7,48,1089,1880,5025247043,1,1⟩,⟨49,89,1920,3520,6932252444,1,1⟩],
  [⟨7,48,1155,1880,5438537221,1,1⟩,⟨49,89,1920,3520,7577982572,1,1⟩],
  [⟨7,48,1221,1880,5868377265,1,1⟩,⟨49,89,1920,3520,8255120649,1,1⟩],
  [⟨8,48,1287,1880,6314641603,1,1⟩,⟨49,89,1920,3520,8963603136,1,1⟩]]
private theorem backup0g16_ok : scanChunk backup false 23 19 backup0g16 = true := by decide +kernel
private def backup0g20 : List (List Window) := [
  [⟨8,48,1353,1880,6777164910,1,1⟩,⟨49,89,1920,3520,9726222031,1,1⟩],
  [⟨8,48,1419,1880,7255746601,1,1⟩,⟨49,89,1920,3520,10751914812,1,1⟩],
  [⟨9,49,1485,1920,7889711026,1,1⟩,⟨50,89,1960,3520,11719679849,1,1⟩],
  [⟨9,49,1551,1920,8411417517,1,1⟩,⟨50,89,1960,3520,12861705223,1,1⟩]]
private theorem backup0g20_ok : scanChunk backup false 27 23 backup0g20 = true := by decide +kernel
private def backup0g24 : List (List Window) := [
  [⟨9,49,1617,1920,8948941555,1,1⟩,⟨50,89,1960,3520,14068762730,1,1⟩],
  [⟨10,49,1683,1920,9501977587,1,1⟩,⟨50,89,1960,3520,15341847099,1,1⟩],
  [⟨10,49,1749,1920,10070198454,6,1⟩,⟨50,89,1960,3520,16681899813,1,1⟩],
  [⟨10,49,1815,1920,10653256847,7,1⟩,⟨50,89,1960,3520,18089811561,1,1⟩]]
private theorem backup0g24_ok : scanChunk backup false 31 27 backup0g24 = true := by decide +kernel
private def backup0g28 : List (List Window) := [
  [⟨11,50,1881,1960,11468895740,7,1⟩,⟨51,89,2000,3520,19369771925,1,1⟩],
  [⟨11,50,1947,1960,12095538011,8,1⟩,⟨51,89,2000,3520,20900342007,1,1⟩],
  [⟨11,50,2013,2013,12933008137,10,1⟩,⟨51,89,2013,3520,22427680914,1,1⟩],
  [⟨12,50,2079,2079,13859794496,11,1⟩,⟨51,89,2079,3520,23707122871,1,1⟩]]
private theorem backup0g28_ok : scanChunk backup false 35 31 backup0g28 = true := by decide +kernel
def backup0 : List (List Window) := (backup0g0++(backup0g4++(backup0g8++(backup0g12++(backup0g16++(backup0g20++(backup0g24++(backup0g28++[]))))))))
private def backup1g0 : List (List Window) := [
  [⟨1,44,33,1720,1,0,0⟩],
  [⟨2,44,99,1720,1,0,0⟩],
  [⟨2,44,165,1720,1,0,0⟩],
  [⟨2,44,231,1720,1,0,0⟩]]
private theorem backup1g0_ok : scanChunk backup true 7 3 backup1g0 = true := by decide +kernel
private def backup1g4 : List (List Window) := [
  [⟨3,44,297,1720,1,0,0⟩],
  [⟨3,44,363,1720,1,0,0⟩],
  [⟨3,44,429,1720,1,0,0⟩],
  [⟨4,44,495,1720,1,0,0⟩]]
private theorem backup1g4_ok : scanChunk backup true 11 7 backup1g4 = true := by decide +kernel
private def backup1g8 : List (List Window) := [
  [⟨4,44,561,1720,1,0,0⟩],
  [⟨4,44,627,1720,1,0,0⟩],
  [⟨5,44,693,1720,1,0,0⟩],
  [⟨5,44,759,1720,1,0,0⟩]]
private theorem backup1g8_ok : scanChunk backup true 15 11 backup1g8 = true := by decide +kernel
private def backup1g12 : List (List Window) := [
  [⟨5,44,825,1720,1,0,0⟩],
  [⟨6,44,891,1720,2823800419,1,1⟩],
  [⟨6,44,957,1720,3078049561,1,1⟩]]
private theorem backup1g12_ok : scanChunk backup true 18 15 backup1g12 = true := by decide +kernel
def backup1 : List (List Window) := (backup1g0++(backup1g4++(backup1g8++(backup1g12++[]))))
theorem scan_backup : scans backup backup0 backup1 = true := by
  rw [scans,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,(scanJoin backup0g0_ok (scanJoin backup0g4_ok (scanJoin backup0g8_ok (scanJoin backup0g12_ok (scanJoin backup0g16_ok (scanJoin backup0g20_ok (scanJoin backup0g24_ok (scanJoin backup0g28_ok (by decide +kernel)))))))))⟩,(scanJoin backup1g0_ok (scanJoin backup1g4_ok (scanJoin backup1g8_ok (scanJoin backup1g12_ok (by decide +kernel)))))⟩
private def corner0g0 : List (List Window) := [
  [⟨1,11,33,400,174156971,1,1⟩,⟨12,21,440,800,205387778,1,1⟩,⟨22,41,840,1600,290085427,1,1⟩,⟨42,82,1640,3240,413251202,1,1⟩],
  [⟨2,82,99,3240,701634559,1,1⟩],
  [⟨2,82,165,3240,924424056,1,1⟩],
  [⟨2,82,231,3240,1166939444,1,1⟩]]
private theorem corner0g0_ok : scanChunk corner false 7 3 corner0g0 = true := by decide +kernel
private def corner0g4 : List (List Window) := [
  [⟨3,82,297,3240,1433237750,1,1⟩],
  [⟨3,82,363,3240,1726506828,1,1⟩],
  [⟨3,82,429,3240,2049197049,1,1⟩],
  [⟨4,82,495,3240,2403148440,4,1⟩]]
private theorem corner0g4_ok : scanChunk corner false 11 7 corner0g4 = true := by decide +kernel
private def corner0g8 : List (List Window) := [
  [⟨4,82,561,3240,2789711253,4,1⟩],
  [⟨4,82,627,3240,3209852340,4,1⟩],
  [⟨5,82,693,3240,3664243504,4,1⟩],
  [⟨5,82,759,3240,4153331834,4,1⟩]]
private theorem corner0g8_ok : scanChunk corner false 15 11 corner0g8 = true := by decide +kernel
private def corner0g12 : List (List Window) := [
  [⟨5,82,825,3240,4677394079,4,1⟩],
  [⟨6,82,891,3240,5236577915,4,1⟩],
  [⟨6,82,957,3240,5830932908,5,1⟩],
  [⟨6,82,1023,3240,6460433611,5,1⟩]]
private theorem corner0g12_ok : scanChunk corner false 19 15 corner0g12 = true := by decide +kernel
private def corner0g16 : List (List Window) := [
  [⟨7,82,1089,3240,7124996745,5,1⟩],
  [⟨7,82,1155,3240,7824493996,5,1⟩],
  [⟨7,82,1221,3240,8558761553,5,1⟩],
  [⟨8,82,1287,3240,9327607258,5,1⟩]]
private theorem corner0g16_ok : scanChunk corner false 23 19 corner0g16 = true := by decide +kernel
private def corner0g20 : List (List Window) := [
  [⟨8,82,1353,3240,10130815977,6,1⟩],
  [⟨8,82,1419,3240,10968153652,6,1⟩],
  [⟨9,82,1485,3240,11839370380,6,1⟩],
  [⟨9,82,1551,3240,12744202759,6,1⟩]]
private theorem corner0g20_ok : scanChunk corner false 27 23 corner0g20 = true := by decide +kernel
private def corner0g24 : List (List Window) := [
  [⟨9,82,1617,3240,13682375684,7,1⟩],
  [⟨10,82,1683,3240,14653603726,7,1⟩],
  [⟨10,82,1749,3240,15657592192,7,1⟩],
  [⟨10,82,1815,3240,16694037947,8,1⟩]]
private theorem corner0g24_ok : scanChunk corner false 31 27 corner0g24 = true := by decide +kernel
private def corner0g28 : List (List Window) := [
  [⟨11,82,1881,3240,17762630049,8,1⟩],
  [⟨11,82,1947,3240,18863050236,9,1⟩],
  [⟨11,82,2013,3240,19994973303,10,1⟩]]
private theorem corner0g28_ok : scanChunk corner false 34 31 corner0g28 = true := by decide +kernel
def corner0 : List (List Window) := (corner0g0++(corner0g4++(corner0g8++(corner0g12++(corner0g16++(corner0g20++(corner0g24++(corner0g28++[]))))))))
private def corner1g0 : List (List Window) := [
  [⟨1,41,33,1600,1,0,0⟩],
  [⟨2,41,99,1600,1,0,0⟩],
  [⟨2,41,165,1600,1,0,0⟩],
  [⟨2,41,231,1600,1,0,0⟩]]
private theorem corner1g0_ok : scanChunk corner true 7 3 corner1g0 = true := by decide +kernel
private def corner1g4 : List (List Window) := [
  [⟨3,41,297,1600,1,0,0⟩],
  [⟨3,41,363,1600,1,0,0⟩],
  [⟨3,41,429,1600,1,0,0⟩],
  [⟨4,41,495,1600,1,0,0⟩]]
private theorem corner1g4_ok : scanChunk corner true 11 7 corner1g4 = true := by decide +kernel
private def corner1g8 : List (List Window) := [
  [⟨4,41,561,1600,1,0,0⟩],
  [⟨4,41,627,1600,1,0,0⟩],
  [⟨5,41,693,1600,1691177285,1,1⟩],
  [⟨5,41,759,1600,1882232343,1,1⟩]]
private theorem corner1g8_ok : scanChunk corner true 15 11 corner1g8 = true := by decide +kernel
private def corner1g12 : List (List Window) := [
  [⟨5,41,825,1600,2083690197,1,1⟩],
  [⟨6,41,891,1600,2295623269,1,1⟩]]
private theorem corner1g12_ok : scanChunk corner true 17 15 corner1g12 = true := by decide +kernel
def corner1 : List (List Window) := (corner1g0++(corner1g4++(corner1g8++(corner1g12++[]))))
theorem scan_corner : scans corner corner0 corner1 = true := by
  rw [scans,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,(scanJoin corner0g0_ok (scanJoin corner0g4_ok (scanJoin corner0g8_ok (scanJoin corner0g12_ok (scanJoin corner0g16_ok (scanJoin corner0g20_ok (scanJoin corner0g24_ok (scanJoin corner0g28_ok (by decide +kernel)))))))))⟩,(scanJoin corner1g0_ok (scanJoin corner1g4_ok (scanJoin corner1g8_ok (scanJoin corner1g12_ok (by decide +kernel)))))⟩

theorem complete : Complete := by
  intro W hw
  have hi := hw
  simp [trials] at hi
  rcases hi with rfl|rfl|rfl
  · exact verify_trial projection_checked hw scan_primary
  · exact verify_trial projection_checked hw scan_backup
  · exact verify_trial projection_checked hw scan_corner

end Scalar7109.Tests
end

open Aster71

section

noncomputable section
namespace Scalar7109.Biv
open Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

theorem trunc_columns (hd : 0<d) (a w n : ℕ) :
    Contact.columns a w w d n=Contact.columns (min a (n/d)) w w d n := by
  unfold Contact.columns
  symm
  refine sum_subset ?_ ?_
  · intro x hx
    obtain ⟨h₁,h₂⟩ := Contact.entry.mp hx
    exact Contact.entry.mpr ⟨h₁.trans (min_le_left _ _),h₂⟩
  intro x hx he
  obtain ⟨h₁,h₂⟩ := Contact.entry.mp hx
  apply Nat.sub_eq_zero_of_le
  by_contra! h
  apply he
  exact Contact.entry.mpr ⟨le_min h₁ ((Nat.le_div_iff_mul_le hd).mpr (by
    rw [mul_comm];exact h.le)),h₂⟩

def columnsFast (a w d n : ℕ) :=
  let k := min a (n/d)
  n*massFast k w-d*degFast k w

theorem columns_fast (hd : 0<d) (ha : w≤a) (hw : d*w≤n) :
    Contact.columns a w w d n=columnsFast a w d n := by
  have hh := (Nat.le_div_iff_mul_le hd).mpr (show w*d≤n by rw [mul_comm];exact hw)
  rw [trunc_columns hd,linear_fast (le_min ha hh)
    (show d*min a (n/d)≤n from (Nat.mul_le_mul_left d (min_le_right _ _)).trans
      (Nat.mul_div_le n d))]
  rfl

theorem sources : Contact.TwoSurpluses := by
  constructor
  · rewrite [primary_cost,linear_fast (by decide) (by decide)]
    decide +kernel
  rewrite [reserve_cost,linear_fast (by decide) (by decide)]
  decide +kernel

end Scalar7109.Biv
end
end

section
noncomputable section
namespace Aster71.Bevel.Flat
open Aster71.Bevel Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {Y₀ : ℕ}

structure Plain (a w z p Y₀ m : ℕ) : Prop extends Fit a w z p Y₀ where
  third_full : w ≤ z
  pair_full : w ≤ p
  bound : 3*m+5*Y₀ ≤ 3*a+w

/-- Truncation only has to bound the effective gain, up to the remaining demand. -/
theorem edge_plain {A B C D T P W Z₀ J : ℕ}
    (hJ : J=C+2*D) (hS : B+2*C+3*D+s=W)
    (hA : T = min A s)
    (hw : 0 < m → 3*(m+s)+8*J ≤ 4*W)
    (hp : W ≤ P) (hz : W ≤ Z₀) :
    m-Tickets.pairedGain A B C s (Z₀-D) (P-(C+D)) = m-edge T (Z₀-D) := by
  rcases Nat.eq_zero_or_pos m with he|he
  · simp [he]
  let U := min m (edge T (Z₀-D))
  have h₁ : U ≤ m := min_le_left ..
  have h₂ : U ≤ 3*T := (min_le_right ..).trans (min_le_left ..)
  have h₃ := hw he
  have h₄ : U ≤ Tickets.pairedGain A B C s (Z₀-D) (P-(C+D)) := by
    have h₀ : U+2*J ≤ W := by omega
    unfold Tickets.pairedGain Tickets.gain Tickets.limit
    dsimp only
    repeat' first | apply le_min | rw [Nat.le_div_iff_mul_le (by decide)]
    all_goals omega
  have h₅ : Tickets.pairedGain A B C s (Z₀-D) (P-(C+D)) ≤ edge T (Z₀-D) := by
    let e := min (Z₀-D) (P-(C+D))
    have he : Tickets.pairedGain A B C s (Z₀-D) (P-(C+D)) ≤ Tickets.gain A B C s e := min_le_left ..
    have ht : Tickets.gain A B C s e ≤ edge T e := by
      rw [hA]
      rcases le_total A s with h|h
      · rw [min_eq_left h]
        exact min_le_left ..
      rw [min_eq_right h]
      exact (min_le_right ..).trans ((min_le_left ..).trans (min_le_left ..))
    refine (he.trans ht).trans ?_
    exact min_le_min le_rfl (Nat.add_le_add_left (min_le_left ..) _)
  unfold U at h₄
  omega

theorem wide_split (hn : h+3*q ≤ 3*n) (e : ℕ) :
    (∑ s ∈ range n,(h-level e s)) =
      (∑ s ∈ range n,spent e q h s) + rowGain e h q := by
  have ha := row_split (show h ≤ n+h by omega) (show q ≤ n+h by omega) e
  rw [sum_range_add,sum_range_add] at ha
  have hl : (∑ s ∈ range h, (h-level e (n+s))) = 0 := by
    refine sum_eq_zero fun s _ => ?_
    unfold level;omega
  have hr : (∑ s ∈ range h,spent e q h (n+s)) = 0 := by
    refine sum_eq_zero fun s _ => ?_
    unfold spent level
    split <;> omega
  rwa [hl,hr,add_zero,add_zero] at ha

theorem on_row (h : Plain a w z p Y₀ m) (hi : i < Y₀) (hj : j < Y₀-i)
    (hd : d < j/2+1) (hs : s < w+d-2*j+1)
    (ht : t ≤ a-w-i+s+j)
    (ht' : min (a-w-i+s+j-t) s = q) :
    Tickets.Joint.fee w z p (m-t) (a-w-i+s+j-t) (w+d-2*j-s) (j-2*d) d =
      height a w i j m - (s+edge q (z-d)) := by
  have ha := h.tall
  have hw := h.narrow
  have h₀ := h.bound
  have h₁ := h.pair_full
  have h₂ := h.third_full
  have hm : w+d-2*j-s+2*(j-2*d)+3*d+s=w := by omega
  have hs' : w-(w+d-2*j-s+2*(j-2*d)+3*d)=s := by omega
  rw [Tickets.Joint.fee,Tickets.Joint.saved,hs',←Nat.sub_sub]
  rw [edge_plain (W:=w) (P:=p) (Z₀:=z) (J:=j) (by omega) hm ht'.symm
    (by omega) h₁ h₂]
  unfold height
  omega

theorem release_eq (h : Plain a w z p Y₀ m) (hi : i < Y₀) (hj : j < Y₀-i)
    (hd : d < j/2+1) (hs : s < w+d-2*j+1) :
    Hinge.charge w z p m (point a w i j d s) = height a w i j m - ridge (z-d) s := by
  have hh := on_row h hi hj hd hs (t:=0) (q:=s) (by omega) (by omega)
  simp only [Nat.sub_zero] at hh
  exact hh

theorem take_eq (h : Plain a w z p Y₀ m) (hi : i < Y₀) (hj : j < Y₀-i)
    (hd : d < j/2+1) (hs : s < w+d-2*j+1) :
    paid a w z p Y₀ m (point a w i j d s) =
      if Y₀-i-j ≤ s then height a w i j m - ((Y₀-i-j)+ridge (z-d) (s-(Y₀-i-j))) else 0 := by
  have ha := h.tall
  have hw := h.narrow
  simp only [paid,kept_iff h.toFit hi hj hd hs]
  split
  next hv =>
    have hdg := (info h.toFit hi hj hd hs).1
    let r := offset (a+w-Y₀) (a-i)
    have hr : a-w-i+s+j-r=s-(Y₀-i-j) := by unfold r offset;omega
    rw [charge,hdg]
    have hh := on_row h hi hj hd hs (t:=r) (q:=s-(Y₀-i-j)) (by unfold r offset;omega)
      (by omega)
    unfold ridge
    rw [←add_assoc,Nat.add_sub_of_le hv]
    exact hh
  rfl

theorem point_sum (h : Plain a w z p Y₀ m) (hi : i < Y₀) (hj : j < Y₀-i)
    (hd : d < j/2+1) :
    (∑ s ∈ range (w+d-2*j+1), Hinge.charge w z p m (point a w i j d s)) =
      (∑ s ∈ range (w+d-2*j+1), paid a w z p Y₀ m (point a w i j d s)) +
        rowGain (z-d) (height a w i j m) (Y₀-i-j) := by
  have hh := h.bound
  have hw := h.narrow
  have he := wide_split (n:=w+d-2*j+1) (h:=height a w i j m) (q:=Y₀-i-j)
    (by unfold height;omega) (z-d)
  refine (sum_congr rfl fun s hs => release_eq h hi hj hd (mem_range.mp hs)).trans
    (he.trans (congrArg (fun n => n+rowGain (z-d) (height a w i j m) (Y₀-i-j)) ?_))
  exact sum_congr rfl fun s hs => (take_eq h hi hj hd (mem_range.mp hs)).symm

theorem displayed (h : Plain a w z p Y₀ m) :
    (∑ x ∈ (board w Y₀).image (display a w), Hinge.charge w z p m x) =
      (∑ x ∈ (board w Y₀).image (display a w), paid a w z p Y₀ m x) +
      savings a w z Y₀ m := by
  rw [sum_image (display_inj h.toFit),sum_image (display_inj h.toFit)]
  unfold board savings
  simp only [sum_sigma,display]
  rw [←sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [←sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [←sum_add_distrib]
  exact sum_congr rfl fun d hd => point_sum h (mem_range.mp hi) (mem_range.mp hj) (mem_range.mp hd)

/-- Identity for the full top-degree correction. The two sides use the same
basis outside the listed rows. -/
theorem charge_sum (h : Plain a w z p Y₀ m) :
    (∑ x ∈ Hinge.pool a w z p,Hinge.charge w z p m x) =
      bill a w z p (a+w-Y₀) m + savings a w z Y₀ m := by
  have hs : tiles a w z p (a+w-Y₀) ⊆ Hinge.pool a w z p := by
    rw [tiles];exact filter_subset _ _
  have hp : ∑ x ∈ Hinge.pool a w z p,paid a w z p Y₀ m x = bill a w z p (a+w-Y₀) m := by
    rw [←sum_subset hs (f:=paid a w z p Y₀ m) (fun x _ hx => by rw [paid,if_neg hx])]
    exact sum_congr rfl fun x hx => by rw [paid,if_pos hx]
  have hv := board_inside h.toFit
  rw [←hp,←sum_sdiff hv,←sum_sdiff hv (f:=paid a w z p Y₀ m),displayed h,add_assoc]
  exact congrArg (fun n => n+_) (sum_congr rfl fun x hx => off_board h.toFit
    (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2)

end Aster71.Bevel.Flat
end
end
