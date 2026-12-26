-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
import ProximityPrize.SubmissionLower.BevelSpan
import ProximityPrize.SubmissionLower.BevelCount
import ProximityPrize.SubmissionLower.BevelLedger
import ProximityPrize.SubmissionLower.BevelSieve
import ProximityPrize.SubmissionLower.Scalar033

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
  [⟨15,19,560,720,567205862,1,1⟩,⟨20,55,760,2160,979120638,1,1⟩,⟨56,90,2200,3560,1256396771,1,1⟩],
  [⟨12,31,440,1200,1025699321,1,1⟩,⟨32,90,1240,3560,1760605824,1,1⟩],
  [⟨6,16,200,600,1024508409,1,1⟩,⟨17,90,640,3560,2268833949,1,1⟩],
  [⟨2,24,231,920,1700563777,1,1⟩,⟨25,90,960,3560,2784109264,1,1⟩]]
private theorem primary0g0_ok : scanChunk primary false 7 3 primary0g0 = true := by decide +kernel
private def primary0g4 : List (List Window) := [
  [⟨3,46,297,1800,2802242564,1,1⟩,⟨47,90,1840,3560,3308679721,1,1⟩],
  [⟨3,90,363,3560,4590518149,1,1⟩],
  [⟨3,90,429,3560,5245759709,1,1⟩],
  [⟨4,90,495,3560,5918379063,1,1⟩]]
private theorem primary0g4_ok : scanChunk primary false 11 7 primary0g4 = true := by decide +kernel
private def primary0g8 : List (List Window) := [
  [⟨4,90,561,3560,6610130051,1,1⟩],
  [⟨4,90,627,3560,7322627819,1,1⟩],
  [⟨5,90,693,3560,8057355204,1,1⟩],
  [⟨5,90,759,3560,8815667790,1,1⟩]]
private theorem primary0g8_ok : scanChunk primary false 15 11 primary0g8 = true := by decide +kernel
private def primary0g12 : List (List Window) := [
  [⟨5,90,825,3560,9598798815,1,1⟩],
  [⟨6,90,891,3560,10407864321,1,1⟩],
  [⟨6,90,957,3560,11243868687,1,1⟩],
  [⟨6,90,1023,3560,12107710471,1,1⟩]]
private theorem primary0g12_ok : scanChunk primary false 19 15 primary0g12 = true := by decide +kernel
private def primary0g16 : List (List Window) := [
  [⟨7,90,1089,3560,13000188502,1,1⟩],
  [⟨7,90,1155,3560,13922008068,1,1⟩],
  [⟨7,90,1221,3560,14873787121,1,1⟩],
  [⟨8,90,1287,3560,15856062382,1,1⟩]]
private theorem primary0g16_ok : scanChunk primary false 23 19 primary0g16 = true := by decide +kernel
private def primary0g20 : List (List Window) := [
  [⟨8,90,1353,3560,16869295272,1,1⟩],
  [⟨8,49,1419,1920,12034277444,1,1⟩,⟨50,90,1960,3560,15242379307,1,1⟩],
  [⟨9,49,1485,1920,12676641446,1,1⟩,⟨50,90,1960,3560,16529635988,1,1⟩],
  [⟨9,49,1551,1920,13331601336,1,1⟩,⟨50,90,1960,3560,17878788908,1,1⟩]]
private theorem primary0g20_ok : scanChunk primary false 27 23 primary0g20 = true := by decide +kernel
private def primary0g24 : List (List Window) := [
  [⟨9,49,1617,1920,13999124250,1,1⟩,⟨50,90,1960,3560,19291013580,1,1⟩],
  [⟨10,90,1683,3560,22411395992,1,1⟩],
  [⟨10,90,1749,3560,23616527756,1,1⟩],
  [⟨10,90,1815,3560,24854178759,1,1⟩]]
private theorem primary0g24_ok : scanChunk primary false 31 27 primary0g24 = true := by decide +kernel
private def primary0g28 : List (List Window) := [
  [⟨11,90,1881,3560,26124386957,1,1⟩],
  [⟨11,90,1947,3560,27427154890,1,1⟩],
  [⟨11,90,2013,3560,28762452548,1,1⟩],
  [⟨12,90,2079,3560,30130219980,1,1⟩]]
private theorem primary0g28_ok : scanChunk primary false 35 31 primary0g28 = true := by decide +kernel
private def primary0g32 : List (List Window) := [
  [⟨12,90,2145,3560,31530369653,1,1⟩],
  [⟨12,90,2211,3560,32962788579,1,1⟩],
  [⟨13,90,2277,3560,34427340245,1,1⟩]]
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
  [⟨1,11,33,400,125385420,5,5⟩,⟨12,88,440,3480,552667592,5,5⟩],
  [⟨2,45,99,1760,660624618,5,5⟩,⟨46,88,1800,3480,781174259,5,5⟩],
  [⟨2,88,165,3480,1218175509,5,5⟩],
  [⟨2,88,231,3480,1521108510,5,5⟩]]
private theorem backup0g0_ok : scanChunk backup false 7 3 backup0g0 = true := by decide +kernel
private def backup0g4 : List (List Window) := [
  [⟨3,88,297,3480,1845635340,5,5⟩],
  [⟨3,88,363,3480,2195150208,5,5⟩],
  [⟨3,88,429,3480,2572456689,5,5⟩],
  [⟨4,88,495,3480,2979834983,5,6⟩]]
private theorem backup0g4_ok : scanChunk backup false 11 7 backup0g4 = true := by decide +kernel
private def backup0g8 : List (List Window) := [
  [⟨4,88,561,3480,3419109696,5,6⟩],
  [⟨4,88,627,3480,3891717475,5,7⟩],
  [⟨5,88,693,3480,4398770893,5,8⟩],
  [⟨5,88,759,3480,4941115834,5,9⟩]]
private theorem backup0g8_ok : scanChunk backup false 15 11 backup0g8 = true := by decide +kernel
private def backup0g12 : List (List Window) := [
  [⟨5,88,825,3480,5519381059,5,10⟩],
  [⟨6,88,891,3480,6134019802,5,11⟩],
  [⟨6,88,957,3480,6785343948,5,12⟩],
  [⟨6,47,1023,1840,4556334699,5,8⟩,⟨48,88,1880,3480,6258958705,8,12⟩]]
private theorem backup0g12_ok : scanChunk backup false 19 15 backup0g12 = true := by decide +kernel
private def backup0g16 : List (List Window) := [
  [⟨7,47,1089,1840,4944930729,5,9⟩,⟨48,88,1880,3480,6866298429,9,12⟩],
  [⟨7,47,1155,1840,5349646127,5,9⟩,⟨48,88,1880,3480,7504644376,9,12⟩],
  [⟨7,47,1221,1840,5770396130,5,10⟩,⟨48,88,1880,3480,8173973949,10,12⟩],
  [⟨8,48,1287,1880,6314641603,5,11⟩,⟨49,88,1920,3480,8874223703,11,12⟩]]
private theorem backup0g16_ok : scanChunk backup false 23 19 backup0g16 = true := by decide +kernel
private def backup0g20 : List (List Window) := [
  [⟨8,48,1353,1880,6777164910,6,11⟩,⟨49,88,1920,3480,9627954405,12,12⟩],
  [⟨8,48,1419,1880,7255746601,6,12⟩,⟨49,88,1920,3480,10641956943,12,12⟩],
  [⟨9,48,1485,1880,7750154585,6,12⟩,⟨49,88,1920,3480,11718662529,12,12⟩],
  [⟨9,48,1551,1880,8260128391,7,12⟩,⟨49,88,1920,3480,12859173463,12,12⟩]]
private theorem backup0g20_ok : scanChunk backup false 27 23 backup0g20 = true := by decide +kernel
private def backup0g24 : List (List Window) := [
  [⟨9,48,1617,1880,8785381761,7,12⟩,⟨49,88,1920,3480,14064532526,12,12⟩],
  [⟨10,49,1683,1920,9501977587,8,12⟩,⟨50,88,1960,3480,15178432480,12,12⟩],
  [⟨10,49,1749,1920,10070198454,8,12⟩,⟨50,88,1960,3480,16502670431,12,12⟩],
  [⟨10,49,1815,1920,10653256847,9,12⟩,⟨50,88,1960,3480,17893863607,12,12⟩]]
private theorem backup0g24_ok : scanChunk backup false 31 27 backup0g24 = true := by decide +kernel
private def backup0g28 : List (List Window) := [
  [⟨11,49,1881,1920,11250786484,10,12⟩,⟨50,88,1960,3480,19352836190,12,12⟩],
  [⟨11,49,1947,1947,11956555688,10,12⟩,⟨50,88,1960,3480,20880365781,12,12⟩],
  [⟨11,49,2013,2013,12832599573,11,12⟩,⟨50,88,2013,3480,22179311976,12,12⟩],
  [⟨12,50,2079,2079,13859794496,12,12⟩,⟨51,88,2079,3480,23442812498,12,12⟩]]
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
  [⟨6,44,891,1720,2823800419,5,6⟩],
  [⟨6,44,957,1720,3078049561,5,7⟩]]
private theorem backup1g12_ok : scanChunk backup true 18 15 backup1g12 = true := by decide +kernel
def backup1 : List (List Window) := (backup1g0++(backup1g4++(backup1g8++(backup1g12++[]))))
theorem scan_backup : scans backup backup0 backup1 = true := by
  rw [scans,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,(scanJoin backup0g0_ok (scanJoin backup0g4_ok (scanJoin backup0g8_ok (scanJoin backup0g12_ok (scanJoin backup0g16_ok (scanJoin backup0g20_ok (scanJoin backup0g24_ok (scanJoin backup0g28_ok (by decide +kernel)))))))))⟩,(scanJoin backup1g0_ok (scanJoin backup1g4_ok (scanJoin backup1g8_ok (scanJoin backup1g12_ok (by decide +kernel)))))⟩
private def corner0g0 : List (List Window) := [
  [⟨1,11,33,400,172810151,5,5⟩,⟨12,81,440,3200,407524691,5,5⟩],
  [⟨2,81,99,3200,691960725,5,5⟩],
  [⟨2,81,165,3200,911757192,5,5⟩],
  [⟨2,81,231,3200,1151059756,5,5⟩]]
private theorem corner0g0_ok : scanChunk corner false 7 3 corner0g0 = true := by decide +kernel
private def corner0g4 : List (List Window) := [
  [⟨3,81,297,3200,1413873025,5,5⟩],
  [⟨3,81,363,3200,1703340953,5,6⟩],
  [⟨3,81,429,3200,2021877720,5,6⟩],
  [⟨4,81,495,3200,2371293997,5,7⟩]]
private theorem corner0g4_ok : scanChunk corner false 11 7 corner0g4 = true := by decide +kernel
private def corner0g8 : List (List Window) := [
  [⟨4,81,561,3200,2752916542,5,8⟩],
  [⟨4,81,627,3200,3167693554,5,9⟩],
  [⟨5,81,693,3200,3616282092,5,11⟩],
  [⟨5,81,759,3200,4099117578,5,12⟩]]
private theorem corner0g8_ok : scanChunk corner false 15 11 corner0g8 = true := by decide +kernel
private def corner0g12 : List (List Window) := [
  [⟨5,81,825,3200,4616467494,5,12⟩],
  [⟨6,81,891,3200,5168472095,5,12⟩],
  [⟨6,81,957,3200,5755174941,5,12⟩],
  [⟨6,81,1023,3200,6376545655,5,12⟩]]
private theorem corner0g12_ok : scanChunk corner false 19 15 corner0g12 = true := by decide +kernel
private def corner0g16 : List (List Window) := [
  [⟨7,81,1089,3200,7032496847,6,12⟩],
  [⟨7,81,1155,3200,7722896705,6,12⟩],
  [⟨7,81,1221,3200,8447578391,6,12⟩],
  [⟨8,81,1287,3200,9206347064,7,12⟩]]
private theorem corner0g16_ok : scanChunk corner false 23 19 corner0g16 = true := by decide +kernel
private def corner0g20 : List (List Window) := [
  [⟨8,81,1353,3200,9998985162,7,12⟩],
  [⟨8,81,1419,3200,10825256385,8,12⟩],
  [⟨9,81,1485,3200,11684908724,9,12⟩],
  [⟨9,81,1551,3200,12577676756,9,12⟩]]
private theorem corner0g20_ok : scanChunk corner false 27 23 corner0g20 = true := by decide +kernel
private def corner0g24 : List (List Window) := [
  [⟨9,81,1617,3200,13503283410,10,12⟩],
  [⟨10,81,1683,3200,14461441319,11,12⟩],
  [⟨10,81,1749,3200,15451853858,12,12⟩],
  [⟨10,81,1815,3200,16474215951,12,12⟩]]
private theorem corner0g24_ok : scanChunk corner false 31 27 corner0g24 = true := by decide +kernel
private def corner0g28 : List (List Window) := [
  [⟨11,81,1881,3200,17528214686,12,12⟩],
  [⟨11,81,1947,3200,18613529795,12,12⟩],
  [⟨11,81,2013,3200,19729834016,12,12⟩]]
private theorem corner0g28_ok : scanChunk corner false 34 31 corner0g28 = true := by decide +kernel
def corner0 : List (List Window) := (corner0g0++(corner0g4++(corner0g8++(corner0g12++(corner0g16++(corner0g20++(corner0g24++(corner0g28++[]))))))))
private def corner1g0 : List (List Window) := [
  [⟨1,40,33,1560,1,0,0⟩],
  [⟨2,40,99,1560,1,0,0⟩],
  [⟨2,40,165,1560,1,0,0⟩],
  [⟨2,40,231,1560,1,0,0⟩]]
private theorem corner1g0_ok : scanChunk corner true 7 3 corner1g0 = true := by decide +kernel
private def corner1g4 : List (List Window) := [
  [⟨3,40,297,1560,1,0,0⟩],
  [⟨3,40,363,1560,1,0,0⟩],
  [⟨3,40,429,1560,1,0,0⟩],
  [⟨4,40,495,1560,1,0,0⟩]]
private theorem corner1g4_ok : scanChunk corner true 11 7 corner1g4 = true := by decide +kernel
private def corner1g8 : List (List Window) := [
  [⟨4,40,561,1560,1,0,0⟩],
  [⟨4,40,627,1560,1,0,0⟩],
  [⟨5,40,693,1560,1654381315,5,6⟩],
  [⟨5,40,759,1560,1840792701,5,7⟩]]
private theorem corner1g8_ok : scanChunk corner true 15 11 corner1g8 = true := by decide +kernel
private def corner1g12 : List (List Window) := [
  [⟨5,40,825,1560,2037268857,5,7⟩],
  [⟨6,40,891,1560,2243873494,5,8⟩]]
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
