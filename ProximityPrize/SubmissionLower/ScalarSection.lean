-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
import ProximityPrize.SubmissionLower.BevelSpan
import ProximityPrize.SubmissionLower.BevelCount
import ProximityPrize.SubmissionLower.BevelLedger
import ProximityPrize.SubmissionLower.BevelSieve
import ProximityPrize.SubmissionLower.Scalar033
set_option linter.all false

set_option autoImplicit false
set_option Elab.async false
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
  [⟨16,33,600,1280,742927292,1,1⟩,⟨34,92,1320,3640,1250859881,1,1⟩],
  [⟨12,32,440,1240,1026379824,1,1⟩,⟨33,92,1280,3640,1752997462,1,1⟩],
  [⟨6,11,200,400,463513329,1,1⟩,⟨12,92,440,3640,2259400609,1,1⟩],
  [⟨2,32,231,1240,1936289517,1,1⟩,⟨33,92,1280,3640,2773185363,1,1⟩]]
private theorem primary0g0_ok : scanChunk primary false 7 3 primary0g0 = true := by decide +kernel
private def primary0g4 : List (List Window) := [
  [⟨3,71,297,2800,3444321555,1,1⟩,⟨72,92,2840,3640,3296685758,1,1⟩],
  [⟨3,90,363,3560,4523137135,1,1⟩,⟨91,92,3600,3640,3831909954,1,1⟩],
  [⟨3,92,429,3640,5230768618,1,1⟩],
  [⟨4,92,495,3640,5904166124,1,1⟩]]
private theorem primary0g4_ok : scanChunk primary false 11 7 primary0g4 = true := by decide +kernel
private def primary0g8 : List (List Window) := [
  [⟨4,92,561,3640,6597536405,1,1⟩],
  [⟨4,92,627,3640,7312558173,1,1⟩],
  [⟨5,92,693,3640,8050769411,1,1⟩],
  [⟨5,92,759,3640,8813572844,1,1⟩]]
private theorem primary0g8_ok : scanChunk primary false 15 11 primary0g8 = true := by decide +kernel
private def primary0g12 : List (List Window) := [
  [⟨5,92,825,3640,9602241379,1,1⟩],
  [⟨6,92,891,3640,10417923885,1,1⟩],
  [⟨6,92,957,3640,11261651394,1,1⟩],
  [⟨6,92,1023,3640,12134343640,1,1⟩]]
private theorem primary0g12_ok : scanChunk primary false 19 15 primary0g12 = true := by decide +kernel
private def primary0g16 : List (List Window) := [
  [⟨7,92,1089,3640,13036815822,1,1⟩],
  [⟨7,92,1155,3640,13969785454,1,1⟩],
  [⟨7,92,1221,3640,14933879181,1,1⟩],
  [⟨8,92,1287,3640,15929639448,1,1⟩]]
private theorem primary0g16_ok : scanChunk primary false 23 19 primary0g16 = true := by decide +kernel
private def primary0g20 : List (List Window) := [
  [⟨8,89,1353,3520,16574550105,1,1⟩,⟨90,92,3560,3640,14201612578,1,1⟩],
  [⟨8,85,1419,3360,17050101976,1,1⟩,⟨86,92,3400,3640,15089690829,1,1⟩],
  [⟨9,85,1485,3360,18068063059,1,1⟩,⟨86,92,3400,3640,16005281676,1,1⟩],
  [⟨9,81,1551,3200,18471192804,1,1⟩,⟨82,92,3240,3640,16948608682,1,1⟩]]
private theorem primary0g20_ok : scanChunk primary false 27 23 primary0g20 = true := by decide +kernel
private def primary0g24 : List (List Window) := [
  [⟨9,84,1617,3320,20020611504,1,1⟩,⟨85,92,3360,3640,17919849120,1,1⟩],
  [⟨10,92,1683,3640,22590523756,1,1⟩],
  [⟨10,92,1749,3640,23817337365,1,1⟩],
  [⟨10,92,1815,3640,25077829597,1,1⟩]]
private theorem primary0g24_ok : scanChunk primary false 31 27 primary0g24 = true := by decide +kernel
private def primary0g28 : List (List Window) := [
  [⟨11,92,1881,3640,26372034223,1,1⟩],
  [⟨11,92,1947,3640,27699949572,1,1⟩],
  [⟨11,92,2013,3640,29061541492,1,1⟩],
  [⟨12,92,2079,3640,30456746041,1,1⟩]]
private theorem primary0g28_ok : scanChunk primary false 35 31 primary0g28 = true := by decide +kernel
private def primary0g32 : List (List Window) := [
  [⟨12,92,2145,3640,31885471903,1,1⟩],
  [⟨12,92,2211,3640,33347602575,1,1⟩],
  [⟨13,92,2277,3640,34842998330,1,1⟩],
  [⟨13,92,2343,3640,36371497977,1,1⟩]]
private theorem primary0g32_ok : scanChunk primary false 39 35 primary0g32 = true := by decide +kernel
def primary0 : List (List Window) := (primary0g0++(primary0g4++(primary0g8++(primary0g12++(primary0g16++(primary0g20++(primary0g24++(primary0g28++(primary0g32++[])))))))))
private def primary1g0 : List (List Window) := [
  [⟨1,46,0,0,1,0,0⟩],
  [⟨2,46,0,0,1,0,0⟩],
  [⟨2,46,0,0,1,0,0⟩],
  [⟨2,46,0,0,1,0,0⟩]]
private theorem primary1g0_ok : scanChunk primary true 7 3 primary1g0 = true := by decide +kernel
private def primary1g4 : List (List Window) := [
  [⟨3,46,0,0,1,0,0⟩],
  [⟨3,46,0,0,1,0,0⟩],
  [⟨3,46,0,0,1,0,0⟩],
  [⟨4,46,0,0,1,0,0⟩]]
private theorem primary1g4_ok : scanChunk primary true 11 7 primary1g4 = true := by decide +kernel
private def primary1g8 : List (List Window) := [
  [⟨4,46,0,0,1,0,0⟩],
  [⟨4,46,0,0,1,0,0⟩],
  [⟨5,46,0,0,1,0,0⟩],
  [⟨5,46,0,0,1,0,0⟩]]
private theorem primary1g8_ok : scanChunk primary true 15 11 primary1g8 = true := by decide +kernel
private def primary1g12 : List (List Window) := [
  [⟨5,46,0,0,1,0,0⟩],
  [⟨6,46,0,0,1,0,0⟩],
  [⟨6,46,0,0,1,0,0⟩],
  [⟨6,46,0,0,1,0,0⟩],
  [⟨7,46,0,0,1,0,0⟩]]
private theorem primary1g12_ok : scanChunk primary true 20 15 primary1g12 = true := by decide +kernel
def primary1 : List (List Window) := (primary1g0++(primary1g4++(primary1g8++(primary1g12++[]))))
theorem scan_primary : scans primary primary0 primary1 = true := by
  rw [scans,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,(scanJoin primary0g0_ok (scanJoin primary0g4_ok (scanJoin primary0g8_ok (scanJoin primary0g12_ok (scanJoin primary0g16_ok (scanJoin primary0g20_ok (scanJoin primary0g24_ok (scanJoin primary0g28_ok (scanJoin primary0g32_ok (by decide +kernel))))))))))⟩,(scanJoin primary1g0_ok (scanJoin primary1g4_ok (scanJoin primary1g8_ok (scanJoin primary1g12_ok (by decide +kernel)))))⟩
private def backup0g0 : List (List Window) := [
  [⟨1,13,33,480,136973535,4,1⟩,⟨14,90,520,3560,558882232,1,1⟩],
  [⟨2,76,99,3000,864608480,4,1⟩,⟨77,90,3040,3560,790129514,1,1⟩],
  [⟨2,90,165,3560,1232581269,4,1⟩],
  [⟨2,90,231,3560,1539817013,4,1⟩]]
private theorem backup0g0_ok : scanChunk backup false 7 3 backup0g0 = true := by decide +kernel
private def backup0g4 : List (List Window) := [
  [⟨3,90,297,3560,1869357498,1,1⟩],
  [⟨3,90,363,3560,2224691257,4,1⟩],
  [⟨3,90,429,3560,2608692675,4,1⟩],
  [⟨4,90,495,3560,3023693100,4,1⟩]]
private theorem backup0g4_ok : scanChunk backup false 11 7 backup0g4 = true := by decide +kernel
private def backup0g8 : List (List Window) := [
  [⟨4,90,561,3560,3471552708,4,1⟩],
  [⟨4,90,627,3560,3953731944,4,1⟩],
  [⟨5,90,693,3560,4471358639,4,1⟩],
  [⟨5,90,759,3560,5025287958,4,1⟩]]
private theorem backup0g8_ok : scanChunk backup false 15 11 backup0g8 = true := by decide +kernel
private def backup0g12 : List (List Window) := [
  [⟨5,90,825,3560,5616153903,5,1⟩],
  [⟨6,90,891,3560,6244412326,5,1⟩],
  [⟨6,89,957,3520,6847755752,5,1⟩,⟨90,90,3560,3560,5787309749,1,1⟩],
  [⟨6,82,1023,3240,7050220341,5,1⟩,⟨83,90,3280,3560,6376785415,1,1⟩]]
private theorem backup0g12_ok : scanChunk backup false 19 15 backup0g12 = true := by decide +kernel
private def backup0g16 : List (List Window) := [
  [⟨7,82,1089,3240,7725673430,5,1⟩,⟨83,90,3280,3560,6998093641,1,1⟩],
  [⟨7,78,1155,3080,8084238444,5,1⟩,⟨79,90,3120,3560,7651261441,1,1⟩],
  [⟨7,74,1221,2920,8402112048,5,1⟩,⟨75,90,2960,3560,8336265717,1,1⟩],
  [⟨8,76,1287,3000,9314762227,5,1⟩,⟨77,90,3040,3560,9053042640,1,1⟩]]
private theorem backup0g16_ok : scanChunk backup false 23 19 backup0g16 = true := by decide +kernel
private def backup0g20 : List (List Window) := [
  [⟨8,74,1353,2920,9829545693,6,1⟩,⟨75,90,2960,3560,9801495041,1,1⟩],
  [⟨8,72,1419,2840,10331608448,6,1⟩,⟨73,90,2880,3560,10581498252,1,1⟩],
  [⟨9,78,1485,3080,11932359917,6,1⟩,⟨79,90,3120,3560,11392904719,1,1⟩],
  [⟨9,79,1551,3120,12947449914,7,1⟩,⟨80,90,3160,3560,12235547661,1,1⟩]]
private theorem backup0g20_ok : scanChunk backup false 27 23 backup0g20 = true := by decide +kernel
private def backup0g24 : List (List Window) := [
  [⟨9,79,1617,3120,13854711632,7,1⟩,⟨80,90,3160,3560,13109243975,1,1⟩],
  [⟨10,81,1683,3200,15145948846,8,1⟩,⟨82,90,3240,3560,14013796556,1,1⟩],
  [⟨10,78,1749,3080,15572929039,8,1⟩,⟨79,90,3120,3560,14948996142,1,1⟩],
  [⟨10,75,1815,2960,15948263585,9,1⟩,⟨76,90,3000,3560,15914622798,1,1⟩]]
private theorem backup0g24_ok : scanChunk backup false 31 27 backup0g24 = true := by decide +kernel
private def backup0g28 : List (List Window) := [
  [⟨11,75,1881,2960,16921200526,10,1⟩,⟨76,90,3000,3560,16910447110,1,1⟩],
  [⟨11,67,1947,2640,16058056904,10,1⟩,⟨68,90,2680,3560,18254575070,1,1⟩],
  [⟨11,59,2013,2320,14974552037,11,1⟩,⟨60,90,2360,3560,20943793732,1,1⟩],
  [⟨12,53,2079,2080,14185912017,12,1⟩,⟨54,90,2120,3560,23739761462,1,1⟩],
  [⟨12,24,2145,2145,11816931129,13,1⟩,⟨25,90,2145,3560,25303076195,13,1⟩]]
private theorem backup0g28_ok : scanChunk backup false 36 31 backup0g28 = true := by decide +kernel
def backup0 : List (List Window) := (backup0g0++(backup0g4++(backup0g8++(backup0g12++(backup0g16++(backup0g20++(backup0g24++(backup0g28++[]))))))))
private def backup1g0 : List (List Window) := [
  [⟨1,45,0,0,1,0,0⟩],
  [⟨2,45,0,0,1,0,0⟩],
  [⟨2,45,0,0,1,0,0⟩],
  [⟨2,45,0,0,1,0,0⟩]]
private theorem backup1g0_ok : scanChunk backup true 7 3 backup1g0 = true := by decide +kernel
private def backup1g4 : List (List Window) := [
  [⟨3,45,0,0,1,0,0⟩],
  [⟨3,45,0,0,1,0,0⟩],
  [⟨3,45,0,0,1,0,0⟩],
  [⟨4,45,0,0,1,0,0⟩]]
private theorem backup1g4_ok : scanChunk backup true 11 7 backup1g4 = true := by decide +kernel
private def backup1g8 : List (List Window) := [
  [⟨4,45,0,0,1,0,0⟩],
  [⟨4,45,0,0,1,0,0⟩],
  [⟨5,45,0,0,1,0,0⟩],
  [⟨5,45,0,0,1,0,0⟩]]
private theorem backup1g8_ok : scanChunk backup true 15 11 backup1g8 = true := by decide +kernel
private def backup1g12 : List (List Window) := [
  [⟨5,45,0,0,1,0,0⟩],
  [⟨6,45,891,1760,2864846937,4,1⟩],
  [⟨6,45,957,1760,3124134828,1,1⟩]]
private theorem backup1g12_ok : scanChunk backup true 18 15 backup1g12 = true := by decide +kernel
def backup1 : List (List Window) := (backup1g0++(backup1g4++(backup1g8++(backup1g12++[]))))
theorem scan_backup : scans backup backup0 backup1 = true := by
  rw [scans,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,(scanJoin backup0g0_ok (scanJoin backup0g4_ok (scanJoin backup0g8_ok (scanJoin backup0g12_ok (scanJoin backup0g16_ok (scanJoin backup0g20_ok (scanJoin backup0g24_ok (scanJoin backup0g28_ok (by decide +kernel)))))))))⟩,(scanJoin backup1g0_ok (scanJoin backup1g4_ok (scanJoin backup1g8_ok (scanJoin backup1g12_ok (by decide +kernel)))))⟩
private def corner0g0 : List (List Window) := [
  [⟨1,20,33,760,236872679,4,1⟩,⟨21,83,800,3280,411996415,1,1⟩],
  [⟨2,83,99,3280,699848424,1,1⟩],
  [⟨2,83,165,3280,922753771,1,1⟩],
  [⟨2,83,231,3280,1165890610,1,1⟩]]
private theorem corner0g0_ok : scanChunk corner false 7 3 corner0g0 = true := by decide +kernel
private def corner0g4 : List (List Window) := [
  [⟨3,83,297,3280,1433383507,1,1⟩],
  [⟨3,83,363,3280,1728457991,1,1⟩],
  [⟨3,83,429,3280,2053579799,4,1⟩],
  [⟨4,83,495,3280,2410589617,4,1⟩]]
private theorem corner0g4_ok : scanChunk corner false 11 7 corner0g4 = true := by decide +kernel
private def corner0g8 : List (List Window) := [
  [⟨4,83,561,3280,2800829845,4,1⟩],
  [⟨4,83,627,3280,3225255364,4,1⟩],
  [⟨5,83,693,3280,3684524705,4,1⟩],
  [⟨5,83,759,3280,4179071995,4,1⟩]]
private theorem corner0g8_ok : scanChunk corner false 15 11 corner0g8 = true := by decide +kernel
private def corner0g12 : List (List Window) := [
  [⟨5,83,825,3280,4709162162,4,1⟩],
  [⟨6,83,891,3280,5274932536,4,1⟩],
  [⟨6,83,957,3280,5876423882,5,1⟩],
  [⟨6,83,1023,3280,6513603403,5,1⟩]]
private theorem corner0g12_ok : scanChunk corner false 19 15 corner0g12 = true := by decide +kernel
private def corner0g16 : List (List Window) := [
  [⟨7,83,1089,3280,7186381787,5,1⟩],
  [⟨7,83,1155,3280,7894625827,5,1⟩],
  [⟨7,83,1221,3280,8638167811,5,1⟩],
  [⟨8,83,1287,3280,9416812515,5,1⟩]]
private theorem corner0g16_ok : scanChunk corner false 23 19 corner0g16 = true := by decide +kernel
private def corner0g20 : List (List Window) := [
  [⟨8,83,1353,3280,10230342451,6,1⟩],
  [⟨8,83,1419,3280,11078521814,6,1⟩],
  [⟨9,83,1485,3280,11961099467,6,1⟩],
  [⟨9,83,1551,3280,12877811216,7,1⟩]]
private theorem corner0g20_ok : scanChunk corner false 27 23 corner0g20 = true := by decide +kernel
private def corner0g24 : List (List Window) := [
  [⟨9,83,1617,3280,13828381539,7,1⟩],
  [⟨10,83,1683,3280,14812524920,7,1⟩],
  [⟨10,83,1749,3280,15829946865,8,1⟩],
  [⟨10,83,1815,3280,16880344697,8,1⟩]]
private theorem corner0g24_ok : scanChunk corner false 31 27 corner0g24 = true := by decide +kernel
private def corner0g28 : List (List Window) := [
  [⟨11,83,1881,3280,17963408154,9,1⟩],
  [⟨11,83,1947,3280,19078819862,9,1⟩],
  [⟨11,83,2013,3280,20226255691,10,5⟩],
  [⟨12,83,2079,3280,21405385028,11,5⟩]]
private theorem corner0g28_ok : scanChunk corner false 35 31 corner0g28 = true := by decide +kernel
def corner0 : List (List Window) := (corner0g0++(corner0g4++(corner0g8++(corner0g12++(corner0g16++(corner0g20++(corner0g24++(corner0g28++[]))))))))
private def corner1g0 : List (List Window) := [
  [⟨1,41,0,0,1,0,0⟩],
  [⟨2,41,0,0,1,0,0⟩],
  [⟨2,41,0,0,1,0,0⟩],
  [⟨2,41,0,0,1,0,0⟩]]
private theorem corner1g0_ok : scanChunk corner true 7 3 corner1g0 = true := by decide +kernel
private def corner1g4 : List (List Window) := [
  [⟨3,41,0,0,1,0,0⟩],
  [⟨3,41,0,0,1,0,0⟩],
  [⟨3,41,0,0,1,0,0⟩],
  [⟨4,41,0,0,1,0,0⟩]]
private theorem corner1g4_ok : scanChunk corner true 11 7 corner1g4 = true := by decide +kernel
private def corner1g8 : List (List Window) := [
  [⟨4,41,0,0,1,0,0⟩],
  [⟨4,41,0,0,1,0,0⟩],
  [⟨5,41,693,1600,1679410869,1,1⟩],
  [⟨5,41,759,1600,1869817137,1,1⟩]]
private theorem corner1g8_ok : scanChunk corner true 15 11 corner1g8 = true := by decide +kernel
private def corner1g12 : List (List Window) := [
  [⟨5,41,825,1600,2070660478,1,1⟩],
  [⟨6,41,891,1600,2282009424,1,1⟩],
  [⟨6,41,957,1600,2503875504,1,1⟩]]
private theorem corner1g12_ok : scanChunk corner true 18 15 corner1g12 = true := by decide +kernel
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
