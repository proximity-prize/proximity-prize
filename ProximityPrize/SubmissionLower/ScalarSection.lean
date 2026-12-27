-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
import ProximityPrize.SubmissionLower.BevelSpan
import ProximityPrize.SubmissionLower.BevelCount
import ProximityPrize.SubmissionLower.BevelLedger
import ProximityPrize.SubmissionLower.BevelSieve
import ProximityPrize.SubmissionLower.Scalar033
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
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
  [⟨16,30,600,1160,706992712,1,1⟩,⟨31,92,1200,3640,1250043910,1,1⟩],
  [⟨12,15,440,560,387239540,1,1⟩,⟨16,92,600,3640,1751856586,1,1⟩],
  [⟨7,32,240,1240,1321936276,1,1⟩,⟨33,92,1280,3640,2257935574,1,1⟩],
  [⟨2,30,231,1160,1872953519,1,1⟩,⟨31,92,1200,3640,2771396133,1,1⟩]]
private theorem primary0g0_ok : scanChunk primary false 7 3 primary0g0 = true := by decide +kernel
private def primary0g4 : List (List Window) := [
  [⟨3,70,297,2760,3417135011,1,1⟩,⟨71,92,2800,3640,3294571940,1,1⟩],
  [⟨3,88,363,3480,4467408380,1,1⟩,⟨89,92,3520,3640,3829470921,1,1⟩],
  [⟨3,92,429,3640,5227466951,1,1⟩],
  [⟨4,92,495,3640,5900473885,1,1⟩]]
private theorem primary0g4_ok : scanChunk primary false 11 7 primary0g4 = true := by decide +kernel
private def primary0g8 : List (List Window) := [
  [⟨4,92,561,3640,6593452068,1,1⟩],
  [⟨4,92,627,3640,7308079908,1,1⟩],
  [⟨5,92,693,3640,8045895057,1,1⟩],
  [⟨5,92,759,3640,8808299885,1,1⟩]]
private theorem primary0g8_ok : scanChunk primary false 15 11 primary0g8 = true := by decide +kernel
private def primary0g12 : List (List Window) := [
  [⟨5,92,825,3640,9596566923,1,1⟩],
  [⟨6,92,891,3640,10411844651,1,1⟩],
  [⟨6,92,957,3640,11255163704,1,1⟩],
  [⟨6,92,1023,3640,12127443412,1,1⟩]]
private theorem primary0g12_ok : scanChunk primary false 19 15 primary0g12 = true := by decide +kernel
private def primary0g16 : List (List Window) := [
  [⟨7,92,1089,3640,13029498575,1,1⟩],
  [⟨7,92,1155,3640,13962046312,1,1⟩],
  [⟨7,92,1221,3640,14925712883,1,1⟩],
  [⟨8,92,1287,3640,15921040361,1,1⟩]]
private theorem primary0g16_ok : scanChunk primary false 23 19 primary0g16 = true := by decide +kernel
private def primary0g20 : List (List Window) := [
  [⟨8,89,1353,3520,16565669495,1,1⟩,⟨90,92,3560,3640,14194043538,1,1⟩],
  [⟨8,84,1419,3320,16902137680,1,1⟩,⟨85,92,3360,3640,15081749024,1,1⟩],
  [⟨9,84,1485,3320,17908943501,1,1⟩,⟨85,92,3360,3640,15996961541,1,1⟩],
  [⟨9,80,1551,3160,18299998715,1,1⟩,⟨81,92,3200,3640,16939904402,1,1⟩]]
private theorem primary0g20_ok : scanChunk primary false 27 23 primary0g20 = true := by decide +kernel
private def primary0g24 : List (List Window) := [
  [⟨9,83,1617,3280,19837603329,1,1⟩,⟨84,92,3320,3640,17910754645,1,1⟩],
  [⟨10,92,1683,3640,22579191042,1,1⟩],
  [⟨10,92,1749,3640,23805523541,1,1⟩],
  [⟨10,92,1815,3640,25065526730,1,1⟩]]
private theorem primary0g24_ok : scanChunk primary false 31 27 primary0g24 = true := by decide +kernel
private def primary0g28 : List (List Window) := [
  [⟨11,92,1881,3640,26359234186,1,1⟩],
  [⟨11,92,1947,3640,27686644060,1,1⟩],
  [⟨11,92,2013,3640,29047722045,1,1⟩],
  [⟨12,92,2079,3640,30442404057,1,1⟩]]
private theorem primary0g28_ok : scanChunk primary false 35 31 primary0g28 = true := by decide +kernel
private def primary0g32 : List (List Window) := [
  [⟨12,92,2145,3640,31870598661,1,1⟩],
  [⟨12,92,2211,3640,33332189247,1,1⟩],
  [⟨13,92,2277,3640,34827035997,1,1⟩],
  [⟨13,92,2343,3640,36354977645,1,1⟩]]
private theorem primary0g32_ok : scanChunk primary false 39 35 primary0g32 = true := by decide +kernel
def primary0 : List (List Window) := (primary0g0++(primary0g4++(primary0g8++(primary0g12++(primary0g16++(primary0g20++(primary0g24++(primary0g28++(primary0g32++[])))))))))
private def primary1g0 : List (List Window) := [
  [⟨1,46,0,0,0,0,0⟩],
  [⟨2,46,0,0,0,0,0⟩],
  [⟨2,46,0,0,0,0,0⟩],
  [⟨2,46,0,0,0,0,0⟩]]
private theorem primary1g0_ok : scanChunk primary true 7 3 primary1g0 = true := by decide +kernel
private def primary1g4 : List (List Window) := [
  [⟨3,46,0,0,0,0,0⟩],
  [⟨3,46,0,0,0,0,0⟩],
  [⟨3,46,0,0,0,0,0⟩],
  [⟨4,46,0,0,0,0,0⟩]]
private theorem primary1g4_ok : scanChunk primary true 11 7 primary1g4 = true := by decide +kernel
private def primary1g8 : List (List Window) := [
  [⟨4,46,0,0,0,0,0⟩],
  [⟨4,46,0,0,0,0,0⟩],
  [⟨5,46,0,0,0,0,0⟩],
  [⟨5,46,0,0,0,0,0⟩]]
private theorem primary1g8_ok : scanChunk primary true 15 11 primary1g8 = true := by decide +kernel
private def primary1g12 : List (List Window) := [
  [⟨5,46,0,0,0,0,0⟩],
  [⟨6,46,0,0,0,0,0⟩],
  [⟨6,46,0,0,0,0,0⟩],
  [⟨6,46,0,0,0,0,0⟩],
  [⟨7,46,0,0,0,0,0⟩]]
private theorem primary1g12_ok : scanChunk primary true 20 15 primary1g12 = true := by decide +kernel
def primary1 : List (List Window) := (primary1g0++(primary1g4++(primary1g8++(primary1g12++[]))))
theorem scan_primary : scans primary primary0 primary1 = true := by
  rw [scans,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,(scanJoin primary0g0_ok (scanJoin primary0g4_ok (scanJoin primary0g8_ok (scanJoin primary0g12_ok (scanJoin primary0g16_ok (scanJoin primary0g20_ok (scanJoin primary0g24_ok (scanJoin primary0g28_ok (scanJoin primary0g32_ok (by decide +kernel))))))))))⟩,(scanJoin primary1g0_ok (scanJoin primary1g4_ok (scanJoin primary1g8_ok (scanJoin primary1g12_ok (by decide +kernel)))))⟩
private def backup0g0 : List (List Window) := [
  [⟨1,12,33,440,131230202,4,1⟩,⟨13,90,480,3560,558518532,1,1⟩],
  [⟨2,75,99,2960,858172574,4,1⟩,⟨76,90,3000,3560,789620931,1,1⟩],
  [⟨2,90,165,3560,1231801133,4,1⟩],
  [⟨2,90,231,3560,1538863340,4,1⟩]]
private theorem backup0g0_ok : scanChunk backup false 7 3 backup0g0 = true := by decide +kernel
private def backup0g4 : List (List Window) := [
  [⟨3,90,297,3560,1868228817,4,1⟩],
  [⟨3,90,363,3560,2223385198,4,1⟩],
  [⟨3,90,429,3560,2607205881,4,1⟩],
  [⟨4,90,495,3560,3022021183,4,1⟩]]
private theorem backup0g4_ok : scanChunk backup false 11 7 backup0g4 = true := by decide +kernel
private def backup0g8 : List (List Window) := [
  [⟨4,90,561,3560,3469690266,4,1⟩],
  [⟨4,90,627,3560,3951672611,4,1⟩],
  [⟨5,90,693,3560,4469095172,4,1⟩],
  [⟨5,90,759,3560,5022812330,4,1⟩]]
private theorem backup0g8_ok : scanChunk backup false 15 11 backup0g8 = true := by decide +kernel
private def backup0g12 : List (List Window) := [
  [⟨5,90,825,3560,5613457411,5,1⟩],
  [⟨6,90,891,3560,6241485684,5,1⟩],
  [⟨6,87,957,3440,6719343939,5,1⟩,⟨88,90,3480,3560,5784657810,1,1⟩],
  [⟨6,81,1023,3200,6976418148,5,1⟩,⟨82,90,3240,3560,6373924021,1,1⟩]]
private theorem backup0g12_ok : scanChunk backup false 19 15 backup0g12 = true := by decide +kernel
private def backup0g16 : List (List Window) := [
  [⟨7,81,1089,3200,7643346131,5,1⟩,⟨82,90,3240,3560,6995013992,1,1⟩],
  [⟨7,77,1155,3040,7992912885,5,1⟩,⟨78,90,3080,3560,7647954510,1,1⟩],
  [⟨7,73,1221,2880,8301313615,5,1⟩,⟨74,90,2920,3560,8332722301,1,1⟩],
  [⟨8,75,1287,2960,9203894737,5,1⟩,⟨76,90,3000,3560,9049253395,1,1⟩]]
private theorem backup0g16_ok : scanChunk backup false 23 19 backup0g16 = true := by decide +kernel
private def backup0g20 : List (List Window) := [
  [⟨8,72,1353,2840,9590998789,6,1⟩,⟨73,90,2880,3560,9797450521,1,1⟩],
  [⟨8,71,1419,2800,10199242228,6,1⟩,⟨72,90,2840,3560,10577188931,1,1⟩],
  [⟨9,76,1485,3000,11648904608,6,1⟩,⟨77,90,3040,3560,11388321017,1,1⟩],
  [⟨9,78,1551,3080,12791085519,7,1⟩,⟨79,90,3120,3560,12230679967,1,1⟩]]
private theorem backup0g20_ok : scanChunk backup false 27 23 backup0g20 = true := by decide +kernel
private def backup0g24 : List (List Window) := [
  [⟨9,77,1617,3040,13522237782,7,1⟩,⟨78,90,3080,3560,13104082663,1,1⟩],
  [⟨10,80,1683,3160,14963630781,8,1⟩,⟨81,90,3200,3560,14008331999,1,1⟩],
  [⟨10,76,1749,3000,15187394308,8,1⟩,⟨77,90,3040,3560,14943218724,1,1⟩],
  [⟨10,73,1815,2880,15534809733,9,1⟩,⟨74,90,2920,3560,15908522929,1,1⟩]]
private theorem backup0g24_ok : scanChunk backup false 31 27 backup0g24 = true := by decide +kernel
private def backup0g28 : List (List Window) := [
  [⟨11,72,1881,2840,16260596761,10,1⟩,⟨73,90,2880,3560,16904015229,1,1⟩],
  [⟨11,65,1947,2560,15585785217,10,1⟩,⟨66,90,2600,3560,18526288109,1,1⟩],
  [⟨11,56,2013,2200,14222921100,11,1⟩,⟨57,90,2240,3560,21489405247,1,1⟩],
  [⟨12,47,2079,2079,13531891071,12,1⟩,⟨48,90,2079,3560,23963767443,1,1⟩],
  [⟨12,17,2145,2145,10985142457,13,9⟩,⟨18,70,2145,2760,19677673048,14,1⟩,⟨71,90,2800,3560,22138436722,1,1⟩]]
private theorem backup0g28_ok : scanChunk backup false 36 31 backup0g28 = true := by decide +kernel
def backup0 : List (List Window) := (backup0g0++(backup0g4++(backup0g8++(backup0g12++(backup0g16++(backup0g20++(backup0g24++(backup0g28++[]))))))))
private def backup1g0 : List (List Window) := [
  [⟨1,45,0,0,0,0,0⟩],
  [⟨2,45,0,0,0,0,0⟩],
  [⟨2,45,0,0,0,0,0⟩],
  [⟨2,45,0,0,0,0,0⟩]]
private theorem backup1g0_ok : scanChunk backup true 7 3 backup1g0 = true := by decide +kernel
private def backup1g4 : List (List Window) := [
  [⟨3,45,0,0,0,0,0⟩],
  [⟨3,45,0,0,0,0,0⟩],
  [⟨3,45,0,0,0,0,0⟩],
  [⟨4,45,0,0,0,0,0⟩]]
private theorem backup1g4_ok : scanChunk backup true 11 7 backup1g4 = true := by decide +kernel
private def backup1g8 : List (List Window) := [
  [⟨4,45,0,0,0,0,0⟩],
  [⟨4,45,0,0,0,0,0⟩],
  [⟨5,45,0,0,0,0,0⟩],
  [⟨5,45,0,0,0,0,0⟩]]
private theorem backup1g8_ok : scanChunk backup true 15 11 backup1g8 = true := by decide +kernel
private def backup1g12 : List (List Window) := [
  [⟨5,45,0,0,0,0,0⟩],
  [⟨6,45,891,1760,2864846937,4,1⟩],
  [⟨6,45,957,1760,3124134828,1,1⟩]]
private theorem backup1g12_ok : scanChunk backup true 18 15 backup1g12 = true := by decide +kernel
def backup1 : List (List Window) := (backup1g0++(backup1g4++(backup1g8++(backup1g12++[]))))
theorem scan_backup : scans backup backup0 backup1 = true := by
  rw [scans,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,(scanJoin backup0g0_ok (scanJoin backup0g4_ok (scanJoin backup0g8_ok (scanJoin backup0g12_ok (scanJoin backup0g16_ok (scanJoin backup0g20_ok (scanJoin backup0g24_ok (scanJoin backup0g28_ok (by decide +kernel)))))))))⟩,(scanJoin backup1g0_ok (scanJoin backup1g4_ok (scanJoin backup1g8_ok (scanJoin backup1g12_ok (by decide +kernel)))))⟩
private def corner0g0 : List (List Window) := [
  [⟨1,19,33,720,230456739,4,1⟩,⟨20,83,760,3280,411728761,1,1⟩],
  [⟨2,83,99,3280,699401396,1,1⟩],
  [⟨2,83,165,3280,922179128,1,1⟩],
  [⟨2,83,231,3280,1165187201,1,1⟩]]
private theorem corner0g0_ok : scanChunk corner false 7 3 corner0g0 = true := by decide +kernel
private def corner0g4 : List (List Window) := [
  [⟨3,83,297,3280,1432549100,1,1⟩],
  [⟨3,83,363,3280,1727489160,1,1⟩],
  [⟨3,83,429,3280,2052471897,4,1⟩],
  [⟨4,83,495,3280,2409336830,4,1⟩]]
private theorem corner0g4_ok : scanChunk corner false 11 7 corner0g4 = true := by decide +kernel
private def corner0g8 : List (List Window) := [
  [⟨4,83,561,3280,2799425313,4,1⟩],
  [⟨4,83,627,3280,3223691325,4,1⟩],
  [⟨5,83,693,3280,3682792646,4,1⟩],
  [⟨5,83,759,3280,4177162791,4,1⟩]]
private theorem corner0g8_ok : scanChunk corner false 15 11 corner0g8 = true := by decide +kernel
private def corner0g12 : List (List Window) := [
  [⟨5,83,825,3280,4707066198,4,1⟩],
  [⟨6,83,891,3280,5272639820,4,1⟩],
  [⟨6,83,957,3280,5873924127,5,1⟩],
  [⟨6,83,1023,3280,6510886103,5,1⟩]]
private theorem corner0g12_ok : scanChunk corner false 19 15 corner0g12 = true := by decide +kernel
private def corner0g16 : List (List Window) := [
  [⟨7,83,1089,3280,7183436272,5,1⟩],
  [⟨7,83,1155,3280,7891441318,5,1⟩],
  [⟨7,83,1221,3280,8634733451,5,1⟩],
  [⟨8,83,1287,3280,9413117407,6,1⟩]]
private theorem corner0g16_ok : scanChunk corner false 23 19 corner0g16 = true := by decide +kernel
private def corner0g20 : List (List Window) := [
  [⟨8,83,1353,3280,10226375679,6,1⟩],
  [⟨8,83,1419,3280,11074272466,6,1⟩],
  [⟨9,83,1485,3280,11956556652,6,1⟩],
  [⟨9,83,1551,3280,12872964077,7,1⟩]]
private theorem corner0g20_ok : scanChunk corner false 27 23 corner0g20 = true := by decide +kernel
private def corner0g24 : List (List Window) := [
  [⟨9,83,1617,3280,13823219267,7,1⟩],
  [⟨10,83,1683,3280,14807036761,7,1⟩],
  [⟨10,83,1749,3280,15824122134,8,1⟩],
  [⟨10,83,1815,3280,16874172777,8,1⟩]]
private theorem corner0g24_ok : scanChunk corner false 31 27 corner0g24 = true := by decide +kernel
private def corner0g28 : List (List Window) := [
  [⟨11,83,1881,3280,17956878510,9,1⟩],
  [⟨11,83,1947,3280,19071922042,9,5⟩],
  [⟨11,83,2013,3280,20218979333,10,5⟩],
  [⟨12,83,2079,3280,21397719864,11,5⟩]]
private theorem corner0g28_ok : scanChunk corner false 35 31 corner0g28 = true := by decide +kernel
def corner0 : List (List Window) := (corner0g0++(corner0g4++(corner0g8++(corner0g12++(corner0g16++(corner0g20++(corner0g24++(corner0g28++[]))))))))
private def corner1g0 : List (List Window) := [
  [⟨1,41,0,0,0,0,0⟩],
  [⟨2,41,0,0,0,0,0⟩],
  [⟨2,41,0,0,0,0,0⟩],
  [⟨2,41,0,0,0,0,0⟩]]
private theorem corner1g0_ok : scanChunk corner true 7 3 corner1g0 = true := by decide +kernel
private def corner1g4 : List (List Window) := [
  [⟨3,41,0,0,0,0,0⟩],
  [⟨3,41,0,0,0,0,0⟩],
  [⟨3,41,0,0,0,0,0⟩],
  [⟨4,41,0,0,0,0,0⟩]]
private theorem corner1g4_ok : scanChunk corner true 11 7 corner1g4 = true := by decide +kernel
private def corner1g8 : List (List Window) := [
  [⟨4,41,0,0,0,0,0⟩],
  [⟨4,41,0,0,0,0,0⟩],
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

private def sixth0g0 : List (List Window) := [
  [⟨16,31,600,1200,1792696140,1,1⟩,⟨32,92,1240,3640,3115631370,1,1⟩],
  [⟨12,44,440,1720,1672505808,1,1⟩,⟨45,92,1760,3640,4357836433,1,1⟩],
  [⟨6,15,200,560,1353261223,1,1⟩,⟨16,92,600,3640,5599298620,1,1⟩],
  [⟨2,44,231,1720,5643138755,1,1⟩,⟨45,92,1760,3640,6843672829,1,1⟩]]
private theorem sixth0g0_ok : scanChunk sixth false 7 3 sixth0g0 = true := by decide +kernel
private def sixth0g4 : List (List Window) := [
  [⟨3,92,297,3640,9663324500,1,1⟩],
  [⟨3,92,363,3640,11162193822,1,1⟩],
  [⟨3,92,429,3640,12669570680,1,1⟩],
  [⟨4,92,495,3640,14186523211,1,1⟩]]
private theorem sixth0g4_ok : scanChunk sixth false 11 7 sixth0g4 = true := by decide +kernel
private def sixth0g8 : List (List Window) := [
  [⟨4,92,561,3640,15714022919,1,1⟩],
  [⟨4,92,627,3640,17252975278,1,1⟩],
  [⟨5,92,693,3640,18804235454,1,1⟩],
  [⟨5,92,759,3640,20368616879,1,1⟩]]
private theorem sixth0g8_ok : scanChunk sixth false 15 11 sixth0g8 = true := by decide +kernel
private def sixth0g12 : List (List Window) := [
  [⟨5,92,825,3640,21946896159,1,1⟩],
  [⟨6,92,891,3640,23539815991,1,1⟩],
  [⟨6,92,957,3640,25148086980,1,1⟩],
  [⟨6,92,1023,3640,26772388802,1,1⟩]]
private theorem sixth0g12_ok : scanChunk sixth false 19 15 sixth0g12 = true := by decide +kernel
private def sixth0g16 : List (List Window) := [
  [⟨7,92,1089,3640,28413370995,1,1⟩],
  [⟨7,92,1155,3640,30071653540,1,1⟩],
  [⟨7,92,1221,3640,31747827304,1,1⟩],
  [⟨8,92,1287,3640,33442454425,1,1⟩]]
private theorem sixth0g16_ok : scanChunk sixth false 23 19 sixth0g16 = true := by decide +kernel
private def sixth0g20 : List (List Window) := [
  [⟨8,92,1353,3640,35156068655,1,1⟩],
  [⟨8,92,1419,3640,36889175705,1,1⟩],
  [⟨9,92,1485,3640,38642253581,1,1⟩],
  [⟨9,92,1551,3640,40415752935,1,1⟩]]
private theorem sixth0g20_ok : scanChunk sixth false 27 23 sixth0g20 = true := by decide +kernel
private def sixth0g24 : List (List Window) := [
  [⟨9,92,1617,3640,42210097436,1,1⟩],
  [⟨10,92,1683,3640,44025684152,1,1⟩],
  [⟨10,92,1749,3640,45862883950,1,1⟩],
  [⟨10,92,1815,3640,47722041918,1,1⟩]]
private theorem sixth0g24_ok : scanChunk sixth false 31 27 sixth0g24 = true := by decide +kernel
private def sixth0g28 : List (List Window) := [
  [⟨11,92,1881,3640,49603477796,1,1⟩],
  [⟨11,92,1947,3640,51507486426,1,1⟩],
  [⟨11,92,2013,3640,53434338209,1,1⟩],
  [⟨12,92,2079,3640,55384279580,1,1⟩]]
private theorem sixth0g28_ok : scanChunk sixth false 35 31 sixth0g28 = true := by decide +kernel
private def sixth0g32 : List (List Window) := [
  [⟨12,92,2145,3640,57357533479,1,1⟩],
  [⟨12,92,2211,3640,59354299838,1,1⟩],
  [⟨13,92,2277,3640,61374756064,1,1⟩],
  [⟨13,92,2343,3640,63419057527,1,1⟩]]
private theorem sixth0g32_ok : scanChunk sixth false 39 35 sixth0g32 = true := by decide +kernel
def sixth0 : List (List Window) := (sixth0g0++(sixth0g4++(sixth0g8++(sixth0g12++(sixth0g16++(sixth0g20++(sixth0g24++(sixth0g28++(sixth0g32++[])))))))))
private def sixth1g0 : List (List Window) := [
  [⟨1,46,0,0,0,0,0⟩],
  [⟨2,46,0,0,0,0,0⟩],
  [⟨2,46,0,0,0,0,0⟩],
  [⟨2,46,0,0,0,0,0⟩]]
private theorem sixth1g0_ok : scanChunk sixth true 7 3 sixth1g0 = true := by decide +kernel
private def sixth1g4 : List (List Window) := [
  [⟨3,46,0,0,0,0,0⟩],
  [⟨3,46,0,0,0,0,0⟩],
  [⟨3,46,0,0,0,0,0⟩],
  [⟨4,46,0,0,0,0,0⟩]]
private theorem sixth1g4_ok : scanChunk sixth true 11 7 sixth1g4 = true := by decide +kernel
private def sixth1g8 : List (List Window) := [
  [⟨4,46,0,0,0,0,0⟩],
  [⟨4,46,0,0,0,0,0⟩],
  [⟨5,46,0,0,0,0,0⟩],
  [⟨5,46,0,0,0,0,0⟩]]
private theorem sixth1g8_ok : scanChunk sixth true 15 11 sixth1g8 = true := by decide +kernel
private def sixth1g12 : List (List Window) := [
  [⟨5,46,0,0,0,0,0⟩],
  [⟨6,46,0,0,0,0,0⟩],
  [⟨6,46,0,0,0,0,0⟩],
  [⟨6,46,0,0,0,0,0⟩],
  [⟨7,46,0,0,0,0,0⟩]]
private theorem sixth1g12_ok : scanChunk sixth true 20 15 sixth1g12 = true := by decide +kernel
def sixth1 : List (List Window) := (sixth1g0++(sixth1g4++(sixth1g8++(sixth1g12++[]))))
theorem scan_sixth : scans sixth sixth0 sixth1 = true := by
  rw [scans,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,(scanJoin sixth0g0_ok (scanJoin sixth0g4_ok (scanJoin sixth0g8_ok (scanJoin sixth0g12_ok (scanJoin sixth0g16_ok (scanJoin sixth0g20_ok (scanJoin sixth0g24_ok (scanJoin sixth0g28_ok (scanJoin sixth0g32_ok (by decide +kernel))))))))))⟩,(scanJoin sixth1g0_ok (scanJoin sixth1g4_ok (scanJoin sixth1g8_ok (scanJoin sixth1g12_ok (by decide +kernel)))))⟩

theorem complete : Complete := by
  intro W hw
  have hi := hw
  simp [trials] at hi
  rcases hi with rfl|rfl|rfl|rfl
  · exact verify_trial projection_checked hw scan_primary
  · exact verify_trial projection_checked hw scan_backup
  · exact verify_trial projection_checked hw scan_corner
  · exact verify_trial projection_checked hw scan_sixth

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
