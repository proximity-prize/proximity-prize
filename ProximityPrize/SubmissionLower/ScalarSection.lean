import ProximityPrize.SubmissionLower.BevelSpan
import ProximityPrize.SubmissionLower.HingeStack
import ProximityPrize.SubmissionLower.BevelRank
import ProximityPrize.SubmissionLower.Scalar029

set_option linter.all false
set_option Elab.async false

-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.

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
  [⟨16,16,600,600,504563606,1,1⟩,⟨17,36,640,1400,767892778,1,1⟩,⟨37,94,1440,3720,1249981552,1,1⟩],
  [⟨13,34,480,1320,1046627484,1,1⟩,⟨35,94,1360,3720,1751984077,1,1⟩],
  [⟨7,7,240,240,334943233,1,1⟩,⟨8,37,280,1440,1407950761,1,1⟩,⟨38,94,1480,3720,2258508015,1,1⟩],
  [⟨2,25,231,960,1701176594,1,1⟩,⟨26,94,1000,3720,2772750023,1,1⟩]]
private theorem primary0g0_ok : scanChunk primary false 7 3 primary0g0 = true := by decide +kernel
private def primary0g4 : List (List Window) := [
  [⟨3,64,297,2520,3249544464,1,1⟩,⟨65,94,2560,3720,3297121283,1,1⟩],
  [⟨3,82,363,3240,4287647134,1,1⟩,⟨83,94,3280,3720,3833702435,1,1⟩],
  [⟨3,92,429,3640,5206692369,1,1⟩,⟨93,94,3680,3720,4384372775,1,1⟩],
  [⟨4,94,495,3720,5947132429,1,1⟩]]
private theorem primary0g4_ok : scanChunk primary false 11 7 primary0g4 = true := by decide +kernel
private def primary0g8 : List (List Window) := [
  [⟨4,94,561,3720,6648507569,1,1⟩],
  [⟨4,94,627,3720,7372528456,1,1⟩],
  [⟨5,94,693,3720,8120794751,1,1⟩],
  [⟨5,94,759,3720,8894763427,1,1⟩]]
private theorem primary0g8_ok : scanChunk primary false 15 11 primary0g8 = true := by decide +kernel
private def primary0g12 : List (List Window) := [
  [⟨5,94,825,3720,9695754681,1,1⟩],
  [⟨6,94,891,3720,10524958273,1,1⟩],
  [⟨6,94,957,3720,11383440308,1,1⟩],
  [⟨6,94,1023,3720,12272150388,1,1⟩]]
private theorem primary0g12_ok : scanChunk primary false 19 15 primary0g12 = true := by decide +kernel
private def primary0g16 : List (List Window) := [
  [⟨7,94,1089,3720,13191928976,1,1⟩],
  [⟨7,92,1155,3640,13944912028,1,1⟩,⟨93,94,3680,3720,11774160847,1,1⟩],
  [⟨7,87,1221,3440,14367312070,1,1⟩,⟨88,94,3480,3720,12593350130,1,1⟩],
  [⟨8,88,1287,3480,15437299220,1,1⟩,⟨89,94,3520,3720,13440018556,1,1⟩]]
private theorem primary0g16_ok : scanChunk primary false 23 19 primary0g16 = true := by decide +kernel
private def primary0g20 : List (List Window) := [
  [⟨8,83,1353,3280,15785638080,1,1⟩,⟨84,94,3320,3720,14314563151,1,1⟩],
  [⟨8,79,1419,3120,16197721909,1,1⟩,⟨80,94,3160,3720,15217319565,1,1⟩],
  [⟨9,79,1485,3120,17154508835,1,1⟩,⟨80,94,3160,3720,16148567204,1,1⟩],
  [⟨9,76,1551,3000,17651392502,1,1⟩,⟨77,94,3040,3720,17108534031,1,1⟩]]
private theorem primary0g20_ok : scanChunk primary false 27 23 primary0g20 = true := by decide +kernel
private def primary0g24 : List (List Window) := [
  [⟨9,79,1617,3120,19149527622,1,1⟩,⟨80,94,3160,3720,18097401009,1,1⟩],
  [⟨10,88,1683,3480,21855897420,1,1⟩,⟨89,94,3520,3720,19115306204,1,1⟩],
  [⟨10,92,1749,3640,23825784436,1,1⟩,⟨93,94,3680,3720,20162348532,1,1⟩],
  [⟨10,94,1815,3720,25512504306,1,1⟩]]
private theorem primary0g24_ok : scanChunk primary false 31 27 primary0g24 = true := by decide +kernel
private def primary0g28 : List (List Window) := [
  [⟨11,94,1881,3720,26840436058,1,1⟩],
  [⟨11,94,1947,3720,28203481952,1,1⟩],
  [⟨11,94,2013,3720,29601610259,1,1⟩],
  [⟨12,94,2079,3720,31034759305,1,1⟩]]
private theorem primary0g28_ok : scanChunk primary false 35 31 primary0g28 = true := by decide +kernel
private def primary0g32 : List (List Window) := [
  [⟨12,94,2145,3720,32502839964,1,1⟩],
  [⟨12,94,2211,3720,34005737885,1,1⟩],
  [⟨13,94,2277,3720,35543315505,1,1⟩],
  [⟨13,94,2343,3720,37115413841,1,1⟩],
  [⟨13,94,2409,3720,38721854101,1,1⟩]]
private theorem primary0g32_ok : scanChunk primary false 40 35 primary0g32 = true := by decide +kernel
def primary0 : List (List Window) := (primary0g0++(primary0g4++(primary0g8++(primary0g12++(primary0g16++(primary0g20++(primary0g24++(primary0g28++(primary0g32++[])))))))))
private def primary1g0 : List (List Window) := [
  [⟨1,47,0,0,1,0,0⟩],
  [⟨2,47,0,0,1,0,0⟩],
  [⟨2,47,0,0,1,0,0⟩],
  [⟨2,47,0,0,1,0,0⟩]]
private theorem primary1g0_ok : scanChunk primary true 7 3 primary1g0 = true := by decide +kernel
private def primary1g4 : List (List Window) := [
  [⟨3,47,0,0,1,0,0⟩],
  [⟨3,47,0,0,1,0,0⟩],
  [⟨3,47,0,0,1,0,0⟩],
  [⟨4,47,0,0,1,0,0⟩]]
private theorem primary1g4_ok : scanChunk primary true 11 7 primary1g4 = true := by decide +kernel
private def primary1g8 : List (List Window) := [
  [⟨4,47,0,0,1,0,0⟩],
  [⟨4,47,0,0,1,0,0⟩],
  [⟨5,47,0,0,1,0,0⟩],
  [⟨5,47,0,0,1,0,0⟩]]
private theorem primary1g8_ok : scanChunk primary true 15 11 primary1g8 = true := by decide +kernel
private def primary1g12 : List (List Window) := [
  [⟨5,47,0,0,1,0,0⟩],
  [⟨6,47,0,0,1,0,0⟩],
  [⟨6,47,0,0,1,0,0⟩],
  [⟨6,47,0,0,1,0,0⟩],
  [⟨7,47,0,0,1,0,0⟩]]
private theorem primary1g12_ok : scanChunk primary true 20 15 primary1g12 = true := by decide +kernel
def primary1 : List (List Window) := (primary1g0++(primary1g4++(primary1g8++(primary1g12++[]))))
theorem scan_primary : scans primary primary0 primary1 = true := by
  rw [scans,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,(scanJoin primary0g0_ok (scanJoin primary0g4_ok (scanJoin primary0g8_ok (scanJoin primary0g12_ok (scanJoin primary0g16_ok (scanJoin primary0g20_ok (scanJoin primary0g24_ok (scanJoin primary0g28_ok (scanJoin primary0g32_ok (by decide +kernel))))))))))⟩,(scanJoin primary1g0_ok (scanJoin primary1g4_ok (scanJoin primary1g8_ok (scanJoin primary1g12_ok (by decide +kernel)))))⟩
private def backup0g0 : List (List Window) := [
  [⟨1,11,33,400,133386944,4,1⟩,⟨12,92,440,3640,598137112,1,1⟩],
  [⟨2,71,99,2800,888157928,4,1⟩,⟨72,92,2840,3640,844810049,1,1⟩],
  [⟨2,92,165,3640,1323846480,4,1⟩],
  [⟨2,92,231,3640,1650729628,4,1⟩]]
private theorem backup0g0_ok : scanChunk backup false 7 3 backup0g0 = true := by decide +kernel
private def backup0g4 : List (List Window) := [
  [⟨3,92,297,3640,1999686042,4,1⟩],
  [⟨3,92,363,3640,2374266936,4,1⟩],
  [⟨3,92,429,3640,2777436990,4,1⟩],
  [⟨4,92,495,3640,3211636935,4,1⟩]]
private theorem backup0g4_ok : scanChunk backup false 11 7 backup0g4 = true := by decide +kernel
private def backup0g8 : List (List Window) := [
  [⟨4,92,561,3640,3678846243,4,1⟩],
  [⟨4,92,627,3640,4180646735,4,1⟩],
  [⟨5,92,693,3640,4718283906,4,1⟩],
  [⟨5,92,759,3640,5292723139,4,1⟩]]
private theorem backup0g8_ok : scanChunk backup false 15 11 backup0g8 = true := by decide +kernel
private def backup0g12 : List (List Window) := [
  [⟨5,92,825,3640,5904699156,4,1⟩],
  [⟨6,92,891,3640,6554758248,5,1⟩],
  [⟨6,92,957,3640,7243293505,5,1⟩],
  [⟨6,86,1023,3400,7544491228,5,1⟩,⟨87,92,3440,3640,6635324994,1,1⟩]]
private theorem backup0g12_ok : scanChunk backup false 19 15 backup0g12 = true := by decide +kernel
private def backup0g16 : List (List Window) := [
  [⟨7,85,1089,3360,8181381758,5,1⟩,⟨86,92,3400,3640,7273163830,1,1⟩],
  [⟨7,80,1155,3160,8483377509,5,1⟩,⟨81,92,3200,3640,7943468658,1,1⟩],
  [⟨7,76,1221,3000,8824941908,5,1⟩,⟨77,92,3040,3640,8646255706,1,1⟩],
  [⟨8,77,1287,3040,9658420840,5,1⟩,⟨78,92,3080,3640,9381495762,1,1⟩]]
private theorem backup0g16_ok : scanChunk backup false 23 19 backup0g16 = true := by decide +kernel
private def backup0g20 : List (List Window) := [
  [⟨8,74,1353,2920,10071874582,5,1⟩,⟨75,92,2960,3640,10149122218,1,1⟩],
  [⟨8,72,1419,2840,10580128075,6,1⟩,⟨73,92,2880,3640,10949037495,1,1⟩],
  [⟨9,76,1485,3000,11912641674,6,1⟩,⟨77,92,3040,3640,11781118165,1,1⟩],
  [⟨9,75,1551,2960,12608807080,6,1⟩,⟨76,92,3000,3640,12645219059,1,1⟩]]
private theorem backup0g20_ok : scanChunk backup false 27 23 backup0g20 = true := by decide +kernel
private def backup0g24 : List (List Window) := [
  [⟨9,76,1617,3000,13638763529,7,1⟩,⟨77,92,3040,3640,13541176548,1,1⟩],
  [⟨10,82,1683,3240,15609374984,7,1⟩,⟨83,92,3280,3640,14468811187,1,1⟩],
  [⟨10,78,1749,3080,15865268829,8,1⟩,⟨79,92,3120,3640,15427929839,1,1⟩],
  [⟨10,75,1815,2960,16246636710,8,1⟩,⟨76,92,3000,3640,16418327391,1,1⟩]]
private theorem backup0g24_ok : scanChunk backup false 31 27 backup0g24 = true := by decide +kernel
private def backup0g28 : List (List Window) := [
  [⟨11,78,1881,3080,17884784484,9,1⟩,⟨79,92,3120,3640,17439788141,1,1⟩],
  [⟨11,71,1947,2800,17302342094,10,1⟩,⟨72,92,2840,3640,18492086929,1,1⟩],
  [⟨11,63,2013,2480,16282821508,10,1⟩,⟨64,92,2520,3640,21016023837,1,1⟩],
  [⟨12,60,2079,2360,16359028506,11,1⟩,⟨61,92,2400,3640,23129853941,1,1⟩],
  [⟨12,43,2145,2145,14350731743,12,1⟩,⟨44,92,2145,3640,26224889525,1,1⟩],
  [⟨12,14,2211,2211,11707783210,12,10⟩,⟨15,46,2211,2211,15694094669,13,1⟩,⟨47,92,2211,3640,27634223032,1,1⟩]]
private theorem backup0g28_ok : scanChunk backup false 37 31 backup0g28 = true := by decide +kernel
def backup0 : List (List Window) := (backup0g0++(backup0g4++(backup0g8++(backup0g12++(backup0g16++(backup0g20++(backup0g24++(backup0g28++[]))))))))
private def backup1g0 : List (List Window) := [
  [⟨1,46,0,0,1,0,0⟩],
  [⟨2,46,0,0,1,0,0⟩],
  [⟨2,46,0,0,1,0,0⟩],
  [⟨2,46,0,0,1,0,0⟩]]
private theorem backup1g0_ok : scanChunk backup true 7 3 backup1g0 = true := by decide +kernel
private def backup1g4 : List (List Window) := [
  [⟨3,46,0,0,1,0,0⟩],
  [⟨3,46,0,0,1,0,0⟩],
  [⟨3,46,0,0,1,0,0⟩],
  [⟨4,46,0,0,1,0,0⟩]]
private theorem backup1g4_ok : scanChunk backup true 11 7 backup1g4 = true := by decide +kernel
private def backup1g8 : List (List Window) := [
  [⟨4,46,0,0,1,0,0⟩],
  [⟨4,46,0,0,1,0,0⟩],
  [⟨5,46,0,0,1,0,0⟩],
  [⟨5,46,0,0,1,0,0⟩]]
private theorem backup1g8_ok : scanChunk backup true 15 11 backup1g8 = true := by decide +kernel
private def backup1g12 : List (List Window) := [
  [⟨5,46,0,0,1,0,0⟩],
  [⟨6,46,0,0,1,0,0⟩],
  [⟨6,46,957,1800,3311504131,4,1⟩],
  [⟨6,46,1023,1800,3594017484,1,1⟩]]
private theorem backup1g12_ok : scanChunk backup true 19 15 backup1g12 = true := by decide +kernel
def backup1 : List (List Window) := (backup1g0++(backup1g4++(backup1g8++(backup1g12++[]))))
theorem scan_backup : scans backup backup0 backup1 = true := by
  rw [scans,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,(scanJoin backup0g0_ok (scanJoin backup0g4_ok (scanJoin backup0g8_ok (scanJoin backup0g12_ok (scanJoin backup0g16_ok (scanJoin backup0g20_ok (scanJoin backup0g24_ok (scanJoin backup0g28_ok (by decide +kernel)))))))))⟩,(scanJoin backup1g0_ok (scanJoin backup1g4_ok (scanJoin backup1g8_ok (scanJoin backup1g12_ok (by decide +kernel)))))⟩
private def corner0g0 : List (List Window) := [
  [⟨1,18,33,680,231533138,4,1⟩,⟨19,85,720,3360,427999401,1,1⟩],
  [⟨2,85,99,3360,731034861,4,1⟩],
  [⟨2,85,165,3360,963157989,1,1⟩],
  [⟨2,85,231,3360,1215845122,1,1⟩]]
private theorem corner0g0_ok : scanChunk corner false 7 3 corner0g0 = true := by decide +kernel
private def corner0g4 : List (List Window) := [
  [⟨3,85,297,3360,1493335840,1,1⟩],
  [⟨3,85,363,3360,1798966971,1,1⟩],
  [⟨3,85,429,3360,2135308639,4,1⟩],
  [⟨4,85,495,3360,2504295900,4,1⟩]]
private theorem corner0g4_ok : scanChunk corner false 11 7 corner0g4 = true := by decide +kernel
private def corner0g8 : List (List Window) := [
  [⟨4,85,561,3360,2907353852,4,1⟩],
  [⟨4,85,627,3360,3345508198,4,1⟩],
  [⟨5,85,693,3360,3819477185,4,1⟩],
  [⟨5,85,759,3360,4329744857,4,1⟩]]
private theorem corner0g8_ok : scanChunk corner false 15 11 corner0g8 = true := by decide +kernel
private def corner0g12 : List (List Window) := [
  [⟨5,85,825,3360,4876617727,4,1⟩],
  [⟨6,85,891,3360,5460267811,4,1⟩],
  [⟨6,85,957,3360,6080764936,5,1⟩],
  [⟨6,85,1023,3360,6738100840,5,1⟩]]
private theorem corner0g12_ok : scanChunk corner false 19 15 corner0g12 = true := by decide +kernel
private def corner0g16 : List (List Window) := [
  [⟨7,85,1089,3360,7432207114,5,1⟩],
  [⟨7,85,1155,3360,8162968563,5,1⟩],
  [⟨7,85,1221,3360,8930233174,5,1⟩],
  [⟨8,85,1287,3360,9733819586,6,1⟩]]
private theorem corner0g16_ok : scanChunk corner false 23 19 corner0g16 = true := by decide +kernel
private def corner0g20 : List (List Window) := [
  [⟨8,85,1353,3360,10573522702,6,1⟩],
  [⟨8,85,1419,3360,11449117930,6,1⟩],
  [⟨9,85,1485,3360,12360364406,6,1⟩],
  [⟨9,85,1551,3360,13307007449,7,1⟩]]
private theorem corner0g20_ok : scanChunk corner false 27 23 corner0g20 = true := by decide +kernel
private def corner0g24 : List (List Window) := [
  [⟨9,85,1617,3360,14288780444,7,1⟩],
  [⟨10,85,1683,3360,15305406285,8,1⟩],
  [⟨10,85,1749,3360,16356598500,8,1⟩],
  [⟨10,85,1815,3360,17442062105,9,1⟩]]
private theorem corner0g24_ok : scanChunk corner false 31 27 corner0g24 = true := by decide +kernel
private def corner0g28 : List (List Window) := [
  [⟨11,85,1881,3360,18561494285,9,5⟩],
  [⟨11,85,1947,3360,19714584903,10,5⟩],
  [⟨11,85,2013,3360,20901016905,11,5⟩],
  [⟨12,85,2079,3360,22120466631,12,5⟩],
  [⟨12,85,2145,3360,23372604045,14,5⟩]]
private theorem corner0g28_ok : scanChunk corner false 36 31 corner0g28 = true := by decide +kernel
def corner0 : List (List Window) := (corner0g0++(corner0g4++(corner0g8++(corner0g12++(corner0g16++(corner0g20++(corner0g24++(corner0g28++[]))))))))
private def corner1g0 : List (List Window) := [
  [⟨1,42,0,0,1,0,0⟩],
  [⟨2,42,0,0,1,0,0⟩],
  [⟨2,42,0,0,1,0,0⟩],
  [⟨2,42,0,0,1,0,0⟩]]
private theorem corner1g0_ok : scanChunk corner true 7 3 corner1g0 = true := by decide +kernel
private def corner1g4 : List (List Window) := [
  [⟨3,42,0,0,1,0,0⟩],
  [⟨3,42,0,0,1,0,0⟩],
  [⟨3,42,0,0,1,0,0⟩],
  [⟨4,42,0,0,1,0,0⟩]]
private theorem corner1g4_ok : scanChunk corner true 11 7 corner1g4 = true := by decide +kernel
private def corner1g8 : List (List Window) := [
  [⟨4,42,0,0,1,0,0⟩],
  [⟨4,42,0,0,1,0,0⟩],
  [⟨5,42,693,1640,1748289525,1,1⟩],
  [⟨5,42,759,1640,1945742045,1,1⟩]]
private theorem corner1g8_ok : scanChunk corner true 15 11 corner1g8 = true := by decide +kernel
private def corner1g12 : List (List Window) := [
  [⟨5,42,825,1640,2153984485,1,1⟩],
  [⟨6,42,891,1640,2373105292,1,1⟩],
  [⟨6,42,957,1640,2603134187,1,1⟩]]
private theorem corner1g12_ok : scanChunk corner true 18 15 corner1g12 = true := by decide +kernel
def corner1 : List (List Window) := (corner1g0++(corner1g4++(corner1g8++(corner1g12++[]))))
theorem scan_corner : scans corner corner0 corner1 = true := by
  rw [scans,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,(scanJoin corner0g0_ok (scanJoin corner0g4_ok (scanJoin corner0g8_ok (scanJoin corner0g12_ok (scanJoin corner0g16_ok (scanJoin corner0g20_ok (scanJoin corner0g24_ok (scanJoin corner0g28_ok (by decide +kernel)))))))))⟩,(scanJoin corner1g0_ok (scanJoin corner1g4_ok (scanJoin corner1g8_ok (scanJoin corner1g12_ok (by decide +kernel)))))⟩

private def small0g0 : List (List Window) := [
  [⟨1,10,33,360,221811863,4,1⟩,⟨11,92,400,3640,582817842,1,1⟩],
  [⟨2,92,99,3640,989347429,4,1⟩],
  [⟨2,92,165,3640,1291665528,4,1⟩],
  [⟨2,92,231,3640,1612254131,1,1⟩]]
private theorem small0g0_ok : scanChunk small false 7 3 small0g0 = true := by decide +kernel
private def small0g4 : List (List Window) := [
  [⟨3,92,297,3640,1955385161,1,1⟩],
  [⟨3,92,363,3640,2324633506,1,1⟩],
  [⟨3,92,429,3640,2722964354,4,1⟩],
  [⟨4,92,495,3640,3152800977,4,1⟩]]
private theorem small0g4_ok : scanChunk small false 11 7 small0g4 = true := by decide +kernel
private def small0g8 : List (List Window) := [
  [⟨4,92,561,3640,3616093137,4,1⟩],
  [⟨4,92,627,3640,4114385815,4,1⟩],
  [⟨5,92,693,3640,4648884582,4,1⟩],
  [⟨5,92,759,3640,5220514710,4,1⟩]]
private theorem small0g8_ok : scanChunk small false 15 11 small0g8 = true := by decide +kernel
private def small0g12 : List (List Window) := [
  [⟨5,92,825,3640,5829972537,4,1⟩],
  [⟨6,92,891,3640,6477768784,4,1⟩],
  [⟨6,92,957,3640,7164264330,5,1⟩],
  [⟨6,92,1023,3640,7889699296,5,1⟩]]
private theorem small0g12_ok : scanChunk small false 19 15 small0g12 = true := by decide +kernel
private def small0g16 : List (List Window) := [
  [⟨7,92,1089,3640,8654216439,5,1⟩],
  [⟨7,88,1155,3480,9105788634,5,1⟩,⟨89,92,3520,3640,7873474163,1,1⟩],
  [⟨7,84,1221,3320,9521479796,5,1⟩,⟨85,92,3360,3640,8575094644,1,1⟩],
  [⟨8,86,1287,3400,10539131343,5,1⟩,⟨87,92,3440,3640,9309260660,1,1⟩]]
private theorem small0g16_ok : scanChunk small false 23 19 small0g16 = true := by decide +kernel
private def small0g20 : List (List Window) := [
  [⟨8,83,1353,3280,11044892904,6,1⟩,⟨84,92,3320,3640,10075893612,1,1⟩],
  [⟨8,81,1419,3200,11649760077,6,1⟩,⟨82,92,3240,3640,10874885563,1,1⟩],
  [⟨9,86,1485,3400,13222545896,6,1⟩,⟨87,92,3440,3640,11706104138,1,1⟩],
  [⟨9,87,1551,3440,14339965666,7,1⟩,⟨88,92,3480,3640,12569396432,1,1⟩]]
private theorem small0g20_ok : scanChunk small false 27 23 small0g20 = true := by decide +kernel
private def small0g24 : List (List Window) := [
  [⟨9,90,1617,3560,15845785709,7,1⟩,⟨91,92,3600,3640,13464592126,1,1⟩],
  [⟨10,92,1683,3640,17287557107,7,1⟩],
  [⟨10,92,1749,3640,18438859797,8,1⟩],
  [⟨10,90,1815,3560,19218873837,9,1⟩,⟨91,92,3600,3640,16339684116,1,1⟩]]
private theorem small0g24_ok : scanChunk small false 31 27 small0g24 = true := by decide +kernel
private def small0g28 : List (List Window) := [
  [⟨11,92,1881,3640,20854035087,9,1⟩],
  [⟨11,87,1947,3440,20948026018,10,1⟩,⟨88,92,3480,3640,18412217149,1,1⟩],
  [⟨11,81,2013,3200,20674531730,11,1⟩,⟨82,92,3240,3640,19494540735,1,1⟩],
  [⟨12,79,2079,3120,21304288001,11,1⟩,⟨80,92,3160,3640,20607246076,1,1⟩],
  [⟨12,68,2145,2680,19359885564,12,1⟩,⟨69,92,2720,3640,23201575919,1,1⟩]]
private theorem small0g28_ok : scanChunk small false 36 31 small0g28 = true := by decide +kernel
def small0 : List (List Window) := (small0g0++(small0g4++(small0g8++(small0g12++(small0g16++(small0g20++(small0g24++(small0g28++[]))))))))
private def small1g0 : List (List Window) := [
  [⟨1,46,0,0,1,0,0⟩],
  [⟨2,46,0,0,1,0,0⟩],
  [⟨2,46,0,0,1,0,0⟩],
  [⟨2,46,0,0,1,0,0⟩]]
private theorem small1g0_ok : scanChunk small true 7 3 small1g0 = true := by decide +kernel
private def small1g4 : List (List Window) := [
  [⟨3,46,0,0,1,0,0⟩],
  [⟨3,46,0,0,1,0,0⟩],
  [⟨3,46,0,0,1,0,0⟩],
  [⟨4,46,0,0,1,0,0⟩]]
private theorem small1g4_ok : scanChunk small true 11 7 small1g4 = true := by decide +kernel
private def small1g8 : List (List Window) := [
  [⟨4,46,0,0,1,0,0⟩],
  [⟨4,46,0,0,1,0,0⟩],
  [⟨5,46,0,0,1,0,0⟩],
  [⟨5,46,0,0,1,0,0⟩]]
private theorem small1g8_ok : scanChunk small true 15 11 small1g8 = true := by decide +kernel
private def small1g12 : List (List Window) := [
  [⟨5,46,0,0,1,0,0⟩],
  [⟨6,46,891,1800,2987744213,1,1⟩],
  [⟨6,46,957,1800,3256674638,1,1⟩]]
private theorem small1g12_ok : scanChunk small true 18 15 small1g12 = true := by decide +kernel
def small1 : List (List Window) := (small1g0++(small1g4++(small1g8++(small1g12++[]))))
theorem scan_small : scans small small0 small1 = true := by
  rw [scans,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,(scanJoin small0g0_ok (scanJoin small0g4_ok (scanJoin small0g8_ok (scanJoin small0g12_ok (scanJoin small0g16_ok (scanJoin small0g20_ok (scanJoin small0g24_ok (scanJoin small0g28_ok (by decide +kernel)))))))))⟩,(scanJoin small1g0_ok (scanJoin small1g4_ok (scanJoin small1g8_ok (scanJoin small1g12_ok (by decide +kernel)))))⟩

theorem complete : Complete := by
  intro W hw
  have hi := hw
  simp [trials] at hi
  rcases hi with rfl|rfl|rfl|rfl
  · exact verify_trial projection_checked hw scan_primary
  · exact verify_trial projection_checked hw scan_backup
  · exact verify_trial projection_checked hw scan_corner
  · exact verify_trial projection_checked hw scan_small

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
