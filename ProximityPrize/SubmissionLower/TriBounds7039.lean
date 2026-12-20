import ProximityPrize.SubmissionLower.CostThree7039
import ProximityPrize.SubmissionLower.ScaledTable7039
import ProximityPrize.SubmissionLower.ProjectionTable7039
import ProximityPrize.SubmissionLower.RouteOffers7044A

set_option autoImplicit false
namespace Koala7039
open Projection Koala7000.Anchor25QCert

theorem triBounds : TriBounds where
  earlyPair := @projected1761_7
  lowPair := @projected2031_8
  latePair := @projected2341_8
  midPair := @projected2601_8
  upperPair := @projected2901_8
  endPair := @projected3201_8
  lowTri := @Cases.projected2031_9
  lateTri := @Cases.projected2341_11
  midTri := @Cases.projected2601_9
  tallTri := @Cases.projected2751_11
  upperTri := @Cases.projected2901_11
  endTri := @Cases.projected3201_8
  endNine := @Cases.projected3201_9
  endLong := @Cases.projected3201_11
  block1760_4_2_1 := @offer_block1760_4_2_1
  block1760_5_2_1 := @offer_block1760_5_2_1
  block1760_6_2_1 := @offer_block1760_6_2_1
  block1760_7_2_1 := @offer_block1760_7_2_1
  block2030_2_2_1 := @offer_block2030_2_2_1
  block2030_3_2_1 := @offer_block2030_3_2_1
  block2030_8_2_1 := @offer_block2030_8_2_1
  block2030_5_3_1 := @offer_block2030_5_3_1
  block2030_6_3_1 := @offer_block2030_6_3_1
  block2030_7_3_1 := @offer_block2030_7_3_1
  block2030_8_3_1 := @offer_block2030_8_3_1
  block2030_9_3_1 := @offer_block2030_9_3_1
  block2340_10_3_1 := @offer_block2340_10_3_1
  block2340_11_3_1 := @offer_block2340_11_3_1
  block2600_1_2_1 := @offer_block2600_1_2_1
  block2600_9_2_1 := @offer_block2600_9_2_1
  block2600_10_2_1 := @offer_block2600_10_2_1
  block2600_11_2_1 := @offer_block2600_11_2_1
  block2750_10_3_1 := @offer_block2750_10_3_1
  block2750_11_3_1 := @offer_block2750_11_3_1
  block3429_1_2_1 := @offer_block3429_1_2_1
  block3429_9_2_1 := @offer_block3429_9_2_1
  block3429_10_2_1 := @offer_block3429_10_2_1
  block3429_11_2_1 := @offer_block3429_11_2_1
end Koala7039
