import ProximityPrize.SubmissionLower.Band73_RescuePlans
import ProximityPrize.SubmissionLower.Band73_RescueSpecs
import ProximityPrize.SubmissionLower.Band73_LowWeight

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

/-!
# Profile Parameters, Fast 39-Book Dispatcher & Box-Level `PairEdge5` Hybrid Engine (`Band2283_RescueTablesCore`)

Zero `WideProfiles` import! Exports:
1. `ProfId` (106 profiles), `profParams`, `profNaMask`, `profHvyMask`, `profDpMask`, `profKillMask`, `profIsH1p`.
2. `fastFitsAnyBook` (O(1) 3-class binary tree over 39 books) + `fitsAnyBook_of_fast` + `fitsAnyBook_mono`.
3. `ChoiceRec`, `stageAllowedTight`, `choiceRecOk`, `smaxMask`, `heavyMinOf`, `isDeepOf`, `pairEdge5B`.
4. `coversChoices`, `checkBBoxOnly` + `exists_prof_of_checkBBoxOnly`.
5. `allMis` + `exists_maximal_indep_subset` + `checkHybrid` + `exists_prof_of_checkHybrid`.
6. `allPartitions` (171) + `rgs_mem_allPartitions`.
-/

namespace Koala6972.Band2283.RescueTables

open Koala6972.Band2283.HelperForbid (forbidCutoff)
open Koala6972.Band2283.RescueSpecs (BookId allBooks bookParams checkBook fitsAnyBook)
open Koala6972.Band2283.RescuePlans
  (StageId earlyAt normAt numEarly numNorm EarlyEntry NormalEntry)
open Koala6972.Order2Small (smallCap)
open _root_.Lower6960.Prefix6969Early (lowFee)

/-! ### 1. Profile Catalogue (`ProfId`, 106 profiles) -/

inductive ProfId where
  | p_0_0_0_0_0
  | p_1_0_0_0_0
  | p_1_1_0_0_0
  | p_1_1_1_0_0
  | p_2_0_0_0_0
  | p_2_2_0_0_0
  | p_2_2_2_0_0
  | p_3_0_0_0_0
  | p_3_1_0_0_0
  | p_3_1_1_0_0
  | p_3_2_0_0_0
  | p_3_2_2_0_0
  | p_3_3_0_0_0
  | p_3_3_1_0_0
  | p_3_3_2_0_0
  | p_3_3_3_0_0
  | p_12_12_12_0_0
  | p_13_12_12_0_0
  | p_13_13_13_0_0
  | p_16_0_0_0_0
  | p_16_16_0_0_0
  | p_16_16_16_0_0
  | p_17_0_0_0_0
  | p_17_1_0_0_0
  | p_17_1_1_0_0
  | p_17_16_0_0_0
  | p_17_16_16_0_0
  | p_17_17_0_0_0
  | p_17_17_1_0_0
  | p_17_17_16_0_0
  | p_17_17_17_0_0
  | p_18_0_0_0_0
  | p_18_2_0_0_0
  | p_18_2_2_0_0
  | p_18_16_0_0_0
  | p_18_16_16_0_0
  | p_18_18_0_0_0
  | p_18_18_2_0_0
  | p_18_18_16_0_0
  | p_18_18_18_0_0
  | p_19_0_0_0_0
  | p_19_1_0_0_0
  | p_19_1_1_0_0
  | p_19_2_0_0_0
  | p_19_2_2_0_0
  | p_19_3_0_0_0
  | p_19_3_1_0_0
  | p_19_3_2_0_0
  | p_19_3_3_0_0
  | p_19_16_0_0_0
  | p_19_16_16_0_0
  | p_19_17_0_0_0
  | p_19_17_1_0_0
  | p_19_17_16_0_0
  | p_19_17_17_0_0
  | p_19_18_0_0_0
  | p_19_18_2_0_0
  | p_19_18_16_0_0
  | p_19_18_18_0_0
  | p_19_19_0_0_0
  | p_19_19_1_0_0
  | p_19_19_2_0_0
  | p_19_19_3_0_0
  | p_19_19_16_0_0
  | p_19_19_17_0_0
  | p_19_19_18_0_0
  | p_19_19_19_0_0
  | p_28_12_12_0_0
  | p_29_12_12_0_0
  | p_30_12_12_0_0
  | p_31_12_12_0_0
  | p_28_4_4_0_0
  | p_28_28_12_0_0
  | p_28_28_28_0_0
  | p_29_4_4_0_0
  | p_29_28_12_0_0
  | p_29_28_28_0_0
  | p_29_29_13_0_0
  | p_29_29_29_0_0
  | p_31_31_31_0_0
  | pk1_2_0_0_0
  | pk1_2_2_0_0
  | pk1_2_2_2_0
  | pk1_18_0_0_0
  | pk1_18_18_16_0
  | pk1_18_18_18_0
  | pk1_18_16_16_0
  | pk1_30_0_0_0
  | pk1_30_30_16_0
  | pk1_30_30_30_0
  | pk1_30_28_16_0
  | pk1_30_28_28_0
  | pk1_30_16_16_0
  | pk2_29_29_0_0
  | pk2_29_29_16_0
  | pk2_29_29_29_0
  | h1p_raw_hvy
  | h1p_raw_dp
  | h1p_na_hvy
  | h1p_na_dp
  | h1p_hvy_hvy
  | h1p_hvy_dp
  | h1p_dp_hvy
  | h1p_dp_dp
  | h1p_k0_hvy
  | h1p_k0_dp
  deriving DecidableEq

def profParams : ProfId → ℕ × ℕ × ℕ × ℕ × ℕ
  | .p_0_0_0_0_0 => (141898348835781828, 243, 5144, 99189935025480, 1852753276752)
  | .p_1_0_0_0_0 => (138487403249855214, 243, 5144, 99189935025480, 1852753276752)
  | .p_1_1_0_0_0 => (135014167133491135, 243, 5144, 99189935025480, 1852753276752)
  | .p_1_1_1_0_0 => (133007146961868556, 243, 5144, 99189935025480, 1852753276752)
  | .p_2_0_0_0_0 => (133406977155296362, 243, 5144, 99189935025480, 1852753276752)
  | .p_2_2_0_0_0 => (126063007838991491, 243, 5144, 99189935025480, 1852753276752)
  | .p_2_2_2_0_0 => (122935382368124521, 243, 5144, 99189935025480, 1852753276752)
  | .p_3_0_0_0_0 => (130141643926652564, 243, 5144, 99189935025480, 1852753276752)
  | .p_3_1_0_0_0 => (126839960081094962, 243, 5144, 99189935025480, 1852753276752)
  | .p_3_1_1_0_0 => (124945064409215117, 243, 5144, 99189935025480, 1852753276752)
  | .p_3_2_0_0_0 => (123326168676501081, 243, 5144, 99189935025480, 1852753276752)
  | .p_3_2_2_0_0 => (120311243868088403, 243, 5144, 99189935025480, 1852753276752)
  | .p_3_3_0_0_0 => (120575761901020490, 243, 5144, 99189935025480, 1852753276752)
  | .p_3_3_1_0_0 => (119046663240117570, 243, 5144, 99189935025480, 1852753276752)
  | .p_3_3_2_0_0 => (117683485895922662, 243, 5144, 99189935025480, 1852753276752)
  | .p_3_3_3_0_0 => (116307075362258971, 243, 5144, 99189935025480, 1852753276752)
  | .p_12_12_12_0_0 => (140147273764164003, 243, 5144, 99189935025480, 1852753276752)
  | .p_13_12_12_0_0 => (136723207065036045, 243, 5144, 99189935025480, 1852753276752)
  | .p_13_13_13_0_0 => (131221821936011779, 243, 5144, 99189935025480, 1852753276752)
  | .p_16_0_0_0_0 => (139964598460293745, 243, 4681, 97194925024380, 1860161191095)
  | .p_16_16_0_0_0 => (137910875955564289, 243, 4165, 94636416682440, 1871038670910)
  | .p_16_16_16_0_0 => (136779428158651255, 243, 3827, 93222723587940, 1877049010865)
  | .p_17_0_0_0_0 => (136553652874367131, 243, 4681, 97194925024380, 1860161191095)
  | .p_17_1_0_0_0 => (133080416758003052, 243, 4681, 97194925024380, 1860161191095)
  | .p_17_1_1_0_0 => (131073396586380473, 243, 4681, 97194925024380, 1860161191095)
  | .p_17_16_0_0_0 => (134499930369637675, 243, 4165, 94636416682440, 1871038670910)
  | .p_17_16_16_0_0 => (133365922685622561, 243, 3827, 93222723587940, 1877049010865)
  | .p_17_17_0_0_0 => (131026694253273596, 243, 4165, 94636416682440, 1871038670910)
  | .p_17_17_1_0_0 => (129019674081651017, 243, 4165, 94636416682440, 1871038670910)
  | .p_17_17_16_0_0 => (129889931396651372, 243, 3827, 93222723587940, 1877049010865)
  | .p_17_17_17_0_0 => (127881544226493583, 243, 3827, 93222723587940, 1877049010865)
  | .p_18_0_0_0_0 => (131473226779808279, 243, 4681, 97194925024380, 1860161191095)
  | .p_18_2_0_0_0 => (124129257463503408, 243, 4681, 97194925024380, 1860161191095)
  | .p_18_2_2_0_0 => (121001631992636438, 243, 4681, 97194925024380, 1860161191095)
  | .p_18_16_0_0_0 => (129419504275078823, 243, 4165, 94636416682440, 1871038670910)
  | .p_18_16_16_0_0 => (128277564849160309, 243, 3827, 93222723587940, 1877049010865)
  | .p_18_18_0_0_0 => (122075534958773952, 243, 4165, 94636416682440, 1871038670910)
  | .p_18_18_2_0_0 => (118947909487906982, 243, 4165, 94636416682440, 1871038670910)
  | .p_18_18_16_0_0 => (120933595532855438, 243, 3827, 93222723587940, 1877049010865)
  | .p_18_18_18_0_0 => (117805970061988468, 243, 3827, 93222723587940, 1877049010865)
  | .p_19_0_0_0_0 => (128207893551164481, 243, 4681, 97194925024380, 1860161191095)
  | .p_19_1_0_0_0 => (124906209705606879, 243, 4681, 97194925024380, 1860161191095)
  | .p_19_1_1_0_0 => (123011314033727034, 243, 4681, 97194925024380, 1860161191095)
  | .p_19_2_0_0_0 => (121392418301012998, 243, 4681, 97194925024380, 1860161191095)
  | .p_19_2_2_0_0 => (118377493492600320, 243, 4681, 97194925024380, 1860161191095)
  | .p_19_3_0_0_0 => (118642011525532407, 243, 4681, 97194925024380, 1860161191095)
  | .p_19_3_1_0_0 => (117112912864629487, 243, 4681, 97194925024380, 1860161191095)
  | .p_19_3_2_0_0 => (115749735520434579, 243, 4681, 97194925024380, 1860161191095)
  | .p_19_3_3_0_0 => (114373324986770888, 243, 4681, 97194925024380, 1860161191095)
  | .p_19_16_0_0_0 => (126154171046435025, 243, 4165, 94636416682440, 1871038670910)
  | .p_19_16_16_0_0 => (125012231620516511, 243, 3827, 93222723587940, 1877049010865)
  | .p_19_17_0_0_0 => (122852487200877423, 243, 4165, 94636416682440, 1871038670910)
  | .p_19_17_1_0_0 => (120957591528997578, 243, 4165, 94636416682440, 1871038670910)
  | .p_19_17_16_0_0 => (121710547774958909, 243, 3827, 93222723587940, 1877049010865)
  | .p_19_17_17_0_0 => (119815652103079064, 243, 3827, 93222723587940, 1877049010865)
  | .p_19_18_0_0_0 => (119338695796283542, 243, 4165, 94636416682440, 1871038670910)
  | .p_19_18_2_0_0 => (116323770987870864, 243, 4165, 94636416682440, 1871038670910)
  | .p_19_18_16_0_0 => (118196756370365028, 243, 3827, 93222723587940, 1877049010865)
  | .p_19_18_18_0_0 => (115181831561952350, 243, 3827, 93222723587940, 1877049010865)
  | .p_19_19_0_0_0 => (116588289020802951, 243, 4165, 94636416682440, 1871038670910)
  | .p_19_19_1_0_0 => (115059190359900031, 243, 4165, 94636416682440, 1871038670910)
  | .p_19_19_2_0_0 => (113696013015705123, 243, 4165, 94636416682440, 1871038670910)
  | .p_19_19_3_0_0 => (112319602482041432, 243, 4165, 94636416682440, 1871038670910)
  | .p_19_19_16_0_0 => (115446349594884437, 243, 3827, 93222723587940, 1877049010865)
  | .p_19_19_17_0_0 => (113917250933981517, 243, 3827, 93222723587940, 1877049010865)
  | .p_19_19_18_0_0 => (112554073589786609, 243, 3827, 93222723587940, 1877049010865)
  | .p_19_19_19_0_0 => (111177663056122918, 243, 3827, 93222723587940, 1877049010865)
  | .p_28_12_12_0_0 => (138297940590418805, 243, 4681, 97194925024380, 1860161191095)
  | .p_29_12_12_0_0 => (134873873891290847, 243, 4681, 97194925024380, 1860161191095)
  | .p_30_12_12_0_0 => (129735511968398146, 243, 4681, 97194925024380, 1860161191095)
  | .p_31_12_12_0_0 => (126429403598901036, 243, 4681, 97194925024380, 1860161191095)
  | .p_28_4_4_0_0 => (139032752695421932, 243, 4681, 97194925024380, 1860161191095)
  | .p_28_28_12_0_0 => (136386765715913458, 243, 4165, 94636416682440, 1871038670910)
  | .p_28_28_28_0_0 => (135311009129324022, 243, 3827, 93222723587940, 1877049010865)
  | .p_29_4_4_0_0 => (135611301345445078, 243, 4681, 97194925024380, 1860161191095)
  | .p_29_28_12_0_0 => (132960139129683420, 243, 4165, 94636416682440, 1871038670910)
  | .p_29_28_28_0_0 => (131884382543093984, 243, 3827, 93222723587940, 1877049010865)
  | .p_29_29_13_0_0 => (127454631829516834, 243, 4165, 94636416682440, 1871038670910)
  | .p_29_29_29_0_0 => (126378875242927398, 243, 3827, 93222723587940, 1877049010865)
  | .p_31_31_31_0_0 => (106999018276637555, 243, 3827, 93222723587940, 1877049010865)
  | .pk1_2_0_0_0 => (138251180404228694, 243, 5144, 99189935025480, 1852753276752)
  | .pk1_2_2_0_0 => (129904440013711461, 243, 5144, 99189935025480, 1852753276752)
  | .pk1_2_2_2_0 => (126125367084346324, 243, 5144, 99189935025480, 1852753276752)
  | .pk1_18_0_0_0 => (136317430028740611, 243, 4681, 97194925024380, 1860161191095)
  | .pk1_18_18_16_0 => (124775027707575408, 243, 3827, 93222723587940, 1877049010865)
  | .pk1_18_18_18_0 => (120995954778210271, 243, 3827, 93222723587940, 1877049010865)
  | .pk1_18_16_16_0 => (133121768098092641, 243, 3827, 93222723587940, 1877049010865)
  | .pk1_30_0_0_0 => (135665271905645698, 243, 4681, 97194925024380, 1860161191095)
  | .pk1_30_30_16_0 => (122712851840120586, 243, 3827, 93222723587940, 1877049010865)
  | .pk1_30_30_30_0 => (117788954974489183, 243, 3827, 93222723587940, 1877049010865)
  | .pk1_30_28_16_0 => (131967233406544883, 243, 3827, 93222723587940, 1877049010865)
  | .pk1_30_28_28_0 => (131596242440519821, 243, 3827, 93222723587940, 1877049010865)
  | .pk1_30_16_16_0 => (132588048036720384, 243, 3827, 93222723587940, 1877049010865)
  | .pk2_29_29_0_0 => (153344675350012368, 243, 4165, 94636416682440, 1871038670910)
  | .pk2_29_29_16_0 => (152306094373698867, 243, 3827, 93222723587940, 1877049010865)
  | .pk2_29_29_29_0 => (149852357241564346, 243, 3827, 93222723587940, 1877049010865)
  | .h1p_raw_hvy => (128364262639226856, 243, 4165, 94636416682440, 1871038670910)
  | .h1p_raw_dp => (121392298344611951, 243, 3827, 93222723587940, 1877049010865)
  | .h1p_na_hvy => (124903405915347834, 243, 4165, 94636416682440, 1871038670910)
  | .h1p_na_dp => (118015789608655819, 243, 3827, 93222723587940, 1877049010865)
  | .h1p_hvy_hvy => (121378919217521531, 243, 4165, 94636416682440, 1871038670910)
  | .h1p_hvy_dp => (114582085514383496, 243, 3827, 93222723587940, 1877049010865)
  | .h1p_dp_hvy => (119342149170841688, 243, 4165, 94636416682440, 1871038670910)
  | .h1p_dp_dp => (112595380653178701, 243, 3827, 93222723587940, 1877049010865)
  | .h1p_k0_hvy => (136722214741068021, 243, 4165, 94636416682440, 1871038670910)
  | .h1p_k0_dp => (129044634769145073, 243, 3827, 93222723587940, 1877049010865)

def profNaMask : ProfId → ℕ
  | .p_0_0_0_0_0 => 0
  | .p_1_0_0_0_0 => 1
  | .p_1_1_0_0_0 => 1
  | .p_1_1_1_0_0 => 1
  | .p_2_0_0_0_0 => 2
  | .p_2_2_0_0_0 => 2
  | .p_2_2_2_0_0 => 2
  | .p_3_0_0_0_0 => 3
  | .p_3_1_0_0_0 => 3
  | .p_3_1_1_0_0 => 3
  | .p_3_2_0_0_0 => 3
  | .p_3_2_2_0_0 => 3
  | .p_3_3_0_0_0 => 3
  | .p_3_3_1_0_0 => 3
  | .p_3_3_2_0_0 => 3
  | .p_3_3_3_0_0 => 3
  | .p_12_12_12_0_0 => 12
  | .p_13_12_12_0_0 => 13
  | .p_13_13_13_0_0 => 13
  | .p_16_0_0_0_0 => 16
  | .p_16_16_0_0_0 => 16
  | .p_16_16_16_0_0 => 16
  | .p_17_0_0_0_0 => 17
  | .p_17_1_0_0_0 => 17
  | .p_17_1_1_0_0 => 17
  | .p_17_16_0_0_0 => 17
  | .p_17_16_16_0_0 => 17
  | .p_17_17_0_0_0 => 17
  | .p_17_17_1_0_0 => 17
  | .p_17_17_16_0_0 => 17
  | .p_17_17_17_0_0 => 17
  | .p_18_0_0_0_0 => 18
  | .p_18_2_0_0_0 => 18
  | .p_18_2_2_0_0 => 18
  | .p_18_16_0_0_0 => 18
  | .p_18_16_16_0_0 => 18
  | .p_18_18_0_0_0 => 18
  | .p_18_18_2_0_0 => 18
  | .p_18_18_16_0_0 => 18
  | .p_18_18_18_0_0 => 18
  | .p_19_0_0_0_0 => 19
  | .p_19_1_0_0_0 => 19
  | .p_19_1_1_0_0 => 19
  | .p_19_2_0_0_0 => 19
  | .p_19_2_2_0_0 => 19
  | .p_19_3_0_0_0 => 19
  | .p_19_3_1_0_0 => 19
  | .p_19_3_2_0_0 => 19
  | .p_19_3_3_0_0 => 19
  | .p_19_16_0_0_0 => 19
  | .p_19_16_16_0_0 => 19
  | .p_19_17_0_0_0 => 19
  | .p_19_17_1_0_0 => 19
  | .p_19_17_16_0_0 => 19
  | .p_19_17_17_0_0 => 19
  | .p_19_18_0_0_0 => 19
  | .p_19_18_2_0_0 => 19
  | .p_19_18_16_0_0 => 19
  | .p_19_18_18_0_0 => 19
  | .p_19_19_0_0_0 => 19
  | .p_19_19_1_0_0 => 19
  | .p_19_19_2_0_0 => 19
  | .p_19_19_3_0_0 => 19
  | .p_19_19_16_0_0 => 19
  | .p_19_19_17_0_0 => 19
  | .p_19_19_18_0_0 => 19
  | .p_19_19_19_0_0 => 19
  | .p_28_12_12_0_0 => 28
  | .p_29_12_12_0_0 => 29
  | .p_30_12_12_0_0 => 30
  | .p_31_12_12_0_0 => 31
  | .p_28_4_4_0_0 => 28
  | .p_28_28_12_0_0 => 28
  | .p_28_28_28_0_0 => 28
  | .p_29_4_4_0_0 => 29
  | .p_29_28_12_0_0 => 29
  | .p_29_28_28_0_0 => 29
  | .p_29_29_13_0_0 => 29
  | .p_29_29_29_0_0 => 29
  | .p_31_31_31_0_0 => 31
  | .pk1_2_0_0_0 => 2
  | .pk1_2_2_0_0 => 2
  | .pk1_2_2_2_0 => 2
  | .pk1_18_0_0_0 => 18
  | .pk1_18_18_16_0 => 18
  | .pk1_18_18_18_0 => 18
  | .pk1_18_16_16_0 => 18
  | .pk1_30_0_0_0 => 30
  | .pk1_30_30_16_0 => 30
  | .pk1_30_30_30_0 => 30
  | .pk1_30_28_16_0 => 30
  | .pk1_30_28_28_0 => 30
  | .pk1_30_16_16_0 => 30
  | .pk2_29_29_0_0 => 29
  | .pk2_29_29_16_0 => 29
  | .pk2_29_29_29_0 => 29
  | .h1p_raw_hvy => 28
  | .h1p_raw_dp => 28
  | .h1p_na_hvy => 29
  | .h1p_na_dp => 29
  | .h1p_hvy_hvy => 29
  | .h1p_hvy_dp => 29
  | .h1p_dp_hvy => 29
  | .h1p_dp_dp => 29
  | .h1p_k0_hvy => 28
  | .h1p_k0_dp => 28

def profHvyMask : ProfId → ℕ
  | .p_0_0_0_0_0 => 0
  | .p_1_0_0_0_0 => 0
  | .p_1_1_0_0_0 => 1
  | .p_1_1_1_0_0 => 1
  | .p_2_0_0_0_0 => 0
  | .p_2_2_0_0_0 => 2
  | .p_2_2_2_0_0 => 2
  | .p_3_0_0_0_0 => 0
  | .p_3_1_0_0_0 => 1
  | .p_3_1_1_0_0 => 1
  | .p_3_2_0_0_0 => 2
  | .p_3_2_2_0_0 => 2
  | .p_3_3_0_0_0 => 3
  | .p_3_3_1_0_0 => 3
  | .p_3_3_2_0_0 => 3
  | .p_3_3_3_0_0 => 3
  | .p_12_12_12_0_0 => 12
  | .p_13_12_12_0_0 => 12
  | .p_13_13_13_0_0 => 13
  | .p_16_0_0_0_0 => 0
  | .p_16_16_0_0_0 => 16
  | .p_16_16_16_0_0 => 16
  | .p_17_0_0_0_0 => 0
  | .p_17_1_0_0_0 => 1
  | .p_17_1_1_0_0 => 1
  | .p_17_16_0_0_0 => 16
  | .p_17_16_16_0_0 => 16
  | .p_17_17_0_0_0 => 17
  | .p_17_17_1_0_0 => 17
  | .p_17_17_16_0_0 => 17
  | .p_17_17_17_0_0 => 17
  | .p_18_0_0_0_0 => 0
  | .p_18_2_0_0_0 => 2
  | .p_18_2_2_0_0 => 2
  | .p_18_16_0_0_0 => 16
  | .p_18_16_16_0_0 => 16
  | .p_18_18_0_0_0 => 18
  | .p_18_18_2_0_0 => 18
  | .p_18_18_16_0_0 => 18
  | .p_18_18_18_0_0 => 18
  | .p_19_0_0_0_0 => 0
  | .p_19_1_0_0_0 => 1
  | .p_19_1_1_0_0 => 1
  | .p_19_2_0_0_0 => 2
  | .p_19_2_2_0_0 => 2
  | .p_19_3_0_0_0 => 3
  | .p_19_3_1_0_0 => 3
  | .p_19_3_2_0_0 => 3
  | .p_19_3_3_0_0 => 3
  | .p_19_16_0_0_0 => 16
  | .p_19_16_16_0_0 => 16
  | .p_19_17_0_0_0 => 17
  | .p_19_17_1_0_0 => 17
  | .p_19_17_16_0_0 => 17
  | .p_19_17_17_0_0 => 17
  | .p_19_18_0_0_0 => 18
  | .p_19_18_2_0_0 => 18
  | .p_19_18_16_0_0 => 18
  | .p_19_18_18_0_0 => 18
  | .p_19_19_0_0_0 => 19
  | .p_19_19_1_0_0 => 19
  | .p_19_19_2_0_0 => 19
  | .p_19_19_3_0_0 => 19
  | .p_19_19_16_0_0 => 19
  | .p_19_19_17_0_0 => 19
  | .p_19_19_18_0_0 => 19
  | .p_19_19_19_0_0 => 19
  | .p_28_12_12_0_0 => 12
  | .p_29_12_12_0_0 => 12
  | .p_30_12_12_0_0 => 12
  | .p_31_12_12_0_0 => 12
  | .p_28_4_4_0_0 => 4
  | .p_28_28_12_0_0 => 28
  | .p_28_28_28_0_0 => 28
  | .p_29_4_4_0_0 => 4
  | .p_29_28_12_0_0 => 28
  | .p_29_28_28_0_0 => 28
  | .p_29_29_13_0_0 => 29
  | .p_29_29_29_0_0 => 29
  | .p_31_31_31_0_0 => 31
  | .pk1_2_0_0_0 => 0
  | .pk1_2_2_0_0 => 2
  | .pk1_2_2_2_0 => 2
  | .pk1_18_0_0_0 => 0
  | .pk1_18_18_16_0 => 18
  | .pk1_18_18_18_0 => 18
  | .pk1_18_16_16_0 => 16
  | .pk1_30_0_0_0 => 0
  | .pk1_30_30_16_0 => 30
  | .pk1_30_30_30_0 => 30
  | .pk1_30_28_16_0 => 28
  | .pk1_30_28_28_0 => 28
  | .pk1_30_16_16_0 => 16
  | .pk2_29_29_0_0 => 29
  | .pk2_29_29_16_0 => 29
  | .pk2_29_29_29_0 => 29
  | .h1p_raw_hvy => 28
  | .h1p_raw_dp => 28
  | .h1p_na_hvy => 28
  | .h1p_na_dp => 28
  | .h1p_hvy_hvy => 29
  | .h1p_hvy_dp => 29
  | .h1p_dp_hvy => 29
  | .h1p_dp_dp => 29
  | .h1p_k0_hvy => 28
  | .h1p_k0_dp => 28

def profDpMask : ProfId → ℕ
  | .p_0_0_0_0_0 => 0
  | .p_1_0_0_0_0 => 0
  | .p_1_1_0_0_0 => 0
  | .p_1_1_1_0_0 => 1
  | .p_2_0_0_0_0 => 0
  | .p_2_2_0_0_0 => 0
  | .p_2_2_2_0_0 => 2
  | .p_3_0_0_0_0 => 0
  | .p_3_1_0_0_0 => 0
  | .p_3_1_1_0_0 => 1
  | .p_3_2_0_0_0 => 0
  | .p_3_2_2_0_0 => 2
  | .p_3_3_0_0_0 => 0
  | .p_3_3_1_0_0 => 1
  | .p_3_3_2_0_0 => 2
  | .p_3_3_3_0_0 => 3
  | .p_12_12_12_0_0 => 12
  | .p_13_12_12_0_0 => 12
  | .p_13_13_13_0_0 => 13
  | .p_16_0_0_0_0 => 0
  | .p_16_16_0_0_0 => 0
  | .p_16_16_16_0_0 => 16
  | .p_17_0_0_0_0 => 0
  | .p_17_1_0_0_0 => 0
  | .p_17_1_1_0_0 => 1
  | .p_17_16_0_0_0 => 0
  | .p_17_16_16_0_0 => 16
  | .p_17_17_0_0_0 => 0
  | .p_17_17_1_0_0 => 1
  | .p_17_17_16_0_0 => 16
  | .p_17_17_17_0_0 => 17
  | .p_18_0_0_0_0 => 0
  | .p_18_2_0_0_0 => 0
  | .p_18_2_2_0_0 => 2
  | .p_18_16_0_0_0 => 0
  | .p_18_16_16_0_0 => 16
  | .p_18_18_0_0_0 => 0
  | .p_18_18_2_0_0 => 2
  | .p_18_18_16_0_0 => 16
  | .p_18_18_18_0_0 => 18
  | .p_19_0_0_0_0 => 0
  | .p_19_1_0_0_0 => 0
  | .p_19_1_1_0_0 => 1
  | .p_19_2_0_0_0 => 0
  | .p_19_2_2_0_0 => 2
  | .p_19_3_0_0_0 => 0
  | .p_19_3_1_0_0 => 1
  | .p_19_3_2_0_0 => 2
  | .p_19_3_3_0_0 => 3
  | .p_19_16_0_0_0 => 0
  | .p_19_16_16_0_0 => 16
  | .p_19_17_0_0_0 => 0
  | .p_19_17_1_0_0 => 1
  | .p_19_17_16_0_0 => 16
  | .p_19_17_17_0_0 => 17
  | .p_19_18_0_0_0 => 0
  | .p_19_18_2_0_0 => 2
  | .p_19_18_16_0_0 => 16
  | .p_19_18_18_0_0 => 18
  | .p_19_19_0_0_0 => 0
  | .p_19_19_1_0_0 => 1
  | .p_19_19_2_0_0 => 2
  | .p_19_19_3_0_0 => 3
  | .p_19_19_16_0_0 => 16
  | .p_19_19_17_0_0 => 17
  | .p_19_19_18_0_0 => 18
  | .p_19_19_19_0_0 => 19
  | .p_28_12_12_0_0 => 12
  | .p_29_12_12_0_0 => 12
  | .p_30_12_12_0_0 => 12
  | .p_31_12_12_0_0 => 12
  | .p_28_4_4_0_0 => 4
  | .p_28_28_12_0_0 => 12
  | .p_28_28_28_0_0 => 28
  | .p_29_4_4_0_0 => 4
  | .p_29_28_12_0_0 => 12
  | .p_29_28_28_0_0 => 28
  | .p_29_29_13_0_0 => 13
  | .p_29_29_29_0_0 => 29
  | .p_31_31_31_0_0 => 31
  | .pk1_2_0_0_0 => 0
  | .pk1_2_2_0_0 => 0
  | .pk1_2_2_2_0 => 2
  | .pk1_18_0_0_0 => 0
  | .pk1_18_18_16_0 => 16
  | .pk1_18_18_18_0 => 18
  | .pk1_18_16_16_0 => 16
  | .pk1_30_0_0_0 => 0
  | .pk1_30_30_16_0 => 16
  | .pk1_30_30_30_0 => 30
  | .pk1_30_28_16_0 => 16
  | .pk1_30_28_28_0 => 28
  | .pk1_30_16_16_0 => 16
  | .pk2_29_29_0_0 => 0
  | .pk2_29_29_16_0 => 16
  | .pk2_29_29_29_0 => 29
  | .h1p_raw_hvy => 0
  | .h1p_raw_dp => 28
  | .h1p_na_hvy => 0
  | .h1p_na_dp => 28
  | .h1p_hvy_hvy => 0
  | .h1p_hvy_dp => 28
  | .h1p_dp_hvy => 1
  | .h1p_dp_dp => 29
  | .h1p_k0_hvy => 0
  | .h1p_k0_dp => 28

def profKillMask : ProfId → ℕ
  | .p_0_0_0_0_0 => 0
  | .p_1_0_0_0_0 => 0
  | .p_1_1_0_0_0 => 0
  | .p_1_1_1_0_0 => 0
  | .p_2_0_0_0_0 => 0
  | .p_2_2_0_0_0 => 0
  | .p_2_2_2_0_0 => 0
  | .p_3_0_0_0_0 => 0
  | .p_3_1_0_0_0 => 0
  | .p_3_1_1_0_0 => 0
  | .p_3_2_0_0_0 => 0
  | .p_3_2_2_0_0 => 0
  | .p_3_3_0_0_0 => 0
  | .p_3_3_1_0_0 => 0
  | .p_3_3_2_0_0 => 0
  | .p_3_3_3_0_0 => 0
  | .p_12_12_12_0_0 => 0
  | .p_13_12_12_0_0 => 0
  | .p_13_13_13_0_0 => 0
  | .p_16_0_0_0_0 => 0
  | .p_16_16_0_0_0 => 0
  | .p_16_16_16_0_0 => 0
  | .p_17_0_0_0_0 => 0
  | .p_17_1_0_0_0 => 0
  | .p_17_1_1_0_0 => 0
  | .p_17_16_0_0_0 => 0
  | .p_17_16_16_0_0 => 0
  | .p_17_17_0_0_0 => 0
  | .p_17_17_1_0_0 => 0
  | .p_17_17_16_0_0 => 0
  | .p_17_17_17_0_0 => 0
  | .p_18_0_0_0_0 => 0
  | .p_18_2_0_0_0 => 0
  | .p_18_2_2_0_0 => 0
  | .p_18_16_0_0_0 => 0
  | .p_18_16_16_0_0 => 0
  | .p_18_18_0_0_0 => 0
  | .p_18_18_2_0_0 => 0
  | .p_18_18_16_0_0 => 0
  | .p_18_18_18_0_0 => 0
  | .p_19_0_0_0_0 => 0
  | .p_19_1_0_0_0 => 0
  | .p_19_1_1_0_0 => 0
  | .p_19_2_0_0_0 => 0
  | .p_19_2_2_0_0 => 0
  | .p_19_3_0_0_0 => 0
  | .p_19_3_1_0_0 => 0
  | .p_19_3_2_0_0 => 0
  | .p_19_3_3_0_0 => 0
  | .p_19_16_0_0_0 => 0
  | .p_19_16_16_0_0 => 0
  | .p_19_17_0_0_0 => 0
  | .p_19_17_1_0_0 => 0
  | .p_19_17_16_0_0 => 0
  | .p_19_17_17_0_0 => 0
  | .p_19_18_0_0_0 => 0
  | .p_19_18_2_0_0 => 0
  | .p_19_18_16_0_0 => 0
  | .p_19_18_18_0_0 => 0
  | .p_19_19_0_0_0 => 0
  | .p_19_19_1_0_0 => 0
  | .p_19_19_2_0_0 => 0
  | .p_19_19_3_0_0 => 0
  | .p_19_19_16_0_0 => 0
  | .p_19_19_17_0_0 => 0
  | .p_19_19_18_0_0 => 0
  | .p_19_19_19_0_0 => 0
  | .p_28_12_12_0_0 => 0
  | .p_29_12_12_0_0 => 0
  | .p_30_12_12_0_0 => 0
  | .p_31_12_12_0_0 => 0
  | .p_28_4_4_0_0 => 0
  | .p_28_28_12_0_0 => 0
  | .p_28_28_28_0_0 => 0
  | .p_29_4_4_0_0 => 0
  | .p_29_28_12_0_0 => 0
  | .p_29_28_28_0_0 => 0
  | .p_29_29_13_0_0 => 0
  | .p_29_29_29_0_0 => 0
  | .p_31_31_31_0_0 => 0
  | .pk1_2_0_0_0 => 1
  | .pk1_2_2_0_0 => 1
  | .pk1_2_2_2_0 => 1
  | .pk1_18_0_0_0 => 1
  | .pk1_18_18_16_0 => 1
  | .pk1_18_18_18_0 => 1
  | .pk1_18_16_16_0 => 1
  | .pk1_30_0_0_0 => 1
  | .pk1_30_30_16_0 => 1
  | .pk1_30_30_30_0 => 1
  | .pk1_30_28_16_0 => 1
  | .pk1_30_28_28_0 => 1
  | .pk1_30_16_16_0 => 1
  | .pk2_29_29_0_0 => 2
  | .pk2_29_29_16_0 => 2
  | .pk2_29_29_29_0 => 2
  | .h1p_raw_hvy => 0
  | .h1p_raw_dp => 0
  | .h1p_na_hvy => 0
  | .h1p_na_dp => 0
  | .h1p_hvy_hvy => 0
  | .h1p_hvy_dp => 0
  | .h1p_dp_hvy => 0
  | .h1p_dp_dp => 0
  | .h1p_k0_hvy => 1
  | .h1p_k0_dp => 1

def profIsH1p : ProfId → Bool
  | .p_0_0_0_0_0 => false
  | .p_1_0_0_0_0 => false
  | .p_1_1_0_0_0 => false
  | .p_1_1_1_0_0 => false
  | .p_2_0_0_0_0 => false
  | .p_2_2_0_0_0 => false
  | .p_2_2_2_0_0 => false
  | .p_3_0_0_0_0 => false
  | .p_3_1_0_0_0 => false
  | .p_3_1_1_0_0 => false
  | .p_3_2_0_0_0 => false
  | .p_3_2_2_0_0 => false
  | .p_3_3_0_0_0 => false
  | .p_3_3_1_0_0 => false
  | .p_3_3_2_0_0 => false
  | .p_3_3_3_0_0 => false
  | .p_12_12_12_0_0 => false
  | .p_13_12_12_0_0 => false
  | .p_13_13_13_0_0 => false
  | .p_16_0_0_0_0 => false
  | .p_16_16_0_0_0 => false
  | .p_16_16_16_0_0 => false
  | .p_17_0_0_0_0 => false
  | .p_17_1_0_0_0 => false
  | .p_17_1_1_0_0 => false
  | .p_17_16_0_0_0 => false
  | .p_17_16_16_0_0 => false
  | .p_17_17_0_0_0 => false
  | .p_17_17_1_0_0 => false
  | .p_17_17_16_0_0 => false
  | .p_17_17_17_0_0 => false
  | .p_18_0_0_0_0 => false
  | .p_18_2_0_0_0 => false
  | .p_18_2_2_0_0 => false
  | .p_18_16_0_0_0 => false
  | .p_18_16_16_0_0 => false
  | .p_18_18_0_0_0 => false
  | .p_18_18_2_0_0 => false
  | .p_18_18_16_0_0 => false
  | .p_18_18_18_0_0 => false
  | .p_19_0_0_0_0 => false
  | .p_19_1_0_0_0 => false
  | .p_19_1_1_0_0 => false
  | .p_19_2_0_0_0 => false
  | .p_19_2_2_0_0 => false
  | .p_19_3_0_0_0 => false
  | .p_19_3_1_0_0 => false
  | .p_19_3_2_0_0 => false
  | .p_19_3_3_0_0 => false
  | .p_19_16_0_0_0 => false
  | .p_19_16_16_0_0 => false
  | .p_19_17_0_0_0 => false
  | .p_19_17_1_0_0 => false
  | .p_19_17_16_0_0 => false
  | .p_19_17_17_0_0 => false
  | .p_19_18_0_0_0 => false
  | .p_19_18_2_0_0 => false
  | .p_19_18_16_0_0 => false
  | .p_19_18_18_0_0 => false
  | .p_19_19_0_0_0 => false
  | .p_19_19_1_0_0 => false
  | .p_19_19_2_0_0 => false
  | .p_19_19_3_0_0 => false
  | .p_19_19_16_0_0 => false
  | .p_19_19_17_0_0 => false
  | .p_19_19_18_0_0 => false
  | .p_19_19_19_0_0 => false
  | .p_28_12_12_0_0 => false
  | .p_29_12_12_0_0 => false
  | .p_30_12_12_0_0 => false
  | .p_31_12_12_0_0 => false
  | .p_28_4_4_0_0 => false
  | .p_28_28_12_0_0 => false
  | .p_28_28_28_0_0 => false
  | .p_29_4_4_0_0 => false
  | .p_29_28_12_0_0 => false
  | .p_29_28_28_0_0 => false
  | .p_29_29_13_0_0 => false
  | .p_29_29_29_0_0 => false
  | .p_31_31_31_0_0 => false
  | .pk1_2_0_0_0 => false
  | .pk1_2_2_0_0 => false
  | .pk1_2_2_2_0 => false
  | .pk1_18_0_0_0 => false
  | .pk1_18_18_16_0 => false
  | .pk1_18_18_18_0 => false
  | .pk1_18_16_16_0 => false
  | .pk1_30_0_0_0 => false
  | .pk1_30_30_16_0 => false
  | .pk1_30_30_30_0 => false
  | .pk1_30_28_16_0 => false
  | .pk1_30_28_28_0 => false
  | .pk1_30_16_16_0 => false
  | .pk2_29_29_0_0 => false
  | .pk2_29_29_16_0 => false
  | .pk2_29_29_29_0 => false
  | .h1p_raw_hvy => true
  | .h1p_raw_dp => true
  | .h1p_na_hvy => true
  | .h1p_na_dp => true
  | .h1p_hvy_hvy => true
  | .h1p_hvy_dp => true
  | .h1p_dp_hvy => true
  | .h1p_dp_dp => true
  | .h1p_k0_hvy => true
  | .h1p_k0_dp => true

def generalProfs : List ProfId := [
  .p_0_0_0_0_0, .p_1_0_0_0_0, .p_1_1_0_0_0, .p_1_1_1_0_0, .p_2_0_0_0_0, .p_2_2_0_0_0, .p_2_2_2_0_0, .p_3_0_0_0_0, .p_3_1_0_0_0, .p_3_1_1_0_0, .p_3_2_0_0_0, .p_3_2_2_0_0, .p_3_3_0_0_0, .p_3_3_1_0_0, .p_3_3_2_0_0, .p_3_3_3_0_0, .p_12_12_12_0_0, .p_13_12_12_0_0, .p_13_13_13_0_0, .p_16_0_0_0_0, .p_16_16_0_0_0, .p_16_16_16_0_0, .p_17_0_0_0_0, .p_17_1_0_0_0, .p_17_1_1_0_0, .p_17_16_0_0_0, .p_17_16_16_0_0, .p_17_17_0_0_0, .p_17_17_1_0_0, .p_17_17_16_0_0, .p_17_17_17_0_0, .p_18_0_0_0_0, .p_18_2_0_0_0, .p_18_2_2_0_0, .p_18_16_0_0_0, .p_18_16_16_0_0, .p_18_18_0_0_0, .p_18_18_2_0_0, .p_18_18_16_0_0, .p_18_18_18_0_0, .p_19_0_0_0_0, .p_19_1_0_0_0, .p_19_1_1_0_0, .p_19_2_0_0_0, .p_19_2_2_0_0, .p_19_3_0_0_0, .p_19_3_1_0_0, .p_19_3_2_0_0, .p_19_3_3_0_0, .p_19_16_0_0_0, .p_19_16_16_0_0, .p_19_17_0_0_0, .p_19_17_1_0_0, .p_19_17_16_0_0, .p_19_17_17_0_0, .p_19_18_0_0_0, .p_19_18_2_0_0, .p_19_18_16_0_0, .p_19_18_18_0_0, .p_19_19_0_0_0, .p_19_19_1_0_0, .p_19_19_2_0_0, .p_19_19_3_0_0, .p_19_19_16_0_0, .p_19_19_17_0_0, .p_19_19_18_0_0, .p_19_19_19_0_0, .p_28_12_12_0_0, .p_29_12_12_0_0, .p_30_12_12_0_0, .p_31_12_12_0_0, .p_28_4_4_0_0, .p_28_28_12_0_0, .p_28_28_28_0_0, .p_29_4_4_0_0, .p_29_28_12_0_0, .p_29_28_28_0_0, .p_29_29_13_0_0, .p_29_29_29_0_0, .p_31_31_31_0_0, .pk1_2_0_0_0, .pk1_2_2_0_0, .pk1_2_2_2_0, .pk1_18_0_0_0, .pk1_18_18_16_0, .pk1_18_18_18_0, .pk1_18_16_16_0, .pk1_30_0_0_0, .pk1_30_30_16_0, .pk1_30_30_30_0, .pk1_30_28_16_0, .pk1_30_28_28_0, .pk1_30_16_16_0, .pk2_29_29_0_0, .pk2_29_29_16_0, .pk2_29_29_29_0
]

/-! ### 2. O(1) 39-Book Checker (`fastFitsAnyBook`) & Monotonicity -/

def pickO69 (pw : ℕ) : BookId :=
  if Nat.ble pw 7150 then
    if Nat.ble pw 6990 then
      if Nat.ble pw 6930 then
        if Nat.ble pw 6500 then .m6500_o69
        else if Nat.ble pw 6800 then .m6800_o69
        else .m6930_o69
      else
        if Nat.ble pw 6960 then .m6960_o69 else .m6990_o69
    else
      if Nat.ble pw 7100 then
        if Nat.ble pw 7050 then .m7050_o69 else .m7100_o69
      else .m7150_o69
  else
    if Nat.ble pw 7640 then
      if Nat.ble pw 7400 then
        if Nat.ble pw 7200 then .m7200_o69
        else if Nat.ble pw 7250 then .m7250_o69
        else .m7400_o69
      else
        if Nat.ble pw 7510 then .m7510_o69
        else if Nat.ble pw 7550 then .m7550_o69
        else .m7640_o69
    else
      if Nat.ble pw 7850 then
        if Nat.ble pw 7700 then .m7700_o69
        else if Nat.ble pw 7740 then .m7740_o69
        else .m7850_o69
      else
        if Nat.ble pw 8000 then .m8000_o69 else .m8600_o69

def pickO68 (pw : ℕ) : BookId :=
  if Nat.ble pw 6800 then
    if Nat.ble pw 6440 then .m6440_o68
    else if Nat.ble pw 6660 then .m6660_o68
    else .m6800_o68
  else
    if Nat.ble pw 6820 then .m6820_o68
    else if Nat.ble pw 7100 then .m7100_o68
    else .m7600_o68

def pickO66 (pw : ℕ) : BookId :=
  if Nat.ble pw 7050 then
    if Nat.ble pw 6890 then
      if Nat.ble pw 5800 then .m5800_o66
      else if Nat.ble pw 6650 then .m6650_o66
      else .m6890_o66
    else
      if Nat.ble pw 6960 then .m6960_o66 else .m7050_o66
  else
    if Nat.ble pw 7250 then
      if Nat.ble pw 7170 then .m7170_o66 else .m7250_o66
    else
      if Nat.ble pw 7650 then .m7650_o66 else .m7770_o66

def fastFitsAnyBook (pc dc wc oC sC fP eP vP : ℕ) : Bool :=
  let pd := dc + eP
  let pw := wc + vP
  if Nat.ble pd 302 && Nat.ble pw 5130 then
    checkBook pc dc wc oC sC .ord_m3970_o65 fP eP vP ||
    checkBook pc dc wc oC sC .ord_m4310_o66 fP eP vP ||
    checkBook pc dc wc oC sC .ord_m4840_o68 fP eP vP ||
    checkBook pc dc wc oC sC .ord_m5130_o69 fP eP vP
  else if Nat.ble pd 950 && Nat.ble pw 8600 then
    checkBook pc dc wc oC sC (pickO69 pw) fP eP vP ||
    (Nat.ble pw 5830 && checkBook pc dc wc oC sC .m5830_o676 fP eP vP) ||
    (Nat.ble pw 7600 && checkBook pc dc wc oC sC (pickO68 pw) fP eP vP) ||
    (Nat.ble pw 7770 && checkBook pc dc wc oC sC (pickO66 pw) fP eP vP)
  else false

private theorem mem_allBooks (bk : BookId) : bk ∈ allBooks := by
  cases bk <;> decide

theorem fitsAnyBook_of_checkBook {pc dc wc oC sC fP eP vP : ℕ} {bk : BookId}
    (h : checkBook pc dc wc oC sC bk fP eP vP = true) :
    fitsAnyBook pc dc wc oC sC fP eP vP = true :=
  List.any_eq_true.mpr ⟨bk, mem_allBooks bk, h⟩

theorem fitsAnyBook_of_fast {pc dc wc oC sC fP eP vP : ℕ}
    (h : fastFitsAnyBook pc dc wc oC sC fP eP vP = true) :
    fitsAnyBook pc dc wc oC sC fP eP vP = true := by
  unfold fastFitsAnyBook at h
  dsimp only at h
  split at h
  · simp only [Bool.or_eq_true] at h
    rcases h with ((h1 | h2) | h3) | h4 <;> exact fitsAnyBook_of_checkBook ‹_›
  · split at h
    · simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with ((h1 | ⟨_, h2⟩) | ⟨_, h3⟩) | ⟨_, h4⟩ <;> exact fitsAnyBook_of_checkBook ‹_›
    · cases h

theorem checkBook_mono {pc dc wc oC sC f1 e1 v1 f2 e2 v2 : ℕ} {bk : BookId}
    (hf : f1 ≤ f2) (he : e1 ≤ e2) (hv : v1 ≤ v2)
    (h : checkBook pc dc wc oC sC bk f2 e2 v2 = true) :
    checkBook pc dc wc oC sC bk f1 e1 v1 = true := by
  unfold checkBook at h ⊢
  revert h
  rcases bookParams bk with ⟨bf, bg, bmw, boc, bsc⟩
  intro h
  simp only [Bool.and_eq_true, Nat.ble_eq] at h ⊢
  obtain ⟨⟨hd, hw⟩, hb⟩ := h
  have h1 : oC * e1 ≤ oC * e2 := Nat.mul_le_mul_left _ he
  have h2 : sC * v1 ≤ sC * v2 := Nat.mul_le_mul_left _ hv
  have h3 : (boc - oC) * (dc + e1) ≤ (boc - oC) * (dc + e2) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_left he _)
  have h4 : (bsc - sC) * (wc + v1) ≤ (bsc - sC) * (wc + v2) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_left hv _)
  exact ⟨⟨by omega, by omega⟩, by omega⟩

theorem fitsAnyBook_mono {pc dc wc oC sC f1 e1 v1 f2 e2 v2 : ℕ}
    (hf : f1 ≤ f2) (he : e1 ≤ e2) (hv : v1 ≤ v2)
    (h : fitsAnyBook pc dc wc oC sC f2 e2 v2 = true) :
    fitsAnyBook pc dc wc oC sC f1 e1 v1 = true := by
  obtain ⟨bk, hmem, hbk⟩ := List.any_eq_true.mp h
  exact List.any_eq_true.mpr ⟨bk, hmem, checkBook_mono hf he hv hbk⟩

/-! ### 3. Bounds, `ChoiceRec`, Tight Stage Permission & `PairEdge5` -/

def smaxMask (smask a : ℕ) : ℕ :=
  let s0 := if (smask &&& 1)  != 0 then forbidCutoff 0 a - 1 else 56
  let s1 := if (smask &&& 2)  != 0 then forbidCutoff 1 a - 1 else 56
  let s2 := if (smask &&& 4)  != 0 then forbidCutoff 2 a - 1 else 56
  let s3 := if (smask &&& 8)  != 0 then forbidCutoff 3 a - 1 else 56
  let s4 := if (smask &&& 16) != 0 then forbidCutoff 4 a - 1 else 56
  min s0 (min s1 (min s2 (min s3 s4)))

def heavyMinOf : ℕ → ℕ
  | 2 => 15
  | 3 => 11
  | 4 => 10
  | 5 => 8
  | 6 => 7
  | 7 => 1
  | _ => 99

def isDeepOf (a s : ℕ) : Bool :=
  (a == 2 && Nat.ble 25 s) || (a == 3 && Nat.ble 20 s) ||
  (a == 4 && Nat.ble 16 s) || (a == 5 && Nat.ble 10 s) ||
  (a == 6 && Nat.ble 9 s)  || Nat.ble 7 a

def pairEdge5B (a1 s1 a2 s2 : ℕ) : Bool :=
  let asum := a1 + a2
  let ssum := s1 + s2
  (Nat.ble 4 asum && Nat.ble 50 ssum) ||
  (Nat.ble 5 asum && Nat.ble 45 ssum) ||
  (Nat.ble 6 asum && Nat.ble 40 ssum) ||
  (Nat.ble 7 asum && Nat.ble 21 ssum) ||
  (Nat.ble 8 asum && Nat.ble 19 ssum) ||
  (Nat.ble 9 asum && Nat.ble 2 ssum)

theorem pairEdge5_of_bool {a1 s1 a2 s2 : ℕ} (h : pairEdge5B a1 s1 a2 s2 = true) :
    PairBanks.PairEdge5 a1 s1 a2 s2 := by
  unfold pairEdge5B at h
  unfold PairBanks.PairEdge5
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at h
  rcases h with (((((h1 | h2) | h3) | h4) | h5) | h6)
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6))))

theorem pairEdge5_mono {a1 s1 a2 s2 s1' s2' : ℕ}
    (h1 : s1 ≤ s1') (h2 : s2 ≤ s2') (he : PairBanks.PairEdge5 a1 s1 a2 s2) :
    PairBanks.PairEdge5 a1 s1' a2 s2' := by
  rcases he with ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩
  · exact Or.inl ⟨ha, by omega⟩
  · exact Or.inr (Or.inl ⟨ha, by omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨ha, by omega⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, by omega⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, by omega⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ha, by omega⟩))))

/-- Tight stage permission predicate: pins `solo 5/6/7` to exact `slo = 31/36/42`
so `LowWeight` thresholds `304709 / 303359 / 301514` match their companion `Fin 56` indices `34 / 40 / 47`! -/
def stageAllowedTight (amask wMode dMode : ℕ) (hh1p : Bool) (a slo : ℕ) (allowS2 : Bool) : StageId → Bool
  | .h0 k => ((amask >>> k.val) &&& 1) == 1
  | .hR k => ((amask >>> k.val) &&& 1) == 1
  | .h1p  => hh1p
  | .w4   => wMode == 1
  | .d4   => dMode == 1
  | .wd   => wMode == 2
  | .dd   => dMode == 2
  | .k3   =>
    (a == 2 && Nat.ble 41 slo) || (a == 3 && Nat.ble 39 slo) ||
    (a == 4 && Nat.ble 31 slo) || (a == 5 && Nat.ble 17 slo) ||
    (Nat.ble 6 a && Nat.ble 1 slo)
  | .k3z  =>
    (a == 2 && Nat.ble 41 slo) || (a == 3 && Nat.ble 39 slo) ||
    (a == 4 && Nat.ble 31 slo) || (a == 5 && Nat.ble 17 slo) ||
    (Nat.ble 6 a && Nat.ble 1 slo)
  | .solo idx =>
    let n := idx.val
    if n < 5 then allowS2 && a == 2 && (slo == 31 || slo == 36 || slo == 42)
    else if n == 5 then allowS2 && a == 2 && slo == 31
    else if n == 6 then allowS2 && a == 2 && slo == 36
    else if n == 7 then allowS2 && a == 2 && slo == 42
    else if n == 8 then false
    else if n < 15 then a == 3 && Nat.ble 24 slo
    else if n < 21 then a == 3 && Nat.ble 26 slo
    else if n == 21 then a == 3 && Nat.ble 29 slo
    else if n == 22 then a == 3 && Nat.ble 35 slo
    else if n == 23 then a == 3 && Nat.ble 40 slo
    else if n < 30 then a == 4 && Nat.ble 16 slo
    else if n == 30 then a == 4 && Nat.ble 20 slo
    else if n == 31 then a == 4 && Nat.ble 26 slo
    else if n == 32 then a == 4 && Nat.ble 34 slo
    else if n == 33 then a == 4 && Nat.ble 37 slo
    else if n == 34 then a == 4 && Nat.ble 38 slo
    else if n == 35 then a == 4 && Nat.ble 39 slo
    else if n == 36 then a == 4 && Nat.ble 44 slo
    else if n < 43 then a == 5 && Nat.ble 13 slo
    else if n == 43 then a == 5 && Nat.ble 9 slo
    else if n < 50 then a == 6 && Nat.ble 9 slo
    else if n == 50 then a == 6 && Nat.ble 7 slo
    else if n == 51 then a == 7 && Nat.ble 6 slo
    else if n == 52 then a == 3 && Nat.ble 43 slo
    else if n == 53 then a == 3 && Nat.ble 45 slo
    else if n == 54 then a == 5 && Nat.ble 25 slo
    else a == 5 && Nat.ble 35 slo

structure ChoiceRec where
  a : ℕ
  slo : ℕ
  shi : ℕ
  f1 : ℕ
  e1 : ℕ
  v1 : ℕ
  f2 : ℕ
  e2 : ℕ
  v2 : ℕ
  k1 : ℕ    -- 0=early, 1=norm, 2=o2, 3=lw
  id1 : ℕ
  k2 : ℕ
  id2 : ℕ
  has2 : Bool
  isLW : Bool
  deriving DecidableEq

def entryOk (amask wMode dMode : ℕ) (hh1p allowS2 : Bool)
    (a slo shi k idx f e v : ℕ) : Bool :=
  if k == 0 then
    Nat.ble (idx + 1) numEarly &&
    let ent := earlyAt idx
    ent.a == a && Nat.ble shi ent.s &&
    Nat.ble ent.totalCap f && e == 0 && v == 0 &&
    ent.ids.all (stageAllowedTight amask wMode dMode hh1p a slo allowS2)
  else if k == 1 then
    Nat.ble (idx + 1) numNorm &&
    let ent := normAt idx
    ent.a == a && Nat.ble shi ent.s &&
    Nat.ble ent.fee f && Nat.ble ent.eStop e && Nat.ble ent.vStop v &&
    ent.ids.all (stageAllowedTight amask wMode dMode hh1p a slo allowS2)
  else if k == 2 then
    Nat.ble 2 a && Nat.ble a 7 && Nat.ble 1 idx && Nat.ble idx 30 &&
    Nat.ble shi idx && Nat.ble (smallCap a idx) f && e == 0 && v == 0
  else
    false

def choiceRecOk (amask wMode dMode : ℕ) (hh1p allowS2 : Bool) (iv : ChoiceRec) : Bool :=
  if iv.isLW then
    iv.a == 2 &&
    ((iv.slo == 31 && Nat.ble iv.shi 35) ||
     (iv.slo == 36 && Nat.ble iv.shi 41) ||
     (iv.slo == 42 && Nat.ble iv.shi 48)) &&
    iv.k1 == 3 && Nat.ble lowFee iv.f1 && iv.e1 == 0 && iv.v1 == 0 && !iv.has2
  else
    entryOk amask wMode dMode hh1p allowS2 iv.a iv.slo iv.shi iv.k1 iv.id1 iv.f1 iv.e1 iv.v1 &&
    (!iv.has2 || entryOk amask wMode dMode hh1p allowS2 iv.a iv.slo iv.shi iv.k2 iv.id2 iv.f2 iv.e2 iv.v2)

/-! ### 4. Bounding Box Summaries, Affine Fees & Choice Covering -/

structure Box where
  f : ℕ
  e : ℕ
  v : ℕ
  deriving DecidableEq

structure BoxPair where
  b1 : Box
  b2 : Box
  h2 : Bool
  deriving DecidableEq

def ChoiceRec.box1 (x : ChoiceRec) : Box := ⟨x.f1, x.e1, x.v1⟩
def ChoiceRec.box2 (x : ChoiceRec) : Box := ⟨x.f2, x.e2, x.v2⟩

def ChoiceRec.pick (x : ChoiceRec) (c : Bool) : Box :=
  if c then x.box2 else x.box1

def BoxPair.pick (bp : BoxPair) (c : Bool) : Box :=
  if c then bp.b2 else bp.b1

def boxMax (a b : Box) : Box := ⟨max a.f b.f, max a.e b.e, max a.v b.v⟩

def boxSummaryStep (acc : BoxPair) (x : ChoiceRec) : BoxPair :=
  ⟨boxMax acc.b1 x.box1,
   if x.has2 then boxMax acc.b2 x.box2 else acc.b2,
   acc.h2 && x.has2⟩

def boxSummary (s : List ChoiceRec) : BoxPair :=
  s.foldl boxSummaryStep ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, true⟩

private theorem boxSummary_foldl_le (s : List ChoiceRec) (acc : BoxPair) :
    acc.b1.f ≤ (s.foldl boxSummaryStep acc).b1.f ∧
    acc.b1.e ≤ (s.foldl boxSummaryStep acc).b1.e ∧
    acc.b1.v ≤ (s.foldl boxSummaryStep acc).b1.v ∧
    acc.b2.f ≤ (s.foldl boxSummaryStep acc).b2.f ∧
    acc.b2.e ≤ (s.foldl boxSummaryStep acc).b2.e ∧
    acc.b2.v ≤ (s.foldl boxSummaryStep acc).b2.v ∧
    ((s.foldl boxSummaryStep acc).h2 = true → acc.h2 = true) := by
  induction s generalizing acc with
  | nil => exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, id⟩
  | cons y ys ih =>
    simp only [List.foldl_cons]
    have h1 := ih (boxSummaryStep acc y)
    have hb2f : acc.b2.f ≤ (boxSummaryStep acc y).b2.f := by
      unfold boxSummaryStep; dsimp only; split_ifs
      · exact Nat.le_max_left _ _
      · exact le_rfl
    have hb2e : acc.b2.e ≤ (boxSummaryStep acc y).b2.e := by
      unfold boxSummaryStep; dsimp only; split_ifs
      · exact Nat.le_max_left _ _
      · exact le_rfl
    have hb2v : acc.b2.v ≤ (boxSummaryStep acc y).b2.v := by
      unfold boxSummaryStep; dsimp only; split_ifs
      · exact Nat.le_max_left _ _
      · exact le_rfl
    refine ⟨(Nat.le_max_left _ _).trans h1.1, (Nat.le_max_left _ _).trans h1.2.1,
      (Nat.le_max_left _ _).trans h1.2.2.1, hb2f.trans h1.2.2.2.1,
      hb2e.trans h1.2.2.2.2.1, hb2v.trans h1.2.2.2.2.2.1, fun hh => ?_⟩
    exact ((Bool.and_eq_true _ _).mp (h1.2.2.2.2.2.2 hh)).1

theorem mem_boxSummary_le {x : ChoiceRec} {s : List ChoiceRec} (hx : x ∈ s) :
    x.box1.f ≤ (boxSummary s).b1.f ∧ x.box1.e ≤ (boxSummary s).b1.e ∧ x.box1.v ≤ (boxSummary s).b1.v ∧
    ((boxSummary s).h2 = true → x.has2 = true ∧
      x.box2.f ≤ (boxSummary s).b2.f ∧ x.box2.e ≤ (boxSummary s).b2.e ∧ x.box2.v ≤ (boxSummary s).b2.v) := by
  suffices ∀ acc : BoxPair,
      x.box1.f ≤ (s.foldl boxSummaryStep acc).b1.f ∧
      x.box1.e ≤ (s.foldl boxSummaryStep acc).b1.e ∧
      x.box1.v ≤ (s.foldl boxSummaryStep acc).b1.v ∧
      ((s.foldl boxSummaryStep acc).h2 = true →
        x.has2 = true ∧
        x.box2.f ≤ (s.foldl boxSummaryStep acc).b2.f ∧
        x.box2.e ≤ (s.foldl boxSummaryStep acc).b2.e ∧
        x.box2.v ≤ (s.foldl boxSummaryStep acc).b2.v) by
    exact this ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, true⟩
  induction s with
  | nil => cases hx
  | cons y ys ih =>
    intro acc
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · have h1 := boxSummary_foldl_le ys (boxSummaryStep acc x)
      refine ⟨(Nat.le_max_right _ _).trans h1.1, (Nat.le_max_right _ _).trans h1.2.1,
        (Nat.le_max_right _ _).trans h1.2.2.1, fun hh => ?_⟩
      have hx2 : x.has2 = true := ((Bool.and_eq_true _ _).mp (h1.2.2.2.2.2.2 hh)).2
      have h2f : x.box2.f ≤ (boxSummaryStep acc x).b2.f := by
        unfold boxSummaryStep; simp [hx2, boxMax]
      have h2e : x.box2.e ≤ (boxSummaryStep acc x).b2.e := by
        unfold boxSummaryStep; simp [hx2, boxMax]
      have h2v : x.box2.v ≤ (boxSummaryStep acc x).b2.v := by
        unfold boxSummaryStep; simp [hx2, boxMax]
      exact ⟨hx2, h2f.trans h1.2.2.2.1, h2e.trans h1.2.2.2.2.1, h2v.trans h1.2.2.2.2.2.1⟩
    · exact ih hmem _

def affineFeeK : ℕ → ℕ
  | 0 => 3607979292341660
  | 1 => 3607979292341660
  | 2 => 3607979292341660
  | 3 => 3607979292341660
  | 4 => 3607979292341660
  | _ => 0

def affFeeForMask (naSlots km : ℕ) : ℕ :=
  (if ((naSlots ||| km) &&& 1)  == 0 then affineFeeK 0 else 0) +
  (if ((naSlots ||| km) &&& 2)  == 0 then affineFeeK 1 else 0) +
  (if ((naSlots ||| km) &&& 4)  == 0 then affineFeeK 2 else 0) +
  (if ((naSlots ||| km) &&& 8)  == 0 then affineFeeK 3 else 0) +
  (if ((naSlots ||| km) &&& 16) == 0 then affineFeeK 4 else 0)

def sumBoxesMask (naSlots km : ℕ) : List (ℕ × Box) → Box
  | [] => ⟨affFeeForMask naSlots km, 0, 0⟩
  | (sm, b) :: rest =>
    let r := sumBoxesMask naSlots km rest
    if (sm &&& (31 - km)) == 0 then r
    else ⟨r.f + b.f, r.e + b.e, r.v + b.v⟩

theorem sumBoxesMask_mono (naSlots km : ℕ) (l1 l2 : List (ℕ × Box))
    (hlen : l1.length = l2.length)
    (hsm : ∀ i (h1 : i < l1.length) (h2 : i < l2.length), (l1[i]'h1).1 = (l2[i]'h2).1)
    (hle : ∀ i (h1 : i < l1.length) (h2 : i < l2.length),
      (l1[i]'h1).2.f ≤ (l2[i]'h2).2.f ∧ (l1[i]'h1).2.e ≤ (l2[i]'h2).2.e ∧ (l1[i]'h1).2.v ≤ (l2[i]'h2).2.v) :
    (sumBoxesMask naSlots km l1).f ≤ (sumBoxesMask naSlots km l2).f ∧
    (sumBoxesMask naSlots km l1).e ≤ (sumBoxesMask naSlots km l2).e ∧
    (sumBoxesMask naSlots km l1).v ≤ (sumBoxesMask naSlots km l2).v := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => exact ⟨le_rfl, le_rfl, le_rfl⟩
    | cons _ _ => cases hlen
  | cons a1 t1 ih =>
    cases l2 with
    | nil => cases hlen
    | cons a2 t2 =>
      have hlen' : t1.length = t2.length := by simpa using hlen
      have hsm0 : a1.1 = a2.1 := hsm 0 (by simp) (by simp)
      have hle0 := hle 0 (by simp) (by simp)
      have hih := ih t2 hlen'
        (fun i h1 h2 => hsm (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))
        (fun i h1 h2 => hle (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))
      simp only [sumBoxesMask, hsm0]
      split_ifs
      · exact hih
      · exact ⟨Nat.add_le_add hih.1 hle0.1, Nat.add_le_add hih.2.1 hle0.2.1, Nat.add_le_add hih.2.2 hle0.2.2⟩

def anyValidChoiceAux (f : List Bool → Bool) (acc : List Bool) : List Bool → Bool
  | [] => f acc.reverse
  | false :: rest => anyValidChoiceAux f (false :: acc) rest
  | true  :: rest => anyValidChoiceAux f (false :: acc) rest || anyValidChoiceAux f (true :: acc) rest

def ValidChoices (hs cs : List Bool) : Prop :=
  cs.length = hs.length ∧ ∀ i (h1 : i < cs.length) (h2 : i < hs.length), cs[i]'h1 = true → hs[i]'h2 = true

private theorem exists_of_anyValidChoiceAux (f : List Bool → Bool) (acc hs : List Bool)
    (h : anyValidChoiceAux f acc hs = true) :
    ∃ cs : List Bool, ValidChoices hs cs ∧ f (acc.reverse ++ cs) = true := by
  induction hs generalizing acc with
  | nil =>
    simp only [anyValidChoiceAux] at h
    exact ⟨[], ⟨rfl, fun _ h1 _ _ => by omega⟩, by simpa using h⟩
  | cons b bs ih =>
    cases b
    · simp only [anyValidChoiceAux] at h
      obtain ⟨cs, ⟨hlen, hok⟩, hf⟩ := ih (false :: acc) h
      refine ⟨false :: cs, ⟨by simp [hlen], fun i h1 h2 hc => ?_⟩, by simpa [List.append_assoc] using hf⟩
      cases i with
      | zero => simp at hc
      | succ j => exact hok j (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2) hc
    · simp only [anyValidChoiceAux, Bool.or_eq_true] at h
      rcases h with h0 | h1
      · obtain ⟨cs, ⟨hlen, hok⟩, hf⟩ := ih (false :: acc) h0
        refine ⟨false :: cs, ⟨by simp [hlen], fun i h1 h2 hc => ?_⟩, by simpa [List.append_assoc] using hf⟩
        cases i with
        | zero => simp at hc
        | succ j => exact hok j (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2) hc
      · obtain ⟨cs, ⟨hlen, hok⟩, hf⟩ := ih (true :: acc) h1
        refine ⟨true :: cs, ⟨by simp [hlen], fun i h1 h2 hc => ?_⟩, by simpa [List.append_assoc] using hf⟩
        cases i with
        | zero => rfl
        | succ j => exact hok j (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2) hc

def pickBoxes (bps : List BoxPair) (cs : List Bool) : List Box :=
  (bps.zip cs).map (fun (bp, c) => bp.pick c)

def pickChoices (xs : List ChoiceRec) (cs : List Bool) : List Box :=
  (xs.zip cs).map (fun (x, c) => x.pick c)

def profClosesConcrete (naSlots : ℕ) (part : List ℕ) (bs : List Box) (pid : ProfId) : Bool :=
  let (pc, dc, wc, oC, sC) := profParams pid
  let tot := sumBoxesMask naSlots (profKillMask pid) (part.zip bs)
  fitsAnyBook pc dc wc oC sC tot.f tot.e tot.v

def coversChoices (bprofs : List ProfId) (naSlots : ℕ) (part : List ℕ) (bps : List BoxPair) : Bool :=
  anyValidChoiceAux (fun cs =>
    let bs := pickBoxes bps cs
    bprofs.any (fun pid =>
      let (pc, dc, wc, oC, sC) := profParams pid
      let tot := sumBoxesMask naSlots (profKillMask pid) (part.zip bs)
      fastFitsAnyBook pc dc wc oC sC tot.f tot.e tot.v))
    [] (bps.map BoxPair.h2)

theorem exists_of_coversChoices {bprofs : List ProfId} {naSlots : ℕ} {part : List ℕ}
    {cur : List (List ChoiceRec)} {xs : List ChoiceRec}
    (hlen : xs.length = cur.length)
    (hmem : ∀ i (h1 : i < xs.length) (h2 : i < cur.length), xs[i]'h1 ∈ cur[i]'h2)
    (hcov : coversChoices bprofs naSlots part (cur.map boxSummary) = true) :
    ∃ pid ∈ bprofs, ∃ cs : List Bool,
      cs.length = xs.length ∧
      (∀ i (h1 : i < cs.length) (h2 : i < xs.length), cs[i]'h1 = true → (xs[i]'h2).has2 = true) ∧
      profClosesConcrete naSlots part (pickChoices xs cs) pid = true := by
  unfold coversChoices at hcov
  obtain ⟨cs, ⟨hcslen, hcsok⟩, hany⟩ := exists_of_anyValidChoiceAux _ [] _ hcov
  simp only [List.reverse_nil, List.nil_append] at hany
  obtain ⟨pid, hpid, hfast⟩ := List.any_eq_true.mp hany
  have hlen_cs : cs.length = xs.length := by simp at hcslen; omega
  refine ⟨pid, hpid, cs, hlen_cs, ?_, ?_⟩
  · intro i h1 h2 hc
    have hi_cur : i < cur.length := by omega
    have hsum := mem_boxSummary_le (hmem i h2 hi_cur)
    have h2t : (boxSummary (cur[i]'hi_cur)).h2 = true := by
      have := hcsok i h1 (by simp; omega) hc
      simpa using this
    exact (hsum.2.2.2 h2t).1
  · unfold profClosesConcrete
    have hfits := fitsAnyBook_of_fast hfast
    have hsum := sumBoxesMask_mono naSlots (profKillMask pid)
      (part.zip (pickChoices xs cs)) (part.zip (pickBoxes (cur.map boxSummary) cs))
      (by simp [pickChoices, pickBoxes, hlen, hlen_cs])
      (fun i h1 h2 => by simp [List.getElem_zip])
      (fun i h1 h2 => by
        simp only [List.length_zip, pickChoices, pickBoxes, List.length_map] at h1 h2
        have hi_x : i < xs.length := by omega
        have hi_c : i < cur.length := by omega
        have hi_cs : i < cs.length := by omega
        simp only [List.getElem_zip, pickChoices, pickBoxes, List.getElem_map]
        have hm := mem_boxSummary_le (hmem i hi_x hi_c)
        cases hc : cs[i]'hi_cs
        · simp only [ChoiceRec.pick, BoxPair.pick, Bool.false_eq_true, ↓reduceIte]
          exact ⟨hm.1, hm.2.1, hm.2.2.1⟩
        · simp only [ChoiceRec.pick, BoxPair.pick, ↓reduceIte]
          have h2t : (boxSummary (cur[i]'hi_c)).h2 = true := by
            have := hcsok i hi_cs (by simp; omega) hc
            simpa using this
          have := hm.2.2.2 h2t
          exact ⟨this.2.1, this.2.2.1, this.2.2.2⟩)
    exact fitsAnyBook_mono hsum.1 hsum.2.1 hsum.2.2 hfits

/-! ### 5. Fast Splitter + `checkBBoxOnly` -/

def hasMixedE1 (s : List ChoiceRec) : Bool :=
  s.any (fun x => x.e1 == 0) && s.any (fun x => x.e1 != 0)

def findMixedIdxAux : ℕ → List (List ChoiceRec) → Option ℕ
  | _, [] => none
  | i, s :: rest => if hasMixedE1 s then some i else findMixedIdxAux (i + 1) rest

def findLongestIdxAux : ℕ → Option (ℕ × ℕ) → List (List ChoiceRec) → Option ℕ
  | _, best, [] => best.map Prod.fst
  | i, best, s :: rest =>
    let n := s.length
    let best' :=
      if 1 < n then
        match best with
        | none => some (i, n)
        | some (_, bn) => if bn < n then some (i, n) else best
      else best
    findLongestIdxAux (i + 1) best' rest

def findSplitIdx (sets : List (List ChoiceRec)) : Option ℕ :=
  match findMixedIdxAux 0 sets with
  | some i => some i
  | none => findLongestIdxAux 0 none sets

def splitChoiceList (s : List ChoiceRec) : List ChoiceRec × List ChoiceRec :=
  let s0 := s.filter (fun x => x.e1 == 0)
  let s1 := s.filter (fun x => x.e1 != 0)
  if !s0.isEmpty && !s1.isEmpty then (s0, s1)
  else
    let m := s.length / 2
    (s.take m, s.drop m)

theorem mem_splitChoiceList {x : ChoiceRec} {s : List ChoiceRec} (hx : x ∈ s) :
    x ∈ (splitChoiceList s).1 ∨ x ∈ (splitChoiceList s).2 := by
  unfold splitChoiceList
  dsimp only
  split_ifs
  · by_cases he : x.e1 = 0
    · left; exact List.mem_filter.mpr ⟨hx, by simp [he]⟩
    · right; exact List.mem_filter.mpr ⟨hx, by simp [he]⟩
  · have hsp : s = s.take (s.length / 2) ++ s.drop (s.length / 2) := (List.take_append_drop _ _).symm
    rw [hsp, List.mem_append] at hx
    exact hx

def checkBBoxOnly : ℕ → List ProfId → ℕ → List ℕ → List (List ChoiceRec) → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, bprofs, naSlots, part, sets =>
    if coversChoices bprofs naSlots part (sets.map boxSummary) then true
    else
      match findSplitIdx sets with
      | none => false
      | some idx =>
        let (s1, s2) := splitChoiceList (sets.getD idx [])
        checkBBoxOnly fuel bprofs naSlots part (sets.set idx s1) &&
        checkBBoxOnly fuel bprofs naSlots part (sets.set idx s2)

theorem exists_prof_of_checkBBoxOnly (fuel : ℕ) (bprofs : List ProfId) (naSlots : ℕ)
    (part : List ℕ) (sets : List (List ChoiceRec))
    (hchk : checkBBoxOnly fuel bprofs naSlots part sets = true)
    (xs : List ChoiceRec) (hlen : xs.length = sets.length)
    (hmem : ∀ i (h1 : i < xs.length) (h2 : i < sets.length), xs[i]'h1 ∈ sets[i]'h2) :
    ∃ pid ∈ bprofs, ∃ cs : List Bool,
      cs.length = xs.length ∧
      (∀ i (h1 : i < cs.length) (h2 : i < xs.length), cs[i]'h1 = true → (xs[i]'h2).has2 = true) ∧
      profClosesConcrete naSlots part (pickChoices xs cs) pid = true := by
  induction fuel generalizing sets with
  | zero => simp [checkBBoxOnly] at hchk
  | succ f ih =>
    unfold checkBBoxOnly at hchk
    dsimp only at hchk
    split at hchk
    · rename_i hcov
      exact exists_of_coversChoices hlen hmem hcov
    · split at hchk
      · cases hchk
      · rename_i idx _
        simp only [Bool.and_eq_true] at hchk
        obtain ⟨h1, h2⟩ := hchk
        by_cases hidx : idx < sets.length
        · have hx_in : xs[idx]'(by omega) ∈ (sets[idx]'hidx) := hmem idx (by omega) hidx
          have hgetD : sets.getD idx [] = sets[idx]'hidx := by simp [List.getD, hidx]
          rw [← hgetD] at hx_in
          rcases mem_splitChoiceList hx_in with hin1 | hin2
          · apply ih (sets.set idx (splitChoiceList (sets.getD idx [])).1) h1 (by simpa using hlen)
            intro i hi1 hi2
            by_cases heq : i = idx
            · subst heq; simpa [List.getElem_set_self] using hin1
            · rw [List.getElem_set_ne (Ne.symm heq)]; exact hmem i hi1 (by simpa using hi2)
          · apply ih (sets.set idx (splitChoiceList (sets.getD idx [])).2) h2 (by simpa using hlen)
            intro i hi1 hi2
            by_cases heq : i = idx
            · subst heq; simpa [List.getElem_set_self] using hin2
            · rw [List.getElem_set_ne (Ne.symm heq)]; exact hmem i hi1 (by simpa using hi2)
        · have hset : sets.set idx (splitChoiceList (sets.getD idx [])).1 = sets :=
            List.set_eq_of_length_le (Nat.le_of_not_lt hidx)
          rw [hset] at h1
          exact ih sets h1 hlen hmem

/-! ### 6. Box-Level `PairEdge5` Maximal Independent Set Hybrid Engine -/

def boxAdj (cur : List (List ChoiceRec)) : List ℕ :=
  let m := cur.length
  (List.range m).map (fun i =>
    let si := cur.getD i []
    (List.range m).foldl (fun acc j =>
      if i == j then acc
      else
        let sj := cur.getD j []
        if si.all (fun xi => sj.all (fun xj => pairEdge5B xi.a xi.slo xj.a xj.slo)) then
          acc ||| (1 <<< j)
        else acc) 0)

def isIndepMask (m : ℕ) (adj : List ℕ) (mask : ℕ) : Bool :=
  (List.range m).all (fun i =>
    if ((mask >>> i) &&& 1) == 1 then (mask &&& adj.getD i 0) == 0 else true)

def isMaximalIndep (m : ℕ) (adj : List ℕ) (mask : ℕ) : Bool :=
  isIndepMask m adj mask &&
  (List.range m).all (fun i =>
    if ((mask >>> i) &&& 1) == 0 then (mask &&& adj.getD i 0) != 0 else true)

def allMis (m : ℕ) (adj : List ℕ) : List ℕ :=
  (List.range (1 <<< m)).filter (isMaximalIndep m adj)

private theorem bit_eq_if_testBit (x i : ℕ) :
    ((x >>> i) &&& 1) = if x.testBit i then 1 else 0 := by
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
  have hlt : x / 2 ^ i % 2 < 2 := Nat.mod_lt _ (by decide)
  by_cases h : x / 2 ^ i % 2 = 1 <;> simp [h] <;> omega

private theorem testBit_one_shiftLeft (i j : ℕ) :
    (1 <<< i).testBit j = decide (j = i) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
  by_cases h : i = j <;> simp [h, eq_comm]

private theorem bit_or_one_shift (mask i j : ℕ) :
    (((mask ||| (1 <<< i)) >>> j) &&& 1) =
      if j = i then 1 else ((mask >>> j) &&& 1) := by
  rw [bit_eq_if_testBit, bit_eq_if_testBit, Nat.testBit_or, testBit_one_shiftLeft]
  by_cases h : j = i <;> simp [h]

private theorem testBit_eq_zero_of_and_eq_zero {a b k : ℕ}
    (h : (a &&& b) = 0) (ha : ((a >>> k) &&& 1) = 1) : ((b >>> k) &&& 1) = 0 := by
  rw [bit_eq_if_testBit] at ha ⊢
  have hat : a.testBit k = true := by cases ht : a.testBit k <;> simp_all
  have h0 : (a &&& b).testBit k = false := by rw [h]; exact Nat.zero_testBit k
  rw [Nat.testBit_and, hat, Bool.true_and] at h0
  simp [h0]

private theorem and_eq_zero_of_bits {a b : ℕ}
    (h : ∀ k, ((a >>> k) &&& 1) = 1 → ((b >>> k) &&& 1) = 0) : (a &&& b) = 0 := by
  apply Nat.eq_of_testBit_eq; intro k
  simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff]
  cases ha : a.testBit k
  · exact Or.inl rfl
  · right
    have hb := h k (by rw [bit_eq_if_testBit, ha]; rfl)
    rw [bit_eq_if_testBit] at hb
    cases hbt : b.testBit k <;> simp_all

private theorem bit_two_pow_sub_one {m i : ℕ} (hi : i < m) :
    ((((1 <<< m) - 1) >>> i) &&& 1) = 1 := by
  rw [bit_eq_if_testBit, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
  simp [hi]

private theorem countP_zero_lt (m bad j : ℕ) (hj : j < m) (hj0 : ((bad >>> j) &&& 1) = 0) :
    (List.range m).countP (fun t => (((bad ||| (1 <<< j)) >>> t) &&& 1) == 0) <
    (List.range m).countP (fun t => ((bad >>> t) &&& 1) == 0) := by
  suffices ∀ n, (j < n →
      (List.range n).countP (fun t => (((bad ||| (1 <<< j)) >>> t) &&& 1) == 0) <
      (List.range n).countP (fun t => ((bad >>> t) &&& 1) == 0)) ∧
      (¬ j < n →
      (List.range n).countP (fun t => (((bad ||| (1 <<< j)) >>> t) &&& 1) == 0) =
      (List.range n).countP (fun t => ((bad >>> t) &&& 1) == 0)) from (this m).1 hj
  intro n
  induction n with
  | zero => exact ⟨fun h => by omega, fun _ => rfl⟩
  | succ k ih =>
    simp only [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil]
    rw [bit_or_one_shift]
    constructor
    · intro hjk
      by_cases heq : k = j
      · subst heq
        have he := ih.2 (by omega)
        simp only [↓reduceIte, hj0, beq_self_eq_true, Nat.add_zero]
        have h1 : ((1 : ℕ) == 0) = false := rfl
        rw [h1, he]; simp
      · have hlt := ih.1 (by omega)
        simp only [heq, ↓reduceIte]
        omega
    · intro hge
      have hne : k ≠ j := by omega
      have he := ih.2 (by omega)
      simp only [hne, ↓reduceIte, he]

/-- Every independent subset `bad` of a symmetric adjacency graph on `m` vertices extends to a
maximal independent set `f ∈ allMis m adj` (so `i ∉ f → i ∉ bad`). -/
theorem exists_maximal_indep_subset {m : ℕ} {adj : List ℕ}
    (hsym : ∀ i < m, ∀ j < m, ((adj.getD i 0 >>> j) &&& 1) = 1 → ((adj.getD j 0 >>> i) &&& 1) = 1)
    (hirref : ∀ i < m, ((adj.getD i 0 >>> i) &&& 1) = 0)
    (hbound : ∀ i < m, adj.getD i 0 < 1 <<< m)
    {bad : ℕ} (hlt : bad < 1 <<< m) (hind : isIndepMask m adj bad = true) :
    ∃ f ∈ allMis m adj, (∀ i < m, ((f >>> i) &&& 1) = 0 → ((bad >>> i) &&& 1) = 0) := by
  suffices ∀ fuel bad,
      (List.range m).countP (fun t => ((bad >>> t) &&& 1) == 0) ≤ fuel →
      bad < 1 <<< m → isIndepMask m adj bad = true →
      ∃ f ∈ allMis m adj, (∀ i < m, ((f >>> i) &&& 1) = 0 → ((bad >>> i) &&& 1) = 0) by
    exact this _ bad le_rfl hlt hind
  intro fuel
  induction fuel with
  | zero =>
    intro bad hle hlt' hind'
    have hmax : isMaximalIndep m adj bad = true := by
      unfold isMaximalIndep
      simp only [hind', Bool.true_and, List.all_eq_true, List.mem_range]
      intro i hi
      have h0 : (List.range m).countP (fun t => ((bad >>> t) &&& 1) == 0) = 0 := Nat.le_zero.mp hle
      have hne : (((bad >>> i) &&& 1) == 0) = false :=
        Bool.eq_false_iff.mpr ((List.countP_eq_zero.mp h0) i (List.mem_range.mpr hi))
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
    exact ⟨bad, List.mem_filter.mpr ⟨List.mem_range.mpr hlt', hmax⟩, fun _ _ h0 => h0⟩
  | succ k ih =>
    intro bad hle hlt' hind'
    by_cases hmax : isMaximalIndep m adj bad = true
    · exact ⟨bad, List.mem_filter.mpr ⟨List.mem_range.mpr hlt', hmax⟩, fun _ _ h0 => h0⟩
    · unfold isMaximalIndep at hmax
      simp only [hind', Bool.true_and, Bool.not_eq_true, List.all_eq_false, List.mem_range] at hmax
      obtain ⟨j, hj, hfail⟩ := hmax
      split_ifs at hfail with hj0
      · simp only [bne_eq_false_iff_eq] at hfail
        have hj0' : ((bad >>> j) &&& 1) = 0 := by simpa using hj0
        let bad' := bad ||| (1 <<< j)
        have hcnt_lt : (List.range m).countP (fun t => ((bad' >>> t) &&& 1) == 0) <
            (List.range m).countP (fun t => ((bad >>> t) &&& 1) == 0) :=
          countP_zero_lt m bad j hj hj0'
        have hlt'_bad' : bad' < 1 <<< m := by
          have h1 : 1 <<< j < 1 <<< m := by
            rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, one_mul]
            exact Nat.pow_lt_pow_right (by decide) hj
          have h2 : bad < 2 ^ m := by simpa [Nat.shiftLeft_eq] using hlt'
          have h3 : 2 ^ j < 2 ^ m := by simpa [Nat.shiftLeft_eq] using h1
          have h4 := Nat.or_lt_two_pow h2 h3
          simpa [bad', Nat.shiftLeft_eq] using h4
        have hind_bad' : isIndepMask m adj bad' = true := by
          unfold isIndepMask
          rw [List.all_eq_true]
          intro i hi
          rw [List.mem_range] at hi
          simp only [bad', bit_or_one_shift]
          by_cases hbit : ((if i = j then 1 else ((bad >>> i) &&& 1)) == 1) = true
          · simp only [hbit, ↓reduceIte, beq_iff_eq]
            apply and_eq_zero_of_bits
            intro t ht
            by_cases hij : i = j
            · rw [hij]
              rw [bit_or_one_shift] at ht
              by_cases htj : t = j
              · rw [htj]; exact hirref j hj
              · simp only [htj, ↓reduceIte] at ht
                exact testBit_eq_zero_of_and_eq_zero hfail ht
            · have hi_bit : ((bad >>> i) &&& 1) = 1 := by
                simp only [hij, ↓reduceIte, beq_iff_eq] at hbit; exact hbit
              have hi_ind : (bad &&& adj.getD i 0) = 0 := by
                have := List.all_eq_true.mp hind' i (List.mem_range.mpr hi)
                simpa [hi_bit] using this
              rw [bit_or_one_shift] at ht
              by_cases htj : t = j
              · rw [htj]
                by_contra hne
                have hle1 : ((adj.getD i 0 >>> j) &&& 1) ≤ 1 := Nat.and_le_right
                have h1 : ((adj.getD i 0 >>> j) &&& 1) = 1 := by omega
                have h2 := hsym i hi j hj h1
                have h3 := testBit_eq_zero_of_and_eq_zero hfail hi_bit
                omega
              · simp only [htj, ↓reduceIte] at ht
                exact testBit_eq_zero_of_and_eq_zero hi_ind ht
          · simp only [hbit]; rfl
        obtain ⟨f, hf, hsub⟩ := ih bad' (by omega) hlt'_bad' hind_bad'
        refine ⟨f, hf, fun i hi hf0 => ?_⟩
        have hb0 := hsub i hi hf0
        simp only [bad', bit_or_one_shift] at hb0
        by_cases hij : i = j
        · rw [hij]; exact hj0'
        · simpa [hij] using hb0

def checkHybridE5 (upFn : ℕ → ℕ → ℕ → ChoiceRec → ChoiceRec)
    (bprofs : List ProfId) (naSlots : ℕ) (part w0s d0s : List ℕ) (cur : List (List ChoiceRec))
    (up00 : List BoxPair) : Bool :=
  let m := cur.length
  let adj := boxAdj cur
  if adj.any (fun a => a != 0) then
    let mis := allMis m adj
    let up10 := (cur.zip (List.range m)).map (fun (s, i) =>
      boxSummary (s.map (upFn i 2 (d0s.getD i 0))))
    let up01 := (cur.zip (List.range m)).map (fun (s, i) =>
      boxSummary (s.map (upFn i (w0s.getD i 0) 2)))
    let up11 := (cur.zip (List.range m)).map (fun (s, i) =>
      boxSummary (s.map (upFn i 2 2)))
    mis.all (fun fW5 =>
      mis.all (fun fD5 =>
        let bps := (List.range m).map (fun i =>
          let gw := ((fW5 >>> i) &&& 1) == 0
          let gd := ((fD5 >>> i) &&& 1) == 0
          if !gw && !gd then up00.getD i ⟨⟨0,0,0⟩,⟨0,0,0⟩,false⟩
          else if gw && !gd then up10.getD i ⟨⟨0,0,0⟩,⟨0,0,0⟩,false⟩
          else if !gw && gd then up01.getD i ⟨⟨0,0,0⟩,⟨0,0,0⟩,false⟩
          else up11.getD i ⟨⟨0,0,0⟩,⟨0,0,0⟩,false⟩)
        coversChoices bprofs naSlots part bps))
  else false

def checkHybrid (upFn : ℕ → ℕ → ℕ → ChoiceRec → ChoiceRec) :
    ℕ → List ProfId → ℕ → List ℕ → List ℕ → List ℕ → List (List ChoiceRec) → Bool
  | 0, _, _, _, _, _, _ => false
  | fuel + 1, bprofs, naSlots, part, w0s, d0s, cur =>
    let up00 := cur.map boxSummary
    if coversChoices bprofs naSlots part up00 then true
    else if checkHybridE5 upFn bprofs naSlots part w0s d0s cur up00 then true
    else
      match findSplitIdx cur with
      | none => false
      | some idx =>
        let (s1, s2) := splitChoiceList (cur.getD idx [])
        checkHybrid upFn fuel bprofs naSlots part w0s d0s (cur.set idx s1) &&
        checkHybrid upFn fuel bprofs naSlots part w0s d0s (cur.set idx s2)

private theorem foldl_or_bit_iff (m : ℕ) (P : ℕ → Bool) (acc : ℕ) (k : ℕ) :
    ((List.range m).foldl (fun a j => if P j then a ||| (1 <<< j) else a) acc >>> k) &&& 1 = 1 ↔
      ((acc >>> k) &&& 1 = 1 ∨ (k < m ∧ P k = true)) := by
  induction m generalizing acc with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    split_ifs with hPn
    · rw [bit_or_one_shift]
      split_ifs with hkn
      · subst hkn
        simp [hPn]
      · rw [ih acc]
        constructor
        · rintro (h | ⟨hlt, hp⟩)
          · exact Or.inl h
          · exact Or.inr ⟨Nat.lt_succ_of_lt hlt, hp⟩
        · rintro (h | ⟨hlt, hp⟩)
          · exact Or.inl h
          · exact Or.inr ⟨by omega, hp⟩
    · rw [ih acc]
      constructor
      · rintro (h | ⟨hlt, hp⟩)
        · exact Or.inl h
        · exact Or.inr ⟨Nat.lt_succ_of_lt hlt, hp⟩
      · rintro (h | ⟨hlt, hp⟩)
        · exact Or.inl h
        · have : k ≠ n := by intro heq; subst heq; exact hPn hp
          exact Or.inr ⟨by omega, hp⟩

private theorem foldl_or_lt_two_pow (m : ℕ) (P : ℕ → Bool) (acc : ℕ) (hacc : acc < 1 <<< m) :
    (List.range m).foldl (fun a j => if P j then a ||| (1 <<< j) else a) acc < 1 <<< m := by
  suffices ∀ n ≤ m, (List.range n).foldl (fun a j => if P j then a ||| (1 <<< j) else a) acc < 1 <<< m from
    this m le_rfl
  intro n hn
  induction n with
  | zero => simpa using hacc
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hprev := ih (by omega)
    split_ifs
    · have hk : 1 <<< k < 1 <<< m := by
        rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, one_mul]
        exact Nat.pow_lt_pow_right (by decide) (by omega)
      simpa [Nat.shiftLeft_eq] using Nat.or_lt_two_pow
        (by simpa [Nat.shiftLeft_eq] using hprev) (by simpa [Nat.shiftLeft_eq] using hk)
    · exact hprev

private theorem pairEdge5B_symm (a1 s1 a2 s2 : ℕ) :
    pairEdge5B a1 s1 a2 s2 = pairEdge5B a2 s2 a1 s1 := by
  unfold pairEdge5B
  rw [Nat.add_comm a1 a2, Nat.add_comm s1 s2]

theorem exists_prof_of_checkHybrid (upFn : ℕ → ℕ → ℕ → ChoiceRec → ChoiceRec)
    (fuel : ℕ) (bprofs : List ProfId) (naSlots : ℕ)
    (part w0s d0s : List ℕ) (cur : List (List ChoiceRec))
    (hchk : checkHybrid upFn fuel bprofs naSlots part w0s d0s cur = true)
    (xs : List ChoiceRec) (hlen : xs.length = cur.length)
    (hmem : ∀ i (h1 : i < xs.length) (h2 : i < cur.length), xs[i]'h1 ∈ cur[i]'h2)
    (badW5 badD5 : ℕ) (hWlt : badW5 < 1 <<< cur.length) (hDlt : badD5 < 1 <<< cur.length)
    (hW_ind : ∀ i (hi : i < xs.length) j (hj : j < xs.length), i ≠ j →
      pairEdge5B (xs[i]'hi).a (xs[i]'hi).slo (xs[j]'hj).a (xs[j]'hj).slo = true →
      ¬ (((badW5 >>> i) &&& 1) = 1 ∧ ((badW5 >>> j) &&& 1) = 1))
    (hD_ind : ∀ i (hi : i < xs.length) j (hj : j < xs.length), i ≠ j →
      pairEdge5B (xs[i]'hi).a (xs[i]'hi).slo (xs[j]'hj).a (xs[j]'hj).slo = true →
      ¬ (((badD5 >>> i) &&& 1) = 1 ∧ ((badD5 >>> j) &&& 1) = 1)) :
    ∃ pid ∈ bprofs, ∃ fW5 fD5 : ℕ,
      (∀ i < xs.length, ((fW5 >>> i) &&& 1) = 0 → ((badW5 >>> i) &&& 1) = 0) ∧
      (∀ i < xs.length, ((fD5 >>> i) &&& 1) = 0 → ((badD5 >>> i) &&& 1) = 0) ∧
      let ys := (xs.zip (List.range xs.length)).map (fun (x, i) =>
        let gw := ((fW5 >>> i) &&& 1) == 0
        let gd := ((fD5 >>> i) &&& 1) == 0
        if !gw && !gd then x
        else upFn i (if gw then 2 else w0s.getD i 0) (if gd then 2 else d0s.getD i 0) x)
      ∃ cs : List Bool,
        cs.length = ys.length ∧
        (∀ i (h1 : i < cs.length) (h2 : i < ys.length), cs[i]'h1 = true → (ys[i]'h2).has2 = true) ∧
        profClosesConcrete naSlots part (pickChoices ys cs) pid = true := by
  induction fuel generalizing cur with
  | zero => simp [checkHybrid] at hchk
  | succ f ih =>
    unfold checkHybrid at hchk
    dsimp only at hchk
    split at hchk
    · rename_i hcov
      obtain ⟨pid, hpid, cs, hclen, hcok, hclose⟩ := exists_of_coversChoices hlen hmem hcov
      refine ⟨pid, hpid, (1 <<< xs.length) - 1, (1 <<< xs.length) - 1, ?_, ?_, ?_⟩
      · intro i hi h0; have := bit_two_pow_sub_one hi; omega
      · intro i hi h0; have := bit_two_pow_sub_one hi; omega
      · have hys : (xs.zip (List.range xs.length)).map (fun (x, i) =>
            let gw := ((((1 <<< xs.length) - 1) >>> i) &&& 1) == 0
            let gd := ((((1 <<< xs.length) - 1) >>> i) &&& 1) == 0
            if !gw && !gd then x
            else upFn i (if gw then 2 else w0s.getD i 0) (if gd then 2 else d0s.getD i 0) x) = xs := by
          apply List.ext_getElem (by simp)
          intro i h1 h2
          simp only [List.getElem_map, List.getElem_zip, List.getElem_range]
          have hbit := bit_two_pow_sub_one h2
          simp [hbit]
        rw [hys]
        exact ⟨cs, hclen, hcok, hclose⟩
    · split at hchk
      · rename_i he5
        unfold checkHybridE5 at he5
        dsimp only at he5
        by_cases hhas : ((boxAdj cur).any (fun a => a != 0)) = true
        · simp only [hhas, ↓reduceIte] at he5
          set m := cur.length
          set adj := boxAdj cur
          have hadj_bit : ∀ i < m, ∀ j < m,
              ((adj.getD i 0 >>> j) &&& 1) = 1 ↔
                (i ≠ j ∧ (cur.getD i []).all (fun xi => (cur.getD j []).all (fun xj => pairEdge5B xi.a xi.slo xj.a xj.slo)) = true) := by
            intro i hi j hj
            have hget : adj.getD i 0 = (List.range m).foldl (fun acc j =>
                if i == j then acc
                else if (cur.getD i []).all (fun xi => (cur.getD j []).all (fun xj => pairEdge5B xi.a xi.slo xj.a xj.slo)) then
                  acc ||| (1 <<< j)
                else acc) 0 := by
              rw [List.getD_eq_getElem _ _ (by simp [adj, boxAdj, m, hi])]
              simp [adj, boxAdj, m]
            rw [hget]
            have hfold : (List.range m).foldl (fun acc j =>
                if i == j then acc
                else if (cur.getD i []).all (fun xi => (cur.getD j []).all (fun xj => pairEdge5B xi.a xi.slo xj.a xj.slo)) then
                  acc ||| (1 <<< j)
                else acc) 0 =
              (List.range m).foldl (fun acc j =>
                if (!(i == j) && (cur.getD i []).all (fun xi => (cur.getD j []).all (fun xj => pairEdge5B xi.a xi.slo xj.a xj.slo))) then
                  acc ||| (1 <<< j)
                else acc) 0 := by
              congr 1; funext a j; by_cases h : i == j <;> simp [h]
            rw [hfold, foldl_or_bit_iff]
            simp [hj]
          have hsym : ∀ i < m, ∀ j < m, ((adj.getD i 0 >>> j) &&& 1) = 1 → ((adj.getD j 0 >>> i) &&& 1) = 1 := by
            intro i hi j hj h1
            rw [hadj_bit i hi j hj] at h1
            rw [hadj_bit j hj i hi]
            refine ⟨Ne.symm h1.1, ?_⟩
            rw [List.all_eq_true]; intro xj hxj; rw [List.all_eq_true]; intro xi hxi
            rw [pairEdge5B_symm]
            exact List.all_eq_true.mp (List.all_eq_true.mp h1.2 xi hxi) xj hxj
          have hirref : ∀ i < m, ((adj.getD i 0 >>> i) &&& 1) = 0 := by
            intro i hi
            by_contra hne
            have hle1 : ((adj.getD i 0 >>> i) &&& 1) ≤ 1 := Nat.and_le_right
            have h1 : ((adj.getD i 0 >>> i) &&& 1) = 1 := by omega
            exact ((hadj_bit i hi i hi).mp h1).1 rfl
          have hbound : ∀ i < m, adj.getD i 0 < 1 <<< m := by
            intro i hi
            have hget : adj.getD i 0 = (List.range m).foldl (fun acc j =>
                if (!(i == j) && (cur.getD i []).all (fun xi => (cur.getD j []).all (fun xj => pairEdge5B xi.a xi.slo xj.a xj.slo))) then
                  acc ||| (1 <<< j)
                else acc) 0 := by
              rw [List.getD_eq_getElem _ _ (by simp [adj, boxAdj, m, hi])]
              simp only [adj, boxAdj, m, List.getElem_map, List.getElem_range]
              congr 1; funext a j; by_cases h : i == j <;> simp [h]
            rw [hget]
            exact foldl_or_lt_two_pow m _ 0 (by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.two_pow_pos m)
          have hmkInd : ∀ (bad : ℕ), bad < 1 <<< m →
              (∀ i (hi : i < xs.length) j (hj : j < xs.length), i ≠ j →
                pairEdge5B (xs[i]'hi).a (xs[i]'hi).slo (xs[j]'hj).a (xs[j]'hj).slo = true →
                ¬ (((bad >>> i) &&& 1) = 1 ∧ ((bad >>> j) &&& 1) = 1)) →
              isIndepMask m adj bad = true := by
            intro bad hblt hbind
            unfold isIndepMask; rw [List.all_eq_true]; intro i hi; rw [List.mem_range] at hi
            split_ifs with hbi
            · simp only [beq_iff_eq]
              apply and_eq_zero_of_bits; intro j hbj
              by_cases hjm : j < m
              · by_contra hne
                have hle1 : ((adj.getD i 0 >>> j) &&& 1) ≤ 1 := Nat.and_le_right
                have h1 : ((adj.getD i 0 >>> j) &&& 1) = 1 := by omega
                have ⟨hneij, hall⟩ := (hadj_bit i hi j hjm).mp h1
                have hi_x : i < xs.length := by omega
                have hj_x : j < xs.length := by omega
                have hxi : xs[i]'hi_x ∈ cur.getD i [] := by
                  rw [List.getD_eq_getElem _ _ hi]; exact hmem i hi_x hi
                have hxj : xs[j]'hj_x ∈ cur.getD j [] := by
                  rw [List.getD_eq_getElem _ _ hjm]; exact hmem j hj_x hjm
                have hpe := List.all_eq_true.mp (List.all_eq_true.mp hall _ hxi) _ hxj
                exact hbind i hi_x j hj_x hneij hpe ⟨by simpa using hbi, hbj⟩
              · have h0 : adj.getD i 0 < 2 ^ j :=
                  (hbound i hi).trans_le (by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_le_pow_right (by decide) (by omega))
                rw [bit_eq_if_testBit, Nat.testBit_lt_two_pow h0]; rfl
            · rfl
          obtain ⟨fW5, hfW_mem, hfW_sub⟩ := exists_maximal_indep_subset hsym hirref hbound hWlt (hmkInd badW5 hWlt hW_ind)
          obtain ⟨fD5, hfD_mem, hfD_sub⟩ := exists_maximal_indep_subset hsym hirref hbound hDlt (hmkInd badD5 hDlt hD_ind)
          have hcov_pair := List.all_eq_true.mp (List.all_eq_true.mp he5 fW5 hfW_mem) fD5 hfD_mem
          let curU : List (List ChoiceRec) := (cur.zip (List.range m)).map (fun (s, i) =>
            let gw := ((fW5 >>> i) &&& 1) == 0
            let gd := ((fD5 >>> i) &&& 1) == 0
            if !gw && !gd then s
            else s.map (upFn i (if gw then 2 else w0s.getD i 0) (if gd then 2 else d0s.getD i 0)))
          have hbps_eq : (List.range m).map (fun i =>
              let gw := ((fW5 >>> i) &&& 1) == 0
              let gd := ((fD5 >>> i) &&& 1) == 0
              if !gw && !gd then (cur.map boxSummary).getD i ⟨⟨0,0,0⟩,⟨0,0,0⟩,false⟩
              else if gw && !gd then ((cur.zip (List.range m)).map (fun (s, i) => boxSummary (s.map (upFn i 2 (d0s.getD i 0))))).getD i ⟨⟨0,0,0⟩,⟨0,0,0⟩,false⟩
              else if !gw && gd then ((cur.zip (List.range m)).map (fun (s, i) => boxSummary (s.map (upFn i (w0s.getD i 0) 2)))).getD i ⟨⟨0,0,0⟩,⟨0,0,0⟩,false⟩
              else ((cur.zip (List.range m)).map (fun (s, i) => boxSummary (s.map (upFn i 2 2)))).getD i ⟨⟨0,0,0⟩,⟨0,0,0⟩,false⟩) =
              curU.map boxSummary := by
            apply List.ext_getElem (by simp [curU, m])
            intro i h1 h2
            have him : i < m := by simpa using h1
            simp only [curU, List.getElem_map, List.getElem_range, List.getElem_zip]
            rw [List.getD_eq_getElem _ _ (by simp [m, him]),
                List.getD_eq_getElem _ _ (by simp [m, him]),
                List.getD_eq_getElem _ _ (by simp [m, him]),
                List.getD_eq_getElem _ _ (by simp [m, him])]
            simp only [List.getElem_map, List.getElem_zip, List.getElem_range]
            cases (((fW5 >>> i) &&& 1) == 0) <;> cases (((fD5 >>> i) &&& 1) == 0) <;> rfl
          rw [hbps_eq] at hcov_pair
          let ys := (xs.zip (List.range xs.length)).map (fun (x, i) =>
            let gw := ((fW5 >>> i) &&& 1) == 0
            let gd := ((fD5 >>> i) &&& 1) == 0
            if !gw && !gd then x
            else upFn i (if gw then 2 else w0s.getD i 0) (if gd then 2 else d0s.getD i 0) x)
          have hylen : ys.length = curU.length := by simp [ys, curU, m, hlen]
          have hymem : ∀ i (h1 : i < ys.length) (h2 : i < curU.length), ys[i]'h1 ∈ curU[i]'h2 := by
            intro i h1 h2
            have hi_x : i < xs.length := by simp [ys] at h1; exact h1
            have hi_c : i < cur.length := by omega
            simp only [ys, curU, List.getElem_map, List.getElem_zip, List.getElem_range]
            cases (((fW5 >>> i) &&& 1) == 0) <;> cases (((fD5 >>> i) &&& 1) == 0)
            · simpa using hmem i hi_x hi_c
            · exact List.mem_map.mpr ⟨xs[i]'hi_x, hmem i hi_x hi_c, rfl⟩
            · exact List.mem_map.mpr ⟨xs[i]'hi_x, hmem i hi_x hi_c, rfl⟩
            · exact List.mem_map.mpr ⟨xs[i]'hi_x, hmem i hi_x hi_c, rfl⟩
          obtain ⟨pid, hpid, cs, hclen, hcok, hclose⟩ := exists_of_coversChoices hylen hymem hcov_pair
          exact ⟨pid, hpid, fW5, fD5, fun i hi => hfW_sub i (by omega), fun i hi => hfD_sub i (by omega),
            cs, hclen, hcok, hclose⟩
        · simp [hhas] at he5
      · split at hchk
        · cases hchk
        · rename_i idx _
          simp only [Bool.and_eq_true] at hchk
          obtain ⟨h1, h2⟩ := hchk
          by_cases hidx : idx < cur.length
          · have hx_in : xs[idx]'(by omega) ∈ (cur[idx]'hidx) := hmem idx (by omega) hidx
            have hgetD : cur.getD idx [] = cur[idx]'hidx := by simp [List.getD, hidx]
            rw [← hgetD] at hx_in
            rcases mem_splitChoiceList hx_in with hin1 | hin2
            · apply ih (cur.set idx (splitChoiceList (cur.getD idx [])).1) h1 (by simpa using hlen)
              · intro i hi1 hi2
                by_cases heq : i = idx
                · subst heq; simpa [List.getElem_set_self] using hin1
                · rw [List.getElem_set_ne (Ne.symm heq)]; exact hmem i hi1 (by simpa using hi2)
              · simpa using hWlt
              · simpa using hDlt
            · apply ih (cur.set idx (splitChoiceList (cur.getD idx [])).2) h2 (by simpa using hlen)
              · intro i hi1 hi2
                by_cases heq : i = idx
                · subst heq; simpa [List.getElem_set_self] using hin2
                · rw [List.getElem_set_ne (Ne.symm heq)]; exact hmem i hi1 (by simpa using hi2)
              · simpa using hWlt
              · simpa using hDlt
          · have hset : cur.set idx (splitChoiceList (cur.getD idx [])).1 = cur :=
              List.set_eq_of_length_le (Nat.le_of_not_lt hidx)
            rw [hset] at h1
            exact ih cur h1 hlen hmem hWlt hDlt

/-! ### 7. Profile Filtering & Canonical 171-Partition RGS Enumeration -/

def nonaffMask (part : List ℕ) : ℕ := part.foldl (· ||| ·) 0

def slotsMaskOf (part : List ℕ) (mask : ℕ) : ℕ :=
  (part.zip (List.range part.length)).foldl
    (fun acc (sm, i) => if ((mask >>> i) &&& 1) == 1 then acc ||| sm else acc) 0

def profAllowedFor (naSlots hvSlots dpSlots : ℕ) (pid : ProfId) : Bool :=
  !profIsH1p pid &&
  ((profNaMask pid &&& naSlots) == profNaMask pid) &&
  ((profHvyMask pid &&& hvSlots) == profHvyMask pid) &&
  ((profDpMask pid &&& dpSlots) == profDpMask pid)

def updBest (p : ProfId) : Option ProfId → Option ProfId
  | none => some p
  | some q => if (profParams p).1 < (profParams q).1 then some p else some q

def pickBestByKm : Option ProfId → Option ProfId → Option ProfId → List ProfId → List ProfId
  | b0, b1, b2, [] => [b0, b1, b2].filterMap id
  | b0, b1, b2, p :: ps =>
    let km := profKillMask p
    if km == 0 then pickBestByKm (updBest p b0) b1 b2 ps
    else if km == 1 then pickBestByKm b0 (updBest p b1) b2 ps
    else if km == 2 then pickBestByKm b0 b1 (updBest p b2) ps
    else pickBestByKm b0 b1 b2 ps

private theorem updBest_pres {S : ProfId → Prop} {q : ProfId} (hq : S q)
    {cur : Option ProfId} (hcur : ∀ p, cur = some p → S p) :
    ∀ p, updBest q cur = some p → S p := by
  intro p hp
  cases cur with
  | none => simp [updBest] at hp; subst hp; exact hq
  | some r =>
    simp only [updBest] at hp
    split_ifs at hp
    · cases hp; exact hq
    · cases hp; exact hcur p rfl

private theorem pickBestByKm_sub (b0 b1 b2 : Option ProfId) (ps : List ProfId)
    {S : ProfId → Prop}
    (hb0 : ∀ p, b0 = some p → S p)
    (hb1 : ∀ p, b1 = some p → S p)
    (hb2 : ∀ p, b2 = some p → S p)
    (hps : ∀ p ∈ ps, S p) :
    ∀ p ∈ pickBestByKm b0 b1 b2 ps, S p := by
  induction ps generalizing b0 b1 b2 with
  | nil =>
    intro p hp
    simp only [pickBestByKm, List.mem_filterMap, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with ⟨opt, rfl | rfl | rfl, hopt⟩
    · exact hb0 p hopt
    · exact hb1 p hopt
    · exact hb2 p hopt
  | cons q qs ih =>
    unfold pickBestByKm
    dsimp only
    have hq : S q := hps q (List.mem_cons_self ..)
    have hqs : ∀ p ∈ qs, S p := fun p hp => hps p (List.mem_cons_of_mem q hp)
    split_ifs
    · exact ih _ b1 b2 (updBest_pres hq hb0) hb1 hb2 hqs
    · exact ih b0 _ b2 hb0 (updBest_pres hq hb1) hb2 hqs
    · exact ih b0 b1 _ hb0 hb1 (updBest_pres hq hb2) hqs
    · exact ih b0 b1 b2 hb0 hb1 hb2 hqs

def prunedProfs (naSlots hvSlots dpSlots : ℕ) : List ProfId :=
  pickBestByKm none none none (generalProfs.filter (profAllowedFor naSlots hvSlots dpSlots))

theorem prunedProfs_allowed (naSlots hvSlots dpSlots : ℕ) {pid : ProfId}
    (h : pid ∈ prunedProfs naSlots hvSlots dpSlots) :
    profAllowedFor naSlots hvSlots dpSlots pid = true := by
  have hmem := pickBestByKm_sub none none none
    (generalProfs.filter (profAllowedFor naSlots hvSlots dpSlots))
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    (fun p hp => (List.mem_filter.mp hp).2) pid h
  exact hmem

def max5 (r0 r1 r2 r3 r4 : Fin 6) : ℕ :=
  max r0.val (max r1.val (max r2.val (max r3.val r4.val)))

def isRGS (r0 r1 r2 r3 r4 : Fin 6) : Bool :=
  Nat.ble r0.val 1 &&
  Nat.ble r1.val (r0.val + 1) &&
  Nat.ble r2.val (max r0.val r1.val + 1) &&
  Nat.ble r3.val (max r0.val (max r1.val r2.val) + 1) &&
  Nat.ble r4.val (max r0.val (max r1.val (max r2.val r3.val)) + 1)

def smaskForPrime (r0 r1 r2 r3 r4 : Fin 6) (lbl : ℕ) : ℕ :=
  (if r0.val == lbl then 1 else 0) +
  (if r1.val == lbl then 2 else 0) +
  (if r2.val == lbl then 4 else 0) +
  (if r3.val == lbl then 8 else 0) +
  (if r4.val == lbl then 16 else 0)

def partOfRGS (r0 r1 r2 r3 r4 : Fin 6) : List ℕ :=
  (List.range (max5 r0 r1 r2 r3 r4)).map (fun i => smaskForPrime r0 r1 r2 r3 r4 (i + 1))

def allPartitions : List (List ℕ) := [

  [8, 16], [4, 16], [12, 16], [4, 8], [20, 8], [4, 24], [4, 8, 16], [2, 16],
  [10, 16], [2, 8], [18, 8], [2, 24], [2, 8, 16], [6, 16], [14, 16], [6, 8],
  [22, 8], [6, 24], [6, 8, 16], [2, 4], [18, 4], [2, 20], [2, 4, 16], [10, 4],
  [26, 4], [10, 20], [10, 4, 16], [2, 12], [18, 12], [2, 28], [2, 12, 16], [2, 4, 8],
  [18, 4, 8], [2, 20, 8], [2, 4, 24], [2, 4, 8, 16], [1, 16], [9, 16], [1, 8], [17, 8],
  [1, 24], [1, 8, 16], [5, 16], [13, 16], [5, 8], [21, 8], [5, 24], [5, 8, 16],
  [1, 4], [17, 4], [1, 20], [1, 4, 16], [9, 4], [25, 4], [9, 20], [9, 4, 16],
  [1, 12], [17, 12], [1, 28], [1, 12, 16], [1, 4, 8], [17, 4, 8], [1, 20, 8], [1, 4, 24],
  [1, 4, 8, 16], [3, 16], [11, 16], [3, 8], [19, 8], [3, 24], [3, 8, 16], [7, 16],
  [15, 16], [7, 8], [23, 8], [7, 24], [7, 8, 16], [3, 4], [19, 4], [3, 20],
  [3, 4, 16], [11, 4], [27, 4], [11, 20], [11, 4, 16], [3, 12], [19, 12], [3, 28],
  [3, 12, 16], [3, 4, 8], [19, 4, 8], [3, 20, 8], [3, 4, 24], [3, 4, 8, 16], [1, 2], [17, 2],
  [1, 18], [1, 2, 16], [9, 2], [25, 2], [9, 18], [9, 2, 16], [1, 10], [17, 10],
  [1, 26], [1, 10, 16], [1, 2, 8], [17, 2, 8], [1, 18, 8], [1, 2, 24], [1, 2, 8, 16], [5, 2],
  [21, 2], [5, 18], [5, 2, 16], [13, 2], [29, 2], [13, 18], [13, 2, 16], [5, 10],
  [21, 10], [5, 26], [5, 10, 16], [5, 2, 8], [21, 2, 8], [5, 18, 8], [5, 2, 24], [5, 2, 8, 16],
  [1, 6], [17, 6], [1, 22], [1, 6, 16], [9, 6], [25, 6], [9, 22], [9, 6, 16],
  [1, 14], [17, 14], [1, 30], [1, 14, 16], [1, 6, 8], [17, 6, 8], [1, 22, 8], [1, 6, 24],
  [1, 6, 8, 16], [1, 2, 4], [17, 2, 4], [1, 18, 4], [1, 2, 20], [1, 2, 4, 16], [9, 2, 4], [25, 2, 4],
  [9, 18, 4], [9, 2, 20], [9, 2, 4, 16], [1, 10, 4], [17, 10, 4], [1, 26, 4], [1, 10, 20], [1, 10, 4, 16],
  [1, 2, 12], [17, 2, 12], [1, 18, 12], [1, 2, 28], [1, 2, 12, 16], [1, 2, 4, 8], [17, 2, 4, 8], [1, 18, 4, 8],
  [1, 2, 20, 8], [1, 2, 4, 24], [1, 2, 4, 8, 16]
]

theorem rgs_mem_allPartitions (r0 r1 r2 r3 r4 : Fin 6)
    (hrgs : isRGS r0 r1 r2 r3 r4 = true) (hm : 2 ≤ max5 r0 r1 r2 r3 r4) :
    partOfRGS r0 r1 r2 r3 r4 ∈ allPartitions := by
  have hall : (List.finRange 6).all (fun a0 =>
      (List.finRange 6).all (fun a1 =>
      (List.finRange 6).all (fun a2 =>
      (List.finRange 6).all (fun a3 =>
      (List.finRange 6).all (fun a4 =>
        if isRGS a0 a1 a2 a3 a4 && decide (2 ≤ max5 a0 a1 a2 a3 a4) then
          allPartitions.contains (partOfRGS a0 a1 a2 a3 a4)
        else true))))) = true := by decide +kernel
  have h0 := List.all_eq_true.mp hall r0 (List.mem_finRange r0)
  have h1 := List.all_eq_true.mp h0 r1 (List.mem_finRange r1)
  have h2 := List.all_eq_true.mp h1 r2 (List.mem_finRange r2)
  have h3 := List.all_eq_true.mp h2 r3 (List.mem_finRange r3)
  have h4 := List.all_eq_true.mp h3 r4 (List.mem_finRange r4)
  simp only [hrgs, hm, decide_true, Bool.and_true, ite_true, List.contains_eq_mem, decide_eq_true_eq] at h4
  exact h4

end Koala6972.Band2283.RescueTables
