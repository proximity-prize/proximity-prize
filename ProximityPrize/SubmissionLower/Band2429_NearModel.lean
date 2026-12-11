import ProximityPrize.SubmissionLower.Band2429_WideProfile
import ProximityPrize.SubmissionLower.Band2429_RescueSpecs
import ProximityPrize.SubmissionLower.Band2429_PairBanks
import ProximityPrize.SubmissionLower.Order2_6978Upper

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

/-!
# Complete 3-Profile / 9-Book Closure on `[2429, 2580]` (`Band2429_NearModel`)

Closes ALL 152 heights `2429 ≤ M.overhead ≤ 2580` (`A = 179,662`, `H = 33,911`) using:
- 3 profiles (`p0_raw`, `p1_t234`, `p2_tAll`) with pure `T1` (`a ≥ 2, s ≥ 1`) helper shrinking
- 9 merge books (`Band2429_Books`)
- Pure-`Nat` `QPos` single-pass `earlyHalfFastOk` + `normalHalfFastOk` + `NormalPiece` merging!
-/

namespace Koala6978.Band2429.NearModel
noncomputable section

open Finset Polynomial
open _root_.Lower6960 _root_.Research6969 Research6966
open K1 (I K p)
open K1_14 (L Shape Jet jetAt)
open K1_14_1 (PoleData CRTLift evaluated MarkResidues nodeL poleProduct)
open K1_14_2 (UsesSeed toJet eval_toJet)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Far6969RescueGeometry (Model Family word)
open PrefixRows (Common)
open Koala6978.Band2429.Helper5 (bankAt helperBank helperReserve helperCutoff helper_common_caps helper_not_two)
open Koala6978.Band2429.HelperForbid (forbidCutoff seed_lt_forbidCutoff t1U t1U_le shrunk_t1)
open Koala6978.Band2429.PairBanks (reqW4 reqD4 avoiding_W4 avoiding_D4)
open Koala6978.Band2429.Wide (affineFee affine_roots)
open Koala6978.Band2429.WideShrink (Profile Rows HelperSlot free_rows_with_contact)
open Koala6978.Band2429.WideProfile (p0_raw p0_raw_valid p1_t234 p1_t234_valid p2_tAll p2_tAll_valid)
open Koala6978.Band2429.NormalMerge (NormalPiece)
open Koala6978.Band2429.RescueSrc
open Koala6978.Band2429.RescueSpecs
  (mkEarlyHalf earlyHalfFastOk earlyHalfFastOk_spec
   mkNormalHalf normalHalfFastOk normalHalfFastOk_spec
   fitsAnyBook fitsAnyBook_mono count_of_fitsAnyBook)
open Koala6978.Band2429.LowWeight (lowFee lowThresh low_count)
open Koala6978.Order2Upper (seedCap seed_zero_card_le_30)
open scoped Classical BigOperators

/-! ### 1. Computable Stage Builders, 3-Box Tables & Verification -/

def baseOC : ℕ := 99239228032320
def baseSC : ℕ := 1965028107396
def deltaOC : ℕ := 1499811208020
def deltaSC : ℕ := 8737250948

def smaxMask (smask a : ℕ) : ℕ :=
  let c (k : Fin 5) : ℕ := if (smask &&& (1 <<< k.val)) != 0 then forbidCutoff k a - 1 else 99
  min (c 0) (min (c 1) (min (c 2) (min (c 3) (c 4))))

def boxE : ℕ → ℕ → ℕ
  |  1, 0 => 21596652528931830 |  1, 1 => 13879241911881357 |  1, 2 => 13958762714867120 |  1, 3 => 13899143797116362
  |  2, 0 => 21510138122397662 |  2, 1 => 13945293929521472 |  2, 2 => 13891623648742096 |  2, 3 => 13816538964308137
  |  3, 0 => 21919807917272602 |  3, 1 => 13999597376151231 |  3, 2 => 13853842621307603 |  3, 3 => 13859951013596081
  |  4, 0 => 21511527294895835 |  4, 1 => 13946184767083098 |  4, 2 => 13892489739625416 |  4, 3 => 13817841995985745
  |  5, 0 => 21629234445417129 |  5, 1 => 13912570322888255 |  5, 2 => 13987083098537581 |  5, 3 => 13929129749238777
  |  6, 0 => 21655263900142156 |  6, 1 => 13922373139480746 |  6, 2 => 13643582769271192 |  6, 3 => 13950028471662837
  |  7, 0 => 21874346664293468 |  7, 1 => 13794785384683009 |  7, 2 => 13630253385337106 |  7, 3 => 13945041800501864
  |  8, 0 => 21526009537081286 |  8, 1 => 13959156382063956 |  8, 2 => 13905002600956960 |  8, 3 => 13831186103543967
  |  9, 0 => 21643716687602581 |  9, 1 => 13927480961395163 |  9, 2 => 13999595959869125 |  9, 3 => 13942473856796999
  | 10, 0 => 21557202281068413 | 10, 1 => 13987634662049131 | 10, 2 => 13932456893744100 | 10, 3 => 13859869023988773
  | 11, 0 => 21966872075943353 | 11, 1 => 13900560164882242 | 11, 2 => 13890772137832854 | 11, 3 => 13908190063109887
  | 12, 0 => 21654947459419131 | 12, 1 => 13923355525274895 | 12, 2 => 13642963411332745 | 12, 3 => 13949894469778201
  | 13, 0 => 21772654609940426 | 13, 1 => 13876080545481792 | 13, 2 => 13735848926419225 | 13, 3 => 13925672780730265
  | 14, 0 => 21907493875212107 | 14, 1 => 13774734107442048 | 14, 2 => 13898161011915558 | 14, 3 => 13675886911578031
  | 15, 0 => 27291379009323421 | 15, 1 => 23124831681726377 | 15, 2 => 20982352653784467 | 15, 3 => 21293276906929918
  | 16, 0 => 21397064885555360 | 16, 1 => 13847461986251777 | 16, 2 => 13963689697536111 | 16, 3 => 13881447182654003
  | 17, 0 => 21495742294838630 | 17, 1 => 13983826395647632 | 17, 2 => 13886429567548179 | 17, 3 => 13992734935907036
  | 18, 0 => 21423808939665648 | 18, 1 => 13879137692484570 | 18, 2 => 13990790183017963 | 18, 3 => 13910130103098810
  | 19, 0 => 21769370820348418 | 19, 1 => 13948724771026860 | 19, 2 => 13944581979061323 | 19, 3 => 13964535497362356
  | 20, 0 => 21424883234467438 | 20, 1 => 13880790397258675 | 20, 2 => 13992257544482929 | 20, 3 => 13911433134776418
  | 21, 0 => 21523560643750708 | 21, 1 => 13840312621508967 | 21, 2 => 13909805428440936 | 21, 3 => 13884920667260239
  | 22, 0 => 21547988385896750 | 22, 1 => 13864738960558497 | 22, 2 => 13925871068367912 | 22, 3 => 13922086171306486
  | 23, 0 => 21991974221298419 | 23, 1 => 13874406170169817 | 23, 2 => 13843418605445619 | 23, 3 => 13921740581889721
  | 24, 0 => 22970396358241514 | 24, 1 => 13973858861288700 | 24, 2 => 13887026039715110 | 24, 3 => 13903801315280499
  | 25, 0 => 23095710530000129 | 25, 1 => 13994880900185536 | 25, 2 => 13970588364828731 | 25, 3 => 13645051521305723
  | 26, 0 => 22997496843723366 | 26, 1 => 13914202464057517 | 26, 2 => 13910515167238530 | 26, 3 => 13931655391758318
  | 27, 0 => 23424344620321633 | 27, 1 => 13984843323360800 | 27, 2 => 13951586990743599 | 27, 3 => 13970687434889482
  | 28, 0 => 44339653168382208 | 28, 1 => 13829092866113182 | 28, 2 => 13773711241644611 | 28, 3 => 13970656835041217
  | 29, 0 => 44426879399578986 | 29, 1 => 13924856653509281 | 29, 2 => 13852717711566187 | 29, 3 => 13874067269900570
  | 30, 0 => 80973374794959893 | 30, 1 => 13655842839971436 | 30, 2 => 15979422342514282 | 30, 3 => 13917435198915644
  | 31, 0 => 85927442913866852 | 31, 1 => 0 | 31, 2 => 0 | 31, 3 => 0
  | _, _ => 0

def boxNLo : ℕ → ℕ → ℕ × ℕ × ℕ
  |  1, 0 => (14027955799738219, 102, 1252) |  1, 1 => (10639848620080472, 72, 953) |  1, 2 => (9597519021893035, 52, 1252) |  1, 3 => (8880076623279819, 52, 953)
  |  2, 0 => (13905046488764066, 102, 1274) |  2, 1 => (10516939076310959, 72, 968) |  2, 2 => (9553357921505637, 52, 1274) |  2, 3 => (8824241430318589, 52, 968)
  |  3, 0 => (14485391731791697, 102, 1252) |  3, 1 => (11097284979054990, 72, 953) |  3, 2 => (10129027471240998, 52, 1252) |  3, 3 => (9411585072627782, 52, 953)
  |  4, 0 => (13907199117084508, 102, 1274) |  4, 1 => (10519091704631401, 72, 968) |  4, 2 => (9555830057932975, 52, 1274) |  4, 3 => (8826713566745927, 52, 968)
  |  5, 0 => (14074560184968262, 102, 1252) |  5, 1 => (10686453005310515, 72, 953) |  5, 2 => (9656204245071517, 52, 1252) |  5, 3 => (8938761846458301, 52, 953)
  |  6, 0 => (14112248420338962, 102, 1274) |  6, 1 => (10724141007885856, 72, 968) |  6, 2 => (9822613273688850, 52, 1274) |  6, 3 => (9093496782501802, 52, 968)
  |  7, 0 => (17237457705130015, 102, 1252) |  7, 1 => (14101883408218895, 72, 953) |  7, 2 => (13345359686450180, 52, 1252) |  7, 3 => (12627917287836965, 52, 953)
  |  8, 0 => (13927928193390968, 102, 1274) |  8, 1 => (10539820780937861, 72, 968) |  8, 2 => (9582521793498836, 52, 1274) |  8, 3 => (8853405302311788, 52, 968)
  |  9, 0 => (14095289261274722, 102, 1252) |  9, 1 => (10707182081616975, 72, 953) |  9, 2 => (9682163222922101, 52, 1252) |  9, 3 => (8964720824308885, 52, 953)
  | 10, 0 => (13972379950300569, 102, 1274) | 10, 1 => (10584272537847462, 72, 968) | 10, 2 => (9640411737576043, 52, 1274) | 10, 3 => (8911295246388995, 52, 968)
  | 11, 0 => (14552725193328200, 102, 1252) | 11, 1 => (11164618440591493, 72, 953) | 11, 2 => (10213671672270064, 52, 1252) | 11, 3 => (9496229273656849, 52, 953)
  | 12, 0 => (14112537814868543, 102, 1274) | 12, 1 => (10724430402415436, 72, 968) | 12, 2 => (9821124377387908, 52, 1274) | 12, 3 => (9092007886200860, 52, 968)
  | 13, 0 => (14279898882752297, 102, 1252) | 13, 1 => (10891791703094550, 72, 953) | 13, 2 => (9914161968462986, 52, 1252) | 13, 3 => (9196719569849770, 52, 953)
  | 14, 0 => (14793185410310270, 102, 1274) | 14, 1 => (11444053981702534, 72, 968) | 14, 2 => (10704796894611481, 52, 1274) | 14, 3 => (9975680403424433, 52, 968)
  | 15, 0 => (39032060001085189, 102, 1252) | 15, 1 => (36303321697254516, 72, 953) | 15, 2 => (35732604876139971, 52, 1252) | 15, 3 => (34954563143166914, 52, 953)
  | 16, 0 => (16882589546650337, 126, 1549) | 16, 1 => (10617983347762896, 72, 968) | 16, 2 => (10444705023708749, 52, 1379) | 16, 3 => (9034081005849238, 52, 968)
  | 17, 0 => (17049950614534091, 126, 1523) | 17, 1 => (10785344648442011, 72, 953) | 17, 2 => (10434329492767503, 52, 1367) | 17, 3 => (9062258676672660, 52, 953)
  | 18, 0 => (16927041303559938, 126, 1549) | 18, 1 => (10662435104672498, 72, 968) | 18, 2 => (10405860178505248, 52, 1379) | 18, 3 => (9011565210237228, 52, 968)
  | 19, 0 => (17507386546587569, 126, 1523) | 19, 1 => (11242781007416528, 72, 953) | 19, 2 => (10965837942115466, 52, 1367) | 19, 3 => (9593767126020624, 52, 953)
  | 20, 0 => (16929193931880380, 126, 1549) | 20, 1 => (10664587732992939, 72, 968) | 20, 2 => (10408332314932587, 52, 1379) | 20, 3 => (9014037346664566, 52, 968)
  | 21, 0 => (17096554999764134, 126, 1523) | 21, 1 => (10831949033672054, 72, 953) | 21, 2 => (10493014715945985, 52, 1367) | 21, 3 => (9120943899851143, 52, 953)
  | 22, 0 => (17134243235134835, 126, 1549) | 22, 1 => (10869637036247394, 72, 968) | 22, 2 => (10675115530688461, 52, 1379) | 22, 3 => (9280820562420441, 52, 968)
  | 23, 0 => (20259452519925887, 126, 1523) | 23, 1 => (14284065461611736, 72, 953) | 23, 2 => (14182170157324648, 52, 1367) | 23, 3 => (12810099341229806, 52, 953)
  | 24, 0 => (26639549792205490, 202, 2466) | 24, 1 => (11170714908369194, 72, 968) | 24, 2 => (11832865414006754, 52, 1379) | 24, 3 => (9660588258406515, 52, 968)
  | 25, 0 => (26806910860089244, 202, 2423) | 25, 1 => (11338076209048308, 72, 953) | 25, 2 => (11902916863982218, 52, 1367) | 25, 3 => (9749988902804784, 52, 953)
  | 26, 0 => (26684001549115091, 202, 2466) | 26, 1 => (11215166665278795, 72, 968) | 26, 2 => (11890755358083960, 52, 1379) | 26, 3 => (9718478202483721, 52, 968)
  | 27, 0 => (27264346792142722, 202, 2423) | 27, 1 => (11795512568022826, 72, 953) | 27, 2 => (12434425313330182, 52, 1367) | 27, 3 => (10281497352152748, 52, 953)
  | 28, 0 => (43452662339840848, 244, 2958) | 28, 1 => (12636681211942570, 72, 968) | 28, 2 => (14913076727320899, 52, 1379) | 28, 3 => (11168307633664469, 52, 968)
  | 29, 0 => (42920938703057588, 244, 2956) | 29, 1 => (12690780853599228, 72, 953) | 29, 2 => (14911958814682372, 52, 1367) | 29, 3 => (11216809576332557, 52, 953)
  | 30, 0 => (47815898978596080, 212, 2958) | 30, 1 => (17914630082948079, 72, 968) | 30, 2 => (25665070065713075, 52, 1379) | 30, 3 => (16524058590991804, 52, 968)
  | 31, 0 => (47815898978596080, 212, 2940) | 31, 1 => (0, 0, 0) | 31, 2 => (0, 0, 0) | 31, 3 => (0, 0, 0)
  | _, _ => (0, 0, 0)

def boxNHi : ℕ → ℕ → ℕ × ℕ × ℕ
  |  1, 0 => (0, 0, 0) |  1, 1 => (0, 0, 0) |  1, 2 => (0, 0, 0) |  1, 3 => (0, 0, 0)
  |  2, 0 => (0, 0, 0) |  2, 1 => (0, 0, 0) |  2, 2 => (0, 0, 0) |  2, 3 => (0, 0, 0)
  |  3, 0 => (0, 0, 0) |  3, 1 => (0, 0, 0) |  3, 2 => (0, 0, 0) |  3, 3 => (0, 0, 0)
  |  4, 0 => (0, 0, 0) |  4, 1 => (0, 0, 0) |  4, 2 => (0, 0, 0) |  4, 3 => (0, 0, 0)
  |  5, 0 => (0, 0, 0) |  5, 1 => (0, 0, 0) |  5, 2 => (0, 0, 0) |  5, 3 => (0, 0, 0)
  |  6, 0 => (0, 0, 0) |  6, 1 => (0, 0, 0) |  6, 2 => (0, 0, 0) |  6, 3 => (0, 0, 0)
  |  7, 0 => (0, 0, 0) |  7, 1 => (0, 0, 0) |  7, 2 => (0, 0, 0) |  7, 3 => (0, 0, 0)
  |  8, 0 => (0, 0, 0) |  8, 1 => (0, 0, 0) |  8, 2 => (0, 0, 0) |  8, 3 => (0, 0, 0)
  |  9, 0 => (0, 0, 0) |  9, 1 => (0, 0, 0) |  9, 2 => (0, 0, 0) |  9, 3 => (0, 0, 0)
  | 10, 0 => (0, 0, 0) | 10, 1 => (0, 0, 0) | 10, 2 => (0, 0, 0) | 10, 3 => (0, 0, 0)
  | 11, 0 => (0, 0, 0) | 11, 1 => (0, 0, 0) | 11, 2 => (0, 0, 0) | 11, 3 => (0, 0, 0)
  | 12, 0 => (0, 0, 0) | 12, 1 => (0, 0, 0) | 12, 2 => (0, 0, 0) | 12, 3 => (0, 0, 0)
  | 13, 0 => (0, 0, 0) | 13, 1 => (0, 0, 0) | 13, 2 => (0, 0, 0) | 13, 3 => (0, 0, 0)
  | 14, 0 => (0, 0, 0) | 14, 1 => (0, 0, 0) | 14, 2 => (0, 0, 0) | 14, 3 => (0, 0, 0)
  | 15, 0 => (0, 0, 0) | 15, 1 => (0, 0, 0) | 15, 2 => (0, 0, 0) | 15, 3 => (0, 0, 0)
  | 16, 0 => (0, 0, 0) | 16, 1 => (0, 0, 0) | 16, 2 => (0, 0, 0) | 16, 3 => (0, 0, 0)
  | 17, 0 => (0, 0, 0) | 17, 1 => (0, 0, 0) | 17, 2 => (0, 0, 0) | 17, 3 => (0, 0, 0)
  | 18, 0 => (0, 0, 0) | 18, 1 => (0, 0, 0) | 18, 2 => (0, 0, 0) | 18, 3 => (0, 0, 0)
  | 19, 0 => (0, 0, 0) | 19, 1 => (0, 0, 0) | 19, 2 => (0, 0, 0) | 19, 3 => (0, 0, 0)
  | 20, 0 => (0, 0, 0) | 20, 1 => (0, 0, 0) | 20, 2 => (0, 0, 0) | 20, 3 => (0, 0, 0)
  | 21, 0 => (0, 0, 0) | 21, 1 => (0, 0, 0) | 21, 2 => (0, 0, 0) | 21, 3 => (0, 0, 0)
  | 22, 0 => (0, 0, 0) | 22, 1 => (0, 0, 0) | 22, 2 => (0, 0, 0) | 22, 3 => (0, 0, 0)
  | 23, 0 => (0, 0, 0) | 23, 1 => (0, 0, 0) | 23, 2 => (0, 0, 0) | 23, 3 => (0, 0, 0)
  | 24, 0 => (0, 0, 0) | 24, 1 => (0, 0, 0) | 24, 2 => (0, 0, 0) | 24, 3 => (0, 0, 0)
  | 25, 0 => (0, 0, 0) | 25, 1 => (0, 0, 0) | 25, 2 => (0, 0, 0) | 25, 3 => (0, 0, 0)
  | 26, 0 => (0, 0, 0) | 26, 1 => (0, 0, 0) | 26, 2 => (0, 0, 0) | 26, 3 => (0, 0, 0)
  | 27, 0 => (0, 0, 0) | 27, 1 => (0, 0, 0) | 27, 2 => (0, 0, 0) | 27, 3 => (0, 0, 0)
  | 28, 0 => (33583598572175404, 244, 4349) | 28, 1 => (0, 0, 0) | 28, 2 => (0, 0, 0) | 28, 3 => (0, 0, 0)
  | 29, 0 => (33691232745960297, 244, 4274) | 29, 1 => (0, 0, 0) | 29, 2 => (0, 0, 0) | 29, 3 => (0, 0, 0)
  | 30, 0 => (48837123593071488, 212, 4012) | 30, 1 => (0, 0, 0) | 30, 2 => (0, 0, 0) | 30, 3 => (0, 0, 0)
  | 31, 0 => (48428987748103632, 212, 4012) | 31, 1 => (0, 0, 0) | 31, 2 => (0, 0, 0) | 31, 3 => (0, 0, 0)
  | _, _ => (0, 0, 0)

def helperPairStages (amask pm : ℕ) : List (P1_7.Bank × ℕ) :=
  let hs := ([(0 : Fin 5), 1, 2, 3, 4].filter (fun k => (amask &&& (1 <<< k.val)) != 0)).map
    (fun k => (helperBank k, helperReserve k))
  let hs0 := match hs with
    | [] => []
    | (b, r) :: rest => if r == 0 then (b, r) :: rest else (b, 0) :: (b, r) :: rest
  let w4 := if pm == 1 || pm == 3 then [(reqW4.bank, reqW4.reserve)] else []
  let d4 := if pm == 2 || pm == 3 then [(reqD4.bank, reqD4.reserve)] else []
  hs0 ++ w4 ++ d4

def soloStages (a s : ℕ) : List (P1_7.Bank × ℕ) :=
  if a == 2 then
    if 31 ≤ s then stages_a2_31 else stages_a2_30
  else if a == 3 then
    if 26 ≤ s then stages_a3_26 else (if 20 ≤ s then stages_a3_20 else (if 18 ≤ s then stages_a3_18 else (if 16 ≤ s then stages_a3_16 else (if 15 ≤ s then stages_a3_15 else (if 14 ≤ s then stages_a3_14 else (if 13 ≤ s then stages_a3_13 else (if 12 ≤ s then stages_a3_12 else (if 11 ≤ s then stages_a3_11 else (if 10 ≤ s then stages_a3_10 else (if 9 ≤ s then stages_a3_9 else (if 7 ≤ s then stages_a3_7 else (if 5 ≤ s then stages_a3_5 else (stages_a3_1)))))))))))))
  else if a == 4 then
    if 12 ≤ s then stages_a4_12 else stages_a4_1
  else stages_a5_1


section SimF2
open Koala6978.Band2429.RescueSpecs (qStepAcc nStepAcc qMin nMax SimState simStepSh simRun stageBank stageRes stageValid simInit simPtBill qCeil qFloor fastSeedRate fastOrdRate fastInitCap fastFixedTail planHeaderOk QPos)
open Research6970.Height2313.Lower6960.Prefix6969Rescue (graphShape)

/-! ### Raw-`Nat` simulation (kernel-fast copies of `simRun` / `earlyHalfFastOk` / `normalHalfFastOk`)

`weight` / `pairCap` are `![…] k` vectors indexed by `Fin` literals, and the step function
destructures eight tuples with `match`; under `decide +kernel` both are expensive. The copies
below use direct field arithmetic, projections and `Nat.rec`, and are proven equal to the
originals (`earlyHalfFastOkF2_eq`, `normalHalfFastOkF2_eq`). -/

@[inline] def pairCapF (s t : Shape) (k : ℕ) : ℕ :=
  match k with
  | 0 => Nat.sub (Nat.add (Nat.mul s.B t.J) (Nat.mul t.B s.J)) (Nat.mul s.J t.J)
  | 1 => Nat.add (Nat.mul s.U t.J) (Nat.mul t.U s.J)
  | 2 => Nat.add (Nat.mul s.U t.B) (Nat.mul t.U s.B)
  | _ => Nat.mul s.U t.U

def simStepShF2 (stages : List (P1_7.Bank × ℕ)) (a s sr orr i : ℕ) (sh : Shape)
    (st : SimState) : SimState :=
  let w01 := Nat.sub sh.B sh.J
  let x0 := qStepAcc st.r0 (Nat.add (Nat.mul sr sh.U) (Nat.mul orr 0)) st.h0 st.lossAcc
  let x1 := qStepAcc st.r1 (Nat.add (Nat.mul sr w01) (Nat.mul orr sh.U)) st.h1 x0.2
  let x2 := qStepAcc st.r2 (Nat.add (Nat.mul sr sh.J) (Nat.mul orr 0)) st.h2 x1.2
  let x3 := qStepAcc st.r3 (Nat.add (Nat.mul sr 0) (Nat.mul orr sh.J)) st.h3 x2.2
  let y0 := nStepAcc st.c0 sh.U st.h0 x3.2
  let y1 := nStepAcc st.c1 w01 st.h1 y0.2
  let y2 := nStepAcc st.c2 sh.J st.h2 y1.2
  let y3 := nStepAcc st.c3 0 st.h3 y2.2
  let hasNext := Nat.blt (Nat.add i 1) stages.length
  let gsh := graphShape a s
  let nsh := (stageBank stages (Nat.add i 1)).shape
  let nd := Nat.add (stageRes stages (Nat.add i 1)) 1
  { h0 := cond hasNext (qMin st.h0 (pairCapF gsh nsh 0, nd)) st.h0,
    h1 := cond hasNext (qMin st.h1 (pairCapF gsh nsh 1, nd)) st.h1,
    h2 := cond hasNext (qMin st.h2 (pairCapF gsh nsh 2, nd)) st.h2,
    h3 := cond hasNext (qMin st.h3 (pairCapF gsh nsh 3, nd)) st.h3,
    r0 := x0.1, r1 := x1.1, r2 := x2.1, r3 := x3.1,
    c0 := y0.1, c1 := y1.1, c2 := y2.1, c3 := y3.1,
    p0 := nMax st.p0 0, p1 := nMax st.p1 0, p2 := nMax st.p2 sh.U, p3 := nMax st.p3 sh.B,
    lossAcc := y3.2 }

theorem simStepShF2_eq (stages : List (P1_7.Bank × ℕ)) (a s sr orr i : ℕ) (sh : Shape)
    (st : SimState) : simStepShF2 stages a s sr orr i sh st = simStepSh stages a s sr orr i sh st := rfl

def simRunF2 (stages : List (P1_7.Bank × ℕ)) (a s sr orr : ℕ) (isNormal : Bool)
    (init : SimState) (n : ℕ) : SimState :=
  Nat.rec (motive := fun _ => SimState) init
    (fun k st => simStepShF2 stages a s sr orr k
      (cond (Nat.blt (Nat.add k 1) stages.length) (stageBank stages (Nat.add k 1)).shape
        (cond isNormal ⟨3000, 4184, 900, 530820⟩ ⟨0, 0, 0, 0⟩)) st) n

theorem simRunF2_eq (stages : List (P1_7.Bank × ℕ)) (a s sr orr : ℕ) (isNormal : Bool)
    (init : SimState) : ∀ n, simRunF2 stages a s sr orr isNormal init n = simRun stages a s sr orr isNormal init n := by
  intro n
  induction n with
  | zero => rfl
  | succ k ih =>
    show simStepShF2 stages a s sr orr k _ (simRunF2 stages a s sr orr isNormal init k) = _
    rw [ih, simStepShF2_eq]
    rfl

private theorem ite_bool_eq_cond' (c : Bool) (x : Bool) : (if c = true then x else false) = (bif c then x else false) := by
  cases c <;> rfl

def earlyHalfFastOkF2 (stages : List (P1_7.Bank × ℕ)) (a s cap : ℕ) : Bool :=
  let g := graphShape a s
  let b0 := (stageBank stages 0).shape
  let i0 := pairCapF g b0 0; let i1 := pairCapF g b0 1; let i2 := pairCapF g b0 2; let i3 := pairCapF g b0 3
  bif (Nat.blt 0 stages.length && Nat.beq (stageRes stages 0) 0 && stages.all stageValid &&
      Nat.ble 2 a && Nat.ble a 7 && Nat.blt 0 s && Nat.ble s 56 &&
      Nat.blt (Nat.mul (Nat.sub (Nat.mul 2 a) 1) s) K1.p &&
      Nat.blt i0 K1.p && Nat.blt i1 K1.p && Nat.blt i2 K1.p && Nat.blt i3 K1.p &&
      Nat.blt (Nat.add i2 2) K1.p) && Nat.ble 2 stages.length then
    let sr := fastSeedRate s
    let orr := fastOrdRate a
    let st := simRunF2 stages a s sr orr false (simInit i0 i1 i2 i3 1 2 1 1) (Nat.sub stages.length 1)
    let fee := Nat.add (Nat.add (qCeil st.lossAcc) (simPtBill i0 i1 i2 i3 st))
      ((K1.p + 1) * i2 + i3 + i0 + (2 * a - 1) * ((K1.p + 1) * s))
    let tot := Nat.add (Nat.add fee (Nat.mul (Nat.sub (Nat.mul sr sr) (qFloor st.r0)) (qFloor st.h0)))
      (Nat.mul (Nat.sub (Nat.mul (Nat.mul 2 sr) orr) (qFloor st.r1)) (qFloor st.h1))
    Nat.ble tot cap
  else false

theorem earlyHalfFastOkF2_eq (stages : List (P1_7.Bank × ℕ)) (a s cap : ℕ) :
    earlyHalfFastOkF2 stages a s cap = earlyHalfFastOk stages a s cap := by
  unfold earlyHalfFastOkF2 earlyHalfFastOk
  rw [ite_bool_eq_cond']
  simp only [simRunF2_eq]
  rfl

def normalHalfFastOkF2 (stages : List (P1_7.Bank × ℕ)) (a s baseOC baseSC effCap eCap vCap : ℕ) : Bool :=
  let g := graphShape a s
  let b0 := (stageBank stages 0).shape
  let i0 := pairCapF g b0 0; let i1 := pairCapF g b0 1; let i2 := pairCapF g b0 2; let i3 := pairCapF g b0 3
  bif (Nat.blt 0 stages.length && Nat.beq (stageRes stages 0) 0 && stages.all stageValid &&
      Nat.ble 2 a && Nat.ble a 7 && Nat.blt 0 s && Nat.ble s 56 &&
      Nat.blt (Nat.mul (Nat.sub (Nat.mul 2 a) 1) s) K1.p &&
      Nat.blt i0 K1.p && Nat.blt i1 K1.p && Nat.blt i2 K1.p && Nat.blt i3 K1.p &&
      Nat.blt (Nat.add i2 2) K1.p) && Nat.ble 2 stages.length then
    let sr := fastSeedRate s
    let orr := fastOrdRate a
    let st := simRunF2 stages a s sr orr true (simInit i0 i1 i2 i3 1 2 1 1) stages.length
    let fee := Nat.add (Nat.add (qCeil st.lossAcc) (simPtBill i0 i1 i2 i3 st))
      ((K1.p + 1) * i2 + i3 + i0 + (2 * a - 1) * ((K1.p + 1) * s))
    let eS := qFloor st.h0
    let vS := qFloor st.h1
    let eff := Nat.add (Nat.add fee (Nat.mul baseOC eS)) (Nat.mul baseSC vS)
    Nat.ble eff effCap && Nat.ble eS eCap && Nat.ble vS vCap
  else false

theorem normalHalfFastOkF2_eq (stages : List (P1_7.Bank × ℕ)) (a s baseOC baseSC effCap eCap vCap : ℕ) :
    normalHalfFastOkF2 stages a s baseOC baseSC effCap eCap vCap =
      normalHalfFastOk stages a s baseOC baseSC effCap eCap vCap := by
  unfold normalHalfFastOkF2 normalHalfFastOk
  rw [ite_bool_eq_cond']
  simp only [simRunF2_eq]
  rfl

end SimF2


/-- Check that `(smask, pm, a, s)` is covered by EITHER `boxE`, `boxNLo`, or `boxNHi`! -/
def checkOneAS (smask pm a s : ℕ) : Bool :=
  let capE := boxE smask pm
  let (effL, eL, vL) := boxNLo smask pm
  let (effH, eH, vH) := boxNHi smask pm
  let amask := 31 ^^^ smask
  let hp := helperPairStages amask pm
  let hpLen := Nat.ble 2 hp.length
  let hpE := hpLen && earlyHalfFastOk hp a s capE
  let hpNL := hpLen && Nat.blt 0 effL && normalHalfFastOk hp a s baseOC baseSC effL eL vL
  let hpNH := hpLen && Nat.blt 0 effH && normalHalfFastOk hp a s baseOC baseSC effH eH vH
  let solo := soloStages a s
  let soloOk :=
    if a == 2 && Nat.ble s 30 then
      Nat.ble (seedCap s) capE ||
      (Nat.ble 30 s && (
        (Nat.ble lowFee capE && earlyHalfFastOk solo 2 s capE) ||
        (Nat.blt 0 effL && Nat.ble lowFee effL && normalHalfFastOk solo 2 s baseOC baseSC effL eL vL) ||
        (Nat.blt 0 effH && Nat.ble lowFee effH && normalHalfFastOk solo 2 s baseOC baseSC effH eH vH)))
    else if a == 2 then
      (Nat.ble lowFee capE && earlyHalfFastOk solo 2 s capE) ||
      (Nat.blt 0 effL && Nat.ble lowFee effL && normalHalfFastOk solo 2 s baseOC baseSC effL eL vL) ||
      (Nat.blt 0 effH && Nat.ble lowFee effH && normalHalfFastOk solo 2 s baseOC baseSC effH eH vH)
    else
      earlyHalfFastOk solo a s capE ||
      (Nat.blt 0 effL && normalHalfFastOk solo a s baseOC baseSC effL eL vL) ||
      (Nat.blt 0 effH && normalHalfFastOk solo a s baseOC baseSC effH eH vH)
  hpE || hpNL || hpNH || soloOk

def checkOneASF2 (smask pm a s : ℕ) : Bool :=
  let capE := boxE smask pm
  let (effL, eL, vL) := boxNLo smask pm
  let (effH, eH, vH) := boxNHi smask pm
  let amask := 31 ^^^ smask
  let hp := helperPairStages amask pm
  let hpLen := Nat.ble 2 hp.length
  let hpE := hpLen && earlyHalfFastOkF2 hp a s capE
  let hpNL := hpLen && Nat.blt 0 effL && normalHalfFastOkF2 hp a s baseOC baseSC effL eL vL
  let hpNH := hpLen && Nat.blt 0 effH && normalHalfFastOkF2 hp a s baseOC baseSC effH eH vH
  let solo := soloStages a s
  let soloOk :=
    if a == 2 && Nat.ble s 30 then
      Nat.ble (seedCap s) capE ||
      (Nat.ble 30 s && (
        (Nat.ble lowFee capE && earlyHalfFastOkF2 solo 2 s capE) ||
        (Nat.blt 0 effL && Nat.ble lowFee effL && normalHalfFastOkF2 solo 2 s baseOC baseSC effL eL vL) ||
        (Nat.blt 0 effH && Nat.ble lowFee effH && normalHalfFastOkF2 solo 2 s baseOC baseSC effH eH vH)))
    else if a == 2 then
      (Nat.ble lowFee capE && earlyHalfFastOkF2 solo 2 s capE) ||
      (Nat.blt 0 effL && Nat.ble lowFee effL && normalHalfFastOkF2 solo 2 s baseOC baseSC effL eL vL) ||
      (Nat.blt 0 effH && Nat.ble lowFee effH && normalHalfFastOkF2 solo 2 s baseOC baseSC effH eH vH)
    else
      earlyHalfFastOkF2 solo a s capE ||
      (Nat.blt 0 effL && normalHalfFastOkF2 solo a s baseOC baseSC effL eL vL) ||
      (Nat.blt 0 effH && normalHalfFastOkF2 solo a s baseOC baseSC effH eH vH)
  hpE || hpNL || hpNH || soloOk

theorem checkOneASF2_eq (smask pm a s : ℕ) : checkOneASF2 smask pm a s = checkOneAS smask pm a s := by
  unfold checkOneASF2 checkOneAS
  simp only [earlyHalfFastOkF2_eq, normalHalfFastOkF2_eq]

/-- `checkOneAS` with its most frequently successful disjunct (`hpNL`, first true in ~96% of
calls) tried first. On a miss the fallback re-evaluates the identical `hpNL` term, which the
kernel's whnf cache answers for free, so this costs ~1 simulation per call instead of ~1.55. -/
def checkOneASFast (smask pm a s : ℕ) : Bool :=
  let (effL, eL, vL) := boxNLo smask pm
  let hp := helperPairStages (31 ^^^ smask) pm
  (Nat.ble 2 hp.length && Nat.blt 0 effL && normalHalfFastOkF2 hp a s baseOC baseSC effL eL vL) ||
    checkOneASF2 smask pm a s

theorem checkOneAS_of_fast {smask pm a s : ℕ} (h : checkOneASFast smask pm a s = true) :
    checkOneAS smask pm a s = true := by
  unfold checkOneASFast at h
  simp only [normalHalfFastOkF2_eq, checkOneASF2_eq] at h
  rcases hb : boxNLo smask pm with ⟨effL, eL, vL⟩
  rcases hbH : boxNHi smask pm with ⟨effH, eH, vH⟩
  simp only [hb, Bool.or_eq_true] at h
  rcases h with hnl | hc
  · unfold checkOneAS
    simp only [hb, hbH, Bool.or_eq_true]
    exact Or.inl (Or.inl (Or.inr hnl))
  · exact hc

/-- Bitmask over `s` of where the cheap `hpE` simulation succeeds, keyed by `((pm*32+smask)*8+a)` (generated offline; only used as a hint, soundness never depends on it). -/
def hintE29 (key : ℕ) : ℕ :=
  (bif Nat.blt key 525 then (bif Nat.blt key 270 then (bif Nat.blt key 127 then (bif Nat.blt key 68 then (bif Nat.blt key 38 then (bif Nat.blt key 23 then (bif Nat.blt key 15 then (bif Nat.blt key 12 then (bif Nat.blt key 11 then (bif Nat.beq key 10 then 34359738366 else 0) else (bif Nat.beq key 11 then 67108862 else 0)) else (bif Nat.blt key 13 then (bif Nat.beq key 12 then 2097150 else 0) else (bif Nat.blt key 14 then (bif Nat.beq key 13 then 131070 else 0) else (bif Nat.beq key 14 then 32766 else 0)))) else (bif Nat.blt key 20 then (bif Nat.blt key 18 then (bif Nat.beq key 15 then 30 else 0) else (bif Nat.blt key 19 then (bif Nat.beq key 18 then 34359738366 else 0) else (bif Nat.beq key 19 then 67108862 else 0))) else (bif Nat.blt key 21 then (bif Nat.beq key 20 then 2097150 else 0) else (bif Nat.blt key 22 then (bif Nat.beq key 21 then 131070 else 0) else (bif Nat.beq key 22 then 32766 else 0))))) else (bif Nat.blt key 30 then (bif Nat.blt key 27 then (bif Nat.blt key 26 then (bif Nat.beq key 23 then 14 else 0) else (bif Nat.beq key 26 then 34359738366 else 0)) else (bif Nat.blt key 28 then (bif Nat.beq key 27 then 67108862 else 0) else (bif Nat.blt key 29 then (bif Nat.beq key 28 then 2097150 else 0) else (bif Nat.beq key 29 then 131070 else 0)))) else (bif Nat.blt key 35 then (bif Nat.blt key 31 then (bif Nat.beq key 30 then 32766 else 0) else (bif Nat.blt key 34 then (bif Nat.beq key 31 then 14 else 0) else (bif Nat.beq key 34 then 34359738366 else 0))) else (bif Nat.blt key 36 then (bif Nat.beq key 35 then 67108862 else 0) else (bif Nat.blt key 37 then (bif Nat.beq key 36 then 2097150 else 0) else (bif Nat.beq key 37 then 131070 else 0)))))) else (bif Nat.blt key 53 then (bif Nat.blt key 45 then (bif Nat.blt key 42 then (bif Nat.blt key 39 then (bif Nat.beq key 38 then 32766 else 0) else (bif Nat.beq key 39 then 14 else 0)) else (bif Nat.blt key 43 then (bif Nat.beq key 42 then 34359738366 else 0) else (bif Nat.blt key 44 then (bif Nat.beq key 43 then 67108862 else 0) else (bif Nat.beq key 44 then 2097150 else 0)))) else (bif Nat.blt key 50 then (bif Nat.blt key 46 then (bif Nat.beq key 45 then 131070 else 0) else (bif Nat.blt key 47 then (bif Nat.beq key 46 then 32766 else 0) else (bif Nat.beq key 47 then 14 else 0))) else (bif Nat.blt key 51 then (bif Nat.beq key 50 then 34359738366 else 0) else (bif Nat.blt key 52 then (bif Nat.beq key 51 then 67108862 else 0) else (bif Nat.beq key 52 then 2097150 else 0))))) else (bif Nat.blt key 60 then (bif Nat.blt key 55 then (bif Nat.blt key 54 then (bif Nat.beq key 53 then 131070 else 0) else (bif Nat.beq key 54 then 32766 else 0)) else (bif Nat.blt key 58 then (bif Nat.beq key 55 then 14 else 0) else (bif Nat.blt key 59 then (bif Nat.beq key 58 then 8589934590 else 0) else (bif Nat.beq key 59 then 33554430 else 0)))) else (bif Nat.blt key 63 then (bif Nat.blt key 61 then (bif Nat.beq key 60 then 1048574 else 0) else (bif Nat.blt key 62 then (bif Nat.beq key 61 then 65534 else 0) else (bif Nat.beq key 62 then 16382 else 0))) else (bif Nat.blt key 66 then (bif Nat.beq key 63 then 14 else 0) else (bif Nat.blt key 67 then (bif Nat.beq key 66 then 34359738366 else 0) else (bif Nat.beq key 67 then 67108862 else 0))))))) else (bif Nat.blt key 98 then (bif Nat.blt key 83 then (bif Nat.blt key 75 then (bif Nat.blt key 70 then (bif Nat.blt key 69 then (bif Nat.beq key 68 then 2097150 else 0) else (bif Nat.beq key 69 then 131070 else 0)) else (bif Nat.blt key 71 then (bif Nat.beq key 70 then 32766 else 0) else (bif Nat.blt key 74 then (bif Nat.beq key 71 then 14 else 0) else (bif Nat.beq key 74 then 34359738366 else 0)))) else (bif Nat.blt key 78 then (bif Nat.blt key 76 then (bif Nat.beq key 75 then 67108862 else 0) else (bif Nat.blt key 77 then (bif Nat.beq key 76 then 2097150 else 0) else (bif Nat.beq key 77 then 131070 else 0))) else (bif Nat.blt key 79 then (bif Nat.beq key 78 then 32766 else 0) else (bif Nat.blt key 82 then (bif Nat.beq key 79 then 14 else 0) else (bif Nat.beq key 82 then 34359738366 else 0))))) else (bif Nat.blt key 90 then (bif Nat.blt key 85 then (bif Nat.blt key 84 then (bif Nat.beq key 83 then 67108862 else 0) else (bif Nat.beq key 84 then 2097150 else 0)) else (bif Nat.blt key 86 then (bif Nat.beq key 85 then 131070 else 0) else (bif Nat.blt key 87 then (bif Nat.beq key 86 then 32766 else 0) else (bif Nat.beq key 87 then 14 else 0)))) else (bif Nat.blt key 93 then (bif Nat.blt key 91 then (bif Nat.beq key 90 then 34359738366 else 0) else (bif Nat.blt key 92 then (bif Nat.beq key 91 then 67108862 else 0) else (bif Nat.beq key 92 then 2097150 else 0))) else (bif Nat.blt key 94 then (bif Nat.beq key 93 then 131070 else 0) else (bif Nat.blt key 95 then (bif Nat.beq key 94 then 32766 else 0) else (bif Nat.beq key 95 then 14 else 0)))))) else (bif Nat.blt key 111 then (bif Nat.blt key 103 then (bif Nat.blt key 100 then (bif Nat.blt key 99 then (bif Nat.beq key 98 then 34359738366 else 0) else (bif Nat.beq key 99 then 67108862 else 0)) else (bif Nat.blt key 101 then (bif Nat.beq key 100 then 2097150 else 0) else (bif Nat.blt key 102 then (bif Nat.beq key 101 then 131070 else 0) else (bif Nat.beq key 102 then 32766 else 0)))) else (bif Nat.blt key 108 then (bif Nat.blt key 106 then (bif Nat.beq key 103 then 14 else 0) else (bif Nat.blt key 107 then (bif Nat.beq key 106 then 34359738366 else 0) else (bif Nat.beq key 107 then 67108862 else 0))) else (bif Nat.blt key 109 then (bif Nat.beq key 108 then 2097150 else 0) else (bif Nat.blt key 110 then (bif Nat.beq key 109 then 131070 else 0) else (bif Nat.beq key 110 then 32766 else 0))))) else (bif Nat.blt key 119 then (bif Nat.blt key 116 then (bif Nat.blt key 114 then (bif Nat.beq key 111 then 14 else 0) else (bif Nat.blt key 115 then (bif Nat.beq key 114 then 17179869182 else 0) else (bif Nat.beq key 115 then 67108862 else 0))) else (bif Nat.blt key 117 then (bif Nat.beq key 116 then 1048574 else 0) else (bif Nat.blt key 118 then (bif Nat.beq key 117 then 131070 else 0) else (bif Nat.beq key 118 then 32766 else 0)))) else (bif Nat.blt key 124 then (bif Nat.blt key 122 then (bif Nat.beq key 119 then 14 else 0) else (bif Nat.blt key 123 then (bif Nat.beq key 122 then 1073741822 else 0) else (bif Nat.beq key 123 then 4194302 else 0))) else (bif Nat.blt key 125 then (bif Nat.beq key 124 then 131070 else 0) else (bif Nat.blt key 126 then (bif Nat.beq key 125 then 16382 else 0) else (bif Nat.beq key 126 then 2046 else 0)))))))) else (bif Nat.blt key 187 then (bif Nat.blt key 157 then (bif Nat.blt key 142 then (bif Nat.blt key 134 then (bif Nat.blt key 131 then (bif Nat.blt key 130 then (bif Nat.beq key 127 then 14 else 0) else (bif Nat.beq key 130 then 2147483646 else 0)) else (bif Nat.blt key 132 then (bif Nat.beq key 131 then 8388606 else 0) else (bif Nat.blt key 133 then (bif Nat.beq key 132 then 262142 else 0) else (bif Nat.beq key 133 then 32766 else 0)))) else (bif Nat.blt key 139 then (bif Nat.blt key 135 then (bif Nat.beq key 134 then 8190 else 0) else (bif Nat.blt key 138 then (bif Nat.beq key 135 then 6 else 0) else (bif Nat.beq key 138 then 2147483646 else 0))) else (bif Nat.blt key 140 then (bif Nat.beq key 139 then 8388606 else 0) else (bif Nat.blt key 141 then (bif Nat.beq key 140 then 262142 else 0) else (bif Nat.beq key 141 then 32766 else 0))))) else (bif Nat.blt key 149 then (bif Nat.blt key 146 then (bif Nat.blt key 143 then (bif Nat.beq key 142 then 8190 else 0) else (bif Nat.beq key 143 then 6 else 0)) else (bif Nat.blt key 147 then (bif Nat.beq key 146 then 2147483646 else 0) else (bif Nat.blt key 148 then (bif Nat.beq key 147 then 8388606 else 0) else (bif Nat.beq key 148 then 262142 else 0)))) else (bif Nat.blt key 154 then (bif Nat.blt key 150 then (bif Nat.beq key 149 then 32766 else 0) else (bif Nat.blt key 151 then (bif Nat.beq key 150 then 8190 else 0) else (bif Nat.beq key 151 then 6 else 0))) else (bif Nat.blt key 155 then (bif Nat.beq key 154 then 2147483646 else 0) else (bif Nat.blt key 156 then (bif Nat.beq key 155 then 8388606 else 0) else (bif Nat.beq key 156 then 262142 else 0)))))) else (bif Nat.blt key 172 then (bif Nat.blt key 164 then (bif Nat.blt key 159 then (bif Nat.blt key 158 then (bif Nat.beq key 157 then 32766 else 0) else (bif Nat.beq key 158 then 8190 else 0)) else (bif Nat.blt key 162 then (bif Nat.beq key 159 then 6 else 0) else (bif Nat.blt key 163 then (bif Nat.beq key 162 then 2147483646 else 0) else (bif Nat.beq key 163 then 8388606 else 0)))) else (bif Nat.blt key 167 then (bif Nat.blt key 165 then (bif Nat.beq key 164 then 262142 else 0) else (bif Nat.blt key 166 then (bif Nat.beq key 165 then 32766 else 0) else (bif Nat.beq key 166 then 8190 else 0))) else (bif Nat.blt key 170 then (bif Nat.beq key 167 then 6 else 0) else (bif Nat.blt key 171 then (bif Nat.beq key 170 then 2147483646 else 0) else (bif Nat.beq key 171 then 8388606 else 0))))) else (bif Nat.blt key 179 then (bif Nat.blt key 174 then (bif Nat.blt key 173 then (bif Nat.beq key 172 then 262142 else 0) else (bif Nat.beq key 173 then 32766 else 0)) else (bif Nat.blt key 175 then (bif Nat.beq key 174 then 8190 else 0) else (bif Nat.blt key 178 then (bif Nat.beq key 175 then 6 else 0) else (bif Nat.beq key 178 then 2147483646 else 0)))) else (bif Nat.blt key 182 then (bif Nat.blt key 180 then (bif Nat.beq key 179 then 8388606 else 0) else (bif Nat.blt key 181 then (bif Nat.beq key 180 then 262142 else 0) else (bif Nat.beq key 181 then 32766 else 0))) else (bif Nat.blt key 183 then (bif Nat.beq key 182 then 8190 else 0) else (bif Nat.blt key 186 then (bif Nat.beq key 183 then 6 else 0) else (bif Nat.beq key 186 then 1073741822 else 0))))))) else (bif Nat.blt key 215 then (bif Nat.blt key 202 then (bif Nat.blt key 194 then (bif Nat.blt key 189 then (bif Nat.blt key 188 then (bif Nat.beq key 187 then 4194302 else 0) else (bif Nat.beq key 188 then 131070 else 0)) else (bif Nat.blt key 190 then (bif Nat.beq key 189 then 16382 else 0) else (bif Nat.blt key 191 then (bif Nat.beq key 190 then 4094 else 0) else (bif Nat.beq key 191 then 6 else 0)))) else (bif Nat.blt key 197 then (bif Nat.blt key 195 then (bif Nat.beq key 194 then 16777214 else 0) else (bif Nat.blt key 196 then (bif Nat.beq key 195 then 131070 else 0) else (bif Nat.beq key 196 then 16382 else 0))) else (bif Nat.blt key 198 then (bif Nat.beq key 197 then 2046 else 0) else (bif Nat.blt key 199 then (bif Nat.beq key 198 then 1022 else 0) else (bif Nat.beq key 199 then 6 else 0))))) else (bif Nat.blt key 207 then (bif Nat.blt key 204 then (bif Nat.blt key 203 then (bif Nat.beq key 202 then 16777214 else 0) else (bif Nat.beq key 203 then 131070 else 0)) else (bif Nat.blt key 205 then (bif Nat.beq key 204 then 16382 else 0) else (bif Nat.blt key 206 then (bif Nat.beq key 205 then 2046 else 0) else (bif Nat.beq key 206 then 1022 else 0)))) else (bif Nat.blt key 212 then (bif Nat.blt key 210 then (bif Nat.beq key 207 then 6 else 0) else (bif Nat.blt key 211 then (bif Nat.beq key 210 then 16777214 else 0) else (bif Nat.beq key 211 then 131070 else 0))) else (bif Nat.blt key 213 then (bif Nat.beq key 212 then 16382 else 0) else (bif Nat.blt key 214 then (bif Nat.beq key 213 then 2046 else 0) else (bif Nat.beq key 214 then 1022 else 0)))))) else (bif Nat.blt key 230 then (bif Nat.blt key 222 then (bif Nat.blt key 219 then (bif Nat.blt key 218 then (bif Nat.beq key 215 then 6 else 0) else (bif Nat.beq key 218 then 16777214 else 0)) else (bif Nat.blt key 220 then (bif Nat.beq key 219 then 131070 else 0) else (bif Nat.blt key 221 then (bif Nat.beq key 220 then 16382 else 0) else (bif Nat.beq key 221 then 2046 else 0)))) else (bif Nat.blt key 227 then (bif Nat.blt key 223 then (bif Nat.beq key 222 then 1022 else 0) else (bif Nat.blt key 226 then (bif Nat.beq key 223 then 6 else 0) else (bif Nat.beq key 226 then 67108862 else 0))) else (bif Nat.blt key 228 then (bif Nat.beq key 227 then 524286 else 0) else (bif Nat.blt key 229 then (bif Nat.beq key 228 then 32766 else 0) else (bif Nat.beq key 229 then 4094 else 0))))) else (bif Nat.blt key 238 then (bif Nat.blt key 235 then (bif Nat.blt key 231 then (bif Nat.beq key 230 then 1022 else 0) else (bif Nat.blt key 234 then (bif Nat.beq key 231 then 6 else 0) else (bif Nat.beq key 234 then 67108862 else 0))) else (bif Nat.blt key 236 then (bif Nat.beq key 235 then 524286 else 0) else (bif Nat.blt key 237 then (bif Nat.beq key 236 then 32766 else 0) else (bif Nat.beq key 237 then 4094 else 0)))) else (bif Nat.blt key 267 then (bif Nat.blt key 239 then (bif Nat.beq key 238 then 1022 else 0) else (bif Nat.blt key 266 then (bif Nat.beq key 239 then 6 else 0) else (bif Nat.beq key 266 then 2147483646 else 0))) else (bif Nat.blt key 268 then (bif Nat.beq key 267 then 8388606 else 0) else (bif Nat.blt key 269 then (bif Nat.beq key 268 then 262142 else 0) else (bif Nat.beq key 269 then 32766 else 0))))))))) else (bif Nat.blt key 389 then (bif Nat.blt key 330 then (bif Nat.blt key 300 then (bif Nat.blt key 285 then (bif Nat.blt key 277 then (bif Nat.blt key 274 then (bif Nat.blt key 271 then (bif Nat.beq key 270 then 8190 else 0) else (bif Nat.beq key 271 then 30 else 0)) else (bif Nat.blt key 275 then (bif Nat.beq key 274 then 4294967294 else 0) else (bif Nat.blt key 276 then (bif Nat.beq key 275 then 8388606 else 0) else (bif Nat.beq key 276 then 262142 else 0)))) else (bif Nat.blt key 282 then (bif Nat.blt key 278 then (bif Nat.beq key 277 then 32766 else 0) else (bif Nat.blt key 279 then (bif Nat.beq key 278 then 8190 else 0) else (bif Nat.beq key 279 then 14 else 0))) else (bif Nat.blt key 283 then (bif Nat.beq key 282 then 2147483646 else 0) else (bif Nat.blt key 284 then (bif Nat.beq key 283 then 8388606 else 0) else (bif Nat.beq key 284 then 262142 else 0))))) else (bif Nat.blt key 292 then (bif Nat.blt key 287 then (bif Nat.blt key 286 then (bif Nat.beq key 285 then 32766 else 0) else (bif Nat.beq key 286 then 4094 else 0)) else (bif Nat.blt key 290 then (bif Nat.beq key 287 then 14 else 0) else (bif Nat.blt key 291 then (bif Nat.beq key 290 then 4294967294 else 0) else (bif Nat.beq key 291 then 8388606 else 0)))) else (bif Nat.blt key 295 then (bif Nat.blt key 293 then (bif Nat.beq key 292 then 262142 else 0) else (bif Nat.blt key 294 then (bif Nat.beq key 293 then 32766 else 0) else (bif Nat.beq key 294 then 8190 else 0))) else (bif Nat.blt key 298 then (bif Nat.beq key 295 then 14 else 0) else (bif Nat.blt key 299 then (bif Nat.beq key 298 then 2147483646 else 0) else (bif Nat.beq key 299 then 8388606 else 0)))))) else (bif Nat.blt key 315 then (bif Nat.blt key 307 then (bif Nat.blt key 302 then (bif Nat.blt key 301 then (bif Nat.beq key 300 then 262142 else 0) else (bif Nat.beq key 301 then 32766 else 0)) else (bif Nat.blt key 303 then (bif Nat.beq key 302 then 8190 else 0) else (bif Nat.blt key 306 then (bif Nat.beq key 303 then 14 else 0) else (bif Nat.beq key 306 then 2147483646 else 0)))) else (bif Nat.blt key 310 then (bif Nat.blt key 308 then (bif Nat.beq key 307 then 8388606 else 0) else (bif Nat.blt key 309 then (bif Nat.beq key 308 then 262142 else 0) else (bif Nat.beq key 309 then 32766 else 0))) else (bif Nat.blt key 311 then (bif Nat.beq key 310 then 8190 else 0) else (bif Nat.blt key 314 then (bif Nat.beq key 311 then 14 else 0) else (bif Nat.beq key 314 then 536870910 else 0))))) else (bif Nat.blt key 322 then (bif Nat.blt key 317 then (bif Nat.blt key 316 then (bif Nat.beq key 315 then 2097150 else 0) else (bif Nat.beq key 316 then 65534 else 0)) else (bif Nat.blt key 318 then (bif Nat.beq key 317 then 8190 else 0) else (bif Nat.blt key 319 then (bif Nat.beq key 318 then 2046 else 0) else (bif Nat.beq key 319 then 14 else 0)))) else (bif Nat.blt key 325 then (bif Nat.blt key 323 then (bif Nat.beq key 322 then 4294967294 else 0) else (bif Nat.blt key 324 then (bif Nat.beq key 323 then 8388606 else 0) else (bif Nat.beq key 324 then 262142 else 0))) else (bif Nat.blt key 326 then (bif Nat.beq key 325 then 32766 else 0) else (bif Nat.blt key 327 then (bif Nat.beq key 326 then 8190 else 0) else (bif Nat.beq key 327 then 14 else 0))))))) else (bif Nat.blt key 358 then (bif Nat.blt key 343 then (bif Nat.blt key 335 then (bif Nat.blt key 332 then (bif Nat.blt key 331 then (bif Nat.beq key 330 then 2147483646 else 0) else (bif Nat.beq key 331 then 8388606 else 0)) else (bif Nat.blt key 333 then (bif Nat.beq key 332 then 262142 else 0) else (bif Nat.blt key 334 then (bif Nat.beq key 333 then 32766 else 0) else (bif Nat.beq key 334 then 8190 else 0)))) else (bif Nat.blt key 340 then (bif Nat.blt key 338 then (bif Nat.beq key 335 then 14 else 0) else (bif Nat.blt key 339 then (bif Nat.beq key 338 then 4294967294 else 0) else (bif Nat.beq key 339 then 8388606 else 0))) else (bif Nat.blt key 341 then (bif Nat.beq key 340 then 262142 else 0) else (bif Nat.blt key 342 then (bif Nat.beq key 341 then 32766 else 0) else (bif Nat.beq key 342 then 8190 else 0))))) else (bif Nat.blt key 350 then (bif Nat.blt key 347 then (bif Nat.blt key 346 then (bif Nat.beq key 343 then 14 else 0) else (bif Nat.beq key 346 then 2147483646 else 0)) else (bif Nat.blt key 348 then (bif Nat.beq key 347 then 8388606 else 0) else (bif Nat.blt key 349 then (bif Nat.beq key 348 then 262142 else 0) else (bif Nat.beq key 349 then 32766 else 0)))) else (bif Nat.blt key 355 then (bif Nat.blt key 351 then (bif Nat.beq key 350 then 4094 else 0) else (bif Nat.blt key 354 then (bif Nat.beq key 351 then 14 else 0) else (bif Nat.beq key 354 then 2147483646 else 0))) else (bif Nat.blt key 356 then (bif Nat.beq key 355 then 8388606 else 0) else (bif Nat.blt key 357 then (bif Nat.beq key 356 then 262142 else 0) else (bif Nat.beq key 357 then 32766 else 0)))))) else (bif Nat.blt key 373 then (bif Nat.blt key 365 then (bif Nat.blt key 362 then (bif Nat.blt key 359 then (bif Nat.beq key 358 then 8190 else 0) else (bif Nat.beq key 359 then 14 else 0)) else (bif Nat.blt key 363 then (bif Nat.beq key 362 then 2147483646 else 0) else (bif Nat.blt key 364 then (bif Nat.beq key 363 then 8388606 else 0) else (bif Nat.beq key 364 then 262142 else 0)))) else (bif Nat.blt key 370 then (bif Nat.blt key 366 then (bif Nat.beq key 365 then 32766 else 0) else (bif Nat.blt key 367 then (bif Nat.beq key 366 then 4094 else 0) else (bif Nat.beq key 367 then 14 else 0))) else (bif Nat.blt key 371 then (bif Nat.beq key 370 then 2147483646 else 0) else (bif Nat.blt key 372 then (bif Nat.beq key 371 then 4194302 else 0) else (bif Nat.beq key 372 then 131070 else 0))))) else (bif Nat.blt key 381 then (bif Nat.blt key 378 then (bif Nat.blt key 374 then (bif Nat.beq key 373 then 16382 else 0) else (bif Nat.blt key 375 then (bif Nat.beq key 374 then 4094 else 0) else (bif Nat.beq key 375 then 14 else 0))) else (bif Nat.blt key 379 then (bif Nat.beq key 378 then 2147483646 else 0) else (bif Nat.blt key 380 then (bif Nat.beq key 379 then 4194302 else 0) else (bif Nat.beq key 380 then 131070 else 0)))) else (bif Nat.blt key 386 then (bif Nat.blt key 382 then (bif Nat.beq key 381 then 8190 else 0) else (bif Nat.blt key 383 then (bif Nat.beq key 382 then 2046 else 0) else (bif Nat.beq key 383 then 14 else 0))) else (bif Nat.blt key 387 then (bif Nat.beq key 386 then 2147483646 else 0) else (bif Nat.blt key 388 then (bif Nat.beq key 387 then 8388606 else 0) else (bif Nat.beq key 388 then 262142 else 0)))))))) else (bif Nat.blt key 450 then (bif Nat.blt key 419 then (bif Nat.blt key 404 then (bif Nat.blt key 396 then (bif Nat.blt key 391 then (bif Nat.blt key 390 then (bif Nat.beq key 389 then 32766 else 0) else (bif Nat.beq key 390 then 8190 else 0)) else (bif Nat.blt key 394 then (bif Nat.beq key 391 then 6 else 0) else (bif Nat.blt key 395 then (bif Nat.beq key 394 then 2147483646 else 0) else (bif Nat.beq key 395 then 8388606 else 0)))) else (bif Nat.blt key 399 then (bif Nat.blt key 397 then (bif Nat.beq key 396 then 262142 else 0) else (bif Nat.blt key 398 then (bif Nat.beq key 397 then 32766 else 0) else (bif Nat.beq key 398 then 8190 else 0))) else (bif Nat.blt key 402 then (bif Nat.beq key 399 then 6 else 0) else (bif Nat.blt key 403 then (bif Nat.beq key 402 then 2147483646 else 0) else (bif Nat.beq key 403 then 8388606 else 0))))) else (bif Nat.blt key 411 then (bif Nat.blt key 406 then (bif Nat.blt key 405 then (bif Nat.beq key 404 then 262142 else 0) else (bif Nat.beq key 405 then 32766 else 0)) else (bif Nat.blt key 407 then (bif Nat.beq key 406 then 8190 else 0) else (bif Nat.blt key 410 then (bif Nat.beq key 407 then 6 else 0) else (bif Nat.beq key 410 then 2147483646 else 0)))) else (bif Nat.blt key 414 then (bif Nat.blt key 412 then (bif Nat.beq key 411 then 8388606 else 0) else (bif Nat.blt key 413 then (bif Nat.beq key 412 then 262142 else 0) else (bif Nat.beq key 413 then 32766 else 0))) else (bif Nat.blt key 415 then (bif Nat.beq key 414 then 4094 else 0) else (bif Nat.blt key 418 then (bif Nat.beq key 415 then 6 else 0) else (bif Nat.beq key 418 then 2147483646 else 0)))))) else (bif Nat.blt key 434 then (bif Nat.blt key 426 then (bif Nat.blt key 421 then (bif Nat.blt key 420 then (bif Nat.beq key 419 then 8388606 else 0) else (bif Nat.beq key 420 then 262142 else 0)) else (bif Nat.blt key 422 then (bif Nat.beq key 421 then 32766 else 0) else (bif Nat.blt key 423 then (bif Nat.beq key 422 then 8190 else 0) else (bif Nat.beq key 423 then 6 else 0)))) else (bif Nat.blt key 429 then (bif Nat.blt key 427 then (bif Nat.beq key 426 then 2147483646 else 0) else (bif Nat.blt key 428 then (bif Nat.beq key 427 then 8388606 else 0) else (bif Nat.beq key 428 then 262142 else 0))) else (bif Nat.blt key 430 then (bif Nat.beq key 429 then 32766 else 0) else (bif Nat.blt key 431 then (bif Nat.beq key 430 then 4094 else 0) else (bif Nat.beq key 431 then 6 else 0))))) else (bif Nat.blt key 442 then (bif Nat.blt key 437 then (bif Nat.blt key 435 then (bif Nat.beq key 434 then 2147483646 else 0) else (bif Nat.blt key 436 then (bif Nat.beq key 435 then 8388606 else 0) else (bif Nat.beq key 436 then 262142 else 0))) else (bif Nat.blt key 438 then (bif Nat.beq key 437 then 32766 else 0) else (bif Nat.blt key 439 then (bif Nat.beq key 438 then 4094 else 0) else (bif Nat.beq key 439 then 6 else 0)))) else (bif Nat.blt key 445 then (bif Nat.blt key 443 then (bif Nat.beq key 442 then 536870910 else 0) else (bif Nat.blt key 444 then (bif Nat.beq key 443 then 2097150 else 0) else (bif Nat.beq key 444 then 65534 else 0))) else (bif Nat.blt key 446 then (bif Nat.beq key 445 then 8190 else 0) else (bif Nat.blt key 447 then (bif Nat.beq key 446 then 2046 else 0) else (bif Nat.beq key 447 then 6 else 0))))))) else (bif Nat.blt key 478 then (bif Nat.blt key 463 then (bif Nat.blt key 455 then (bif Nat.blt key 452 then (bif Nat.blt key 451 then (bif Nat.beq key 450 then 2147483646 else 0) else (bif Nat.beq key 451 then 8388606 else 0)) else (bif Nat.blt key 453 then (bif Nat.beq key 452 then 262142 else 0) else (bif Nat.blt key 454 then (bif Nat.beq key 453 then 32766 else 0) else (bif Nat.beq key 454 then 4094 else 0)))) else (bif Nat.blt key 460 then (bif Nat.blt key 458 then (bif Nat.beq key 455 then 6 else 0) else (bif Nat.blt key 459 then (bif Nat.beq key 458 then 2147483646 else 0) else (bif Nat.beq key 459 then 4194302 else 0))) else (bif Nat.blt key 461 then (bif Nat.beq key 460 then 262142 else 0) else (bif Nat.blt key 462 then (bif Nat.beq key 461 then 32766 else 0) else (bif Nat.beq key 462 then 4094 else 0))))) else (bif Nat.blt key 470 then (bif Nat.blt key 467 then (bif Nat.blt key 466 then (bif Nat.beq key 463 then 6 else 0) else (bif Nat.beq key 466 then 2147483646 else 0)) else (bif Nat.blt key 468 then (bif Nat.beq key 467 then 4194302 else 0) else (bif Nat.blt key 469 then (bif Nat.beq key 468 then 262142 else 0) else (bif Nat.beq key 469 then 32766 else 0)))) else (bif Nat.blt key 475 then (bif Nat.blt key 471 then (bif Nat.beq key 470 then 4094 else 0) else (bif Nat.blt key 474 then (bif Nat.beq key 471 then 6 else 0) else (bif Nat.beq key 474 then 2147483646 else 0))) else (bif Nat.blt key 476 then (bif Nat.beq key 475 then 4194302 else 0) else (bif Nat.blt key 477 then (bif Nat.beq key 476 then 131070 else 0) else (bif Nat.beq key 477 then 16382 else 0)))))) else (bif Nat.blt key 493 then (bif Nat.blt key 485 then (bif Nat.blt key 482 then (bif Nat.blt key 479 then (bif Nat.beq key 478 then 4094 else 0) else (bif Nat.beq key 479 then 6 else 0)) else (bif Nat.blt key 483 then (bif Nat.beq key 482 then 1073741822 else 0) else (bif Nat.blt key 484 then (bif Nat.beq key 483 then 4194302 else 0) else (bif Nat.beq key 484 then 131070 else 0)))) else (bif Nat.blt key 490 then (bif Nat.blt key 486 then (bif Nat.beq key 485 then 16382 else 0) else (bif Nat.blt key 487 then (bif Nat.beq key 486 then 4094 else 0) else (bif Nat.beq key 487 then 6 else 0))) else (bif Nat.blt key 491 then (bif Nat.beq key 490 then 1073741822 else 0) else (bif Nat.blt key 492 then (bif Nat.beq key 491 then 4194302 else 0) else (bif Nat.beq key 492 then 131070 else 0))))) else (bif Nat.blt key 501 then (bif Nat.blt key 498 then (bif Nat.blt key 494 then (bif Nat.beq key 493 then 16382 else 0) else (bif Nat.blt key 495 then (bif Nat.beq key 494 then 4094 else 0) else (bif Nat.beq key 495 then 6 else 0))) else (bif Nat.blt key 499 then (bif Nat.beq key 498 then 134217726 else 0) else (bif Nat.blt key 500 then (bif Nat.beq key 499 then 524286 else 0) else (bif Nat.beq key 500 then 32766 else 0)))) else (bif Nat.blt key 522 then (bif Nat.blt key 502 then (bif Nat.beq key 501 then 4094 else 0) else (bif Nat.blt key 503 then (bif Nat.beq key 502 then 1022 else 0) else (bif Nat.beq key 503 then 6 else 0))) else (bif Nat.blt key 523 then (bif Nat.beq key 522 then 2147483646 else 0) else (bif Nat.blt key 524 then (bif Nat.beq key 523 then 2097150 else 0) else (bif Nat.beq key 524 then 65534 else 0)))))))))) else (bif Nat.blt key 779 then (bif Nat.blt key 644 then (bif Nat.blt key 583 then (bif Nat.blt key 555 then (bif Nat.blt key 540 then (bif Nat.blt key 532 then (bif Nat.blt key 527 then (bif Nat.blt key 526 then (bif Nat.beq key 525 then 8190 else 0) else (bif Nat.beq key 526 then 2046 else 0)) else (bif Nat.blt key 530 then (bif Nat.beq key 527 then 30 else 0) else (bif Nat.blt key 531 then (bif Nat.beq key 530 then 2147483646 else 0) else (bif Nat.beq key 531 then 2097150 else 0)))) else (bif Nat.blt key 535 then (bif Nat.blt key 533 then (bif Nat.beq key 532 then 65534 else 0) else (bif Nat.blt key 534 then (bif Nat.beq key 533 then 8190 else 0) else (bif Nat.beq key 534 then 2046 else 0))) else (bif Nat.blt key 538 then (bif Nat.beq key 535 then 14 else 0) else (bif Nat.blt key 539 then (bif Nat.beq key 538 then 1073741822 else 0) else (bif Nat.beq key 539 then 2097150 else 0))))) else (bif Nat.blt key 547 then (bif Nat.blt key 542 then (bif Nat.blt key 541 then (bif Nat.beq key 540 then 65534 else 0) else (bif Nat.beq key 541 then 8190 else 0)) else (bif Nat.blt key 543 then (bif Nat.beq key 542 then 2046 else 0) else (bif Nat.blt key 546 then (bif Nat.beq key 543 then 14 else 0) else (bif Nat.beq key 546 then 2147483646 else 0)))) else (bif Nat.blt key 550 then (bif Nat.blt key 548 then (bif Nat.beq key 547 then 2097150 else 0) else (bif Nat.blt key 549 then (bif Nat.beq key 548 then 65534 else 0) else (bif Nat.beq key 549 then 8190 else 0))) else (bif Nat.blt key 551 then (bif Nat.beq key 550 then 2046 else 0) else (bif Nat.blt key 554 then (bif Nat.beq key 551 then 14 else 0) else (bif Nat.beq key 554 then 2147483646 else 0)))))) else (bif Nat.blt key 570 then (bif Nat.blt key 562 then (bif Nat.blt key 557 then (bif Nat.blt key 556 then (bif Nat.beq key 555 then 2097150 else 0) else (bif Nat.beq key 556 then 65534 else 0)) else (bif Nat.blt key 558 then (bif Nat.beq key 557 then 8190 else 0) else (bif Nat.blt key 559 then (bif Nat.beq key 558 then 2046 else 0) else (bif Nat.beq key 559 then 14 else 0)))) else (bif Nat.blt key 565 then (bif Nat.blt key 563 then (bif Nat.beq key 562 then 1073741822 else 0) else (bif Nat.blt key 564 then (bif Nat.beq key 563 then 2097150 else 0) else (bif Nat.beq key 564 then 65534 else 0))) else (bif Nat.blt key 566 then (bif Nat.beq key 565 then 8190 else 0) else (bif Nat.blt key 567 then (bif Nat.beq key 566 then 2046 else 0) else (bif Nat.beq key 567 then 14 else 0))))) else (bif Nat.blt key 575 then (bif Nat.blt key 572 then (bif Nat.blt key 571 then (bif Nat.beq key 570 then 268435454 else 0) else (bif Nat.beq key 571 then 524286 else 0)) else (bif Nat.blt key 573 then (bif Nat.beq key 572 then 16382 else 0) else (bif Nat.blt key 574 then (bif Nat.beq key 573 then 4094 else 0) else (bif Nat.beq key 574 then 1022 else 0)))) else (bif Nat.blt key 580 then (bif Nat.blt key 578 then (bif Nat.beq key 575 then 14 else 0) else (bif Nat.blt key 579 then (bif Nat.beq key 578 then 2147483646 else 0) else (bif Nat.beq key 579 then 2097150 else 0))) else (bif Nat.blt key 581 then (bif Nat.beq key 580 then 65534 else 0) else (bif Nat.blt key 582 then (bif Nat.beq key 581 then 8190 else 0) else (bif Nat.beq key 582 then 2046 else 0))))))) else (bif Nat.blt key 613 then (bif Nat.blt key 598 then (bif Nat.blt key 590 then (bif Nat.blt key 587 then (bif Nat.blt key 586 then (bif Nat.beq key 583 then 14 else 0) else (bif Nat.beq key 586 then 2147483646 else 0)) else (bif Nat.blt key 588 then (bif Nat.beq key 587 then 2097150 else 0) else (bif Nat.blt key 589 then (bif Nat.beq key 588 then 65534 else 0) else (bif Nat.beq key 589 then 8190 else 0)))) else (bif Nat.blt key 595 then (bif Nat.blt key 591 then (bif Nat.beq key 590 then 2046 else 0) else (bif Nat.blt key 594 then (bif Nat.beq key 591 then 14 else 0) else (bif Nat.beq key 594 then 2147483646 else 0))) else (bif Nat.blt key 596 then (bif Nat.beq key 595 then 2097150 else 0) else (bif Nat.blt key 597 then (bif Nat.beq key 596 then 65534 else 0) else (bif Nat.beq key 597 then 8190 else 0))))) else (bif Nat.blt key 605 then (bif Nat.blt key 602 then (bif Nat.blt key 599 then (bif Nat.beq key 598 then 2046 else 0) else (bif Nat.beq key 599 then 14 else 0)) else (bif Nat.blt key 603 then (bif Nat.beq key 602 then 1073741822 else 0) else (bif Nat.blt key 604 then (bif Nat.beq key 603 then 2097150 else 0) else (bif Nat.beq key 604 then 65534 else 0)))) else (bif Nat.blt key 610 then (bif Nat.blt key 606 then (bif Nat.beq key 605 then 8190 else 0) else (bif Nat.blt key 607 then (bif Nat.beq key 606 then 2046 else 0) else (bif Nat.beq key 607 then 14 else 0))) else (bif Nat.blt key 611 then (bif Nat.beq key 610 then 1073741822 else 0) else (bif Nat.blt key 612 then (bif Nat.beq key 611 then 2097150 else 0) else (bif Nat.beq key 612 then 65534 else 0)))))) else (bif Nat.blt key 628 then (bif Nat.blt key 620 then (bif Nat.blt key 615 then (bif Nat.blt key 614 then (bif Nat.beq key 613 then 8190 else 0) else (bif Nat.beq key 614 then 2046 else 0)) else (bif Nat.blt key 618 then (bif Nat.beq key 615 then 14 else 0) else (bif Nat.blt key 619 then (bif Nat.beq key 618 then 1073741822 else 0) else (bif Nat.beq key 619 then 2097150 else 0)))) else (bif Nat.blt key 623 then (bif Nat.blt key 621 then (bif Nat.beq key 620 then 65534 else 0) else (bif Nat.blt key 622 then (bif Nat.beq key 621 then 8190 else 0) else (bif Nat.beq key 622 then 2046 else 0))) else (bif Nat.blt key 626 then (bif Nat.beq key 623 then 14 else 0) else (bif Nat.blt key 627 then (bif Nat.beq key 626 then 1073741822 else 0) else (bif Nat.beq key 627 then 1048574 else 0))))) else (bif Nat.blt key 636 then (bif Nat.blt key 631 then (bif Nat.blt key 629 then (bif Nat.beq key 628 then 65534 else 0) else (bif Nat.blt key 630 then (bif Nat.beq key 629 then 8190 else 0) else (bif Nat.beq key 630 then 2046 else 0))) else (bif Nat.blt key 634 then (bif Nat.beq key 631 then 14 else 0) else (bif Nat.blt key 635 then (bif Nat.beq key 634 then 268435454 else 0) else (bif Nat.beq key 635 then 524286 else 0)))) else (bif Nat.blt key 639 then (bif Nat.blt key 637 then (bif Nat.beq key 636 then 16382 else 0) else (bif Nat.blt key 638 then (bif Nat.beq key 637 then 2046 else 0) else (bif Nat.beq key 638 then 254 else 0))) else (bif Nat.blt key 642 then (bif Nat.beq key 639 then 14 else 0) else (bif Nat.blt key 643 then (bif Nat.beq key 642 then 268435454 else 0) else (bif Nat.beq key 643 then 524286 else 0)))))))) else (bif Nat.blt key 702 then (bif Nat.blt key 674 then (bif Nat.blt key 659 then (bif Nat.blt key 651 then (bif Nat.blt key 646 then (bif Nat.blt key 645 then (bif Nat.beq key 644 then 16382 else 0) else (bif Nat.beq key 645 then 2046 else 0)) else (bif Nat.blt key 647 then (bif Nat.beq key 646 then 1022 else 0) else (bif Nat.blt key 650 then (bif Nat.beq key 647 then 6 else 0) else (bif Nat.beq key 650 then 268435454 else 0)))) else (bif Nat.blt key 654 then (bif Nat.blt key 652 then (bif Nat.beq key 651 then 524286 else 0) else (bif Nat.blt key 653 then (bif Nat.beq key 652 then 16382 else 0) else (bif Nat.beq key 653 then 2046 else 0))) else (bif Nat.blt key 655 then (bif Nat.beq key 654 then 510 else 0) else (bif Nat.blt key 658 then (bif Nat.beq key 655 then 6 else 0) else (bif Nat.beq key 658 then 268435454 else 0))))) else (bif Nat.blt key 666 then (bif Nat.blt key 661 then (bif Nat.blt key 660 then (bif Nat.beq key 659 then 524286 else 0) else (bif Nat.beq key 660 then 16382 else 0)) else (bif Nat.blt key 662 then (bif Nat.beq key 661 then 2046 else 0) else (bif Nat.blt key 663 then (bif Nat.beq key 662 then 1022 else 0) else (bif Nat.beq key 663 then 6 else 0)))) else (bif Nat.blt key 669 then (bif Nat.blt key 667 then (bif Nat.beq key 666 then 268435454 else 0) else (bif Nat.blt key 668 then (bif Nat.beq key 667 then 262142 else 0) else (bif Nat.beq key 668 then 16382 else 0))) else (bif Nat.blt key 670 then (bif Nat.beq key 669 then 2046 else 0) else (bif Nat.blt key 671 then (bif Nat.beq key 670 then 510 else 0) else (bif Nat.beq key 671 then 6 else 0)))))) else (bif Nat.blt key 687 then (bif Nat.blt key 679 then (bif Nat.blt key 676 then (bif Nat.blt key 675 then (bif Nat.beq key 674 then 268435454 else 0) else (bif Nat.beq key 675 then 524286 else 0)) else (bif Nat.blt key 677 then (bif Nat.beq key 676 then 16382 else 0) else (bif Nat.blt key 678 then (bif Nat.beq key 677 then 2046 else 0) else (bif Nat.beq key 678 then 1022 else 0)))) else (bif Nat.blt key 684 then (bif Nat.blt key 682 then (bif Nat.beq key 679 then 6 else 0) else (bif Nat.blt key 683 then (bif Nat.beq key 682 then 268435454 else 0) else (bif Nat.beq key 683 then 524286 else 0))) else (bif Nat.blt key 685 then (bif Nat.beq key 684 then 16382 else 0) else (bif Nat.blt key 686 then (bif Nat.beq key 685 then 2046 else 0) else (bif Nat.beq key 686 then 510 else 0))))) else (bif Nat.blt key 694 then (bif Nat.blt key 691 then (bif Nat.blt key 690 then (bif Nat.beq key 687 then 6 else 0) else (bif Nat.beq key 690 then 268435454 else 0)) else (bif Nat.blt key 692 then (bif Nat.beq key 691 then 524286 else 0) else (bif Nat.blt key 693 then (bif Nat.beq key 692 then 16382 else 0) else (bif Nat.beq key 693 then 2046 else 0)))) else (bif Nat.blt key 699 then (bif Nat.blt key 695 then (bif Nat.beq key 694 then 510 else 0) else (bif Nat.blt key 698 then (bif Nat.beq key 695 then 6 else 0) else (bif Nat.beq key 698 then 67108862 else 0))) else (bif Nat.blt key 700 then (bif Nat.beq key 699 then 131070 else 0) else (bif Nat.blt key 701 then (bif Nat.beq key 700 then 8190 else 0) else (bif Nat.beq key 701 then 1022 else 0))))))) else (bif Nat.blt key 732 then (bif Nat.blt key 717 then (bif Nat.blt key 709 then (bif Nat.blt key 706 then (bif Nat.blt key 703 then (bif Nat.beq key 702 then 254 else 0) else (bif Nat.beq key 703 then 6 else 0)) else (bif Nat.blt key 707 then (bif Nat.beq key 706 then 134217726 else 0) else (bif Nat.blt key 708 then (bif Nat.beq key 707 then 131070 else 0) else (bif Nat.beq key 708 then 4094 else 0)))) else (bif Nat.blt key 714 then (bif Nat.blt key 710 then (bif Nat.beq key 709 then 1022 else 0) else (bif Nat.blt key 711 then (bif Nat.beq key 710 then 254 else 0) else (bif Nat.beq key 711 then 6 else 0))) else (bif Nat.blt key 715 then (bif Nat.beq key 714 then 134217726 else 0) else (bif Nat.blt key 716 then (bif Nat.beq key 715 then 131070 else 0) else (bif Nat.beq key 716 then 4094 else 0))))) else (bif Nat.blt key 724 then (bif Nat.blt key 719 then (bif Nat.blt key 718 then (bif Nat.beq key 717 then 1022 else 0) else (bif Nat.beq key 718 then 254 else 0)) else (bif Nat.blt key 722 then (bif Nat.beq key 719 then 6 else 0) else (bif Nat.blt key 723 then (bif Nat.beq key 722 then 134217726 else 0) else (bif Nat.beq key 723 then 131070 else 0)))) else (bif Nat.blt key 727 then (bif Nat.blt key 725 then (bif Nat.beq key 724 then 4094 else 0) else (bif Nat.blt key 726 then (bif Nat.beq key 725 then 1022 else 0) else (bif Nat.beq key 726 then 254 else 0))) else (bif Nat.blt key 730 then (bif Nat.beq key 727 then 6 else 0) else (bif Nat.blt key 731 then (bif Nat.beq key 730 then 67108862 else 0) else (bif Nat.beq key 731 then 131070 else 0)))))) else (bif Nat.blt key 747 then (bif Nat.blt key 739 then (bif Nat.blt key 734 then (bif Nat.blt key 733 then (bif Nat.beq key 732 then 4094 else 0) else (bif Nat.beq key 733 then 510 else 0)) else (bif Nat.blt key 735 then (bif Nat.beq key 734 then 254 else 0) else (bif Nat.blt key 738 then (bif Nat.beq key 735 then 6 else 0) else (bif Nat.beq key 738 then 33554430 else 0)))) else (bif Nat.blt key 742 then (bif Nat.blt key 740 then (bif Nat.beq key 739 then 65534 else 0) else (bif Nat.blt key 741 then (bif Nat.beq key 740 then 2046 else 0) else (bif Nat.beq key 741 then 510 else 0))) else (bif Nat.blt key 743 then (bif Nat.beq key 742 then 126 else 0) else (bif Nat.blt key 746 then (bif Nat.beq key 743 then 6 else 0) else (bif Nat.beq key 746 then 33554430 else 0))))) else (bif Nat.blt key 755 then (bif Nat.blt key 750 then (bif Nat.blt key 748 then (bif Nat.beq key 747 then 65534 else 0) else (bif Nat.blt key 749 then (bif Nat.beq key 748 then 2046 else 0) else (bif Nat.beq key 749 then 510 else 0))) else (bif Nat.blt key 751 then (bif Nat.beq key 750 then 126 else 0) else (bif Nat.blt key 754 then (bif Nat.beq key 751 then 6 else 0) else (bif Nat.beq key 754 then 8388606 else 0)))) else (bif Nat.blt key 758 then (bif Nat.blt key 756 then (bif Nat.beq key 755 then 16382 else 0) else (bif Nat.blt key 757 then (bif Nat.beq key 756 then 1022 else 0) else (bif Nat.beq key 757 then 126 else 0))) else (bif Nat.blt key 759 then (bif Nat.beq key 758 then 62 else 0) else (bif Nat.blt key 778 then (bif Nat.beq key 759 then 6 else 0) else (bif Nat.beq key 778 then 17179869182 else 0))))))))) else (bif Nat.blt key 898 then (bif Nat.blt key 837 then (bif Nat.blt key 807 then (bif Nat.blt key 794 then (bif Nat.blt key 786 then (bif Nat.blt key 781 then (bif Nat.blt key 780 then (bif Nat.beq key 779 then 16777214 else 0) else (bif Nat.beq key 780 then 524286 else 0)) else (bif Nat.blt key 782 then (bif Nat.beq key 781 then 32766 else 0) else (bif Nat.blt key 783 then (bif Nat.beq key 782 then 8190 else 0) else (bif Nat.beq key 783 then 30 else 0)))) else (bif Nat.blt key 789 then (bif Nat.blt key 787 then (bif Nat.beq key 786 then 17179869182 else 0) else (bif Nat.blt key 788 then (bif Nat.beq key 787 then 16777214 else 0) else (bif Nat.beq key 788 then 524286 else 0))) else (bif Nat.blt key 790 then (bif Nat.beq key 789 then 32766 else 0) else (bif Nat.blt key 791 then (bif Nat.beq key 790 then 8190 else 0) else (bif Nat.beq key 791 then 14 else 0))))) else (bif Nat.blt key 799 then (bif Nat.blt key 796 then (bif Nat.blt key 795 then (bif Nat.beq key 794 then 8589934590 else 0) else (bif Nat.beq key 795 then 16777214 else 0)) else (bif Nat.blt key 797 then (bif Nat.beq key 796 then 262142 else 0) else (bif Nat.blt key 798 then (bif Nat.beq key 797 then 32766 else 0) else (bif Nat.beq key 798 then 8190 else 0)))) else (bif Nat.blt key 804 then (bif Nat.blt key 802 then (bif Nat.beq key 799 then 14 else 0) else (bif Nat.blt key 803 then (bif Nat.beq key 802 then 17179869182 else 0) else (bif Nat.beq key 803 then 16777214 else 0))) else (bif Nat.blt key 805 then (bif Nat.beq key 804 then 524286 else 0) else (bif Nat.blt key 806 then (bif Nat.beq key 805 then 32766 else 0) else (bif Nat.beq key 806 then 8190 else 0)))))) else (bif Nat.blt key 822 then (bif Nat.blt key 814 then (bif Nat.blt key 811 then (bif Nat.blt key 810 then (bif Nat.beq key 807 then 14 else 0) else (bif Nat.beq key 810 then 17179869182 else 0)) else (bif Nat.blt key 812 then (bif Nat.beq key 811 then 16777214 else 0) else (bif Nat.blt key 813 then (bif Nat.beq key 812 then 524286 else 0) else (bif Nat.beq key 813 then 32766 else 0)))) else (bif Nat.blt key 819 then (bif Nat.blt key 815 then (bif Nat.beq key 814 then 8190 else 0) else (bif Nat.blt key 818 then (bif Nat.beq key 815 then 14 else 0) else (bif Nat.beq key 818 then 17179869182 else 0))) else (bif Nat.blt key 820 then (bif Nat.beq key 819 then 16777214 else 0) else (bif Nat.blt key 821 then (bif Nat.beq key 820 then 524286 else 0) else (bif Nat.beq key 821 then 32766 else 0))))) else (bif Nat.blt key 829 then (bif Nat.blt key 826 then (bif Nat.blt key 823 then (bif Nat.beq key 822 then 8190 else 0) else (bif Nat.beq key 823 then 14 else 0)) else (bif Nat.blt key 827 then (bif Nat.beq key 826 then 2147483646 else 0) else (bif Nat.blt key 828 then (bif Nat.beq key 827 then 4194302 else 0) else (bif Nat.beq key 828 then 131070 else 0)))) else (bif Nat.blt key 834 then (bif Nat.blt key 830 then (bif Nat.beq key 829 then 16382 else 0) else (bif Nat.blt key 831 then (bif Nat.beq key 830 then 4094 else 0) else (bif Nat.beq key 831 then 14 else 0))) else (bif Nat.blt key 835 then (bif Nat.beq key 834 then 17179869182 else 0) else (bif Nat.blt key 836 then (bif Nat.beq key 835 then 16777214 else 0) else (bif Nat.beq key 836 then 524286 else 0))))))) else (bif Nat.blt key 867 then (bif Nat.blt key 852 then (bif Nat.blt key 844 then (bif Nat.blt key 839 then (bif Nat.blt key 838 then (bif Nat.beq key 837 then 32766 else 0) else (bif Nat.beq key 838 then 8190 else 0)) else (bif Nat.blt key 842 then (bif Nat.beq key 839 then 14 else 0) else (bif Nat.blt key 843 then (bif Nat.beq key 842 then 17179869182 else 0) else (bif Nat.beq key 843 then 16777214 else 0)))) else (bif Nat.blt key 847 then (bif Nat.blt key 845 then (bif Nat.beq key 844 then 524286 else 0) else (bif Nat.blt key 846 then (bif Nat.beq key 845 then 32766 else 0) else (bif Nat.beq key 846 then 8190 else 0))) else (bif Nat.blt key 850 then (bif Nat.beq key 847 then 14 else 0) else (bif Nat.blt key 851 then (bif Nat.beq key 850 then 17179869182 else 0) else (bif Nat.beq key 851 then 16777214 else 0))))) else (bif Nat.blt key 859 then (bif Nat.blt key 854 then (bif Nat.blt key 853 then (bif Nat.beq key 852 then 524286 else 0) else (bif Nat.beq key 853 then 32766 else 0)) else (bif Nat.blt key 855 then (bif Nat.beq key 854 then 8190 else 0) else (bif Nat.blt key 858 then (bif Nat.beq key 855 then 14 else 0) else (bif Nat.beq key 858 then 8589934590 else 0)))) else (bif Nat.blt key 862 then (bif Nat.blt key 860 then (bif Nat.beq key 859 then 16777214 else 0) else (bif Nat.blt key 861 then (bif Nat.beq key 860 then 262142 else 0) else (bif Nat.beq key 861 then 32766 else 0))) else (bif Nat.blt key 863 then (bif Nat.beq key 862 then 8190 else 0) else (bif Nat.blt key 866 then (bif Nat.beq key 863 then 14 else 0) else (bif Nat.beq key 866 then 17179869182 else 0)))))) else (bif Nat.blt key 882 then (bif Nat.blt key 874 then (bif Nat.blt key 869 then (bif Nat.blt key 868 then (bif Nat.beq key 867 then 16777214 else 0) else (bif Nat.beq key 868 then 524286 else 0)) else (bif Nat.blt key 870 then (bif Nat.beq key 869 then 32766 else 0) else (bif Nat.blt key 871 then (bif Nat.beq key 870 then 8190 else 0) else (bif Nat.beq key 871 then 14 else 0)))) else (bif Nat.blt key 877 then (bif Nat.blt key 875 then (bif Nat.beq key 874 then 17179869182 else 0) else (bif Nat.blt key 876 then (bif Nat.beq key 875 then 16777214 else 0) else (bif Nat.beq key 876 then 262142 else 0))) else (bif Nat.blt key 878 then (bif Nat.beq key 877 then 32766 else 0) else (bif Nat.blt key 879 then (bif Nat.beq key 878 then 8190 else 0) else (bif Nat.beq key 879 then 14 else 0))))) else (bif Nat.blt key 890 then (bif Nat.blt key 885 then (bif Nat.blt key 883 then (bif Nat.beq key 882 then 8589934590 else 0) else (bif Nat.blt key 884 then (bif Nat.beq key 883 then 8388606 else 0) else (bif Nat.beq key 884 then 262142 else 0))) else (bif Nat.blt key 886 then (bif Nat.beq key 885 then 32766 else 0) else (bif Nat.blt key 887 then (bif Nat.beq key 886 then 4094 else 0) else (bif Nat.beq key 887 then 14 else 0)))) else (bif Nat.blt key 893 then (bif Nat.blt key 891 then (bif Nat.beq key 890 then 1073741822 else 0) else (bif Nat.blt key 892 then (bif Nat.beq key 891 then 2097150 else 0) else (bif Nat.beq key 892 then 65534 else 0))) else (bif Nat.blt key 894 then (bif Nat.beq key 893 then 4094 else 0) else (bif Nat.blt key 895 then (bif Nat.beq key 894 then 1022 else 0) else (bif Nat.beq key 895 then 14 else 0)))))))) else (bif Nat.blt key 957 then (bif Nat.blt key 926 then (bif Nat.blt key 911 then (bif Nat.blt key 903 then (bif Nat.blt key 900 then (bif Nat.blt key 899 then (bif Nat.beq key 898 then 17179869182 else 0) else (bif Nat.beq key 899 then 16777214 else 0)) else (bif Nat.blt key 901 then (bif Nat.beq key 900 then 524286 else 0) else (bif Nat.blt key 902 then (bif Nat.beq key 901 then 32766 else 0) else (bif Nat.beq key 902 then 8190 else 0)))) else (bif Nat.blt key 908 then (bif Nat.blt key 906 then (bif Nat.beq key 903 then 6 else 0) else (bif Nat.blt key 907 then (bif Nat.beq key 906 then 17179869182 else 0) else (bif Nat.beq key 907 then 16777214 else 0))) else (bif Nat.blt key 909 then (bif Nat.beq key 908 then 524286 else 0) else (bif Nat.blt key 910 then (bif Nat.beq key 909 then 32766 else 0) else (bif Nat.beq key 910 then 8190 else 0))))) else (bif Nat.blt key 918 then (bif Nat.blt key 915 then (bif Nat.blt key 914 then (bif Nat.beq key 911 then 6 else 0) else (bif Nat.beq key 914 then 17179869182 else 0)) else (bif Nat.blt key 916 then (bif Nat.beq key 915 then 16777214 else 0) else (bif Nat.blt key 917 then (bif Nat.beq key 916 then 524286 else 0) else (bif Nat.beq key 917 then 32766 else 0)))) else (bif Nat.blt key 923 then (bif Nat.blt key 919 then (bif Nat.beq key 918 then 8190 else 0) else (bif Nat.blt key 922 then (bif Nat.beq key 919 then 6 else 0) else (bif Nat.beq key 922 then 8589934590 else 0))) else (bif Nat.blt key 924 then (bif Nat.beq key 923 then 16777214 else 0) else (bif Nat.blt key 925 then (bif Nat.beq key 924 then 262142 else 0) else (bif Nat.beq key 925 then 32766 else 0)))))) else (bif Nat.blt key 941 then (bif Nat.blt key 933 then (bif Nat.blt key 930 then (bif Nat.blt key 927 then (bif Nat.beq key 926 then 8190 else 0) else (bif Nat.beq key 927 then 6 else 0)) else (bif Nat.blt key 931 then (bif Nat.beq key 930 then 17179869182 else 0) else (bif Nat.blt key 932 then (bif Nat.beq key 931 then 16777214 else 0) else (bif Nat.beq key 932 then 524286 else 0)))) else (bif Nat.blt key 938 then (bif Nat.blt key 934 then (bif Nat.beq key 933 then 32766 else 0) else (bif Nat.blt key 935 then (bif Nat.beq key 934 then 8190 else 0) else (bif Nat.beq key 935 then 6 else 0))) else (bif Nat.blt key 939 then (bif Nat.beq key 938 then 17179869182 else 0) else (bif Nat.blt key 940 then (bif Nat.beq key 939 then 16777214 else 0) else (bif Nat.beq key 940 then 262142 else 0))))) else (bif Nat.blt key 949 then (bif Nat.blt key 946 then (bif Nat.blt key 942 then (bif Nat.beq key 941 then 32766 else 0) else (bif Nat.blt key 943 then (bif Nat.beq key 942 then 8190 else 0) else (bif Nat.beq key 943 then 6 else 0))) else (bif Nat.blt key 947 then (bif Nat.beq key 946 then 17179869182 else 0) else (bif Nat.blt key 948 then (bif Nat.beq key 947 then 16777214 else 0) else (bif Nat.beq key 948 then 262142 else 0)))) else (bif Nat.blt key 954 then (bif Nat.blt key 950 then (bif Nat.beq key 949 then 32766 else 0) else (bif Nat.blt key 951 then (bif Nat.beq key 950 then 8190 else 0) else (bif Nat.beq key 951 then 6 else 0))) else (bif Nat.blt key 955 then (bif Nat.beq key 954 then 2147483646 else 0) else (bif Nat.blt key 956 then (bif Nat.beq key 955 then 4194302 else 0) else (bif Nat.beq key 956 then 131070 else 0))))))) else (bif Nat.blt key 987 then (bif Nat.blt key 972 then (bif Nat.blt key 964 then (bif Nat.blt key 959 then (bif Nat.blt key 958 then (bif Nat.beq key 957 then 16382 else 0) else (bif Nat.beq key 958 then 2046 else 0)) else (bif Nat.blt key 962 then (bif Nat.beq key 959 then 6 else 0) else (bif Nat.blt key 963 then (bif Nat.beq key 962 then 8589934590 else 0) else (bif Nat.beq key 963 then 16777214 else 0)))) else (bif Nat.blt key 967 then (bif Nat.blt key 965 then (bif Nat.beq key 964 then 262142 else 0) else (bif Nat.blt key 966 then (bif Nat.beq key 965 then 32766 else 0) else (bif Nat.beq key 966 then 8190 else 0))) else (bif Nat.blt key 970 then (bif Nat.beq key 967 then 6 else 0) else (bif Nat.blt key 971 then (bif Nat.beq key 970 then 8589934590 else 0) else (bif Nat.beq key 971 then 8388606 else 0))))) else (bif Nat.blt key 979 then (bif Nat.blt key 974 then (bif Nat.blt key 973 then (bif Nat.beq key 972 then 262142 else 0) else (bif Nat.beq key 973 then 32766 else 0)) else (bif Nat.blt key 975 then (bif Nat.beq key 974 then 4094 else 0) else (bif Nat.blt key 978 then (bif Nat.beq key 975 then 6 else 0) else (bif Nat.beq key 978 then 8589934590 else 0)))) else (bif Nat.blt key 982 then (bif Nat.blt key 980 then (bif Nat.beq key 979 then 16777214 else 0) else (bif Nat.blt key 981 then (bif Nat.beq key 980 then 262142 else 0) else (bif Nat.beq key 981 then 32766 else 0))) else (bif Nat.blt key 983 then (bif Nat.beq key 982 then 8190 else 0) else (bif Nat.blt key 986 then (bif Nat.beq key 983 then 6 else 0) else (bif Nat.beq key 986 then 8589934590 else 0)))))) else (bif Nat.blt key 1002 then (bif Nat.blt key 994 then (bif Nat.blt key 989 then (bif Nat.blt key 988 then (bif Nat.beq key 987 then 8388606 else 0) else (bif Nat.beq key 988 then 262142 else 0)) else (bif Nat.blt key 990 then (bif Nat.beq key 989 then 32766 else 0) else (bif Nat.blt key 991 then (bif Nat.beq key 990 then 4094 else 0) else (bif Nat.beq key 991 then 6 else 0)))) else (bif Nat.blt key 997 then (bif Nat.blt key 995 then (bif Nat.beq key 994 then 4294967294 else 0) else (bif Nat.blt key 996 then (bif Nat.beq key 995 then 8388606 else 0) else (bif Nat.beq key 996 then 262142 else 0))) else (bif Nat.blt key 998 then (bif Nat.beq key 997 then 16382 else 0) else (bif Nat.blt key 999 then (bif Nat.beq key 998 then 4094 else 0) else (bif Nat.beq key 999 then 6 else 0))))) else (bif Nat.blt key 1010 then (bif Nat.blt key 1005 then (bif Nat.blt key 1003 then (bif Nat.beq key 1002 then 4294967294 else 0) else (bif Nat.blt key 1004 then (bif Nat.beq key 1003 then 8388606 else 0) else (bif Nat.beq key 1004 then 131070 else 0))) else (bif Nat.blt key 1006 then (bif Nat.beq key 1005 then 16382 else 0) else (bif Nat.blt key 1007 then (bif Nat.beq key 1006 then 4094 else 0) else (bif Nat.beq key 1007 then 6 else 0)))) else (bif Nat.blt key 1013 then (bif Nat.blt key 1011 then (bif Nat.beq key 1010 then 536870910 else 0) else (bif Nat.blt key 1012 then (bif Nat.beq key 1011 then 1048574 else 0) else (bif Nat.beq key 1012 then 32766 else 0))) else (bif Nat.blt key 1014 then (bif Nat.beq key 1013 then 4094 else 0) else (bif Nat.blt key 1015 then (bif Nat.beq key 1014 then 1022 else 0) else (bif Nat.beq key 1015 then 6 else 0)))))))))))

/-- `checkOneAS` that runs exactly one simulation when the hint is right: the cheap `hpE`
disjunct where `hintE29` says it succeeds, otherwise `checkOneASFast` (`hpNL` first). On a
wrong hint it falls back to the unchanged `checkOneAS`, so soundness never depends on the table. -/
def checkOneASH (smask pm a s : ℕ) : Bool :=
  let hp := helperPairStages (31 ^^^ smask) pm
  bif Nat.testBit (hintE29 (Nat.add (Nat.mul (Nat.add (Nat.mul pm 32) smask) 8) a)) s then
    (Nat.ble 2 hp.length && earlyHalfFastOkF2 hp a s (boxE smask pm)) || checkOneASF2 smask pm a s
  else checkOneASFast smask pm a s

theorem checkOneAS_of_hint {smask pm a s : ℕ} (h : checkOneASH smask pm a s = true) :
    checkOneAS smask pm a s = true := by
  unfold checkOneASH at h
  simp only [earlyHalfFastOkF2_eq, checkOneASF2_eq] at h
  cases hb : Nat.testBit (hintE29 (Nat.add (Nat.mul (Nat.add (Nat.mul pm 32) smask) 8) a)) s
  · rw [hb] at h; exact checkOneAS_of_fast h
  · rw [hb] at h
    simp only [Bool.cond_true, Bool.or_eq_true] at h
    rcases h with he | hc
    · rcases hbL : boxNLo smask pm with ⟨effL, eL, vL⟩
      rcases hbH : boxNHi smask pm with ⟨effH, eH, vH⟩
      unfold checkOneAS
      simp only [hbL, hbH, Bool.or_eq_true]
      exact Or.inl (Or.inl (Or.inl he))
    · exact hc

private def checkRangeS (smask pm a : ℕ) : ℕ → Bool
  | 0 => true
  | s + 1 => checkOneASH smask pm a (s + 1) && checkRangeS smask pm a s

private def checkOneBox (smask pm : ℕ) : Bool :=
  if smask == 31 && pm != 0 then true
  else [2, 3, 4, 5, 6, 7].all (fun a => checkRangeS smask pm a (smaxMask smask a))

private def checkBoxesForPM (pm : ℕ) : Bool :=
  (List.range 31).all (fun i => checkOneBox (i + 1) pm)

private theorem boxes_pm0_ok : checkBoxesForPM 0 = true := by decide +kernel
private theorem boxes_pm1_ok : checkBoxesForPM 1 = true := by decide +kernel
private theorem boxes_pm2_ok : checkBoxesForPM 2 = true := by decide +kernel
private theorem boxes_pm3_ok : checkBoxesForPM 3 = true := by decide +kernel

private theorem checkOneAS_of_boxes {smask pm a s : ℕ}
    (hsm1 : 1 ≤ smask) (hsm31 : smask ≤ 31) (hpm : pm ≤ 3)
    (h31 : smask = 31 → pm = 0)
    (ha2 : 2 ≤ a) (ha7 : a ≤ 7) (hs1 : 1 ≤ s) (hs : s ≤ smaxMask smask a) :
    checkOneAS smask pm a s = true := by
  have hpm_ok : checkBoxesForPM pm = true := by
    interval_cases pm
    · exact boxes_pm0_ok
    · exact boxes_pm1_ok
    · exact boxes_pm2_ok
    · exact boxes_pm3_ok
  have hmem_i : smask - 1 ∈ List.range 31 := List.mem_range.mpr (by omega)
  have hbox : checkOneBox smask pm = true := by
    have h1 := List.all_eq_true.mp hpm_ok (smask - 1) hmem_i
    rwa [show smask - 1 + 1 = smask by omega] at h1
  unfold checkOneBox at hbox
  have hcond : (smask == 31 && pm != 0) = false := by
    by_cases h31' : smask = 31
    · have hpm0 := h31 h31'; simp [hpm0]
    · simp [h31']
  rw [hcond] at hbox
  simp only [Bool.false_eq_true, ↓reduceIte] at hbox
  have hmem_a : a ∈ [2, 3, 4, 5, 6, 7] := by interval_cases a <;> decide
  have hrng : checkRangeS smask pm a (smaxMask smask a) = true :=
    List.all_eq_true.mp hbox a hmem_a
  have go : ∀ n, checkRangeS smask pm a n = true → ∀ t, 1 ≤ t → t ≤ n → checkOneAS smask pm a t = true := by
    intro n
    induction n with
    | zero => intro _ t ht1 ht0; omega
    | succ k ih =>
      intro h t ht1 htk
      simp only [checkRangeS, Bool.and_eq_true] at h
      by_cases heq : t = k + 1
      · subst heq; exact checkOneAS_of_hint h.1
      · exact ih h.2 t ht1 (by omega)
  exact go (smaxMask smask a) hrng s hs1 hs

/-! ### 2. Computable RGS Partitions & 3-Profile Budget Closure -/

def pop5 (m : ℕ) : ℕ :=
  (m &&& 1) + ((m >>> 1) &&& 1) + ((m >>> 2) &&& 1) + ((m >>> 3) &&& 1) + ((m >>> 4) &&& 1)

def isRGS (r0 r1 r2 r3 r4 : Fin 6) : Bool :=
  Nat.ble r0.val 1 &&
  Nat.ble r1.val (r0.val + 1) &&
  Nat.ble r2.val (max r0.val r1.val + 1) &&
  Nat.ble r3.val (max (max r0.val r1.val) r2.val + 1) &&
  Nat.ble r4.val (max (max (max r0.val r1.val) r2.val) r3.val + 1)

def max5 (r0 r1 r2 r3 r4 : Fin 6) : ℕ :=
  max r0.val (max r1.val (max r2.val (max r3.val r4.val)))

def smaskOf (r : Fin 5 → Fin 6) (c : ℕ) : ℕ :=
  (if (r 0).val == c then 1 else 0) +
  (if (r 1).val == c then 2 else 0) +
  (if (r 2).val == c then 4 else 0) +
  (if (r 3).val == c then 8 else 0) +
  (if (r 4).val == c then 16 else 0)

def nonaffMask (r : Fin 5 → Fin 6) : ℕ :=
  (if (r 0).val != 0 then 1 else 0) +
  (if (r 1).val != 0 then 2 else 0) +
  (if (r 2).val != 0 then 4 else 0) +
  (if (r 3).val != 0 then 8 else 0) +
  (if (r 4).val != 0 then 16 else 0)

def partOfRGS (r : Fin 5 → Fin 6) : List ℕ :=
  (List.range (max5 (r 0) (r 1) (r 2) (r 3) (r 4))).map (fun i => smaskOf r (i + 1))

def profParams (naMask : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  if naMask == 31 then (p2_tAll.prefixCap, p2_tAll.degCap, p2_tAll.widCap, 0, 0)
  else if (naMask &&& 28) == 28 then (p1_t234.prefixCap, p1_t234.degCap, p1_t234.widCap, 0, 0)
  else (p0_raw.prefixCap, p0_raw.degCap, p0_raw.widCap, deltaOC, deltaSC)

def checkCombos (pc dc wc dOC dSC iW iD : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → ℕ → Bool
  | [], accF, accE, accV =>
      fitsAnyBook (pc + accF + dOC * accE + dSC * accV) (dc + accE) (wc + accV)
  | (sm, idx) :: rest, accF, accE, accV =>
      let pm := (if idx == iW then 0 else 1) + (if idx == iD then 0 else 2)
      let okE := checkCombos pc dc wc dOC dSC iW iD rest (accF + boxE sm pm) accE accV
      let (fL, eL, vL) := boxNLo sm pm
      let okL := if fL == 0 then true else
        checkCombos pc dc wc dOC dSC iW iD rest (accF + fL) (accE + eL) (accV + vL)
      let (fH, eH, vH) := boxNHi sm pm
      let okH := if fH == 0 then true else
        checkCombos pc dc wc dOC dSC iW iD rest (accF + fH) (accE + eH) (accV + vH)
      okE && okL && okH

private def checkRGSOne (r : Fin 5 → Fin 6) : Bool :=
  if !isRGS (r 0) (r 1) (r 2) (r 3) (r 4) then true
  else
    let m := max5 (r 0) (r 1) (r 2) (r 3) (r 4)
    let part := partOfRGS r
    let naMask := nonaffMask r
    let naff := 5 - part.foldl (fun acc sm => acc + pop5 sm) 0
    let (pc, dc, wc, dOC, dSC) := profParams naMask
    if m == 0 then
      checkCombos pc dc wc dOC dSC 0 0 [] (5 * affineFee) 0 0
    else if m == 1 then
      checkCombos pc dc wc dOC dSC 0 0 [(smaskOf r 1, 0)] (naff * affineFee) 0 0
    else
      (List.range m).all (fun iW =>
        (List.range m).all (fun iD =>
          checkCombos pc dc wc dOC dSC iW iD (part.zipIdx) (naff * affineFee) 0 0))

private def allRGSCheck : Bool :=
  (List.finRange 6).all fun r0 =>
  (List.finRange 6).all fun r1 =>
  (List.finRange 6).all fun r2 =>
  (List.finRange 6).all fun r3 =>
  (List.finRange 6).all fun r4 =>
    checkRGSOne ![r0, r1, r2, r3, r4]

private theorem allRGS_ok : allRGSCheck = true := by decide +kernel

private theorem checkRGSOne_true (r : Fin 5 → Fin 6) : checkRGSOne r = true := by
  have h := allRGS_ok
  unfold allRGSCheck at h
  have h0 := List.all_eq_true.mp h (r 0) (List.mem_finRange _)
  have h1 := List.all_eq_true.mp h0 (r 1) (List.mem_finRange _)
  have h2 := List.all_eq_true.mp h1 (r 2) (List.mem_finRange _)
  have h3 := List.all_eq_true.mp h2 (r 3) (List.mem_finRange _)
  have h4 := List.all_eq_true.mp h3 (r 4) (List.mem_finRange _)
  have heq : ![r 0, r 1, r 2, r 3, r 4] = r := by
    funext k; fin_cases k <;> rfl
  rwa [heq] at h4

/-! ### 3. 5-Helper Classification, Box Piece & `checkCombos` Soundness -/

private def zeroSet {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ) (G : Jet) : Finset K :=
  Γ.filter (fun γ => jetAt G (M.label γ) (F.scalar γ) = 0)

private theorem zeroSet_one_empty {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ) :
    zeroSet F 1 = ∅ := by
  ext γ; simp only [zeroSet, mem_filter, notMem_empty, iff_false, not_and]
  intro _; rw [← eval_toJet, map_one, map_one]; exact one_ne_zero

private theorem zeroSet_eq_of_associated {u del} {M : Model u del} {Γ : Finset K}
    (F : Family M Γ) {G₁ G₂ : Jet} (hass : Associated G₁ G₂) :
    zeroSet F G₁ = zeroSet F G₂ := by
  obtain ⟨u, hu⟩ := hass
  ext γ
  simp only [zeroSet, mem_filter, and_congr_right_iff]
  intro _
  rw [← hu, ← eval_toJet, ← eval_toJet, map_mul, map_mul]
  have hu_ne : (K1_14_2.jetMarkHom (M.label γ) (F.scalar γ)) (toJet (u : Jet)) ≠ 0 := by
    intro hz
    have h1 := congrArg (fun x => (K1_14_2.jetMarkHom (M.label γ) (F.scalar γ)) (toJet x)) u.mul_inv
    rw [map_mul, map_mul, map_one, map_one, hz, zero_mul] at h1
    exact zero_ne_one h1
  exact (mul_eq_zero_iff_right hu_ne).symm

/-- A box-bounded `NormalPiece` for `T`: fits EITHER `boxE`, `boxNLo`, or `boxNHi` at `(sm, pm)`. -/
private def BoxPiece {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D) (T : Finset K) (sm pm : ℕ) : Prop :=
  (∃ f e v, f + baseOC * e + baseSC * v ≤ boxE sm pm ∧ e = 0 ∧ v = 0 ∧ Nonempty (NormalPiece F Crt T f e v)) ∨
  ((boxNLo sm pm).1 ≠ 0 ∧ ∃ f e v,
    f + baseOC * e + baseSC * v ≤ (boxNLo sm pm).1 ∧ e ≤ (boxNLo sm pm).2.1 ∧ v ≤ (boxNLo sm pm).2.2 ∧
    Nonempty (NormalPiece F Crt T f e v)) ∨
  ((boxNHi sm pm).1 ≠ 0 ∧ ∃ f e v,
    f + baseOC * e + baseSC * v ≤ (boxNHi sm pm).1 ∧ e ≤ (boxNHi sm pm).2.1 ∧ v ≤ (boxNHi sm pm).2.2 ∧
    Nonempty (NormalPiece F Crt T f e v))

private theorem checkCombos_sound {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (pc dc wc dOC dSC iW iD : ℕ)
    (l : List (ℕ × ℕ)) (setOf : ℕ × ℕ → Finset K)
    (hbp : ∀ p ∈ l, BoxPiece F Crt (setOf p) p.1 ((if p.2 == iW then 0 else 1) + (if p.2 == iD then 0 else 2))) :
    ∀ {T₀ : Finset K} {f₀ e₀ v₀ accF accE accV : ℕ},
      f₀ + baseOC * e₀ + baseSC * v₀ ≤ accF → e₀ ≤ accE → v₀ ≤ accV →
      Nonempty (NormalPiece F Crt T₀ f₀ e₀ v₀) →
      checkCombos pc dc wc dOC dSC iW iD l accF accE accV = true →
      ∃ f e v,
        fitsAnyBook (pc + f + (baseOC + dOC) * e + (baseSC + dSC) * v) (dc + e) (wc + v) = true ∧
        Nonempty (NormalPiece F Crt (T₀ ∪ l.foldl (fun acc p => acc ∪ setOf p) ∅) f e v) := by
  induction l with
  | nil =>
    intro T₀ f₀ e₀ v₀ accF accE accV hf₀ he₀ hv₀ ⟨P₀⟩ hchk
    simp only [List.foldl_nil, Finset.union_empty]
    unfold checkCombos at hchk
    refine ⟨f₀, e₀, v₀, ?_, ⟨P₀⟩⟩
    have hmulE : (baseOC + dOC) * e₀ = baseOC * e₀ + dOC * e₀ := Nat.add_mul ..
    have hmulV : (baseSC + dSC) * v₀ = baseSC * v₀ + dSC * v₀ := Nat.add_mul ..
    have hde : dOC * e₀ ≤ dOC * accE := Nat.mul_le_mul_left _ he₀
    have hdv : dSC * v₀ ≤ dSC * accV := Nat.mul_le_mul_left _ hv₀
    exact fitsAnyBook_mono (by omega) (by omega) (by omega) hchk
  | cons p rest ih =>
    intro T₀ f₀ e₀ v₀ accF accE accV hf₀ he₀ hv₀ ⟨P₀⟩ hchk
    obtain ⟨sm, idx⟩ := p
    unfold checkCombos at hchk
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨hE, hL⟩, hH⟩ := hchk
    have hp := hbp (sm, idx) (List.mem_cons_self ..)
    dsimp only at hp
    have hrest : ∀ q ∈ rest, BoxPiece F Crt (setOf q) q.1
        ((if q.2 == iW then 0 else 1) + (if q.2 == iD then 0 else 2)) :=
      fun q hq => hbp q (List.mem_cons_of_mem _ hq)
    have hfold_shift : ∀ (l' : List (ℕ × ℕ)) (A B : Finset K),
        A ∪ l'.foldl (fun acc q => acc ∪ setOf q) B = (A ∪ B) ∪ l'.foldl (fun acc q => acc ∪ setOf q) ∅ := by
      intro l'
      induction l' with
      | nil => intro A B; simp
      | cons q qs ih' =>
        intro A B
        simp only [List.foldl_cons, Finset.empty_union]
        rw [ih' A (B ∪ setOf q), ih' (A ∪ B) (setOf q)]
        simp only [Finset.union_assoc]
    have hfold_eq : T₀ ∪ ((sm, idx) :: rest).foldl (fun acc q => acc ∪ setOf q) ∅ =
        (T₀ ∪ setOf (sm, idx)) ∪ rest.foldl (fun acc q => acc ∪ setOf q) ∅ := by
      simp only [List.foldl_cons, Finset.empty_union]
      exact hfold_shift rest T₀ (setOf (sm, idx))
    rw [hfold_eq]
    rcases hp with ⟨f₁, e₁, v₁, hf₁, he₁, hv₁, ⟨P₁⟩⟩ | ⟨hneL, f₁, e₁, v₁, hf₁, he₁, hv₁, ⟨P₁⟩⟩ | ⟨hneH, f₁, e₁, v₁, hf₁, he₁, hv₁, ⟨P₁⟩⟩
    · subst he₁; subst hv₁
      exact ih hrest (by simp only [Nat.add_zero]; omega) (by omega) (by omega) ⟨P₀.union P₁⟩ hE
    · have hbeq : ((boxNLo sm ((if idx == iW then 0 else 1) + (if idx == iD then 0 else 2))).1 == 0) = false := by
        cases h : ((boxNLo sm ((if idx == iW then 0 else 1) + (if idx == iD then 0 else 2))).1 == 0)
        · rfl
        · exfalso; exact hneL (Nat.eq_of_beq_eq_true h)
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hL
      have hadd : (f₀ + f₁) + baseOC * (e₀ + e₁) + baseSC * (v₀ + v₁) ≤
          accF + (boxNLo sm ((if idx == iW then 0 else 1) + (if idx == iD then 0 else 2))).1 := by
        rw [Nat.mul_add, Nat.mul_add]; omega
      exact ih hrest hadd (Nat.add_le_add he₀ he₁) (Nat.add_le_add hv₀ hv₁) ⟨P₀.union P₁⟩ hL
    · have hbeq : ((boxNHi sm ((if idx == iW then 0 else 1) + (if idx == iD then 0 else 2))).1 == 0) = false := by
        cases h : ((boxNHi sm ((if idx == iW then 0 else 1) + (if idx == iD then 0 else 2))).1 == 0)
        · rfl
        · exfalso; exact hneH (Nat.eq_of_beq_eq_true h)
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hH
      have hadd : (f₀ + f₁) + baseOC * (e₀ + e₁) + baseSC * (v₀ + v₁) ≤
          accF + (boxNHi sm ((if idx == iW then 0 else 1) + (if idx == iD then 0 else 2))).1 := by
        rw [Nat.mul_add, Nat.mul_add]; omega
      exact ih hrest hadd (Nat.add_le_add he₀ he₁) (Nat.add_le_add hv₀ hv₁) ⟨P₀.union P₁⟩ hH

private inductive HelperKind {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) (k : Fin 5) where
  | unit (hno : ∀ Q : Jet, ¬ Common (evaluated Crt word (helperBank k).shape (helperCutoff k h)) Q)
  | aff (G : Jet) (com : Common (evaluated Crt word (helperBank k).shape (helperCutoff k h)) G)
      (prime : Prime G) (slope : G.natDegree = 1) (jd1 : jetDegree G = 1) (sd56 : seedDegree G ≤ 56)
  | nonaff (G : Jet) (phys : HelperPhysicalModel.Model Crt G)
      (com : Common (evaluated Crt word (helperBank k).shape (helperCutoff k h)) G)
      (prime : Prime G) (slope : G.natDegree = 1)
      (jd2 : 2 ≤ jetDegree G) (jd7 : jetDegree G ≤ 7)
      (sd1 : 1 ≤ seedDegree G) (sd56 : seedDegree G ≤ 56)
      (sdLt : seedDegree G < forbidCutoff k (jetDegree G))
      (wtConst : jetDegree G * 128491 - 1 ≤
        RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)

private def HelperKind.ex {h : ℕ} {D : PoleData h} {Crt : CRTLift D} {word : K1.I → L} {k : Fin 5} :
    HelperKind Crt word k → Jet
  | .unit _ => 1
  | .aff G .. => G
  | .nonaff G .. => G

private def HelperKind.isNonaff {h : ℕ} {D : PoleData h} {Crt : CRTLift D} {word : K1.I → L} {k : Fin 5} :
    HelperKind Crt word k → Prop
  | .nonaff .. => True
  | _ => False

private def classifyHelper {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580) {D : PoleData h}
    (Crt : CRTLift D) (word : K1.I → L) (k : Fin 5) : HelperKind Crt word k :=
  if hex : ∃ G : Jet, Common (evaluated Crt word (helperBank k).shape (helperCutoff k h)) G then
    let G := Classical.choose hex
    let com := Classical.choose_spec hex
    have hiAll : h ≤ 33911 := hi.trans (by decide)
    have hcaps := helper_common_caps k Crt word lo hiAll com.1 com.2.2.1 com.2.1 com.2.2.2
    have hprime : Prime G := Prefix6969MiddleTransfer.prime_of_irred com.1
    if hjd1 : jetDegree G = 1 then
      .aff G com hprime hcaps.1 hjd1 hcaps.2.2.2.2
    else
      have h1 : 1 ≤ jetDegree G := hcaps.2.1
      let phys : HelperPhysicalModel.Model Crt G :=
        Classical.choice (HelperPhysicalModel.exists_model Crt com.1 com.2.1)
      have hwt : jetDegree G * 128491 - 1 ≤
          RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw := by
        have h1' := HelperWeightCap.weight_lower phys com.1.ne_zero (131071 - h) (by omega)
        rw [hcaps.1] at h1'
        have h2 : 128491 * jetDegree G ≤ (131071 - h) * jetDegree G := Nat.mul_le_mul_right _ (by omega)
        have h3 : jetDegree G * 128491 = 128491 * jetDegree G := Nat.mul_comm _ _
        omega
      .nonaff G phys com hprime hcaps.1 (by omega) hcaps.2.2.1 hcaps.2.2.2.1 hcaps.2.2.2.2
        (seed_lt_forbidCutoff k lo hi Crt word phys com.1 hcaps.1 com.2.2.1 (by omega) hcaps.2.2.1 com.2.2.2) hwt
  else
    .unit (fun Q hQ => hex ⟨Q, hQ⟩)

private theorem isRelPrime_of_not_associated {G₁ G₂ : Jet}
    (p1 : Prime G₁) (p2 : Prime G₂) (hna : ¬ Associated G₁ G₂) : IsRelPrime G₁ G₂ := by
  intro d hd1 hd2
  obtain ⟨q1, hq1⟩ := hd1
  rcases p1.irreducible.isUnit_or_isUnit hq1 with hu | hq
  · exact hu
  · exfalso
    have hq_inv : q1 * ((hq.unit⁻¹ : Jetˣ) : Jet) = 1 := by simp
    have hda : Associated G₁ d := ⟨hq.unit⁻¹, by rw [hq1, mul_assoc, hq_inv, mul_one]⟩
    have hdG1 : G₁ ∣ G₂ := hda.dvd.trans hd2
    obtain ⟨q2, hq2⟩ := hdG1
    rcases p2.irreducible.isUnit_or_isUnit hq2 with h1u | hq2u
    · exact p1.not_isUnit h1u
    · exact hna ⟨hq2u.unit, hq2.symm⟩

private theorem avoids_helper_of_not_associated {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) (k : Fin 5)
    (hk : HelperKind Crt word k) {G : Jet} (primeG : Prime G) (slG : G.natDegree = 1)
    (usG : UsesSeed G) (hna : ¬ Associated G hk.ex) :
    ∃ Q ∈ evaluated Crt word (helperBank k).shape (helperCutoff k h), ¬ G ∣ Q := by
  by_contra hall; push Not at hall
  have hiAll : h ≤ 33911 := hi.trans (by decide)
  cases hk with
  | unit hno => exact hno G ⟨primeG.irreducible, by omega, usG, hall⟩
  | aff H com primeH _ _ _ =>
    exact helper_not_two k Crt word lo hiAll primeG.irreducible com.1
      (isRelPrime_of_not_associated primeG primeH hna) (by omega) com.2.1 usG com.2.2.1 hall com.2.2.2
  | nonaff H _ com primeH _ _ _ _ _ _ _ =>
    exact helper_not_two k Crt word lo hiAll primeG.irreducible com.1
      (isRelPrime_of_not_associated primeG primeH hna) (by omega) com.2.1 usG com.2.2.1 hall com.2.2.2

private theorem exists_atMostOne_fail {α : Type*} (P : α → Prop)
    (hpair : ∀ x y, x ≠ y → P x ∨ P y) (l : List α) (hnd : l.Nodup) :
    ∃ bad : ℕ, ∀ i : Fin l.length, i.val ≠ bad → P (l[i.val]'i.isLt) := by
  by_cases hall : ∀ i : Fin l.length, P (l[i.val]'i.isLt)
  · exact ⟨l.length, fun i _ => hall i⟩
  · push Not at hall
    obtain ⟨i0, hi0⟩ := hall
    refine ⟨i0.val, fun i hne => ?_⟩
    have hne_val : l[i.val]'i.isLt ≠ l[i0.val]'i0.isLt := by
      intro heq
      exact hne ((List.Nodup.getElem_inj_iff hnd).mp heq)
    exact (hpair _ _ hne_val).resolve_right hi0

private theorem avoids_solo {h : ℕ} (lo : 2429 ≤ h) (hi : h ≤ 2580)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G)
    (ha2 : 2 ≤ jetDegree G) (hs1 : 1 ≤ seedDegree G)
    (hwt : jetDegree G * 128491 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (hquad : jetDegree G = 2 → lowThresh ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (h2s : jetDegree G = 2 → 30 ≤ seedDegree G) :
    ∀ st ∈ soloStages (jetDegree G) (seedDegree G),
      ∃ Q ∈ evaluated Crt word st.1.shape (HelperSource.cutoffCount st.1.shape 179662 h st.2 - 1), ¬ G ∣ Q := by
  intro st hst
  set a := jetDegree G; set s := seedDegree G
  unfold soloStages at hst
  by_cases ha2e : a = 2
  · simp only [ha2e, beq_self_eq_true, ↓reduceIte] at hst
    have hw2 : 299148 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw := hquad ha2e
    by_cases hs31 : 31 ≤ s
    · simp only [hs31, ↓reduceIte] at hst
      simp only [stages_a2_31, List.mem_cons, List.not_mem_nil, or_false] at hst
      rcases hst with rfl | rfl | rfl | rfl | rfl | rfl
      · exact avoids_a2_31_s0 lo hi Crt word phys irr sl us ha2 hw2 hs31
      · exact avoids_a2_31_s1 lo hi Crt word phys irr sl us ha2 hw2 hs31
      · exact avoids_a2_31_s2 lo hi Crt word phys irr sl us ha2 hw2 hs31
      · exact avoids_a2_31_s3 lo hi Crt word phys irr sl us ha2 hw2 hs31
      · exact avoids_a2_31_s4 lo hi Crt word phys irr sl us ha2 hw2 hs31
      · exact avoids_a2_31_s5 lo hi Crt word phys irr sl us ha2 hw2 hs31
    · simp only [hs31, ↓reduceIte] at hst
      have hs30 : 30 ≤ s := h2s ha2e
      simp only [stages_a2_30, List.mem_cons, List.not_mem_nil, or_false] at hst
      rcases hst with rfl | rfl | rfl | rfl | rfl | rfl
      · exact avoids_a2_30_s0 lo hi Crt word phys irr sl us ha2 hw2 hs30
      · exact avoids_a2_30_s1 lo hi Crt word phys irr sl us ha2 hw2 hs30
      · exact avoids_a2_30_s2 lo hi Crt word phys irr sl us ha2 hw2 hs30
      · exact avoids_a2_30_s3 lo hi Crt word phys irr sl us ha2 hw2 hs30
      · exact avoids_a2_30_s4 lo hi Crt word phys irr sl us ha2 hw2 hs30
      · exact avoids_a2_30_s5 lo hi Crt word phys irr sl us ha2 hw2 hs30
  · have ha2b : (a == 2) = false := beq_false_of_ne ha2e
    simp only [ha2b, Bool.false_eq_true, ↓reduceIte] at hst
    by_cases ha3e : a = 3
    · simp only [ha3e, beq_self_eq_true, ↓reduceIte] at hst
      have ha : 3 ≤ a := by omega
      have hw3 : 385472 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw := by omega
      by_cases hs26 : 26 ≤ s
      · simp only [hs26, ↓reduceIte] at hst
        simp only [stages_a3_26, List.mem_cons, List.not_mem_nil, or_false] at hst
        rcases hst with rfl | rfl | rfl | rfl | rfl | rfl
        · exact avoids_a3_26_s0 lo hi Crt word phys irr sl us ha hw3 hs26
        · exact avoids_a3_26_s1 lo hi Crt word phys irr sl us ha hw3 hs26
        · exact avoids_a3_26_s2 lo hi Crt word phys irr sl us ha hw3 hs26
        · exact avoids_a3_26_s3 lo hi Crt word phys irr sl us ha hw3 hs26
        · exact avoids_a3_26_s4 lo hi Crt word phys irr sl us ha hw3 hs26
        · exact avoids_a3_26_s5 lo hi Crt word phys irr sl us ha hw3 hs26
      · simp only [hs26, ↓reduceIte] at hst
        by_cases hs20 : 20 ≤ s
        · simp only [hs20, ↓reduceIte] at hst
          simp only [stages_a3_20, List.mem_cons, List.not_mem_nil, or_false] at hst
          rcases hst with rfl | rfl | rfl | rfl | rfl | rfl
          · exact avoids_a3_20_s0 lo hi Crt word phys irr sl us ha hw3 hs20
          · exact avoids_a3_20_s1 lo hi Crt word phys irr sl us ha hw3 hs20
          · exact avoids_a3_20_s2 lo hi Crt word phys irr sl us ha hw3 hs20
          · exact avoids_a3_20_s3 lo hi Crt word phys irr sl us ha hw3 hs20
          · exact avoids_a3_20_s4 lo hi Crt word phys irr sl us ha hw3 hs20
          · exact avoids_a3_20_s5 lo hi Crt word phys irr sl us ha hw3 hs20
        · simp only [hs20, ↓reduceIte] at hst
          by_cases hs18 : 18 ≤ s
          · simp only [hs18, ↓reduceIte] at hst
            simp only [stages_a3_18, List.mem_cons, List.not_mem_nil, or_false] at hst
            rcases hst with rfl | rfl | rfl | rfl | rfl | rfl
            · exact avoids_a3_18_s0 lo hi Crt word phys irr sl us ha hw3 hs18
            · exact avoids_a3_18_s1 lo hi Crt word phys irr sl us ha hw3 hs18
            · exact avoids_a3_18_s2 lo hi Crt word phys irr sl us ha hw3 hs18
            · exact avoids_a3_18_s3 lo hi Crt word phys irr sl us ha hw3 hs18
            · exact avoids_a3_18_s4 lo hi Crt word phys irr sl us ha hw3 hs18
            · exact avoids_a3_18_s5 lo hi Crt word phys irr sl us ha hw3 hs18
          · simp only [hs18, ↓reduceIte] at hst
            by_cases hs16 : 16 ≤ s
            · simp only [hs16, ↓reduceIte] at hst
              simp only [stages_a3_16, List.mem_cons, List.not_mem_nil, or_false] at hst
              rcases hst with rfl | rfl | rfl | rfl | rfl | rfl
              · exact avoids_a3_16_s0 lo hi Crt word phys irr sl us ha hw3 hs16
              · exact avoids_a3_16_s1 lo hi Crt word phys irr sl us ha hw3 hs16
              · exact avoids_a3_16_s2 lo hi Crt word phys irr sl us ha hw3 hs16
              · exact avoids_a3_16_s3 lo hi Crt word phys irr sl us ha hw3 hs16
              · exact avoids_a3_16_s4 lo hi Crt word phys irr sl us ha hw3 hs16
              · exact avoids_a3_16_s5 lo hi Crt word phys irr sl us ha hw3 hs16
            · simp only [hs16, ↓reduceIte] at hst
              by_cases hs15 : 15 ≤ s
              · simp only [hs15, ↓reduceIte] at hst
                simp only [stages_a3_15, List.mem_cons, List.not_mem_nil, or_false] at hst
                rcases hst with rfl | rfl | rfl | rfl | rfl | rfl
                · exact avoids_a3_15_s0 lo hi Crt word phys irr sl us ha hw3 hs15
                · exact avoids_a3_15_s1 lo hi Crt word phys irr sl us ha hw3 hs15
                · exact avoids_a3_15_s2 lo hi Crt word phys irr sl us ha hw3 hs15
                · exact avoids_a3_15_s3 lo hi Crt word phys irr sl us ha hw3 hs15
                · exact avoids_a3_15_s4 lo hi Crt word phys irr sl us ha hw3 hs15
                · exact avoids_a3_15_s5 lo hi Crt word phys irr sl us ha hw3 hs15
              · simp only [hs15, ↓reduceIte] at hst
                by_cases hs14 : 14 ≤ s
                · simp only [hs14, ↓reduceIte] at hst
                  simp only [stages_a3_14, List.mem_cons, List.not_mem_nil, or_false] at hst
                  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl
                  · exact avoids_a3_14_s0 lo hi Crt word phys irr sl us ha hw3 hs14
                  · exact avoids_a3_14_s1 lo hi Crt word phys irr sl us ha hw3 hs14
                  · exact avoids_a3_14_s2 lo hi Crt word phys irr sl us ha hw3 hs14
                  · exact avoids_a3_14_s3 lo hi Crt word phys irr sl us ha hw3 hs14
                  · exact avoids_a3_14_s4 lo hi Crt word phys irr sl us ha hw3 hs14
                  · exact avoids_a3_14_s5 lo hi Crt word phys irr sl us ha hw3 hs14
                · simp only [hs14, ↓reduceIte] at hst
                  by_cases hs13 : 13 ≤ s
                  · simp only [hs13, ↓reduceIte] at hst
                    simp only [stages_a3_13, List.mem_cons, List.not_mem_nil, or_false] at hst
                    rcases hst with rfl | rfl | rfl | rfl | rfl | rfl
                    · exact avoids_a3_13_s0 lo hi Crt word phys irr sl us ha hw3 hs13
                    · exact avoids_a3_13_s1 lo hi Crt word phys irr sl us ha hw3 hs13
                    · exact avoids_a3_13_s2 lo hi Crt word phys irr sl us ha hw3 hs13
                    · exact avoids_a3_13_s3 lo hi Crt word phys irr sl us ha hw3 hs13
                    · exact avoids_a3_13_s4 lo hi Crt word phys irr sl us ha hw3 hs13
                    · exact avoids_a3_13_s5 lo hi Crt word phys irr sl us ha hw3 hs13
                  · simp only [hs13, ↓reduceIte] at hst
                    by_cases hs12 : 12 ≤ s
                    · simp only [hs12, ↓reduceIte] at hst
                      simp only [stages_a3_12, List.mem_cons, List.not_mem_nil, or_false] at hst
                      rcases hst with rfl | rfl | rfl | rfl | rfl | rfl
                      · exact avoids_a3_12_s0 lo hi Crt word phys irr sl us ha hw3 hs12
                      · exact avoids_a3_12_s1 lo hi Crt word phys irr sl us ha hw3 hs12
                      · exact avoids_a3_12_s2 lo hi Crt word phys irr sl us ha hw3 hs12
                      · exact avoids_a3_12_s3 lo hi Crt word phys irr sl us ha hw3 hs12
                      · exact avoids_a3_12_s4 lo hi Crt word phys irr sl us ha hw3 hs12
                      · exact avoids_a3_12_s5 lo hi Crt word phys irr sl us ha hw3 hs12
                    · simp only [hs12, ↓reduceIte] at hst
                      by_cases hs11 : 11 ≤ s
                      · simp only [hs11, ↓reduceIte] at hst
                        simp only [stages_a3_11, List.mem_cons, List.not_mem_nil, or_false] at hst
                        rcases hst with rfl | rfl | rfl | rfl | rfl | rfl
                        · exact avoids_a3_11_s0 lo hi Crt word phys irr sl us ha hw3 hs11
                        · exact avoids_a3_11_s1 lo hi Crt word phys irr sl us ha hw3 hs11
                        · exact avoids_a3_11_s2 lo hi Crt word phys irr sl us ha hw3 hs11
                        · exact avoids_a3_11_s3 lo hi Crt word phys irr sl us ha hw3 hs11
                        · exact avoids_a3_11_s4 lo hi Crt word phys irr sl us ha hw3 hs11
                        · exact avoids_a3_11_s5 lo hi Crt word phys irr sl us ha hw3 hs11
                      · simp only [hs11, ↓reduceIte] at hst
                        by_cases hs10 : 10 ≤ s
                        · simp only [hs10, ↓reduceIte] at hst
                          simp only [stages_a3_10, List.mem_cons, List.not_mem_nil, or_false] at hst
                          rcases hst with rfl | rfl | rfl | rfl | rfl | rfl
                          · exact avoids_a3_10_s0 lo hi Crt word phys irr sl us ha hw3 hs10
                          · exact avoids_a3_10_s1 lo hi Crt word phys irr sl us ha hw3 hs10
                          · exact avoids_a3_10_s2 lo hi Crt word phys irr sl us ha hw3 hs10
                          · exact avoids_a3_10_s3 lo hi Crt word phys irr sl us ha hw3 hs10
                          · exact avoids_a3_10_s4 lo hi Crt word phys irr sl us ha hw3 hs10
                          · exact avoids_a3_10_s5 lo hi Crt word phys irr sl us ha hw3 hs10
                        · simp only [hs10, ↓reduceIte] at hst
                          by_cases hs9 : 9 ≤ s
                          · simp only [hs9, ↓reduceIte] at hst
                            simp only [stages_a3_9, List.mem_cons, List.not_mem_nil, or_false] at hst
                            rcases hst with rfl | rfl | rfl | rfl | rfl | rfl
                            · exact avoids_a3_9_s0 lo hi Crt word phys irr sl us ha hw3 hs9
                            · exact avoids_a3_9_s1 lo hi Crt word phys irr sl us ha hw3 hs9
                            · exact avoids_a3_9_s2 lo hi Crt word phys irr sl us ha hw3 hs9
                            · exact avoids_a3_9_s3 lo hi Crt word phys irr sl us ha hw3 hs9
                            · exact avoids_a3_9_s4 lo hi Crt word phys irr sl us ha hw3 hs9
                            · exact avoids_a3_9_s5 lo hi Crt word phys irr sl us ha hw3 hs9
                          · simp only [hs9, ↓reduceIte] at hst
                            by_cases hs7 : 7 ≤ s
                            · simp only [hs7, ↓reduceIte] at hst
                              simp only [stages_a3_7, List.mem_cons, List.not_mem_nil, or_false] at hst
                              rcases hst with rfl | rfl | rfl | rfl | rfl | rfl
                              · exact avoids_a3_7_s0 lo hi Crt word phys irr sl us ha hw3 hs7
                              · exact avoids_a3_7_s1 lo hi Crt word phys irr sl us ha hw3 hs7
                              · exact avoids_a3_7_s2 lo hi Crt word phys irr sl us ha hw3 hs7
                              · exact avoids_a3_7_s3 lo hi Crt word phys irr sl us ha hw3 hs7
                              · exact avoids_a3_7_s4 lo hi Crt word phys irr sl us ha hw3 hs7
                              · exact avoids_a3_7_s5 lo hi Crt word phys irr sl us ha hw3 hs7
                            · simp only [hs7, ↓reduceIte] at hst
                              by_cases hs5 : 5 ≤ s
                              · simp only [hs5, ↓reduceIte] at hst
                                simp only [stages_a3_5, List.mem_cons, List.not_mem_nil, or_false] at hst
                                rcases hst with rfl | rfl | rfl | rfl | rfl | rfl
                                · exact avoids_a3_5_s0 lo hi Crt word phys irr sl us ha hw3 hs5
                                · exact avoids_a3_5_s1 lo hi Crt word phys irr sl us ha hw3 hs5
                                · exact avoids_a3_5_s2 lo hi Crt word phys irr sl us ha hw3 hs5
                                · exact avoids_a3_5_s3 lo hi Crt word phys irr sl us ha hw3 hs5
                                · exact avoids_a3_5_s4 lo hi Crt word phys irr sl us ha hw3 hs5
                                · exact avoids_a3_5_s5 lo hi Crt word phys irr sl us ha hw3 hs5
                              · simp only [hs5, ↓reduceIte] at hst
                                simp only [stages_a3_1, List.mem_cons, List.not_mem_nil, or_false] at hst
                                rcases hst with rfl | rfl | rfl | rfl | rfl | rfl
                                · exact avoids_a3_1_s0 lo hi Crt word phys irr sl us ha hw3 hs1
                                · exact avoids_a3_1_s1 lo hi Crt word phys irr sl us ha hw3 hs1
                                · exact avoids_a3_1_s2 lo hi Crt word phys irr sl us ha hw3 hs1
                                · exact avoids_a3_1_s3 lo hi Crt word phys irr sl us ha hw3 hs1
                                · exact avoids_a3_1_s4 lo hi Crt word phys irr sl us ha hw3 hs1
                                · exact avoids_a3_1_s5 lo hi Crt word phys irr sl us ha hw3 hs1
    · have ha3b : (a == 3) = false := beq_false_of_ne ha3e
      simp only [ha3b, Bool.false_eq_true, ↓reduceIte] at hst
      by_cases ha4e : a = 4
      · simp only [ha4e, beq_self_eq_true, ↓reduceIte] at hst
        have ha : 4 ≤ a := by omega
        have hw4 : 513963 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw := by omega
        by_cases hs12 : 12 ≤ s
        · simp only [hs12, ↓reduceIte] at hst
          simp only [stages_a4_12, List.mem_cons, List.not_mem_nil, or_false] at hst
          rcases hst with rfl | rfl | rfl | rfl | rfl | rfl
          · exact avoids_a4_12_s0 lo hi Crt word phys irr sl us ha hw4 hs12
          · exact avoids_a4_12_s1 lo hi Crt word phys irr sl us ha hw4 hs12
          · exact avoids_a4_12_s2 lo hi Crt word phys irr sl us ha hw4 hs12
          · exact avoids_a4_12_s3 lo hi Crt word phys irr sl us ha hw4 hs12
          · exact avoids_a4_12_s4 lo hi Crt word phys irr sl us ha hw4 hs12
          · exact avoids_a4_12_s5 lo hi Crt word phys irr sl us ha hw4 hs12
        · simp only [hs12, ↓reduceIte] at hst
          simp only [stages_a4_1, List.mem_cons, List.not_mem_nil, or_false] at hst
          rcases hst with rfl | rfl | rfl | rfl | rfl | rfl
          · exact avoids_a4_1_s0 lo hi Crt word phys irr sl us ha hw4 hs1
          · exact avoids_a4_1_s1 lo hi Crt word phys irr sl us ha hw4 hs1
          · exact avoids_a4_1_s2 lo hi Crt word phys irr sl us ha hw4 hs1
          · exact avoids_a4_1_s3 lo hi Crt word phys irr sl us ha hw4 hs1
          · exact avoids_a4_1_s4 lo hi Crt word phys irr sl us ha hw4 hs1
          · exact avoids_a4_1_s5 lo hi Crt word phys irr sl us ha hw4 hs1
      · have ha4b : (a == 4) = false := beq_false_of_ne ha4e
        simp only [ha4b, Bool.false_eq_true, ↓reduceIte] at hst
        have ha : 5 ≤ a := by omega
        have hw5 : 642454 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw := by omega
        simp only [stages_a5_1, List.mem_cons, List.not_mem_nil, or_false] at hst
        rcases hst with rfl | rfl | rfl | rfl | rfl | rfl
        · exact avoids_a5_1_s0 lo hi Crt word phys irr sl us ha hw5 hs1
        · exact avoids_a5_1_s1 lo hi Crt word phys irr sl us ha hw5 hs1
        · exact avoids_a5_1_s2 lo hi Crt word phys irr sl us ha hw5 hs1
        · exact avoids_a5_1_s3 lo hi Crt word phys irr sl us ha hw5 hs1
        · exact avoids_a5_1_s4 lo hi Crt word phys irr sl us ha hw5 hs1
        · exact avoids_a5_1_s5 lo hi Crt word phys irr sl us ha hw5 hs1

private theorem prime_boxPiece {u del} {M : Model u del} {Γ : Finset K}
    (F : Family M Γ) {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2429 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2580)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (prime : Prime G) (sl : G.natDegree = 1) (us : UsesSeed G)
    (jd2 : 2 ≤ jetDegree G) (jd7 : jetDegree G ≤ 7)
    (sd1 : 1 ≤ seedDegree G) (sd56 : seedDegree G ≤ 56)
    (wtConst : jetDegree G * 128491 - 1 ≤
      RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw)
    (smask pm : ℕ) (hsm1 : 1 ≤ smask) (hsm31 : smask ≤ 31) (hpm : pm ≤ 3)
    (h31 : smask = 31 → pm = 0)
    (hsmax : seedDegree G ≤ smaxMask smask (jetDegree G))
    (havH : ∀ k : Fin 5, ((31 ^^^ smask) &&& (1 <<< k.val)) != 0 →
      ∃ Q ∈ evaluated Crt (word M) (helperBank k).shape (helperCutoff k M.overhead.toNat), ¬ G ∣ Q)
    (havW4 : (pm == 1 || pm == 3) = true →
      ∃ Q ∈ evaluated Crt (word M) reqW4.shape (reqW4.top M.overhead.toNat - 1), ¬ G ∣ Q)
    (havD4 : (pm == 2 || pm == 3) = true →
      ∃ Q ∈ evaluated Crt (word M) reqD4.shape (reqD4.top M.overhead.toNat - 1), ¬ G ∣ Q) :
    BoxPiece F Crt (zeroSet F G) smask pm := by
  set a := jetDegree G; set s := seedDegree G
  have hchk := checkOneAS_of_boxes hsm1 hsm31 hpm h31 jd2 jd7 sd1 hsmax
  unfold checkOneAS at hchk
  dsimp only at hchk
  have hrows_hp : ∀ st ∈ helperPairStages (31 ^^^ smask) pm,
      ∃ Q ∈ evaluated Crt (word M) st.1.shape
        (HelperSource.cutoffCount st.1.shape 179662 M.overhead.toNat st.2 - 1), ¬ G ∣ Q := by
    intro st hst
    unfold helperPairStages at hst
    simp only [List.mem_append] at hst
    rcases hst with (hhs | hw4) | hd4
    · have hmem_hs : ∀ st' ∈ ([(0 : Fin 5), 1, 2, 3, 4].filter
          (fun k => ((31 ^^^ smask) &&& (1 <<< k.val)) != 0)).map
          (fun k => (helperBank k, helperReserve k)),
          ∃ Q ∈ evaluated Crt (word M) st'.1.shape
            (HelperSource.cutoffCount st'.1.shape 179662 M.overhead.toNat st'.2 - 1), ¬ G ∣ Q := by
        intro st' hst'
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hst'
        exact havH k (List.mem_filter.mp hk).2
      generalize hl : ([(0 : Fin 5), 1, 2, 3, 4].filter
          (fun k => ((31 ^^^ smask) &&& (1 <<< k.val)) != 0)).map
          (fun k => (helperBank k, helperReserve k)) = hs at hhs hmem_hs
      cases hs with
      | nil => simp at hhs
      | cons hd tl =>
        by_cases hr0 : hd.2 == 0
        · simp only [hr0, ↓reduceIte] at hhs; exact hmem_hs st hhs
        · simp only [hr0, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hhs
          rcases hhs with rfl | hrest
          · obtain ⟨Q, hQ, hav⟩ := hmem_hs hd (List.mem_cons_self ..)
            exact RescueCore.row_of_larger_reserve Crt (word M) hd.1 (Nat.zero_le _) hQ hav
          · exact hmem_hs st (List.mem_cons.mpr hrest)
    · split_ifs at hw4 with hpw
      · simp only [List.mem_singleton] at hw4; subst hw4; exact havW4 hpw
      · simp at hw4
    · split_ifs at hd4 with hpd
      · simp only [List.mem_singleton] at hd4; subst hd4; exact havD4 hpd
      · simp at hd4
  have ofCard_E : ∀ {c : ℕ}, (zeroSet F G).card ≤ c → c ≤ boxE smask pm →
      BoxPiece F Crt (zeroSet F G) smask pm := fun hc hle =>
    Or.inl ⟨_, 0, 0, by omega, rfl, rfl, ⟨NormalPiece.ofCard F Crt (hc.trans hle)⟩⟩
  have ofEarly : ∀ (stages : List (P1_7.Bank × ℕ)),
      earlyHalfFastOk stages a s (boxE smask pm) = true →
      (∀ st ∈ stages, ∃ Q ∈ evaluated Crt (word M) st.1.shape
        (HelperSource.cutoffCount st.1.shape 179662 M.overhead.toNat st.2 - 1), ¬ G ∣ Q) →
      BoxPiece F Crt (zeroSet F G) smask pm := by
    intro stages hok hr
    obtain ⟨hspOk, hle⟩ := earlyHalfFastOk_spec stages a s (boxE smask pm) hok
    exact ofCard_E (RescueSpecs.early_card_of_spec F Crt _ hspOk lo hi noPole residues prime sl jd2 le_rfl le_rfl hr) hle
  have ofNormL : ∀ (stages : List (P1_7.Bank × ℕ)),
      0 < (boxNLo smask pm).1 →
      normalHalfFastOk stages a s baseOC baseSC (boxNLo smask pm).1 (boxNLo smask pm).2.1 (boxNLo smask pm).2.2 = true →
      (∀ st ∈ stages, ∃ Q ∈ evaluated Crt (word M) st.1.shape
        (HelperSource.cutoffCount st.1.shape 179662 M.overhead.toNat st.2 - 1), ¬ G ∣ Q) →
      BoxPiece F Crt (zeroSet F G) smask pm := by
    intro stages hpos hok hr
    obtain ⟨hspOk, heff, he, hv⟩ := normalHalfFastOk_spec stages a s baseOC baseSC _ _ _ hok
    exact Or.inr (Or.inl ⟨Nat.ne_of_gt hpos, _, _, _, heff, he, hv,
      RescueSpecs.normal_piece_of_spec F Crt _ hspOk lo hi noPole residues prime sl le_rfl le_rfl hr⟩)
  have ofNormH : ∀ (stages : List (P1_7.Bank × ℕ)),
      0 < (boxNHi smask pm).1 →
      normalHalfFastOk stages a s baseOC baseSC (boxNHi smask pm).1 (boxNHi smask pm).2.1 (boxNHi smask pm).2.2 = true →
      (∀ st ∈ stages, ∃ Q ∈ evaluated Crt (word M) st.1.shape
        (HelperSource.cutoffCount st.1.shape 179662 M.overhead.toNat st.2 - 1), ¬ G ∣ Q) →
      BoxPiece F Crt (zeroSet F G) smask pm := by
    intro stages hpos hok hr
    obtain ⟨hspOk, heff, he, hv⟩ := normalHalfFastOk_spec stages a s baseOC baseSC _ _ _ hok
    exact Or.inr (Or.inr ⟨Nat.ne_of_gt hpos, _, _, _, heff, he, hv,
      RescueSpecs.normal_piece_of_spec F Crt _ hspOk lo hi noPole residues prime sl le_rfl le_rfl hr⟩)
  simp only [Bool.or_eq_true] at hchk
  rcases hchk with ((hhpE | hhpNL) | hhpNH) | hsolo
  · simp only [Bool.and_eq_true] at hhpE
    exact ofEarly _ hhpE.2 hrows_hp
  · simp only [Bool.and_eq_true, Nat.blt_eq] at hhpNL
    exact ofNormL _ hhpNL.1.2 hhpNL.2 hrows_hp
  · simp only [Bool.and_eq_true, Nat.blt_eq] at hhpNH
    exact ofNormH _ hhpNH.1.2 hhpNH.2 hrows_hp
  · by_cases ha2 : a = 2
    · have ofQuadLow : ∀ {c : ℕ},
          RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw < lowThresh →
          lowFee ≤ c → (zeroSet F G).card ≤ c := fun hlow hle =>
        (low_count F (filter_subset _ _) lo hi noPole (fun γ hγ => residues γ (mem_filter.mp hγ).1)
          phys prime sl ha2 sd56 hlow (fun γ hγ => (mem_filter.mp hγ).2)).trans hle
      have quadBranch : ∀ (h30 : 30 ≤ s),
          ((Nat.ble lowFee (boxE smask pm) && earlyHalfFastOk (soloStages 2 s) 2 s (boxE smask pm)) ||
           (Nat.blt 0 (boxNLo smask pm).1 && Nat.ble lowFee (boxNLo smask pm).1 &&
             normalHalfFastOk (soloStages 2 s) 2 s baseOC baseSC (boxNLo smask pm).1 (boxNLo smask pm).2.1 (boxNLo smask pm).2.2) ||
           (Nat.blt 0 (boxNHi smask pm).1 && Nat.ble lowFee (boxNHi smask pm).1 &&
             normalHalfFastOk (soloStages 2 s) 2 s baseOC baseSC (boxNHi smask pm).1 (boxNHi smask pm).2.1 (boxNHi smask pm).2.2)) = true →
          BoxPiece F Crt (zeroSet F G) smask pm := by
        intro h30 hq
        simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hq
        by_cases hlow : RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw < lowThresh
        · rcases hq with (⟨hlowE, _⟩ | ⟨⟨hposL, hlowL⟩, _⟩) | ⟨⟨hposH, hlowH⟩, _⟩
          · exact ofCard_E (ofQuadLow hlow le_rfl) hlowE
          · exact Or.inr (Or.inl ⟨Nat.ne_of_gt hposL, lowFee, 0, 0, by omega, Nat.zero_le _, Nat.zero_le _,
              ⟨NormalPiece.ofCard F Crt (ofQuadLow hlow le_rfl)⟩⟩)
          · exact Or.inr (Or.inr ⟨Nat.ne_of_gt hposH, lowFee, 0, 0, by omega, Nat.zero_le _, Nat.zero_le _,
              ⟨NormalPiece.ofCard F Crt (ofQuadLow hlow le_rfl)⟩⟩)
        · have hrows := avoids_solo lo hi Crt (word M) phys prime.irreducible sl us jd2 sd1 wtConst
            (fun _ => by omega) (fun _ => h30)
          have hseq : soloStages (jetDegree G) (seedDegree G) = soloStages 2 s :=
            congrArg (fun x => soloStages x s) ha2
          have hrows2 : ∀ st ∈ soloStages 2 s, ∃ Q ∈ evaluated Crt (word M) st.1.shape
              (HelperSource.cutoffCount st.1.shape 179662 M.overhead.toNat st.2 - 1), ¬ G ∣ Q :=
            fun st hst => hrows st (hseq.symm ▸ hst)
          rcases hq with (⟨_, hokE⟩ | ⟨⟨hposL, _⟩, hokL⟩) | ⟨⟨hposH, _⟩, hokH⟩
          · exact ofEarly (soloStages 2 s) (by rw [ha2]; exact hokE) hrows2
          · exact ofNormL (soloStages 2 s) hposL (by rw [ha2]; exact hokL) hrows2
          · exact ofNormH (soloStages 2 s) hposH (by rw [ha2]; exact hokH) hrows2
      by_cases hs30 : s ≤ 30
      · have hcond : (a == 2 && Nat.ble s 30) = true := by simp [ha2, Nat.ble_eq.mpr hs30]
        simp only [hcond, ↓reduceIte] at hsolo
        rw [Bool.or_eq_true] at hsolo
        rcases hsolo with hord2 | hq
        · exact ofCard_E (seed_zero_card_le_30 F (filter_subset _ _) Crt (by omega) (by omega)
            noPole residues sd1 hs30 prime sl ha2 le_rfl (fun γ hγ => (mem_filter.mp hγ).2))
            (Nat.ble_eq.mp hord2)
        · rw [Bool.and_eq_true, Nat.ble_eq] at hq
          have hq2 := hq.2
          rw [ha2] at hq2
          exact quadBranch hq.1 hq2
      · have hble : Nat.ble s 30 = false := by cases h : Nat.ble s 30 <;> simp_all [Nat.ble_eq]; omega
        have hcond2 : (a == 2) = true := by simp [ha2]
        simp only [hcond2, hble, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hsolo
        rw [ha2] at hsolo
        exact quadBranch (by omega) hsolo
    · have hcond2 : (a == 2) = false := by simp [ha2]
      simp only [hcond2, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq] at hsolo
      have hrows := avoids_solo lo hi Crt (word M) phys prime.irreducible sl us jd2 sd1 wtConst
        (fun h => (ha2 h).elim) (fun h => (ha2 h).elim)
      rcases hsolo with (hokE | ⟨hposL, hokL⟩) | ⟨hposH, hokH⟩
      · exact ofEarly _ hokE hrows
      · exact ofNormL _ hposL hokL hrows
      · exact ofNormH _ hposH hokH hrows

/-! ### 4. Main Unconditional Count Theorem on `[2429, 2580]` -/

private theorem mkRGS5 (na : Fin 5 → Prop) (eqv : Fin 5 → Fin 5 → Prop)
    (hrefl : ∀ i, eqv i i) (hsym : ∀ i j, eqv i j → eqv j i)
    (htrans : ∀ i j k, eqv i j → eqv j k → eqv i k) :
    ∃ r : Fin 5 → Fin 6,
      isRGS (r 0) (r 1) (r 2) (r 3) (r 4) = true ∧
      (∀ k : Fin 5, (r k).val = 0 ↔ ¬ na k) ∧
      (∀ k₁ k₂ : Fin 5, na k₁ → na k₂ → (r k₁ = r k₂ ↔ eqv k₁ k₂)) := by
  have step : ∀ n ≤ 5, ∃ f : Fin 5 → ℕ,
      (∀ i : Fin 5, i.val < n → f i ≤ i.val + 1) ∧
      (∀ i : Fin 5, i.val < n → (f i = 0 ↔ ¬ na i)) ∧
      (∀ i j : Fin 5, i.val < n → j.val < n → na i → na j → (f i = f j ↔ eqv i j)) ∧
      (∀ i : Fin 5, i.val < n →
        f i ≤ (Finset.univ.filter (fun j : Fin 5 => j.val < i.val)).sup f + 1) := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨fun _ => 0, fun _ h => by omega, fun _ h => by omega, fun _ _ h => by omega, fun _ h => by omega⟩
    | succ k ih =>
      intro hk5
      obtain ⟨f, hle, hz, heq, hrgs⟩ := ih (by omega)
      let idx : Fin 5 := ⟨k, hk5⟩
      let mx : ℕ := (Finset.univ.filter (fun j : Fin 5 => j.val < k)).sup f
      have hmx_le : mx ≤ k := by
        apply Finset.sup_le
        intro j hj
        have hjk : j.val < k := (mem_filter.mp hj).2
        have := hle j hjk
        omega
      let v : ℕ :=
        if hna : na idx then
          if hex : ∃ j : Fin 5, j.val < k ∧ na j ∧ eqv idx j then
            f (Classical.choose hex)
          else mx + 1
        else 0
      have hv_le_mx : v ≤ mx + 1 := by
        dsimp [v]
        by_cases hna : na idx
        · rw [ite_eq_left hna]
          by_cases hex : ∃ j : Fin 5, j.val < k ∧ na j ∧ eqv idx j
          · rw [dite_eq_left hex]
            have hj := Classical.choose_spec hex
            have hmem : Classical.choose hex ∈ Finset.univ.filter (fun j : Fin 5 => j.val < k) :=
              mem_filter.mpr ⟨mem_univ _, hj.1⟩
            have := Finset.le_sup (f := f) hmem
            omega
          · rw [dite_eq_right hex]
        · rw [ite_eq_right hna]; omega
      have hv_zero : v = 0 ↔ ¬ na idx := by
        dsimp [v]
        by_cases hna : na idx
        · rw [ite_eq_left hna]
          by_cases hex : ∃ j : Fin 5, j.val < k ∧ na j ∧ eqv idx j
          · rw [dite_eq_left hex]
            have hj := Classical.choose_spec hex
            have hne : f (Classical.choose hex) ≠ 0 := mt (hz _ hj.1).mp (not_not.mpr hj.2.1)
            exact ⟨fun h => (hne h).elim, fun h => (h hna).elim⟩
          · rw [dite_eq_right hex]
            exact ⟨fun h => by omega, fun h => (h hna).elim⟩
        · rw [ite_eq_right hna]; exact ⟨fun _ => hna, fun _ => rfl⟩
      have hv_eq : ∀ j : Fin 5, j.val < k → na idx → na j → (v = f j ↔ eqv idx j) := by
        intro j hjk hnai hnaj
        dsimp [v]
        rw [ite_eq_left hnai]
        by_cases hex : ∃ j : Fin 5, j.val < k ∧ na j ∧ eqv idx j
        · rw [dite_eq_left hex]
          obtain ⟨hj0k, hnaj0, heqv0⟩ := Classical.choose_spec hex
          rw [heq _ j hj0k hjk hnaj0 hnaj]
          exact ⟨fun h => htrans _ _ _ heqv0 h, fun h => htrans _ _ _ (hsym _ _ heqv0) h⟩
        · rw [dite_eq_right hex]
          have hmem : j ∈ Finset.univ.filter (fun j : Fin 5 => j.val < k) :=
            mem_filter.mpr ⟨mem_univ _, hjk⟩
          have hfj : f j ≤ mx := Finset.le_sup (f := f) hmem
          exact ⟨fun h => by omega, fun h => (hex ⟨j, hjk, hnaj, h⟩).elim⟩
      let f' : Fin 5 → ℕ := fun i => if i = idx then v else f i
      refine ⟨f', ?_, ?_, ?_, ?_⟩
      · intro i hik
        dsimp [f']; split_ifs with hi
        · subst hi; change v ≤ k + 1; omega
        · exact hle i (by have : i.val ≠ k := fun h => hi (Fin.ext h); omega)
      · intro i hik
        dsimp [f']; split_ifs with hi
        · subst hi; exact hv_zero
        · exact hz i (by have : i.val ≠ k := fun h => hi (Fin.ext h); omega)
      · intro i j hik hjk hnai hnaj
        dsimp [f']
        by_cases hi : i = idx <;> by_cases hj : j = idx
        · simp only [hi, hj, ↓reduceIte]; subst hi; subst hj; exact ⟨fun _ => hrefl _, fun _ => trivial⟩
        · simp only [hi, hj, ↓reduceIte]
          subst hi; exact hv_eq j (by have : j.val ≠ k := fun h => hj (Fin.ext h); omega) hnai hnaj
        · simp only [hi, hj, ↓reduceIte]
          subst hj; rw [eq_comm, hv_eq i (by have : i.val ≠ k := fun h => hi (Fin.ext h); omega) hnaj hnai]
          exact ⟨hsym _ _, hsym _ _⟩
        · simp only [hi, hj, ↓reduceIte]
          exact heq i j (by have : i.val ≠ k := fun h => hi (Fin.ext h); omega)
            (by have : j.val ≠ k := fun h => hj (Fin.ext h); omega) hnai hnaj
      · intro i hik
        have hsup_eq : (Finset.univ.filter (fun j : Fin 5 => j.val < i.val)).sup f' =
            (Finset.univ.filter (fun j : Fin 5 => j.val < i.val)).sup f := by
          apply Finset.sup_congr rfl
          intro j hj
          have hji : j.val < i.val := (mem_filter.mp hj).2
          have hne : j ≠ idx := fun h => by subst h; change k < i.val at hji; omega
          simp [f', hne]
        rw [hsup_eq]
        dsimp [f']; split_ifs with hi
        · subst hi; exact hv_le_mx
        · exact hrgs i (by have : i.val ≠ k := fun h => hi (Fin.ext h); omega)
  obtain ⟨f, hle, hz, heq, hrgs⟩ := step 5 le_rfl
  let r : Fin 5 → Fin 6 := fun i => ⟨f i, by have := hle i i.isLt; omega⟩
  refine ⟨r, ?_, fun k => hz k k.isLt, fun k₁ k₂ h1 h2 => ?_⟩
  · have hsup0 : (Finset.univ.filter (fun j : Fin 5 => j.val < (0 : Fin 5).val)).sup f = 0 := by
      have : Finset.univ.filter (fun j : Fin 5 => j.val < (0 : Fin 5).val) = ∅ := by decide
      rw [this]; simp
    have hsup1 : (Finset.univ.filter (fun j : Fin 5 => j.val < (1 : Fin 5).val)).sup f = f 0 := by
      have : Finset.univ.filter (fun j : Fin 5 => j.val < (1 : Fin 5).val) = {0} := by decide
      rw [this]; simp
    have hsup2 : (Finset.univ.filter (fun j : Fin 5 => j.val < (2 : Fin 5).val)).sup f = max (f 0) (f 1) := by
      have : Finset.univ.filter (fun j : Fin 5 => j.val < (2 : Fin 5).val) = {0, 1} := by decide
      rw [this]; simp [Finset.sup_insert]
    have hsup3 : (Finset.univ.filter (fun j : Fin 5 => j.val < (3 : Fin 5).val)).sup f = max (max (f 0) (f 1)) (f 2) := by
      have : Finset.univ.filter (fun j : Fin 5 => j.val < (3 : Fin 5).val) = {0, 1, 2} := by decide
      rw [this]; simp [Finset.sup_insert, max_comm, max_assoc]
    have hsup4 : (Finset.univ.filter (fun j : Fin 5 => j.val < (4 : Fin 5).val)).sup f =
        max (max (max (f 0) (f 1)) (f 2)) (f 3) := by
      have : Finset.univ.filter (fun j : Fin 5 => j.val < (4 : Fin 5).val) = {0, 1, 2, 3} := by decide
      rw [this]; simp [Finset.sup_insert, max_comm, max_assoc]
    have g0 := hrgs 0 (by decide); rw [hsup0] at g0
    have g1 := hrgs 1 (by decide); rw [hsup1] at g1
    have g2 := hrgs 2 (by decide); rw [hsup2] at g2
    have g3 := hrgs 3 (by decide); rw [hsup3] at g3
    have g4 := hrgs 4 (by decide); rw [hsup4] at g4
    unfold isRGS
    simp only [Bool.and_eq_true, Nat.ble_eq, r]
    exact ⟨⟨⟨⟨g0, g1⟩, g2⟩, g3⟩, g4⟩
  · rw [Fin.ext_iff]; exact heq k₁ k₂ k₁.isLt k₂.isLt h1 h2

private theorem testBit_smaskOf (r : Fin 5 → Fin 6) (c : ℕ) (k : Fin 5) :
    ((smaskOf r c &&& (1 <<< k.val)) != 0) = ((r k).val == c) := by
  have hb : ∀ (b0 b1 b2 b3 b4 : Bool) (i : Fin 5),
      ((((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
         (if b3 then 8 else 0) + (if b4 then 16 else 0)) &&& (1 <<< i.val)) != 0) =
      ![b0, b1, b2, b3, b4] i := by decide
  unfold smaskOf
  have h := hb ((r 0).val == c) ((r 1).val == c) ((r 2).val == c) ((r 3).val == c) ((r 4).val == c) k
  rw [h]
  fin_cases k <;> rfl

private theorem testBit_nonaffMask (r : Fin 5 → Fin 6) (k : Fin 5) :
    ((nonaffMask r &&& (1 <<< k.val)) != 0) = ((r k).val != 0) := by
  have hb : ∀ (b0 b1 b2 b3 b4 : Bool) (i : Fin 5),
      ((((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
         (if b3 then 8 else 0) + (if b4 then 16 else 0)) &&& (1 <<< i.val)) != 0) =
      ![b0, b1, b2, b3, b4] i := by decide
  unfold nonaffMask
  have h := hb ((r 0).val != 0) ((r 1).val != 0) ((r 2).val != 0) ((r 3).val != 0) ((r 4).val != 0) k
  rw [h]
  fin_cases k <;> rfl

private theorem smaskOf_bounds (r : Fin 5 → Fin 6) (c : ℕ) (hex : ∃ k : Fin 5, (r k).val = c) :
    1 ≤ smaskOf r c ∧ smaskOf r c ≤ 31 := by
  obtain ⟨k, hk⟩ := hex
  have h1 : (smaskOf r c &&& (1 <<< k.val)) != 0 := by rw [testBit_smaskOf]; simp [hk]
  have hpos : smaskOf r c ≠ 0 := by intro hz; simp [hz] at h1
  unfold smaskOf at hpos ⊢
  split_ifs at hpos ⊢ <;> omega

private def pop5CheckBool : Bool :=
  (List.finRange 6).all fun r0 =>
  (List.finRange 6).all fun r1 =>
  (List.finRange 6).all fun r2 =>
  (List.finRange 6).all fun r3 =>
  (List.finRange 6).all fun r4 =>
    !isRGS r0 r1 r2 r3 r4 ||
    ((partOfRGS ![r0, r1, r2, r3, r4]).foldl (fun acc sm => acc + pop5 sm) 0 ==
      (if r0.val != 0 then 1 else 0) + (if r1.val != 0 then 1 else 0) +
      (if r2.val != 0 then 1 else 0) + (if r3.val != 0 then 1 else 0) +
      (if r4.val != 0 then 1 else 0))

private theorem pop5Check_ok : pop5CheckBool = true := by decide +kernel

private theorem foldl_pop5_eq (r : Fin 5 → Fin 6) (hr : isRGS (r 0) (r 1) (r 2) (r 3) (r 4) = true) :
    (partOfRGS r).foldl (fun acc sm => acc + pop5 sm) 0 =
      (Finset.univ.filter (fun k : Fin 5 => (r k).val ≠ 0)).card := by
  have h := pop5Check_ok
  unfold pop5CheckBool at h
  have h0 := List.all_eq_true.mp h (r 0) (List.mem_finRange _)
  have h1 := List.all_eq_true.mp h0 (r 1) (List.mem_finRange _)
  have h2 := List.all_eq_true.mp h1 (r 2) (List.mem_finRange _)
  have h3 := List.all_eq_true.mp h2 (r 3) (List.mem_finRange _)
  have h4 := List.all_eq_true.mp h3 (r 4) (List.mem_finRange _)
  simp only [hr, Bool.not_true, Bool.false_or, beq_iff_eq] at h4
  have heq : ![r 0, r 1, r 2, r 3, r 4] = r := by funext k; fin_cases k <;> rfl
  rw [heq] at h4
  rw [h4]
  have hcard : (Finset.univ.filter (fun k : Fin 5 => (r k).val ≠ 0)).card =
      ∑ k : Fin 5, if (r k).val ≠ 0 then 1 else 0 := by
    rw [Finset.card_filter]
  rw [hcard, Fin.sum_univ_five]
  have hb : ∀ x : ℕ, (if (x != 0) = true then (1 : ℕ) else 0) = (if x ≠ 0 then 1 else 0) := by
    intro x; by_cases hx : x = 0 <;> simp [hx]
  simp only [hb]

private theorem rgs_has_class (r : Fin 5 → Fin 6) (hr : isRGS (r 0) (r 1) (r 2) (r 3) (r 4) = true) :
    ∀ c, 1 ≤ c → c ≤ max5 (r 0) (r 1) (r 2) (r 3) (r 4) → ∃ k : Fin 5, (r k).val = c := by
  have hfin : ∀ r0 r1 r2 r3 r4 : Fin 6, isRGS r0 r1 r2 r3 r4 = true →
      ∀ c : Fin 6, 1 ≤ c.val → c.val ≤ max5 r0 r1 r2 r3 r4 →
        r0.val = c.val ∨ r1.val = c.val ∨ r2.val = c.val ∨ r3.val = c.val ∨ r4.val = c.val := by
    decide +kernel
  intro c hc1 hcm
  have hc6 : c < 6 := by
    have : max5 (r 0) (r 1) (r 2) (r 3) (r 4) ≤ 5 := by
      unfold max5; have := (r 0).isLt; have := (r 1).isLt; have := (r 2).isLt; have := (r 3).isLt; have := (r 4).isLt; omega
    omega
  rcases hfin (r 0) (r 1) (r 2) (r 3) (r 4) hr ⟨c, hc6⟩ hc1 hcm with h | h | h | h | h
  · exact ⟨0, h⟩
  · exact ⟨1, h⟩
  · exact ⟨2, h⟩
  · exact ⟨3, h⟩
  · exact ⟨4, h⟩

/-- **UNCONDITIONAL `[2429, 2580]` COUNT THEOREM (`Band2429.NearModel.count`)**:
Closes all 152 heights `2429 ≤ M.overhead ≤ 2580` (`A = 179,662`, `H = 33,911`) with
`Γ.card ≤ 274,798,000,000,000,000`! -/
theorem count {u del} {M : Model u del} {Γ : Finset K}
    (F : Family M Γ) {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2429 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2580)
    (noPoleBlock : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (noPoleProd : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ)) :
    Γ.card ≤ 274798000000000000 := by
  -- Step 1: Classify all 5 helper banks and build canonical RGS partition `r : Fin 5 → Fin 6`!
  let hk : ∀ k : Fin 5, HelperKind Crt (word M) k :=
    fun k => classifyHelper lo hi Crt (word M) k
  obtain ⟨r, hrRGS, hr0, hassoc⟩ := mkRGS5 (fun k => (hk k).isNonaff)
    (fun k₁ k₂ => Associated (hk k₁).ex (hk k₂).ex)
    (fun _ => Associated.refl _) (fun _ _ h => h.symm) (fun _ _ _ h1 h2 => h1.trans h2)
  let naMask := nonaffMask r
  -- Step 2: Obtain the 21 free-bank rows once!
  obtain ⟨P, hPnz, hPcaps, hPcon⟩ := free_rows_with_contact F Crt lo hi noPoleBlock residues
  -- Helper slot builders: raw (always valid) and T1-shrunk (valid whenever `(r k).val ≠ 0`)!
  have mkRawSlot : ∀ k : Fin 5, ∃ sl : HelperSlot F P (helperBank k).shape (helperReserve k),
      sl.out.exception = (hk k).ex := by
    intro k
    cases hkk : hk k with
    | unit hno => exact HelperSlot.ofRawUnit P hPnz hPcaps k lo hi noPoleBlock residues hno
    | aff G com _ _ _ _ => exact HelperSlot.ofRawKnown P hPnz hPcaps k lo hi noPoleBlock residues com
    | nonaff G _ com _ _ _ _ _ _ _ _ => exact HelperSlot.ofRawKnown P hPnz hPcaps k lo hi noPoleBlock residues com
  have mkT1Slot : ∀ k : Fin 5, (r k).val ≠ 0 →
      ∃ sl : HelperSlot F P (bankAt k (t1U k)).shape (helperReserve k),
      sl.out.exception = (hk k).ex := by
    intro k hne
    have hna : (hk k).isNonaff := by by_contra hno; exact hne ((hr0 k).mpr hno)
    cases hkk : hk k with
    | unit _ => exfalso; rw [hkk] at hna; exact hna
    | aff _ _ _ _ _ _ => exfalso; rw [hkk] at hna; exact hna
    | nonaff G phys com _ sl jd2 _ sd1 _ _ _ =>
      exact HelperSlot.ofShrunk P hPnz hPcaps k (t1U k) (by fin_cases k <;> decide) lo hi noPoleBlock residues
        (shrunk_t1 k lo hi Crt (word M) phys com sl jd2 sd1)
  -- Step 3: Select canonical profile (`p2_tAll` if `naMask = 31`, `p1_t234` if `naMask &&& 28 = 28`, else `p0_raw`)
  -- and build `Rows prof F Crt` whose slot exceptions equal `(hk k).ex`!
  let prof : Profile :=
    if naMask == 31 then p2_tAll
    else if (naMask &&& 28) == 28 then p1_t234
    else p0_raw
  let dOC : ℕ := (profParams naMask).2.2.2.1
  let dSC : ℕ := (profParams naMask).2.2.2.2
  have hprof_valid : prof.Valid := by
    dsimp only [prof]; split_ifs
    · exact p2_tAll_valid
    · exact p1_t234_valid
    · exact p0_raw_valid
  have hprof_params : (prof.prefixCap, prof.degCap, prof.widCap, dOC, dSC) = profParams naMask := by
    dsimp only [prof, dOC, dSC, profParams]; split_ifs <;> rfl
  have hprof_OC : prof.retainedCredit 0 = baseOC + dOC := by
    dsimp only [prof, dOC, profParams]; split_ifs <;> decide
  have hprof_SC : prof.retainedCredit 1 + prof.retainedCredit 2 = baseSC + dSC := by
    dsimp only [prof, dSC, profParams]; split_ifs <;> decide
  have hprof_OC_ge : 99239000000000 ≤ prof.retainedCredit 0 := by
    dsimp only [prof]; split_ifs <;> decide
  have hprof_SC_ge : 1965000000000 ≤ prof.retainedCredit 1 + prof.retainedCredit 2 := by
    dsimp only [prof]; split_ifs <;> decide
  have hslots_ex : ∀ k : Fin 5, ∃ sl : HelperSlot F P (prof.helperShape k) (helperReserve k),
      sl.out.exception = (hk k).ex := by
    intro k
    dsimp only [prof]
    by_cases h31 : naMask == 31
    · rw [ite_eq_left h31]
      have hne : (r k).val ≠ 0 := by
        have h31' : nonaffMask r = 31 := Nat.eq_of_beq_eq_true h31
        have hbit : ((nonaffMask r &&& (1 <<< k.val)) != 0) = true := by rw [h31']; fin_cases k <;> decide
        rw [testBit_nonaffMask] at hbit; exact bne_iff_ne.mp hbit
      have hsh : (bankAt k (t1U k)).shape = p2_tAll.helperShape k := by fin_cases k <;> rfl
      rw [← hsh]
      exact mkT1Slot k hne
    · rw [ite_eq_right h31]
      by_cases h28 : (naMask &&& 28) == 28
      · rw [ite_eq_left h28]
        by_cases hk2 : 2 ≤ k.val
        · have hne : (r k).val ≠ 0 := by
            have h28' : (nonaffMask r &&& 28) = 28 := Nat.eq_of_beq_eq_true h28
            have hbit : ((nonaffMask r &&& (1 <<< k.val)) != 0) = true := by
              have hsub : ((nonaffMask r &&& 28) &&& (1 <<< k.val)) != 0 := by
                rw [h28']; rcases k with ⟨kv, hkv⟩; dsimp only at hk2 ⊢; interval_cases kv <;> decide
              have hand : (nonaffMask r &&& 28) &&& (1 <<< k.val) = nonaffMask r &&& (1 <<< k.val) := by
                rw [Nat.and_assoc]; congr 1; rcases k with ⟨kv, hkv⟩; dsimp only at hk2 ⊢; interval_cases kv <;> decide
              rwa [hand] at hsub
            rw [testBit_nonaffMask] at hbit; exact bne_iff_ne.mp hbit
          have hsh : (bankAt k (t1U k)).shape = p1_t234.helperShape k := by
            rcases k with ⟨kv, hkv⟩; dsimp only at hk2 ⊢; interval_cases kv <;> rfl
          rw [← hsh]
          exact mkT1Slot k hne
        · have hsh : (helperBank k).shape = p1_t234.helperShape k := by
            rcases k with ⟨kv, hkv⟩; dsimp only at hk2 ⊢; interval_cases kv <;> rfl
          rw [← hsh]
          exact mkRawSlot k
      · rw [ite_eq_right h28]
        have hsh : (helperBank k).shape = p0_raw.helperShape k := by fin_cases k <;> rfl
        rw [← hsh]
        exact mkRawSlot k
  choose slots hslots using hslots_ex
  let R : Rows prof F Crt := Rows.ofSlots prof hprof_valid P hPcon slots
  -- Step 4: Bound unit/affine zero-sets!
  let E := Γ.filter (fun γ => ∃ k : Fin 5, jetAt (R.slot k).out.exception (M.label γ) (F.scalar γ) = 0)
  have hE_sub : E ⊆ Finset.univ.biUnion (fun k : Fin 5 => zeroSet F (hk k).ex) := by
    intro γ hγ
    obtain ⟨hγΓ, k, hk0⟩ := mem_filter.mp hγ
    rw [show (R.slot k).out.exception = (hk k).ex from hslots k] at hk0
    exact mem_biUnion.mpr ⟨k, mem_univ k, mem_filter.mpr ⟨hγΓ, hk0⟩⟩
  have hzero_aff : ∀ k : Fin 5, (r k).val = 0 → (zeroSet F (hk k).ex).card ≤ affineFee := by
    intro k hk0
    have hnot : ¬ (hk k).isNonaff := (hr0 k).mp hk0
    cases hkk : hk k with
    | unit _ => rw [HelperKind.ex, zeroSet_one_empty]; simp
    | aff G _ prime sl jd1 sd56 =>
      exact affine_roots F (filter_subset _ _) hi prime sl jd1 sd56 (fun γ hγ => (mem_filter.mp hγ).2)
    | nonaff _ _ _ _ _ _ _ _ _ _ _ => exfalso; rw [hkk] at hnot; exact hnot trivial
  let affSlots := Finset.univ.filter (fun k : Fin 5 => (r k).val = 0)
  let naSlots := Finset.univ.filter (fun k : Fin 5 => (r k).val ≠ 0)
  have haff_sum : (affSlots.biUnion (fun k => zeroSet F (hk k).ex)).card ≤ affSlots.card * affineFee := by
    calc (affSlots.biUnion (fun k => zeroSet F (hk k).ex)).card
        ≤ ∑ k ∈ affSlots, (zeroSet F (hk k).ex).card := card_biUnion_le
      _ ≤ ∑ _k ∈ affSlots, affineFee := Finset.sum_le_sum fun k hk => hzero_aff k (mem_filter.mp hk).2
      _ = affSlots.card * affineFee := by simp
  have haff_count : affSlots.card = 5 - (partOfRGS r).foldl (fun acc sm => acc + pop5 sm) 0 := by
    rw [foldl_pop5_eq r hrRGS]
    change affSlots.card = 5 - naSlots.card
    have hdisj : Disjoint affSlots naSlots := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
    have hunion : affSlots ∪ naSlots = Finset.univ := by
      ext k; simp only [affSlots, naSlots, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact em _
    have h5 : affSlots.card + naSlots.card = 5 := by
      rw [← card_union_of_disjoint hdisj, hunion, card_univ, Fintype.card_fin]
    omega
  -- Helper: close directly from ANY `NormalPiece` covering `E` whose `(f, e, v)` fits `fitsAnyBook`!
  have close_piece : ∀ {f e v : ℕ},
      fitsAnyBook (prof.prefixCap + f + (baseOC + dOC) * e + (baseSC + dSC) * v)
        (prof.degCap + e) (prof.widCap + v) = true →
      Nonempty (NormalPiece F Crt E f e v) →
      Γ.card ≤ 274798000000000000 := by
    intro f e v hfit ⟨PE⟩
    rw [← hprof_OC, ← hprof_SC] at hfit
    exact count_of_fitsAnyBook R lo hi noPoleBlock noPoleProd residues PE hprof_OC_ge hprof_SC_ge hfit
  -- Step 5: Class-level `BoxPiece` bound for any class `c ∈ 1..m` with representative `k0`!
  let m := max5 (r 0) (r 1) (r 2) (r 3) (r 4)
  have hr_le_m : ∀ k : Fin 5, (r k).val ≤ m := by
    have hle : ∀ (a0 a1 a2 a3 a4 : Fin 6) (i : Fin 5), (![a0, a1, a2, a3, a4] i).val ≤ max5 a0 a1 a2 a3 a4 := by
      intro a0 a1 a2 a3 a4 i; unfold max5; fin_cases i <;> simp <;> omega
    intro k
    have := hle (r 0) (r 1) (r 2) (r 3) (r 4) k
    have heq : ![r 0, r 1, r 2, r 3, r 4] k = r k := by fin_cases k <;> rfl
    rwa [heq] at this
  have hclass_box : ∀ (c : ℕ), 1 ≤ c → c ≤ m → ∀ (k0 : Fin 5), (r k0).val = c →
      ∀ (pm : ℕ), pm ≤ 3 → (smaskOf r c = 31 → pm = 0) →
      ((pm == 1 || pm == 3) = true →
        ∃ Q ∈ evaluated Crt (word M) reqW4.shape (reqW4.top M.overhead.toNat - 1), ¬ (hk k0).ex ∣ Q) →
      ((pm == 2 || pm == 3) = true →
        ∃ Q ∈ evaluated Crt (word M) reqD4.shape (reqD4.top M.overhead.toNat - 1), ¬ (hk k0).ex ∣ Q) →
      BoxPiece F Crt (zeroSet F (hk k0).ex) (smaskOf r c) pm := by
    intro c hc1 hcm k0 hk0 pm hpm h31 havW havD
    have hna0 : (hk k0).isNonaff := by by_contra hno; have := (hr0 k0).mpr hno; omega
    cases hkk : hk k0 with
    | unit _ => exfalso; rw [hkk] at hna0; exact hna0
    | aff _ _ _ _ _ _ => exfalso; rw [hkk] at hna0; exact hna0
    | nonaff G phys com prime sl jd2 jd7 sd1 sd56 _ wtConst =>
      have hGeq : (hk k0).ex = G := by rw [hkk]; rfl
      rw [hkk] at havW havD
      have hsm := smaskOf_bounds r c ⟨k0, hk0⟩
      have hsmax : seedDegree G ≤ smaxMask (smaskOf r c) (jetDegree G) := by
        have hb : ∀ j : Fin 5, seedDegree G ≤
            (if (smaskOf r c &&& (1 <<< j.val)) != 0 then forbidCutoff j (jetDegree G) - 1 else 99) := by
          intro j
          rw [testBit_smaskOf]
          split_ifs with hj
          · have hrj : (r j).val = c := Nat.eq_of_beq_eq_true hj
            have hnaj : (hk j).isNonaff := by by_contra hno; have := (hr0 j).mpr hno; omega
            have hass : Associated (hk k0).ex (hk j).ex := (hassoc k0 j hna0 hnaj).mp (Fin.ext (by omega))
            rw [hkk] at hass
            cases hkj : hk j with
            | unit _ => exfalso; rw [hkj] at hnaj; exact hnaj
            | aff _ _ _ _ _ _ => exfalso; rw [hkj] at hnaj; exact hnaj
            | nonaff H _ comH _ _ _ _ _ _ _ _ =>
              rw [hkj] at hass
              have hdiv : ∀ Q ∈ evaluated Crt (word M) (helperBank j).shape (helperCutoff j M.overhead.toNat), G ∣ Q :=
                fun Q hQ => hass.dvd.trans (comH.2.2.2 Q hQ)
              have hlt := seed_lt_forbidCutoff j lo hi Crt (word M) phys com.1 sl com.2.2.1 jd2 jd7 hdiv
              omega
          · omega
        unfold smaxMask
        exact le_min (hb 0) (le_min (hb 1) (le_min (hb 2) (le_min (hb 3) (hb 4))))
      have havH : ∀ j : Fin 5, ((31 ^^^ smaskOf r c) &&& (1 <<< j.val)) != 0 →
          ∃ Q ∈ evaluated Crt (word M) (helperBank j).shape (helperCutoff j M.overhead.toNat), ¬ G ∣ Q := by
        intro j hj
        have hneq : (r j).val ≠ c := by
          have hbit : (((31 ^^^ smaskOf r c) &&& (1 <<< j.val)) != 0) = !((smaskOf r c &&& (1 <<< j.val)) != 0) := by
            have hsub : ∀ (m : ℕ), m ≤ 31 → ∀ i : Fin 5,
                (((31 ^^^ m) &&& (1 <<< i.val)) != 0) = !((m &&& (1 <<< i.val)) != 0) := by
              intro m hm i
              have : ∀ m' : Fin 32, ∀ i' : Fin 5,
                  (((31 ^^^ m'.val) &&& (1 <<< i'.val)) != 0) = !((m'.val &&& (1 <<< i'.val)) != 0) := by decide
              exact this ⟨m, by omega⟩ i
            exact hsub (smaskOf r c) hsm.2 j
          rw [hbit, testBit_smaskOf] at hj
          intro heq; simp [heq] at hj
        have hna_assoc : ¬ Associated G (hk j).ex := by
          intro hass
          cases hkj : hk j with
          | unit _ =>
            rw [hkj] at hass
            exact prime.not_isUnit (associated_one_iff_isUnit.mp hass)
          | aff H _ _ _ jdH _ =>
            rw [hkj] at hass
            have hjd_eq : jetDegree G = jetDegree H := by
              obtain ⟨u, hu⟩ := hass
              change G * (u : Jet) = H at hu
              have hd1 : jetDegree G ≤ jetDegree H := by
                rw [← hu]
                have h1 : jetDegree (G * (u : Jet)) = jetDegree G + jetDegree (u : Jet) :=
                  K1_14_2_2_2_1.jetDegree_mul prime.ne_zero u.ne_zero
                omega
              omega
            omega
          | nonaff H _ _ _ _ _ _ _ _ _ _ =>
            have hnaj : (hk j).isNonaff := by rw [hkj]; trivial
            rw [← hGeq] at hass
            have := (hassoc k0 j hna0 hnaj).mpr hass
            exact hneq (by rw [← this]; exact hk0)
        exact avoids_helper_of_not_associated lo hi Crt (word M) j (hk j) prime sl com.2.2.1 hna_assoc
      exact prime_boxPiece F Crt lo hi noPoleBlock residues phys prime sl com.2.2.1
        jd2 jd7 sd1 sd56 wtConst (smaskOf r c) pm hsm.1 hsm.2 hpm h31 hsmax havH havW havD
  -- Step 6: Unpack `checkRGSOne r = true` and close ALL 3 branches (`m = 0`, `m = 1`, `m ≥ 2`)!
  have hchkRGS := checkRGSOne_true r
  unfold checkRGSOne at hchkRGS
  simp only [hrRGS, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchkRGS
  change (let (pc, dc, wc, dOC', dSC') := profParams naMask;
    if m == 0 then checkCombos pc dc wc dOC' dSC' 0 0 [] (5 * affineFee) 0 0
    else if m == 1 then checkCombos pc dc wc dOC' dSC' 0 0 [(smaskOf r 1, 0)]
      ((5 - (partOfRGS r).foldl (fun acc sm => acc + pop5 sm) 0) * affineFee) 0 0
    else (List.range m).all fun iW => (List.range m).all fun iD =>
      checkCombos pc dc wc dOC' dSC' iW iD ((partOfRGS r).zipIdx)
        ((5 - (partOfRGS r).foldl (fun acc sm => acc + pop5 sm) 0) * affineFee) 0 0) = true at hchkRGS
  rw [← hprof_params] at hchkRGS
  dsimp only at hchkRGS
  -- Branch 1: `m = 0`
  by_cases hm0 : m = 0
  · simp only [hm0, beq_self_eq_true, ↓reduceIte] at hchkRGS
    have hE_le : E.card ≤ 5 * affineFee := by
      calc E.card ≤ (Finset.univ.biUnion (fun k : Fin 5 => zeroSet F (hk k).ex)).card := card_le_card hE_sub
        _ ≤ ∑ k : Fin 5, (zeroSet F (hk k).ex).card := card_biUnion_le
        _ ≤ ∑ _k : Fin 5, affineFee := Finset.sum_le_sum fun k _ => hzero_aff k (by have := hr_le_m k; omega)
        _ = 5 * affineFee := by simp
    have hfit : fitsAnyBook (prof.prefixCap + (5 * affineFee) + (baseOC + dOC) * 0 + (baseSC + dSC) * 0)
        (prof.degCap + 0) (prof.widCap + 0) = true := by
      simpa [checkCombos] using hchkRGS
    exact close_piece hfit ⟨NormalPiece.ofCard F Crt hE_le⟩
  have hm0b : (m == 0) = false := beq_false_of_ne hm0
  simp only [hm0b, Bool.false_eq_true, ↓reduceIte] at hchkRGS
  -- Branch 2: `m = 1`
  by_cases hm1 : m = 1
  · simp only [hm1, beq_self_eq_true, ↓reduceIte] at hchkRGS
    obtain ⟨k0, hk0⟩ := rgs_has_class r hrRGS 1 le_rfl (by omega)
    have hbp1 : BoxPiece F Crt (zeroSet F (hk k0).ex) (smaskOf r 1) 0 :=
      hclass_box 1 le_rfl (by omega) k0 hk0 0 (by decide) (fun _ => rfl) (fun h => by simp at h) (fun h => by simp at h)
    have hE_sub1 : E ⊆ (affSlots.biUnion (fun k => zeroSet F (hk k).ex)) ∪
        ([(smaskOf r 1, 0)].foldl (fun acc (_ : ℕ × ℕ) => acc ∪ zeroSet F (hk k0).ex) ∅) := by
      simp only [List.foldl_cons, List.foldl_nil, Finset.empty_union]
      intro γ hγ
      obtain ⟨k, _, hγk⟩ := mem_biUnion.mp (hE_sub hγ)
      by_cases hkz : (r k).val = 0
      · exact mem_union_left _ (mem_biUnion.mpr ⟨k, mem_filter.mpr ⟨mem_univ k, hkz⟩, hγk⟩)
      · have hna_k : (hk k).isNonaff := by by_contra hno; have := (hr0 k).mpr hno; omega
        have hna0 : (hk k0).isNonaff := by by_contra hno; have := (hr0 k0).mpr hno; omega
        have hrk1 : (r k).val = 1 := by have := hr_le_m k; omega
        have hass : Associated (hk k).ex (hk k0).ex := (hassoc k k0 hna_k hna0).mp (Fin.ext (by omega))
        rw [zeroSet_eq_of_associated F hass] at hγk
        exact mem_union_right _ hγk
    rw [← haff_count] at hchkRGS
    obtain ⟨f, e, v, hfit, ⟨Ptot⟩⟩ := checkCombos_sound F Crt
      prof.prefixCap prof.degCap prof.widCap dOC dSC 0 0 [(smaskOf r 1, 0)] (fun _ => zeroSet F (hk k0).ex)
      (fun p hp => by simp only [List.mem_singleton] at hp; subst hp; simpa using hbp1)
      (f₀ := affSlots.card * affineFee) (e₀ := 0) (v₀ := 0)
      (by simp) le_rfl le_rfl ⟨NormalPiece.ofCard F Crt haff_sum⟩ hchkRGS
    exact close_piece hfit ⟨Ptot.mono hE_sub1 le_rfl le_rfl le_rfl⟩
  -- Branch 3: `m ≥ 2` (PairBanks `W4`/`D4` + `checkCombos_sound`!)
  have hm1b : (m == 1) = false := beq_false_of_ne hm1
  simp only [hm1b, Bool.false_eq_true, ↓reduceIte] at hchkRGS
  have hm2 : 2 ≤ m := by omega
  have hrep_ex : ∀ i : Fin m, ∃ k : Fin 5, (r k).val = i.val + 1 :=
    fun i => rgs_has_class r hrRGS (i.val + 1) (by omega) (by omega)
  choose rep hrep using hrep_ex
  have hrep_nonaff (i : Fin m) : (hk (rep i)).isNonaff := by
    by_contra hno; have := (hr0 (rep i)).mpr hno; have := hrep i; omega
  let repsList : List (Fin m) := List.finRange m
  have hrep_pair (i j : Fin m) (hne : i ≠ j) :
      ((∃ Q ∈ evaluated Crt (word M) reqW4.shape (reqW4.top M.overhead.toNat - 1), ¬ (hk (rep i)).ex ∣ Q) ∨
       (∃ Q ∈ evaluated Crt (word M) reqW4.shape (reqW4.top M.overhead.toNat - 1), ¬ (hk (rep j)).ex ∣ Q)) ∧
      ((∃ Q ∈ evaluated Crt (word M) reqD4.shape (reqD4.top M.overhead.toNat - 1), ¬ (hk (rep i)).ex ∣ Q) ∨
       (∃ Q ∈ evaluated Crt (word M) reqD4.shape (reqD4.top M.overhead.toNat - 1), ¬ (hk (rep j)).ex ∣ Q)) := by
    have hna_i := hrep_nonaff i; have hna_j := hrep_nonaff j
    have hna_assoc : ¬ Associated (hk (rep i)).ex (hk (rep j)).ex := by
      intro ha
      have heq := (hassoc (rep i) (rep j) hna_i hna_j).mpr ha
      have h1 := hrep i; have h2 := hrep j
      exact hne (Fin.ext (by rw [heq] at h1; omega))
    cases hki : hk (rep i) with
    | unit _ => exfalso; rw [hki] at hna_i; exact hna_i
    | aff _ _ _ _ _ _ => exfalso; rw [hki] at hna_i; exact hna_i
    | nonaff Gi physi comi pi sli j2i _ s1i _ _ _ =>
      cases hkj : hk (rep j) with
      | unit _ => exfalso; rw [hkj] at hna_j; exact hna_j
      | aff _ _ _ _ _ _ => exfalso; rw [hkj] at hna_j; exact hna_j
      | nonaff Gj physj comj pj slj j2j _ s1j _ _ _ =>
        rw [hki, hkj] at hna_assoc
        have hcop := isRelPrime_of_not_associated pi pj hna_assoc
        exact ⟨avoiding_W4 lo hi Crt (word M) physi physj pi.irreducible pj.irreducible hcop sli slj comi.2.2.1 comj.2.2.1 j2i j2j s1i s1j,
               avoiding_D4 lo hi Crt (word M) physi physj pi.irreducible pj.irreducible hcop sli slj comi.2.2.1 comj.2.2.1 j2i j2j s1i s1j⟩
  obtain ⟨badW, hbadW⟩ := exists_atMostOne_fail
    (fun i : Fin m => ∃ Q ∈ evaluated Crt (word M) reqW4.shape (reqW4.top M.overhead.toNat - 1), ¬ (hk (rep i)).ex ∣ Q)
    (fun i j hne => (hrep_pair i j hne).1) repsList (List.nodup_finRange m)
  obtain ⟨badD, hbadD⟩ := exists_atMostOne_fail
    (fun i : Fin m => ∃ Q ∈ evaluated Crt (word M) reqD4.shape (reqD4.top M.overhead.toNat - 1), ¬ (hk (rep i)).ex ∣ Q)
    (fun i j hne => (hrep_pair i j hne).2) repsList (List.nodup_finRange m)
  let iW : ℕ := if badW < m then badW else 0
  let iD : ℕ := if badD < m then badD else 0
  have hiW : iW < m := by dsimp [iW]; split_ifs <;> omega
  have hiD : iD < m := by dsimp [iD]; split_ifs <;> omega
  let pmOf (idx : ℕ) : ℕ := (if idx == iW then 0 else 1) + (if idx == iD then 0 else 2)
  have hsm_ne31 : ∀ i : Fin m, smaskOf r (i.val + 1) ≠ 31 := by
    intro i h31
    let j : Fin m := ⟨if i.val = 0 then 1 else 0, by split_ifs <;> omega⟩
    have hjne : (r (rep j)).val ≠ i.val + 1 := by
      have h1 := hrep j
      have hiLt := i.isLt
      change (r (rep j)).val = (if i.val = 0 then 1 else 0) + 1 at h1
      split_ifs at h1 <;> omega
    have hbit : ((smaskOf r (i.val + 1) &&& (1 <<< (rep j).val)) != 0) = true := by
      rw [h31]; generalize rep j = kj; fin_cases kj <;> decide
    rw [testBit_smaskOf] at hbit
    exact hjne (Nat.eq_of_beq_eq_true hbit)
  let setOf (p : ℕ × ℕ) : Finset K :=
    if hlt : p.2 < m then zeroSet F (hk (rep ⟨p.2, hlt⟩)).ex else ∅
  have hbp_all : ∀ p ∈ (partOfRGS r).zipIdx, BoxPiece F Crt (setOf p) p.1 (pmOf p.2) := by
    intro p hp
    obtain ⟨idx, hidx, hp_eq⟩ := List.mem_iff_getElem.mp hp
    have hlt : idx < m := by simpa [partOfRGS, m] using hidx
    rw [List.getElem_zipIdx] at hp_eq
    have hsm_eq : p.1 = smaskOf r (idx + 1) := by rw [← hp_eq]; simp [partOfRGS]
    have hp2_eq : p.2 = idx := by rw [← hp_eq]; simp
    let i : Fin m := ⟨idx, hlt⟩
    have hset : setOf p = zeroSet F (hk (rep i)).ex := by
      have hp2_lt : p.2 < m := hp2_eq ▸ hlt
      have hfin : (⟨p.2, hp2_lt⟩ : Fin m) = i := Fin.ext hp2_eq
      dsimp only [setOf]
      rw [dif_pos hp2_lt, hfin]
    rw [hsm_eq, hp2_eq, hset]
    refine hclass_box (i.val + 1) (by omega) (by omega) (rep i) (hrep i) (pmOf i.val) ?_ ?_ ?_ ?_
    · dsimp [pmOf]; split_ifs <;> omega
    · intro h31; exact (hsm_ne31 i h31).elim
    · intro hpw
      have hneW : i.val ≠ badW := by
        intro heqW
        have hltW : badW < m := heqW ▸ i.isLt
        have hiWeq : iW = i.val := by dsimp [iW]; rw [ite_eq_left hltW, heqW]
        dsimp [pmOf] at hpw
        rw [hiWeq, beq_self_eq_true, ite_eq_left rfl] at hpw
        split_ifs at hpw <;> simp at hpw
      have hget : repsList[i.val]'(by simp [repsList]) = i := by simp [repsList]
      have hW := hbadW ⟨i.val, by simp [repsList]⟩ hneW
      rw [hget] at hW; exact hW
    · intro hpd
      have hneD : i.val ≠ badD := by
        intro heqD
        have hltD : badD < m := heqD ▸ i.isLt
        have hiDeq : iD = i.val := by dsimp [iD]; rw [ite_eq_left hltD, heqD]
        dsimp [pmOf] at hpd
        rw [hiDeq, beq_self_eq_true, ite_eq_left rfl] at hpd
        split_ifs at hpd <;> simp at hpd
      have hget : repsList[i.val]'(by simp [repsList]) = i := by simp [repsList]
      have hD := hbadD ⟨i.val, by simp [repsList]⟩ hneD
      rw [hget] at hD; exact hD
  have hmem_foldl : ∀ (l : List (ℕ × ℕ)) (B : Finset K) (q : ℕ × ℕ), q ∈ l →
      setOf q ⊆ l.foldl (fun acc x => acc ∪ setOf x) B := by
    intro l
    induction l with
    | nil => intro _ _ h; simp at h
    | cons x xs ih =>
      intro B q hq
      simp only [List.foldl_cons]
      have hsub_base : ∀ (l' : List (ℕ × ℕ)) (A : Finset K), A ⊆ l'.foldl (fun acc y => acc ∪ setOf y) A := by
        intro l'
        induction l' with
        | nil => intro A; exact Subset.rfl
        | cons y ys ih' =>
          intro A
          simp only [List.foldl_cons]
          exact Finset.subset_union_left.trans (ih' (A ∪ setOf y))
      rcases List.mem_cons.mp hq with rfl | hmem
      · exact Finset.subset_union_right.trans (hsub_base xs (B ∪ setOf q))
      · exact ih (B ∪ setOf x) q hmem
  have hE_sub2 : E ⊆ (affSlots.biUnion (fun k => zeroSet F (hk k).ex)) ∪
      ((partOfRGS r).zipIdx).foldl (fun acc p => acc ∪ setOf p) ∅ := by
    intro γ hγ
    obtain ⟨k, _, hγk⟩ := mem_biUnion.mp (hE_sub hγ)
    by_cases hk0 : (r k).val = 0
    · exact mem_union_left _ (mem_biUnion.mpr ⟨k, mem_filter.mpr ⟨mem_univ k, hk0⟩, hγk⟩)
    · have hkle : (r k).val ≤ m := hr_le_m k
      let i : Fin m := ⟨(r k).val - 1, by omega⟩
      have hna_k : (hk k).isNonaff := by by_contra hno; have := (hr0 k).mpr hno; omega
      have hrepi : (r (rep i)).val = (r k).val := by
        have h1 := hrep i; change (r (rep i)).val = (r k).val - 1 + 1 at h1; omega
      have hass : Associated (hk k).ex (hk (rep i)).ex :=
        (hassoc k (rep i) hna_k (hrep_nonaff i)).mp (Fin.ext hrepi.symm)
      rw [zeroSet_eq_of_associated F hass] at hγk
      have hp_mem : (smaskOf r (i.val + 1), i.val) ∈ (partOfRGS r).zipIdx := by
        have hlen : i.val < ((partOfRGS r).zipIdx).length := by simp [partOfRGS, m]
        have hget : ((partOfRGS r).zipIdx)[i.val]'hlen = (smaskOf r (i.val + 1), i.val) := by
          simp [partOfRGS, List.getElem_zipIdx]
        rw [← hget]; exact List.getElem_mem hlen
      have hset_i : setOf (smaskOf r (i.val + 1), i.val) = zeroSet F (hk (rep i)).ex := by
        simp only [setOf, i.isLt, ↓reduceDIte, Fin.eta]
      exact mem_union_right _ (hmem_foldl _ ∅ _ hp_mem (hset_i ▸ hγk))
  have hfit_iW := List.all_eq_true.mp hchkRGS iW (List.mem_range.mpr hiW)
  have hfit_iD := List.all_eq_true.mp hfit_iW iD (List.mem_range.mpr hiD)
  rw [← haff_count] at hfit_iD
  obtain ⟨f, e, v, hfit, ⟨Ptot⟩⟩ := checkCombos_sound F Crt
    prof.prefixCap prof.degCap prof.widCap dOC dSC iW iD ((partOfRGS r).zipIdx) setOf hbp_all
    (f₀ := affSlots.card * affineFee) (e₀ := 0) (v₀ := 0)
    (by simp) le_rfl le_rfl ⟨NormalPiece.ofCard F Crt haff_sum⟩ hfit_iD
  exact close_piece hfit ⟨Ptot.mono hE_sub2 le_rfl le_rfl le_rfl⟩

end
end Koala6978.Band2429.NearModel
