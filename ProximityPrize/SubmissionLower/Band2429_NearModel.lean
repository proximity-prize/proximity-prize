import ProximityPrize.SubmissionLower.Band2429_WideProfile
import ProximityPrize.SubmissionLower.Band2429_RescueSpecs
import ProximityPrize.SubmissionLower.Band2429_PairBanks
import ProximityPrize.SubmissionLower.Order2_6978Upper

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

/-!
# Complete 3-Profile / 9-Book Closure on `[2516, 2668]` (`Band2429_NearModel`)

Closes ALL 152 heights `2516 ≤ M.overhead ≤ 2668` (`A = 179,662`, `H = 33,911`) using:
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
def deltaSC : ℕ := 9182608928

def smaxMask (smask a : ℕ) : ℕ :=
  let c (k : Fin 5) : ℕ := if (smask &&& (1 <<< k.val)) != 0 then forbidCutoff k a - 1 else 99
  min (c 0) (min (c 1) (min (c 2) (min (c 3) (c 4))))

def boxE : ℕ → ℕ → ℕ
  |  1, 0 => 5899913481190876 |  1, 1 => 4878414941437755 |  1, 2 => 5844817406777036 |  1, 3 => 4845545907843450
  |  2, 0 => 4333580730432951 |  2, 1 => 3615327114429417 |  2, 2 => 4317038435235353 |  2, 3 => 3600976638919189
  |  3, 0 => 4638045216999025 |  3, 1 => 3913110858781519 |  3, 2 => 4614831483887455 |  3, 3 => 3898769687571290
  |  4, 0 => 4334825846252214 |  4, 1 => 3616572230248680 |  4, 2 => 4318283551054616 |  4, 3 => 3602221754738452
  |  5, 0 => 4425514682181975 |  5, 1 => 3704909564476151 |  5, 2 => 4406624158602087 |  5, 3 => 3690562362285923
  |  6, 0 => 4430425013386412 |  6, 1 => 3712171397382878 |  6, 2 => 4413882718188814 |  6, 3 => 3697820921872649
  |  7, 0 => 6011562766523082 |  7, 1 => 5286199417349317 |  7, 2 => 5987941850655253 |  7, 3 => 5271880054339088
  |  8, 0 => 4344813968950616 |  8, 1 => 3626560352947082 |  8, 2 => 4328271673753018 |  8, 3 => 3612209877436853
  |  9, 0 => 4435502804880377 |  9, 1 => 3714897687174553 |  9, 2 => 4416612281300489 |  9, 3 => 3700550484984324
  | 10, 0 => 4365521608998109 | 10, 1 => 3647267992994575 | 10, 2 => 4348979313800511 | 10, 3 => 3632917517484347
  | 11, 0 => 4669986095564183 | 11, 1 => 3945051737346677 | 11, 2 => 4646772362452613 | 11, 3 => 3930710566136449
  | 12, 0 => 4432313906802264 | 12, 1 => 3714060290798730 | 12, 2 => 4415771611604666 | 12, 3 => 3699709815288502
  | 13, 0 => 4523002742732025 | 13, 1 => 3802397625026201 | 13, 2 => 4504112219152137 | 13, 3 => 3788050422835972
  | 14, 0 => 4751527893306419 | 14, 1 => 4033274277302885 | 14, 2 => 4734985598108821 | 14, 3 => 4018923801792656
  | 15, 0 => 13199730979316980 | 15, 1 => 13199730979316980 | 15, 2 => 13199730979316980 | 15, 3 => 13199730979316980
  | 16, 0 => 3414529391713937 | 16, 1 => 2521988055062548 | 16, 2 => 3417072289489421 | 16, 3 => 2519438351958496
  | 17, 0 => 3502507610826414 | 17, 1 => 2608428759742806 | 17, 2 => 3503516238609679 | 17, 3 => 2605882301078753
  | 18, 0 => 3433966184911145 | 18, 1 => 2541424848259756 | 18, 2 => 3436509082686629 | 18, 3 => 2538875145155704
  | 19, 0 => 3728514292223867 | 19, 1 => 2834438687318683 | 19, 2 => 3729532134845556 | 19, 3 => 2831898197314631
  | 20, 0 => 3435163894248322 | 20, 1 => 2542622557596934 | 20, 2 => 3437706792023807 | 20, 3 => 2540072854492881
  | 21, 0 => 3523142113360799 | 21, 1 => 2629063262277191 | 21, 2 => 3524150741144064 | 21, 3 => 2626516803613139
  | 22, 0 => 3524907711898744 | 22, 1 => 2632366375247355 | 22, 2 => 3527450609674228 | 22, 3 => 2629816672143303
  | 23, 0 => 5049332766698895 | 23, 1 => 4155268902857631 | 23, 2 => 5050383938184504 | 23, 3 => 4152750000653578
  | 24, 0 => 5229696597922876 | 24, 1 => 2778184637372387 | 24, 2 => 4681034699280175 | 24, 3 => 2775634934268334
  | 25, 0 => 5317674747768572 | 25, 1 => 2863722501559659 | 25, 2 => 4766575807907448 | 25, 3 => 2861176042895607
  | 26, 0 => 5249133391120084 | 26, 1 => 2797621430569595 | 26, 2 => 4700471492477383 | 26, 3 => 2795071727465542
  | 27, 0 => 5543681301746856 | 27, 1 => 3089732429135536 | 27, 2 => 4992591704143325 | 27, 3 => 3087191939131484
  | 28, 0 => 32151657185252492 | 28, 1 => 3324610896213637 | 28, 2 => 6168624763763331 | 28, 3 => 3322061193109585
  | 29, 0 => 32222597501190989 | 29, 1 => 3408296215250328 | 29, 2 => 6252313327240021 | 29, 3 => 3405749756586275
  | 30, 0 => 80897269876093093 | 30, 1 => 5205879038670006 | 30, 2 => 10001598464450737 | 30, 3 => 5203329335565953
  | 31, 0 => 80897269876093093 | 31, 1 => 0 | 31, 2 => 0 | 31, 3 => 0
  | _, _ => 0

def boxNLo : ℕ → ℕ → ℕ × ℕ × ℕ
  |  1, 0 => (13848747365298472, 102, 1252) |  1, 1 => (10460613764545574, 72, 953) |  1, 2 => (9385890825338611, 52, 1252) |  1, 3 => (8668213906408454, 52, 953)
  |  2, 0 => (13766086702036959, 102, 1274) |  2, 1 => (10377952868488701, 72, 968) |  2, 2 => (9378697147136718, 52, 1274) |  2, 3 => (8649340997883281, 52, 968)
  |  3, 0 => (14184614837401372, 102, 1252) |  3, 1 => (10796481663569514, 72, 953) |  3, 2 => (9775772425961086, 52, 1252) |  3, 3 => (9058095507030929, 52, 953)
  |  4, 0 => (13767823386491787, 102, 1274) |  4, 1 => (10379689552943529, 72, 968) |  4, 2 => (9382209113162694, 52, 1274) |  4, 3 => (8652852963909257, 52, 968)
  |  5, 0 => (13887962092214330, 102, 1252) |  5, 1 => (10499828491461432, 72, 953) |  5, 2 => (9432887409398317, 52, 1252) |  5, 3 => (8715210490468160, 52, 953)
  |  6, 0 => (13940521373240613, 102, 1274) |  6, 1 => (10552387539692355, 72, 968) |  6, 2 => (9600986386142145, 52, 1274) |  6, 3 => (8871630236888709, 52, 968)
  |  7, 0 => (16224934977173739, 102, 1252) |  7, 1 => (12900919962119071, 72, 953) |  7, 2 => (12144820398353981, 52, 1252) |  7, 3 => (11427143479423825, 52, 953)
  |  8, 0 => (13793472313224852, 102, 1274) |  8, 1 => (10405338479676594, 72, 968) |  8, 2 => (9419512105949215, 52, 1274) |  8, 3 => (8690155956695778, 52, 968)
  |  9, 0 => (13911450305522966, 102, 1252) |  9, 1 => (10523316704770068, 72, 953) |  9, 2 => (9468718777429010, 52, 1252) |  9, 3 => (8751041858498853, 52, 953)
  | 10, 0 => (13830950355685881, 102, 1274) | 10, 1 => (10442816522137623, 72, 968) | 10, 2 => (9465828435369000, 52, 1274) | 10, 3 => (8736472286115563, 52, 968)
  | 11, 0 => (14243272333509083, 102, 1252) | 11, 1 => (10855139159677225, 72, 953) | 11, 2 => (9854003568295058, 52, 1252) | 11, 3 => (9136326649364901, 52, 953)
  | 12, 0 => (13965641359671088, 102, 1274) | 12, 1 => (10577507526122830, 72, 968) | 12, 2 => (9647739527075254, 52, 1274) | 12, 3 => (8918383377821818, 52, 968)
  | 13, 0 => (14079200322439221, 102, 1252) | 13, 1 => (10691066721686323, 72, 953) | 13, 2 => (9685323304698959, 52, 1252) | 13, 3 => (8967646385768802, 52, 953)
  | 14, 0 => (14596592892730171, 102, 1274) | 14, 1 => (11222777907002497, 72, 968) | 14, 2 => (10483955092443103, 52, 1274) | 14, 3 => (9754598943189667, 52, 968)
  | 15, 0 => (31958153751711125, 102, 1252) | 15, 1 => (29173385037704475, 72, 953) | 15, 2 => (28603115270350236, 52, 1252) | 15, 3 => (27824839250164504, 52, 953)
  | 16, 0 => (16750847950858803, 126, 1549) | 16, 1 => (10486100321330227, 72, 968) | 16, 2 => (10277583886665773, 52, 1379) | 16, 3 => (8866501927886429, 52, 968)
  | 17, 0 => (16870986656581345, 126, 1523) | 17, 1 => (10606239259848130, 72, 953) | 17, 2 => (10223068280440692, 52, 1367) | 17, 3 => (8850558094063788, 52, 953)
  | 18, 0 => (16788325993319832, 126, 1549) | 18, 1 => (10523578363791256, 72, 968) | 18, 2 => (10231575098339273, 52, 1379) | 18, 3 => (8836831483600055, 52, 968)
  | 19, 0 => (17206854128684245, 126, 1523) | 19, 1 => (10942107158872070, 72, 953) | 19, 2 => (10612949881063167, 52, 1367) | 19, 3 => (9240439694686263, 52, 953)
  | 20, 0 => (16790062677774660, 126, 1549) | 20, 1 => (10525315048246084, 72, 968) | 20, 2 => (10235087064365249, 52, 1379) | 20, 3 => (8840343449626031, 52, 968)
  | 21, 0 => (16910201383497203, 126, 1523) | 21, 1 => (10645453986763987, 72, 953) | 21, 2 => (10270064864500398, 52, 1367) | 21, 3 => (8897554678123494, 52, 953)
  | 22, 0 => (16962760664523487, 126, 1549) | 22, 1 => (10698013034994911, 72, 968) | 22, 2 => (10453864337344700, 52, 1379) | 22, 3 => (9059120722605482, 52, 968)
  | 23, 0 => (19245218002260452, 126, 1523) | 23, 1 => (13081352403233567, 72, 953) | 23, 2 => (12980086106915226, 52, 1367) | 23, 3 => (11607575920538322, 52, 953)
  | 24, 0 => (26506147626227355, 202, 2466) | 24, 1 => (11036793994945651, 72, 968) | 24, 2 => (11671466658522998, 52, 1379) | 24, 3 => (9498057252122038, 52, 968)
  | 25, 0 => (26624125618525469, 202, 2423) | 25, 1 => (11154772220039125, 72, 953) | 25, 2 => (11691046560564415, 52, 1367) | 25, 3 => (9537008791703014, 52, 953)
  | 26, 0 => (26543625668688384, 202, 2466) | 26, 1 => (11074272037406681, 72, 968) | 26, 2 => (11717782987942783, 52, 1379) | 26, 3 => (9544373581541823, 52, 968)
  | 27, 0 => (26955947646511586, 202, 2423) | 27, 1 => (11486594674946282, 72, 953) | 27, 2 => (12076331351430463, 52, 1367) | 27, 3 => (9922293582569062, 52, 953)
  | 28, 0 => (40144744988480694, 244, 2960) | 28, 1 => (12464709858073561, 72, 968) | 28, 2 => (14743831642895025, 52, 1379) | 28, 3 => (10996530894260731, 52, 968)
  | 29, 0 => (39704475190317643, 244, 2956) | 29, 1 => (12463315824424040, 72, 953) | 29, 2 => (14687165723165455, 52, 1367) | 29, 3 => (10989534184844054, 52, 953)
  | 30, 0 => (0, 212, 2958) | 30, 1 => (17699112392159672, 72, 968) | 30, 2 => (25457150150127801, 52, 1379) | 30, 3 => (16305714418601114, 52, 968)
  | 31, 0 => (0, 212, 2940) | 31, 1 => (0, 0, 0) | 31, 2 => (0, 0, 0) | 31, 3 => (0, 0, 0)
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
  | 28, 0 => (33498896768202592, 244, 4349) | 28, 1 => (0, 0, 0) | 28, 2 => (0, 0, 0) | 28, 3 => (0, 0, 0)
  | 29, 0 => (33577882912743767, 244, 4274) | 29, 1 => (0, 0, 0) | 29, 2 => (0, 0, 0) | 29, 3 => (0, 0, 0)
  | 30, 0 => (45331442756236590, 212, 4017) | 30, 1 => (0, 0, 0) | 30, 2 => (0, 0, 0) | 30, 3 => (0, 0, 0)
  | 31, 0 => (44258560931010213, 212, 4017) | 31, 1 => (0, 0, 0) | 31, 2 => (0, 0, 0) | 31, 3 => (0, 0, 0)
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

private def checkRangeS (smask pm a : ℕ) : ℕ → Bool
  | 0 => true
  | s + 1 => checkOneAS smask pm a (s + 1) && checkRangeS smask pm a s

private def checkOneBox (smask pm : ℕ) : Bool :=
  if smask == 31 && pm != 0 then true
  else [2, 3, 4, 5, 6, 7].all (fun a => checkRangeS smask pm a (smaxMask smask a))

private def checkBoxesForPM (pm : ℕ) : Bool :=
  (List.range 31).all (fun i => checkOneBox (i + 1) pm)

-- Adapted from RKursatV PR #811 (2e8a9191), using this proof's box data.
/-- `checkOneAS` with the normal-half helper test first (it decides almost every box). -/
def checkOneASR (smask pm a s : ℕ) : Bool :=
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
  hpNL || hpE || hpNH || soloOk

theorem checkOneASR_eq (smask pm a s : ℕ) : checkOneASR smask pm a s = checkOneAS smask pm a s := by
  unfold checkOneASR checkOneAS
  simp only [Bool.or_comm, Bool.or_left_comm]

private def checkRangeSR (smask pm a : ℕ) : ℕ → Bool
  | 0 => true
  | s + 1 => checkOneASR smask pm a (s + 1) && checkRangeSR smask pm a s

private theorem checkRangeSR_eq (smask pm a : ℕ) :
    ∀ n, checkRangeSR smask pm a n = checkRangeS smask pm a n
  | 0 => by simp only [checkRangeSR, checkRangeS]
  | n + 1 => by simp only [checkRangeSR, checkRangeS, checkOneASR_eq, checkRangeSR_eq smask pm a n]

private def checkOneBoxR (smask pm : ℕ) : Bool :=
  if smask == 31 && pm != 0 then true
  else [2, 3, 4, 5, 6, 7].all (fun a => checkRangeSR smask pm a (smaxMask smask a))

private def checkBoxesForPMR (pm : ℕ) : Bool :=
  (List.range 31).all (fun i => checkOneBoxR (i + 1) pm)

private theorem checkBoxesForPMR_eq (pm : ℕ) : checkBoxesForPMR pm = checkBoxesForPM pm := by
  simp only [checkBoxesForPMR, checkBoxesForPM, checkOneBoxR, checkOneBox, checkRangeSR_eq]

private theorem boxes_pm0_ok : checkBoxesForPM 0 = true := by
  rw [← checkBoxesForPMR_eq]; decide +kernel
private theorem boxes_pm1_ok : checkBoxesForPM 1 = true := by
  rw [← checkBoxesForPMR_eq]; decide +kernel
private theorem boxes_pm2_ok : checkBoxesForPM 2 = true := by
  rw [← checkBoxesForPMR_eq]; decide +kernel
private theorem boxes_pm3_ok : checkBoxesForPM 3 = true := by
  rw [← checkBoxesForPMR_eq]; decide +kernel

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
      · subst heq; exact h.1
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

def deltaSCT : ℕ := 452789460

def profParams (naMask : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  if naMask == 31 then (p2_tAll.prefixCap, p2_tAll.degCap, p2_tAll.widCap, 0, deltaSCT)
  else if (naMask &&& 28) == 28 then (p1_t234.prefixCap, p1_t234.degCap, p1_t234.widCap, 0, deltaSCT)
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
      (wtConst : jetDegree G * 128403 - 1 ≤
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

private def classifyHelper {h : ℕ} (lo : 2516 ≤ h) (hi : h ≤ 2668) {D : PoleData h}
    (Crt : CRTLift D) (word : K1.I → L) (k : Fin 5) : HelperKind Crt word k :=
  if hex : ∃ G : Jet, Common (evaluated Crt word (helperBank k).shape (helperCutoff k h)) G then
    let G := Classical.choose hex
    let com := Classical.choose_spec hex
    have hiAll : h ≤ 33989 := hi.trans (by decide)
    have hcaps := helper_common_caps k Crt word (by omega) hiAll com.1 com.2.2.1 com.2.1 com.2.2.2
    have hprime : Prime G := Prefix6969MiddleTransfer.prime_of_irred com.1
    if hjd1 : jetDegree G = 1 then
      .aff G com hprime hcaps.1 hjd1 hcaps.2.2.2.2
    else
      have h1 : 1 ≤ jetDegree G := hcaps.2.1
      let phys : HelperPhysicalModel.Model Crt G :=
        Classical.choice (HelperPhysicalModel.exists_model Crt com.1 com.2.1)
      have hwt : jetDegree G * 128403 - 1 ≤
          RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw := by
        have h1' := HelperWeightCap.weight_lower phys com.1.ne_zero (131071 - h) (by omega)
        rw [hcaps.1] at h1'
        have h2 : 128403 * jetDegree G ≤ (131071 - h) * jetDegree G := Nat.mul_le_mul_right _ (by omega)
        have h3 : jetDegree G * 128403 = 128403 * jetDegree G := Nat.mul_comm _ _
        omega
      .nonaff G phys com hprime hcaps.1 (by omega) hcaps.2.2.1 hcaps.2.2.2.1 hcaps.2.2.2.2
        (seed_lt_forbidCutoff k (by omega) hi Crt word phys com.1 hcaps.1 com.2.2.1 (by omega) hcaps.2.2.1 com.2.2.2) hwt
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

private theorem avoids_helper_of_not_associated {h : ℕ} (lo : 2516 ≤ h) (hi : h ≤ 2668)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) (k : Fin 5)
    (hk : HelperKind Crt word k) {G : Jet} (primeG : Prime G) (slG : G.natDegree = 1)
    (usG : UsesSeed G) (hna : ¬ Associated G hk.ex) :
    ∃ Q ∈ evaluated Crt word (helperBank k).shape (helperCutoff k h), ¬ G ∣ Q := by
  by_contra hall; push Not at hall
  have hiAll : h ≤ 33989 := hi.trans (by decide)
  cases hk with
  | unit hno => exact hno G ⟨primeG.irreducible, by omega, usG, hall⟩
  | aff H com primeH _ _ _ =>
    exact helper_not_two k Crt word (by omega) hiAll primeG.irreducible com.1
      (isRelPrime_of_not_associated primeG primeH hna) (by omega) com.2.1 usG com.2.2.1 hall com.2.2.2
  | nonaff H _ com primeH _ _ _ _ _ _ _ =>
    exact helper_not_two k Crt word (by omega) hiAll primeG.irreducible com.1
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

private theorem avoids_solo {h : ℕ} (lo : 2516 ≤ h) (hi : h ≤ 2668)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G)
    (ha2 : 2 ≤ jetDegree G) (hs1 : 1 ≤ seedDegree G)
    (hwt : jetDegree G * 128403 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (hquad : jetDegree G = 2 → lowThresh ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (h2s : jetDegree G = 2 → 30 ≤ seedDegree G) :
    ∀ st ∈ soloStages (jetDegree G) (seedDegree G),
      ∃ Q ∈ evaluated Crt word st.1.shape (HelperSource.cutoffCount st.1.shape 179613 h st.2 - 1), ¬ G ∣ Q := by
  intro st hst
  set a := jetDegree G; set s := seedDegree G
  unfold soloStages at hst
  by_cases ha2e : a = 2
  · simp only [ha2e, beq_self_eq_true, ↓reduceIte] at hst
    have hw2 : 299056 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw := hquad ha2e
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
      have hw3 : 385208 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw := by omega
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
        have hw4 : 513611 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw := by omega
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
        have hw5 : 642014 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw := by omega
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
    (lo : 2516 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2668)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (prime : Prime G) (sl : G.natDegree = 1) (us : UsesSeed G)
    (jd2 : 2 ≤ jetDegree G) (jd7 : jetDegree G ≤ 7)
    (sd1 : 1 ≤ seedDegree G) (sd56 : seedDegree G ≤ 56)
    (wtConst : jetDegree G * 128403 - 1 ≤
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
        (HelperSource.cutoffCount st.1.shape 179613 M.overhead.toNat st.2 - 1), ¬ G ∣ Q := by
    intro st hst
    unfold helperPairStages at hst
    simp only [List.mem_append] at hst
    rcases hst with (hhs | hw4) | hd4
    · have hmem_hs : ∀ st' ∈ ([(0 : Fin 5), 1, 2, 3, 4].filter
          (fun k => ((31 ^^^ smask) &&& (1 <<< k.val)) != 0)).map
          (fun k => (helperBank k, helperReserve k)),
          ∃ Q ∈ evaluated Crt (word M) st'.1.shape
            (HelperSource.cutoffCount st'.1.shape 179613 M.overhead.toNat st'.2 - 1), ¬ G ∣ Q := by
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
        (HelperSource.cutoffCount st.1.shape 179613 M.overhead.toNat st.2 - 1), ¬ G ∣ Q) →
      BoxPiece F Crt (zeroSet F G) smask pm := by
    intro stages hok hr
    obtain ⟨hspOk, hle⟩ := earlyHalfFastOk_spec stages a s (boxE smask pm) hok
    exact ofCard_E (RescueSpecs.early_card_of_spec F Crt _ hspOk lo hi noPole residues prime sl jd2 le_rfl le_rfl hr) hle
  have ofNormL : ∀ (stages : List (P1_7.Bank × ℕ)),
      0 < (boxNLo smask pm).1 →
      normalHalfFastOk stages a s baseOC baseSC (boxNLo smask pm).1 (boxNLo smask pm).2.1 (boxNLo smask pm).2.2 = true →
      (∀ st ∈ stages, ∃ Q ∈ evaluated Crt (word M) st.1.shape
        (HelperSource.cutoffCount st.1.shape 179613 M.overhead.toNat st.2 - 1), ¬ G ∣ Q) →
      BoxPiece F Crt (zeroSet F G) smask pm := by
    intro stages hpos hok hr
    obtain ⟨hspOk, heff, he, hv⟩ := normalHalfFastOk_spec stages a s baseOC baseSC _ _ _ hok
    exact Or.inr (Or.inl ⟨Nat.ne_of_gt hpos, _, _, _, heff, he, hv,
      RescueSpecs.normal_piece_of_spec F Crt _ hspOk lo hi noPole residues prime sl le_rfl le_rfl hr⟩)
  have ofNormH : ∀ (stages : List (P1_7.Bank × ℕ)),
      0 < (boxNHi smask pm).1 →
      normalHalfFastOk stages a s baseOC baseSC (boxNHi smask pm).1 (boxNHi smask pm).2.1 (boxNHi smask pm).2.2 = true →
      (∀ st ∈ stages, ∃ Q ∈ evaluated Crt (word M) st.1.shape
        (HelperSource.cutoffCount st.1.shape 179613 M.overhead.toNat st.2 - 1), ¬ G ∣ Q) →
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
        (low_count F (filter_subset _ _) (by omega) hi noPole (fun γ hγ => residues γ (mem_filter.mp hγ).1)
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
              (HelperSource.cutoffCount st.1.shape 179613 M.overhead.toNat st.2 - 1), ¬ G ∣ Q :=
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

/-! ### 4. Main Unconditional Count Theorem on `[2516, 2668]` -/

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

/-- **UNCONDITIONAL `[2516, 2668]` COUNT THEOREM (`Band2429.NearModel.count`)**:
Closes all 152 heights `2516 ≤ M.overhead ≤ 2668` (`A = 179,662`, `H = 33,911`) with
`Γ.card ≤ 274,798,0,0,0,0`! -/
theorem count {u del} {M : Model u del} {Γ : Finset K}
    (F : Family M Γ) {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2516 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2668)
    (noPoleBlock : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (noPoleProd : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ)) :
    Γ.card ≤ 274793500000000000 := by
  -- Step 1: Classify all 5 helper banks and build canonical RGS partition `r : Fin 5 → Fin 6`!
  let hk : ∀ k : Fin 5, HelperKind Crt (word M) k :=
    fun k => classifyHelper lo hi Crt (word M) k
  obtain ⟨r, hrRGS, hr0, hassoc⟩ := mkRGS5 (fun k => (hk k).isNonaff)
    (fun k₁ k₂ => Associated (hk k₁).ex (hk k₂).ex)
    (fun _ => Associated.refl _) (fun _ _ h => h.symm) (fun _ _ _ h1 h2 => h1.trans h2)
  let naMask := nonaffMask r
  -- Step 2: Obtain the 21 free-bank rows once!
  obtain ⟨P, hPnz, hPcaps, hPcon⟩ := free_rows_with_contact F Crt (by omega) hi noPoleBlock residues
  -- Helper slot builders: raw (always valid) and T1-shrunk (valid whenever `(r k).val ≠ 0`)!
  have mkRawSlot : ∀ k : Fin 5, ∃ sl : HelperSlot F P (helperBank k).shape (helperReserve k),
      sl.out.exception = (hk k).ex := by
    intro k
    cases hkk : hk k with
    | unit hno => exact HelperSlot.ofRawUnit P hPnz hPcaps k (by omega) hi noPoleBlock residues hno
    | aff G com _ _ _ _ => exact HelperSlot.ofRawKnown P hPnz hPcaps k (by omega) hi noPoleBlock residues com
    | nonaff G _ com _ _ _ _ _ _ _ _ => exact HelperSlot.ofRawKnown P hPnz hPcaps k (by omega) hi noPoleBlock residues com
  have mkT1Slot : ∀ k : Fin 5, (r k).val ≠ 0 →
      ∃ sl : HelperSlot F P (bankAt k (t1U k)).shape (helperReserve k),
      sl.out.exception = (hk k).ex := by
    intro k hne
    have hna : (hk k).isNonaff := by by_contra hno; exact hne ((hr0 k).mpr hno)
    cases hkk : hk k with
    | unit _ => exfalso; rw [hkk] at hna; exact hna
    | aff _ _ _ _ _ _ => exfalso; rw [hkk] at hna; exact hna
    | nonaff G phys com _ sl jd2 _ sd1 _ _ _ =>
      exact HelperSlot.ofShrunk P hPnz hPcaps k (t1U k) (by fin_cases k <;> decide) (by omega) hi noPoleBlock residues
        (shrunk_t1 k (by omega) hi Crt (word M) phys com sl jd2 sd1)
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
    dsimp only [prof, dSC, profParams]; split_ifs <;> decide +kernel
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
      Γ.card ≤ 274793500000000000 := by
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
              have hlt := seed_lt_forbidCutoff j (by omega) hi Crt (word M) phys com.1 sl com.2.2.1 jd2 jd7 hdiv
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
        exact ⟨avoiding_W4 (by omega) hi Crt (word M) physi physj pi.irreducible pj.irreducible hcop sli slj comi.2.2.1 comj.2.2.1 j2i j2j s1i s1j,
               avoiding_D4 (by omega) hi Crt (word M) physi physj pi.irreducible pj.irreducible hcop sli slj comi.2.2.1 comj.2.2.1 j2i j2j s1i s1j⟩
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
