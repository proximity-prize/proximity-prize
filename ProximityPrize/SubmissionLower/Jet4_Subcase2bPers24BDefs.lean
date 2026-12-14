import ProximityPrize.SubmissionLower.Jet4_Subcase2bPers24Defs

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 50000

namespace Koala6978.Jet4.Subcase2bPers24BDefs

open Koala6978.Jet4.Subcase2bCore Koala6978.Jet4.Subcase2bCertBase Koala6978.Jet4.Subcase2bSound
open Koala6978.Jet4.Subcase2bPers24Base Koala6978.Jet4.Subcase2bPers24Defs
open Koala6978.Jet4.Row4Bank24000 (maxOrder24000 layerNeed24000 symCount24000)
open Koala6978.Jet4.Case2C (totalPrice78)

abbrev PERS_TARGET_24_B : ℕ := 27176
abbrev PERS_W_KILL_24_B : ℕ := 554
abbrev PERS_S1_24_B : ℕ := 34
abbrev PERS_DELTA_24_B : ℕ := 33
abbrev NEED_EFF_PERS24_B : ℕ := layerNeed24000 - 6 * symCount24000

/-- Expanded `T1`-only persistent `b`-bound (`320` shapes: original `289` + `27` extra for `F ∣ G_230` on `R3`). -/
def maxPersistentB24B : ℕ → ℕ
  | 3 => 38
  | 4 => 35
  | 5 => 32
  | 6 => 30
  | 7 => 27
  | 8 => 23
  | 9 => 18
  | 10 => 11
  | _ => 0

def t1Data24B : Array (ℕ × ℕ × ℕ × ℕ) := #[(1, 3, 1, 2746655108613914), (2, 3, 1, 2746655108613914), (3, 3, 1, 2746655108613914), (4, 3, 1, 3130948715864308), (5, 3, 1, 3532159168741933), (6, 3, 1, 3948394518157668), (7, 3, 1, 4383085664522909), (8, 3, 1, 4839663508249043), (9, 3, 1, 5321558949747470), (10, 3, 1, 5832202889429572), (11, 3, 1, 6375026227706750), (12, 3, 1, 6953459864990389), (13, 3, 1, 7570934701691886), (14, 3, 1, 8230881638222627), (15, 3, 1, 8936731574994014), (16, 3, 1, 9691915412417427), (17, 3, 1, 10499864050904269), (18, 3, 1, 11364008390865924), (19, 3, 1, 12287779332713790), (20, 3, 1, 13274607776859252), (21, 3, 1, 14327924623713711), (22, 3, 1, 15451160773688547), (23, 3, 1, 16647747127195165), (24, 3, 1, 17921114584644948), (25, 3, 1, 19274694046449293), (26, 3, 1, 20711916413019587), (27, 3, 1, 22236212584767230), (28, 3, 1, 23851013462103604), (29, 3, 1, 25559749945440110), (30, 3, 1, 27365852935188132), (31, 3, 1, 29272753331759069), (32, 3, 1, 31283882035564307), (33, 3, 1, 33402669947015246), (34, 3, 1, 35632547966523267), (35, 3, 1, 37976946994499773), (36, 3, 1, 40439297931356149), (37, 3, 1, 43023031677503790), (38, 3, 1, 45731579133354083), (2, 4, 1, 6212402849923550), (3, 4, 1, 6212402849923550), (4, 4, 1, 6212402849923550), (5, 4, 1, 6827575559455449), (6, 4, 1, 7663304317792797), (7, 4, 1, 8545098239075281), (8, 4, 1, 9448778857718656), (9, 4, 1, 10377777074134323), (10, 4, 1, 11335523788733667), (11, 4, 1, 12325449901928086), (12, 4, 1, 13350986314128965), (13, 4, 1, 14415563925747705), (14, 4, 1, 15522613637195688), (15, 4, 1, 16675566348884315), (16, 4, 1, 17877852961224971), (17, 4, 1, 19132904374629054), (18, 4, 1, 20444151489507949), (19, 4, 1, 21815025206273057), (20, 4, 1, 23248956425335760), (21, 4, 1, 24749376047107459), (22, 4, 1, 26319714971999539), (23, 4, 1, 27963404100423398), (24, 4, 1, 29683874332790421), (25, 4, 1, 31484556569512009), (26, 4, 1, 33368881710999544), (27, 4, 1, 35340280657664427), (28, 4, 1, 37402184309918043), (29, 4, 1, 39558023568171790), (30, 4, 1, 41811229332837053), (31, 4, 1, 44165232504325233), (32, 4, 1, 46623463983047712), (33, 4, 1, 49189354669415891), (34, 4, 1, 51866335463841155), (35, 4, 1, 54657837266734902), (2, 5, 1, 11547050622498118), (3, 5, 1, 11547050622498118), (4, 5, 1, 11547050622498118), (5, 5, 1, 11547050622498118), (6, 5, 1, 12888666772995435), (7, 5, 1, 14448028378299036), (8, 5, 1, 16029276680963528), (9, 5, 1, 17690833069731678), (10, 5, 1, 19509645693883847), (11, 5, 1, 21360648472495364), (12, 5, 1, 23247272305977615), (13, 5, 1, 25172948094741997), (14, 5, 1, 27141106739199895), (15, 5, 1, 29155179139762708), (16, 5, 1, 31218596196841822), (17, 5, 1, 33334788810848635), (18, 5, 1, 35507187882194534), (19, 5, 1, 37739224311290915), (20, 5, 1, 40034328998549165), (21, 5, 1, 42395932844380683), (22, 5, 1, 44827466749196853), (23, 5, 1, 47332361613409073), (24, 5, 1, 49914048337428732), (25, 5, 1, 52575957821667226), (26, 5, 1, 55321520966535940), (27, 5, 1, 58154168672446273), (28, 5, 1, 61077331839809611), (29, 5, 1, 64094441369037352), (30, 5, 1, 67208928160540883), (31, 5, 1, 70424223114731600), (32, 5, 1, 73743757132020890), (3, 6, 1, 21544485482432577), (4, 6, 1, 21544485482432577), (5, 6, 1, 21544485482432577), (6, 6, 1, 21544485482432577), (7, 6, 1, 24013159152838162), (8, 6, 1, 26970356959275439), (9, 6, 1, 29952885156525801), (10, 6, 1, 32964174645000630), (11, 6, 1, 36007656325111327), (12, 6, 1, 39086761097269277), (13, 6, 1, 42204919861885879), (14, 6, 1, 45365563519372515), (15, 6, 1, 48572122970140589), (16, 6, 1, 51828029114601484), (17, 6, 1, 55136712853166596), (18, 6, 1, 58501605086247313), (19, 6, 1, 61926136714255035), (20, 6, 1, 65413738637601145), (21, 6, 1, 68967841756697043), (22, 6, 1, 72591876971954112), (23, 6, 1, 76289275183783752), (24, 6, 1, 80063467292597350), (25, 6, 1, 83917884198806305), (26, 6, 1, 87855956802821997), (27, 6, 1, 91881116005055831), (28, 6, 1, 95996792705919189), (29, 6, 1, 100206417805823469), (3, 7, 1, 38222077451823165), (4, 7, 1, 38222077451823165), (5, 7, 1, 38222077451823165), (6, 7, 1, 38222077451823165), (7, 7, 1, 38222077451823165), (8, 7, 1, 41956949052767501), (9, 7, 1, 46443009568084923), (10, 7, 1, 50957831374626812), (11, 7, 1, 55504845372804568), (12, 7, 1, 60087482463029578), (13, 7, 1, 64709173545713239), (14, 7, 1, 69373349521266937), (15, 7, 1, 74083441290102071), (16, 7, 1, 78842879752630022), (17, 7, 1, 83655095809262196), (18, 7, 1, 88523520360409973), (19, 7, 1, 93451584306484755), (20, 7, 1, 98442718547897923), (21, 7, 1, 103500353985060881), (22, 7, 1, 108627921518385010), (23, 7, 1, 113828852048281711), (24, 7, 1, 119106576475162368), (25, 7, 1, 124464525699438381), (26, 7, 1, 129906130621521135), (4, 8, 1, 62108265467860494), (5, 8, 1, 62108265467860494), (6, 8, 1, 62108265467860494), (7, 8, 1, 62108265467860494), (8, 8, 1, 62108265467860494), (9, 8, 1, 67371993087046638), (10, 8, 1, 73701420999992477), (11, 8, 1, 80063041104574185), (12, 8, 1, 86460284301203143), (13, 8, 1, 92896581490290754), (14, 8, 1, 99375363572248401), (15, 8, 1, 105900061447487484), (16, 8, 1, 112474106016419387), (17, 8, 1, 119100928179455510), (18, 8, 1, 125783958837007236), (19, 8, 1, 132526628889485968), (20, 8, 1, 139332369237303087), (21, 8, 1, 146204610780869993), (22, 8, 1, 153146784420598072), (23, 8, 1, 160162321056898724), (4, 9, 1, 94488362922580267), (5, 9, 1, 94488362922580267), (6, 9, 1, 94488362922580267), (7, 9, 1, 94488362922580267), (8, 9, 1, 94488362922580267), (9, 9, 1, 94488362922580267), (10, 9, 1, 101543604647711259), (11, 9, 1, 110030904647033805), (12, 9, 1, 118553827738403603), (13, 9, 1, 127115804822232055), (14, 9, 1, 135720266798930541), (15, 9, 1, 144370644568910462), (16, 9, 1, 153070369032583207), (17, 9, 1, 161822871090360169), (18, 9, 1, 170631581642652735), (5, 10, 1, 136647683208018167), (6, 10, 1, 136647683208018167), (7, 10, 1, 136647683208018167), (8, 10, 1, 136647683208018167), (9, 10, 1, 136647683208018167), (10, 10, 1, 136647683208018167), (11, 10, 1, 145757097126797059), (2, 6, 2, 26749710652894101), (3, 6, 2, 26749710652894111), (4, 6, 2, 26749710652894125), (5, 6, 2, 26749710652894143), (6, 6, 2, 26749710652894165), (7, 6, 2, 29595398150148291), (8, 6, 2, 32941273806845497), (9, 6, 2, 36687614105541353), (10, 6, 2, 40492735358348936), (11, 6, 2, 44330046765615868), (12, 6, 2, 48202979227753539), (13, 6, 2, 52114963645173345), (14, 6, 2, 56069430918286672), (15, 6, 2, 60069811947504919), (16, 6, 2, 64119537633239469), (17, 6, 2, 68222038875901722), (18, 6, 2, 72380746575903065), (19, 6, 2, 76599091633654896), (20, 6, 2, 80880504949568598), (21, 6, 2, 85228417424055572), (22, 6, 2, 89646259957527203), (23, 6, 2, 94137463450394888), (24, 6, 2, 98705458803070015), (25, 6, 2, 103353676915963982), (26, 6, 2, 108085548689488171), (27, 6, 2, 112904505024053987), (28, 6, 2, 117813976820072809), (29, 6, 2, 122817394977956038), (3, 7, 2, 48622163793524320), (4, 7, 2, 48622163793524334), (5, 7, 2, 48622163793524352), (6, 7, 2, 48622163793524374), (7, 7, 2, 48622163793524400), (8, 7, 2, 53426388265381742), (9, 7, 2, 59344723107583129), (10, 7, 2, 65291819241008987), (11, 7, 2, 71271107566070718), (12, 7, 2, 77286018983179704), (13, 7, 2, 83339984392747347), (14, 7, 2, 89436434695185029), (15, 7, 2, 95578800790904152), (16, 7, 2, 101770513580316098), (17, 7, 2, 108015003963832268), (18, 7, 2, 114315702841864047), (19, 7, 2, 120676041114822833), (20, 7, 2, 127099449683120013), (21, 7, 2, 133589359447166983), (22, 7, 2, 140149201307375129), (23, 7, 2, 146782406164155851), (24, 7, 2, 153492404917920534), (25, 7, 2, 160282628469080577), (26, 7, 2, 167156507718047363), (3, 8, 2, 81602513431882761), (4, 8, 2, 81602513431882775), (5, 8, 2, 81602513431882793), (6, 8, 2, 81602513431882815), (7, 8, 2, 81602513431882841), (8, 8, 2, 81602513431882871), (9, 8, 2, 88471152157678644), (10, 8, 2, 97027640305312994), (11, 8, 2, 105616320644583217), (12, 8, 2, 114240624075900694), (13, 8, 2, 122903981499676829), (14, 8, 2, 131609823816323002), (15, 8, 2, 140361581926250617), (16, 8, 2, 149162686729871055), (17, 8, 2, 158016569127595718), (18, 8, 2, 166926660019835987), (19, 8, 2, 175896390307003265), (20, 8, 2, 184929190889508936), (21, 8, 2, 194028492667764398), (22, 8, 2, 203197726542181036), (23, 8, 2, 212440323413170251), (4, 9, 2, 126922991581319965), (5, 9, 2, 126922991581319983), (6, 9, 2, 126922991581320005), (7, 9, 2, 126922991581320031), (8, 9, 2, 126922991581320061), (9, 9, 2, 126922991581320095), (10, 9, 2, 136234401106153313), (11, 9, 2, 147911091142821484), (12, 9, 2, 159623404271536912), (13, 9, 2, 171374771392710996), (14, 9, 2, 183168623406755120), (15, 9, 2, 195008391214080683), (16, 9, 2, 206897505715099072), (17, 9, 2, 218839397810221684), (18, 9, 2, 230837498399859903), (4, 10, 2, 186527860331140792), (5, 10, 2, 186527860331140810), (6, 10, 2, 186527860331140832), (7, 10, 2, 186527860331140858), (8, 10, 2, 186527860331140888), (9, 10, 2, 186527860331140922), (10, 10, 2, 186527860331140960), (11, 10, 2, 198660397200110655), (3, 9, 3, 127910894692408506), (4, 9, 3, 127910894692408527), (5, 9, 3, 127910894692408554), (6, 9, 3, 127910894692408587), (7, 9, 3, 127910894692408626), (8, 9, 3, 127910894692408671), (9, 9, 3, 127910894692408722), (10, 9, 3, 137370349113989627), (11, 9, 3, 149195084047405487), (12, 9, 3, 161055442072868605), (13, 9, 3, 172954854090790383), (14, 9, 3, 184896751001582201), (15, 9, 3, 196884563705655461), (16, 9, 3, 208921723103421550), (17, 9, 3, 221011660095291861), (18, 9, 3, 233157805581677784), (4, 10, 3, 188150701443781278), (5, 10, 3, 188150701443781305), (6, 10, 3, 188150701443781338), (7, 10, 3, 188150701443781377), (8, 10, 3, 188150701443781422), (9, 10, 3, 188150701443781473), (10, 10, 3, 188150701443781530), (11, 10, 3, 200491427288069136), (30, 6, 1, 104513422205180059), (30, 6, 2, 127918190398115061), (27, 7, 1, 135434822141822029), (27, 7, 2, 174117473565232294)]

def ratT1V : Array ℕ := #[0, 320000, 266666, 258064, 246153, 222222, 177777, 128000, 96969, 80000, 68085, 58252, 58252, 53186, 44000, 35413, 31764, 24545, 22068, 16842, 13061, 11962, 9743, 7815, 6935, 5443, 4800, 3752, 3272, 2870, 2702, 2702]
def ratT1W : Array ℕ := #[0, 500000, 416666, 403225, 384615, 347222, 277777, 200000, 151515, 125000, 106382, 91019, 89230, 75980, 62000, 49900, 42352, 32727, 28377, 22105, 19156, 15161, 12296, 10816, 8548, 7341, 6138, 5000, 4363, 3809, 3508, 3508]
def singleT1W2 : Array ℕ := #[526, 526, 526, 524, 507, 498, 497, 495, 494, 494, 493, 492, 491, 491, 490, 489, 485, 484, 483, 481, 480, 479, 477, 476, 473, 463, 456, 456, 450, 450, 450, 450, 450, 447, 447, 409, 404, 402, 493, 493, 493, 492, 491, 490, 489, 485, 484, 483, 481, 480, 479, 477, 476, 474, 468, 456, 456, 450, 450, 450, 450, 450, 450, 447, 447, 417, 406, 403, 402, 402, 402, 402, 484, 484, 484, 484, 482, 480, 478, 476, 473, 456, 456, 450, 450, 450, 450, 450, 447, 447, 410, 405, 402, 402, 402, 402, 402, 400, 389, 377, 375, 375, 375, 456, 456, 456, 456, 456, 450, 450, 450, 447, 436, 405, 402, 402, 402, 402, 399, 386, 375, 375, 375, 375, 375, 375, 373, 360, 346, 341, 446, 446, 446, 446, 446, 406, 402, 402, 402, 395, 375, 375, 375, 375, 375, 371, 354, 341, 341, 341, 341, 341, 341, 335, 386, 386, 386, 386, 386, 375, 375, 375, 375, 356, 341, 341, 341, 341, 341, 327, 306, 285, 281, 278, 350, 350, 350, 350, 350, 350, 341, 341, 341, 341, 317, 292, 281, 277, 261, 315, 315, 315, 315, 315, 315, 287, 450, 450, 450, 450, 450, 450, 450, 447, 408, 403, 402, 402, 402, 395, 377, 375, 375, 375, 375, 375, 369, 352, 341, 341, 341, 341, 341, 341, 402, 402, 402, 402, 402, 402, 396, 375, 375, 375, 375, 369, 347, 341, 341, 341, 341, 341, 324, 305, 284, 281, 278, 264, 375, 375, 375, 375, 375, 375, 371, 343, 341, 341, 341, 329, 304, 281, 280, 264, 255, 252, 239, 176, 170, 341, 341, 341, 341, 341, 341, 315, 281, 279, 261, 252, 239, 173, 164, 151, 249, 249, 249, 249, 249, 249, 249, 236, 339, 339, 339, 339, 339, 339, 339, 313, 281, 278, 258, 252, 236, 170, 164, 148, 249, 249, 249, 249, 249, 249, 249, 176, 341, 339, 319, 258]

def checkT1Data24BCov : Bool :=
  (List.range 3).all fun ti =>
    let t := ti + 1
    (List.range 11).all fun j =>
      if j < 3 * t then true
      else (List.range (maxPersistentB24B j)).all fun bi =>
        let b := bi + 1
        if 2 * b + t < j then true
        else t1Data24B.toList.any fun e => e.1 == b && e.2.1 == j && e.2.2.1 == t

def checkT1Data24BTp : Bool :=
  (t1Data24B.size == 320) &&
  t1Data24B.toList.all fun e =>
    let (b, j, t, tp) := e
    persData24.toList.any (fun p => p.1 == b && p.2.1 == j && p.2.2.1 == t && p.2.2.2.1 <= tp) ||
    ((totalPrice78FastPers 0 b j t <= tp) && (totalPrice78FastPers 1 b j t <= tp) &&
     (totalPrice78FastPers 2 b j t <= tp) && ((totalPrice78FastPers 3 b j t <= tp) &&
    (totalPrice78FastPers 4 b j t <= tp) &&
    (totalPrice78FastPers 5 b j t <= tp) &&
    (totalPrice78FastPers 6 b j t <= tp) &&
    (totalPrice78FastPers 7 b j t <= tp) &&
    (totalPrice78FastPers 8 b j t <= tp)))

theorem t1Data24B_sz : t1Data24B.size = 320 := by decide +kernel
theorem t1Data24B_cov_chk : checkT1Data24BCov = true := by decide +kernel
theorem t1Data24B_tp_chk : checkT1Data24BTp = true := by decide +kernel

def checkT1Ratios : Bool :=
  (ratT1V.size == 32) && (ratT1W.size == 32) && (singleT1W2.size == 320) &&
  t1Data24B.toList.all fun e =>
    let (b, j, t, tp) := e
    let v := b + 5 * j
    let w := b + 5 * j + 9 * t
    (capW8000 w * CAP_UNIT <= tp) &&
    (tp <= 23316 * CAP_UNIT) &&
    (16 <= v) && (25 <= w) &&
    (2187 * tp <= (v - 12) * 1000000 * CAP_UNIT) &&
    (2815 * tp <= (w - 16) * 1000000 * CAP_UNIT) &&
    (List.range 31).all fun i =>
      let ci := i + 1
      let mc := min tp (persCaps[ci]! * CAP_UNIT)
      (ratT1V[ci]! * mc <= 1000000 * v * CAP_UNIT) &&
      (ratT1W[ci]! * mc <= 1000000 * w * CAP_UNIT)

theorem t1Ratios_chk : checkT1Ratios = true := by decide +kernel

/-- 5-bucket branch-and-bound tree (`bk = 0..3` for `badR2` on `T2`, `bk = 4` for `T1` at `Δ = 33`). -/
inductive PersTree5 where
  | leaf (ci0 ci1 ci2 ci3 ci4 W_need : ℕ) : PersTree5
  | infeas (bk : ℕ) (ci : ℕ) : PersTree5
  | split (bk : ℕ) (mid : ℕ) (lo hi : PersTree5) : PersTree5
  deriving Inhabited

def cellStepCost5R (a0 a1 a2 a3 v1_lo w1_lo : ℕ) (r0 r1 r2 r3 : List (ℕ × ℕ)) (W_need r : ℕ) : ℕ :=
  let e := r - 33
  let eV0 := if a0 == 0 then 0 else (a0 * evalBucketRVGo r false 0 r0) / 1000000
  let eV1 := if a1 == 0 then 0 else (a1 * evalBucketRVGo r false 0 r1) / 1000000
  let eV2 := if a2 == 0 then 0 else (a2 * evalBucketRVGo r false 0 r2) / 1000000
  let eV3 := if a3 == 0 then 0 else (a3 * evalBucketRVGo r false 0 r3) / 1000000
  let eV := e * v1_lo + eV0 + eV1 + eV2 + eV3
  let vidx := eV / PERS24_VSTEP
  let Lw_q := if W_need == 0 then 0 else if r == 1 then W_need else (r * W_need + 1) / 2
  let widx_q := min (Lw_q / PERS24_WSTEP) (PERS24_NW - 1)
  let c1 := if PERS24_NV <= vidx then 0 else boxMaxVW24Get vidx widx_q
  let Lw_tot := e * w1_lo + Lw_q + (eV - e * v1_lo)
  let c2 :=
    if Lw_tot == 0 then S4_24000
    else if B_MAX24000 + 5 * J_MAX24000 + 9 * T_MAX24000 < Lw_tot then 0
    else S4_24000 - (wSubPers24Get (min (Lw_tot / PERS24_WSTEP) (PERS24_NW - 1))).2.2.2
  min c1 c2

def cellStepCost5 (a0 a1 a2 a3 v1_lo w1_lo ci0 ci1 ci2 ci3 W_need r : ℕ) : ℕ :=
  cellStepCost5R a0 a1 a2 a3 v1_lo w1_lo (mrlEnvGet 0 ci0) (mrlEnvGet 1 ci1) (mrlEnvGet 2 ci2) (mrlEnvGet 3 ci3) W_need r

def cellStepCost5RFast (a0 a1 a2 a3 v1_lo w1_lo : ℕ) (r0 r1 r2 r3 : List (ℕ × ℕ)) (W_need r : ℕ) : ℕ :=
  let e := Nat.sub r 33
  let eV0 := bif Nat.beq a0 0 then 0 else Nat.div (Nat.mul a0 (evalBucketRVGoFast r false 0 r0)) 1000000
  let eV1 := bif Nat.beq a1 0 then 0 else Nat.div (Nat.mul a1 (evalBucketRVGoFast r false 0 r1)) 1000000
  let eV2 := bif Nat.beq a2 0 then 0 else Nat.div (Nat.mul a2 (evalBucketRVGoFast r false 0 r2)) 1000000
  let eV3 := bif Nat.beq a3 0 then 0 else Nat.div (Nat.mul a3 (evalBucketRVGoFast r false 0 r3)) 1000000
  let eV := Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul e v1_lo) eV0) eV1) eV2) eV3
  let vidx := Nat.div eV PERS24_VSTEP
  let Lw_q := bif Nat.beq W_need 0 then 0 else bif Nat.beq r 1 then W_need else Nat.div (Nat.add (Nat.mul r W_need) 1) 2
  let wq := Nat.div Lw_q PERS24_WSTEP
  let widx_q := bif Nat.ble wq 192 then wq else 192
  let c1 := bif Nat.ble PERS24_NV vidx then 0 else boxMaxVW24Get vidx widx_q
  let Lw_tot := Nat.add (Nat.add (Nat.mul e w1_lo) Lw_q) (Nat.sub eV (Nat.mul e v1_lo))
  let c2 :=
    bif Nat.beq Lw_tot 0 then S4_24000
    else bif Nat.blt 140640 Lw_tot then 0
    else
      let wtq := Nat.div Lw_tot PERS24_WSTEP
      let wtidx := bif Nat.ble wtq 192 then wtq else 192
      Nat.sub S4_24000 (wSubPers24Get wtidx).2.2.2
  bif Nat.ble c1 c2 then c1 else c2

theorem cellStepCost5RFast_eq (a0 a1 a2 a3 v1_lo w1_lo : ℕ) (r0 r1 r2 r3 : List (ℕ × ℕ)) (W_need r : ℕ) :
    cellStepCost5RFast a0 a1 a2 a3 v1_lo w1_lo r0 r1 r2 r3 W_need r =
      cellStepCost5R a0 a1 a2 a3 v1_lo w1_lo r0 r1 r2 r3 W_need r := by
  have hmin : ∀ x y : ℕ, (bif Nat.ble x y then x else y) = min x y := by
    intro x y; cases h : Nat.ble x y
    · have hlt : y < x := by
        by_contra hle; push_neg at hle
        have := Nat.ble_eq_true_of_le hle; rw [h] at this; cases this
      simp [min_eq_right (le_of_lt hlt)]
    · simp [min_eq_left (Nat.le_of_ble_eq_true h)]
  have hbeq0 : ∀ (x y z : ℕ), (bif Nat.beq x 0 then y else z) = (if x == 0 then y else z) := by
    intro x y z; cases h : Nat.beq x 0
    · have : (x == 0) = false := h; simp [this]
    · have : (x == 0) = true := h; simp [this]
  have hbeq1 : ∀ (x y z : ℕ), (bif Nat.beq x 1 then y else z) = (if x == 1 then y else z) := by
    intro x y z; cases h : Nat.beq x 1
    · have : (x == 1) = false := h; simp [this]
    · have : (x == 1) = true := h; simp [this]
  have hble_ite : ∀ (a b y z : ℕ), (bif Nat.ble a b then y else z) = (if a ≤ b then y else z) := by
    intro a b y z; cases h : Nat.ble a b
    · have : ¬ (a ≤ b) := by intro hle; have := Nat.ble_eq_true_of_le hle; rw [h] at this; cases this
      simp [this]
    · simp [Nat.le_of_ble_eq_true h]
  have hblt_ite : ∀ (a b y z : ℕ), (bif Nat.blt a b then y else z) = (if a < b then y else z) := by
    intro a b y z; cases h : Nat.blt a b
    · have : ¬ (a < b) := by intro hlt; rw [Nat.blt_eq.mpr hlt] at h; cases h
      simp [this]
    · simp [Nat.blt_eq.mp h]
  unfold cellStepCost5RFast cellStepCost5R
  simp only [evalBucketRVGoFast_eq, hmin, hbeq0, hbeq1, hble_ite, hblt_ite]
  rfl

def checkPersLeaf5GoRStep (step : ℕ) (a0 a1 a2 a3 v1_lo w1_lo : ℕ) (r0 r1 r2 r3 : List (ℕ × ℕ)) (W_need r tot : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    let cc := cellStepCost5RFast a0 a1 a2 a3 v1_lo w1_lo r0 r1 r2 r3 W_need r
    bif Nat.beq cc 0 then Nat.blt tot 642157965723626011
    else
      let tot' := Nat.add tot (Nat.mul step cc)
      bif Nat.ble 642157965723626011 tot' then false
      else checkPersLeaf5GoRStep step a0 a1 a2 a3 v1_lo w1_lo r0 r1 r2 r3 W_need (Nat.add r step) tot' fuel

def checkPersLeaf5GoR (a0 a1 a2 a3 v1_lo w1_lo : ℕ) (r0 r1 r2 r3 : List (ℕ × ℕ)) (W_need r tot : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    let cc := cellStepCost5R a0 a1 a2 a3 v1_lo w1_lo r0 r1 r2 r3 W_need r
    if cc == 0 then (tot < 642157965723626011)
    else checkPersLeaf5GoR a0 a1 a2 a3 v1_lo w1_lo r0 r1 r2 r3 W_need (r + 1) (tot + cc) fuel

def ubT1 (b : ℕ) : ℕ := min 27500 (b + 1)


/-- Affine lower bounds using the individual bucket's cap on the mass of each factor. -/
def affV80 : Array ℕ := #[0, 20000, 16666, 16129, 15384, 13888, 11111, 8000, 6060, 5000, 4255, 3640, 3640, 3640, 3640, 3640, 3640, 3640, 3640, 3640, 3640, 3640, 3640, 3640, 3640, 3544, 3300, 2579, 2363, 2072, 2058, 2058]
def affW80 : Array ℕ := #[0, 20000, 16666, 16129, 15384, 13888, 11111, 8000, 6060, 5000, 4255, 3640, 3640, 3640, 3640, 3640, 3640, 3640, 3640, 3640, 3640, 3640, 3640, 3640, 3640, 3640, 3598, 3125, 2904, 2573, 2469, 2469]

def checkAff80 : Bool :=
  t1Data24B.toList.all fun e =>
    let (b, j, t, tp) := e
    (List.range 31).all fun i =>
      let ci := i + 1
      let mc := min tp (persCaps[ci]! * CAP_UNIT)
      (affV80[ci]! * mc <= (b + 5 * j - 15) * 1000000 * CAP_UNIT) &&
      (affW80[ci]! * mc <= (b + 5 * j + 9 * t - 24) * 1000000 * CAP_UNIT)

theorem aff80_chk : checkAff80 = true := by decide +kernel

theorem aff80_props {idx ci : ℕ} (hi : idx < 320) (hc : 1 ≤ ci) (hu : ci < 32) :
    let e := t1Data24B[idx]!
    let mc := min e.2.2.2 (persCaps[ci]! * CAP_UNIT)
    affV80[ci]! * mc ≤ (e.1 + 5 * e.2.1 - 15) * 1000000 * CAP_UNIT ∧
    affW80[ci]! * mc ≤ (e.1 + 5 * e.2.1 + 9 * e.2.2.1 - 24) * 1000000 * CAP_UNIT := by
  have h := aff80_chk
  unfold checkAff80 at h
  have hi' : idx < t1Data24B.size := t1Data24B_sz.symm ▸ hi
  have he := List.all_eq_true.mp h t1Data24B[idx] (Array.getElem_mem_toList hi')
  rw [← getElem!_pos t1Data24B idx hi'] at he
  generalize t1Data24B[idx]! = e at he ⊢
  rcases e with ⟨b, j, t, tp⟩
  dsimp only at he ⊢
  have hci := List.all_eq_true.mp he (ci-1) (List.mem_range.mpr (by omega))
  rw [show ci-1+1 = ci by omega] at hci
  simpa only [Bool.and_eq_true, decide_eq_true_eq] using hci

def t1VLo (isMulti : Bool) (a4 ci4 : ℕ) : ℕ :=
  let vRat := (a4 * ratT1V[ci4]!) / 1000000
  if isMulti then max 32 (max (30 + (a4 * affV80[ci4]!) / 1000000) vRat)
  else max 16 (max (15 + (a4 * affV80[ci4]!) / 1000000) vRat)

def t1WLo (isMulti : Bool) (a4 ci4 : ℕ) : ℕ :=
  let wRat := (a4 * ratT1W[ci4]!) / 1000000
  if isMulti then max 50 (max (48 + (a4 * affW80[ci4]!) / 1000000) wRat)
  else max 25 (max (24 + (a4 * affW80[ci4]!) / 1000000) wRat)

def checkPersLeaf5 (isMulti : Bool) (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 ci0 ci1 ci2 ci3 ci4 W_need : ℕ) : Bool :=
  let ub0 := bUb b0; let ub1 := bUb b1; let ub2 := bUb b2; let ub3 := bUb b3; let ub4 := ubT1 b4
  let sumUb := ub0 + ub1 + ub2 + ub3 + ub4
  (ci0 < 32) && (ci1 < 32) && (ci2 < 32) && (ci3 < 32) && (1 <= ci4) && (ci4 < 32) &&
  (b0 == 0 || 1 <= ci0) && (b1 == 0 || 1 <= ci1) && (b2 == 0 || 1 <= ci2) && (b3 == 0 || 1 <= ci3) &&
  (ub0 <= persCaps[ci0]!) && (ub1 <= persCaps[ci1]!) && (ub2 <= persCaps[ci2]!) && (ub3 <= persCaps[ci3]!) &&
  (ub4 <= persCaps[ci4]!) &&
  (W_need == 0 || (W_need <= 554 && sumUb < 27176 && capW8000 (W_need - 1) <= 27176 - sumUb)) &&
  let v1 := t1VLo isMulti a4 ci4; let w1 := t1WLo isMulti a4 ci4
  let r0 := mrlEnvGet 0 ci0; let r1 := mrlEnvGet 1 ci1; let r2 := mrlEnvGet 2 ci2; let r3 := mrlEnvGet 3 ci3
  (checkPersLeaf5GoRStep 8 a0 a1 a2 a3 v1 w1 r0 r1 r2 r3 W_need 6 0 250 ||
   checkPersLeaf5GoRStep 2 a0 a1 a2 a3 v1 w1 r0 r1 r2 r3 W_need 6 0 900 ||
   checkPersLeaf5GoRStep 1 a0 a1 a2 a3 v1 w1 r0 r1 r2 r3 W_need 6 0 1800)

def checkPersTree5 (isMulti : Bool) (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 : ℕ) : PersTree5 → Bool
  | .leaf ci0 ci1 ci2 ci3 ci4 W_need => checkPersLeaf5 isMulti a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 ci0 ci1 ci2 ci3 ci4 W_need
  | .infeas bk ci =>
    let bval := match bk with | 0 => b0 | 1 => b1 | 2 => b2 | _ => b3
    (bk < 4) && (ci < 32) && (0 < bval) && (bUb bval <= persCaps[ci]!) && !((persFeas[bk]!)[ci]!)
  | .split bk mid lo hi =>
    match bk with
    | 0 => (a0 <= mid) && (mid < b0) && checkPersTree5 isMulti a0 mid a1 b1 a2 b2 a3 b3 a4 b4 lo && checkPersTree5 isMulti (mid + 1) b0 a1 b1 a2 b2 a3 b3 a4 b4 hi
    | 1 => (a1 <= mid) && (mid < b1) && checkPersTree5 isMulti a0 b0 a1 mid a2 b2 a3 b3 a4 b4 lo && checkPersTree5 isMulti a0 b0 (mid + 1) b1 a2 b2 a3 b3 a4 b4 hi
    | 2 => (a2 <= mid) && (mid < b2) && checkPersTree5 isMulti a0 b0 a1 b1 a2 mid a3 b3 a4 b4 lo && checkPersTree5 isMulti a0 b0 a1 b1 (mid + 1) b2 a3 b3 a4 b4 hi
    | 3 => (a3 <= mid) && (mid < b3) && checkPersTree5 isMulti a0 b0 a1 b1 a2 b2 a3 mid a4 b4 lo && checkPersTree5 isMulti a0 b0 a1 b1 a2 b2 (mid + 1) b3 a4 b4 hi
    | 4 => (a4 <= mid) && (mid < b4) && checkPersTree5 isMulti a0 b0 a1 b1 a2 b2 a3 b3 a4 mid lo && checkPersTree5 isMulti a0 b0 a1 b1 a2 b2 a3 b3 (mid + 1) b4 hi
    | _ => false

theorem checkPersTree5_split_0 {isMulti : Bool} {a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 mid : ℕ} {lo hi : PersTree5}
    (h1 : decide (a0 ≤ mid) = true) (h2 : decide (mid < b0) = true)
    (hlo : checkPersTree5 isMulti a0 mid a1 b1 a2 b2 a3 b3 a4 b4 lo = true)
    (hhi : checkPersTree5 isMulti (mid + 1) b0 a1 b1 a2 b2 a3 b3 a4 b4 hi = true) :
    checkPersTree5 isMulti a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 (.split 0 mid lo hi) = true := by
  simp [checkPersTree5, h1, h2, hlo, hhi]

theorem checkPersTree5_split_1 {isMulti : Bool} {a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 mid : ℕ} {lo hi : PersTree5}
    (h1 : decide (a1 ≤ mid) = true) (h2 : decide (mid < b1) = true)
    (hlo : checkPersTree5 isMulti a0 b0 a1 mid a2 b2 a3 b3 a4 b4 lo = true)
    (hhi : checkPersTree5 isMulti a0 b0 (mid + 1) b1 a2 b2 a3 b3 a4 b4 hi = true) :
    checkPersTree5 isMulti a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 (.split 1 mid lo hi) = true := by
  simp [checkPersTree5, h1, h2, hlo, hhi]

theorem checkPersTree5_split_2 {isMulti : Bool} {a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 mid : ℕ} {lo hi : PersTree5}
    (h1 : decide (a2 ≤ mid) = true) (h2 : decide (mid < b2) = true)
    (hlo : checkPersTree5 isMulti a0 b0 a1 b1 a2 mid a3 b3 a4 b4 lo = true)
    (hhi : checkPersTree5 isMulti a0 b0 a1 b1 (mid + 1) b2 a3 b3 a4 b4 hi = true) :
    checkPersTree5 isMulti a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 (.split 2 mid lo hi) = true := by
  simp [checkPersTree5, h1, h2, hlo, hhi]

theorem checkPersTree5_split_3 {isMulti : Bool} {a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 mid : ℕ} {lo hi : PersTree5}
    (h1 : decide (a3 ≤ mid) = true) (h2 : decide (mid < b3) = true)
    (hlo : checkPersTree5 isMulti a0 b0 a1 b1 a2 b2 a3 mid a4 b4 lo = true)
    (hhi : checkPersTree5 isMulti a0 b0 a1 b1 a2 b2 (mid + 1) b3 a4 b4 hi = true) :
    checkPersTree5 isMulti a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 (.split 3 mid lo hi) = true := by
  simp [checkPersTree5, h1, h2, hlo, hhi]

theorem checkPersTree5_split_4 {isMulti : Bool} {a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 mid : ℕ} {lo hi : PersTree5}
    (h1 : decide (a4 ≤ mid) = true) (h2 : decide (mid < b4) = true)
    (hlo : checkPersTree5 isMulti a0 b0 a1 b1 a2 b2 a3 b3 a4 mid lo = true)
    (hhi : checkPersTree5 isMulti a0 b0 a1 b1 a2 b2 a3 b3 (mid + 1) b4 hi = true) :
    checkPersTree5 isMulti a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 (.split 4 mid lo hi) = true := by
  simp [checkPersTree5, h1, h2, hlo, hhi]

def checkOnePersTree5 (isMulti : Bool) (mask : ℕ) (tr : PersTree5) : Bool :=
  let a0 := if mask % 2 == 1 then 25 else 0; let b0 := if mask % 2 == 1 then 27500 else 0
  let a1 := if (mask / 2) % 2 == 1 then 25 else 0; let b1 := if (mask / 2) % 2 == 1 then 27500 else 0
  let a2 := if (mask / 4) % 2 == 1 then 25 else 0; let b2 := if (mask / 4) % 2 == 1 then 27500 else 0
  let a3 := if (mask / 8) % 2 == 1 then 25 else 0; let b3 := if (mask / 8) % 2 == 1 then 27500 else 0
  let b4 := if isMulti then 27500 else 23316
  checkPersTree5 isMulti a0 b0 a1 b1 a2 b2 a3 b3 0 b4 tr

end Koala6978.Jet4.Subcase2bPers24BDefs
