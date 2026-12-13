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
abbrev PERS_S1_24_B : ℕ := 19
abbrev PERS_DELTA_24_B : ℕ := 18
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

def t1Data24B : Array (ℕ × ℕ × ℕ × ℕ) := #[(1, 3, 1, 2810225394641127), (2, 3, 1, 2810225394641127), (3, 3, 1, 2810225394641127), (4, 3, 1, 3213772862430974), (5, 3, 1, 3635467992452067), (6, 3, 1, 4072190313909331), (7, 3, 1, 4527370727214167), (8, 3, 1, 5004440132777961), (9, 3, 1, 5506829431012108), (10, 3, 1, 6037969522327996), (11, 3, 1, 6601291307137026), (12, 3, 1, 7200225685850577), (13, 3, 1, 7838203558880054), (14, 3, 1, 8518655826636839), (15, 3, 1, 9245013389532330), (16, 3, 1, 10020707147977915), (17, 3, 1, 10849168002384992), (18, 3, 1, 11733826853164944), (19, 3, 1, 12678114600729172), (20, 3, 1, 13685462145489061), (21, 3, 1, 14759300387856009), (22, 3, 1, 15903060228241401), (23, 3, 1, 17120172567056638), (24, 3, 1, 18414068304713101), (25, 3, 1, 19788178341622193), (26, 3, 1, 21245933578195299), (27, 3, 1, 22790764914843814), (28, 3, 1, 24426103251979127), (29, 3, 1, 26155379490012636), (30, 3, 1, 27982024529355724), (31, 3, 1, 29909469270419792), (32, 3, 1, 31941144613616225), (33, 3, 1, 34080481459356421), (34, 3, 1, 36330910708051765), (35, 3, 1, 38695863260113659), (36, 3, 1, 41178770015953482), (37, 3, 1, 43783061875982638), (38, 3, 1, 46512169740612512), (2, 4, 1, 6523181132231811), (3, 4, 1, 6523181132231811), (4, 4, 1, 6523181132231811), (5, 4, 1, 7189314998902660), (6, 4, 1, 7905414873815253), (7, 4, 1, 8788778783199900), (8, 4, 1, 9733791861608773), (9, 4, 1, 10704124832688004), (10, 4, 1, 11703208596848974), (11, 4, 1, 12734474054503084), (12, 4, 1, 13801352106061719), (13, 4, 1, 14907273651936277), (14, 4, 1, 16055669592538143), (15, 4, 1, 17249970828278717), (16, 4, 1, 18493608259569384), (17, 4, 1, 19790012786821541), (18, 4, 1, 21142615310446577), (19, 4, 1, 22554846730855887), (20, 4, 1, 24030137948460856), (21, 4, 1, 25571919863672887), (22, 4, 1, 27183623376903361), (23, 4, 1, 28868679388563679), (24, 4, 1, 30630518799065226), (25, 4, 1, 32472572508819401), (26, 4, 1, 34398271418237586), (27, 4, 1, 36411046427731184), (28, 4, 1, 38514328437711579), (29, 4, 1, 40711548348590169), (30, 4, 1, 43006137060778340), (31, 4, 1, 45401525474687490), (32, 4, 1, 47901144490729003), (33, 4, 1, 50508425009314282), (34, 4, 1, 53226797930854708), (35, 4, 1, 56059694155761683), (2, 5, 1, 12112986798840643), (3, 5, 1, 12112986798840643), (4, 5, 1, 12112986798840643), (5, 5, 1, 12112986798840643), (6, 5, 1, 13549676348004951), (7, 5, 1, 15226508420141435), (8, 5, 1, 16925229484536874), (9, 5, 1, 18649270441602671), (10, 5, 1, 20402062191750206), (11, 5, 1, 22187035635390881), (12, 5, 1, 24007621672936081), (13, 5, 1, 25867251204797204), (14, 5, 1, 27787657210183967), (15, 5, 1, 29851714964549600), (16, 5, 1, 31965118803059173), (17, 5, 1, 34131299626124085), (18, 5, 1, 36353688334155723), (19, 5, 1, 38635715827565485), (20, 5, 1, 40980813006764754), (21, 5, 1, 43392410772164931), (22, 5, 1, 45873940024177400), (23, 5, 1, 48428831663213560), (24, 5, 1, 51060516589684798), (25, 5, 1, 53772425704002511), (26, 5, 1, 56567989906578084), (27, 5, 1, 59450640097822917), (28, 5, 1, 62423807178148395), (29, 5, 1, 65490922047965916), (30, 5, 1, 68655415607686865), (31, 5, 1, 71920718757722642), (32, 5, 1, 75290262398484631), (3, 6, 1, 22248165546857713), (4, 6, 1, 22248165546857713), (5, 6, 1, 22248165546857713), (6, 6, 1, 22248165546857713), (7, 6, 1, 24745315285034471), (8, 6, 1, 27794676796124855), (9, 6, 1, 30869369671167764), (10, 6, 1, 33972824810574580), (11, 6, 1, 37108473114756705), (12, 6, 1, 40279745484125523), (13, 6, 1, 43490072819092431), (14, 6, 1, 46742886020068815), (15, 6, 1, 50041615987466076), (16, 6, 1, 53389693621695596), (17, 6, 1, 56790549823168776), (18, 6, 1, 60247615492297002), (19, 6, 1, 63764321529491670), (20, 6, 1, 67344098835164166), (21, 6, 1, 70990378309725891), (22, 6, 1, 74706590853588227), (23, 6, 1, 78496167367162575), (24, 6, 1, 82362538750860321), (25, 6, 1, 86309135905092861), (26, 6, 1, 90339389730271581), (27, 6, 1, 94456731126807882), (28, 6, 1, 98664590995113147), (29, 6, 1, 102966400235598775), (3, 7, 1, 39456121229128864), (4, 7, 1, 39456121229128864), (5, 7, 1, 39456121229128864), (6, 7, 1, 39456121229128864), (7, 7, 1, 39456121229128864), (8, 7, 1, 43310672161657856), (9, 7, 1, 47942095282130907), (10, 7, 1, 52602280666967866), (11, 7, 1, 57294659216580132), (12, 7, 1, 62022661831379089), (13, 7, 1, 66789719411776139), (14, 7, 1, 71599262858182665), (15, 7, 1, 76454723071010067), (16, 7, 1, 81359530950669729), (17, 7, 1, 86317117397573051), (18, 7, 1, 91330913312131416), (19, 7, 1, 96404349594756227), (20, 7, 1, 101540857145858865), (21, 7, 1, 106743866865850731), (22, 7, 1, 112016809655143209), (23, 7, 1, 117363116414147699), (24, 7, 1, 122786218043275585), (25, 7, 1, 128289545442938266), (26, 7, 1, 133876529513547128), (4, 8, 1, 64174152317200002), (5, 8, 1, 64174152317200002), (6, 8, 1, 64174152317200002), (7, 8, 1, 64174152317200002), (8, 8, 1, 64174152317200002), (9, 8, 1, 69610757931745399), (10, 8, 1, 76149753752050453), (11, 8, 1, 82720942737130815), (12, 8, 1, 89327755787397867), (13, 8, 1, 95973623803263013), (14, 8, 1, 102661977685137634), (15, 8, 1, 109396248333433131), (16, 8, 1, 116179866648560889), (17, 8, 1, 123016263530932306), (18, 8, 1, 129908869880958768), (19, 8, 1, 136861116599051674), (20, 8, 1, 143876434585622407), (21, 8, 1, 150958254741082368), (22, 8, 1, 158110007965842942), (23, 8, 1, 165335125160315527), (4, 9, 1, 97685755352060073), (5, 9, 1, 97685755352060073), (6, 9, 1, 97685755352060073), (7, 9, 1, 97685755352060073), (8, 9, 1, 97685755352060073), (9, 9, 1, 97685755352060073), (10, 9, 1, 104976245703434138), (11, 9, 1, 113748325314020549), (12, 9, 1, 122556028989793651), (13, 9, 1, 131402787631164847), (14, 9, 1, 140292032138545518), (15, 9, 1, 149227193412347063), (16, 9, 1, 158211702352980870), (17, 9, 1, 167248989860858337), (18, 9, 1, 176342486836390849), (5, 10, 1, 141321603441846108), (6, 10, 1, 141321603441846108), (7, 10, 1, 141321603441846108), (8, 10, 1, 141321603441846108), (9, 10, 1, 141321603441846108), (10, 10, 1, 141321603441846108), (11, 10, 1, 150737808584861126), (2, 6, 2, 27623190123456014), (3, 6, 2, 27623190123456024), (4, 6, 2, 27623190123456038), (5, 6, 2, 27623190123456056), (6, 6, 2, 27623190123456078), (7, 6, 2, 30669818916342392), (8, 6, 2, 34270384249538497), (9, 6, 2, 37896279363998812), (10, 6, 2, 41605792835758118), (11, 6, 2, 45551367293337084), (12, 6, 2, 49532565816102747), (13, 6, 2, 53552819304466504), (14, 6, 2, 57615558658839741), (15, 6, 2, 61724214779633859), (16, 6, 2, 65882218567260240), (17, 6, 2, 70093000922130285), (18, 6, 2, 74359992744655380), (19, 6, 2, 78686624935246921), (20, 6, 2, 83076328394316295), (21, 6, 2, 87532534022274901), (22, 6, 2, 92058672719534122), (23, 6, 2, 96658175386505359), (24, 6, 2, 101334472923599998), (25, 6, 2, 106090996231229435), (26, 6, 2, 110931176209805056), (27, 6, 2, 115858443759738262), (28, 6, 2, 120876229781440435), (29, 6, 2, 125987965175322976), (3, 7, 2, 50154313677918195), (4, 7, 2, 50154313677918209), (5, 7, 2, 50154313677918227), (6, 7, 2, 50154313677918249), (7, 7, 2, 50154313677918275), (8, 7, 2, 55091621288158508), (9, 7, 2, 61190752593436830), (10, 7, 2, 67318646163079062), (11, 7, 2, 73478732897496606), (12, 7, 2, 79674443697100847), (13, 7, 2, 85909209462303183), (14, 7, 2, 92186461093515000), (15, 7, 2, 98509629491147697), (16, 7, 2, 104882145555612658), (17, 7, 2, 111307440187321282), (18, 7, 2, 117788944286684955), (19, 7, 2, 124330088754115075), (20, 7, 2, 130934304490023027), (21, 7, 2, 137605022394820212), (22, 7, 2, 144345673368918013), (23, 7, 2, 151159688312727829), (24, 7, 2, 158050498126661046), (25, 7, 2, 165021533711129062), (26, 7, 2, 172076225966543262), (3, 8, 2, 84257088753518289), (4, 8, 2, 84257088753518303), (5, 8, 2, 84257088753518321), (6, 8, 2, 84257088753518343), (7, 8, 2, 84257088753518369), (8, 8, 2, 84257088753518399), (9, 8, 2, 91338625100008031), (10, 8, 2, 100166713638630094), (11, 8, 2, 109026995342027468), (12, 8, 2, 117922901110611537), (13, 8, 2, 126857861844793704), (14, 8, 2, 135835308444985350), (15, 8, 2, 144858671811597875), (16, 8, 2, 153931382845042666), (17, 8, 2, 163056872445731120), (18, 8, 2, 172238571514074620), (19, 8, 2, 181479910950484572), (20, 8, 2, 190784321655372353), (21, 8, 2, 200155234529149367), (22, 8, 2, 209596080472226997), (23, 8, 2, 219110290385016644), (4, 9, 2, 131141267357397312), (5, 9, 2, 131141267357397330), (6, 9, 2, 131141267357397352), (7, 9, 2, 131141267357397378), (8, 9, 2, 131141267357397408), (9, 9, 2, 131141267357397442), (10, 9, 2, 140749040541511250), (11, 9, 2, 152804644458459457), (12, 9, 2, 164895872440594357), (13, 9, 2, 177026155388327356), (14, 9, 2, 189198924202069833), (15, 9, 2, 201417609782233190), (16, 9, 2, 213685643029228811), (17, 9, 2, 226006454843468097), (18, 9, 2, 238383476125362430), (4, 10, 2, 192809961806249479), (5, 10, 2, 192809961806249497), (6, 10, 2, 192809961806249519), (7, 10, 2, 192809961806249545), (8, 10, 2, 192809961806249575), (9, 10, 2, 192809961806249609), (10, 10, 2, 192809961806249647), (11, 10, 2, 205335169106454591), (3, 9, 3, 132079428398578798), (4, 9, 3, 132079428398578819), (5, 9, 3, 132079428398578846), (6, 9, 3, 132079428398578879), (7, 9, 3, 132079428398578918), (8, 9, 3, 132079428398578963), (9, 9, 3, 132079428398579014), (10, 9, 3, 141826558222718020), (11, 9, 3, 154021518779691425), (12, 9, 3, 166252103401851527), (13, 9, 3, 178521742989609728), (14, 9, 3, 190833868443377411), (15, 9, 3, 203191910663565974), (16, 9, 3, 215599300550586805), (17, 9, 3, 228059469004851302), (18, 9, 3, 240575846926770847), (4, 10, 3, 194367202904725043), (5, 10, 3, 194367202904725070), (6, 10, 3, 194367202904725103), (7, 10, 3, 194367202904725142), (8, 10, 3, 194367202904725187), (9, 10, 3, 194367202904725238), (10, 10, 3, 194367202904725295), (11, 10, 3, 207090173260948656), (30, 6, 1, 107365589748676153), (30, 6, 2, 131197080841797271), (27, 7, 1, 139550601155513571), (27, 7, 2, 179218005793315048)]

def ratT1V : Array ℕ := #[0, 320000, 266666, 258064, 246153, 222222, 177777, 128000, 96969, 80000, 68085, 58181, 56934, 52500, 44000, 33846, 31764, 24545, 22068, 16842, 13061, 11584, 9743, 7755, 6935, 5443, 4800, 3750, 3272, 2778, 2618, 2618]
def ratT1W : Array ℕ := #[0, 500000, 416666, 403225, 384615, 347222, 277777, 200000, 151515, 125000, 106382, 90909, 87125, 75000, 62000, 47692, 42352, 32727, 28275, 22105, 18775, 15161, 12051, 10816, 8548, 7341, 5937, 5000, 4303, 3734, 3397, 3397]
def singleT1W2 : Array ℕ := #[525, 525, 525, 524, 500, 498, 496, 495, 494, 493, 493, 492, 491, 490, 489, 485, 484, 483, 482, 481, 480, 478, 477, 475, 472, 456, 456, 452, 450, 450, 450, 450, 450, 447, 439, 406, 403, 402, 493, 493, 493, 492, 491, 490, 489, 485, 483, 482, 481, 479, 478, 476, 475, 472, 456, 456, 456, 450, 450, 450, 450, 450, 447, 447, 442, 408, 404, 402, 402, 402, 402, 402, 483, 483, 483, 483, 481, 479, 477, 475, 468, 456, 456, 450, 450, 450, 450, 450, 447, 440, 407, 404, 402, 402, 402, 402, 402, 396, 384, 375, 375, 375, 375, 456, 456, 456, 456, 450, 450, 450, 450, 447, 409, 404, 402, 402, 402, 402, 391, 377, 375, 375, 375, 375, 375, 375, 365, 350, 341, 341, 427, 427, 427, 427, 427, 404, 402, 402, 402, 386, 375, 375, 375, 375, 375, 362, 344, 341, 341, 341, 341, 341, 338, 323, 375, 375, 375, 375, 375, 375, 375, 375, 369, 346, 341, 341, 341, 341, 335, 314, 293, 281, 280, 264, 341, 341, 341, 341, 341, 341, 341, 341, 341, 329, 304, 281, 280, 264, 255, 301, 301, 301, 301, 301, 301, 281, 450, 450, 450, 450, 450, 450, 449, 447, 406, 402, 402, 402, 402, 386, 375, 375, 375, 375, 375, 375, 360, 344, 341, 341, 341, 341, 341, 341, 402, 402, 402, 402, 402, 402, 388, 375, 375, 375, 375, 358, 341, 341, 341, 341, 341, 331, 313, 292, 281, 280, 264, 258, 375, 375, 375, 375, 375, 375, 362, 341, 341, 341, 341, 317, 291, 281, 276, 258, 255, 243, 176, 170, 164, 331, 331, 331, 331, 331, 331, 302, 281, 264, 255, 246, 176, 170, 155, 88, 239, 239, 239, 239, 239, 239, 239, 173, 328, 328, 328, 328, 328, 328, 328, 300, 281, 264, 255, 243, 176, 167, 155, 85, 239, 239, 239, 239, 239, 239, 239, 173, 341, 329, 306, 255]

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
    (tp <= 24058 * CAP_UNIT) &&
    (16 <= v) && (25 <= w) &&
    (2119 * tp <= (v - 12) * 1000000 * CAP_UNIT) &&
    (2726 * tp <= (w - 16) * 1000000 * CAP_UNIT) &&
    (List.range 31).all fun i =>
      let ci := i + 1
      let mc := min tp (persCaps[ci]! * CAP_UNIT)
      (ratT1V[ci]! * mc <= 1000000 * v * CAP_UNIT) &&
      (ratT1W[ci]! * mc <= 1000000 * w * CAP_UNIT)

theorem t1Ratios_chk : checkT1Ratios = true := by decide +kernel

/-- 5-bucket branch-and-bound tree (`bk = 0..3` for `badR2` on `T2`, `bk = 4` for `T1` at `Δ = 18`). -/
inductive PersTree5 where
  | leaf (ci0 ci1 ci2 ci3 ci4 W_need : ℕ) : PersTree5
  | infeas (bk : ℕ) (ci : ℕ) : PersTree5
  | split (bk : ℕ) (mid : ℕ) (lo hi : PersTree5) : PersTree5
  deriving Inhabited

def cellStepCost5R (a0 a1 a2 a3 v1_lo w1_lo : ℕ) (r0 r1 r2 r3 : List (ℕ × ℕ)) (W_need r : ℕ) : ℕ :=
  let e := r - 18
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
  let e := Nat.sub r 18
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
    bif Nat.beq cc 0 then Nat.blt tot 640879284744940295
    else
      let tot' := Nat.add tot (Nat.mul step cc)
      bif Nat.ble 640879284744940295 tot' then false
      else checkPersLeaf5GoRStep step a0 a1 a2 a3 v1_lo w1_lo r0 r1 r2 r3 W_need (Nat.add r step) tot' fuel

def checkPersLeaf5GoR (a0 a1 a2 a3 v1_lo w1_lo : ℕ) (r0 r1 r2 r3 : List (ℕ × ℕ)) (W_need r tot : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    let cc := cellStepCost5R a0 a1 a2 a3 v1_lo w1_lo r0 r1 r2 r3 W_need r
    if cc == 0 then (tot < 640879284744940295)
    else checkPersLeaf5GoR a0 a1 a2 a3 v1_lo w1_lo r0 r1 r2 r3 W_need (r + 1) (tot + cc) fuel

def ubT1 (b : ℕ) : ℕ := min 27500 (b + 1)


/-- Affine lower bounds using the individual bucket's cap on the mass of each factor. -/
def affV80 : Array ℕ := #[0, 20000, 16666, 16129, 15384, 13888, 11111, 8000, 6060, 5000, 4255, 3636, 3558, 3558, 3558, 3558, 3558, 3558, 3558, 3558, 3558, 3558, 3558, 3558, 3558, 3544, 3300, 2578, 2363, 2006, 1995, 1995]
def affW80 : Array ℕ := #[0, 20000, 16666, 16129, 15384, 13888, 11111, 8000, 6060, 5000, 4255, 3636, 3558, 3558, 3558, 3558, 3558, 3558, 3558, 3558, 3558, 3558, 3558, 3558, 3558, 3558, 3480, 3125, 2830, 2489, 2391, 2391]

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
  let b4 := if isMulti then 27500 else 24058
  checkPersTree5 isMulti a0 b0 a1 b1 a2 b2 a3 b3 0 b4 tr

end Koala6978.Jet4.Subcase2bPers24BDefs
