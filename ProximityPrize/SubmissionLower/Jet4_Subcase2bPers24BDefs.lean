import ProximityPrize.SubmissionLower.Jet4_Subcase2bPers24Defs
import ProximityPrize.SubmissionLower.Jet4_PrimaryRow4_24000_6976

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 50000

namespace Koala6978.Jet4.Subcase2bPers24BDefs

open Koala6978.Jet4.Subcase2bCore Koala6978.Jet4.Subcase2bCertBase Koala6978.Jet4.Subcase2bSound
open Koala6978.Jet4.Subcase2bPers24Base Koala6978.Jet4.Subcase2bPers24Defs
open Koala6978.Jet4.Row4Bank24000 (maxOrder24000 layerNeed24000 symCount24000)
open Koala6978.Jet4.Row4Bank24000_6976 (layerNeed24000_6976)
open Koala6978.Jet4.Case2C (totalPrice78)

abbrev PERS_TARGET_24_B : ℕ := 27344
abbrev PERS_W_KILL_24_B : ℕ := 554
abbrev PERS_S1_24_B : ℕ := 60
abbrev PERS_DELTA_24_B : ℕ := 59
abbrev NEED_EFF_PERS24_B : ℕ := layerNeed24000_6976 - 6 * symCount24000

/-- Expanded `T1`-only persistent `b`-bound (`316` shapes: original `289` + `27` extra for `F ∣ G_230` on `R3`). -/
def maxPersistentB24B : ℕ → ℕ
  | 3 => 38
  | 4 => 35
  | 5 => 32
  | 6 => 29
  | 7 => 26
  | 8 => 23
  | 9 => 18
  | 10 => 11
  | _ => 0

def t1Data24B : Array (ℕ × ℕ × ℕ × ℕ) := #[(1, 3, 1, 2894130939928677), (2, 3, 1, 2894130939928677), (3, 3, 1, 2894130939928677), (4, 3, 1, 3223062207423985), (5, 3, 1, 3576410738238382), (6, 3, 1, 3944788367200624), (7, 3, 1, 4331625994722110), (8, 3, 1, 4740354521214224), (9, 3, 1, 5174404847088365), (10, 3, 1, 5637207872755920), (11, 3, 1, 6132194498628285), (12, 3, 1, 6662795625116847), (13, 3, 1, 7232442152633005), (14, 3, 1, 7844564981588143), (15, 3, 1, 8502595012393660), (16, 3, 1, 9209963145460943), (17, 3, 1, 9970100281201389), (18, 3, 1, 10786437320026382), (19, 3, 1, 11662405162347324), (20, 3, 1, 12601434708575598), (21, 3, 1, 13606956859122604), (22, 3, 1, 14682402514399725), (23, 3, 1, 15831202574818364), (24, 3, 1, 17056787940789901), (25, 3, 1, 18362589512725739), (26, 3, 1, 19752038191037261), (27, 3, 1, 21228564876135867), (28, 3, 1, 22795600468432940), (29, 3, 1, 24456575868339883), (30, 3, 1, 26214921976268076), (31, 3, 1, 28074069692628922), (32, 3, 1, 30037449917833805), (33, 3, 1, 32108493552294122), (34, 3, 1, 34290631496421260), (35, 3, 1, 36587294650626618), (36, 3, 1, 39001913915321580), (37, 3, 1, 41537920190917545), (38, 3, 1, 44198744377825899), (2, 4, 1, 6072128826965224), (3, 4, 1, 6072128826965224), (4, 4, 1, 6072128826965224), (5, 4, 1, 6776025272307856), (6, 4, 1, 7563315585538251), (7, 4, 1, 8369065897327890), (8, 4, 1, 9196707108088157), (9, 4, 1, 10049670118230452), (10, 4, 1, 10931385828166159), (11, 4, 1, 11845285138306679), (12, 4, 1, 12794798949063393), (13, 4, 1, 13783358160847705), (14, 4, 1, 14814393674070995), (15, 4, 1, 15891336389144667), (16, 4, 1, 17017617206480102), (17, 4, 1, 18196667026488700), (18, 4, 1, 19431916749581847), (19, 4, 1, 20726797276170942), (20, 4, 1, 22084739506667369), (21, 4, 1, 23509174341482528), (22, 4, 1, 25003532681027803), (23, 4, 1, 26571245425714595), (24, 4, 1, 28215743475954285), (25, 4, 1, 29940457732158277), (26, 4, 1, 31748819094737951), (27, 4, 1, 33644258464104711), (28, 4, 1, 35630206740669938), (29, 4, 1, 37710094824845033), (30, 4, 1, 39887353617041379), (31, 4, 1, 42165414017670378), (32, 4, 1, 44547706927143413), (33, 4, 1, 47037663245871885), (34, 4, 1, 49638713874267175), (35, 4, 1, 52354289712740687), (2, 5, 1, 11452083236369462), (3, 5, 1, 11452083236369462), (4, 5, 1, 11452083236369462), (5, 5, 1, 11452083236369462), (6, 5, 1, 12649540551538207), (7, 5, 1, 14036366912851380), (8, 5, 1, 15596041073709136), (9, 5, 1, 17289588770981427), (10, 5, 1, 19011896191761243), (11, 5, 1, 20766394236459983), (12, 5, 1, 22556513805489031), (13, 5, 1, 24385685799259787), (14, 5, 1, 26257341118183636), (15, 5, 1, 28174910662671975), (16, 5, 1, 30141825333136191), (17, 5, 1, 32161516029987683), (18, 5, 1, 34237413653637835), (19, 5, 1, 36372949104498047), (20, 5, 1, 38571553282979703), (21, 5, 1, 40836657089494204), (22, 5, 1, 43171691424452931), (23, 5, 1, 45580087188267287), (24, 5, 1, 48065275281348655), (25, 5, 1, 50630686604108435), (26, 5, 1, 53279752056958011), (27, 5, 1, 56015902540308783), (28, 5, 1, 58842568954572135), (29, 5, 1, 61763182200159467), (30, 5, 1, 64781173177482163), (31, 5, 1, 67899972786951623), (32, 5, 1, 71123011928979231), (3, 6, 1, 21111072138033388), (4, 6, 1, 21111072138033388), (5, 6, 1, 21111072138033388), (6, 6, 1, 21111072138033388), (7, 6, 1, 23441786483257382), (8, 6, 1, 26234382104564292), (9, 6, 1, 29052306548967342), (10, 6, 1, 31898990716877917), (11, 6, 1, 34777865508707415), (12, 6, 1, 37692361824867221), (13, 6, 1, 40645910565768735), (14, 6, 1, 43641942631823341), (15, 6, 1, 46683888923442439), (16, 6, 1, 49775180341037413), (17, 6, 1, 52919247785019663), (18, 6, 1, 56119522155800573), (19, 6, 1, 59379434353791543), (20, 6, 1, 62702415279403957), (21, 6, 1, 66091895833049215), (22, 6, 1, 69551306915138701), (23, 6, 1, 73084079426083815), (24, 6, 1, 76693644266295941), (25, 6, 1, 80383432336186480), (26, 6, 1, 84156874536166814), (27, 6, 1, 88017401766648344), (28, 6, 1, 91968444928042454), (29, 6, 1, 96013434920760544), (3, 7, 1, 36910557947575004), (4, 7, 1, 36910557947575004), (5, 7, 1, 36910557947575004), (6, 7, 1, 36910557947575004), (7, 7, 1, 36910557947575004), (8, 7, 1, 40436427144650088), (9, 7, 1, 44672041794503160), (10, 7, 1, 48936416167863756), (11, 7, 1, 53232981165143276), (12, 7, 1, 57565167686753104), (13, 7, 1, 61936406633104640), (14, 7, 1, 66350128904609269), (15, 7, 1, 70809765401678389), (16, 7, 1, 75318747024723385), (17, 7, 1, 79880504674155657), (18, 7, 1, 84498469250386589), (19, 7, 1, 89176071653827581), (20, 7, 1, 93916742784890017), (21, 7, 1, 98723913543985297), (22, 7, 1, 103601014831524806), (23, 7, 1, 108551477547919942), (24, 7, 1, 113578732593582090), (25, 7, 1, 118686210868922650), (26, 7, 1, 123877343274353006), (4, 8, 1, 59508746708967692), (5, 8, 1, 59508746708967692), (6, 8, 1, 59508746708967692), (7, 8, 1, 59508746708967692), (8, 8, 1, 59508746708967692), (9, 8, 1, 64477628625943394), (10, 8, 1, 70453006663073277), (11, 8, 1, 76460575324122083), (12, 8, 1, 82503765509501197), (13, 8, 1, 88586008119622019), (14, 8, 1, 94710734054895933), (15, 8, 1, 100881374215734339), (16, 8, 1, 107101359502548621), (17, 8, 1, 113374120815750179), (18, 8, 1, 119703089055750398), (19, 8, 1, 126091695122960676), (20, 8, 1, 132543369917792398), (21, 8, 1, 139061544340656965), (22, 8, 1, 145649649291965759), (23, 8, 1, 152311115672130181), (4, 9, 1, 90117843815935163), (5, 9, 1, 90117843815935163), (6, 9, 1, 90117843815935163), (7, 9, 1, 90117843815935163), (8, 9, 1, 90117843815935163), (9, 9, 1, 90117843815935163), (10, 9, 1, 96777596320860995), (11, 9, 1, 104789482103998351), (12, 9, 1, 112836989411466015), (13, 9, 1, 120923549143675387), (14, 9, 1, 129052592201037852), (15, 9, 1, 137227549483964809), (16, 9, 1, 145451851892867641), (17, 9, 1, 153728930328157749), (18, 9, 1, 162062215690246517), (5, 10, 1, 129950054662201107), (6, 10, 1, 129950054662201107), (7, 10, 1, 129950054662201107), (8, 10, 1, 129950054662201107), (9, 10, 1, 129950054662201107), (10, 10, 1, 129950054662201107), (11, 10, 1, 138548535623126598), (2, 6, 2, 25404639083333097), (3, 6, 2, 25404639083333107), (4, 6, 2, 25404639083333121), (5, 6, 2, 25404639083333139), (6, 6, 2, 25404639083333161), (7, 6, 2, 28338955455731788), (8, 6, 2, 31881812027658647), (9, 6, 2, 35449997422681651), (10, 6, 2, 39046942541212182), (11, 6, 2, 42676078283661641), (12, 6, 2, 46340835550441412), (13, 6, 2, 50044645241962895), (14, 6, 2, 53790938258637474), (15, 6, 2, 57583145500876549), (16, 6, 2, 61424697869091504), (17, 6, 2, 65319026263693740), (18, 6, 2, 69269561585094639), (19, 6, 2, 73279734733705602), (20, 6, 2, 77352976609938012), (21, 6, 2, 81492718114203272), (22, 6, 2, 85702390146912763), (23, 6, 2, 89985423608477886), (24, 6, 2, 94345249399310025), (25, 6, 2, 98785298419820581), (26, 6, 2, 103309001570420936), (27, 6, 2, 107919789751522491), (28, 6, 2, 112621093863536629), (29, 6, 2, 117416344806874753), (3, 7, 2, 46916946608181387), (4, 7, 2, 46916946608181401), (5, 7, 2, 46916946608181419), (6, 7, 2, 46916946608181441), (7, 7, 2, 46916946608181467), (8, 7, 2, 51454533902290574), (9, 7, 2, 57044067603871480), (10, 7, 2, 62662361028959915), (11, 7, 2, 68312845077967277), (12, 7, 2, 73998950651304952), (13, 7, 2, 79724108649384339), (14, 7, 2, 85491749972616821), (15, 7, 2, 91305305521413800), (16, 7, 2, 97168206196186658), (17, 7, 2, 103083882897346797), (18, 7, 2, 109055766525305599), (19, 7, 2, 115087287980474466), (20, 7, 2, 121181878163264780), (21, 7, 2, 127342967974087943), (22, 7, 2, 133573988313355338), (23, 7, 2, 139878370081478364), (24, 7, 2, 146259544178868407), (25, 7, 2, 152720941505936865), (26, 7, 2, 159265992963095124), (3, 8, 2, 78196501654009159), (4, 8, 2, 78196501654009173), (5, 8, 2, 78196501654009191), (6, 8, 2, 78196501654009213), (7, 8, 2, 78196501654009239), (8, 8, 2, 78196501654009269), (9, 8, 2, 84684539641385181), (10, 8, 2, 92765702128383566), (11, 8, 2, 100879055239300878), (12, 8, 2, 109028029874548503), (13, 8, 2, 117216056934537840), (14, 8, 2, 125446567319680272), (15, 8, 2, 133722991930387201), (16, 8, 2, 142048761667070010), (17, 8, 2, 150427307430140098), (18, 8, 2, 158862060120008851), (19, 8, 2, 167356450637087668), (20, 8, 2, 175913909881787932), (21, 8, 2, 184537868754521045), (22, 8, 2, 193231758155698389), (23, 8, 2, 201999008985731366), (4, 9, 2, 121119730583095718), (5, 9, 2, 121119730583095736), (6, 9, 2, 121119730583095758), (7, 9, 2, 121119730583095784), (8, 9, 2, 121119730583095814), (9, 9, 2, 121119730583095848), (10, 9, 2, 129915855534539343), (11, 9, 2, 140944054961963118), (12, 9, 2, 152007875913717204), (13, 9, 2, 163110749290213003), (14, 9, 2, 174256105991861898), (15, 9, 2, 185447376919075288), (16, 9, 2, 196687992972264559), (17, 9, 2, 207981385051841110), (18, 9, 2, 219330984058216324), (4, 10, 2, 177521233760742442), (5, 10, 2, 177521233760742460), (6, 10, 2, 177521233760742482), (7, 10, 2, 177521233760742508), (8, 10, 2, 177521233760742538), (9, 10, 2, 177521233760742572), (10, 10, 2, 177521233760742610), (11, 10, 2, 188983081947054479), (3, 9, 3, 122168361158309492), (4, 9, 3, 122168361158309513), (5, 9, 3, 122168361158309540), (6, 9, 3, 122168361158309573), (7, 9, 3, 122168361158309612), (8, 9, 3, 122168361158309657), (9, 9, 3, 122168361158309708), (10, 9, 3, 131108902451258784), (11, 9, 3, 142281518220188143), (12, 9, 3, 153489755513447816), (13, 9, 3, 164737045231449203), (14, 9, 3, 176026818274603687), (15, 9, 3, 187362505543322670), (16, 9, 3, 198747537938017535), (17, 9, 3, 210185346359099682), (18, 9, 3, 221679361706980495), (4, 10, 3, 179279681049819689), (5, 10, 3, 179279681049819716), (6, 10, 3, 179279681049819749), (7, 10, 3, 179279681049819788), (8, 10, 3, 179279681049819833), (9, 10, 3, 179279681049819884), (10, 10, 3, 179279681049819941), (11, 10, 3, 190945363940445327)]

def ratT1V : Array ℕ := #[0, 320000, 266666, 258064, 246153, 222222, 177777, 128000, 96969, 80000, 68085, 58181, 55284, 53234, 44000, 36231, 31764, 24545, 22068, 16842, 13061, 12258, 9743, 8099, 6935, 5498, 4800, 3929, 3272, 2952, 2841, 2841]
def ratT1W : Array ℕ := #[0, 500000, 416666, 403225, 384615, 347222, 277777, 200000, 151515, 125000, 106382, 90909, 86381, 76049, 62000, 51052, 42352, 32727, 28965, 22105, 19183, 15161, 12733, 10816, 8906, 7341, 6400, 5000, 4363, 3846, 3693, 3693]
def singleT1W2 : Array ℕ := #[500, 500, 500, 498, 497, 496, 495, 494, 494, 493, 492, 492, 491, 490, 489, 489, 488, 487, 485, 484, 483, 482, 480, 479, 477, 475, 472, 457, 437, 437, 437, 430, 417, 413, 413, 413, 410, 402, 492, 492, 492, 492, 491, 490, 489, 487, 486, 485, 484, 483, 482, 480, 479, 477, 476, 474, 468, 445, 437, 437, 437, 430, 421, 413, 413, 413, 413, 407, 402, 402, 402, 402, 486, 486, 486, 486, 484, 483, 481, 478, 476, 474, 461, 437, 437, 437, 430, 417, 413, 413, 413, 413, 402, 402, 402, 402, 402, 402, 402, 395, 380, 375, 375, 473, 473, 473, 473, 446, 437, 437, 417, 413, 413, 413, 402, 402, 402, 402, 402, 400, 389, 375, 375, 375, 375, 375, 375, 375, 365, 350, 413, 413, 413, 413, 413, 413, 402, 402, 402, 402, 391, 375, 375, 375, 375, 375, 375, 358, 343, 341, 341, 341, 341, 341, 400, 400, 400, 400, 400, 380, 375, 375, 375, 375, 356, 341, 341, 341, 341, 341, 331, 313, 293, 281, 371, 371, 371, 371, 371, 371, 349, 341, 341, 341, 341, 319, 293, 281, 278, 338, 338, 338, 338, 338, 338, 314, 437, 437, 437, 437, 437, 437, 417, 413, 413, 404, 402, 402, 402, 402, 395, 378, 375, 375, 375, 375, 375, 371, 357, 343, 341, 341, 341, 341, 402, 402, 402, 402, 402, 402, 402, 389, 375, 375, 375, 375, 369, 347, 341, 341, 341, 341, 341, 328, 310, 292, 281, 281, 375, 375, 375, 375, 375, 375, 375, 363, 341, 341, 341, 341, 328, 304, 281, 281, 274, 266, 258, 249, 240, 341, 341, 341, 341, 341, 341, 338, 306, 281, 277, 268, 257, 246, 233, 219, 265, 265, 265, 265, 265, 265, 265, 254, 341, 341, 341, 341, 341, 341, 341, 336, 304, 281, 276, 266, 255, 243, 230, 215, 263, 263, 263, 263, 263, 263, 263, 252]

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
  (t1Data24B.size == 316) &&
  t1Data24B.toList.all fun e =>
    let (b, j, t, tp) := e
    persData24.toList.any (fun p => p.1 == b && p.2.1 == j && p.2.2.1 == t && p.2.2.2.1 <= tp) ||
    ((totalPrice78FastPers 0 b j t <= tp) && (totalPrice78FastPers 1 b j t <= tp) &&
     (totalPrice78FastPers 2 b j t <= tp) && (totalPrice78FastPers 3 b j t <= tp))

theorem t1Data24B_sz : t1Data24B.size = 316 := by decide +kernel
theorem t1Data24B_cov_chk : checkT1Data24BCov = true := by decide +kernel
theorem t1Data24B_tp_chk : checkT1Data24BTp = true := by decide +kernel

def checkT1Ratios : Bool :=
  (ratT1V.size == 32) && (ratT1W.size == 32) && (singleT1W2.size == 316) &&
  t1Data24B.toList.all fun e =>
    let (b, j, t, tp) := e
    let v := b + 5 * j
    let w := b + 5 * j + 9 * t
    (capW8000 w * CAP_UNIT <= tp) &&
    (tp <= 22168 * CAP_UNIT) &&
    (16 <= v) && (25 <= w) &&
    (2300 * tp <= (v - 12) * 1000000 * CAP_UNIT) &&
    (2963 * tp <= (w - 16) * 1000000 * CAP_UNIT) &&
    (List.range 31).all fun i =>
      let ci := i + 1
      let mc := min tp (persCaps[ci]! * CAP_UNIT)
      (ratT1V[ci]! * mc <= 1000000 * v * CAP_UNIT) &&
      (ratT1W[ci]! * mc <= 1000000 * w * CAP_UNIT)

theorem t1Ratios_chk : checkT1Ratios = true := by decide +kernel

/-- 5-bucket branch-and-bound tree (`bk = 0..3` for `badR2` on `T2`, `bk = 4` for `T1` at `Δ = 59`). -/
inductive PersTree5 where
  | leaf (ci0 ci1 ci2 ci3 ci4 W_need : ℕ) : PersTree5
  | infeas (bk : ℕ) (ci : ℕ) : PersTree5
  | split (bk : ℕ) (mid : ℕ) (lo hi : PersTree5) : PersTree5
  deriving Inhabited

def cellStepCost5R (a0 a1 a2 a3 v1_lo w1_lo : ℕ) (r0 r1 r2 r3 : List (ℕ × ℕ)) (W_need r : ℕ) : ℕ :=
  let e := r - 59
  let eV0 := if a0 == 0 then 0 else (a0 * evalBucketRVGo r false 0 r0) / 1000000
  let eV1 := if a1 == 0 then 0 else (a1 * evalBucketRVGo r false 0 r1) / 1000000
  let eV2 := if a2 == 0 then 0 else (a2 * evalBucketRVGo r false 0 r2) / 1000000
  let eV3 := if a3 == 0 then 0 else (a3 * evalBucketRVGo r false 0 r3) / 1000000
  let eV := e * v1_lo + eV0 + eV1 + eV2 + eV3
  let vidx := eV / PERS24_VSTEP
  let Lw_q := if W_need == 0 then 0 else if r == 1 then W_need else (r * W_need + 1) / 2
  let widx_q := min (Lw_q / PERS24_WSTEP) (PERS24_NW - 1)
  let c1 := if PERS24_NV <= vidx then 0 else boxMaxVW24Get vidx widx_q
  let Lw_tot := e * w1_lo + Lw_q
  let c2 :=
    if Lw_tot == 0 then S4_24000
    else if B_MAX24000 + 5 * J_MAX24000 + 9 * T_MAX24000 < Lw_tot then 0
    else S4_24000 - (wSubPers24Get (min (Lw_tot / PERS24_WSTEP) (PERS24_NW - 1))).2.2.2
  min c1 c2

def cellStepCost5 (a0 a1 a2 a3 v1_lo w1_lo ci0 ci1 ci2 ci3 W_need r : ℕ) : ℕ :=
  cellStepCost5R a0 a1 a2 a3 v1_lo w1_lo (mrlEnvGet 0 ci0) (mrlEnvGet 1 ci1) (mrlEnvGet 2 ci2) (mrlEnvGet 3 ci3) W_need r

def cellStepCost5RFast (a0 a1 a2 a3 v1_lo w1_lo : ℕ) (r0 r1 r2 r3 : List (ℕ × ℕ)) (W_need r : ℕ) : ℕ :=
  let e := Nat.sub r 59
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
  let Lw_tot := Nat.add (Nat.mul e w1_lo) Lw_q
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
    bif Nat.beq cc 0 then Nat.blt tot 688041626617453382
    else
      let tot' := Nat.add tot (Nat.mul step cc)
      bif Nat.ble 688041626617453382 tot' then false
      else checkPersLeaf5GoRStep step a0 a1 a2 a3 v1_lo w1_lo r0 r1 r2 r3 W_need (Nat.add r step) tot' fuel

def checkPersLeaf5GoR (a0 a1 a2 a3 v1_lo w1_lo : ℕ) (r0 r1 r2 r3 : List (ℕ × ℕ)) (W_need r tot : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    let cc := cellStepCost5R a0 a1 a2 a3 v1_lo w1_lo r0 r1 r2 r3 W_need r
    if cc == 0 then (tot < 688041626617453382)
    else checkPersLeaf5GoR a0 a1 a2 a3 v1_lo w1_lo r0 r1 r2 r3 W_need (r + 1) (tot + cc) fuel

def ubT1 (b : ℕ) : ℕ := min 27500 (b + 1)

def t1VLo (isMulti : Bool) (a4 ci4 : ℕ) : ℕ :=
  let vRat := (a4 * ratT1V[ci4]!) / 1000000
  if isMulti then max 32 (max (24 + (a4 * 2300) / 1000000) vRat)
  else max 16 (max (12 + (a4 * 2300) / 1000000) vRat)

def t1WLo (isMulti : Bool) (a4 ci4 : ℕ) : ℕ :=
  let wRat := (a4 * ratT1W[ci4]!) / 1000000
  if isMulti then max 50 (max (32 + (a4 * 2963) / 1000000) wRat)
  else max 25 (max (16 + (a4 * 2963) / 1000000) wRat)

def checkPersLeaf5 (isMulti : Bool) (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 ci0 ci1 ci2 ci3 ci4 W_need : ℕ) : Bool :=
  let ub0 := bUb b0; let ub1 := bUb b1; let ub2 := bUb b2; let ub3 := bUb b3; let ub4 := ubT1 b4
  let sumUb := ub0 + ub1 + ub2 + ub3 + ub4
  (ci0 < 32) && (ci1 < 32) && (ci2 < 32) && (ci3 < 32) && (1 <= ci4) && (ci4 < 32) &&
  (b0 == 0 || 1 <= ci0) && (b1 == 0 || 1 <= ci1) && (b2 == 0 || 1 <= ci2) && (b3 == 0 || 1 <= ci3) &&
  (ub0 <= persCaps[ci0]!) && (ub1 <= persCaps[ci1]!) && (ub2 <= persCaps[ci2]!) && (ub3 <= persCaps[ci3]!) &&
  (ub4 <= persCaps[ci4]!) &&
  (W_need == 0 || (W_need <= 554 && sumUb < 27344 && capW8000 (W_need - 1) <= 27344 - sumUb)) &&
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
  let b4 := if isMulti then 27500 else 22168
  checkPersTree5 isMulti a0 b0 a1 b1 a2 b2 a3 b3 0 b4 tr

end Koala6978.Jet4.Subcase2bPers24BDefs
