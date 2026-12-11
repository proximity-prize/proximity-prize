import ProximityPrize.SubmissionBinaryLower.BetaKernelSparseCore6410
import ProximityPrize.SubmissionBinaryLower.BetaKernelPureRegularRows
import ProximityPrize.SubmissionBinaryLower.BetaMarked6410

set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel6410.PureRegular

open BetaKernel6410 BetaKernel.Table.pureRegular

def baseRows : Array BetaKernel6410.Row := #[
  ⟨[(0, 1), (14, -1), (15, -1), (16, -1), (17, -1)], false⟩,
  ⟨[(14, -1), (15, -1), (16, -1), (17, -1), (32, 1), (33, 1), (34, 1), (42, 1)], false⟩,
  ⟨[(16, -1), (33, 1)], false⟩,
  ⟨[(17, -1), (34, 1)], false⟩,
  ⟨[(0, 10485745), (24, -2097152), (25, -1048576), (26, 1048576), (27, 10485760), (30, 8388608), (31, 4194304), (62, -4194304)], false⟩,
  ⟨[(17, -1)], false⟩,
  ⟨[(19, -1)], false⟩,
  ⟨[(25, -1)], false⟩,
  ⟨[(42, -1)], false⟩,
  ⟨[(3, 1), (14, -2097152)], true⟩,
  ⟨[(4, 1), (15, -2097152)], true⟩,
  ⟨[(1, 1), (62, -1048575)], true⟩,
  ⟨[(0, -1071573), (1, 1), (19, 2097152), (20, -2097152), (21, -6291456), (22, -10485760)], false⟩,
  ⟨[(2, 1), (25, -2097152)], false⟩,
  ⟨[(0, 57671610), (1, -19), (2, 15), (3, -14), (4, -10), (5, -10), (6, -10), (14, 8388608), (15, 8388608), (16, 33554432), (17, 71303168), (20, 10485760), (21, 31457280), (22, 52428800), (32, -6291456), (33, -10485760), (34, -10485760)], false⟩,
  ⟨[(0, 5242874), (1, -1)], false⟩,
  ⟨[(0, 5242874), (1, -1), (2, 1)], false⟩,
  ⟨[(3, -1)], false⟩,
  ⟨[(5, -1)], false⟩,
  ⟨[(6, -1)], false⟩,
  ⟨[(0, -44620), (5, 3), (6, 1)], false⟩,
  ⟨[(3, -1), (4, -1), (7, 1)], true⟩,
  ⟨[(0, 5242874), (1, -1), (8, 1)], true⟩,
  ⟨[(0, -1048576), (7, 4), (8, 3)], false⟩,
  ⟨[(9, 1)], true⟩,
  ⟨[(10, 1), (25, -2097152)], true⟩,
  ⟨[(0, 2097152), (11, 1), (26, -2097152)], true⟩,
  ⟨[(12, 1), (23, -5242880), (24, -2097152), (30, -2097152), (31, 4194304)], true⟩,
  ⟨[(10, -1), (11, -1), (12, 2)], true⟩,
  ⟨[(0, 2097152), (13, 1), (23, -1048576), (27, -2097152), (30, -2097152)], true⟩,
  ⟨[(3, -4), (5, 27), (7, -9), (10, 3), (13, -10)], false⟩
]

def totRow0 : BetaKernel6410.Row := ⟨[(0, 179266549), (3, -400), (4, -400), (5, 8000), (6, -400)], false⟩
def totRow1 : BetaKernel6410.Row := ⟨[(0, 184509424), (1, -1), (3, -400), (4, -400), (5, 8000), (6, -400)], false⟩
def totRow2 : BetaKernel6410.Row := ⟨[(0, -662049278740993773156692), (1, 120021860708075148), (3, 328238243242244196), (4, 164112025682499396), (5, -114315675511027596), (6, 204892383400)], false⟩
def totRow3 : BetaKernel6410.Row := ⟨[(0, -662046329613646343741580), (1, 120021852466475867), (3, 328238458277671790), (4, 164112251988022190), (5, -114302240653002784), (6, 442467012800)], false⟩
def totRow4 : BetaKernel6410.Row := ⟨[(0, -1324098557040618739821780), (1, 240043721336134769), (3, 656476486265661190), (4, 328224051255589990), (5, -228631350945844388), (6, 409784766800)], false⟩
def totRow5 : BetaKernel6410.Row := ⟨[(0, -1324092658785923880991556), (1, 240043704852936207), (3, 656476916336516378), (4, 328224503866635578), (5, -228604481229794764), (6, 884934025600)], false⟩
def shearRow : BetaKernel6410.Row := ⟨[(0, -250639921530), (2, -144269), (3, 2028101), (4, 1013974), (5, -1058704), (6, 33), (8, 1000000)], false⟩
def shearRoomS : BetaKernel6410.Row := ⟨[(0, 2188624500), (2, -6200), (3, -5000), (4, -5000), (6, -5000)], false⟩
def shearRoomC : BetaKernel6410.Row := ⟨[(0, 2188624501), (2, -6199), (3, -5000), (4, -5000), (6, -5000), (8, -1)], false⟩

private theorem leaf_0_0 (x : ℕ → ℚ) (hx : x 0 = 1)
    (hb : Satisfies baseRows x) (ht : totRow0.Holds x) (hs : shearRow.Holds x) : False := by
  apply positive_constant x hx 31709416087863 (by decide)
  exact checked_nonpos x (baseRows ++ #[totRow0] ++ #[shearRow]) [(15, 171146200), (16, 28853800), (17, 202825400), (18, 4452519800), (20, 202788200), (22, -200000000), (31, 506987), (32, 200)] [(0, 31709416087863)]
    ((hb.append (Satisfies.singleton ht)).append (Satisfies.singleton hs)) (by decide +kernel)

private theorem leaf_0_1 (x : ℕ → ℚ) (hx : x 0 = 1)
    (hb : Satisfies baseRows x) (ht : totRow1.Holds x) (hs : shearRow.Holds x) : False := by
  apply positive_constant x hx 31709416594850 (by decide)
  exact checked_nonpos x (baseRows ++ #[totRow1] ++ #[shearRow]) [(15, 170639213), (16, 28853800), (17, 202825400), (18, 4452519800), (20, 202788200), (22, -200000000), (31, 506987), (32, 200)] [(0, 31709416594850)]
    ((hb.append (Satisfies.singleton ht)).append (Satisfies.singleton hs)) (by decide +kernel)

private theorem leaf_0_2 (x : ℕ → ℚ) (hx : x 0 = 1)
    (hb : Satisfies baseRows x) (ht : totRow2.Holds x) (hs : shearRow.Holds x) : False := by
  apply positive_constant x hx 392572662904320246729883610908006 (by decide)
  exact checked_nonpos x (baseRows ++ #[totRow2] ++ #[shearRow]) [(4, 22236594985878359243779383300), (7, 4860650724438627709211212045615104), (11, -88946464769472422754329296896), (13, 8800558614479903561207770623), (17, 55604125005394908040827831309), (18, 208995168841555956822874824390), (19, 2060740576017259478541211), (21, 100064677436452616597007224850), (22, -61001037052172702113467000000), (25, -22236594985878359243779383300), (26, 11118297492939179621889691650), (27, -22236594985878359243779383300), (28, 11118297492939179621889691650), (29, 111182974929391796218896916500), (30, 11118297492939179621889691650), (31, 232836147952), (32, 61001037052172702113467)] [(0, 392572662904320246729883610908006)]
    ((hb.append (Satisfies.singleton ht)).append (Satisfies.singleton hs)) (by decide +kernel)

private theorem leaf_0_3 (x : ℕ → ℚ) (hx : x 0 = 1)
    (hb : Satisfies baseRows x) (ht : totRow3.Holds x) (hs : shearRow.Holds x) : False := by
  apply positive_constant x hx 54241992353000366682707362325390 (by decide)
  exact checked_nonpos x (baseRows ++ #[totRow3] ++ #[shearRow]) [(4, 3067133519501217068731715700), (7, 670431759593278275701685574696960), (11, -12268545778201876600385961984), (13, 1213879984737029034309740995), (17, 7669569288421402424190799385), (18, 28827508252459143130748300462), (19, 291872115992438903240815), (21, 13802100837755476809292720650), (22, -8414004288773257139855000000), (25, -3067133519501217068731715700), (26, 1533566759750608534365857850), (27, -3067133519501217068731715700), (28, 1533566759750608534365857850), (29, 15335667597506085343658578500), (30, 1533566759750608534365857850), (31, 32115330752), (32, 8414004288773257139855)] [(0, 54241992353000366682707362325390)]
    ((hb.append (Satisfies.singleton ht)).append (Satisfies.singleton hs)) (by decide +kernel)

private theorem leaf_0_4 (x : ℕ → ℚ) (hx : x 0 = 1)
    (hb : Satisfies baseRows x) (ht : totRow4.Holds x) (hs : shearRow.Holds x) : False := by
  apply positive_constant x hx 3140581302185282923285977334699010 (by decide)
  exact checked_nonpos x (baseRows ++ #[totRow4] ++ #[shearRow]) [(4, 177892759827729668239634117100), (7, 38885205782546956243260537296650240), (11, -711571717918590332991126372352), (13, 70404468892371420078650496805), (17, 444832999894882422950559261215), (18, 1671961350175130123127857770466), (19, 16485924602770064144853785), (21, 800517419224783507078353526950), (22, -488008296254714596196345000000), (25, -177892759827729668239634117100), (26, 88946379913864834119817058550), (27, -177892759827729668239634117100), (28, 88946379913864834119817058550), (29, 889463799138648341198170585500), (30, 88946379913864834119817058550), (31, 931344591808), (32, 488008296254714596196345)] [(0, 3140581302185282923285977334699010)]
    ((hb.append (Satisfies.singleton ht)).append (Satisfies.singleton hs)) (by decide +kernel)

private theorem leaf_0_5 (x : ℕ → ℚ) (hx : x 0 = 1)
    (hb : Satisfies baseRows x) (ht : totRow5.Holds x) (hs : shearRow.Holds x) : False := by
  apply positive_constant x hx 3146035555424742217043935462307582 (by decide)
  exact checked_nonpos x (baseRows ++ #[totRow5] ++ #[shearRow]) [(4, 177893744071773384275838561300), (7, 38885042043448074560268604264153088), (11, -711575654898519793778877792256), (13, 70405039091279875578953309531), (17, 444835018580164499227002975073), (18, 1671995478085312770128260602142), (19, 16928582722193444704491367), (21, 800521848322980229241273525850), (22, -488012248586181893400199000000), (25, -177893744071773384275838561300), (26, 88946872035886692137919280650), (27, -177893744071773384275838561300), (28, 88946872035886692137919280650), (29, 889468720358866921379192806500), (30, 88946872035886692137919280650), (31, 931344591808), (32, 488012248586181893400199)] [(0, 3146035555424742217043935462307582)]
    ((hb.append (Satisfies.singleton ht)).append (Satisfies.singleton hs)) (by decide +kernel)

private theorem leaf_1_0 (x : ℕ → ℚ) (hx : x 0 = 1)
    (hb : Satisfies baseRows x) (ht : totRow0.Holds x) (hs : shearRoomS.Holds x) : False := by
  apply positive_constant x hx 6700313501 (by decide)
  exact checked_nonpos x (baseRows ++ #[totRow0] ++ #[shearRoomS]) [(16, 37200), (18, 540800), (20, 49600), (21, -49600), (22, -37200), (23, 12400), (31, 49), (32, 6)] [(0, 6700313501)]
    ((hb.append (Satisfies.singleton ht)).append (Satisfies.singleton hs)) (by decide +kernel)

private theorem leaf_1_1 (x : ℕ → ℚ) (hx : x 0 = 1)
    (hb : Satisfies baseRows x) (ht : totRow1.Holds x) (hs : shearRoomS.Holds x) : False := by
  apply positive_constant x hx 334360873000 (by decide)
  exact checked_nonpos x (baseRows ++ #[totRow1] ++ #[shearRoomS]) [(16, 1853800), (18, 27025000), (20, 2475000), (21, -2475000), (22, -1856250), (23, 618750), (31, 2450), (32, 299)] [(0, 334360873000)]
    ((hb.append (Satisfies.singleton ht)).append (Satisfies.singleton hs)) (by decide +kernel)

private theorem leaf_1_2 (x : ℕ → ℚ) (hx : x 0 = 1)
    (hb : Satisfies baseRows x) (ht : totRow2.Holds x) (hs : shearRoomS.Holds x) : False := by
  apply positive_constant x hx 120991582963356927104356100 (by decide)
  exact checked_nonpos x (baseRows ++ #[totRow2] ++ #[shearRoomS]) [(0, 802376963431216039801651200), (1, 218830080935786192673177600), (2, 145886720623857461782118400), (3, 145886720623857461782118400), (5, 1312980485614717156039065600), (6, 364716801559643654455296000), (8, 218830080935786192673177600), (9, -347821046409267096000), (10, -347821046409267096000), (12, 173910523204633548000), (14, 34782104640926709600), (16, 803285537638833906600), (17, 1625228420203549761600), (18, 2672428523100625830000), (20, 1416381027084479861000), (31, 10750), (32, 213712436653666863)] [(0, 120991582963356927104356100)]
    ((hb.append (Satisfies.singleton ht)).append (Satisfies.singleton hs)) (by decide +kernel)

private theorem leaf_1_3 (x : ℕ → ℚ) (hx : x 0 = 1)
    (hb : Satisfies baseRows x) (ht : totRow3.Holds x) (hs : shearRoomS.Holds x) : False := by
  apply positive_constant x hx 48409252188815524212061000 (by decide)
  exact checked_nonpos x (baseRows ++ #[totRow3] ++ #[shearRoomS]) [(0, 320951895976972782875443200), (1, 87532335266447122602393600), (2, 58354890177631415068262400), (3, 58354890177631415068262400), (5, 525194011598682735614361600), (6, 145887225444078537670656000), (8, 87532335266447122602393600), (9, -139128899997786081000), (10, -139128899997786081000), (12, 69564449998893040500), (14, 13912889999778608100), (16, 321313505608945714700), (17, 650091127046378847600), (18, 1069027108021964835800), (20, 566551880942554296000), (31, 4300), (32, 85484976710584651)] [(0, 48409252188815524212061000)]
    ((hb.append (Satisfies.singleton ht)).append (Satisfies.singleton hs)) (by decide +kernel)

private theorem leaf_1_4 (x : ℕ → ℚ) (hx : x 0 = 1)
    (hb : Satisfies baseRows x) (ht : totRow4.Holds x) (hs : shearRoomS.Holds x) : False := by
  apply positive_constant x hx 290379799015228859663885200 (by decide)
  exact checked_nonpos x (baseRows ++ #[totRow4] ++ #[shearRoomS]) [(0, 1925704711593016693463449600), (1, 525192194070822734580940800), (2, 350128129380548489720627200), (3, 350128129380548489720627200), (5, 3151153164424936407485644800), (6, 875320323451371224301568000), (8, 525192194070822734580940800), (9, -834770511103984093000), (10, -834770511103984093000), (12, 417385255551992046500), (14, 83477051110398409300), (16, 1927885289690560789900), (17, 3900548207188324842800), (18, 6413828453303528475800), (20, 3399314463869635058000), (31, 12900), (32, 512909847797828537)] [(0, 290379799015228859663885200)]
    ((hb.append (Satisfies.singleton ht)).append (Satisfies.singleton hs)) (by decide +kernel)

private theorem leaf_1_5 (x : ℕ → ℚ) (hx : x 0 = 1)
    (hb : Satisfies baseRows x) (ht : totRow5.Holds x) (hs : shearRoomS.Holds x) : False := by
  apply positive_constant x hx 1452277565180326899428982800 (by decide)
  exact checked_nonpos x (baseRows ++ #[totRow5] ++ #[shearRoomS]) [(0, 9628556876099674475960729600), (1, 2625970057118093038898380800), (2, 1750646704745395359265587200), (3, 1750646704745395359265587200), (5, 15755820342708558233390284800), (6, 4376616761863488398163968000), (8, 2625970057118093038898380800), (9, -4173866998542297743000), (10, -4173866998542297743000), (12, 2086933499271148871500), (14, 417386699854229774300), (16, 9639405165055168511300), (17, 19502733804890392502800), (18, 32070813229969077493000), (20, 16996556422611045838000), (31, 64500), (32, 2564549300462679859)] [(0, 1452277565180326899428982800)]
    ((hb.append (Satisfies.singleton ht)).append (Satisfies.singleton hs)) (by decide +kernel)

private theorem leaf_2_0 (x : ℕ → ℚ) (hx : x 0 = 1)
    (hb : Satisfies baseRows x) (ht : totRow0.Holds x) (hs : shearRoomC.Holds x) : False := by
  apply positive_constant x hx 6700313507 (by decide)
  exact checked_nonpos x (baseRows ++ #[totRow0] ++ #[shearRoomC]) [(16, 37194), (18, 540800), (20, 49600), (21, -49600), (22, -37194), (23, 12400), (31, 49), (32, 6)] [(0, 6700313507)]
    ((hb.append (Satisfies.singleton ht)).append (Satisfies.singleton hs)) (by decide +kernel)

private theorem leaf_2_1 (x : ℕ → ℚ) (hx : x 0 = 1)
    (hb : Satisfies baseRows x) (ht : totRow1.Holds x) (hs : shearRoomC.Holds x) : False := by
  apply positive_constant x hx 334360873299 (by decide)
  exact checked_nonpos x (baseRows ++ #[totRow1] ++ #[shearRoomC]) [(16, 1853501), (18, 27025000), (20, 2475000), (21, -2475000), (22, -1855951), (23, 618750), (31, 2450), (32, 299)] [(0, 334360873299)]
    ((hb.append (Satisfies.singleton ht)).append (Satisfies.singleton hs)) (by decide +kernel)

private theorem leaf_2_2 (x : ℕ → ℚ) (hx : x 0 = 1)
    (hb : Satisfies baseRows x) (ht : totRow2.Holds x) (hs : shearRoomC.Holds x) : False := by
  apply positive_constant x hx 120991583177069363758022963 (by decide)
  exact checked_nonpos x (baseRows ++ #[totRow2] ++ #[shearRoomC]) [(0, 802376963431216039801651200), (1, 218830080935786192673177600), (2, 145886720623857461782118400), (3, 145886720623857461782118400), (5, 1312980485614717156039065600), (6, 364716801559643654455296000), (8, 218830080935786192673177600), (9, -347821046409267096000), (10, -347821046409267096000), (12, 173910523204633548000), (14, 34782104640926709600), (16, 803071825202180239737), (17, 1625228420203549761600), (18, 2672428523100625830000), (20, 1416381027084479861000), (22, 213712436653666863), (31, 10750), (32, 213712436653666863)] [(0, 120991583177069363758022963)]
    ((hb.append (Satisfies.singleton ht)).append (Satisfies.singleton hs)) (by decide +kernel)

private theorem leaf_2_3 (x : ℕ → ℚ) (hx : x 0 = 1)
    (hb : Satisfies baseRows x) (ht : totRow3.Holds x) (hs : shearRoomC.Holds x) : False := by
  apply positive_constant x hx 48409252274300500922645651 (by decide)
  exact checked_nonpos x (baseRows ++ #[totRow3] ++ #[shearRoomC]) [(0, 320951895976972782875443200), (1, 87532335266447122602393600), (2, 58354890177631415068262400), (3, 58354890177631415068262400), (5, 525194011598682735614361600), (6, 145887225444078537670656000), (8, 87532335266447122602393600), (9, -139128899997786081000), (10, -139128899997786081000), (12, 69564449998893040500), (14, 13912889999778608100), (16, 321228020632235130049), (17, 650091127046378847600), (18, 1069027108021964835800), (20, 566551880942554296000), (22, 85484976710584651), (31, 4300), (32, 85484976710584651)] [(0, 48409252274300500922645651)]
    ((hb.append (Satisfies.singleton ht)).append (Satisfies.singleton hs)) (by decide +kernel)

private theorem leaf_2_4 (x : ℕ → ℚ) (hx : x 0 = 1)
    (hb : Satisfies baseRows x) (ht : totRow4.Holds x) (hs : shearRoomC.Holds x) : False := by
  apply positive_constant x hx 290379799528138707461713737 (by decide)
  exact checked_nonpos x (baseRows ++ #[totRow4] ++ #[shearRoomC]) [(0, 1925704711593016693463449600), (1, 525192194070822734580940800), (2, 350128129380548489720627200), (3, 350128129380548489720627200), (5, 3151153164424936407485644800), (6, 875320323451371224301568000), (8, 525192194070822734580940800), (9, -834770511103984093000), (10, -834770511103984093000), (12, 417385255551992046500), (14, 83477051110398409300), (16, 1927372379842762961363), (17, 3900548207188324842800), (18, 6413828453303528475800), (20, 3399314463869635058000), (22, 512909847797828537), (31, 12900), (32, 512909847797828537)] [(0, 290379799528138707461713737)]
    ((hb.append (Satisfies.singleton ht)).append (Satisfies.singleton hs)) (by decide +kernel)

private theorem leaf_2_5 (x : ℕ → ℚ) (hx : x 0 = 1)
    (hb : Satisfies baseRows x) (ht : totRow5.Holds x) (hs : shearRoomC.Holds x) : False := by
  apply positive_constant x hx 1452277567744876199891662659 (by decide)
  exact checked_nonpos x (baseRows ++ #[totRow5] ++ #[shearRoomC]) [(0, 9628556876099674475960729600), (1, 2625970057118093038898380800), (2, 1750646704745395359265587200), (3, 1750646704745395359265587200), (5, 15755820342708558233390284800), (6, 4376616761863488398163968000), (8, 2625970057118093038898380800), (9, -4173866998542297743000), (10, -4173866998542297743000), (12, 2086933499271148871500), (14, 417386699854229774300), (16, 9636840615754705831441), (17, 19502733804890392502800), (18, 32070813229969077493000), (20, 16996556422611045838000), (22, 2564549300462679859), (31, 64500), (32, 2564549300462679859)] [(0, 1452277567744876199891662659)]
    ((hb.append (Satisfies.singleton ht)).append (Satisfies.singleton hs)) (by decide +kernel)

def TotalFail6410 (x : ℕ → ℚ) : Prop :=
  totRow0.Holds x ∨ totRow1.Holds x ∨ totRow2.Holds x ∨ totRow3.Holds x ∨ totRow4.Holds x ∨ totRow5.Holds x

def ShearFail6410 (x : ℕ → ℚ) : Prop := shearRow.Holds x ∨ shearRoomS.Holds x ∨ shearRoomC.Holds x

theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1)
    (hb : Satisfies baseRows x) (ht : TotalFail6410 x) (hs : ShearFail6410 x) : False := by
  rcases hs with hs | hs | hs <;> rcases ht with h0 | h1 | h2 | h3 | h4 | h5
  · exact leaf_0_0 x hx hb h0 hs
  · exact leaf_0_1 x hx hb h1 hs
  · exact leaf_0_2 x hx hb h2 hs
  · exact leaf_0_3 x hx hb h3 hs
  · exact leaf_0_4 x hx hb h4 hs
  · exact leaf_0_5 x hx hb h5 hs
  · exact leaf_1_0 x hx hb h0 hs
  · exact leaf_1_1 x hx hb h1 hs
  · exact leaf_1_2 x hx hb h2 hs
  · exact leaf_1_3 x hx hb h3 hs
  · exact leaf_1_4 x hx hb h4 hs
  · exact leaf_1_5 x hx hb h5 hs
  · exact leaf_2_0 x hx hb h0 hs
  · exact leaf_2_1 x hx hb h1 hs
  · exact leaf_2_2 x hx hb h2 hs
  · exact leaf_2_3 x hx hb h3 hs
  · exact leaf_2_4 x hx hb h4 hs
  · exact leaf_2_5 x hx hb h5 hs

end ProximityPrize.SubmissionBinaryLower.BetaKernel6410.PureRegular
