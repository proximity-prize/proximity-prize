import ProximityPrize.SubmissionBinaryLower.BetaKernelSparseCore6410
import ProximityPrize.SubmissionBinaryLower.BetaKernelPureRegularRows
import ProximityPrize.SubmissionBinaryLower.MarkedThirdPure6416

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
  ⟨[(0, -1069545), (1, 1), (19, 2097152), (20, -2097152), (21, -6291456), (22, -10485760)], false⟩,
  ⟨[(2, 1), (25, -2097152)], false⟩,
  ⟨[(0, 57671610), (1, -19), (2, 15), (3, -14), (4, -10), (5, -10), (6, -10), (14, 8388608), (15, 8388608), (16, 33554432), (17, 71303168), (20, 10485760), (21, 31457280), (22, 52428800), (32, -6291456), (33, -10485760), (34, -10485760)], false⟩,
  ⟨[(0, 5242874), (1, -1)], false⟩,
  ⟨[(0, 5242874), (1, -1), (2, 1)], false⟩,
  ⟨[(3, -1)], false⟩,
  ⟨[(5, -1)], false⟩,
  ⟨[(6, -1)], false⟩,
  ⟨[(0, -67270), (5, 3), (6, 1)], false⟩,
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

def totRow0 : BetaKernel6410.Row := ⟨[(0, 207075319), (3, -160), (4, -160), (5, 1940), (6, -160)], false⟩
def totRow1 : BetaKernel6410.Row := ⟨[(0, 212318194), (1, -1), (3, -160), (4, -160), (5, 1940), (6, -160)], false⟩
def totRow2 : BetaKernel6410.Row := ⟨[(0, -22967299881813154819652), (1, 4157685134895838), (3, 11449082801111996), (4, 5723546321004356), (5, -3643063153416986), (6, 4708424560)], false⟩
def totRow3 : BetaKernel6410.Row := ⟨[(0, -22967267858581978755738), (1, 4157684697470696), (3, 11449085990788754), (4, 5723550113057234), (5, -3642887203687052), (6, 9102643680)], false⟩
def totRow4 : BetaKernel6410.Row := ⟨[(0, -45934599739701993409270), (1, 8315370265460734), (3, 22898165590297830), (4, 11447092636046670), (5, -7286126303039108), (6, 9416849120)], false⟩
def totRow5 : BetaKernel6410.Row := ⟨[(0, -45934535693239641281442), (1, 8315369390610450), (3, 22898171969651346), (4, 11447100220152426), (5, -7285774403579240), (6, 18205287360)], false⟩
def shearRow : BetaKernel6410.Row := ⟨[(0, -259985218349830), (2, -77554272), (3, 2441468177), (4, 1220595011), (5, -1166354755), (6, 3793), (8, 1000000000)], false⟩
def roomSRow : BetaKernel6410.Row := ⟨[(0, 469804358), (2, -2200), (3, -1524), (4, -1524), (5, -562), (6, -1524)], false⟩
def roomCRow : BetaKernel6410.Row := ⟨[(0, 469804359), (2, -2199), (3, -1524), (4, -1524), (5, -562), (6, -1524), (8, -1)], false⟩

def nonnegRow : BetaKernel6410.Row := ⟨[(4,-1)],false⟩

private theorem leaf_shear_0 (x : ℕ → ℚ) (hx : x 0 = 1)
    (nn : nonnegRow.Holds x)
    (hb : Satisfies baseRows x) (ht : totRow0.Holds x) (hs : shearRow.Holds x) : False := by
  apply positive_constant x hx 154369079 (by decide)
  exact checked_nonpos x (baseRows ++ #[totRow0] ++ #[shearRow] ++ #[nonnegRow]) [(15, 120), (18, 2420), (20, 160), (21, -160), (22, -120), (23, 40), (31, 1)] [(0, 154369079)]
    (((hb.append (Satisfies.singleton ht)).append (Satisfies.singleton hs)).append (Satisfies.singleton nn)) (by decide +kernel)

private theorem leaf_shear_1 (x : ℕ → ℚ) (hx : x 0 = 1)
    (nn : nonnegRow.Holds x)
    (hb : Satisfies baseRows x) (ht : totRow1.Holds x) (hs : shearRow.Holds x) : False := by
  apply positive_constant x hx 154369080 (by decide)
  exact checked_nonpos x (baseRows ++ #[totRow1] ++ #[shearRow] ++ #[nonnegRow]) [(15, 119), (18, 2420), (20, 160), (21, -160), (22, -120), (23, 40), (31, 1)] [(0, 154369080)]
    (((hb.append (Satisfies.singleton ht)).append (Satisfies.singleton hs)).append (Satisfies.singleton nn)) (by decide +kernel)

private theorem leaf_shear_2 (x : ℕ → ℚ) (hx : x 0 = 1)
    (nn : nonnegRow.Holds x)
    (hb : Satisfies baseRows x) (ht : totRow2.Holds x) (hs : shearRow.Holds x) : False := by
  apply positive_constant x hx 35320326614979030 (by decide)
  exact checked_nonpos x (baseRows ++ #[totRow2] ++ #[shearRow] ++ #[nonnegRow]) [(4, 4095996093750), (7, 1630218704759291904), (11, -16384000000000), (13, 1270649192448), (17, 13377040002593), (18, 36186390959705), (19, 62144512), (21, 18431982421875), (22, -16384000000000), (25, -4095996093750), (26, 2047998046875), (27, -4095996093750), (28, 2047998046875), (29, 20479980468750), (30, 2047998046875), (32, 16384), (33, 1566246238349)] [(0, 35320326614979030)]
    (((hb.append (Satisfies.singleton ht)).append (Satisfies.singleton hs)).append (Satisfies.singleton nn)) (by decide +kernel)

private theorem leaf_shear_3 (x : ℕ → ℚ) (hx : x 0 = 1)
    (nn : nonnegRow.Holds x)
    (hb : Satisfies baseRows x) (ht : totRow3.Holds x) (hs : shearRow.Holds x) : False := by
  apply positive_constant x hx 35320326614979030 (by decide)
  exact checked_nonpos x (baseRows ++ #[totRow3] ++ #[shearRow] ++ #[nonnegRow]) [(4, 4095996093750), (7, 1630218704759291904), (11, -16384000000000), (13, 1270649192448), (17, 13377040002593), (18, 36186390959705), (19, 62144512), (21, 18431982421875), (22, -16384000000000), (25, -4095996093750), (26, 2047998046875), (27, -4095996093750), (28, 2047998046875), (29, 20479980468750), (30, 2047998046875), (32, 16384), (33, 1566246238349)] [(0, 35320326614979030)]
    (((hb.append (Satisfies.singleton ht)).append (Satisfies.singleton hs)).append (Satisfies.singleton nn)) (by decide +kernel)

private theorem leaf_shear_4 (x : ℕ → ℚ) (hx : x 0 = 1)
    (nn : nonnegRow.Holds x)
    (hb : Satisfies baseRows x) (ht : totRow4.Holds x) (hs : shearRow.Holds x) : False := by
  apply positive_constant x hx 35320326614979030 (by decide)
  exact checked_nonpos x (baseRows ++ #[totRow4] ++ #[shearRow] ++ #[nonnegRow]) [(4, 4095996093750), (7, 1630218704759291904), (11, -16384000000000), (13, 1270649192448), (17, 13377040002593), (18, 36186390959705), (19, 62144512), (21, 18431982421875), (22, -16384000000000), (25, -4095996093750), (26, 2047998046875), (27, -4095996093750), (28, 2047998046875), (29, 20479980468750), (30, 2047998046875), (32, 16384), (33, 1566246238349)] [(0, 35320326614979030)]
    (((hb.append (Satisfies.singleton ht)).append (Satisfies.singleton hs)).append (Satisfies.singleton nn)) (by decide +kernel)

private theorem leaf_shear_5 (x : ℕ → ℚ) (hx : x 0 = 1)
    (nn : nonnegRow.Holds x)
    (hb : Satisfies baseRows x) (ht : totRow5.Holds x) (hs : shearRow.Holds x) : False := by
  apply positive_constant x hx 35320326614979030 (by decide)
  exact checked_nonpos x (baseRows ++ #[totRow5] ++ #[shearRow] ++ #[nonnegRow]) [(4, 4095996093750), (7, 1630218704759291904), (11, -16384000000000), (13, 1270649192448), (17, 13377040002593), (18, 36186390959705), (19, 62144512), (21, 18431982421875), (22, -16384000000000), (25, -4095996093750), (26, 2047998046875), (27, -4095996093750), (28, 2047998046875), (29, 20479980468750), (30, 2047998046875), (32, 16384), (33, 1566246238349)] [(0, 35320326614979030)]
    (((hb.append (Satisfies.singleton ht)).append (Satisfies.singleton hs)).append (Satisfies.singleton nn)) (by decide +kernel)

private theorem leaf_roomS_0 (x : ℕ → ℚ) (hx : x 0 = 1)
    (nn : nonnegRow.Holds x)
    (hb : Satisfies baseRows x) (ht : totRow0.Holds x) (hs : roomSRow.Holds x) : False := by
  apply positive_constant x hx 154369079 (by decide)
  exact checked_nonpos x (baseRows ++ #[totRow0] ++ #[roomSRow] ++ #[nonnegRow]) [(15, 120), (18, 2420), (20, 160), (21, -160), (22, -120), (23, 40), (31, 1)] [(0, 154369079)]
    (((hb.append (Satisfies.singleton ht)).append (Satisfies.singleton hs)).append (Satisfies.singleton nn)) (by decide +kernel)

private theorem leaf_roomS_1 (x : ℕ → ℚ) (hx : x 0 = 1)
    (nn : nonnegRow.Holds x)
    (hb : Satisfies baseRows x) (ht : totRow1.Holds x) (hs : roomSRow.Holds x) : False := by
  apply positive_constant x hx 154369080 (by decide)
  exact checked_nonpos x (baseRows ++ #[totRow1] ++ #[roomSRow] ++ #[nonnegRow]) [(15, 119), (18, 2420), (20, 160), (21, -160), (22, -120), (23, 40), (31, 1)] [(0, 154369080)]
    (((hb.append (Satisfies.singleton ht)).append (Satisfies.singleton hs)).append (Satisfies.singleton nn)) (by decide +kernel)

private theorem leaf_roomS_2 (x : ℕ → ℚ) (hx : x 0 = 1)
    (nn : nonnegRow.Holds x)
    (hb : Satisfies baseRows x) (ht : totRow2.Holds x) (hs : roomSRow.Holds x) : False := by
  apply positive_constant x hx 254472341125665779817458602 (by decide)
  exact checked_nonpos x (baseRows ++ #[totRow2] ++ #[roomSRow] ++ #[nonnegRow]) [(4, 34877157522587226646800), (11, -139508763136273223254016), (13, 17438578761293613323400), (17, 145385767309914354278044), (18, 380386010842169008139558), (20, 12080021117038941034108), (21, 156947208851642519910600), (25, -34877157522587226646800), (26, 17438578761293613323400), (27, -34877157522587226646800), (28, 17438578761293613323400), (29, 174385787612936133234000), (30, 17438578761293613323400), (31, 33554432), (32, 7926626709678915147), (33, 23022957869797648511164)] [(0, 254472341125665779817458602)]
    (((hb.append (Satisfies.singleton ht)).append (Satisfies.singleton hs)).append (Satisfies.singleton nn)) (by decide +kernel)

private theorem leaf_roomS_3 (x : ℕ → ℚ) (hx : x 0 = 1)
    (nn : nonnegRow.Holds x)
    (hb : Satisfies baseRows x) (ht : totRow3.Holds x) (hs : roomSRow.Holds x) : False := by
  apply positive_constant x hx 63868918669157708539070814 (by decide)
  exact checked_nonpos x (baseRows ++ #[totRow3] ++ #[roomSRow] ++ #[nonnegRow]) [(4, 8719288463300670116400), (11, -34877187114680260231168), (13, 4359644231650335058200), (17, 36346474864911789344788), (18, 95097854879500628704274), (20, 3019968100142727815604), (21, 39236798084853015523800), (25, -8719288463300670116400), (26, 4359644231650335058200), (27, -8719288463300670116400), (28, 4359644231650335058200), (29, 43596442316503350582000), (30, 4359644231650335058200), (31, 8388608), (32, 1981656468931970481), (33, 5755775723287479053428)] [(0, 63868918669157708539070814)]
    (((hb.append (Satisfies.singleton ht)).append (Satisfies.singleton hs)).append (Satisfies.singleton nn)) (by decide +kernel)

private theorem leaf_roomS_4 (x : ℕ → ℚ) (hx : x 0 = 1)
    (nn : nonnegRow.Holds x)
    (hb : Satisfies baseRows x) (ht : totRow4.Holds x) (hs : roomSRow.Holds x) : False := by
  apply positive_constant x hx 508944681984089185880908298 (by decide)
  exact checked_nonpos x (baseRows ++ #[totRow4] ++ #[roomSRow] ++ #[nonnegRow]) [(4, 69754315008843913232400), (11, -279017526127224147673088), (13, 34877157504421956616200), (17, 290771534468385205070556), (18, 760772021288099898388934), (20, 24160042221494304101564), (21, 313894417539797609545800), (25, -69754315008843913232400), (26, 34877157504421956616200), (27, -69754315008843913232400), (28, 34877157504421956616200), (29, 348771575044219566162000), (30, 34877157504421956616200), (31, 33554432), (32, 15853253411100889371), (33, 46045915715613372394236)] [(0, 508944681984089185880908298)]
    (((hb.append (Satisfies.singleton ht)).append (Satisfies.singleton hs)).append (Satisfies.singleton nn)) (by decide +kernel)

private theorem leaf_roomS_5 (x : ℕ → ℚ) (hx : x 0 = 1)
    (nn : nonnegRow.Holds x)
    (hb : Satisfies baseRows x) (ht : totRow5.Holds x) (hs : roomSRow.Holds x) : False := by
  apply positive_constant x hx 510951349086019294558557606 (by decide)
  exact checked_nonpos x (baseRows ++ #[totRow5] ++ #[roomSRow] ++ #[nonnegRow]) [(4, 69754307670074820870000), (11, -279017496772119783014400), (13, 34877153835037410435000), (17, 290771798767850811272772), (18, 760782838639766911744010), (20, 24159744788558244558180), (21, 313894384515336693915000), (25, -69754307670074820870000), (26, 34877153835037410435000), (27, -69754307670074820870000), (28, 34877153835037410435000), (29, 348771538350374104350000), (30, 34877153835037410435000), (31, 33554432), (32, 15853251743198822925), (33, 46046205762317907799332)] [(0, 510951349086019294558557606)]
    (((hb.append (Satisfies.singleton ht)).append (Satisfies.singleton hs)).append (Satisfies.singleton nn)) (by decide +kernel)

private theorem leaf_roomC_0 (x : ℕ → ℚ) (hx : x 0 = 1)
    (nn : nonnegRow.Holds x)
    (hb : Satisfies baseRows x) (ht : totRow0.Holds x) (hs : roomCRow.Holds x) : False := by
  apply positive_constant x hx 154369079 (by decide)
  exact checked_nonpos x (baseRows ++ #[totRow0] ++ #[roomCRow] ++ #[nonnegRow]) [(15, 120), (18, 2420), (20, 160), (21, -160), (22, -120), (23, 40), (31, 1)] [(0, 154369079)]
    (((hb.append (Satisfies.singleton ht)).append (Satisfies.singleton hs)).append (Satisfies.singleton nn)) (by decide +kernel)

private theorem leaf_roomC_1 (x : ℕ → ℚ) (hx : x 0 = 1)
    (nn : nonnegRow.Holds x)
    (hb : Satisfies baseRows x) (ht : totRow1.Holds x) (hs : roomCRow.Holds x) : False := by
  apply positive_constant x hx 154369080 (by decide)
  exact checked_nonpos x (baseRows ++ #[totRow1] ++ #[roomCRow] ++ #[nonnegRow]) [(15, 119), (18, 2420), (20, 160), (21, -160), (22, -120), (23, 40), (31, 1)] [(0, 154369080)]
    (((hb.append (Satisfies.singleton ht)).append (Satisfies.singleton hs)).append (Satisfies.singleton nn)) (by decide +kernel)

private theorem leaf_roomC_2 (x : ℕ → ℚ) (hx : x 0 = 1)
    (nn : nonnegRow.Holds x)
    (hb : Satisfies baseRows x) (ht : totRow2.Holds x) (hs : roomCRow.Holds x) : False := by
  apply positive_constant x hx 6638006575198428337030503146 (by decide)
  exact checked_nonpos x (baseRows ++ #[totRow2] ++ #[roomCRow] ++ #[nonnegRow]) [(4, 913034159430587040432300), (11, -3652140120674581165899776), (13, 456517079715293520216150), (17, 3806419559802247838518542), (18, 9958158850666731536764568), (20, 316381507091971867484280), (21, 4108653717437641681945350), (22, 207602128110638253850), (25, -913034159430587040432300), (26, 456517079715293520216150), (27, -913034159430587040432300), (28, 456517079715293520216150), (29, 4565170797152935202161500), (30, 456517079715293520216150), (31, 878457027), (32, 207602128110638253850), (33, 602850124368019844996862)] [(0, 6638006575198428337030503146)]
    (((hb.append (Satisfies.singleton ht)).append (Satisfies.singleton hs)).append (Satisfies.singleton nn)) (by decide +kernel)

private theorem leaf_roomC_3 (x : ℕ → ℚ) (hx : x 0 = 1)
    (nn : nonnegRow.Holds x)
    (hb : Satisfies baseRows x) (ht : totRow3.Holds x) (hs : roomCRow.Holds x) : False := by
  apply positive_constant x hx 6664273909818454662574708474 (by decide)
  exact checked_nonpos x (baseRows ++ #[totRow3] ++ #[roomCRow] ++ #[nonnegRow]) [(4, 913034063371341599331600), (11, -3652139736437232964206592), (13, 456517031685670799665800), (17, 3806423019467864941138158), (18, 9958300450160870465786116), (20, 316377613672747913941440), (21, 4108653285171037196992200), (22, 207602106269063574200), (25, -913034063371341599331600), (26, 456517031685670799665800), (27, -913034063371341599331600), (28, 456517031685670799665800), (29, 4565170316856707996658000), (30, 456517031685670799665800), (31, 878457027), (32, 207602106269063574200), (33, 602853921076681576410318)] [(0, 6664273909818454662574708474)]
    (((hb.append (Satisfies.singleton ht)).append (Satisfies.singleton hs)).append (Satisfies.singleton nn)) (by decide +kernel)

private theorem leaf_roomC_4 (x : ℕ → ℚ) (hx : x 0 = 1)
    (nn : nonnegRow.Holds x)
    (hb : Satisfies baseRows x) (ht : totRow4.Holds x) (hs : roomCRow.Holds x) : False := by
  apply positive_constant x hx 13276013143425533936291087060 (by decide)
  exact checked_nonpos x (baseRows ++ #[totRow4] ++ #[roomCRow] ++ #[nonnegRow]) [(4, 1826068317910092442833900), (11, -7304280237544832151584768), (13, 913034158955046221416950), (17, 7612839115639475409322860), (18, 19916317690960310516677514), (20, 632763013854373835841960), (21, 8217307430595415992752550), (22, 415204256005023293050), (25, -1826068317910092442833900), (26, 913034158955046221416950), (27, -1826068317910092442833900), (28, 913034158955046221416950), (29, 9130341589550462214169500), (30, 913034158955046221416950), (31, 878457027), (32, 415204256005023293050), (33, 1205700248108079270089340)] [(0, 13276013143425533936291087060)]
    (((hb.append (Satisfies.singleton ht)).append (Satisfies.singleton hs)).append (Satisfies.singleton nn)) (by decide +kernel)

private theorem leaf_roomC_5 (x : ℕ → ℚ) (hx : x 0 = 1)
    (nn : nonnegRow.Holds x)
    (hb : Satisfies baseRows x) (ht : totRow5.Holds x) (hs : roomCRow.Holds x) : False := by
  apply positive_constant x hx 4442849270888528862459832572 (by decide)
  exact checked_nonpos x (baseRows ++ #[totRow5] ++ #[roomCRow] ++ #[nonnegRow]) [(4, 608689375263867186877500), (11, -2434759823023378582732800), (13, 304344687631933593438750), (17, 2537615344990236538187364), (18, 6638866963316196124906870), (20, 210918409005308642918760), (21, 2739102188687402340948750), (22, 138401404107291311250), (25, -608689375263867186877500), (26, 304344687631933593438750), (27, -608689375263867186877500), (28, 304344687631933593438750), (29, 3043446876319335934387500), (30, 304344687631933593438750), (31, 292819009), (32, 138401404107291311250), (33, 401902613841800910972084)] [(0, 4442849270888528862459832572)]
    (((hb.append (Satisfies.singleton ht)).append (Satisfies.singleton hs)).append (Satisfies.singleton nn)) (by decide +kernel)

def TotalFail6410 (x : ℕ → ℚ) : Prop :=
  totRow0.Holds x ∨ totRow1.Holds x ∨ totRow2.Holds x ∨ totRow3.Holds x ∨ totRow4.Holds x ∨ totRow5.Holds x

def ShearFail6410 (x : ℕ → ℚ) : Prop := roomSRow.Holds x ∨ roomCRow.Holds x ∨ shearRow.Holds x

theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1)
    (nn : nonnegRow.Holds x) (hb : Satisfies baseRows x) (ht : TotalFail6410 x) (hs : ShearFail6410 x) : False := by
  rcases hs with hS | hC | hSh
  · rcases ht with h0 | h1 | h2 | h3 | h4 | h5
    · exact leaf_roomS_0 x hx nn hb h0 hS
    · exact leaf_roomS_1 x hx nn hb h1 hS
    · exact leaf_roomS_2 x hx nn hb h2 hS
    · exact leaf_roomS_3 x hx nn hb h3 hS
    · exact leaf_roomS_4 x hx nn hb h4 hS
    · exact leaf_roomS_5 x hx nn hb h5 hS
  · rcases ht with h0 | h1 | h2 | h3 | h4 | h5
    · exact leaf_roomC_0 x hx nn hb h0 hC
    · exact leaf_roomC_1 x hx nn hb h1 hC
    · exact leaf_roomC_2 x hx nn hb h2 hC
    · exact leaf_roomC_3 x hx nn hb h3 hC
    · exact leaf_roomC_4 x hx nn hb h4 hC
    · exact leaf_roomC_5 x hx nn hb h5 hC
  · rcases ht with h0 | h1 | h2 | h3 | h4 | h5
    · exact leaf_shear_0 x hx nn hb h0 hSh
    · exact leaf_shear_1 x hx nn hb h1 hSh
    · exact leaf_shear_2 x hx nn hb h2 hSh
    · exact leaf_shear_3 x hx nn hb h3 hSh
    · exact leaf_shear_4 x hx nn hb h4 hSh
    · exact leaf_shear_5 x hx nn hb h5 hSh

end ProximityPrize.SubmissionBinaryLower.BetaKernel6410.PureRegular
