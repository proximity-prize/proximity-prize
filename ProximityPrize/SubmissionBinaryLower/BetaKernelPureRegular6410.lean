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
  ⟨[(0, -1069545), (1, 1), (19, 2097152), (20, -2097152), (21, -6291456), (22, -10485760)], false⟩,
  ⟨[(2, 1), (25, -2097152)], false⟩,
  ⟨[(0, 57671610), (1, -19), (2, 15), (3, -14), (4, -10), (5, -10), (6, -10), (14, 8388608), (15, 8388608), (16, 33554432), (17, 71303168), (20, 10485760), (21, 31457280), (22, 52428800), (32, -6291456), (33, -10485760), (34, -10485760)], false⟩,
  ⟨[(0, 5242874), (1, -1)], false⟩,
  ⟨[(0, 5242874), (1, -1), (2, 1)], false⟩,
  ⟨[(3, -1)], false⟩,
  ⟨[(5, -1)], false⟩,
  ⟨[(6, -1)], false⟩,
  ⟨[(0, -40659), (5, 3), (6, 1)], false⟩,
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

def totRow0 : BetaKernel6410.Row := ⟨[(0, 210447319), (3, -160), (4, -160), (5, 1940), (6, -160)], false⟩
def totRow1 : BetaKernel6410.Row := ⟨[(0, 215690194), (1, -1), (3, -160), (4, -160), (5, 1940), (6, -160)], false⟩
def totRow2 : BetaKernel6410.Row := ⟨[(0, -23888263069523649583652), (1, 4330922814895838), (3, 11926129281111996), (4, 5962028001004356), (5, -3794857713416986), (6, 4708424560)], false⟩
def totRow3 : BetaKernel6410.Row := ⟨[(0, -23888229571294894695738), (1, 4330922377470696), (3, 11926132470788754), (4, 5962031793057234), (5, -3794681763687052), (6, 9102643680)], false⟩
def totRow4 : BetaKernel6410.Row := ⟨[(0, -47776526115158992525270), (1, 8661845625460734), (3, 23852258550297830), (4, 11924055996046670), (5, -7589715423039108), (6, 9416849120)], false⟩
def totRow5 : BetaKernel6410.Row := ⟨[(0, -47776459118701482749442), (1, 8661844750610450), (3, 23852264929651346), (4, 11924063580152426), (5, -7589363523579240), (6, 18205287360)], false⟩
def shearRow : BetaKernel6410.Row := ⟨[(0, -250505236818), (2, -144290), (3, 2028124), (4, 1013993), (5, -1058692), (6, 49), (8, 1000000)], false⟩

private theorem leaf_0 (x : ℕ → ℚ) (hx : x 0 = 1)
    (hb : Satisfies baseRows x) (ht : totRow0.Holds x) (hs : shearRow.Holds x) : False := by
  apply positive_constant x hx 161998839 (by decide)
  exact checked_nonpos x (baseRows ++ #[totRow0] ++ #[shearRow]) [(15, 120), (18, 2420), (20, 160), (21, -160), (22, -120), (23, 40), (31, 1)] [(0, 161998839)]
    ((hb.append (Satisfies.singleton ht)).append (Satisfies.singleton hs)) (by decide +kernel)

private theorem leaf_1 (x : ℕ → ℚ) (hx : x 0 = 1)
    (hb : Satisfies baseRows x) (ht : totRow1.Holds x) (hs : shearRow.Holds x) : False := by
  apply positive_constant x hx 161998840 (by decide)
  exact checked_nonpos x (baseRows ++ #[totRow1] ++ #[shearRow]) [(15, 119), (18, 2420), (20, 160), (21, -160), (22, -120), (23, 40), (31, 1)] [(0, 161998840)]
    ((hb.append (Satisfies.singleton ht)).append (Satisfies.singleton hs)) (by decide +kernel)

private theorem leaf_2 (x : ℕ → ℚ) (hx : x 0 = 1)
    (hb : Satisfies baseRows x) (ht : totRow2.Holds x) (hs : shearRow.Holds x) : False := by
  apply positive_constant x hx 31548649631000507694440249304112 (by decide)
  exact checked_nonpos x (baseRows ++ #[totRow2] ++ #[shearRow]) [(4, 1646789746136662021041415950), (7, 343693301015593671524721654497280), (11, -6587165266556980722887819264), (13, 659509136118604108739281710), (17, 4118570428068052346637413289), (18, 15625819576056539359101671009), (19, 226157469761951343154231), (21, 7410553857614979094686371775), (22, -4570719634892259399399000000), (25, -1646789746136662021041415950), (26, 823394873068331010520707975), (27, -1646789746136662021041415950), (28, 823394873068331010520707975), (29, 8233948730683310105207079750), (30, 823394873068331010520707975), (31, 465592604128), (32, 4570719634892259399399)] [(0, 31548649631000507694440249304112)]
    ((hb.append (Satisfies.singleton ht)).append (Satisfies.singleton hs)) (by decide +kernel)

private theorem leaf_3 (x : ℕ → ℚ) (hx : x 0 = 1)
    (hb : Satisfies baseRows x) (ht : totRow3.Holds x) (hs : shearRow.Holds x) : False := by
  apply positive_constant x hx 7890833520077909737358085377472 (by decide)
  exact checked_nonpos x (baseRows ++ #[totRow3] ++ #[shearRow]) [(4, 411698546869947271720151850), (7, 85923130175321257832444728442880), (11, -1646795757986607845471158272), (13, 164877932218256269721405610), (17, 1029644871972989566180789419), (18, 3906485607847696546613540483), (19, 57051066542164477934901), (21, 1852643460914762722740683325), (22, -1142684400985905258309000000), (25, -411698546869947271720151850), (26, 205849273434973635860075925), (27, -411698546869947271720151850), (28, 205849273434973635860075925), (29, 2058492734349736358600759250), (30, 205849273434973635860075925), (31, 116398151032), (32, 1142684400985905258309)] [(0, 7890833520077909737358085377472)]
    ((hb.append (Satisfies.singleton ht)).append (Satisfies.singleton hs)) (by decide +kernel)

private theorem leaf_4 (x : ℕ → ℚ) (hx : x 0 = 1)
    (hb : Satisfies baseRows x) (ht : totRow4.Holds x) (hs : shearRow.Holds x) : False := by
  apply positive_constant x hx 63097299230423849705920824847600 (by decide)
  exact checked_nonpos x (baseRows ++ #[totRow4] ++ #[shearRow]) [(4, 3293579490626540015467378350), (7, 687386601687490413575960736563200), (11, -13174330526526819057325309952), (13, 1319018271577703671304111950), (17, 8237140852017546370385055385), (18, 31251639136487305605095657041), (19, 452314939299938982915655), (21, 14821107707819430069603202575), (22, -9141439265213830974455000000), (25, -3293579490626540015467378350), (26, 1646789745313270007733689175), (27, -3293579490626540015467378350), (28, 1646789745313270007733689175), (29, 16467897453132700077336891750), (30, 1646789745313270007733689175), (31, 465592604128), (32, 9141439265213830974455)] [(0, 63097299230423849705920824847600)]
    ((hb.append (Satisfies.singleton ht)).append (Satisfies.singleton hs)) (by decide +kernel)

private theorem leaf_5 (x : ℕ → ℚ) (hx : x 0 = 1)
    (hb : Satisfies baseRows x) (ht : totRow5.Holds x) (hs : shearRow.Holds x) : False := by
  apply positive_constant x hx 63126668129046112215905009259152 (by decide)
  exact checked_nonpos x (baseRows ++ #[totRow5] ++ #[shearRow]) [(4, 3293588373312794147145761250), (7, 687385041058873133186075255111680), (11, -13174366057305720375318937600), (13, 1319023457086545611596793410), (17, 8237158971665358206556544159), (18, 31251884847155799259800638887), (19, 456408532113352120086401), (21, 14821147679907573662155925625), (22, -9141475203316554242129000000), (25, -3293588373312794147145761250), (26, 1646794186656397073572880625), (27, -3293588373312794147145761250), (28, 1646794186656397073572880625), (29, 16467941866563970735728806250), (30, 1646794186656397073572880625), (31, 465592604128), (32, 9141475203316554242129)] [(0, 63126668129046112215905009259152)]
    ((hb.append (Satisfies.singleton ht)).append (Satisfies.singleton hs)) (by decide +kernel)

def TotalFail6410 (x : ℕ → ℚ) : Prop :=
  totRow0.Holds x ∨ totRow1.Holds x ∨ totRow2.Holds x ∨ totRow3.Holds x ∨ totRow4.Holds x ∨ totRow5.Holds x

def ShearFail6410 (x : ℕ → ℚ) : Prop := shearRow.Holds x

theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1)
    (hb : Satisfies baseRows x) (ht : TotalFail6410 x) (hs : ShearFail6410 x) : False := by
  rcases ht with h0 | h1 | h2 | h3 | h4 | h5
  · exact leaf_0 x hx hb h0 hs
  · exact leaf_1 x hx hb h1 hs
  · exact leaf_2 x hx hb h2 hs
  · exact leaf_3 x hx hb h3 hs
  · exact leaf_4 x hx hb h4 hs
  · exact leaf_5 x hx hb h5 hs

end ProximityPrize.SubmissionBinaryLower.BetaKernel6410.PureRegular
