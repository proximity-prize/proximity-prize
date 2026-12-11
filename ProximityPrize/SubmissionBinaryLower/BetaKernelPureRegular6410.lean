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
  ⟨[(0, -44420), (5, 3), (6, 1)], false⟩,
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

def totRow0 : BetaKernel6410.Row := ⟨[(0, 209967319), (3, -160), (4, -160), (5, 1940), (6, -160)], false⟩
def totRow1 : BetaKernel6410.Row := ⟨[(0, 215210194), (1, -1), (3, -160), (4, -160), (5, 1940), (6, -160)], false⟩
def totRow2 : BetaKernel6410.Row := ⟨[(0, -23893388971515231823652), (1, 4330922814895838), (3, 11926129281111996), (4, 5962028001004356), (5, -3794857713416986), (6, 4708424560)], false⟩
def totRow3 : BetaKernel6410.Row := ⟨[(0, -23893355683250545095738), (1, 4330922377470696), (3, 11926132470788754), (4, 5962031793057234), (5, -3794681763687052), (6, 9102643680)], false⟩
def totRow4 : BetaKernel6410.Row := ⟨[(0, -47786777919137031085270), (1, 8661845625460734), (3, 23852258550297830), (4, 11924055996046670), (5, -7589715423039108), (6, 9416849120)], false⟩
def totRow5 : BetaKernel6410.Row := ⟨[(0, -47786711342607657629442), (1, 8661844750610450), (3, 23852264929651346), (4, 11924063580152426), (5, -7589363523579240), (6, 18205287360)], false⟩
def shearRow : BetaKernel6410.Row := ⟨[(0, -250253504017), (2, -145566), (3, 2042614), (4, 1021178), (5, -1073439), (6, 22), (8, 1000000)], false⟩

private theorem leaf_0 (x : ℕ → ℚ) (hx : x 0 = 1)
    (hb : Satisfies baseRows x) (ht : totRow0.Holds x) (hs : shearRow.Holds x) : False := by
  apply positive_constant x hx 83557943157931 (by decide)
  exact checked_nonpos x (baseRows ++ #[totRow0] ++ #[shearRow]) [(15, 68354720), (16, 11645280), (17, 81714880), (18, 1149744980), (20, 81692480), (22, -80000000), (31, 510589), (32, 80)] [(0, 83557943157931)]
    ((hb.append (Satisfies.singleton ht)).append (Satisfies.singleton hs)) (by decide +kernel)

private theorem leaf_1 (x : ℕ → ℚ) (hx : x 0 = 1)
    (hb : Satisfies baseRows x) (ht : totRow1.Holds x) (hs : shearRow.Holds x) : False := by
  apply positive_constant x hx 83557943668520 (by decide)
  exact checked_nonpos x (baseRows ++ #[totRow1] ++ #[shearRow]) [(15, 67844131), (16, 11645280), (17, 81714880), (18, 1149744980), (20, 81692480), (22, -80000000), (31, 510589), (32, 80)] [(0, 83557943668520)]
    ((hb.append (Satisfies.singleton ht)).append (Satisfies.singleton hs)) (by decide +kernel)

private theorem leaf_2 (x : ℕ → ℚ) (hx : x 0 = 1)
    (hb : Satisfies baseRows x) (ht : totRow2.Holds x) (hs : shearRow.Holds x) : False := by
  apply positive_constant x hx 31867505582507113138581160757941 (by decide)
  exact checked_nonpos x (baseRows ++ #[totRow2] ++ #[shearRow]) [(4, 1614160524384989758109258700), (7, 297247992069002619407228240658432), (11, -6456648255079569971052806144), (13, 665341374372726631732914834), (17, 4037483379552081953183143884), (18, 15232282793734978594327651721), (19, 102606146187766740036058), (21, 7263722359732453911491664150), (22, -4570719634892259399399000000), (25, -1614160524384989758109258700), (26, 807080262192494879054629350), (27, -1614160524384989758109258700), (28, 807080262192494879054629350), (29, 8070802621924948790546293500), (30, 807080262192494879054629350), (31, 435456529888), (32, 4570719634892259399399)] [(0, 31867505582507113138581160757941)]
    ((hb.append (Satisfies.singleton ht)).append (Satisfies.singleton hs)) (by decide +kernel)

private theorem leaf_3 (x : ℕ → ℚ) (hx : x 0 = 1)
    (hb : Satisfies baseRows x) (ht : totRow3.Holds x) (hs : shearRow.Holds x) : False := by
  apply positive_constant x hx 7970291547128712414669647936511 (by decide)
  exact checked_nonpos x (baseRows ++ #[totRow3] ++ #[shearRow]) [(4, 403541242255920704871860100), (7, 74311791781443938769797709299712), (11, -1614166508412824295951040512), (13, 166335997513914284831007894), (17, 1009373145550506887412308964), (18, 3808100031533910533117004155), (19, 26130008229114849259758), (21, 1815935590151643171923370450), (22, -1142684400985905258309000000), (25, -403541242255920704871860100), (26, 201770621127960352435930050), (27, -403541242255920704871860100), (28, 201770621127960352435930050), (29, 2017706211279603524359300500), (30, 201770621127960352435930050), (31, 108864132472), (32, 1142684400985905258309)] [(0, 7970291547128712414669647936511)]
    ((hb.append (Satisfies.singleton ht)).append (Satisfies.singleton hs)) (by decide +kernel)

private theorem leaf_4 (x : ℕ → ℚ) (hx : x 0 = 1)
    (hb : Satisfies baseRows x) (ht : totRow4.Holds x) (hs : shearRow.Holds x) : False := by
  apply positive_constant x hx 63735011133120090187900451421605 (by decide)
  exact checked_nonpos x (baseRows ++ #[totRow4] ++ #[shearRow]) [(4, 3228321047155824855895529100), (7, 594495983840753684725624775639040), (11, -12913296503702515143296417792), (13, 1330682748080116519627516530), (17, 8074966755066693139431029260), (18, 30464565572237722150606782201), (19, 205212292274978347936570), (21, 14527444712201211851529880950), (22, -9141439265213830974455000000), (25, -3228321047155824855895529100), (26, 1614160523577912427947764550), (27, -3228321047155824855895529100), (28, 1614160523577912427947764550), (29, 16141605235779124279477645500), (30, 1614160523577912427947764550), (31, 435456529888), (32, 9141439265213830974455)] [(0, 63735011133120090187900451421605)]
    ((hb.append (Satisfies.singleton ht)).append (Satisfies.singleton hs)) (by decide +kernel)

private theorem leaf_5 (x : ℕ → ℚ) (hx : x 0 = 1)
    (hb : Satisfies baseRows x) (ht : totRow5.Holds x) (hs : shearRow.Holds x) : False := by
  apply positive_constant x hx 63762332345135563228095313397811 (by decide)
  exact checked_nonpos x (baseRows ++ #[totRow5] ++ #[shearRow]) [(4, 3228329936433210978651892500), (7, 594494333954299956069549968719872), (11, -12913332060845969568799129600), (13, 1330687979445977534809750014), (17, 8074985160366584332363213204), (18, 30464800237039049226887511999), (19, 209040065732363661942518), (21, 14527484713949449403933516250), (22, -9141475203316554242129000000), (25, -3228329936433210978651892500), (26, 1614164968216605489325946250), (27, -3228329936433210978651892500), (28, 1614164968216605489325946250), (29, 16141649682166054893259462500), (30, 1614164968216605489325946250), (31, 435456529888), (32, 9141475203316554242129)] [(0, 63762332345135563228095313397811)]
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
