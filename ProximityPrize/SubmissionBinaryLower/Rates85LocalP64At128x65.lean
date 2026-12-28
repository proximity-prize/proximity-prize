import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85EdgePrice70
import ProximityPrize.SubmissionBinaryLower.Rates85LocalPay72PriceProofG25663x236
import ProximityPrize.SubmissionBinaryLower.Rates85PayCore85
set_option Elab.async false
set_option linter.all false
private theorem LB {a b : Int} (h : a < b → False) : b ≤ a := Int.not_lt.mp h
open ProximityPrize.SubmissionBinaryLower.FQ renaming f16 → q0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f17 → j0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f18 → f0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f1 → g0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f3 → p0
private def qA9:Int:=60000000000
private def qB0:Int:=60000000200
private def qB1:Int:=23770567412
private def qB8:Int:=6195265630
private def qB9:Int:=1670806438
private def qC0:Int:=3123543042
private def qC1:Int:=1467349263
private def qC4:Int:=19782317480
private def qC6:Int:=862294894
private def qD4:Int:=900000003000
private def qE1:Int:=30000000000
private def qE3:Int:=12934423410
private def qE4:Int:=46853145630
private def qE5:Int:=741336654122
private def qE6:Int:=238323967632
private def qE7:Int:=197823174800
private def qE9:Int:=25062096570
private def qF1:Int:=7975046930
private def qF6:Int:=92928984450
private def qF7:Int:=44020477890
private def qF8:Int:=59823748980
private def qG7:Int:=90000000300
private def qG8:Int:=30000000100
private def qG9:Int:=-15546295801
private def qI4:Int:=4402047789
private def qI5:Int:=3097632815
private def qI6:Int:=1561771521
private def qI7:Int:=180000000600
private def qJ5:Int:=82024953070
private def qJ6:Int:=1293442341
private def qJ7:Int:=2506209657
private def qJ8:Int:=4685314563
private def qJ9:Int:=431147447
private def qK0:Int:=835403219
private def qK1:Int:=-475720494996
private def qK5:Int:=9292898445
private def qK6:Int:=5982374898
private def qK7:Int:=2586884682
private def qK8:Int:=5012419314
private def qK9:Int:=9370629126
private def qL5:Int:=10713274834
private def qL6:Int:=18194149564
private def qL7:Int:=18585796890
private def qM0:Int:=543398312772
private def qM1:Int:=238323727632
private def qM2:Int:=423352064736
private def qM3:Int:=238324117632
private def qM4:Int:=106069936251
private def qM5:Int:=118930123749
private def qN2:Int:=1971758905
private def qO1:Int:=11885283706
private def qO2:Int:=39564634960
private def qO3:Int:=11964749796
private def qO4:Int:=39573352564
private def qO5:Int:=84400778532
private def qP6:Int:=489116421
private def qP7:Int:=103991049640
private def qP8:Int:=540000001800
private def qP9:Int:=476647695264
private def qQ0:Int:=277897320196
private def qQ1:Int:=661676032368
private def qQ2:Int:=180000000000
private def qQ7:Int:=9891158740
private def qQ8:Int:=2934698526
private def qQ9:Int:=1994124966
private def qR0:Int:=8804095578
private def qS2:Int:=47541134824
private def qS3:Int:=55757390670
private def qS4:Int:=15037257942
private def qS5:Int:=28111887378
private def qS6:Int:=11196609657
private def qS7:Int:=15546295801
private def qT0:Int:=-636327297222
private def qT9:Int:=7760654046
private def qV0:Int:=120000000000
private def qV1:Int:=120000000400
private def qV2:Int:=540000000000
private def qV3:Int:=720000002400
private def qV4:Int:=424279745004
open ProximityPrize.SubmissionBinaryLower.LPR


section ProofsLocalPay72PriceProofP6463x236
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
@[reducible] private noncomputable def Cy:List FQ.C:=[⟨[X6p,Xc5,X2dt,X2du,X2dv,X2dw],[-4,15,-3,4,23,12]⟩,⟨[X15e,Xbq,X2dx,X2dy,X2dz,X2e0],[10,-5,2,5,8,23]⟩]
private theorem K15:FQ.allOk 7 Cy=true:=by decide +kernel
@[reducible] private noncomputable def Cz:List FQ.C:=[⟨[X1,X7,X22,X1f,X4f,Xrq,X12g,X12h,X1bp,X12i],[1,51,43,2,2,1,1,4,-1,1]⟩,⟨[X1,X7,X22,X1f,X4f,Xrq,X12g,X12h,X4xf,X12i],[1,51,43,2,2,2,1,4,1,1]⟩,⟨[X1,X1y,X5,X1f,X3k,Xrq,Xnl,Xqa,Xou,X12j],[14,6,1,2,2,2,2,5,-1,1]⟩,⟨[X1,X1y,X5,X1f,X3k,Xrq,Xnl,Xqa,Xou,X12k],[14,6,1,2,2,1,2,5,-1,1]⟩]
private theorem Kz:FQ.allOk 9 Cz=true:=by decide +kernel
@[reducible] private noncomputable def C10:List FQ.C:=[⟨[Xj6,X0,X5,Xd,X6,Xe,X3,Xa,Xl,Xm,X2e,X4,Xj,X18,X2d,Xdn],[3,qK5,117780747265,5236834026,qJ5,qF1,qG7,qI4,10713250834,79286749166,qL5,qJ6,qJ7,qJ8,49613272946,43630898048]⟩,⟨[Xj6,X0,X5,Xg,X6,Xe,X3,Xa,X1e,Xl,Xm,X2e,X4,Xj,X18,X52],[3,qK5,18554201373,5236834026,qJ5,qF1,qG7,qI4,44376438920,15950084860,29673476220,qL5,qJ6,qJ7,qJ8,qK6]⟩,⟨[Xj6,X0,X9,X5,Xg,Xe,X3,Xa,X2,Xl,X2e,X4,Xj,X18,Xb,Xjp],[1,qI5,29999997000,150452322451,53770567412,qE1,qG8,qC1,qO1,59999997000,-23770559412,qJ9,qK0,qI6,qQ7,qJ5]⟩,⟨[Xj6,X0,Xg,X6,X3,Xa,X8,Xk,Xm,Xf,X2e,X4,Xj,X18,Xj9,X2h],[2,qB8,17993466275,qA9,qB0,qQ8,3988249932,11554202274,29547668549,6000,12458875176,qC6,qB9,qC0,15950087860,30452325451]⟩,⟨[Xj6,X0,X1,X6,X3,Xa,X1e,X2,Xl,Xf,X2e,X4,Xj,X18,Xb,X32],[1,qI5,5622536759,qE1,qG8,qC1,qB1,qO1,13597580689,qF1,-1745606342,qJ9,qK0,qI6,qQ7,15343195031]⟩]
private theorem Kw:FQ.allOk 15 C10=true:=by decide +kernel
@[reducible] private noncomputable def C11:List FQ.C:=[⟨[Xj6,X0,Xc,X1,X6,X3,Xa,X2,Xl,Xf,X2e,X4,Xj,X18,Xb,X8p,X2z],[1,qI5,8427372381,5622536759,qE1,qG8,qC1,qO1,13597580689,qF1,45795528482,qJ9,qK0,qI6,qQ7,qS2,qB1]⟩,⟨[Xj6,X0,X1,X5,X6,X3,Xa,X2,Xl,Xf,X2e,X4,Xj,X18,Xb,X8p,X2z],[1,qI5,14049909140,8427372381,qE1,qG8,qC1,qO1,22024953070,qF1,45795528482,qJ9,qK0,qI6,qQ7,qS2,qB1]⟩,⟨[Xj6,X0,X5,X6,X3,Xa,X2,Xl,Xf,X2e,X4,Xj,X18,Xb,X8p,X2z,X2t],[87,269494054905,943930034247,2610000000000,2610000008700,99559567601,1034019682422,1564923188590,974827265710,3984210977934,37509827889,72680080053,135874122327,860530810380,4698075095288,1787041182044,14049909140]⟩,⟨[Xj6,X0,X5,X6,Xe,X3,Xa,X2,Xl,X2e,X4,Xj,X18,Xb,X8p,X2z,X2y],[201,622624195815,4819977022791,4755172704290,1274827295710,6030000020100,146837371583,2388942024906,5659750424300,13563711256322,86660636847,167916047019,313916075721,1988122906740,14326920145244,4571713042722,74049915140]⟩,⟨[Xj6,X0,X5,Xd,X6,Xe,Xa,X8,Xk,X4e,Xl,Xm,X2e,X4,Xj,Xkq,X1w1],[3,qK5,117780747265,5236834026,qJ5,qF1,qI4,qK6,87261796096,qG7,10713250834,79286749166,qL5,qJ6,qJ7,qG7,qJ8]⟩,⟨[Xj6,X0,X5j,X5,Xd,X6,X3,Xa,X17,X2,X1w,X4e,Xl,X2i,X3ht,Xf5,X4h],[1,qI5,qJ9,2197936793,1745611342,qE1,qG8,qC1,11807270550,qQ9,qF1,3109908292,qE1,qB1,7500002000,qK0,qI6]⟩,⟨[Xj6,X0,X5j,X51,X5,Xd,X6,Xa,X17,X2,X1w,X4e,Xl,X2i,X3ht,Xkq,X1w1],[1,qI5,qJ9,qK0,2197936793,1745611342,qE1,qC1,11807270550,qQ9,qF1,35398048215,qE1,qB1,7500002000,qG8,qI6]⟩,⟨[Xj6,X0,X5j,X51,X5,Xd,X6,X3,Xa,X17,X2,X1w,X4e,Xl,X2i,X4xg,X4xh],[1,qI5,qJ9,qK0,2197936793,1745611342,qE1,qG8,qC1,11807270550,qQ9,qF1,403877947,qE1,qB1,5938230479,qI6]⟩]
private theorem Kl:FQ.allOk 16 C11=true:=by decide +kernel
@[reducible] private noncomputable def C12:List FQ.C:=[⟨[Xj6,X0,X5j,X51,X5,Xd,X6,X3,X1g,Xk,Xq,X4e,Xl,Xm,X16,Xes,Xt1,X28],[2,qB8,qC6,qB9,98759468849,78005476955,qA9,qB0,1937636043,22897017364,6922948458,1144163191,33227710550,19849340992,99025475356,-14718700087,qC0,997062483]⟩,⟨[Xj6,X0,X5j,X51,X5,Xd,X6,X3,X17,X4e,Xm,Xf,Xee,X16,Xes,Xt1,X4v,X28],[2,qB8,qC6,qB9,171209515111,126734275849,qA9,qB0,1182210866,3727677915,qL6,33591144616,14673492630,51588433824,-17302214811,qC0,645878681,997062483]⟩,⟨[Xj6,X0,X5j,X51,X5,Xd,X6,X3,X2k,X1e,X2,X4e,Xl,Xes,Xt1,X4v,Xb,Xh2],[1,qI5,qJ9,qK0,45925435479,57015766915,qE1,qG8,29985285875,9097074782,qO1,7870805395,18457343113,-14658073843,qI6,qP6,qQ7,37322032190]⟩,⟨[Xj6,X0,X5j,X51,X9,Xd,X6,X3,X8,X1e,Xk,X4e,Xm,Xes,Xt1,X96,Xj1,X5b],[2,qB8,qC6,qB9,121517470339,2934692526,qA9,qB0,3988249932,131426903108,37966507008,qN2,42753820916,qG9,qC0,51995524820,qC1,118664542270]⟩,⟨[Xj6,X0,X5j,X51,X9,X5,X6,X3,X2k,X2,X4e,Xl,Xf,Xes,Xt1,Xb,Xbw,X2ev],[2,qB8,qC6,qB9,227804911890,241138999718,qA9,qB0,14673492630,qB1,4759967829,121599234796,qP7,-18334504725,qC0,qC4,qC1,11152835696]⟩,⟨[Xj6,X0,X5j,X51,X9,X5,Xd,X6,X3,X1g,X2,Xf,Xes,Xt1,Xb,Xbw,X2ew,X1i3],[4,12390531260,1724589788,3341612876,95023413148,384454715236,272545454852,qV0,qV1,4891164210,qS2,119941143500,14722125,6247086084,qO2,qP6,65735284388,27163795917]⟩,⟨[Xj6,X0,X5j,X51,X9,X5,X6,X3,X2k,X2,Xl,X16,Xes,Xt1,Xb,Xbw,Xzd,X4xi],[2,qB8,qC6,qB9,129390280098,27580482590,qA9,qB0,9097074782,qB1,116022816948,qP7,qG9,qC0,qC4,qC1,qN2,5576417848]⟩,⟨[Xj6,X0,X5j,X51,X5,X6,X3,X2k,X2,Xl,Xf,Xes,Xt1,Xb,Xbw,Xzd,X3hu,X2ey],[2,qB8,qC6,qB9,468943911608,qA9,qB0,242478404520,qB1,349404146686,qP7,-132236960670,qC0,qC4,qC1,118662423774,227804911890,466762659476]⟩,⟨[Xj6,X0,X5j,X51,X5,X6,X3,X2k,X2,Xl,Xf,Xes,Xt1,Xb,Xbw,X3hu,X2ez,X24l],[2,qB8,qC6,qB9,468943911608,qA9,qB0,242478404520,qB1,349404146686,qP7,-13574536896,qC0,qC4,qC1,227804911890,7887035620,474649695096]⟩,⟨[Xj6,X0,X5j,X51,X9,X5,X6,X3,X2k,X1g,X2,Xl,Xf,Xes,Xt1,Xb,Xbw,X1qz],[12,37171593780,5173769364,10024838628,1295846150760,1367963642108,360000000000,360000001200,64379848920,3943517810,142623404472,753256515636,552962977260,-81447221376,18741258252,118693904880,6832336673,4066306404]⟩,⟨[Xj6,X0,X5j,X51,X5,Xd,Xg,X6,X3,X2k,X1e,X2,X4e,Xes,Xt1,Xb,Xx2,Xjy],[2,qB8,qC6,qB9,39855346138,98950695236,24863167014,qA9,qB0,37322032190,15979522110,qB1,qN2,qG9,qC0,qC4,1132426978,334922285]⟩,⟨[Xj6,X0,X5j,X51,X9,X5,Xd,X6,X3,X2,X4e,Xf,Xee,Xes,Xt1,Xb,X96,Xdl],[2,qB8,qC6,qB9,65705856138,174812850436,129231413558,qA9,qB0,qB1,qN2,52338392988,7632178762,qG9,qC0,qC4,qL6,qC1]⟩,⟨[Xj6,X0,X5j,X51,X9,X5,Xd,Xg,X6,X3,X2k,X2,X4e,Xf,Xes,Xt1,Xb,Xpw],[4,12390531260,1724589788,3341612876,68417442440,306196087876,243198469592,36388299128,qV0,qV1,19564656840,qS2,3943517810,90594158240,-31092591602,6247086084,qO2,qP6]⟩,⟨[Xj6,X0,X5j,X51,X9,X5,Xd,Xg,X6,X3,X2k,X2,X4e,Xf,Xes,Xt1,Xb,Xti],[8,24781062520,3449179576,6683225752,175964198560,690650803112,486396939184,72776598256,240000000000,240000000800,19564656840,95082269648,7887035620,220317630160,-62185183204,12494172168,79129269920,qP6]⟩,⟨[Xj6,X0,X5j,X51,X5,Xd,X6,X3,X2k,X1e,X2,X4e,Xl,Xes,Xt1,X4v,Xb,X7g],[18,qS3,qT9,qS4,378793452342,821012627425,qV2,qP8,315802952610,387679539216,213935106708,11047384445,89638966799,-133218216509,qS5,1339689140,178040857320,qS6]⟩,⟨[Xj6,X0,X5j,X51,X5,Xd,X6,X3,X2,X4e,Xl,Xee,X16,Xes,Xt1,Xb,X96,Xj2],[2,qB8,qC6,qB9,70136064460,76568159873,qA9,qB0,qB1,qN2,52663253685,7632178762,52338392988,qG9,qC0,qC4,qL6,qC1]⟩]
private theorem Kc:FQ.allOk 17 C12=true:=by decide +kernel
@[reducible] private noncomputable def C13:List FQ.C:=[⟨[Xj6,X0,X5j,X51,X9,X5,X6,X3,X2k,X2,X4e,Xl,X16,Xes,Xt1,Xb,X6h,Xju],[10,30976328150,4311474470,8354032190,521481998910,193666591430,300000000000,300000001000,268542087830,118852837060,9858794525,580114084740,185370177320,-77731479005,15617715210,98911587400,2788208924,4548537391]⟩,⟨[Xj6,X0,X5j,X51,X5,Xd,Xg,X6,X3,X2k,X2,X4e,Xm,X16,Xes,Xt1,Xb,Xkx],[2,qB8,qC6,qB9,94462929918,121599234796,2214627454,qA9,qB0,14673492630,7791045302,qN2,15979522110,45297079120,qG9,qC0,3802795370,qC1]⟩,⟨[Xj6,X0,X5j,X51,X9,X5,Xd,X6,X3,X1e,X2,X4e,X16,Xes,Xt1,Xb,X6h,Xit],[22,68147921930,9485243834,18378870818,149085589349,643522264788,1293571104866,660000000000,660000002200,200135645204,261476241532,21689347955,615655811360,-171009253811,34358973462,217605492280,qI4,11738794104]⟩,⟨[Xj6,X0,X5j,X51,X5,Xd,Xg,X6,X3,X2k,X1e,X2,X4e,X16,Xes,Xt1,Xb,Xic],[4,12390531260,1724589788,3341612876,125007771396,243198469592,14211583328,qV0,qV1,19564656840,22176715800,qS2,3943517810,90594158240,-31092591602,6247086084,qO2,qP6]⟩,⟨[Xj6,X0,X5j,X51,X5,Xd,Xg,X6,X3,X2k,X1e,X2,X4e,X16,Xes,Xt1,Xb,Xhy],[8,24781062520,3449179576,6683225752,250015542792,486396939184,28423166656,240000000000,240000000800,19564656840,44353431600,95082269648,7887035620,220317630160,-62185183204,12494172168,79129269920,qP6]⟩,⟨[Xj6,X0,X5j,X51,X5,Xd,X6,X3,X2k,X1e,X2,X4e,Xl,Xes,Xt1,X4v,Xb,X6w],[24,74343187560,10347538728,20049677256,878278258356,1163107228915,720000000000,qV3,719646861000,218329794768,285246808944,2289168530,424315218617,-165183611282,37482516504,4274387666,237387809760,qS6]⟩,⟨[Xj6,X0,X5j,X51,X9,X5,Xd,Xg,X12,X6,X1g,X8l,X4e,Xm,Xf,Xes,Xkq,X1w1],[4,12390531260,1724589788,3341612876,44717046567,514365432602,312866706802,6116421922,4872334569,qV0,4872334569,332354161,126406001950,49535259790,110309452208,-14813817090,qV1,6247086084]⟩,⟨[Xj6,X0,X5j,X51,X5,Xd,X6,X3,X1g,Xk,Xq,X4e,Xl,Xm,X16,X1jg,Xk1,X28],[2,qB8,qC6,qB9,98759468849,78005476955,qA9,qB0,1937636043,22897017364,6922948458,6492234152,33227710550,19849340992,99025475356,14718700087,qC0,997062483]⟩,⟨[Xj6,X0,X5j,X51,X5,Xd,X6,X3,X17,X4e,Xl,Xm,Xee,X16,X1jg,Xk1,X4v,Xb4],[18,qS3,qT9,qS4,1304161089138,1182939446054,qV2,qP8,80434271604,11874207320,325585092814,163747346076,132061433670,487438710720,109190350759,qS5,8139387256,qQ9]⟩,⟨[Xj6,X0,X5j,X51,X5,Xd,X6,X3,X2k,X1e,X2,X4e,Xl,X1jg,Xk1,X4v,Xb,Xh2],[1,qI5,qJ9,qK0,45925435479,57015766915,qE1,qG8,29985285875,9097074782,qO1,17843564675,18457343113,14658073843,qI6,qP6,qQ7,37322032190]⟩,⟨[Xj6,X0,X5j,X51,X9,X5,Xd,X6,X3,X2k,X2,X4e,Xf,X1jg,Xk1,X4v,Xb,Xj1],[30,qF6,qE3,qE9,588683359265,3617084995770,1991281057380,900000000000,qD4,52809854010,356558511180,66447205220,1392573209160,205312347775,qE4,5576417848,296734762200,13645612173]⟩,⟨[Xj6,X0,X5j,X51,X5,Xd,X6,X3,X2k,X1e,X2,X4e,Xl,X1jg,Xk1,X4v,Xb,X7g],[18,qS3,qT9,qS4,378793452342,821012627425,qV2,qP8,315802952610,387679539216,213935106708,59929938820,89638966799,133218216509,qS5,1339689140,178040857320,qS6]⟩,⟨[Xj6,X0,X5j,X51,X5,Xd,X6,X3,X2,X4e,Xl,Xee,X16,X1jg,Xk1,Xb,X96,Xj2],[2,qB8,qC6,qB9,70136064460,76568159873,qA9,qB0,qB1,8147425580,52663253685,7632178762,52338392988,qS7,qC0,qC4,qL6,qC1]⟩,⟨[Xj6,X0,X5j,X51,X5,Xd,X6,X3,X2k,X1e,X2,X4e,Xl,X1jg,Xk1,X4v,Xb,X6h],[30,qF6,qE3,qE9,1041864774660,1393235733835,900000000000,qD4,787592479680,272912243460,356558511180,50120521780,535059277295,197149006055,qE4,7209086192,296734762200,qS6]⟩,⟨[Xj6,X0,X5j,X51,X5,Xd,X6,X3,X2k,X1e,X2,X4e,Xl,X1jg,Xk1,X4v,Xb,X6w],[24,74343187560,10347538728,20049677256,878278258356,1163107228915,720000000000,qV3,719646861000,218329794768,285246808944,55025230300,424315218617,165183611282,37482516504,4274387666,237387809760,qS6]⟩,⟨[Xix,X0,X6s,X5m,X6,Xe,X4,Xa,X17,X2,Xr,X6a,Xbb,Xh,X46,X1ap,X4xj,Xoi],[6,qL7,qK7,qK8,164049906140,15950093860,qI7,qR0,37108402746,qO3,81585502134,2772827405,45064823168,31900169720,126673358612,31900139720,5356637417,qK9]⟩]
private theorem Kd:FQ.allOk 17 C13=true:=by decide +kernel
@[reducible] private noncomputable def C14:List FQ.C:=[⟨[Xix,X0,X5m,X5,Xd,X6,Xe,X4,Xa,X17,X2,X6a,Xbb,Xh,X1k6,Xj,Xoi,X2g],[6,qL7,qK8,76987996198,190473638052,164049906140,15950093860,qI7,qR0,118693904880,qO3,158576573002,235538461220,30000,5356637417,qK7,qK9,158573498332]⟩,⟨[Xix,X0,X6,Xe,X4,Xa,X1e,X2,X30,X1r,X6a,Xh,Xv,X3o,X8h,X14f,X12m,X29z],[3,qK5,qJ5,qF1,qG7,qI4,42483724965,qK6,26533655105,6279642230,17991,48763382195,qL5,3989726866,40804267722,qJ6,qJ7,qJ8]⟩]
private theorem K16:FQ.allOk 17 C14=true:=by decide +kernel
@[reducible] private noncomputable def C15:List FQ.C:=[⟨[Xj6,X0,X5j,X51,X9,X5,X6,X3,X2k,X2,Xre,Xl,Xf,Xes,Xt1,Xb,Xbw,Xzd,X4xk],[2,qB8,qC6,qB9,233381329738,235562581870,qA9,qB0,9097074782,qB1,5576417848,116022816948,qP7,qG9,qC0,qC4,qC1,qN2,5576417848]⟩,⟨[Xix,X0,X6s,X5m,X5,Xd,X6,X4,Xa,X5y,X17,X2,X2f,X1w,X6a,Xbb,Xh,X3hv,X2g],[1,qI5,qJ9,qK0,2374391753,31913238554,qE1,qG8,1462937889,4411374,11741099940,qQ9,4411374,8027983418,22431838247,33904421258,4416374,qI6,23752921916]⟩,⟨[Xix,X0,X6s,X5m,X5,Xd,X3i,X6,Xe,X4,Xa,X2,X2f,X6a,Xbb,Xh,Xb3,X3hv,X9v],[30,qF6,qE3,qE9,qE5,qP9,qQ0,qQ1,qE6,qD4,qF7,qF8,qE7,199220822442,qM0,150000,59216790621,qE4,475720494996]⟩,⟨[Xix,X0,X5m,X6,Xe,X4,Xa,Xk,X2,X2f,X6a,Xbb,Xh,X1ap,X4r,X1k6,Xj,Xoi,X9v],[22,68147921930,18378870818,589350440628,70649559372,660000002200,32281683786,243243664978,43870749252,226151549846,11273790,153071803064,141299052744,141298942744,189653904190,25723944805,9485243834,34358973462,226151549846]⟩,⟨[Xix,X6s,X5m,X5,Xd,X6,X4,X5y,X17,X2,X2f,Xqr,X6a,Xh,X46,X1ap,X4r,X4xl,Xoi],[2,qC6,qB9,34814997734,73246178578,qA9,qB0,qQ8,30760539382,3988249932,qQ8,qB8,5880930219,17729469728,21007579518,14794761202,51166476172,6742200223,qC0]⟩,⟨[Xix,X0,X5,Xd,X6,Xe,X4,Xa,X17,X2,X6a,Xbb,Xh,Xv,Xn7,Xwq,X1da,Xha,X8v],[3,qK5,38493998099,95236819026,qJ5,qF1,qG7,qI4,59346952440,qK6,56878388118,117769230610,15000,qL5,qJ7,qJ6,38349932242,qJ8,39643374583]⟩,⟨[Xix,X0,X5,Xd,X6,Xe,X4,Xa,X17,X2,X6a,Xbb,Xh,Xv,Xu3,X1db,X1fp,X4xm,X8v],[3,qK5,38493998099,95236819026,qJ5,qF1,qG7,qI4,59346952440,qK6,45754680689,117769230610,15000,qL5,qJ7,37137164926,qJ6,qJ8,39643374583]⟩,⟨[Xix,X0,X5,Xd,X6,Xe,X4,Xa,X17,X2,X6a,Xbb,Xh,Xv,X1fq,X1fp,X32y,X29z,X8v],[3,qK5,38493998099,95236819026,qJ5,qF1,qG7,qI4,59346952440,qK6,32044088578,117769230610,15000,qL5,39643374583,qJ6,qJ7,qJ8,39643374583]⟩,⟨[Xix,Xd,X6,Xe,X4,Xa,X1e,X2,Xr,X1w,Xqr,X6a,Xh,Xv,Xwq,Xu3,X1k5,X4xn,X8v],[6,8618732794,179014827347,985172653,qI7,qR0,90927452629,qO3,73799141259,44894763621,qL7,34740242424,90927482629,36391470875,qK7,qK8,42339510438,qK9,26340562248]⟩,⟨[Xix,X0,X5m,X5,Xd,Xe,X4,Xa,X2,X2f,X6a,Xbb,Xh,X8r,X7k,X29,X1k6,Xj,Xoi],[18,qS3,qS4,1365870901686,349517452344,53011730896,qP8,26412286734,35894249388,118693904880,9224010,479550472532,243494224552,243494134552,383778712172,-362188039432,140397704185,qT9,qS5]⟩,⟨[Xix,X0,X6s,X5m,X5,Xd,X3i,X6,X4,Xa,X2,X2f,X6a,Xbb,Xh,X8r,X29,X1fr,Xky],[30,qF6,qE3,qE9,qE5,qM1,qO4,qM2,qD4,qF7,qF8,qE7,21570450579,qM0,qM3,qE6,qK1,qM4,qE4]⟩,⟨[Xix,X0,X5,Xd,X12,X6,X4,Xa,X2,Xq,Xsx,Xzu,Xh,X39,Xn,X1t2,Xj,X14g,X1yo],[30,qF6,qE5,qM1,qO4,qM2,qD4,qF7,qF8,qE7,350179938,qM0,qM3,qE6,qK1,qM4,qE3,qE9,qE4]⟩,⟨[Xix,X0,X6s,X5,Xd,X6,X4,Xa,X2,X2f,Xbb,Xh,X8r,X29,Xsl,X18,Xrf,X33j,X33k],[21,65050289115,9054096387,435831617501,68441426846,324047792110,630000002100,30814334523,41876624286,138476222360,340896832862,237510718044,152976103945,-313263353458,66368547295,17543467599,32797201941,25631312681,3820285528]⟩,⟨[Xix,X0,X6s,X5,Xd,X6,Xe,X4,Xa,X2,X2f,Xbb,Xh,X29,Xsl,X18,Xrf,X33l,X33m],[45,139393476675,19401635115,278313020595,409832689594,1131462708650,218537291350,1350000004500,66030716835,89735623470,296734762200,676148809060,27241758106,-644106412445,131349434789,37593144855,70279718445,166875441846,180496208399]⟩,⟨[Xix,X0,X6s,X5,Xd,X6,X4,Xa,X2,X2f,Xbb,Xh,X8r,X29,Xsl,X18,Xrf,X33n,X2f1],[69,213736664235,29749173843,1432018171789,275088440862,1064728459790,2070000006900,101247099147,137594622654,454993302040,1131004695198,730182892348,502635770105,-1034751426402,220251104271,57642822111,107762234949,77122354257,3820285528]⟩,⟨[Xix,X0,X6s,X5,X6,Xe,X4,Xa,X2,X2f,Xbb,Xh,X8r,X29,Xsl,X18,Xrf,X2f2,X2f3],[24,74343187560,10347538728,354568873216,466023269792,47841467976,qV3,35216382312,47858999184,158258539840,583690065033,301818126184,103067631116,-261326170956,114668505261,20049677256,37482516504,198750375068,387471864897]⟩]
private theorem Ke:FQ.allOk 18 C15=true:=by decide +kernel
@[reducible] private noncomputable def C16:List FQ.C:=[⟨[Xix,X0,X6s,X5,X6,Xe,X4,Xa,X2,X2f,Xbb,Xh,X8r,X29,Xsl,X18,Xrf,X2f4,X33p],[24,74343187560,10347538728,354568873216,466023269792,47841467976,qV3,35216382312,47858999184,158258539840,335252096198,301818126184,103067631116,-330843118987,64980911494,20049677256,37482516504,59716479006,69516948031]⟩,⟨[Xix,X0,X6s,X5,Xd,X3i,X4,Xa,X2,X2f,Xbb,Xh,X8r,X29,Xsl,X18,Xrf,X33q,X4xo],[12,37171593780,5173769364,804557139332,349432096380,185170166920,360000001200,17608191156,23929499592,79129269920,428989674234,10567867620,qQ2,-423063308739,84763180974,10024838628,18741258252,21236128101,126959936178]⟩,⟨[Xix,X0,X6s,X5,Xd,X3i,X6,X4,Xa,X2,X2f,Xbb,Xh,X8r,X29,Xsl,X18,Xrf,X4xp],[3,qK5,qJ6,73722516227,23649639792,3820285528,42472256202,qG7,qI4,qK6,qC4,54157098306,23878095006,23763871899,-47366474907,10572731193,qJ7,qJ8,114208107]⟩,⟨[Xix,X0,X6s,Xc,X5,Xd,X3i,X4,Xa,X2,X2f,Xbb,X8r,X29,Xsl,X18,Xrf,X33r,X33s],[21,65050289115,9054096387,595755033096,1407974993831,629999937000,324047792110,630000002100,30814334523,41876624286,138476222360,803822250162,315000000000,-544726062108,158953630755,17543467599,32797201941,42472256202,275270208564]⟩,⟨[Xix,X0,X6s,Xc,X5,Xd,X3i,X4,Xa,X2,X2f,X6a,Xbb,X8r,X29,Xsl,X18,Xrf,X33t],[6,qL7,qK7,121676002368,402278569666,179999982000,92585083460,qI7,qR0,qO3,qO2,7078709367,221573546484,90000000000,-151591040964,42381590487,qK8,qK9,70558677456]⟩,⟨[Xix,X0,X5m,X5,Xd,X6,X4,X5y,X2f,X6a,Xh,X49,X29,Xu,X8h,Xf2,Xj,Xrf,Xzv],[18,qS3,qS4,1367444949612,1190156629162,qV2,qP8,24418161768,135976321252,7629210266,224610150216,190221273618,469076286200,87139997716,422093084260,-76632801735,qT9,qS5,qQ9]⟩,⟨[Xix,X0,X5m,Xc,X5,Xd,X6,X4,X2,X6a,X29,Xu,X8h,Xf2,Xj,Xrf,Xb,Xl8,Xal],[2,qB8,qB9,13925464062,163131432078,93748286672,qA9,qB0,qB1,5535383398,28598966692,32119623626,qO5,qG9,qC6,qC0,qC4,13925474062,qC1]⟩,⟨[Xix,X0,X5m,Xc,Xd,X6,X4,X2,X6a,X49,X29,X2u,X8h,Xf2,Xj,Xrf,Xb,X34,Xil],[2,qB8,qB9,48578401636,99494634504,qA9,qB0,qB1,5535383398,20966787930,48226871160,11152835696,qO5,qG9,qC6,qC0,qC4,11052300146,qC1]⟩,⟨[Xix,X0,X5m,X5,Xd,X6,X4,X2,X6a,Xh,X49,X29,X8h,Xf2,Xj,Xrf,Xb,Xff,Xfg],[2,qB8,qB9,216280125866,68544437054,qA9,qB0,qB1,15317711818,206831037910,71248937306,210226154984,162659405892,-30219788431,qC6,qC0,qC4,qL6,qQ8]⟩,⟨[Xix,X0,X6s,X5m,X5,Xd,X6,X4,X5y,X2f,X6a,Xh,X49,X29,Xu,X8h,Xzw,Xoi,Xbi],[6,qL7,qK7,qK8,314564464779,233754552777,qQ2,qI7,5812908129,37570509994,296399589,116746674358,95977798984,271131732332,25944693736,239960804172,44156100261,qK9,2991187449]⟩,⟨[Xix,X0,X6s,X5m,Xc,X5,Xd,X6,X4,X2,X6a,X29,Xu,X8h,Xzw,Xoi,Xb,Xl8,Xal],[2,qB8,qC6,qB9,13925464062,163131432078,93748286672,qA9,qB0,qB1,1478126053,28598966692,32119623626,qO5,qS7,qC0,qC4,13925474062,qC1]⟩,⟨[Xix,X0,X6s,X5m,Xc,Xd,X6,X4,X2,X6a,X49,X29,X2u,X8h,Xzw,Xoi,Xb,X34,Xil],[2,qB8,qC6,qB9,48578401636,99494634504,qA9,qB0,qB1,1478126053,20966787930,48226871160,11152835696,qO5,qS7,qC0,qC4,11052300146,qC1]⟩,⟨[Xix,X0,X6s,X5m,X5,Xd,X6,X4,X2,X6a,Xh,X49,X29,X8h,Xzw,Xoi,Xb,Xff,Xfg],[2,qB8,qC6,qB9,216280125866,68544437054,qA9,qB0,qB1,25933947103,206831037910,71248937306,210226154984,162659405892,30219788431,qC0,qC4,qL6,qQ8]⟩,⟨[Xix,X0,X6s,X5m,X5,Xd,X6,X4,X5y,X2f,X6a,Xh,X49,X29,Xu,X8h,Xoi,X14h,Xbi],[6,qL7,qK7,qK8,314564464779,233754552777,qQ2,qI7,5812908129,37570509994,44452499850,116746674358,95977798984,271131732332,25944693736,239960804172,qK9,44156100261,2991187449]⟩,⟨[Xix,X0,X6s,X5m,Xc,X5,Xd,X6,X4,X2,X6a,X29,Xu,X8h,Xoi,X14h,Xb,Xl8,Xal],[2,qB8,qC6,qB9,13925464062,163131432078,93748286672,qA9,qB0,qB1,17024421854,28598966692,32119623626,qO5,qC0,qS7,qC4,13925474062,qC1]⟩,⟨[Xix,X0,X6s,X5m,Xc,Xd,X6,X4,X2,X6a,X49,X29,X2u,X8h,Xoi,X14h,Xb,X34,Xil],[2,qB8,qC6,qB9,48578401636,99494634504,qA9,qB0,qB1,17024421854,20966787930,48226871160,11152835696,qO5,qC0,qS7,qC4,11052300146,qC1]⟩]
private theorem K6:FQ.allOk 18 C16=true:=by decide +kernel
@[reducible] private noncomputable def C17:List FQ.C:=[⟨[Xix,X0,X6s,X5m,X5,Xd,X6,X4,X2,X6a,Xh,X49,X29,X8h,Xoi,X14h,Xb,Xff,Xfg],[2,qB8,qC6,qB9,216280125866,68544437054,qA9,qB0,qB1,56153735534,206831037910,71248937306,210226154984,162659405892,qC0,30219788431,qC4,qL6,qQ8]⟩,⟨[Xix,X6s,X5m,X5,Xd,X3i,X6,X4,Xa,X2,X2f,X6a,Xh,X8r,X29,Xn2,X1s,X1k4,X2fg],[30,qE3,qE9,qE5,qM1,qO4,qM2,qD4,qF7,qF8,qE7,161260260375,qM3,qE6,qK1,qT0,-92928984450,qE4,qM4]⟩,⟨[Xix,X5m,X5,Xd,X3i,X6,X4,Xa,X2,X2f,X6a,Xh,X8r,X29,Xn2,X1s,X1k4,X2fh,Xj],[30,qE9,qE5,qM1,qO4,qM2,qD4,qF7,qF8,qE7,68124747534,qM3,qE6,qK1,qT0,-92928984450,qE4,qM4,qE3]⟩,⟨[Xix,X6s,X5m,X5,Xd,X6,X4,X5y,X2,X2f,X6a,Xh,X49,X29,Xu,Xn2,X1s,X1k4,Xw6],[6,qK7,qK8,503009274066,402258112404,qQ2,qI7,qR0,qO3,qO2,3637606881,54928800412,46124674834,107613485120,45885943396,93751009458,-18585796890,qK9,20226600669]⟩,⟨[Xix,X6s,X5m,X5,Xd,X3i,X6,X4,Xa,X2,X2f,Xqr,X6a,Xh,X8r,X29,X18m,X1k4,X2fi],[30,qE3,qE9,qE5,qM1,qO4,qM2,qD4,qF7,qF8,qE7,qF6,68238955641,qM3,qE6,qK1,qT0,qE4,qM4]⟩,⟨[Xix,X5,Xd,X12,X6,X4,Xa,X2,Xq,X1ka,Xsx,Xh,X39,Xn,X2fj,X1yo,X2fk,Xj,X14g],[30,qE5,qM1,qO4,qM2,qD4,qF7,qF8,qE7,qF6,165539370,qM3,qE6,qK1,qT0,qE4,qM4,qE3,qE9]⟩,⟨[Xix,X6s,X5m,X5,Xd,X6,X4,X5y,X2,X2f,Xqr,X6a,Xh,X49,X29,Xu,X18m,X1k4,X2fl],[6,qK7,qK8,503009274066,402258112404,qQ2,qI7,qR0,qO3,qO2,qL7,12660404547,54928800412,46124674834,107613485120,45885943396,93751009458,qK9,20226600669]⟩,⟨[Xix,X6s,X5m,X5,Xd,X6,X4,Xa,X2,X2f,Xqr,X6a,Xh,X49,X8r,X29,Xu,X1ny,X1k4],[3,qJ6,qJ7,101835012207,37975030930,84763180974,qG7,qI4,qK6,qC4,2230801390,10341096049,5732418340,3113993827,2618409513,-13058745512,29128657763,7062097055,qJ8]⟩]
private theorem Km:FQ.allOk 18 C17=true:=by decide +kernel
@[reducible] private noncomputable def C18:List FQ.C:=[⟨[Xix,X0,X5,Xd,X12,X6,Xe,X4,Xa,X2,Xq,Xsx,Xzu,Xh,Xv,Xj,X14g,X1k7,X4xq,Xqs],[30,qF6,qE5,qP9,qQ0,qQ1,qE6,qD4,qF7,qF8,qE7,211993509933,qM0,150000,qV4,qE3,qE9,qM5,qE4,qM5]⟩,⟨[Xix,X0,X5,Xd,X12,X6,Xe,X4,Xa,X2,Xq,Xsx,Xzu,Xh,Xv,X1fs,X1k8,X1ft,X4xr,Xqs],[30,qF6,qE5,qP9,qQ0,qQ1,qE6,qD4,qF7,qF8,qE7,378260057724,qM0,150000,qV4,qE9,93868027179,qE3,qE4,qM5]⟩,⟨[Xix,X0,X5,Xd,X12,X6,Xe,X4,Xa,X2,Xq,Xsx,Xzu,Xh,Xv,X1k9,X1ft,X341,X2ms,Xqs],[30,qF6,qE5,qP9,qQ0,qQ1,qE6,qD4,qF7,qF8,qE7,518657758695,qM0,150000,qV4,qM5,qE3,qE9,qE4,qM5]⟩,⟨[Xix,X5,Xd,X12,X6,Xe,X4,Xa,X2,Xq,X1ka,Xsx,Xh,Xv,X14g,X1aq,X1fs,X1yp,X4xs,Xqs],[30,qE5,qP9,qQ0,qQ1,qE6,qD4,qF7,qF8,qE7,qF6,1035733389675,150000,qV4,12772687491,qE3,12289409079,636327297222,qE4,qM5]⟩]
private theorem K10:FQ.allOk 19 C18=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uChE {P:ℤ} (hp0:2048≤P):Rules53 .p P ⟨30000003000,3000,-29547674549,1745606342,30000008000,-30000000000,-6229440588,0,3097632815,30000005000,1467349263,1994124966,-13601422574,30000000100,431147447,835403219,1561771521⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:2048≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hc
  have s:=h.q.hv.1
  have y:=h.q.hL
  have o:=h.q.hX
  have d:=h.q.hv.2
  have u2:=h.limit
  have u4:=h.q.he.1
  have u8:=h.pay.pos
  have u9:=hz.hw
  have v1:=h.q.hr
  have v6:=h.pay.floor
  have y2:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  refine LB fun ζ=>?_
  rcases cost with ⟨l,m,u3,u7⟩|⟨l,m,u3,u7,y1⟩|⟨l,m⟩|⟨l,m,u3⟩|⟨l,m⟩|⟨l,m,u3⟩|⟨l,m,u3⟩|⟨l,m⟩
  ·rcases h.ucJ with ⟨x,u5⟩|⟨x,u5⟩|⟨x,u5,v0,v2⟩|⟨x,u5,v0,v2⟩|⟨x,u5,v0,v2⟩|⟨x,u5,v0,v2⟩|⟨x,u5,v0,v2⟩;obtain j|j:=h.byT74 0;exact FQ.f15 Kw 0 ζ n s d h.bi h.so h.cz u8 ez ezr l m u3 u7 x j;exact FQ.f15 Kw 1 ζ n s v1 h.bi h.so h.cz u8 re ez ezr l m u3 u7 j;obtain j|j:=step53 k (-1);exact FQ.f15 Kw 2 ζ n u4 s v1 h.so h.cz u8 ut ez l m u3 u7 x j;obtain t|t:=step53 e 0;exact FQ.f15 Kw 3 ζ n v1 h.bi h.cz u8 y2 un ezr erz l m u3 u7 j t;exact FQ.f15 Kw 4 ζ n h.q.hi h.bi h.cz u8 re ut ez erz l m u3 u7 x t;exact q0 Kl 0 ζ n h.q.he.2 h.q.hi h.bi h.cz u8 ut ez erz l m u3 u7 x u5 v0;exact q0 Kl 0 ζ n h.q.he.2 h.q.hi h.bi h.cz u8 ut ez erz l m u3 u7 x u5 v0;exact q0 Kl 1 ζ n h.q.hi s h.bi h.cz u8 ut ez erz l m u3 u7 x u5 v0;exact q0 Kl 2 ζ n s h.bi h.cz u8 ut ez erz l m u3 u7 x u5 v0 v2;exact q0 Kl 3 ζ n s h.bi h.so h.cz u8 ut ez l m u3 u7 x u5 v0 v2
  ·exact q0 Kl 4 ζ n s d h.bi h.so u8 y2 un hmin ez ezr l m u3 u7 y1
  ·rcases h.noGPay with x|⟨x,u5⟩|x;exact FQ.f9 Kz 0 u4 s d h.b0 h.so hmin az u9 l x;rcases h.cash67 with j|⟨j,u0⟩;exact g0 Y8 0 x j;exact j0 Kc 0 ζ n y o s d h.bi h.cz v6 un av hmin ez ezr u9 l m u0;rcases h.ucJ with ⟨j,u0⟩|⟨j,u0⟩|⟨j,u0,u6,u1⟩|⟨j,u0,u6,u1⟩|⟨j,u0,u6,u1⟩|⟨j,u0,u6,u1⟩|⟨j,u0,u6,u1⟩;rcases h.cash67 with t|⟨t,v3⟩;exact g0 Y8 0 j t;exact j0 Kc 1 ζ n y o s d h.bi h.cz um hmin ezr erz az u9 l m x v3;exact j0 Kc 2 ζ n y o s d h.bi h.cz u2 re ut hmin ez l m x j u0;rcases h.ucM with t|t|t|t|⟨t,v3⟩|t|t|t;exact g0 Y8 1 j t;exact p0 Y1 0 u0 t;exact j0 Kc 3 ζ n y o u4 d h.bi h.cz y2 re un hmin ezr l m u6 u1 t;obtain v7|v7:=ubV hwke (by decide) 426;exact j0 Kc 4 ζ n y o u4 s h.bi h.cz u2 ut hmin ez erz l m j t v7;obtain v4|v4:=h.byH74 128;exact j0 Kc 5 ζ n y o u4 s d h.bi h.cz v6 ut erz l m j t v7 v4;obtain y0|y0:=ubS (ubj a) (by decide) 344;exact f0 Ke 0 ζ n y o u4 s h.bi h.cz u2 ut ay ez erz l m j t v4 y0;obtain v5|v5:=step53 a 690;exact j0 Kc 6 ζ n y o u4 s h.bi h.cz u2 ut ez u9 l m j t v4 v5;obtain v8|v8:=ubV hwke (by decide) 430;exact j0 Kc 7 ζ n y o s h.bi h.cz u2 ut ez erz l m j t v4 v5 v8;obtain v9|v9:=h.byR74 172;exact j0 Kc 8 ζ n y o s h.bi h.cz u2 ut ez erz l m j t v5 v8 v9;exact j0 Kc 9 ζ n y o u4 s h.bi h.cz u2 v6 ut ez erz l m j t v9;exact j0 Kc 10 ζ n y o s d v1 h.bi h.cz u2 re ut hmin l m j t v3;exact j0 Kc 11 ζ n y o u4 s d h.bi h.cz ut hmin erz az l m j u6 t;exact j0 Kc 12 ζ n y o u4 s d v1 h.bi h.cz u2 ut hmin erz l m j t;exact j0 Kc 13 ζ n y o u4 s d v1 h.bi h.cz u2 ut hmin erz l m j t;exact j0 Kc 14 ζ n y o s d h.bi h.cz u2 re ut hmin ez l m x j u1;exact j0 Kc 15 ζ n y o s d h.bi h.cz ut hmin ez az u9 l m j u6 u1;rcases h.zero67 with t|t|t|⟨t,v3⟩|t|t|t;exact g0 Y8 1 j t;exact p0 Y1 0 u0 t;exact j0 Kd 0 ζ n y o u4 s h.bi h.cz u2 ut hmin ez u9 l m j u1 t;exact j0 Kd 1 ζ n y o s d v1 h.bi h.cz u2 ut hmin ezr u9 l m j v3;exact j0 Kd 2 ζ n y o u4 s d h.bi h.cz re ut hmin u9 l m j u1 t;exact j0 Kd 3 ζ n y o s d v1 h.bi h.cz u2 re ut hmin u9 l m j t;exact j0 Kd 4 ζ n y o s d v1 h.bi h.cz u2 re ut hmin u9 l m j t;exact j0 Kd 5 ζ n y o s d h.bi h.cz u2 re ut hmin ez l m x j u1
  ·exact j0 Kd 6 ζ n y o u4 s d v1 h.q.ha h.bi v6 rb hmin ezr erz l m u3
  ·rcases h.noGPay with x|⟨x,u5⟩|x;exact FQ.f9 Kz 1 u4 s d h.b0 h.so hmin az u9 l x;rcases h.cash67 with j|⟨j,u0⟩;exact g0 Y8 0 x j;exact j0 Kd 7 ζ n y o s d h.bi h.cz v6 un av hmin ez ezr u9 l m u0;rcases h.ucJ with ⟨j,u0⟩|⟨j,u0⟩|⟨j,u0,u6,u1⟩|⟨j,u0,u6,u1⟩|⟨j,u0,u6,u1⟩|⟨j,u0,u6,u1⟩|⟨j,u0,u6,u1⟩;exact j0 Kd 8 ζ n y o s d h.bi h.cz um hmin ez ezr az u9 l m x u0;exact j0 Kd 9 ζ n y o s d h.bi h.cz u2 re ut hmin ez l m x j u0;exact j0 Kd 10 ζ n y o u4 s d h.bi h.cz u2 ut hmin erz l m x j u1;exact j0 Kd 11 ζ n y o s d h.bi h.cz u2 re ut hmin ez l m x j u1;exact j0 Kd 12 ζ n y o s d h.bi h.cz ut hmin ez az u9 l m j u6 u1;exact j0 Kd 13 ζ n y o s d h.bi h.cz u2 re ut hmin ez l m x j u1;exact j0 Kd 14 ζ n y o s d h.bi h.cz u2 re ut hmin ez l m x j u1
  ·exact q0 Kl 5 ζ n y s d h.bi h.cz u8 um ut uk hmin ez kwz l m u3
  ·exact q0 Kl 6 ζ n y o s d h.bi u8 um ut uk hmin ez kwz l m u3
  ·exact q0 Kl 7 ζ n y o s d h.bi h.cz u8 um ut uk hmin ez kwz l m
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:2048≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hX
  have t:=h.pay.pos
  have x:=h.q.hv.1
  have y:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have o:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  refine LB fun ζ=>?_
  rcases ucN cost hp with ⟨l,j⟩|⟨l,j,n⟩|⟨l,j,n⟩|⟨l,j⟩;rcases hf with m|m;exact f0 Ke 1 ζ h.q.hc h.q.hL s x y h.bi h.cz t h.pay.floor um ut av uk hmin hg ie j m;exact f0 Ke 2 ζ h.q.hc h.q.hL s x y h.q.ha h.bi h.so h.cz t ut av hmin hg ie l j m;exact j0 Kd 15 ζ h.q.hc h.q.hL s h.bi h.so h.cz t um ut uv hmin hg ie gr her j n;rcases hf with m|m;exact j0 K16 0 ζ h.q.hc s x y h.bi h.so h.cz t um ut hmin hg ie l j n m;exact f0 Ke 3 ζ h.q.hc s h.bi h.so h.cz t un ut av hmin hg ie her hw l j n m;exact f0 Ke 4 ζ h.q.hL s x y h.bi h.cz h.pay.floor um ut av cm hmin ie gr her hw l j
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:2048≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.pay.pos
  have m:=h.q.hv.2
  have n:=h.q.hc
  have s:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun ζ=>?_
  obtain g0x0|g0x0:=h.step hg
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩;rcases nu with j|j;exact FQ.f19 K10 0 ζ n s m h.q.ha h.bi h.so h.cz l ut av hmin hg ie hk hL hX wax0 wax1 j;exact f0 Ke 5 ζ n s m h.bi h.so h.cz l um ut hmin hg ie hk hX lmu wax0 wax1 j;rcases nu with j|j;exact FQ.f19 K10 1 ζ n s m h.q.ha h.bi h.so h.cz l ut av hmin hg ie hk xmu wax0 wax1 wax3 j;exact f0 Ke 6 ζ n s m h.bi h.so h.cz l um ut hmin hg ie hk xmu wax0 wax1 wax3 j;rcases nu with j|j;exact FQ.f19 K10 2 ζ n s m h.q.ha h.bi h.so h.cz l ut av hmin hg ie hk wax0 wax1 wax2 wax3 j;exact f0 Ke 7 ζ n s m h.bi h.so h.cz l um ut hmin hg ie hk wax0 wax1 wax2 wax3 j;exact j0 K16 1 ζ n h.bi h.so h.cz l re ut ur ue hmin ie hk rv g0x0 wax0 wax1 wax2
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with j|j;exact FQ.f19 K10 3 ζ s m h.q.ha h.bi h.so h.cz l ut av cm hmin ie hk hX lmu xmu g0x0 y j;exact f0 Ke 8 ζ m h.bi h.so h.cz l re ut uv uk cm hmin ie hk lmu xmu g0x0 y j
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:2048≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=high.eq
  have m:=h.q.hv.1
  have n:=h.q.hv.2
  have t:=h.q.hc
  have x:=h.q.hL
  have d:=h.q.hX
  have u0:=h.pay.pos
  have u2:=h.q.ha
  have u4:=high.w2
  have u5:=h.q.he.2
  have u8:=h.q.hp
  have v7:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=u8;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=u8;have:=l;omega
  have htri:2∣3*r-2*G-e:=by have:=u8;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=u8;omega
  have hrp:2∣r-G-e:=by have:=u8;omega
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  refine LB fun ζ=>?_
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact FQ.f9 Kz 2 m n u2 h.b0 h.so hmin hg hw l wax0
   ·exact FQ.f9 Kz 3 m n u2 h.b0 h.so hmin hg hw l wax0
   ·exact f0 Ke 9 ζ t d m n h.so h.cz u0 ut av hmin hg ie la hw l wax0 wax1 wax2
   ·exact f0 Ke 10 ζ t x d m n u2 h.bi h.cz u0 ut av hmin hg ie la l wax0 wax1
   ·exact f0 Ke 11 ζ t m n u2 h.bi h.cz u0 ut av hmin hg ie la l wax0 wax1 wax2 wax3
   ·obtain j|j:=ubV hgre (by decide) (-101);obtain u3|u3:=ubV hkpe (by decide) 334;exact f0 Ke 12 ζ t x m n h.bi h.cz u0 ut av hg ie la l wax0 wax1 wax2 j u3;obtain u9|u9:=ubV hgap (by decide) 309;exact f0 Ke 13 ζ t x m n h.bi h.so h.cz u0 ut av hg ie l wax0 wax1 wax2 u3 u9;obtain v0|v0:=ubV hkpe (by decide) 335;exact FQ.f8 Y21 0 m u2 h.b0 h.so ie j u9 v0;obtain u6|u6:=ubV hgre (by decide) (-102);obtain v1|v1:=ubV hwke (by decide) 2023;exact f0 Ke 14 ζ t x m n h.bi h.cz u0 ut av hg ie la l wax0 wax1 wax2 u6 v1;obtain v2|v2:=step53 G 2076;exact f0 Ke 15 ζ t x m h.bi h.so h.cz u0 ut av hg ie la l wax0 wax1 wax2 v1 v2;obtain v3|v3:=ubV hwke (by decide) 2024;exact FQ.f7 K15 0 l g0x0 wax0 u6 v2 v3;obtain v4|v4:=ubS u8 (by decide) 726;exact FQ.f7 K15 1 hg l wax0 u6 v3 v4;obtain v5|v5:=ubV hgap (by decide) 312;exact f0 K6 0 ζ t x m h.bi h.so h.cz u0 ut av hg ie la l wax0 wax1 wax2 v4 v5;obtain v6|v6:=ubV htri (by decide) 103;exact f0 K6 1 ζ t x m n u2 h.cz u0 ut av hg ie la l wax0 wax1 wax2 v5 v6;exact f0 K6 2 ζ t x m n u2 h.bi h.cz u0 ut av hg ie la l wax0 wax1 wax2 v6;exact f0 K6 3 ζ t x u5 m n u2 h.cz u0 ut av hg la l wax0 wax1 wax2 v0 u6;exact f0 K6 4 ζ t x u5 m n u2 h.cz u0 ut av hmin hg la l wax0 wax1 wax2 j
   ·rcases h.ubv high with ⟨j,s⟩|⟨j,s,u1,o⟩|⟨j,s,u1,o⟩|⟨j,s,u1,o,u7⟩|⟨j,s,u1,o,u7⟩;exact f0 K6 5 ζ t d m n h.bi h.cz v7 av hmin ie lm l u4 g0x0 wax0 wax1 wax2 s;exact f0 K6 6 ζ t d u5 m n h.bi h.cz ut hmin l u4 g0x0 wax0 wax1 wax2 j s o;exact f0 K6 7 ζ t d u5 n h.bi h.cz ut hmin lm l high.w5 g0x0 wax0 wax1 wax2 j s o;exact f0 K6 8 ζ t d m n h.bi h.cz ut hmin ie lm l g0x0 wax0 wax1 wax2 j s o;exact f0 K6 8 ζ t d m n h.bi h.cz ut hmin ie lm l g0x0 wax0 wax1 wax2 j s o
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.ubv high with ⟨j,s⟩|⟨j,s,u1,o⟩|⟨j,s,u1,o⟩|⟨j,s,u1,o,u7⟩|⟨j,s,u1,o,u7⟩;rcases h.cash67 with u3|⟨u3,v8⟩;exact g0 Y8 0 j u3;exact f0 K6 9 ζ t x d m n h.bi h.cz v7 av hmin ie lm l u4 g0x0 wax0 wax1 v8;exact f0 K6 10 ζ t x d u5 m n h.bi h.cz ut hmin l u4 g0x0 wax0 wax1 j s o;exact f0 K6 11 ζ t x d u5 n h.bi h.cz ut hmin lm l high.w5 g0x0 wax0 wax1 j s o;exact f0 K6 12 ζ t x d m n h.bi h.cz ut hmin ie lm l g0x0 wax0 wax1 j s o;exact f0 K6 12 ζ t x d m n h.bi h.cz ut hmin ie lm l g0x0 wax0 wax1 j s o
    ·rcases h.ubv high with ⟨j,s⟩|⟨j,s,u1,o⟩|⟨j,s,u1,o⟩|⟨j,s,u1,o,u7⟩|⟨j,s,u1,o,u7⟩;rcases h.cash67 with u3|⟨u3,v8⟩;exact g0 Y8 0 j u3;exact f0 K6 13 ζ t x d m n h.bi h.cz v7 av hmin ie lm l u4 g0x0 wax1 ge8 v8;exact f0 K6 14 ζ t x d u5 m n h.bi h.cz ut hmin l u4 g0x0 wax1 ge8 j s o;exact f0 K6 15 ζ t x d u5 n h.bi h.cz ut hmin lm l high.w5 g0x0 wax1 ge8 j s o;exact f0 Km 0 ζ t x d m n h.bi h.cz ut hmin ie lm l g0x0 wax1 ge8 j s o;exact f0 Km 0 ζ t x d m n h.bi h.cz ut hmin ie lm l g0x0 wax1 ge8 j s o
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 g0x0 with j|⟨j,s⟩|j;exact f0 Km 1 ζ x d m n u2 h.bi h.cz u0 ut av hmin ie la l g0x0 g0x1 y j;exact f0 Km 2 ζ d m n u2 h.bi h.cz u0 ut av hmin ie la l g0x0 g0x1 y j s;exact f0 Km 3 ζ x d m n h.bi h.cz v7 ut av hmin ie lm l u4 g0x0 g0x1 y j
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 g0x0 with j|⟨j,s,u1⟩|j;exact f0 Km 4 ζ x d m n u2 h.bi h.cz u0 ut av cm hmin ie la l g0x0 y j;exact f0 Km 5 ζ m n u2 h.bi h.cz u0 ut av cm hmin ie la l g0x0 y j s u1;exact f0 Km 6 ζ x d m n h.bi h.cz v7 ut av cm hmin ie lm l u4 g0x0 y j
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact f0 Km 7 ζ x d m n h.bi h.cz u0 ut av cm hmin ie lm la l u4 g0x1 y
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsLocalPay72PriceProofP6463x236
