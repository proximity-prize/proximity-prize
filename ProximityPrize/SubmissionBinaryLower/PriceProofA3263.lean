import ProximityPrize.SubmissionBinaryLower.Price72
import ProximityPrize.SubmissionBinaryLower.JoinPrices73AFP
import ProximityPrize.SubmissionBinaryLower.ScoreSiteA32x60
import ProximityPrize.SubmissionBinaryLower.LocalPay71PriceProofA3263x288
import ProximityPrize.SubmissionBinaryLower.PointA3263
import ProximityPrize.SubmissionBinaryLower.PriceSiteExtra61
import ProximityPrize.SubmissionBinaryLower.PointP6463
import ProximityPrize.SubmissionBinaryLower.Price60
import ProximityPrize.SubmissionBinaryLower.RationalRows
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
private abbrev _a:=@ProximityPrize.SubmissionBinaryLower.RationalRows.reject
section
open ProximityPrize.SubmissionBinaryLower.FQ.S
private def d:=a (k 524288) v5
private def f:=s v3 (m 2 v4)
private def o:=a (a (m 11333980897 (s (a v0 v1) v1)) (m 7062372641 v1)) (m (-23117747681) v2)
private def A:=s (a v7 v3) v4
private def B:=a (a (m 17773454 (s (a v0 v1) v1)) (m 17773354 v1)) (m (-16694470) v2)
private def D:=a (a (a (a (a o (m 5498093153 (s (s v8 (m 2 v20)) (a (m 2 v21) v22)))) (m 6060786048 (s (s (s A v20) (a (m 2 v21) v22)) v21))) (m (-4496522920) f)) (m (-1303742090) (s (a (s d v6) v20) v21))) (m 122730103 (s (s v11 v12) (m 0 (a (m 2 v21) v22))))
private def I:=s (a (a (a (a (k (-341516128000)) (m 1100000 v13)) (m 20000 (v 28))) (m 3863250 v0)) (m 1413000 v1)) (m 1336750 v2)
private def J:=m 2 v21
private def N:=s v11 v12
private def U:=a (m 2 v22) v23
private def V:=k (-32)
private def W:=a (a (m 1991208300 (s (a v0 v1) v1)) (m 1352062800 v1)) (m (-1824021700) v2)
private def b1:=a (m 2 (v 29)) v19
private def b2:=a (m 36 v5) (m 5 (s f (m 4 v5)))
private def b3:=m (-5244761934) d
private def b4:=m 1519963994 v5
private def b5:=m 2 v20
private def b6:=a (a (a (m 17 v13) (m 7 v11)) (m 4 v14)) (m 16 v16)
private def b7:=a (s d v6) v20
private def b8:=m 2 v19
private def b9:=m 361214843 V
private def ba:=a (m 2 (v 27)) v22
private def bb:=a (m 2 (v 28)) v21
private def bc:=s (s (s A v20) (a J v19)) v21
private def bd:=m (-4496522920) f
private def be:=s (a v0 v1) v1
private def bf:=s (k 1202808589236608) (m 3807119600 v13)
private def bg:=a (k (-341516128000)) (m 1100000 v13)
private def bh:=s (k 342316128000) (m 1100000 v13)
private def bj:=s (a (s d v6) v21) v22
private def bk:=a (a (k 52) (m 8 v15)) (m 16 v7)
private def bl:=m 3166587237 v24
private def bm:=s (s (s A v21) U) v22
private def bo:=s (s v8 b5) (a J v19)
private def bp:=m 0 (v 27)
private def bq:=m (-13793195) f
private def br:=m (-6471978) d
private def bs:=m 0 (v 26)
private def bt:=s (s (s A v20) b1) (v 29)
private def bu:=m 2 v13
private def bv:=m 0 v25
private def bw:=a (m 4 v5) f
private def bx:=a (m 8 v5) f
private def bz:=m 1283510 v5
private def bA:=a b8 v20
private def bB:=a b5 v21
private def bC:=m 414185 V
private def bD:=s N (m 0 (a J v19))
private def bE:=s (s v8 J) U
private def bF:=m 0 (s N (m 0 b1))
private def bG:=m 2 v22
private def bH:=m (-1106455900) f
private def bI:=m 0 (s N (m 0 U))
private def _v:=L z0 v19
private def _1:=T (s (s (a (a (m 1000000 v13) (m 2294668 v0)) (m 1147192 v1)) (m 1103801 v2)) (m 96674 v12)) (k 284728000000)
private def _F:=L (a (a (a (m 2 v6) (m 3 f)) (m 2 v0)) (m 2 v1)) (k 145000)
private def _j:=L z0 v0
private def _n:=L z0 v1
private def _c:=L v11 v13
private def _k:=L (a v17 (k 2)) v13
private def _d:=L (a (a (m 2 v7) v3) z1) (a v11 v17)
private def _g:=E v15 (a (s (a (a (m 2 v3) (m 2 v16)) v7) v9) (m 2 v6))
private def _h:=L z0 v20
private def _e:=L z0 v21
private def q1:=L (a v12 (m 4 v19)) v11
private def _D:=L (a (a v11 (m 4 v22)) v21) v13
private def _u:=L (a (a (a v10 v14) (m 3 v22)) (k 5)) bu
private def _E:=L (a (a v10 (m 5 v22)) (k 5)) bu
private def _o:=L (a bk (m 28 v22)) b6
private def _x:=L v23 f
private def _p:=L (m 4 v24) bw
private def _y:=L (m 2 v25) b2
private def _i:=L (a (m 4 v5) (k 64)) f
private def qo:=L z0 (a (a (a (a (a (a (a (a (a (a (a (a (a (a o (m 5498093153 (s (s v8 (m 2 (v 26))) bA))) (m 6060786048 (s (s (s A (v 26)) bA) v19))) bd) (m (-1303742090) (s (a (s d v6) (v 26)) v19))) (m 122730103 (s N (m 0 bA)))) bl) (m 0 v23)) bp) (m 588293430 b8)) b3) b4) b9) (m 0 (v 28))) (m 253326979 v25))
private def qp:=L z0 (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 5548128364 be) (m 4773474819 v1)) (m (-4592918645) v2)) (m 1879380069 (s (s v8 (m 2 (v 26))) bA))) (m 1879380069 (s (s (s A (v 26)) bA) v19))) (m (-1586109066) f)) (m (-361883794) (s (a (s d v6) (v 26)) v19))) (m 161005149 (s N (m 0 bA)))) (m 1206736997 v24)) (m 5000 v23)) bp) (m 6000 b8)) (m (-1782827109) d)) (m 579233858 v5)) (m 83687178 V)) (m 0 (v 28))) (m 96538960 v25))
private def qq:=T (k 1640000) (a (a (a (m 150 (v 26)) (m 230 v19)) (m 90 v0)) (m 183 v22))
private def _f:=E (u v5 2) (s v9 v4)
private def _b:=E (u v8 2) v10
private def _G:=L v12 v11
private def _l:=L z0 v2
private def _q:=L z0 v14
private def _r:=L (a (a v10 v14) (k 5)) bu
private def _s:=T v19 (k 290683)
private def _m:=L z0 v22
private def _z:=L z0 v23
private def _A:=L (a bk (m 28 v23)) b6
private def qr:=L z0 (a (a (a (a (a (a (a (a (a D bl) bv) bs) (m 588293430 J)) b3) b4) b9) bp) (m 253326979 (v 28)))
private def _H:=L (m 2 (v 28)) b2
private def qs:=T (k 15000) v0
private def _t:=E (u v19 1000000) (s (s (a (a (m 1000000 v13) (m 2387812 v0)) (m 1193814 v1)) (m 1107063 v2)) (m 79247 v12))
private def qt:=L (k 195350) v12
private def qu:=L z0 (a (a (a (a (a (a (a (a (a (a (a (a (a (a o (m 5498093153 (s (s v8 b8) bB))) (m 6060786048 (s (s (s A v19) bB) v20))) bd) (m (-1303742090) (s (a (s d v6) v19) v20))) (m 122730103 (s N (m 0 bB)))) bl) (m 0 v23)) bv) (m 588293430 b5)) b3) b4) b9) bs) (m 253326979 (v 27)))
private def qv:=L z0 (a (a (a (a (a (a (a (a (a (a (a (a (a (a W (m 587310200 (s (s v8 b8) bB))) (m 919761900 (s (s (s A v19) bB) v20))) bH) (m (-51866600) (s (a (s d v6) v19) v20))) (m 0 (s N (m 0 bB)))) (m 517420400 v24)) (m 2613526000 v23)) (m 29600000 v25)) (m 157659500 b5)) (m (-878363050) d)) (m 248362800 v5)) (m 64365900 V)) bs) (m 41393300 (v 27)))
private def _I:=L (m 2 (v 27)) b2
private def _J:=L f (k 7040)
private def qw:=T z0 (a (s (s (s bh (m 20000 v25)) (m 1433000 v0)) (m 1403000 v1)) (m 1346750 v2))
private def _K:=L (a v13 (m 3 (a v0 v1))) (k 343800)
private def _L:=L v24 f
private def _M:=L (m 4 v25) bw
private def _N:=L (m 4 (v 26)) bx
private def qx:=L z0 (a (a (a (a (a (a (a (a (a D (m 3166587237 v25)) (m 0 v24)) bp) (m 588293430 J)) b3) b4) b9) bs) (m 253326979 (v 28)))
private def qy:=L z0 (a (a (a (a (a (a (a (a (a (a (a (a (a (a B (m 6571981 (s (s v8 b5) (a J v22)))) (m 7221814 (s (s (s A v20) (a J v22)) v21))) bq) (m (-1339487) (s b7 v21))) (m 0 (s N (m 0 (a J v22))))) (m 2406226 v25)) (m 50 v24)) (m 250950 (v 27))) (m 1504247 J)) br) bz) bC) (m 535521 (v 26))) (m 213915 (v 28)))
private def _B:=L (k 32768) f
private def qz:=T z0 (a (s (s (s bh (m 20000 (v 27))) (m 1433000 v0)) (m 1403000 v1)) (m 1346750 v2))
private def qA:=L (a (a (a v11 f) (m 4 (s (a v10 v6) d))) (k 2097176)) (m 9 v13)
private def _O:=L (m 4 v25) bx
private def qB:=L z0 (a (a (a (a (a (a (a (a (a (a (a (a (a (a o (m 5498093153 bE)) (m 6060786048 bm)) bd) (m (-1303742090) bj)) (m 122730103 (s N (m 0 U)))) bl) bs) (m 0 v20)) (m 588293430 bG)) b3) b4) b9) bv) (m 253326979 (v 27)))
private def qC:=L z0 (a (a (a (a (a (a (a (a (a (a (a (a (a (a W (m 587310200 bE)) (m 919761900 bm)) bH) (m (-51866600) bj)) bI) (m 517420400 v24)) (m 2613526000 (v 26))) (m 29600000 v20)) (m 157659500 bG)) (m (-878363050) d)) (m 248362800 v5)) (m 64365900 V)) bv) (m 41393300 (v 27)))
private def qD:=L z0 (a (a (a (a (a (a (a (a (a (a (a (a (a (a B (m 6571981 bE)) (m 7221814 bm)) bq) (m (-1339487) bj)) bI) (m 2406226 v24)) (m 50 (v 26))) (m 250950 v20)) (m 1504247 bG)) br) bz) bC) (m 535521 v25)) (m 213915 (v 27)))
private def qE:=L (m 20 (v 26)) (m 11 f)
private def qF:=L z0 (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 276799083 be) (m 276799003 v1)) (m (-260003646) v2)) (m 100000200 bE)) (m 114819191 bm)) (m (-214818791) f)) (m (-23988850) bj)) bI) (m 43532536 v24)) (m 253859042 (v 26))) (m 3908257 v20)) (m 22422912 bG)) (m (-103884458) d)) (m 22615245 v5)) (m 6462765 V)) (m 7165129 v25)) (m 3769204 (v 27)))
private def qG:=T z0 (a (s (s (s bh (m 20000 v20)) (m 1433000 v0)) (m 1403000 v1)) (m 1346750 v2))
private def _C:=L v19 v20
private def qH:=L (a (a v17 bG) (k 2)) v13
private def _P:=L (m 2 (v 26)) b2
private def qI:=L z0 (a (a (a (a (a (a (a (a (a (a (a (a (a (a o (m 5498093153 bo)) (m 6060786048 bc)) bd) (m (-1303742090) (s b7 v21))) (m 122730103 bD)) bl) (m 0 v23)) bp) (m 588293430 J)) b3) b4) b9) bv) (m 253326979 (v 26)))
private def qJ:=L z0 (a (a (a (a (a (a (a (a (a (a (a (a (a (a W (m 587310200 bo)) (m 919761900 bc)) bH) (m (-51866600) (s b7 v21))) (m 0 bD)) (m 517420400 v24)) (m 2613526000 v23)) (m 29600000 (v 27))) (m 157659500 J)) (m (-878363050) d)) (m 248362800 v5)) (m 64365900 V)) bv) (m 41393300 (v 26)))
private def qK:=L z0 (v 28)
private def qL:=L (v 29) v0
private def qM:=L (v 30) v20
private def qN:=L (a (s (s (s (s (s (s (s (a (a (a bg (m 20000 (v 27))) (m 3863250 v0)) (m 1413000 v1)) (m 1336750 v2)) (m 8000000 v20)) (m 9680000 v21)) (m 1120000 v19)) (m 8400000 v22)) (m 5519750 (v 28))) (m 8100000 (v 29))) (m 12000000 (v 30))) z0
private def qO:=L (a (m 4 v5) (m 2 (k 32))) f
private def qP:=L z0 (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 30000003000 be) (m 30000003000 v1)) (m (-23778125589) v2)) (m 2321661048 bo)) (m 14045419691 bc)) (m (-16367064739) f)) (m 2321653048 (s b7 v21))) (m 0 bD)) (m 7901869893 v24)) (m 30000005000 v23)) (m 1150220487 (v 27))) (m 6337804554 J)) (m (-13134422033) d)) (m 3857243972 v5)) (m 671747329 V)) (m 268109679 v25)) (m 642873979 (v 26)))
private def qQ:=L z0 (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 1635884991 be) (m 1106800508 v1)) (m (-1243534802) v2)) (m 400281737 bo)) (m 635087849 bc)) (m (-403432423) f)) (m (-199862855) (s b7 v21))) (m (-117403056) (s N (m 1 (a J v19))))) (m 235924632 v24)) (m 0 v23)) bp) (m 5000000000 J)) (m (-381407727) d)) (m 113243844 v5)) (m 24574548 V)) bv) (m 18873971 (v 26)))
private def qR:=L z0 (a (s (s (s (a (s (s (a (s (s (s bf (m 93175120 (v 27))) (m 2173094689 v0)) (m 3814346440 v1)) (m 4687838271 v2)) (m 8411034840 v20)) (m 2808313920 v21)) (m 3900294720 v19)) (m 7454009600 v22)) (m 17745870769 (v 28))) (m 12200000000 (v 29))) (m 20840000000 (v 30)))
private def qS:=L (a (a (a v17 J) v20) (k 2)) v13
private def _Q:=L (a (a (a v10 v14) (m 3 v21)) (k 5)) bu
private def qT:=L (a (a v10 (m 5 v21)) (k 5)) bu
private def _R:=L (a bk (m 28 v21)) b6
private def qU:=L v22 v23
private def qV:=T (a (a (s (a (a (m 2 v10) (m 4 A)) v6) (m 5 d)) (m 4 v5)) (m 10 (a v0 v1))) (a (m 4 v2) v2)
private def qW:=L z0 (a (a (a (a (a (a (a (a (a (a (a (a (a (a o (m 5498093153 (s (s v8 (m 2 v23)) ba))) (m 6060786048 (s (s (s A v23) ba) (v 27)))) bd) (m (-1303742090) (s (a (s d v6) v23) (v 27)))) (m 122730103 (s N (m 0 ba)))) (m 3166587237 v25)) (m 0 v24)) (m 0 (v 28))) (m 588293430 (m 2 (v 27)))) b3) b4) b9) bs) (m 253326979 (v 29)))
private def qX:=L z0 (a (a (a (a (a (a (a (a (a (a (a (a (a (a B (m 6571981 (s (s v8 (m 2 v23)) ba))) (m 7221814 (s (s (s A v23) ba) (v 27)))) bq) (m (-1339487) (s (a (s d v6) v23) (v 27)))) (m 0 (s N (m 0 ba)))) (m 2406226 v25)) (m 50 v24)) (m 250950 (v 28))) (m 1504247 (m 2 (v 27)))) br) bz) bC) (m 535521 (v 26))) (m 213915 (v 29)))
private def _S:=L z0 (v 30)
private def _T:=L (v 31) v0
private def _U:=L z0 (v 32)
private def qY:=L (v 32) v23
private def qZ:=L (a (s (s (s (s (s (s I (m 8000000 v23)) (m 9680000 (v 27))) (m 1120000 v22)) (m 8400000 v21)) (m 5519750 (v 30))) (m 8100000 (v 31))) (m 12000000 (v 32))) z0
private def _V:=L (m 2 (v 29)) b2
private def j0:=L z0 (a (s (s (s (a (s (s (a (s (s (s (s (k 1387204070649856) (m 4398279200 v13)) (m 80038240 (v 28))) (m 3046649318 v0)) (m 5673928600 v1)) (m 5315231162 v2)) (m 7225152160 v23)) (m 1284435840 (v 27))) (m 4478317440 v22)) (m 6403059200 v21)) (m 17925441118 (v 30))) (m 12200000000 (v 31))) (m 20840000000 (v 32)))
private def _W:=L (a (a (a v10 (m 4 v22)) v21) (k 5)) bu
private def _X:=L (m 4 v23) bw
private def _Y:=L (m 4 v24) bx
private def _Z:=L z0 (v 26)
private def j1:=L (v 27) v0
private def j2:=L (a (s (s (s (s (s (s I (m 8000000 v20)) (m 9680000 (v 29))) (m 1120000 v19)) (m 8400000 v22)) (m 5519750 (v 26))) (m 8100000 (v 27))) (m 12000000 (v 30))) z0
private def j3:=L (m 20 (v 31)) (m 11 f)
private def j4:=L f (k 15744)
private def _0:=L (a (a (a v17 bG) v21) (k 2)) v13
private def j5:=L (a (m 2 v23) (k 64)) f
private def j6:=L z0 (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 714409930403648 be) (m 714409930403648 v1)) (m (-1301995009454720) v2)) (m 241962165294188 (s (s v8 b5) b1))) (m 409035339433172 bt)) (m (-650997504727360) f)) (m (-21449742927508) (s b7 (v 29)))) bF) (m 175427333388497 v23)) (m 1301995009454720 (v 31))) (m 14548323296192 (v 28))) (m 35848894991328 (m 2 (v 29)))) (m (-383120178704458) d)) (m 86946883270548 v5)) (m 32870232494305 V)) (m 11424013516956 v24)) (m 14491147211758 v25))
private def j7:=L z0 (a (s (s (s (a (s (s (a (s (s (s bf (m 93175120 (v 28))) (m 2173094689 v0)) (m 3814346440 v1)) (m 4687838271 v2)) (m 8411034840 v20)) (m 2808313920 (v 29))) (m 3900294720 v19)) (m 7454009600 v22)) (m 17745870769 (v 26))) (m 12200000000 (v 27))) (m 20840000000 (v 30)))
private def j8:=L (m 4 v22) bw
private def _2:=L (m 4 v23) bx
private def _3:=L v24 v25
private def _4:=L z0 (a (a (a (a (a (a (a (a (a (a (a (a (a (a B (m 6571981 (s (s v8 (m 2 v25)) (a b8 v24)))) (m 7221814 (s (s (s A v25) (a b8 v24)) v19))) bq) (m (-1339487) (s (a (s d v6) v25) v19))) (m 0 (s N (m 0 (a b8 v24))))) (m 2406226 v22)) (m 50 (v 27))) (m 250950 (v 28))) (m 1504247 b8)) br) bz) bC) (m 535521 v23)) (m 213915 (v 26)))
private def _5:=L z0 (v 29)
private def _6:=L (v 30) v0
private def _w:=L z0 (v 31)
private def _7:=L (v 31) v25
private def _8:=L (a (s (s (s (s (s (s I (m 8000000 v25)) (m 9680000 v19)) (m 1120000 v24)) (m 8400000 v21)) (m 5519750 (v 29))) (m 8100000 (v 30))) (m 12000000 (v 31))) z0
private def _9:=L (m 20 (v 27)) (m 11 f)
private def q0:=L (a (m 1000 v13) (m 1278 (a (m 2 v0) v1))) (a (k 315050000) (m 1210 v2))
private def q2:=L z0 (a (s (s (s (a (s (s (a (s (s (s (s (k 1387205366649856) (m 4398279200 v13)) (m 80038240 (v 28))) (m 5478925358 v0)) (m 5673928600 v1)) (m 5315231162 v2)) (m 7225152160 v25)) (m 1284435840 v19)) (m 4478317440 v24)) (m 6403059200 v21)) (m 17925546518 (v 29))) (m 7600000000 (v 30))) (m 20840000000 (v 31)))
private def q3:=L (v 27) v20
private def q4:=L (m 128 (v 28)) (a (k 23082) (m 66 f))
private def q5:=L z0 (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 30000003000 be) (m 10600397611 v1)) (m (-29999997000) v2)) (m 7484816471 (s (s v8 b5) b1))) (m 15992632671 bt)) (m (-23477433142) f)) (m 769719451 (s b7 (v 29)))) bF) (m 8024429180 v23)) (m 27255329671 (v 28))) (m 854635224 (v 30))) (m 2788799831 (m 2 (v 29)))) (m (-15090665610) d)) (m 3911725813 v5)) (m 1140340250 V)) (m 249998776 v24)) (m 651954285 v25))
private def q6:=L v4 v9
private def q7:=L (a (s (s (s (s (s (s (s (a (a (a bg (m 20000 (a (v 30) (v 32)))) (m 3863250 v0)) (m 1413000 v1)) (m 1336750 v2)) (m 8000000 v20)) (m 9680000 (v 29))) (m 1120000 v19)) (m 8400000 v22)) (m 5519750 (v 26))) (m 8100000 (v 31))) (m 12000000 (v 27))) z0
private def q8:=L z0 (a (s (s (s (a (s (s (a (s (a (s (s (k 1149687952809984) (m 3629052800 v13)) (m 97132160 (a (v 30) (v 32)))) (m 1369518808 v0)) (m 3259896440 v1)) (m 4505231208 v2)) (m 9538319880 v20)) (m 3267330560 (v 29))) (m 3726184960 v19)) (m 7770572800 v22)) (m 17407055312 (v 26))) (m 17968000000 (v 31))) (m 27200000000 (v 27)))
private def q9:=L z0 (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 2662759744632494426326503121783520 be) (m 2662759744632494426326503121783520 v1)) (m (-4428032495803813017734775025327040) v2)) (m 1015970674912372686270001941580552 (s (s v8 b5) b1))) (m 1198045572989533822597385571082968 bt)) (m (-2214016247901906508867387512663520) f)) (m (-269337344204118655206504182293816) (s b7 (v 29)))) bF) (m 226414847845246389536551117529251 v23)) (m 2885308350881092582233492317914272 (v 28))) (m 44433926629548486608064419287392 (a (v 30) (v 32)))) (m (-291022638309616688641654433491088) (m 2 (v 29)))) (m (-1058311852653117886552416271010948) d)) (m 162524620952835502011048974500117 v5)) (m 91404971061708821706138069414431 V)) (m 116942819719996370078889625643923 v24)) (m 22790900616419565966079674428097 v25))
private def qa:=L z0 (a (s (s (s (a (s (s (a (s (s (s bf (m 93175120 (v 30))) (m 2173094689 v0)) (m 3814346440 v1)) (m 4687838271 v2)) (m 8411034840 v20)) (m 2808313920 (v 29))) (m 3900294720 v19)) (m 7454009600 v22)) (m 17745870769 (v 26))) (m 12200000000 (v 31))) (m 20840000000 (v 27)))
private def qb:=L (a (a v11 (m 4 v23)) v22) v13
private def qc:=L (a (a (a v17 (m 2 v23)) v22) (k 2)) v13
private def qd:=L (a (a (a v10 v14) (m 3 v23)) (k 5)) bu
private def qe:=L (a (a v10 (m 5 v23)) (k 5)) bu
private def qf:=L v21 v24
private def qg:=L v25 f
private def qh:=L (m 4 (v 26)) bw
private def qi:=L (m 4 (v 27)) bx
private def qj:=L z0 (a (a (a (a (a (a (a (a (a (a (a (a (a (a o (m 5498093153 (s (s v8 (m 2 v24)) bb))) (m 6060786048 (s (s (s A v24) bb) (v 28)))) bd) (m (-1303742090) (s (a (s d v6) v24) (v 28)))) (m 122730103 (s N (m 0 bb)))) (m 3166587237 (v 26))) bv) (m 0 v20)) (m 588293430 (m 2 (v 28)))) b3) b4) b9) bp) (m 253326979 (v 29)))
private def qk:=L z0 (a (a (a (a (a (a (a (a (a (a (a (a (a (a B (m 6571981 (s (s v8 (m 2 v24)) bb))) (m 7221814 (s (s (s A v24) bb) (v 28)))) bq) (m (-1339487) (s (a (s d v6) v24) (v 28)))) (m 0 (s N (m 0 bb)))) (m 2406226 (v 26))) (m 50 v25)) (m 250950 v20)) (m 1504247 (m 2 (v 28)))) br) bz) bC) (m 535521 (v 27))) (m 213915 (v 29)))
private def ql:=L (v 30) (v 28)
private def qm:=L (a (s (s (s (s (s (s (s (a (a (a bg (m 20000 v20)) (m 3863250 v0)) (m 1413000 v1)) (m 1336750 v2)) (m 8000000 v24)) (m 9680000 (v 28))) (m 1120000 v21)) (m 8400000 v23)) (m 5519750 (v 30))) (m 8100000 (v 31))) (m 12000000 (v 32))) z0
private def qn:=T z0 (s (a (s (s (s (a (a (a (s (a (k (-1712859929350144)) (m 3601720800 v13)) (m 80038240 v20)) (m 8753350682 v0)) (m 34526071400 v1)) (m 12915231162 v2)) (m 7225152160 v24)) (m 6883288640 (v 28))) (m 3521682560 v21)) (m 8003824000 v23)) (m 10525441118 (v 30)))
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
theorem payFreshA32x69:Rules53 .a 32 ⟨276799083,276799003,-260003646,100000200,114819191,-214818791,-23988850,0,43532536,253859042,3908257,22422912,-103884458,22615245,6462765,7165129,3769204⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o4:=h.pay.pole.1;have o6:=h.pay.floor;have o7:=h.pay.pos;have o8:=h.q.he.1;have o9:=h.q.he.2;have t0:=h.q.hv.1;have t2:=h.q.hc;have t3:=h.q.hL;have t4:=h.q.hi;have t5:=h.q.hr;have t7:=h.q.hX;have t9:=h.limit;have w0:=h.cz;have w1:=h.bi;have w4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨f1,f2,g0,y4⟩|⟨f1,f2,g0,y4,y9⟩|⟨f1,f2⟩|⟨f1,f2,g0⟩|⟨f1,f2⟩|⟨f1,f2,g0⟩|⟨f1,f2,g0⟩|⟨f1,f2⟩
  ·linarith only[t2,t4,t0,t5,w1,w0,o7,o4,re,ezr,erz,f1,f2,g0,y4]
  ·linarith only[t2,t4,t0,t5,w1,o7,o4,re,ezr,erz,f1,f2,g0,y4,y9]
  ·rcases h.noGPay with f0|⟨f0,g1⟩|f0
   ·rcases h.zeros60 with ⟨j9,f9⟩|⟨j9,f9⟩|⟨j9,f9,g4,f8⟩|⟨j9,f9,g4,f8⟩|⟨j9,f9,g4,f8⟩|⟨j9,f9,g4,f8⟩|⟨j9,f9,g4,f8⟩
    ·linarith only[t2,t3,t7,o8,t0,t5,h.q.ha,w1,w0,o7,ezr,erz,f1,f2,f0,f9]
    ·linarith only[t2,t3,t7,o8,t0,w4,w0,t9,o7,ut,ez,f1,f2,f0,j9,f9]
    ·linarith only[t2,t3,t7,o8,t0,t5,w1,w0,t9,ut,erz,f1,f2,f0,j9,f8]
    ·linarith only[t2,t3,t7,t0,w1,w0,t9,o4,un,ez,ezr,erz,f1,f2,f0,f8]
    ·linarith only[t2,t3,t7,t0,t5,w1,w0,re,ut,erz,f1,f2,f0,j9,g4,f8]
    ·linarith only[t2,t3,t7,t0,w1,w0,t9,o4,ut,ez,ezr,erz,f1,f2,f0,f8]
    ·linarith only[t2,t3,t7,t0,w1,w0,t9,o4,un,ez,ezr,erz,f1,f2,f0,f8]
   ·linarith only[t2,t3,t7,o8,t0,t5,w1,w0,o7,o6,yn,ya,ezr,erz,f1,f2,g1]
   ·rcases h.zeros60 with ⟨j9,f9⟩|⟨j9,f9⟩|⟨j9,f9,g4,f8⟩|⟨j9,f9,g4,f8⟩|⟨j9,f9,g4,f8⟩|⟨j9,f9,g4,f8⟩|⟨j9,f9,g4,f8⟩
    ·linarith only[t2,t3,t7,o8,t0,h.q.ha,w1,w0,av,ez,ezr,erz,f1,f2,f0,f9]
    ·linarith only[t2,t3,t7,o9,t4,w1,w0,t9,o4,un,ez,ezr,f1,f2,f0,f9]
    ·linarith only[t2,t3,t7,o8,t4,t0,t5,w1,w0,t9,ut,erz,f1,f2,j9,f8]
    ·linarith only[t2,t3,t7,o9,t4,w1,w0,t9,o4,un,ue,ezr,erz,f1,f2,f8]
    ·linarith only[t2,t3,t7,t0,h.q.ha,w1,w0,re,ut,ue,erz,f1,f2,j9,g4,f8]
    ·rcases step53 p (62) with f3|f3
     ·rcases h.vCases with f5|⟨f5,g2,g5,g8,o0,o3⟩
      ·rcases step53 w (0) with f4|f4
       ·linarith only[t2,t3,t7,t5,w1,w0,re,ut,f1,f2,f0,j9,f8,f3,f5,f4]
       ·rcases step53 e (0) with f6|f6
        ·linarith only[t2,t3,t7,h.q.hv.2,w1,w0,t9,ut,f1,f2,j9,f8,f3,f5,f4,f6]
        ·linarith only[t2,t3,t7,t0,w1,w0,ut,ez,erz,f1,f2,f0,j9,f8,f3,f6]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv f5
       linarith only[o8,h.q.hv.2,f1,f0,f8,f3,f5,g2,vr]
     ·rcases step53 a (2) with f5|f5
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with f4|f4
       ·linarith only[t2,t3,t7,t4,t0,t5,w1,w0,o4,un,ay,ezr,erz,f1,f2,f8,f4]
       ·linarith only[t2,t3,t7,t4,t0,w1,w0,o4,h.oddLimit,un,ezr,erz,f1,f2,f8,f5,f4]
      ·rcases step53 e (0) with f4|f4
       ·linarith only[t2,t3,t7,w1,w0,t9,ut,erz,f1,f2,f0,j9,f8,f3,f5,f4]
       ·rcases step53 p (88) with f6|f6
        ·rcases step53 w (0) with g3|g3
         ·linarith only[t0,ez,f1,f0,f5,f4,f6,g3]
         ·linarith only[t2,t3,t7,t0,w1,w0,ut,ez,erz,f1,f2,f0,j9,f8,f4,g3]
        ·linarith only[t2,t3,t7,t4,w1,w0,re,ut,ez,erz,f1,f2,j9,f4,f6]
    ·rcases step53 k (8) with f3|f3
     ·linarith only[t2,t3,t7,w1,w0,t9,re,ut,ez,ezr,erz,f1,f2,j9,f8,f3]
     ·rcases step53 p (87) with f5|f5
      ·rcases step53 a (2) with f4|f4
       ·linarith only[t2,t3,t7,t0,w1,w0,o4,un,ezr,f1,f2,f0,f8,f3,f5,f4]
       ·rcases step53 r (1) with f6|f6
        ·linarith only[t2,t3,t7,w1,w0,o4,un,ez,ezr,f1,f2,f0,f3,f5,f4,f6]
        ·linarith only[t2,t3,t7,t4,w1,w0,ut,ez,erz,f1,f2,f0,j9,f8,f3,f6]
      ·rcases step53 a (2) with f4|f4
       ·linarith only[t2,t3,t7,t4,t0,w1,w0,o4,un,ezr,f1,f2,f0,f8,f3,f4]
       ·rcases step53 p (88) with f6|f6
        ·rcases step53 r (1) with g3|g3
         ·linarith only[t2,t3,t7,w1,w0,o4,un,ez,ezr,f1,f2,f0,f3,f4,f6,g3]
         ·linarith only[t2,t3,t7,t4,w1,w0,ut,ez,erz,f1,f2,j9,f3,f5,g3]
        ·linarith only[t2,t3,t7,o9,t4,w1,w0,o4,un,ez,ezr,erz,f2,f3,f6]
  ·linarith only[t2,t3,t7,o8,t0,h.q.ha,w1,o7,o4,o6,re,ezr,erz,f1,f2,g0]
  ·linarith only[t2,t3,t7,t0,w1,w0,o6,ut,rb,ez,ezr,erz,az,hz.hw,f1,f2]
  ·rcases splitGap53 h.q.hp (by decide) (3) with f0|f0
   ·linarith only[t0,ez,kwz,f1,f0]
   ·rcases h.vCases with j9|⟨j9,f9,g4,f8,y2,g9⟩
    ·rcases h.uCases with f3|⟨f3,g7,y3,y6,y8⟩
     ·rcases h.zeros60 with ⟨f5,g2⟩|⟨f5,g2⟩|⟨f5,g2,g5,g8⟩|⟨f5,g2,g5,g8⟩|⟨f5,g2,g5,g8⟩|⟨f5,g2,g5,g8⟩|⟨f5,g2,g5,g8⟩
      ·rcases splitGap53 h.modT (by decide) (0) with f4|f4
       ·linarith only[f3,f5,f4]
       ·linarith only[t2,t3,o9,t4,h.b0,w4,w0,o7,f1,f2,g0,f0,j9,f3,f4]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with f4|f4
       ·rcases step53 r (8) with f6|f6
        ·linarith only[t2,t3,t4,h.q.hK,w1,w0,o7,o4,f1,f2,g0,f0,j9,f3,f6]
        ·linarith only[t2,t3,o9,t4,w1,w0,o7,o4,ay,f1,f2,g0,j9,f3,g2,f4,f6]
       ·rcases step53 k (0) with f6|f6
        ·rcases step53 r (8) with g3|g3
         ·linarith only[t2,t3,t4,h.q.hK,w1,w0,o7,o4,f1,f2,g0,f0,j9,f3,g3]
         ·linarith only[t2,t3,t0,h.b0,w4,w0,o7,o4,ez,f1,f2,g0,f3,f6,g3]
        ·linarith only[t2,t3,o9,t4,w1,w0,o7,o4,f1,f2,g0,f0,j9,f3,f6]
      ·linarith only[t2,t3,o9,t4,h.b0,w4,w0,o7,o4,f1,f2,g0,j9,f3,g2,g5]
      ·linarith only[t2,t3,o9,t4,h.b0,w4,w0,o7,o4,f1,f2,g0,j9,f3,g2,g5]
      ·linarith only[t2,t3,o9,t4,h.b0,w4,w0,o7,o4,f1,f2,g0,j9,f3,g2,g5]
      ·linarith only[t2,t3,o9,t4,h.b0,w4,w0,o4,f1,f2,g0,j9,f3,g2,g5,g8]
      ·linarith only[t2,t3,o9,t4,h.b0,w4,w0,o4,f1,f2,g0,j9,f3,g2,g5,g8]
     ·rcases h.fix with f5|⟨f5,g2,g5⟩
      ·linarith only[g7,f5]
      ·rcases splitGap53 h.modT (by decide) (0) with f4|f4
       ·linarith only[t2,t3,o9,w1,w0,uk,ez,f1,f2,g0,f0,j9,f3,y3,g5,f4]
       ·linarith only[t2,t3,o9,t4,w1,w0,o7,uk,f1,f2,g0,f0,j9,f3,f4]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j9
     rcases h.neg hz with f3|⟨f3,g7⟩
     ·linarith only[t2,t3,t4,w1,w0,o7,o4,f1,f2,g0,j9,f8,g9,ve,f3]
     ·linarith only[t2,t3,t4,w1,w0,o7,o4,kz,f1,f2,g0,j9,g9,ve,g7]
  ·linarith only[t2,t3,t7,o9,t4,w4,o7,o4,uk,ez,kz,kwz,f1,f2,g0]
  ·linarith only[t2,t3,t7,t4,w4,w0,o7,o4,un,uk,ez,kz,kwz,f1,f2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o4:=h.pay.pole.1;have o7:=h.pay.pos;have t3:=h.q.hL;have t4:=h.q.hi;have t7:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨f1,f2⟩|⟨f1,f2,g0⟩|⟨f1,f2,g0⟩|⟨f1,f2⟩
  ·rcases hf with f0|f0
   ·linarith only[t3,t7,t4,h.b0,h.so,h.cz,o7,o4,un,uv,uk,cm,hg,ie,f2,f0]
   ·linarith only[t3,t7,t4,h.q.hv.1,h.b0,h.so,h.cz,o7,o4,un,av,cm,hg,ie,f1,f2,f0]
  ·rcases hf with f0|f0
   ·linarith only[t3,t7,t4,h.b0,h.so,h.cz,o7,o4,ut,uv,cm,hg,ie,f1,g0,f0]
   ·linarith only[t3,t7,t4,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,o7,o4,av,cm,hg,ie,f2,g0,f0]
  ·rcases hf with f0|f0
   ·linarith only[t7,t4,h.b0,h.so,h.cz,o7,o4,ut,uv,cm,hg,ie,f1,f2,g0,f0]
   ·linarith only[t7,t4,h.b0,h.so,h.cz,o7,o4,ut,av,cm,ie,her,hw,f1,f2,g0,f0]
  ·linarith only[t3,t7,t4,h.bi,h.cz,o4,h.pay.floor,un,uv,av,cm,ie,gr,her,hw,f1,f2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o4:=h.pay.pole.1;have o7:=h.pay.pos;have o8:=h.q.he.1;have t0:=h.q.hv.1;have t2:=h.q.hc;have t4:=h.q.hi;have w0:=h.cz;have w4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with f7|f7
  ·specialize eqn f7
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with f0|f0
    ·linarith only[t2,o8,t4,t0,h.q.ha,w4,w0,o7,ut,av,hg,hk,hs,hL,hX,wax0,wax1,f0]
    ·linarith only[t2,t4,w4,w0,o7,o4,ut,uv,hg,ie,hk,hs,hL,hX,wax0,wax1,f0]
   ·rcases nu with f0|f0
    ·linarith only[t2,o8,t4,t0,h.q.ha,w4,w0,o7,ut,av,hg,hk,hs,wax0,wax1,wax2,wax3,f0]
    ·linarith only[t2,t4,w4,w0,o7,o4,ut,uv,hg,ie,hk,hs,wax0,wax1,wax2,wax3,f0]
   ·rcases nu with f0|f0
    ·linarith only[t2,o8,t4,t0,h.q.ha,w4,w0,o7,ut,av,hg,hk,hs,wax0,wax1,wax2,wax3,f0]
    ·linarith only[t2,t4,w4,w0,o7,o4,ut,uv,hg,ie,hk,hs,wax0,wax1,wax2,wax3,f0]
   ·linarith only[t2,o8,t4,h.q.hs,w4,w0,o7,ut,ur,hk,hs,rv,f7,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with f0|f0
   ·linarith only[o8,t4,t0,h.q.ha,w4,w0,o7,o4,av,cm,hk,hs,hX,lmu,xmu,f7,y,f0]
   ·rcases h.bucket hg with j9|⟨j9,f9⟩|⟨j9,f9⟩|⟨j9,f9⟩
    ·linarith only[f7,j9]
    ·linarith only[o8,t4,w4,w0,o7,ut,uk,ie,hk,hs,rv,lmu,xmu,f7,y,f0,f9]
    ·rcases nearDiv53 nuq with f3|⟨f3,g7⟩
     ·linarith only[t4,w4,w0,o7,o4,ut,uv,ie,hk,hs,lmu,xmu,y,f0,j9,f9,f3]
     ·linarith only[o8,t4,h.q.hs,w4,w0,o7,ut,ur,hk,hs,rv,xmu,y,j9,f9,f3,g7]
    ·linarith only[o8,t4,w4,w0,o7,ut,uk,cm,ie,hk,hs,rv,lmu,xmu,y,f0,f9]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o4:=h.pay.pole.1;have o6:=h.pay.floor;have o7:=h.pay.pos;have o8:=h.q.he.1;have o9:=h.q.he.2;have t0:=h.q.hv.1;have t1:=h.q.hv.2;have t2:=h.q.hc;have t3:=h.q.hL;have t4:=h.q.hi;have t6:=h.q.ha;have t7:=h.q.hX;have w0:=h.cz;have w1:=h.bi;have w3:=h.b0;have w4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with f7|⟨f7,y0⟩|⟨f7,y0⟩|⟨f7,y0⟩
  ·specialize one f7
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[t0,t1,t6,w3,w4,hg,hw,high.eq,wax0]
   ·linarith only[t0,t1,t6,w3,w4,hg,hw,high.eq,wax0]
   ·linarith only[t2,t7,t0,w3,w4,w0,o7,o4,un,av,hg,ie,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[t2,t3,t7,t4,t0,w3,w4,w0,o7,o4,un,av,hg,ie,high.eq,wax0,wax1]
   ·linarith only[t2,t4,t0,w3,w4,w0,o7,o4,un,av,hg,ie,high.eq,wax0,wax1,wax2,wax3]
   ·rcases step53 r (22) with f0|f0
    ·rcases splitGap53 h.q.hp (by decide) (10) with j9|j9
     ·linarith only[o9,t0,t1,t6,w3,w4,hg,high.eq,wax0,j9]
     ·linarith only[t0,t6,w3,w4,hg,ie,high.eq,wax0,f0,j9]
    ·rcases h.vCases with j9|⟨j9,f9,g4,f8,y2,g9⟩
     ·rcases h.uCases with f3|⟨f3,g7,y3,y6,y8⟩
      ·rcases splitGap53 h.q.hp (by decide) (11) with f5|f5
       ·linarith only[t2,t3,t4,w3,w4,w0,o7,o4,f7,wax0,wax1,wax2,f0,j9,f3,f5]
       ·linarith only[t2,t3,o8,t4,w3,w4,w0,o7,o4,f7,wax0,wax1,wax2,j9,f3,f5]
      ·linarith only[t2,t3,o8,t4,t0,w3,w4,w0,o7,um,hg,high.eq,wax0,wax1,wax2,g7,y3]
     ·linarith only[t2,t3,t4,w3,w4,w0,o7,o4,hg,ie,high.eq,wax0,wax1,wax2,j9,f9,g9]
   ·rcases h.mains60 high with ⟨f0,g1⟩|⟨f0,g1,y1,g6⟩|⟨f0,g1,y1,g6⟩|⟨f0,g1,y1,g6,o1⟩|⟨f0,g1,y1,g6,o1⟩
    ·rcases h.vCases with j9|⟨j9,f9,g4,f8,y2,g9⟩
     ·rcases splitGap53 h.q.hp (by decide) (10) with f3|f3
      ·linarith only[t2,t7,o9,t0,w1,w0,o7,un,av,hg,high.eq,high.w2,wax0,wax1,wax2,g1,f3]
      ·rcases h.uCases with f5|⟨f5,g2,g5,g8,o0⟩
       ·rcases step53 k (26) with f4|f4
        ·linarith only[t2,t7,t0,w1,w0,o7,ie,high.eq,high.w5,f7,wax0,wax1,wax2,g1,f3,f5,f4]
        ·rcases step53 T (11) with f6|f6
         ·linarith only[t2,t7,o8,t4,w1,w0,high.eq,f7,wax0,wax1,wax2,g1,j9,f3,f5,f4,f6]
         ·linarith only[t2,t7,o8,t4,w1,w0,o6,high.eq,f7,wax0,wax1,wax2,j9,f3,f5,f4,f6]
       ·rcases splitGap53 h.q.hp (by decide) (11) with f4|f4
        ·rcases step53 T (10) with f6|f6
         ·linarith only[t2,t7,w1,w0,um,ie,lm,high.eq,f7,wax0,wax1,wax2,g1,j9,g5,f4,f6]
         ·rcases step53 b (0) with g3|g3
          ·rcases step53 i (0) with y5|y5
           ·linarith only[t2,t7,w0,o6,um,lm,high.w5,f7,wax0,wax1,wax2,g1,j9,g5,f4,g3,y5]
           ·linarith only[t2,t7,w0,o7,um,ie,lm,high.eq,f7,wax0,wax1,wax2,j9,f3,f6,g3,y5]
          ·linarith only[t2,t7,w1,w0,o7,um,ie,lm,high.eq,f7,wax0,wax1,wax2,j9,f3,f6,g3]
        ·linarith only[t2,t7,o8,w1,w0,o6,um,ie,high.eq,high.w5,f7,wax0,wax1,wax2,g1,j9,f4]
     ·linarith only[f0,y2]
    ·rcases splitGap53 h.q.hp (by decide) (10) with j9|j9
     ·rcases step53 p (53) with f3|f3
      ·linarith only[o9,t0,t1,high.eq,f7,wax0,g1,g6,j9,f3]
      ·linarith only[t2,t7,t0,t6,w1,w0,ut,hg,high.eq,high.w2,wax0,wax1,wax2,f0,y1,j9,f3]
     ·rcases h.vCases with f3|⟨f3,g7,y3,y6,y8,o2⟩
      ·rcases step53 p (79) with f5|f5
       ·linarith only[t2,t7,t4,w1,w0,ut,high.eq,f7,wax0,wax1,wax2,f0,g1,g6,j9,f3,f5]
       ·linarith only[t2,t7,o8,t4,w1,w0,ut,high.eq,f7,wax0,wax1,wax2,f0,g1,j9,f3,f5]
      ·linarith only[t2,t7,t4,w1,w0,o4,ie,high.eq,f7,wax0,wax1,wax2,g6,j9,f3,g7,o2]
    ·rcases h.vCases with j9|⟨j9,f9,g4,f8,y2,g9⟩
     ·rcases splitGap53 h.q.hp (by decide) (10) with f3|f3
      ·linarith only[o9,t6,hg,lm,g1,j9,f3]
      ·rcases step53 a (2) with f5|f5
       ·linarith only[t2,t7,t4,w1,w0,ut,high.eq,f7,wax0,wax1,wax2,f0,g1,g6,j9,f3,f5]
       ·rcases step53 p (53) with f4|f4
        ·rcases step53 e (0) with f6|f6
         ·linarith only[t4,g1,j9,f6]
         ·linarith only[t2,t7,t4,w1,w0,ut,lm,high.w5,f7,wax0,wax1,wax2,f0,g6,j9,f3,f6]
        ·rcases step53 e (0) with f6|f6
         ·linarith only[t4,g1,j9,f6]
         ·linarith only[t2,t7,t4,w1,w0,ut,high.w5,f7,wax0,wax1,wax2,f0,j9,f3,f4,f6]
     ·linarith only[o9,t4,high.w2,y1,j9,f9]
    ·linarith only[t2,t7,o8,t4,w1,w0,ut,ie,lm,high.eq,f7,wax0,wax1,wax2,f0,g1,g6]
    ·linarith only[t2,t7,o8,t4,w1,w0,ut,ie,lm,high.eq,f7,wax0,wax1,wax2,f0,g1,g6]
   ·rcases se f7 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[t2,t3,t7,o8,t4,w1,w0,o6,ut,av,ie,lm,high.eq,high.w2,f7,wax0,wax1]
    ·linarith only[t2,t3,t7,o8,t4,w1,w0,o6,ut,av,ie,lm,high.eq,high.w2,f7,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t3,t7,t4,t0,t6,w3,w4,w0,o7,ut,av,ie,high.eq,high.w2,f7,y0,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t3,t7,o8,t4,t0,t6,w3,w4,w0,o7,ut,av,high.eq,high.w2,f7,y0,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t3,t7,o8,t4,t0,t6,w3,w4,w0,o7,o4,av,high.eq,high.w2,f7,y0,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 12000000
set_option maxRecDepth 7200
theorem activeA32y60 {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ}
 (gate:StableGuard63 x z) (fit65:Fits60 x z) (low:x 4+x 5≤19000) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<281528000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (boost0:0≤boost) (w:WitnessB72 .a 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost):
 Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,_,pricesB,prices⟩:=w
  have sharedQuote6 := prices ⟨30000003000,30000003000,-23778125589,2321661048,14045419691,-16367064739,2321653048,0,7901869893,30000005000,1150220487,6337804554,-13134422033,3857243972,671747329,268109679,642873979⟩
  have mn:=band.mn
  norm_num at mn
  simp only[Fee53] at fee
  have add69:=prices ⟨276799083,276799003,-260003646,100000200,114819191,-214818791,-23988850,0,43532536,253859042,3908257,22422912,-103884458,22615245,6462765,7165129,3769204⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact payFreshA32x69⟩
  have p2:=prices ⟨11333980897,7062372641,-23117747681,5498093153,6060786048,-4496522920,-1303742090,122730103,3166587237,0,0,588293430,-5244761934,1519963994,361214843,0,253326979⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rA32y60p2⟩
  have p3:=prices ⟨1991208300,1352062800,-1824021700,587310200,919761900,-1106455900,-51866600,0,517420400,2613526000,29600000,157659500,-878363050,248362800,64365900,0,41393300⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rA32y61⟩
  have new1:=prices ⟨17773454,17773354,-16694470,6571981,7221814,-13793195,-1339487,0,2406226,50,250950,1504247,-6471978,1283510,414185,535521,213915⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pointA32_1_63⟩
  constructor
  ·have rpay71PriceProofA3263x273:=prices ⟨5548128364,4773474819,-4592918645,1879380069,1879380069,-1586109066,-361883794,161005149,1206736997,5000,0,6000,-1782827109,579233858,83687178,0,96538960⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofA3263x273⟩
   exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,dt,du,sl,ix,joint,cr,sr,db,back,xr] 29 0x11f4efe16aa276fa7c8516094482bf [_v,_1,_F,_j,_n,_c,_k,_d,_g,_h,_e,q1,_D,_u,_E,_o,_x,_p,_y,_i,qo,qp,qq,_f,_b] [0x51a94e7213ac68e7ba5f3d34710,0x3266c60d672d8b1f3b5e27c0,0x112e2f3be20ca3a600e0,0xe7c87b131f6fc38ad18,0x19341d0d1260a899f0452690,0xb35850ab8a25457a1910,0x2b4122b9dcfa1e4167e301d0,0x2a1a611da8040761099df8c4,0x2a1a611da8040761099df8c4,-0xb6643cd3087fb7f76f02c48,0xeccf15726a33b314bc838a40,0x222a9c80694a8e2e30238b73,0xf3321fe1c6d1cd7e971a7e0,0x222a9c80694a8e2e30238b73,0x5b321e69843fdbfbb781624,0x3580a2012c05db2a66c373cc,0x16cc879a610ff6feede0589,0x14a4f0717a0f1c524700,0x1301b3db0a54314e10fb7278,0x30a832d69cda51b5f9a9740,0xc36b10ad97aed4f533a8544,48890811043200,0x10e96c16824d186e0,0x2852447655ad69cbb919350,-0xb6643cd3087fb7f76f02c48,0x3b33c3e7c449d8ea223b89f0] rfl (by decide +kernel) ⟨b.tn,gate.crossFour68,fit65.volume,b.n0,b.n1,b.p9,b.p10,b.p15,b.p16,b.un,b.sn,b.ht,b.ha,b.r0,b.r4,b.r6,band.cap,band.cc,fee,mn,p2,rpay71PriceProofA3263x273,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
  ·exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,((1000000 * x 1 + 2387812 * x 4 + 1193814 * x 5 - 1107063 * x 6 - 79247 * z) / 1000000),db,dt,du,ix,cr,joint,back,xr,sr] 29 0x8d66064916e5aa4fbc7d [_G,_n,_l,_q,_c,_k,_r,_d,_g,_s,_h,_e,_m,_z,_A,_F,_i,_p,qr,_H,qs,_t,_f,_b] [0x98f1af508a3f984988,0x88efab08ad6380,0x4dc44036661cf00,0x5a7aff239fc4ee0,0x17c77c1ee2a2324,0x2380e697ae5f8bf,90716409266741412,0x1afa51cdd983998,90716409266741412,-0x665ab5dedc2ce8,0x7b3237da54eec00,0xb42ee318f963240,0x10600db5c8d9da40,0x716ee8b430e3b30,0x1663d7c8c029d2c,0xccb56bbdb859d,1775211784,0x39a40f8597f228,0x7c4d292e59c1fc,44196144,5598037821484488,0xb6f16e158a6e9a0,-554826201648,-0x665ab5dedc2ce8,0x1afa51cdd983998] rfl (by decide +kernel) ⟨b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,fit65.volume,mn,band.cc,p2,fee,qNeg,(div_mul_cancel₀ (1000000 * x 1 + 2387812 * x 4 + 1193814 * x 5 - 1107063 * x 6 - 79247 * z) (by decide : (1000000:ℚ) ≠ 0)),(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
  ·intro db0 dt0 du0 ix0; left
   rcases band.layer32 rfl with layer|layer|layer
   ·exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,db,dt,du,ix,joint,cr,back,xr,sr] 28 0xd84d9884292ad031218a5 [_j,_n,_l,_q,_c,_k,_r,_d,_g,_v,_h,_e,_m,_o,qt,_i,_x,_p,qu,qv,_I,_J,qw,_f,_b] [0x1d0116e4b4841941404,95808242866007000,0x466304540ecaf598,0x794c865f5128aa8,0x210bfe3ba8a840d0,0x3305c56a1b56796b,0x2fcb6dc2f20b9e74,0x22d01a2051471b74,0x2fcb6dc2f20b9e74,-0x38837c9513db548,0xfc805af5bf683520,0x19f59643c1164fc20,0xafcfb7227a5e93a8,0xc5cc3409c57fa7c,0x7106f92a27b6a9,9894329081715800,0x650f25a5227ab82,0x11a7603d02b694700,0xeddaf87bcf18102,80618600,7787739536,0x260e7b585f14c3c,0xf23ff5b513f9306c,0xa7b9276c880,-0x38837c9513db548,0x22d01a2051471b74] rfl (by decide +kernel) ⟨b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.dn,b.tn,b.un,b.ixn,b.r6,fit65.den,mn,band.cap,band.cc,p2,p3,fee,layer,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
   ·exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,((1000000 * x 1 + 2387812 * x 4 + 1193814 * x 5 - 1107063 * x 6 - 79247 * z) / 1000000),db,dt,du,ix,joint,cr,xr,back,sr] 29 0x2baea07a49a3e1120bd10806c85 [_G,_j,_q,_c,_k,_r,_d,_g,_s,_h,_e,_m,_z,_A,_K,_i,_L,_M,_N,qx,qy,_H,_B,qz,_t,_f,_b] [0x3e2356129f4dc8ef4ff505adc,0x8aea6434d2908579968,0x158046138de782ff2bf20,0x784639f02ae0f6c720500,0x82bd26edce3ddfd830075,0x6a28066c1789a093586cc,0x85f5b17d42555171fc1fc,0x6a28066c1789a093586cc,-0x1b5eef1a2ee8b555b79f8,0x7fcfec5e09358deaa400,0x375017e5022f4119b37760,0x4dab690fd862f0854feb60,0x232583d214078040bcff78,0x5fcc44dba42e7aac02ae4,0x36bdde345dd16aab6f3f,0xd1e78bc79b44ac221e8,0x4589116a7f75e84ec1e,0x8390d1d23c4018a80,0x18bc6d7cacb087d3800c6,0x56018fb00c78d6dbabd0,55658272444600,0x2a19dcbe27c29740,0x463418f19accb33478f4,0x1734474a063cbbf333cfc4,0x210433a171802969c,-0x86055388b258a10,-0x1b5eef1a2ee8b555b79f8,0x85f5b17d42555171fc1fc] rfl (by decide +kernel) ⟨b.hz,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,fit65.range,mn,band.cap,band.cc,band.xx,p2,new1,fee,layer,qNeg,(div_mul_cancel₀ (1000000 * x 1 + 2387812 * x 4 + 1193814 * x 5 - 1107063 * x 6 - 79247 * z) (by decide : (1000000:ℚ) ≠ 0)),(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
   ·exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,((1000000 * x 1 + 2387812 * x 4 + 1193814 * x 5 - 1107063 * x 6 - 79247 * z) / 1000000),back,db,dt,du,cr,xr,joint,sr] 28 0x2f7c3f04e6a64ce8bdf26800c790e98fd2585c26df7 [_j,_q,_c,_k,_r,_d,qA,_s,_h,_e,_m,_z,_i,_p,_O,qB,qC,qD,_I,qE,qF,qG,_t,_b] [0x4f8eb8fc4195a86feef4c2667586cf9da65618ba,0xc0269faed658b70742fc36d3e2e1adce58b8,0x4126e68042b8ed9a80e8718e6148d9151be8c,0x80a8617026384edc9b296c01872c718174515,0x8f84c1db61e4199c840c27debaf69d02d66e2,0x4126e68042b8ed9a80e8718e6148d9151be8c,0x8f84c1db61e4199c840c27debaf69d02d66e2,0xef622b19f47a94edb54e914d60bdf4a08029,0x1450baab22c68518b8039db693d83dea4100,0x24963ab859669c9d07f26d4af4afca7eb44,0x34edfd398404523cc2e5c4b97b3fe1022bcb28,0x4a624ef09af5ba0ffbd74f0c71b140d6c0a3f0,0x219086644437758e4e4907b80e8dde68024c24,0x479095a4c1eb6c00747c4bfb03e41b062374,0x1b6a9b5561171e8fc34fce8a924e82bf112e3,0x463950c0af758a1fd9ea0f84e3ef48b87468,0x385701f0662ae0fb3facc6633f84,0x42874f9ee60b9b99e9ccc85d6d7c,0x1df66cc80acd75edfbfe9ba9cd1b0c,0x4bcdcbfbe4d98ba96e224dcfc8b605c4a688,0x1f1eef9fc0180e0197ea80a5e78b9eef98940,0x28f7aeaa0085d43426d565667ca3574,0x1fed0053e22cddab29d127152693cdc54,-0x154d5c1b789054c6152671a233725e4,0x7cff7146bfd792d5ee3c15e1b978563d3bf30] rfl (by decide +kernel) ⟨b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.op1,b.bn,b.dn,b.tn,b.un,mn,band.cc,band.xx,p2,p3,new1,fee,layer,add69,qNeg,(div_mul_cancel₀ (1000000 * x 1 + 2387812 * x 4 + 1193814 * x 5 - 1107063 * x 6 - 79247 * z) (by decide : (1000000:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
  intro j l g jn jt jo ln lm gn gm failureB
  have failure:-341516128000+1100000*x 1+20000*back+3863250*x 4+1413000*x 5-1336750*x 6-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j-8100000*l+12000000*g≤0:=by linarith only[failureB,boost0]
  refine ⟨?_,?_⟩
  ·by_contra! contraA73
   obtain ⟨deny73_0,deny73_1,deny73_2,deny73_3,deny73_4,deny73_5,deny73_6,deny73_7⟩:=contraA73
   suffices (1387204070649856-4398279200*(x 1)-80038240*back-3046649318*(x 4)-5673928600*(x 5)+5315231162*(x 6)-7225152160*db-1284435840*dt+4478317440*du-6403059200*ix-17925441118*j-12200000000*l+20840000000*g<0 ∨     1286300809476992-4080424400*(x 1)-87101680*back-2577184851*(x 4)-2789394400*(x 5)+4978354149*(x 6)-7862777960*db-2103794880*dt+4167526080*du-6968134400*ix-19906763251*j-12200000000*l+20840000000*g<0 ∨     1387205366649856-4398279200*(x 1)-80038240*back-5478925358*(x 4)-5673928600*(x 5)+5315231162*(x 6)-7225152160*db-1284435840*dt+4478317440*du-6403059200*ix-17925546518*j-7600000000*l+20840000000*g<0 ∨     1202808589236608-3807119600*(x 1)-93175120*back-2173094689*(x 4)-3814346440*(x 5)+4687838271*(x 6)-8411034840*db-2808313920*dt+3900294720*du-7454009600*ix-17745870769*j-12200000000*l+20840000000*g<0) by
    rcases this with h|h|h|h
    ·exact (not_lt.mpr deny73_0) h
    ·exact (not_lt.mpr deny73_1) h
    ·exact (not_lt.mpr deny73_2) h
    ·exact (not_lt.mpr deny73_3) h
   rcases band.layer32 rfl with layer|layer|layer
   ·have extra72a286x0:=sharedQuote6 ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofA3263x286⟩
    have extra72a286x1:=prices ⟨1635884991,1106800508,-1243534802,400281737,635087849,-403432423,-199862855,-117403056,235924632,0,0,5000000000,-381407727,113243844,24574548,0,18873971⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteA32x1x60⟩
    right;right;right
    apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,du,db,dt,ix,joint,cr,xr,sr,back,j,l,g] 31 0x891e35daefc7ad37a60eb1725225d7195d1dd352f698b1b [_C,_n,_c,_k,_d,_g,_h,_e,_u,qH,_E,_o,_x,_p,_O,_P,qI,qJ,qK,qL,qM,qN,_J,qO,qP,qQ,qR,_f,_b] [0x44f34d8077ef657f53cbc55dd36dffd6b7ac67e72c00,0x274c749b195e35590c5494a4afcf3cb5e0fce3180,0xf7f8704467f0e636fa21b2c4351830889d76765e8,0x213ae40c69789f55be2d6203418abddf0ed069913e,0x195363aaced30450b842c8c4ac496ada583e8037f4,0x200e105d630aa5ec5c27eabe66b5360c8244854358,-0x157cd5a507daf53ddbd1a97d586521532e904eb50,0x21a16891c4129fedadab4d1e87e6fe00a2f345adf0,0x6941045fc36a3bc44ad71d9edf2df4c0ff5a4a880,0xabe6ad283ed7a9eede8d4beac3290a99748275a8,0x6baacb29437a19ba3e521f9ba6bcb322a06050b64,0x13d6cf3b70212fa70fadd19c4c2a8c54174be5fc08,0x2af9ab4a0fb5ea7bb7a352fab0ca42a65d209d6a,0xbd5fba50a7a232da5359d0cb5c1eb3bf0ce6d6b100,0x994ae02a669f58e856f31b3241c3e41146aba9fa0,0x6872ec9dba83bec87666dd725307239ab8beae0,0x188f2b72bae36073288fe593a82a53d3c75931070,0x1b432faa2462ea8c94cd2db798b9c600,0x124741b40587bf7e7dce16e2ad1862e7130,0xacc711dbcb5af9f0106b5d7b588cfd4a9b2c3487d8,0x1119a7d65b45d5d62d8c7b3c1846f7f12bfce971e0,0x1cbfdc7e2efc794cf83e9c589c5e68bd855dc93300,0x21185285c38202cb2f7ba690e177459f5fbe3,0xa280cc60b5f63bede5778a6afbd729d8953df5d518,0x423cfa9b100f2416cf06341124b9071478093daa0,0x1a24da86394c1b3bd464faed549794c80,0x1c7fdc1dae8edf7cb0dcc337892e23e0,0x53fb224bc8917c9638011bc5b22b824aca,-0x157cd5a507daf53ddbd1a97d586521532e904eb50,0x1482b5e898600750fe8c5ee836edb55eb0c06871b0] rfl (by decide +kernel) ⟨u0,b.n1,b.p9,b.p10,b.p15,b.p16,b.dn,b.tn,b.r0,b.r3,b.r4,b.r6,band.cap,band.cc,band.xx,fee,p2,p3,jn,lm,gm,failure,layer,band.mn,extra72a286x0,extra72a286x1,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
   ·left;apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,((1000000 * x 1 + 2387812 * x 4 + 1193814 * x 5 - 1107063 * x 6 - 79247 * z) / 1000000),sl,ix,du,db,joint,cr,xr,dt,back,sr,j,l,g] 33 0x27265c67680b0556792f1db4354ee7dfb6d [_j,_n,_c,_d,_g,_s,_h,qS,_e,_Q,qT,_R,qU,qV,_i,_L,_M,_N,qW,qX,_S,_T,_U,qY,qZ,_V,_B,j0,_t,_f,_b] [0x2566e6498b2f167001d0035621a429840,0x53e2b908a1fc314774321ba6ceff0,0x4fb2f6f0cd2350ac4b20f46a80,0x75618e7e87e2439aec99bdfe084f7,0x5fd546694d53cb9bb550ddf8a4e24,-0x18a046f9f851136654795662d07a8,0x7deab8c7367816da5bbab3800,0x5fd546694d53cb9bb550ddf8a4e24,0x5fd546694d53cb9bb550ddf8a4e24,0x1477ce1634b2a6245d14c7f9a3d57c,0xc50237cfc2889b32a3cab31683d4,0x6c82f7a45484758c827a94e01bafc,0x31408df3f0a226cca8f2acc5a0f5,0x9344fce2c63130e8eb871d4877a0,0xaf15e489b2e8abeeb6b705af0,0x6623e6bfe5801041ebd8b5ef8,0x787d16c6a0aff5b6d70841500,0x161eceb894865d0204797c11d4558,0x4ec3cf4726f713bb26b9dfa877a0,0x15d3378b2e936c18e0,0x268e6db0336b81d41bd9ae80,0x31ea956f6e27ea8d0d4bc67fb6c0b0,0x7306fe5ca624286971e053d68900,0x9dec808575f31d720de461dc9fa60,0x17a828df2a1d94ed68d1a280932260,0x84f75ffce4a1836a021b8aa8,0x3eed98c70ec0e628ef0859501110,0x154037531cda9573343bf5da36c674,0x1671152deb64877dad32b0,-0x84088e3e1f320c655de0,-0x18a046f9f851136654795662d07a8,0x78d4794d19c065110494ad7f8f4b0] rfl (by decide +kernel) ⟨b.n0,b.n1,b.p9,b.p15,b.p16,b.op1,b.sn,b.hb,b.ixn,b.r0,b.r4,b.r6,u0,fit65.variation,mn,band.cap,band.cc,band.xx,p2,new1,jn,lm,gn,gm,failure,fee,layer,qNeg,(div_mul_cancel₀ (1000000 * x 1 + 2387812 * x 4 + 1193814 * x 5 - 1107063 * x 6 - 79247 * z) (by decide : (1000000:ℚ) ≠ 0)),(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
   ·rcases band.earlyLine32 rfl with mass70|mass70|mass70
    ·right;right;right
     have rpay71PriceProofA3263x286:=sharedQuote6 ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofA3263x286⟩
     obtain ⟨cc73,xx73⟩:=band.cut32x73 rfl
     have line73:=prices ⟨714409930403648,714409930403648,-1301995009454720,241962165294188,409035339433172,-650997504727360,-21449742927508,0,175427333388497,1301995009454720,14548323296192,35848894991328,-383120178704458,86946883270548,32870232494305,11424013516956,14491147211758⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact A32Case73x300cAllb4m0u0⟩
     apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,du,db,sl,ix,cr,xr,sr,j,l,back,dt,g,joint] 32 0x5abc7d042965c5f3b4a5 [_C,_l,_c,_d,_g,_h,_e,_W,_m,_u,_o,_X,_Y,_y,_Z,j1,j2,j3,j4,_0,_j,_S,j5,j6,j7,_f,_b] [0x391246a3c2a10d1f80,7274161648096000,0x37f2e8708b95bf0,98907312525869875,94215181260477500,-5362435731877000,0x1c016c0857b1d80,0x21c197b48e04f70,0xcd6145fd657b34,0x6544d0550b1bf0,0x9868dae76f644,670304466484625,0x45e5dd2371fed6,0x512c28d72cc2c,0xcdee7c87c766c,0x64800d255c25170,0x1a7eb4c2621d200,99990813264,0x73a3f066f26e80,0x270c03c206b48d0,94215181260477500,0x746fa5528594f0,0x47c7794e795000,4507810670640750,500,56606800,-5362435731877000,0xd6e7d3abdc7178] rfl (by decide +kernel) ⟨u0,b.n3,b.p9,b.p15,b.p16,b.dn,b.sn,b.hm,b.ixn,b.r0,b.r6,band.cc,band.xx,fee,jn,lm,failure,layer,mass70,mv.hb,b.n0,gn,cc73,line73,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    ·right;right;left;apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,dt,sl,ix,cr,xr,du,db,sr,joint,back,j,l,g] 32 0x81ff352f687a1a75953d9555 [_n,_l,_c,_k,_d,_v,j8,_2,_3,_P,_i,_4,_5,_6,_w,_7,_8,_9,q0,_B,_q,_r,_g,_Q,_R,q2,_f,_b] [0x78b3b5a4437a4505822ce0,0x4b5558096cafa7d0,0x3d8b6593d603d6d8,0x185f1b6b81dbbb9ee3c,0x13e5c561030213d71d0,0x13e5c561030213d71d0,0x1aea37513b533364c40,0x497b0a1ad0fbf0e960,0x105a846ad6412cd730,0x1e9556b39df81fd340,0xd10a05c1c2b913820,0xf02885fe9cae80,0x80159ccc0f4c0,0xc0bd9ced2c4003d4df0,0x366c122ca3d3de39260,0xcdba732913c97ef160,0x68fa82253964aa9ca60,6976212968782743,5633212531500000,0x49d09ec34a048,0x469838706e543c90e80,0x1687b4989ca6946ea10,0x35a90578d93e667af0,-0x51cf49e47d42d769a0,0x15bb9e9032fcc4c23f0,0xa39e93c8fa85aed34,5321676420375,-0x51cf49e47d42d769a0,0x19162ee7c090ab29ee0] rfl (by decide +kernel) ⟨b.n1,b.n3,b.p9,b.p10,b.p15,b.tn,band.cc,band.xx,u0,fee,mn,new1,jn,lm,gn,gm,failure,layer,gate.short41b,mass70,b.p8,b.p11,b.p16,b.r0,b.r6,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    ·right;right;right
     have rpay71PriceProofA3263x286:=sharedQuote6 ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofA3263x286⟩
     have rpay71PriceProofA3263x288:=prices ⟨30000003000,10600397611,-29999997000,7484816471,15992632671,-23477433142,769719451,0,8024429180,27255329671,854635224,2788799831,-15090665610,3911725813,1140340250,249998776,651954285⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofA3263x288⟩
     have line73:=pricesB ⟨2662759744632494426326503121783520,2662759744632494426326503121783520,-4428032495803813017734775025327040,1015970674912372686270001941580552,1198045572989533822597385571082968,-2214016247901906508867387512663520,-269337344204118655206504182293816,0,226414847845246389536551117529251,2885308350881092582233492317914272,44433926629548486608064419287392,-291022638309616688641654433491088,-1058311852653117886552416271010948,162524620952835502011048974500117,91404971061708821706138069414431,116942819719996370078889625643923,22790900616419565966079674428097⟩ ⟨by decide,by decide,by decide,by exact A32Case73x307cAllb8m1u1⟩
     apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,du,db,sl,ix,cr,xr,sr,j,g,joint,dt,back,l,boost] 33 0x13db027e1d9a420c445f2677263924851729 [_C,_j,_c,_d,_g,_h,_e,_W,_u,_o,_X,_Y,_y,_Z,q3,q4,q5,_D,_0,_l,q6,_w,q7,q8,q9,qa,_f,_b] [0x377857afb3984de60b15952aaaf0ac4d8,0x602316ae3a2735946a83e2f15cb80,0x117b7385236dc37ac23fd8a302c678,0x41fc40582d1619fd16998bc8c48ec2,0x3795892faeb401745808a9f489c148,-0xc306e83d3d859ea071aa4932d5af0,0x2494ff026f45c60964303424d25560,0x6a3ed7813ec2e97d51e80de35d9478,0x3265a4c6b513b1e4f238f5c246f118,0x6183741e9ec2cf5038d524996ad78,0x1860dd07a7b0b3d40e3549265ab5e,0x982d04c919258b73e1e27ab479517,0x2f11946f3cccfcb867a19ae0849c7,0x1c1d16e14672edc04f0ba3269acba,0x13d750547c715347c3ec1c5f31824b8,0x4f732d397eb1086d64bcdb68cb3c00,0x29a044b625f29b3b29406f545ce64,0x8b159fe762aa94b10ea80,0x43a98adafb362407a66e2c8ce218,0x3795892faeb401745808a9f489c148,0xa6a2f8c55ff9b3a3dd1d2711b8b438,0x998ef721374b8f706f583b13f718c,0x89b030ff586ef9f8402f466c2a080,0x59b32ca8d27d369a7126a754c,0x718c743b5acbc87d063eec,500,0x4fbbb6892ccc1cd55c16c0,-0x15c95df5e74d12e10e1028446ccc7c,0x387ddc089effded9f5c6480bdd9e90] rfl (by decide +kernel) ⟨u0,b.n0,b.p9,b.p15,b.p16,b.dn,b.sn,b.hm,b.r0,b.r6,band.cc,band.xx,fee,jn,gm,mass70,rpay71PriceProofA3263x288,mv.ha,mv.hb,b.n3,b.p14,ln,failureB,deny73_7,line73,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
  ·exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,((1000000 * x 1 + 2387812 * x 4 + 1193814 * x 5 - 1107063 * x 6 - 79247 * z) / 1000000),back,du,sl,ix,db,joint,cr,xr,dt,sr,j,l,g] 33 0x7e351bcd3330e2f92c248000aae8a4b0a781a9 [_l,_c,_d,_g,_s,_h,_e,_m,qb,qc,qd,qe,_A,qf,_K,_i,qg,qh,qi,qj,qk,ql,_w,_T,_U,qm,_V,qn,_t,_f,_b] [0xaa9599cb461a25c0ebbdf02f7af17c2c80,0x2e6967d2545868bdede012a3f9631adc0,0x161ae2a856795c14060e898b66d4de34,0xde9469e137d1a27eb88af7bba8f1eb08,-0x46b0228fff6dab6a9afc2bb487ab8e90,0xa7f07861f04c34056960dcd0c2ead800,0xd3e1207461668f0d798bef01d9f4640,0x5fef60b1e783ba60b6849eee1de7c2000,0x1f237158fee2e1ea0277d48f0dee5223a,0x113a2abaeb65c7c216ef2513535f33732,0xde9469e137d1a27eb88af7bba8f1eb08,0x23581147ffb6d5b54d7e15da43d5c748,0x106c24981713aed80c9b98871369ada78,0x8d60451ffedb56d535f857690f571d2,0x121b42d588109efbc260d85e43df42040,0x44fde7da91595fbbe9b7d22ba818eb760,0x27ced75650125bf179f68066f905ff58,0x4dafcf130c818918a9cf40,0x55d85a17513a9891cc9af30d5d73eb08,0x32c8e708208d1f696f7e7c128,0x1d1bd92f2dc7ba29b97cca760,0x18dc194dc68fd9f3698a0,0x29a2dfe0c387734376d85aa487e6eb820,0x1addd6c705e7b293d2c5a97a8e3b477c0,0xb06c4e4cbb7f79dff26160b924799d5a0,0xdd90b111f095015454c0c39f1778cb100,0x135c5465078705601c33dcafcc23,0xdbc37602e5813a0ed9ac7203a901780,0x1898e5c66d7fd4968ad516db7,-0xb018df5ac8f35a04fc838488860,-0x46b0228fff6dab6a9afc2bb487ab8e90,0x12a1a5ac970f1c33617379e4b7a70a1c0] rfl (by decide +kernel) ⟨b.n3,b.p9,b.p15,b.p16,b.op1,b.bn,b.un,b.sn,b.ha,b.hb,b.r0,b.r4,b.r6,u0,fit65.range,mn,band.cap,band.cc,band.xx,p2,new1,jt,ln,lm,gn,failure,fee,qNeg,(div_mul_cancel₀ (1000000 * x 1 + 2387812 * x 4 + 1193814 * x 5 - 1107063 * x 6 - 79247 * z) (by decide : (1000000:ℚ) ≠ 0)),(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
