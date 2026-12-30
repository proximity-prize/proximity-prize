import ProximityPrize.SubmissionBinaryLower.ExtraEdge74
import ProximityPrize.SubmissionBinaryLower.Edge73row15_93
import ProximityPrize.SubmissionBinaryLower.MoreEdge72row5_72345
import ProximityPrize.SubmissionBinaryLower.TEdgeCost3x70
import ProximityPrize.SubmissionBinaryLower.TEdgeLedger70
import ProximityPrize.SubmissionBinaryLower.MoreEdge72row15_72275
import ProximityPrize.SubmissionBinaryLower.MoreEdge72row13_72043
import ProximityPrize.SubmissionBinaryLower.Edge73row6_94
import ProximityPrize.SubmissionBinaryLower.EdgeRefund6x72
import ProximityPrize.SubmissionBinaryLower.Edge73row11_94
import ProximityPrize.SubmissionBinaryLower.Edge73row10_51
import ProximityPrize.SubmissionBinaryLower.EdgeRefund8x72
import ProximityPrize.SubmissionBinaryLower.TEdgeCost9x70
import ProximityPrize.SubmissionBinaryLower.FarkasCore
local notation "OD" a:arg b:arg => (by clear * - a b;omega)
local notation "OC" a:arg => (by clear * - a;omega)
set_option Elab.async false
set_option linter.all false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 6200000
set_option maxRecDepth 7200
namespace ProximityPrize.SubmissionBinaryLower
noncomputable section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
private theorem AmP {a b:Int} (h:b<a ->False):a<=b:=Int.not_lt.mp h
private abbrev _k:=FQ.E.k
private abbrev _a:=FQ.E.add
private abbrev _s:=FQ.E.sub
private abbrev _m:=FQ.E.mul
private abbrev _g:=FQ.E.neg
private abbrev _l:=FQ.R.le
private abbrev _t:=FQ.R.lt
private abbrev _e:=FQ.R.eq
private abbrev OX:FQ.E:=.v 0
private abbrev OB:FQ.E:=.v 1
private abbrev Os:FQ.E:=.v 2
private abbrev OK:FQ.E:=.v 3
private abbrev QN:FQ.E:=.v 4
private abbrev Qh:FQ.E:=.v 5
private abbrev QX:FQ.E:=.v 6
private abbrev SQ:FQ.E:=.v 7
private abbrev Rw:FQ.E:=.v 8
private abbrev UC:FQ.E:=.v 9
private abbrev Xr:FQ.E:=.v 10
private abbrev Xw:FQ.E:=.v 11
private abbrev lA:FQ.E:=.v 12
private abbrev ADV:FQ.E:=.v 13
private abbrev KS:FQ.R:=(_l (_k 0) QX)
private abbrev ME:FQ.R:=(_l (_k 0) Qh)
private abbrev Me:FQ.R:=(_l (_k 0) SQ)
private abbrev NH:FQ.R:=(_l (_k 0) (_a (_s (_s (_m 2 OK) UC) (_m 4 QN)) (_m 3 Qh)))
private abbrev Nf:FQ.R:=(_l (_k 0) (_s (_s (_k 1) Qh) QN))
private abbrev Nw:FQ.R:=(_l (_k 0) (_s (_k 1) OB))
private abbrev Ol:FQ.R:=(_l (_k 0) (_a Rw Xr))
private abbrev Oi:FQ.R:=(_l (_k 0) (_g Os))
private abbrev PG:FQ.R:=(_l (_k 0) Xw)
private abbrev Qi:FQ.R:=(_l (_s (_s (_s (_m 8 OK) (_m 4 UC)) (_k 34)) (_m 31 Qh)) Xw)
private abbrev RY:FQ.R:=(_l (_k 0) (_g QN))
private abbrev Rj:FQ.R:=(_l (_k 0) (_s (_s OX OB) (_m 2 lA)))
private abbrev Ss:FQ.R:=(_l (_k 0) (_a (_s SQ Os) (_m 4 Xr)))
private abbrev TJ:FQ.R:=(_l (_k 0) (_s OB QN))
private abbrev UF:FQ.R:=(_l (_k 0) (_a (_s OK OX) UC))
private abbrev WE:FQ.R:=(_l (_k 0) Rw)
private abbrev WM:FQ.R:=(_l (_k 0) ADV)
private abbrev Tt:FQ.R:=(_l (_k 0) (_a (_s (_s UC (_m 2 Os)) ADV) OX))
private abbrev XA:FQ.R:=(_l (_k 0) (_s (_a OX Qh) UC))
private abbrev Wy:FQ.R:=(_e Xr (_k 16))
private abbrev XV:FQ.R:=(_l (_k 0) (_s OX (_k 2)))
private abbrev XK:FQ.R:=(_e Xr (_k 32))
private abbrev Yy:FQ.R:=(_l (_k 0) lA)
private abbrev ZL:FQ.R:=(_l (_k 0) (_a (_a (_s Rw Os) OX) Qh))
private abbrev Yo:FQ.R:=(_e Xr (_k 8))
private abbrev Z8:FQ.R:=(_l (_k 0) (_s (_a (_s OK OX) UC) Xr))
private abbrev lE:FQ.R:=(_l (_k 0) (_s Os (_m 4 Xr)))
private abbrev lM:FQ.R:=(_l (_k 0) (_s Os (_m 8 Xr)))
private abbrev vJ:FQ.R:=(_l (_k 0) OX)
private abbrev tS:FQ.R:=(_l (_k 0) (_g UC))
private abbrev _rE:FQ.R:=(_l (_k 0) (_s (_a (_s (_m 5 Xr) OK) OX) UC))
private abbrev qW:FQ.R:=(_l (_k 0) (_s QX (_m 4 Xr)))
private abbrev _rG:FQ.R:=(_l (_k 0) (_s (_a (_s OK OX) UC) (_m 3 Xr)))
private abbrev _rH:FQ.R:=(_e Xr (_k 64))
private abbrev yX:FQ.R:=(_e Xr (_k 128))
private abbrev _rJ:FQ.R:=(_l (_k 0) (_s Os (_m 12 Xr)))
private abbrev _rK:FQ.R:=(_l (_k 0) (_s (_m 4 Xr) Os))
private abbrev _rL:FQ.R:=(_l (_k 0) (_s (_s (_s OX UC) OK) Xr))
private abbrev _rM:FQ.R:=(_l (_k 0) (_s (_s (_a (_m 2 OX) Qh) (_m 4 QN)) UC))
private abbrev _rN:FQ.R:=(_e Xr (_k 256))
private abbrev _rO:FQ.R:=(_l (_k 1) lA)
private abbrev _rP:FQ.R:=(_l (_k 0) UC)
private abbrev _rQ:FQ.R:=(_l (_k 0) (_a OK Qh))
private abbrev _rR:FQ.R:=(_l (_k 0) OB)
private abbrev _rS:FQ.R:=(_l (_k 0) (_s (_a (_a (_s (_a (_m 4 Os) (_m 4 OX)) (_m 2 OB)) (_m 5 Qh)) (_k 2)) (_m 5 UC)))
private abbrev _rT:FQ.R:=(_l (_k 0) (_s SQ Os))
private abbrev _rU:FQ.R:=(_l (_k 0) (_s (_a (_m 2 lA) OB) OX))
private abbrev _rV:FQ.R:=(_l (_k 0) (_a OK UC))
private abbrev _rW:FQ.R:=(_l (_k 0) (_s Rw (_m 6 Xr)))
private abbrev _rX:FQ.R:=(_l (_k 0) (_g OX))
private abbrev _rY:FQ.R:=(_l (_k 0) (_s UC (_k 2)))
private abbrev _rZ:FQ.R:=(_l (_k 0) (_s (_s OX UC) OK))
private abbrev QH:FQ.R:=(_l (_k 1) OB)
private abbrev _r1:FQ.R:=(_l (_k 0) QN)
private abbrev _r2:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 700 OK)) (_m 4482 OX)) (_m (-5174) OB)) (_m (-3011) Os)) (_m 701 Qh)) (_m (-9999) QN)) (_m 2008 Rw)) (_m 1 OB)) (_m 1507 SQ)) (_m 350 QX)) (_k 0))
private abbrev _r3:FQ.R:=(_l (_k 0) (_s Rw Os))
private abbrev _r4:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 82344 OX)) (_m (-82344) OB)) (_m (-48957) Os)) (_m 97943 Qh)) (_m (-100000) QN)) (_m 32638 Rw)) (_m 24479 SQ)) (_m 5692 QX)) (_m 1423 Xw)) (_k 0))
private abbrev _r5:FQ.R:=(_l (_k 256) Xr)
private abbrev _r6:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 OK)) (_m 821296 OX)) (_m (-821293) OB)) (_m (-492088) Os)) (_m 749795 Qh)) (_m (-999999) QN)) (_m 328144 Rw)) (_m 1 OB)) (_m 246109 SQ)) (_m 54996 QX)) (_m 13749 Xw)) (_k 0))
private abbrev _r7:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 OK)) (_m 5002 OX)) (_m (-4999) OB)) (_m (-3073) Os)) (_m 4754 Qh)) (_m (-9999) QN)) (_m 2049 Rw)) (_m 4753 OB)) (_m 1538 SQ)) (_m 415 QX)) (_m 105 Xw)) (_k 0))
private abbrev _r8:FQ.R:=(_l (_k 1) Qh)
private abbrev _r9:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 657 OK)) (_m 4349 OX)) (_m (-4999) OB)) (_m (-2919) Os)) (_m 658 Qh)) (_m (-9999) QN)) (_m 1947 Rw)) (_m 1 OB)) (_m 1461 SQ)) (_m 329 QX)) (_k 0))
private abbrev ATd:FQ.R:=(_l (_k 0) (_s (_a (_s Xr OK) OX) UC))
private abbrev AS8:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1320 OK)) (_m 8686 OX)) (_m (-9999) OB)) (_m (-5906) Os)) (_m 1321 Qh)) (_m (-9999) QN)) (_m 3938 Rw)) (_m 1 OB)) (_m 2954 SQ)) (_m 661 QX)) (_k 0))
private abbrev ASC:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 712 OK)) (_m 4531 OX)) (_m (-5237) OB)) (_m (-3066) Os)) (_m 713 Qh)) (_m (-9999) QN)) (_m 2045 Rw)) (_m 712 OB)) (_m 1535 SQ)) (_m 357 QX)) (_k 0))
private abbrev AT5:FQ.R:=(_l (_k 0) (_a (_a (_s (_m 6 Xr) (_m 2 Os)) OX) Qh))
private abbrev AT6:FQ.R:=(_l (_k 0) (_s (_a (_s OK OX) UC) (_m 5 Xr)))
private abbrev AW0:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 712 OK)) (_m 4531 OX)) (_m (-5237) OB)) (_m (-3066) Os)) (_m 713 Qh)) (_m (-9999) QN)) (_m 2045 Rw)) (_m 712 (_k 0))) (_m 1535 SQ)) (_m 357 QX)) (_k 0))
private abbrev AX3:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 700 OK)) (_m 4482 OX)) (_m (-5174) OB)) (_m (-3011) Os)) (_m 701 Qh)) (_m (-9999) QN)) (_m 2008 Rw)) (_m 1 (_k 0))) (_m 1507 SQ)) (_m 350 QX)) (_k 0))
private abbrev AYJ:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 OK)) (_m 81565 OX)) (_m (-81559) OB)) (_m (-49048) Os)) (_m 100002 Qh)) (_m (-99013) QN)) (_m 32699 Rw)) (_m 100001 OB)) (_m 24526 SQ)) (_m 5512 QX)) (_m 1378 Xw)) (_k 0))
private abbrev AVN:FQ.R:=(_l (_k 0) (_s OX Os))
private abbrev AYK:FQ.R:=(_l (_k 0) (_a (_a (_s (_s (_m 3 Xr) ADV) (_m 2 Os)) UC) OX))
private abbrev AZI:FQ.R:=(_l (_k 0) (_s (_a (_s OK OX) UC) (_m 9 Xr)))
private abbrev AWM:FQ.R:=(_l (_k 0) (_s (_a OX Qh) Xr))
private abbrev Adn:FQ.R:=(_l (_k 0) (_s ADV (_k 1)))
private abbrev AcO:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 727 OK)) (_m 4642 OX)) (_m (-5362) OB)) (_m (-3264) Os)) (_m 6856 Qh)) (_m (-6488) QN)) (_m 2177 Rw)) (_m 10001 OB)) (_m 1633 SQ)) (_m 364 QX)) (_k 0))
private abbrev AX4:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 OK)) (_m 5002 OX)) (_m (-4999) OB)) (_m (-3079) Os)) (_m 4517 Qh)) (_m (-6088) QN)) (_m 2054 Rw)) (_m 10001 OB)) (_m 1541 SQ)) (_m 377 QX)) (_m 94 Xw)) (_k 0))
private abbrev Aae:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 OK)) (_m 5002 OX)) (_m (-4999) OB)) (_m (-3079) Os)) (_m 4509 Qh)) (_m (-6095) QN)) (_m 2054 Rw)) (_m 10001 OB)) (_m 1541 SQ)) (_m 377 QX)) (_m 94 Xw)) (_k 0))
private abbrev Af0:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 2088 OK)) (_m 498961 OX)) (_m (-501043) OB)) (_m (-308566) Os)) (_m 455142 Qh)) (_m (-610751) QN)) (_m 205711 Rw)) (_m 1000001 OB)) (_m 154284 SQ)) (_m 37515 QX)) (_m 9118 Xw)) (_k 0))
private abbrev AeB:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 OK)) (_m 8158 OX)) (_m (-8155) OB)) (_m (-4904) Os)) (_m 10002 Qh)) (_m (-9900) QN)) (_m 3270 Rw)) (_m 10001 OB)) (_m 2453 SQ)) (_m 552 QX)) (_m 138 Xw)) (_k 0))
private abbrev AYo:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 OK)) (_m 500005 OX)) (_m (-499999) OB)) (_m (-300501) Os)) (_m 456491 Qh)) (_m (-608794) QN)) (_m 200335 Rw)) (_m 1000001 OB)) (_m 150252 SQ)) (_m 33576 QX)) (_m 8394 Xw)) (_k 0))
private abbrev Af2:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 292 OK)) (_m 49860 OX)) (_m (-50144) OB)) (_m (-30877) Os)) (_m 45770 Qh)) (_m (-61055) QN)) (_m 20585 Rw)) (_m 100001 OB)) (_m 15440 SQ)) (_m 3751 QX)) (_m 901 Xw)) (_k 0))
private abbrev AX5:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 727 OK)) (_m 4642 OX)) (_m (-5362) OB)) (_m (-3264) Os)) (_m 6856 Qh)) (_m (-6488) QN)) (_m 2177 Rw)) (_m 10001 (_k 0))) (_m 1633 SQ)) (_m 364 QX)) (_k 0))
private abbrev Amu:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 OK)) (_m 8215 OX)) (_m (-8212) OB)) (_m (-4949) Os)) (_m 7502 Qh)) (_m (-9999) QN)) (_m 3300 Rw)) (_m 10001 OB)) (_m 2476 SQ)) (_m 563 QX)) (_m 141 Xw)) (_k 0))
private abbrev Ar1:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 OK)) (_m 5002 OX)) (_m (-4999) OB)) (_m (-3073) Os)) (_m 4754 Qh)) (_m (-9999) QN)) (_m 2049 Rw)) (_m 4753 (_k 0))) (_m 1538 SQ)) (_m 415 QX)) (_m 105 Xw)) (_k 0))
private abbrev Ap0:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 OK)) (_m 891846 OX)) (_m (-891843) OB)) (_m (-525550) Os)) (_m 833787 Qh)) (_m (-999999) QN)) (_m 350367 Rw)) (_m 1 (_k 0))) (_m 262776 SQ)) (_m 70961 QX)) (_m 17740 Xw)) (_k 0))
private abbrev Asu:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 2088 OK)) (_m 498961 OX)) (_m (-501043) OB)) (_m (-308566) Os)) (_m 455142 Qh)) (_m (-610751) QN)) (_m 205711 Rw)) (_m 1000001 (_k 0))) (_m 154284 SQ)) (_m 37515 QX)) (_m 9118 Xw)) (_k 0))
private abbrev AtS:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 18 OK)) (_m 8000 OX)) (_m (-8010) OB)) (_m (-4853) Os)) (_m 7283 Qh)) (_m (-9765) QN)) (_m 3236 Rw)) (_m 10001 (_k 0))) (_m 2428 SQ)) (_m 592 QX)) (_m 146 Xw)) (_k 0))
private abbrev AmQ:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 18 OK)) (_m 8000 OX)) (_m (-8010) OB)) (_m (-4853) Os)) (_m 7283 Qh)) (_m (-9765) QN)) (_m 3236 Rw)) (_m 10001 OB)) (_m 2428 SQ)) (_m 592 QX)) (_m 146 Xw)) (_k 0))
private abbrev AVa:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 661 OK)) (_m 4342 OX)) (_m (-4999) OB)) (_m (-2971) Os)) (_m 6551 Qh)) (_m (-9999) QN)) (_m 1981 Rw)) (_m 10001 (_k 0))) (_m 1487 SQ)) (_m 331 QX)) (_k 0))
private abbrev Apz:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 657 OK)) (_m 4349 OX)) (_m (-4999) OB)) (_m (-2919) Os)) (_m 658 Qh)) (_m (-9999) QN)) (_m 1947 Rw)) (_m 1 (_k 0))) (_m 1461 SQ)) (_m 329 QX)) (_k 0))
private abbrev Ast:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 292 OK)) (_m 49860 OX)) (_m (-50144) OB)) (_m (-30877) Os)) (_m 45770 Qh)) (_m (-61055) QN)) (_m 20585 Rw)) (_m 100001 (_k 0))) (_m 15440 SQ)) (_m 3751 QX)) (_m 901 Xw)) (_k 0))
private abbrev Afa:FQ.R:=(_t OB (_k 1))
private abbrev Aqx:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 OK)) (_m 5002 OX)) (_m (-4999) OB)) (_m (-3079) Os)) (_m 4517 Qh)) (_m (-6088) QN)) (_m 2054 Rw)) (_m 10001 (_k 0))) (_m 1541 SQ)) (_m 377 QX)) (_m 94 Xw)) (_k 0))
private abbrev Aqf:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 OK)) (_m 5002 OX)) (_m (-4999) OB)) (_m (-3079) Os)) (_m 4509 Qh)) (_m (-6095) QN)) (_m 2054 Rw)) (_m 10001 (_k 0))) (_m 1541 SQ)) (_m 377 QX)) (_m 94 Xw)) (_k 0))
private abbrev AYI:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1320 OK)) (_m 8686 OX)) (_m (-9999) OB)) (_m (-5906) Os)) (_m 1321 Qh)) (_m (-9999) QN)) (_m 3938 Rw)) (_m 1 (_k 0))) (_m 2954 SQ)) (_m 661 QX)) (_k 0))
private abbrev Ajq:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 OK)) (_m 82135 OX)) (_m (-82129) OB)) (_m (-49497) Os)) (_m 75032 Qh)) (_m (-99999) QN)) (_m 32999 Rw)) (_m 100001 OB)) (_m 24750 SQ)) (_m 5756 QX)) (_m 1439 Xw)) (_k 0))
private abbrev Abm:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 OK)) (_m 8218 OX)) (_m (-8212) OB)) (_m (-4949) Os)) (_m 7502 Qh)) (_m (-9999) QN)) (_m 3300 Rw)) (_m 10001 OB)) (_m 2476 SQ)) (_m 563 QX)) (_m 141 Xw)) (_k 0))
private abbrev AlV:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 OK)) (_m 891846 OX)) (_m (-891843) OB)) (_m (-525550) Os)) (_m 833787 Qh)) (_m (-999999) QN)) (_m 350367 Rw)) (_m 1 OB)) (_m 262776 SQ)) (_m 70961 QX)) (_m 17740 Xw)) (_k 0))
private abbrev Abn:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 OK)) (_m 8229 OX)) (_m (-8226) OB)) (_m (-4957) Os)) (_m 8959 Qh)) (_m (-9999) QN)) (_m 3305 Rw)) (_m 10001 (_k 0))) (_m 2480 SQ)) (_m 577 QX)) (_m 144 Xw)) (_k 0))
private abbrev AUj:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 OK)) (_m 8229 OX)) (_m (-8226) OB)) (_m (-4957) Os)) (_m 8959 Qh)) (_m (-9999) QN)) (_m 3305 Rw)) (_m 10001 OB)) (_m 2480 SQ)) (_m 577 QX)) (_m 144 Xw)) (_k 0))
private abbrev AWL:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 OK)) (_m 821298 OX)) (_m (-821295) OB)) (_m (-492226) Os)) (_m 749856 Qh)) (_m (-999999) QN)) (_m 328152 Rw)) (_m 1 (_k 0))) (_m 246115 SQ)) (_m 55305 QX)) (_m 13826 Xw)) (_k 0))
private abbrev AMM:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 OK)) (_m 821298 OX)) (_m (-821295) OB)) (_m (-492226) Os)) (_m 749856 Qh)) (_m (-999999) QN)) (_m 328152 Rw)) (_m 1 OB)) (_m 246115 SQ)) (_m 55305 QX)) (_m 13826 Xw)) (_k 0))
private abbrev AwN:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 OK)) (_m 821296 OX)) (_m (-821293) OB)) (_m (-492088) Os)) (_m 749795 Qh)) (_m (-999999) QN)) (_m 328144 Rw)) (_m 1 (_k 0))) (_m 246109 SQ)) (_m 54996 QX)) (_m 13749 Xw)) (_k 0))
private abbrev Axk:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 OK)) (_m 81565 OX)) (_m (-81559) OB)) (_m (-49048) Os)) (_m 100002 Qh)) (_m (-99013) QN)) (_m 32699 Rw)) (_m 100001 (_k 0))) (_m 24526 SQ)) (_m 5512 QX)) (_m 1378 Xw)) (_k 0))
private abbrev Ay4:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 OK)) (_m 500005 OX)) (_m (-499999) OB)) (_m (-300501) Os)) (_m 456491 Qh)) (_m (-608794) QN)) (_m 200335 Rw)) (_m 1000001 (_k 0))) (_m 150252 SQ)) (_m 33576 QX)) (_m 8394 Xw)) (_k 0))
private abbrev AmR:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 OK)) (_m 8218 OX)) (_m (-8212) OB)) (_m (-4949) Os)) (_m 7505 Qh)) (_m (-9999) QN)) (_m 3300 Rw)) (_m 10001 (_k 0))) (_m 2476 SQ)) (_m 576 QX)) (_m 144 Xw)) (_k 0))
private abbrev AXd:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 OK)) (_m 82135 OX)) (_m (-82129) OB)) (_m (-49497) Os)) (_m 75032 Qh)) (_m (-99999) QN)) (_m 32999 Rw)) (_m 100001 (_k 0))) (_m 24750 SQ)) (_m 5756 QX)) (_m 1439 Xw)) (_k 0))
private abbrev A08:FQ.R:=(_t lA (_k 23))
private abbrev AZH:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 OK)) (_m 8203 OX)) (_m (-8197) OB)) (_m (-4940) Os)) (_m 6397 Qh)) (_m (-9999) QN)) (_m 3294 Rw)) (_m 10001 OB)) (_m 2471 SQ)) (_m 578 QX)) (_m 144 Xw)) (_k 0))
private abbrev AuH:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 OK)) (_m 8218 OX)) (_m (-8212) OB)) (_m (-4949) Os)) (_m 7505 Qh)) (_m (-9999) QN)) (_m 3300 Rw)) (_m 10001 OB)) (_m 2476 SQ)) (_m 576 QX)) (_m 144 Xw)) (_k 0))
private abbrev AtR:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 OK)) (_m 8215 OX)) (_m (-8212) OB)) (_m (-4949) Os)) (_m 7502 Qh)) (_m (-9999) QN)) (_m 3300 Rw)) (_m 10001 (_k 0))) (_m 2476 SQ)) (_m 563 QX)) (_m 141 Xw)) (_k 0))
private abbrev Ay5:FQ.R:=(_t OK (_k 1))
private abbrev Aw9:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 OK)) (_m 8203 OX)) (_m (-8197) OB)) (_m (-4940) Os)) (_m 6397 Qh)) (_m (-9999) QN)) (_m 3294 Rw)) (_m 10001 (_k 0))) (_m 2471 SQ)) (_m 578 QX)) (_m 144 Xw)) (_k 0))
private abbrev BGL:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 OK)) (_m 8218 OX)) (_m (-8212) OB)) (_m (-4949) Os)) (_m 7502 Qh)) (_m (-9999) QN)) (_m 3300 Rw)) (_m 10001 (_k 0))) (_m 2476 SQ)) (_m 563 QX)) (_m 141 Xw)) (_k 0))
private abbrev BKB:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 OK)) (_m 8223 OX)) (_m (-8220) OB)) (_m (-4932) Os)) (_m 8339 Qh)) (_m (-9999) QN)) (_m 3288 Rw)) (_m 10001 OB)) (_m 2468 SQ)) (_m 552 QX)) (_m 138 Xw)) (_k 0))
private abbrev BLO:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 OK)) (_m 8158 OX)) (_m (-8155) OB)) (_m (-4904) Os)) (_m 10002 Qh)) (_m (-9900) QN)) (_m 3270 Rw)) (_m 10001 (_k 0))) (_m 2453 SQ)) (_m 552 QX)) (_m 138 Xw)) (_k 0))
private abbrev BMX:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 OK)) (_m 8223 OX)) (_m (-8220) OB)) (_m (-4932) Os)) (_m 8339 Qh)) (_m (-9999) QN)) (_m 3288 Rw)) (_m 10001 (_k 0))) (_m 2468 SQ)) (_m 552 QX)) (_m 138 Xw)) (_k 0))
private abbrev BPV:FQ.R:=(_l (_k 11) lA)
private abbrev BPW:FQ.R:=(_l (_k 22) lA)
private abbrev BPX:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 661 OK)) (_m 4342 OX)) (_m (-4999) OB)) (_m (-2971) Os)) (_m 6551 Qh)) (_m (-9999) QN)) (_m 1981 Rw)) (_m 10001 OB)) (_m 1487 SQ)) (_m 331 QX)) (_k 0))
private abbrev BPY:FQ.R:=(_l (_k 1) OK)
private abbrev BSX:FQ.R:=(_t Qh (_k 1))
private abbrev BT2:FQ.R:=(_l (_k 23) lA)
private abbrev BCz:FQ.R:=(_t lA (_k 180))
private abbrev BMY:FQ.R:=(_t lA (_k 12))
private abbrev BD6:FQ.R:=(_l (_k 45) lA)
private abbrev BLP:FQ.R:=(_l (_k 179) lA)
private abbrev BHM:FQ.R:=(_l (_k 12) lA)
private abbrev Aaf:FQ.R:=(_t QN (_k 1))
private abbrev BAE:FQ.R:=(_t lA (_k 45))
private abbrev BSY:FQ.R:=(_l (_k 89) lA)
private abbrev BZI:FQ.R:=(_t lA (_k 359))
private abbrev BNp:FQ.R:=(_l (_k 0) OK)
private abbrev BXf:FQ.R:=(_l (_k 0) (_s (_s (_a (_m 2 Os) ADV) OX) UC))
private abbrev Bdg:FQ.R:=(_l (_k 0) (_s (_k 1) ADV))
private abbrev BgA:FQ.R:=(_t lA (_k 90))
private abbrev BMZ:FQ.R:=(_l (_k 358) lA)
private abbrev Bh7:FQ.R:=(_l (_k 3) OK)
private abbrev BkY:FQ.R:=(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_m 82344 OX) (_m (-82344) OB)) (_m (-48957) Os)) (_m 97943 Qh)) (_m (-100000) QN)) (_m 32638 Rw)) (_m 24479 SQ)) (_m 5692 QX)) (_m 1423 Xw)))
private def PV:Int:=9999
private def Qx:Int:=4999
private def VN:Int:=9998
private def X8:Int:=15007
private def ZD:Int:=5692
private def ZX:Int:=3300
private def jH:Int:=1129
private def jZ:Int:=2476
private def vV:Int:=4949
private def _wj:Int:=9900
private def _wk:Int:=1947
private def _wl:Int:=1461
private def _wm:Int:=999999
private def _wn:Int:=1729
private def _wo:Int:=2054
private def _wp:Int:=1541
private def _wq:Int:=8212
private def _wr:Int:=1507
private def _ws:Int:=3079
private def _wt:Int:=1153
private def _wu:Int:=2045
private def _wv:Int:=2008
private def _ww:Int:=82344
private def _wx:Int:=32638
private def _wy:Int:=24479
private def _wz:Int:=29993
private def _wA:Int:=37515
private def _wB:Int:=205711
private def _wC:Int:=154284
private def _wD:Int:=2296496
private def _wE:Int:=2999993
private def _wF:Int:=15006
private def _wG:Int:=41247
private def _wH:Int:=164988
private def _wI:Int:=738327
private def _wJ:Int:=100000
private def _wK:Int:=984432
private def _wL:Int:=308566
private def _wM:Int:=54996
private def _wN:Int:=17740
private def _wO:Int:=70961
private def _wP:Int:=350367
private def _wQ:Int:=262776
private def _wR:Int:=501043
private def _wS:Int:=13749
private def _wT:Int:=328144
private def _wU:Int:=246109
private def _wV:Int:=14146
private def _wW:Int:=525550
private def _wX:Int:=328152
private def _wY:Int:=246115
private def _wZ:Int:=300501
private def _w0:Int:=149872
private def _w1:Int:=891843
private def _w2:Int:=212883
private def _w3:Int:=788328
private def _w4:Int:=492226
private def _w5:Int:=165913
private def _w6:Int:=821295
private def _w7:Int:=109993
private def _w8:Int:=492088
private def _w9:Int:=164989
private def BKC:Int:=1500016
private def BLQ:Int:=1051101
private def BLR:Int:=2249385
private abbrev _L0:List FQ.C:=[⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 OK) (_m 5002 OX)) (_m (-4999) OB)) (_m (-3073) Os)) (_m 4754 Qh)) (_m (-9999) QN)) (_m 2049 Rw)) (_m 4753 (_k 0))) (_m 1538 SQ)) (_m 415 QX)) (_m 105 Xw)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 OK) (_m 5002 OX)) (_m (-4999) OB)) (_m (-3073) Os)) (_m 4754 Qh)) (_m (-9999) QN)) (_m 2049 Rw)) (_m 4753 (_k 0))) (_m 1538 SQ)) (_m 415 QX)) (_m 105 Xw)))],[1,1]⟩,⟨[(_t lA (_k 0)),_rU,Nw,vJ],[2,1,1,1]⟩,⟨[Ar1,Yo,PG,KS,Oi,_rP,Nf,_rL,WE,Nw,_rQ,NH,Me],[1,-5002,105,415,3073,6952,2199,5002,2049,Qx,1103,1950,1538]⟩,⟨[Ar1,Qi,Yo,Yy,ME,KS,Rj,Oi,XA,RY,Z8,WE,Nw,Me],[1,105,-841,9164,238,415,4582,3073,1261,PV,841,2049,417,1538]⟩,⟨[(_t lA (_k 1)),_rU,XV,Nw],[2,1,1,1]⟩,⟨[Ar1,Qi,Yo,_rO,ME,KS,Rj,Oi,XV,tS,Nf,Z8,WE,Me],[1,105,-841,VN,11498,415,Qx,3073,844,1261,PV,841,2049,1538]⟩,⟨[Ar1,Yy,PG,ME,KS,Rj,Oi,XA,_rP,RY,WE,NH,Me],[2,19996,210,9499,830,VN,6146,6,7,19994,4098,1,3076]⟩,⟨[Ar1,_rO,PG,ME,KS,Rj,Oi,_rP,Nf,_rZ,WE,NH,Me],[1,VN,105,14739,415,Qx,3073,5,9991,3,2049,2,1538]⟩,⟨[Ar1,Yo,PG,KS,Ol,Oi,_rP,Nf,_rL,Nw,_rQ,NH,Me],[1,-2953,105,415,2049,3073,6952,2199,5002,Qx,1103,1950,1538]⟩,⟨[Ar1,Qi,Yo,Yy,ME,KS,Rj,Oi,XA,RY,WE,Z8,Nw,Me],[1,105,-841,9164,238,415,4582,3073,1261,PV,2049,841,417,1538]⟩,⟨[Ar1,Qi,Yo,_rO,ME,KS,Rj,Oi,XV,tS,Nf,WE,Z8,Me],[1,105,-841,VN,11498,415,Qx,3073,844,1261,PV,2049,841,1538]⟩,⟨[Yo,_rL,Z8],[-2,1,1]⟩,⟨[Ar1,Qi,Yo,ME,KS,Ol,Oi,XA,RY,XV,_rG,Nw,Me],[1,105,-474,238,415,2049,3073,1261,PV,4582,841,Qx,1538]⟩,⟨[Ar1,Qi,Yo,Yy,ME,KS,Ol,Rj,Oi,XA,RY,_rX,_rG,Me],[1,105,-474,VN,238,415,2049,Qx,3073,1261,PV,417,841,1538]⟩,⟨[Ar1,Qi,Yo,KS,Ol,Oi,XA,RY,_rY,Nf,_rG,Nw,Me],[1,105,-474,415,2049,3073,5843,5655,4582,4344,841,Qx,1538]⟩,⟨[Ar1,Qi,Yo,Yy,ME,KS,Ol,Rj,Oi,XA,RY,tS,_rG,Me],[1,105,-474,VN,655,415,2049,Qx,3073,844,PV,417,841,1538]⟩,⟨[Ar1,Qi,Yo,_rO,ME,KS,Ol,Rj,Oi,XV,tS,Nf,_rG,Me],[1,105,-474,VN,11498,415,2049,Qx,3073,844,1261,PV,841,1538]⟩,⟨[Ar1,Qi,Yo,ME,Ol,Oi,XA,RY,XV,qW,Z8,Nw,Me],[1,105,-452,238,2049,3073,1261,PV,4582,415,841,Qx,1538]⟩,⟨[Ar1,Qi,Yo,_rO,ME,Ol,Rj,Oi,XV,tS,Nf,qW,Z8,Me],[1,105,-452,VN,11498,2049,Qx,3073,844,1261,PV,415,841,1538]⟩,⟨[Ar1,Qi,Yo,Yy,ME,Ol,Rj,Oi,XA,RY,_rX,qW,Z8,Me],[1,105,-452,VN,238,2049,Qx,3073,1261,PV,417,415,841,1538]⟩,⟨[XV,_rX],[1,1]⟩,⟨[Ar1,Yo,PG,Ol,Oi,XA,RY,_rY,Nf,qW,Z8,Nw,Me],[1,388,105,2049,3073,5003,9750,5002,249,415,1,Qx,1538]⟩,⟨[tS,_rY],[1,1]⟩,⟨[Ar1,Qi,Yo,Yy,ME,Ol,Rj,Oi,XA,RY,tS,qW,Z8,Me],[1,105,-452,VN,655,2049,Qx,3073,844,PV,417,415,841,1538]⟩,⟨[Ar1,Yo,PG,ME,KS,Oi,_rV,Nf,_rL,WE,Nw,NH,Me],[3,-15006,315,44252,1245,9219,X8,_wz,_wF,6147,14997,1,4614]⟩,⟨[Ar1,Yy,PG,ME,KS,Rj,Oi,_rV,RY,WE,vJ,NH,Me],[3,29994,315,14259,1245,14997,9219,1,_wz,6147,9,1,4614]⟩,⟨[Ar1,_rO,PG,ME,KS,Rj,Oi,XV,tS,Nf,UF,WE,Me],[1,VN,105,14753,415,Qx,3073,4,1,PV,1,2049,1538]⟩,⟨[Ar1,Yo,PG,ME,KS,Ol,Oi,_rV,Nf,_rL,Nw,NH,Me],[3,-8859,315,44252,1245,6147,9219,X8,_wz,_wF,14997,1,4614]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 OK) (_m 5002 OX)) (_m (-4999) OB)) (_m (-3073) Os)) (_m 4754 Qh)) (_m (-9999) QN)) (_m 2049 Rw)) (_m 4753 OB)) (_m 1538 SQ)) (_m 415 QX)) (_m 105 Xw)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 OK) (_m 5002 OX)) (_m (-4999) OB)) (_m (-3073) Os)) (_m 4754 Qh)) (_m (-9999) QN)) (_m 2049 Rw)) (_m 4753 OB)) (_m 1538 SQ)) (_m 415 QX)) (_m 105 Xw)))],[1,1]⟩,⟨[_r7,Yo,PG,ME,KS,Ol,lE,Nf,AVN,Nw,_rQ,Me],[1,-5667,105,14752,415,2049,1929,PV,5002,246,1,1538]⟩,⟨[_r7,Yo,Yy,PG,ME,KS,Rj,Ss,_rJ,UF,ZL,RY,vJ,NH],[3,-48,1476,315,8112,1245,738,4614,1542,1,6147,_wz,8122,1]⟩,⟨[_r7,Yo,_rO,PG,ME,KS,Rj,TJ,Ss,_rJ,Nf,UF,_r3,NH],[3,-48,30014,315,29983,1245,X8,14269,4614,1542,15724,1,6147,1]⟩]
private theorem _H0:FQ.AXm 0 _L0=true:=by decide+kernel
private theorem VU (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx _L0 i).rs:=FQ.AYZ e 0 _L0 _H0 i
private abbrev _L1:List FQ.C:=[⟨[_r7,Yo,PG,ME,KS,Ss,_rJ,Nf,UF,ZL,AWM,Nw,NH],[3,-8908,315,29245,1245,4614,1542,_wz,1,6147,8860,738,1]⟩,⟨[Yo,_rK,lM],[-4,1,1]⟩,⟨[_r7,Yo,PG,ME,KS,TJ,_rT,UF,ZL,lM,Nw,vJ,NH],[3,-12336,315,8112,1245,_wz,4614,1,6147,1542,30731,8860,1]⟩,⟨[Yo,lM,_rK],[-4,1,1]⟩,⟨[_r7,Yo,PG,ME,KS,lM,_rT,UF,ZL,RY,Nw,vJ,NH],[3,-12336,315,8112,1245,1542,4614,1,6147,_wz,738,8860,1]⟩,⟨[_r7,Yo,Yy,PG,ME,KS,Rj,_rK,Ss,UF,RY,_rW,vJ,NH],[3,-6,1476,315,14259,1245,738,4605,4614,1,_wz,6147,14269,1]⟩,⟨[_r7,Yo,PG,ME,KS,lM,_rT,Nf,UF,ZL,XV,Nw,NH],[3,-12336,315,38105,1245,1542,4614,_wz,1,6147,8860,738,1]⟩,⟨[_r7,Yo,_rO,PG,ME,KS,Rj,TJ,_rK,Ss,Nf,UF,_rW,NH],[3,-6,30014,315,29983,1245,X8,14269,4605,4614,15724,1,6147,1]⟩,⟨[_r7,Yo,PG,ME,KS,lE,TJ,_rZ,ZL,AYK,Nw,NH,WM,Me],[1,-4764,105,932,415,2520,7635,1181,2049,1772,7881,591,1772,1538]⟩,⟨[_r7,Yo,PG,KS,lE,TJ,Nf,UF,ZL,AT5,Nw,NH,Me],[3,-5432,315,1245,14648,29245,748,1,6147,8860,29983,1,4614]⟩,⟨[_r7,Qi,Yo,ME,KS,Ol,Ss,lM,Nf,Tt,_rM,Nw,NH,WM],[6,630,-37210,1312,2490,12294,9228,10802,9890,10006,10003,1476,2523,10006]⟩,⟨[_r7,Yo,PG,ME,KS,lE,WE,Nf,Tt,_rM,Nw,NH,WM,Me],[6,-6296,630,38482,2490,1574,12294,19970,10006,10003,1476,3,10006,9228]⟩,⟨[Yo,BMY,Afa,BSX,_r1,_rU,lE,_rE,Tt,NH,WM],[-14,10,5,3,4,5,6,2,3,1,3]⟩,⟨[_r7,Yo,BMY,Afa,PG,KS,Ol,_rU,Ss,_rE,Nf,lM,Tt,NH,WM],[7,-417170,77474,40459,735,2905,14343,38737,10766,29499,10981,77759,44252,14753,44252]⟩,⟨[_r7,Yo,Afa,_r8,PG,KS,lE,TJ,WE,Tt,_rM,NH,WM,Me],[6,-6296,21446,18512,630,2490,1574,19970,12294,10006,10003,3,10006,9228]⟩,⟨[_r7,Yo,Afa,_r8,PG,KS,Ol,lE,Nf,ATd,Tt,NH,WM,Me],[5,-38348,1230,38737,525,2075,10245,14649,29979,10003,X8,5004,X8,7690]⟩,⟨[Yo,Afa,(_t lA (_k 11)),_r1,_rU,lE,_rE,Nf,Tt,NH,WM],[-14,5,10,7,5,6,2,3,3,1,3]⟩,⟨[_r7,Yo,BMY,Afa,PG,KS,Ol,_rU,lM,Ss,_rE,Nf,Tt,NH,WM],[7,-417170,77474,40459,735,2905,14343,38737,77759,10766,29499,10981,44252,14753,44252]⟩,⟨[_r7,Yo,Afa,_r8,BPV,PG,KS,Ol,Rj,TJ,_rK,Ss,AT6,NH],[3,43018,15724,14259,30014,315,1245,6147,X8,_wz,4605,4614,1,1]⟩,⟨[Yo,(_t lA (_k 11)),_r1,_rU,lE,_rE,Nf,Tt,Nw,NH,WM],[-14,10,7,5,6,2,3,3,5,1,3]⟩,⟨[_r7,Yo,BMY,PG,KS,Ol,_rU,Ss,_rE,Nf,lM,Tt,Nw,NH,WM],[7,-417170,77474,735,2905,14343,38737,10766,29499,10981,77759,44252,40459,14753,44252]⟩,⟨[_r7,BPV,PG,ME,KS,Rj,TJ,Nf,WE,Tt,_rM,NH,WM,Me],[2,1574,210,13844,830,787,295,7411,4098,3073,3072,1,3073,3076]⟩,⟨[_r7,Qi,Yo,ME,KS,Ol,lE,Nf,ATd,Tt,Nw,NH,WM,Me],[5,525,-38348,7762,2075,10245,14649,21579,10003,X8,1230,7104,X8,7690]⟩,⟨[_r7,Yo,BMY,PG,KS,Ol,_rU,lM,Ss,_rE,Nf,Tt,Nw,NH,WM],[7,-417170,77474,735,2905,14343,38737,77759,10766,29499,10981,44252,40459,14753,44252]⟩,⟨[_r7,Yo,QH,BPV,PG,ME,KS,Ol,Rj,_rK,Ss,AT6,RY,NH],[3,43018,14269,30014,315,14259,1245,6147,X8,4605,4614,1,_wz,1]⟩,⟨[_r7,Yo,BMY,BSX,PG,KS,Ol,_rU,lE,_rE,Tt,Adn,Nw,NH,Me],[4,-82610,59958,10981,420,1660,8196,29979,47694,19994,_wz,_wz,30963,PV,6152]⟩,⟨[_r7,Yo,QH,BPV,_r8,PG,KS,Ol,Rj,Ss,_rE,Nf,Tt,Adn,NH],[6,64546,20863,44678,77759,630,2490,12294,22339,9228,3068,53846,4605,4605,1537]⟩,⟨[_r7,Qi,Yo,ME,KS,Ol,Ss,_rE,Nf,lM,Tt,Nw,NH,WM],[5,525,-87692,7762,2075,10245,7690,10003,21579,22339,X8,1230,7104,X8]⟩,⟨[_r7,Yo,BHM,PG,ME,KS,Rj,TJ,Ss,_rE,Nf,WE,Tt,NH,WM],[6,52252,44678,630,56896,2490,22339,20863,9228,3068,32983,12294,4605,1537,4605]⟩,⟨[_r7,Yo,BHM,PG,ME,KS,Ol,Rj,TJ,Ss,_rE,Tt,RY,NH,WM],[6,64546,44678,630,23913,2490,12294,22339,20863,9228,3068,4605,32983,1537,4605]⟩,⟨[_r7,Qi,Yo,ME,KS,Ol,lM,Ss,_rE,Nf,Tt,Adn,Nw,NH],[5,525,-87692,7762,2075,10245,22339,7690,10003,21579,X8,X8,1230,7104]⟩,⟨[_r7,Qi,Yo,BHM,ME,KS,Ol,Rj,TJ,_rK,Ss,Nf,AT6,BXf,Bdg],[1,105,20224,14208,4640,415,2049,7104,6858,4057,1538,3141,841,1261,1261]⟩]
private theorem _H1:FQ.AXm 0 _L1=true:=by decide+kernel
private theorem _c1 (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx _L1 i).rs:=FQ.AYZ e 0 _L1 _H1 i
private abbrev _L2:List FQ.C:=[⟨[_r7,Qi,Yo,KS,Ol,Ss,AZI,Nf,Tt,_rM,_rS,Nw,WM,Me],[5,525,-10420,2075,10245,4295,4205,4687,5877,11327,171,888,5877,3395]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 OK) (_m 891846 OX)) (_m (-891843) OB)) (_m (-525550) Os)) (_m 833787 Qh)) (_m (-999999) QN)) (_m 350367 Rw)) (_m 1 (_k 0))) (_m 262776 SQ)) (_m 70961 QX)) (_m 17740 Xw)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 OK) (_m 891846 OX)) (_m (-891843) OB)) (_m (-525550) Os)) (_m 833787 Qh)) (_m (-999999) QN)) (_m 350367 Rw)) (_m 1 (_k 0))) (_m 262776 SQ)) (_m 70961 QX)) (_m 17740 Xw)))],[1,1]⟩,⟨[Ap0,Yo,PG,KS,Oi,_rP,Nf,_rL,WE,Nw,_rQ,NH,Me],[5,-4459230,88700,354805,2627750,5401169,1232239,4459230,1751835,4459215,2575357,941939,1313880]⟩,⟨[Ap0,Qi,Yo,Yy,ME,KS,Rj,Oi,XA,RY,Z8,WE,Nw,Me],[1,_wN,-141921,1641772,70966,_wO,820886,_wW,212881,_wm,141921,_wP,70957,_wQ]⟩,⟨[Ap0,Qi,Yo,ME,KS,Oi,XV,tS,Nf,Z8,WE,Nw,Me],[1,_wN,-141921,1283846,_wO,_wW,1033767,212881,_wm,141921,_wP,_w1,_wQ]⟩,⟨[Ap0,Yy,PG,ME,KS,Rj,Oi,_rP,RY,WE,vJ,NH,Me],[2,3567372,35480,1667571,141922,1783686,1051100,1,1999994,700734,6,1,525552]⟩,⟨[Ap0,_rO,PG,ME,KS,Rj,Oi,_rP,Nf,_rZ,WE,NH,Me],[1,1783686,_wN,1833772,_wO,_w1,_wW,5,999991,3,_wP,2,_wQ]⟩,⟨[Ap0,Yo,PG,KS,Ol,Oi,_rP,Nf,_rL,Nw,_rQ,NH,Me],[5,-2707395,88700,354805,1751835,2627750,5401169,1232239,4459230,4459215,2575357,941939,1313880]⟩,⟨[Ap0,Qi,Yo,Yy,ME,KS,Rj,Oi,XA,RY,WE,Z8,Nw,Me],[1,_wN,-141921,1641772,70966,_wO,820886,_wW,212881,_wm,_wP,141921,70957,_wQ]⟩,⟨[Ap0,Qi,Yo,ME,KS,Oi,XV,tS,Nf,WE,Z8,Nw,Me],[1,_wN,-141921,1283846,_wO,_wW,1033767,212881,_wm,_wP,141921,_w1,_wQ]⟩,⟨[Ap0,Qi,Yo,ME,KS,Ol,Oi,XA,RY,XV,_rG,Nw,Me],[1,_wN,-75396,70966,_wO,_wP,_wW,212881,_wm,820886,141921,_w1,_wQ]⟩,⟨[Ap0,Qi,Yo,Yy,ME,KS,Ol,Rj,Oi,XA,RY,_rX,_rG,Me],[1,_wN,-75396,1783686,70966,_wO,_wP,_w1,_wW,212881,_wm,70957,141921,_wQ]⟩,⟨[Ap0,Qi,Yo,KS,Ol,Oi,XA,RY,_rY,Nf,_rG,Nw,Me],[1,_wN,-75396,_wO,_wP,_wW,1033767,250079,820886,749920,141921,_w1,_wQ]⟩,⟨[Ap0,Qi,Yo,Yy,ME,KS,Ol,Rj,Oi,XA,RY,tS,_rG,Me],[1,_wN,-75396,1783686,141923,_wO,_wP,_w1,_wW,141924,_wm,70957,141921,_wQ]⟩,⟨[Ap0,Qi,Yo,ME,KS,Ol,Oi,XV,tS,Nf,_rG,Nw,Me],[1,_wN,-75396,1283846,_wO,_wP,_wW,1033767,212881,_wm,141921,_w1,_wQ]⟩,⟨[Ap0,Qi,Yo,ME,Ol,Oi,XA,RY,XV,qW,Z8,Nw,Me],[1,_wN,-75398,70966,_wP,_wW,212881,_wm,820886,_wO,141921,_w1,_wQ]⟩,⟨[Ap0,Qi,Yo,ME,Ol,Oi,XV,tS,Nf,qW,Z8,Nw,Me],[1,_wN,-75398,1283846,_wP,_wW,1033767,212881,_wm,_wO,141921,_w1,_wQ]⟩,⟨[Ap0,Qi,Yo,Yy,ME,Ol,Rj,Oi,XA,RY,_rX,qW,Z8,Me],[1,_wN,-75398,1783686,70966,_wP,_w1,_wW,212881,_wm,70957,_wO,141921,_wQ]⟩,⟨[Ap0,Yo,PG,Ol,Oi,XA,RY,_rY,Nf,qW,Z8,Nw,Me],[1,66522,_wN,_wP,_wW,891847,941939,891846,58060,_wO,1,_w1,_wQ]⟩,⟨[Ap0,Qi,Yo,Yy,ME,Ol,Rj,Oi,XA,RY,tS,qW,Z8,Me],[1,_wN,-75398,1783686,141923,_wP,_w1,_wW,141924,_wm,70957,_wO,141921,_wQ]⟩,⟨[Ap0,Yo,PG,ME,KS,Oi,_rV,Nf,_rL,WE,Nw,NH,Me],[3,-2675538,53220,5501351,_w2,1576650,2675539,_wE,2675538,BLQ,2675529,1,_w3]⟩,⟨[Ap0,Yy,PG,ME,KS,Rj,Oi,_rV,RY,WE,vJ,NH,Me],[3,5351058,53220,2501358,_w2,2675529,1576650,1,_wE,BLQ,9,1,_w3]⟩,⟨[Ap0,_rO,PG,ME,KS,Rj,Oi,XV,tS,Nf,UF,WE,Me],[1,1783686,_wN,1833786,_wO,_w1,_wW,4,1,_wm,1,_wP,_wQ]⟩,⟨[Ap0,Yo,PG,ME,KS,Ol,Oi,_rV,Nf,_rL,Nw,NH,Me],[3,-1624437,53220,5501351,_w2,BLQ,1576650,2675539,_wE,2675538,2675529,1,_w3]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 OK) (_m 891846 OX)) (_m (-891843) OB)) (_m (-525550) Os)) (_m 833787 Qh)) (_m (-999999) QN)) (_m 350367 Rw)) (_m 1 OB)) (_m 262776 SQ)) (_m 70961 QX)) (_m 17740 Xw)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 OK) (_m 891846 OX)) (_m (-891843) OB)) (_m (-525550) Os)) (_m 833787 Qh)) (_m (-999999) QN)) (_m 350367 Rw)) (_m 1 OB)) (_m 262776 SQ)) (_m 70961 QX)) (_m 17740 Xw)))],[1,1]⟩,⟨[AlV,Qi,Yo,ME,KS,Ol,lE,Nf,AVN,Nw,_rQ,NH,Me],[1,_wN,-1114817,787125,_wO,_wP,366296,716159,891846,891842,1,70960,_wQ]⟩,⟨[AlV,Yo,Yy,PG,ME,KS,Rj,Ss,_rJ,UF,ZL,_r3,RY,NH],[3,-36,5351052,53220,2501345,_w2,2675526,_w3,262779,1,13,1051088,_wE,1]⟩,⟨[AlV,Yo,_rO,PG,ME,KS,Rj,TJ,Ss,_rJ,Nf,UF,_r3,NH],[3,-36,5351078,53220,5501338,_w2,2675539,13,_w3,262779,2999980,1,BLQ,1]⟩,⟨[AlV,Yo,PG,ME,KS,Ss,_rJ,Nf,UF,ZL,AWM,Nw,NH],[3,-1624474,53220,2825812,_w2,_w3,262779,_wE,1,BLQ,1624438,2675526,1]⟩,⟨[AlV,Yo,PG,ME,KS,_rT,Nf,UF,ZL,lM,Nw,vJ,NH],[3,-2102232,53220,4450250,_w2,_w3,_wE,1,BLQ,262779,2675526,1624438,1]⟩,⟨[AlV,Yo,PG,KS,Ss,_rJ,Nf,UF,ZL,AWM,RY,Nw,NH],[3,-1624474,53220,_w2,_w3,262779,174181,1,BLQ,1624438,2825812,2675526,1]⟩,⟨[AlV,Yo,PG,ME,KS,lM,_rT,UF,ZL,RY,Nw,vJ,NH],[3,-2102232,53220,1450257,_w2,262779,_w3,1,BLQ,_wE,2675526,1624438,1]⟩]
private theorem _H2:FQ.AXm 0 _L2=true:=by decide+kernel
private theorem _c2 (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx _L2 i).rs:=FQ.AYZ e 0 _L2 _H2 i
private abbrev _L3:List FQ.C:=[⟨[AlV,Yo,Yy,PG,ME,KS,Rj,_rK,Ss,UF,RY,_rW,vJ,NH],[3,-6,5351052,53220,2501358,_w2,2675526,788322,_w3,1,_wE,BLQ,13,1]⟩,⟨[AlV,Yo,_rO,PG,ME,KS,Rj,TJ,Ss,_rJ,UF,_r3,Nw,NH],[3,-36,5351078,53220,2501358,_w2,2675539,_wE,_w3,262779,1,BLQ,2999980,1]⟩,⟨[AlV,Qi,Yo,ME,KS,lM,_rT,Nf,UF,ZL,XV,Nw,NH],[3,53220,-2102232,1310270,_w2,262779,_w3,2148473,1,BLQ,1624438,2675526,212881]⟩,⟨[AlV,Yo,_rO,PG,ME,KS,Rj,TJ,_rK,Ss,UF,_rW,Nw,NH],[3,-6,5351078,53220,2501358,_w2,2675539,_wE,788322,_w3,1,BLQ,2999980,1]⟩,⟨[AlV,Qi,Yo,PG,KS,lE,Nf,_rZ,ZL,AYK,Nw,NH,WM,Me],[295,3626728,-272493270,1606572,20933495,140004699,109182541,63894463,103358265,95841842,263093390,46454291,95841842,77518920]⟩,⟨[AlV,Yo,PG,KS,lE,TJ,Nf,UF,ZL,AT5,Nw,NH,Me],[3,-1146680,53220,_w2,2723327,2825812,174181,1,BLQ,1624438,5501338,1,_w3]⟩,⟨[AlV,Yo,PG,ME,KS,Ol,Ss,lM,Tt,_rM,_rS,Nw,NH,WM],[36,-45102756,638640,18179350,2554596,12613212,9459936,11944464,11836946,8999973,567391,30971530,18,11836946]⟩,⟨[AlV,Yo,PG,ME,KS,lE,WE,Tt,_rM,_rS,Nw,NH,WM,Me],[36,-9938112,638640,18179350,2554596,2484528,12613212,11836946,8999973,567391,30971530,18,11836946,9459936]⟩,⟨[AlV,Yo,PG,ME,KS,Ol,lM,Ss,_rE,Tt,RY,Nw,NH,WM],[5,-16371854,88700,1493391,354805,1751835,4037208,1313880,1783691,2675539,1432603,4459210,891848,2675539]⟩,⟨[AlV,Yo,BPV,PG,ME,KS,Ol,Rj,_rK,Ss,_rE,Tt,RY,NH,WM],[5,12262766,8918420,88700,4168917,354805,1751835,4459210,1313844,1313880,7,13,4999971,6,13]⟩,⟨[AlV,Yo,BMY,PG,ME,KS,Ol,_rU,lE,_rE,Tt,Adn,Nw,NH,Me],[4,-4189706,2865206,70960,335151,283844,1401468,1432603,3897786,1999994,_wE,_wE,4999971,_wm,1051104]⟩,⟨[AlV,Yo,BHM,PG,ME,KS,Ol,Rj,Ss,_rE,Nf,Tt,Adn,Nw,NH],[1,1839426,1345736,_wN,1527214,_wO,_wP,672868,_wQ,87591,824815,131387,131387,218974,43796]⟩,⟨[AlV,Qi,Yo,KS,Ol,Ss,AZI,Nf,Tt,_rM,_rS,Nw,WM,Me],[15,266100,-6691030,1064415,5255505,1803200,2128815,4357237,5421727,2660687,1190851,10995928,5421727,2138440]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 727 OK) (_m 4642 OX)) (_m (-5362) OB)) (_m (-3264) Os)) (_m 6856 Qh)) (_m (-6488) QN)) (_m 2177 Rw)) (_m 10001 (_k 0))) (_m 1633 SQ)) (_m 364 QX)) (_m 0 Xw)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 727 OK) (_m 4642 OX)) (_m (-5362) OB)) (_m (-3264) Os)) (_m 6856 Qh)) (_m (-6488) QN)) (_m 2177 Rw)) (_m 10001 (_k 0))) (_m 1633 SQ)) (_m 364 QX)))],[1,1]⟩,⟨[AX5,Wy,KS,Oi,_rP,Nf,_rL,WE,Nw,_rQ,NH,Me],[1,-4642,364,3264,6237,108,4642,2177,5362,2179,1595,1633]⟩,⟨[AX5,Wy,ME,KS,Oi,_rV,Nf,_rL,WE,Nw,NH,Me],[3,-13926,34943,1092,9792,14653,16556,13926,6531,16086,727,4899]⟩,⟨[AX5,Wy,Yy,ME,KS,Rj,Oi,XA,Nf,Z8,WE,Nw,Me],[1,-727,9284,12617,364,4642,3264,727,6488,727,2177,720,1633]⟩,⟨[AX5,ME,KS,Oi,RY,XV,UF,WE,Nw,NH,Me],[3,18387,1092,9792,16556,14653,727,6531,16086,727,4899]⟩,⟨[AX5,_rO,ME,KS,Rj,Oi,XV,tS,Nf,UF,WE,Me],[1,10724,13344,364,5362,3264,7,727,6488,727,2177,1633]⟩,⟨[AX5,Yy,ME,KS,Rj,Oi,RY,_rX,UF,WE,NH,Me],[3,32172,18387,1092,16086,9792,16556,1433,727,6531,727,4899]⟩,⟨[AX5,KS,Oi,XA,_rY,Nf,_rZ,WE,Nw,NH,Me],[1,364,3264,2179,6237,108,2463,2177,5362,1595,1633]⟩,⟨[AX5,Yy,ME,KS,Rj,Oi,RY,tS,UF,WE,NH,Me],[2,21448,13691,728,10724,6528,12948,1433,1440,4354,7,3266]⟩,⟨[AX5,_rO,ME,KS,Rj,Oi,tS,Nf,UF,WE,NH,Me],[2,21448,26639,728,10724,6528,1433,12948,1440,4354,7,3266]⟩,⟨[AX5,Wy,KS,Ol,Oi,_rP,Nf,_rL,Nw,_rQ,NH,Me],[1,-2465,364,2177,3264,6237,108,4642,5362,2179,1595,1633]⟩,⟨[AX5,Wy,ME,KS,Ol,Oi,_rV,Nf,_rL,Nw,NH,Me],[3,-7395,34943,1092,6531,9792,14653,16556,13926,16086,727,4899]⟩,⟨[AX5,Wy,ME,KS,Oi,XA,RY,WE,Z8,Nw,vJ,Me],[1,-727,6129,364,3264,727,6488,2177,727,5362,4642,1633]⟩,⟨[AX5,Wy,ME,KS,Oi,XV,tS,Nf,WE,Z8,Nw,Me],[1,-727,13344,364,3264,5369,727,6488,2177,727,5362,1633]⟩,⟨[Wy,_rL,Z8],[-2,1,1]⟩,⟨[AX5,Wy,ME,KS,Ol,Oi,XA,RY,XV,_rG,Nw,Me],[1,-4,6129,364,2177,3264,727,6488,4642,727,5362,1633]⟩,⟨[AX5,Wy,_rO,ME,KS,Ol,Rj,Oi,XV,tS,Nf,_rG,Me],[1,-4,10724,13344,364,2177,5362,3264,7,727,6488,727,1633]⟩,⟨[AX5,Wy,Yy,ME,KS,Ol,Rj,Oi,XA,RY,_rX,_rG,Me],[1,-4,10724,6129,364,2177,5362,3264,727,6488,720,727,1633]⟩,⟨[AX5,Wy,ME,KS,Ol,Oi,XA,RY,_rY,_rG,Nw,Me],[1,-4,1487,364,2177,3264,5369,6488,4642,727,5362,1633]⟩]
private theorem _H3:FQ.AXm 0 _L3=true:=by decide+kernel
private theorem _c3 (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx _L3 i).rs:=FQ.AYZ e 0 _L3 _H3 i
private abbrev _L4:List FQ.C:=[⟨[AX5,Wy,Yy,ME,KS,Ol,Rj,Oi,XA,RY,tS,_rG,Me],[1,-4,10724,6849,364,2177,5362,3264,7,6488,720,727,1633]⟩,⟨[AX5,Wy,ME,Ol,Oi,XA,RY,XV,qW,Z8,Nw,Me],[1,-6,6129,2177,3264,727,6488,4642,364,727,5362,1633]⟩,⟨[AX5,Wy,_rO,ME,Ol,Rj,Oi,XV,tS,Nf,qW,Z8,Me],[1,-6,10724,13344,2177,5362,3264,7,727,6488,364,727,1633]⟩,⟨[AX5,Wy,Yy,ME,Ol,Rj,Oi,XA,RY,_rX,qW,Z8,Me],[1,-6,10724,6129,2177,5362,3264,727,6488,720,364,727,1633]⟩,⟨[AX5,Wy,ME,Ol,Oi,XA,RY,_rY,qW,Z8,Nw,Me],[1,-6,1487,2177,3264,5369,6488,4642,364,727,5362,1633]⟩,⟨[AX5,Wy,Yy,ME,Ol,Rj,Oi,XA,RY,tS,qW,Z8,Me],[1,-6,10724,6849,2177,5362,3264,7,6488,720,364,727,1633]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 727 OK) (_m 4642 OX)) (_m (-5362) OB)) (_m (-3264) Os)) (_m 6856 Qh)) (_m (-6488) QN)) (_m 2177 Rw)) (_m 10001 OB)) (_m 1633 SQ)) (_m 364 QX)) (_m 0 Xw)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 727 OK) (_m 4642 OX)) (_m (-5362) OB)) (_m (-3264) Os)) (_m 6856 Qh)) (_m (-6488) QN)) (_m 2177 Rw)) (_m 10001 OB)) (_m 1633 SQ)) (_m 364 QX)))],[1,1]⟩,⟨[AcO,Wy,ME,KS,Ol,lE,TJ,Nf,AVN,_rQ,Me],[1,-3335,7978,364,2177,1378,4639,1849,4642,727,1633]⟩,⟨[AcO,Wy,ME,KS,TJ,Ss,_rJ,UF,ZL,RY,vJ,NH],[3,-60,11856,1092,13917,4899,1638,727,6531,2639,8122,727]⟩,⟨[AcO,Wy,ME,KS,TJ,Ss,_rJ,Nf,UF,ZL,XV,NH],[3,-60,14495,1092,13917,4899,1638,2639,727,6531,8122,727]⟩,⟨[Wy,_rK,lM],[-4,1,1]⟩,⟨[AcO,Wy,ME,KS,TJ,_rT,Nf,UF,ZL,lM,vJ,NH],[3,-13104,14495,1092,13917,4899,2639,727,6531,1638,8122,727]⟩,⟨[Wy,lM,_rK],[-4,1,1]⟩,⟨[AcO,Wy,ME,KS,TJ,lM,_rT,Nf,UF,ZL,vJ,NH],[3,-13104,14495,1092,13917,1638,4899,2639,727,6531,8122,727]⟩,⟨[AcO,Wy,ME,KS,TJ,_rK,Ss,UF,RY,_rW,vJ,NH],[3,-18,18387,1092,13917,4893,4899,727,2639,6531,14653,727]⟩,⟨[AcO,Wy,ME,KS,TJ,_rK,Ss,Nf,UF,XV,_rW,NH],[3,-18,21026,1092,13917,4893,4899,2639,727,14653,6531,727]⟩,⟨[AcO,Wy,ME,KS,lE,TJ,_rZ,ZL,_rR,AYK,NH,WM,Me],[5,-18870,11638,1820,10809,16764,4203,10885,6431,8122,3919,8122,8165]⟩,⟨[AcO,Wy,ME,KS,lE,TJ,UF,ZL,AT5,Nw,NH,Me],[3,-3200,3734,1092,12983,16556,727,6531,8122,2639,727,4899]⟩,⟨[AcO,Wy,ME,KS,Ol,Ss,lM,Tt,_rM,_rS,_rR,NH,WM],[18,-123798,76096,6552,39186,29394,35070,34226,22653,1006,85514,6543,34226]⟩,⟨[AcO,Wy,ME,KS,lE,WE,Tt,_rM,_rS,_rR,NH,WM,Me],[18,-22704,76096,6552,5676,39186,34226,22653,1006,85514,6543,34226,29394]⟩,⟨[AcO,Wy,(_t lA (_k 22)),_r1,KS,Ol,_rU,lE,_rE,Tt,Nw,NH,WM,Me],[3,-43742,31984,7960,1092,6531,15992,26982,11531,18387,2075,6856,18387,4899]⟩,⟨[Wy,A08,Afa,_r1,_rU,lE,_rE,Nf,Tt,NH,WM],[-14,10,5,7,5,6,2,3,3,1,3]⟩,⟨[AcO,Wy,A08,ME,_r1,KS,Ol,_rU,Ss,_rE,lM,Tt,NH,WM],[1,-51832,9278,415,2100,364,2177,4639,1633,3567,9797,5714,2147,5714]⟩,⟨[AcO,BPW,QH,ME,KS,Rj,WE,Tt,_rM,_rS,NH,WM,Me],[6,5676,30712,26942,2184,2838,13062,9832,7551,20,2181,9832,9798]⟩,⟨[AcO,Wy,QH,ME,KS,Ol,lE,TJ,ATd,Tt,NH,WM,Me],[5,-32502,15139,15992,1820,10885,12986,8056,8557,14653,6096,14653,8165]⟩,⟨[AcO,Wy,A08,ME,_r1,KS,Ol,_rU,lM,Ss,_rE,Tt,NH,WM],[1,-51832,9278,415,2100,364,2177,4639,9797,1633,3567,5714,2147,5714]⟩,⟨[AcO,Wy,BPW,QH,ME,KS,Ol,Rj,_rK,Ss,AT6,RY,NH],[3,42064,29306,28570,18387,1092,6531,14653,4893,4899,727,16556,727]⟩,⟨[AcO,Wy,A08,QH,ME,KS,Ol,_rU,lE,_rE,Tt,Adn,NH,Me],[1,-5294,4028,2625,1990,364,2177,2014,5014,2517,4139,4139,1622,1633]⟩,⟨[AcO,Wy,ME,KS,Ol,TJ,Ss,_rE,lM,Tt,_rR,NH,WM],[5,-82878,15992,1820,10885,8056,8165,8557,21151,14653,15139,6096,14653]⟩,⟨[AcO,Wy,BT2,ME,KS,Rj,TJ,_rE,WE,Tt,_rR,NH,WM,Me],[3,12685,12986,13491,1092,6493,10028,2537,6531,4896,10382,2359,4896,4899]⟩,⟨[AcO,Wy,ME,KS,Ol,lE,TJ,ATd,Tt,_rR,NH,WM,Me],[5,-32502,15992,1820,10885,12986,8056,8557,14653,15139,6096,14653,8165]⟩,⟨[AcO,Wy,ME,KS,Ol,TJ,lM,Ss,_rE,Tt,_rR,NH,WM],[5,-82878,15992,1820,10885,8056,21151,8165,8557,14653,15139,6096,14653]⟩]
private theorem _H4:FQ.AXm 0 _L4=true:=by decide+kernel
private theorem _c4 (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx _L4 i).rs:=FQ.AYZ e 0 _L4 _H4 i
private abbrev _L5:List FQ.C:=[⟨[AcO,Wy,BT2,ME,KS,Ol,Rj,TJ,_rK,Ss,AT6,_rR,NH],[3,42064,29306,18387,1092,6531,14653,16556,4893,4899,727,12014,727]⟩,⟨[AcO,Wy,ME,KS,Ol,Ss,AZI,Tt,_rM,_rS,_rR,WM,Me],[3,-5250,13652,1092,6531,1962,2181,4735,4866,410,14737,4735,2937]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 OK) (_m 5002 OX)) (_m (-4999) OB)) (_m (-3079) Os)) (_m 4517 Qh)) (_m (-6088) QN)) (_m 2054 Rw)) (_m 10001 (_k 0))) (_m 1541 SQ)) (_m 377 QX)) (_m 94 Xw)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 OK) (_m 5002 OX)) (_m (-4999) OB)) (_m (-3079) Os)) (_m 4517 Qh)) (_m (-6088) QN)) (_m 2054 Rw)) (_m 10001 (_k 0))) (_m 1541 SQ)) (_m 377 QX)) (_m 94 Xw)))],[1,1]⟩,⟨[Aqx,Wy,PG,KS,Oi,_rP,Nf,_rL,WE,Nw,_rQ,NH,Me],[5,-25010,470,1885,15395,30612,8032,25010,10270,24995,13811,5602,7705]⟩,⟨[Aqx,Qi,Wy,Yy,ME,KS,Rj,Oi,XA,Nf,Z8,WE,Nw,Me],[1,94,-753,9252,6562,377,4626,_ws,jH,6088,753,_wo,373,_wp]⟩,⟨[Aqx,Yy,PG,ME,KS,Rj,Oi,XA,_rP,RY,WE,NH,Me],[2,19996,188,9025,754,VN,6158,6,7,12172,4108,1,3082]⟩,⟨[Aqx,_rO,PG,ME,KS,Rj,Oi,_rP,Nf,_rZ,WE,NH,Me],[1,VN,94,10591,377,Qx,_ws,5,6080,3,_wo,2,_wp]⟩,⟨[Aqx,Wy,PG,KS,Ol,Oi,_rP,Nf,_rL,Nw,_rQ,NH,Me],[5,-14740,470,1885,10270,15395,30612,8032,25010,24995,13811,5602,7705]⟩,⟨[Aqx,Qi,Wy,ME,KS,Oi,XA,RY,WE,Z8,Nw,vJ,Me],[1,94,-753,474,377,_ws,jH,6088,_wo,753,Qx,4626,_wp]⟩,⟨[Aqx,Qi,Wy,ME,KS,Oi,XV,tS,Nf,WE,Z8,Nw,Me],[1,94,-753,7691,377,_ws,5755,jH,6088,_wo,753,Qx,_wp]⟩,⟨[Aqx,Qi,Wy,ME,KS,Ol,Oi,XA,RY,XV,_rG,Nw,Me],[1,94,-205,474,377,_wo,_ws,jH,6088,4626,753,Qx,_wp]⟩,⟨[Aqx,Qi,Wy,Yy,ME,KS,Ol,Rj,Oi,XA,RY,_rX,_rG,Me],[1,94,-205,VN,474,377,_wo,Qx,_ws,jH,6088,373,753,_wp]⟩,⟨[Aqx,Qi,Wy,KS,Ol,Oi,XA,RY,_rY,Nf,_rG,Nw,Me],[1,94,-205,377,_wo,_ws,5755,1936,4626,4152,753,Qx,_wp]⟩,⟨[Aqx,Qi,Wy,Yy,ME,KS,Ol,Rj,Oi,XA,RY,tS,_rG,Me],[1,94,-205,VN,847,377,_wo,Qx,_ws,756,6088,373,753,_wp]⟩,⟨[Aqx,Qi,Wy,ME,KS,Ol,Oi,XV,tS,Nf,_rG,Nw,Me],[1,94,-205,7691,377,_wo,_ws,5755,jH,6088,753,Qx,_wp]⟩,⟨[Aqx,Qi,Wy,ME,Ol,Oi,XA,RY,XV,qW,Z8,Nw,Me],[1,94,-207,474,_wo,_ws,jH,6088,4626,377,753,Qx,_wp]⟩,⟨[Aqx,Qi,Wy,Yy,ME,Ol,Rj,Oi,XA,RY,_rX,qW,Z8,Me],[1,94,-207,VN,474,_wo,Qx,_ws,jH,6088,373,377,753,_wp]⟩,⟨[Aqx,Qi,Wy,Ol,Oi,XA,RY,_rY,Nf,qW,Z8,Nw,Me],[1,94,-207,_wo,_ws,5755,1936,4626,4152,377,753,Qx,_wp]⟩,⟨[Aqx,Qi,Wy,Yy,ME,Ol,Rj,Oi,XA,RY,tS,qW,Z8,Me],[1,94,-207,VN,847,_wo,Qx,_ws,756,6088,373,377,753,_wp]⟩,⟨[Aqx,Qi,Wy,ME,Ol,Oi,XV,tS,Nf,qW,Z8,Nw,Me],[1,94,-207,7691,_wo,_ws,5755,jH,6088,377,753,Qx,_wp]⟩,⟨[Aqx,Qi,Wy,ME,KS,Oi,_rV,Nf,_rL,WE,Nw,NH,Me],[3,282,-15006,15170,1131,9237,X8,13748,_wF,6162,14997,jH,4623]⟩,⟨[Aqx,Yy,PG,ME,KS,Rj,Oi,_rV,RY,WE,vJ,NH,Me],[3,29994,282,13548,1131,14997,9237,1,18260,6162,9,1,4623]⟩,⟨[Aqx,_rO,PG,ME,KS,Rj,Oi,XV,tS,Nf,UF,WE,Me],[1,VN,94,10605,377,Qx,_ws,4,1,6088,1,_wo,_wp]⟩,⟨[Aqx,Qi,Wy,ME,KS,Ol,Oi,_rV,Nf,_rL,Nw,NH,Me],[3,282,-8844,15170,1131,6162,9237,X8,13748,_wF,14997,jH,4623]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 OK) (_m 5002 OX)) (_m (-4999) OB)) (_m (-3079) Os)) (_m 4517 Qh)) (_m (-6088) QN)) (_m 2054 Rw)) (_m 10001 OB)) (_m 1541 SQ)) (_m 377 QX)) (_m 94 Xw)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 OK) (_m 5002 OX)) (_m (-4999) OB)) (_m (-3079) Os)) (_m 4517 Qh)) (_m (-6088) QN)) (_m 2054 Rw)) (_m 10001 OB)) (_m 1541 SQ)) (_m 377 QX)) (_m 94 Xw)))],[1,1]⟩,⟨[AX4,Qi,Wy,PG,ME,KS,Ol,lE,TJ,AVN,_rQ,NH,Me],[8,543,-45104,209,12779,3016,16432,15384,40016,40016,8,2172,12328]⟩,⟨[AX4,Wy,PG,ME,KS,TJ,Ss,_rJ,UF,ZL,RY,vJ,NH],[3,-84,282,7386,1131,_wF,4623,1548,1,6162,3254,8845,1]⟩,⟨[AX4,Wy,PG,ME,KS,TJ,Ss,_rJ,UF,ZL,XV,Nw,NH],[3,-84,282,7386,1131,18260,4623,1548,1,6162,8845,3254,1]⟩,⟨[AX4,Qi,Wy,PG,KS,TJ,_rT,Nf,UF,ZL,lM,vJ,NH],[177,10640,-730656,5998,66729,885354,272757,21746,59,363558,91332,521855,42619]⟩,⟨[AX4,Wy,PG,ME,KS,TJ,Ss,_rJ,Nf,UF,ZL,XV,NH],[3,-84,282,10640,1131,_wF,4623,1548,3254,1,6162,8845,1]⟩,⟨[AX4,Qi,Wy,PG,KS,TJ,lM,_rT,Nf,UF,ZL,vJ,NH],[177,10640,-730656,5998,66729,885354,91332,272757,21746,59,363558,521855,42619]⟩,⟨[AX4,Wy,PG,ME,KS,TJ,_rK,Ss,UF,RY,_rW,vJ,NH],[3,-24,282,13548,1131,_wF,4614,4623,1,3254,6162,X8,1]⟩]
private theorem _H5:FQ.AXm 0 _L5=true:=by decide+kernel
private theorem _c5 (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx _L5 i).rs:=FQ.AYZ e 0 _L5 _H5 i
private abbrev _L6:List FQ.C:=[⟨[AX4,Wy,PG,ME,KS,TJ,_rK,Ss,UF,XV,_rW,Nw,NH],[3,-24,282,13548,1131,18260,4614,4623,1,X8,6162,3254,1]⟩,⟨[AX4,Wy,PG,ME,KS,lE,TJ,_rZ,ZL,_rR,AYK,NH,WM,Me],[1,-4745,94,693,377,2513,3728,1179,_wo,1274,1769,590,1769,_wp]⟩,⟨[AX4,Wy,PG,ME,KS,lE,TJ,Nf,UF,ZL,AT5,NH,Me],[3,-5390,282,1795,1131,14615,_wF,3254,1,6162,8845,1,4623]⟩,⟨[AX4,Wy,PG,ME,KS,Ol,Ss,lM,Tt,_rM,_rS,_rR,NH,WM],[18,-110892,1692,49522,6786,36972,27738,32352,31766,27387,874,91784,9,31766]⟩,⟨[AX4,Wy,PG,ME,KS,lE,WE,Tt,_rM,_rS,_rR,NH,WM,Me],[18,-18456,1692,49522,6786,4614,36972,31766,27387,874,91784,9,31766,27738]⟩,⟨[Wy,(_t lA (_k 22)),_r1,_rU,lE,_rE,Nf,Tt,Nw,NH,WM],[-14,10,7,5,6,2,3,3,5,1,3]⟩,⟨[AX4,Wy,A08,QH,PG,KS,Ol,_rU,Ss,_rE,Nf,lM,Tt,NH,WM],[1,-37037,5142,2431,94,377,_wo,2571,_wp,3029,28,7550,4544,1515,4544]⟩,⟨[AX4,QH,BPW,PG,ME,KS,Rj,WE,Tt,_rM,_rS,NH,WM,Me],[6,32389,4614,564,17789,2262,2307,12324,9307,9129,35,3,9307,9246]⟩,⟨[AX4,Wy,QH,PG,ME,KS,Ol,lE,TJ,ATd,Tt,NH,WM,Me],[5,-38203,14586,470,7573,1885,10270,14619,10424,10003,X8,5004,X8,7705]⟩,⟨[AX4,Wy,A08,QH,PG,KS,Ol,_rU,lM,Ss,_rE,Nf,Tt,NH,WM],[1,-37037,5142,2431,94,377,_wo,2571,7550,_wp,3029,28,4544,1515,4544]⟩,⟨[AX4,Wy,QH,BPW,PG,ME,KS,Ol,Rj,_rK,Ss,AT6,RY,NH],[3,43105,30013,30014,282,13548,1131,6162,X8,4614,4623,1,18260,1]⟩,⟨[AX4,Wy,A08,QH,PG,KS,Ol,_rU,lE,_rE,Nf,Tt,Adn,NH,Me],[1,-6837,5142,2431,94,377,_wo,2571,6009,3029,28,4544,4544,1515,_wp]⟩,⟨[AX4,Wy,PG,ME,KS,Ol,TJ,Ss,_rE,lM,Tt,_rR,NH,WM],[5,-87487,470,7573,1885,10270,10424,7705,10003,22324,X8,14586,5004,X8]⟩,⟨[AX4,Wy,BT2,PG,ME,KS,Rj,TJ,_rE,WE,Tt,_rR,NH,WM,Me],[2,10260,9746,188,5953,754,4873,8068,2052,4108,_ws,6809,1027,_ws,3082]⟩,⟨[AX4,Wy,PG,ME,KS,Ol,lE,TJ,ATd,Tt,_rR,NH,WM,Me],[5,-38203,470,7573,1885,10270,14619,10424,10003,X8,14586,5004,X8,7705]⟩,⟨[AX4,Wy,PG,ME,KS,Ol,TJ,lM,Ss,_rE,Tt,_rR,NH,WM],[5,-87487,470,7573,1885,10270,10424,22324,7705,10003,X8,14586,5004,X8]⟩,⟨[AX4,Wy,BT2,PG,ME,KS,Ol,Rj,TJ,_rK,Ss,AT6,_rR,NH],[3,43105,30014,282,13548,1131,6162,X8,18260,4614,4623,1,11753,1]⟩,⟨[AX4,Qi,Wy,_r1,KS,Ol,Ss,AZI,Nf,Tt,_rM,_rR,WM,Me],[3,282,-5197,11347,1131,6162,2243,2259,2075,3497,6884,_wF,3497,2380]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 OK) (_m 5002 OX)) (_m (-4999) OB)) (_m (-3079) Os)) (_m 4509 Qh)) (_m (-6095) QN)) (_m 2054 Rw)) (_m 10001 (_k 0))) (_m 1541 SQ)) (_m 377 QX)) (_m 94 Xw)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 OK) (_m 5002 OX)) (_m (-4999) OB)) (_m (-3079) Os)) (_m 4509 Qh)) (_m (-6095) QN)) (_m 2054 Rw)) (_m 10001 (_k 0))) (_m 1541 SQ)) (_m 377 QX)) (_m 94 Xw)))],[1,1]⟩,⟨[Aqf,Wy,PG,KS,Oi,_rP,Nf,_rL,WE,Nw,_rQ,NH,Me],[5,-25010,470,1885,15395,30611,8071,25010,10270,24995,13813,5601,7705]⟩,⟨[Aqf,Qi,Wy,Yy,ME,KS,Rj,Oi,XA,Nf,Z8,WE,Nw,Me],[1,94,-753,9252,6561,377,4626,_ws,jH,6095,753,_wo,373,_wp]⟩,⟨[Aqf,Yy,PG,ME,KS,Rj,Oi,XA,_rP,RY,WE,NH,Me],[2,19996,188,9009,754,VN,6158,6,7,12186,4108,1,3082]⟩,⟨[Aqf,_rO,PG,ME,KS,Rj,Oi,_rP,Nf,_rZ,WE,NH,Me],[1,VN,94,10590,377,Qx,_ws,5,6087,3,_wo,2,_wp]⟩,⟨[Aqf,Wy,PG,KS,Ol,Oi,_rP,Nf,_rL,Nw,_rQ,NH,Me],[5,-14740,470,1885,10270,15395,30611,8071,25010,24995,13813,5601,7705]⟩,⟨[Aqf,Qi,Wy,ME,KS,Oi,XA,RY,WE,Z8,Nw,vJ,Me],[1,94,-753,466,377,_ws,jH,6095,_wo,753,Qx,4626,_wp]⟩,⟨[Aqf,Qi,Wy,ME,KS,Oi,XV,tS,Nf,WE,Z8,Nw,Me],[1,94,-753,7690,377,_ws,5755,jH,6095,_wo,753,Qx,_wp]⟩,⟨[Aqf,Qi,Wy,ME,KS,Ol,Oi,XA,RY,XV,_rG,Nw,Me],[1,94,-205,466,377,_wo,_ws,jH,6095,4626,753,Qx,_wp]⟩,⟨[Aqf,Qi,Wy,Yy,ME,KS,Ol,Rj,Oi,XA,RY,_rX,_rG,Me],[1,94,-205,VN,466,377,_wo,Qx,_ws,jH,6095,373,753,_wp]⟩,⟨[Aqf,Qi,Wy,KS,Ol,Oi,XA,RY,_rY,Nf,_rG,Nw,Me],[1,94,-205,377,_wo,_ws,5755,1935,4626,4160,753,Qx,_wp]⟩,⟨[Aqf,Qi,Wy,Yy,ME,KS,Ol,Rj,Oi,XA,RY,tS,_rG,Me],[1,94,-205,VN,839,377,_wo,Qx,_ws,756,6095,373,753,_wp]⟩,⟨[Aqf,Qi,Wy,ME,KS,Ol,Oi,XV,tS,Nf,_rG,Nw,Me],[1,94,-205,7690,377,_wo,_ws,5755,jH,6095,753,Qx,_wp]⟩,⟨[Aqf,Qi,Wy,ME,Ol,Oi,XA,RY,XV,qW,Z8,Nw,Me],[1,94,-207,466,_wo,_ws,jH,6095,4626,377,753,Qx,_wp]⟩]
private theorem _H6:FQ.AXm 0 _L6=true:=by decide+kernel
private theorem _c6 (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx _L6 i).rs:=FQ.AYZ e 0 _L6 _H6 i
private abbrev _L7:List FQ.C:=[⟨[Aqf,Qi,Wy,Yy,ME,Ol,Rj,Oi,XA,RY,_rX,qW,Z8,Me],[1,94,-207,VN,466,_wo,Qx,_ws,jH,6095,373,377,753,_wp]⟩,⟨[Aqf,Qi,Wy,Ol,Oi,XA,RY,_rY,Nf,qW,Z8,Nw,Me],[1,94,-207,_wo,_ws,5755,1935,4626,4160,377,753,Qx,_wp]⟩,⟨[Aqf,Qi,Wy,Yy,ME,Ol,Rj,Oi,XA,RY,tS,qW,Z8,Me],[1,94,-207,VN,839,_wo,Qx,_ws,756,6095,373,377,753,_wp]⟩,⟨[Aqf,Qi,Wy,ME,Ol,Oi,XV,tS,Nf,qW,Z8,Nw,Me],[1,94,-207,7690,_wo,_ws,5755,jH,6095,377,753,Qx,_wp]⟩,⟨[Aqf,Qi,Wy,ME,KS,Oi,_rV,Nf,_rL,WE,Nw,NH,Me],[3,282,-15006,15167,1131,9237,X8,13769,_wF,6162,14997,jH,4623]⟩,⟨[Aqf,Yy,PG,ME,KS,Rj,Oi,_rV,RY,WE,vJ,NH,Me],[3,29994,282,13524,1131,14997,9237,1,18281,6162,9,1,4623]⟩,⟨[Aqf,_rO,PG,ME,KS,Rj,Oi,XV,tS,Nf,UF,WE,Me],[1,VN,94,10604,377,Qx,_ws,4,1,6095,1,_wo,_wp]⟩,⟨[Aqf,Qi,Wy,ME,KS,Ol,Oi,_rV,Nf,_rL,Nw,NH,Me],[3,282,-8844,15167,1131,6162,9237,X8,13769,_wF,14997,jH,4623]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 OK) (_m 5002 OX)) (_m (-4999) OB)) (_m (-3079) Os)) (_m 4509 Qh)) (_m (-6095) QN)) (_m 2054 Rw)) (_m 10001 OB)) (_m 1541 SQ)) (_m 377 QX)) (_m 94 Xw)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 OK) (_m 5002 OX)) (_m (-4999) OB)) (_m (-3079) Os)) (_m 4509 Qh)) (_m (-6095) QN)) (_m 2054 Rw)) (_m 10001 OB)) (_m 1541 SQ)) (_m 377 QX)) (_m 94 Xw)))],[1,1]⟩,⟨[Aae,Qi,Wy,PG,ME,KS,Ol,lE,TJ,AVN,_rQ,NH,Me],[16,1093,-90208,411,25129,6032,32864,30768,80032,80032,16,4372,24656]⟩,⟨[Aae,Wy,PG,ME,KS,TJ,Ss,_rJ,UF,ZL,RY,vJ,NH],[3,-84,282,7362,1131,_wF,4623,1548,1,6162,3275,8845,1]⟩,⟨[Aae,Wy,PG,ME,KS,TJ,Ss,_rJ,UF,ZL,XV,Nw,NH],[3,-84,282,7362,1131,18281,4623,1548,1,6162,8845,3275,1]⟩,⟨[Aae,Qi,Wy,PG,KS,TJ,_rT,Nf,UF,ZL,lM,vJ,NH],[177,10637,-730656,6001,66729,885354,272757,23033,59,363558,91332,521855,42607]⟩,⟨[Aae,Wy,PG,ME,KS,TJ,Ss,_rJ,Nf,UF,ZL,XV,NH],[3,-84,282,10637,1131,_wF,4623,1548,3275,1,6162,8845,1]⟩,⟨[Aae,Qi,Wy,PG,KS,TJ,lM,_rT,Nf,UF,ZL,vJ,NH],[177,10637,-730656,6001,66729,885354,91332,272757,23033,59,363558,521855,42607]⟩,⟨[Aae,Wy,PG,ME,KS,TJ,_rK,Ss,UF,RY,_rW,vJ,NH],[3,-24,282,13524,1131,_wF,4614,4623,1,3275,6162,X8,1]⟩,⟨[Aae,Wy,PG,ME,KS,TJ,_rK,Ss,UF,XV,_rW,Nw,NH],[3,-24,282,13524,1131,18281,4614,4623,1,X8,6162,3275,1]⟩,⟨[Aae,Wy,PG,ME,KS,lE,TJ,_rZ,ZL,_rR,AYK,NH,WM,Me],[1,-4745,94,685,377,2513,3735,1179,_wo,1267,1769,590,1769,_wp]⟩,⟨[Aae,Wy,PG,ME,KS,lE,TJ,Nf,UF,ZL,AT5,NH,Me],[3,-5390,282,1792,1131,14615,_wF,3275,1,6162,8845,1,4623]⟩,⟨[Aae,Wy,PG,ME,KS,Ol,Ss,lM,Tt,_rM,_rS,_rR,NH,WM],[36,-221784,3384,98798,13572,73944,55476,64704,63490,54837,1727,183526,18,63490]⟩,⟨[Aae,Wy,PG,ME,KS,lE,WE,Tt,_rM,_rS,_rR,NH,WM,Me],[36,-36912,3384,98798,13572,9228,73944,63490,54837,1727,183526,18,63490,55476]⟩,⟨[Aae,Wy,A08,QH,PG,KS,Ol,_rU,Ss,_rE,Nf,lM,Tt,NH,WM],[7,-259221,35984,17022,658,2639,14378,17992,10787,21201,249,52844,31805,10604,31805]⟩,⟨[Aae,QH,BPW,PG,ME,KS,Rj,WE,Tt,_rM,_rS,NH,WM,Me],[4,21588,3076,376,11832,1508,1538,8216,6200,6093,21,2,6200,6164]⟩,⟨[Aae,Wy,QH,PG,ME,KS,Ol,lE,TJ,ATd,Tt,NH,WM,Me],[5,-38203,14551,470,7533,1885,10270,14619,10459,10003,X8,5004,X8,7705]⟩,⟨[Aae,Wy,A08,QH,PG,KS,Ol,_rU,lM,Ss,_rE,Nf,Tt,NH,WM],[7,-259221,35984,17022,658,2639,14378,17992,52844,10787,21201,249,31805,10604,31805]⟩,⟨[Aae,Wy,QH,BPW,PG,ME,KS,Ol,Rj,_rK,Ss,AT6,RY,NH],[3,43105,30013,30014,282,13524,1131,6162,X8,4614,4623,1,18281,1]⟩,⟨[Aae,Wy,A08,QH,PG,KS,Ol,_rU,lE,_rE,Nf,Tt,Adn,NH,Me],[7,-47845,35984,17022,658,2639,14378,17992,42057,21201,249,31805,31805,10604,10787]⟩,⟨[Aae,Wy,PG,ME,KS,Ol,TJ,Ss,_rE,lM,Tt,_rR,NH,WM],[5,-87487,470,7533,1885,10270,10459,7705,10003,22324,X8,14551,5004,X8]⟩,⟨[Aae,Wy,BT2,PG,ME,KS,Rj,TJ,_rE,WE,Tt,_rR,NH,WM,Me],[2,10260,9746,188,5937,754,4873,8082,2052,4108,_ws,6795,1027,_ws,3082]⟩,⟨[Aae,Wy,PG,ME,KS,Ol,lE,TJ,ATd,Tt,_rR,NH,WM,Me],[5,-38203,470,7533,1885,10270,14619,10459,10003,X8,14551,5004,X8,7705]⟩,⟨[Aae,Wy,PG,ME,KS,Ol,TJ,lM,Ss,_rE,Tt,_rR,NH,WM],[5,-87487,470,7533,1885,10270,10459,22324,7705,10003,X8,14551,5004,X8]⟩,⟨[Aae,Wy,BT2,PG,ME,KS,Ol,Rj,TJ,_rK,Ss,AT6,_rR,NH],[3,43105,30014,282,13524,1131,6162,X8,18281,4614,4623,1,11732,1]⟩]
private theorem _H7:FQ.AXm 0 _L7=true:=by decide+kernel
private theorem _c7 (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx _L7 i).rs:=FQ.AYZ e 0 _L7 _H7 i
private abbrev _L8:List FQ.C:=[⟨[Aae,Qi,Wy,_r1,KS,Ol,Ss,AZI,Nf,Tt,_rM,_rR,WM,Me],[3,282,-5197,11350,1131,6162,2243,2259,2099,3497,6884,_wF,3497,2380]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 2088 OK) (_m 498961 OX)) (_m (-501043) OB)) (_m (-308566) Os)) (_m 455142 Qh)) (_m (-610751) QN)) (_m 205711 Rw)) (_m 1000001 (_k 0))) (_m 154284 SQ)) (_m 37515 QX)) (_m 9118 Xw)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 2088 OK) (_m 498961 OX)) (_m (-501043) OB)) (_m (-308566) Os)) (_m 455142 Qh)) (_m (-610751) QN)) (_m 205711 Rw)) (_m 1000001 (_k 0))) (_m 154284 SQ)) (_m 37515 QX)) (_m 9118 Xw)))],[1,1]⟩,⟨[Asu,Wy,PG,KS,Oi,_rP,Nf,_rL,WE,Nw,_rQ,NH,Me],[5,-2494805,45590,187575,1542830,3059649,794379,2494805,1028555,2505215,1375557,564844,771420]⟩,⟨[Asu,Qi,Wy,Yy,ME,KS,Rj,Oi,XA,Nf,Z8,WE,Nw,Me],[1,9118,-75032,924978,671731,_wA,462489,_wL,111504,610751,75032,_wB,38554,_wC]⟩,⟨[Asu,PG,ME,KS,Oi,RY,XV,UF,WE,Nw,NH,Me],[1,9118,453054,_wA,_wL,607967,499657,696,_wB,_wR,696,_wC]⟩,⟨[Asu,Yy,PG,ME,KS,Rj,Oi,RY,_rX,UF,WE,NH,Me],[1,1002086,9118,453054,_wA,_wR,_wL,607967,1386,696,_wB,696,_wC]⟩,⟨[Asu,Yy,PG,KS,Rj,Oi,_rY,Nf,_rZ,WE,Nw,NH,Me],[7,2751114,63826,262605,1375557,2159962,3183063,11685,2117170,1439977,2131744,1065893,1079988]⟩,⟨[Asu,Yy,PG,ME,KS,Rj,Oi,RY,tS,UF,WE,NH,Me],[1,1002086,9118,455133,_wA,_wR,_wL,610739,2079,2082,_wB,3,_wC]⟩,⟨[Asu,_rO,PG,ME,KS,Rj,Oi,XV,tS,Nf,UF,WE,Me],[1,1002086,9118,1065893,_wA,_wR,_wL,6,2088,610751,2088,_wB,_wC]⟩,⟨[Asu,Wy,PG,KS,Ol,Oi,_rP,Nf,_rL,Nw,_rQ,NH,Me],[5,-1466250,45590,187575,1028555,1542830,3059649,794379,2494805,2505215,1375557,564844,771420]⟩,⟨[Asu,Qi,Wy,ME,KS,Oi,XA,RY,WE,Z8,Nw,vJ,Me],[1,9118,-75032,60980,_wA,_wL,111504,610751,_wB,75032,_wR,462489,_wC]⟩,⟨[Asu,Qi,Wy,ME,KS,Oi,XV,tS,Nf,WE,Z8,Nw,Me],[1,9118,-75032,783235,_wA,_wL,573993,111504,610751,_wB,75032,_wR,_wC]⟩,⟨[Asu,Qi,Wy,ME,KS,Ol,Oi,XA,RY,XV,_rG,Nw,Me],[1,9118,-19385,60980,_wA,_wB,_wL,111504,610751,462489,75032,_wR,_wC]⟩,⟨[Asu,Qi,Wy,Yy,ME,KS,Ol,Rj,Oi,XA,RY,_rX,_rG,Me],[1,9118,-19385,1002086,60980,_wA,_wB,_wR,_wL,111504,610751,38554,75032,_wC]⟩,⟨[Asu,Qi,Wy,KS,Ol,Oi,XA,RY,_rY,Nf,_rG,Nw,Me],[1,9118,-19385,_wA,_wB,_wL,573993,209242,462489,401509,75032,_wR,_wC]⟩,⟨[Asu,Qi,Wy,Yy,ME,KS,Ol,Rj,Oi,XA,RY,tS,_rG,Me],[1,9118,-19385,1002086,99534,_wA,_wB,_wR,_wL,72950,610751,38554,75032,_wC]⟩,⟨[Asu,Qi,Wy,ME,KS,Ol,Oi,XV,tS,Nf,_rG,Nw,Me],[1,9118,-19385,783235,_wA,_wB,_wL,573993,111504,610751,75032,_wR,_wC]⟩,⟨[Asu,Qi,Wy,ME,Ol,Oi,XA,RY,XV,qW,Z8,Nw,Me],[1,9118,-19381,60980,_wB,_wL,111504,610751,462489,_wA,75032,_wR,_wC]⟩,⟨[Asu,Qi,Wy,Yy,ME,Ol,Rj,Oi,XA,RY,_rX,qW,Z8,Me],[1,9118,-19381,1002086,60980,_wB,_wR,_wL,111504,610751,38554,_wA,75032,_wC]⟩,⟨[Asu,Qi,Wy,Ol,Oi,XA,RY,_rY,Nf,qW,Z8,Nw,Me],[1,9118,-19381,_wB,_wL,573993,209242,462489,401509,_wA,75032,_wR,_wC]⟩,⟨[Asu,Qi,Wy,Yy,ME,Ol,Rj,Oi,XA,RY,tS,qW,Z8,Me],[1,9118,-19381,1002086,99534,_wB,_wR,_wL,72950,610751,38554,_wA,75032,_wC]⟩,⟨[Asu,Qi,Wy,ME,Ol,Oi,XV,tS,Nf,qW,Z8,Nw,Me],[1,9118,-19381,783235,_wB,_wL,573993,111504,610751,_wA,75032,_wR,_wC]⟩,⟨[Asu,Qi,Wy,ME,KS,Oi,_rV,Nf,_rL,WE,Nw,NH,Me],[1,9118,-498961,523059,_wA,_wL,499657,462079,498961,_wB,_wR,37168,_wC]⟩,⟨[Asu,Qi,Wy,ME,KS,Ol,Oi,_rV,Nf,_rL,Nw,NH,Me],[1,9118,-293250,523059,_wA,_wB,_wL,499657,462079,498961,_wR,37168,_wC]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 2088 OK) (_m 498961 OX)) (_m (-501043) OB)) (_m (-308566) Os)) (_m 455142 Qh)) (_m (-610751) QN)) (_m 205711 Rw)) (_m 1000001 OB)) (_m 154284 SQ)) (_m 37515 QX)) (_m 9118 Xw)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 2088 OK) (_m 498961 OX)) (_m (-501043) OB)) (_m (-308566) Os)) (_m 455142 Qh)) (_m (-610751) QN)) (_m 205711 Rw)) (_m 1000001 OB)) (_m 154284 SQ)) (_m 37515 QX)) (_m 9118 Xw)))],[1,1]⟩,⟨[Af0,Qi,Wy,PG,ME,KS,Ol,lE,TJ,AVN,_rQ,NH,Me],[16,111793,-8893904,34095,2441765,600240,3291376,3046320,7983328,7983376,33408,447172,2468544]⟩,⟨[Af0,Wy,PG,ME,KS,TJ,Ss,_rJ,UF,ZL,RY,vJ,NH],[1,-12,9118,247343,_wA,498958,_wC,51429,696,_wB,109009,293946,696]⟩,⟨[Af0,Wy,PG,ME,KS,TJ,Ss,_rJ,UF,ZL,XV,Nw,NH],[1,-12,9118,247343,_wA,607967,_wC,51429,696,_wB,293946,109009,696]⟩,⟨[Af0,Qi,Wy,PG,KS,TJ,_rT,Nf,UF,ZL,lM,vJ,NH],[59,356352,-24274488,181610,2213385,29438522,9102756,729899,41064,12136949,3034311,17342814,1466472]⟩,⟨[Af0,Wy,PG,ME,KS,TJ,Ss,_rJ,Nf,UF,ZL,XV,NH],[1,-12,9118,356352,_wA,498958,_wC,51429,109009,696,_wB,293946,696]⟩,⟨[Af0,Qi,Wy,PG,KS,TJ,lM,_rT,Nf,UF,ZL,vJ,NH],[59,356352,-24274488,181610,2213385,29438522,3034311,9102756,729899,41064,12136949,17342814,1466472]⟩,⟨[Af0,Wy,PG,ME,KS,TJ,_rK,Ss,UF,RY,_rW,vJ,NH],[1,-2,9118,453054,_wA,498958,154282,_wC,696,109009,_wB,499657,696]⟩]
private theorem _H8:FQ.AXm 0 _L8=true:=by decide+kernel
private theorem _c8 (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx _L8 i).rs:=FQ.AYZ e 0 _L8 _H8 i
private abbrev _L9:List FQ.C:=[⟨[Af0,Wy,PG,ME,KS,TJ,_rK,Ss,UF,XV,_rW,Nw,NH],[1,-2,9118,453054,_wA,607967,154282,_wC,696,499657,_wB,109009,696]⟩,⟨[Af0,Wy,PG,ME,KS,lE,TJ,_rZ,ZL,_rR,AYK,NH,WM,Me],[5,-2352090,45590,354877,187575,1249401,1864051,584412,1028555,630739,881838,297426,881838,771420]⟩,⟨[Af0,Wy,PG,ME,KS,lE,TJ,Nf,UF,ZL,AT5,NH,Me],[1,-176472,9118,62406,_wA,485037,498958,109009,696,_wB,293946,696,_wC]⟩,⟨[Af0,Wy,PG,ME,KS,Ol,Ss,lM,Tt,_rM,_rS,_rR,NH,WM],[36,-22145700,328248,9953470,1350540,7405596,5554224,6471024,6356474,5459175,171943,18306374,37584,6356474]⟩,⟨[Af0,Wy,PG,ME,KS,lE,WE,Tt,_rM,_rS,_rR,NH,WM,Me],[36,-3667200,328248,9953470,1350540,916800,7405596,6356474,5459175,171943,18306374,37584,6356474,5554224]⟩,⟨[Af0,Wy,A08,QH,PG,KS,Ol,_rU,Ss,_rE,Nf,lM,Tt,NH,WM],[7,-25943437,3615012,1685200,63826,262605,1439977,1807506,1079988,2117170,11685,5286152,3183063,1065893,3183063]⟩,⟨[Af0,QH,BPW,PG,ME,KS,Rj,WE,Tt,_rM,_rS,NH,WM,Me],[4,2152886,305600,36472,1190830,150060,152800,822844,621386,606575,2127,4176,621386,617136]⟩,⟨[Af0,Wy,QH,PG,ME,KS,Ol,lE,TJ,ATd,Tt,NH,WM,Me],[5,-3796059,1453583,45590,766299,187575,1028555,1455112,1041207,995834,1498971,503137,1498971,771420]⟩,⟨[Af0,Wy,QH,BPW,(_t OK (_k 42)),PG,KS,Ol,Rj,Ss,Nf,AT6,Tt,NH,WM],[7,3130399,6971352,6957292,2643076,63826,262605,1439977,3478646,1079988,11685,525906,539987,1065893,539987]⟩,⟨[Af0,Wy,QH,BPW,(_l (_k 42) OK),PG,ME,KS,Ol,Rj,_rE,Tt,RY,WM,Me],[1,977126,689353,380790,156371,9118,455142,_wA,_wB,190395,154283,154283,610751,154283,_wC]⟩,⟨[Af0,Wy,A08,(_l (_k 42) OK),PG,KS,Ol,_rU,lE,_rE,Nf,Tt,Adn,NH,Me],[7,-7326629,6985412,842600,63826,262605,1439977,3492706,5891364,2959770,11685,4025663,4025663,1065893,1079988]⟩,⟨[Af0,Wy,PG,ME,KS,Ol,TJ,Ss,_rE,lM,Tt,_rR,NH,WM],[5,-8718851,45590,766299,187575,1028555,1041207,771420,995834,2226532,1498971,1453583,503137,1498971]⟩,⟨[Af0,Wy,BT2,PG,ME,KS,Rj,TJ,_rE,WE,Tt,_rR,NH,WM,Me],[3,1532390,1455112,27354,896313,112545,727556,1206769,306478,617133,462849,1017661,156371,462849,462852]⟩,⟨[Af0,Wy,PG,ME,KS,Ol,lE,TJ,ATd,Tt,_rR,NH,WM,Me],[5,-3796059,45590,766299,187575,1028555,1455112,1041207,995834,1498971,1453583,503137,1498971,771420]⟩,⟨[Af0,Wy,PG,ME,KS,Ol,TJ,lM,Ss,_rE,Tt,_rR,NH,WM],[5,-8718851,45590,766299,187575,1028555,1041207,2226532,771420,995834,1498971,1453583,503137,1498971]⟩,⟨[Af0,Wy,BT2,PG,ME,KS,Ol,Rj,TJ,_rK,Ss,AT6,_rR,NH],[1,1436495,999314,9118,453054,_wA,_wB,499657,607967,154282,_wC,696,390648,696]⟩,⟨[Af0,Qi,Wy,_r1,KS,Ol,Ss,AZI,Nf,Tt,_rM,_rR,WM,Me],[1,9118,-171273,359260,_wA,_wB,74576,75032,56015,116995,228499,498958,116995,79708]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 18 OK) (_m 8000 OX)) (_m (-8010) OB)) (_m (-4853) Os)) (_m 7283 Qh)) (_m (-9765) QN)) (_m 3236 Rw)) (_m 10001 (_k 0))) (_m 2428 SQ)) (_m 592 QX)) (_m 146 Xw)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 18 OK) (_m 8000 OX)) (_m (-8010) OB)) (_m (-4853) Os)) (_m 7283 Qh)) (_m (-9765) QN)) (_m 3236 Rw)) (_m 10001 (_k 0))) (_m 2428 SQ)) (_m 592 QX)) (_m 146 Xw)))],[1,1]⟩,⟨[AtS,Wy,PG,KS,Oi,_rP,Nf,_rL,WE,Nw,_rQ,NH,Me],[1,-8000,146,592,4853,9806,2541,8000,3236,8010,4406,1806,2428]⟩,⟨[AtS,Qi,Wy,Yy,ME,KS,Rj,Oi,XA,Nf,Z8,WE,Nw,Me],[1,146,-1186,14832,10752,592,7416,4853,1770,9765,1186,3236,594,2428]⟩,⟨[AtS,PG,ME,KS,Oi,RY,XV,UF,WE,Nw,NH,Me],[1,146,7265,592,4853,9741,8006,6,3236,8010,6,2428]⟩,⟨[AtS,Yy,PG,ME,KS,Rj,Oi,RY,_rX,UF,WE,NH,Me],[1,16020,146,7265,592,8010,4853,9741,4,6,3236,6,2428]⟩,⟨[AtS,Yy,PG,KS,Rj,Oi,_rY,Nf,_rZ,WE,Nw,NH,Me],[7,44060,1022,4144,22030,33971,51018,163,33970,22652,34040,17048,16996]⟩,⟨[AtS,Yy,PG,ME,KS,Rj,Oi,RY,tS,UF,WE,NH,Me],[1,16020,146,7271,592,8010,4853,9749,6,10,3236,4,2428]⟩,⟨[AtS,_rO,PG,ME,KS,Rj,Oi,XV,tS,Nf,UF,WE,Me],[1,16020,146,17048,592,8010,4853,8,18,9765,18,3236,2428]⟩,⟨[AtS,Wy,PG,KS,Ol,Oi,_rP,Nf,_rL,Nw,_rQ,NH,Me],[1,-4764,146,592,3236,4853,9806,2541,8000,8010,4406,1806,2428]⟩,⟨[AtS,Qi,Wy,ME,KS,Oi,XA,RY,WE,Z8,Nw,vJ,Me],[1,146,-1186,987,592,4853,1770,9765,3236,1186,8010,7416,2428]⟩,⟨[AtS,Qi,Wy,ME,KS,Oi,XV,tS,Nf,WE,Z8,Nw,Me],[1,146,-1186,12522,592,4853,9186,1770,9765,3236,1186,8010,2428]⟩,⟨[AtS,Qi,Wy,ME,KS,Ol,Oi,XA,RY,XV,_rG,Nw,Me],[1,146,-322,987,592,3236,4853,1770,9765,7416,1186,8010,2428]⟩,⟨[AtS,Qi,Wy,Yy,ME,KS,Ol,Rj,Oi,XA,RY,_rX,_rG,Me],[1,146,-322,16020,987,592,3236,8010,4853,1770,9765,594,1186,2428]⟩,⟨[AtS,Qi,Wy,KS,Ol,Oi,XA,RY,_rY,Nf,_rG,Nw,Me],[1,146,-322,592,3236,4853,9186,3336,7416,6429,1186,8010,2428]⟩,⟨[AtS,Qi,Wy,Yy,ME,KS,Ol,Rj,Oi,XA,RY,tS,_rG,Me],[1,146,-322,16020,1581,592,3236,8010,4853,1176,9765,594,1186,2428]⟩]
private theorem _H9:FQ.AXm 0 _L9=true:=by decide+kernel
private theorem _c9 (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx _L9 i).rs:=FQ.AYZ e 0 _L9 _H9 i
private abbrev DGq:List FQ.C:=[⟨[AtS,Qi,Wy,ME,KS,Ol,Oi,XV,tS,Nf,_rG,Nw,Me],[1,146,-322,12522,592,3236,4853,9186,1770,9765,1186,8010,2428]⟩,⟨[AtS,Qi,Wy,ME,Ol,Oi,XA,RY,XV,qW,Z8,Nw,Me],[1,146,-318,987,3236,4853,1770,9765,7416,592,1186,8010,2428]⟩,⟨[AtS,Qi,Wy,Yy,ME,Ol,Rj,Oi,XA,RY,_rX,qW,Z8,Me],[1,146,-318,16020,987,3236,8010,4853,1770,9765,594,592,1186,2428]⟩,⟨[AtS,Qi,Wy,Ol,Oi,XA,RY,_rY,Nf,qW,Z8,Nw,Me],[1,146,-318,3236,4853,9186,3336,7416,6429,592,1186,8010,2428]⟩,⟨[AtS,Qi,Wy,Yy,ME,Ol,Rj,Oi,XA,RY,tS,qW,Z8,Me],[1,146,-318,16020,1581,3236,8010,4853,1176,9765,594,592,1186,2428]⟩,⟨[AtS,Qi,Wy,ME,Ol,Oi,XV,tS,Nf,qW,Z8,Nw,Me],[1,146,-318,12522,3236,4853,9186,1770,9765,592,1186,8010,2428]⟩,⟨[AtS,Qi,Wy,ME,KS,Oi,_rV,Nf,_rL,WE,Nw,NH,Me],[1,146,-8000,8392,592,4853,8006,7405,8000,3236,8010,590,2428]⟩,⟨[AtS,Qi,Wy,ME,KS,Ol,Oi,_rV,Nf,_rL,Nw,NH,Me],[1,146,-4764,8392,592,3236,4853,8006,7405,8000,8010,590,2428]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 18 OK) (_m 8000 OX)) (_m (-8010) OB)) (_m (-4853) Os)) (_m 7283 Qh)) (_m (-9765) QN)) (_m 3236 Rw)) (_m 10001 OB)) (_m 2428 SQ)) (_m 592 QX)) (_m 146 Xw)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 18 OK) (_m 8000 OX)) (_m (-8010) OB)) (_m (-4853) Os)) (_m 7283 Qh)) (_m (-9765) QN)) (_m 3236 Rw)) (_m 10001 OB)) (_m 2428 SQ)) (_m 592 QX)) (_m 146 Xw)))],[1,1]⟩,⟨[AmQ,Qi,Wy,ME,KS,Ol,lE,TJ,Nf,AVN,_rQ,NH,Me],[1,146,-9352,6425,592,3236,3147,1991,5438,8000,18,584,2428]⟩,⟨[AmQ,Wy,PG,ME,KS,TJ,Ss,_rJ,UF,ZL,RY,vJ,NH],[1,-20,146,4029,592,1991,2428,811,6,3236,7750,4770,6]⟩,⟨[AmQ,Wy,PG,ME,KS,TJ,Ss,_rJ,Nf,UF,_r3,XV,NH],[1,-20,146,15015,592,1991,2428,811,7750,6,3236,8006,6]⟩,⟨[AmQ,Qi,Wy,PG,KS,TJ,Ss,_rJ,Nf,UF,ZL,AWM,NH],[59,7009,-282610,1605,34928,117469,143252,47849,345106,354,190924,281430,28390]⟩,⟨[AmQ,Qi,Wy,ME,KS,TJ,_rT,Nf,UF,ZL,lM,vJ,NH],[1,146,-6488,3165,592,1991,2428,5414,6,3236,811,4770,590]⟩,⟨[AmQ,Wy,PG,ME,KS,TJ,lM,_rT,UF,ZL,RY,vJ,NH],[1,-6488,146,4029,592,1991,811,2428,6,3236,7750,4770,6]⟩,⟨[AmQ,Wy,PG,ME,KS,TJ,_rK,Ss,UF,RY,_rW,vJ,NH],[1,-4,146,7265,592,1991,2425,2428,6,7750,3236,8006,6]⟩,⟨[AmQ,Wy,PG,ME,KS,TJ,Ss,_rJ,Nf,UF,ZL,XV,NH],[1,-20,146,11779,592,1991,2428,811,7750,6,3236,4770,6]⟩,⟨[AmQ,Qi,Wy,ME,KS,TJ,lM,_rT,Nf,UF,ZL,XV,NH],[1,146,-6488,3165,592,1991,811,2428,5414,6,3236,4770,590]⟩,⟨[AmQ,Wy,PG,ME,KS,TJ,_rK,Ss,UF,XV,_rW,Nw,NH],[1,-4,146,7265,592,9741,2425,2428,6,8006,3236,7750,6]⟩,⟨[AmQ,Qi,Wy,PG,KS,lE,TJ,Nf,_rZ,ZL,AYK,NH,WM,Me],[59,5101,-462678,3513,34928,242313,117469,150490,112218,190924,168858,77044,168858,143252]⟩,⟨[AmQ,Wy,PG,ME,KS,lE,TJ,Nf,UF,ZL,AT5,NH,Me],[1,-3072,146,7009,592,7923,1991,7750,6,3236,4770,6,2428]⟩,⟨[AmQ,Wy,PG,ME,KS,Ol,TJ,Ss,lM,Tt,_rM,_rS,NH,WM],[3,-31244,438,12027,1776,9708,7723,7284,8761,9768,5366,875,27,9768]⟩,⟨[AmQ,Wy,PG,ME,KS,lE,WE,Tt,_rM,_rS,_rR,NH,WM,Me],[36,-70896,5256,159770,21312,17724,116496,101770,87561,2777,77230,324,101770,87408]⟩,⟨[AmQ,Wy,A08,PG,KS,Ol,_rU,Ss,_rE,Nf,lM,Tt,Nw,NH,WM],[7,-420002,57976,1022,4144,22652,28988,16996,33970,163,85061,51018,15051,17048,51018]⟩,⟨[AmQ,QH,BPW,PG,ME,KS,Rj,TJ,WE,Tt,_rM,NH,WM,Me],[2,5341,2954,292,9677,1184,1477,118,6472,4853,4835,18,4853,4856]⟩,⟨[AmQ,Qi,Wy,PG,KS,Ol,lE,TJ,Nf,ATd,Tt,NH,WM,Me],[295,19033,-3712398,24037,174640,954620,1402489,587345,92306,942938,1417062,550256,1417062,716260]⟩,⟨[AmQ,Qi,Wy,A08,PG,KS,Ol,_rU,lM,Ss,_rE,Tt,RY,NH,WM],[215,6334,-9386728,856130,25056,127280,695740,428065,2057851,522020,858452,1289613,273487,456497,1289613]⟩,⟨[AmQ,Wy,QH,BPW,PG,ME,KS,Ol,Rj,_rK,Ss,AT6,RY,NH],[1,22618,9997,16012,146,7265,592,3236,8006,2425,2428,6,9741,6]⟩,⟨[AmQ,Wy,A08,PG,KS,Ol,_rU,lE,_rE,Nf,Tt,Adn,Nw,NH,Me],[7,-79758,57976,1022,4144,22652,28988,68065,33970,163,51018,51018,15051,17048,16996]⟩,⟨[AmQ,Wy,BT2,PG,ME,KS,Ol,Rj,TJ,Ss,_rE,Nf,Tt,NH,WM],[6,101758,71822,876,37204,3552,19416,35911,47857,14568,4814,889,7275,2461,7275]⟩,⟨[AmQ,Qi,Wy,KS,Ol,Ss,AZI,Nf,Tt,_rM,_rS,_rR,WM,Me],[5,730,-15410,2960,16180,5445,5930,10213,15148,9653,2869,15693,15148,6695]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 OK) (_m 8229 OX)) (_m (-8226) OB)) (_m (-4957) Os)) (_m 8959 Qh)) (_m (-9999) QN)) (_m 3305 Rw)) (_m 10001 (_k 0))) (_m 2480 SQ)) (_m 577 QX)) (_m 144 Xw)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 OK) (_m 8229 OX)) (_m (-8226) OB)) (_m (-4957) Os)) (_m 8959 Qh)) (_m (-9999) QN)) (_m 3305 Rw)) (_m 10001 (_k 0))) (_m 2480 SQ)) (_m 577 QX)) (_m 144 Xw)))],[1,1]⟩]
private theorem FNU:FQ.AXm 0 DGq=true:=by decide+kernel
private theorem AUM (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx DGq i).rs:=FQ.AYZ e 0 DGq FNU i
private abbrev DGr:List FQ.C:=[⟨[Abn,XK,PG,KS,Oi,_rP,Nf,_rL,WE,Nw,_rQ,NH,Me],[5,-41145,720,2885,24785,51873,7083,41145,16525,41130,19694,10728,12400]⟩,⟨[Abn,Qi,XK,Yy,ME,KS,Rj,Oi,XA,Nf,Z8,WE,Nw,Me],[1,144,-1153,15306,12765,577,7653,4957,_wn,PV,_wt,3305,573,2480]⟩,⟨[Abn,Yy,PG,ME,KS,Rj,Oi,XA,_rP,RY,WE,NH,Me],[2,32904,288,17909,1154,16452,9914,6,7,19994,6610,1,4960]⟩,⟨[Abn,_rO,PG,ME,KS,Rj,Oi,_rP,Nf,_rZ,WE,NH,Me],[1,16452,144,18944,577,8226,4957,5,9991,3,3305,2,2480]⟩,⟨[Abn,Qi,XK,ME,KS,Oi,_rV,Nf,_rL,WE,Nw,NH,Me],[3,432,-24687,31379,1731,14871,24688,23081,24687,9915,24678,_wn,7440]⟩,⟨[Abn,Yy,PG,ME,KS,Rj,Oi,_rV,RY,WE,vJ,NH,Me],[3,49356,432,26874,1731,24678,14871,1,_wz,9915,9,1,7440]⟩,⟨[Abn,_rO,PG,ME,KS,Rj,Oi,XV,tS,Nf,UF,WE,Me],[1,16452,144,18958,577,8226,4957,4,1,PV,1,3305,2480]⟩,⟨[Abn,XK,PG,KS,Ol,Oi,_rP,Nf,_rL,Nw,_rQ,NH,Me],[5,-24620,720,2885,16525,24785,51873,7083,41145,41130,19694,10728,12400]⟩,⟨[Abn,Qi,XK,ME,KS,Ol,Oi,_rV,Nf,_rL,Nw,NH,Me],[3,432,-14772,31379,1731,9915,14871,24688,23081,24687,24678,_wn,7440]⟩,⟨[Abn,Qi,XK,ME,KS,Oi,XA,Nf,WE,Z8,Nw,vJ,Me],[1,144,-1153,12765,577,4957,_wn,PV,3305,_wt,8226,7653,2480]⟩,⟨[XK,_rL,Z8],[-2,1,1]⟩,⟨[Abn,Qi,XK,ME,KS,Ol,Oi,XA,RY,XV,_rG,Nw,Me],[1,144,-154,2766,577,3305,4957,_wn,PV,7653,_wt,8226,2480]⟩,⟨[Abn,Qi,XK,Yy,ME,KS,Ol,Rj,Oi,XA,RY,_rX,_rG,Me],[1,144,-154,16452,2766,577,3305,8226,4957,_wn,PV,573,_wt,2480]⟩,⟨[Abn,Qi,XK,KS,Ol,Oi,XA,RY,_rY,Nf,_rG,Nw,Me],[1,144,-154,577,3305,4957,9382,5112,7653,4887,_wt,8226,2480]⟩,⟨[Abn,Qi,XK,Yy,ME,KS,Ol,Rj,Oi,XA,RY,tS,_rG,Me],[1,144,-154,16452,3339,577,3305,8226,4957,1156,PV,573,_wt,2480]⟩,⟨[Abn,Qi,XK,ME,KS,Ol,Oi,XV,tS,Nf,_rG,Nw,Me],[1,144,-154,14494,577,3305,4957,9382,_wn,PV,_wt,8226,2480]⟩,⟨[Abn,Qi,XK,ME,Ol,Oi,XA,RY,XV,qW,Z8,Nw,Me],[1,144,-156,2766,3305,4957,_wn,PV,7653,577,_wt,8226,2480]⟩,⟨[Abn,Qi,XK,Yy,ME,Ol,Rj,Oi,XA,RY,_rX,qW,Z8,Me],[1,144,-156,16452,2766,3305,8226,4957,_wn,PV,573,577,_wt,2480]⟩,⟨[Abn,Qi,XK,Ol,Oi,XA,RY,_rY,Nf,qW,Z8,Nw,Me],[1,144,-156,3305,4957,9382,5112,7653,4887,577,_wt,8226,2480]⟩,⟨[Abn,Qi,XK,Yy,ME,Ol,Rj,Oi,XA,RY,tS,qW,Z8,Me],[1,144,-156,16452,3339,3305,8226,4957,1156,PV,573,577,_wt,2480]⟩,⟨[Abn,Qi,XK,ME,Ol,Oi,XV,tS,Nf,qW,Z8,Nw,Me],[1,144,-156,14494,3305,4957,9382,_wn,PV,577,_wt,8226,2480]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 OK) (_m 8229 OX)) (_m (-8226) OB)) (_m (-4957) Os)) (_m 8959 Qh)) (_m (-9999) QN)) (_m 3305 Rw)) (_m 10001 OB)) (_m 2480 SQ)) (_m 577 QX)) (_m 144 Xw)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 OK) (_m 8229 OX)) (_m (-8226) OB)) (_m (-4957) Os)) (_m 8959 Qh)) (_m (-9999) QN)) (_m 3305 Rw)) (_m 10001 OB)) (_m 2480 SQ)) (_m 577 QX)) (_m 144 Xw)))],[1,1]⟩,⟨[AUj,Qi,XK,ME,KS,Ol,lE,TJ,Nf,AVN,_rQ,NH,Me],[1,144,-9783,8686,577,3305,3272,1775,5920,8229,1,576,2480]⟩,⟨[AUj,XK,PG,ME,KS,TJ,Ss,_rJ,UF,ZL,RY,vJ,NH],[3,-48,432,16959,1731,5325,7440,2484,1,9915,24668,14773,1]⟩,⟨[AUj,XK,PG,ME,KS,TJ,Ss,_rJ,UF,ZL,XV,Nw,NH],[3,-48,432,16959,1731,_wz,7440,2484,1,9915,14773,24668,1]⟩,⟨[XK,_rK,lM],[-4,1,1]⟩,⟨[AUj,Qi,XK,ME,KS,TJ,_rT,Nf,UF,ZL,lM,vJ,NH],[3,432,-19872,16139,1731,5325,7440,17756,1,9915,2484,14773,_wn]⟩,⟨[XK,lM,_rK],[-4,1,1]⟩,⟨[AUj,Qi,XK,PG,KS,TJ,lM,_rT,UF,ZL,RY,vJ,NH],[129,16959,-854496,1617,74433,228975,106812,319920,43,426345,789380,635239,67879]⟩,⟨[AUj,XK,PG,ME,KS,TJ,_rK,Ss,UF,RY,_rW,vJ,NH],[3,-6,432,26874,1731,5325,7431,7440,1,24668,9915,24688,1]⟩,⟨[AUj,XK,PG,ME,KS,TJ,Ss,_rJ,Nf,UF,ZL,XV,NH],[3,-48,432,41627,1731,5325,7440,2484,24668,1,9915,14773,1]⟩,⟨[AUj,Qi,XK,ME,KS,TJ,lM,_rT,Nf,UF,ZL,XV,NH],[3,432,-19872,16139,1731,5325,2484,7440,17756,1,9915,14773,_wn]⟩]
private theorem FNV:FQ.AXm 0 DGr=true:=by decide+kernel
private theorem AOc (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx DGr i).rs:=FQ.AYZ e 0 DGr FNV i
private abbrev DGs:List FQ.C:=[⟨[AUj,XK,PG,ME,KS,TJ,_rK,Ss,UF,XV,_rW,Nw,NH],[3,-6,432,26874,1731,_wz,7431,7440,1,24688,9915,24668,1]⟩,⟨[AUj,Qi,XK,PG,KS,lE,TJ,Nf,_rZ,ZL,AYK,NH,WM,Me],[295,34908,-2408675,7572,170215,1255874,523625,705016,580973,974975,871607,430266,871607,731600]⟩,⟨[AUj,Qi,XK,ME,KS,lE,TJ,Nf,UF,ZL,AT5,NH,Me],[3,432,-9722,1366,1731,24590,5325,17756,1,9915,14773,_wn,7440]⟩,⟨[AUj,XK,PG,ME,KS,Ol,TJ,Ss,lM,Tt,_rM,_rS,NH,WM],[30,-325570,4320,169944,17310,99150,69746,74400,90290,98796,57541,8248,15,98796]⟩,⟨[AUj,XK,PG,ME,KS,lE,WE,Tt,_rM,_rS,_rR,NH,WM,Me],[36,-76272,5184,217882,20772,19068,118980,104606,89973,2923,69746,18,104606,89280]⟩,⟨[AUj,XK,BAE,PG,_r1,KS,Ol,_rU,lE,_rE,Tt,Nw,NH,WM,Me],[3,-56018,40204,432,5839,1731,9915,20102,38877,17915,26874,14777,8959,26874,7440]⟩,⟨[AUj,Qi,XK,PG,KS,Ol,TJ,Ss,_rE,Nf,lM,Tt,NH,WM],[295,28298,-8703562,14182,170215,974975,523625,731600,970963,30796,2182469,1456592,598821,1456592]⟩,⟨[AUj,BD6,PG,ME,KS,Rj,TJ,WE,Tt,_rM,_rR,NH,WM,Me],[2,3178,288,12959,1154,1589,170,6610,4957,4956,4969,1,4957,4960]⟩,⟨[AUj,Qi,XK,PG,KS,Ol,lE,TJ,Nf,ATd,Tt,NH,WM,Me],[295,28298,-3857538,14182,170215,974975,1450869,523625,30796,970963,1456592,598821,1456592,731600]⟩,⟨[AUj,Qi,XK,PG,KS,Ol,TJ,lM,Ss,_rE,Nf,Tt,NH,WM],[295,28298,-8703562,14182,170215,974975,523625,2182469,731600,970963,30796,1456592,598821,1456592]⟩,⟨[AUj,XK,BD6,PG,ME,KS,Ol,Rj,TJ,_rK,Ss,AT6,_rR,NH],[3,69394,49376,432,26874,1731,9915,24688,_wz,7431,7440,1,20,1]⟩,⟨[AUj,Qi,XK,KS,Ol,Ss,AZI,Nf,Tt,_rM,_rS,_rR,WM,Me],[30,4320,-91240,17310,99150,30230,34590,406,83386,74891,12073,77396,83386,44170]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 0 OK) (_m 82344 OX)) (_m (-82344) OB)) (_m (-48957) Os)) (_m 97943 Qh)) (_m (-100000) QN)) (_m 32638 Rw)) (_m 0 (_k 0))) (_m 24479 SQ)) (_m 5692 QX)) (_m 1423 Xw)) (_k 0)),BkY],[1,1]⟩,⟨[_r4,XK,PG,KS,Oi,_rP,Nf,_rL,WE,Nw,_rQ,NH,Me],[5,-411720,7115,28460,244785,527319,37604,411720,163190,411720,180522,115599,122395]⟩,⟨[_r4,Qi,XK,ME,KS,Oi,XA,_rP,Nf,Z8,WE,Nw,Me],[1,1423,-11384,60102,ZD,48957,93728,76652,_wJ,11384,_wx,_ww,_wy]⟩,⟨[_r4,Yy,PG,ME,KS,Rj,Oi,RY,WE,Me],[1,164688,1423,97943,ZD,_ww,48957,_wJ,_wx,_wy]⟩,⟨[_r4,_rO,PG,ME,KS,Rj,Oi,Nf,WE,Me],[1,164688,1423,197943,ZD,_ww,48957,_wJ,_wx,_wy]⟩,⟨[_r4,Qi,XK,ME,KS,Oi,_rV,Nf,_rL,WE,Nw,NH,Me],[1,1423,-82344,113986,ZD,48957,_ww,77232,_ww,_wx,_ww,ZD,_wy]⟩,⟨[_r4,Qi,XK,ME,KS,Oi,XA,Nf,Z8,WE,Nw,vJ,Me],[1,1423,-11384,136754,ZD,48957,17076,_wJ,11384,_wx,_ww,76652,_wy]⟩,⟨[_r4,XK,PG,KS,Ol,Oi,_rP,Nf,_rL,Nw,_rQ,NH,Me],[5,-248530,7115,28460,163190,244785,527319,37604,411720,411720,180522,115599,122395]⟩,⟨[_r4,Qi,XK,ME,KS,Ol,Oi,_rV,Nf,_rL,Nw,NH,Me],[1,1423,-49706,113986,ZD,_wx,48957,_ww,77232,_ww,_ww,ZD,_wy]⟩,⟨[_r4,Qi,XK,ME,KS,Oi,XA,Nf,WE,Z8,Nw,vJ,Me],[1,1423,-11384,136754,ZD,48957,17076,_wJ,_wx,11384,_ww,76652,_wy]⟩,⟨[_r4,Qi,XK,ME,KS,Ol,Oi,XA,RY,XV,_rG,Nw,Me],[1,1423,-1514,36754,ZD,_wx,48957,17076,_wJ,76652,11384,_ww,_wy]⟩,⟨[_r4,Qi,XK,ME,KS,Ol,Oi,XV,tS,Nf,_rG,Nw,Me],[1,1423,-1514,153830,ZD,_wx,48957,93728,17076,_wJ,11384,_ww,_wy]⟩,⟨[_r4,Qi,XK,Yy,ME,KS,Ol,Rj,Oi,XA,RY,_rX,_rG,Me],[1,1423,-1514,164688,36754,ZD,_wx,_ww,48957,17076,_wJ,ZD,11384,_wy]⟩,⟨[_r4,Qi,XK,KS,Ol,Oi,XA,RY,_rY,Nf,_rG,Nw,Me],[1,1423,-1514,ZD,_wx,48957,93728,60102,76652,39898,11384,_ww,_wy]⟩,⟨[_r4,Qi,XK,Yy,ME,KS,Ol,Rj,Oi,XA,RY,tS,_rG,Me],[1,1423,-1514,164688,42446,ZD,_wx,_ww,48957,11384,_wJ,ZD,11384,_wy]⟩,⟨[_r4,Qi,XK,ME,Ol,Oi,XA,RY,XV,qW,Z8,Nw,Me],[1,1423,-1514,36754,_wx,48957,17076,_wJ,76652,ZD,11384,_ww,_wy]⟩,⟨[_r4,Qi,XK,ME,Ol,Oi,XV,tS,Nf,qW,Z8,Nw,Me],[1,1423,-1514,153830,_wx,48957,93728,17076,_wJ,ZD,11384,_ww,_wy]⟩,⟨[_r4,Qi,XK,Yy,ME,Ol,Rj,Oi,XA,RY,_rX,qW,Z8,Me],[1,1423,-1514,164688,36754,_wx,_ww,48957,17076,_wJ,ZD,ZD,11384,_wy]⟩,⟨[_r4,Qi,XK,Ol,Oi,XA,RY,_rY,Nf,qW,Z8,Nw,Me],[1,1423,-1514,_wx,48957,93728,60102,76652,39898,ZD,11384,_ww,_wy]⟩,⟨[_r4,Qi,XK,Yy,ME,Ol,Rj,Oi,XA,RY,tS,qW,Z8,Me],[1,1423,-1514,164688,42446,_wx,_ww,48957,11384,_wJ,ZD,ZD,11384,_wy]⟩]
private theorem FNW:FQ.AXm 0 DGs=true:=by decide+kernel
private theorem ASA (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx DGs i).rs:=FQ.AYZ e 0 DGs FNW i
private abbrev DGt:List FQ.C:=[⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 0 OK) (_m 82344 OX)) (_m (-82344) OB)) (_m (-48957) Os)) (_m 97943 Qh)) (_m (-100000) QN)) (_m 32638 Rw)) (_m 0 OB)) (_m 24479 SQ)) (_m 5692 QX)) (_m 1423 Xw)) (_k 0)),BkY],[1,1]⟩,⟨[_r4,Qi,XK,ME,KS,Ol,lE,Nf,AVN,Nw,NH,Me],[1,1423,-100910,113986,ZD,_wx,33387,77232,_ww,_ww,ZD,_wy]⟩,⟨[_r4,XK,Yy,PG,ME,KS,Rj,Ss,_rJ,_r3,RY],[1,-4,164688,1423,97943,ZD,_ww,_wy,8160,_wx,_wJ]⟩,⟨[_r4,XK,PG,ME,KS,Ss,_rJ,ZL,AWM,RY,Nw],[1,-49710,1423,15599,ZD,_wy,8160,_wx,49706,_wJ,_ww]⟩,⟨[_r4,XK,_rO,PG,ME,KS,Rj,Ss,_rJ,Nf,_r3],[1,-4,164688,1423,197943,ZD,_ww,_wy,8160,_wJ,_wx]⟩,⟨[_r4,Qi,XK,ME,KS,Ss,_rJ,Nf,ZL,AWM,Nw,NH],[1,1423,-49710,31642,ZD,_wy,8160,77232,_wx,49706,_ww,ZD]⟩,⟨[_r4,Qi,XK,ME,KS,TJ,_rT,ZL,lM,Nw,vJ,NH],[1,1423,-65280,4116,ZD,77232,_wy,_wx,8160,159576,49706,ZD]⟩,⟨[_r4,Qi,XK,ME,KS,lM,_rT,ZL,RY,Nw,vJ,NH],[1,1423,-65280,4116,ZD,8160,_wy,_wx,77232,_ww,49706,ZD]⟩,⟨[_r4,Yy,PG,ME,KS,Rj,_rK,Ss,RY,_rW],[1,164688,1423,97943,ZD,_ww,24478,_wy,_wJ,_wx]⟩,⟨[_r4,XK,_rO,PG,ME,KS,Rj,TJ,Ss,_rJ,_r3,Nw],[1,-4,164688,1423,97943,ZD,_ww,_wJ,_wy,8160,_wx,_wJ]⟩,⟨[_r4,Qi,XK,ME,KS,lM,_rT,Nf,ZL,XV,Nw,NH],[1,1423,-65280,81348,ZD,8160,_wy,77232,_wx,49706,_ww,ZD]⟩,⟨[_r4,_rO,PG,ME,KS,Rj,TJ,_rK,Ss,_rW,Nw],[1,164688,1423,97943,ZD,_ww,_wJ,24478,_wy,_wx,_wJ]⟩,⟨[_r4,Qi,XK,KS,lE,TJ,Nf,_rZ,ZL,AYK,Nw,NH,WM,Me],[5,7115,-419210,28460,216641,58798,128538,99412,163190,149118,470518,78166,149118,122395]⟩,⟨[_r4,Qi,XK,KS,lE,TJ,Nf,ZL,AT5,Nw,NH,Me],[1,1423,-34136,ZD,83093,31642,45590,_wx,49706,113986,ZD,_wy]⟩,⟨[_r4,XK,PG,ME,KS,Ol,Ss,lM,Tt,_rM,_rS,Nw,WM],[1,-112790,1423,68863,ZD,_wx,_wy,30418,29080,25000,816,80712,29080]⟩,⟨[_r4,XK,PG,ME,KS,lE,WE,Tt,_rM,_rS,Nw,WM,Me],[1,-23756,1423,68863,ZD,5939,_wx,29080,25000,816,80712,29080,_wy]⟩,⟨[_r4,Qi,XK,PG,KS,Ol,Ss,_rE,lM,Tt,RY,Nw,NH,WM],[215,242683,-64378826,63262,1223780,7017170,5262985,7081584,15981982,10622376,3453904,17703960,4511524,10622376]⟩,⟨[_r4,Qi,XK,PG,KS,Ol,lE,ATd,Tt,RY,Nw,NH,WM,Me],[215,242683,-28777234,63262,1223780,7017170,10718997,7081584,10622376,3453904,17703960,4511524,10622376,5262985]⟩,⟨[_r4,XK,BAE,PG,_r1,KS,Ol,_rU,lE,_rE,Tt,Nw,NH,WM,Me],[3,-685804,485366,4269,91772,17076,97914,242683,440787,195886,293829,489715,97943,293829,73437]⟩,⟨[_r4,XK,BD6,PG,ME,KS,Ol,Rj,Ss,_rE,Tt,RY,Nw,NH,WM],[3,514052,371674,4269,257112,17076,97914,185837,73437,24478,36717,251044,61195,12239,36717]⟩,⟨[_r4,XK,PG,ME,KS,Ol,lE,_rE,Nf,Tt,Adn,Nw,NH,Me],[5,-10486,7115,413307,28460,163190,249279,164688,170624,247032,247032,411720,_ww,122395]⟩,⟨[_r4,Qi,XK,ME,KS,Ol,Ss,AZI,Tt,_rM,_rS,Nw,WM,Me],[9,12807,-295734,80450,51228,293742,83157,102456,250336,225000,35804,669488,250336,137154]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 OK) (_m 8215 OX)) (_m (-8212) OB)) (_m (-4949) Os)) (_m 7502 Qh)) (_m (-9999) QN)) (_m 3300 Rw)) (_m 10001 (_k 0))) (_m 2476 SQ)) (_m 563 QX)) (_m 141 Xw)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 OK) (_m 8215 OX)) (_m (-8212) OB)) (_m (-4949) Os)) (_m 7502 Qh)) (_m (-9999) QN)) (_m 3300 Rw)) (_m 10001 (_k 0))) (_m 2476 SQ)) (_m 563 QX)) (_m 141 Xw)))],[1,1]⟩,⟨[AtR,_rH,PG,KS,Oi,_rP,Nf,_rL,WE,Nw,_rQ,NH,Me],[1,-8215,141,563,vV,10072,2571,8215,ZX,_wq,4502,1857,jZ]⟩,⟨[AtR,Qi,_rH,ME,KS,Oi,XA,Nf,Z8,WE,Nw,vJ,Me],[1,141,-1129,11437,563,vV,1693,PV,jH,ZX,_wq,7651,jZ]⟩,⟨[AtR,Yy,PG,ME,KS,Rj,Oi,XA,_rP,RY,WE,NH,Me],[2,32848,282,14995,1126,16424,9898,6,7,19994,6600,1,4952]⟩,⟨[AtR,_rO,PG,ME,KS,Rj,Oi,_rP,Nf,_rZ,WE,NH,Me],[1,16424,141,17487,563,_wq,vV,5,9991,3,ZX,2,jZ]⟩,⟨[AtR,Qi,_rH,ME,KS,Oi,_rV,Nf,_rL,WE,Nw,NH,Me],[3,423,-24645,27539,1689,14847,24646,23225,24645,_wj,24636,1693,7428]⟩,⟨[AtR,Yy,PG,ME,KS,Rj,Oi,_rV,RY,WE,vJ,NH,Me],[3,49272,423,22503,1689,24636,14847,1,_wz,_wj,9,1,7428]⟩,⟨[AtR,_rO,PG,ME,KS,Rj,Oi,XV,tS,Nf,UF,WE,Me],[1,16424,141,17501,563,_wq,vV,4,1,PV,1,ZX,jZ]⟩,⟨[AtR,_rH,PG,KS,Ol,Oi,_rP,Nf,_rL,Nw,_rQ,NH,Me],[1,-4915,141,563,ZX,vV,10072,2571,8215,_wq,4502,1857,jZ]⟩,⟨[AtR,Qi,_rH,ME,KS,Ol,Oi,_rV,Nf,_rL,Nw,NH,Me],[3,423,-14745,27539,1689,_wj,14847,24646,23225,24645,24636,1693,7428]⟩]
private theorem FNX:FQ.AXm 0 DGt=true:=by decide+kernel
private theorem AQJ (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx DGt i).rs:=FQ.AYZ e 0 DGt FNX i
private abbrev DGu:List FQ.C:=[⟨[AtR,Qi,_rH,ME,KS,Oi,XA,Nf,WE,Z8,Nw,vJ,Me],[1,141,-1129,11437,563,vV,1693,PV,ZX,jH,_wq,7651,jZ]⟩,⟨[_rH,_rL,Z8],[-2,1,1]⟩,⟨[AtR,Qi,_rH,Yy,ME,KS,Ol,Rj,Oi,XA,RY,_rG,Nw,Me],[1,141,-87,15302,1438,563,ZX,7651,vV,1693,PV,jH,561,jZ]⟩,⟨[AtR,Qi,_rH,ME,KS,Ol,Oi,XV,tS,Nf,_rG,Nw,Me],[1,141,-87,13130,563,ZX,vV,9344,1693,PV,jH,_wq,jZ]⟩,⟨[AtR,Qi,_rH,ME,Ol,Oi,XA,RY,XV,qW,Z8,Nw,Me],[1,141,-81,1438,ZX,vV,1693,PV,7651,563,jH,_wq,jZ]⟩,⟨[AtR,Qi,_rH,Yy,ME,Ol,Rj,Oi,XA,RY,_rX,qW,Z8,Me],[1,141,-81,16424,1438,ZX,_wq,vV,1693,PV,561,563,jH,jZ]⟩,⟨[AtR,Qi,_rH,Ol,Oi,XA,RY,_rY,Nf,qW,Z8,Nw,Me],[1,141,-81,ZX,vV,9344,3786,7651,6213,563,jH,_wq,jZ]⟩,⟨[AtR,Qi,_rH,Yy,ME,Ol,Rj,Oi,XA,RY,tS,qW,Z8,Me],[1,141,-81,16424,1999,ZX,_wq,vV,1132,PV,561,563,jH,jZ]⟩,⟨[AtR,Qi,_rH,ME,Ol,Oi,XV,tS,Nf,qW,Z8,Nw,Me],[1,141,-81,13130,ZX,vV,9344,1693,PV,563,jH,_wq,jZ]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 OK) (_m 8215 OX)) (_m (-8212) OB)) (_m (-4949) Os)) (_m 7502 Qh)) (_m (-9999) QN)) (_m 3300 Rw)) (_m 10001 OB)) (_m 2476 SQ)) (_m 563 QX)) (_m 141 Xw)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 OK) (_m 8215 OX)) (_m (-8212) OB)) (_m (-4949) Os)) (_m 7502 Qh)) (_m (-9999) QN)) (_m 3300 Rw)) (_m 10001 OB)) (_m 2476 SQ)) (_m 563 QX)) (_m 141 Xw)))],[1,1]⟩,⟨[Amu,Qi,_rH,ME,KS,Ol,lE,TJ,Nf,AVN,_rQ,NH,Me],[1,141,-9764,7392,563,ZX,3266,1789,5954,8215,1,564,jZ]⟩,⟨[Amu,_rH,PG,ME,KS,TJ,Ss,_rJ,UF,ZL,RY,vJ,NH],[3,-60,423,12603,1689,5367,7428,2481,1,_wj,24626,14746,1]⟩,⟨[Amu,_rH,PG,ME,KS,TJ,Ss,_rJ,Nf,UF,_r3,XV,NH],[3,-60,423,47129,1689,5367,7428,2481,24626,1,_wj,24646,1]⟩,⟨[Amu,Qi,_rH,PG,KS,TJ,Ss,_rJ,Nf,UF,ZL,AWM,NH],[177,22483,-873554,2474,99651,316653,438252,146379,1093206,59,584100,870014,89991]⟩,⟨[_rH,_rK,lM],[-4,1,1]⟩,⟨[Amu,Qi,_rH,ME,KS,TJ,_rT,Nf,UF,ZL,lM,vJ,NH],[3,423,-19848,12272,1689,5367,7428,17858,1,_wj,2481,14746,1693]⟩,⟨[_rH,lM,_rK],[-4,1,1]⟩,⟨[Amu,Qi,_rH,PG,KS,TJ,lM,_rT,UF,ZL,RY,vJ,NH],[129,12603,-853464,5586,72627,230781,106683,319404,43,425700,857270,634078,50455]⟩,⟨[Amu,_rH,PG,ME,KS,TJ,_rK,Ss,UF,RY,_rW,vJ,NH],[3,-12,423,22503,1689,5367,7419,7428,1,24626,_wj,24646,1]⟩,⟨[Amu,_rH,PG,ME,KS,TJ,Ss,_rJ,Nf,UF,ZL,XV,NH],[3,-60,423,37229,1689,5367,7428,2481,24626,1,_wj,14746,1]⟩,⟨[Amu,Qi,_rH,ME,KS,TJ,lM,_rT,Nf,UF,ZL,XV,NH],[3,423,-19848,12272,1689,5367,2481,7428,17858,1,_wj,14746,1693]⟩,⟨[Amu,_rH,PG,ME,KS,TJ,_rK,Ss,UF,XV,_rW,Nw,NH],[3,-12,423,22503,1689,_wz,7419,7428,1,24646,_wj,24626,1]⟩,⟨[Amu,Qi,_rH,PG,KS,lE,TJ,Nf,_rZ,ZL,AYK,NH,WM,Me],[295,27641,-2404250,13954,166085,1253573,527755,819282,579911,973500,870014,400667,870014,730420]⟩,⟨[Amu,Qi,_rH,PG,KS,lE,TJ,Nf,UF,ZL,AT5,NH,Me],[177,22483,-572536,2474,99651,1448155,316653,1093206,59,584100,870014,89991,438252]⟩,⟨[Amu,_rH,PG,ME,KS,Ol,TJ,Ss,lM,Tt,_rM,_rS,NH,WM],[30,-324920,4230,126402,16890,99000,70138,74280,90130,98628,57443,8234,15,98628]⟩,⟨[Amu,_rH,PG,ME,KS,lE,TJ,WE,Tt,_rM,_rS,NH,WM,Me],[30,-63400,4230,126402,16890,15850,70138,99000,98628,57443,8234,15,98628,74280]⟩,⟨[_rH,BgA,BSX,_r1,_rU,lE,_rE,Tt,Nw,NH,WM],[-14,10,3,4,5,6,2,3,5,1,3]⟩,⟨[_rH,BgA,Afa,_r1,_rU,lE,_rE,Nf,Tt,NH,WM],[-14,10,5,7,5,6,2,3,3,1,3]⟩,⟨[Amu,Qi,_rH,BgA,PG,KS,Ol,_rU,Ss,_rE,lM,Tt,Nw,NH,WM],[124,11,-7685274,1061434,17473,69812,409200,530717,307024,619726,1552650,929651,308881,309969,929651]⟩,⟨[Amu,_rH,_r8,QH,PG,KS,lE,WE,Tt,_rM,_rS,NH,WM,Me],[36,-76080,165710,70138,5076,20268,19020,118800,104326,89973,2867,18,104326,89136]⟩,⟨[Amu,Qi,_rH,PG,KS,Ol,lE,TJ,Nf,ATd,Tt,NH,WM,Me],[295,21041,-3850281,20554,166085,973500,1448273,527755,146082,969311,1454114,568967,1454114,730420]⟩,⟨[_rH,(_t lA (_k 89)),_r1,_rU,lE,_rE,Nf,Tt,Nw,NH,WM],[-14,10,7,5,6,2,3,3,5,1,3]⟩]
private theorem FNY:FQ.AXm 0 DGu=true:=by decide+kernel
private theorem APV (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx DGu i).rs:=FQ.AYZ e 0 DGu FNY i
private abbrev DGv:List FQ.C:=[⟨[Amu,_rH,_r8,QH,BSY,PG,KS,Ol,Rj,Ss,_rE,Nf,Tt,NH,WM],[2,34648,29227,15887,24618,282,1126,6600,12309,4952,1648,16698,2473,825,2473]⟩,⟨[Amu,Qi,_rH,PG,KS,Ol,TJ,Ss,_rE,Nf,lM,Tt,NH,WM],[295,21041,-8687809,20554,166085,973500,527755,730420,969311,146082,2178693,1454114,568967,1454114]⟩,⟨[Amu,(_l (_k 90) lA),PG,ME,KS,Rj,TJ,WE,Tt,_rM,_rS,NH,WM,Me],[20,31700,2820,90608,11260,15850,61552,66000,59412,34597,4961,10,59412,49520]⟩,⟨[Amu,Qi,_rH,PG,KS,Ol,TJ,lM,Ss,_rE,Nf,Tt,NH,WM],[295,21041,-8687809,20554,166085,973500,527755,2178693,730420,969311,146082,1454114,568967,1454114]⟩,⟨[Amu,_rH,(_l (_k 90) lA),PG,ME,KS,Ol,Rj,TJ,_rK,Ss,AT6,_rR,NH],[3,69283,49292,423,22503,1689,_wj,24646,_wz,7419,7428,1,20,1]⟩,⟨[Amu,Qi,_rH,KS,Ol,Ss,AZI,Nf,Tt,_rM,_rS,_rR,WM,Me],[2,282,-5906,1126,6600,1954,2258,3202,6078,4199,1053,5684,6078,2998]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 OK) (_m 8158 OX)) (_m (-8155) OB)) (_m (-4904) Os)) (_m 10002 Qh)) (_m (-9900) QN)) (_m 3270 Rw)) (_m 10001 (_k 0))) (_m 2453 SQ)) (_m 552 QX)) (_m 138 Xw)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 OK) (_m 8158 OX)) (_m (-8155) OB)) (_m (-4904) Os)) (_m 10002 Qh)) (_m (-9900) QN)) (_m 3270 Rw)) (_m 10001 (_k 0))) (_m 2453 SQ)) (_m 552 QX)) (_m 138 Xw)))],[1,1]⟩,⟨[BLO,yX,PG,KS,Oi,_rP,Nf,_rL,WE,Nw,_rQ,NH,Me],[5,-40790,690,2760,24520,52533,2528,40790,16350,40775,17309,11743,12265]⟩,⟨[BLO,Qi,yX,ME,KS,Oi,XA,Nf,Z8,WE,Nw,vJ,Me],[1,138,-1105,13967,552,4904,1657,_wj,1105,3270,8155,7606,2453]⟩,⟨[BLO,Yy,PG,ME,KS,Rj,Oi,XA,_rP,RY,WE,NH,Me],[2,32620,276,19995,1104,16310,9808,6,7,19796,6540,1,4906]⟩,⟨[BLO,_rO,PG,ME,KS,Rj,Oi,_rP,Nf,_rZ,WE,NH,Me],[1,16310,138,19888,552,8155,4904,5,9892,3,3270,2,2453]⟩,⟨[BLO,Qi,yX,ME,KS,Oi,_rV,Nf,_rL,WE,Nw,NH,Me],[3,414,-24474,35273,1656,14712,24475,23072,24474,9810,24465,1657,7359]⟩,⟨[BLO,Yy,PG,ME,KS,Rj,Oi,_rV,RY,WE,vJ,NH,Me],[3,48930,414,30003,1656,24465,14712,1,29696,9810,9,1,7359]⟩,⟨[BLO,_rO,PG,ME,KS,Rj,Oi,XV,tS,Nf,UF,WE,Me],[1,16310,138,19902,552,8155,4904,4,1,_wj,1,3270,2453]⟩,⟨[BLO,yX,PG,KS,Ol,Oi,_rP,Nf,_rL,Nw,_rQ,NH,Me],[5,-24440,690,2760,16350,24520,52533,2528,40790,40775,17309,11743,12265]⟩,⟨[BLO,Qi,yX,ME,KS,Ol,Oi,_rV,Nf,_rL,Nw,NH,Me],[3,414,-14664,35273,1656,9810,14712,24475,23072,24474,24465,1657,7359]⟩,⟨[BLO,Qi,yX,ME,KS,Oi,XA,Nf,WE,Z8,Nw,vJ,Me],[1,138,-1105,13967,552,4904,1657,_wj,3270,1105,8155,7606,2453]⟩,⟨[yX,_rL,Z8],[-2,1,1]⟩,⟨[BLO,Qi,yX,Yy,ME,KS,Ol,Rj,Oi,XA,RY,_rG,Nw,Me],[1,138,-45,15212,4067,552,3270,7606,4904,1657,_wj,1105,549,2453]⟩,⟨[BLO,Qi,yX,ME,KS,Ol,Oi,XV,tS,Nf,_rG,Nw,Me],[1,138,-45,15624,552,3270,4904,9263,1657,_wj,1105,8155,2453]⟩,⟨[BLO,Qi,yX,Yy,ME,Ol,Rj,Oi,XA,RY,qW,Z8,Nw,Me],[1,138,-43,15212,4067,3270,7606,4904,1657,_wj,552,1105,549,2453]⟩,⟨[BLO,Qi,yX,ME,Ol,Oi,XV,tS,Nf,qW,Z8,Nw,Me],[1,138,-43,15624,3270,4904,9263,1657,_wj,552,1105,8155,2453]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 OK) (_m 8158 OX)) (_m (-8155) OB)) (_m (-4904) Os)) (_m 10002 Qh)) (_m (-9900) QN)) (_m 3270 Rw)) (_m 10001 OB)) (_m 2453 SQ)) (_m 552 QX)) (_m 138 Xw)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 OK) (_m 8158 OX)) (_m (-8155) OB)) (_m (-4904) Os)) (_m 10002 Qh)) (_m (-9900) QN)) (_m 3270 Rw)) (_m 10001 OB)) (_m 2453 SQ)) (_m 552 QX)) (_m 138 Xw)))],[1,1]⟩,⟨[AeB,Qi,yX,ME,KS,Ol,lE,TJ,Nf,AVN,_rQ,NH,Me],[1,138,-9746,9913,552,3270,3254,1846,5846,8158,1,552,2453]⟩,⟨[AeB,yX,PG,ME,KS,TJ,Ss,_rJ,UF,ZL,RY,vJ,NH],[3,-48,414,20193,1656,5538,7359,2457,1,9810,24158,14665,1]⟩,⟨[AeB,yX,PG,ME,KS,TJ,Ss,_rJ,UF,ZL,XV,Nw,NH],[3,-48,414,20193,1656,29696,7359,2457,1,9810,14665,24158,1]⟩,⟨[yX,_rK,lM],[-4,1,1]⟩,⟨[AeB,Qi,yX,ME,KS,TJ,_rT,Nf,UF,ZL,lM,vJ,NH],[3,414,-19656,19925,1656,5538,7359,17534,1,9810,2457,14665,1657]⟩,⟨[yX,lM,_rK],[-4,1,1]⟩,⟨[AeB,Qi,yX,ME,KS,TJ,lM,_rT,UF,ZL,RY,vJ,NH],[3,414,-19656,2391,1656,5538,2457,7359,1,9810,17534,14665,1657]⟩,⟨[AeB,yX,PG,ME,KS,TJ,_rK,Ss,UF,RY,_rW,vJ,NH],[3,-12,414,30003,1656,5538,7353,7359,1,24158,9810,24475,1]⟩,⟨[AeB,yX,PG,ME,KS,TJ,Ss,_rJ,Nf,UF,ZL,XV,NH],[3,-48,414,44351,1656,5538,7359,2457,24158,1,9810,14665,1]⟩]
private theorem FNZ:FQ.AXm 0 DGv=true:=by decide+kernel
private theorem AQ6 (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx DGv i).rs:=FQ.AYZ e 0 DGv FNZ i
private abbrev DGw:List FQ.C:=[⟨[AeB,Qi,yX,ME,KS,TJ,lM,_rT,Nf,UF,ZL,XV,NH],[3,414,-19656,19925,1656,5538,2457,7359,17534,1,9810,14665,1657]⟩,⟨[AeB,yX,PG,ME,KS,TJ,_rK,Ss,UF,XV,_rW,Nw,NH],[3,-12,414,30003,1656,29696,7353,7359,1,24475,9810,24158,1]⟩,⟨[AeB,Qi,yX,PG,KS,lE,TJ,Nf,_rZ,ZL,AYK,NH,WM,Me],[59,7940,-479611,202,32568,249688,108914,117338,115345,192930,173047,89462,173047,144727]⟩,⟨[AeB,Qi,yX,ME,KS,lE,TJ,Nf,UF,ZL,AT5,NH,Me],[3,414,-9722,5260,1656,24428,5538,17534,1,9810,14665,1657,7359]⟩,⟨[AeB,yX,PG,ME,KS,Ol,TJ,Ss,lM,Tt,_rM,_rS,NH,WM],[30,-324740,4140,201492,16560,98100,72328,73590,89650,98538,56153,8474,15,98538]⟩,⟨[AeB,yX,PG,ME,KS,lE,TJ,WE,Tt,_rM,_rS,NH,WM,Me],[30,-64240,4140,201492,16560,16060,72328,98100,98538,56153,8474,15,98538,73590]⟩,⟨[yX,BCz,Afa,BSX,_r1,_rU,lE,_rE,Tt,NH,WM],[-14,10,5,3,4,5,6,2,3,1,3]⟩,⟨[AeB,Qi,yX,BCz,Afa,PG,KS,Ol,_rU,Ss,_rE,lM,Tt,NH,WM],[31,2577,-1510115,158250,21899,1701,17112,101370,79125,76043,132803,322459,199220,76725,199220]⟩,⟨[AeB,yX,_r8,PG,KS,lE,TJ,WE,Tt,_rM,_rS,NH,WM,Me],[30,-64240,201492,4140,16560,16060,72328,98100,98538,56153,8474,15,98538,73590]⟩,⟨[AeB,Qi,yX,_r8,PG,KS,Ol,lE,TJ,ATd,Tt,NH,WM,Me],[8,763,-104088,8039,341,4416,26160,39088,14768,26104,39160,16108,39160,19624]⟩,⟨[yX,Afa,(_t lA (_k 179)),_r1,_rU,lE,_rE,Nf,Tt,NH,WM],[-14,5,10,7,5,6,2,3,3,1,3]⟩,⟨[AeB,yX,Afa,_r8,BLP,PG,KS,Ol,Rj,TJ,Ss,_rE,Tt,NH,WM],[6,102992,1817,52653,73390,828,3312,19620,36695,49588,14718,4900,7353,2453,7353]⟩,⟨[yX,(_t lA (_k 179)),_r1,_rU,lE,_rE,Nf,Tt,Nw,NH,WM],[-14,10,7,5,6,2,3,3,5,1,3]⟩,⟨[AeB,Qi,yX,BCz,PG,KS,Ol,_rU,Ss,_rE,lM,Tt,Nw,NH,WM],[31,2577,-1510115,158250,1701,17112,101370,79125,76043,132803,322459,199220,21899,76725,199220]⟩,⟨[AeB,QH,BLP,PG,ME,KS,Rj,TJ,WE,Tt,_rM,NH,WM,Me],[2,5114,3212,276,15098,1104,1606,184,6540,4904,4903,1,4904,4906]⟩,⟨[AeB,Qi,yX,PG,ME,KS,Ol,lE,TJ,ATd,Tt,NH,WM,Me],[8,763,-104088,341,8039,4416,26160,39088,14768,26104,39160,16108,39160,19624]⟩,⟨[AeB,yX,QH,BLP,PG,ME,KS,Ol,Rj,Ss,_rE,Tt,RY,NH,WM],[6,102992,47771,73390,828,52653,3312,19620,36695,14718,4900,7353,49588,2453,7353]⟩,⟨[AeB,yX,BCz,PG,ME,KS,Ol,_rU,lE,_rE,Tt,Adn,Nw,NH,Me],[1,-11761,8430,138,2577,552,3270,4215,9944,vV,7424,7424,2369,2475,2453]⟩,⟨[AeB,yX,(_l (_k 180) lA),PG,ME,KS,Ol,Rj,TJ,Ss,_rE,Nf,Tt,NH,WM],[6,102992,73390,828,54470,3312,19620,36695,47771,14718,4900,1817,7353,2453,7353]⟩,⟨[AeB,Qi,yX,ME,KS,Ol,TJ,Ss,AZI,Tt,_rM,_rS,WM,Me],[5,690,-14615,3914,2760,16350,15736,4690,5525,16421,8441,3253,16421,7575]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 OK) (_m 821298 OX)) (_m (-821295) OB)) (_m (-492226) Os)) (_m 749856 Qh)) (_m (-999999) QN)) (_m 328152 Rw)) (_m 1 (_k 0))) (_m 246115 SQ)) (_m 55305 QX)) (_m 13826 Xw)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 OK) (_m 821298 OX)) (_m (-821295) OB)) (_m (-492226) Os)) (_m 749856 Qh)) (_m (-999999) QN)) (_m 328152 Rw)) (_m 1 (_k 0))) (_m 246115 SQ)) (_m 55305 QX)) (_m 13826 Xw)))],[1,1]⟩,⟨[AWL,yX,PG,KS,Oi,_rP,Nf,_rL,WE,Nw,_rQ,NH,Me],[5,-4106490,69130,276525,2461130,5035046,1285771,4106490,1640760,4106475,2249383,928556,1230575]⟩,⟨[AWL,Qi,yX,ME,KS,Oi,XA,Nf,Z8,WE,Nw,vJ,Me],[1,13826,-110609,1155336,55305,_w4,_w5,_wm,110609,_wX,_w6,765994,_wY]⟩,⟨[AWL,Yy,PG,ME,KS,Rj,Oi,_rP,RY,WE,vJ,NH,Me],[2,3285180,27652,1499709,110610,1642590,984452,1,1999994,656304,6,1,492230]⟩,⟨[AWL,_rO,PG,ME,KS,Rj,Oi,_rP,Nf,_rZ,WE,NH,Me],[1,1642590,13826,1749841,55305,_w6,_w4,5,999991,3,_wX,2,_wY]⟩,⟨[AWL,Qi,yX,ME,KS,Oi,_rV,Nf,_rL,WE,Nw,NH,Me],[3,41478,-2463894,2802356,165915,1476678,2463895,2336345,2463894,984456,2463885,_w5,738345]⟩,⟨[AWL,Yy,PG,ME,KS,Rj,Oi,_rV,RY,WE,vJ,NH,Me],[3,4927770,41478,2249565,165915,2463885,1476678,1,_wE,984456,9,1,738345]⟩,⟨[AWL,_rO,PG,ME,KS,Rj,Oi,XV,tS,Nf,UF,WE,Me],[1,1642590,13826,1749855,55305,_w6,_w4,4,1,_wm,1,_wX,_wY]⟩,⟨[AWL,yX,PG,KS,Ol,Oi,_rP,Nf,_rL,Nw,_rQ,NH,Me],[5,-2465730,69130,276525,1640760,2461130,5035046,1285771,4106490,4106475,2249383,928556,1230575]⟩,⟨[AWL,Qi,yX,ME,KS,Ol,Oi,_rV,Nf,_rL,Nw,NH,Me],[3,41478,-1479438,2802356,165915,984456,1476678,2463895,2336345,2463894,2463885,_w5,738345]⟩,⟨[AWL,Qi,yX,ME,KS,Oi,XA,Nf,WE,Z8,Nw,vJ,Me],[1,13826,-110609,1155336,55305,_w4,_w5,_wm,_wX,110609,_w6,765994,_wY]⟩,⟨[AWL,Qi,yX,ME,KS,Ol,Oi,XA,RY,XV,_rG,Nw,Me],[1,13826,-3675,155337,55305,_wX,_w4,_w5,_wm,765994,110609,_w6,_wY]⟩]
private theorem FNa:FQ.AXm 0 DGw=true:=by decide+kernel
private theorem AWa (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx DGw i).rs:=FQ.AYZ e 0 DGw FNa i
private abbrev D4Y:List FQ.C:=[⟨[AWL,Qi,yX,Yy,ME,KS,Ol,Rj,Oi,XA,RY,_rX,_rG,Me],[1,13826,-3675,1642590,155337,55305,_wX,_w6,_w4,_w5,_wm,55301,110609,_wY]⟩,⟨[AWL,Qi,yX,KS,Ol,Oi,XA,RY,_rY,Nf,_rG,Nw,Me],[1,13826,-3675,55305,_wX,_w4,931907,389342,765994,610657,110609,_w6,_wY]⟩,⟨[AWL,Qi,yX,Yy,ME,KS,Ol,Rj,Oi,XA,RY,tS,_rG,Me],[1,13826,-3675,1642590,210638,55305,_wX,_w6,_w4,110612,_wm,55301,110609,_wY]⟩,⟨[AWL,Qi,yX,ME,KS,Ol,Oi,XV,tS,Nf,_rG,Nw,Me],[1,13826,-3675,1321249,55305,_wX,_w4,931907,_w5,_wm,110609,_w6,_wY]⟩,⟨[AWL,Qi,yX,ME,Ol,Oi,XA,RY,XV,qW,Z8,Nw,Me],[1,13826,-3677,155337,_wX,_w4,_w5,_wm,765994,55305,110609,_w6,_wY]⟩,⟨[AWL,Qi,yX,Yy,ME,Ol,Rj,Oi,XA,RY,_rX,qW,Z8,Me],[1,13826,-3677,1642590,155337,_wX,_w6,_w4,_w5,_wm,55301,55305,110609,_wY]⟩,⟨[AWL,Qi,yX,Ol,Oi,XA,RY,_rY,Nf,qW,Z8,Nw,Me],[1,13826,-3677,_wX,_w4,931907,389342,765994,610657,55305,110609,_w6,_wY]⟩,⟨[AWL,Qi,yX,Yy,ME,Ol,Rj,Oi,XA,RY,tS,qW,Z8,Me],[1,13826,-3677,1642590,210638,_wX,_w6,_w4,110612,_wm,55301,55305,110609,_wY]⟩,⟨[AWL,Qi,yX,ME,Ol,Oi,XV,tS,Nf,qW,Z8,Nw,Me],[1,13826,-3677,1321249,_wX,_w4,931907,_w5,_wm,55305,110609,_w6,_wY]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 OK) (_m 821298 OX)) (_m (-821295) OB)) (_m (-492226) Os)) (_m 749856 Qh)) (_m (-999999) QN)) (_m 328152 Rw)) (_m 1 OB)) (_m 246115 SQ)) (_m 55305 QX)) (_m 13826 Xw)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 OK) (_m 821298 OX)) (_m (-821295) OB)) (_m (-492226) Os)) (_m 749856 Qh)) (_m (-999999) QN)) (_m 328152 Rw)) (_m 1 OB)) (_m 246115 SQ)) (_m 55305 QX)) (_m 13826 Xw)))],[1,1]⟩,⟨[AMM,Qi,yX,ME,KS,Ol,lE,Nf,AVN,Nw,_rQ,NH,Me],[1,13826,-988136,934120,55305,_wX,329072,778783,821298,821294,1,55304,_wY]⟩,⟨[AMM,yX,Yy,PG,ME,KS,Rj,Ss,_rJ,UF,ZL,_r3,RY,NH],[3,-96,4927764,41478,2249552,165915,2463882,738345,246123,1,13,984443,_wE,1]⟩,⟨[AMM,yX,_rO,PG,ME,KS,Rj,TJ,Ss,_rJ,Nf,UF,_r3,NH],[3,-96,4927790,41478,5249545,165915,2463895,13,738345,246123,2999980,1,984456,1]⟩,⟨[AMM,Qi,yX,ME,KS,Ss,_rJ,Nf,UF,ZL,AWM,Nw,NH],[3,41478,-1479535,338461,165915,738345,246123,2336345,1,984456,1479439,2463882,_w5]⟩,⟨[AMM,Qi,yX,ME,KS,_rT,Nf,UF,ZL,lM,Nw,vJ,NH],[3,41478,-1968984,1817900,165915,738345,2336345,1,984456,246123,2463882,1479439,_w5]⟩,⟨[AMM,yX,PG,KS,Ss,_rJ,Nf,UF,ZL,AWM,RY,Nw,NH],[3,-1479535,41478,165915,738345,246123,214330,1,984456,1479439,2785663,2463882,1]⟩,⟨[AMM,Qi,yX,PG,KS,lM,_rT,UF,ZL,RY,Nw,vJ,NH],[129,1265109,-84666312,518445,7134345,10583289,31748835,43,42331608,108757955,105946926,63615877,5060479]⟩,⟨[AMM,yX,Yy,PG,ME,KS,Rj,_rK,Ss,UF,RY,_rW,vJ,NH],[3,-24,4927764,41478,2249565,165915,2463882,738333,738345,1,_wE,984456,13,1]⟩,⟨[AMM,yX,_rO,PG,ME,KS,Rj,TJ,Ss,_rJ,UF,_r3,Nw,NH],[3,-96,4927790,41478,2249565,165915,2463895,_wE,738345,246123,1,984456,2999980,1]⟩,⟨[AMM,Qi,yX,ME,KS,lM,_rT,Nf,UF,ZL,XV,Nw,NH],[3,41478,-1968984,1817900,165915,246123,738345,2336345,1,984456,1479439,2463882,_w5]⟩,⟨[AMM,yX,_rO,PG,ME,KS,Rj,TJ,_rK,Ss,UF,_rW,Nw,NH],[3,-24,4927790,41478,2249565,165915,2463895,_wE,738333,738345,1,984456,2999980,1]⟩,⟨[AMM,Qi,yX,PG,KS,lE,Nf,_rZ,ZL,AYK,Nw,NH,WM,Me],[295,3656479,-242827185,422191,16314975,126171972,120113113,58191169,96804840,87286901,242281730,43721648,87286901,72603925]⟩,⟨[AMM,Qi,yX,KS,lE,TJ,Nf,UF,ZL,AT5,Nw,NH,Me],[3,41478,-989990,165915,2466656,338461,1997884,1,984456,1479439,2802343,_w5,738345]⟩,⟨[AMM,Qi,yX,PG,KS,Ol,Ss,lM,Tt,_rM,_rS,Nw,NH,WM],[1644,16568794,-1806363632,6161150,90921420,539481888,404613060,495537220,520303478,344723591,35115813,1279975710,66275998,520303478]⟩,⟨[AMM,yX,PG,ME,KS,lE,WE,Tt,_rM,_rS,Nw,NH,WM,Me],[36,-7964160,497736,16568794,1990980,1991040,11813472,10425986,8999973,285199,28996186,18,10425986,8860140]⟩,⟨[AMM,Qi,yX,PG,KS,Ol,lM,Ss,_rE,Tt,RY,Nw,NH,WM],[43,257076,-127295867,337442,2378115,14110536,31796221,10582945,14126317,21189497,10634021,35315642,8091484,21189497]⟩,⟨[AMM,yX,BLP,PG,ME,KS,Ol,Rj,_rK,Ss,_rE,Tt,RY,NH,WM],[5,11485211,8212940,69130,3749262,276525,1640760,4106470,1230529,1230575,7,13,4999971,6,13]⟩,⟨[AMM,yX,BCz,PG,KS,Ol,_rU,lE,_rE,Nf,Tt,Adn,Nw,NH,Me],[7,-8418557,6000350,96782,387135,2297064,3000175,7053534,3499703,573,5249558,5249558,8749233,1749855,1722805]⟩,⟨[AMM,yX,(_l (_k 180) lA),PG,ME,KS,Ol,Rj,Ss,_rE,Nf,Tt,Adn,Nw,NH],[6,10336772,7394470,82956,8776339,331830,1968912,3697235,1476690,492220,5015542,738333,738333,1230529,246113]⟩,⟨[AMM,Qi,yX,KS,Ol,Ss,AZI,Nf,Tt,_rM,_rS,Nw,WM,Me],[10,138260,-2986410,553050,3281520,921720,1106090,1463802,3017172,2134047,508451,7196038,3017172,1539430]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 661 OK) (_m 4342 OX)) (_m (-4999) OB)) (_m (-2971) Os)) (_m 6551 Qh)) (_m (-9999) QN)) (_m 1981 Rw)) (_m 10001 (_k 0))) (_m 1487 SQ)) (_m 331 QX)) (_m 0 Xw)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 661 OK) (_m 4342 OX)) (_m (-4999) OB)) (_m (-2971) Os)) (_m 6551 Qh)) (_m (-9999) QN)) (_m 1981 Rw)) (_m 10001 (_k 0))) (_m 1487 SQ)) (_m 331 QX)))],[1,1]⟩,⟨[AVa,_rN,KS,Oi,_rP,Nf,_rL,WE,Nw,_rQ,NH,Me],[5,-21710,1655,14855,33257,3807,21710,9905,24995,1921,11547,7435]⟩]
private theorem Giy:FQ.AXm 0 D4Y=true:=by decide+kernel
private theorem Aer (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx D4Y i).rs:=FQ.AYZ e 0 D4Y Giy i
private abbrev D4Z:List FQ.C:=[⟨[AVa,_rN,ME,KS,Oi,_rV,Nf,_rL,WE,Nw,NH,Me],[3,-13026,45023,993,8913,13687,27353,13026,5943,14997,661,4461]⟩,⟨[AVa,_rN,ME,KS,Oi,XA,Nf,Z8,WE,Nw,vJ,Me],[1,-661,15889,331,2971,661,PV,661,1981,Qx,4342,1487]⟩,⟨[AVa,ME,KS,Oi,RY,XV,UF,WE,Nw,NH,Me],[3,17670,993,8913,27353,13687,661,5943,14997,661,4461]⟩,⟨[AVa,_rO,ME,KS,Rj,Oi,XV,tS,Nf,UF,WE,Me],[1,VN,16550,331,Qx,2971,4,661,PV,661,1981,1487]⟩,⟨[AVa,Yy,ME,KS,Rj,Oi,RY,_rX,UF,WE,NH,Me],[3,29994,17670,993,14997,8913,27353,1310,661,5943,661,4461]⟩,⟨[AVa,KS,Oi,XA,_rY,Nf,_rZ,WE,Nw,NH,Me],[5,1655,14855,1921,33257,3807,19789,9905,24995,11547,7435]⟩,⟨[AVa,Yy,ME,KS,Rj,Oi,RY,tS,UF,WE,NH,Me],[1,VN,6545,331,Qx,2971,9991,655,657,1981,2,1487]⟩,⟨[AVa,_rO,ME,KS,Rj,Oi,tS,Nf,UF,WE,NH,Me],[1,VN,16536,331,Qx,2971,655,9991,657,1981,2,1487]⟩,⟨[AVa,_rN,KS,Ol,Oi,_rP,Nf,_rL,Nw,_rQ,NH,Me],[5,-11805,1655,9905,14855,33257,3807,21710,24995,1921,11547,7435]⟩,⟨[AVa,_rN,ME,KS,Ol,Oi,_rV,Nf,_rL,Nw,NH,Me],[3,-7083,45023,993,5943,8913,13687,27353,13026,14997,661,4461]⟩,⟨[AVa,_rN,ME,KS,Oi,XA,Nf,WE,Z8,Nw,vJ,Me],[1,-661,15889,331,2971,661,PV,1981,661,Qx,4342,1487]⟩,⟨[_rN,_rL,Z8],[-2,1,1]⟩,⟨[AVa,_rN,ME,KS,Ol,Oi,XA,RY,XV,_rG,Nw,Me],[1,-2,5890,331,1981,2971,661,PV,4342,661,Qx,1487]⟩,⟨[AVa,_rN,_rO,ME,KS,Ol,Rj,Oi,XV,tS,Nf,_rG,Me],[1,-2,VN,16550,331,1981,Qx,2971,4,661,PV,661,1487]⟩,⟨[AVa,_rN,Yy,ME,KS,Ol,Rj,Oi,XA,RY,_rX,_rG,Me],[1,-2,VN,5890,331,1981,Qx,2971,661,PV,657,661,1487]⟩,⟨[AVa,_rN,ME,KS,Ol,Oi,XA,RY,_rY,_rG,Nw,Me],[1,-2,1548,331,1981,2971,5003,PV,4342,661,Qx,1487]⟩,⟨[AVa,_rN,Yy,ME,KS,Ol,Rj,Oi,XA,RY,tS,_rG,Me],[1,-2,VN,6547,331,1981,Qx,2971,4,PV,657,661,1487]⟩,⟨[AVa,_rN,ME,Ol,Oi,XA,RY,XV,qW,Z8,Nw,Me],[1,-4,5890,1981,2971,661,PV,4342,331,661,Qx,1487]⟩,⟨[AVa,_rN,_rO,ME,Ol,Rj,Oi,XV,tS,Nf,qW,Z8,Me],[1,-4,VN,16550,1981,Qx,2971,4,661,PV,331,661,1487]⟩,⟨[AVa,_rN,Yy,ME,Ol,Rj,Oi,XA,RY,_rX,qW,Z8,Me],[1,-4,VN,5890,1981,Qx,2971,661,PV,657,331,661,1487]⟩,⟨[AVa,_rN,ME,Ol,Oi,XA,RY,_rY,qW,Z8,Nw,Me],[1,-4,1548,1981,2971,5003,PV,4342,331,661,Qx,1487]⟩,⟨[AVa,_rN,Yy,ME,Ol,Rj,Oi,XA,RY,tS,qW,Z8,Me],[1,-4,VN,6547,1981,Qx,2971,4,PV,657,331,661,1487]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 661 OK) (_m 4342 OX)) (_m (-4999) OB)) (_m (-2971) Os)) (_m 6551 Qh)) (_m (-9999) QN)) (_m 1981 Rw)) (_m 10001 OB)) (_m 1487 SQ)) (_m 331 QX)) (_m 0 Xw)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 661 OK) (_m 4342 OX)) (_m (-4999) OB)) (_m (-2971) Os)) (_m 6551 Qh)) (_m (-9999) QN)) (_m 1981 Rw)) (_m 10001 OB)) (_m 1487 SQ)) (_m 331 QX)))],[1,1]⟩,⟨[BPX,_rN,ME,KS,Ol,lE,TJ,Nf,AVN,_rQ,Me],[1,-3503,10887,331,1981,1371,5002,4997,4342,661,1487]⟩,⟨[BPX,_rN,ME,KS,TJ,Ss,_rJ,UF,ZL,RY,vJ,NH],[3,-48,11727,993,_wF,4461,1491,661,5943,12347,7744,661]⟩,⟨[BPX,_rN,ME,KS,TJ,Ss,_rJ,Nf,UF,ZL,XV,NH],[3,-48,24074,993,_wF,4461,1491,12347,661,5943,7744,661]⟩,⟨[_rN,_rK,lM],[-4,1,1]⟩,⟨[BPX,_rN,ME,KS,TJ,_rT,Nf,UF,ZL,lM,vJ,NH],[3,-11928,24074,993,_wF,4461,12347,661,5943,1491,7744,661]⟩,⟨[_rN,lM,_rK],[-4,1,1]⟩,⟨[BPX,_rN,ME,KS,TJ,lM,_rT,Nf,UF,ZL,vJ,NH],[3,-11928,24074,993,_wF,1491,4461,12347,661,5943,7744,661]⟩,⟨[BPX,_rN,ME,KS,TJ,_rK,Ss,UF,RY,_rW,vJ,NH],[3,-6,17670,993,_wF,4452,4461,661,12347,5943,13687,661]⟩,⟨[BPX,_rN,ME,KS,TJ,_rK,Ss,Nf,UF,XV,_rW,NH],[3,-6,30017,993,_wF,4452,4461,12347,661,13687,5943,661]⟩]
private theorem Giz:FQ.AXm 0 D4Z=true:=by decide+kernel
private theorem AZY (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx D4Z i).rs:=FQ.AYZ e 0 D4Z Giz i
private abbrev D4a:List FQ.C:=[⟨[BPX,_rN,ME,KS,lE,TJ,Nf,_rZ,ZL,AYK,NH,WM,Me],[5,-18920,22054,1655,10538,25010,10253,4061,9905,7744,3683,7744,7435]⟩,⟨[BPX,_rN,ME,KS,lE,TJ,UF,ZL,AT5,Nw,NH,Me],[3,-3608,3983,993,12518,27353,661,5943,7744,12347,661,4461]⟩,⟨[BPX,_rN,ME,KS,Ol,TJ,Ss,lM,Tt,_rM,_rS,NH,WM],[30,-206450,116628,9930,59430,160102,44610,55540,60072,25052,5021,9915,60072]⟩,⟨[BPX,_rN,ME,KS,lE,TJ,WE,Tt,_rM,_rS,NH,WM,Me],[30,-43720,116628,9930,10930,160102,59430,60072,25052,5021,9915,60072,44610]⟩,⟨[BPX,_rN,ME,KS,Ol,lE,TJ,_rE,Nf,Tt,NH,WM,Me],[5,-56,18092,1655,9905,12519,25010,8023,2329,13687,5664,13687,7435]⟩,⟨[BPX,_rN,ME,KS,Ol,TJ,Ss,AZI,Tt,_rM,_rS,WM,Me],[2,-3800,8304,662,3962,11026,1034,1322,3476,2243,511,3476,1940]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 OK) (_m 8223 OX)) (_m (-8220) OB)) (_m (-4932) Os)) (_m 8339 Qh)) (_m (-9999) QN)) (_m 3288 Rw)) (_m 10001 (_k 0))) (_m 2468 SQ)) (_m 552 QX)) (_m 138 Xw)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 OK) (_m 8223 OX)) (_m (-8220) OB)) (_m (-4932) Os)) (_m 8339 Qh)) (_m (-9999) QN)) (_m 3288 Rw)) (_m 10001 (_k 0))) (_m 2468 SQ)) (_m 552 QX)) (_m 138 Xw)))],[1,1]⟩,⟨[BMX,_rN,PG,KS,Oi,_rP,Nf,_rL,WE,Nw,_rQ,NH,Me],[5,-41115,690,2760,24660,51229,9539,41115,16440,41100,20892,10114,12340]⟩,⟨[BMX,Qi,_rN,ME,KS,Oi,XA,Nf,Z8,WE,Nw,vJ,Me],[1,138,-1105,12403,552,4932,1657,PV,1105,3288,8220,7671,2468]⟩,⟨[BMX,Yy,PG,ME,KS,Rj,Oi,XA,_rP,RY,WE,NH,Me],[2,32880,276,16669,1104,16440,9864,6,7,19994,6576,1,4936]⟩,⟨[BMX,_rO,PG,ME,KS,Rj,Oi,_rP,Nf,_rZ,WE,NH,Me],[1,16440,138,18324,552,8220,4932,5,9991,3,3288,2,2468]⟩,⟨[BMX,Qi,_rN,ME,KS,Oi,_rV,Nf,_rL,WE,Nw,NH,Me],[3,414,-24669,30581,1656,14796,24670,23369,24669,9864,24660,1657,7404]⟩,⟨[BMX,Yy,PG,ME,KS,Rj,Oi,_rV,RY,WE,vJ,NH,Me],[3,49320,414,25014,1656,24660,14796,1,_wz,9864,9,1,7404]⟩,⟨[BMX,_rO,PG,ME,KS,Rj,Oi,XV,tS,Nf,UF,WE,Me],[1,16440,138,18338,552,8220,4932,4,1,PV,1,3288,2468]⟩,⟨[BMX,_rN,PG,KS,Ol,Oi,_rP,Nf,_rL,Nw,_rQ,NH,Me],[5,-24675,690,2760,16440,24660,51229,9539,41115,41100,20892,10114,12340]⟩,⟨[BMX,Qi,_rN,ME,KS,Ol,Oi,_rV,Nf,_rL,Nw,NH,Me],[3,414,-14805,30581,1656,9864,14796,24670,23369,24669,24660,1657,7404]⟩,⟨[BMX,Qi,_rN,ME,KS,Oi,XA,Nf,WE,Z8,Nw,vJ,Me],[1,138,-1105,12403,552,4932,1657,PV,3288,1105,8220,7671,2468]⟩,⟨[BMX,Qi,_rN,Yy,ME,KS,Ol,Rj,Oi,XA,RY,_rG,Nw,Me],[1,138,-27,15342,2404,552,3288,7671,4932,1657,PV,1105,549,2468]⟩,⟨[BMX,Qi,_rN,ME,KS,Ol,Oi,XV,tS,Nf,_rG,Nw,Me],[1,138,-27,14060,552,3288,4932,9328,1657,PV,1105,8220,2468]⟩,⟨[BMX,Qi,_rN,Yy,ME,Ol,Rj,Oi,XA,RY,qW,Z8,Nw,Me],[1,138,-25,15342,2404,3288,7671,4932,1657,PV,552,1105,549,2468]⟩,⟨[BMX,Qi,_rN,ME,Ol,Oi,XV,tS,Nf,qW,Z8,Nw,Me],[1,138,-25,14060,3288,4932,9328,1657,PV,552,1105,8220,2468]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 OK) (_m 8223 OX)) (_m (-8220) OB)) (_m (-4932) Os)) (_m 8339 Qh)) (_m (-9999) QN)) (_m 3288 Rw)) (_m 10001 OB)) (_m 2468 SQ)) (_m 552 QX)) (_m 138 Xw)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 OK) (_m 8223 OX)) (_m (-8220) OB)) (_m (-4932) Os)) (_m 8339 Qh)) (_m (-9999) QN)) (_m 3288 Rw)) (_m 10001 OB)) (_m 2468 SQ)) (_m 552 QX)) (_m 138 Xw)))],[1,1]⟩,⟨[BKB,Qi,_rN,ME,KS,Ol,lE,TJ,Nf,AVN,_rQ,NH,Me],[1,138,-9876,8414,552,3288,3291,1781,6010,8223,1,552,2468]⟩,⟨[BKB,_rN,PG,ME,KS,TJ,Ss,_rJ,UF,ZL,RY,vJ,NH],[3,-48,414,15150,1656,5343,7404,2472,1,9864,24650,14806,1]⟩,⟨[BKB,_rN,PG,ME,KS,TJ,Ss,_rJ,UF,ZL,XV,Nw,NH],[3,-48,414,15150,1656,_wz,7404,2472,1,9864,14806,24650,1]⟩,⟨[BKB,Qi,_rN,ME,KS,TJ,_rT,Nf,UF,ZL,lM,vJ,NH],[3,414,-19776,15374,1656,5343,7404,18026,1,9864,2472,14806,1657]⟩,⟨[BKB,Qi,_rN,PG,KS,TJ,lM,_rT,UF,ZL,RY,vJ,NH],[129,15150,-850368,2652,71208,229749,106296,318372,43,424152,817550,636658,60643]⟩,⟨[BKB,PG,ME,KS,TJ,_rK,Ss,UF,RY,_rW,vJ,NH],[3,414,25014,1656,5343,7392,7404,1,24650,9864,24670,1]⟩,⟨[BKB,_rN,PG,ME,KS,TJ,Ss,_rJ,Nf,UF,ZL,XV,NH],[3,-48,414,39800,1656,5343,7404,2472,24650,1,9864,14806,1]⟩,⟨[BKB,Qi,_rN,ME,KS,TJ,lM,_rT,Nf,UF,ZL,XV,NH],[3,414,-19776,15374,1656,5343,2472,7404,18026,1,9864,14806,1657]⟩,⟨[BKB,PG,ME,KS,TJ,_rK,Ss,UF,XV,_rW,Nw,NH],[3,414,25014,1656,_wz,7392,7404,1,24670,9864,24650,1]⟩,⟨[BKB,Qi,_rN,PG,KS,lE,TJ,Nf,_rZ,ZL,AYK,NH,WM,Me],[295,31786,-2427850,8924,162840,1262128,525395,750602,582271,969960,873554,418427,873554,728060]⟩]
private theorem Gi0:FQ.AXm 0 D4a=true:=by decide+kernel
private theorem Aa2 (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx D4a i).rs:=FQ.AYZ e 0 D4a Gi0 i
private abbrev D4b:List FQ.C:=[⟨[BKB,Qi,_rN,ME,KS,lE,TJ,Nf,UF,ZL,AT5,NH,Me],[3,414,-9884,568,1656,24680,5343,18026,1,9864,14806,1657,7404]⟩,⟨[BKB,_rN,PG,ME,KS,Ol,TJ,Ss,lM,Tt,_rM,_rS,NH,WM],[30,-329680,4140,151416,16560,98640,69914,74040,90560,98724,57499,8242,15,98724]⟩,⟨[BKB,_rN,PG,ME,KS,lE,TJ,WE,Tt,_rM,_rS,NH,WM,Me],[30,-66080,4140,151416,16560,16520,69914,98640,98724,57499,8242,15,98724,74040]⟩,⟨[BKB,_rN,PG,ME,KS,Ol,lE,TJ,_rE,Nf,Tt,NH,WM,Me],[1,-11,138,5042,552,3288,4936,1781,3289,1638,4934,1645,4934,2468]⟩,⟨[BKB,Qi,_rN,KS,Ol,Ss,AZI,Nf,Tt,_rM,_rS,_rR,WM,Me],[6,828,-17798,3312,19728,5536,6630,2702,17126,14323,2549,15784,17126,9272]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 OK) (_m 821296 OX)) (_m (-821293) OB)) (_m (-492088) Os)) (_m 749795 Qh)) (_m (-999999) QN)) (_m 328144 Rw)) (_m 1 (_k 0))) (_m 246109 SQ)) (_m 54996 QX)) (_m 13749 Xw)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 OK) (_m 821296 OX)) (_m (-821293) OB)) (_m (-492088) Os)) (_m 749795 Qh)) (_m (-999999) QN)) (_m 328144 Rw)) (_m 1 (_k 0))) (_m 246109 SQ)) (_m 54996 QX)) (_m 13749 Xw)))],[1,1]⟩,⟨[AwN,_r5,PG,KS,Oi,_rP,Nf,_rL,WE,Nw,_rQ,NH,Me],[5,4106480,68745,274980,2460440,5034977,1286007,4106480,1640720,4106465,2249491,928497,1230545]⟩,⟨[AwN,Qi,_r5,ME,KS,Oi,XA,Nf,Z8,WE,Nw,vJ,Me],[1,_wS,_w7,1158586,_wM,_w8,_w9,_wm,_w7,_wT,821293,766300,_wU]⟩,⟨[AwN,Yy,PG,ME,KS,Rj,Oi,_rP,RY,WE,vJ,NH,Me],[2,3285172,27498,1499587,109992,1642586,984176,1,1999994,656288,6,1,492218]⟩,⟨[AwN,_rO,PG,ME,KS,Rj,Oi,_rP,Nf,_rZ,WE,NH,Me],[1,1642586,_wS,1749780,_wM,821293,_w8,5,999991,3,_wT,2,_wU]⟩,⟨[AwN,Qi,_r5,ME,KS,Oi,_rV,Nf,_rL,WE,Nw,NH,Me],[3,_wG,2463888,2815802,_wH,1476264,2463889,2340041,2463888,_wK,2463879,_w9,_wI]⟩,⟨[AwN,Yy,PG,ME,KS,Rj,Oi,_rV,RY,WE,vJ,NH,Me],[3,4927758,_wG,2249382,_wH,2463879,1476264,1,_wE,_wK,9,1,_wI]⟩,⟨[AwN,_rO,PG,ME,KS,Rj,Oi,XV,tS,Nf,UF,WE,Me],[1,1642586,_wS,1749794,_wM,821293,_w8,4,1,_wm,1,_wT,_wU]⟩,⟨[AwN,_r5,PG,KS,Ol,Oi,_rP,Nf,_rL,Nw,_rQ,NH,Me],[5,2465760,68745,274980,1640720,2460440,5034977,1286007,4106480,4106465,2249491,928497,1230545]⟩,⟨[AwN,Qi,_r5,ME,KS,Ol,Oi,_rV,Nf,_rL,Nw,NH,Me],[3,_wG,1479456,2815802,_wH,_wK,1476264,2463889,2340041,2463888,2463879,_w9,_wI]⟩,⟨[AwN,Qi,_r5,ME,KS,Oi,XA,Nf,WE,Z8,Nw,vJ,Me],[1,_wS,_w7,1158586,_wM,_w8,_w9,_wm,_wT,_w7,821293,766300,_wU]⟩,⟨[_r5,_rL,Z8],[2,1,1]⟩,⟨[AwN,Qi,_r5,ME,KS,Ol,Oi,XA,RY,XV,_rG,Nw,Me],[1,_wS,1835,158587,_wM,_wT,_w8,_w9,_wm,766300,_w7,821293,_wU]⟩,⟨[AwN,Qi,_r5,Yy,ME,KS,Ol,Rj,Oi,XA,RY,_rX,_rG,Me],[1,_wS,1835,1642586,158587,_wM,_wT,821293,_w8,_w9,_wm,54993,_w7,_wU]⟩,⟨[AwN,Qi,_r5,KS,Ol,Oi,XA,RY,_rY,Nf,_rG,Nw,Me],[1,_wS,1835,_wM,_wT,_w8,931289,392286,766300,607713,_w7,821293,_wU]⟩,⟨[AwN,Qi,_r5,Yy,ME,KS,Ol,Rj,Oi,XA,RY,tS,_rG,Me],[1,_wS,1835,1642586,213580,_wM,_wT,821293,_w8,109996,_wm,54993,_w7,_wU]⟩,⟨[AwN,Qi,_r5,ME,KS,Ol,Oi,XV,tS,Nf,_rG,Nw,Me],[1,_wS,1835,1323575,_wM,_wT,_w8,931289,_w9,_wm,_w7,821293,_wU]⟩,⟨[AwN,Qi,_r5,ME,Ol,Oi,XA,RY,XV,qW,Z8,Nw,Me],[1,_wS,1833,158587,_wT,_w8,_w9,_wm,766300,_wM,_w7,821293,_wU]⟩,⟨[AwN,Qi,_r5,Yy,ME,Ol,Rj,Oi,XA,RY,_rX,qW,Z8,Me],[1,_wS,1833,1642586,158587,_wT,821293,_w8,_w9,_wm,54993,_wM,_w7,_wU]⟩,⟨[AwN,Qi,_r5,Ol,Oi,XA,RY,_rY,Nf,qW,Z8,Nw,Me],[1,_wS,1833,_wT,_w8,931289,392286,766300,607713,_wM,_w7,821293,_wU]⟩,⟨[AwN,Qi,_r5,Yy,ME,Ol,Rj,Oi,XA,RY,tS,qW,Z8,Me],[1,_wS,1833,1642586,213580,_wT,821293,_w8,109996,_wm,54993,_wM,_w7,_wU]⟩,⟨[AwN,Qi,_r5,ME,Ol,Oi,XV,tS,Nf,qW,Z8,Nw,Me],[1,_wS,1833,1323575,_wT,_w8,931289,_w9,_wm,_wM,_w7,821293,_wU]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 OK) (_m 821296 OX)) (_m (-821293) OB)) (_m (-492088) Os)) (_m 749795 Qh)) (_m (-999999) QN)) (_m 328144 Rw)) (_m 1 OB)) (_m 246109 SQ)) (_m 54996 QX)) (_m 13749 Xw)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 OK) (_m 821296 OX)) (_m (-821293) OB)) (_m (-492088) Os)) (_m 749795 Qh)) (_m (-999999) QN)) (_m 328144 Rw)) (_m 1 OB)) (_m 246109 SQ)) (_m 54996 QX)) (_m 13749 Xw)))],[1,1]⟩,⟨[_r6,Qi,_r5,ME,KS,Ol,lE,Nf,AVN,Nw,_rQ,NH,Me],[1,_wS,988688,938602,_wM,_wT,329208,780015,821296,821292,1,_wM,_wU]⟩,⟨[_r6,_r5,Yy,PG,ME,KS,Rj,Ss,_rJ,UF,ZL,_r3,RY,NH],[3,4632,4927752,_wG,2249369,_wH,2463876,_wI,246495,1,13,984419,_wE,1]⟩,⟨[_r6,_r5,PG,ME,KS,Ss,_rJ,Nf,UF,_r3,XV,Nw,NH],[3,4632,_wG,5249375,_wH,_wI,246495,_wE,1,_wK,2463889,2463876,1]⟩,⟨[_r6,Qi,_r5,ME,KS,Ss,_rJ,Nf,UF,ZL,AWM,Nw,NH],[3,_wG,1484089,351913,_wH,_wI,246495,2340041,1,_wK,1479457,2463876,_w9]⟩]
private theorem Gi1:FQ.AXm 0 D4b=true:=by decide+kernel
private theorem Adk (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx D4b i).rs:=FQ.AYZ e 0 D4b Gi1 i
private abbrev FNb:List FQ.C:=[⟨[_r5,_rK,lM],[4,1,1]⟩,⟨[_r6,Qi,_r5,ME,KS,_rT,Nf,UF,ZL,lM,Nw,vJ,NH],[3,_wG,1971960,1831370,_wH,_wI,2340041,1,_wK,246495,2463876,1479457,_w9]⟩,⟨[_r6,_r5,Yy,PG,ME,KS,Rj,Ss,_rJ,UF,ZL,RY,Nw,NH],[3,4632,2958914,_wG,1264950,_wH,1479457,_wI,246495,1,_wK,_wE,984419,1]⟩,⟨[_r5,lM,_rK],[4,1,1]⟩,⟨[_r6,Qi,_r5,PG,KS,lM,_rT,UF,ZL,RY,Nw,vJ,NH],[129,1264950,84794280,508671,7094484,10599285,31748061,43,42330576,108760499,105946668,63616651,5059843]⟩,⟨[_r6,_r5,Yy,PG,ME,KS,Rj,_rK,Ss,UF,RY,_rW,vJ,NH],[3,1536,4927752,_wG,2249382,_wH,2463876,737937,_wI,1,_wE,_wK,13,1]⟩,⟨[_r6,_r5,_rO,PG,ME,KS,Rj,Ss,_rJ,Nf,UF,ZL,Nw,NH],[3,4632,2958914,_wG,4264943,_wH,1479457,_wI,246495,_wE,1,_wK,984419,1]⟩,⟨[_r6,Qi,_r5,KS,TJ,lM,_rT,Nf,UF,ZL,XV,Nw,NH],[3,_wG,1971960,_wH,1831370,246495,_wI,508671,1,_wK,1479457,4295246,_w9]⟩,⟨[_r6,_r5,_rO,PG,ME,KS,Rj,TJ,_rK,Ss,Nf,UF,_rW,NH],[3,1536,4927778,_wG,5249362,_wH,2463889,13,737937,_wI,2999980,1,_wK,1]⟩,⟨[_r6,Qi,_r5,PG,KS,lE,Nf,_rZ,ZL,AYK,Nw,NH,WM,Me],[295,3656172,242985895,399783,16223820,126212446,120116609,58191877,96802480,87287963,242281140,43720774,87287963,72602155]⟩,⟨[_r6,Qi,_r5,KS,lE,TJ,Nf,UF,ZL,AT5,Nw,NH,Me],[3,_wG,991586,_wH,2467082,351913,1988128,1,_wK,1479457,2815789,_w9,_wI]⟩,⟨[_r6,Qi,_r5,PG,KS,Ol,Ss,lM,Tt,_rM,_rS,Nw,NH,WM],[1644,16566638,1808134768,6036718,90413424,539468736,404603196,495752036,520295902,344732215,35112573,1279978902,66267374,520295902]⟩,⟨[_r6,Qi,_r5,PG,KS,lE,WE,Tt,_rM,_rS,Nw,NH,WM,Me],[1644,16566638,364595360,6036718,90413424,91148840,539468736,520295902,344732215,35112573,1279978902,66267374,520295902,404603196]⟩,⟨[_r5,(_t lA (_k 358)),_r1,_rU,lE,_rE,Nf,Tt,Nw,NH,WM],[14,10,7,5,6,2,3,3,5,1,3]⟩,⟨[_r6,_r5,Afa,PG,ME,KS,Ol,lE,TJ,_rE,Tt,NH,WM,Me],[5,15677,5821263,68745,1285081,274980,1640720,2467338,1714803,1642591,2463889,821298,2463889,1230545]⟩,⟨[_r6,Qi,_r5,PG,KS,Ol,Ss,_rE,Nf,lM,Tt,Nw,NH,WM],[295,2999884,873625331,1056071,16223820,96802480,72602155,96912869,53175233,218175097,145369451,242281140,60456118,145369451]⟩,⟨[_r6,Qi,BMZ,PG,KS,Rj,WE,Tt,_rM,_rS,Nw,NH,WM,Me],[548,6076646,91148840,1457806,30137808,45574420,179822912,149591334,112693005,7379611,389734374,24306858,149591334,134867732]⟩,⟨[_r6,Qi,_r5,PG,KS,Ol,lE,Nf,ATd,Tt,Nw,NH,WM,Me],[295,2999884,388576419,1056071,16223820,96802480,145572942,53175233,96912869,145369451,242281140,60456118,145369451,72602155]⟩,⟨[_r6,BMZ,(_t OK (_k 666)),PG,_r1,KS,Ol,Rj,lE,Nf,Tt,Nw,NH,WM,Me],[1,1068468,574123,_wS,259640,_wM,_wT,534234,82036,111391,287062,287058,287062,287062,_wU]⟩,⟨[_r6,(_l (_k 666) OK),BZI,PG,ME,KS,Ol,_rU,lE,_rE,Tt,RY,Nw,WM,Me],[3,2296499,4258208,_wG,BLR,_wH,_wK,2129104,3116728,_wD,_wD,2999997,4592980,_wD,_wI]⟩,⟨[_r6,(_l (_k 359) lA),(_t OK (_k 668)),PG,KS,Ol,Rj,lE,_rE,Nf,Tt,Nw,NH,WM,Me],[21,15687188,8421623,288729,1154916,6891024,7843594,4319156,2077120,2451,7326502,9403538,5249382,7326502,5168289]⟩,⟨[_r6,(_l (_k 668) OK),(_t lA (_k 360)),PG,ME,KS,Ol,_rU,lE,_rE,Tt,RY,Nw,WM,Me],[3,2296499,4258208,_wG,BLR,_wH,_wK,2129104,3116728,_wD,_wD,2999997,4592980,_wD,_wI]⟩,⟨[_r6,(_t OK (_k 670)),(_l (_k 360) lA),PG,KS,Ol,Rj,lE,_rE,Tt,RY,Nw,NH,WM,Me],[9,3607633,6720046,123741,494964,2953296,3360023,1852234,891128,3140513,2451,4031605,BLR,3140513,2214981]⟩,⟨[_r6,(_l (_k 670) OK),(_t lA (_k 361)),PG,ME,KS,Ol,_rU,lE,_rE,Tt,RY,Nw,WM,Me],[3,2296499,4258208,_wG,BLR,_wH,_wK,2129104,3116728,_wD,_wD,2999997,4592980,_wD,_wI]⟩,⟨[_r6,(_l (_k 361) lA),(_t OK (_k 672)),PG,KS,Ol,Rj,lE,_rE,Tt,RY,Nw,NH,WM,Me],[9,6720046,3607633,123741,494964,2953296,3360023,1852234,891128,3140513,2451,4031605,BLR,3140513,2214981]⟩,⟨[_r6,(_l (_k 672) OK),(_t lA (_k 362)),PG,ME,KS,Ol,_rU,lE,_rE,Tt,RY,Nw,WM,Me],[3,2296499,4258208,_wG,BLR,_wH,_wK,2129104,3116728,_wD,_wD,2999997,4592980,_wD,_wI]⟩,⟨[_r6,(_l (_k 362) lA),(_t OK (_k 674)),PG,KS,Ol,Rj,lE,_rE,Tt,RY,Nw,NH,WM,Me],[9,6720046,3607633,123741,494964,2953296,3360023,1852234,891128,3140513,2451,4031605,BLR,3140513,2214981]⟩,⟨[_r6,(_l (_k 674) OK),(_t lA (_k 363)),PG,ME,KS,Ol,_rU,lE,_rE,Tt,RY,Nw,WM,Me],[3,2296499,4258208,_wG,BLR,_wH,_wK,2129104,3116728,_wD,_wD,2999997,4592980,_wD,_wI]⟩,⟨[_r6,(_l (_k 363) lA),(_t OK (_k 676)),PG,KS,Ol,Rj,lE,_rE,Tt,RY,Nw,NH,WM,Me],[9,6720046,3607633,123741,494964,2953296,3360023,1852234,891128,3140513,2451,4031605,BLR,3140513,2214981]⟩,⟨[_r6,(_l (_k 676) OK),(_t lA (_k 364)),PG,ME,KS,Ol,_rU,lE,_rE,Tt,RY,Nw,WM,Me],[3,2296499,4258208,_wG,BLR,_wH,_wK,2129104,3116728,_wD,_wD,2999997,4592980,_wD,_wI]⟩,⟨[_r6,(_l (_k 364) lA),(_t OK (_k 677)),PG,_r1,KS,Ol,Rj,lE,Nf,Tt,Nw,NH,WM,Me],[1,1068468,574123,_wS,259640,_wM,_wT,534234,82036,111391,287062,287058,287062,287062,_wU]⟩,⟨[_r6,(_l (_k 677) OK),(_t lA (_k 365)),PG,ME,KS,Ol,_rU,lE,_rE,Tt,RY,Nw,WM,Me],[3,2296499,4258208,_wG,BLR,_wH,_wK,2129104,3116728,_wD,_wD,2999997,4592980,_wD,_wI]⟩]
private theorem I4o:FQ.AXm 0 FNb=true:=by decide+kernel
private theorem AvG (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx FNb i).rs:=FQ.AYZ e 0 FNb I4o i
private abbrev FNc:List FQ.C:=[⟨[_r6,(_l (_k 365) lA),(_t OK (_k 679)),PG,_r1,KS,Ol,Rj,lE,Nf,Tt,Nw,NH,WM,Me],[1,1068468,574123,_wS,259640,_wM,_wT,534234,82036,111391,287062,287058,287062,287062,_wU]⟩,⟨[_r6,(_l (_k 679) OK),(_t lA (_k 366)),PG,ME,KS,Ol,_rU,lE,_rE,Tt,RY,Nw,WM,Me],[3,2296499,4258208,_wG,BLR,_wH,_wK,2129104,3116728,_wD,_wD,2999997,4592980,_wD,_wI]⟩,⟨[_r6,(_l (_k 366) lA),(_t OK (_k 681)),PG,KS,Ol,Rj,lE,_rE,Nf,Tt,Nw,NH,WM,Me],[21,15687188,8421623,288729,1154916,6891024,7843594,4319156,2077120,2451,7326502,9403538,5249382,7326502,5168289]⟩,⟨[_r6,(_l (_k 681) OK),(_t lA (_k 367)),PG,ME,KS,Ol,_rU,lE,_rE,Tt,RY,Nw,WM,Me],[3,2296499,4258208,_wG,BLR,_wH,_wK,2129104,3116728,_wD,_wD,2999997,4592980,_wD,_wI]⟩,⟨[_r6,(_l (_k 367) lA),PG,ME,KS,Ol,Rj,lE,_rE,Tt,RY,Nw,NH,WM,Me],[14,31354,192486,3607633,769944,4594016,15677,6889734,4592984,6889483,4813990,11482411,2296499,6889483,3445526]⟩,⟨[_r6,_r5,PG,ME,KS,Ol,lE,_rE,Nf,Tt,Adn,Nw,NH,Me],[5,15677,68745,2999884,274980,1640720,2467338,1642591,1714803,2463889,2463889,4106460,821298,1230545]⟩,⟨[_r6,Qi,_r5,KS,Ol,Ss,AZI,Nf,Tt,_rM,_rS,Nw,WM,Me],[2,27498,593874,109992,656288,182428,219986,285122,602296,428719,100711,1441162,602296,309790]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 657 OK) (_m 4349 OX)) (_m (-4999) OB)) (_m (-2919) Os)) (_m 658 Qh)) (_m (-9999) QN)) (_m 1947 Rw)) (_m 1 (_k 0))) (_m 1461 SQ)) (_m 329 QX)) (_m 0 Xw)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 657 OK) (_m 4349 OX)) (_m (-4999) OB)) (_m (-2919) Os)) (_m 658 Qh)) (_m (-9999) QN)) (_m 1947 Rw)) (_m 1 (_k 0))) (_m 1461 SQ)) (_m 329 QX)))],[1,1]⟩,⟨[Apz,XK,KS,Oi,_rP,Nf,_rL,WE,Nw,_rQ,NH,Me],[5,-21745,1645,14595,27396,27391,21745,9735,24995,13728,5651,7305]⟩,⟨[Apz,XK,ME,KS,Oi,_rV,Nf,_rL,WE,Nw,NH,Me],[1,-4349,9124,329,2919,4568,9123,4349,_wk,Qx,219,_wl]⟩,⟨[Apz,XK,Yy,ME,KS,Rj,Oi,XA,Nf,Z8,WE,Nw,Me],[1,-657,8698,10000,329,4349,2919,657,PV,657,_wk,650,_wl]⟩,⟨[Apz,ME,KS,Oi,RY,XV,UF,WE,Nw,NH,Me],[1,1,329,2919,9123,4568,219,_wk,Qx,219,_wl]⟩,⟨[Apz,_rO,ME,KS,Rj,Oi,XV,tS,Nf,UF,WE,Me],[1,VN,10657,329,Qx,2919,7,657,PV,657,_wk,_wl]⟩,⟨[Apz,Yy,ME,KS,Rj,Oi,RY,_rX,UF,WE,NH,Me],[1,VN,1,329,Qx,2919,9123,431,219,_wk,219,_wl]⟩,⟨[Apz,_r1,KS,Oi,_rY,Nf,_rZ,WE,Nw,NH,Me],[1,6864,329,2919,6852,6851,4349,_wk,Qx,2503,_wl]⟩,⟨[Apz,Yy,ME,KS,Rj,Oi,RY,tS,UF,WE,NH,Me],[2,19996,1295,658,VN,5838,19970,1293,1300,3894,7,2922]⟩,⟨[Apz,_rO,ME,KS,Rj,Oi,tS,Nf,UF,WE,NH,Me],[2,19996,21265,658,VN,5838,1293,19970,1300,3894,7,2922]⟩,⟨[Apz,XK,KS,Ol,Oi,_rP,Nf,_rL,Nw,_rQ,NH,Me],[5,-12010,1645,9735,14595,27396,27391,21745,24995,13728,5651,7305]⟩,⟨[Apz,XK,ME,KS,Ol,Oi,_rV,Nf,_rL,Nw,NH,Me],[1,-2402,9124,329,_wk,2919,4568,9123,4349,Qx,219,_wl]⟩,⟨[Apz,XK,ME,KS,Oi,XA,Nf,WE,Z8,Nw,vJ,Me],[1,-657,10000,329,2919,657,PV,_wk,657,Qx,4349,_wl]⟩,⟨[Apz,XK,ME,KS,Ol,Oi,XA,RY,XV,_rG,Nw,Me],[1,-24,1,329,_wk,2919,657,PV,4349,657,Qx,_wl]⟩,⟨[Apz,XK,_rO,ME,KS,Ol,Rj,Oi,XV,tS,Nf,_rG,Me],[1,-24,VN,10657,329,_wk,Qx,2919,7,657,PV,657,_wl]⟩,⟨[Apz,XK,Yy,ME,KS,Ol,Rj,Oi,XA,RY,_rX,_rG,Me],[1,-24,VN,1,329,_wk,Qx,2919,657,PV,650,657,_wl]⟩,⟨[Apz,XK,KS,Ol,Oi,XA,RY,_rY,Nf,_rG,Nw,Me],[1,-24,329,_wk,2919,5006,5651,4349,4348,657,Qx,_wl]⟩,⟨[Apz,XK,Yy,ME,KS,Ol,Rj,Oi,XA,RY,tS,_rG,Me],[1,-24,VN,651,329,_wk,Qx,2919,7,PV,650,657,_wl]⟩,⟨[Apz,XK,ME,Ol,Oi,XA,RY,XV,qW,Z8,Nw,Me],[1,-26,1,_wk,2919,657,PV,4349,329,657,Qx,_wl]⟩,⟨[Apz,XK,_rO,ME,Ol,Rj,Oi,XV,tS,Nf,qW,Z8,Me],[1,-26,VN,10657,_wk,Qx,2919,7,657,PV,329,657,_wl]⟩,⟨[Apz,XK,Yy,ME,Ol,Rj,Oi,XA,RY,_rX,qW,Z8,Me],[1,-26,VN,1,_wk,Qx,2919,657,PV,650,329,657,_wl]⟩,⟨[Apz,XK,Ol,Oi,XA,RY,_rY,Nf,qW,Z8,Nw,Me],[1,-26,_wk,2919,5006,5651,4349,4348,329,657,Qx,_wl]⟩,⟨[Apz,XK,Yy,ME,Ol,Rj,Oi,XA,RY,tS,qW,Z8,Me],[1,-26,VN,651,_wk,Qx,2919,7,PV,650,329,657,_wl]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 657 OK) (_m 4349 OX)) (_m (-4999) OB)) (_m (-2919) Os)) (_m 658 Qh)) (_m (-9999) QN)) (_m 1947 Rw)) (_m 1 OB)) (_m 1461 SQ)) (_m 329 QX)) (_m 0 Xw)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 657 OK) (_m 4349 OX)) (_m (-4999) OB)) (_m (-2919) Os)) (_m 658 Qh)) (_m (-9999) QN)) (_m 1947 Rw)) (_m 1 OB)) (_m 1461 SQ)) (_m 329 QX)))],[1,1]⟩,⟨[_r9,XK,ME,KS,Ol,lE,Nf,AVN,Nw,_rQ,Me],[1,-3773,10000,329,_wk,1430,PV,4349,4998,657,_wl]⟩]
private theorem I4p:FQ.AXm 0 FNc=true:=by decide+kernel
private theorem Aqd (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx FNc i).rs:=FQ.AYZ e 0 FNc I4p i
private abbrev FNd:List FQ.C:=[⟨[_r9,XK,Yy,ME,KS,Rj,Ss,_rJ,UF,_r3,RY,Nw,NH],[1,-24,9136,1,329,4568,_wl,489,219,_wk,9123,430,219]⟩,⟨[_r9,XK,_rO,ME,KS,Rj,Ss,_rJ,Nf,UF,_r3,Nw,NH],[1,-24,9136,9124,329,4568,_wl,489,9123,219,_wk,430,219]⟩,⟨[_r9,XK,KS,TJ,Ss,_rJ,Nf,UF,ZL,AWM,Nw,NH],[1,-2645,329,4556,_wl,489,4567,219,_wk,2621,9554,219]⟩,⟨[_r9,XK,ME,KS,_rT,Nf,UF,ZL,lM,Nw,vJ,NH],[1,-3912,7177,329,_wl,9123,219,_wk,489,4998,2621,219]⟩,⟨[_r9,XK,Yy,Ay5,KS,Rj,Ss,_rJ,UF,_r3,RY,Nw,NH],[3,-72,27410,3,987,13705,4383,1467,658,5841,27365,1289,658]⟩,⟨[_r9,XK,Ay5,KS,Ss,_rJ,Nf,UF,_r3,XV,Nw,NH],[7,-168,27372,2303,10227,3423,27365,10657,13629,41100,34986,10657]⟩,⟨[_r9,XK,Ay5,KS,Ss,_rJ,Nf,UF,ZL,AWM,Nw,NH],[2,-6429,3417,658,2922,978,13690,1577,3894,6381,9996,1577]⟩,⟨[_r9,XK,Ay5,KS,lM,_rT,Nf,UF,ZL,Nw,vJ,NH],[7,-27384,21531,2303,3423,10227,35153,8710,13629,34986,25524,8710]⟩,⟨[_r9,XK,Yy,Ay5,BSX,KS,Rj,_rK,Ss,UF,RY,_rW,NH],[1,-6,9996,1290,1289,329,4998,1458,_wl,649,7403,_wk,649]⟩,⟨[_r9,XK,_r8,Afa,KS,_rK,Ss,UF,RY,_rW,vJ,NH],[1,-6,1,4998,329,1458,_wl,219,9123,_wk,4568,219]⟩,⟨[Yy,QH,(_t OK (_k 0)),_r1,Rj,Nf,UF,NH],[2,1,3,7,1,3,1,1]⟩,⟨[_r9,XK,Yy,_r8,BNp,KS,Rj,_rK,Ss,RY,_rW,Nw],[1,-6,8698,658,657,329,4349,1458,_wl,PV,_wk,649]⟩,⟨[_r9,XK,Ay5,KS,_rK,Ss,Nf,UF,XV,_rW,Nw,NH],[7,-42,27372,2303,10206,10227,27365,10657,41100,13629,34986,10657]⟩,⟨[_r9,XK,Yy,BPY,ME,KS,Rj,Ss,_rJ,_r3,RY,Nw],[1,-24,8698,657,658,329,4349,_wl,489,_wk,PV,649]⟩,⟨[_r9,XK,KS,Ss,_rJ,Nf,UF,ZL,AWM,RY,Nw,NH],[1,-2645,329,_wl,489,4567,219,_wk,2621,4556,4998,219]⟩,⟨[_r9,XK,BPY,KS,lM,_rT,Nf,ZL,RY,Nw,vJ],[1,-3912,657,329,489,_wl,1289,_wk,8710,4998,2402]⟩,⟨[_r9,XK,Yy,BPY,ME,KS,Rj,_rK,Ss,RY,_rW,Nw],[1,-6,8698,657,658,329,4349,1458,_wl,PV,_wk,649]⟩,⟨[_r9,XK,BPY,_rO,Aaf,KS,Rj,Ss,_rJ,Nf,ZL,Nw],[1,-24,657,4804,8710,329,2402,_wl,489,1289,_wk,2596]⟩,⟨[_r9,XK,BPY,Aaf,KS,lM,_rT,Nf,ZL,XV,Nw],[1,-3912,657,8710,329,489,_wl,1289,_wk,2402,4998]⟩,⟨[_r9,XK,_rO,Aaf,ME,KS,Rj,_rK,Ss,UF,_rW,Nw,NH],[1,-6,9136,9123,1,329,4568,1458,_wl,219,_wk,430,219]⟩,⟨[_rO,(_l (_k 1) QN),(_t OK (_k 3)),Rj,TJ,Nf,UF,NH],[2,8,3,1,1,3,1,1]⟩,⟨[_r9,XK,_rO,Bh7,ME,KS,Rj,TJ,Ss,_rJ,_r3,Nw],[1,-24,8698,657,658,329,4349,PV,_wl,489,_wk,10648]⟩,⟨[_r9,XK,KS,TJ,lM,_rT,Nf,UF,ZL,XV,Nw,NH],[1,-3912,329,7177,489,_wl,1946,219,_wk,2621,12175,219]⟩,⟨[_r9,XK,_rO,Bh7,ME,KS,Rj,_rK,Ss,Nf,_rW,Nw],[1,-6,8698,657,10657,329,4349,1458,_wl,PV,_wk,649]⟩,⟨[_r9,XK,KS,lE,TJ,Nf,_rZ,ZL,AYK,Nw,NH,WM,Me],[5,-19875,1645,10866,17538,17593,4147,9735,7863,42528,3716,7863,7305]⟩,⟨[_r9,XK,KS,lE,TJ,Nf,UF,ZL,AT5,Nw,NH,Me],[1,-1354,329,4270,4556,4567,219,_wk,2621,9554,219,_wl]⟩,⟨[_r9,XK,KS,Ol,TJ,Ss,lM,Nf,Tt,_rM,Nw,NH,WM],[6,-43462,1974,11682,9940,8766,11276,10006,10012,8041,39928,1971,10012]⟩,⟨[_r9,XK,KS,lE,TJ,WE,Nf,Tt,_rM,Nw,NH,WM,Me],[6,-10040,1974,2510,9940,11682,10006,10012,8041,39928,1971,10012,8766]⟩,⟨[_r9,XK,KS,Ol,lE,_rE,Nf,Tt,RY,Nw,NH,WM,Me],[5,-1312,1645,9735,12813,8041,13699,13704,13644,24990,5663,13704,7305]⟩,⟨[_r9,XK,ME,KS,Ol,lE,_rE,Nf,Tt,Adn,Nw,NH,Me],[5,-1312,13644,1645,9735,12813,8041,27343,13704,13704,24990,5663,7305]⟩,⟨[_r9,XK,ME,KS,Ol,Ss,AZI,Nf,Tt,_rM,Nw,WM,Me],[3,-6406,3656,987,5841,1373,1971,7345,3692,5663,14994,3692,3010]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1320 OK) (_m 8686 OX)) (_m (-9999) OB)) (_m (-5906) Os)) (_m 1321 Qh)) (_m (-9999) QN)) (_m 3938 Rw)) (_m 1 (_k 0))) (_m 2954 SQ)) (_m 661 QX)) (_m 0 Xw)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1320 OK) (_m 8686 OX)) (_m (-9999) OB)) (_m (-5906) Os)) (_m 1321 Qh)) (_m (-9999) QN)) (_m 3938 Rw)) (_m 1 (_k 0))) (_m 2954 SQ)) (_m 661 QX)))],[1,1]⟩]
private theorem I4q:FQ.AXm 0 FNd=true:=by decide+kernel
private theorem A0P (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx FNd i).rs:=FQ.AYZ e 0 FNd I4q i
private abbrev FNe:List FQ.C:=[⟨[AYI,_rH,KS,Oi,_rP,Nf,_rL,WE,Nw,_rQ,NH,Me],[5,-43430,3305,29530,44744,44739,43430,19690,49995,47402,1314,14770]⟩,⟨[AYI,_rH,ME,KS,Oi,_rV,Nf,_rL,WE,Nw,NH,Me],[1,-8686,8240,661,5906,9126,8239,8686,3938,PV,440,2954]⟩,⟨[AYI,_rH,ME,KS,Oi,XA,Nf,Z8,WE,Nw,vJ,Me],[1,-1320,10000,661,5906,1320,PV,1320,3938,PV,8686,2954]⟩,⟨[AYI,ME,KS,Oi,XV,Nf,UF,WE,Nw,NH,Me],[1,8240,661,5906,9126,8239,440,3938,PV,440,2954]⟩,⟨[AYI,Yy,ME,KS,Rj,Oi,RY,_rX,UF,WE,NH,Me],[1,19998,1,661,PV,5906,8239,873,440,3938,440,2954]⟩,⟨[AYI,_r1,KS,Oi,_rY,Nf,_rZ,WE,Nw,NH,Me],[1,23701,661,5906,13689,13688,8686,3938,PV,5003,2954]⟩,⟨[AYI,Yy,ME,KS,Rj,Oi,RY,tS,UF,WE,NH,Me],[2,39996,2621,1322,19998,11812,19970,2619,2626,7876,7,5908]⟩,⟨[AYI,ME,KS,Oi,XV,tS,Nf,UF,WE,Nw,Me],[1,11320,661,5906,10006,1320,PV,1320,3938,PV,2954]⟩,⟨[AYI,_rH,KS,Ol,Oi,_rP,Nf,_rL,Nw,_rQ,NH,Me],[5,-23740,3305,19690,29530,44744,44739,43430,49995,47402,1314,14770]⟩,⟨[AYI,_rH,ME,KS,Ol,Oi,_rV,Nf,_rL,Nw,NH,Me],[1,-4748,8240,661,3938,5906,9126,8239,8686,PV,440,2954]⟩,⟨[AYI,_rH,ME,KS,Oi,XA,Nf,WE,Z8,Nw,vJ,Me],[1,-1320,10000,661,5906,1320,PV,3938,1320,PV,8686,2954]⟩,⟨[AYI,_rH,ME,KS,Ol,Oi,XA,RY,XV,_rG,Nw,Me],[1,-22,1,661,3938,5906,1320,PV,8686,1320,PV,2954]⟩,⟨[AYI,_rH,ME,KS,Ol,Oi,XV,tS,Nf,_rG,Nw,Me],[1,-22,11320,661,3938,5906,10006,1320,PV,1320,PV,2954]⟩,⟨[AYI,_rH,Yy,ME,KS,Ol,Rj,Oi,XA,RY,_rX,_rG,Me],[1,-22,19998,1,661,3938,PV,5906,1320,PV,1313,1320,2954]⟩,⟨[AYI,_rH,KS,Ol,Oi,XA,RY,_rY,Nf,_rG,Nw,Me],[1,-22,661,3938,5906,10006,1314,8686,8685,1320,PV,2954]⟩,⟨[AYI,_rH,Yy,ME,KS,Ol,Rj,Oi,XA,RY,tS,_rG,Me],[1,-22,19998,1314,661,3938,PV,5906,7,PV,1313,1320,2954]⟩,⟨[AYI,_rH,ME,Ol,Oi,XA,RY,XV,qW,Z8,Nw,Me],[1,-26,1,3938,5906,1320,PV,8686,661,1320,PV,2954]⟩,⟨[AYI,_rH,ME,Ol,Oi,XV,tS,Nf,qW,Z8,Nw,Me],[1,-26,11320,3938,5906,10006,1320,PV,661,1320,PV,2954]⟩,⟨[AYI,_rH,Yy,ME,Ol,Rj,Oi,XA,RY,_rX,qW,Z8,Me],[1,-26,19998,1,3938,PV,5906,1320,PV,1313,661,1320,2954]⟩,⟨[AYI,_rH,Ol,Oi,XA,RY,_rY,Nf,qW,Z8,Nw,Me],[1,-26,3938,5906,10006,1314,8686,8685,661,1320,PV,2954]⟩,⟨[AYI,_rH,Yy,ME,Ol,Rj,Oi,XA,RY,tS,qW,Z8,Me],[1,-26,19998,1314,3938,PV,5906,7,PV,1313,661,1320,2954]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1320 OK) (_m 8686 OX)) (_m (-9999) OB)) (_m (-5906) Os)) (_m 1321 Qh)) (_m (-9999) QN)) (_m 3938 Rw)) (_m 1 OB)) (_m 2954 SQ)) (_m 661 QX)) (_m 0 Xw)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1320 OK) (_m 8686 OX)) (_m (-9999) OB)) (_m (-5906) Os)) (_m 1321 Qh)) (_m (-9999) QN)) (_m 3938 Rw)) (_m 1 OB)) (_m 2954 SQ)) (_m 661 QX)))],[1,1]⟩,⟨[AS8,_rH,ME,KS,Ol,lE,Nf,AVN,Nw,_rQ,Me],[1,-7182,10000,661,3938,2780,PV,8686,VN,1320,2954]⟩,⟨[AS8,_rH,Yy,ME,KS,Rj,Ss,_rJ,UF,_r3,RY,Nw,NH],[1,-16,18252,1,661,9126,2954,986,440,3938,8239,872,440]⟩,⟨[AS8,_rH,ME,KS,Ss,_rJ,Nf,UF,_r3,XV,Nw,NH],[1,-16,8240,661,2954,986,8239,440,3938,9126,VN,440]⟩,⟨[AS8,_rH,_r1,KS,Ss,_rJ,Nf,UF,ZL,AWM,Nw,NH],[1,-5204,886,661,2954,986,9125,440,3938,5188,VN,440]⟩,⟨[AS8,_rH,ME,KS,_rT,Nf,UF,ZL,lM,Nw,vJ,NH],[1,-7888,4302,661,2954,8239,440,3938,986,VN,5188,440]⟩,⟨[AS8,_rH,Yy,Ay5,KS,Rj,Ss,_rJ,UF,_r3,RY,Nw,NH],[3,-48,54758,3,1983,27379,8862,2958,1321,11814,24713,2615,1321]⟩,⟨[AS8,_rH,Ay5,KS,Ss,_rJ,Nf,UF,_r3,XV,Nw,NH],[7,-112,24720,4627,20678,6902,24713,11320,27566,72122,69986,11320]⟩,⟨[AS8,_rH,Ay5,KS,lM,_rT,Nf,UF,ZL,Nw,vJ,NH],[7,-55216,12906,4627,6902,20678,40465,7382,27566,69986,40618,7382]⟩,⟨[AS8,_rH,Yy,Ay5,BSX,KS,Rj,_rK,Ss,UF,RY,_rW,NH],[1,-4,19996,2616,2615,661,VN,2952,2954,1312,4751,3938,1312]⟩,⟨[AS8,_rH,_r8,Afa,KS,_rK,Ss,UF,RY,_rW,vJ,NH],[1,-4,1,VN,661,2952,2954,440,8239,3938,9126,440]⟩]
private theorem I4r:FQ.AXm 0 FNe=true:=by decide+kernel
private theorem ArQ (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx FNe i).rs:=FQ.AYZ e 0 FNe I4r i
private abbrev FNf:List FQ.C:=[⟨[AS8,_rH,Yy,_r8,BNp,KS,Rj,_rK,Ss,RY,_rW,Nw],[1,-4,17372,1321,1320,661,8686,2952,2954,PV,3938,1312]⟩,⟨[AS8,_rH,Ay5,KS,_rK,Ss,Nf,UF,XV,_rW,Nw,NH],[7,-28,24720,4627,20664,20678,24713,11320,72122,27566,69986,11320]⟩,⟨[AS8,_rH,Yy,BPY,ME,KS,Rj,Ss,_rJ,_r3,RY,Nw],[1,-16,17372,1320,1321,661,8686,2954,986,3938,PV,1312]⟩,⟨[AS8,_rH,ME,KS,TJ,Ss,_rJ,UF,_r3,XV,Nw,NH],[1,-16,1,661,8239,2954,986,440,3938,9126,18237,440]⟩,⟨[AS8,_rH,BPY,KS,Ss,_rJ,Nf,UF,ZL,AWM,Nw,NH],[4,-20373,1329,2644,11816,3944,34728,1317,15752,20309,39992,1317]⟩,⟨[AS8,_rH,ME,KS,lM,_rT,Nf,UF,ZL,Nw,vJ,NH],[1,-7888,4302,661,986,2954,8239,440,3938,VN,5188,440]⟩,⟨[AS8,_rH,Yy,BPY,ME,KS,Rj,_rK,Ss,RY,_rW,Nw],[1,-4,17372,1320,1321,661,8686,2952,2954,PV,3938,1312]⟩,⟨[AS8,_rH,ME,KS,_rK,Ss,Nf,UF,XV,_rW,Nw,NH],[1,-4,8240,661,2952,2954,8239,440,9126,3938,VN,440]⟩,⟨[AS8,_rH,_r1,KS,lE,Nf,_rZ,ZL,AYK,Nw,NH,WM,Me],[5,-38460,14806,3305,21288,35249,8176,19690,15564,49990,7388,15564,14770]⟩,⟨[AS8,_rH,_r1,KS,lE,Nf,UF,ZL,AT5,Nw,NH,Me],[1,-2504,886,661,8408,9125,440,3938,5188,VN,440,2954]⟩,⟨[AS8,_rH,KS,Ol,Ss,lM,Nf,Tt,_rM,_rS,Nw,NH,WM],[3,-41986,1983,11814,8862,11156,14009,14012,2017,2003,25988,1980,14012]⟩,⟨[AS8,_rH,KS,lE,WE,Nf,Tt,_rM,_rS,Nw,NH,WM,Me],[3,-9176,1983,2294,11814,14009,14012,2017,2003,25988,1980,14012,8862]⟩,⟨[AS8,_rH,_r1,KS,Ol,Ss,_rE,Nf,lM,Tt,Nw,NH,WM],[5,-160938,22682,3305,19690,14770,16052,27373,39996,27378,49990,11326,27378]⟩,⟨[AS8,BSY,KS,Rj,Nf,WE,Tt,_rM,_rS,Nw,NH,WM,Me],[2,4588,1322,2294,7810,7876,7812,1727,953,15796,1320,7812,5908]⟩,⟨[AS8,_rH,_r1,KS,Ol,lE,Nf,ATd,Tt,Nw,NH,WM,Me],[5,-65162,22682,3305,19690,25226,27373,16052,27378,49990,11326,27378,14770]⟩,⟨[AS8,_rH,_r1,KS,Ol,lM,Ss,_rE,Nf,Tt,Nw,NH,WM],[5,-160938,22682,3305,19690,39996,14770,16052,27373,27378,49990,11326,27378]⟩,⟨[AS8,_rH,BSY,KS,Ol,Rj,_rK,Ss,AT6,Tt,RY,Nw,NH,WM],[3,76072,54746,1983,11814,27373,8850,8862,1318,3,24713,2621,1321,3]⟩,⟨[AS8,BSY,_r1,KS,Ol,Rj,lE,_rE,Nf,Tt,Adn,Nw,NH,Me],[7,954,31087,4627,27566,477,34744,22282,38036,38043,38043,69509,15761,20678]⟩,⟨[AS8,_rH,KS,Ol,Ss,AZI,Nf,Tt,_rM,_rS,Nw,WM,Me],[3,-11882,1983,11814,2986,3960,11897,11900,4525,2267,25460,11900,5876]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 712 OK) (_m 4531 OX)) (_m (-5237) OB)) (_m (-3066) Os)) (_m 713 Qh)) (_m (-9999) QN)) (_m 2045 Rw)) (_m 712 (_k 0))) (_m 1535 SQ)) (_m 357 QX)) (_m 0 Xw)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 712 OK) (_m 4531 OX)) (_m (-5237) OB)) (_m (-3066) Os)) (_m 713 Qh)) (_m (-9999) QN)) (_m 2045 Rw)) (_m 712 (_k 0))) (_m 1535 SQ)) (_m 357 QX)))],[1,1]⟩,⟨[AW0,Yo,KS,Oi,_rP,Nf,_rL,WE,Nw,_rQ,NH,Me],[5,-22655,1785,15330,28124,28119,22655,10225,26185,15277,5469,7675]⟩,⟨[AW0,Yo,ME,KS,Oi,_rV,Nf,_rL,WE,Nw,NH,Me],[3,-13593,27152,1071,9198,14305,27149,13593,6135,15711,712,4605]⟩,⟨[AW0,Yo,ME,KS,Oi,XA,RY,XV,Z8,WE,Nw,Me],[1,-712,1,357,3066,712,PV,4531,712,_wu,5237,1535]⟩,⟨[AW0,Yo,ME,KS,Oi,XV,tS,Nf,Z8,WE,Nw,Me],[1,-712,10712,357,3066,5243,712,PV,712,_wu,5237,1535]⟩,⟨[AW0,Yo,Yy,ME,KS,Rj,Oi,XA,RY,_rX,Z8,WE,Me],[1,-712,10474,1,357,5237,3066,712,PV,706,712,_wu,1535]⟩,⟨[AW0,Yo,KS,Oi,XA,RY,_rY,Nf,Z8,WE,Nw,Me],[1,-712,357,3066,5243,5469,4531,4530,712,_wu,5237,1535]⟩,⟨[AW0,Yo,Yy,ME,KS,Rj,Oi,XA,RY,tS,Z8,WE,Me],[1,-712,10474,707,357,5237,3066,6,PV,706,712,_wu,1535]⟩,⟨[AW0,ME,KS,Oi,RY,XV,UF,WE,Nw,NH,Me],[3,3,1071,9198,27149,14305,712,6135,15711,712,4605]⟩,⟨[AW0,_rO,ME,KS,Rj,Oi,XV,tS,Nf,UF,WE,Me],[1,10474,10712,357,5237,3066,6,712,PV,712,_wu,1535]⟩,⟨[AW0,Yy,ME,KS,Rj,Oi,RY,_rX,UF,WE,NH,Me],[3,31422,3,1071,15711,9198,27149,1406,712,6135,712,4605]⟩,⟨[AW0,_r1,KS,Oi,_rY,Nf,_rZ,WE,Nw,NH,Me],[2,15277,714,6132,14305,14303,9062,4090,10474,5243,3070]⟩,⟨[AW0,Yy,ME,KS,Rj,Oi,RY,tS,UF,WE,NH,Me],[1,10474,704,357,5237,3066,9987,703,706,_wu,3,1535]⟩]
private theorem I4s:FQ.AXm 0 FNf=true:=by decide+kernel
private theorem Avl (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx FNf i).rs:=FQ.AYZ e 0 FNf I4s i
private abbrev FNg:List FQ.C:=[⟨[AW0,_rO,ME,KS,Rj,Oi,tS,Nf,UF,WE,NH,Me],[1,10474,10691,357,5237,3066,703,9987,706,_wu,3,1535]⟩,⟨[AW0,Yo,KS,Ol,Oi,_rP,Nf,_rL,Nw,_rQ,NH,Me],[5,-12430,1785,10225,15330,28124,28119,22655,26185,15277,5469,7675]⟩,⟨[AW0,Yo,ME,KS,Ol,Oi,_rV,Nf,_rL,Nw,NH,Me],[3,-7458,27152,1071,6135,9198,14305,27149,13593,15711,712,4605]⟩,⟨[AW0,Yo,ME,KS,Oi,XA,RY,WE,Z8,Nw,vJ,Me],[1,-712,1,357,3066,712,PV,_wu,712,5237,4531,1535]⟩,⟨[AW0,Yo,ME,KS,Oi,XV,tS,Nf,WE,Z8,Nw,Me],[1,-712,10712,357,3066,5243,712,PV,_wu,712,5237,1535]⟩,⟨[AW0,Yo,ME,KS,Ol,Oi,XA,RY,XV,_rG,Nw,Me],[1,-91,1,357,_wu,3066,712,PV,4531,712,5237,1535]⟩,⟨[AW0,Yo,_rO,ME,KS,Ol,Rj,Oi,XV,tS,Nf,_rG,Me],[1,-91,10474,10712,357,_wu,5237,3066,6,712,PV,712,1535]⟩,⟨[AW0,Yo,Yy,ME,KS,Ol,Rj,Oi,XA,RY,_rX,_rG,Me],[1,-91,10474,1,357,_wu,5237,3066,712,PV,706,712,1535]⟩,⟨[AW0,Yo,KS,Ol,Oi,XA,RY,_rY,Nf,_rG,Nw,Me],[1,-91,357,_wu,3066,5243,5469,4531,4530,712,5237,1535]⟩,⟨[AW0,Yo,Yy,ME,KS,Ol,Rj,Oi,XA,RY,tS,_rG,Me],[1,-91,10474,707,357,_wu,5237,3066,6,PV,706,712,1535]⟩,⟨[AW0,Yo,ME,Ol,Oi,XA,RY,XV,qW,Z8,Nw,Me],[1,-95,1,_wu,3066,712,PV,4531,357,712,5237,1535]⟩,⟨[AW0,Yo,_rO,ME,Ol,Rj,Oi,XV,tS,Nf,qW,Z8,Me],[1,-95,10474,10712,_wu,5237,3066,6,712,PV,357,712,1535]⟩,⟨[AW0,Yo,Yy,ME,Ol,Rj,Oi,XA,RY,_rX,qW,Z8,Me],[1,-95,10474,1,_wu,5237,3066,712,PV,706,357,712,1535]⟩,⟨[AW0,Yo,Ol,Oi,XA,RY,_rY,Nf,qW,Z8,Nw,Me],[1,-95,_wu,3066,5243,5469,4531,4530,357,712,5237,1535]⟩,⟨[AW0,Yo,Yy,ME,Ol,Rj,Oi,XA,RY,tS,qW,Z8,Me],[1,-95,10474,707,_wu,5237,3066,6,PV,706,357,712,1535]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 712 OK) (_m 4531 OX)) (_m (-5237) OB)) (_m (-3066) Os)) (_m 713 Qh)) (_m (-9999) QN)) (_m 2045 Rw)) (_m 712 OB)) (_m 1535 SQ)) (_m 357 QX)) (_m 0 Xw)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 712 OK) (_m 4531 OX)) (_m (-5237) OB)) (_m (-3066) Os)) (_m 713 Qh)) (_m (-9999) QN)) (_m 2045 Rw)) (_m 712 OB)) (_m 1535 SQ)) (_m 357 QX)))],[1,1]⟩,⟨[ASC,Yo,ME,KS,Ol,lE,Nf,AVN,Nw,_rQ,Me],[1,-3815,10000,357,_wu,1465,PV,4531,4525,712,1535]⟩,⟨[ASC,Yo,Yy,KS,Rj,Ss,_rJ,UF,ZL,_r3,RY,vJ,NH],[3,-84,27150,1071,13575,4605,1542,712,3,6132,27149,727,712]⟩,⟨[ASC,Yo,_rO,ME,KS,Rj,TJ,Ss,_rJ,Nf,UF,_r3,NH],[3,-84,28610,26422,1071,14305,730,4605,1542,26419,712,6135,712]⟩,⟨[ASC,Yo,KS,TJ,Ss,_rJ,Nf,UF,ZL,AWM,Nw,NH],[3,-8254,1071,12847,4605,1542,14302,712,6135,8170,26422,712]⟩,⟨[ASC,Yo,ME,KS,_rT,Nf,UF,ZL,lM,Nw,vJ,NH],[3,-12336,21017,1071,4605,27149,712,6135,1542,13575,8170,712]⟩,⟨[ASC,Yo,KS,Ss,_rJ,Nf,UF,ZL,AWM,RY,Nw,NH],[3,-8254,1071,4605,1542,14302,712,6135,8170,12847,13575,712]⟩,⟨[ASC,Yo,KS,lM,_rT,Nf,UF,ZL,RY,Nw,vJ,NH],[3,-12336,1071,1542,4605,6132,712,6135,21017,13575,8170,712]⟩,⟨[ASC,Yo,Yy,ME,KS,Rj,_rK,Ss,UF,RY,_rW,vJ,NH],[3,-18,27150,3,1071,13575,4593,4605,712,27149,6135,730,712]⟩,⟨[ASC,Yo,KS,TJ,lM,_rT,Nf,UF,ZL,XV,Nw,NH],[3,-12336,1071,21017,1542,4605,6132,712,6135,8170,34592,712]⟩,⟨[ASC,Yo,_rO,ME,KS,Rj,TJ,_rK,Ss,Nf,UF,_rW,NH],[3,-18,28610,26422,1071,14305,730,4593,4605,26419,712,6135,712]⟩,⟨[ASC,Yo,KS,lE,TJ,Nf,_rZ,ZL,AYK,Nw,NH,WM,Me],[1,-4086,357,2247,3193,3678,852,_wu,1634,7718,782,1634,1535]⟩,⟨[ASC,Yo,(_t lA (_k 8)),KS,_rU,lE,Nf,UF,ZL,AT5,Nw,NH,Me],[3,-29782,25694,1071,12847,38971,27149,712,6135,21017,26422,712,4605]⟩,⟨[ASC,Yo,(_l (_k 8) lA),ME,KS,Rj,Ss,Nf,UF,ZL,Nw,NH,Me],[3,12252,16340,21017,1071,8170,3063,27149,712,6135,5405,712,1542]⟩,⟨[ASC,Yo,KS,Ol,TJ,Ss,lM,Nf,Tt,_rM,Nw,NH,WM],[3,-22589,1071,6135,3785,4605,5893,5240,5243,4175,17360,1068,5243]⟩,⟨[ASC,Yo,KS,lE,TJ,WE,Nf,Tt,_rM,Nw,NH,WM,Me],[3,-5152,1071,1288,3785,6135,5240,5243,4175,17360,1068,5243,4605]⟩,⟨[ASC,Yo,ME,KS,Ol,Ss,_rE,Nf,lM,Tt,Nw,NH,WM],[1,-16993,2375,357,_wu,1535,1670,5235,4191,2861,4525,1191,2861]⟩]
private theorem I4t:FQ.AXm 0 FNg=true:=by decide+kernel
private theorem AyM (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx FNg i).rs:=FQ.AYZ e 0 FNg I4t i
private abbrev FNh:List FQ.C:=[⟨[ASC,BPV,KS,Rj,TJ,Nf,WE,Tt,_rM,Nw,NH,WM,Me],[1,1288,357,644,2335,1532,_wu,1533,1177,6216,356,1533,1535]⟩,⟨[ASC,Yo,ME,KS,Ol,lE,Nf,ATd,Tt,Nw,NH,WM,Me],[1,-6909,2375,357,_wu,2656,5235,1670,2861,4525,1191,2861,1535]⟩,⟨[ASC,Yo,KS,Ol,lM,Ss,_rE,Nf,Tt,RY,Nw,NH,WM],[1,-16993,357,_wu,4191,1535,1670,2860,2861,2375,4525,1191,2861]⟩,⟨[ASC,Yo,BPV,BSX,KS,Ol,Rj,_rK,Ss,AT6,Tt,RY,NH,WM],[1,12441,9050,145,357,_wu,4525,1239,1535,140,146,8855,286,146]⟩,⟨[ASC,Yo,BSX,BMY,KS,Ol,_rU,lE,_rE,Tt,Adn,Nw,NH,Me],[4,-74206,27145,52350,1428,8180,26175,42034,17150,27149,27149,44275,PV,6140]⟩,⟨[ASC,Yo,ME,KS,Ol,lM,Ss,_rE,Nf,Tt,Adn,Nw,NH],[1,-16993,2375,357,_wu,4191,1535,1670,5235,2861,2861,4525,1191]⟩,⟨[ASC,Yo,BHM,ME,KS,Ol,Rj,TJ,_rK,Ss,Nf,AT6,BXf,Bdg],[1,16445,11910,9282,357,_wu,5955,1430,2955,1535,8569,712,712,712]⟩,⟨[ASC,Yo,_r8,KS,Ol,Ss,_rE,Nf,lM,Tt,Nw,NH,WM],[1,-16993,2375,357,_wu,1535,1670,5235,4191,2861,4525,1191,2861]⟩,⟨[ASC,Yo,BPV,_r8,KS,Rj,_rE,Nf,WE,Tt,Nw,NH,WM,Me],[3,11770,13280,16421,1071,6640,2354,21017,6135,4599,6935,2245,4599,4605]⟩,⟨[ASC,Yo,_r8,KS,Ol,lE,Nf,ATd,Tt,Nw,NH,WM,Me],[1,-6909,2375,357,_wu,2656,5235,1670,2861,4525,1191,2861,1535]⟩,⟨[Yo,BPV,(_t OK (_k 20)),_r1,Rj,Nf,AT6,_rR,NH],[-5,2,3,7,1,3,1,1,1]⟩,⟨[ASC,Yo,_r8,KS,Ol,lM,Ss,_rE,Nf,Tt,Nw,NH,WM],[1,-16993,2375,357,_wu,4191,1535,1670,5235,2861,4525,1191,2861]⟩,⟨[ASC,Yo,BPV,_r8,(_l (_k 20) OK),KS,Ol,Rj,_rK,Ss,_rE,Nf,Tt,WM],[1,14300,9050,10712,715,357,_wu,4525,1525,1535,3,PV,3,3]⟩,⟨[ASC,Yo,ME,KS,Ol,Ss,AZI,Nf,Tt,_rM,Nw,WM,Me],[1,-2283,787,357,_wu,520,712,2059,1273,1985,4525,1273,1015]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 700 OK) (_m 4482 OX)) (_m (-5174) OB)) (_m (-3011) Os)) (_m 701 Qh)) (_m (-9999) QN)) (_m 2008 Rw)) (_m 1 (_k 0))) (_m 1507 SQ)) (_m 350 QX)) (_m 0 Xw)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 700 OK) (_m 4482 OX)) (_m (-5174) OB)) (_m (-3011) Os)) (_m 701 Qh)) (_m (-9999) QN)) (_m 2008 Rw)) (_m 1 (_k 0))) (_m 1507 SQ)) (_m 350 QX)))],[1,1]⟩,⟨[AX3,Yo,KS,Oi,_rP,Nf,_rL,WE,Nw,_rQ,NH,Me],[5,-22410,1750,15055,27928,27923,22410,10040,25870,14874,5518,7535]⟩,⟨[AX3,Yo,ME,KS,Oi,_rV,Nf,_rL,WE,Nw,NH,Me],[3,-13446,27200,1050,9033,_wV,27197,13446,6024,15522,700,4521]⟩,⟨[AX3,Yo,ME,KS,Oi,XA,RY,XV,Z8,WE,Nw,Me],[1,-700,1,350,3011,700,PV,4482,700,_wv,5174,_wr]⟩,⟨[AX3,Yo,ME,KS,Oi,XV,tS,Nf,Z8,WE,Nw,Me],[1,-700,10700,350,3011,5182,700,PV,700,_wv,5174,_wr]⟩,⟨[AX3,Yo,Yy,ME,KS,Rj,Oi,XA,RY,_rX,Z8,WE,Me],[1,-700,10348,1,350,5174,3011,700,PV,692,700,_wv,_wr]⟩,⟨[AX3,Yo,KS,Oi,XA,RY,_rY,Nf,Z8,WE,Nw,Me],[1,-700,350,3011,5182,5518,4482,4481,700,_wv,5174,_wr]⟩,⟨[AX3,Yo,Yy,ME,KS,Rj,Oi,XA,RY,tS,Z8,WE,Me],[1,-700,10348,693,350,5174,3011,8,PV,692,700,_wv,_wr]⟩,⟨[AX3,ME,KS,Oi,RY,XV,UF,WE,Nw,NH,Me],[3,3,1050,9033,27197,_wV,700,6024,15522,700,4521]⟩,⟨[AX3,_rO,ME,KS,Rj,Oi,XV,tS,Nf,UF,WE,Me],[1,10348,10700,350,5174,3011,8,700,PV,700,_wv,_wr]⟩,⟨[AX3,Yy,ME,KS,Rj,Oi,RY,_rX,UF,WE,NH,Me],[3,31044,3,1050,15522,9033,27197,1376,700,6024,700,4521]⟩,⟨[AX3,_r1,KS,Oi,_rY,Nf,_rZ,WE,Nw,NH,Me],[1,7437,350,3011,7073,7072,4482,_wv,5174,2591,_wr]⟩,⟨[AX3,Yy,ME,KS,Rj,Oi,RY,tS,UF,WE,NH,Me],[1,10348,689,350,5174,3011,9983,688,692,_wv,4,_wr]⟩,⟨[AX3,_rO,ME,KS,Rj,Oi,tS,Nf,UF,WE,NH,Me],[1,10348,10672,350,5174,3011,688,9983,692,_wv,4,_wr]⟩,⟨[AX3,Yo,KS,Ol,Oi,_rP,Nf,_rL,Nw,_rQ,NH,Me],[5,-12370,1750,10040,15055,27928,27923,22410,25870,14874,5518,7535]⟩,⟨[AX3,Yo,ME,KS,Ol,Oi,_rV,Nf,_rL,Nw,NH,Me],[3,-7422,27200,1050,6024,9033,_wV,27197,13446,15522,700,4521]⟩,⟨[AX3,Yo,ME,KS,Oi,XA,RY,WE,Z8,Nw,vJ,Me],[1,-700,1,350,3011,700,PV,_wv,700,5174,4482,_wr]⟩,⟨[AX3,Yo,ME,KS,Oi,XV,tS,Nf,WE,Z8,Nw,Me],[1,-700,10700,350,3011,5182,700,PV,_wv,700,5174,_wr]⟩]
private theorem I4u:FQ.AXm 0 FNh=true:=by decide+kernel
private theorem A2V (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx FNh i).rs:=FQ.AYZ e 0 FNh I4u i
private abbrev FNi:List FQ.C:=[⟨[AX3,Yo,ME,KS,Ol,Oi,XA,RY,XV,_rG,Nw,Me],[1,-92,1,350,_wv,3011,700,PV,4482,700,5174,_wr]⟩,⟨[AX3,Yo,_rO,ME,KS,Ol,Rj,Oi,XV,tS,Nf,_rG,Me],[1,-92,10348,10700,350,_wv,5174,3011,8,700,PV,700,_wr]⟩,⟨[AX3,Yo,Yy,ME,KS,Ol,Rj,Oi,XA,RY,_rX,_rG,Me],[1,-92,10348,1,350,_wv,5174,3011,700,PV,692,700,_wr]⟩,⟨[AX3,Yo,KS,Ol,Oi,XA,RY,_rY,Nf,_rG,Nw,Me],[1,-92,350,_wv,3011,5182,5518,4482,4481,700,5174,_wr]⟩,⟨[AX3,Yo,Yy,ME,KS,Ol,Rj,Oi,XA,RY,tS,_rG,Me],[1,-92,10348,693,350,_wv,5174,3011,8,PV,692,700,_wr]⟩,⟨[AX3,Yo,ME,Ol,Oi,XA,RY,XV,qW,Z8,Nw,Me],[1,-92,1,_wv,3011,700,PV,4482,350,700,5174,_wr]⟩,⟨[AX3,Yo,_rO,ME,Ol,Rj,Oi,XV,tS,Nf,qW,Z8,Me],[1,-92,10348,10700,_wv,5174,3011,8,700,PV,350,700,_wr]⟩,⟨[AX3,Yo,Yy,ME,Ol,Rj,Oi,XA,RY,_rX,qW,Z8,Me],[1,-92,10348,1,_wv,5174,3011,700,PV,692,350,700,_wr]⟩,⟨[AX3,Yo,Ol,Oi,XA,RY,_rY,Nf,qW,Z8,Nw,Me],[1,-92,_wv,3011,5182,5518,4482,4481,350,700,5174,_wr]⟩,⟨[AX3,Yo,Yy,ME,Ol,Rj,Oi,XA,RY,tS,qW,Z8,Me],[1,-92,10348,693,_wv,5174,3011,8,PV,692,350,700,_wr]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 700 OK) (_m 4482 OX)) (_m (-5174) OB)) (_m (-3011) Os)) (_m 701 Qh)) (_m (-9999) QN)) (_m 2008 Rw)) (_m 1 OB)) (_m 1507 SQ)) (_m 350 QX)) (_m 0 Xw)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 700 OK) (_m 4482 OX)) (_m (-5174) OB)) (_m (-3011) Os)) (_m 701 Qh)) (_m (-9999) QN)) (_m 2008 Rw)) (_m 1 OB)) (_m 1507 SQ)) (_m 350 QX)))],[1,1]⟩,⟨[_r2,Yo,ME,KS,Ol,lE,Nf,AVN,Nw,_rQ,Me],[1,-3876,10000,350,_wv,1471,PV,4482,5173,700,_wr]⟩,⟨[_r2,Yo,Yy,Ay5,BSX,KS,Rj,Ss,_rJ,UF,_r3,RY,NH],[1,-20,10346,1373,1372,350,5173,_wr,504,691,_wv,7235,691]⟩,⟨[_r2,Yo,_r8,Afa,KS,Ss,_rJ,UF,_r3,RY,vJ,NH],[3,-60,3,15519,1050,4521,1512,700,6024,27197,_wV,700]⟩,⟨[_r2,Yo,Yy,_r8,BNp,KS,Rj,Ss,_rJ,_r3,RY,Nw],[1,-20,8964,701,700,350,4482,_wr,504,_wv,PV,691]⟩,⟨[_r2,Yo,Ay5,KS,Ss,_rJ,Nf,UF,_r3,XV,Nw,NH],[7,-140,27200,2450,10549,3528,27193,10700,14056,42074,36211,10700]⟩,⟨[_r2,Yo,Yy,BPY,ME,KS,Rj,Ss,_rJ,_r3,RY,Nw],[1,-20,8964,700,701,350,4482,_wr,504,_wv,PV,691]⟩,⟨[_r2,Yo,_rO,ME,KS,Rj,Ss,_rJ,Nf,UF,_r3,Nw,NH],[3,-60,28292,27200,1050,_wV,4521,1512,27197,700,6024,1373,700]⟩,⟨[_r2,Yo,KS,TJ,Ss,_rJ,Nf,UF,ZL,AWM,Nw,NH],[3,-8182,1050,13054,4521,1512,14143,700,6024,8122,28573,700]⟩,⟨[_r2,Yo,ME,KS,_rT,Nf,UF,ZL,lM,Nw,vJ,NH],[3,-12096,21176,1050,4521,27197,700,6024,1512,15519,8122,700]⟩,⟨[(_t OK (_k 0)),Yy,QH,_r1,Rj,Nf,UF,NH],[3,2,1,7,1,3,1,1]⟩,⟨[_r2,Yo,BNp,Yy,_r8,KS,Rj,Ss,_rJ,_r3,RY,Nw],[1,-20,700,8964,701,350,4482,_wr,504,_wv,PV,691]⟩,⟨[_r2,Yo,Ay5,KS,Ss,_rJ,Nf,UF,ZL,AWM,Nw,NH],[4,-13085,6527,1400,6028,2016,27560,3109,8032,13005,20692,3109]⟩,⟨[_r2,Yo,Yy,Ay5,KS,Rj,lM,_rT,Nf,UF,ZL,Nw,NH],[7,-28224,52020,21176,2450,26010,3528,10549,35225,8692,14056,10201,8692]⟩,⟨[_r2,Yo,Yy,Ay5,BSX,KS,Rj,_rK,Ss,UF,RY,_rW,NH],[1,-4,10346,1373,1372,350,5173,1504,_wr,691,7235,_wv,691]⟩,⟨[_r2,Yo,_r8,Afa,KS,_rK,Ss,UF,RY,_rW,vJ,NH],[3,-12,3,15519,1050,4512,4521,700,27197,6024,_wV,700]⟩,⟨[_r2,Yo,Yy,_r8,BNp,KS,Rj,_rK,Ss,RY,_rW,Nw],[1,-4,8964,701,700,350,4482,1504,_wr,PV,_wv,691]⟩,⟨[_r2,Yo,Ay5,KS,_rK,Ss,Nf,UF,XV,_rW,Nw,NH],[7,-28,27200,2450,10528,10549,27193,10700,42074,14056,36211,10700]⟩,⟨[_r2,Yo,KS,Ss,_rJ,Nf,UF,ZL,AWM,RY,Nw,NH],[3,-8182,1050,4521,1512,14143,700,6024,8122,13054,15519,700]⟩,⟨[_r2,Yo,BPY,KS,lM,_rT,Nf,ZL,RY,Nw,vJ],[1,-4032,700,350,504,_wr,1307,_wv,8692,5173,2474]⟩,⟨[_r2,Yo,Yy,BPY,ME,KS,Rj,_rK,Ss,RY,_rW,Nw],[1,-4,8964,700,701,350,4482,1504,_wr,PV,_wv,691]⟩,⟨[_r2,Yo,BPY,_rO,Aaf,KS,Rj,Ss,_rJ,Nf,ZL,Nw],[1,-20,700,4948,8692,350,2474,_wr,504,1307,_wv,2699]⟩]
private theorem I4v:FQ.AXm 0 FNi=true:=by decide+kernel
private theorem Axi (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx FNi i).rs:=FQ.AYZ e 0 FNi I4v i
private abbrev FNj:List FQ.C:=[⟨[_r2,Yo,_rO,Aaf,ME,KS,Rj,Ss,_rK,UF,_rW,Nw,NH],[3,-12,28292,27197,3,1050,_wV,4521,4512,700,6024,1373,700]⟩,⟨[_r2,Yo,BPY,Aaf,KS,_rT,Nf,ZL,XV,_rW,Nw],[1,-3024,700,9196,350,_wr,803,1504,2978,504,5173]⟩,⟨[_r2,Yo,_rO,Bh7,ME,KS,Rj,TJ,Ss,_rJ,_r3,Nw],[1,-20,8964,700,701,350,4482,PV,_wr,504,_wv,10690]⟩,⟨[_r2,Yo,_rO,KS,Rj,TJ,lM,_rT,Nf,UF,ZL,Nw,NH],[3,-12096,16244,1050,8122,21176,1512,4521,6021,700,6024,28573,700]⟩,⟨[_r2,Yo,_rO,Bh7,ME,KS,Rj,_rK,Ss,Nf,_rW,Nw],[1,-4,8964,700,10700,350,4482,1504,_wr,PV,_wv,691]⟩,⟨[_r2,Yo,KS,lE,TJ,Nf,_rZ,ZL,AYK,Nw,NH,WM,Me],[5,-20550,1750,11229,16342,18157,4248,10040,8122,42207,3874,8122,7535]⟩,⟨[_r2,Yo,(_t lA (_k 8)),KS,_rU,lE,Nf,UF,ZL,AT5,Nw,NH,Me],[3,-30316,26108,1050,13054,39343,27197,700,6024,21176,28573,700,4521]⟩,⟨[_r2,Yo,ME,KS,Ss,Nf,UF,ZL,lM,AT5,Nw,NH],[3,-75232,13054,1050,4521,27197,700,6024,17756,8122,15519,700]⟩,⟨[_r2,Yo,(_l (_k 8) lA),ME,KS,Rj,Ss,Nf,UF,(_l (_k 0) (_s Rw (_m 2 Xr))),AT5,Nw,NH],[3,19572,23780,24944,1050,11890,4521,27197,700,6024,2256,3629,700]⟩,⟨[_r2,Yo,KS,Ol,TJ,Ss,lM,Nf,Tt,_rM,Nw,NH,WM],[3,-22708,1050,6024,4090,4521,5852,5179,5182,4132,19609,1050,5182]⟩,⟨[_r2,Yo,KS,lE,TJ,WE,Nf,Tt,_rM,Nw,NH,WM,Me],[3,-5324,1050,1331,4090,6024,5179,5182,4132,19609,1050,5182,4521]⟩,⟨[_r2,Yo,ME,KS,Ol,Ss,_rE,Nf,lM,Tt,Nw,NH,WM],[5,-84676,12326,1750,10040,7535,8264,26467,20772,_wV,25865,5882,_wV]⟩,⟨[_r2,BPV,ME,KS,Rj,Nf,WE,Tt,_rM,Nw,NH,WM,Me],[2,2662,4945,700,1331,7954,4016,3011,2311,9015,700,3011,3014]⟩,⟨[_r2,Yo,ME,KS,Ol,lE,Nf,ATd,Tt,Nw,NH,WM,Me],[5,-34644,12326,1750,10040,13237,26467,8264,_wV,25865,5882,_wV,7535]⟩,⟨[_r2,Yo,KS,Ol,lM,Ss,_rE,Nf,Tt,RY,Nw,NH,WM],[5,-84676,1750,10040,20772,7535,8264,14141,_wV,12326,25865,5882,_wV]⟩,⟨[_r2,Yo,BPV,ME,KS,Ol,Rj,_rK,Ss,AT6,RY,Nw,NH],[3,38656,28292,3,1050,6024,_wV,4512,4521,700,27197,1373,700]⟩,⟨[_r2,Yo,BSX,BMY,KS,Ol,_rU,lE,_rE,Tt,Adn,Nw,NH,Me],[4,-75378,27193,52934,1400,8032,26467,42350,17198,27197,27197,47159,PV,6028]⟩,⟨[_r2,Yo,ME,KS,Ol,lM,Ss,_rE,Nf,Tt,Adn,Nw,NH],[5,-84676,12326,1750,10040,20772,7535,8264,26467,_wV,_wV,25865,5882]⟩,⟨[_r2,Yo,BHM,ME,KS,Ol,Rj,TJ,_rK,Ss,Nf,AT6,BXf,Bdg],[1,16152,11764,9991,350,_wv,5882,709,2904,_wr,9290,700,700,700]⟩,⟨[_r2,Yo,_r8,KS,Ol,lM,Ss,_rE,Nf,Tt,Adn,Nw,NH],[5,-84676,12326,1750,10040,20772,7535,8264,26467,_wV,_wV,25865,5882]⟩,⟨[_r2,Yo,BPV,_r8,KS,Ol,Rj,_rK,Ss,Nf,AT6,BXf,Bdg,NH],[5,70834,51730,48537,1750,10040,25865,10266,7535,47159,2082,1373,1373,709]⟩,⟨[_r2,Yo,ME,KS,Ol,Ss,AZI,Nf,Tt,_rM,Nw,WM,Me],[3,-7000,2690,1050,6024,1469,2100,6469,3782,5882,15519,3782,3052]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 OK) (_m 81565 OX)) (_m (-81559) OB)) (_m (-49048) Os)) (_m 100002 Qh)) (_m (-99013) QN)) (_m 32699 Rw)) (_m 100001 (_k 0))) (_m 24526 SQ)) (_m 5512 QX)) (_m 1378 Xw)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 OK) (_m 81565 OX)) (_m (-81559) OB)) (_m (-49048) Os)) (_m 100002 Qh)) (_m (-99013) QN)) (_m 32699 Rw)) (_m 100001 (_k 0))) (_m 24526 SQ)) (_m 5512 QX)) (_m 1378 Xw)))],[1,1]⟩,⟨[Axk,yX,PG,KS,Oi,_rP,Nf,_rL,WE,Nw,_rQ,NH,Me],[5,-407825,6890,27560,245240,525274,25269,407825,163495,407795,172932,117449,122630]⟩,⟨[Axk,Qi,yX,ME,KS,Oi,XA,Nf,Z8,WE,Nw,vJ,Me],[1,1378,-11025,139760,5512,49048,16537,99013,11025,32699,81559,76053,24526]⟩,⟨[Axk,Yy,PG,ME,KS,Rj,Oi,_rP,RY,WE,vJ,NH,Me],[2,326236,2756,200001,11024,163118,98096,1,198022,65398,12,1,49052]⟩,⟨[Axk,_rO,PG,ME,KS,Rj,Oi,_rP,Nf,_rZ,WE,NH,Me],[2,326236,2756,397981,11024,163118,98096,19,197998,12,65398,7,49052]⟩,⟨[Axk,Qi,yX,ME,KS,Oi,_rV,Nf,_rL,WE,Nw,NH,Me],[3,4134,-244695,353132,16536,147144,244696,230891,244695,98097,244677,16537,73578]⟩,⟨[Axk,Yy,PG,ME,KS,Rj,Oi,_rV,RY,WE,vJ,NH,Me],[3,489354,4134,300003,16536,244677,147144,1,297035,98097,18,1,73578]⟩,⟨[Axk,_rO,PG,ME,KS,Rj,Oi,XV,tS,Nf,UF,WE,Me],[1,163118,1378,199015,5512,81559,49048,7,1,99013,1,32699,24526]⟩,⟨[Axk,yX,PG,KS,Ol,Oi,_rP,Nf,_rL,Nw,_rQ,NH,Me],[5,-244330,6890,27560,163495,245240,525274,25269,407825,407795,172932,117449,122630]⟩,⟨[Axk,Qi,yX,ME,KS,Ol,Oi,_rV,Nf,_rL,Nw,NH,Me],[3,4134,-146598,353132,16536,98097,147144,244696,230891,244695,244677,16537,73578]⟩]
private theorem I4w:FQ.AXm 0 FNj=true:=by decide+kernel
private theorem A05 (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx FNj i).rs:=FQ.AYZ e 0 FNj I4w i
private abbrev FNk:List FQ.C:=[⟨[Axk,Qi,yX,ME,KS,Oi,XA,Nf,WE,Z8,Nw,vJ,Me],[1,1378,-11025,139760,5512,49048,16537,99013,32699,11025,81559,76053,24526]⟩,⟨[Axk,Qi,yX,ME,KS,Ol,Oi,XA,RY,XV,_rG,Nw,Me],[1,1378,-376,40747,5512,32699,49048,16537,99013,76053,11025,81559,24526]⟩,⟨[Axk,Qi,yX,Yy,ME,KS,Ol,Rj,Oi,XA,RY,_rX,_rG,Me],[1,1378,-376,163118,40747,5512,32699,81559,49048,16537,99013,5506,11025,24526]⟩,⟨[Axk,Qi,yX,KS,Ol,Oi,XA,RY,_rY,Nf,_rG,Nw,Me],[1,1378,-376,5512,32699,49048,92590,63707,76053,35306,11025,81559,24526]⟩,⟨[Axk,Qi,yX,Yy,ME,KS,Ol,Rj,Oi,XA,RY,tS,_rG,Me],[1,1378,-376,163118,46253,5512,32699,81559,49048,11031,99013,5506,11025,24526]⟩,⟨[Axk,Qi,yX,ME,KS,Ol,Oi,XV,tS,Nf,_rG,Nw,Me],[1,1378,-376,156297,5512,32699,49048,92590,16537,99013,11025,81559,24526]⟩,⟨[Axk,Qi,yX,ME,Ol,Oi,XA,RY,XV,qW,Z8,Nw,Me],[1,1378,-374,40747,32699,49048,16537,99013,76053,5512,11025,81559,24526]⟩,⟨[Axk,Qi,yX,Yy,ME,Ol,Rj,Oi,XA,RY,_rX,qW,Z8,Me],[1,1378,-374,163118,40747,32699,81559,49048,16537,99013,5506,5512,11025,24526]⟩,⟨[Axk,Qi,yX,Ol,Oi,XA,RY,_rY,Nf,qW,Z8,Nw,Me],[1,1378,-374,32699,49048,92590,63707,76053,35306,5512,11025,81559,24526]⟩,⟨[Axk,Qi,yX,Yy,ME,Ol,Rj,Oi,XA,RY,tS,qW,Z8,Me],[1,1378,-374,163118,46253,32699,81559,49048,11031,99013,5506,5512,11025,24526]⟩,⟨[Axk,Qi,yX,ME,Ol,Oi,XV,tS,Nf,qW,Z8,Nw,Me],[1,1378,-374,156297,32699,49048,92590,16537,99013,5512,11025,81559,24526]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 OK) (_m 81565 OX)) (_m (-81559) OB)) (_m (-49048) Os)) (_m 100002 Qh)) (_m (-99013) QN)) (_m 32699 Rw)) (_m 100001 OB)) (_m 24526 SQ)) (_m 5512 QX)) (_m 1378 Xw)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 OK) (_m 81565 OX)) (_m (-81559) OB)) (_m (-49048) Os)) (_m 100002 Qh)) (_m (-99013) QN)) (_m 32699 Rw)) (_m 100001 OB)) (_m 24526 SQ)) (_m 5512 QX)) (_m 1378 Xw)))],[1,1]⟩,⟨[AYJ,Qi,yX,ME,KS,Ol,lE,TJ,Nf,AVN,_rQ,NH,Me],[1,1378,-97369,99270,5512,32699,32517,18442,58523,81565,1,5512,24526]⟩,⟨[AYJ,yX,PG,ME,KS,TJ,Ss,_rJ,UF,ZL,RY,vJ,NH],[3,-60,4134,201906,16536,55326,73578,24531,1,98097,241709,146599,1]⟩,⟨[AYJ,yX,PG,ME,KS,TJ,Ss,_rJ,Nf,UF,_r3,XV,NH],[3,-60,4134,541712,16536,55326,73578,24531,241709,1,98097,244696,1]⟩,⟨[AYJ,Qi,yX,KS,TJ,Ss,_rJ,Nf,UF,ZL,AWM,Nw,NH],[3,4134,-146659,16536,108436,73578,24531,122455,1,98097,146599,53110,16537]⟩,⟨[AYJ,Qi,yX,ME,KS,TJ,_rT,Nf,UF,ZL,lM,vJ,NH],[3,4134,-196248,199709,16536,55326,73578,175565,1,98097,24531,146599,16537]⟩,⟨[AYJ,Qi,yX,ME,KS,TJ,lM,_rT,UF,ZL,RY,vJ,NH],[3,4134,-196248,24144,16536,55326,24531,73578,1,98097,175565,146599,16537]⟩,⟨[AYJ,yX,PG,ME,KS,TJ,_rK,Ss,UF,RY,_rW,vJ,NH],[3,-6,4134,300003,16536,55326,73566,73578,1,241709,98097,244696,1]⟩,⟨[AYJ,yX,PG,ME,KS,TJ,Ss,_rJ,Nf,UF,ZL,XV,NH],[3,-60,4134,443615,16536,55326,73578,24531,241709,1,98097,146599,1]⟩,⟨[AYJ,Qi,yX,ME,KS,TJ,lM,_rT,Nf,UF,ZL,XV,NH],[3,4134,-196248,199709,16536,55326,24531,73578,175565,1,98097,146599,16537]⟩,⟨[AYJ,yX,PG,ME,KS,TJ,_rK,Ss,UF,XV,_rW,Nw,NH],[3,-6,4134,300003,16536,297035,73566,73578,1,244696,98097,241709,1]⟩,⟨[AYJ,Qi,yX,PG,KS,lE,TJ,Nf,_rZ,ZL,AYK,NH,WM,Me],[295,397294,-23954885,9216,1626040,12475727,5440390,5878893,5766129,9646205,8649341,4472388,8649341,7235170]⟩,⟨[AYJ,Qi,yX,ME,KS,lE,TJ,Nf,UF,ZL,AT5,NH,Me],[3,4134,-97010,53110,16536,244151,55326,175565,1,98097,146599,16537,73578]⟩,⟨[AYJ,yX,PG,ME,KS,Ol,TJ,Ss,lM,Tt,_rM,_rS,NH,WM],[30,-3241190,41340,2015268,165360,980970,722362,735780,895660,984762,561992,84551,15,984762]⟩,⟨[AYJ,yX,PG,ME,KS,lE,TJ,WE,Tt,_rM,_rS,NH,WM,Me],[30,-639520,41340,2015268,165360,159880,722362,980970,984762,561992,84551,15,984762,735780]⟩,⟨[AYJ,Qi,yX,BCz,Afa,PG,KS,Ol,_rU,Ss,_rE,lM,Tt,NH,WM],[124,102969,-60439266,6346654,886519,67903,683488,4054676,3173327,3041224,5314930,12904186,7972457,3069403,7972457]⟩,⟨[AYJ,yX,_r8,PG,KS,lE,TJ,WE,Tt,_rM,_rS,NH,WM,Me],[30,-639520,2015268,41340,165360,159880,722362,980970,984762,561992,84551,15,984762,735780]⟩,⟨[AYJ,Qi,yX,_r8,PG,KS,Ol,lE,TJ,ATd,Tt,NH,WM,Me],[80,76587,-10399744,791703,33653,440960,2615920,3906432,1475360,2610064,3915136,1611420,3915136,1962080]⟩,⟨[AYJ,Qi,yX,BCz,Afa,PG,KS,Ol,_rU,lM,Ss,_rE,Tt,NH,WM],[124,102969,-60439266,6346654,886519,67903,683488,4054676,3173327,12904186,3041224,5314930,7972457,3069403,7972457]⟩,⟨[AYJ,yX,_r8,BLP,PG,KS,Ol,Rj,TJ,_rK,Ss,AT6,_rR,NH],[3,686668,300003,489392,4134,16536,98097,244696,297035,73566,73578,1,2987,1]⟩,⟨[AYJ,Qi,yX,BCz,PG,KS,Ol,_rU,Ss,_rE,lM,Tt,Nw,NH,WM],[124,102969,-60439266,6346654,67903,683488,4054676,3173327,3041224,5314930,12904186,7972457,886519,3069403,7972457]⟩]
private theorem I4x:FQ.AXm 0 FNk=true:=by decide+kernel
private theorem A0Q (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx FNk i).rs:=FQ.AYZ e 0 FNk I4x i
private abbrev FNl:List FQ.C:=[⟨[AYJ,QH,BLP,PG,ME,KS,Rj,TJ,WE,Tt,_rM,NH,WM,Me],[2,51038,31976,2756,150954,11024,15988,1834,65398,49048,49047,1,49048,49052]⟩,⟨[AYJ,Qi,yX,PG,ME,KS,Ol,lE,TJ,ATd,Tt,NH,WM,Me],[80,76587,-10399744,33653,791703,440960,2615920,3906432,1475360,2610064,3915136,1611420,3915136,1962080]⟩,⟨[AYJ,Qi,yX,BCz,PG,KS,Ol,_rU,lM,Ss,_rE,Tt,RY,NH,WM],[215,199983,-93111856,7930060,96287,1185080,7030285,3965030,20529662,5273090,8600559,12900946,886519,5100319,12900946]⟩,⟨[AYJ,yX,QH,BLP,PG,ME,KS,Ol,Rj,_rK,Ss,AT6,RY,NH],[3,686668,300022,489392,4134,300003,16536,98097,244696,73566,73578,1,297035,1]⟩,⟨[AYJ,yX,BCz,PG,ME,KS,Ol,_rU,lE,_rE,Tt,Adn,Nw,NH,Me],[4,-470606,337594,5512,102969,22048,130796,168797,397878,198022,297035,297035,95029,99013,98104]⟩,⟨[AYJ,yX,(_l (_k 180) lA),PG,ME,KS,Ol,Rj,TJ,Ss,_rE,Nf,Tt,NH,WM],[3,515014,366782,4134,272494,16536,98097,183391,238717,73578,24521,9274,36783,12262,36783]⟩,⟨[AYJ,Qi,yX,ME,KS,Ol,TJ,Ss,AZI,Tt,_rM,_rS,WM,Me],[6,8268,-174260,47532,33072,196194,188570,56224,66150,196950,101377,38959,196950,90932]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 OK) (_m 500005 OX)) (_m (-499999) OB)) (_m (-300501) Os)) (_m 456491 Qh)) (_m (-608794) QN)) (_m 200335 Rw)) (_m 1000001 (_k 0))) (_m 150252 SQ)) (_m 33576 QX)) (_m 8394 Xw)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 OK) (_m 500005 OX)) (_m (-499999) OB)) (_m (-300501) Os)) (_m 456491 Qh)) (_m (-608794) QN)) (_m 200335 Rw)) (_m 1000001 (_k 0))) (_m 150252 SQ)) (_m 33576 QX)) (_m 8394 Xw)))],[1,1]⟩,⟨[Ay4,_rN,PG,KS,Oi,_rP,Nf,_rL,WE,Nw,_rQ,NH,Me],[5,-2500025,41970,167880,1502505,3065304,782854,2500025,1001675,2499995,1369472,565279,751260]⟩,⟨[Ay4,Qi,_rN,ME,KS,Oi,XA,Nf,Z8,WE,Nw,vJ,Me],[1,8394,-67153,704342,33576,_wZ,100729,608794,67153,200335,499999,466429,150252]⟩,⟨[Ay4,Yy,PG,ME,KS,Rj,Oi,_rP,RY,WE,vJ,NH,Me],[2,1999996,16788,912979,67152,999998,601002,1,1217584,400670,12,1,300504]⟩,⟨[Ay4,_rO,PG,ME,KS,Rj,Oi,_rP,Nf,_rZ,WE,NH,Me],[2,1999996,16788,2130521,67152,999998,601002,19,1217560,12,400670,7,300504]⟩,⟨[Ay4,Qi,_rN,ME,KS,Oi,_rV,Nf,_rL,WE,Nw,NH,Me],[3,25182,-1500015,1710110,100728,901503,BKC,1423466,1500015,601005,1499997,100729,450756]⟩,⟨[Ay4,Yy,PG,ME,KS,Rj,Oi,_rV,RY,WE,vJ,NH,Me],[3,2999994,25182,1369470,100728,1499997,901503,1,1826378,601005,18,1,450756]⟩,⟨[Ay4,_rO,PG,ME,KS,Rj,Oi,XV,tS,Nf,UF,WE,Me],[1,999998,8394,1065285,33576,499999,_wZ,7,1,608794,1,200335,150252]⟩,⟨[Ay4,_rN,PG,KS,Ol,Oi,_rP,Nf,_rL,Nw,_rQ,NH,Me],[5,-1498350,41970,167880,1001675,1502505,3065304,782854,2500025,2499995,1369472,565279,751260]⟩,⟨[Ay4,Qi,_rN,ME,KS,Ol,Oi,_rV,Nf,_rL,Nw,NH,Me],[3,25182,-899010,1710110,100728,601005,901503,BKC,1423466,1500015,1499997,100729,450756]⟩,⟨[Ay4,Qi,_rN,ME,KS,Oi,XA,Nf,WE,Z8,Nw,vJ,Me],[1,8394,-67153,704342,33576,_wZ,100729,608794,200335,67153,499999,466429,150252]⟩,⟨[Ay4,Qi,_rN,ME,KS,Ol,Oi,XA,RY,XV,_rG,Nw,Me],[1,8394,-1124,95548,33576,200335,_wZ,100729,608794,466429,67153,499999,150252]⟩,⟨[Ay4,Qi,_rN,Yy,ME,KS,Ol,Rj,Oi,XA,RY,_rX,_rG,Me],[1,8394,-1124,999998,95548,33576,200335,499999,_wZ,100729,608794,33570,67153,150252]⟩,⟨[Ay4,Qi,_rN,KS,Ol,Oi,XA,RY,_rY,Nf,_rG,Nw,Me],[1,8394,-1124,33576,200335,_wZ,567158,237913,466429,370881,67153,499999,150252]⟩,⟨[Ay4,Qi,_rN,Yy,ME,KS,Ol,Rj,Oi,XA,RY,tS,_rG,Me],[1,8394,-1124,999998,129118,33576,200335,499999,_wZ,67159,608794,33570,67153,150252]⟩,⟨[Ay4,Qi,_rN,ME,KS,Ol,Oi,XV,tS,Nf,_rG,Nw,Me],[1,8394,-1124,805071,33576,200335,_wZ,567158,100729,608794,67153,499999,150252]⟩,⟨[Ay4,Qi,_rN,ME,Ol,Oi,XA,RY,XV,qW,Z8,Nw,Me],[1,8394,-1122,95548,200335,_wZ,100729,608794,466429,33576,67153,499999,150252]⟩,⟨[Ay4,Qi,_rN,Yy,ME,Ol,Rj,Oi,XA,RY,_rX,qW,Z8,Me],[1,8394,-1122,999998,95548,200335,499999,_wZ,100729,608794,33570,33576,67153,150252]⟩,⟨[Ay4,Qi,_rN,Ol,Oi,XA,RY,_rY,Nf,qW,Z8,Nw,Me],[1,8394,-1122,200335,_wZ,567158,237913,466429,370881,33576,67153,499999,150252]⟩,⟨[Ay4,Qi,_rN,Yy,ME,Ol,Rj,Oi,XA,RY,tS,qW,Z8,Me],[1,8394,-1122,999998,129118,200335,499999,_wZ,67159,608794,33570,33576,67153,150252]⟩,⟨[Ay4,Qi,_rN,ME,Ol,Oi,XV,tS,Nf,qW,Z8,Nw,Me],[1,8394,-1122,805071,200335,_wZ,567158,100729,608794,33576,67153,499999,150252]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 OK) (_m 500005 OX)) (_m (-499999) OB)) (_m (-300501) Os)) (_m 456491 Qh)) (_m (-608794) QN)) (_m 200335 Rw)) (_m 1000001 OB)) (_m 150252 SQ)) (_m 33576 QX)) (_m 8394 Xw)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 OK) (_m 500005 OX)) (_m (-499999) OB)) (_m (-300501) Os)) (_m 456491 Qh)) (_m (-608794) QN)) (_m 200335 Rw)) (_m 1000001 OB)) (_m 150252 SQ)) (_m 33576 QX)) (_m 8394 Xw)))],[1,1]⟩,⟨[AYo,Qi,_rN,PG,ME,KS,Ol,lE,TJ,AVN,_rQ,NH,Me],[2,13599,-1195362,3189,328223,67152,400670,399008,1000004,1000010,2,54396,300504]⟩,⟨[AYo,_rN,PG,ME,KS,TJ,Ss,_rJ,UF,ZL,RY,vJ,NH],[3,-72,25182,768465,100728,1500006,450756,150258,1,601005,326372,899011,1]⟩,⟨[AYo,_rN,PG,ME,KS,TJ,Ss,_rJ,UF,ZL,XV,Nw,NH],[3,-72,25182,768465,100728,1826378,450756,150258,1,601005,899011,326372,1]⟩]
private theorem I4y:FQ.AXm 0 FNl=true:=by decide+kernel
private theorem ApQ (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx FNl i).rs:=FQ.AYZ e 0 FNl I4y i
private abbrev FNm:List FQ.C:=[⟨[AYo,Qi,_rN,PG,KS,TJ,_rT,Nf,UF,ZL,lM,vJ,NH],[177,1094837,-70921776,390901,5942952,88500354,26594604,1738556,59,35459295,8865222,53041649,4379407]⟩,⟨[AYo,_rN,PG,ME,KS,TJ,Ss,_rJ,Nf,UF,ZL,XV,NH],[3,-72,25182,1094837,100728,1500006,450756,150258,326372,1,601005,899011,1]⟩,⟨[AYo,Qi,_rN,PG,KS,TJ,lM,_rT,Nf,UF,ZL,vJ,NH],[177,1094837,-70921776,390901,5942952,88500354,8865222,26594604,1738556,59,35459295,53041649,4379407]⟩,⟨[AYo,_rN,PG,ME,KS,TJ,_rK,Ss,UF,RY,_rW,vJ,NH],[3,-18,25182,1369470,100728,1500006,450747,450756,1,326372,601005,BKC,1]⟩,⟨[AYo,_rN,PG,ME,KS,TJ,_rK,Ss,UF,XV,_rW,Nw,NH],[3,-18,25182,1369470,100728,1826378,450747,450756,1,BKC,601005,326372,1]⟩,⟨[AYo,_rN,PG,ME,KS,lE,TJ,_rZ,ZL,_rR,AYK,NH,WM,Me],[5,-2491735,41970,381764,167880,1297192,1845282,599339,1001675,654728,899011,299672,899011,751260]⟩,⟨[AYo,Qi,_rN,PG,KS,lE,TJ,Nf,UF,ZL,AT5,NH,Me],[177,195826,-35165770,1289912,5942952,88353916,88500354,16122732,59,35459295,53041649,783363,26594604]⟩,⟨[AYo,_rN,PG,ME,KS,Ol,TJ,Ss,lM,Tt,_rS,_rR,NH,WM],[18,-11940546,151092,3216766,604368,3606030,10958256,2704536,3295590,5000054,1000009,41798,9,5000054]⟩,⟨[AYo,_rN,PG,ME,KS,lE,TJ,WE,Tt,_rS,_rR,NH,WM,Me],[18,-2364216,151092,3216766,604368,591054,10958256,3606030,5000054,1000009,41798,9,5000054,2704536]⟩,⟨[_rN,BZI,Afa,_r1,_rU,lE,_rE,Nf,Tt,NH,WM],[-14,10,5,7,5,6,2,3,3,1,3]⟩,⟨[_rN,(_t lA (_k 358)),_r1,_rU,lE,_rE,Nf,Tt,Nw,NH,WM],[-14,10,7,5,6,2,3,3,5,1,3]⟩,⟨[AYo,_rN,BZI,QH,PG,KS,Ol,_rU,TJ,Ss,_rE,lM,Tt,NH,WM],[3,-11336620,1564868,717154,25182,100728,601005,782434,418,450756,912979,2288193,1369470,456491,1369470]⟩,⟨[AYo,QH,BMZ,PG,ME,KS,Rj,TJ,WE,Tt,_rM,NH,WM,Me],[2,1082929,197018,16788,612479,67152,98509,15584,400670,_wZ,300500,1,_wZ,300504]⟩,⟨[AYo,_rN,QH,PG,ME,KS,Ol,lE,TJ,ATd,Tt,NH,WM,Me],[5,-3988424,1456068,41970,782434,167880,1001675,1497527,1043942,1000009,BKC,500007,BKC,751260]⟩,⟨[AYo,_rN,BZI,QH,PG,KS,Ol,_rU,TJ,lM,Ss,_rE,Tt,NH,WM],[3,-11336620,1564868,717154,25182,100728,601005,782434,418,2288193,450756,912979,1369470,456491,1369470]⟩,⟨[AYo,_rN,QH,BMZ,PG,ME,KS,Ol,Rj,_rK,Ss,AT6,RY,NH],[3,4207012,3000022,3000032,25182,1369470,100728,601005,BKC,450747,450756,1,1826378,1]⟩,⟨[AYo,_rN,BZI,QH,PG,KS,Ol,_rU,lE,_rE,Nf,Tt,Adn,NH,Me],[7,-5097596,3652752,1673638,58758,235032,1402345,1826376,4288189,2130563,418,3195848,3195848,1065285,1051764]⟩,⟨[AYo,_rN,PG,ME,KS,Ol,TJ,Ss,_rE,lM,Tt,_rR,NH,WM],[5,-8983536,41970,782434,167880,1001675,1043942,751260,1000009,2248787,BKC,1456068,500007,BKC]⟩,⟨[AYo,(_l (_k 359) lA),PG,ME,KS,Rj,TJ,WE,Tt,_rS,_rR,NH,WM,Me],[6,591054,50364,1236437,201456,295527,3652752,1202010,1502503,300500,243787,3,1502503,901512]⟩,⟨[AYo,_rN,PG,ME,KS,Ol,lE,TJ,ATd,Tt,_rR,NH,WM,Me],[5,-3988424,41970,782434,167880,1001675,1497527,1043942,1000009,BKC,1456068,500007,BKC,751260]⟩,⟨[AYo,_rN,PG,ME,KS,Ol,TJ,lM,Ss,_rE,Tt,_rR,NH,WM],[5,-8983536,41970,782434,167880,1001675,1043942,2248787,751260,1000009,BKC,1456068,500007,BKC]⟩,⟨[AYo,_rN,(_l (_k 359) lA),PG,ME,KS,Ol,Rj,TJ,_rK,Ss,AT6,_rR,NH],[3,4207012,3000032,25182,1369470,100728,601005,BKC,1826378,450747,450756,1,1173644,1]⟩,⟨[AYo,Qi,_rN,KS,Ol,Ss,AZI,Nf,Tt,_rM,_rS,_rR,WM,Me],[5,41970,-886190,167880,1001675,283505,335765,439834,917574,651034,154037,2808084,917574,467755]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 OK) (_m 8203 OX)) (_m (-8197) OB)) (_m (-4940) Os)) (_m 6397 Qh)) (_m (-9999) QN)) (_m 3294 Rw)) (_m 10001 (_k 0))) (_m 2471 SQ)) (_m 578 QX)) (_m 144 Xw)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 OK) (_m 8203 OX)) (_m (-8197) OB)) (_m (-4940) Os)) (_m 6397 Qh)) (_m (-9999) QN)) (_m 3294 Rw)) (_m 10001 (_k 0))) (_m 2471 SQ)) (_m 578 QX)) (_m 144 Xw)))],[1,1]⟩,⟨[Aw9,XK,PG,KS,Oi,_rP,Nf,_rL,WE,Nw,_rQ,NH,Me],[5,-41015,720,2890,24700,49207,17227,41015,16470,40985,24636,8192,12355]⟩,⟨[Aw9,Qi,XK,Yy,ME,KS,Rj,Oi,XA,Nf,Z8,WE,Nw,Me],[1,144,-1153,15254,10203,578,7627,4940,_wn,PV,_wt,3294,570,2471]⟩,⟨[Aw9,Yy,PG,ME,KS,Rj,Oi,XA,_rP,RY,WE,NH,Me],[2,32788,288,12779,1156,16394,9880,12,13,19994,6588,1,4942]⟩,⟨[Aw9,_rO,PG,ME,KS,Rj,Oi,_rP,Nf,_rZ,WE,NH,Me],[2,32788,288,32743,1156,16394,9880,19,19970,12,6588,7,4942]⟩,⟨[Aw9,Qi,XK,ME,KS,Oi,_rV,Nf,_rL,WE,Nw,NH,Me],[3,432,-24609,23693,1734,14820,24610,23081,24609,9882,24591,_wn,7413]⟩,⟨[Aw9,Yy,PG,ME,KS,Rj,Oi,_rV,RY,WE,vJ,NH,Me],[3,49182,432,19188,1734,24591,14820,1,_wz,9882,18,1,7413]⟩,⟨[Aw9,_rO,PG,ME,KS,Rj,Oi,XV,tS,Nf,UF,WE,Me],[1,16394,144,16396,578,8197,4940,7,1,PV,1,3294,2471]⟩,⟨[Aw9,XK,PG,KS,Ol,Oi,_rP,Nf,_rL,Nw,_rQ,NH,Me],[5,-24545,720,2890,16470,24700,49207,17227,41015,40985,24636,8192,12355]⟩]
private theorem I4z:FQ.AXm 0 FNm=true:=by decide+kernel
private theorem AYd (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx FNm i).rs:=FQ.AYZ e 0 FNm I4z i
private abbrev FNn:List FQ.C:=[⟨[Aw9,Qi,XK,ME,KS,Ol,Oi,_rV,Nf,_rL,Nw,NH,Me],[3,432,-14727,23693,1734,9882,14820,24610,23081,24609,24591,_wn,7413]⟩,⟨[Aw9,Qi,XK,ME,KS,Oi,XA,Nf,WE,Z8,Nw,vJ,Me],[1,144,-1153,10203,578,4940,_wn,PV,3294,_wt,8197,7627,2471]⟩,⟨[Aw9,Qi,XK,ME,KS,Ol,Oi,XA,RY,XV,_rG,Nw,Me],[1,144,-165,204,578,3294,4940,_wn,PV,7627,_wt,8197,2471]⟩,⟨[Aw9,Qi,XK,Yy,ME,KS,Ol,Rj,Oi,XA,RY,_rX,_rG,Me],[1,144,-165,16394,204,578,3294,8197,4940,_wn,PV,570,_wt,2471]⟩,⟨[Aw9,Qi,XK,KS,Ol,Oi,XA,RY,_rY,Nf,_rG,Nw,Me],[1,144,-165,578,3294,4940,9356,2576,7627,7423,_wt,8197,2471]⟩,⟨[Aw9,Qi,XK,Yy,ME,KS,Ol,Rj,Oi,XA,RY,tS,_rG,Me],[1,144,-165,16394,774,578,3294,8197,4940,1159,PV,570,_wt,2471]⟩,⟨[Aw9,Qi,XK,ME,KS,Ol,Oi,XV,tS,Nf,_rG,Nw,Me],[1,144,-165,11932,578,3294,4940,9356,_wn,PV,_wt,8197,2471]⟩,⟨[Aw9,Qi,XK,Yy,ME,Ol,Rj,Oi,XA,RY,qW,Z8,Nw,Me],[1,144,-171,15254,204,3294,7627,4940,_wn,PV,578,_wt,570,2471]⟩,⟨[Aw9,Qi,XK,ME,Ol,Oi,XV,tS,Nf,qW,Z8,Nw,Me],[1,144,-171,11932,3294,4940,9356,_wn,PV,578,_wt,8197,2471]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 OK) (_m 8203 OX)) (_m (-8197) OB)) (_m (-4940) Os)) (_m 6397 Qh)) (_m (-9999) QN)) (_m 3294 Rw)) (_m 10001 OB)) (_m 2471 SQ)) (_m 578 QX)) (_m 144 Xw)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 OK) (_m 8203 OX)) (_m (-8197) OB)) (_m (-4940) Os)) (_m 6397 Qh)) (_m (-9999) QN)) (_m 3294 Rw)) (_m 10001 OB)) (_m 2471 SQ)) (_m 578 QX)) (_m 144 Xw)))],[1,1]⟩,⟨[AZH,Qi,XK,ME,KS,Ol,lE,TJ,Nf,AVN,_rQ,NH,Me],[1,144,-9758,6095,578,3294,3263,1804,5891,8203,1,576,2471]⟩,⟨[AZH,XK,PG,ME,KS,TJ,Ss,_rJ,UF,ZL,RY,vJ,NH],[3,-48,432,9306,1734,5412,7413,2475,1,9882,24581,14728,1]⟩,⟨[AZH,XK,PG,ME,KS,TJ,Ss,_rJ,Nf,UF,_r3,XV,NH],[3,-48,432,43769,1734,5412,7413,2475,24581,1,9882,24610,1]⟩,⟨[AZH,Qi,XK,PG,KS,TJ,Ss,_rJ,Nf,UF,ZL,AWM,NH],[177,19159,-871784,6329,102306,319308,437367,146025,1143735,59,583038,868952,76695]⟩,⟨[AZH,Qi,XK,ME,KS,TJ,_rT,Nf,UF,ZL,lM,vJ,NH],[3,432,-19800,8399,1734,5412,7413,17669,1,9882,2475,14728,_wn]⟩,⟨[AZH,Qi,XK,PG,KS,TJ,lM,_rT,UF,ZL,RY,vJ,NH],[129,9306,-851400,9270,74562,232716,106425,318759,43,424926,908087,633304,37267]⟩,⟨[AZH,XK,PG,ME,KS,TJ,_rK,Ss,UF,RY,_rW,vJ,NH],[3,-12,432,19188,1734,5412,7407,7413,1,24581,9882,24610,1]⟩,⟨[AZH,XK,PG,ME,KS,TJ,Ss,_rJ,Nf,UF,ZL,XV,NH],[3,-48,432,33887,1734,5412,7413,2475,24581,1,9882,14728,1]⟩,⟨[AZH,Qi,XK,ME,KS,TJ,lM,_rT,Nf,UF,ZL,XV,NH],[3,432,-19800,8399,1734,5412,2475,7413,17669,1,9882,14728,_wn]⟩,⟨[AZH,XK,PG,ME,KS,TJ,_rK,Ss,UF,XV,_rW,Nw,NH],[3,-12,432,19188,1734,_wz,7407,7413,1,24610,9882,24581,1]⟩,⟨[AZH,Qi,XK,PG,KS,lE,TJ,Nf,_rZ,ZL,AYK,NH,WM,Me],[295,22113,-2402480,20367,170510,1252334,532180,904721,579203,971730,868952,378201,868952,728945]⟩,⟨[AZH,Qi,XK,PG,KS,lE,TJ,Nf,UF,ZL,AT5,NH,Me],[177,19159,-572536,6329,102306,1446562,319308,1143735,59,583038,868952,76695,437367]⟩,⟨[AZH,XK,PG,ME,KS,Ol,TJ,Ss,lM,Tt,_rM,_rS,NH,WM],[30,-324740,4320,93378,17340,98820,70582,74130,90010,98502,57332,8231,15,98502]⟩,⟨[AZH,XK,PG,ME,KS,lE,WE,Tt,_rM,_rS,_rR,NH,WM,Me],[36,-76224,5184,126170,20808,19056,118584,104086,89973,2819,70582,18,104086,88956]⟩,⟨[AZH,XK,BAE,PG,KS,Ol,_rU,lE,_rE,Nf,Tt,Nw,NH,WM,Me],[7,-68145,49090,1008,4046,23058,24545,63782,32785,4409,49181,11917,16396,49181,17297]⟩,⟨[AZH,Qi,XK,PG,KS,Ol,TJ,lM,Ss,_rE,Nf,Tt,NH,WM],[59,3105,-1735603,5391,34102,194346,106436,435125,145789,193579,46549,290398,109239,290398]⟩,⟨[AZH,XK,BD6,PG,ME,KS,Ol,Rj,TJ,_rK,Ss,Tt,_rR,NH,WM],[2,46100,32810,288,12791,1156,6588,16405,19994,4936,4942,1,19,1,1]⟩,⟨[AZH,Qi,XK,KS,Ol,Ss,AZI,Nf,Tt,_rM,_rS,_rR,WM,Me],[10,1440,-30510,5780,32940,10080,11530,30706,32746,17321,6543,31126,32746,14630]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 OK) (_m 8218 OX)) (_m (-8212) OB)) (_m (-4949) Os)) (_m 7505 Qh)) (_m (-9999) QN)) (_m 3300 Rw)) (_m 10001 (_k 0))) (_m 2476 SQ)) (_m 576 QX)) (_m 144 Xw)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 OK) (_m 8218 OX)) (_m (-8212) OB)) (_m (-4949) Os)) (_m 7505 Qh)) (_m (-9999) QN)) (_m 3300 Rw)) (_m 10001 (_k 0))) (_m 2476 SQ)) (_m 576 QX)) (_m 144 Xw)))],[1,1]⟩,⟨[AmR,XK,PG,KS,Oi,_rP,Nf,_rL,WE,Nw,_rQ,NH,Me],[1,-8218,144,576,vV,10075,2571,8218,ZX,_wq,4505,1857,jZ]⟩,⟨[AmR,Qi,XK,Yy,ME,KS,Rj,Oi,XA,Nf,Z8,WE,Nw,Me],[1,144,-1153,15284,11311,576,7642,vV,_wn,PV,_wt,ZX,570,jZ]⟩,⟨[AmR,Yy,PG,ME,KS,Rj,Oi,XA,_rP,RY,WE,NH,Me],[2,32848,288,14995,1152,16424,9898,12,13,19994,6600,1,4952]⟩]
private theorem I40:FQ.AXm 0 FNn=true:=by decide+kernel
private theorem Bm3 (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx FNn i).rs:=FQ.AYZ e 0 FNn I40 i
private abbrev FNo:List FQ.C:=[⟨[AmR,_rO,PG,ME,KS,Rj,Oi,_rP,Nf,_rZ,WE,NH,Me],[2,32848,288,34959,1152,16424,9898,19,19970,12,6600,7,4952]⟩,⟨[AmR,Qi,XK,ME,KS,Oi,_rV,Nf,_rL,WE,Nw,NH,Me],[3,432,-24654,27017,1728,14847,24655,23081,24654,_wj,24636,_wn,7428]⟩,⟨[AmR,Yy,PG,ME,KS,Rj,Oi,_rV,RY,WE,vJ,NH,Me],[3,49272,432,22512,1728,24636,14847,1,_wz,_wj,18,1,7428]⟩,⟨[AmR,_rO,PG,ME,KS,Rj,Oi,XV,tS,Nf,UF,WE,Me],[1,16424,144,17504,576,_wq,vV,7,1,PV,1,ZX,jZ]⟩,⟨[AmR,XK,PG,KS,Ol,Oi,_rP,Nf,_rL,Nw,_rQ,NH,Me],[1,-4918,144,576,ZX,vV,10075,2571,8218,_wq,4505,1857,jZ]⟩,⟨[AmR,Qi,XK,ME,KS,Ol,Oi,_rV,Nf,_rL,Nw,NH,Me],[3,432,-14754,27017,1728,_wj,14847,24655,23081,24654,24636,_wn,7428]⟩,⟨[AmR,Qi,XK,ME,KS,Oi,XA,Nf,WE,Z8,Nw,vJ,Me],[1,144,-1153,11311,576,vV,_wn,PV,ZX,_wt,_wq,7642,jZ]⟩,⟨[AmR,Qi,XK,ME,KS,Ol,Oi,XA,RY,XV,_rG,Nw,Me],[1,144,-159,1312,576,ZX,vV,_wn,PV,7642,_wt,_wq,jZ]⟩,⟨[AmR,Qi,XK,Yy,ME,KS,Ol,Rj,Oi,XA,RY,_rX,_rG,Me],[1,144,-159,16424,1312,576,ZX,_wq,vV,_wn,PV,570,_wt,jZ]⟩,⟨[AmR,Qi,XK,KS,Ol,Oi,XA,RY,_rY,Nf,_rG,Nw,Me],[1,144,-159,576,ZX,vV,9371,3669,7642,6330,_wt,_wq,jZ]⟩,⟨[AmR,Qi,XK,Yy,ME,KS,Ol,Rj,Oi,XA,RY,tS,_rG,Me],[1,144,-159,16424,1882,576,ZX,_wq,vV,1159,PV,570,_wt,jZ]⟩,⟨[AmR,Qi,XK,ME,KS,Ol,Oi,XV,tS,Nf,_rG,Nw,Me],[1,144,-159,13040,576,ZX,vV,9371,_wn,PV,_wt,_wq,jZ]⟩,⟨[AmR,Qi,XK,ME,Ol,Oi,XA,RY,XV,qW,Z8,Nw,Me],[1,144,-157,1312,ZX,vV,_wn,PV,7642,576,_wt,_wq,jZ]⟩,⟨[AmR,Qi,XK,Yy,ME,Ol,Rj,Oi,XA,RY,_rX,qW,Z8,Me],[1,144,-157,16424,1312,ZX,_wq,vV,_wn,PV,570,576,_wt,jZ]⟩,⟨[AmR,Qi,XK,Ol,Oi,XA,RY,_rY,Nf,qW,Z8,Nw,Me],[1,144,-157,ZX,vV,9371,3669,7642,6330,576,_wt,_wq,jZ]⟩,⟨[AmR,Qi,XK,Yy,ME,Ol,Rj,Oi,XA,RY,tS,qW,Z8,Me],[1,144,-157,16424,1882,ZX,_wq,vV,1159,PV,570,576,_wt,jZ]⟩,⟨[AmR,Qi,XK,ME,Ol,Oi,XV,tS,Nf,qW,Z8,Nw,Me],[1,144,-157,13040,ZX,vV,9371,_wn,PV,576,_wt,_wq,jZ]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 OK) (_m 8218 OX)) (_m (-8212) OB)) (_m (-4949) Os)) (_m 7505 Qh)) (_m (-9999) QN)) (_m 3300 Rw)) (_m 10001 OB)) (_m 2476 SQ)) (_m 576 QX)) (_m 144 Xw)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 OK) (_m 8218 OX)) (_m (-8212) OB)) (_m (-4949) Os)) (_m 7505 Qh)) (_m (-9999) QN)) (_m 3300 Rw)) (_m 10001 OB)) (_m 2476 SQ)) (_m 576 QX)) (_m 144 Xw)))],[1,1]⟩,⟨[AuH,Qi,XK,ME,KS,Ol,lE,TJ,Nf,AVN,_rQ,NH,Me],[1,144,-9776,7218,576,ZX,3269,1789,5906,8218,1,576,jZ]⟩,⟨[AuH,XK,PG,ME,KS,TJ,Ss,_rJ,UF,ZL,RY,vJ,NH],[3,-60,432,12612,1728,5367,7428,2481,1,_wj,24626,14755,1]⟩,⟨[AuH,XK,PG,ME,KS,TJ,Ss,_rJ,Nf,UF,_r3,XV,NH],[3,-60,432,47138,1728,5367,7428,2481,24626,1,_wj,24655,1]⟩,⟨[AuH,Qi,XK,PG,KS,TJ,Ss,_rJ,Nf,UF,ZL,AWM,NH],[177,22483,-874085,3005,101952,316653,438252,146379,1093206,59,584100,870545,89991]⟩,⟨[AuH,Qi,XK,ME,KS,TJ,_rT,Nf,UF,ZL,lM,vJ,NH],[3,432,-19848,11750,1728,5367,7428,17714,1,_wj,2481,14755,_wn]⟩,⟨[AuH,Qi,XK,PG,KS,TJ,lM,_rT,UF,ZL,RY,vJ,NH],[129,12612,-853464,5964,74304,230781,106683,319404,43,425700,857126,634465,50491]⟩,⟨[AuH,XK,PG,ME,KS,TJ,_rK,Ss,UF,RY,_rW,vJ,NH],[3,-12,432,22512,1728,5367,7419,7428,1,24626,_wj,24655,1]⟩,⟨[AuH,XK,PG,ME,KS,TJ,Ss,_rJ,Nf,UF,ZL,XV,NH],[3,-60,432,37238,1728,5367,7428,2481,24626,1,_wj,14755,1]⟩,⟨[AuH,Qi,XK,ME,KS,TJ,lM,_rT,Nf,UF,ZL,XV,NH],[3,432,-19848,11750,1728,5367,2481,7428,17714,1,_wj,14755,_wn]⟩,⟨[AuH,XK,PG,ME,KS,TJ,_rK,Ss,UF,XV,_rW,Nw,NH],[3,-12,432,22512,1728,_wz,7419,7428,1,24655,_wj,24626,1]⟩,⟨[AuH,Qi,XK,PG,KS,lE,TJ,Nf,_rZ,ZL,AYK,NH,WM,Me],[59,5527,-481381,2969,33984,250927,105551,163734,116053,194700,174109,80164,174109,146084]⟩,⟨[AuH,Qi,XK,PG,KS,lE,TJ,Nf,UF,ZL,AT5,NH,Me],[177,22483,-573598,3005,101952,1449217,316653,1093206,59,584100,870545,89991,438252]⟩,⟨[AuH,XK,PG,ME,KS,Ol,TJ,Ss,lM,Tt,_rM,_rS,NH,WM],[30,-325400,4320,126438,17280,99000,70162,74280,90190,98682,57437,8246,15,98682]⟩,⟨[AuH,XK,PG,ME,KS,lE,WE,Tt,_rM,_rS,_rR,NH,WM,Me],[36,-76368,5184,165758,20736,19092,118800,104386,89973,2879,70162,18,104386,89136]⟩]
private theorem I41:FQ.AXm 0 FNo=true:=by decide+kernel
private theorem BJ4 (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx FNo i).rs:=FQ.AYZ e 0 FNo I41 i
private abbrev FNp:List FQ.C:=[⟨[AuH,XK,BAE,PG,_r1,KS,Ol,_rU,lE,_rE,Tt,Nw,NH,WM,Me],[3,-35773,25730,432,23,1728,_wj,12865,30177,X8,22512,7498,7505,22512,7428]⟩,⟨[AuH,Qi,XK,PG,KS,Ol,TJ,lM,Ss,_rE,Nf,Tt,NH,WM],[59,4207,-1738907,4289,33984,194700,105551,435951,146084,193933,29094,290929,113824,290929]⟩,⟨[AuH,XK,BD6,PG,ME,KS,Ol,Rj,TJ,_rK,Ss,Tt,_rR,NH,WM],[2,46184,32870,288,X8,1152,6600,16435,19994,4944,4952,1,19,1,1]⟩,⟨[AuH,Qi,XK,KS,Ol,Ss,AZI,Nf,Tt,_rM,_rS,_rR,WM,Me],[1,144,-3049,576,ZX,1007,_wt,1751,3063,2062,546,2881,3063,1469]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 OK) (_m 82135 OX)) (_m (-82129) OB)) (_m (-49497) Os)) (_m 75032 Qh)) (_m (-99999) QN)) (_m 32999 Rw)) (_m 100001 (_k 0))) (_m 24750 SQ)) (_m 5756 QX)) (_m 1439 Xw)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 OK) (_m 82135 OX)) (_m (-82129) OB)) (_m (-49497) Os)) (_m 75032 Qh)) (_m (-99999) QN)) (_m 32999 Rw)) (_m 100001 (_k 0))) (_m 24750 SQ)) (_m 5756 QX)) (_m 1439 Xw)))],[1,1]⟩,⟨[AXd,XK,PG,KS,Oi,_rP,Nf,_rL,WE,Nw,_rQ,NH,Me],[1,-82135,1439,5756,49497,100714,25683,82135,32999,82129,44978,18579,24750]⟩,⟨[AXd,Qi,XK,Yy,ME,KS,Rj,Oi,XA,Nf,Z8,WE,Nw,Me],[1,1439,-11513,152758,113153,5756,76379,49497,17269,99999,11513,32999,5750,24750]⟩,⟨[AXd,Yy,PG,ME,KS,Rj,Oi,_rP,RY,WE,vJ,NH,Me],[2,328516,2878,150061,11512,164258,98994,1,199994,65998,12,1,49500]⟩,⟨[AXd,_rO,PG,ME,KS,Rj,Oi,_rP,Nf,_rZ,WE,NH,Me],[2,328516,2878,350013,11512,164258,98994,19,199970,12,65998,7,49500]⟩,⟨[AXd,Qi,XK,ME,KS,Oi,_rV,Nf,_rL,WE,Nw,NH,Me],[3,4317,-246405,270383,17268,148491,246406,230921,246405,98997,246387,17269,74250]⟩,⟨[AXd,Yy,PG,ME,KS,Rj,Oi,_rV,RY,WE,vJ,NH,Me],[3,492774,4317,225093,17268,246387,148491,1,299993,98997,18,1,74250]⟩,⟨[AXd,_rO,PG,ME,KS,Rj,Oi,XV,tS,Nf,UF,WE,Me],[1,164258,1439,175031,5756,82129,49497,7,1,99999,1,32999,24750]⟩,⟨[AXd,XK,PG,KS,Ol,Oi,_rP,Nf,_rL,Nw,_rQ,NH,Me],[1,-49136,1439,5756,32999,49497,100714,25683,82135,82129,44978,18579,24750]⟩,⟨[AXd,Qi,XK,ME,KS,Ol,Oi,_rV,Nf,_rL,Nw,NH,Me],[3,4317,-147408,270383,17268,98997,148491,246406,230921,246405,246387,17269,74250]⟩,⟨[AXd,Qi,XK,ME,KS,Oi,XA,Nf,WE,Z8,Nw,vJ,Me],[1,1439,-11513,113153,5756,49497,17269,99999,32999,11513,82129,76379,24750]⟩,⟨[AXd,Qi,XK,ME,KS,Ol,Oi,XA,RY,XV,_rG,Nw,Me],[1,1439,-1540,13154,5756,32999,49497,17269,99999,76379,11513,82129,24750]⟩,⟨[AXd,Qi,XK,Yy,ME,KS,Ol,Rj,Oi,XA,RY,_rX,_rG,Me],[1,1439,-1540,164258,13154,5756,32999,82129,49497,17269,99999,5750,11513,24750]⟩,⟨[AXd,Qi,XK,KS,Ol,Oi,XA,RY,_rY,Nf,_rG,Nw,Me],[1,1439,-1540,5756,32999,49497,93648,36774,76379,63225,11513,82129,24750]⟩,⟨[AXd,Qi,XK,Yy,ME,KS,Ol,Rj,Oi,XA,RY,tS,_rG,Me],[1,1439,-1540,164258,18904,5756,32999,82129,49497,11519,99999,5750,11513,24750]⟩,⟨[AXd,Qi,XK,ME,KS,Ol,Oi,XV,tS,Nf,_rG,Nw,Me],[1,1439,-1540,130422,5756,32999,49497,93648,17269,99999,11513,82129,24750]⟩,⟨[AXd,Qi,XK,ME,Ol,Oi,XA,RY,XV,qW,Z8,Nw,Me],[1,1439,-1538,13154,32999,49497,17269,99999,76379,5756,11513,82129,24750]⟩,⟨[AXd,Qi,XK,Yy,ME,Ol,Rj,Oi,XA,RY,_rX,qW,Z8,Me],[1,1439,-1538,164258,13154,32999,82129,49497,17269,99999,5750,5756,11513,24750]⟩,⟨[AXd,Qi,XK,Ol,Oi,XA,RY,_rY,Nf,qW,Z8,Nw,Me],[1,1439,-1538,32999,49497,93648,36774,76379,63225,5756,11513,82129,24750]⟩,⟨[AXd,Qi,XK,Yy,ME,Ol,Rj,Oi,XA,RY,tS,qW,Z8,Me],[1,1439,-1538,164258,18904,32999,82129,49497,11519,99999,5750,5756,11513,24750]⟩,⟨[AXd,Qi,XK,ME,Ol,Oi,XV,tS,Nf,qW,Z8,Nw,Me],[1,1439,-1538,130422,32999,49497,93648,17269,99999,5756,11513,82129,24750]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 OK) (_m 82135 OX)) (_m (-82129) OB)) (_m (-49497) Os)) (_m 75032 Qh)) (_m (-99999) QN)) (_m 32999 Rw)) (_m 100001 OB)) (_m 24750 SQ)) (_m 5756 QX)) (_m 1439 Xw)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 OK) (_m 82135 OX)) (_m (-82129) OB)) (_m (-49497) Os)) (_m 75032 Qh)) (_m (-99999) QN)) (_m 32999 Rw)) (_m 100001 OB)) (_m 24750 SQ)) (_m 5756 QX)) (_m 1439 Xw)))],[1,1]⟩,⟨[Ajq,Qi,XK,ME,KS,Ol,lE,TJ,Nf,AVN,_rQ,NH,Me],[1,1439,-97553,72257,5756,32999,_wx,17872,59103,82135,1,5756,24750]⟩,⟨[Ajq,XK,PG,ME,KS,TJ,Ss,_rJ,UF,ZL,RY,vJ,NH],[3,-72,4317,126096,17268,53616,74250,24756,1,98997,246377,147409,1]⟩,⟨[Ajq,XK,PG,ME,KS,TJ,Ss,_rJ,Nf,UF,_r3,XV,NH],[3,-72,4317,471470,17268,53616,74250,24756,246377,1,98997,246406,1]⟩,⟨[Ajq,Qi,XK,PG,KS,TJ,Ss,_rJ,Nf,UF,ZL,AWM,NH],[177,225064,-8701379,29639,1018812,3163344,4380750,1460604,10935219,59,5840823,8697131,900315]⟩,⟨[Ajq,Qi,XK,ME,KS,TJ,_rT,Nf,UF,ZL,lM,vJ,NH],[3,4317,-198048,117770,17268,53616,74250,177305,1,98997,24756,147409,17269]⟩,⟨[Ajq,Qi,XK,PG,KS,TJ,lM,_rT,UF,ZL,RY,vJ,NH],[129,126096,-8516064,59535,742524,2305488,1064508,3192750,43,4256871,8576675,6338587,504427]⟩]
private theorem I42:FQ.AXm 0 FNp=true:=by decide+kernel
private theorem BkS (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx FNp i).rs:=FQ.AYZ e 0 FNp I42 i
private abbrev FNq:List FQ.C:=[⟨[Ajq,XK,PG,ME,KS,TJ,_rK,Ss,UF,RY,_rW,vJ,NH],[3,-18,4317,225093,17268,53616,74241,74250,1,246377,98997,246406,1]⟩,⟨[Ajq,XK,PG,ME,KS,TJ,Ss,_rJ,Nf,UF,ZL,XV,NH],[3,-72,4317,372473,17268,53616,74250,24756,246377,1,98997,147409,1]⟩,⟨[Ajq,Qi,XK,ME,KS,TJ,lM,_rT,Nf,UF,ZL,XV,NH],[3,4317,-198048,117770,17268,53616,24756,74250,177305,1,98997,147409,17269]⟩,⟨[Ajq,XK,PG,ME,KS,TJ,_rK,Ss,UF,XV,_rW,Nw,NH],[3,-18,4317,225093,17268,299993,74241,74250,1,246406,98997,246377,1]⟩,⟨[Ajq,Qi,XK,PG,KS,lE,TJ,Nf,_rZ,ZL,AYK,NH,WM,Me],[295,276834,-24018015,147671,1698020,12527352,5272240,8201553,5797989,9734705,8697131,4006478,8697131,7301250]⟩,⟨[Ajq,Qi,XK,PG,KS,lE,TJ,Nf,UF,ZL,AT5,NH,Me],[177,225064,-5713678,29639,1018812,14474116,3163344,10935219,59,5840823,8697131,900315,4380750]⟩,⟨[Ajq,XK,PG,ME,KS,Ol,TJ,Ss,lM,Tt,_rM,_rS,NH,WM],[30,-3242510,43170,1265244,172680,989970,700486,742500,900310,985686,574856,82163,15,985686]⟩,⟨[Ajq,XK,PG,ME,KS,lE,WE,Tt,_rM,_rS,_rR,NH,WM,Me],[36,-757488,51804,1658390,207216,189372,1187964,1042726,899973,28547,700486,18,1042726,891000]⟩,⟨[Ajq,XK,BAE,PG,_r1,KS,Ol,_rU,lE,_rE,Tt,Nw,NH,WM,Me],[3,-357478,257498,4317,131,17268,98997,128749,301695,150061,225093,75133,75032,225093,74250]⟩,⟨[Ajq,Qi,XK,PG,KS,Ol,TJ,Ss,_rE,Nf,lM,Tt,NH,WM],[295,210836,-86805284,213669,1698020,9734705,5272240,7301250,9691871,1469757,21775543,14537954,5689427,14537954]⟩,⟨[Ajq,BD6,PG,ME,KS,Rj,TJ,WE,Tt,_rM,_rR,NH,WM,Me],[2,31562,2878,100565,11512,15781,2010,65998,49497,49496,49515,1,49497,49500]⟩,⟨[Ajq,Qi,XK,PG,KS,Ol,lE,TJ,Nf,ATd,Tt,NH,WM,Me],[295,210836,-38470596,213669,1698020,9734705,14474293,5272240,1469757,9691871,14537954,5689427,14537954,7301250]⟩,⟨[Ajq,Qi,XK,PG,KS,Ol,TJ,lM,Ss,_rE,Nf,Tt,NH,WM],[295,210836,-86805284,213669,1698020,9734705,5272240,21775543,7301250,9691871,1469757,14537954,5689427,14537954]⟩,⟨[Ajq,XK,BD6,PG,ME,KS,Ol,Rj,TJ,_rK,Ss,AT6,_rR,NH],[3,692956,492812,4317,225093,17268,98997,246406,299993,74241,74250,1,29,1]⟩,⟨[Ajq,Qi,XK,KS,Ol,Ss,AZI,Nf,Tt,_rM,_rS,_rR,WM,Me],[30,43170,-907700,172680,989970,302710,345390,523118,917738,619213,163319,862798,917738,439790]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 OK) (_m 8218 OX)) (_m (-8212) OB)) (_m (-4949) Os)) (_m 7502 Qh)) (_m (-9999) QN)) (_m 3300 Rw)) (_m 10001 (_k 0))) (_m 2476 SQ)) (_m 563 QX)) (_m 141 Xw)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 OK) (_m 8218 OX)) (_m (-8212) OB)) (_m (-4949) Os)) (_m 7502 Qh)) (_m (-9999) QN)) (_m 3300 Rw)) (_m 10001 (_k 0))) (_m 2476 SQ)) (_m 563 QX)) (_m 141 Xw)))],[1,1]⟩,⟨[BGL,_rH,PG,KS,Oi,_rP,Nf,_rL,WE,Nw,_rQ,NH,Me],[5,-41090,705,2815,24745,50372,12867,41090,16500,41060,22531,9282,12380]⟩,⟨[BGL,Qi,_rH,ME,KS,Oi,XA,Nf,Z8,WE,Nw,vJ,Me],[1,141,-1129,11437,563,vV,1693,PV,jH,ZX,_wq,7654,jZ]⟩,⟨[BGL,Yy,PG,ME,KS,Rj,Oi,XA,_rP,RY,WE,NH,Me],[2,32848,282,14989,1126,16424,9898,12,13,19994,6600,1,4952]⟩,⟨[BGL,_rO,PG,ME,KS,Rj,Oi,_rP,Nf,_rZ,WE,NH,Me],[2,32848,282,34953,1126,16424,9898,19,19970,12,6600,7,4952]⟩,⟨[BGL,Qi,_rH,ME,KS,Oi,_rV,Nf,_rL,WE,Nw,NH,Me],[3,423,-24654,27539,1689,14847,24655,23225,24654,_wj,24636,1693,7428]⟩,⟨[BGL,Yy,PG,ME,KS,Rj,Oi,_rV,RY,WE,vJ,NH,Me],[3,49272,423,22503,1689,24636,14847,1,_wz,_wj,18,1,7428]⟩,⟨[BGL,_rO,PG,ME,KS,Rj,Oi,XV,tS,Nf,UF,WE,Me],[1,16424,141,17501,563,_wq,vV,7,1,PV,1,ZX,jZ]⟩,⟨[BGL,_rH,PG,KS,Ol,Oi,_rP,Nf,_rL,Nw,_rQ,NH,Me],[5,-24590,705,2815,16500,24745,50372,12867,41090,41060,22531,9282,12380]⟩,⟨[BGL,Qi,_rH,ME,KS,Ol,Oi,_rV,Nf,_rL,Nw,NH,Me],[3,423,-14754,27539,1689,_wj,14847,24655,23225,24654,24636,1693,7428]⟩,⟨[BGL,Qi,_rH,ME,KS,Oi,XA,Nf,WE,Z8,Nw,vJ,Me],[1,141,-1129,11437,563,vV,1693,PV,ZX,jH,_wq,7654,jZ]⟩,⟨[BGL,Qi,_rH,Yy,ME,KS,Ol,Rj,Oi,XA,RY,_rG,Nw,Me],[1,141,-87,15308,1438,563,ZX,7654,vV,1693,PV,jH,558,jZ]⟩,⟨[BGL,Qi,_rH,ME,KS,Ol,Oi,XV,tS,Nf,_rG,Nw,Me],[1,141,-87,13130,563,ZX,vV,9347,1693,PV,jH,_wq,jZ]⟩,⟨[BGL,Qi,_rH,ME,Ol,Oi,XA,RY,XV,qW,Z8,Nw,Me],[1,141,-81,1438,ZX,vV,1693,PV,7654,563,jH,_wq,jZ]⟩,⟨[BGL,Qi,_rH,Yy,ME,Ol,Rj,Oi,XA,RY,_rX,qW,Z8,Me],[1,141,-81,16424,1438,ZX,_wq,vV,1693,PV,558,563,jH,jZ]⟩,⟨[BGL,Qi,_rH,Ol,Oi,XA,RY,_rY,Nf,qW,Z8,Nw,Me],[1,141,-81,ZX,vV,9347,3783,7654,6216,563,jH,_wq,jZ]⟩,⟨[BGL,Qi,_rH,Yy,ME,Ol,Rj,Oi,XA,RY,tS,qW,Z8,Me],[1,141,-81,16424,1996,ZX,_wq,vV,1135,PV,558,563,jH,jZ]⟩]
private theorem I43:FQ.AXm 0 FNq=true:=by decide+kernel
private theorem BGK (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx FNq i).rs:=FQ.AYZ e 0 FNq I43 i
private abbrev FNr:List FQ.C:=[⟨[BGL,Qi,_rH,ME,Ol,Oi,XV,tS,Nf,qW,Z8,Nw,Me],[1,141,-81,13130,ZX,vV,9347,1693,PV,563,jH,_wq,jZ]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 OK) (_m 8218 OX)) (_m (-8212) OB)) (_m (-4949) Os)) (_m 7502 Qh)) (_m (-9999) QN)) (_m 3300 Rw)) (_m 10001 OB)) (_m 2476 SQ)) (_m 563 QX)) (_m 141 Xw)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 OK) (_m 8218 OX)) (_m (-8212) OB)) (_m (-4949) Os)) (_m 7502 Qh)) (_m (-9999) QN)) (_m 3300 Rw)) (_m 10001 OB)) (_m 2476 SQ)) (_m 563 QX)) (_m 141 Xw)))],[1,1]⟩,⟨[Abm,Qi,_rH,ME,KS,Ol,lE,TJ,Nf,AVN,_rQ,NH,Me],[1,141,-9776,7392,563,ZX,3269,1789,5954,8218,1,564,jZ]⟩,⟨[Abm,_rH,PG,ME,KS,TJ,Ss,_rJ,UF,ZL,RY,vJ,NH],[3,-60,423,12603,1689,5367,7428,2481,1,_wj,24626,14755,1]⟩,⟨[Abm,_rH,PG,ME,KS,TJ,Ss,_rJ,Nf,UF,_r3,XV,NH],[3,-60,423,47129,1689,5367,7428,2481,24626,1,_wj,24655,1]⟩,⟨[Abm,Qi,_rH,PG,KS,TJ,Ss,_rJ,Nf,UF,ZL,AWM,NH],[177,22474,-874085,2483,99651,316653,438252,146379,1093350,59,584100,870545,89955]⟩,⟨[Abm,Qi,_rH,ME,KS,TJ,_rT,Nf,UF,ZL,lM,vJ,NH],[3,423,-19848,12272,1689,5367,7428,17858,1,_wj,2481,14755,1693]⟩,⟨[Abm,Qi,_rH,PG,KS,TJ,lM,_rT,UF,ZL,RY,vJ,NH],[129,12603,-853464,5586,72627,230781,106683,319404,43,425700,857270,634465,50455]⟩,⟨[Abm,_rH,PG,ME,KS,TJ,_rK,Ss,UF,RY,_rW,vJ,NH],[3,-12,423,22503,1689,5367,7419,7428,1,24626,_wj,24655,1]⟩,⟨[Abm,_rH,PG,ME,KS,TJ,Ss,_rJ,Nf,UF,ZL,XV,NH],[3,-60,423,37229,1689,5367,7428,2481,24626,1,_wj,14755,1]⟩,⟨[Abm,Qi,_rH,ME,KS,TJ,lM,_rT,Nf,UF,ZL,XV,NH],[3,423,-19848,12272,1689,5367,2481,7428,17858,1,_wj,14755,1693]⟩,⟨[Abm,_rH,PG,ME,KS,TJ,_rK,Ss,UF,XV,_rW,Nw,NH],[3,-12,423,22503,1689,_wz,7419,7428,1,24655,_wj,24626,1]⟩,⟨[Abm,Qi,_rH,PG,KS,lE,TJ,Nf,_rZ,ZL,AYK,NH,WM,Me],[59,5524,-481381,2795,33217,250927,105551,163782,116053,194700,174109,80152,174109,146084]⟩,⟨[Abm,Qi,_rH,PG,KS,lE,TJ,Nf,UF,ZL,AT5,NH,Me],[177,22474,-573598,2483,99651,1449217,316653,1093350,59,584100,870545,89955,438252]⟩,⟨[Abm,_rH,PG,ME,KS,Ol,TJ,Ss,lM,Tt,_rM,_rS,NH,WM],[30,-325400,4230,126348,16890,99000,70162,74280,90190,98682,57437,8246,15,98682]⟩,⟨[Abm,_rH,PG,ME,KS,lE,TJ,WE,Tt,_rM,_rS,NH,WM,Me],[30,-63640,4230,126348,16890,15910,70162,99000,98682,57437,8246,15,98682,74280]⟩,⟨[Abm,Qi,_rH,BgA,PG,KS,Ol,_rU,Ss,_rE,lM,Tt,Nw,NH,WM],[124,11,-7685274,1060690,17473,69812,409200,530345,307024,619726,1552650,929651,308509,309969,929651]⟩,⟨[Abm,_rH,_r8,QH,PG,KS,lE,WE,Tt,_rM,_rS,NH,WM,Me],[36,-76368,165650,70162,5076,20268,19092,118800,104386,89973,2879,18,104386,89136]⟩,⟨[Abm,Qi,_rH,PG,KS,Ol,lE,TJ,Nf,ATd,Tt,NH,WM,Me],[59,4204,-770835,4115,33217,194700,289867,105551,29142,193933,290929,113812,290929,146084]⟩,⟨[Abm,_rH,_r8,QH,BSY,PG,KS,Ol,Rj,Ss,_rE,Nf,Tt,NH,WM],[2,34648,29227,15893,24630,282,1126,6600,12315,4952,1648,16698,2473,825,2473]⟩,⟨[Abm,Qi,_rH,PG,KS,Ol,TJ,lM,Ss,_rE,Nf,Tt,NH,WM],[59,4204,-1738907,4115,33217,194700,105551,435951,146084,193933,29142,290929,113812,290929]⟩,⟨[Abm,_rH,(_l (_k 90) lA),PG,ME,KS,Ol,Rj,TJ,_rK,Ss,Tt,_rR,NH,WM],[2,46184,32870,282,15001,1126,6600,16435,19994,4944,4952,1,19,1,1]⟩,⟨[Abm,Qi,_rH,KS,Ol,Ss,AZI,Nf,Tt,_rM,_rS,_rR,WM,Me],[1,141,-2961,563,ZX,975,jH,1603,3041,2099,527,2843,3041,1501]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 292 OK) (_m 49860 OX)) (_m (-50144) OB)) (_m (-30877) Os)) (_m 45770 Qh)) (_m (-61055) QN)) (_m 20585 Rw)) (_m 100001 (_k 0))) (_m 15440 SQ)) (_m 3751 QX)) (_m 901 Xw)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 292 OK) (_m 49860 OX)) (_m (-50144) OB)) (_m (-30877) Os)) (_m 45770 Qh)) (_m (-61055) QN)) (_m 20585 Rw)) (_m 100001 (_k 0))) (_m 15440 SQ)) (_m 3751 QX)) (_m 901 Xw)))],[1,1]⟩,⟨[Ast,Wy,PG,KS,Oi,_rP,Nf,_rL,WE,Nw,_rQ,NH,Me],[5,-249300,4505,18755,154385,305973,78583,249300,102925,250720,137414,56673,77200]⟩,⟨[Ast,Qi,Wy,Yy,ME,KS,Rj,Oi,XA,Nf,Z8,WE,Nw,Me],[1,901,-7500,92512,67790,3751,46256,30877,11104,61055,7500,20585,3888,15440]⟩,⟨[Ast,PG,ME,KS,Oi,RY,XV,UF,WE,Nw,NH,Me],[3,2703,136434,11253,92631,181997,_w0,292,61755,150432,292,46320]⟩,⟨[Ast,Yy,PG,ME,KS,Rj,Oi,RY,_rX,UF,WE,NH,Me],[3,300864,2703,136434,11253,150432,92631,181997,560,292,61755,292,46320]⟩,⟨[Ast,Yy,PG,KS,Rj,Oi,_rY,Nf,_rZ,WE,Nw,NH,Me],[7,274828,6307,26257,137414,216139,318431,85,211606,144095,213594,106825,108080]⟩,⟨[Ast,Yy,PG,ME,KS,Rj,Oi,RY,tS,UF,WE,NH,Me],[1,100288,901,45758,3751,50144,30877,61039,280,284,20585,4,15440]⟩,⟨[Ast,_rO,PG,ME,KS,Rj,Oi,XV,tS,Nf,UF,WE,Me],[1,100288,901,106825,3751,50144,30877,8,292,61055,292,20585,15440]⟩,⟨[Ast,Wy,PG,KS,Ol,Oi,_rP,Nf,_rL,Nw,_rQ,NH,Me],[5,-146375,4505,18755,102925,154385,305973,78583,249300,250720,137414,56673,77200]⟩]
private theorem I44:FQ.AXm 0 FNr=true:=by decide+kernel
private theorem Akz (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx FNr i).rs:=FQ.AYZ e 0 FNr I44 i
private abbrev FNs:List FQ.C:=[⟨[Ast,Qi,Wy,ME,KS,Oi,XA,RY,WE,Z8,Nw,vJ,Me],[1,901,-7500,6735,3751,30877,11104,61055,20585,7500,50144,46256,15440]⟩,⟨[Ast,Qi,Wy,ME,KS,Oi,XV,tS,Nf,WE,Z8,Nw,Me],[1,901,-7500,78894,3751,30877,57360,11104,61055,20585,7500,50144,15440]⟩,⟨[Ast,Qi,Wy,ME,KS,Ol,Oi,XA,RY,XV,_rG,Nw,Me],[1,901,-1915,6735,3751,20585,30877,11104,61055,46256,7500,50144,15440]⟩,⟨[Ast,Qi,Wy,Yy,ME,KS,Ol,Rj,Oi,XA,RY,_rX,_rG,Me],[1,901,-1915,100288,6735,3751,20585,50144,30877,11104,61055,3888,7500,15440]⟩,⟨[Ast,Qi,Wy,KS,Ol,Oi,XA,RY,_rY,Nf,_rG,Nw,Me],[1,901,-1915,3751,20585,30877,57360,21534,46256,39521,7500,50144,15440]⟩,⟨[Ast,Qi,Wy,Yy,ME,KS,Ol,Rj,Oi,XA,RY,tS,_rG,Me],[1,901,-1915,100288,10623,3751,20585,50144,30877,7216,61055,3888,7500,15440]⟩,⟨[Ast,Qi,Wy,ME,KS,Ol,Oi,XV,tS,Nf,_rG,Nw,Me],[1,901,-1915,78894,3751,20585,30877,57360,11104,61055,7500,50144,15440]⟩,⟨[Ast,Qi,Wy,ME,Ol,Oi,XA,RY,XV,qW,Z8,Nw,Me],[1,901,-1919,6735,20585,30877,11104,61055,46256,3751,7500,50144,15440]⟩,⟨[Ast,Qi,Wy,Yy,ME,Ol,Rj,Oi,XA,RY,_rX,qW,Z8,Me],[1,901,-1919,100288,6735,20585,50144,30877,11104,61055,3888,3751,7500,15440]⟩,⟨[Ast,Qi,Wy,Ol,Oi,XA,RY,_rY,Nf,qW,Z8,Nw,Me],[1,901,-1919,20585,30877,57360,21534,46256,39521,3751,7500,50144,15440]⟩,⟨[Ast,Qi,Wy,Yy,ME,Ol,Rj,Oi,XA,RY,tS,qW,Z8,Me],[1,901,-1919,100288,10623,20585,50144,30877,7216,61055,3888,3751,7500,15440]⟩,⟨[Ast,Qi,Wy,ME,Ol,Oi,XV,tS,Nf,qW,Z8,Nw,Me],[1,901,-1919,78894,20585,30877,57360,11104,61055,3751,7500,50144,15440]⟩,⟨[Ast,Qi,Wy,ME,KS,Oi,_rV,Nf,_rL,WE,Nw,NH,Me],[3,2703,-149580,158954,11253,92631,_w0,138749,149580,61755,150432,11104,46320]⟩,⟨[Ast,Qi,Wy,ME,KS,Ol,Oi,_rV,Nf,_rL,Nw,NH,Me],[3,2703,-87825,158954,11253,61755,92631,_w0,138749,149580,150432,11104,46320]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 292 OK) (_m 49860 OX)) (_m (-50144) OB)) (_m (-30877) Os)) (_m 45770 Qh)) (_m (-61055) QN)) (_m 20585 Rw)) (_m 100001 OB)) (_m 15440 SQ)) (_m 3751 QX)) (_m 901 Xw)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 292 OK) (_m 49860 OX)) (_m (-50144) OB)) (_m (-30877) Os)) (_m 45770 Qh)) (_m (-61055) QN)) (_m 20585 Rw)) (_m 100001 OB)) (_m 15440 SQ)) (_m 3751 QX)) (_m 901 Xw)))],[1,1]⟩,⟨[Af2,Qi,Wy,PG,ME,KS,Ol,lE,TJ,AVN,_rQ,NH,Me],[8,5599,-442776,1609,123067,30008,164680,151864,398856,398880,2336,22396,123520]⟩,⟨[Af2,Wy,PG,ME,KS,TJ,Ss,_rJ,UF,ZL,RY,vJ,NH],[3,-48,2703,74679,11253,149571,46320,15444,292,61755,32426,88117,292]⟩,⟨[Af2,Wy,PG,ME,KS,TJ,Ss,_rJ,UF,ZL,XV,Nw,NH],[3,-48,2703,74679,11253,181997,46320,15444,292,61755,88117,32426,292]⟩,⟨[Af2,Qi,Wy,PG,KS,TJ,_rT,Nf,UF,ZL,lM,vJ,NH],[177,107105,-7289568,52372,663927,8824689,2732880,199454,17228,3643545,911196,5198903,445648]⟩,⟨[Af2,Wy,PG,ME,KS,TJ,Ss,_rJ,Nf,UF,ZL,XV,NH],[3,-48,2703,107105,11253,149571,46320,15444,32426,292,61755,88117,292]⟩,⟨[Af2,Qi,Wy,PG,KS,TJ,lM,_rT,Nf,UF,ZL,vJ,NH],[177,107105,-7289568,52372,663927,8824689,911196,2732880,199454,17228,3643545,5198903,445648]⟩,⟨[Af2,Wy,PG,ME,KS,TJ,_rK,Ss,UF,RY,_rW,vJ,NH],[3,-6,2703,136434,11253,149571,46311,46320,292,32426,61755,_w0,292]⟩,⟨[Af2,Wy,PG,ME,KS,TJ,_rK,Ss,UF,XV,_rW,Nw,NH],[3,-6,2703,136434,11253,181997,46311,46320,292,_w0,61755,32426,292]⟩,⟨[Af2,Wy,PG,ME,KS,lE,TJ,_rZ,ZL,_rR,AYK,NH,WM,Me],[5,-234745,4505,36348,18755,124774,185839,58258,102925,63446,88117,29859,88117,77200]⟩,⟨[Af2,Wy,PG,ME,KS,lE,TJ,Nf,UF,ZL,AT5,NH,Me],[3,-52730,2703,18988,11253,145358,149571,32426,292,61755,88117,292,46320]⟩,⟨[Af2,Wy,PG,ME,KS,Ol,Ss,lM,Tt,_rM,_rS,_rR,NH,WM],[36,-2218908,32436,1000498,135036,741060,555840,647916,636710,544239,17443,1829738,5256,636710]⟩,⟨[Af2,Wy,PG,ME,KS,lE,WE,Tt,_rM,_rS,_rR,NH,WM,Me],[36,-368304,32436,1000498,135036,92076,741060,636710,544239,17443,1829738,5256,636710,555840]⟩,⟨[Af2,Wy,A08,QH,PG,KS,Ol,_rU,Ss,_rE,Nf,lM,Tt,NH,WM],[7,-2595979,362034,167982,6307,26257,144095,181017,108080,211606,85,528803,318431,106825,318431]⟩,⟨[Af2,QH,BPW,PG,ME,KS,Rj,WE,Tt,_rM,_rS,NH,WM,Me],[4,215240,30692,3604,119692,15004,15346,82340,62220,60471,233,584,62220,61760]⟩,⟨[Af2,Wy,QH,PG,ME,KS,Ol,lE,TJ,ATd,Tt,NH,WM,Me],[5,-379083,145786,4505,77518,18755,102925,145359,103499,99428,_w0,50444,_w0,77200]⟩,⟨[Af2,Wy,A08,QH,PG,KS,Ol,_rU,lM,Ss,_rE,Nf,Tt,NH,WM],[7,-2595979,362034,167982,6307,26257,144095,181017,528803,108080,211606,85,318431,106825,318431]⟩,⟨[Af2,Wy,QH,BPW,PG,ME,KS,Ol,Rj,_rK,Ss,AT6,RY,NH],[3,430819,299443,299744,2703,136434,11253,61755,_w0,46311,46320,292,181997,292]⟩]
private theorem I45:FQ.AXm 0 FNs=true:=by decide+kernel
private theorem Auj (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx FNs i).rs:=FQ.AYZ e 0 FNs I45 i
private abbrev FNt:List FQ.C:=[⟨[Af2,Wy,A08,QH,PG,KS,Ol,_rU,lE,_rE,Nf,Tt,Adn,NH,Me],[7,-480767,362034,167982,6307,26257,144095,181017,420723,211606,85,318431,318431,106825,108080]⟩,⟨[Af2,Wy,PG,ME,KS,Ol,TJ,Ss,_rE,lM,Tt,_rR,NH,WM],[5,-871607,4505,77518,18755,102925,103499,77200,99428,222559,_w0,145786,50444,_w0]⟩,⟨[Af2,Wy,BT2,PG,ME,KS,Rj,TJ,_rE,WE,Tt,_rR,NH,WM,Me],[2,101950,96906,1802,60079,7502,48453,80162,20390,41170,30877,68005,10487,30877,30880]⟩,⟨[Af2,Wy,PG,ME,KS,Ol,lE,TJ,ATd,Tt,_rR,NH,WM,Me],[5,-379083,4505,77518,18755,102925,145359,103499,99428,_w0,145786,50444,_w0,77200]⟩,⟨[Af2,Wy,PG,ME,KS,Ol,TJ,lM,Ss,_rE,Tt,_rR,NH,WM],[5,-871607,4505,77518,18755,102925,103499,222559,77200,99428,_w0,145786,50444,_w0]⟩,⟨[Af2,Wy,BT2,PG,ME,KS,Ol,Rj,TJ,_rK,Ss,AT6,_rR,NH],[3,430819,299744,2703,136434,11253,61755,_w0,181997,46311,46320,292,117446,292]⟩,⟨[Af2,Qi,Wy,_r1,KS,Ol,Ss,AZI,Nf,Tt,_rM,_rR,WM,Me],[3,2703,-51437,105638,11253,61755,22327,22500,14947,35152,68464,149571,35152,23993]⟩]
private theorem I46:FQ.AXm 0 FNt=true:=by decide+kernel
private theorem BTy (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx FNt i).rs:=FQ.AYZ e 0 FNt I46 i
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h NB:ℤ}
def Dzw:VY:=⟨1,5002,-4999,-3073,4754,-9999,2049,4753,1538,415⟩
private theorem Re (o:AAj i v k r e w g a c x D h) (p:Ah5 i v k r e w g a c x D h)
 (L:h=8) (d:0<=NB) (P:8*k-4*w-34-31*i<=NB):0<=Dzw.value i v k r e g c x D+105*NB:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,NB,(r -e)/2]
 obtain ⟨N,q,V,s,M,j,n,m,t,F,S,T,B⟩:=o
 obtain ⟨E,U,f,A,u,y,C,G,W,H⟩:=p
 have hg:¬0<g:=OD E L
 suffices ans:0<=(1)*k+(5002)*r+(-4999)*e+(-3073)*g+(4754)*i+(-9999)*v+(2049)*D+(4753)*0+(1538)*c+(415)*x+(105)*NB by
  simp only[VY.value,Dzw,if_neg hg]
  exact AmP fun _J=>VU _E 0 _J ans
 by_contra! hn
 have K:1+(1)*k+(5002)*r+(-4999)*e+(-3073)*g+(4754)*i+(-9999)*v+(2049)*D+(4753)*0+(1538)*c+(415)*x+(105)*NB≤0:=OC hn
 obtain f|f:=f
 .obtain H|H|H:=H
  .obtain l|l:=lt_or_ge ((r-e)/2) 0
   .exact VU _E 1 l B.2 M j
   .obtain W|W|W:=W
    .exact VU _E 2 K L d S E.2 f V W H M n m F
    .obtain A|A:=A
     .exact VU _E 3 K P L l N S B.1 E.2 U A W H M F
     .obtain O|O:=lt_or_ge ((r-e)/2) 1
      .exact VU _E 4 O B.2 A.1 M
      .exact VU _E 5 K P L O N S B.1 E.2 A.1 A.2 V W H F
    .obtain A|A:=A
     .exact VU _E 6 K l d N S B.1 E.2 U f A H m F
     .obtain O|O:=lt_or_ge ((r-e)/2) 1
      .exact VU _E 4 O B.2 A.1 M
      .exact VU _E 7 K O d N S B.1 E.2 f V W.2 H m F
  .exact VU _E 8 K L d S T E.2 f V H M n m F
  .obtain G|G|G|G:=G
   .obtain Q|Q:=lt_or_ge ((r-e)/2) 0
    .exact VU _E 1 Q B.2 M j
    .obtain A|A:=A
     .exact VU _E 9 K P L Q N S B.1 E.2 U A G H M F
     .obtain O|O:=lt_or_ge ((r-e)/2) 1
      .exact VU _E 4 O B.2 A.1 M
      .exact VU _E 10 K P L O N S B.1 E.2 A.1 A.2 V G H F
   .exact VU _E 11 L G H
   .obtain Q|Q:=lt_or_ge ((r-e)/2) 0
    .exact VU _E 1 Q B.2 M j
    .obtain A|A:=A
     .obtain C|C|C|C:=C
      .exact VU _E 12 K P L N S T E.2 U A C G M F
      .exact VU _E 13 K P L Q N S T B.1 E.2 U A C G F
      .exact VU _E 14 K P L S T E.2 U A C V G M F
      .exact VU _E 15 K P L Q N S T B.1 E.2 U A C G F
     .obtain O|O:=lt_or_ge ((r-e)/2) 1
      .exact VU _E 4 O B.2 A.1 M
      .exact VU _E 16 K P L O N S T B.1 E.2 A.1 A.2 V G F
   .obtain Q|Q:=lt_or_ge ((r-e)/2) 0
    .exact VU _E 1 Q B.2 M j
    .obtain C|C|C|C:=C
     .obtain A|A:=A
      .exact VU _E 17 K P L N T E.2 U A C G H M F
      .obtain b|b:=lt_or_ge ((r-e)/2) 1
       .exact VU _E 4 b B.2 C M
       .exact VU _E 18 K P L b N T B.1 E.2 A.1 A.2 V G H F
     .obtain A|A:=A
      .exact VU _E 19 K P L Q N T B.1 E.2 U A C G H F
      .exact VU _E 20 A.1 C
     .obtain A|A:=A
      .exact VU _E 21 K L d T E.2 U A C V G H M F
      .exact VU _E 22 A.2 C
     .obtain A|A:=A
      .exact VU _E 23 K P L Q N T B.1 E.2 U A C G H F
      .obtain b|b:=lt_or_ge ((r-e)/2) 1
       .exact VU _E 4 b B.2 A.1 M
       .exact VU _E 18 K P L b N T B.1 E.2 A.1 A.2 V G H F
 .obtain H|H|H:=H
  .obtain l|l:=lt_or_ge ((r-e)/2) 0
   .exact VU _E 1 l B.2 M j
   .obtain W|W|W:=W
    .exact VU _E 24 K L d N S E.2 f V W H M m F
    .obtain A|A:=A
     .exact VU _E 3 K P L l N S B.1 E.2 U A W H M F
     .obtain O|O:=lt_or_ge ((r-e)/2) 1
      .exact VU _E 4 O B.2 A.1 M
      .exact VU _E 5 K P L O N S B.1 E.2 A.1 A.2 V W H F
    .obtain A|A:=A
     .exact VU _E 25 K l d N S B.1 E.2 f A H j m F
     .obtain O|O:=lt_or_ge ((r-e)/2) 1
      .exact VU _E 4 O B.2 A.1 M
      .exact VU _E 26 K O d N S B.1 E.2 A.1 A.2 V W.1 H F
  .exact VU _E 27 K L d N S T E.2 f V H M m F
  .obtain G|G|G|G:=G
   .obtain Q|Q:=lt_or_ge ((r-e)/2) 0
    .exact VU _E 1 Q B.2 M j
    .obtain A|A:=A
     .exact VU _E 9 K P L Q N S B.1 E.2 U A G H M F
     .obtain O|O:=lt_or_ge ((r-e)/2) 1
      .exact VU _E 4 O B.2 A.1 M
      .exact VU _E 10 K P L O N S B.1 E.2 A.1 A.2 V G H F
   .exact VU _E 11 L G H
   .obtain Q|Q:=lt_or_ge ((r-e)/2) 0
    .exact VU _E 1 Q B.2 M j
    .obtain A|A:=A
     .obtain C|C|C|C:=C
      .exact VU _E 12 K P L N S T E.2 U A C G M F
      .exact VU _E 13 K P L Q N S T B.1 E.2 U A C G F
      .exact VU _E 14 K P L S T E.2 U A C V G M F
      .exact VU _E 15 K P L Q N S T B.1 E.2 U A C G F
     .obtain O|O:=lt_or_ge ((r-e)/2) 1
      .exact VU _E 4 O B.2 A.1 M
      .exact VU _E 16 K P L O N S T B.1 E.2 A.1 A.2 V G F
   .obtain Q|Q:=lt_or_ge ((r-e)/2) 0
    .exact VU _E 1 Q B.2 M j
    .obtain C|C|C|C:=C
     .obtain A|A:=A
      .exact VU _E 17 K P L N T E.2 U A C G H M F
      .obtain b|b:=lt_or_ge ((r-e)/2) 1
       .exact VU _E 4 b B.2 C M
       .exact VU _E 18 K P L b N T B.1 E.2 A.1 A.2 V G H F
     .obtain A|A:=A
      .exact VU _E 19 K P L Q N T B.1 E.2 U A C G H F
      .exact VU _E 20 A.1 C
     .obtain A|A:=A
      .exact VU _E 21 K L d T E.2 U A C V G H M F
      .exact VU _E 22 A.2 C
     .obtain A|A:=A
      .exact VU _E 23 K P L Q N T B.1 E.2 U A C G H F
      .obtain b|b:=lt_or_ge ((r-e)/2) 1
       .exact VU _E 4 b B.2 A.1 M
       .exact VU _E 18 K P L b N T B.1 E.2 A.1 A.2 V G H F
private theorem Rf (C:AAj i v k r e w g a c x D h) (E:Aix i v k r e w g a c x D h)
 (A:h=8) (F:0<=NB) (S:8*k-4*w-34-31*i<=NB):0<=Dzw.value i v k r e g c x D+105*NB:=by
 obtain ⟨G,T,H,U,K,V,L,W,b,M,N,O,d⟩:=C
 obtain ⟨B,f,j,l,m,n,o,p,q,s,t,P,u,y,z,Ua⟩:=E
 have hg:0<g:=OD B A
 suffices ans:0<=(1)*k+(5002)*r+(-4999)*e+(-3073)*g+(4754)*i+(-9999)*v+(2049)*D+(4753)*e+(1538)*c+(415)*x+(105)*NB by
  simp only[VY.value,Dzw,if_pos hg]
  exact AmP fun _J=>VU [r,e,g,k,v,i,x,c,D,0,0,NB] 28 _J ans
 by_contra! hn
 have Q:1+(1)*k+(5002)*r+(-4999)*e+(-3073)*g+(4754)*i+(-9999)*v+(2049)*D+(4753)*e+(1538)*c+(415)*x+(105)*NB≤0:=OC hn
 exact VU [r,e,g,k,v,i,x,c,D,0,h,NB] 29 Q A F G N O B H P K L M
private theorem Rh (m:AAj i v k r e w g a c x D h) (n:Ah6 i v k r e w g a c x D h)
 (B:h=8) (C:0<=NB) (p:8*k-4*w-34-31*i<=NB):0<=Dzw.value i v k r e g c x D+105*NB:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,NB,(r -e)/2,a]
 obtain ⟨L,q,V,s,N,W,t,E,o,l,F,u,P⟩:=m
 obtain ⟨f,b,M,T,A,y,z,Ua,Ub,Uc,Ud,G,S,Q,H,Ue,Uf,O⟩:=n
 have hg:0<g:=OD f B
 suffices ans:0<=(1)*k+(5002)*r+(-4999)*e+(-3073)*g+(4754)*i+(-9999)*v+(2049)*D+(4753)*e+(1538)*c+(415)*x+(105)*NB by
  simp only[VY.value,Dzw,if_pos hg]
  exact AmP fun _J=>VU _E 28 _J ans
 by_contra! hn
 have K:1+(1)*k+(5002)*r+(-4999)*e+(-3073)*g+(4754)*i+(-9999)*v+(2049)*D+(4753)*e+(1538)*c+(415)*x+(105)*NB≤0:=OC hn
 obtain O|O|O|O:=O
 .obtain A|A|A:=A
  .obtain Q|Q:=Q
   .obtain U|U:=lt_or_ge ((r-e)/2) 0
    .exact VU _E 1 U P.2 N W
    .obtain H|H:=H
     .exact VU _E 30 K B U C L F P.1 T A G.1 S H W E
     .obtain j|j:=lt_or_ge ((r-e)/2) 1
      .exact VU _E 4 j P.2 H N
      .exact VU _E 31 K B j C L F P.1 b T A V G.1 Q E
   .exact _c1 _E 0 K B C L F T A V G.1 S Q N E
  .exact _c1 _E 1 B A O
  .exact _c1 _E 2 K B C L F b A G.1 S O N W E
 .obtain d|d:=lt_or_ge ((r-e)/2) 0
  .exact VU _E 1 d P.2 N W
  .obtain H|H:=H
   .obtain M|M:=M
    .obtain A|A|A:=A
     .exact VU _E 30 K B d C L F P.1 T A G.1 S H W E
     .exact _c1 _E 3 B M A
     .exact _c1 _E 4 K B C L F M A G.1 S H N W E
    .exact _c1 _E 5 K B d C L F P.1 M T G.1 H O W E
   .obtain U|U:=lt_or_ge ((r-e)/2) 1
    .exact VU _E 4 U P.2 H N
    .obtain M|M:=M
     .obtain A|A|A:=A
      .obtain Q|Q:=Q
       .exact VU _E 31 K B U C L F P.1 b T A V G.1 Q E
       .exact _c1 _E 0 K B C L F T A V G.1 S Q N E
      .exact _c1 _E 3 B M A
      .exact _c1 _E 6 K B C L F M A V G.1 S H N E
     .exact _c1 _E 7 K B U C L F P.1 b M T V G.1 O E
 .exact _c1 _E 8 K B C L F f b G.2 S O N E o l
 .exact _c1 _E 9 K B C F f b V G.1 S O N E l
private theorem Rt (q:AAj i v k r e w g a c x D h) (s:Ah9 i v k r e w g a c x D h)
 (B:h=8) (P:0<=NB) (j:8*k-4*w-34-31*i<=NB):0<=Dzw.value i v k r e g c x D+105*NB:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,NB,(r -e)/2,a]
 obtain ⟨T,n,K,u,U,y,z,C,L,f,F,M,N⟩:=q
 obtain ⟨W,l,O,Q,Ua,G,Ub,Uc,Ud,Ue,A,E,m,t,S⟩:=s
 have hg:0<g:=OD W B
 suffices ans:0<=(1)*k+(5002)*r+(-4999)*e+(-3073)*g+(4754)*i+(-9999)*v+(2049)*D+(4753)*e+(1538)*c+(415)*x+(105)*NB by
  simp only[VY.value,Dzw,if_pos hg]
  exact AmP fun _J=>VU _E 28 _J ans
 by_contra! hn
 have H:1+(1)*k+(5002)*r+(-4999)*e+(-3073)*g+(4754)*i+(-9999)*v+(2049)*D+(4753)*e+(1538)*c+(415)*x+(105)*NB≤0:=OC hn
 obtain G|G|G|G:=G
 .exact _c1 _E 10 H j B T F M Q G K E.1 m U C L
 .exact _c1 _E 11 H B P T F W G K E.1 m U C L f
 .obtain b|b:=lt_or_ge ((r-e)/2) 12
  .obtain d|d:=lt_or_ge e 1
   .obtain V|V:=lt_or_ge i 1
    .exact _c1 _E 12 B b d V n N.2 W G E.1 C L
    .obtain A|A|A|A:=A
     .exact _c1 _E 13 H B b d P F M N.2 Q G K A E.1 C L
     .exact _c1 _E 14 H B d V P F W l A E.1 m C L f
     .exact _c1 _E 15 H B d V P F M W K A E.1 C L f
     .obtain o|o:=lt_or_ge ((r-e)/2) 11
      .exact _c1 _E 16 B d o n N.2 W G K E.1 C L
      .obtain O|O:=O
       .exact _c1 _E 17 H B b d P F M N.2 O Q G K E.1 C L
       .exact _c1 _E 18 H B d V o P F M N.1 l O Q A C
   .obtain V|V:=lt_or_ge ((r-e)/2) 11
    .exact _c1 _E 19 B V n N.2 W G K E.1 U C L
    .obtain A|A|A|A:=A
     .exact _c1 _E 20 H B b P F M N.2 Q G K A E.1 U C L
     .exact _c1 _E 21 H V P T F N.1 l K A E.1 m C L f
     .exact _c1 _E 22 H j B T F M W K A E.1 U C L f
     .obtain S|S:=S
      .obtain O|O:=O
       .exact _c1 _E 23 H B b P F M N.2 O Q G K E.1 U C L
       .exact _c1 _E 24 H B d V P T F M N.1 O Q A S C
      .obtain p|p:=lt_or_ge i 1
       .exact _c1 _E 25 H B b p P F M N.2 W G E.1 S.1 U C f
       .exact _c1 _E 26 H B d V p P F M N.1 Q G K E.1 S.1 C
  .obtain A|A|A|A:=A
   .exact _c1 _E 27 H j B T F M Q G K A E.1 U C L
   .exact _c1 _E 28 H B b P T F N.1 l Q G K A E.1 C L
   .exact _c1 _E 22 H j B T F M W K A E.1 U C L f
   .obtain S|S:=S
    .exact _c1 _E 29 H B b P T F M N.1 l Q G E.1 S C L
    .obtain O|O:=O
     .exact _c1 _E 30 H j B T F M O Q G K E.1 S.1 U C
     .exact _c1 _E 31 H j B b T F M N.1 l O Q K A E.2 S.2
 .exact _c2 _E 0 H j B F M Q G K E.1 m t U L f
theorem OSh (height:h=8):Dzw.Afq 105 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts NB pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact Re base cur height pos floor
 .exact Rf base cur height pos floor
 .exact Rh base cur height pos floor
 .exact Rt base cur height pos floor
def Dzx:VY:=⟨1,891846,-891843,-525550,833787,-999999,350367,1,262776,70961⟩
private theorem Rv (n:AAj i v k r e w g a c x D h) (o:Ah5 i v k r e w g a c x D h)
 (K:h=8) (W:0<=NB) (N:8*k-4*w-34-31*i<=NB):0<=Dzx.value i v k r e g c x D+17740*NB:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,NB,(r -e)/2]
 obtain ⟨M,p,T,q,L,b,m,j,s,E,P,S,Q⟩:=n
 obtain ⟨C,U,d,A,t,u,B,F,V,G⟩:=o
 have hg:¬0<g:=OD C K
 suffices ans:0<=(1)*k+(891846)*r+(-891843)*e+(-525550)*g+(833787)*i+(-999999)*v+(350367)*D+(1)*0+(262776)*c+(70961)*x+(17740)*NB by
  simp only[VY.value,Dzx,if_neg hg]
  exact AmP fun _J=>_c2 _E 1 _J ans
 by_contra! hn
 have H:1+(1)*k+(891846)*r+(-891843)*e+(-525550)*g+(833787)*i+(-999999)*v+(350367)*D+(1)*0+(262776)*c+(70961)*x+(17740)*NB≤0:=OC hn
 obtain d|d:=d
 .obtain G|G|G:=G
  .obtain f|f:=lt_or_ge ((r-e)/2) 0
   .exact VU _E 1 f Q.2 L b
   .obtain V|V|V:=V
    .exact _c2 _E 2 H K W P C.2 d T V G L m j E
    .obtain A|A:=A
     .exact _c2 _E 3 H N K f M P Q.1 C.2 U A V G L E
     .exact _c2 _E 4 H N K M P C.2 A.1 A.2 T V G L E
    .obtain A|A:=A
     .exact _c2 _E 5 H f W M P Q.1 C.2 d A G b j E
     .obtain l|l:=lt_or_ge ((r-e)/2) 1
      .exact VU _E 4 l Q.2 A.1 L
      .exact _c2 _E 6 H l W M P Q.1 C.2 d T V.2 G j E
  .exact _c2 _E 7 H K W P S C.2 d T G L m j E
  .obtain F|F|F|F:=F
   .obtain O|O:=lt_or_ge ((r-e)/2) 0
    .exact VU _E 1 O Q.2 L b
    .obtain A|A:=A
     .exact _c2 _E 8 H N K O M P Q.1 C.2 U A F G L E
     .exact _c2 _E 9 H N K M P C.2 A.1 A.2 T F G L E
   .exact VU _E 11 K F G
   .obtain O|O:=lt_or_ge ((r-e)/2) 0
    .exact VU _E 1 O Q.2 L b
    .obtain A|A:=A
     .obtain B|B|B|B:=B
      .exact _c2 _E 10 H N K M P S C.2 U A B F L E
      .exact _c2 _E 11 H N K O M P S Q.1 C.2 U A B F E
      .exact _c2 _E 12 H N K P S C.2 U A B T F L E
      .exact _c2 _E 13 H N K O M P S Q.1 C.2 U A B F E
     .exact _c2 _E 14 H N K M P S C.2 A.1 A.2 T F L E
   .obtain O|O:=lt_or_ge ((r-e)/2) 0
    .exact VU _E 1 O Q.2 L b
    .obtain B|B|B|B:=B
     .obtain A|A:=A
      .exact _c2 _E 15 H N K M S C.2 U A B F G L E
      .exact _c2 _E 16 H N K M S C.2 A.1 A.2 T F G L E
     .obtain A|A:=A
      .exact _c2 _E 17 H N K O M S Q.1 C.2 U A B F G E
      .exact VU _E 20 A.1 B
     .obtain A|A:=A
      .exact _c2 _E 18 H K W S C.2 U A B T F G L E
      .exact VU _E 22 A.2 B
     .obtain A|A:=A
      .exact _c2 _E 19 H N K O M S Q.1 C.2 U A B F G E
      .exact _c2 _E 16 H N K M S C.2 A.1 A.2 T F G L E
 .obtain G|G|G:=G
  .obtain f|f:=lt_or_ge ((r-e)/2) 0
   .exact VU _E 1 f Q.2 L b
   .obtain V|V|V:=V
    .exact _c2 _E 20 H K W M P C.2 d T V G L j E
    .obtain A|A:=A
     .exact _c2 _E 3 H N K f M P Q.1 C.2 U A V G L E
     .exact _c2 _E 4 H N K M P C.2 A.1 A.2 T V G L E
    .obtain A|A:=A
     .exact _c2 _E 21 H f W M P Q.1 C.2 d A G b j E
     .obtain l|l:=lt_or_ge ((r-e)/2) 1
      .exact VU _E 4 l Q.2 A.1 L
      .exact _c2 _E 22 H l W M P Q.1 C.2 A.1 A.2 T V.1 G E
  .exact _c2 _E 23 H K W M P S C.2 d T G L j E
  .obtain F|F|F|F:=F
   .obtain O|O:=lt_or_ge ((r-e)/2) 0
    .exact VU _E 1 O Q.2 L b
    .obtain A|A:=A
     .exact _c2 _E 8 H N K O M P Q.1 C.2 U A F G L E
     .exact _c2 _E 9 H N K M P C.2 A.1 A.2 T F G L E
   .exact VU _E 11 K F G
   .obtain O|O:=lt_or_ge ((r-e)/2) 0
    .exact VU _E 1 O Q.2 L b
    .obtain A|A:=A
     .obtain B|B|B|B:=B
      .exact _c2 _E 10 H N K M P S C.2 U A B F L E
      .exact _c2 _E 11 H N K O M P S Q.1 C.2 U A B F E
      .exact _c2 _E 12 H N K P S C.2 U A B T F L E
      .exact _c2 _E 13 H N K O M P S Q.1 C.2 U A B F E
     .exact _c2 _E 14 H N K M P S C.2 A.1 A.2 T F L E
   .obtain O|O:=lt_or_ge ((r-e)/2) 0
    .exact VU _E 1 O Q.2 L b
    .obtain B|B|B|B:=B
     .obtain A|A:=A
      .exact _c2 _E 15 H N K M S C.2 U A B F G L E
      .exact _c2 _E 16 H N K M S C.2 A.1 A.2 T F G L E
     .obtain A|A:=A
      .exact _c2 _E 17 H N K O M S Q.1 C.2 U A B F G E
      .exact VU _E 20 A.1 B
     .obtain A|A:=A
      .exact _c2 _E 18 H K W S C.2 U A B T F G L E
      .exact VU _E 22 A.2 B
     .obtain A|A:=A
      .exact _c2 _E 19 H N K O M S Q.1 C.2 U A B F G E
      .exact _c2 _E 16 H N K M S C.2 A.1 A.2 T F G L E
private theorem S0 (C:AAj i v k r e w g a c x D h) (E:Aix i v k r e w g a c x D h)
 (A:h=8) (T:0<=NB) (F:8*k-4*w-34-31*i<=NB):0<=Dzx.value i v k r e g c x D+17740*NB:=by
 obtain ⟨G,U,H,V,K,W,L,M,b,N,O,P,d⟩:=C
 obtain ⟨B,f,j,l,m,n,o,p,q,s,t,Q,u,y,z,Ua⟩:=E
 have hg:0<g:=OD B A
 suffices ans:0<=(1)*k+(891846)*r+(-891843)*e+(-525550)*g+(833787)*i+(-999999)*v+(350367)*D+(1)*e+(262776)*c+(70961)*x+(17740)*NB by
  simp only[VY.value,Dzx,if_pos hg]
  exact AmP fun _J=>_c2 [r,e,g,k,v,i,x,c,D,0,0,NB] 24 _J ans
 by_contra! hn
 have S:1+(1)*k+(891846)*r+(-891843)*e+(-525550)*g+(833787)*i+(-999999)*v+(350367)*D+(1)*e+(262776)*c+(70961)*x+(17740)*NB≤0:=OC hn
 exact _c2 [r,e,g,k,v,i,x,c,D,w,h,NB] 25 S F A G O P B H Q K L M N
private theorem S3 (n:AAj i v k r e w g a c x D h) (o:Ah6 i v k r e w g a c x D h)
 (B:h=8) (M:0<=NB) (l:8*k-4*w-34-31*i<=NB):0<=Dzx.value i v k r e g c x D+17740*NB:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,NB,(r -e)/2,a]
 obtain ⟨O,q,U,s,E,W,t,F,p,m,G,u,Q⟩:=n
 obtain ⟨f,b,N,T,A,y,z,Ua,Ub,Uc,Ud,H,S,C,K,Ue,Uf,P⟩:=o
 have hg:0<g:=OD f B
 suffices ans:0<=(1)*k+(891846)*r+(-891843)*e+(-525550)*g+(833787)*i+(-999999)*v+(350367)*D+(1)*e+(262776)*c+(70961)*x+(17740)*NB by
  simp only[VY.value,Dzx,if_pos hg]
  exact AmP fun _J=>_c2 _E 24 _J ans
 by_contra! hn
 have L:1+(1)*k+(891846)*r+(-891843)*e+(-525550)*g+(833787)*i+(-999999)*v+(350367)*D+(1)*e+(262776)*c+(70961)*x+(17740)*NB≤0:=OC hn
 obtain P|P|P|P:=P
 .obtain A|A|A:=A
  .obtain C|C:=C
   .obtain V|V:=lt_or_ge ((r-e)/2) 0
    .exact VU _E 1 V Q.2 E W
    .obtain K|K:=K
     .exact _c2 _E 26 L B V M O G Q.1 T A H.1 S C K F
     .obtain j|j:=lt_or_ge ((r-e)/2) 1
      .exact VU _E 4 j Q.2 K E
      .exact _c2 _E 27 L B j M O G Q.1 b T A U H.1 C F
   .exact _c2 _E 28 L B M O G T A U H.1 S C E F
  .exact _c1 _E 1 B A P
  .exact _c2 _E 29 L B M O G A U H.1 S P E W F
 .obtain d|d:=lt_or_ge ((r-e)/2) 0
  .exact VU _E 1 d Q.2 E W
  .obtain K|K:=K
   .obtain N|N:=N
    .obtain A|A|A:=A
     .obtain C|C:=C
      .exact _c2 _E 26 L B d M O G Q.1 T A H.1 S C K F
      .exact _c2 _E 30 L B M G T A U H.1 S C K E F
     .exact _c1 _E 3 B N A
     .exact _c2 _E 31 L B M O G N A H.1 S K E W F
    .exact _c3 _E 0 L B d M O G Q.1 N T H.1 K P W F
   .obtain V|V:=lt_or_ge ((r-e)/2) 1
    .exact VU _E 4 V Q.2 K E
    .obtain N|N:=N
     .obtain A|A|A:=A
      .obtain C|C:=C
       .exact _c3 _E 1 L B V M O G Q.1 b T A H.1 C E F
       .exact _c2 _E 28 L B M O G T A U H.1 S C E F
      .exact _c1 _E 3 B N A
      .exact _c3 _E 2 L l B O G N A U H.1 S K E F
     .exact _c3 _E 3 L B V M O G Q.1 b N T H.1 P E F
 .exact _c3 _E 4 L l B M G f U H.2 S P E F p m
 .exact _c3 _E 5 L B M G f b U H.1 S P E F m
private theorem S5 (j:AAj i v k r e w g a c x D h) (l:Ah9 i v k r e w g a c x D h)
 (B:h=8) (L:0<=NB) (m:8*k-4*w-34-31*i<=NB):0<=Dzx.value i v k r e g c x D+17740*NB:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,NB,(r -e)/2,a]
 obtain ⟨M,n,U,o,E,p,q,F,N,V,G,O,S⟩:=j
 obtain ⟨T,s,P,Q,t,A,u,y,z,Ua,Ub,C,W,b,H⟩:=l
 have hg:0<g:=OD T B
 suffices ans:0<=(1)*k+(891846)*r+(-891843)*e+(-525550)*g+(833787)*i+(-999999)*v+(350367)*D+(1)*e+(262776)*c+(70961)*x+(17740)*NB by
  simp only[VY.value,Dzx,if_pos hg]
  exact AmP fun _J=>_c2 _E 24 _J ans
 by_contra! hn
 have K:1+(1)*k+(891846)*r+(-891843)*e+(-525550)*g+(833787)*i+(-999999)*v+(350367)*D+(1)*e+(262776)*c+(70961)*x+(17740)*NB≤0:=OC hn
 obtain A|A|A|A:=A
 .exact _c3 _E 6 K B L M G O Q A C.1 W b E F N
 .exact _c3 _E 7 K B L M G T A C.1 W b E F N V
 .obtain d|d:=lt_or_ge ((r-e)/2) 11
  .exact _c1 _E 19 B d n S.2 T A U C.1 E F N
  .obtain H|H:=H
   .obtain P|P:=P
    .exact _c3 _E 8 K B L M G O P Q A C.1 H E F N
    .exact _c3 _E 9 K B d L M G O S.1 P Q A C.1 H F N
   .obtain f|f:=lt_or_ge ((r-e)/2) 12
    .exact _c3 _E 10 K B f L M G O S.2 T A C.1 H.1 E F V
    .exact _c3 _E 11 K B f L M G O S.1 Q A U C.1 H.1 E F
 .exact _c3 _E 12 K m B G O Q A U C.1 W b E N V
theorem OSi (height:h=8):Dzx.Afq 17740 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts NB pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact Rv base cur height pos floor
 .exact S0 base cur height pos floor
 .exact S3 base cur height pos floor
 .exact S5 base cur height pos floor
def Dzv:VY:=⟨727,4642,-5362,-3264,6856,-6488,2177,10001,1633,364⟩
private theorem Qn (l:AAj i v k r e w g a c x D h) (m:Ah5 i v k r e w g a c x D h)
 (N:h=16) (n:0<=NB) (o:8*k-4*w-34-31*i<=NB):0<=Dzv.value i v k r e g c x D+0*NB:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,NB,(r -e)/2]
 obtain ⟨K,p,S,q,L,f,j,V,s,E,P,Q,M⟩:=l
 obtain ⟨C,U,W,A,t,u,B,O,T,G⟩:=m
 have hg:¬0<g:=OD C N
 suffices ans:0<=(727)*k+(4642)*r+(-5362)*e+(-3264)*g+(6856)*i+(-6488)*v+(2177)*D+(10001)*0+(1633)*c+(364)*x by
  simp only[VY.value,Dzv,if_neg hg]
  exact AmP fun _J=>_c3 _E 13 _J ans
 by_contra! hn
 have F:1+(727)*k+(4642)*r+(-5362)*e+(-3264)*g+(6856)*i+(-6488)*v+(2177)*D+(10001)*0+(1633)*c+(364)*x<=0:=OC hn
 obtain G|G|G:=G
 .obtain d|d:=lt_or_ge ((r-e)/2) 0
  .exact VU _E 1 d M.2 L f
  .obtain T|T|T:=T
   .obtain W|W:=W
    .exact _c3 _E 14 F N P C.2 W S T G L j V E
    .exact _c3 _E 15 F N K P C.2 W S T G L V E
   .exact _c3 _E 16 F N d K P M.1 C.2 U S T G L E
   .obtain B|B|B|B:=B
    .obtain A|A:=A
     .exact _c3 _E 17 F K P C.2 A B T.1 G L V E
     .obtain H|H:=lt_or_ge ((r-e)/2) 1
      .exact VU _E 4 H M.2 B L
      .exact _c3 _E 18 F H K P M.1 C.2 A.1 A.2 S T.1 G E
    .obtain A|A:=A
     .exact _c3 _E 19 F d K P M.1 C.2 A B T.1 G V E
     .exact VU _E 20 A.1 B
    .exact _c3 _E 20 F P C.2 U B S T.2 G L V E
    .obtain A|A:=A
     .exact _c3 _E 21 F d K P M.1 C.2 A B T.1 G V E
     .obtain H|H:=lt_or_ge ((r-e)/2) 1
      .exact VU _E 4 H M.2 A.1 L
      .exact _c3 _E 22 F H K P M.1 C.2 B S T.1 G V E
 .obtain W|W:=W
  .exact _c3 _E 23 F N P Q C.2 W S G L j V E
  .exact _c3 _E 24 F N K P Q C.2 W S G L V E
 .obtain O|O|O|O:=O
  .obtain A|A:=A
   .exact _c3 _E 25 F N K P C.2 U A O G L f E
   .exact _c3 _E 26 F N K P C.2 A.1 A.2 S O G L E
  .exact _c3 _E 27 N O G
  .obtain b|b:=lt_or_ge ((r-e)/2) 0
   .exact VU _E 1 b M.2 L f
   .obtain B|B|B|B:=B
    .obtain A|A:=A
     .exact _c3 _E 28 F N K P Q C.2 U A B O L E
     .obtain H|H:=lt_or_ge ((r-e)/2) 1
      .exact VU _E 4 H M.2 B L
      .exact _c3 _E 29 F N H K P Q M.1 C.2 A.1 A.2 S O E
    .obtain A|A:=A
     .exact _c3 _E 30 F N b K P Q M.1 C.2 U A B O E
     .exact VU _E 20 A.1 B
    .obtain A|A:=A
     .exact _c3 _E 31 F N K P Q C.2 U A B O L E
     .exact VU _E 22 A.2 B
    .obtain A|A:=A
     .exact _c4 _E 0 F N b K P Q M.1 C.2 U A B O E
     .obtain H|H:=lt_or_ge ((r-e)/2) 1
      .exact VU _E 4 H M.2 A.1 L
      .exact _c3 _E 29 F N H K P Q M.1 C.2 A.1 A.2 S O E
  .obtain b|b:=lt_or_ge ((r-e)/2) 0
   .exact VU _E 1 b M.2 L f
   .obtain B|B|B|B:=B
    .obtain A|A:=A
     .exact _c4 _E 1 F N K Q C.2 U A B O G L E
     .obtain H|H:=lt_or_ge ((r-e)/2) 1
      .exact VU _E 4 H M.2 B L
      .exact _c4 _E 2 F N H K Q M.1 C.2 A.1 A.2 S O G E
    .obtain A|A:=A
     .exact _c4 _E 3 F N b K Q M.1 C.2 U A B O G E
     .exact VU _E 20 A.1 B
    .obtain A|A:=A
     .exact _c4 _E 4 F N K Q C.2 U A B O G L E
     .exact VU _E 22 A.2 B
    .obtain A|A:=A
     .exact _c4 _E 5 F N b K Q M.1 C.2 U A B O G E
     .obtain H|H:=lt_or_ge ((r-e)/2) 1
      .exact VU _E 4 H M.2 A.1 L
      .exact _c4 _E 2 F N H K Q M.1 C.2 A.1 A.2 S O G E
private theorem Qv (C:AAj i v k r e w g a c x D h) (E:Aix i v k r e w g a c x D h)
 (A:h=16) (Q:0<=NB) (S:8*k-4*w-34-31*i<=NB):0<=Dzv.value i v k r e g c x D+0*NB:=by
 obtain ⟨F,T,G,U,V,W,H,b,d,K,L,M,f⟩:=C
 obtain ⟨B,N,j,l,m,n,o,p,q,s,t,O,u,y,z,Ua⟩:=E
 have hg:0<g:=OD B A
 suffices ans:0<=(727)*k+(4642)*r+(-5362)*e+(-3264)*g+(6856)*i+(-6488)*v+(2177)*D+(10001)*e+(1633)*c+(364)*x by
  simp only[VY.value,Dzv,if_pos hg]
  exact AmP fun _J=>_c4 [r,e,g,k,v,i,x,c,D,0,0,NB] 6 _J ans
 by_contra! hn
 have P:1+(727)*k+(4642)*r+(-5362)*e+(-3264)*g+(6856)*i+(-6488)*v+(2177)*D+(10001)*e+(1633)*c+(364)*x<=0:=OC hn
 exact _c4 [r,e,g,k,v,i,x,c,D,0,h] 7 P A F L M B N G O H K
private theorem RK (V:AAj i v k r e w g a c x D h) (W:Ah6 i v k r e w g a c x D h)
 (C:h=16) (j:0<=NB) (l:8*k-4*w-34-31*i<=NB):0<=Dzv.value i v k r e g c x D+0*NB:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,NB,0,a]
 obtain ⟨F,m,Q,b,d,S,n,G,f,U,H,o,p⟩:=V
 obtain ⟨T,K,O,P,A,q,s,t,u,y,z,L,N,Ua,B,Ub,Uc,E⟩:=W
 have hg:0<g:=OD T C
 suffices ans:0<=(727)*k+(4642)*r+(-5362)*e+(-3264)*g+(6856)*i+(-6488)*v+(2177)*D+(10001)*e+(1633)*c+(364)*x by
  simp only[VY.value,Dzv,if_pos hg]
  exact AmP fun _J=>_c4 _E 6 _J ans
 by_contra! hn
 have M:1+(727)*k+(4642)*r+(-5362)*e+(-3264)*g+(6856)*i+(-6488)*v+(2177)*D+(10001)*e+(1633)*c+(364)*x<=0:=OC hn
 obtain E|E|E|E:=E
 .obtain A|A|A:=A
  .obtain B|B:=B
   .exact _c4 _E 8 M C F H K P A L.1 N B S G
   .exact _c4 _E 9 M C F H K P A Q L.1 N B G
  .exact _c4 _E 10 C A E
  .exact _c4 _E 11 M C F H K A Q L.1 N E S G
 .obtain O|O:=O
  .obtain A|A|A:=A
   .obtain B|B:=B
    .exact _c4 _E 8 M C F H K P A L.1 N B S G
    .exact _c4 _E 9 M C F H K P A Q L.1 N B G
   .exact _c4 _E 12 C O A
   .exact _c4 _E 13 M C F H K O A Q L.1 N S G
  .obtain B|B:=B
   .exact _c4 _E 14 M C F H K O P L.1 B E S G
   .exact _c4 _E 15 M C F H K O P Q L.1 B E G
 .exact _c4 _E 16 M C F H T K L.2 N b E G f U
 .exact _c4 _E 17 M C F H T K L.1 N E d G U
private theorem Rd (m:AAj i v k r e w g a c x D h) (n:Ah9 i v k r e w g a c x D h)
 (B:h=16) (q:0<=NB) (s:8*k-4*w-34-31*i<=NB):0<=Dzv.value i v k r e g c x D+0*NB:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,NB,(r -e)/2,a]
 obtain ⟨H,d,o,P,p,t,u,E,L,Q,F,M,O⟩:=m
 obtain ⟨T,V,N,S,y,C,z,Ua,Ub,Uc,A,K,f,j,b⟩:=n
 have hg:0<g:=OD T B
 suffices ans:0<=(727)*k+(4642)*r+(-5362)*e+(-3264)*g+(6856)*i+(-6488)*v+(2177)*D+(10001)*e+(1633)*c+(364)*x by
  simp only[VY.value,Dzv,if_pos hg]
  exact AmP fun _J=>_c4 _E 6 _J ans
 by_contra! hn
 have G:1+(727)*k+(4642)*r+(-5362)*e+(-3264)*g+(6856)*i+(-6488)*v+(2177)*D+(10001)*e+(1633)*c+(364)*x<=0:=OC hn
 obtain C|C|C|C:=C
 .exact _c4 _E 18 G B H F M S C K.1 f j P E L
 .exact _c4 _E 19 G B H F T C K.1 f j P E L Q
 .obtain l|l:=lt_or_ge ((r-e)/2) 22
  .exact _c4 _E 20 G B l d F M O.2 T C K.1 p E L Q
  .obtain U|U:=lt_or_ge ((r-e)/2) 23
   .obtain W|W:=lt_or_ge e 1
    .exact _c4 _E 21 B U W d O.2 T C o K.1 E L
    .obtain A|A|A|A:=A
     .exact _c4 _E 22 G B U H d F M O.2 S C A K.1 E L
     .exact _c4 _E 23 G l W H F O.1 A K.1 f j E L Q
     .exact _c4 _E 24 G B W H F M T V A K.1 E L Q
     .obtain b|b:=b
      .obtain N|N:=N
       .exact _c4 _E 25 G B U H d F M O.2 N S C K.1 E L
       .exact _c4 _E 26 G B l W H F M O.1 N S A b E
      .exact _c4 _E 27 G B U W H F M O.2 T C K.1 b.1 E Q
   .obtain A|A|A|A:=A
    .exact _c4 _E 28 G B H F M V S C A K.1 P E L
    .exact _c4 _E 29 G B U H F O.1 V C A K.1 P E L Q
    .exact _c4 _E 30 G B H F M T V A K.1 P E L Q
    .obtain N|N:=N
     .exact _c4 _E 31 G B H F M V N S C K.1 P E L
     .exact _c5 _E 0 G B U H F M O.1 V N S A P E
 .exact _c5 _E 1 G B H F M S C K.1 f j P L Q
theorem OSg (height:h=16):Dzv.Afq 0 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts NB pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact Qn base cur height pos floor
 .exact Qv base cur height pos floor
 .exact RK base cur height pos floor
 .exact Rd base cur height pos floor
def D0u:VY:=⟨1,5002,-4999,-3079,4517,-6088,2054,10001,1541,377⟩
private theorem UE (n:AAj i v k r e w g a c x D h) (o:Ah5 i v k r e w g a c x D h)
 (K:h=16) (l:0<=NB) (M:8*k-4*w-34-31*i<=NB):0<=D0u.value i v k r e g c x D+94*NB:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,NB,(r -e)/2]
 obtain ⟨N,p,U,q,L,b,m,f,s,F,O,P,Q⟩:=n
 obtain ⟨E,S,W,A,t,u,B,C,V,G⟩:=o
 have hg:¬0<g:=OD E K
 suffices ans:0<=(1)*k+(5002)*r+(-4999)*e+(-3079)*g+(4517)*i+(-6088)*v+(2054)*D+(10001)*0+(1541)*c+(377)*x+(94)*NB by
  simp only[VY.value,D0u,if_neg hg]
  exact AmP fun _J=>_c5 _E 2 _J ans
 by_contra! hn
 have H:1+(1)*k+(5002)*r+(-4999)*e+(-3079)*g+(4517)*i+(-6088)*v+(2054)*D+(10001)*0+(1541)*c+(377)*x+(94)*NB≤0:=OC hn
 obtain W|W:=W
 .obtain G|G|G:=G
  .obtain d|d:=lt_or_ge ((r-e)/2) 0
   .exact VU _E 1 d Q.2 L b
   .obtain V|V|V:=V
    .exact _c5 _E 3 H K l O E.2 W U V G L m f F
    .exact _c5 _E 4 H M K d N O Q.1 E.2 S U V G L F
    .obtain A|A:=A
     .exact _c5 _E 5 H d l N O Q.1 E.2 S W A G f F
     .obtain j|j:=lt_or_ge ((r-e)/2) 1
      .exact VU _E 4 j Q.2 A.1 L
      .exact _c5 _E 6 H j l N O Q.1 E.2 W U V.2 G f F
  .exact _c5 _E 7 H K l O P E.2 W U G L m f F
  .obtain C|C|C|C:=C
   .obtain A|A:=A
    .exact _c5 _E 8 H M K N O E.2 S A C G L b F
    .exact _c5 _E 9 H M K N O E.2 A.1 A.2 U C G L F
   .exact _c3 _E 27 K C G
   .obtain T|T:=lt_or_ge ((r-e)/2) 0
    .exact VU _E 1 T Q.2 L b
    .obtain A|A:=A
     .obtain B|B|B|B:=B
      .exact _c5 _E 10 H M K N O P E.2 S A B C L F
      .exact _c5 _E 11 H M K T N O P Q.1 E.2 S A B C F
      .exact _c5 _E 12 H M K O P E.2 S A B U C L F
      .exact _c5 _E 13 H M K T N O P Q.1 E.2 S A B C F
     .exact _c5 _E 14 H M K N O P E.2 A.1 A.2 U C L F
   .obtain T|T:=lt_or_ge ((r-e)/2) 0
    .exact VU _E 1 T Q.2 L b
    .obtain A|A:=A
     .obtain B|B|B|B:=B
      .exact _c5 _E 15 H M K N P E.2 S A B C G L F
      .exact _c5 _E 16 H M K T N P Q.1 E.2 S A B C G F
      .exact _c5 _E 17 H M K P E.2 S A B U C G L F
      .exact _c5 _E 18 H M K T N P Q.1 E.2 S A B C G F
     .exact _c5 _E 19 H M K N P E.2 A.1 A.2 U C G L F
 .obtain G|G|G:=G
  .obtain d|d:=lt_or_ge ((r-e)/2) 0
   .exact VU _E 1 d Q.2 L b
   .obtain V|V|V:=V
    .exact _c5 _E 20 H M K N O E.2 W U V G L f F
    .exact _c5 _E 4 H M K d N O Q.1 E.2 S U V G L F
    .obtain A|A:=A
     .exact _c5 _E 21 H d l N O Q.1 E.2 W A G b f F
     .obtain j|j:=lt_or_ge ((r-e)/2) 1
      .exact VU _E 4 j Q.2 A.1 L
      .exact _c5 _E 22 H j l N O Q.1 E.2 A.1 A.2 U V.1 G F
  .exact _c5 _E 23 H M K N O P E.2 W U G L f F
  .obtain C|C|C|C:=C
   .obtain A|A:=A
    .exact _c5 _E 8 H M K N O E.2 S A C G L b F
    .exact _c5 _E 9 H M K N O E.2 A.1 A.2 U C G L F
   .exact _c3 _E 27 K C G
   .obtain T|T:=lt_or_ge ((r-e)/2) 0
    .exact VU _E 1 T Q.2 L b
    .obtain A|A:=A
     .obtain B|B|B|B:=B
      .exact _c5 _E 10 H M K N O P E.2 S A B C L F
      .exact _c5 _E 11 H M K T N O P Q.1 E.2 S A B C F
      .exact _c5 _E 12 H M K O P E.2 S A B U C L F
      .exact _c5 _E 13 H M K T N O P Q.1 E.2 S A B C F
     .exact _c5 _E 14 H M K N O P E.2 A.1 A.2 U C L F
   .obtain T|T:=lt_or_ge ((r-e)/2) 0
    .exact VU _E 1 T Q.2 L b
    .obtain A|A:=A
     .obtain B|B|B|B:=B
      .exact _c5 _E 15 H M K N P E.2 S A B C G L F
      .exact _c5 _E 16 H M K T N P Q.1 E.2 S A B C G F
      .exact _c5 _E 17 H M K P E.2 S A B U C G L F
      .exact _c5 _E 18 H M K T N P Q.1 E.2 S A B C G F
     .exact _c5 _E 19 H M K N P E.2 A.1 A.2 U C G L F
private theorem UN (C:AAj i v k r e w g a c x D h) (E:Aix i v k r e w g a c x D h)
 (A:h=16) (F:0<=NB) (G:8*k-4*w-34-31*i<=NB):0<=D0u.value i v k r e g c x D+94*NB:=by
 obtain ⟨H,T,U,V,W,b,K,L,d,M,N,O,f⟩:=C
 obtain ⟨B,P,j,l,m,n,o,p,q,s,t,Q,u,y,z,Ua⟩:=E
 have hg:0<g:=OD B A
 suffices ans:0<=(1)*k+(5002)*r+(-4999)*e+(-3079)*g+(4517)*i+(-6088)*v+(2054)*D+(10001)*e+(1541)*c+(377)*x+(94)*NB by
  simp only[VY.value,D0u,if_pos hg]
  exact AmP fun _J=>_c5 [r,e,g,k,v,i,x,c,D,0,0,NB] 24 _J ans
 by_contra! hn
 have S:1+(1)*k+(5002)*r+(-4999)*e+(-3079)*g+(4517)*i+(-6088)*v+(2054)*D+(10001)*e+(1541)*c+(377)*x+(94)*NB≤0:=OC hn
 exact _c5 [r,e,g,k,v,i,x,c,D,w,h,NB] 25 S G A F H N O B P Q K L M
private theorem UR (d:AAj i v k r e w g a c x D h) (f:Ah6 i v k r e w g a c x D h)
 (C:h=16) (F:0<=NB) (V:8*k-4*w-34-31*i<=NB):0<=D0u.value i v k r e g c x D+94*NB:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,NB,0,a]
 obtain ⟨N,m,T,j,W,S,n,G,l,b,H,o,p⟩:=d
 obtain ⟨U,K,P,Q,A,q,s,t,u,y,z,L,O,Ua,B,Ub,Uc,E⟩:=f
 have hg:0<g:=OD U C
 suffices ans:0<=(1)*k+(5002)*r+(-4999)*e+(-3079)*g+(4517)*i+(-6088)*v+(2054)*D+(10001)*e+(1541)*c+(377)*x+(94)*NB by
  simp only[VY.value,D0u,if_pos hg]
  exact AmP fun _J=>_c5 _E 24 _J ans
 by_contra! hn
 have M:1+(1)*k+(5002)*r+(-4999)*e+(-3079)*g+(4517)*i+(-6088)*v+(2054)*D+(10001)*e+(1541)*c+(377)*x+(94)*NB≤0:=OC hn
 obtain E|E|E|E:=E
 .obtain A|A|A:=A
  .obtain B|B:=B
   .exact _c5 _E 26 M C F N H K Q A L.1 O B S G
   .exact _c5 _E 27 M C F N H K Q A L.1 O B W G
  .exact _c4 _E 10 C A E
  .exact _c5 _E 28 M V C F H K A T L.1 O E S G
 .obtain P|P:=P
  .obtain A|A|A:=A
   .obtain B|B:=B
    .exact _c5 _E 26 M C F N H K Q A L.1 O B S G
    .exact _c5 _E 29 M C F N H K Q A T L.1 O B G
   .exact _c4 _E 12 C P A
   .exact _c5 _E 30 M V C F H K P A T L.1 O S G
  .obtain B|B:=B
   .exact _c5 _E 31 M C F N H K P Q L.1 B E S G
   .exact _c6 _E 0 M C F N H K P Q L.1 B E W G
 .exact _c6 _E 1 M C F N H U K L.2 O j E G l b
 .exact _c6 _E 2 M C F N H U K T L.1 O E G b
private theorem Uv (o:AAj i v k r e w g a c x D h) (p:Ah9 i v k r e w g a c x D h)
 (B:h=16) (K:0<=NB) (q:8*k-4*w-34-31*i<=NB):0<=D0u.value i v k r e g c x D+94*NB:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,NB,(r -e)/2,a]
 obtain ⟨N,m,b,Q,s,t,u,E,L,U,F,M,P⟩:=o
 obtain ⟨V,d,O,S,y,C,z,Ua,Ub,Uc,A,G,j,n,f⟩:=p
 have hg:0<g:=OD V B
 suffices ans:0<=(1)*k+(5002)*r+(-4999)*e+(-3079)*g+(4517)*i+(-6088)*v+(2054)*D+(10001)*e+(1541)*c+(377)*x+(94)*NB by
  simp only[VY.value,D0u,if_pos hg]
  exact AmP fun _J=>_c5 _E 24 _J ans
 by_contra! hn
 have H:1+(1)*k+(5002)*r+(-4999)*e+(-3079)*g+(4517)*i+(-6088)*v+(2054)*D+(10001)*e+(1541)*c+(377)*x+(94)*NB≤0:=OC hn
 obtain C|C|C|C:=C
 .exact _c6 _E 3 H B K N F M S C G.1 j n Q E L
 .exact _c6 _E 4 H B K N F V C G.1 j n Q E L U
 .obtain W|W:=lt_or_ge ((r-e)/2) 23
  .obtain T|T:=lt_or_ge e 1
   .exact _c4 _E 21 B W T m P.2 V C b G.1 E L
   .obtain l|l:=lt_or_ge ((r-e)/2) 22
    .exact _c6 _E 5 B l m P.2 V C b G.1 s E L
    .obtain A|A|A|A:=A
     .exact _c6 _E 6 H B W T K F M P.2 S C b A G.1 E L
     .exact _c6 _E 7 H T l K N F P.1 A G.1 j n E L U
     .exact _c6 _E 8 H B T K N F M V d A G.1 E L U
     .obtain f|f:=f
      .obtain O|O:=O
       .exact _c6 _E 9 H B W T K F M P.2 O S C b G.1 E L
       .exact _c6 _E 10 H B T l K N F M P.1 O S A f E
      .exact _c6 _E 11 H B W T K F M P.2 V C b G.1 f.1 E U
  .obtain A|A|A|A:=A
   .exact _c6 _E 12 H B K N F M d S C A G.1 Q E L
   .exact _c6 _E 13 H B W K N F P.1 d C A G.1 Q E L U
   .exact _c6 _E 14 H B K N F M V d A G.1 Q E L U
   .obtain O|O:=O
    .exact _c6 _E 15 H B K N F M d O S C G.1 Q E L
    .exact _c6 _E 16 H B W K N F M P.1 d O S A Q E
 .exact _c6 _E 17 H q B m F M S C b G.1 j Q L U
theorem OUx (height:h=16):D0u.Afq 94 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts NB pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact UE base cur height pos floor
 .exact UN base cur height pos floor
 .exact UR base cur height pos floor
 .exact Uv base cur height pos floor
def D0v:VY:=⟨1,5002,-4999,-3079,4509,-6095,2054,10001,1541,377⟩
private theorem V1 (n:AAj i v k r e w g a c x D h) (o:Ah5 i v k r e w g a c x D h)
 (K:h=16) (l:0<=NB) (M:8*k-4*w-34-31*i<=NB):0<=D0v.value i v k r e g c x D+94*NB:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,NB,(r -e)/2]
 obtain ⟨N,p,U,q,L,b,m,f,s,F,O,P,Q⟩:=n
 obtain ⟨E,S,W,A,t,u,B,C,V,G⟩:=o
 have hg:¬0<g:=OD E K
 suffices ans:0<=(1)*k+(5002)*r+(-4999)*e+(-3079)*g+(4509)*i+(-6095)*v+(2054)*D+(10001)*0+(1541)*c+(377)*x+(94)*NB by
  simp only[VY.value,D0v,if_neg hg]
  exact AmP fun _J=>_c6 _E 18 _J ans
 by_contra! hn
 have H:1+(1)*k+(5002)*r+(-4999)*e+(-3079)*g+(4509)*i+(-6095)*v+(2054)*D+(10001)*0+(1541)*c+(377)*x+(94)*NB≤0:=OC hn
 obtain W|W:=W
 .obtain G|G|G:=G
  .obtain d|d:=lt_or_ge ((r-e)/2) 0
   .exact VU _E 1 d Q.2 L b
   .obtain V|V|V:=V
    .exact _c6 _E 19 H K l O E.2 W U V G L m f F
    .exact _c6 _E 20 H M K d N O Q.1 E.2 S U V G L F
    .obtain A|A:=A
     .exact _c6 _E 21 H d l N O Q.1 E.2 S W A G f F
     .obtain j|j:=lt_or_ge ((r-e)/2) 1
      .exact VU _E 4 j Q.2 A.1 L
      .exact _c6 _E 22 H j l N O Q.1 E.2 W U V.2 G f F
  .exact _c6 _E 23 H K l O P E.2 W U G L m f F
  .obtain C|C|C|C:=C
   .obtain A|A:=A
    .exact _c6 _E 24 H M K N O E.2 S A C G L b F
    .exact _c6 _E 25 H M K N O E.2 A.1 A.2 U C G L F
   .exact _c3 _E 27 K C G
   .obtain T|T:=lt_or_ge ((r-e)/2) 0
    .exact VU _E 1 T Q.2 L b
    .obtain A|A:=A
     .obtain B|B|B|B:=B
      .exact _c6 _E 26 H M K N O P E.2 S A B C L F
      .exact _c6 _E 27 H M K T N O P Q.1 E.2 S A B C F
      .exact _c6 _E 28 H M K O P E.2 S A B U C L F
      .exact _c6 _E 29 H M K T N O P Q.1 E.2 S A B C F
     .exact _c6 _E 30 H M K N O P E.2 A.1 A.2 U C L F
   .obtain T|T:=lt_or_ge ((r-e)/2) 0
    .exact VU _E 1 T Q.2 L b
    .obtain A|A:=A
     .obtain B|B|B|B:=B
      .exact _c6 _E 31 H M K N P E.2 S A B C G L F
      .exact _c7 _E 0 H M K T N P Q.1 E.2 S A B C G F
      .exact _c7 _E 1 H M K P E.2 S A B U C G L F
      .exact _c7 _E 2 H M K T N P Q.1 E.2 S A B C G F
     .exact _c7 _E 3 H M K N P E.2 A.1 A.2 U C G L F
 .obtain G|G|G:=G
  .obtain d|d:=lt_or_ge ((r-e)/2) 0
   .exact VU _E 1 d Q.2 L b
   .obtain V|V|V:=V
    .exact _c7 _E 4 H M K N O E.2 W U V G L f F
    .exact _c6 _E 20 H M K d N O Q.1 E.2 S U V G L F
    .obtain A|A:=A
     .exact _c7 _E 5 H d l N O Q.1 E.2 W A G b f F
     .obtain j|j:=lt_or_ge ((r-e)/2) 1
      .exact VU _E 4 j Q.2 A.1 L
      .exact _c7 _E 6 H j l N O Q.1 E.2 A.1 A.2 U V.1 G F
  .exact _c7 _E 7 H M K N O P E.2 W U G L f F
  .obtain C|C|C|C:=C
   .obtain A|A:=A
    .exact _c6 _E 24 H M K N O E.2 S A C G L b F
    .exact _c6 _E 25 H M K N O E.2 A.1 A.2 U C G L F
   .exact _c3 _E 27 K C G
   .obtain T|T:=lt_or_ge ((r-e)/2) 0
    .exact VU _E 1 T Q.2 L b
    .obtain A|A:=A
     .obtain B|B|B|B:=B
      .exact _c6 _E 26 H M K N O P E.2 S A B C L F
      .exact _c6 _E 27 H M K T N O P Q.1 E.2 S A B C F
      .exact _c6 _E 28 H M K O P E.2 S A B U C L F
      .exact _c6 _E 29 H M K T N O P Q.1 E.2 S A B C F
     .exact _c6 _E 30 H M K N O P E.2 A.1 A.2 U C L F
   .obtain T|T:=lt_or_ge ((r-e)/2) 0
    .exact VU _E 1 T Q.2 L b
    .obtain A|A:=A
     .obtain B|B|B|B:=B
      .exact _c6 _E 31 H M K N P E.2 S A B C G L F
      .exact _c7 _E 0 H M K T N P Q.1 E.2 S A B C G F
      .exact _c7 _E 1 H M K P E.2 S A B U C G L F
      .exact _c7 _E 2 H M K T N P Q.1 E.2 S A B C G F
     .exact _c7 _E 3 H M K N P E.2 A.1 A.2 U C G L F
private theorem V2 (C:AAj i v k r e w g a c x D h) (E:Aix i v k r e w g a c x D h)
 (A:h=16) (F:0<=NB) (G:8*k-4*w-34-31*i<=NB):0<=D0v.value i v k r e g c x D+94*NB:=by
 obtain ⟨H,T,U,V,W,b,K,L,d,M,N,O,f⟩:=C
 obtain ⟨B,P,j,l,m,n,o,p,q,s,t,Q,u,y,z,Ua⟩:=E
 have hg:0<g:=OD B A
 suffices ans:0<=(1)*k+(5002)*r+(-4999)*e+(-3079)*g+(4509)*i+(-6095)*v+(2054)*D+(10001)*e+(1541)*c+(377)*x+(94)*NB by
  simp only[VY.value,D0v,if_pos hg]
  exact AmP fun _J=>_c7 [r,e,g,k,v,i,x,c,D,0,0,NB] 8 _J ans
 by_contra! hn
 have S:1+(1)*k+(5002)*r+(-4999)*e+(-3079)*g+(4509)*i+(-6095)*v+(2054)*D+(10001)*e+(1541)*c+(377)*x+(94)*NB≤0:=OC hn
 exact _c7 [r,e,g,k,v,i,x,c,D,w,h,NB] 9 S G A F H N O B P Q K L M
private theorem V3 (d:AAj i v k r e w g a c x D h) (f:Ah6 i v k r e w g a c x D h)
 (C:h=16) (F:0<=NB) (V:8*k-4*w-34-31*i<=NB):0<=D0v.value i v k r e g c x D+94*NB:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,NB,0,a]
 obtain ⟨N,m,T,j,W,S,n,G,l,b,H,o,p⟩:=d
 obtain ⟨U,K,P,Q,A,q,s,t,u,y,z,L,O,Ua,B,Ub,Uc,E⟩:=f
 have hg:0<g:=OD U C
 suffices ans:0<=(1)*k+(5002)*r+(-4999)*e+(-3079)*g+(4509)*i+(-6095)*v+(2054)*D+(10001)*e+(1541)*c+(377)*x+(94)*NB by
  simp only[VY.value,D0v,if_pos hg]
  exact AmP fun _J=>_c7 _E 8 _J ans
 by_contra! hn
 have M:1+(1)*k+(5002)*r+(-4999)*e+(-3079)*g+(4509)*i+(-6095)*v+(2054)*D+(10001)*e+(1541)*c+(377)*x+(94)*NB≤0:=OC hn
 obtain E|E|E|E:=E
 .obtain A|A|A:=A
  .obtain B|B:=B
   .exact _c7 _E 10 M C F N H K Q A L.1 O B S G
   .exact _c7 _E 11 M C F N H K Q A L.1 O B W G
  .exact _c4 _E 10 C A E
  .exact _c7 _E 12 M V C F H K A T L.1 O E S G
 .obtain P|P:=P
  .obtain A|A|A:=A
   .obtain B|B:=B
    .exact _c7 _E 10 M C F N H K Q A L.1 O B S G
    .exact _c7 _E 13 M C F N H K Q A T L.1 O B G
   .exact _c4 _E 12 C P A
   .exact _c7 _E 14 M V C F H K P A T L.1 O S G
  .obtain B|B:=B
   .exact _c7 _E 15 M C F N H K P Q L.1 B E S G
   .exact _c7 _E 16 M C F N H K P Q L.1 B E W G
 .exact _c7 _E 17 M C F N H U K L.2 O j E G l b
 .exact _c7 _E 18 M C F N H U K T L.1 O E G b
private theorem Ve (o:AAj i v k r e w g a c x D h) (p:Ah9 i v k r e w g a c x D h)
 (B:h=16) (K:0<=NB) (q:8*k-4*w-34-31*i<=NB):0<=D0v.value i v k r e g c x D+94*NB:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,NB,(r -e)/2,a]
 obtain ⟨N,m,b,Q,s,t,u,E,L,U,F,M,P⟩:=o
 obtain ⟨V,d,O,S,y,C,z,Ua,Ub,Uc,A,G,j,n,f⟩:=p
 have hg:0<g:=OD V B
 suffices ans:0<=(1)*k+(5002)*r+(-4999)*e+(-3079)*g+(4509)*i+(-6095)*v+(2054)*D+(10001)*e+(1541)*c+(377)*x+(94)*NB by
  simp only[VY.value,D0v,if_pos hg]
  exact AmP fun _J=>_c7 _E 8 _J ans
 by_contra! hn
 have H:1+(1)*k+(5002)*r+(-4999)*e+(-3079)*g+(4509)*i+(-6095)*v+(2054)*D+(10001)*e+(1541)*c+(377)*x+(94)*NB≤0:=OC hn
 obtain C|C|C|C:=C
 .exact _c7 _E 19 H B K N F M S C G.1 j n Q E L
 .exact _c7 _E 20 H B K N F V C G.1 j n Q E L U
 .obtain W|W:=lt_or_ge ((r-e)/2) 23
  .obtain T|T:=lt_or_ge e 1
   .exact _c4 _E 21 B W T m P.2 V C b G.1 E L
   .obtain l|l:=lt_or_ge ((r-e)/2) 22
    .exact _c6 _E 5 B l m P.2 V C b G.1 s E L
    .obtain A|A|A|A:=A
     .exact _c7 _E 21 H B W T K F M P.2 S C b A G.1 E L
     .exact _c7 _E 22 H T l K N F P.1 A G.1 j n E L U
     .exact _c7 _E 23 H B T K N F M V d A G.1 E L U
     .obtain f|f:=f
      .obtain O|O:=O
       .exact _c7 _E 24 H B W T K F M P.2 O S C b G.1 E L
       .exact _c7 _E 25 H B T l K N F M P.1 O S A f E
      .exact _c7 _E 26 H B W T K F M P.2 V C b G.1 f.1 E U
  .obtain A|A|A|A:=A
   .exact _c7 _E 27 H B K N F M d S C A G.1 Q E L
   .exact _c7 _E 28 H B W K N F P.1 d C A G.1 Q E L U
   .exact _c7 _E 29 H B K N F M V d A G.1 Q E L U
   .obtain O|O:=O
    .exact _c7 _E 30 H B K N F M d O S C G.1 Q E L
    .exact _c7 _E 31 H B W K N F M P.1 d O S A Q E
 .exact _c8 _E 0 H q B m F M S C b G.1 j Q L U
theorem OUy (height:h=16):D0v.Afq 94 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts NB pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact V1 base cur height pos floor
 .exact V2 base cur height pos floor
 .exact V3 base cur height pos floor
 .exact Ve base cur height pos floor
def D0w:VY:=⟨2088,498961,-501043,-308566,455142,-610751,205711,1000001,154284,37515⟩
private theorem Vn (n:AAj i v k r e w g a c x D h) (o:Ah5 i v k r e w g a c x D h)
 (L:h=16) (d:0<=NB) (O:8*k-4*w-34-31*i<=NB):0<=D0w.value i v k r e g c x D+9118*NB:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,NB,(r -e)/2]
 obtain ⟨M,p,T,q,K,f,m,W,s,E,N,Q,P⟩:=n
 obtain ⟨C,U,j,A,t,u,B,H,S,F⟩:=o
 have hg:¬0<g:=OD C L
 suffices ans:0<=(2088)*k+(498961)*r+(-501043)*e+(-308566)*g+(455142)*i+(-610751)*v+(205711)*D+(1000001)*0+(154284)*c+(37515)*x+(9118)*NB by
  simp only[VY.value,D0w,if_neg hg]
  exact AmP fun _J=>_c8 _E 1 _J ans
 by_contra! hn
 have G:1+(2088)*k+(498961)*r+(-501043)*e+(-308566)*g+(455142)*i+(-610751)*v+(205711)*D+(1000001)*0+(154284)*c+(37515)*x+(9118)*NB≤0:=OC hn
 obtain j|j:=j
 .obtain F|F|F:=F
  .obtain b|b:=lt_or_ge ((r-e)/2) 0
   .exact VU _E 1 b P.2 K f
   .obtain S|S|S:=S
    .exact _c8 _E 2 G L d N C.2 j T S F K m W E
    .exact _c8 _E 3 G O L b M N P.1 C.2 U T S F K E
    .obtain A|A:=A
     .obtain B|B|B|B:=B
      .exact _c8 _E 4 G d M N C.2 A B S.1 F K W E
      .exact _c8 _E 5 G b d M N P.1 C.2 A B S.1 F W E
      .exact _c8 _E 6 G b d N P.1 C.2 B T S.2 F K W E
      .exact _c8 _E 7 G b d M N P.1 C.2 A B S.1 F W E
     .obtain l|l:=lt_or_ge ((r-e)/2) 1
      .exact VU _E 4 l P.2 A.1 K
      .exact _c8 _E 8 G l d M N P.1 C.2 A.1 A.2 T S.1 F E
  .exact _c8 _E 9 G L d N Q C.2 j T F K m W E
  .obtain H|H|H|H:=H
   .obtain A|A:=A
    .exact _c8 _E 10 G O L M N C.2 U A H F K f E
    .exact _c8 _E 11 G O L M N C.2 A.1 A.2 T H F K E
   .exact _c3 _E 27 L H F
   .obtain V|V:=lt_or_ge ((r-e)/2) 0
    .exact VU _E 1 V P.2 K f
    .obtain A|A:=A
     .obtain B|B|B|B:=B
      .exact _c8 _E 12 G O L M N Q C.2 U A B H K E
      .exact _c8 _E 13 G O L V M N Q P.1 C.2 U A B H E
      .exact _c8 _E 14 G O L N Q C.2 U A B T H K E
      .exact _c8 _E 15 G O L V M N Q P.1 C.2 U A B H E
     .exact _c8 _E 16 G O L M N Q C.2 A.1 A.2 T H K E
   .obtain V|V:=lt_or_ge ((r-e)/2) 0
    .exact VU _E 1 V P.2 K f
    .obtain A|A:=A
     .obtain B|B|B|B:=B
      .exact _c8 _E 17 G O L M Q C.2 U A B H F K E
      .exact _c8 _E 18 G O L V M Q P.1 C.2 U A B H F E
      .exact _c8 _E 19 G O L Q C.2 U A B T H F K E
      .exact _c8 _E 20 G O L V M Q P.1 C.2 U A B H F E
     .exact _c8 _E 21 G O L M Q C.2 A.1 A.2 T H F K E
 .obtain F|F|F:=F
  .obtain b|b:=lt_or_ge ((r-e)/2) 0
   .exact VU _E 1 b P.2 K f
   .obtain S|S|S:=S
    .exact _c8 _E 22 G O L M N C.2 j T S F K W E
    .exact _c8 _E 3 G O L b M N P.1 C.2 U T S F K E
    .obtain A|A:=A
     .obtain B|B|B|B:=B
      .exact _c8 _E 4 G d M N C.2 A B S.1 F K W E
      .exact _c8 _E 5 G b d M N P.1 C.2 A B S.1 F W E
      .exact _c8 _E 6 G b d N P.1 C.2 B T S.2 F K W E
      .exact _c8 _E 7 G b d M N P.1 C.2 A B S.1 F W E
     .obtain l|l:=lt_or_ge ((r-e)/2) 1
      .exact VU _E 4 l P.2 A.1 K
      .exact _c8 _E 8 G l d M N P.1 C.2 A.1 A.2 T S.1 F E
  .exact _c8 _E 23 G O L M N Q C.2 j T F K W E
  .obtain H|H|H|H:=H
   .obtain A|A:=A
    .exact _c8 _E 10 G O L M N C.2 U A H F K f E
    .exact _c8 _E 11 G O L M N C.2 A.1 A.2 T H F K E
   .exact _c3 _E 27 L H F
   .obtain V|V:=lt_or_ge ((r-e)/2) 0
    .exact VU _E 1 V P.2 K f
    .obtain A|A:=A
     .obtain B|B|B|B:=B
      .exact _c8 _E 12 G O L M N Q C.2 U A B H K E
      .exact _c8 _E 13 G O L V M N Q P.1 C.2 U A B H E
      .exact _c8 _E 14 G O L N Q C.2 U A B T H K E
      .exact _c8 _E 15 G O L V M N Q P.1 C.2 U A B H E
     .exact _c8 _E 16 G O L M N Q C.2 A.1 A.2 T H K E
   .obtain V|V:=lt_or_ge ((r-e)/2) 0
    .exact VU _E 1 V P.2 K f
    .obtain A|A:=A
     .obtain B|B|B|B:=B
      .exact _c8 _E 17 G O L M Q C.2 U A B H F K E
      .exact _c8 _E 18 G O L V M Q P.1 C.2 U A B H F E
      .exact _c8 _E 19 G O L Q C.2 U A B T H F K E
      .exact _c8 _E 20 G O L V M Q P.1 C.2 U A B H F E
     .exact _c8 _E 21 G O L M Q C.2 A.1 A.2 T H F K E
private theorem Vq (C:AAj i v k r e w g a c x D h) (E:Aix i v k r e w g a c x D h)
 (A:h=16) (F:0<=NB) (G:8*k-4*w-34-31*i<=NB):0<=D0w.value i v k r e g c x D+9118*NB:=by
 obtain ⟨H,T,U,V,W,b,K,L,d,M,N,O,f⟩:=C
 obtain ⟨B,P,j,l,m,n,o,p,q,s,t,Q,u,y,z,Ua⟩:=E
 have hg:0<g:=OD B A
 suffices ans:0<=(2088)*k+(498961)*r+(-501043)*e+(-308566)*g+(455142)*i+(-610751)*v+(205711)*D+(1000001)*e+(154284)*c+(37515)*x+(9118)*NB by
  simp only[VY.value,D0w,if_pos hg]
  exact AmP fun _J=>_c8 [r,e,g,k,v,i,x,c,D,0,0,NB] 24 _J ans
 by_contra! hn
 have S:1+(2088)*k+(498961)*r+(-501043)*e+(-308566)*g+(455142)*i+(-610751)*v+(205711)*D+(1000001)*e+(154284)*c+(37515)*x+(9118)*NB≤0:=OC hn
 exact _c8 [r,e,g,k,v,i,x,c,D,w,h,NB] 25 S G A F H N O B P Q K L M
private theorem Vv (d:AAj i v k r e w g a c x D h) (f:Ah6 i v k r e w g a c x D h)
 (C:h=16) (F:0<=NB) (V:8*k-4*w-34-31*i<=NB):0<=D0w.value i v k r e g c x D+9118*NB:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,NB,0,a]
 obtain ⟨N,m,T,j,W,S,n,G,l,b,H,o,p⟩:=d
 obtain ⟨U,K,P,Q,A,q,s,t,u,y,z,L,O,Ua,B,Ub,Uc,E⟩:=f
 have hg:0<g:=OD U C
 suffices ans:0<=(2088)*k+(498961)*r+(-501043)*e+(-308566)*g+(455142)*i+(-610751)*v+(205711)*D+(1000001)*e+(154284)*c+(37515)*x+(9118)*NB by
  simp only[VY.value,D0w,if_pos hg]
  exact AmP fun _J=>_c8 _E 24 _J ans
 by_contra! hn
 have M:1+(2088)*k+(498961)*r+(-501043)*e+(-308566)*g+(455142)*i+(-610751)*v+(205711)*D+(1000001)*e+(154284)*c+(37515)*x+(9118)*NB≤0:=OC hn
 obtain E|E|E|E:=E
 .obtain A|A|A:=A
  .obtain B|B:=B
   .exact _c8 _E 26 M C F N H K Q A L.1 O B S G
   .exact _c8 _E 27 M C F N H K Q A L.1 O B W G
  .exact _c4 _E 10 C A E
  .exact _c8 _E 28 M V C F H K A T L.1 O E S G
 .obtain P|P:=P
  .obtain A|A|A:=A
   .obtain B|B:=B
    .exact _c8 _E 26 M C F N H K Q A L.1 O B S G
    .exact _c8 _E 29 M C F N H K Q A T L.1 O B G
   .exact _c4 _E 12 C P A
   .exact _c8 _E 30 M V C F H K P A T L.1 O S G
  .obtain B|B:=B
   .exact _c8 _E 31 M C F N H K P Q L.1 B E S G
   .exact _c9 _E 0 M C F N H K P Q L.1 B E W G
 .exact _c9 _E 1 M C F N H U K L.2 O j E G l b
 .exact _c9 _E 2 M C F N H U K T L.1 O E G b
private theorem W1 (p:AAj i v k r e w g a c x D h) (q:Ah9 i v k r e w g a c x D h)
 (B:h=16) (L:0<=NB) (s:8*k-4*w-34-31*i<=NB):0<=D0w.value i v k r e g c x D+9118*NB:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,NB,(r -e)/2,a]
 obtain ⟨N,n,V,P,t,u,y,F,G,Q,H,M,O⟩:=p
 obtain ⟨S,W,d,T,z,C,Ua,Ub,Uc,Ud,A,E,l,o,f⟩:=q
 have hg:0<g:=OD S B
 suffices ans:0<=(2088)*k+(498961)*r+(-501043)*e+(-308566)*g+(455142)*i+(-610751)*v+(205711)*D+(1000001)*e+(154284)*c+(37515)*x+(9118)*NB by
  simp only[VY.value,D0w,if_pos hg]
  exact AmP fun _J=>_c8 _E 24 _J ans
 by_contra! hn
 have K:1+(2088)*k+(498961)*r+(-501043)*e+(-308566)*g+(455142)*i+(-610751)*v+(205711)*D+(1000001)*e+(154284)*c+(37515)*x+(9118)*NB≤0:=OC hn
 obtain C|C|C|C:=C
 .exact _c9 _E 3 K B L N H M T C E.1 l o P F G
 .exact _c9 _E 4 K B L N H S C E.1 l o P F G Q
 .obtain b|b:=lt_or_ge ((r-e)/2) 23
  .obtain U|U:=lt_or_ge e 1
   .exact _c4 _E 21 B b U n O.2 S C V E.1 F G
   .obtain j|j:=lt_or_ge ((r-e)/2) 22
    .exact _c6 _E 5 B j n O.2 S C V E.1 t F G
    .obtain A|A|A|A:=A
     .exact _c9 _E 5 K B b U L H M O.2 T C V A E.1 F G
     .exact _c9 _E 6 K U j L N H O.1 A E.1 l o F G Q
     .exact _c9 _E 7 K B U L N H M S W A E.1 F G Q
     .obtain m|m:=lt_or_ge k 42
      .exact _c9 _E 8 K B U j m L H M O.1 T V A E.1 F G
      .obtain f|f:=f
       .exact _c9 _E 9 K B U j m L N H M O.1 C E.1 f G Q
       .exact _c9 _E 10 K B b m L H M O.2 S C V E.1 f.1 F Q
  .obtain A|A|A|A:=A
   .exact _c9 _E 11 K B L N H M W T C A E.1 P F G
   .exact _c9 _E 12 K B b L N H O.1 W C A E.1 P F G Q
   .exact _c9 _E 13 K B L N H M S W A E.1 P F G Q
   .obtain d|d:=d
    .exact _c9 _E 14 K B L N H M W d T C E.1 P F G
    .exact _c9 _E 15 K B b L N H M O.1 W d T A P F
 .exact _c9 _E 16 K s B n H M T C V E.1 l P G Q
theorem OUz (height:h=16):D0w.Afq 9118 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts NB pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact Vn base cur height pos floor
 .exact Vq base cur height pos floor
 .exact Vv base cur height pos floor
 .exact W1 base cur height pos floor
def D0x:VY:=⟨18,8000,-8010,-4853,7283,-9765,3236,10001,2428,592⟩
private theorem W2 (n:AAj i v k r e w g a c x D h) (o:Ah5 i v k r e w g a c x D h)
 (L:h=16) (d:0<=NB) (O:8*k-4*w-34-31*i<=NB):0<=D0x.value i v k r e g c x D+146*NB:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,NB,(r -e)/2]
 obtain ⟨M,p,T,q,K,f,m,W,s,E,N,Q,P⟩:=n
 obtain ⟨C,U,j,A,t,u,B,H,S,F⟩:=o
 have hg:¬0<g:=OD C L
 suffices ans:0<=(18)*k+(8000)*r+(-8010)*e+(-4853)*g+(7283)*i+(-9765)*v+(3236)*D+(10001)*0+(2428)*c+(592)*x+(146)*NB by
  simp only[VY.value,D0x,if_neg hg]
  exact AmP fun _J=>_c9 _E 17 _J ans
 by_contra! hn
 have G:1+(18)*k+(8000)*r+(-8010)*e+(-4853)*g+(7283)*i+(-9765)*v+(3236)*D+(10001)*0+(2428)*c+(592)*x+(146)*NB≤0:=OC hn
 obtain j|j:=j
 .obtain F|F|F:=F
  .obtain b|b:=lt_or_ge ((r-e)/2) 0
   .exact VU _E 1 b P.2 K f
   .obtain S|S|S:=S
    .exact _c9 _E 18 G L d N C.2 j T S F K m W E
    .exact _c9 _E 19 G O L b M N P.1 C.2 U T S F K E
    .obtain A|A:=A
     .obtain B|B|B|B:=B
      .exact _c9 _E 20 G d M N C.2 A B S.1 F K W E
      .exact _c9 _E 21 G b d M N P.1 C.2 A B S.1 F W E
      .exact _c9 _E 22 G b d N P.1 C.2 B T S.2 F K W E
      .exact _c9 _E 23 G b d M N P.1 C.2 A B S.1 F W E
     .obtain l|l:=lt_or_ge ((r-e)/2) 1
      .exact VU _E 4 l P.2 A.1 K
      .exact _c9 _E 24 G l d M N P.1 C.2 A.1 A.2 T S.1 F E
  .exact _c9 _E 25 G L d N Q C.2 j T F K m W E
  .obtain H|H|H|H:=H
   .obtain A|A:=A
    .exact _c9 _E 26 G O L M N C.2 U A H F K f E
    .exact _c9 _E 27 G O L M N C.2 A.1 A.2 T H F K E
   .exact _c3 _E 27 L H F
   .obtain V|V:=lt_or_ge ((r-e)/2) 0
    .exact VU _E 1 V P.2 K f
    .obtain A|A:=A
     .obtain B|B|B|B:=B
      .exact _c9 _E 28 G O L M N Q C.2 U A B H K E
      .exact _c9 _E 29 G O L V M N Q P.1 C.2 U A B H E
      .exact _c9 _E 30 G O L N Q C.2 U A B T H K E
      .exact _c9 _E 31 G O L V M N Q P.1 C.2 U A B H E
     .exact AUM _E 0 G O L M N Q C.2 A.1 A.2 T H K E
   .obtain V|V:=lt_or_ge ((r-e)/2) 0
    .exact VU _E 1 V P.2 K f
    .obtain A|A:=A
     .obtain B|B|B|B:=B
      .exact AUM _E 1 G O L M Q C.2 U A B H F K E
      .exact AUM _E 2 G O L V M Q P.1 C.2 U A B H F E
      .exact AUM _E 3 G O L Q C.2 U A B T H F K E
      .exact AUM _E 4 G O L V M Q P.1 C.2 U A B H F E
     .exact AUM _E 5 G O L M Q C.2 A.1 A.2 T H F K E
 .obtain F|F|F:=F
  .obtain b|b:=lt_or_ge ((r-e)/2) 0
   .exact VU _E 1 b P.2 K f
   .obtain S|S|S:=S
    .exact AUM _E 6 G O L M N C.2 j T S F K W E
    .exact _c9 _E 19 G O L b M N P.1 C.2 U T S F K E
    .obtain A|A:=A
     .obtain B|B|B|B:=B
      .exact _c9 _E 20 G d M N C.2 A B S.1 F K W E
      .exact _c9 _E 21 G b d M N P.1 C.2 A B S.1 F W E
      .exact _c9 _E 22 G b d N P.1 C.2 B T S.2 F K W E
      .exact _c9 _E 23 G b d M N P.1 C.2 A B S.1 F W E
     .obtain l|l:=lt_or_ge ((r-e)/2) 1
      .exact VU _E 4 l P.2 A.1 K
      .exact _c9 _E 24 G l d M N P.1 C.2 A.1 A.2 T S.1 F E
  .exact AUM _E 7 G O L M N Q C.2 j T F K W E
  .obtain H|H|H|H:=H
   .obtain A|A:=A
    .exact _c9 _E 26 G O L M N C.2 U A H F K f E
    .exact _c9 _E 27 G O L M N C.2 A.1 A.2 T H F K E
   .exact _c3 _E 27 L H F
   .obtain V|V:=lt_or_ge ((r-e)/2) 0
    .exact VU _E 1 V P.2 K f
    .obtain A|A:=A
     .obtain B|B|B|B:=B
      .exact _c9 _E 28 G O L M N Q C.2 U A B H K E
      .exact _c9 _E 29 G O L V M N Q P.1 C.2 U A B H E
      .exact _c9 _E 30 G O L N Q C.2 U A B T H K E
      .exact _c9 _E 31 G O L V M N Q P.1 C.2 U A B H E
     .exact AUM _E 0 G O L M N Q C.2 A.1 A.2 T H K E
   .obtain V|V:=lt_or_ge ((r-e)/2) 0
    .exact VU _E 1 V P.2 K f
    .obtain A|A:=A
     .obtain B|B|B|B:=B
      .exact AUM _E 1 G O L M Q C.2 U A B H F K E
      .exact AUM _E 2 G O L V M Q P.1 C.2 U A B H F E
      .exact AUM _E 3 G O L Q C.2 U A B T H F K E
      .exact AUM _E 4 G O L V M Q P.1 C.2 U A B H F E
     .exact AUM _E 5 G O L M Q C.2 A.1 A.2 T H F K E
private theorem WC (C:AAj i v k r e w g a c x D h) (E:Aix i v k r e w g a c x D h)
 (A:h=16) (T:0<=NB) (F:8*k-4*w-34-31*i<=NB):0<=D0x.value i v k r e g c x D+146*NB:=by
 obtain ⟨G,U,H,V,W,b,K,L,d,M,N,O,f⟩:=C
 obtain ⟨B,P,j,l,m,n,o,p,q,s,t,Q,u,y,z,Ua⟩:=E
 have hg:0<g:=OD B A
 suffices ans:0<=(18)*k+(8000)*r+(-8010)*e+(-4853)*g+(7283)*i+(-9765)*v+(3236)*D+(10001)*e+(2428)*c+(592)*x+(146)*NB by
  simp only[VY.value,D0x,if_pos hg]
  exact AmP fun _J=>AUM [r,e,g,k,v,i,x,c,D,0,0,NB] 8 _J ans
 by_contra! hn
 have S:1+(18)*k+(8000)*r+(-8010)*e+(-4853)*g+(7283)*i+(-9765)*v+(3236)*D+(10001)*e+(2428)*c+(592)*x+(146)*NB≤0:=OC hn
 exact AUM [r,e,g,k,v,i,x,c,D,w,h,NB] 9 S F A G N O B P H Q K L M
private theorem Wd (d:AAj i v k r e w g a c x D h) (f:Ah6 i v k r e w g a c x D h)
 (B:h=16) (N:0<=NB) (V:8*k-4*w-34-31*i<=NB):0<=D0x.value i v k r e g c x D+146*NB:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,NB,0,a]
 obtain ⟨O,m,Q,n,j,T,o,E,l,b,F,p,q⟩:=d
 obtain ⟨W,G,H,S,A,s,t,u,y,z,Ua,K,P,U,C,Ub,Uc,M⟩:=f
 have hg:0<g:=OD W B
 suffices ans:0<=(18)*k+(8000)*r+(-8010)*e+(-4853)*g+(7283)*i+(-9765)*v+(3236)*D+(10001)*e+(2428)*c+(592)*x+(146)*NB by
  simp only[VY.value,D0x,if_pos hg]
  exact AmP fun _J=>AUM _E 8 _J ans
 by_contra! hn
 have L:1+(18)*k+(8000)*r+(-8010)*e+(-4853)*g+(7283)*i+(-9765)*v+(3236)*D+(10001)*e+(2428)*c+(592)*x+(146)*NB≤0:=OC hn
 obtain M|M|M|M:=M
 .obtain A|A|A:=A
  .obtain U|U:=U
   .obtain C|C:=C
    .exact AUM _E 10 L B N O F G S A K.1 P C T E
    .exact AUM _E 11 L B N O F G S A Q K.1 U C E
   .exact AUM _E 12 L V B N F G S A Q K.1 P U E
  .exact _c4 _E 10 B A M
  .exact AUM _E 13 L V B O F G A Q K.1 P M T E
 .obtain C|C:=C
  .obtain H|H:=H
   .obtain A|A|A:=A
    .exact AUM _E 10 L B N O F G S A K.1 P C T E
    .exact _c4 _E 12 B H A
    .exact AUM _E 14 L B N O F G H A K.1 P C T E
   .exact AUM _E 15 L B N O F G H S K.1 C M T E
  .obtain H|H:=H
   .obtain A|A|A:=A
    .exact AUM _E 16 L B N O F G S A Q K.1 P C E
    .exact _c4 _E 12 B H A
    .exact AUM _E 17 L V B O F G H A Q K.1 P C E
   .exact AUM _E 18 L B N O F G H S K.1 C M j E
 .exact AUM _E 19 L V B N F W G Q K.2 P M E l b
 .exact AUM _E 20 L B N O F W G Q K.1 P M E b
private theorem Wf (q:AAj i v k r e w g a c x D h) (s:Ah9 i v k r e w g a c x D h)
 (B:h=16) (K:0<=NB) (l:8*k-4*w-34-31*i<=NB):0<=D0x.value i v k r e g c x D+146*NB:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,NB,(r -e)/2,a]
 obtain ⟨U,o,O,p,m,t,u,C,F,V,G,M,N⟩:=q
 obtain ⟨P,b,W,Q,y,A,z,Ua,Ub,Uc,L,E,d,n,S⟩:=s
 have hg:0<g:=OD P B
 suffices ans:0<=(18)*k+(8000)*r+(-8010)*e+(-4853)*g+(7283)*i+(-9765)*v+(3236)*D+(10001)*e+(2428)*c+(592)*x+(146)*NB by
  simp only[VY.value,D0x,if_pos hg]
  exact AmP fun _J=>AUM _E 8 _J ans
 by_contra! hn
 have H:1+(18)*k+(8000)*r+(-8010)*e+(-4853)*g+(7283)*i+(-9765)*v+(3236)*D+(10001)*e+(2428)*c+(592)*x+(146)*NB≤0:=OC hn
 obtain A|A|A|A:=A
 .exact AUM _E 21 H B K U G M b Q A E.1 d n C F
 .exact AUM _E 22 H B K U G P A E.1 d n p C F V
 .obtain T|T:=lt_or_ge ((r-e)/2) 23
  .obtain f|f:=lt_or_ge e 1
   .exact _c4 _E 21 B T f o N.2 P A O E.1 C F
   .obtain j|j:=lt_or_ge ((r-e)/2) 22
    .exact _c6 _E 5 B j o N.2 P A O E.1 m C F
    .obtain L|L|L|L:=L
     .exact AUM _E 23 H B T K G M N.2 Q A O L E.1 m C F
     .exact AUM _E 24 H f j K U G N.1 b L E.1 d C F V
     .exact AUM _E 25 H l B K G M P b O L E.1 C F V
     .obtain S|S:=S
      .obtain W|W:=W
       .exact AUM _E 26 H l B T K G M N.2 W Q A E.1 S C F
       .exact AUM _E 27 H B f j K U G M N.1 W Q L S C
      .exact AUM _E 28 H B T K G M N.2 P A O E.1 S.1 m C V
  .exact AUM _E 29 H B T K U G M N.1 b Q A O E.1 C F
 .exact AUM _E 30 H l B G M Q A O E.1 d n p F V
theorem OU0 (height:h=16):D0x.Afq 146 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts NB pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact W2 base cur height pos floor
 .exact WC base cur height pos floor
 .exact Wd base cur height pos floor
 .exact Wf base cur height pos floor
def D0r:VY:=⟨1,8229,-8226,-4957,8959,-9999,3305,10001,2480,577⟩
private theorem TT (m:AAj i v k r e w g a c x D h) (n:Ah5 i v k r e w g a c x D h)
 (G:h=32) (f:0<=NB) (Q:8*k-4*w-34-31*i<=NB):0<=D0r.value i v k r e g c x D+144*NB:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,NB,(r -e)/2]
 obtain ⟨M,o,T,p,H,j,l,b,q,C,O,V,P⟩:=m
 obtain ⟨B,W,U,A,s,t,L,N,S,E⟩:=n
 have hg:¬0<g:=OD B G
 suffices ans:0<=(1)*k+(8229)*r+(-8226)*e+(-4957)*g+(8959)*i+(-9999)*v+(3305)*D+(10001)*0+(2480)*c+(577)*x+(144)*NB by
  simp only[VY.value,D0r,if_neg hg]
  exact AmP fun _J=>AUM _E 31 _J ans
 by_contra! hn
 have F:1+(1)*k+(8229)*r+(-8226)*e+(-4957)*g+(8959)*i+(-9999)*v+(3305)*D+(10001)*0+(2480)*c+(577)*x+(144)*NB≤0:=OC hn
 obtain E|E|E:=E
 .obtain U|U:=U
  .obtain K|K:=lt_or_ge ((r-e)/2) 0
   .exact VU _E 1 K P.2 H j
   .obtain S|S|S:=S
    .exact AOc _E 0 F G f O B.2 U T S E H l b C
    .exact AOc _E 1 F Q G K M O P.1 B.2 W T S E H C
    .obtain A|A:=A
     .exact AOc _E 2 F K f M O P.1 B.2 W U A E b C
     .obtain d|d:=lt_or_ge ((r-e)/2) 1
      .exact VU _E 4 d P.2 A.1 H
      .exact AOc _E 3 F d f M O P.1 B.2 U T S.2 E b C
  .obtain K|K:=lt_or_ge ((r-e)/2) 0
   .exact VU _E 1 K P.2 H j
   .obtain S|S|S:=S
    .exact AOc _E 4 F Q G M O B.2 U T S E H b C
    .exact AOc _E 1 F Q G K M O P.1 B.2 W T S E H C
    .obtain A|A:=A
     .exact AOc _E 5 F K f M O P.1 B.2 U A E j b C
     .obtain d|d:=lt_or_ge ((r-e)/2) 1
      .exact VU _E 4 d P.2 A.1 H
      .exact AOc _E 6 F d f M O P.1 B.2 A.1 A.2 T S.1 E C
 .obtain U|U:=U
  .exact AOc _E 7 F G f O V B.2 U T E H l b C
  .exact AOc _E 8 F Q G M O V B.2 U T E H b C
 .obtain N|N|N|N:=N
  .exact AOc _E 9 F Q G M O B.2 W T N E H j C
  .exact AOc _E 10 G N E
  .obtain K|K:=lt_or_ge ((r-e)/2) 0
   .exact VU _E 1 K P.2 H j
   .obtain A|A:=A
    .obtain L|L|L|L:=L
     .exact AOc _E 11 F Q G M O V B.2 W A L N H C
     .exact AOc _E 12 F Q G K M O V P.1 B.2 W A L N C
     .exact AOc _E 13 F Q G O V B.2 W A L T N H C
     .exact AOc _E 14 F Q G K M O V P.1 B.2 W A L N C
    .exact AOc _E 15 F Q G M O V B.2 A.1 A.2 T N H C
  .obtain K|K:=lt_or_ge ((r-e)/2) 0
   .exact VU _E 1 K P.2 H j
   .obtain A|A:=A
    .obtain L|L|L|L:=L
     .exact AOc _E 16 F Q G M V B.2 W A L N E H C
     .exact AOc _E 17 F Q G K M V P.1 B.2 W A L N E C
     .exact AOc _E 18 F Q G V B.2 W A L T N E H C
     .exact AOc _E 19 F Q G K M V P.1 B.2 W A L N E C
    .exact AOc _E 20 F Q G M V B.2 A.1 A.2 T N E H C
private theorem Td (C:AAj i v k r e w g a c x D h) (E:Aix i v k r e w g a c x D h)
 (A:h=32) (T:0<=NB) (F:8*k-4*w-34-31*i<=NB):0<=D0r.value i v k r e g c x D+144*NB:=by
 obtain ⟨G,U,H,V,W,b,K,L,d,M,N,O,f⟩:=C
 obtain ⟨B,P,j,l,m,n,o,p,q,s,t,Q,u,y,z,Ua⟩:=E
 have hg:0<g:=OD B A
 suffices ans:0<=(1)*k+(8229)*r+(-8226)*e+(-4957)*g+(8959)*i+(-9999)*v+(3305)*D+(10001)*e+(2480)*c+(577)*x+(144)*NB by
  simp only[VY.value,D0r,if_pos hg]
  exact AmP fun _J=>AOc [r,e,g,k,v,i,x,c,D,0,0,NB] 21 _J ans
 by_contra! hn
 have S:1+(1)*k+(8229)*r+(-8226)*e+(-4957)*g+(8959)*i+(-9999)*v+(3305)*D+(10001)*e+(2480)*c+(577)*x+(144)*NB≤0:=OC hn
 exact AOc [r,e,g,k,v,i,x,c,D,w,h,NB] 22 S F A G N O B P H Q K L M
private theorem Te (d:AAj i v k r e w g a c x D h) (f:Ah6 i v k r e w g a c x D h)
 (B:h=32) (P:0<=NB) (S:8*k-4*w-34-31*i<=NB):0<=D0r.value i v k r e g c x D+144*NB:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,NB,0,a]
 obtain ⟨N,l,T,m,W,U,n,F,j,b,G,o,p⟩:=d
 obtain ⟨V,H,E,Q,A,q,s,t,u,y,z,K,O,Ua,C,Ub,Uc,L⟩:=f
 have hg:0<g:=OD V B
 suffices ans:0<=(1)*k+(8229)*r+(-8226)*e+(-4957)*g+(8959)*i+(-9999)*v+(3305)*D+(10001)*e+(2480)*c+(577)*x+(144)*NB by
  simp only[VY.value,D0r,if_pos hg]
  exact AmP fun _J=>AOc _E 21 _J ans
 by_contra! hn
 have M:1+(1)*k+(8229)*r+(-8226)*e+(-4957)*g+(8959)*i+(-9999)*v+(3305)*D+(10001)*e+(2480)*c+(577)*x+(144)*NB≤0:=OC hn
 obtain L|L|L|L:=L
 .obtain A|A|A:=A
  .obtain C|C:=C
   .exact AOc _E 23 M B P N G H Q A K.1 O C U F
   .exact AOc _E 24 M B P N G H Q A K.1 O C W F
  .exact AOc _E 25 B A L
  .exact AOc _E 26 M S B N G H A T K.1 O L U F
 .obtain C|C:=C
  .obtain E|E:=E
   .obtain A|A|A:=A
    .exact AOc _E 23 M B P N G H Q A K.1 O C U F
    .exact AOc _E 27 B E A
    .exact AOc _E 28 M S B P G H E A K.1 O C U F
   .exact AOc _E 29 M B P N G H E Q K.1 C L U F
  .obtain E|E:=E
   .obtain A|A|A:=A
    .exact AOc _E 30 M B P N G H Q A T K.1 O C F
    .exact AOc _E 27 B E A
    .exact AOc _E 31 M S B N G H E A T K.1 O C F
   .exact ASA _E 0 M B P N G H E Q K.1 C L W F
 .exact ASA _E 1 M S B P G V H T K.2 O L F j b
 .exact ASA _E 2 M S B N G V H T K.1 O L F b
private theorem Tf (l:AAj i v k r e w g a c x D h) (m:Ah9 i v k r e w g a c x D h)
 (B:h=32) (G:0<=NB) (S:8*k-4*w-34-31*i<=NB):0<=D0r.value i v k r e g c x D+144*NB:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,NB,(r -e)/2,a]
 obtain ⟨T,n,U,V,o,p,q,H,K,O,C,M,f⟩:=l
 obtain ⟨W,N,P,Q,s,A,t,u,y,z,E,L,b,j,Ua⟩:=m
 have hg:0<g:=OD W B
 suffices ans:0<=(1)*k+(8229)*r+(-8226)*e+(-4957)*g+(8959)*i+(-9999)*v+(3305)*D+(10001)*e+(2480)*c+(577)*x+(144)*NB by
  simp only[VY.value,D0r,if_pos hg]
  exact AmP fun _J=>AOc _E 21 _J ans
 by_contra! hn
 have F:1+(1)*k+(8229)*r+(-8226)*e+(-4957)*g+(8959)*i+(-9999)*v+(3305)*D+(10001)*e+(2480)*c+(577)*x+(144)*NB≤0:=OC hn
 obtain A|A|A|A:=A
 .exact ASA _E 3 F B G T C M N Q A L.1 b j H K
 .exact ASA _E 4 F B G T C W A L.1 b j V H K O
 .obtain d|d:=lt_or_ge ((r-e)/2) 45
  .exact ASA _E 5 F B d G n C M f.2 W A L.1 o H K O
  .obtain E|E|E|E:=E
   .exact ASA _E 6 F S B G C M N Q A U E L.1 H K
   .exact ASA _E 7 F d G T C f.1 N E L.1 b V H K O
   .exact ASA _E 8 F S B G C M W N U E L.1 H K O
   .obtain P|P:=P
    .exact ASA _E 9 F S B G C M N P Q A U L.1 H K
    .exact ASA _E 10 F B d G T C M f.1 N P Q E V H
 .exact ASA _E 11 F S B C M Q A U L.1 b j V K O
theorem OUu (height:h=32):D0r.Afq 144 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts NB pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact TT base cur height pos floor
 .exact Td base cur height pos floor
 .exact Te base cur height pos floor
 .exact Tf base cur height pos floor
def D0s:VY:=⟨0,82344,-82344,-48957,97943,-100000,32638,0,24479,5692⟩
private theorem To (n:AAj i v k r e w g a c x D h) (o:Ah5 i v k r e w g a c x D h)
 (H:h=32) (f:0<=NB) (N:8*k-4*w-34-31*i<=NB):0<=D0s.value i v k r e g c x D+1423*NB:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,NB,(r -e)/2]
 obtain ⟨L,p,P,q,K,j,m,l,s,E,O,Q,S⟩:=n
 obtain ⟨C,U,V,A,t,u,B,M,T,G⟩:=o
 have hg:¬0<g:=OD C H
 suffices ans:0<=(82344)*r+(-82344)*e+(-48957)*g+(97943)*i+(-100000)*v+(32638)*D+(24479)*c+(5692)*x+(1423)*NB by
  simp only[VY.value,D0s,if_neg hg]
  exact AmP fun _J=>ASA _E 12 _J ans
 by_contra! hn
 have F:1+(82344)*r+(-82344)*e+(-48957)*g+(97943)*i+(-100000)*v+(32638)*D+(24479)*c+(5692)*x+(1423)*NB≤0:=OC hn
 obtain G|G|G:=G
 .obtain V|V:=V
  .obtain T|T|T:=T
   .exact ASA _E 13 F H f O C.2 V P T G K m l E
   .exact ASA _E 14 F N H L O C.2 U V P T G K E
   .obtain b|b:=lt_or_ge ((r-e)/2) 0
    .exact VU _E 1 b S.2 K j
    .obtain A|A:=A
     .exact ASA _E 15 F b f L O S.1 C.2 A G E
     .obtain d|d:=lt_or_ge ((r-e)/2) 1
      .exact VU _E 4 d S.2 A.1 K
      .exact ASA _E 16 F d f L O S.1 C.2 P G E
  .obtain T|T|T:=T
   .exact ASA _E 17 F N H L O C.2 V P T G K l E
   .exact ASA _E 18 F N H L O C.2 U P T G K j E
   .obtain b|b:=lt_or_ge ((r-e)/2) 0
    .exact VU _E 1 b S.2 K j
    .obtain A|A:=A
     .exact ASA _E 15 F b f L O S.1 C.2 A G E
     .obtain d|d:=lt_or_ge ((r-e)/2) 1
      .exact VU _E 4 d S.2 A.1 K
      .exact ASA _E 16 F d f L O S.1 C.2 P G E
 .obtain V|V:=V
  .exact ASA _E 19 F H f O Q C.2 V P G K m l E
  .exact ASA _E 20 F N H L O Q C.2 V P G K l E
 .obtain M|M|M|M:=M
  .exact ASA _E 21 F N H L O C.2 U P M G K j E
  .exact AOc _E 10 H M G
  .obtain W|W:=lt_or_ge ((r-e)/2) 0
   .exact VU _E 1 W S.2 K j
   .obtain B|B|B|B:=B
    .obtain A|A:=A
     .exact ASA _E 22 F N H L O Q C.2 U A B M K E
     .exact ASA _E 23 F N H L O Q C.2 A.1 A.2 P M K E
    .obtain A|A:=A
     .exact ASA _E 24 F N H W L O Q S.1 C.2 U A B M E
     .exact VU _E 20 A.1 B
    .obtain A|A:=A
     .exact ASA _E 25 F N H O Q C.2 U A B P M K E
     .exact VU _E 22 A.2 B
    .obtain A|A:=A
     .exact ASA _E 26 F N H W L O Q S.1 C.2 U A B M E
     .exact ASA _E 23 F N H L O Q C.2 A.1 A.2 P M K E
  .obtain W|W:=lt_or_ge ((r-e)/2) 0
   .exact VU _E 1 W S.2 K j
   .obtain B|B|B|B:=B
    .obtain A|A:=A
     .exact ASA _E 27 F N H L Q C.2 U A B M G K E
     .exact ASA _E 28 F N H L Q C.2 A.1 A.2 P M G K E
    .obtain A|A:=A
     .exact ASA _E 29 F N H W L Q S.1 C.2 U A B M G E
     .exact VU _E 20 A.1 B
    .obtain A|A:=A
     .exact ASA _E 30 F N H Q C.2 U A B P M G K E
     .exact VU _E 22 A.2 B
    .obtain A|A:=A
     .exact ASA _E 31 F N H W L Q S.1 C.2 U A B M G E
     .exact ASA _E 28 F N H L Q C.2 A.1 A.2 P M G K E
private theorem Tq (C:AAj i v k r e w g a c x D h) (E:Aix i v k r e w g a c x D h)
 (A:h=32) (S:0<=NB) (F:8*k-4*w-34-31*i<=NB):0<=D0s.value i v k r e g c x D+1423*NB:=by
 obtain ⟨G,T,H,U,K,V,W,L,b,M,N,O,d⟩:=C
 obtain ⟨B,f,j,l,m,n,o,p,q,s,t,P,u,y,z,Ua⟩:=E
 have hg:0<g:=OD B A
 suffices ans:0<=(82344)*r+(-82344)*e+(-48957)*g+(97943)*i+(-100000)*v+(32638)*D+(24479)*c+(5692)*x+(1423)*NB by
  simp only[VY.value,D0s,if_pos hg]
  exact AmP fun _J=>AQJ [r,e,g,k,v,i,x,c,D,0,0,NB] 0 _J ans
 by_contra! hn
 have Q:1+(82344)*r+(-82344)*e+(-48957)*g+(97943)*i+(-100000)*v+(32638)*D+(24479)*c+(5692)*x+(1423)*NB≤0:=OC hn
 exact AQJ [r,e,g,k,v,i,x,c,D,w,h,NB] 1 Q F A G N O B H P K L M
private theorem Tu (n:AAj i v k r e w g a c x D h) (o:Ah6 i v k r e w g a c x D h)
 (C:h=32) (Q:0<=NB) (S:8*k-4*w-34-31*i<=NB):0<=D0s.value i v k r e g c x D+1423*NB:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,NB,(r -e)/2,a]
 obtain ⟨K,s,U,t,E,W,u,T,p,m,F,y,N⟩:=n
 obtain ⟨f,V,L,O,A,z,Ua,Ub,Uc,Ud,Ue,q,P,B,G,Uf,Ug,M⟩:=o
 have hg:0<g:=OD f C
 suffices ans:0<=(82344)*r+(-82344)*e+(-48957)*g+(97943)*i+(-100000)*v+(32638)*D+(24479)*c+(5692)*x+(1423)*NB by
  simp only[VY.value,D0s,if_pos hg]
  exact AmP fun _J=>AQJ _E 0 _J ans
 by_contra! hn
 have H:1+(82344)*r+(-82344)*e+(-48957)*g+(97943)*i+(-100000)*v+(32638)*D+(24479)*c+(5692)*x+(1423)*NB≤0:=OC hn
 obtain M|M|M|M:=M
 .obtain A|A|A:=A
  .obtain j|j:=lt_or_ge ((r-e)/2) 0
   .exact VU _E 1 j N.2 E W
   .obtain G|G:=G
    .obtain B|B:=B
     .exact AQJ _E 2 H C j Q K F N.1 O A B G
     .exact AQJ _E 3 H C Q K F O A P B G E
    .obtain B|B:=B
     .obtain l|l:=lt_or_ge ((r-e)/2) 1
      .exact VU _E 4 l N.2 G E
      .exact AQJ _E 4 H C l Q K F N.1 O A U B
     .exact AQJ _E 5 H S C K F O A U P B E T
  .exact AOc _E 25 C A M
  .exact AQJ _E 6 H S C K F V A P M E W T
 .obtain b|b:=lt_or_ge ((r-e)/2) 0
  .exact VU _E 1 b N.2 E W
  .obtain G|G:=G
   .obtain L|L:=L
    .obtain A|A|A:=A
     .obtain B|B:=B
      .exact AQJ _E 2 H C b Q K F N.1 O A B G
      .exact AQJ _E 3 H C Q K F O A P B G E
     .exact AOc _E 27 C L A
     .exact AQJ _E 7 H S C K F L A P G E W T
    .exact AQJ _E 8 H b Q K F N.1 L O G M
   .obtain d|d:=lt_or_ge ((r-e)/2) 1
    .exact VU _E 4 d N.2 G E
    .obtain L|L:=L
     .obtain A|A|A:=A
      .obtain B|B:=B
       .exact AQJ _E 9 H C d Q K F N.1 V O A B E
       .exact AQJ _E 5 H S C K F O A U P B E T
      .exact AOc _E 27 C L A
      .exact AQJ _E 10 H S C K F L A U P G E T
     .exact AQJ _E 11 H d Q K F N.1 V L O M E
 .exact AQJ _E 12 H S C F f V U q.2 P M E T p m
 .exact AQJ _E 13 H S C F f V U P M E T m
private theorem U1 (f:AAj i v k r e w g a c x D h) (j:Ah9 i v k r e w g a c x D h)
 (B:h=32) (H:0<=NB) (W:8*k-4*w-34-31*i<=NB):0<=D0s.value i v k r e g c x D+1423*NB:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,NB,(r -e)/2,a]
 obtain ⟨O,l,m,n,C,o,p,S,K,P,E,M,d⟩:=f
 obtain ⟨Q,q,s,T,t,A,u,y,z,Ua,L,F,U,V,N⟩:=j
 have hg:0<g:=OD Q B
 suffices ans:0<=(82344)*r+(-82344)*e+(-48957)*g+(97943)*i+(-100000)*v+(32638)*D+(24479)*c+(5692)*x+(1423)*NB by
  simp only[VY.value,D0s,if_pos hg]
  exact AmP fun _J=>AQJ _E 0 _J ans
 by_contra! hn
 have G:1+(82344)*r+(-82344)*e+(-48957)*g+(97943)*i+(-100000)*v+(32638)*D+(24479)*c+(5692)*x+(1423)*NB≤0:=OC hn
 obtain A|A|A|A:=A
 .exact AQJ _E 14 G B H O E M T A F.1 U V C K
 .exact AQJ _E 15 G B H O E Q A F.1 U V C K P
 .obtain N|N:=N
  .obtain L|L|L|L:=L
   .exact AQJ _E 16 G W B H E M T A L F.1 N C S K
   .exact AQJ _E 15 G B H O E Q L F.1 U V C K P
   .exact AQJ _E 17 G W B H E M Q L F.1 N C S K P
   .obtain b|b:=lt_or_ge ((r-e)/2) 45
    .exact AQJ _E 18 G B b H l E M d.2 Q A F.1 C S K P
    .exact AQJ _E 19 G B b H O E M d.1 T A F.1 N C S K
  .exact AQJ _E 20 G B H O E M Q A m F.1 N.1 C S P
 .exact AQJ _E 21 G W B O E M T A F.1 U V C K P
theorem OUv (height:h=32):D0s.Afq 1423 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts NB pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact To base cur height pos floor
 .exact Tq base cur height pos floor
 .exact Tu base cur height pos floor
 .exact U1 base cur height pos floor
def D0t:VY:=⟨1,8215,-8212,-4949,7502,-9999,3300,10001,2476,563⟩
private theorem U4 (m:AAj i v k r e w g a c x D h) (n:Ah5 i v k r e w g a c x D h)
 (H:h=64) (j:0<=NB) (S:8*k-4*w-34-31*i<=NB):0<=D0t.value i v k r e g c x D+141*NB:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,NB,(r -e)/2]
 obtain ⟨L,o,T,p,E,b,l,d,q,F,O,U,P⟩:=m
 obtain ⟨C,V,Q,A,s,t,W,M,N,B⟩:=n
 have hg:¬0<g:=OD C H
 suffices ans:0<=(1)*k+(8215)*r+(-8212)*e+(-4949)*g+(7502)*i+(-9999)*v+(3300)*D+(10001)*0+(2476)*c+(563)*x+(141)*NB by
  simp only[VY.value,D0t,if_neg hg]
  exact AmP fun _J=>AQJ _E 22 _J ans
 by_contra! hn
 have G:1+(1)*k+(8215)*r+(-8212)*e+(-4949)*g+(7502)*i+(-9999)*v+(3300)*D+(10001)*0+(2476)*c+(563)*x+(141)*NB≤0:=OC hn
 obtain B|B|B:=B
 .obtain Q|Q:=Q
  .obtain K|K:=lt_or_ge ((r-e)/2) 0
   .exact VU _E 1 K P.2 E b
   .obtain N|N|N:=N
    .exact AQJ _E 23 G H j O C.2 Q T N B E l d F
    .exact AQJ _E 24 G S H L O C.2 V T N B E b F
    .obtain A|A:=A
     .exact AQJ _E 25 G K j L O P.1 C.2 V Q A B d F
     .obtain f|f:=lt_or_ge ((r-e)/2) 1
      .exact VU _E 4 f P.2 A.1 E
      .exact AQJ _E 26 G f j L O P.1 C.2 Q T N.2 B d F
  .obtain K|K:=lt_or_ge ((r-e)/2) 0
   .exact VU _E 1 K P.2 E b
   .obtain N|N|N:=N
    .exact AQJ _E 27 G S H L O C.2 Q T N B E d F
    .exact AQJ _E 24 G S H L O C.2 V T N B E b F
    .obtain A|A:=A
     .exact AQJ _E 28 G K j L O P.1 C.2 Q A B b d F
     .obtain f|f:=lt_or_ge ((r-e)/2) 1
      .exact VU _E 4 f P.2 A.1 E
      .exact AQJ _E 29 G f j L O P.1 C.2 A.1 A.2 T N.1 B F
 .obtain Q|Q:=Q
  .exact AQJ _E 30 G H j O U C.2 Q T B E l d F
  .exact AQJ _E 31 G S H L O U C.2 Q T B E d F
 .obtain M|M|M|M:=M
  .exact APV _E 0 G S H L O C.2 V T M B E b F
  .exact APV _E 1 H M B
  .obtain K|K:=lt_or_ge ((r-e)/2) 0
   .exact VU _E 1 K P.2 E b
   .obtain A|A:=A
    .exact APV _E 2 G S H K L O U P.1 C.2 V A M E F
    .exact APV _E 3 G S H L O U C.2 A.1 A.2 T M E F
  .obtain K|K:=lt_or_ge ((r-e)/2) 0
   .exact VU _E 1 K P.2 E b
   .obtain A|A:=A
    .obtain W|W|W|W:=W
     .exact APV _E 4 G S H L U C.2 V A W M B E F
     .exact APV _E 5 G S H K L U P.1 C.2 V A W M B F
     .exact APV _E 6 G S H U C.2 V A W T M B E F
     .exact APV _E 7 G S H K L U P.1 C.2 V A W M B F
    .exact APV _E 8 G S H L U C.2 A.1 A.2 T M B E F
private theorem U6 (C:AAj i v k r e w g a c x D h) (E:Aix i v k r e w g a c x D h)
 (A:h=64) (T:0<=NB) (F:8*k-4*w-34-31*i<=NB):0<=D0t.value i v k r e g c x D+141*NB:=by
 obtain ⟨G,U,H,V,W,b,K,L,d,M,N,O,f⟩:=C
 obtain ⟨B,P,j,l,m,n,o,p,q,s,t,Q,u,y,z,Ua⟩:=E
 have hg:0<g:=OD B A
 suffices ans:0<=(1)*k+(8215)*r+(-8212)*e+(-4949)*g+(7502)*i+(-9999)*v+(3300)*D+(10001)*e+(2476)*c+(563)*x+(141)*NB by
  simp only[VY.value,D0t,if_pos hg]
  exact AmP fun _J=>APV [r,e,g,k,v,i,x,c,D,0,0,NB] 9 _J ans
 by_contra! hn
 have S:1+(1)*k+(8215)*r+(-8212)*e+(-4949)*g+(7502)*i+(-9999)*v+(3300)*D+(10001)*e+(2476)*c+(563)*x+(141)*NB≤0:=OC hn
 exact APV [r,e,g,k,v,i,x,c,D,w,h,NB] 10 S F A G N O B P H Q K L M
private theorem U7 (d:AAj i v k r e w g a c x D h) (f:Ah6 i v k r e w g a c x D h)
 (B:h=64) (N:0<=NB) (T:8*k-4*w-34-31*i<=NB):0<=D0t.value i v k r e g c x D+141*NB:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,NB,0,a]
 obtain ⟨P,m,Q,n,j,U,o,E,l,b,F,p,q⟩:=d
 obtain ⟨W,G,H,S,A,s,t,u,y,z,Ua,K,O,V,C,Ub,Uc,M⟩:=f
 have hg:0<g:=OD W B
 suffices ans:0<=(1)*k+(8215)*r+(-8212)*e+(-4949)*g+(7502)*i+(-9999)*v+(3300)*D+(10001)*e+(2476)*c+(563)*x+(141)*NB by
  simp only[VY.value,D0t,if_pos hg]
  exact AmP fun _J=>APV _E 9 _J ans
 by_contra! hn
 have L:1+(1)*k+(8215)*r+(-8212)*e+(-4949)*g+(7502)*i+(-9999)*v+(3300)*D+(10001)*e+(2476)*c+(563)*x+(141)*NB≤0:=OC hn
 obtain M|M|M|M:=M
 .obtain A|A|A:=A
  .obtain V|V:=V
   .obtain C|C:=C
    .exact APV _E 11 L B N P F G S A K.1 O C U E
    .exact APV _E 12 L B N P F G S A Q K.1 V C E
   .exact APV _E 13 L T B N F G S A Q K.1 O V E
  .exact APV _E 14 B A M
  .exact APV _E 15 L T B P F G A Q K.1 O M U E
 .obtain C|C:=C
  .obtain H|H:=H
   .obtain A|A|A:=A
    .exact APV _E 11 L B N P F G S A K.1 O C U E
    .exact APV _E 16 B H A
    .exact APV _E 17 L T B N F G H A K.1 O C U E
   .exact APV _E 18 L B N P F G H S K.1 C M U E
  .obtain H|H:=H
   .obtain A|A|A:=A
    .exact APV _E 19 L B N P F G S A Q K.1 O C E
    .exact APV _E 16 B H A
    .exact APV _E 20 L T B P F G H A Q K.1 O C E
   .exact APV _E 21 L B N P F G H S K.1 C M j E
 .exact APV _E 22 L T B N F W G Q K.2 O M E l b
 .exact APV _E 23 L T B N F W G Q K.1 O M E b
private theorem UD (q:AAj i v k r e w g a c x D h) (s:Ah9 i v k r e w g a c x D h)
 (B:h=64) (L:0<=NB) (T:8*k-4*w-34-31*i<=NB):0<=D0t.value i v k r e g c x D+141*NB:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,NB,(r -e)/2,a]
 obtain ⟨f,m,N,p,n,t,u,E,F,U,H,M,Q⟩:=q
 obtain ⟨O,P,W,S,y,C,z,Ua,Ub,Uc,A,G,b,d,Ud⟩:=s
 have hg:0<g:=OD O B
 suffices ans:0<=(1)*k+(8215)*r+(-8212)*e+(-4949)*g+(7502)*i+(-9999)*v+(3300)*D+(10001)*e+(2476)*c+(563)*x+(141)*NB by
  simp only[VY.value,D0t,if_pos hg]
  exact AmP fun _J=>APV _E 9 _J ans
 by_contra! hn
 have K:1+(1)*k+(8215)*r+(-8212)*e+(-4949)*g+(7502)*i+(-9999)*v+(3300)*D+(10001)*e+(2476)*c+(563)*x+(141)*NB≤0:=OC hn
 obtain C|C|C|C:=C
 .exact APV _E 24 K B L f H M P S C G.1 b d E F
 .exact APV _E 25 K B L f H O P C G.1 b d E F U
 .obtain V|V:=lt_or_ge ((r-e)/2) 90
  .obtain j|j:=lt_or_ge i 1
   .exact APV _E 26 B V j m Q.2 O C G.1 n E F
   .obtain l|l:=lt_or_ge e 1
    .exact APV _E 27 B V l m Q.2 O C N G.1 E F
    .obtain A|A|A|A:=A
     .exact APV _E 28 K T B V L H M Q.2 S C A G.1 n E F
     .exact APV _E 29 K B j l L H O A G.1 b d E F U
     .exact APV _E 30 K T B L H M O P N A G.1 E F U
     .obtain o|o:=lt_or_ge ((r-e)/2) 89
      .exact APV _E 31 B o m Q.2 O C N G.1 n E F
      .exact AQ6 _E 0 K B j l o L H M Q.1 S C N G.1 E F
  .obtain A|A|A|A:=A
   .exact AQ6 _E 1 K T B L H M P S C N A G.1 E F
   .exact AQ6 _E 2 K V L f H Q.1 P A G.1 b d E F U
   .exact APV _E 30 K T B L H M O P N A G.1 E F U
   .obtain W|W:=W
    .exact AQ6 _E 3 K T B L H M P W S C N G.1 E F
    .exact AQ6 _E 4 K B V L f H M Q.1 P W S A p E
 .exact AQ6 _E 5 K T B H M S C N G.1 b d p F U
theorem OUw (height:h=64):D0t.Afq 141 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts NB pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact U4 base cur height pos floor
 .exact U6 base cur height pos floor
 .exact U7 base cur height pos floor
 .exact UD base cur height pos floor
def D0z:VY:=⟨1,8158,-8155,-4904,10002,-9900,3270,10001,2453,552⟩
private theorem Xb (l:AAj i v k r e w g a c x D h) (m:Ah5 i v k r e w g a c x D h)
 (L:h=128) (b:0<=NB) (T:8*k-4*w-34-31*i<=NB):0<=D0z.value i v k r e g c x D+138*NB:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,NB,(r -e)/2]
 obtain ⟨M,n,Q,o,C,U,j,V,p,F,N,d,P⟩:=l
 obtain ⟨E,f,O,A,q,s,t,S,K,B⟩:=m
 have hg:¬0<g:=OD E L
 suffices ans:0<=(1)*k+(8158)*r+(-8155)*e+(-4904)*g+(10002)*i+(-9900)*v+(3270)*D+(10001)*0+(2453)*c+(552)*x+(138)*NB by
  simp only[VY.value,D0z,if_neg hg]
  exact AmP fun _J=>AQ6 _E 6 _J ans
 by_contra! hn
 have G:1+(1)*k+(8158)*r+(-8155)*e+(-4904)*g+(10002)*i+(-9900)*v+(3270)*D+(10001)*0+(2453)*c+(552)*x+(138)*NB≤0:=OC hn
 obtain B|B|B:=B
 .obtain O|O:=O
  .obtain H|H:=lt_or_ge ((r-e)/2) 0
   .exact VU _E 1 H P.2 C U
   .obtain K|K|K:=K
    .exact AQ6 _E 7 G L b N E.2 O Q K B C j V F
    .exact AQ6 _E 8 G T L M N E.2 f Q K B C U F
    .obtain A|A:=A
     .exact AQ6 _E 9 G H b M N P.1 E.2 f O A B V F
     .obtain W|W:=lt_or_ge ((r-e)/2) 1
      .exact VU _E 4 W P.2 A.1 C
      .exact AQ6 _E 10 G W b M N P.1 E.2 O Q K.2 B V F
  .obtain H|H:=lt_or_ge ((r-e)/2) 0
   .exact VU _E 1 H P.2 C U
   .obtain K|K|K:=K
    .exact AQ6 _E 11 G T L M N E.2 O Q K B C V F
    .exact AQ6 _E 8 G T L M N E.2 f Q K B C U F
    .obtain A|A:=A
     .exact AQ6 _E 12 G H b M N P.1 E.2 O A B U V F
     .obtain W|W:=lt_or_ge ((r-e)/2) 1
      .exact VU _E 4 W P.2 A.1 C
      .exact AQ6 _E 13 G W b M N P.1 E.2 A.1 A.2 Q K.1 B F
 .obtain O|O:=O
  .exact AQ6 _E 14 G L b N d E.2 O Q B C j V F
  .exact AQ6 _E 15 G T L M N d E.2 O Q B C V F
 .obtain S|S|S|S:=S
  .exact AQ6 _E 16 G T L M N E.2 f Q S B C U F
  .exact AQ6 _E 17 L S B
  .obtain H|H:=lt_or_ge ((r-e)/2) 0
   .exact VU _E 1 H P.2 C U
   .obtain A|A:=A
    .exact AQ6 _E 18 G T L H M N d P.1 E.2 f A S C F
    .exact AQ6 _E 19 G T L M N d E.2 A.1 A.2 Q S C F
  .obtain H|H:=lt_or_ge ((r-e)/2) 0
   .exact VU _E 1 H P.2 C U
   .obtain A|A:=A
    .exact AQ6 _E 20 G T L H M d P.1 E.2 f A S B C F
    .exact AQ6 _E 21 G T L M d E.2 A.1 A.2 Q S B C F
private theorem Xf (C:AAj i v k r e w g a c x D h) (E:Aix i v k r e w g a c x D h)
 (A:h=128) (T:0<=NB) (F:8*k-4*w-34-31*i<=NB):0<=D0z.value i v k r e g c x D+138*NB:=by
 obtain ⟨G,U,H,V,W,b,K,L,d,M,N,O,f⟩:=C
 obtain ⟨B,P,j,l,m,n,o,p,q,s,t,Q,u,y,z,Ua⟩:=E
 have hg:0<g:=OD B A
 suffices ans:0<=(1)*k+(8158)*r+(-8155)*e+(-4904)*g+(10002)*i+(-9900)*v+(3270)*D+(10001)*e+(2453)*c+(552)*x+(138)*NB by
  simp only[VY.value,D0z,if_pos hg]
  exact AmP fun _J=>AQ6 [r,e,g,k,v,i,x,c,D,0,0,NB] 22 _J ans
 by_contra! hn
 have S:1+(1)*k+(8158)*r+(-8155)*e+(-4904)*g+(10002)*i+(-9900)*v+(3270)*D+(10001)*e+(2453)*c+(552)*x+(138)*NB≤0:=OC hn
 exact AQ6 [r,e,g,k,v,i,x,c,D,w,h,NB] 23 S F A G N O B P H Q K L M
private theorem Xs (d:AAj i v k r e w g a c x D h) (f:Ah6 i v k r e w g a c x D h)
 (B:h=128) (P:0<=NB) (S:8*k-4*w-34-31*i<=NB):0<=D0z.value i v k r e g c x D+138*NB:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,NB,0,a]
 obtain ⟨N,l,T,m,W,U,n,F,j,b,G,o,p⟩:=d
 obtain ⟨V,H,E,Q,A,q,s,t,u,y,z,K,O,Ua,C,Ub,Uc,L⟩:=f
 have hg:0<g:=OD V B
 suffices ans:0<=(1)*k+(8158)*r+(-8155)*e+(-4904)*g+(10002)*i+(-9900)*v+(3270)*D+(10001)*e+(2453)*c+(552)*x+(138)*NB by
  simp only[VY.value,D0z,if_pos hg]
  exact AmP fun _J=>AQ6 _E 22 _J ans
 by_contra! hn
 have M:1+(1)*k+(8158)*r+(-8155)*e+(-4904)*g+(10002)*i+(-9900)*v+(3270)*D+(10001)*e+(2453)*c+(552)*x+(138)*NB≤0:=OC hn
 obtain L|L|L|L:=L
 .obtain A|A|A:=A
  .obtain C|C:=C
   .exact AQ6 _E 24 M B P N G H Q A K.1 O C U F
   .exact AQ6 _E 25 M B P N G H Q A K.1 O C W F
  .exact AQ6 _E 26 B A L
  .exact AQ6 _E 27 M S B N G H A T K.1 O L U F
 .obtain C|C:=C
  .obtain E|E:=E
   .obtain A|A|A:=A
    .exact AQ6 _E 24 M B P N G H Q A K.1 O C U F
    .exact AQ6 _E 28 B E A
    .exact AQ6 _E 29 M S B N G H E A K.1 O C U F
   .exact AQ6 _E 30 M B P N G H E Q K.1 C L U F
  .obtain E|E:=E
   .obtain A|A|A:=A
    .exact AQ6 _E 31 M B P N G H Q A T K.1 O C F
    .exact AQ6 _E 28 B E A
    .exact AWa _E 0 M S B N G H E A T K.1 O C F
   .exact AWa _E 1 M B P N G H E Q K.1 C L W F
 .exact AWa _E 2 M S B P G V H T K.2 O L F j b
 .exact AWa _E 3 M S B N G V H T K.1 O L F b
private theorem Xv (p:AAj i v k r e w g a c x D h) (q:Ah9 i v k r e w g a c x D h)
 (B:h=128) (L:0<=NB) (b:8*k-4*w-34-31*i<=NB):0<=D0z.value i v k r e g c x D+138*NB:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,NB,(r -e)/2,a]
 obtain ⟨S,l,m,s,n,t,u,F,G,T,H,M,N⟩:=p
 obtain ⟨P,Q,y,U,z,A,Ua,Ub,Uc,Ud,C,E,d,j,f⟩:=q
 have hg:0<g:=OD P B
 suffices ans:0<=(1)*k+(8158)*r+(-8155)*e+(-4904)*g+(10002)*i+(-9900)*v+(3270)*D+(10001)*e+(2453)*c+(552)*x+(138)*NB by
  simp only[VY.value,D0z,if_pos hg]
  exact AmP fun _J=>AQ6 _E 22 _J ans
 by_contra! hn
 have K:1+(1)*k+(8158)*r+(-8155)*e+(-4904)*g+(10002)*i+(-9900)*v+(3270)*D+(10001)*e+(2453)*c+(552)*x+(138)*NB≤0:=OC hn
 obtain A|A|A|A:=A
 .exact AWa _E 4 K B L S H M Q U A E.1 d j F G
 .exact AWa _E 5 K B L S H P Q A E.1 d j F G T
 .obtain W|W:=lt_or_ge ((r-e)/2) 180
  .obtain V|V:=lt_or_ge e 1
   .obtain O|O:=lt_or_ge i 1
    .exact AWa _E 6 B W V O l N.2 P A E.1 F G
    .obtain C|C|C|C:=C
     .exact AWa _E 7 K b B W V L H M N.2 U A C E.1 F G
     .exact AWa _E 8 K B O L H P Q C E.1 d j F G T
     .exact AWa _E 9 K b B O L H M P Q C E.1 F G T
     .obtain o|o:=lt_or_ge ((r-e)/2) 179
      .exact AWa _E 10 B V o l N.2 P A m E.1 F G
      .exact AWa _E 11 K B V O o L H M N.1 Q U A E.1 F G
   .obtain O|O:=lt_or_ge ((r-e)/2) 179
    .exact AWa _E 12 B O l N.2 P A m E.1 n F G
    .obtain C|C|C|C:=C
     .exact AWa _E 13 K b B W L H M N.2 U A C E.1 n F G
     .exact AWa _E 14 K V O L S H N.1 Q C E.1 d F G T
     .exact AWa _E 15 K b B L S H M P Q C E.1 F G T
     .obtain f|f:=f
      .exact AWa _E 16 K B V O L S H M N.1 U A E.1 f F G
      .exact AWa _E 17 K B W L S H M N.2 P A E.1 f.1 n F T
  .exact AWa _E 18 K B W L S H M N.1 Q U A m E.1 F G
 .exact AWa _E 19 K b B S H M Q U A E.1 d j G T
theorem OU2 (height:h=128):D0z.Afq 138 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts NB pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact Xb base cur height pos floor
 .exact Xf base cur height pos floor
 .exact Xs base cur height pos floor
 .exact Xv base cur height pos floor
def D00:VY:=⟨1,821298,-821295,-492226,749856,-999999,328152,1,246115,55305⟩
private theorem Xx (m:AAj i v k r e w g a c x D h) (n:Ah5 i v k r e w g a c x D h)
 (G:h=128) (j:0<=NB) (P:8*k-4*w-34-31*i<=NB):0<=D00.value i v k r e g c x D+13826*NB:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,NB,(r -e)/2]
 obtain ⟨L,o,T,p,H,b,l,d,q,C,O,V,Q⟩:=m
 obtain ⟨B,W,U,A,s,t,K,M,S,E⟩:=n
 have hg:¬0<g:=OD B G
 suffices ans:0<=(1)*k+(821298)*r+(-821295)*e+(-492226)*g+(749856)*i+(-999999)*v+(328152)*D+(1)*0+(246115)*c+(55305)*x+(13826)*NB by
  simp only[VY.value,D00,if_neg hg]
  exact AmP fun _J=>AWa _E 20 _J ans
 by_contra! hn
 have F:1+(1)*k+(821298)*r+(-821295)*e+(-492226)*g+(749856)*i+(-999999)*v+(328152)*D+(1)*0+(246115)*c+(55305)*x+(13826)*NB≤0:=OC hn
 obtain E|E|E:=E
 .obtain U|U:=U
  .obtain N|N:=lt_or_ge ((r-e)/2) 0
   .exact VU _E 1 N Q.2 H b
   .obtain S|S|S:=S
    .exact AWa _E 21 F G j O B.2 U T S E H l d C
    .exact AWa _E 22 F P G L O B.2 W T S E H b C
    .obtain A|A:=A
     .exact AWa _E 23 F N j L O Q.1 B.2 U A E b d C
     .obtain f|f:=lt_or_ge ((r-e)/2) 1
      .exact VU _E 4 f Q.2 A.1 H
      .exact AWa _E 24 F f j L O Q.1 B.2 U T S.2 E d C
  .obtain N|N:=lt_or_ge ((r-e)/2) 0
   .exact VU _E 1 N Q.2 H b
   .obtain S|S|S:=S
    .exact AWa _E 25 F P G L O B.2 U T S E H d C
    .exact AWa _E 22 F P G L O B.2 W T S E H b C
    .obtain A|A:=A
     .exact AWa _E 26 F N j L O Q.1 B.2 U A E b d C
     .obtain f|f:=lt_or_ge ((r-e)/2) 1
      .exact VU _E 4 f Q.2 A.1 H
      .exact AWa _E 27 F f j L O Q.1 B.2 A.1 A.2 T S.1 E C
 .obtain U|U:=U
  .exact AWa _E 28 F G j O V B.2 U T E H l d C
  .exact AWa _E 29 F P G L O V B.2 U T E H d C
 .obtain M|M|M|M:=M
  .exact AWa _E 30 F P G L O B.2 W T M E H b C
  .exact AQ6 _E 17 G M E
  .obtain N|N:=lt_or_ge ((r-e)/2) 0
   .exact VU _E 1 N Q.2 H b
   .obtain A|A:=A
    .obtain K|K|K|K:=K
     .exact AWa _E 31 F P G L O V B.2 W A K M H C
     .exact Aer _E 0 F P G N L O V Q.1 B.2 W A K M C
     .exact Aer _E 1 F P G O V B.2 W A K T M H C
     .exact Aer _E 2 F P G N L O V Q.1 B.2 W A K M C
    .exact Aer _E 3 F P G L O V B.2 A.1 A.2 T M H C
  .obtain N|N:=lt_or_ge ((r-e)/2) 0
   .exact VU _E 1 N Q.2 H b
   .obtain A|A:=A
    .obtain K|K|K|K:=K
     .exact Aer _E 4 F P G L V B.2 W A K M E H C
     .exact Aer _E 5 F P G N L V Q.1 B.2 W A K M E C
     .exact Aer _E 6 F P G V B.2 W A K T M E H C
     .exact Aer _E 7 F P G N L V Q.1 B.2 W A K M E C
    .exact Aer _E 8 F P G L V B.2 A.1 A.2 T M E H C
private theorem Xy (C:AAj i v k r e w g a c x D h) (E:Aix i v k r e w g a c x D h)
 (A:h=128) (T:0<=NB) (F:8*k-4*w-34-31*i<=NB):0<=D00.value i v k r e g c x D+13826*NB:=by
 obtain ⟨G,U,H,V,K,W,L,M,b,N,O,P,d⟩:=C
 obtain ⟨B,f,j,l,m,n,o,p,q,s,t,Q,u,y,z,Ua⟩:=E
 have hg:0<g:=OD B A
 suffices ans:0<=(1)*k+(821298)*r+(-821295)*e+(-492226)*g+(749856)*i+(-999999)*v+(328152)*D+(1)*e+(246115)*c+(55305)*x+(13826)*NB by
  simp only[VY.value,D00,if_pos hg]
  exact AmP fun _J=>Aer [r,e,g,k,v,i,x,c,D,0,0,NB] 9 _J ans
 by_contra! hn
 have S:1+(1)*k+(821298)*r+(-821295)*e+(-492226)*g+(749856)*i+(-999999)*v+(328152)*D+(1)*e+(246115)*c+(55305)*x+(13826)*NB≤0:=OC hn
 exact Aer [r,e,g,k,v,i,x,c,D,w,h,NB] 10 S F A G O P B H Q K L M N
private theorem Xz (n:AAj i v k r e w g a c x D h) (o:Ah6 i v k r e w g a c x D h)
 (B:h=128) (S:0<=NB) (W:8*k-4*w-34-31*i<=NB):0<=D00.value i v k r e g c x D+13826*NB:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,NB,(r -e)/2,a]
 obtain ⟨O,q,U,s,E,b,t,F,p,m,G,u,P⟩:=n
 obtain ⟨j,d,M,T,A,y,z,Ua,Ub,Uc,Ud,H,Q,C,K,Ue,Uf,N⟩:=o
 have hg:0<g:=OD j B
 suffices ans:0<=(1)*k+(821298)*r+(-821295)*e+(-492226)*g+(749856)*i+(-999999)*v+(328152)*D+(1)*e+(246115)*c+(55305)*x+(13826)*NB by
  simp only[VY.value,D00,if_pos hg]
  exact AmP fun _J=>Aer _E 9 _J ans
 by_contra! hn
 have L:1+(1)*k+(821298)*r+(-821295)*e+(-492226)*g+(749856)*i+(-999999)*v+(328152)*D+(1)*e+(246115)*c+(55305)*x+(13826)*NB≤0:=OC hn
 obtain N|N|N|N:=N
 .obtain A|A|A:=A
  .obtain C|C:=C
   .obtain V|V:=lt_or_ge ((r-e)/2) 0
    .exact VU _E 1 V P.2 E b
    .obtain K|K:=K
     .exact Aer _E 11 L B V S O G P.1 T A H.1 Q C K F
     .obtain l|l:=lt_or_ge ((r-e)/2) 1
      .exact VU _E 4 l P.2 K E
      .exact Aer _E 12 L B l S O G P.1 d T A U H.1 C F
   .exact Aer _E 13 L W B O G T A U H.1 Q C E F
  .exact AQ6 _E 26 B A N
  .exact Aer _E 14 L W B O G A U H.1 Q N E b F
 .obtain f|f:=lt_or_ge ((r-e)/2) 0
  .exact VU _E 1 f P.2 E b
  .obtain K|K:=K
   .obtain M|M:=M
    .obtain A|A|A:=A
     .obtain C|C:=C
      .exact Aer _E 11 L B f S O G P.1 T A H.1 Q C K F
      .exact Aer _E 15 L B S G T A U H.1 Q C K E F
     .exact AQ6 _E 28 B M A
     .exact Aer _E 16 L W B S G M A H.1 Q K E b F
    .exact Aer _E 17 L B f S O G P.1 M T H.1 K N b F
   .obtain V|V:=lt_or_ge ((r-e)/2) 1
    .exact VU _E 4 V P.2 K E
    .obtain M|M:=M
     .obtain A|A|A:=A
      .obtain C|C:=C
       .exact Aer _E 18 L B V S O G P.1 d T A H.1 C E F
       .exact Aer _E 13 L W B O G T A U H.1 Q C E F
      .exact AQ6 _E 28 B M A
      .exact Aer _E 19 L W B O G M A U H.1 Q K E F
     .exact Aer _E 20 L B V S O G P.1 d M T H.1 N E F
 .exact Aer _E 21 L W B S G j U H.2 Q N E F p m
 .exact Aer _E 22 L W B G j d U H.1 Q N E F m
private theorem Y5 (l:AAj i v k r e w g a c x D h) (m:Ah9 i v k r e w g a c x D h)
 (B:h=128) (L:0<=NB) (U:8*k-4*w-34-31*i<=NB):0<=D00.value i v k r e g c x D+13826*NB:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,NB,(r -e)/2,a]
 obtain ⟨V,n,Q,o,E,p,q,F,M,W,G,N,S⟩:=l
 obtain ⟨T,s,O,P,t,A,u,y,z,Ua,Ub,C,b,d,H⟩:=m
 have hg:0<g:=OD T B
 suffices ans:0<=(1)*k+(821298)*r+(-821295)*e+(-492226)*g+(749856)*i+(-999999)*v+(328152)*D+(1)*e+(246115)*c+(55305)*x+(13826)*NB by
  simp only[VY.value,D00,if_pos hg]
  exact AmP fun _J=>Aer _E 9 _J ans
 by_contra! hn
 have K:1+(1)*k+(821298)*r+(-821295)*e+(-492226)*g+(749856)*i+(-999999)*v+(328152)*D+(1)*e+(246115)*c+(55305)*x+(13826)*NB≤0:=OC hn
 obtain A|A|A|A:=A
 .exact Aer _E 23 K U B L G N P A C.1 b d E F M
 .exact Aer _E 24 K B L V G T A C.1 b d E F M W
 .obtain f|f:=lt_or_ge ((r-e)/2) 179
  .exact AWa _E 12 B f n S.2 T A Q C.1 E F M
  .obtain H|H:=H
   .obtain O|O:=O
    .exact Aer _E 25 K U B L G N O P A C.1 H E F M
    .exact Aer _E 26 K B f L V G N S.1 O P A C.1 H F M
   .obtain j|j:=lt_or_ge ((r-e)/2) 180
    .exact Aer _E 27 K B j L G N S.2 T A Q C.1 H.1 E F W
    .exact Aer _E 28 K B j L V G N S.1 P A Q C.1 H.1 E F
 .exact Aer _E 29 K U B G N P A Q C.1 b d E M W
theorem OU3 (height:h=128):D00.Afq 13826 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts NB pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact Xx base cur height pos floor
 .exact Xy base cur height pos floor
 .exact Xz base cur height pos floor
 .exact Y5 base cur height pos floor
def D0y:VY:=⟨661,4342,-4999,-2971,6551,-9999,1981,10001,1487,331⟩
private theorem Wg (l:AAj i v k r e w g a c x D h) (m:Ah5 i v k r e w g a c x D h)
 (N:h=256) (n:0<=NB) (o:8*k-4*w-34-31*i<=NB):0<=D0y.value i v k r e g c x D+0*NB:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,NB,(r -e)/2]
 obtain ⟨K,p,S,q,L,d,j,V,s,E,P,Q,M⟩:=l
 obtain ⟨C,U,W,A,t,u,B,O,T,G⟩:=m
 have hg:¬0<g:=OD C N
 suffices ans:0<=(661)*k+(4342)*r+(-4999)*e+(-2971)*g+(6551)*i+(-9999)*v+(1981)*D+(10001)*0+(1487)*c+(331)*x by
  simp only[VY.value,D0y,if_neg hg]
  exact AmP fun _J=>Aer _E 30 _J ans
 by_contra! hn
 have F:1+(661)*k+(4342)*r+(-4999)*e+(-2971)*g+(6551)*i+(-9999)*v+(1981)*D+(10001)*0+(1487)*c+(331)*x<=0:=OC hn
 obtain G|G|G:=G
 .obtain f|f:=lt_or_ge ((r-e)/2) 0
  .exact VU _E 1 f M.2 L d
  .obtain T|T|T:=T
   .obtain W|W:=W
    .exact Aer _E 31 F N P C.2 W S T G L j V E
    .exact AZY _E 0 F N K P C.2 W S T G L V E
   .exact AZY _E 1 F N K P C.2 U S T G L d E
   .obtain B|B|B|B:=B
    .obtain A|A:=A
     .exact AZY _E 2 F K P C.2 A B T.1 G L V E
     .obtain H|H:=lt_or_ge ((r-e)/2) 1
      .exact VU _E 4 H M.2 B L
      .exact AZY _E 3 F H K P M.1 C.2 A.1 A.2 S T.1 G E
    .obtain A|A:=A
     .exact AZY _E 4 F f K P M.1 C.2 A B T.1 G V E
     .exact VU _E 20 A.1 B
    .exact AZY _E 5 F P C.2 U B S T.2 G L V E
    .obtain A|A:=A
     .exact AZY _E 6 F f K P M.1 C.2 A B T.1 G V E
     .obtain H|H:=lt_or_ge ((r-e)/2) 1
      .exact VU _E 4 H M.2 A.1 L
      .exact AZY _E 7 F H K P M.1 C.2 B S T.1 G V E
 .obtain W|W:=W
  .exact AZY _E 8 F N P Q C.2 W S G L j V E
  .exact AZY _E 9 F N K P Q C.2 W S G L V E
 .obtain O|O|O|O:=O
  .exact AZY _E 10 F N K P C.2 U S O G L d E
  .exact AZY _E 11 N O G
  .obtain b|b:=lt_or_ge ((r-e)/2) 0
   .exact VU _E 1 b M.2 L d
   .obtain B|B|B|B:=B
    .obtain A|A:=A
     .exact AZY _E 12 F N K P Q C.2 U A B O L E
     .obtain H|H:=lt_or_ge ((r-e)/2) 1
      .exact VU _E 4 H M.2 B L
      .exact AZY _E 13 F N H K P Q M.1 C.2 A.1 A.2 S O E
    .obtain A|A:=A
     .exact AZY _E 14 F N b K P Q M.1 C.2 U A B O E
     .exact VU _E 20 A.1 B
    .obtain A|A:=A
     .exact AZY _E 15 F N K P Q C.2 U A B O L E
     .exact VU _E 22 A.2 B
    .obtain A|A:=A
     .exact AZY _E 16 F N b K P Q M.1 C.2 U A B O E
     .obtain H|H:=lt_or_ge ((r-e)/2) 1
      .exact VU _E 4 H M.2 A.1 L
      .exact AZY _E 13 F N H K P Q M.1 C.2 A.1 A.2 S O E
  .obtain b|b:=lt_or_ge ((r-e)/2) 0
   .exact VU _E 1 b M.2 L d
   .obtain B|B|B|B:=B
    .obtain A|A:=A
     .exact AZY _E 17 F N K Q C.2 U A B O G L E
     .obtain H|H:=lt_or_ge ((r-e)/2) 1
      .exact VU _E 4 H M.2 B L
      .exact AZY _E 18 F N H K Q M.1 C.2 A.1 A.2 S O G E
    .obtain A|A:=A
     .exact AZY _E 19 F N b K Q M.1 C.2 U A B O G E
     .exact VU _E 20 A.1 B
    .obtain A|A:=A
     .exact AZY _E 20 F N K Q C.2 U A B O G L E
     .exact VU _E 22 A.2 B
    .obtain A|A:=A
     .exact AZY _E 21 F N b K Q M.1 C.2 U A B O G E
     .obtain H|H:=lt_or_ge ((r-e)/2) 1
      .exact VU _E 4 H M.2 A.1 L
      .exact AZY _E 18 F N H K Q M.1 C.2 A.1 A.2 S O G E
private theorem Wl (C:AAj i v k r e w g a c x D h) (E:Aix i v k r e w g a c x D h)
 (A:h=256) (Q:0<=NB) (S:8*k-4*w-34-31*i<=NB):0<=D0y.value i v k r e g c x D+0*NB:=by
 obtain ⟨F,T,G,U,V,W,H,b,d,K,L,M,f⟩:=C
 obtain ⟨B,N,j,l,m,n,o,p,q,s,t,O,u,y,z,Ua⟩:=E
 have hg:0<g:=OD B A
 suffices ans:0<=(661)*k+(4342)*r+(-4999)*e+(-2971)*g+(6551)*i+(-9999)*v+(1981)*D+(10001)*e+(1487)*c+(331)*x by
  simp only[VY.value,D0y,if_pos hg]
  exact AmP fun _J=>AZY [r,e,g,k,v,i,x,c,D,0,0,NB] 22 _J ans
 by_contra! hn
 have P:1+(661)*k+(4342)*r+(-4999)*e+(-2971)*g+(6551)*i+(-9999)*v+(1981)*D+(10001)*e+(1487)*c+(331)*x<=0:=OC hn
 exact AZY [r,e,g,k,v,i,x,c,D,0,h] 23 P A F L M B N G O H K
private theorem X3 (V:AAj i v k r e w g a c x D h) (W:Ah6 i v k r e w g a c x D h)
 (C:h=256) (f:0<=NB) (j:8*k-4*w-34-31*i<=NB):0<=D0y.value i v k r e g c x D+0*NB:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,NB,0,a]
 obtain ⟨F,l,P,m,b,S,n,G,d,U,H,o,p⟩:=V
 obtain ⟨T,K,O,Q,A,q,s,t,u,y,z,L,N,Ua,B,Ub,Uc,E⟩:=W
 have hg:0<g:=OD T C
 suffices ans:0<=(661)*k+(4342)*r+(-4999)*e+(-2971)*g+(6551)*i+(-9999)*v+(1981)*D+(10001)*e+(1487)*c+(331)*x by
  simp only[VY.value,D0y,if_pos hg]
  exact AmP fun _J=>AZY _E 22 _J ans
 by_contra! hn
 have M:1+(661)*k+(4342)*r+(-4999)*e+(-2971)*g+(6551)*i+(-9999)*v+(1981)*D+(10001)*e+(1487)*c+(331)*x<=0:=OC hn
 obtain E|E|E|E:=E
 .obtain A|A|A:=A
  .obtain B|B:=B
   .exact AZY _E 24 M C F H K Q A L.1 N B S G
   .exact AZY _E 25 M C F H K Q A P L.1 N B G
  .exact AZY _E 26 C A E
  .exact AZY _E 27 M C F H K A P L.1 N E S G
 .obtain O|O:=O
  .obtain A|A|A:=A
   .obtain B|B:=B
    .exact AZY _E 24 M C F H K Q A L.1 N B S G
    .exact AZY _E 25 M C F H K Q A P L.1 N B G
   .exact AZY _E 28 C O A
   .exact AZY _E 29 M C F H K O A P L.1 N S G
  .obtain B|B:=B
   .exact AZY _E 30 M C F H K O Q L.1 B E S G
   .exact AZY _E 31 M C F H K O Q P L.1 B E G
 .exact Aa2 _E 0 M C F H T K P L.2 N E G d U
 .exact Aa2 _E 1 M C F H T K L.1 N E b G U
private theorem XX (T:AAj i v k r e w g a c x D h) (U:Ah9 i v k r e w g a c x D h)
 (B:h=256) (W:0<=NB) (b:8*k-4*w-34-31*i<=NB):0<=D0y.value i v k r e g c x D+0*NB:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,NB,0,a]
 obtain ⟨C,d,V,f,j,l,m,L,E,M,F,N,n⟩:=T
 obtain ⟨O,G,o,S,p,A,q,s,t,u,y,H,P,Q,z⟩:=U
 have hg:0<g:=OD O B
 suffices ans:0<=(661)*k+(4342)*r+(-4999)*e+(-2971)*g+(6551)*i+(-9999)*v+(1981)*D+(10001)*e+(1487)*c+(331)*x by
  simp only[VY.value,D0y,if_pos hg]
  exact AmP fun _J=>AZY _E 22 _J ans
 by_contra! hn
 have K:1+(661)*k+(4342)*r+(-4999)*e+(-2971)*g+(6551)*i+(-9999)*v+(1981)*D+(10001)*e+(1487)*c+(331)*x<=0:=OC hn
 obtain A|A|A|A:=A
 .exact Aa2 _E 2 K B C F N G S A H.1 P Q L E
 .exact Aa2 _E 3 K B C F O G A H.1 P Q L E M
 .exact Aa2 _E 4 K B C F N O G A V H.1 L E M
 .exact Aa2 _E 5 K B C F N G S A H.1 P Q E M
theorem OU1 (height:h=256):D0y.Afq 0 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts NB pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact Wg base cur height pos floor
 .exact Wl base cur height pos floor
 .exact X3 base cur height pos floor
 .exact XX base cur height pos floor
def D01:VY:=⟨1,8223,-8220,-4932,8339,-9999,3288,10001,2468,552⟩
private theorem Y6 (l:AAj i v k r e w g a c x D h) (m:Ah5 i v k r e w g a c x D h)
 (L:h=256) (b:0<=NB) (T:8*k-4*w-34-31*i<=NB):0<=D01.value i v k r e g c x D+138*NB:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,NB,(r -e)/2]
 obtain ⟨M,n,Q,o,C,U,j,V,p,F,N,d,P⟩:=l
 obtain ⟨E,f,O,A,q,s,t,S,K,B⟩:=m
 have hg:¬0<g:=OD E L
 suffices ans:0<=(1)*k+(8223)*r+(-8220)*e+(-4932)*g+(8339)*i+(-9999)*v+(3288)*D+(10001)*0+(2468)*c+(552)*x+(138)*NB by
  simp only[VY.value,D01,if_neg hg]
  exact AmP fun _J=>Aa2 _E 6 _J ans
 by_contra! hn
 have G:1+(1)*k+(8223)*r+(-8220)*e+(-4932)*g+(8339)*i+(-9999)*v+(3288)*D+(10001)*0+(2468)*c+(552)*x+(138)*NB≤0:=OC hn
 obtain B|B|B:=B
 .obtain O|O:=O
  .obtain H|H:=lt_or_ge ((r-e)/2) 0
   .exact VU _E 1 H P.2 C U
   .obtain K|K|K:=K
    .exact Aa2 _E 7 G L b N E.2 O Q K B C j V F
    .exact Aa2 _E 8 G T L M N E.2 f Q K B C U F
    .obtain A|A:=A
     .exact Aa2 _E 9 G H b M N P.1 E.2 f O A B V F
     .obtain W|W:=lt_or_ge ((r-e)/2) 1
      .exact VU _E 4 W P.2 A.1 C
      .exact Aa2 _E 10 G W b M N P.1 E.2 O Q K.2 B V F
  .obtain H|H:=lt_or_ge ((r-e)/2) 0
   .exact VU _E 1 H P.2 C U
   .obtain K|K|K:=K
    .exact Aa2 _E 11 G T L M N E.2 O Q K B C V F
    .exact Aa2 _E 8 G T L M N E.2 f Q K B C U F
    .obtain A|A:=A
     .exact Aa2 _E 12 G H b M N P.1 E.2 O A B U V F
     .obtain W|W:=lt_or_ge ((r-e)/2) 1
      .exact VU _E 4 W P.2 A.1 C
      .exact Aa2 _E 13 G W b M N P.1 E.2 A.1 A.2 Q K.1 B F
 .obtain O|O:=O
  .exact Aa2 _E 14 G L b N d E.2 O Q B C j V F
  .exact Aa2 _E 15 G T L M N d E.2 O Q B C V F
 .obtain S|S|S|S:=S
  .exact Aa2 _E 16 G T L M N E.2 f Q S B C U F
  .exact AZY _E 11 L S B
  .obtain H|H:=lt_or_ge ((r-e)/2) 0
   .exact VU _E 1 H P.2 C U
   .obtain A|A:=A
    .exact Aa2 _E 17 G T L H M N d P.1 E.2 f A S C F
    .exact Aa2 _E 18 G T L M N d E.2 A.1 A.2 Q S C F
  .obtain H|H:=lt_or_ge ((r-e)/2) 0
   .exact VU _E 1 H P.2 C U
   .obtain A|A:=A
    .exact Aa2 _E 19 G T L H M d P.1 E.2 f A S B C F
    .exact Aa2 _E 20 G T L M d E.2 A.1 A.2 Q S B C F
private theorem Y7 (C:AAj i v k r e w g a c x D h) (E:Aix i v k r e w g a c x D h)
 (A:h=256) (T:0<=NB) (F:8*k-4*w-34-31*i<=NB):0<=D01.value i v k r e g c x D+138*NB:=by
 obtain ⟨G,U,H,V,W,b,K,L,d,M,N,O,f⟩:=C
 obtain ⟨B,P,j,l,m,n,o,p,q,s,t,Q,u,y,z,Ua⟩:=E
 have hg:0<g:=OD B A
 suffices ans:0<=(1)*k+(8223)*r+(-8220)*e+(-4932)*g+(8339)*i+(-9999)*v+(3288)*D+(10001)*e+(2468)*c+(552)*x+(138)*NB by
  simp only[VY.value,D01,if_pos hg]
  exact AmP fun _J=>Aa2 [r,e,g,k,v,i,x,c,D,0,0,NB] 21 _J ans
 by_contra! hn
 have S:1+(1)*k+(8223)*r+(-8220)*e+(-4932)*g+(8339)*i+(-9999)*v+(3288)*D+(10001)*e+(2468)*c+(552)*x+(138)*NB≤0:=OC hn
 exact Aa2 [r,e,g,k,v,i,x,c,D,w,h,NB] 22 S F A G N O B P H Q K L M
private theorem YD (d:AAj i v k r e w g a c x D h) (f:Ah6 i v k r e w g a c x D h)
 (C:h=256) (P:0<=NB) (S:8*k-4*w-34-31*i<=NB):0<=D01.value i v k r e g c x D+138*NB:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,NB,0,a]
 obtain ⟨N,l,T,m,W,U,n,F,j,b,G,o,p⟩:=d
 obtain ⟨V,H,E,Q,A,q,s,t,u,y,z,K,O,Ua,B,Ub,Uc,L⟩:=f
 have hg:0<g:=OD V C
 suffices ans:0<=(1)*k+(8223)*r+(-8220)*e+(-4932)*g+(8339)*i+(-9999)*v+(3288)*D+(10001)*e+(2468)*c+(552)*x+(138)*NB by
  simp only[VY.value,D01,if_pos hg]
  exact AmP fun _J=>Aa2 _E 21 _J ans
 by_contra! hn
 have M:1+(1)*k+(8223)*r+(-8220)*e+(-4932)*g+(8339)*i+(-9999)*v+(3288)*D+(10001)*e+(2468)*c+(552)*x+(138)*NB≤0:=OC hn
 obtain L|L|L|L:=L
 .obtain A|A|A:=A
  .obtain B|B:=B
   .exact Aa2 _E 23 M C P N G H Q A K.1 O B U F
   .exact Aa2 _E 24 M C P N G H Q A K.1 O B W F
  .exact AZY _E 26 C A L
  .exact Aa2 _E 25 M S C N G H A T K.1 O L U F
 .obtain B|B:=B
  .obtain E|E:=E
   .obtain A|A|A:=A
    .exact Aa2 _E 23 M C P N G H Q A K.1 O B U F
    .exact AZY _E 28 C E A
    .exact Aa2 _E 26 M S C P G H E A K.1 O B U F
   .exact Aa2 _E 27 M P N G H E Q K.1 B L U F
  .obtain E|E:=E
   .obtain A|A|A:=A
    .exact Aa2 _E 28 M C P N G H Q A T K.1 O B F
    .exact AZY _E 28 C E A
    .exact Aa2 _E 29 M S C N G H E A T K.1 O B F
   .exact Aa2 _E 30 M P N G H E Q K.1 B L W F
 .exact Aa2 _E 31 M S C P G V H T K.2 O L F j b
 .exact Adk _E 0 M S C N G V H T K.1 O L F b
private theorem YE (V:AAj i v k r e w g a c x D h) (W:Ah9 i v k r e w g a c x D h)
 (B:h=256) (H:0<=NB) (b:8*k-4*w-34-31*i<=NB):0<=D01.value i v k r e g c x D+138*NB:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,NB,0,a]
 obtain ⟨K,f,T,d,j,l,m,L,C,M,E,N,n⟩:=V
 obtain ⟨O,P,o,U,p,A,q,s,t,u,y,F,Q,S,z⟩:=W
 have hg:0<g:=OD O B
 suffices ans:0<=(1)*k+(8223)*r+(-8220)*e+(-4932)*g+(8339)*i+(-9999)*v+(3288)*D+(10001)*e+(2468)*c+(552)*x+(138)*NB by
  simp only[VY.value,D01,if_pos hg]
  exact AmP fun _J=>Aa2 _E 21 _J ans
 by_contra! hn
 have G:1+(1)*k+(8223)*r+(-8220)*e+(-4932)*g+(8339)*i+(-9999)*v+(3288)*D+(10001)*e+(2468)*c+(552)*x+(138)*NB≤0:=OC hn
 obtain A|A|A|A:=A
 .exact Adk _E 1 G B H K E N P U A F.1 Q S L C
 .exact Adk _E 2 G B H K E O P A F.1 Q S L C M
 .exact Adk _E 3 G B H K E N O P A T F.1 L C M
 .exact Adk _E 4 G b B E N U A T F.1 Q S d C M
theorem OU4 (height:h=256):D01.Afq 138 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts NB pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact Y6 base cur height pos floor
 .exact Y7 base cur height pos floor
 .exact YD base cur height pos floor
 .exact YE base cur height pos floor
def D02:VY:=⟨1,821296,-821293,-492088,749795,-999999,328144,1,246109,54996⟩
private theorem YN (m:AAj i v k r e w g a c x D h) (n:Ah5 i v k r e w g a c x D h)
 (G:256<=h) (j:0<=NB) (P:8*k-4*w-34-31*i<=NB):0<=D02.value i v k r e g c x D+13749*NB:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,NB,(r -e)/2]
 obtain ⟨L,o,T,p,H,b,l,d,q,C,O,V,Q⟩:=m
 obtain ⟨B,W,U,A,s,t,K,M,S,E⟩:=n
 have hg:¬0<g:=OD B G
 suffices ans:0<=(1)*k+(821296)*r+(-821293)*e+(-492088)*g+(749795)*i+(-999999)*v+(328144)*D+(1)*0+(246109)*c+(54996)*x+(13749)*NB by
  simp only[VY.value,D02,if_neg hg]
  exact AmP fun _J=>Adk _E 5 _J ans
 by_contra! hn
 have F:1+(1)*k+(821296)*r+(-821293)*e+(-492088)*g+(749795)*i+(-999999)*v+(328144)*D+(1)*0+(246109)*c+(54996)*x+(13749)*NB≤0:=OC hn
 obtain E|E|E:=E
 .obtain U|U:=U
  .obtain N|N:=lt_or_ge ((r-e)/2) 0
   .exact VU _E 1 N Q.2 H b
   .obtain S|S|S:=S
    .exact Adk _E 6 F G j O B.2 U T S E H l d C
    .exact Adk _E 7 F P G L O B.2 W T S E H b C
    .obtain A|A:=A
     .exact Adk _E 8 F N j L O Q.1 B.2 U A E b d C
     .obtain f|f:=lt_or_ge ((r-e)/2) 1
      .exact VU _E 4 f Q.2 A.1 H
      .exact Adk _E 9 F f j L O Q.1 B.2 U T S.2 E d C
  .obtain N|N:=lt_or_ge ((r-e)/2) 0
   .exact VU _E 1 N Q.2 H b
   .obtain S|S|S:=S
    .exact Adk _E 10 F P G L O B.2 U T S E H d C
    .exact Adk _E 7 F P G L O B.2 W T S E H b C
    .obtain A|A:=A
     .exact Adk _E 11 F N j L O Q.1 B.2 U A E b d C
     .obtain f|f:=lt_or_ge ((r-e)/2) 1
      .exact VU _E 4 f Q.2 A.1 H
      .exact Adk _E 12 F f j L O Q.1 B.2 A.1 A.2 T S.1 E C
 .obtain U|U:=U
  .exact Adk _E 13 F G j O V B.2 U T E H l d C
  .exact Adk _E 14 F P G L O V B.2 U T E H d C
 .obtain M|M|M|M:=M
  .exact Adk _E 15 F P G L O B.2 W T M E H b C
  .exact Adk _E 16 G M E
  .obtain N|N:=lt_or_ge ((r-e)/2) 0
   .exact VU _E 1 N Q.2 H b
   .obtain A|A:=A
    .obtain K|K|K|K:=K
     .exact Adk _E 17 F P G L O V B.2 W A K M H C
     .exact Adk _E 18 F P G N L O V Q.1 B.2 W A K M C
     .exact Adk _E 19 F P G O V B.2 W A K T M H C
     .exact Adk _E 20 F P G N L O V Q.1 B.2 W A K M C
    .exact Adk _E 21 F P G L O V B.2 A.1 A.2 T M H C
  .obtain N|N:=lt_or_ge ((r-e)/2) 0
   .exact VU _E 1 N Q.2 H b
   .obtain A|A:=A
    .obtain K|K|K|K:=K
     .exact Adk _E 22 F P G L V B.2 W A K M E H C
     .exact Adk _E 23 F P G N L V Q.1 B.2 W A K M E C
     .exact Adk _E 24 F P G V B.2 W A K T M E H C
     .exact Adk _E 25 F P G N L V Q.1 B.2 W A K M E C
    .exact Adk _E 26 F P G L V B.2 A.1 A.2 T M E H C
private theorem YT (C:AAj i v k r e w g a c x D h) (E:Aix i v k r e w g a c x D h)
 (A:256<=h) (T:0<=NB) (F:8*k-4*w-34-31*i<=NB):0<=D02.value i v k r e g c x D+13749*NB:=by
 obtain ⟨G,U,H,V,K,W,L,M,b,N,O,P,d⟩:=C
 obtain ⟨B,f,j,l,m,n,o,p,q,s,t,Q,u,y,z,Ua⟩:=E
 have hg:0<g:=OD B A
 suffices ans:0<=(1)*k+(821296)*r+(-821293)*e+(-492088)*g+(749795)*i+(-999999)*v+(328144)*D+(1)*e+(246109)*c+(54996)*x+(13749)*NB by
  simp only[VY.value,D02,if_pos hg]
  exact AmP fun _J=>Adk [r,e,g,k,v,i,x,c,D,0,0,NB] 27 _J ans
 by_contra! hn
 have S:1+(1)*k+(821296)*r+(-821293)*e+(-492088)*g+(749795)*i+(-999999)*v+(328144)*D+(1)*e+(246109)*c+(54996)*x+(13749)*NB≤0:=OC hn
 exact Adk [r,e,g,k,v,i,x,c,D,w,h,NB] 28 S F A G O P B H Q K L M N
private theorem YY (m:AAj i v k r e w g a c x D h) (n:Ah6 i v k r e w g a c x D h)
 (B:256<=h) (O:0<=NB) (V:8*k-4*w-34-31*i<=NB):0<=D02.value i v k r e g c x D+13749*NB:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,NB,(r -e)/2,a]
 obtain ⟨P,p,Q,q,E,b,s,F,o,l,G,t,S⟩:=m
 obtain ⟨f,j,H,U,A,u,y,z,Ua,Ub,Uc,K,N,W,C,Ud,Ue,M⟩:=n
 have hg:0<g:=OD f B
 suffices ans:0<=(1)*k+(821296)*r+(-821293)*e+(-492088)*g+(749795)*i+(-999999)*v+(328144)*D+(1)*e+(246109)*c+(54996)*x+(13749)*NB by
  simp only[VY.value,D02,if_pos hg]
  exact AmP fun _J=>Adk _E 27 _J ans
 by_contra! hn
 have L:1+(1)*k+(821296)*r+(-821293)*e+(-492088)*g+(749795)*i+(-999999)*v+(328144)*D+(1)*e+(246109)*c+(54996)*x+(13749)*NB≤0:=OC hn
 obtain M|M|M|M:=M
 .obtain A|A|A:=A
  .obtain W|W:=W
   .obtain T|T:=lt_or_ge ((r-e)/2) 0
    .exact VU _E 1 T S.2 E b
    .obtain C|C:=C
     .exact Adk _E 29 L B T O P G S.1 U A K.1 N W C F
     .exact Adk _E 30 L B O P G U A Q K.1 W C E F
   .exact Adk _E 31 L V B P G U A Q K.1 N W E F
  .exact AvG _E 0 B A M
  .exact AvG _E 1 L V B P G A Q K.1 N M E b F
 .obtain d|d:=lt_or_ge ((r-e)/2) 0
  .exact VU _E 1 d S.2 E b
  .obtain C|C:=C
   .obtain H|H:=H
    .obtain A|A|A:=A
     .exact AvG _E 2 L B d O P G S.1 U A K.1 N C E F
     .exact AvG _E 3 B H A
     .exact AvG _E 4 L V B O G H A K.1 N C E b F
    .exact AvG _E 5 L B d O P G S.1 H U K.1 C M b F
   .obtain T|T:=lt_or_ge ((r-e)/2) 1
    .exact VU _E 4 T S.2 C E
    .obtain H|H:=H
     .obtain A|A|A:=A
      .exact AvG _E 6 L B T O P G S.1 U A Q K.1 N E F
      .exact AvG _E 3 B H A
      .exact AvG _E 7 L V B G j H A Q K.1 N C E F
     .exact AvG _E 8 L B T O P G S.1 j H U Q K.1 M F
 .exact AvG _E 9 L V B O G f Q K.2 N M E F o l
 .exact AvG _E 10 L V B G f j Q K.1 N M E F l
private theorem YZ (Ui:AAj i v k r e w g a c x D h) (Uj:Ah9 i v k r e w g a c x D h)
 (T:256<=h) (H:0<=NB) (V:8*k-4*w-34-31*i<=NB):0<=D02.value i v k r e g c x D+13749*NB:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,NB,(r -e)/2,a]
 obtain ⟨Q,W,S,Ul,C,Um,Un,O,E,K,F,L,N⟩:=Ui
 obtain ⟨M,Uk,Uo,j,Up,A,Uq,Ur,Us,Ut,U,B,b,d,P⟩:=Uj
 have hg:0<g:=OD M T
 suffices ans:0<=(1)*k+(821296)*r+(-821293)*e+(-492088)*g+(749795)*i+(-999999)*v+(328144)*D+(1)*e+(246109)*c+(54996)*x+(13749)*NB by
  simp only[VY.value,D02,if_pos hg]
  exact AmP fun _J=>Adk _E 27 _J ans
 by_contra! hn
 have G:1+(1)*k+(821296)*r+(-821293)*e+(-492088)*g+(749795)*i+(-999999)*v+(328144)*D+(1)*e+(246109)*c+(54996)*x+(13749)*NB≤0:=OC hn
 obtain A|A|A|A:=A
 .exact AvG _E 11 G V T H F L j A B.1 b d C O E
 .exact AvG _E 12 G V T H F M A B.1 b d C O E K
 .obtain f|f:=lt_or_ge ((r-e)/2) 358
  .exact AvG _E 13 T f W N.2 M A S B.1 C O E
  .obtain Uh|Uh:=lt_or_ge e 1
   .exact AvG _E 14 G T Uh H Q F L M Uk A B.1 O E K
   .obtain U|U|U|U:=U
    .exact AvG _E 15 G V T H F L j A S U B.1 C O E
    .exact AvG _E 16 G V f H F N.1 U B.1 b d C O E K
    .exact AvG _E 17 G V T H F L M S U B.1 C O E K
    .obtain P|P:=P
     .obtain l|l:=lt_or_ge k 666
      .exact AvG _E 18 G f l H W F L N.1 M S B.1 C O E K
      .obtain m|m:=lt_or_ge ((r-e)/2) 359
       .exact AvG _E 19 G l m H Q F L N.2 M A B.1 P C E K
       .obtain n|n:=lt_or_ge k 668
        .exact AvG _E 20 G m n H F L N.1 M A S B.1 C O E K
        .obtain o|o:=lt_or_ge ((r-e)/2) 360
         .exact AvG _E 21 G n o H Q F L N.2 M A B.1 P C E K
         .obtain p|p:=lt_or_ge k 670
          .exact AvG _E 22 G p o H F L N.1 M A B.1 P C O E K
          .obtain q|q:=lt_or_ge ((r-e)/2) 361
           .exact AvG _E 23 G p q H Q F L N.2 M A B.1 P C E K
           .obtain s|s:=lt_or_ge k 672
            .exact AvG _E 24 G q s H F L N.1 M A B.1 P C O E K
            .obtain t|t:=lt_or_ge ((r-e)/2) 362
             .exact AvG _E 25 G s t H Q F L N.2 M A B.1 P C E K
             .obtain u|u:=lt_or_ge k 674
              .exact AvG _E 26 G t u H F L N.1 M A B.1 P C O E K
              .obtain y|y:=lt_or_ge ((r-e)/2) 363
               .exact AvG _E 27 G u y H Q F L N.2 M A B.1 P C E K
               .obtain z|z:=lt_or_ge k 676
                .exact AvG _E 28 G y z H F L N.1 M A B.1 P C O E K
                .obtain Ua|Ua:=lt_or_ge ((r-e)/2) 364
                 .exact AvG _E 29 G z Ua H Q F L N.2 M A B.1 P C E K
                 .obtain Ub|Ub:=lt_or_ge k 677
                  .exact AvG _E 30 G Ua Ub H W F L N.1 M S B.1 C O E K
                  .obtain Uc|Uc:=lt_or_ge ((r-e)/2) 365
                   .exact AvG _E 31 G Ub Uc H Q F L N.2 M A B.1 P C E K
                   .obtain Ud|Ud:=lt_or_ge k 679
                    .exact Aqd _E 0 G Uc Ud H W F L N.1 M S B.1 C O E K
                    .obtain Ue|Ue:=lt_or_ge ((r-e)/2) 366
                     .exact Aqd _E 1 G Ud Ue H Q F L N.2 M A B.1 P C E K
                     .obtain Uf|Uf:=lt_or_ge k 681
                      .exact Aqd _E 2 G Ue Uf H F L N.1 M A S B.1 C O E K
                      .obtain Ug|Ug:=lt_or_ge ((r-e)/2) 367
                       .exact Aqd _E 3 G Uf Ug H Q F L N.2 M A B.1 P C E K
                       .exact Aqd _E 4 G Ug H Q F L N.1 M A B.1 P C O E K
     .exact Aqd _E 5 G T H Q F L M A S B.1 P.1 C O K
 .exact Aqd _E 6 G V T F L j A S B.1 b d C E K
theorem OU5 (height:256<=h):D02.Afq 13749 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts NB pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact YN base cur height pos floor
 .exact YT base cur height pos floor
 .exact YY base cur height pos floor
 .exact YZ base cur height pos floor
def D03:VY:=⟨657,4349,-4999,-2919,658,-9999,1947,1,1461,329⟩
private theorem Yd (l:AAj i v k r e w g a c x D h) (m:Ah5 i v k r e w g a c x D h)
 (M:h=32) (o:0<=NB) (p:8*k-4*w-34-31*i<=NB):0<=D03.value i v k r e g c x D+0*NB:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,NB,(r -e)/2]
 obtain ⟨N,n,Q,q,L,f,j,U,s,E,P,S,K⟩:=l
 obtain ⟨C,V,W,A,t,u,B,O,T,G⟩:=m
 have hg:¬0<g:=OD C M
 suffices ans:0<=(657)*k+(4349)*r+(-4999)*e+(-2919)*g+(658)*i+(-9999)*v+(1947)*D+(1)*0+(1461)*c+(329)*x by
  simp only[VY.value,D03,if_neg hg]
  exact AmP fun _J=>Aqd _E 7 _J ans
 by_contra! hn
 have F:1+(657)*k+(4349)*r+(-4999)*e+(-2919)*g+(658)*i+(-9999)*v+(1947)*D+(1)*0+(1461)*c+(329)*x<=0:=OC hn
 obtain G|G|G:=G
 .obtain d|d:=lt_or_ge ((r-e)/2) 0
  .exact VU _E 1 d K.2 L f
  .obtain T|T|T:=T
   .obtain W|W:=W
    .exact Aqd _E 8 F M P C.2 W Q T G L j U E
    .exact Aqd _E 9 F M N P C.2 W Q T G L U E
   .exact Aqd _E 10 F M d N P K.1 C.2 V Q T G L E
   .obtain B|B|B|B:=B
    .obtain A|A:=A
     .exact Aqd _E 11 F N P C.2 A B T.1 G L U E
     .obtain H|H:=lt_or_ge ((r-e)/2) 1
      .exact VU _E 4 H K.2 B L
      .exact Aqd _E 12 F H N P K.1 C.2 A.1 A.2 Q T.1 G E
    .obtain A|A:=A
     .exact Aqd _E 13 F d N P K.1 C.2 A B T.1 G U E
     .exact VU _E 20 A.1 B
    .exact Aqd _E 14 F n P C.2 B Q T.2 G L U E
    .obtain A|A:=A
     .exact Aqd _E 15 F d N P K.1 C.2 A B T.1 G U E
     .obtain H|H:=lt_or_ge ((r-e)/2) 1
      .exact VU _E 4 H K.2 A.1 L
      .exact Aqd _E 16 F H N P K.1 C.2 B Q T.1 G U E
 .obtain W|W:=W
  .exact Aqd _E 17 F M P S C.2 W Q G L j U E
  .exact Aqd _E 18 F M N P S C.2 W Q G L U E
 .obtain O|O|O|O:=O
  .exact Aqd _E 19 F M N P C.2 V Q O G L f E
  .exact AOc _E 10 M O G
  .obtain b|b:=lt_or_ge ((r-e)/2) 0
   .exact VU _E 1 b K.2 L f
   .obtain B|B|B|B:=B
    .obtain A|A:=A
     .exact Aqd _E 20 F M N P S C.2 V A B O L E
     .obtain H|H:=lt_or_ge ((r-e)/2) 1
      .exact VU _E 4 H K.2 B L
      .exact Aqd _E 21 F M H N P S K.1 C.2 A.1 A.2 Q O E
    .obtain A|A:=A
     .exact Aqd _E 22 F M b N P S K.1 C.2 V A B O E
     .exact VU _E 20 A.1 B
    .obtain A|A:=A
     .exact Aqd _E 23 F M P S C.2 V A B Q O L E
     .exact VU _E 22 A.2 B
    .obtain A|A:=A
     .exact Aqd _E 24 F M b N P S K.1 C.2 V A B O E
     .obtain H|H:=lt_or_ge ((r-e)/2) 1
      .exact VU _E 4 H K.2 A.1 L
      .exact Aqd _E 21 F M H N P S K.1 C.2 A.1 A.2 Q O E
  .obtain b|b:=lt_or_ge ((r-e)/2) 0
   .exact VU _E 1 b K.2 L f
   .obtain B|B|B|B:=B
    .obtain A|A:=A
     .exact Aqd _E 25 F M N S C.2 V A B O G L E
     .obtain H|H:=lt_or_ge ((r-e)/2) 1
      .exact VU _E 4 H K.2 B L
      .exact Aqd _E 26 F M H N S K.1 C.2 A.1 A.2 Q O G E
    .obtain A|A:=A
     .exact Aqd _E 27 F M b N S K.1 C.2 V A B O G E
     .exact VU _E 20 A.1 B
    .obtain A|A:=A
     .exact Aqd _E 28 F M S C.2 V A B Q O G L E
     .exact VU _E 22 A.2 B
    .obtain A|A:=A
     .exact Aqd _E 29 F M b N S K.1 C.2 V A B O G E
     .obtain H|H:=lt_or_ge ((r-e)/2) 1
      .exact VU _E 4 H K.2 A.1 L
      .exact Aqd _E 26 F M H N S K.1 C.2 A.1 A.2 Q O G E
private theorem Yn (C:AAj i v k r e w g a c x D h) (E:Aix i v k r e w g a c x D h)
 (A:h=32) (Q:0<=NB) (S:8*k-4*w-34-31*i<=NB):0<=D03.value i v k r e g c x D+0*NB:=by
 obtain ⟨F,T,G,U,H,V,K,W,b,L,M,N,d⟩:=C
 obtain ⟨B,f,j,l,m,n,o,p,q,s,t,O,u,y,z,Ua⟩:=E
 have hg:0<g:=OD B A
 suffices ans:0<=(657)*k+(4349)*r+(-4999)*e+(-2919)*g+(658)*i+(-9999)*v+(1947)*D+(1)*e+(1461)*c+(329)*x by
  simp only[VY.value,D03,if_pos hg]
  exact AmP fun _J=>Aqd [r,e,g,k,v,i,x,c,D,0,0,NB] 30 _J ans
 by_contra! hn
 have P:1+(657)*k+(4349)*r+(-4999)*e+(-2919)*g+(658)*i+(-9999)*v+(1947)*D+(1)*e+(1461)*c+(329)*x<=0:=OC hn
 exact Aqd [r,e,g,k,v,i,x,c,D,0,h] 31 P A F M N B G O H K L
private theorem Yt (p:AAj i v k r e w g a c x D h) (q:Ah6 i v k r e w g a c x D h)
 (B:h=32) (u:0<=NB) (y:8*k-4*w-34-31*i<=NB):0<=D03.value i v k r e g c x D+0*NB:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,NB,(r -e)/2,a]
 obtain ⟨V,s,N,z,C,j,Ua,L,t,o,G,Ub,P⟩:=p
 obtain ⟨l,d,E,O,A,Uc,Ud,Ue,Uf,Ug,Uh,M,T,K,F,Ui,Uj,Q⟩:=q
 have hg:0<g:=OD l B
 suffices ans:0<=(657)*k+(4349)*r+(-4999)*e+(-2919)*g+(658)*i+(-9999)*v+(1947)*D+(1)*e+(1461)*c+(329)*x by
  simp only[VY.value,D03,if_pos hg]
  exact AmP fun _J=>Aqd _E 30 _J ans
 by_contra! hn
 have H:1+(657)*k+(4349)*r+(-4999)*e+(-2919)*g+(658)*i+(-9999)*v+(1947)*D+(1)*e+(1461)*c+(329)*x<=0:=OC hn
 obtain Q|Q|Q|Q:=Q
 .obtain A|A|A:=A
  .obtain K|K:=K
   .obtain m|m:=lt_or_ge ((r-e)/2) 0
    .exact VU _E 1 m P.2 C j
    .obtain F|F:=F
     .exact A0P _E 0 H B m V G P.1 O A M.1 K F C L
     .obtain S|S:=lt_or_ge ((r-e)/2) 1
      .exact VU _E 4 S P.2 F C
      .exact A0P _E 1 H B S V G P.1 O A N M.1 K C L
   .exact A0P _E 2 H B G d O A N M.1 T K C L
  .exact AOc _E 25 B A Q
  .exact A0P _E 3 H B V G A N M.1 T Q C j L
 .obtain W|W:=lt_or_ge ((r-e)/2) 0
  .exact VU _E 1 W P.2 C j
  .obtain U|U:=lt_or_ge k 1
   .obtain E|E:=E
    .obtain A|A|A:=A
     .obtain K|K:=K
      .obtain F|F:=F
       .exact A0P _E 4 H B W U G P.1 O A M.1 K F C L
       .exact A0P _E 5 H B U G O A N M.1 K F C L
      .exact A0P _E 6 H B U G O A N M.1 T K C L
     .exact AOc _E 27 B E A
     .exact A0P _E 7 H B U G E A N M.1 T C j L
    .obtain F|F:=F
     .obtain S|S:=lt_or_ge i 1
      .exact A0P _E 8 H B W U S G P.1 E O M.1 F Q L
      .obtain b|b:=lt_or_ge e 1
       .exact A0P _E 9 H B S b G E O M.1 F Q j L
       .obtain n|n:=lt_or_ge k 0
        .exact A0P _E 10 W b n s P.1 N M.1 L
        .exact A0P _E 11 H B W S n G P.1 E O F Q C
     .exact A0P _E 12 H B U G E O N M.1 F Q C L
   .obtain F|F:=F
    .obtain E|E:=E
     .obtain A|A|A:=A
      .obtain K|K:=K
       .exact A0P _E 13 H B W U V G P.1 O A K F C
       .exact A0P _E 14 H B G O A N M.1 T K F C L
      .exact AOc _E 27 B E A
      .exact A0P _E 15 H B U G E A N T F C j
     .exact A0P _E 16 H B W U V G P.1 E O F Q C
    .obtain f|f:=lt_or_ge ((r-e)/2) 1
     .exact VU _E 4 f P.2 F C
     .obtain S|S:=lt_or_ge v 1
      .obtain E|E:=E
       .obtain A|A|A:=A
        .exact A0P _E 17 H B U f S G P.1 O A N T C
        .exact AOc _E 27 B E A
        .exact A0P _E 18 H B U S G E A N T F C
       .exact A0P _E 19 H B f S V G P.1 E O M.1 Q C L
      .obtain b|b:=lt_or_ge k 3
       .exact A0P _E 20 f S b P.1 d N M.1 L
       .obtain E|E:=E
        .obtain A|A|A:=A
         .obtain K|K:=K
          .exact A0P _E 21 H B f b V G P.1 d O A K C
          .exact A0P _E 2 H B G d O A N M.1 T K C L
         .exact AOc _E 27 B E A
         .exact A0P _E 22 H B G d E A N M.1 T F C L
        .exact A0P _E 23 H B f b V G P.1 E O N Q C
 .exact A0P _E 24 H B G l d N M.2 T Q C L t o
 .exact A0P _E 25 H B G l d N M.1 T Q C L o
private theorem Yz (V:AAj i v k r e w g a c x D h) (W:Ah9 i v k r e w g a c x D h)
 (B:h=32) (b:0<=NB) (d:8*k-4*w-34-31*i<=NB):0<=D03.value i v k r e g c x D+0*NB:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,NB,0,a]
 obtain ⟨S,f,C,j,E,l,m,L,M,N,F,O,n⟩:=V
 obtain ⟨P,T,o,U,p,A,q,s,t,u,y,G,Q,z,H⟩:=W
 have hg:0<g:=OD P B
 suffices ans:0<=(657)*k+(4349)*r+(-4999)*e+(-2919)*g+(658)*i+(-9999)*v+(1947)*D+(1)*e+(1461)*c+(329)*x by
  simp only[VY.value,D03,if_pos hg]
  exact AmP fun _J=>Aqd _E 30 _J ans
 by_contra! hn
 have K:1+(657)*k+(4349)*r+(-4999)*e+(-2919)*g+(658)*i+(-9999)*v+(1947)*D+(1)*e+(1461)*c+(329)*x<=0:=OC hn
 obtain A|A|A|A:=A
 .exact A0P _E 26 K B F O T U A C G.1 Q E L M
 .exact A0P _E 27 K B F P T A C G.1 Q E L M N
 .obtain H|H:=H
  .exact A0P _E 28 K B F O P A C G.1 H E L M N
  .exact A0P _E 29 K B S F O P A C G.1 H.1 E L N
 .exact A0P _E 30 K B S F O U A C G.1 Q E M N
theorem OU6 (height:h=32):D03.Afq 0 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts NB pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact Yd base cur height pos floor
 .exact Yn base cur height pos floor
 .exact Yt base cur height pos floor
 .exact Yz base cur height pos floor
def D04:VY:=⟨1320,8686,-9999,-5906,1321,-9999,3938,1,2954,661⟩
private theorem Z2 (j:AAj i v k r e w g a c x D h) (l:Ah5 i v k r e w g a c x D h)
 (H:h=64) (n:0<=NB) (o:8*k-4*w-34-31*i<=NB):0<=D04.value i v k r e g c x D+0*NB:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,NB,(r -e)/2]
 obtain ⟨M,m,O,p,K,b,f,U,q,E,N,P,V⟩:=j
 obtain ⟨C,S,T,A,s,t,B,L,Q,G⟩:=l
 have hg:¬0<g:=OD C H
 suffices ans:0<=(1320)*k+(8686)*r+(-9999)*e+(-5906)*g+(1321)*i+(-9999)*v+(3938)*D+(1)*0+(2954)*c+(661)*x by
  simp only[VY.value,D04,if_neg hg]
  exact AmP fun _J=>A0P _E 31 _J ans
 by_contra! hn
 have F:1+(1320)*k+(8686)*r+(-9999)*e+(-5906)*g+(1321)*i+(-9999)*v+(3938)*D+(1)*0+(2954)*c+(661)*x<=0:=OC hn
 obtain G|G|G:=G
 .obtain d|d:=lt_or_ge ((r-e)/2) 0
  .exact VU _E 1 d V.2 K b
  .obtain Q|Q|Q:=Q
   .obtain T|T:=T
    .exact ArQ _E 0 F H N C.2 T O Q G K f U E
    .exact ArQ _E 1 F H M N C.2 T O Q G K U E
   .exact ArQ _E 2 F H M N C.2 S O Q G K b E
   .obtain B|B|B|B:=B
    .exact ArQ _E 3 F M N C.2 B O Q.1 G K U E
    .obtain A|A:=A
     .exact ArQ _E 4 F d M N V.1 C.2 A B Q.1 G U E
     .exact VU _E 20 A.1 B
    .exact ArQ _E 5 F m N C.2 B O Q.2 G K U E
    .obtain A|A:=A
     .exact ArQ _E 6 F d M N V.1 C.2 A B Q.1 G U E
     .exact ArQ _E 7 F M N C.2 A.1 A.2 O Q.1 G K E
 .obtain T|T:=T
  .exact ArQ _E 8 F H N P C.2 T O G K f U E
  .exact ArQ _E 9 F H M N P C.2 T O G K U E
 .obtain L|L|L|L:=L
  .exact ArQ _E 10 F H M N C.2 S O L G K b E
  .exact APV _E 1 H L G
  .obtain W|W:=lt_or_ge ((r-e)/2) 0
   .exact VU _E 1 W V.2 K b
   .obtain B|B|B|B:=B
    .obtain A|A:=A
     .exact ArQ _E 11 F H M N P C.2 S A B L K E
     .exact ArQ _E 12 F H M N P C.2 A.1 A.2 O L K E
    .obtain A|A:=A
     .exact ArQ _E 13 F H W M N P V.1 C.2 S A B L E
     .exact VU _E 20 A.1 B
    .obtain A|A:=A
     .exact ArQ _E 14 F H N P C.2 S A B O L K E
     .exact VU _E 22 A.2 B
    .obtain A|A:=A
     .exact ArQ _E 15 F H W M N P V.1 C.2 S A B L E
     .exact ArQ _E 12 F H M N P C.2 A.1 A.2 O L K E
  .obtain W|W:=lt_or_ge ((r-e)/2) 0
   .exact VU _E 1 W V.2 K b
   .obtain B|B|B|B:=B
    .obtain A|A:=A
     .exact ArQ _E 16 F H M P C.2 S A B L G K E
     .exact ArQ _E 17 F H M P C.2 A.1 A.2 O L G K E
    .obtain A|A:=A
     .exact ArQ _E 18 F H W M P V.1 C.2 S A B L G E
     .exact VU _E 20 A.1 B
    .obtain A|A:=A
     .exact ArQ _E 19 F H P C.2 S A B O L G K E
     .exact VU _E 22 A.2 B
    .obtain A|A:=A
     .exact ArQ _E 20 F H W M P V.1 C.2 S A B L G E
     .exact ArQ _E 17 F H M P C.2 A.1 A.2 O L G K E
private theorem Z3 (C:AAj i v k r e w g a c x D h) (E:Aix i v k r e w g a c x D h)
 (A:h=64) (Q:0<=NB) (S:8*k-4*w-34-31*i<=NB):0<=D04.value i v k r e g c x D+0*NB:=by
 obtain ⟨F,T,G,U,H,V,K,W,b,L,M,N,d⟩:=C
 obtain ⟨B,f,j,l,m,n,o,p,q,s,t,O,u,y,z,Ua⟩:=E
 have hg:0<g:=OD B A
 suffices ans:0<=(1320)*k+(8686)*r+(-9999)*e+(-5906)*g+(1321)*i+(-9999)*v+(3938)*D+(1)*e+(2954)*c+(661)*x by
  simp only[VY.value,D04,if_pos hg]
  exact AmP fun _J=>ArQ [r,e,g,k,v,i,x,c,D,0,0,NB] 21 _J ans
 by_contra! hn
 have P:1+(1320)*k+(8686)*r+(-9999)*e+(-5906)*g+(1321)*i+(-9999)*v+(3938)*D+(1)*e+(2954)*c+(661)*x<=0:=OC hn
 exact ArQ [r,e,g,k,v,i,x,c,D,0,h] 22 P A F M N B G O H K L
private theorem Z5 (o:AAj i v k r e w g a c x D h) (p:Ah6 i v k r e w g a c x D h)
 (C:h=64) (t:0<=NB) (u:8*k-4*w-34-31*i<=NB):0<=D04.value i v k r e g c x D+0*NB:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,NB,(r -e)/2,a]
 obtain ⟨T,b,P,y,E,W,z,H,q,n,F,Ua,Q⟩:=o
 obtain ⟨f,s,M,N,A,Ub,Uc,Ud,Ue,Uf,Ug,K,U,L,B,Uh,Ui,O⟩:=p
 have hg:0<g:=OD f C
 suffices ans:0<=(1320)*k+(8686)*r+(-9999)*e+(-5906)*g+(1321)*i+(-9999)*v+(3938)*D+(1)*e+(2954)*c+(661)*x by
  simp only[VY.value,D04,if_pos hg]
  exact AmP fun _J=>ArQ _E 21 _J ans
 by_contra! hn
 have G:1+(1320)*k+(8686)*r+(-9999)*e+(-5906)*g+(1321)*i+(-9999)*v+(3938)*D+(1)*e+(2954)*c+(661)*x<=0:=OC hn
 obtain O|O|O|O:=O
 .obtain A|A|A:=A
  .obtain L|L:=L
   .obtain j|j:=lt_or_ge ((r-e)/2) 0
    .exact VU _E 1 j Q.2 E W
    .obtain B|B:=B
     .exact ArQ _E 23 G C j T F Q.1 N A K.1 L B E H
     .exact ArQ _E 24 G C T F N A P K.1 L B E H
   .exact ArQ _E 25 G C b F N A P K.1 U L E H
  .exact APV _E 14 C A O
  .exact ArQ _E 26 G C T F A P K.1 U O E W H
 .obtain V|V:=lt_or_ge ((r-e)/2) 0
  .exact VU _E 1 V Q.2 E W
  .obtain S|S:=lt_or_ge k 1
   .obtain M|M:=M
    .obtain A|A|A:=A
     .obtain L|L:=L
      .obtain B|B:=B
       .exact ArQ _E 27 G C V S F Q.1 N A K.1 L B E H
       .exact ArQ _E 28 G C S F N A P K.1 L B E H
      .exact ArQ _E 25 G C b F N A P K.1 U L E H
     .exact APV _E 16 C M A
     .exact ArQ _E 29 G C S F M A P K.1 U E W H
    .obtain B|B:=B
     .obtain d|d:=lt_or_ge i 1
      .exact ArQ _E 30 G C V S d F Q.1 M N K.1 B O H
      .obtain l|l:=lt_or_ge e 1
       .exact ArQ _E 31 G C d l F M N K.1 B O W H
       .obtain m|m:=lt_or_ge k 0
        .exact A0P _E 10 V l m b Q.1 P K.1 H
        .exact Avl _E 0 G C V d m F Q.1 M N B O E
     .exact Avl _E 1 G C S F M N P K.1 B O E H
   .obtain M|M:=M
    .obtain A|A|A:=A
     .obtain L|L:=L
      .obtain B|B:=B
       .exact Avl _E 2 G C V S T F Q.1 N A L B E
       .exact Avl _E 3 G C T F s N A K.1 L B E H
      .exact Avl _E 4 G C S F N A P K.1 U L E H
     .exact APV _E 16 C M A
     .exact Avl _E 5 G C T F M A P K.1 U E W H
    .obtain B|B:=B
     .exact Avl _E 6 G C V S T F Q.1 M N B O E
     .exact Avl _E 7 G C T F M N P K.1 B O E H
 .exact Avl _E 8 G C b F f P K.2 U O E H q n
 .exact Avl _E 9 G C b F f P K.1 U O E H n
private theorem ZB (f:AAj i v k r e w g a c x D h) (j:Ah9 i v k r e w g a c x D h)
 (E:h=64) (l:0<=NB) (m:8*k-4*w-34-31*i<=NB):0<=D04.value i v k r e g c x D+0*NB:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,NB,(r -e)/2,a]
 obtain ⟨n,O,F,o,B,p,q,G,H,P,K,N,W⟩:=f
 obtain ⟨Q,s,S,T,t,A,u,y,z,Ua,L,C,b,d,U⟩:=j
 have hg:0<g:=OD Q E
 suffices ans:0<=(1320)*k+(8686)*r+(-9999)*e+(-5906)*g+(1321)*i+(-9999)*v+(3938)*D+(1)*e+(2954)*c+(661)*x by
  simp only[VY.value,D04,if_pos hg]
  exact AmP fun _J=>ArQ _E 21 _J ans
 by_contra! hn
 have M:1+(1320)*k+(8686)*r+(-9999)*e+(-5906)*g+(1321)*i+(-9999)*v+(3938)*D+(1)*e+(2954)*c+(661)*x<=0:=OC hn
 obtain A|A|A|A:=A
 .exact Avl _E 10 M E K N T A F C.1 b d B G H
 .exact Avl _E 11 M E K Q A F C.1 b d B G H P
 .obtain V|V:=lt_or_ge ((r-e)/2) 89
  .exact APV _E 31 E V O W.2 Q A F C.1 B G H
  .obtain L|L|L|L:=L
   .exact Avl _E 12 M E O K N T A F L C.1 B G H
   .exact Avl _E 13 M V K W.1 F L C.1 b d B G H P
   .exact Avl _E 14 M E O K N Q F L C.1 B G H P
   .obtain U|U:=U
    .obtain S|S:=S
     .exact Avl _E 15 M E O K N S T A F C.1 B G H
     .exact Avl _E 16 M E V K N W.1 S T L C.1 U B G H
    .exact Avl _E 17 M V O K N W.1 Q A F C.1 U.1 B G P
 .exact Avl _E 18 M E K N T A F C.1 b d B H P
theorem OU7 (height:h=64):D04.Afq 0 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts NB pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact Z2 base cur height pos floor
 .exact Z3 base cur height pos floor
 .exact Z5 base cur height pos floor
 .exact ZB base cur height pos floor
def Dzy:VY:=⟨712,4531,-5237,-3066,713,-9999,2045,712,1535,357⟩
private theorem SE (l:AAj i v k r e w g a c x D h) (m:Ah5 i v k r e w g a c x D h)
 (H:h=8) (o:0<=NB) (p:8*k-4*w-34-31*i<=NB):0<=Dzy.value i v k r e g c x D+0*NB:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,NB,(r -e)/2]
 obtain ⟨L,n,S,q,K,f,j,V,s,E,M,T,N⟩:=l
 obtain ⟨C,U,W,A,t,u,B,P,Q,G⟩:=m
 have hg:¬0<g:=OD C H
 suffices ans:0<=(712)*k+(4531)*r+(-5237)*e+(-3066)*g+(713)*i+(-9999)*v+(2045)*D+(712)*0+(1535)*c+(357)*x by
  simp only[VY.value,Dzy,if_neg hg]
  exact AmP fun _J=>Avl _E 19 _J ans
 by_contra! hn
 have F:1+(712)*k+(4531)*r+(-5237)*e+(-3066)*g+(713)*i+(-9999)*v+(2045)*D+(712)*0+(1535)*c+(357)*x<=0:=OC hn
 obtain G|G|G:=G
 .obtain d|d:=lt_or_ge ((r-e)/2) 0
  .exact VU _E 1 d N.2 K f
  .obtain Q|Q|Q:=Q
   .obtain W|W:=W
    .exact Avl _E 20 F H M C.2 W S Q G K j V E
    .exact Avl _E 21 F H L M C.2 W S Q G K V E
   .obtain B|B|B|B:=B
    .obtain A|A:=A
     .exact Avl _E 22 F H L M C.2 U A B Q G K E
     .exact Avl _E 23 F H L M C.2 A.1 A.2 S Q G K E
    .obtain A|A:=A
     .exact Avl _E 24 F H d L M N.1 C.2 U A B Q G E
     .exact VU _E 20 A.1 B
    .obtain A|A:=A
     .exact Avl _E 25 F H M C.2 U A B S Q G K E
     .exact VU _E 22 A.2 B
    .obtain A|A:=A
     .exact Avl _E 26 F H d L M N.1 C.2 U A B Q G E
     .exact Avl _E 23 F H L M C.2 A.1 A.2 S Q G K E
   .obtain B|B|B|B:=B
    .obtain A|A:=A
     .exact Avl _E 27 F L M C.2 A B Q.1 G K V E
     .obtain O|O:=lt_or_ge ((r-e)/2) 1
      .exact VU _E 4 O N.2 B K
      .exact Avl _E 28 F O L M N.1 C.2 A.1 A.2 S Q.1 G E
    .obtain A|A:=A
     .exact Avl _E 29 F d L M N.1 C.2 A B Q.1 G V E
     .exact VU _E 20 A.1 B
    .exact Avl _E 30 F n M C.2 B S Q.2 G K V E
    .obtain A|A:=A
     .exact Avl _E 31 F d L M N.1 C.2 A B Q.1 G V E
     .obtain O|O:=lt_or_ge ((r-e)/2) 1
      .exact VU _E 4 O N.2 A.1 K
      .exact AyM _E 0 F O L M N.1 C.2 B S Q.1 G V E
 .obtain W|W:=W
  .exact AyM _E 1 F H M T C.2 W S G K j V E
  .exact AyM _E 2 F H L M T C.2 W S G K V E
 .obtain P|P|P|P:=P
  .obtain A|A:=A
   .exact AyM _E 3 F H L M C.2 U A P G K f E
   .exact AyM _E 4 F H L M C.2 A.1 A.2 S P G K E
  .exact VU _E 11 H P G
  .obtain b|b:=lt_or_ge ((r-e)/2) 0
   .exact VU _E 1 b N.2 K f
   .obtain B|B|B|B:=B
    .obtain A|A:=A
     .exact AyM _E 5 F H L M T C.2 U A B P K E
     .obtain O|O:=lt_or_ge ((r-e)/2) 1
      .exact VU _E 4 O N.2 B K
      .exact AyM _E 6 F H O L M T N.1 C.2 A.1 A.2 S P E
    .obtain A|A:=A
     .exact AyM _E 7 F H b L M T N.1 C.2 U A B P E
     .exact VU _E 20 A.1 B
    .obtain A|A:=A
     .exact AyM _E 8 F H M T C.2 U A B S P K E
     .exact VU _E 22 A.2 B
    .obtain A|A:=A
     .exact AyM _E 9 F H b L M T N.1 C.2 U A B P E
     .obtain O|O:=lt_or_ge ((r-e)/2) 1
      .exact VU _E 4 O N.2 A.1 K
      .exact AyM _E 6 F H O L M T N.1 C.2 A.1 A.2 S P E
  .obtain b|b:=lt_or_ge ((r-e)/2) 0
   .exact VU _E 1 b N.2 K f
   .obtain B|B|B|B:=B
    .obtain A|A:=A
     .exact AyM _E 10 F H L T C.2 U A B P G K E
     .obtain O|O:=lt_or_ge ((r-e)/2) 1
      .exact VU _E 4 O N.2 B K
      .exact AyM _E 11 F H O L T N.1 C.2 A.1 A.2 S P G E
    .obtain A|A:=A
     .exact AyM _E 12 F H b L T N.1 C.2 U A B P G E
     .exact VU _E 20 A.1 B
    .obtain A|A:=A
     .exact AyM _E 13 F H T C.2 U A B S P G K E
     .exact VU _E 22 A.2 B
    .obtain A|A:=A
     .exact AyM _E 14 F H b L T N.1 C.2 U A B P G E
     .obtain O|O:=lt_or_ge ((r-e)/2) 1
      .exact VU _E 4 O N.2 A.1 K
      .exact AyM _E 11 F H O L T N.1 C.2 A.1 A.2 S P G E
private theorem SF (C:AAj i v k r e w g a c x D h) (E:Aix i v k r e w g a c x D h)
 (A:h=8) (Q:0<=NB) (S:8*k-4*w-34-31*i<=NB):0<=Dzy.value i v k r e g c x D+0*NB:=by
 obtain ⟨F,T,G,U,H,V,K,W,b,L,M,N,d⟩:=C
 obtain ⟨B,f,j,l,m,n,o,p,q,s,t,O,u,y,z,Ua⟩:=E
 have hg:0<g:=OD B A
 suffices ans:0<=(712)*k+(4531)*r+(-5237)*e+(-3066)*g+(713)*i+(-9999)*v+(2045)*D+(712)*e+(1535)*c+(357)*x by
  simp only[VY.value,Dzy,if_pos hg]
  exact AmP fun _J=>AyM [r,e,g,k,v,i,x,c,D,0,0,NB] 15 _J ans
 by_contra! hn
 have P:1+(712)*k+(4531)*r+(-5237)*e+(-3066)*g+(713)*i+(-9999)*v+(2045)*D+(712)*e+(1535)*c+(357)*x<=0:=OC hn
 exact AyM [r,e,g,k,v,i,x,c,D,0,h] 16 P A F M N B G O H K L
private theorem SS (l:AAj i v k r e w g a c x D h) (m:Ah6 i v k r e w g a c x D h)
 (B:h=8) (o:0<=NB) (p:8*k-4*w-34-31*i<=NB):0<=Dzy.value i v k r e g c x D+0*NB:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,NB,(r -e)/2,a]
 obtain ⟨b,q,M,s,L,V,t,E,n,d,F,u,N⟩:=l
 obtain ⟨f,W,O,S,A,y,z,Ua,Ub,Uc,Ud,G,P,C,K,Ue,Uf,Q⟩:=m
 have hg:0<g:=OD f B
 suffices ans:0<=(712)*k+(4531)*r+(-5237)*e+(-3066)*g+(713)*i+(-9999)*v+(2045)*D+(712)*e+(1535)*c+(357)*x by
  simp only[VY.value,Dzy,if_pos hg]
  exact AmP fun _J=>AyM _E 15 _J ans
 by_contra! hn
 have H:1+(712)*k+(4531)*r+(-5237)*e+(-3066)*g+(713)*i+(-9999)*v+(2045)*D+(712)*e+(1535)*c+(357)*x<=0:=OC hn
 obtain Q|Q|Q|Q:=Q
 .obtain A|A|A:=A
  .obtain C|C:=C
   .obtain T|T:=lt_or_ge ((r-e)/2) 0
    .exact VU _E 1 T N.2 L V
    .obtain K|K:=K
     .exact AyM _E 17 H B T F N.1 S A G.1 P C K V E
     .obtain j|j:=lt_or_ge ((r-e)/2) 1
      .exact VU _E 4 j N.2 K L
      .exact AyM _E 18 H B j b F N.1 W S A M G.1 C E
   .exact AyM _E 19 H B F W S A M G.1 P C L E
  .exact _c1 _E 1 B A Q
  .exact AyM _E 20 H B b F A M G.1 P Q L V E
 .obtain U|U:=lt_or_ge ((r-e)/2) 0
  .exact VU _E 1 U N.2 L V
  .obtain K|K:=K
   .obtain O|O:=O
    .obtain A|A|A:=A
     .obtain C|C:=C
      .exact AyM _E 17 H B U F N.1 S A G.1 P C K V E
      .exact AyM _E 21 H B F S A M G.1 P C K L E
     .exact _c1 _E 3 B O A
     .exact AyM _E 22 H B F O A M G.1 P K L V E
    .exact AyM _E 23 H B U b F N.1 O S G.1 K Q V E
   .obtain T|T:=lt_or_ge ((r-e)/2) 1
    .exact VU _E 4 T N.2 K L
    .obtain O|O:=O
     .obtain A|A|A:=A
      .obtain C|C:=C
       .exact AyM _E 18 H B T b F N.1 W S A M G.1 C E
       .exact AyM _E 19 H B F W S A M G.1 P C L E
      .exact _c1 _E 3 B O A
      .exact AyM _E 24 H B F W O A M G.1 P K L E
     .exact AyM _E 25 H B T b F N.1 W O S M G.1 Q E
 .exact AyM _E 26 H B F f W M G.2 P Q L E n d
 .obtain U|U:=lt_or_ge ((r-e)/2) 8
  .exact AyM _E 27 H B U F N.2 f M G.1 P Q L E d
  .exact AyM _E 28 H B U b F N.1 S M G.1 P L E d
private theorem SW (n:AAj i v k r e w g a c x D h) (o:Ah9 i v k r e w g a c x D h)
 (B:h=8) (q:0<=NB) (s:8*k-4*w-34-31*i<=NB):0<=Dzy.value i v k r e g c x D+0*NB:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,NB,(r -e)/2,a]
 obtain ⟨b,m,F,p,M,t,u,K,N,U,G,O,Q⟩:=n
 obtain ⟨W,d,L,P,y,C,z,Ua,Ub,Uc,A,E,f,Ud,S⟩:=o
 have hg:0<g:=OD W B
 suffices ans:0<=(712)*k+(4531)*r+(-5237)*e+(-3066)*g+(713)*i+(-9999)*v+(2045)*D+(712)*e+(1535)*c+(357)*x by
  simp only[VY.value,Dzy,if_pos hg]
  exact AmP fun _J=>AyM _E 15 _J ans
 by_contra! hn
 have H:1+(712)*k+(4531)*r+(-5237)*e+(-3066)*g+(713)*i+(-9999)*v+(2045)*D+(712)*e+(1535)*c+(357)*x<=0:=OC hn
 obtain C|C|C|C:=C
 .exact AyM _E 29 H B G O d P C F E.1 f M K N
 .exact AyM _E 30 H B G W d C F E.1 f M K N U
 .obtain V|V:=lt_or_ge ((r-e)/2) 11
  .exact _c1 _E 19 B V m Q.2 W C F E.1 M K N
  .obtain T|T:=lt_or_ge i 1
   .obtain A|A|A|A:=A
    .exact AyM _E 31 H B b G O P C F A E.1 M K N
    .exact A2V _E 0 H V G Q.1 d F A E.1 f M K N U
    .exact A2V _E 1 H B b G O W F A E.1 M K N U
    .obtain S|S:=S
     .obtain L|L:=L
      .exact A2V _E 2 H B G O L P C F E.1 S M K N
      .exact A2V _E 3 H B V T G O Q.1 L P A E.1 S K N
     .obtain j|j:=lt_or_ge ((r-e)/2) 12
      .exact A2V _E 4 H B T j G O Q.2 W C E.1 S.1 M K U
      .obtain L|L:=L
       .exact A2V _E 5 H B b G O L P C F E.1 S.1 M K
       .exact A2V _E 6 H B j b G O Q.1 d L P F A E.2 S.2
   .obtain A|A|A|A:=A
    .exact A2V _E 7 H B T G O P C F A E.1 M K N
    .exact A2V _E 8 H B V T G Q.1 C F A E.1 M K N U
    .exact A2V _E 9 H B T G O W F A E.1 M K N U
    .obtain l|l:=lt_or_ge k 20
     .exact A2V _E 10 B V l m Q.1 F A p K
     .obtain L|L:=L
      .exact A2V _E 11 H B T G O L P C F E.1 M K N
      .exact A2V _E 12 H B V T l G O Q.1 L P C F E.1 N
 .exact A2V _E 13 H B b G O P C F E.1 f M N U
theorem OSj (height:h=8):Dzy.Afq 0 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts NB pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact SE base cur height pos floor
 .exact SF base cur height pos floor
 .exact SS base cur height pos floor
 .exact SW base cur height pos floor
def Dzz:VY:=⟨700,4482,-5174,-3011,701,-9999,2008,1,1507,350⟩
private theorem Sm (l:AAj i v k r e w g a c x D h) (m:Ah5 i v k r e w g a c x D h)
 (H:h=8) (o:0<=NB) (p:8*k-4*w-34-31*i<=NB):0<=Dzz.value i v k r e g c x D+0*NB:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,NB,(r -e)/2]
 obtain ⟨L,n,S,q,K,f,j,V,s,E,M,T,N⟩:=l
 obtain ⟨C,U,W,A,t,u,B,P,Q,G⟩:=m
 have hg:¬0<g:=OD C H
 suffices ans:0<=(700)*k+(4482)*r+(-5174)*e+(-3011)*g+(701)*i+(-9999)*v+(2008)*D+(1)*0+(1507)*c+(350)*x by
  simp only[VY.value,Dzz,if_neg hg]
  exact AmP fun _J=>A2V _E 14 _J ans
 by_contra! hn
 have F:1+(700)*k+(4482)*r+(-5174)*e+(-3011)*g+(701)*i+(-9999)*v+(2008)*D+(1)*0+(1507)*c+(350)*x<=0:=OC hn
 obtain G|G|G:=G
 .obtain d|d:=lt_or_ge ((r-e)/2) 0
  .exact VU _E 1 d N.2 K f
  .obtain Q|Q|Q:=Q
   .obtain W|W:=W
    .exact A2V _E 15 F H M C.2 W S Q G K j V E
    .exact A2V _E 16 F H L M C.2 W S Q G K V E
   .obtain B|B|B|B:=B
    .obtain A|A:=A
     .exact A2V _E 17 F H L M C.2 U A B Q G K E
     .exact A2V _E 18 F H L M C.2 A.1 A.2 S Q G K E
    .obtain A|A:=A
     .exact A2V _E 19 F H d L M N.1 C.2 U A B Q G E
     .exact VU _E 20 A.1 B
    .obtain A|A:=A
     .exact A2V _E 20 F H M C.2 U A B S Q G K E
     .exact VU _E 22 A.2 B
    .obtain A|A:=A
     .exact A2V _E 21 F H d L M N.1 C.2 U A B Q G E
     .exact A2V _E 18 F H L M C.2 A.1 A.2 S Q G K E
   .obtain B|B|B|B:=B
    .obtain A|A:=A
     .exact A2V _E 22 F L M C.2 A B Q.1 G K V E
     .obtain O|O:=lt_or_ge ((r-e)/2) 1
      .exact VU _E 4 O N.2 B K
      .exact A2V _E 23 F O L M N.1 C.2 A.1 A.2 S Q.1 G E
    .obtain A|A:=A
     .exact A2V _E 24 F d L M N.1 C.2 A B Q.1 G V E
     .exact VU _E 20 A.1 B
    .exact A2V _E 25 F n M C.2 B S Q.2 G K V E
    .obtain A|A:=A
     .exact A2V _E 26 F d L M N.1 C.2 A B Q.1 G V E
     .obtain O|O:=lt_or_ge ((r-e)/2) 1
      .exact VU _E 4 O N.2 A.1 K
      .exact A2V _E 27 F O L M N.1 C.2 B S Q.1 G V E
 .obtain W|W:=W
  .exact A2V _E 28 F H M T C.2 W S G K j V E
  .exact A2V _E 29 F H L M T C.2 W S G K V E
 .obtain P|P|P|P:=P
  .obtain A|A:=A
   .exact A2V _E 30 F H L M C.2 U A P G K f E
   .exact A2V _E 31 F H L M C.2 A.1 A.2 S P G K E
  .exact VU _E 11 H P G
  .obtain b|b:=lt_or_ge ((r-e)/2) 0
   .exact VU _E 1 b N.2 K f
   .obtain B|B|B|B:=B
    .obtain A|A:=A
     .exact Axi _E 0 F H L M T C.2 U A B P K E
     .obtain O|O:=lt_or_ge ((r-e)/2) 1
      .exact VU _E 4 O N.2 B K
      .exact Axi _E 1 F H O L M T N.1 C.2 A.1 A.2 S P E
    .obtain A|A:=A
     .exact Axi _E 2 F H b L M T N.1 C.2 U A B P E
     .exact VU _E 20 A.1 B
    .obtain A|A:=A
     .exact Axi _E 3 F H M T C.2 U A B S P K E
     .exact VU _E 22 A.2 B
    .obtain A|A:=A
     .exact Axi _E 4 F H b L M T N.1 C.2 U A B P E
     .obtain O|O:=lt_or_ge ((r-e)/2) 1
      .exact VU _E 4 O N.2 A.1 K
      .exact Axi _E 1 F H O L M T N.1 C.2 A.1 A.2 S P E
  .obtain b|b:=lt_or_ge ((r-e)/2) 0
   .exact VU _E 1 b N.2 K f
   .obtain B|B|B|B:=B
    .obtain A|A:=A
     .exact Axi _E 5 F H L T C.2 U A B P G K E
     .obtain O|O:=lt_or_ge ((r-e)/2) 1
      .exact VU _E 4 O N.2 B K
      .exact Axi _E 6 F H O L T N.1 C.2 A.1 A.2 S P G E
    .obtain A|A:=A
     .exact Axi _E 7 F H b L T N.1 C.2 U A B P G E
     .exact VU _E 20 A.1 B
    .obtain A|A:=A
     .exact Axi _E 8 F H T C.2 U A B S P G K E
     .exact VU _E 22 A.2 B
    .obtain A|A:=A
     .exact Axi _E 9 F H b L T N.1 C.2 U A B P G E
     .obtain O|O:=lt_or_ge ((r-e)/2) 1
      .exact VU _E 4 O N.2 A.1 K
      .exact Axi _E 6 F H O L T N.1 C.2 A.1 A.2 S P G E
private theorem Sn (C:AAj i v k r e w g a c x D h) (E:Aix i v k r e w g a c x D h)
 (A:h=8) (Q:0<=NB) (S:8*k-4*w-34-31*i<=NB):0<=Dzz.value i v k r e g c x D+0*NB:=by
 obtain ⟨F,T,G,U,H,V,K,W,b,L,M,N,d⟩:=C
 obtain ⟨B,f,j,l,m,n,o,p,q,s,t,O,u,y,z,Ua⟩:=E
 have hg:0<g:=OD B A
 suffices ans:0<=(700)*k+(4482)*r+(-5174)*e+(-3011)*g+(701)*i+(-9999)*v+(2008)*D+(1)*e+(1507)*c+(350)*x by
  simp only[VY.value,Dzz,if_pos hg]
  exact AmP fun _J=>Axi [r,e,g,k,v,i,x,c,D,0,0,NB] 10 _J ans
 by_contra! hn
 have P:1+(700)*k+(4482)*r+(-5174)*e+(-3011)*g+(701)*i+(-9999)*v+(2008)*D+(1)*e+(1507)*c+(350)*x<=0:=OC hn
 exact Axi [r,e,g,k,v,i,x,c,D,0,h] 11 P A F M N B G O H K L
private theorem Sq (u:AAj i v k r e w g a c x D h) (y:Ah6 i v k r e w g a c x D h)
 (B:h=8) (Ua:0<=NB) (Ub:8*k-4*w-34-31*i<=NB):0<=Dzz.value i v k r e g c x D+0*NB:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,NB,(r -e)/2,a]
 obtain ⟨d,p,O,Uc,G,j,Ud,K,z,t,E,Ue,L⟩:=u
 obtain ⟨q,m,P,M,A,Uf,Ug,Uh,Ui,Uj,Uk,N,U,H,C,Ul,o,Q⟩:=y
 have hg:0<g:=OD q B
 suffices ans:0<=(700)*k+(4482)*r+(-5174)*e+(-3011)*g+(701)*i+(-9999)*v+(2008)*D+(1)*e+(1507)*c+(350)*x by
  simp only[VY.value,Dzz,if_pos hg]
  exact AmP fun _J=>Axi _E 10 _J ans
 by_contra! hn
 have F:1+(700)*k+(4482)*r+(-5174)*e+(-3011)*g+(701)*i+(-9999)*v+(2008)*D+(1)*e+(1507)*c+(350)*x<=0:=OC hn
 obtain Q|Q|Q|Q:=Q
 .obtain A|A|A:=A
  .obtain H|H:=H
   .obtain n|n:=lt_or_ge ((r-e)/2) 0
    .exact VU _E 1 n L.2 G j
    .obtain V|V:=lt_or_ge k 1
     .obtain C|C:=C
      .obtain S|S:=lt_or_ge i 1
       .exact Axi _E 12 F B n V S E L.1 M A N.1 H C K
       .obtain W|W:=lt_or_ge e 1
        .exact Axi _E 13 F B S W E M A N.1 H C j K
        .obtain l|l:=lt_or_ge k 0
         .exact A0P _E 10 n W l p L.1 O N.1 K
         .exact Axi _E 14 F B n S l E L.1 M A H C G
      .exact Axi _E 15 F B V E M A O N.1 H C G K
     .obtain C|C:=C
      .exact Axi _E 16 F B n V d E L.1 M A H C G
      .obtain S|S:=lt_or_ge ((r-e)/2) 1
       .exact VU _E 4 S L.2 C G
       .exact Axi _E 17 F B S d E L.1 M A O N.1 H G K
   .exact Axi _E 18 F B E m M A O N.1 U H G K
  .exact _c1 _E 1 B A Q
  .exact Axi _E 19 F B d E A O N.1 U Q G j K
 .obtain T|T:=lt_or_ge ((r-e)/2) 0
  .exact VU _E 1 T L.2 G j
  .obtain b|b:=lt_or_ge k 1
   .obtain P|P:=P
    .obtain A|A|A:=A
     .obtain H|H:=H
      .obtain C|C:=C
       .obtain W|W:=lt_or_ge i 1
        .exact Axi _E 12 F B T b W E L.1 M A N.1 H C K
        .obtain l|l:=lt_or_ge e 1
         .exact Axi _E 13 F B W l E M A N.1 H C j K
         .obtain s|s:=lt_or_ge k 0
          .exact Axi _E 20 s T l p L.1 O N.1 K
          .exact Axi _E 21 F B s T W E L.1 M A H C G
       .exact Axi _E 15 F B b E M A O N.1 H C G K
      .exact Axi _E 22 F B b E M A O N.1 U H G K
     .exact _c1 _E 3 B P A
     .exact Axi _E 23 F B T b E L.1 P A O N.1 U G K
    .obtain C|C:=C
     .obtain f|f:=lt_or_ge i 1
      .exact Axi _E 24 F B T b f E L.1 P M N.1 C Q K
      .obtain S|S:=lt_or_ge e 1
       .exact Axi _E 25 F B f S E P M N.1 C Q j K
       .obtain W|W:=lt_or_ge k 0
        .exact A0P _E 10 T S W p L.1 O N.1 K
        .exact Axi _E 26 F B T f W E L.1 P M C Q G
     .exact Axi _E 27 F B b E P M O N.1 C Q G K
   .obtain C|C:=C
    .obtain P|P:=P
     .obtain A|A|A:=A
      .obtain H|H:=H
       .exact Axi _E 16 F B T b d E L.1 M A H C G
       .exact Axi _E 28 F B E M A O N.1 U H C G K
      .exact _c1 _E 3 B P A
      .exact Axi _E 29 F B b E P A O U C G j
     .exact Axi _E 30 F B T b d E L.1 P M C Q G
    .obtain V|V:=lt_or_ge ((r-e)/2) 1
     .exact VU _E 4 V L.2 C G
     .obtain f|f:=lt_or_ge v 1
      .obtain A|A|A:=A
       .exact Axi _E 31 F B b V f E L.1 M A O U G
       .exact A05 _E 0 F B V f d E L.1 M A N.1 Q G K
       .exact A05 _E 1 F B b f E A O U C Q G
      .obtain S|S:=lt_or_ge k 3
       .exact A0P _E 20 V f S L.1 m O N.1 K
       .obtain P|P:=P
        .obtain A|A|A:=A
         .obtain H|H:=H
          .exact A05 _E 2 F B V S d E L.1 m M A H G
          .exact Axi _E 18 F B E m M A O N.1 U H G K
         .exact _c1 _E 3 B P A
         .exact A05 _E 3 F B V E L.1 m P A O N.1 U G K
        .exact A05 _E 4 F B V S d E L.1 P M O Q G
 .exact A05 _E 5 F B E q m O N.2 U Q G K z t
 .obtain T|T:=lt_or_ge ((r-e)/2) 8
  .exact A05 _E 6 F B T E L.2 q O N.1 U Q G K t
  .obtain o|o:=o
   .exact A05 _E 7 F B d E M O N.1 U o Q G K
   .exact A05 _E 8 F B T d E L.1 M O N.1 o Q G K
private theorem Su (l:AAj i v k r e w g a c x D h) (m:Ah9 i v k r e w g a c x D h)
 (B:h=8) (o:0<=NB) (p:8*k-4*w-34-31*i<=NB):0<=Dzz.value i v k r e g c x D+0*NB:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,NB,(r -e)/2,a]
 obtain ⟨S,n,H,q,K,s,t,L,Q,U,E,M,T⟩:=l
 obtain ⟨V,f,A,P,u,C,y,z,Ua,Ub,N,F,b,Uc,O⟩:=m
 have hg:0<g:=OD V B
 suffices ans:0<=(700)*k+(4482)*r+(-5174)*e+(-3011)*g+(701)*i+(-9999)*v+(2008)*D+(1)*e+(1507)*c+(350)*x by
  simp only[VY.value,Dzz,if_pos hg]
  exact AmP fun _J=>Axi _E 10 _J ans
 by_contra! hn
 have G:1+(700)*k+(4482)*r+(-5174)*e+(-3011)*g+(701)*i+(-9999)*v+(2008)*D+(1)*e+(1507)*c+(350)*x<=0:=OC hn
 obtain C|C|C|C:=C
 .exact A05 _E 9 G B E M f P C H F.1 b K L Q
 .exact A05 _E 10 G B E V f C H F.1 b K L Q U
 .obtain W|W:=lt_or_ge ((r-e)/2) 11
  .exact _c1 _E 19 B W n T.2 V C H F.1 K L Q
  .obtain N|N|N|N:=N
   .exact A05 _E 11 G B S E M P C H N F.1 K L Q
   .exact A05 _E 12 G W S E T.1 H N F.1 b K L Q U
   .exact A05 _E 13 G B S E M V H N F.1 K L Q U
   .obtain O|O:=O
    .obtain A|A:=A
     .exact A05 _E 14 G B E M A P C H F.1 O K L Q
     .exact A05 _E 15 G B W S E M T.1 A P N O K L
    .obtain d|d:=lt_or_ge i 1
     .obtain j|j:=lt_or_ge ((r-e)/2) 12
      .exact A05 _E 16 G B d j E M T.2 V C F.1 O.1 K L U
      .obtain A|A:=A
       .exact A05 _E 17 G B S E M A P C H F.1 O.1 K L
       .exact A05 _E 18 G B j S E M T.1 f A P H N F.2 O.2
     .obtain A|A:=A
      .exact A05 _E 19 G B d E M A P C H F.1 O.1 K L
      .exact A05 _E 20 G B W d E M T.1 A P H N F.2 O.2 L
 .exact A05 _E 21 G B S E M P C H F.1 b K Q U
theorem OSk (height:h=8):Dzz.Afq 0 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts NB pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact Sm base cur height pos floor
 .exact Sn base cur height pos floor
 .exact Sq base cur height pos floor
 .exact Su base cur height pos floor
def D05:VY:=⟨1,81565,-81559,-49048,100002,-99013,32699,100001,24526,5512⟩
private theorem ZH (m:AAj i v k r e w g a c x D h) (n:Ah5 i v k r e w g a c x D h)
 (G:h=128) (j:0<=NB) (P:8*k-4*w-34-31*i<=NB):0<=D05.value i v k r e g c x D+1378*NB:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,NB,(r -e)/2]
 obtain ⟨L,o,T,p,H,b,l,d,q,C,O,V,Q⟩:=m
 obtain ⟨B,W,U,A,s,t,K,M,S,E⟩:=n
 have hg:¬0<g:=OD B G
 suffices ans:0<=(1)*k+(81565)*r+(-81559)*e+(-49048)*g+(100002)*i+(-99013)*v+(32699)*D+(100001)*0+(24526)*c+(5512)*x+(1378)*NB by
  simp only[VY.value,D05,if_neg hg]
  exact AmP fun _J=>A05 _E 22 _J ans
 by_contra! hn
 have F:1+(1)*k+(81565)*r+(-81559)*e+(-49048)*g+(100002)*i+(-99013)*v+(32699)*D+(100001)*0+(24526)*c+(5512)*x+(1378)*NB≤0:=OC hn
 obtain E|E|E:=E
 .obtain U|U:=U
  .obtain N|N:=lt_or_ge ((r-e)/2) 0
   .exact VU _E 1 N Q.2 H b
   .obtain S|S|S:=S
    .exact A05 _E 23 F G j O B.2 U T S E H l d C
    .exact A05 _E 24 F P G L O B.2 W T S E H b C
    .obtain A|A:=A
     .exact A05 _E 25 F N j L O Q.1 B.2 U A E b d C
     .obtain f|f:=lt_or_ge ((r-e)/2) 1
      .exact VU _E 4 f Q.2 A.1 H
      .exact A05 _E 26 F f j L O Q.1 B.2 U T S.2 E d C
  .obtain N|N:=lt_or_ge ((r-e)/2) 0
   .exact VU _E 1 N Q.2 H b
   .obtain S|S|S:=S
    .exact A05 _E 27 F P G L O B.2 U T S E H d C
    .exact A05 _E 24 F P G L O B.2 W T S E H b C
    .obtain A|A:=A
     .exact A05 _E 28 F N j L O Q.1 B.2 U A E b d C
     .obtain f|f:=lt_or_ge ((r-e)/2) 1
      .exact VU _E 4 f Q.2 A.1 H
      .exact A05 _E 29 F f j L O Q.1 B.2 A.1 A.2 T S.1 E C
 .obtain U|U:=U
  .exact A05 _E 30 F G j O V B.2 U T E H l d C
  .exact A05 _E 31 F P G L O V B.2 U T E H d C
 .obtain M|M|M|M:=M
  .exact A0Q _E 0 F P G L O B.2 W T M E H b C
  .exact AQ6 _E 17 G M E
  .obtain N|N:=lt_or_ge ((r-e)/2) 0
   .exact VU _E 1 N Q.2 H b
   .obtain A|A:=A
    .obtain K|K|K|K:=K
     .exact A0Q _E 1 F P G L O V B.2 W A K M H C
     .exact A0Q _E 2 F P G N L O V Q.1 B.2 W A K M C
     .exact A0Q _E 3 F P G O V B.2 W A K T M H C
     .exact A0Q _E 4 F P G N L O V Q.1 B.2 W A K M C
    .exact A0Q _E 5 F P G L O V B.2 A.1 A.2 T M H C
  .obtain N|N:=lt_or_ge ((r-e)/2) 0
   .exact VU _E 1 N Q.2 H b
   .obtain A|A:=A
    .obtain K|K|K|K:=K
     .exact A0Q _E 6 F P G L V B.2 W A K M E H C
     .exact A0Q _E 7 F P G N L V Q.1 B.2 W A K M E C
     .exact A0Q _E 8 F P G V B.2 W A K T M E H C
     .exact A0Q _E 9 F P G N L V Q.1 B.2 W A K M E C
    .exact A0Q _E 10 F P G L V B.2 A.1 A.2 T M E H C
private theorem ZT (C:AAj i v k r e w g a c x D h) (E:Aix i v k r e w g a c x D h)
 (A:h=128) (T:0<=NB) (F:8*k-4*w-34-31*i<=NB):0<=D05.value i v k r e g c x D+1378*NB:=by
 obtain ⟨G,U,H,V,W,b,K,L,d,M,N,O,f⟩:=C
 obtain ⟨B,P,j,l,m,n,o,p,q,s,t,Q,u,y,z,Ua⟩:=E
 have hg:0<g:=OD B A
 suffices ans:0<=(1)*k+(81565)*r+(-81559)*e+(-49048)*g+(100002)*i+(-99013)*v+(32699)*D+(100001)*e+(24526)*c+(5512)*x+(1378)*NB by
  simp only[VY.value,D05,if_pos hg]
  exact AmP fun _J=>A0Q [r,e,g,k,v,i,x,c,D,0,0,NB] 11 _J ans
 by_contra! hn
 have S:1+(1)*k+(81565)*r+(-81559)*e+(-49048)*g+(100002)*i+(-99013)*v+(32699)*D+(100001)*e+(24526)*c+(5512)*x+(1378)*NB≤0:=OC hn
 exact A0Q [r,e,g,k,v,i,x,c,D,w,h,NB] 12 S F A G N O B P H Q K L M
private theorem Zh (f:AAj i v k r e w g a c x D h) (j:Ah6 i v k r e w g a c x D h)
 (B:h=128) (P:0<=NB) (T:8*k-4*w-34-31*i<=NB):0<=D05.value i v k r e g c x D+1378*NB:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,NB,0,a]
 obtain ⟨N,m,Q,n,b,U,o,E,l,d,F,p,q⟩:=f
 obtain ⟨W,G,H,S,A,s,t,u,y,z,Ua,K,O,V,C,Ub,Uc,M⟩:=j
 have hg:0<g:=OD W B
 suffices ans:0<=(1)*k+(81565)*r+(-81559)*e+(-49048)*g+(100002)*i+(-99013)*v+(32699)*D+(100001)*e+(24526)*c+(5512)*x+(1378)*NB by
  simp only[VY.value,D05,if_pos hg]
  exact AmP fun _J=>A0Q _E 11 _J ans
 by_contra! hn
 have L:1+(1)*k+(81565)*r+(-81559)*e+(-49048)*g+(100002)*i+(-99013)*v+(32699)*D+(100001)*e+(24526)*c+(5512)*x+(1378)*NB≤0:=OC hn
 obtain M|M|M|M:=M
 .obtain A|A|A:=A
  .obtain V|V:=V
   .obtain C|C:=C
    .exact A0Q _E 13 L B P N F G S A K.1 O C U E
    .exact A0Q _E 14 L B P N F G S A Q K.1 V C E
   .exact A0Q _E 15 L T B F G S A Q K.1 O V b E
  .exact AQ6 _E 26 B A M
  .exact A0Q _E 16 L T B N F G A Q K.1 O M U E
 .obtain C|C:=C
  .obtain H|H:=H
   .obtain A|A|A:=A
    .exact A0Q _E 13 L B P N F G S A K.1 O C U E
    .exact AQ6 _E 28 B H A
    .exact A0Q _E 17 L T B N F G H A K.1 O C U E
   .exact A0Q _E 18 L B P N F G H S K.1 C M U E
  .obtain H|H:=H
   .obtain A|A|A:=A
    .exact A0Q _E 19 L B P N F G S A Q K.1 O C E
    .exact AQ6 _E 28 B H A
    .exact A0Q _E 20 L T B N F G H A Q K.1 O C E
   .exact A0Q _E 21 L B P N F G H S K.1 C M b E
 .exact A0Q _E 22 L T B P F W G Q K.2 O M E l d
 .exact A0Q _E 23 L T B N F W G Q K.1 O M E d
private theorem Zk (q:AAj i v k r e w g a c x D h) (s:Ah9 i v k r e w g a c x D h)
 (A:h=128) (L:0<=NB) (W:8*k-4*w-34-31*i<=NB):0<=D05.value i v k r e g c x D+1378*NB:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,NB,(r -e)/2,a]
 obtain ⟨U,m,n,t,o,u,y,C,G,b,H,M,N⟩:=q
 obtain ⟨Q,S,O,T,z,E,Ua,Ub,Uc,Ud,B,F,j,l,f⟩:=s
 have hg:0<g:=OD Q A
 suffices ans:0<=(1)*k+(81565)*r+(-81559)*e+(-49048)*g+(100002)*i+(-99013)*v+(32699)*D+(100001)*e+(24526)*c+(5512)*x+(1378)*NB by
  simp only[VY.value,D05,if_pos hg]
  exact AmP fun _J=>A0Q _E 11 _J ans
 by_contra! hn
 have K:1+(1)*k+(81565)*r+(-81559)*e+(-49048)*g+(100002)*i+(-99013)*v+(32699)*D+(100001)*e+(24526)*c+(5512)*x+(1378)*NB≤0:=OC hn
 obtain E|E|E|E:=E
 .exact A0Q _E 24 K A L U H M S T E F.1 j l C G
 .exact A0Q _E 25 K A L U H Q S E F.1 j l C G b
 .obtain V|V:=lt_or_ge ((r-e)/2) 180
  .obtain d|d:=lt_or_ge e 1
   .obtain P|P:=lt_or_ge i 1
    .exact AWa _E 6 A V d P m N.2 Q E F.1 C G
    .obtain B|B|B|B:=B
     .exact A0Q _E 26 K W A V d L H M N.2 T E B F.1 C G
     .exact A0Q _E 27 K A P L H Q S B F.1 j l C G b
     .exact A0Q _E 28 K W A P L H M Q S B F.1 C G b
     .obtain p|p:=lt_or_ge ((r-e)/2) 179
      .exact AWa _E 10 A d p m N.2 Q E n F.1 C G
      .obtain O|O:=O
       .exact A0Q _E 29 K W A V d L H M N.2 O T E F.1 C G
       .exact A0Q _E 30 K A P p L H M N.1 S O T B t C
   .obtain P|P:=lt_or_ge ((r-e)/2) 179
    .exact AWa _E 12 A P m N.2 Q E n F.1 o C G
    .obtain B|B|B|B:=B
     .exact A0Q _E 31 K W A V L H M N.2 T E B F.1 o C G
     .exact ApQ _E 0 K d P L U H N.1 S B F.1 j C G b
     .exact ApQ _E 1 K W A L U H M Q S B F.1 C G b
     .obtain f|f:=f
      .obtain O|O:=O
       .exact ApQ _E 2 K W A V L H M N.2 O T E F.1 f C G
       .exact ApQ _E 3 K A d P L U H M N.1 O T B f C
      .exact ApQ _E 4 K A V L U H M N.2 Q E F.1 f.1 o C b
  .exact ApQ _E 5 K A V L U H M N.1 S T E n F.1 C G
 .exact ApQ _E 6 K W A U H M S T E F.1 j l G b
theorem OU8 (height:h=128):D05.Afq 1378 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts NB pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact ZH base cur height pos floor
 .exact ZT base cur height pos floor
 .exact Zh base cur height pos floor
 .exact Zk base cur height pos floor
def D06:VY:=⟨1,500005,-499999,-300501,456491,-608794,200335,1000001,150252,33576⟩
private theorem Zn (m:AAj i v k r e w g a c x D h) (n:Ah5 i v k r e w g a c x D h)
 (G:h=256) (j:0<=NB) (P:8*k-4*w-34-31*i<=NB):0<=D06.value i v k r e g c x D+8394*NB:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,NB,(r -e)/2]
 obtain ⟨L,o,T,p,H,b,l,d,q,C,O,V,Q⟩:=m
 obtain ⟨B,W,U,A,s,t,K,M,S,E⟩:=n
 have hg:¬0<g:=OD B G
 suffices ans:0<=(1)*k+(500005)*r+(-499999)*e+(-300501)*g+(456491)*i+(-608794)*v+(200335)*D+(1000001)*0+(150252)*c+(33576)*x+(8394)*NB by
  simp only[VY.value,D06,if_neg hg]
  exact AmP fun _J=>ApQ _E 7 _J ans
 by_contra! hn
 have F:1+(1)*k+(500005)*r+(-499999)*e+(-300501)*g+(456491)*i+(-608794)*v+(200335)*D+(1000001)*0+(150252)*c+(33576)*x+(8394)*NB≤0:=OC hn
 obtain E|E|E:=E
 .obtain U|U:=U
  .obtain N|N:=lt_or_ge ((r-e)/2) 0
   .exact VU _E 1 N Q.2 H b
   .obtain S|S|S:=S
    .exact ApQ _E 8 F G j O B.2 U T S E H l d C
    .exact ApQ _E 9 F P G L O B.2 W T S E H b C
    .obtain A|A:=A
     .exact ApQ _E 10 F N j L O Q.1 B.2 U A E b d C
     .obtain f|f:=lt_or_ge ((r-e)/2) 1
      .exact VU _E 4 f Q.2 A.1 H
      .exact ApQ _E 11 F f j L O Q.1 B.2 U T S.2 E d C
  .obtain N|N:=lt_or_ge ((r-e)/2) 0
   .exact VU _E 1 N Q.2 H b
   .obtain S|S|S:=S
    .exact ApQ _E 12 F P G L O B.2 U T S E H d C
    .exact ApQ _E 9 F P G L O B.2 W T S E H b C
    .obtain A|A:=A
     .exact ApQ _E 13 F N j L O Q.1 B.2 U A E b d C
     .obtain f|f:=lt_or_ge ((r-e)/2) 1
      .exact VU _E 4 f Q.2 A.1 H
      .exact ApQ _E 14 F f j L O Q.1 B.2 A.1 A.2 T S.1 E C
 .obtain U|U:=U
  .exact ApQ _E 15 F G j O V B.2 U T E H l d C
  .exact ApQ _E 16 F P G L O V B.2 U T E H d C
 .obtain M|M|M|M:=M
  .exact ApQ _E 17 F P G L O B.2 W T M E H b C
  .exact AZY _E 11 G M E
  .obtain N|N:=lt_or_ge ((r-e)/2) 0
   .exact VU _E 1 N Q.2 H b
   .obtain A|A:=A
    .obtain K|K|K|K:=K
     .exact ApQ _E 18 F P G L O V B.2 W A K M H C
     .exact ApQ _E 19 F P G N L O V Q.1 B.2 W A K M C
     .exact ApQ _E 20 F P G O V B.2 W A K T M H C
     .exact ApQ _E 21 F P G N L O V Q.1 B.2 W A K M C
    .exact ApQ _E 22 F P G L O V B.2 A.1 A.2 T M H C
  .obtain N|N:=lt_or_ge ((r-e)/2) 0
   .exact VU _E 1 N Q.2 H b
   .obtain A|A:=A
    .obtain K|K|K|K:=K
     .exact ApQ _E 23 F P G L V B.2 W A K M E H C
     .exact ApQ _E 24 F P G N L V Q.1 B.2 W A K M E C
     .exact ApQ _E 25 F P G V B.2 W A K T M E H C
     .exact ApQ _E 26 F P G N L V Q.1 B.2 W A K M E C
    .exact ApQ _E 27 F P G L V B.2 A.1 A.2 T M E H C
private theorem Zo (C:AAj i v k r e w g a c x D h) (E:Aix i v k r e w g a c x D h)
 (A:h=256) (F:0<=NB) (G:8*k-4*w-34-31*i<=NB):0<=D06.value i v k r e g c x D+8394*NB:=by
 obtain ⟨H,T,U,V,W,b,K,L,d,M,N,O,f⟩:=C
 obtain ⟨B,P,j,l,m,n,o,p,q,s,t,Q,u,y,z,Ua⟩:=E
 have hg:0<g:=OD B A
 suffices ans:0<=(1)*k+(500005)*r+(-499999)*e+(-300501)*g+(456491)*i+(-608794)*v+(200335)*D+(1000001)*e+(150252)*c+(33576)*x+(8394)*NB by
  simp only[VY.value,D06,if_pos hg]
  exact AmP fun _J=>ApQ [r,e,g,k,v,i,x,c,D,0,0,NB] 28 _J ans
 by_contra! hn
 have S:1+(1)*k+(500005)*r+(-499999)*e+(-300501)*g+(456491)*i+(-608794)*v+(200335)*D+(1000001)*e+(150252)*c+(33576)*x+(8394)*NB≤0:=OC hn
 exact ApQ [r,e,g,k,v,i,x,c,D,w,h,NB] 29 S G A F H N O B P Q K L M
private theorem Zp (d:AAj i v k r e w g a c x D h) (f:Ah6 i v k r e w g a c x D h)
 (C:h=256) (F:0<=NB) (U:8*k-4*w-34-31*i<=NB):0<=D06.value i v k r e g c x D+8394*NB:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,NB,0,a]
 obtain ⟨O,m,T,j,W,S,n,G,l,b,H,o,p⟩:=d
 obtain ⟨V,K,P,Q,A,q,s,t,u,y,z,L,N,Ua,B,Ub,Uc,E⟩:=f
 have hg:0<g:=OD V C
 suffices ans:0<=(1)*k+(500005)*r+(-499999)*e+(-300501)*g+(456491)*i+(-608794)*v+(200335)*D+(1000001)*e+(150252)*c+(33576)*x+(8394)*NB by
  simp only[VY.value,D06,if_pos hg]
  exact AmP fun _J=>ApQ _E 28 _J ans
 by_contra! hn
 have M:1+(1)*k+(500005)*r+(-499999)*e+(-300501)*g+(456491)*i+(-608794)*v+(200335)*D+(1000001)*e+(150252)*c+(33576)*x+(8394)*NB≤0:=OC hn
 obtain E|E|E|E:=E
 .obtain A|A|A:=A
  .obtain B|B:=B
   .exact ApQ _E 30 M C F O H K Q A L.1 N B S G
   .exact ApQ _E 31 M C F O H K Q A L.1 N B W G
  .exact AZY _E 26 C A E
  .exact AYd _E 0 M U C F H K A T L.1 N E S G
 .obtain P|P:=P
  .obtain A|A|A:=A
   .obtain B|B:=B
    .exact ApQ _E 30 M C F O H K Q A L.1 N B S G
    .exact AYd _E 1 M C F O H K Q A T L.1 N B G
   .exact AZY _E 28 C P A
   .exact AYd _E 2 M U C F H K P A T L.1 N S G
  .obtain B|B:=B
   .exact AYd _E 3 M C F O H K P Q L.1 B E S G
   .exact AYd _E 4 M C F O H K P Q L.1 B E W G
 .exact AYd _E 5 M C F O H V K L.2 N j E G l b
 .exact AYd _E 6 M U C F H V K T L.1 N E G b
private theorem Zq (o:AAj i v k r e w g a c x D h) (p:Ah9 i v k r e w g a c x D h)
 (B:h=256) (K:0<=NB) (q:8*k-4*w-34-31*i<=NB):0<=D06.value i v k r e g c x D+8394*NB:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,NB,(r -e)/2,a]
 obtain ⟨O,m,f,S,s,t,u,C,L,V,F,M,Q⟩:=o
 obtain ⟨W,N,P,T,y,E,z,Ua,Ub,Uc,A,G,n,j,d⟩:=p
 have hg:0<g:=OD W B
 suffices ans:0<=(1)*k+(500005)*r+(-499999)*e+(-300501)*g+(456491)*i+(-608794)*v+(200335)*D+(1000001)*e+(150252)*c+(33576)*x+(8394)*NB by
  simp only[VY.value,D06,if_pos hg]
  exact AmP fun _J=>ApQ _E 28 _J ans
 by_contra! hn
 have H:1+(1)*k+(500005)*r+(-499999)*e+(-300501)*g+(456491)*i+(-608794)*v+(200335)*D+(1000001)*e+(150252)*c+(33576)*x+(8394)*NB≤0:=OC hn
 obtain E|E|E|E:=E
 .exact AYd _E 7 H B K O F M N T E G.1 j S C L
 .exact AYd _E 8 H B K O F W N E G.1 j S C L V
 .obtain b|b:=lt_or_ge ((r-e)/2) 359
  .obtain U|U:=lt_or_ge e 1
   .exact AYd _E 9 B b U m Q.2 W E f G.1 C L
   .obtain l|l:=lt_or_ge ((r-e)/2) 358
    .exact AYd _E 10 B l m Q.2 W E f G.1 s C L
    .obtain A|A|A|A:=A
     .exact AYd _E 11 H B b U K F M Q.2 N T E A G.1 C L
     .exact AYd _E 12 H U l K O F Q.1 N A G.1 n C L V
     .exact AYd _E 13 H B U K O F M W N A G.1 C L V
     .obtain d|d:=d
      .obtain P|P:=P
       .exact AYd _E 14 H B b U K F M Q.2 N P T E G.1 C L
       .exact AYd _E 15 H B U l K O F M Q.1 P T A d C
      .exact AYd _E 16 H B b U K F M Q.2 W E f G.1 d.1 C V
  .obtain A|A|A|A:=A
   .exact AYd _E 17 H B K O F M N T E A G.1 S C L
   .exact AYd _E 18 H b K O F Q.1 N A G.1 j S C L V
   .exact AYd _E 19 H B K O F M W N A G.1 S C L V
   .obtain P|P:=P
    .exact AYd _E 20 H B K O F M N P T E G.1 S C L
    .exact AYd _E 21 H B b K O F M Q.1 N P T A S C
 .exact AYd _E 22 H q B F M T E f G.1 n j S L V
theorem OU9 (height:h=256):D06.Afq 8394 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts NB pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact Zn base cur height pos floor
 .exact Zo base cur height pos floor
 .exact Zp base cur height pos floor
 .exact Zq base cur height pos floor
def Dz0:VY:=⟨1,8218,-8212,-4949,7502,-9999,3300,10001,2476,563⟩
private theorem Sz (m:AAj i v k r e w g a c x D h) (n:Ah5 i v k r e w g a c x D h)
 (H:h=64) (j:0<=NB) (S:8*k-4*w-34-31*i<=NB):0<=Dz0.value i v k r e g c x D+141*NB:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,NB,(r -e)/2]
 obtain ⟨L,o,T,p,E,b,l,d,q,F,O,U,P⟩:=m
 obtain ⟨C,V,Q,A,s,t,W,M,N,B⟩:=n
 have hg:¬0<g:=OD C H
 suffices ans:0<=(1)*k+(8218)*r+(-8212)*e+(-4949)*g+(7502)*i+(-9999)*v+(3300)*D+(10001)*0+(2476)*c+(563)*x+(141)*NB by
  simp only[VY.value,Dz0,if_neg hg]
  exact AmP fun _J=>BGK _E 15 _J ans
 by_contra! hn
 have G:1+(1)*k+(8218)*r+(-8212)*e+(-4949)*g+(7502)*i+(-9999)*v+(3300)*D+(10001)*0+(2476)*c+(563)*x+(141)*NB≤0:=OC hn
 obtain B|B|B:=B
 .obtain Q|Q:=Q
  .obtain K|K:=lt_or_ge ((r-e)/2) 0
   .exact VU _E 1 K P.2 E b
   .obtain N|N|N:=N
    .exact BGK _E 16 G H j O C.2 Q T N B E l d F
    .exact BGK _E 17 G S H L O C.2 V T N B E b F
    .obtain A|A:=A
     .exact BGK _E 18 G K j L O P.1 C.2 V Q A B d F
     .obtain f|f:=lt_or_ge ((r-e)/2) 1
      .exact VU _E 4 f P.2 A.1 E
      .exact BGK _E 19 G f j L O P.1 C.2 Q T N.2 B d F
  .obtain K|K:=lt_or_ge ((r-e)/2) 0
   .exact VU _E 1 K P.2 E b
   .obtain N|N|N:=N
    .exact BGK _E 20 G S H L O C.2 Q T N B E d F
    .exact BGK _E 17 G S H L O C.2 V T N B E b F
    .obtain A|A:=A
     .exact BGK _E 21 G K j L O P.1 C.2 Q A B b d F
     .obtain f|f:=lt_or_ge ((r-e)/2) 1
      .exact VU _E 4 f P.2 A.1 E
      .exact BGK _E 22 G f j L O P.1 C.2 A.1 A.2 T N.1 B F
 .obtain Q|Q:=Q
  .exact BGK _E 23 G H j O U C.2 Q T B E l d F
  .exact BGK _E 24 G S H L O U C.2 Q T B E d F
 .obtain M|M|M|M:=M
  .exact BGK _E 25 G S H L O C.2 V T M B E b F
  .exact APV _E 1 H M B
  .obtain K|K:=lt_or_ge ((r-e)/2) 0
   .exact VU _E 1 K P.2 E b
   .obtain A|A:=A
    .exact BGK _E 26 G S H K L O U P.1 C.2 V A M E F
    .exact BGK _E 27 G S H L O U C.2 A.1 A.2 T M E F
  .obtain K|K:=lt_or_ge ((r-e)/2) 0
   .exact VU _E 1 K P.2 E b
   .obtain A|A:=A
    .obtain W|W|W|W:=W
     .exact BGK _E 28 G S H L U C.2 V A W M B E F
     .exact BGK _E 29 G S H K L U P.1 C.2 V A W M B F
     .exact BGK _E 30 G S H U C.2 V A W T M B E F
     .exact BGK _E 31 G S H K L U P.1 C.2 V A W M B F
    .exact Akz _E 0 G S H L U C.2 A.1 A.2 T M B E F
private theorem T2 (C:AAj i v k r e w g a c x D h) (E:Aix i v k r e w g a c x D h)
 (A:h=64) (T:0<=NB) (F:8*k-4*w-34-31*i<=NB):0<=Dz0.value i v k r e g c x D+141*NB:=by
 obtain ⟨G,U,H,V,W,b,K,L,d,M,N,O,f⟩:=C
 obtain ⟨B,P,j,l,m,n,o,p,q,s,t,Q,u,y,z,Ua⟩:=E
 have hg:0<g:=OD B A
 suffices ans:0<=(1)*k+(8218)*r+(-8212)*e+(-4949)*g+(7502)*i+(-9999)*v+(3300)*D+(10001)*e+(2476)*c+(563)*x+(141)*NB by
  simp only[VY.value,Dz0,if_pos hg]
  exact AmP fun _J=>Akz [r,e,g,k,v,i,x,c,D,0,0,NB] 1 _J ans
 by_contra! hn
 have S:1+(1)*k+(8218)*r+(-8212)*e+(-4949)*g+(7502)*i+(-9999)*v+(3300)*D+(10001)*e+(2476)*c+(563)*x+(141)*NB≤0:=OC hn
 exact Akz [r,e,g,k,v,i,x,c,D,w,h,NB] 2 S F A G N O B P H Q K L M
private theorem T4 (d:AAj i v k r e w g a c x D h) (f:Ah6 i v k r e w g a c x D h)
 (B:h=64) (N:0<=NB) (T:8*k-4*w-34-31*i<=NB):0<=Dz0.value i v k r e g c x D+141*NB:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,NB,0,a]
 obtain ⟨P,m,Q,n,j,U,o,E,l,b,F,p,q⟩:=d
 obtain ⟨W,G,H,S,A,s,t,u,y,z,Ua,K,O,V,C,Ub,Uc,M⟩:=f
 have hg:0<g:=OD W B
 suffices ans:0<=(1)*k+(8218)*r+(-8212)*e+(-4949)*g+(7502)*i+(-9999)*v+(3300)*D+(10001)*e+(2476)*c+(563)*x+(141)*NB by
  simp only[VY.value,Dz0,if_pos hg]
  exact AmP fun _J=>Akz _E 1 _J ans
 by_contra! hn
 have L:1+(1)*k+(8218)*r+(-8212)*e+(-4949)*g+(7502)*i+(-9999)*v+(3300)*D+(10001)*e+(2476)*c+(563)*x+(141)*NB≤0:=OC hn
 obtain M|M|M|M:=M
 .obtain A|A|A:=A
  .obtain V|V:=V
   .obtain C|C:=C
    .exact Akz _E 3 L B N P F G S A K.1 O C U E
    .exact Akz _E 4 L B N P F G S A Q K.1 V C E
   .exact Akz _E 5 L T B N F G S A Q K.1 O V E
  .exact APV _E 14 B A M
  .exact Akz _E 6 L T B P F G A Q K.1 O M U E
 .obtain C|C:=C
  .obtain H|H:=H
   .obtain A|A|A:=A
    .exact Akz _E 3 L B N P F G S A K.1 O C U E
    .exact APV _E 16 B H A
    .exact Akz _E 7 L T B N F G H A K.1 O C U E
   .exact Akz _E 8 L B N P F G H S K.1 C M U E
  .obtain H|H:=H
   .obtain A|A|A:=A
    .exact Akz _E 9 L B N P F G S A Q K.1 O C E
    .exact APV _E 16 B H A
    .exact Akz _E 10 L T B P F G H A Q K.1 O C E
   .exact Akz _E 11 L B N P F G H S K.1 C M j E
 .exact Akz _E 12 L T B N F W G Q K.2 O M E l b
 .exact Akz _E 13 L T B N F W G Q K.1 O M E b
private theorem T7 (q:AAj i v k r e w g a c x D h) (s:Ah9 i v k r e w g a c x D h)
 (B:h=64) (K:0<=NB) (V:8*k-4*w-34-31*i<=NB):0<=Dz0.value i v k r e g c x D+141*NB:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,NB,(r -e)/2,a]
 obtain ⟨l,m,O,p,n,t,u,F,C,W,G,M,P⟩:=q
 obtain ⟨N,S,T,Q,y,A,z,Ua,Ub,Uc,L,E,b,d,Ud⟩:=s
 have hg:0<g:=OD N B
 suffices ans:0<=(1)*k+(8218)*r+(-8212)*e+(-4949)*g+(7502)*i+(-9999)*v+(3300)*D+(10001)*e+(2476)*c+(563)*x+(141)*NB by
  simp only[VY.value,Dz0,if_pos hg]
  exact AmP fun _J=>Akz _E 1 _J ans
 by_contra! hn
 have H:1+(1)*k+(8218)*r+(-8212)*e+(-4949)*g+(7502)*i+(-9999)*v+(3300)*D+(10001)*e+(2476)*c+(563)*x+(141)*NB≤0:=OC hn
 obtain A|A|A|A:=A
 .exact Akz _E 14 H B K l G M S Q A E.1 b d F C
 .exact Akz _E 15 H B K l G N S A E.1 b d F C W
 .obtain U|U:=lt_or_ge ((r-e)/2) 90
  .obtain f|f:=lt_or_ge i 1
   .exact APV _E 26 B U f m P.2 N A E.1 n F C
   .obtain j|j:=lt_or_ge e 1
    .exact APV _E 27 B U j m P.2 N A O E.1 F C
    .obtain L|L|L|L:=L
     .exact Akz _E 16 H V B U K G M P.2 Q A L E.1 n F C
     .exact Akz _E 17 H B f j K G N L E.1 b d F C W
     .exact Akz _E 18 H V B K G M N S O L E.1 F C W
     .obtain o|o:=lt_or_ge ((r-e)/2) 89
      .exact APV _E 31 B o m P.2 N A O E.1 n F C
      .exact Akz _E 19 H B f j o K G M P.1 Q A O E.1 F C
  .obtain T|T:=T
   .exact Akz _E 20 H V B K G M S T Q A O E.1 F C
   .exact Akz _E 21 H B U K l G M P.1 S T Q E.1 p F C
 .exact Akz _E 22 H V B G M Q A O E.1 b d p C W
theorem OSl (height:h=64):Dz0.Afq 141 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts NB pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact Sz base cur height pos floor
 .exact T2 base cur height pos floor
 .exact T4 base cur height pos floor
 .exact T7 base cur height pos floor
def DZm:VY:=⟨292,49860,-50144,-30877,45770,-61055,20585,100001,15440,3751⟩
private theorem T8 (n:AAj i v k r e w g a c x D h) (o:Ah5 i v k r e w g a c x D h)
 (L:h=16) (d:0<=NB) (O:8*k-4*w-34-31*i<=NB):0<=DZm.value i v k r e g c x D+901*NB:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,NB,(r -e)/2]
 obtain ⟨M,p,T,q,K,f,m,W,s,E,N,Q,P⟩:=n
 obtain ⟨C,U,j,A,t,u,B,H,S,F⟩:=o
 have hg:¬0<g:=OD C L
 suffices ans:0<=(292)*k+(49860)*r+(-50144)*e+(-30877)*g+(45770)*i+(-61055)*v+(20585)*D+(100001)*0+(15440)*c+(3751)*x+(901)*NB by
  simp only[VY.value,DZm,if_neg hg]
  exact AmP fun _J=>Akz _E 23 _J ans
 by_contra! hn
 have G:1+(292)*k+(49860)*r+(-50144)*e+(-30877)*g+(45770)*i+(-61055)*v+(20585)*D+(100001)*0+(15440)*c+(3751)*x+(901)*NB≤0:=OC hn
 obtain j|j:=j
 .obtain F|F|F:=F
  .obtain b|b:=lt_or_ge ((r-e)/2) 0
   .exact VU _E 1 b P.2 K f
   .obtain S|S|S:=S
    .exact Akz _E 24 G L d N C.2 j T S F K m W E
    .exact Akz _E 25 G O L b M N P.1 C.2 U T S F K E
    .obtain A|A:=A
     .obtain B|B|B|B:=B
      .exact Akz _E 26 G d M N C.2 A B S.1 F K W E
      .exact Akz _E 27 G b d M N P.1 C.2 A B S.1 F W E
      .exact Akz _E 28 G b d N P.1 C.2 B T S.2 F K W E
      .exact Akz _E 29 G b d M N P.1 C.2 A B S.1 F W E
     .obtain l|l:=lt_or_ge ((r-e)/2) 1
      .exact VU _E 4 l P.2 A.1 K
      .exact Akz _E 30 G l d M N P.1 C.2 A.1 A.2 T S.1 F E
  .exact Akz _E 31 G L d N Q C.2 j T F K m W E
  .obtain H|H|H|H:=H
   .obtain A|A:=A
    .exact Auj _E 0 G O L M N C.2 U A H F K f E
    .exact Auj _E 1 G O L M N C.2 A.1 A.2 T H F K E
   .exact _c3 _E 27 L H F
   .obtain V|V:=lt_or_ge ((r-e)/2) 0
    .exact VU _E 1 V P.2 K f
    .obtain A|A:=A
     .obtain B|B|B|B:=B
      .exact Auj _E 2 G O L M N Q C.2 U A B H K E
      .exact Auj _E 3 G O L V M N Q P.1 C.2 U A B H E
      .exact Auj _E 4 G O L N Q C.2 U A B T H K E
      .exact Auj _E 5 G O L V M N Q P.1 C.2 U A B H E
     .exact Auj _E 6 G O L M N Q C.2 A.1 A.2 T H K E
   .obtain V|V:=lt_or_ge ((r-e)/2) 0
    .exact VU _E 1 V P.2 K f
    .obtain A|A:=A
     .obtain B|B|B|B:=B
      .exact Auj _E 7 G O L M Q C.2 U A B H F K E
      .exact Auj _E 8 G O L V M Q P.1 C.2 U A B H F E
      .exact Auj _E 9 G O L Q C.2 U A B T H F K E
      .exact Auj _E 10 G O L V M Q P.1 C.2 U A B H F E
     .exact Auj _E 11 G O L M Q C.2 A.1 A.2 T H F K E
 .obtain F|F|F:=F
  .obtain b|b:=lt_or_ge ((r-e)/2) 0
   .exact VU _E 1 b P.2 K f
   .obtain S|S|S:=S
    .exact Auj _E 12 G O L M N C.2 j T S F K W E
    .exact Akz _E 25 G O L b M N P.1 C.2 U T S F K E
    .obtain A|A:=A
     .obtain B|B|B|B:=B
      .exact Akz _E 26 G d M N C.2 A B S.1 F K W E
      .exact Akz _E 27 G b d M N P.1 C.2 A B S.1 F W E
      .exact Akz _E 28 G b d N P.1 C.2 B T S.2 F K W E
      .exact Akz _E 29 G b d M N P.1 C.2 A B S.1 F W E
     .obtain l|l:=lt_or_ge ((r-e)/2) 1
      .exact VU _E 4 l P.2 A.1 K
      .exact Akz _E 30 G l d M N P.1 C.2 A.1 A.2 T S.1 F E
  .exact Auj _E 13 G O L M N Q C.2 j T F K W E
  .obtain H|H|H|H:=H
   .obtain A|A:=A
    .exact Auj _E 0 G O L M N C.2 U A H F K f E
    .exact Auj _E 1 G O L M N C.2 A.1 A.2 T H F K E
   .exact _c3 _E 27 L H F
   .obtain V|V:=lt_or_ge ((r-e)/2) 0
    .exact VU _E 1 V P.2 K f
    .obtain A|A:=A
     .obtain B|B|B|B:=B
      .exact Auj _E 2 G O L M N Q C.2 U A B H K E
      .exact Auj _E 3 G O L V M N Q P.1 C.2 U A B H E
      .exact Auj _E 4 G O L N Q C.2 U A B T H K E
      .exact Auj _E 5 G O L V M N Q P.1 C.2 U A B H E
     .exact Auj _E 6 G O L M N Q C.2 A.1 A.2 T H K E
   .obtain V|V:=lt_or_ge ((r-e)/2) 0
    .exact VU _E 1 V P.2 K f
    .obtain A|A:=A
     .obtain B|B|B|B:=B
      .exact Auj _E 7 G O L M Q C.2 U A B H F K E
      .exact Auj _E 8 G O L V M Q P.1 C.2 U A B H F E
      .exact Auj _E 9 G O L Q C.2 U A B T H F K E
      .exact Auj _E 10 G O L V M Q P.1 C.2 U A B H F E
     .exact Auj _E 11 G O L M Q C.2 A.1 A.2 T H F K E
private theorem T9 (C:AAj i v k r e w g a c x D h) (E:Aix i v k r e w g a c x D h)
 (A:h=16) (F:0<=NB) (G:8*k-4*w-34-31*i<=NB):0<=DZm.value i v k r e g c x D+901*NB:=by
 obtain ⟨H,T,U,V,W,b,K,L,d,M,N,O,f⟩:=C
 obtain ⟨B,P,j,l,m,n,o,p,q,s,t,Q,u,y,z,Ua⟩:=E
 have hg:0<g:=OD B A
 suffices ans:0<=(292)*k+(49860)*r+(-50144)*e+(-30877)*g+(45770)*i+(-61055)*v+(20585)*D+(100001)*e+(15440)*c+(3751)*x+(901)*NB by
  simp only[VY.value,DZm,if_pos hg]
  exact AmP fun _J=>Auj [r,e,g,k,v,i,x,c,D,0,0,NB] 14 _J ans
 by_contra! hn
 have S:1+(292)*k+(49860)*r+(-50144)*e+(-30877)*g+(45770)*i+(-61055)*v+(20585)*D+(100001)*e+(15440)*c+(3751)*x+(901)*NB≤0:=OC hn
 exact Auj [r,e,g,k,v,i,x,c,D,w,h,NB] 15 S G A F H N O B P Q K L M
private theorem TH (d:AAj i v k r e w g a c x D h) (f:Ah6 i v k r e w g a c x D h)
 (C:h=16) (F:0<=NB) (V:8*k-4*w-34-31*i<=NB):0<=DZm.value i v k r e g c x D+901*NB:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,NB,0,a]
 obtain ⟨N,m,T,j,W,S,n,G,l,b,H,o,p⟩:=d
 obtain ⟨U,K,P,Q,A,q,s,t,u,y,z,L,O,Ua,B,Ub,Uc,E⟩:=f
 have hg:0<g:=OD U C
 suffices ans:0<=(292)*k+(49860)*r+(-50144)*e+(-30877)*g+(45770)*i+(-61055)*v+(20585)*D+(100001)*e+(15440)*c+(3751)*x+(901)*NB by
  simp only[VY.value,DZm,if_pos hg]
  exact AmP fun _J=>Auj _E 14 _J ans
 by_contra! hn
 have M:1+(292)*k+(49860)*r+(-50144)*e+(-30877)*g+(45770)*i+(-61055)*v+(20585)*D+(100001)*e+(15440)*c+(3751)*x+(901)*NB≤0:=OC hn
 obtain E|E|E|E:=E
 .obtain A|A|A:=A
  .obtain B|B:=B
   .exact Auj _E 16 M C F N H K Q A L.1 O B S G
   .exact Auj _E 17 M C F N H K Q A L.1 O B W G
  .exact _c4 _E 10 C A E
  .exact Auj _E 18 M V C F H K A T L.1 O E S G
 .obtain P|P:=P
  .obtain A|A|A:=A
   .obtain B|B:=B
    .exact Auj _E 16 M C F N H K Q A L.1 O B S G
    .exact Auj _E 19 M C F N H K Q A T L.1 O B G
   .exact _c4 _E 12 C P A
   .exact Auj _E 20 M V C F H K P A T L.1 O S G
  .obtain B|B:=B
   .exact Auj _E 21 M C F N H K P Q L.1 B E S G
   .exact Auj _E 22 M C F N H K P Q L.1 B E W G
 .exact Auj _E 23 M C F N H U K L.2 O j E G l b
 .exact Auj _E 24 M C F N H U K T L.1 O E G b
private theorem TR (o:AAj i v k r e w g a c x D h) (p:Ah9 i v k r e w g a c x D h)
 (B:h=16) (K:0<=NB) (q:8*k-4*w-34-31*i<=NB):0<=DZm.value i v k r e g c x D+901*NB:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,NB,(r -e)/2,a]
 obtain ⟨N,m,b,Q,s,t,u,E,L,U,F,M,P⟩:=o
 obtain ⟨V,d,O,S,y,C,z,Ua,Ub,Uc,A,G,j,n,f⟩:=p
 have hg:0<g:=OD V B
 suffices ans:0<=(292)*k+(49860)*r+(-50144)*e+(-30877)*g+(45770)*i+(-61055)*v+(20585)*D+(100001)*e+(15440)*c+(3751)*x+(901)*NB by
  simp only[VY.value,DZm,if_pos hg]
  exact AmP fun _J=>Auj _E 14 _J ans
 by_contra! hn
 have H:1+(292)*k+(49860)*r+(-50144)*e+(-30877)*g+(45770)*i+(-61055)*v+(20585)*D+(100001)*e+(15440)*c+(3751)*x+(901)*NB≤0:=OC hn
 obtain C|C|C|C:=C
 .exact Auj _E 25 H B K N F M S C G.1 j n Q E L
 .exact Auj _E 26 H B K N F V C G.1 j n Q E L U
 .obtain W|W:=lt_or_ge ((r-e)/2) 23
  .obtain T|T:=lt_or_ge e 1
   .exact _c4 _E 21 B W T m P.2 V C b G.1 E L
   .obtain l|l:=lt_or_ge ((r-e)/2) 22
    .exact _c6 _E 5 B l m P.2 V C b G.1 s E L
    .obtain A|A|A|A:=A
     .exact Auj _E 27 H B W T K F M P.2 S C b A G.1 E L
     .exact Auj _E 28 H T l K N F P.1 A G.1 j n E L U
     .exact Auj _E 29 H B T K N F M V d A G.1 E L U
     .obtain f|f:=f
      .obtain O|O:=O
       .exact Auj _E 30 H B W T K F M P.2 O S C b G.1 E L
       .exact Auj _E 31 H B T l K N F M P.1 O S A f E
      .exact BTy _E 0 H B W T K F M P.2 V C b G.1 f.1 E U
  .obtain A|A|A|A:=A
   .exact BTy _E 1 H B K N F M d S C A G.1 Q E L
   .exact BTy _E 2 H B W K N F P.1 d C A G.1 Q E L U
   .exact BTy _E 3 H B K N F M V d A G.1 Q E L U
   .obtain O|O:=O
    .exact BTy _E 4 H B K N F M d O S C G.1 Q E L
    .exact BTy _E 5 H B W K N F M P.1 d O S A Q E
 .exact BTy _E 6 H q B m F M S C b G.1 j Q L U
theorem LFY (height:h=16):DZm.Afq 901 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts NB pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact T8 base cur height pos floor
 .exact T9 base cur height pos floor
 .exact TH base cur height pos floor
 .exact TR base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
section ProofsTEdgePart0x70
set_option maxHeartbeats 3700000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
set_option maxHeartbeats 5200000
section
def Dy2:VY:=⟨17,62,-79,-48,100,-94,32,42,24,4⟩
variable {i v k r e w g a c x D h NB:ℤ}
private theorem M5 (base:AAj i v k r e w g a c x D h) (cur:Ah5 i v k r e w g a c x D h)
 (height:h=4) (pos:0<=NB) (floor:8*k-4*w-34-31*i<=NB):
  0<=Dy2.value i v k r e g c x D+0*NB:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,Sr,Yk,VG⟩:=base
 obtain ⟨Ry,oT,XH,V7,tC,tU,t19,SO,t21,TN⟩:=cur
 have hg:¬0<g:=OD Ry height
 suffices answer:0<=17*k+62*r-79*e-48*g+100*i-94*v+32*D+24*c+4*x by
  simp only[VY.value,Dy2,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have KG:0<=-1-(17*k+62*r-79*e-48*g+100*i-94*v+32*D+24*c+4*x):=OC hn
 obtain UB|UB:=lt_or_ge ((r-e)/2) (0:ℤ)
 .linarith only[VG,t4,t5,UB]
 .obtain zz1|zz1:=lt_or_ge ((r-e)/2) (1:ℤ)
  .obtain V7|V7:=V7
   .obtain XH|XH:=XH
    .obtain t21|t21|t21:=t21
     .linarith only[height,t1,VG,XH,t2,t21,t4,t6,zz1]
     .obtain SO|SO|SO|SO:=SO
      .linarith only[KG,height,t0,Sr,VG,Ry,V7,SO,t21,t4,t7,t9,UB]
      .linarith only[height,SO,t21]
      .linarith only[KG,height,t0,Sr,Yk,VG,Ry,oT,V7,SO,t4,t9,UB]
      .obtain t19|t19|t19|t19:=t19
       .linarith only[VG,t19,t4,zz1]
       .linarith only[KG,height,t0,Yk,VG,Ry,oT,V7,t19,SO,t21,t9,UB,zz1]
       .linarith only[KG,height,Yk,VG,Ry,oT,V7,t19,SO,t4,t6,t9,zz1]
       .linarith only[KG,height,t0,Yk,VG,Ry,V7,t19,SO,t21,t9,UB]
     .obtain TN|TN|TN:=TN
      .obtain t19|t19|t19|t19:=t19
       .linarith only[VG,t19,t4,zz1]
       .linarith only[KG,t0,Sr,VG,Ry,V7,t19,TN,t6,t9,UB]
       .linarith only[t1,VG,t19,t2,t21,t4,t7,zz1]
       .linarith only[KG,t0,Sr,VG,Ry,V7,t19,t21,TN,t9,UB]
      .linarith only[height,t21,TN]
      .linarith only[height,t21,TN]
    .obtain t21|t21|t21:=t21
     .linarith only[height,VG,XH,t21,t4,zz1]
     .obtain SO|SO|SO|SO:=SO
      .linarith only[KG,height,t0,Sr,VG,Ry,V7,SO,t21,t4,t7,t9,UB]
      .linarith only[height,VG,XH,SO,t4,zz1]
      .linarith only[KG,height,t0,Sr,Yk,VG,Ry,oT,V7,SO,t4,t9,UB]
      .obtain t19|t19|t19|t19:=t19
       .linarith only[VG,t19,t4,zz1]
       .linarith only[KG,height,t0,Yk,VG,Ry,oT,V7,t19,SO,t21,t9,UB,zz1]
       .linarith only[KG,height,Sr,Yk,VG,Ry,oT,V7,t19,t21,t4,t9,zz1]
       .linarith only[KG,height,t0,Yk,VG,Ry,V7,t19,SO,t21,t9,UB]
     .obtain TN|TN|TN:=TN
      .obtain t19|t19|t19|t19:=t19
       .linarith only[VG,t19,t4,zz1]
       .linarith only[KG,t0,Sr,VG,Ry,V7,t19,t21,TN,t7,t9,UB]
       .linarith only[t1,VG,t19,t2,t21,t4,t7,zz1]
       .linarith only[KG,t0,Sr,VG,Ry,V7,t19,t21,TN,t9,UB]
      .linarith only[height,VG,XH,TN,t4,zz1]
      .linarith only[height,t21,TN]
   .linarith only[VG,V7,t4,zz1]
  .obtain XH|XH:=XH
   .obtain TN|TN|TN:=TN
    .linarith only[KG,t0,Sr,VG,Ry,t2,TN,t4,t6,t9,zz1]
    .linarith only[KG,height,t1,Sr,Yk,Ry,XH,t2,TN,t4,t7,t9]
    .obtain V7|V7:=V7
     .linarith only[KG,height,t0,Sr,Yk,VG,Ry,V7,TN,t4,t7,t9,zz1]
     .linarith only[KG,height,t0,Sr,Yk,VG,Ry,V7,t2,TN,t9,zz1]
   .obtain V7|V7:=V7
    .obtain TN|TN|TN:=TN
     .linarith only[KG,t0,Sr,VG,Ry,t2,TN,t4,t6,t9,zz1]
     .linarith only[KG,height,t0,Sr,Yk,Ry,XH,V7,TN,t4,t6,t9]
     .linarith only[KG,height,t0,Sr,Yk,VG,Ry,V7,TN,t4,t7,t9,zz1]
    .obtain TN|TN|TN:=TN
     .linarith only[KG,t0,Sr,VG,Ry,t2,TN,t4,t6,t9,zz1]
     .obtain tC|tC|tC:=tC
      .linarith only[KG,height,t0,Sr,Yk,Ry,XH,tC,TN,t4,t6,t9]
      .linarith only[KG,height,Sr,Yk,Ry,tC,t2,TN,t4,t6,t7,t9]
      .linarith only[KG,height,t0,Sr,Yk,Ry,tC,t2,TN,t4,t7,t9]
     .linarith only[KG,height,t0,Sr,Yk,VG,Ry,V7,t2,TN,t9,zz1]
private theorem M8 (base:AAj i v k r e w g a c x D h) (cur:Aix i v k r e w g a c x D h)
 (height:h=4) (pos:0<=NB) (floor:8*k-4*w-34-31*i<=NB):
  0<=Dy2.value i v k r e g c x D+0*NB:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,Sr,Yk,VG⟩:=base
 obtain ⟨Ry,oT,XH,V7,tC,tU,t19,SO,t21,TN,t23,t24,t25,t26,t27,t28⟩:=cur
 have hg:0<g:=OD Ry height
 suffices answer:0<=17*k+62*r-79*e-48*g+100*i-94*v+32*D+42*e+24*c+4*x by
  simp only[VY.value,Dy2,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have KG:0<=-1-(17*k+62*r-79*e-48*g+100*i-94*v+32*D+42*e+24*c+4*x):=OC hn
 obtain t25|t25:=t25
 .linarith only[KG,height,t0,Sr,Yk,Ry,t2,t24,t25,t4,t7,t9]
 .linarith only[KG,height,t0,Sr,Yk,Ry,t2,t25,t4,t6,t9]
private theorem M9 (base:AAj i v k r e w g a c x D h) (cur:Ah6 i v k r e w g a c x D h)
 (height:h=4) (pos:0<=NB) (floor:8*k-4*w-34-31*i<=NB):
  0<=Dy2.value i v k r e g c x D+0*NB:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,Sr,Yk,VG⟩:=base
 obtain ⟨Ry,oT,XH,V7,tC,tU,t19,SO,t21,TN,t23,t24,t25,t26,t27,t28,t29,tM⟩:=cur
 have hg:0<g:=OD Ry height
 suffices answer:0<=17*k+62*r-79*e-48*g+100*i-94*v+32*D+42*e+24*c+4*x by
  simp only[VY.value,Dy2,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have KG:0<=-1-(17*k+62*r-79*e-48*g+100*i-94*v+32*D+42*e+24*c+4*x):=OC hn
 obtain UB|UB:=lt_or_ge ((r-e)/2) (4:ℤ)
 .obtain zz1|zz1:=lt_or_ge ((r-e)/2) (0:ℤ)
  .linarith only[VG,t4,t5,zz1]
  .obtain t26|t26:=t26
   .obtain t27|t27:=t27
    .obtain tC|tC|tC:=tC
     .linarith only[KG,t0,Sr,VG,V7,tC,t24,t26,t27,t3,t7,zz1]
     .obtain tM|tM|tM|tM:=tM
      .linarith only[height,tC,tM]
      .linarith only[KG,t0,Sr,VG,tC,t24,t27,t3,tM,t7,t9,zz1]
      .linarith only[KG,height,t0,Sr,Ry,t24,t26,t27,tM,t4,t7,t8,t9]
      .linarith only[KG,height,Sr,VG,Ry,t24,t25,t27,tM,t4,t7,t9,UB]
     .linarith only[KG,height,t0,Sr,Ry,tC,t24,t25,t27,t4,t5,t7]
    .obtain tC|tC|tC:=tC
     .linarith only[KG,t0,Sr,V7,tC,t2,t24,t26,t27,t4,t7]
     .obtain tM|tM|tM|tM:=tM
      .linarith only[height,tC,tM]
      .linarith only[KG,t0,Sr,tC,t2,t24,t27,tM,t4,t7,t9]
      .linarith only[KG,height,t0,Sr,VG,Ry,t2,t24,t26,tM,t4,t7,t8,t9,UB]
      .linarith only[KG,height,t0,Sr,Ry,t2,t24,t26,tM,t4,t7,t9]
     .linarith only[KG,height,t0,Sr,Ry,tC,t2,t24,t25,t27,t4,t7]
   .obtain tC|tC|tC:=tC
    .linarith only[KG,height,t0,Sr,V7,tC,t2,t24,t25,t26,t4,t7]
    .obtain tM|tM|tM|tM:=tM
     .linarith only[height,tC,tM]
     .linarith only[KG,height,t0,t1,Sr,tC,t2,t24,t26,tM,t4,t7,t9]
     .linarith only[KG,height,t0,Sr,VG,Ry,t2,t24,t25,tM,t4,t7,t8,t9,UB]
     .linarith only[KG,height,Sr,VG,Ry,t2,t24,t25,tM,t4,t7,t9,UB]
    .linarith only[KG,height,t0,Sr,Ry,tC,t2,t24,t25,t4,t5,t7]
 .obtain zz1|zz1:=lt_or_ge v (1:ℤ)
  .linarith only[KG,height,t0,Sr,VG,V7,t24,t25,t4,t7,t9,UB,zz1]
  .obtain zz2|zz2:=lt_or_ge w (5:ℤ)
   .obtain XH|XH:=XH
    .linarith only[KG,height,t0,Sr,VG,oT,XH,V7,t2,t24,t25,UB,zz2]
    .obtain t29|t29:=t29
     .linarith only[height,XH,t29]
     .linarith only[KG,height,t0,Sr,VG,oT,XH,V7,t2,t24,t29,UB,zz2]
   .obtain XH|XH:=XH
    .linarith only[KG,height,Sr,XH,V7,t2,t24,t25,t4,t7,zz1,zz2]
    .obtain t29|t29:=t29
     .linarith only[height,XH,t29]
     .linarith only[KG,height,Sr,XH,V7,t2,t24,t29,t4,t7,zz1,zz2]
private theorem MM (base:AAj i v k r e w g a c x D h) (cur:Ah9 i v k r e w g a c x D h)
 (height:h=4) (pos:0<=NB) (floor:8*k-4*w-34-31*i<=NB):
  0<=Dy2.value i v k r e g c x D+0*NB:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,Sr,Yk,VG⟩:=base
 obtain ⟨Ry,oT,XH,V7,tC,tU,t19,SO,t21,TN,t23,t24,t25,t26,t27⟩:=cur
 have hg:0<g:=OD Ry height
 suffices answer:0<=17*k+62*r-79*e-48*g+100*i-94*v+32*D+42*e+24*c+4*x by
  simp only[VY.value,Dy2,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have KG:0<=-1-(17*k+62*r-79*e-48*g+100*i-94*v+32*D+42*e+24*c+4*x):=OC hn
 obtain UB|UB:=lt_or_ge ((r-e)/2) (6:ℤ)
 .obtain zz1|zz1:=lt_or_ge i (1:ℤ)
  .obtain tU|tU|tU|tU:=tU
   .linarith only[height,t1,VG,tU,t24,t25,t4,t8,UB,zz1]
   .linarith only[KG,height,t0,t1,Sr,Ry,tU,t24,t25,t4,t7,t8,t9]
   .linarith only[height,t1,VG,Ry,tU,t24,t4,t7,t8,UB,zz1]
   .linarith only[KG,height,t0,t1,Sr,Yk,V7,tU,t24,t25,t4,t5,t8]
  .obtain zz2|zz2:=lt_or_ge ((r-e)/2) (5:ℤ)
   .linarith only[height,t1,VG,Ry,t2,t24,t25,t4,t8,zz2]
   .obtain zz3|zz3:=lt_or_ge e (1:ℤ)
    .linarith only[height,t1,VG,Ry,t2,t24,t25,t8,UB,zz3]
    .obtain XH|XH:=XH
     .linarith only[KG,height,t0,t1,Sr,Yk,VG,XH,V7,t2,t24,t25,t4,t5,t7,t8,UB]
     .linarith only[KG,height,Sr,Yk,VG,XH,V7,t2,t24,t7,t8,zz1,zz2,zz3]
 .obtain t27|t27:=t27
  .linarith only[KG,height,t0,Sr,Yk,VG,V7,t24,t25,t27,t3,t7,t8,UB]
  .obtain XH|XH:=XH
   .linarith only[KG,height,t0,t1,Sr,Yk,XH,V7,t2,t24,t25,t27,t4,t5,t7,t8]
   .obtain t23|t23|t23|t23:=t23
    .linarith only[height,XH,t23]
    .linarith only[KG,height,t0,t1,Sr,Ry,t23,t24,t25,t4,t7,t8,t9]
    .linarith only[KG,height,t0,Sr,Yk,Ry,V7,t2,t23,t24,t27,t4,t7]
    .linarith only[KG,height,t0,Sr,Yk,VG,oT,XH,V7,t2,t23,t24,t27,UB]
theorem OJW (height:h=4):Dy2.Afq 0 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts NB pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact M5 base cur height pos floor
 .exact M8 base cur height pos floor
 .exact M9 base cur height pos floor
 .exact MM base cur height pos floor
end
theorem OVY {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {NB:ℚ}
 (ac:BK0 x h H y m db dp NB) (row:(H=16)):GRy x db dp NB:=by
 have heq:=row
 have hh:=ac.hh
 have yd:=ac.yd
 have MO:=Int.cast_le (R:=ℚ).mpr (ac.mass)
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,AG2,dn,AGO,ARd,KX⟩:=
    ac.BHA Dy2 0 (OJW (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
 simp only[VY.vZ,Dy2] at KX
 have A0N:=Int.cast_le (R:=ℚ).mpr KX
 have K3:=Int.cast_le (R:=ℚ).mpr (show d<= -4 by omega)
 push_cast at A0N K3 MO
 unfold GRy
 unfold LV at ie ic AGO yd ⊢
 linarith only[ii,iv,ik,ir,ie,ig,ic,A0N,K3,AGO,MO,yd,ARd]
section
def Dy3:VY:=⟨18,51,-69,-43,100,-55,29,37,22,3⟩
variable {i v k r e w g a c x D h NB:ℤ}
private theorem MN (base:AAj i v k r e w g a c x D h) (cur:Ah5 i v k r e w g a c x D h)
 (height:h=4) (pos:0<=NB) (floor:8*k-4*w-34-31*i<=NB):
  0<=Dy3.value i v k r e g c x D+0*NB:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,Sr,Yk,VG⟩:=base
 obtain ⟨Ry,oT,XH,V7,tC,tU,t19,SO,t21,TN⟩:=cur
 have hg:¬0<g:=OD Ry height
 suffices answer:0<=18*k+51*r-69*e-43*g+100*i-55*v+29*D+22*c+3*x by
  simp only[VY.value,Dy3,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have KG:0<=-1-(18*k+51*r-69*e-43*g+100*i-55*v+29*D+22*c+3*x):=OC hn
 obtain UB|UB:=lt_or_ge ((r-e)/2) (0:ℤ)
 .linarith only[VG,t4,t5,UB]
 .obtain V7|V7:=V7
  .obtain XH|XH:=XH
   .obtain t21|t21|t21:=t21
    .linarith only[KG,height,t0,Sr,Yk,Ry,XH,V7,t21,t4,t6,t9]
    .obtain SO|SO|SO|SO:=SO
     .linarith only[KG,height,t0,Sr,VG,Ry,oT,V7,SO,t21,t4,t9,UB]
     .linarith only[height,SO,t21]
     .linarith only[KG,height,t0,Sr,Yk,VG,Ry,oT,V7,SO,t4,t9,UB]
     .obtain t19|t19|t19|t19:=t19
      .linarith only[KG,height,t0,Yk,Ry,oT,V7,t19,SO,t21,t4,t9]
      .linarith only[KG,height,t0,Yk,VG,Ry,oT,V7,t19,SO,t21,t9,UB]
      .linarith only[KG,height,t0,Yk,Ry,oT,V7,t19,SO,t21,t4,t9]
      .linarith only[KG,height,t0,Yk,VG,Ry,V7,t19,SO,t21,t9,UB]
    .obtain TN|TN|TN:=TN
     .obtain t19|t19|t19|t19:=t19
      .linarith only[KG,t0,Sr,Ry,V7,t19,t21,TN,t4,t7,t9]
      .linarith only[KG,t0,Sr,VG,Ry,V7,t19,TN,t6,t9,UB]
      .linarith only[KG,t1,Sr,Ry,t19,t2,t21,TN,t4,t7,t9]
      .linarith only[KG,t0,Sr,VG,Ry,V7,t19,t21,TN,t9,UB]
     .linarith only[height,t21,TN]
     .linarith only[height,t21,TN]
   .obtain t21|t21|t21:=t21
    .linarith only[KG,height,t0,Sr,Yk,Ry,XH,V7,t21,t4,t6,t9]
    .obtain SO|SO|SO|SO:=SO
     .linarith only[KG,height,t0,Sr,VG,Ry,V7,SO,t21,t4,t7,t9,UB]
     .linarith only[height,SO,t21]
     .linarith only[KG,height,t0,Sr,Yk,VG,Ry,oT,V7,SO,t4,t9,UB]
     .obtain t19|t19|t19|t19:=t19
      .linarith only[KG,height,t0,Yk,Ry,oT,V7,t19,SO,t21,t4,t9]
      .linarith only[KG,height,t0,Yk,VG,Ry,oT,V7,t19,SO,t21,t9,UB]
      .linarith only[KG,height,t0,Yk,Ry,oT,V7,t19,SO,t21,t4,t9]
      .linarith only[KG,height,t0,Yk,VG,Ry,V7,t19,SO,t21,t9,UB]
    .obtain TN|TN|TN:=TN
     .obtain t19|t19|t19|t19:=t19
      .linarith only[KG,t0,Sr,Ry,V7,t19,t21,TN,t4,t7,t9]
      .linarith only[KG,t0,Sr,VG,Ry,V7,t19,TN,t6,t9,UB]
      .linarith only[KG,t1,Sr,Ry,t19,t2,t21,TN,t4,t7,t9]
      .linarith only[KG,t0,Sr,VG,Ry,V7,t19,t21,TN,t9,UB]
     .linarith only[height,t21,TN]
     .linarith only[height,t21,TN]
  .obtain XH|XH:=XH
   .obtain TN|TN|TN:=TN
    .linarith only[KG,t0,Sr,Ry,XH,V7,t2,TN,t4,t7,t9]
    .linarith only[KG,height,t0,Sr,Yk,Ry,XH,TN,t4,t6,t7,t9]
    .obtain SO|SO|SO|SO:=SO
     .linarith only[KG,height,t0,Sr,Ry,V7,t2,SO,TN,t4,t9]
     .linarith only[KG,height,t0,Sr,Yk,Ry,XH,SO,t4,t6,t7,t9]
     .linarith only[KG,height,t0,Sr,Yk,Ry,V7,t2,SO,t4,t9]
     .linarith only[KG,height,t0,Yk,Ry,V7,t2,SO,TN,t4,t9]
   .obtain TN|TN|TN:=TN
    .linarith only[KG,t0,Sr,Ry,XH,V7,t2,TN,t4,t7,t9]
    .obtain tC|tC|tC:=tC
     .linarith only[KG,height,t0,Sr,Yk,Ry,XH,tC,TN,t4,t6,t9]
     .linarith only[KG,height,t0,Sr,Yk,Ry,tC,TN,t4,t6,t7,t9]
     .linarith only[KG,height,t0,Sr,Yk,Ry,tC,t2,TN,t4,t6,t9]
    .obtain SO|SO|SO|SO:=SO
     .linarith only[KG,height,t0,Sr,Ry,V7,t2,SO,TN,t4,t9]
     .linarith only[height,SO,TN]
     .linarith only[KG,height,t0,Sr,Yk,Ry,V7,t2,SO,t4,t9]
     .linarith only[KG,height,t0,Yk,Ry,V7,t2,SO,TN,t4,t9]
private theorem MP (base:AAj i v k r e w g a c x D h) (cur:Aix i v k r e w g a c x D h)
 (height:h=4) (pos:0<=NB) (floor:8*k-4*w-34-31*i<=NB):
  0<=Dy3.value i v k r e g c x D+0*NB:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,Sr,Yk,VG⟩:=base
 obtain ⟨Ry,oT,XH,V7,tC,tU,t19,SO,t21,TN,t23,t24,t25,t26,t27,t28⟩:=cur
 have hg:0<g:=OD Ry height
 suffices answer:0<=18*k+51*r-69*e-43*g+100*i-55*v+29*D+37*e+22*c+3*x by
  simp only[VY.value,Dy3,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have KG:0<=-1-(18*k+51*r-69*e-43*g+100*i-55*v+29*D+37*e+22*c+3*x):=OC hn
 obtain t25|t25:=t25
 .linarith only[KG,height,t0,t1,Sr,Yk,Ry,t2,t24,t25,t4,t7,t9]
 .linarith only[KG,height,t0,Sr,Yk,Ry,t2,t25,t4,t6,t9]
private theorem MT (base:AAj i v k r e w g a c x D h) (cur:Ah6 i v k r e w g a c x D h)
 (height:h=4) (pos:0<=NB) (floor:8*k-4*w-34-31*i<=NB):
  0<=Dy3.value i v k r e g c x D+0*NB:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,Sr,Yk,VG⟩:=base
 obtain ⟨Ry,oT,XH,V7,tC,tU,t19,SO,t21,TN,t23,t24,t25,t26,t27,t28,t29,tM⟩:=cur
 have hg:0<g:=OD Ry height
 suffices answer:0<=18*k+51*r-69*e-43*g+100*i-55*v+29*D+37*e+22*c+3*x by
  simp only[VY.value,Dy3,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have KG:0<=-1-(18*k+51*r-69*e-43*g+100*i-55*v+29*D+37*e+22*c+3*x):=OC hn
 obtain UB|UB:=lt_or_ge ((r-e)/2) (4:ℤ)
 .obtain zz1|zz1:=lt_or_ge w (6:ℤ)
  .obtain zz2|zz2:=lt_or_ge ((r-e)/2) (0:ℤ)
   .linarith only[VG,t4,t5,zz2]
   .obtain t27|t27:=t27
    .obtain tC|tC|tC:=tC
     .linarith only[KG,height,t0,Sr,V7,tC,t24,t25,t27,t4,t5,t7]
     .obtain tM|tM|tM|tM:=tM
      .linarith only[height,tC,tM]
      .linarith only[KG,height,t0,Sr,VG,V7,tC,t27,t3,tM,t6,zz2]
      .linarith only[KG,height,t0,Sr,Ry,V7,t24,t25,t27,tM,t4,t7,t8]
      .linarith only[KG,height,Sr,VG,Ry,V7,t24,t25,t27,tM,t4,UB,zz1]
     .linarith only[KG,height,t0,Sr,Ry,tC,t24,t25,t27,t4,t5,zz1]
    .obtain tC|tC|tC:=tC
     .linarith only[KG,height,t0,Sr,V7,tC,t2,t24,t25,t27,t4,t7]
     .obtain tM|tM|tM|tM:=tM
      .linarith only[height,tC,tM]
      .linarith only[KG,height,t0,Sr,tC,t2,t27,tM,t4,t6,t9]
      .linarith only[KG,height,t0,Sr,Ry,t2,t24,t28,tM,t4,t8,t9,zz1]
      .linarith only[KG,height,Sr,VG,Ry,t2,t24,t25,tM,t4,t9,UB,zz1]
     .linarith only[KG,height,t0,Sr,Ry,tC,t2,t24,t25,t27,t4,zz1]
  .linarith only[t1,VG,t2,t24,t4,t7,UB,zz1]
 .obtain zz1|zz1:=lt_or_ge v (1:ℤ)
  .obtain t29|t29:=t29
   .linarith only[KG,height,t0,Sr,VG,V7,t24,t25,t29,t4,t7,UB,zz1]
   .linarith only[KG,height,t0,Sr,VG,V7,t24,t25,t29,t3,t7,UB,zz1]
  .obtain zz2|zz2:=lt_or_ge w (5:ℤ)
   .obtain t27|t27:=t27
    .linarith only[t27,zz1]
    .obtain t29|t29:=t29
     .linarith only[KG,height,t0,Sr,VG,oT,V7,t2,t24,t25,t29,UB,zz2]
     .obtain tC|tC|tC:=tC
      .linarith only[KG,height,t0,Sr,V7,tC,t2,t24,t25,t27,t4,t7]
      .linarith only[KG,height,t0,Sr,VG,oT,tC,t2,t24,t29,t9,UB,zz2]
      .linarith only[KG,height,t0,Sr,VG,oT,tC,t2,t24,t25,t29,UB,zz2]
   .obtain t27|t27:=t27
    .linarith only[t27,zz1]
    .obtain t29|t29:=t29
     .linarith only[KG,height,t0,Sr,V7,t24,t25,t29,t4,t7,zz1,zz2]
     .obtain tC|tC|tC:=tC
      .linarith only[KG,height,t0,Sr,V7,tC,t2,t24,t25,t27,t4,t7]
      .linarith only[KG,height,Sr,tC,t2,t24,t29,t4,t7,t9,zz1,zz2]
      .linarith only[KG,height,t0,Sr,tC,t24,t25,t29,t4,t7,zz1,zz2]
private theorem MZ (base:AAj i v k r e w g a c x D h) (cur:Ah9 i v k r e w g a c x D h)
 (height:h=4) (pos:0<=NB) (floor:8*k-4*w-34-31*i<=NB):
  0<=Dy3.value i v k r e g c x D+0*NB:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,Sr,Yk,VG⟩:=base
 obtain ⟨Ry,oT,XH,V7,tC,tU,t19,SO,t21,TN,t23,t24,t25,t26,t27⟩:=cur
 have hg:0<g:=OD Ry height
 suffices answer:0<=18*k+51*r-69*e-43*g+100*i-55*v+29*D+37*e+22*c+3*x by
  simp only[VY.value,Dy3,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have KG:0<=-1-(18*k+51*r-69*e-43*g+100*i-55*v+29*D+37*e+22*c+3*x):=OC hn
 obtain UB|UB:=lt_or_ge ((r-e)/2) (6:ℤ)
 .obtain zz1|zz1:=lt_or_ge i (1:ℤ)
  .obtain tU|tU|tU|tU:=tU
   .linarith only[height,t1,VG,tU,t24,t25,t4,t8,UB,zz1]
   .linarith only[KG,height,t0,t1,Sr,Ry,tU,t24,t25,t4,t7,t8,t9]
   .linarith only[height,t1,VG,Ry,tU,t24,t4,t7,t8,UB,zz1]
   .linarith only[KG,height,t0,t1,Sr,Yk,Ry,V7,tU,t24,t25,t4,t8]
  .obtain zz2|zz2:=lt_or_ge ((r-e)/2) (5:ℤ)
   .linarith only[height,t1,VG,Ry,t2,t24,t25,t4,t8,zz2]
   .obtain zz3|zz3:=lt_or_ge w (22:ℤ)
    .obtain t23|t23|t23|t23:=t23
     .linarith only[height,VG,t23,t24,t4,t8,UB,zz3]
     .linarith only[KG,height,t0,t1,Sr,Ry,t23,t24,t25,t4,t7,t8,t9]
     .linarith only[height,t1,VG,Ry,t2,t23,t24,t4,t7,t8,UB]
     .linarith only[KG,height,Sr,Yk,VG,Ry,t2,t23,t24,t8,t9,zz1,zz2,zz3]
    .obtain tU|tU|tU|tU:=tU
     .linarith only[KG,height,t1,Sr,Yk,VG,V7,tU,t2,t24,t25,t4,t7,t8,UB,zz1,zz2]
     .linarith only[KG,height,t0,t1,Sr,Ry,tU,t24,t25,t4,t7,t8,t9]
     .linarith only[height,t1,VG,tU,t2,t4,t7,UB,zz3]
     .linarith only[KG,height,t1,Sr,Yk,VG,V7,tU,t24,t25,t4,t8,zz1,zz2]
 .obtain XH|XH:=XH
  .linarith only[KG,height,t0,t1,Sr,Yk,XH,V7,t24,t25,t4,t7,t8]
  .obtain t23|t23|t23|t23:=t23
   .linarith only[KG,height,t0,t1,Sr,Yk,V7,t23,t24,t25,t4,t7,t8]
   .linarith only[KG,height,t0,t1,Sr,Ry,t23,t24,t25,t4,t7,t8,t9]
   .linarith only[KG,height,t0,t1,Sr,Yk,Ry,V7,t23,t24,t4,t7,t8]
   .obtain t27|t27:=t27
    .linarith only[KG,height,t0,Sr,Yk,VG,oT,XH,V7,t23,t27,t7,UB]
    .linarith only[KG,height,t0,Sr,Yk,VG,oT,XH,V7,t23,t24,t27,UB]
theorem OJX (height:h=4):Dy3.Afq 0 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts NB pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact MN base cur height pos floor
 .exact MP base cur height pos floor
 .exact MT base cur height pos floor
 .exact MZ base cur height pos floor
end
theorem OVZ {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {NB:ℚ}
 (ac:BK0 x h H y m db dp NB) (row:(H=16)):GRz x db dp NB:=by
 have heq:=row
 have hh:=ac.hh
 have yd:=ac.yd
 have MO:=Int.cast_le (R:=ℚ).mpr (ac.mass)
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,AG2,dn,AGO,ARd,KX⟩:=
    ac.BHA Dy3 0 (OJX (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
 simp only[VY.vZ,Dy3] at KX
 have A0N:=Int.cast_le (R:=ℚ).mpr KX
 have K3:=Int.cast_le (R:=ℚ).mpr (show d<= -4 by omega)
 push_cast at A0N K3 MO
 unfold GRz
 unfold LV at ie ic AGO yd ⊢
 linarith only[ii,iv,ik,ir,ie,ig,ic,A0N,K3,AGO,MO,yd,ARd]
section
def DzF:VY:=⟨0,1716,-1716,-1011,1495,-2100,674,0,506,123⟩
variable {i v k r e w g a c x D h NB:ℤ}
private theorem Q7 (base:AAj i v k r e w g a c x D h) (cur:Ah5 i v k r e w g a c x D h)
 (height:h=16) (pos:0<=NB) (floor:8*k-4*w-34-31*i<=NB):
  0<=DzF.value i v k r e g c x D+31*NB:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,Sr,Yk,VG⟩:=base
 obtain ⟨Ry,oT,XH,V7,tC,tU,t19,SO,t21,TN⟩:=cur
 have hg:¬0<g:=OD Ry height
 suffices answer:0<=1716*r-1716*e-1011*g+1495*i-2100*v+674*D+506*c+123*x+31*NB by
  simp only[VY.value,DzF,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have KG:0<=-1-(1716*r-1716*e-1011*g+1495*i-2100*v+674*D+506*c+123*x+31*NB):=OC hn
 obtain UB|UB:=lt_or_ge ((r-e)/2) (0:ℤ)
 .linarith only[VG,t4,t5,UB]
 .obtain zz1|zz1:=lt_or_ge ((r-e)/2) (1:ℤ)
  .obtain V7|V7:=V7
   .obtain XH|XH:=XH
    .obtain TN|TN|TN:=TN
     .linarith only[KG,pos,t0,Sr,VG,Ry,V7,TN,t9,UB]
     .linarith only[height,t1,VG,XH,t2,TN,t4,t6,zz1]
     .obtain SO|SO|SO|SO:=SO
      .linarith only[KG,pos,t0,Sr,VG,Ry,V7,SO,t9,UB]
      .linarith only[height,t1,VG,XH,t2,SO,t4,t6,zz1]
      .obtain t19|t19|t19|t19:=t19
       .linarith only[VG,t19,t4,zz1]
       .linarith only[KG,floor,height,t0,Sr,Yk,VG,Ry,oT,V7,t19,SO,t9,UB]
       .linarith only[KG,floor,height,Sr,Yk,VG,Ry,oT,V7,t19,SO,t4,t9,UB]
       .linarith only[KG,floor,height,t0,Sr,Yk,VG,Ry,oT,V7,t19,SO,t9,UB]
      .obtain t19|t19|t19|t19:=t19
       .linarith only[VG,t19,t4,zz1]
       .linarith only[KG,floor,height,t0,Yk,VG,Ry,oT,V7,t19,SO,TN,t9,UB]
       .linarith only[KG,floor,height,Yk,VG,Ry,oT,V7,t19,SO,TN,t4,t9,UB]
       .linarith only[KG,floor,height,t0,Yk,VG,Ry,V7,t19,SO,TN,t3,t9,UB]
    .obtain TN|TN|TN:=TN
     .linarith only[KG,pos,t0,Sr,VG,Ry,V7,TN,t9,UB]
     .linarith only[height,VG,XH,TN,t4,zz1]
     .obtain SO|SO|SO|SO:=SO
      .linarith only[KG,pos,t0,Sr,VG,Ry,V7,SO,t9,UB]
      .linarith only[height,VG,XH,SO,t4,zz1]
      .obtain t19|t19|t19|t19:=t19
       .linarith only[VG,t19,t4,zz1]
       .linarith only[KG,floor,height,t0,Sr,Yk,VG,Ry,oT,V7,t19,SO,t9,UB]
       .linarith only[KG,floor,height,Sr,Yk,VG,Ry,oT,V7,t19,SO,t4,t9,UB]
       .linarith only[KG,floor,height,t0,Sr,Yk,VG,Ry,oT,V7,t19,SO,t9,UB]
      .obtain t19|t19|t19|t19:=t19
       .linarith only[VG,t19,t4,zz1]
       .linarith only[KG,floor,height,t0,Yk,VG,Ry,oT,V7,t19,SO,TN,t9,UB]
       .linarith only[KG,floor,height,Yk,VG,Ry,oT,V7,t19,SO,TN,t4,t9,UB]
       .linarith only[KG,floor,height,t0,Yk,VG,Ry,V7,t19,SO,TN,t3,t9,UB]
   .linarith only[VG,V7,t4,zz1]
  .obtain XH|XH:=XH
   .obtain TN|TN|TN:=TN
    .linarith only[KG,floor,t0,Sr,VG,Ry,t2,TN,t7,t9,zz1]
    .linarith only[KG,height,pos,t0,Sr,Yk,Ry,XH,t2,TN,t4,t6,t9]
    .obtain SO|SO|SO|SO:=SO
     .linarith only[KG,floor,t0,Sr,VG,Ry,t2,SO,t7,t9,zz1]
     .linarith only[KG,height,pos,t0,Sr,Yk,Ry,XH,t2,SO,t4,t6,t9]
     .linarith only[KG,floor,height,t0,Sr,Yk,VG,Ry,oT,t2,SO,t4,t9,zz1]
     .linarith only[KG,floor,height,t0,Yk,VG,Ry,oT,t2,SO,TN,t4,t9,zz1]
   .obtain TN|TN|TN:=TN
    .linarith only[KG,pos,t0,Sr,VG,Ry,t2,TN,t9,zz1]
    .linarith only[KG,height,pos,t0,Sr,Yk,Ry,XH,t2,TN,t4,t9]
    .obtain SO|SO|SO|SO:=SO
     .linarith only[KG,floor,t0,Sr,VG,Ry,t2,SO,t7,t9,zz1]
     .linarith only[height,SO,TN]
     .linarith only[KG,floor,height,t0,Sr,Yk,VG,Ry,oT,t2,SO,t4,t9,zz1]
     .linarith only[KG,floor,height,t0,Yk,VG,Ry,oT,t2,SO,TN,t4,t9,zz1]
private theorem Q8 (base:AAj i v k r e w g a c x D h) (cur:Aix i v k r e w g a c x D h)
 (height:h=16) (pos:0<=NB) (floor:8*k-4*w-34-31*i<=NB):
  0<=DzF.value i v k r e g c x D+31*NB:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,Sr,Yk,VG⟩:=base
 obtain ⟨Ry,oT,XH,V7,tC,tU,t19,SO,t21,TN,t23,t24,t25,t26,t27,t28⟩:=cur
 have hg:0<g:=OD Ry height
 suffices answer:0<=1716*r-1716*e-1011*g+1495*i-2100*v+674*D+506*c+123*x+31*NB by
  simp only[VY.value,DzF,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have KG:0<=-1-(1716*r-1716*e-1011*g+1495*i-2100*v+674*D+506*c+123*x+31*NB):=OC hn
 linarith only[KG,height,pos,t0,Sr,Yk,Ry,t2,t24,t4,t9]
private theorem Q9 (base:AAj i v k r e w g a c x D h) (cur:Ah6 i v k r e w g a c x D h)
 (height:h=16) (pos:0<=NB) (floor:8*k-4*w-34-31*i<=NB):
  0<=DzF.value i v k r e g c x D+31*NB:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,Sr,Yk,VG⟩:=base
 obtain ⟨Ry,oT,XH,V7,tC,tU,t19,SO,t21,TN,t23,t24,t25,t26,t27,t28,t29,tM⟩:=cur
 have hg:0<g:=OD Ry height
 suffices answer:0<=1716*r-1716*e-1011*g+1495*i-2100*v+674*D+506*c+123*x+31*NB by
  simp only[VY.value,DzF,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have KG:0<=-1-(1716*r-1716*e-1011*g+1495*i-2100*v+674*D+506*c+123*x+31*NB):=OC hn
 obtain UB|UB:=lt_or_ge ((r-e)/2) (0:ℤ)
 .linarith only[VG,t4,t5,UB]
 .obtain zz1|zz1:=lt_or_ge ((r-e)/2) (1:ℤ)
  .obtain t26|t26:=t26
   .obtain t27|t27:=t27
    .obtain tC|tC|tC:=tC
     .linarith only[KG,height,pos,t0,Sr,VG,V7,tC,t26,t27,UB]
     .obtain tM|tM|tM|tM:=tM
      .linarith only[height,tC,tM]
      .linarith only[KG,pos,t0,Sr,VG,V7,tC,t27,tM,UB]
      .linarith only[height,t1,VG,Ry,t2,t24,tM,t4,t7,t8,zz1]
      .linarith only[height,t1,VG,Ry,t2,tM,t4,zz1]
     .linarith only[KG,pos,t0,Sr,VG,tC,t26,t27,t9,UB]
    .linarith only[VG,t27,t4,zz1]
   .linarith only[height,t1,VG,t2,t26,t4,zz1]
  .obtain t26|t26:=t26
   .obtain tC|tC|tC:=tC
    .linarith only[KG,height,pos,t0,Sr,VG,V7,tC,t2,t26,zz1]
    .obtain tM|tM|tM|tM:=tM
     .linarith only[height,tC,tM]
     .linarith only[KG,pos,t0,Sr,VG,V7,tC,t2,tM,zz1]
     .linarith only[KG,height,pos,t0,Sr,Ry,V7,t2,t24,t28,tM,t4,t7,t8]
     .linarith only[KG,height,pos,t0,Sr,Ry,V7,t2,t25,tM,t4]
    .linarith only[KG,height,pos,t0,Sr,Ry,tC,t2,t25,t4,t5]
   .obtain XH|XH:=XH
    .linarith only[KG,height,pos,t0,Sr,XH,V7,t2,t25,t26,t4]
    .obtain tM|tM|tM|tM:=tM
     .linarith only[KG,height,pos,t0,Sr,V7,t2,t25,t26,tM,t4]
     .linarith only[KG,pos,t0,Sr,VG,XH,t2,tM,t9,zz1]
     .linarith only[KG,height,pos,t0,Sr,Ry,V7,t2,t24,t28,tM,t4,t7,t8]
     .linarith only[KG,height,pos,t0,Sr,Ry,t2,t25,tM,t4,t9]
private theorem QL (base:AAj i v k r e w g a c x D h) (cur:Ah9 i v k r e w g a c x D h)
 (height:h=16) (pos:0<=NB) (floor:8*k-4*w-34-31*i<=NB):
  0<=DzF.value i v k r e g c x D+31*NB:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,Sr,Yk,VG⟩:=base
 obtain ⟨Ry,oT,XH,V7,tC,tU,t19,SO,t21,TN,t23,t24,t25,t26,t27⟩:=cur
 have hg:0<g:=OD Ry height
 suffices answer:0<=1716*r-1716*e-1011*g+1495*i-2100*v+674*D+506*c+123*x+31*NB by
  simp only[VY.value,DzF,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have KG:0<=-1-(1716*r-1716*e-1011*g+1495*i-2100*v+674*D+506*c+123*x+31*NB):=OC hn
 obtain UB|UB:=lt_or_ge ((r-e)/2) (22:ℤ)
 .obtain tU|tU|tU|tU:=tU
  .linarith only[height,t1,VG,tU,t2,t24,t25,t4,t8,UB]
  .linarith only[KG,floor,height,t1,Sr,Ry,tU,t2,t24,t25,t4,t7,t8,t9]
  .linarith only[height,t1,VG,Ry,tU,t2,t24,t4,t7,t8,UB]
  .linarith only[KG,floor,height,t1,Sr,Yk,V7,tU,t2,t24,t25,t4,t8,t9]
 .obtain zz1|zz1:=lt_or_ge ((r-e)/2) (23:ℤ)
  .obtain XH|XH:=XH
   .linarith only[height,t1,VG,XH,t2,t24,t25,t4,t8,zz1]
   .obtain t27|t27:=t27
    .linarith only[KG,height,pos,t0,Sr,Yk,VG,XH,V7,t27,UB]
    .obtain tU|tU|tU|tU:=tU
     .linarith only[height,XH,tU]
     .linarith only[KG,floor,height,t1,Sr,Ry,tU,t2,t24,t25,t4,t7,t8,t9]
     .linarith only[KG,height,pos,Sr,Yk,VG,Ry,V7,tU,t2,t24,t27,t4,t7,zz1]
     .linarith only[KG,floor,height,t1,Sr,Yk,XH,tU,t2,t24,t25,t4,t8,t9]
  .obtain XH|XH:=XH
   .linarith only[KG,height,pos,t0,t1,Sr,Yk,XH,V7,t24,t25,t4,t8]
   .linarith only[KG,height,pos,t0,Sr,Yk,VG,XH,V7,t2,zz1]
theorem OJz (height:h=16):DzF.Afq 31 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts NB pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact Q7 base cur height pos floor
 .exact Q8 base cur height pos floor
 .exact Q9 base cur height pos floor
 .exact QL base cur height pos floor
end
theorem Odx {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {NB:ℚ}
 (ac:BK0 x h H y m db dp NB) (row:(H=64/\ 14336<=y)):GR7 x db dp NB:=by
 have heq:=row.1
 have hh:=ac.hh
 have yd:=ac.yd
 have MO:=Int.cast_le (R:=ℚ).mpr ((ac.AiD heq).2)
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,AG2,dn,AGO,ARd,KX⟩:=
    ac.BHA DzF 31 (OJz (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
 simp only[VY.vZ,DzF] at KX
 have A0N:=Int.cast_le (R:=ℚ).mpr KX
 have K3:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
 push_cast at A0N K3 MO
 unfold GR7
 unfold LV at ie ic AGO yd ⊢
 linarith only[ii,iv,ik,ir,ie,ig,ic,A0N,K3,AGO,MO,yd,ARd]
theorem Rec {x:ℕ->ℚ} {h H y m:ℤ} {db dp τ:ℕ} {NB:ℚ}
 (ac:BK0 x h H y m db dp NB) (po:CLk x h H y m db dp NB τ) (row:(H=16)):up6 x db dp NB τ:=by
 have AwA:A4E x db dp NB τ 4 (LV x):=by
  apply C52 po
  .have UG:=ac.hh
   clear * - row UG
   omega
  .have K6:=ac.mass
   have BNa:=ac.AiD
   have z78:=Int.cast_le (R:=ℚ).mpr (show m<=y by clear * - K6 BNa row;omega)
   push_cast at z78
   linarith only[z78,ac.yd]
 have Bhk:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,AG2,dn,AGO,KX⟩:=ac.vZ uyC (Re9 (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
 simp only[VY.vZ,uyC] at KX
 have O7:=Int.cast_le (R:=ℚ).mpr KX
 have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -4 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 32<=y by omega)
 have MO:=Int.cast_le (R:=ℚ).mpr mass
 push_cast at O7 ds low MO
 left;refine ⟨AwA,?_⟩;refine ⟨OVY ac row,OVZ ac row,?_,?_⟩
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,AG2,dn,AGO,ARd,KX⟩:=
    ac.BHA ux7 0 (Rda (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,ux7] at KX
  have A8S:=Int.cast_le (R:=ℚ).mpr KX
  have K5:=Int.cast_le (R:=ℚ).mpr (show d<= -4 by omega)
  push_cast at A8S K5
  unfold LV at ie ic AGO yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,A8S,K5,AGO,MO,yd,ARd]
 refine ⟨by linarith only[low,yd],?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,O7,ds,AGO,MO,yd]
theorem Ren {x:ℕ->ℚ} {h H y m:ℤ} {db dp τ:ℕ} {NB:ℚ}
 (ac:BK0 x h H y m db dp NB) (po:CLk x h H y m db dp NB τ) (row:(H=32/\ y<=18560/\ 3*m<=17408+1*y)):up6 x db dp NB τ:=by
 have AwA:A4E x db dp NB τ 8 (((17408+LV x)/3)):=by
  apply C52 po
  .have UG:=ac.hh
   clear * - row UG
   omega
  .have K6:=ac.mass
   have BNa:=ac.AiD
   have z78:=Int.cast_le (R:=ℚ).mpr (show 3*m<=17408+y by clear * - K6 BNa row;omega)
   push_cast at z78
   linarith only[z78,ac.yd]
 have L5:=SC5 ac row
 have Bhk:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yh,uhy⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,AG2,dn,AGO,KX⟩:=ac.vZ uyD (RfG (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
 simp only[VY.vZ,uyD] at KX
 have O7:=Int.cast_le (R:=ℚ).mpr KX
 have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -8 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 64<=y by omega)
 have high:=Int.cast_le (R:=ℚ).mpr (show y<=18560 by omega)
 have MO:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at O7 ds low MO high
 right;left;refine ⟨AwA,?_⟩;refine ⟨?_,?_⟩
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,AG2,dn,AGO,ARd,KX⟩:=ac.BHA Dzy 0 (OSj (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,Dzy] at KX
  have K8:=Int.cast_le (R:=ℚ).mpr KX
  have Kj:=Int.cast_le (R:=ℚ).mpr (show d<= -8 by omega)
  push_cast at K8 Kj
  linarith only[ii,iv,ik,ir,ie,ig,ic,K8,Kj,AGO,yd,ARd,MO]
 refine ⟨?_,?_⟩
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,AG2,dn,AGO,ARd,KX⟩:=ac.BHA Dzw 105 (OSh (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,Dzw] at KX
  have K4:=Int.cast_le (R:=ℚ).mpr KX
  have K3:=Int.cast_le (R:=ℚ).mpr (show d<= -8 by omega)
  push_cast at K4 K3
  linarith only[ii,iv,ik,ir,ie,ig,ic,K4,K3,AGO,MO,yd,ARd]
 refine ⟨L5,?_⟩;refine ⟨by linarith only[low,yd],by linarith only[high,yd],?_,?_,?_,?_,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,O7,ds,AGO,MO,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,AG2,dn,AGO,KX⟩:=ac.vZ uxp (Riw (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,uxp] at KX
  have O7:=Int.cast_le (R:=ℚ).mpr KX
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -8 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 64<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=18560 by omega)
  have MO:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at O7 ds low MO high
  linarith only[ii,iv,ik,ir,ie,ig,ic,O7,ds,AGO,MO,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,AG2,dn,AGO,KX⟩:=ac.vZ uvF (Mtk (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,uvF] at KX
  have O7:=Int.cast_le (R:=ℚ).mpr KX
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -8 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 64<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=18560 by omega)
  have MO:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at O7 ds low MO high
  linarith only[ii,iv,ik,ir,ie,ig,ic,O7,ds,AGO,MO,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,AG2,dn,AGO,KX⟩:=ac.vZ uxo (Riv (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,uxo] at KX
  have O7:=Int.cast_le (R:=ℚ).mpr KX
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -8 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 64<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=18560 by omega)
  have MO:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at O7 ds low MO high
  linarith only[ii,iv,ik,ir,ie,ig,ic,O7,ds,AGO,MO,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,AG2,dn,AGO,KX⟩:=ac.vZ uvG (Mtl (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,uvG] at KX
  have O7:=Int.cast_le (R:=ℚ).mpr KX
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -8 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 64<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=18560 by omega)
  have MO:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at O7 ds low MO high
  linarith only[ii,iv,ik,ir,ie,ig,ic,O7,ds,AGO,MO,yd]
theorem Reo {x:ℕ->ℚ} {h H y m:ℤ} {db dp τ:ℕ} {NB:ℚ}
 (ac:BK0 x h H y m db dp NB) (po:CLk x h H y m db dp NB τ) (row:(H=32/\ 18624<=y)):up6 x db dp NB τ:=by
 have AwA:A4E x db dp NB τ 8 (LV x):=by
  apply C52 po
  .have UG:=ac.hh
   clear * - row UG
   omega
  .have K6:=ac.mass
   have BNa:=ac.AiD
   have z78:=Int.cast_le (R:=ℚ).mpr (show m<=y by clear * - K6 BNa row;omega)
   push_cast at z78
   linarith only[z78,ac.yd]
 have L5:=SDB ac row
 have Bhk:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,AG2,dn,AGO,KX⟩:=ac.vZ uyK (RfH (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
 simp only[VY.vZ,uyK] at KX
 have O7:=Int.cast_le (R:=ℚ).mpr KX
 have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -8 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 18624<=y by omega)
 have MO:=Int.cast_le (R:=ℚ).mpr mass
 push_cast at O7 ds low MO
 right;right;left;refine ⟨AwA,?_⟩;refine ⟨?_,?_⟩
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,AG2,dn,AGO,ARd,KX⟩:=ac.BHA Dzz 0 (OSk (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,Dzz] at KX
  have K8:=Int.cast_le (R:=ℚ).mpr KX
  have Kj:=Int.cast_le (R:=ℚ).mpr (show d<= -8 by omega)
  push_cast at K8 Kj
  linarith only[ii,iv,ik,ir,ie,ig,ic,K8,Kj,AGO,yd,ARd,MO]
 refine ⟨?_,?_⟩
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,AG2,dn,AGO,ARd,KX⟩:=ac.BHA Dzx 17740 (OSi (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,Dzx] at KX
  have K4:=Int.cast_le (R:=ℚ).mpr KX
  have K3:=Int.cast_le (R:=ℚ).mpr (show d<= -8 by omega)
  push_cast at K4 K3
  linarith only[ii,iv,ik,ir,ie,ig,ic,K4,K3,AGO,MO,yd,ARd]
 refine ⟨L5,?_⟩;refine ⟨by linarith only[low,yd],?_,?_,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,O7,ds,AGO,MO,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,AG2,dn,AGO,KX⟩:=ac.vZ uvF (Mtk (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,uvF] at KX
  have O7:=Int.cast_le (R:=ℚ).mpr KX
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -8 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 18624<=y by omega)
  have MO:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at O7 ds low MO
  linarith only[ii,iv,ik,ir,ie,ig,ic,O7,ds,AGO,MO,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,AG2,dn,AGO,KX⟩:=ac.vZ uvG (Mtl (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,uvG] at KX
  have O7:=Int.cast_le (R:=ℚ).mpr KX
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -8 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 18624<=y by omega)
  have MO:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at O7 ds low MO
  linarith only[ii,iv,ik,ir,ie,ig,ic,O7,ds,AGO,MO,yd]
theorem Rep {x:ℕ->ℚ} {h H y m:ℤ} {db dp τ:ℕ} {NB:ℚ}
 (ac:BK0 x h H y m db dp NB) (po:CLk x h H y m db dp NB τ) (row:(H=64/\ y<=2560)):up6 x db dp NB τ:=by
 have AwA:A4E x db dp NB τ 16 (((40+11*LV x)/20)):=by
  apply C52 po
  .have UG:=ac.hh
   clear * - row UG
   omega
  .have K6:=ac.mass
   have BNa:=ac.AiD
   have z78:=Int.cast_le (R:=ℚ).mpr (show 20*m<=40+11*y by clear * - K6 BNa row;omega)
   push_cast at z78
   linarith only[z78,ac.yd]
 have Bhk:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yh⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,AG2,dn,AGO,KX⟩:=ac.vZ uyL (RfI (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
 simp only[VY.vZ,uyL] at KX
 have O7:=Int.cast_le (R:=ℚ).mpr KX
 have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 128<=y by omega)
 have high:=Int.cast_le (R:=ℚ).mpr (show y<=2560 by omega)
 have MO:=Int.cast_le (R:=ℚ).mpr mass
 push_cast at O7 ds low MO high
 right;right;right;left;refine ⟨AwA,?_⟩;refine ⟨?_,?_⟩
 .have AIl:=ac.AiD (by omega)
  have tip:=Int.cast_le (R:=ℚ).mpr (show 20*m<=40+11*y by omega)
  push_cast at tip
  obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,AG2,dn,AGO,ARd,KX⟩:=ac.BHA Dzv 0 (OSg (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,Dzv] at KX
  have K4:=Int.cast_le (R:=ℚ).mpr KX
  have K3:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  push_cast at K4 K3
  linarith only[ii,iv,ik,ir,ie,ig,ic,K4,K3,AGO,MO,yd,ARd,tip]
 refine ⟨by linarith only[low,yd],by linarith only[high,yd],?_,?_,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,O7,ds,AGO,MO,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,AG2,dn,AGO,KX⟩:=ac.vZ ur1 (H9t (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,ur1] at KX
  have O7:=Int.cast_le (R:=ℚ).mpr KX
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 128<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=2560 by omega)
  have MO:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at O7 ds low MO high
  linarith only[ii,iv,ik,ir,ie,ig,ic,O7,ds,AGO,MO,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,AG2,dn,AGO,KX⟩:=ac.vZ ur2 (H9u (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,ur2] at KX
  have O7:=Int.cast_le (R:=ℚ).mpr KX
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 128<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=2560 by omega)
  have MO:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at O7 ds low MO high
  linarith only[ii,iv,ik,ir,ie,ig,ic,O7,ds,AGO,MO,yd]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgePart0x70
section ProofsTEdgePart3x70
set_option maxHeartbeats 3700000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
set_option maxHeartbeats 5300000
section
def Dyy:VY:=⟨8,932,-927,-566,542,-1813,378,1959,289,90⟩
variable {i v k r e w g a c x D h NB:ℤ}
private theorem L6 (base:AAj i v k r e w g a c x D h) (cur:Ah5 i v k r e w g a c x D h)
 (act:0<g ->i<=e) (height:h=128) (pos:0<=NB) (floor:8*k-4*w-34-31*i<=NB):
  0<=Dyy.value i v k r e g c x D+17*NB:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,Sr,Yk,VG⟩:=base
 obtain ⟨Ry,oT,XH,V7,tC,tU,t19,SO,t21,TN⟩:=cur
 have hg:¬0<g:=OD Ry height
 suffices answer:0<=8*k+932*r-927*e-566*g+542*i-1813*v+378*D+289*c+90*x+17*NB by
  simp only[VY.value,Dyy,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have KG:0<=-1-(8*k+932*r-927*e-566*g+542*i-1813*v+378*D+289*c+90*x+17*NB):=OC hn
 obtain UB|UB:=lt_or_ge ((r-e)/2) (0:ℤ)
 .linarith only[VG,t4,t5,UB]
 .obtain zz1|zz1:=lt_or_ge ((r-e)/2) (1:ℤ)
  .obtain V7|V7:=V7
   .obtain XH|XH:=XH
    .obtain TN|TN|TN:=TN
     .linarith only[KG,pos,t0,Sr,VG,Ry,XH,V7,TN,t5,t7,t9,UB]
     .linarith only[height,t1,VG,XH,t2,TN,t4,t6,zz1]
     .obtain SO|SO|SO|SO:=SO
      .linarith only[KG,pos,t0,Sr,VG,Ry,XH,V7,SO,t5,t7,t9,UB]
      .linarith only[height,t1,VG,XH,t2,SO,t4,t6,zz1]
      .linarith only[KG,floor,height,Sr,Yk,VG,Ry,oT,V7,t2,SO,t4,t9,UB]
      .linarith only[KG,floor,height,Yk,VG,Ry,oT,V7,t2,SO,TN,t4,t9,UB]
    .obtain TN|TN|TN:=TN
     .linarith only[KG,pos,t0,Sr,VG,Ry,V7,TN,t3,t6,t9,UB]
     .linarith only[height,VG,XH,TN,t4,zz1]
     .obtain SO|SO|SO|SO:=SO
      .linarith only[KG,floor,height,pos,t0,Sr,VG,Ry,V7,SO,TN,t3,t5,t7,t9,UB]
      .linarith only[height,VG,XH,SO,t4,zz1]
      .linarith only[KG,floor,height,Sr,Yk,VG,Ry,oT,V7,t2,SO,t4,t9,UB]
      .linarith only[KG,floor,height,Yk,VG,Ry,oT,V7,t2,SO,TN,t4,t9,UB]
   .linarith only[VG,V7,t4,zz1]
  .obtain XH|XH:=XH
   .obtain TN|TN|TN:=TN
    .linarith only[KG,pos,t0,Sr,VG,Ry,t2,TN,t3,t6,t9,zz1]
    .linarith only[KG,height,pos,t0,Sr,Yk,Ry,XH,t2,TN,t4,t6,t9]
    .obtain SO|SO|SO|SO:=SO
     .linarith only[KG,height,pos,t0,Sr,VG,Ry,oT,t2,SO,TN,t3,t9,zz1]
     .linarith only[height,SO,TN]
     .linarith only[KG,floor,height,t0,Sr,Yk,VG,Ry,oT,t2,SO,t4,t9,zz1]
     .linarith only[KG,floor,height,t0,Yk,VG,Ry,oT,t2,SO,TN,t4,t9,zz1]
   .obtain TN|TN|TN:=TN
    .linarith only[KG,pos,t0,Sr,VG,Ry,t2,TN,t3,t6,t9,zz1]
    .linarith only[KG,height,pos,t0,Sr,Yk,Ry,XH,t2,TN,t4,t7,t9]
    .obtain SO|SO|SO|SO:=SO
     .linarith only[KG,floor,height,t0,Sr,VG,Ry,t2,SO,TN,t3,t7,t9,zz1]
     .linarith only[KG,height,pos,t0,Sr,Yk,Ry,XH,t2,SO,t4,t7,t9]
     .linarith only[KG,floor,height,t0,Sr,Yk,VG,Ry,oT,t2,SO,t4,t9,zz1]
     .linarith only[KG,floor,height,t0,Yk,VG,Ry,oT,t2,SO,TN,t4,t9,zz1]
private theorem L7 (base:AAj i v k r e w g a c x D h) (cur:Aix i v k r e w g a c x D h)
 (act:0<g ->i<=e) (height:h=128) (pos:0<=NB) (floor:8*k-4*w-34-31*i<=NB):
  0<=Dyy.value i v k r e g c x D+17*NB:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,Sr,Yk,VG⟩:=base
 obtain ⟨Ry,oT,XH,V7,tC,tU,t19,SO,t21,TN,t23,t24,t25,t26,t27,t28⟩:=cur
 have hg:0<g:=OD Ry height
 have gi:=act hg
 suffices answer:0<=8*k+932*r-927*e-566*g+542*i-1813*v+378*D+1959*e+289*c+90*x+17*NB by
  simp only[VY.value,Dyy,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have KG:0<=-1-(8*k+932*r-927*e-566*g+542*i-1813*v+378*D+1959*e+289*c+90*x+17*NB):=OC hn
 linarith only[KG,height,pos,t0,Sr,Yk,Ry,t2,t24,t3,t6,t9]
private theorem L8 (base:AAj i v k r e w g a c x D h) (cur:Ah6 i v k r e w g a c x D h)
 (act:0<g ->i<=e) (height:h=128) (pos:0<=NB) (floor:8*k-4*w-34-31*i<=NB):
  0<=Dyy.value i v k r e g c x D+17*NB:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,Sr,Yk,VG⟩:=base
 obtain ⟨Ry,oT,XH,V7,tC,tU,t19,SO,t21,TN,t23,t24,t25,t26,t27,t28,t29,tM⟩:=cur
 have hg:0<g:=OD Ry height
 have gi:=act hg
 suffices answer:0<=8*k+932*r-927*e-566*g+542*i-1813*v+378*D+1959*e+289*c+90*x+17*NB by
  simp only[VY.value,Dyy,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have KG:0<=-1-(8*k+932*r-927*e-566*g+542*i-1813*v+378*D+1959*e+289*c+90*x+17*NB):=OC hn
 obtain tC|tC|tC:=tC
 .linarith only[KG,height,pos,t0,Sr,oT,V7,tC,t2,t24,t25,t5,t7]
 .obtain XH|XH:=XH
  .linarith only[height,XH,tC]
  .obtain tM|tM|tM|tM:=tM
   .linarith only[height,tC,tM]
   .obtain t27|t27:=t27
    .linarith only[KG,height,pos,t0,Sr,oT,tC,t24,t27,tM,t5,t7,t9]
    .linarith only[KG,height,pos,t0,Sr,oT,tC,t2,t24,t27,tM,t7,t9]
   .linarith only[KG,height,pos,t0,Sr,Ry,oT,t2,t24,t25,tM,t7,t8,t9]
   .linarith only[KG,height,pos,t0,Sr,Ry,oT,t2,t24,t25,tM,t7,t9]
 .linarith only[KG,height,pos,t0,Sr,Ry,oT,tC,t2,t24,t25,t5,t7]
private theorem L9 (base:AAj i v k r e w g a c x D h) (cur:Ah9 i v k r e w g a c x D h)
 (act:0<g ->i<=e) (height:h=128) (pos:0<=NB) (floor:8*k-4*w-34-31*i<=NB):
  0<=Dyy.value i v k r e g c x D+17*NB:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,Sr,Yk,VG⟩:=base
 obtain ⟨Ry,oT,XH,V7,tC,tU,t19,SO,t21,TN,t23,t24,t25,t26,t27⟩:=cur
 have hg:0<g:=OD Ry height
 have gi:=act hg
 suffices answer:0<=8*k+932*r-927*e-566*g+542*i-1813*v+378*D+1959*e+289*c+90*x+17*NB by
  simp only[VY.value,Dyy,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have KG:0<=-1-(8*k+932*r-927*e-566*g+542*i-1813*v+378*D+1959*e+289*c+90*x+17*NB):=OC hn
 obtain UB|UB:=lt_or_ge ((r-e)/2) (180:ℤ)
 .obtain zz1|zz1:=lt_or_ge e (1:ℤ)
  .obtain tU|tU|tU|tU:=tU
   .linarith only[gi,height,t1,VG,tU,t24,t25,t8,UB,zz1]
   .linarith only[KG,floor,height,t1,Sr,Ry,tU,t2,t24,t25,t3,t7,t8,t9]
   .linarith only[gi,height,t1,VG,Ry,tU,t24,t7,t8,UB,zz1]
   .linarith only[KG,floor,height,t1,Sr,Yk,tU,t2,t24,t25,t3,t7,t8,t9]
  .obtain zz2|zz2:=lt_or_ge ((r-e)/2) (179:ℤ)
   .obtain tU|tU|tU|tU:=tU
    .linarith only[height,t1,VG,tU,t2,t24,t25,t4,t8,zz2]
    .linarith only[KG,floor,height,pos,t0,Sr,Ry,tU,t2,t24,t25,t7,t8,t9,zz1]
    .linarith only[height,t1,VG,Ry,tU,t2,t24,t4,t7,t8,zz2]
    .linarith only[KG,floor,height,t1,Sr,Yk,tU,t2,t24,t25,t7,t8,t9,zz1]
   .obtain zz3|zz3:=lt_or_ge i (1:ℤ)
    .obtain XH|XH:=XH
     .linarith only[height,t1,VG,XH,t24,t25,t4,t8,UB,zz3]
     .obtain t27|t27:=t27
      .linarith only[KG,height,pos,t0,Sr,Yk,VG,XH,V7,t24,t27,t7,t8,zz1,zz2]
      .obtain tU|tU|tU|tU:=tU
       .linarith only[KG,floor,height,t0,Sr,Yk,V7,tU,t2,t24,t25,t27,t6,zz1]
       .linarith only[KG,height,pos,t0,Sr,VG,XH,V7,tU,t2,t24,t27,t7,zz1,zz2]
       .linarith only[KG,height,pos,Sr,Yk,VG,Ry,V7,tU,t24,t27,t4,t7,UB,zz3]
       .linarith only[KG,floor,height,pos,t0,Sr,Yk,VG,Ry,XH,V7,tU,t2,t24,t25,t27,t7,zz1,zz2]
    .obtain XH|XH:=XH
     .linarith only[height,t1,VG,XH,t2,t24,t25,t4,t8,UB]
     .linarith only[KG,height,pos,Sr,Yk,VG,XH,V7,t2,t24,t7,t8,zz1,zz2,zz3]
 .obtain XH|XH:=XH
  .linarith only[KG,height,pos,t0,t1,Sr,Yk,oT,XH,V7,t24,t25,t7,t8]
  .linarith only[KG,height,pos,t0,t1,Sr,Yk,VG,oT,XH,V7,t24,t7,t8,UB]
theorem OJS (height:h=128):Dyy.GoodG9 17 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts act NB pos floor _cash9
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact L6 base cur act height pos floor
 .exact L7 base cur act height pos floor
 .exact L8 base cur act height pos floor
 .exact L9 base cur act height pos floor
end
theorem OVU {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {NB:ℚ}
 (ac:BK0 x h H y m db dp NB) (row:(H=512/\ 1024<=y/\ y<=3072/\ 8*m<=y-1016)):GRu x db dp NB:=by
 have heq:=row.1
 have hh:=ac.hh
 have yd:=ac.yd
 have MO:=Int.cast_le (R:=ℚ).mpr (row.2.2.2)
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,AG2,_,dn,AGO,ARd,KX⟩:=
    ac.EIv Dyy 17 (OJS (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
 simp only[VY.vZ,Dyy] at KX
 have A0N:=Int.cast_le (R:=ℚ).mpr KX
 have K3:=Int.cast_le (R:=ℚ).mpr (show d<= -128 by omega)
 push_cast at A0N K3 MO
 unfold GRu
 unfold LV at ie ic AGO yd ⊢
 linarith only[ii,iv,ik,ir,ie,ig,ic,A0N,K3,AGO,MO,yd,ARd]
theorem Rei {x:ℕ->ℚ} {h H y m:ℤ} {db dp τ:ℕ} {NB:ℚ}
 (ac:BK0 x h H y m db dp NB) (po:CLk x h H y m db dp NB τ) (row:(H=512/\ 1024<=y/\ y<=3072/\ 8*m<=y-1016)):up6 x db dp NB τ:=by
 have AwA:A4E x db dp NB τ 128 (((LV x-1016)/8)):=by
  apply C52 po
  .have UG:=ac.hh
   clear * - row UG
   omega
  .have K6:=ac.mass
   have BNa:=ac.AiD
   have z78:=Int.cast_le (R:=ℚ).mpr (show 8*m<=y-1016 by clear * - K6 BNa row;omega)
   push_cast at z78
   linarith only[z78,ac.yd]
 have EXv:=OVU ac row
 have L5:=SC8 ac row
 have Bhk:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,uhy⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,AG2,dn,AGO,KX⟩:=ac.vZ uyG (RfC (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
 simp only[VY.vZ,uyG] at KX
 have O7:=Int.cast_le (R:=ℚ).mpr KX
 have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -128 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 1024<=y by omega)
 have high:=Int.cast_le (R:=ℚ).mpr (show y<=3072 by omega)
 have MO:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at O7 ds low MO high
 right;right;right;right;right;right;right;right;right;right;right;right;left;refine ⟨AwA,?_⟩;refine ⟨EXv,?_,?_⟩
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,AG2,dn,AGO,ARd,KX⟩:=ac.BHA D05 1378 (OU8 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,D05] at KX
  have K8:=Int.cast_le (R:=ℚ).mpr KX
  have Kj:=Int.cast_le (R:=ℚ).mpr (show d<= -128 by omega)
  push_cast at K8 Kj
  linarith only[ii,iv,ik,ir,ie,ig,ic,K8,Kj,AGO,yd,ARd,MO]
 refine ⟨?_,?_⟩
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,AG2,dn,AGO,ARd,KX⟩:=ac.BHA D0z 138 (OU2 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,D0z] at KX
  have K4:=Int.cast_le (R:=ℚ).mpr KX
  have K3:=Int.cast_le (R:=ℚ).mpr (show d<= -128 by omega)
  push_cast at K4 K3
  linarith only[ii,iv,ik,ir,ie,ig,ic,K4,K3,AGO,MO,yd,ARd]
 refine ⟨L5,?_⟩;refine ⟨?_,?_⟩
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,AG2,dn,AGO,ARd,KX⟩:=
    ac.BHA ux9 1 (ReZ (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,ux9] at KX
  have A8S:=Int.cast_le (R:=ℚ).mpr KX
  have K5:=Int.cast_le (R:=ℚ).mpr (show d<= -128 by omega)
  push_cast at A8S K5
  unfold LV at ie ic AGO yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,A8S,K5,AGO,MO,yd,ARd]
 refine ⟨⟨by linarith only[low,yd],by linarith only[high,yd],?_,?_,?_,?_⟩,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,O7,ds,AGO,MO,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,AG2,dn,AGO,KX⟩:=ac.vZ uvD (Mti (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,uvD] at KX
  have O7:=Int.cast_le (R:=ℚ).mpr KX
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -128 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 1024<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=3072 by omega)
  have MO:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at O7 ds low MO high
  linarith only[ii,iv,ik,ir,ie,ig,ic,O7,ds,AGO,MO,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,AG2,dn,AGO,KX⟩:=ac.vZ uxj (Riq (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,uxj] at KX
  have O7:=Int.cast_le (R:=ℚ).mpr KX
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -128 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 1024<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=3072 by omega)
  have MO:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at O7 ds low MO high
  linarith only[ii,iv,ik,ir,ie,ig,ic,O7,ds,AGO,MO,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,AG2,dn,AGO,KX⟩:=ac.vZ uvE (Mtj (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,uvE] at KX
  have O7:=Int.cast_le (R:=ℚ).mpr KX
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -128 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 1024<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=3072 by omega)
  have MO:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at O7 ds low MO high
  linarith only[ii,iv,ik,ir,ie,ig,ic,O7,ds,AGO,MO,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,AG2,dn,AGO,ARd,KX⟩:=
    ac.BHA uyT 1 (RfQ (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,uyT] at KX
  have K7:=Int.cast_le (R:=ℚ).mpr KX
  have K9:=Int.cast_le (R:=ℚ).mpr (show d<= -128 by omega)
  push_cast at K7 K9
  linarith only[ii,iv,ik,ir,ie,ig,ic,K7,K9,AGO,MO,yd,ARd]
set_option maxHeartbeats 7300000
section
def Dyz:VY:=⟨0,911,-905,-546,793,-1772,364,0,273,33⟩
variable {i v k r e w g a c x D h NB:ℤ}
private theorem LC (base:AAj i v k r e w g a c x D h) (cur:Ah5 i v k r e w g a c x D h)
 (act:0<g ->i<=e) (ASL:g=0 ->20*k+10*w-30*r-60-46*i<=NB) (height:h=128) (pos:0<=NB) (floor:8*k-4*w-34-31*i<=NB):
  0<=Dyz.value i v k r e g c x D+12*NB:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,Sr,Yk,VG⟩:=base
 obtain ⟨Ry,oT,XH,V7,tC,tU,t19,SO,t21,TN⟩:=cur
 have hg:¬0<g:=OD Ry height
 have K2:=ASL (OC Ry)
 suffices answer:0<=911*r-905*e-546*g+793*i-1772*v+364*D+273*c+33*x+12*NB by
  simp only[VY.value,Dyz,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have KG:0<=-1-(911*r-905*e-546*g+793*i-1772*v+364*D+273*c+33*x+12*NB):=OC hn
 obtain UB|UB:=lt_or_ge ((r-e)/2) (0:ℤ)
 .linarith only[VG,t4,t5,UB]
 .obtain zz1|zz1:=lt_or_ge ((r-e)/2) (1:ℤ)
  .obtain V7|V7:=V7
   .obtain XH|XH:=XH
    .obtain TN|TN|TN:=TN
     .linarith only[KG,pos,t0,Sr,VG,Ry,V7,TN,t5,t9,UB]
     .linarith only[height,t1,VG,XH,t2,TN,t4,t6,zz1]
     .obtain SO|SO|SO|SO:=SO
      .linarith only[KG,pos,t0,Sr,VG,Ry,V7,SO,t5,t9,UB]
      .linarith only[height,SO,TN]
      .linarith only[KG,height,t0,Sr,Yk,VG,Ry,oT,V7,SO,t4,t9,K2,UB]
      .linarith only[KG,height,t0,Yk,VG,Ry,oT,V7,SO,TN,t4,t9,K2,UB]
    .obtain TN|TN|TN:=TN
     .linarith only[KG,pos,t0,Sr,VG,Ry,V7,TN,t5,t9,UB]
     .linarith only[height,VG,XH,TN,t4,zz1]
     .obtain SO|SO|SO|SO:=SO
      .linarith only[KG,pos,t0,Sr,VG,Ry,V7,SO,t5,t9,UB]
      .linarith only[height,SO,TN]
      .linarith only[KG,height,t0,Sr,Yk,VG,Ry,oT,V7,SO,t4,t9,K2,UB]
      .linarith only[KG,height,t0,Yk,VG,Ry,oT,V7,SO,TN,t4,t9,K2,UB]
   .linarith only[VG,V7,t4,zz1]
  .obtain V7|V7:=V7
   .obtain XH|XH:=XH
    .obtain TN|TN|TN:=TN
     .linarith only[KG,pos,t0,Sr,VG,Ry,V7,TN,t3,t9,zz1]
     .linarith only[KG,floor,height,Sr,Yk,Ry,XH,V7,t2,TN,t4,t6,t9]
     .obtain SO|SO|SO|SO:=SO
      .linarith only[KG,pos,t0,Sr,VG,Ry,V7,SO,t3,t9,zz1]
      .linarith only[KG,floor,height,Sr,Yk,Ry,XH,V7,t2,SO,t4,t6,t9]
      .linarith only[KG,height,t0,Sr,Yk,VG,Ry,oT,V7,SO,t4,t9,K2,zz1]
      .linarith only[KG,height,t0,Yk,VG,Ry,oT,V7,SO,TN,t4,t9,K2,zz1]
    .obtain TN|TN|TN:=TN
     .linarith only[KG,pos,t0,Sr,VG,Ry,V7,TN,t3,t9,zz1]
     .linarith only[KG,height,t0,Sr,Yk,Ry,XH,V7,TN,t4,t6,t9,K2]
     .obtain SO|SO|SO|SO:=SO
      .linarith only[KG,pos,t0,Sr,VG,Ry,V7,SO,t3,t9,zz1]
      .linarith only[KG,floor,height,t0,Sr,Yk,VG,Ry,t2,SO,TN,t3,t4,t7,t9,zz1]
      .linarith only[KG,height,t0,Sr,Yk,VG,Ry,oT,V7,SO,t4,t9,K2,zz1]
      .linarith only[KG,height,t0,Yk,VG,Ry,oT,V7,SO,TN,t4,t9,K2,zz1]
   .obtain XH|XH:=XH
    .obtain TN|TN|TN:=TN
     .linarith only[KG,pos,t0,Sr,VG,Ry,V7,t2,TN,t9,zz1]
     .linarith only[KG,floor,height,pos,Sr,Yk,Ry,XH,t2,TN,t4,t6,t7,t9]
     .obtain SO|SO|SO|SO:=SO
      .linarith only[KG,pos,t0,Sr,VG,Ry,V7,t2,SO,t9,zz1]
      .linarith only[KG,floor,height,t0,Sr,Yk,VG,Ry,t2,SO,TN,t3,t4,t7,t9,zz1]
      .linarith only[KG,height,t0,Sr,Yk,VG,Ry,V7,t2,SO,t4,t9,K2,zz1]
      .linarith only[KG,height,t0,Yk,VG,Ry,V7,t2,SO,TN,t4,t9,K2,zz1]
    .obtain TN|TN|TN:=TN
     .linarith only[KG,pos,t0,Sr,VG,Ry,V7,t2,TN,t9,zz1]
     .linarith only[KG,height,t0,Sr,Yk,Ry,XH,t2,TN,t4,t6,t9,K2]
     .obtain SO|SO|SO|SO:=SO
      .linarith only[KG,pos,t0,Sr,VG,Ry,V7,t2,SO,t9,zz1]
      .linarith only[KG,floor,height,t0,Sr,Yk,VG,Ry,t2,SO,TN,t3,t4,t7,t9,zz1]
      .linarith only[KG,height,t0,Sr,Yk,VG,Ry,V7,t2,SO,t4,t9,K2,zz1]
      .linarith only[KG,height,t0,Yk,VG,Ry,V7,t2,SO,TN,t4,t9,K2,zz1]
private theorem LI (base:AAj i v k r e w g a c x D h) (cur:Aix i v k r e w g a c x D h)
 (act:0<g ->i<=e) (ASL:g=0 ->20*k+10*w-30*r-60-46*i<=NB) (height:h=128) (pos:0<=NB) (floor:8*k-4*w-34-31*i<=NB):
  0<=Dyz.value i v k r e g c x D+12*NB:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,Sr,Yk,VG⟩:=base
 obtain ⟨Ry,oT,XH,V7,tC,tU,t19,SO,t21,TN,t23,t24,t25,t26,t27,t28⟩:=cur
 have hg:0<g:=OD Ry height
 have gi:=act hg
 suffices answer:0<=911*r-905*e-546*g+793*i-1772*v+364*D+273*c+33*x+12*NB by
  simp only[VY.value,Dyz,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have KG:0<=-1-(911*r-905*e-546*g+793*i-1772*v+364*D+273*c+33*x+12*NB):=OC hn
 linarith only[KG,height,pos,t0,Sr,Yk,Ry,t2,t24,t4,t9]
private theorem LL (base:AAj i v k r e w g a c x D h) (cur:Ah6 i v k r e w g a c x D h)
 (act:0<g ->i<=e) (ASL:g=0 ->20*k+10*w-30*r-60-46*i<=NB) (height:h=128) (pos:0<=NB) (floor:8*k-4*w-34-31*i<=NB):
  0<=Dyz.value i v k r e g c x D+12*NB:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,Sr,Yk,VG⟩:=base
 obtain ⟨Ry,oT,XH,V7,tC,tU,t19,SO,t21,TN,t23,t24,t25,t26,t27,t28,t29,tM⟩:=cur
 have hg:0<g:=OD Ry height
 have gi:=act hg
 suffices answer:0<=911*r-905*e-546*g+793*i-1772*v+364*D+273*c+33*x+12*NB by
  simp only[VY.value,Dyz,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have KG:0<=-1-(911*r-905*e-546*g+793*i-1772*v+364*D+273*c+33*x+12*NB):=OC hn
 obtain UB|UB:=lt_or_ge ((r-e)/2) (0:ℤ)
 .linarith only[VG,t4,t5,UB]
 .obtain zz1|zz1:=lt_or_ge ((r-e)/2) (1:ℤ)
  .obtain t26|t26:=t26
   .obtain t27|t27:=t27
    .obtain tC|tC|tC:=tC
     .linarith only[KG,pos,t0,Sr,VG,V7,tC,t26,t27,t3,UB]
     .obtain tM|tM|tM|tM:=tM
      .linarith only[height,tC,tM]
      .linarith only[KG,pos,t0,Sr,VG,V7,tC,t27,t3,tM,UB]
      .linarith only[height,t1,VG,Ry,t2,t24,tM,t4,t7,t8,zz1]
      .linarith only[height,t1,VG,Ry,t2,tM,t4,zz1]
     .linarith only[KG,height,pos,t0,Sr,VG,Ry,tC,t26,t27,t3,UB]
    .linarith only[VG,t27,t4,zz1]
   .linarith only[height,t1,VG,t2,t26,t4,zz1]
  .obtain t26|t26:=t26
   .obtain tC|tC|tC:=tC
    .linarith only[KG,pos,t0,Sr,VG,oT,V7,tC,t2,t26,zz1]
    .obtain tM|tM|tM|tM:=tM
     .linarith only[height,tC,tM]
     .linarith only[KG,pos,t0,t1,Sr,VG,oT,tC,t2,tM,t9,zz1]
     .linarith only[KG,height,pos,t0,Sr,Ry,t2,t24,t28,tM,t4,t7,t8,t9]
     .linarith only[KG,height,pos,t0,Sr,Ry,t2,t26,tM,t4,t9]
    .linarith only[KG,height,pos,t0,Sr,VG,Ry,oT,tC,t2,t26,zz1]
   .obtain tM|tM|tM|tM:=tM
    .linarith only[KG,height,pos,t0,Sr,V7,t2,t25,t26,tM,t4]
    .linarith only[KG,height,pos,t0,Sr,V7,t2,t25,t26,tM,t4]
    .linarith only[KG,height,pos,t0,Sr,Ry,t2,t24,t28,tM,t4,t7,t8,t9]
    .linarith only[KG,height,pos,t0,Sr,Ry,t2,t25,tM,t4,t9]
private theorem LP (base:AAj i v k r e w g a c x D h) (cur:Ah9 i v k r e w g a c x D h)
 (act:0<g ->i<=e) (ASL:g=0 ->20*k+10*w-30*r-60-46*i<=NB) (height:h=128) (pos:0<=NB) (floor:8*k-4*w-34-31*i<=NB):
  0<=Dyz.value i v k r e g c x D+12*NB:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,Sr,Yk,VG⟩:=base
 obtain ⟨Ry,oT,XH,V7,tC,tU,t19,SO,t21,TN,t23,t24,t25,t26,t27⟩:=cur
 have hg:0<g:=OD Ry height
 have gi:=act hg
 suffices answer:0<=911*r-905*e-546*g+793*i-1772*v+364*D+273*c+33*x+12*NB by
  simp only[VY.value,Dyz,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have KG:0<=-1-(911*r-905*e-546*g+793*i-1772*v+364*D+273*c+33*x+12*NB):=OC hn
 obtain UB|UB:=lt_or_ge ((r-e)/2) (179:ℤ)
 .obtain tU|tU|tU|tU:=tU
  .linarith only[height,t1,VG,tU,t2,t24,t25,t4,t8,UB]
  .linarith only[KG,floor,height,t0,Sr,Ry,tU,t2,t24,t25,t4,t7,t8,t9]
  .linarith only[height,t1,VG,Ry,tU,t2,t24,t4,t7,t8,UB]
  .linarith only[KG,floor,height,t0,Sr,Yk,tU,t2,t24,t25,t4,t7,t8,t9]
 .obtain zz1|zz1:=lt_or_ge e (1:ℤ)
  .obtain tU|tU|tU|tU:=tU
   .linarith only[KG,floor,height,t0,Sr,Yk,oT,V7,tU,t24,t25,t6,t8,zz1]
   .linarith only[KG,height,pos,t0,Sr,Ry,oT,tU,t24,t25,t4,t8,t9,zz1]
   .linarith only[KG,height,pos,t0,Sr,Yk,Ry,oT,tU,t24,t7,t8,t9,zz1]
   .linarith only[KG,floor,height,t0,Sr,Yk,VG,oT,V7,tU,t24,t25,t8,UB,zz1]
  .obtain zz2|zz2:=lt_or_ge i (1:ℤ)
   .obtain zz3|zz3:=lt_or_ge ((r-e)/2) (180:ℤ)
    .obtain XH|XH:=XH
     .linarith only[height,t1,VG,XH,t24,t25,t4,t8,zz2,zz3]
     .obtain t27|t27:=t27
      .linarith only[KG,height,pos,t0,Sr,Yk,VG,XH,V7,t27,UB,zz1]
      .obtain tU|tU|tU|tU:=tU
       .linarith only[height,XH,tU]
       .linarith only[KG,height,pos,t0,Sr,VG,XH,V7,tU,t2,UB,zz1]
       .linarith only[KG,height,pos,Sr,Yk,VG,Ry,V7,tU,t24,t27,t4,t7,zz2,zz3]
       .linarith only[KG,floor,height,t0,Sr,Yk,Ry,V7,tU,t2,t24,t25,t27,t4]
    .obtain XH|XH:=XH
     .linarith only[KG,height,pos,t0,Sr,Yk,XH,V7,t2,t24,t25,t4,t8]
     .linarith only[KG,height,pos,t0,Sr,Yk,VG,XH,V7,t2,zz1,zz3]
   .obtain XH|XH:=XH
    .linarith only[KG,floor,height,Sr,Yk,XH,V7,t2,t24,t25,t4,t6,t8,zz2]
    .linarith only[KG,height,pos,Sr,Yk,VG,XH,t2,t9,UB,zz1,zz2]
theorem OJT (height:h=128):Dyz.GoodG9 12 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts act NB pos floor ASL
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact LC base cur act ASL height pos floor
 .exact LI base cur act ASL height pos floor
 .exact LL base cur act ASL height pos floor
 .exact LP base cur act ASL height pos floor
end
theorem OVV {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {NB:ℚ}
 (ac:BK0 x h H y m db dp NB) (row:(H=512/\ 4096<=y)):GRv x db dp NB:=by
 have heq:=row.1
 have hh:=ac.hh
 have yd:=ac.yd
 have MO:=Int.cast_le (R:=ℚ).mpr (ac.mass)
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,AG2,BfS,dn,AGO,ARd,KX⟩:=
    ac.EIv Dyz 12 (OJT (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
 simp only[VY.vZ,Dyz] at KX
 have A0N:=Int.cast_le (R:=ℚ).mpr KX
 have K3:=Int.cast_le (R:=ℚ).mpr (show d<= -128 by omega)
 push_cast at A0N K3 MO
 unfold GRv
 have hq:(h:ℚ)=128:=by exact_mod_cast (show h=128 by omega)
 unfold LV at ie ic BfS AGO yd ⊢
 linarith only[ii,iv,ik,ir,ie,ig,ic,A0N,K3,AGO,MO,yd,ARd,BfS,hq]
theorem Rej {x:ℕ->ℚ} {h H y m:ℤ} {db dp τ:ℕ} {NB:ℚ}
 (ac:BK0 x h H y m db dp NB) (po:CLk x h H y m db dp NB τ) (row:(H=512/\ 4096<=y)):up6 x db dp NB τ:=by
 have AwA:A4E x db dp NB τ 128 (LV x):=by
  apply C52 po
  .have UG:=ac.hh
   clear * - row UG
   omega
  .have K6:=ac.mass
   have BNa:=ac.AiD
   have z78:=Int.cast_le (R:=ℚ).mpr (show m<=y by clear * - K6 BNa row;omega)
   push_cast at z78
   linarith only[z78,ac.yd]
 have EHY:=OVV ac row
 have L5:=SC9 ac row
 have Bhk:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,AG2,dn,AGO,KX⟩:=ac.vZ uyH (RfD (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
 simp only[VY.vZ,uyH] at KX
 have O7:=Int.cast_le (R:=ℚ).mpr KX
 have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -128 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 4096<=y by omega)
 have MO:=Int.cast_le (R:=ℚ).mpr mass
 push_cast at O7 ds low MO
 right;right;right;right;right;right;right;right;right;right;right;right;right;left;refine ⟨AwA,?_⟩;refine ⟨EHY,?_,?_⟩
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,AG2,dn,AGO,ARd,KX⟩:=ac.BHA D00 13826 (OU3 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,D00] at KX
  have K4:=Int.cast_le (R:=ℚ).mpr KX
  have K3:=Int.cast_le (R:=ℚ).mpr (show d<= -128 by omega)
  push_cast at K4 K3
  linarith only[ii,iv,ik,ir,ie,ig,ic,K4,K3,AGO,MO,yd,ARd]
 refine ⟨L5,?_⟩;refine ⟨⟨by linarith only[low,yd],?_,?_,?_⟩,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,O7,ds,AGO,MO,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,AG2,dn,AGO,KX⟩:=ac.vZ uvD (Mti (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,uvD] at KX
  have O7:=Int.cast_le (R:=ℚ).mpr KX
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -128 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 4096<=y by omega)
  have MO:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at O7 ds low MO
  linarith only[ii,iv,ik,ir,ie,ig,ic,O7,ds,AGO,MO,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,AG2,dn,AGO,KX⟩:=ac.vZ uvE (Mtj (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,uvE] at KX
  have O7:=Int.cast_le (R:=ℚ).mpr KX
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -128 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 4096<=y by omega)
  have MO:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at O7 ds low MO
  linarith only[ii,iv,ik,ir,ie,ig,ic,O7,ds,AGO,MO,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,AG2,dn,AGO,ARd,KX⟩:=
    ac.BHA uyU 2 (RfR (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,uyU] at KX
  have K7:=Int.cast_le (R:=ℚ).mpr KX
  have K9:=Int.cast_le (R:=ℚ).mpr (show d<= -128 by omega)
  push_cast at K7 K9
  linarith only[ii,iv,ik,ir,ie,ig,ic,K7,K9,AGO,MO,yd,ARd]
set_option maxHeartbeats 7200000
section
def Dy0:VY:=⟨0,599,-599,-360,532,-1198,240,1196,180,21⟩
variable {i v k r e w g a c x D h NB:ℤ}
private theorem LR (base:AAj i v k r e w g a c x D h) (cur:Ah5 i v k r e w g a c x D h)
 (act:0<g ->i<=e) (ASL:g=0 ->20*k+10*w-30*r-60-46*i<=NB) (height:h=256) (pos:0<=NB) (floor:8*k-4*w-34-31*i<=NB):
  0<=Dy0.value i v k r e g c x D+8*NB:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,Sr,Yk,VG⟩:=base
 obtain ⟨Ry,oT,XH,V7,tC,tU,t19,SO,t21,TN⟩:=cur
 have hg:¬0<g:=OD Ry height
 have K2:=ASL (OC Ry)
 suffices answer:0<=599*r-599*e-360*g+532*i-1198*v+240*D+180*c+21*x+8*NB by
  simp only[VY.value,Dy0,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have KG:0<=-1-(599*r-599*e-360*g+532*i-1198*v+240*D+180*c+21*x+8*NB):=OC hn
 obtain UB|UB:=lt_or_ge ((r-e)/2) (0:ℤ)
 .linarith only[VG,t4,t5,UB]
 .obtain zz1|zz1:=lt_or_ge ((r-e)/2) (1:ℤ)
  .obtain V7|V7:=V7
   .obtain XH|XH:=XH
    .obtain TN|TN|TN:=TN
     .linarith only[KG,pos,t0,Sr,VG,Ry,V7,TN,t9,UB]
     .linarith only[height,t1,VG,XH,t2,TN,t4,t6,zz1]
     .obtain SO|SO|SO|SO:=SO
      .linarith only[KG,pos,t0,Sr,VG,Ry,V7,SO,t9,UB]
      .linarith only[height,SO,TN]
      .linarith only[KG,height,t0,Sr,Yk,VG,Ry,oT,V7,SO,t4,t9,K2,UB]
      .linarith only[KG,height,t0,Yk,VG,Ry,oT,V7,SO,TN,t4,t9,K2,UB]
    .obtain TN|TN|TN:=TN
     .linarith only[KG,pos,t0,Sr,VG,Ry,V7,TN,t9,UB]
     .linarith only[height,VG,XH,TN,t4,zz1]
     .obtain SO|SO|SO|SO:=SO
      .linarith only[KG,pos,t0,Sr,VG,Ry,V7,SO,t9,UB]
      .linarith only[height,SO,TN]
      .linarith only[KG,height,t0,Sr,Yk,VG,Ry,oT,V7,SO,t4,t9,K2,UB]
      .linarith only[KG,height,t0,Yk,VG,Ry,oT,V7,SO,TN,t4,t9,K2,UB]
   .linarith only[VG,V7,t4,zz1]
  .obtain XH|XH:=XH
   .obtain TN|TN|TN:=TN
    .linarith only[KG,pos,t0,Sr,VG,Ry,t2,TN,t9,zz1]
    .linarith only[KG,height,pos,t0,Sr,Yk,Ry,XH,t2,TN,t4,t6,t9]
    .obtain SO|SO|SO|SO:=SO
     .linarith only[KG,pos,t0,Sr,VG,Ry,t2,SO,t9,zz1]
     .linarith only[KG,height,pos,t0,Sr,Yk,VG,Ry,t2,SO,TN,t3,t4,t9,zz1]
     .linarith only[KG,height,t0,Sr,Yk,VG,Ry,oT,t2,SO,t4,t9,K2,zz1]
     .linarith only[KG,height,t0,Yk,VG,Ry,oT,t2,SO,TN,t4,t9,K2,zz1]
   .obtain TN|TN|TN:=TN
    .linarith only[KG,pos,t0,Sr,VG,Ry,t2,TN,t9,zz1]
    .linarith only[KG,height,t0,Sr,Yk,Ry,XH,t2,TN,t4,t6,t9,K2]
    .obtain SO|SO|SO|SO:=SO
     .linarith only[KG,pos,t0,Sr,VG,Ry,t2,SO,t9,zz1]
     .linarith only[KG,height,pos,t0,Sr,Yk,VG,Ry,t2,SO,TN,t3,t4,t9,zz1]
     .linarith only[KG,height,t0,Sr,Yk,VG,Ry,oT,t2,SO,t4,t9,K2,zz1]
     .linarith only[KG,height,t0,Yk,VG,Ry,oT,t2,SO,TN,t4,t9,K2,zz1]
private theorem Lg (base:AAj i v k r e w g a c x D h) (cur:Aix i v k r e w g a c x D h)
 (act:0<g ->i<=e) (ASL:g=0 ->20*k+10*w-30*r-60-46*i<=NB) (height:h=256) (pos:0<=NB) (floor:8*k-4*w-34-31*i<=NB):
  0<=Dy0.value i v k r e g c x D+8*NB:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,Sr,Yk,VG⟩:=base
 obtain ⟨Ry,oT,XH,V7,tC,tU,t19,SO,t21,TN,t23,t24,t25,t26,t27,t28⟩:=cur
 have hg:0<g:=OD Ry height
 have gi:=act hg
 suffices answer:0<=599*r-599*e-360*g+532*i-1198*v+240*D+1196*e+180*c+21*x+8*NB by
  simp only[VY.value,Dy0,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have KG:0<=-1-(599*r-599*e-360*g+532*i-1198*v+240*D+1196*e+180*c+21*x+8*NB):=OC hn
 linarith only[KG,height,pos,t0,Sr,Yk,Ry,t2,t24,t3,t9]
private theorem Ln (base:AAj i v k r e w g a c x D h) (cur:Ah6 i v k r e w g a c x D h)
 (act:0<g ->i<=e) (ASL:g=0 ->20*k+10*w-30*r-60-46*i<=NB) (height:h=256) (pos:0<=NB) (floor:8*k-4*w-34-31*i<=NB):
  0<=Dy0.value i v k r e g c x D+8*NB:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,Sr,Yk,VG⟩:=base
 obtain ⟨Ry,oT,XH,V7,tC,tU,t19,SO,t21,TN,t23,t24,t25,t26,t27,t28,t29,tM⟩:=cur
 have hg:0<g:=OD Ry height
 have gi:=act hg
 suffices answer:0<=599*r-599*e-360*g+532*i-1198*v+240*D+1196*e+180*c+21*x+8*NB by
  simp only[VY.value,Dy0,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have KG:0<=-1-(599*r-599*e-360*g+532*i-1198*v+240*D+1196*e+180*c+21*x+8*NB):=OC hn
 obtain t27|t27:=t27
 .obtain tC|tC|tC:=tC
  .linarith only[KG,gi,pos,t0,Sr,V7,tC,t25,t27,t5]
  .obtain tM|tM|tM|tM:=tM
   .linarith only[height,tC,tM]
   .linarith only[KG,pos,t0,Sr,oT,tC,t27,tM,t5,t9]
   .linarith only[KG,height,pos,t0,Sr,Ry,oT,V7,t2,t24,t28,tM,t7,t8]
   .linarith only[KG,gi,height,pos,t0,Sr,Ry,t25,t27,tM,t9]
  .linarith only[KG,height,pos,t0,Sr,Ry,oT,tC,t25,t27,t5]
 .obtain tC|tC|tC:=tC
  .linarith only[KG,pos,t0,Sr,oT,V7,tC,t2,t25,t27]
  .obtain tM|tM|tM|tM:=tM
   .linarith only[height,tC,tM]
   .linarith only[KG,pos,t0,Sr,oT,V7,tC,t2,t27,tM]
   .linarith only[KG,height,pos,t0,Sr,Ry,oT,V7,t2,t24,t28,tM,t7,t8]
   .linarith only[KG,height,pos,t0,Sr,Ry,oT,t2,t25,tM,t9]
  .linarith only[KG,height,pos,t0,Sr,Ry,oT,tC,t2,t25,t27]
private theorem Lo (base:AAj i v k r e w g a c x D h) (cur:Ah9 i v k r e w g a c x D h)
 (act:0<g ->i<=e) (ASL:g=0 ->20*k+10*w-30*r-60-46*i<=NB) (height:h=256) (pos:0<=NB) (floor:8*k-4*w-34-31*i<=NB):
  0<=Dy0.value i v k r e g c x D+8*NB:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,Sr,Yk,VG⟩:=base
 obtain ⟨Ry,oT,XH,V7,tC,tU,t19,SO,t21,TN,t23,t24,t25,t26,t27⟩:=cur
 have hg:0<g:=OD Ry height
 have gi:=act hg
 suffices answer:0<=599*r-599*e-360*g+532*i-1198*v+240*D+1196*e+180*c+21*x+8*NB by
  simp only[VY.value,Dy0,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have KG:0<=-1-(599*r-599*e-360*g+532*i-1198*v+240*D+1196*e+180*c+21*x+8*NB):=OC hn
 obtain UB|UB:=lt_or_ge ((r-e)/2) (359:ℤ)
 .obtain zz1|zz1:=lt_or_ge e (1:ℤ)
  .obtain tU|tU|tU|tU:=tU
   .linarith only[KG,height,pos,t0,t1,Sr,Yk,oT,V7,tU,t24,t25,t8]
   .linarith only[KG,height,pos,t0,Sr,Ry,V7,tU,t2,t24,t25,t3,t8]
   .linarith only[height,t1,VG,Ry,tU,t2,t24,t7,t8,UB,zz1]
   .linarith only[KG,floor,height,t0,t1,Sr,Yk,Ry,oT,V7,tU,t24,t25,t8]
  .obtain zz2|zz2:=lt_or_ge ((r-e)/2) (358:ℤ)
   .obtain tU|tU|tU|tU:=tU
    .linarith only[KG,height,pos,t0,t1,Sr,Yk,oT,V7,tU,t24,t25,t8]
    .linarith only[KG,height,pos,t0,Sr,Ry,V7,tU,t2,t24,t25,t8,zz1]
    .linarith only[height,t1,VG,Ry,tU,t2,t24,t4,t7,t8,zz2]
    .linarith only[KG,floor,height,t0,t1,Sr,Yk,Ry,oT,V7,tU,t24,t25,t8]
   .obtain XH|XH:=XH
    .linarith only[KG,height,pos,t0,t1,Sr,Yk,oT,XH,V7,t24,t25,t8]
    .obtain t27|t27:=t27
     .linarith only[KG,height,pos,t0,Sr,Yk,VG,XH,V7,t27,zz1,zz2]
     .obtain tU|tU|tU|tU:=tU
      .linarith only[KG,height,pos,t0,t1,Sr,Yk,oT,V7,tU,t24,t25,t8]
      .linarith only[KG,height,pos,t0,Sr,VG,XH,V7,tU,t2,zz1,zz2]
      .linarith only[KG,height,pos,Sr,Yk,VG,Ry,V7,tU,t2,t24,t27,t4,t7,UB]
      .linarith only[KG,floor,height,t0,t1,Sr,Yk,Ry,oT,V7,tU,t24,t25,t8]
 .obtain XH|XH:=XH
  .linarith only[KG,height,pos,t0,t1,Sr,Yk,oT,XH,V7,t24,t25,t8]
  .linarith only[KG,height,pos,t0,Sr,Yk,VG,oT,XH,V7,t2,UB]
theorem OJU (height:h=256):Dy0.GoodG9 8 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts act NB pos floor ASL
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact LR base cur act ASL height pos floor
 .exact Lg base cur act ASL height pos floor
 .exact Ln base cur act ASL height pos floor
 .exact Lo base cur act ASL height pos floor
end
theorem OVW {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {NB:ℚ}
 (ac:BK0 x h H y m db dp NB) (row:(H=1024/\ 2048<=y/\ y<=2048/\ 1*m<=1+0*y)):GRw x db dp NB:=by
 have heq:=row.1
 have hh:=ac.hh
 have yd:=ac.yd
 have MO:=Int.cast_le (R:=ℚ).mpr (row.2.2.2)
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,AG2,_,dn,AGO,ARd,KX⟩:=
    ac.EIv Dy0 8 (OJU (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
 simp only[VY.vZ,Dy0] at KX
 have A0N:=Int.cast_le (R:=ℚ).mpr KX
 have K3:=Int.cast_le (R:=ℚ).mpr (show d<= -256 by omega)
 push_cast at A0N K3 MO
 unfold GRw
 unfold LV at ie ic AGO yd ⊢
 linarith only[ii,iv,ik,ir,ie,ig,ic,A0N,K3,AGO,MO,yd,ARd]
theorem Rek {x:ℕ->ℚ} {h H y m:ℤ} {db dp τ:ℕ} {NB:ℚ}
 (ac:BK0 x h H y m db dp NB) (po:CLk x h H y m db dp NB τ) (row:(H=1024/\ 2048<=y/\ y<=2048/\ 1*m<=1+0*y)):up6 x db dp NB τ:=by
 have AwA:A4E x db dp NB τ 256 (1):=by
  apply C52 po
  .have UG:=ac.hh
   clear * - row UG
   omega
  .have K6:=ac.mass
   have BNa:=ac.AiD
   have z78:=Int.cast_le (R:=ℚ).mpr (show m<=1 by clear * - K6 BNa row;omega)
   push_cast at z78
   linarith only[z78,ac.yd]
 have EHZ:=OVW ac row
 have L5:=SDA ac row
 have Bhk:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,uhy⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,AG2,dn,AGO,KX⟩:=ac.vZ uyI (RfE (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
 simp only[VY.vZ,uyI] at KX
 have O7:=Int.cast_le (R:=ℚ).mpr KX
 have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -256 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 2048<=y by omega)
 have high:=Int.cast_le (R:=ℚ).mpr (show y<=2048 by omega)
 have MO:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at O7 ds low MO high
 right;right;right;right;right;right;right;right;right;right;right;right;right;right;left;refine ⟨AwA,?_⟩;refine ⟨EHZ,?_,?_⟩
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,AG2,dn,AGO,ARd,KX⟩:=ac.BHA D06 8394 (OU9 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,D06] at KX
  have K8:=Int.cast_le (R:=ℚ).mpr KX
  have Kj:=Int.cast_le (R:=ℚ).mpr (show d<= -256 by omega)
  push_cast at K8 Kj
  linarith only[ii,iv,ik,ir,ie,ig,ic,K8,Kj,AGO,yd,ARd,MO]
 refine ⟨?_,?_⟩
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,AG2,dn,AGO,ARd,KX⟩:=ac.BHA D0y 0 (OU1 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,D0y] at KX
  have K4:=Int.cast_le (R:=ℚ).mpr KX
  have K3:=Int.cast_le (R:=ℚ).mpr (show d<= -256 by omega)
  push_cast at K4 K3
  linarith only[ii,iv,ik,ir,ie,ig,ic,K4,K3,AGO,MO,yd,ARd]
 refine ⟨?_,?_⟩
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,AG2,dn,AGO,ARd,KX⟩:=ac.BHA D01 138 (OU4 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,D01] at KX
  have K4:=Int.cast_le (R:=ℚ).mpr KX
  have K3:=Int.cast_le (R:=ℚ).mpr (show d<= -256 by omega)
  push_cast at K4 K3
  linarith only[ii,iv,ik,ir,ie,ig,ic,K4,K3,AGO,MO,yd,ARd]
 refine ⟨L5,?_⟩;refine ⟨⟨by linarith only[low,yd],by linarith only[high,yd],?_,?_⟩,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,O7,ds,AGO,MO,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,AG2,dn,AGO,KX⟩:=ac.vZ uxk (Rir (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,uxk] at KX
  have O7:=Int.cast_le (R:=ℚ).mpr KX
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -256 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 2048<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=2048 by omega)
  have MO:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at O7 ds low MO high
  linarith only[ii,iv,ik,ir,ie,ig,ic,O7,ds,AGO,MO,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,AG2,dn,AGO,ARd,KX⟩:=
    ac.BHA uyV 1 (RfS (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,uyV] at KX
  have K7:=Int.cast_le (R:=ℚ).mpr KX
  have K9:=Int.cast_le (R:=ℚ).mpr (show d<= -256 by omega)
  push_cast at K7 K9
  linarith only[ii,iv,ik,ir,ie,ig,ic,K7,K9,AGO,MO,yd,ARd]
set_option maxHeartbeats 7200000
section
def Dy1:VY:=⟨0,4425,-4425,-2652,3861,-8000,1768,0,1326,255⟩
variable {i v k r e w g a c x D h NB:ℤ}
private theorem Lq (base:AAj i v k r e w g a c x D h) (cur:Ah5 i v k r e w g a c x D h)
 (act:0<g ->i<=e) (ASL:g=0 ->20*k+10*w-30*r-60-46*i<=NB) (height:h=256 \/512<=h) (pos:0<=NB) (floor:8*k-4*w-34-31*i<=NB):
  0<=Dy1.value i v k r e g c x D+38*NB:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,Sr,Yk,VG⟩:=base
 obtain ⟨Ry,oT,XH,V7,tC,tU,t19,SO,t21,TN⟩:=cur
 have hg:¬0<g:=OD Ry height
 have K2:=ASL (OC Ry)
 suffices answer:0<=4425*r-4425*e-2652*g+3861*i-8000*v+1768*D+1326*c+255*x+38*NB by
  simp only[VY.value,Dy1,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have KG:0<=-1-(4425*r-4425*e-2652*g+3861*i-8000*v+1768*D+1326*c+255*x+38*NB):=OC hn
 obtain UB|UB:=lt_or_ge ((r-e)/2) (0:ℤ)
 .linarith only[VG,t4,t5,UB]
 .obtain zz1|zz1:=lt_or_ge ((r-e)/2) (1:ℤ)
  .obtain V7|V7:=V7
   .obtain XH|XH:=XH
    .obtain height|height:=height
     .obtain TN|TN|TN:=TN
      .linarith only[KG,pos,t0,Sr,VG,Ry,V7,TN,t9,UB]
      .linarith only[height,t1,VG,XH,t2,TN,t4,t6,zz1]
      .obtain SO|SO|SO|SO:=SO
       .linarith only[KG,pos,t0,Sr,VG,Ry,V7,SO,t9,UB]
       .linarith only[height,t1,VG,XH,t2,SO,t4,t6,zz1]
       .linarith only[KG,height,t0,Sr,Yk,VG,Ry,oT,V7,SO,t4,t9,K2,UB]
       .linarith only[KG,height,t0,Yk,VG,Ry,oT,V7,SO,TN,t4,t9,K2,UB]
     .obtain TN|TN|TN:=TN
      .linarith only[KG,pos,t0,Sr,VG,Ry,V7,TN,t9,UB]
      .linarith only[height,t1,VG,XH,t2,TN,t4,t6,zz1]
      .obtain SO|SO|SO|SO:=SO
       .linarith only[KG,pos,t0,Sr,VG,Ry,V7,SO,t9,UB]
       .linarith only[height,t1,VG,XH,t2,SO,t4,t6,zz1]
       .linarith only[KG,height,t0,Sr,Yk,VG,Ry,oT,V7,SO,t4,t9,K2,UB]
       .linarith only[KG,height,t0,Yk,VG,Ry,oT,V7,SO,TN,t4,t9,K2,UB]
    .obtain height|height:=height
     .obtain TN|TN|TN:=TN
      .linarith only[KG,pos,t0,Sr,VG,Ry,V7,TN,t9,UB]
      .linarith only[height,VG,XH,TN,t4,zz1]
      .obtain SO|SO|SO|SO:=SO
       .linarith only[KG,pos,t0,Sr,VG,Ry,V7,SO,t9,UB]
       .linarith only[height,SO,TN]
       .linarith only[KG,height,t0,Sr,Yk,VG,Ry,oT,V7,SO,t4,t9,K2,UB]
       .linarith only[KG,height,t0,Yk,VG,Ry,oT,V7,SO,TN,t4,t9,K2,UB]
     .obtain TN|TN|TN:=TN
      .linarith only[KG,pos,t0,Sr,VG,Ry,V7,TN,t9,UB]
      .linarith only[height,VG,XH,TN,t4,zz1]
      .obtain SO|SO|SO|SO:=SO
       .linarith only[KG,pos,t0,Sr,VG,Ry,V7,SO,t9,UB]
       .linarith only[height,SO,TN]
       .linarith only[KG,height,t0,Sr,Yk,VG,Ry,oT,V7,SO,t4,t9,K2,UB]
       .linarith only[KG,height,t0,Yk,VG,Ry,oT,V7,SO,TN,t4,t9,K2,UB]
   .linarith only[VG,V7,t4,zz1]
  .obtain XH|XH:=XH
   .obtain V7|V7:=V7
    .obtain TN|TN|TN:=TN
     .linarith only[KG,t0,Sr,VG,Ry,XH,V7,TN,t4,t6,t9,K2,zz1]
     .linarith only[KG,pos,t0,Sr,Yk,VG,Ry,XH,V7,TN,t4,t6,t9,zz1]
     .obtain SO|SO|SO|SO:=SO
      .linarith only[KG,t0,Sr,Yk,VG,Ry,oT,V7,SO,TN,t4,t9,K2,zz1]
      .linarith only[KG,t0,Sr,Yk,VG,Ry,oT,V7,SO,TN,t4,t9,K2,zz1]
      .linarith only[KG,t0,Sr,Yk,VG,Ry,oT,V7,SO,TN,t4,t9,K2,zz1]
      .linarith only[KG,t0,Sr,Yk,VG,Ry,oT,V7,SO,TN,t4,t9,K2,zz1]
    .obtain height|height:=height
     .obtain TN|TN|TN:=TN
      .linarith only[KG,pos,t0,Sr,VG,Ry,t2,TN,t9,zz1]
      .linarith only[KG,height,t0,Sr,Yk,Ry,XH,t2,TN,t4,t6,t9,K2]
      .obtain SO|SO|SO|SO:=SO
       .linarith only[KG,pos,t0,Sr,VG,Ry,t2,SO,t9,zz1]
       .linarith only[KG,height,t0,Sr,Yk,Ry,XH,t2,SO,t4,t6,t9,K2]
       .linarith only[KG,height,t0,Sr,Yk,VG,Ry,V7,t2,SO,t4,t9,K2,zz1]
       .linarith only[KG,height,t0,Yk,VG,Ry,V7,t2,SO,TN,t4,t9,K2,zz1]
     .obtain TN|TN|TN:=TN
      .linarith only[KG,pos,t0,Sr,VG,Ry,t2,TN,t9,zz1]
      .linarith only[KG,height,t0,Sr,Yk,Ry,XH,t2,TN,t4,t6,t9,K2]
      .obtain SO|SO|SO|SO:=SO
       .linarith only[KG,pos,t0,Sr,VG,Ry,t2,SO,t9,zz1]
       .linarith only[KG,height,t0,Sr,Yk,Ry,XH,t2,SO,t4,t6,t9,K2]
       .linarith only[KG,height,t0,Sr,Yk,VG,Ry,V7,t2,SO,t4,t9,K2,zz1]
       .linarith only[KG,height,t0,Yk,VG,Ry,V7,t2,SO,TN,t4,t9,K2,zz1]
   .obtain V7|V7:=V7
    .obtain TN|TN|TN:=TN
     .linarith only[KG,pos,t0,Sr,VG,Ry,t2,TN,t9,zz1]
     .linarith only[KG,pos,t0,Sr,Yk,VG,Ry,XH,V7,TN,t4,t9,zz1]
     .obtain SO|SO|SO|SO:=SO
      .linarith only[KG,pos,t0,Sr,VG,Ry,t2,SO,t9,zz1]
      .linarith only[KG,t0,Sr,Yk,VG,Ry,V7,SO,TN,t4,t7,t9,K2,zz1]
      .linarith only[KG,t0,Sr,Yk,VG,Ry,oT,V7,SO,TN,t4,t9,K2,zz1]
      .linarith only[KG,t0,Sr,Yk,VG,Ry,oT,V7,SO,TN,t4,t9,K2,zz1]
    .obtain height|height:=height
     .obtain TN|TN|TN:=TN
      .linarith only[KG,pos,t0,Sr,VG,Ry,t2,TN,t9,zz1]
      .linarith only[KG,height,pos,t0,Sr,Yk,Ry,XH,t2,TN,t4,t9]
      .obtain SO|SO|SO|SO:=SO
       .linarith only[KG,pos,t0,Sr,VG,Ry,t2,SO,t9,zz1]
       .linarith only[height,SO,TN]
       .linarith only[KG,height,t0,Sr,Yk,VG,Ry,oT,t2,SO,t4,t9,K2,zz1]
       .linarith only[KG,height,t0,Yk,VG,Ry,V7,t2,SO,TN,t4,t9,K2,zz1]
     .obtain TN|TN|TN:=TN
      .linarith only[KG,pos,t0,Sr,VG,Ry,t2,TN,t9,zz1]
      .linarith only[KG,height,pos,t0,Sr,Yk,Ry,XH,t2,TN,t4,t9]
      .obtain SO|SO|SO|SO:=SO
       .linarith only[KG,pos,t0,Sr,VG,Ry,t2,SO,t9,zz1]
       .linarith only[height,SO,TN]
       .linarith only[KG,height,t0,Sr,Yk,VG,Ry,oT,t2,SO,t4,t9,K2,zz1]
       .linarith only[KG,height,t0,Yk,VG,Ry,V7,t2,SO,TN,t4,t9,K2,zz1]
private theorem Ls (base:AAj i v k r e w g a c x D h) (cur:Aix i v k r e w g a c x D h)
 (act:0<g ->i<=e) (ASL:g=0 ->20*k+10*w-30*r-60-46*i<=NB) (height:h=256 \/512<=h) (pos:0<=NB) (floor:8*k-4*w-34-31*i<=NB):
  0<=Dy1.value i v k r e g c x D+38*NB:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,Sr,Yk,VG⟩:=base
 obtain ⟨Ry,oT,XH,V7,tC,tU,t19,SO,t21,TN,t23,t24,t25,t26,t27,t28⟩:=cur
 have hg:0<g:=OD Ry height
 have gi:=act hg
 suffices answer:0<=4425*r-4425*e-2652*g+3861*i-8000*v+1768*D+1326*c+255*x+38*NB by
  simp only[VY.value,Dy1,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have KG:0<=-1-(4425*r-4425*e-2652*g+3861*i-8000*v+1768*D+1326*c+255*x+38*NB):=OC hn
 obtain height|height:=height
 .linarith only[KG,height,pos,t0,Sr,Yk,Ry,t2,t24,t4,t9]
 .linarith only[KG,height,pos,t0,Sr,Yk,Ry,t2,t24,t4,t9]
private theorem Lw (base:AAj i v k r e w g a c x D h) (cur:Ah6 i v k r e w g a c x D h)
 (act:0<g ->i<=e) (ASL:g=0 ->20*k+10*w-30*r-60-46*i<=NB) (height:h=256 \/512<=h) (pos:0<=NB) (floor:8*k-4*w-34-31*i<=NB):
  0<=Dy1.value i v k r e g c x D+38*NB:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,Sr,Yk,VG⟩:=base
 obtain ⟨Ry,oT,XH,V7,tC,tU,t19,SO,t21,TN,t23,t24,t25,t26,t27,t28,t29,tM⟩:=cur
 have hg:0<g:=OD Ry height
 have gi:=act hg
 suffices answer:0<=4425*r-4425*e-2652*g+3861*i-8000*v+1768*D+1326*c+255*x+38*NB by
  simp only[VY.value,Dy1,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have KG:0<=-1-(4425*r-4425*e-2652*g+3861*i-8000*v+1768*D+1326*c+255*x+38*NB):=OC hn
 obtain UB|UB:=lt_or_ge ((r-e)/2) (0:ℤ)
 .linarith only[VG,t4,t5,UB]
 .obtain zz1|zz1:=lt_or_ge ((r-e)/2) (1:ℤ)
  .obtain t27|t27:=t27
   .obtain height|height:=height
    .obtain t26|t26:=t26
     .obtain tC|tC|tC:=tC
      .linarith only[KG,pos,t0,Sr,VG,V7,tC,t26,t27,UB]
      .obtain tM|tM|tM|tM:=tM
       .linarith only[height,tC,tM]
       .linarith only[KG,pos,t0,Sr,VG,tC,t27,tM,t9,UB]
       .linarith only[height,t1,VG,Ry,t2,t24,tM,t4,t6,t8,zz1]
       .linarith only[height,t1,VG,Ry,t2,tM,t4,zz1]
      .linarith only[KG,height,pos,t0,Sr,VG,Ry,tC,t25,t27,t4,UB]
     .linarith only[height,t1,VG,t2,t26,t4,zz1]
    .obtain t26|t26:=t26
     .obtain tC|tC|tC:=tC
      .linarith only[KG,pos,t0,Sr,VG,V7,tC,t26,t27,UB]
      .obtain tM|tM|tM|tM:=tM
       .linarith only[height,tC,tM]
       .linarith only[KG,pos,t0,Sr,VG,tC,t27,tM,t9,UB]
       .linarith only[height,t1,VG,Ry,t2,t24,tM,t4,t6,t8,zz1]
       .linarith only[height,t1,VG,Ry,t2,tM,t4,zz1]
      .linarith only[KG,height,pos,t0,Sr,VG,Ry,tC,t25,t27,t4,UB]
     .linarith only[height,t1,VG,t2,t26,t4,zz1]
   .linarith only[VG,t27,t4,zz1]
  .obtain height|height:=height
   .obtain t26|t26:=t26
    .obtain tC|tC|tC:=tC
     .linarith only[KG,pos,t0,Sr,VG,V7,tC,t2,t26,zz1]
     .obtain tM|tM|tM|tM:=tM
      .linarith only[height,tC,tM]
      .linarith only[KG,pos,t0,Sr,VG,tC,t2,tM,t9,zz1]
      .linarith only[KG,height,pos,t0,Sr,Ry,t2,t24,t25,tM,t4,t7,t8,t9]
      .linarith only[KG,height,pos,t0,Sr,Ry,t2,t25,tM,t4,t9]
     .linarith only[KG,height,pos,t0,Sr,VG,Ry,tC,t2,t25,t4,zz1]
    .obtain tM|tM|tM|tM:=tM
     .linarith only[KG,height,pos,t0,Sr,V7,t2,t25,t26,tM,t4]
     .linarith only[KG,height,pos,t0,Sr,V7,t2,t25,t26,tM,t4]
     .linarith only[KG,height,pos,t0,Sr,Ry,t2,t24,t25,tM,t4,t7,t8,t9]
     .linarith only[KG,height,pos,t0,Sr,Ry,t2,t25,tM,t4,t9]
   .obtain t26|t26:=t26
    .obtain tC|tC|tC:=tC
     .linarith only[KG,pos,t0,Sr,VG,V7,tC,t2,t26,zz1]
     .obtain tM|tM|tM|tM:=tM
      .linarith only[height,tC,tM]
      .linarith only[KG,pos,t0,Sr,VG,tC,t2,tM,t9,zz1]
      .linarith only[KG,height,pos,t0,Sr,Ry,t2,t24,t25,tM,t4,t7,t8,t9]
      .linarith only[KG,height,pos,t0,Sr,Ry,t2,t25,tM,t4,t9]
     .linarith only[KG,height,pos,t0,Sr,VG,Ry,tC,t2,t25,t4,zz1]
    .obtain tM|tM|tM|tM:=tM
     .linarith only[KG,height,pos,t0,Sr,V7,t2,t25,t26,tM,t4]
     .linarith only[KG,height,pos,t0,Sr,V7,t2,t25,t26,tM,t4]
     .linarith only[KG,height,pos,t0,Sr,Ry,t2,t24,t25,tM,t4,t7,t8,t9]
     .linarith only[KG,height,pos,t0,Sr,Ry,t2,t25,tM,t4,t9]
private theorem Lx (base:AAj i v k r e w g a c x D h) (cur:Ah9 i v k r e w g a c x D h)
 (act:0<g ->i<=e) (ASL:g=0 ->20*k+10*w-30*r-60-46*i<=NB) (height:h=256 \/512<=h) (pos:0<=NB) (floor:8*k-4*w-34-31*i<=NB):
  0<=Dy1.value i v k r e g c x D+38*NB:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,Sr,Yk,VG⟩:=base
 obtain ⟨Ry,oT,XH,V7,tC,tU,t19,SO,t21,TN,t23,t24,t25,t26,t27⟩:=cur
 have hg:0<g:=OD Ry height
 have gi:=act hg
 suffices answer:0<=4425*r-4425*e-2652*g+3861*i-8000*v+1768*D+1326*c+255*x+38*NB by
  simp only[VY.value,Dy1,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have KG:0<=-1-(4425*r-4425*e-2652*g+3861*i-8000*v+1768*D+1326*c+255*x+38*NB):=OC hn
 obtain UB|UB:=lt_or_ge ((r-e)/2) (359:ℤ)
 .obtain zz1|zz1:=lt_or_ge ((r-e)/2) (358:ℤ)
  .obtain height|height:=height
   .obtain tU|tU|tU|tU:=tU
    .linarith only[height,t1,VG,tU,t2,t24,t25,t4,t8,zz1]
    .linarith only[KG,height,pos,t0,Sr,Ry,tU,t2,t24,t25,t4,t8,t9]
    .linarith only[height,t1,VG,Ry,tU,t2,t24,t4,t7,t8,zz1]
    .linarith only[KG,floor,height,t0,Sr,Yk,tU,t2,t24,t25,t4,t7,t8,t9]
   .linarith only[height,t1,VG,Ry,t2,t24,t25,t4,t8,zz1]
  .obtain XH|XH:=XH
   .linarith only[KG,pos,t0,Sr,Yk,VG,XH,t2,t24,t26,t4,t8,t9,zz1]
   .obtain height|height:=height
    .obtain t27|t27:=t27
     .linarith only[KG,height,pos,t0,Sr,Yk,VG,XH,t27,t9,zz1]
     .obtain tU|tU|tU|tU:=tU
      .linarith only[height,XH,tU]
      .linarith only[KG,floor,height,t0,Sr,VG,XH,tU,t2,t24,t27,t3,t6,t9,zz1]
      .linarith only[KG,height,pos,Sr,Yk,VG,Ry,tU,t2,t24,t27,t4,t7,t9,UB]
      .linarith only[KG,floor,height,t0,Sr,Yk,VG,XH,tU,t2,t24,t27,t3,t9,zz1]
    .linarith only[height,t1,VG,Ry,t2,t24,t25,t4,t8,UB]
 .obtain XH|XH:=XH
  .linarith only[KG,pos,t0,Sr,Yk,VG,XH,V7,t2,t24,t25,t4,t8,UB]
  .obtain height|height:=height
   .linarith only[KG,height,pos,t0,Sr,Yk,VG,XH,V7,t2,UB]
   .obtain tU|tU|tU|tU:=tU
    .linarith only[height,XH,tU]
    .linarith only[KG,floor,height,t0,Sr,Ry,V7,tU,t2,t24,t25,t4,t7,t8]
    .obtain t27|t27:=t27
     .linarith only[KG,height,pos,t0,Sr,Yk,Ry,V7,tU,t24,t27,t4,t7,t8]
     .linarith only[KG,height,pos,t0,Sr,Yk,Ry,V7,tU,t2,t24,t27,t4,t7]
    .linarith only[KG,floor,height,t0,Sr,Yk,Ry,V7,tU,t2,t24,t25,t4,t8]
theorem OJV (height:h=256 \/512<=h):Dy1.GoodG9 38 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts act NB pos floor ASL
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact Lq base cur act ASL height pos floor
 .exact Ls base cur act ASL height pos floor
 .exact Lw base cur act ASL height pos floor
 .exact Lx base cur act ASL height pos floor
end
theorem OVX {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {NB:ℚ}
 (ac:BK0 x h H y m db dp NB) (row:(1024<=H/\ 4096<=y)):GRx x db dp NB:=by
 have heq:=row.1
 have O1:=ac.I7u
 have hh:=ac.hh
 have yd:=ac.yd
 have MO:=Int.cast_le (R:=ℚ).mpr (ac.mass)
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,AG2,_,dn,AGO,ARd,KX⟩:=
    ac.EIv Dy1 38 (OJV (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
 simp only[VY.vZ,Dy1] at KX
 have A0N:=Int.cast_le (R:=ℚ).mpr KX
 have K3:=Int.cast_le (R:=ℚ).mpr (show d<= -256 by omega)
 push_cast at A0N K3 MO
 unfold GRx
 unfold LV at ie ic AGO yd ⊢
 linarith only[ii,iv,ik,ir,ie,ig,ic,A0N,K3,AGO,MO,yd,ARd]
theorem Rem {x:ℕ->ℚ} {h H y m:ℤ} {db dp τ:ℕ} {NB:ℚ}
 (ac:BK0 x h H y m db dp NB) (po:CLk x h H y m db dp NB τ) (row:(1024<=H/\ 4096<=y)):up6 x db dp NB τ:=by
 have AwA:A4E x db dp NB τ 256 (LV x):=by
  apply C52 po
  .have UG:=ac.hh
   clear * - row UG
   omega
  .have K6:=ac.mass
   have BNa:=ac.AiD
   have z78:=Int.cast_le (R:=ℚ).mpr (show m<=y by clear * - K6 BNa row;omega)
   push_cast at z78
   linarith only[z78,ac.yd]
 have EHa:=OVX ac row
 have Bhk:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,AG2,dn,AGO,KX⟩:=ac.vZ uyJ (RfF (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
 simp only[VY.vZ,uyJ] at KX
 have O7:=Int.cast_le (R:=ℚ).mpr KX
 have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -256 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 4096<=y by omega)
 have MO:=Int.cast_le (R:=ℚ).mpr mass
 push_cast at O7 ds low MO
 right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;refine ⟨AwA,?_⟩;refine ⟨EHa,?_,?_⟩
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,AG2,dn,AGO,ARd,KX⟩:=ac.BHA D02 13749 (OU5 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,D02] at KX
  have K4:=Int.cast_le (R:=ℚ).mpr KX
  have K3:=Int.cast_le (R:=ℚ).mpr (show d<= -256 by omega)
  push_cast at K4 K3
  linarith only[ii,iv,ik,ir,ie,ig,ic,K4,K3,AGO,MO,yd,ARd]
 refine ⟨?_,?_⟩
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,AG2,dn,AGO,ARd,KX⟩:=
    ac.BHA uyA 3 (Rea (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,uyA] at KX
  have A8S:=Int.cast_le (R:=ℚ).mpr KX
  have K5:=Int.cast_le (R:=ℚ).mpr (show d<= -256 by omega)
  push_cast at A8S K5
  unfold LV at ie ic AGO yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,A8S,K5,AGO,MO,yd,ARd]
 refine ⟨by linarith only[low,yd],?_,?_,?_,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,O7,ds,AGO,MO,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,AG2,dn,AGO,KX⟩:=ac.vZ uxl (Ris (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,uxl] at KX
  have O7:=Int.cast_le (R:=ℚ).mpr KX
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -256 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 4096<=y by omega)
  have MO:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at O7 ds low MO
  linarith only[ii,iv,ik,ir,ie,ig,ic,O7,ds,AGO,MO,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,AG2,dn,AGO,KX⟩:=ac.vZ uxm (Rit (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,uxm] at KX
  have O7:=Int.cast_le (R:=ℚ).mpr KX
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -256 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 4096<=y by omega)
  have MO:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at O7 ds low MO
  linarith only[ii,iv,ik,ir,ie,ig,ic,O7,ds,AGO,MO,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,AG2,dn,AGO,KX⟩:=ac.vZ uxn (Riu (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,uxn] at KX
  have O7:=Int.cast_le (R:=ℚ).mpr KX
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -256 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 4096<=y by omega)
  have MO:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at O7 ds low MO
  linarith only[ii,iv,ik,ir,ie,ig,ic,O7,ds,AGO,MO,yd]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgePart3x70
section ProofsTEdgePart1x70
set_option maxHeartbeats 3700000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
theorem Req {x:ℕ->ℚ} {h H y m:ℤ} {db dp τ:ℕ} {NB:ℚ}
 (ac:BK0 x h H y m db dp NB) (po:CLk x h H y m db dp NB τ) (row:(H=64/\ 2560<=y/\ y<=9344/\ 20*m<=0+11*y)):up6 x db dp NB τ:=by
 have AwA:A4E x db dp NB τ 16 ((11*LV x/20)):=by
  apply C52 po
  .have UG:=ac.hh
   clear * - row UG
   omega
  .have K6:=ac.mass
   have BNa:=ac.AiD
   have z78:=Int.cast_le (R:=ℚ).mpr (show 20*m<=11*y by clear * - K6 BNa row;omega)
   push_cast at z78
   linarith only[z78,ac.yd]
 have L5:=SDC ac row
 have Bhk:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,uhy⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,AG2,dn,AGO,KX⟩:=ac.vZ uyM (RfJ (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
 simp only[VY.vZ,uyM] at KX
 have O7:=Int.cast_le (R:=ℚ).mpr KX
 have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 2560<=y by omega)
 have high:=Int.cast_le (R:=ℚ).mpr (show y<=9344 by omega)
 have MO:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at O7 ds low MO high
 right;right;right;right;left;refine ⟨AwA,?_⟩;refine ⟨?_,?_⟩
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,AG2,dn,AGO,ARd,KX⟩:=ac.BHA D0u 94 (OUx (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,D0u] at KX
  have K4:=Int.cast_le (R:=ℚ).mpr KX
  have K3:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  push_cast at K4 K3
  linarith only[ii,iv,ik,ir,ie,ig,ic,K4,K3,AGO,MO,yd,ARd]
 refine ⟨L5,?_⟩;refine ⟨by linarith only[low,yd],by linarith only[high,yd],?_,?_,?_,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,O7,ds,AGO,MO,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,AG2,dn,AGO,KX⟩:=ac.vZ ur7 (IBR (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,ur7] at KX
  have O7:=Int.cast_le (R:=ℚ).mpr KX
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 2560<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=9344 by omega)
  have MO:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at O7 ds low MO high
  linarith only[ii,iv,ik,ir,ie,ig,ic,O7,ds,AGO,MO,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,AG2,dn,AGO,KX⟩:=ac.vZ ur1 (H9t (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,ur1] at KX
  have O7:=Int.cast_le (R:=ℚ).mpr KX
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 2560<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=9344 by omega)
  have MO:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at O7 ds low MO high
  linarith only[ii,iv,ik,ir,ie,ig,ic,O7,ds,AGO,MO,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,AG2,dn,AGO,KX⟩:=ac.vZ ur2 (H9u (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,ur2] at KX
  have O7:=Int.cast_le (R:=ℚ).mpr KX
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 2560<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=9344 by omega)
  have MO:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at O7 ds low MO high
  linarith only[ii,iv,ik,ir,ie,ig,ic,O7,ds,AGO,MO,yd]
theorem Rer {x:ℕ->ℚ} {h H y m:ℤ} {db dp τ:ℕ} {NB:ℚ}
 (ac:BK0 x h H y m db dp NB) (po:CLk x h H y m db dp NB τ) (row:(H=64/\ 9472<=y/\ y<=11904/\ 25*m<=0+13*y)):up6 x db dp NB τ:=by
 have AwA:A4E x db dp NB τ 16 ((13*LV x/25)):=by
  apply C52 po
  .have UG:=ac.hh
   clear * - row UG
   omega
  .have K6:=ac.mass
   have BNa:=ac.AiD
   have z78:=Int.cast_le (R:=ℚ).mpr (show 25*m<=13*y by clear * - K6 BNa row;omega)
   push_cast at z78
   linarith only[z78,ac.yd]
 have L5:=SDD ac row
 have Bhk:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,uhy⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,AG2,dn,AGO,KX⟩:=ac.vZ uyN (RfK (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
 simp only[VY.vZ,uyN] at KX
 have O7:=Int.cast_le (R:=ℚ).mpr KX
 have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 9472<=y by omega)
 have high:=Int.cast_le (R:=ℚ).mpr (show y<=11904 by omega)
 have MO:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at O7 ds low MO high
 right;right;right;right;right;left;refine ⟨AwA,?_⟩;refine ⟨?_,?_⟩
 .have limit:=(ac.AiD hh).2
  have Kw:=(Int.cast_le (R:=ℚ).mpr limit)
  push_cast at Kw
  obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,AG2,dn,AGO,ARd,KX⟩:=ac.BHA DZm 901 (LFY (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,DZm] at KX
  have K8:=Int.cast_le (R:=ℚ).mpr KX
  have Kj:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  push_cast at K8 Kj
  linarith only[ii,iv,ik,ir,ie,ig,ic,K8,Kj,AGO,yd,ARd,Kw]
 refine ⟨?_,?_⟩
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,AG2,dn,AGO,ARd,KX⟩:=ac.BHA D0v 94 (OUy (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,D0v] at KX
  have K4:=Int.cast_le (R:=ℚ).mpr KX
  have K3:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  push_cast at K4 K3
  linarith only[ii,iv,ik,ir,ie,ig,ic,K4,K3,AGO,MO,yd,ARd]
 refine ⟨L5,?_⟩;refine ⟨?_,?_,?_⟩
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,AG2,dn,AGO,ARd,KX⟩:=
    ac.BHA utb 0 (Jmh (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,utb] at KX
  have A8S:=Int.cast_le (R:=ℚ).mpr KX
  have K5:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  push_cast at A8S K5
  unfold LV at ie ic AGO yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,A8S,K5,AGO,MO,yd,ARd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,AG2,dn,AGO,ARd,KX⟩:=
    ac.BHA uvn 1 (Mxe (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,uvn] at KX
  have A8S:=Int.cast_le (R:=ℚ).mpr KX
  have K5:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  push_cast at A8S K5
  unfold LV at ie ic AGO yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,A8S,K5,AGO,MO,yd,ARd]
 refine ⟨by linarith only[low,yd],by linarith only[high,yd],?_,?_,?_,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,O7,ds,AGO,MO,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,AG2,dn,AGO,KX⟩:=ac.vZ ur7 (IBR (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,ur7] at KX
  have O7:=Int.cast_le (R:=ℚ).mpr KX
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 9472<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=11904 by omega)
  have MO:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at O7 ds low MO high
  linarith only[ii,iv,ik,ir,ie,ig,ic,O7,ds,AGO,MO,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,AG2,dn,AGO,KX⟩:=ac.vZ ur1 (H9t (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,ur1] at KX
  have O7:=Int.cast_le (R:=ℚ).mpr KX
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 9472<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=11904 by omega)
  have MO:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at O7 ds low MO high
  linarith only[ii,iv,ik,ir,ie,ig,ic,O7,ds,AGO,MO,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,AG2,dn,AGO,KX⟩:=ac.vZ ur2 (H9u (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,ur2] at KX
  have O7:=Int.cast_le (R:=ℚ).mpr KX
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 9472<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=11904 by omega)
  have MO:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at O7 ds low MO high
  linarith only[ii,iv,ik,ir,ie,ig,ic,O7,ds,AGO,MO,yd]
theorem Ret {x:ℕ->ℚ} {h H y m:ℤ} {db dp τ:ℕ} {NB:ℚ}
 (ac:BK0 x h H y m db dp NB) (po:CLk x h H y m db dp NB τ) (row:(H=64/\ 12032<=y/\ y<=14208/\ 255*m<=13056+128*y)):up6 x db dp NB τ:=by
 have AwA:A4E x db dp NB τ 16 (((13056+128*LV x)/255)):=by
  apply C52 po
  .have UG:=ac.hh
   clear * - row UG
   omega
  .have K6:=ac.mass
   have BNa:=ac.AiD
   have z78:=Int.cast_le (R:=ℚ).mpr (show 255*m<=13056+128*y by clear * - K6 BNa row;omega)
   push_cast at z78
   linarith only[z78,ac.yd]
 have L5:=SDE ac row
 have Bhk:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,uhy⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,AG2,dn,AGO,KX⟩:=ac.vZ uyO (RfL (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
 simp only[VY.vZ,uyO] at KX
 have O7:=Int.cast_le (R:=ℚ).mpr KX
 have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 12032<=y by omega)
 have high:=Int.cast_le (R:=ℚ).mpr (show y<=14208 by omega)
 have MO:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at O7 ds low MO high
 right;right;right;right;right;right;left;refine ⟨AwA,?_⟩;refine ⟨?_,?_⟩
 .have AIl:=ac.AiD (by omega)
  have tip:=Int.cast_le (R:=ℚ).mpr (show 3*m<=4550+y by omega)
  push_cast at tip
  obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,AG2,dn,AGO,ARd,KX⟩:=ac.BHA D0w 9118 (OUz (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,D0w] at KX
  have K4:=Int.cast_le (R:=ℚ).mpr KX
  have K3:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  push_cast at K4 K3
  linarith only[ii,iv,ik,ir,ie,ig,ic,K4,K3,AGO,MO,yd,ARd,tip]
 refine ⟨L5,?_⟩;refine ⟨?_,?_,?_⟩
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,AG2,dn,AGO,ARd,KX⟩:=
    ac.BHA utb 0 (Jmh (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,utb] at KX
  have A8S:=Int.cast_le (R:=ℚ).mpr KX
  have K5:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  push_cast at A8S K5
  unfold LV at ie ic AGO yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,A8S,K5,AGO,MO,yd,ARd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,AG2,dn,AGO,ARd,KX⟩:=
    ac.BHA uvn 1 (Mxe (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,uvn] at KX
  have A8S:=Int.cast_le (R:=ℚ).mpr KX
  have K5:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  push_cast at A8S K5
  unfold LV at ie ic AGO yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,A8S,K5,AGO,MO,yd,ARd]
 refine ⟨⟨by linarith only[low,yd],by linarith only[high,yd],?_,?_,?_,?_,?_⟩,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,O7,ds,AGO,MO,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,AG2,dn,AGO,KX⟩:=ac.vZ ur7 (IBR (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,ur7] at KX
  have O7:=Int.cast_le (R:=ℚ).mpr KX
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 12032<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=14208 by omega)
  have MO:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at O7 ds low MO high
  linarith only[ii,iv,ik,ir,ie,ig,ic,O7,ds,AGO,MO,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,AG2,dn,AGO,KX⟩:=ac.vZ ur1 (H9t (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,ur1] at KX
  have O7:=Int.cast_le (R:=ℚ).mpr KX
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 12032<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=14208 by omega)
  have MO:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at O7 ds low MO high
  linarith only[ii,iv,ik,ir,ie,ig,ic,O7,ds,AGO,MO,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,AG2,dn,AGO,KX⟩:=ac.vZ uvH (Mtm (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,uvH] at KX
  have O7:=Int.cast_le (R:=ℚ).mpr KX
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 12032<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=14208 by omega)
  have MO:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at O7 ds low MO high
  linarith only[ii,iv,ik,ir,ie,ig,ic,O7,ds,AGO,MO,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,AG2,dn,AGO,KX⟩:=ac.vZ ur2 (H9u (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,ur2] at KX
  have O7:=Int.cast_le (R:=ℚ).mpr KX
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 12032<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=14208 by omega)
  have MO:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at O7 ds low MO high
  linarith only[ii,iv,ik,ir,ie,ig,ic,O7,ds,AGO,MO,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,AG2,dn,AGO,ARd,KX⟩:=
    ac.BHA uyW 1 (RfT (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,uyW] at KX
  have K7:=Int.cast_le (R:=ℚ).mpr KX
  have K9:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  push_cast at K7 K9
  linarith only[ii,iv,ik,ir,ie,ig,ic,K7,K9,AGO,MO,yd,ARd]
theorem Reu {x:ℕ->ℚ} {h H y m:ℤ} {db dp τ:ℕ} {NB:ℚ}
 (ac:BK0 x h H y m db dp NB) (po:CLk x h H y m db dp NB τ) (row:(H=64/\ 14336<=y)):up6 x db dp NB τ:=by
 have AwA:A4E x db dp NB τ 16 (LV x):=by
  apply C52 po
  .have UG:=ac.hh
   clear * - row UG
   omega
  .have K6:=ac.mass
   have BNa:=ac.AiD
   have z78:=Int.cast_le (R:=ℚ).mpr (show m<=y by clear * - K6 BNa row;omega)
   push_cast at z78
   linarith only[z78,ac.yd]
 have FIi:=Odx ac row
 have L5:=SDF ac row
 have Bhk:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,AG2,dn,AGO,KX⟩:=ac.vZ ur7 (IBR (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
 simp only[VY.vZ,ur7] at KX
 have O7:=Int.cast_le (R:=ℚ).mpr KX
 have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 14336<=y by omega)
 have MO:=Int.cast_le (R:=ℚ).mpr mass
 push_cast at O7 ds low MO
 right;right;right;right;right;right;right;left;refine ⟨AwA,?_⟩;refine ⟨FIi,?_,?_⟩
 .unfold HRf
  by_cases Yw:17280<=y
  .left
   have Yw:=Int.cast_le (R:=ℚ).mpr Yw
   push_cast at Yw
   linarith only[yd,Yw]
  .right
   have limit:=ac.OVT hh yl (by omega)
   have Kw:=(Int.cast_le (R:=ℚ).mpr limit)
   push_cast at Kw
   obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,AG2,dn,AGO,ARd,KX⟩:=ac.BHA DZm 901 (LFY (by omega))
   obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
   simp only[VY.vZ,DZm] at KX
   have K8:=Int.cast_le (R:=ℚ).mpr KX
   have Kj:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
   push_cast at K8 Kj
   linarith only[ii,iv,ik,ir,ie,ig,ic,K8,Kj,AGO,yd,ARd,Kw]
 refine ⟨?_,?_⟩
 .have AIl:=ac.AiD (by omega)
  have tip:=Int.cast_le (R:=ℚ).mpr (show 3*m<=4550+y by omega)
  push_cast at tip
  obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,AG2,dn,AGO,ARd,KX⟩:=ac.BHA D0x 146 (OU0 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,D0x] at KX
  have K4:=Int.cast_le (R:=ℚ).mpr KX
  have K3:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  push_cast at K4 K3
  linarith only[ii,iv,ik,ir,ie,ig,ic,K4,K3,AGO,MO,yd,ARd,tip]
 refine ⟨L5,?_⟩;refine ⟨?_,?_⟩
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,AG2,dn,AGO,ARd,KX⟩:=
    ac.BHA utb 0 (Jmh (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,utb] at KX
  have A8S:=Int.cast_le (R:=ℚ).mpr KX
  have K5:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  push_cast at A8S K5
  unfold LV at ie ic AGO yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,A8S,K5,AGO,MO,yd,ARd]
 refine ⟨⟨by linarith only[low,yd],?_,?_⟩,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,O7,ds,AGO,MO,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,AG2,dn,AGO,KX⟩:=ac.vZ uvH (Mtm (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,uvH] at KX
  have O7:=Int.cast_le (R:=ℚ).mpr KX
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 14336<=y by omega)
  have MO:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at O7 ds low MO
  linarith only[ii,iv,ik,ir,ie,ig,ic,O7,ds,AGO,MO,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,AG2,dn,AGO,ARd,KX⟩:=
    ac.BHA uyX 2 (Rey (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,uyX] at KX
  have K7:=Int.cast_le (R:=ℚ).mpr KX
  have K9:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  push_cast at K7 K9
  linarith only[ii,iv,ik,ir,ie,ig,ic,K7,K9,AGO,MO,yd,ARd]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgePart1x70
section ProofsTEdgePart2x70
set_option maxHeartbeats 3700000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
section
def Dy6:VY:=⟨0,1344,-1344,-810,1063,-2000,540,2000,764,83⟩
variable {i v k r e w g a c x D h NB:ℤ}
private theorem Mr (base:AAj i v k r e w g a c x D h) (cur:Ah5 i v k r e w g a c x D h)
 (act:0<g ->i<=e) (ASL:g=0 ->20*k+10*w-30*r-60-46*i<=NB) (height:h=32) (pos:0<=NB) (floor:8*k-4*w-34-31*i<=NB):
  0<=Dy6.value i v k r e g c x D+12*NB:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,Sr,Yk,VG⟩:=base
 obtain ⟨Ry,oT,XH,V7,tC,tU,t19,SO,t21,TN⟩:=cur
 have hg:¬0<g:=OD Ry height
 have K2:=ASL (OC Ry)
 suffices answer:0<=1344*r-1344*e-810*g+1063*i-2000*v+540*D+764*c+83*x+12*NB by
  simp only[VY.value,Dy6,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have KG:0<=-1-(1344*r-1344*e-810*g+1063*i-2000*v+540*D+764*c+83*x+12*NB):=OC hn
 obtain UB|UB:=lt_or_ge ((r-e)/2) (0:ℤ)
 .linarith only[VG,t4,t5,UB]
 .obtain zz1|zz1:=lt_or_ge ((r-e)/2) (1:ℤ)
  .obtain V7|V7:=V7
   .obtain XH|XH:=XH
    .obtain TN|TN|TN:=TN
     .linarith only[KG,pos,t0,Sr,VG,Ry,V7,TN,t9,UB]
     .linarith only[height,t1,VG,XH,t2,TN,t4,t6,zz1]
     .obtain SO|SO|SO|SO:=SO
      .linarith only[KG,pos,t0,Sr,VG,Ry,V7,SO,t9,UB]
      .linarith only[height,SO,TN]
      .linarith only[KG,height,t0,Sr,Yk,VG,Ry,oT,V7,SO,t4,t9,K2,UB]
      .linarith only[KG,height,t0,Yk,VG,Ry,oT,V7,SO,TN,t4,t9,K2,UB]
    .obtain TN|TN|TN:=TN
     .linarith only[KG,pos,t0,Sr,VG,Ry,V7,TN,t9,UB]
     .linarith only[height,VG,XH,TN,t4,zz1]
     .obtain SO|SO|SO|SO:=SO
      .linarith only[KG,pos,t0,Sr,VG,Ry,V7,SO,t9,UB]
      .linarith only[height,SO,TN]
      .linarith only[KG,height,t0,Sr,Yk,VG,Ry,oT,V7,SO,t4,t9,K2,UB]
      .linarith only[KG,height,t0,Yk,VG,Ry,oT,V7,SO,TN,t4,t9,K2,UB]
   .linarith only[VG,V7,t4,zz1]
  .obtain XH|XH:=XH
   .obtain TN|TN|TN:=TN
    .linarith only[KG,pos,t0,Sr,VG,Ry,t2,TN,t9,zz1]
    .linarith only[KG,height,pos,t0,Sr,Yk,Ry,XH,t2,TN,t4,t6,t9]
    .obtain SO|SO|SO|SO:=SO
     .linarith only[KG,pos,t0,Sr,VG,Ry,t2,SO,t9,zz1]
     .linarith only[height,SO,TN]
     .linarith only[KG,height,t0,Sr,Yk,VG,Ry,oT,t2,SO,t4,t9,K2,zz1]
     .linarith only[KG,height,t0,Yk,VG,Ry,oT,t2,SO,TN,t4,t9,K2,zz1]
   .obtain TN|TN|TN:=TN
    .linarith only[KG,pos,t0,Sr,VG,Ry,t2,TN,t9,zz1]
    .linarith only[KG,height,t0,Sr,Yk,Ry,XH,t2,TN,t4,t6,t9,K2]
    .obtain SO|SO|SO|SO:=SO
     .linarith only[KG,pos,t0,Sr,VG,Ry,t2,SO,t9,zz1]
     .linarith only[height,SO,TN]
     .linarith only[KG,height,t0,Sr,Yk,VG,Ry,oT,t2,SO,t4,t9,K2,zz1]
     .linarith only[KG,height,t0,Yk,VG,Ry,oT,t2,SO,TN,t4,t9,K2,zz1]
private theorem Mx (base:AAj i v k r e w g a c x D h) (cur:Aix i v k r e w g a c x D h)
 (act:0<g ->i<=e) (ASL:g=0 ->20*k+10*w-30*r-60-46*i<=NB) (height:h=32) (pos:0<=NB) (floor:8*k-4*w-34-31*i<=NB):
  0<=Dy6.value i v k r e g c x D+12*NB:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,Sr,Yk,VG⟩:=base
 obtain ⟨Ry,oT,XH,V7,tC,tU,t19,SO,t21,TN,t23,t24,t25,t26,t27,t28⟩:=cur
 have hg:0<g:=OD Ry height
 have gi:=act hg
 suffices answer:0<=1344*r-1344*e-810*g+1063*i-2000*v+540*D+2000*e+764*c+83*x+12*NB by
  simp only[VY.value,Dy6,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have KG:0<=-1-(1344*r-1344*e-810*g+1063*i-2000*v+540*D+2000*e+764*c+83*x+12*NB):=OC hn
 linarith only[KG,height,pos,t0,Sr,Yk,Ry,t2,t24,t3,t9]
private theorem N0 (base:AAj i v k r e w g a c x D h) (cur:Ah6 i v k r e w g a c x D h)
 (act:0<g ->i<=e) (ASL:g=0 ->20*k+10*w-30*r-60-46*i<=NB) (height:h=32) (pos:0<=NB) (floor:8*k-4*w-34-31*i<=NB):
  0<=Dy6.value i v k r e g c x D+12*NB:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,Sr,Yk,VG⟩:=base
 obtain ⟨Ry,oT,XH,V7,tC,tU,t19,SO,t21,TN,t23,t24,t25,t26,t27,t28,t29,tM⟩:=cur
 have hg:0<g:=OD Ry height
 have gi:=act hg
 suffices answer:0<=1344*r-1344*e-810*g+1063*i-2000*v+540*D+2000*e+764*c+83*x+12*NB by
  simp only[VY.value,Dy6,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have KG:0<=-1-(1344*r-1344*e-810*g+1063*i-2000*v+540*D+2000*e+764*c+83*x+12*NB):=OC hn
 obtain XH|XH:=XH
 .linarith only[KG,height,pos,t0,Sr,oT,XH,V7,t2,t25,t5]
 .obtain tM|tM|tM|tM:=tM
  .linarith only[height,XH,tM]
  .obtain t27|t27:=t27
   .linarith only[KG,pos,t0,Sr,oT,XH,V7,t27,tM,t5]
   .linarith only[KG,pos,t0,Sr,oT,XH,V7,t2,t27,tM]
  .linarith only[KG,height,pos,t0,Sr,Ry,oT,V7,t2,t24,t28,tM,t7,t8]
  .linarith only[KG,height,pos,t0,Sr,Ry,oT,V7,t2,t25,tM]
private theorem N1 (base:AAj i v k r e w g a c x D h) (cur:Ah9 i v k r e w g a c x D h)
 (act:0<g ->i<=e) (ASL:g=0 ->20*k+10*w-30*r-60-46*i<=NB) (height:h=32) (pos:0<=NB) (floor:8*k-4*w-34-31*i<=NB):
  0<=Dy6.value i v k r e g c x D+12*NB:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,Sr,Yk,VG⟩:=base
 obtain ⟨Ry,oT,XH,V7,tC,tU,t19,SO,t21,TN,t23,t24,t25,t26,t27⟩:=cur
 have hg:0<g:=OD Ry height
 have gi:=act hg
 suffices answer:0<=1344*r-1344*e-810*g+1063*i-2000*v+540*D+2000*e+764*c+83*x+12*NB by
  simp only[VY.value,Dy6,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have KG:0<=-1-(1344*r-1344*e-810*g+1063*i-2000*v+540*D+2000*e+764*c+83*x+12*NB):=OC hn
 obtain UB|UB:=lt_or_ge ((r-e)/2) (45:ℤ)
 .obtain tU|tU|tU|tU:=tU
  .linarith only[KG,height,pos,t0,t1,Sr,Yk,oT,tU,t24,t25,t8,t9]
  .linarith only[KG,height,pos,t0,t1,Sr,Ry,oT,tU,t24,t25,t8,t9]
  .linarith only[KG,height,pos,Sr,Yk,VG,Ry,V7,tU,t2,t24,t4,t7,t8,UB]
  .linarith only[KG,floor,height,t0,t1,Sr,Yk,oT,V7,tU,t24,t25,t3,t8,t9]
 .obtain XH|XH:=XH
  .linarith only[KG,height,pos,t0,t1,Sr,Yk,oT,XH,t24,t25,t8,t9]
  .linarith only[KG,height,pos,t0,Sr,Yk,VG,oT,XH,V7,UB]
theorem OJq (height:h=32):Dy6.GoodG9 12 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts act NB pos floor ASL
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact Mr base cur act ASL height pos floor
 .exact Mx base cur act ASL height pos floor
 .exact N0 base cur act ASL height pos floor
 .exact N1 base cur act ASL height pos floor
end
theorem Odr {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {NB:ℚ}
 (ac:BK0 x h H y m db dp NB) (row:(H=128/\ 256<=y/\ y<=8192/\ 5*m<=400+2*y)) (C2T:768*m<=161*y):HSD x db dp NB:=by
 have heq:=row.1
 have hh:=ac.hh
 have yd:=ac.yd
 have MO:=Int.cast_le (R:=ℚ).mpr C2T
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,AG2,BfS,dn,AGO,ARd,KX⟩:=
    ac.EIv Dy6 12 (OJq (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
 simp only[VY.vZ,Dy6] at KX
 have A0N:=Int.cast_le (R:=ℚ).mpr KX
 have K3:=Int.cast_le (R:=ℚ).mpr (show d<= -32 by omega)
 push_cast at A0N K3 MO
 unfold HSD
 have hq:(h:ℚ)=32:=by exact_mod_cast (show h=32 by omega)
 unfold LV at ie ic BfS AGO yd ⊢
 linarith only[ii,iv,ik,ir,ie,ig,ic,A0N,K3,AGO,MO,yd,ARd,BfS,hq]
section
def Dy7:VY:=⟨0,1374,-1374,-828,1194,-1808,552,1796,414,94⟩
variable {i v k r e w g a c x D h NB:ℤ}
private theorem N2 (base:AAj i v k r e w g a c x D h) (cur:Ah5 i v k r e w g a c x D h)
 (act:0<g ->i<=e) (ASL:g=0 ->20*k+10*w-30*r-60-46*i<=NB) (height:h=32) (pos:0<=NB) (floor:8*k-4*w-34-31*i<=NB):
  0<=Dy7.value i v k r e g c x D+10*NB:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,Sr,Yk,VG⟩:=base
 obtain ⟨Ry,oT,XH,V7,tC,tU,t19,SO,t21,TN⟩:=cur
 have hg:¬0<g:=OD Ry height
 have K2:=ASL (OC Ry)
 suffices answer:0<=1374*r-1374*e-828*g+1194*i-1808*v+552*D+414*c+94*x+10*NB by
  simp only[VY.value,Dy7,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have KG:0<=-1-(1374*r-1374*e-828*g+1194*i-1808*v+552*D+414*c+94*x+10*NB):=OC hn
 obtain UB|UB:=lt_or_ge ((r-e)/2) (0:ℤ)
 .linarith only[VG,t4,t5,UB]
 .obtain zz1|zz1:=lt_or_ge ((r-e)/2) (1:ℤ)
  .obtain V7|V7:=V7
   .obtain XH|XH:=XH
    .obtain TN|TN|TN:=TN
     .linarith only[KG,pos,t0,Sr,VG,Ry,V7,TN,t9,UB]
     .linarith only[height,t1,VG,XH,t2,TN,t4,t6,zz1]
     .obtain SO|SO|SO|SO:=SO
      .linarith only[KG,pos,t0,Sr,VG,Ry,V7,SO,t9,UB]
      .linarith only[height,t1,VG,XH,t2,SO,t4,t6,zz1]
      .linarith only[KG,height,t0,Sr,Yk,VG,Ry,oT,V7,SO,t4,t9,K2,UB]
      .obtain t19|t19|t19|t19:=t19
       .linarith only[VG,t19,t4,zz1]
       .linarith only[KG,height,t0,Yk,VG,Ry,oT,V7,t19,SO,TN,t4,t9,K2,UB]
       .linarith only[KG,height,Yk,VG,Ry,oT,V7,t19,SO,TN,t4,t9,K2,UB]
       .linarith only[KG,height,t0,Yk,VG,Ry,V7,t19,SO,TN,t4,t9,K2,UB]
    .obtain TN|TN|TN:=TN
     .linarith only[KG,pos,t0,Sr,VG,Ry,V7,TN,t9,UB]
     .linarith only[height,VG,XH,TN,t4,zz1]
     .obtain SO|SO|SO|SO:=SO
      .linarith only[KG,pos,t0,Sr,VG,Ry,V7,SO,t9,UB]
      .linarith only[height,SO,TN]
      .linarith only[KG,height,t0,Sr,Yk,VG,Ry,oT,V7,SO,t4,t9,K2,UB]
      .obtain t19|t19|t19|t19:=t19
       .linarith only[VG,t19,t4,zz1]
       .linarith only[KG,height,t0,Yk,VG,Ry,oT,V7,t19,SO,TN,t9,K2,UB]
       .linarith only[KG,height,Yk,VG,Ry,oT,V7,t19,SO,TN,t4,t9,K2,UB]
       .linarith only[KG,height,t0,Yk,VG,Ry,V7,t19,SO,TN,t4,t9,K2,UB]
   .linarith only[VG,V7,t4,zz1]
  .obtain V7|V7:=V7
   .obtain XH|XH:=XH
    .obtain TN|TN|TN:=TN
     .linarith only[KG,pos,t0,Sr,VG,Ry,V7,TN,t9,zz1]
     .linarith only[KG,height,pos,Sr,Yk,Ry,XH,V7,t2,TN,t4,t6,t9]
     .obtain SO|SO|SO|SO:=SO
      .linarith only[KG,pos,t0,Sr,VG,Ry,V7,SO,t9,zz1]
      .linarith only[KG,floor,height,t0,Sr,Yk,VG,Ry,t2,SO,TN,t3,t4,t7,t9,zz1]
      .linarith only[KG,height,t0,Sr,Yk,VG,Ry,oT,V7,SO,t3,t4,t9,K2,zz1]
      .linarith only[KG,height,t0,Yk,VG,Ry,oT,V7,SO,TN,t4,t9,K2,zz1]
    .obtain TN|TN|TN:=TN
     .linarith only[KG,pos,t0,Sr,VG,Ry,V7,TN,t9,zz1]
     .linarith only[KG,height,pos,t0,Sr,Yk,Ry,XH,V7,TN,t4,t9]
     .obtain SO|SO|SO|SO:=SO
      .linarith only[KG,pos,t0,Sr,VG,Ry,V7,SO,t9,zz1]
      .linarith only[KG,floor,height,t0,Sr,Yk,VG,Ry,t2,SO,TN,t3,t4,t7,t9,zz1]
      .linarith only[KG,height,t0,Sr,Yk,VG,Ry,oT,V7,SO,t3,t4,t9,K2,zz1]
      .linarith only[KG,height,t0,Yk,VG,Ry,oT,V7,SO,TN,t4,t9,K2,zz1]
   .obtain XH|XH:=XH
    .obtain TN|TN|TN:=TN
     .linarith only[KG,pos,t0,Sr,VG,Ry,t2,TN,t9,zz1]
     .linarith only[KG,height,pos,t0,Sr,Yk,Ry,XH,t2,TN,t4,t6,t9]
     .obtain SO|SO|SO|SO:=SO
      .linarith only[KG,pos,t0,Sr,VG,Ry,t2,SO,t9,zz1]
      .linarith only[KG,floor,height,t0,Sr,Yk,VG,Ry,t2,SO,TN,t3,t4,t7,t9,zz1]
      .linarith only[KG,height,t0,Sr,Yk,VG,Ry,V7,t2,SO,t4,t9,K2,zz1]
      .linarith only[KG,height,t0,Yk,VG,Ry,V7,t2,SO,TN,t4,t9,K2,zz1]
    .obtain TN|TN|TN:=TN
     .linarith only[KG,pos,t0,Sr,VG,Ry,t2,TN,t9,zz1]
     .linarith only[KG,height,pos,t0,Sr,Yk,Ry,XH,t2,TN,t4,t9]
     .obtain SO|SO|SO|SO:=SO
      .linarith only[KG,pos,t0,Sr,VG,Ry,t2,SO,t9,zz1]
      .linarith only[KG,floor,height,t0,Sr,Yk,VG,Ry,t2,SO,TN,t3,t4,t7,t9,zz1]
      .linarith only[KG,height,t0,Sr,Yk,VG,Ry,V7,t2,SO,t4,t9,K2,zz1]
      .linarith only[KG,height,t0,Yk,VG,Ry,V7,t2,SO,TN,t4,t9,K2,zz1]
private theorem N4 (base:AAj i v k r e w g a c x D h) (cur:Aix i v k r e w g a c x D h)
 (act:0<g ->i<=e) (ASL:g=0 ->20*k+10*w-30*r-60-46*i<=NB) (height:h=32) (pos:0<=NB) (floor:8*k-4*w-34-31*i<=NB):
  0<=Dy7.value i v k r e g c x D+10*NB:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,Sr,Yk,VG⟩:=base
 obtain ⟨Ry,oT,XH,V7,tC,tU,t19,SO,t21,TN,t23,t24,t25,t26,t27,t28⟩:=cur
 have hg:0<g:=OD Ry height
 have gi:=act hg
 suffices answer:0<=1374*r-1374*e-828*g+1194*i-1808*v+552*D+1796*e+414*c+94*x+10*NB by
  simp only[VY.value,Dy7,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have KG:0<=-1-(1374*r-1374*e-828*g+1194*i-1808*v+552*D+1796*e+414*c+94*x+10*NB):=OC hn
 linarith only[KG,height,pos,t0,Sr,Yk,Ry,t2,t24,t3,t9]
private theorem N5 (base:AAj i v k r e w g a c x D h) (cur:Ah6 i v k r e w g a c x D h)
 (act:0<g ->i<=e) (ASL:g=0 ->20*k+10*w-30*r-60-46*i<=NB) (height:h=32) (pos:0<=NB) (floor:8*k-4*w-34-31*i<=NB):
  0<=Dy7.value i v k r e g c x D+10*NB:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,Sr,Yk,VG⟩:=base
 obtain ⟨Ry,oT,XH,V7,tC,tU,t19,SO,t21,TN,t23,t24,t25,t26,t27,t28,t29,tM⟩:=cur
 have hg:0<g:=OD Ry height
 have gi:=act hg
 suffices answer:0<=1374*r-1374*e-828*g+1194*i-1808*v+552*D+1796*e+414*c+94*x+10*NB by
  simp only[VY.value,Dy7,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have KG:0<=-1-(1374*r-1374*e-828*g+1194*i-1808*v+552*D+1796*e+414*c+94*x+10*NB):=OC hn
 obtain XH|XH:=XH
 .obtain tC|tC|tC:=tC
  .obtain t27|t27:=t27
   .linarith only[KG,pos,t0,Sr,oT,V7,tC,t25,t27,t5]
   .linarith only[KG,pos,t0,Sr,oT,V7,tC,t2,t25,t27]
  .linarith only[height,XH,tC]
  .linarith only[KG,height,pos,t0,Sr,oT,XH,tC,t2,t25,t5]
 .obtain tM|tM|tM|tM:=tM
  .linarith only[height,XH,tM]
  .obtain t27|t27:=t27
   .linarith only[KG,pos,t0,Sr,oT,XH,t27,tM,t5,t9]
   .linarith only[KG,pos,t0,Sr,oT,XH,t2,t27,tM,t9]
  .linarith only[KG,height,pos,t0,Sr,Ry,oT,V7,t2,t24,t28,tM,t7,t8]
  .linarith only[KG,height,pos,t0,Sr,Ry,oT,t2,t25,tM,t9]
private theorem N6 (base:AAj i v k r e w g a c x D h) (cur:Ah9 i v k r e w g a c x D h)
 (act:0<g ->i<=e) (ASL:g=0 ->20*k+10*w-30*r-60-46*i<=NB) (height:h=32) (pos:0<=NB) (floor:8*k-4*w-34-31*i<=NB):
  0<=Dy7.value i v k r e g c x D+10*NB:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,Sr,Yk,VG⟩:=base
 obtain ⟨Ry,oT,XH,V7,tC,tU,t19,SO,t21,TN,t23,t24,t25,t26,t27⟩:=cur
 have hg:0<g:=OD Ry height
 have gi:=act hg
 suffices answer:0<=1374*r-1374*e-828*g+1194*i-1808*v+552*D+1796*e+414*c+94*x+10*NB by
  simp only[VY.value,Dy7,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have KG:0<=-1-(1374*r-1374*e-828*g+1194*i-1808*v+552*D+1796*e+414*c+94*x+10*NB):=OC hn
 obtain UB|UB:=lt_or_ge ((r-e)/2) (45:ℤ)
 .obtain tU|tU|tU|tU:=tU
  .linarith only[KG,floor,height,t0,t1,Sr,Yk,oT,V7,tU,t24,t25,t6,t8]
  .linarith only[KG,height,pos,t0,t1,Sr,Ry,oT,tU,t24,t25,t8,t9]
  .linarith only[KG,height,pos,Sr,Yk,VG,Ry,tU,t2,t24,t4,t7,t8,t9,UB]
  .linarith only[KG,floor,height,t0,t1,Sr,Yk,Ry,oT,V7,tU,t24,t25,t8]
 .obtain XH|XH:=XH
  .linarith only[KG,floor,height,t0,t1,Sr,Yk,oT,XH,V7,t24,t25,t6,t8]
  .linarith only[KG,height,pos,t0,Sr,Yk,VG,oT,XH,V7,t2,UB]
theorem OJr (height:h=32):Dy7.GoodG9 10 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts act NB pos floor ASL
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact N2 base cur act ASL height pos floor
 .exact N4 base cur act ASL height pos floor
 .exact N5 base cur act ASL height pos floor
 .exact N6 base cur act ASL height pos floor
end
theorem Ods {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {NB:ℚ}
 (ac:BK0 x h H y m db dp NB) (row:(H=128/\ 256<=y/\ y<=8192/\ 5*m<=400+2*y)) (C2T:100*m<=27*y):HSE x db dp NB:=by
 have heq:=row.1
 have hh:=ac.hh
 have yd:=ac.yd
 have MO:=Int.cast_le (R:=ℚ).mpr C2T
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,AG2,BfS,dn,AGO,ARd,KX⟩:=
    ac.EIv Dy7 10 (OJr (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
 simp only[VY.vZ,Dy7] at KX
 have A0N:=Int.cast_le (R:=ℚ).mpr KX
 have K3:=Int.cast_le (R:=ℚ).mpr (show d<= -32 by omega)
 push_cast at A0N K3 MO
 unfold HSE
 have hq:(h:ℚ)=32:=by exact_mod_cast (show h=32 by omega)
 unfold LV at ie ic BfS AGO yd ⊢
 linarith only[ii,iv,ik,ir,ie,ig,ic,A0N,K3,AGO,MO,yd,ARd,BfS,hq]
section
def Dy8:VY:=⟨0,1565,-1565,-943,1364,-1940,629,1922,471,100⟩
variable {i v k r e w g a c x D h NB:ℤ}
private theorem N7 (base:AAj i v k r e w g a c x D h) (cur:Ah5 i v k r e w g a c x D h)
 (act:0<g ->i<=e) (ASL:g=0 ->20*k+10*w-30*r-60-46*i<=NB) (height:h=32) (pos:0<=NB) (floor:8*k-4*w-34-31*i<=NB):
  0<=Dy8.value i v k r e g c x D+13*NB:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,Sr,Yk,VG⟩:=base
 obtain ⟨Ry,oT,XH,V7,tC,tU,t19,SO,t21,TN⟩:=cur
 have hg:¬0<g:=OD Ry height
 have K2:=ASL (OC Ry)
 suffices answer:0<=1565*r-1565*e-943*g+1364*i-1940*v+629*D+471*c+100*x+13*NB by
  simp only[VY.value,Dy8,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have KG:0<=-1-(1565*r-1565*e-943*g+1364*i-1940*v+629*D+471*c+100*x+13*NB):=OC hn
 obtain UB|UB:=lt_or_ge ((r-e)/2) (0:ℤ)
 .linarith only[VG,t4,t5,UB]
 .obtain zz1|zz1:=lt_or_ge ((r-e)/2) (1:ℤ)
  .obtain V7|V7:=V7
   .obtain XH|XH:=XH
    .obtain TN|TN|TN:=TN
     .linarith only[KG,pos,t0,Sr,VG,Ry,V7,TN,t9,UB]
     .linarith only[height,t1,VG,XH,t2,TN,t4,t6,zz1]
     .obtain SO|SO|SO|SO:=SO
      .linarith only[KG,pos,t0,Sr,VG,Ry,V7,SO,t9,UB]
      .linarith only[height,SO,TN]
      .linarith only[KG,height,t0,Sr,Yk,VG,Ry,oT,V7,SO,t4,t9,K2,UB]
      .obtain t19|t19|t19|t19:=t19
       .linarith only[VG,t19,t4,zz1]
       .linarith only[KG,height,t0,Yk,VG,Ry,oT,V7,t19,SO,TN,t9,K2,UB]
       .linarith only[KG,height,Yk,VG,Ry,oT,V7,t19,SO,TN,t4,t9,K2,UB]
       .linarith only[KG,height,t0,Yk,VG,Ry,V7,t19,SO,TN,t4,t9,K2,UB]
    .obtain TN|TN|TN:=TN
     .linarith only[KG,pos,t0,Sr,VG,Ry,V7,TN,t9,UB]
     .linarith only[height,VG,XH,TN,t4,zz1]
     .obtain SO|SO|SO|SO:=SO
      .linarith only[KG,pos,t0,Sr,VG,Ry,V7,SO,t9,UB]
      .linarith only[height,SO,TN]
      .linarith only[KG,height,t0,Sr,Yk,VG,Ry,oT,V7,SO,t4,t9,K2,UB]
      .obtain t19|t19|t19|t19:=t19
       .linarith only[VG,t19,t4,zz1]
       .linarith only[KG,height,t0,Yk,VG,Ry,oT,V7,t19,SO,TN,t4,t9,K2,UB]
       .linarith only[KG,height,Yk,VG,Ry,oT,V7,t19,SO,TN,t4,t9,K2,UB]
       .linarith only[KG,height,t0,Yk,VG,Ry,V7,t19,SO,TN,t4,t9,K2,UB]
   .linarith only[VG,V7,t4,zz1]
  .obtain XH|XH:=XH
   .obtain TN|TN|TN:=TN
    .linarith only[KG,pos,t0,Sr,VG,Ry,t2,TN,t9,zz1]
    .linarith only[KG,height,pos,t0,Sr,Yk,Ry,XH,t2,TN,t4,t6,t9]
    .obtain SO|SO|SO|SO:=SO
     .linarith only[KG,height,t0,Sr,VG,Ry,t2,SO,TN,t4,t6,t9,K2,zz1]
     .linarith only[height,SO,TN]
     .linarith only[KG,height,t0,Sr,Yk,VG,Ry,oT,t2,SO,t4,t9,K2,zz1]
     .linarith only[KG,height,t0,Yk,VG,Ry,oT,t2,SO,TN,t4,t9,K2,zz1]
   .obtain TN|TN|TN:=TN
    .linarith only[KG,pos,t0,Sr,VG,Ry,t2,TN,t9,zz1]
    .linarith only[KG,height,t0,Sr,Yk,Ry,XH,t2,TN,t4,t7,t9,K2]
    .obtain SO|SO|SO|SO:=SO
     .linarith only[KG,height,t0,Sr,VG,Ry,t2,SO,TN,t4,t7,t9,K2,zz1]
     .linarith only[KG,height,t0,Sr,Yk,Ry,XH,t2,SO,t4,t7,t9,K2]
     .linarith only[KG,height,t0,Sr,Yk,VG,Ry,oT,t2,SO,t4,t9,K2,zz1]
     .linarith only[KG,height,t0,Yk,VG,Ry,oT,t2,SO,TN,t4,t9,K2,zz1]
private theorem N8 (base:AAj i v k r e w g a c x D h) (cur:Aix i v k r e w g a c x D h)
 (act:0<g ->i<=e) (ASL:g=0 ->20*k+10*w-30*r-60-46*i<=NB) (height:h=32) (pos:0<=NB) (floor:8*k-4*w-34-31*i<=NB):
  0<=Dy8.value i v k r e g c x D+13*NB:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,Sr,Yk,VG⟩:=base
 obtain ⟨Ry,oT,XH,V7,tC,tU,t19,SO,t21,TN,t23,t24,t25,t26,t27,t28⟩:=cur
 have hg:0<g:=OD Ry height
 have gi:=act hg
 suffices answer:0<=1565*r-1565*e-943*g+1364*i-1940*v+629*D+1922*e+471*c+100*x+13*NB by
  simp only[VY.value,Dy8,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have KG:0<=-1-(1565*r-1565*e-943*g+1364*i-1940*v+629*D+1922*e+471*c+100*x+13*NB):=OC hn
 linarith only[KG,height,pos,t0,Sr,Yk,Ry,t2,t24,t3,t9]
private theorem N9 (base:AAj i v k r e w g a c x D h) (cur:Ah6 i v k r e w g a c x D h)
 (act:0<g ->i<=e) (ASL:g=0 ->20*k+10*w-30*r-60-46*i<=NB) (height:h=32) (pos:0<=NB) (floor:8*k-4*w-34-31*i<=NB):
  0<=Dy8.value i v k r e g c x D+13*NB:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,Sr,Yk,VG⟩:=base
 obtain ⟨Ry,oT,XH,V7,tC,tU,t19,SO,t21,TN,t23,t24,t25,t26,t27,t28,t29,tM⟩:=cur
 have hg:0<g:=OD Ry height
 have gi:=act hg
 suffices answer:0<=1565*r-1565*e-943*g+1364*i-1940*v+629*D+1922*e+471*c+100*x+13*NB by
  simp only[VY.value,Dy8,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have KG:0<=-1-(1565*r-1565*e-943*g+1364*i-1940*v+629*D+1922*e+471*c+100*x+13*NB):=OC hn
 obtain XH|XH:=XH
 .obtain t26|t26:=t26
  .obtain tC|tC|tC:=tC
   .obtain t27|t27:=t27
    .linarith only[KG,pos,t0,Sr,oT,V7,tC,t26,t27,t5]
    .linarith only[KG,pos,t0,Sr,oT,V7,tC,t2,t26,t27]
   .linarith only[height,XH,tC]
   .linarith only[KG,height,pos,t0,Sr,oT,XH,tC,t2,t26,t5]
  .linarith only[KG,height,pos,t0,Sr,oT,XH,V7,t2,t25,t26]
 .obtain tM|tM|tM|tM:=tM
  .linarith only[height,XH,tM]
  .obtain t27|t27:=t27
   .linarith only[KG,gi,height,pos,t0,Sr,XH,t27,tM,t5,t9]
   .linarith only[KG,gi,height,pos,t0,Sr,XH,t2,t27,tM,t9]
  .linarith only[KG,height,pos,t0,Sr,Ry,oT,t2,t24,t28,tM,t7,t8,t9]
  .linarith only[KG,height,pos,t0,Sr,Ry,oT,t2,t25,tM,t9]
private theorem NL (base:AAj i v k r e w g a c x D h) (cur:Ah9 i v k r e w g a c x D h)
 (act:0<g ->i<=e) (ASL:g=0 ->20*k+10*w-30*r-60-46*i<=NB) (height:h=32) (pos:0<=NB) (floor:8*k-4*w-34-31*i<=NB):
  0<=Dy8.value i v k r e g c x D+13*NB:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,Sr,Yk,VG⟩:=base
 obtain ⟨Ry,oT,XH,V7,tC,tU,t19,SO,t21,TN,t23,t24,t25,t26,t27⟩:=cur
 have hg:0<g:=OD Ry height
 have gi:=act hg
 suffices answer:0<=1565*r-1565*e-943*g+1364*i-1940*v+629*D+1922*e+471*c+100*x+13*NB by
  simp only[VY.value,Dy8,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have KG:0<=-1-(1565*r-1565*e-943*g+1364*i-1940*v+629*D+1922*e+471*c+100*x+13*NB):=OC hn
 obtain UB|UB:=lt_or_ge ((r-e)/2) (45:ℤ)
 .obtain tU|tU|tU|tU:=tU
  .linarith only[KG,floor,height,t0,t1,Sr,Yk,VG,Ry,V7,tU,t2,t24,t25,t3,t4,t7,t8,UB]
  .linarith only[KG,height,pos,t0,t1,Sr,Ry,V7,tU,t24,t25,t3,t8]
  .linarith only[KG,height,pos,Sr,Yk,VG,Ry,tU,t2,t24,t4,t7,t8,t9,UB]
  .linarith only[KG,floor,height,t0,t1,Sr,Yk,Ry,V7,tU,t24,t25,t3,t8]
 .obtain XH|XH:=XH
  .linarith only[KG,floor,height,pos,t0,t1,Sr,Yk,Ry,oT,XH,V7,t2,t24,t25,t3,t7,t8]
  .linarith only[KG,height,pos,t0,Sr,Yk,VG,oT,XH,V7,t2,UB]
theorem OJs (height:h=32):Dy8.GoodG9 13 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts act NB pos floor ASL
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact N7 base cur act ASL height pos floor
 .exact N8 base cur act ASL height pos floor
 .exact N9 base cur act ASL height pos floor
 .exact NL base cur act ASL height pos floor
end
theorem Odt {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {NB:ℚ}
 (ac:BK0 x h H y m db dp NB) (row:(H=128/\ 256<=y/\ y<=8192/\ 5*m<=400+2*y)) (C2T:2*m<=y-1370):HSF x db dp NB:=by
 have heq:=row.1
 have hh:=ac.hh
 have yd:=ac.yd
 have MO:=Int.cast_le (R:=ℚ).mpr C2T
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,AG2,BfS,dn,AGO,ARd,KX⟩:=
    ac.EIv Dy8 13 (OJs (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
 simp only[VY.vZ,Dy8] at KX
 have A0N:=Int.cast_le (R:=ℚ).mpr KX
 have K3:=Int.cast_le (R:=ℚ).mpr (show d<= -32 by omega)
 push_cast at A0N K3 MO
 unfold HSF
 have hq:(h:ℚ)=32:=by exact_mod_cast (show h=32 by omega)
 unfold LV at ie ic BfS AGO yd ⊢
 linarith only[ii,iv,ik,ir,ie,ig,ic,A0N,K3,AGO,MO,yd,ARd,BfS,hq]
section
def Dy9:VY:=⟨1,6510,-6511,-3924,5652,-7962,2616,7962,1962,383⟩
variable {i v k r e w g a c x D h NB:ℤ}
private theorem Nn (base:AAj i v k r e w g a c x D h) (cur:Ah5 i v k r e w g a c x D h)
 (act:0<g ->i<=e) (ASL:g=0 ->20*k+10*w-30*r-60-46*i<=NB) (height:h=32) (pos:0<=NB) (floor:8*k-4*w-34-31*i<=NB):
  0<=Dy9.value i v k r e g c x D+61*NB:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,Sr,Yk,VG⟩:=base
 obtain ⟨Ry,oT,XH,V7,tC,tU,t19,SO,t21,TN⟩:=cur
 have hg:¬0<g:=OD Ry height
 have K2:=ASL (OC Ry)
 suffices answer:0<=1*k+6510*r-6511*e-3924*g+5652*i-7962*v+2616*D+1962*c+383*x+61*NB by
  simp only[VY.value,Dy9,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have KG:0<=-1-(1*k+6510*r-6511*e-3924*g+5652*i-7962*v+2616*D+1962*c+383*x+61*NB):=OC hn
 obtain UB|UB:=lt_or_ge ((r-e)/2) (0:ℤ)
 .linarith only[VG,t4,t5,UB]
 .obtain zz1|zz1:=lt_or_ge ((r-e)/2) (1:ℤ)
  .obtain V7|V7:=V7
   .obtain XH|XH:=XH
    .obtain t21|t21|t21:=t21
     .linarith only[height,t1,VG,XH,t2,t21,t4,t6,zz1]
     .obtain SO|SO|SO|SO:=SO
      .linarith only[KG,height,t0,Sr,VG,Ry,oT,V7,SO,t21,t4,t9,K2,UB]
      .linarith only[height,t1,VG,XH,t2,SO,t4,t6,zz1]
      .linarith only[KG,height,t0,Sr,Yk,VG,Ry,oT,V7,SO,t4,t9,K2,UB]
      .obtain t19|t19|t19|t19:=t19
       .linarith only[VG,t19,t4,zz1]
       .linarith only[KG,height,t0,Yk,VG,Ry,oT,V7,t19,SO,t21,t9,K2,UB]
       .linarith only[KG,height,Yk,VG,Ry,oT,V7,t19,SO,t21,t4,t9,K2,UB]
       .linarith only[KG,height,t0,Yk,VG,Ry,V7,t19,SO,t21,t4,t9,K2,UB]
     .obtain TN|TN|TN:=TN
      .linarith only[KG,pos,t0,Sr,VG,Ry,V7,t21,TN,t4,t7,t9,UB]
      .linarith only[height,t1,VG,XH,t2,TN,t4,t6,zz1]
      .linarith only[height,t21,TN]
    .obtain t21|t21|t21:=t21
     .linarith only[height,VG,XH,t21,t4,zz1]
     .obtain SO|SO|SO|SO:=SO
      .linarith only[KG,height,pos,t0,t1,Sr,VG,Ry,V7,t2,SO,t21,t4,t7,t9,K2,UB,zz1]
      .linarith only[height,SO,t21]
      .linarith only[KG,height,t0,Sr,Yk,VG,Ry,oT,V7,SO,t4,t9,K2,UB]
      .obtain t19|t19|t19|t19:=t19
       .linarith only[VG,t19,t4,zz1]
       .linarith only[KG,height,t0,Yk,VG,Ry,oT,V7,t19,SO,t21,t9,K2,UB]
       .linarith only[KG,height,Yk,VG,Ry,oT,V7,t19,SO,t21,t4,t9,K2,UB]
       .linarith only[KG,height,t0,Yk,VG,Ry,V7,t19,SO,t21,t4,t9,K2,UB]
     .obtain TN|TN|TN:=TN
      .linarith only[KG,pos,t0,Sr,VG,Ry,V7,t21,TN,t4,t7,t9,UB]
      .linarith only[height,t21,TN]
      .linarith only[height,t21,TN]
   .linarith only[VG,V7,t4,zz1]
  .obtain XH|XH:=XH
   .obtain TN|TN|TN:=TN
    .linarith only[KG,pos,t0,Sr,VG,Ry,XH,t2,TN,t4,t7,t9,zz1]
    .linarith only[KG,height,pos,t1,Sr,Yk,Ry,XH,t2,TN,t4,t7,t9]
    .obtain SO|SO|SO|SO:=SO
     .linarith only[KG,height,t0,Sr,VG,Ry,t2,SO,TN,t4,t6,t9,K2,zz1]
     .linarith only[height,SO,TN]
     .linarith only[KG,height,t0,Sr,Yk,VG,Ry,oT,t2,SO,t4,t9,K2,zz1]
     .linarith only[KG,height,t0,Yk,VG,Ry,oT,t2,SO,TN,t4,t9,K2,zz1]
   .obtain TN|TN|TN:=TN
    .linarith only[KG,pos,t0,Sr,VG,Ry,t2,TN,t4,t6,t9,zz1]
    .linarith only[KG,height,pos,t0,Sr,Yk,Ry,XH,t2,TN,t4,t7,t9]
    .obtain SO|SO|SO|SO:=SO
     .linarith only[KG,height,t0,Sr,VG,Ry,t2,SO,TN,t4,t7,t9,K2,zz1]
     .linarith only[KG,height,pos,t0,Sr,Yk,Ry,XH,t2,SO,t4,t7,t9]
     .linarith only[KG,height,t0,Sr,Yk,VG,Ry,oT,t2,SO,t4,t9,K2,zz1]
     .linarith only[KG,height,t0,Yk,VG,Ry,oT,t2,SO,TN,t4,t9,K2,zz1]
private theorem Nr (base:AAj i v k r e w g a c x D h) (cur:Aix i v k r e w g a c x D h)
 (act:0<g ->i<=e) (ASL:g=0 ->20*k+10*w-30*r-60-46*i<=NB) (height:h=32) (pos:0<=NB) (floor:8*k-4*w-34-31*i<=NB):
  0<=Dy9.value i v k r e g c x D+61*NB:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,Sr,Yk,VG⟩:=base
 obtain ⟨Ry,oT,XH,V7,tC,tU,t19,SO,t21,TN,t23,t24,t25,t26,t27,t28⟩:=cur
 have hg:0<g:=OD Ry height
 have gi:=act hg
 suffices answer:0<=1*k+6510*r-6511*e-3924*g+5652*i-7962*v+2616*D+7962*e+1962*c+383*x+61*NB by
  simp only[VY.value,Dy9,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have KG:0<=-1-(1*k+6510*r-6511*e-3924*g+5652*i-7962*v+2616*D+7962*e+1962*c+383*x+61*NB):=OC hn
 linarith only[KG,height,pos,t0,Sr,Yk,Ry,t2,t24,t3,t6,t9]
private theorem Nt (base:AAj i v k r e w g a c x D h) (cur:Ah6 i v k r e w g a c x D h)
 (act:0<g ->i<=e) (ASL:g=0 ->20*k+10*w-30*r-60-46*i<=NB) (height:h=32) (pos:0<=NB) (floor:8*k-4*w-34-31*i<=NB):
  0<=Dy9.value i v k r e g c x D+61*NB:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,Sr,Yk,VG⟩:=base
 obtain ⟨Ry,oT,XH,V7,tC,tU,t19,SO,t21,TN,t23,t24,t25,t26,t27,t28,t29,tM⟩:=cur
 have hg:0<g:=OD Ry height
 have gi:=act hg
 suffices answer:0<=1*k+6510*r-6511*e-3924*g+5652*i-7962*v+2616*D+7962*e+1962*c+383*x+61*NB by
  simp only[VY.value,Dy9,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have KG:0<=-1-(1*k+6510*r-6511*e-3924*g+5652*i-7962*v+2616*D+7962*e+1962*c+383*x+61*NB):=OC hn
 obtain t26|t26:=t26
 .obtain t27|t27:=t27
  .obtain tC|tC|tC:=tC
   .linarith only[KG,gi,pos,t0,Sr,V7,tC,t24,t25,t27,t5,t7]
   .obtain tM|tM|tM|tM:=tM
    .linarith only[height,tC,tM]
    .linarith only[KG,pos,t0,Sr,oT,tC,t27,tM,t5,t6,t9]
    .linarith only[KG,gi,height,pos,t0,Sr,Ry,V7,t24,t27,t28,tM,t7,t8]
    .linarith only[KG,height,pos,t0,Sr,Ry,oT,t2,t24,t25,tM,t7,t9]
   .linarith only[KG,height,pos,t0,Sr,Ry,oT,tC,t25,t27,t5,t6]
  .obtain tC|tC|tC:=tC
   .linarith only[KG,pos,t0,Sr,oT,V7,tC,t2,t24,t26,t27,t7]
   .obtain tM|tM|tM|tM:=tM
    .linarith only[height,tC,tM]
    .linarith only[KG,pos,t0,Sr,oT,tC,t2,t24,t27,tM,t7,t9]
    .linarith only[KG,height,pos,t0,Sr,Ry,oT,t2,t24,t26,tM,t7,t8,t9]
    .linarith only[KG,height,pos,t0,Sr,Ry,oT,t2,t24,t25,tM,t7,t9]
   .linarith only[KG,height,pos,t0,Sr,Ry,oT,tC,t2,t24,t26,t27,t7]
 .obtain tM|tM|tM|tM:=tM
  .linarith only[KG,height,pos,t0,Sr,oT,V7,t2,t24,t25,t26,tM,t7]
  .linarith only[KG,height,pos,t0,Sr,oT,V7,t2,t24,t25,t26,tM,t7]
  .linarith only[KG,height,pos,t0,Sr,oT,t2,t24,t25,t26,tM,t7,t8,t9]
  .linarith only[KG,height,pos,t0,Sr,Ry,oT,t2,t24,t25,tM,t7,t9]
private theorem Nz (base:AAj i v k r e w g a c x D h) (cur:Ah9 i v k r e w g a c x D h)
 (act:0<g ->i<=e) (ASL:g=0 ->20*k+10*w-30*r-60-46*i<=NB) (height:h=32) (pos:0<=NB) (floor:8*k-4*w-34-31*i<=NB):
  0<=Dy9.value i v k r e g c x D+61*NB:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,Sr,Yk,VG⟩:=base
 obtain ⟨Ry,oT,XH,V7,tC,tU,t19,SO,t21,TN,t23,t24,t25,t26,t27⟩:=cur
 have hg:0<g:=OD Ry height
 have gi:=act hg
 suffices answer:0<=1*k+6510*r-6511*e-3924*g+5652*i-7962*v+2616*D+7962*e+1962*c+383*x+61*NB by
  simp only[VY.value,Dy9,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have KG:0<=-1-(1*k+6510*r-6511*e-3924*g+5652*i-7962*v+2616*D+7962*e+1962*c+383*x+61*NB):=OC hn
 obtain UB|UB:=lt_or_ge ((r-e)/2) (45:ℤ)
 .obtain tU|tU|tU|tU:=tU
  .linarith only[KG,height,pos,t0,t1,Sr,Yk,tU,t24,t25,t3,t7,t8,t9]
  .linarith only[KG,height,pos,t0,t1,Sr,Ry,tU,t24,t25,t3,t7,t8,t9]
  .linarith only[KG,height,pos,Sr,Yk,VG,Ry,tU,t2,t24,t4,t7,t8,t9,UB]
  .linarith only[KG,floor,height,t0,t1,Sr,Yk,V7,tU,t24,t25,t3,t8,t9]
 .obtain XH|XH:=XH
  .linarith only[KG,height,pos,t0,t1,Sr,Yk,XH,t24,t25,t3,t7,t8,t9]
  .obtain t23|t23|t23|t23:=t23
   .linarith only[KG,height,pos,t0,t1,Sr,Yk,t23,t24,t25,t3,t7,t8,t9]
   .linarith only[KG,height,pos,t0,t1,Sr,Ry,t23,t24,t25,t3,t7,t8,t9]
   .linarith only[KG,height,pos,t0,Sr,Yk,Ry,oT,V7,t2,t23,t24,t7,t8]
   .linarith only[KG,height,pos,t0,t1,Sr,Yk,VG,oT,XH,V7,t23,t7,UB]
theorem OJt (height:h=32):Dy9.GoodG9 61 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts act NB pos floor ASL
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact Nn base cur act ASL height pos floor
 .exact Nr base cur act ASL height pos floor
 .exact Nt base cur act ASL height pos floor
 .exact Nz base cur act ASL height pos floor
end
theorem Odu {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {NB:ℚ}
 (ac:BK0 x h H y m db dp NB) (row:(H=128/\ 256<=y/\ y<=8192/\ 5*m<=400+2*y)) (C2T:32*m<=11*y-1024):HSG x db dp NB:=by
 have heq:=row.1
 have hh:=ac.hh
 have yd:=ac.yd
 have MO:=Int.cast_le (R:=ℚ).mpr C2T
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,AG2,BfS,dn,AGO,ARd,KX⟩:=
    ac.EIv Dy9 61 (OJt (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
 simp only[VY.vZ,Dy9] at KX
 have A0N:=Int.cast_le (R:=ℚ).mpr KX
 have K3:=Int.cast_le (R:=ℚ).mpr (show d<= -32 by omega)
 push_cast at A0N K3 MO
 unfold HSG
 have hq:(h:ℚ)=32:=by exact_mod_cast (show h=32 by omega)
 unfold LV at ie ic BfS AGO yd ⊢
 linarith only[ii,iv,ik,ir,ie,ig,ic,A0N,K3,AGO,MO,yd,ARd,BfS,hq]
section
def DzA:VY:=⟨0,1568,-1568,-945,1383,-1911,630,1911,473,30⟩
variable {i v k r e w g a c x D h NB:ℤ}
private theorem O0 (base:AAj i v k r e w g a c x D h) (cur:Ah5 i v k r e w g a c x D h)
 {δ:ℤ} (A03:δ=0 \/(δ=1/\ v=0/\ 3<=a/\ 2-i<=r/\ 2+e-2*i<=r)) (act:0<g ->i<=e) (ASL:g=0 ->20*k+10*w-30*r-60-46*i<=NB) (height:h=32) (pos:0<=NB) (floor:8*k-4*w-34-31*i<=NB):
  658*δ<=DzA.value i v k r e g c x D+31*NB:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,Sr,Yk,VG⟩:=base
 obtain ⟨Ry,oT,XH,V7,tC,tU,t19,SO,t21,TN⟩:=cur
 have hg:¬0<g:=OD Ry height
 have K2:=ASL (OC Ry)
 suffices answer:658*δ<=1568*r-1568*e-945*g+1383*i-1911*v+630*D+473*c+30*x+31*NB by
  simp only[VY.value,DzA,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have KG:0<=658*δ-1-(1568*r-1568*e-945*g+1383*i-1911*v+630*D+473*c+30*x+31*NB):=OC hn
 rcases A03 with rfl|⟨rfl,pv,pa,pr9,ps9⟩
 .obtain UB|UB:=lt_or_ge ((r-e)/2) (0:ℤ)
  .linarith only[VG,t4,t5,UB]
  .obtain zz1|zz1:=lt_or_ge ((r-e)/2) (1:ℤ)
   .obtain V7|V7:=V7
    .obtain XH|XH:=XH
     .obtain TN|TN|TN:=TN
      .linarith only[KG,pos,t0,Sr,VG,Ry,V7,TN,t9,UB]
      .linarith only[height,t1,VG,XH,t2,TN,t4,t6,zz1]
      .obtain SO|SO|SO|SO:=SO
       .linarith only[KG,pos,t0,Sr,VG,Ry,V7,SO,t9,UB]
       .linarith only[height,SO,TN]
       .linarith only[KG,height,Sr,Yk,VG,Ry,oT,V7,t2,SO,t4,t9,K2,UB]
       .linarith only[KG,height,Yk,VG,Ry,oT,V7,t2,SO,TN,t4,t9,K2,UB]
     .obtain TN|TN|TN:=TN
      .linarith only[KG,pos,t0,Sr,VG,Ry,V7,TN,t9,UB]
      .linarith only[height,VG,XH,TN,t4,zz1]
      .obtain SO|SO|SO|SO:=SO
       .linarith only[KG,pos,t0,Sr,VG,Ry,V7,SO,t9,UB]
       .linarith only[height,SO,TN]
       .linarith only[KG,height,Sr,Yk,VG,Ry,oT,V7,t2,SO,t4,t9,K2,UB]
       .linarith only[KG,height,Yk,VG,Ry,oT,V7,t2,SO,TN,t4,t9,K2,UB]
    .linarith only[VG,V7,t4,zz1]
   .obtain XH|XH:=XH
    .obtain TN|TN|TN:=TN
     .linarith only[KG,pos,t0,Sr,VG,Ry,t2,TN,t9,zz1]
     .linarith only[KG,height,pos,t0,Sr,Yk,Ry,XH,t2,TN,t4,t6,t9]
     .obtain SO|SO|SO|SO:=SO
      .linarith only[KG,pos,t0,Sr,VG,Ry,t2,SO,t9,zz1]
      .linarith only[KG,height,pos,t0,Sr,Yk,Ry,XH,t2,SO,t4,t6,t9]
      .linarith only[KG,height,t0,Sr,Yk,VG,Ry,oT,t2,SO,t4,t9,K2,zz1]
      .linarith only[KG,height,t0,Yk,VG,Ry,oT,t2,SO,TN,t4,t9,K2,zz1]
    .obtain TN|TN|TN:=TN
     .linarith only[KG,pos,t0,Sr,VG,Ry,t2,TN,t9,zz1]
     .linarith only[KG,height,pos,t0,Sr,Yk,Ry,XH,t2,TN,t4,t9]
     .obtain SO|SO|SO|SO:=SO
      .linarith only[KG,pos,t0,Sr,VG,Ry,t2,SO,t9,zz1]
      .linarith only[height,SO,TN]
      .linarith only[KG,floor,height,t0,Sr,Yk,VG,Ry,oT,t2,SO,t4,t9,zz1]
      .linarith only[KG,height,t0,Yk,VG,Ry,oT,t2,SO,TN,t4,t9,K2,zz1]
 .obtain XH|XH:=XH
  .obtain TN|TN|TN:=TN
   .linarith only[KG,pos,pr9,pv,Sr,Ry,t2,TN,t4,t9]
   .linarith only[KG,height,pos,pv,Sr,Yk,Ry,XH,t2,TN,t4,t6,t9]
   .obtain SO|SO|SO|SO:=SO
    .linarith only[KG,pos,pr9,pv,Sr,Ry,t2,SO,t4,t9]
    .linarith only[KG,height,pos,pv,t0,t1,Sr,Yk,Ry,XH,t2,SO,TN,t4,t6,t9]
    .linarith only[KG,floor,height,pr9,pv,Sr,Yk,Ry,oT,t2,SO,t4,t9]
    .linarith only[KG,height,pr9,pv,Yk,Ry,oT,t2,SO,TN,t4,t9,K2]
  .obtain TN|TN|TN:=TN
   .linarith only[KG,pos,pr9,pv,Sr,Ry,t2,TN,t4,t9]
   .linarith only[KG,height,pos,pv,t0,Sr,Yk,Ry,XH,TN,t4,t9]
   .obtain SO|SO|SO|SO:=SO
    .linarith only[KG,pos,pr9,pv,Sr,Ry,t2,SO,t4,t9]
    .linarith only[KG,height,pos,pv,t0,Sr,Yk,Ry,XH,SO,t4,t9]
    .linarith only[KG,floor,height,pr9,pv,Sr,Yk,Ry,oT,t2,SO,t4,t9]
    .linarith only[KG,height,pr9,pv,Yk,Ry,oT,t2,SO,TN,t4,t9,K2]
private theorem O2 (base:AAj i v k r e w g a c x D h) (cur:Aix i v k r e w g a c x D h)
 {δ:ℤ} (A03:δ=0 \/(δ=1/\ v=0/\ 3<=a/\ 2-i<=r/\ 2+e-2*i<=r)) (act:0<g ->i<=e) (ASL:g=0 ->20*k+10*w-30*r-60-46*i<=NB) (height:h=32) (pos:0<=NB) (floor:8*k-4*w-34-31*i<=NB):
  658*δ<=DzA.value i v k r e g c x D+31*NB:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,Sr,Yk,VG⟩:=base
 obtain ⟨Ry,oT,XH,V7,tC,tU,t19,SO,t21,TN,t23,t24,t25,t26,t27,t28⟩:=cur
 have hg:0<g:=OD Ry height
 have gi:=act hg
 suffices answer:658*δ<=1568*r-1568*e-945*g+1383*i-1911*v+630*D+1911*e+473*c+30*x+31*NB by
  simp only[VY.value,DzA,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have KG:0<=658*δ-1-(1568*r-1568*e-945*g+1383*i-1911*v+630*D+1911*e+473*c+30*x+31*NB):=OC hn
 rcases A03 with rfl|⟨rfl,pv,pa,pr9,ps9⟩
 .linarith only[KG,height,pos,t0,Sr,Yk,Ry,t2,t24,t3,t9]
 .linarith only[KG,height,pos,pv,t0,Sr,Yk,Ry,t24,t3,t9]
private theorem On (base:AAj i v k r e w g a c x D h) (cur:Ah6 i v k r e w g a c x D h)
 {δ:ℤ} (A03:δ=0 \/(δ=1/\ v=0/\ 3<=a/\ 2-i<=r/\ 2+e-2*i<=r)) (act:0<g ->i<=e) (ASL:g=0 ->20*k+10*w-30*r-60-46*i<=NB) (height:h=32) (pos:0<=NB) (floor:8*k-4*w-34-31*i<=NB):
  658*δ<=DzA.value i v k r e g c x D+31*NB:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,Sr,Yk,VG⟩:=base
 obtain ⟨Ry,oT,XH,V7,tC,tU,t19,SO,t21,TN,t23,t24,t25,t26,t27,t28,t29,tM⟩:=cur
 have hg:0<g:=OD Ry height
 have gi:=act hg
 suffices answer:658*δ<=1568*r-1568*e-945*g+1383*i-1911*v+630*D+1911*e+473*c+30*x+31*NB by
  simp only[VY.value,DzA,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have KG:0<=658*δ-1-(1568*r-1568*e-945*g+1383*i-1911*v+630*D+1911*e+473*c+30*x+31*NB):=OC hn
 rcases A03 with rfl|⟨rfl,pv,pa,pr9,ps9⟩
 .obtain t26|t26:=t26
  .obtain XH|XH:=XH
   .obtain tC|tC|tC:=tC
    .obtain t27|t27:=t27
     .linarith only[KG,height,pos,t0,Sr,oT,V7,tC,t26,t27,t5]
     .linarith only[KG,height,pos,t0,Sr,oT,V7,tC,t2,t26,t27]
    .linarith only[height,XH,tC]
    .linarith only[KG,height,pos,t0,Sr,oT,XH,tC,t2,t26,t5]
   .obtain tM|tM|tM|tM:=tM
    .linarith only[height,XH,tM]
    .obtain t27|t27:=t27
     .linarith only[KG,pos,t0,Sr,oT,XH,t27,tM,t5,t9]
     .linarith only[KG,pos,t0,Sr,oT,XH,t2,t27,tM,t9]
    .linarith only[KG,height,pos,t0,Sr,Ry,oT,t2,t24,t26,tM,t7,t8,t9]
    .linarith only[KG,height,pos,t0,Sr,Ry,oT,t2,t25,tM,t9]
  .obtain tM|tM|tM|tM:=tM
   .linarith only[KG,height,pos,t0,Sr,oT,V7,t2,t25,t26,tM]
   .linarith only[KG,height,pos,t0,Sr,oT,V7,t2,t25,t26,tM]
   .linarith only[KG,height,pos,t0,Sr,oT,t2,t24,t25,t26,tM,t7,t8,t9]
   .linarith only[KG,height,pos,t0,Sr,Ry,oT,t2,t25,tM,t9]
 .obtain tC|tC|tC:=tC
  .linarith only[KG,gi,height,pos,pr9,pv,t0,Sr,V7,tC,t25]
  .obtain tM|tM|tM|tM:=tM
   .linarith only[height,tC,tM]
   .linarith only[KG,gi,pos,pr9,pv,t0,Sr,tC,tM,t9]
   .linarith only[KG,gi,height,pa,pos,pv,t0,Sr,Ry,t24,t25,tM,t7,t9]
   .linarith only[KG,height,pos,pv,Sr,Ry,t2,t25,t3,tM,t9]
  .linarith only[KG,gi,height,pos,pr9,pv,t0,Sr,Ry,tC,t25]
private theorem P5 (base:AAj i v k r e w g a c x D h) (cur:Ah9 i v k r e w g a c x D h)
 {δ:ℤ} (A03:δ=0 \/(δ=1/\ v=0/\ 3<=a/\ 2-i<=r/\ 2+e-2*i<=r)) (act:0<g ->i<=e) (ASL:g=0 ->20*k+10*w-30*r-60-46*i<=NB) (height:h=32) (pos:0<=NB) (floor:8*k-4*w-34-31*i<=NB):
  658*δ<=DzA.value i v k r e g c x D+31*NB:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,Sr,Yk,VG⟩:=base
 obtain ⟨Ry,oT,XH,V7,tC,tU,t19,SO,t21,TN,t23,t24,t25,t26,t27⟩:=cur
 have hg:0<g:=OD Ry height
 have gi:=act hg
 suffices answer:658*δ<=1568*r-1568*e-945*g+1383*i-1911*v+630*D+1911*e+473*c+30*x+31*NB by
  simp only[VY.value,DzA,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have KG:0<=658*δ-1-(1568*r-1568*e-945*g+1383*i-1911*v+630*D+1911*e+473*c+30*x+31*NB):=OC hn
 rcases A03 with rfl|⟨rfl,pv,pa,pr9,ps9⟩
 .obtain UB|UB:=lt_or_ge ((r-e)/2) (45:ℤ)
  .obtain tU|tU|tU|tU:=tU
   .linarith only[KG,floor,height,t1,Sr,Yk,VG,V7,tU,t2,t24,t25,t3,t4,t7,t8,t9,UB]
   .linarith only[KG,height,pos,t0,Sr,Ry,tU,t24,t25,t3,t5,t8,t9]
   .linarith only[KG,height,pos,Sr,Yk,VG,Ry,tU,t2,t24,t4,t7,t8,t9,UB]
   .linarith only[KG,floor,height,t1,Sr,Yk,V7,tU,t2,t24,t25,t3,t8,t9]
  .obtain XH|XH:=XH
   .linarith only[KG,floor,height,pos,t0,t1,Sr,Yk,oT,XH,V7,t2,t24,t25,t3,t7,t8,t9]
   .linarith only[KG,height,pos,t0,Sr,Yk,VG,oT,XH,V7,UB]
 .obtain tU|tU|tU|tU:=tU
  .linarith only[KG,floor,height,pa,pos,pv,t0,Sr,Yk,V7,tU,t2,t24,t26,t3,t7,t9]
  .linarith only[KG,pa,pos,pv,t0,Sr,tU,t24,t25,t3,t5,t9]
  .linarith only[KG,height,pa,pos,pv,t0,Sr,Yk,Ry,tU,t24,t3,t7,t9]
  .linarith only[KG,floor,height,pa,pv,Sr,Yk,V7,tU,t2,t24,t26,t3,t9]
theorem OJu (height:h=32):DzA.GoodP9 31 658 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts act δ A03 NB pos floor ASL
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact O0 base cur A03 act ASL height pos floor
 .exact O2 base cur A03 act ASL height pos floor
 .exact On base cur A03 act ASL height pos floor
 .exact P5 base cur A03 act ASL height pos floor
end
theorem OUN {x:ℕ->ℚ} {h H y m:ℤ} {db dp τ:ℕ} {NB:ℚ}
 (ac:BK0 x h H y m db dp NB) (po:CLk x h H y m db dp NB τ) (heq:H=128) (C2T:512*m<=28735+176*y):HSJ x db dp NB τ:=by
 have hh:=ac.hh
 have yd:=ac.yd
 have MO:=Int.cast_le (R:=ℚ).mpr C2T
 push_cast at MO
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,AG2,BfS,dn,AGO,ARd,KX⟩:=
    po.HUW DzA 31 658 (OJu (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
 simp only[VY.vZ,DzA] at KX
 have A0N:=Int.cast_le (R:=ℚ).mpr KX
 have K3:=Int.cast_le (R:=ℚ).mpr (show d<= -32 by omega)
 push_cast at A0N K3
 unfold HSJ
 have hq:(h:ℚ)=32:=by exact_mod_cast (show h=32 by omega)
 unfold LV at ie ic BfS AGO yd ⊢
 linarith only[ii,iv,ik,ir,ie,ig,ic,A0N,K3,AGO,MO,yd,ARd,BfS,hq]
section
def DzC:VY:=⟨0,1638,-1638,-987,1435,-2000,658,1972,494,33⟩
variable {i v k r e w g a c x D h NB:ℤ}
private theorem PL (base:AAj i v k r e w g a c x D h) (cur:Ah5 i v k r e w g a c x D h)
 {δ:ℤ} (A03:δ=0 \/(δ=1/\ v=0/\ 3<=a/\ 2-i<=r/\ 2+e-2*i<=r)) (act:0<g ->i<=e) (ASL:g=0 ->20*k+10*w-30*r-60-46*i<=NB) (height:h=32) (pos:0<=NB) (floor:8*k-4*w-34-31*i<=NB):
  639*δ<=DzC.value i v k r e g c x D+32*NB:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,Sr,Yk,VG⟩:=base
 obtain ⟨Ry,oT,XH,V7,tC,tU,t19,SO,t21,TN⟩:=cur
 have hg:¬0<g:=OD Ry height
 have K2:=ASL (OC Ry)
 suffices answer:639*δ<=1638*r-1638*e-987*g+1435*i-2000*v+658*D+494*c+33*x+32*NB by
  simp only[VY.value,DzC,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have KG:0<=639*δ-1-(1638*r-1638*e-987*g+1435*i-2000*v+658*D+494*c+33*x+32*NB):=OC hn
 rcases A03 with rfl|⟨rfl,pv,pa,pr9,ps9⟩
 .obtain UB|UB:=lt_or_ge ((r-e)/2) (0:ℤ)
  .linarith only[VG,t4,t5,UB]
  .obtain zz1|zz1:=lt_or_ge ((r-e)/2) (1:ℤ)
   .obtain V7|V7:=V7
    .obtain XH|XH:=XH
     .obtain TN|TN|TN:=TN
      .linarith only[KG,pos,t0,Sr,VG,Ry,V7,TN,t9,UB]
      .linarith only[height,t1,VG,XH,t2,TN,t4,t6,zz1]
      .obtain SO|SO|SO|SO:=SO
       .linarith only[KG,pos,t0,Sr,VG,Ry,V7,SO,t9,UB]
       .linarith only[KG,height,pos,t0,Sr,Yk,VG,Ry,t2,SO,TN,t3,t4,t9,UB]
       .linarith only[KG,floor,height,t0,Sr,Yk,VG,Ry,oT,V7,SO,t4,t9,UB]
       .linarith only[KG,height,Yk,VG,Ry,oT,V7,t2,SO,TN,t4,t9,K2,UB]
     .obtain TN|TN|TN:=TN
      .linarith only[KG,pos,t0,Sr,VG,Ry,V7,TN,t9,UB]
      .linarith only[KG,height,pos,t0,Sr,Yk,Ry,XH,t2,TN,t4,t9]
      .obtain SO|SO|SO|SO:=SO
       .linarith only[KG,pos,t0,Sr,VG,Ry,V7,SO,t9,UB]
       .linarith only[KG,height,pos,t0,Sr,Yk,Ry,XH,t2,SO,t4,t9]
       .linarith only[KG,floor,height,t0,Sr,Yk,VG,Ry,oT,V7,SO,t4,t9,UB]
       .linarith only[KG,height,Yk,VG,Ry,oT,V7,t2,SO,TN,t4,t9,K2,UB]
    .linarith only[VG,V7,t4,zz1]
   .obtain V7|V7:=V7
    .obtain XH|XH:=XH
     .obtain TN|TN|TN:=TN
      .linarith only[KG,pos,t0,Sr,VG,Ry,t2,TN,t9,zz1]
      .linarith only[KG,height,pos,Sr,Yk,Ry,XH,V7,t2,TN,t4,t6,t9]
      .obtain SO|SO|SO|SO:=SO
       .linarith only[KG,pos,t0,Sr,VG,Ry,t2,SO,t9,zz1]
       .linarith only[KG,height,pos,t0,Sr,Yk,VG,Ry,t2,SO,TN,t3,t4,t9,zz1]
       .linarith only[KG,floor,height,t0,Sr,Yk,VG,Ry,oT,V7,SO,t4,t9,UB]
       .linarith only[KG,height,Yk,VG,Ry,oT,V7,t2,SO,TN,t4,t9,K2,zz1]
     .obtain TN|TN|TN:=TN
      .linarith only[KG,pos,t0,Sr,VG,Ry,t2,TN,t9,zz1]
      .linarith only[KG,height,pos,t0,Sr,Yk,Ry,XH,t2,TN,t4,t9]
      .obtain SO|SO|SO|SO:=SO
       .linarith only[KG,pos,t0,Sr,VG,Ry,t2,SO,t9,zz1]
       .linarith only[KG,height,pos,t0,Sr,Yk,Ry,XH,t2,SO,t4,t9]
       .linarith only[KG,floor,height,t0,Sr,Yk,VG,Ry,oT,V7,SO,t4,t9,UB]
       .linarith only[KG,height,Yk,VG,Ry,oT,V7,t2,SO,TN,t4,t9,K2,zz1]
    .obtain XH|XH:=XH
     .obtain TN|TN|TN:=TN
      .linarith only[KG,pos,t0,Sr,VG,Ry,t2,TN,t9,zz1]
      .linarith only[KG,height,pos,t1,Sr,Yk,Ry,XH,t2,TN,t4,t7,t9]
      .obtain SO|SO|SO|SO:=SO
       .linarith only[KG,pos,t0,Sr,VG,Ry,t2,SO,t9,zz1]
       .linarith only[KG,height,pos,t0,Sr,Yk,Ry,V7,t2,SO,TN,t4,t9]
       .linarith only[KG,height,t0,Sr,Yk,VG,Ry,V7,t2,SO,t4,t9,K2,zz1]
       .linarith only[KG,height,t0,Yk,VG,Ry,V7,t2,SO,TN,t4,t9,K2,zz1]
     .obtain TN|TN|TN:=TN
      .linarith only[KG,pos,t0,Sr,VG,Ry,t2,TN,t9,zz1]
      .linarith only[KG,height,pos,t0,Sr,Yk,Ry,XH,t2,TN,t4,t9]
      .obtain SO|SO|SO|SO:=SO
       .linarith only[KG,pos,t0,Sr,VG,Ry,t2,SO,t9,zz1]
       .linarith only[KG,height,pos,t0,Sr,Yk,Ry,XH,t2,SO,t4,t9]
       .linarith only[KG,height,t0,Sr,Yk,VG,Ry,V7,t2,SO,t4,t9,K2,zz1]
       .linarith only[KG,height,t0,Yk,VG,Ry,V7,t2,SO,TN,t4,t9,K2,zz1]
 .obtain XH|XH:=XH
  .obtain TN|TN|TN:=TN
   .linarith only[KG,pos,pr9,pv,Sr,Ry,t2,TN,t4,t9]
   .linarith only[KG,height,pos,pv,Sr,Yk,Ry,XH,t2,TN,t4,t6,t9]
   .obtain SO|SO|SO|SO:=SO
    .linarith only[KG,pos,pr9,pv,Sr,Ry,t2,SO,t4,t9]
    .linarith only[KG,height,pos,pv,Sr,Yk,Ry,XH,t2,SO,t4,t6,t9]
    .linarith only[KG,height,pr9,pv,Sr,Yk,Ry,oT,t2,SO,t4,t9,K2]
    .linarith only[KG,height,pr9,pv,Yk,Ry,oT,t2,SO,TN,t4,t9,K2]
  .obtain TN|TN|TN:=TN
   .linarith only[KG,pos,pr9,pv,Sr,Ry,t2,TN,t4,t9]
   .linarith only[KG,height,pos,pv,t0,Sr,Yk,Ry,XH,TN,t4,t9]
   .obtain SO|SO|SO|SO:=SO
    .linarith only[KG,pos,pr9,pv,Sr,Ry,t2,SO,t4,t9]
    .linarith only[height,SO,TN]
    .linarith only[KG,height,pr9,pv,Sr,Yk,Ry,oT,t2,SO,t4,t9,K2]
    .linarith only[KG,height,pr9,pv,Yk,Ry,oT,t2,SO,TN,t4,t9,K2]
private theorem PR (base:AAj i v k r e w g a c x D h) (cur:Aix i v k r e w g a c x D h)
 {δ:ℤ} (A03:δ=0 \/(δ=1/\ v=0/\ 3<=a/\ 2-i<=r/\ 2+e-2*i<=r)) (act:0<g ->i<=e) (ASL:g=0 ->20*k+10*w-30*r-60-46*i<=NB) (height:h=32) (pos:0<=NB) (floor:8*k-4*w-34-31*i<=NB):
  639*δ<=DzC.value i v k r e g c x D+32*NB:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,Sr,Yk,VG⟩:=base
 obtain ⟨Ry,oT,XH,V7,tC,tU,t19,SO,t21,TN,t23,t24,t25,t26,t27,t28⟩:=cur
 have hg:0<g:=OD Ry height
 have gi:=act hg
 suffices answer:639*δ<=1638*r-1638*e-987*g+1435*i-2000*v+658*D+1972*e+494*c+33*x+32*NB by
  simp only[VY.value,DzC,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have KG:0<=639*δ-1-(1638*r-1638*e-987*g+1435*i-2000*v+658*D+1972*e+494*c+33*x+32*NB):=OC hn
 rcases A03 with rfl|⟨rfl,pv,pa,pr9,ps9⟩
 .linarith only[KG,height,pos,t0,Sr,Yk,Ry,t2,t24,t3,t9]
 .linarith only[KG,height,pos,pv,t0,Sr,Yk,Ry,t24,t3,t9]
private theorem Pe (base:AAj i v k r e w g a c x D h) (cur:Ah6 i v k r e w g a c x D h)
 {δ:ℤ} (A03:δ=0 \/(δ=1/\ v=0/\ 3<=a/\ 2-i<=r/\ 2+e-2*i<=r)) (act:0<g ->i<=e) (ASL:g=0 ->20*k+10*w-30*r-60-46*i<=NB) (height:h=32) (pos:0<=NB) (floor:8*k-4*w-34-31*i<=NB):
  639*δ<=DzC.value i v k r e g c x D+32*NB:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,Sr,Yk,VG⟩:=base
 obtain ⟨Ry,oT,XH,V7,tC,tU,t19,SO,t21,TN,t23,t24,t25,t26,t27,t28,t29,tM⟩:=cur
 have hg:0<g:=OD Ry height
 have gi:=act hg
 suffices answer:639*δ<=1638*r-1638*e-987*g+1435*i-2000*v+658*D+1972*e+494*c+33*x+32*NB by
  simp only[VY.value,DzC,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have KG:0<=639*δ-1-(1638*r-1638*e-987*g+1435*i-2000*v+658*D+1972*e+494*c+33*x+32*NB):=OC hn
 rcases A03 with rfl|⟨rfl,pv,pa,pr9,ps9⟩
 .obtain t27|t27:=t27
  .obtain tC|tC|tC:=tC
   .linarith only[KG,gi,height,pos,t0,Sr,V7,tC,t25,t27,t5]
   .obtain tM|tM|tM|tM:=tM
    .linarith only[height,tC,tM]
    .linarith only[KG,gi,pos,t0,Sr,V7,tC,t27,tM,t5]
    .linarith only[KG,gi,height,pos,t0,Sr,Ry,t24,t25,t27,tM,t7,t8,t9]
    .linarith only[KG,height,pos,t0,Sr,Ry,oT,t2,t25,tM,t9]
   .linarith only[KG,gi,pos,t0,Sr,tC,t25,t27,t5,t9]
  .obtain tC|tC|tC:=tC
   .linarith only[KG,height,pos,t0,Sr,oT,V7,tC,t2,t25,t27]
   .obtain tM|tM|tM|tM:=tM
    .linarith only[height,tC,tM]
    .linarith only[KG,pos,t0,Sr,oT,V7,tC,t2,t27,tM]
    .linarith only[KG,height,pos,t0,Sr,Ry,oT,t2,t24,t25,tM,t7,t8,t9]
    .linarith only[KG,height,pos,t0,Sr,Ry,oT,t2,t25,tM,t9]
   .linarith only[KG,height,pos,t0,Sr,Ry,oT,tC,t2,t25,t27]
 .obtain tC|tC|tC:=tC
  .linarith only[KG,gi,height,pos,pr9,pv,t0,Sr,V7,tC,t25]
  .obtain tM|tM|tM|tM:=tM
   .linarith only[height,tC,tM]
   .linarith only[KG,gi,pos,pr9,pv,t0,Sr,tC,tM,t9]
   .linarith only[KG,gi,height,pa,pos,pv,t0,Sr,Ry,t24,t25,tM,t7,t9]
   .linarith only[KG,height,pos,pv,Sr,Ry,t2,t25,t3,tM,t9]
  .linarith only[KG,gi,height,pos,pr9,pv,t0,Sr,Ry,tC,t25]
private theorem Pn (base:AAj i v k r e w g a c x D h) (cur:Ah9 i v k r e w g a c x D h)
 {δ:ℤ} (A03:δ=0 \/(δ=1/\ v=0/\ 3<=a/\ 2-i<=r/\ 2+e-2*i<=r)) (act:0<g ->i<=e) (ASL:g=0 ->20*k+10*w-30*r-60-46*i<=NB) (height:h=32) (pos:0<=NB) (floor:8*k-4*w-34-31*i<=NB):
  639*δ<=DzC.value i v k r e g c x D+32*NB:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,Sr,Yk,VG⟩:=base
 obtain ⟨Ry,oT,XH,V7,tC,tU,t19,SO,t21,TN,t23,t24,t25,t26,t27⟩:=cur
 have hg:0<g:=OD Ry height
 have gi:=act hg
 suffices answer:639*δ<=1638*r-1638*e-987*g+1435*i-2000*v+658*D+1972*e+494*c+33*x+32*NB by
  simp only[VY.value,DzC,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have KG:0<=639*δ-1-(1638*r-1638*e-987*g+1435*i-2000*v+658*D+1972*e+494*c+33*x+32*NB):=OC hn
 rcases A03 with rfl|⟨rfl,pv,pa,pr9,ps9⟩
 .obtain UB|UB:=lt_or_ge ((r-e)/2) (45:ℤ)
  .obtain tU|tU|tU|tU:=tU
   .linarith only[KG,floor,height,t1,Sr,Yk,VG,V7,tU,t2,t24,t25,t3,t4,t7,t8,t9,UB]
   .linarith only[KG,height,pos,t0,Sr,Ry,tU,t24,t25,t3,t5,t8,t9]
   .linarith only[KG,height,pos,Sr,Yk,VG,Ry,tU,t2,t24,t4,t7,t8,t9,UB]
   .linarith only[KG,floor,height,t1,Sr,Yk,V7,tU,t2,t24,t25,t3,t8,t9]
  .obtain XH|XH:=XH
   .linarith only[KG,floor,height,pos,t0,t1,Sr,Yk,oT,XH,V7,t2,t24,t25,t3,t7,t8,t9]
   .linarith only[KG,height,pos,t0,Sr,Yk,VG,oT,XH,V7,t2,UB]
 .obtain tU|tU|tU|tU:=tU
  .linarith only[KG,floor,height,pa,pos,pv,t0,Sr,Yk,V7,tU,t2,t24,t26,t3,t7,t9]
  .linarith only[KG,pa,pos,pv,t0,Sr,tU,t24,t25,t3,t5,t9]
  .linarith only[KG,height,pa,pos,pv,t0,Sr,Yk,Ry,tU,t24,t3,t7,t9]
  .linarith only[KG,floor,height,pa,pv,Sr,Yk,V7,tU,t2,t24,t26,t3,t9]
theorem OJw (height:h=32):DzC.GoodP9 32 639 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts act δ A03 NB pos floor ASL
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact PL base cur A03 act ASL height pos floor
 .exact PR base cur A03 act ASL height pos floor
 .exact Pe base cur A03 act ASL height pos floor
 .exact Pn base cur A03 act ASL height pos floor
end
theorem OUP {x:ℕ->ℚ} {h H y m:ℤ} {db dp τ:ℕ} {NB:ℚ}
 (ac:BK0 x h H y m db dp NB) (po:CLk x h H y m db dp NB τ) (heq:H=128) (C2T:1000*(m:ℚ)<=899376+246*(y:ℚ)-276*((x 18-x 19)/2)):HSL x db dp NB τ:=by
 have hh:=ac.hh
 have yd:=ac.yd
 have MO:=C2T
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,AG2,BfS,dn,AGO,ARd,KX⟩:=
    po.HUW DzC 32 639 (OJw (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
 simp only[VY.vZ,DzC] at KX
 have A0N:=Int.cast_le (R:=ℚ).mpr KX
 have K3:=Int.cast_le (R:=ℚ).mpr (show d<= -32 by omega)
 push_cast at A0N K3
 unfold HSL
 have hq:(h:ℚ)=32:=by exact_mod_cast (show h=32 by omega)
 unfold LV at ie ic BfS AGO yd ⊢
 linarith only[ii,iv,ik,ir,ie,ig,ic,A0N,K3,AGO,MO,yd,ARd,BfS,hq]
section
def DzB:VY:=⟨0,1578,-1578,-951,1361,-1962,634,1961,476,32⟩
variable {i v k r e w g a c x D h NB:ℤ}
private theorem P6 (base:AAj i v k r e w g a c x D h) (cur:Ah5 i v k r e w g a c x D h)
 {δ:ℤ} (A03:δ=0 \/(δ=1/\ v=0/\ 3<=a/\ 2-i<=r/\ 2+e-2*i<=r)) (act:0<g ->i<=e) (ASL:g=0 ->20*k+10*w-30*r-60-46*i<=NB) (height:h=32) (pos:0<=NB) (floor:8*k-4*w-34-31*i<=NB):
  776*δ<=DzB.value i v k r e g c x D+31*NB:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,Sr,Yk,VG⟩:=base
 obtain ⟨Ry,oT,XH,V7,tC,tU,t19,SO,t21,TN⟩:=cur
 have hg:¬0<g:=OD Ry height
 have K2:=ASL (OC Ry)
 suffices answer:776*δ<=1578*r-1578*e-951*g+1361*i-1962*v+634*D+476*c+32*x+31*NB by
  simp only[VY.value,DzB,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have KG:0<=776*δ-1-(1578*r-1578*e-951*g+1361*i-1962*v+634*D+476*c+32*x+31*NB):=OC hn
 rcases A03 with rfl|⟨rfl,pv,pa,pr9,ps9⟩
 .obtain UB|UB:=lt_or_ge ((r-e)/2) (0:ℤ)
  .linarith only[VG,t4,t5,UB]
  .obtain zz1|zz1:=lt_or_ge ((r-e)/2) (1:ℤ)
   .obtain V7|V7:=V7
    .obtain XH|XH:=XH
     .obtain TN|TN|TN:=TN
      .linarith only[KG,pos,t0,Sr,VG,Ry,V7,TN,t9,UB]
      .linarith only[height,t1,VG,XH,t2,TN,t4,t6,zz1]
      .obtain SO|SO|SO|SO:=SO
       .linarith only[KG,pos,t0,Sr,VG,Ry,V7,SO,t9,UB]
       .linarith only[height,t1,VG,XH,t2,SO,t4,t6,zz1]
       .linarith only[KG,height,Sr,Yk,VG,Ry,oT,V7,t2,SO,t4,t9,K2,UB]
       .linarith only[KG,height,Yk,VG,Ry,oT,V7,t2,SO,TN,t4,t9,K2,UB]
     .obtain TN|TN|TN:=TN
      .linarith only[KG,pos,t0,Sr,VG,Ry,V7,TN,t9,UB]
      .linarith only[height,VG,XH,TN,t4,zz1]
      .obtain SO|SO|SO|SO:=SO
       .linarith only[KG,pos,t0,Sr,VG,Ry,V7,SO,t9,UB]
       .linarith only[height,SO,TN]
       .linarith only[KG,height,Sr,Yk,VG,Ry,oT,V7,t2,SO,t4,t9,K2,UB]
       .linarith only[KG,height,Yk,VG,Ry,oT,V7,t2,SO,TN,t4,t9,K2,UB]
    .linarith only[VG,V7,t4,zz1]
   .obtain XH|XH:=XH
    .obtain TN|TN|TN:=TN
     .linarith only[KG,pos,t0,Sr,VG,Ry,t2,TN,t9,zz1]
     .linarith only[KG,height,pos,t0,Sr,Yk,Ry,XH,t2,TN,t4,t6,t9]
     .obtain SO|SO|SO|SO:=SO
      .linarith only[KG,pos,t0,Sr,VG,Ry,t2,SO,t9,zz1]
      .linarith only[KG,floor,height,t0,Sr,Yk,VG,Ry,t2,SO,TN,t3,t4,t7,t9,zz1]
      .linarith only[KG,height,t0,Sr,Yk,VG,Ry,oT,t2,SO,t4,t9,K2,zz1]
      .linarith only[KG,height,t0,Yk,VG,Ry,oT,t2,SO,TN,t4,t9,K2,zz1]
    .obtain TN|TN|TN:=TN
     .linarith only[KG,pos,t0,Sr,VG,Ry,t2,TN,t9,zz1]
     .linarith only[KG,height,pos,t0,Sr,Yk,Ry,XH,t2,TN,t4,t9]
     .obtain SO|SO|SO|SO:=SO
      .linarith only[KG,pos,t0,Sr,VG,Ry,t2,SO,t9,zz1]
      .linarith only[KG,floor,height,t0,Sr,Yk,VG,Ry,t2,SO,TN,t3,t4,t7,t9,zz1]
      .linarith only[KG,height,t0,Sr,Yk,VG,Ry,oT,t2,SO,t4,t9,K2,zz1]
      .linarith only[KG,height,t0,Yk,VG,Ry,oT,t2,SO,TN,t4,t9,K2,zz1]
 .obtain XH|XH:=XH
  .obtain TN|TN|TN:=TN
   .linarith only[KG,pos,pr9,pv,Sr,Ry,t2,TN,t4,t9]
   .linarith only[KG,height,pos,pv,Sr,Yk,Ry,XH,t2,TN,t4,t6,t9]
   .obtain SO|SO|SO|SO:=SO
    .linarith only[KG,pos,pr9,pv,Sr,Ry,t2,SO,t4,t9]
    .linarith only[KG,height,pos,pv,Sr,Yk,Ry,XH,t2,SO,t4,t6,t9]
    .linarith only[KG,height,pr9,pv,Sr,Yk,Ry,oT,t2,SO,t4,t9,K2]
    .linarith only[KG,height,pr9,pv,Yk,Ry,oT,t2,SO,TN,t4,t9,K2]
  .obtain TN|TN|TN:=TN
   .linarith only[KG,pos,pr9,pv,Sr,Ry,t2,TN,t4,t9]
   .linarith only[KG,height,pos,pv,t0,Sr,Yk,Ry,XH,TN,t4,t9]
   .obtain SO|SO|SO|SO:=SO
    .linarith only[KG,pos,pr9,pv,Sr,Ry,t2,SO,t4,t9]
    .linarith only[height,SO,TN]
    .linarith only[KG,height,pr9,pv,Sr,Yk,Ry,oT,t2,SO,t4,t9,K2]
    .linarith only[KG,height,pr9,pv,Yk,Ry,oT,t2,SO,TN,t4,t9,K2]
private theorem P7 (base:AAj i v k r e w g a c x D h) (cur:Aix i v k r e w g a c x D h)
 {δ:ℤ} (A03:δ=0 \/(δ=1/\ v=0/\ 3<=a/\ 2-i<=r/\ 2+e-2*i<=r)) (act:0<g ->i<=e) (ASL:g=0 ->20*k+10*w-30*r-60-46*i<=NB) (height:h=32) (pos:0<=NB) (floor:8*k-4*w-34-31*i<=NB):
  776*δ<=DzB.value i v k r e g c x D+31*NB:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,Sr,Yk,VG⟩:=base
 obtain ⟨Ry,oT,XH,V7,tC,tU,t19,SO,t21,TN,t23,t24,t25,t26,t27,t28⟩:=cur
 have hg:0<g:=OD Ry height
 have gi:=act hg
 suffices answer:776*δ<=1578*r-1578*e-951*g+1361*i-1962*v+634*D+1961*e+476*c+32*x+31*NB by
  simp only[VY.value,DzB,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have KG:0<=776*δ-1-(1578*r-1578*e-951*g+1361*i-1962*v+634*D+1961*e+476*c+32*x+31*NB):=OC hn
 rcases A03 with rfl|⟨rfl,pv,pa,pr9,ps9⟩
 .linarith only[KG,height,pos,t0,Sr,Yk,Ry,t2,t24,t3,t9]
 .linarith only[KG,height,pos,pv,t0,Sr,Yk,Ry,t24,t3,t9]
private theorem P8 (base:AAj i v k r e w g a c x D h) (cur:Ah6 i v k r e w g a c x D h)
 {δ:ℤ} (A03:δ=0 \/(δ=1/\ v=0/\ 3<=a/\ 2-i<=r/\ 2+e-2*i<=r)) (act:0<g ->i<=e) (ASL:g=0 ->20*k+10*w-30*r-60-46*i<=NB) (height:h=32) (pos:0<=NB) (floor:8*k-4*w-34-31*i<=NB):
  776*δ<=DzB.value i v k r e g c x D+31*NB:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,Sr,Yk,VG⟩:=base
 obtain ⟨Ry,oT,XH,V7,tC,tU,t19,SO,t21,TN,t23,t24,t25,t26,t27,t28,t29,tM⟩:=cur
 have hg:0<g:=OD Ry height
 have gi:=act hg
 suffices answer:776*δ<=1578*r-1578*e-951*g+1361*i-1962*v+634*D+1961*e+476*c+32*x+31*NB by
  simp only[VY.value,DzB,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have KG:0<=776*δ-1-(1578*r-1578*e-951*g+1361*i-1962*v+634*D+1961*e+476*c+32*x+31*NB):=OC hn
 rcases A03 with rfl|⟨rfl,pv,pa,pr9,ps9⟩
 .obtain XH|XH:=XH
  .obtain tC|tC|tC:=tC
   .obtain t27|t27:=t27
    .linarith only[KG,gi,height,pos,t0,Sr,V7,tC,t25,t27,t5]
    .linarith only[KG,height,pos,t0,Sr,oT,V7,tC,t2,t25,t27]
   .linarith only[height,XH,tC]
   .linarith only[KG,height,pos,t0,Sr,oT,XH,tC,t2,t25,t5]
  .obtain tM|tM|tM|tM:=tM
   .linarith only[height,XH,tM]
   .obtain t27|t27:=t27
    .linarith only[KG,pos,t0,Sr,oT,XH,t27,tM,t5,t9]
    .linarith only[KG,pos,t0,Sr,oT,XH,t2,t27,tM,t9]
   .linarith only[KG,height,pos,t0,Sr,Ry,oT,V7,t2,t24,t28,tM,t7,t8]
   .linarith only[KG,height,pos,t0,Sr,Ry,oT,t2,t25,tM,t9]
 .obtain tC|tC|tC:=tC
  .linarith only[KG,gi,height,pos,pr9,pv,t0,Sr,V7,tC,t25]
  .obtain tM|tM|tM|tM:=tM
   .linarith only[height,tC,tM]
   .linarith only[KG,pos,pr9,pv,Sr,tC,t2,t3,tM,t9]
   .linarith only[KG,gi,height,pa,pos,pv,t0,Sr,Ry,t24,t28,tM,t7,t9]
   .linarith only[KG,gi,height,pos,pv,t0,Sr,Ry,V7,t25,tM]
  .linarith only[KG,gi,height,pos,pv,t0,Sr,Ry,tC,t25,t5]
private theorem P9 (base:AAj i v k r e w g a c x D h) (cur:Ah9 i v k r e w g a c x D h)
 {δ:ℤ} (A03:δ=0 \/(δ=1/\ v=0/\ 3<=a/\ 2-i<=r/\ 2+e-2*i<=r)) (act:0<g ->i<=e) (ASL:g=0 ->20*k+10*w-30*r-60-46*i<=NB) (height:h=32) (pos:0<=NB) (floor:8*k-4*w-34-31*i<=NB):
  776*δ<=DzB.value i v k r e g c x D+31*NB:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,Sr,Yk,VG⟩:=base
 obtain ⟨Ry,oT,XH,V7,tC,tU,t19,SO,t21,TN,t23,t24,t25,t26,t27⟩:=cur
 have hg:0<g:=OD Ry height
 have gi:=act hg
 suffices answer:776*δ<=1578*r-1578*e-951*g+1361*i-1962*v+634*D+1961*e+476*c+32*x+31*NB by
  simp only[VY.value,DzB,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have KG:0<=776*δ-1-(1578*r-1578*e-951*g+1361*i-1962*v+634*D+1961*e+476*c+32*x+31*NB):=OC hn
 rcases A03 with rfl|⟨rfl,pv,pa,pr9,ps9⟩
 .obtain UB|UB:=lt_or_ge ((r-e)/2) (45:ℤ)
  .obtain tU|tU|tU|tU:=tU
   .linarith only[KG,floor,height,t1,Sr,Yk,oT,tU,t2,t24,t25,t7,t8,t9]
   .linarith only[KG,floor,gi,height,t1,Sr,Ry,tU,t2,t24,t25,t7,t8,t9]
   .linarith only[KG,height,pos,Sr,Yk,VG,Ry,tU,t2,t24,t4,t7,t8,t9,UB]
   .linarith only[KG,floor,height,t1,Sr,Yk,V7,tU,t2,t24,t25,t3,t8,t9]
  .obtain XH|XH:=XH
   .linarith only[KG,floor,height,t1,Sr,Yk,oT,XH,t2,t24,t25,t7,t8,t9]
   .linarith only[KG,height,pos,t0,Sr,Yk,VG,oT,XH,V7,t2,UB]
 .obtain tU|tU|tU|tU:=tU
  .linarith only[KG,floor,height,pa,pos,pv,t0,Sr,Yk,V7,tU,t2,t24,t26,t3,t7,t9]
  .linarith only[KG,pa,pos,pv,t0,Sr,tU,t24,t25,t3,t5,t9]
  .linarith only[KG,height,pa,pos,pv,t0,Sr,Yk,Ry,tU,t24,t3,t7,t9]
  .linarith only[KG,floor,height,pa,pv,Sr,Yk,V7,tU,t2,t24,t26,t3,t9]
theorem OJv (height:h=32):DzB.GoodP9 31 776 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts act δ A03 NB pos floor ASL
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact P6 base cur A03 act ASL height pos floor
 .exact P7 base cur A03 act ASL height pos floor
 .exact P8 base cur A03 act ASL height pos floor
 .exact P9 base cur A03 act ASL height pos floor
end
theorem OUO {x:ℕ->ℚ} {h H y m:ℤ} {db dp τ:ℕ} {NB:ℚ}
 (ac:BK0 x h H y m db dp NB) (po:CLk x h H y m db dp NB τ) (heq:H=128) (C2T:1000*(m:ℚ)<=899376+246*(y:ℚ)-276*((x 18-x 19)/2)):HSK x db dp NB τ:=by
 have hh:=ac.hh
 have yd:=ac.yd
 have MO:=C2T
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,AG2,BfS,dn,AGO,ARd,KX⟩:=
    po.HUW DzB 31 776 (OJv (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
 simp only[VY.vZ,DzB] at KX
 have A0N:=Int.cast_le (R:=ℚ).mpr KX
 have K3:=Int.cast_le (R:=ℚ).mpr (show d<= -32 by omega)
 push_cast at A0N K3
 unfold HSK
 have hq:(h:ℚ)=32:=by exact_mod_cast (show h=32 by omega)
 unfold LV at ie ic BfS AGO yd ⊢
 linarith only[ii,iv,ik,ir,ie,ig,ic,A0N,K3,AGO,MO,yd,ARd,BfS,hq]
section
def Dy4:VY:=⟨0,1605,-1605,-954,1403,-1986,636,0,477,27⟩
variable {i v k r e w g a c x D h NB:ℤ}
private theorem Mc (base:AAj i v k r e w g a c x D h) (cur:Ah5 i v k r e w g a c x D h)
 {δ:ℤ} (A03:δ=0 \/(δ=1/\ v=0/\ 3<=a/\ 2-i<=r/\ 2+e-2*i<=r)) (act:0<g ->i<=e) (ASL:g=0 ->20*k+10*w-30*r-60-46*i<=NB) (height:h=32) (pos:0<=NB) (floor:8*k-4*w-34-31*i<=NB):
  635*δ<=Dy4.value i v k r e g c x D+32*NB:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,Sr,Yk,VG⟩:=base
 obtain ⟨Ry,oT,XH,V7,tC,tU,t19,SO,t21,TN⟩:=cur
 have hg:¬0<g:=OD Ry height
 have K2:=ASL (OC Ry)
 suffices answer:635*δ<=1605*r-1605*e-954*g+1403*i-1986*v+636*D+477*c+27*x+32*NB by
  simp only[VY.value,Dy4,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have KG:0<=635*δ-1-(1605*r-1605*e-954*g+1403*i-1986*v+636*D+477*c+27*x+32*NB):=OC hn
 rcases A03 with rfl|⟨rfl,pv,pa,pr9,ps9⟩
 .obtain UB|UB:=lt_or_ge ((r-e)/2) (0:ℤ)
  .linarith only[VG,t4,t5,UB]
  .obtain zz1|zz1:=lt_or_ge ((r-e)/2) (1:ℤ)
   .obtain V7|V7:=V7
    .obtain XH|XH:=XH
     .obtain TN|TN|TN:=TN
      .linarith only[KG,pos,t0,Sr,VG,Ry,V7,TN,t9,UB]
      .linarith only[KG,height,pos,t0,Sr,Yk,Ry,XH,t2,TN,t4,t6,t9]
      .obtain SO|SO|SO|SO:=SO
       .linarith only[KG,height,Sr,VG,Ry,oT,V7,t2,SO,TN,t4,t9,K2,UB]
       .linarith only[KG,height,pos,t0,Sr,Yk,Ry,XH,t2,SO,t4,t6,t9]
       .linarith only[KG,height,Sr,Yk,VG,Ry,oT,V7,t2,SO,t4,t9,K2,UB]
       .linarith only[KG,height,Yk,VG,Ry,oT,V7,t2,SO,TN,t4,t9,K2,UB]
     .obtain TN|TN|TN:=TN
      .linarith only[KG,pos,t0,Sr,VG,Ry,V7,TN,t9,UB]
      .linarith only[height,VG,XH,TN,t4,zz1]
      .obtain SO|SO|SO|SO:=SO
       .linarith only[KG,pos,t0,Sr,VG,Ry,V7,SO,t9,UB]
       .linarith only[height,SO,TN]
       .linarith only[KG,height,Sr,Yk,VG,Ry,oT,V7,t2,SO,t4,t9,K2,UB]
       .linarith only[KG,height,Yk,VG,Ry,oT,V7,t2,SO,TN,t4,t9,K2,UB]
    .linarith only[VG,V7,t4,zz1]
   .obtain XH|XH:=XH
    .obtain TN|TN|TN:=TN
     .linarith only[KG,pos,t0,Sr,VG,Ry,t2,TN,t9,zz1]
     .linarith only[KG,height,pos,t0,Sr,Yk,Ry,XH,t2,TN,t4,t6,t9]
     .obtain SO|SO|SO|SO:=SO
      .linarith only[KG,pos,t0,Sr,VG,Ry,t2,SO,t9,zz1]
      .linarith only[KG,height,pos,t0,Sr,Yk,Ry,XH,t2,SO,t4,t6,t9]
      .linarith only[KG,height,t0,Sr,Yk,VG,Ry,t2,SO,t4,t6,t9,K2,zz1]
      .linarith only[KG,height,t0,Yk,VG,Ry,oT,t2,SO,TN,t4,t9,K2,zz1]
    .obtain TN|TN|TN:=TN
     .linarith only[KG,pos,t0,Sr,VG,Ry,t2,TN,t9,zz1]
     .linarith only[KG,height,pos,t0,Sr,Yk,Ry,XH,t2,TN,t4,t9]
     .obtain SO|SO|SO|SO:=SO
      .linarith only[KG,pos,t0,Sr,VG,Ry,t2,SO,t9,zz1]
      .linarith only[KG,height,pos,t0,Sr,Yk,Ry,XH,t2,SO,t4,t9]
      .linarith only[KG,height,t0,Sr,Yk,VG,Ry,t2,SO,t4,t6,t9,K2,zz1]
      .linarith only[KG,height,t0,Yk,VG,Ry,oT,t2,SO,TN,t4,t9,K2,zz1]
 .obtain XH|XH:=XH
  .obtain TN|TN|TN:=TN
   .linarith only[KG,pos,pr9,pv,Sr,Ry,t2,TN,t4,t9]
   .linarith only[KG,height,pos,pv,Sr,Yk,Ry,XH,t2,TN,t4,t6,t9]
   .obtain SO|SO|SO|SO:=SO
    .linarith only[KG,pos,pr9,pv,Sr,Ry,t2,SO,t4,t9]
    .linarith only[KG,height,pos,pv,Sr,Yk,Ry,XH,t2,SO,t4,t6,t9]
    .linarith only[KG,height,pr9,pv,Sr,Yk,Ry,oT,t2,SO,t4,t9,K2]
    .linarith only[KG,height,pr9,pv,Yk,Ry,oT,t2,SO,TN,t4,t9,K2]
  .obtain TN|TN|TN:=TN
   .linarith only[KG,pos,pr9,pv,Sr,Ry,t2,TN,t4,t9]
   .linarith only[KG,height,pos,pv,t0,Sr,Yk,Ry,XH,TN,t4,t9]
   .obtain SO|SO|SO|SO:=SO
    .linarith only[KG,pos,pr9,pv,Sr,Ry,t2,SO,t4,t9]
    .linarith only[height,SO,TN]
    .linarith only[KG,height,pr9,pv,Sr,Yk,Ry,oT,t2,SO,t4,t9,K2]
    .linarith only[KG,height,pr9,pv,Yk,Ry,oT,t2,SO,TN,t4,t9,K2]
private theorem Md (base:AAj i v k r e w g a c x D h) (cur:Aix i v k r e w g a c x D h)
 {δ:ℤ} (A03:δ=0 \/(δ=1/\ v=0/\ 3<=a/\ 2-i<=r/\ 2+e-2*i<=r)) (act:0<g ->i<=e) (ASL:g=0 ->20*k+10*w-30*r-60-46*i<=NB) (height:h=32) (pos:0<=NB) (floor:8*k-4*w-34-31*i<=NB):
  635*δ<=Dy4.value i v k r e g c x D+32*NB:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,Sr,Yk,VG⟩:=base
 obtain ⟨Ry,oT,XH,V7,tC,tU,t19,SO,t21,TN,t23,t24,t25,t26,t27,t28⟩:=cur
 have hg:0<g:=OD Ry height
 have gi:=act hg
 suffices answer:635*δ<=1605*r-1605*e-954*g+1403*i-1986*v+636*D+477*c+27*x+32*NB by
  simp only[VY.value,Dy4,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have KG:0<=635*δ-1-(1605*r-1605*e-954*g+1403*i-1986*v+636*D+477*c+27*x+32*NB):=OC hn
 rcases A03 with rfl|⟨rfl,pv,pa,pr9,ps9⟩
 .linarith only[KG,height,pos,t0,Sr,Yk,Ry,t2,t24,t4,t9]
 .linarith only[KG,height,pos,pv,t0,Sr,Yk,Ry,t24,t4,t9]
private theorem Mo (base:AAj i v k r e w g a c x D h) (cur:Ah6 i v k r e w g a c x D h)
 {δ:ℤ} (A03:δ=0 \/(δ=1/\ v=0/\ 3<=a/\ 2-i<=r/\ 2+e-2*i<=r)) (act:0<g ->i<=e) (ASL:g=0 ->20*k+10*w-30*r-60-46*i<=NB) (height:h=32) (pos:0<=NB) (floor:8*k-4*w-34-31*i<=NB):
  635*δ<=Dy4.value i v k r e g c x D+32*NB:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,Sr,Yk,VG⟩:=base
 obtain ⟨Ry,oT,XH,V7,tC,tU,t19,SO,t21,TN,t23,t24,t25,t26,t27,t28,t29,tM⟩:=cur
 have hg:0<g:=OD Ry height
 have gi:=act hg
 suffices answer:635*δ<=1605*r-1605*e-954*g+1403*i-1986*v+636*D+477*c+27*x+32*NB by
  simp only[VY.value,Dy4,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have KG:0<=635*δ-1-(1605*r-1605*e-954*g+1403*i-1986*v+636*D+477*c+27*x+32*NB):=OC hn
 rcases A03 with rfl|⟨rfl,pv,pa,pr9,ps9⟩
 .obtain UB|UB:=lt_or_ge ((r-e)/2) (1:ℤ)
  .obtain zz1|zz1:=lt_or_ge ((r-e)/2) (0:ℤ)
   .linarith only[VG,t4,t5,zz1]
   .obtain t27|t27:=t27
    .obtain t26|t26:=t26
     .obtain tC|tC|tC:=tC
      .linarith only[KG,pos,t0,Sr,VG,V7,tC,t26,t27,zz1]
      .obtain tM|tM|tM|tM:=tM
       .linarith only[KG,height,pos,t0,Sr,VG,V7,tC,t2,t25,t27,tM,t4,zz1]
       .linarith only[KG,pos,t0,Sr,VG,V7,tC,t27,tM,zz1]
       .linarith only[height,t1,VG,Ry,t2,t24,tM,t4,t7,t8,UB]
       .linarith only[KG,height,pos,t0,Sr,Ry,V7,t2,t25,tM,t4]
      .linarith only[KG,height,pos,t0,Sr,VG,Ry,tC,t26,t27,zz1]
     .linarith only[height,t1,VG,t2,t26,t4,UB]
    .linarith only[VG,t27,t4,UB]
  .obtain XH|XH:=XH
   .obtain t26|t26:=t26
    .obtain tC|tC|tC:=tC
     .linarith only[KG,pos,t0,Sr,VG,V7,tC,t2,t26,UB]
     .linarith only[height,XH,tC]
     .linarith only[KG,height,pos,t0,Sr,VG,XH,tC,t2,t25,t4,UB]
    .linarith only[KG,height,pos,t0,Sr,XH,V7,t2,t25,t26,t4]
   .obtain tM|tM|tM|tM:=tM
    .linarith only[KG,height,pos,t0,Sr,VG,XH,V7,t2,t25,tM,t4,UB]
    .linarith only[KG,pos,t0,Sr,VG,XH,V7,t2,tM,UB]
    .linarith only[KG,height,pos,t0,Sr,Ry,t2,t24,t28,tM,t4,t7,t8,t9]
    .linarith only[KG,height,pos,t0,Sr,Ry,V7,t2,t25,tM,t4]
 .obtain t26|t26:=t26
  .obtain tC|tC|tC:=tC
   .linarith only[KG,pos,pr9,pv,Sr,V7,tC,t2,t26,t4]
   .obtain tM|tM|tM|tM:=tM
    .linarith only[KG,height,pos,ps9,pv,Sr,V7,tC,t2,t25,tM,t4]
    .linarith only[KG,pos,ps9,pv,Sr,V7,tC,t2,tM]
    .linarith only[KG,height,pa,pos,pv,t0,Sr,Ry,V7,t24,t25,tM,t4,t7]
    .linarith only[KG,height,pos,pv,Sr,Ry,V7,t2,t25,tM,t4]
   .linarith only[KG,height,pos,ps9,pv,Sr,Ry,tC,t2,t26]
  .obtain tM|tM|tM|tM:=tM
   .linarith only[KG,height,pos,pv,Sr,V7,t2,t25,t26,tM,t4]
   .linarith only[KG,height,pos,pv,Sr,V7,t2,t25,t26,tM,t4]
   .linarith only[KG,height,pa,pos,pv,t0,Sr,Ry,V7,t24,t25,tM,t4,t7]
   .linarith only[KG,height,pos,pv,Sr,Ry,V7,t2,t25,tM,t4]
private theorem Mp (base:AAj i v k r e w g a c x D h) (cur:Ah9 i v k r e w g a c x D h)
 {δ:ℤ} (A03:δ=0 \/(δ=1/\ v=0/\ 3<=a/\ 2-i<=r/\ 2+e-2*i<=r)) (act:0<g ->i<=e) (ASL:g=0 ->20*k+10*w-30*r-60-46*i<=NB) (height:h=32) (pos:0<=NB) (floor:8*k-4*w-34-31*i<=NB):
  635*δ<=Dy4.value i v k r e g c x D+32*NB:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,Sr,Yk,VG⟩:=base
 obtain ⟨Ry,oT,XH,V7,tC,tU,t19,SO,t21,TN,t23,t24,t25,t26,t27⟩:=cur
 have hg:0<g:=OD Ry height
 have gi:=act hg
 suffices answer:635*δ<=1605*r-1605*e-954*g+1403*i-1986*v+636*D+477*c+27*x+32*NB by
  simp only[VY.value,Dy4,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have KG:0<=635*δ-1-(1605*r-1605*e-954*g+1403*i-1986*v+636*D+477*c+27*x+32*NB):=OC hn
 rcases A03 with rfl|⟨rfl,pv,pa,pr9,ps9⟩
 .obtain UB|UB:=lt_or_ge ((r-e)/2) (45:ℤ)
  .obtain tU|tU|tU|tU:=tU
   .linarith only[KG,floor,height,t1,Sr,Yk,VG,Ry,V7,tU,t2,t24,t25,t4,t7,t8,UB]
   .linarith only[KG,floor,height,t1,Sr,Ry,V7,tU,t2,t24,t25,t4,t7,t8]
   .linarith only[KG,height,pos,Sr,Yk,VG,Ry,tU,t2,t24,t4,t7,t8,t9,UB]
   .linarith only[KG,floor,height,t1,Sr,Yk,Ry,V7,tU,t2,t24,t25,t4,t8]
  .obtain XH|XH:=XH
   .linarith only[KG,floor,height,pos,t0,t1,Sr,Yk,Ry,XH,V7,t2,t24,t25,t4,t7,t8]
   .linarith only[KG,height,pos,t0,Sr,Yk,VG,XH,V7,t2,UB]
 .obtain tU|tU|tU|tU:=tU
  .linarith only[KG,floor,height,pa,pos,pv,t0,Sr,Yk,V7,tU,t2,t24,t26,t4,t7,t9]
  .linarith only[KG,height,pa,pos,t0,t1,Sr,Ry,tU,t24,t25,t4,t9]
  .linarith only[KG,height,pa,pos,pv,t0,Sr,Yk,Ry,tU,t24,t4,t7,t9]
  .linarith only[KG,floor,height,pa,pv,Sr,Yk,V7,tU,t2,t24,t26,t4,t9]
theorem OJY (height:h=32):Dy4.GoodP9 32 635 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts act δ A03 NB pos floor ASL
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact Mc base cur A03 act ASL height pos floor
 .exact Md base cur A03 act ASL height pos floor
 .exact Mo base cur A03 act ASL height pos floor
 .exact Mp base cur A03 act ASL height pos floor
end
theorem OSB {x:ℕ->ℚ} {h H y m:ℤ} {db dp τ:ℕ} {NB:ℚ}
 (ac:BK0 x h H y m db dp NB) (po:CLk x h H y m db dp NB τ) (heq:H=128):HRx x db dp NB τ:=by
 have hh:=ac.hh
 have yd:=ac.yd
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,AG2,BfS,dn,AGO,ARd,KX⟩:=
    po.HUW Dy4 32 635 (OJY (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
 simp only[VY.vZ,Dy4] at KX
 have A0N:=Int.cast_le (R:=ℚ).mpr KX
 have K3:=Int.cast_le (R:=ℚ).mpr (show d<= -32 by omega)
 push_cast at A0N K3
 unfold HRx
 have hq:(h:ℚ)=32:=by exact_mod_cast (show h=32 by omega)
 unfold LV at ie ic BfS AGO yd ⊢
 linarith only[ii,iv,ik,ir,ie,ig,ic,A0N,K3,AGO,yd,ARd,BfS,hq]
theorem Rev {x:ℕ->ℚ} {h H y m:ℤ} {db dp τ:ℕ} {NB:ℚ}
 (ac:BK0 x h H y m db dp NB) (po:CLk x h H y m db dp NB τ) (row:(H=128/\ 256<=y/\ y<=8192/\ 5*m<=400+2*y)):up6 x db dp NB τ:=by
 have AwA:A4E x db dp NB τ 32 (((400+2*LV x)/5)):=by
  apply C52 po
  .have UG:=ac.hh
   clear * - row UG
   omega
  .have K6:=ac.mass
   have BNa:=ac.AiD
   have z78:=Int.cast_le (R:=ℚ).mpr (show 5*m<=400+2*y by clear * - K6 BNa row;omega)
   push_cast at z78
   linarith only[z78,ac.yd]
 have L5:=SDG ac row
 have Bhk:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,uhy⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,AG2,dn,AGO,KX⟩:=ac.vZ uyP (RfM (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
 simp only[VY.vZ,uyP] at KX
 have O7:=Int.cast_le (R:=ℚ).mpr KX
 have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -32 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 256<=y by omega)
 have high:=Int.cast_le (R:=ℚ).mpr (show y<=8192 by omega)
 have MO:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at O7 ds low MO high
 right;right;right;right;right;right;right;right;left;refine ⟨AwA,?_⟩;refine ⟨?_,?_⟩
 .unfold HRd
  rcases ac.Odq hh yh with ⟨lo,Kw⟩|⟨nl,nu,Kw⟩|⟨nl,nu,Kw⟩|⟨nl,nu,Kw⟩|⟨nl,Kw⟩
  .left
   refine ⟨?_,Odr ac ⟨hh,yl,yh,uhy⟩ Kw⟩
   have lo:=Int.cast_le (R:=ℚ).mpr lo
   push_cast at lo
   linarith only[yd,lo]
  .right;left;refine ⟨?_,?_,?_⟩
   .have nl:=Int.cast_le (R:=ℚ).mpr nl
    push_cast at nl
    linarith only[yd,nl]
   .have nu:=Int.cast_le (R:=ℚ).mpr nu
    push_cast at nu
    linarith only[yd,nu]
   .exact Ods ac ⟨hh,yl,yh,uhy⟩ Kw
  .right;right;left;refine ⟨?_,?_,?_⟩
   .have nl:=Int.cast_le (R:=ℚ).mpr nl
    push_cast at nl
    linarith only[yd,nl]
   .have nu:=Int.cast_le (R:=ℚ).mpr nu
    push_cast at nu
    linarith only[yd,nu]
   .exact Odt ac ⟨hh,yl,yh,uhy⟩ Kw
  .right;right;right;left;refine ⟨?_,?_,?_⟩
   .have nl:=Int.cast_le (R:=ℚ).mpr nl
    push_cast at nl
    linarith only[yd,nl]
   .have nu:=Int.cast_le (R:=ℚ).mpr nu
    push_cast at nu
    linarith only[yd,nu]
   .exact Odu ac ⟨hh,yl,yh,uhy⟩ Kw
  .right;right;right;right;refine ⟨?_,?_⟩
   .have nl:=Int.cast_le (R:=ℚ).mpr nl
    push_cast at nl
    linarith only[yd,nl]
   .exact OUN ac po hh Kw
 refine ⟨?_,?_⟩
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,AG2,dn,AGO,ARd,KX⟩:=ac.BHA D0r 144 (OUu (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,D0r] at KX
  have K4:=Int.cast_le (R:=ℚ).mpr KX
  have K3:=Int.cast_le (R:=ℚ).mpr (show d<= -32 by omega)
  push_cast at K4 K3
  linarith only[ii,iv,ik,ir,ie,ig,ic,K4,K3,AGO,MO,yd,ARd]
 refine ⟨L5,?_⟩;refine ⟨?_,?_,?_⟩
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,AG2,dn,AGO,ARd,KX⟩:=
    ac.BHA uyB 1 (Reb (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,uyB] at KX
  have A8S:=Int.cast_le (R:=ℚ).mpr KX
  have K5:=Int.cast_le (R:=ℚ).mpr (show d<= -32 by omega)
  push_cast at A8S K5
  unfold LV at ie ic AGO yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,A8S,K5,AGO,MO,yd,ARd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,AG2,dn,AGO,ARd,KX⟩:=
    ac.BHA uvo 9 (Mxf (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,uvo] at KX
  have A8S:=Int.cast_le (R:=ℚ).mpr KX
  have K5:=Int.cast_le (R:=ℚ).mpr (show d<= -32 by omega)
  push_cast at A8S K5
  unfold LV at ie ic AGO yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,A8S,K5,AGO,MO,yd,ARd]
 refine ⟨⟨by linarith only[low,yd],by linarith only[high,yd],?_,?_,?_,?_,?_⟩,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,O7,ds,AGO,MO,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,AG2,dn,AGO,KX⟩:=ac.vZ uxq (Rix (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,uxq] at KX
  have O7:=Int.cast_le (R:=ℚ).mpr KX
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -32 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 256<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=8192 by omega)
  have MO:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at O7 ds low MO high
  linarith only[ii,iv,ik,ir,ie,ig,ic,O7,ds,AGO,MO,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,AG2,dn,AGO,KX⟩:=ac.vZ uvI (Mtn (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,uvI] at KX
  have O7:=Int.cast_le (R:=ℚ).mpr KX
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -32 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 256<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=8192 by omega)
  have MO:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at O7 ds low MO high
  linarith only[ii,iv,ik,ir,ie,ig,ic,O7,ds,AGO,MO,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,AG2,dn,AGO,KX⟩:=ac.vZ uvJ (Mto (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,uvJ] at KX
  have O7:=Int.cast_le (R:=ℚ).mpr KX
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -32 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 256<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=8192 by omega)
  have MO:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at O7 ds low MO high
  linarith only[ii,iv,ik,ir,ie,ig,ic,O7,ds,AGO,MO,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,AG2,dn,AGO,KX⟩:=ac.vZ uvK (Mtp (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,uvK] at KX
  have O7:=Int.cast_le (R:=ℚ).mpr KX
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -32 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 256<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=8192 by omega)
  have MO:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at O7 ds low MO high
  linarith only[ii,iv,ik,ir,ie,ig,ic,O7,ds,AGO,MO,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,AG2,dn,AGO,ARd,KX⟩:=
    ac.BHA uyY 1 (Rez (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,uyY] at KX
  have K7:=Int.cast_le (R:=ℚ).mpr KX
  have K9:=Int.cast_le (R:=ℚ).mpr (show d<= -32 by omega)
  push_cast at K7 K9
  linarith only[ii,iv,ik,ir,ie,ig,ic,K7,K9,AGO,MO,yd,ARd]
theorem Rew {x:ℕ->ℚ} {h H y m:ℤ} {db dp τ:ℕ} {NB:ℚ}
 (ac:BK0 x h H y m db dp NB) (po:CLk x h H y m db dp NB τ) (row:(H=128/\ 8448<=y)):up6 x db dp NB τ:=by
 have AwA:A4E x db dp NB τ 32 (LV x):=by
  apply C52 po
  .have UG:=ac.hh
   clear * - row UG
   omega
  .have K6:=ac.mass
   have BNa:=ac.AiD
   have z78:=Int.cast_le (R:=ℚ).mpr (show m<=y by clear * - K6 BNa row;omega)
   push_cast at z78
   linarith only[z78,ac.yd]
 have Bhk:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,AG2,dn,AGO,KX⟩:=ac.vZ uyQ (RfN (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
 simp only[VY.vZ,uyQ] at KX
 have O7:=Int.cast_le (R:=ℚ).mpr KX
 have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -32 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 8448<=y by omega)
 have MO:=Int.cast_le (R:=ℚ).mpr mass
 push_cast at O7 ds low MO
 right;right;right;right;right;right;right;right;right;left;refine ⟨AwA,?_⟩;refine ⟨?_,?_⟩
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,AG2,dn,AGO,ARd,KX⟩:=ac.BHA D03 0 (OU6 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,D03] at KX
  have K8:=Int.cast_le (R:=ℚ).mpr KX
  have Kj:=Int.cast_le (R:=ℚ).mpr (show d<= -32 by omega)
  push_cast at K8 Kj
  linarith only[ii,iv,ik,ir,ie,ig,ic,K8,Kj,AGO,yd,ARd,MO]
 refine ⟨?_,?_⟩
 .unfold HRe
  by_cases Yw:10240<=y
  .left
   refine ⟨?_,OSB ac po hh⟩
   have Yw:=Int.cast_le (R:=ℚ).mpr Yw
   push_cast at Yw
   linarith only[yd,Yw]
  right
  have Kw:=po.shape hh yl (by omega)
  by_cases mid:9472<=y
  .left
   refine ⟨?_,OUO ac po hh Kw⟩
   have mid:=Int.cast_le (R:=ℚ).mpr mid
   push_cast at mid
   linarith only[yd,mid]
  .right
   refine ⟨?_,OUP ac po hh Kw⟩
   linarith only[yd,po.step hh yl]
 refine ⟨?_,?_⟩
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,AG2,dn,AGO,ARd,KX⟩:=ac.BHA D0s 1423 (OUv (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,D0s] at KX
  have K4:=Int.cast_le (R:=ℚ).mpr KX
  have K3:=Int.cast_le (R:=ℚ).mpr (show d<= -32 by omega)
  push_cast at K4 K3
  linarith only[ii,iv,ik,ir,ie,ig,ic,K4,K3,AGO,MO,yd,ARd]
 refine ⟨?_,?_⟩
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,AG2,dn,AGO,ARd,KX⟩:=
    ac.BHA uvo 9 (Mxf (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,uvo] at KX
  have A8S:=Int.cast_le (R:=ℚ).mpr KX
  have K5:=Int.cast_le (R:=ℚ).mpr (show d<= -32 by omega)
  push_cast at A8S K5
  unfold LV at ie ic AGO yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,A8S,K5,AGO,MO,yd,ARd]
 refine ⟨⟨by linarith only[low,yd],?_,?_,?_,?_,?_⟩,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,O7,ds,AGO,MO,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,AG2,dn,AGO,KX⟩:=ac.vZ uvI (Mtn (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,uvI] at KX
  have O7:=Int.cast_le (R:=ℚ).mpr KX
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -32 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 8448<=y by omega)
  have MO:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at O7 ds low MO
  linarith only[ii,iv,ik,ir,ie,ig,ic,O7,ds,AGO,MO,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,AG2,dn,AGO,KX⟩:=ac.vZ uxr (Riy (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,uxr] at KX
  have O7:=Int.cast_le (R:=ℚ).mpr KX
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -32 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 8448<=y by omega)
  have MO:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at O7 ds low MO
  linarith only[ii,iv,ik,ir,ie,ig,ic,O7,ds,AGO,MO,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,AG2,dn,AGO,KX⟩:=ac.vZ uvJ (Mto (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,uvJ] at KX
  have O7:=Int.cast_le (R:=ℚ).mpr KX
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -32 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 8448<=y by omega)
  have MO:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at O7 ds low MO
  linarith only[ii,iv,ik,ir,ie,ig,ic,O7,ds,AGO,MO,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,AG2,dn,AGO,KX⟩:=ac.vZ uvK (Mtp (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,uvK] at KX
  have O7:=Int.cast_le (R:=ℚ).mpr KX
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -32 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 8448<=y by omega)
  have MO:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at O7 ds low MO
  linarith only[ii,iv,ik,ir,ie,ig,ic,O7,ds,AGO,MO,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,AG2,dn,AGO,ARd,KX⟩:=
    ac.BHA uyZ 3 (SBO (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,uyZ] at KX
  have K7:=Int.cast_le (R:=ℚ).mpr KX
  have K9:=Int.cast_le (R:=ℚ).mpr (show d<= -32 by omega)
  push_cast at K7 K9
  linarith only[ii,iv,ik,ir,ie,ig,ic,K7,K9,AGO,MO,yd,ARd]
set_option maxHeartbeats 7300000
section
def DzD:VY:=⟨0,1583,-1583,-954,1366,-1992,636,1980,477,98⟩
variable {i v k r e w g a c x D h NB:ℤ}
private theorem Po (base:AAj i v k r e w g a c x D h) (cur:Ah5 i v k r e w g a c x D h)
 (act:0<g ->i<=e) (ASL:g=0 ->20*k+10*w-30*r-60-46*i<=NB) (height:h=64) (pos:0<=NB) (floor:8*k-4*w-34-31*i<=NB):
  0<=DzD.value i v k r e g c x D+13*NB:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,Sr,Yk,VG⟩:=base
 obtain ⟨Ry,oT,XH,V7,tC,tU,t19,SO,t21,TN⟩:=cur
 have hg:¬0<g:=OD Ry height
 have K2:=ASL (OC Ry)
 suffices answer:0<=1583*r-1583*e-954*g+1366*i-1992*v+636*D+477*c+98*x+13*NB by
  simp only[VY.value,DzD,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have KG:0<=-1-(1583*r-1583*e-954*g+1366*i-1992*v+636*D+477*c+98*x+13*NB):=OC hn
 obtain UB|UB:=lt_or_ge ((r-e)/2) (0:ℤ)
 .linarith only[VG,t4,t5,UB]
 .obtain zz1|zz1:=lt_or_ge ((r-e)/2) (1:ℤ)
  .obtain V7|V7:=V7
   .obtain XH|XH:=XH
    .obtain TN|TN|TN:=TN
     .linarith only[KG,pos,t0,Sr,VG,Ry,V7,TN,t9,UB]
     .linarith only[height,t1,VG,XH,t2,TN,t4,t6,zz1]
     .obtain SO|SO|SO|SO:=SO
      .linarith only[KG,pos,t0,Sr,VG,Ry,V7,SO,t9,UB]
      .linarith only[height,SO,TN]
      .linarith only[KG,height,t0,Sr,Yk,VG,Ry,oT,V7,SO,t4,t9,K2,UB]
      .obtain t19|t19|t19|t19:=t19
       .linarith only[VG,t19,t4,zz1]
       .linarith only[KG,height,t0,Yk,VG,Ry,oT,V7,t19,SO,TN,t9,K2,UB]
       .linarith only[KG,height,Yk,VG,Ry,oT,V7,t19,SO,TN,t4,t9,K2,UB]
       .linarith only[KG,height,t0,Yk,VG,Ry,V7,t19,SO,TN,t4,t9,K2,UB]
    .obtain TN|TN|TN:=TN
     .linarith only[KG,pos,t0,Sr,VG,Ry,V7,TN,t9,UB]
     .linarith only[height,VG,XH,TN,t4,zz1]
     .obtain SO|SO|SO|SO:=SO
      .linarith only[KG,pos,t0,Sr,VG,Ry,V7,SO,t9,UB]
      .linarith only[height,SO,TN]
      .linarith only[KG,height,t0,Sr,Yk,VG,Ry,oT,V7,SO,t4,t9,K2,UB]
      .obtain t19|t19|t19|t19:=t19
       .linarith only[VG,t19,t4,zz1]
       .linarith only[KG,height,t0,Yk,VG,Ry,oT,V7,t19,SO,TN,t9,K2,UB]
       .linarith only[KG,height,Yk,VG,Ry,oT,V7,t19,SO,TN,t4,t9,K2,UB]
       .linarith only[KG,height,t0,Yk,VG,Ry,V7,t19,SO,TN,t4,t9,K2,UB]
   .linarith only[VG,V7,t4,zz1]
  .obtain XH|XH:=XH
   .obtain TN|TN|TN:=TN
    .linarith only[KG,pos,t0,Sr,VG,Ry,t2,TN,t9,zz1]
    .linarith only[KG,height,pos,t1,Sr,Yk,Ry,XH,t2,TN,t4,t7,t9]
    .obtain SO|SO|SO|SO:=SO
     .linarith only[KG,height,t0,Sr,VG,Ry,t2,SO,TN,t4,t6,t9,K2,zz1]
     .linarith only[height,SO,TN]
     .linarith only[KG,height,t0,Sr,Yk,VG,Ry,oT,t2,SO,t4,t9,K2,zz1]
     .linarith only[KG,height,t0,Yk,VG,Ry,oT,t2,SO,TN,t4,t9,K2,zz1]
   .obtain TN|TN|TN:=TN
    .linarith only[KG,pos,t0,Sr,VG,Ry,t2,TN,t9,zz1]
    .linarith only[KG,height,pos,t0,Sr,Yk,Ry,XH,t2,TN,t4,t9]
    .obtain SO|SO|SO|SO:=SO
     .linarith only[KG,pos,t0,Sr,VG,Ry,t2,SO,t9,zz1]
     .linarith only[KG,height,pos,t0,Sr,Yk,Ry,XH,t2,SO,t4,t9]
     .linarith only[KG,height,t0,Sr,Yk,VG,Ry,oT,t2,SO,t4,t9,K2,zz1]
     .linarith only[KG,height,t0,Yk,VG,Ry,oT,t2,SO,TN,t4,t9,K2,zz1]
private theorem Pq (base:AAj i v k r e w g a c x D h) (cur:Aix i v k r e w g a c x D h)
 (act:0<g ->i<=e) (ASL:g=0 ->20*k+10*w-30*r-60-46*i<=NB) (height:h=64) (pos:0<=NB) (floor:8*k-4*w-34-31*i<=NB):
  0<=DzD.value i v k r e g c x D+13*NB:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,Sr,Yk,VG⟩:=base
 obtain ⟨Ry,oT,XH,V7,tC,tU,t19,SO,t21,TN,t23,t24,t25,t26,t27,t28⟩:=cur
 have hg:0<g:=OD Ry height
 have gi:=act hg
 suffices answer:0<=1583*r-1583*e-954*g+1366*i-1992*v+636*D+1980*e+477*c+98*x+13*NB by
  simp only[VY.value,DzD,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have KG:0<=-1-(1583*r-1583*e-954*g+1366*i-1992*v+636*D+1980*e+477*c+98*x+13*NB):=OC hn
 linarith only[KG,height,pos,t0,Sr,Yk,Ry,t2,t24,t3,t9]
private theorem Py (base:AAj i v k r e w g a c x D h) (cur:Ah6 i v k r e w g a c x D h)
 (act:0<g ->i<=e) (ASL:g=0 ->20*k+10*w-30*r-60-46*i<=NB) (height:h=64) (pos:0<=NB) (floor:8*k-4*w-34-31*i<=NB):
  0<=DzD.value i v k r e g c x D+13*NB:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,Sr,Yk,VG⟩:=base
 obtain ⟨Ry,oT,XH,V7,tC,tU,t19,SO,t21,TN,t23,t24,t25,t26,t27,t28,t29,tM⟩:=cur
 have hg:0<g:=OD Ry height
 have gi:=act hg
 suffices answer:0<=1583*r-1583*e-954*g+1366*i-1992*v+636*D+1980*e+477*c+98*x+13*NB by
  simp only[VY.value,DzD,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have KG:0<=-1-(1583*r-1583*e-954*g+1366*i-1992*v+636*D+1980*e+477*c+98*x+13*NB):=OC hn
 obtain t27|t27:=t27
 .obtain tC|tC|tC:=tC
  .linarith only[KG,gi,pos,t0,Sr,V7,tC,t25,t27,t5]
  .obtain tM|tM|tM|tM:=tM
   .linarith only[height,tC,tM]
   .linarith only[KG,pos,t0,Sr,oT,tC,t27,tM,t5,t9]
   .linarith only[KG,height,pos,t0,Sr,Ry,oT,V7,t2,t24,t28,tM,t7,t8]
   .linarith only[KG,gi,height,pos,t0,Sr,Ry,t25,t27,tM,t9]
  .linarith only[KG,height,pos,t0,Sr,Ry,oT,tC,t25,t27,t5]
 .obtain tC|tC|tC:=tC
  .linarith only[KG,pos,t0,Sr,oT,V7,tC,t2,t25,t27]
  .obtain tM|tM|tM|tM:=tM
   .linarith only[height,tC,tM]
   .linarith only[KG,pos,t0,Sr,oT,V7,tC,t2,t27,tM]
   .linarith only[KG,height,pos,t0,Sr,Ry,oT,V7,t2,t24,t28,tM,t7,t8]
   .linarith only[KG,height,pos,t0,Sr,Ry,oT,t2,t25,tM,t9]
  .linarith only[KG,height,pos,t0,Sr,Ry,oT,tC,t2,t25,t27]
private theorem Q0 (base:AAj i v k r e w g a c x D h) (cur:Ah9 i v k r e w g a c x D h)
 (act:0<g ->i<=e) (ASL:g=0 ->20*k+10*w-30*r-60-46*i<=NB) (height:h=64) (pos:0<=NB) (floor:8*k-4*w-34-31*i<=NB):
  0<=DzD.value i v k r e g c x D+13*NB:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,Sr,Yk,VG⟩:=base
 obtain ⟨Ry,oT,XH,V7,tC,tU,t19,SO,t21,TN,t23,t24,t25,t26,t27⟩:=cur
 have hg:0<g:=OD Ry height
 have gi:=act hg
 suffices answer:0<=1583*r-1583*e-954*g+1366*i-1992*v+636*D+1980*e+477*c+98*x+13*NB by
  simp only[VY.value,DzD,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have KG:0<=-1-(1583*r-1583*e-954*g+1366*i-1992*v+636*D+1980*e+477*c+98*x+13*NB):=OC hn
 obtain UB|UB:=lt_or_ge ((r-e)/2) (90:ℤ)
 .obtain zz1|zz1:=lt_or_ge ((r-e)/2) (89:ℤ)
  .obtain tU|tU|tU|tU:=tU
   .linarith only[KG,floor,height,t0,t1,Sr,Yk,VG,Ry,V7,tU,t2,t24,t25,t3,t4,t7,t8,UB]
   .linarith only[KG,height,pos,t0,t1,Sr,Ry,V7,tU,t24,t25,t3,t8]
   .linarith only[height,t1,VG,Ry,tU,t2,t24,t4,t7,t8,zz1]
   .linarith only[KG,floor,height,t0,t1,Sr,Yk,Ry,V7,tU,t24,t25,t3,t8]
  .obtain zz2|zz2:=lt_or_ge i (1:ℤ)
   .obtain tU|tU|tU|tU:=tU
    .linarith only[height,t1,VG,tU,t24,t25,t4,t8,UB,zz2]
    .linarith only[KG,height,pos,t0,t1,Sr,Ry,V7,tU,t24,t25,t3,t8]
    .linarith only[height,t1,VG,Ry,tU,t24,t4,t7,t8,UB,zz2]
    .linarith only[KG,floor,height,t0,Sr,Yk,VG,V7,tU,t2,t24,t25,t3,t8,zz1]
   .obtain XH|XH:=XH
    .linarith only[height,t1,VG,XH,t2,t24,t26,t4,t8,UB]
    .linarith only[KG,gi,height,pos,Sr,Yk,VG,XH,V7,t2,zz1,zz2]
 .obtain XH|XH:=XH
  .linarith only[KG,height,pos,t0,t1,Sr,Yk,oT,XH,V7,t24,t25,t8]
  .linarith only[KG,height,pos,t0,Sr,Yk,VG,oT,XH,V7,t2,UB]
theorem OJx (height:h=64):DzD.GoodG9 13 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts act NB pos floor ASL
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact Po base cur act ASL height pos floor
 .exact Pq base cur act ASL height pos floor
 .exact Py base cur act ASL height pos floor
 .exact Q0 base cur act ASL height pos floor
end
theorem Odv {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {NB:ℚ}
 (ac:BK0 x h H y m db dp NB) (row:(H=256/\ 512<=y/\ y<=3584/\ 3*m<=0+1*y)):GR6 x db dp NB:=by
 have heq:=row.1
 have hh:=ac.hh
 have yd:=ac.yd
 have MO:=Int.cast_le (R:=ℚ).mpr (row.2.2.2)
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,AG2,BfS,dn,AGO,ARd,KX⟩:=
    ac.EIv DzD 13 (OJx (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
 simp only[VY.vZ,DzD] at KX
 have A0N:=Int.cast_le (R:=ℚ).mpr KX
 have K3:=Int.cast_le (R:=ℚ).mpr (show d<= -64 by omega)
 push_cast at A0N K3 MO
 unfold GR6
 have hq:(h:ℚ)=64:=by exact_mod_cast (show h=64 by omega)
 unfold LV at ie ic BfS AGO yd ⊢
 linarith only[ii,iv,ik,ir,ie,ig,ic,A0N,K3,AGO,MO,yd,ARd,BfS,hq]
theorem Ree {x:ℕ->ℚ} {h H y m:ℤ} {db dp τ:ℕ} {NB:ℚ}
 (ac:BK0 x h H y m db dp NB) (po:CLk x h H y m db dp NB τ) (row:(H=256/\ 512<=y/\ y<=3584/\ 3*m<=0+1*y)):up6 x db dp NB τ:=by
 have AwA:A4E x db dp NB τ 64 ((LV x/3)):=by
  apply C52 po
  .have UG:=ac.hh
   clear * - row UG
   omega
  .have K6:=ac.mass
   have BNa:=ac.AiD
   have z78:=Int.cast_le (R:=ℚ).mpr (show 3*m<=y by clear * - K6 BNa row;omega)
   push_cast at z78
   linarith only[z78,ac.yd]
 have EYs:=Odv ac row
 have L5:=SC6 ac row
 have Bhk:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,uhy⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,AG2,dn,AGO,KX⟩:=ac.vZ uyE (RfA (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
 simp only[VY.vZ,uyE] at KX
 have O7:=Int.cast_le (R:=ℚ).mpr KX
 have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -64 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 512<=y by omega)
 have high:=Int.cast_le (R:=ℚ).mpr (show y<=3584 by omega)
 have MO:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at O7 ds low MO high
 right;right;right;right;right;right;right;right;right;right;left;refine ⟨AwA,?_⟩;refine ⟨EYs,?_,?_⟩
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,AG2,dn,AGO,ARd,KX⟩:=ac.BHA D0t 141 (OUw (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,D0t] at KX
  have K4:=Int.cast_le (R:=ℚ).mpr KX
  have K3:=Int.cast_le (R:=ℚ).mpr (show d<= -64 by omega)
  push_cast at K4 K3
  linarith only[ii,iv,ik,ir,ie,ig,ic,K4,K3,AGO,MO,yd,ARd]
 refine ⟨L5,?_⟩;refine ⟨?_,?_,?_⟩
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,AG2,dn,AGO,ARd,KX⟩:=
    ac.BHA ux8 0 (Rdb (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,ux8] at KX
  have A8S:=Int.cast_le (R:=ℚ).mpr KX
  have K5:=Int.cast_le (R:=ℚ).mpr (show d<= -64 by omega)
  push_cast at A8S K5
  unfold LV at ie ic AGO yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,A8S,K5,AGO,MO,yd,ARd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,AG2,dn,AGO,ARd,KX⟩:=
    ac.BHA uvm 34 (Mxd (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,uvm] at KX
  have A8S:=Int.cast_le (R:=ℚ).mpr KX
  have K5:=Int.cast_le (R:=ℚ).mpr (show d<= -64 by omega)
  push_cast at A8S K5
  unfold LV at ie ic AGO yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,A8S,K5,AGO,MO,yd,ARd]
 refine ⟨⟨by linarith only[low,yd],by linarith only[high,yd],?_,?_,?_⟩,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,O7,ds,AGO,MO,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,AG2,dn,AGO,KX⟩:=ac.vZ uxg (Rim (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,uxg] at KX
  have O7:=Int.cast_le (R:=ℚ).mpr KX
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -64 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 512<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=3584 by omega)
  have MO:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at O7 ds low MO high
  linarith only[ii,iv,ik,ir,ie,ig,ic,O7,ds,AGO,MO,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,AG2,dn,AGO,KX⟩:=ac.vZ uxh (Rin (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,uxh] at KX
  have O7:=Int.cast_le (R:=ℚ).mpr KX
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -64 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 512<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=3584 by omega)
  have MO:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at O7 ds low MO high
  linarith only[ii,iv,ik,ir,ie,ig,ic,O7,ds,AGO,MO,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,AG2,dn,AGO,ARd,KX⟩:=
    ac.BHA uyR 1 (RfO (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,uyR] at KX
  have K7:=Int.cast_le (R:=ℚ).mpr KX
  have K9:=Int.cast_le (R:=ℚ).mpr (show d<= -64 by omega)
  push_cast at K7 K9
  linarith only[ii,iv,ik,ir,ie,ig,ic,K7,K9,AGO,MO,yd,ARd]
section
def DzE:VY:=⟨0,1273,-1273,-762,1136,-1556,508,0,381,85⟩
variable {i v k r e w g a c x D h NB:ℤ}
private theorem Q1 (base:AAj i v k r e w g a c x D h) (cur:Ah5 i v k r e w g a c x D h)
 (act:0<g ->i<=e) (ASL:g=0 ->20*k+10*w-30*r-60-46*i<=NB) (height:h=64) (pos:0<=NB) (floor:8*k-4*w-34-31*i<=NB):
  0<=DzE.value i v k r e g c x D+9*NB:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,Sr,Yk,VG⟩:=base
 obtain ⟨Ry,oT,XH,V7,tC,tU,t19,SO,t21,TN⟩:=cur
 have hg:¬0<g:=OD Ry height
 have K2:=ASL (OC Ry)
 suffices answer:0<=1273*r-1273*e-762*g+1136*i-1556*v+508*D+381*c+85*x+9*NB by
  simp only[VY.value,DzE,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have KG:0<=-1-(1273*r-1273*e-762*g+1136*i-1556*v+508*D+381*c+85*x+9*NB):=OC hn
 obtain UB|UB:=lt_or_ge ((r-e)/2) (0:ℤ)
 .linarith only[VG,t4,t5,UB]
 .obtain zz1|zz1:=lt_or_ge ((r-e)/2) (1:ℤ)
  .obtain V7|V7:=V7
   .obtain XH|XH:=XH
    .obtain TN|TN|TN:=TN
     .linarith only[KG,pos,t0,Sr,VG,Ry,V7,TN,t9,UB]
     .linarith only[height,t1,VG,XH,t2,TN,t4,t6,zz1]
     .obtain SO|SO|SO|SO:=SO
      .linarith only[KG,pos,t0,Sr,VG,Ry,V7,SO,t9,UB]
      .linarith only[height,SO,TN]
      .linarith only[KG,height,t0,Sr,Yk,VG,Ry,oT,V7,SO,t4,t9,K2,UB]
      .linarith only[KG,height,t0,Yk,VG,Ry,oT,V7,SO,TN,t4,t9,K2,UB]
    .obtain TN|TN|TN:=TN
     .linarith only[KG,pos,t0,Sr,VG,Ry,V7,TN,t9,UB]
     .linarith only[height,VG,XH,TN,t4,zz1]
     .obtain SO|SO|SO|SO:=SO
      .linarith only[KG,pos,t0,Sr,VG,Ry,V7,SO,t9,UB]
      .linarith only[height,SO,TN]
      .linarith only[KG,height,t0,Sr,Yk,VG,Ry,oT,V7,SO,t4,t9,K2,UB]
      .linarith only[KG,height,t0,Yk,VG,Ry,oT,V7,SO,TN,t4,t9,K2,UB]
   .linarith only[VG,V7,t4,zz1]
  .obtain XH|XH:=XH
   .obtain TN|TN|TN:=TN
    .linarith only[KG,pos,t0,Sr,VG,Ry,t2,TN,t9,zz1]
    .linarith only[KG,height,pos,t0,Sr,Yk,Ry,XH,t2,TN,t4,t6,t9]
    .obtain SO|SO|SO|SO:=SO
     .linarith only[KG,pos,t0,Sr,VG,Ry,t2,SO,t9,zz1]
     .linarith only[height,SO,TN]
     .linarith only[KG,height,t0,Sr,Yk,VG,Ry,oT,t2,SO,t4,t9,K2,zz1]
     .linarith only[KG,height,t0,Yk,VG,Ry,oT,t2,SO,TN,t4,t9,K2,zz1]
   .obtain TN|TN|TN:=TN
    .linarith only[KG,pos,t0,Sr,VG,Ry,t2,TN,t9,zz1]
    .linarith only[KG,height,t0,Sr,Yk,Ry,XH,t2,TN,t4,t6,t9,K2]
    .obtain SO|SO|SO|SO:=SO
     .linarith only[KG,pos,t0,Sr,VG,Ry,t2,SO,t9,zz1]
     .linarith only[height,SO,TN]
     .linarith only[KG,height,t0,Sr,Yk,VG,Ry,oT,t2,SO,t4,t9,K2,zz1]
     .linarith only[KG,height,t0,Yk,VG,Ry,oT,t2,SO,TN,t4,t9,K2,zz1]
private theorem Q3 (base:AAj i v k r e w g a c x D h) (cur:Aix i v k r e w g a c x D h)
 (act:0<g ->i<=e) (ASL:g=0 ->20*k+10*w-30*r-60-46*i<=NB) (height:h=64) (pos:0<=NB) (floor:8*k-4*w-34-31*i<=NB):
  0<=DzE.value i v k r e g c x D+9*NB:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,Sr,Yk,VG⟩:=base
 obtain ⟨Ry,oT,XH,V7,tC,tU,t19,SO,t21,TN,t23,t24,t25,t26,t27,t28⟩:=cur
 have hg:0<g:=OD Ry height
 have gi:=act hg
 suffices answer:0<=1273*r-1273*e-762*g+1136*i-1556*v+508*D+381*c+85*x+9*NB by
  simp only[VY.value,DzE,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have KG:0<=-1-(1273*r-1273*e-762*g+1136*i-1556*v+508*D+381*c+85*x+9*NB):=OC hn
 linarith only[KG,height,pos,t0,Sr,Yk,Ry,t2,t24,t4,t9]
private theorem Q4 (base:AAj i v k r e w g a c x D h) (cur:Ah6 i v k r e w g a c x D h)
 (act:0<g ->i<=e) (ASL:g=0 ->20*k+10*w-30*r-60-46*i<=NB) (height:h=64) (pos:0<=NB) (floor:8*k-4*w-34-31*i<=NB):
  0<=DzE.value i v k r e g c x D+9*NB:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,Sr,Yk,VG⟩:=base
 obtain ⟨Ry,oT,XH,V7,tC,tU,t19,SO,t21,TN,t23,t24,t25,t26,t27,t28,t29,tM⟩:=cur
 have hg:0<g:=OD Ry height
 have gi:=act hg
 suffices answer:0<=1273*r-1273*e-762*g+1136*i-1556*v+508*D+381*c+85*x+9*NB by
  simp only[VY.value,DzE,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have KG:0<=-1-(1273*r-1273*e-762*g+1136*i-1556*v+508*D+381*c+85*x+9*NB):=OC hn
 obtain UB|UB:=lt_or_ge ((r-e)/2) (0:ℤ)
 .linarith only[VG,t4,t5,UB]
 .obtain zz1|zz1:=lt_or_ge ((r-e)/2) (1:ℤ)
  .obtain t26|t26:=t26
   .obtain t27|t27:=t27
    .obtain tC|tC|tC:=tC
     .linarith only[KG,pos,t0,Sr,VG,V7,tC,t26,t27,UB]
     .obtain tM|tM|tM|tM:=tM
      .linarith only[height,tC,tM]
      .linarith only[KG,pos,t0,Sr,VG,tC,t27,tM,t9,UB]
      .linarith only[height,t1,VG,Ry,t2,t24,tM,t4,t6,t8,zz1]
      .linarith only[height,t1,VG,Ry,t2,tM,t4,zz1]
     .linarith only[KG,height,pos,t0,Sr,VG,Ry,tC,t25,t27,t4,UB]
    .linarith only[VG,t27,t4,zz1]
   .linarith only[height,t1,VG,t2,t26,t4,zz1]
  .obtain t26|t26:=t26
   .obtain tC|tC|tC:=tC
    .linarith only[KG,pos,t0,Sr,VG,V7,tC,t2,t26,zz1]
    .obtain tM|tM|tM|tM:=tM
     .linarith only[height,tC,tM]
     .linarith only[KG,pos,t0,Sr,VG,tC,t2,tM,t9,zz1]
     .linarith only[KG,height,pos,t0,Sr,Ry,t2,t24,t26,tM,t4,t7,t8,t9]
     .linarith only[KG,height,pos,t0,Sr,Ry,t2,t25,tM,t4,t9]
    .linarith only[KG,height,pos,t0,Sr,VG,Ry,tC,t2,t26,zz1]
   .obtain tM|tM|tM|tM:=tM
    .linarith only[KG,height,pos,t0,Sr,V7,t2,t25,t26,tM,t4]
    .linarith only[KG,height,pos,t0,Sr,V7,t2,t25,t26,tM,t4]
    .linarith only[KG,height,pos,t0,Sr,t2,t24,t25,t26,tM,t4,t7,t8,t9]
    .linarith only[KG,height,pos,t0,Sr,Ry,t2,t25,tM,t4,t9]
private theorem Q6 (base:AAj i v k r e w g a c x D h) (cur:Ah9 i v k r e w g a c x D h)
 (act:0<g ->i<=e) (ASL:g=0 ->20*k+10*w-30*r-60-46*i<=NB) (height:h=64) (pos:0<=NB) (floor:8*k-4*w-34-31*i<=NB):
  0<=DzE.value i v k r e g c x D+9*NB:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,Sr,Yk,VG⟩:=base
 obtain ⟨Ry,oT,XH,V7,tC,tU,t19,SO,t21,TN,t23,t24,t25,t26,t27⟩:=cur
 have hg:0<g:=OD Ry height
 have gi:=act hg
 suffices answer:0<=1273*r-1273*e-762*g+1136*i-1556*v+508*D+381*c+85*x+9*NB by
  simp only[VY.value,DzE,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have KG:0<=-1-(1273*r-1273*e-762*g+1136*i-1556*v+508*D+381*c+85*x+9*NB):=OC hn
 obtain UB|UB:=lt_or_ge ((r-e)/2) (90:ℤ)
 .obtain zz1|zz1:=lt_or_ge i (1:ℤ)
  .obtain tU|tU|tU|tU:=tU
   .linarith only[height,t1,VG,tU,t24,t25,t4,t8,UB,zz1]
   .linarith only[KG,height,pos,t0,t1,Sr,Ry,V7,tU,t24,t25,t4,t8]
   .linarith only[height,t1,VG,Ry,tU,t24,t4,t7,t8,UB,zz1]
   .linarith only[KG,floor,height,t0,Sr,Yk,Ry,V7,tU,t24,t25,t26,t4,t7,t8,t9]
  .obtain zz2|zz2:=lt_or_ge ((r-e)/2) (89:ℤ)
   .obtain tU|tU|tU|tU:=tU
    .linarith only[height,t1,VG,tU,t2,t24,t25,t4,t8,zz2]
    .linarith only[KG,height,pos,t0,t1,Sr,Ry,V7,tU,t24,t25,t4,t8]
    .linarith only[height,t1,VG,Ry,tU,t2,t24,t4,t7,t8,zz2]
    .linarith only[KG,floor,height,t0,Sr,Yk,Ry,V7,tU,t2,t24,t26,t4,t8,zz1]
   .obtain XH|XH:=XH
    .linarith only[height,t1,VG,XH,t2,t24,t25,t4,t8,UB]
    .linarith only[KG,height,pos,Sr,Yk,VG,XH,V7,t2,zz1,zz2]
 .obtain XH|XH:=XH
  .linarith only[KG,height,pos,t0,t1,Sr,Yk,XH,V7,t24,t25,t4,t8]
  .linarith only[KG,height,pos,t0,Sr,Yk,VG,XH,V7,t2,UB]
theorem OJy (height:h=64):DzE.GoodG9 9 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts act NB pos floor ASL
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact Q1 base cur act ASL height pos floor
 .exact Q3 base cur act ASL height pos floor
 .exact Q4 base cur act ASL height pos floor
 .exact Q6 base cur act ASL height pos floor
end
theorem Odw {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {NB:ℚ}
 (ac:BK0 x h H y m db dp NB) (row:(H=256/\ 4096<=y)) (C2T:m<=y):HSH x db dp NB:=by
 have heq:=row.1
 have hh:=ac.hh
 have yd:=ac.yd
 have MO:=Int.cast_le (R:=ℚ).mpr C2T
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,AG2,BfS,dn,AGO,ARd,KX⟩:=
    ac.EIv DzE 9 (OJy (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
 simp only[VY.vZ,DzE] at KX
 have A0N:=Int.cast_le (R:=ℚ).mpr KX
 have K3:=Int.cast_le (R:=ℚ).mpr (show d<= -64 by omega)
 push_cast at A0N K3 MO
 unfold HSH
 have hq:(h:ℚ)=64:=by exact_mod_cast (show h=64 by omega)
 unfold LV at ie ic BfS AGO yd ⊢
 linarith only[ii,iv,ik,ir,ie,ig,ic,A0N,K3,AGO,MO,yd,ARd,BfS,hq]
theorem Reh {x:ℕ->ℚ} {h H y m:ℤ} {db dp τ:ℕ} {NB:ℚ}
 (ac:BK0 x h H y m db dp NB) (po:CLk x h H y m db dp NB τ) (row:(H=256/\ 4096<=y)):up6 x db dp NB τ:=by
 have AwA:A4E x db dp NB τ 64 (LV x):=by
  apply C52 po
  .have UG:=ac.hh
   clear * - row UG
   omega
  .have K6:=ac.mass
   have BNa:=ac.AiD
   have z78:=Int.cast_le (R:=ℚ).mpr (show m<=y by clear * - K6 BNa row;omega)
   push_cast at z78
   linarith only[z78,ac.yd]
 have L5:=SC7 ac row
 have Bhk:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,AG2,dn,AGO,KX⟩:=ac.vZ uyF (RfB (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
 simp only[VY.vZ,uyF] at KX
 have O7:=Int.cast_le (R:=ℚ).mpr KX
 have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -64 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 4096<=y by omega)
 have MO:=Int.cast_le (R:=ℚ).mpr mass
 push_cast at O7 ds low MO
 right;right;right;right;right;right;right;right;right;right;right;left;refine ⟨AwA,?_⟩;refine ⟨?_,?_⟩
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,AG2,dn,AGO,ARd,KX⟩:=ac.BHA D04 0 (OU7 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,D04] at KX
  have K8:=Int.cast_le (R:=ℚ).mpr KX
  have Kj:=Int.cast_le (R:=ℚ).mpr (show d<= -64 by omega)
  push_cast at K8 Kj
  linarith only[ii,iv,ik,ir,ie,ig,ic,K8,Kj,AGO,yd,ARd,MO]
 refine ⟨?_,?_⟩
 .unfold HRa
  rcases ac.OVS hh yl with Yw|limit
  .left
   refine ⟨?_,Odw ac ⟨hh,yl⟩ ac.mass⟩
   have Yw:=Int.cast_le (R:=ℚ).mpr Yw
   push_cast at Yw
   linarith only[yd,Yw]
  .right
   have Kw:=(Int.cast_le (R:=ℚ).mpr limit)
   push_cast at Kw
   obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,AG2,dn,AGO,ARd,KX⟩:=ac.BHA Dz0 141 (OSl (by omega))
   obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
   simp only[VY.vZ,Dz0] at KX
   have K8:=Int.cast_le (R:=ℚ).mpr KX
   have Kj:=Int.cast_le (R:=ℚ).mpr (show d<= -64 by omega)
   push_cast at K8 Kj
   linarith only[ii,iv,ik,ir,ie,ig,ic,K8,Kj,AGO,yd,ARd,Kw]
 refine ⟨L5,?_⟩;refine ⟨?_,?_⟩
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,AG2,dn,AGO,ARd,KX⟩:=
    ac.BHA uvm 34 (Mxd (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,uvm] at KX
  have A8S:=Int.cast_le (R:=ℚ).mpr KX
  have K5:=Int.cast_le (R:=ℚ).mpr (show d<= -64 by omega)
  push_cast at A8S K5
  unfold LV at ie ic AGO yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,A8S,K5,AGO,MO,yd,ARd]
 refine ⟨⟨by linarith only[low,yd],?_,?_⟩,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,O7,ds,AGO,MO,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,AG2,dn,AGO,KX⟩:=ac.vZ uxi (Rip (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,uxi] at KX
  have O7:=Int.cast_le (R:=ℚ).mpr KX
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -64 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 4096<=y by omega)
  have MO:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at O7 ds low MO
  linarith only[ii,iv,ik,ir,ie,ig,ic,O7,ds,AGO,MO,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,AG2,dn,AGO,ARd,KX⟩:=
    ac.BHA uyS 2 (RfP (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=AG2
  simp only[VY.vZ,uyS] at KX
  have K7:=Int.cast_le (R:=ℚ).mpr KX
  have K9:=Int.cast_le (R:=ℚ).mpr (show d<= -64 by omega)
  push_cast at K7 K9
  linarith only[ii,iv,ik,ir,ie,ig,ic,K7,K9,AGO,MO,yd,ARd]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgePart2x70
