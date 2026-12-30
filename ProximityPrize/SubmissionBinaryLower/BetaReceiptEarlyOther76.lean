import ProximityPrize.SubmissionBinaryLower.BetaReceiptDefs76
import ProximityPrize.SubmissionBinaryLower.BetaTapeOne70
import ProximityPrize.SubmissionBinaryLower.BetaTapeSecond70
import ProximityPrize.SubmissionBinaryLower.FarkasCore
local notation "OD" a:arg => (by clear * - a;omega)
local notation "OE" a:arg b:arg => (by clear * - a b;omega)
local notation "OC" => (by clear * - ;omega)
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
noncomputable section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
private abbrev _k:=FQ.E.k
private abbrev _a:=FQ.E.add
private abbrev _s:=FQ.E.sub
private abbrev _m:=FQ.E.mul
private abbrev _g:=FQ.E.neg
private abbrev _l:=FQ.R.le
private abbrev _t:=FQ.R.lt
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
private abbrev AKP:FQ.E:=.v 14
private abbrev AHv:FQ.E:=.v 15
private abbrev AIy:FQ.E:=.v 16
private abbrev AMz:FQ.E:=.v 17
private abbrev ANp:FQ.E:=.v 18
private abbrev AW1:FQ.E:=.v 19
private abbrev KS:FQ.R:=(_l (_k 0) SQ)
private abbrev ME:FQ.R:=(_l (_k 0) QX)
private abbrev Me:FQ.R:=(_l (_k 0) (_s (_k 1) Qh))
private abbrev NH:FQ.R:=(_l (_k 0) UC)
private abbrev Nf:FQ.R:=(_l (_k 0) QN)
private abbrev Nw:FQ.R:=(_l (_k 0) (_g (_s (_s (_s (_m 2 Rw) OB) QN) Os)))
private abbrev Ol:FQ.R:=(_l (_k 0) (_s (_k 1) Os))
private abbrev Oi:FQ.R:=(_l (_k 0) (_a QN (_k 1)))
private abbrev PG:FQ.R:=(_l (_k 0) (_s (_k (-1)) (_a (_s (_a (_a (_a (_a (_s (_a (_a (_m 316136 (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX))) (_m 1470912 QN)) (_m 315511 Os)) (_m 1472734 OX)) (_m 5000 UC)) (_m 1562000 Xr)) (_m 56791 QX)) (_m 224671 SQ)) (_m 1003588 Qh)) (_k 0))))
private abbrev Qi:FQ.R:=(_l (_k 0) (_g Os))
private abbrev RY:FQ.R:=(_t Os (_k 1))
private abbrev Rj:FQ.R:=(_l (_k 0) (_s OX (_m 2 Xw)))
private abbrev Ss:FQ.R:=(_l (_k 0) (_s OB Qh))
private abbrev TJ:FQ.R:=(_l (_k 0) Os)
private abbrev UF:FQ.R:=(_l (_k 0) OB)
private abbrev WE:FQ.R:=(_l (_k 0) ADV)
private abbrev WM:FQ.R:=(_l (_k 0) (_g OX))
private abbrev Tt:FQ.R:=(_l (_k 0) (_s (_s (_s (_m 2 Rw) OB) QN) Os))
private abbrev XA:FQ.R:=(_l (_k 0) (_s (_a (_a OB Os) OK) (_m 2 OX)))
private abbrev Wy:FQ.R:=(_l (_k 0) (_s OX (_k 1)))
private abbrev XV:FQ.R:=(_l (_k 1) Xw)
private abbrev XK:FQ.R:=(_l (_k 0) (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX)))
private abbrev Yy:FQ.R:=(_l (_k 0) (_a (_s UC OX) (_k 2)))
private abbrev ZL:FQ.R:=(_l (_k 0) (_a Xr (_k 1)))
private abbrev Yo:FQ.R:=(_l (_k 0) (_s (_k (-1)) (_a (_s (_a (_a (_a (_s (_s (_a (_m 217832 (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX))) (_m 2257344 QN)) (_m 255312 Os)) (_m 2257169 OX)) (_m 2906816 UC)) (_m 56791 QX)) (_m 224671 SQ)) (_m 1003588 Qh)) (_k 0))))
private abbrev Z8:FQ.R:=(_l (_k 0) (_s (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX)) (_k 1)))
private abbrev lE:FQ.R:=(_l (_k 0) (_g (_a (_s Qh OB) (_m 2 AKP))))
private abbrev lM:FQ.R:=(_l (_k 1) lA)
private abbrev vJ:FQ.R:=(_l (_k 0) (_s (_k (-1)) (_a (_s (_a (_a (_a (_a (_s (_a (_a (_m 316136 (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX))) (_m 1470912 QN)) (_m 315511 Os)) (_m 1472734 OX)) (_m 5000 UC)) (_m 1562000 Xr)) (_m 56791 QX)) (_m 224671 SQ)) (_m 1003588 Qh)) (_k 3014490))))
private abbrev tS:FQ.R:=(_l (_k 0) (_s Rw (_m 2 lA)))
private abbrev _rE:FQ.R:=(_l (_k 0) (_a (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX)) (_k 7)))
private abbrev qW:FQ.R:=(_l (_k 0) Xr)
private abbrev _rG:FQ.R:=(_l (_k 0) (_s Os (_k 1)))
private abbrev _rH:FQ.R:=(_l (_k 1) Rw)
private abbrev yX:FQ.R:=(_l (_k 0) (_g (_s (_s (_a (_a OB Os) OK) (_m 2 OX)) (_m 2 AHv))))
private abbrev _rJ:FQ.R:=(_l (_k 0) OX)
private abbrev _rK:FQ.R:=(_l (_k 0) (_s (_k (-1)) (_a (_s (_a (_a (_a (_s (_s (_a (_m 217832 (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX))) (_m 2257344 QN)) (_m 255312 Os)) (_m 2257169 OX)) (_m 2906816 UC)) (_m 56791 QX)) (_m 224671 SQ)) (_m 1003588 Qh)) (_k 3014490))))
private abbrev _rL:FQ.R:=(_l (_k 0) (_s (_a Xr Rw) (_m 2 lA)))
private abbrev _rM:FQ.R:=(_l (_k 0) (_a (_s (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX)) (_m 4 OB)) (_m 4 QN)))
private abbrev _rN:FQ.R:=(_l (_k 0) (_a (_s Qh OB) (_m 2 AKP)))
private abbrev _rO:FQ.R:=(_t Xr (_k 0))
private abbrev _rP:FQ.R:=(_l (_k 0) (_s (_s (_a (_a OB Os) OK) (_m 2 OX)) (_m 2 AHv)))
private abbrev _rQ:FQ.R:=(_l (_k 0) (_s (_k (-1)) (_a (_s (_a (_a (_a (_s (_s (_a (_m 315536 (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX))) (_m 1475712 QN)) (_m 191351 Os)) (_m 1477322 OX)) (_m 2766709 ADV)) (_m 56791 QX)) (_m 224671 SQ)) (_m 1003588 Qh)) (_k 0))))
private abbrev _rR:FQ.R:=(_l (_k 0) (_a Xr (_s (_a (_a OB Os) OK) (_m 2 OX))))
private abbrev _rS:FQ.R:=(_l (_k 0) (_s (_k (-1)) (_a (_s (_a (_a (_a (_s (_s (_a (_m 315536 (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX))) (_m 1475712 QN)) (_m 193351 Os)) (_m 1493322 OX)) (_m 2782709 ADV)) (_m 56791 QX)) (_m 224671 SQ)) (_m 979588 Qh)) (_k 0))))
private abbrev _rT:FQ.R:=(_l (_k 0) OK)
private abbrev _rU:FQ.R:=(_l (_k 0) (_s (_s (_a (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX)) (_m 4 QN)) (_m 4 OB)) (_m 4 Os)))
private abbrev _rV:FQ.R:=(_l (_k 0) (_g Qh))
private abbrev _rW:FQ.R:=(_l (_k 0) lA)
private abbrev _rX:FQ.R:=(_l (_k 0) (_s (_s (_s (_a (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX)) (_m 3 Os)) OB) (_m 16 OX)) (_m 3 QN)))
private abbrev _rY:FQ.R:=(_l (_k 0) (_a (_s ADV OX) (_k 1)))
private abbrev _rZ:FQ.R:=(_l (_k 1) OX)
private abbrev QH:FQ.R:=(_l (_k 0) (_s (_s (_a (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX)) (_m 5 Os)) (_m 3 OB)) (_m 32 OX)))
private abbrev _r1:FQ.R:=(_l (_k 0) (_s (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX)) OB))
private abbrev _r2:FQ.R:=(_t OK (_k 0))
private abbrev _r3:FQ.R:=(_l (_k 2) AKP)
private abbrev _r4:FQ.R:=(_l (_k 0) (_s (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX)) (_k 16)))
private abbrev _r5:FQ.R:=(_t OK (_k 1))
private abbrev _r6:FQ.R:=(_l (_k 1) OK)
private abbrev _r7:FQ.R:=(_l (_k 0) (_g OB))
private abbrev _r8:FQ.R:=(_t AHv (_k 0))
private abbrev _r9:FQ.R:=(_l (_k 0) (_s (_k (-1)) (_a (_s (_a (_a (_a (_s (_s (_a (_m 217832 (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX))) (_m 2257344 QN)) (_m 255312 Os)) (_m 2257169 OX)) (_m 2906816 UC)) (_m 56791 QX)) (_m 224671 SQ)) (_m 1003588 Qh)) (_k 6226243))))
private abbrev ATd:FQ.R:=(_l (_k 0) Qh)
private abbrev AS8:FQ.R:=(_l (_k 0) (_a (_s (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX)) OB) (_m 3 Os)))
private abbrev ASC:FQ.R:=(_l (_k 0) (_a (_s (_a (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX)) (_m 4 QN)) (_m 4 OB)) (_k 12)))
private abbrev AT5:FQ.R:=(_l (_k 0) (_s (_k (-1)) (_a (_s (_a (_a (_a (_a (_s (_a (_a (_m 316136 (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX))) (_m 1470912 QN)) (_m 315511 Os)) (_m 1472734 OX)) (_m 5000 UC)) (_m 1562000 Xr)) (_m 56791 QX)) (_m 224671 SQ)) (_m 1003588 Qh)) (_k 6291243))))
private abbrev AT6:FQ.R:=(_l (_k 2) (_s (_a (_m 2 OB) (_m 5 OK)) (_m 2 OX)))
private abbrev AW0:FQ.R:=(_l (_k 0) (_s (_a (_a (_a Xr (_s (_a (_a OB Os) OK) (_m 2 OX))) Rw) (_k 1)) (_s (_a Rw (_m 4 OX)) Os)))
private abbrev AX3:FQ.R:=(_l (_k 0) (_a (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX)) (_k 12)))
private abbrev AYJ:FQ.R:=(_l (_k 1) AKP)
private abbrev AVN:FQ.R:=(_l (_k 0) (_s (_g (_a (_s (_a Rw (_m 4 OX)) Os) (_s (_a (_a OB Os) OK) (_m 2 OX)))) (_k 1)))
private abbrev AYK:FQ.R:=(_l (_k 2) Rw)
private abbrev AZI:FQ.R:=(_t OB (_k 1))
private abbrev AWM:FQ.R:=(_l (_k 0) (_s (_s (_s (_k 1) OB) OK) (_m 6 OX)))
private abbrev Adn:FQ.R:=(_l (_k 0) (_s (_a (_a (_a (_m 2 Xr) (_m 2 (_s (_a (_a OB Os) OK) (_m 2 OX)))) (_m 2 Rw)) (_k 3)) (_a (_m 3 OB) (_k 1))))
private abbrev AcO:FQ.R:=(_l (_k 0) (_s (_k (-1)) (_a (_s (_a (_a (_a (_s (_s (_a (_m 315536 (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX))) (_m 1475712 QN)) (_m 191351 Os)) (_m 1477322 OX)) (_m 2766709 ADV)) (_m 56791 QX)) (_m 224671 SQ)) (_m 1003588 Qh)) (_k 3014490))))
private abbrev AX4:FQ.R:=(_t AKP (_k 2))
private abbrev Aae:FQ.R:=(_t Rw (_k 2))
private abbrev Af0:FQ.R:=(_l (_k 1) OB)
private abbrev AeB:FQ.R:=(_l (_k 0) (_s (_g (_a (_a (_a (_m 4 OB) (_m 3 Os)) (_m 4 OK)) (_k 1))) (_k 1)))
private abbrev AYo:FQ.R:=(_l (_k 0) (_s (_g (_s (_a Rw (_m 4 OX)) Os)) (_k 1)))
private abbrev Af2:FQ.R:=(_t AHv (_k 1))
private abbrev AX5:FQ.R:=(_l (_k 0) (_s (_k (-1)) (_a (_s (_a (_a (_a (_s (_s (_a (_m 315536 (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX))) (_m 1475712 QN)) (_m 193351 Os)) (_m 1493322 OX)) (_m 2782709 ADV)) (_m 56791 QX)) (_m 224671 SQ)) (_m 979588 Qh)) (_k 3014490))))
private abbrev Amu:FQ.R:=(_t OX (_k 1))
private abbrev Ar1:FQ.R:=(_l (_k 0) (_s UC OX))
private abbrev Ap0:FQ.R:=(_t Rw (_k 3))
private abbrev Asu:FQ.R:=(_l (_k 0) (_g (_s OB (_k 1))))
private abbrev AtS:FQ.R:=(_l (_k 0) (_s OB (_k 1)))
private abbrev AmQ:FQ.R:=(_l (_k 0) (_g (_s OX (_m 2 Xw))))
private abbrev AVa:FQ.R:=(_l (_k 0) (_s (_a (_a (_a Xr (_s (_a (_a OB Os) OK) (_m 2 OX))) Rw) (_k 1)) (_a (_s (_a Rw (_m 4 OX)) Os) (_s (_a (_a OB Os) OK) (_m 2 OX)))))
private abbrev Apz:FQ.R:=(_t Rw (_k 1))
private abbrev Ast:FQ.R:=(_l (_k 0) (_a (_s (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX)) OB) (_k 11)))
private abbrev Afa:FQ.R:=(_l (_k 0) (_a (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX)) (_k 8)))
private abbrev Aqx:FQ.R:=(_l (_k 0) (_s (_s QN OB) (_k 1)))
private abbrev Aqf:FQ.R:=(_l (_k 3) Xw)
private abbrev AYI:FQ.R:=(_l (_k 0) (_a (_s (_k 1) (_a (_s (_a (_a OB Os) OK) (_m 2 OX)) Rw)) (_m 2 AIy)))
private abbrev Ajq:FQ.R:=(_l (_k 0) (_s (_a (_a (_a (_m 2 Xr) (_m 2 (_s (_a (_a OB Os) OK) (_m 2 OX)))) (_m 2 Rw)) (_k 3)) (_a (_a (_a (_m 4 OB) (_m 3 Os)) (_m 4 OK)) (_k 1))))
private abbrev Abm:FQ.R:=(_l (_k 3) Rw)
private abbrev AlV:FQ.R:=(_l (_k 1) Os)
private abbrev Abn:FQ.R:=(_l (_k 0) (_s OX (_k 5)))
private abbrev AUj:FQ.R:=(_l (_k 0) Rw)
private abbrev AWL:FQ.R:=(_l (_k 3) OB)
private abbrev AMM:FQ.R:=(_l (_k 0) (_a (_a (_s (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX)) (_m 4 OB)) (_m 4 QN)) (_k 12)))
private abbrev AwN:FQ.R:=(_t AKP (_k 1))
private abbrev Axk:FQ.R:=(_l (_k 0) (_s (_k 1) OX))
private abbrev Ay4:FQ.R:=(_l (_k 0) (_s OX (_k 3)))
private abbrev AmR:FQ.R:=(_l (_k 0) (_s (_k (-1)) (_s (_s (_a (_a (_a (_a (_s (_a (_a (_m 316136 (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX))) (_m 1470912 QN)) (_m 315511 Os)) (_m 1472734 OX)) (_m 5000 UC)) (_m 1562000 Xr)) (_m 56791 QX)) (_m 224671 SQ)) (_m 1003588 Qh)) (_k 3936928))))
private abbrev AXd:FQ.R:=(_t QN (_k 0))
private abbrev A08:FQ.R:=(_t (_s (_a (_a OB Os) OK) (_m 2 OX)) (_k 0))
private abbrev AZH:FQ.R:=(_l (_k 0) (_s ADV OX))
private abbrev AuH:FQ.R:=(_l (_k 0) (_s (_k 3) OX))
private abbrev AtR:FQ.R:=(_t lA (_k 1))
private abbrev Ay5:FQ.R:=(_l (_k 0) (_g (_s Rw (_m 2 lA))))
private abbrev Aw9:FQ.R:=(_l (_k 2) AHv)
private abbrev BGL:FQ.R:=(_l (_k 0) AHv)
private abbrev BKB:FQ.R:=(_l (_k 1) AHv)
private abbrev BLO:FQ.R:=(_l (_k 0) (_a (_s (_k 1) Rw) (_m 2 lA)))
private abbrev BMX:FQ.R:=(_l (_k 0) (_s OK (_m 2 AMz)))
private abbrev BPV:FQ.R:=(_l (_k 0) (_a (_a (_s (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX)) (_m 4 OB)) (_m 4 QN)) (_k 16)))
private abbrev BPW:FQ.R:=(_l (_k 2) Xw)
private abbrev BPX:FQ.R:=(_l (_k 0) (_s (_a (_s (_a (_a OB Os) OK) (_m 2 OX)) Rw) (_m 2 AIy)))
private abbrev BPY:FQ.R:=(_l (_k 2) lA)
private abbrev BSX:FQ.R:=(_l (_k 4) AKP)
private abbrev BT2:FQ.R:=(_l (_k 4) Rw)
private abbrev BCz:FQ.R:=(_l (_k (-1)) OK)
private abbrev BMY:FQ.R:=(_l (_k (-1)) (_s (_a (_m 2 OB) (_m 5 OK)) (_m 2 OX)))
private abbrev BD6:FQ.R:=(_l (_k 0) (_a (_s (_k 1) OK) (_m 2 AMz)))
private abbrev BLP:FQ.R:=(_t (_s (_a (_m 2 OB) (_m 5 OK)) (_m 2 OX)) (_k 1))
private abbrev BHM:FQ.R:=(_l (_k 0) (_s AIy (_m 2 ANp)))
private abbrev Aaf:FQ.R:=(_t AKP (_k 4))
private abbrev BAE:FQ.R:=(_l (_k 0) (_s (_s (_k 3) OB) Os))
private abbrev BSY:FQ.R:=(_l (_k 0) (_a (_s (_s (_s (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX)) OB) (_m 16 OX)) (_m 3 QN)) (_k 11)))
private abbrev BZI:FQ.R:=(_l (_k 0) (_a (_s (_s (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX)) (_m 3 OB)) (_m 32 OX)) (_k 15)))
private abbrev BNp:FQ.R:=(_t (_s (_a (_m 2 OB) (_m 5 OK)) (_m 2 OX)) (_k 2))
private abbrev BXf:FQ.R:=(_t OK (_k (-1)))
private abbrev Bdg:FQ.R:=(_l (_k 3) AKP)
private abbrev BgA:FQ.R:=(_t OB (_k 3))
private abbrev BMZ:FQ.R:=(_l (_k 1) (_s (_a (_m 2 OB) (_m 5 OK)) (_m 2 OX)))
private abbrev Bh7:FQ.R:=(_l (_k (-1)) AHv)
private abbrev BkY:FQ.R:=(_l (_k 0) (_a (_s (_k 1) AIy) (_m 2 ANp)))
private abbrev BgB:FQ.R:=(_t ANp (_k 0))
private abbrev BnE:FQ.R:=(_t lA (_k 2))
private abbrev Bpe:FQ.R:=(_t Rw (_k 4))
private abbrev AsS:FQ.R:=(_l (_k 0) (_s OK (_k 1)))
private abbrev BgC:FQ.R:=(_t AKP (_k 3))
private abbrev Byt:FQ.R:=(_l (_k 0) (_s (_k (-1)) (_s (_s (_a (_a (_a (_s (_s (_a (_m 315536 (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX))) (_m 1475712 QN)) (_m 191351 Os)) (_m 1477322 OX)) (_m 2766709 ADV)) (_m 56791 QX)) (_m 224671 SQ)) (_m 1003588 Qh)) (_k 3936928))))
private abbrev B2J:FQ.R:=(_t Xw (_k 1))
private abbrev B53:FQ.R:=(_t Xw (_k 2))
private abbrev BnF:FQ.R:=(_l (_k 0) (_s (_g Rw) (_k 1)))
private abbrev BGN:FQ.R:=(_l (_k 2) OB)
private abbrev B2F:FQ.R:=(_t AHv (_k 2))
private abbrev Bvd:FQ.R:=(_l (_k 0) (_s OX (_k 9)))
private abbrev BkX:FQ.R:=(_l (_k 0) (_s (_k (-1)) (_s (_s (_a (_a (_a (_s (_s (_a (_m 217832 (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX))) (_m 2257344 QN)) (_m 255312 Os)) (_m 2257169 OX)) (_m 2906816 UC)) (_m 56791 QX)) (_m 224671 SQ)) (_m 1003588 Qh)) (_k 3936928))))
private abbrev Bve:FQ.R:=(_l (_k 0) (_s (_k (-1)) (_a (_s (_a (_a (_a (_s (_s (_a (_m 315536 (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX))) (_m 1475712 QN)) (_m 193351 Os)) (_m 1493322 OX)) (_m 2782709 ADV)) (_m 56791 QX)) (_m 224671 SQ)) (_m 979588 Qh)) (_k 6291243))))
private abbrev Bpb:FQ.R:=(_l (_k 0) (_s (_k (-1)) (_s (_s (_a (_a (_a (_s (_s (_a (_m 315536 (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX))) (_m 1475712 QN)) (_m 193351 Os)) (_m 1493322 OX)) (_m 2782709 ADV)) (_m 56791 QX)) (_m 224671 SQ)) (_m 979588 Qh)) (_k 3936928))))
private abbrev BGM:FQ.R:=(_l (_k 0) (_s (_a (_m 2 OB) (_m 5 OK)) (_m 2 OX)))
private abbrev B2G:FQ.R:=(_t OK (_k (-2)))
private abbrev Bvf:FQ.R:=(_l (_k (-2)) OK)
private abbrev BnD:FQ.R:=(_l (_k 0) (_s (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX)) (_k (-3))))
private abbrev CDt:FQ.R:=(_t (_s (_a (_m 2 OB) (_m 5 OK)) (_m 2 OX)) (_k 0))
private abbrev Bpc:FQ.R:=(_l (_k 0) (_s OX (_k 2)))
private abbrev BPZ:FQ.R:=(_l (_k 0) AMz)
private abbrev Bpd:FQ.R:=(_l (_k 4) Xw)
private abbrev BT3:FQ.R:=(_l (_k 0) (_a (_s (_a (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX)) (_m 4 QN)) (_m 4 OB)) (_k 16)))
private abbrev BbY:FQ.R:=(_l (_k 0) (_a (_s (_s (_s (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX)) OB) (_m 16 OX)) (_m 3 QN)) (_k 13)))
private abbrev B2H:FQ.R:=(_l (_k 0) (_a (_s (_s (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX)) (_m 3 OB)) (_m 32 OX)) (_k 20)))
private abbrev Bvg:FQ.R:=(_l (_k 0) ANp)
private abbrev Byq:FQ.R:=(_t OB (_k 2))
private abbrev Byr:FQ.R:=(_t OX (_k 3))
private abbrev Bh6:FQ.R:=(_l (_k 0) (_s (_a OB Os) (_k 5)))
private abbrev BD5:FQ.R:=(_l (_k 0) (_s (_g OK) (_k 1)))
private abbrev B2I:FQ.R:=(_l (_k 0) (_s (_m 2 ANp) AIy))
private abbrev BZH:FQ.R:=(_l (_k 2) OK)
private abbrev B98:FQ.R:=(_l (_k 2) OX)
private abbrev B52:FQ.R:=(_l (_k 1) (_s (_a Rw (_m 4 OX)) Os))
private abbrev Bys:FQ.R:=(_t AIy (_k 0))
private abbrev C8X:FQ.R:=(_t (_s (_a (_a OB Os) OK) (_m 2 OX)) (_k (-1)))
private abbrev C8Y:FQ.R:=(_t Qh (_k 1))
private abbrev DHA:FQ.R:=(_l (_k 0) (_s (_k (-1)) (_a (_s (_a (_a (_a (_s (_s (_a (_m 315536 (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX))) (_m 1475712 QN)) (_m 191351 Os)) (_m 1477322 OX)) (_m 2766709 ADV)) (_m 56791 QX)) (_m 224671 SQ)) (_m 1003588 Qh)) (_k 6291243))))
private abbrev DHB:FQ.R:=(_l (_k 0) (_s (_k (-5)) (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX))))
private abbrev DHC:FQ.R:=(_l (_k 0) (_s OB (_k 8)))
private abbrev DRp:FQ.R:=(_l (_k 0) (_s (_k 6) OB))
private abbrev DRq:FQ.R:=(_l (_k 0) (_s QN (_k 5)))
private abbrev DRr:FQ.R:=(_l (_k 0) (_s (_s (_m 2 AIy) (_s (_a (_a OB Os) OK) (_m 2 OX))) Rw))
private abbrev DRs:FQ.R:=(_l (_k 0) (_s Rw (_k 3)))
private abbrev DdH:FQ.R:=(_l (_k 0) (_s (_k 7) OX))
private abbrev BMa:FQ.R:=(_t (_s (_a Rw (_m 4 OX)) Os) (_k 1))
private abbrev Czj:FQ.R:=(_l (_k 0) (_a (_s (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX)) OB) (_k 0)))
private abbrev CrZ:FQ.R:=(_l (_k 0) (_s (_a (_a OB QN) Os) (_m 2 Rw)))
private abbrev CDu:FQ.R:=(_t (_s (_a (_a OB Os) OK) (_m 2 OX)) (_k 2))
private abbrev CX9:FQ.R:=(_l (_k 0) (_s (_m 2 AHv) (_s (_a (_a OB Os) OK) (_m 2 OX))))
private abbrev Cd3:FQ.R:=(_l (_k 0) (_a (_s (_a (_a OB Os) OK) (_m 2 OX)) Rw))
private abbrev DHF:FQ.R:=(_t (_s (_a Rw (_m 4 OX)) Os) (_k 13))
private abbrev CHy:FQ.R:=(_t (_s (_a Rw (_m 4 OX)) Os) (_k 8))
private abbrev CkW:FQ.R:=(_l (_k 8) (_s (_a Rw (_m 4 OX)) Os))
private abbrev BSZ:FQ.R:=(_l (_k 0) (_s (_k 3) (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX))))
private def PV:Int:=224671
private def Qx:Int:=56791
private def VN:Int:=1003588
private def X8:Int:=5000
private def ZD:Int:=1562000
private def ZX:Int:=2906816
private def jH:Int:=1475712
private def jZ:Int:=217832
private def vV:Int:=1470912
private def _wj:Int:=2257344
private def _wk:Int:=315536
private def _wl:Int:=3594736
private def _wm:Int:=908656
private def _wn:Int:=4356640
private def _wo:Int:=255312
private def _wp:Int:=649647
private def _wq:Int:=2782709
private def _wr:Int:=2766709
private def _ws:Int:=6322720
private def _wt:Int:=2257169
private def _wu:Int:=16057408
private def _wv:Int:=514688
private def _ww:Int:=979588
private def _wx:Int:=2007176
private def _wy:Int:=1742656
private def _wz:Int:=80000
private def _wA:Int:=316136
private def _wB:Int:=1797368
private def _wC:Int:=454328
private def _wD:Int:=315511
private def _wE:Int:=1472734
private def _wF:Int:=1123355
private def _wG:Int:=283955
private def _wH:Int:=871328
private def _wI:Int:=6310720
private def _wJ:Int:=3793632
private def _wK:Int:=5017940
private def _wL:Int:=898684
private def _wM:Int:=227164
private def _wN:Int:=4514688
private def _wO:Int:=1289387
private def _wP:Int:=4321809
private def _wQ:Int:=193351
private def _wR:Int:=191351
private def _wS:Int:=24992000
private def _wT:Int:=781000
private def _wU:Int:=8028704
private def _wV:Int:=674013
private def _wW:Int:=170373
private def _wX:Int:=1093009
private def _wY:Int:=4014352
private def _wZ:Int:=20000
private def _w0:Int:=2951424
private def _w1:Int:=23534592
private def _w2:Int:=2941824
private def _w3:Int:=8643618
private def _w4:Int:=449342
private def _w5:Int:=113582
private def _w6:Int:=8713280
private def _w7:Int:=9029376
private def _w8:Int:=3485312
private def _w9:Int:=1264544
private def BKC:Int:=2392303
private def BLQ:Int:=14727340
private def BLR:Int:=1026466
private def BkZ:Int:=5883648
private def Bpg:Int:=1477322
private def CDv:Int:=1262144
private def CDw:Int:=3010764
private def CDx:Int:=7354560
private def CDy:Int:=1493322
private def CH0:Int:=2524288
private def CH1:Int:=1299294
private def CNh:Int:=23254528
private def CNi:Int:=4713455
private def CNj:Int:=3124000
private def CNk:Int:=1056354
private def CSg:Int:=13046644
private def CYA:Int:=10264660
private def Cd8:Int:=12992940
private def Cd9:Int:=17287236
private def CkZ:Int:=12496000
private abbrev _L0:List FQ.C:=[⟨[DHA,KS,Oi,AX3,WE,WM,Qi,Me,ME],[1,PV,jH,_wk,_wr,Bpg,_wR,VN,Qx]⟩,⟨[Wy,WM],[1,1]⟩,⟨[DHA,KS,Oi,WE,_rY,Ol,_r1,Me,ME,_r2],[7,1572697,10329984,11549997,7816966,1339457,CH0,7025116,397537,_wI]⟩,⟨[DHA,KS,Oi,AX3,_rY,Ol,Ss,UF,ME,_rT],[8,_wB,11805696,1234901,22133672,1530808,_wU,2286392,_wC,25787740]⟩,⟨[Oi,TJ,Tt,UF,(_t Rw (_k 0))],[1,1,1,1,2]⟩,⟨[_rE,_rN,Me,_rJ,AwN,_r2],[1,8,8,8,16,20]⟩,⟨[AcO,KS,Oi,WE,WM,Qi,Me,UF,ME,_rT],[1,PV,jH,_wr,4001610,_wR,VN,CH0,Qx,_wI]⟩,⟨[Oi,TJ,lE,ATd,Tt,AYJ,Apz],[1,1,1,1,1,2,2]⟩,⟨[_rE,_rN,Me,_rJ,AX4,BXf],[1,8,8,8,16,20]⟩,⟨[AcO,KS,Oi,WE,WM,Qi,lE,ATd,ME,AYJ,BCz],[1,PV,jH,_wr,4001610,_wR,CH0,1520700,Qx,5048576,_wI]⟩,⟨[AcO,KS,Oi,WE,WM,Qi,Me,ME,BGM],[1,PV,jH,_wr,Bpg,_wR,VN,Qx,CDv]⟩,⟨[Oi,TJ,lE,ATd,Tt,_r3,Aae],[1,1,1,1,1,2,2]⟩,⟨[_rE,_rN,Me,_rJ,B2G,BgC],[1,8,8,8,20,16]⟩,⟨[AcO,KS,WE,WM,Qi,lE,Nw,ME,Bvf,AXd,_r3,AYK],[1,PV,_wr,4001610,1712051,VN,1520700,Qx,_wI,44988,_wx,3041400]⟩,⟨[Oi,TJ,lE,ATd,Tt,Bdg,Ap0],[1,1,1,1,1,2,2]⟩,⟨[WM,Wy],[1,1]⟩,⟨[BnD,CDt],[1,4]⟩,⟨[Qi,Ast,DHB,Nw,AXd,Abm],[1,1,1,1,1,2]⟩,⟨[(_l (_k 0) (_s (_k (-1)) OX)),_rJ],[1,1]⟩,⟨[Ast,DHC,CDt],[1,1,4]⟩,⟨[Qi,DRp,Nw,AXd,Abm],[1,1,1,1,2]⟩,⟨[DRq,AXd],[1,1]⟩,⟨[AcO,KS,WE,TJ,WM,_rE,Ss,Tt,ME,Nf,Apz],[1,PV,_wr,812237,Bpg,_wk,VN,VN,Qx,2479300,_wx]⟩,⟨[AcO,KS,WE,WM,Qi,_rE,_rN,Me,Nw,ME,_rH,AwN],[1,PV,_wr,Bpg,1667063,_wk,jH,2479300,jH,Qx,_w0,_w0]⟩,⟨[_rE,_rN,Me,_rJ,BXf,AX4],[1,8,8,8,20,16]⟩,⟨[AcO,KS,WE,WM,Qi,Ast,lE,Me,ME,Nf,_r3],[1,PV,_wr,Bpg,_wR,_wk,_wk,688052,Qx,jH,631072]⟩,⟨[AcO,KS,WE,WM,Qi,lE,ATd,ME,Nf,AYJ,BCz],[1,PV,_wr,4001610,_wR,CH0,1520700,Qx,jH,5048576,_wI]⟩,⟨[_rE,(_t (_s (_a (_m 2 OB) (_m 5 OK)) (_m 2 OX)) (_k (-1)))],[1,4]⟩,⟨[Oi,Wy,_rG,_rE,Tt,Apz,_r5],[8,8,8,1,8,16,20]⟩,⟨[AcO,KS,Oi,_rY,Ol,_rE,Ss,UF,ME,_r6],[8,_wB,11805696,22133672,1530808,1234901,_wU,2286392,_wC,25787740]⟩,⟨[AcO,KS,WE,Axk,_rG,Ss,Nw,ME,_rH,BMY,A08],[3,_wV,8300127,24266366,7395311,CDw,4427136,_wW,8854272,6265732,12396500]⟩,⟨[AcO,KS,Oi,_rY,Ay4,Ol,Me,ME,BMY],[1,PV,jH,_wr,_wO,_wR,VN,Qx,CDv]⟩]
private theorem _H0:FQ.AXm 0 _L0=true:=by decide+kernel
private theorem VU (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx _L0 i).rs:=FQ.AYZ e 0 _L0 _H0 i
private abbrev _L1:List FQ.C:=[⟨[AcO,KS,Oi,AZH,Ol,Wy,Me,ME,BMY],[1,PV,jH,_wr,_wR,_wO,VN,Qx,CDv]⟩,⟨[AcO,KS,Oi,WE,_rY,Ol,_r1,Me,ME,_r2],[7,1572697,10329984,11549997,7816966,1339457,CH0,7025116,397537,_wI]⟩,⟨[AcO,KS,_rY,Ol,Me,Ss,Nw,ME,_rH,XA,_rT],[2,_w4,5533418,4569027,1144925,862251,_w0,_w5,5902848,1234901,11386539]⟩,⟨[AcO,KS,Afa,WE,_rY,Ol,Aqx,Ss,UF,ME],[1,PV,_wk,_wO,Bpg,_wR,jH,VN,472124,Qx]⟩,⟨[Tt,_rJ,Nf,XK,TJ,_r2,Aae],[8,8,8,1,8,20,16]⟩,⟨[Tt,Nf,Wy,_rG,Czj,Aae,_r5],[7,7,8,7,1,14,20]⟩,⟨[Byt,KS,Nf,_r4,WE,WM,Qi,Me,ME],[1,PV,jH,_wk,_wr,Bpg,_wR,VN,Qx]⟩,⟨[Bpc,Axk],[1,1]⟩,⟨[Byt,KS,Nf,_r4,_rY,Ay4,Ol,Me,ME],[1,PV,jH,_wk,_wr,_wO,_wR,VN,Qx]⟩,⟨[Byt,KS,Bpc,Nf,_r4,AZH,Ol,Me,ME],[1,PV,_wO,jH,_wk,_wr,_wR,VN,Qx]⟩,⟨[(_l (_k 0) (_g OK)),_r4,Wy,Asu],[20,1,8,8]⟩,⟨[Byt,KS,(_l (_k 0) (_s OK (_k 2))),Nf,_r4,_rY,Ol,AtS,Me,ME],[8,_wB,25787740,11805696,1234901,22133672,1530808,10315096,_wU,_wC]⟩,⟨[Tt,(_l (_k 0) (_s QN (_k 1))),_rG,AtS,Aae],[1,1,1,1,2]⟩,⟨[Byt,KS,CrZ,_r4,WE,_rY,Ol,Asu,Me,ME,AYK],[1,PV,jH,_wk,_wO,Bpg,1667063,jH,VN,Qx,_w0]⟩,⟨[_rQ,KS,Nf,XK,WE,TJ,Ss,ME,A08,Amu],[3,_wV,4427136,1197505,8300127,4443887,CDw,_wW,_wK,12460670]⟩,⟨[Axk,TJ,AS8,A08,_r5],[6,4,1,7,13]⟩,⟨[_rQ,KS,Nf,XK,_rY,Ay4,Me,ME,RY],[1,PV,jH,_wk,_wr,_wO,VN,Qx,_wR]⟩,⟨[_rQ,KS,Nf,XK,AZH,Me,ME,RY,_rZ],[1,PV,jH,_wk,_wr,VN,Qx,_wR,_wO]⟩,⟨[WM,_rZ],[1,1]⟩,⟨[Axk,TJ,Z8,A08,_r5],[8,8,1,8,12]⟩,⟨[_rQ,KS,Nf,_rY,Ay4,Z8,Me,ME,RY],[1,PV,jH,_wr,_wO,_wk,VN,Qx,_wR]⟩,⟨[_rQ,KS,Nf,AZH,Z8,Me,ME,RY,_rZ],[1,PV,jH,_wr,_wk,VN,Qx,_wR,_wO]⟩,⟨[XK,TJ,(_l (_k 0) (_s (_m 3 OB) (_m 8 OX))),A08],[1,20,4,20]⟩,⟨[_rQ,KS,Nf,XK,_rY,Ss,UF,ME,RY,_r6],[8,_wB,11805696,1234901,22133672,_wU,2286392,_wC,1530808,25787740]⟩,⟨[_rQ,KS,Nf,WE,Wy,_rU,Me,ME,RY,XA],[1,PV,529104,_wr,1046966,236652,VN,Qx,822423,1577680]⟩,⟨[_rQ,KS,Nf,WE,Wy,_rX,Me,ME,RY,XA],[1,PV,2349504,_wr,3959606,291264,VN,Qx,1550583,485440]⟩,⟨[_rQ,KS,Nf,WE,Wy,QH,Me,ME,RY,XA],[5,_wF,7378560,13833545,43099150,CDv,_wK,_wG,13578195,_wI]⟩,⟨[_rQ,KS,Nf,WE,_rV,Z8,_rU,ME,RY,XA],[16,_wl,14747460,44267344,_wu,2093932,2215983,_wm,8970904,14773220]⟩,⟨[_rQ,KS,Nf,WE,_rV,Z8,_rX,ME,RY,XA],[16,_wl,27410220,44267344,_wu,3676777,1266276,_wm,8970904,2110460]⟩,⟨[_rQ,KS,Nf,WE,_rV,Z8,QH,ME,RY,XA],[80,17973680,118056960,221336720,80287040,21549575,2954644,4543280,44854520,14773220]⟩,⟨[_rQ,KS,Nf,WE,_rV,Wy,_rU,ME,RY,XA],[1,PV,529104,_wr,VN,1046966,236652,Qx,822423,1577680]⟩,⟨[_rQ,KS,Nf,WE,_rV,Wy,_rX,ME,RY,XA],[1,PV,2349504,_wr,VN,3959606,291264,Qx,1550583,485440]⟩]
private theorem _H1:FQ.AXm 0 _L1=true:=by decide+kernel
private theorem _c1 (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx _L1 i).rs:=FQ.AYZ e 0 _L1 _H1 i
private abbrev _L2:List FQ.C:=[⟨[_rQ,KS,Nf,WE,_rV,Wy,QH,ME,RY,XA],[5,_wF,7378560,13833545,_wK,43099150,CDv,_wG,13578195,_wI]⟩,⟨[_rQ,KS,Nf,XK,WE,_rV,_r7,ME,RY,XA],[16,_wl,23611392,4309915,44267344,_wu,8863932,_wm,17834836,14773220]⟩,⟨[_rQ,KS,Nf,WE,Z8,Ss,ME,RY,XA,AZI],[16,_wl,23611392,44267344,4309915,_wu,_wm,17834836,14773220,24921340]⟩,⟨[Nf,TJ,Tt,Af0,Apz],[1,1,1,1,2]⟩,⟨[_rQ,KS,WE,AS8,_rU,Me,Nw,ME,RY,_rH,Amu],[7,1572697,19366963,1048576,1160176,7025116,5689280,397537,5533761,11378560,10341254]⟩,⟨[_rQ,KS,WE,Z8,_rN,Me,Nw,ME,RY,_rH,Amu,AwN],[1,PV,_wr,_wk,jH,2479300,jH,Qx,1667063,_w0,Bpg,_w0]⟩,⟨[_rJ,BD6,Nf,TJ,Z8,Tt,Aae,(_t AMz (_k 0))],[8,20,8,8,1,8,16,40]⟩,⟨[_rQ,KS,Nf,WE,AS8,Me,Nw,ME,RY,AYK,Amu],[1,PV,1160176,_wr,_wk,VN,_wk,Qx,1453495,631072,Bpg]⟩,⟨[_rQ,KS,BMX,Nf,WE,lE,ATd,ME,RY,Amu,AYJ,BPZ],[1,PV,_wI,jH,_wr,CH0,1520700,Qx,_wR,4001610,5048576,12621440]⟩,⟨[_rQ,KS,_rJ,Nf,WE,QH,Me,Nw,ME,RY,_rH],[1,PV,8619830,529104,_wr,_wk,VN,946608,Qx,2715639,1893216]⟩,⟨[_rQ,KS,Nf,WE,_rU,Me,ME,RY,XA,_rZ],[1,PV,529104,_wr,236652,VN,Qx,822423,1577680,1046966]⟩,⟨[_rQ,KS,Nf,WE,_rX,Me,ME,RY,XA,_rZ],[1,PV,2349504,_wr,291264,VN,Qx,1550583,485440,3959606]⟩,⟨[_rQ,KS,Nf,WE,QH,Me,ME,RY,XA,_rZ],[5,_wF,7378560,13833545,CDv,_wK,_wG,13578195,_wI,43099150]⟩,⟨[_rQ,KS,Nf,WE,Wy,_rM,Me,ME,RY,XA],[1,PV,529104,_wr,1046966,236652,VN,Qx,1769031,1577680]⟩,⟨[_rQ,KS,Nf,XK,WE,_rV,_rM,ME,RY,XA],[16,_wl,14747460,2093932,44267344,_wu,2215983,_wm,17834836,14773220]⟩,⟨[_rQ,KS,WE,Z8,_rM,Me,Nw,ME,RY,_rH,Amu],[1,PV,_wr,131072,184464,VN,737856,Qx,929207,jH,Bpg]⟩,⟨[_rQ,KS,Nf,WE,_rM,Me,ME,RY,XA,_rZ],[1,PV,529104,_wr,236652,VN,Qx,1769031,1577680,1046966]⟩,⟨[Nf,Tt,UF,AlV,Apz],[1,1,1,1,2]⟩,⟨[_rQ,KS,Nf,WE,Ol,WM,_rV,Z8,ME],[1,PV,jH,_wr,_wR,Bpg,VN,_wk,Qx]⟩,⟨[_rQ,KS,XK,WE,Ol,WM,_rV,_r7,Nw,ME,_rH],[1,PV,_wk,_wr,1667063,Bpg,VN,jH,jH,Qx,_w0]⟩,⟨[_rQ,KS,WE,WM,Z8,Ss,Nw,ME,AlV,_rH,CDu],[3,_wV,8300127,24266366,1566433,CDw,4427136,_wW,7395311,8854272,12396500]⟩,⟨[_rJ,Z8,_r2,BgA],[8,1,20,8]⟩,⟨[Z8,BLP],[1,4]⟩,⟨[_rQ,KS,Nf,WE,Ol,WM,Me,ME,BMZ],[1,PV,jH,_wr,_wR,Bpg,VN,Qx,CDv]⟩,⟨[BMX,_r2,BPZ],[1,1,2]⟩,⟨[_rQ,KS,WE,Ol,WM,Me,Nw,UF,ME,_rH,_rT],[1,PV,_wr,1667063,4001610,VN,jH,1048576,Qx,_w0,_wI]⟩,⟨[Qi,AlV],[1,1]⟩,⟨[_r9,KS,Oi,AX3,NH,WM,Qi,Me,ME],[1,PV,_wj,jZ,ZX,_wt,_wo,VN,Qx]⟩,⟨[AmQ,Wy,B2J],[1,1,2]⟩,⟨[CX9,AX3,AuH,_rG,(_t AHv (_k (-1))),_r5],[8,1,8,8,16,12]⟩,⟨[_r9,KS,Oi,Yy,Abn,Ol,_r1,Me,ME,_r5],[7,1572697,15801408,20347712,6290185,1787184,_wy,7025116,397537,_wn]⟩,⟨[_r9,KS,Oi,Yy,Abn,Ol,BPV,Me,ME,_r5],[1,PV,_wv,ZX,BKC,_wo,435664,VN,Qx,_wn]⟩]
private theorem _H2:FQ.AXm 0 _L2=true:=by decide+kernel
private theorem _c2 (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx _L2 i).rs:=FQ.AYZ e 0 _L2 _H2 i
private abbrev _L3:List FQ.C:=[⟨[_r9,KS,Rj,Oi,AX3,Ar1,Ol,Me,ME,XV],[1,PV,_wp,_wj,jZ,ZX,_wo,VN,Qx,CH1]⟩,⟨[_r9,KS,AmQ,Oi,NH,Ol,Ss,UF,ME,_r6,B53],[1,PV,3999825,_wj,ZX,_wo,VN,739068,Qx,_wn,7999650]⟩,⟨[Rj,AuH,BPW],[1,1,2]⟩,⟨[AmQ,Abn,(_t Xw (_k 3))],[1,1,2]⟩,⟨[_r9,KS,Rj,BD6,Oi,Yy,Ol,_r1,Me,ME,Aqf,(_t AMz (_k 1))],[7,1572697,6290185,_wn,15801408,20347712,1787184,_wy,7025116,397537,12580370,_w6]⟩,⟨[_r9,KS,Rj,BD6,Oi,Yy,Ol,BPV,Me,ME,Aqf,(_t AMz (_k 1))],[1,PV,BKC,_wn,_wv,ZX,_wo,435664,VN,Qx,4784606,_w6]⟩,⟨[_r9,KS,BMX,Oi,Yy,Ol,Ss,UF,ME,(_l (_k 1) AMz),(_t OX (_k 7))],[1,PV,_wn,_wj,ZX,_wo,VN,739068,Qx,_w6,_wX]⟩,⟨[AmQ,(_t Xw (_k 4)),(_l (_k 7) OX)],[1,2,1]⟩,⟨[_r9,KS,Rj,Oi,Yy,Ol,_r1,Me,Ss,ME,Bpd],[1,PV,_wp,_wj,ZX,_wo,jZ,785756,jZ,Qx,CH1]⟩,⟨[_r9,KS,Rj,Oi,Yy,Ol,BPV,Me,Ss,ME,Bpd],[1,PV,_wp,1386016,ZX,_wo,jZ,132260,_wH,Qx,CH1]⟩,⟨[_r9,KS,_rP,BMX,Oi,Yy,Ol,Ss,UF,ME,(_l (_k 1) AMz),(_l (_k (-4)) AHv)],[2,_w4,_wX,7620271,_wN,5813632,1603633,_wx,385127,_w5,15240542,2186018]⟩,⟨[_r9,KS,Oi,AX3,Ar1,Ol,Me,Ss,ME,_r6],[8,_wB,18058752,_wX,CNh,2042496,2831528,5197176,_wC,Cd8]⟩,⟨[Oi,_rG,BnF,Tt,UF],[1,1,2,1,1]⟩,⟨[Rj,_rP,Ol,AWM,XV,Bh7],[8,1,1,1,16,2]⟩,⟨[Rj,_rP,Ol,AeB,XV,Bh7],[8,4,1,1,16,8]⟩,⟨[_r9,KS,Rj,_rP,Oi,NH,Ol,AYo,Ss,Tt,ME,XV,Bh7],[1,PV,33654031,_wn,5874916,ZX,8229524,7235144,VN,3617572,Qx,67308062,_w6]⟩,⟨[_r9,KS,Rj,_rP,Oi,NH,Ol,AVN,Ss,Tt,ME,XV,Bh7],[1,PV,33654031,11591784,5874916,ZX,8229524,7235144,VN,3617572,Qx,67308062,23183568]⟩,⟨[AYI,BkY,Cd3,BgB],[1,2,1,4]⟩,⟨[_r9,KS,Rj,_rP,Oi,NH,Ol,BkY,DRr,Ss,Tt,ME,XV,Bh7,BgB],[1,PV,CNi,11591784,5874916,ZX,994380,14470288,7235144,VN,3617572,Qx,9426910,23183568,28940576]⟩,⟨[_r9,KS,Oi,NH,Yy,Ol,BT3,Me,ME,_r2],[1,PV,_wv,BKC,514513,_wo,435664,VN,Qx,_wn]⟩,⟨[_r9,KS,Rj,Oi,NH,Ol,BbY,Me,ME,XV,_r2],[7,1572697,13824969,21029376,20347712,1787184,_wy,7025116,397537,27649938,_wn]⟩,⟨[_r9,KS,Rj,Oi,NH,Ol,B2H,Me,ME,XV,_r2],[5,_wF,49707115,11286720,14534080,1276560,_wy,_wK,_wG,99414230,13069920]⟩,⟨[_r9,KS,Oi,NH,Yy,Ol,BPV,Me,ME,_r2],[1,PV,_wv,BKC,514513,_wo,435664,VN,Qx,_wn]⟩,⟨[_r9,KS,Rj,Oi,NH,Ol,BPX,BHM,Me,Nw,ME,XV,Bvg,Byq],[1,PV,CNi,79024,ZX,6790272,_wn,_w6,VN,2178320,Qx,9426910,17426560,4792304]⟩,⟨[(_l (_k 0) (_s (_m 2 lA) Rw)),Oi,_rG,Tt,BGN,AtR],[2,1,1,1,1,4]⟩,⟨[_r9,KS,tS,Oi,Yy,Ol,BPX,BHM,Me,Nw,ME,Bvg,_rT,lM],[2,_w4,3691597,2122385,5813632,3995936,_wX,2186018,_wx,BKC,_w5,4372036,7620271,7383194]⟩,⟨[_rE,_rJ,_r2,Byq],[1,8,20,8]⟩,⟨[Oi,TJ,Tt,BGN,Apz],[1,1,1,1,2]⟩,⟨[Ay5,_rH,AtR],[1,1,2]⟩,⟨[_rK,KS,NH,TJ,WM,_rE,tS,AYI,Me,Nw,ME,lM,(_t AIy (_k 2))],[1,PV,ZX,1249584,8276753,405944,8276928,3762240,VN,_wj,Qx,16553856,7524480]⟩,⟨[BkY,(_l (_k 2) AIy),(_t ANp (_k 1))],[1,1,2]⟩,⟨[_rK,KS,NH,WM,Qi,_rE,_rN,tS,Me,Nw,ME,AX4,lM],[1,PV,ZX,_wt,2512656,jZ,_wj,_wN,3260932,_wj,Qx,_wN,_w7]⟩]
private theorem _H3:FQ.AXm 0 _L3=true:=by decide+kernel
private theorem _c3 (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx _L3 i).rs:=FQ.AYZ e 0 _L3 _H3 i
private abbrev _L4:List FQ.C:=[⟨[_rK,KS,NH,WM,Qi,_rE,lE,tS,Nw,ME,_r3,(_t OB (_k 5)),lM],[1,PV,ZX,_wt,2512656,jZ,VN,_wN,_wj,Qx,_wx,3260932,_w7]⟩,⟨[TJ,WM,_rE,yX,(_l (_k 5) OB),B2F],[20,32,1,20,12,40]⟩,⟨[Oi,_rP,Ay5,Tt,_rJ,Aw9,B2G,BnE],[1,1,2,1,2,2,1,4]⟩,⟨[_rK,KS,NH,Qi,_rN,_rP,tS,Me,Nw,_rJ,ME,Aw9,Aaf,BPY],[1,PV,ZX,6869296,4871328,_wn,_wN,5874916,_wj,CNi,Qx,_w6,9742656,_w7]⟩,⟨[Oi,TJ,lE,ATd,Tt,BSX,Bpe],[1,1,1,1,1,2,2]⟩,⟨[_rK,KS,NH,TJ,WM,_rE,lE,AYI,BkY,Nw,ME,BSX,BT2,(_t ANp (_k 2))],[3,_wV,8720448,8766692,32858963,1468729,CDw,16304660,32609320,6772032,_wW,6021528,29848724,65218640]⟩,⟨[_rK,KS,NH,WM,Qi,Ast,lE,Nw,ME,BSX,BT2,CDt],[1,PV,ZX,_wt,2512656,3260932,VN,_wj,Qx,_wx,_wN,12172400]⟩,⟨[Oi,TJ,_rE,Ay5,Tt,_rJ,(_t lA (_k 3)),(_t OK (_k (-3)))],[8,8,1,16,8,8,32,20]⟩,⟨[_rK,KS,Oi,NH,WM,Qi,lE,ATd,ME,BSX,(_l (_k (-3)) OK)],[1,PV,_wj,ZX,3999825,_wo,_wy,739068,Qx,_w8,_wn]⟩,⟨[_rK,KS,Oi,NH,WM,Qi,Ast,tS,Me,Nw,ME,(_l (_k 3) lA)],[1,PV,2039512,ZX,_wt,473144,jZ,435664,VN,jZ,Qx,_wH]⟩,⟨[_rK,KS,Oi,NH,WM,Qi,_rP,Me,ME,Aw9,Bvf],[1,PV,_wj,ZX,514513,1997968,_wy,VN,Qx,_w8,2613984]⟩,⟨[_rK,KS,Oi,NH,WM,Qi,Ss,UF,ME,_rT],[1,PV,_wj,ZX,3999825,_wo,VN,739068,Qx,_wn]⟩,⟨[Rj,Oi,_rG,_rE,Ay5,Tt,XV,_r5,AtR],[8,8,8,1,16,8,16,20,32]⟩,⟨[Rj,_rE,XV,_r5,Byq],[8,1,16,20,8]⟩,⟨[_rN,Me,BGN,AwN],[1,1,1,2]⟩,⟨[_rG,_rE,yX,_r8,Byr,BGN],[20,1,20,40,32,12]⟩,⟨[AmQ,(_l (_k 3) OX),B53],[1,1,2]⟩,⟨[_rK,KS,Rj,Yy,_rG,ASC,yX,Me,ME,_r8,BPW,_r5],[1,PV,BKC,ZX,259376,564336,_wv,VN,Qx,1029376,4784606,6415392]⟩,⟨[_rK,KS,Rj,NH,Ol,ASC,_rP,Me,ME,CDt,BGL,XV],[1,PV,3762415,ZX,4017552,564336,3762240,VN,Qx,2138464,7524480,7524830]⟩,⟨[Rj,Axk,XV],[1,1,2]⟩,⟨[AmQ,Ay4,B53],[1,1,2]⟩,⟨[_rK,KS,Oi,Yy,Abn,Ol,ASC,Me,ME,_r5],[1,PV,_wv,ZX,BKC,_wo,435664,VN,Qx,_wn]⟩,⟨[_rK,KS,Rj,Oi,Ar1,Ol,_rE,Me,ME,BPW],[1,PV,_wp,_wj,ZX,_wo,jZ,VN,Qx,CH1]⟩,⟨[tS,(_l (_k 0) (_s (_k 1) Rw)),lM],[1,1,2]⟩,⟨[Ay5,DRs,BnE],[1,1,2]⟩,⟨[_rK,KS,Oi,NH,Yy,Ol,ASC,tS,Me,Nw,ME,BPY],[1,PV,_wv,_wp,_wt,1126640,jZ,_wy,VN,_wH,Qx,_w8]⟩,⟨[_rK,KS,NH,Yy,_rG,lE,tS,Nw,ME,BAE,BGM,lM,AYJ],[1,PV,_wp,_wt,748276,VN,_wN,_wj,Qx,3260932,_wH,_w7,_wx]⟩,⟨[Ol,_rN,Me,Bh6,AX4],[1,1,1,1,2]⟩,⟨[_rG,ASC,lE,yX,ATd,Tt,_r3,Af2,(_t (_s (_a Rw (_m 4 OX)) Os) (_k 11))],[16,1,20,20,20,4,40,40,8]⟩,⟨[_rG,ASC,lE,yX,ATd,_r3,Af2,(_t QN (_k 1)),Byr],[20,1,16,20,16,32,40,4,32]⟩,⟨[Rj,_rG,ASC,Tt,Ap0,BPW,_r5],[8,4,1,4,8,16,20]⟩,⟨[_rG,ASC,yX,Af2,(_t QN (_k 1)),_r2],[4,1,4,8,4,16]⟩]
private theorem _H4:FQ.AXm 0 _L4=true:=by decide+kernel
private theorem _c4 (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx _L4 i).rs:=FQ.AYZ e 0 _L4 _H4 i
private abbrev _L5:List FQ.C:=[⟨[_rK,KS,Oi,Yy,AuH,Ol,Me,Nw,ME,Abm,_rT],[1,PV,_wv,ZX,_wX,1997968,VN,_wy,Qx,_w8,_wn]⟩,⟨[_rK,KS,Oi,Ar1,Ol,_rE,lE,Me,ME,_r3,_rT],[8,_wB,18058752,CNh,2042496,_wX,5197176,2831528,_wC,10394352,Cd8]⟩,⟨[_rK,KS,NH,Yy,Ol,ASC,lE,Me,ME,_r3,(_l (_k 1) QN)],[1,PV,_wp,_wt,_wo,jZ,_wH,132260,Qx,_wy,1386016]⟩,⟨[_rK,KS,Rj,Oi,NH,Ol,_rP,Me,Tt,ME,BKB,Ap0,XV],[1,PV,CNi,4871328,ZX,1997968,_wn,VN,2613984,Qx,_w6,5227968,9426910]⟩,⟨[Ay5,Abm,BnE],[1,1,2]⟩,⟨[AsS,_r5],[1,1]⟩,⟨[Rj,_rG,ASC,Tt,BD5,Bpe,XV],[8,4,1,4,20,8,16]⟩,⟨[_rK,KS,Oi,NH,Yy,Ol,ASC,Me,Nw,ME,BT2],[1,PV,_wv,_wp,_wt,1126640,jZ,VN,_wH,Qx,_wy]⟩,⟨[TJ,(_l (_k 0) (_s (_g Os) (_k 1)))],[1,1]⟩,⟨[Ol,(_l (_k 0) (_s Os (_k 2)))],[1,1]⟩,⟨[Rj,Oi,_rG,BSY,Tt,XV,_r5,Ap0],[24,10,7,1,7,48,20,14]⟩,⟨[_rK,KS,Rj,Oi,NH,Ol,BSY,Me,Nw,ME,XV,Abm],[1,PV,1228143,2693008,ZX,473144,jZ,VN,jZ,Qx,2456286,435664]⟩,⟨[_rK,KS,Rj,Oi,NH,Ol,BZI,Me,ME,XV,_r5],[5,_wF,49707115,11286720,14534080,1276560,_wy,_wK,_wG,99414230,13069920]⟩,⟨[BnF,AUj],[1,1]⟩,⟨[Rj,AWM,UF,XV,_r6],[6,1,1,12,1]⟩,⟨[_rG,AeB,UF,_r6],[3,1,4,4]⟩,⟨[Rj,Ol,AYo,AUj,XV],[4,1,1,1,8]⟩,⟨[Rj,AVN,UF,AUj,XV,_r6],[2,1,1,1,4,1]⟩,⟨[BkY,(_l (_k 0) AIy),BgB],[1,1,2]⟩,⟨[Wy,AWM,UF,_r6],[6,1,1,1]⟩,⟨[Wy,AYI,AYo,B2I,UF,AUj,_r6,BgB],[2,1,1,2,1,2,1,4]⟩,⟨[Wy,AVN,UF,AUj,_r6],[2,1,1,1,1]⟩,⟨[AYI,Cd3,B2I,BgB],[1,1,2,4]⟩,⟨[AmQ,_rG,DRr,B2I,UF,AUj,_r6,BgB,B53],[2,1,1,2,1,1,1,4,4]⟩,⟨[DdH,_rG,_rE,DRr,B2I,UF,AUj,(_t ANp (_k (-2)))],[32,20,1,20,40,12,20,80]⟩,⟨[AmQ,Bvd,(_t Xw (_k 5))],[1,1,2]⟩,⟨[_rK,KS,Rj,Oi,Yy,Ol,ASC,Me,ME,(_l (_k 5) Xw),(_t OK (_k 4))],[1,PV,BKC,_wv,ZX,_wo,435664,VN,Qx,4784606,_wn]⟩,⟨[_rK,KS,Rj,Oi,Yy,Ol,BSY,Me,ME,(_l (_k 5) Xw),(_t OK (_k 4))],[7,1572697,34172681,21029376,20347712,1787184,_wy,7025116,397537,68345362,_wn]⟩,⟨[_rK,KS,Rj,Oi,Yy,Ol,BZI,Me,ME,(_l (_k 5) Xw),(_t OK (_k 4))],[5,_wF,64241195,11286720,14534080,1276560,_wy,_wK,_wG,128482390,13069920]⟩,⟨[_rK,KS,Oi,Yy,Ol,ASC,_rE,Ss,ME,(_l (_k 4) OK)],[8,_wB,15227224,CNh,2042496,707882,385127,_wU,_wC,Cd8]⟩,⟨[_rK,KS,Oi,Yy,Ol,BSY,_rE,Ss,ME,(_l (_k 4) OK)],[136,30555256,315493368,395326976,34722432,2831528,10086569,136487968,7723576,334141100]⟩,⟨[_rK,KS,Oi,Yy,Ol,BZI,_rE,Ss,ME,(_l (_k 4) OK)],[40,8986840,90293760,116272640,10212480,404504,3442525,40143520,2271640,97325020]⟩]
private theorem _H5:FQ.AXm 0 _L5=true:=by decide+kernel
private theorem _c5 (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx _L5 i).rs:=FQ.AYZ e 0 _L5 _H5 i
private abbrev _L6:List FQ.C:=[⟨[_rK,KS,Rj,Oi,Ar1,Ol,_rE,Me,ME,Aqf],[1,PV,_wp,_wj,ZX,_wo,jZ,VN,Qx,CH1]⟩,⟨[_rK,KS,Yy,DdH,_rG,_rE,yX,BPX,BHM,Me,Nw,ME,(_t AHv (_k (-4))),(_l (_k (-2)) ANp)],[1,PV,ZX,5369937,1249584,405944,8276928,_wN,_w7,VN,_wj,Qx,16553856,18058752]⟩,⟨[_rK,KS,Oi,Yy,Bvd,Ol,ASC,BPX,BHM,Me,Nw,ME,(_l (_k (-2)) ANp)],[13,2920723,15404224,37788608,22386659,16388976,2396152,_w6,17426560,CSg,_wn,738283,34853120]⟩,⟨[_rK,KS,Oi,Yy,Bvd,Ol,BSY,Me,UF,ME],[1,PV,2910840,ZX,4134959,_wo,jZ,VN,jZ,Qx]⟩,⟨[_rK,KS,Oi,Yy,Bvd,Ol,BZI,BPX,BHM,Me,Nw,ME,(_l (_k (-2)) ANp)],[25,5616775,49898640,72670400,190506775,25987680,4792304,13069920,26139840,25089700,6534960,1419775,52279680]⟩,⟨[_rK,KS,Rj,Oi,Yy,Ol,_rP,Me,Tt,ME,Aqf,(_l (_k (-4)) AHv),Apz],[1,PV,7620271,4871328,ZX,1997968,_wn,VN,2613984,Qx,15240542,_w6,5227968]⟩,⟨[_rK,KS,Oi,Yy,Ol,ASC,yX,tS,Me,Nw,ME,lM,(_t AHv (_k (-3)))],[32,7189472,3477076,93018112,33453892,7620271,Cd8,76553696,32114816,38276848,1817312,153107392,25985880]⟩,⟨[_rK,KS,Rj,Oi,Yy,Ol,_rN,_rP,Me,ME,Aqf,(_l (_k (-3)) AHv),AX4],[1,PV,7620271,_wj,ZX,4611952,2613984,_wn,3617572,Qx,15240542,_w6,5227968]⟩,⟨[_rK,KS,Rj,Oi,Yy,Ol,ASC,lE,ME,Aqf,_r3,_r6],[1,PV,385127,1518276,ZX,_wo,184767,VN,Qx,770254,_wx,661300]⟩,⟨[_rK,KS,Rj,Oi,Yy,Ol,BSY,tS,Me,Nw,ME,Aqf,lM],[1,PV,4134959,2693008,ZX,473144,jZ,435664,VN,jZ,Qx,8269918,_wH]⟩,⟨[_rK,KS,Rj,Oi,Yy,Ol,BZI,tS,Me,Nw,ME,Aqf,lM],[1,PV,7620271,1603848,ZX,908808,jZ,1306992,VN,653496,Qx,15240542,2613984]⟩,⟨[_rK,KS,Oi,Ar1,Ol,_rE,Me,Ss,ME,_r6],[8,_wB,18058752,CNh,2042496,_wX,2831528,5197176,_wC,Cd8]⟩,⟨[_rK,KS,Rj,Oi,NH,Ol,BPX,BHM,Me,Tt,ME,XV,Bvg,Apz],[1,PV,CNi,4871328,ZX,1997968,_wn,_w6,VN,2613984,Qx,9426910,17426560,9584608]⟩,⟨[_rK,KS,Oi,Yy,Ol,tS,BPX,BHM,Me,Nw,ME,_r6,Bvg,lM],[2,_w4,2122385,5813632,3995936,3691597,_wX,2186018,_wx,BKC,_w5,7620271,4372036,7383194]⟩,⟨[_rG,Aqx,Ay5,Tt,UF,AtR],[1,1,2,1,2,4]⟩,⟨[_rK,KS,Afa,NH,Yy,Ol,Aqx,tS,Me,Nw,ME,lM],[1,PV,jZ,_wp,_wt,1383984,1128672,_wj,VN,1128672,Qx,_wN]⟩,⟨[(_l (_k 0) (_s (_m 2 Xw) OX)),Wy,B2J],[1,1,2]⟩,⟨[Nf,_rG,Ay5,Tt,UF,AtR],[1,1,2,1,1,4]⟩,⟨[Nf,_rG,lE,ATd,Tt,AYJ,Aae],[1,1,1,1,1,2,2]⟩,⟨[Rj,_rG,(_l (_k 0) (_a (_s (_a (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX)) (_m 4 QN)) (_m 4 OB)) (_k (-4)))),Tt,XV,Ap0,_r5],[8,4,1,4,16,8,20]⟩,⟨[(_l (_k 0) (_s (_m 2 Xw) OX)),Abn,(_t Xw (_k 3))],[1,1,2]⟩,⟨[Nf,TJ,AtS,Tt,Apz],[1,1,1,1,2]⟩,⟨[BkX,KS,_r4,NH,WM,Qi,Asu,Me,Nw,ME,_rH],[1,PV,jZ,ZX,_wt,2512656,_wj,VN,_wj,Qx,_wN]⟩,⟨[Rj,_r4,Asu,XV,(_t OK (_k 2))],[8,1,8,16,20]⟩,⟨[BkX,KS,AuH,Yy,Ol,Asu,tS,Me,Nw,ME,lM,BZH],[1,PV,_wX,ZX,2512656,_wv,_wN,VN,_wj,Qx,_w7,_wn]⟩,⟨[BkX,KS,Abn,_r4,Yy,Ol,Asu,tS,Me,Nw,ME,lM],[1,PV,_wp,jZ,ZX,2512656,_wj,_wN,VN,_wj,Qx,_w7]⟩,⟨[BkX,KS,Ar1,Nf,_r4,Ol,AtS,Me,ME,BZH],[8,_wB,CNh,18058752,_wX,2042496,5197176,_wU,_wC,Cd8]⟩,⟨[BkX,KS,Rj,_rP,NH,Ol,Asu,tS,Me,Nw,ME,XV,lM,BGL],[1,PV,CNi,_wn,ZX,6869296,4871328,_wN,VN,_wj,Qx,9426910,_w7,_w6]⟩,⟨[Yo,KS,Nf,XK,NH,Ss,Tt,ME,RY,AZI,BMa],[8,_wB,20315921,_wy,CNh,_wU,_wt,_wC,4299665,5771535,4514338]⟩,⟨[Yo,KS,Nf,XK,NH,Ss,ME,RY,AZI,_r5],[8,_wB,18058752,3999825,CNh,_wU,_wC,2042496,26086056,45143380]⟩,⟨[Yo,KS,Nf,NH,Ss,UF,ME,RY,_r6,(_t OX (_k 2))],[1,PV,_wj,ZX,VN,739068,Qx,_wo,_wn,3999825]⟩,⟨[TJ,yX,UF,_r6,(_t AHv (_k (-1))),Byr],[1,1,1,1,2,2]⟩]
private theorem _H6:FQ.AXm 0 _L6=true:=by decide+kernel
private theorem _c6 (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx _L6 i).rs:=FQ.AYZ e 0 _L6 _H6 i
private abbrev _L7:List FQ.C:=[⟨[AmQ,B53,(_l (_k 3) OX)],[1,2,1]⟩,⟨[Rj,XK,Aqf,(_t OK (_k 3)),AZI],[8,1,16,20,8]⟩,⟨[Yo,KS,Nf,Yy,Ss,Tt,UF,ME,RY,(_l (_k 3) OK),(_t (_s (_a Rw (_m 4 OX)) Os) (_k 27))],[8,_wB,19151761,CNh,_wU,_wX,7005553,_wC,3135505,34853120,2186018]⟩,⟨[Yo,KS,AmQ,Nf,Yy,Ss,UF,ME,RY,(_l (_k 3) OK),(_t Xw (_k 4))],[1,PV,_wX,_wj,ZX,VN,739068,Qx,_wo,_wn,2186018]⟩,⟨[Rj,DdH,Bpd],[1,1,2]⟩,⟨[Yo,KS,Nf,XK,Yy,Bvd,Ss,ME,RY,AZI],[1,PV,_wj,jZ,ZX,_wp,VN,Qx,_wo,VN]⟩,⟨[Yo,KS,Rj,Nf,XK,Ar1,Me,ME,RY,Bpd],[1,PV,_wp,_wj,jZ,ZX,VN,Qx,_wo,CH1]⟩,⟨[Yo,KS,Nf,Yy,Ss,Nw,ME,RY,(_l (_k 27) (_s (_a Rw (_m 4 OX)) Os)),AT6,AZI],[8,_wB,17409105,CNh,_wU,_wp,_wC,1392849,CH1,6970624,8678351]⟩,⟨[Yo,KS,Rj,Nf,XK,Ar1,Me,ME,RY,BPW],[1,PV,_wp,_wj,jZ,ZX,VN,Qx,_wo,CH1]⟩,⟨[Yo,KS,Nf,NH,_rP,Ss,ME,RY,AZI,B98,Bh7],[1,PV,_wj,ZX,_wn,VN,Qx,4611952,3617572,CNi,_w6]⟩,⟨[Yo,KS,Nf,XK,NH,_rP,Ss,ME,RY,AZI,BGL],[32,7189472,72235008,CNi,93018112,45143380,32114816,1817312,53313364,59200844,90286760]⟩,⟨[Yo,KS,Nf,NH,Ss,Nw,ME,RY,AZI,B52,XA],[8,_wB,13345297,CNh,_wU,CNi,_wC,32182161,33654031,9426910,34853120]⟩,⟨[Yo,KS,NH,Yy,AS8,tS,Me,Nw,ME,RY,lM,BLP],[1,PV,_wp,_wt,_wj,_wN,VN,_wj,Qx,9284688,_w7,8158048]⟩,⟨[Yo,KS,Nf,NH,_rU,tS,Me,Nw,ME,Axk,RY,lM],[1,PV,_wv,ZX,jZ,_wy,VN,_wH,Qx,_wt,_wo,_w8]⟩,⟨[Yo,KS,Rj,Nf,Yy,_rU,tS,Me,Nw,ME,RY,Aqf,lM],[1,PV,_wp,_wv,ZX,jZ,_wy,VN,_wH,Qx,_wo,CH1,_w8]⟩,⟨[Yo,KS,Nf,NH,Yy,_rU,tS,Me,Nw,ME,RY,BPY],[1,PV,_wv,_wp,_wt,jZ,_wy,VN,_wH,Qx,_wo,_w8]⟩,⟨[Yo,KS,XK,NH,Yy,_rN,tS,Me,Nw,ME,RY,lM,AwN],[1,PV,jZ,_wp,_wt,_wj,_wN,3260932,_wj,Qx,2512656,_w7,_wN]⟩,⟨[Yo,KS,XK,NH,Yy,lE,tS,Nw,ME,RY,BgA,lM,AYJ],[1,PV,jZ,_wp,_wt,VN,_wN,_wj,Qx,2512656,3260932,_w7,_wx]⟩,⟨[AuH,TJ,AS8,tS,AYI,AWL,Bys,lM],[32,17,1,20,20,13,40,40]⟩,⟨[Yo,KS,Yy,Abn,_rU,tS,Me,Nw,ME,BAE,RY,lM],[1,PV,ZX,_wp,jZ,2772032,VN,1386016,Qx,_wv,_wo,5544064]⟩,⟨[Yo,KS,Nf,XK,Ar1,tS,AYI,Me,Nw,ME,RY,Bys,lM],[32,7189472,64439244,7620271,93018112,28584468,Cd8,32114816,7795764,1817312,2972808,25985880,57168936]⟩,⟨[TJ,_rU,Tt,C8X,AWL,DHF],[20,1,4,20,20,8]⟩,⟨[TJ,_rU,Tt,C8X,AWL,_r5,Ap0],[12,1,4,4,4,16,8]⟩,⟨[Yo,KS,Nf,Yy,tS,BPX,Me,Nw,ME,RY,(_l (_k 0) AIy),_r6,lM],[2,_w4,2122385,5813632,3691597,_wX,_wx,BKC,_w5,3995936,2186018,7620271,7383194]⟩,⟨[yX,(_l (_k (-1)) (_s (_a (_a OB Os) OK) (_m 2 OX))),_r8],[1,1,2]⟩,⟨[_rP,tS,AYI,BGL,(_t AIy (_k 1)),lM],[1,1,1,2,2,2]⟩,⟨[Yo,KS,NH,_rU,tS,Me,Nw,ME,BAE,RY,CHy,lM],[4,_wL,11627264,_wH,13345297,_wY,5544064,_wM,2058752,3278417,_wt,26690594]⟩,⟨[Yo,KS,NH,_rP,tS,Me,Nw,ME,BAE,RY,BGL,CkW,lM],[4,_wL,11627264,17426560,13345297,_wY,_w7,_wM,19485312,3278417,34853120,CNi,26690594]⟩,⟨[Yo,KS,NH,Yy,_rU,Me,Nw,ME,BAE,RY,Abm],[1,PV,_wp,_wt,jZ,VN,1386016,Qx,_wv,_wo,2772032]⟩,⟨[Nf,Ay5,Tt,Bh6,BnE],[1,2,1,1,4]⟩,⟨[Yo,KS,Nf,Yy,AuH,tS,Me,Nw,ME,AsS,RY,lM],[1,PV,_wv,ZX,_wX,_w8,VN,_wy,Qx,_wn,1997968,6970624]⟩,⟨[Yo,KS,Rj,Nf,Yy,_rU,tS,Me,Nw,ME,RY,lM,Aqf],[1,PV,_wp,_wv,ZX,jZ,_wy,VN,_wH,Qx,_wo,_w8,CH1]⟩]
private theorem _H7:FQ.AXm 0 _L7=true:=by decide+kernel
private theorem _c7 (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx _L7 i).rs:=FQ.AYZ e 0 _L7 _H7 i
private abbrev _L8:List FQ.C:=[⟨[Yo,KS,Nf,XK,Ar1,Me,Nw,ME,AsS,RY,_rH],[8,_wB,12861576,_wX,CNh,_wU,5197176,_wC,Cd8,7239672,10394352]⟩,⟨[Yo,KS,Nf,NH,Yy,TJ,_rU,Me,ME,BD5],[1,PV,_wv,BKC,514513,1487344,435664,VN,Qx,_wn]⟩,⟨[Yo,KS,NH,_rN,_rX,tS,Me,Nw,_rJ,ME,RY,lM,AX4],[1,PV,ZX,2693008,jZ,5821680,3696596,2910840,1228143,Qx,3819648,11643360,5386016]⟩,⟨[Yo,KS,Nf,NH,AS8,lE,_rX,Me,ME,RY,_r3],[16,_wl,42889011,46509056,1228143,_w8,_wt,12572096,_wm,14540928,6970624]⟩,⟨[Yo,KS,Nf,NH,QH,tS,Me,Nw,_rJ,ME,RY,lM],[1,PV,1603848,ZX,jZ,1306992,VN,653496,CNi,Qx,1997968,2613984]⟩,⟨[Yo,KS,Nf,NH,_rM,WM,Me,Nw,ME,RY,_rH],[1,PV,_wv,ZX,jZ,_wt,VN,_wH,Qx,1126640,_wy]⟩,⟨[Yo,KS,NH,Yy,Z8,tS,Me,Nw,ME,RY,lM,Byq],[1,PV,_wp,_wt,jZ,_wN,VN,_wj,Qx,2512656,_w7,_wj]⟩,⟨[Yo,KS,Nf,NH,_rM,tS,Me,Nw,ME,Axk,RY,lM],[1,PV,_wv,ZX,jZ,_wy,VN,_wH,Qx,_wt,1126640,_w8]⟩,⟨[Yo,KS,Rj,Nf,Yy,_rM,tS,Me,Nw,ME,RY,Aqf,lM],[1,PV,_wp,_wv,ZX,jZ,_wy,VN,_wH,Qx,1126640,CH1,_w8]⟩,⟨[Yo,KS,Rj,Nf,Ar1,Z8,Me,ME,RY,BPW],[1,PV,_wp,_wj,ZX,jZ,VN,Qx,_wo,CH1]⟩,⟨[Yo,KS,NH,Yy,_rM,_rN,Me,Nw,ME,DRs,RY,BgC],[1,PV,_wp,_wt,jZ,_wv,1518276,1386016,Qx,2772032,1641328,1029376]⟩,⟨[Yo,KS,Nf,NH,Yy,_rM,lE,Me,ME,RY,Bdg],[1,PV,1386016,_wp,_wt,jZ,_wH,132260,Qx,_wo,_wy]⟩,⟨[Yo,KS,NH,Yy,Z8,lE,tS,Nw,ME,RY,BgA,lM,AYJ],[1,PV,_wp,_wt,jZ,VN,_wN,_wj,Qx,2512656,3260932,_w7,_wx]⟩,⟨[AuH,TJ,Z8,tS,AYI,AWL,Bys,lM],[32,20,1,20,20,12,40,40]⟩,⟨[Yo,KS,Yy,Abn,_rM,tS,Me,Nw,ME,BAE,RY,lM],[1,PV,ZX,_wp,jZ,2772032,VN,1386016,Qx,_wv,1126640,5544064]⟩,⟨[Yo,KS,Nf,Ar1,Z8,tS,AYI,Me,Nw,ME,RY,Bys,lM],[32,7189472,64439244,93018112,7620271,28584468,Cd8,32114816,7795764,1817312,2972808,25985880,57168936]⟩,⟨[TJ,_rM,Tt,C8X,AWL,DHF],[16,1,4,20,20,8]⟩,⟨[Yo,KS,Yy,TJ,_rM,Me,ME,C8X,AWL,_r5],[2,_w4,5813632,2911055,1128672,_wx,_w5,3421679,BKC,10438481]⟩,⟨[Yo,KS,NH,_rM,_rN,tS,Me,Nw,ME,RY,AX4,CHy,lM],[4,_wL,11627264,_wH,2058752,13345297,6073104,5544064,_wM,8822481,4117504,_wt,26690594]⟩,⟨[Yo,KS,NH,_rN,_rP,tS,Me,Nw,ME,RY,AX4,BGL,CkW,lM],[4,_wL,11627264,19485312,17426560,13345297,23499664,_w7,_wM,22763729,38970624,34853120,CNi,26690594]⟩,⟨[TJ,lE,ATd,BAE,_r3],[1,1,1,1,2]⟩,⟨[Nf,Tt,Bh6,Ap0],[1,1,1,2]⟩,⟨[Yo,KS,Nf,NH,Yy,_rM,tS,Me,Nw,ME,RY,BPY],[1,PV,_wv,_wp,_wt,jZ,_wy,VN,_wH,Qx,1126640,_w8]⟩,⟨[Yo,KS,Nf,Yy,AuH,lE,tS,Nw,ME,AsS,RY,lM,AYJ],[1,PV,1518276,ZX,_wX,VN,1478136,739068,Qx,_wn,994380,2956272,_wx]⟩,⟨[Yo,KS,Nf,Ar1,Z8,lE,Me,ME,AsS,RY,AYJ],[8,_wB,18058752,CNh,_wX,5197176,2831528,_wC,Cd8,2042496,10394352]⟩,⟨[Yo,KS,Nf,NH,Yy,_rM,Me,ME,BD5,RY],[1,PV,_wv,BKC,514513,435664,VN,Qx,_wn,_wo]⟩,⟨[_rV,_rN,Af0,AwN],[1,1,1,2]⟩,⟨[Yo,KS,Nf,NH,_rM,_rV,tS,Nw,ME,Axk,RY,lM],[1,PV,_wv,ZX,jZ,VN,_wy,_wH,Qx,_wt,1126640,_w8]⟩,⟨[Yo,KS,Rj,Nf,Yy,_rM,_rV,tS,Nw,ME,RY,lM,BPW],[1,PV,_wp,_wv,ZX,jZ,VN,_wy,_wH,Qx,1126640,_w8,CH1]⟩,⟨[Yo,KS,Nf,NH,Yy,_rM,_rV,Nw,ME,DRs,RY],[1,PV,_wv,_wp,_wt,jZ,VN,_wH,Qx,_wy,1126640]⟩,⟨[Yo,KS,NH,Yy,_rM,_rV,tS,Nw,ME,RY,lM,BLP],[1,PV,_wp,_wt,282168,VN,_wj,1128672,Qx,1383984,_wN,257344]⟩,⟨[Yo,KS,XK,NH,Yy,_rV,tS,Nw,ME,RY,lM,BgA],[1,PV,jZ,_wp,_wt,VN,_wN,_wj,Qx,2512656,_w7,_wj]⟩]
private theorem _H8:FQ.AXm 0 _L8=true:=by decide+kernel
private theorem _c8 (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx _L8 i).rs:=FQ.AYZ e 0 _L8 _H8 i
private abbrev _L9:List FQ.C:=[⟨[_rV,_rN,AX4,AWL],[1,1,2,1]⟩,⟨[_rV,_rN,Bh6,RY,BgC],[1,1,1,1,2]⟩,⟨[Yo,KS,Nf,NH,Yy,_rM,_rV,lE,ME,RY,Bdg],[1,PV,1386016,_wp,_wt,jZ,132260,_wH,Qx,_wo,_wy]⟩,⟨[Yo,KS,Nf,Yy,_rM,_rV,tS,Nw,ME,AsS,RY,lM],[8,_wB,4117504,CNh,_wX,_wU,19138424,9569212,_wC,Cd8,11611708,38276848]⟩,⟨[Yo,KS,Nf,NH,Yy,_rM,_rV,ME,BD5,RY],[1,PV,_wv,BKC,514513,435664,VN,Qx,_wn,_wo]⟩,⟨[Yo,KS,Nf,NH,Yy,_rM,(_l (_k 0) (_s (_g OK) (_k 2))),Me,ME,RY],[1,PV,_wv,BKC,514513,435664,_wn,VN,Qx,_wo]⟩,⟨[Yo,KS,Nf,NH,Ol,WM,_rU,tS,Me,Nw,ME,lM],[1,PV,_wv,ZX,_wo,_wt,jZ,_wy,VN,_wH,Qx,_w8]⟩,⟨[Yo,KS,XK,NH,WM,tS,AYI,BkY,Me,Nw,ME,AlV,lM,(_t ANp (_k 1))],[1,PV,405944,ZX,8276753,8276928,3762240,7524480,VN,_wj,Qx,1249584,16553856,15048960]⟩,⟨[BD6,XK,_rJ,(_t AMz (_k 0)),BgA],[20,1,8,40,8]⟩,⟨[XK,WM,yX,AlV,AWL,B2F],[1,32,20,20,12,40]⟩,⟨[Yo,KS,Nf,NH,Ol,_rN,_rP,Me,_rJ,ME,AX4,Aw9],[1,PV,_wj,ZX,4611952,2613984,_wn,3617572,CNi,Qx,5227968,_w6]⟩,⟨[Yo,KS,BMX,Nf,NH,Ol,WM,Ss,Nw,ME,_rH,BPZ],[1,PV,_wn,1518276,ZX,994380,3999825,VN,739068,Qx,1478136,_w6]⟩,⟨[Nf,lE,ATd,Tt,AlV,_r3,Ap0],[1,1,1,1,1,2,2]⟩,⟨[XK,_rN,Me,_rJ,Aaf,B2G],[1,8,8,8,16,20]⟩,⟨[Yo,KS,Nf,NH,Ol,lE,_rX,Me,_rJ,ME,BSX],[1,PV,2910840,ZX,908808,jZ,jZ,785756,1228143,Qx,435664]⟩,⟨[BMX,B2G,(_l (_k (-1)) AMz)],[1,1,2]⟩,⟨[Yo,KS,Nf,NH,Ol,WM,lE,tS,Nw,ME,_r3,BPY,Bvf],[1,PV,1518276,ZX,994380,3999825,VN,1478136,739068,Qx,_wx,2956272,_wn]⟩,⟨[BD6,XK,WM,yX,AlV,(_t AMz (_k 0)),B2F],[12,1,8,8,8,24,16]⟩,⟨[Yo,KS,Nf,NH,Ol,QH,_rP,Me,_rJ,ME,Aw9],[5,_wF,11286720,14534080,9989840,_wH,_wn,_wK,23567275,_wG,_w6]⟩,⟨[Oi,TJ,BLO,Tt,UF,(_t lA (_k 0))],[1,1,2,1,1,4]⟩,⟨[Oi,AX3,TJ,Tt,_rJ,BXf,Aae],[8,1,8,8,8,20,16]⟩,⟨[BLO,AYK,AtR],[1,1,2]⟩,⟨[AT5,NH,KS,Oi,WM,Qi,(_l (_k 0) (_a (_s (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX)) OB) (_k 13))),_rL,ZL,Me,Nw,ME,lM],[1,X8,PV,1154776,_wE,625,_wA,632272,929728,VN,_wA,Qx,_w9]⟩,⟨[AT5,NH,KS,Oi,AX3,WM,Qi,_rL,Ss,Nw,ME,_rW,BCz],[2,10000,_w4,1379824,186125,6514644,930978,CNj,_wx,ZD,_w5,6248000,8922940]⟩,⟨[AX3,Wy,AWM,UF],[1,128,20,12]⟩,⟨[AX3,Wy,_rG,AeB,UF],[1,8,15,5,12]⟩,⟨[Oi,Ol,Wy,AYo,Tt,UF],[1,1,8,2,1,1]⟩,⟨[Oi,AX3,Wy,_rG,AVN,Tt,UF],[10,1,48,10,20,10,22]⟩,⟨[AT5,NH,KS,BT3,Oi,Ol,_r1,ZL,XA,Me,ME],[16,_wz,_wl,1504865,17515132,9679164,2816944,_wS,BLQ,_wu,_wm]⟩,⟨[AT5,NH,KS,BbY,Oi,Ol,_r1,ZL,XA,Me,ME],[104,520000,23365784,4514595,166518633,17768616,25834461,162448000,50581760,104373152,5906264]⟩,⟨[AT5,NH,KS,B2H,Oi,Ol,_r1,ZL,XA,Me,ME],[16,_wz,_wl,300973,_w1,3659704,_wP,_wS,8707880,_wu,_wm]⟩,⟨[AT5,NH,KS,Rj,Oi,Ol,BPV,ZL,XA,Me,ME,XV],[1,X8,PV,CNk,522504,1265169,237102,ZD,1580680,VN,Qx,2112708]⟩]
private theorem _H9:FQ.AXm 0 _L9=true:=by decide+kernel
private theorem _c9 (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx _L9 i).rs:=FQ.AYZ e 0 _L9 _H9 i
private abbrev DGq:List FQ.C:=[⟨[AT5,NH,KS,Oi,Ol,Wy,_r1,Adn,Me,Ss,Nw,ME],[1,X8,PV,689912,2027489,BLR,238036,_wT,140752,862836,_wT,Qx]⟩,⟨[AT5,NH,KS,Oi,AX3,Ol,Wy,BPV,Adn,Ss,Nw,ME],[1,X8,PV,311124,143339,2027489,BLR,94697,_wT,VN,_wT,Qx]⟩,⟨[AT5,NH,KS,Oi,AX3,Wy,_rG,Ajq,Me,Ss,Nw,ME],[1,X8,PV,689912,394236,2276066,_wD,_wT,847388,156200,_wT,Qx]⟩,⟨[AT5,NH,KS,Oi,Ol,Wy,_r1,ZL,AW0,Me,ME],[13,65000,2920723,19121856,8543797,16261690,_wJ,13983280,_ws,CSg,738283]⟩,⟨[AT5,NH,KS,Oi,AX3,Ol,Wy,BPV,AW0,Me,ME],[1,X8,PV,533712,3736,2808489,7274466,234300,ZD,VN,Qx]⟩,⟨[AT5,NH,KS,Oi,AX3,Ol,Wy,AVa,Me,ME],[1,X8,PV,vV,_wA,1246489,4775266,ZD,VN,Qx]⟩,⟨[AT5,NH,KS,AuH,Oi,Ol,_r1,ZL,_rR,Me,ME],[13,65000,2920723,9029190,19121856,2221077,_wJ,13983280,_ws,CSg,738283]⟩,⟨[AT5,NH,KS,Abn,BT3,Oi,Ol,_r1,_rR,Me,ME],[3,15000,_wV,3079398,699164,1616080,3739467,14944,4686000,CDw,_wW]⟩,⟨[AT5,NH,KS,Abn,BbY,Oi,Ol,ZL,_rR,Me,ME],[13,65000,2920723,51668922,_wJ,30502752,2221077,13983280,_ws,CSg,738283]⟩,⟨[AT5,NH,KS,Abn,B2H,Oi,Ol,ZL,_rR,Me,ME],[5,25000,_wF,43218090,_w9,CDx,4745165,1487280,_ws,_wK,_wG]⟩,⟨[AT5,NH,KS,BT3,Oi,Ol,_r1,ZL,_rR,Me,ME],[16,_wz,_wl,1504865,17515132,9679164,2816944,CYA,BLQ,_wu,_wm]⟩,⟨[AT5,NH,KS,BbY,Oi,Ol,_r1,ZL,_rR,Me,ME],[104,520000,23365784,4514595,166518633,17768616,25834461,111866240,50581760,104373152,5906264]⟩,⟨[AT5,NH,KS,B2H,Oi,Ol,_r1,ZL,_rR,Me,ME],[16,_wz,_wl,300973,_w1,3659704,_wP,16284120,8707880,_wu,_wm]⟩,⟨[AT5,NH,KS,Oi,Ol,Wy,BPV,_rR,Me,Ss,ME],[1,X8,PV,518768,1246489,BLR,238036,ZD,988644,14944,Qx]⟩,⟨[BLO,AUj,(_t lA (_k 0))],[1,1,2]⟩,⟨[TJ,WM,_rE,yX,BGN,Af2],[20,32,1,20,12,40]⟩,⟨[Oi,TJ,_rE,Tt,_rJ,BXf,Aae],[8,8,1,8,8,20,16]⟩,⟨[TJ,WM,_rE,yX,BXf,B2F],[8,8,1,8,12,16]⟩,⟨[BD6,BnD,_rN,Me,_rJ,(_t AMz (_k (-1))),Aaf],[20,1,8,8,8,40,16]⟩,⟨[BLO,BT2,BnE],[1,1,2]⟩,⟨[vJ,NH,KS,WM,Qi,BnD,_rN,_rL,Me,Nw,ME,BPY,(_t AKP (_k 5)),_rO],[1,X8,PV,_wE,1155401,_wA,vV,_w2,2474500,vV,Qx,BkZ,_w2,1379824]⟩,⟨[BnD,_rN,Me,_rJ,(_t AKP (_k 6)),(_t OK (_k (-4)))],[1,8,8,8,16,20]⟩,⟨[vJ,NH,KS,WM,Qi,lE,_rL,Nw,ME,BPY,(_l (_k 5) AKP),AXd,(_l (_k (-4)) OK),_rO],[1,X8,PV,4001822,1209989,VN,3051000,1525500,Qx,6102000,_wx,54588,_ws,1489000]⟩,⟨[Ast,lE,ATd,(_l (_k 6) AKP),BLP],[1,1,1,2,4]⟩,⟨[vJ,NH,KS,TJ,WM,Ast,lE,ZL,Me,ME,(_l (_k 5) AKP),Nf],[1,X8,PV,_wD,_wE,_wA,_wA,ZD,687452,Qx,632272,vV]⟩,⟨[DHB,BMY],[1,4]⟩,⟨[DHC,_rN,Me,Aaf],[1,1,1,2]⟩,⟨[Oi,TJ,DHC,BLO,Tt,BnE],[1,1,1,2,1,4]⟩,⟨[Ast,_rJ,(_t OK (_k (-4))),BLP],[2,2,5,7]⟩,⟨[vJ,NH,KS,WM,Qi,Ast,_rL,Me,Nw,ME,BPY,(_l (_k (-4)) OK),_rO],[1,X8,PV,2792478,1155401,151168,_w2,VN,vV,Qx,BkZ,3299360,1379824]⟩,⟨[BD6,_rE,DRp,_rJ,(_t AMz (_k (-1)))],[20,1,8,8,40]⟩,⟨[vJ,NH,KS,TJ,WM,_rE,DRq,ZL,Me,ME],[1,X8,PV,_wD,_wE,_wA,vV,ZD,VN,Qx]⟩]
private theorem FNU:FQ.AXm 0 DGq=true:=by decide+kernel
private theorem AUM (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx DGq i).rs:=FQ.AYZ e 0 DGq FNU i
private abbrev DGr:List FQ.C:=[⟨[vJ,NH,KS,BMX,Oi,Qi,_rP,ZL,Me,_rJ,ME,Aw9,(_l (_k (-1)) AMz)],[1,X8,PV,_wJ,vV,2213577,2529088,ZD,VN,CNk,Qx,5058176,7587264]⟩,⟨[vJ,NH,KS,Oi,Qi,_rP,ZL,Me,_rJ,ME,BCz,BKB],[1,X8,PV,vV,2213577,2529088,ZD,VN,CNk,Qx,_wJ,5058176]⟩,⟨[vJ,NH,KS,Oi,TJ,WM,ZL,Me,ME,BMZ],[1,X8,PV,vV,_wD,_wE,ZD,VN,Qx,_w9]⟩,⟨[vJ,NH,KS,TJ,WM,_rE,lE,yX,Nw,ME,Af2,qW,_rH,AYJ],[3,15000,_wV,8906297,24214202,1567033,CDw,12372500,4412736,_wW,24745000,4686000,8825472,6021528]⟩,⟨[vJ,NH,KS,Oi,Qi,_rN,_rP,Me,_rJ,ME,BKB,AX4,qW],[1,X8,PV,vV,6007209,_wJ,_ws,4797220,_w3,Qx,12645440,7587264,ZD]⟩,⟨[vJ,NH,KS,WM,Qi,_rE,lE,Nw,ME,_r3,AYK,(_t OB (_k 5)),qW],[1,X8,PV,_wE,1155401,_wA,VN,vV,Qx,_wx,_w2,2474500,ZD]⟩,⟨[Qi,Ast,DHB,_rP,_rJ,Aw9],[20,12,13,20,32,40]⟩,⟨[vJ,NH,KS,Oi,Qi,DRp,_rP,Me,_rJ,ME,Aw9,qW],[1,X8,PV,vV,6007209,_wJ,_ws,VN,_w3,Qx,12645440,ZD]⟩,⟨[vJ,NH,KS,TJ,WM,_rE,DRq,Me,ME,qW],[1,X8,PV,_wD,_wE,_wA,vV,VN,Qx,ZD]⟩,⟨[vJ,NH,KS,Oi,TJ,WM,Me,ME,BGM,qW],[1,X8,PV,vV,_wD,_wE,VN,Qx,_w9,ZD]⟩,⟨[vJ,NH,KS,TJ,WM,AMM,_rE,lE,Nw,ME,_r3,AYK,qW],[2,10000,_w4,163698,2945468,618625,13647,_wx,467324,_w5,_wY,934648,CNj]⟩,⟨[vJ,NH,KS,WM,Qi,ZL,Me,Nw,UF,ME,AUj,_rT],[1,X8,PV,4001822,1155401,ZD,VN,vV,1058176,Qx,_w2,_ws]⟩,⟨[Rj,_rE,AWM,UF,XV],[128,1,20,12,256]⟩,⟨[Wy,_rG,_rE,AeB,UF],[8,15,1,5,12]⟩,⟨[Rj,_rE,AVN,UF,AUj,XV],[48,1,20,12,20,96]⟩,⟨[vJ,NH,KS,Rj,Oi,Ol,ZL,Me,XA,Tt,ME,XV,Aae],[1,X8,PV,_w3,5264544,2213577,ZD,VN,_ws,_wJ,Qx,Cd9,7587264]⟩,⟨[vJ,NH,KS,Rj,Ol,_rL,Me,XA,Nw,ME,XV,AYK,lM,(_t OB (_k 4))],[1,X8,PV,_w3,7478121,ZD,VN,_ws,vV,Qx,Cd9,1379824,CNj,5264544]⟩,⟨[_rN,Me,(_l (_k 4) OB),AX4],[1,1,1,2]⟩,⟨[vJ,NH,KS,Oi,Ol,ASC,lE,_rL,XA,Tt,ME,Ap0,lM,_r3],[16,_wz,_wl,13853932,2072588,_wP,_wu,_wS,BLQ,7606576,_wm,40205152,49984000,32114816]⟩,⟨[Oi,_rG,_r1,yX,Tt,Af2,Bpe,_r2],[3,7,1,4,3,8,6,16]⟩,⟨[vJ,NH,KS,Oi,Ol,ZL,Me,XA,Nw,ME,Abm,_rT],[1,X8,PV,942735,2213577,ZD,VN,2000911,528177,Qx,CNk,_wP]⟩,⟨[vJ,NH,KS,Ol,ASC,_r1,ZL,Me,XA,Nw,ME,BT2],[112,560000,25163152,120299544,28049187,2203476,174944000,112401856,103091380,52545396,6360592,105090792]⟩,⟨[vJ,NH,KS,Rj,Oi,Ol,ASC,_rP,ZL,Me,ME,BKB,XV],[1,X8,PV,CNk,522504,1265169,237102,1580680,ZD,VN,Qx,3161360,2112708]⟩,⟨[vJ,NH,KS,Rj,Oi,Ol,BZI,lE,_rL,Me,Nw,ME,XV,lM,_r3],[1,X8,PV,_w3,689912,465489,_wA,167408,ZD,836180,_wT,Qx,Cd9,CNj,334816]⟩,⟨[vJ,NH,KS,Oi,Ol,AMM,lE,_rL,XA,Tt,ME,Ap0,lM,_r3],[16,_wz,_wl,13853932,2072588,_wP,_wu,_wS,BLQ,7606576,_wm,40205152,49984000,32114816]⟩,⟨[vJ,NH,KS,_rG,AMM,lE,yX,ZL,ME,Af2,Byr,(_l (_k 4) OB),_r3],[1,X8,PV,1347351,367728,VN,1031840,ZD,Qx,2063680,3123678,1086428,_wx]⟩,⟨[vJ,NH,KS,Rj,Oi,Ol,AMM,ZL,Me,XA,ME,BPW],[1,X8,PV,CNk,522504,1265169,237102,ZD,VN,1580680,Qx,2112708]⟩,⟨[vJ,NH,KS,Rj,Oi,Ol,AMM,_rP,ZL,Me,ME,BKB,XV],[1,X8,PV,CNk,522504,1265169,237102,1580680,ZD,VN,Qx,3161360,2112708]⟩,⟨[vJ,NH,KS,Rj,Oi,Ol,_r1,Me,Adn,Nw,ME,XV,_r5],[7,35000,1572697,14087950,4829384,14192423,2529088,7025116,5467000,5467000,397537,28175900,17256720]⟩,⟨[vJ,NH,KS,Rj,Ol,_rE,Me,Adn,Nw,ME,XV,_r5,(_t Xr (_k 2))],[1,X8,PV,4410914,4097225,_wA,VN,vV,vV,Qx,8821828,_w2,1379824]⟩,⟨[vJ,NH,KS,Oi,Ol,_rE,Adn,Ss,Nw,UF,ME,_r6],[4,_wZ,_wL,2759648,8109956,438911,CNj,_wY,CNj,2590712,_wM,CYA]⟩,⟨[vJ,NH,KS,Rj,Oi,_rG,_rE,Me,Ajq,Nw,ME,AUj,XV],[1,X8,PV,2276066,533712,159311,394236,VN,_wT,937200,Qx,312400,4552132]⟩]
private theorem FNV:FQ.AXm 0 DGr=true:=by decide+kernel
private theorem AOc (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx DGr i).rs:=FQ.AYZ e 0 DGr FNV i
private abbrev DGs:List FQ.C:=[⟨[vJ,NH,KS,Rj,Oi,Ol,_r1,ZL,Me,AW0,ME,XV],[13,65000,2920723,16261690,19121856,8543797,_wJ,13983280,CSg,_ws,738283,32523380]⟩,⟨[vJ,NH,KS,Rj,Oi,Ol,AMM,Ast,Me,AW0,ME,XV],[3,15000,_wV,21823398,1616080,8425467,699164,14944,CDw,4686000,_wW,43646796]⟩,⟨[vJ,NH,KS,Rj,Oi,Ol,AMM,_rE,Me,AW0,ME,XV],[1,X8,PV,7274466,533712,2808489,234300,3736,VN,ZD,Qx,14548932]⟩,⟨[vJ,NH,KS,Rj,Oi,Ol,_rE,Me,AVa,ME,XV],[1,X8,PV,4775266,vV,1246489,_wA,VN,ZD,Qx,9550532]⟩,⟨[vJ,NH,KS,Rj,Oi,Ol,_r1,Me,_rR,ME,XV,BLP],[1,X8,PV,BLR,vV,1246489,937200,VN,ZD,Qx,2052932,2796656]⟩,⟨[vJ,NH,KS,Rj,Oi,Ol,Me,_rR,Tt,ME,XV,BMZ,Aae],[1,X8,PV,BLR,2408112,309289,VN,ZD,937200,Qx,2052932,952144,1874400]⟩,⟨[vJ,NH,KS,Rj,Ol,_r1,_rN,Me,_rR,Nw,ME,XV,AX4,AYK],[1,X8,PV,BLR,2717401,238036,2170076,3173664,ZD,vV,Qx,2052932,4340152,_w2]⟩,⟨[vJ,NH,KS,Rj,_rG,ASC,_r1,ZL,Me,ME,XV,_r2],[1,X8,PV,149346,_wD,367728,151168,ZD,VN,Qx,298692,4055200]⟩,⟨[vJ,NH,KS,Oi,Ol,_r1,lE,Me,_rR,ME,_r3,_rT],[4,_wZ,_wL,BkZ,4985956,438911,795975,3218377,6248000,_wM,1591950,CYA]⟩,⟨[vJ,NH,KS,Rj,Oi,Ol,BSY,ZL,Me,_rR,ME,XV],[13,65000,2920723,51668922,30502752,2221077,_wJ,13983280,CSg,_ws,738283,103337844]⟩,⟨[vJ,NH,KS,Rj,Oi,Ol,BZI,ZL,Me,_rR,ME,XV],[5,25000,_wF,43218090,CDx,4745165,_w9,1487280,_wK,_ws,_wG,86436180]⟩,⟨[vJ,NH,KS,Rj,Oi,Ol,_rE,_rR,Ss,ME,XV,AZI],[1,X8,PV,BLR,vV,1246489,238036,ZD,VN,Qx,2052932,1940788]⟩,⟨[Oi,_rG,Tt,Af0,Apz],[1,1,1,1,2]⟩,⟨[Ol,_rN,Me,Nw,AXd,_rH,AwN],[1,1,1,1,1,2,2]⟩,⟨[vJ,NH,KS,Rj,Oi,Ol,AMM,lE,_rR,ME,BgA,XV,AYJ],[1,X8,PV,BLR,518768,1246489,238036,VN,ZD,Qx,988644,2052932,_wx]⟩,⟨[Oi,_rG,Tt,AWL,Aae],[1,1,1,1,2]⟩,⟨[Ol,_rN,Me,Nw,AYK,AX4,AXd],[1,1,1,1,2,2,1]⟩,⟨[vJ,NH,KS,Rj,Oi,Ol,AMM,lE,_rR,Tt,ME,_r3,Ap0,XV],[1,X8,PV,BLR,1507412,257845,238036,VN,ZD,988644,Qx,_wx,1977288,2052932]⟩,⟨[vJ,NH,KS,Ol,AMM,ZL,Me,_rR,Nw,ME,Abm,AXd],[16,_wz,_wl,18129996,_wP,CYA,_wu,BLQ,8450832,_wm,16901664,2203476]⟩,⟨[vJ,NH,KS,Rj,Ol,_rE,_rN,Me,_rR,ME,XV,Nf,AwN],[1,X8,PV,BLR,1246489,238036,937200,1940788,ZD,Qx,2052932,vV,1874400]⟩,⟨[vJ,NH,KS,Rj,Ol,AMM,lE,Me,_rR,ME,XV,Nf,AYJ],[1,X8,PV,BLR,1246489,238036,14944,988644,ZD,Qx,2052932,518768,29888]⟩,⟨[Rj,Afa,AWM,UF,XV],[128,1,20,12,256]⟩,⟨[Afa,Wy,_rG,AeB,UF],[1,8,15,5,12]⟩,⟨[Ol,Aqx,Wy,AYo,Tt,UF],[1,1,8,2,1,2]⟩,⟨[Afa,Wy,_rG,Aqx,AVN,Tt,UF],[1,48,10,10,20,10,32]⟩,⟨[vJ,NH,KS,Afa,Ol,Aqx,Wy,ZL,Me,XA,ME],[1,X8,PV,193560,2136009,vV,2449698,ZD,VN,2451520,Qx]⟩,⟨[vJ,NH,KS,Rj,Afa,Ol,Aqx,Adn,Ss,Nw,UF,ME,XV],[1,X8,PV,BLR,238036,2027489,689912,_wT,VN,_wT,311124,Qx,2052932]⟩,⟨[vJ,NH,KS,Afa,Wy,_rG,Aqx,Me,Ajq,Nw,UF,ME],[1,X8,PV,394236,2276066,_wD,689912,VN,_wT,_wT,846112,Qx]⟩,⟨[vJ,NH,KS,Afa,Ol,Aqx,Wy,Me,AW0,UF,ME],[1,X8,PV,238036,2808489,vV,7274466,VN,ZD,533712,Qx]⟩,⟨[vJ,NH,KS,Afa,Ol,Aqx,Wy,Me,AVa,UF,ME],[1,X8,PV,_wA,1246489,vV,4775266,VN,ZD,vV,Qx]⟩,⟨[vJ,NH,KS,Afa,Ol,Aqx,Wy,Me,_rR,UF,ME],[1,X8,PV,238036,1246489,vV,BLR,VN,ZD,533712,Qx]⟩,⟨[Nf,TJ,BLO,Tt,UF,(_t lA (_k 0))],[1,1,2,1,1,4]⟩]
private theorem FNW:FQ.AXm 0 DGs=true:=by decide+kernel
private theorem ASA (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx DGs i).rs:=FQ.AYZ e 0 DGs FNW i
private abbrev DGt:List FQ.C:=[⟨[Nf,_rG,BnF,Tt,UF],[1,1,2,1,1]⟩,⟨[Rj,XK,AWM,UF,XV],[128,1,20,12,256]⟩,⟨[XK,Wy,_rG,AeB,UF],[1,8,15,5,12]⟩,⟨[Rj,Ol,_rL,AYo,_rO,_rW,XV],[4,1,1,1,1,2,8]⟩,⟨[Rj,XK,_rL,AVN,UF,_rO,_rW,XV],[48,1,20,20,12,20,40,96]⟩,⟨[Rj,Ol,AVa,_rO,XV],[4,1,1,1,8]⟩,⟨[Nf,_rG,Tt,UF,Apz],[1,1,1,1,2]⟩,⟨[BnF,_rH],[1,1]⟩,⟨[Z8,AWM,UF,B98],[1,20,12,128]⟩,⟨[Wy,_rG,Z8,AeB,UF],[8,15,1,5,12]⟩,⟨[Ol,AYo,_rH,B98],[1,1,1,4]⟩,⟨[Z8,AVN,UF,_rH,B98],[1,20,12,20,48]⟩,⟨[Nf,TJ,Tt,AWL,Aae],[1,1,1,1,2]⟩,⟨[Qi,Czj,_rJ,BNp,(_l (_k 4) (_s (_a (_a OB Os) OK) (_m 2 OX)))],[5,3,8,13,5]⟩,⟨[Rj,Ol,AYo,_rH,XV],[4,1,1,1,8]⟩,⟨[Nf,_rG,lE,AYI,ATd,(_l (_k 0) (_a (_s (_k 1) (_a AIy Rw)) (_m 2 AW1))),XA,Tt,AYJ,(_t AW1 (_k 1))],[3,3,3,2,3,4,2,3,6,8]⟩,⟨[Nf,_rG,BLO,Tt,AtR,AWL],[1,1,2,1,4,1]⟩,⟨[AmR,NH,KS,_r4,WM,Qi,Asu,ZL,Me,Nw,ME,_rH],[1,X8,PV,_wA,_wE,1155401,vV,ZD,VN,vV,Qx,_w2]⟩,⟨[Rj,_r4,AtS,AWM,XV],[128,1,12,20,256]⟩,⟨[_r4,Wy,_rG,AtS,AeB],[1,8,15,12,5]⟩,⟨[Rj,_r4,AtS,AVN,_rH,XV],[48,1,12,20,20,96]⟩,⟨[AmR,NH,KS,Rj,Nf,Ol,Asu,ZL,XA,Me,ME,XV],[1,X8,PV,_w3,vV,6007209,_wJ,ZD,_ws,VN,Qx,Cd9]⟩,⟨[AmR,NH,KS,Nf,_r4,Ol,AtS,Adn,Me,Nw,ME,BZH],[4,_wZ,_wL,2759648,438911,8109956,6605064,CNj,_wY,CNj,_wM,CYA]⟩,⟨[AmR,NH,KS,Rj,_rP,Nf,Ol,Asu,ZL,Me,ME,XV,BGL],[1,X8,PV,_w3,_ws,vV,6007209,_wJ,ZD,VN,Qx,Cd9,12645440]⟩,⟨[_rG,AtS,Tt,(_l (_k 1) QN),Aae],[1,1,1,1,2]⟩,⟨[AmR,NH,KS,CX9,_r4,Ol,AtS,Adn,Me,Nw,ME,AYK,_r8],[16,_wz,_wl,CYA,_wP,33213756,5117004,CkZ,_wu,_w1,_wm,22077184,20529320]⟩,⟨[AmR,NH,KS,Rj,_rP,Ol,Asu,ZL,Me,Nw,ME,XV,AYK,BGL],[1,X8,PV,_w3,_ws,7478121,5264544,ZD,VN,vV,Qx,Cd9,_w2,12645440]⟩,⟨[AmR,NH,KS,Nf,_r4,Wy,_rG,AtS,Ajq,Me,Nw,ME],[1,X8,PV,689912,394236,2276066,_wD,156200,_wT,VN,_wT,Qx]⟩,⟨[AmR,NH,KS,Rj,Nf,_r4,Ol,Asu,AW0,Me,ME,XV],[1,X8,PV,7274466,vV,238036,2808489,937200,ZD,VN,Qx,14548932]⟩,⟨[AmR,NH,KS,Rj,Nf,_r4,Ol,AVa,Me,ME,XV],[1,X8,PV,4775266,vV,_wA,1246489,ZD,VN,Qx,9550532]⟩,⟨[AmR,NH,KS,Nf,_r4,Ol,AtS,_rR,Me,ME,BZH],[4,_wZ,_wL,BkZ,438911,4985956,357064,6248000,_wY,_wM,CYA]⟩,⟨[TJ,Z8,yX,UF,Af2,Amu],[20,1,20,12,40,32]⟩]
private theorem FNX:FQ.AXm 0 DGt=true:=by decide+kernel
private theorem AQJ (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx DGt i).rs:=FQ.AYZ e 0 DGt FNX i
private abbrev DGu:List FQ.C:=[⟨[Nf,TJ,BnF,Tt,UF],[1,1,2,1,1]⟩,⟨[PG,NH,KS,Qi,Z8,_rL,AWM,Ss,Nw,ME,_rO,_rW,_rZ],[3,15000,_wV,3466203,1567033,8825472,12372500,CDw,4412736,_wW,4139472,17650944,74765798]⟩,⟨[PG,NH,KS,TJ,Z8,_rL,AeB,Ss,Nw,ME,_rO,_rW,_rZ],[3,15000,_wV,5813172,1567033,8825472,3093125,CDw,4412736,_wW,4139472,17650944,530798]⟩,⟨[Qi,_rL,AYo,_rO,_rW,_rZ],[1,1,1,1,2,4]⟩,⟨[PG,NH,KS,Qi,Z8,_rL,AVN,Ss,Nw,ME,_rO,_rW,_rZ],[3,15000,_wV,3466203,1567033,21197972,12372500,CDw,4412736,_wW,16511972,42395944,25275798]⟩,⟨[AmQ,B2J,_rZ],[1,2,1]⟩,⟨[Rj,Qi,AS8,XA,XV,BNp],[8,14,3,5,16,13]⟩,⟨[PG,NH,KS,Nf,Qi,_rX,ZL,Me,XA,ME,_rZ],[13,65000,2920723,30502752,13601973,_wJ,20306000,CSg,_ws,738283,51668922]⟩,⟨[PG,NH,KS,Nf,Qi,QH,ZL,Me,XA,ME,_rZ],[5,25000,_wF,CDx,11067885,_w9,7810000,_wK,_ws,_wG,43218090]⟩,⟨[AmQ,_rZ,B2J],[1,1,2]⟩,⟨[PG,NH,KS,Rj,Qi,_rM,ZL,Me,XA,ME,BNp,XV],[1,X8,PV,2449698,2136009,367728,ZD,VN,2451520,Qx,696672,4899396]⟩,⟨[PG,NH,KS,Qi,Z8,_rL,Adn,Ss,Nw,ME,_rO,_rW,_rZ],[9,45000,2022039,35143609,1607974,1731416,12372500,9032292,13238208,511119,12418416,3462832,26337394]⟩,⟨[PG,NH,KS,TJ,Z8,Me,Ajq,Ss,Nw,ME,_rO,_rZ],[5,25000,_wF,1577555,2316136,3547028,CDx,vV,CDx,_wG,6899120,27938218]⟩,⟨[Qi,yX,AW0,_rO,Af2,_rZ],[1,1,1,1,2,4]⟩,⟨[Qi,AVa,_rO,_rZ],[1,1,1,4]⟩,⟨[yX,_rR,_rO,Af2],[1,1,1,2]⟩,⟨[TJ,WM,Z8,yX,UF,Af2],[20,32,1,20,12,40]⟩,⟨[TJ,Z8,yX,WM,UF,Af2],[20,1,20,32,12,40]⟩,⟨[PG,NH,KS,Nf,TJ,_rL,ZL,Me,AWM,Nw,ME,_rW,AT6],[16,_wz,_wl,21325491,2839075,4418202,20573798,_wu,3681835,2209101,_wm,8836404,20969071]⟩,⟨[PG,NH,KS,TJ,_rL,Me,AeB,Ss,Nw,ME,_rO,_rW,AT6],[4,_wZ,_wL,6423901,11767296,1061596,3681835,2952756,BkZ,_wM,5519296,_w1,8003644]⟩,⟨[PG,NH,KS,Nf,Qi,_rL,ZL,Me,AYo,ME,_rW,AT6],[2,10000,_w4,_w2,105345,736367,2387633,_wx,736367,_w5,_wE,2529088]⟩,⟨[PG,NH,KS,Nf,Qi,_rL,ZL,Me,AVN,Nw,ME,_rW,AT6],[6,30000,1348026,6616371,316035,8100037,1271963,6021528,3681835,2209101,340746,16200074,8323631]⟩,⟨[AmQ,TJ,Z8,yX,UF,Af2,B2J],[32,20,1,20,12,40,64]⟩,⟨[PG,NH,KS,Rj,Nf,Qi,_rN,ZL,Me,XA,ME,AX4,XV],[1,X8,PV,_w3,vV,6007209,_wJ,ZD,4797220,_ws,Qx,7587264,Cd9]⟩,⟨[PG,NH,KS,Rj,Nf,Qi,lE,ZL,XA,Tt,ME,_r3,XV,Ap0],[1,X8,PV,_w3,6268132,1209989,VN,ZD,_ws,4797220,Qx,_wx,Cd9,9594440]⟩,⟨[PG,NH,KS,Rj,Qi,_rU,ZL,Me,XA,Nw,ME,XV,Abm],[5,25000,_wF,1101738,538797,1316136,7810000,_wK,5290880,2090016,_wG,2203476,4180032]⟩,⟨[PG,NH,KS,Rj,Nf,Qi,_rX,ZL,Me,XA,ME,XV],[13,65000,2920723,51668922,30502752,13601973,_wJ,20306000,CSg,_ws,738283,103337844]⟩,⟨[PG,NH,KS,Rj,Nf,Qi,QH,ZL,Me,XA,ME,XV],[5,25000,_wF,43218090,CDx,11067885,_w9,7810000,_wK,_ws,_wG,86436180]⟩,⟨[PG,NH,KS,Nf,Qi,_rL,Me,Adn,Nw,ME,_rO,_rW,AT6],[8,40000,_wB,5139993,11466885,5890936,_wU,3681835,6627303,_wC,758606,11781872,_w3]⟩,⟨[PG,NH,KS,Nf,TJ,_rL,ZL,Me,Ajq,Nw,ME,_rW,AT6],[12,60000,2696052,13232742,3049765,_wE,9907596,12043056,3681835,4418202,681492,2945468,16647262]⟩,⟨[PG,NH,KS,Qi,yX,_rL,Me,AW0,Nw,ME,_rO,_rW,Af2,AT6],[2,10000,_w4,105345,7600623,BkZ,_wx,2697583,_w2,_w5,5457231,11767296,15201246,3509696]⟩,⟨[PG,NH,KS,Qi,yX,_rL,Me,AVa,Nw,ME,_rO,_rW,Af2,AT6],[2,10000,_w4,105345,4903040,BkZ,_wx,2697583,_w2,_w5,5457231,11767296,9806080,3509696]⟩]
private theorem FNY:FQ.AXm 0 DGu=true:=by decide+kernel
private theorem APV (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx DGu i).rs:=FQ.AYZ e 0 DGu FNY i
private abbrev DGv:List FQ.C:=[⟨[PG,NH,KS,Nf,Ol,_rP,ZL,Me,Tt,_rJ,ME,BKB,Aae],[1,X8,PV,5264544,2213577,_ws,ZD,VN,_wJ,_w3,Qx,12645440,7587264]⟩,⟨[PG,NH,KS,Z8,_rU,_rP,_rL,ZL,Me,Nw,UF,ME,BKB,lM],[32,160000,7189472,340179,8303439,29454680,27710856,22273144,32114816,13855428,1685520,1817312,58909360,55421712]⟩,⟨[Z8,_rJ,(_t OB (_k 6)),BXf],[1,8,8,20]⟩,⟨[Nf,_rX,_rJ,(_l (_k 6) OB),(_t (_s (_a (_a OB Os) OK) (_m 2 OX)) (_k 5)),BNp],[15,5,56,14,15,17]⟩,⟨[Nf,_rX,yX,_rJ,(_l (_k 6) OB),(_t AHv (_k 3)),BNp],[15,5,15,56,14,30,17]⟩,⟨[Nf,Ol,_rX,_rP,_rJ,(_l (_k 3) AHv),BNp],[9,14,3,5,56,10,13]⟩,⟨[PG,NH,KS,Ol,_rX,_rL,Me,Nw,ME,_rO,BNp,lM,BCz],[7,35000,1572697,16918745,1471823,29423706,7025116,14711853,397537,18489706,3655499,58847412,33100075]⟩,⟨[PG,NH,KS,Nf,Ol,QH,_rL,Me,Nw,_rJ,ME,_rO,lM],[1,X8,PV,522504,2213577,_wA,1896816,VN,948408,_w3,Qx,334816,_wJ]⟩,⟨[_rJ,AT6,_r2,(_t OB (_k 4))],[2,1,5,2]⟩,⟨[PG,NH,KS,Nf,TJ,lE,ZL,Tt,ME,AT6,_r2,_r3,Ap0],[1,X8,PV,3947234,2791833,VN,ZD,2476322,Qx,2000911,3681835,_wx,4952644]⟩,⟨[PG,NH,KS,Nf,WM,_rN,ZL,Me,Nw,ME,AT6,Abm,BgC],[1,X8,PV,1155401,_wE,_wD,ZD,1319099,_wD,Qx,_w9,631022,631022]⟩,⟨[PG,NH,KS,Qi,_rN,_rP,ZL,Me,Nw,ME,BKB,AT6,Abm,BgC],[4,_wZ,_wL,8303439,8092749,3681835,6248000,12107101,BkZ,_wM,7363670,_wP,11767296,16185498]⟩,⟨[PG,NH,KS,TJ,lE,_rU,ZL,Tt,ME,Bpe,_r2,(_l (_k 4) OB),Bdg],[4,_wZ,_wL,11385684,_wY,2000911,6248000,2119996,_wM,4239992,BLQ,218352,_wU]⟩,⟨[PG,NH,KS,Nf,TJ,lE,_rX,ZL,Tt,ME,Bpe,AT6,Bdg],[8,40000,_wB,21268734,7607324,_wU,736367,CkZ,7292337,_wC,14584674,7170884,_wu]⟩,⟨[PG,NH,KS,Nf,TJ,lE,QH,ZL,Tt,ME,Bpe,AT6,Bdg],[16,_wz,_wl,37382899,15214648,_wu,736367,_wS,13848307,_wm,27696614,Cd9,32114816]⟩,⟨[PG,NH,KS,Nf,WM,_rN,ZL,Me,Nw,ME,BT2,Aaf,AT6],[1,X8,PV,1155401,_wE,_wD,ZD,1319099,_wD,Qx,631022,631022,_w9]⟩,⟨[PG,NH,KS,Qi,_rN,_rX,ZL,Me,Nw,ME,BT2,Aaf,AT6],[8,40000,_wB,13661410,13240030,736367,CkZ,21268734,13976397,_wC,27952794,26480060,7170884]⟩,⟨[PG,NH,KS,Qi,_rN,QH,ZL,Me,Nw,ME,BT2,Aaf,AT6],[16,_wz,_wl,22168251,21325491,736367,_wS,37382899,_w1,_wm,47069184,42650982,Cd9]⟩,⟨[PG,NH,KS,Nf,WM,AS8,lE,ZL,Me,ME,BSX,AT6],[3,15000,_wV,4412736,4418202,_wD,_wD,4686000,2695253,_wW,631022,2531588]⟩,⟨[PG,NH,KS,Nf,Qi,AS8,lE,_rX,ZL,Me,ME,BSX],[8,40000,_wB,13976397,5063176,1792721,2529088,736367,CkZ,5499616,_wC,5058176]⟩,⟨[PG,NH,KS,Nf,Qi,AS8,lE,QH,ZL,Me,ME,BSX],[16,_wz,_wl,_w1,11599086,_wP,6530910,736367,_wS,9526498,_wm,13061820]⟩,⟨[PG,NH,KS,Nf,Ol,_rP,ZL,Me,_rJ,ME,BKB,_rT],[1,X8,PV,vV,2213577,2529088,ZD,VN,CNk,Qx,5058176,_wJ]⟩,⟨[XK,Wy,AWM,UF],[1,128,20,12]⟩,⟨[XK,TJ,Wy,AeB,UF],[1,15,8,5,12]⟩,⟨[Nf,Ol,Wy,AYo,Tt,UF],[1,1,8,2,1,1]⟩,⟨[XK,Wy,_rL,AVN,UF,_rO,_rW],[1,48,20,20,12,20,40]⟩,⟨[PG,NH,KS,Rj,Nf,Qi,BLO,ZL,Me,XA,Tt,ME,XV,AtR],[1,X8,PV,_w3,5264544,2213577,7587264,ZD,VN,_ws,_wJ,Qx,Cd9,15174528]⟩,⟨[PG,NH,KS,Rj,Qi,_rU,_rL,ZL,Me,XA,Nw,ME,XV,lM],[5,25000,_wF,1101738,538797,1316136,4180032,3629968,_wK,5290880,2090016,_wG,2203476,8360064]⟩,⟨[PG,NH,KS,Rj,Qi,_rM,_rL,ZL,Me,XA,Nw,ME,XV,lM],[5,25000,_wF,1101738,5803341,1316136,4180032,3629968,_wK,5290880,2090016,_wG,2203476,8360064]⟩,⟨[PG,NH,KS,XK,Qi,Wy,Me,Adn,Nw,UF,ME,_rO],[5,25000,_wF,845224,20486125,16170922,_wK,CDx,CDx,BkZ,_wG,6899120]⟩,⟨[PG,NH,KS,XK,TJ,Wy,Me,Ajq,Nw,UF,ME,_rO],[5,25000,_wF,2316136,1577555,27938218,_wK,CDx,CDx,vV,_wG,6899120]⟩,⟨[PG,NH,KS,Nf,Qi,Wy,_rU,Me,AW0,ME,_rO],[1,X8,PV,522504,1897441,7379074,237102,VN,1580680,Qx,18680]⟩]
private theorem FNZ:FQ.AXm 0 DGv=true:=by decide+kernel
private theorem AQ6 (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx DGv i).rs:=FQ.AYZ e 0 DGv FNZ i
private abbrev DGw:List FQ.C:=[⟨[PG,NH,KS,Nf,Qi,Wy,_rX,ZL,Me,AW0,ME],[13,65000,2920723,30502752,19924693,76959802,_wJ,13983280,CSg,_ws,738283]⟩,⟨[PG,NH,KS,Nf,Qi,Wy,QH,ZL,Me,AW0,ME],[5,25000,_wF,CDx,17390605,68508970,_w9,1487280,_wK,_ws,_wG]⟩,⟨[Ol,Wy,AVa,_rO],[1,4,1,1]⟩,⟨[PG,NH,KS,Nf,Qi,Wy,_rU,Me,_rR,ME,_rO],[1,X8,PV,522504,316761,CNk,237102,VN,1580680,Qx,18680]⟩,⟨[PG,NH,KS,Nf,Qi,Wy,_rX,ZL,Me,_rR,ME],[13,65000,2920723,30502752,13601973,51668922,_wJ,13983280,CSg,_ws,738283]⟩,⟨[PG,NH,KS,Nf,Qi,Wy,QH,ZL,Me,_rR,ME],[5,25000,_wF,CDx,11067885,43218090,_w9,1487280,_wK,_ws,_wG]⟩,⟨[PG,NH,KS,XK,Ol,WM,_r7,_rL,Ss,Nw,ME,_rO,_rW],[1,X8,PV,_wA,1155401,_wE,2474500,_w2,VN,vV,Qx,1379824,BkZ]⟩,⟨[PG,NH,KS,XK,Qi,_r7,_rL,WM,Ss,Nw,ME,_rO,_rW],[1,X8,PV,_wA,1155401,2474500,_w2,_wE,VN,vV,Qx,1379824,BkZ]⟩,⟨[PG,NH,KS,XK,Qi,_r7,_rL,AWM,Ss,Nw,ME,_rO,_rW],[64,320000,14378944,20969071,73945664,149531596,188276736,BLQ,64229632,94138368,3634624,88308736,376553472]⟩,⟨[PG,NH,KS,XK,TJ,_r7,_rL,AeB,Ss,Nw,ME,_rO,_rW],[4,_wZ,_wL,2000911,6423901,1061596,11767296,3681835,_wY,BkZ,_wM,5519296,_w1]⟩,⟨[PG,NH,KS,XK,Qi,_r7,_rL,AYo,Ss,Nw,ME,_rO,_rW],[2,10000,_w4,632272,3047169,4949000,6620015,736367,_wx,_w2,_w5,3496015,13240030]⟩,⟨[PG,NH,KS,XK,Qi,_r7,_rL,AVN,Ss,Nw,ME,_rO,_rW],[24,120000,5392104,8323631,27729624,50551596,85331116,BLQ,24086112,35301888,1362984,47843116,170662232]⟩,⟨[PG,NH,KS,XK,Qi,_r7,_rL,XA,Ss,Nw,ME,_rO,_rW],[16,_wz,_wl,_wP,33213756,48428404,47069184,BLQ,_wu,_w1,_wm,22077184,94138368]⟩,⟨[PG,NH,KS,XK,Qi,_r7,_rL,Adn,Ss,Nw,ME,_rO,_rW],[16,_wz,_wl,_wP,33213756,26337394,32341844,7363670,_wu,_w1,_wm,22077184,64683688]⟩,⟨[PG,NH,KS,XK,Qi,_r7,_rL,Ajq,Ss,Nw,ME,_rO,_rW],[24,120000,5392104,8323631,20365954,50551596,55876436,7363670,24086112,35301888,1362984,33115776,111752872]⟩,⟨[PG,NH,KS,XK,Qi,_r7,_rL,AW0,Ss,Nw,ME,_rO,_rW],[56,280000,12581576,16967249,94157136,147408404,164742144,BLQ,56200928,82371072,3180296,91997484,329484288]⟩,⟨[PG,NH,KS,XK,Qi,_r7,_rL,AVa,Ss,Nw,ME,_rO,_rW],[2,10000,_w4,632272,3047169,4949000,BkZ,736367,_wx,_w2,_w5,3496015,11767296]⟩,⟨[PG,NH,KS,XK,Qi,_r7,_rL,_rR,Ss,Nw,ME,_rO,_rW],[16,_wz,_wl,_wP,33213756,48428404,47069184,BLQ,_wu,_w1,_wm,36804524,94138368]⟩,⟨[PG,NH,KS,Nf,TJ,Z8,WM,Ss,ME,qW,AZI],[1,X8,PV,vV,_wD,_wA,_wE,VN,Qx,ZD,VN]⟩,⟨[TJ,Z8,yX,AWM,UF,_r8],[16,1,16,4,12,32]⟩,⟨[TJ,Z8,yX,AeB,UF,_r8],[16,1,4,4,12,8]⟩,⟨[Nf,TJ,Z8,yX,AYo,Tt,UF,_r8],[4,16,1,20,8,4,16,40]⟩,⟨[Nf,TJ,Z8,yX,AVN,Tt,UF,_r8],[4,16,1,12,8,4,16,24]⟩,⟨[XA,A08],[1,1]⟩,⟨[PG,NH,KS,Nf,TJ,WM,Z8,Ss,ME,qW,AZI],[1,X8,PV,vV,_wD,_wE,_wA,VN,Qx,ZD,VN]⟩,⟨[PG,NH,KS,Nf,TJ,Z8,yX,Ajq,Ss,Nw,UF,ME,_r8],[16,_wz,_wl,11038592,27808836,7445809,22760660,CkZ,_wu,CkZ,98188,_wm,45521320]⟩,⟨[PG,NH,KS,Nf,TJ,Z8,yX,AW0,Ss,UF,ME,_r8],[16,_wz,_wl,_w1,27808836,7445809,72744660,_wS,_wu,12594188,_wm,145489320]⟩,⟨[PG,NH,KS,Nf,TJ,Z8,yX,AVa,Ss,UF,ME,_r8],[16,_wz,_wl,_w1,27808836,7445809,47752660,_wS,_wu,12594188,_wm,95505320]⟩,⟨[PG,NH,KS,Nf,Ol,Z8,yX,_rR,Ss,ME,AZI,_r8],[16,_wz,_wl,_w1,9679164,_wP,CYA,_wS,_wu,_wm,24893812,20529320]⟩,⟨[_rP,A08,BGL],[1,1,2]⟩,⟨[PG,NH,KS,Nf,Qi,Z8,Ss,ME,qW,AZI,XA],[16,_wz,_wl,_w1,9679164,_wP,_wu,_wm,_wS,24893812,BLQ]⟩,⟨[PG,NH,KS,Nf,TJ,WM,Z8,ME,qW,C8Y],[1,X8,PV,vV,_wD,_wE,_wA,Qx,ZD,VN]⟩]
private theorem FNa:FQ.AXm 0 DGw=true:=by decide+kernel
private theorem AWa (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx DGw i).rs:=FQ.AYZ e 0 DGw FNa i
private abbrev D4Y:List FQ.C:=[⟨[PG,NH,KS,Nf,TJ,AS8,_rU,ME,qW,_r2,C8Y],[4,_wZ,_wL,696948,4336036,704236,1296675,_wM,6248000,BLQ,_wY]⟩,⟨[PG,NH,KS,Nf,Qi,AS8,_rX,ME,qW,_r2,C8Y],[56,280000,12581576,94041147,43029496,16342679,3890025,3180296,87472000,50581760,56200928]⟩,⟨[PG,NH,KS,Nf,Qi,AS8,QH,ME,qW,_r2,C8Y],[8,40000,_wB,11767296,6888028,2705147,259335,_wC,CkZ,8707880,_wU]⟩,⟨[Nf,TJ,Z8,Tt,_rJ,_r2,Aae],[8,8,1,8,8,20,16]⟩,⟨[PG,NH,KS,Nf,AS8,_rX,Me,Nw,ME,qW,RY,AYK],[8,40000,_wB,11447309,1792721,736367,_wU,2529088,_wC,CkZ,7592264,5058176]⟩,⟨[PG,NH,KS,Nf,AS8,QH,Me,Nw,ME,qW,RY,AYK],[16,_wz,_wl,17003682,_wP,736367,_wu,6530910,_wm,_wS,18129996,13061820]⟩,⟨[Nf,Z8,BLO,Tt,_rJ,_r2,AlV,AtR],[8,1,16,8,8,20,8,32]⟩,⟨[WM,Z8,yX,B2F,_r2,AlV],[8,1,8,16,12,8]⟩,⟨[Ol,AS8,_rP,_rJ,Aw9,BLP],[14,3,5,8,10,13]⟩,⟨[PG,NH,KS,Nf,WM,Me,ME,qW,BMZ,AlV],[1,X8,PV,vV,_wE,VN,Qx,ZD,_w9,_wD]⟩,⟨[PG,NH,KS,Nf,TJ,Me,WM,ME,qW,Af0,_rT],[1,X8,PV,vV,_wD,VN,4001822,Qx,ZD,2529088,_ws]⟩,⟨[PG,NH,KS,Nf,Me,AWM,Nw,ME,qW,Af0,_rH,_rT],[3,15000,_wV,3466203,CDw,2000911,946533,_wW,4686000,8641642,1893066,20969071]⟩,⟨[TJ,AeB,Af0,_rT],[3,1,4,4]⟩,⟨[PG,NH,KS,Nf,Ol,Me,AYo,Tt,ME,qW,Af0,_rT],[4,_wZ,_wL,7884559,738867,_wY,4001822,2000911,_wM,6248000,12117263,25290880]⟩,⟨[PG,NH,KS,Nf,Me,AVN,Nw,ME,qW,Af0,_rH,_rT],[1,X8,PV,1155401,VN,2000911,_wD,Qx,ZD,4214488,2631933,8323631]⟩,⟨[PG,NH,KS,Nf,TJ,WM,Me,ME,qW,Af0,_rT],[1,X8,PV,vV,_wD,4001822,VN,Qx,ZD,2529088,_ws]⟩,⟨[PG,NH,KS,Nf,Qi,Me,XA,Nw,ME,qW,_rH,_rT],[1,X8,PV,942735,2213577,VN,2000911,528177,Qx,ZD,CNk,_wP]⟩,⟨[PG,NH,KS,Qi,Me,Adn,Nw,ME,Af0,_rH,_rT,BMZ],[1,X8,PV,2717401,VN,_wT,vV,Qx,961354,1379824,2566165,438911]⟩,⟨[PG,NH,KS,Nf,Z8,Me,Ajq,Nw,ME,Af0,_rH,_rT],[4,_wZ,_wL,1497604,438911,_wY,CNj,4386044,_wM,8467020,2524088,22760660]⟩,⟨[PG,NH,KS,Qi,Me,AW0,Nw,ME,qW,Af0,_rH,_rT],[3,15000,_wV,7468025,CDw,2000911,4412736,_wW,2685089,1173617,8825472,16967249]⟩,⟨[PG,NH,KS,Qi,Me,AVa,Nw,ME,qW,Af0,_rH,_rT],[2,10000,_w4,4311713,_wx,2000911,_w2,_w5,1123089,2116352,BkZ,12645440]⟩,⟨[PG,NH,KS,Nf,Qi,_rU,Me,_rR,Nw,ME,_rH,_rT],[4,_wZ,_wL,2015296,5343020,438911,_wY,6248000,2112708,_wM,4225416,CYA]⟩,⟨[PG,NH,KS,Nf,Qi,_rX,Me,_rR,Nw,ME,_rH,_rT],[12,60000,2696052,10434998,24807280,438911,12043056,18744000,8532679,681492,17065358,48350420]⟩,⟨[PG,NH,KS,Nf,Qi,QH,Me,_rR,Nw,ME,_rH,_rT],[20,100000,4493420,12271035,44271540,438911,20071760,31240000,17147205,1135820,34294410,86436180]⟩,⟨[Nf,XK,TJ,Wy,AVN,Tt,UF],[10,1,10,48,20,10,22]⟩,⟨[PG,NH,KS,Nf,Qi,Wy,_rU,Me,XA,ME,qW],[1,X8,PV,522504,316761,CNk,237102,VN,1580680,Qx,ZD]⟩,⟨[PG,NH,KS,Nf,Qi,Wy,_rX,Me,XA,ME,qW],[13,65000,2920723,30502752,13601973,51668922,_wJ,CSg,_ws,738283,20306000]⟩,⟨[PG,NH,KS,Nf,Qi,Wy,QH,Me,XA,ME,qW],[5,25000,_wF,CDx,11067885,43218090,_w9,_wK,_ws,_wG,7810000]⟩,⟨[PG,NH,KS,Rj,Nf,XK,Qi,Me,Adn,Ss,Nw,ME,XV],[1,X8,PV,BLR,689912,238036,2027489,378788,_wT,624800,_wT,Qx,2052932]⟩,⟨[PG,NH,KS,Nf,Qi,AS8,Wy,Me,Ajq,Ss,Nw,ME],[1,X8,PV,689912,867197,394236,2276066,453152,_wT,550436,_wT,Qx]⟩,⟨[PG,NH,KS,Nf,Qi,AS8,Wy,_rU,Me,AW0,ME],[3,15000,_wV,1616080,5673643,14944,21823398,699164,CDw,4686000,_wW]⟩,⟨[PG,NH,KS,Nf,Qi,Wy,_rX,Me,AW0,ME,qW],[13,65000,2920723,30502752,19924693,76959802,_wJ,CSg,_ws,738283,13983280]⟩]
private theorem Giy:FQ.AXm 0 D4Y=true:=by decide+kernel
private theorem Aer (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx D4Y i).rs:=FQ.AYZ e 0 D4Y Giy i
private abbrev D4Z:List FQ.C:=[⟨[PG,NH,KS,Nf,Qi,Wy,QH,Me,AW0,ME,qW],[5,25000,_wF,CDx,17390605,68508970,_w9,_wK,_ws,_wG,1487280]⟩,⟨[PG,NH,KS,Nf,XK,Ol,Wy,Me,AVa,ME],[1,X8,PV,vV,_wA,1246489,4775266,VN,ZD,Qx]⟩,⟨[PG,NH,KS,Nf,Qi,Wy,_rU,Me,_rR,Ss,ME],[1,X8,PV,518768,294345,BLR,238036,988644,ZD,14944,Qx]⟩,⟨[PG,NH,KS,Nf,Qi,Wy,_rX,Me,Ss,ME,qW],[1,X8,PV,2419320,632897,3585442,_wA,687452,_wA,Qx,ZD]⟩,⟨[PG,NH,KS,Nf,Qi,Wy,QH,Me,Ss,ME,qW],[1,X8,PV,vV,1265169,_w3,_wA,55180,948408,Qx,ZD]⟩,⟨[PG,NH,KS,Nf,XK,TJ,_r7,Ss,Tt,ME,qW,BMa],[4,_wZ,_wL,6620015,_w9,525677,3277985,_wY,736367,_wM,6248000,_wE]⟩,⟨[PG,NH,KS,Nf,XK,TJ,_r7,WM,Ss,ME,qW],[1,X8,PV,vV,_wA,_wD,VN,_wE,VN,Qx,ZD]⟩,⟨[XK,TJ,yX,AWM,UF,_r8],[1,16,16,4,12,32]⟩,⟨[XK,TJ,yX,AeB,UF,_r8],[1,16,4,4,12,8]⟩,⟨[AYo,B52],[1,1]⟩,⟨[Nf,XK,TJ,yX,AVN,Tt,UF,_r8],[4,1,16,12,8,4,16,24]⟩,⟨[PG,NH,KS,Nf,XK,TJ,_r7,Ss,ME,qW,_r5],[4,_wZ,_wL,BkZ,2000911,1262044,9905288,_wY,_wM,6248000,BLQ]⟩,⟨[PG,NH,KS,Nf,TJ,WM,Me,UF,ME,qW,_r6],[1,X8,PV,vV,_wD,4001822,VN,2529088,Qx,ZD,_ws]⟩,⟨[PG,NH,KS,Nf,XK,Qi,Adn,Ss,Nw,UF,ME,_r6],[4,_wZ,_wL,2759648,438911,8109956,CNj,_wY,CNj,2590712,_wM,CYA]⟩,⟨[PG,NH,KS,Nf,XK,TJ,yX,Ajq,Ss,Nw,UF,ME,_r8],[16,_wz,_wl,11038592,7445809,27808836,22760660,CkZ,_wu,CkZ,98188,_wm,45521320]⟩,⟨[PG,NH,KS,Nf,XK,TJ,yX,AW0,Ss,UF,ME,_r8],[16,_wz,_wl,_w1,7445809,27808836,72744660,_wS,_wu,12594188,_wm,145489320]⟩,⟨[PG,NH,KS,Nf,XK,TJ,yX,AVa,Ss,UF,ME,_r8],[16,_wz,_wl,_w1,7445809,27808836,47752660,_wS,_wu,12594188,_wm,95505320]⟩,⟨[PG,NH,KS,Nf,XK,Ol,_r7,yX,_rR,Ss,ME,_r8],[16,_wz,_wl,_w1,_wP,9679164,24893812,CYA,_wS,_wu,_wm,20529320]⟩,⟨[PG,NH,KS,Nf,XK,TJ,WM,_r7,Ss,ME,qW],[1,X8,PV,vV,_wA,_wD,_wE,VN,VN,Qx,ZD]⟩,⟨[PG,NH,KS,Nf,Qi,_r7,Ss,Nw,ME,qW,B52,XA],[4,_wZ,_wL,1561839,19707027,23510689,_wY,_wP,_wM,6248000,_w3,25290880]⟩,⟨[PG,NH,KS,Nf,XK,TJ,_rM,Ss,Tt,ME,qW,BMa],[16,_wz,_wl,13368120,1780191,2102708,3277985,_wu,2945468,_wm,_wS,5890936]⟩,⟨[PG,NH,KS,Nf,XK,TJ,yX,WM,Ss,ME,qW,_r8],[3,15000,_wV,4412736,1199305,5964473,_wK,12446906,CDw,_wW,4686000,10035880]⟩,⟨[PG,NH,KS,XK,TJ,_rM,yX,Me,Adn,Nw,ME,_r8,_r5],[4,_wZ,_wL,2090177,1254756,689912,9364712,_wY,CNj,CNj,_wM,18729424,27194188]⟩,⟨[PG,NH,KS,Nf,Ol,_rM,yX,Me,_rR,Ss,ME,_r8],[16,_wz,_wl,6247356,9679164,_wP,CYA,7606576,_wS,8450832,_wm,20529320]⟩,⟨[PG,NH,KS,Nf,XK,TJ,WM,_rM,Ss,ME,qW],[1,X8,PV,467324,65239,_wD,_wE,250897,VN,Qx,ZD]⟩,⟨[PG,NH,KS,Nf,Qi,Ss,Nw,ME,qW,B52,XA,AZI],[4,_wZ,_wL,1561839,19707027,_wY,_wP,_wM,6248000,_w3,25290880,23510689]⟩,⟨[PG,NH,KS,Nf,Qi,_rM,Bpc,Me,ME,qW,XA],[1,X8,PV,522504,1265169,237102,CNk,VN,Qx,ZD,1580680]⟩,⟨[PG,NH,KS,Nf,TJ,_rM,(_l (_k 0) (_s (_k 0) OX)),Me,ME,qW,Af0],[1,X8,PV,206368,_wD,_wA,_wE,VN,Qx,ZD,_w9]⟩,⟨[PG,NH,KS,Qi,_rM,(_l (_k 0) (_s (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX)) (_k 5))),Me,Nw,ME,qW,XA,_rH],[32,160000,7189472,34056516,8092749,550869,32114816,14698188,1817312,49984000,29454680,29396376]⟩,⟨[PG,NH,KS,TJ,_rM,BSZ,Me,Tt,ME,qW,Af0,(_t (_s (_a Rw (_m 4 OX)) Os) (_k 2))],[16,_wz,_wl,2102708,6620015,1561839,_wu,2945468,_wm,_wS,29425528,5890936]⟩,⟨[PG,NH,KS,Qi,_rM,Z8,Me,Nw,ME,qW,Amu,_rH],[1,X8,PV,419945,183864,132272,VN,735456,Qx,ZD,_wE,vV]⟩,⟨[PG,NH,KS,Qi,_rM,BSZ,Me,ME,qW,_rZ,XA],[1,X8,PV,2136009,367728,174168,VN,Qx,ZD,2449698,2451520]⟩]
private theorem Giz:FQ.AXm 0 D4Z=true:=by decide+kernel
private theorem AZY (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx D4Z i).rs:=FQ.AYZ e 0 D4Z Giz i
private abbrev D4a:List FQ.C:=[⟨[PG,NH,KS,Qi,_rM,(_l (_k 0) (_s QN (_k 1))),Z8,Me,ME,qW,XA],[16,_wz,_wl,9679164,2209101,14698188,2112708,_wu,_wm,_wS,BLQ]⟩,⟨[PG,NH,KS,Nf,Qi,_rM,Wy,Me,ME,qW,XA],[1,X8,PV,522504,1265169,237102,CNk,VN,Qx,ZD,1580680]⟩,⟨[Bve,KS,Oi,AX3,WE,WM,Qi,Me,ME],[1,PV,jH,_wk,_wq,CDy,_wQ,_ww,Qx]⟩,⟨[Bve,KS,Oi,WE,_rY,Ol,_r1,Me,ME,_r2],[7,1572697,10329984,11549997,7928966,1353457,CH0,6857116,397537,_wI]⟩,⟨[Bve,KS,Oi,_rY,Ol,ATd,Ss,ME,_rT,Axk],[1,PV,jH,_wq,_wQ,1544700,CH0,Qx,_wI,1234901]⟩,⟨[Bve,KS,Oi,AX3,_rY,Ol,Ss,ME,_rT,Ay4],[2,_w4,_w0,386175,5565418,386702,1959176,_w5,4897940,619598]⟩,⟨[Bve,KS,Oi,AX3,Ol,ATd,Ss,ME,_rT,AZH],[8,_wB,11805696,1234901,1546808,2478392,10315096,_wC,25787740,22261672]⟩,⟨[AX5,KS,Oi,WE,WM,Qi,Me,UF,ME,_rT],[1,PV,jH,_wq,4017610,_wQ,_ww,CH0,Qx,_wI]⟩,⟨[AX5,KS,Oi,WE,WM,Qi,lE,ATd,ME,AYJ,BCz],[1,PV,jH,_wq,4017610,_wQ,CH0,1544700,Qx,5048576,_wI]⟩,⟨[AX5,KS,Oi,WE,WM,Qi,Me,ME,BGM],[1,PV,jH,_wq,CDy,_wQ,_ww,Qx,CDv]⟩,⟨[AX5,KS,WE,WM,Qi,lE,Nw,ME,Bvf,AXd,_r3,AYK],[1,PV,_wq,4017610,1738051,_ww,1544700,Qx,_wI,68988,1959176,3089400]⟩,⟨[AX5,KS,WE,TJ,WM,_rE,Ss,Tt,ME,Nf,Apz],[1,PV,_wq,786237,CDy,_wk,_ww,_ww,Qx,2455300,1959176]⟩,⟨[AX5,KS,WE,WM,Qi,_rE,_rN,Me,Nw,ME,_rH,AwN],[1,PV,_wq,CDy,1669063,_wk,jH,2455300,jH,Qx,_w0,_w0]⟩,⟨[AX5,KS,WE,WM,Qi,Ast,lE,Me,ME,Nf,_r3],[1,PV,_wq,CDy,_wQ,_wk,_wk,664052,Qx,jH,631072]⟩,⟨[AX5,KS,WE,WM,Qi,lE,ATd,ME,Nf,AYJ,BCz],[1,PV,_wq,4017610,_wQ,CH0,1544700,Qx,jH,5048576,_wI]⟩,⟨[AX5,KS,Oi,_rY,Ol,_rE,Ss,UF,ME,_r6],[8,_wB,11805696,22261672,1546808,1234901,7836704,2478392,_wC,25787740]⟩,⟨[AX5,KS,WE,Axk,_rG,Ss,Nw,ME,_rH,BMY,A08],[3,_wV,8348127,24122366,7269311,2938764,4427136,_wW,8854272,6241732,12276500]⟩,⟨[AX5,KS,Oi,_rY,Ay4,Ol,Me,ME,BMY],[1,PV,jH,_wq,_wO,_wQ,_ww,Qx,CDv]⟩,⟨[AX5,KS,Oi,AZH,Ol,Wy,Me,ME,BMY],[1,PV,jH,_wq,_wQ,_wO,_ww,Qx,CDv]⟩,⟨[AX5,KS,Oi,WE,_rY,Ol,_r1,Me,ME,_r2],[7,1572697,10329984,11549997,7928966,1353457,CH0,6857116,397537,_wI]⟩,⟨[AX5,KS,_rY,Ol,Me,Ss,Nw,ME,_rH,XA,_rT],[2,_w4,5565418,4573027,1096925,862251,_w0,_w5,5902848,1234901,11386539]⟩,⟨[AX5,KS,Afa,WE,_rY,Ol,Aqx,Ss,UF,ME],[1,PV,_wk,_wO,CDy,_wQ,jH,_ww,496124,Qx]⟩,⟨[Bpb,KS,Nf,_r4,WE,WM,Qi,Me,ME],[1,PV,jH,_wk,_wq,CDy,_wQ,_ww,Qx]⟩,⟨[Bpb,KS,Nf,_r4,_rY,Ay4,Ol,Me,ME],[1,PV,jH,_wk,_wq,_wO,_wQ,_ww,Qx]⟩,⟨[Bpb,KS,Bpc,Nf,_r4,AZH,Ol,Me,ME],[1,PV,_wO,jH,_wk,_wq,_wQ,_ww,Qx]⟩,⟨[Bpb,KS,(_l (_k 0) (_s OK (_k 2))),Nf,_r4,_rY,Ol,AtS,Me,ME],[8,_wB,25787740,11805696,1234901,22261672,1546808,10315096,7836704,_wC]⟩,⟨[Bpb,KS,CrZ,_r4,WE,_rY,Ol,Asu,Me,ME,AYK],[1,PV,jH,_wk,_wO,CDy,1669063,jH,_ww,Qx,_w0]⟩,⟨[_rS,KS,Nf,XK,WE,TJ,Ss,ME,A08,Amu],[3,_wV,4427136,1191505,8348127,4317887,2938764,_wW,4897940,12316670]⟩,⟨[_rS,KS,Nf,XK,_rY,Ay4,Me,ME,RY],[1,PV,jH,_wk,_wq,_wO,_ww,Qx,_wQ]⟩,⟨[_rS,KS,Nf,XK,AZH,Me,ME,RY,_rZ],[1,PV,jH,_wk,_wq,_ww,Qx,_wQ,_wO]⟩,⟨[_rS,KS,Nf,_rY,Ay4,Z8,Me,ME,RY],[1,PV,jH,_wq,_wO,_wk,_ww,Qx,_wQ]⟩,⟨[_rS,KS,Nf,AZH,Z8,Me,ME,RY,_rZ],[1,PV,jH,_wq,_wk,_ww,Qx,_wQ,_wO]⟩]
private theorem Gi0:FQ.AXm 0 D4a=true:=by decide+kernel
private theorem Aa2 (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx D4a i).rs:=FQ.AYZ e 0 D4a Gi0 i
private abbrev D4b:List FQ.C:=[⟨[_rS,KS,Nf,XK,_rY,Ss,UF,ME,RY,_r6],[8,_wB,11805696,1234901,22261672,7836704,2478392,_wC,1546808,25787740]⟩,⟨[_rS,KS,Nf,WE,Wy,_rU,Me,ME,RY,XA],[1,PV,529104,_wq,1030966,236652,_ww,Qx,824423,1577680]⟩,⟨[_rS,KS,Nf,WE,Wy,_rX,Me,ME,RY,XA],[1,PV,2349504,_wq,3943606,291264,_ww,Qx,1552583,485440]⟩,⟨[_rS,KS,Nf,WE,Wy,QH,Me,ME,RY,XA],[5,_wF,7378560,13913545,43019150,CDv,4897940,_wG,13588195,_wI]⟩,⟨[_rS,KS,Nf,WE,_rV,Z8,_rU,ME,RY,XA],[16,_wl,14651460,44523344,15673408,2061932,2239983,_wm,9066904,14933220]⟩,⟨[_rS,KS,Nf,WE,_rV,Z8,_rX,ME,RY,XA],[112,25163152,192159540,311663408,109713856,25633439,8959932,6360592,63468328,14933220]⟩,⟨[_rS,KS,Nf,WE,_rV,Z8,QH,ME,RY,XA],[80,17973680,118056960,222616720,78367040,21509575,2986644,4543280,45334520,14933220]⟩,⟨[_rS,KS,Nf,WE,_rV,Wy,_rU,ME,RY,XA],[1,PV,529104,_wq,_ww,1030966,236652,Qx,824423,1577680]⟩,⟨[_rS,KS,Nf,WE,_rV,Wy,_rX,ME,RY,XA],[1,PV,2349504,_wq,_ww,3943606,291264,Qx,1552583,485440]⟩,⟨[_rS,KS,Nf,WE,_rV,Wy,QH,ME,RY,XA],[5,_wF,7378560,13913545,4897940,43019150,CDv,_wG,13588195,_wI]⟩,⟨[_rS,KS,Nf,XK,WE,_rV,_r7,ME,RY,XA],[16,_wl,23611392,4301915,44523344,15673408,8959932,_wm,18026836,14933220]⟩,⟨[_rS,KS,Nf,WE,Z8,Ss,ME,RY,XA,AZI],[16,_wl,23611392,44523344,4301915,15673408,_wm,18026836,14933220,24633340]⟩,⟨[_rS,KS,WE,AS8,_rU,Me,Nw,ME,RY,_rH,Amu],[7,1572697,19478963,1048576,1160176,6857116,5689280,397537,5547761,11378560,10453254]⟩,⟨[_rS,KS,WE,Z8,_rN,Me,Nw,ME,RY,_rH,Amu,AwN],[1,PV,_wq,_wk,jH,2455300,jH,Qx,1669063,_w0,CDy,_w0]⟩,⟨[_rS,KS,Nf,WE,AS8,Me,Nw,ME,RY,AYK,Amu],[1,PV,1160176,_wq,_wk,_ww,_wk,Qx,1455495,631072,CDy]⟩,⟨[_rS,KS,BMX,Nf,WE,lE,ATd,ME,RY,Amu,AYJ,BPZ],[1,PV,_wI,jH,_wq,CH0,1544700,Qx,_wQ,4017610,5048576,12621440]⟩,⟨[_rS,KS,_rJ,Nf,WE,QH,Me,Nw,ME,RY,_rH],[1,PV,8603830,529104,_wq,_wk,_ww,946608,Qx,2717639,1893216]⟩,⟨[_rS,KS,Nf,WE,_rU,Me,ME,RY,XA,_rZ],[1,PV,529104,_wq,236652,_ww,Qx,824423,1577680,1030966]⟩,⟨[_rS,KS,Nf,WE,_rX,Me,ME,RY,XA,_rZ],[1,PV,2349504,_wq,291264,_ww,Qx,1552583,485440,3943606]⟩,⟨[_rS,KS,Nf,WE,QH,Me,ME,RY,XA,_rZ],[5,_wF,7378560,13913545,CDv,4897940,_wG,13588195,_wI,43019150]⟩,⟨[_rS,KS,Nf,WE,Wy,_rM,Me,ME,RY,XA],[1,PV,529104,_wq,1030966,236652,_ww,Qx,1771031,1577680]⟩,⟨[_rS,KS,Nf,XK,WE,_rV,_rM,ME,RY,XA],[16,_wl,14651460,2061932,44523344,15673408,2239983,_wm,18026836,14933220]⟩,⟨[_rS,KS,WE,Z8,_rM,Me,Nw,ME,RY,_rH,Amu],[1,PV,_wq,131072,184464,_ww,737856,Qx,931207,jH,CDy]⟩,⟨[_rS,KS,Nf,WE,_rM,Me,ME,RY,XA,_rZ],[1,PV,529104,_wq,236652,_ww,Qx,1771031,1577680,1030966]⟩,⟨[_rS,KS,Nf,WE,Ol,WM,_rV,Z8,ME],[1,PV,jH,_wq,_wQ,CDy,_ww,_wk,Qx]⟩,⟨[_rS,KS,XK,WE,Ol,WM,_rV,_r7,Nw,ME,_rH],[1,PV,_wk,_wq,1669063,CDy,_ww,jH,jH,Qx,_w0]⟩,⟨[_rS,KS,WE,WM,Z8,Ss,Nw,ME,AlV,_rH,CDu],[3,_wV,8348127,24122366,1560433,2938764,4427136,_wW,7269311,8854272,12276500]⟩,⟨[_rS,KS,Nf,WE,Ol,WM,Me,ME,BMZ],[1,PV,jH,_wq,_wQ,CDy,_ww,Qx,CDv]⟩,⟨[_rS,KS,WE,Ol,WM,Me,Nw,UF,ME,_rH,_rT],[1,PV,_wq,1669063,4017610,_ww,jH,1048576,Qx,_w0,_wI]⟩]
private theorem Gi1:FQ.AXm 0 D4b=true:=by decide+kernel
private theorem Adk (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx D4b i).rs:=FQ.AYZ e 0 D4b Gi1 i
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ufn.vA
open ubQ.Jet60
private theorem BJ0 (x:ℤ):0<=x -x/\ 0<= -(x -x):=by omega
private theorem Buy (a ρ τ:ℤ):0<=(8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ/\ 0<= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
private theorem CMV (a y ρ τ:ℤ):0<=(a+y+ρ-2*τ)-a-y-ρ+2*τ/\ 0<= -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
private theorem CRn (a ρ τ:ℤ):0<=(8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)/\ 0<= -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
private theorem Cc8 (a:ℤ):0<=(a%2)-a+2*(a/2)/\ 0<= -((a%2)-a+2*(a/2)):=by omega
private theorem Buz (a:ℤ):0<=(a%2)/\ 0<=1-(a%2):=by omega
private theorem Bu0 {a:ℤ} (h:0<=a):0<=a-(a%2):=by omega
private theorem Cp2 (x:ℤ):0<=x-2*(x/2)/\ 0<=1-x+2*(x/2):=by omega
private theorem Orb {x:ℤ} (h:(2:ℤ)∣x):0<=x-2*(x/2)/\ 0<= -(x-2*(x/2)):=by omega
private theorem OlB {x:ℤ} (h:(2:ℤ)∣x):0<=x-2*(x/2)/\ 0<=2*(x/2)-x:=by omega
private theorem Ihu (x:ℤ):0<=(x/2)-2*(x/4)/\ 0<=1-(x/2)+2*(x/4):=by omega
private theorem Ox5 {x y:ℤ} (h:x=y):0<=x-y/\ 0<= -(x-y):=by omega
private theorem Bui {a H y t:ℤ} (h:2*t=a+H+y):0<=2*t-a-H-y/\ 0<=a+H+y-2*t:=by omega
private theorem CWs (τ:ℤ):0<=(SB 1 τ):=by unfold SB W5;split_ifs<;>omega
private theorem D1l (τ:ℤ):0<=(SB 1 τ)-τ+1:=by unfold SB W5;split_ifs<;>omega
private theorem D1m {τ:ℤ} (h:0<=τ):0<=1-τ \/0<=τ-3 \/0<=(SB 1 τ)-τ:=by unfold SB W5;split_ifs<;>omega
private theorem BYv (τ:ℤ):0<=(SB 2 τ):=by unfold SB W5;split_ifs<;>omega
private theorem Cct (τ:ℤ):0<=(SB 2 τ)-τ+2:=by unfold SB W5;split_ifs<;>omega
private theorem B9H (τ:ℤ):0<=3-τ \/0<=τ-5 \/0<=(SB 2 τ)-τ:=by unfold SB W5;split_ifs<;>omega
private theorem CMC (τ:ℤ):0<=7-τ \/0<=τ-9 \/0<=(SB 2 τ)-τ:=by unfold SB W5;split_ifs<;>omega
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
def DPO:SK:=⟨6291243,3014490,3936928,1003588,56791,279000,224671⟩
private theorem L6 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 0 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:True):
 0<=315536*((8*a+20*ρ-8*τ))+1475712*(H)-191351*(y)-1477322*(τ)+2766709*((SB 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))+6291243:=by
 let _E:List Int:=[τ,a,y,ρ,H,a % 2,i,m,0,0,0,0,0,SB 1 τ]
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,OJ⟩:=s.z rfl
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have f0:=Buy a ρ τ
 have f1:=CMV a y ρ τ
 have f4:=Buz a
 have f5:=Bu0 ha
 have f7:0<=a:=ha
 have f9:0<=i:=hn
 have MX:0<=m:=mn
 have Pt:=Cp2 τ
 have ZO:=Cp2 ρ
 have Mv:0<=H+1:=OD mh
 have Qf:0<=(8*a+20*ρ-8*τ)+12:=OD d
 have Rc:=CWs τ
 have TZ:=D1l τ
 have W8 : 0 <= y /\ 0 <= 1-y := by clear * - hy;split_ifs at hy <;> omega
 have MQ : 0 <= -τ /\ 0 <= -y \/ 0 <= τ-1 /\ 0 <= y-1 := by clear * - hy;split_ifs at hy <;> omega
 have Ko:0<= -τ \/0<=(8*a+20*ρ-8*τ)+4*H-4*a+16 \/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+13 \/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+20:=OD hp
 have Om:0<=τ-1 \/0<=(8*a+20*ρ-8*τ)-a+13:=OD OJ
 have RF:0<= -τ \/0<=(8*a+20*ρ-8*τ)-a \/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(16):=OD OJ
 have SU:=CWs τ
 have ALO:=Bui s.ADk
 have ANa:0<=τ:=by exact s.ht
 have BCD:=D1m s.ht
 by_contra! bad64
 have KG:0<= -1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)-191351*(y)-1477322*(τ)+2766709*((SB 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))+6291243):=OD bad64
 obtain MQ|MQ:=MQ
 .exact VU _E 0 KG MX Mv Qf Rc MQ.1 MQ.2 f4.2 f9
 .obtain mZ|mZ:=lt_or_ge ρ 0
  .obtain RF|RF|RF:=RF
   .exact VU _E 1 MQ.1 RF
   .exact VU _E 2 KG MX Mv Rc TZ W8.2 RF f4.2 f9 mZ
   .first | linarith only[KG,MX,Qf,Rc,W8,MQ,RF,f4,f9,mZ] | (unfold SB W5 at bad64;split_ifs at bad64<;>omega)
  .exact VU _E 3 KG MX Mv Qf TZ W8.2 f5 f7 f9 mZ
private theorem L7 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 1 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:True):
 0<=315536*((8*a+20*ρ-8*τ))+1475712*(H)-191351*(y)-1477322*(τ)+2766709*((SB 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))+3014490:=by
 let _E:List Int:=[τ,a,y,ρ,H,a % 2,i,m,t,0,0,0,0,SB 1 τ,a/2]
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.ADk
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,OJ,pos,first,tr⟩:=s.o rfl
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have f0:=Buy a ρ τ
 have f1:=CMV a y ρ τ
 have f2:=CRn a ρ τ
 have f3:=Cc8 a
 have f4:=Buz a
 have f5:=Bu0 ha
 have f6:0<=2*t-a-H-y/\ 0<= -(2*t-a-H-y):=OD tt0
 have f7:0<=a:=ha
 have f8:0<=τ:=ht
 have f9:0<=i:=hn
 have MX:0<=m:=mn
 have Pt:=Cp2 τ
 have Mv:0<=H+1:=OD mh
 have Qf:0<=(8*a+20*ρ-8*τ)+8:=OD d
 have Rc:=CWs τ
 have TZ:=D1l τ
 have OO : 0 <= 1-τ \/ 0 <= τ-3 \/ 0 <= (SB 1 τ)-τ := by clear * -; unfold SB W5;split_ifs <;> omega
 have W8 : 0 <= y /\ 0 <= 1-y := by clear * - hy;split_ifs at hy <;> omega
 have MQ : 0 <= -τ /\ 0 <= -y \/ 0 <= τ-1 /\ 0 <= y-1 := by clear * - hy;split_ifs at hy <;> omega
 have Ko:0<= -τ \/0<=(8*a+20*ρ-8*τ)+4*H-4*a+12 \/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+11 \/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+15:=OD hp
 have Om:0<=τ-1 \/0<=(8*a+20*ρ-8*τ)-a+11:=OD OJ
 have RF:0<= -τ \/0<=(8*a+20*ρ-8*τ)-a \/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(12):=OD OJ
 have Xt:0<=(8*a+20*ρ-8*τ)+7 \/0<=H-a-1/\ 0<=τ-1:=OE d pos
 have PA:0<=(8*a+20*ρ-8*τ)-(-3) \/0<=(-5)-(8*a+20*ρ-8*τ) \/0<=τ-(1) \/0<=(-1)-τ \/0<=a-(8) \/0<=(6)-a \/0<=H-5:=OD first
 have SU:=CWs τ
 have ALO:=Bui s.ADk
 have ANa:0<=τ:=by exact s.ht
 have BCD:=D1m s.ht
 by_contra! bad64
 have KG:0<= -1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)-191351*(y)-1477322*(τ)+2766709*((SB 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))+3014490):=OD bad64
 obtain MQ|MQ:=MQ
 .obtain Xt|Xt:=Xt
  .obtain hh2|hh2:=lt_or_ge H 0
   .obtain Vw|Vw:=lt_or_ge t 0
    .exact VU _E 4 Mv W8.1 f6.1 f7 Vw
    .obtain SX|SX:=lt_or_ge (a/2) 1
     .obtain hh5|hh5:=lt_or_ge ρ 0
      .exact VU _E 5 Xt f3.1 f4.2 f8 SX hh5
      .exact VU _E 6 KG MX Mv Rc MQ.1 MQ.2 f4.2 f7 f9 hh5
     .obtain hh5|hh5:=lt_or_ge t 1
      .exact VU _E 7 Mv W8.1 f3.2 f4.1 f6.1 SX hh5
      .obtain hh6|hh6:=lt_or_ge (a/2) 2
       .obtain hh7|hh7:=lt_or_ge (2*a+5*ρ-2*τ) 0
        .obtain hh8|hh8:=lt_or_ge ρ (-1)
         .exact VU _E 8 Xt f3.1 f4.2 f8 hh6 hh8
         .exact VU _E 9 KG MX Mv Rc MQ.1 MQ.2 f3.2 f4.1 f9 SX hh8
        .exact VU _E 10 KG MX Mv Rc MQ.1 MQ.2 f4.2 f9 hh7
       .obtain hh7|hh7:=lt_or_ge t 2
        .exact VU _E 11 Mv W8.1 f3.2 f4.1 f6.1 hh6 hh7
        .obtain hh8|hh8:=lt_or_ge (a/2) 3
         .obtain hh9|hh9:=lt_or_ge (2*a+5*ρ-2*τ) 0
          .obtain vB|vB:=lt_or_ge ρ (-2)
           .exact VU _E 12 Xt f3.1 f4.2 f8 vB hh8
           .exact VU _E 13 KG MX Rc MQ.1 MQ.2 f3.2 f6.2 f9 vB hh2 hh6 hh7
          .exact VU _E 10 KG MX Mv Rc MQ.1 MQ.2 f4.2 f9 hh9
         .obtain hh9|hh9:=lt_or_ge t 3
          .exact VU _E 14 Mv W8.1 f3.2 f4.1 f6.1 hh8 hh9
          .obtain Om|Om:=Om
           .exact VU _E 15 MQ.1 Om
           .obtain AGi|AGi:=lt_or_ge (2*a+5*ρ-2*τ) 0
            .obtain PA|PA|PA|PA|PA|PA|PA:=PA
             .exact VU _E 16 PA AGi
             .exact VU _E 17 MQ.2 Om PA f6.2 hh2 hh9
             .exact VU _E 15 MQ.1 PA
             .exact VU _E 18 PA f8
             .exact VU _E 19 Om PA AGi
             .exact VU _E 20 MQ.2 PA f6.2 hh2 hh9
             .exact VU _E 21 PA hh2
            .exact VU _E 10 KG MX Mv Rc MQ.1 MQ.2 f4.2 f9 AGi
   .obtain Vw|Vw:=lt_or_ge t 1
    .exact VU _E 22 KG MX Rc W8.1 MQ.1 Xt f5 f6.1 f9 hh2 Vw
    .obtain SX|SX:=lt_or_ge (a/2) 1
     .exact VU _E 23 KG MX Rc MQ.1 MQ.2 Xt f3.1 f4.2 f6.2 f9 Vw SX
     .obtain hh5|hh5:=lt_or_ge ρ (-1)
      .obtain Om|Om:=Om
       .exact VU _E 15 MQ.1 Om
       .obtain hh7|hh7:=lt_or_ge (a/2) 2
        .exact VU _E 24 Xt f3.1 f4.2 f8 hh5 hh7
        .exact VU _E 25 KG MX Rc MQ.1 MQ.2 Om f3.2 f4.2 f9 hh2 hh7
      .exact VU _E 26 KG MX Rc MQ.1 MQ.2 f3.2 f4.1 f9 hh2 SX hh5
  .exact VU _E 15 MQ.1 Xt.2
 .obtain Xt|Xt:=Xt
  .obtain hh2|hh2:=lt_or_ge t 1
   .obtain Vw|Vw:=lt_or_ge (2*a+5*ρ-2*τ) (-1)
    .exact VU _E 27 Xt Vw
    .obtain SX|SX:=lt_or_ge ρ 1
     .exact VU _E 28 Mv MQ.1 MQ.2 Xt f6.1 hh2 SX
     .exact VU _E 29 KG MX Mv TZ W8.2 Xt f5 f7 f9 SX
   .obtain Vw|Vw:=lt_or_ge (2*a+5*ρ-2*τ) (-1)
    .exact VU _E 27 Xt Vw
    .obtain SX|SX:=lt_or_ge (a+y+ρ-2*τ) 0
     .obtain OO|OO|OO:=OO
      .exact VU _E 30 KG MX Rc OO MQ.2 f5 f6.2 f9 hh2 Vw SX
      .exact VU _E 31 KG MX Mv TZ OO W8.2 f4.2 f9 Vw
      .exact _c1 _E 0 KG MX Mv OO W8.2 MQ.1 f4.2 f9 Vw
     .obtain hh5|hh5:=lt_or_ge ρ 0
      .obtain RF|RF|RF:=RF
       .exact VU _E 1 MQ.1 RF
       .exact _c1 _E 1 KG MX Mv Rc TZ W8.2 RF f4.2 f9 hh5
       .first | linarith only[KG,MX,Rc,W8,MQ,RF,f4,f9,Vw,hh5] | (unfold SB W5 at bad64;split_ifs at bad64<;>omega)
      .exact _c1 _E 2 KG MX TZ W8.2 f4.2 f5 f6.2 f9 hh2 SX hh5
  .exact _c1 _E 3 KG MX Qf Rc TZ W8.2 Xt.1 f5 f7 f9
private theorem L8 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 2 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:True):
 0<=315536*((8*a+20*ρ-8*τ))+1475712*(H)-191351*(y)-1477322*(τ)+2766709*((SB 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))-279000*(if (1:ℤ)<=a then (1:ℤ) else 0)+0:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,OJ,pos,mi,tr,no4⟩:=s.d rfl
 have hp:=s.umi
 have f0:=Buy a ρ τ
 have f2:=CRn a ρ τ
 have f3:=Cc8 a
 have f4:=Buz a
 have f5:=Bu0 ha
 have f7:0<=a:=ha
 have f9:0<=i:=hn
 have MX:0<=m:=mn
 have Mv:0<=H:=OD mh
 have Qf:0<=(8*a+20*ρ-8*τ):=OD d
 have Rc:=CWs τ
 have TZ:=D1l τ
 have W8 : 0 <= y /\ 0 <= 1-y := by clear * - hy;split_ifs at hy <;> omega
 have MQ : 0 <= -τ /\ 0 <= -y \/ 0 <= τ-1 /\ 0 <= y-1 := by clear * - hy;split_ifs at hy <;> omega
 have Ko:0<= -τ \/0<=(8*a+20*ρ-8*τ)+4*H-4*a+(-4) \/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+3 \/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+5:=OD hp
 have Uw:0<=(8*a+20*ρ-8*τ)-a+0 \/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(-4):=OD OJ
 have Xt:0<= -a/\ 0<= -(if (1:ℤ)<=a then (1:ℤ) else 0) \/0<=a-1/\ 0<=(if (1:ℤ)<=a then (1:ℤ) else 0)-1/\ 0<=1-(if (1:ℤ)<=a then (1:ℤ) else 0):=by split_ifs<;>omega
 have PA:0<=1-(if (1:ℤ)<=a then (1:ℤ) else 0):=by split_ifs<;>omega
 have SU:=CWs τ
 have ALO:=Bui s.ADk
 have ANa:0<=τ:=by exact s.ht
 have BCD:=D1m s.ht
 by_contra! bad64
 have KG:0<= -1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)-191351*(y)-1477322*(τ)+2766709*((SB 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))-279000*(if (1:ℤ)<=a then (1:ℤ) else 0)+0):=OD bad64
 obtain Xt|Xt:=Xt
 .obtain MQ|MQ:=MQ
  .linarith only[KG,MX,Mv,Qf,Rc,MQ,Xt,f5,f9]
  .obtain Ko|Ko|Ko|Ko:=Ko
   .exact VU [τ] 1 MQ.1 Ko
   .obtain Vw|Vw:=lt_or_ge ρ 1
    .linarith only[Qf,MQ,Xt,Vw]
    .linarith only[KG,MX,Mv,Qf,TZ,W8,Xt,f5,f7,f9,Vw]
   .linarith only[KG,MX,Mv,Rc,W8,MQ,Ko,Xt,f4,f7,f9]
   .linarith only[KG,MX,Mv,Rc,W8,MQ,Ko,Xt,f4,f7,f9]
 .obtain MQ|MQ:=MQ
  .obtain Uw|Uw:=Uw
   .obtain Vw|Vw:=lt_or_ge t 1
    .linarith only[ALO,Mv,W8,Xt,Vw]
    .obtain SX|SX:=lt_or_ge ρ 0
     .obtain hh5|hh5:=lt_or_ge t 2
      .exact _c1 [τ,a,y,ρ,H,0,0,0,t] 4 ALO.1 ANa Mv Qf W8.1 SX hh5
      .obtain hh6|hh6:=lt_or_ge (a/2) 2
       .linarith only[KG,MX,ALO,Qf,Rc,MQ,PA,f3,f4,f9,hh5,hh6]
       .linarith only[KG,MX,Mv,Rc,MQ,Uw,PA,f3,f4,f9,hh6]
     .linarith only[KG,MX,Mv,Rc,MQ,Xt,PA,f4,f9,SX]
   .linarith only[KG,MX,Mv,Rc,MQ,Uw,Xt,PA,f4,f9]
  .obtain Uw|Uw:=Uw
   .obtain Ko|Ko|Ko|Ko:=Ko
    .exact VU [τ] 1 MQ.1 Ko
    .obtain SX|SX:=lt_or_ge H 2
     .obtain hh5|hh5:=lt_or_ge t 2
      .obtain hh6|hh6:=lt_or_ge (a%2) 1
       .linarith only[KG,MX,Mv,Rc,TZ,W8,Ko,Xt,PA,f9,hh6]
       .obtain hh7|hh7:=lt_or_ge ρ 1
        .exact _c1 [τ,a,y,ρ,H,0,0,0,t] 5 ALO.1 Mv MQ.1 MQ.2 Uw hh5 hh7
        .linarith only[KG,MX,Mv,Qf,TZ,W8,Xt,PA,f4,f9,hh7]
      .linarith only[KG,MX,ALO,Rc,TZ,W8,Ko,PA,f4,f9,SX,hh5]
     .first | linarith only[KG,MX,Qf,Rc,TZ,W8,PA,f4,f9,SX] | (unfold SB W5 at bad64;split_ifs at bad64<;>omega)
    .linarith only[KG,MX,Mv,Rc,W8,MQ,Ko,Xt,PA,f4,f9]
    .linarith only[KG,MX,Mv,Rc,W8,MQ,Ko,Xt,PA,f4,f9]
   .obtain Vw|Vw:=lt_or_ge H 2
    .obtain SX|SX:=lt_or_ge t 2
     .obtain hh5|hh5:=lt_or_ge (a%2) 1
      .linarith only[KG,MX,Mv,Rc,TZ,W8,Uw,Xt,PA,f9,hh5]
      .obtain hh6|hh6:=lt_or_ge ρ 1
       .linarith only[KG,MX,Rc,W8,MQ,Uw,PA,f4,f9,Vw,hh6]
       .linarith only[KG,MX,Mv,Qf,TZ,W8,Xt,PA,f4,f9,hh6]
     .linarith only[KG,MX,ALO,Rc,TZ,W8,Uw,PA,f4,f9,Vw,SX]
    .first | linarith only[KG,MX,Qf,Rc,TZ,W8,PA,f4,f9,Vw] | (unfold SB W5 at bad64;split_ifs at bad64<;>(first | omega | (obtain ht|ht:=lt_or_ge t 3<;>omega)))
private theorem L9 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 3 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:True):
 0<=315536*((8*a+20*ρ-8*τ))+1475712*(H)-191351*(y)-1477322*(τ)+2766709*((SB 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))-3936928:=by
 let _E:List Int:=[τ,a,y,ρ,H,a % 2,i,m,t,0,0,0,0,SB 1 τ]
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have f0:=Buy a ρ τ
 have f4:=Buz a
 have f5:=Bu0 ha
 have f9:0<=i:=hn
 have MX:0<=m:=mn
 have Mv:0<=H:=OD mh
 have Qf:0<=(8*a+20*ρ-8*τ)-16:=OD d
 have Rc:=CWs τ
 have TZ:=D1l τ
 have OO : 0 <= 1-τ \/ 0 <= τ-3 \/ 0 <= (SB 1 τ)-τ := by clear * -; unfold SB W5;split_ifs <;> omega
 have W8 : 0 <= y /\ 0 <= 1-y := by clear * - hy;split_ifs at hy <;> omega
 have MQ : 0 <= -τ /\ 0 <= -y \/ 0 <= τ-1 /\ 0 <= y-1 := by clear * - hy;split_ifs at hy <;> omega
 have Om:0<=a-1/\ 0<= -(a-1):=OD sim
 have SU:=CWs τ
 have ALO:=Bui s.ADk
 have ANa:0<=τ:=by exact s.ht
 have BC5:0<= -τ \/0<=τ-2 \/0<= -ρ \/0<=ρ-2 \/0<=H-1:=by
  obtain ⟨θ,γ,u,B⟩:=s.GYx (by decide)
  have wr:=B.CWK
  norm_num [ubQ.uhx] at wr
  have eq:=B.Bow
  have odd:=B.IZN (by decide)
  by_contra! q
  have sy:y=1:=hy.trans (if_pos (by omega))
  have hu:u<0:=by omega
  have ct:=(B.EpP (a+3+y+4*ρ-8*τ)
    (Or.inr (Or.inr ⟨rfl,by omega,by omega⟩))).1
  norm_num [ubQ.ufX] at ct
  omega
 have BCD:=D1m s.ht
 by_contra! bad64
 have KG:0<= -1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)-191351*(y)-1477322*(τ)+2766709*((SB 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))-3936928):=OD bad64
 obtain MQ|MQ:=MQ
 .exact _c1 _E 6 KG MX Mv Qf Rc MQ.1 MQ.2 f4.2 f9
 .obtain BC5|BC5|BC5|BC5|BC5:=BC5
  .exact VU _E 15 BC5 MQ.1
  .obtain OO|OO|OO:=OO
   .exact _c1 _E 7 BC5 OO
   .exact _c1 _E 8 KG MX Mv Qf TZ OO W8.2 f4.2 f9
   .exact _c1 _E 9 KG MX BC5 Mv Qf OO W8.2 f4.2 f9
  .exact _c1 _E 10 BC5 Qf MQ.1 Om.2
  .exact _c1 _E 11 KG MX BC5 Mv Qf TZ W8.2 Om.1 f4.2 f9
  .obtain hh2|hh2:=lt_or_ge t 2
   .exact _c1 _E 12 ALO.1 BC5 MQ.2 Om.1 hh2
   .exact _c1 _E 13 KG MX ALO.2 Qf Rc TZ W8.2 Om.2 f4.2 f9 hh2
private theorem LC {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 4 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:True):
 0<=315536*((8*a+20*ρ-8*τ))+1475712*(H)-191351*(y)-1477322*(τ)+2766709*((SB 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))+0:=by
 let _E:List Int:=[τ,a,y,ρ,H,a % 2,i,m,t,0,0,0,0,SB 1 τ,a/2,0,0,ρ/2]
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.ADk
 have mh:=s.mid (by decide)
 have AwT:=s.uuO
 obtain ⟨⟨yl,yh⟩,yu,d,do0,OJ,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have f0:=Buy a ρ τ
 have f1:=CMV a y ρ τ
 have f2:=CRn a ρ τ
 have f3:=Cc8 a
 have f4:=Buz a
 have f5:=Bu0 ha
 have f6:0<=2*t-a-H-y/\ 0<= -(2*t-a-H-y):=OD tt0
 have f7:0<=a:=ha
 have f9:0<=i:=hn
 have MX:0<=m:=mn
 have Pt:=Cp2 τ
 have ZO:=Cp2 ρ
 have Mv:0<=H:=OD mh
 have Qf:0<=(8*a+20*ρ-8*τ):=OD d
 have Rc:=CWs τ
 have TZ:=D1l τ
 have OO : 0 <= 1-τ \/ 0 <= τ-3 \/ 0 <= (SB 1 τ)-τ := by clear * -; unfold SB W5;split_ifs <;> omega
 have W8:0<=y/\ 0<=1-y:=OE yl yh
 have MQ:0<= -τ \/0<= -y:=OD yu
 have Ko : 0 <= τ-1 \/ 0 <= -(a%2) \/ 0 <= (8*a+20*ρ-8*τ)-1 := by have BZX:=s.ht;clear * - do0 BZX;omega
 have Om:0<=(8*a+20*ρ-8*τ)-a+3*y \/0<=(8*a+20*ρ-8*τ)-4*a+4*H:=OD OJ
 have Uw:0<= -τ \/0<=(8*a+20*ρ-8*τ)-1 \/0<= -(a%2) \/0<= -ρ-2/\ 0<=3*a-8*τ:=OE pos d
 have f29 : 0 <= (8*a+20*ρ-8*τ)-1 \/ 0 <= τ-1 \/ 0 <= -a := by have BZX:=s.ht;clear * - d e0 BZX;omega
 have Qb:0<=(8*a+20*ρ-8*τ)+4*H-4*a-4*y \/0<=(8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H \/0<=(8*a+20*ρ-8*τ)+5*y-3*a-32*τ:=OD AwT
 have SU:=CWs τ
 have ALO:=Bui s.ADk
 have ANa:0<=τ:=by exact s.ht
 have BCD:=D1m s.ht
 by_contra! bad64
 have KG:0<= -1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)-191351*(y)-1477322*(τ)+2766709*((SB 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))+0):=OD bad64
 obtain Tj|Tj:=lt_or_ge y 1
 .obtain mZ|mZ:=lt_or_ge (a+y+ρ-2*τ) 0
  .obtain hh2|hh2:=lt_or_ge τ 1
   .exact _c1 _E 14 KG MX Mv Qf Rc W8.1 f5 f9 mZ hh2
   .obtain Vw|Vw:=lt_or_ge ρ 1
    .obtain Om|Om:=Om
     .obtain OO|OO|OO:=OO
      .exact _c1 _E 15 OO W8.1 Om mZ Vw
      .exact _c1 _E 16 KG MX Mv Qf TZ OO f4.2 f9 Tj
      .exact _c1 _E 17 KG MX Mv Qf OO f4.2 f9 Tj hh2
     .obtain Uw|Uw|Uw|Uw:=Uw
      .exact _c1 _E 18 Uw hh2
      .obtain OO|OO|OO:=OO
       .exact _c1 _E 19 OO W8.1 Uw mZ Vw
       .exact _c1 _E 20 KG MX Mv TZ OO Uw f4.2 f9 Tj
       .exact _c1 _E 21 KG MX Mv OO Uw f4.2 f9 Tj hh2
      .first | linarith only[KG,MX,Qf,Rc,Om,Uw,f9,Tj,hh2,Vw] | (unfold SB W5 at bad64;split_ifs at bad64<;>omega)
      .exact _c1 _E 22 Qf W8.1 Uw.2 mZ
    .exact _c1 _E 23 KG MX Mv Qf TZ f5 f7 f9 Tj Vw
  .obtain Om|Om:=Om
   .obtain Ko|Ko|Ko:=Ko
    .obtain Qb|Qb|Qb:=Qb
     .exact _c1 _E 24 KG MX Mv Rc Ko Qb f4.2 f9 Tj mZ
     .exact _c1 _E 25 KG MX Mv Rc Ko Qb f4.2 f9 Tj mZ
     .exact _c1 _E 26 KG MX Mv Rc Ko Qb f4.2 f9 Tj mZ
    .obtain f29|f29|f29:=f29
     .obtain Qb|Qb|Qb:=Qb
      .exact _c1 _E 27 KG MX Mv Rc Ko f29 Qb f9 Tj mZ
      .exact _c1 _E 28 KG MX Mv Rc Ko f29 Qb f9 Tj mZ
      .exact _c1 _E 29 KG MX Mv Rc Ko f29 Qb f9 Tj mZ
     .obtain Qb|Qb|Qb:=Qb
      .exact _c1 _E 30 KG MX Mv Rc Ko f29 Qb f9 Tj mZ
      .exact _c1 _E 31 KG MX Mv Rc Ko f29 Qb f9 Tj mZ
      .exact _c2 _E 0 KG MX Mv Rc Ko f29 Qb f9 Tj mZ
     .exact _c2 _E 1 KG MX Mv Qf Rc Ko f29 f9 Tj mZ
    .obtain SX|SX:=lt_or_ge a 1
     .exact _c2 _E 2 KG MX Mv Rc Ko f5 f9 Tj mZ SX
     .obtain hh5|hh5:=lt_or_ge t 1
      .exact _c2 _E 3 Mv W8.1 f6.1 SX hh5
      .obtain hh6|hh6:=lt_or_ge τ 1
       .obtain Qb|Qb|Qb:=Qb
        .exact _c2 _E 4 KG MX Rc Om Qb f4.2 f6.2 f9 Tj hh5 hh6
        .obtain hh8|hh8:=lt_or_ge (a/2) 1
         .exact _c2 _E 5 KG MX Rc Ko f3.1 f4.2 f6.2 f9 Tj hh5 hh6 hh8
         .obtain hh9|hh9:=lt_or_ge (ρ/2) 0
          .obtain vB|vB:=lt_or_ge t 2
           .exact _c2 _E 6 ANa ZO.2 Mv W8.1 Ko f6.1 vB hh9
           .exact _c2 _E 7 KG MX Mv Rc Om f4.2 f6.2 f9 Tj vB hh6
          .exact _c2 _E 8 KG MX ZO.1 Mv Rc f3.2 f4.1 f9 Tj hh6 hh8 hh9
        .exact _c2 _E 9 KG MX ANa Mv Rc Qb f4.2 f6.2 f9 Tj hh5
       .obtain Qb|Qb|Qb:=Qb
        .exact _c2 _E 10 KG MX Mv Rc Qb f4.2 f9 Tj mZ hh6
        .exact _c2 _E 11 KG MX Mv Rc Qb f4.2 f9 Tj mZ hh6
        .exact _c2 _E 12 KG MX Mv Rc Qb f4.2 f9 Tj mZ hh6
   .obtain Ko|Ko|Ko:=Ko
    .exact _c2 _E 13 KG MX Mv Rc Ko Om f4.2 f9 Tj mZ
    .exact _c2 _E 14 KG MX Mv Qf Rc Ko Om f9 Tj mZ
    .obtain SX|SX:=lt_or_ge a 1
     .exact _c2 _E 2 KG MX Mv Rc Ko f5 f9 Tj mZ SX
     .obtain hh5|hh5:=lt_or_ge t 1
      .exact _c2 _E 3 Mv W8.1 f6.1 SX hh5
      .obtain hh6|hh6:=lt_or_ge τ 1
       .exact _c2 _E 15 KG MX Rc Ko Om f4.2 f6.2 f9 Tj hh5 hh6
       .exact _c2 _E 16 KG MX Mv Rc Om f4.2 f9 Tj mZ hh6
 .obtain mZ|mZ:=lt_or_ge t 1
  .exact _c2 _E 17 Mv f6.1 f7 Tj mZ
  .obtain MQ|MQ:=MQ
   .obtain Ko|Ko|Ko:=Ko
    .exact VU _E 15 MQ Ko
    .obtain f29|f29|f29:=f29
     .exact _c2 _E 18 KG MX Mv Rc W8.2 MQ Ko f29 f9
     .exact VU _E 15 MQ f29
     .exact _c2 _E 19 KG MX Qf Rc W8.2 MQ Ko f29 f6.2 f9 mZ
    .obtain SX|SX:=lt_or_ge (a+y+ρ-2*τ) 2
     .exact _c2 _E 20 KG MX Rc MQ Ko f5 f6.2 f9 Tj mZ SX
     .obtain hh5|hh5:=lt_or_ge ρ 0
      .obtain hh6|hh6:=lt_or_ge (ρ/2) 0
       .obtain hh7|hh7:=lt_or_ge a 3
        .exact _c2 _E 21 ANa Ko hh5 hh7
        .obtain hh8|hh8:=lt_or_ge (2*a+5*ρ-2*τ) 1
         .exact _c2 _E 22 Ko hh8
         .exact _c2 _E 23 KG MX Mv Rc W8.2 MQ f4.2 f9 hh8
       .exact _c2 _E 24 ZO.1 hh5 hh6
      .exact _c2 _E 25 KG MX Rc W8.2 MQ f4.2 f6.2 f7 f9 mZ hh5
   .exact _c2 _E 26 MQ Tj
theorem O5M {j:ℕ} (OA:True):
 Brp ⟨315536,1475712,0,-191351,-1477322,2766709,0⟩ DPO 1 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have Kw:=s.kind
 interval_cases k
 .have v:=L6 s div info OA
  norm_num [DPO,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
 .have v:=L7 s div info OA
  norm_num [DPO,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
 .have v:=L8 s div info OA
  by_cases ap:(1:ℤ)<=a<;>norm_num [DPO,SK.pen,SK.node,lK.eval,ap] at v ⊢<;>linarith only[v]
 .have v:=L9 s div info OA
  norm_num [DPO,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
 .have v:=LC s div info OA
  norm_num [DPO,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
def CiF:SK:=⟨6226243,3014490,3936928,1003588,56791,283376,224671⟩
private theorem K7 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:2<=j):
 0<=217832*((8*a+20*ρ-8*τ))+2257344*(H)-255312*(y)-2257169*(τ)+2906816*((SB 2 τ))+56791*(i)+224671*(m)-1003588*((a%2))+6226243:=by
 let _E:List Int:=[τ,a,y,ρ,H,a % 2,i,m,t,SB 2 τ,0,τ/2,t/2,0,0,(a+y+ρ -2*τ)/2,(a+y+ρ -2*τ+t)/2,ρ/2,(a+y+ρ -2*τ+t)/4]
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.ADk
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,OJ⟩:=s.z rfl
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have f0:=Buy a ρ τ
 have f1:=CMV a y ρ τ
 have f4:=Buz a
 have f5:=Bu0 ha
 have f6:0<=2*t-a-H-y/\ 0<= -(2*t-a-H-y):=OD tt0
 have f7:0<=a:=ha
 have f9:0<=i:=hn
 have MX:0<=m:=mn
 have Pt:0<=τ-2*(τ/2)/\ 0<= -(τ-2*(τ/2)):=OD dv
 have ZO:=Cp2 ρ
 have Mv:0<=H+1:=OD mh
 have Qf:0<=(8*a+20*ρ-8*τ)+12:=OD d
 have Rc:=BYv τ
 have TZ:=Cct τ
 have OO:=B9H τ
 have MQ : 0 <= y /\ 0 <= 1-y := by clear * - hy;split_ifs at hy <;> omega
 have Ko : 0 <= -τ /\ 0 <= -y \/ 0 <= τ-1 /\ 0 <= y-1 := by clear * - hy;split_ifs at hy <;> omega
 have Om:0<= -τ \/0<=(8*a+20*ρ-8*τ)+4*H-4*a+16 \/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+13 \/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+20:=OD hp
 have RF:0<=τ-1 \/0<=(8*a+20*ρ-8*τ)-a+13:=OD OJ
 have Uw:0<= -τ \/0<=(8*a+20*ρ-8*τ)-a \/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(16):=OD OJ
 have Vu:0<=((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\ 0<=1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=OC
 have Z9:0<=((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)/\ 0<= -(((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)):=OC
 have f29:0<=(((a+y+ρ-2*τ+t)/2))-2*((a+y+ρ-2*τ+t)/4)/\ 0<=1-(((a+y+ρ-2*τ+t)/2))+2*((a+y+ρ-2*τ+t)/4):=OC
 have yQ:=BJ0 (4*a+3*y+4*ρ+1)
 have XJ:=BJ0 (t+4*τ-y)
 have Zc:0<=(t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))/\ 0<= -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=OC
 have WH:0<= -τ \/0<= -t-1 \/0<=1-a-ρ-6*τ \/0<= -(4*a+3*y+4*ρ+1)-1 \/0<= -(t+4*τ-y)-1 \/0<= -(t+4*τ-y+(a+y+ρ-2*τ))-1 \/0<=(a+y+ρ-2*τ)+t \/0<=2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t:=by
  clear * - info OA ha;by_cases eq:uiu a ρ τ y t
  .have ZI:=(info.ZI eq).AE6.2
   simp only[zz,AIO] at ZI
   omega
  unfold uiu ufA at eq
  omega
 have ZC:0<= -τ \/0<= -t-1 \/0<=1-a-ρ-6*τ \/0<= -(4*a+3*y+4*ρ+1)-1 \/0<= -(t+4*τ-y)-1 \/0<= -(t+4*τ-y+(a+y+ρ-2*τ))-1 \/0<=((a+y+ρ-2*τ+t)/2) \/0<=2*((a+y+ρ-2*τ+t)/4)-((a+y+ρ-2*τ+t)/2):=by
  clear * - info OA ha;by_cases eq:uiu a ρ τ y t
  .have ZI:=(info.ZI eq).AHX OA |>.1
   simp only[zz,AIO] at ZI
   omega
  unfold uiu ufA at eq
  omega
 have Pl : 0 <= 1-τ \/ 0 <= τ-3 \/ 0 <= 1-t \/ 0 <= t-3 \/ 0 <= 3-a-y \/ 0 <= a+y-5 \/ 0 <= ρ-1 \/ 0 <= -ρ-1 \/ 0 <= -y-1 \/ 0 <= y-2 := by have q0:=info.ByM OA; clear * - q0; by_contra! KG; apply q0 <;> omega
 have SU:=BYv τ
 have AZZ:0<=τ-2*(τ/2)/\ 0<=2*(τ/2)-τ:=OD dv
 have ALO:=Bui s.ADk
 have ANa:0<=τ:=by exact s.ht
 have AT7 : 0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) /\ 0 <= 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by have xx:=info.floor.Atv (by omega);unfold zz at xx;clear * - xx;omega
 have A2t : 0 <= t-2*(t/2) /\ 0 <= 2*(t/2)-t := by have xx:=info.floor.BFy OA;clear * - xx;omega
 have ADO:=B9H τ
 have AX6:=CMC τ
 by_contra! bad64
 have KG:0<= -1-(217832*((8*a+20*ρ-8*τ))+2257344*(H)-255312*(y)-2257169*(τ)+2906816*((SB 2 τ))+56791*(i)+224671*(m)-1003588*((a%2))+6226243):=OD bad64
 obtain Ko|Ko:=Ko
 .exact _c2 _E 27 KG MX Mv Qf Rc Ko.1 Ko.2 f4.2 f9
 .obtain mZ|mZ:=lt_or_ge (τ/2) 1
  .exact _c2 _E 28 Pt.2 Ko.1 mZ
  .obtain hh2|hh2:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
   .obtain Vw|Vw:=lt_or_ge ρ 1
    .obtain OO|OO|OO:=OO
     .exact _c2 _E 29 AT7.2 Qf OO Ko.2 hh2 Vw
     .obtain Uw|Uw|Uw:=Uw
      .exact VU _E 1 Ko.1 Uw
      .exact _c2 _E 30 KG MX Mv TZ OO MQ.2 Uw f4.2 f9 Vw
      .exact _c2 _E 31 KG MX Mv TZ OO MQ.2 Uw f4.2 f9 Vw
     .exact _c3 _E 0 KG MX Pt.1 Mv Qf OO MQ.2 f4.2 f9 mZ
    .obtain SX|SX:=lt_or_ge (τ/2) 2
     .exact _c3 _E 1 KG MX Pt.2 Mv Rc MQ.2 f5 f7 f9 Vw SX
     .obtain OO|OO|OO:=OO
      .exact _c3 _E 2 Pt.1 OO SX
      .obtain hh6|hh6:=lt_or_ge (τ/2) 3
       .exact _c3 _E 3 Pt.2 OO hh6
       .obtain hh7|hh7:=lt_or_ge (ρ/2) 1
        .obtain Uw|Uw|Uw:=Uw
         .exact VU _E 1 Ko.1 Uw
         .exact _c3 _E 4 KG MX Pt.1 ZO.2 Mv TZ MQ.2 Uw f4.2 f9 hh6 hh7
         .exact _c3 _E 5 KG MX Pt.1 ZO.2 Mv TZ MQ.2 Uw f4.2 f9 hh6 hh7
        .obtain hh8|hh8:=lt_or_ge ((a+y+ρ-2*τ)/2) (-4)
         .obtain hh9|hh9:=lt_or_ge τ 7
          .exact _c3 _E 6 KG MX ZO.1 Mv TZ MQ.2 f5 f7 f9 hh7 hh9
          .obtain vB|vB:=lt_or_ge (τ/2) 4
           .exact _c3 _E 7 Pt.2 vB hh9
           .obtain Uw|Uw|Uw:=Uw
            .exact VU _E 1 Ko.1 Uw
            .exact _c3 _E 8 KG MX Pt.1 Mv TZ MQ.2 Uw f4.2 f5 f9 vB
            .exact _c3 _E 9 KG MX Pt.1 Mv TZ MQ.2 Uw f4.2 f5 f9 vB
         .exact _c3 _E 10 KG MX AT7.1 ZO.1 Mv TZ MQ.2 f5 f7 f9 hh7 hh8
      .exact _c3 _E 11 KG MX Mv Qf OO MQ.2 f4.2 f5 f9 Vw
   .obtain Vw|Vw:=lt_or_ge ((a+y+ρ-2*τ+t)/4) 0
    .obtain WH|WH|WH|WH|WH|WH|WH|WH:=WH
     .exact VU _E 1 Ko.1 WH
     .exact _c3 _E 12 Mv Ko.2 WH f6.1 f7
     .exact _c3 _E 13 Pt.1 AT7.1 MQ.2 WH mZ hh2
     .exact _c3 _E 14 Pt.1 AT7.1 MQ.2 WH mZ hh2
     .exact _c3 _E 15 KG MX Pt.1 AT7.1 Mv Rc MQ.2 WH f5 f6.1 f9 mZ hh2
     .exact _c3 _E 16 KG MX Pt.1 AT7.1 Mv Rc MQ.2 WH f5 f6.1 f9 mZ hh2
     .exact _c3 _E 17 Vu.2 f29.2 WH Vw
     .exact _c3 _E 18 KG MX Pt.1 AT7.1 Mv Rc MQ.2 f29.2 WH f5 f6.1 f9 mZ hh2 Vw
    .obtain SX|SX:=lt_or_ge ρ 0
     .obtain Uw|Uw|Uw:=Uw
      .exact VU _E 1 Ko.1 Uw
      .obtain Om|Om|Om|Om:=Om
       .exact VU _E 1 Ko.1 Om
       .exact _c3 _E 19 KG MX Mv Rc TZ MQ.2 Om f4.2 f9 SX
       .exact _c3 _E 20 KG MX Pt.1 Mv Rc MQ.2 Om f4.2 f9 mZ SX
       .exact _c3 _E 21 KG MX Pt.1 Mv Rc MQ.2 Om f4.2 f9 mZ SX
      .exact _c3 _E 22 KG MX Mv Rc TZ MQ.2 Uw f4.2 f9 SX
     .obtain hh5|hh5:=lt_or_ge a 2
      .exact _c3 _E 23 KG MX Pt.1 Mv Rc MQ.2 Vu.1 f29.1 f4.2 f6.2 f9 mZ Vw hh5
      .obtain hh6|hh6:=lt_or_ge (t/2) 1
       .exact _c3 _E 24 A2t.2 Mv Ko.2 f6.1 hh5 hh6
       .exact _c3 _E 25 KG MX A2t.1 Mv TZ MQ.2 Vu.1 f29.1 f4.2 f6.2 f9 Vw SX hh6
private theorem K8 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:2<=j):
 0<=217832*((8*a+20*ρ-8*τ))+2257344*(H)-255312*(y)-2257169*(τ)+2906816*((SB 2 τ))+56791*(i)+224671*(m)-1003588*((a%2))+3014490:=by
 let _E:List Int:=[τ,a,y,ρ,H,a % 2,i,m,t,SB 2 τ,0,τ/2,t/2,0,a/2,(a+y+ρ -2*τ)/2,(a+y+ρ -2*τ+t)/2,0,(a+y+ρ -2*τ+t)/4]
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.ADk
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,OJ,pos,first,tr⟩:=s.o rfl
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have ze:=info.floor.Atv (by omega)
 unfold zz at ze
 have te:=info.floor.BFy OA
 have f0:=Buy a ρ τ
 have f1:=CMV a y ρ τ
 have f2:=CRn a ρ τ
 have f3:=Cc8 a
 have f4:=Buz a
 have f5:=Bu0 ha
 have f6:0<=2*t-a-H-y/\ 0<= -(2*t-a-H-y):=OD tt0
 have f7:0<=a:=ha
 have f8:0<=τ:=ht
 have f9:0<=i:=hn
 have MX:0<=m:=mn
 have Pt:0<=τ-2*(τ/2)/\ 0<= -(τ-2*(τ/2)):=OD dv
 have Mv:0<=H+1:=OD mh
 have Qf:0<=(8*a+20*ρ-8*τ)+8:=OD d
 have Rc:=BYv τ
 have TZ:=Cct τ
 have OO:=B9H τ
 have W8:=CMC τ
 have MQ : 0 <= y /\ 0 <= 1-y := by clear * - hy;split_ifs at hy <;> omega
 have Ko : 0 <= -τ /\ 0 <= -y \/ 0 <= τ-1 /\ 0 <= y-1 := by clear * - hy;split_ifs at hy <;> omega
 have Om:0<= -τ \/0<=(8*a+20*ρ-8*τ)+4*H-4*a+12 \/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+11 \/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+15:=OD hp
 have RF:0<=τ-1 \/0<=(8*a+20*ρ-8*τ)-a+11:=OD OJ
 have PA:0<=(8*a+20*ρ-8*τ)+7 \/0<=H-a-1/\ 0<=τ-1:=OE d pos
 have Rm:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\ 0<= -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=OD ze
 have yQ:0<=t-2*(t/2)/\ 0<= -(t-2*(t/2)):=OD te
 have XJ:0<=((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\ 0<=1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=OC
 have Zc:=BJ0 ((a+y+ρ-2*τ+t)/2)
 have Xc:=Ihu (a+y+ρ-2*τ+t)
 have kG:=BJ0 (4*a+3*y+4*ρ+1)
 have tH:=BJ0 (t+4*τ-y)
 have f40:=BJ0 (t+4*τ-y+(a+y+ρ-2*τ))
 have qG:0<= -τ \/0<= -t-1 \/0<=1-a-ρ-6*τ \/0<= -(4*a+3*y+4*ρ+1)-1 \/0<= -(t+4*τ-y)-1 \/0<= -(t+4*τ-y+(a+y+ρ-2*τ))-1 \/0<=(a+y+ρ-2*τ)+t \/0<=2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t:=by
  clear * - info OA ha;by_cases eq:uiu a ρ τ y t
  .have ZI:=(info.ZI eq).AE6.2
   simp only[zz,AIO] at ZI
   omega
  unfold uiu ufA at eq
  omega
 have XW:0<= -τ \/0<= -t-1 \/0<=1-a-ρ-6*τ \/0<= -(4*a+3*y+4*ρ+1)-1 \/0<= -(t+4*τ-y)-1 \/0<= -(t+4*τ-y+(a+y+ρ-2*τ))-1 \/0<=((a+y+ρ-2*τ+t)/2) \/0<=2*((a+y+ρ-2*τ+t)/4)-((a+y+ρ-2*τ+t)/2):=by
  clear * - info OA ha;by_cases eq:uiu a ρ τ y t
  .have ZI:=(info.ZI eq).AHX OA |>.1
   simp only[zz,AIO] at ZI
   omega
  unfold uiu ufA at eq
  omega
 have Pl : 0 <= 1-τ \/ 0 <= τ-3 \/ 0 <= 1-t \/ 0 <= t-3 \/ 0 <= 3-a-y \/ 0 <= a+y-5 \/ 0 <= ρ-1 \/ 0 <= -ρ-1 \/ 0 <= -y-1 \/ 0 <= y-2 := by have q0:=info.ByM OA; clear * - q0; by_contra! KG; apply q0 <;> omega
 have SU:=BYv τ
 have AZZ:0<=τ-2*(τ/2)/\ 0<=2*(τ/2)-τ:=OD dv
 have ALO:=Bui s.ADk
 have ANa:0<=τ:=by exact s.ht
 have AT7 : 0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) /\ 0 <= 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by have xx:=info.floor.Atv (by omega);unfold zz at xx;clear * - xx;omega
 have A2t : 0 <= t-2*(t/2) /\ 0 <= 2*(t/2)-t := by have xx:=info.floor.BFy OA;clear * - xx;omega
 have ADO:=B9H τ
 have AX6:=CMC τ
 by_contra! bad64
 have KG:0<= -1-(217832*((8*a+20*ρ-8*τ))+2257344*(H)-255312*(y)-2257169*(τ)+2906816*((SB 2 τ))+56791*(i)+224671*(m)-1003588*((a%2))+3014490):=OD bad64
 obtain Tj|Tj:=lt_or_ge t 0
 .exact VU _E 4 Mv MQ.1 f6.1 f7 Tj
 .obtain Ko|Ko:=Ko
  .obtain PA|PA:=PA
   .obtain Vw|Vw:=lt_or_ge ρ 0
    .obtain SX|SX:=lt_or_ge a 2
     .exact _c3 _E 26 PA f8 Vw SX
     .obtain hh5|hh5:=lt_or_ge t 1
      .exact _c3 _E 27 Mv MQ.1 f6.1 SX hh5
      .obtain hh6|hh6:=lt_or_ge (t/2) 1
       .exact _c3 _E 28 yQ.2 hh5 hh6
       .obtain RF|RF:=RF
        .exact VU _E 15 Ko.1 RF
        .obtain hh8|hh8:=lt_or_ge ((a+y+ρ-2*τ+t)/2) 2
         .exact _c3 _E 29 KG MX Rc MQ.1 Ko.1 PA yQ.1 XJ.2 f4.2 f6.2 f9 hh6 hh8
         .obtain hh9|hh9:=lt_or_ge ((a+y+ρ-2*τ+t)/4) 1
          .exact _c3 _E 30 Xc.2 hh8 hh9
          .obtain vB|vB:=lt_or_ge (a/2) 2
           .exact _c3 _E 31 KG MX Rc Ko.1 Ko.2 PA f3.1 yQ.1 f4.2 f6.2 f9 vB hh6
           .obtain AGi|AGi:=lt_or_ge a 5
            .exact _c4 _E 0 KG MX Rc Ko.1 Ko.2 PA f3.2 yQ.1 f6.2 f9 vB AGi hh6
            .obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ)/2) 2
             .exact _c4 _E 1 MQ.1 Ko.1 PA Rm.2 AGi hh12
             .obtain hh13|hh13:=lt_or_ge ρ (-2)
              .obtain hh14|hh14:=lt_or_ge (a/2) 4
               .obtain hh15|hh15:=lt_or_ge (t/2) 2
                .exact _c4 _E 2 Mv Rm.1 yQ.2 f6.1 f8 hh12 hh13 hh15
                .exact _c4 _E 3 KG MX Rc Ko.2 f3.1 Rm.1 yQ.1 f4.2 f6.2 f8 f9 hh12 hh14 hh15
               .obtain hh15|hh15:=lt_or_ge t 4
                .exact _c4 _E 4 Mv MQ.1 f3.2 f4.1 f6.1 hh14 hh15
                .obtain hh16|hh16:=lt_or_ge ((a+y+ρ-2*τ+t)/4) 2
                 .exact _c4 _E 5 KG MX Rc MQ.1 Ko.1 PA f3.2 XJ.2 Xc.2 f6.2 f9 hh14 hh15 hh16
                 .obtain hh17|hh17:=lt_or_ge (2*a+5*ρ-2*τ) 0
                  .exact _c4 _E 6 KG MX Rc Ko.1 Ko.2 RF f3.2 f6.2 f9 hh14 hh15 hh17
                  .obtain hh18|hh18:=lt_or_ge (t/2) 3
                   .obtain hh19|hh19:=lt_or_ge ρ (-3)
                    .exact _c4 _E 7 Mv MQ.1 PA yQ.2 f6.1 f8 hh18 hh19
                    .exact _c4 _E 8 KG MX Mv Rc Ko.1 Ko.2 f3.2 f4.1 f9 hh14 hh19
                   .exact _c4 _E 9 KG MX Mv Rc Ko.1 Ko.2 RF yQ.1 f4.2 f6.2 f9 hh18
              .exact _c4 _E 10 KG MX Mv Rc Ko.1 Ko.2 Rm.1 f4.2 f9 hh12 hh13
    .exact _c4 _E 11 KG MX Mv Rc Ko.1 Ko.2 f5 f7 f9 Vw
   .exact VU _E 15 Ko.1 PA.2
  .obtain PA|PA:=PA
   .obtain Vw|Vw:=lt_or_ge (τ/2) 1
    .exact _c2 _E 28 Pt.2 Ko.1 Vw
    .obtain SX|SX:=lt_or_ge ρ 1
     .obtain Om|Om|Om|Om:=Om
      .exact VU _E 1 Ko.1 Om
      .obtain hh6|hh6:=lt_or_ge (t/2) 1
       .exact _c4 _E 12 Pt.1 Mv Ko.2 PA yQ.2 f6.1 Vw SX hh6
       .obtain hh7|hh7:=lt_or_ge (2*a+5*ρ-2*τ) (-1)
        .exact VU _E 27 PA hh7
        .obtain hh8|hh8:=lt_or_ge a 2
         .exact _c4 _E 13 Pt.1 PA Vw SX hh8
         .obtain hh9|hh9:=lt_or_ge (a/2) 1
          .exact _c4 _E 14 f3.1 f4.2 hh8 hh9
          .obtain vB|vB:=lt_or_ge (2*a+5*ρ-2*τ) 0
           .obtain AGi|AGi:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
            .obtain hh12|hh12:=lt_or_ge τ 3
             .exact _c4 _E 15 Ko.2 PA Rm.2 AGi hh12 hh8
             .obtain hh13|hh13:=lt_or_ge (τ/2) 2
              .exact _c4 _E 16 Pt.2 hh12 hh13
              .exact _c4 _E 17 KG MX Pt.1 TZ Ko.2 Om Rm.2 f4.2 f9 AGi hh13 SX
            .exact _c4 _E 18 KG MX Pt.1 Rc MQ.2 Om Rm.1 f4.2 f9 vB AGi Vw
           .obtain Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl:=Pl
            .exact _c4 _E 19 Pt.1 Pl Vw
            .obtain hh12|hh12:=lt_or_ge (τ/2) 2
             .exact _c4 _E 20 Pt.2 Pl hh12
             .obtain OO|OO|OO:=OO
              .exact _c3 _E 2 Pt.1 OO hh12
              .exact _c4 _E 21 KG MX Mv TZ OO MQ.2 Om f4.2 f9 SX
              .exact _c4 _E 22 KG MX Pt.1 Mv OO MQ.2 PA f4.2 f9 hh12
            .exact _c4 _E 23 yQ.1 Pl hh6
            .obtain hh12|hh12:=lt_or_ge (t/2) 2
             .exact _c4 _E 24 yQ.2 Pl hh12
             .exact _c4 _E 25 KG MX Mv Rc TZ MQ.2 Om yQ.1 f4.2 f6.2 f9 hh12
            .exact _c4 _E 26 KG MX Rc TZ Ko.2 f3.2 yQ.1 f6.2 f9 Pl vB hh6 hh9
            .obtain hh12|hh12:=lt_or_ge (a/2) 2
             .exact _c4 _E 27 MQ.2 f3.1 f4.2 Pl hh12
             .obtain hh13|hh13:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
              .obtain hh14|hh14:=lt_or_ge (t+4*τ-y) 11
               .exact _c4 _E 28 Ko.2 Om f3.2 Rm.2 f4.1 f6.1 hh12 hh13 hh14
               .obtain hh15|hh15:=lt_or_ge H 1
                .obtain hh16|hh16:=lt_or_ge t 3
                 .obtain hh17|hh17:=lt_or_ge τ 3
                  .exact _c4 _E 29 Ko.2 Om f3.2 Rm.2 f4.1 hh12 hh13 hh15 hh17
                  .obtain hh18|hh18:=lt_or_ge (τ/2) 2
                   .exact _c4 _E 16 Pt.2 hh17 hh18
                   .exact _c4 _E 30 Pt.1 Ko.2 Om f6.1 hh16 hh18 SX
                 .obtain hh17|hh17:=lt_or_ge ρ 0
                  .exact _c4 _E 31 Ko.2 Om Rm.2 hh13 hh15 hh17
                  .obtain OO|OO|OO:=OO
                   .exact _c5 _E 0 KG MX Mv TZ OO MQ.2 f4.2 f6.2 f9 hh16 hh17
                   .exact _c4 _E 21 KG MX Mv TZ OO MQ.2 Om f4.2 f9 SX
                   .exact _c5 _E 1 KG MX Mv OO MQ.2 PA f3.2 f4.2 f9 hh12 hh17
                .exact _c5 _E 2 KG MX Rc TZ MQ.2 Om f3.2 f4.2 f9 hh12 hh15
              .obtain hh14|hh14:=lt_or_ge t 3
               .exact _c5 _E 3 KG MX Pt.1 Mv Rc MQ.2 Rm.1 f4.2 f6.1 f9 hh13 hh14 Vw
               .obtain hh15|hh15:=lt_or_ge (t/2) 2
                .exact _c5 _E 4 yQ.2 hh14 hh15
                .exact _c4 _E 25 KG MX Mv Rc TZ MQ.2 Om yQ.1 f4.2 f6.2 f9 hh15
            .exact _c5 _E 5 Pl SX
            .obtain hh12|hh12:=lt_or_ge t 4
             .exact _c5 _E 6 Pt.1 Ko.2 Om f6.1 Pl hh12 Vw
             .exact _c5 _E 7 KG MX Mv Rc TZ MQ.2 Om f4.2 f6.2 f9 hh12
            .exact _c5 _E 8 MQ.1 Pl
            .exact _c5 _E 9 MQ.2 Pl
      .obtain hh6|hh6:=lt_or_ge t 3
       .exact _c5 _E 10 Pt.1 Mv Ko.2 Om f6.1 Vw SX hh6
       .exact _c5 _E 11 KG MX Pt.1 Mv Rc MQ.2 Om f4.2 f6.2 f9 Vw hh6
      .exact _c5 _E 12 KG MX Pt.1 Mv Rc MQ.2 Om f4.2 f9 Vw SX
     .obtain hh5|hh5:=lt_or_ge ((a+y+ρ-2*τ+t)/4) 0
      .obtain XW|XW|XW|XW|XW|XW|XW|XW:=XW
       .exact VU _E 1 Ko.1 XW
       .exact _c5 _E 13 XW Tj
       .exact _c5 _E 14 Pt.1 XW f7 Vw SX
       .exact _c5 _E 15 Ko.2 XW f7 SX
       .exact _c5 _E 16 Pt.1 MQ.2 XW Tj Vw
       .exact _c5 _E 17 Pt.1 XW f7 Tj Vw SX
       .exact _c5 _E 18 Xc.2 XW hh5
       .obtain qG|qG|qG|qG|qG|qG|qG|qG:=qG
        .exact VU _E 1 Ko.1 qG
        .exact _c5 _E 13 qG Tj
        .exact _c5 _E 19 Ko.1 qG f7 SX
        .exact _c5 _E 15 Ko.2 qG f7 SX
        .exact _c5 _E 20 Ko.1 XJ.2 qG XW f7 Tj SX hh5
        .exact _c5 _E 21 Ko.1 qG f7 Tj SX
        .exact _c5 _E 22 XJ.2 qG XW hh5
        .obtain hh8|hh8:=lt_or_ge (τ/2) 2
         .exact _c5 _E 23 Pt.2 Ko.2 qG XW f7 Tj SX hh5 hh8
         .obtain OO|OO|OO:=OO
          .exact _c3 _E 2 Pt.1 OO hh8
          .obtain vB|vB:=lt_or_ge (τ/2) 3
           .exact _c3 _E 3 Pt.2 OO vB
           .obtain AGi|AGi:=lt_or_ge ((a+y+ρ-2*τ)/2) (-4)
            .obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ+t)/4) (-2)
             .obtain W8|W8|W8:=W8
              .exact _c5 _E 24 W8 Ko.2 PA qG XW f7 Tj hh12
              .obtain hh14|hh14:=lt_or_ge (τ/2) 5
               .exact _c5 _E 25 Pt.2 W8 hh14
               .obtain hh15|hh15:=lt_or_ge ρ 4
                .obtain Om|Om|Om|Om:=Om
                 .exact VU _E 1 Ko.1 Om
                 .exact _c5 _E 26 KG MX Pt.1 Mv TZ MQ.2 Om f4.2 f9 hh14 hh15
                 .exact _c5 _E 27 KG MX Pt.1 Mv TZ MQ.2 Om f4.2 f9 hh14 hh15
                 .exact _c5 _E 28 KG MX Pt.1 Mv TZ MQ.2 Om f4.2 f9 hh14 hh15
                .obtain Om|Om|Om|Om:=Om
                 .exact VU _E 1 Ko.1 Om
                 .exact _c5 _E 29 KG MX Mv TZ MQ.2 Om PA f5 f9 hh15
                 .exact _c5 _E 30 KG MX Mv TZ MQ.2 Om PA f5 f9 hh15
                 .exact _c5 _E 31 KG MX Mv TZ MQ.2 Om PA f5 f9 hh15
              .exact _c6 _E 0 KG MX Pt.1 Mv W8 MQ.2 PA f4.2 f9 vB
             .obtain W8|W8|W8:=W8
              .exact _c6 _E 1 KG MX TZ W8 Ko.2 PA Rm.2 XJ.1 Xc.1 f4.2 f6.2 f9 AGi hh12
              .obtain Om|Om|Om|Om:=Om
               .exact VU _E 1 Ko.1 Om
               .exact _c6 _E 2 KG MX Mv TZ W8 MQ.2 Om XJ.1 Xc.1 f4.2 f6.2 f9 hh12
               .exact _c6 _E 3 KG MX Mv TZ W8 MQ.2 Om f4.2 f7 f9
               .exact _c6 _E 4 KG MX Mv TZ W8 MQ.2 Om XJ.1 Xc.1 f4.2 f6.2 f9 hh12
              .exact _c6 _E 0 KG MX Pt.1 Mv W8 MQ.2 PA f4.2 f9 vB
            .obtain hh12|hh12:=lt_or_ge t 1
             .exact _c6 _E 5 KG MX Pt.1 Mv TZ MQ.2 Rm.1 f4.2 f6.1 f9 vB AGi hh12
             .obtain hh13|hh13:=lt_or_ge (t/2) 1
              .exact _c3 _E 28 yQ.2 hh12 hh13
              .obtain Om|Om|Om|Om:=Om
               .exact VU _E 1 Ko.1 Om
               .obtain hh15|hh15:=lt_or_ge ((a+y+ρ-2*τ)/2) (-3)
                .exact _c6 _E 6 KG MX Mv TZ MQ.2 Om Rm.2 yQ.1 f4.2 f6.2 f9 hh13 hh15
                .obtain hh16|hh16:=lt_or_ge (a/2) 2
                 .exact _c6 _E 7 KG MX Pt.1 Mv TZ MQ.2 f3.1 Rm.1 f4.2 f9 vB hh15 hh16
                 .exact _c6 _E 8 KG MX Pt.1 Mv TZ MQ.2 Om f3.2 f9 vB hh16 SX
               .exact _c6 _E 9 KG MX Pt.1 Mv TZ MQ.2 Om yQ.1 f4.2 f6.2 f9 vB hh13
               .exact _c6 _E 10 KG MX Pt.1 Mv TZ MQ.2 Om yQ.1 f4.2 f6.2 f9 vB hh13
          .exact _c6 _E 11 KG MX Mv OO MQ.2 PA f4.2 f5 f9 SX
      .obtain hh6|hh6:=lt_or_ge t 1
       .exact _c6 _E 12 KG MX Pt.1 Mv Rc MQ.2 XJ.1 Xc.1 f4.2 f6.1 f9 Vw hh5 hh6
       .obtain hh7|hh7:=lt_or_ge (t/2) 1
        .exact _c3 _E 28 yQ.2 hh6 hh7
        .exact _c6 _E 13 KG MX Mv TZ MQ.2 yQ.1 XJ.1 Xc.1 f4.2 f6.2 f9 SX hh5 hh7
   .obtain Vw|Vw:=lt_or_ge (t/2) 1
    .exact _c6 _E 14 Ko.2 PA.1 yQ.2 f6.1 f7 Vw
    .exact _c6 _E 15 KG MX Qf Rc TZ MQ.2 PA.1 yQ.1 f4.2 f6.2 f9 Vw
private theorem K9 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:2<=j):
 0<=217832*((8*a+20*ρ-8*τ))+2257344*(H)-255312*(y)-2257169*(τ)+2906816*((SB 2 τ))+56791*(i)+224671*(m)-1003588*((a%2))-283376*(if (1:ℤ)<=a then (1:ℤ) else 0)+0:=by
 let _E:List Int:=[τ,a,y,ρ,H,a % 2,0,0,t,0,0,τ/2,t/2,0,a/2]
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.ADk
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,OJ,pos,mi,tr,no4⟩:=s.d rfl
 have hp:=s.umi
 have te:=info.floor.BFy OA
 have f0:=Buy a ρ τ
 have f2:=CRn a ρ τ
 have f3:=Cc8 a
 have f4:=Buz a
 have f5:=Bu0 ha
 have f6:0<=2*t-a-H-y/\ 0<= -(2*t-a-H-y):=OD tt0
 have f7:0<=a:=ha
 have f9:0<=i:=hn
 have MX:0<=m:=mn
 have Mv:0<=H:=OD mh
 have Qf:0<=(8*a+20*ρ-8*τ):=OD d
 have Rc:=BYv τ
 have TZ:=Cct τ
 have OO:=B9H τ
 have MQ : 0 <= y /\ 0 <= 1-y := by clear * - hy;split_ifs at hy <;> omega
 have Ko : 0 <= -τ /\ 0 <= -y \/ 0 <= τ-1 /\ 0 <= y-1 := by clear * - hy;split_ifs at hy <;> omega
 have Om:0<= -τ \/0<=(8*a+20*ρ-8*τ)+4*H-4*a+(-4) \/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+3 \/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+5:=OD hp
 have RF:0<=τ-1 \/0<=(8*a+20*ρ-8*τ)-a+0:=OD OJ
 have PA:0<= -a/\ 0<= -(if (1:ℤ)<=a then (1:ℤ) else 0) \/0<=a-1/\ 0<=(if (1:ℤ)<=a then (1:ℤ) else 0)-1/\ 0<=1-(if (1:ℤ)<=a then (1:ℤ) else 0):=by split_ifs<;>omega
 have Vu:0<=1-(if (1:ℤ)<=a then (1:ℤ) else 0):=by split_ifs<;>omega
 have WH:0<=t-2*(t/2)/\ 0<= -(t-2*(t/2)):=OD te
 have Pl : 0 <= 1-τ \/ 0 <= τ-3 \/ 0 <= 1-t \/ 0 <= t-3 \/ 0 <= 3-a-y \/ 0 <= a+y-5 \/ 0 <= ρ-1 \/ 0 <= -ρ-1 \/ 0 <= -y-1 \/ 0 <= y-2 := by have q0:=info.ByM OA; clear * - q0; by_contra! KG; apply q0 <;> omega
 have SU:=BYv τ
 have AZZ:0<=τ-2*(τ/2)/\ 0<=2*(τ/2)-τ:=OD dv
 have ALO:=Bui s.ADk
 have ANa:0<=τ:=by exact s.ht
 have AT7 : 0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) /\ 0 <= 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by have xx:=info.floor.Atv (by omega);unfold zz at xx;clear * - xx;omega
 have A2t : 0 <= t-2*(t/2) /\ 0 <= 2*(t/2)-t := by have xx:=info.floor.BFy OA;clear * - xx;omega
 have ADO:=B9H τ
 have AX6:=CMC τ
 by_contra! bad64
 have KG:0<= -1-(217832*((8*a+20*ρ-8*τ))+2257344*(H)-255312*(y)-2257169*(τ)+2906816*((SB 2 τ))+56791*(i)+224671*(m)-1003588*((a%2))-283376*(if (1:ℤ)<=a then (1:ℤ) else 0)+0):=OD bad64
 obtain PA|PA:=PA
 .obtain Ko|Ko:=Ko
  .linarith only[KG,MX,Mv,Qf,Rc,Ko,PA,f5,f9]
  .obtain Om|Om|Om|Om:=Om
   .exact VU _E 1 Ko.1 Om
   .obtain Vw|Vw:=lt_or_ge (τ/2) 1
    .exact _c6 _E 16 AZZ.2 Ko.1 Vw
    .obtain SX|SX:=lt_or_ge (t/2) 1
     .exact _c6 _E 17 Mv Ko.2 WH.2 f6.1 f7 SX
     .linarith only[KG,MX,Qf,Rc,TZ,MQ,PA,WH,f5,f6,f9,SX]
   .linarith only[KG,MX,Mv,Rc,MQ,Ko,Om,PA,f5,f9]
   .linarith only[KG,MX,Mv,Rc,MQ,Ko,Om,PA,f4,f7,f9]
 .obtain Ko|Ko:=Ko
  .obtain hh2|hh2:=lt_or_ge t 1
   .linarith only[Mv,MQ,PA,f6,hh2]
   .obtain RF|RF:=RF
    .exact VU _E 15 Ko.1 RF
    .obtain SX|SX:=lt_or_ge (t/2) 1
     .exact _c3 _E 28 WH.2 hh2 SX
     .obtain hh5|hh5:=lt_or_ge (a+y+ρ-2*τ) 3
      .linarith only[KG,MX,Rc,MQ,Ko,RF,Vu,WH,f4,f6,f9,SX,hh5]
      .obtain hh6|hh6:=lt_or_ge ((a+y+ρ-2*τ)/2) 2
       .linarith only[KG,MX,AT7,Qf,Rc,MQ,Ko,Vu,WH,f4,f6,f9,SX,hh6]
       .linarith only[KG,MX,AT7,Mv,Rc,Ko,RF,Vu,f4,f9,hh6]
  .obtain Om|Om|Om|Om:=Om
   .exact VU _E 1 Ko.1 Om
   .obtain Vw|Vw:=lt_or_ge (τ/2) 1
    .exact _c6 _E 16 AZZ.2 Ko.1 Vw
    .obtain SX|SX:=lt_or_ge (a/2) 1
     .obtain hh5|hh5:=lt_or_ge (t/2) 1
      .linarith only[Mv,Ko,PA,WH,f6,hh5]
      .obtain hh6|hh6:=lt_or_ge ρ 1
       .linarith only[KG,MX,Qf,Rc,MQ,Vu,f3,WH,f4,f6,f9,SX,hh5,hh6]
       .obtain hh7|hh7:=lt_or_ge (τ/2) 2
        .linarith only[KG,MX,AZZ,Mv,TZ,MQ,Vu,WH,f4,f6,f9,hh5,hh6,hh7]
        .obtain OO|OO|OO:=OO
         .exact _c3 _E 2 AZZ.1 OO hh7
         .linarith only[KG,MX,Qf,TZ,OO,MQ,Vu,f3,WH,f4,f6,f9,SX,hh5]
         .linarith only[KG,MX,Mv,Qf,OO,MQ,PA,Vu,f4,f9,hh6]
     .obtain hh5|hh5:=lt_or_ge t 3
      .obtain hh6|hh6:=lt_or_ge t 2
       .exact _c6 _E 18 Mv Ko.2 f3.2 f4.1 f6.1 SX hh6
       .obtain hh7|hh7:=lt_or_ge ρ 1
        .exact _c6 _E 19 AZZ.1 Ko.2 Om f6.1 Vw hh5 hh7
        .obtain OO|OO|OO:=OO
         .obtain hh9|hh9:=lt_or_ge (τ/2) 2
          .linarith only[KG,MX,AZZ,Mv,TZ,MQ,Vu,f3,f6,f9,SX,hh6,hh7,hh9]
          .exact _c3 _E 2 AZZ.1 OO hh9
         .obtain hh9|hh9:=lt_or_ge (τ/2) 3
          .exact _c6 _E 20 AZZ.2 OO hh9
          .linarith only[KG,MX,AZZ,Mv,TZ,MQ,Om,Vu,f3,f6,f9,SX,hh5,hh9]
         .linarith only[KG,MX,Mv,Qf,OO,Ko,Vu,f3,f6,f9,SX,hh5,hh7]
      .obtain hh6|hh6:=lt_or_ge (t/2) 2
       .exact _c5 _E 4 WH.2 hh5 hh6
       .linarith only[KG,MX,Mv,Rc,TZ,MQ,Om,Vu,WH,f4,f6,f9,hh6]
   .obtain Vw|Vw:=lt_or_ge (τ/2) 1
    .exact _c6 _E 16 AZZ.2 Ko.1 Vw
    .linarith only[KG,MX,AZZ,Mv,Rc,MQ,Om,PA,Vu,f4,f9,Vw]
   .linarith only[KG,MX,Mv,Rc,MQ,Ko,Om,PA,Vu,f4,f9]
private theorem Kj {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:2<=j):
 0<=217832*((8*a+20*ρ-8*τ))+2257344*(H)-255312*(y)-2257169*(τ)+2906816*((SB 2 τ))+56791*(i)+224671*(m)-1003588*((a%2))-3936928:=by
 let _E:List Int:=[τ,a,y,ρ,H,a % 2,i,m,t,SB 2 τ,0,τ/2,t/2,0,0,(a+y+ρ -2*τ)/2]
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.ADk
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have te:=info.floor.BFy OA
 have f0:=Buy a ρ τ
 have f4:=Buz a
 have f5:=Bu0 ha
 have f6:0<=2*t-a-H-y/\ 0<= -(2*t-a-H-y):=OD tt0
 have f8:0<=τ:=ht
 have f9:0<=i:=hn
 have MX:0<=m:=mn
 have Pt:0<=τ-2*(τ/2)/\ 0<= -(τ-2*(τ/2)):=OD dv
 have Mv:0<=H:=OD mh
 have Qf:0<=(8*a+20*ρ-8*τ)-16:=OD d
 have Rc:=BYv τ
 have TZ:=Cct τ
 have MQ : 0 <= y /\ 0 <= 1-y := by clear * - hy;split_ifs at hy <;> omega
 have Ko : 0 <= -τ /\ 0 <= -y \/ 0 <= τ-1 /\ 0 <= y-1 := by clear * - hy;split_ifs at hy <;> omega
 have RF:0<=a-1/\ 0<= -(a-1):=OD sim
 have Xt:0<=t-2*(t/2)/\ 0<= -(t-2*(t/2)):=OD te
 have Pl : 0 <= 1-τ \/ 0 <= τ-3 \/ 0 <= 1-t \/ 0 <= t-3 \/ 0 <= 3-a-y \/ 0 <= a+y-5 \/ 0 <= ρ-1 \/ 0 <= -ρ-1 \/ 0 <= -y-1 \/ 0 <= y-2 := by have q0:=info.ByM OA; clear * - q0; by_contra! KG; apply q0 <;> omega
 have SU:=BYv τ
 have AZZ:0<=τ-2*(τ/2)/\ 0<=2*(τ/2)-τ:=OD dv
 have ALO:=Bui s.ADk
 have ANa:0<=τ:=by exact s.ht
 have AT7 : 0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) /\ 0 <= 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by have xx:=info.floor.Atv (by omega);unfold zz at xx;clear * - xx;omega
 have A2t : 0 <= t-2*(t/2) /\ 0 <= 2*(t/2)-t := by have xx:=info.floor.BFy OA;clear * - xx;omega
 have ADO:=B9H τ
 have AX6:=CMC τ
 by_contra! bad64
 have KG:0<= -1-(217832*((8*a+20*ρ-8*τ))+2257344*(H)-255312*(y)-2257169*(τ)+2906816*((SB 2 τ))+56791*(i)+224671*(m)-1003588*((a%2))-3936928):=OD bad64
 obtain Tj|Tj:=lt_or_ge t 1
 .exact _c6 _E 21 Mv MQ.1 RF.1 f6.1 Tj
 .obtain Ko|Ko:=Ko
  .exact _c6 _E 22 KG MX Qf Rc Ko.1 Ko.2 RF.2 f4.2 f6.2 f9 Tj
  .obtain hh2|hh2:=lt_or_ge (τ/2) 1
   .exact _c2 _E 28 Pt.2 Ko.1 hh2
   .obtain Vw|Vw:=lt_or_ge (t/2) 1
    .exact _c3 _E 28 Xt.2 Tj Vw
    .obtain SX|SX:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
     .obtain hh5|hh5:=lt_or_ge ρ 2
      .exact _c6 _E 23 Pt.1 Qf RF.2 hh2 hh5
      .obtain ADO|ADO|ADO:=ADO
       .exact _c6 _E 24 KG MX ADO TZ MQ.2 RF.2 Xt.1 f4.2 f6.2 f9 Vw hh5
       .exact _c6 _E 25 KG MX ADO Qf TZ MQ.2 RF.2 Xt.1 f4.2 f6.2 f9 Vw
       .exact _c6 _E 26 KG MX ADO Mv Qf MQ.2 RF.1 f4.2 f9 hh5
     .exact _c6 _E 27 KG MX Pt.1 AT7.1 Rc MQ.2 RF.2 Xt.1 f4.2 f6.2 f9 hh2 Vw SX
private theorem L5 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:2<=j):
 0<=217832*((8*a+20*ρ-8*τ))+2257344*(H)-255312*(y)-2257169*(τ)+2906816*((SB 2 τ))+56791*(i)+224671*(m)-1003588*((a%2))+0:=by
 let _E:List Int:=[τ,a,y,ρ,H,a % 2,i,m,t,SB 2 τ,0,τ/2,t/2,0,a/2,(a+y+ρ -2*τ)/2,(a+y+ρ -2*τ+t)/2,ρ/2,(a+y+ρ -2*τ+t)/4]
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.ADk
 have mh:=s.mid (by decide)
 have AwT:=s.uuO
 obtain ⟨⟨yl,yh⟩,yu,d,do0,OJ,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have ze:=info.floor.Atv (by omega)
 unfold zz at ze
 have te:=info.floor.BFy OA
 have f0:=Buy a ρ τ
 have f1:=CMV a y ρ τ
 have f2:=CRn a ρ τ
 have f3:=Cc8 a
 have f4:=Buz a
 have f5:=Bu0 ha
 have f6:0<=2*t-a-H-y/\ 0<= -(2*t-a-H-y):=OD tt0
 have f7:0<=a:=ha
 have f8:0<=τ:=ht
 have f9:0<=i:=hn
 have MX:0<=m:=mn
 have Pt:0<=τ-2*(τ/2)/\ 0<= -(τ-2*(τ/2)):=OD dv
 have ZO:=Cp2 ρ
 have Mv:0<=H:=OD mh
 have Qf:0<=(8*a+20*ρ-8*τ):=OD d
 have Rc:=BYv τ
 have TZ:=Cct τ
 have OO:=B9H τ
 have W8:=CMC τ
 have MQ:0<=y/\ 0<=1-y:=OE yl yh
 have Ko:0<= -τ \/0<= -y:=OD yu
 have RF:0<=(8*a+20*ρ-8*τ)-a+3*y \/0<=(8*a+20*ρ-8*τ)-4*a+4*H:=OD OJ
 have VQ:0<= -τ \/0<=(8*a+20*ρ-8*τ)-1 \/0<= -(a%2) \/0<= -ρ-2/\ 0<=3*a-8*τ:=OE pos d
 have Rm:0<=(8*a+20*ρ-8*τ)+4*H-4*a-4*y \/0<=(8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H \/0<=(8*a+20*ρ-8*τ)+5*y-3*a-32*τ:=OD AwT
 have XJ:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\ 0<= -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=OD ze
 have Zc:0<=t-2*(t/2)/\ 0<= -(t-2*(t/2)):=OD te
 have Xc:0<=((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\ 0<=1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=OC
 have WH:0<=((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)/\ 0<= -(((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)):=OC
 have ZC:0<=(((a+y+ρ-2*τ+t)/2))-2*((a+y+ρ-2*τ+t)/4)/\ 0<=1-(((a+y+ρ-2*τ+t)/2))+2*((a+y+ρ-2*τ+t)/4):=OC
 have f40:=BJ0 (4*a+3*y+4*ρ+1)
 have f41:=BJ0 (t+4*τ-y)
 have qG:0<=(t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))/\ 0<= -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=OC
 have f44:0<= -τ \/0<= -t-1 \/0<=1-a-ρ-6*τ \/0<= -(4*a+3*y+4*ρ+1)-1 \/0<= -(t+4*τ-y)-1 \/0<= -(t+4*τ-y+(a+y+ρ-2*τ))-1 \/0<=(a+y+ρ-2*τ)+t \/0<=2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t:=by
  clear * - info OA ha;by_cases eq:uiu a ρ τ y t
  .have ZI:=(info.ZI eq).AE6.2
   simp only[zz,AIO] at ZI
   omega
  unfold uiu ufA at eq
  omega
 have Sc:0<= -τ \/0<= -t-1 \/0<=1-a-ρ-6*τ \/0<= -(4*a+3*y+4*ρ+1)-1 \/0<= -(t+4*τ-y)-1 \/0<= -(t+4*τ-y+(a+y+ρ-2*τ))-1 \/0<=((a+y+ρ-2*τ+t)/2) \/0<=2*((a+y+ρ-2*τ+t)/4)-((a+y+ρ-2*τ+t)/2):=by
  clear * - info OA ha;by_cases eq:uiu a ρ τ y t
  .have ZI:=(info.ZI eq).AHX OA |>.1
   simp only[zz,AIO] at ZI
   omega
  unfold uiu ufA at eq
  omega
 have Pl : 0 <= 1-τ \/ 0 <= τ-3 \/ 0 <= 1-t \/ 0 <= t-3 \/ 0 <= 3-a-y \/ 0 <= a+y-5 \/ 0 <= ρ-1 \/ 0 <= -ρ-1 \/ 0 <= -y-1 \/ 0 <= y-2 := by have q0:=info.ByM OA; clear * - q0; by_contra! KG; apply q0 <;> omega
 have SU:=BYv τ
 have AZZ:0<=τ-2*(τ/2)/\ 0<=2*(τ/2)-τ:=OD dv
 have ALO:=Bui s.ADk
 have ANa:0<=τ:=by exact s.ht
 have AT7 : 0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) /\ 0 <= 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by have xx:=info.floor.Atv (by omega);unfold zz at xx;clear * - xx;omega
 have A2t : 0 <= t-2*(t/2) /\ 0 <= 2*(t/2)-t := by have xx:=info.floor.BFy OA;clear * - xx;omega
 have ADO:=B9H τ
 have AX6:=CMC τ
 by_contra! bad64
 have KG:0<= -1-(217832*((8*a+20*ρ-8*τ))+2257344*(H)-255312*(y)-2257169*(τ)+2906816*((SB 2 τ))+56791*(i)+224671*(m)-1003588*((a%2))+0):=OD bad64
 obtain Tj|Tj:=lt_or_ge y 1
 .obtain RF|RF:=RF
  .obtain hh2|hh2:=lt_or_ge a 1
   .obtain Vw|Vw:=lt_or_ge (t+4*τ-y) 1
    .exact _c6 _E 28 KG MX Mv Qf Rc f5 f6.1 f9 Tj hh2 Vw
    .obtain SX|SX:=lt_or_ge (a+y+ρ-2*τ) 0
     .obtain hh5|hh5:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
      .obtain hh6|hh6:=lt_or_ge ρ 1
       .exact _c6 _E 29 KG MX Mv Qf Rc f5 f9 Tj hh2 hh6
       .obtain hh7|hh7:=lt_or_ge τ 2
        .exact _c6 _E 30 KG MX Mv Rc f5 f7 f9 Tj hh6 hh7
        .obtain hh8|hh8:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
         .obtain hh9|hh9:=lt_or_ge τ 3
          .exact _c6 _E 31 MQ.1 XJ.2 f7 hh6 hh8 hh9
          .obtain vB|vB:=lt_or_ge (τ/2) 2
           .exact _c7 _E 0 Pt.2 vB hh9
           .obtain OO|OO|OO:=OO
            .exact _c3 _E 2 Pt.1 OO vB
            .obtain hh12|hh12:=lt_or_ge (τ/2) 3
             .exact _c3 _E 3 Pt.2 OO hh12
             .obtain hh13|hh13:=lt_or_ge ρ 3
              .exact _c7 _E 1 Pt.1 Qf hh12 hh13 hh2
              .obtain hh14|hh14:=lt_or_ge (t+4*τ-y) 27
               .exact _c7 _E 2 KG MX Mv TZ f5 f6.1 f7 f9 Tj hh13 hh14
               .obtain hh15|hh15:=lt_or_ge (2*a+5*ρ-2*τ) 2
                .obtain hh16|hh16:=lt_or_ge (τ/2) 4
                 .exact _c7 _E 3 KG MX Pt.2 Mv TZ f5 f7 f9 Tj hh13 hh16
                 .obtain W8|W8|W8:=W8
                  .exact _c7 _E 4 Pt.1 W8 hh16
                  .exact _c7 _E 5 KG MX Mv Qf TZ W8 f5 f9 Tj hh2
                  .exact _c7 _E 6 KG MX Pt.1 Mv Qf W8 f4.2 f9 Tj hh16
                .exact _c7 _E 7 KG MX Mv TZ f5 f6.2 f9 Tj hh14 hh15 hh2
            .exact _c7 _E 8 KG MX Pt.1 Mv Qf OO f4.2 f9 Tj vB
         .exact _c7 _E 9 KG MX Mv Rc XJ.1 f5 f9 Tj hh2 hh7 hh8
      .exact _c7 _E 10 KG MX Mv Qf Rc XJ.1 f5 f9 Tj hh2 hh5
     .exact _c7 _E 11 KG MX Mv Rc f5 f6.2 f9 Tj hh2 Vw SX
   .obtain Vw|Vw:=lt_or_ge t 1
    .exact _c2 _E 3 Mv MQ.1 f6.1 hh2 Vw
    .obtain SX|SX:=lt_or_ge (t/2) 1
     .exact _c3 _E 28 Zc.2 Vw SX
     .obtain hh5|hh5:=lt_or_ge (2*a+5*ρ-2*τ) 1
      .exact _c7 _E 12 KG MX Rc TZ RF Zc.1 f4.2 f6.2 f9 Tj SX hh5
      .obtain Rm|Rm|Rm:=Rm
       .obtain Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl:=Pl
        .exact _c7 _E 13 KG MX Mv Rc Rm Zc.1 f4.2 f6.2 f9 Pl Tj SX
        .obtain hh8|hh8:=lt_or_ge (τ/2) 2
         .exact _c4 _E 20 Pt.2 Pl hh8
         .obtain OO|OO|OO:=OO
          .exact _c3 _E 2 Pt.1 OO hh8
          .obtain vB|vB:=lt_or_ge (τ/2) 3
           .exact _c3 _E 3 Pt.2 OO vB
           .exact _c7 _E 14 KG MX Pt.1 Mv TZ Rm Zc.1 f4.2 f6.2 f9 Tj vB SX
          .exact _c7 _E 8 KG MX Pt.1 Mv Qf OO f4.2 f9 Tj hh8
        .exact _c4 _E 23 Zc.1 Pl SX
        .obtain hh8|hh8:=lt_or_ge (t/2) 2
         .exact _c4 _E 24 Zc.2 Pl hh8
         .exact _c7 _E 15 KG MX Mv Rc TZ Rm Zc.1 f4.2 f6.2 f9 Tj hh8
        .obtain hh8|hh8:=lt_or_ge t 3
         .obtain hh9|hh9:=lt_or_ge (a/2) 1
          .exact _c7 _E 16 KG MX Qf Rc TZ f3.1 Zc.1 f4.2 f6.2 f9 Tj SX hh9
          .obtain vB|vB:=lt_or_ge (a+y+ρ-2*τ) (-1)
           .obtain AGi|AGi:=lt_or_ge a 3
            .first | exact _c7 _E 17 KG MX Qf Rc TZ f3.2 Zc.1 f6.2 f9 Tj AGi SX hh9 | (unfold SB W5 at bad64;split_ifs at bad64<;>omega)
            .obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ+t)/2) 0
             .obtain OO|OO|OO:=OO
              .exact _c7 _E 18 OO MQ.1 RF Zc.1 Xc.2 AGi hh12 SX
              .exact _c7 _E 19 KG MX TZ OO Rm Zc.1 f4.2 f6.2 f9 Pl Tj SX
              .exact _c7 _E 20 KG MX Mv Qf OO Zc.1 Xc.2 f4.2 f6.2 f9 Tj hh12 SX
             .obtain hh13|hh13:=lt_or_ge (t+4*τ-y) 13
              .exact _c7 _E 21 MQ.1 Rm f6.1 vB AGi hh13
              .obtain hh14|hh14:=lt_or_ge ρ 1
               .exact _c7 _E 22 MQ.1 Rm f6.1 vB AGi hh14 hh8
               .exact _c7 _E 23 KG MX Mv TZ Zc.1 Xc.1 f4.2 f6.2 f9 Tj hh12 hh14 SX
           .obtain AGi|AGi:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
            .exact _c7 _E 24 XJ.2 vB AGi
            .obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ+t)/2) 1
             .exact _c7 _E 25 XJ.1 Zc.1 Xc.2 AGi hh12 SX
             .obtain hh13|hh13:=lt_or_ge (t+4*τ-y) 8
              .exact _c7 _E 26 KG MX Rc Rm Zc.1 f4.2 f6.2 f9 Pl Tj hh13 SX
              .exact _c7 _E 27 KG MX Rc XJ.1 Zc.1 f4.2 f6.2 f9 Pl Tj AGi hh13 SX
         .exact _c7 _E 28 KG MX Rc TZ Rm f4.2 f6.2 f9 Pl Tj hh8
        .obtain hh8|hh8:=lt_or_ge (t/2) 2
         .exact _c7 _E 29 Mv Zc.2 f6.1 Pl hh8
         .exact _c7 _E 15 KG MX Mv Rc TZ Rm Zc.1 f4.2 f6.2 f9 Tj hh8
        .obtain OO|OO|OO:=OO
         .exact _c7 _E 30 KG MX Mv TZ OO Zc.1 f4.2 f6.2 f9 Pl Tj SX
         .obtain hh9|hh9:=lt_or_ge (τ/2) 3
          .exact _c3 _E 3 Pt.2 OO hh9
          .exact _c7 _E 31 KG MX Pt.1 Mv TZ Rm Zc.1 f4.2 f6.2 f9 Tj SX hh9
         .exact _c8 _E 0 KG MX Mv Qf OO f4.2 f6.2 f9 Pl Tj Vw
        .exact _c8 _E 1 KG MX Mv Rc TZ MQ.1 Rm f4.2 f9 Pl
        .exact _c5 _E 8 MQ.1 Pl
        .exact _c5 _E 9 MQ.2 Pl
       .obtain hh7|hh7:=lt_or_ge (a/2) 2
        .exact _c8 _E 2 KG MX Rc f3.1 Rm Zc.1 f4.2 f6.2 f8 f9 Tj SX hh7
        .exact _c8 _E 3 KG MX Mv Rc RF f3.2 Rm f4.2 f9 Tj hh7
       .exact _c8 _E 4 KG MX Mv Rc Rm Zc.1 f4.2 f6.2 f8 f9 Tj SX
  .obtain hh2|hh2:=lt_or_ge a 1
   .obtain Vw|Vw:=lt_or_ge (t+4*τ-y) 1
    .exact _c6 _E 28 KG MX Mv Qf Rc f5 f6.1 f9 Tj hh2 Vw
    .obtain SX|SX:=lt_or_ge (a+y+ρ-2*τ) 0
     .obtain hh5|hh5:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
      .obtain hh6|hh6:=lt_or_ge ρ 1
       .exact _c6 _E 29 KG MX Mv Qf Rc f5 f9 Tj hh2 hh6
       .obtain hh7|hh7:=lt_or_ge τ 2
        .exact _c6 _E 30 KG MX Mv Rc f5 f7 f9 Tj hh6 hh7
        .obtain hh8|hh8:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
         .obtain hh9|hh9:=lt_or_ge τ 3
          .exact _c6 _E 31 MQ.1 XJ.2 f7 hh6 hh8 hh9
          .obtain vB|vB:=lt_or_ge (τ/2) 2
           .exact _c7 _E 0 Pt.2 vB hh9
           .obtain OO|OO|OO:=OO
            .exact _c3 _E 2 Pt.1 OO vB
            .obtain hh12|hh12:=lt_or_ge (τ/2) 3
             .exact _c3 _E 3 Pt.2 OO hh12
             .obtain hh13|hh13:=lt_or_ge ρ 3
              .exact _c7 _E 1 Pt.1 Qf hh12 hh13 hh2
              .obtain hh14|hh14:=lt_or_ge (t+4*τ-y) 27
               .exact _c7 _E 2 KG MX Mv TZ f5 f6.1 f7 f9 Tj hh13 hh14
               .obtain hh15|hh15:=lt_or_ge (2*a+5*ρ-2*τ) 2
                .obtain hh16|hh16:=lt_or_ge (τ/2) 4
                 .exact _c7 _E 3 KG MX Pt.2 Mv TZ f5 f7 f9 Tj hh13 hh16
                 .obtain W8|W8|W8:=W8
                  .exact _c7 _E 4 Pt.1 W8 hh16
                  .exact _c7 _E 5 KG MX Mv Qf TZ W8 f5 f9 Tj hh2
                  .exact _c7 _E 6 KG MX Pt.1 Mv Qf W8 f4.2 f9 Tj hh16
                .exact _c7 _E 7 KG MX Mv TZ f5 f6.2 f9 Tj hh14 hh15 hh2
            .exact _c7 _E 8 KG MX Pt.1 Mv Qf OO f4.2 f9 Tj vB
         .exact _c7 _E 9 KG MX Mv Rc XJ.1 f5 f9 Tj hh2 hh7 hh8
      .exact _c7 _E 10 KG MX Mv Qf Rc XJ.1 f5 f9 Tj hh2 hh5
     .exact _c7 _E 11 KG MX Mv Rc f5 f6.2 f9 Tj hh2 Vw SX
   .obtain Vw|Vw:=lt_or_ge t 1
    .exact _c2 _E 3 Mv MQ.1 f6.1 hh2 Vw
    .obtain VQ|VQ|VQ|VQ:=VQ
     .exact _c8 _E 5 KG MX Mv Rc RF VQ f4.2 f6.2 f9 Tj Vw
     .obtain hh5|hh5:=lt_or_ge (t/2) 1
      .exact _c3 _E 28 Zc.2 Vw hh5
      .obtain hh6|hh6:=lt_or_ge a 2
       .exact _c8 _E 6 KG MX Rc TZ VQ Zc.1 f4.2 f6.2 f9 Tj hh5 hh6
       .obtain hh7|hh7:=lt_or_ge (a/2) 1
        .exact _c4 _E 14 f3.1 f4.2 hh6 hh7
        .obtain hh8|hh8:=lt_or_ge (2*a+5*ρ-2*τ) 1
         .exact _c2 _E 22 VQ hh8
         .obtain Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl:=Pl
          .exact _c8 _E 7 KG MX Mv Rc RF Zc.1 f4.2 f6.2 f9 Pl Tj hh5
          .obtain vB|vB:=lt_or_ge (τ/2) 2
           .exact _c4 _E 20 Pt.2 Pl vB
           .obtain OO|OO|OO:=OO
            .exact _c3 _E 2 Pt.1 OO vB
            .obtain hh12|hh12:=lt_or_ge (τ/2) 3
             .exact _c3 _E 3 Pt.2 OO hh12
             .exact _c8 _E 8 KG MX Pt.1 Mv TZ RF Zc.1 f4.2 f6.2 f9 Tj hh12 hh5
            .exact _c8 _E 9 KG MX Pt.1 Mv OO VQ f4.2 f9 Tj vB
          .exact _c4 _E 23 Zc.1 Pl hh5
          .obtain vB|vB:=lt_or_ge (a/2) 3
           .exact _c8 _E 10 KG MX Rc TZ RF f3.1 f4.2 f6.2 f9 Pl Tj vB
           .exact _c8 _E 11 KG MX Mv Rc TZ RF f3.2 f4.2 f9 Tj vB
          .obtain vB|vB:=lt_or_ge (a+y+ρ-2*τ) (-1)
           .obtain AGi|AGi:=lt_or_ge a 3
            .exact _c8 _E 12 KG MX Rc TZ VQ f3.2 Zc.1 f6.2 f9 Tj AGi hh5 hh7
            .obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ+t)/2) 0
             .obtain OO|OO|OO:=OO
              .exact _c8 _E 13 OO MQ.1 VQ Zc.1 Xc.2 AGi hh12 hh5
              .exact _c8 _E 14 KG MX TZ OO RF Zc.1 f4.2 f6.2 f9 Pl Tj hh5
              .exact _c8 _E 15 KG MX Mv OO VQ Zc.1 Xc.2 f4.2 f6.2 f9 Tj hh12 hh5
             .obtain hh13|hh13:=lt_or_ge (t+4*τ-y) 13
              .exact _c8 _E 16 MQ.1 RF f6.1 vB AGi hh13
              .obtain hh14|hh14:=lt_or_ge ρ 1
               .exact _c8 _E 17 KG MX TZ MQ.1 RF f4.2 f9 vB AGi hh14
               .exact _c7 _E 23 KG MX Mv TZ Zc.1 Xc.1 f4.2 f6.2 f9 Tj hh12 hh14 hh5
           .obtain AGi|AGi:=lt_or_ge (a/2) 2
            .obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
             .exact _c7 _E 24 XJ.2 vB hh12
             .obtain hh13|hh13:=lt_or_ge ((a+y+ρ-2*τ+t)/2) 1
              .exact _c7 _E 25 XJ.1 Zc.1 Xc.2 hh12 hh13 hh5
              .obtain hh14|hh14:=lt_or_ge (t+4*τ-y) 8
               .exact _c8 _E 18 KG MX Rc RF f3.1 Zc.1 f4.2 f6.2 f9 Tj AGi hh14 hh5
               .exact _c8 _E 19 KG MX Rc f3.1 XJ.1 Zc.1 f4.2 f6.2 f9 Tj AGi hh12 hh14 hh5
            .exact _c8 _E 20 MQ.1 f3.2 f4.1 Pl AGi
          .obtain vB|vB:=lt_or_ge t 3
           .exact _c8 _E 21 Mv f6.1 Pl vB
           .obtain AGi|AGi:=lt_or_ge (t/2) 2
            .exact _c5 _E 4 Zc.2 vB AGi
            .exact _c8 _E 22 KG MX Mv Rc TZ RF Zc.1 f4.2 f6.2 f9 Tj AGi
          .obtain OO|OO|OO:=OO
           .exact _c8 _E 23 KG MX Mv TZ OO f3.2 Zc.1 f6.2 f9 Pl Tj hh5 hh7
           .obtain AGi|AGi:=lt_or_ge (τ/2) 3
            .exact _c3 _E 3 Pt.2 OO AGi
            .exact _c8 _E 8 KG MX Pt.1 Mv TZ RF Zc.1 f4.2 f6.2 f9 Tj AGi hh5
           .exact _c8 _E 24 KG MX Mv OO VQ f3.2 f4.2 f9 Pl Tj hh7
          .exact _c8 _E 25 KG MX Mv Rc TZ RF f4.2 f9 Pl Tj
          .exact _c5 _E 8 MQ.1 Pl
          .exact _c5 _E 9 MQ.2 Pl
     .obtain hh5|hh5:=lt_or_ge (a/2) 1
      .exact _c8 _E 26 VQ f3.1 hh2 hh5
      .obtain hh6|hh6:=lt_or_ge (t/2) 1
       .exact _c3 _E 28 Zc.2 Vw hh6
       .obtain Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl:=Pl
        .exact _c8 _E 27 KG MX Mv Rc RF VQ Zc.1 f6.2 f9 Pl Tj hh6
        .obtain hh8|hh8:=lt_or_ge (τ/2) 2
         .exact _c4 _E 20 Pt.2 Pl hh8
         .exact _c8 _E 28 KG MX Pt.1 Mv TZ RF VQ Zc.1 f6.2 f9 Tj hh6 hh8
        .exact _c4 _E 23 Zc.1 Pl hh6
        .exact _c8 _E 29 KG MX Mv Rc TZ RF VQ f6.2 f9 Pl Tj
        .obtain hh8|hh8:=lt_or_ge (2*a+5*ρ-2*τ) 1
         .first | exact _c8 _E 30 KG MX Rc TZ RF VQ Zc.1 f6.2 f9 Tj hh6 hh8 | (unfold SB W5 at bad64;split_ifs at bad64<;>omega)
         .obtain hh9|hh9:=lt_or_ge a 3
          .first | exact _c8 _E 31 KG MX Qf Rc TZ VQ Zc.1 f6.2 f9 Tj hh6 hh9 | (unfold SB W5 at bad64;split_ifs at bad64<;>omega)
          .obtain vB|vB:=lt_or_ge (a/2) 2
           .exact _c9 _E 0 VQ f3.1 vB hh9
           .exact _c8 _E 20 MQ.1 f3.2 f4.1 Pl vB
        .obtain hh8|hh8:=lt_or_ge (a/2) 3
         .exact _c9 _E 1 VQ f3.1 Pl Tj hh8
         .exact _c9 _E 2 KG MX Mv Rc TZ RF VQ f3.2 f9 Tj hh8
        .exact _c9 _E 3 KG MX Mv TZ RF VQ Zc.1 f6.2 f9 Pl Tj hh6
        .exact _c9 _E 4 KG MX Mv Rc TZ RF VQ f9 Pl Tj
        .exact _c5 _E 8 MQ.1 Pl
        .exact _c5 _E 9 MQ.2 Pl
     .exact _c9 _E 5 KG MX Mv Rc TZ RF VQ.1 f4.2 f9 Tj
 .obtain mZ|mZ:=lt_or_ge t 1
  .exact _c2 _E 17 Mv f6.1 f7 Tj mZ
  .obtain Ko|Ko:=Ko
   .obtain Vw|Vw:=lt_or_ge (t/2) 1
    .exact _c3 _E 28 Zc.2 mZ Vw
    .obtain Rm|Rm|Rm:=Rm
     .exact _c9 _E 6 KG MX Mv Rc MQ.2 Ko Rm Zc.1 f4.2 f6.2 f9 Vw
     .obtain hh5|hh5:=lt_or_ge (a/2) 2
      .obtain hh6|hh6:=lt_or_ge ((a+y+ρ-2*τ+t)/4) 1
       .exact _c9 _E 7 KG MX Qf Rc Ko Zc.1 Xc.2 ZC.2 f4.2 f6.2 f9 Tj Vw hh6
       .obtain hh7|hh7:=lt_or_ge (ρ/2) 0
        .obtain hh8|hh8:=lt_or_ge a 3
         .exact _c9 _E 8 ZO.2 Qf f8 hh7 hh8
         .obtain hh9|hh9:=lt_or_ge ((a+y+ρ-2*τ)/2) 2
          .exact _c9 _E 9 Qf Ko XJ.2 Tj hh8 hh9
          .exact _c9 _E 10 KG MX Mv Rc MQ.2 f3.1 XJ.1 f4.2 f8 f9 hh5 hh9
        .exact _c9 _E 11 KG MX ZO.1 Mv Rc MQ.2 Ko f5 f6.2 f9 mZ hh7
      .obtain hh6|hh6:=lt_or_ge t 3
       .exact _c9 _E 12 Mv f3.2 f4.1 f6.1 Tj hh5 hh6
       .obtain hh7|hh7:=lt_or_ge (t/2) 2
        .exact _c5 _E 4 Zc.2 hh6 hh7
        .obtain hh8|hh8:=lt_or_ge ρ (-2)
         .obtain hh9|hh9:=lt_or_ge (ρ/2) (-1)
          .obtain vB|vB:=lt_or_ge (a/2) 4
           .exact _c9 _E 13 Qf f3.1 f4.2 f8 vB hh8
           .exact _c9 _E 14 KG MX Mv Rc MQ.2 f3.2 Rm f4.2 f8 f9 vB
          .exact _c9 _E 15 ZO.1 hh8 hh9
         .exact _c9 _E 16 KG MX Mv Rc MQ.2 Ko f3.2 Zc.1 f6.2 f9 hh5 hh7 hh8
     .obtain hh5|hh5:=lt_or_ge (ρ/2) 0
      .obtain hh6|hh6:=lt_or_ge ((a+y+ρ-2*τ)/2) 2
       .exact _c9 _E 17 ZO.2 Qf Ko XJ.2 Tj hh5 hh6
       .exact _c9 _E 18 KG MX Mv Rc MQ.2 Rm XJ.1 f4.2 f8 f9 hh6
      .exact _c9 _E 11 KG MX ZO.1 Mv Rc MQ.2 Ko f5 f6.2 f9 mZ hh5
   .exact _c2 _E 26 Ko Tj
theorem FIP {j:ℕ} (OA:2<=j):
 Brp ⟨217832,2257344,0,-255312,-2257169,2906816,0⟩ CiF 2 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have Kw:=s.kind
 interval_cases k
 .have v:=K7 s div info OA
  norm_num [CiF,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
 .have v:=K8 s div info OA
  norm_num [CiF,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
 .have v:=K9 s div info OA
  by_cases ap:(1:ℤ)<=a<;>norm_num [CiF,SK.pen,SK.node,lK.eval,ap] at v ⊢<;>linarith only[v]
 .have v:=Kj s div info OA
  norm_num [CiF,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
 .have v:=L5 s div info OA
  norm_num [CiF,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
def CWT:SK:=⟨6291243,3014490,3936928,1003588,56791,274000,224671⟩
private theorem LI {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:j=1):
 0<=316136*((8*a+20*ρ-8*τ))+1470912*(H)+315511*(y)-1472734*(τ)+5000*((SB 2 τ))+1562000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+6291243:=by
 let _E:List Int:=[τ,a,y,ρ,H,a % 2,i,m,t,SB 2 τ,φ,τ/2,t/2]
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.ADk
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,OJ⟩:=s.z rfl
 have ASJ:=info.floor.second OA
 have f0:=Buy a ρ τ
 have f1:=CMV a y ρ τ
 have f2:=CRn a ρ τ
 have f4:=Buz a
 have f5:=Bu0 ha
 have f6:0<=2*t-a-H-y/\ 0<= -(2*t-a-H-y):=OD tt0
 have f7:0<=a:=ha
 have f8:0<=τ:=ht
 have f9:0<=i:=hn
 have MX:0<=m:=mn
 have Pt:0<=τ-2*(τ/2)/\ 0<= -(τ-2*(τ/2)):=OD dv
 have Mv:0<=H+1:=OD mh
 have Qf:0<=(8*a+20*ρ-8*τ)+12:=OD d
 have Rc:=BYv τ
 have TZ:=Cct τ
 have MQ : 0 <= y /\ 0 <= 1-y := by clear * - hy;split_ifs at hy <;> omega
 have Ko : 0 <= -τ /\ 0 <= -y \/ 0 <= τ-1 /\ 0 <= y-1 := by clear * - hy;split_ifs at hy <;> omega
 have RF:0<=τ-1 \/0<=(8*a+20*ρ-8*τ)-a+13:=OD OJ
 have Uw:0<= -τ \/0<=(8*a+20*ρ-8*τ)-a \/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(16):=OD OJ
 have PA:0<=(t)-2*(t/2)/\ 0<=1-(t)+2*(t/2):=OC
 have Vu:0<=φ+t-2*(t/2):=OD ASJ
 have Z9:0<=φ+1:=OD ASJ
 have XJ:=BJ0 (3*a+1)
 have Zc:=BJ0 (4*a+3*y+4*ρ+1)
 have Xc:=BJ0 (t+4*τ-y)
 have WH:0<=(t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))/\ 0<= -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=OC
 have tH:0<= -τ \/0<= -t-1 \/0<=1-a-ρ-6*τ \/0<= -(4*a+3*y+4*ρ+1)-1 \/0<= -(t+4*τ-y)-1 \/0<= -(t+4*τ-y+(a+y+ρ-2*τ))-1 \/0<=(a+y+ρ-2*τ) \/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1) \/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1) \/0<=φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y) \/0<=φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ)) \/0<=φ+(a+y+ρ-2*τ):=by
  clear * - info OA ha;by_cases eq:uiu a ρ τ y t
  .have ZI:=(info.ZI eq).second OA
   simp only[zz,AIO,AT2,ufA] at ZI
   omega
  unfold uiu ufA at eq
  omega
 have SU:=BYv τ
 have AZZ:0<=τ-2*(τ/2)/\ 0<=2*(τ/2)-τ:=OD dv
 have ALO:=Bui s.ADk
 have ANa:0<=τ:=by exact s.ht
 have AT7 : 0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) /\ 0 <= 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by have xx:=info.floor.Atv (by omega);unfold zz at xx;clear * - xx;omega
 have AZL:0<= -τ \/0<=(8*a+20*ρ-8*τ)+4*H-4*a+16 \/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+13 \/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+20:=by
  have hp0 (h:0<τ):=s.uv5 (by decide) h
  norm_num [ubQ.uhx,ubQ.ufX] at hp0
  exact OD hp0
 have ADO:=B9H τ
 have AX6:=CMC τ
 by_contra! bad64
 have KG:0<= -1-(316136*((8*a+20*ρ-8*τ))+1470912*(H)+315511*(y)-1472734*(τ)+5000*((SB 2 τ))+1562000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+6291243):=OD bad64
 obtain Tj|Tj:=lt_or_ge (t/2) 0
 .exact _c9 _E 19 Mv MQ.1 PA.2 f6.1 f7 Tj
 .obtain Ko|Ko:=Ko
  .obtain RF|RF:=RF
   .exact VU _E 15 Ko.1 RF
   .obtain Vw|Vw:=lt_or_ge ρ (-1)
    .obtain SX|SX:=lt_or_ge t 2
     .exact _c9 _E 20 Mv Qf MQ.1 f6.1 f8 Vw SX
     .obtain hh5|hh5:=lt_or_ge (t/2) 1
      .exact _c9 _E 21 PA.2 SX hh5
      .exact _c9 _E 22 KG SU MX Mv Ko.1 Ko.2 RF Vu Z9 f4.2 f6.2 f9 hh5
    .exact _c9 _E 23 KG SU MX Mv Qf Ko.1 Ko.2 Vu f5 f6.2 f9 Tj Vw
  .obtain tH|tH|tH|tH|tH|tH|tH|tH|tH|tH|tH|tH:=tH
   .exact VU _E 1 Ko.1 tH
   .exact _c3 _E 12 Mv Ko.2 tH f6.1 f7
   .exact _c9 _E 24 Qf Ko.1 tH f7
   .exact _c9 _E 25 Qf Ko.1 Ko.2 tH f7
   .exact _c9 _E 26 Mv MQ.2 Ko.1 tH f6.1 f7
   .exact _c9 _E 27 Mv Qf Ko.1 Ko.2 tH f6.1 f7
   .obtain Vw|Vw:=lt_or_ge (τ/2) 1
    .exact _c2 _E 28 Pt.2 Ko.1 Vw
    .obtain Uw|Uw|Uw:=Uw
     .exact VU _E 1 Ko.1 Uw
     .obtain AZL|AZL|AZL|AZL:=AZL
      .exact VU _E 15 AZL Ko.1
      .exact _c9 _E 28 KG SU MX AZL Mv MQ.2 Uw Z9 tH f4.2 f9
      .exact _c9 _E 29 KG SU MX AZL Mv MQ.2 Uw Z9 tH f4.2 f9
      .exact _c9 _E 30 KG SU MX AZL Mv MQ.2 Uw Z9 tH f4.2 f9
     .exact _c9 _E 31 KG SU MX Pt.1 Mv MQ.2 Uw Z9 tH f4.2 f9 Vw
   .obtain Uw|Uw|Uw:=Uw
    .exact VU _E 1 Ko.1 Uw
    .exact AUM _E 0 KG SU MX Mv MQ.2 Ko.1 Uw tH f4.2 f5 f6.2 f9
    .exact AUM _E 1 KG SU MX Mv Qf MQ.2 Ko.1 Uw tH f5 f6.2 f9
   .exact AUM _E 2 KG SU MX Mv Qf Ko.1 Ko.2 tH f4.2 f5 f6.2 f9
   .obtain Uw|Uw|Uw:=Uw
    .exact VU _E 1 Ko.1 Uw
    .exact AUM _E 3 KG SU MX Mv MQ.2 Ko.1 Uw Z9 tH f4.2 f9
    .exact AUM _E 4 KG SU MX Mv Qf MQ.2 Ko.1 Uw tH f4.2 f9
   .exact AUM _E 5 KG SU MX Mv Qf MQ.2 Ko.1 tH f4.2 f9
   .obtain Uw|Uw|Uw:=Uw
    .exact VU _E 1 Ko.1 Uw
    .obtain ADO|ADO|ADO:=ADO
     .exact AUM _E 6 KG SU MX ADO Mv MQ.2 Uw Z9 tH f4.2 f9
     .obtain AZL|AZL|AZL|AZL:=AZL
      .exact VU _E 15 AZL Ko.1
      .exact AUM _E 7 KG SU MX ADO AZL Mv MQ.2 Uw tH f4.2 f9
      .exact AUM _E 8 KG SU MX ADO AZL Mv MQ.2 Z9 tH f4.2 f9
      .exact AUM _E 9 KG SU MX ADO AZL Mv MQ.2 Z9 tH f4.2 f9
     .obtain AZL|AZL|AZL|AZL:=AZL
      .exact VU _E 15 AZL Ko.1
      .exact AUM _E 10 KG SU MX AZL Mv MQ.2 Uw Z9 tH f4.2 f9
      .exact AUM _E 11 KG SU MX AZL Mv MQ.2 Uw Z9 tH f4.2 f9
      .exact AUM _E 12 KG SU MX AZL Mv MQ.2 Uw Z9 tH f4.2 f9
    .exact AUM _E 13 KG SU MX Mv MQ.2 Ko.1 Uw tH f4.2 f5 f9
private theorem LL {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:j=1):
 0<=316136*((8*a+20*ρ-8*τ))+1470912*(H)+315511*(y)-1472734*(τ)+5000*((SB 2 τ))+1562000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+3014490:=by
 let _E:List Int:=[τ,a,y,ρ,H,a % 2,i,m,t,SB 2 τ,φ,τ/2,t/2,0,a/2,(a+y+ρ -2*τ)/2,0,ρ/2]
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.ADk
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,OJ,pos,first,tr⟩:=s.o rfl
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have ASJ:=info.floor.second OA
 have ze:=info.floor.Atv (by omega)
 unfold zz at ze
 have f0:=Buy a ρ τ
 have f1:=CMV a y ρ τ
 have f2:=CRn a ρ τ
 have f3:=Cc8 a
 have f4:=Buz a
 have f5:=Bu0 ha
 have f6:0<=2*t-a-H-y/\ 0<= -(2*t-a-H-y):=OD tt0
 have f7:0<=a:=ha
 have f8:0<=τ:=ht
 have f9:0<=i:=hn
 have MX:0<=m:=mn
 have Pt:0<=τ-2*(τ/2)/\ 0<= -(τ-2*(τ/2)):=OD dv
 have ZO:=Cp2 ρ
 have Mv:0<=H+1:=OD mh
 have Qf:0<=(8*a+20*ρ-8*τ)+8:=OD d
 have Rc:=BYv τ
 have TZ:=Cct τ
 have MQ : 0 <= y /\ 0 <= 1-y := by clear * - hy;split_ifs at hy <;> omega
 have Ko : 0 <= -τ /\ 0 <= -y \/ 0 <= τ-1 /\ 0 <= y-1 := by clear * - hy;split_ifs at hy <;> omega
 have Om:0<= -τ \/0<=(8*a+20*ρ-8*τ)+4*H-4*a+12 \/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+11 \/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+15:=OD hp
 have Uw:0<= -τ \/0<=(8*a+20*ρ-8*τ)-a \/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(12):=OD OJ
 have VQ:0<=(8*a+20*ρ-8*τ)-a+11 \/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(12):=OD OJ
 have PA:0<=(8*a+20*ρ-8*τ)+7 \/0<=H-a-1/\ 0<=τ-1:=OE d pos
 have Vu:0<=(8*a+20*ρ-8*τ)-(-3) \/0<=(-5)-(8*a+20*ρ-8*τ) \/0<=τ-(1) \/0<=(-1)-τ \/0<=a-(8) \/0<=(6)-a \/0<=H-5:=OD first
 have Rm:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\ 0<= -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=OD ze
 have yQ:0<=(t)-2*(t/2)/\ 0<=1-(t)+2*(t/2):=OC
 have XJ:0<=φ+t-2*(t/2):=OD ASJ
 have Zc:0<=φ+1:=OD ASJ
 have tH:=BJ0 (3*a+1)
 have f40:=BJ0 (4*a+3*y+4*ρ+1)
 have f41:=BJ0 (t+4*τ-y)
 have qG:0<=(t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))/\ 0<= -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=OC
 have Sc:0<= -τ \/0<= -t-1 \/0<=1-a-ρ-6*τ \/0<= -(4*a+3*y+4*ρ+1)-1 \/0<= -(t+4*τ-y)-1 \/0<= -(t+4*τ-y+(a+y+ρ-2*τ))-1 \/0<=(a+y+ρ-2*τ) \/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1) \/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1) \/0<=φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y) \/0<=φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ)) \/0<=φ+(a+y+ρ-2*τ):=by
  clear * - info OA ha;by_cases eq:uiu a ρ τ y t
  .have ZI:=(info.ZI eq).second OA
   simp only[zz,AIO,AT2,ufA] at ZI
   omega
  unfold uiu ufA at eq
  omega
 have SU:=BYv τ
 have AZZ:0<=τ-2*(τ/2)/\ 0<=2*(τ/2)-τ:=OD dv
 have ALO:=Bui s.ADk
 have ANa:0<=τ:=by exact s.ht
 have AT7 : 0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) /\ 0 <= 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by have xx:=info.floor.Atv (by omega);unfold zz at xx;clear * - xx;omega
 have ADO:=B9H τ
 have AX6:=CMC τ
 by_contra! bad64
 have KG:0<= -1-(316136*((8*a+20*ρ-8*τ))+1470912*(H)+315511*(y)-1472734*(τ)+5000*((SB 2 τ))+1562000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+3014490):=OD bad64
 obtain Tj|Tj:=lt_or_ge t 0
 .exact VU _E 4 Mv MQ.1 f6.1 f7 Tj
 .obtain Ko|Ko:=Ko
  .obtain hh2|hh2:=lt_or_ge (t/2) 0
   .exact AUM _E 14 yQ.2 Tj hh2
   .obtain PA|PA:=PA
    .obtain SX|SX:=lt_or_ge ρ 0
     .obtain hh5|hh5:=lt_or_ge (ρ/2) 0
      .obtain hh6|hh6:=lt_or_ge φ 0
       .obtain hh7|hh7:=lt_or_ge a 2
        .exact _c3 _E 26 PA f8 SX hh7
        .obtain hh8|hh8:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
         .exact AUM _E 15 MQ.1 Ko.1 PA Rm.2 hh7 hh8
         .obtain hh9|hh9:=lt_or_ge (2*a+5*ρ-2*τ) 1
          .obtain vB|vB:=lt_or_ge ρ (-1)
           .obtain VQ|VQ:=VQ
            .obtain hh12|hh12:=lt_or_ge t 2
             .exact AUM _E 16 Mv MQ.1 PA f6.1 f8 vB hh12
             .obtain hh13|hh13:=lt_or_ge (t/2) 1
              .exact _c9 _E 21 yQ.2 hh12 hh13
              .obtain hh14|hh14:=lt_or_ge (2*a+5*ρ-2*τ) (-1)
               .exact VU _E 27 PA hh14
               .obtain hh15|hh15:=lt_or_ge ((a+y+ρ-2*τ)/2) 2
                .exact AUM _E 17 MQ.1 Ko.1 PA Rm.2 vB hh15
                .obtain hh16|hh16:=lt_or_ge (ρ/2) (-1)
                 .obtain Vu|Vu|Vu|Vu|Vu|Vu|Vu:=Vu
                  .obtain hh18|hh18:=lt_or_ge (a/2) 4
                   .exact AUM _E 18 ZO.2 Vu f3.1 f4.2 f8 hh16 hh18
                   .obtain hh19|hh19:=lt_or_ge t 4
                    .exact _c4 _E 4 Mv MQ.1 f3.2 f4.1 f6.1 hh18 hh19
                    .obtain BzM|BzM:=lt_or_ge (t/2) 2
                     .exact AUM _E 19 yQ.2 hh19 BzM
                     .obtain C9j|C9j:=lt_or_ge (a/2) 5
                      .exact AUM _E 20 KG SU MX Ko.1 Ko.2 Vu f3.1 XJ f4.2 f6.2 f9 BzM C9j hh6
                      .obtain hh22|hh22:=lt_or_ge H 0
                       .obtain hh23|hh23:=lt_or_ge (a/2) 6
                        .obtain hh24|hh24:=lt_or_ge ρ (-4)
                         .exact AUM _E 21 Vu f3.1 f4.2 f8 hh23 hh24
                         .exact AUM _E 22 KG SU MX Ko.1 Ko.2 f3.2 XJ f6.2 f9 BzM C9j hh22 hh24 hh6
                        .exact AUM _E 23 VQ f3.2 f4.1 hh23 hh9
                       .exact AUM _E 24 KG SU MX MQ.1 Ko.1 VQ f3.2 Zc f4.2 f9 C9j hh22
                  .exact AUM _E 25 Vu hh14
                  .exact VU _E 15 Ko.1 Vu
                  .exact VU _E 18 Vu f8
                  .obtain hh18|hh18:=lt_or_ge (a/2) 4
                   .exact AUM _E 26 Vu f3.1 f4.2 hh18
                   .obtain hh19|hh19:=lt_or_ge (t/2) 2
                    .exact AUM _E 27 Mv MQ.1 Vu yQ.2 f6.1 hh19
                    .obtain BzM|BzM:=lt_or_ge ρ (-4)
                     .exact AUM _E 28 VQ f8 BzM hh9
                     .exact AUM _E 29 KG SU MX Ko.1 Ko.2 VQ XJ f4.2 f6.2 f9 hh19 BzM hh6
                  .exact AUM _E 30 ZO.2 PA Vu f8 hh16
                  .exact AUM _E 31 KG SU MX MQ.1 Ko.1 PA Vu Zc f4.2 f9
                 .exact AOc _E 0 KG SU MX ZO.1 Mv Ko.2 Rm.1 Zc f4.2 f8 f9 hh15 hh16
            .first | linarith only[KG,SU,MX,MQ,VQ,PA,Zc,f4,f8,f9,vB] | (unfold SB W5 at bad64;split_ifs at bad64<;>omega)
           .exact AOc _E 1 KG SU MX Mv Ko.2 Rm.1 Zc f4.2 f8 f9 vB hh8
          .exact AOc _E 2 KG SU MX Mv MQ.1 Ko.1 Zc f4.2 f9 hh9
       .obtain hh7|hh7:=lt_or_ge a 2
        .exact _c3 _E 26 PA f8 SX hh7
        .obtain hh8|hh8:=lt_or_ge t 1
         .exact _c3 _E 27 Mv MQ.1 f6.1 hh7 hh8
         .obtain hh9|hh9:=lt_or_ge (a/2) 1
          .exact _c4 _E 14 f3.1 f4.2 hh7 hh9
          .obtain vB|vB:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
           .exact AOc _E 3 KG SU MX MQ.1 Ko.1 PA f3.2 Rm.2 f6.2 f9 vB hh6 hh8 hh9
           .obtain AGi|AGi:=lt_or_ge (a/2) 2
            .exact AOc _E 4 KG SU MX Mv Ko.2 f3.1 Rm.1 f4.2 f8 f9 vB AGi hh6
            .obtain hh12|hh12:=lt_or_ge t 2
             .exact VU _E 11 Mv MQ.1 f3.2 f4.1 f6.1 AGi hh12
             .obtain VQ|VQ:=VQ
              .obtain hh14|hh14:=lt_or_ge (t/2) 1
               .exact _c9 _E 21 yQ.2 hh12 hh14
               .obtain hh15|hh15:=lt_or_ge a 5
                .exact AOc _E 5 KG SU MX Ko.1 Ko.2 PA f3.2 f6.2 f9 AGi hh12 hh15 hh6
                .obtain hh16|hh16:=lt_or_ge ((a+y+ρ-2*τ)/2) 2
                 .exact _c4 _E 1 MQ.1 Ko.1 PA Rm.2 hh15 hh16
                 .obtain hh17|hh17:=lt_or_ge (2*a+5*ρ-2*τ) 0
                  .obtain Vu|Vu|Vu|Vu|Vu|Vu|Vu:=Vu
                   .exact VU _E 16 Vu hh17
                   .exact AOc _E 6 Ko.2 VQ Vu Rm.1 f8 hh16
                   .exact VU _E 15 Ko.1 Vu
                   .exact VU _E 18 Vu f8
                   .exact VU _E 19 VQ Vu hh17
                   .exact AOc _E 7 KG SU MX Mv Ko.2 Vu Rm.1 f4.2 f8 f9 hh16 hh6
                   .exact AOc _E 8 KG SU MX MQ.1 Ko.1 PA Vu f4.2 f9 hh6
                  .exact AOc _E 9 KG SU MX Mv MQ.1 Ko.1 f4.2 f9 hh17 hh6
              .exact AOc _E 10 KG SU MX MQ.1 Ko.1 VQ PA f3.2 f6.2 f9 AGi hh12 hh6
      .exact _c2 _E 24 ZO.1 SX hh5
     .exact AOc _E 11 KG SU MX Ko.1 Ko.2 Zc f4.2 f6.2 f7 f9 Tj SX
    .exact VU _E 15 Ko.1 PA.2
  .obtain PA|PA:=PA
   .obtain Vw|Vw:=lt_or_ge (τ/2) 1
    .exact _c2 _E 28 Pt.2 Ko.1 Vw
    .obtain Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc:=Sc
     .exact VU _E 1 Ko.1 Sc
     .exact _c5 _E 13 Sc Tj
     .exact AOc _E 12 Pt.1 PA Sc f7 Vw
     .exact AOc _E 13 Ko.1 Ko.2 PA Sc f7
     .exact _c5 _E 16 Pt.1 MQ.2 Sc Tj Vw
     .exact AOc _E 14 Pt.1 PA Sc f7 Tj Vw
     .obtain hh5|hh5:=lt_or_ge t 2
      .exact AOc _E 15 KG SU MX Pt.1 Mv MQ.2 Zc f4.2 Sc f6.1 f9 Vw hh5
      .obtain hh6|hh6:=lt_or_ge (t/2) 1
       .exact _c9 _E 21 yQ.2 hh5 hh6
       .obtain Uw|Uw|Uw:=Uw
        .exact VU _E 1 Ko.1 Uw
        .obtain hh8|hh8:=lt_or_ge a 4
         .exact AOc _E 16 KG SU MX Pt.1 MQ.2 XJ f4.2 Sc f6.2 f9 Vw hh5 hh6 hh8
         .obtain hh9|hh9:=lt_or_ge (a/2) 2
          .exact AOc _E 17 f3.1 f4.2 hh8 hh9
          .obtain Om|Om|Om|Om:=Om
           .exact VU _E 1 Ko.1 Om
           .obtain AGi|AGi:=lt_or_ge t 3
            .exact AOc _E 18 KG SU MX Mv MQ.2 Om f3.2 XJ Sc f6.1 f9 AGi hh6 hh9
            .obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
             .obtain hh13|hh13:=lt_or_ge t 4
              .obtain hh14|hh14:=lt_or_ge ρ 0
               .exact AOc _E 19 Mv Ko.2 Uw Rm.2 f6.1 hh12 hh13 hh14
               .exact AOc _E 20 KG SU MX Mv MQ.2 Zc f4.2 Sc f6.2 f9 AGi hh14
              .exact AOc _E 21 KG SU MX MQ.2 Om Uw Zc f4.2 Sc f6.2 f9 hh13
             .exact AOc _E 22 KG SU MX Pt.1 Mv MQ.2 Om Rm.1 Zc f4.2 f9 hh12 Vw
           .first | linarith only[KG,SU,MX,Pt,Mv,Om,XJ,Zc,f4,f6,f9,Vw,hh6] | (unfold SB W5 at bad64;split_ifs at bad64<;>omega)
           .exact AOc _E 23 KG SU MX Pt.1 Mv MQ.2 Om f3.2 XJ f4.2 f6.2 f9 Vw hh6 hh9
        .obtain hh8|hh8:=lt_or_ge a 4
         .exact AOc _E 16 KG SU MX Pt.1 MQ.2 XJ f4.2 Sc f6.2 f9 Vw hh5 hh6 hh8
         .obtain hh9|hh9:=lt_or_ge (a/2) 2
          .exact AOc _E 17 f3.1 f4.2 hh8 hh9
          .obtain vB|vB:=lt_or_ge t 3
           .exact AOc _E 24 KG SU MX Mv MQ.2 Uw f3.2 XJ Sc f6.1 f9 vB hh6 hh9
           .obtain AGi|AGi:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
            .obtain hh12|hh12:=lt_or_ge τ 3
             .exact AOc _E 25 KG SU MX Ko.2 Uw f3.2 Rm.2 Zc f9 AGi hh12 hh8 hh9
             .obtain hh13|hh13:=lt_or_ge (τ/2) 2
              .exact _c4 _E 16 Pt.2 hh12 hh13
              .exact AOc _E 26 KG SU MX Pt.1 Mv MQ.2 Uw Zc f4.2 Sc f9 hh13
            .exact AOc _E 27 KG SU MX Pt.1 Mv MQ.2 Uw Rm.1 Zc f4.2 f9 AGi Vw
     .obtain hh5|hh5:=lt_or_ge ρ 1
      .obtain Uw|Uw|Uw:=Uw
       .exact VU _E 1 Ko.1 Uw
       .exact AOc _E 28 KG SU MX Pt.1 Mv MQ.2 Uw f4.2 Sc f6.2 f9 Vw hh5
       .obtain hh7|hh7:=lt_or_ge φ 2
        .exact AOc _E 29 KG SU MX Pt.1 MQ.2 PA f4.2 Sc f6.2 f9 Vw hh5 hh7
        .first | linarith only[KG,SU,MX,Pt,Ko,Uw,PA,f4,f9,Vw,hh5,hh7] | (unfold SB W5 at bad64;split_ifs at bad64<;>omega)
      .exact AOc _E 30 KG SU MX Mv MQ.2 PA Sc f5 f6.2 f7 f9 hh5
     .exact AOc _E 31 KG SU MX Pt.1 Mv Ko.2 PA f4.2 Sc f6.2 f9 Tj Vw
     .obtain VQ|VQ:=VQ
      .obtain Uw|Uw|Uw:=Uw
       .exact VU _E 1 Ko.1 Uw
       .exact ASA _E 0 KG SU MX Pt.1 Mv MQ.2 Uw Zc f4.2 Sc f9 Vw
       .exact ASA _E 1 KG SU MX Pt.1 Mv MQ.2 Uw VQ f4.2 Sc f9 Vw
      .exact ASA _E 2 KG SU MX Pt.1 Mv MQ.2 VQ PA f4.2 Sc f9 Vw
     .exact ASA _E 3 KG SU MX Pt.1 Mv MQ.2 PA f4.2 Sc f9 Vw
     .obtain Uw|Uw|Uw:=Uw
      .exact VU _E 1 Ko.1 Uw
      .obtain hh6|hh6:=lt_or_ge (2*a+5*ρ-2*τ) 1
       .exact ASA _E 4 KG SU MX Pt.1 Mv MQ.2 Uw f4.2 Sc f9 Vw hh6
       .obtain Om|Om|Om|Om:=Om
        .exact VU _E 1 Ko.1 Om
        .obtain hh8|hh8:=lt_or_ge (a/2) 2
         .obtain hh9|hh9:=lt_or_ge t 2
          .exact ASA _E 5 KG SU MX Pt.1 Mv MQ.2 f4.2 Sc f6.1 f9 Vw hh6 hh9
          .exact ASA _E 6 KG SU MX Pt.1 MQ.2 Uw f3.1 f4.2 Sc f6.2 f9 Vw hh8 hh9
         .obtain hh9|hh9:=lt_or_ge ρ 0
          .exact ASA _E 7 KG SU MX Pt.1 Ko.2 Om Uw Zc f4.2 f9 Vw hh9
          .exact ASA _E 8 KG SU MX Mv MQ.2 Uw f3.2 f4.2 Sc f9 hh8 hh9
        .exact ASA _E 9 KG SU MX Pt.1 Mv MQ.2 Om Zc f4.2 Sc f9 Vw
        .exact ASA _E 10 KG SU MX Pt.1 Mv MQ.2 Om Zc f4.2 Sc f9 Vw
      .obtain hh6|hh6:=lt_or_ge H 0
       .obtain hh7|hh7:=lt_or_ge a 1
        .exact ASA _E 11 KG SU MX Pt.1 Mv MQ.2 PA Sc f5 f9 Vw hh7
        .obtain hh8|hh8:=lt_or_ge t 1
         .exact ASA _E 12 Mv Ko.2 f6.1 hh7 hh8
         .obtain hh9|hh9:=lt_or_ge (a/2) 1
          .exact ASA _E 13 MQ.2 f3.1 f4.2 f6.2 hh6 hh8 hh9
          .obtain vB|vB:=lt_or_ge a 3
           .exact ASA _E 14 KG SU MX Pt.1 Mv MQ.2 Uw f3.2 Sc f9 vB Vw hh9
           .obtain AGi|AGi:=lt_or_ge t 2
            .exact ASA _E 15 Mv Ko.2 f6.1 vB AGi
            .obtain hh12|hh12:=lt_or_ge (a/2) 2
             .exact ASA _E 16 MQ.2 f3.1 f4.2 f6.2 AGi hh12 hh6
             .obtain hh13|hh13:=lt_or_ge t 3
              .exact ASA _E 17 KG SU MX Pt.1 Mv MQ.2 Uw f3.2 Sc f6.1 f9 hh12 hh13 Vw
              .exact ASA _E 18 KG SU MX MQ.2 Uw Zc f4.2 Sc f6.2 f9 hh13 hh6
       .obtain hh7|hh7:=lt_or_ge (2*a+5*ρ-2*τ) (-1)
        .exact VU _E 27 PA hh7
        .obtain hh8|hh8:=lt_or_ge (a/2) 1
         .exact ASA _E 19 KG SU MX Pt.1 MQ.2 PA f3.1 f4.2 Sc f9 Vw hh6 hh8
         .exact ASA _E 20 KG SU MX Pt.1 MQ.2 Uw f3.2 f4.2 Sc f9 Vw hh6 hh8
   .obtain Vw|Vw:=lt_or_ge (τ/2) 1
    .exact _c2 _E 28 Pt.2 Ko.1 Vw
    .obtain Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc:=Sc
     .exact VU _E 1 Ko.1 Sc
     .exact _c5 _E 13 Sc Tj
     .exact ASA _E 21 Pt.1 Qf Sc f7 Vw
     .exact ASA _E 22 Qf Ko.1 Ko.2 Sc f7
     .exact ASA _E 23 MQ.2 PA.1 PA.2 Sc f6.1 f7
     .exact ASA _E 24 Qf Ko.1 Ko.2 PA.1 Sc f6.1 f7
     .exact ASA _E 25 KG SU MX Qf MQ.2 PA.1 PA.2 Zc f4.2 Sc f9
     .exact ASA _E 26 KG SU MX Pt.1 Qf MQ.2 PA.1 Sc f5 f6.2 f7 f9 Vw
     .exact ASA _E 27 KG SU MX Qf Ko.1 Ko.2 PA.1 f4.2 Sc f6.2 f7 f9
     .exact ASA _E 28 KG SU MX Qf MQ.2 PA.1 PA.2 f4.2 Sc f7 f9
     .exact ASA _E 29 KG SU MX Qf MQ.2 PA.1 PA.2 f4.2 Sc f7 f9
     .exact ASA _E 30 KG SU MX Qf MQ.2 PA.1 PA.2 f4.2 Sc f7 f9
private theorem LP {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:j=1):
 0<=316136*((8*a+20*ρ-8*τ))+1470912*(H)+315511*(y)-1472734*(τ)+5000*((SB 2 τ))+1562000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))-274000*(if (1:ℤ)<=a then (1:ℤ) else 0)+0:=by
 let _E:List Int:=[τ,a,y,ρ,H,a % 2,0,0,t,0,φ,τ/2,t/2,0,a/2,0,(a+y+ρ -2*τ+t)/2,0,0,(((a+y+ρ -2*τ+t)/2)+t)/2]
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.ADk
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,OJ,pos,mi,tr,no4⟩:=s.d rfl
 have hp:=s.umi
 have ASJ:=info.floor.second OA
 have ze:=info.floor.Atv (by omega)
 unfold zz at ze
 have f0:=Buy a ρ τ
 have f1:=CMV a y ρ τ
 have f2:=CRn a ρ τ
 have f3:=Cc8 a
 have f4:=Buz a
 have f5:=Bu0 ha
 have f6:0<=2*t-a-H-y/\ 0<= -(2*t-a-H-y):=OD tt0
 have f7:0<=a:=ha
 have f8:0<=τ:=ht
 have f9:0<=i:=hn
 have MX:0<=m:=mn
 have Pt:0<=τ-2*(τ/2)/\ 0<= -(τ-2*(τ/2)):=OD dv
 have Mv:0<=H:=OD mh
 have Qf:0<=(8*a+20*ρ-8*τ):=OD d
 have Rc:=BYv τ
 have TZ:=Cct τ
 have MQ : 0 <= y /\ 0 <= 1-y := by clear * - hy;split_ifs at hy <;> omega
 have Ko : 0 <= -τ /\ 0 <= -y \/ 0 <= τ-1 /\ 0 <= y-1 := by clear * - hy;split_ifs at hy <;> omega
 have Om:0<= -τ \/0<=(8*a+20*ρ-8*τ)+4*H-4*a+(-4) \/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+3 \/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+5:=OD hp
 have RF:0<=τ-1 \/0<=(8*a+20*ρ-8*τ)-a+0:=OD OJ
 have PA:0<= -a/\ 0<= -(if (1:ℤ)<=a then (1:ℤ) else 0) \/0<=a-1/\ 0<=(if (1:ℤ)<=a then (1:ℤ) else 0)-1/\ 0<=1-(if (1:ℤ)<=a then (1:ℤ) else 0):=by split_ifs<;>omega
 have Vu:0<=1-(if (1:ℤ)<=a then (1:ℤ) else 0):=by split_ifs<;>omega
 have Z9:0<=(8*a+20*ρ-8*τ)-1 \/0<= -τ \/0<=H-a-1:=OE pos d
 have Xc:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\ 0<= -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=OD ze
 have WH:0<=(t)-2*(t/2)/\ 0<=1-(t)+2*(t/2):=OC
 have ZC:0<=φ+t-2*(t/2):=OD ASJ
 have kG:0<=φ+1:=OD ASJ
 have tH:0<=((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\ 0<=1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=OC
 have f40:0<=((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)/\ 0<= -(((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)):=OC
 have qG:0<=(((a+y+ρ-2*τ+t)/2)+t)-2*(((a+y+ρ-2*τ+t)/2+t)/2)/\ 0<=1-(((a+y+ρ-2*τ+t)/2)+t)+2*(((a+y+ρ-2*τ+t)/2+t)/2):=OC
 have XW:=BJ0 (3*a+1)
 have f44:=BJ0 (4*a+3*y+4*ρ+1)
 have Sc:=BJ0 (t+4*τ-y)
 have f46:0<=(t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))/\ 0<= -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=OC
 have ZE:0<= -τ \/0<= -t-1 \/0<=1-a-ρ-6*τ \/0<= -(4*a+3*y+4*ρ+1)-1 \/0<= -(t+4*τ-y)-1 \/0<= -(t+4*τ-y+(a+y+ρ-2*τ))-1 \/0<=(a+y+ρ-2*τ)+t \/0<=2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t:=by
  clear * - info OA ha;by_cases eq:uiu a ρ τ y t
  .have ZI:=(info.ZI eq).AE6.2
   simp only[zz,AIO] at ZI
   omega
  unfold uiu ufA at eq
  omega
 have Sp:0<= -τ \/0<= -t-1 \/0<=1-a-ρ-6*τ \/0<= -(4*a+3*y+4*ρ+1)-1 \/0<= -(t+4*τ-y)-1 \/0<= -(t+4*τ-y+(a+y+ρ-2*τ))-1 \/0<=(a+y+ρ-2*τ) \/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1) \/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1) \/0<=φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y) \/0<=φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ)) \/0<=φ+(a+y+ρ-2*τ):=by
  clear * - info OA ha;by_cases eq:uiu a ρ τ y t
  .have ZI:=(info.ZI eq).second OA
   simp only[zz,AIO,AT2,ufA] at ZI
   omega
  unfold uiu ufA at eq
  omega
 have SU:=BYv τ
 have AZZ:0<=τ-2*(τ/2)/\ 0<=2*(τ/2)-τ:=OD dv
 have ALO:=Bui s.ADk
 have ANa:0<=τ:=by exact s.ht
 have AT7 : 0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) /\ 0 <= 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by have xx:=info.floor.Atv (by omega);unfold zz at xx;clear * - xx;omega
 have ADO:=B9H τ
 have AX6:=CMC τ
 by_contra! bad64
 have KG:0<= -1-(316136*((8*a+20*ρ-8*τ))+1470912*(H)+315511*(y)-1472734*(τ)+5000*((SB 2 τ))+1562000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))-274000*(if (1:ℤ)<=a then (1:ℤ) else 0)+0):=OD bad64
 obtain PA|PA:=PA
 .obtain mZ|mZ:=lt_or_ge φ 0
  .obtain hh2|hh2:=lt_or_ge (t/2) 0
   .exact ASA _E 31 Mv MQ.1 WH.2 f6.1 f7 hh2
   .obtain Ko|Ko:=Ko
    .linarith only[KG,SU,MX,Qf,Ko,PA,ZC,f5,f6,f9,mZ,hh2]
    .obtain SX|SX:=lt_or_ge (τ/2) 1
     .exact _c2 _E 28 Pt.2 Ko.1 SX
     .obtain Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp:=Sp
      .exact VU _E 1 Ko.1 Sp
      .exact AQJ _E 0 Mv Ko.2 Sp f6.1 f7
      .exact AQJ _E 1 Pt.1 Qf Sp f7 SX
      .exact AQJ _E 2 Qf Ko.1 Ko.2 Sp f7
      .exact AQJ _E 3 Pt.1 MQ.2 ZC Sp mZ hh2 SX
      .exact AQJ _E 4 Pt.1 Qf ZC Sp f7 mZ hh2 SX
      .linarith only[KG,SU,MX,Pt,MQ,PA,ZC,f4,Sp,f6,f9,mZ,hh2,SX]
      .linarith only[KG,SU,MX,Pt,Qf,MQ,PA,Sp,f5,f6,f7,f9,mZ,SX]
      .linarith only[KG,SU,MX,Pt,Qf,Ko,PA,f4,Sp,f6,f7,f9,mZ,SX]
      .linarith only[KG,SU,MX,Pt,MQ,PA,ZC,f4,Sp,f6,f9,mZ,hh2,SX]
      .exact AQJ _E 5 Pt.1 MQ.2 Sp mZ SX
      .linarith only[KG,SU,MX,Pt,MQ,PA,ZC,f4,Sp,f6,f9,mZ,hh2,SX]
  .obtain Ko|Ko:=Ko
   .linarith only[KG,SU,MX,Mv,Qf,MQ,Ko,PA,f5,f9,mZ]
   .obtain Z9|Z9|Z9:=Z9
    .obtain Om|Om|Om|Om:=Om
     .exact VU _E 1 Ko.1 Om
     .obtain hh5|hh5:=lt_or_ge t 1
      .exact AQJ _E 6 Mv Ko.2 f6.1 f7 hh5
      .obtain hh6|hh6:=lt_or_ge τ 2
       .linarith only[KG,SU,MX,MQ,PA,Z9,f5,f6,f9,mZ,hh5,hh6]
       .obtain Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp:=Sp
        .exact VU _E 1 Ko.1 Sp
        .exact AQJ _E 7 Sp hh5
        .exact AQJ _E 8 Z9 Sp f7 hh6
        .exact AQJ _E 9 Ko.1 Ko.2 Z9 Sp f7
        .exact AQJ _E 10 MQ.2 Sp hh5 hh6
        .exact AQJ _E 11 Z9 Sp f7 hh5 hh6
        .linarith only[KG,SU,MX,MQ,PA,f4,Sp,f6,f9,mZ,hh5,hh6]
        .obtain hh8|hh8:=lt_or_ge ((a+y+ρ-2*τ+t)/2) 0
         .obtain ZE|ZE|ZE|ZE|ZE|ZE|ZE|ZE:=ZE
          .exact VU _E 1 Ko.1 ZE
          .exact AQJ _E 7 ZE hh5
          .exact AQJ _E 8 Z9 ZE f7 hh6
          .exact AQJ _E 9 Ko.1 Ko.2 Z9 ZE f7
          .exact AQJ _E 10 MQ.2 ZE hh5 hh6
          .exact AQJ _E 11 Z9 ZE f7 hh5 hh6
          .linarith only[KG,SU,MX,MQ,PA,Z9,ZE,f5,f6,f9,mZ,hh6]
          .obtain vB|vB:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
           .linarith only[KG,SU,MX,MQ,PA,Z9,Xc,Sp,f5,f6,f9,vB,hh5]
           .linarith only[KG,SU,MX,MQ,PA,Xc,f5,f6,f9,mZ,vB,hh5,hh6]
         .linarith only[KG,SU,MX,MQ,PA,Z9,tH,f5,f6,f9,mZ,hh6,hh8]
        .linarith only[KG,SU,MX,MQ,PA,Z9,f4,Sp,f6,f9,hh5,hh6]
        .linarith only[KG,SU,MX,MQ,PA,Z9,f4,Sp,f6,f9,hh5,hh6]
        .linarith only[KG,SU,MX,MQ,PA,Z9,f4,Sp,f6,f9,hh5,hh6]
        .linarith only[KG,SU,MX,MQ,PA,Z9,f4,Sp,f6,f9,hh5,hh6]
     .linarith only[KG,SU,MX,Mv,Ko,Om,PA,f4,f7,f9,mZ]
     .linarith only[KG,SU,MX,Mv,Ko,Om,PA,f4,f7,f9,mZ]
    .exact VU _E 1 Ko.1 Z9
    .obtain SX|SX:=lt_or_ge ρ 1
     .linarith only[Qf,Ko,PA,SX]
     .obtain Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp:=Sp
      .exact VU _E 1 Ko.1 Sp
      .exact AQJ _E 0 Mv Ko.2 Sp f6.1 f7
      .linarith only[KG,SU,MX,Ko,PA,Z9,Sp,f5,f7,f9,mZ,SX]
      .exact _c5 _E 15 Ko.2 Sp f7 SX
      .linarith only[KG,SU,MX,MQ,PA,Z9,Sp,f5,f6,f7,f9,mZ,SX]
      .linarith only[KG,SU,MX,Ko,PA,Z9,Sp,f5,f6,f7,f9,mZ,SX]
      .linarith only[KG,SU,MX,MQ,PA,Z9,Sp,f5,f7,f9,mZ,SX]
      .obtain hh6|hh6:=lt_or_ge (t+4*τ-y) 9
       .linarith only[KG,SU,MX,MQ,PA,Z9,Sp,f5,f6,f7,f9,SX,hh6]
       .obtain hh7|hh7:=lt_or_ge φ 1
        .linarith only[KG,SU,MX,MQ,PA,Z9,Sp,f5,f6,f7,f9,SX,hh7]
        .obtain hh8|hh8:=lt_or_ge τ 3
         .linarith only[KG,SU,MX,Mv,Ko,PA,f5,f7,f9,SX,hh7,hh8]
         .linarith only[KG,SU,MX,Qf,MQ,PA,Z9,Sp,f5,f6,f7,f9,hh8]
      .linarith only[KG,SU,MX,Qf,Ko,PA,Z9,Sp,f5,f6,f7,f9,SX]
      .linarith only[KG,SU,MX,MQ,PA,Z9,Sp,f5,f7,f9,mZ,SX]
      .linarith only[KG,SU,MX,MQ,PA,Z9,Sp,f5,f7,f9,mZ,SX]
      .linarith only[KG,SU,MX,Qf,MQ,PA,Z9,Sp,f5,f7,f9,SX]
 .obtain mZ|mZ:=lt_or_ge t 1
  .linarith only[Mv,MQ,PA,f6,mZ]
  .obtain Ko|Ko:=Ko
   .obtain Vw|Vw:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
    .linarith only[Qf,MQ,Ko,PA,Xc,Vw]
    .obtain SX|SX:=lt_or_ge a 3
     .linarith only[KG,SU,MX,Ko,Vu,Xc,kG,f4,f6,f8,f9,mZ,Vw,SX]
     .obtain hh5|hh5:=lt_or_ge t 2
      .exact AQJ _E 12 Mv MQ.1 f6.1 SX hh5
      .obtain hh6|hh6:=lt_or_ge (t/2) 1
       .exact _c9 _E 21 WH.2 hh5 hh6
       .obtain RF|RF:=RF
        .exact VU _E 15 Ko.1 RF
        .obtain hh8|hh8:=lt_or_ge (a/2) 2
         .linarith only[KG,SU,MX,Qf,Ko,Vu,f3,ZC,f4,f6,f9,hh5,hh6,hh8]
         .obtain hh9|hh9:=lt_or_ge (a+y+ρ-2*τ) 4
          .linarith only[KG,SU,MX,Mv,MQ,Ko,RF,Vu,f3,ZC,f6,f9,hh6,hh8,hh9]
          .obtain vB|vB:=lt_or_ge (2*a+5*ρ-2*τ) 2
           .exact AQJ _E 13 Ko.2 RF f8 vB hh9
           .obtain AGi|AGi:=lt_or_ge (((a+y+ρ-2*τ+t)/2+t)/2) 3
            .linarith only[KG,SU,MX,Mv,Ko,Vu,ZC,tH,f4,qG,f6,f8,f9,AGi,hh6,hh9]
            .obtain hh12|hh12:=lt_or_ge (a/2) 3
             .linarith only[KG,SU,MX,Ko,RF,Vu,f3,ZC,tH,f4,qG,f6,f9,AGi,hh12,hh6]
             .obtain hh13|hh13:=lt_or_ge t 4
              .linarith only[KG,SU,MX,Mv,MQ,Ko,RF,Vu,f3,kG,f6,f9,hh12,hh13]
              .obtain hh14|hh14:=lt_or_ge (a/2) 4
               .linarith only[KG,SU,MX,Ko,RF,Vu,f3,kG,f4,f6,f9,hh13,hh14]
               .obtain hh15|hh15:=lt_or_ge t 5
                .linarith only[KG,SU,MX,Mv,MQ,Ko,RF,Vu,f3,kG,f6,f9,hh14,hh15]
                .linarith only[KG,SU,MX,Mv,Ko,RF,Vu,kG,f4,f6,f9,hh15]
   .obtain Z9|Z9|Z9:=Z9
    .obtain Om|Om|Om|Om:=Om
     .exact VU _E 1 Ko.1 Om
     .obtain hh5|hh5:=lt_or_ge (τ/2) 1
      .exact _c2 _E 28 Pt.2 Ko.1 hh5
      .obtain Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp:=Sp
       .exact VU _E 1 Ko.1 Sp
       .exact AQJ _E 7 Sp mZ
       .linarith only[Pt,PA,Z9,Sp,hh5]
       .linarith only[Pt,Ko,PA,Z9,Sp,hh5]
       .exact AQJ _E 14 Pt.1 MQ.2 Sp mZ hh5
       .linarith only[Pt,Mv,Ko,Om,PA,Sp,f6,hh5]
       .obtain hh7|hh7:=lt_or_ge (a/2) 1
        .linarith only[KG,SU,MX,Pt,Mv,MQ,Vu,f3,kG,f4,Sp,f9,hh5,hh7]
        .obtain hh8|hh8:=lt_or_ge (((a+y+ρ-2*τ+t)/2+t)/2) 1
         .exact AQJ _E 15 Mv Ko.2 f3.2 tH.2 f4.1 qG.2 Sp f6.1 hh7 hh8
         .obtain hh9|hh9:=lt_or_ge a 3
          .linarith only[KG,SU,MX,Pt,Mv,MQ,Vu,f3,kG,Sp,f9,hh5,hh7,hh9]
          .obtain vB|vB:=lt_or_ge (t/2) 1
           .exact AQJ _E 16 Mv Ko.2 WH.2 f6.1 vB hh9
           .first | linarith only[KG,SU,MX,MQ,Om,Vu,ZC,kG,f4,Sp,f6,f9,vB,hh9] | (unfold SB W5 at bad64;split_ifs at bad64<;>omega)
       .obtain hh7|hh7:=lt_or_ge (((a+y+ρ-2*τ+t)/2+t)/2) 1
        .obtain ZE|ZE|ZE|ZE|ZE|ZE|ZE|ZE:=ZE
         .exact VU _E 1 Ko.1 ZE
         .exact AQJ _E 7 ZE mZ
         .linarith only[Mv,Ko,Om,PA,tH,qG,ZE,f6,hh7]
         .linarith only[Mv,Ko,Om,PA,tH,qG,ZE,f6,hh7]
         .exact AQJ _E 14 Pt.1 MQ.2 ZE mZ hh5
         .linarith only[Mv,Ko,Om,PA,tH,qG,ZE,f6,hh7]
         .obtain hh9|hh9:=lt_or_ge t 2
          .linarith only[KG,SU,MX,Pt,Mv,MQ,Vu,f4,ZE,Sp,f6,f9,hh5,hh9]
          .linarith only[KG,SU,MX,MQ,PA,Vu,Z9,tH,f4,qG,Sp,f6,f9,hh7,hh9]
         .obtain hh9|hh9:=lt_or_ge τ 3
          .obtain vB|vB:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
           .linarith only[Ko,PA,Z9,Xc,vB,hh9]
           .linarith only[KG,SU,MX,Pt,Mv,MQ,Vu,Xc,kG,f4,qG,ZE,f6,f9,vB,hh5,hh7]
          .linarith only[KG,SU,MX,MQ,Om,PA,Vu,f4,qG,ZE,Sp,f6,f9,hh7,hh9]
        .obtain hh8|hh8:=lt_or_ge ρ 1
         .linarith only[KG,SU,MX,Pt,MQ,Om,Vu,Z9,f4,Sp,f6,f9,hh5,hh8]
         .linarith only[KG,SU,MX,MQ,PA,Vu,kG,tH,f4,qG,Sp,f6,f9,hh7,hh8]
       .linarith only[KG,SU,MX,Pt,Ko,Om,PA,Vu,Z9,f4,Sp,f6,f9,hh5]
       .linarith only[KG,SU,MX,Pt,Mv,MQ,Om,PA,Vu,f4,Sp,f9,hh5]
       .linarith only[KG,SU,MX,Pt,Mv,MQ,Om,PA,Vu,f4,Sp,f9,hh5]
       .linarith only[KG,SU,MX,Pt,Mv,MQ,Om,PA,Vu,f4,Sp,f9,hh5]
     .linarith only[KG,SU,MX,Mv,Ko,Om,PA,Vu,kG,f4,f9]
     .linarith only[KG,SU,MX,Mv,Ko,Om,PA,Vu,kG,f4,f9]
    .exact VU _E 1 Ko.1 Z9
    .obtain SX|SX:=lt_or_ge (τ/2) 1
     .exact _c2 _E 28 Pt.2 Ko.1 SX
     .obtain Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp:=Sp
      .exact VU _E 1 Ko.1 Sp
      .exact AQJ _E 7 Sp mZ
      .linarith only[Pt,Qf,PA,Sp,SX]
      .linarith only[Pt,Qf,Ko,PA,Sp,SX]
      .linarith only[Pt,MQ,PA,Z9,Sp,f6,SX]
      .linarith only[Pt,Qf,Ko,PA,Z9,Sp,f6,SX]
      .linarith only[KG,SU,MX,Pt,Qf,MQ,Vu,Z9,kG,f4,Sp,f9,SX]
      .obtain hh6|hh6:=lt_or_ge ρ 1
       .linarith only[KG,SU,MX,Pt,Qf,MQ,Vu,Z9,f4,Sp,f6,f9,SX,hh6]
       .linarith only[KG,SU,MX,Qf,MQ,PA,Vu,Z9,f4,Sp,f6,f9,hh6]
      .linarith only[KG,SU,MX,Pt,Qf,Ko,PA,Vu,Z9,f4,Sp,f6,f9,SX]
      .linarith only[KG,SU,MX,Pt,Qf,MQ,PA,Vu,Z9,f4,Sp,f9,SX]
      .linarith only[KG,SU,MX,Pt,Qf,MQ,PA,Vu,Z9,f4,Sp,f9,SX]
      .linarith only[KG,SU,MX,Pt,Qf,MQ,PA,Vu,Z9,f4,Sp,f9,SX]
private theorem LR {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:j=1):
 0<=316136*((8*a+20*ρ-8*τ))+1470912*(H)+315511*(y)-1472734*(τ)+5000*((SB 2 τ))+1562000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))-3936928:=by
 let _E:List Int:=[τ,a,y,ρ,H,a % 2,i,m,t,SB 2 τ,φ,τ/2,0,0,0,(a+y+ρ -2*τ)/2]
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.ADk
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have ASJ:=info.floor.second OA
 have f0:=Buy a ρ τ
 have f1:=CMV a y ρ τ
 have f4:=Buz a
 have f5:=Bu0 ha
 have f6:0<=2*t-a-H-y/\ 0<= -(2*t-a-H-y):=OD tt0
 have f9:0<=i:=hn
 have MX:0<=m:=mn
 have Pt:0<=τ-2*(τ/2)/\ 0<= -(τ-2*(τ/2)):=OD dv
 have Mv:0<=H:=OD mh
 have Qf:0<=(8*a+20*ρ-8*τ)-16:=OD d
 have Rc:=BYv τ
 have TZ:=Cct τ
 have MQ : 0 <= y /\ 0 <= 1-y := by clear * - hy;split_ifs at hy <;> omega
 have Ko : 0 <= -τ /\ 0 <= -y \/ 0 <= τ-1 /\ 0 <= y-1 := by clear * - hy;split_ifs at hy <;> omega
 have RF:0<=a-1/\ 0<= -(a-1):=OD sim
 have Vu:0<=φ+1:=OD ASJ
 have yQ:=BJ0 (3*a+1)
 have XJ:=BJ0 (4*a+3*y+4*ρ+1)
 have Zc:=BJ0 (t+4*τ-y)
 have Xc:0<=(t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))/\ 0<= -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=OC
 have kG:0<= -τ \/0<= -t-1 \/0<=1-a-ρ-6*τ \/0<= -(4*a+3*y+4*ρ+1)-1 \/0<= -(t+4*τ-y)-1 \/0<= -(t+4*τ-y+(a+y+ρ-2*τ))-1 \/0<=(a+y+ρ-2*τ) \/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1) \/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1) \/0<=φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y) \/0<=φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ)) \/0<=φ+(a+y+ρ-2*τ):=by
  clear * - info OA ha;by_cases eq:uiu a ρ τ y t
  .have ZI:=(info.ZI eq).second OA
   simp only[zz,AIO,AT2,ufA] at ZI
   omega
  unfold uiu ufA at eq
  omega
 have SU:=BYv τ
 have AZZ:0<=τ-2*(τ/2)/\ 0<=2*(τ/2)-τ:=OD dv
 have ALO:=Bui s.ADk
 have ANa:0<=τ:=by exact s.ht
 have AT7 : 0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) /\ 0 <= 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by have xx:=info.floor.Atv (by omega);unfold zz at xx;clear * - xx;omega
 have ADO:=B9H τ
 have AX6:=CMC τ
 by_contra! bad64
 have KG:0<= -1-(316136*((8*a+20*ρ-8*τ))+1470912*(H)+315511*(y)-1472734*(τ)+5000*((SB 2 τ))+1562000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))-3936928):=OD bad64
 obtain Tj|Tj:=lt_or_ge t 1
 .exact _c6 _E 21 Mv MQ.1 RF.1 f6.1 Tj
 .obtain Ko|Ko:=Ko
  .exact AQJ _E 17 KG SU MX Qf Ko.1 Ko.2 RF.2 Vu f4.2 f6.2 f9 Tj
  .obtain hh2|hh2:=lt_or_ge (τ/2) 1
   .exact _c2 _E 28 Pt.2 Ko.1 hh2
   .obtain kG|kG|kG|kG|kG|kG|kG|kG|kG|kG|kG|kG:=kG
    .exact VU _E 1 Ko.1 kG
    .exact AQJ _E 7 kG Tj
    .exact AQJ _E 18 Pt.1 Qf RF.1 kG hh2
    .exact AQJ _E 19 Qf Ko.1 Ko.2 RF.1 kG
    .exact AQJ _E 14 Pt.1 MQ.2 kG Tj hh2
    .exact AQJ _E 20 Pt.1 Qf RF.1 kG Tj hh2
    .exact AQJ _E 21 KG SU MX Pt.1 Mv MQ.2 RF.2 Vu kG f4.2 f9 hh2
    .obtain SX|SX:=lt_or_ge H 1
     .obtain hh5|hh5:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
      .obtain hh6|hh6:=lt_or_ge ρ 2
       .exact _c6 _E 23 Pt.1 Qf RF.2 hh2 hh6
       .exact AQJ _E 22 KG SU MX Mv Qf MQ.2 RF.1 kG f4.2 f6.2 f9 hh6
      .exact AQJ _E 23 KG SU MX Pt.1 AT7.1 Mv MQ.2 RF.2 Vu f4.2 f9 hh2 hh5
     .obtain hh5|hh5:=lt_or_ge t 2
      .exact AQJ _E 24 Ko.2 RF.1 f6.1 SX hh5
      .obtain hh6|hh6:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
       .exact AQJ _E 25 KG SU MX AT7.2 Qf MQ.2 RF.1 kG f4.2 f6.2 f9 hh5 hh6
       .exact AQJ _E 26 KG SU MX Pt.1 AT7.1 MQ.2 RF.2 Vu f4.2 f6.2 f9 hh2 hh5 hh6
    .exact AQJ _E 27 KG SU MX Mv Qf Ko.1 Ko.2 RF.1 kG f4.2 f6.2 f9
    .exact AQJ _E 28 KG SU MX Pt.1 Mv Qf MQ.2 RF.2 kG f4.2 f9 hh2
    .exact AQJ _E 29 KG SU MX Pt.1 Mv Qf MQ.2 kG f4.2 f9 hh2
    .obtain SX|SX:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
     .obtain hh5|hh5:=lt_or_ge ρ 2
      .exact _c6 _E 23 Pt.1 Qf RF.2 hh2 hh5
      .exact AQJ _E 30 KG SU MX Mv Qf MQ.2 RF.1 kG f4.2 f9 hh5
     .exact AQJ _E 23 KG SU MX Pt.1 AT7.1 Mv MQ.2 RF.2 Vu f4.2 f9 hh2 SX
private theorem Lg {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:j=1):
 0<=316136*((8*a+20*ρ-8*τ))+1470912*(H)+315511*(y)-1472734*(τ)+5000*((SB 2 τ))+1562000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+0:=by
 let _E:List Int:=[τ,a,y,ρ,H,a % 2,i,m,t,SB 2 τ,φ,τ/2,t/2,0,a/2,(a+y+ρ -2*τ)/2,0,ρ/2]
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.ADk
 have mh:=s.mid (by decide)
 have AwT:=s.uuO
 obtain ⟨⟨yl,yh⟩,yu,d,do0,OJ,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have ASJ:=info.floor.second OA
 have ze:=info.floor.Atv (by omega)
 unfold zz at ze
 have f0:=Buy a ρ τ
 have f1:=CMV a y ρ τ
 have f2:=CRn a ρ τ
 have f3:=Cc8 a
 have f4:=Buz a
 have f5:=Bu0 ha
 have f6:0<=2*t-a-H-y/\ 0<= -(2*t-a-H-y):=OD tt0
 have f7:0<=a:=ha
 have f8:0<=τ:=ht
 have f9:0<=i:=hn
 have MX:0<=m:=mn
 have Pt:0<=τ-2*(τ/2)/\ 0<= -(τ-2*(τ/2)):=OD dv
 have ZO:=Cp2 ρ
 have Mv:0<=H:=OD mh
 have Qf:0<=(8*a+20*ρ-8*τ):=OD d
 have Rc:=BYv τ
 have TZ:=Cct τ
 have MQ:0<=y/\ 0<=1-y:=OE yl yh
 have Ko:0<= -τ \/0<= -y:=OD yu
 have RF:0<=(8*a+20*ρ-8*τ)-a+3*y \/0<=(8*a+20*ρ-8*τ)-4*a+4*H:=OD OJ
 have VQ:0<= -τ \/0<=(8*a+20*ρ-8*τ)-1 \/0<= -(a%2) \/0<= -ρ-2/\ 0<=3*a-8*τ:=OE pos d
 have Z9:0<=τ-(2) \/0<=(0)-τ \/0<=(8*a+20*ρ-8*τ)-(5) \/0<=(3)-(8*a+20*ρ-8*τ) \/0<=H-1:=OE e1 mh
 have Qb : 0 <= (8*a+20*ρ-8*τ)-1 \/ 0 <= τ-1 \/ 0 <= -a := by have BZX:=s.ht;clear * - d e0 BZX;omega
 have Rm:0<=(8*a+20*ρ-8*τ)+4*H-4*a-4*y \/0<=(8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H \/0<=(8*a+20*ρ-8*τ)+5*y-3*a-32*τ:=OD AwT
 have XJ:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\ 0<= -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=OD ze
 have Zc:0<=(t)-2*(t/2)/\ 0<=1-(t)+2*(t/2):=OC
 have Xc:0<=φ+t-2*(t/2):=OD ASJ
 have WH:0<=φ+1:=OD ASJ
 have ZC:0<=((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\ 0<=1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=OC
 have f41:=BJ0 (3*a+1)
 have qG:=BJ0 (4*a+3*y+4*ρ+1)
 have XW:=BJ0 (t+4*τ-y)
 have f44:0<=(t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))/\ 0<= -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=OC
 have Oy:0<= -τ \/0<= -t-1 \/0<=1-a-ρ-6*τ \/0<= -(4*a+3*y+4*ρ+1)-1 \/0<= -(t+4*τ-y)-1 \/0<= -(t+4*τ-y+(a+y+ρ-2*τ))-1 \/0<=(a+y+ρ-2*τ) \/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1) \/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1) \/0<=φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y) \/0<=φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ)) \/0<=φ+(a+y+ρ-2*τ):=by
  clear * - info OA ha;by_cases eq:uiu a ρ τ y t
  .have ZI:=(info.ZI eq).second OA
   simp only[zz,AIO,AT2,ufA] at ZI
   omega
  unfold uiu ufA at eq
  omega
 have SU:=BYv τ
 have AZZ:0<=τ-2*(τ/2)/\ 0<=2*(τ/2)-τ:=OD dv
 have ALO:=Bui s.ADk
 have ANa:0<=τ:=by exact s.ht
 have AT7 : 0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) /\ 0 <= 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by have xx:=info.floor.Atv (by omega);unfold zz at xx;clear * - xx;omega
 have ADO:=B9H τ
 have AX6:=CMC τ
 by_contra! bad64
 have KG:0<= -1-(316136*((8*a+20*ρ-8*τ))+1470912*(H)+315511*(y)-1472734*(τ)+5000*((SB 2 τ))+1562000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+0):=OD bad64
 obtain Tj|Tj:=lt_or_ge φ 0
 .obtain mZ|mZ:=lt_or_ge (t/2) 0
  .exact ASA _E 31 Mv MQ.1 Zc.2 f6.1 f7 mZ
  .obtain Qb|Qb|Qb:=Qb
   .obtain Vw|Vw:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
    .obtain SX|SX:=lt_or_ge (2*a+5*ρ-2*τ) 2
     .obtain hh5|hh5:=lt_or_ge τ 1
      .exact AQJ _E 31 MQ.1 Qb XJ.2 f7 Vw hh5
      .obtain Ko|Ko:=Ko
       .exact _c1 _E 18 Ko hh5
       .obtain Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy:=Oy
        .exact _c1 _E 18 Oy hh5
        .exact APV _E 0 Mv MQ.1 Oy f6.1 f7
        .exact APV _E 1 KG SU MX Ko Qb Xc Oy f5 f6.2 f9 Tj mZ hh5
        .exact APV _E 2 KG SU MX MQ.1 Qb Xc Oy f5 f6.2 f9 Tj mZ hh5
        .exact APV _E 3 Ko Xc Oy Tj mZ hh5
        .exact APV _E 4 KG SU MX Ko Qb Xc Oy f5 f6.2 f9 Tj mZ hh5
        .obtain RF|RF:=RF
         .obtain Rm|Rm|Rm:=Rm
          .obtain vB|vB:=lt_or_ge (τ/2) 1
           .exact APV _E 5 Pt.2 vB hh5
           .exact APV _E 6 Pt.1 Ko RF Oy vB SX
          .exact APV _E 7 KG SU MX Mv Ko Rm WH f4.2 Oy f9 hh5
          .exact APV _E 8 KG SU MX Mv Ko Rm WH f4.2 Oy f9 hh5
         .obtain hh9|hh9:=lt_or_ge (τ/2) 1
          .exact APV _E 9 Pt.2 hh5 hh9
          .exact APV _E 10 KG SU MX Pt.1 Ko RF WH f4.2 Oy f9 SX hh9
        .exact APV _E 11 KG SU MX Ko Qb Xc Oy f5 f6.2 f9 Tj mZ hh5
        .exact APV _E 12 KG SU MX MQ.1 Qb f4.2 Oy f5 f6.2 f9 Tj hh5
        .exact APV _E 13 Ko XJ.2 Oy Tj Vw hh5
        .exact APV _E 14 Ko Oy Tj hh5
        .exact APV _E 15 XJ.2 Oy Tj Vw
     .obtain Ko|Ko:=Ko
      .exact APV _E 16 MQ.1 Ko Qb XJ.2 f7 Vw
      .obtain Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy:=Oy
       .exact APV _E 17 MQ.1 Qb XJ.2 Oy f7 Vw
       .exact APV _E 0 Mv MQ.1 Oy f6.1 f7
       .exact APV _E 18 KG SU MX Mv MQ.1 Xc WH f4.2 Oy f6.2 f9 mZ SX
       .exact APV _E 19 KG SU MX MQ.1 Xc f4.2 Oy f5 f6.2 f9 Tj mZ SX
       .exact APV _E 20 KG SU MX Mv Ko Xc WH f4.2 Oy f9 mZ SX
       .exact APV _E 21 KG SU MX Mv Ko Xc WH f4.2 Oy f6.2 f9 mZ SX
       .obtain hh7|hh7:=lt_or_ge (τ/2) 1
        .exact APV _E 22 Pt.2 MQ.1 Qb XJ.2 f7 Vw hh7
        .obtain Rm|Rm|Rm:=Rm
         .obtain hh9|hh9:=lt_or_ge t 3
          .obtain vB|vB:=lt_or_ge (a/2) 2
           .exact APV _E 23 KG SU MX Pt.1 Mv Ko f3.1 WH f4.2 Oy f9 vB hh7
           .exact APV _E 24 KG SU MX Pt.1 Mv Ko f3.2 WH Oy f6.1 f9 vB hh7 hh9
          .exact APV _E 25 KG SU MX Pt.1 Ko Rm WH f4.2 Oy f6.2 f9 hh7 hh9
         .exact APV _E 26 KG SU MX Pt.1 Mv Ko Rm WH f4.2 Oy f9 hh7
         .exact APV _E 27 KG SU MX Pt.1 Mv Ko Rm WH f4.2 Oy f9 hh7
       .exact APV _E 28 KG SU MX Mv Ko Xc f4.2 Oy f6.2 f9 Tj mZ SX
       .exact APV _E 29 KG SU MX Mv MQ.1 Xc WH f4.2 Oy f6.2 f9 mZ SX
       .exact APV _E 30 KG SU MX Ko XJ.2 Xc f4.2 Oy f6.2 f9 Tj mZ Vw SX
       .exact APV _E 31 KG SU MX Ko XJ.2 Xc f4.2 Oy f6.2 f9 Tj mZ Vw SX
       .exact APV _E 15 XJ.2 Oy Tj Vw
    .obtain SX|SX:=lt_or_ge (2*a+5*ρ-2*τ) 2
     .obtain hh5|hh5:=lt_or_ge t 2
      .exact AQ6 _E 0 KG SU MX Mv MQ.2 XJ.1 WH f4.2 f6.1 f8 f9 Vw hh5
      .obtain hh6|hh6:=lt_or_ge (t/2) 1
       .exact _c9 _E 21 Zc.2 hh5 hh6
       .obtain Rm|Rm|Rm:=Rm
        .exact AQ6 _E 1 KG SU MX Qb Rm XJ.1 Xc WH f4.2 f6.2 f7 f9 Vw hh6
        .obtain hh8|hh8:=lt_or_ge (2*a+5*ρ-2*τ) 1
         .exact _c2 _E 22 Qb hh8
         .obtain hh9|hh9:=lt_or_ge ρ (-1)
          .obtain vB|vB:=lt_or_ge a 6
           .exact AQ6 _E 2 Qb f8 vB hh9
           .obtain AGi|AGi:=lt_or_ge (a+y+ρ-2*τ) 5
            .exact AQ6 _E 3 Mv Rm f8 vB AGi SX
            .obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ)/2) 3
             .exact AQ6 _E 4 Mv Rm XJ.2 f8 vB hh12 SX
             .exact AQ6 _E 5 Mv MQ.2 Rm XJ.1 f8 hh12 SX
          .exact AQ6 _E 6 KG SU MX MQ.2 Rm Xc f4.2 f6.2 f9 Tj SX hh6 hh9
        .exact AQ6 _E 7 KG SU MX Mv MQ.2 Rm Xc f4.2 f6.2 f8 f9 Tj hh6
     .obtain hh5|hh5:=lt_or_ge ρ 0
      .obtain hh6|hh6:=lt_or_ge a 4
       .exact AQ6 _E 8 f8 SX hh5 hh6
       .obtain hh7|hh7:=lt_or_ge (a/2) 2
        .exact AOc _E 17 f3.1 f4.2 hh6 hh7
        .obtain hh8|hh8:=lt_or_ge t 3
         .exact AQ6 _E 9 KG SU MX Mv MQ.1 f3.2 WH f6.1 f9 SX hh5 hh7 hh8
         .obtain hh9|hh9:=lt_or_ge (a/2) 3
          .obtain Ko|Ko:=Ko
           .exact AQ6 _E 10 KG SU MX Mv Ko f3.1 WH f4.2 f6.2 f9 SX hh8 hh9
           .exact AQ6 _E 11 KG SU MX Ko f3.1 XJ.1 WH f4.2 f6.2 f9 Vw SX hh8 hh9
          .obtain vB|vB:=lt_or_ge t 4
           .obtain Rm|Rm|Rm:=Rm
            .exact AQ6 _E 12 KG SU MX MQ.1 f3.2 Rm WH f6.1 f9 vB hh5 hh6 hh9
            .exact AQ6 _E 13 KG SU MX Mv MQ.1 f3.2 Rm WH f6.1 f9 vB SX hh9
            .exact AQ6 _E 14 KG SU MX Mv MQ.1 f3.2 Rm WH f6.1 f9 vB SX hh9
           .obtain AGi|AGi:=lt_or_ge (a/2) 4
            .obtain Ko|Ko:=Ko
             .exact AQ6 _E 15 KG SU MX Mv Ko f3.1 WH f4.2 f6.2 f9 vB AGi SX
             .obtain Rm|Rm|Rm:=Rm
              .first | linarith only[KG,SU,MX,MQ,f3,Qb,Rm,WH,f4,f9,hh5,hh9] | (unfold SB W5 at bad64;split_ifs at bad64<;>omega)
              .exact AQ6 _E 16 KG SU MX Ko f3.1 Rm WH f4.2 f6.2 f9 vB AGi SX
              .exact AQ6 _E 17 KG SU MX Ko f3.1 Rm WH f4.2 f6.2 f9 vB AGi SX
            .obtain RF|RF:=RF
             .obtain Ko|Ko:=Ko
              .exact AQ6 _E 18 KG SU MX Mv Ko RF f3.2 WH f4.2 f9 AGi SX
              .obtain Rm|Rm|Rm:=Rm
               .first | linarith only[KG,SU,MX,MQ,f3,Qb,Rm,WH,f4,f9,AGi,hh5] | (unfold SB W5 at bad64;split_ifs at bad64<;>omega)
               .exact AQ6 _E 19 KG SU MX Mv Ko RF f3.2 Rm WH f4.2 f9 AGi
               .exact AQ6 _E 20 KG SU MX Mv Ko RF f3.2 Rm WH f4.2 f9 AGi
             .first | linarith only[KG,SU,MX,MQ,RF,f3,Qb,WH,f4,f9,AGi,hh5] | (unfold SB W5 at bad64;split_ifs at bad64<;>omega)
      .exact AQ6 _E 21 KG SU MX Mv MQ.2 XJ.1 WH f4.2 f8 f9 Vw hh5
   .obtain Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy:=Oy
    .exact VU _E 1 Qb Oy
    .exact APV _E 0 Mv MQ.1 Oy f6.1 f7
    .exact AQ6 _E 22 Qf Qb Oy f7
    .exact AQ6 _E 23 Qf MQ.1 Qb Oy f7
    .exact AQ6 _E 24 Mv MQ.2 Qb Oy f6.1 f7
    .exact AQ6 _E 25 Qf Qb Xc Oy f7 Tj mZ
    .obtain Ko|Ko:=Ko
     .exact VU _E 15 Ko Qb
     .obtain hh5|hh5:=lt_or_ge (τ/2) 1
      .exact _c2 _E 28 Pt.2 Qb hh5
      .obtain hh6|hh6:=lt_or_ge (t/2) 1
       .exact AQ6 _E 26 KG SU MX Pt.1 Mv Ko Zc.2 WH f4.2 Oy f6.1 f9 hh5 hh6
       .obtain RF|RF:=RF
        .obtain Rm|Rm|Rm:=Rm
         .exact AQ6 _E 27 KG SU MX Pt.1 Ko Rm Xc WH f4.2 Oy f6.2 f9 hh5 hh6
         .exact APV _E 26 KG SU MX Pt.1 Mv Ko Rm WH f4.2 Oy f9 hh5
         .exact APV _E 27 KG SU MX Pt.1 Mv Ko Rm WH f4.2 Oy f9 hh5
        .exact AQ6 _E 28 KG SU MX Pt.1 Ko RF Xc WH f4.2 Oy f6.2 f9 hh5 hh6
    .obtain Ko|Ko:=Ko
     .exact VU _E 15 Ko Qb
     .exact AQ6 _E 29 KG SU MX Qf Ko Qb f4.2 Oy f6.2 f7 f9 Tj
    .exact AQ6 _E 30 KG SU MX Qf MQ.1 Qb f4.2 Oy f6.2 f7 f9 Tj
    .obtain Ko|Ko:=Ko
     .exact VU _E 15 Ko Qb
     .obtain Rm|Rm|Rm:=Rm
      .exact AQ6 _E 31 KG SU MX Mv Ko Qb Rm f4.2 Oy f9 Tj
      .exact AWa _E 0 KG SU MX Mv Ko Qb Rm WH f4.2 Oy f9
      .exact AWa _E 1 KG SU MX Mv Ko Qb Rm WH f4.2 Oy f9
    .exact AWa _E 2 MQ.2 Qb Oy Tj
    .obtain Ko|Ko:=Ko
     .exact VU _E 15 Ko Qb
     .obtain Rm|Rm|Rm:=Rm
      .exact AWa _E 3 KG SU MX Mv Ko Qb Rm f4.2 Oy f9 Tj
      .exact AWa _E 4 KG SU MX Mv Ko Qb Rm WH f4.2 Oy f9
      .exact AWa _E 5 KG SU MX Mv Ko Qb Rm WH f4.2 Oy f9
   .obtain Ko|Ko:=Ko
    .exact AWa _E 6 KG SU MX Qf MQ.2 Ko Qb Xc f5 f6.2 f9 Tj mZ
    .obtain Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy:=Oy
     .exact AWa _E 7 KG SU MX Qf Ko Qb Xc Oy f5 f6.2 f9 Tj mZ
     .exact APV _E 0 Mv MQ.1 Oy f6.1 f7
     .exact AWa _E 8 KG SU MX Qf Ko Qb Xc Oy f5 f6.2 f9 Tj mZ
     .exact AWa _E 9 KG SU MX Qf MQ.1 Qb Xc Oy f5 f6.2 f9 Tj mZ
     .exact AWa _E 10 KG SU MX Qf Ko Qb Xc Oy f5 f6.2 f9 Tj mZ
     .exact AWa _E 11 KG SU MX Qf Ko Qb Xc Oy f5 f6.2 f9 Tj mZ
     .exact AWa _E 12 KG SU MX Qf Ko Qb Xc Oy f5 f6.2 f9 Tj mZ
     .exact AWa _E 13 KG SU MX Qf Ko Qb Xc Oy f5 f6.2 f9 Tj mZ
     .exact AWa _E 14 KG SU MX Qf Ko Qb Xc Oy f5 f6.2 f9 Tj mZ
     .exact AWa _E 15 KG SU MX Qf Ko Qb Xc Oy f5 f6.2 f9 Tj mZ
     .exact AWa _E 16 KG SU MX Qf Ko Qb Xc Oy f5 f6.2 f9 Tj mZ
     .exact AWa _E 17 KG SU MX Qf Ko Qb Xc Oy f5 f6.2 f9 Tj mZ
 .obtain RF|RF:=RF
  .obtain Qb|Qb|Qb:=Qb
   .obtain Vw|Vw:=lt_or_ge a 1
    .obtain SX|SX:=lt_or_ge (a+y+ρ-2*τ) 0
     .obtain hh5|hh5:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
      .obtain Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy:=Oy
       .exact AWa _E 18 KG SU MX Mv MQ.1 Qb Oy f5 f9 Tj Vw
       .exact APV _E 0 Mv MQ.1 Oy f6.1 f7
       .exact AWa _E 19 MQ.1 Qb XJ.2 Oy f7 hh5
       .exact AWa _E 20 MQ.1 Qb XJ.2 Oy f7 hh5
       .exact AWa _E 21 Mv MQ.1 Qb XJ.2 Oy f6.1 f7 hh5
       .exact AWa _E 22 Mv MQ.1 Qb XJ.2 Oy f6.1 f7 hh5
       .exact AWa _E 23 Oy SX
       .obtain Ko|Ko:=Ko
        .exact AWa _E 24 KG SU MX Mv MQ.1 Ko Qb f5 f9 Tj Vw
        .first
         | (clear * - KG SU ha ht mn hn tt0 mh yl yh yu dv d mi Tj Vw SX hh5 Ko Qb Oy ze; omega)
         | linarith only[KG,SU,f8,f9,MX,Pt,MQ,Ko,Qb,Oy,ze,Tj,Vw,SX,hh5]
         | (clear * - KG SU ha ht mn hn tt0 mh yl yh yu dv d mi Tj Vw SX hh5 Ko Qb Oy ze
            obtain hτ|hτ:=lt_or_ge (τ/2) 3<;>omega)
       .exact AWa _E 25 KG SU MX Mv MQ.1 Qb XJ.2 Oy f5 f6.2 f7 f9 hh5
       .exact AWa _E 26 KG SU MX Mv MQ.1 Qb XJ.2 Oy f5 f7 f9 hh5
       .exact AWa _E 27 KG SU MX Mv MQ.1 Qb XJ.2 Oy f5 f7 f9 hh5
       .exact AWa _E 28 KG SU MX Mv MQ.2 Qb XJ.2 Oy f5 f9 Vw hh5
      .exact AWa _E 29 XJ.1 SX hh5
     .obtain Ko|Ko:=Ko
      .exact AWa _E 24 KG SU MX Mv MQ.1 Ko Qb f5 f9 Tj Vw
      .exact AWa _E 30 KG SU MX Mv Ko Qb f5 f9 Tj Vw SX
    .obtain SX|SX:=lt_or_ge t 1
     .exact _c2 _E 3 Mv MQ.1 f6.1 Vw SX
     .obtain hh5|hh5:=lt_or_ge ρ 0
      .obtain hh6|hh6:=lt_or_ge (ρ/2) 0
       .obtain hh7|hh7:=lt_or_ge (a%2) 1
        .obtain Ko|Ko:=Ko
         .exact AWa _E 31 KG SU MX Mv MQ.1 Ko Qb f9 Tj hh7
         .obtain Rm|Rm|Rm:=Rm
          .exact Aer _E 0 KG SU MX Mv MQ.1 RF Rm f9 Tj hh5 hh7
          .exact Aer _E 1 KG SU MX Mv Ko RF Rm f9 Tj hh5 hh7
          .exact Aer _E 2 KG SU MX Mv Ko RF Rm f9 Tj hh5 hh7
        .obtain hh8|hh8:=lt_or_ge y 1
         .obtain hh9|hh9:=lt_or_ge t 2
          .exact Aer _E 3 Mv MQ.1 Qb f6.1 f8 hh5 hh9
          .obtain Rm|Rm|Rm:=Rm
           .first | linarith only[KG,SU,MX,MQ,Qb,Rm,f4,f9,Tj,Vw,hh5] | (unfold SB W5 at bad64;split_ifs at bad64<;>omega)
           .exact Aer _E 4 KG SU MX Mv RF Rm f4.2 f6.2 f9 Tj hh8 hh9
           .exact Aer _E 5 KG SU MX Mv RF Rm f4.2 f6.2 f9 Tj hh8 hh9
         .obtain hh9|hh9:=lt_or_ge (t/2) 1
          .exact Aer _E 6 Mv Qb Zc.2 f6.1 f8 hh5 hh8 hh9
          .obtain vB|vB:=lt_or_ge ((a+y+ρ-2*τ)/2) 2
           .obtain Ko|Ko:=Ko
            .exact Aer _E 7 Ko Qb XJ.2 vB hh5 hh8
            .exact _c2 _E 26 Ko hh8
           .obtain AGi|AGi:=lt_or_ge (2*a+5*ρ-2*τ) 1
            .exact Aer _E 8 MQ.2 RF XJ.1 f8 vB AGi
            .obtain Ko|Ko:=Ko
             .exact Aer _E 9 KG SU MX Mv Ko f4.2 f9 Tj AGi hh8
             .exact _c2 _E 26 Ko hh8
       .exact _c2 _E 24 ZO.1 hh5 hh6
      .obtain Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy:=Oy
       .exact Aer _E 10 KG SU MX Mv MQ.1 f4.2 Oy f9 Tj Vw hh5
       .exact AQJ _E 7 Oy SX
       .exact Aer _E 11 KG SU MX Mv f4.2 Oy f6.2 f9 Tj Vw SX hh5
       .exact Aer _E 12 MQ.1 Oy Vw hh5
       .exact Aer _E 13 KG SU MX Mv MQ.2 f4.2 Oy f6.1 f9 Tj Vw hh5
       .exact Aer _E 14 KG SU MX Mv f4.2 Oy f6.2 f9 Tj Vw SX hh5
       .obtain Ko|Ko:=Ko
        .exact Aer _E 15 KG SU MX Mv MQ.1 Ko f4.2 f9 Tj Vw hh5
        .exact Aer _E 16 KG SU MX Mv Ko f4.2 Oy f6.2 f9 Tj SX hh5
       .obtain Ko|Ko:=Ko
        .exact Aer _E 15 KG SU MX Mv MQ.1 Ko f4.2 f9 Tj Vw hh5
        .obtain hh8|hh8:=lt_or_ge (2*a+5*ρ-2*τ) 1
         .exact _c2 _E 22 Qb hh8
         .exact Aer _E 17 KG SU MX Ko f4.2 Oy f6.2 f9 Vw SX hh5 hh8
       .exact Aer _E 18 KG SU MX Mv Qb f4.2 Oy f6.2 f9 Vw SX hh5
       .obtain Ko|Ko:=Ko
        .exact Aer _E 15 KG SU MX Mv MQ.1 Ko f4.2 f9 Tj Vw hh5
        .exact Aer _E 19 KG SU MX Ko f4.2 Oy f6.2 f9 Tj Vw SX hh5
       .obtain Ko|Ko:=Ko
        .exact Aer _E 15 KG SU MX Mv MQ.1 Ko f4.2 f9 Tj Vw hh5
        .exact Aer _E 20 KG SU MX Ko f4.2 Oy f6.2 f9 Tj Vw SX hh5
       .obtain Ko|Ko:=Ko
        .exact Aer _E 15 KG SU MX Mv MQ.1 Ko f4.2 f9 Tj Vw hh5
        .obtain Rm|Rm|Rm:=Rm
         .exact Aer _E 21 KG SU MX Mv Ko Rm f4.2 Oy f6.2 f9 SX hh5
         .exact Aer _E 22 KG SU MX Mv Ko Rm f4.2 Oy f6.2 f9 SX hh5
         .exact Aer _E 23 KG SU MX Mv Ko Rm f4.2 Oy f6.2 f9 SX hh5
   .obtain Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy:=Oy
    .exact VU _E 1 Qb Oy
    .exact APV _E 0 Mv MQ.1 Oy f6.1 f7
    .exact AQ6 _E 22 Qf Qb Oy f7
    .exact AQ6 _E 23 Qf MQ.1 Qb Oy f7
    .exact AQ6 _E 24 Mv MQ.2 Qb Oy f6.1 f7
    .exact Aer _E 24 Mv Qf MQ.1 Qb Oy f6.1 f7
    .obtain Ko|Ko:=Ko
     .exact VU _E 15 Ko Qb
     .obtain Rm|Rm|Rm:=Rm
      .exact Aer _E 25 KG SU MX Mv Ko Qb Rm f4.2 Oy f9 Tj
      .exact Aer _E 26 KG SU MX Mv Ko Qb Rm f4.2 Oy f9 Tj
      .exact Aer _E 27 KG SU MX Mv Ko Qb Rm f4.2 Oy f9 Tj
    .obtain SX|SX:=lt_or_ge (τ/2) 1
     .exact _c2 _E 28 Pt.2 Qb SX
     .obtain Ko|Ko:=Ko
      .exact VU _E 15 Ko Qb
      .exact Aer _E 28 KG SU MX Pt.1 Mv Qf Ko f4.2 Oy f5 f6.2 f9 SX
    .obtain Ko|Ko:=Ko
     .exact VU _E 15 Ko Qb
     .exact Aer _E 29 KG SU MX Mv Ko RF Qb f4.2 Oy f5 f6.2 f9
    .obtain Ko|Ko:=Ko
     .exact VU _E 15 Ko Qb
     .obtain Rm|Rm|Rm:=Rm
      .exact Aer _E 30 KG SU MX Mv Ko RF Qb Rm f4.2 Oy f9
      .exact Aer _E 31 KG SU MX Mv Ko Qb Rm f4.2 Oy f9 Tj
      .exact AZY _E 0 KG SU MX Mv Ko Qb Rm f4.2 Oy f9 Tj
    .exact AZY _E 1 KG SU MX Mv Qf MQ.2 Qb f4.2 Oy f9
    .obtain Ko|Ko:=Ko
     .exact VU _E 15 Ko Qb
     .obtain Rm|Rm|Rm:=Rm
      .exact AZY _E 2 KG SU MX Mv Ko Qb Rm f4.2 Oy f5 f9
      .exact AZY _E 3 KG SU MX Mv Ko Qb Rm f4.2 f5 f9 Tj
      .exact AZY _E 4 KG SU MX Mv Ko Qb Rm f4.2 f5 f9 Tj
   .obtain Vw|Vw:=lt_or_ge (t+4*τ-y) 1
    .exact AZY _E 5 KG SU MX Mv Qf MQ.1 Qb f5 f6.1 f9 Tj Vw
    .obtain SX|SX:=lt_or_ge (a+y+ρ-2*τ) 0
     .obtain hh5|hh5:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
      .obtain Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy:=Oy
       .exact AZY _E 6 KG SU MX Mv Qf MQ.1 Qb Oy f5 f9 Tj
       .exact APV _E 0 Mv MQ.1 Oy f6.1 f7
       .exact AZY _E 7 Qf MQ.1 XJ.2 Oy f7 hh5
       .exact AZY _E 8 Qf MQ.1 XJ.2 Oy f7 hh5
       .exact AZY _E 9 Oy Vw
       .exact AZY _E 10 Mv Qf MQ.1 XJ.2 Oy f6.1 f7 hh5
       .exact AWa _E 23 Oy SX
       .obtain hh7|hh7:=lt_or_ge ρ 1
        .exact AZY _E 11 KG SU MX Mv Qf MQ.1 Qb f5 f9 Tj hh7
        .obtain Ko|Ko:=Ko
         .exact AZY _E 12 KG SU MX Mv MQ.1 Ko f4.2 f7 f9 Tj hh7
         .exact AZY _E 13 KG SU MX Mv Qf Ko Oy f5 f6.2 f7 f9 hh7
       .exact AZY _E 14 KG SU MX Mv Qf MQ.1 XJ.2 Oy f5 f6.2 f7 f9 hh5
       .exact AZY _E 15 KG SU MX Mv Qf MQ.1 XJ.2 Oy f5 f7 f9 hh5
       .exact AZY _E 16 KG SU MX Mv Qf MQ.1 XJ.2 Oy f5 f7 f9 hh5
       .exact AZY _E 17 KG SU MX Mv Qf MQ.2 Qb XJ.2 Oy f5 f9 hh5
      .exact AWa _E 29 XJ.1 SX hh5
     .obtain Ko|Ko:=Ko
      .exact AZY _E 18 KG SU MX Mv Qf MQ.1 Ko Qb f5 f9 Tj
      .exact AZY _E 19 KG SU MX Mv Ko Qb f5 f6.2 f9 Tj Vw SX
  .obtain hh2|hh2:=lt_or_ge (t+4*τ-y) 1
   .exact AZY _E 20 KG SU MX Mv Qf MQ.1 RF f5 f6.1 f9 Tj hh2
   .obtain Vw|Vw:=lt_or_ge (a+y+ρ-2*τ) 0
    .obtain SX|SX:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
     .obtain Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy:=Oy
      .exact AZY _E 21 KG SU MX Mv Qf MQ.1 XJ.2 Oy f5 f9 Tj SX
      .exact APV _E 0 Mv MQ.1 Oy f6.1 f7
      .exact AZY _E 7 Qf MQ.1 XJ.2 Oy f7 SX
      .exact AZY _E 8 Qf MQ.1 XJ.2 Oy f7 SX
      .exact AZY _E 9 Oy hh2
      .exact AZY _E 10 Mv Qf MQ.1 XJ.2 Oy f6.1 f7 SX
      .exact AWa _E 23 Oy Vw
      .obtain hh6|hh6:=lt_or_ge ρ 1
       .exact AZY _E 22 KG SU MX Qf MQ.1 RF XJ.2 f4.2 Oy f6.2 f9 SX hh6
       .obtain Ko|Ko:=Ko
        .exact AZY _E 12 KG SU MX Mv MQ.1 Ko f4.2 f7 f9 Tj hh6
        .exact AZY _E 13 KG SU MX Mv Qf Ko Oy f5 f6.2 f7 f9 hh6
      .exact AZY _E 14 KG SU MX Mv Qf MQ.1 XJ.2 Oy f5 f6.2 f7 f9 SX
      .exact AZY _E 15 KG SU MX Mv Qf MQ.1 XJ.2 Oy f5 f7 f9 SX
      .exact AZY _E 16 KG SU MX Mv Qf MQ.1 XJ.2 Oy f5 f7 f9 SX
      .exact AZY _E 23 KG SU MX Mv MQ.2 RF XJ.2 f4.2 Oy f5 f9 SX
     .exact AWa _E 29 XJ.1 Vw SX
    .obtain Ko|Ko:=Ko
     .exact AZY _E 24 KG SU MX Mv Qf MQ.1 Ko RF f5 f9 Tj
     .obtain Qb|Qb|Qb:=Qb
      .obtain hh6|hh6:=lt_or_ge a 1
       .exact AZY _E 25 KG SU MX Mv Ko f5 f6.2 f9 Tj hh2 Vw hh6
       .obtain Z9|Z9|Z9|Z9|Z9:=Z9
        .exact AZY _E 26 KG SU MX Mv Ko RF Z9 f4.2 f9 Tj Vw
        .exact AZY _E 27 KG SU MX Mv MQ.1 RF Z9 f4.2 f9 Tj hh6
        .obtain hh8|hh8:=lt_or_ge t 1
         .exact _c2 _E 3 Mv MQ.1 f6.1 hh6 hh8
         .exact AZY _E 28 KG SU MX Ko RF Z9 f4.2 f6.2 f9 Tj Vw hh8
        .obtain hh8|hh8:=lt_or_ge (t+4*τ-y) 2
         .exact AZY _E 29 KG SU MX MQ.1 RF Z9 f4.2 f6.1 f9 Tj hh6 hh8
         .obtain hh9|hh9:=lt_or_ge t 1
          .exact _c2 _E 3 Mv MQ.1 f6.1 hh6 hh9
          .obtain vB|vB:=lt_or_ge τ 1
           .exact AZY _E 30 KG SU MX Ko RF Qb f4.2 f6.2 f9 Tj vB hh9
           .exact AZY _E 31 KG SU MX Ko RF Z9 f4.2 f9 Tj vB Vw
        .exact Aa2 _E 0 KG SU MX Ko RF Z9 Qb f4.2 f9 Tj Vw
      .exact Aa2 _E 1 KG SU MX Mv Ko RF Qb f4.2 f9 Tj Vw
      .exact AZY _E 19 KG SU MX Mv Ko Qb f5 f6.2 f9 Tj hh2 Vw
theorem GZW {j:ℕ} (OA:j=1):
 Brp ⟨316136,1470912,0,315511,-1472734,5000,1562000⟩ CWT 2 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have Kw:=s.kind
 interval_cases k
 .have v:=LI s div info OA
  norm_num [CWT,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
 .have v:=LL s div info OA
  norm_num [CWT,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
 .have v:=LP s div info OA
  by_cases ap:(1:ℤ)<=a<;>norm_num [CWT,SK.pen,SK.node,lK.eval,ap] at v ⊢<;>linarith only[v]
 .have v:=LR s div info OA
  norm_num [CWT,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
 .have v:=Lg s div info OA
  norm_num [CWT,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
def Cwo:SK:=⟨6291243,3014490,3936928,979588,56791,271000,224671⟩
private theorem K2 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 0 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:True):
 0<=315536*((8*a+20*ρ-8*τ))+1475712*(H)-193351*(y)-1493322*(τ)+2782709*((SB 1 τ))+56791*(i)+224671*(m)-979588*((a%2))+6291243:=by
 let _E:List Int:=[τ,a,y,ρ,H,a % 2,i,m,0,0,0,0,0,SB 1 τ]
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,OJ⟩:=s.z rfl
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have f0:=Buy a ρ τ
 have f1:=CMV a y ρ τ
 have f4:=Buz a
 have f5:=Bu0 ha
 have f7:0<=a:=ha
 have f9:0<=i:=hn
 have MX:0<=m:=mn
 have Pt:=Cp2 τ
 have ZO:=Cp2 ρ
 have Mv:0<=H+1:=OD mh
 have Qf:0<=(8*a+20*ρ-8*τ)+12:=OD d
 have Rc:=CWs τ
 have TZ:=D1l τ
 have W8 : 0 <= y /\ 0 <= 1-y := by clear * - hy;split_ifs at hy <;> omega
 have MQ : 0 <= -τ /\ 0 <= -y \/ 0 <= τ-1 /\ 0 <= y-1 := by clear * - hy;split_ifs at hy <;> omega
 have Ko:0<= -τ \/0<=(8*a+20*ρ-8*τ)+4*H-4*a+16 \/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+13 \/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+20:=OD hp
 have Om:0<=τ-1 \/0<=(8*a+20*ρ-8*τ)-a+13:=OD OJ
 have RF:0<= -τ \/0<=(8*a+20*ρ-8*τ)-a \/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(16):=OD OJ
 have SU:=CWs τ
 have ALO:=Bui s.ADk
 have ANa:0<=τ:=by exact s.ht
 have BCD:=D1m s.ht
 by_contra! bad64
 have KG:0<= -1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)-193351*(y)-1493322*(τ)+2782709*((SB 1 τ))+56791*(i)+224671*(m)-979588*((a%2))+6291243):=OD bad64
 obtain MQ|MQ:=MQ
 .exact Aa2 _E 2 KG MX Mv Qf Rc MQ.1 MQ.2 f4.2 f9
 .obtain mZ|mZ:=lt_or_ge ρ 0
  .obtain RF|RF|RF:=RF
   .exact VU _E 1 MQ.1 RF
   .exact Aa2 _E 3 KG MX Mv Rc TZ W8.2 RF f4.2 f9 mZ
   .first | linarith only[KG,MX,Qf,Rc,W8,MQ,RF,f4,f9,mZ] | (unfold SB W5 at bad64;split_ifs at bad64<;>omega)
  .rcases BCD with u|u|u
   .exact Aa2 _E 4 KG MX Mv TZ W8.2 f4.1 f5 f9 mZ u
   .exact Aa2 _E 5 KG MX Mv Qf TZ W8.2 f5 f9 mZ u
   .exact Aa2 _E 6 KG MX Mv Qf W8.2 f4.1 f5 f9 mZ u
private theorem K3 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 1 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:True):
 0<=315536*((8*a+20*ρ-8*τ))+1475712*(H)-193351*(y)-1493322*(τ)+2782709*((SB 1 τ))+56791*(i)+224671*(m)-979588*((a%2))+3014490:=by
 let _E:List Int:=[τ,a,y,ρ,H,a % 2,i,m,t,0,0,0,0,SB 1 τ,a/2]
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.ADk
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,OJ,pos,first,tr⟩:=s.o rfl
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have f0:=Buy a ρ τ
 have f1:=CMV a y ρ τ
 have f2:=CRn a ρ τ
 have f3:=Cc8 a
 have f4:=Buz a
 have f5:=Bu0 ha
 have f6:0<=2*t-a-H-y/\ 0<= -(2*t-a-H-y):=OD tt0
 have f7:0<=a:=ha
 have f8:0<=τ:=ht
 have f9:0<=i:=hn
 have MX:0<=m:=mn
 have Pt:=Cp2 τ
 have Mv:0<=H+1:=OD mh
 have Qf:0<=(8*a+20*ρ-8*τ)+8:=OD d
 have Rc:=CWs τ
 have TZ:=D1l τ
 have OO : 0 <= 1-τ \/ 0 <= τ-3 \/ 0 <= (SB 1 τ)-τ := by clear * -; unfold SB W5;split_ifs <;> omega
 have W8 : 0 <= y /\ 0 <= 1-y := by clear * - hy;split_ifs at hy <;> omega
 have MQ : 0 <= -τ /\ 0 <= -y \/ 0 <= τ-1 /\ 0 <= y-1 := by clear * - hy;split_ifs at hy <;> omega
 have Ko:0<= -τ \/0<=(8*a+20*ρ-8*τ)+4*H-4*a+12 \/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+11 \/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+15:=OD hp
 have Om:0<=τ-1 \/0<=(8*a+20*ρ-8*τ)-a+11:=OD OJ
 have RF:0<= -τ \/0<=(8*a+20*ρ-8*τ)-a \/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(12):=OD OJ
 have Xt:0<=(8*a+20*ρ-8*τ)+7 \/0<=H-a-1/\ 0<=τ-1:=OE d pos
 have PA:0<=(8*a+20*ρ-8*τ)-(-3) \/0<=(-5)-(8*a+20*ρ-8*τ) \/0<=τ-(1) \/0<=(-1)-τ \/0<=a-(8) \/0<=(6)-a \/0<=H-5:=OD first
 have SU:=CWs τ
 have ALO:=Bui s.ADk
 have ANa:0<=τ:=by exact s.ht
 have BCD:=D1m s.ht
 by_contra! bad64
 have KG:0<= -1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)-193351*(y)-1493322*(τ)+2782709*((SB 1 τ))+56791*(i)+224671*(m)-979588*((a%2))+3014490):=OD bad64
 obtain MQ|MQ:=MQ
 .obtain Xt|Xt:=Xt
  .obtain hh2|hh2:=lt_or_ge H 0
   .obtain Vw|Vw:=lt_or_ge t 0
    .exact VU _E 4 Mv W8.1 f6.1 f7 Vw
    .obtain SX|SX:=lt_or_ge (a/2) 1
     .obtain hh5|hh5:=lt_or_ge ρ 0
      .exact VU _E 5 Xt f3.1 f4.2 f8 SX hh5
      .exact Aa2 _E 7 KG MX Mv Rc MQ.1 MQ.2 f4.2 f7 f9 hh5
     .obtain hh5|hh5:=lt_or_ge t 1
      .exact VU _E 7 Mv W8.1 f3.2 f4.1 f6.1 SX hh5
      .obtain hh6|hh6:=lt_or_ge (a/2) 2
       .obtain hh7|hh7:=lt_or_ge (2*a+5*ρ-2*τ) 0
        .obtain hh8|hh8:=lt_or_ge ρ (-1)
         .exact VU _E 8 Xt f3.1 f4.2 f8 hh6 hh8
         .exact Aa2 _E 8 KG MX Mv Rc MQ.1 MQ.2 f3.2 f4.1 f9 SX hh8
        .exact Aa2 _E 9 KG MX Mv Rc MQ.1 MQ.2 f4.2 f9 hh7
       .obtain hh7|hh7:=lt_or_ge t 2
        .exact VU _E 11 Mv W8.1 f3.2 f4.1 f6.1 hh6 hh7
        .obtain hh8|hh8:=lt_or_ge (a/2) 3
         .obtain hh9|hh9:=lt_or_ge (2*a+5*ρ-2*τ) 0
          .obtain vB|vB:=lt_or_ge ρ (-2)
           .exact VU _E 12 Xt f3.1 f4.2 f8 vB hh8
           .exact Aa2 _E 10 KG MX Rc MQ.1 MQ.2 f3.2 f6.2 f9 vB hh2 hh6 hh7
          .exact Aa2 _E 9 KG MX Mv Rc MQ.1 MQ.2 f4.2 f9 hh9
         .obtain hh9|hh9:=lt_or_ge t 3
          .exact VU _E 14 Mv W8.1 f3.2 f4.1 f6.1 hh8 hh9
          .obtain Om|Om:=Om
           .exact VU _E 15 MQ.1 Om
           .obtain AGi|AGi:=lt_or_ge (2*a+5*ρ-2*τ) 0
            .obtain PA|PA|PA|PA|PA|PA|PA:=PA
             .exact VU _E 16 PA AGi
             .exact VU _E 17 MQ.2 Om PA f6.2 hh2 hh9
             .exact VU _E 15 MQ.1 PA
             .exact VU _E 18 PA f8
             .exact VU _E 19 Om PA AGi
             .exact VU _E 20 MQ.2 PA f6.2 hh2 hh9
             .exact VU _E 21 PA hh2
            .exact Aa2 _E 9 KG MX Mv Rc MQ.1 MQ.2 f4.2 f9 AGi
   .obtain Vw|Vw:=lt_or_ge t 1
    .exact Aa2 _E 11 KG MX Rc W8.1 MQ.1 Xt f5 f6.1 f9 hh2 Vw
    .obtain SX|SX:=lt_or_ge (a/2) 1
     .exact Aa2 _E 12 KG MX Rc MQ.1 MQ.2 Xt f3.1 f4.2 f6.2 f9 Vw SX
     .obtain hh5|hh5:=lt_or_ge ρ (-1)
      .obtain Om|Om:=Om
       .exact VU _E 15 MQ.1 Om
       .obtain hh7|hh7:=lt_or_ge (a/2) 2
        .exact VU _E 24 Xt f3.1 f4.2 f8 hh5 hh7
        .exact Aa2 _E 13 KG MX Rc MQ.1 MQ.2 Om f3.2 f4.2 f9 hh2 hh7
      .exact Aa2 _E 14 KG MX Rc MQ.1 MQ.2 f3.2 f4.1 f9 hh2 SX hh5
  .exact VU _E 15 MQ.1 Xt.2
 .obtain Xt|Xt:=Xt
  .obtain hh2|hh2:=lt_or_ge t 1
   .obtain Vw|Vw:=lt_or_ge (2*a+5*ρ-2*τ) (-1)
    .exact VU _E 27 Xt Vw
    .obtain SX|SX:=lt_or_ge ρ 1
     .exact VU _E 28 Mv MQ.1 MQ.2 Xt f6.1 hh2 SX
     .exact Aa2 _E 15 KG MX Mv TZ W8.2 Xt f5 f7 f9 SX
   .obtain Vw|Vw:=lt_or_ge (2*a+5*ρ-2*τ) (-1)
    .exact VU _E 27 Xt Vw
    .obtain SX|SX:=lt_or_ge (a+y+ρ-2*τ) 0
     .obtain OO|OO|OO:=OO
      .exact Aa2 _E 16 KG MX Rc OO MQ.2 f5 f6.2 f9 hh2 Vw SX
      .exact Aa2 _E 17 KG MX Mv TZ OO W8.2 f4.2 f9 Vw
      .exact Aa2 _E 18 KG MX Mv OO W8.2 MQ.1 f4.2 f9 Vw
     .obtain hh5|hh5:=lt_or_ge ρ 0
      .obtain RF|RF|RF:=RF
       .exact VU _E 1 MQ.1 RF
       .exact Aa2 _E 19 KG MX Mv Rc TZ W8.2 RF f4.2 f9 hh5
       .first | linarith only[KG,MX,Rc,W8,MQ,RF,f4,f9,Vw,hh5] | (unfold SB W5 at bad64;split_ifs at bad64<;>omega)
      .exact Aa2 _E 20 KG MX TZ W8.2 f4.2 f5 f6.2 f9 hh2 SX hh5
  .exact Aa2 _E 21 KG MX Qf Rc TZ W8.2 Xt.1 f5 f7 f9
private theorem K4 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 2 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:True):
 0<=315536*((8*a+20*ρ-8*τ))+1475712*(H)-193351*(y)-1493322*(τ)+2782709*((SB 1 τ))+56791*(i)+224671*(m)-979588*((a%2))-271000*(if (1:ℤ)<=a then (1:ℤ) else 0)+0:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,OJ,pos,mi,tr,no4⟩:=s.d rfl
 have hp:=s.umi
 have f0:=Buy a ρ τ
 have f2:=CRn a ρ τ
 have f3:=Cc8 a
 have f4:=Buz a
 have f5:=Bu0 ha
 have f7:0<=a:=ha
 have f9:0<=i:=hn
 have MX:0<=m:=mn
 have Mv:0<=H:=OD mh
 have Qf:0<=(8*a+20*ρ-8*τ):=OD d
 have Rc:=CWs τ
 have TZ:=D1l τ
 have W8 : 0 <= y /\ 0 <= 1-y := by clear * - hy;split_ifs at hy <;> omega
 have MQ : 0 <= -τ /\ 0 <= -y \/ 0 <= τ-1 /\ 0 <= y-1 := by clear * - hy;split_ifs at hy <;> omega
 have Ko:0<= -τ \/0<=(8*a+20*ρ-8*τ)+4*H-4*a+(-4) \/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+3 \/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+5:=OD hp
 have Uw:0<=(8*a+20*ρ-8*τ)-a+0 \/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(-4):=OD OJ
 have Xt:0<= -a/\ 0<= -(if (1:ℤ)<=a then (1:ℤ) else 0) \/0<=a-1/\ 0<=(if (1:ℤ)<=a then (1:ℤ) else 0)-1/\ 0<=1-(if (1:ℤ)<=a then (1:ℤ) else 0):=by split_ifs<;>omega
 have PA:0<=1-(if (1:ℤ)<=a then (1:ℤ) else 0):=by split_ifs<;>omega
 have SU:=CWs τ
 have ALO:=Bui s.ADk
 have ANa:0<=τ:=by exact s.ht
 have BCD:=D1m s.ht
 by_contra! bad64
 have KG:0<= -1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)-193351*(y)-1493322*(τ)+2782709*((SB 1 τ))+56791*(i)+224671*(m)-979588*((a%2))-271000*(if (1:ℤ)<=a then (1:ℤ) else 0)+0):=OD bad64
 obtain Xt|Xt:=Xt
 .obtain MQ|MQ:=MQ
  .linarith only[KG,MX,Mv,Qf,Rc,MQ,Xt,f5,f9]
  .obtain Ko|Ko|Ko|Ko:=Ko
   .exact VU [τ] 1 MQ.1 Ko
   .obtain Vw|Vw:=lt_or_ge ρ 1
    .linarith only[Qf,MQ,Xt,Vw]
    .linarith only[KG,MX,Mv,Qf,TZ,W8,Xt,f5,f7,f9,Vw]
   .linarith only[KG,MX,Mv,Rc,W8,MQ,Ko,Xt,f4,f7,f9]
   .linarith only[KG,MX,Mv,Rc,W8,MQ,Ko,Xt,f4,f7,f9]
 .obtain MQ|MQ:=MQ
  .obtain Uw|Uw:=Uw
   .obtain Vw|Vw:=lt_or_ge t 1
    .linarith only[ALO,Mv,W8,Xt,Vw]
    .obtain SX|SX:=lt_or_ge ρ 0
     .obtain hh5|hh5:=lt_or_ge t 2
      .exact _c1 [τ,a,y,ρ,H,0,0,0,t] 4 ALO.1 ANa Mv Qf W8.1 SX hh5
      .obtain hh6|hh6:=lt_or_ge (a/2) 2
       .linarith only[KG,MX,ALO,Qf,Rc,MQ,PA,f3,f4,f9,hh5,hh6]
       .linarith only[KG,MX,Mv,Rc,MQ,Uw,PA,f3,f4,f9,hh6]
     .linarith only[KG,MX,Mv,Rc,MQ,Xt,PA,f4,f9,SX]
   .linarith only[KG,MX,Mv,Rc,MQ,Uw,Xt,PA,f4,f9]
  .obtain Uw|Uw:=Uw
   .obtain Ko|Ko|Ko|Ko:=Ko
    .exact VU [τ] 1 MQ.1 Ko
    .obtain SX|SX:=lt_or_ge H 2
     .obtain hh5|hh5:=lt_or_ge t 2
      .obtain hh6|hh6:=lt_or_ge (a%2) 1
       .linarith only[KG,MX,Mv,Rc,TZ,W8,Ko,Xt,PA,f9,hh6]
       .obtain hh7|hh7:=lt_or_ge ρ 1
        .exact _c1 [τ,a,y,ρ,H,0,0,0,t] 5 ALO.1 Mv MQ.1 MQ.2 Uw hh5 hh7
        .linarith only[KG,MX,Mv,Qf,TZ,W8,Xt,PA,f4,f9,hh7]
      .linarith only[KG,MX,ALO,Rc,TZ,W8,Ko,PA,f4,f9,SX,hh5]
     .first | linarith only[KG,MX,Qf,Rc,TZ,W8,PA,f4,f9,SX] | (unfold SB W5 at bad64;split_ifs at bad64<;>omega)
    .linarith only[KG,MX,Mv,Rc,W8,MQ,Ko,Xt,PA,f4,f9]
    .linarith only[KG,MX,Mv,Rc,W8,MQ,Ko,Xt,PA,f4,f9]
   .obtain Vw|Vw:=lt_or_ge H 2
    .obtain SX|SX:=lt_or_ge t 2
     .obtain hh5|hh5:=lt_or_ge (a%2) 1
      .linarith only[KG,MX,Mv,Rc,TZ,W8,Uw,Xt,PA,f9,hh5]
      .obtain hh6|hh6:=lt_or_ge ρ 1
       .linarith only[KG,MX,Rc,W8,MQ,Uw,PA,f4,f9,Vw,hh6]
       .linarith only[KG,MX,Mv,Qf,TZ,W8,Xt,PA,f4,f9,hh6]
     .linarith only[KG,MX,ALO,Rc,TZ,W8,Uw,PA,f4,f9,Vw,SX]
    .first | linarith only[KG,MX,Qf,Rc,TZ,W8,PA,f4,f9,Vw] | (unfold SB W5 at bad64;split_ifs at bad64<;>(first | omega | (obtain ht|ht:=lt_or_ge t 3<;>omega)))
private theorem K5 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 3 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:True):
 0<=315536*((8*a+20*ρ-8*τ))+1475712*(H)-193351*(y)-1493322*(τ)+2782709*((SB 1 τ))+56791*(i)+224671*(m)-979588*((a%2))-3936928:=by
 let _E:List Int:=[τ,a,y,ρ,H,a % 2,i,m,t,0,0,0,0,SB 1 τ]
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have f0:=Buy a ρ τ
 have f4:=Buz a
 have f5:=Bu0 ha
 have f9:0<=i:=hn
 have MX:0<=m:=mn
 have Mv:0<=H:=OD mh
 have Qf:0<=(8*a+20*ρ-8*τ)-16:=OD d
 have Rc:=CWs τ
 have TZ:=D1l τ
 have OO : 0 <= 1-τ \/ 0 <= τ-3 \/ 0 <= (SB 1 τ)-τ := by clear * -; unfold SB W5;split_ifs <;> omega
 have W8 : 0 <= y /\ 0 <= 1-y := by clear * - hy;split_ifs at hy <;> omega
 have MQ : 0 <= -τ /\ 0 <= -y \/ 0 <= τ-1 /\ 0 <= y-1 := by clear * - hy;split_ifs at hy <;> omega
 have Om:0<=a-1/\ 0<= -(a-1):=OD sim
 have SU:=CWs τ
 have ALO:=Bui s.ADk
 have ANa:0<=τ:=by exact s.ht
 have BC5:0<= -τ \/0<=τ-2 \/0<= -ρ \/0<=ρ-2 \/0<=H-1:=by
  obtain ⟨θ,γ,u,B⟩:=s.GYx (by decide)
  have wr:=B.CWK
  norm_num [ubQ.uhx] at wr
  have eq:=B.Bow
  have odd:=B.IZN (by decide)
  by_contra! q
  have sy:y=1:=hy.trans (if_pos (by omega))
  have hu:u<0:=by omega
  have ct:=(B.EpP (a+3+y+4*ρ-8*τ)
    (Or.inr (Or.inr ⟨rfl,by omega,by omega⟩))).1
  norm_num [ubQ.ufX] at ct
  omega
 have BCD:=D1m s.ht
 by_contra! bad64
 have KG:0<= -1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)-193351*(y)-1493322*(τ)+2782709*((SB 1 τ))+56791*(i)+224671*(m)-979588*((a%2))-3936928):=OD bad64
 obtain MQ|MQ:=MQ
 .exact Aa2 _E 22 KG MX Mv Qf Rc MQ.1 MQ.2 f4.2 f9
 .obtain BC5|BC5|BC5|BC5|BC5:=BC5
  .exact VU _E 15 BC5 MQ.1
  .obtain OO|OO|OO:=OO
   .exact _c1 _E 7 BC5 OO
   .exact Aa2 _E 23 KG MX Mv Qf TZ OO W8.2 f4.2 f9
   .exact Aa2 _E 24 KG MX BC5 Mv Qf OO W8.2 f4.2 f9
  .exact _c1 _E 10 BC5 Qf MQ.1 Om.2
  .exact Aa2 _E 25 KG MX BC5 Mv Qf TZ W8.2 Om.1 f4.2 f9
  .obtain hh2|hh2:=lt_or_ge t 2
   .exact _c1 _E 12 ALO.1 BC5 MQ.2 Om.1 hh2
   .exact Aa2 _E 26 KG MX ALO.2 Qf Rc TZ W8.2 Om.2 f4.2 f9 hh2
private theorem K6 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 4 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:True):
 0<=315536*((8*a+20*ρ-8*τ))+1475712*(H)-193351*(y)-1493322*(τ)+2782709*((SB 1 τ))+56791*(i)+224671*(m)-979588*((a%2))+0:=by
 let _E:List Int:=[τ,a,y,ρ,H,a % 2,i,m,t,0,0,0,0,SB 1 τ,a/2,0,0,ρ/2]
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.ADk
 have mh:=s.mid (by decide)
 have AwT:=s.uuO
 obtain ⟨⟨yl,yh⟩,yu,d,do0,OJ,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have f0:=Buy a ρ τ
 have f1:=CMV a y ρ τ
 have f2:=CRn a ρ τ
 have f3:=Cc8 a
 have f4:=Buz a
 have f5:=Bu0 ha
 have f6:0<=2*t-a-H-y/\ 0<= -(2*t-a-H-y):=OD tt0
 have f7:0<=a:=ha
 have f9:0<=i:=hn
 have MX:0<=m:=mn
 have Pt:=Cp2 τ
 have ZO:=Cp2 ρ
 have Mv:0<=H:=OD mh
 have Qf:0<=(8*a+20*ρ-8*τ):=OD d
 have Rc:=CWs τ
 have TZ:=D1l τ
 have OO : 0 <= 1-τ \/ 0 <= τ-3 \/ 0 <= (SB 1 τ)-τ := by clear * -; unfold SB W5;split_ifs <;> omega
 have W8:0<=y/\ 0<=1-y:=OE yl yh
 have MQ:0<= -τ \/0<= -y:=OD yu
 have Ko : 0 <= τ-1 \/ 0 <= -(a%2) \/ 0 <= (8*a+20*ρ-8*τ)-1 := by have BZX:=s.ht;clear * - do0 BZX;omega
 have Om:0<=(8*a+20*ρ-8*τ)-a+3*y \/0<=(8*a+20*ρ-8*τ)-4*a+4*H:=OD OJ
 have Uw:0<= -τ \/0<=(8*a+20*ρ-8*τ)-1 \/0<= -(a%2) \/0<= -ρ-2/\ 0<=3*a-8*τ:=OE pos d
 have f29 : 0 <= (8*a+20*ρ-8*τ)-1 \/ 0 <= τ-1 \/ 0 <= -a := by have BZX:=s.ht;clear * - d e0 BZX;omega
 have Qb:0<=(8*a+20*ρ-8*τ)+4*H-4*a-4*y \/0<=(8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H \/0<=(8*a+20*ρ-8*τ)+5*y-3*a-32*τ:=OD AwT
 have SU:=CWs τ
 have ALO:=Bui s.ADk
 have ANa:0<=τ:=by exact s.ht
 have BCD:=D1m s.ht
 by_contra! bad64
 have KG:0<= -1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)-193351*(y)-1493322*(τ)+2782709*((SB 1 τ))+56791*(i)+224671*(m)-979588*((a%2))+0):=OD bad64
 obtain Tj|Tj:=lt_or_ge y 1
 .obtain mZ|mZ:=lt_or_ge (a+y+ρ-2*τ) 0
  .obtain hh2|hh2:=lt_or_ge τ 1
   .exact Aa2 _E 27 KG MX Mv Qf Rc W8.1 f5 f9 mZ hh2
   .obtain Vw|Vw:=lt_or_ge ρ 1
    .obtain Om|Om:=Om
     .obtain OO|OO|OO:=OO
      .exact _c1 _E 15 OO W8.1 Om mZ Vw
      .exact Aa2 _E 28 KG MX Mv Qf TZ OO f4.2 f9 Tj
      .exact Aa2 _E 29 KG MX Mv Qf OO f4.2 f9 Tj hh2
     .obtain Uw|Uw|Uw|Uw:=Uw
      .exact _c1 _E 18 Uw hh2
      .obtain OO|OO|OO:=OO
       .exact _c1 _E 19 OO W8.1 Uw mZ Vw
       .exact Aa2 _E 30 KG MX Mv TZ OO Uw f4.2 f9 Tj
       .exact Aa2 _E 31 KG MX Mv OO Uw f4.2 f9 Tj hh2
      .first | linarith only[KG,MX,Qf,Rc,Om,Uw,f9,Tj,hh2,Vw] | (unfold SB W5 at bad64;split_ifs at bad64<;>omega)
      .exact _c1 _E 22 Qf W8.1 Uw.2 mZ
    .exact Adk _E 0 KG MX Mv Qf TZ f5 f7 f9 Tj Vw
  .obtain Om|Om:=Om
   .obtain Ko|Ko|Ko:=Ko
    .obtain Qb|Qb|Qb:=Qb
     .exact Adk _E 1 KG MX Mv Rc Ko Qb f4.2 f9 Tj mZ
     .exact Adk _E 2 KG MX Mv Rc Ko Qb f4.2 f9 Tj mZ
     .exact Adk _E 3 KG MX Mv Rc Ko Qb f4.2 f9 Tj mZ
    .obtain f29|f29|f29:=f29
     .obtain Qb|Qb|Qb:=Qb
      .exact Adk _E 4 KG MX Mv Rc Ko f29 Qb f9 Tj mZ
      .exact Adk _E 5 KG MX Mv Rc Ko f29 Qb f9 Tj mZ
      .exact Adk _E 6 KG MX Mv Rc Ko f29 Qb f9 Tj mZ
     .obtain Qb|Qb|Qb:=Qb
      .exact Adk _E 7 KG MX Mv Rc Ko f29 Qb f9 Tj mZ
      .exact Adk _E 8 KG MX Mv Rc Ko f29 Qb f9 Tj mZ
      .exact Adk _E 9 KG MX Mv Rc Ko f29 Qb f9 Tj mZ
     .exact Adk _E 10 KG MX Mv Qf Rc Ko f29 f9 Tj mZ
    .obtain SX|SX:=lt_or_ge a 1
     .exact Adk _E 11 KG MX Mv Rc Ko f5 f9 Tj mZ SX
     .obtain hh5|hh5:=lt_or_ge t 1
      .exact _c2 _E 3 Mv W8.1 f6.1 SX hh5
      .obtain hh6|hh6:=lt_or_ge τ 1
       .obtain Qb|Qb|Qb:=Qb
        .exact Adk _E 12 KG MX Rc Om Qb f4.2 f6.2 f9 Tj hh5 hh6
        .obtain hh8|hh8:=lt_or_ge (a/2) 1
         .exact Adk _E 13 KG MX Rc Ko f3.1 f4.2 f6.2 f9 Tj hh5 hh6 hh8
         .obtain hh9|hh9:=lt_or_ge (ρ/2) 0
          .obtain vB|vB:=lt_or_ge t 2
           .exact _c2 _E 6 ANa ZO.2 Mv W8.1 Ko f6.1 vB hh9
           .exact Adk _E 14 KG MX Mv Rc Om f4.2 f6.2 f9 Tj vB hh6
          .exact Adk _E 15 KG MX ZO.1 Mv Rc f3.2 f4.1 f9 Tj hh6 hh8 hh9
        .exact Adk _E 16 KG MX ANa Mv Rc Qb f4.2 f6.2 f9 Tj hh5
       .obtain Qb|Qb|Qb:=Qb
        .exact Adk _E 17 KG MX Mv Rc Qb f4.2 f9 Tj mZ hh6
        .exact Adk _E 18 KG MX Mv Rc Qb f4.2 f9 Tj mZ hh6
        .exact Adk _E 19 KG MX Mv Rc Qb f4.2 f9 Tj mZ hh6
   .obtain Ko|Ko|Ko:=Ko
    .exact Adk _E 20 KG MX Mv Rc Ko Om f4.2 f9 Tj mZ
    .exact Adk _E 21 KG MX Mv Qf Rc Ko Om f9 Tj mZ
    .obtain SX|SX:=lt_or_ge a 1
     .exact Adk _E 11 KG MX Mv Rc Ko f5 f9 Tj mZ SX
     .obtain hh5|hh5:=lt_or_ge t 1
      .exact _c2 _E 3 Mv W8.1 f6.1 SX hh5
      .obtain hh6|hh6:=lt_or_ge τ 1
       .exact Adk _E 22 KG MX Rc Ko Om f4.2 f6.2 f9 Tj hh5 hh6
       .exact Adk _E 23 KG MX Mv Rc Om f4.2 f9 Tj mZ hh6
 .obtain mZ|mZ:=lt_or_ge t 1
  .exact _c2 _E 17 Mv f6.1 f7 Tj mZ
  .obtain MQ|MQ:=MQ
   .obtain Ko|Ko|Ko:=Ko
    .exact VU _E 15 MQ Ko
    .obtain f29|f29|f29:=f29
     .exact Adk _E 24 KG MX Mv Rc W8.2 MQ Ko f29 f9
     .exact VU _E 15 MQ f29
     .exact Adk _E 25 KG MX Qf Rc W8.2 MQ Ko f29 f6.2 f9 mZ
    .obtain SX|SX:=lt_or_ge (a+y+ρ-2*τ) 2
     .exact Adk _E 26 KG MX Rc MQ Ko f5 f6.2 f9 Tj mZ SX
     .obtain hh5|hh5:=lt_or_ge ρ 0
      .obtain hh6|hh6:=lt_or_ge (ρ/2) 0
       .obtain hh7|hh7:=lt_or_ge a 3
        .exact _c2 _E 21 ANa Ko hh5 hh7
        .obtain hh8|hh8:=lt_or_ge (2*a+5*ρ-2*τ) 1
         .exact _c2 _E 22 Ko hh8
         .exact Adk _E 27 KG MX Mv Rc W8.2 MQ f4.2 f9 hh8
       .exact _c2 _E 24 ZO.1 hh5 hh6
      .exact Adk _E 28 KG MX Rc W8.2 MQ f4.2 f6.2 f7 f9 mZ hh5
   .exact _c2 _E 26 MQ Tj
theorem OZn {j:ℕ} (OA:True):
 Brp ⟨315536,1475712,0,-193351,-1493322,2782709,0⟩ Cwo 1 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have Kw:=s.kind
 interval_cases k
 .have v:=K2 s div info OA
  norm_num [Cwo,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
 .have v:=K3 s div info OA
  norm_num [Cwo,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
 .have v:=K4 s div info OA
  by_cases ap:(1:ℤ)<=a<;>norm_num [Cwo,SK.pen,SK.node,lK.eval,ap] at v ⊢<;>linarith only[v]
 .have v:=K5 s div info OA
  norm_num [Cwo,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
 .have v:=K6 s div info OA
  norm_num [Cwo,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
end ProximityPrize.SubmissionBinaryLower.ufn.vA
