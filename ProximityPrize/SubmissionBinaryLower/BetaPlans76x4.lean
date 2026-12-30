import ProximityPrize.SubmissionBinaryLower.BetaPlans76x3
import ProximityPrize.SubmissionBinaryLower.BetaReceiptEarlyOther76
import ProximityPrize.SubmissionBinaryLower.FarkasCore
local notation "OD" a:arg => (by clear * - a;omega)
local notation "OE" a:arg b:arg => (by clear * - a b;omega)
local notation "OC" => (by clear * - ;omega)
local notation "OH" a:arg b:arg c:arg d:arg e:arg => (by clear * - a b c d e;omega)
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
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
private abbrev ANL:FQ.E:=.v 20
private abbrev ATe:FQ.E:=.v 21
private abbrev Aqy:FQ.E:=.v 22
private abbrev AhZ:FQ.E:=.v 23
private abbrev A2W:FQ.E:=.v 24
private abbrev AZ3:FQ.E:=.v 25
private abbrev KS:FQ.R:=(_l (_k 0) Rw)
private abbrev ME:FQ.R:=(_l (_k 0) UC)
private abbrev Me:FQ.R:=(_l (_k 0) SQ)
private abbrev NH:FQ.R:=(_l (_k 0) (_s (_k 1) QX))
private abbrev Nf:FQ.R:=(_l (_k 0) (_s (_k 1) Os))
private abbrev Nw:FQ.R:=(_l (_k 0) (_g (_s (_s (_s (_m 2 Qh) OB) QN) Os)))
private abbrev Ol:FQ.R:=(_l (_k 0) (_a QN (_k 1)))
private abbrev Oi:FQ.R:=(_l (_k 0) (_s (_k (-1)) (_a (_s (_a (_a (_a (_a (_s (_a (_a (_m 316136 (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX))) (_m 1470912 QN)) (_m 314511 Os)) (_m 1480734 OX)) (_m 13000 SQ)) (_m 1562000 Xr)) (_m 56791 UC)) (_m 224671 Rw)) (_m 979588 QX)) (_k 0))))
private abbrev PG:FQ.R:=(_l (_k 0) QN)
private abbrev Qi:FQ.R:=(_l (_k 0) (_g Os))
private abbrev RY:FQ.R:=(_l (_k 0) (_s OX (_m 2 Xw)))
private abbrev Rj:FQ.R:=(_l (_k 1) Xw)
private abbrev Ss:FQ.R:=(_l (_k 0) (_a Xr (_k 1)))
private abbrev TJ:FQ.R:=(_l (_k 0) Os)
private abbrev UF:FQ.R:=(_l (_k 0) OB)
private abbrev WE:FQ.R:=(_l (_k 0) (_s (_s (_s (_m 2 Qh) OB) QN) Os))
private abbrev WM:FQ.R:=(_l (_k 0) ANL)
private abbrev Tt:FQ.R:=(_l (_k 0) (_s OX (_k 1)))
private abbrev XA:FQ.R:=(_l (_k 0) (_g OX))
private abbrev Wy:FQ.R:=(_l (_k 0) (_s OB QX))
private abbrev XV:FQ.R:=(_l (_k 0) Xr)
private abbrev XK:FQ.R:=(_l (_k 0) (_s (_k (-1)) (_a (_s (_a (_a (_a (_a (_s (_a (_a (_m 316136 (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX))) (_m 1470912 QN)) (_m 315511 Os)) (_m 1472734 OX)) (_m 5000 SQ)) (_m 1562000 Xr)) (_m 76791 UC)) (_m 244671 Rw)) (_m 913588 QX)) (_k 2984490))))
private abbrev Yy:FQ.R:=(_l (_k 0) (_s (_k (-1)) (_a (_s (_a (_a (_a (_a (_s (_a (_a (_m 316136 (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX))) (_m 1470912 QN)) (_m 314511 Os)) (_m 1480734 OX)) (_m 13000 SQ)) (_m 1562000 Xr)) (_m 56791 UC)) (_m 224671 Rw)) (_m 979588 QX)) (_k 3014490))))
private abbrev ZL:FQ.R:=(_l (_k 0) (_a (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX)) (_k 7)))
private abbrev Yo:FQ.R:=(_l (_k 0) (_g (_a (_s QX OB) (_m 2 ADV))))
private abbrev Z8:FQ.R:=(_l (_k 0) (_s (_a Xr Qh) (_m 2 lA)))
private abbrev lE:FQ.R:=(_l (_k 0) (_s (_a (_a OB Os) OK) (_m 2 OX)))
private abbrev lM:FQ.R:=(_l (_k 0) (_a Xr (_s (_a (_a OB Os) OK) (_m 2 OX))))
private abbrev vJ:FQ.R:=(_l (_k 0) (_s Os (_k 1)))
private abbrev tS:FQ.R:=(_l (_k 0) (_s (_k (-1)) (_a (_s (_a (_a (_a (_s (_s (_a (_m 217832 (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX))) (_m 2257344 QN)) (_m 255312 Os)) (_m 2257169 OX)) (_m 2906816 SQ)) (_m 76791 UC)) (_m 244671 Rw)) (_m 933588 QX)) (_k 2964490))))
private abbrev _rE:FQ.R:=(_l (_k 0) (_g (_s (_s (_a (_a OB Os) OK) (_m 2 OX)) (_m 2 AKP))))
private abbrev qW:FQ.R:=(_t Xr (_k 0))
private abbrev _rG:FQ.R:=(_l (_k 0) AMz)
private abbrev _rH:FQ.R:=(_l (_k 0) AHv)
private abbrev yX:FQ.R:=(_l (_k 0) (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX)))
private abbrev _rJ:FQ.R:=(_l (_k 0) AW1)
private abbrev _rK:FQ.R:=(_l (_k 0) (_s (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX)) (_k 1)))
private abbrev _rL:FQ.R:=(_l (_k 0) OX)
private abbrev _rM:FQ.R:=(_l AIy (_a (_k 0) (_k 8000)))
private abbrev _rN:FQ.R:=(_l (_a (_a Qh (_m 4 ANL)) (_m 2 AHv)) (_a (_m 2 AW1) (_k 286160)))
private abbrev _rO:FQ.R:=(_l (_k 0) ANp)
private abbrev _rP:FQ.R:=(_l (_k 0) (_s (_s (_a (_a OB Os) OK) (_m 2 OX)) (_m 2 AKP)))
private abbrev _rQ:FQ.R:=(_l (_k 0) lA)
private abbrev _rR:FQ.R:=(_l ANp AHv)
private abbrev _rS:FQ.R:=(_l (_a (_a (_a (_a (_m 4000000 Qh) (_m 6291243 ANL)) (_m 3002490 AHv)) (_m 113582 AMz)) (_m 449342 ANp)) (_a (_a (_a (_m 3936928 AW1) (_m 283376 AIy)) (_m 1003588 ATe)) (_k 0xf44a40967f)))
private abbrev _rT:FQ.R:=(_l (_a (_k 0) (_k 45000)) AIy)
private abbrev _rU:FQ.R:=(_l (_k 0) (_a (_s QX OB) (_m 2 ADV)))
private abbrev _rV:FQ.R:=(_l (_k 2) ADV)
private abbrev _rW:FQ.R:=(_l (_k 0) (_a (_s SQ OX) (_k 2)))
private abbrev _rX:FQ.R:=(_l (_k 0) (_s (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX)) OB))
private abbrev _rY:FQ.R:=(_l (_k 1) lA)
private abbrev _rZ:FQ.R:=(_l (_k 0) OK)
private abbrev QH:FQ.R:=(_l (_k 0) (_a (_s (_a (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX)) (_m 4 QN)) (_m 4 OB)) (_k 12)))
private abbrev _r1:FQ.R:=(_l (_k 0) (_s (_a (_a (_a Xr (_s (_a (_a OB Os) OK) (_m 2 OX))) Qh) (_k 1)) (_s (_a Qh (_m 4 OX)) Os)))
private abbrev _r2:FQ.R:=(_l (_k 1) Qh)
private abbrev _r3:FQ.R:=(_l (_k 0) (_a (_a (_s (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX)) (_m 4 OB)) (_m 4 QN)) (_k 12)))
private abbrev _r4:FQ.R:=(_l (_a (_a (_m 1000000 Qh) (_m 2284487 ANL)) (_m 1142110 AHv)) (_a (_a (_m 1125920 AW1) (_m 108072 ATe)) (_k 285001999999)))
private abbrev _r5:FQ.R:=(_t AKP (_k 0))
private abbrev _r6:FQ.R:=(_l (_k 0) (_s (_a (_a (_a (_m 2 Xr) (_m 2 (_s (_a (_a OB Os) OK) (_m 2 OX)))) (_m 2 Qh)) (_k 3)) (_a (_m 3 OB) (_k 1))))
private abbrev _r7:FQ.R:=(_l (_k 0) (_s (_k (-1)) (_a (_s (_a (_a (_a (_a (_s (_a (_a (_m 316136 (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX))) (_m 1470912 QN)) (_m 314511 Os)) (_m 1480734 OX)) (_m 13000 SQ)) (_m 1562000 Xr)) (_m 56791 UC)) (_m 224671 Rw)) (_m 979588 QX)) (_k 6291243))))
private abbrev _r8:FQ.R:=(_l (_k 2) (_s (_a (_m 2 OB) (_m 5 OK)) (_m 2 OX)))
private abbrev _r9:FQ.R:=(_l (_k 0) (_g OB))
private abbrev ATd:FQ.R:=(_t AKP (_k 1))
private abbrev AS8:FQ.R:=(_l (_k 0) (_s (_s (_s (_a (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX)) (_m 3 Os)) OB) (_m 16 OX)) (_m 3 QN)))
private abbrev ASC:FQ.R:=(_l (_k 0) (_s (_g (_a (_s (_a Qh (_m 4 OX)) Os) (_s (_a (_a OB Os) OK) (_m 2 OX)))) (_k 1)))
private abbrev AT5:FQ.R:=(_l (_k 0) (_s (_s QN OB) (_k 1)))
private abbrev AT6:FQ.R:=(_l (_k 0) (_a (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX)) (_k 8)))
private abbrev AW0:FQ.R:=(_l (_a (_a (_a (_m 3936928 AW1) (_m 283376 AIy)) (_m 1003588 ATe)) (_k 0xf43dc09680)) (_a (_a (_a (_a (_m 4000250 Qh) (_m 6291493 ANL)) (_m 3014740 AHv)) (_m 56791 AMz)) (_m 224671 ANp)))
private abbrev AX3:FQ.R:=(_l (_a (_a (_a (_m 3936928 AW1) (_m 274000 AIy)) (_m 1003588 ATe)) (_k 0xf43dc09680)) (_a (_a (_a (_a (_m 4000250 Qh) (_m 6291493 ANL)) (_m 3014740 AHv)) (_m 56791 AMz)) (_m 224671 ANp)))
private abbrev AYJ:FQ.R:=(_l (_a (_a (_a (_m 3936928 AW1) (_m 283376 AIy)) (_m 1003588 ATe)) (_k 0xf41e809680)) (_a (_a (_a (_a (_m 4000125 Qh) (_m 6226368 ANL)) (_m 3014615 AHv)) (_m 56791 AMz)) (_m 224671 ANp)))
private abbrev AVN:FQ.R:=(_t OK (_k 0))
private abbrev AYK:FQ.R:=(_t OK (_k 1))
private abbrev AZI:FQ.R:=(_l (_k 0) (_s (_s (_s (_k 1) OB) OK) (_m 6 OX)))
private abbrev AWM:FQ.R:=(_l (_k 0) (_s (_a (_a (_a Xr (_s (_a (_a OB Os) OK) (_m 2 OX))) Qh) (_k 1)) (_a (_s (_a Qh (_m 4 OX)) Os) (_s (_a (_a OB Os) OK) (_m 2 OX)))))
private abbrev Adn:FQ.R:=(_l (_k 1) OK)
private abbrev AcO:FQ.R:=(_l (_k 0) (_s (_g (_a (_a (_a (_m 4 OB) (_m 3 Os)) (_m 4 OK)) (_k 1))) (_k 1)))
private abbrev AX4:FQ.R:=(_l (_k 0) (_s (_g (_s (_a Qh (_m 4 OX)) Os)) (_k 1)))
private abbrev Aae:FQ.R:=(_l (_k 2) Qh)
private abbrev Af0:FQ.R:=(_l (_k 0) (_s (_a (_a (_a (_m 2 Xr) (_m 2 (_s (_a (_a OB Os) OK) (_m 2 OX)))) (_m 2 Qh)) (_k 3)) (_a (_a (_a (_m 4 OB) (_m 3 Os)) (_m 4 OK)) (_k 1))))
private abbrev AeB:FQ.R:=(_l (_k 1) OB)
private abbrev AYo:FQ.R:=(_l (_a (_a (_m 16 AW1) AIy) (_k 2097176)) (_a (_a (_m 8 Qh) (_m 12 ANL)) (_m 7 AHv)))
private abbrev Af2:FQ.R:=(_l (_k 1) OX)
private abbrev AX5:FQ.R:=(_l (_k 0) (_s (_s (_a (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX)) (_m 5 Os)) (_m 3 OB)) (_m 32 OX)))
private abbrev Amu:FQ.R:=(_l (_k 0) (_a (_s (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX)) (_m 4 OB)) (_m 4 QN)))
private abbrev Ar1:FQ.R:=(_l (_k 0) (_s Qh (_m 2 lA)))
private abbrev Ap0:FQ.R:=(_l (_k 1) AKP)
private abbrev Asu:FQ.R:=(_l (_k 0) Qh)
private abbrev AtS:FQ.R:=(_t Qh (_k 2))
private abbrev AmQ:FQ.R:=(_l (_k 0) (_a (_s (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX)) OB) (_k 11)))
private abbrev AVa:FQ.R:=(_t Qh (_k 3))
private abbrev Apz:FQ.R:=(_l (_a (_a (_a (_m 3936928 AW1) (_m 271000 AIy)) (_m 979588 ATe)) (_k 0xf537c09680)) (_a (_a (_a (_a (_m 4000250 Qh) (_m 6291493 ANL)) (_m 3014740 AHv)) (_m 56791 AMz)) (_m 224671 ANp)))
private abbrev Ast:FQ.R:=(_l (_a (_a (_a (_m 3936928 AW1) (_m 344000 AIy)) (_m 913588 ATe)) (_k 0xf43dc09680)) (_a (_a (_a (_a (_m 4000250 Qh) (_m 6291493 ANL)) (_m 2984740 AHv)) (_m 76791 AMz)) (_m 244671 ANp)))
private abbrev Afa:FQ.R:=(_l (_a (_a (_a (_m 3936928 AW1) (_m 348376 AIy)) (_m 933588 ATe)) (_k 0xf41e809680)) (_a (_a (_a (_a (_m 4000125 Qh) (_m 6226368 ANL)) (_m 2964615 AHv)) (_m 76791 AMz)) (_m 244671 ANp)))
private abbrev Aqx:FQ.R:=(_l ANp AMz)
private abbrev Aqf:FQ.R:=(_l (_k 0) (_a (_s (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX)) OB) (_m 3 Os)))
private abbrev AYI:FQ.R:=(_l (_k 0) (_s (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX)) (_k 16)))
private abbrev Ajq:FQ.R:=(_l (_k 0) (_s (_s (_a (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX)) (_m 4 QN)) (_m 4 OB)) (_m 4 Os)))
private abbrev Abm:FQ.R:=(_t ADV (_k 2))
private abbrev AlV:FQ.R:=(_l (_k 3) Qh)
private abbrev Abn:FQ.R:=(_l (_k 0) (_s (_k (-1)) (_s (_s (_a (_a (_a (_a (_s (_a (_a (_m 316136 (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX))) (_m 1470912 QN)) (_m 314511 Os)) (_m 1480734 OX)) (_m 13000 SQ)) (_m 1562000 Xr)) (_m 56791 UC)) (_m 224671 Rw)) (_m 979588 QX)) (_k 3936928))))
private abbrev AUj:FQ.R:=(_l (_k 2) AKP)
private abbrev AWL:FQ.R:=(_l (_k 4) Qh)
private abbrev AMM:FQ.R:=(_l (_k 0) (_g (_s OX (_m 2 Xw))))
private abbrev AwN:FQ.R:=(_l (_k 1) ADV)
private abbrev Axk:FQ.R:=(_l (_k 0) (_a (_s (_s (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX)) (_m 3 OB)) (_m 32 OX)) (_k 15)))
private abbrev Ay4:FQ.R:=(_l (_k 0) (_a (_s (_k 1) Qh) (_m 2 lA)))
private abbrev AmR:FQ.R:=(_l (_k 0) (_a (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX)) (_k 12)))
private abbrev AXd:FQ.R:=(_l (_k 0) (_s OB (_k 1)))
private abbrev A08:FQ.R:=(_l (_k 0) (_g (_s Qh (_m 2 lA))))
private abbrev AZH:FQ.R:=(_t lA (_k 1))
private abbrev AuH:FQ.R:=(_l (_k 2) lA)
private abbrev AtR:FQ.R:=(_l (_k 0) QX)
private abbrev Ay5:FQ.R:=(_l (_k 0) (_a (_s (_s (_s (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX)) OB) (_m 16 OX)) (_m 3 QN)) (_k 11)))
private abbrev Aw9:FQ.R:=(_l (_a (_m 2 AW1) (_k 266160)) (_a (_a Qh (_m 4 ANL)) (_m 2 AHv)))
private abbrev BGL:FQ.R:=(_t Qh (_k 1))
private abbrev BKB:FQ.R:=(_l (_k 4) ADV)
private abbrev BLO:FQ.R:=(_t OB (_k 1))
private abbrev BMX:FQ.R:=(_t (_s (_a (_m 2 OB) (_m 5 OK)) (_m 2 OX)) (_k 2))
private abbrev BPV:FQ.R:=(_t ADV (_k 4))
private abbrev BPW:FQ.R:=(_t Qh (_k 4))
private abbrev BPX:FQ.R:=(_l (_k 2) Xw)
private abbrev BPY:FQ.R:=(_l (_k 0) (_s OX (_k 5)))
private abbrev BSX:FQ.R:=(_l (_k 3) Xw)
private abbrev BT2:FQ.R:=(_t QN (_k 0))
private abbrev BCz:FQ.R:=(_t (_s (_a (_m 2 OB) (_m 5 OK)) (_m 2 OX)) (_k 1))
private abbrev BMY:FQ.R:=(_l (_k 1) (_s (_a (_m 2 OB) (_m 5 OK)) (_m 2 OX)))
private abbrev BD6:FQ.R:=(_l (_k 0) ATe)
private abbrev BLP:FQ.R:=(_l (_m 2 AIy) (_a Qh ATe))
private abbrev BHM:FQ.R:=(_l (_k 0) (_g (_s OB (_k 1))))
private abbrev Aaf:FQ.R:=(_l (_k 0) (_a (_s (_k 1) (_a (_s (_a (_a OB Os) OK) (_m 2 OX)) Qh)) (_m 2 Aqy)))
private abbrev BAE:FQ.R:=(_t lA (_k 2))
private abbrev BSY:FQ.R:=(_t Xw (_k 1))
private abbrev BZI:FQ.R:=(_l (_k 0) (_s (_g Qh) (_k 1)))
private abbrev BNp:FQ.R:=(_l (_k 0) (_s (_a (_s (_a (_a OB Os) OK) (_m 2 OX)) Qh) (_m 2 Aqy)))
private abbrev BXf:FQ.R:=(_l (_k 0) (_s Aqy (_m 2 AhZ)))
private abbrev Bdg:FQ.R:=(_l (_k 0) (_s (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX)) (_k (-3))))
private abbrev BgA:FQ.R:=(_l (_k 2) OB)
private abbrev BMZ:FQ.R:=(_t (_s (_a (_m 2 OB) (_m 5 OK)) (_m 2 OX)) (_k 0))
private abbrev Bh7:FQ.R:=(_t ADV (_k 1))
private abbrev BkY:FQ.R:=(_t OX (_k 3))
private abbrev BgB:FQ.R:=(_l (_k 0) AKP)
private abbrev BnE:FQ.R:=(_l (_k 0) (_s SQ OX))
private abbrev Bpe:FQ.R:=(_t AhZ (_k 0))
private abbrev AsS:FQ.R:=(_l (_k 0) (_s (_m 2 AhZ) Aqy))
private abbrev BgC:FQ.R:=(_l (_k 0) (_s OX (_k 9)))
private abbrev Byt:FQ.R:=(_t OK (_k (-1)))
private abbrev B2J:FQ.R:=(_l (_k 5) ADV)
private abbrev B53:FQ.R:=(_l (_k (-4)) OK)
private abbrev BnF:FQ.R:=(_l (_k 0) (_s QN (_k 5)))
private abbrev BGN:FQ.R:=(_l (_k (-1)) OK)
private abbrev B2F:FQ.R:=(_l (_k 4) OB)
private abbrev Bvd:FQ.R:=(_t (_a (_a (_a (_k 11001363863) (_m (-2622) (_a (_a ANL AHv) AIy))) (_m (-748) AW1)) (_m 260 AMz)) (_a (_k 9724484550) (_m 3172 ATe)))
private abbrev BkX:FQ.R:=(_l (_a (_a (_a (_m 3936928 AW1) (_m 279000 AIy)) (_m 1003588 ATe)) (_k 0xf43dc09680)) (_a (_a (_a (_a (_m 4000250 Qh) (_m 6291493 ANL)) (_m 3014740 AHv)) (_m 56791 AMz)) (_m 224671 ANp)))
private abbrev Bve:FQ.R:=(_t (_s (_a (_a (_a (_k 11001363863) (_m (-2622) (_a (_a ANL AHv) AIy))) (_m (-748) AW1)) (_m 260 AMz)) (_a Qh (_k 5242874))) (_a (_k 9719241675) (_m 3171 ATe)))
private abbrev Bpb:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_k (-0x10109224e79469415d2)) (_m 0x409b01b839e574 Qh)) (_m 0x605c8da607269c ANL)) (_m 0x2d4ce1972538b8 AHv)) (_m (-0x39072429d54dc2) AW1)) (_m (-0x5ba2eae9b6c76) AIy)) (_m 453370820096090 AMz)) (_m 0x5bc24d549cd50 ANp)) (_m (-4729563786424984) ATe)) (_k 0))
private abbrev BGM:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_k (-0x1011ff6c15078097654)) (_m 0x409b018d915485 Qh)) (_m 0x605d0585f88ab6 ANL)) (_m 0x2d4d5998cdb67c AHv)) (_m (-0x3906173dfb0d7a) AW1)) (_m (-0x5b9b68b41842c) AIy)) (_m 453168984477820 AMz)) (_m 0x5bc24d549cd50 ANp)) (_m (-4729760504685216) ATe)) (_k 0))
private abbrev B2G:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_k (-0x10128fd2a7262ce62aa)) (_m 0x409ad3c03ee47d Qh)) (_m 0x605d7728733f66 ANL)) (_m 0x2d4dcb3b486b2c AHv)) (_m (-0x3905f6d3184a9a) AW1)) (_m (-0x5b944e8c6cf7c) AIy)) (_m 453120588258780 AMz)) (_m 0x5bc24d549cd50 ANp)) (_m (-4729366882025448) ATe)) (_k 0))
private abbrev Bvf:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_k (-0x2021244985c4f3c700a)) (_m 0x8136036f4ca465 Qh)) (_m 0xc0b91b4a56132e ANL)) (_m 0x5a99c32d7b7d48 AHv)) (_m (-0x720e4852a61330) AW1)) (_m (-0xb745d5d1cae86) AIy)) (_m 906741639709880 AMz)) (_m 0xb7849aa796770 ANp)) (_m (-9459127567819176) ATe)) (_k 0))
private abbrev BnD:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_k (-0x2023fed7e0ab227310e)) (_m 0x81360319fb8287 Qh)) (_m 0xc0ba0b0a38db62 ANL)) (_m 0x5a9ab330cc78d0 AHv)) (_m (-0x720c2e7af192a0) AW1)) (_m (-0xb736d1668ddf2) AIy)) (_m 906337968473340 AMz)) (_m 0xb7849aa796770 ANp)) (_m (-9459521004339640) ATe)) (_k 0))
private abbrev CDt:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_k (-0x20251fa504e87b109ba)) (_m 0x8135a77f56a277 Qh)) (_m 0xc0baee4f2e44c2 ANL)) (_m 0x5a9b9675c1e230 AHv)) (_m (-0x720beda52c0ce0) AW1)) (_m (-0xb7289d1737492) AIy)) (_m 906241176035260 AMz)) (_m 0xb7849aa796770 ANp)) (_m (-9458733759020104) ATe)) (_k 0))
private abbrev Bpc:FQ.R:=(_t (_a (_a (_a (_k 10588658839) (_m (-2290) (_a (_a ANL AHv) AIy))) (_m (-1122) AW1)) (_m 166 AMz)) (_a (_k 9833536350) (_m 3104 ATe)))
private abbrev BPZ:FQ.R:=(_t (_s (_a (_a (_a (_k 10588658839) (_m (-2290) (_a (_a ANL AHv) AIy))) (_m (-1122) AW1)) (_m 166 AMz)) (_a Qh (_k 5242874))) (_a (_k 9828293475) (_m 3103 ATe)))
private abbrev Bpd:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_k (-0x100fab8e8aae666d782)) (_m 0x4035f6cdf8b0b2 Qh)) (_m 0x653238f4e95b00 ANL)) (_m 0x306ab57c741f1c AHv)) (_m (-0x3796becb486a1e) AW1)) (_m (-0x45440f464c9ee) AIy)) (_m 311830737802170 AMz)) (_m 982611025934516 ANp)) (_m (-0xfe4d994122ba0) ATe)) (_k 0))
private abbrev BT3:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_k (-0x1010dfb18ceec440f96)) (_m 0x4035f6a30ce66d Qh)) (_m 0x65329c15092e2c ANL)) (_m 0x306b18bfdb90ba AHv)) (_m (-0x3795f738b4fb3e) AW1)) (_m (-0x453dd8dbb711a) AIy)) (_m 311709797946568 AMz)) (_m 982611025934516 ANp)) (_m (-0xfe5047f3df180) ATe)) (_k 0))
private abbrev BbY:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_k (-0x1011537017596e6d306)) (_m 0x4035cbb7e1208d Qh)) (_m 0x6532fb1e66222c ANL)) (_m 0x306b77c93884ba AHv)) (_m (-0x3795c8a861a73e) AW1)) (_m (-0x4537e845e7d1a) AIy)) (_m 311680209426632 AMz)) (_m 982611025934516 ANp)) (_m (-0xfe4ae9e469bc0) ATe)) (_k 0))
private abbrev B2H:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_k (-0x201f571ccb15376e1fa)) (_m 0x806bed9ac869c3 Qh)) (_m 0xca6471e7feb122 ANL)) (_m 0x60d56af8085264 AHv)) (_m (-0x6f2d7d958fbcae) AW1)) (_m (-0x8a881e8b58e32) AIy)) (_m 623661475268522 AMz)) (_m 0x6fb5bea3e4c44 ANp)) (_m (-8947495583012160) ATe)) (_k 0))
private abbrev Bvg:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_k (-0x2021bf62cf95f315222)) (_m 0x806bed44f0d539 Qh)) (_m 0xca6538283e577a ANL)) (_m 0x60d6317ed735a0 AHv)) (_m (-0x6f2bee7068deee) AW1)) (_m (-0x8a7bb1b62dc8a) AIy)) (_m 623419595557318 AMz)) (_m 0x6fb5bea3e4c44 ANp)) (_m (-8947864251293952) ATe)) (_k 0))
private abbrev Byq:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_k (-0x2022a6dfe46b476d902)) (_m 0x806b976e994979 Qh)) (_m 0xca65f63af83f7a ANL)) (_m 0x60d6ef91911da0 AHv)) (_m (-0x6f2b914fc236ee) AW1)) (_m (-0x8a6fd08a8f48a) AIy)) (_m 623360418517446 AMz)) (_m 0x6fb5bea3e4c44 ANp)) (_m (-8947126558242176) ATe)) (_k 0))
private abbrev Byr:FQ.R:=(_l (_k 0) (_a (_a (_s (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX)) (_m 4 OB)) (_m 4 QN)) (_k 16)))
private abbrev Bh6:FQ.R:=(_t QX (_k 1))
private abbrev BD5:FQ.R:=(_l (_k 1) Os)
private abbrev B2I:FQ.R:=(_l (_k 0) (_a (_s (_k 1) Aqy) (_m 2 AhZ)))
private abbrev BZH:FQ.R:=(_l (_k 0) (_s (_k 3) OX))
private abbrev B98:FQ.R:=(_l (_k 0) (_s (_a (_m 2 OB) (_m 5 OK)) (_m 2 OX)))
private abbrev B52:FQ.R:=(_l (_k 0) (_s OB (_k 8)))
private abbrev Bys:FQ.R:=(_l (_k 0) (_s (_k 6) OB))
private abbrev C8X:FQ.R:=(_l (_k 0) (_s OK (_m 2 A2W)))
private abbrev C8Y:FQ.R:=(_l (_k 0) (_a (_s (_a (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX)) (_m 4 QN)) (_m 4 OB)) (_k 16)))
private abbrev DHA:FQ.R:=(_l (_k 0) (_a (_s (_s (_s (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX)) OB) (_m 16 OX)) (_m 3 QN)) (_k 13)))
private abbrev DHB:FQ.R:=(_l (_k 0) (_a (_s (_s (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX)) (_m 3 OB)) (_m 32 OX)) (_k 20)))
private abbrev DHC:FQ.R:=(_l (_k 1) (_s (_a Qh (_m 4 OX)) Os))
private abbrev DRp:FQ.R:=(_l (_k 0) (_s (_s (_m 2 Aqy) (_s (_a (_a OB Os) OK) (_m 2 OX))) Qh))
private abbrev DRq:FQ.R:=(_l (_k 0) (_a (_s (_k 1) OK) (_m 2 A2W)))
private abbrev DRr:FQ.R:=(_l (_k 0) (_s (_k (-5)) (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX))))
private abbrev DRs:FQ.R:=(_t (_s (_a (_a OB Os) OK) (_m 2 OX)) (_k 0))
private abbrev DdH:FQ.R:=(_t (_s (_a Qh (_m 4 OX)) Os) (_k 1))
private abbrev BMa:FQ.R:=(_l (_k 0) (_s (_k 3) (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX))))
private def PV:Int:=1562000
private def Qx:Int:=13000
private def VN:Int:=224671
private def X8:Int:=56791
private def ZD:Int:=1470912
private def ZX:Int:=979588
private def jH:Int:=244671
private def jZ:Int:=76791
private def vV:Int:=6322720
private def _wj:Int:=5000
private def _wk:Int:=316136
private def _wl:Int:=913588
private def _wm:Int:=3793632
private def _wn:Int:=2906816
private def _wo:Int:=933588
private def _wp:Int:=1480734
private def _wq:Int:=781000
private def _wr:Int:=314511
private def _ws:Int:=208000
private def _wt:Int:=3594736
private def _wu:Int:=908656
private def _wv:Int:=2941824
private def _ww:Int:=238036
private def _wx:Int:=15673408
private def _wy:Int:=1264544
private def _wz:Int:=24992000
private def _wA:Int:=52000
private def _wB:Int:=898684
private def _wC:Int:=227164
private def _wD:Int:=5883648
private def _wE:Int:=3124000
private def _wF:Int:=4317809
private def _wG:Int:=217832
private def _wH:Int:=8635618
private def _wI:Int:=3918352
private def _wJ:Int:=2257344
private def _wK:Int:=1959176
private def _wL:Int:=7354560
private def _wM:Int:=1018466
private def _wN:Int:=23534592
private def _wO:Int:=1123355
private def _wP:Int:=4897940
private def _wQ:Int:=283955
private def _wR:Int:=740367
private def _wS:Int:=2529088
private def _wT:Int:=522504
private def _wU:Int:=6248000
private def _wV:Int:=1048354
private def _wW:Int:=4356640
private def _wX:Int:=1379824
private def _wY:Int:=237102
private def _wZ:Int:=1580680
private def _w0:Int:=689912
private def _w1:Int:=1247489
private def _w2:Int:=2920723
private def _w3:Int:=12734644
private def _w4:Int:=17271236
private def _w5:Int:=14807340
private def _w6:Int:=2004911
private def _w7:Int:=10184660
private def _w8:Int:=13983280
private def _w9:Int:=1026466
private def BKC:Int:=0x585f62717607c
private def BLQ:Int:=0x16312dd8cfe8b670
private def BLR:Int:=0xb0bec4e2ec0f8
private def BkZ:Int:=0x1c566dbe34ce9250
private def Bpg:Int:=0x3f6fbd2843e30
private abbrev _L0:List FQ.C:=[⟨[Ol,TJ,WE,UF,(_t Qh (_k 0))],[1,1,1,1,2]⟩,⟨[ZL,_rL,AVN,(_t OB (_k 2))],[1,8,20,8]⟩,⟨[Ol,TJ,WE,BgA,BGL],[1,1,1,1,2]⟩,⟨[A08,_r2,AZH],[1,1,2]⟩,⟨[XA,Tt],[1,1]⟩,⟨[tS,KS,Me,TJ,XA,ZL,Ar1,Aaf,NH,Nw,ME,_rY,(_t Aqy (_k 2))],[1,jH,_wn,1249584,8276753,405944,8276928,3762240,_wo,_wJ,jZ,16553856,7524480]⟩,⟨[B2I,(_l (_k 2) Aqy),(_t AhZ (_k 1))],[1,1,2]⟩,⟨[tS,KS,Me,XA,Qi,ZL,_rU,Ar1,NH,Nw,ME,Abm,_rY],[1,jH,_wn,2257169,2512656,_wG,_wJ,4514688,3190932,_wJ,jZ,4514688,9029376]⟩,⟨[tS,KS,Me,XA,Qi,ZL,Yo,Ar1,Nw,ME,_rV,(_t OB (_k 5)),_rY],[1,jH,_wn,2257169,2512656,_wG,_wo,4514688,_wJ,jZ,1867176,3190932,9029376]⟩,⟨[TJ,XA,ZL,_rE,(_l (_k 5) OB),(_t AKP (_k 2))],[20,32,1,20,12,40]⟩,⟨[Ol,_rP,A08,WE,_rL,AUj,(_t OK (_k (-2))),BAE],[1,1,2,1,2,2,1,4]⟩,⟨[tS,KS,Me,Qi,_rU,_rP,Ar1,NH,Nw,_rL,ME,AUj,BPV,AuH],[1,jH,_wn,6869296,4871328,_wW,4514688,5804916,_wJ,4713455,jZ,8713280,9742656,9029376]⟩,⟨[Ol,TJ,Yo,AtR,WE,BKB,BPW],[1,1,1,1,1,2,2]⟩,⟨[tS,KS,Me,TJ,XA,ZL,Yo,Aaf,B2I,Nw,ME,BKB,AWL,(_t AhZ (_k 2))],[1,jH,_wn,2805564,10766321,483743,_wo,5318220,10636440,_wJ,jZ,1867176,9832908,21272880]⟩,⟨[tS,KS,Me,XA,Qi,AmQ,Yo,Nw,ME,BKB,AWL,BMZ],[1,jH,_wn,2257169,2512656,3190932,_wo,_wJ,jZ,1867176,4514688,11892400]⟩,⟨[Ol,TJ,ZL,A08,WE,_rL,(_t lA (_k 3)),(_t OK (_k (-3)))],[8,8,1,16,8,8,32,20]⟩,⟨[tS,KS,Ol,Me,XA,Qi,Yo,AtR,ME,BKB,(_l (_k (-3)) OK)],[1,jH,_wJ,_wn,3999825,255312,1742656,809068,jZ,3485312,_wW]⟩,⟨[tS,KS,Ol,Me,XA,Qi,AmQ,Ar1,NH,Nw,ME,(_l (_k 3) lA)],[1,jH,2039512,_wn,2257169,473144,_wG,435664,_wo,_wG,jZ,871328]⟩,⟨[tS,KS,Ol,Me,XA,Qi,_rP,NH,ME,AUj,(_l (_k (-2)) OK)],[1,jH,_wJ,_wn,514513,1997968,1742656,_wo,jZ,3485312,2613984]⟩,⟨[tS,KS,Ol,Me,XA,Qi,Wy,UF,ME,_rZ],[1,jH,_wJ,_wn,3999825,255312,_wo,809068,jZ,_wW]⟩,⟨[AMM,Tt,BSY],[1,1,2]⟩,⟨[Tt,XA],[1,1]⟩,⟨[RY,Ol,vJ,ZL,A08,WE,Rj,AYK,AZH],[8,8,8,1,16,8,16,20,32]⟩,⟨[ZL,(_t (_s (_a (_m 2 OB) (_m 5 OK)) (_m 2 OX)) (_k (-1)))],[1,4]⟩,⟨[RY,ZL,Rj,AYK,(_t OB (_k 2))],[8,1,16,20,8]⟩,⟨[_rU,NH,BgA,Bh7],[1,1,1,2]⟩,⟨[vJ,ZL,_rE,_r5,BkY,BgA],[20,1,20,40,32,12]⟩,⟨[AMM,(_l (_k 3) OX),(_t Xw (_k 2))],[1,1,2]⟩,⟨[tS,KS,RY,_rW,vJ,QH,_rE,NH,ME,_r5,BPX,AYK],[1,jH,2392303,_wn,259376,564336,514688,_wo,jZ,1029376,4784606,6415392]⟩,⟨[tS,KS,RY,Me,Nf,QH,_rP,NH,ME,BMZ,BgB,Rj],[1,jH,3762415,_wn,4017552,564336,3762240,_wo,jZ,2138464,7524480,7524830]⟩,⟨[RY,(_l (_k 0) (_s (_k 1) OX)),Rj],[1,1,2]⟩,⟨[AMM,(_l (_k 0) (_s OX (_k 3))),(_t Xw (_k 2))],[1,1,2]⟩]
private theorem _H0:FQ.AXm 0 _L0=true:=by decide+kernel
private theorem VU (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx _L0 i).rs:=FQ.AYZ e 0 _L0 _H0 i
private abbrev _L1:List FQ.C:=[⟨[RY,BZH,BPX],[1,1,2]⟩,⟨[tS,KS,Ol,_rW,BPY,Nf,QH,NH,ME,AYK],[1,jH,514688,_wn,2392303,255312,435664,_wo,jZ,_wW]⟩,⟨[tS,KS,RY,Ol,BnE,Nf,ZL,NH,ME,BPX],[1,jH,649647,_wJ,_wn,255312,_wG,_wo,jZ,1299294]⟩,⟨[Ar1,(_l (_k 0) (_s (_k 1) Qh)),_rY],[1,1,2]⟩,⟨[A08,(_l (_k 0) (_s Qh (_k 3))),BAE],[1,1,2]⟩,⟨[tS,KS,Ol,Me,_rW,Nf,QH,Ar1,NH,Nw,ME,AuH],[1,jH,514688,649647,2257169,1126640,_wG,1742656,_wo,871328,jZ,3485312]⟩,⟨[tS,KS,Me,_rW,vJ,Yo,Ar1,Nw,ME,(_l (_k 0) (_s (_s (_k 3) OB) Os)),B98,_rY,AwN],[1,jH,649647,2257169,678276,_wo,4514688,_wJ,jZ,3190932,871328,9029376,1867176]⟩,⟨[Nf,_rU,NH,(_l (_k 0) (_s (_a OB Os) (_k 5))),Abm],[1,1,1,1,2]⟩,⟨[vJ,QH,Yo,_rE,AtR,WE,_rV,ATd,(_t (_s (_a Qh (_m 4 OX)) Os) (_k 11))],[16,1,20,20,20,4,40,40,8]⟩,⟨[vJ,QH,Yo,_rE,AtR,_rV,ATd,(_t QN (_k 1)),BkY],[20,1,16,20,16,32,40,4,32]⟩,⟨[RY,vJ,QH,WE,AVa,BPX,AYK],[8,4,1,4,8,16,20]⟩,⟨[vJ,QH,_rE,ATd,(_t QN (_k 1)),AVN],[4,1,4,8,4,16]⟩,⟨[tS,KS,Ol,_rW,BZH,Nf,NH,Nw,ME,AlV,_rZ],[1,jH,514688,_wn,1093009,1997968,_wo,1742656,jZ,3485312,_wW]⟩,⟨[tS,KS,Ol,BnE,Nf,ZL,Yo,NH,ME,_rV,_rZ],[8,1957368,18058752,23254528,2042496,1093009,5197176,2271528,614328,10394352,12992940]⟩,⟨[tS,KS,Me,_rW,Nf,QH,Yo,NH,ME,_rV,(_l (_k 1) QN)],[1,jH,649647,2257169,255312,_wG,871328,62260,jZ,1742656,1386016]⟩,⟨[tS,KS,RY,Ol,Me,Nf,_rP,NH,WE,ME,Ap0,AVa,Rj],[1,jH,4713455,4871328,_wn,1997968,_wW,_wo,2613984,jZ,8713280,5227968,9426910]⟩,⟨[A08,AlV,BAE],[1,1,2]⟩,⟨[(_l (_k 0) (_s OK (_k 1))),AYK],[1,1]⟩,⟨[RY,vJ,QH,WE,(_l (_k 0) (_s (_g OK) (_k 1))),BPW,Rj],[8,4,1,4,20,8,16]⟩,⟨[tS,KS,Ol,Me,_rW,Nf,QH,NH,Nw,ME,AWL],[1,jH,514688,649647,2257169,1126640,_wG,_wo,871328,jZ,1742656]⟩,⟨[TJ,(_l (_k 0) (_s (_g Os) (_k 1)))],[1,1]⟩,⟨[Nf,(_l (_k 0) (_s Os (_k 2)))],[1,1]⟩,⟨[RY,Ol,vJ,Ay5,WE,Rj,AYK,AVa],[24,10,7,1,7,48,20,14]⟩,⟨[tS,KS,RY,Ol,Me,Nf,Ay5,NH,Nw,ME,Rj,AlV],[1,jH,1228143,2693008,_wn,473144,_wG,_wo,_wG,jZ,2456286,435664]⟩,⟨[tS,KS,RY,Ol,Me,Nf,Axk,NH,ME,Rj,AYK],[5,1223355,49707115,11286720,14534080,1276560,1742656,4667940,383955,99414230,13069920]⟩,⟨[BZI,Asu],[1,1]⟩,⟨[RY,AZI,UF,Rj,Adn],[6,1,1,12,1]⟩,⟨[vJ,AcO,UF,Adn],[3,1,4,4]⟩,⟨[RY,Nf,AX4,Asu,Rj],[4,1,1,1,8]⟩,⟨[RY,ASC,UF,Asu,Rj,Adn],[2,1,1,1,4,1]⟩,⟨[B2I,(_l (_k 0) Aqy),Bpe],[1,1,2]⟩,⟨[Tt,AZI,UF,Adn],[6,1,1,1]⟩]
private theorem _H1:FQ.AXm 0 _L1=true:=by decide+kernel
private theorem _c1 (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx _L1 i).rs:=FQ.AYZ e 0 _L1 _H1 i
private abbrev _L2:List FQ.C:=[⟨[Tt,Aaf,AX4,AsS,UF,Asu,Adn,Bpe],[2,1,1,2,1,2,1,4]⟩,⟨[Tt,ASC,UF,Asu,Adn],[2,1,1,1,1]⟩,⟨[Aaf,(_l (_k 0) (_a (_s (_a (_a OB Os) OK) (_m 2 OX)) Qh)),AsS,Bpe],[1,1,2,4]⟩,⟨[AMM,vJ,DRp,AsS,UF,Asu,Adn,Bpe,(_t Xw (_k 2))],[2,1,1,2,1,1,1,4,4]⟩,⟨[AMM,BPY,(_t Xw (_k 3))],[1,1,2]⟩,⟨[(_l (_k 0) (_s (_k 7) OX)),vJ,ZL,DRp,AsS,UF,Asu,(_t AhZ (_k (-2)))],[32,20,1,20,40,12,20,80]⟩,⟨[AMM,BgC,(_t Xw (_k 5))],[1,1,2]⟩,⟨[tS,KS,RY,Ol,_rW,Nf,QH,NH,ME,(_l (_k 5) Xw),(_t OK (_k 4))],[1,jH,2392303,514688,_wn,255312,435664,_wo,jZ,4784606,_wW]⟩,⟨[tS,KS,RY,Ol,_rW,Nf,Ay5,NH,ME,(_l (_k 5) Xw),(_t OK (_k 4))],[7,1712697,34172681,21029376,20347712,1787184,1742656,6535116,537537,68345362,_wW]⟩,⟨[tS,KS,RY,Ol,_rW,Nf,Axk,NH,ME,(_l (_k 5) Xw),(_t OK (_k 4))],[5,1223355,64241195,11286720,14534080,1276560,1742656,4667940,383955,128482390,13069920]⟩,⟨[tS,KS,Ol,_rW,Nf,QH,ZL,Wy,ME,(_l (_k 4) OK)],[8,1957368,15787224,23254528,2042496,567882,525127,7468704,614328,12992940]⟩,⟨[tS,KS,Ol,_rW,Nf,Ay5,ZL,Wy,ME,(_l (_k 4) OK)],[136,33275256,313813368,395326976,34722432,2271528,11766569,126967968,10443576,311741100]⟩,⟨[tS,KS,Ol,_rW,Nf,Axk,ZL,Wy,ME,(_l (_k 4) OK)],[40,9786840,90293760,116272640,10212480,324504,3842525,37343520,3071640,90925020]⟩,⟨[tS,KS,RY,Ol,BnE,Nf,ZL,NH,ME,BSX],[1,jH,649647,_wJ,_wn,255312,_wG,_wo,jZ,1299294]⟩,⟨[tS,KS,_rW,(_l (_k 0) (_s (_k 7) OX)),vJ,ZL,_rE,BNp,BXf,NH,Nw,ME,(_t AKP (_k (-4))),(_l (_k (-2)) AhZ)],[1,jH,_wn,5369937,1249584,405944,8276928,4514688,9029376,_wo,_wJ,jZ,16553856,18058752]⟩,⟨[tS,KS,Ol,_rW,BgC,Nf,QH,BNp,BXf,NH,Nw,ME,(_l (_k (-2)) AhZ)],[13,3180723,15404224,37788608,22386659,16388976,2396152,8713280,17426560,12136644,_wW,998283,34853120]⟩,⟨[tS,KS,Ol,_rW,BgC,Nf,Ay5,NH,UF,ME],[1,jH,2910840,_wn,4134959,255312,_wG,_wo,_wG,jZ]⟩,⟨[tS,KS,Ol,_rW,BgC,Nf,Axk,BNp,BXf,NH,Nw,ME,(_l (_k (-2)) AhZ)],[25,6116775,49898640,72670400,190506775,25987680,4792304,13069920,26139840,23339700,6534960,1919775,52279680]⟩,⟨[tS,KS,RY,Ol,_rW,Nf,_rP,NH,WE,ME,BSX,(_l (_k (-4)) AKP),BGL],[1,jH,7620271,4871328,_wn,1997968,_wW,_wo,2613984,jZ,15240542,8713280,5227968]⟩,⟨[tS,KS,Ol,_rW,Nf,QH,_rE,Ar1,NH,Nw,ME,_rY,(_t AKP (_k (-3)))],[32,7829472,3477076,93018112,33453892,7620271,12992940,76553696,29874816,38276848,2457312,153107392,25985880]⟩,⟨[tS,KS,RY,Ol,_rW,Nf,_rU,_rP,NH,ME,BSX,(_l (_k (-3)) AKP),Abm],[1,jH,7620271,_wJ,_wn,4611952,2613984,_wW,3547572,jZ,15240542,8713280,5227968]⟩,⟨[tS,KS,RY,Ol,_rW,Nf,QH,Yo,ME,BSX,_rV,Adn],[1,jH,525127,1448276,_wn,255312,202267,_wo,jZ,1050254,1867176,311300]⟩,⟨[tS,KS,RY,Ol,_rW,Nf,Ay5,Ar1,NH,Nw,ME,BSX,_rY],[1,jH,4134959,2693008,_wn,473144,_wG,435664,_wo,_wG,jZ,8269918,871328]⟩,⟨[tS,KS,RY,Ol,_rW,Nf,Axk,Ar1,NH,Nw,ME,BSX,_rY],[1,jH,7620271,1603848,_wn,908808,_wG,1306992,_wo,653496,jZ,15240542,2613984]⟩,⟨[tS,KS,Ol,BnE,Nf,ZL,NH,Wy,ME,Adn],[8,1957368,18058752,23254528,2042496,1093009,2271528,5197176,614328,12992940]⟩,⟨[tS,KS,RY,Ol,Me,Nf,BNp,BXf,NH,WE,ME,Rj,(_l (_k 0) AhZ),BGL],[1,jH,4713455,4871328,_wn,1997968,_wW,8713280,_wo,2613984,jZ,9426910,17426560,9584608]⟩,⟨[tS,KS,Ol,_rW,Nf,Ar1,BNp,BXf,NH,Nw,ME,Adn,(_l (_k 0) AhZ),_rY],[2,489342,2122385,5813632,3995936,3691597,1093009,2186018,1867176,2392303,153582,7620271,4372036,7383194]⟩,⟨[vJ,AT5,A08,WE,UF,AZH],[1,1,2,1,2,4]⟩,⟨[tS,KS,AT6,Me,_rW,Nf,AT5,Ar1,NH,Nw,ME,_rY],[1,jH,_wG,649647,2257169,1383984,1128672,_wJ,_wo,1128672,jZ,4514688]⟩,⟨[(_l (_k 0) (_s (_m 2 Xw) OX)),Tt,BSY],[1,1,2]⟩,⟨[PG,vJ,A08,WE,UF,AZH],[1,1,2,1,1,4]⟩,⟨[PG,vJ,Yo,AtR,WE,AwN,AtS],[1,1,1,1,1,2,2]⟩]
private theorem _H2:FQ.AXm 0 _L2=true:=by decide+kernel
private theorem _c2 (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx _L2 i).rs:=FQ.AYZ e 0 _L2 _H2 i
private abbrev _L3:List FQ.C:=[⟨[RY,vJ,(_l (_k 0) (_a (_s (_a (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX)) (_m 4 QN)) (_m 4 OB)) (_k (-4)))),WE,Rj,AVa,AYK],[8,4,1,4,16,8,20]⟩,⟨[(_l (_k 0) (_s (_m 2 Xw) OX)),BPY,(_t Xw (_k 3))],[1,1,2]⟩,⟨[Ay4,Asu,(_t lA (_k 0))],[1,1,2]⟩,⟨[TJ,XA,ZL,_rE,BgA,ATd],[20,32,1,20,12,40]⟩,⟨[Ol,TJ,ZL,WE,_rL,Byt,AtS],[8,8,1,8,8,20,16]⟩,⟨[Ay4,Aae,AZH],[1,1,2]⟩,⟨[TJ,XA,ZL,_rE,Byt,(_t AKP (_k 2))],[8,8,1,8,12,16]⟩,⟨[DRq,Bdg,_rU,NH,_rL,(_t A2W (_k (-1))),BPV],[20,1,8,8,8,40,16]⟩,⟨[Ay4,AWL,BAE],[1,1,2]⟩,⟨[XK,Me,KS,XA,Qi,Bdg,_rU,Z8,NH,Nw,ME,AuH,(_t ADV (_k 5)),qW],[1,_wj,jH,1472734,1155401,_wk,ZD,_wv,2384500,ZD,jZ,_wD,_wv,_wX]⟩,⟨[Bdg,_rU,NH,_rL,(_t ADV (_k 6)),(_t OK (_k (-4)))],[1,8,8,8,16,20]⟩,⟨[XK,Me,KS,XA,Qi,Yo,Z8,Nw,ME,AuH,B2J,BT2,B53,qW],[1,_wj,jH,4001822,1299989,_wl,3231000,1615500,jZ,6462000,1827176,144588,vV,1669000]⟩,⟨[AmQ,Yo,AtR,(_l (_k 6) ADV),BCz],[1,1,1,2,4]⟩,⟨[XK,Me,KS,TJ,XA,AmQ,Yo,Ss,NH,ME,B2J,PG],[1,_wj,jH,315511,1472734,_wk,_wk,PV,597452,jZ,632272,ZD]⟩,⟨[DRr,(_l (_k (-1)) (_s (_a (_m 2 OB) (_m 5 OK)) (_m 2 OX)))],[1,4]⟩,⟨[(_l (_k 0) (_s (_k (-1)) OX)),_rL],[1,1]⟩,⟨[B52,_rU,NH,BPV],[1,1,1,2]⟩,⟨[Ol,TJ,B52,Ay4,WE,BAE],[1,1,1,2,1,4]⟩,⟨[AmQ,_rL,(_t OK (_k (-4))),BCz],[2,2,5,7]⟩,⟨[XK,Me,KS,XA,Qi,AmQ,Z8,NH,Nw,ME,AuH,B53,qW],[1,_wj,jH,2792478,1155401,151168,_wv,_wl,ZD,jZ,_wD,3299360,_wX]⟩,⟨[DRq,ZL,Bys,_rL,(_t A2W (_k (-1)))],[20,1,8,8,40]⟩,⟨[XK,Me,KS,TJ,XA,ZL,BnF,Ss,NH,ME],[1,_wj,jH,315511,1472734,_wk,ZD,PV,_wl,jZ]⟩,⟨[XK,Me,KS,C8X,Ol,Qi,_rP,Ss,NH,_rL,ME,AUj,(_l (_k (-1)) A2W)],[1,_wj,jH,_wm,ZD,2213577,_wS,PV,_wl,1056354,jZ,5058176,7587264]⟩,⟨[XK,Me,KS,Ol,Qi,_rP,Ss,NH,_rL,ME,BGN,Ap0],[1,_wj,jH,ZD,2213577,_wS,PV,_wl,1056354,jZ,_wm,5058176]⟩,⟨[XK,Me,KS,Ol,TJ,XA,Ss,NH,ME,BMY],[1,_wj,jH,ZD,315511,1472734,PV,_wl,jZ,_wy]⟩,⟨[XK,Me,KS,TJ,XA,ZL,Yo,_rE,Nw,ME,ATd,XV,_r2,AwN],[3,15000,734013,8456297,23494202,1544533,2740764,11922500,4412736,230373,23845000,4686000,8825472,5481528]⟩,⟨[XK,Me,KS,Ol,Qi,_rU,_rP,NH,_rL,ME,Ap0,Abm,XV],[1,_wj,jH,ZD,6007209,_wm,vV,4707220,8643618,jZ,12645440,7587264,PV]⟩,⟨[Ol,TJ,Yo,AtR,WE,_rV,AtS],[1,1,1,1,1,2,2]⟩,⟨[XK,Me,KS,XA,Qi,ZL,Yo,Nw,ME,_rV,Aae,(_t OB (_k 5)),XV],[1,_wj,jH,1472734,1155401,_wk,_wl,ZD,jZ,1827176,_wv,2384500,PV]⟩,⟨[Bdg,BMZ],[1,4]⟩,⟨[Qi,AmQ,DRr,_rP,_rL,AUj],[20,12,13,20,32,40]⟩,⟨[AmQ,B52,BMZ],[1,1,4]⟩]
private theorem _H3:FQ.AXm 0 _L3=true:=by decide+kernel
private theorem _c3 (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx _L3 i).rs:=FQ.AYZ e 0 _L3 _H3 i
private abbrev _L4:List FQ.C:=[⟨[XK,Me,KS,Ol,Qi,Bys,_rP,NH,_rL,ME,AUj,XV],[1,_wj,jH,ZD,6007209,_wm,vV,_wl,8643618,jZ,12645440,PV]⟩,⟨[XK,Me,KS,TJ,XA,ZL,BnF,NH,ME,XV],[1,_wj,jH,315511,1472734,_wk,ZD,_wl,jZ,PV]⟩,⟨[XK,Me,KS,Ol,TJ,XA,NH,ME,B98,XV],[1,_wj,jH,ZD,315511,1472734,_wl,jZ,_wy,PV]⟩,⟨[XK,Me,KS,TJ,XA,_r3,ZL,Yo,Nw,ME,_rV,Aae,XV],[2,10000,489342,73698,2945468,596125,36147,1827176,557324,153582,3654352,1114648,_wE]⟩,⟨[C8X,AVN,(_l (_k 0) A2W)],[1,1,2]⟩,⟨[XK,Me,KS,XA,Qi,Ss,NH,Nw,UF,ME,Asu,_rZ],[1,_wj,jH,4001822,1155401,PV,_wl,ZD,1058176,jZ,_wv,vV]⟩,⟨[RY,ZL,AZI,UF,Rj],[128,1,20,12,256]⟩,⟨[Tt,vJ,ZL,AcO,UF],[8,15,1,5,12]⟩,⟨[RY,ZL,ASC,UF,Asu,Rj],[48,1,20,12,20,96]⟩,⟨[XK,Me,KS,RY,Ol,Nf,Ss,NH,lE,WE,ME,Rj,AtS],[1,_wj,jH,8643618,5264544,2213577,PV,_wl,vV,_wm,jZ,17287236,7587264]⟩,⟨[XK,Me,KS,RY,Nf,Z8,NH,lE,Nw,ME,Rj,Aae,_rY,(_t OB (_k 4))],[1,_wj,jH,8643618,7478121,PV,_wl,vV,ZD,jZ,17287236,_wX,_wE,5264544]⟩,⟨[_rU,NH,B2F,Abm],[1,1,1,2]⟩,⟨[XK,Me,KS,Ol,Nf,QH,Yo,Z8,lE,WE,ME,AVa,_rY,_rV],[16,80000,3914736,12413932,3512588,4321809,14617408,_wz,14727340,6166576,1228656,37325152,49984000,29234816]⟩,⟨[Ol,vJ,_rX,_rE,WE,ATd,BPW,AVN],[3,7,1,4,3,8,6,16]⟩,⟨[XK,Me,KS,Ol,Nf,Ss,NH,lE,Nw,ME,AlV,_rZ],[1,_wj,jH,942735,2213577,PV,_wl,2000911,528177,jZ,1056354,4321809]⟩,⟨[XK,Me,KS,Nf,QH,_rX,Ss,NH,lE,Nw,ME,AWL],[112,560000,27403152,120299544,28049187,2203476,174944000,102321856,103091380,52545396,8600592,105090792]⟩,⟨[XK,Me,KS,RY,Ol,Nf,QH,_rP,Ss,NH,ME,Ap0,Rj],[1,_wj,jH,1056354,_wT,1265169,_wY,_wZ,PV,_wl,jZ,3161360,2112708]⟩,⟨[XK,Me,KS,RY,Ol,Nf,Axk,Yo,Z8,NH,Nw,ME,Rj,_rY,_rV],[1,_wj,jH,8643618,_w0,465489,_wk,167408,PV,746180,_wq,jZ,17287236,_wE,334816]⟩,⟨[XK,Me,KS,Ol,Nf,_r3,Yo,Z8,lE,WE,ME,AVa,_rY,_rV],[16,80000,3914736,12413932,3512588,4321809,14617408,_wz,14727340,6166576,1228656,37325152,49984000,29234816]⟩,⟨[XK,Me,KS,vJ,_r3,Yo,_rE,Ss,ME,ATd,BkY,B2F,_rV],[1,_wj,jH,1347351,367728,_wl,1031840,PV,jZ,2063680,3123678,1176428,1827176]⟩,⟨[XK,Me,KS,RY,Ol,Nf,_r3,Ss,NH,lE,ME,BPX],[1,_wj,jH,1056354,_wT,1265169,_wY,PV,_wl,_wZ,jZ,2112708]⟩,⟨[XK,Me,KS,RY,Ol,Nf,_r3,_rP,Ss,NH,ME,Ap0,Rj],[1,_wj,jH,1056354,_wT,1265169,_wY,_wZ,PV,_wl,jZ,3161360,2112708]⟩,⟨[XK,Me,KS,RY,Ol,Nf,_rX,NH,_r6,Nw,ME,Rj,AYK],[7,35000,1712697,14087950,4829384,14192423,_wS,6395116,5467000,5467000,537537,28175900,17256720]⟩,⟨[XK,Me,KS,RY,Nf,ZL,NH,_r6,Nw,ME,Rj,AYK,(_t Xr (_k 2))],[1,_wj,jH,4410914,4097225,_wk,_wl,ZD,ZD,jZ,8821828,_wv,_wX]⟩,⟨[XK,Me,KS,Ol,Nf,ZL,_r6,Wy,Nw,UF,ME,Adn],[4,20000,978684,2759648,8109956,438911,_wE,3654352,_wE,2950712,307164,10264660]⟩,⟨[XK,Me,KS,RY,Ol,vJ,ZL,NH,Af0,Nw,ME,Asu,Rj],[1,_wj,jH,2276066,533712,159311,394236,_wl,_wq,937200,jZ,312400,4552132]⟩,⟨[XK,Me,KS,RY,Ol,Nf,_rX,Ss,NH,_r1,ME,Rj],[13,65000,3180723,16261690,19121856,8543797,_wm,_w8,11876644,vV,998283,32523380]⟩,⟨[XK,Me,KS,RY,Ol,Nf,_r3,AmQ,NH,_r1,ME,Rj],[3,15000,734013,21823398,1616080,8425467,699164,14944,2740764,4686000,230373,43646796]⟩,⟨[XK,Me,KS,RY,Ol,Nf,_r3,ZL,NH,_r1,ME,Rj],[1,_wj,jH,7274466,533712,2808489,234300,3736,_wl,PV,jZ,14548932]⟩,⟨[XK,Me,KS,RY,Ol,Nf,ZL,NH,AWM,ME,Rj],[1,_wj,jH,4775266,ZD,1246489,_wk,_wl,PV,jZ,9550532]⟩,⟨[XK,Me,KS,RY,Ol,Nf,_rX,NH,lM,ME,Rj,BCz],[1,_wj,jH,_w9,ZD,1246489,937200,_wl,PV,jZ,2052932,2796656]⟩,⟨[XK,Me,KS,RY,Ol,Nf,NH,lM,WE,ME,Rj,BMY,AtS],[1,_wj,jH,_w9,2408112,309289,_wl,PV,937200,jZ,2052932,952144,1874400]⟩]
private theorem _H4:FQ.AXm 0 _L4=true:=by decide+kernel
private theorem _c4 (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx _L4 i).rs:=FQ.AYZ e 0 _L4 _H4 i
private abbrev _L5:List FQ.C:=[⟨[XK,Me,KS,RY,Nf,_rX,_rU,NH,lM,Nw,ME,Rj,Abm,Aae],[1,_wj,jH,_w9,2717401,_ww,2170076,3083664,PV,ZD,jZ,2052932,4340152,_wv]⟩,⟨[XK,Me,KS,RY,vJ,QH,_rX,Ss,NH,ME,Rj,AVN],[1,_wj,jH,149346,315511,367728,151168,PV,_wl,jZ,298692,4055200]⟩,⟨[XK,Me,KS,Ol,Nf,_rX,Yo,NH,lM,ME,_rV,_rZ],[4,20000,978684,_wD,4985956,438911,795975,2858377,_wU,307164,1591950,10264660]⟩,⟨[XK,Me,KS,RY,Ol,Nf,Ay5,Ss,NH,lM,ME,Rj],[13,65000,3180723,51668922,30502752,2221077,_wm,_w8,11876644,vV,998283,103337844]⟩,⟨[XK,Me,KS,RY,Ol,Nf,Axk,Ss,NH,lM,ME,Rj],[5,25000,1223355,43218090,_wL,4745165,_wy,1487280,4567940,vV,383955,86436180]⟩,⟨[XK,Me,KS,RY,Ol,Nf,ZL,lM,Wy,ME,Rj,BLO],[1,_wj,jH,_w9,ZD,1246489,_ww,PV,_wl,jZ,2052932,1850788]⟩,⟨[Ol,vJ,WE,AeB,BGL],[1,1,1,1,2]⟩,⟨[Nf,_rU,NH,Nw,BT2,_r2,Bh7],[1,1,1,1,1,2,2]⟩,⟨[XK,Me,KS,RY,Ol,Nf,_r3,Yo,lM,ME,(_t OB (_k 3)),Rj,AwN],[1,_wj,jH,_w9,518768,1246489,_ww,_wl,PV,jZ,898644,2052932,1827176]⟩,⟨[Ol,vJ,WE,(_l (_k 3) OB),AtS],[1,1,1,1,2]⟩,⟨[Nf,_rU,NH,Nw,Aae,Abm,BT2],[1,1,1,1,2,2,1]⟩,⟨[XK,Me,KS,RY,Ol,Nf,_r3,Yo,lM,WE,ME,_rV,AVa,Rj],[1,_wj,jH,_w9,1417412,347845,_ww,_wl,PV,898644,jZ,1827176,1797288,2052932]⟩,⟨[XK,Me,KS,Nf,_r3,Ss,NH,lM,Nw,ME,AlV,BT2],[16,80000,3914736,18129996,4321809,10264660,14617408,14727340,8450832,1228656,16901664,2203476]⟩,⟨[XK,Me,KS,RY,Nf,ZL,_rU,NH,lM,ME,Rj,PG,Bh7],[1,_wj,jH,_w9,1246489,_ww,937200,1850788,PV,jZ,2052932,ZD,1874400]⟩,⟨[XK,Me,KS,RY,Nf,_r3,Yo,NH,lM,ME,Rj,PG,AwN],[1,_wj,jH,_w9,1246489,_ww,14944,898644,PV,jZ,2052932,518768,29888]⟩,⟨[RY,AT6,AZI,UF,Rj],[128,1,20,12,256]⟩,⟨[AT6,Tt,vJ,AcO,UF],[1,8,15,5,12]⟩,⟨[Nf,AT5,Tt,AX4,WE,UF],[1,1,8,2,1,2]⟩,⟨[AT6,Tt,vJ,AT5,ASC,WE,UF],[1,48,10,10,20,10,32]⟩,⟨[XK,Me,KS,AT6,Nf,AT5,Tt,Ss,NH,lE,ME],[1,_wj,jH,193560,2136009,ZD,2449698,PV,_wl,2451520,jZ]⟩,⟨[XK,Me,KS,RY,AT6,Nf,AT5,_r6,Wy,Nw,UF,ME,Rj],[1,_wj,jH,_w9,_ww,2027489,_w0,_wq,_wl,_wq,401124,jZ,2052932]⟩,⟨[XK,Me,KS,AT6,Tt,vJ,AT5,NH,Af0,Nw,UF,ME],[1,_wj,jH,394236,2276066,315511,_w0,_wl,_wq,_wq,846112,jZ]⟩,⟨[XK,Me,KS,AT6,Nf,AT5,Tt,NH,_r1,UF,ME],[1,_wj,jH,_ww,2808489,ZD,7274466,_wl,PV,533712,jZ]⟩,⟨[XK,Me,KS,AT6,Nf,AT5,Tt,NH,AWM,UF,ME],[1,_wj,jH,_wk,1246489,ZD,4775266,_wl,PV,ZD,jZ]⟩,⟨[XK,Me,KS,AT6,Nf,AT5,Tt,NH,lM,UF,ME],[1,_wj,jH,_ww,1246489,ZD,_w9,_wl,PV,533712,jZ]⟩,⟨[PG,TJ,Ay4,WE,UF,(_t lA (_k 0))],[1,1,2,1,1,4]⟩,⟨[PG,vJ,BZI,WE,UF],[1,1,2,1,1]⟩,⟨[RY,yX,AZI,UF,Rj],[128,1,20,12,256]⟩,⟨[yX,Tt,vJ,AcO,UF],[1,8,15,5,12]⟩,⟨[RY,Nf,Z8,AX4,qW,_rQ,Rj],[4,1,1,1,1,2,8]⟩,⟨[RY,yX,Z8,ASC,UF,qW,_rQ,Rj],[48,1,20,20,12,20,40,96]⟩,⟨[RY,Nf,AWM,qW,Rj],[4,1,1,1,8]⟩]
private theorem _H5:FQ.AXm 0 _L5=true:=by decide+kernel
private theorem _c5 (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx _L5 i).rs:=FQ.AYZ e 0 _L5 _H5 i
private abbrev _L6:List FQ.C:=[⟨[PG,vJ,WE,UF,BGL],[1,1,1,1,2]⟩,⟨[BZI,_r2],[1,1]⟩,⟨[_rK,AZI,UF,(_l (_k 2) OX)],[1,20,12,128]⟩,⟨[Tt,vJ,_rK,AcO,UF],[8,15,1,5,12]⟩,⟨[Nf,AX4,_r2,(_l (_k 2) OX)],[1,1,1,4]⟩,⟨[_rK,ASC,UF,_r2,(_l (_k 2) OX)],[1,20,12,20,48]⟩,⟨[PG,TJ,WE,(_l (_k 3) OB),AtS],[1,1,1,1,2]⟩,⟨[Qi,(_l (_k 0) (_a (_s (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX)) OB) (_k 0))),_rL,BMX,(_l (_k 4) (_s (_a (_a OB Os) OK) (_m 2 OX)))],[5,3,8,13,5]⟩,⟨[(_l (_a (_g OB) (_k 3)) (_k 0)),(_l OB (_k 0))],[1,1]⟩,⟨[(_l (_g SQ) (_k 0)),(_l OX (_k 0)),(_l (_s SQ OX) (_k (-2)))],[1,1,1]⟩,⟨[RY,Nf,AX4,_r2,Rj],[4,1,1,1,8]⟩,⟨[PG,vJ,Yo,Aaf,AtR,(_l (_k 0) (_a (_s (_k 1) (_a Aqy Qh)) (_m 2 AZ3))),lE,WE,AwN,(_t AZ3 (_k 1))],[3,3,3,2,3,4,2,3,6,8]⟩,⟨[PG,vJ,Ay4,WE,AZH,(_l (_k 3) OB)],[1,1,2,1,4,1]⟩,⟨[Bvd,_r4,Aw9,WM,_rH,_rM,_rS,BkX,_rR],[BKC,48412989005783,0x6da6454fb71beaf8,0x9b774ad6cf810a7b,0x2d124cfa5f6eed8e,0x118abd1e47a94708,3009594593106,0xbf2a361f234,BLQ]⟩,⟨[Bve,_r4,Aw9,WM,_rH,_rM,_rS,BkX,_rR],[BKC,48405688181987,0x6da800220ea98fe8,0x9b6951bd461240b8,0x2d0a54d117d66bf8,0x118d046798bac048,3007259290395,0xbf18cfe29c6,BLQ]⟩,⟨[Bpb,_rN,WM,_rH,_rG,_rO,_rM,_rS,Apz],[12251940250,0x1263e74b34b6438e791566,0x1dacfec605f2313ac37b1e,0xc6693250205a2b846fa36,0x5bc056e95e9797bd189a1,0x14de5a75b0df9198b78735,0x37bb7d391ca073017afc4,0x4a2b351a80d88a837,0x7f4b2c6bee859d7a3]⟩,⟨[BGM,_rN,WM,_rH,_rG,_rO,_rM,_rS,Apz],[6125970125,0x9336cbbfcabb100545727,0xedabe2d13d99eaeda881a,0x635bd64ae257ba567e722,0x2ddf9f6fad86e6d18de58,0xa7013c6d8550b12bc25bc,0x1bd24e98eecb6aa1ffe1c,0x251a3142bf801859c,0x3faa8fa10c1287f64]⟩,⟨[B2G,_rN,WM,_rH,_rG,_rO,_rM,_rS,Apz],[6125970125,0x93359d9dc9a108323a6f7,0xedb99d2831037aede11f4,0x63641fafd8a51be633286,0x2deeef61c357dfbd2e788,0xa741c971f72c85b9f168c,0x1bcc13e9b5ac6b54d8f2c,0x252cef31fe4f8c096,0x3fbd37308dd663828]⟩,⟨[Bvf,_rN,WM,_rH,_rG,_rO,_rM,_rS,Apz],[12251940250,0x24c7ce961568ba8fe8e6d0,0x3b59fd8b84531c54bfd19e,0x18cd2649cb652024571636,0xb780add11a02f63118313,0x29bcb4eb026ab033b5db2b,0x6f76fa713a9ef863fd2d4,0x94566a33aee371089,0xfe9658d5978a2acbd]⟩,⟨[BnD,_rN,WM,_rH,_rG,_rO,_rM,_rS,Apz],[12251940250,0x24cdb2ef9eaaf7744818a0,0x3b6af8b3c7d5349aa2fbca,0x18d6f5927fefc94968be52,0xb77e7dbd12ef61fd1e931,0x29c04f1b01ffb94d3763b1,0x6f493a62bc8bbce906bbc,0x9468c509ab32bd68b,0xfeaa3e81eac90fb07]⟩,⟨[CDt,_rN,WM,_rH,_rG,_rO,_rM,_rS,Apz],[12251940250,0x24cd67671e64757f8557e0,0x3b6e674984af989ab12332,0x18d907ebbd8321ad55ebe2,0xb7bbbd856a3345aba0df1,0x29d0725c1e76ae70c326f1,0x6f304fa5d80fbfb46affc,0x94b3bcc6a6708c273,0xfef4dcbff1d87de17]⟩,⟨[Bvd,_r4,Aw9,WM,_rH,_rM,_rS,AW0,_rR],[BKC,48412989005783,0x6da6454fb71beaf8,0x9b774ad6cf810a7b,0x2d124cfa5f6eed8e,0x10be818575651e28,3009594593106,0xbf2a361f234,BLQ]⟩,⟨[Bve,_r4,Aw9,WM,_rH,_rM,_rS,AW0,_rR],[BKC,48405688181987,0x6da800220ea98fe8,0x9b6951bd461240b8,0x2d0a54d117d66bf8,0x10c0db658020afb8,3007259290395,0xbf18cfe29c6,BLQ]⟩,⟨[Bpb,_rN,WM,_rJ,_rG,_rO,BD6,_rM,AW0],[311610,0xced9cff07b40a76e6,0x66cb93388b8ae84e1,0x1208d3c92db09a5e20,0x31d2983bd32eb4aff,0x94a1b4e34a9982063,0x6ab5e1d4bb5ccedc,0x48e262ddb5affc1ec,0x53e921d94e923]⟩,⟨[BGM,_rN,WM,_rJ,_rG,_rO,BD6,_rM,AW0],[2492880,0x675e9599de59dd9546,0x3354e050632f87e7b5,0x907d19c571406b62b4,0x18e284b3ee6ab79b1f,0x4a51a8b7fee33512e7,0x34b476917c573a4dc,0x24605bc0f179a27f30,0x29f454c12a7947]⟩,⟨[B2G,_rN,WM,_rJ,_rG,_rO,BD6,_rM,AW0],[498576,0x14a8fc02b2841cc6ce,0xa411e6c2c69747851,0x1ce90844fec75ac0a4,0x4f9d69a06bc3aeff3,0xedd681a95fe29541b,0xaa26cfd843eb502c,0x74371002fa3b79870,0x863fc6d5222fb]⟩,⟨[Bvf,_rN,WM,_rJ,_rG,_rO,BD6,_rM,AW0],[2492880,0xced9cfeea2b992086a,0x66cb9337a0b6b12023,0x1208d3c9047f4d2d2cc,0x31d2983b6157ebbb69,0x94a1b4e1f718101b21,0x6ab5e1d3c79ee16c4,0x48e262dd0f2ec14bf0,0x53e921d88ee5c1]⟩,⟨[BnD,_rN,WM,_rJ,_rG,_rO,BD6,_rM,AW0],[2492880,0xcebd2b31e42ca5c496,0x66a9c09fdb8ad8a17d,0x120fa33884f6c03b634,0x31c509676afea641b7,0x94a3516eaa44f83abf,0x6968ed2204f0872bc,0x48c0b7813c720a2b90,0x53e8a98195461f]⟩,⟨[CDt,_rN,WM,_rJ,_rG,_rO,BD6,_rM,AW0],[2492880,0xce99d81920a20a5e16,0x668b3038d14a55853d,0x1211a52af60b4b87734,0x31c26203d183846af7,0x94a61108886c2b5dff,0x6a5841e636b524abc,0x48a26a0135e3f12190,0x53e7dc4475b15f]⟩,⟨[Bvd,_r4,Aw9,WM,_rH,_rM,_rS,AX3,_rR],[BKC,48412989005783,0x6da6454fb71beaf8,0x9b774ad6cf810a7b,0x2d124cfa5f6eed8e,0x1274182558abcea8,3009594593106,0xbf2a361f234,BLQ]⟩,⟨[Bve,_r4,Aw9,WM,_rH,_rM,_rS,AX3,_rR],[BKC,48405688181987,0x6da800220ea98fe8,0x9b6951bd461240b8,0x2d0a54d117d66bf8,0x12764a315cdaa378,3007259290395,0xbf18cfe29c6,BLQ]⟩,⟨[Bpb,_rN,WM,_rJ,_rG,_rO,_rM,AX3,Ast],[1068808125,0xabd0b9daf699e4210df0,0x52aeadb8f97715558fd2,0xf30d74c494620a8b6d26,0x2893ee856489911fb3b4,0x7b60e005a788edcaef42,0x431c503914538bef670e,0x426e9a4ac659d5c1,0x3cfa37e7467e2d1]⟩]
private theorem _H6:FQ.AXm 1 _L6=true:=by decide+kernel
private theorem _c6 (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx _L6 i).rs:=FQ.AYZ e 1 _L6 _H6 i
private abbrev _L7:List FQ.C:=[⟨[BGM,_rN,WM,_rJ,_rG,_rO,_rM,AX3,Ast],[59853255000,0x25915e069ea61d08a74560,0x121255913f59b45660e2a4,0x353deee09858399cf72ed0,0x8dea823f3672df5190d1c,0x1afe3a0f206918ce8a091c,0xeaaba06512e97813d6550,0xe8ab9a04e68cf6ec5,0xd2d1da45f15ce937]⟩,⟨[B2G,_rN,WM,_rJ,_rG,_rO,_rM,AX3,Ast],[11970651000,0x7820abe2de31304999100,0x39bd051287cf88f9f3f24,0xaa74d8e11e07900fcf550,0x1c5ec05a37267d258975c,0x5660a25fd405fb0ae0edc,0x2ed70e1abf71cd8ff7b90,0x2e823b2999fc75a31,0x2a89b3f610fad40b]⟩,⟨[Bvf,_rN,WM,_rJ,_rG,_rO,_rM,AX3,Ast],[59853255000,0x4b2b514f202c12e9771550,0x242c6c009a812857095f6c,0x6a55e3150e095648541960,0x11c0b85a336bed2d7c9e14,0x35fa6201fdffd662f52bb4,0x1d5c6318b5d16cf3413b60,0x1d10638074637db423,0x1aad7874f1e7b85b1]⟩,⟨[BnD,_rN,WM,_rJ,_rG,_rO,_rM,AX3,Ast],[59853255000,0x4b22bc0c9194f92c4f8710,0x2424ab222c1077ae5c38d4,0x6a7bddc03dcee4e542b660,0x11bd5047be3e1999d0198c,0x35fc741dc5861ff740910c,0x1d55740c5f4a0ebcfeefe0,0x1d1573405a6dcf0d3d,0x1a5a3b48813c21caf]⟩,⟨[CDt,_rN,WM,_rJ,_rG,_rO,_rM,AX3,Ast],[59853255000,0x4b146b6d1f277d4900a650,0x2416232b423ec49dd2eaf4,0x6a89078bbfe32bb535ede0,0x11bb383839e7cbe713e8ec,0x35fc657b6937ab40f9136c,0x1d4668d0749400347ef8e0,0x1d1164f9bdd9f9b59d,0x1a9610798dad492af]⟩,⟨[Bvd,_r4,(_l AMz (_a AHv AIy)),Aw9,WM,_rH,_rM,AYJ,_rR],[18253535994,568314217,2006103700404,92729419439500,0x7ea7e8ff89e3,28624877495774,0xeb62ccdf080,118892484,26711693272764]⟩,⟨[Bve,_r4,(_l AMz (_a AHv AIy)),Aw9,WM,_rH,_rM,AYJ,_rR],[24338047992,757638059,2672729109240,0x7074c7c53380,0xa8d0fdb7b8dd,38141229552850,21575746842504,158486760,35607378855960]⟩,⟨[Bpb,_rN,WM,_rJ,_rG,_rO,_rM,AYJ,Afa],[16632243750,0xa5b50c4d95b34a2ae2938,0x90af253951129d4497408,0xedf0d32c1aebd497774c4,0x27406342e54ce86652d6c,0x77d6048abbff318a86070,0x371d7d7d2fd9cadf6ac7c,0x3fd45d48ea3ab311b,0x477b6f9a185e6c15]⟩,⟨[BGM,_rN,WM,_rJ,_rG,_rO,_rM,AYJ,Afa],[49896731250,0x1f0f2a2a80569b3f2d517a,0x1b1f7e8d266ba63c7dfff4,0x2cac2d456f926c0d852b38,0x75ac60506031e5f07543c,0x1679142cdb5d4e974ec584,0xa52dade0bed20b5506f60,0xbfa5fb14dbecb2189,0xd3d868366be6a63b]⟩,⟨[B2G,_rN,WM,_rJ,_rG,_rO,_rM,AYJ,Afa],[4989673125,0x31a766c7e0a20867b7ae9,0x2b5974705cf51fcbf58e2,0x4783974ab4593b7145e2c,0xbc2e6faeca4dc100e79e,0x23f4c99d9bfba47f871d2,0x107a53a257e0d6917120c,0x1326fb0e36197baa2,0x155f1ad0ae93a9e0]⟩,⟨[Bvf,_rN,WM,_rJ,_rG,_rO,_rM,AYJ,Afa],[24948365625,0x1f11f24e4517ae0c7b6221,0x1b20d6fa813af06b397d42,0x2c9d2797df2522f3591bce,0x75c129c7a2d7baaa85ebe,0x167820d9cfecc98fa2fb86,0xa558787615d076e5b940e,0xbf7d17d90946e90ad,0xd6724ecc5f47b1c9]⟩,⟨[BnD,_rN,WM,_rJ,_rG,_rO,_rM,AYJ,Afa],[8316121875,0xa5a63636874392134bd51,0x90a7f844d7bb30e490b0a,0xee40f1703391d0c27f83e,0x2739756fc660f7cd56392,0x77db16438036a49a8353e,0x370f39f517070b342a9fe,0x3fe1fe5bb7812b4f7,0x469d781180b10697]⟩,⟨[CDt,_rN,WM,_rJ,_rG,_rO,_rM,AYJ,Afa],[24948365625,0x1f08a03ca56b556543b393,0x1b17e8c5fc20a6cdd699fe,0x2cb23e8e4ad0b03dbe6b3a,0x759d05cc31619a181e2a6,0x1678fe024e2a37155e4c6a,0xa4c74455f50b77f5e4312,0xbf85ce8c6795a47b0,0xd5b70c24e7f1104a]⟩,⟨[Bpc,_r4,AYo,WM,_rH,_rT,_rS,BkX,_rR],[BLR,97534556346523,0x1d926573725834b9,0x371c57450e5d51bef,0x1701c83e4fd41c837,0x7fd43f0a26b0549,0xa0870398bbe,31151296725804,BkZ]⟩,⟨[BPZ,_r4,AYo,WM,_rH,_rT,_rS,BkX,_rR],[BLR,97519954698931,0x1d92d428083b9df5,0x371b2283988bbc119,0x1701077ebb30f7827,0x7f92412962b7c05,0xa0759d5c350,31141955514960,BkZ]⟩,⟨[Bpd,_r4,BLP,WM,_rH,_rG,_rO,_rS,Apz],[Bpg,0xdc8a39b7f311da0819125,0xe23ac690eeb549758c47720,0x96c3a2de9d74131949e67f1965,0x43cb42b1f1f854a590e058ccf2,0x3ff5c17ae5ae10122556a81374,0xf97f132cbd4a6dfba3ca9697b4,0x4c59dd258bfb226953fc26,0x53f63dd6a3d0cdc35642c0]⟩,⟨[BT3,_r4,BLP,WM,_rH,_rG,_rO,_rS,Apz],[Bpg,0xdca5e723b160ddfd1e055,0xd6f994cbf021739ffd7a120,0x96d6e0b33de2587b1c0ff2bcc5,0x43d49b9ce489f4cb184865ba62,0x3ffdf48b26856e678694a43e6c,0xf9a13cf3e435d553baa6176d4c,0x4c6445beb5793de4cb33ee,0x540117e9893856c0ae1ee8]⟩,⟨[BbY,_r4,BLP,WM,_rH,_rG,_rO,_rS,Apz],[Bpg,0xdca891e544f9052446055,0xd1e27b58b677d7b4db3dd20,0x96dab75c89e3ccd6f4f50ad4c5,0x43d65ef1c2c8e256eed78c8c62,0x4002542c041f3506a6828b916c,0xf9b2f65f8ee42952015289e84c,0x4c697a6e31a947dbb612ee,0x540655ba7613d75f2e37e8]⟩,⟨[B2H,_r4,BLP,WM,_rH,_rG,_rO,_rS,Apz],[Bpg,0x1b914736bea2d975c5a3dd,0x1c4758d1dc4d4024aa4965a0,0x12d8745ba81a6af62100d3de22d,0x87968562aa67fe092257672332,0x7feb82f4a38e909ce264ee231c,0x1f2fe2654f8b7518d0e41955c1c,0x98b3ba49b6dae9115a1b8e,0xa7ec7babc35346541083f8]⟩,⟨[Bvg,_r4,BLP,WM,_rH,_rG,_rO,_rS,Apz],[Bpg,0x1b94bce4366cb9f466423d,0x1adf32993c7ac569f86fb9a0,0x12dadc163c2833a25b4602528ed,0x87a937388f8b3e54312780fe12,0x7ffbe915253d4d47a4e0e6790c,0x1f34279e3468e203d3bf897074c,0x98c88b7c09d72008488b1e,0xa8022fd18e22584ec03c48]⟩,⟨[Byq,_r4,BLP,WM,_rH,_rG,_rO,_rS,Apz],[Bpg,0x1b95123c68dfbed94b423d,0x1a3c4f6ad54591ec942831a0,0x12db56eb65a8622dd662a5558ed,0x87acbde24c09196bde45cea212,0x8004a856e070da85e4bcb51f0c,0x1f365ecba9beac839c9517bfd4c,0x98d2f4db023733f61e491e,0xa80cab7367d9598bc06e48]⟩,⟨[Bpc,_r4,AYo,WM,_rH,_rT,_rS,AW0,_rR],[BLR,97534556346523,0x1d926573725834b9,0x371c57450e5d51bef,0x1701c83e4fd41c837,0x9e19081a7cb3d69,0xa0870398bbe,31151296725804,BkZ]⟩,⟨[BPZ,_r4,AYo,WM,_rH,_rT,_rS,AW0,_rR],[BLR,97519954698931,0x1d92d428083b9df5,0x371b2283988bbc119,0x1701077ebb30f7827,0x9dd4b7628378385,0xa0759d5c350,31141955514960,BkZ]⟩,⟨[Bpd,Aqx,AYo,_rN,WM,_rJ,_rG,_rT,AW0],[2258073,0x250cca860e91d0b44,0x3ffda246de306fdc8,0x26ba2e35a0449eeee,0xf565f172d699e8990,0x124184947e1dc5723b6,0x4ddc2a5fdb589cf4e,0x97811a44a4d134c0a,0x23c2e98d28e228]⟩,⟨[BT3,Aqx,AYo,_rN,WM,_rJ,_rG,_rT,AW0],[2258073,0x25217b58e3481a90c,0x3fb2c9059f3e3a220,0x25d426237af59799b,0xf3e20f2b607160c58,0x1241bb670d231994abc,0x4d859b395311de8dc,0x98266863052df6b96,0x23c34a1e4b5f60]⟩,⟨[BbY,Aqx,AYo,_rN,WM,_rJ,_rG,_rT,AW0],[2258073,0x24f8149409d2763fc,0x3fed973ab3a98dc60,0x2525de06f7667b41b,0xf3bb4b7c6b45cb208,0x124453a5878858c37bc,0x4daaa33486c250b7c,0x98f9a6e69e9ecb8d6,0x23c288e41ede70]⟩,⟨[B2H,Aqx,AYo,_rN,WM,_rJ,_rG,_rT,AW0],[2258073,0x4a19950b71b78ad8c,0x7ffb448c947007942,0x4d745c6a8d0ae19a5,0x1eacbe2e13e0c823be,0x24830928a7cda6146d8,0x9bb854be4e633675e,0x12f0234868d2f64860,0x4785d319ac5fd0]⟩,⟨[Bvg,Aqx,AYo,_rN,WM,_rJ,_rG,_rT,AW0],[2258073,0x4a42f6b11b241e91c,0x7f65920a168b9c1f2,0x4ba84c46426cd2eff,0x1e7c41e5251bb7294e,0x248376cdc5d84e594e4,0x9b0b36713dd5b9a7a,0x1304cd0c34de8e8778,0x4786943bf15a40]⟩,⟨[Byq,Aqx,AYo,_rN,WM,_rJ,_rG,_rT,AW0],[2258073,0x49f029276838d5efc,0x7fdb2e743f6243672,0x4a4bbc0d3b4e9a3ff,0x1e77696f46764474ae,0x2488a74abaa2ccb6ee4,0x9b554667a5369dfba,0x131f34dca80ca921f8,0x478511c7985860]⟩,⟨[Bpc,_r4,AYo,WM,_rH,_rT,_rS,AX3,_rR],[BLR,97534556346523,0x1d926573725834b9,0x371c57450e5d51bef,0x1701c83e4fd41c837,0x5d3e83e4c3f11e9,0xa0870398bbe,31151296725804,BkZ]⟩,⟨[BPZ,_r4,AYo,WM,_rH,_rT,_rS,AX3,_rR],[BLR,97519954698931,0x1d92d428083b9df5,0x371b2283988bbc119,0x1701077ebb30f7827,0x5cff2dad9c4d185,0xa0759d5c350,31141955514960,BkZ]⟩,⟨[Bpd,Aqx,WM,_rH,_rJ,_rT,AX3,Ast,_rR],[9000562500,0x4f9cca343489755a265c,0x6f1383815950f7ccaf3c,0x2c04f36f1903dc98ad50,0xff02ce7f3d4709d993e88,0x7ee5b1605e29b7d1abb8,0x1e03a7dab379f0d87,0x541fcd831421eeed,0x7fa3dab6c32f8240180]⟩]
private theorem _H7:FQ.AXm 2 _L7=true:=by decide+kernel
private theorem _c7 (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx _L7 i).rs:=FQ.AYZ e 2 _L7 _H7 i
private abbrev _L8:List FQ.C:=[⟨[BT3,Aqx,WM,_rH,_rJ,_rT,AX3,Ast,_rR],[90005625000,0x31a99ebb97bf633586cd4,0x45ee5f178d6385bf595fc,0x1be6a8355f64e04d80cd8,0x9f7213dbde5c2effe2c3d0,0x4fa5f84e7aeb554e308e0,0x12c4d86bac62b68897,0x346ae75663715bb7d,0x50842025ea7f8900cf18]⟩,⟨[BbY,Aqx,WM,_rH,_rJ,_rT,AX3,Ast,_rR],[30001875000,0x1083d82f6e4d9fa90a71c,0x17966b3201e23c2234fd4,0x97f2a6b66d13786e6d48,0x352624d3f16ca920a33bf0,0x1ace5eb550b88473e5da0,0x6401a8092436f25dd,0x1190d8bbcd4167cff,0x1bdaed810f3bc7b97608]⟩,⟨[B2H,Aqx,WM,_rH,_rJ,_rT,AX3,Ast,_rR],[90005625000,0x6383fcc05b5b42a06ccbc,0x8ad864606f01d477cc774,0x3706304a602b719ad0be8,0x13ec3821c2b7a96e44ba150,0x9e9f1db7071d788114c40,0x258491d109959ed4d9,0x6927c0e2e60d0a1d3,0x9f8cd16305e51de63bd8]⟩,⟨[Bvg,Aqx,WM,_rH,_rJ,_rT,AX3,Ast,_rR],[6000375000,0x69f263b15f2039fa718c,0x952fb9ca82482d071584,0x3b85ab1bffab0f6dd728,0x1542690c0ea3e0926804b0,0xa9ea9a3f7f33305d3260,0x280a563aaccf985d5,0x6fd2fe952627d427,0xabc488d7e53c967fb78]⟩,⟨[Byq,Aqx,WM,_rH,_rJ,_rT,AX3,Ast,_rR],[90005625000,0x6317111baf812de5fb834,0x8d86832acaaa07852f5bc,0x38fafe83e9cdeb0561158,0x13ee4dcf4c76dc158262650,0xa0d6383e75bc6d72613a0,0x25809f0316d1cca97b,0x69651465dc6b0e549,0xa7219104ed50696ee208]⟩,⟨[Bpc,_r4,AYo,WM,_rH,_rT,_rS,AYJ,_rR],[6219435781002024,0xb1675c6721b2,0x3b21190b7f238471,0x71b8897c33d58e10e,0x2e02b68dd9dd11dc5,0x13ba5246693d6561,22061596424292,62302593451608,0x38aea5b5ee94b470]⟩,⟨[BPZ,_r4,AYo,WM,_rH,_rT,_rS,AYJ,_rR],[6219435781002024,0xb160902c87dd,0x3b21f6e8fa495c7f,0x71b5db64d53707ddf,0x2e01352fcdb48d8dd,0x13b1c8a3b974f72f,22052255213448,62283911029920,0x38aea5b5ee94b470]⟩,⟨[Bpd,WM,_rH,_rJ,_rG,_rT,AYJ,Afa,_rR],[333343750,0x18d26cc0412863501100,0xd4c658413efcb2b68,0x9726f17847985d5ab4cc,0x2ac66279327543e1db8,0x858ea8c7b0c3319c8f4,0x10e3052a554b4b1f,0x403e12cb6fe397d,0x3854e7233c7ff4fca4c]⟩,⟨[BT3,WM,_rH,_rJ,_rG,_rT,AYJ,Afa,_rR],[70002187500,0x1462f11346d6b7519fd390,0x1010a7582411d64db990,0x7c0aa427cd534fc0d9ae58,0x23068f308f54152d600cc,0x6dcba2018328883e82290,0xddcc9bdbf46724ccf,0x3489f2a32bf65765d,0x2e29223a4c66197192004]⟩,⟨[BbY,WM,_rH,_rJ,_rG,_rT,AYJ,Afa,_rR],[70002187500,0x146d3ededff586be12a390,0x1a60bf6b2e0a57cc1390,0x7c0aea9e25064109384e58,0x22ea4d2e1060db897c64c,0x6e7064d81f5ad1f515f10,0xdd8442486932b2c7f,0x34d194d874e61fa2d,0x2e3c89fb02b7e42594684]⟩,⟨[B2H,WM,_rH,_rJ,_rG,_rT,AYJ,Afa,_rR],[70002187500,0x28b93a6b0cbfeec08f6058,0x15d1568c82a90115bb38,0xf7fbe427180411597a3c18,0x462d798e34596b3c4eb8c,0xdb1e0ce5a37ad74795960,0x1bb4747933ddd6a431,0x6965d6d4cfe4729e3,0x5c6b4b34f989ba26e2a1c]⟩,⟨[Bvg,WM,_rH,_rJ,_rG,_rT,AYJ,Afa,_rR],[666687500,0x63688dc5f038540118b8,0x4e56152e9281dec2f8,0x25cd9add770a78a3b6658,0xaacaa6b59a250cba8a4,0x217622be54b15209b6b0,0x4398910578a3d8fb,0x1003081e1426f821,0xe1169843afbbb98eb54]⟩,⟨[Byq,WM,_rH,_rJ,_rG,_rT,AYJ,Afa,_rR],[23334062500,0xd9e29e9cb419319c84128,0x1195d4f20f5817c8e3e8,0x52b1f1be043388c108be08,0x1746de1e7f70ea503e76c,0x49a0433a16babf444cd10,0x93ad818445c373f71,0x2336633aa75fc4463,0x1ed306a70fe7dc2bd9b7c]⟩,⟨[Ol,TJ,Ay4,WE,UF,(_t lA (_k 0))],[1,1,2,1,1,4]⟩,⟨[Ol,AmR,TJ,WE,_rL,Byt,AtS],[8,1,8,8,8,20,16]⟩,⟨[_r7,Me,KS,Ol,XA,Qi,(_l (_k 0) (_a (_s (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX)) OB) (_k 13))),Z8,Ss,NH,Nw,ME,_rY],[1,Qx,VN,1154776,_wp,1625,_wk,632272,929728,ZX,_wk,X8,_wy]⟩,⟨[_r7,Me,KS,Ol,AmR,XA,Qi,Z8,Wy,Nw,ME,_rQ,BGN],[2,26000,449342,_wX,192125,6482644,932978,_wE,_wK,PV,113582,_wU,8802940]⟩,⟨[Ol,vJ,BZI,WE,UF],[1,1,2,1,1]⟩,⟨[AmR,Tt,AZI,UF],[1,128,20,12]⟩,⟨[AmR,Tt,vJ,AcO,UF],[1,8,15,5,12]⟩,⟨[Ol,Nf,Tt,AX4,WE,UF],[1,1,8,2,1,1]⟩,⟨[Ol,AmR,Tt,vJ,ASC,WE,UF],[10,1,48,10,20,10,22]⟩,⟨[_r7,Me,KS,C8Y,Ol,Nf,_rX,Ss,lE,NH,ME],[48,624000,10784208,4566595,52337396,29325492,8386832,74976000,44422020,47020224,2725968]⟩,⟨[_r7,Me,KS,DHA,Ol,Nf,_rX,Ss,lE,NH,ME],[104,1352000,23365784,4566595,166674633,17872616,25782461,162448000,50581760,101877152,5906264]⟩,⟨[_r7,Me,KS,DHB,Ol,Nf,_rX,Ss,lE,NH,ME],[48,624000,10784208,913319,70603776,11059112,12953427,74976000,26155640,47020224,2725968]⟩,⟨[_r7,Me,KS,RY,Ol,Nf,Byr,Ss,lE,NH,ME,Rj],[1,Qx,VN,_wV,_wT,1266169,_wY,PV,_wZ,ZX,X8,2096708]⟩,⟨[_r7,Me,KS,Ol,Nf,Tt,_rX,_r6,NH,Wy,Nw,ME],[1,Qx,VN,_w0,2028489,_wM,_ww,_wq,116752,862836,_wq,X8]⟩,⟨[_r7,Me,KS,Ol,AmR,Nf,Tt,Byr,_r6,Wy,Nw,ME],[1,Qx,VN,335124,149339,2028489,_wM,88697,_wq,ZX,_wq,X8]⟩,⟨[_r7,Me,KS,Ol,AmR,Tt,vJ,Af0,NH,Wy,Nw,ME],[1,Qx,VN,_w0,394236,2268066,_wr,_wq,823388,156200,_wq,X8]⟩,⟨[_r7,Me,KS,Ol,Nf,Tt,_rX,Ss,_r1,NH,ME],[13,169000,_w2,19121856,8556797,16157690,_wm,_w8,vV,_w3,738283]⟩,⟨[_r7,Me,KS,Ol,AmR,Nf,Tt,Byr,_r1,NH,ME],[1,Qx,VN,533712,3736,2809489,7266466,234300,PV,ZX,X8]⟩,⟨[_r7,Me,KS,Ol,AmR,Nf,Tt,AWM,NH,ME],[1,Qx,VN,ZD,_wk,_w1,4767266,PV,ZX,X8]⟩]
private theorem _H8:FQ.AXm 1 _L8=true:=by decide+kernel
private theorem _c8 (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx _L8 i).rs:=FQ.AYZ e 1 _L8 _H8 i
private abbrev _L9:List FQ.C:=[⟨[_r7,Me,KS,BZH,Ol,Nf,_rX,Ss,lM,NH,ME],[13,169000,_w2,9133190,19121856,2234077,_wm,_w8,vV,_w3,738283]⟩,⟨[_r7,Me,KS,BPY,C8Y,Ol,Nf,_rX,lM,NH,ME],[3,39000,674013,3055398,699164,1616080,3742467,14944,4686000,2938764,170373]⟩,⟨[_r7,Me,KS,BPY,DHA,Ol,Nf,Ss,lM,NH,ME],[13,169000,_w2,51564922,_wm,30502752,2234077,_w8,vV,_w3,738283]⟩,⟨[_r7,Me,KS,BPY,DHB,Ol,Nf,Ss,lM,NH,ME],[5,65000,_wO,43178090,_wy,_wL,4750165,1487280,vV,_wP,_wQ]⟩,⟨[_r7,Me,KS,C8Y,Ol,Nf,_rX,Ss,lM,NH,ME],[48,624000,10784208,4566595,52337396,29325492,8386832,30553980,44422020,47020224,2725968]⟩,⟨[_r7,Me,KS,DHA,Ol,Nf,_rX,Ss,lM,NH,ME],[104,1352000,23365784,4566595,166674633,17872616,25782461,111866240,50581760,101877152,5906264]⟩,⟨[_r7,Me,KS,DHB,Ol,Nf,_rX,Ss,lM,NH,ME],[48,624000,10784208,913319,70603776,11059112,12953427,48820360,26155640,47020224,2725968]⟩,⟨[_r7,Me,KS,Ol,Nf,Tt,Byr,lM,NH,Wy,ME],[1,Qx,VN,518768,_w1,_wM,_ww,PV,964644,14944,X8]⟩,⟨[Yy,Me,KS,XA,Qi,Bdg,_rU,Z8,NH,Nw,ME,AuH,(_t ADV (_k 5)),qW],[1,Qx,VN,_wp,1156401,_wk,ZD,_wv,2450500,ZD,X8,_wD,_wv,_wX]⟩,⟨[Yy,Me,KS,XA,Qi,Yo,Z8,Nw,ME,AuH,B2J,BT2,B53,qW],[1,Qx,VN,4009822,1234989,ZX,3099000,1549500,X8,6198000,_wK,78588,vV,1537000]⟩,⟨[Yy,Me,KS,TJ,XA,AmQ,Yo,Ss,NH,ME,B2J,PG],[1,Qx,VN,_wr,_wp,_wk,_wk,PV,663452,X8,632272,ZD]⟩,⟨[Yy,Me,KS,XA,Qi,AmQ,Z8,NH,Nw,ME,AuH,B53,qW],[1,Qx,VN,2800478,1156401,151168,_wv,ZX,ZD,X8,_wD,3299360,_wX]⟩,⟨[Yy,Me,KS,TJ,XA,ZL,BnF,Ss,NH,ME],[1,Qx,VN,_wr,_wp,_wk,ZD,PV,ZX,X8]⟩,⟨[Yy,Me,KS,C8X,Ol,Qi,_rP,Ss,NH,_rL,ME,AUj,(_l (_k (-1)) A2W)],[1,Qx,VN,_wm,ZD,2214577,_wS,PV,ZX,_wV,X8,5058176,7587264]⟩,⟨[Yy,Me,KS,Ol,Qi,_rP,Ss,NH,_rL,ME,BGN,Ap0],[1,Qx,VN,ZD,2214577,_wS,PV,ZX,_wV,X8,_wm,5058176]⟩,⟨[Yy,Me,KS,Ol,TJ,XA,Ss,NH,ME,BMY],[1,Qx,VN,ZD,_wr,_wp,PV,ZX,X8,_wy]⟩,⟨[Yy,Me,KS,TJ,XA,ZL,Yo,_rE,Nw,ME,ATd,XV,_r2,AwN],[3,39000,674013,8783297,24046202,1561033,2938764,12252500,4412736,170373,24505000,4686000,8825472,5877528]⟩,⟨[Yy,Me,KS,Ol,Qi,_rU,_rP,NH,_rL,ME,Ap0,Abm,XV],[1,Qx,VN,ZD,6008209,_wm,vV,4773220,_wH,X8,12645440,7587264,PV]⟩,⟨[Yy,Me,KS,XA,Qi,ZL,Yo,Nw,ME,_rV,Aae,(_t OB (_k 5)),XV],[1,Qx,VN,_wp,1156401,_wk,ZX,ZD,X8,_wK,_wv,2450500,PV]⟩,⟨[Yy,Me,KS,Ol,Qi,Bys,_rP,NH,_rL,ME,AUj,XV],[1,Qx,VN,ZD,6008209,_wm,vV,ZX,_wH,X8,12645440,PV]⟩,⟨[Yy,Me,KS,TJ,XA,ZL,BnF,NH,ME,XV],[1,Qx,VN,_wr,_wp,_wk,ZD,ZX,X8,PV]⟩,⟨[Yy,Me,KS,Ol,TJ,XA,NH,ME,B98,XV],[1,Qx,VN,ZD,_wr,_wp,ZX,X8,_wy,PV]⟩,⟨[Yy,Me,KS,TJ,XA,_r3,ZL,Yo,Nw,ME,_rV,Aae,XV],[2,26000,449342,137698,2961468,612625,19647,_wK,491324,113582,_wI,982648,_wE]⟩,⟨[Yy,Me,KS,XA,Qi,Ss,NH,Nw,UF,ME,Asu,_rZ],[1,Qx,VN,4009822,1156401,PV,ZX,ZD,1058176,X8,_wv,vV]⟩,⟨[Yy,Me,KS,RY,Ol,Nf,Ss,NH,lE,WE,ME,Rj,AtS],[1,Qx,VN,_wH,5264544,2214577,PV,ZX,vV,_wm,X8,_w4,7587264]⟩,⟨[Yy,Me,KS,RY,Nf,Z8,NH,lE,Nw,ME,Rj,Aae,_rY,(_t OB (_k 4))],[1,Qx,VN,_wH,7479121,PV,ZX,vV,ZD,X8,_w4,_wX,_wE,5264544]⟩,⟨[Yy,Me,KS,Ol,Nf,QH,Yo,Z8,lE,WE,ME,AVa,_rY,_rV],[16,_ws,_wt,13549932,2488588,_wF,_wx,_wz,_w5,7286576,_wu,39565152,49984000,31346816]⟩,⟨[Yy,Me,KS,Ol,Nf,Ss,NH,lE,Nw,ME,AlV,_rZ],[1,Qx,VN,946735,2214577,PV,ZX,_w6,524177,X8,_wV,_wF]⟩,⟨[Yy,Me,KS,Nf,QH,_rX,Ss,NH,lE,Nw,ME,AWL],[112,1456000,25163152,120763544,28101187,2123476,174944000,109713856,103651380,52337396,6360592,104674792]⟩,⟨[Yy,Me,KS,RY,Ol,Nf,QH,_rP,Ss,NH,ME,Ap0,Rj],[1,Qx,VN,_wV,_wT,1266169,_wY,_wZ,PV,ZX,X8,3161360,2096708]⟩,⟨[Yy,Me,KS,RY,Ol,Nf,Axk,Yo,Z8,NH,Nw,ME,Rj,_rY,_rV],[1,Qx,VN,_wH,_w0,466489,_wk,167408,PV,812180,_wq,X8,_w4,_wE,334816]⟩,⟨[Yy,Me,KS,Ol,Nf,_r3,Yo,Z8,lE,WE,ME,AVa,_rY,_rV],[16,_ws,_wt,13549932,2488588,_wF,_wx,_wz,_w5,7286576,_wu,39565152,49984000,31346816]⟩]
private theorem _H9:FQ.AXm 0 _L9=true:=by decide+kernel
private theorem _c9 (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx _L9 i).rs:=FQ.AYZ e 0 _L9 _H9 i
private abbrev DGq:List FQ.C:=[⟨[Yy,Me,KS,vJ,_r3,Yo,_rE,Ss,ME,ATd,BkY,B2F,_rV],[1,Qx,VN,1346351,367728,ZX,1031840,PV,X8,2063680,3131678,1110428,_wK]⟩,⟨[Yy,Me,KS,RY,Ol,Nf,_r3,Ss,NH,lE,ME,BPX],[1,Qx,VN,_wV,_wT,1266169,_wY,PV,ZX,_wZ,X8,2096708]⟩,⟨[Yy,Me,KS,RY,Ol,Nf,_r3,_rP,Ss,NH,ME,Ap0,Rj],[1,Qx,VN,_wV,_wT,1266169,_wY,_wZ,PV,ZX,X8,3161360,2096708]⟩,⟨[Yy,Me,KS,RY,Ol,Nf,_rX,NH,_r6,Nw,ME,Rj,AYK],[7,91000,1572697,14031950,4829384,14199423,_wS,6857116,5467000,5467000,397537,28063900,17256720]⟩,⟨[Yy,Me,KS,RY,Nf,ZL,NH,_r6,Nw,ME,Rj,AYK,(_t Xr (_k 2))],[1,Qx,VN,4402914,4098225,_wk,ZX,ZD,ZD,X8,8805828,_wv,_wX]⟩,⟨[Yy,Me,KS,Ol,Nf,ZL,_r6,Wy,Nw,UF,ME,Adn],[4,_wA,_wB,2759648,8113956,442911,_wE,_wI,_wE,2654712,_wC,_w7]⟩,⟨[Yy,Me,KS,RY,Ol,vJ,ZL,NH,Af0,Nw,ME,Asu,Rj],[1,Qx,VN,2268066,533712,158311,394236,ZX,_wq,937200,X8,312400,4536132]⟩,⟨[Yy,Me,KS,RY,Ol,Nf,_rX,Ss,NH,_r1,ME,Rj],[13,169000,_w2,16157690,19121856,8556797,_wm,_w8,_w3,vV,738283,32315380]⟩,⟨[Yy,Me,KS,RY,Ol,Nf,_r3,AmQ,NH,_r1,ME,Rj],[3,39000,674013,21799398,1616080,8428467,699164,14944,2938764,4686000,170373,43598796]⟩,⟨[Yy,Me,KS,RY,Ol,Nf,_r3,ZL,NH,_r1,ME,Rj],[1,Qx,VN,7266466,533712,2809489,234300,3736,ZX,PV,X8,14532932]⟩,⟨[Yy,Me,KS,RY,Ol,Nf,ZL,NH,AWM,ME,Rj],[1,Qx,VN,4767266,ZD,_w1,_wk,ZX,PV,X8,9534532]⟩,⟨[Yy,Me,KS,RY,Ol,Nf,_rX,NH,lM,ME,Rj,BCz],[1,Qx,VN,_wM,ZD,_w1,937200,ZX,PV,X8,2036932,2796656]⟩,⟨[Yy,Me,KS,RY,Ol,Nf,NH,lM,WE,ME,Rj,BMY,AtS],[1,Qx,VN,_wM,2408112,310289,ZX,PV,937200,X8,2036932,952144,1874400]⟩,⟨[Yy,Me,KS,RY,Nf,_rX,_rU,NH,lM,Nw,ME,Rj,Abm,Aae],[1,Qx,VN,_wM,2718401,_ww,2170076,3149664,PV,ZD,X8,2036932,4340152,_wv]⟩,⟨[Yy,Me,KS,RY,vJ,QH,_rX,Ss,NH,ME,Rj,AVN],[1,Qx,VN,141346,_wr,367728,151168,PV,ZX,X8,282692,4055200]⟩,⟨[Yy,Me,KS,Ol,Nf,_rX,Yo,NH,lM,ME,_rV,_rZ],[4,_wA,_wB,_wD,4989956,442911,767975,3150377,_wU,_wC,1535950,_w7]⟩,⟨[Yy,Me,KS,RY,Ol,Nf,Ay5,Ss,NH,lM,ME,Rj],[13,169000,_w2,51564922,30502752,2234077,_wm,_w8,_w3,vV,738283,103129844]⟩,⟨[Yy,Me,KS,RY,Ol,Nf,Axk,Ss,NH,lM,ME,Rj],[5,65000,_wO,43178090,_wL,4750165,_wy,1487280,_wP,vV,_wQ,86356180]⟩,⟨[Yy,Me,KS,RY,Ol,Nf,ZL,lM,Wy,ME,Rj,BLO],[1,Qx,VN,_wM,ZD,_w1,_ww,PV,ZX,X8,2036932,1916788]⟩,⟨[Yy,Me,KS,RY,Ol,Nf,_r3,Yo,lM,ME,(_t OB (_k 3)),Rj,AwN],[1,Qx,VN,_wM,518768,_w1,_ww,ZX,PV,X8,964644,2036932,_wK]⟩,⟨[Yy,Me,KS,RY,Ol,Nf,_r3,Yo,lM,WE,ME,_rV,AVa,Rj],[1,Qx,VN,_wM,1483412,282845,_ww,ZX,PV,964644,X8,_wK,1929288,2036932]⟩,⟨[Yy,Me,KS,Nf,_r3,Ss,NH,lM,Nw,ME,AlV,BT2],[16,_ws,_wt,18161996,_wF,_w7,_wx,_w5,8386832,_wu,16773664,2123476]⟩,⟨[Yy,Me,KS,RY,Nf,ZL,_rU,NH,lM,ME,Rj,PG,Bh7],[1,Qx,VN,_wM,_w1,_ww,937200,1916788,PV,X8,2036932,ZD,1874400]⟩,⟨[Yy,Me,KS,RY,Nf,_r3,Yo,NH,lM,ME,Rj,PG,AwN],[1,Qx,VN,_wM,_w1,_ww,14944,964644,PV,X8,2036932,518768,29888]⟩,⟨[Yy,Me,KS,AT6,Nf,AT5,Tt,Ss,NH,lE,ME],[1,Qx,VN,193560,2137009,ZD,2441698,PV,ZX,2451520,X8]⟩,⟨[Yy,Me,KS,RY,AT6,Nf,AT5,_r6,Wy,Nw,UF,ME,Rj],[1,Qx,VN,_wM,_ww,2028489,_w0,_wq,ZX,_wq,335124,X8,2036932]⟩,⟨[Yy,Me,KS,AT6,Tt,vJ,AT5,NH,Af0,Nw,UF,ME],[1,Qx,VN,394236,2268066,_wr,_w0,ZX,_wq,_wq,846112,X8]⟩,⟨[Yy,Me,KS,AT6,Nf,AT5,Tt,NH,_r1,UF,ME],[1,Qx,VN,_ww,2809489,ZD,7266466,ZX,PV,533712,X8]⟩,⟨[Yy,Me,KS,AT6,Nf,AT5,Tt,NH,AWM,UF,ME],[1,Qx,VN,_wk,_w1,ZD,4767266,ZX,PV,ZD,X8]⟩,⟨[Yy,Me,KS,AT6,Nf,AT5,Tt,NH,lM,UF,ME],[1,Qx,VN,_ww,_w1,ZD,_wM,ZX,PV,533712,X8]⟩,⟨[PG,TJ,AXd,WE,BGL],[1,1,1,1,2]⟩,⟨[Abn,Me,KS,AYI,XA,Qi,BHM,Ss,NH,Nw,ME,_r2],[1,Qx,VN,_wk,_wp,1156401,ZD,PV,ZX,ZD,X8,_wv]⟩]
private theorem FNU:FQ.AXm 0 DGq=true:=by decide+kernel
private theorem AUM (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx DGq i).rs:=FQ.AYZ e 0 DGq FNU i
private abbrev DGr:List FQ.C:=[⟨[RY,AYI,AXd,AZI,Rj],[128,1,12,20,256]⟩,⟨[AYI,Tt,vJ,AXd,AcO],[1,8,15,12,5]⟩,⟨[RY,AYI,AXd,ASC,_r2,Rj],[48,1,12,20,20,96]⟩,⟨[Abn,Me,KS,RY,PG,Nf,BHM,Ss,lE,NH,ME,Rj],[1,Qx,VN,_wH,ZD,6008209,_wm,PV,vV,ZX,X8,_w4]⟩,⟨[RY,AYI,BHM,Rj,(_t OK (_k 2))],[8,1,8,16,20]⟩,⟨[Abn,Me,KS,PG,AYI,Nf,AXd,_r6,NH,Nw,ME,(_l (_k 2) OK)],[4,_wA,_wB,2759648,442911,8113956,6573064,_wE,_wI,_wE,_wC,_w7]⟩,⟨[Abn,Me,KS,RY,_rP,PG,Nf,BHM,Ss,NH,ME,Rj,BgB],[1,Qx,VN,_wH,vV,ZD,6008209,_wm,PV,ZX,X8,_w4,12645440]⟩,⟨[vJ,AXd,WE,(_l (_k 1) QN),AtS],[1,1,1,1,2]⟩,⟨[Abn,Me,KS,(_l (_k 0) (_s (_m 2 AKP) (_s (_a (_a OB Os) OK) (_m 2 OX)))),AYI,Nf,AXd,_r6,NH,Nw,ME,Aae,_r5],[16,_ws,_wt,_w7,_wF,33309756,5069004,12496000,_wx,_wN,_wu,22077184,20369320]⟩,⟨[Abn,Me,KS,RY,_rP,Nf,BHM,Ss,NH,Nw,ME,Rj,Aae,BgB],[1,Qx,VN,_wH,vV,7479121,5264544,PV,ZX,ZD,X8,_w4,_wv,12645440]⟩,⟨[Abn,Me,KS,PG,AYI,Tt,vJ,AXd,Af0,NH,Nw,ME],[1,Qx,VN,_w0,394236,2268066,_wr,156200,_wq,ZX,_wq,X8]⟩,⟨[Abn,Me,KS,RY,PG,AYI,Nf,BHM,_r1,NH,ME,Rj],[1,Qx,VN,7266466,ZD,_ww,2809489,937200,PV,ZX,X8,14532932]⟩,⟨[Abn,Me,KS,RY,PG,AYI,Nf,AWM,NH,ME,Rj],[1,Qx,VN,4767266,ZD,_wk,_w1,PV,ZX,X8,9534532]⟩,⟨[Abn,Me,KS,PG,AYI,Nf,AXd,lM,NH,ME,(_l (_k 2) OK)],[4,_wA,_wB,_wD,442911,4989956,325064,_wU,_wI,_wC,_w7]⟩,⟨[TJ,_rK,_rE,UF,ATd,(_t OX (_k 1))],[20,1,20,12,40,32]⟩,⟨[XA,Af2],[1,1]⟩,⟨[PG,TJ,BZI,WE,UF],[1,1,2,1,1]⟩,⟨[Oi,Me,KS,Qi,_rK,Z8,AZI,Wy,Nw,ME,qW,_rQ,Af2],[3,39000,674013,3469203,1561033,8825472,12252500,2938764,4412736,170373,4139472,17650944,73973798]⟩,⟨[Oi,Me,KS,TJ,_rK,Z8,AcO,Wy,Nw,ME,qW,_rQ,Af2],[3,39000,674013,5720172,1561033,8825472,3063125,2938764,4412736,170373,4139472,17650944,458798]⟩,⟨[Qi,Z8,AX4,qW,_rQ,Af2],[1,1,1,1,2,4]⟩,⟨[Oi,Me,KS,Qi,_rK,Z8,ASC,Wy,Nw,ME,qW,_rQ,Af2],[3,39000,674013,3469203,1561033,21077972,12252500,2938764,4412736,170373,16391972,42155944,24963798]⟩,⟨[AMM,BSY,Af2],[1,2,1]⟩,⟨[RY,Qi,Aqf,lE,Rj,BMX],[8,14,3,5,16,13]⟩,⟨[Oi,Me,KS,PG,Qi,AS8,Ss,NH,lE,ME,Af2],[13,169000,_w2,30502752,13614973,_wm,20306000,_w3,vV,738283,51564922]⟩,⟨[Oi,Me,KS,PG,Qi,AX5,Ss,NH,lE,ME,Af2],[5,65000,_wO,_wL,11072885,_wy,7810000,_wP,vV,_wQ,43178090]⟩,⟨[AMM,Af2,BSY],[1,1,2]⟩,⟨[Oi,Me,KS,RY,Qi,Amu,Ss,NH,lE,ME,BMX,Rj],[1,Qx,VN,2441698,2137009,367728,PV,ZX,2451520,X8,696672,4883396]⟩,⟨[Oi,Me,KS,Qi,_rK,Z8,_r6,Wy,Nw,ME,qW,_rQ,Af2],[9,117000,2022039,34912609,1619974,1971416,12252500,8816292,13238208,511119,12418416,3942832,25881394]⟩,⟨[Oi,Me,KS,TJ,_rK,NH,Af0,Wy,Nw,ME,qW,Af2],[5,65000,_wO,1572555,2316136,3427028,_wL,ZD,_wL,_wQ,6899120,27898218]⟩,⟨[Qi,_rE,_r1,qW,ATd,Af2],[1,1,1,1,2,4]⟩,⟨[Qi,AWM,qW,Af2],[1,1,1,4]⟩,⟨[_rE,lM,qW,ATd],[1,1,1,2]⟩]
private theorem FNV:FQ.AXm 0 DGr=true:=by decide+kernel
private theorem AOc (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx DGr i).rs:=FQ.AYZ e 0 DGr FNV i
private abbrev DGs:List FQ.C:=[⟨[TJ,XA,_rK,_rE,UF,ATd],[20,32,1,20,12,40]⟩,⟨[TJ,_rK,_rE,XA,UF,ATd],[20,1,20,32,12,40]⟩,⟨[Oi,Me,KS,PG,TJ,Z8,Ss,NH,AZI,Nw,ME,_rQ,_r8],[16,_ws,_wt,21313491,2811075,4442202,20549798,_wx,3701835,2221101,_wu,8884404,20973071]⟩,⟨[Oi,Me,KS,TJ,Z8,NH,AcO,Wy,Nw,ME,qW,_rQ,_r8],[4,_wA,_wB,6479901,11767296,917596,3701835,3000756,_wD,_wC,5519296,_wN,8019644]⟩,⟨[Oi,Me,KS,PG,Qi,Z8,Ss,NH,AX4,ME,_rQ,_r8],[2,26000,449342,_wv,111345,_wR,2383633,_wK,_wR,113582,_wp,_wS]⟩,⟨[Oi,Me,KS,PG,Qi,Z8,Ss,NH,ASC,Nw,ME,_rQ,_r8],[2,26000,449342,2201457,111345,2714679,409321,_wK,1233945,_wR,113582,5429358,2775877]⟩,⟨[AMM,TJ,_rK,_rE,UF,ATd,BSY],[32,20,1,20,12,40,64]⟩,⟨[Oi,Me,KS,RY,PG,Qi,_rU,Ss,NH,lE,ME,Abm,Rj],[1,Qx,VN,_wH,ZD,6008209,_wm,PV,4773220,vV,X8,7587264,_w4]⟩,⟨[Oi,Me,KS,RY,PG,Qi,Yo,Ss,lE,WE,ME,_rV,Rj,AVa],[1,Qx,VN,_wH,6244132,1234989,ZX,PV,vV,4773220,X8,_wK,_w4,9546440]⟩,⟨[Oi,Me,KS,RY,Qi,Ajq,Ss,NH,lE,Nw,ME,Rj,AlV],[5,65000,_wO,1061738,543797,1316136,7810000,_wP,5290880,2090016,_wQ,2123476,4180032]⟩,⟨[Oi,Me,KS,RY,PG,Qi,AS8,Ss,NH,lE,ME,Rj],[13,169000,_w2,51564922,30502752,13614973,_wm,20306000,_w3,vV,738283,103129844]⟩,⟨[Oi,Me,KS,RY,PG,Qi,AX5,Ss,NH,lE,ME,Rj],[5,65000,_wO,43178090,_wL,11072885,_wy,7810000,_wP,vV,_wQ,86356180]⟩,⟨[Oi,Me,KS,PG,Qi,Z8,NH,_r6,Nw,ME,qW,_rQ,_r8],[8,104000,1797368,5103993,11550885,5922936,7836704,3701835,6663303,454328,830606,11845872,_wH]⟩,⟨[Oi,Me,KS,PG,TJ,Z8,Ss,NH,Af0,Nw,ME,_rQ,_r8],[4,_wA,_wB,4402914,1011255,493578,3286532,_wI,1233945,_wp,_wC,987156,5551754]⟩,⟨[Oi,Me,KS,Qi,_rE,Z8,NH,_r1,Nw,ME,qW,_rQ,ATd,_r8],[2,26000,449342,111345,7604623,_wD,_wK,2701583,_wv,113582,5461231,11767296,15209246,3509696]⟩,⟨[Oi,Me,KS,Qi,_rE,Z8,NH,AWM,Nw,ME,qW,_rQ,ATd,_r8],[2,26000,449342,111345,4903040,_wD,_wK,2701583,_wv,113582,5461231,11767296,9806080,3509696]⟩,⟨[Oi,Me,KS,PG,Nf,_rP,Ss,NH,WE,_rL,ME,Ap0,AtS],[1,Qx,VN,5264544,2214577,vV,PV,ZX,_wm,_wH,X8,12645440,7587264]⟩,⟨[Oi,Me,KS,_rK,Ajq,_rP,Z8,Ss,NH,Nw,UF,ME,Ap0,_rY],[32,416000,7189472,308179,8327439,29614680,27518856,22465144,31346816,13759428,1781520,1817312,59229360,55037712]⟩,⟨[_rK,BCz],[1,4]⟩,⟨[_rK,_rL,(_t OB (_k 6)),Byt],[1,8,8,20]⟩,⟨[PG,AS8,_rL,(_l (_k 6) OB),(_t (_s (_a (_a OB Os) OK) (_m 2 OX)) (_k 5)),BMX],[15,5,56,14,15,17]⟩,⟨[PG,AS8,_rE,_rL,(_l (_k 6) OB),(_t AKP (_k 3)),BMX],[15,5,15,56,14,30,17]⟩,⟨[PG,Nf,AS8,_rP,_rL,(_l (_k 3) AKP),BMX],[9,14,3,5,56,10,13]⟩,⟨[Oi,Me,KS,Nf,AS8,Z8,NH,Nw,ME,qW,BMX,_rY,BGN],[7,91000,1572697,16949745,1475823,29447706,6857116,14723853,397537,18513706,3675499,58895412,33120075]⟩,⟨[Oi,Me,KS,PG,Nf,AX5,Z8,NH,Nw,_rL,ME,qW,_rY],[1,Qx,VN,_wT,2214577,_wk,1896816,ZX,948408,_wH,X8,334816,_wm]⟩,⟨[_rL,_r8,AVN,(_t OB (_k 4))],[2,1,5,2]⟩,⟨[Oi,Me,KS,PG,TJ,Yo,Ss,WE,ME,_r8,AVN,_rV,AVa],[1,Qx,VN,3931234,2774833,ZX,PV,2460322,X8,_w6,3701835,_wK,4920644]⟩,⟨[Oi,Me,KS,PG,XA,_rU,Ss,NH,Nw,ME,_r8,AlV,(_t ADV (_k 3))],[1,Qx,VN,1156401,_wp,_wr,PV,1294099,_wr,X8,_wy,629022,629022]⟩,⟨[Oi,Me,KS,Qi,_rU,_rP,Ss,NH,Nw,ME,Ap0,_r8,AlV,(_t ADV (_k 3))],[4,_wA,_wB,8327439,8104749,3701835,_wU,12023101,_wD,_wC,7403670,_wF,11767296,16209498]⟩,⟨[Oi,Me,KS,TJ,Yo,Ajq,Ss,WE,ME,BPW,AVN,B2F,(_l (_k 3) ADV)],[4,_wA,_wB,11413684,_wI,_w6,_wU,2135996,_wC,4271992,_w5,314352,7836704]⟩,⟨[Oi,Me,KS,PG,TJ,Yo,AS8,Ss,WE,ME,BPW,_r8,(_l (_k 3) ADV)],[8,104000,1797368,21084734,7391324,7836704,_wR,12496000,7096337,454328,14192674,7154884,_wx]⟩,⟨[Oi,Me,KS,PG,TJ,Yo,AX5,Ss,WE,ME,BPW,_r8,(_l (_k 3) ADV)],[16,_ws,_wt,36986899,14782648,_wx,_wR,_wz,13452307,_wu,26904614,_w4,31346816]⟩]
private theorem FNW:FQ.AXm 0 DGs=true:=by decide+kernel
private theorem ASA (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx DGs i).rs:=FQ.AYZ e 0 DGs FNW i
private abbrev DGt:List FQ.C:=[⟨[Oi,Me,KS,PG,XA,_rU,Ss,NH,Nw,ME,AWL,BPV,_r8],[1,Qx,VN,1156401,_wp,_wr,PV,1294099,_wr,X8,629022,629022,_wy]⟩,⟨[Oi,Me,KS,Qi,_rU,AS8,Ss,NH,Nw,ME,AWL,BPV,_r8],[8,104000,1797368,13693410,13248030,_wR,12496000,21084734,13988397,454328,27976794,26496060,7154884]⟩,⟨[Oi,Me,KS,Qi,_rU,AX5,Ss,NH,Nw,ME,AWL,BPV,_r8],[16,_ws,_wt,22204251,21313491,_wR,_wz,36986899,_wN,_wu,47069184,42626982,_w4]⟩,⟨[Oi,Me,KS,PG,XA,Aqf,Yo,Ss,NH,ME,BKB,_r8],[1,Qx,VN,ZD,_wp,104837,104837,PV,874751,X8,209674,845196]⟩,⟨[Oi,Me,KS,PG,Qi,Aqf,Yo,AS8,Ss,NH,ME,BKB],[8,104000,1797368,13988397,5071176,1788721,_wS,_wR,12496000,5307616,454328,5058176]⟩,⟨[Oi,Me,KS,PG,Qi,Aqf,Yo,AX5,Ss,NH,ME,BKB],[16,_ws,_wt,_wN,11623086,_wF,6538910,_wR,_wz,9134498,_wu,13077820]⟩,⟨[Oi,Me,KS,PG,Nf,_rP,Ss,NH,_rL,ME,Ap0,_rZ],[1,Qx,VN,ZD,2214577,_wS,PV,ZX,_wV,X8,5058176,_wm]⟩,⟨[yX,Tt,AZI,UF],[1,128,20,12]⟩,⟨[yX,TJ,Tt,AcO,UF],[1,15,8,5,12]⟩,⟨[PG,Nf,Tt,AX4,WE,UF],[1,1,8,2,1,1]⟩,⟨[yX,Tt,Z8,ASC,UF,qW,_rQ],[1,48,20,20,12,20,40]⟩,⟨[Oi,Me,KS,RY,PG,Qi,Ay4,Ss,NH,lE,WE,ME,Rj,AZH],[1,Qx,VN,_wH,5264544,2214577,7587264,PV,ZX,vV,_wm,X8,_w4,15174528]⟩,⟨[Oi,Me,KS,RY,Qi,Ajq,Z8,Ss,NH,lE,Nw,ME,Rj,_rY],[5,65000,_wO,1061738,543797,1316136,4180032,3629968,_wP,5290880,2090016,_wQ,2123476,8360064]⟩,⟨[Oi,Me,KS,RY,Qi,Amu,Z8,Ss,NH,lE,Nw,ME,Rj,_rY],[5,65000,_wO,1061738,5808341,1316136,4180032,3629968,_wP,5290880,2090016,_wQ,2123476,8360064]⟩,⟨[Oi,Me,KS,yX,Qi,Tt,NH,_r6,Nw,UF,ME,qW],[5,65000,_wO,845224,20491125,16130922,_wP,_wL,_wL,_wD,_wQ,6899120]⟩,⟨[Oi,Me,KS,yX,TJ,Tt,NH,Af0,Nw,UF,ME,qW],[5,65000,_wO,2316136,1572555,27898218,_wP,_wL,_wL,ZD,_wQ,6899120]⟩,⟨[Oi,Me,KS,PG,Qi,Tt,Ajq,NH,_r1,ME,qW],[1,Qx,VN,_wT,1898441,7371074,_wY,ZX,_wZ,X8,18680]⟩,⟨[Oi,Me,KS,PG,Qi,Tt,AS8,Ss,NH,_r1,ME],[13,169000,_w2,30502752,19937693,76855802,_wm,_w8,_w3,vV,738283]⟩,⟨[Oi,Me,KS,PG,Qi,Tt,AX5,Ss,NH,_r1,ME],[5,65000,_wO,_wL,17395605,68468970,_wy,1487280,_wP,vV,_wQ]⟩,⟨[Nf,Tt,AWM,qW],[1,4,1,1]⟩,⟨[Oi,Me,KS,PG,Qi,Tt,Ajq,NH,lM,ME,qW],[1,Qx,VN,_wT,317761,_wV,_wY,ZX,_wZ,X8,18680]⟩,⟨[Oi,Me,KS,PG,Qi,Tt,AS8,Ss,NH,lM,ME],[13,169000,_w2,30502752,13614973,51564922,_wm,_w8,_w3,vV,738283]⟩,⟨[Oi,Me,KS,PG,Qi,Tt,AX5,Ss,NH,lM,ME],[5,65000,_wO,_wL,11072885,43178090,_wy,1487280,_wP,vV,_wQ]⟩,⟨[Oi,Me,KS,yX,Nf,XA,_r9,Z8,Wy,Nw,ME,qW,_rQ],[1,Qx,VN,_wk,1156401,_wp,2450500,_wv,ZX,ZD,X8,_wX,_wD]⟩,⟨[Oi,Me,KS,yX,Qi,_r9,Z8,XA,Wy,Nw,ME,qW,_rQ],[1,Qx,VN,_wk,1156401,2450500,_wv,_wp,ZX,ZD,X8,_wX,_wD]⟩,⟨[Oi,Me,KS,yX,Qi,_r9,Z8,AZI,Wy,Nw,ME,qW,_rQ],[64,832000,14378944,20973071,74009664,147947596,188276736,_w5,62693632,94138368,3634624,88308736,376553472]⟩,⟨[Oi,Me,KS,yX,TJ,_r9,Z8,AcO,Wy,Nw,ME,qW,_rQ],[4,_wA,_wB,_w6,6479901,917596,11767296,3701835,_wI,_wD,_wC,5519296,_wN]⟩,⟨[Oi,Me,KS,yX,Qi,_r9,Z8,AX4,Wy,Nw,ME,qW,_rQ],[2,26000,449342,632272,3053169,4901000,6624015,_wR,_wK,_wv,113582,3500015,13248030]⟩,⟨[Oi,Me,KS,yX,Qi,_r9,Z8,ASC,Wy,Nw,ME,qW,_rQ],[8,104000,1797368,2775877,9251208,16642532,28470372,4935780,7836704,11767296,454328,15974372,56940744]⟩,⟨[Oi,Me,KS,yX,Qi,_r9,Z8,lE,Wy,Nw,ME,qW,_rQ],[16,_ws,_wt,_wF,33309756,48092404,47069184,_w5,_wx,_wN,_wu,22077184,94138368]⟩,⟨[Oi,Me,KS,yX,Qi,_r9,Z8,_r6,Wy,Nw,ME,qW,_rQ],[16,_ws,_wt,_wF,33309756,25881394,32261844,7403670,_wx,_wN,_wu,22077184,64523688]⟩,⟨[Oi,Me,KS,yX,Qi,_r9,Z8,Af0,Wy,Nw,ME,qW,_rQ],[8,104000,1797368,2775877,6783318,16642532,18598812,2467890,7836704,11767296,454328,11038592,37197624]⟩]
private theorem FNX:FQ.AXm 0 DGt=true:=by decide+kernel
private theorem AQJ (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx DGt i).rs:=FQ.AYZ e 0 DGt FNX i
private abbrev DGu:List FQ.C:=[⟨[Oi,Me,KS,yX,Qi,_r9,Z8,_r1,Wy,Nw,ME,qW,_rQ],[56,728000,12581576,16963249,94373136,146112404,164742144,_w5,54856928,82371072,3180296,92077484,329484288]⟩,⟨[Oi,Me,KS,yX,Qi,_r9,Z8,AWM,Wy,Nw,ME,qW,_rQ],[2,26000,449342,632272,3053169,4901000,_wD,_wR,_wK,_wv,113582,3500015,11767296]⟩,⟨[Oi,Me,KS,yX,Qi,_r9,Z8,lM,Wy,Nw,ME,qW,_rQ],[16,_ws,_wt,_wF,33309756,48092404,47069184,_w5,_wx,_wN,_wu,36884524,94138368]⟩,⟨[Oi,Me,KS,PG,TJ,_rK,XA,Wy,ME,XV,BLO],[1,Qx,VN,ZD,_wr,_wk,_wp,ZX,X8,PV,ZX]⟩,⟨[TJ,_rK,_rE,AZI,UF,_r5],[16,1,16,4,12,32]⟩,⟨[TJ,_rK,_rE,AcO,UF,_r5],[16,1,4,4,12,8]⟩,⟨[PG,TJ,_rK,_rE,AX4,WE,UF,_r5],[4,16,1,20,8,4,16,40]⟩,⟨[PG,TJ,_rK,_rE,ASC,WE,UF,_r5],[4,16,1,12,8,4,16,24]⟩,⟨[lE,DRs],[1,1]⟩,⟨[Oi,Me,KS,PG,TJ,XA,_rK,Wy,ME,XV,BLO],[1,Qx,VN,ZD,_wr,_wp,_wk,ZX,X8,PV,ZX]⟩,⟨[Oi,Me,KS,PG,TJ,_rK,_rE,Af0,Wy,Nw,UF,ME,_r5],[16,_ws,_wt,11038592,27712836,7441809,22680660,12496000,_wx,12496000,434188,_wu,45361320]⟩,⟨[Oi,Me,KS,PG,TJ,_rK,_rE,_r1,Wy,UF,ME,_r5],[16,_ws,_wt,_wN,27712836,7441809,72664660,_wz,_wx,12930188,_wu,145329320]⟩,⟨[Oi,Me,KS,PG,TJ,_rK,_rE,AWM,Wy,UF,ME,_r5],[16,_ws,_wt,_wN,27712836,7441809,47672660,_wz,_wx,12930188,_wu,95345320]⟩,⟨[Oi,Me,KS,PG,Nf,_rK,_rE,lM,Wy,ME,BLO,_r5],[16,_ws,_wt,_wN,9775164,_wF,_w7,_wz,_wx,_wu,24557812,20369320]⟩,⟨[_rP,DRs,BgB],[1,1,2]⟩,⟨[Oi,Me,KS,PG,Qi,_rK,Wy,ME,XV,BLO,lE],[16,_ws,_wt,_wN,9775164,_wF,_wx,_wu,_wz,24557812,_w5]⟩,⟨[PG,TJ,WE,AeB,BGL],[1,1,1,1,2]⟩,⟨[Oi,Me,KS,PG,TJ,XA,_rK,ME,XV,Bh6],[1,Qx,VN,ZD,_wr,_wp,_wk,X8,PV,ZX]⟩,⟨[Oi,Me,KS,PG,TJ,Aqf,Ajq,ME,XV,AVN,Bh6],[12,156000,2696052,1978844,13156108,2096708,3918025,681492,18744000,44422020,11755056]⟩,⟨[Oi,Me,KS,PG,Qi,Aqf,AS8,ME,XV,AVN,Bh6],[56,728000,12581576,94125147,43085496,16314679,3918025,3180296,87472000,50581760,54856928]⟩,⟨[Oi,Me,KS,PG,Qi,Aqf,AX5,ME,XV,AVN,Bh6],[24,312000,5392104,35301888,20704084,8111441,783605,1362984,37488000,26155640,23510112]⟩,⟨[PG,TJ,_rK,WE,_rL,AVN,AtS],[8,8,1,8,8,20,16]⟩,⟨[Oi,Me,KS,PG,Aqf,AS8,NH,Nw,ME,XV,(_t Os (_k 1)),Aae],[8,104000,1797368,11459309,1788721,_wR,7836704,_wS,454328,12496000,7600264,5058176]⟩,⟨[Oi,Me,KS,PG,Aqf,AX5,NH,Nw,ME,XV,(_t Os (_k 1)),Aae],[16,_ws,_wt,16995682,_wF,_wR,_wx,6538910,_wu,_wz,18161996,13077820]⟩,⟨[PG,_rK,Ay4,WE,_rL,AVN,BD5,AZH],[8,1,16,8,8,20,8,32]⟩,⟨[XA,_rK,_rE,(_t AKP (_k 2)),AVN,BD5],[8,1,8,16,12,8]⟩,⟨[Qi,BD5],[1,1]⟩,⟨[Nf,Aqf,_rP,_rL,AUj,BCz],[14,3,5,8,10,13]⟩,⟨[Oi,Me,KS,PG,XA,NH,ME,XV,BMY,BD5],[1,Qx,VN,ZD,_wp,ZX,X8,PV,_wy,_wr]⟩,⟨[Oi,Me,KS,PG,TJ,NH,XA,ME,XV,AeB,_rZ],[1,Qx,VN,ZD,_wr,ZX,4009822,X8,PV,_wS,vV]⟩,⟨[Oi,Me,KS,PG,NH,AZI,Nw,ME,XV,AeB,_r2,_rZ],[3,39000,674013,3469203,2938764,_w6,943533,170373,4686000,8648642,1887066,20973071]⟩,⟨[TJ,AcO,AeB,_rZ],[3,1,4,4]⟩]
private theorem FNY:FQ.AXm 0 DGu=true:=by decide+kernel
private theorem APV (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx DGu i).rs:=FQ.AYZ e 0 DGu FNY i
private abbrev DGv:List FQ.C:=[⟨[Oi,Me,KS,PG,Nf,NH,AX4,WE,ME,XV,AeB,_rZ],[4,_wA,_wB,7888559,746867,_wI,4009822,_w6,_wC,_wU,12121263,25290880]⟩,⟨[Oi,Me,KS,PG,NH,ASC,Nw,ME,XV,AeB,_r2,_rZ],[1,Qx,VN,1156401,ZX,_w6,_wr,X8,PV,4219488,2633933,8327631]⟩,⟨[Oi,Me,KS,PG,TJ,XA,NH,ME,XV,AeB,_rZ],[1,Qx,VN,ZD,_wr,4009822,ZX,X8,PV,_wS,vV]⟩,⟨[Oi,Me,KS,PG,Qi,NH,lE,Nw,ME,XV,_r2,_rZ],[1,Qx,VN,946735,2214577,ZX,_w6,524177,X8,PV,_wV,_wF]⟩,⟨[Oi,Me,KS,Qi,NH,_r6,Nw,ME,AeB,_r2,_rZ,BMY],[1,Qx,VN,2718401,ZX,_wq,ZD,X8,953354,_wX,2546165,442911]⟩,⟨[Oi,Me,KS,PG,_rK,NH,Af0,Nw,ME,AeB,_r2,_rZ],[4,_wA,_wB,1501604,442911,_wI,_wE,4382044,_wC,8439020,2516088,22680660]⟩,⟨[Oi,Me,KS,Qi,NH,_r1,Nw,ME,XV,AeB,_r2,_rZ],[3,39000,674013,7479025,2938764,_w6,4412736,170373,2681089,1169617,8825472,16963249]⟩,⟨[Oi,Me,KS,Qi,NH,AWM,Nw,ME,XV,AeB,_r2,_rZ],[2,26000,449342,4317713,_wK,_w6,_wv,113582,1119089,2116352,_wD,12645440]⟩,⟨[Oi,Me,KS,PG,Qi,Ajq,NH,lM,Nw,ME,_r2,_rZ],[4,_wA,_wB,2015296,5315020,442911,_wI,_wU,2096708,_wC,4193416,_w7]⟩,⟨[Oi,Me,KS,PG,Qi,AS8,NH,lM,Nw,ME,_r2,_rZ],[4,_wA,_wB,3491666,8267760,147637,_wI,_wU,2834893,_wC,5669786,16090140]⟩,⟨[Oi,Me,KS,PG,Qi,AX5,NH,lM,Nw,ME,_r2,_rZ],[20,260000,4493420,12291035,44291540,442911,19591760,31240000,17127205,1135820,34254410,86356180]⟩,⟨[PG,yX,TJ,Tt,ASC,WE,UF],[10,1,10,48,20,10,22]⟩,⟨[Oi,Me,KS,PG,Qi,Tt,Ajq,NH,lE,ME,XV],[1,Qx,VN,_wT,317761,_wV,_wY,ZX,_wZ,X8,PV]⟩,⟨[Oi,Me,KS,PG,Qi,Tt,AS8,NH,lE,ME,XV],[13,169000,_w2,30502752,13614973,51564922,_wm,_w3,vV,738283,20306000]⟩,⟨[Oi,Me,KS,PG,Qi,Tt,AX5,NH,lE,ME,XV],[5,65000,_wO,_wL,11072885,43178090,_wy,_wP,vV,_wQ,7810000]⟩,⟨[Oi,Me,KS,RY,PG,yX,Qi,NH,_r6,Wy,Nw,ME,Rj],[1,Qx,VN,_wM,_w0,_ww,2028489,354788,_wq,624800,_wq,X8,2036932]⟩,⟨[Oi,Me,KS,PG,Qi,Aqf,Tt,NH,Af0,Wy,Nw,ME],[1,Qx,VN,_w0,868197,394236,2268066,429152,_wq,550436,_wq,X8]⟩,⟨[Oi,Me,KS,PG,Qi,Aqf,Tt,Ajq,NH,_r1,ME],[3,39000,674013,1616080,5676643,14944,21799398,699164,2938764,4686000,170373]⟩,⟨[Oi,Me,KS,PG,Qi,Tt,AS8,NH,_r1,ME,XV],[13,169000,_w2,30502752,19937693,76855802,_wm,_w3,vV,738283,_w8]⟩,⟨[Oi,Me,KS,PG,Qi,Tt,AX5,NH,_r1,ME,XV],[5,65000,_wO,_wL,17395605,68468970,_wy,_wP,vV,_wQ,1487280]⟩,⟨[Oi,Me,KS,PG,yX,Nf,Tt,NH,AWM,ME],[1,Qx,VN,ZD,_wk,_w1,4767266,ZX,PV,X8]⟩,⟨[Oi,Me,KS,PG,Qi,Tt,Ajq,NH,lM,Wy,ME],[1,Qx,VN,518768,295345,_wM,_ww,964644,PV,14944,X8]⟩,⟨[Oi,Me,KS,PG,Qi,Tt,AS8,NH,Wy,ME,XV],[1,Qx,VN,2419320,633897,3577442,_wk,663452,_wk,X8,PV]⟩,⟨[Oi,Me,KS,PG,Qi,Tt,AX5,NH,Wy,ME,XV],[1,Qx,VN,ZD,1266169,_wH,_wk,31180,948408,X8,PV]⟩,⟨[Oi,Me,KS,PG,yX,TJ,_r9,Wy,WE,ME,XV,DdH],[4,_wA,_wB,6624015,_wy,517677,3177985,_wI,_wR,_wC,_wU,_wp]⟩,⟨[Oi,Me,KS,PG,yX,TJ,_r9,XA,Wy,ME,XV],[1,Qx,VN,ZD,_wk,_wr,ZX,_wp,ZX,X8,PV]⟩,⟨[yX,TJ,_rE,AZI,UF,_r5],[1,16,16,4,12,32]⟩,⟨[yX,TJ,_rE,AcO,UF,_r5],[1,16,4,4,12,8]⟩,⟨[AX4,DHC],[1,1]⟩,⟨[PG,yX,TJ,_rE,ASC,WE,UF,_r5],[4,1,16,12,8,4,16,24]⟩,⟨[Oi,Me,KS,PG,yX,TJ,_r9,Wy,ME,XV,AYK],[4,_wA,_wB,_wD,_w6,1258044,9841288,_wI,_wC,_wU,_w5]⟩,⟨[Oi,Me,KS,PG,TJ,XA,NH,UF,ME,XV,Adn],[1,Qx,VN,ZD,_wr,4009822,ZX,_wS,X8,PV,vV]⟩]
private theorem FNZ:FQ.AXm 0 DGv=true:=by decide+kernel
private theorem AQ6 (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx DGv i).rs:=FQ.AYZ e 0 DGv FNZ i
private abbrev DGw:List FQ.C:=[⟨[Oi,Me,KS,PG,yX,Qi,_r6,Wy,Nw,UF,ME,Adn],[4,_wA,_wB,2759648,442911,8113956,_wE,_wI,_wE,2654712,_wC,_w7]⟩,⟨[Oi,Me,KS,PG,yX,TJ,_rE,Af0,Wy,Nw,UF,ME,_r5],[16,_ws,_wt,11038592,7441809,27712836,22680660,12496000,_wx,12496000,434188,_wu,45361320]⟩,⟨[Oi,Me,KS,PG,yX,TJ,_rE,_r1,Wy,UF,ME,_r5],[16,_ws,_wt,_wN,7441809,27712836,72664660,_wz,_wx,12930188,_wu,145329320]⟩,⟨[Oi,Me,KS,PG,yX,TJ,_rE,AWM,Wy,UF,ME,_r5],[16,_ws,_wt,_wN,7441809,27712836,47672660,_wz,_wx,12930188,_wu,95345320]⟩,⟨[Oi,Me,KS,PG,yX,Nf,_r9,_rE,lM,Wy,ME,_r5],[16,_ws,_wt,_wN,_wF,9775164,24557812,_w7,_wz,_wx,_wu,20369320]⟩,⟨[Oi,Me,KS,PG,yX,TJ,XA,_r9,Wy,ME,XV],[1,Qx,VN,ZD,_wk,_wr,_wp,ZX,ZX,X8,PV]⟩,⟨[Oi,Me,KS,PG,Qi,_r9,Wy,Nw,ME,XV,DHC,lE],[4,_wA,_wB,1565839,19715027,23410689,_wI,_wF,_wC,_wU,_wH,25290880]⟩,⟨[Oi,Me,KS,PG,yX,TJ,Amu,Wy,WE,ME,XV,DdH],[16,_ws,_wt,13784120,1880191,2070708,3177985,_wx,2961468,_wu,_wz,5922936]⟩,⟨[Oi,Me,KS,PG,yX,TJ,_rE,XA,Wy,ME,XV,_r5],[3,39000,674013,4412736,1193305,5841473,_wP,12278906,2938764,170373,4686000,9795880]⟩,⟨[Oi,Me,KS,yX,TJ,Amu,_rE,NH,_r6,Nw,ME,_r5,AYK],[4,_wA,_wB,2086177,1218756,_w0,9332712,_wI,_wE,_wE,_wC,18665424,27146188]⟩,⟨[Oi,Me,KS,PG,Nf,Amu,_rE,NH,lM,Wy,ME,_r5],[16,_ws,_wt,6263356,9775164,_wF,_w7,7286576,_wz,8386832,_wu,20369320]⟩,⟨[Oi,Me,KS,PG,yX,TJ,XA,Amu,Wy,ME,XV],[1,Qx,VN,491324,71239,_wr,_wp,244897,ZX,X8,PV]⟩,⟨[Oi,Me,KS,PG,Qi,Wy,Nw,ME,XV,DHC,lE,BLO],[4,_wA,_wB,1565839,19715027,_wI,_wF,_wC,_wU,_wH,25290880,23410689]⟩,⟨[Oi,Me,KS,PG,Qi,Amu,(_l (_k 0) (_s OX (_k 2))),NH,ME,XV,lE],[1,Qx,VN,_wT,1266169,_wY,_wV,ZX,X8,PV,_wZ]⟩,⟨[Oi,Me,KS,PG,TJ,Amu,(_l (_k 0) (_s (_k 0) OX)),NH,ME,XV,AeB],[1,Qx,VN,206368,_wr,_wk,_wp,ZX,X8,PV,_wy]⟩,⟨[Oi,Me,KS,Qi,Amu,(_l (_k 0) (_s (_s (_a (_m 8 OB) (_m 20 OK)) (_m 8 OX)) (_k 5))),NH,Nw,ME,XV,lE,_r2],[32,416000,7189472,34200516,8104749,530869,31346816,14650188,1817312,49984000,29614680,29300376]⟩,⟨[Oi,Me,KS,TJ,Amu,BMa,NH,WE,ME,XV,AeB,(_t (_s (_a Qh (_m 4 OX)) Os) (_k 2))],[16,_ws,_wt,2070708,6624015,1565839,_wx,2961468,_wu,_wz,29457528,5922936]⟩,⟨[Oi,Me,KS,Qi,Amu,_rK,NH,Nw,ME,XV,(_t OX (_k 1)),_r2],[1,Qx,VN,420945,183864,132272,ZX,735456,X8,PV,_wp,ZD]⟩,⟨[Oi,Me,KS,Qi,Amu,BMa,NH,ME,XV,Af2,lE],[1,Qx,VN,2137009,367728,174168,ZX,X8,PV,2441698,2451520]⟩,⟨[Oi,Me,KS,Qi,Amu,(_l (_k 0) (_s QN (_k 1))),_rK,NH,ME,XV,lE],[16,_ws,_wt,9775164,2221101,14650188,2096708,_wx,_wu,_wz,_w5]⟩,⟨[Oi,Me,KS,PG,Qi,Amu,Tt,NH,ME,XV,lE],[1,Qx,VN,_wT,1266169,_wY,_wV,ZX,X8,PV,_wZ]⟩]
private theorem FNa:FQ.AXm 0 DGw=true:=by decide+kernel
private theorem AWa (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx DGw i).rs:=FQ.AYZ e 0 DGw FNa i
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
def DY4:SK:=⟨6226243,2964490,3936928,933588,76791,348376,244671⟩
private theorem K6 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:2<=j):
 0<=217832*((8*a+20*ρ-8*τ))+2257344*(H)-255312*(y)-2257169*(τ)+2906816*((SB 2 τ))+76791*(i)+244671*(m)-933588*((a%2))+2964490:=by
 let _E:List Int:=[τ,a,y,ρ,H,t,a % 2,SB 2 τ,m,i,0,τ/2,t/2,a/2,(a+y+ρ -2*τ)/2,0,0,0,0,0,0,0,(a+y+ρ -2*τ+t)/2,(a+y+ρ -2*τ+t)/4]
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
 have KG:0<= -1-(217832*((8*a+20*ρ-8*τ))+2257344*(H)-255312*(y)-2257169*(τ)+2906816*((SB 2 τ))+76791*(i)+244671*(m)-933588*((a%2))+2964490):=OD bad64
 obtain Tj|Tj:=lt_or_ge t 0
 .exact VU _E 0 Mv MQ.1 f6.1 f7 Tj
 .obtain Ko|Ko:=Ko
  .obtain PA|PA:=PA
   .obtain Vw|Vw:=lt_or_ge ρ 0
    .obtain SX|SX:=lt_or_ge a 2
     .exact VU _E 1 PA f8 Vw SX
     .obtain hh5|hh5:=lt_or_ge t 1
      .exact VU _E 2 Mv MQ.1 f6.1 SX hh5
      .obtain hh6|hh6:=lt_or_ge (t/2) 1
       .exact VU _E 3 yQ.2 hh5 hh6
       .obtain RF|RF:=RF
        .exact VU _E 4 Ko.1 RF
        .obtain hh8|hh8:=lt_or_ge ((a+y+ρ-2*τ+t)/2) 2
         .exact VU _E 5 KG MX Rc MQ.1 Ko.1 PA yQ.1 XJ.2 f4.2 f6.2 f9 hh6 hh8
         .obtain hh9|hh9:=lt_or_ge ((a+y+ρ-2*τ+t)/4) 1
          .exact VU _E 6 Xc.2 hh8 hh9
          .obtain vB|vB:=lt_or_ge (a/2) 2
           .exact VU _E 7 KG MX Rc Ko.1 Ko.2 PA f3.1 yQ.1 f4.2 f6.2 f9 vB hh6
           .obtain AGi|AGi:=lt_or_ge a 5
            .exact VU _E 8 KG MX Rc Ko.1 Ko.2 PA f3.2 yQ.1 f6.2 f9 vB AGi hh6
            .obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ)/2) 2
             .exact VU _E 9 MQ.1 Ko.1 PA Rm.2 AGi hh12
             .obtain hh13|hh13:=lt_or_ge ρ (-2)
              .obtain hh14|hh14:=lt_or_ge (a/2) 4
               .obtain hh15|hh15:=lt_or_ge (t/2) 2
                .exact VU _E 10 Mv Rm.1 yQ.2 f6.1 f8 hh12 hh13 hh15
                .exact VU _E 11 KG MX Rc Ko.2 f3.1 Rm.1 yQ.1 f4.2 f6.2 f8 f9 hh12 hh14 hh15
               .obtain hh15|hh15:=lt_or_ge t 4
                .exact VU _E 12 Mv MQ.1 f3.2 f4.1 f6.1 hh14 hh15
                .obtain hh16|hh16:=lt_or_ge ((a+y+ρ-2*τ+t)/4) 2
                 .exact VU _E 13 KG MX Rc MQ.1 Ko.1 PA f3.2 XJ.2 Xc.2 f6.2 f9 hh14 hh15 hh16
                 .obtain hh17|hh17:=lt_or_ge (2*a+5*ρ-2*τ) 0
                  .exact VU _E 14 KG MX Rc Ko.1 Ko.2 RF f3.2 f6.2 f9 hh14 hh15 hh17
                  .obtain hh18|hh18:=lt_or_ge (t/2) 3
                   .obtain hh19|hh19:=lt_or_ge ρ (-3)
                    .exact VU _E 15 Mv MQ.1 PA yQ.2 f6.1 f8 hh18 hh19
                    .exact VU _E 16 KG MX Mv Rc Ko.1 Ko.2 f3.2 f4.1 f9 hh14 hh19
                   .exact VU _E 17 KG MX Mv Rc Ko.1 Ko.2 RF yQ.1 f4.2 f6.2 f9 hh18
              .exact VU _E 18 KG MX Mv Rc Ko.1 Ko.2 Rm.1 f4.2 f9 hh12 hh13
    .exact VU _E 19 KG MX Mv Rc Ko.1 Ko.2 f5 f7 f9 Vw
   .exact VU _E 4 Ko.1 PA.2
  .obtain PA|PA:=PA
   .obtain Vw|Vw:=lt_or_ge (τ/2) 1
    .exact VU _E 20 Pt.2 Ko.1 Vw
    .obtain SX|SX:=lt_or_ge ρ 1
     .obtain Om|Om|Om|Om:=Om
      .exact VU _E 21 Ko.1 Om
      .obtain hh6|hh6:=lt_or_ge (t/2) 1
       .exact VU _E 22 Pt.1 Mv Ko.2 PA yQ.2 f6.1 Vw SX hh6
       .obtain hh7|hh7:=lt_or_ge (2*a+5*ρ-2*τ) (-1)
        .exact VU _E 23 PA hh7
        .obtain hh8|hh8:=lt_or_ge a 2
         .exact VU _E 24 Pt.1 PA Vw SX hh8
         .obtain hh9|hh9:=lt_or_ge (a/2) 1
          .exact VU _E 25 f3.1 f4.2 hh8 hh9
          .obtain vB|vB:=lt_or_ge (2*a+5*ρ-2*τ) 0
           .obtain AGi|AGi:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
            .obtain hh12|hh12:=lt_or_ge τ 3
             .exact VU _E 26 Ko.2 PA Rm.2 AGi hh12 hh8
             .obtain hh13|hh13:=lt_or_ge (τ/2) 2
              .exact VU _E 27 Pt.2 hh12 hh13
              .exact VU _E 28 KG MX Pt.1 TZ Ko.2 Om Rm.2 f4.2 f9 AGi hh13 SX
            .exact VU _E 29 KG MX Pt.1 Rc MQ.2 Om Rm.1 f4.2 f9 vB AGi Vw
           .obtain Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl:=Pl
            .exact VU _E 30 Pt.1 Pl Vw
            .obtain hh12|hh12:=lt_or_ge (τ/2) 2
             .exact VU _E 31 Pt.2 Pl hh12
             .obtain OO|OO|OO:=OO
              .exact _c1 _E 0 Pt.1 OO hh12
              .exact _c1 _E 1 KG MX Mv TZ OO MQ.2 Om f4.2 f9 SX
              .exact _c1 _E 2 KG MX Pt.1 Mv OO MQ.2 PA f4.2 f9 hh12
            .exact _c1 _E 3 yQ.1 Pl hh6
            .obtain hh12|hh12:=lt_or_ge (t/2) 2
             .exact _c1 _E 4 yQ.2 Pl hh12
             .exact _c1 _E 5 KG MX Mv Rc TZ MQ.2 Om yQ.1 f4.2 f6.2 f9 hh12
            .exact _c1 _E 6 KG MX Rc TZ Ko.2 f3.2 yQ.1 f6.2 f9 Pl vB hh6 hh9
            .obtain hh12|hh12:=lt_or_ge (a/2) 2
             .exact _c1 _E 7 MQ.2 f3.1 f4.2 Pl hh12
             .obtain hh13|hh13:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
              .obtain hh14|hh14:=lt_or_ge (t+4*τ-y) 11
               .exact _c1 _E 8 Ko.2 Om f3.2 Rm.2 f4.1 f6.1 hh12 hh13 hh14
               .obtain hh15|hh15:=lt_or_ge H 1
                .obtain hh16|hh16:=lt_or_ge t 3
                 .obtain hh17|hh17:=lt_or_ge τ 3
                  .exact _c1 _E 9 Ko.2 Om f3.2 Rm.2 f4.1 hh12 hh13 hh15 hh17
                  .obtain hh18|hh18:=lt_or_ge (τ/2) 2
                   .exact VU _E 27 Pt.2 hh17 hh18
                   .exact _c1 _E 10 Pt.1 Ko.2 Om f6.1 hh16 hh18 SX
                 .obtain hh17|hh17:=lt_or_ge ρ 0
                  .exact _c1 _E 11 Ko.2 Om Rm.2 hh13 hh15 hh17
                  .obtain OO|OO|OO:=OO
                   .exact _c1 _E 12 KG MX Mv TZ OO MQ.2 f4.2 f6.2 f9 hh16 hh17
                   .exact _c1 _E 1 KG MX Mv TZ OO MQ.2 Om f4.2 f9 SX
                   .exact _c1 _E 13 KG MX Mv OO MQ.2 PA f3.2 f4.2 f9 hh12 hh17
                .exact _c1 _E 14 KG MX Rc TZ MQ.2 Om f3.2 f4.2 f9 hh12 hh15
              .obtain hh14|hh14:=lt_or_ge t 3
               .exact _c1 _E 15 KG MX Pt.1 Mv Rc MQ.2 Rm.1 f4.2 f6.1 f9 hh13 hh14 Vw
               .obtain hh15|hh15:=lt_or_ge (t/2) 2
                .exact _c1 _E 16 yQ.2 hh14 hh15
                .exact _c1 _E 5 KG MX Mv Rc TZ MQ.2 Om yQ.1 f4.2 f6.2 f9 hh15
            .exact _c1 _E 17 Pl SX
            .obtain hh12|hh12:=lt_or_ge t 4
             .exact _c1 _E 18 Pt.1 Ko.2 Om f6.1 Pl hh12 Vw
             .exact _c1 _E 19 KG MX Mv Rc TZ MQ.2 Om f4.2 f6.2 f9 hh12
            .exact _c1 _E 20 MQ.1 Pl
            .exact _c1 _E 21 MQ.2 Pl
      .obtain hh6|hh6:=lt_or_ge t 3
       .exact _c1 _E 22 Pt.1 Mv Ko.2 Om f6.1 Vw SX hh6
       .exact _c1 _E 23 KG MX Pt.1 Mv Rc MQ.2 Om f4.2 f6.2 f9 Vw hh6
      .exact _c1 _E 24 KG MX Pt.1 Mv Rc MQ.2 Om f4.2 f9 Vw SX
     .obtain hh5|hh5:=lt_or_ge ((a+y+ρ-2*τ+t)/4) 0
      .obtain XW|XW|XW|XW|XW|XW|XW|XW:=XW
       .exact VU _E 21 Ko.1 XW
       .exact _c1 _E 25 XW Tj
       .exact _c1 _E 26 Pt.1 XW f7 Vw SX
       .exact _c1 _E 27 Ko.2 XW f7 SX
       .exact _c1 _E 28 Pt.1 MQ.2 XW Tj Vw
       .exact _c1 _E 29 Pt.1 XW f7 Tj Vw SX
       .exact _c1 _E 30 Xc.2 XW hh5
       .obtain qG|qG|qG|qG|qG|qG|qG|qG:=qG
        .exact VU _E 21 Ko.1 qG
        .exact _c1 _E 25 qG Tj
        .exact _c1 _E 31 Ko.1 qG f7 SX
        .exact _c1 _E 27 Ko.2 qG f7 SX
        .exact _c2 _E 0 Ko.1 XJ.2 qG XW f7 Tj SX hh5
        .exact _c2 _E 1 Ko.1 qG f7 Tj SX
        .exact _c2 _E 2 XJ.2 qG XW hh5
        .obtain hh8|hh8:=lt_or_ge (τ/2) 2
         .exact _c2 _E 3 Pt.2 Ko.2 qG XW f7 Tj SX hh5 hh8
         .obtain OO|OO|OO:=OO
          .exact _c1 _E 0 Pt.1 OO hh8
          .obtain vB|vB:=lt_or_ge (τ/2) 3
           .exact _c2 _E 4 Pt.2 OO vB
           .obtain AGi|AGi:=lt_or_ge ((a+y+ρ-2*τ)/2) (-4)
            .obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ+t)/4) (-2)
             .obtain W8|W8|W8:=W8
              .exact _c2 _E 5 W8 Ko.2 PA qG XW f7 Tj hh12
              .obtain hh14|hh14:=lt_or_ge (τ/2) 5
               .exact _c2 _E 6 Pt.2 W8 hh14
               .obtain hh15|hh15:=lt_or_ge ρ 4
                .obtain Om|Om|Om|Om:=Om
                 .exact VU _E 21 Ko.1 Om
                 .exact _c2 _E 7 KG MX Pt.1 Mv TZ MQ.2 Om f4.2 f9 hh14 hh15
                 .exact _c2 _E 8 KG MX Pt.1 Mv TZ MQ.2 Om f4.2 f9 hh14 hh15
                 .exact _c2 _E 9 KG MX Pt.1 Mv TZ MQ.2 Om f4.2 f9 hh14 hh15
                .obtain Om|Om|Om|Om:=Om
                 .exact VU _E 21 Ko.1 Om
                 .exact _c2 _E 10 KG MX Mv TZ MQ.2 Om PA f5 f9 hh15
                 .exact _c2 _E 11 KG MX Mv TZ MQ.2 Om PA f5 f9 hh15
                 .exact _c2 _E 12 KG MX Mv TZ MQ.2 Om PA f5 f9 hh15
              .exact _c2 _E 13 KG MX Pt.1 Mv W8 MQ.2 PA f4.2 f9 vB
             .obtain W8|W8|W8:=W8
              .exact _c2 _E 14 KG MX TZ W8 Ko.2 PA Rm.2 XJ.1 Xc.1 f4.2 f6.2 f9 AGi hh12
              .obtain Om|Om|Om|Om:=Om
               .exact VU _E 21 Ko.1 Om
               .exact _c2 _E 15 KG MX Mv TZ W8 MQ.2 Om XJ.1 Xc.1 f4.2 f6.2 f9 hh12
               .exact _c2 _E 16 KG MX Mv TZ W8 MQ.2 Om f4.2 f7 f9
               .exact _c2 _E 17 KG MX Mv TZ W8 MQ.2 Om XJ.1 Xc.1 f4.2 f6.2 f9 hh12
              .exact _c2 _E 13 KG MX Pt.1 Mv W8 MQ.2 PA f4.2 f9 vB
            .obtain hh12|hh12:=lt_or_ge t 1
             .exact _c2 _E 18 KG MX Pt.1 Mv TZ MQ.2 Rm.1 f4.2 f6.1 f9 vB AGi hh12
             .obtain hh13|hh13:=lt_or_ge (t/2) 1
              .exact VU _E 3 yQ.2 hh12 hh13
              .obtain Om|Om|Om|Om:=Om
               .exact VU _E 21 Ko.1 Om
               .obtain hh15|hh15:=lt_or_ge ((a+y+ρ-2*τ)/2) (-3)
                .exact _c2 _E 19 KG MX Mv TZ MQ.2 Om Rm.2 yQ.1 f4.2 f6.2 f9 hh13 hh15
                .obtain hh16|hh16:=lt_or_ge (a/2) 2
                 .exact _c2 _E 20 KG MX Pt.1 Mv TZ MQ.2 f3.1 Rm.1 f4.2 f9 vB hh15 hh16
                 .exact _c2 _E 21 KG MX Pt.1 Mv TZ MQ.2 Om f3.2 f9 vB hh16 SX
               .exact _c2 _E 22 KG MX Pt.1 Mv TZ MQ.2 Om yQ.1 f4.2 f6.2 f9 vB hh13
               .exact _c2 _E 23 KG MX Pt.1 Mv TZ MQ.2 Om yQ.1 f4.2 f6.2 f9 vB hh13
          .exact _c2 _E 24 KG MX Mv OO MQ.2 PA f4.2 f5 f9 SX
      .obtain hh6|hh6:=lt_or_ge t 1
       .exact _c2 _E 25 KG MX Pt.1 Mv Rc MQ.2 XJ.1 Xc.1 f4.2 f6.1 f9 Vw hh5 hh6
       .obtain hh7|hh7:=lt_or_ge (t/2) 1
        .exact VU _E 3 yQ.2 hh6 hh7
        .exact _c2 _E 26 KG MX Mv TZ MQ.2 yQ.1 XJ.1 Xc.1 f4.2 f6.2 f9 SX hh5 hh7
   .obtain Vw|Vw:=lt_or_ge (t/2) 1
    .exact _c2 _E 27 Ko.2 PA.1 yQ.2 f6.1 f7 Vw
    .exact _c2 _E 28 KG MX Qf Rc TZ MQ.2 PA.1 yQ.1 f4.2 f6.2 f9 Vw
private theorem K7 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:2<=j):
 0<=217832*((8*a+20*ρ-8*τ))+2257344*(H)-255312*(y)-2257169*(τ)+2906816*((SB 2 τ))+76791*(i)+244671*(m)-933588*((a%2))-348376*(if (1:ℤ)<=a then (1:ℤ) else 0)+0:=by
 let _E:List Int:=[τ,a,y,ρ,H,t,a % 2,0,0,0,0,τ/2,t/2,a/2]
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
 have KG:0<= -1-(217832*((8*a+20*ρ-8*τ))+2257344*(H)-255312*(y)-2257169*(τ)+2906816*((SB 2 τ))+76791*(i)+244671*(m)-933588*((a%2))-348376*(if (1:ℤ)<=a then (1:ℤ) else 0)+0):=OD bad64
 obtain PA|PA:=PA
 .obtain Ko|Ko:=Ko
  .linarith only[KG,MX,Mv,Qf,Rc,Ko,PA,f5,f9]
  .obtain Om|Om|Om|Om:=Om
   .exact VU _E 21 Ko.1 Om
   .obtain Vw|Vw:=lt_or_ge (τ/2) 1
    .exact _c2 _E 29 AZZ.2 Ko.1 Vw
    .obtain SX|SX:=lt_or_ge (t/2) 1
     .exact _c2 _E 30 Mv Ko.2 WH.2 f6.1 f7 SX
     .linarith only[KG,MX,Qf,Rc,TZ,MQ,PA,WH,f5,f6,f9,SX]
   .linarith only[KG,MX,Mv,Rc,MQ,Ko,Om,PA,f5,f9]
   .linarith only[KG,MX,Mv,Rc,MQ,Ko,Om,PA,f4,f7,f9]
 .obtain Ko|Ko:=Ko
  .obtain hh2|hh2:=lt_or_ge t 1
   .linarith only[Mv,MQ,PA,f6,hh2]
   .obtain RF|RF:=RF
    .exact VU _E 4 Ko.1 RF
    .obtain SX|SX:=lt_or_ge (t/2) 1
     .exact VU _E 3 WH.2 hh2 SX
     .obtain hh5|hh5:=lt_or_ge (a+y+ρ-2*τ) 3
      .linarith only[KG,MX,Rc,MQ,Ko,RF,Vu,WH,f4,f6,f9,SX,hh5]
      .obtain hh6|hh6:=lt_or_ge ((a+y+ρ-2*τ)/2) 2
       .linarith only[KG,MX,AT7,Qf,Rc,MQ,Ko,Vu,WH,f4,f6,f9,SX,hh6]
       .linarith only[KG,MX,AT7,Mv,Rc,Ko,RF,Vu,f4,f9,hh6]
  .obtain Om|Om|Om|Om:=Om
   .exact VU _E 21 Ko.1 Om
   .obtain Vw|Vw:=lt_or_ge (τ/2) 1
    .exact _c2 _E 29 AZZ.2 Ko.1 Vw
    .obtain SX|SX:=lt_or_ge (a/2) 1
     .obtain hh5|hh5:=lt_or_ge (t/2) 1
      .linarith only[Mv,Ko,PA,WH,f6,hh5]
      .obtain hh6|hh6:=lt_or_ge ρ 1
       .linarith only[KG,MX,Qf,Rc,MQ,Vu,f3,WH,f4,f6,f9,SX,hh5,hh6]
       .obtain hh7|hh7:=lt_or_ge (τ/2) 2
        .linarith only[KG,MX,AZZ,Mv,TZ,MQ,Vu,WH,f4,f6,f9,hh5,hh6,hh7]
        .obtain OO|OO|OO:=OO
         .exact _c1 _E 0 AZZ.1 OO hh7
         .linarith only[KG,MX,Qf,TZ,OO,MQ,Vu,f3,WH,f4,f6,f9,SX,hh5]
         .linarith only[KG,MX,Mv,Qf,OO,MQ,PA,Vu,f4,f9,hh6]
     .obtain hh5|hh5:=lt_or_ge t 3
      .obtain hh6|hh6:=lt_or_ge t 2
       .exact _c2 _E 31 Mv Ko.2 f3.2 f4.1 f6.1 SX hh6
       .obtain hh7|hh7:=lt_or_ge ρ 1
        .exact _c3 _E 0 AZZ.1 Ko.2 Om f6.1 Vw hh5 hh7
        .obtain OO|OO|OO:=OO
         .obtain hh9|hh9:=lt_or_ge (τ/2) 2
          .linarith only[KG,MX,AZZ,Mv,TZ,MQ,Vu,f3,f6,f9,SX,hh6,hh7,hh9]
          .exact _c1 _E 0 AZZ.1 OO hh9
         .obtain hh9|hh9:=lt_or_ge (τ/2) 3
          .exact _c3 _E 1 AZZ.2 OO hh9
          .linarith only[KG,MX,AZZ,Mv,TZ,MQ,Om,Vu,f3,f6,f9,SX,hh5,hh9]
         .linarith only[KG,MX,Mv,Qf,OO,Ko,Vu,f3,f6,f9,SX,hh5,hh7]
      .obtain hh6|hh6:=lt_or_ge (t/2) 2
       .exact _c1 _E 16 WH.2 hh5 hh6
       .linarith only[KG,MX,Mv,Rc,TZ,MQ,Om,Vu,WH,f4,f6,f9,hh6]
   .obtain Vw|Vw:=lt_or_ge (τ/2) 1
    .exact _c2 _E 29 AZZ.2 Ko.1 Vw
    .linarith only[KG,MX,AZZ,Mv,Rc,MQ,Om,PA,Vu,f4,f9,Vw]
   .linarith only[KG,MX,Mv,Rc,MQ,Ko,Om,PA,Vu,f4,f9]
theorem OZm {j:ℕ} (OA:2<=j):
 Brp ⟨217832,2257344,0,-255312,-2257169,2906816,0⟩ DY4 2 5 j:=by
 intro k a H ρ τ y t φ i m site div Qw info
 have Kw:=site.kind
 have par:0<=a%2:=Int.emod_nonneg _ (by decide)
 have fi:=site.nn
 have fm:=site.mn
 interval_cases k
 .have p:=FIP OA site div Qw info
  norm_num [CiF,DY4,SK.pen,SK.node] at p ⊢
  linarith only[p,par,fi,fm]
 .have p:=K6 site div info OA
  norm_num [DY4,SK.pen,SK.node,lK.eval] at p ⊢
  linarith only[p]
 .have p:=K7 site div info OA
  by_cases ap:1<=a<;>norm_num [DY4,SK.pen,SK.node,lK.eval,ap] at p ⊢<;>linarith only[p]
 .have p:=FIP OA site div Qw info
  norm_num [CiF,DY4,SK.pen,SK.node] at p ⊢
  linarith only[p,par,fi,fm]
 .have p:=FIP OA site div Qw info
  norm_num [CiF,DY4,SK.pen,SK.node] at p ⊢
  linarith only[p,par,fi,fm]
def DO1:SK:=⟨6291243,2984490,3936928,913588,76791,344000,244671⟩
private theorem K8 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:j=1):
 0<=316136*((8*a+20*ρ-8*τ))+1470912*(H)+315511*(y)-1472734*(τ)+5000*((SB 2 τ))+1562000*(φ)+76791*(i)+244671*(m)-913588*((a%2))+2984490:=by
 let _E:List Int:=[τ,a,y,ρ,H,t,a % 2,SB 2 τ,m,i,φ,τ/2,t/2,a/2,(a+y+ρ -2*τ)/2,0,0,0,0,0,0,0,0,0,ρ/2]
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
 have KG:0<= -1-(316136*((8*a+20*ρ-8*τ))+1470912*(H)+315511*(y)-1472734*(τ)+5000*((SB 2 τ))+1562000*(φ)+76791*(i)+244671*(m)-913588*((a%2))+2984490):=OD bad64
 obtain Tj|Tj:=lt_or_ge t 0
 .exact VU _E 0 Mv MQ.1 f6.1 f7 Tj
 .obtain Ko|Ko:=Ko
  .obtain hh2|hh2:=lt_or_ge (t/2) 0
   .exact _c3 _E 2 yQ.2 Tj hh2
   .obtain PA|PA:=PA
    .obtain SX|SX:=lt_or_ge ρ 0
     .obtain hh5|hh5:=lt_or_ge (ρ/2) 0
      .obtain hh6|hh6:=lt_or_ge φ 0
       .obtain hh7|hh7:=lt_or_ge a 2
        .exact VU _E 1 PA f8 SX hh7
        .obtain hh8|hh8:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
         .exact _c3 _E 3 MQ.1 Ko.1 PA Rm.2 hh7 hh8
         .obtain hh9|hh9:=lt_or_ge (2*a+5*ρ-2*τ) 1
          .obtain vB|vB:=lt_or_ge ρ (-1)
           .obtain VQ|VQ:=VQ
            .obtain hh12|hh12:=lt_or_ge t 2
             .exact _c3 _E 4 Mv MQ.1 PA f6.1 f8 vB hh12
             .obtain hh13|hh13:=lt_or_ge (t/2) 1
              .exact _c3 _E 5 yQ.2 hh12 hh13
              .obtain hh14|hh14:=lt_or_ge (2*a+5*ρ-2*τ) (-1)
               .exact VU _E 23 PA hh14
               .obtain hh15|hh15:=lt_or_ge ((a+y+ρ-2*τ)/2) 2
                .exact _c3 _E 6 MQ.1 Ko.1 PA Rm.2 vB hh15
                .obtain hh16|hh16:=lt_or_ge (ρ/2) (-1)
                 .obtain Vu|Vu|Vu|Vu|Vu|Vu|Vu:=Vu
                  .obtain hh18|hh18:=lt_or_ge (a/2) 4
                   .exact _c3 _E 7 ZO.2 Vu f3.1 f4.2 f8 hh16 hh18
                   .obtain hh19|hh19:=lt_or_ge t 4
                    .exact VU _E 12 Mv MQ.1 f3.2 f4.1 f6.1 hh18 hh19
                    .obtain BzM|BzM:=lt_or_ge (t/2) 2
                     .exact _c3 _E 8 yQ.2 hh19 BzM
                     .obtain C9j|C9j:=lt_or_ge (a/2) 5
                      .exact _c3 _E 9 KG SU MX Ko.1 Ko.2 Vu f3.1 XJ f4.2 f6.2 f9 BzM C9j hh6
                      .obtain hh22|hh22:=lt_or_ge H 0
                       .obtain hh23|hh23:=lt_or_ge (a/2) 6
                        .obtain hh24|hh24:=lt_or_ge ρ (-4)
                         .exact _c3 _E 10 Vu f3.1 f4.2 f8 hh23 hh24
                         .exact _c3 _E 11 KG SU MX Ko.1 Ko.2 f3.2 XJ f6.2 f9 BzM C9j hh22 hh24 hh6
                        .exact _c3 _E 12 VQ f3.2 f4.1 hh23 hh9
                       .exact _c3 _E 13 KG SU MX MQ.1 Ko.1 VQ f3.2 Zc f4.2 f9 C9j hh22
                  .exact _c3 _E 14 Vu hh14
                  .exact VU _E 4 Ko.1 Vu
                  .exact _c3 _E 15 Vu f8
                  .obtain hh18|hh18:=lt_or_ge (a/2) 4
                   .exact _c3 _E 16 Vu f3.1 f4.2 hh18
                   .obtain hh19|hh19:=lt_or_ge (t/2) 2
                    .exact _c3 _E 17 Mv MQ.1 Vu yQ.2 f6.1 hh19
                    .obtain BzM|BzM:=lt_or_ge ρ (-4)
                     .exact _c3 _E 18 VQ f8 BzM hh9
                     .exact _c3 _E 19 KG SU MX Ko.1 Ko.2 VQ XJ f4.2 f6.2 f9 hh19 BzM hh6
                  .exact _c3 _E 20 ZO.2 PA Vu f8 hh16
                  .exact _c3 _E 21 KG SU MX MQ.1 Ko.1 PA Vu Zc f4.2 f9
                 .exact _c3 _E 22 KG SU MX ZO.1 Mv Ko.2 Rm.1 Zc f4.2 f8 f9 hh15 hh16
            .first | linarith only[KG,SU,MX,MQ,VQ,PA,Zc,f4,f8,f9,vB] | (unfold SB W5 at bad64;split_ifs at bad64<;>omega)
           .exact _c3 _E 23 KG SU MX Mv Ko.2 Rm.1 Zc f4.2 f8 f9 vB hh8
          .exact _c3 _E 24 KG SU MX Mv MQ.1 Ko.1 Zc f4.2 f9 hh9
       .obtain hh7|hh7:=lt_or_ge a 2
        .exact VU _E 1 PA f8 SX hh7
        .obtain hh8|hh8:=lt_or_ge t 1
         .exact VU _E 2 Mv MQ.1 f6.1 hh7 hh8
         .obtain hh9|hh9:=lt_or_ge (a/2) 1
          .exact VU _E 25 f3.1 f4.2 hh7 hh9
          .obtain vB|vB:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
           .exact _c3 _E 25 KG SU MX MQ.1 Ko.1 PA f3.2 Rm.2 f6.2 f9 vB hh6 hh8 hh9
           .obtain AGi|AGi:=lt_or_ge (a/2) 2
            .exact _c3 _E 26 KG SU MX Mv Ko.2 f3.1 Rm.1 f4.2 f8 f9 vB AGi hh6
            .obtain hh12|hh12:=lt_or_ge t 2
             .exact _c3 _E 27 Mv MQ.1 f3.2 f4.1 f6.1 AGi hh12
             .obtain VQ|VQ:=VQ
              .obtain hh14|hh14:=lt_or_ge (t/2) 1
               .exact _c3 _E 5 yQ.2 hh12 hh14
               .obtain hh15|hh15:=lt_or_ge a 5
                .exact _c3 _E 28 KG SU MX Ko.1 Ko.2 PA f3.2 f6.2 f9 AGi hh12 hh15 hh6
                .obtain hh16|hh16:=lt_or_ge ((a+y+ρ-2*τ)/2) 2
                 .exact VU _E 9 MQ.1 Ko.1 PA Rm.2 hh15 hh16
                 .obtain hh17|hh17:=lt_or_ge (2*a+5*ρ-2*τ) 0
                  .obtain Vu|Vu|Vu|Vu|Vu|Vu|Vu:=Vu
                   .exact _c3 _E 29 Vu hh17
                   .exact _c3 _E 30 Ko.2 VQ Vu Rm.1 f8 hh16
                   .exact VU _E 4 Ko.1 Vu
                   .exact _c3 _E 15 Vu f8
                   .exact _c3 _E 31 VQ Vu hh17
                   .exact _c4 _E 0 KG SU MX Mv Ko.2 Vu Rm.1 f4.2 f8 f9 hh16 hh6
                   .exact _c4 _E 1 KG SU MX MQ.1 Ko.1 PA Vu f4.2 f9 hh6
                  .exact _c4 _E 2 KG SU MX Mv MQ.1 Ko.1 f4.2 f9 hh17 hh6
              .exact _c4 _E 3 KG SU MX MQ.1 Ko.1 VQ PA f3.2 f6.2 f9 AGi hh12 hh6
      .exact _c4 _E 4 ZO.1 SX hh5
     .exact _c4 _E 5 KG SU MX Ko.1 Ko.2 Zc f4.2 f6.2 f7 f9 Tj SX
    .exact VU _E 4 Ko.1 PA.2
  .obtain PA|PA:=PA
   .obtain Vw|Vw:=lt_or_ge (τ/2) 1
    .exact VU _E 20 Pt.2 Ko.1 Vw
    .obtain Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc:=Sc
     .exact VU _E 21 Ko.1 Sc
     .exact _c1 _E 25 Sc Tj
     .exact _c4 _E 6 Pt.1 PA Sc f7 Vw
     .exact _c4 _E 7 Ko.1 Ko.2 PA Sc f7
     .exact _c1 _E 28 Pt.1 MQ.2 Sc Tj Vw
     .exact _c4 _E 8 Pt.1 PA Sc f7 Tj Vw
     .obtain hh5|hh5:=lt_or_ge t 2
      .exact _c4 _E 9 KG SU MX Pt.1 Mv MQ.2 Zc f4.2 Sc f6.1 f9 Vw hh5
      .obtain hh6|hh6:=lt_or_ge (t/2) 1
       .exact _c3 _E 5 yQ.2 hh5 hh6
       .obtain Uw|Uw|Uw:=Uw
        .exact VU _E 21 Ko.1 Uw
        .obtain hh8|hh8:=lt_or_ge a 4
         .exact _c4 _E 10 KG SU MX Pt.1 MQ.2 XJ f4.2 Sc f6.2 f9 Vw hh5 hh6 hh8
         .obtain hh9|hh9:=lt_or_ge (a/2) 2
          .exact _c4 _E 11 f3.1 f4.2 hh8 hh9
          .obtain Om|Om|Om|Om:=Om
           .exact VU _E 21 Ko.1 Om
           .obtain AGi|AGi:=lt_or_ge t 3
            .exact _c4 _E 12 KG SU MX Mv MQ.2 Om f3.2 XJ Sc f6.1 f9 AGi hh6 hh9
            .obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
             .obtain hh13|hh13:=lt_or_ge t 4
              .obtain hh14|hh14:=lt_or_ge ρ 0
               .exact _c4 _E 13 Mv Ko.2 Uw Rm.2 f6.1 hh12 hh13 hh14
               .exact _c4 _E 14 KG SU MX Mv MQ.2 Zc f4.2 Sc f6.2 f9 AGi hh14
              .exact _c4 _E 15 KG SU MX MQ.2 Om Uw Zc f4.2 Sc f6.2 f9 hh13
             .exact _c4 _E 16 KG SU MX Pt.1 Mv MQ.2 Om Rm.1 Zc f4.2 f9 hh12 Vw
           .first | linarith only[KG,SU,MX,Pt,Mv,Om,XJ,Zc,f4,f6,f9,Vw,hh6] | (unfold SB W5 at bad64;split_ifs at bad64<;>omega)
           .exact _c4 _E 17 KG SU MX Pt.1 Mv MQ.2 Om f3.2 XJ f4.2 f6.2 f9 Vw hh6 hh9
        .obtain hh8|hh8:=lt_or_ge a 4
         .exact _c4 _E 10 KG SU MX Pt.1 MQ.2 XJ f4.2 Sc f6.2 f9 Vw hh5 hh6 hh8
         .obtain hh9|hh9:=lt_or_ge (a/2) 2
          .exact _c4 _E 11 f3.1 f4.2 hh8 hh9
          .obtain vB|vB:=lt_or_ge t 3
           .exact _c4 _E 18 KG SU MX Mv MQ.2 Uw f3.2 XJ Sc f6.1 f9 vB hh6 hh9
           .obtain AGi|AGi:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
            .obtain hh12|hh12:=lt_or_ge τ 3
             .exact _c4 _E 19 KG SU MX Ko.2 Uw f3.2 Rm.2 Zc f9 AGi hh12 hh8 hh9
             .obtain hh13|hh13:=lt_or_ge (τ/2) 2
              .exact VU _E 27 Pt.2 hh12 hh13
              .exact _c4 _E 20 KG SU MX Pt.1 Mv MQ.2 Uw Zc f4.2 Sc f9 hh13
            .exact _c4 _E 21 KG SU MX Pt.1 Mv MQ.2 Uw Rm.1 Zc f4.2 f9 AGi Vw
     .obtain hh5|hh5:=lt_or_ge ρ 1
      .obtain Uw|Uw|Uw:=Uw
       .exact VU _E 21 Ko.1 Uw
       .exact _c4 _E 22 KG SU MX Pt.1 Mv MQ.2 Uw f4.2 Sc f6.2 f9 Vw hh5
       .obtain hh7|hh7:=lt_or_ge φ 2
        .exact _c4 _E 23 KG SU MX Pt.1 MQ.2 PA f4.2 Sc f6.2 f9 Vw hh5 hh7
        .first | linarith only[KG,SU,MX,Pt,Ko,Uw,PA,f4,f9,Vw,hh5,hh7] | (unfold SB W5 at bad64;split_ifs at bad64<;>omega)
      .exact _c4 _E 24 KG SU MX Mv MQ.2 PA Sc f5 f6.2 f7 f9 hh5
     .exact _c4 _E 25 KG SU MX Pt.1 Mv Ko.2 PA f4.2 Sc f6.2 f9 Tj Vw
     .obtain VQ|VQ:=VQ
      .obtain Uw|Uw|Uw:=Uw
       .exact VU _E 21 Ko.1 Uw
       .exact _c4 _E 26 KG SU MX Pt.1 Mv MQ.2 Uw Zc f4.2 Sc f9 Vw
       .exact _c4 _E 27 KG SU MX Pt.1 Mv MQ.2 Uw VQ f4.2 Sc f9 Vw
      .exact _c4 _E 28 KG SU MX Pt.1 Mv MQ.2 VQ PA f4.2 Sc f9 Vw
     .exact _c4 _E 29 KG SU MX Pt.1 Mv MQ.2 PA f4.2 Sc f9 Vw
     .obtain Uw|Uw|Uw:=Uw
      .exact VU _E 21 Ko.1 Uw
      .obtain hh6|hh6:=lt_or_ge (2*a+5*ρ-2*τ) 1
       .exact _c4 _E 30 KG SU MX Pt.1 Mv MQ.2 Uw f4.2 Sc f9 Vw hh6
       .obtain Om|Om|Om|Om:=Om
        .exact VU _E 21 Ko.1 Om
        .obtain hh8|hh8:=lt_or_ge (a/2) 2
         .obtain hh9|hh9:=lt_or_ge t 2
          .exact _c4 _E 31 KG SU MX Pt.1 Mv MQ.2 f4.2 Sc f6.1 f9 Vw hh6 hh9
          .exact _c5 _E 0 KG SU MX Pt.1 MQ.2 Uw f3.1 f4.2 Sc f6.2 f9 Vw hh8 hh9
         .obtain hh9|hh9:=lt_or_ge ρ 0
          .exact _c5 _E 1 KG SU MX Pt.1 Ko.2 Om Uw Zc f4.2 f9 Vw hh9
          .exact _c5 _E 2 KG SU MX Mv MQ.2 Uw f3.2 f4.2 Sc f9 hh8 hh9
        .exact _c5 _E 3 KG SU MX Pt.1 Mv MQ.2 Om Zc f4.2 Sc f9 Vw
        .exact _c5 _E 4 KG SU MX Pt.1 Mv MQ.2 Om Zc f4.2 Sc f9 Vw
      .obtain hh6|hh6:=lt_or_ge H 0
       .obtain hh7|hh7:=lt_or_ge a 1
        .exact _c5 _E 5 KG SU MX Pt.1 Mv MQ.2 PA Sc f5 f9 Vw hh7
        .obtain hh8|hh8:=lt_or_ge t 1
         .exact _c5 _E 6 Mv Ko.2 f6.1 hh7 hh8
         .obtain hh9|hh9:=lt_or_ge (a/2) 1
          .exact _c5 _E 7 MQ.2 f3.1 f4.2 f6.2 hh6 hh8 hh9
          .obtain vB|vB:=lt_or_ge a 3
           .exact _c5 _E 8 KG SU MX Pt.1 Mv MQ.2 Uw f3.2 Sc f9 vB Vw hh9
           .obtain AGi|AGi:=lt_or_ge t 2
            .exact _c5 _E 9 Mv Ko.2 f6.1 vB AGi
            .obtain hh12|hh12:=lt_or_ge (a/2) 2
             .exact _c5 _E 10 MQ.2 f3.1 f4.2 f6.2 AGi hh12 hh6
             .obtain hh13|hh13:=lt_or_ge t 3
              .exact _c5 _E 11 KG SU MX Pt.1 Mv MQ.2 Uw f3.2 Sc f6.1 f9 hh12 hh13 Vw
              .exact _c5 _E 12 KG SU MX MQ.2 Uw Zc f4.2 Sc f6.2 f9 hh13 hh6
       .obtain hh7|hh7:=lt_or_ge (2*a+5*ρ-2*τ) (-1)
        .exact VU _E 23 PA hh7
        .obtain hh8|hh8:=lt_or_ge (a/2) 1
         .exact _c5 _E 13 KG SU MX Pt.1 MQ.2 PA f3.1 f4.2 Sc f9 Vw hh6 hh8
         .exact _c5 _E 14 KG SU MX Pt.1 MQ.2 Uw f3.2 f4.2 Sc f9 Vw hh6 hh8
   .obtain Vw|Vw:=lt_or_ge (τ/2) 1
    .exact VU _E 20 Pt.2 Ko.1 Vw
    .obtain Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc:=Sc
     .exact VU _E 21 Ko.1 Sc
     .exact _c1 _E 25 Sc Tj
     .exact _c5 _E 15 Pt.1 Qf Sc f7 Vw
     .exact _c5 _E 16 Qf Ko.1 Ko.2 Sc f7
     .exact _c5 _E 17 MQ.2 PA.1 PA.2 Sc f6.1 f7
     .exact _c5 _E 18 Qf Ko.1 Ko.2 PA.1 Sc f6.1 f7
     .exact _c5 _E 19 KG SU MX Qf MQ.2 PA.1 PA.2 Zc f4.2 Sc f9
     .exact _c5 _E 20 KG SU MX Pt.1 Qf MQ.2 PA.1 Sc f5 f6.2 f7 f9 Vw
     .exact _c5 _E 21 KG SU MX Qf Ko.1 Ko.2 PA.1 f4.2 Sc f6.2 f7 f9
     .exact _c5 _E 22 KG SU MX Qf MQ.2 PA.1 PA.2 f4.2 Sc f7 f9
     .exact _c5 _E 23 KG SU MX Qf MQ.2 PA.1 PA.2 f4.2 Sc f7 f9
     .exact _c5 _E 24 KG SU MX Qf MQ.2 PA.1 PA.2 f4.2 Sc f7 f9
private theorem K9 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:j=1):
 0<=316136*((8*a+20*ρ-8*τ))+1470912*(H)+315511*(y)-1472734*(τ)+5000*((SB 2 τ))+1562000*(φ)+76791*(i)+244671*(m)-913588*((a%2))-344000*(if (1:ℤ)<=a then (1:ℤ) else 0)+0:=by
 let _E:List Int:=[τ,a,y,ρ,H,t,a % 2,SB 2 τ,0,0,φ,τ/2,t/2,a/2,0,0,0,0,0,0,0,0,(a+y+ρ -2*τ+t)/2,0,0,(((a+y+ρ -2*τ+t)/2)+t)/2]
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
 have KG:0<= -1-(316136*((8*a+20*ρ-8*τ))+1470912*(H)+315511*(y)-1472734*(τ)+5000*((SB 2 τ))+1562000*(φ)+76791*(i)+244671*(m)-913588*((a%2))-344000*(if (1:ℤ)<=a then (1:ℤ) else 0)+0):=OD bad64
 obtain PA|PA:=PA
 .obtain mZ|mZ:=lt_or_ge φ 0
  .obtain hh2|hh2:=lt_or_ge (t/2) 0
   .exact _c5 _E 25 Mv MQ.1 WH.2 f6.1 f7 hh2
   .obtain Ko|Ko:=Ko
    .linarith only[KG,SU,MX,Qf,Ko,PA,ZC,f5,f6,f9,mZ,hh2]
    .obtain SX|SX:=lt_or_ge (τ/2) 1
     .exact VU _E 20 Pt.2 Ko.1 SX
     .obtain Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp:=Sp
      .exact VU _E 21 Ko.1 Sp
      .exact _c5 _E 26 Mv Ko.2 Sp f6.1 f7
      .exact _c5 _E 27 Pt.1 Qf Sp f7 SX
      .exact _c5 _E 28 Qf Ko.1 Ko.2 Sp f7
      .exact _c5 _E 29 Pt.1 MQ.2 ZC Sp mZ hh2 SX
      .exact _c5 _E 30 Pt.1 Qf ZC Sp f7 mZ hh2 SX
      .linarith only[KG,SU,MX,Pt,MQ,PA,ZC,f4,Sp,f6,f9,mZ,hh2,SX]
      .linarith only[KG,SU,MX,Pt,Qf,MQ,PA,Sp,f5,f6,f7,f9,mZ,SX]
      .linarith only[KG,SU,MX,Pt,Qf,Ko,PA,f4,Sp,f6,f7,f9,mZ,SX]
      .linarith only[KG,SU,MX,Pt,MQ,PA,ZC,f4,Sp,f6,f9,mZ,hh2,SX]
      .exact _c5 _E 31 Pt.1 MQ.2 Sp mZ SX
      .linarith only[KG,SU,MX,Pt,MQ,PA,ZC,f4,Sp,f6,f9,mZ,hh2,SX]
  .obtain Ko|Ko:=Ko
   .linarith only[KG,SU,MX,Mv,Qf,MQ,Ko,PA,f5,f9,mZ]
   .obtain Z9|Z9|Z9:=Z9
    .obtain Om|Om|Om|Om:=Om
     .exact VU _E 21 Ko.1 Om
     .obtain hh5|hh5:=lt_or_ge t 1
      .exact _c6 _E 0 Mv Ko.2 f6.1 f7 hh5
      .obtain hh6|hh6:=lt_or_ge τ 2
       .linarith only[KG,SU,MX,MQ,PA,Z9,f5,f6,f9,mZ,hh5,hh6]
       .obtain Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp:=Sp
        .exact VU _E 21 Ko.1 Sp
        .exact _c6 _E 1 Sp hh5
        .exact _c6 _E 2 Z9 Sp f7 hh6
        .exact _c6 _E 3 Ko.1 Ko.2 Z9 Sp f7
        .exact _c6 _E 4 MQ.2 Sp hh5 hh6
        .exact _c6 _E 5 Z9 Sp f7 hh5 hh6
        .linarith only[KG,SU,MX,MQ,PA,f4,Sp,f6,f9,mZ,hh5,hh6]
        .obtain hh8|hh8:=lt_or_ge ((a+y+ρ-2*τ+t)/2) 0
         .obtain ZE|ZE|ZE|ZE|ZE|ZE|ZE|ZE:=ZE
          .exact VU _E 21 Ko.1 ZE
          .exact _c6 _E 1 ZE hh5
          .exact _c6 _E 2 Z9 ZE f7 hh6
          .exact _c6 _E 3 Ko.1 Ko.2 Z9 ZE f7
          .exact _c6 _E 4 MQ.2 ZE hh5 hh6
          .exact _c6 _E 5 Z9 ZE f7 hh5 hh6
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
    .exact VU _E 21 Ko.1 Z9
    .obtain SX|SX:=lt_or_ge ρ 1
     .linarith only[Qf,Ko,PA,SX]
     .obtain Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp:=Sp
      .exact VU _E 21 Ko.1 Sp
      .exact _c5 _E 26 Mv Ko.2 Sp f6.1 f7
      .linarith only[KG,SU,MX,Ko,PA,Z9,Sp,f5,f7,f9,mZ,SX]
      .exact _c1 _E 27 Ko.2 Sp f7 SX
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
      .exact _c6 _E 6 Mv MQ.1 f6.1 SX hh5
      .obtain hh6|hh6:=lt_or_ge (t/2) 1
       .exact _c3 _E 5 WH.2 hh5 hh6
       .obtain RF|RF:=RF
        .exact VU _E 4 Ko.1 RF
        .obtain hh8|hh8:=lt_or_ge (a/2) 2
         .linarith only[KG,SU,MX,Qf,Ko,Vu,f3,ZC,f4,f6,f9,hh5,hh6,hh8]
         .obtain hh9|hh9:=lt_or_ge (a+y+ρ-2*τ) 4
          .linarith only[KG,SU,MX,Mv,MQ,Ko,RF,Vu,f3,ZC,f6,f9,hh6,hh8,hh9]
          .obtain vB|vB:=lt_or_ge (2*a+5*ρ-2*τ) 2
           .exact _c6 _E 7 Ko.2 RF f8 vB hh9
           .obtain AGi|AGi:=lt_or_ge (((a+y+ρ-2*τ+t)/2+t)/2) 3
            .linarith only[KG,SU,MX,Mv,Ko,Vu,ZC,tH,f4,qG,f6,f8,f9,AGi,hh6,hh9]
            .obtain hh12|hh12:=lt_or_ge (a/2) 3
             .linarith only[KG,SU,MX,Ko,RF,Vu,f3,ZC,tH,f4,qG,f6,f9,AGi,hh12,hh6]
             .obtain hh13|hh13:=lt_or_ge t 4
              .have BO4:τ % 4=0 \/τ % 4=2:=OD dv
               rcases BO4 with hParity|hParity
               .by_cases hExc:1<=a
                .have L9:1615500*a+6322720*ρ-4001822*τ+1470912*H+315511*y+5000*(SB 2 τ)+1562000*φ+76791*i+244671*m+1827176*((a)/2)-344000*(if 1<=a then (1:ℤ) else 0)<0:=OD bad64
                 have Lo: -m<=(0:ℤ):=OH mn hParity dv ht hExc
                 have Lq: -i<=(0:ℤ):=OH hn hParity dv ht hExc
                 have Ls: -2*t+a+H+y<=(0:ℤ):=OH tt0 hParity dv ht hExc
                 have Lw: -H<=(0:ℤ):=OH mh hParity dv ht hExc
                 have K3 : -(SB 2 τ)<=(0:ℤ) := by clear * - Rc hParity dv ht hExc; first | omega | (unfold SB W5 at *; split_ifs at * <;> omega)
                 have LI: -y<=(0:ℤ):=OH MQ hParity dv ht hExc
                 have LL:(if 1<=a then (1:ℤ) else 0)-1<=(0:ℤ):=OH Vu hParity dv ht hExc
                 have LP: -φ-1<=(0:ℤ):=OH kG hParity dv ht hExc
                 have K4:τ<=(0:ℤ):=OH Ko hParity dv ht hExc
                 have LR: -2*a-5*ρ+2*τ+2<=(0:ℤ):=OH vB hParity dv ht hExc
                 have Lg: -((a)/2)+3<=(0:ℤ):=OH hh12 hParity dv ht hExc
                 have Ln:t-4<=(-1:ℤ):=OH hh13 hParity dv ht hExc
                 linarith only[Lo,Lq,Ls,Lw,K3,LI,LL,LP,K4,LR,Lg,Ln,L9]
                .have K5: -a+3<=(0:ℤ):=OH SX hParity dv ht hExc
                 have K2 : a<=(0:ℤ) := by clear * - hParity dv ht hExc; omega
                 exact _c6 _E 8 K5 K2
               .by_cases hExc:1<=a
                .have K3 : -(SB 2 τ)<=(0:ℤ) := by clear * - Rc hParity dv ht hExc; first | omega | (unfold SB W5 at *; split_ifs at * <;> omega)
                 have K4:τ<=(0:ℤ):=OH Ko hParity dv ht hExc
                 have LC : (SB 2 τ)-τ<=(-2:ℤ) := by clear * - hParity dv ht hExc; first | omega | (unfold SB W5 at *; split_ifs at * <;> omega)
                 exact _c6 _E 9 K3 K4 LC
                .have K5: -a+3<=(0:ℤ):=OH SX hParity dv ht hExc
                 have K2 : a<=(0:ℤ) := by clear * - hParity dv ht hExc; omega
                 exact _c6 _E 8 K5 K2
              .obtain hh14|hh14:=lt_or_ge (a/2) 4
               .linarith only[KG,SU,MX,Ko,RF,Vu,f3,kG,f4,f6,f9,hh13,hh14]
               .obtain hh15|hh15:=lt_or_ge t 5
                .linarith only[KG,SU,MX,Mv,MQ,Ko,RF,Vu,f3,kG,f6,f9,hh14,hh15]
                .linarith only[KG,SU,MX,Mv,Ko,RF,Vu,kG,f4,f6,f9,hh15]
   .obtain Z9|Z9|Z9:=Z9
    .obtain Om|Om|Om|Om:=Om
     .exact VU _E 21 Ko.1 Om
     .obtain hh5|hh5:=lt_or_ge (τ/2) 1
      .exact VU _E 20 Pt.2 Ko.1 hh5
      .obtain Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp:=Sp
       .exact VU _E 21 Ko.1 Sp
       .exact _c6 _E 1 Sp mZ
       .linarith only[Pt,PA,Z9,Sp,hh5]
       .linarith only[Pt,Ko,PA,Z9,Sp,hh5]
       .exact _c6 _E 10 Pt.1 MQ.2 Sp mZ hh5
       .linarith only[Pt,Mv,Ko,Om,PA,Sp,f6,hh5]
       .obtain hh7|hh7:=lt_or_ge (a/2) 1
        .linarith only[KG,SU,MX,Pt,Mv,MQ,Vu,f3,kG,f4,Sp,f9,hh5,hh7]
        .obtain hh8|hh8:=lt_or_ge (((a+y+ρ-2*τ+t)/2+t)/2) 1
         .exact _c6 _E 11 Mv Ko.2 f3.2 tH.2 f4.1 qG.2 Sp f6.1 hh7 hh8
         .obtain hh9|hh9:=lt_or_ge a 3
          .linarith only[KG,SU,MX,Pt,Mv,MQ,Vu,f3,kG,Sp,f9,hh5,hh7,hh9]
          .obtain vB|vB:=lt_or_ge (t/2) 1
           .exact _c6 _E 12 Mv Ko.2 WH.2 f6.1 vB hh9
           .first | linarith only[KG,SU,MX,MQ,Om,Vu,ZC,kG,f4,Sp,f6,f9,vB,hh9] | (unfold SB W5 at bad64;split_ifs at bad64<;>omega)
       .obtain hh7|hh7:=lt_or_ge (((a+y+ρ-2*τ+t)/2+t)/2) 1
        .obtain ZE|ZE|ZE|ZE|ZE|ZE|ZE|ZE:=ZE
         .exact VU _E 21 Ko.1 ZE
         .exact _c6 _E 1 ZE mZ
         .linarith only[Mv,Ko,Om,PA,tH,qG,ZE,f6,hh7]
         .linarith only[Mv,Ko,Om,PA,tH,qG,ZE,f6,hh7]
         .exact _c6 _E 10 Pt.1 MQ.2 ZE mZ hh5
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
    .exact VU _E 21 Ko.1 Z9
    .obtain SX|SX:=lt_or_ge (τ/2) 1
     .exact VU _E 20 Pt.2 Ko.1 SX
     .obtain Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp:=Sp
      .exact VU _E 21 Ko.1 Sp
      .exact _c6 _E 1 Sp mZ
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
theorem OZo {j:ℕ} (OA:j=1):
 Brp ⟨316136,1470912,0,315511,-1472734,5000,1562000⟩ DO1 2 5 j:=by
 intro k a H ρ τ y t φ i m site div Qw info
 have Kw:=site.kind
 have par:0<=a%2:=Int.emod_nonneg _ (by decide)
 have fi:=site.nn
 have fm:=site.mn
 interval_cases k
 .have p:=GZW OA site div Qw info
  norm_num [CWT,DO1,SK.pen,SK.node] at p ⊢
  linarith only[p,par,fi,fm]
 .have p:=K8 site div info OA
  norm_num [DO1,SK.pen,SK.node,lK.eval] at p ⊢
  linarith only[p]
 .have p:=K9 site div info OA
  by_cases ap:1<=a<;>norm_num [DO1,SK.pen,SK.node,lK.eval,ap] at p ⊢<;>linarith only[p]
 .have p:=GZW OA site div Qw info
  norm_num [CWT,DO1,SK.pen,SK.node] at p ⊢
  linarith only[p,par,fi,fm]
 .have p:=GZW OA site div Qw info
  norm_num [CWT,DO1,SK.pen,SK.node] at p ⊢
  linarith only[p,par,fi,fm]
theorem OJK {W A R H Ws S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Ws S U C B) (uc:4*U<=W+n0+n1)
 (RA:(⟨6226243,2964490,3936928,933588,76791,348376,244671⟩:SK).total
  ((⟨217832,2257344,0,-255312,-2257169,2906816,0⟩:lK).eval
   (8*A+20*R-8*(262144+U)) H A Ws (262144+U) C B) n0 n1 v den E i m):
  ABs ⟨6226243,2964490,3936928,933588,76791,348376,244671⟩
   3999610 500 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold ABs
 simp only[SK.total,lK.eval] at RA
 norm_num
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,ha,RA,uc]
theorem OJM {W A R H Ws S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Ws S U C B) (uc:4*U<=W+n0+n1)
 (RA:(⟨6291243,2984490,3936928,913588,76791,344000,244671⟩:SK).total
  ((⟨316136,1470912,0,315511,-1472734,5000,1562000⟩:lK).eval
   (8*A+20*R-8*(262144+U)) H A Ws (262144+U) C B) n0 n1 v den E i m):
  ABs ⟨6291243,2984490,3936928,913588,76791,344000,244671⟩
   4001610 1000 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold ABs
 simp only[SK.total,lK.eval] at RA
 norm_num
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,ha,RA,uc]
end ProximityPrize.SubmissionBinaryLower.ufn.vA
namespace ProximityPrize.SubmissionBinaryLower.ufn.uADfEarlydirectrefund076
open ubl (wY N)
open udo (AQc)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucb ubx ucV ucT.Weighted ucZ udR uzs uld ueS ucK
open ucF (MG)
open udH (AOD)
open udj (three)
open udD (VJ)
open ucg (count)
open ucu (VF)
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem Bcu:
  PU 1048575 3172 6102 3173=![5035551,10648511848,0,11165757986760676,26566129690000338373,0,0,0]:=
 AGC (by decide+kernel)
private theorem Bcv:
  PU 1048575 3172 6102 6103=![14330976,53756046018,0,56367225888847866,243160989282954462883,0,0,0]:=AGB Bcu (by decide+kernel)
private theorem Bcw:
  PU 1048575 3172 6102 9275=![19361768,89775679330,5321740528,94136502250529588,516531414464262085662,42902300822325755135,40914873501736,8441612799880]:=AI6 Bcv (by decide+kernel)
theorem ufc:
  PU 1048575 3172 6102 9275=![19361768,89775679330,5321740528,94136502250529588,516531414464262085662,42902300822325755135,40914873501736,8441612799880]:=
 Bcw
private theorem Bcq:
  PU 1048575 3171 6098 3172=![5032378,10638447092,0,11155204340270354,26532653523333036989,0,0,0]:=
 AGC (by decide+kernel)
private theorem Bcr:
  PU 1048575 3171 6098 6098=![14312187,53645722634,0,56251543580905421,242473981353950595389,0,0,0]:=AGB Bcq (by decide+kernel)
private theorem Bcs:
  PU 1048575 3171 6098 6099=![14315358,53665059392,0,56271819616899236,242597624621440879259,0,0,0]:=AG9 Bcr (by decide+kernel)
private theorem Bct:
  PU 1048575 3171 6098 9269=![19342978,89640192717,5316706565,93994434414772431,515466755545889978334,42836625887018355965,40852240927745,8430964294375]:=AI6 Bcs (by decide+kernel)
private theorem CCs:
  PU 1048575 3171 6098 9270=![19342979,89640201986,5316709736,93994444134010935,515466845633511671910,42836656706723652149,40852270319744,8430974349616]:=AG9 Bct (by decide+kernel)
theorem ufa:
  PU 1048575 3171 6098 9270=![19342979,89640201986,5316709736,93994444134010935,515466845633511671910,42836656706723652149,40852270319744,8430974349616]:=
 CCs
private abbrev cfg:BP76Core.SG:=
 ⟨1863,3172,1311,937,130,6102,18790,20358601685,160679999,983929409,984062633,5939915999411919616,
  ⟨true,587,11136199759,117,201,427884,6035576245,17169678852,0,0⟩,⟨true,587,11136199759,117,201,427884,6035576245,31322656987,0,0⟩,
  19361768,89775679330,5321740528,94136502250529588,516531414464262085662,42902300822325755135,40914873501736,8441612799880,
  19342979,89640201986,5316709736,93994444134010935,515466845633511671910,42836656706723652149,40852270319744,8430974349616,
  5554707,92232534784,
  6569985072,17027109088731,6577623927,17050689379458,6585267816,17074291711554,6587004132,17081954652834,21281926562,71705793011853,21317165899,71860166245727,16101268400,50633232481300,16058964312,50463851452353,7624199577,20343725052384,7605604072,20281666273506,7613905732,20308213056918⟩
private theorem cert:BP76Core.Cert cfg:=
 ⟨ufc,ufa,by decide+kernel,by decide+kernel,by decide,by decide+kernel,
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel)⟩
abbrev Aek {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (MW:ℕ) (marks:Bool:=true):Prop:=
 cfg.Aek f MW marks
abbrev AYk {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (d:K[X][X]) (marks:Bool:=true):Prop:=
 cfg.AYk f d marks
theorem uzX {Kc Kl:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2) (f:Model Kc Kl q)
  (ACs:5242874<=f.WF) (height:UT q f.F<=42*q) (Kw:∀ i,f.k i<=3)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (pass:Aek f d.natDegree marks):AYk f d marks:=
 BP76Core.uzX cert hq f ACs height Kw d red pass
private theorem _aw:cfg.checkAW 9724484550 3172 9719241675 3171 11000767703 (-2622) (-748) 260=true:=by decide+kernel
private theorem AKD:cfg.checkRM 1 5 0 (-4973386190544454800880) 19032036178195509 28386997172608202 13344950065960304 (-16799763598225630) (-1687190883520792) 474495148694190 1689446154146400 (-4949908184759408)=true:=by decide+kernel
private theorem AKE:cfg.checkRM 1 42 0 (-4975031683242808529330) 19032035462505286 28387512030855396 13345465489855284 (-16798608590041238) (-1686674894350542) 474293313075920 1689446154146400 (-4950104903019640)=true:=by decide+kernel
private theorem AKF:cfg.checkRM 1 42 37 (-4975681895064596283400) 19031838744245054 28388000088110484 13345953547110372 (-16798469357841846) (-1686186837095454) 474244916856880 1689446154146400 (-4949711280359872)=true:=by decide+kernel
private theorem AKG:cfg.checkRM 2 10 0 (-9946772376034377886854) 38064072337048039 56773994316365706 26689900118357688 (-33599527179377000) (-3374381765326794) 948990296906080 3378892306575760 (-9899816364488024)=true:=by decide+kernel
private theorem AKH:cfg.checkRM 2 84 0 (-9950063361431085343754) 38064070905667593 56775024032860094 26690930966147648 (-33597217163008216) (-3373349786986294) 948586625669540 3378892306575760 (-9900209801008488)=true:=by decide+kernel
private theorem AKI:cfg.checkRM 2 84 74 (-9951363785074660851894) 38063677469147129 56776000147370270 26691907080657824 (-33596938698609432) (-3372373672476118) 948489833231460 3378892306575760 (-9899422555688952)=true:=by decide+kernel
theorem Dyx (q:ℕ) (hq:q=1\/q=2)
  {t n₀ LG Lc E f Ts MW:ℤ}
  (hNo:1000000*t+2284487*n₀+1142110*LG<=1125920*Lc+108072*MW+285001999999)
  (CEl:2*Lc+265680<=t+4*n₀+2*LG)
  (hG:t+4*n₀+2*LG<=2*Lc+285680)
  (Sf:0<=n₀)
  (TI:0<=LG)
  (hf:0<=f)
  (hr:0<=Ts)
  (DIa:E<=0+8000)
  (BNW:4000000*t+6291243*n₀+3002490*LG+113582*f+449342*Ts<=3936928*Lc+283376*E+1003588*MW+1051556877951)
  (BNX:3936928*Lc+279000*E+1003588*MW+1049008051840<=4000250*t+6291493*n₀+3014740*LG+56791*f+224671*Ts)
  (BQp:3936928*Lc+271000*E+979588*MW+1053202355840<=4000250*t+6291493*n₀+3014740*LG+56791*f+224671*Ts)
  (C5z:Ts<=LG)
  (GWR:393693*Lc+728414*E+850122*MW+1101014800000<=4000000*t+11839362*n₀+5727531*LG+107903*f+426875*Ts)
  (GWS:393693*Lc+38338*E+1250057*MW+1101013489280<=4000000*t+11839362*n₀+5727531*LG+107903*f+426875*Ts):
  cfg.AVA q t n₀ LG Lc E f Ts MW:=by
 unfold BP76Core.SG.AVA
 refine ⟨?_,?_,?_⟩
 .exact BP76Core.AVy _aw n₀ LG Lc E f MW (by linarith)
 .exact BP76Core.AVz _aw t n₀ LG Lc E f MW (by linarith)
 rcases hq with rfl | rfl
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.UH AKD];linarith
  .rw [BP76Core.UH AKE];linarith
  .rw [BP76Core.UH AKF];linarith
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.UH AKG];linarith
  .rw [BP76Core.UH AKH];linarith
  .rw [BP76Core.UH AKI];linarith
theorem IaF (q:ℕ) (hq:q=1\/q=2)
  {t n₀ LG Lc E f Ts MW:ℤ}
  (hNo:1000000*t+2284487*n₀+1142110*LG<=1125920*Lc+108072*MW+285001999999)
  (CEl:2*Lc+265680<=t+4*n₀+2*LG)
  (hG:t+4*n₀+2*LG<=2*Lc+285680)
  (Sf:0<=n₀)
  (TI:0<=LG)
  (hn3:0<=Lc)
  (hf:0<=f)
  (hr:0<=Ts)
  (Bmi:0<=MW)
  (DIa:E<=0+8000)
  (BNW:4000000*t+6291243*n₀+3002490*LG+113582*f+449342*Ts<=3936928*Lc+283376*E+1003588*MW+1051556877951)
  (BNX:3936928*Lc+283376*E+1003588*MW+1049008051840<=4000250*t+6291493*n₀+3014740*LG+56791*f+224671*Ts)
  (C5z:Ts<=LG)
  (HUd:393693*Lc+586210*E+1659760*MW+1101014013568<=4000000*t+11839362*n₀+4862060*LG+107903*f+426875*Ts)
  (HUe:393693*Lc+38338*E+763068*MW+1101014013568<=4000000*t+6350769*n₀+2779489*LG+5679*f+22467*Ts)
  (HUf:393693*Lc+38338*E+1689698*MW+1101014800000<=4000000*t+7440737*n₀+5727531*LG+107903*f+426875*Ts)
  (GUy:393693*Lc+38338*E+100359*MW+1101014537856<=4000000*t+5516103*n₀+2257692*LG+107903*f+426875*Ts)
  (GUz:393693*Lc+38338*E+100359*MW+1101015062144<=4000000*t+5189310*n₀+5727531*LG+107903*f+426875*Ts)
  (GU0:7480163*Lc+38338*E+100359*MW+1101014013568<=4000000*t+5419336*n₀+3014291*LG+107903*f+426875*Ts):
  cfg.AVA q t n₀ LG Lc E f Ts MW:=by
 unfold BP76Core.SG.AVA
 refine ⟨?_,?_,?_⟩
 .exact BP76Core.AVy _aw n₀ LG Lc E f MW (by linarith)
 .exact BP76Core.AVz _aw t n₀ LG Lc E f MW (by linarith)
 rcases hq with rfl | rfl
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.UH AKD];linarith
  .rw [BP76Core.UH AKE];linarith
  .rw [BP76Core.UH AKF];linarith
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.UH AKG];linarith
  .rw [BP76Core.UH AKH];linarith
  .rw [BP76Core.UH AKI];linarith
theorem IaE (q:ℕ) (hq:q=1\/q=2)
  {t n₀ LG Lc E f Ts MW:ℤ}
  (hNo:1000000*t+2284487*n₀+1142110*LG<=1125920*Lc+108072*MW+285001999999)
  (CEl:2*Lc+265680<=t+4*n₀+2*LG)
  (hG:t+4*n₀+2*LG<=2*Lc+285680)
  (Sf:0<=n₀)
  (TI:0<=LG)
  (hn3:0<=Lc)
  (hf:0<=f)
  (hr:0<=Ts)
  (DIa:E<=0+8000)
  (BNW:4000000*t+6291243*n₀+3002490*LG+113582*f+449342*Ts<=3936928*Lc+283376*E+1003588*MW+1051556877951)
  (BNX:3936928*Lc+274000*E+1003588*MW+1049008051840<=4000250*t+6291493*n₀+3014740*LG+56791*f+224671*Ts)
  (BQp:3936928*Lc+344000*E+913588*MW+1049008051840<=4000250*t+6291493*n₀+2984740*LG+76791*f+244671*Ts)
  (C5z:Ts<=LG)
  (HZ4:393693*Lc+728414*E+1782685*MW+1101015586432<=4000000*t+7271588*n₀+4827139*LG+5679*f+22467*Ts)
  (GYH:393693*Lc+38338*E+611756*MW+1101013751424<=4000000*t+11839362*n₀+1850984*LG+107903*f+426875*Ts)
  (GYI:7480163*Lc+38338*E+100359*MW+1101014275712<=4000000*t+5530656*n₀+1514610*LG+107903*f+426875*Ts):
  cfg.AVA q t n₀ LG Lc E f Ts MW:=by
 unfold BP76Core.SG.AVA
 refine ⟨?_,?_,?_⟩
 .exact BP76Core.AVy _aw n₀ LG Lc E f MW (by linarith)
 .exact BP76Core.AVz _aw t n₀ LG Lc E f MW (by linarith)
 rcases hq with rfl | rfl
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.UH AKD];linarith
  .rw [BP76Core.UH AKE];linarith
  .rw [BP76Core.UH AKF];linarith
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.UH AKG];linarith
  .rw [BP76Core.UH AKH];linarith
  .rw [BP76Core.UH AKI];linarith
theorem IZe (q:ℕ) (hq:q=1\/q=2)
  {t n₀ LG Lc E f Ts MW:ℤ}
  (hNo:1000000*t+2284487*n₀+1142110*LG<=1125920*Lc+108072*MW+285001999999)
  (Dbl:f<=LG+E)
  (CEl:2*Lc+265680<=t+4*n₀+2*LG)
  (hG:t+4*n₀+2*LG<=2*Lc+285680)
  (Sf:0<=n₀)
  (TI:0<=LG)
  (hn3:0<=Lc)
  (hf:0<=f)
  (hr:0<=Ts)
  (DIa:E<=0+8000)
  (BNX:3936928*Lc+283376*E+1003588*MW+1048483763840<=4000125*t+6226368*n₀+3014615*LG+56791*f+224671*Ts)
  (BQp:3936928*Lc+348376*E+933588*MW+1048483763840<=4000125*t+6226368*n₀+2964615*LG+76791*f+244671*Ts)
  (C5z:Ts<=LG)
  (HUb:4364467*Lc+38338*E+1088896*MW+1048580494976<=4000000*t+5816317*n₀+2909609*LG+107903*f+426875*Ts)
  (HUc:393693*Lc+728414*E+1906817*MW+1048580757120<=4000000*t+6939399*n₀+4130273*LG+107903*f+22467*Ts)
  (GUx:4477129*Lc+728414*E+1015240*MW+1048580232832<=4000000*t+5761439*n₀+2880727*LG+107903*f+22467*Ts):
  cfg.AVA q t n₀ LG Lc E f Ts MW:=by
 unfold BP76Core.SG.AVA
 refine ⟨?_,?_,?_⟩
 .exact BP76Core.AVy _aw n₀ LG Lc E f MW (by linarith)
 .exact BP76Core.AVz _aw t n₀ LG Lc E f MW (by linarith)
 rcases hq with rfl | rfl
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.UH AKD];linarith
  .rw [BP76Core.UH AKE];linarith
  .rw [BP76Core.UH AKF];linarith
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.UH AKG];linarith
  .rw [BP76Core.UH AKH];linarith
  .rw [BP76Core.UH AKI];linarith
theorem uzB {Kc Kl:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2)
  (f:Model Kc Kl q) (ACs:5242874<=f.WF) (ALl:f.WF<=5671550)
  (height:UT q f.F<=42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (Kw:∀ i,f.k i<=3) (ev:VF f+3*(three f).card<=289413)
  (BIY:count f.k 1<=262535) (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native:∀ z∈S,Nonempty (yK f z (P z) (Az z)))
  (AFp:∀ z∈S,(3172:ℤ)*VJ f.WF f.k (Az z)+2*(130:ℤ)*(((uhD f).card:ℤ)-(Az z ∩ uhD f).card)<=160679999+1)
  (AN3:AYk f den marks):
  AFe Kc Kl q S P Az (5940000000000000000*q-500000000*q-ASq q-ASp q):=
 BP76Core.Dmd cert hq f ACs ALl height den red Kw ev BIY S P Az native AFp AN3
end ProximityPrize.SubmissionBinaryLower.ufn.uADfEarlydirectrefund076
namespace ProximityPrize.SubmissionBinaryLower.ufn.uADfEarlydirectrefund376
open ubl (wY N)
open udo (AQc)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucb ubx ucV ucT.Weighted ucZ udR uzs uld ueS ucK
open ucF (MG)
open udH (AOD)
open udj (three)
open udD (VJ)
open ucg (count)
open ucu (VF)
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem Bcu:
  PU 1048575 3104 6274 3105=![4822065,9978459840,0,10463158537498080,24360848864929904760,0,0,0]:=
 AGC (by decide+kernel)
private theorem Bcv:
  PU 1048575 3104 6274 6275=![14663330,56129072850,0,58855522303275470,259938313319988307620,0,0,0]:=AGB Bcu (by decide+kernel)
private theorem Bcw:
  PU 1048575 3104 6274 9379=![19480738,91340311858,4986821216,95777137277265598,532508415915907267468,40923890249104896776,39028111349024,7740795039840]:=AI6 Bcv (by decide+kernel)
theorem ufc:
  PU 1048575 3104 6274 9379=![19480738,91340311858,4986821216,95777137277265598,532508415915907267468,40923890249104896776,39028111349024,7740795039840]:=
 Bcw
private theorem Bcq:
  PU 1048575 3103 6270 3104=![4818960,9968821920,0,10453052460353040,24329479601471700600,0,0,0]:=
 AGC (by decide+kernel)
private theorem Bcr:
  PU 1048575 3103 6270 6270=![14644641,56016876718,0,58737876278077843,259222337050277219410,0,0,0]:=AGB Bcq (by decide+kernel)
private theorem Bcs:
  PU 1048575 3103 6270 6271=![14647744,56036332528,0,58758277149235840,259350250512437860600,0,0,0]:=AG9 Bcr (by decide+kernel)
private theorem Bct:
  PU 1048575 3103 6270 9373=![19462048,91204019313,4982000705,95634224360627007,531423257646573495830,40860818118713018140,38967961006557,7730816586207]:=AI6 Bcs (by decide+kernel)
private theorem CCs:
  PU 1048575 3103 6270 9374=![19462049,91204028686,4982003808,95634234188917379,531423349767139152586,40860848615898042456,38967990090976,7730826214816]:=AG9 Bct (by decide+kernel)
theorem ufa:
  PU 1048575 3103 6270 9374=![19462049,91204028686,4982003808,95634234188917379,531423349767139152586,40860848615898042456,38967990090976,7730826214816]:=
 CCs
private abbrev cfg:BP76Core.SG:=
 ⟨1959,3104,1145,584,83,6274,18690,20255419511,265083375,597159295,597289663,5939915999411919616,
  ⟨true,968,10893629630,119,128,427957,9943723770,20835256248,0,0⟩,⟨true,968,10893629630,119,128,427957,9943723770,36699737821,0,0⟩,
  19480738,91340311858,4986821216,95777137277265598,532508415915907267468,40923890249104896776,39028111349024,7740795039840,
  19462049,91204028686,4982003808,95634234188917379,531423349767139152586,40860848615898042456,38967990090976,7730826214816,
  4940675,81433992695,
  7196131668,18814395452457,7204125203,18839468246500,7212123800,18864563761330,7214043620,18873028887650,19913567663,65632317995002,19947281760,65776784052600,12784596824,37834792663772,12748002190,37697777104295,7895838156,21037208529561,7876912940,20973871907170,7885330024,21000871920626⟩
private theorem cert:BP76Core.Cert cfg:=
 ⟨ufc,ufa,by decide+kernel,by decide+kernel,by decide,by decide+kernel,
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel),
  ubt.O3 (by decide+kernel)⟩
abbrev Aek {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (MW:ℕ) (marks:Bool:=true):Prop:=
 cfg.Aek f MW marks
abbrev AYk {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (d:K[X][X]) (marks:Bool:=true):Prop:=
 cfg.AYk f d marks
theorem uzX {Kc Kl:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2) (f:Model Kc Kl q)
  (ACs:5242874<=f.WF) (height:UT q f.F<=42*q) (Kw:∀ i,f.k i<=3)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (pass:Aek f d.natDegree marks):AYk f d marks:=
 BP76Core.uzX cert hq f ACs height Kw d red pass
private theorem _aw:cfg.checkAW 9833536350 3104 9828293475 3103 10588031959 (-2290) (-1122) 166=true:=by decide+kernel
private theorem AKD:cfg.checkRM 1 5 0 (-3055246225167330196624) 11621852178218573 18316060811031338 8763237975031544 (-10061315824728280) (-783539265747740) 200503426169416 631844696548864 (-2876724758585760)=true:=by decide+kernel
private theorem AKE:cfg.checkRM 1 42 0 (-3056634401147452323940) 11621851458122760 18316486551750230 8763664307646614 (-10060458667100664) (-783112341611080) 200382486313814 631844696548864 (-2876909092726656)=true:=by decide+kernel
private theorem AKF:cfg.checkRM 1 42 37 (-3057155555394209856468) 11621667123981864 18316894730730070 8764072486626454 (-10060258677224952) (-782704162631240) 200352897793878 631844696548864 (-2876540246200768)=true:=by decide+kernel
private theorem AKG:cfg.checkRM 2 10 0 (-6110492445218487753558) 23243704336975097 36632121591390582 17526475935388188 (-20122631632607778) (-1567078530183310) 401006852003014 1263689392039644 (-5753449512354112)=true:=by decide+kernel
private theorem AKH:cfg.checkRM 2 84 0 (-6113268797178732008190) 23243702896783471 36632973072828366 17527328600618328 (-20120917317352546) (-1566224681909990) 400764972291810 1263689392039644 (-5753818180635904)=true:=by decide+kernel
private theorem AKI:cfg.checkRM 2 84 74 (-6114311105672247073246) 23243334228501679 36633789430788046 17528144958578008 (-20120517337601122) (-1565408323950310) 400705795251938 1263689392039644 (-5753080487584128)=true:=by decide+kernel
theorem Dyx (q:ℕ) (hq:q=1\/q=2)
  {t n₀ LG Lc E f Ts MW:ℤ}
  (M5:-1*Lc<=0)
  (hNo:1000000*t+2284487*n₀+1142110*LG<=1125920*Lc+108072*MW+285001999999)
  (Fov:2*E<=t+MW)
  (C1K:16*Lc+E+2097176<=8*t+12*n₀+7*LG)
  (Sf:0<=n₀)
  (TI:0<=LG)
  (hf:0<=f)
  (hr:0<=Ts)
  (EzR:0+45000<=E)
  (BNW:4000000*t+6291243*n₀+3002490*LG+113582*f+449342*Ts<=3936928*Lc+283376*E+1003588*MW+1051556877951)
  (BNX:3936928*Lc+279000*E+1003588*MW+1049008051840<=4000250*t+6291493*n₀+3014740*LG+56791*f+224671*Ts)
  (BQp:3936928*Lc+271000*E+979588*MW+1053202355840<=4000250*t+6291493*n₀+3014740*LG+56791*f+224671*Ts)
  (C5z:Ts<=LG)
  (GWR:393693*Lc+728414*E+850122*MW+1101014800000<=4000000*t+11839362*n₀+5727531*LG+107903*f+426875*Ts)
  (GWS:393693*Lc+38338*E+1250057*MW+1101013489280<=4000000*t+11839362*n₀+5727531*LG+107903*f+426875*Ts):
  cfg.AVA q t n₀ LG Lc E f Ts MW:=by
 unfold BP76Core.SG.AVA
 refine ⟨?_,?_,?_⟩
 .exact BP76Core.AVy _aw n₀ LG Lc E f MW (by linarith)
 .exact BP76Core.AVz _aw t n₀ LG Lc E f MW (by linarith)
 rcases hq with rfl | rfl
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.UH AKD];linarith
  .rw [BP76Core.UH AKE];linarith
  .rw [BP76Core.UH AKF];linarith
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.UH AKG];linarith
  .rw [BP76Core.UH AKH];linarith
  .rw [BP76Core.UH AKI];linarith
theorem IaF (q:ℕ) (hq:q=1\/q=2)
  {t n₀ LG Lc E f Ts MW:ℤ}
  (BDv:Ts<=f)
  (hNo:1000000*t+2284487*n₀+1142110*LG<=1125920*Lc+108072*MW+285001999999)
  (C1K:16*Lc+E+2097176<=8*t+12*n₀+7*LG)
  (hG:t+4*n₀+2*LG<=2*Lc+318674)
  (Sf:0<=n₀)
  (TI:0<=LG)
  (hn3:0<=Lc)
  (hf:0<=f)
  (EzR:0+45000<=E)
  (BNW:4000000*t+6291243*n₀+3002490*LG+113582*f+449342*Ts<=3936928*Lc+283376*E+1003588*MW+1051556877951)
  (BNX:3936928*Lc+283376*E+1003588*MW+1049008051840<=4000250*t+6291493*n₀+3014740*LG+56791*f+224671*Ts)
  (C5z:Ts<=LG)
  (HUd:393693*Lc+586210*E+1659760*MW+1101014013568<=4000000*t+11839362*n₀+4862060*LG+107903*f+426875*Ts)
  (HUe:393693*Lc+38338*E+763068*MW+1101014013568<=4000000*t+6350769*n₀+2779489*LG+5679*f+22467*Ts)
  (HUf:393693*Lc+38338*E+1689698*MW+1101014800000<=4000000*t+7440737*n₀+5727531*LG+107903*f+426875*Ts)
  (GUy:393693*Lc+38338*E+100359*MW+1101014537856<=4000000*t+5516103*n₀+2257692*LG+107903*f+426875*Ts)
  (GUz:393693*Lc+38338*E+100359*MW+1101015062144<=4000000*t+5189310*n₀+5727531*LG+107903*f+426875*Ts)
  (GU0:7480163*Lc+38338*E+100359*MW+1101014013568<=4000000*t+5419336*n₀+3014291*LG+107903*f+426875*Ts):
  cfg.AVA q t n₀ LG Lc E f Ts MW:=by
 unfold BP76Core.SG.AVA
 refine ⟨?_,?_,?_⟩
 .exact BP76Core.AVy _aw n₀ LG Lc E f MW (by linarith)
 .exact BP76Core.AVz _aw t n₀ LG Lc E f MW (by linarith)
 rcases hq with rfl | rfl
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.UH AKD];linarith
  .rw [BP76Core.UH AKE];linarith
  .rw [BP76Core.UH AKF];linarith
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.UH AKG];linarith
  .rw [BP76Core.UH AKH];linarith
  .rw [BP76Core.UH AKI];linarith
theorem IaE (q:ℕ) (hq:q=1\/q=2)
  {t n₀ LG Lc E f Ts MW:ℤ}
  (BDv:Ts<=f)
  (hNo:1000000*t+2284487*n₀+1142110*LG<=1125920*Lc+108072*MW+285001999999)
  (C1K:16*Lc+E+2097176<=8*t+12*n₀+7*LG)
  (Sf:0<=n₀)
  (TI:0<=LG)
  (hn3:0<=Lc)
  (EzR:0+45000<=E)
  (BNW:4000000*t+6291243*n₀+3002490*LG+113582*f+449342*Ts<=3936928*Lc+283376*E+1003588*MW+1051556877951)
  (BNX:3936928*Lc+274000*E+1003588*MW+1049008051840<=4000250*t+6291493*n₀+3014740*LG+56791*f+224671*Ts)
  (BQp:3936928*Lc+344000*E+913588*MW+1049008051840<=4000250*t+6291493*n₀+2984740*LG+76791*f+244671*Ts)
  (C5z:Ts<=LG)
  (HZ4:393693*Lc+728414*E+1782685*MW+1101015586432<=4000000*t+7271588*n₀+4827139*LG+5679*f+22467*Ts)
  (GYH:393693*Lc+38338*E+611756*MW+1101013751424<=4000000*t+11839362*n₀+1850984*LG+107903*f+426875*Ts)
  (GYI:7480163*Lc+38338*E+100359*MW+1101014275712<=4000000*t+5530656*n₀+1514610*LG+107903*f+426875*Ts):
  cfg.AVA q t n₀ LG Lc E f Ts MW:=by
 unfold BP76Core.SG.AVA
 refine ⟨?_,?_,?_⟩
 .exact BP76Core.AVy _aw n₀ LG Lc E f MW (by linarith)
 .exact BP76Core.AVz _aw t n₀ LG Lc E f MW (by linarith)
 rcases hq with rfl | rfl
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.UH AKD];linarith
  .rw [BP76Core.UH AKE];linarith
  .rw [BP76Core.UH AKF];linarith
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.UH AKG];linarith
  .rw [BP76Core.UH AKH];linarith
  .rw [BP76Core.UH AKI];linarith
theorem IZe (q:ℕ) (hq:q=1\/q=2)
  {t n₀ LG Lc E f Ts MW:ℤ}
  (Lx:-1*Ts<=0)
  (hNo:1000000*t+2284487*n₀+1142110*LG<=1125920*Lc+108072*MW+285001999999)
  (C1K:16*Lc+E+2097176<=8*t+12*n₀+7*LG)
  (Sf:0<=n₀)
  (TI:0<=LG)
  (hn3:0<=Lc)
  (hf:0<=f)
  (EzR:0+45000<=E)
  (BNW:4000000*t+6291243*n₀+3002490*LG+113582*f+449342*Ts<=3936928*Lc+283376*E+1003588*MW+1051556877951)
  (BNX:3936928*Lc+283376*E+1003588*MW+1048483763840<=4000125*t+6226368*n₀+3014615*LG+56791*f+224671*Ts)
  (BQp:3936928*Lc+348376*E+933588*MW+1048483763840<=4000125*t+6226368*n₀+2964615*LG+76791*f+244671*Ts)
  (C5z:Ts<=LG)
  (HUb:4364467*Lc+38338*E+1088896*MW+1048580494976<=4000000*t+5816317*n₀+2909609*LG+107903*f+426875*Ts)
  (HUc:393693*Lc+728414*E+1906817*MW+1048580757120<=4000000*t+6939399*n₀+4130273*LG+107903*f+22467*Ts)
  (GUx:4477129*Lc+728414*E+1015240*MW+1048580232832<=4000000*t+5761439*n₀+2880727*LG+107903*f+22467*Ts):
  cfg.AVA q t n₀ LG Lc E f Ts MW:=by
 unfold BP76Core.SG.AVA
 refine ⟨?_,?_,?_⟩
 .exact BP76Core.AVy _aw n₀ LG Lc E f MW (by linarith)
 .exact BP76Core.AVz _aw t n₀ LG Lc E f MW (by linarith)
 rcases hq with rfl | rfl
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.UH AKD];linarith
  .rw [BP76Core.UH AKE];linarith
  .rw [BP76Core.UH AKF];linarith
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.UH AKG];linarith
  .rw [BP76Core.UH AKH];linarith
  .rw [BP76Core.UH AKI];linarith
theorem uzB {Kc Kl:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2)
  (f:Model Kc Kl q) (ACs:5242874<=f.WF) (ALl:f.WF<=5671550)
  (height:UT q f.F<=42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (Kw:∀ i,f.k i<=3) (ev:VF f+3*(three f).card<=289413)
  (BIY:count f.k 1<=262535) (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native:∀ z∈S,Nonempty (yK f z (P z) (Az z)))
  (AFp:∀ z∈S,(3104:ℤ)*VJ f.WF f.k (Az z)+2*(83:ℤ)*(((uhD f).card:ℤ)-(Az z ∩ uhD f).card)<=265083375+1)
  (AN3:AYk f den marks):
  AFe Kc Kl q S P Az (5940000000000000000*q-500000000*q-ASq q-ASp q):=
 BP76Core.Dmd cert hq f ACs ALl height den red Kw ev BIY S P Az native AFp AN3
end ProximityPrize.SubmissionBinaryLower.ufn.uADfEarlydirectrefund376
namespace ProximityPrize.SubmissionBinaryLower.ufn.vA
open ubQ.Jet60
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
def DDv:SK:=⟨6291243,3014490,3936928,979588,56791,271000,224671⟩
private theorem Kj {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:j=1):
 0<=316136*((8*a+20*ρ-8*τ))+1470912*(H)+314511*(y)-1480734*(τ)+13000*((SB 2 τ))+1562000*(φ)+56791*(i)+224671*(m)-979588*((a%2))+6291243:=by
 let _E:List Int:=[τ,a,y,ρ,H,t,a % 2,SB 2 τ,m,i,φ,τ/2,t/2]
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
 have KG:0<= -1-(316136*((8*a+20*ρ-8*τ))+1470912*(H)+314511*(y)-1480734*(τ)+13000*((SB 2 τ))+1562000*(φ)+56791*(i)+224671*(m)-979588*((a%2))+6291243):=OD bad64
 obtain Tj|Tj:=lt_or_ge (t/2) 0
 .exact _c8 _E 13 Mv MQ.1 PA.2 f6.1 f7 Tj
 .obtain Ko|Ko:=Ko
  .obtain RF|RF:=RF
   .exact VU _E 4 Ko.1 RF
   .obtain Vw|Vw:=lt_or_ge ρ (-1)
    .obtain SX|SX:=lt_or_ge t 2
     .exact _c8 _E 14 Mv Qf MQ.1 f6.1 f8 Vw SX
     .obtain hh5|hh5:=lt_or_ge (t/2) 1
      .exact _c3 _E 5 PA.2 SX hh5
      .exact _c8 _E 15 KG SU MX Mv Ko.1 Ko.2 RF Vu Z9 f4.2 f6.2 f9 hh5
    .exact _c8 _E 16 KG SU MX Mv Qf Ko.1 Ko.2 Vu f5 f6.2 f9 Tj Vw
  .obtain tH|tH|tH|tH|tH|tH|tH|tH|tH|tH|tH|tH:=tH
   .exact VU _E 21 Ko.1 tH
   .exact _c8 _E 17 Mv Ko.2 tH f6.1 f7
   .exact _c8 _E 18 Qf Ko.1 tH f7
   .exact _c8 _E 19 Qf Ko.1 Ko.2 tH f7
   .exact _c8 _E 20 Mv MQ.2 Ko.1 tH f6.1 f7
   .exact _c8 _E 21 Mv Qf Ko.1 Ko.2 tH f6.1 f7
   .obtain Vw|Vw:=lt_or_ge (τ/2) 1
    .exact VU _E 20 Pt.2 Ko.1 Vw
    .obtain Uw|Uw|Uw:=Uw
     .exact VU _E 21 Ko.1 Uw
     .obtain AZL|AZL|AZL|AZL:=AZL
      .exact VU _E 4 AZL Ko.1
      .exact _c8 _E 22 KG SU MX AZL Mv MQ.2 Uw Z9 tH f4.2 f9
      .exact _c8 _E 23 KG SU MX AZL Mv MQ.2 Uw Z9 tH f4.2 f9
      .exact _c8 _E 24 KG SU MX AZL Mv MQ.2 Uw Z9 tH f4.2 f9
     .exact _c8 _E 25 KG SU MX Pt.1 Mv MQ.2 Uw Z9 tH f4.2 f9 Vw
   .obtain Uw|Uw|Uw:=Uw
    .exact VU _E 21 Ko.1 Uw
    .exact _c8 _E 26 KG SU MX Mv MQ.2 Ko.1 Uw tH f4.2 f5 f6.2 f9
    .exact _c8 _E 27 KG SU MX Mv Qf MQ.2 Ko.1 Uw tH f5 f6.2 f9
   .exact _c8 _E 28 KG SU MX Mv Qf Ko.1 Ko.2 tH f4.2 f5 f6.2 f9
   .obtain Uw|Uw|Uw:=Uw
    .exact VU _E 21 Ko.1 Uw
    .exact _c8 _E 29 KG SU MX Mv MQ.2 Ko.1 Uw Z9 tH f4.2 f9
    .exact _c8 _E 30 KG SU MX Mv Qf MQ.2 Ko.1 Uw tH f4.2 f9
   .exact _c8 _E 31 KG SU MX Mv Qf MQ.2 Ko.1 tH f4.2 f9
   .obtain Uw|Uw|Uw:=Uw
    .exact VU _E 21 Ko.1 Uw
    .obtain ADO|ADO|ADO:=ADO
     .exact _c9 _E 0 KG SU MX ADO Mv MQ.2 Uw Z9 tH f4.2 f9
     .obtain AZL|AZL|AZL|AZL:=AZL
      .exact VU _E 4 AZL Ko.1
      .exact _c9 _E 1 KG SU MX ADO AZL Mv MQ.2 Uw tH f4.2 f9
      .exact _c9 _E 2 KG SU MX ADO AZL Mv MQ.2 Z9 tH f4.2 f9
      .exact _c9 _E 3 KG SU MX ADO AZL Mv MQ.2 Z9 tH f4.2 f9
     .obtain AZL|AZL|AZL|AZL:=AZL
      .exact VU _E 4 AZL Ko.1
      .exact _c9 _E 4 KG SU MX AZL Mv MQ.2 Uw Z9 tH f4.2 f9
      .exact _c9 _E 5 KG SU MX AZL Mv MQ.2 Uw Z9 tH f4.2 f9
      .exact _c9 _E 6 KG SU MX AZL Mv MQ.2 Uw Z9 tH f4.2 f9
    .exact _c9 _E 7 KG SU MX Mv MQ.2 Ko.1 Uw tH f4.2 f5 f9
private theorem L5 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:j=1):
 0<=316136*((8*a+20*ρ-8*τ))+1470912*(H)+314511*(y)-1480734*(τ)+13000*((SB 2 τ))+1562000*(φ)+56791*(i)+224671*(m)-979588*((a%2))+3014490:=by
 let _E:List Int:=[τ,a,y,ρ,H,t,a % 2,SB 2 τ,m,i,φ,τ/2,t/2,a/2,(a+y+ρ -2*τ)/2,0,0,0,0,0,0,0,0,0,ρ/2]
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
 have KG:0<= -1-(316136*((8*a+20*ρ-8*τ))+1470912*(H)+314511*(y)-1480734*(τ)+13000*((SB 2 τ))+1562000*(φ)+56791*(i)+224671*(m)-979588*((a%2))+3014490):=OD bad64
 obtain Tj|Tj:=lt_or_ge t 0
 .exact VU _E 0 Mv MQ.1 f6.1 f7 Tj
 .obtain Ko|Ko:=Ko
  .obtain hh2|hh2:=lt_or_ge (t/2) 0
   .exact _c3 _E 2 yQ.2 Tj hh2
   .obtain PA|PA:=PA
    .obtain SX|SX:=lt_or_ge ρ 0
     .obtain hh5|hh5:=lt_or_ge (ρ/2) 0
      .obtain hh6|hh6:=lt_or_ge φ 0
       .obtain hh7|hh7:=lt_or_ge a 2
        .exact VU _E 1 PA f8 SX hh7
        .obtain hh8|hh8:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
         .exact _c3 _E 3 MQ.1 Ko.1 PA Rm.2 hh7 hh8
         .obtain hh9|hh9:=lt_or_ge (2*a+5*ρ-2*τ) 1
          .obtain vB|vB:=lt_or_ge ρ (-1)
           .obtain VQ|VQ:=VQ
            .obtain hh12|hh12:=lt_or_ge t 2
             .exact _c3 _E 4 Mv MQ.1 PA f6.1 f8 vB hh12
             .obtain hh13|hh13:=lt_or_ge (t/2) 1
              .exact _c3 _E 5 yQ.2 hh12 hh13
              .obtain hh14|hh14:=lt_or_ge (2*a+5*ρ-2*τ) (-1)
               .exact VU _E 23 PA hh14
               .obtain hh15|hh15:=lt_or_ge ((a+y+ρ-2*τ)/2) 2
                .exact _c3 _E 6 MQ.1 Ko.1 PA Rm.2 vB hh15
                .obtain hh16|hh16:=lt_or_ge (ρ/2) (-1)
                 .obtain Vu|Vu|Vu|Vu|Vu|Vu|Vu:=Vu
                  .obtain hh18|hh18:=lt_or_ge (a/2) 4
                   .exact _c3 _E 7 ZO.2 Vu f3.1 f4.2 f8 hh16 hh18
                   .obtain hh19|hh19:=lt_or_ge t 4
                    .exact VU _E 12 Mv MQ.1 f3.2 f4.1 f6.1 hh18 hh19
                    .obtain BzM|BzM:=lt_or_ge (t/2) 2
                     .exact _c3 _E 8 yQ.2 hh19 BzM
                     .obtain C9j|C9j:=lt_or_ge (a/2) 5
                      .exact _c9 _E 8 KG SU MX Ko.1 Ko.2 Vu f3.1 XJ f4.2 f6.2 f9 BzM C9j hh6
                      .obtain hh22|hh22:=lt_or_ge H 0
                       .obtain hh23|hh23:=lt_or_ge (a/2) 6
                        .obtain hh24|hh24:=lt_or_ge ρ (-4)
                         .exact _c3 _E 10 Vu f3.1 f4.2 f8 hh23 hh24
                         .exact _c9 _E 9 KG SU MX Ko.1 Ko.2 f3.2 XJ f6.2 f9 BzM C9j hh22 hh24 hh6
                        .exact _c3 _E 12 VQ f3.2 f4.1 hh23 hh9
                       .exact _c9 _E 10 KG SU MX MQ.1 Ko.1 VQ f3.2 Zc f4.2 f9 C9j hh22
                  .exact _c3 _E 14 Vu hh14
                  .exact VU _E 4 Ko.1 Vu
                  .exact _c3 _E 15 Vu f8
                  .obtain hh18|hh18:=lt_or_ge (a/2) 4
                   .exact _c3 _E 16 Vu f3.1 f4.2 hh18
                   .obtain hh19|hh19:=lt_or_ge (t/2) 2
                    .exact _c3 _E 17 Mv MQ.1 Vu yQ.2 f6.1 hh19
                    .obtain BzM|BzM:=lt_or_ge ρ (-4)
                     .exact _c3 _E 18 VQ f8 BzM hh9
                     .exact _c9 _E 11 KG SU MX Ko.1 Ko.2 VQ XJ f4.2 f6.2 f9 hh19 BzM hh6
                  .exact _c3 _E 20 ZO.2 PA Vu f8 hh16
                  .exact _c9 _E 12 KG SU MX MQ.1 Ko.1 PA Vu Zc f4.2 f9
                 .exact _c9 _E 13 KG SU MX ZO.1 Mv Ko.2 Rm.1 Zc f4.2 f8 f9 hh15 hh16
            .first | linarith only[KG,SU,MX,MQ,VQ,PA,Zc,f4,f8,f9,vB] | (unfold SB W5 at bad64;split_ifs at bad64<;>omega)
           .exact _c9 _E 14 KG SU MX Mv Ko.2 Rm.1 Zc f4.2 f8 f9 vB hh8
          .exact _c9 _E 15 KG SU MX Mv MQ.1 Ko.1 Zc f4.2 f9 hh9
       .obtain hh7|hh7:=lt_or_ge a 2
        .exact VU _E 1 PA f8 SX hh7
        .obtain hh8|hh8:=lt_or_ge t 1
         .exact VU _E 2 Mv MQ.1 f6.1 hh7 hh8
         .obtain hh9|hh9:=lt_or_ge (a/2) 1
          .exact VU _E 25 f3.1 f4.2 hh7 hh9
          .obtain vB|vB:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
           .exact _c9 _E 16 KG SU MX MQ.1 Ko.1 PA f3.2 Rm.2 f6.2 f9 vB hh6 hh8 hh9
           .obtain AGi|AGi:=lt_or_ge (a/2) 2
            .exact _c9 _E 17 KG SU MX Mv Ko.2 f3.1 Rm.1 f4.2 f8 f9 vB AGi hh6
            .obtain hh12|hh12:=lt_or_ge t 2
             .exact _c3 _E 27 Mv MQ.1 f3.2 f4.1 f6.1 AGi hh12
             .obtain VQ|VQ:=VQ
              .obtain hh14|hh14:=lt_or_ge (t/2) 1
               .exact _c3 _E 5 yQ.2 hh12 hh14
               .obtain hh15|hh15:=lt_or_ge a 5
                .exact _c9 _E 18 KG SU MX Ko.1 Ko.2 PA f3.2 f6.2 f9 AGi hh12 hh15 hh6
                .obtain hh16|hh16:=lt_or_ge ((a+y+ρ-2*τ)/2) 2
                 .exact VU _E 9 MQ.1 Ko.1 PA Rm.2 hh15 hh16
                 .obtain hh17|hh17:=lt_or_ge (2*a+5*ρ-2*τ) 0
                  .obtain Vu|Vu|Vu|Vu|Vu|Vu|Vu:=Vu
                   .exact _c3 _E 29 Vu hh17
                   .exact _c3 _E 30 Ko.2 VQ Vu Rm.1 f8 hh16
                   .exact VU _E 4 Ko.1 Vu
                   .exact _c3 _E 15 Vu f8
                   .exact _c3 _E 31 VQ Vu hh17
                   .exact _c9 _E 19 KG SU MX Mv Ko.2 Vu Rm.1 f4.2 f8 f9 hh16 hh6
                   .exact _c9 _E 20 KG SU MX MQ.1 Ko.1 PA Vu f4.2 f9 hh6
                  .exact _c9 _E 21 KG SU MX Mv MQ.1 Ko.1 f4.2 f9 hh17 hh6
              .exact _c9 _E 22 KG SU MX MQ.1 Ko.1 VQ PA f3.2 f6.2 f9 AGi hh12 hh6
      .exact _c4 _E 4 ZO.1 SX hh5
     .exact _c9 _E 23 KG SU MX Ko.1 Ko.2 Zc f4.2 f6.2 f7 f9 Tj SX
    .exact VU _E 4 Ko.1 PA.2
  .obtain PA|PA:=PA
   .obtain Vw|Vw:=lt_or_ge (τ/2) 1
    .exact VU _E 20 Pt.2 Ko.1 Vw
    .obtain Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc:=Sc
     .exact VU _E 21 Ko.1 Sc
     .exact _c1 _E 25 Sc Tj
     .exact _c4 _E 6 Pt.1 PA Sc f7 Vw
     .exact _c4 _E 7 Ko.1 Ko.2 PA Sc f7
     .exact _c1 _E 28 Pt.1 MQ.2 Sc Tj Vw
     .exact _c4 _E 8 Pt.1 PA Sc f7 Tj Vw
     .obtain hh5|hh5:=lt_or_ge t 2
      .exact _c9 _E 24 KG SU MX Pt.1 Mv MQ.2 Zc f4.2 Sc f6.1 f9 Vw hh5
      .obtain hh6|hh6:=lt_or_ge (t/2) 1
       .exact _c3 _E 5 yQ.2 hh5 hh6
       .obtain Uw|Uw|Uw:=Uw
        .exact VU _E 21 Ko.1 Uw
        .obtain hh8|hh8:=lt_or_ge a 4
         .exact _c9 _E 25 KG SU MX Pt.1 MQ.2 XJ f4.2 Sc f6.2 f9 Vw hh5 hh6 hh8
         .obtain hh9|hh9:=lt_or_ge (a/2) 2
          .exact _c4 _E 11 f3.1 f4.2 hh8 hh9
          .obtain Om|Om|Om|Om:=Om
           .exact VU _E 21 Ko.1 Om
           .obtain AGi|AGi:=lt_or_ge t 3
            .exact _c9 _E 26 KG SU MX Mv MQ.2 Om f3.2 XJ Sc f6.1 f9 AGi hh6 hh9
            .obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
             .obtain hh13|hh13:=lt_or_ge t 4
              .obtain hh14|hh14:=lt_or_ge ρ 0
               .exact _c4 _E 13 Mv Ko.2 Uw Rm.2 f6.1 hh12 hh13 hh14
               .exact _c9 _E 27 KG SU MX Mv MQ.2 Zc f4.2 Sc f6.2 f9 AGi hh14
              .exact _c9 _E 28 KG SU MX MQ.2 Om Uw Zc f4.2 Sc f6.2 f9 hh13
             .exact _c9 _E 29 KG SU MX Pt.1 Mv MQ.2 Om Rm.1 Zc f4.2 f9 hh12 Vw
           .first | linarith only[KG,SU,MX,Pt,Mv,Om,XJ,Zc,f4,f6,f9,Vw,hh6] | (unfold SB W5 at bad64;split_ifs at bad64<;>omega)
           .exact _c9 _E 30 KG SU MX Pt.1 Mv MQ.2 Om f3.2 XJ f4.2 f6.2 f9 Vw hh6 hh9
        .obtain hh8|hh8:=lt_or_ge a 4
         .exact _c9 _E 25 KG SU MX Pt.1 MQ.2 XJ f4.2 Sc f6.2 f9 Vw hh5 hh6 hh8
         .obtain hh9|hh9:=lt_or_ge (a/2) 2
          .exact _c4 _E 11 f3.1 f4.2 hh8 hh9
          .obtain vB|vB:=lt_or_ge t 3
           .exact _c9 _E 31 KG SU MX Mv MQ.2 Uw f3.2 XJ Sc f6.1 f9 vB hh6 hh9
           .obtain AGi|AGi:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
            .obtain hh12|hh12:=lt_or_ge τ 3
             .exact AUM _E 0 KG SU MX Ko.2 Uw f3.2 Rm.2 Zc f9 AGi hh12 hh8 hh9
             .obtain hh13|hh13:=lt_or_ge (τ/2) 2
              .exact VU _E 27 Pt.2 hh12 hh13
              .exact AUM _E 1 KG SU MX Pt.1 Mv MQ.2 Uw Zc f4.2 Sc f9 hh13
            .exact AUM _E 2 KG SU MX Pt.1 Mv MQ.2 Uw Rm.1 Zc f4.2 f9 AGi Vw
     .obtain hh5|hh5:=lt_or_ge ρ 1
      .obtain Uw|Uw|Uw:=Uw
       .exact VU _E 21 Ko.1 Uw
       .exact AUM _E 3 KG SU MX Pt.1 Mv MQ.2 Uw f4.2 Sc f6.2 f9 Vw hh5
       .obtain hh7|hh7:=lt_or_ge φ 2
        .exact AUM _E 4 KG SU MX Pt.1 MQ.2 PA f4.2 Sc f6.2 f9 Vw hh5 hh7
        .first | linarith only[KG,SU,MX,Pt,Ko,Uw,PA,f4,f9,Vw,hh5,hh7] | (unfold SB W5 at bad64;split_ifs at bad64<;>omega)
      .exact AUM _E 5 KG SU MX Mv MQ.2 PA Sc f5 f6.2 f7 f9 hh5
     .exact AUM _E 6 KG SU MX Pt.1 Mv Ko.2 PA f4.2 Sc f6.2 f9 Tj Vw
     .obtain VQ|VQ:=VQ
      .obtain Uw|Uw|Uw:=Uw
       .exact VU _E 21 Ko.1 Uw
       .exact AUM _E 7 KG SU MX Pt.1 Mv MQ.2 Uw Zc f4.2 Sc f9 Vw
       .exact AUM _E 8 KG SU MX Pt.1 Mv MQ.2 Uw VQ f4.2 Sc f9 Vw
      .exact AUM _E 9 KG SU MX Pt.1 Mv MQ.2 VQ PA f4.2 Sc f9 Vw
     .exact AUM _E 10 KG SU MX Pt.1 Mv MQ.2 PA f4.2 Sc f9 Vw
     .obtain Uw|Uw|Uw:=Uw
      .exact VU _E 21 Ko.1 Uw
      .obtain hh6|hh6:=lt_or_ge (2*a+5*ρ-2*τ) 1
       .exact AUM _E 11 KG SU MX Pt.1 Mv MQ.2 Uw f4.2 Sc f9 Vw hh6
       .obtain Om|Om|Om|Om:=Om
        .exact VU _E 21 Ko.1 Om
        .obtain hh8|hh8:=lt_or_ge (a/2) 2
         .obtain hh9|hh9:=lt_or_ge t 2
          .exact AUM _E 12 KG SU MX Pt.1 Mv MQ.2 f4.2 Sc f6.1 f9 Vw hh6 hh9
          .exact AUM _E 13 KG SU MX Pt.1 MQ.2 Uw f3.1 f4.2 Sc f6.2 f9 Vw hh8 hh9
         .obtain hh9|hh9:=lt_or_ge ρ 0
          .exact AUM _E 14 KG SU MX Pt.1 Ko.2 Om Uw Zc f4.2 f9 Vw hh9
          .exact AUM _E 15 KG SU MX Mv MQ.2 Uw f3.2 f4.2 Sc f9 hh8 hh9
        .exact AUM _E 16 KG SU MX Pt.1 Mv MQ.2 Om Zc f4.2 Sc f9 Vw
        .exact AUM _E 17 KG SU MX Pt.1 Mv MQ.2 Om Zc f4.2 Sc f9 Vw
      .obtain hh6|hh6:=lt_or_ge H 0
       .obtain hh7|hh7:=lt_or_ge a 1
        .exact AUM _E 18 KG SU MX Pt.1 Mv MQ.2 PA Sc f5 f9 Vw hh7
        .obtain hh8|hh8:=lt_or_ge t 1
         .exact _c5 _E 6 Mv Ko.2 f6.1 hh7 hh8
         .obtain hh9|hh9:=lt_or_ge (a/2) 1
          .exact _c5 _E 7 MQ.2 f3.1 f4.2 f6.2 hh6 hh8 hh9
          .obtain vB|vB:=lt_or_ge a 3
           .exact AUM _E 19 KG SU MX Pt.1 Mv MQ.2 Uw f3.2 Sc f9 vB Vw hh9
           .obtain AGi|AGi:=lt_or_ge t 2
            .exact _c5 _E 9 Mv Ko.2 f6.1 vB AGi
            .obtain hh12|hh12:=lt_or_ge (a/2) 2
             .exact _c5 _E 10 MQ.2 f3.1 f4.2 f6.2 AGi hh12 hh6
             .obtain hh13|hh13:=lt_or_ge t 3
              .exact AUM _E 20 KG SU MX Pt.1 Mv MQ.2 Uw f3.2 Sc f6.1 f9 hh12 hh13 Vw
              .exact AUM _E 21 KG SU MX MQ.2 Uw Zc f4.2 Sc f6.2 f9 hh13 hh6
       .obtain hh7|hh7:=lt_or_ge (2*a+5*ρ-2*τ) (-1)
        .exact VU _E 23 PA hh7
        .obtain hh8|hh8:=lt_or_ge (a/2) 1
         .exact AUM _E 22 KG SU MX Pt.1 MQ.2 PA f3.1 f4.2 Sc f9 Vw hh6 hh8
         .exact AUM _E 23 KG SU MX Pt.1 MQ.2 Uw f3.2 f4.2 Sc f9 Vw hh6 hh8
   .obtain Vw|Vw:=lt_or_ge (τ/2) 1
    .exact VU _E 20 Pt.2 Ko.1 Vw
    .obtain Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc:=Sc
     .exact VU _E 21 Ko.1 Sc
     .exact _c1 _E 25 Sc Tj
     .exact _c5 _E 15 Pt.1 Qf Sc f7 Vw
     .exact _c5 _E 16 Qf Ko.1 Ko.2 Sc f7
     .exact _c5 _E 17 MQ.2 PA.1 PA.2 Sc f6.1 f7
     .exact _c5 _E 18 Qf Ko.1 Ko.2 PA.1 Sc f6.1 f7
     .exact AUM _E 24 KG SU MX Qf MQ.2 PA.1 PA.2 Zc f4.2 Sc f9
     .exact AUM _E 25 KG SU MX Pt.1 Qf MQ.2 PA.1 Sc f5 f6.2 f7 f9 Vw
     .exact AUM _E 26 KG SU MX Qf Ko.1 Ko.2 PA.1 f4.2 Sc f6.2 f7 f9
     .exact AUM _E 27 KG SU MX Qf MQ.2 PA.1 PA.2 f4.2 Sc f7 f9
     .exact AUM _E 28 KG SU MX Qf MQ.2 PA.1 PA.2 f4.2 Sc f7 f9
     .exact AUM _E 29 KG SU MX Qf MQ.2 PA.1 PA.2 f4.2 Sc f7 f9
private theorem L6 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:j=1):
 0<=316136*((8*a+20*ρ-8*τ))+1470912*(H)+314511*(y)-1480734*(τ)+13000*((SB 2 τ))+1562000*(φ)+56791*(i)+224671*(m)-979588*((a%2))-271000*(if (1:ℤ)<=a then (1:ℤ) else 0)+0:=by
 let _E:List Int:=[τ,a,y,ρ,H,t,a % 2,0,0,0,φ,τ/2,t/2,a/2,0,0,0,0,0,0,0,0,(a+y+ρ -2*τ+t)/2,0,0,(((a+y+ρ -2*τ+t)/2)+t)/2]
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
 have KG:0<= -1-(316136*((8*a+20*ρ-8*τ))+1470912*(H)+314511*(y)-1480734*(τ)+13000*((SB 2 τ))+1562000*(φ)+56791*(i)+224671*(m)-979588*((a%2))-271000*(if (1:ℤ)<=a then (1:ℤ) else 0)+0):=OD bad64
 obtain PA|PA:=PA
 .obtain mZ|mZ:=lt_or_ge φ 0
  .obtain hh2|hh2:=lt_or_ge (t/2) 0
   .exact _c5 _E 25 Mv MQ.1 WH.2 f6.1 f7 hh2
   .obtain Ko|Ko:=Ko
    .linarith only[KG,SU,MX,Qf,Ko,PA,ZC,f5,f6,f9,mZ,hh2]
    .obtain SX|SX:=lt_or_ge (τ/2) 1
     .exact VU _E 20 Pt.2 Ko.1 SX
     .obtain Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp:=Sp
      .exact VU _E 21 Ko.1 Sp
      .exact _c5 _E 26 Mv Ko.2 Sp f6.1 f7
      .exact _c5 _E 27 Pt.1 Qf Sp f7 SX
      .exact _c5 _E 28 Qf Ko.1 Ko.2 Sp f7
      .exact _c5 _E 29 Pt.1 MQ.2 ZC Sp mZ hh2 SX
      .exact _c5 _E 30 Pt.1 Qf ZC Sp f7 mZ hh2 SX
      .linarith only[KG,SU,MX,Pt,MQ,PA,ZC,f4,Sp,f6,f9,mZ,hh2,SX]
      .linarith only[KG,SU,MX,Pt,Qf,MQ,PA,Sp,f5,f6,f7,f9,mZ,SX]
      .linarith only[KG,SU,MX,Pt,Qf,Ko,PA,f4,Sp,f6,f7,f9,mZ,SX]
      .linarith only[KG,SU,MX,Pt,MQ,PA,ZC,f4,Sp,f6,f9,mZ,hh2,SX]
      .exact _c5 _E 31 Pt.1 MQ.2 Sp mZ SX
      .linarith only[KG,SU,MX,Pt,MQ,PA,ZC,f4,Sp,f6,f9,mZ,hh2,SX]
  .obtain Ko|Ko:=Ko
   .linarith only[KG,SU,MX,Mv,Qf,MQ,Ko,PA,f5,f9,mZ]
   .obtain Z9|Z9|Z9:=Z9
    .obtain Om|Om|Om|Om:=Om
     .exact VU _E 21 Ko.1 Om
     .obtain hh5|hh5:=lt_or_ge t 1
      .exact _c6 _E 0 Mv Ko.2 f6.1 f7 hh5
      .obtain hh6|hh6:=lt_or_ge τ 2
       .linarith only[KG,SU,MX,MQ,PA,Z9,f5,f6,f9,mZ,hh5,hh6]
       .obtain Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp:=Sp
        .exact VU _E 21 Ko.1 Sp
        .exact _c6 _E 1 Sp hh5
        .exact _c6 _E 2 Z9 Sp f7 hh6
        .exact _c6 _E 3 Ko.1 Ko.2 Z9 Sp f7
        .exact _c6 _E 4 MQ.2 Sp hh5 hh6
        .exact _c6 _E 5 Z9 Sp f7 hh5 hh6
        .linarith only[KG,SU,MX,MQ,PA,f4,Sp,f6,f9,mZ,hh5,hh6]
        .obtain hh8|hh8:=lt_or_ge ((a+y+ρ-2*τ+t)/2) 0
         .obtain ZE|ZE|ZE|ZE|ZE|ZE|ZE|ZE:=ZE
          .exact VU _E 21 Ko.1 ZE
          .exact _c6 _E 1 ZE hh5
          .exact _c6 _E 2 Z9 ZE f7 hh6
          .exact _c6 _E 3 Ko.1 Ko.2 Z9 ZE f7
          .exact _c6 _E 4 MQ.2 ZE hh5 hh6
          .exact _c6 _E 5 Z9 ZE f7 hh5 hh6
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
    .exact VU _E 21 Ko.1 Z9
    .obtain SX|SX:=lt_or_ge ρ 1
     .linarith only[Qf,Ko,PA,SX]
     .obtain Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp:=Sp
      .exact VU _E 21 Ko.1 Sp
      .exact _c5 _E 26 Mv Ko.2 Sp f6.1 f7
      .linarith only[KG,SU,MX,Ko,PA,Z9,Sp,f5,f7,f9,mZ,SX]
      .exact _c1 _E 27 Ko.2 Sp f7 SX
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
      .exact _c6 _E 6 Mv MQ.1 f6.1 SX hh5
      .obtain hh6|hh6:=lt_or_ge (t/2) 1
       .exact _c3 _E 5 WH.2 hh5 hh6
       .obtain RF|RF:=RF
        .exact VU _E 4 Ko.1 RF
        .obtain hh8|hh8:=lt_or_ge (a/2) 2
         .linarith only[KG,SU,MX,Qf,Ko,Vu,f3,ZC,f4,f6,f9,hh5,hh6,hh8]
         .obtain hh9|hh9:=lt_or_ge (a+y+ρ-2*τ) 4
          .linarith only[KG,SU,MX,Mv,MQ,Ko,RF,Vu,f3,ZC,f6,f9,hh6,hh8,hh9]
          .obtain vB|vB:=lt_or_ge (2*a+5*ρ-2*τ) 2
           .exact _c6 _E 7 Ko.2 RF f8 vB hh9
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
     .exact VU _E 21 Ko.1 Om
     .obtain hh5|hh5:=lt_or_ge (τ/2) 1
      .exact VU _E 20 Pt.2 Ko.1 hh5
      .obtain Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp:=Sp
       .exact VU _E 21 Ko.1 Sp
       .exact _c6 _E 1 Sp mZ
       .linarith only[Pt,PA,Z9,Sp,hh5]
       .linarith only[Pt,Ko,PA,Z9,Sp,hh5]
       .exact _c6 _E 10 Pt.1 MQ.2 Sp mZ hh5
       .linarith only[Pt,Mv,Ko,Om,PA,Sp,f6,hh5]
       .obtain hh7|hh7:=lt_or_ge (a/2) 1
        .linarith only[KG,SU,MX,Pt,Mv,MQ,Vu,f3,kG,f4,Sp,f9,hh5,hh7]
        .obtain hh8|hh8:=lt_or_ge (((a+y+ρ-2*τ+t)/2+t)/2) 1
         .exact _c6 _E 11 Mv Ko.2 f3.2 tH.2 f4.1 qG.2 Sp f6.1 hh7 hh8
         .obtain hh9|hh9:=lt_or_ge a 3
          .linarith only[KG,SU,MX,Pt,Mv,MQ,Vu,f3,kG,Sp,f9,hh5,hh7,hh9]
          .obtain vB|vB:=lt_or_ge (t/2) 1
           .exact _c6 _E 12 Mv Ko.2 WH.2 f6.1 vB hh9
           .first | linarith only[KG,SU,MX,MQ,Om,Vu,ZC,kG,f4,Sp,f6,f9,vB,hh9] | (unfold SB W5 at bad64;split_ifs at bad64<;>omega)
       .obtain hh7|hh7:=lt_or_ge (((a+y+ρ-2*τ+t)/2+t)/2) 1
        .obtain ZE|ZE|ZE|ZE|ZE|ZE|ZE|ZE:=ZE
         .exact VU _E 21 Ko.1 ZE
         .exact _c6 _E 1 ZE mZ
         .linarith only[Mv,Ko,Om,PA,tH,qG,ZE,f6,hh7]
         .linarith only[Mv,Ko,Om,PA,tH,qG,ZE,f6,hh7]
         .exact _c6 _E 10 Pt.1 MQ.2 ZE mZ hh5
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
    .exact VU _E 21 Ko.1 Z9
    .obtain SX|SX:=lt_or_ge (τ/2) 1
     .exact VU _E 20 Pt.2 Ko.1 SX
     .obtain Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp:=Sp
      .exact VU _E 21 Ko.1 Sp
      .exact _c6 _E 1 Sp mZ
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
private theorem L7 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:j=1):
 0<=316136*((8*a+20*ρ-8*τ))+1470912*(H)+314511*(y)-1480734*(τ)+13000*((SB 2 τ))+1562000*(φ)+56791*(i)+224671*(m)-979588*((a%2))-3936928:=by
 let _E:List Int:=[τ,a,y,ρ,H,t,a % 2,SB 2 τ,m,i,φ,τ/2,0,0,(a+y+ρ -2*τ)/2]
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
 have KG:0<= -1-(316136*((8*a+20*ρ-8*τ))+1470912*(H)+314511*(y)-1480734*(τ)+13000*((SB 2 τ))+1562000*(φ)+56791*(i)+224671*(m)-979588*((a%2))-3936928):=OD bad64
 obtain Tj|Tj:=lt_or_ge t 1
 .exact AUM _E 30 Mv MQ.1 RF.1 f6.1 Tj
 .obtain Ko|Ko:=Ko
  .exact AUM _E 31 KG SU MX Qf Ko.1 Ko.2 RF.2 Vu f4.2 f6.2 f9 Tj
  .obtain hh2|hh2:=lt_or_ge (τ/2) 1
   .exact VU _E 20 Pt.2 Ko.1 hh2
   .obtain kG|kG|kG|kG|kG|kG|kG|kG|kG|kG|kG|kG:=kG
    .exact VU _E 21 Ko.1 kG
    .exact _c6 _E 1 kG Tj
    .exact AOc _E 0 Pt.1 Qf RF.1 kG hh2
    .exact AOc _E 1 Qf Ko.1 Ko.2 RF.1 kG
    .exact _c6 _E 10 Pt.1 MQ.2 kG Tj hh2
    .exact AOc _E 2 Pt.1 Qf RF.1 kG Tj hh2
    .exact AOc _E 3 KG SU MX Pt.1 Mv MQ.2 RF.2 Vu kG f4.2 f9 hh2
    .obtain SX|SX:=lt_or_ge H 1
     .obtain hh5|hh5:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
      .obtain hh6|hh6:=lt_or_ge ρ 2
       .exact AOc _E 4 Pt.1 Qf RF.2 hh2 hh6
       .exact AOc _E 5 KG SU MX Mv Qf MQ.2 RF.1 kG f4.2 f6.2 f9 hh6
      .exact AOc _E 6 KG SU MX Pt.1 AT7.1 Mv MQ.2 RF.2 Vu f4.2 f9 hh2 hh5
     .obtain hh5|hh5:=lt_or_ge t 2
      .exact AOc _E 7 Ko.2 RF.1 f6.1 SX hh5
      .obtain hh6|hh6:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
       .exact AOc _E 8 KG SU MX AT7.2 Qf MQ.2 RF.1 kG f4.2 f6.2 f9 hh5 hh6
       .exact AOc _E 9 KG SU MX Pt.1 AT7.1 MQ.2 RF.2 Vu f4.2 f6.2 f9 hh2 hh5 hh6
    .exact AOc _E 10 KG SU MX Mv Qf Ko.1 Ko.2 RF.1 kG f4.2 f6.2 f9
    .exact AOc _E 11 KG SU MX Pt.1 Mv Qf MQ.2 RF.2 kG f4.2 f9 hh2
    .exact AOc _E 12 KG SU MX Pt.1 Mv Qf MQ.2 kG f4.2 f9 hh2
    .obtain SX|SX:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
     .obtain hh5|hh5:=lt_or_ge ρ 2
      .exact AOc _E 4 Pt.1 Qf RF.2 hh2 hh5
      .exact AOc _E 13 KG SU MX Mv Qf MQ.2 RF.1 kG f4.2 f9 hh5
     .exact AOc _E 6 KG SU MX Pt.1 AT7.1 Mv MQ.2 RF.2 Vu f4.2 f9 hh2 SX
private theorem L8 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:j=1):
 0<=316136*((8*a+20*ρ-8*τ))+1470912*(H)+314511*(y)-1480734*(τ)+13000*((SB 2 τ))+1562000*(φ)+56791*(i)+224671*(m)-979588*((a%2))+0:=by
 let _E:List Int:=[τ,a,y,ρ,H,t,a % 2,SB 2 τ,m,i,φ,τ/2,t/2,a/2,(a+y+ρ -2*τ)/2,0,0,0,0,0,0,0,0,0,ρ/2]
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
 have KG:0<= -1-(316136*((8*a+20*ρ-8*τ))+1470912*(H)+314511*(y)-1480734*(τ)+13000*((SB 2 τ))+1562000*(φ)+56791*(i)+224671*(m)-979588*((a%2))+0):=OD bad64
 obtain Tj|Tj:=lt_or_ge φ 0
 .obtain mZ|mZ:=lt_or_ge (t/2) 0
  .exact _c5 _E 25 Mv MQ.1 Zc.2 f6.1 f7 mZ
  .obtain Qb|Qb|Qb:=Qb
   .obtain Vw|Vw:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
    .obtain SX|SX:=lt_or_ge (2*a+5*ρ-2*τ) 2
     .obtain hh5|hh5:=lt_or_ge τ 1
      .exact AOc _E 14 MQ.1 Qb XJ.2 f7 Vw hh5
      .obtain Ko|Ko:=Ko
       .exact AOc _E 15 Ko hh5
       .obtain Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy:=Oy
        .exact AOc _E 15 Oy hh5
        .exact AOc _E 16 Mv MQ.1 Oy f6.1 f7
        .exact AOc _E 17 KG SU MX Ko Qb Xc Oy f5 f6.2 f9 Tj mZ hh5
        .exact AOc _E 18 KG SU MX MQ.1 Qb Xc Oy f5 f6.2 f9 Tj mZ hh5
        .exact AOc _E 19 Ko Xc Oy Tj mZ hh5
        .exact AOc _E 20 KG SU MX Ko Qb Xc Oy f5 f6.2 f9 Tj mZ hh5
        .obtain RF|RF:=RF
         .obtain Rm|Rm|Rm:=Rm
          .obtain vB|vB:=lt_or_ge (τ/2) 1
           .exact AOc _E 21 Pt.2 vB hh5
           .exact AOc _E 22 Pt.1 Ko RF Oy vB SX
          .exact AOc _E 23 KG SU MX Mv Ko Rm WH f4.2 Oy f9 hh5
          .exact AOc _E 24 KG SU MX Mv Ko Rm WH f4.2 Oy f9 hh5
         .obtain hh9|hh9:=lt_or_ge (τ/2) 1
          .exact AOc _E 25 Pt.2 hh5 hh9
          .exact AOc _E 26 KG SU MX Pt.1 Ko RF WH f4.2 Oy f9 SX hh9
        .exact AOc _E 27 KG SU MX Ko Qb Xc Oy f5 f6.2 f9 Tj mZ hh5
        .exact AOc _E 28 KG SU MX MQ.1 Qb f4.2 Oy f5 f6.2 f9 Tj hh5
        .exact AOc _E 29 Ko XJ.2 Oy Tj Vw hh5
        .exact AOc _E 30 Ko Oy Tj hh5
        .exact AOc _E 31 XJ.2 Oy Tj Vw
     .obtain Ko|Ko:=Ko
      .exact ASA _E 0 MQ.1 Ko Qb XJ.2 f7 Vw
      .obtain Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy:=Oy
       .exact ASA _E 1 MQ.1 Qb XJ.2 Oy f7 Vw
       .exact AOc _E 16 Mv MQ.1 Oy f6.1 f7
       .exact ASA _E 2 KG SU MX Mv MQ.1 Xc WH f4.2 Oy f6.2 f9 mZ SX
       .exact ASA _E 3 KG SU MX MQ.1 Xc f4.2 Oy f5 f6.2 f9 Tj mZ SX
       .exact ASA _E 4 KG SU MX Mv Ko Xc WH f4.2 Oy f9 mZ SX
       .exact ASA _E 5 KG SU MX Mv Ko Xc WH f4.2 Oy f6.2 f9 mZ SX
       .obtain hh7|hh7:=lt_or_ge (τ/2) 1
        .exact ASA _E 6 Pt.2 MQ.1 Qb XJ.2 f7 Vw hh7
        .obtain Rm|Rm|Rm:=Rm
         .obtain hh9|hh9:=lt_or_ge t 3
          .obtain vB|vB:=lt_or_ge (a/2) 2
           .exact ASA _E 7 KG SU MX Pt.1 Mv Ko f3.1 WH f4.2 Oy f9 vB hh7
           .exact ASA _E 8 KG SU MX Pt.1 Mv Ko f3.2 WH Oy f6.1 f9 vB hh7 hh9
          .exact ASA _E 9 KG SU MX Pt.1 Ko Rm WH f4.2 Oy f6.2 f9 hh7 hh9
         .exact ASA _E 10 KG SU MX Pt.1 Mv Ko Rm WH f4.2 Oy f9 hh7
         .exact ASA _E 11 KG SU MX Pt.1 Mv Ko Rm WH f4.2 Oy f9 hh7
       .exact ASA _E 12 KG SU MX Mv Ko Xc f4.2 Oy f6.2 f9 Tj mZ SX
       .exact ASA _E 13 KG SU MX Mv MQ.1 Xc WH f4.2 Oy f6.2 f9 mZ SX
       .exact ASA _E 14 KG SU MX Ko XJ.2 Xc f4.2 Oy f6.2 f9 Tj mZ Vw SX
       .exact ASA _E 15 KG SU MX Ko XJ.2 Xc f4.2 Oy f6.2 f9 Tj mZ Vw SX
       .exact AOc _E 31 XJ.2 Oy Tj Vw
    .obtain SX|SX:=lt_or_ge (2*a+5*ρ-2*τ) 2
     .obtain hh5|hh5:=lt_or_ge t 2
      .exact ASA _E 16 KG SU MX Mv MQ.2 XJ.1 WH f4.2 f6.1 f8 f9 Vw hh5
      .obtain hh6|hh6:=lt_or_ge (t/2) 1
       .exact _c3 _E 5 Zc.2 hh5 hh6
       .obtain Rm|Rm|Rm:=Rm
        .exact ASA _E 17 KG SU MX Qb Rm XJ.1 Xc WH f4.2 f6.2 f7 f9 Vw hh6
        .obtain hh8|hh8:=lt_or_ge (2*a+5*ρ-2*τ) 1
         .exact ASA _E 18 Qb hh8
         .obtain hh9|hh9:=lt_or_ge ρ (-1)
          .obtain vB|vB:=lt_or_ge a 6
           .exact ASA _E 19 Qb f8 vB hh9
           .obtain AGi|AGi:=lt_or_ge (a+y+ρ-2*τ) 5
            .exact ASA _E 20 Mv Rm f8 vB AGi SX
            .obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ)/2) 3
             .exact ASA _E 21 Mv Rm XJ.2 f8 vB hh12 SX
             .exact ASA _E 22 Mv MQ.2 Rm XJ.1 f8 hh12 SX
          .exact ASA _E 23 KG SU MX MQ.2 Rm Xc f4.2 f6.2 f9 Tj SX hh6 hh9
        .exact ASA _E 24 KG SU MX Mv MQ.2 Rm Xc f4.2 f6.2 f8 f9 Tj hh6
     .obtain hh5|hh5:=lt_or_ge ρ 0
      .obtain hh6|hh6:=lt_or_ge a 4
       .exact ASA _E 25 f8 SX hh5 hh6
       .obtain hh7|hh7:=lt_or_ge (a/2) 2
        .exact _c4 _E 11 f3.1 f4.2 hh6 hh7
        .obtain hh8|hh8:=lt_or_ge t 3
         .exact ASA _E 26 KG SU MX Mv MQ.1 f3.2 WH f6.1 f9 SX hh5 hh7 hh8
         .obtain hh9|hh9:=lt_or_ge (a/2) 3
          .obtain Ko|Ko:=Ko
           .exact ASA _E 27 KG SU MX Mv Ko f3.1 WH f4.2 f6.2 f9 SX hh8 hh9
           .exact ASA _E 28 KG SU MX Ko f3.1 XJ.1 WH f4.2 f6.2 f9 Vw SX hh8 hh9
          .obtain vB|vB:=lt_or_ge t 4
           .obtain Rm|Rm|Rm:=Rm
            .exact ASA _E 29 KG SU MX MQ.1 f3.2 Rm WH f6.1 f9 vB hh5 hh6 hh9
            .exact ASA _E 30 KG SU MX Mv MQ.1 f3.2 Rm WH f6.1 f9 vB SX hh9
            .exact ASA _E 31 KG SU MX Mv MQ.1 f3.2 Rm WH f6.1 f9 vB SX hh9
           .obtain AGi|AGi:=lt_or_ge (a/2) 4
            .obtain Ko|Ko:=Ko
             .exact AQJ _E 0 KG SU MX Mv Ko f3.1 WH f4.2 f6.2 f9 vB AGi SX
             .obtain Rm|Rm|Rm:=Rm
              .first | linarith only[KG,SU,MX,MQ,f3,Qb,Rm,WH,f4,f9,hh5,hh9] | (unfold SB W5 at bad64;split_ifs at bad64<;>omega)
              .exact AQJ _E 1 KG SU MX Ko f3.1 Rm WH f4.2 f6.2 f9 vB AGi SX
              .exact AQJ _E 2 KG SU MX Ko f3.1 Rm WH f4.2 f6.2 f9 vB AGi SX
            .obtain RF|RF:=RF
             .obtain Ko|Ko:=Ko
              .exact AQJ _E 3 KG SU MX Mv Ko RF f3.2 WH f4.2 f9 AGi SX
              .obtain Rm|Rm|Rm:=Rm
               .first | linarith only[KG,SU,MX,MQ,f3,Qb,Rm,WH,f4,f9,AGi,hh5] | (unfold SB W5 at bad64;split_ifs at bad64<;>omega)
               .exact AQJ _E 4 KG SU MX Mv Ko RF f3.2 Rm WH f4.2 f9 AGi
               .exact AQJ _E 5 KG SU MX Mv Ko RF f3.2 Rm WH f4.2 f9 AGi
             .first | linarith only[KG,SU,MX,MQ,RF,f3,Qb,WH,f4,f9,AGi,hh5] | (unfold SB W5 at bad64;split_ifs at bad64<;>omega)
      .exact AQJ _E 6 KG SU MX Mv MQ.2 XJ.1 WH f4.2 f8 f9 Vw hh5
   .obtain Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy:=Oy
    .exact VU _E 21 Qb Oy
    .exact AOc _E 16 Mv MQ.1 Oy f6.1 f7
    .exact AQJ _E 7 Qf Qb Oy f7
    .exact AQJ _E 8 Qf MQ.1 Qb Oy f7
    .exact AQJ _E 9 Mv MQ.2 Qb Oy f6.1 f7
    .exact AQJ _E 10 Qf Qb Xc Oy f7 Tj mZ
    .obtain Ko|Ko:=Ko
     .exact VU _E 4 Ko Qb
     .obtain hh5|hh5:=lt_or_ge (τ/2) 1
      .exact VU _E 20 Pt.2 Qb hh5
      .obtain hh6|hh6:=lt_or_ge (t/2) 1
       .exact AQJ _E 11 KG SU MX Pt.1 Mv Ko Zc.2 WH f4.2 Oy f6.1 f9 hh5 hh6
       .obtain RF|RF:=RF
        .obtain Rm|Rm|Rm:=Rm
         .exact AQJ _E 12 KG SU MX Pt.1 Ko Rm Xc WH f4.2 Oy f6.2 f9 hh5 hh6
         .exact ASA _E 10 KG SU MX Pt.1 Mv Ko Rm WH f4.2 Oy f9 hh5
         .exact ASA _E 11 KG SU MX Pt.1 Mv Ko Rm WH f4.2 Oy f9 hh5
        .exact AQJ _E 13 KG SU MX Pt.1 Ko RF Xc WH f4.2 Oy f6.2 f9 hh5 hh6
    .obtain Ko|Ko:=Ko
     .exact VU _E 4 Ko Qb
     .exact AQJ _E 14 KG SU MX Qf Ko Qb f4.2 Oy f6.2 f7 f9 Tj
    .exact AQJ _E 15 KG SU MX Qf MQ.1 Qb f4.2 Oy f6.2 f7 f9 Tj
    .obtain Ko|Ko:=Ko
     .exact VU _E 4 Ko Qb
     .obtain Rm|Rm|Rm:=Rm
      .exact AQJ _E 16 KG SU MX Mv Ko Qb Rm f4.2 Oy f9 Tj
      .exact AQJ _E 17 KG SU MX Mv Ko Qb Rm WH f4.2 Oy f9
      .exact AQJ _E 18 KG SU MX Mv Ko Qb Rm WH f4.2 Oy f9
    .exact AQJ _E 19 MQ.2 Qb Oy Tj
    .obtain Ko|Ko:=Ko
     .exact VU _E 4 Ko Qb
     .obtain Rm|Rm|Rm:=Rm
      .exact AQJ _E 20 KG SU MX Mv Ko Qb Rm f4.2 Oy f9 Tj
      .exact AQJ _E 21 KG SU MX Mv Ko Qb Rm WH f4.2 Oy f9
      .exact AQJ _E 22 KG SU MX Mv Ko Qb Rm WH f4.2 Oy f9
   .obtain Ko|Ko:=Ko
    .exact AQJ _E 23 KG SU MX Qf MQ.2 Ko Qb Xc f5 f6.2 f9 Tj mZ
    .obtain Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy:=Oy
     .exact AQJ _E 24 KG SU MX Qf Ko Qb Xc Oy f5 f6.2 f9 Tj mZ
     .exact AOc _E 16 Mv MQ.1 Oy f6.1 f7
     .exact AQJ _E 25 KG SU MX Qf Ko Qb Xc Oy f5 f6.2 f9 Tj mZ
     .exact AQJ _E 26 KG SU MX Qf MQ.1 Qb Xc Oy f5 f6.2 f9 Tj mZ
     .exact AQJ _E 27 KG SU MX Qf Ko Qb Xc Oy f5 f6.2 f9 Tj mZ
     .exact AQJ _E 28 KG SU MX Qf Ko Qb Xc Oy f5 f6.2 f9 Tj mZ
     .exact AQJ _E 29 KG SU MX Qf Ko Qb Xc Oy f5 f6.2 f9 Tj mZ
     .exact AQJ _E 30 KG SU MX Qf Ko Qb Xc Oy f5 f6.2 f9 Tj mZ
     .exact AQJ _E 31 KG SU MX Qf Ko Qb Xc Oy f5 f6.2 f9 Tj mZ
     .exact APV _E 0 KG SU MX Qf Ko Qb Xc Oy f5 f6.2 f9 Tj mZ
     .exact APV _E 1 KG SU MX Qf Ko Qb Xc Oy f5 f6.2 f9 Tj mZ
     .exact APV _E 2 KG SU MX Qf Ko Qb Xc Oy f5 f6.2 f9 Tj mZ
 .obtain RF|RF:=RF
  .obtain Qb|Qb|Qb:=Qb
   .obtain Vw|Vw:=lt_or_ge a 1
    .obtain SX|SX:=lt_or_ge (a+y+ρ-2*τ) 0
     .obtain hh5|hh5:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
      .obtain Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy:=Oy
       .exact APV _E 3 KG SU MX Mv MQ.1 Qb Oy f5 f9 Tj Vw
       .exact AOc _E 16 Mv MQ.1 Oy f6.1 f7
       .exact APV _E 4 MQ.1 Qb XJ.2 Oy f7 hh5
       .exact APV _E 5 MQ.1 Qb XJ.2 Oy f7 hh5
       .exact APV _E 6 Mv MQ.1 Qb XJ.2 Oy f6.1 f7 hh5
       .exact APV _E 7 Mv MQ.1 Qb XJ.2 Oy f6.1 f7 hh5
       .exact APV _E 8 Oy SX
       .obtain Ko|Ko:=Ko
        .exact APV _E 9 KG SU MX Mv MQ.1 Ko Qb f5 f9 Tj Vw
        .first
         | (clear * - KG SU ha ht mn hn tt0 mh yl yh yu dv d mi Tj Vw SX hh5 Ko Qb Oy ze; omega)
         | linarith only[KG,SU,f8,f9,MX,Pt,MQ,Ko,Qb,Oy,ze,Tj,Vw,SX,hh5]
         | (clear * - KG SU ha ht mn hn tt0 mh yl yh yu dv d mi Tj Vw SX hh5 Ko Qb Oy ze
            obtain hτ|hτ:=lt_or_ge (τ/2) 3<;>omega)
       .exact APV _E 10 KG SU MX Mv MQ.1 Qb XJ.2 Oy f5 f6.2 f7 f9 hh5
       .exact APV _E 11 KG SU MX Mv MQ.1 Qb XJ.2 Oy f5 f7 f9 hh5
       .exact APV _E 12 KG SU MX Mv MQ.1 Qb XJ.2 Oy f5 f7 f9 hh5
       .exact APV _E 13 KG SU MX Mv MQ.2 Qb XJ.2 Oy f5 f9 Vw hh5
      .exact APV _E 14 XJ.1 SX hh5
     .obtain Ko|Ko:=Ko
      .exact APV _E 9 KG SU MX Mv MQ.1 Ko Qb f5 f9 Tj Vw
      .exact APV _E 15 KG SU MX Mv Ko Qb f5 f9 Tj Vw SX
    .obtain SX|SX:=lt_or_ge t 1
     .exact APV _E 16 Mv MQ.1 f6.1 Vw SX
     .obtain hh5|hh5:=lt_or_ge ρ 0
      .obtain hh6|hh6:=lt_or_ge (ρ/2) 0
       .obtain hh7|hh7:=lt_or_ge (a%2) 1
        .obtain Ko|Ko:=Ko
         .exact APV _E 17 KG SU MX Mv MQ.1 Ko Qb f9 Tj hh7
         .obtain Rm|Rm|Rm:=Rm
          .exact APV _E 18 KG SU MX Mv MQ.1 RF Rm f9 Tj hh5 hh7
          .exact APV _E 19 KG SU MX Mv Ko RF Rm f9 Tj hh5 hh7
          .exact APV _E 20 KG SU MX Mv Ko RF Rm f9 Tj hh5 hh7
        .obtain hh8|hh8:=lt_or_ge y 1
         .obtain hh9|hh9:=lt_or_ge t 2
          .exact APV _E 21 Mv MQ.1 Qb f6.1 f8 hh5 hh9
          .obtain Rm|Rm|Rm:=Rm
           .first | linarith only[KG,SU,MX,MQ,Qb,Rm,f4,f9,Tj,Vw,hh5] | (unfold SB W5 at bad64;split_ifs at bad64<;>omega)
           .exact APV _E 22 KG SU MX Mv RF Rm f4.2 f6.2 f9 Tj hh8 hh9
           .exact APV _E 23 KG SU MX Mv RF Rm f4.2 f6.2 f9 Tj hh8 hh9
         .obtain hh9|hh9:=lt_or_ge (t/2) 1
          .exact APV _E 24 Mv Qb Zc.2 f6.1 f8 hh5 hh8 hh9
          .obtain vB|vB:=lt_or_ge ((a+y+ρ-2*τ)/2) 2
           .obtain Ko|Ko:=Ko
            .exact APV _E 25 Ko Qb XJ.2 vB hh5 hh8
            .exact APV _E 26 Ko hh8
           .obtain AGi|AGi:=lt_or_ge (2*a+5*ρ-2*τ) 1
            .exact APV _E 27 MQ.2 RF XJ.1 f8 vB AGi
            .obtain Ko|Ko:=Ko
             .exact APV _E 28 KG SU MX Mv Ko f4.2 f9 Tj AGi hh8
             .exact APV _E 26 Ko hh8
       .exact _c4 _E 4 ZO.1 hh5 hh6
      .obtain Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy:=Oy
       .exact APV _E 29 KG SU MX Mv MQ.1 f4.2 Oy f9 Tj Vw hh5
       .exact _c6 _E 1 Oy SX
       .exact APV _E 30 KG SU MX Mv f4.2 Oy f6.2 f9 Tj Vw SX hh5
       .exact APV _E 31 MQ.1 Oy Vw hh5
       .exact AQ6 _E 0 KG SU MX Mv MQ.2 f4.2 Oy f6.1 f9 Tj Vw hh5
       .exact AQ6 _E 1 KG SU MX Mv f4.2 Oy f6.2 f9 Tj Vw SX hh5
       .obtain Ko|Ko:=Ko
        .exact AQ6 _E 2 KG SU MX Mv MQ.1 Ko f4.2 f9 Tj Vw hh5
        .exact AQ6 _E 3 KG SU MX Mv Ko f4.2 Oy f6.2 f9 Tj SX hh5
       .obtain Ko|Ko:=Ko
        .exact AQ6 _E 2 KG SU MX Mv MQ.1 Ko f4.2 f9 Tj Vw hh5
        .obtain hh8|hh8:=lt_or_ge (2*a+5*ρ-2*τ) 1
         .exact ASA _E 18 Qb hh8
         .exact AQ6 _E 4 KG SU MX Ko f4.2 Oy f6.2 f9 Vw SX hh5 hh8
       .exact AQ6 _E 5 KG SU MX Mv Qb f4.2 Oy f6.2 f9 Vw SX hh5
       .obtain Ko|Ko:=Ko
        .exact AQ6 _E 2 KG SU MX Mv MQ.1 Ko f4.2 f9 Tj Vw hh5
        .exact AQ6 _E 6 KG SU MX Ko f4.2 Oy f6.2 f9 Tj Vw SX hh5
       .obtain Ko|Ko:=Ko
        .exact AQ6 _E 2 KG SU MX Mv MQ.1 Ko f4.2 f9 Tj Vw hh5
        .exact AQ6 _E 7 KG SU MX Ko f4.2 Oy f6.2 f9 Tj Vw SX hh5
       .obtain Ko|Ko:=Ko
        .exact AQ6 _E 2 KG SU MX Mv MQ.1 Ko f4.2 f9 Tj Vw hh5
        .obtain Rm|Rm|Rm:=Rm
         .exact AQ6 _E 8 KG SU MX Mv Ko Rm f4.2 Oy f6.2 f9 SX hh5
         .exact AQ6 _E 9 KG SU MX Mv Ko Rm f4.2 Oy f6.2 f9 SX hh5
         .exact AQ6 _E 10 KG SU MX Mv Ko Rm f4.2 Oy f6.2 f9 SX hh5
   .obtain Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy:=Oy
    .exact VU _E 21 Qb Oy
    .exact AOc _E 16 Mv MQ.1 Oy f6.1 f7
    .exact AQJ _E 7 Qf Qb Oy f7
    .exact AQJ _E 8 Qf MQ.1 Qb Oy f7
    .exact AQJ _E 9 Mv MQ.2 Qb Oy f6.1 f7
    .exact AQ6 _E 11 Mv Qf MQ.1 Qb Oy f6.1 f7
    .obtain Ko|Ko:=Ko
     .exact VU _E 4 Ko Qb
     .obtain Rm|Rm|Rm:=Rm
      .exact AQ6 _E 12 KG SU MX Mv Ko Qb Rm f4.2 Oy f9 Tj
      .exact AQ6 _E 13 KG SU MX Mv Ko Qb Rm f4.2 Oy f9 Tj
      .exact AQ6 _E 14 KG SU MX Mv Ko Qb Rm f4.2 Oy f9 Tj
    .obtain SX|SX:=lt_or_ge (τ/2) 1
     .exact VU _E 20 Pt.2 Qb SX
     .obtain Ko|Ko:=Ko
      .exact VU _E 4 Ko Qb
      .exact AQ6 _E 15 KG SU MX Pt.1 Mv Qf Ko f4.2 Oy f5 f6.2 f9 SX
    .obtain Ko|Ko:=Ko
     .exact VU _E 4 Ko Qb
     .exact AQ6 _E 16 KG SU MX Mv Ko RF Qb f4.2 Oy f5 f6.2 f9
    .obtain Ko|Ko:=Ko
     .exact VU _E 4 Ko Qb
     .obtain Rm|Rm|Rm:=Rm
      .exact AQ6 _E 17 KG SU MX Mv Ko RF Qb Rm f4.2 Oy f9
      .exact AQ6 _E 18 KG SU MX Mv Ko Qb Rm f4.2 Oy f9 Tj
      .exact AQ6 _E 19 KG SU MX Mv Ko Qb Rm f4.2 Oy f9 Tj
    .exact AQ6 _E 20 KG SU MX Mv Qf MQ.2 Qb f4.2 Oy f9
    .obtain Ko|Ko:=Ko
     .exact VU _E 4 Ko Qb
     .obtain Rm|Rm|Rm:=Rm
      .exact AQ6 _E 21 KG SU MX Mv Ko Qb Rm f4.2 Oy f5 f9
      .exact AQ6 _E 22 KG SU MX Mv Ko Qb Rm f4.2 f5 f9 Tj
      .exact AQ6 _E 23 KG SU MX Mv Ko Qb Rm f4.2 f5 f9 Tj
   .obtain Vw|Vw:=lt_or_ge (t+4*τ-y) 1
    .exact AQ6 _E 24 KG SU MX Mv Qf MQ.1 Qb f5 f6.1 f9 Tj Vw
    .obtain SX|SX:=lt_or_ge (a+y+ρ-2*τ) 0
     .obtain hh5|hh5:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
      .obtain Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy:=Oy
       .exact AQ6 _E 25 KG SU MX Mv Qf MQ.1 Qb Oy f5 f9 Tj
       .exact AOc _E 16 Mv MQ.1 Oy f6.1 f7
       .exact AQ6 _E 26 Qf MQ.1 XJ.2 Oy f7 hh5
       .exact AQ6 _E 27 Qf MQ.1 XJ.2 Oy f7 hh5
       .exact AQ6 _E 28 Oy Vw
       .exact AQ6 _E 29 Mv Qf MQ.1 XJ.2 Oy f6.1 f7 hh5
       .exact APV _E 8 Oy SX
       .obtain hh7|hh7:=lt_or_ge ρ 1
        .exact AQ6 _E 30 KG SU MX Mv Qf MQ.1 Qb f5 f9 Tj hh7
        .obtain Ko|Ko:=Ko
         .exact AQ6 _E 31 KG SU MX Mv MQ.1 Ko f4.2 f7 f9 Tj hh7
         .exact AWa _E 0 KG SU MX Mv Qf Ko Oy f5 f6.2 f7 f9 hh7
       .exact AWa _E 1 KG SU MX Mv Qf MQ.1 XJ.2 Oy f5 f6.2 f7 f9 hh5
       .exact AWa _E 2 KG SU MX Mv Qf MQ.1 XJ.2 Oy f5 f7 f9 hh5
       .exact AWa _E 3 KG SU MX Mv Qf MQ.1 XJ.2 Oy f5 f7 f9 hh5
       .exact AWa _E 4 KG SU MX Mv Qf MQ.2 Qb XJ.2 Oy f5 f9 hh5
      .exact APV _E 14 XJ.1 SX hh5
     .obtain Ko|Ko:=Ko
      .exact AWa _E 5 KG SU MX Mv Qf MQ.1 Ko Qb f5 f9 Tj
      .exact AWa _E 6 KG SU MX Mv Ko Qb f5 f6.2 f9 Tj Vw SX
  .obtain hh2|hh2:=lt_or_ge (t+4*τ-y) 1
   .exact AWa _E 7 KG SU MX Mv Qf MQ.1 RF f5 f6.1 f9 Tj hh2
   .obtain Vw|Vw:=lt_or_ge (a+y+ρ-2*τ) 0
    .obtain SX|SX:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
     .obtain Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy:=Oy
      .exact AWa _E 8 KG SU MX Mv Qf MQ.1 XJ.2 Oy f5 f9 Tj SX
      .exact AOc _E 16 Mv MQ.1 Oy f6.1 f7
      .exact AQ6 _E 26 Qf MQ.1 XJ.2 Oy f7 SX
      .exact AQ6 _E 27 Qf MQ.1 XJ.2 Oy f7 SX
      .exact AQ6 _E 28 Oy hh2
      .exact AQ6 _E 29 Mv Qf MQ.1 XJ.2 Oy f6.1 f7 SX
      .exact APV _E 8 Oy Vw
      .obtain hh6|hh6:=lt_or_ge ρ 1
       .exact AWa _E 9 KG SU MX Qf MQ.1 RF XJ.2 f4.2 Oy f6.2 f9 SX hh6
       .obtain Ko|Ko:=Ko
        .exact AQ6 _E 31 KG SU MX Mv MQ.1 Ko f4.2 f7 f9 Tj hh6
        .exact AWa _E 0 KG SU MX Mv Qf Ko Oy f5 f6.2 f7 f9 hh6
      .exact AWa _E 1 KG SU MX Mv Qf MQ.1 XJ.2 Oy f5 f6.2 f7 f9 SX
      .exact AWa _E 2 KG SU MX Mv Qf MQ.1 XJ.2 Oy f5 f7 f9 SX
      .exact AWa _E 3 KG SU MX Mv Qf MQ.1 XJ.2 Oy f5 f7 f9 SX
      .exact AWa _E 10 KG SU MX Mv MQ.2 RF XJ.2 f4.2 Oy f5 f9 SX
     .exact APV _E 14 XJ.1 Vw SX
    .obtain Ko|Ko:=Ko
     .exact AWa _E 11 KG SU MX Mv Qf MQ.1 Ko RF f5 f9 Tj
     .obtain Qb|Qb|Qb:=Qb
      .obtain hh6|hh6:=lt_or_ge a 1
       .exact AWa _E 12 KG SU MX Mv Ko f5 f6.2 f9 Tj hh2 Vw hh6
       .obtain Z9|Z9|Z9|Z9|Z9:=Z9
        .exact AWa _E 13 KG SU MX Mv Ko RF Z9 f4.2 f9 Tj Vw
        .exact AWa _E 14 KG SU MX Mv MQ.1 RF Z9 f4.2 f9 Tj hh6
        .obtain hh8|hh8:=lt_or_ge t 1
         .exact APV _E 16 Mv MQ.1 f6.1 hh6 hh8
         .exact AWa _E 15 KG SU MX Ko RF Z9 f4.2 f6.2 f9 Tj Vw hh8
        .obtain hh8|hh8:=lt_or_ge (t+4*τ-y) 2
         .exact AWa _E 16 KG SU MX MQ.1 RF Z9 f4.2 f6.1 f9 Tj hh6 hh8
         .obtain hh9|hh9:=lt_or_ge t 1
          .exact APV _E 16 Mv MQ.1 f6.1 hh6 hh9
          .obtain vB|vB:=lt_or_ge τ 1
           .exact AWa _E 17 KG SU MX Ko RF Qb f4.2 f6.2 f9 Tj vB hh9
           .exact AWa _E 18 KG SU MX Ko RF Z9 f4.2 f9 Tj vB Vw
        .exact AWa _E 19 KG SU MX Ko RF Z9 Qb f4.2 f9 Tj Vw
      .exact AWa _E 20 KG SU MX Mv Ko RF Qb f4.2 f9 Tj Vw
      .exact AWa _E 6 KG SU MX Mv Ko Qb f5 f6.2 f9 Tj hh2 Vw
theorem OgL {j:ℕ} (OA:j=1):
 Brp ⟨316136,1470912,0,314511,-1480734,13000,1562000⟩ DDv 2 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have Kw:=s.kind
 interval_cases k
 .have v:=Kj s div info OA
  norm_num [DDv,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
 .have v:=L5 s div info OA
  norm_num [DDv,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
 .have v:=L6 s div info OA
  by_cases ap:(1:ℤ)<=a<;>norm_num [DDv,SK.pen,SK.node,lK.eval,ap] at v ⊢<;>linarith only[v]
 .have v:=L7 s div info OA
  norm_num [DDv,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
 .have v:=L8 s div info OA
  norm_num [DDv,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
theorem OJj {W A R H Ws S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Ws S U C B) (uc:4*U<=W+n0+n1)
 (RA:(⟨6291243,3014490,3936928,979588,56791,271000,224671⟩:SK).total
  ((⟨316136,1470912,0,314511,-1480734,13000,1562000⟩:lK).eval
   (8*A+20*R-8*(262144+U)) H A Ws (262144+U) C B) n0 n1 v den E i m):
  ABs ⟨6291243,3014490,3936928,979588,56791,271000,224671⟩
   4009610 1000 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold ABs
 simp only[SK.total,lK.eval] at RA
 norm_num
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,ha,RA,uc]
end ProximityPrize.SubmissionBinaryLower.ufn.vA
