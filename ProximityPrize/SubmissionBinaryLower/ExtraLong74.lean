import ProximityPrize.SubmissionBinaryLower.TMoveAt69
import ProximityPrize.SubmissionBinaryLower.BetaReceiptFourPlain76
import ProximityPrize.SubmissionBinaryLower.FarkasCore
local notation "OD" a:arg b:arg => (by clear * - a b;omega)
local notation "OC" a:arg => (by clear * - a;omega)
local notation "OI" a:arg b:arg c:arg d:arg e:arg f:arg g:arg => (by clear * - a b c d e f g;omega)
local notation "OH" a:arg b:arg c:arg d:arg e:arg f:arg => (by clear * - a b c d e f;omega)
local notation "OF" a:arg b:arg c:arg d:arg => (by clear * - a b c d;omega)
local notation "OE" a:arg b:arg c:arg => (by clear * - a b c;omega)
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6400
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
private abbrev Aqg:FQ.E:=.v 26
private abbrev Fx6:FQ.E:=.v 27
private abbrev Fx7:FQ.E:=.v 28
private abbrev Fx8:FQ.E:=.v 29
private abbrev Fx9:FQ.E:=.v 30
private abbrev EcZ:FQ.E:=.v 31
private abbrev Pe:FQ.E:=.v 32
private abbrev N4:FQ.E:=.v 33
private abbrev Pn:FQ.E:=.v 34
private abbrev NL:FQ.E:=.v 35
private abbrev N8:FQ.E:=.v 36
private abbrev Nz:FQ.E:=.v 37
private abbrev N9:FQ.E:=.v 38
private abbrev Nn:FQ.E:=.v 39
private abbrev Nr:FQ.E:=.v 40
private abbrev Nt:FQ.E:=.v 41
private abbrev Po:FQ.E:=.v 42
private abbrev Pq:FQ.E:=.v 43
private abbrev Py:FQ.E:=.v 44
private abbrev KS:FQ.R:=(_l (_k 0) QN)
private abbrev ME:FQ.R:=(_l QX (_k 0))
private abbrev Me:FQ.R:=(_l (_s (_m 4 Qh) (_m 3 QN)) (_s (_m 2 OK) OB))
private abbrev NH:FQ.R:=(_l Os (_k 0))
private abbrev Nf:FQ.R:=(_l Os (_k 1))
private abbrev Nw:FQ.R:=(_l (_m 2 UC) (_s OX Os))
private abbrev Ol:FQ.R:=(_l (_a QN Qh) (_k 1))
private abbrev Oi:FQ.R:=(_l (_k 0) Xr)
private abbrev PG:FQ.R:=(_l (_a (_s OK OX) OB) SQ)
private abbrev Qi:FQ.R:=(_l (_a QN Qh) (_k 0))
private abbrev RY:FQ.R:=(_l (_g Rw) SQ)
private abbrev Rj:FQ.R:=(_l (_k 0) OB)
private abbrev Ss:FQ.R:=(_l (_s (_s OX OK) OB) SQ)
private abbrev TJ:FQ.R:=(_l (_k 0) OX)
private abbrev UF:FQ.R:=(_l (_k 0) (_a OK QN))
private abbrev WE:FQ.R:=(_l Qh (_k 0))
private abbrev WM:FQ.R:=(_l (_g OB) OK)
private abbrev Tt:FQ.R:=(_l (_m 8 Rw) QX)
private abbrev XA:FQ.R:=(_l (_a (_s OK OX) OB) (_g Rw))
private abbrev Wy:FQ.R:=(_l (_k 0) Qh)
private abbrev XV:FQ.R:=(_l OB (_a OX QN))
private abbrev XK:FQ.R:=(_l (_s QX SQ) (_m 16 Xw))
private abbrev Yy:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 2501 OK)) (_m 2505 OX)) (_m (-4999) Os)) (_m (-441) OB)) (_m (-2499) QX)) (_m 2943 QN)) (_m (-9999) Qh)) (_m 2500 SQ)) (_k 0))
private abbrev ZL:FQ.R:=(_l (_k 0) SQ)
private abbrev Yo:FQ.R:=(_l (_s (_a (_m 2 QX) lA) OX) OB)
private abbrev Z8:FQ.R:=(_l Qh Os)
private abbrev lE:FQ.R:=(_l (_s OX Os) (_m 2 UC))
private abbrev lM:FQ.R:=(_l (_k 2) OX)
private abbrev vJ:FQ.R:=(_l (_k 1) QN)
private abbrev tS:FQ.R:=(_l Rw (_a (_s OK OX) OB))
private abbrev _rE:FQ.R:=(_l OB (_k 0))
private abbrev qW:FQ.R:=(_l (_k 8) Rw)
private abbrev _rG:FQ.R:=(_l (_k 0) lA)
private abbrev _rH:FQ.R:=(_l (_k 0) UC)
private abbrev yX:FQ.R:=(_l (_k 16) Rw)
private abbrev _rJ:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 2501 OK)) (_m 2505 OX)) (_m (-4999) Os)) (_m (-441) OB)) (_m (-2500) QX)) (_m 6551 QN)) (_m (-9999) Qh)) (_m 2500 SQ)) (_k 0))
private abbrev _rK:FQ.R:=(_l (_k 0) QX)
private abbrev _rL:FQ.R:=(_l (_k 4) Rw)
private abbrev _rM:FQ.R:=(_l OB (_s (_a (_m 2 OX) QN) (_m 4 Qh)))
private abbrev _rN:FQ.R:=(_t OB (_k 0))
private abbrev _rO:FQ.R:=(_l (_s OX OB) OK)
private abbrev _rP:FQ.R:=(_l (_k 0) Os)
private abbrev _rQ:FQ.R:=(_l (_m 5 OB) (_a (_a (_s (_a (_m 4 QX) (_m 4 OX)) (_m 2 Os)) (_m 5 QN)) (_k 2)))
private abbrev _rR:FQ.R:=(_l (_k 1) OK)
private abbrev _rS:FQ.R:=(_t QN (_k 1))
private abbrev _rT:FQ.R:=(_l (_m 16 Xw) (_s QX SQ))
private abbrev _rU:FQ.R:=(_l (_k 0) (_a (_s OK OX) OB))
private abbrev _rV:FQ.R:=(_l (_s QX SQ) (_a OX QN))
private abbrev _rW:FQ.R:=(_l (_s (_s (_s (_m 8 OK) (_m 4 OB)) (_k 34)) (_m 31 QN)) Xr)
private abbrev _rX:FQ.R:=(_l (_k 32) Rw)
private abbrev _rY:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 2501 OK)) (_m 2505 OX)) (_m (-2654) Os)) (_m (-469) OB)) (_m (-2499) QX)) (_m 6551 QN)) (_m (-9999) Qh)) (_m 2500 SQ)) (_k 0))
private abbrev _rZ:FQ.R:=(_l (_k 64) Rw)
private abbrev QH:FQ.R:=(_l (_a (_s OK OX) OB) (_k 0))
private abbrev _r1:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 363 OK)) (_m 520 OX)) (_m (-263) Os)) (_m (-26) OB)) (_m (-514) QX)) (_m 1002 QN)) (_m (-999) Qh)) (_m 515 SQ)) (_m 22 Xr)) (_k 0))
private abbrev _r2:FQ.R:=(_l (_k 0) ADV)
private abbrev _r3:FQ.R:=(_t Os (_k 1))
private abbrev _r4:FQ.R:=(_l (_a (_a (_s (_a (_s (_s (_s (_a (_m 39 OK) (_m 39 OX)) (_m 77 Os)) (_m 7 OB)) (_m 36 QX)) (_m 100 QN)) (_m 100 Qh)) (_m 78 AKP)) (_m 65 ADV)) (_k (-1)))
private abbrev _r5:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 3404 OK)) (_m 4412 OX)) (_m (-2458) Os)) (_m (-381) OB)) (_m (-4397) QX)) (_m 10005 QN)) (_m (-9382) Qh)) (_m 4400 SQ)) (_m 1000 Xr)) (_k 0))
private abbrev _r6:FQ.R:=(_l (_s (_k 1) OB) OK)
private abbrev _r7:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 34946 OK)) (_m 42568 OX)) (_m (-23215) Os)) (_m (-4117) OB)) (_m (-42562) QX)) (_m 100002 QN)) (_m (-95795) Qh)) (_m 42563 SQ)) (_m 521 Xr)) (_k 0))
private abbrev _r8:FQ.R:=(_l Rw (_k 4))
private abbrev _r9:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 3399 OK)) (_m 3403 OX)) (_m (-2230) Os)) (_m (-680) OB)) (_m (-3397) QX)) (_m 8746 QN)) (_m (-9999) Qh)) (_m 3398 SQ)) (_k 0))
private abbrev ATd:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 2501 OK)) (_m 2505 OX)) (_m 1 Os)) (_m (-500) OB)) (_m (-2499) QX)) (_m 3002 QN)) (_m (-9999) Qh)) (_m 2500 SQ)) (_k 0))
private abbrev AS8:FQ.R:=(_l (_a (_s (_m 4 Qh) (_m 3 QN)) ADV) (_s (_m 2 OK) OB))
private abbrev ASC:FQ.R:=(_l Rw (_k 8))
private abbrev AT5:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 2501 OK)) (_m 2504 OX)) (_m (-4999) Os)) (_m (-482) OB)) (_m (-2499) QX)) (_m 6332 QN)) (_m (-9999) Qh)) (_m 2500 SQ)) (_m 7019 (_k 0))) (_k 0))
private abbrev AT6:FQ.R:=(_l (_k 2) OK)
private abbrev AW0:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 762 OK)) (_m 3469 OX)) (_m (-4224) Os)) (_m 761 OB)) (_m (-3464) QX)) (_m 10002 QN)) (_m (-3459) Qh)) (_m 3464 SQ)) (_m 652 Xr)) (_k 0))
private abbrev AX3:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 2501 OK)) (_m 2504 OX)) (_m (-4999) Os)) (_m (-472) OB)) (_m (-2499) QX)) (_m 6551 QN)) (_m (-9999) Qh)) (_m 2500 SQ)) (_m 7029 (_k 0))) (_k 0))
private abbrev AYJ:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 2501 OK)) (_m 2504 OX)) (_m (-4999) Os)) (_m (-482) OB)) (_m (-2499) QX)) (_m 6551 QN)) (_m (-9999) Qh)) (_m 2500 SQ)) (_m 7019 (_k 0))) (_k 0))
private abbrev AVN:FQ.R:=(_t Qh (_k 1))
private abbrev AYK:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 4245 OK)) (_m 6441 OX)) (_m (-3179) Os)) (_m (-130) OB)) (_m (-6426) QX)) (_m 10005 QN)) (_m 2 Qh)) (_m 6429 SQ)) (_m 1094 Xr)) (_k 0))
private abbrev AZI:FQ.R:=(_e (_s OX Os) (_m 2 AHv))
private abbrev AWM:FQ.R:=(_l (_k 1) Os)
private abbrev Adn:FQ.R:=(_l (_k 1) UC)
private abbrev AcO:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 955 OK)) (_m 4483 OX)) (_m (-4574) Os)) (_m 952 OB)) (_m (-4469) QX)) (_m 10005 QN)) (_m (-6748) Qh)) (_m 4471 SQ)) (_m 10000 (_k 0))) (_m 909 Xr)) (_k 0))
private abbrev AX4:FQ.R:=(_l (_k 8) UC)
private abbrev Aae:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 35516 OK)) (_m 160525 OX)) (_m 2700 Os)) (_m 35513 OB)) (_m (-160510) QX)) (_m 1000005 QN)) (_m (-176028) Qh)) (_m 160513 SQ)) (_m 33334 Xr)) (_k 0))
private abbrev Af0:FQ.R:=(_l (_k 1) lA)
private abbrev AeB:FQ.R:=(_e QX (_k 0))
private abbrev AYo:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 2133 OK)) (_m 10004 OX)) (_m (-9999) Os)) (_m 2132 OB)) (_m (-9999) QX)) (_m 10002 QN)) (_m (-9999) Qh)) (_m 10000 SQ)) (_m 10001 (_k 0))) (_m 1135 Xr)) (_k 0))
private abbrev Af2:FQ.R:=(_l OK (_s OX OB))
private abbrev AX5:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 21 OK)) (_m 104 OX)) (_m (-99) Os)) (_m 20 OB)) (_m (-99) QX)) (_m 102 QN)) (_m (-99) Qh)) (_m 100 SQ)) (_m 100 (_k 0))) (_m 11 Xr)) (_k 0))
private abbrev Amu:FQ.R:=(_t OB (_k 1))
private abbrev Ar1:FQ.R:=(_e (_a (_s OK OX) OB) (_m 2 ANp))
private abbrev Ap0:FQ.R:=(_l (_k 1) Qh)
private abbrev Asu:FQ.R:=(_e (_a QN Qh) (_k 0))
private abbrev AtS:FQ.R:=(_l (_a (_s OK OX) OB) (_m (-3) Rw))
private abbrev AmQ:FQ.R:=(_l Rw (_k 32))
private abbrev AVa:FQ.R:=(_t AIy (_k 2))
private abbrev Apz:FQ.R:=(_l QX (_m 64 AIy))
private abbrev Ast:FQ.R:=(_e QX (_m 16 ATe))
private abbrev Afa:FQ.R:=(_l (_k 2) Rw)
private abbrev Aqx:FQ.R:=(_t Xw (_k 1))
private abbrev Aqf:FQ.R:=(_e OK (_s OX OB))
private abbrev AYI:FQ.R:=(_l Rw (_k 2))
private abbrev Ajq:FQ.R:=(_l (_m 8 ANL) (_a (_s OK OX) OB))
private abbrev Abm:FQ.R:=(_l Rw (_k 64))
private abbrev AlV:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 2135 OK)) (_m 10011 OX)) (_m (-9997) Os)) (_m 2132 OB)) (_m (-9997) QX)) (_m 10005 QN)) (_m 2 Qh)) (_m 9999 SQ)) (_m 10000 (_k 0))) (_m 1136 Xr)) (_k 0))
private abbrev Abn:FQ.R:=(_l (_k (-1)) AKP)
private abbrev AUj:FQ.R:=(_l QX OX)
private abbrev AWL:FQ.R:=(_l (_m 2 QX) (_a OB OX))
private abbrev AMM:FQ.R:=(_l (_m 32 AMz) QX)
private abbrev AwN:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 2501 OK)) (_m 2504 OX)) (_m (-4999) Os)) (_m (-482) OB)) (_m (-2499) QX)) (_m 6332 QN)) (_m (-9999) Qh)) (_m 2500 SQ)) (_m 7019 Os)) (_k 0))
private abbrev Axk:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 2501 OK)) (_m 2504 OX)) (_m (-4999) Os)) (_m (-482) OB)) (_m (-2499) QX)) (_m 6551 QN)) (_m (-9999) Qh)) (_m 2500 SQ)) (_m 7019 Os)) (_k 0))
private abbrev Ay4:FQ.R:=(_l (_k 2) AIy)
private abbrev AmR:FQ.R:=(_l (_m 64 AIy) QX)
private abbrev AXd:FQ.R:=(_l (_k 16) QX)
private abbrev A08:FQ.R:=(_l (_s QX (_m 2 AKP)) (_a OX QN))
private abbrev AZH:FQ.R:=(_l (_k 128) Rw)
private abbrev AuH:FQ.R:=(_l (_k 2) AMz)
private abbrev AtR:FQ.R:=(_l (_k 11) ANL)
private abbrev Ay5:FQ.R:=(_e OB (_s (_a (_m 2 QX) lA) OX))
private abbrev Aw9:FQ.R:=(_l QX (_m 32 AMz))
private abbrev BGL:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 2501 OK)) (_m 2504 OX)) (_m (-4999) Os)) (_m (-472) OB)) (_m (-2499) QX)) (_m 6551 QN)) (_m (-9999) Qh)) (_m 2500 SQ)) (_m 7029 Os)) (_k 0))
private abbrev BKB:FQ.R:=(_t Aqy (_k 5))
private abbrev BLO:FQ.R:=(_l (_s (_a (_s OK OX) OB) (_k 4)) (_m 8 Aqy))
private abbrev BMX:FQ.R:=(_t AMz (_k 2))
private abbrev BPV:FQ.R:=(_l OB (_s (_a (_m 2 QX) lA) OX))
private abbrev BPW:FQ.R:=(_l lA (_k 1))
private abbrev BPX:FQ.R:=(_l (_k 32) UC)
private abbrev BPY:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 955 OK)) (_m 4483 OX)) (_m (-4574) Os)) (_m 952 OB)) (_m (-4469) QX)) (_m 10005 QN)) (_m (-6748) Qh)) (_m 4471 SQ)) (_m 10000 Os)) (_m 909 Xr)) (_k 0))
private abbrev BSX:FQ.R:=(_l (_k 4) Xr)
private abbrev BT2:FQ.R:=(_t OK (_k 1))
private abbrev BCz:FQ.R:=(_l (_k 3) OK)
private abbrev BMY:FQ.R:=(_l (_k 0) AKP)
private abbrev BD6:FQ.R:=(_l (_k 4) UC)
private abbrev BLP:FQ.R:=(_l (_k 16) UC)
private abbrev BHM:FQ.R:=(_l (_a (_s OK OX) OB) (_m 2 AKP))
private abbrev Aaf:FQ.R:=(_e Qh (_k 0))
private abbrev BAE:FQ.R:=(_l OX (_k 0))
private abbrev BSY:FQ.R:=(_l OK (_k 1))
private abbrev BZI:FQ.R:=(_l (_g Rw) (_a (_s OK OX) OB))
private abbrev BNp:FQ.R:=(_l (_m 5 QX) (_m 4 OX))
private abbrev BXf:FQ.R:=(_t AW1 (_k 2))
private abbrev Bdg:FQ.R:=(_l QX (_m 256 AW1))
private abbrev BgA:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 2133 OK)) (_m 10004 OX)) (_m (-9999) Os)) (_m 2132 OB)) (_m (-9999) QX)) (_m 10002 QN)) (_m (-9999) Qh)) (_m 10000 SQ)) (_m 10001 Os)) (_m 1135 Xr)) (_k 0))
private abbrev BMZ:FQ.R:=(_l (_k 1) OX)
private abbrev Bh7:FQ.R:=(_l (_k 0) AHv)
private abbrev BkY:FQ.R:=(_e Os (_k 0))
private abbrev BgB:FQ.R:=(_l (_k 2) OB)
private abbrev BnE:FQ.R:=(_l (_k 1) Xw)
private abbrev Bpe:FQ.R:=(_l (_k 22) UC)
private abbrev AsS:FQ.R:=(_t ATe (_k 2))
private abbrev BgC:FQ.R:=(_l (_k 2) ATe)
private abbrev Byt:FQ.R:=(_l (_k 2) UC)
private abbrev B2J:FQ.R:=(_l (_m 4 AhZ) (_a (_s OK OX) OB))
private abbrev B53:FQ.R:=(_l (_k 2) AW1)
private abbrev BnF:FQ.R:=(_l (_m 256 AW1) QX)
private abbrev BGN:FQ.R:=(_l (_m 11 Rw) (_a (_s OK OX) OB))
private abbrev B2F:FQ.R:=(_l QX (_m 8 Rw))
private abbrev Bvd:FQ.R:=(_l (_m 8 A2W) (_s QX SQ))
private abbrev BkX:FQ.R:=(_t Fx6 (_k 5))
private abbrev Bve:FQ.R:=(_l (_s (_a (_s OK OX) OB) (_k 8)) (_m 16 Fx6))
private abbrev Bpb:FQ.R:=(_t UC (_k 22))
private abbrev BGM:FQ.R:=(_l Rw (_k 16))
private abbrev B2G:FQ.R:=(_l (_k 1) OB)
private abbrev Bvf:FQ.R:=(_l (_s QX SQ) (_m 8 A2W))
private abbrev BnD:FQ.R:=(_l OB (_k (-1)))
private abbrev CDt:FQ.R:=(_l (_s (_s OX OK) OB) (_m 2 AKP))
private abbrev Bpc:FQ.R:=(_l (_k 1) AHv)
private abbrev BPZ:FQ.R:=(_l (_s QX SQ) (_m 4 AZ3))
private abbrev Bpd:FQ.R:=(_l (_k 0) OK)
private abbrev BT3:FQ.R:=(_l (_k 11) AhZ)
private abbrev BbY:FQ.R:=(_l (_k 11) Fx8)
private abbrev B2H:FQ.R:=(_l (_m 32 Fx8) (_a (_s OK OX) OB))
private abbrev Bvg:FQ.R:=(_t Xw (_k 2))
private abbrev Byq:FQ.R:=(_l (_k 1) A2W)
private abbrev Byr:FQ.R:=(_t UC (_k 1))
private abbrev Bh6:FQ.R:=(_l (_k 11) UC)
private abbrev BD5:FQ.R:=(_t UC (_k 86))
private abbrev B2I:FQ.R:=(_l (_k 86) UC)
private abbrev BZH:FQ.R:=(_l (_k 24) UC)
private abbrev B98:FQ.R:=(_l (_k 9) UC)
private abbrev B52:FQ.R:=(_l (_k 5) UC)
private abbrev Bys:FQ.R:=(_t A2W (_k 1))
private abbrev C8X:FQ.R:=(_l (_k 21) UC)
private abbrev C8Y:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 2135 OK)) (_m 10011 OX)) (_m (-9997) Os)) (_m 2132 OB)) (_m (-9997) QX)) (_m 10005 QN)) (_m 2 Qh)) (_m 9999 SQ)) (_m 10000 Os)) (_m 1136 Xr)) (_k 0))
private abbrev DHA:FQ.R:=(_t Fx7 (_k 2))
private abbrev DHB:FQ.R:=(_l QX (_m 128 Fx7))
private abbrev DHC:FQ.R:=(_l (_k 2) Fx7)
private abbrev DRp:FQ.R:=(_l (_m 128 Fx7) QX)
private abbrev DRq:FQ.R:=(_l (_g QN) OK)
private abbrev DRr:FQ.R:=(_e lA (_k 1))
private abbrev DRs:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 21 OK)) (_m 104 OX)) (_m (-99) Os)) (_m 20 OB)) (_m (-99) QX)) (_m 102 QN)) (_m (-99) Qh)) (_m 100 SQ)) (_m 100 Os)) (_m 11 Xr)) (_k 0))
private abbrev DdH:FQ.R:=(_l (_s (_m 2 QX) QN) OX)
private abbrev BMa:FQ.R:=(_l (_m 4 AZ3) (_s QX SQ))
private abbrev Czj:FQ.R:=(_t OK (_k 3))
private abbrev CrZ:FQ.R:=(_t UC (_k 4))
private abbrev CDu:FQ.R:=(_l (_k 23) OK)
private abbrev CX9:FQ.R:=(_l (_k 17) UC)
private abbrev Cd3:FQ.R:=(_t UC (_k 8))
private abbrev DHF:FQ.R:=(_l (_k 2) Xw)
private abbrev CHy:FQ.R:=(_t Xw (_k 3))
private abbrev CkW:FQ.R:=(_t Xw (_k 4))
private abbrev BSZ:FQ.R:=(_t Xw (_k 5))
private abbrev Czk:FQ.R:=(_t Xw (_k 6))
private abbrev Czl:FQ.R:=(_t Xw (_k 7))
private abbrev Cd4:FQ.R:=(_t Xw (_k 8))
private abbrev DqR:FQ.R:=(_t Xw (_k 9))
private abbrev CkX:FQ.R:=(_t Xw (_k 10))
private abbrev D5F:FQ.R:=(_t Xw (_k 11))
private abbrev DqS:FQ.R:=(_t Xw (_k 12))
private abbrev C8b:FQ.R:=(_t Xw (_k 13))
private abbrev CkY:FQ.R:=(_t Xw (_k 14))
private abbrev DHG:FQ.R:=(_t Xw (_k 15))
private abbrev DHH:FQ.R:=(_t Xw (_k 16))
private abbrev DRt:FQ.R:=(_t Xw (_k 17))
private abbrev D5G:FQ.R:=(_t Xw (_k 18))
private abbrev DdM:FQ.R:=(_t Xw (_k 19))
private abbrev BsM:FQ.R:=(_t Xw (_k 20))
private abbrev DdN:FQ.R:=(_t Xw (_k 21))
private abbrev D49:FQ.R:=(_t Xw (_k 22))
private abbrev ELL:FQ.R:=(_t Xw (_k 23))
private abbrev DdI:FQ.R:=(_t Xw (_k 24))
private abbrev DHD:FQ.R:=(_t Xw (_k 25))
private abbrev DdJ:FQ.R:=(_t Xw (_k 26))
private abbrev B99:FQ.R:=(_l (_k 26) Xw)
private abbrev DqP:FQ.R:=(_l (_k 11) Pe)
private abbrev DHE:FQ.R:=(_l (_m 64 Pe) (_a (_s OK OX) OB))
private abbrev DdK:FQ.R:=(_e (_a (_s OK OX) OB) (_a (_m 4 EcZ) (_k 2)))
private abbrev D5A:FQ.R:=(_t AZ3 (_k 1))
private abbrev C8Z:FQ.R:=(_l (_k 12) UC)
private abbrev D5B:FQ.R:=(_t UC (_k 16))
private abbrev EcX:FQ.R:=(_t UC (_k 32))
private abbrev Bpf:FQ.R:=(_l (_k 46) OK)
private abbrev DqQ:FQ.R:=(_t Fx9 (_k 2))
private abbrev C8a:FQ.R:=(_l QX (_m 512 Fx9))
private abbrev ELM:FQ.R:=(_l (_k 2) Fx9)
private abbrev D5C:FQ.R:=(_l (_m 512 Fx9) QX)
private abbrev D5D:FQ.R:=(_l (_k 43) UC)
private abbrev ELN:FQ.R:=(_t ANp (_k 0))
private abbrev D5E:FQ.R:=(_t AHv (_k 1))
private abbrev BQ1:FQ.R:=(_t UC (_k 2))
private abbrev Czi:FQ.R:=(_l (_m 3 Rw) (_a (_s OK OX) OB))
private abbrev ELO:FQ.R:=(_t OK (_k 182))
private abbrev ELP:FQ.R:=(_l (_k 182) OK)
private abbrev DdL:FQ.R:=(_l (_k 40) UC)
private abbrev O0:FQ.R:=(_l (_k 48) UC)
private abbrev O2:FQ.R:=(_l (_k 56) UC)
private abbrev On:FQ.R:=(_l (_k 64) UC)
private abbrev P5:FQ.R:=(_l (_k 72) UC)
private abbrev P6:FQ.R:=(_l (_k 80) UC)
private abbrev P7:FQ.R:=(_l (_k 88) UC)
private abbrev P8:FQ.R:=(_l (_k 96) UC)
private abbrev P9:FQ.R:=(_l (_k 104) UC)
private abbrev PL:FQ.R:=(_l (_k 112) UC)
private abbrev PR:FQ.R:=(_l (_k 120) UC)
private abbrev Cd5:FQ.R:=(_l (_k 128) UC)
private abbrev ELQ:FQ.R:=(_l (_k 136) UC)
private abbrev DqT:FQ.R:=(_l (_k 144) UC)
private abbrev DqU:FQ.R:=(_l (_k 152) UC)
private abbrev ExS:FQ.R:=(_l (_k 160) UC)
private abbrev Byu:FQ.R:=(_l (_k 168) UC)
private abbrev ExT:FQ.R:=(_l (_k 176) UC)
private abbrev ELR:FQ.R:=(_l (_k 184) UC)
private abbrev CHz:FQ.R:=(_l (_k 192) UC)
private abbrev ExU:FQ.R:=(_l (_k 200) UC)
private abbrev ExV:FQ.R:=(_l (_k 25) UC)
private abbrev Cd6:FQ.R:=(_l (_k 33) UC)
private abbrev DdO:FQ.R:=(_l (_m 16 Rw) QX)
private abbrev CAA:FQ.R:=(_l (_a (_s OK OX) OB) (_m 8 ANL))
private abbrev ELS:FQ.R:=(_t OK (_k 46))
private abbrev ELT:FQ.R:=(_l (_a (_s OK OX) OB) (_m 16 N4))
private abbrev BnG:FQ.R:=(_l (_m 16 N4) (_a (_s OK OX) OB))
private abbrev ELU:FQ.R:=(_t AKP (_k 7))
private abbrev Fx2:FQ.R:=(_l (_k 6) AHv)
private abbrev C8c:FQ.R:=(_t UC (_k 6))
private abbrev Fx3:FQ.R:=(_t Pn (_k 2))
private abbrev FOq:FQ.R:=(_l QX (_m 16 Pn))
private abbrev Fx4:FQ.R:=(_l (_k 2) Pn)
private abbrev ExW:FQ.R:=(_l (_m 16 Pn) QX)
private abbrev Fx5:FQ.R:=(_l (_s (_m 20 OK) (_k 43)) Xr)
private abbrev GkD:FQ.R:=(_l (_a (_s OK OX) OB) (_m 4 AhZ))
private abbrev EcY:FQ.R:=(_l (_a (_s OK OX) OB) (_m 9 Rw))
private abbrev Gj9:FQ.R:=(_l (_s (_a (_s OK OX) OB) (_k 64)) (_m 128 NL))
private abbrev GkA:FQ.R:=(_l (_m 2 Nn) (_s QX SQ))
private abbrev GkB:FQ.R:=(_l (_s (_a (_s OK OX) OB) (_k 2)) (_m 4 Nr))
private abbrev Fxz:FQ.R:=(_l (_m 2 Nt) (_a (_s OK OX) OB))
private abbrev Fx0:FQ.R:=(_l (_s (_a (_s OK OX) OB) (_k 32)) (_m 64 Nz))
private abbrev Fx1:FQ.R:=(_l (_s (_s OX Rw) Os) (_m 2 Aqg))
private abbrev GkC:FQ.R:=(_l (_m 2 Aqg) (_s (_s OX Rw) Os))
private def PV:Int:=2500
private def Qx:Int:=9999
private def VN:Int:=2501
private def X8:Int:=2499
private def ZD:Int:=2505
private def ZX:Int:=40000
private def jH:Int:=5010
private def jZ:Int:=2494
private def vV:Int:=16550
private def _wj:Int:=7500
private def _wk:Int:=4999
private def _wl:Int:=2983
private def _wm:Int:=2942
private def _wn:Int:=12942
private def _wo:Int:=5001
private def _wp:Int:=7497
private def _wq:Int:=14997
private def _wr:Int:=12500
private def _ws:Int:=5000
private def _wt:Int:=18229
private def _wu:Int:=17500
private def _wv:Int:=23215
private def _ww:Int:=2654
private def _wx:Int:=5006
private def _wy:Int:=1094
private def _wz:Int:=42562
private def _wA:Int:=4471
private def _wB:Int:=18065
private def _wC:Int:=5005
private def _wD:Int:=9134
private def _wE:Int:=3179
private def _wF:Int:=95795
private def _wG:Int:=10000
private def _wH:Int:=42563
private def _wI:Int:=10441
private def _wJ:Int:=17493
private def _wK:Int:=15000
private def _wL:Int:=33334
private def _wM:Int:=10002
private def _wN:Int:=10373
private def _wO:Int:=160513
private def _wP:Int:=13200
private def _wQ:Int:=13856
private def _wR:Int:=429957
private def _wS:Int:=160510
private def _wT:Int:=10392
private def _wU:Int:=18232
private def _wV:Int:=29997
private abbrev _L0:List FQ.C:=[⟨[(_t UC (_k 0)),lE,Nf,TJ],[2,1,1,1]⟩,⟨[_r9,_rH,KS,Nw,ME,XV,Qi,Ss,TJ,Me],[2,8920,29328,4460,6794,8155,19994,6796,987,1]⟩,⟨[_r9,KS,ME,WE,NH,Ss,ZL,TJ,Me],[3,14001,10191,13681,6690,2039,8155,12248,4079]⟩,⟨[_r9,KS,ME,Ol,lM,_rE,NH,Ss,Me],[2,37483,6794,19994,13602,8155,4460,6796,1]⟩,⟨[_r9,KS,_rL,XA,ME,Ol,NH,Ss,TJ,Me],[3,27682,8155,8155,10191,13681,6690,10194,12248,4079]⟩,⟨[_r9,KS,_rL,tS,ME,XV,WE,NH,Ss,TJ],[1,4667,1,1,3397,4079,Qx,2230,3398,2723]⟩,⟨[_r9,KS,_rL,tS,ME,Ol,lM,_rE,NH,Ss],[1,18745,1,1,3397,Qx,6802,4079,2230,3398]⟩,⟨[_r9,KS,QH,ME,WE,NH,Ss,TJ,Me],[3,14001,8155,10191,13681,6690,10194,12248,4079]⟩,⟨[_r9,KS,_rU,ME,Ol,lM,_rE,NH,Ss],[1,18745,1,3397,Qx,6802,4079,2230,3398]⟩,⟨[_r9,_rH,KS,Nw,ME,Rj,Qi,PG,ZL,Me],[1,4460,2743,2230,3397,2779,855,1173,2225,2286]⟩,⟨[_r9,_r3,_rL,XA,ME,Rj,Qi,PG,UF,Me],[5,11150,25,25,16985,25558,2223,16990,10124,11943]⟩,⟨[BQ1,Wy,_rL,lE,XA,Rj,Qi,Nf,UF],[2,1,1,1,1,1,1,1,1]⟩,⟨[_r9,AWM,Byt,KS,RY,_r8,Nw,ME,Rj,Qi,Me],[2,2346,13612,13697,6796,6796,6806,6794,2039,6402,3399]⟩,⟨[_r9,_rH,KS,_rL,Nw,tS,ME,XV,Qi,PG,TJ],[1,4460,14666,6797,2230,6797,3397,4079,Qx,3398,493]⟩,⟨[_r9,_rH,KS,Nw,_rU,ME,Rj,Qi,PG,Me],[1,4460,2743,2230,2225,3397,2779,855,3398,2286]⟩,⟨[_r9,KS,ME,Rj,NH,PG,ZL,TJ,Me],[4,4987,13588,13681,8920,6402,7190,7210,Qx]⟩,⟨[_r9,_rS,_rL,XA,ME,Rj,NH,PG,UF,Me],[4,2223,20,20,13588,20891,8920,13592,7210,Qx]⟩,⟨[_r9,vJ,_rL,XA,ME,Ol,Rj,NH,PG,UF],[1,11943,5,5,3397,Qx,2723,2230,3398,6802]⟩,⟨[_r9,KS,_rL,tS,ME,Ol,XV,NH,PG,TJ],[1,14666,6797,6797,3397,Qx,4079,2230,3398,2723]⟩,⟨[_r9,_rU,ME,Rj,NH,PG,TJ,UF,Me],[4,2203,13588,18668,8920,13592,2223,4987,Qx]⟩,⟨[_r9,_rH,KS,Nw,ME,WM,Qi,ZL,TJ,Me],[3,13380,27682,6690,10191,2039,13681,10194,3519,4079]⟩,⟨[BQ1,_rL,lE,XA,WM,Nf],[2,1,1,1,1,1]⟩,⟨[_r9,Byt,KS,RY,_r8,Nw,ME,WM,Qi,PG,Me],[3,13380,27682,6675,6675,6690,10191,5558,13681,3519,4079]⟩,⟨[_r9,_rH,KS,Nw,_rU,ME,WM,Qi,PG,Me],[3,13380,27682,6690,6675,10191,5558,13681,10194,4079]⟩,⟨[_r9,KS,ME,WM,WE,NH,PG,TJ,Me],[3,14001,10191,12233,13681,6690,10194,15,4079]⟩,⟨[_r9,KS,ME,Ol,WM,lM,NH,ZL,Me],[3,27682,10191,13681,2039,10209,6690,10194,4079]⟩,⟨[_r9,KS,_rL,XA,ME,WM,WE,NH,PG,Me],[3,14001,15,15,10191,12248,13681,6690,10194,4079]⟩,⟨[_r9,_rL,XA,ME,WM,Rj,NH,PG,UF,Me],[4,20,20,13588,2223,18668,8920,13592,4987,Qx]⟩,⟨[_r9,AVN,KS,_rL,XA,ME,_rE,_r6,NH,PG],[1,Qx,8746,5,5,3397,4079,6802,2230,3398]⟩,⟨[(_t UC (_k 3)),_rL,lE,XA,_r6,NH],[2,1,1,1,1,1]⟩,⟨[_r9,(_l (_k 3) UC),KS,RY,_r8,Nw,ME,Ol,_r6,_rP,Me],[3,20418,27682,10194,10194,10209,10191,13681,2039,3519,4079]⟩,⟨[_r9,KS,_rL,tS,ME,Ol,lM,_rE,NH,PG],[1,18745,6797,6797,3397,Qx,6802,4079,2230,3398]⟩]
private theorem _H0:FQ.AXm 0 _L0=true:=by decide+kernel
private theorem VU (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx _L0 i).rs:=FQ.AYZ e 0 _L0 _H0 i
private abbrev _L1:List FQ.C:=[⟨[_r9,KS,_rU,ME,Ol,lM,_rE,NH,PG],[1,18745,6797,3397,Qx,6802,4079,2230,3398]⟩,⟨[_r9,KS,RY,_rL,Tt,Z8,AUj,AWL,Nf,Me],[2,7295,6796,9612,2051,6402,4767,2039,10862,3399]⟩,⟨[_r9,KS,RY,_rL,Tt,Z8,DdH,Nf,UF,Me],[1,1264,3398,23874,3409,7279,3403,9509,2039,680]⟩,⟨[_r9,_r3,KS,_rL,Tt,_rO,_rV,WE,TJ,Me],[3,6690,3807,24,3,2039,10194,13681,2054,4079]⟩,⟨[_rH,AWM,(_t OK (_k 0)),Wy,Nw,Ol,_rO,Me],[2,1,3,7,1,3,1,1]⟩,⟨[_rH,AWM,_rS,BT2,Wy,Nw,_rO,Me],[2,1,3,3,4,1,1,1]⟩,⟨[_r9,_rR,Byr,KS,_rL,lE,Tt,Af2,_rV,WE,Nf],[1,4079,1350,5348,8,675,1,680,3398,Qx,2905]⟩,⟨[_r9,AWM,_rR,Adn,D5A,KS,_rL,Nw,Tt,WE,BPZ,Me],[1,1173,2039,6806,13592,6706,8,3403,1,7279,3398,680]⟩,⟨[_r9,(_l (_k 1) AZ3),KS,_rL,Tt,_rO,_rV,WE,BMa,Nf,Me],[3,8216,1753,24,3,2039,12248,13681,2054,6690,4079]⟩,⟨[_r9,Bpd,vJ,_rL,Tt,Af2,_rV,WE,Nf,Me],[1,2054,3323,8,1,5,3398,7299,2230,675]⟩,⟨[Byr,lE,lM,Nf],[2,1,1,1]⟩,⟨[_r9,AVN,_r3,KS,_rL,Tt,_rO,_rV,lM,Me],[3,13681,6690,3807,24,3,2039,10194,2054,4079]⟩,⟨[_r9,Adn,AVN,AWM,D5A,KS,_rL,Nw,Tt,_rO,BPZ,Me],[3,24496,13681,5558,40776,14001,24,12248,3,2039,10194,4079]⟩,⟨[_r9,AVN,(_l (_k 1) AZ3),KS,_rL,Tt,_rO,_rV,BMa,Nf,Me],[3,13681,8216,1753,24,3,2039,12248,2054,6690,4079]⟩,⟨[_rS,Adn,Ap0,Czj,Nw,Z8,_rO,Me],[3,2,5,3,1,1,1,1]⟩,⟨[_r9,Adn,BCz,D5A,KS,_rL,Nw,Tt,Ol,Z8,Af2,BPZ],[1,5446,4079,13592,18252,8,2723,1,9506,493,680,3398]⟩,⟨[_rS,(_l (_k 1) AZ3),BQ1,lE,_rV,BMa,Nf],[1,4,2,1,1,1,1]⟩,⟨[_r9,Byt,(_t AZ3 (_k 2)),KS,_rL,Nw,Tt,Ol,Z8,_rO,BPZ,Me],[3,24496,40776,22124,24,12248,3,8123,5558,2039,10194,4079]⟩,⟨[_rS,(_l (_k 2) AZ3),CrZ,lE,_rV,BMa,Nf],[1,4,2,1,1,1,1]⟩,⟨[(_t OK (_k 5)),_rS,Ap0,BD6,Nw,Z8,_rO,Me],[3,3,5,2,1,1,1,1]⟩,⟨[_r9,(_l (_k 5) OK),KS,_rL,Tt,Ol,Af2,_rV,Nf,Me],[1,2054,10622,8,1,7299,5,3398,2230,675]⟩,⟨[_r9,vJ,_rL,Tt,Ol,_rO,_rV,lM,Nf,Me],[3,17488,24,3,13681,2039,10194,2054,6690,4079]⟩,⟨[_r9,KS,_rG,_rL,Tt,Z8,Yo,_rM,ZL,Nf,Me],[2,5706,3628,3696,462,46,3628,1589,6796,4506,3399]⟩,⟨[_r9,BKB,_r3,KS,_rG,RY,_rL,Tt,Z8,Yo,BLO,Me],[5,38136,17621,11087,12248,16990,43098,7511,6471,12248,4767,10881]⟩,⟨[BKB,_rS,(_t UC (_k 12)),Wy,_rG,_rL,lE,Tt,Yo,BLO,Nf,Me],[16,3,10,4,3,48,5,6,3,2,5,1]⟩,⟨[_r9,AWM,C8Z,BMX,KS,_rG,RY,_r8,Nw,Aw9,Yo,WE,Me],[2,307,9534,86912,7295,2039,6796,6796,4767,2716,2039,6402,3399]⟩,⟨[_r9,BKB,AuH,KS,_rG,RY,_r8,AMM,Yo,WE,BLO,Nf,Me],[5,38136,240352,11087,12248,16990,16990,7511,12248,6471,4767,11150,10881]⟩,⟨[_r9,BKB,C8Z,AVN,KS,RY,_r8,Nw,Yo,Af0,BLO,Nf,Me],[6,21728,15022,13774,17811,20388,20388,7511,10191,10191,2716,5869,11555]⟩,⟨[BKB,_rS,Ap0,(_t UC (_k 13)),_rL,lE,Tt,Yo,Af0,BLO,Nf,Me],[16,3,4,10,48,5,6,3,3,2,5,1]⟩,⟨[_r9,BKB,(_l (_k 13) UC),KS,RY,_r8,Nw,Z8,Yo,Af0,BLO,Nf,Me],[6,21728,15022,17811,20388,20388,7511,13774,10191,10191,2716,19643,11555]⟩,⟨[_r9,BKB,vJ,_rG,RY,_rL,Tt,Ol,Yo,BLO,Nf,Me],[5,38136,17558,12248,16990,43098,7511,6471,12248,4767,11150,10881]⟩,⟨[(_t AhZ (_k 11)),(_l (_k 5) Aqy),GkD,(_l (_m 8 Aqy) (_s (_a (_s OK OX) OB) (_k 4)))],[4,8,1,1]⟩]
private theorem _H1:FQ.AXm 0 _L1=true:=by decide+kernel
private theorem _c1 (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx _L1 i).rs:=FQ.AYZ e 0 _L1 _H1 i
private abbrev _L2:List FQ.C:=[⟨[_rS,(_t UC (_k 11)),_rG,_rL,lE,Tt,Yo,_rQ,Nf],[5,18,5,48,9,6,5,1,7]⟩,⟨[BT3,_rS,Bh6,(_t OK (_k 23)),BMX,Nw,B2J,Aw9,_rQ,_rP],[20,5,2,5,128,1,5,4,1,3]⟩,⟨[BT3,_rS,(_t OK (_k 23)),AuH,Wy,_rG,B2J,AMM,Yo,Me],[4,6,5,64,8,1,1,2,1,2]⟩,⟨[_r9,Bh6,CDu,BMX,KS,RY,_r8,Nw,Aw9,Z8,_rQ,WE],[1,5718,3399,126112,8066,3398,3398,2859,3941,901,136,9098]⟩,⟨[_r9,AuH,_r3,KS,_rG,RY,_r8,AMM,Yo,_rM,WE,Me],[2,14784,4460,5706,3628,6796,6796,462,3628,1589,46,3399]⟩,⟨[_r9,AuH,(_t AhZ (_k 22)),KS,_rG,RY,_r8,GkD,AMM,Yo,WE,Nf,Me],[5,240352,19068,11087,12248,16990,16990,4767,7511,12248,6471,11150,10881]⟩,⟨[_r9,(_l (_k 22) AhZ),(_t AMz (_k 3)),KS,_rG,RY,_r8,B2J,Aw9,Yo,_rM,_rQ,Nf],[4,54384,550528,17470,1198,13592,13592,13596,17204,1198,Qx,1503,5914]⟩,⟨[_r9,(_l (_k 3) AMz),KS,_rG,RY,_r8,AMM,Yo,_rM,WE,Nf,Me],[2,14784,5706,3628,6796,6796,462,3628,1589,46,4460,3399]⟩,⟨[_r9,Bh6,CDu,AVN,BMX,KS,RY,_r8,Nw,Aw9,Z8,BPV,BPW],[1,8166,3399,8146,152224,8746,3398,3398,4083,4757,1853,680,680]⟩,⟨[_r9,AVN,AuH,KS,RY,_r8,AMM,Yo,_rQ,Af0,Nf,Me],[6,19206,44352,13940,20388,20388,1386,14062,1589,14062,10202,10197]⟩,⟨[_r9,BT3,Ap0,BMX,KS,RY,_r8,B2J,Aw9,BPV,_rM,BPW,Nf],[1,13596,4509,137632,5119,3398,3398,3399,4301,452,3627,452,2230]⟩,⟨[_r9,AuH,KS,RY,_r8,AMM,Ol,Yo,_rM,Af0,Nf,Me],[2,14784,5752,6796,6796,462,46,3628,1589,3628,4460,3399]⟩,⟨[_r9,BT3,vJ,BMX,Wy,RY,_r8,B2J,Aw9,_rM,_rQ,Nf],[1,13596,4667,137632,1797,3398,3398,3399,4301,2949,226,1778]⟩,⟨[_r9,vJ,AuH,_rG,RY,_r8,AMM,Ol,Yo,_rM,Nf,Me],[2,5752,14784,3628,6796,6796,462,46,3628,1589,4460,3399]⟩,⟨[AT5,_rX,XA,ME,Rj,Qi,ZL,Nf,UF,Me],[5,12520,12520,12495,21436,4691,_wr,24995,2373,11326]⟩,⟨[AT5,KS,_rX,tS,ME,XV,Qi,ZL,Nf,TJ],[1,13348,VN,VN,X8,_wl,Qx,PV,_wk,2022]⟩,⟨[AT5,_r3,QH,ME,Rj,Qi,ZL,TJ,Me],[1,_wk,2165,X8,4016,667,PV,339,2333]⟩,⟨[_rH,AWM,BT2,Wy,Nw,_rU,Qi,Me],[2,1,3,7,1,1,3,1]⟩,⟨[AT5,_rH,_rR,KS,Nw,QH,ME,Qi,ZL,Nf],[1,4044,_wl,16331,2022,482,X8,Qx,PV,2977]⟩,⟨[AT5,KS,ME,Rj,WE,NH,ZL,TJ,Me],[2,5161,4998,1537,9994,9998,_ws,5008,VN]⟩,⟨[AT5,KS,ME,Ol,Rj,lM,NH,ZL,Me],[2,15155,4998,9994,1537,5008,9998,_ws,VN]⟩,⟨[AT5,KS,_rX,XA,ME,WM,Qi,ZL,Nf,Me],[3,28112,7512,7512,_wp,9049,_wB,_wj,_wq,_wl]⟩,⟨[AT5,_r3,KS,ME,WM,Qi,ZL,TJ,Me],[3,_wq,28112,_wp,1537,_wB,_wj,7512,_wl]⟩,⟨[AT5,KS,ME,WM,WE,NH,ZL,TJ,Me],[3,10047,_wp,1537,_wB,_wq,_wj,7512,_wl]⟩,⟨[AT5,KS,_rX,XA,ME,Ol,WM,NH,ZL,Me],[3,28112,7512,7512,_wp,_wB,9049,_wq,_wj,_wl]⟩,⟨[AT5,KS,_rX,tS,ME,Ol,lM,_rE,NH,ZL],[1,16331,VN,VN,X8,Qx,_wC,_wl,_wk,PV]⟩,⟨[AT5,KS,_rU,ME,Ol,lM,_rE,NH,ZL],[1,16331,VN,X8,Qx,_wC,_wl,_wk,PV]⟩,⟨[AT5,_rX,XA,ME,Rj,Qi,Ss,Nf,UF,Me],[5,25020,25020,12495,21436,4691,_wr,24995,2373,11326]⟩,⟨[AT5,_rH,KS,_rX,Nw,tS,ME,XV,Qi,BAE,Ss],[1,9998,13348,1,_wk,1,X8,_wl,Qx,2977,PV]⟩,⟨[AT5,Adn,KS,_rX,Nw,tS,ME,XV,Qi,Ss,Nf],[1,4044,13348,1,2022,1,X8,_wl,Qx,PV,2977]⟩,⟨[AT5,_rH,KS,_rX,Nw,tS,ME,XV,Qi,_rE,Ss],[1,9998,16325,1,_wk,1,X8,6,Qx,2977,PV]⟩,⟨[Byr,Wy,lE,XV,Qi,BgB,Nf],[2,1,1,1,1,1,1]⟩]
private theorem _H2:FQ.AXm 0 _L2=true:=by decide+kernel
private theorem _c2 (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx _L2 i).rs:=FQ.AYZ e 0 _L2 _H2 i
private abbrev _L3:List FQ.C:=[⟨[Wy,_rX,tS,XV,Qi,BSY],[1,1,1,1,1,1]⟩,⟨[AT5,_r3,QH,ME,Rj,Qi,Ss,TJ,Me],[1,_wk,4665,X8,4016,667,PV,339,2333]⟩,⟨[AT5,_rH,_rR,KS,Nw,QH,ME,Qi,Ss,Nf],[1,4044,_wl,16331,2022,2982,X8,Qx,PV,2977]⟩,⟨[AT5,_rX,XA,ME,Ol,Rj,NH,Ss,UF,Me],[5,25020,25020,12495,4691,21436,24995,_wr,2373,11326]⟩,⟨[AT5,KS,_rX,tS,ME,XV,WE,NH,Ss,TJ],[1,3349,1,1,X8,_wl,Qx,_wk,PV,2022]⟩,⟨[AT5,KS,_rX,tS,ME,Ol,lM,_rE,NH,Ss],[1,16331,1,1,X8,Qx,_wC,_wl,_wk,PV]⟩,⟨[AT5,KS,ME,XV,WE,NH,Ss,TJ,Me],[2,6698,4998,5963,19994,9998,_ws,4045,1]⟩,⟨[AT5,QH,ME,Ol,Rj,lM,NH,Ss,Me],[1,4665,X8,667,4016,339,_wk,PV,2333]⟩,⟨[AT5,_r3,_rX,XA,ME,Rj,Qi,PG,UF,Me],[5,24995,20,20,12495,21436,4691,_wr,2373,11326]⟩,⟨[D5B,Wy,_rX,lE,XA,Rj,Qi,Nf,UF],[2,1,1,1,1,1,1,1,1]⟩,⟨[AT5,BLP,_rX,Nw,XA,ZL,ME,Rj,Qi,Nf,Me],[1,678,2165,339,2165,PV,X8,4016,667,4660,2333]⟩,⟨[AT5,RY,_rX,AtS,ME,Rj,Qi,Nf,UF,Me],[5,_wr,25060,12520,12495,21436,4691,24995,2373,11326]⟩,⟨[_rX,XA,Czi],[4,1,1]⟩,⟨[_rX,XA,tS],[2,1,1]⟩,⟨[AWM,BLP,BT2,Wy,AmQ,Nw,BZI,Qi,Me],[1,2,3,7,1,1,1,3,1]⟩,⟨[AT5,BLP,_rR,KS,Nw,ME,Rj,Qi,PG,Nf],[1,8,_wo,16331,4,X8,2018,Qx,PV,4995]⟩,⟨[AT5,KS,_rX,tS,ME,XV,Rj,Qi,PG,Nf],[1,11326,_wo,_wo,X8,_wC,2022,Qx,PV,_wk]⟩,⟨[AT5,_r3,_rU,ME,Rj,Qi,PG,TJ,Me],[1,_wk,335,X8,4016,667,PV,339,2333]⟩,⟨[AT5,_rH,_rR,KS,Nw,ME,Rj,Qi,PG,Nf],[1,8,_wo,16331,4,X8,2018,Qx,PV,4995]⟩,⟨[AT5,_rS,_rX,XA,ME,Rj,NH,PG,UF,Me],[4,4691,16,16,9996,18087,19996,_wG,22,Qx]⟩,⟨[AT5,vJ,_rX,XA,ME,Ol,Rj,NH,PG,UF],[1,11326,4,4,X8,Qx,2022,_wk,PV,_wC]⟩,⟨[AT5,KS,_rX,tS,ME,Ol,XV,NH,PG,TJ],[1,13348,_wo,_wo,X8,Qx,_wl,_wk,PV,2022]⟩,⟨[AT5,_rU,ME,Rj,WE,NH,PG,TJ,Me],[3,2339,_wp,10047,4669,_wq,_wj,2351,6332]⟩,⟨[AT5,_rU,ME,Ol,Rj,lM,NH,PG,Me],[1,335,X8,667,4016,339,_wk,PV,2333]⟩,⟨[AT5,KS,_rX,XA,ME,WM,Qi,Ss,Nf,Me],[3,28112,15012,15012,_wp,9049,_wB,_wj,_wq,_wl]⟩,⟨[AT5,_r3,KS,QH,ME,Qi,Ss,TJ,Me],[3,_wq,28112,5963,_wp,_wB,_wj,9049,_wl]⟩,⟨[AT5,KS,_rX,XA,ME,Ol,WM,NH,Ss,Me],[3,28112,15012,15012,_wp,_wB,9049,_wq,_wj,_wl]⟩,⟨[AT5,KS,_rU,ME,Ol,lM,_rE,NH,Ss],[1,16331,1,X8,Qx,_wC,_wl,_wk,PV]⟩,⟨[AT5,_r3,KS,_rX,XA,ME,WM,Qi,PG,Me],[3,_wq,28112,12,12,_wp,9049,_wB,_wj,_wl]⟩,⟨[D5B,_rX,lE,XA,WM,Nf],[2,1,1,1,1,1]⟩,⟨[AT5,BLP,KS,Nw,ZL,ME,WM,Qi,Nf,Me],[3,15024,28112,7512,_wj,_wp,1537,_wB,7485,_wl]⟩,⟨[AT5,KS,RY,_rX,AtS,ME,WM,Qi,Nf,Me],[3,28112,_wj,15036,7512,_wp,9049,_wB,_wq,_wl]⟩]
private theorem _H3:FQ.AXm 0 _L3=true:=by decide+kernel
private theorem _c3 (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx _L3 i).rs:=FQ.AYZ e 0 _L3 _H3 i
private abbrev _L4:List FQ.C:=[⟨[AT5,BLP,_rR,KS,RY,AmQ,Nw,ME,Qi,PG,Nf],[1,4044,_wl,16331,2018,2018,2022,X8,Qx,482,2977]⟩,⟨[AT5,KS,_rX,tS,ME,XV,Qi,PG,Nf,TJ],[1,13348,_wo,_wo,X8,_wl,Qx,PV,_wk,2022]⟩,⟨[AT5,_r3,KS,ME,WM,Qi,PG,TJ,Me],[3,_wq,28112,_wp,9037,_wB,_wj,12,_wl]⟩,⟨[AT5,_rH,_rR,KS,Nw,_rU,ME,Qi,PG,Nf],[1,4044,_wl,16331,2022,2018,X8,Qx,PV,2977]⟩,⟨[AT5,KS,ME,WM,WE,NH,PG,TJ,Me],[3,10047,_wp,9037,_wB,_wq,_wj,12,_wl]⟩,⟨[AT5,KS,_rX,XA,ME,WM,WE,NH,PG,Me],[3,10047,12,12,_wp,9049,_wB,_wq,_wj,_wl]⟩,⟨[AT5,_rS,_rX,XA,ME,WM,Rj,NH,PG,Me],[4,4669,16,16,9996,22,_wB,19996,_wG,Qx]⟩,⟨[AT5,AVN,KS,_rX,XA,ME,_rE,_r6,NH,PG],[1,Qx,6332,4,4,X8,_wl,_wC,_wk,PV]⟩,⟨[(_t UC (_k 17)),_rX,lE,XA,_r6,NH],[2,1,1,1,1,1]⟩,⟨[AT5,CX9,KS,Nw,ZL,ME,Ol,_r6,NH,Me],[3,15024,28112,7512,_wj,_wp,_wB,1537,7485,_wl]⟩,⟨[AT5,KS,RY,_rX,AtS,ME,Ol,_r6,NH,Me],[3,28112,_wj,15036,7512,_wp,_wB,9049,_wq,_wl]⟩,⟨[AT5,CX9,KS,RY,AmQ,Nw,BZI,ME,Ol,NH,Me],[3,18098,28112,_wj,9037,9049,1537,_wp,_wB,5948,_wl]⟩,⟨[AT5,vJ,_rX,XA,ME,Ol,WM,_rE,NH,PG],[1,16331,4,4,X8,Qx,_wC,_wl,_wk,PV]⟩,⟨[AT5,KS,_rX,tS,ME,Ol,lM,_rE,NH,PG],[1,16331,_wo,_wo,X8,Qx,_wC,_wl,_wk,PV]⟩,⟨[AT5,KS,_rU,ME,Ol,lM,_rE,NH,PG],[1,16331,_wo,X8,Qx,_wC,_wl,_wk,PV]⟩,⟨[AwN,KS,RY,_rX,Tt,Ol,Z8,BNp,UF,Me],[1,9400,PV,2548,631,6051,2020,626,1537,482]⟩,⟨[AwN,KS,RY,_rX,Tt,Ol,Z8,AUj,AWL,Me],[2,11115,_ws,7376,1547,5954,4040,3471,1537,VN]⟩,⟨[AwN,KS,_rX,Tt,Z8,_rO,_rV,WE,TJ,Me],[3,2547,24,3,6060,1537,_wj,12005,1549,_wl]⟩,⟨[AwN,AVN,KS,_rX,Tt,Z8,_rO,_rV,lM,Me],[3,12005,2547,24,3,6060,1537,_wj,1549,_wl]⟩,⟨[_rS,Ap0,Adn,Czj,Nw,Z8,_rO,Me],[3,5,2,3,1,1,1,1]⟩,⟨[AwN,Adn,BCz,(_t N8 (_k 1)),KS,_rX,Nw,Tt,Ol,Z8,Af2,(_l (_s QX SQ) (_m 32 N8))],[1,4044,_wl,80000,12289,8,2022,1,5957,4042,482,PV]⟩,⟨[AwN,(_l (_k 1) N8),KS,_rX,Tt,Z8,_rO,_rV,(_l (_m 32 N8) (_s QX SQ)),Nf,Me],[3,49568,998,24,3,_wB,1537,9049,1549,12005,_wl]⟩,⟨[AwN,vJ,_rX,Tt,Ol,Z8,_rO,_rV,lM,Me],[3,14552,24,3,12005,6060,1537,_wj,1549,_wl]⟩,⟨[AwN,KS,_rG,_rX,Tt,Ol,Z8,Yo,_rM,ZL,Me],[2,5330,2694,3120,390,1326,4040,2694,1157,_ws,VN]⟩,⟨[AwN,(_t Nz (_k 5)),KS,_rG,RY,_rX,Tt,Ol,Z8,Yo,Fx0,Me],[5,222144,15639,9049,_wr,32324,5603,7943,10100,9049,3471,7988]⟩,⟨[(_t Fx8 (_k 11)),(_l (_k 5) Nz),(_l (_a (_s OK OX) OB) (_m 32 Fx8)),(_l (_m 64 Nz) (_s (_a (_s OK OX) OB) (_k 32)))],[32,64,1,1]⟩,⟨[BD5,_rS,_r3,Wy,_rG,_rX,lE,Tt,Yo,_rM],[6,1,3,4,1,16,3,2,1,1]⟩,⟨[_rS,(_t UC (_k 85)),_rG,_rX,lE,Tt,Yo,_rQ,Nf],[5,18,5,48,9,6,5,1,7]⟩,⟨[BbY,_rS,AWM,(_l (_k 85) UC),ELO,BXf,Nw,B2H,Bdg,_rQ],[160,5,3,2,5,1024,1,5,4,1]⟩,⟨[BD5,_rS,B53,_rG,lE,BnF,Yo,_rQ,Nf],[18,5,1536,5,9,6,5,1,7]⟩,⟨[AwN,AWM,(_l (_k 85) UC),ELP,BXf,KS,RY,AmQ,Nw,Bdg,_rQ,WE],[5,21656,21184,12505,3692288,29250,_wr,_wr,10592,14423,482,49995]⟩,⟨[BD5,_rS,_rX,lE,Tt,Yo,_rQ,Af0,Nf],[18,5,48,9,6,5,1,5,7]⟩]
private theorem _H4:FQ.AXm 0 _L4=true:=by decide+kernel
private theorem _c4 (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx _L4 i).rs:=FQ.AYZ e 0 _L4 _H4 i
private abbrev _L5:List FQ.C:=[⟨[BD5,_r3,Wy,_rG,_rX,lE,Tt,Ol,Yo,_rM],[6,3,5,1,16,3,2,1,1,1]⟩,⟨[AwN,BbY,BD5,vJ,AWM,BXf,Wy,RY,AmQ,lE,B2H,Bdg,_rM],[1,80032,1922,3349,1059,639744,1933,PV,PV,961,VN,X8,_wl]⟩,⟨[BD5,B53,Wy,_rG,lE,BnF,Ol,Yo,_rQ,Nf],[18,1536,5,5,9,6,5,5,1,7]⟩,⟨[BbY,B2I,_rS,ELO,BXf,Nw,B2H,Bdg,_rQ,_rP],[160,2,5,5,1024,1,5,4,1,3]⟩,⟨[AwN,_rS,ELO,B53,Wy,_rG,RY,AmQ,BnF,Yo,_rP,Me],[1,2626,3471,642304,1945,2504,PV,PV,2509,2504,2020,2986]⟩,⟨[AwN,B2I,ELP,BXf,KS,RY,AmQ,Nw,Bdg,Z8,_rQ,WE],[5,21184,12505,3692288,29250,_wr,_wr,10592,14423,21656,482,28339]⟩,⟨[AwN,B53,KS,_rG,RY,AmQ,BnF,Z8,Yo,_rM,WE,Me],[2,99840,4004,2694,_ws,_ws,390,4040,2694,1157,1326,VN]⟩,⟨[AwN,BbY,B2I,vJ,BXf,RY,AmQ,Nw,B2H,Bdg,Z8,_rQ,WE],[5,400160,26186,16745,6253312,_wr,_wr,13093,12505,24427,29159,_wl,20836]⟩,⟨[AwN,vJ,B53,_rG,RY,AmQ,BnF,Z8,Yo,_rM,WE,Me],[2,4004,99840,2694,_ws,_ws,390,4040,2694,1157,1326,VN]⟩,⟨[AwN,BbY,B2I,BXf,KS,RY,AmQ,Nw,B2H,Bdg,Z8,BPV,BPW,_rP],[1,80032,15976,2167040,6332,PV,PV,7988,VN,8465,Qx,_wl,_wl,9]⟩,⟨[AwN,B53,KS,RY,AmQ,BnF,Ol,Z8,Yo,_rM,Af0,Me],[2,99840,5330,_ws,_ws,390,1326,4040,2694,1157,2694,VN]⟩,⟨[AYJ,KS,_rX,XA,ME,Ol,ZL,Nf,TJ,UF],[1,13567,482,482,X8,Qx,PV,_wk,2022,_wl]⟩,⟨[AYJ,KS,_rX,tS,ME,Ol,XV,ZL,Nf,TJ],[1,13567,VN,VN,X8,Qx,_wl,PV,_wk,2022]⟩,⟨[AYJ,_r3,KS,_rU,ME,Qi,ZL,TJ,Me],[3,_wq,28769,1537,_wp,_wB,_wj,9049,_wl]⟩,⟨[AYJ,_rH,_rR,KS,Nw,QH,ME,Qi,ZL,Nf],[1,4044,_wl,vV,2022,482,X8,Qx,PV,2977]⟩,⟨[AYJ,KS,_rU,ME,WE,NH,ZL,TJ,Me],[3,10704,1537,_wp,_wB,_wq,_wj,9049,_wl]⟩,⟨[AYJ,KS,_rU,ME,Ol,lM,_rE,NH,ZL],[1,vV,VN,X8,Qx,_wC,_wl,_wk,PV]⟩,⟨[AYJ,_rX,XA,ME,Rj,Qi,Ss,Nf,UF,Me],[1,5004,5004,X8,4331,763,PV,_wk,387,2309]⟩,⟨[AYJ,_rH,KS,_rX,Nw,tS,ME,XV,Qi,BAE,Ss],[1,9998,13567,1,_wk,1,X8,_wl,Qx,2977,PV]⟩,⟨[AYJ,Adn,KS,_rX,Nw,tS,ME,XV,Qi,Ss,Nf],[1,4044,13567,1,2022,1,X8,_wl,Qx,PV,2977]⟩,⟨[AYJ,_rH,KS,_rX,Nw,tS,ME,XV,Qi,_rE,Ss],[1,9998,16544,1,_wk,1,X8,6,Qx,2977,PV]⟩,⟨[AYJ,_r3,QH,ME,Rj,Qi,Ss,TJ,Me],[7,34993,33093,_wJ,28769,3793,_wu,1935,vV]⟩,⟨[AYJ,_rH,_rR,KS,Nw,QH,ME,Qi,Ss,Nf],[1,4044,_wl,vV,2022,2982,X8,Qx,PV,2977]⟩,⟨[AYJ,_rX,XA,ME,Ol,Rj,NH,Ss,UF,Me],[1,5004,5004,X8,763,4331,_wk,PV,387,2309]⟩,⟨[AYJ,KS,_rX,tS,ME,XV,WE,NH,Ss,TJ],[1,3568,1,1,X8,_wl,Qx,_wk,PV,2022]⟩,⟨[AYJ,KS,_rX,tS,ME,Ol,lM,_rE,NH,Ss],[1,vV,1,1,X8,Qx,_wC,_wl,_wk,PV]⟩,⟨[AYJ,KS,ME,XV,WE,NH,Ss,TJ,Me],[2,7136,4998,5963,19994,9998,_ws,4045,1]⟩,⟨[AYJ,QH,ME,Ol,Rj,lM,NH,Ss,Me],[7,33093,_wJ,3793,28769,1935,34993,_wu,vV]⟩,⟨[AYJ,_r3,_rX,XA,ME,Rj,Qi,PG,UF,Me],[1,_wk,4,4,X8,4331,763,PV,387,2309]⟩,⟨[AYJ,BLP,_rX,Nw,XA,ZL,ME,Rj,Qi,Nf,Me],[7,3870,15593,1935,15593,_wu,_wJ,28769,3793,33058,vV]⟩,⟨[AYJ,RY,_rX,AtS,ME,Rj,Qi,Nf,UF,Me],[1,PV,5012,2504,X8,4331,763,_wk,387,2309]⟩,⟨[AYJ,BLP,_rR,KS,Nw,ME,Rj,Qi,PG,Nf],[1,8,_wo,vV,4,X8,2018,Qx,PV,4995]⟩]
private theorem _H5:FQ.AXm 0 _L5=true:=by decide+kernel
private theorem _c5 (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx _L5 i).rs:=FQ.AYZ e 0 _L5 _H5 i
private abbrev _L6:List FQ.C:=[⟨[AYJ,KS,_rX,tS,ME,XV,Rj,Qi,PG,Nf],[1,11545,_wo,_wo,X8,_wC,2022,Qx,PV,_wk]⟩,⟨[AYJ,_r3,_rU,ME,Rj,Qi,PG,TJ,Me],[7,34993,1907,_wJ,28769,3793,_wu,1935,vV]⟩,⟨[AYJ,_rH,_rR,KS,Nw,ME,Rj,Qi,PG,Nf],[1,8,_wo,vV,4,X8,2018,Qx,PV,4995]⟩,⟨[AYJ,_rS,_rX,XA,ME,Rj,NH,PG,UF,Me],[4,3815,16,16,9996,18087,19996,_wG,22,Qx]⟩,⟨[AYJ,vJ,_rX,XA,ME,Ol,Rj,NH,PG,UF],[1,11545,4,4,X8,Qx,2022,_wk,PV,_wC]⟩,⟨[AYJ,KS,_rX,tS,ME,Ol,XV,NH,PG,TJ],[1,13567,_wo,_wo,X8,Qx,_wl,_wk,PV,2022]⟩,⟨[AYJ,_rU,ME,Rj,WE,NH,PG,TJ,Me],[3,1901,_wp,10704,3793,_wq,_wj,1913,6551]⟩,⟨[AYJ,_rU,ME,Ol,Rj,lM,NH,PG,Me],[7,1907,_wJ,3793,28769,1935,34993,_wu,vV]⟩,⟨[AYJ,KS,_rX,XA,ME,WM,Qi,Ss,Nf,Me],[3,28769,15012,15012,_wp,9049,_wB,_wj,_wq,_wl]⟩,⟨[AYJ,_r3,KS,QH,ME,Qi,Ss,TJ,Me],[3,_wq,28769,5963,_wp,_wB,_wj,9049,_wl]⟩,⟨[AYJ,KS,_rX,XA,ME,Ol,WM,NH,Ss,Me],[3,28769,15012,15012,_wp,_wB,9049,_wq,_wj,_wl]⟩,⟨[AYJ,KS,_rU,ME,Ol,lM,_rE,NH,Ss],[1,vV,1,X8,Qx,_wC,_wl,_wk,PV]⟩,⟨[AYJ,_r3,KS,_rX,XA,ME,WM,Qi,PG,Me],[3,_wq,28769,12,12,_wp,9049,_wB,_wj,_wl]⟩,⟨[AYJ,BLP,KS,Nw,ZL,ME,WM,Qi,Nf,Me],[3,15024,28769,7512,_wj,_wp,1537,_wB,7485,_wl]⟩,⟨[AYJ,KS,RY,_rX,AtS,ME,WM,Qi,Nf,Me],[3,28769,_wj,15036,7512,_wp,9049,_wB,_wq,_wl]⟩,⟨[AYJ,BLP,_rR,KS,RY,AmQ,Nw,ME,Qi,PG,Nf],[1,4044,_wl,vV,2018,2018,2022,X8,Qx,482,2977]⟩,⟨[AYJ,KS,_rX,tS,ME,XV,Qi,PG,Nf,TJ],[1,13567,_wo,_wo,X8,_wl,Qx,PV,_wk,2022]⟩,⟨[AYJ,_r3,KS,ME,WM,Qi,PG,TJ,Me],[3,_wq,28769,_wp,9037,_wB,_wj,12,_wl]⟩,⟨[AYJ,_rH,_rR,KS,Nw,_rU,ME,Qi,PG,Nf],[1,4044,_wl,vV,2022,2018,X8,Qx,PV,2977]⟩,⟨[AYJ,KS,ME,WM,WE,NH,PG,TJ,Me],[3,10704,_wp,9037,_wB,_wq,_wj,12,_wl]⟩,⟨[AYJ,KS,_rX,XA,ME,WM,WE,NH,PG,Me],[3,10704,12,12,_wp,9049,_wB,_wq,_wj,_wl]⟩,⟨[AYJ,_rS,_rX,XA,ME,WM,Rj,NH,PG,Me],[4,3793,16,16,9996,22,_wB,19996,_wG,Qx]⟩,⟨[AYJ,AVN,KS,_rX,XA,ME,_rE,_r6,NH,PG],[1,Qx,6551,4,4,X8,_wl,_wC,_wk,PV]⟩,⟨[AYJ,CX9,KS,Nw,ZL,ME,Ol,_r6,NH,Me],[3,15024,28769,7512,_wj,_wp,_wB,1537,7485,_wl]⟩,⟨[AYJ,KS,RY,_rX,AtS,ME,Ol,_r6,NH,Me],[3,28769,_wj,15036,7512,_wp,_wB,9049,_wq,_wl]⟩,⟨[AYJ,CX9,KS,RY,AmQ,Nw,BZI,ME,Ol,NH,Me],[3,18098,28769,_wj,9037,9049,1537,_wp,_wB,5948,_wl]⟩,⟨[AYJ,vJ,_rX,XA,ME,Ol,WM,_rE,NH,PG],[1,vV,4,4,X8,Qx,_wC,_wl,_wk,PV]⟩,⟨[AYJ,KS,_rX,tS,ME,Ol,lM,_rE,NH,PG],[1,vV,_wo,_wo,X8,Qx,_wC,_wl,_wk,PV]⟩,⟨[AYJ,KS,_rU,ME,Ol,lM,_rE,NH,PG],[1,vV,_wo,X8,Qx,_wC,_wl,_wk,PV]⟩,⟨[Axk,KS,RY,_rX,Tt,Ol,Z8,BNp,UF,Me],[1,9619,PV,2548,631,6051,2020,626,1537,482]⟩,⟨[Axk,KS,RY,_rX,Tt,Ol,Z8,AUj,AWL,Me],[2,11553,_ws,7376,1547,5954,4040,3471,1537,VN]⟩,⟨[Axk,KS,_rX,Tt,Z8,_rO,_rV,WE,TJ,Me],[3,3204,24,3,6060,1537,_wj,12005,1549,_wl]⟩]
private theorem _H6:FQ.AXm 0 _L6=true:=by decide+kernel
private theorem _c6 (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx _L6 i).rs:=FQ.AYZ e 0 _L6 _H6 i
private abbrev _L7:List FQ.C:=[⟨[Axk,AVN,KS,_rX,Tt,Z8,_rO,_rV,lM,Me],[3,12005,3204,24,3,6060,1537,_wj,1549,_wl]⟩,⟨[Axk,Adn,BCz,(_t N8 (_k 1)),KS,_rX,Nw,Tt,Ol,Z8,Af2,(_l (_s QX SQ) (_m 32 N8))],[1,4044,_wl,80000,12508,8,2022,1,5957,4042,482,PV]⟩,⟨[Axk,(_l (_k 1) N8),KS,_rX,Tt,Z8,_rO,_rV,(_l (_m 32 N8) (_s QX SQ)),Nf,Me],[3,49568,1655,24,3,_wB,1537,9049,1549,12005,_wl]⟩,⟨[Axk,vJ,_rX,Tt,Ol,Z8,_rO,_rV,lM,Me],[3,15209,24,3,12005,6060,1537,_wj,1549,_wl]⟩,⟨[Axk,KS,_rG,_rX,Tt,Ol,Z8,Yo,_rM,ZL,Me],[2,5768,2694,3120,390,1326,4040,2694,1157,_ws,VN]⟩,⟨[Axk,(_t Nz (_k 5)),KS,_rG,RY,_rX,Tt,Ol,Z8,Yo,Fx0,Me],[5,222144,16734,9049,_wr,32324,5603,7943,10100,9049,3471,7988]⟩,⟨[Axk,AWM,(_l (_k 85) UC),ELP,BXf,KS,RY,AmQ,Nw,Bdg,_rQ,WE],[5,21656,21184,12505,3692288,30345,_wr,_wr,10592,14423,482,49995]⟩,⟨[Axk,BbY,BD5,vJ,AWM,BXf,Wy,RY,AmQ,lE,B2H,Bdg,_rM],[1,80032,1922,3568,1059,639744,1933,PV,PV,961,VN,X8,_wl]⟩,⟨[Axk,_rS,ELO,B53,Wy,_rG,RY,AmQ,BnF,Yo,_rP,Me],[1,2407,3471,642304,1945,2504,PV,PV,2509,2504,2020,2986]⟩,⟨[Axk,B2I,ELP,BXf,KS,RY,AmQ,Nw,Bdg,Z8,_rQ,WE],[5,21184,12505,3692288,30345,_wr,_wr,10592,14423,21656,482,28339]⟩,⟨[Axk,B53,KS,_rG,RY,AmQ,BnF,Z8,Yo,_rM,WE,Me],[2,99840,4442,2694,_ws,_ws,390,4040,2694,1157,1326,VN]⟩,⟨[Axk,BbY,B2I,vJ,BXf,RY,AmQ,Nw,B2H,Bdg,Z8,_rQ,WE],[5,400160,26186,17840,6253312,_wr,_wr,13093,12505,24427,29159,_wl,20836]⟩,⟨[Axk,vJ,B53,_rG,RY,AmQ,BnF,Z8,Yo,_rM,WE,Me],[2,4442,99840,2694,_ws,_ws,390,4040,2694,1157,1326,VN]⟩,⟨[Axk,BbY,B2I,BXf,KS,RY,AmQ,Nw,B2H,Bdg,Z8,BPV,BPW,_rP],[1,80032,15976,2167040,6551,PV,PV,7988,VN,8465,Qx,_wl,_wl,9]⟩,⟨[Axk,B53,KS,RY,AmQ,BnF,Ol,Z8,Yo,_rM,Af0,Me],[2,99840,5768,_ws,_ws,390,1326,4040,2694,1157,2694,VN]⟩,⟨[Yy,yX,XA,ME,Rj,Qi,Ss,Nf,UF,Me],[5,25025,25025,12495,18256,18251,_wr,24995,9158,7936]⟩,⟨[Yy,_rH,KS,yX,Nw,tS,ME,XV,Qi,BAE,Ss],[1,9998,_wG,1,_wk,1,X8,_wm,Qx,2935,PV]⟩,⟨[Yy,Adn,KS,yX,Nw,tS,ME,XV,Qi,Ss,Nf],[1,4128,_wG,1,2064,1,X8,_wm,Qx,PV,2935]⟩,⟨[Yy,_rH,KS,yX,Nw,tS,ME,XV,Qi,_rE,Ss],[1,9998,12935,1,_wk,1,X8,7,Qx,2935,PV]⟩,⟨[Wy,yX,tS,XV,Qi,BSY],[1,1,1,1,1,1]⟩,⟨[Yy,_r3,QH,ME,Rj,Qi,Ss,TJ,Me],[7,34993,25877,_wJ,_wU,18225,_wu,9158,_wn]⟩,⟨[Yy,_rH,_rR,KS,Nw,QH,ME,Qi,Ss,Nf],[1,4128,_wm,_wn,2064,2941,X8,Qx,PV,2935]⟩,⟨[Yy,yX,XA,ME,Ol,Rj,NH,Ss,UF,Me],[5,25025,25025,12495,18251,18256,24995,_wr,9158,7936]⟩,⟨[Yy,KS,yX,tS,ME,XV,WE,NH,Ss,TJ],[1,1,1,1,X8,_wm,Qx,_wk,PV,2064]⟩,⟨[Yy,KS,yX,tS,ME,Ol,lM,_rE,NH,Ss],[1,_wn,1,1,X8,Qx,_wx,_wm,_wk,PV]⟩,⟨[Yy,QH,ME,Rj,WE,NH,Ss,TJ,Me],[1,1961,X8,1,6075,_wk,PV,3044,981]⟩,⟨[Yy,QH,ME,Ol,Rj,lM,NH,Ss,Me],[7,25877,_wJ,18225,_wU,9158,34993,_wu,_wn]⟩,⟨[Cd3,Wy,yX,lE,XA,Rj,Qi,Nf,UF],[2,1,1,1,1,1,1,1,1]⟩,⟨[Yy,AX4,_r3,Nw,ME,Rj,Qi,PG,UF,Me],[5,50,24970,25,12495,18236,18231,_wr,9123,7941]⟩,⟨[Yy,AX4,yX,Nw,XA,ZL,ME,Rj,Qi,Nf,Me],[7,18316,8377,9158,8377,_wu,_wJ,_wU,18225,25835,_wn]⟩,⟨[Yy,RY,yX,AtS,ME,Rj,Qi,Nf,UF,Me],[5,_wr,25075,12525,12495,18256,18251,24995,9158,7936]⟩,⟨[yX,XA,Czi],[4,1,1]⟩]
private theorem _H7:FQ.AXm 0 _L7=true:=by decide+kernel
private theorem _c7 (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx _L7 i).rs:=FQ.AYZ e 0 _L7 _H7 i
private abbrev _L8:List FQ.C:=[⟨[yX,XA,tS],[2,1,1]⟩,⟨[Yy,AX4,BT2,Aqx,Nw,_rK,Rj,Qi,XK,Nf,Me],[7,35070,8377,280000,17535,7,9855,18225,_wu,17458,_wn]⟩,⟨[(_t Aqg (_k 0)),Wy,XA,Rj,Qi,Fx1,Nf,UF],[2,1,1,1,1,1,1,1]⟩,⟨[(_l (_k 0) Aqg),AWM,BT2,Wy,BZI,Qi,GkC,Me],[2,1,3,7,1,3,1,1]⟩,⟨[Yy,AX4,_rR,KS,Nw,ME,Rj,Qi,PG,Nf],[1,10,_wo,_wn,5,X8,2059,Qx,PV,4994]⟩,⟨[Yy,KS,yX,tS,ME,XV,Qi,PG,Nf,TJ],[1,_wG,_wo,_wo,X8,_wm,Qx,PV,_wk,2064]⟩,⟨[Yy,_r3,_rU,ME,Rj,Qi,PG,TJ,Me],[7,34993,9123,_wJ,_wU,18225,_wu,9158,_wn]⟩,⟨[Yy,_rH,_rR,KS,Nw,ME,Rj,Qi,PG,Nf],[1,10,_wo,_wn,5,X8,2059,Qx,PV,4994]⟩,⟨[Cd3,Wy,yX,lE,XA,Ol,Rj,NH,UF],[2,1,1,1,1,1,1,1,1]⟩,⟨[Yy,AX4,yX,Nw,XA,ZL,ME,Ol,Rj,NH,Me],[7,18316,8377,9158,8377,_wu,_wJ,18225,_wU,25835,_wn]⟩,⟨[Yy,RY,yX,AtS,ME,Ol,Rj,NH,UF,Me],[5,_wr,25075,12525,12495,18251,18256,24995,9158,7936]⟩,⟨[Yy,AX4,_rS,Nw,ME,Rj,WE,NH,PG,UF],[1,10,2058,5,X8,2059,Qx,4994,PV,_wo]⟩,⟨[Yy,AX4,Amu,vJ,Bvg,Nw,_rK,WE,NH,XK,UF],[1,jH,441,442,ZX,ZD,1,Qx,jZ,PV,VN]⟩,⟨[D5B,DHF,Wy,lE,ME,Ol,Rj,NH,PG,_rT,UF],[2,16,1,1,1,1,1,1,1,1,1]⟩,⟨[Yy,BLP,CHy,Amu,vJ,Nw,_rK,WE,NH,XK,UF],[1,jH,ZX,441,442,ZD,1,Qx,jZ,PV,VN]⟩,⟨[(_l (_k 3) Xw),(_t UC (_k 24)),Wy,lE,ME,Ol,Rj,NH,PG,_rT,UF],[16,2,1,1,1,1,1,1,1,1,1]⟩,⟨[Yy,BZH,CkW,Amu,vJ,Nw,_rK,WE,NH,XK,UF],[1,jH,ZX,441,442,ZD,1,Qx,jZ,PV,VN]⟩,⟨[(_l (_k 4) Xw),EcX,Wy,lE,ME,Ol,Rj,NH,PG,_rT,UF],[16,2,1,1,1,1,1,1,1,1,1]⟩,⟨[Yy,BPX,BSZ,Amu,vJ,Nw,_rK,WE,NH,XK,UF],[1,jH,ZX,441,442,ZD,1,Qx,jZ,PV,VN]⟩,⟨[(_l (_k 5) Xw),(_t UC (_k 40)),Wy,lE,ME,Ol,Rj,NH,PG,_rT,UF],[16,2,1,1,1,1,1,1,1,1,1]⟩,⟨[Yy,DdL,Czk,Amu,vJ,Nw,_rK,WE,NH,XK,UF],[1,jH,ZX,441,442,ZD,1,Qx,jZ,PV,VN]⟩,⟨[(_l (_k 6) Xw),(_t UC (_k 48)),Wy,lE,ME,Ol,Rj,NH,PG,_rT,UF],[16,2,1,1,1,1,1,1,1,1,1]⟩,⟨[Yy,O0,Czl,Amu,vJ,Nw,_rK,WE,NH,XK,UF],[1,jH,ZX,441,442,ZD,1,Qx,jZ,PV,VN]⟩,⟨[(_l (_k 7) Xw),(_t UC (_k 56)),Wy,lE,ME,Ol,Rj,NH,PG,_rT,UF],[16,2,1,1,1,1,1,1,1,1,1]⟩,⟨[Yy,O2,Cd4,Amu,vJ,Nw,_rK,WE,NH,XK,UF],[1,jH,ZX,441,442,ZD,1,Qx,jZ,PV,VN]⟩,⟨[(_l (_k 8) Xw),(_t UC (_k 64)),Wy,lE,ME,Ol,Rj,NH,PG,_rT,UF],[16,2,1,1,1,1,1,1,1,1,1]⟩,⟨[Yy,On,DqR,Amu,vJ,Nw,_rK,WE,NH,XK,UF],[1,jH,ZX,441,442,ZD,1,Qx,jZ,PV,VN]⟩,⟨[(_l (_k 9) Xw),(_t UC (_k 72)),Wy,lE,ME,Ol,Rj,NH,PG,_rT,UF],[16,2,1,1,1,1,1,1,1,1,1]⟩,⟨[Yy,P5,CkX,Amu,vJ,Nw,_rK,WE,NH,XK,UF],[1,jH,ZX,441,442,ZD,1,Qx,jZ,PV,VN]⟩,⟨[(_l (_k 10) Xw),(_t UC (_k 80)),Wy,lE,ME,Ol,Rj,NH,PG,_rT,UF],[16,2,1,1,1,1,1,1,1,1,1]⟩,⟨[Yy,P6,D5F,Amu,vJ,Nw,_rK,WE,NH,XK,UF],[1,jH,ZX,441,442,ZD,1,Qx,jZ,PV,VN]⟩,⟨[(_l (_k 11) Xw),(_t UC (_k 88)),Wy,lE,ME,Ol,Rj,NH,PG,_rT,UF],[16,2,1,1,1,1,1,1,1,1,1]⟩]
private theorem _H8:FQ.AXm 0 _L8=true:=by decide+kernel
private theorem _c8 (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx _L8 i).rs:=FQ.AYZ e 0 _L8 _H8 i
private abbrev _L9:List FQ.C:=[⟨[Yy,P7,DqS,Amu,vJ,Nw,_rK,WE,NH,XK,UF],[1,jH,ZX,441,442,ZD,1,Qx,jZ,PV,VN]⟩,⟨[(_l (_k 12) Xw),(_t UC (_k 96)),Wy,lE,ME,Ol,Rj,NH,PG,_rT,UF],[16,2,1,1,1,1,1,1,1,1,1]⟩,⟨[Yy,P8,C8b,Amu,vJ,Nw,_rK,WE,NH,XK,UF],[1,jH,ZX,441,442,ZD,1,Qx,jZ,PV,VN]⟩,⟨[(_l (_k 13) Xw),(_t UC (_k 104)),Wy,lE,ME,Ol,Rj,NH,PG,_rT,UF],[16,2,1,1,1,1,1,1,1,1,1]⟩,⟨[Yy,P9,CkY,Amu,vJ,Nw,_rK,WE,NH,XK,UF],[1,jH,ZX,441,442,ZD,1,Qx,jZ,PV,VN]⟩,⟨[(_l (_k 14) Xw),(_t UC (_k 112)),Wy,lE,ME,Ol,Rj,NH,PG,_rT,UF],[16,2,1,1,1,1,1,1,1,1,1]⟩,⟨[Yy,PL,DHG,Amu,vJ,Nw,_rK,WE,NH,XK,UF],[1,jH,ZX,441,442,ZD,1,Qx,jZ,PV,VN]⟩,⟨[(_l (_k 15) Xw),(_t UC (_k 120)),Wy,lE,ME,Ol,Rj,NH,PG,_rT,UF],[16,2,1,1,1,1,1,1,1,1,1]⟩,⟨[Yy,PR,DHH,Amu,vJ,Nw,_rK,WE,NH,XK,UF],[1,jH,ZX,441,442,ZD,1,Qx,jZ,PV,VN]⟩,⟨[(_l (_k 16) Xw),(_t UC (_k 128)),Wy,lE,ME,Ol,Rj,NH,PG,_rT,UF],[16,2,1,1,1,1,1,1,1,1,1]⟩,⟨[Yy,Cd5,DRt,Amu,vJ,Nw,_rK,WE,NH,XK,UF],[1,jH,ZX,441,442,ZD,1,Qx,jZ,PV,VN]⟩,⟨[(_l (_k 17) Xw),(_t UC (_k 136)),Wy,lE,ME,Ol,Rj,NH,PG,_rT,UF],[16,2,1,1,1,1,1,1,1,1,1]⟩,⟨[Yy,ELQ,D5G,Amu,vJ,Nw,_rK,WE,NH,XK,UF],[1,jH,ZX,441,442,ZD,1,Qx,jZ,PV,VN]⟩,⟨[(_l (_k 18) Xw),(_t UC (_k 144)),Wy,lE,ME,Ol,Rj,NH,PG,_rT,UF],[16,2,1,1,1,1,1,1,1,1,1]⟩,⟨[Yy,DqT,DdM,Amu,vJ,Nw,_rK,WE,NH,XK,UF],[1,jH,ZX,441,442,ZD,1,Qx,jZ,PV,VN]⟩,⟨[(_l (_k 19) Xw),(_t UC (_k 152)),Wy,lE,ME,Ol,Rj,NH,PG,_rT,UF],[16,2,1,1,1,1,1,1,1,1,1]⟩,⟨[Yy,DqU,BsM,Amu,vJ,Nw,_rK,WE,NH,XK,UF],[1,jH,ZX,441,442,ZD,1,Qx,jZ,PV,VN]⟩,⟨[(_l (_k 20) Xw),(_t UC (_k 160)),Wy,lE,ME,Ol,Rj,NH,PG,_rT,UF],[16,2,1,1,1,1,1,1,1,1,1]⟩,⟨[Yy,ExS,DdN,Amu,vJ,Nw,_rK,WE,NH,XK,UF],[1,jH,ZX,441,442,ZD,1,Qx,jZ,PV,VN]⟩,⟨[(_l (_k 21) Xw),(_t UC (_k 168)),Wy,lE,ME,Ol,Rj,NH,PG,_rT,UF],[16,2,1,1,1,1,1,1,1,1,1]⟩,⟨[Yy,Byu,D49,Amu,vJ,Nw,_rK,WE,NH,XK,UF],[1,jH,ZX,441,442,ZD,1,Qx,jZ,PV,VN]⟩,⟨[(_l (_k 22) Xw),(_t UC (_k 176)),Wy,lE,ME,Ol,Rj,NH,PG,_rT,UF],[16,2,1,1,1,1,1,1,1,1,1]⟩,⟨[Yy,ExT,ELL,Amu,vJ,Nw,_rK,WE,NH,XK,UF],[1,jH,ZX,441,442,ZD,1,Qx,jZ,PV,VN]⟩,⟨[(_l (_k 23) Xw),(_t UC (_k 184)),Wy,lE,ME,Ol,Rj,NH,PG,_rT,UF],[16,2,1,1,1,1,1,1,1,1,1]⟩,⟨[Yy,ELR,DdI,Amu,vJ,Nw,_rK,WE,NH,XK,UF],[1,jH,ZX,441,442,ZD,1,Qx,jZ,PV,VN]⟩,⟨[(_l (_k 24) Xw),(_t UC (_k 192)),Wy,lE,ME,Ol,Rj,NH,PG,_rT,UF],[16,2,1,1,1,1,1,1,1,1,1]⟩,⟨[Yy,CHz,DHD,Amu,vJ,Nw,_rK,WE,NH,XK,UF],[1,jH,ZX,441,442,ZD,1,Qx,jZ,PV,VN]⟩,⟨[(_l (_k 25) Xw),(_t UC (_k 200)),Wy,lE,ME,Ol,Rj,NH,PG,_rT,UF],[16,2,1,1,1,1,1,1,1,1,1]⟩,⟨[Yy,ExU,DdJ,Amu,vJ,Nw,_rK,WE,NH,XK,UF],[1,jH,ZX,441,442,ZD,1,Qx,jZ,PV,VN]⟩,⟨[Yy,B99,ME,Ol,Rj,WE,NH,PG,_rT,UF],[1,80,2504,2063,2064,7936,_wk,ZD,5,_wx]⟩,⟨[Yy,AX4,B2G,Nw,ME,Ol,NH,PG,UF,Me],[5,50,18236,25,12495,18231,24970,_wr,9123,7941]⟩,⟨[Yy,AX4,_rS,Nw,ME,Rj,NH,PG,UF,Me],[4,40,18231,20,9996,18235,19976,_wG,6,Qx]⟩]
private theorem _H9:FQ.AXm 0 _L9=true:=by decide+kernel
private theorem _c9 (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx _L9 i).rs:=FQ.AYZ e 0 _L9 _H9 i
private abbrev DGq:List FQ.C:=[⟨[Yy,AX4,vJ,Bvg,Nw,_rK,Ol,_rE,NH,XK,UF],[1,jH,_wI,ZX,ZD,1,Qx,441,jZ,PV,VN]⟩,⟨[DHF,D5B,Wy,lE,ME,Ol,Rj,NH,PG,_rT,UF],[16,2,1,1,1,1,1,1,1,1,1]⟩,⟨[Yy,CHy,vJ,BLP,Nw,_rK,Ol,_rE,NH,XK,UF],[1,ZX,_wI,jH,ZD,1,Qx,441,jZ,PV,VN]⟩,⟨[Yy,BZH,CkW,vJ,Nw,_rK,Ol,_rE,NH,XK,UF],[1,jH,ZX,_wI,ZD,1,Qx,441,jZ,PV,VN]⟩,⟨[Yy,BPX,BSZ,vJ,Nw,_rK,Ol,_rE,NH,XK,UF],[1,jH,ZX,_wI,ZD,1,Qx,441,jZ,PV,VN]⟩,⟨[Yy,DdL,Czk,vJ,Nw,_rK,Ol,_rE,NH,XK,UF],[1,jH,ZX,_wI,ZD,1,Qx,441,jZ,PV,VN]⟩,⟨[Yy,O0,Czl,vJ,Nw,_rK,Ol,_rE,NH,XK,UF],[1,jH,ZX,_wI,ZD,1,Qx,441,jZ,PV,VN]⟩,⟨[Yy,O2,Cd4,vJ,Nw,_rK,Ol,_rE,NH,XK,UF],[1,jH,ZX,_wI,ZD,1,Qx,441,jZ,PV,VN]⟩,⟨[Yy,On,DqR,vJ,Nw,_rK,Ol,_rE,NH,XK,UF],[1,jH,ZX,_wI,ZD,1,Qx,441,jZ,PV,VN]⟩,⟨[Yy,P5,CkX,vJ,Nw,_rK,Ol,_rE,NH,XK,UF],[1,jH,ZX,_wI,ZD,1,Qx,441,jZ,PV,VN]⟩,⟨[Yy,P6,D5F,vJ,Nw,_rK,Ol,_rE,NH,XK,UF],[1,jH,ZX,_wI,ZD,1,Qx,441,jZ,PV,VN]⟩,⟨[Yy,P7,DqS,vJ,Nw,_rK,Ol,_rE,NH,XK,UF],[1,jH,ZX,_wI,ZD,1,Qx,441,jZ,PV,VN]⟩,⟨[Yy,P8,C8b,vJ,Nw,_rK,Ol,_rE,NH,XK,UF],[1,jH,ZX,_wI,ZD,1,Qx,441,jZ,PV,VN]⟩,⟨[Yy,P9,CkY,vJ,Nw,_rK,Ol,_rE,NH,XK,UF],[1,jH,ZX,_wI,ZD,1,Qx,441,jZ,PV,VN]⟩,⟨[Yy,PL,DHG,vJ,Nw,_rK,Ol,_rE,NH,XK,UF],[1,jH,ZX,_wI,ZD,1,Qx,441,jZ,PV,VN]⟩,⟨[Yy,PR,DHH,vJ,Nw,_rK,Ol,_rE,NH,XK,UF],[1,jH,ZX,_wI,ZD,1,Qx,441,jZ,PV,VN]⟩,⟨[Yy,Cd5,DRt,vJ,Nw,_rK,Ol,_rE,NH,XK,UF],[1,jH,ZX,_wI,ZD,1,Qx,441,jZ,PV,VN]⟩,⟨[Yy,ELQ,D5G,vJ,Nw,_rK,Ol,_rE,NH,XK,UF],[1,jH,ZX,_wI,ZD,1,Qx,441,jZ,PV,VN]⟩,⟨[Yy,DqT,DdM,vJ,Nw,_rK,Ol,_rE,NH,XK,UF],[1,jH,ZX,_wI,ZD,1,Qx,441,jZ,PV,VN]⟩,⟨[Yy,DqU,BsM,vJ,Nw,_rK,Ol,_rE,NH,XK,UF],[1,jH,ZX,_wI,ZD,1,Qx,441,jZ,PV,VN]⟩,⟨[Yy,ExS,DdN,vJ,Nw,_rK,Ol,_rE,NH,XK,UF],[1,jH,ZX,_wI,ZD,1,Qx,441,jZ,PV,VN]⟩,⟨[Yy,Byu,D49,vJ,Nw,_rK,Ol,_rE,NH,XK,UF],[1,jH,ZX,_wI,ZD,1,Qx,441,jZ,PV,VN]⟩,⟨[Yy,ExT,ELL,vJ,Nw,_rK,Ol,_rE,NH,XK,UF],[1,jH,ZX,_wI,ZD,1,Qx,441,jZ,PV,VN]⟩,⟨[Yy,ELR,DdI,vJ,Nw,_rK,Ol,_rE,NH,XK,UF],[1,jH,ZX,_wI,ZD,1,Qx,441,jZ,PV,VN]⟩,⟨[Yy,CHz,DHD,vJ,Nw,_rK,Ol,_rE,NH,XK,UF],[1,jH,ZX,_wI,ZD,1,Qx,441,jZ,PV,VN]⟩,⟨[Yy,ExU,DdJ,vJ,Nw,_rK,Ol,_rE,NH,XK,UF],[1,jH,ZX,_wI,ZD,1,Qx,441,jZ,PV,VN]⟩,⟨[Yy,B99,vJ,ME,Ol,Rj,NH,PG,_rT,UF],[1,80,7936,2504,Qx,2064,_wk,ZD,5,_wx]⟩,⟨[Yy,KS,yX,tS,ME,Ol,XV,Rj,NH,PG],[1,7936,_wo,_wo,X8,Qx,_wx,2064,_wk,PV]⟩,⟨[Yy,_rU,ME,Rj,WE,NH,PG,TJ,Me],[1,3039,X8,1,6075,_wk,PV,3044,981]⟩,⟨[Yy,_rU,ME,Ol,Rj,lM,NH,PG,Me],[7,9123,_wJ,18225,_wU,9158,34993,_wu,_wn]⟩,⟨[Yy,KS,yX,XA,ME,WM,Qi,Ss,Nf,Me],[3,_wU,15015,15015,_wp,_wD,_wt,_wj,_wq,_wm]⟩,⟨[Yy,_r3,KS,QH,ME,Qi,Ss,TJ,Me],[3,_wq,_wU,5881,_wp,_wt,_wj,_wD,_wm]⟩]
private theorem FNU:FQ.AXm 0 DGq=true:=by decide+kernel
private theorem AUM (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx DGq i).rs:=FQ.AYZ e 0 DGq FNU i
private abbrev DGr:List FQ.C:=[⟨[Yy,KS,yX,XA,ME,Ol,WM,NH,Ss,Me],[3,_wU,15015,15015,_wp,_wt,_wD,_wq,_wj,_wm]⟩,⟨[Yy,KS,QH,ME,WE,NH,Ss,TJ,Me],[3,3,5881,_wp,_wt,_wq,_wj,_wD,_wm]⟩,⟨[Yy,KS,_rU,ME,Ol,lM,_rE,NH,Ss],[1,_wn,1,X8,Qx,_wx,_wm,_wk,PV]⟩,⟨[Yy,_r3,KS,yX,XA,ME,WM,Qi,PG,Me],[3,_wq,_wU,15,15,_wp,_wD,_wt,_wj,_wm]⟩,⟨[Cd3,yX,lE,XA,WM,Nf],[2,1,1,1,1,1]⟩,⟨[Yy,AX4,KS,Nw,ZL,ME,WM,Qi,Nf,Me],[3,15030,_wU,7515,_wj,_wp,1619,_wt,7482,_wm]⟩,⟨[Yy,KS,RY,yX,AtS,ME,WM,Qi,Nf,Me],[3,_wU,_wj,15045,7515,_wp,_wD,_wt,_wq,_wm]⟩,⟨[Yy,AX4,BT2,Aqx,Nw,_rK,WM,Qi,XK,Nf,Me],[7,35070,_wU,280000,17535,7,9855,18225,_wu,17458,_wn]⟩,⟨[(_t Aqg (_k 0)),XA,WM,Fx1,Nf],[2,1,1,1,1]⟩,⟨[Yy,Bvg,AX4,_rR,_rN,KS,Nw,_rK,Qi,XK,Nf],[1,ZX,jH,VN,441,_wn,ZD,1,Qx,PV,jZ]⟩,⟨[DHF,D5B,lE,ME,WM,PG,_rT,Nf],[16,2,1,1,1,1,1,1]⟩,⟨[Yy,BLP,CHy,_rR,_rN,KS,Nw,_rK,Qi,XK,Nf],[1,jH,ZX,VN,441,_wn,ZD,1,Qx,PV,jZ]⟩,⟨[(_l (_k 3) Xw),(_t UC (_k 24)),lE,ME,WM,PG,_rT,Nf],[16,2,1,1,1,1,1,1]⟩,⟨[Yy,BZH,CkW,_rR,_rN,KS,Nw,_rK,Qi,XK,Nf],[1,jH,ZX,VN,441,_wn,ZD,1,Qx,PV,jZ]⟩,⟨[(_l (_k 4) Xw),EcX,lE,ME,WM,PG,_rT,Nf],[16,2,1,1,1,1,1,1]⟩,⟨[Yy,BPX,BSZ,_rR,_rN,KS,Nw,_rK,Qi,XK,Nf],[1,jH,ZX,VN,441,_wn,ZD,1,Qx,PV,jZ]⟩,⟨[(_l (_k 5) Xw),(_t UC (_k 40)),lE,ME,WM,PG,_rT,Nf],[16,2,1,1,1,1,1,1]⟩,⟨[Yy,DdL,Czk,_rR,_rN,KS,Nw,_rK,Qi,XK,Nf],[1,jH,ZX,VN,441,_wn,ZD,1,Qx,PV,jZ]⟩,⟨[(_l (_k 6) Xw),(_t UC (_k 48)),lE,ME,WM,PG,_rT,Nf],[16,2,1,1,1,1,1,1]⟩,⟨[Yy,O0,Czl,_rR,_rN,KS,Nw,_rK,Qi,XK,Nf],[1,jH,ZX,VN,441,_wn,ZD,1,Qx,PV,jZ]⟩,⟨[(_l (_k 7) Xw),(_t UC (_k 56)),lE,ME,WM,PG,_rT,Nf],[16,2,1,1,1,1,1,1]⟩,⟨[Yy,O2,Cd4,_rR,_rN,KS,Nw,_rK,Qi,XK,Nf],[1,jH,ZX,VN,441,_wn,ZD,1,Qx,PV,jZ]⟩,⟨[(_l (_k 8) Xw),(_t UC (_k 64)),lE,ME,WM,PG,_rT,Nf],[16,2,1,1,1,1,1,1]⟩,⟨[Yy,On,DqR,_rR,_rN,KS,Nw,_rK,Qi,XK,Nf],[1,jH,ZX,VN,441,_wn,ZD,1,Qx,PV,jZ]⟩,⟨[(_l (_k 9) Xw),(_t UC (_k 72)),lE,ME,WM,PG,_rT,Nf],[16,2,1,1,1,1,1,1]⟩,⟨[Yy,P5,CkX,_rR,_rN,KS,Nw,_rK,Qi,XK,Nf],[1,jH,ZX,VN,441,_wn,ZD,1,Qx,PV,jZ]⟩,⟨[(_l (_k 10) Xw),(_t UC (_k 80)),lE,ME,WM,PG,_rT,Nf],[16,2,1,1,1,1,1,1]⟩,⟨[Yy,P6,D5F,_rR,_rN,KS,Nw,_rK,Qi,XK,Nf],[1,jH,ZX,VN,441,_wn,ZD,1,Qx,PV,jZ]⟩,⟨[(_l (_k 11) Xw),(_t UC (_k 88)),lE,ME,WM,PG,_rT,Nf],[16,2,1,1,1,1,1,1]⟩,⟨[Yy,P7,DqS,_rR,_rN,KS,Nw,_rK,Qi,XK,Nf],[1,jH,ZX,VN,441,_wn,ZD,1,Qx,PV,jZ]⟩,⟨[(_l (_k 12) Xw),(_t UC (_k 96)),lE,ME,WM,PG,_rT,Nf],[16,2,1,1,1,1,1,1]⟩,⟨[Yy,P8,C8b,_rR,_rN,KS,Nw,_rK,Qi,XK,Nf],[1,jH,ZX,VN,441,_wn,ZD,1,Qx,PV,jZ]⟩]
private theorem FNV:FQ.AXm 0 DGr=true:=by decide+kernel
private theorem AOc (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx DGr i).rs:=FQ.AYZ e 0 DGr FNV i
private abbrev DGs:List FQ.C:=[⟨[(_l (_k 13) Xw),(_t UC (_k 104)),lE,ME,WM,PG,_rT,Nf],[16,2,1,1,1,1,1,1]⟩,⟨[Yy,P9,CkY,_rR,_rN,KS,Nw,_rK,Qi,XK,Nf],[1,jH,ZX,VN,441,_wn,ZD,1,Qx,PV,jZ]⟩,⟨[(_l (_k 14) Xw),(_t UC (_k 112)),lE,ME,WM,PG,_rT,Nf],[16,2,1,1,1,1,1,1]⟩,⟨[Yy,PL,DHG,_rR,_rN,KS,Nw,_rK,Qi,XK,Nf],[1,jH,ZX,VN,441,_wn,ZD,1,Qx,PV,jZ]⟩,⟨[(_l (_k 15) Xw),(_t UC (_k 120)),lE,ME,WM,PG,_rT,Nf],[16,2,1,1,1,1,1,1]⟩,⟨[Yy,PR,DHH,_rR,_rN,KS,Nw,_rK,Qi,XK,Nf],[1,jH,ZX,VN,441,_wn,ZD,1,Qx,PV,jZ]⟩,⟨[(_l (_k 16) Xw),(_t UC (_k 128)),lE,ME,WM,PG,_rT,Nf],[16,2,1,1,1,1,1,1]⟩,⟨[Yy,Cd5,DRt,_rR,_rN,KS,Nw,_rK,Qi,XK,Nf],[1,jH,ZX,VN,441,_wn,ZD,1,Qx,PV,jZ]⟩,⟨[(_l (_k 17) Xw),(_t UC (_k 136)),lE,ME,WM,PG,_rT,Nf],[16,2,1,1,1,1,1,1]⟩,⟨[Yy,ELQ,D5G,_rR,_rN,KS,Nw,_rK,Qi,XK,Nf],[1,jH,ZX,VN,441,_wn,ZD,1,Qx,PV,jZ]⟩,⟨[(_l (_k 18) Xw),(_t UC (_k 144)),lE,ME,WM,PG,_rT,Nf],[16,2,1,1,1,1,1,1]⟩,⟨[Yy,DqT,DdM,_rR,_rN,KS,Nw,_rK,Qi,XK,Nf],[1,jH,ZX,VN,441,_wn,ZD,1,Qx,PV,jZ]⟩,⟨[(_l (_k 19) Xw),(_t UC (_k 152)),lE,ME,WM,PG,_rT,Nf],[16,2,1,1,1,1,1,1]⟩,⟨[Yy,DqU,BsM,_rR,_rN,KS,Nw,_rK,Qi,XK,Nf],[1,jH,ZX,VN,441,_wn,ZD,1,Qx,PV,jZ]⟩,⟨[(_l (_k 20) Xw),(_t UC (_k 160)),lE,ME,WM,PG,_rT,Nf],[16,2,1,1,1,1,1,1]⟩,⟨[Yy,ExS,DdN,_rR,_rN,KS,Nw,_rK,Qi,XK,Nf],[1,jH,ZX,VN,441,_wn,ZD,1,Qx,PV,jZ]⟩,⟨[(_l (_k 21) Xw),(_t UC (_k 168)),lE,ME,WM,PG,_rT,Nf],[16,2,1,1,1,1,1,1]⟩,⟨[Yy,Byu,D49,_rR,_rN,KS,Nw,_rK,Qi,XK,Nf],[1,jH,ZX,VN,441,_wn,ZD,1,Qx,PV,jZ]⟩,⟨[(_l (_k 22) Xw),(_t UC (_k 176)),lE,ME,WM,PG,_rT,Nf],[16,2,1,1,1,1,1,1]⟩,⟨[Yy,ExT,ELL,_rR,_rN,KS,Nw,_rK,Qi,XK,Nf],[1,jH,ZX,VN,441,_wn,ZD,1,Qx,PV,jZ]⟩,⟨[(_l (_k 23) Xw),(_t UC (_k 184)),lE,ME,WM,PG,_rT,Nf],[16,2,1,1,1,1,1,1]⟩,⟨[Yy,ELR,DdI,_rR,_rN,KS,Nw,_rK,Qi,XK,Nf],[1,jH,ZX,VN,441,_wn,ZD,1,Qx,PV,jZ]⟩,⟨[(_l (_k 24) Xw),(_t UC (_k 192)),lE,ME,WM,PG,_rT,Nf],[16,2,1,1,1,1,1,1]⟩,⟨[Yy,CHz,DHD,_rR,_rN,KS,Nw,_rK,Qi,XK,Nf],[1,jH,ZX,VN,441,_wn,ZD,1,Qx,PV,jZ]⟩,⟨[(_l (_k 25) Xw),(_t UC (_k 200)),lE,ME,WM,PG,_rT,Nf],[16,2,1,1,1,1,1,1]⟩,⟨[Yy,ExU,DdJ,_rR,_rN,KS,Nw,_rK,Qi,XK,Nf],[1,jH,ZX,VN,441,_wn,ZD,1,Qx,PV,jZ]⟩,⟨[Yy,B99,_rR,KS,ME,WM,Qi,PG,_rT,Nf],[1,80,_wm,_wn,2504,2064,Qx,ZD,5,_wk]⟩,⟨[Yy,AX4,_rR,Rj,KS,Nw,ME,Qi,PG,Nf],[1,10,_wo,2059,_wn,5,X8,Qx,PV,4994]⟩,⟨[Yy,_r3,KS,ME,WM,Qi,PG,TJ,Me],[3,_wq,_wU,_wp,9119,_wt,_wj,15,_wm]⟩,⟨[Yy,_rH,_rR,KS,Nw,_rU,ME,Qi,PG,Nf],[1,4128,_wm,_wn,2064,2059,X8,Qx,PV,2935]⟩,⟨[Yy,KS,ME,WM,WE,NH,PG,TJ,Me],[3,3,_wp,9119,_wt,_wq,_wj,15,_wm]⟩,⟨[Yy,KS,yX,XA,ME,WM,WE,NH,PG,Me],[3,3,15,15,_wp,_wD,_wt,_wq,_wj,_wm]⟩]
private theorem FNW:FQ.AXm 0 DGs=true:=by decide+kernel
private theorem ASA (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx DGs i).rs:=FQ.AYZ e 0 DGs FNW i
private abbrev DGt:List FQ.C:=[⟨[Yy,_rS,yX,XA,ME,WM,Rj,NH,PG,Me],[4,18225,20,20,9996,26,_wt,19996,_wG,Qx]⟩,⟨[Yy,AVN,KS,yX,XA,ME,_rE,_r6,NH,PG],[1,Qx,2943,5,5,X8,_wm,_wx,_wk,PV]⟩,⟨[(_t UC (_k 9)),yX,lE,XA,_r6,NH],[2,1,1,1,1,1]⟩,⟨[Yy,B98,KS,Nw,ZL,ME,Ol,_r6,NH,Me],[3,15030,_wU,7515,_wj,_wp,_wt,1619,7482,_wm]⟩,⟨[Yy,KS,RY,yX,AtS,ME,Ol,_r6,NH,Me],[3,_wU,_wj,15045,7515,_wp,_wt,_wD,_wq,_wm]⟩,⟨[(_t OK (_k 2)),_rS,Ap0,_r6,Me],[3,3,4,1,1]⟩,⟨[Yy,AT6,_rN,Bvg,B98,KS,Nw,_rK,Ol,NH,XK],[1,VN,441,ZX,jH,_wn,ZD,1,Qx,jZ,PV]⟩,⟨[DHF,(_t UC (_k 17)),lE,ME,_r6,NH,PG,_rT],[16,2,1,1,1,1,1,1]⟩,⟨[Yy,AT6,_rN,CX9,CHy,KS,Nw,_rK,Ol,NH,XK],[1,VN,441,jH,ZX,_wn,ZD,1,Qx,jZ,PV]⟩,⟨[(_l (_k 3) Xw),(_t UC (_k 25)),lE,ME,_r6,NH,PG,_rT],[16,2,1,1,1,1,1,1]⟩,⟨[Yy,AT6,_rN,ExV,CkW,KS,Nw,_rK,Ol,NH,XK],[1,VN,441,jH,ZX,_wn,ZD,1,Qx,jZ,PV]⟩,⟨[(_l (_k 4) Xw),(_t UC (_k 33)),lE,ME,_r6,NH,PG,_rT],[16,2,1,1,1,1,1,1]⟩,⟨[Yy,AT6,_rN,Cd6,BSZ,KS,Nw,_rK,Ol,NH,XK],[1,VN,441,jH,ZX,_wn,ZD,1,Qx,jZ,PV]⟩,⟨[(_l (_k 5) Xw),(_t UC (_k 41)),lE,ME,_r6,NH,PG,_rT],[16,2,1,1,1,1,1,1]⟩,⟨[Yy,AT6,_rN,(_l (_k 41) UC),Czk,KS,Nw,_rK,Ol,NH,XK],[1,VN,441,jH,ZX,_wn,ZD,1,Qx,jZ,PV]⟩,⟨[(_l (_k 6) Xw),(_t UC (_k 49)),lE,ME,_r6,NH,PG,_rT],[16,2,1,1,1,1,1,1]⟩,⟨[Yy,AT6,_rN,(_l (_k 49) UC),Czl,KS,Nw,_rK,Ol,NH,XK],[1,VN,441,jH,ZX,_wn,ZD,1,Qx,jZ,PV]⟩,⟨[(_l (_k 7) Xw),(_t UC (_k 57)),lE,ME,_r6,NH,PG,_rT],[16,2,1,1,1,1,1,1]⟩,⟨[Yy,AT6,_rN,(_l (_k 57) UC),Cd4,KS,Nw,_rK,Ol,NH,XK],[1,VN,441,jH,ZX,_wn,ZD,1,Qx,jZ,PV]⟩,⟨[(_l (_k 8) Xw),(_t UC (_k 65)),lE,ME,_r6,NH,PG,_rT],[16,2,1,1,1,1,1,1]⟩,⟨[Yy,AT6,_rN,(_l (_k 65) UC),DqR,KS,Nw,_rK,Ol,NH,XK],[1,VN,441,jH,ZX,_wn,ZD,1,Qx,jZ,PV]⟩,⟨[(_l (_k 9) Xw),(_t UC (_k 73)),lE,ME,_r6,NH,PG,_rT],[16,2,1,1,1,1,1,1]⟩,⟨[Yy,AT6,_rN,(_l (_k 73) UC),CkX,KS,Nw,_rK,Ol,NH,XK],[1,VN,441,jH,ZX,_wn,ZD,1,Qx,jZ,PV]⟩,⟨[(_l (_k 10) Xw),(_t UC (_k 81)),lE,ME,_r6,NH,PG,_rT],[16,2,1,1,1,1,1,1]⟩,⟨[Yy,AT6,_rN,(_l (_k 81) UC),D5F,KS,Nw,_rK,Ol,NH,XK],[1,VN,441,jH,ZX,_wn,ZD,1,Qx,jZ,PV]⟩,⟨[(_l (_k 11) Xw),(_t UC (_k 89)),lE,ME,_r6,NH,PG,_rT],[16,2,1,1,1,1,1,1]⟩,⟨[Yy,AT6,_rN,(_l (_k 89) UC),DqS,KS,Nw,_rK,Ol,NH,XK],[1,VN,441,jH,ZX,_wn,ZD,1,Qx,jZ,PV]⟩,⟨[(_l (_k 12) Xw),(_t UC (_k 97)),lE,ME,_r6,NH,PG,_rT],[16,2,1,1,1,1,1,1]⟩,⟨[Yy,AT6,_rN,(_l (_k 97) UC),C8b,KS,Nw,_rK,Ol,NH,XK],[1,VN,441,jH,ZX,_wn,ZD,1,Qx,jZ,PV]⟩,⟨[(_l (_k 13) Xw),(_t UC (_k 105)),lE,ME,_r6,NH,PG,_rT],[16,2,1,1,1,1,1,1]⟩,⟨[Yy,AT6,_rN,(_l (_k 105) UC),CkY,KS,Nw,_rK,Ol,NH,XK],[1,VN,441,jH,ZX,_wn,ZD,1,Qx,jZ,PV]⟩,⟨[(_l (_k 14) Xw),(_t UC (_k 113)),lE,ME,_r6,NH,PG,_rT],[16,2,1,1,1,1,1,1]⟩]
private theorem FNX:FQ.AXm 0 DGt=true:=by decide+kernel
private theorem AQJ (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx DGt i).rs:=FQ.AYZ e 0 DGt FNX i
private abbrev DGu:List FQ.C:=[⟨[Yy,AT6,_rN,(_l (_k 113) UC),DHG,KS,Nw,_rK,Ol,NH,XK],[1,VN,441,jH,ZX,_wn,ZD,1,Qx,jZ,PV]⟩,⟨[(_l (_k 15) Xw),(_t UC (_k 121)),lE,ME,_r6,NH,PG,_rT],[16,2,1,1,1,1,1,1]⟩,⟨[Yy,AT6,_rN,(_l (_k 121) UC),DHH,KS,Nw,_rK,Ol,NH,XK],[1,VN,441,jH,ZX,_wn,ZD,1,Qx,jZ,PV]⟩,⟨[(_l (_k 16) Xw),(_t UC (_k 129)),lE,ME,_r6,NH,PG,_rT],[16,2,1,1,1,1,1,1]⟩,⟨[Yy,AT6,_rN,(_l (_k 129) UC),DRt,KS,Nw,_rK,Ol,NH,XK],[1,VN,441,jH,ZX,_wn,ZD,1,Qx,jZ,PV]⟩,⟨[(_l (_k 17) Xw),(_t UC (_k 137)),lE,ME,_r6,NH,PG,_rT],[16,2,1,1,1,1,1,1]⟩,⟨[Yy,AT6,_rN,(_l (_k 137) UC),D5G,KS,Nw,_rK,Ol,NH,XK],[1,VN,441,jH,ZX,_wn,ZD,1,Qx,jZ,PV]⟩,⟨[(_l (_k 18) Xw),(_t UC (_k 145)),lE,ME,_r6,NH,PG,_rT],[16,2,1,1,1,1,1,1]⟩,⟨[Yy,AT6,_rN,(_l (_k 145) UC),DdM,KS,Nw,_rK,Ol,NH,XK],[1,VN,441,jH,ZX,_wn,ZD,1,Qx,jZ,PV]⟩,⟨[(_l (_k 19) Xw),(_t UC (_k 153)),lE,ME,_r6,NH,PG,_rT],[16,2,1,1,1,1,1,1]⟩,⟨[Yy,AT6,_rN,(_l (_k 153) UC),BsM,KS,Nw,_rK,Ol,NH,XK],[1,VN,441,jH,ZX,_wn,ZD,1,Qx,jZ,PV]⟩,⟨[(_l (_k 20) Xw),(_t UC (_k 161)),lE,ME,_r6,NH,PG,_rT],[16,2,1,1,1,1,1,1]⟩,⟨[Yy,AT6,_rN,(_l (_k 161) UC),DdN,KS,Nw,_rK,Ol,NH,XK],[1,VN,441,jH,ZX,_wn,ZD,1,Qx,jZ,PV]⟩,⟨[(_l (_k 21) Xw),(_t UC (_k 169)),lE,ME,_r6,NH,PG,_rT],[16,2,1,1,1,1,1,1]⟩,⟨[Yy,AT6,_rN,(_l (_k 169) UC),D49,KS,Nw,_rK,Ol,NH,XK],[1,VN,441,jH,ZX,_wn,ZD,1,Qx,jZ,PV]⟩,⟨[(_l (_k 22) Xw),(_t UC (_k 177)),lE,ME,_r6,NH,PG,_rT],[16,2,1,1,1,1,1,1]⟩,⟨[Yy,AT6,_rN,(_l (_k 177) UC),ELL,KS,Nw,_rK,Ol,NH,XK],[1,VN,441,jH,ZX,_wn,ZD,1,Qx,jZ,PV]⟩,⟨[(_l (_k 23) Xw),(_t UC (_k 185)),lE,ME,_r6,NH,PG,_rT],[16,2,1,1,1,1,1,1]⟩,⟨[Yy,AT6,_rN,(_l (_k 185) UC),DdI,KS,Nw,_rK,Ol,NH,XK],[1,VN,441,jH,ZX,_wn,ZD,1,Qx,jZ,PV]⟩,⟨[(_l (_k 24) Xw),(_t UC (_k 193)),lE,ME,_r6,NH,PG,_rT],[16,2,1,1,1,1,1,1]⟩,⟨[Yy,AT6,_rN,(_l (_k 193) UC),DHD,KS,Nw,_rK,Ol,NH,XK],[1,VN,441,jH,ZX,_wn,ZD,1,Qx,jZ,PV]⟩,⟨[(_l (_k 25) Xw),(_t UC (_k 201)),lE,ME,_r6,NH,PG,_rT],[16,2,1,1,1,1,1,1]⟩,⟨[Yy,AT6,_rN,(_l (_k 201) UC),DdJ,KS,Nw,_rK,Ol,NH,XK],[1,VN,441,jH,ZX,_wn,ZD,1,Qx,jZ,PV]⟩,⟨[Yy,AT6,B99,KS,ME,Ol,_r6,NH,PG,_rT],[1,_wm,80,_wn,2504,Qx,2064,_wk,ZD,5]⟩,⟨[Yy,AT6,Rj,B98,Nw,ME,Ol,NH,PG,Me],[7,9123,27355,70,35,_wJ,18225,34958,_wu,_wn]⟩,⟨[Yy,vJ,yX,XA,ME,Ol,WM,_rE,NH,PG],[1,_wn,5,5,X8,Qx,_wx,_wm,_wk,PV]⟩,⟨[Yy,KS,yX,tS,ME,Ol,lM,_rE,NH,PG],[1,_wn,_wo,_wo,X8,Qx,_wx,_wm,_wk,PV]⟩,⟨[Yy,KS,_rU,ME,Ol,lM,_rE,NH,PG],[1,_wn,_wo,X8,Qx,_wx,_wm,_wk,PV]⟩,⟨[Yy,RY,yX,Tt,Ol,Z8,AUj,AWL,Nf,Me],[2,_ws,8048,1631,1617,8377,3391,1619,18375,VN]⟩,⟨[Yy,RY,yX,Tt,Ol,Z8,DdH,Nf,UF,Me],[1,PV,17588,2511,2504,5731,ZD,10730,1619,441]⟩,⟨[Yy,Aqx,_r3,yX,Tt,_rO,_rV,WE,XK,TJ,Me],[3,119952,_wq,24,3,1619,3,_wt,_wp,9131,_wm]⟩,⟨[Yy,_rH,Aqx,_rR,KS,yX,Nw,Tt,Af2,WE,XK,Nf],[1,4128,ZX,_wm,2943,8,2064,1,441,Qx,PV,2935]⟩]
private theorem FNY:FQ.AXm 0 DGu=true:=by decide+kernel
private theorem APV (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx DGu i).rs:=FQ.AYZ e 0 DGu FNY i
private abbrev DGv:List FQ.C:=[⟨[Yy,_rH,Aqx,Bpd,vJ,yX,Nw,Tt,Af2,WE,XK,Nf],[1,4128,ZX,_wm,2943,8,2064,1,441,Qx,PV,2935]⟩,⟨[Yy,Aqx,AVN,KS,yX,Tt,_rO,lM,XK,Nf,Me],[3,120000,_wt,3,24,3,1619,_wD,_wj,_wq,_wm]⟩,⟨[Yy,Aqx,Adn,BCz,KS,yX,Nw,Tt,Z8,Af2,XK,Nf],[1,ZX,4128,_wm,2943,8,2064,1,Qx,441,PV,12934]⟩,⟨[Yy,Aqx,vJ,yX,Tt,Ol,_rO,lM,XK,Nf,Me],[3,120000,_wU,24,3,_wt,1619,_wD,_wj,_wq,_wm]⟩,⟨[Yy,BnE,_rS,AVN,yX,Tt,_rO,_rV,_rT,Nf,Me],[3,26144,9131,_wt,24,3,1619,_wD,1634,_wq,_wm]⟩,⟨[BnE,_rS,Cd3,lE,_rV,_rT,Nf],[16,1,2,1,1,1,1]⟩,⟨[Yy,AX4,Bvg,KS,yX,Nw,Tt,Ol,_rO,XK,Nf,Me],[3,18268,120000,_wU,24,_wD,3,_wt,1619,_wj,5863,_wm]⟩,⟨[Yy,DHF,KS,yX,Tt,Ol,_rO,_rV,_rT,Nf,Me],[3,26144,9098,24,3,_wt,1619,_wD,1634,_wq,_wm]⟩,⟨[Yy,BnE,vJ,yX,Tt,Ol,_rO,_rV,_rT,Nf,Me],[3,26144,9098,24,3,_wt,1619,_wD,1634,_wq,_wm]⟩,⟨[Yy,KS,_rG,yX,Tt,Ol,Yo,_rM,ZL,Nf,Me],[6,8176,8248,12016,1502,16418,8248,3391,_wK,29994,7503]⟩,⟨[Yy,KS,_rG,RY,yX,Tt,Ol,Yo,EcY,Nf,Me],[5,9074,_wD,_wr,3165,5773,18203,_wD,3391,24995,7948]⟩,⟨[Yy,KS,RY,yX,_rM,_rQ,WE,BGN,B2F,Nf],[3,3,_wj,1009,6631,439,3473,7503,9253,14119]⟩,⟨[Yy,KS,RY,yX,BPV,_rM,_rQ,BPW,BGN,B2F,Nf],[36,6982,90000,12108,6946,89991,1795,6946,90036,111036,176374]⟩,⟨[Yy,KS,_rG,RY,yX,Ol,Yo,_rM,DdO,Nf,Me],[6,8176,8248,_wK,9032,16418,8248,3391,1502,29994,7503]⟩,⟨[_rJ,yX,XA,ME,Rj,Qi,Ss,Nf,UF,Me],[5,25025,25025,_wr,21864,3819,_wr,24995,1942,11544]⟩,⟨[_rJ,_rH,KS,yX,Nw,tS,ME,XV,Qi,BAE,Ss],[1,9998,13608,1,_wk,1,PV,_wm,Qx,2935,PV]⟩,⟨[_rJ,Adn,KS,yX,Nw,tS,ME,XV,Qi,Ss,Nf],[1,4128,13608,1,2064,1,PV,_wm,Qx,PV,2935]⟩,⟨[_rJ,_rH,KS,yX,Nw,tS,ME,XV,Qi,_rE,Ss],[1,9998,16543,1,_wk,1,PV,7,Qx,2935,PV]⟩,⟨[_rJ,_r3,QH,ME,Rj,Qi,Ss,TJ,Me],[7,34993,33093,_wu,29056,3793,_wu,1942,vV]⟩,⟨[_rJ,_rH,_rR,KS,Nw,QH,ME,Qi,Ss,Nf],[1,4128,_wm,vV,2064,2941,PV,Qx,PV,2935]⟩,⟨[_rJ,yX,XA,ME,Ol,Rj,NH,Ss,UF,Me],[5,25025,25025,_wr,3819,21864,24995,_wr,1942,11544]⟩,⟨[_rJ,KS,yX,tS,ME,XV,WE,NH,Ss,TJ],[1,3609,1,1,PV,_wm,Qx,_wk,PV,2064]⟩,⟨[_rJ,KS,yX,tS,ME,Ol,lM,_rE,NH,Ss],[1,vV,1,1,PV,Qx,_wx,_wm,_wk,PV]⟩,⟨[_rJ,QH,ME,Rj,WE,NH,Ss,TJ,Me],[3,13099,_wj,10827,3793,_wq,_wj,1916,6551]⟩,⟨[_rJ,QH,ME,Ol,Rj,lM,NH,Ss,Me],[7,33093,_wu,3793,29056,1942,34993,_wu,vV]⟩,⟨[_rJ,AX4,_r3,Nw,ME,Rj,Qi,PG,UF,Me],[5,50,24970,25,_wr,21844,3799,_wr,1907,11549]⟩,⟨[_rJ,AX4,yX,Nw,XA,ZL,ME,Rj,Qi,Nf,Me],[7,3884,15593,1942,15593,_wu,_wu,29056,3793,33051,vV]⟩,⟨[_rJ,RY,yX,AtS,ME,Rj,Qi,Nf,UF,Me],[5,_wr,25075,12525,_wr,21864,3819,24995,1942,11544]⟩,⟨[_rJ,AX4,BT2,Aqx,Nw,Rj,Qi,XK,Nf,Me],[7,35070,15593,280000,17535,13463,3793,_wu,17458,vV]⟩,⟨[_rJ,AX4,_rR,KS,Nw,ME,Rj,Qi,PG,Nf],[1,10,_wo,vV,5,PV,2059,Qx,PV,4994]⟩,⟨[_rJ,KS,yX,tS,ME,XV,Qi,PG,Nf,TJ],[1,13608,_wo,_wo,PV,_wm,Qx,PV,_wk,2064]⟩,⟨[_rJ,_r3,_rU,ME,Rj,Qi,PG,TJ,Me],[7,34993,1907,_wu,29056,3793,_wu,1942,vV]⟩]
private theorem FNZ:FQ.AXm 0 DGv=true:=by decide+kernel
private theorem AQ6 (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx DGv i).rs:=FQ.AYZ e 0 DGv FNZ i
private abbrev DGw:List FQ.C:=[⟨[_rJ,_rH,_rR,KS,Nw,ME,Rj,Qi,PG,Nf],[1,10,_wo,vV,5,PV,2059,Qx,PV,4994]⟩,⟨[_rJ,_rS,yX,XA,ME,Rj,NH,PG,UF,Me],[4,3819,20,20,_wG,18255,19996,_wG,26,Qx]⟩,⟨[_rJ,vJ,yX,XA,ME,Ol,Rj,NH,PG,UF],[1,11544,5,5,PV,Qx,2064,_wk,PV,_wx]⟩,⟨[_rJ,KS,yX,tS,ME,Ol,XV,Rj,NH,PG],[1,11544,_wo,_wo,PV,Qx,_wx,2064,_wk,PV]⟩,⟨[_rJ,_rU,ME,Rj,WE,NH,PG,TJ,Me],[3,1901,_wj,10827,3793,_wq,_wj,1916,6551]⟩,⟨[_rJ,_rU,ME,Ol,Rj,lM,NH,PG,Me],[7,1907,_wu,3793,29056,1942,34993,_wu,vV]⟩,⟨[_rJ,KS,yX,XA,ME,WM,Qi,Ss,Nf,Me],[3,29056,15015,15015,_wj,_wD,_wt,_wj,_wq,_wm]⟩,⟨[_rJ,_r3,KS,QH,ME,Qi,Ss,TJ,Me],[3,_wq,29056,5881,_wj,_wt,_wj,_wD,_wm]⟩,⟨[_rJ,KS,yX,XA,ME,Ol,WM,NH,Ss,Me],[3,29056,15015,15015,_wj,_wt,_wD,_wq,_wj,_wm]⟩,⟨[_rJ,KS,QH,ME,WE,NH,Ss,TJ,Me],[3,10827,5881,_wj,_wt,_wq,_wj,_wD,_wm]⟩,⟨[_rJ,KS,_rU,ME,Ol,lM,_rE,NH,Ss],[1,vV,1,PV,Qx,_wx,_wm,_wk,PV]⟩,⟨[_rJ,_r3,KS,yX,XA,ME,WM,Qi,PG,Me],[3,_wq,29056,15,15,_wj,_wD,_wt,_wj,_wm]⟩,⟨[_rJ,AX4,KS,Nw,ZL,ME,WM,Qi,Nf,Me],[3,15030,29056,7515,_wj,_wj,1619,_wt,7482,_wm]⟩,⟨[_rJ,KS,RY,yX,AtS,ME,WM,Qi,Nf,Me],[3,29056,_wj,15045,7515,_wj,_wD,_wt,_wq,_wm]⟩,⟨[_rJ,AX4,BT2,Aqx,Nw,WM,Qi,XK,Nf,Me],[7,35070,29056,280000,17535,13463,3793,_wu,17458,vV]⟩,⟨[_rJ,Bvg,AX4,_rR,_rN,KS,Nw,Qi,XK,Nf],[1,ZX,jH,VN,441,vV,ZD,Qx,PV,jZ]⟩,⟨[_rJ,BLP,CHy,_rR,_rN,KS,Nw,Qi,XK,Nf],[1,jH,ZX,VN,441,vV,ZD,Qx,PV,jZ]⟩,⟨[_rJ,BZH,CkW,_rR,_rN,KS,Nw,Qi,XK,Nf],[1,jH,ZX,VN,441,vV,ZD,Qx,PV,jZ]⟩,⟨[_rJ,BPX,BSZ,_rR,_rN,KS,Nw,Qi,XK,Nf],[1,jH,ZX,VN,441,vV,ZD,Qx,PV,jZ]⟩,⟨[_rJ,DdL,Czk,_rR,_rN,KS,Nw,Qi,XK,Nf],[1,jH,ZX,VN,441,vV,ZD,Qx,PV,jZ]⟩,⟨[_rJ,O0,Czl,_rR,_rN,KS,Nw,Qi,XK,Nf],[1,jH,ZX,VN,441,vV,ZD,Qx,PV,jZ]⟩,⟨[_rJ,O2,Cd4,_rR,_rN,KS,Nw,Qi,XK,Nf],[1,jH,ZX,VN,441,vV,ZD,Qx,PV,jZ]⟩,⟨[_rJ,On,DqR,_rR,_rN,KS,Nw,Qi,XK,Nf],[1,jH,ZX,VN,441,vV,ZD,Qx,PV,jZ]⟩,⟨[_rJ,P5,CkX,_rR,_rN,KS,Nw,Qi,XK,Nf],[1,jH,ZX,VN,441,vV,ZD,Qx,PV,jZ]⟩,⟨[_rJ,P6,D5F,_rR,_rN,KS,Nw,Qi,XK,Nf],[1,jH,ZX,VN,441,vV,ZD,Qx,PV,jZ]⟩,⟨[_rJ,P7,DqS,_rR,_rN,KS,Nw,Qi,XK,Nf],[1,jH,ZX,VN,441,vV,ZD,Qx,PV,jZ]⟩,⟨[_rJ,P8,C8b,_rR,_rN,KS,Nw,Qi,XK,Nf],[1,jH,ZX,VN,441,vV,ZD,Qx,PV,jZ]⟩,⟨[_rJ,P9,CkY,_rR,_rN,KS,Nw,Qi,XK,Nf],[1,jH,ZX,VN,441,vV,ZD,Qx,PV,jZ]⟩,⟨[_rJ,PL,DHG,_rR,_rN,KS,Nw,Qi,XK,Nf],[1,jH,ZX,VN,441,vV,ZD,Qx,PV,jZ]⟩,⟨[_rJ,PR,DHH,_rR,_rN,KS,Nw,Qi,XK,Nf],[1,jH,ZX,VN,441,vV,ZD,Qx,PV,jZ]⟩,⟨[_rJ,Cd5,DRt,_rR,_rN,KS,Nw,Qi,XK,Nf],[1,jH,ZX,VN,441,vV,ZD,Qx,PV,jZ]⟩,⟨[_rJ,ELQ,D5G,_rR,_rN,KS,Nw,Qi,XK,Nf],[1,jH,ZX,VN,441,vV,ZD,Qx,PV,jZ]⟩]
private theorem FNa:FQ.AXm 0 DGw=true:=by decide+kernel
private theorem AWa (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx DGw i).rs:=FQ.AYZ e 0 DGw FNa i
private abbrev D4Y:List FQ.C:=[⟨[_rJ,DqT,DdM,_rR,_rN,KS,Nw,Qi,XK,Nf],[1,jH,ZX,VN,441,vV,ZD,Qx,PV,jZ]⟩,⟨[_rJ,DqU,BsM,_rR,_rN,KS,Nw,Qi,XK,Nf],[1,jH,ZX,VN,441,vV,ZD,Qx,PV,jZ]⟩,⟨[_rJ,ExS,DdN,_rR,_rN,KS,Nw,Qi,XK,Nf],[1,jH,ZX,VN,441,vV,ZD,Qx,PV,jZ]⟩,⟨[_rJ,Byu,D49,_rR,_rN,KS,Nw,Qi,XK,Nf],[1,jH,ZX,VN,441,vV,ZD,Qx,PV,jZ]⟩,⟨[_rJ,ExT,ELL,_rR,_rN,KS,Nw,Qi,XK,Nf],[1,jH,ZX,VN,441,vV,ZD,Qx,PV,jZ]⟩,⟨[_rJ,ELR,DdI,_rR,_rN,KS,Nw,Qi,XK,Nf],[1,jH,ZX,VN,441,vV,ZD,Qx,PV,jZ]⟩,⟨[_rJ,CHz,DHD,_rR,_rN,KS,Nw,Qi,XK,Nf],[1,jH,ZX,VN,441,vV,ZD,Qx,PV,jZ]⟩,⟨[_rJ,ExU,DdJ,_rR,_rN,KS,Nw,Qi,XK,Nf],[1,jH,ZX,VN,441,vV,ZD,Qx,PV,jZ]⟩,⟨[_rJ,B99,_rR,KS,ME,WM,Qi,PG,_rT,Nf],[1,80,_wm,vV,ZD,2064,Qx,ZD,5,_wk]⟩,⟨[_rJ,AX4,_rR,Rj,KS,Nw,ME,Qi,PG,Nf],[1,10,_wo,2059,vV,5,PV,Qx,PV,4994]⟩,⟨[_rJ,_r3,KS,ME,WM,Qi,PG,TJ,Me],[3,_wq,29056,_wj,9119,_wt,_wj,15,_wm]⟩,⟨[_rJ,_rH,_rR,KS,Nw,_rU,ME,Qi,PG,Nf],[1,4128,_wm,vV,2064,2059,PV,Qx,PV,2935]⟩,⟨[_rJ,KS,ME,WM,WE,NH,PG,TJ,Me],[3,10827,_wj,9119,_wt,_wq,_wj,15,_wm]⟩,⟨[_rJ,KS,yX,XA,ME,WM,WE,NH,PG,Me],[3,10827,15,15,_wj,_wD,_wt,_wq,_wj,_wm]⟩,⟨[_rJ,_rS,yX,XA,ME,WM,Rj,NH,PG,Me],[4,3793,20,20,_wG,26,_wt,19996,_wG,Qx]⟩,⟨[_rJ,AVN,KS,yX,XA,ME,_rE,_r6,NH,PG],[1,Qx,6551,5,5,PV,_wm,_wx,_wk,PV]⟩,⟨[_rJ,B98,KS,Nw,ZL,ME,Ol,_r6,NH,Me],[3,15030,29056,7515,_wj,_wj,_wt,1619,7482,_wm]⟩,⟨[_rJ,KS,RY,yX,AtS,ME,Ol,_r6,NH,Me],[3,29056,_wj,15045,7515,_wj,_wt,_wD,_wq,_wm]⟩,⟨[_rJ,AT6,_rN,Bvg,B98,KS,Nw,Ol,NH,XK],[1,VN,441,ZX,jH,vV,ZD,Qx,jZ,PV]⟩,⟨[_rJ,AT6,_rN,CX9,CHy,KS,Nw,Ol,NH,XK],[1,VN,441,jH,ZX,vV,ZD,Qx,jZ,PV]⟩,⟨[_rJ,AT6,_rN,ExV,CkW,KS,Nw,Ol,NH,XK],[1,VN,441,jH,ZX,vV,ZD,Qx,jZ,PV]⟩,⟨[_rJ,AT6,_rN,Cd6,BSZ,KS,Nw,Ol,NH,XK],[1,VN,441,jH,ZX,vV,ZD,Qx,jZ,PV]⟩,⟨[_rJ,AT6,_rN,(_l (_k 41) UC),Czk,KS,Nw,Ol,NH,XK],[1,VN,441,jH,ZX,vV,ZD,Qx,jZ,PV]⟩,⟨[_rJ,AT6,_rN,(_l (_k 49) UC),Czl,KS,Nw,Ol,NH,XK],[1,VN,441,jH,ZX,vV,ZD,Qx,jZ,PV]⟩,⟨[_rJ,AT6,_rN,(_l (_k 57) UC),Cd4,KS,Nw,Ol,NH,XK],[1,VN,441,jH,ZX,vV,ZD,Qx,jZ,PV]⟩,⟨[_rJ,AT6,_rN,(_l (_k 65) UC),DqR,KS,Nw,Ol,NH,XK],[1,VN,441,jH,ZX,vV,ZD,Qx,jZ,PV]⟩,⟨[_rJ,AT6,_rN,(_l (_k 73) UC),CkX,KS,Nw,Ol,NH,XK],[1,VN,441,jH,ZX,vV,ZD,Qx,jZ,PV]⟩,⟨[_rJ,AT6,_rN,(_l (_k 81) UC),D5F,KS,Nw,Ol,NH,XK],[1,VN,441,jH,ZX,vV,ZD,Qx,jZ,PV]⟩,⟨[_rJ,AT6,_rN,(_l (_k 89) UC),DqS,KS,Nw,Ol,NH,XK],[1,VN,441,jH,ZX,vV,ZD,Qx,jZ,PV]⟩,⟨[_rJ,AT6,_rN,(_l (_k 97) UC),C8b,KS,Nw,Ol,NH,XK],[1,VN,441,jH,ZX,vV,ZD,Qx,jZ,PV]⟩,⟨[_rJ,AT6,_rN,(_l (_k 105) UC),CkY,KS,Nw,Ol,NH,XK],[1,VN,441,jH,ZX,vV,ZD,Qx,jZ,PV]⟩,⟨[_rJ,AT6,_rN,(_l (_k 113) UC),DHG,KS,Nw,Ol,NH,XK],[1,VN,441,jH,ZX,vV,ZD,Qx,jZ,PV]⟩]
private theorem Giy:FQ.AXm 0 D4Y=true:=by decide+kernel
private theorem Aer (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx D4Y i).rs:=FQ.AYZ e 0 D4Y Giy i
private abbrev D4Z:List FQ.C:=[⟨[_rJ,AT6,_rN,(_l (_k 121) UC),DHH,KS,Nw,Ol,NH,XK],[1,VN,441,jH,ZX,vV,ZD,Qx,jZ,PV]⟩,⟨[_rJ,AT6,_rN,(_l (_k 129) UC),DRt,KS,Nw,Ol,NH,XK],[1,VN,441,jH,ZX,vV,ZD,Qx,jZ,PV]⟩,⟨[_rJ,AT6,_rN,(_l (_k 137) UC),D5G,KS,Nw,Ol,NH,XK],[1,VN,441,jH,ZX,vV,ZD,Qx,jZ,PV]⟩,⟨[_rJ,AT6,_rN,(_l (_k 145) UC),DdM,KS,Nw,Ol,NH,XK],[1,VN,441,jH,ZX,vV,ZD,Qx,jZ,PV]⟩,⟨[_rJ,AT6,_rN,(_l (_k 153) UC),BsM,KS,Nw,Ol,NH,XK],[1,VN,441,jH,ZX,vV,ZD,Qx,jZ,PV]⟩,⟨[_rJ,AT6,_rN,(_l (_k 161) UC),DdN,KS,Nw,Ol,NH,XK],[1,VN,441,jH,ZX,vV,ZD,Qx,jZ,PV]⟩,⟨[_rJ,AT6,_rN,(_l (_k 169) UC),D49,KS,Nw,Ol,NH,XK],[1,VN,441,jH,ZX,vV,ZD,Qx,jZ,PV]⟩,⟨[_rJ,AT6,_rN,(_l (_k 177) UC),ELL,KS,Nw,Ol,NH,XK],[1,VN,441,jH,ZX,vV,ZD,Qx,jZ,PV]⟩,⟨[_rJ,AT6,_rN,(_l (_k 185) UC),DdI,KS,Nw,Ol,NH,XK],[1,VN,441,jH,ZX,vV,ZD,Qx,jZ,PV]⟩,⟨[_rJ,AT6,_rN,(_l (_k 193) UC),DHD,KS,Nw,Ol,NH,XK],[1,VN,441,jH,ZX,vV,ZD,Qx,jZ,PV]⟩,⟨[_rJ,AT6,_rN,(_l (_k 201) UC),DdJ,KS,Nw,Ol,NH,XK],[1,VN,441,jH,ZX,vV,ZD,Qx,jZ,PV]⟩,⟨[_rJ,AT6,B99,KS,ME,Ol,_r6,NH,PG,_rT],[1,_wm,80,vV,ZD,Qx,2064,_wk,ZD,5]⟩,⟨[_rJ,AT6,Rj,B98,Nw,ME,Ol,NH,PG,Me],[7,1907,30963,70,35,_wu,3793,34958,_wu,vV]⟩,⟨[_rJ,vJ,yX,XA,ME,Ol,WM,_rE,NH,PG],[1,vV,5,5,PV,Qx,_wx,_wm,_wk,PV]⟩,⟨[_rJ,KS,yX,tS,ME,Ol,lM,_rE,NH,PG],[1,vV,_wo,_wo,PV,Qx,_wx,_wm,_wk,PV]⟩,⟨[_rJ,KS,_rU,ME,Ol,lM,_rE,NH,PG],[1,vV,_wo,PV,Qx,_wx,_wm,_wk,PV]⟩,⟨[_rJ,KS,RY,yX,Tt,Ol,BNp,Nf,UF,Me],[4,47376,_wG,10200,2525,32940,ZD,19996,6476,1764]⟩,⟨[_rJ,KS,RY,yX,Tt,Z8,AUj,AWL,Nf,Me],[2,5599,_ws,8032,1629,9994,3391,1619,19992,VN]⟩,⟨[_rJ,_r3,KS,Z8,_rO,_rV,TJ,Me],[3,33226,3327,_wt,1619,_wj,1634,_wm]⟩,⟨[_rJ,_rH,_rR,Aqx,KS,Nw,Af2,WE,XK,Nf],[1,4128,_wm,ZX,6551,2064,441,Qx,PV,2935]⟩,⟨[_rJ,BnE,KS,_rO,_rV,WE,_rT,Nf,Me],[3,26144,1693,1619,_wD,_wt,1634,_wq,_wm]⟩,⟨[_rJ,_rH,Bpd,vJ,Aqx,Nw,Af2,WE,XK,Nf],[1,4128,_wm,6551,ZX,2064,441,Qx,PV,2935]⟩,⟨[_rJ,vJ,BnE,_rO,_rV,WE,_rT,Nf,Me],[3,1693,26144,1619,_wD,_wt,1634,_wq,_wm]⟩,⟨[_rJ,Adn,Aqx,AVN,KS,Nw,_rO,XK,Nf,Me],[3,18268,120000,_wt,10827,_wD,1619,_wj,5863,_wm]⟩,⟨[AWM,_rS,Adn,Ap0,Czj,Nw,_rO,Me],[1,3,2,4,3,1,1,1]⟩,⟨[_rJ,Adn,Aqx,BCz,KS,Nw,Ol,Af2,XK,Nf],[1,4128,ZX,_wm,vV,2064,Qx,441,PV,2935]⟩,⟨[_rJ,BnE,AVN,KS,_rO,_rV,_rT,Nf,Me],[3,26144,_wt,1693,1619,_wD,1634,_wq,_wm]⟩,⟨[_rS,BnE,Cd3,lE,_rV,_rT,Nf],[1,16,2,1,1,1,1]⟩,⟨[_rJ,AX4,Bvg,KS,Nw,Ol,_rO,XK,Nf,Me],[3,18268,120000,29056,_wD,_wt,1619,_wj,5863,_wm]⟩,⟨[_rJ,DHF,KS,Z8,_rO,_rV,_rT,Nf,Me],[3,26144,1693,_wt,1619,_wD,1634,33226,_wm]⟩,⟨[_rJ,vJ,Adn,Aqx,Nw,Ol,_rO,XK,Nf,Me],[3,29056,18268,120000,_wD,_wt,1619,_wj,5863,_wm]⟩,⟨[_rJ,vJ,BnE,Ol,_rO,_rV,_rT,Nf,Me],[3,19922,26144,_wt,1619,_wD,1634,_wq,_wm]⟩]
private theorem Giz:FQ.AXm 0 D4Z=true:=by decide+kernel
private theorem AZY (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx D4Z i).rs:=FQ.AYZ e 0 D4Z Giz i
private abbrev D4a:List FQ.C:=[⟨[_rJ,KS,_rG,yX,Tt,Ol,Yo,_rM,ZL,Nf,Me],[6,29824,8248,11968,1496,16418,8248,3391,_wK,29994,7503]⟩,⟨[_rJ,KS,_rG,RY,yX,Tt,Ol,Yo,EcY,Nf,Me],[5,27114,_wD,_wr,3125,5768,18203,_wD,3391,24995,7948]⟩,⟨[_rJ,KS,RY,yX,_rM,_rQ,WE,BGN,B2F,Nf],[3,10827,_wj,985,6631,439,3473,7503,9256,14119]⟩,⟨[_rJ,KS,RY,yX,BPV,_rM,_rQ,BPW,BGN,B2F,Nf],[36,136870,90000,11820,6946,89991,1795,6946,90036,111072,176374]⟩,⟨[_rJ,KS,_rG,RY,yX,Ol,Yo,_rM,DdO,Nf,Me],[6,29824,8248,_wK,8936,16418,8248,3391,1496,29994,7503]⟩,⟨[ATd,qW,XA,ME,Ol,Rj,_rP,ZL,UF,Me],[1,ZD,ZD,X8,3603,3604,1,PV,1808,1599]⟩,⟨[ATd,KS,qW,tS,ME,Ol,XV,Rj,_rP,ZL],[1,7995,VN,VN,X8,Qx,_wx,2005,1,PV]⟩,⟨[ATd,_rU,ME,Rj,WE,_rP,ZL,TJ,Me],[3,1499,_wp,3,17989,3,_wj,9014,3002]⟩,⟨[ATd,QH,ME,Ol,Rj,lM,_rP,ZL,Me],[7,8495,_wJ,17989,17996,9040,7,_wu,13001]⟩,⟨[ATd,qW,XA,ME,Ol,Rj,Ss,_rP,UF,Me],[1,_wC,_wC,X8,3603,3604,PV,1,1808,1599]⟩,⟨[ATd,qW,tS,ME,XV,Rj,WE,Ss,_rP,TJ],[1,1,1,X8,3002,1,Qx,PV,1,2004]⟩,⟨[ATd,KS,qW,tS,ME,Ol,lM,_rE,Ss,_rP],[1,13001,1,1,X8,Qx,_wx,3001,PV,1]⟩,⟨[ATd,KS,ME,XV,WE,Ss,_rP,TJ,Me],[2,2,4998,5999,19994,_ws,2,4011,1]⟩,⟨[ATd,QH,ME,Ol,Rj,lM,Ss,_rP,Me],[7,25995,_wJ,17989,17996,9040,_wu,7,13001]⟩,⟨[CrZ,Wy,qW,lE,XA,Rj,Qi,Nf,UF],[2,1,1,1,1,1,1,1,1]⟩,⟨[CrZ,Wy,qW,lE,XA,Ol,Rj,NH,UF],[2,1,1,1,1,1,1,1,1]⟩,⟨[ATd,BD6,qW,Nw,XA,ZL,ME,Ol,Rj,_rP,Me],[7,18080,8495,9040,8495,_wu,_wJ,17989,17996,9047,13001]⟩,⟨[ATd,RY,qW,AtS,ME,Ol,Rj,_rP,UF,Me],[1,PV,5015,ZD,X8,3603,3604,1,1808,1599]⟩,⟨[qW,XA,Czi],[4,1,1]⟩,⟨[qW,XA,tS],[2,1,1]⟩,⟨[ATd,BD6,RY,ASC,Nw,ME,Rj,WE,PG,_rP,UF],[1,4008,1999,1999,2004,X8,1,Qx,501,2005,3002]⟩,⟨[ATd,BD6,_rS,Nw,ME,Rj,PG,_rP,UF,Me],[4,40,17995,20,9996,17999,_wG,24,6,Qx]⟩,⟨[ATd,BD6,vJ,RY,ASC,Nw,BZI,ME,Ol,_rE,_rP],[1,10012,13001,PV,_wo,_wx,VN,X8,Qx,3001,5007]⟩,⟨[ATd,KS,qW,tS,ME,Ol,XV,Rj,PG,_rP],[1,7995,_wo,_wo,X8,Qx,_wx,2005,PV,1]⟩,⟨[ATd,_rU,ME,Rj,WE,PG,_rP,TJ,Me],[3,8999,_wp,3,17989,_wj,3,9014,3002]⟩,⟨[ATd,_rU,ME,Ol,Rj,lM,PG,_rP,Me],[7,9005,_wJ,17989,17996,9040,_wu,7,13001]⟩,⟨[ATd,KS,ME,WM,WE,_rP,ZL,TJ,Me],[3,3,_wp,1501,17993,3,_wj,7515,3001]⟩,⟨[ATd,KS,ME,Ol,lM,_rE,Ss,_rP,Me],[2,25995,4998,19994,10010,5999,_ws,2,1]⟩,⟨[ATd,KS,qW,XA,ME,Ol,WM,Ss,_rP,Me],[3,17996,15015,15015,_wp,17993,9016,_wj,3,3001]⟩,⟨[ATd,KS,qW,tS,ME,XV,WE,Ss,_rP,TJ],[1,1,1,1,X8,3001,Qx,PV,1,2005]⟩,⟨[ATd,KS,_rU,ME,Ol,lM,_rE,Ss,_rP],[1,13001,1,X8,Qx,_wx,3001,PV,1]⟩,⟨[ATd,KS,ME,WM,WE,PG,_rP,TJ,Me],[3,3,_wp,9001,17993,_wj,3,15,3001]⟩]
private theorem Gi0:FQ.AXm 0 D4a=true:=by decide+kernel
private theorem Aa2 (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx D4a i).rs:=FQ.AYZ e 0 D4a Gi0 i
private abbrev D4b:List FQ.C:=[⟨[ATd,KS,qW,XA,ME,Ol,WM,_rP,ZL,Me],[3,17996,7515,7515,_wp,17993,9016,3,_wj,3001]⟩,⟨[ATd,KS,qW,tS,ME,Ol,lM,_rE,PG,_rP],[1,13001,_wo,_wo,X8,Qx,_wx,3001,PV,1]⟩,⟨[ATd,KS,_rU,ME,Ol,lM,_rE,_rP,ZL],[1,13001,VN,X8,Qx,_wx,3001,1,PV]⟩,⟨[ATd,KS,qW,XA,ME,WM,WE,PG,_rP,Me],[3,3,15,15,_wp,9016,17993,_wj,3,3001]⟩,⟨[ATd,_rS,qW,XA,ME,WM,Rj,PG,_rP,Me],[4,17989,20,20,9996,26,17993,_wG,4,Qx]⟩,⟨[ATd,AVN,KS,qW,XA,ME,_rE,_r6,PG,_rP],[1,Qx,3002,5,5,X8,3001,_wx,PV,1]⟩,⟨[Ap0,KS,Qi],[1,1,1]⟩,⟨[(_t UC (_k 5)),qW,lE,XA,_r6,NH],[2,1,1,1,1,1]⟩,⟨[ATd,B52,KS,Nw,ZL,ME,Ol,_r6,_rP,Me],[3,15030,17996,7515,_wj,_wp,17993,1501,7518,3001]⟩,⟨[ATd,KS,RY,qW,AtS,ME,Ol,_r6,_rP,Me],[3,17996,_wj,15045,7515,_wp,17993,9016,3,3001]⟩,⟨[ATd,B52,KS,RY,ASC,Nw,BZI,ME,Ol,_rP,Me],[3,18032,17996,_wj,9001,9016,1501,_wp,17993,9019,3001]⟩,⟨[ATd,vJ,qW,XA,ME,Ol,WM,_rE,PG,_rP],[1,13001,5,5,X8,Qx,_wx,3001,PV,1]⟩,⟨[ATd,KS,_rU,ME,Ol,lM,_rE,PG,_rP],[1,13001,_wo,X8,Qx,_wx,3001,PV,1]⟩,⟨[ATd,KS,RY,qW,Tt,Ol,Z8,AUj,AWL,Me],[2,8493,_ws,7104,1513,9992,2,3509,1501,VN]⟩,⟨[ATd,KS,RY,qW,Tt,Ol,Z8,DdH,UF,Me],[1,5494,PV,17588,2511,7998,1,ZD,1501,500]⟩,⟨[ATd,Bys,qW,Tt,Z8,_rO,_rV,WE,Bvf,TJ,Me],[3,59976,24,3,3,1501,3,17990,_wp,9013,3001]⟩,⟨[ATd,Bys,KS,qW,Tt,Ol,Z8,_rO,lM,Bvf,Me],[3,60000,17993,24,3,17990,3,1501,9016,_wj,3001]⟩,⟨[ATd,Byq,_rS,AVN,qW,Tt,Z8,_rO,_rV,Bvd,Me],[3,12128,9013,17990,24,3,3,1501,9016,1516,3001]⟩,⟨[Byq,_rS,CrZ,lE,_rV,Bvd,Nf],[8,1,2,1,1,1,1]⟩,⟨[_rS,Ap0,BD6,(_t OK (_k 5)),Nw,Z8,_rO,Me],[3,5,2,3,1,1,1,1]⟩,⟨[ATd,(_l (_k 5) OK),(_t UC (_k 5)),KS,qW,lE,Tt,Ol,Af2,_rV,Nf],[1,3001,990,10501,8,495,1,Qx,500,PV,494]⟩,⟨[ATd,B52,(_t A2W (_k 2)),KS,qW,Nw,Tt,Ol,Z8,_rO,Bvf,Me],[3,18032,60000,8977,24,9016,3,8974,9019,1501,_wj,3001]⟩,⟨[ATd,(_l (_k 2) A2W),KS,qW,Tt,Ol,Z8,_rO,_rV,Bvd,Me],[3,12128,8977,24,3,17990,3,1501,9016,1516,3001]⟩,⟨[ATd,Byq,vJ,qW,Tt,Ol,Z8,_rO,_rV,Bvd,Me],[3,12128,8977,24,3,17990,3,1501,9016,1516,3001]⟩,⟨[ATd,KS,_rG,qW,Tt,Ol,Z8,Yo,_rM,ZL,Me],[6,7934,8012,8240,1030,15940,6,8012,3509,_wK,7503]⟩,⟨[BkX,(_t UC (_k 24)),Wy,_rG,qW,lE,Tt,Ol,Yo,Bve,Nf,Me],[32,10,7,3,48,5,6,3,3,2,5,1]⟩,⟨[ATd,(_t ANL (_k 9)),KS,_rG,RY,qW,CAA,Tt,Ol,Z8,Yo,Me],[5,28072,8951,9016,_wr,31796,3509,5537,17962,5,9016,8007]⟩,⟨[ATd,BZH,(_l (_k 9) ANL),AVa,_rG,RY,ASC,Nw,Ajq,Apz,Z8,Yo,WE,Me],[3,18022,11992,479424,3,_wj,_wj,9011,1499,7491,9014,3,8975,3002]⟩,⟨[ATd,BkX,BZH,_rS,AVN,RY,Nw,Tt,Z8,Yo,Af0,Bve,Me],[12,83872,15898,16857,41519,30000,7949,3750,7961,16869,16869,5242,17627]⟩,⟨[BkX,_rS,Ap0,(_t UC (_k 25)),qW,lE,Tt,Yo,Af0,Bve,Nf,Me],[32,3,4,10,48,5,6,3,3,2,5,1]⟩,⟨[ATd,(_l (_k 9) ANL),AVa,ExV,KS,RY,ASC,Nw,Ajq,Apz,Ol,Z8,BPV,BPW],[1,20008,544064,16014,4993,PV,PV,8007,VN,8501,1991,8008,3001,3001]⟩,⟨[ATd,BkX,BZH,vJ,RY,ASC,Nw,Ol,Z8,Yo,Af0,Bve,Me],[6,31936,11074,12956,_wK,_wK,5537,20447,5543,_wp,_wp,1996,8501]⟩]
private theorem Gi1:FQ.AXm 0 D4b=true:=by decide+kernel
private theorem Adk (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx D4b i).rs:=FQ.AYZ e 0 D4b Gi1 i
private abbrev FNb:List FQ.C:=[⟨[ATd,BkX,Ay4,KS,_rG,RY,ASC,AmR,Ol,Z8,Yo,Bve,Me],[5,56144,354368,8951,9016,_wr,_wr,5537,17962,5,9016,3509,8007]⟩,⟨[(_t ANL (_k 11)),(_l (_k 5) Fx6),CAA,(_l (_m 16 Fx6) (_s (_a (_s OK OX) OB) (_k 8)))],[8,16,1,1]⟩,⟨[Bpb,_r3,Wy,_rG,qW,lE,Tt,Ol,Yo,_rM],[6,3,5,1,16,3,2,1,1,1]⟩,⟨[(_t UC (_k 21)),Wy,_rG,qW,lE,Tt,Ol,Yo,_rM,Nf],[6,5,1,16,3,2,1,1,1,3]⟩,⟨[AtR,AWM,C8X,(_t OK (_k 45)),AVa,Wy,Nw,Ajq,Apz,Ol,_rQ],[40,3,2,5,256,5,1,5,4,5,1]⟩,⟨[Bpb,Ay4,Wy,_rG,lE,AmR,Ol,Yo,_rQ,Nf],[18,384,5,5,9,6,5,5,1,7]⟩,⟨[AtR,AWM,C8X,_rS,ELS,AVa,Nw,Ajq,Apz,_rQ],[40,3,2,5,5,256,1,5,4,1]⟩,⟨[Bpb,_rS,Ay4,_rG,lE,AmR,Yo,_rQ,Nf],[18,5,384,5,9,6,5,1,7]⟩,⟨[ATd,AWM,C8X,Bpf,AVa,KS,RY,ASC,Nw,Apz,_rQ,WE],[1,2306,4210,VN,185536,2502,PV,PV,2105,2899,100,Qx]⟩,⟨[Bpb,_rS,qW,lE,Tt,Yo,_rQ,Af0,Nf],[18,5,48,9,6,5,1,5,7]⟩,⟨[ATd,AWM,C8X,(_l (_k 45) OK),vJ,AVa,RY,ASC,Nw,Apz,Ol,_rQ],[1,2306,4210,VN,12501,185536,PV,PV,2105,2899,Qx,100]⟩,⟨[AtR,Bpe,(_t OK (_k 45)),AVa,Wy,Nw,Ajq,Apz,Ol,_rQ,_rP],[40,2,5,256,5,1,5,4,5,1,3]⟩,⟨[AtR,(_t OK (_k 45)),Ay4,Wy,_rG,Ajq,AmR,Ol,Yo,Me],[8,5,128,14,1,1,2,6,1,2]⟩,⟨[AtR,Bpe,_rS,ELS,AVa,Nw,Ajq,Apz,_rQ,_rP],[40,2,5,5,256,1,5,4,1,3]⟩,⟨[AtR,_rS,ELS,Ay4,Wy,_rG,Ajq,AmR,Yo,Me],[8,6,5,128,8,1,1,2,1,2]⟩,⟨[ATd,Bpe,Bpf,AVa,KS,RY,ASC,Nw,Apz,Z8,_rQ,WE],[1,4210,VN,185536,2502,PV,PV,2105,2899,2306,100,7693]⟩,⟨[ATd,_rS,Ay4,_rG,RY,ASC,AmR,Z8,Yo,_rM,WE,Me],[6,8006,65920,8012,_wK,_wK,1030,6,8012,3509,15940,7503]⟩,⟨[ATd,Bpe,Bpf,AVN,AVa,KS,RY,ASC,Nw,Apz,Z8,BPV,BPW],[1,6010,VN,6993,223936,3002,PV,PV,3005,3499,3006,500,500]⟩,⟨[ATd,_rS,AVN,Ay4,RY,ASC,AmR,Z8,Yo,_rM,Af0,Me],[6,8006,15940,65920,_wK,_wK,1030,6,8012,3509,8012,7503]⟩,⟨[ATd,AtR,Bpe,AVa,KS,RY,ASC,Nw,Ajq,Apz,Ol,Z8,BPV,BPW],[1,20008,16014,544064,4993,PV,PV,8007,VN,8501,1991,8008,3001,3001]⟩,⟨[ATd,Ay4,KS,RY,ASC,AmR,Ol,Z8,Yo,_rM,Af0,Me],[6,65920,7934,_wK,_wK,1030,15940,6,8012,3509,8012,7503]⟩,⟨[ATd,Bpe,(_l (_k 45) OK),vJ,AVa,RY,ASC,Nw,Apz,Ol,Z8,_rQ],[1,4210,VN,10195,185536,PV,PV,2105,2899,7693,2306,100]⟩,⟨[ATd,vJ,Ay4,_rG,RY,ASC,AmR,Ol,Z8,Yo,_rM,Me],[6,7934,65920,8012,_wK,_wK,1030,15940,6,8012,3509,7503]⟩,⟨[_rY,qW,XA,ME,Rj,Qi,ZL,Nf,UF,Me],[5,12525,12525,12495,21724,3819,_wr,13270,1942,11544]⟩,⟨[_rY,_rH,KS,qW,Nw,tS,ME,XV,Qi,ZL,Nf],[1,4072,13580,VN,2036,VN,X8,2970,Qx,PV,618]⟩,⟨[_rY,_rH,KS,Nw,_rU,ME,Rj,Qi,ZL,Me],[1,5308,8318,_ww,149,X8,558,5295,PV,1176]⟩,⟨[_rY,KS,ME,XV,Rj,WE,NH,ZL,Me],[2,589,4998,jH,6573,9994,5308,_ws,VN]⟩,⟨[_rY,KS,ME,Ol,Rj,lM,NH,ZL,Me],[2,15593,4998,9994,1563,jH,5308,_ws,VN]⟩,⟨[_rY,qW,XA,ME,Rj,Qi,Ss,Nf,UF,Me],[5,25025,25025,12495,21724,3819,_wr,13270,1942,11544]⟩,⟨[_rY,_rH,KS,qW,Nw,tS,ME,XV,Qi,BAE,Ss],[1,5308,13580,1,_ww,1,X8,2970,Qx,618,PV]⟩,⟨[_rY,KS,qW,tS,ME,XV,Qi,lM,Ss,Nf],[1,13580,1,1,X8,2970,Qx,2036,PV,_ww]⟩,⟨[_rY,_rH,KS,qW,Nw,tS,ME,XV,Qi,_rE,Ss],[1,5308,14198,1,_ww,1,X8,2352,Qx,618,PV]⟩]
private theorem I4o:FQ.AXm 0 FNb=true:=by decide+kernel
private theorem AvG (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx FNb i).rs:=FQ.AYZ e 0 FNb I4o i
private abbrev FNc:List FQ.C:=[⟨[_rY,KS,qW,tS,ME,XV,Qi,BgB,Ss,Nf],[1,11544,1,1,X8,_wx,Qx,2036,PV,_ww]⟩,⟨[Wy,qW,tS,XV,Qi,BSY],[1,1,1,1,1,1]⟩,⟨[_rY,_rH,KS,Nw,QH,ME,Rj,Qi,Ss,Me],[1,5308,8318,_ww,2351,X8,558,5295,PV,1176]⟩,⟨[_rY,qW,XA,ME,Ol,Rj,NH,Ss,UF,Me],[5,25025,25025,12495,3819,21724,13270,_wr,1942,11544]⟩,⟨[_rY,KS,qW,tS,ME,XV,WE,NH,Ss,TJ],[1,3581,1,1,X8,2970,Qx,_ww,PV,2036]⟩,⟨[_rY,KS,qW,tS,ME,Ol,lM,_rE,NH,Ss],[1,vV,1,1,X8,Qx,_wx,2970,_ww,PV]⟩,⟨[_rY,KS,ME,XV,WE,NH,Ss,TJ,Me],[2,7162,4998,5937,19994,5308,_ws,4073,1]⟩,⟨[_rY,QH,ME,Ol,Rj,lM,NH,Ss,Me],[7,33093,_wJ,3793,28860,1942,18578,_wu,vV]⟩,⟨[_rY,_r3,qW,XA,ME,Rj,Qi,PG,UF,Me],[5,13270,25,25,12495,21724,3819,_wr,1942,11544]⟩,⟨[_rY,BD6,qW,Nw,XA,ZL,ME,Rj,Qi,Nf,Me],[7,3884,15593,1942,15593,_wu,_wJ,28860,3793,16636,vV]⟩,⟨[_rY,RY,qW,AtS,ME,Rj,Qi,Nf,UF,Me],[5,_wr,25075,12525,12495,21724,3819,13270,1942,11544]⟩,⟨[_rY,AWM,BD6,KS,RY,ASC,Nw,BZI,ME,Qi,Me],[1,372,6052,9620,PV,3021,3026,521,X8,6039,990]⟩,⟨[_rY,KS,qW,tS,ME,XV,Rj,Qi,PG,Nf],[1,11544,_wo,_wo,X8,_wx,2036,Qx,PV,_ww]⟩,⟨[_rY,_rH,KS,Nw,_rU,ME,Rj,Qi,PG,Me],[1,5308,8318,_ww,2649,X8,558,5295,PV,1176]⟩,⟨[_rY,_rS,qW,XA,ME,Rj,NH,PG,UF,Me],[4,3819,20,20,9996,18143,10616,_wG,26,Qx]⟩,⟨[_rY,vJ,qW,XA,ME,Ol,Rj,NH,PG,UF],[1,11544,5,5,X8,Qx,2036,_ww,PV,_wx]⟩,⟨[_rY,KS,qW,tS,ME,Ol,XV,NH,PG,TJ],[1,13580,_wo,_wo,X8,Qx,2970,_ww,PV,2036]⟩,⟨[_rY,_rU,ME,Rj,WE,NH,PG,TJ,Me],[3,1901,_wp,10743,3793,7962,_wj,1916,6551]⟩,⟨[_rY,_rU,ME,Ol,Rj,lM,NH,PG,Me],[7,1907,_wJ,3793,28860,1942,18578,_wu,vV]⟩,⟨[_rY,_rH,KS,Nw,ME,Qi,Ss,ZL,TJ,Me],[1,5308,9620,_ww,X8,6039,521,1979,372,990]⟩,⟨[_rY,KS,qW,XA,ME,WM,Qi,Ss,Nf,Me],[1,9620,_wC,_wC,X8,3026,6039,PV,_ww,990]⟩,⟨[_rY,_rH,KS,Nw,QH,ME,Qi,Ss,TJ,Me],[1,5308,9620,_ww,1979,X8,6039,PV,372,990]⟩,⟨[_rY,KS,ME,WM,WE,NH,ZL,TJ,Me],[1,3581,X8,521,6039,_ww,PV,ZD,990]⟩,⟨[_rY,KS,ME,Ol,lM,_rE,NH,Ss,Me],[2,33093,4998,19994,10010,5937,5308,_ws,1]⟩,⟨[_rY,KS,qW,XA,ME,Ol,WM,NH,Ss,Me],[1,9620,_wC,_wC,X8,6039,3026,_ww,PV,990]⟩,⟨[_rY,KS,_rU,ME,Ol,lM,_rE,NH,Ss],[1,vV,1,X8,Qx,_wx,2970,_ww,PV]⟩,⟨[_rY,KS,qW,XA,ME,WM,Qi,ZL,Nf,Me],[1,9620,ZD,ZD,X8,3026,6039,PV,_ww,990]⟩,⟨[_rY,KS,qW,tS,ME,XV,Qi,PG,Nf,TJ],[1,13580,_wo,_wo,X8,2970,Qx,PV,_ww,2036]⟩,⟨[_rY,_rH,KS,Nw,_rU,ME,WM,Qi,ZL,Me],[1,5308,9620,_ww,149,X8,372,6039,PV,990]⟩,⟨[CrZ,qW,lE,XA,WM,Nf],[2,1,1,1,1,1]⟩,⟨[_rY,BD6,KS,Nw,ZL,ME,WM,Qi,Nf,Me],[1,jH,9620,ZD,PV,X8,521,6039,149,990]⟩,⟨[_rY,KS,RY,qW,AtS,ME,WM,Qi,Nf,Me],[1,9620,PV,5015,ZD,X8,3026,6039,_ww,990]⟩]
private theorem I4p:FQ.AXm 0 FNc=true:=by decide+kernel
private theorem Aqd (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx FNc i).rs:=FQ.AYZ e 0 FNc I4p i
private abbrev FNd:List FQ.C:=[⟨[_rY,BD6,KS,RY,ASC,Nw,BZI,ME,WM,Qi,Me],[1,5308,9620,PV,2649,_ww,149,X8,372,6039,990]⟩,⟨[_rY,_rH,KS,Nw,_rU,ME,WM,Qi,PG,Me],[1,5308,9620,_ww,2649,X8,372,6039,PV,990]⟩,⟨[_rY,KS,ME,WM,WE,NH,PG,TJ,Me],[1,3581,X8,3021,6039,_ww,PV,5,990]⟩,⟨[_rY,KS,qW,XA,ME,Ol,WM,NH,ZL,Me],[1,9620,ZD,ZD,X8,6039,3026,_ww,PV,990]⟩,⟨[_rY,KS,qW,tS,ME,Ol,lM,_rE,NH,PG],[1,vV,_wo,_wo,X8,Qx,_wx,2970,_ww,PV]⟩,⟨[_rY,KS,_rU,ME,Ol,lM,_rE,NH,ZL],[1,vV,VN,X8,Qx,_wx,2970,_ww,PV]⟩,⟨[_rY,KS,qW,XA,ME,WM,WE,NH,PG,Me],[1,3581,5,5,X8,3026,6039,_ww,PV,990]⟩,⟨[_rY,_rS,qW,XA,ME,WM,Rj,NH,PG,Me],[4,3793,20,20,9996,26,18117,10616,_wG,Qx]⟩,⟨[_rY,AVN,KS,qW,XA,ME,_rE,_r6,NH,PG],[1,Qx,6551,5,5,X8,2970,_wx,_ww,PV]⟩,⟨[_rY,B52,KS,Nw,ZL,ME,Ol,_r6,NH,Me],[1,jH,9620,ZD,PV,X8,6039,521,149,990]⟩,⟨[_rY,KS,RY,qW,AtS,ME,Ol,_r6,NH,Me],[1,9620,PV,5015,ZD,X8,6039,3026,_ww,990]⟩,⟨[_rY,B52,KS,RY,ASC,Nw,BZI,ME,Ol,_rP,Me],[1,6052,9620,PV,3021,3026,521,X8,6039,372,990]⟩,⟨[_rY,vJ,qW,XA,ME,Ol,WM,_rE,NH,PG],[1,vV,5,5,X8,Qx,_wx,2970,_ww,PV]⟩,⟨[_rY,KS,_rU,ME,Ol,lM,_rE,NH,PG],[1,vV,_wo,X8,Qx,_wx,2970,_ww,PV]⟩,⟨[_rY,KS,RY,qW,Tt,Ol,BNp,Nf,UF,Me],[4,46816,_wG,10232,2529,32492,ZD,10616,6252,1876]⟩,⟨[_rY,KS,RY,qW,Tt,Z8,AUj,AWL,Nf,Me],[2,5599,_ws,7600,1575,9994,3447,1563,15302,VN]⟩,⟨[_rY,_r3,KS,qW,Tt,_rO,_rV,WE,TJ,Me],[1,_ww,1081,8,1,521,PV,6039,526,990]⟩,⟨[_rY,_rH,_rR,Bys,KS,qW,Nw,Tt,Af2,WE,Bvf,Nf],[1,4072,2970,20000,6551,8,2036,1,469,Qx,PV,618]⟩,⟨[_rY,Byq,KS,qW,Tt,_rO,_rV,WE,Bvd,Nf,Me],[1,4208,555,8,1,521,3026,6039,526,_ww,990]⟩,⟨[_rY,Bpd,vJ,qW,Tt,Af2,_rV,WE,Nf,Me],[1,1578,2659,8,1,5,PV,8143,_ww,464]⟩,⟨[_rY,AVN,_r3,KS,qW,Tt,_rO,_rV,lM,Me],[1,6039,_ww,1081,8,1,521,PV,526,990]⟩,⟨[_rY,Adn,AVN,AWM,Bys,KS,qW,Nw,Tt,_rO,Bvf,Me],[1,6052,6039,372,20000,3581,8,3026,1,521,PV,990]⟩,⟨[_rY,AVN,Byq,KS,qW,Tt,_rO,_rV,Bvd,Nf,Me],[1,6039,4208,555,8,1,521,3026,526,_ww,990]⟩,⟨[Adn,_rS,Ap0,Czj,Nw,Z8,_rO,Me],[2,3,5,3,1,1,1,1]⟩,⟨[_rY,Adn,BCz,Bys,KS,qW,Nw,Tt,Ol,Af2,Bvf,Nf],[1,4072,2970,20000,vV,8,2036,1,Qx,469,PV,618]⟩,⟨[_rS,Byq,CrZ,lE,_rV,Bvd,Nf],[1,8,2,1,1,1,1]⟩,⟨[_rY,BD6,(_l (_k 5) OK),(_t A2W (_k 2)),KS,qW,Nw,Tt,Ol,Af2,Bvf,Nf],[1,4072,2970,20000,vV,8,2036,1,Qx,469,PV,618]⟩,⟨[Cd3,_rS,(_l (_k 2) A2W),lE,_rV,Bvd,Nf],[2,1,8,1,1,1,1]⟩,⟨[_rY,AX4,KS,qW,Nw,Tt,Z8,_rO,_rV,Nf,Me],[1,1052,1081,8,526,1,6039,521,PV,8167,990]⟩,⟨[_rY,Adn,vJ,qW,Nw,Tt,Ol,_rO,_rV,Nf,Me],[1,1052,7120,8,526,1,6039,521,PV,2128,990]⟩,⟨[_rY,KS,_rG,qW,Tt,Z8,Yo,_rM,ZL,Nf,Me],[2,4450,2712,3408,426,5398,2712,1149,_ws,10706,VN]⟩,⟨[_rY,BkX,KS,_rG,RY,qW,Tt,Yo,WE,Bve,Nf,Me],[5,55152,8827,9078,_wr,32788,5661,9078,18091,3447,13270,7976]⟩]
private theorem I4q:FQ.AXm 0 FNd=true:=by decide+kernel
private theorem A0P (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx FNd i).rs:=FQ.AYZ e 0 FNd I4q i
private abbrev FNe:List FQ.C:=[⟨[_rY,BkX,AVN,KS,RY,qW,Tt,Yo,Af0,Bve,Nf,Me],[5,55152,18091,8827,_wr,32788,5661,9078,9078,3447,13270,7976]⟩,⟨[_rY,ExV,AVa,KS,RY,ASC,Nw,Apz,Ol,Yo,Af0,Nf,Me],[2,6894,119808,15593,_ws,_ws,3447,1872,9994,1563,1563,1861,VN]⟩,⟨[_rY,BkX,Ay4,KS,RY,ASC,AmR,Ol,Yo,Af0,Bve,Nf,Me],[5,55152,362304,26918,_wr,_wr,5661,18091,9078,9078,3447,13270,7976]⟩,⟨[_rY,BkX,vJ,RY,qW,Tt,Ol,Yo,Af0,Bve,Nf,Me],[5,55152,26918,_wr,32788,5661,18091,9078,9078,3447,13270,7976]⟩,⟨[_rS,Bpb,_r3,Wy,_rG,qW,lE,Tt,Yo,_rM],[1,6,3,4,1,16,3,2,1,1]⟩,⟨[_rS,(_t UC (_k 21)),_rG,qW,lE,Tt,Yo,_rQ,Nf],[5,18,5,48,9,6,5,1,7]⟩,⟨[AtR,_rS,AWM,C8X,ELS,AVa,Nw,Ajq,Apz,_rQ],[40,5,3,2,5,256,1,5,4,1]⟩,⟨[_rS,Bpb,Ay4,_rG,lE,AmR,Yo,_rQ,Nf],[5,18,384,5,9,6,5,1,7]⟩,⟨[_rY,C8X,Bpf,AVa,KS,RY,ASC,Nw,Apz,_rQ,WE,Nf],[5,21298,12505,919744,30410,_wr,_wr,10649,14371,469,49995,1683]⟩,⟨[_rS,Bpb,qW,lE,Tt,Yo,_rQ,Af0,Nf],[5,18,48,9,6,5,1,5,7]⟩,⟨[_rY,AtR,Bpe,AVa,KS,RY,ASC,Nw,Ajq,Apz,Z8,_rQ,WE],[1,20008,5260,312000,3581,PV,PV,2630,VN,4875,1164,594,8835]⟩,⟨[_rY,Ay4,KS,_rG,RY,ASC,AmR,Yo,_rM,WE,Nf,Me],[2,27264,4450,2712,_ws,_ws,426,2712,1149,5398,5308,VN]⟩,⟨[_rY,AtR,Bpe,AVa,KS,RY,ASC,Nw,Ajq,Apz,Ol,Z8,BPV,BPW],[1,20008,15952,540096,11228,PV,PV,7976,VN,8439,4677,5322,2970,2970]⟩,⟨[_rY,Ay4,KS,RY,ASC,AmR,Ol,Yo,_rM,Af0,Nf,Me],[2,27264,9848,_ws,_ws,426,5398,2712,1149,2712,5308,VN]⟩,⟨[_rY,AtR,vJ,AVa,RY,ASC,Ajq,Apz,Ol,_rM,_rQ,Nf],[3,60024,14440,599360,_wj,_wj,7503,9365,3697,6575,467,7028]⟩,⟨[_rY,vJ,Ay4,_rG,RY,ASC,AmR,Ol,Yo,_rM,Nf,Me],[2,9848,27264,2712,_ws,_ws,426,5398,2712,1149,5308,VN]⟩,⟨[AX3,_rZ,XA,ME,Rj,Qi,ZL,Nf,UF,Me],[1,2504,2504,X8,4341,763,PV,_wk,387,2309]⟩,⟨[AX3,KS,_rZ,tS,ME,XV,Qi,ZL,Nf,TJ],[1,13577,VN,VN,X8,2973,Qx,PV,_wk,2032]⟩,⟨[AX3,_r3,QH,ME,Rj,Qi,ZL,TJ,Me],[7,34993,15593,_wJ,28839,3793,_wu,1935,vV]⟩,⟨[AX3,_rH,_rR,KS,Nw,QH,ME,Qi,ZL,Nf],[1,4064,2973,vV,2032,472,X8,Qx,PV,2967]⟩,⟨[AX3,KS,ME,Rj,WE,NH,ZL,TJ,Me],[2,5599,4998,1557,9994,9998,_ws,5008,VN]⟩,⟨[AX3,KS,ME,Ol,Rj,lM,NH,ZL,Me],[2,15593,4998,9994,1557,5008,9998,_ws,VN]⟩,⟨[AX3,KS,_rZ,XA,ME,WM,Qi,ZL,Nf,Me],[1,9613,2504,2504,X8,3023,6035,PV,_wk,991]⟩,⟨[AX3,_r3,KS,ME,WM,Qi,ZL,TJ,Me],[1,_wk,9613,X8,519,6035,PV,2504,991]⟩,⟨[AX3,KS,ME,WM,WE,NH,ZL,TJ,Me],[1,3578,X8,519,6035,_wk,PV,2504,991]⟩,⟨[AX3,KS,_rZ,XA,ME,Ol,WM,NH,ZL,Me],[1,9613,2504,2504,X8,6035,3023,_wk,PV,991]⟩,⟨[AX3,KS,_rZ,tS,ME,Ol,lM,_rE,NH,ZL],[1,vV,VN,VN,X8,Qx,_wC,2973,_wk,PV]⟩,⟨[AX3,KS,_rU,ME,Ol,lM,_rE,NH,ZL],[1,vV,VN,X8,Qx,_wC,2973,_wk,PV]⟩,⟨[AX3,_rZ,XA,ME,Rj,Qi,Ss,Nf,UF,Me],[1,5004,5004,X8,4341,763,PV,_wk,387,2309]⟩,⟨[AX3,_rH,KS,_rZ,Nw,tS,ME,XV,Qi,BAE,Ss],[1,9998,13577,1,_wk,1,X8,2973,Qx,2967,PV]⟩,⟨[AX3,Adn,KS,_rZ,Nw,tS,ME,XV,Qi,Ss,Nf],[1,4064,13577,1,2032,1,X8,2973,Qx,PV,2967]⟩,⟨[AX3,_rH,KS,_rZ,Nw,tS,ME,XV,Qi,_rE,Ss],[1,9998,16544,1,_wk,1,X8,6,Qx,2967,PV]⟩]
private theorem I4r:FQ.AXm 0 FNe=true:=by decide+kernel
private theorem ArQ (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx FNe i).rs:=FQ.AYZ e 0 FNe I4r i
private abbrev FNf:List FQ.C:=[⟨[Wy,_rZ,tS,XV,Qi,BSY],[1,1,1,1,1,1]⟩,⟨[AX3,_r3,QH,ME,Rj,Qi,Ss,TJ,Me],[7,34993,33093,_wJ,28839,3793,_wu,1935,vV]⟩,⟨[AX3,_rH,_rR,KS,Nw,QH,ME,Qi,Ss,Nf],[1,4064,2973,vV,2032,2972,X8,Qx,PV,2967]⟩,⟨[AX3,KS,_rZ,XA,ME,WM,Qi,Ss,Nf,Me],[1,9613,5004,5004,X8,3023,6035,PV,_wk,991]⟩,⟨[AX3,_r3,KS,QH,ME,Qi,Ss,TJ,Me],[1,_wk,9613,1981,X8,6035,PV,3023,991]⟩,⟨[AX3,KS,_rZ,XA,ME,Ol,NH,Ss,TJ,UF],[1,13577,2972,2972,X8,Qx,_wk,PV,2032,2973]⟩,⟨[AX3,KS,_rZ,tS,ME,XV,WE,NH,Ss,TJ],[1,3578,1,1,X8,2973,Qx,_wk,PV,2032]⟩,⟨[AX3,KS,_rZ,tS,ME,Ol,lM,_rE,NH,Ss],[1,vV,1,1,X8,Qx,_wC,2973,_wk,PV]⟩,⟨[AX3,KS,ME,XV,WE,NH,Ss,TJ,Me],[2,7156,4998,5943,19994,9998,_ws,4065,1]⟩,⟨[AX3,KS,_rU,ME,Ol,lM,_rE,NH,Ss],[1,vV,1,X8,Qx,_wC,2973,_wk,PV]⟩,⟨[AX3,_r3,_rZ,XA,ME,Rj,Qi,PG,UF,Me],[1,_wk,4,4,X8,4341,763,PV,387,2309]⟩,⟨[EcX,Wy,_rZ,lE,XA,Rj,Qi,Nf,UF],[2,1,1,1,1,1,1,1,1]⟩,⟨[AX3,BPX,_rZ,Nw,XA,ZL,ME,Rj,Qi,Nf,Me],[7,3870,15593,1935,15593,_wu,_wJ,28839,3793,33058,vV]⟩,⟨[AX3,RY,_rZ,AtS,ME,Rj,Qi,Nf,UF,Me],[1,PV,5012,2504,X8,4341,763,_wk,387,2309]⟩,⟨[_rZ,XA,Czi],[4,1,1]⟩,⟨[_rZ,XA,tS],[2,1,1]⟩,⟨[AWM,BPX,BT2,Wy,Abm,Nw,BZI,Qi,Me],[1,2,3,7,1,1,1,3,1]⟩,⟨[AX3,BPX,_rR,KS,Nw,ME,Rj,Qi,PG,Nf],[1,8,_wo,vV,4,X8,2028,Qx,PV,4995]⟩,⟨[AX3,KS,_rZ,tS,ME,XV,Qi,PG,Nf,TJ],[1,13577,_wo,_wo,X8,2973,Qx,PV,_wk,2032]⟩,⟨[AX3,_r3,_rU,ME,Rj,Qi,PG,TJ,Me],[7,34993,1907,_wJ,28839,3793,_wu,1935,vV]⟩,⟨[AX3,_rH,_rR,KS,Nw,ME,Rj,Qi,PG,Nf],[1,8,_wo,vV,4,X8,2028,Qx,PV,4995]⟩,⟨[AX3,_rS,_rZ,XA,ME,Rj,NH,PG,UF,Me],[4,3815,16,16,9996,18127,19996,_wG,22,Qx]⟩,⟨[AX3,vJ,_rZ,XA,ME,Ol,Rj,NH,PG,UF],[1,11545,4,4,X8,Qx,2032,_wk,PV,_wC]⟩,⟨[AX3,KS,_rZ,tS,ME,Ol,XV,NH,PG,TJ],[1,13577,_wo,_wo,X8,Qx,2973,_wk,PV,2032]⟩,⟨[AX3,_rU,ME,Rj,WE,NH,PG,TJ,Me],[3,1901,_wp,10734,3793,_wq,_wj,1913,6551]⟩,⟨[AX3,_rU,ME,Ol,Rj,lM,NH,PG,Me],[7,1907,_wJ,3793,28839,1935,34993,_wu,vV]⟩,⟨[AX3,_r3,KS,_rZ,XA,ME,WM,Qi,PG,Me],[1,_wk,9613,4,4,X8,3023,6035,PV,991]⟩,⟨[EcX,_rZ,lE,XA,WM,Nf],[2,1,1,1,1,1]⟩,⟨[AX3,BPX,KS,Nw,ZL,ME,WM,Qi,Nf,Me],[1,5008,9613,2504,PV,X8,519,6035,2495,991]⟩,⟨[AX3,KS,RY,_rZ,AtS,ME,WM,Qi,Nf,Me],[1,9613,PV,5012,2504,X8,3023,6035,_wk,991]⟩,⟨[AX3,BPX,_rR,KS,RY,Abm,Nw,ME,Qi,PG,Nf],[1,4064,2973,vV,2028,2028,2032,X8,Qx,472,2967]⟩,⟨[AX3,_r3,KS,ME,WM,Qi,PG,TJ,Me],[1,_wk,9613,X8,3019,6035,PV,4,991]⟩]
private theorem I4s:FQ.AXm 0 FNf=true:=by decide+kernel
private theorem Avl (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx FNf i).rs:=FQ.AYZ e 0 FNf I4s i
private abbrev FNg:List FQ.C:=[⟨[AX3,_rH,_rR,KS,Nw,_rU,ME,Qi,PG,Nf],[1,4064,2973,vV,2032,2028,X8,Qx,PV,2967]⟩,⟨[AX3,KS,ME,WM,WE,NH,PG,TJ,Me],[1,3578,X8,3019,6035,_wk,PV,4,991]⟩,⟨[AX3,KS,_rZ,XA,ME,WM,WE,NH,PG,Me],[1,3578,4,4,X8,3023,6035,_wk,PV,991]⟩,⟨[AX3,_rS,_rZ,XA,ME,WM,Rj,NH,PG,Me],[4,3793,16,16,9996,22,18105,19996,_wG,Qx]⟩,⟨[AX3,AVN,KS,_rZ,XA,ME,_rE,_r6,NH,PG],[1,Qx,6551,4,4,X8,2973,_wC,_wk,PV]⟩,⟨[(_t UC (_k 33)),_rZ,lE,XA,_r6,NH],[2,1,1,1,1,1]⟩,⟨[AX3,Cd6,KS,Nw,ZL,ME,Ol,_r6,NH,Me],[1,5008,9613,2504,PV,X8,6035,519,2495,991]⟩,⟨[AX3,KS,RY,_rZ,AtS,ME,Ol,_r6,NH,Me],[1,9613,PV,5012,2504,X8,6035,3023,_wk,991]⟩,⟨[AX3,Cd6,KS,RY,Abm,Nw,BZI,ME,Ol,NH,Me],[1,6046,9613,PV,3019,3023,519,X8,6035,1976,991]⟩,⟨[AX3,vJ,_rZ,XA,ME,Ol,WM,_rE,NH,PG],[1,vV,4,4,X8,Qx,_wC,2973,_wk,PV]⟩,⟨[AX3,KS,_rZ,tS,ME,Ol,lM,_rE,NH,PG],[1,vV,_wo,_wo,X8,Qx,_wC,2973,_wk,PV]⟩,⟨[AX3,KS,_rU,ME,Ol,lM,_rE,NH,PG],[1,vV,_wo,X8,Qx,_wC,2973,_wk,PV]⟩,⟨[BGL,KS,RY,_rZ,Tt,Ol,Z8,BNp,UF,Me],[1,9659,PV,2548,631,6081,2030,626,1557,472]⟩,⟨[BGL,KS,RY,_rZ,Tt,Ol,Z8,AUj,AWL,Me],[2,11533,_ws,7536,1567,5934,4060,3451,1557,VN]⟩,⟨[BGL,KS,_rZ,Tt,Z8,_rO,_rV,WE,TJ,Me],[1,1078,8,1,2030,519,PV,4005,523,991]⟩,⟨[BGL,AVN,KS,_rZ,Tt,Z8,_rO,_rV,lM,Me],[1,4005,1078,8,1,2030,519,PV,523,991]⟩,⟨[BGL,BCz,BQ1,KS,_rZ,lE,Tt,Ol,Z8,Af2,_rV],[1,2973,936,12488,8,468,1,8437,1562,472,PV]⟩,⟨[BGL,Byt,(_t N9 (_k 1)),KS,_rZ,Nw,Tt,Ol,Z8,_rO,(_l (_s QX SQ) (_m 64 N9)),Me],[1,6046,160000,4560,8,3023,1,982,5053,519,PV,991]⟩,⟨[BGL,(_l (_k 1) N9),KS,_rZ,Tt,Ol,Z8,_rO,_rV,(_l (_m 64 N9) (_s QX SQ)),Me],[1,33472,4560,8,1,4005,2030,519,3023,523,991]⟩,⟨[BGL,vJ,_rZ,Tt,Ol,Z8,_rO,_rV,lM,Me],[1,5083,8,1,4005,2030,519,PV,523,991]⟩,⟨[BGL,KS,_rG,_rZ,Tt,Z8,Yo,_rM,ZL,Nf,Me],[6,13346,8122,_wG,1250,16178,8122,3451,_wK,3998,7503]⟩,⟨[BGL,(_t NL (_k 5)),KS,_rG,RY,_rZ,Tt,Ol,Z8,Yo,Gj9,Me],[5,441728,16754,9069,_wr,32644,5643,7933,10150,9069,3451,7978]⟩,⟨[(_t Pe (_k 11)),(_l (_k 5) NL),(_l (_a (_s OK OX) OB) (_m 64 Pe)),(_l (_m 128 NL) (_s (_a (_s OK OX) OB) (_k 64)))],[64,128,1,1]⟩,⟨[_rS,(_t UC (_k 171)),_rG,_rZ,lE,Tt,Yo,_rQ,Nf],[5,18,5,48,9,6,5,1,7]⟩,⟨[BGL,DqP,(_l (_k 171) UC),DqQ,KS,RY,Abm,Nw,DHE,C8a,Z8,_rQ,WE],[5,800320,26266,12486144,17890,_wr,_wr,13133,12505,24387,29229,2973,20766]⟩,⟨[BGL,ELM,KS,_rG,RY,Abm,D5C,Z8,Yo,_rM,WE,Me],[6,640000,13346,8122,_wK,_wK,1250,12180,8122,3451,3998,7503]⟩,⟨[BGL,DqP,(_l (_k 171) UC),DqQ,KS,RY,Abm,Nw,DHE,C8a,Z8,BPV,BPW,_rP],[1,160064,15956,4323840,6551,PV,PV,7978,VN,8445,Qx,2973,2973,9]⟩,⟨[BGL,ELM,KS,RY,Abm,D5C,Ol,Z8,Yo,_rM,Af0,Me],[6,640000,17344,_wK,_wK,1250,3998,12180,8122,3451,8122,7503]⟩,⟨[BGL,DqP,vJ,DqQ,RY,Abm,DHE,C8a,Z8,_rM,_rQ,_rP],[6,960384,21468,9604096,_wK,_wK,15006,18758,7462,13133,941,6600]⟩,⟨[BGL,vJ,ELM,_rG,RY,Abm,D5C,Ol,Z8,Yo,_rM,Me],[6,17344,640000,8122,_wK,_wK,1250,3998,12180,8122,3451,7503]⟩,⟨[AYo,_rH,KS,Nw,ME,XV,Rj,Qi,ZL,Me,Oi],[2,39996,25061,19998,19998,10,6407,11466,20000,2133,2270]⟩,⟨[AYo,_rZ,XA,ME,Ol,Rj,NH,ZL,UF,Me,Oi],[5,50020,50020,49995,18539,68544,49995,50000,44957,7864,5675]⟩]
private theorem I4t:FQ.AXm 0 FNg=true:=by decide+kernel
private theorem AyM (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx FNg i).rs:=FQ.AYZ e 0 FNg I4t i
private abbrev FNh:List FQ.C:=[⟨[AYo,_rZ,tS,ME,Ol,XV,NH,ZL,TJ,_rW,Oi],[43,251719,251719,_wR,_wR,240043,_wR,430000,441848,20000,28805]⟩,⟨[AYo,KS,QH,ME,Rj,NH,ZL,TJ,Me,Oi],[4,10011,11466,39996,29993,39996,ZX,28550,Qx,4540]⟩,⟨[AYo,_rH,KS,Nw,ME,WM,Qi,ZL,TJ,Me,Oi],[3,59994,59996,_wV,_wV,6397,29993,30000,15,1,3405]⟩,⟨[AYo,KS,ME,WM,WE,NH,ZL,TJ,Me,Oi],[3,30003,_wV,6397,29993,_wV,30000,30012,1,3405]⟩,⟨[AYo,KS,ME,Ol,WM,lM,NH,ZL,Me,Oi],[3,59996,_wV,29993,6397,30012,_wV,30000,1,3405]⟩,⟨[AYo,_rZ,XA,ME,Qi,Ss,Nf,TJ,UF,_rW,Oi],[43,418324,418324,_wR,_wR,430000,_wR,441848,240043,20000,28805]⟩,⟨[AYo,_rH,Wy,_rZ,Nw,tS,ME,XV,Qi,Ss,Nf,_rW],[1,15192,28805,1213,7596,1213,Qx,13621,38804,_wG,2403,1135]⟩,⟨[AYo,_rH,KS,Nw,QH,ME,Qi,Ss,TJ,Me,Oi],[3,59994,59996,_wV,23603,_wV,29993,30000,6412,1,3405]⟩,⟨[AYo,_rZ,XA,ME,Ol,NH,Ss,TJ,UF,_rW,Oi],[43,418324,418324,_wR,_wR,_wR,430000,441848,240043,20000,28805]⟩,⟨[AYo,Wy,_rZ,tS,ME,Ol,XV,NH,Ss,TJ,_rW],[1,28805,1213,1213,Qx,38804,13621,Qx,_wG,7596,1135]⟩,⟨[AYo,KS,QH,ME,XV,WE,NH,Ss,TJ,Oi],[1,10001,7867,Qx,1,Qx,Qx,_wG,12136,1135]⟩,⟨[AYo,KS,QH,ME,Ol,lM,_rE,NH,Ss,Oi],[1,20001,7867,Qx,Qx,12137,1,Qx,_wG,1135]⟩,⟨[AYo,BPX,KS,RY,Abm,Nw,ME,Rj,Qi,PG,Me,Oi],[1,19998,12518,9995,9995,Qx,Qx,3206,5723,5,1069,1135]⟩,⟨[AYo,_rZ,tS,ME,XV,Qi,PG,Nf,TJ,_rW,Oi],[43,681719,681719,_wR,240043,_wR,430000,_wR,441848,20000,28805]⟩,⟨[AYo,_rH,KS,Nw,_rU,ME,Rj,Qi,PG,Me,Oi],[1,19998,12518,Qx,9995,Qx,3206,5723,_wG,1069,1135]⟩,⟨[EcX,Wy,_rZ,lE,XA,Ol,Rj,NH,UF],[2,1,1,1,1,1,1,1,1]⟩,⟨[AYo,BPX,RY,Abm,Nw,ME,Rj,NH,PG,UF,Me,Oi],[4,37078,18523,18523,18539,39996,40004,21457,21477,10011,Qx,4540]⟩,⟨[AYo,_rZ,tS,ME,Ol,XV,NH,PG,TJ,_rW,Oi],[43,681719,681719,_wR,_wR,240043,_wR,430000,441848,20000,28805]⟩,⟨[AYo,_rU,ME,Rj,NH,PG,TJ,UF,Me,Oi],[4,18523,39996,40004,39996,ZX,18539,10011,Qx,4540]⟩,⟨[AYo,BPX,KS,RY,Abm,Nw,ME,WM,Qi,PG,Me,Oi],[3,59994,59996,29985,29985,_wV,_wV,6412,29993,15,1,3405]⟩,⟨[AYo,_rH,KS,Nw,_rU,ME,WM,Qi,PG,Me,Oi],[3,59994,59996,_wV,29985,_wV,6412,29993,30000,1,3405]⟩,⟨[AYo,KS,ME,WM,WE,NH,PG,TJ,Me,Oi],[3,30003,_wV,36397,29993,_wV,30000,12,1,3405]⟩,⟨[AYo,KS,_rZ,XA,ME,WM,WE,NH,PG,Me,Oi],[3,30003,12,12,_wV,36409,29993,_wV,30000,1,3405]⟩,⟨[AYo,KS,_rZ,XA,ME,WM,Rj,NH,PG,Me,Oi],[4,10011,16,16,39996,28550,29993,39996,ZX,Qx,4540]⟩,⟨[AYo,KS,_rZ,XA,ME,Ol,_r6,NH,PG,Me,Oi],[3,59996,12,12,_wV,29993,36409,_wV,30000,1,3405]⟩,⟨[AYo,_rZ,tS,ME,Ol,lM,_rE,NH,PG,_rW,Oi],[31,536131,536131,309969,309969,536255,240043,309969,310000,20001,15184]⟩,⟨[AYo,KS,_rU,ME,Ol,lM,_rE,NH,PG,Oi],[1,20001,12133,Qx,Qx,12137,1,Qx,_wG,1135]⟩,⟨[BgA,Wy,RY,_rZ,Tt,Ol,BNp,_rP,UF,_rW,Oi],[1,2919,_wG,10048,2506,12918,VN,2,6397,533,602]⟩,⟨[BgA,RY,_rZ,Tt,Ol,Z8,AUj,AWL,Me,_rW,Oi],[118,1180000,1844104,378013,275186,236,803049,377423,226115,25067,108863]⟩,⟨[BgA,KS,_rZ,Tt,Z8,_rO,_rV,WE,TJ,Me,Oi],[3,3,24,3,6,6397,30000,29987,6409,1,3405]⟩,⟨[BgA,AVN,KS,_rZ,Tt,Z8,_rO,_rV,lM,Me,Oi],[3,29987,3,24,3,6,6397,30000,6409,1,3405]⟩,⟨[BgA,Ap0,Adn,BCz,(_t N9 (_k 1)),KS,_rZ,Nw,Tt,Z8,_rO,(_l (_s QX SQ) (_m 64 N9)),Oi],[1,2139,24272,1,640000,_wM,8,12136,1,12138,2132,_wG,1135]⟩]
private theorem I4u:FQ.AXm 0 FNh=true:=by decide+kernel
private theorem A2V (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx FNh i).rs:=FQ.AYZ e 0 FNh I4u i
private abbrev FNi:List FQ.C:=[⟨[BgA,(_l (_k 1) N9),KS,_rZ,Tt,Ol,Z8,_rO,_rV,(_l (_m 64 N9) (_s QX SQ)),Me,Oi],[3,410176,23581,24,3,29987,6,6397,36409,6409,1,3405]⟩,⟨[BgA,vJ,_rZ,Tt,Ol,Z8,_rO,_rV,lM,Me,Oi],[3,29990,24,3,29987,6,6397,30000,6409,1,3405]⟩,⟨[BgA,KS,_rG,_rZ,Tt,Z8,Yo,_rM,_rQ,ZL,Me,Oi],[10,38654,61356,74800,9350,6706,61356,12656,3343,100000,10665,11350]⟩,⟨[BgA,(_t NL (_k 5)),KS,_rG,RY,_rZ,Tt,Ol,Z8,Yo,Gj9,Me,Oi],[5,1742208,15029,36409,50000,132584,22823,1433,10,36409,13611,12138,5675]⟩,⟨[BgA,DqP,(_t UC (_k 171)),Wy,_rG,RY,Abm,lE,DHE,Ol,Yo,_rM,Nf,_rW],[2,1435264,84094,216573,Qx,20000,20000,42047,22426,87607,Qx,37241,42043,2270]⟩,⟨[BgA,DqP,(_l (_k 171) UC),DqQ,Wy,RY,Abm,Nw,DHE,C8a,Ol,_rQ,_rP,_rW],[5,3588160,103202,53493248,144025,50000,50000,51601,56065,104479,194020,13621,78853,5675]⟩,⟨[BgA,ELM,KS,_rG,RY,Abm,D5C,Yo,_rM,_rQ,_rP,Me,Oi],[12,5744640,47726,72286,120000,120000,11220,72286,17199,3341,6706,12798,13620]⟩,⟨[AlV,_rH,KS,Wy,Nw,ME,Rj,ZL,TJ,UF,Oi],[1,19994,7870,2,9997,9997,2132,Qx,14,2135,1136]⟩,⟨[AlV,Wy,ME,XV,Rj,NH,ZL,TJ,UF,Oi],[1,2,9997,7870,_wM,9997,Qx,2141,2135,1136]⟩,⟨[AlV,_rH,KS,Wy,Nw,ME,WM,ZL,TJ,UF,Oi],[1,19994,_wM,2,9997,9997,2132,Qx,14,3,1136]⟩,⟨[AlV,KS,Wy,ME,XV,WM,NH,ZL,TJ,Oi],[1,_wM,2,9997,3,2135,9997,Qx,10008,1136]⟩,⟨[AlV,Wy,_rZ,XA,ME,Ss,Nf,TJ,UF,_rW,Oi],[43,86,378289,378289,429871,_wR,429871,482141,120153,_wM,38846]⟩,⟨[AlV,_rH,Wy,_rZ,Nw,tS,ME,XV,Qi,Ss,Nf,_rW],[1,15198,38848,1224,7599,1224,9997,13635,38846,Qx,2398,1136]⟩,⟨[AlV,_rH,KS,Wy,Nw,QH,ME,XV,Ss,TJ,Oi],[1,19994,_wM,2,9997,7864,9997,3,Qx,2146,1136]⟩,⟨[AlV,Wy,_rZ,XA,ME,NH,Ss,TJ,UF,_rW,Oi],[43,86,378289,378289,429871,429871,_wR,482141,120153,_wM,38846]⟩,⟨[AlV,Wy,_rZ,tS,ME,Ol,XV,NH,Ss,TJ,_rW],[1,38848,1224,1224,9997,38846,13635,9997,Qx,7599,1136]⟩,⟨[AlV,KS,Wy,QH,ME,XV,NH,Ss,TJ,Oi],[1,_wM,2,7864,9997,3,9997,Qx,12143,1136]⟩,⟨[AlV,BPX,KS,Wy,RY,Abm,Nw,ME,Rj,PG,UF,Oi],[1,19994,7856,2,9985,9985,9997,9997,2146,14,2149,1136]⟩,⟨[AlV,Wy,_rZ,tS,ME,XV,PG,Nf,TJ,_rW,Oi],[43,86,601778,601778,429871,120153,_wR,429871,482141,_wM,38846]⟩,⟨[AlV,_rH,KS,Wy,Nw,_rU,ME,Rj,PG,UF,Oi],[1,19994,7856,2,9997,9985,9997,2146,Qx,2149,1136]⟩,⟨[AlV,BPX,Wy,RY,Abm,Nw,ME,Rj,NH,PG,UF,Oi],[1,4282,2,2129,2129,2141,9997,_wM,7856,7870,10005,1136]⟩,⟨[AlV,Wy,_rZ,tS,ME,XV,NH,PG,TJ,_rW,Oi],[43,86,601778,601778,429871,120153,429871,_wR,482141,_wM,38846]⟩,⟨[AlV,Wy,_rU,ME,Rj,NH,PG,TJ,UF,Oi],[1,2,2129,9997,_wM,9997,Qx,2141,10005,1136]⟩,⟨[AlV,BPX,KS,Wy,RY,Abm,Nw,ME,WM,PG,UF,Oi],[1,19994,_wM,2,9985,9985,9997,9997,2146,14,3,1136]⟩,⟨[AlV,_rH,KS,Wy,Nw,_rU,ME,WM,PG,UF,Oi],[1,19994,_wM,2,9997,9985,9997,2146,Qx,3,1136]⟩,⟨[AlV,KS,Wy,ME,XV,WM,NH,PG,TJ,Oi],[1,_wM,2,9997,3,12134,9997,Qx,9,1136]⟩,⟨[C8Y,Wy,RY,_rZ,Tt,Ol,BNp,_rP,UF,_rW,Oi],[4,51676,39996,40540,10067,51668,10011,12,25596,2132,2412]⟩,⟨[C8Y,KS,Wy,RY,_rZ,Tt,AUj,AWL,_rP,Me,Oi],[2,13605,8544,19998,31418,6427,13623,6399,6,2135,2272]⟩,⟨[C8Y,KS,Wy,_rZ,Tt,_rO,_rV,_rP,TJ,UF,Oi],[1,3,2,16,2,2132,Qx,3,2144,3,1136]⟩,⟨[C8Y,KS,Wy,_rG,_rZ,Tt,Yo,_rQ,ZL,_rP,Me,Oi],[6,18110,25632,41902,45264,5658,41902,4541,59994,9100,6405,6816]⟩,⟨[C8Y,(_t NL (_k 5)),KS,Wy,_rG,RY,_rZ,Tt,Yo,Gj9,_rP,Me,Oi],[5,1743744,13578,48606,36432,49995,133037,22879,36432,13623,15,12149,5680]⟩,⟨[C8Y,DqP,DqQ,Wy,RY,Abm,DHE,C8a,Ol,_rM,_rQ,_rP,_rW],[1,718272,7178752,73268,Qx,Qx,11223,14021,38846,8605,1006,2015,1136]⟩]
private theorem I4v:FQ.AXm 0 FNi=true:=by decide+kernel
private theorem Axi (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx FNi i).rs:=FQ.AYZ e 0 FNi I4v i
private abbrev FNj:List FQ.C:=[⟨[C8Y,ELM,KS,Wy,_rG,RY,Abm,D5C,Yo,_rQ,_rP,Me,Oi],[6,2896896,18110,25632,41902,59994,59994,5658,41902,4541,9100,6405,6816]⟩,⟨[AcO,KS,yX,XA,ME,Rj,ZL,Nf,UF,Me,Oi],[1,2880,4483,4483,4469,7122,_wA,4574,2064,1687,909]⟩,⟨[AcO,yX,tS,ME,XV,Qi,ZL,Nf,TJ,_rW,Oi],[43,175065,175065,192167,201129,290164,192253,196682,166705,16750,22337]⟩,⟨[AcO,_rH,KS,Nw,_rU,ME,Rj,Qi,ZL,Me,Oi],[1,9148,13729,4574,91,4469,1293,5020,_wA,432,909]⟩,⟨[AcO,KS,yX,XA,ME,Rj,NH,ZL,UF,Me,Oi],[1,2880,4483,4483,4469,7122,4574,_wA,2064,1687,909]⟩,⟨[AcO,yX,tS,ME,Ol,XV,NH,ZL,TJ,_rW,Oi],[43,175065,175065,192167,290164,201129,196682,192253,166705,16750,22337]⟩,⟨[AcO,KS,QH,ME,Rj,NH,ZL,TJ,Me,Oi],[1,4944,2419,4469,5058,4574,_wA,2064,1687,909]⟩,⟨[AcO,KS,yX,XA,ME,Rj,Ss,Nf,UF,Me,Oi],[1,2880,8954,8954,4469,7122,_wA,4574,2064,1687,909]⟩,⟨[AcO,_rH,Wy,yX,Nw,tS,ME,XV,Qi,Ss,Nf,_rW],[1,3598,22337,3756,1799,3756,4469,10911,29085,_wA,2775,909]⟩,⟨[AcO,_rH,KS,Nw,QH,ME,Rj,Qi,Ss,Me,Oi],[1,9148,13729,4574,4380,4469,1293,5020,_wA,432,909]⟩,⟨[AcO,KS,yX,XA,ME,Rj,NH,Ss,UF,Me,Oi],[1,2880,8954,8954,4469,7122,4574,_wA,2064,1687,909]⟩,⟨[AcO,Wy,yX,tS,ME,Ol,XV,NH,Ss,TJ,_rW],[1,22337,3756,3756,4469,29085,10911,4574,_wA,1799,909]⟩,⟨[AcO,KS,QH,ME,XV,Rj,NH,Ss,Me,Oi],[1,2880,6890,4469,2064,7122,4574,_wA,1687,909]⟩,⟨[AcO,AX4,KS,RY,BGM,Nw,ME,Rj,Qi,Nf,Me,Oi],[2,17932,26821,8942,8942,8966,8938,2859,9676,182,955,1818]⟩,⟨[AcO,yX,tS,ME,XV,Qi,PG,Nf,TJ,_rW,Oi],[43,367318,367318,192167,201129,290164,192253,196682,166705,16750,22337]⟩,⟨[AcO,_rH,KS,Nw,_rU,ME,Rj,Qi,PG,Me,Oi],[1,9148,13729,4574,4562,4469,1293,5020,_wA,432,909]⟩,⟨[AcO,KS,ME,XV,Rj,NH,PG,UF,Me,Oi],[1,2880,4469,12,7122,4574,_wA,2052,1687,909]⟩,⟨[AcO,_rH,KS,Nw,ME,Qi,Ss,ZL,TJ,Me,Oi],[1,9148,16746,4574,4469,6744,953,3518,862,1,909]⟩,⟨[AcO,yX,XA,ME,WM,Qi,Ss,Nf,Me,_rW,Oi],[59,528286,528286,263671,320724,129960,263789,269866,67043,16746,36885]⟩,⟨[AcO,_rH,KS,Nw,QH,ME,Qi,Ss,TJ,Me,Oi],[1,9148,16746,4574,3518,4469,6744,_wA,862,1,909]⟩,⟨[AcO,KS,ME,WE,NH,Ss,ZL,TJ,Me,Oi],[1,_wM,4469,6744,4574,953,3518,5436,1,909]⟩,⟨[AcO,KS,ME,Ol,lM,_rE,NH,Ss,ZL,Oi],[1,16753,4469,6748,5438,3,4574,955,3516,909]⟩,⟨[AcO,yX,XA,ME,Ol,WM,NH,Ss,Me,_rW,Oi],[59,528286,528286,263671,129960,320724,269866,263789,67043,16746,36885]⟩,⟨[AcO,KS,QH,ME,XV,WE,NH,Ss,TJ,Oi],[1,_wM,3516,4469,3,6748,4574,_wA,5435,909]⟩,⟨[AcO,KS,QH,ME,Ol,lM,_rE,NH,Ss,Oi],[1,16753,3516,4469,6748,5438,3,4574,_wA,909]⟩,⟨[AcO,KS,yX,XA,ME,WM,Qi,ZL,Nf,Me,Oi],[1,16746,4483,4483,4469,5436,6744,_wA,4574,1,909]⟩,⟨[AcO,_rH,KS,Nw,_rU,ME,WM,Qi,ZL,Me,Oi],[1,9148,16746,4574,91,4469,862,6744,_wA,1,909]⟩,⟨[AcO,AX4,KS,RY,BGM,Nw,ME,WM,Qi,Nf,Me,Oi],[1,8966,16746,_wA,_wA,4483,4469,953,6744,91,1,909]⟩,⟨[AcO,_rH,KS,Nw,_rU,ME,WM,Qi,PG,Me,Oi],[1,9148,16746,4574,4562,4469,862,6744,_wA,1,909]⟩,⟨[AcO,KS,ME,WM,WE,NH,PG,TJ,Me,Oi],[1,_wM,4469,5424,6744,4574,_wA,12,1,909]⟩,⟨[AcO,KS,ME,Ol,WM,lM,NH,ZL,Me,Oi],[1,16746,4469,6744,953,4483,4574,_wA,1,909]⟩,⟨[AcO,KS,yX,XA,ME,WM,WE,NH,PG,Me,Oi],[1,_wM,12,12,4469,5436,6744,4574,_wA,1,909]⟩]
private theorem I4w:FQ.AXm 0 FNj=true:=by decide+kernel
private theorem A05 (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx FNj i).rs:=FQ.AYZ e 0 FNj I4w i
private abbrev FNk:List FQ.C:=[⟨[AcO,KS,yX,XA,ME,Rj,NH,PG,UF,Me,Oi],[1,2880,12,12,4469,7122,4574,_wA,2064,1687,909]⟩,⟨[AcO,AVN,KS,yX,XA,ME,_rE,_r6,NH,PG,Oi],[1,6748,10005,12,12,4469,3,5438,4574,_wA,909]⟩,⟨[AcO,B98,KS,RY,BGM,Nw,ME,Ol,_r6,NH,Me,Oi],[1,8966,16746,_wA,_wA,4483,4469,6744,953,91,1,909]⟩,⟨[AcO,yX,tS,ME,Ol,lM,_rE,NH,PG,_rW,Oi],[31,302230,302230,138539,209188,302602,201129,141794,138601,16753,11426]⟩,⟨[AcO,KS,_rU,ME,Ol,lM,_rE,NH,PG,Oi],[1,16753,5426,4469,6748,5438,3,4574,_wA,909]⟩,⟨[BPY,RY,yX,Tt,Ol,Z8,BNp,UF,Me,_rW,Oi],[236,1055156,1087252,267801,242232,1280536,264497,674724,17440,60528,153996]⟩,⟨[BPY,KS,RY,yX,Tt,Z8,AUj,AWL,_rP,Me,Oi],[2,17145,8942,14154,2887,9676,6107,2859,1176,955,1818]⟩,⟨[BPY,KS,yX,Tt,Z8,_rO,_rV,WE,TJ,Me,Oi],[1,5531,16,2,5426,953,_wA,1318,965,1,909]⟩,⟨[BPY,KS,yX,Tt,Z8,_rO,_rV,lM,Nf,Me,Oi],[1,5531,16,2,6744,953,_wA,965,1318,1,909]⟩,⟨[BPY,KS,_rG,yX,Tt,Z8,Yo,_rM,ZL,_rP,Me,Oi],[6,45328,14684,20432,2554,4600,14684,6107,26826,27956,2865,5454]⟩,⟨[BPY,(_t Po (_k 5)),KS,_rG,RY,yX,Tt,Z8,Yo,(_l (_s (_a (_s OK OX) OB) (_k 16)) (_m 32 Po)),_rP,Me,Oi],[5,195424,33702,16308,22355,59813,10271,11976,16308,6107,15154,5441,4545]⟩,⟨[(_t N4 (_k 11)),(_l (_k 5) Po),ELT,(_l (_m 32 Po) (_s (_a (_s OK OX) OB) (_k 16)))],[16,32,1,1]⟩,⟨[BPY,(_t N4 (_k 11)),vJ,_rG,RY,yX,ELT,Tt,Z8,Yo,_rP,Me,Oi],[5,97712,33702,16308,22355,59813,6107,10271,11976,16308,15154,5441,4545]⟩,⟨[BPY,(_l (_k 11) N4),(_t UC (_k 43)),Wy,_rG,RY,yX,lE,BnG,Tt,Yo,_rM,Nf,Oi],[1,15280,49148,33272,_wM,_wA,119809,24574,955,15535,_wM,10005,19148,909]⟩,⟨[(_l (_k 11) N4),D5D,_rS,(_t OK (_k 91)),DHA,Nw,BnG,DHB,_rQ,_rP],[80,2,5,5,512,1,5,4,1,3]⟩,⟨[BPY,_rS,(_t OK (_k 91)),DHC,Wy,_rG,RY,BGM,DRp,Yo,_rP,Me,Oi],[1,588,6107,575616,7376,4483,_wA,_wA,4497,4483,5426,3531,909]⟩,⟨[BPY,D5D,_rS,(_l (_k 91) OK),(_t N4 (_k 12)),DHA,RY,BGM,Nw,ELT,DHB,Z8,_rP,_rW],[1,3598,18174,10911,42944,572032,_wA,_wA,1799,2684,4469,6748,477,909]⟩,⟨[BPY,(_t N4 (_k 12)),DHC,KS,_rG,RY,BGM,ELT,DRp,Z8,Yo,_rP,Me,Oi],[5,97712,1314688,33702,16308,22355,22355,6107,10271,11976,16308,15154,5441,4545]⟩,⟨[BPY,_rS,(_l (_k 12) N4),DHA,Wy,RY,BGM,BnG,DHB,_rM,_rQ,_rP,_rW],[3,87255,394896,4048768,19568,13413,13413,24681,31631,9953,4556,25390,2727]⟩,⟨[BPY,DHC,KS,_rG,RY,BGM,DRp,Z8,Yo,_rM,_rP,Me,Oi],[6,326912,45328,14684,26826,26826,2554,4600,14684,6107,27956,2865,5454]⟩,⟨[BPY,(_l (_k 11) N4),D5D,vJ,DHA,RY,BGM,Nw,BnG,DHB,Z8,_rQ,_rP,Oi],[5,76400,54356,50010,2861696,22355,22355,27178,4775,22357,33740,3,20574,4545]⟩,⟨[BPY,vJ,DHC,_rG,RY,BGM,DRp,Z8,Yo,_rM,_rP,Me,Oi],[6,45328,326912,14684,26826,26826,2554,4600,14684,6107,27956,2865,5454]⟩,⟨[Aae,KS,qW,XA,ME,Rj,_rP,ZL,UF,Me,Oi],[1,759957,160525,160525,_wS,240045,2700,_wO,108027,44007,_wL]⟩,⟨[Aae,qW,tS,ME,Ol,XV,_rP,ZL,TJ,_rW,Oi],[43,10935428,10935428,6901930,7569204,14112489,116100,6902059,3725514,1176030,257332]⟩,⟨[Aae,KS,QH,ME,Rj,_rP,ZL,TJ,Me,Oi],[1,867984,52498,_wS,132018,2700,_wO,108027,44007,_wL]⟩,⟨[Aae,KS,qW,XA,ME,Rj,Ss,_rP,UF,Me,Oi],[1,759957,321038,321038,_wS,240045,_wO,2700,108027,44007,_wL]⟩,⟨[Aae,_rS,qW,tS,ME,XV,WE,Ss,_rP,TJ,_rW],[1,433360,141675,141675,_wS,400011,176028,_wO,2700,62702,_wL]⟩,⟨[Aae,vJ,RY,ASC,ME,XV,WE,Ss,_rP,TJ,Oi],[1,1000002,124997,124997,_wS,3,176028,35516,2700,196038,_wL]⟩,⟨[Aae,KS,qW,tS,ME,Ol,lM,_rE,Ss,_rP,_rW],[1,142679,141675,141675,_wS,176028,462713,400011,_wO,2700,_wL]⟩,⟨[Aae,KS,QH,ME,Rj,Ss,_rP,TJ,Me,Oi],[1,867984,213011,_wS,132018,_wO,2700,108027,44007,_wL]⟩,⟨[Aae,KS,ME,XV,Rj,PG,_rP,UF,Me,Oi],[1,759957,_wS,12,240045,_wO,2700,108015,44007,_wL]⟩,⟨[Aae,KS,ME,WE,Ss,_rP,ZL,TJ,Me,Oi],[1,1000002,_wS,176024,35514,2700,124999,196039,1,_wL]⟩]
private theorem I4x:FQ.AXm 0 FNk=true:=by decide+kernel
private theorem A0Q (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx FNk i).rs:=FQ.AYZ e 0 FNk I4x i
private abbrev FNl:List FQ.C:=[⟨[Aae,KS,ME,Ol,lM,_rE,Ss,_rP,ZL,Oi],[1,1176033,_wS,176028,196041,3,35516,2700,124997,_wL]⟩,⟨[Aae,KS,qW,XA,ME,WM,Ss,_rP,Me,_rW,Oi],[2,1053875,642076,642076,321020,392078,321026,5400,88014,22003,44665]⟩,⟨[Aae,KS,QH,ME,WE,Ss,_rP,TJ,Me,Oi],[1,1000002,124999,_wS,176024,_wO,2700,196039,1,_wL]⟩,⟨[Aae,KS,QH,ME,Ol,lM,_rE,Ss,_rP,Oi],[1,1176033,124997,_wS,176028,196041,3,_wO,2700,_wL]⟩,⟨[Aae,KS,ME,WM,WE,PG,_rP,TJ,Me,Oi],[1,1000002,_wS,196027,176024,_wO,2700,12,1,_wL]⟩,⟨[Aae,KS,ME,Ol,WM,lM,_rP,ZL,Me,Oi],[1,1176026,_wS,176024,35514,160525,2700,_wO,1,_wL]⟩,⟨[Aae,KS,qW,XA,ME,WM,WE,PG,_rP,Me,Oi],[1,1000002,12,12,_wS,196039,176024,_wO,2700,1,_wL]⟩,⟨[Aae,KS,qW,XA,ME,WM,Rj,PG,_rP,Me,Oi],[1,867984,12,12,_wS,108027,132018,_wO,2700,44007,_wL]⟩,⟨[Aae,KS,qW,XA,ME,Ol,_r6,PG,_rP,Me,Oi],[1,1176026,12,12,_wS,176024,196039,_wO,2700,1,_wL]⟩,⟨[Aae,KS,qW,tS,ME,Ol,lM,_rE,PG,_rP,_rW],[1,142679,462701,462701,_wS,176028,462713,400011,_wO,2700,_wL]⟩,⟨[Aae,KS,_rU,ME,Ol,lM,_rE,PG,_rP,Oi],[1,1176033,196029,_wS,176028,196041,3,_wO,2700,_wL]⟩,⟨[Aae,KS,RY,qW,Tt,Ol,Z8,BNp,UF,_rW,Oi],[4,3166261,642052,642628,160585,693312,10800,160525,426168,35513,97823]⟩,⟨[Aae,KS,RY,qW,Tt,Ol,Z8,AUj,AWL,Me,Oi],[1,1049027,_wO,265775,53286,102296,2700,107254,53271,17758,_wL]⟩,⟨[Aae,KS,qW,Tt,Z8,_rO,_rV,WE,TJ,Me,Oi],[1,839489,24,3,2700,35514,_wO,173324,35526,1,_wL]⟩,⟨[Aae,AVN,KS,qW,Tt,Z8,_rO,_rV,lM,Me,Oi],[1,173324,839489,24,3,2700,35514,_wO,35526,1,_wL]⟩,⟨[Ap0,Adn,Czj,Nw,Ol,Z8,_rO,Me],[8,2,3,1,3,1,1,1]⟩,⟨[Aae,Ap0,Adn,BCz,Bys,KS,qW,Nw,Tt,Z8,_rO,Bvf,Oi],[1,22710,392076,3,1284104,1000005,24,196038,3,198738,35513,_wO,_wL]⟩,⟨[Aae,Byq,KS,qW,Tt,Ol,Z8,_rO,_rV,Bvd,Me,Oi],[1,284208,977287,24,3,173324,2700,35514,196039,35526,1,_wL]⟩,⟨[Aae,KS,_rG,qW,Tt,Yo,_rM,_rQ,ZL,_rP,Me,Oi],[9,8141803,858215,1262496,157812,858215,236241,28507,1444617,81314,159822,300006]⟩,⟨[Aae,(_t ANL (_k 11)),KS,_rG,RY,qW,CAA,Tt,Ol,Z8,Yo,Me,Oi],[5,1716064,4494357,588117,802565,2186907,214508,373684,82464,13500,588117,196044,166670]⟩,⟨[Aae,AtR,AWM,C8X,AVa,KS,RY,ASC,Nw,Ajq,Apz,_rQ,WE,Oi],[5,1420640,993699,1960386,51363968,5000010,802565,802565,980193,177580,802562,3,880140,166670]⟩,⟨[Aae,AtR,Bpb,RY,qW,lE,Ajq,Tt,Yo,_rM,_rQ,Af0,Nf,Oi],[5,1420640,16567734,802565,42185259,8283867,177580,5373478,5000010,220035,955998,5000010,6358371,166670]⟩,⟨[Aae,AtR,Bpe,AVa,KS,RY,ASC,Nw,Ajq,Apz,Z8,_rQ,_rP,Oi],[5,1420640,1960386,51363968,5000010,802565,802565,980193,177580,802562,880140,3,113559,166670]⟩,⟨[Aae,Ay4,KS,_rG,RY,ASC,AmR,Yo,_rM,_rQ,_rP,Me,Oi],[9,10099968,8141803,858215,1444617,1444617,157812,858215,236241,28507,81314,159822,300006]⟩,⟨[Aae,vJ,Wy,_rG,RY,ASC,Tt,Yo,_rM,_rP,Me,Oi],[3,2732939,114028,267067,481539,60707,52604,267067,107254,8100,53274,100002]⟩,⟨[_r5,_rH,KS,Nw,ME,Rj,Qi,ZL,TJ,Me,Oi],[1,4916,7473,2458,4397,1321,2574,4400,1954,1702,1000]⟩,⟨[_r5,_rL,XA,ME,Rj,Qi,Ss,Nf,UF,Me,Oi],[5,44060,44060,21985,31726,626,22000,12290,15938,11571,_ws]⟩,⟨[Wy,_rL,tS,XV,Qi,(_l OK (_k 2))],[1,1,1,1,1,1]⟩,⟨[BAE,BMZ],[1,1]⟩,⟨[_r5,KS,RY,_r8,ME,XV,Qi,lM,Ss,Nf,Oi],[1,15602,996,996,4397,3785,9382,4031,3404,2458,1000]⟩,⟨[_r5,_rL,tS,ME,Qi,_rE,Ss,BMZ,Nf,_rW,Oi],[31,124220,124220,136307,290842,349979,136400,397392,76198,19387,11613]⟩,⟨[_r5,KS,RY,_r8,ME,XV,Qi,BgB,Ss,Nf,Oi],[1,11571,996,996,4397,7816,9382,4031,3404,2458,1000]⟩]
private theorem I4y:FQ.AXm 0 FNl=true:=by decide+kernel
private theorem ApQ (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx FNl i).rs:=FQ.AYZ e 0 FNl I4y i
private abbrev FNm:List FQ.C:=[⟨[Wy,_rL,tS,XV,Qi,BSY],[1,1,1,1,1,1]⟩,⟨[Rj,BnD],[1,1]⟩,⟨[Wy,XV,Qi,BAE,B2G],[1,1,1,1,1]⟩,⟨[_rE,B2G],[1,1]⟩,⟨[Wy,Qi,vJ],[1,1,1]⟩,⟨[KS,Qi,Ap0],[1,1,1]⟩,⟨[_r5,_rH,KS,RY,_r8,Nw,ME,XV,Qi,Ss,BSX,TJ],[1,4916,15602,996,996,2458,4397,3785,9382,3404,1000,1573]⟩,⟨[_r5,_rH,KS,Nw,QH,ME,Rj,Ss,TJ,Me,Oi],[2,9832,5937,4916,11374,8794,6503,8800,1334,4691,2000]⟩,⟨[_r5,_rH,KS,Nw,ME,WM,Qi,ZL,TJ,Me,Oi],[3,14748,31666,7374,13191,2642,13006,_wP,5862,3785,3000]⟩,⟨[_r5,KS,_rL,XA,ME,WM,Qi,Ss,Nf,Me,Oi],[3,31666,26436,26436,13191,15878,13006,_wP,7374,3785,3000]⟩,⟨[_r5,_rH,Wy,_rL,Nw,tS,ME,Qi,Ss,BnD,TJ,_rW],[1,4916,11613,7004,2458,7004,4397,20995,4400,15785,13358,1000]⟩,⟨[_r5,_rH,KS,Nw,QH,ME,Qi,Ss,TJ,Me,Oi],[3,14748,31666,7374,10558,13191,13006,_wP,8504,3785,3000]⟩,⟨[_r5,KS,ME,WE,NH,Ss,ZL,TJ,Me,Oi],[3,18660,13191,13006,7374,2642,10558,15878,3785,3000]⟩,⟨[_r5,KS,ME,Ol,lM,_rE,NH,Ss,ZL,Oi],[1,19387,4397,9382,7816,3785,2458,3404,996,1000]⟩,⟨[_r5,KS,_rL,XA,ME,Ol,NH,Ss,TJ,Me,Oi],[3,31666,10558,10558,13191,13006,7374,_wP,15878,3785,3000]⟩,⟨[_r5,_rL,tS,ME,Ol,XV,NH,Ss,(_l OK (_k 2)),TJ,Oi],[1,14606,14606,4397,9382,19387,2458,4400,15602,4031,1000]⟩,⟨[_r5,KS,RY,_r8,ME,XV,WE,NH,Ss,BMZ,Oi],[1,6220,996,996,4397,3785,9382,2458,3404,4031,1000]⟩,⟨[_r5,_rL,tS,ME,WE,NH,Ss,BnD,TJ,_rW,Oi],[31,49164,49164,136307,290842,76198,136400,237395,322336,10005,20995]⟩,⟨[_r5,KS,RY,_r8,ME,XV,WE,NH,Ss,B2G,Oi],[1,2189,996,996,4397,7816,9382,2458,3404,4031,1000]⟩,⟨[_r5,RY,_r8,ME,XV,WE,NH,Ss,vJ,TJ,Oi],[1,996,996,4397,3785,9382,2458,3404,6220,4031,1000]⟩,⟨[WE,Ap0],[1,1]⟩,⟨[_r5,KS,RY,_r8,ME,XV,WE,NH,Ss,BSX,TJ],[1,6220,996,996,4397,3785,9382,2458,3404,1000,4031]⟩,⟨[_r5,_rL,tS,ME,Ol,lM,_rE,NH,Ss,_rW,Oi],[31,124220,124220,136307,290842,397392,349979,76198,136400,19387,11613]⟩,⟨[_r5,KS,QH,ME,XV,WE,NH,Ss,TJ,Oi],[1,6220,996,4397,3785,9382,2458,4400,4031,1000]⟩,⟨[_r5,KS,QH,ME,Ol,lM,_rE,NH,Ss,Oi],[1,19387,996,4397,9382,7816,3785,2458,4400,1000]⟩,⟨[_r5,_rH,KS,Nw,ME,XV,Rj,PG,ZL,Me,Oi],[2,9832,4603,4916,8794,1334,7837,2574,6226,4691,2000]⟩,⟨[_r5,Byt,KS,RY,_r8,Nw,ME,Rj,PG,UF,Me,Oi],[2,9832,4603,4892,4892,4916,8794,7837,3908,1334,4691,2000]⟩,⟨[_r5,_rH,KS,_rL,Nw,tS,ME,XV,Qi,PG,TJ,Oi],[1,4916,15602,7804,2458,7804,4397,3785,9382,4400,1573,1000]⟩,⟨[_r5,_rH,KS,Nw,_rU,ME,Rj,PG,UF,Me,Oi],[2,9832,4603,4916,4892,8794,7837,8800,1334,4691,2000]⟩,⟨[_r5,KS,ME,Rj,NH,PG,ZL,TJ,Me,Oi],[2,5937,8794,6503,4916,2574,6226,6250,4691,2000]⟩,⟨[_r5,_rS,_rL,XA,ME,Rj,NH,PG,UF,Me,Oi],[2,313,24,24,8794,12753,4916,8800,6250,4691,2000]⟩,⟨[_r5,vJ,_rL,XA,ME,Ol,Rj,NH,PG,UF,Oi],[1,11571,12,12,4397,9382,4031,2458,4400,7816,1000]⟩]
private theorem I4z:FQ.AXm 0 FNm=true:=by decide+kernel
private theorem AYd (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx FNm i).rs:=FQ.AYZ e 0 FNm I4z i
private abbrev FNn:List FQ.C:=[⟨[_r5,KS,_rL,tS,ME,Ol,XV,Rj,NH,PG,Oi],[1,11571,7804,7804,4397,9382,7816,4031,2458,4400,1000]⟩,⟨[_r5,_rU,ME,Rj,NH,PG,TJ,UF,Me,Oi],[2,289,8794,12440,4916,8800,313,5937,4691,2000]⟩,⟨[_r5,Byt,KS,RY,_r8,Nw,ME,WM,Qi,PG,Me,Oi],[3,14748,31666,7338,7338,7374,13191,8504,13006,5862,3785,3000]⟩,⟨[_r5,_rH,KS,Nw,_rU,ME,WM,Qi,PG,Me,Oi],[3,14748,31666,7374,7338,13191,8504,13006,_wP,3785,3000]⟩,⟨[_r5,KS,ME,WM,WE,NH,PG,TJ,Me,Oi],[3,18660,13191,15842,13006,7374,_wP,36,3785,3000]⟩,⟨[_r5,KS,ME,Ol,WM,lM,NH,ZL,Me,Oi],[3,31666,13191,13006,2642,13236,7374,_wP,3785,3000]⟩,⟨[_r5,KS,_rL,XA,ME,WM,WE,NH,PG,Me,Oi],[3,18660,36,36,13191,15878,13006,7374,_wP,3785,3000]⟩,⟨[_r5,KS,_rL,XA,ME,WM,Rj,NH,PG,Me,Oi],[2,5937,24,24,8794,6250,6503,4916,8800,4691,2000]⟩,⟨[_r5,KS,_rL,XA,ME,Ol,_r6,NH,PG,Me,Oi],[3,31666,36,36,13191,13006,15878,7374,_wP,3785,3000]⟩,⟨[_r5,KS,_rL,tS,ME,Ol,lM,_rE,NH,PG,Oi],[1,19387,7804,7804,4397,9382,7816,3785,2458,4400,1000]⟩,⟨[_r5,KS,_rU,ME,Ol,lM,_rE,NH,PG,Oi],[1,19387,7804,4397,9382,7816,3785,2458,4400,1000]⟩,⟨[_r5,KS,RY,_rL,Tt,Z8,AUj,AWL,Nf,Me,Oi],[1,4899,4400,6288,1336,2574,3091,1321,5032,1702,1000]⟩,⟨[_r5,RY,_rL,Tt,Ol,DdH,Nf,UF,Me,_rW,Oi],[59,259600,1829944,261193,308966,260308,145022,155878,61143,9666,49334]⟩,⟨[_r5,_r3,KS,_rL,Tt,_rO,_rV,WE,TJ,Me,Oi],[3,7374,5460,72,9,2642,_wP,13006,2678,3785,3000]⟩,⟨[_r5,_rR,KS,_rL,Tt,Af2,_rV,WE,Nf,Me,Oi],[1,2678,4498,24,3,12,4400,7906,2458,369,1000]⟩,⟨[_r5,_rH,vJ,_rL,Nw,Tt,_rO,_rV,WE,Nf,Me,Oi],[3,5356,5460,72,2678,9,2642,_wP,13006,4696,3785,3000]⟩,⟨[_r5,Adn,AVN,KS,_rL,Nw,Tt,_rO,_rV,Nf,Me,Oi],[3,5356,13006,5460,72,2678,9,2642,_wP,4696,3785,3000]⟩,⟨[_r5,Adn,BCz,D5A,KS,_rL,Nw,Tt,Ol,Z8,Af2,BPZ,Oi],[1,8062,3785,17600,17814,24,4031,3,7809,1573,381,4400,1000]⟩,⟨[_r5,Byt,(_t AZ3 (_k 2)),KS,_rL,Nw,Tt,Ol,Z8,_rO,BPZ,Me,Oi],[3,31756,52800,23162,72,15878,9,4502,8504,2642,_wP,3785,3000]⟩,⟨[_r5,(_l (_k 2) AZ3),KS,_rL,Tt,Ol,_rO,_rV,BMa,Nf,Me,Oi],[3,10712,15788,72,9,13006,2642,15878,2678,7374,3785,3000]⟩,⟨[_r5,vJ,_rL,Tt,Ol,_rO,_rV,lM,Nf,Me,Oi],[3,18466,72,9,13006,2642,_wP,2678,7374,3785,3000]⟩,⟨[_r5,KS,_rG,_rL,Tt,Yo,_rM,_rQ,ZL,Nf,Me,Oi],[18,64994,46966,44016,5502,46966,11583,2321,79200,39602,30636,18000]⟩,⟨[_r5,BKB,_r3,KS,_rG,RY,_rL,Tt,Z8,Yo,BLO,Me,Oi],[5,49456,12796,15222,15878,22000,56168,9771,506,15878,6182,11601,_ws]⟩,⟨[_r5,AWM,C8Z,BMX,KS,_rG,RY,_r8,Nw,Aw9,Yo,WE,Me,Oi],[1,633,6182,56160,4899,1321,4400,4400,3091,1755,1321,2574,1702,1000]⟩,⟨[_r5,BKB,AuH,KS,_rG,RY,_r8,AMM,Yo,WE,BLO,Nf,Me,Oi],[5,49456,312672,15222,15878,22000,22000,9771,15878,506,6182,12290,11601,_ws]⟩,⟨[_r5,BKB,KS,RY,_rL,Tt,Ol,Yo,Af0,BLO,Nf,Me,Oi],[5,49456,15728,22000,56168,9771,506,15878,15878,6182,12290,11601,_ws]⟩,⟨[_r5,BKB,vJ,_rG,RY,_rL,Tt,Ol,Yo,BLO,Nf,Me,Oi],[5,49456,15728,15878,22000,56168,9771,506,15878,6182,12290,11601,_ws]⟩,⟨[_r5,Bh6,CDu,BMX,KS,RY,_r8,Nw,Aw9,Z8,_rQ,WE,Oi],[5,41072,17020,752288,48120,22000,22000,20536,23509,9008,381,37902,_ws]⟩,⟨[_r5,AuH,_r3,KS,Wy,_rG,RY,_r8,AMM,Yo,_rM,Me,Oi],[3,29344,7374,11606,4642,7054,_wP,_wP,917,7054,3091,5106,3000]⟩,⟨[_r5,AuH,(_t AhZ (_k 22)),KS,_rG,RY,_r8,GkD,AMM,Yo,WE,Nf,Me,Oi],[5,312672,24728,15222,15878,22000,22000,6182,9771,15878,506,12290,11601,_ws]⟩,⟨[_r5,(_l (_k 22) AhZ),KS,_rG,RY,_r8,B2J,Yo,_rM,_rQ,Nf,Me,Oi],[24,22008,89104,60176,105600,105600,5502,60176,18195,3706,51580,38097,24000]⟩,⟨[_r5,Bh6,CDu,AVN,BMX,KS,RY,_r8,Nw,Aw9,Z8,BPV,BPW,Oi],[1,9586,3404,7047,165088,10005,4400,4400,4793,5159,2335,381,381,1000]⟩]
private theorem I40:FQ.AXm 0 FNn=true:=by decide+kernel
private theorem Bm3 (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx FNn i).rs:=FQ.AYZ e 0 FNn I40 i
private abbrev FNo:List FQ.C:=[⟨[_r5,AVN,AuH,KS,RY,_r8,AMM,Yo,_rQ,Af0,Nf,Me,Oi],[9,23166,88032,28636,39600,39600,2751,27344,3091,27344,15940,15318,9000]⟩,⟨[_r5,BT3,Ap0,BMX,KS,RY,_r8,B2J,Aw9,Yo,_rM,Af0,Nf,Oi],[1,13616,6086,135456,6138,4400,4400,3404,4233,82,3867,82,2458,1000]⟩,⟨[_r5,Ap0,AuH,KS,RY,_r8,AMM,Yo,_rM,Af0,Nf,Me,Oi],[3,4642,29344,11606,_wP,_wP,917,7054,3091,7054,7374,5106,3000]⟩,⟨[_r5,BT3,vJ,BMX,Wy,_rG,RY,_r8,B2J,Aw9,Yo,_rM,Nf,Oi],[1,13616,6138,135456,6086,82,4400,4400,3404,4233,82,3867,2458,1000]⟩,⟨[_r5,vJ,AuH,Wy,_rG,RY,_r8,AMM,Yo,_rM,Nf,Me,Oi],[3,11606,29344,4642,7054,_wP,_wP,917,7054,3091,7374,5106,3000]⟩,⟨[Nf,TJ,AZI,(_t AHv (_k 0))],[1,1,1,2]⟩,⟨[KS,_r2,TJ,AS8,_r4,AeB,Asu,CDt,BMY,_r3],[278,241,142,46,3,108,116,25,184,231]⟩,⟨[KS,_r2,Nf,DRq,AZI,Ar1,_r4,AeB,Asu,Bh7,CDt,ELN],[154,65,45,46,-32,46,1,36,100,64,39,92]⟩,⟨[_r2,Wy,AS8,AZI,Ar1,Asu,Bh7,AWM,(_l (_k 0) ANp),BT2],[1,7,1,-1,-1,3,2,1,2,3]⟩,⟨[KS,_r2,Nf,AZI,Ar1,_r4,AeB,Asu,Bh7,BMY,_rR,(_t ANp (_k 1))],[200,65,45,-32,7,1,36,100,64,78,46,14]⟩,⟨[KS,_r2,Nf,AZI,Ar1,_r4,AeB,XV,Asu,Bh7,BMY,(_l (_k 1) ANp)],[154,65,45,-32,-39,1,36,46,100,64,78,78]⟩,⟨[KS,_r2,Nf,AS8,AZI,Ar1,_r4,AeB,Asu,Bh7,(_l (_k 0) ANp),(_l (_k 1) AKP)],[278,241,89,46,-142,-25,3,108,116,284,50,234]⟩,⟨[KS,_r2,TJ,_r4,AeB,XV,Asu,CDt,_r3],[154,65,32,1,36,46,100,39,77]⟩,⟨[Ar1,DdK,(_l (_k 0) ANp),(_t EcZ (_k 0))],[-1,1,2,4]⟩,⟨[AZI,Bh7,AWM,(_e OX (_k 0))],[-1,2,1,1]⟩,⟨[Nf,AZI,lM,D5E],[1,1,1,2]⟩,⟨[KS,_r2,Nf,AZI,_r4,AeB,XV,Asu,CDt,Bpc],[154,65,45,-32,1,36,46,100,39,64]⟩,⟨[KS,_r2,AZI,_r4,AeB,Asu,Bh7,CDt,AWM,_rE],[200,65,-78,1,36,100,156,39,1,46]⟩,⟨[Wy,Nf,AZI,XV,Asu,BgB,D5E],[1,1,1,1,1,1,2]⟩,⟨[Wy,XV,Asu,DdK,(_l (_k 0) EcZ),BSY],[1,1,1,-1,4,1]⟩,⟨[KS,_r2,TJ,AS8,_r4,AeB,BHM,Rj,BMY,_r3],[25,90,28,25,1,36,11,29,56,77]⟩,⟨[_r2,Nf,DRq,AS8,Ar1,_r4,AeB,Asu,Rj,BMY,ELN],[447,385,146,122,195,5,180,12,282,390,390]⟩,⟨[KS,_r2,Nf,_r4,AeB,Asu,BHM,Rj,_rR],[200,65,77,1,36,100,39,32,78]⟩,⟨[_r2,DRq,AS8,_r4,AeB,Asu,BHM,Rj,_r3],[447,146,122,5,180,12,195,282,385]⟩,⟨[Wy,Nf,DRq,AZI,Ar1,Asu,Rj,ELN,D5E],[1,1,1,1,1,1,1,2,2]⟩,⟨[_r2,Nf,DRq,AS8,Abn,Ar1,_r4,AeB,Asu,Rj,(_t ANp (_k (-1)))],[447,385,146,122,390,195,5,180,12,282,390]⟩,⟨[_r2,Wy,AS8,AZI,Ar1,Asu,AWM,Bpc,(_l (_k (-1)) ANp),BT2],[1,7,1,-1,-1,3,1,2,2,3]⟩,⟨[KS,_r2,Nf,AS8,AZI,Ar1,_r4,AeB,Asu,Bpc,(_l (_k (-1)) ANp),BMY],[278,241,89,46,-142,-25,3,108,116,284,50,234]⟩,⟨[KS,_r2,Nf,AZI,_r4,AeB,XV,Asu,Bh7,BHM,DdK,(_l (_k 0) EcZ)],[154,65,45,-32,1,36,46,100,64,39,-78,312]⟩,⟨[KS,_r2,AS8,_r4,AeB,Asu,BHM,WM,_r3],[278,241,46,3,108,116,117,142,231]⟩,⟨[KS,_r2,Nf,AS8,Ar1,_r4,AeB,Asu,WM,BMY,ELN],[278,241,231,46,117,3,108,116,142,234,234]⟩,⟨[KS,_r2,Nf,AZI,_r4,AeB,Asu,Bh7,BHM,BMY,_rR],[200,65,45,-32,1,36,100,64,7,64,46]⟩]
private theorem I41:FQ.AXm 0 FNo=true:=by decide+kernel
private theorem BJ4 (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx FNo i).rs:=FQ.AYZ e 0 FNo I41 i
private abbrev FNp:List FQ.C:=[⟨[Nf,AZI,Ar1,WM,ELN,D5E],[1,1,1,1,2,2]⟩,⟨[KS,_r2,Nf,AS8,Abn,Ar1,_r4,AeB,Asu,WM,(_t ANp (_k (-1)))],[278,241,231,46,234,117,3,108,116,142,234]⟩,⟨[KS,_r2,Nf,Abn,AZI,_r4,AeB,Asu,BHM,Bpc,_rR],[200,65,45,64,-32,1,36,100,7,64,46]⟩,⟨[KS,_r2,TJ,AS8,_r4,AeB,BkY,CDt,BMY,Aaf],[162,241,142,46,3,108,231,25,184,116]⟩,⟨[KS,_r2,Ol,AS8,_r4,AeB,BkY,CDt,BMY,lM],[278,241,116,46,3,108,231,25,184,142]⟩,⟨[KS,_r2,TJ,_r4,AeB,XV,BkY,CDt,Aaf],[54,65,32,1,36,46,77,39,100]⟩,⟨[KS,_r2,Ol,_r4,AeB,BkY,CDt,lM,_rE],[200,65,100,1,36,77,39,78,46]⟩,⟨[KS,_r2,TJ,AS8,_r4,AeB,BkY,BHM,BMY,Rj],[25,90,28,25,1,36,77,11,56,29]⟩,⟨[KS,_r2,AS8,_r4,AeB,BkY,BHM,WM,Aaf],[162,241,46,3,108,231,117,142,116]⟩,⟨[KS,_r2,Ol,AS8,_r4,AeB,BkY,BMY,WM,lM],[278,241,116,46,3,108,231,234,25,117]⟩,⟨[_r2,DRq,AS8,_r4,AeB,BkY,BHM,Rj,Aaf],[87,34,22,1,36,77,39,54,12]⟩,⟨[_r2,DRq,AS8,Abn,_r4,AeB,BkY,BHM,Rj,lM],[90,25,25,6,1,36,77,36,54,3]⟩,⟨[KS,_r2,AS8,Abn,_r4,AeB,BkY,WM,lM,Aaf],[162,241,46,234,3,108,231,25,117,116]⟩,⟨[KS,_r2,AS8,Abn,_r4,AeB,BkY,BHM,lM,Rj],[25,90,25,56,1,36,77,11,28,29]⟩,⟨[KS,_r2,Ol,AS8,_r4,AeB,BkY,BHM,_r6],[278,241,116,46,3,108,231,117,142]⟩,⟨[KS,_r2,TJ,AS8,_r4,AXd,Z8,Aqf,A08,_r3],[45,241,25,46,3,9,116,-25,117,347]⟩,⟨[_r2,Wy,Ol,AS8,AZI,Aqf,Bh7,AWM,(_t OK (_k 0))],[1,7,3,1,-1,-1,2,1,3]⟩,⟨[Nf,AZI,AXd,A08,(_t AKP (_k 8)),_rS,D5E],[1,1,1,1,2,1,2]⟩,⟨[KS,_r2,Nf,AS8,_r4,AXd,Aqf,A08,Aaf,ELU],[20,241,231,46,3,34,-25,142,116,50]⟩,⟨[KS,_r2,Nf,AS8,AZI,Ast,_r4,Aqf,Aaf,Bpc,(_l (_k 7) AKP),AsS],[162,241,89,46,-142,108,3,-25,116,284,234,1728]⟩,⟨[KS,_r2,Nf,AS8,Ast,_r4,Aqf,A08,(_t AKP (_k 8)),Aaf,BgC],[20,241,231,46,-34,3,-25,142,50,116,544]⟩,⟨[_r2,Nf,AS8,_r4,AXd,A08,Bpd,Aaf,vJ],[72,77,7,1,3,39,25,72,40]⟩,⟨[KS,_r2,Nf,AS8,_r4,AXd,Aqf,A08,ELU,AVN],[20,241,231,46,3,34,-25,142,50,116]⟩,⟨[Nf,AZI,AXd,A08,_rS,ELU,(_t AHv (_k 2))],[1,1,1,1,1,2,2]⟩,⟨[Nf,AZI,AXd,A08,_rS,(_t AKP (_k 6)),(_t AHv (_k 3))],[1,1,1,1,1,2,2]⟩,⟨[Nf,AZI,AXd,A08,_rS,(_t AKP (_k 5)),(_t AHv (_k 4))],[1,1,1,1,1,2,2]⟩,⟨[KS,_r2,Ol,Nf,AS8,AZI,_r4,AXd,Aqf,A08,(_l (_k 4) AHv)],[161,241,116,206,46,-25,3,9,-25,117,50]⟩,⟨[KS,_r2,Nf,AS8,AZI,Ast,_r4,Z8,Aqf,(_l (_k 3) AHv),(_l (_k 5) AKP),AsS],[162,241,205,46,-142,108,3,116,-25,284,234,1728]⟩,⟨[KS,_r2,Nf,AS8,Ast,_r4,Z8,Aqf,A08,(_t AKP (_k 6)),BgC],[20,241,347,46,-34,3,116,-25,142,50,544]⟩,⟨[KS,_r2,Nf,AS8,AZI,Ast,_r4,Z8,Aqf,(_l (_k 2) AHv),(_l (_k 6) AKP),AsS],[162,241,205,46,-142,108,3,116,-25,284,234,1728]⟩,⟨[KS,_r2,Nf,AS8,Ast,_r4,Z8,Aqf,A08,ELU,BgC],[20,241,347,46,-34,3,116,-25,142,50,544]⟩,⟨[KS,_r2,Nf,AS8,AZI,Ast,_r4,Aqf,Bpc,(_l (_k 7) AKP),AsS,AVN],[162,241,89,46,-142,108,3,-25,284,234,1728,116]⟩]
private theorem I42:FQ.AXm 0 FNp=true:=by decide+kernel
private theorem BkS (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx FNp i).rs:=FQ.AYZ e 0 FNp I42 i
private abbrev FNq:List FQ.C:=[⟨[_r2,AS8,AZI,Aqf,AWM,_rS,Bpc,Ap0,Czj],[1,1,-1,-1,1,3,2,4,3]⟩,⟨[KS,_r2,Ol,Nf,AZI,Ast,_r4,Aqf,Bpc,(_l (_k 7) AKP),AsS,BCz],[200,65,100,45,-32,36,1,7,64,78,576,46]⟩,⟨[KS,_r2,Nf,AS8,Ast,_r4,Z8,Aqf,A08,(_t AKP (_k 8)),BgC],[20,241,347,46,-34,3,116,-25,142,50,544]⟩,⟨[_r2,Ol,Nf,AS8,_r4,AXd,A08,Bpd,vJ],[72,72,77,7,1,3,39,25,112]⟩,⟨[KS,_r2,Nf,AS8,AZI,Ast,_r4,Aqf,Bh7,(_l (_k 8) AKP),AsS,Aaf],[162,241,89,46,-142,108,3,-25,284,234,1728,116]⟩,⟨[KS,_r2,Ol,Nf,AS8,Ast,_r4,Aqf,(_l (_k 8) AKP),AsS,lM],[278,241,116,231,46,108,3,-25,234,1728,142]⟩,⟨[KS,_r2,Nf,AS8,AZI,Ast,_r4,Aqf,A08,Bh7,BgC,Aaf],[45,241,206,46,-25,-9,3,-25,117,50,144,116]⟩,⟨[KS,_r2,Nf,AS8,Ast,_r4,Aqf,A08,BgC,lM,AVN],[45,241,231,46,-9,3,-25,117,144,25,116]⟩,⟨[KS,_r2,Nf,AS8,AZI,Ast,_r4,Z8,Aqf,A08,BgC,Bpc],[45,241,322,46,-25,-9,3,116,-25,117,144,50]⟩,⟨[_r2,Ol,Nf,AS8,Ast,_r4,Aqf,A08,BgC,lM,vJ],[241,116,231,46,-9,3,-25,117,144,25,161]⟩,⟨[KS,_r2,Nf,AS8,_rG,_r4,AXd,Ay5,_rM,_rQ,BMY],[548,1521,1346,351,424,18,120,-424,99,20,1404]⟩,⟨[Wy,Ol,Nf,_rG,AZI,AXd,Ay5,_rM,(_t AHv (_k 5))],[5,1,3,1,3,2,-1,1,6]⟩,⟨[KS,_r2,Wy,AS8,_rG,Abn,_r4,AXd,Ay5,_rM,_r3],[196,507,80,117,128,468,6,40,-128,53,462]⟩,⟨[_r2,Wy,Nf,AS8,_rG,AZI,Ar1,AXd,Ay5,_rS,(_t ANp (_k 11)),(_t AHv (_k 6))],[1,4,5,1,3,5,2,6,-3,3,4,10]⟩,⟨[KS,_r2,Nf,AS8,_rG,Abn,AZI,Ar1,_r4,Ay5,Fx2,Aaf,(_t ANp (_k 10))],[108,259,179,64,54,234,-52,11,3,-54,104,44,22]⟩,⟨[Ar1,DdK,(_l (_k 10) ANp),(_t EcZ (_k 5))],[-1,1,2,4]⟩,⟨[Ar1,DdK,(_t ANp (_k 11)),(_l (_k 5) EcZ)],[1,-1,2,4]⟩,⟨[KS,_r2,Ol,Nf,AS8,Abn,AZI,Ar1,_r4,Ay5,(_t ANp (_k 11)),Fx2,DRr],[152,259,44,179,64,234,-52,11,3,-54,22,104,-54]⟩,⟨[AZI,Ast,Ar1,_rQ,(_l (_k 5) AHv),_rS,AWM,(_l (_k 11) ANp),AsS,(_t OK (_k 12))],[-1,4,-5,1,2,5,3,10,64,5]⟩,⟨[KS,_r2,Nf,Abn,AZI,Ast,_r4,_rQ,(_l (_k 5) AHv),Aaf,AsS,(_l (_k 12) OK)],[465,325,204,390,-167,208,5,7,334,500,3328,195]⟩,⟨[KS,_r2,Nf,AS8,_rG,Ar1,_r4,Ay5,_rM,_rQ,(_l (_k 11) ANp),BMY],[98,246,221,51,64,-15,3,-64,24,5,30,234]⟩,⟨[KS,_r2,Nf,AS8,_rG,Abn,Ast,_r4,Ay5,_rM,_rQ,BgC],[548,1521,1346,351,424,1404,-120,18,-424,99,20,1920]⟩,⟨[Nf,AZI,AXd,Ay5,_rQ,_rS,DRr,(_t AHv (_k 6))],[7,9,6,-5,1,5,-5,18]⟩,⟨[KS,_r2,Nf,AS8,Abn,AZI,Ar1,_r4,Ay5,DRr,AVN,Fx2,(_t ANp (_k 13))],[108,259,179,64,234,-52,11,3,-54,-54,44,104,22]⟩,⟨[KS,_r2,Nf,AS8,Abn,Ar1,_r4,Ay5,_rQ,DRr,AVN,(_l (_k 13) ANp)],[82,246,205,51,234,-15,3,-80,13,-80,96,30]⟩,⟨[Nf,AZI,AXd,Ay5,_rM,_rS,DRr,Ap0,(_t AHv (_k 6))],[3,3,2,-1,1,1,-1,4,6]⟩,⟨[KS,_r2,Nf,Abn,AZI,Ast,Ar1,_r4,Z8,Ay5,(_l (_k 11) ANp),DRr,Fx2,AsS],[100,65,53,78,-124,128,-39,1,100,46,78,46,248,2048]⟩,⟨[KS,_r2,Nf,AS8,Abn,Ast,_r4,Ay5,_rM,DRr,Ap0,BgC],[196,507,462,117,468,-40,6,-128,53,-128,80,640]⟩,⟨[_r2,Ol,Nf,AS8,_rG,Abn,Ar1,_r4,AXd,Ay5,vJ,(_t ANp (_k 10))],[449,4,385,124,142,390,53,5,104,-142,132,106]⟩,⟨[_r2,Wy,AS8,_rG,Abn,_r4,AXd,Ay5,_rM,vJ,_r3],[507,80,117,128,468,6,40,-128,53,196,462]⟩,⟨[_r2,Nf,AS8,Abn,AZI,Ast,_r4,_rM,DdK,(_l (_k 5) AHv),vJ,(_l (_k 5) EcZ),AsS],[151,98,21,156,-56,72,2,29,-36,112,108,144,1152]⟩,⟨[_r2,Nf,AS8,_rG,Abn,Ast,_r4,Ay5,_rM,_rQ,vJ,BgC],[1521,1346,351,424,1404,-120,18,-424,99,20,548,1920]⟩]
private theorem I43:FQ.AXm 0 FNq=true:=by decide+kernel
private theorem BGK (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx FNq i).rs:=FQ.AYZ e 0 FNq I43 i
private abbrev FNr:List FQ.C:=[⟨[AYK,_rH,KS,Wy,Nw,ME,XV,ZL,TJ,UF,Oi],[1,6358,5630,2,_wE,6426,130,6429,3132,4245,_wy]⟩,⟨[AYK,KS,Wy,ME,XV,NH,ZL,TJ,UF,Oi],[1,5630,2,6426,130,_wE,6429,6311,4245,_wy]⟩,⟨[AYK,Wy,Afa,XA,ME,Rj,Qi,Ss,Nf,UF,Oi],[1,683,12870,12870,6426,6311,681,6429,_wE,10686,_wy]⟩,⟨[Wy,Afa,tS,XV,Qi,BSY],[1,1,1,1,1,1]⟩,⟨[AYK,KS,Wy,RY,AYI,ME,XV,lM,Ss,Nf,Oi],[1,5630,2,2184,2184,6426,4375,6311,4245,_wE,_wy]⟩,⟨[AYK,KS,Wy,RY,AYI,ME,_rE,Ss,BMZ,Nf,Oi],[1,10005,2,2184,2184,6426,4375,4245,10686,_wE,_wy]⟩,⟨[AYK,Wy,RY,AYI,ME,XV,Qi,BgB,Ss,Nf,Oi],[1,683,2184,2184,6426,10686,681,6311,4245,_wE,_wy]⟩,⟨[AYK,_rH,KS,Wy,RY,AYI,Nw,ME,XV,Rj,Ss,BSX],[1,6358,2498,2,2184,2184,_wE,6426,7507,3132,4245,_wy]⟩,⟨[AYK,_rH,KS,Wy,Nw,QH,ME,XV,Rj,Ss,Oi],[1,6358,2498,2,_wE,2184,6426,7507,3132,6429,_wy]⟩,⟨[Byr,Wy,Afa,lE,XA,Rj,Qi,Nf,UF],[2,1,1,1,1,1,1,1,1]⟩,⟨[AYK,Adn,KS,Wy,RY,AYI,Nw,ME,Rj,PG,UF,Oi],[1,6358,2498,2,3167,3167,_wE,6426,3132,3262,7507,_wy]⟩,⟨[AYK,_rH,KS,Wy,Afa,Nw,tS,ME,XV,PG,TJ,Oi],[1,6358,5630,2,10674,_wE,10674,6426,4375,6429,3132,_wy]⟩,⟨[AYK,_rH,KS,Wy,Nw,_rU,ME,Rj,PG,UF,Oi],[1,6358,2498,2,_wE,3167,6426,3132,6429,7507,_wy]⟩,⟨[AYK,Wy,Afa,XA,ME,Rj,NH,Ss,TJ,UF,Oi],[1,2,12189,12189,6426,5630,_wE,6429,681,10005,_wy]⟩,⟨[AYK,Wy,Afa,tS,ME,XV,NH,Ss,BSY,TJ,Oi],[1,2,3446,3446,6426,10005,_wE,6429,5630,6311,_wy]⟩,⟨[AYK,KS,Wy,RY,AYI,ME,XV,NH,Ss,BMZ,Oi],[1,5630,2,2184,2184,6426,4375,_wE,4245,6311,_wy]⟩,⟨[AYK,Wy,RY,AYI,ME,XV,NH,Ss,B2G,TJ,Oi],[1,2,2184,2184,6426,10005,_wE,4245,5630,681,_wy]⟩,⟨[AYK,Wy,RY,AYI,ME,XV,NH,Ss,vJ,TJ,Oi],[1,2,2184,2184,6426,4375,_wE,4245,5630,6311,_wy]⟩,⟨[AYK,KS,RY,AYI,ME,lM,_rE,NH,Ss,Ap0,Oi],[1,10005,2184,2184,6426,10686,4375,_wE,4245,2,_wy]⟩,⟨[AYK,KS,Wy,RY,AYI,ME,XV,NH,Ss,BSX,TJ],[1,5630,2,2184,2184,6426,4375,_wE,4245,_wy,6311]⟩,⟨[AYK,KS,Wy,QH,ME,XV,NH,Ss,TJ,Oi],[1,5630,2,2184,6426,4375,_wE,6429,6311,_wy]⟩,⟨[Byr,Wy,Afa,lE,XA,Ol,Rj,NH,UF],[2,1,1,1,1,1,1,1,1]⟩,⟨[AYK,Adn,Wy,RY,AYI,Nw,ME,Rj,NH,PG,UF,Oi],[1,1362,2,669,669,681,6426,5630,2498,5760,10005,_wy]⟩,⟨[AYK,KS,Wy,Afa,tS,ME,XV,NH,PG,TJ,Oi],[1,5630,2,10674,10674,6426,4375,_wE,6429,6311,_wy]⟩,⟨[AYK,Wy,_rU,ME,Rj,NH,PG,TJ,UF,Oi],[1,2,669,6426,5630,_wE,6429,681,10005,_wy]⟩,⟨[AYK,_rH,KS,Wy,Nw,ME,XV,Ss,ZL,TJ,Oi],[1,6358,5630,2,_wE,6426,4375,4245,2184,3132,_wy]⟩,⟨[AYK,KS,Wy,Afa,XA,ME,WM,Ss,Nf,UF,Oi],[1,5630,2,12870,12870,6426,6311,6429,_wE,4375,_wy]⟩,⟨[AYK,_rH,KS,Wy,RY,AYI,Nw,ME,Ss,BnD,TJ,Oi],[1,6358,10005,2,2184,2184,_wE,6426,4245,4375,7507,_wy]⟩,⟨[AYK,_rH,KS,Wy,RY,AYI,Nw,ME,XV,Ss,BSX,TJ],[1,6358,5630,2,2184,2184,_wE,6426,4375,4245,_wy,3132]⟩,⟨[AYK,_rH,KS,Wy,Nw,QH,ME,XV,Ss,TJ,Oi],[1,6358,5630,2,_wE,2184,6426,4375,6429,3132,_wy]⟩,⟨[AYK,KS,Wy,Afa,XA,ME,WM,NH,Ss,UF,Oi],[1,5630,2,12870,12870,6426,6311,_wE,6429,4375,_wy]⟩,⟨[AYK,KS,Wy,RY,AYI,ME,NH,Ss,BnD,TJ,Oi],[1,10005,2,2184,2184,6426,_wE,4245,4375,10686,_wy]⟩]
private theorem I44:FQ.AXm 0 FNr=true:=by decide+kernel
private theorem Akz (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx FNr i).rs:=FQ.AYZ e 0 FNr I44 i
private abbrev FNs:List FQ.C:=[⟨[AYK,_rH,KS,Wy,Nw,ME,WM,PG,ZL,UF,Oi],[1,6358,5630,2,_wE,6426,3132,3262,3167,4375,_wy]⟩,⟨[Byr,Afa,lE,XA,WM,Nf],[2,1,1,1,1,1]⟩,⟨[AYK,Adn,KS,Wy,RY,AYI,Nw,ME,WM,PG,UF,Oi],[1,6358,5630,2,3167,3167,_wE,6426,3132,3262,4375,_wy]⟩,⟨[AYK,_rH,KS,Wy,Nw,_rU,ME,WM,PG,UF,Oi],[1,6358,5630,2,_wE,3167,6426,3132,6429,4375,_wy]⟩,⟨[AYK,KS,Wy,ME,XV,WM,NH,PG,UF,Oi],[1,5630,2,6426,12,6311,_wE,6429,4363,_wy]⟩,⟨[AYK,KS,Wy,RY,Afa,Tt,BNp,Nf,UF,Me,Oi],[4,22520,2088,25716,26292,6501,6441,12716,15940,520,4376]⟩,⟨[AYK,KS,Wy,RY,Afa,Tt,AUj,AWL,Nf,Me,Oi],[2,7275,16984,12858,19262,4015,8897,3985,6358,4245,2188]⟩,⟨[AYK,_rH,(_t Nn (_k 1)),KS,Wy,Afa,Nw,Tt,_rV,(_l (_s QX SQ) (_m 2 Nn)),UF,Me,Oi],[1,6358,6334,2368,522,24,_wE,3,3262,3167,3985,130,_wy]⟩,⟨[(_l (_k 1) Nn),(_t OK (_k 0)),Wy,Ol,_rO,_rV,GkA,Me],[2,3,8,4,1,1,1,1]⟩,⟨[AYK,(_l (_k 1) Nn),_rS,_r3,Wy,Afa,Tt,_rO,_rV,GkA,Me,Oi],[3,8042,6418,9537,17506,72,9,3985,23308,4021,4375,3282]⟩,⟨[(_l (_k 1) Nn),_rS,Byr,lE,_rV,GkA,Nf],[2,1,2,1,1,1,1]⟩,⟨[AYK,_rS,Adn,Wy,Afa,Nw,Tt,_rO,_rV,Nf,Me,Oi],[3,2397,8042,17506,72,4021,9,3985,19287,5516,4375,3282]⟩,⟨[AYK,Bpd,vJ,Wy,Afa,Tt,Af2,_rV,Nf,Me,Oi],[1,4021,3222,474,24,3,12,6429,_wE,118,_wy]⟩,⟨[AYK,KS,Wy,_rG,Afa,Tt,Yo,_rQ,ZL,Nf,Me,Oi],[18,20990,152856,80350,75552,9444,80350,8897,115722,39428,38205,19692]⟩,⟨[AYK,(_t Nr (_k 5)),_r3,KS,Wy,_rG,RY,Afa,Tt,Yo,GkB,Me,Oi],[5,35588,15895,4842,60254,23308,32145,83743,14486,23308,8897,15061,5470]⟩,⟨[(_t Nr (_k 5)),C8c,Wy,_rG,Afa,lE,Tt,Ol,Yo,GkB,Nf,Me],[8,10,7,3,48,5,6,3,3,2,5,1]⟩,⟨[AYK,(_t Nr (_k 5)),(_l (_k 6) UC),KS,Wy,_rG,RY,AYI,Nw,Yo,GkB,Nf,Me,Oi],[3,9764,14486,7251,30358,9639,19287,19287,7243,9639,2441,2294,7588,3282]⟩,⟨[(_t Nt (_k 11)),(_l (_k 5) Nr),(_l (_a (_s OK OX) OB) (_m 2 Nt)),(_l (_m 4 Nr) (_s (_a (_s OK OX) OB) (_k 2)))],[2,4,1,1]⟩,⟨[_rS,C8c,_r3,Wy,_rG,Afa,lE,Tt,Yo,_rM],[1,6,3,4,1,16,3,2,1,1]⟩,⟨[_rS,(_t UC (_k 5)),_rG,Afa,lE,Tt,Yo,_rQ,Nf],[5,18,5,48,9,6,5,1,7]⟩,⟨[(_l (_k 11) Nt),_rS,AWM,B52,(_t OK (_k 12)),Fx3,Nw,Fxz,FOq,_rQ],[10,5,3,2,5,64,1,5,4,1]⟩,⟨[_rS,C8c,(_t OK (_k 12)),Fx4,Wy,_rG,lE,ExW,Yo,Nf,Me],[3,2,2,32,4,1,1,2,1,1,1]⟩,⟨[AYK,AWM,B52,(_l (_k 12) OK),Fx3,KS,Wy,RY,AYI,Nw,FOq,_rQ,Oi],[1,3210,12674,4245,104480,9875,2,6429,6429,6337,6530,26,_wy]⟩,⟨[_rS,C8c,Fx4,_rG,lE,ExW,Yo,_rQ,Nf],[5,18,96,5,9,6,5,1,7]⟩,⟨[AYK,(_l (_k 11) Nt),(_l (_k 6) UC),Fx3,KS,Wy,RY,AYI,Nw,Fxz,FOq,_rP,Me,Oi],[3,7970,46616,308448,16890,17506,19287,19287,23308,3985,19278,13771,4375,3282]⟩,⟨[AYK,Fx4,KS,Wy,_rG,RY,AYI,ExW,Yo,_rQ,Nf,Me,Oi],[18,151104,20990,152856,80350,115722,115722,9444,80350,8897,39428,38205,19692]⟩,⟨[AYK,(_l (_k 11) Nt),vJ,Fx3,Wy,_rG,RY,AYI,Fxz,FOq,Yo,_rM,Nf,Oi],[3,25470,14954,246496,60250,1936,19287,19287,12735,15406,1936,15061,9537,3282]⟩,⟨[AYK,vJ,Fx4,Wy,_rG,RY,AYI,ExW,Yo,_rM,Nf,Me,Oi],[6,12928,50368,86540,20852,38574,38574,3148,20852,8897,19074,12735,6564]⟩,⟨[AX5,_rH,KS,Nw,ME,XV,Rj,Qi,ZL,Me,Oi],[2,396,245,198,198,10,71,114,200,21,22]⟩,⟨[AX5,AZH,XA,ME,Ol,Rj,NH,ZL,UF,Me,Oi],[5,520,520,495,191,696,495,500,473,76,55]⟩,⟨[AX5,AZH,tS,ME,Ol,XV,NH,ZL,TJ,_rW,Oi],[43,2503,2503,4257,4257,2443,4257,4300,4532,200,273]⟩,⟨[AX5,KS,QH,ME,Rj,NH,ZL,TJ,Me,Oi],[4,111,114,396,293,396,400,302,99,44]⟩]
private theorem I45:FQ.AXm 0 FNs=true:=by decide+kernel
private theorem Auj (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx FNs i).rs:=FQ.AYZ e 0 FNs I45 i
private abbrev FNt:List FQ.C:=[⟨[AX5,_rH,KS,Nw,ME,WM,Qi,ZL,TJ,Me,Oi],[3,594,596,297,297,61,293,300,15,1,33]⟩,⟨[AX5,KS,ME,WM,WE,NH,ZL,TJ,Me,Oi],[3,303,297,61,293,297,300,312,1,33]⟩,⟨[AX5,KS,ME,Ol,WM,lM,NH,ZL,Me,Oi],[3,596,297,293,61,312,297,300,1,33]⟩,⟨[AX5,AZH,XA,ME,Qi,Ss,Nf,TJ,UF,_rW,Oi],[43,4240,4240,4257,4257,4300,4257,4532,2443,200,273]⟩,⟨[AX5,_rH,Wy,AZH,Nw,tS,ME,XV,Qi,Ss,Nf,_rW],[1,160,273,9,80,9,99,133,372,100,19,11]⟩,⟨[AX5,_rH,KS,Nw,QH,ME,Qi,Ss,TJ,Me,Oi],[3,594,596,297,239,297,293,300,76,1,33]⟩,⟨[AX5,AZH,XA,ME,Ol,NH,Ss,TJ,UF,_rW,Oi],[43,4240,4240,4257,4257,4257,4300,4532,2443,200,273]⟩,⟨[AX5,Wy,AZH,tS,ME,Ol,XV,NH,Ss,TJ,_rW],[1,273,9,9,99,372,133,99,100,80,11]⟩,⟨[AX5,KS,QH,ME,XV,WE,NH,Ss,TJ,Oi],[1,101,79,99,1,99,99,100,124,11]⟩,⟨[AX5,KS,QH,ME,Ol,lM,_rE,NH,Ss,Oi],[1,201,79,99,99,125,1,99,100,11]⟩,⟨[AX5,AZH,XA,ME,Rj,Qi,PG,Nf,UF,Me,Oi],[5,20,20,495,696,191,500,495,473,76,55]⟩,⟨[AX5,AZH,tS,ME,XV,Qi,PG,Nf,TJ,_rW,Oi],[43,6803,6803,4257,2443,4257,4300,4257,4532,200,273]⟩,⟨[AX5,_rH,KS,Nw,_rU,ME,Rj,Qi,PG,Me,Oi],[1,198,110,99,95,99,38,47,100,13,11]⟩,⟨[AX5,AZH,XA,ME,Ol,Rj,NH,PG,UF,Me,Oi],[5,20,20,495,191,696,495,500,473,76,55]⟩,⟨[AX5,AZH,tS,ME,Ol,XV,NH,PG,TJ,_rW,Oi],[43,6803,6803,4257,4257,2443,4257,4300,4532,200,273]⟩,⟨[AX5,_rU,ME,Rj,NH,PG,TJ,UF,Me,Oi],[4,175,396,404,396,400,191,111,99,44]⟩,⟨[AX5,KS,AZH,XA,ME,WM,Qi,PG,Nf,Me,Oi],[3,596,12,12,297,373,293,300,297,1,33]⟩,⟨[AX5,_rH,KS,Nw,_rU,ME,WM,Qi,PG,Me,Oi],[3,594,596,297,285,297,76,293,300,1,33]⟩,⟨[AX5,KS,ME,WM,WE,NH,PG,TJ,Me,Oi],[3,303,297,361,293,297,300,12,1,33]⟩,⟨[AX5,KS,AZH,XA,ME,Ol,WM,NH,PG,Me,Oi],[3,596,12,12,297,293,373,297,300,1,33]⟩,⟨[AX5,AZH,tS,ME,Ol,lM,_rE,NH,PG,_rW,Oi],[31,5359,5359,3069,3069,5483,2443,3069,3100,201,140]⟩,⟨[AX5,KS,_rU,ME,Ol,lM,_rE,NH,PG,Oi],[1,201,121,99,99,125,1,99,100,11]⟩,⟨[DRs,Wy,RY,AZH,Tt,Ol,BNp,_rP,UF,_rW,Oi],[1,15,100,148,31,114,26,1,61,5,6]⟩,⟨[DRs,RY,AZH,Tt,Ol,Z8,AUj,AWL,Me,_rW,Oi],[118,11800,21712,4189,2560,118,8673,3599,2251,253,1045]⟩,⟨[DRs,AZH,Tt,Ol,Z8,_rO,_rV,TJ,Me,_rW,Oi],[177,1416,177,12422,177,3599,17700,4307,1231,293,1654]⟩,⟨[DRs,KS,_rG,AZH,Tt,Z8,Yo,_rM,_rQ,ZL,Me,Oi],[10,376,634,880,110,94,634,119,42,1000,105,110]⟩,⟨[DRs,(_t Pq (_k 11)),KS,Wy,_rG,RY,AZH,(_l (_a (_s OK OX) OB) (_m 128 Pq)),Tt,Yo,_rP,Me,Oi],[5,18816,132,9,373,500,1508,147,251,373,5,126,55]⟩,⟨[DRs,(_l (_k 11) Pq),(_t Py (_k 2)),Wy,RY,(_l Rw (_k 128)),(_l (_m 128 Pq) (_a (_s OK OX) OB)),(_l QX (_m 1024 Py)),Ol,_rM,_rQ,_rP,_rW],[6,83712,825344,3770,600,600,654,806,2232,533,53,112,66]⟩,⟨[DRs,(_l (_k 2) Py),KS,_rG,RY,(_l Rw (_k 128)),(_l (_m 1024 Py) QX),Yo,_rM,_rQ,_rP,Me,Oi],[12,135168,470,742,1200,1200,132,742,171,41,94,126,132]⟩,⟨[AW0,KS,yX,XA,ME,Rj,Ss,Nf,UF,Me,Oi],[4,19625,27732,27732,_wQ,20379,_wQ,16896,10006,3459,2608]⟩,⟨[AW0,_rH,Wy,yX,Nw,tS,ME,XV,Qi,Ss,Nf,_rW],[1,3244,14576,2514,1622,2514,3464,7825,18035,3464,2602,652]⟩,⟨[AW0,_rH,KS,Nw,QH,ME,Rj,Qi,Ss,Me,Oi],[2,16896,26873,8448,5418,6928,19,6890,6928,7,1304]⟩]
private theorem I46:FQ.AXm 0 FNt=true:=by decide+kernel
private theorem BTy (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx FNt i).rs:=FQ.AYZ e 0 FNt I46 i
private abbrev Q1:List FQ.C:=[⟨[AW0,KS,yX,XA,ME,Rj,NH,Ss,UF,Me,Oi],[4,19625,27732,27732,_wQ,20379,16896,_wQ,10006,3459,2608]⟩,⟨[AW0,Wy,yX,tS,ME,Ol,XV,NH,Ss,TJ,_rW],[1,14576,2514,2514,3464,18035,7825,4224,3464,1622,652]⟩,⟨[AW0,KS,QH,ME,Rj,NH,Ss,TJ,Me,Oi],[4,29631,17726,_wQ,_wN,16896,_wQ,10006,3459,2608]⟩,⟨[AW0,_r3,KS,yX,XA,ME,Rj,PG,UF,Me,Oi],[4,16896,19625,20,20,_wQ,20379,_wQ,10006,3459,2608]⟩,⟨[AW0,AX4,KS,yX,Nw,XA,ZL,ME,Rj,Nf,Me,Oi],[4,20012,29631,3870,10006,3870,_wQ,_wQ,_wN,6890,3459,2608]⟩,⟨[AW0,KS,RY,yX,AtS,ME,Rj,Nf,UF,Me,Oi],[4,19625,_wQ,27772,13876,_wQ,20379,16896,10006,3459,2608]⟩,⟨[AW0,AX4,BT2,Aqx,KS,Nw,Rj,XK,Nf,Me,Oi],[4,27752,3870,221696,29631,13876,6503,_wQ,3020,3459,2608]⟩,⟨[AW0,AX4,_rR,KS,Nw,ME,Rj,Qi,PG,Nf,Oi],[1,10,4226,13461,5,3464,4225,3459,3464,4219,652]⟩,⟨[AW0,yX,tS,ME,XV,Qi,PG,Nf,TJ,_rW,Oi],[43,289398,289398,148952,161563,148737,148952,181632,128050,13460,14576]⟩,⟨[AW0,_rH,KS,Nw,_rU,ME,Rj,Qi,PG,Me,Oi],[2,16896,26873,8448,8438,6928,19,6890,6928,7,1304]⟩,⟨[AW0,KS,ME,Rj,NH,PG,TJ,UF,Me,Oi],[4,19645,_wQ,20359,16896,_wQ,20,9986,3459,2608]⟩,⟨[AW0,KS,yX,XA,ME,WM,Ss,Nf,Me,_rW,Oi],[48,34009,332784,332784,166272,203056,166272,202752,41508,_wN,20923]⟩,⟨[AW0,_rH,KS,Nw,QH,ME,Qi,Ss,TJ,Me,Oi],[3,25344,40376,12672,8108,_wT,_wN,_wT,19,1,1956]⟩,⟨[AW0,KS,yX,XA,ME,WM,NH,Ss,Me,_rW,Oi],[48,34009,332784,332784,166272,203056,202752,166272,41508,_wN,20923]⟩,⟨[AW0,KS,QH,ME,XV,WE,NH,Ss,TJ,Oi],[1,10001,2702,3464,1,3459,4224,3464,4230,652]⟩,⟨[AW0,KS,QH,ME,Ol,lM,_rE,NH,Ss,Oi],[1,13461,2702,3464,3459,4231,1,4224,3464,652]⟩,⟨[AW0,_r3,KS,yX,XA,ME,WM,Qi,PG,Me,Oi],[3,12672,40376,15,15,_wT,12691,_wN,_wT,1,1956]⟩,⟨[AW0,AX4,KS,Nw,ZL,ME,WM,Qi,Nf,Me,Oi],[3,20814,40376,10407,_wT,_wT,2284,_wN,2265,1,1956]⟩,⟨[AW0,KS,RY,yX,AtS,ME,WM,Nf,Me,_rW,Oi],[48,34009,166272,333264,166512,166272,203056,202752,41508,_wN,20923]⟩,⟨[AW0,AX4,BT2,Aqx,KS,Nw,WM,XK,Nf,Me,Oi],[4,27752,_wN,221696,29631,13876,6503,_wQ,3020,3459,2608]⟩,⟨[AW0,Aqx,AX4,KS,Nw,WM,Qi,XK,Nf,Me,Oi],[3,166272,20814,40376,10407,2284,_wN,_wT,2265,1,1956]⟩,⟨[AW0,(_l (_k 0) Aqg),AWM,AX4,_rN,KS,RY,Nw,BZI,ME,Qi,GkC,Oi],[1,8452,7,10,1,13461,3464,5,762,3464,3459,4226,652]⟩,⟨[AW0,AX4,_rR,Rj,KS,Nw,ME,Qi,PG,Nf,Oi],[1,10,4226,4225,13461,5,3464,3459,3464,4219,652]⟩,⟨[AW0,_rH,KS,Nw,_rU,ME,WM,Qi,PG,Me,Oi],[3,25344,40376,12672,12657,_wT,19,_wN,_wT,1,1956]⟩,⟨[AW0,KS,ME,WM,WE,NH,PG,TJ,Me,Oi],[3,30003,_wT,12676,_wN,12672,_wT,15,1,1956]⟩,⟨[AW0,KS,yX,XA,ME,WM,WE,NH,PG,Me,Oi],[3,30003,15,15,_wT,12691,_wN,12672,_wT,1,1956]⟩,⟨[AW0,KS,yX,XA,ME,WM,Rj,NH,PG,Me,Oi],[4,29631,20,20,_wQ,10006,_wN,16896,_wQ,3459,2608]⟩,⟨[AW0,KS,yX,XA,ME,Ol,_r6,NH,PG,Me,Oi],[3,40376,15,15,_wT,_wN,12691,12672,_wT,1,1956]⟩,⟨[AW0,yX,tS,ME,Ol,lM,_rE,NH,PG,_rW,Oi],[31,238694,238694,107384,107229,238849,161563,130944,107384,13461,6751]⟩,⟨[AW0,KS,_rU,ME,Ol,lM,_rE,NH,PG,Oi],[1,13461,4226,3464,3459,4231,1,4224,3464,652]⟩,⟨[AW0,RY,yX,Tt,Ol,BNp,Nf,UF,Me,_rW,Oi],[236,817504,829304,205851,478452,204671,996864,539024,84468,66016,87856]⟩,⟨[AW0,KS,RY,yX,Tt,AUj,AWL,Nf,Me,_rW,Oi],[16,58539,55424,91392,18352,37232,18272,67584,13836,1935,8497]⟩]
private theorem Qv:FQ.AXm 0 Q1=true:=by decide+kernel
private theorem Ls (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx Q1 i).rs:=FQ.AYZ e 0 Q1 Qv i
private abbrev Q3:List FQ.C:=[⟨[AW0,_r3,KS,_rO,_rV,WE,TJ,Me,Oi],[3,12672,19611,2284,_wT,_wN,2299,1,1956]⟩,⟨[_rS,_rH,AWM,BT2,Wy,Nw,_rO,Me],[3,2,1,3,4,1,1,1]⟩,⟨[AW0,_rH,AWM,_rR,Aqx,KS,Nw,_rO,WE,XK,Oi],[1,8460,6,1,55424,_wM,4230,761,3459,3464,652]⟩,⟨[AW0,BnE,KS,_rO,_rV,WE,_rT,Nf,Me,Oi],[3,36784,17312,2284,12691,_wN,2299,12672,1,1956]⟩,⟨[AW0,AVN,_r3,KS,_rO,_rV,lM,Me,Oi],[3,_wN,12672,19611,2284,_wT,2299,1,1956]⟩,⟨[AW0,Adn,AVN,AWM,Aqx,KS,Nw,_rO,XK,Me,Oi],[3,25382,_wN,19,166272,30003,12691,2284,_wT,1,1956]⟩,⟨[AW0,AVN,BnE,KS,_rO,_rV,_rT,Nf,Me,Oi],[3,_wN,36784,17312,2284,12691,2299,12672,1,1956]⟩,⟨[AW0,Adn,BCz,Aqx,KS,Nw,Ol,Z8,_rO,XK,Oi],[1,8460,1,55424,13455,4230,3453,6,761,3464,652]⟩,⟨[AW0,BnE,KS,Ol,_rO,_rV,_rT,Nf,Me,Oi],[3,36784,27685,_wN,2284,12691,2299,12672,1,1956]⟩,⟨[AW0,vJ,Ol,_rO,_rV,Nf,TJ,Me,Oi],[3,29984,_wN,2284,_wT,12672,2299,1,1956]⟩,⟨[AW0,KS,_rG,yX,Tt,Yo,_rM,_rQ,ZL,Nf,Me,Oi],[36,283994,76042,106944,13368,76042,17415,3503,124704,145058,13716,23472]⟩,⟨[AW0,KS,_rG,RY,yX,Tt,Ol,Yo,EcY,Nf,Me,Oi],[5,37681,12691,17320,5290,8062,367,12691,4654,21120,4232,3260]⟩,⟨[_rS,(_t UC (_k 43)),_rG,yX,lE,Tt,Yo,_rQ,Nf],[5,18,5,48,9,6,5,1,7]⟩,⟨[AW0,_rS,D5D,DHA,RY,Nw,DHB,Z8,_rQ,WE,BGN,B2F,_rW],[4,72140,25496,991872,_wQ,12748,7749,8372,6260,5464,23912,31147,2608]⟩,⟨[AW0,_rS,DHC,_rG,RY,DRp,Yo,_rM,_rQ,BGN,B2F,Nf,_rW],[36,692246,863616,42986,124704,6747,42986,31131,58711,215208,280323,34642,23472]⟩,⟨[AW0,_rS,D5D,DHA,RY,Nw,DHB,Z8,BPV,BPW,_rP,BGN,B2F,_rW],[4,40840,138176,5799552,_wQ,69088,45309,13836,31300,31300,38356,23912,31147,2608]⟩,⟨[AW0,_rS,DHC,RY,DRp,Yo,_rM,_rQ,Af0,BGN,B2F,Nf,_rW],[36,692246,863616,124704,6747,42986,31131,58711,42986,215208,280323,34642,23472]⟩,⟨[AW0,KS,_rG,RY,yX,Yo,_rM,_rQ,DdO,Nf,Me,Oi],[36,283994,76042,124704,89184,76042,17415,3503,13368,145058,13716,23472]⟩,⟨[AW0,vJ,DHA,Wy,_rG,RY,DHB,Yo,_rM,BGN,B2F,Nf,Oi],[12,103096,45952,26204,16916,41568,359,16916,16928,9144,7377,50688,7824]⟩,⟨[AW0,DHC,Wy,RY,DRp,Ol,_rM,_rQ,BGN,B2F,Nf,_rW],[12,287872,302392,41568,2249,216420,31870,12406,71736,93441,25876,7824]⟩,⟨[AW0,vJ,_rG,RY,yX,Yo,_rM,_rQ,DdO,Nf,Me,Oi],[36,283994,76042,124704,89184,76042,17415,3503,13368,145058,13716,23472]⟩,⟨[_r1,_rH,KS,Nw,ME,Rj,Qi,ZL,TJ,Me,Oi],[2,1052,1461,526,1028,311,546,1030,514,363,44]⟩,⟨[_r1,_rL,XA,ME,Rj,Qi,Ss,Nf,UF,Me,Oi],[5,5175,5175,2570,3588,523,2575,1315,2179,1118,110]⟩,⟨[_r1,KS,RY,_r8,ME,XV,Qi,lM,Ss,Nf,Oi],[1,1612,152,152,514,389,999,494,363,263,22]⟩,⟨[_r1,KS,_rL,tS,ME,Qi,_rE,Ss,BMZ,Nf,_rW],[1,1319,24,24,514,999,653,515,1059,263,22]⟩,⟨[_r1,KS,RY,_r8,ME,XV,Qi,BgB,Ss,Nf,Oi],[1,1118,152,152,514,883,999,494,363,263,22]⟩,⟨[_r1,KS,RY,_r8,ME,XV,Qi,lM,Ss,BSX,Nf],[1,1612,152,152,514,389,999,494,363,22,263]⟩,⟨[_r1,KS,RY,_r8,ME,XV,Qi,BgB,Ss,BSX,Nf],[1,1118,152,152,514,883,999,494,363,22,263]⟩,⟨[_r1,_rH,KS,_rL,Nw,tS,ME,XV,Qi,Ss,Fx5,TJ],[1,526,1172,288,263,288,514,829,999,515,22,231]⟩,⟨[_r1,_rH,KS,Nw,QH,ME,Rj,Ss,TJ,Me,Oi],[4,2104,1011,1052,2606,2056,1441,2060,482,999,88]⟩,⟨[_r1,_rH,KS,Nw,ME,WM,Qi,ZL,TJ,Me,Oi],[3,1578,3280,789,1542,311,1441,1545,771,389,66]⟩,⟨[_r1,KS,_rL,XA,ME,WM,Qi,Ss,Nf,Me,Oi],[3,3280,3105,3105,1542,1871,1441,1545,789,389,66]⟩]
private theorem RK:FQ.AXm 0 Q3=true:=by decide+kernel
private theorem L8 (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx Q3 i).rs:=FQ.AYZ e 0 Q3 RK i
private abbrev Q4:List FQ.C:=[⟨[_r1,_rH,KS,_rL,Nw,tS,ME,Qi,Ss,BnD,TJ,_rW],[1,526,1319,24,263,24,514,999,515,653,796,22]⟩,⟨[_r1,_rH,KS,Nw,QH,ME,Qi,Ss,TJ,Me,Oi],[3,1578,3280,789,1234,1542,1441,1545,1082,389,66]⟩,⟨[_r1,KS,ME,WE,NH,Ss,ZL,TJ,Me,Oi],[3,1839,1542,1441,789,311,1234,1871,389,66]⟩,⟨[_r1,KS,ME,Ol,lM,_rE,NH,Ss,ZL,Oi],[1,2001,514,999,883,389,263,363,152,22]⟩,⟨[_r1,KS,_rL,XA,ME,Ol,NH,Ss,TJ,Me,Oi],[3,3280,1234,1234,1542,1441,789,1545,1871,389,66]⟩,⟨[Wy,_rL,tS,Ol,XV,BSY],[1,1,1,1,1,1]⟩,⟨[_r1,KS,RY,_r8,ME,XV,WE,NH,lM,Ss,Oi],[1,613,152,152,514,389,999,263,494,363,22]⟩,⟨[_r1,KS,_rL,tS,ME,WE,NH,_rE,Ss,BMZ,_rW],[1,320,24,24,514,999,263,653,515,1059,22]⟩,⟨[_r1,KS,RY,_r8,ME,XV,WE,NH,BgB,Ss,Oi],[1,119,152,152,514,883,999,263,494,363,22]⟩,⟨[_r1,_rL,tS,ME,Ol,XV,NH,BSY,Ss,BMZ,Oi],[1,1460,1460,514,999,2001,263,1612,515,494,22]⟩,⟨[_r1,KS,_rL,tS,ME,WE,NH,Ss,BnD,TJ,_rW],[1,320,24,24,514,999,263,515,653,1059,22]⟩,⟨[_r1,RY,_r8,ME,XV,WE,NH,BAE,Ss,B2G,Oi],[1,152,152,514,1002,999,263,119,363,613,22]⟩,⟨[_r1,RY,_r8,ME,XV,WE,NH,Ss,vJ,TJ,Oi],[1,152,152,514,389,999,263,363,613,494,22]⟩,⟨[_r1,KS,RY,_r8,ME,XV,WE,NH,lM,Ss,BSX],[1,613,152,152,514,389,999,263,494,363,22]⟩,⟨[_r1,KS,ME,WE,NH,_rE,Ss,BSX,BMZ,_rW],[1,413,514,999,263,617,515,3,1035,19]⟩,⟨[_r1,KS,RY,_r8,ME,XV,WE,NH,BgB,Ss,BSX],[1,119,152,152,514,883,999,263,494,363,22]⟩,⟨[_r1,_rL,tS,ME,Ol,XV,NH,BSY,Ss,BSX,BMZ],[1,1460,1460,514,999,2001,263,1612,515,22,494]⟩,⟨[_r1,RY,_r8,ME,XV,WE,NH,BAE,Ss,BSX,B2G],[1,152,152,514,1002,999,263,119,363,22,613]⟩,⟨[_r1,RY,_r8,ME,XV,WE,NH,Ss,BSX,vJ,TJ],[1,152,152,514,389,999,263,363,22,613,494]⟩,⟨[_r1,KS,_rL,tS,ME,XV,WE,NH,Ss,Fx5,TJ],[1,173,288,288,514,829,999,263,515,22,494]⟩,⟨[_r1,KS,_rL,tS,ME,Ol,lM,_rE,NH,Ss,_rW],[1,1319,24,24,514,999,1059,653,263,515,22]⟩,⟨[_r1,KS,QH,ME,XV,WE,NH,Ss,TJ,Oi],[1,613,152,514,389,999,263,515,494,22]⟩,⟨[_r1,KS,QH,ME,Ol,lM,_rE,NH,Ss,Oi],[1,2001,152,514,999,883,389,263,515,22]⟩,⟨[_r1,_rH,KS,Nw,ME,Rj,PG,ZL,TJ,Me,Oi],[4,2104,1011,1052,2056,1441,546,1514,482,999,88]⟩,⟨[_r1,Byt,KS,RY,_r8,Nw,ME,Rj,PG,UF,Me,Oi],[4,2104,529,1032,1032,1052,2056,1923,1028,482,999,88]⟩,⟨[_r1,_rH,KS,_rL,Nw,tS,ME,XV,Qi,PG,TJ,Oi],[1,526,1612,878,263,878,514,389,999,515,231,22]⟩,⟨[_r1,_rH,KS,Nw,_rU,ME,Rj,PG,UF,Me,Oi],[4,2104,529,1052,1032,2056,1923,2060,482,999,88]⟩,⟨[_r1,KS,ME,Rj,NH,PG,ZL,TJ,Me,Oi],[4,1011,2056,1441,1052,546,1514,1534,999,88]⟩,⟨[_r1,_rS,_rL,XA,ME,Rj,NH,PG,UF,Me,Oi],[4,523,20,20,2056,2975,1052,2060,1534,999,88]⟩,⟨[_r1,vJ,_rL,XA,ME,Ol,Rj,NH,PG,UF,Oi],[1,1118,5,5,514,999,494,263,515,883,22]⟩,⟨[_r1,KS,_rL,tS,ME,Ol,XV,Rj,NH,PG,Oi],[1,1118,878,878,514,999,883,494,263,515,22]⟩,⟨[_r1,_rU,ME,Rj,NH,PG,TJ,UF,Me,Oi],[4,503,2056,2452,1052,2060,523,1011,999,88]⟩]
private theorem Rd:FQ.AXm 0 Q4=true:=by decide+kernel
private theorem LP (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx Q4 i).rs:=FQ.AYZ e 0 Q4 Rd i
private abbrev Q6:List FQ.C:=[⟨[_r1,Byt,KS,RY,_r8,Nw,ME,WM,Qi,PG,Me,Oi],[3,1578,3280,774,774,789,1542,1082,1441,771,389,66]⟩,⟨[_r1,_rH,KS,Nw,_rU,ME,WM,Qi,PG,Me,Oi],[3,1578,3280,789,774,1542,1082,1441,1545,389,66]⟩,⟨[_r1,KS,ME,WM,WE,NH,PG,TJ,Me,Oi],[3,1839,1542,1856,1441,789,1545,15,389,66]⟩,⟨[_r1,KS,ME,Ol,WM,lM,NH,ZL,Me,Oi],[3,3280,1542,1441,311,1560,789,1545,389,66]⟩,⟨[_r1,KS,_rL,XA,ME,WM,WE,NH,PG,Me,Oi],[3,1839,15,15,1542,1871,1441,789,1545,389,66]⟩,⟨[_r1,KS,_rL,XA,ME,WM,Rj,NH,PG,Me,Oi],[4,1011,20,20,2056,1534,1441,1052,2060,999,88]⟩,⟨[_r1,KS,_rL,XA,ME,Ol,_r6,NH,PG,Me,Oi],[3,3280,15,15,1542,1441,1871,789,1545,389,66]⟩,⟨[_r1,KS,_rL,tS,ME,Ol,lM,_rE,NH,PG,Oi],[1,2001,878,878,514,999,883,389,263,515,22]⟩,⟨[_r1,KS,_rU,ME,Ol,lM,_rE,NH,PG,Oi],[1,2001,878,514,999,883,389,263,515,22]⟩,⟨[_r1,KS,RY,_rL,Tt,Z8,AUj,AWL,Nf,Me,Oi],[2,915,1030,1554,323,546,729,311,1072,363,44]⟩,⟨[_r1,RY,_rL,Tt,Ol,DdH,Nf,UF,Me,_rW,Oi],[59,30385,217887,31034,36997,30680,15517,18349,5486,988,310]⟩,⟨[_r1,_r3,KS,_rL,Tt,_rO,_rV,WE,TJ,Me,Oi],[3,789,294,24,3,311,1545,1441,326,389,66]⟩,⟨[_r1,_rR,KS,_rL,Tt,Af2,_rV,WE,Nf,Me,Oi],[1,326,424,8,1,5,515,915,263,21,22]⟩,⟨[_r1,Bpd,vJ,_rL,Tt,Af2,_rV,WE,Nf,Me,Oi],[1,326,424,8,1,5,515,915,263,21,22]⟩,⟨[_r1,Adn,AVN,KS,_rL,Nw,Tt,_rO,_rV,Nf,Me,Oi],[3,652,1441,294,24,326,3,311,1545,463,389,66]⟩,⟨[_r1,Adn,BCz,D5A,KS,_rL,Nw,Tt,Z8,Af2,BPZ,Nf,Oi],[1,988,389,2060,1002,8,494,1,999,26,515,768,22]⟩,⟨[_r1,Byt,(_t AZ3 (_k 2)),KS,_rL,Nw,Tt,Ol,Z8,_rO,BPZ,Me,Oi],[3,3742,6180,2198,24,1871,3,359,1082,311,1545,389,66]⟩,⟨[_r1,(_l (_k 2) AZ3),KS,_rL,Tt,Ol,_rO,_rV,BMa,Nf,Me,Oi],[3,1304,1409,24,3,1441,311,1871,326,789,389,66]⟩,⟨[_r1,vJ,_rL,Tt,Ol,_rO,_rV,lM,Nf,Me,Oi],[3,1735,24,3,1441,311,1545,326,789,389,66]⟩,⟨[_r1,KS,_rG,_rL,Tt,Yo,_rM,_rQ,ZL,Nf,Me,Oi],[4,1202,1250,1280,160,1250,273,71,2060,910,726,88]⟩,⟨[_r1,BKB,_r3,KS,Wy,_rG,RY,_rL,Tt,Yo,BLO,Me,Oi],[5,5832,1315,1194,93,1871,2575,6801,1172,1871,729,1272,110]⟩,⟨[_r1,BKB,C8Z,KS,_rG,RY,_r8,Nw,Yo,WE,BLO,Nf,Me,Oi],[3,1624,1172,1068,771,1545,1545,586,771,413,203,203,646,66]⟩,⟨[_r1,BKB,C8Z,KS,RY,Nw,Tt,Ol,Yo,Af0,BLO,Nf,Me,Oi],[16,11408,4534,6697,8240,2267,1030,1516,4627,4627,1426,1941,3617,352]⟩,⟨[_r1,BKB,vJ,Wy,_rG,RY,_rL,Tt,Yo,BLO,Nf,Me,Oi],[5,5832,1194,93,1871,2575,6801,1172,1871,729,1315,1272,110]⟩,⟨[_r1,Bh6,CDu,BMX,KS,RY,_r8,Nw,Aw9,Z8,_rQ,WE,Oi],[5,4992,1815,85568,4880,2575,2575,2496,2674,1233,26,3762,110]⟩,⟨[_r1,AuH,KS,_rG,RY,_r8,AMM,Yo,_rM,_rQ,Nf,Me,Oi],[4,5120,1202,1250,2060,2060,160,1250,273,71,910,726,88]⟩,⟨[_r1,Bh6,CDu,AVN,BMX,KS,RY,_r8,Nw,Aw9,Z8,BPV,BPW,Oi],[1,1092,363,716,18112,1002,515,515,546,566,283,26,26,22]⟩,⟨[_r1,AVN,AuH,KS,RY,_r8,AMM,Yo,_rQ,Af0,Nf,Me,Oi],[2,546,2560,510,1030,1030,80,716,81,716,364,363,44]⟩,⟨[_r1,BT3,Ap0,BMX,KS,RY,_r8,B2J,Aw9,Yo,_rM,Af0,Nf,Oi],[1,1452,697,14208,578,515,515,363,444,35,424,35,263,22]⟩,⟨[_r1,Ap0,AuH,KS,RY,_r8,AMM,Yo,_rM,Af0,Nf,Me,Oi],[2,426,2560,672,1030,1030,80,554,243,554,526,363,44]⟩,⟨[_r1,BT3,vJ,BMX,Wy,_rG,RY,_r8,B2J,Aw9,Yo,_rM,Nf,Oi],[1,1452,578,14208,697,35,515,515,363,444,35,424,263,22]⟩,⟨[_r1,vJ,AuH,Wy,_rG,RY,_r8,AMM,Yo,_rM,Nf,Me,Oi],[2,672,2560,426,554,1030,1030,80,554,243,526,363,44]⟩]
private theorem Re:FQ.AXm 0 Q6=true:=by decide+kernel
private theorem Lx (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx Q6 i).rs:=FQ.AYZ e 0 Q6 Re i
private abbrev Q7:List FQ.C:=[⟨[_r7,_rH,KS,Nw,ME,Rj,Qi,ZL,TJ,Me,Oi],[1,46430,73486,_wv,_wz,13356,25903,_wH,19353,17473,521]⟩,⟨[_r7,qW,XA,ME,Rj,Qi,Ss,Nf,UF,Me,Oi],[5,425655,425655,212810,310538,5843,212815,116075,151004,118283,2605]⟩,⟨[_r7,KS,RY,ASC,ME,XV,Qi,lM,Ss,Nf,_rW],[1,134331,3449,3449,_wz,45315,_wF,36367,39114,_wv,521]⟩,⟨[_r7,KS,RY,ASC,ME,Qi,_rE,Ss,BMZ,Nf,_rW],[1,179646,3449,3449,_wz,_wF,45315,39114,81682,_wv,521]⟩,⟨[_r7,KS,RY,ASC,ME,XV,Qi,BgB,Ss,Nf,_rW],[1,97964,3449,3449,_wz,81682,_wF,36367,39114,_wv,521]⟩,⟨[_r7,_rH,KS,qW,Nw,tS,ME,XV,Qi,Ss,Fx5,TJ],[1,46430,146314,2803,_wv,2803,_wz,49483,_wF,_wH,521,15236]⟩,⟨[_r7,_rH,KS,Nw,QH,ME,Rj,Ss,TJ,Me,Oi],[4,185720,112623,92860,222058,170248,131133,170252,25606,_wF,2084]⟩,⟨[_r7,_rH,KS,Nw,ME,Qi,Ss,ZL,TJ,Me,Oi],[1,46430,104650,_wv,_wz,43711,8904,33659,28257,13021,521]⟩,⟨[_r7,KS,qW,XA,ME,WM,Qi,Ss,Nf,Me,Oi],[1,104650,85131,85131,_wz,51472,43711,_wH,_wv,13021,521]⟩,⟨[_r7,_rH,KS,RY,ASC,Nw,ME,Qi,Ss,BnD,TJ,_rW],[1,46430,179646,3449,3449,_wv,_wz,_wF,39114,45315,58467,521]⟩,⟨[_r7,_rH,KS,Nw,QH,ME,Qi,Ss,TJ,Me,Oi],[1,46430,104650,_wv,33659,_wz,43711,_wH,28257,13021,521]⟩,⟨[_r7,KS,ME,WE,NH,Ss,ZL,TJ,Me,Oi],[1,60939,_wz,43711,_wv,8904,33659,51472,13021,521]⟩,⟨[_r7,KS,ME,Ol,lM,_rE,NH,Ss,ZL,Oi],[1,195797,_wz,_wF,77514,39063,_wv,34946,7617,521]⟩,⟨[_r7,KS,qW,XA,ME,Ol,NH,Ss,TJ,UF,Oi],[1,156734,46680,46680,_wz,_wF,_wv,_wH,38451,39063,521]⟩,⟨[Wy,qW,tS,Ol,XV,BSY],[1,1,1,1,1,1]⟩,⟨[_r7,KS,RY,ASC,ME,XV,WE,NH,lM,Ss,_rW],[1,38536,3449,3449,_wz,45315,_wF,_wv,36367,39114,521]⟩,⟨[_r7,KS,RY,ASC,ME,WE,NH,_rE,Ss,BMZ,_rW],[1,83851,3449,3449,_wz,_wF,_wv,45315,39114,81682,521]⟩,⟨[_r7,KS,RY,ASC,ME,XV,WE,NH,BgB,Ss,_rW],[1,2169,3449,3449,_wz,81682,_wF,_wv,36367,39114,521]⟩,⟨[_r7,KS,RY,ASC,ME,WE,NH,Ss,BnD,TJ,_rW],[1,83851,3449,3449,_wz,_wF,_wv,39114,45315,81682,521]⟩,⟨[_r7,RY,ASC,ME,XV,WE,NH,BAE,Ss,B2G,Oi],[1,7617,7617,_wz,100002,_wF,_wv,22488,34946,60939,521]⟩,⟨[_r7,RY,ASC,ME,XV,WE,NH,Ss,vJ,TJ,Oi],[1,7617,7617,_wz,39063,_wF,_wv,34946,60939,38451,521]⟩,⟨[_r7,RY,ASC,ME,XV,WE,NH,BAE,Ss,BSX,B2G],[1,7617,7617,_wz,100002,_wF,_wv,22488,34946,521,60939]⟩,⟨[_r7,RY,ASC,ME,XV,WE,NH,Ss,BSX,vJ,TJ],[1,7617,7617,_wz,39063,_wF,_wv,34946,521,60939,38451]⟩,⟨[_r7,KS,qW,tS,ME,XV,WE,NH,Ss,Fx5,TJ],[1,50519,2803,2803,_wz,49483,_wF,_wv,_wH,521,38451]⟩,⟨[_r7,KS,RY,ASC,ME,Ol,lM,_rE,NH,Ss,_rW],[1,179646,3449,3449,_wz,_wF,81682,45315,_wv,39114,521]⟩,⟨[_r7,KS,QH,ME,XV,WE,NH,Ss,TJ,Oi],[1,60939,7617,_wz,39063,_wF,_wv,_wH,38451,521]⟩,⟨[_r7,KS,QH,ME,Ol,lM,_rE,NH,Ss,Oi],[1,195797,7617,_wz,_wF,77514,39063,_wv,_wH,521]⟩,⟨[_r7,_rH,KS,Nw,ME,Rj,PG,ZL,UF,Me,Oi],[4,185720,87017,92860,170248,156739,77412,92840,25606,_wF,2084]⟩,⟨[_r7,BD6,KS,RY,ASC,Nw,ME,Rj,PG,UF,Me,Oi],[4,185720,87017,92840,92840,92860,170248,156739,77412,25606,_wF,2084]⟩,⟨[_r7,KS,qW,tS,ME,XV,Qi,PG,Nf,TJ,_rW],[1,134331,81677,81677,_wz,45315,_wF,_wH,_wv,36367,521]⟩,⟨[_r7,_rH,KS,Nw,_rU,ME,Rj,PG,UF,Me,Oi],[4,185720,87017,92860,92840,170248,156739,170252,25606,_wF,2084]⟩,⟨[_r7,ME,Rj,NH,PG,ZL,TJ,UF,Me,Oi],[4,170248,243756,92860,164429,5823,5843,112623,_wF,2084]⟩]
private theorem Rf:FQ.AXm 0 Q7=true:=by decide+kernel
private theorem L5 (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx Q7 i).rs:=FQ.AYZ e 0 Q7 Rf i
private abbrev Q8:List FQ.C:=[⟨[_r7,_rS,qW,XA,ME,Rj,NH,PG,UF,Me,Oi],[4,5843,20,20,170248,249599,92860,170252,118466,_wF,2084]⟩,⟨[_r7,vJ,qW,XA,ME,Ol,Rj,NH,PG,UF,Oi],[1,118283,5,5,_wz,_wF,38451,_wv,_wH,77514,521]⟩,⟨[_r7,KS,qW,tS,ME,Ol,XV,Rj,NH,PG,_rW],[1,97964,81677,81677,_wz,_wF,81682,36367,_wv,_wH,521]⟩,⟨[_r7,_rU,ME,Rj,NH,PG,TJ,UF,Me,Oi],[4,5823,170248,243756,92860,170252,5843,112623,_wF,2084]⟩,⟨[_r7,_rH,KS,Nw,ME,WM,Qi,PG,ZL,Me,Oi],[1,46430,104650,_wv,_wz,28257,43711,19353,23210,13021,521]⟩,⟨[_r7,BD6,KS,RY,ASC,Nw,ME,WM,Qi,PG,Me,Oi],[1,46430,104650,23210,23210,_wv,_wz,28257,43711,19353,13021,521]⟩,⟨[_r7,_rH,KS,Nw,_rU,ME,WM,Qi,PG,Me,Oi],[1,46430,104650,_wv,23210,_wz,28257,43711,_wH,13021,521]⟩,⟨[_r7,KS,ME,WM,WE,NH,PG,TJ,Me,Oi],[1,60939,_wz,51467,43711,_wv,_wH,5,13021,521]⟩,⟨[_r7,KS,ME,Ol,WM,lM,NH,ZL,Me,Oi],[1,104650,_wz,43711,8904,42568,_wv,_wH,13021,521]⟩,⟨[_r7,KS,qW,XA,ME,WM,WE,NH,PG,Me,Oi],[1,60939,5,5,_wz,51472,43711,_wv,_wH,13021,521]⟩,⟨[_r7,KS,qW,XA,ME,WM,Rj,NH,PG,Me,Oi],[4,112623,20,20,170248,118466,131133,92860,170252,_wF,2084]⟩,⟨[_r7,KS,qW,XA,ME,Ol,_r6,NH,PG,Me,Oi],[1,104650,5,5,_wz,43711,51472,_wv,_wH,13021,521]⟩,⟨[_r7,KS,qW,tS,ME,Ol,lM,_rE,NH,PG,_rW],[1,179646,81677,81677,_wz,_wF,81682,45315,_wv,_wH,521]⟩,⟨[_r7,KS,_rU,ME,Ol,lM,_rE,NH,PG,Oi],[1,195797,77509,_wz,_wF,77514,39063,_wv,_wH,521]⟩,⟨[_r7,KS,RY,qW,Tt,Z8,AUj,AWL,Nf,Me,_rW],[1,25180,_wH,64333,13362,17567,29212,13356,40782,19557,521]⟩,⟨[_r7,RY,qW,Tt,Ol,Z8,DdH,Nf,UF,Me,_rW],[1,_wH,298029,42574,4032,66959,42568,90174,26712,6201,521]⟩,⟨[_r7,_r3,KS,qW,Tt,_rO,_rV,WE,TJ,Me,Oi],[1,_wv,18376,8,1,8904,_wH,43711,8909,13021,521]⟩,⟨[_r7,_rR,KS,qW,Tt,Af2,_rV,WE,Nf,Me,Oi],[1,26727,45103,8,1,5,_wH,79347,_wv,4112,521]⟩,⟨[_r7,_rH,vJ,qW,Nw,Tt,_rO,_rV,WE,Nf,Me,Oi],[1,17818,18376,8,8909,1,8904,_wH,43711,14306,13021,521]⟩,⟨[_r7,Adn,AVN,KS,qW,Nw,Tt,_rO,_rV,Nf,Me,Oi],[1,17818,43711,18376,8,8909,1,8904,_wH,14306,13021,521]⟩,⟨[_r7,Adn,BCz,Bys,KS,qW,Nw,Tt,Ol,Z8,Af2,Bvf,Oi],[1,76902,39063,340504,180561,8,38451,1,80559,15236,4117,_wH,521]⟩,⟨[_r7,Byq,KS,qW,Tt,Ol,_rO,_rV,Bvd,Nf,Me,Oi],[1,71272,53178,8,1,43711,8904,51472,8909,_wv,13021,521]⟩,⟨[_r7,vJ,qW,Tt,Ol,_rO,_rV,lM,Nf,Me,Oi],[1,62087,8,1,43711,8904,_wH,8909,_wv,13021,521]⟩,⟨[_r7,KS,_rG,qW,Tt,Yo,_rM,_rQ,ZL,Nf,Me,Oi],[36,1284166,909638,1043904,130488,909638,233127,39139,1532268,757462,629028,18756]⟩,⟨[_r7,BkX,KS,_rG,RY,qW,Tt,Ol,Yo,Bve,Nf,Me,Oi],[5,934784,162946,154416,212815,555361,96022,12667,154416,58424,116075,116577,2605]⟩,⟨[_r7,Bpb,Bpf,(_t ANL (_k 12)),KS,_rG,RY,ASC,lE,CAA,Yo,WE,Nf,Oi],[1,8222,60344,203184,100002,21281,_wH,_wH,4111,25398,21281,_wF,27326,521]⟩,⟨[_r7,Bpb,(_l (_k 12) ANL),_rG,RY,ASC,lE,Ajq,Yo,_rM,_rQ,Nf,_rW,Oi],[68,9422712,20324288,3261234,2894284,2894284,4711356,2540536,3261234,1628515,907063,4475850,20526,14902]⟩,⟨[_r7,AtR,Bpe,AVa,KS,RY,ASC,Nw,Ajq,Apz,Z8,_rQ,WE,Oi],[5,1397840,462636,23619968,304695,212815,212815,231318,174730,369062,193369,39063,285606,2605]⟩,⟨[_r7,Ay4,KS,_rG,RY,ASC,AmR,Yo,_rM,_rQ,Nf,Me,Oi],[36,8351232,1284166,909638,1532268,1532268,130488,909638,233127,39139,757462,629028,18756]⟩,⟨[_r7,AtR,Bpe,AVa,KS,RY,ASC,Nw,Ajq,Apz,Z8,BPV,BPW,_rW,Oi],[20,5747072,4760400,158217728,1924617,851260,851260,2380200,718384,2472152,1915900,810456,810456,2433,7987]⟩,⟨[_r7,Ay4,KS,RY,ASC,AmR,Yo,_rM,_rQ,Af0,Nf,Me,Oi],[36,8351232,1284166,1532268,1532268,130488,909638,233127,39139,909638,757462,629028,18756]⟩,⟨[_r7,AtR,vJ,AVa,Wy,RY,ASC,Ajq,Apz,_rM,_rQ,Nf,Oi],[1,279568,60939,2750080,58417,_wH,_wH,34946,42970,38553,102,23011,521]⟩]
private theorem Rh:FQ.AXm 0 Q8=true:=by decide+kernel
private theorem M5 (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx Q8 i).rs:=FQ.AYZ e 0 Q8 Rh i
private abbrev Q9:List FQ.C:=[⟨[_r7,vJ,Ay4,_rG,RY,ASC,AmR,Yo,_rM,_rQ,Nf,Me,Oi],[36,1284166,8351232,909638,1532268,1532268,130488,909638,233127,39139,757462,629028,18756]⟩]
private theorem Rt:FQ.AXm 0 Q9=true:=by decide+kernel
private theorem Rv (e:List Int) (i:Nat):FQ.AOU e (FQ.ANx Q9 i).rs:=FQ.AYZ e 0 Q9 Rt i
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
private theorem K9 {a b:ℤ} (h:a=b):b<=a/\ a<=b:=⟨h.ge,h.le⟩
private theorem Kj {a b:ℤ} (h:a=b):a<=b/\ b<=a:=⟨h.le,h.ge⟩
private theorem L9 {x:ℤ} (h:x % 2=0):x<=2*(x/2)/\ 2*(x/2)<=x:=by omega
private theorem LR {k i:ℤ} (h: -i<=k):0<=k+i:=by omega
private theorem K7 {v i b k w:ℤ} (so:4*v -3*i+b<=2*k -w) (bn:0<=b):
    4*v -3*i<=2*k -w:=by omega
private theorem LI {i v e:ℤ} (ii:0<=i) (iv:i+v<=1) (vn:0<=v) (en:0<=e)
    (ve:v=1 ->e=1):v<=e:=by omega
private theorem Md {k r w d:ℤ} (zl: -(k -r+w)<=d \/k -r+w<=d):
    r -k -w<=d \/k -r+w<=d:=by omega
private theorem Mo {i v r w k:ℤ} (ii:0<=i) (iv:i+v<=1) (vn:0<=v)
    (z3:v=1 ->2<=r/\ w<=0/\ (w<0 ->1 -w<=k)):v<=0 \/2<=r/\ w<=0:=by omega
private theorem Mx {i v r w k:ℤ} (ii:0<=i) (iv:i+v<=1) (vn:0<=v)
    (z3:v=1 ->2<=r/\ w<=0/\ (w<0 ->1 -w<=k)):v<=0 \/0<=w \/1 -w<=k:=by omega
private theorem N0 {i v r:ℤ} (ii:0<=i) (iv:i+v<=1) (vn:0<=v)
    (vr:v=1 ->2<=r):v<=0 \/2<=r:=by omega
private theorem N1 {i v a:ℤ} (ii:0<=i) (iv:i+v<=1) (vn:0<=v)
    (va:v=1 ->a=1):v<=0 \/a<=1/\ 1<=a:=by omega
private theorem Qn {a c:ℤ} (h:2*c∣a):a<=2*c*(a/(2*c))/\ 2*c*(a/(2*c))<=a:=by
  have:=Int.mul_ediv_cancel' h;omega
private theorem Mc {t h:ℤ} (s:t<= -h \/h<=t \/t=0):
    t<= -h \/h<=t \/t<=0/\ 0<=t:=by
  rcases s with h1 | h2 | h3
  . exact Or.inl h1
  . exact Or.inr (Or.inl h2)
  . exact Or.inr (Or.inr ⟨h3.le,h3.ge⟩)
private theorem N5 {i v:ℤ} (ii:0<=i) (iv:i+v<=1) (vn:0<=v):
    i=0/\ v=0 \/i=0/\ v=1 \/i=1/\ v=0:=by omega
private theorem N6 {e:ℤ} (en:0<=e) (eu:e<=1):e=0 \/e=1:=by omega
private theorem Mp {i v e:ℤ} (ii:0<=i) (iv:i+v<=1) (vn:0<=v) (en:0<=e) (eu:e<=1)
    (nd:i=1 \/v=1 ->e=0):i+v<=0 \/e<=0:=by omega
private theorem N2 {r w k:ℤ} (sh:r=1 ->w=1 ->k<=1):
    r<=0 \/2<=r \/w<=0 \/2<=w \/k<=1:=by omega
private theorem MZ {k w:ℤ} (z:w<0 -> -w<=k):0<=w \/ -w<=k:=by omega
private theorem M9 {d t h c:ℤ} (p:d<0 ->2*h∣t -h) (hc:h=c):
    0<=d \/t -c<=2*c*((t -c)/(2*c))/\ 2*c*((t -c)/(2*c))<=t -c:=by
  rw [hc] at p;by_cases hd:d<0
  . exact Or.inr (Qn (p hd))
  . exact Or.inl (Int.not_lt.mp hd)
private theorem N7 {d t h:ℤ} (m:d<0 ->t<= -3*h \/3*h<=t \/t=h \/t= -h):
    0<=d \/t<= -3*h \/3*h<=t \/t<=h/\ h<=t \/t<= -h/\ -h<=t:=by
  by_cases hd:d<0
  . rcases m hd with h1 | h2 | h3 | h4
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Or.inl h2))
    . exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h3.le,h3.ge⟩)))
    . exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h4.le,h4.ge⟩)))
  . exact Or.inl (Int.not_lt.mp hd)
private theorem Lw {j l:ℕ} {i b v k r e w g a z u n D:ℤ}
 (ft:Frame j l i b v k r e w g a z u n D) (lj:l+3<=j):
 let h:ℤ:=2^l
 let d:=h*D
 let t:=k-r+w
 0<h/\ -h<=d/\ 8*h∣g/\ h∣d/\ h∣t/\
 (t<= -h \/h<=t \/t=0)/\ (d<0 ->(t<= -3*h \/3*h<=t \/t=h \/t= -h)/\ 2*h∣t-h):=by
 let h:ℤ:=2^l
 have hp:0<h:=by unfold h;positivity
 have hd:8*h∣(2:ℤ)^j:=by
   change (2:ℤ)^3*2^l∣_
   rw [mul_comm,<-pow_add];exact pow_dvd_pow _ lj
 have zz:h∣z:=(show h∣8*h from dvd_mul_left _ _).trans (hd.trans ft.zd)
 obtain ⟨AUl,hz⟩:=zz
 have hc:h*(u-AUl)=k-r+w:=by rw[mul_sub,<-hz];have ho:=ft.ord;change h*u=_ at ho;omega
 have lo: -h<=h*D:=by
  have ACX:D>= -1:=by have:=ft.lo;omega
  simpa only[mul_neg_one] using mul_le_mul_of_nonneg_left ACX hp.le
 refine ⟨hp,lo,hd.trans ft.gd,dvd_mul_right _ _,⟨u-AUl,hc.symm⟩,?_,?_⟩
 .rw [<-hc]
  rcases lt_trichotomy (u-AUl) 0 with h0|h0|h0
  .left;simpa only[mul_neg_one] using mul_le_mul_of_nonneg_left (show u-AUl<= -1 by omega) hp.le
  .right;right;rw[h0,mul_zero]
  .right;left;simpa only[mul_one] using mul_le_mul_of_nonneg_left (show 1<=u-AUl by omega) hp.le
 .intro neg
  have nd:D<0:=lt_of_not_ge (fun dn=>not_lt.mpr (mul_nonneg hp.le dn) neg)
  have Axs:u%2=1:=by have:=ft.lo;omega
  obtain ⟨AVr,hb⟩:=hd.trans ft.zd
  have ev:AUl=8*AVr:=by apply mul_left_cancel₀ hp.ne';rw [<-hz,hb,mul_assoc,mul_left_comm]
  rw [<-hc]
  constructor
  .rcases (show u-AUl<= -3 \/3<=u-AUl \/u-AUl=1 \/u-AUl= -1 by omega) with h0|h0|h0|h0
   .left;simpa only[mul_comm h (-3)] using mul_le_mul_of_nonneg_left h0 hp.le
   .right;left;simpa only[mul_comm h 3] using mul_le_mul_of_nonneg_left h0 hp.le
   .right;right;left;rw[h0,mul_one]
   .right;right;right;rw[h0,mul_neg_one]
  .have he:2∣u-AUl-1:=by omega
   rw[mul_comm 2]
   simpa only[mul_sub,mul_one] using mul_dvd_mul_left h he
def ICK:ueU:=⟨3,10,0,2,-10,14,0,10,0⟩
theorem SPC {j l:ℕ} (lj:l+3<=j) (hl:l=6):ICK.Afq 1 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node WW O7 pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=Lw ft lj
 have pd:64∣(2:ℤ)^l:=show (2:ℤ)^6∣2^l from pow_dvd_pow _ (by omega)
 have gd:512∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have K2:0<g ->8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have YU (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(2:ℤ)^l=64:=by rw[hl];decide
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd gg pd
 simp only [ueU.value,ICK,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .have nd:=node g0
  have sh:=WW g0
  try simp only [g0,lt_self_iff_false,if_false]
  omega
 have gp:0<g:=by omega
 specialize K2 gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,X4,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .omega
 .omega
 .omega
def F9P:ueU:=⟨13,13,15,-2,-13,28,-50,13,0⟩
theorem MrG {j l:ℕ} (lj:l+3<=j) (hl:l=2 \/l=3):F9P.Afq 0 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node WW O7 pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=Lw ft lj
 have pd:4∣(2:ℤ)^l:=show (2:ℤ)^2∣2^l from pow_dvd_pow _ (by omega)
 have gd:32∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have K2:0<g ->8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have YU (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(2:ℤ)^l=4 \/(2:ℤ)^l=8:=by rcases hl with rfl|rfl<;>decide
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd gg pd
 simp only [ueU.value,F9P,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .have nd:=node g0
  have sh:=WW g0
  try simp only [g0,lt_self_iff_false,if_false]
  omega
 have gp:0<g:=by omega
 specialize K2 gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,X4,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .omega
 .have MP:i=0/\ v=0 \/i=0/\ v=1 \/i=1/\ v=0:=N5 ii iv vn
  have MT:e=0 \/e=1:=N6 en eu
  rcases MP with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>rcases MT with rfl|rfl<;>first | omega | grind -ring (liaSteps:=2400)
 .omega
def F9y:ueU:=⟨14,14,-15,-3,-13,17,-56,14,0⟩
theorem MrH {j l:ℕ} (lj:l+3<=j) (hl:l=2 \/l=3):F9y.Afq 0 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node WW O7 pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=Lw ft lj
 have pd:4∣(2:ℤ)^l:=show (2:ℤ)^2∣2^l from pow_dvd_pow _ (by omega)
 have gd:32∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have K2:0<g ->8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have YU (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(2:ℤ)^l=4 \/(2:ℤ)^l=8:=by rcases hl with rfl|rfl<;>decide
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd gg pd
 simp only [ueU.value,F9y,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .have nd:=node g0
  have sh:=WW g0
  try simp only [g0,lt_self_iff_false,if_false]
  have MP:i=0/\ v=0 \/i=0/\ v=1 \/i=1/\ v=0:=N5 ii iv vn
  have MT:e=0 \/e=1:=N6 en eu
  rcases MP with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>rcases MT with rfl|rfl<;>first | omega | (have hw:w<=0 \/1<=w:=(by omega);rcases hw with hw|hw<;>by_cases ht:r<=3<;>omega)
 have gp:0<g:=by omega
 specialize K2 gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,X4,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .omega
 .have MP:i=0/\ v=0 \/i=0/\ v=1 \/i=1/\ v=0:=N5 ii iv vn
  have MT:e=0 \/e=1:=N6 en eu
  rcases MP with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>rcases MT with rfl|rfl<;>first | omega | grind -ring (liaSteps:=2400)
 .have MP:i=0/\ v=0 \/i=0/\ v=1 \/i=1/\ v=0:=N5 ii iv vn
  have MT:e=0 \/e=1:=N6 en eu
  have hgg:g=32 \/g=64 \/g>=96:=(OD gd ge)
  have pp:(2:ℤ)^l=8 ->8∣k-r+w:=by intro h8;rw[<-h8];exact tt
  clear * - MP MT hgg an so wm wv wp va ve bn bi er td lo lh K2 floor pos pp
  rcases MP with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>rcases MT with rfl|rfl<;>rcases hgg with gg|gg|gg
  .by_cases h3:r<=20
   .omega
   .omega
  .rcases lh with hl4|hl8
   .omega
   .specialize pp hl8
    by_cases h4:r<=42
    .omega
    .omega
  .omega
  .by_cases h3:r<=21
   .omega
   .by_cases h4:k-r+w<=36
    .omega
    .omega
  .rcases lh with hl4|hl8
   .omega
   .specialize pp hl8
    by_cases h4:r<=41
    .omega
    .by_cases h5:k-r+w<=80
     .omega
     .omega
  .omega
  .omega
  .omega
  .omega
  .by_cases h3:k-r+w<=40
   .by_cases h4:r<=23
    .omega
    .by_cases h5:k-r+w<=36
     .by_cases h6:r<=25
      .omega
      .omega
     .omega
   .omega
  .rcases lh with hl4|hl8
   .omega
   .specialize pp hl8
    by_cases h4:r<=43
    .omega
    .by_cases h5:k-r+w<=80
     .by_cases h6:r<=45
      .omega
      .by_cases h7:k-r+w<=72
       .omega
       .omega
     .omega
  .omega
  .by_cases h3:r<=20
   .omega
   .omega
  .rcases lh with hl4|hl8
   .omega
   .specialize pp hl8
    by_cases h4:r<=42
    .omega
    .omega
  .omega
  .by_cases h3:k-r+w<=40
   .by_cases h4:r<=21
    .omega
    .by_cases h5:k-r+w<=36
     .by_cases h6:r<=23
      .omega
      .omega
     .omega
   .omega
  .rcases lh with hl4|hl8
   .omega
   .specialize pp hl8
    by_cases h4:r<=41
    .omega
    .by_cases h5:k-r+w<=80
     .by_cases h6:r<=43
      .omega
      .by_cases h7:k-r+w<=72
       .omega
       .omega
     .omega
  .omega
def ICL:ueU:=⟨5,5,-6,-1,-5,14,-2,5,0⟩
theorem SPD {j l:ℕ} (lj:l+3<=j) (hl:l=2):ICL.Afq 1 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node WW O7 pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=Lw ft lj
 have pd:4∣(2:ℤ)^l:=show (2:ℤ)^2∣2^l from pow_dvd_pow _ (by omega)
 have gd:32∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have K2:0<g ->8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have YU (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have AE6 (hn:(2:ℤ)^l*D<0):=(ng hn).2
 have lh:(2:ℤ)^l=4:=by rw[hl];decide
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd gg pd
 simp only [ueU.value,ICL,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .have nd:=node g0
  have sh:=WW g0
  try simp only [g0,lt_self_iff_false,if_false]
  omega
 have gp:0<g:=by omega
 specialize K2 gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,X4,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .omega
 .have MP:i=0/\ v=0 \/i=0/\ v=1 \/i=1/\ v=0:=N5 ii iv vn
  have MT:e=0 \/e=1:=N6 en eu
  rcases MP with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>rcases MT with rfl|rfl<;>first | omega | grind -ring (liaSteps:=2400)
 .have MP:i=0/\ v=0 \/i=0/\ v=1 \/i=1/\ v=0:=N5 ii iv vn
  have MT:e=0 \/e=1:=N6 en eu
  have hgg:g=32 \/g=64 \/g>=96:=(OD gd ge)
  have pp:(2:ℤ)^l*D<0 ->8∣k-r+w-4:=by intro hn;specialize AE6 hn;rw[lh] at AE6;exact AE6
  clear * - MP MT hgg an so wm wv wp va ve bn bi er td lo lh K2 floor pos pp
  rcases MP with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>rcases MT with rfl|rfl<;>rcases hgg with gg|gg|gg
  .by_cases hn:(2:ℤ)^l*D<0
   .specialize pp hn
    by_cases h4:r<=20
    .omega
    .by_cases h5:k-r+w<=36
     .omega
     .by_cases h6:r<=22
      .by_cases h7:a<=1
       .omega
       .omega
      .omega
   .omega
  .by_cases hn:(2:ℤ)^l*D<0
   .specialize pp hn
    omega
   .omega
  .omega
  .by_cases hn:(2:ℤ)^l*D<0
   .specialize pp hn
    by_cases h4:r<=21
    .omega
    .by_cases h5:k-r+w<=36
     .by_cases h6:r<=23
      .omega
      .by_cases h7:k-r+w<=28
       .omega
       .omega
     .omega
   .omega
  .by_cases hn:(2:ℤ)^l*D<0
   .specialize pp hn
    by_cases h4:r<=41
    .omega
    .by_cases h5:k-r+w<=84
     .by_cases h6:r<=43
      .omega
      .omega
     .omega
   .omega
  .omega
  .omega
  .omega
  .omega
  .by_cases hn:(2:ℤ)^l*D<0
   .specialize pp hn
    omega
   .omega
  .by_cases hn:(2:ℤ)^l*D<0
   .specialize pp hn
    omega
   .omega
  .omega
  .by_cases hn:(2:ℤ)^l*D<0
   .specialize pp hn
    by_cases h4:r<=20
    .omega
    .omega
   .omega
  .by_cases hn:(2:ℤ)^l*D<0
   .specialize pp hn
    omega
   .omega
  .omega
  .by_cases hn:(2:ℤ)^l*D<0
   .specialize pp hn
    by_cases h4:k-r+w<=36
    .by_cases h5:r<=23
     .omega
     .omega
    .omega
   .omega
  .by_cases hn:(2:ℤ)^l*D<0
   .specialize pp hn
    omega
   .omega
  .omega
def ICM:ueU:=⟨3,13,0,3,-13,58,0,13,0⟩
theorem SPE {j l:ℕ} (lj:l+3<=j) (hl:l=4):ICM.Afq 2 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node WW O7 pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=Lw ft lj
 have pd:16∣(2:ℤ)^l:=show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)
 have gd:128∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have K2:0<g ->8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have YU (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(2:ℤ)^l=16:=by rw[hl];decide
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng tt dd gg pd
 simp only [ueU.value,ICM,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .have nd:=node g0
  have sh:=WW g0
  try simp only [g0,lt_self_iff_false,if_false]
  omega
 have gp:0<g:=by omega
 specialize K2 gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,X4,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .omega
 .omega
 .omega
def ICN:ueU:=⟨3,13,0,3,-13,13,-14,13,5⟩
theorem SPF {j l:ℕ} (lj:l+3<=j) (hl:l=6):ICN.Afq 4 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node WW O7 pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=Lw ft lj
 have pd:64∣(2:ℤ)^l:=show (2:ℤ)^6∣2^l from pow_dvd_pow _ (by omega)
 have gd:512∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have K2:0<g ->8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have YU (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(2:ℤ)^l=64:=by rw[hl];decide
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng tt dd gg pd
 simp only [ueU.value,ICN,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .have nd:=node g0
  have sh:=WW g0
  try simp only [g0,lt_self_iff_false,if_false]
  have MP:i=0/\ v=0 \/i=0/\ v=1 \/i=1/\ v=0:=N5 ii iv vn
  have MT:e=0 \/e=1:=N6 en eu
  rcases MP with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>rcases MT with rfl|rfl<;>first | omega | grind -ring (liaSteps:=2400)
 have gp:0<g:=by omega
 specialize K2 gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,X4,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .omega
 .omega
 .omega
def ICO:ueU:=⟨7,7,-7,-1,-7,8,-28,7,0⟩
theorem SPG {j l:ℕ} (lj:l+3<=j) (hl:4<=l):ICO.Afq 0 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node WW O7 pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=Lw ft lj
 have pd:16∣(2:ℤ)^l:=show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)
 have gd:128∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have K2:0<g ->8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have YU (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(16:ℤ)<=2^l:=show (2:ℤ)^4<=2^l from pow_le_pow_right₀ (by decide) hl
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng tt dd gg pd
 simp only [ueU.value,ICO,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .have nd:=node g0
  have sh:=WW g0
  try simp only [g0,lt_self_iff_false,if_false]
  have MP:i=0/\ v=0 \/i=0/\ v=1 \/i=1/\ v=0:=N5 ii iv vn
  have MT:e=0 \/e=1:=N6 en eu
  rcases MP with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>rcases MT with rfl|rfl<;>first | omega | (have hw:w<=0 \/1<=w:=(by omega);rcases hw with hw|hw<;>by_cases ht:r<=3<;>omega)
 have gp:0<g:=by omega
 specialize K2 gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,X4,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .omega
 .omega
 .omega
def ICP:ueU:=⟨7,7,-6,-1,-7,8,-28,7,0⟩
theorem SPH {j l:ℕ} (lj:l+3<=j) (hl:4<=l):ICP.Afq 0 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node WW O7 pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=Lw ft lj
 have pd:16∣(2:ℤ)^l:=show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)
 have gd:128∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have K2:0<g ->8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have YU (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(16:ℤ)<=2^l:=show (2:ℤ)^4<=2^l from pow_le_pow_right₀ (by decide) hl
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng tt dd gg pd
 simp only [ueU.value,ICP,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .have nd:=node g0
  have sh:=WW g0
  try simp only [g0,lt_self_iff_false,if_false]
  have MP:i=0/\ v=0 \/i=0/\ v=1 \/i=1/\ v=0:=N5 ii iv vn
  have MT:e=0 \/e=1:=N6 en eu
  rcases MP with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>rcases MT with rfl|rfl<;>first | omega | (have hw:w<=0 \/1<=w:=(by omega);rcases hw with hw|hw<;>by_cases ht:r<=3<;>omega)
 have gp:0<g:=by omega
 specialize K2 gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,X4,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .omega
 .omega
 .omega
set_option maxHeartbeats 12000000
def HZU:ueU:=⟨3399,3403,-2230,-680,-3397,8746,-9999,3398,0⟩
theorem OrV {j l:ℕ} (lj:l+3<=j) (hl:l=2):HZU.Afq 0 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node WW O7 pos floor
 let _E:List Int:=[r,w,e,k,i,v,g,2 ^ l*D,2 ^ l,(r -e)/2,0,0,a,0,0,0,0,g/32,0,0,0,0,(k -r+w -4)/8,(k -r+w)/4,0,(g -(2 ^ l*D))/4]
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=Lw ft lj
 have pd:4∣(2:ℤ)^l:=show (2:ℤ)^2∣2^l from pow_dvd_pow _ (by omega)
 have MN:2∣(2:ℤ)^l:=dvd_trans (by decide:(2:ℤ)∣4) pd
 have gd:32∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have K2:0<g ->8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have YU (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(2:ℤ)^l=4:=by rw[hl];decide
 have AE6 (hn:(2:ℤ)^l*D<0):=(ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [ueU.value,HZU,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .have nd:=node g0
  have sh:=WW g0
  try simp only [g0,lt_self_iff_false,if_false]
  have G:0<=i:=ii
  have s:0<=v:=vn
  have S:i+v<=1:=iv
  have x:0<=e:=en
  have V:e<=1:=eu
  have Q:0<=r:=rn
  have W:0<=k+i:=LR ki
  have H:4*v-3*i<=2*k-w:=K7 so bn
  have m:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have N:4<=((2:ℤ)^l)/\ ((2:ℤ)^l)<=4:=K9 lh
  have P:r-e<=2*((r-e)/2)/\ 2*((r-e)/2)<=r-e:=L9 er
  have A:k-r+w<= -((2:ℤ)^l) \/((2:ℤ)^l)<=k-r+w \/k-r+w<=0/\ 0<=k-r+w:=Mc stp
  have C:g<=0/\ 0<=g:=Kj g0
  have c:w<=r+i:=wi
  have K:0<=w \/ -w<=k:=MZ zero
  have L:v<=0 \/2<=r/\ w<=0:=Mo ii iv vn z3
  have T:v<=0 \/0<=w \/1-w<=k:=Mx ii iv vn z3
  have B:i+v<=0 \/e<=0:=Mp ii iv vn en eu nd
  have F:r-k-w<=((2:ℤ)^l*D) \/k-r+w<=((2:ℤ)^l*D):=Md zl
  have M:0<=((2:ℤ)^l*D) \/k-r+w-4<=2*4*((k-r+w-4)/8)/\ 2*4*((k-r+w-4)/8)<=k-r+w-4:=M9 AE6 lh
  by_contra! hn
  have E:1+(3399)*k+(3403)*r+(-2230)*e+(-680)*w+(-3397)*g+(8746)*i+(-9999)*v+(3398)*((2:ℤ)^l*D)<=0:=OD hn g0
  obtain F|F:=F
  .obtain B|B:=B
   .obtain K|K:=K
    .obtain O|O:=lt_or_ge ((r-e)/2) 0
     .exact VU _E 0 O P.1 V Q
     .exact VU _E 1 E O G P.2 C.1 c B F Q H
    .obtain O|O:=lt_or_ge ((r-e)/2) 0
     .exact VU _E 0 O P.1 V Q
     .exact VU _E 1 E O G P.2 C.1 c B F Q H
   .obtain M|M:=M
    .obtain L|L:=L
     .exact VU _E 2 E G C.1 L B F M Q H
     .exact VU _E 3 E G C.1 S L.1 L.2 B F H
    .obtain A|A|A:=A
     .exact VU _E 4 E G N.1 A C.1 S B F Q H
     .obtain L|L:=L
      .exact VU _E 5 E G N.1 A C.1 c L B F Q
      .exact VU _E 6 E G N.1 A C.1 S L.1 L.2 B F
     .obtain L|L:=L
      .exact VU _E 7 E G A.1 C.1 L B F Q H
      .exact VU _E 8 E G A.2 C.1 S L.1 L.2 B F
  .obtain K|K:=K
   .obtain B|B:=B
    .obtain O|O:=lt_or_ge ((r-e)/2) 0
     .exact VU _E 0 O P.1 V Q
     .obtain M|M:=M
      .exact VU _E 9 E O G P.2 C.1 K B F M H
      .obtain A|A|A:=A
       .obtain U|U:=lt_or_ge e 1
        .exact VU _E 10 E U N.1 A C.1 K B F W H
        .obtain f|f:=lt_or_ge ((r-e)/2) 2
         .exact VU _E 11 f s N.1 P.1 A K B V W
         .exact VU _E 12 E U f G m N.2 P.2 C.1 K B H
       .exact VU _E 13 E O G N.1 P.2 A C.1 c B F Q
       .exact VU _E 14 E O G P.2 A.2 C.1 K B F H
    .obtain M|M:=M
     .exact VU _E 15 E G C.1 K B F M Q H
     .obtain A|A|A:=A
      .obtain o|o:=lt_or_ge i 1
       .exact VU _E 16 E o N.1 A C.1 K B F W H
       .exact VU _E 17 E o N.1 A C.1 S K B F W
      .exact VU _E 18 E G N.1 A C.1 S c B F Q
      .exact VU _E 19 E A.2 C.1 K B F Q W H
   .obtain B|B:=B
    .obtain O|O:=lt_or_ge ((r-e)/2) 0
     .exact VU _E 0 O P.1 V Q
     .obtain M|M:=M
      .exact VU _E 20 E O G P.2 C.1 K B M Q H
      .obtain A|A|A:=A
       .obtain U|U:=lt_or_ge ((r-e)/2) 2
        .exact VU _E 21 U N.1 P.1 A K V
        .exact VU _E 22 E U G m N.2 P.2 C.1 K B F H
       .exact VU _E 13 E O G N.1 P.2 A C.1 c B F Q
       .exact VU _E 23 E O G P.2 A.2 C.1 K B F H
    .obtain L|L:=L
     .exact VU _E 24 E G C.1 K L B F Q H
     .obtain M|M:=M
      .exact VU _E 25 E G C.1 S K L.1 B M H
      .obtain A|A|A:=A
       .obtain T|T|T:=T
        .exact VU _E 26 E G N.1 A C.1 K T B F H
        .exact VU _E 27 E N.1 A C.1 K T B F W H
        .obtain f|f:=lt_or_ge v 1
         .exact VU _E 28 E f G N.1 A C.1 L.2 T B F
         .obtain q|q:=lt_or_ge ((r-e)/2) 3
          .exact VU _E 29 q N.1 P.1 A T B
          .exact VU _E 30 E q G m N.2 P.2 C.1 S T x H
       .exact VU _E 31 E G N.1 A C.1 S L.1 L.2 B F
       .exact _c1 _E 0 E G A.2 C.1 S L.1 L.2 B F
 have gp:0<g:=by omega
 specialize K2 gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,X4,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .have B:0<=i:=ii
  have C:e<=1:=eu
  have M:0<=k+i:=LR ki
  have E:4*v-3*i<=2*k-w:=K7 so bn
  have F:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have G:4<=((2:ℤ)^l)/\ ((2:ℤ)^l)<=4:=K9 lh
  have H:8*((2:ℤ)^l)<=g:=K2
  have K:v<=e:=LI ii iv vn en ve
  have N:g<=r:=gr
  have A:2*g<=w+r \/2*g-i<=r:=X4
  by_contra! hn
  have L:1+(3399)*k+(3403)*r+(-2230)*e+(-680)*w+(-3397)*g+(8746)*i+(-9999)*v+(3398)*((2:ℤ)^l*D)<=0:=OC hn
  obtain A|A:=A
  .exact _c1 _E 1 L B F G.1 H K N A C E
  .exact _c1 _E 2 L B F G.1 H K A C M E
 .have N:0<=i:=ii
  have q:0<=v:=vn
  have V:i+v<=1:=iv
  have O:e<=1:=eu
  have s:0<=r:=rn
  have B:4*v-3*i<=2*k-w:=K7 so bn
  have E:4<=((2:ℤ)^l)/\ ((2:ℤ)^l)<=4:=K9 lh
  have C:r-e<=2*((r-e)/2)/\ 2*((r-e)/2)<=r-e:=L9 er
  have F:8*((2:ℤ)^l)<=g:=K2
  have W:v<=e:=LI ii iv vn en ve
  have A:k<=r-w/\ r-w<=k:=Kj kn
  have P:g-((2:ℤ)^l*D)<=r+i:=lg
  have L:v<=0 \/2<=r:=N0 ii iv vn vr
  have T:g-((2:ℤ)^l*D)<=4*((g-(2:ℤ)^l*D)/4)/\ 4*((g-(2:ℤ)^l*D)/4)<=g-((2:ℤ)^l*D):=OI ds gd ii iv vn eu en
  by_contra! hn
  have G:1+(3399)*k+(3403)*r+(-2230)*e+(-680)*w+(-3397)*g+(8746)*i+(-9999)*v+(3398)*((2:ℤ)^l*D)<=0:=OC hn
  obtain c|c:=lt_or_ge ((r-e)/2) 0
  .exact VU _E 0 c C.1 O s
  .obtain L|L:=L
   .obtain H|H:=lt_or_ge e 1
    .exact _c1 _E 3 G H N E.1 F A.2 P L s B
    .obtain S|S:=lt_or_ge k 0
     .exact _c1 _E 4 c H S q C.2 V A.2 B
     .obtain Q|Q:=lt_or_ge i 1
      .obtain K|K:=lt_or_ge k 1
       .exact _c1 _E 5 c H Q K q C.2 A.2 B
       .obtain M|M:=lt_or_ge ((r-e)/2) 1
        .exact _c1 _E 6 G K M N E.1 C.1 F A.1 P L O
        .obtain U|U:=lt_or_ge ((g-(2:ℤ)^l*D)/4) 1
         .exact _c1 _E 7 G H K M U N E.1 C.2 F L T.1 B
         .exact _c1 _E 8 G U N E.1 F A.2 P L T.2 O B
      .exact _c1 _E 9 G S Q E.1 F A.1 P L O B
   .obtain H|H:=lt_or_ge i 1
    .obtain S|S:=lt_or_ge ((r-e)/2) 1
     .exact _c1 _E 10 S C.1 L O
     .obtain Q|Q:=lt_or_ge v 1
      .obtain K|K:=lt_or_ge e 1
       .exact _c1 _E 11 G Q K N E.1 F A.2 P L B
       .obtain M|M:=lt_or_ge ((g-(2:ℤ)^l*D)/4) 1
        .exact _c1 _E 12 G S Q K M N E.1 C.2 F A.2 T.1 B
        .exact _c1 _E 13 G Q M N E.1 F A.2 P T.2 O B
      .obtain K|K:=lt_or_ge k 3
       .exact _c1 _E 14 H S Q K C.2 W A.2 B
       .obtain M|M:=lt_or_ge ((g-(2:ℤ)^l*D)/4) 1
        .exact _c1 _E 15 G S K M N E.1 C.2 F V W A.1 T.1
        .obtain U|U:=lt_or_ge ((r-e)/2) 2
         .exact _c1 _E 16 H M U C.1 P T.2 O
         .obtain f|f:=lt_or_ge ((g-(2:ℤ)^l*D)/4) 2
          .exact _c1 _E 17 G U f N E.1 C.2 F V W A.2 T.1 B
          .obtain m|m:=lt_or_ge ((r-e)/2) 4
           .exact _c1 _E 18 H f m C.1 P T.2 O
           .obtain o|o:=lt_or_ge k 5
            .exact _c1 _E 19 o H Q m C.2 W A.2 B
            .exact _c1 _E 20 G o N E.1 F V A.1 P O B
    .exact _c1 _E 21 G H E.1 F V A.2 P L O B
 .have M:0<=i:=ii
  have x:0<=v:=vn
  have y:i+v<=1:=iv
  have xb:0<=e:=en
  have H:e<=1:=eu
  have K:4*v-3*i<=2*k-w:=K7 so bn
  have P:0<=a:=an
  have G:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have A:4<=((2:ℤ)^l)/\ ((2:ℤ)^l)<=4:=K9 lh
  have S:r-e<=2*((r-e)/2)/\ 2*((r-e)/2)<=r-e:=L9 er
  have c:k-r+w<=4*((k-r+w)/4)/\ 4*((k-r+w)/4)<=k-r+w:=OH td ii iv vn eu en
  have N:g<=8*4*(g/32)/\ 8*4*(g/32)<=g:=OH gd ii iv vn eu en
  have m:8*((2:ℤ)^l)<=g:=K2
  have s:v<=e:=LI ii iv vn en ve
  have B:w<=2*g+a-r/\ 2*g+a-r<=w:=Kj wm
  have V:w<=2*r+i-4*v:=wv
  have o:5*w<=4*g+4*r-2*e+5*i+2:=wp
  have C:v<=0 \/a<=1/\ 1<=a:=N1 ii iv vn va
  have Q:0<=((2:ℤ)^l*D) \/k-r+w-4<=2*4*((k-r+w-4)/8)/\ 2*4*((k-r+w-4)/8)<=k-r+w-4:=M9 AE6 lh
  by_contra! hn
  have E:1+(3399)*k+(3403)*r+(-2230)*e+(-680)*w+(-3397)*g+(8746)*i+(-9999)*v+(3398)*((2:ℤ)^l*D)<=0:=OC hn
  obtain Q|Q:=Q
  .exact _c1 _E 22 E M P A.1 m s B.2 V Q H K
  .obtain q|q:=lt_or_ge ((k-r+w)/4) 11
   .obtain L|L:=lt_or_ge ((k-r+w-4)/8) 5
    .obtain O|O:=lt_or_ge i 1
     .obtain T|T:=lt_or_ge e 1
      .exact _c1 _E 23 E L T M P G A.1 m s B.2 Q.1 K
      .obtain W|W:=lt_or_ge ((r-e)/2) 12
       .exact _c1 _E 24 L O W x P A.1 S.1 m B.2 Q.1 H K
       .obtain C|C:=C
        .obtain F|F:=lt_or_ge (g/32) 2
         .exact _c1 _E 25 E T W F M P G A.2 S.2 N.1 B.2 C K
         .exact _c1 _E 26 E L F M P G A.2 N.2 B.2 C Q.1 H K
        .obtain F|F:=lt_or_ge v 1
         .exact _c1 _E 27 E L W F M G A.2 S.2 B.2 C.2 Q.1 H K
         .obtain f|f:=lt_or_ge ((r-e)/2) 13
          .exact _c1 _E 28 L O F f A.1 S.1 m B.2 C.2 Q.1 H K
          .exact _c1 _E 29 E L f M G A.2 S.2 s B.2 C.2 Q.1 H K
     .exact _c1 _E 30 E L O P G A.1 m y B.2 Q.1 H K
    .exact _c1 _E 31 q L c.1 Q.2
   .obtain L|L:=lt_or_ge i 1
    .obtain O|O:=lt_or_ge ((r-e)/2) 11
     .exact _c2 _E 0 L O P A.1 S.1 m B.2 o H
     .obtain T|T:=lt_or_ge k 23
      .obtain W|W:=lt_or_ge (g/32) 2
       .exact _c2 _E 1 q L O T W S.2 c.2 N.1 o xb
       .exact _c2 _E 2 q L T W x P c.2 N.2 B.2 K
      .obtain C|C:=C
       .obtain U|U:=lt_or_ge (g/32) 2
        .exact _c2 _E 3 E O T U M G A.2 S.2 N.1 s o C
        .obtain F|F:=lt_or_ge e 1
         .exact _c2 _E 4 E U F M P G A.2 N.2 B.2 V C K
         .obtain f|f:=lt_or_ge ((k-r+w)/4) 22
          .exact _c2 _E 5 E U f M P G A.2 c.1 N.2 B.2 C H K
          .obtain xa|xa:=lt_or_ge (g/32) 3
           .exact _c2 _E 6 E f xa M P G A.2 c.2 N.1 B.2 V o H
           .exact _c2 _E 7 E xa M P G A.2 N.2 B.2 V C H K
       .obtain U|U:=lt_or_ge v 1
        .obtain F|F:=lt_or_ge (g/32) 2
         .exact _c2 _E 8 E O T U F M G A.2 S.2 N.1 s B.1 C.1
         .exact _c2 _E 9 E U F M G A.2 N.2 B.2 o C.2 H K
        .obtain F|F:=lt_or_ge (g/32) 2
         .exact _c2 _E 10 E q U F M G A.2 c.2 N.1 B.1 V C.1 H
         .exact _c2 _E 11 E F M G A.2 N.2 y B.2 V C.2 H K
    .obtain O|O:=lt_or_ge (g/32) 2
     .exact _c2 _E 12 E q L O x G A.2 c.2 N.1 V o H
     .exact _c2 _E 13 E L O P G A.2 N.2 y B.2 V H K
def HWZ:ueU:=⟨2501,2504,-4999,-482,-2499,6332,-9999,2500,7019⟩
theorem Okz {j l:ℕ} (lj:l+3<=j) (hl:l=5):HWZ.Afq 0 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node WW O7 pos floor
 let _E:List Int:=[r,w,e,k,i,v,g,2 ^ l*D,2 ^ l,(r -e)/2,0,0,a,0,0,0,0,0,0,g/256,0,0,0,0,0,0,0,0,0,(k -r+w)/32,0,0,0,0,0,0,(g -(2 ^ l*D))/32,(k -r+w -32)/64]
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=Lw ft lj
 have pd:32∣(2:ℤ)^l:=show (2:ℤ)^5∣2^l from pow_dvd_pow _ (by omega)
 have MN:2∣(2:ℤ)^l:=dvd_trans (by decide:(2:ℤ)∣32) pd
 have gd:256∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have K2:0<g ->8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have YU (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(2:ℤ)^l=32:=by rw[hl];decide
 have AE6 (hn:(2:ℤ)^l*D<0):=(ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [ueU.value,HWZ,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .have nd:=node g0
  have sh:=WW g0
  try simp only [g0,lt_self_iff_false,if_false]
  have H:0<=i:=ii
  have m:0<=v:=vn
  have c:i+v<=1:=iv
  have P:e<=1:=eu
  have T:0<=r:=rn
  have y:0<=k+i:=LR ki
  have K:4*v-3*i<=2*k-w:=K7 so bn
  have xa:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have F:32<=((2:ℤ)^l)/\ ((2:ℤ)^l)<=32:=K9 lh
  have N:r-e<=2*((r-e)/2)/\ 2*((r-e)/2)<=r-e:=L9 er
  have A:k-r+w<= -((2:ℤ)^l) \/((2:ℤ)^l)<=k-r+w \/k-r+w<=0/\ 0<=k-r+w:=Mc stp
  have S:0<=((2:ℤ)^l*D) \/k-r+w<= -3*((2:ℤ)^l) \/3*((2:ℤ)^l)<=k-r+w \/k-r+w<=((2:ℤ)^l)/\ ((2:ℤ)^l)<=k-r+w \/k-r+w<= -((2:ℤ)^l)/\ -((2:ℤ)^l)<=k-r+w:=N7 YU
  have C:g<=0/\ 0<=g:=Kj g0
  have U:w<=r+i:=wi
  have O:0<=w \/ -w<=k:=MZ zero
  have L:v<=0 \/2<=r/\ w<=0:=Mo ii iv vn z3
  have s:v<=0 \/0<=w \/1-w<=k:=Mx ii iv vn z3
  have B:i+v<=0 \/e<=0:=Mp ii iv vn en eu nd
  have W:r<=0 \/2<=r \/w<=0 \/2<=w \/k<=1:=N2 sh
  have G:r-k-w<=((2:ℤ)^l*D) \/k-r+w<=((2:ℤ)^l*D):=Md zl
  have f:0<=((2:ℤ)^l*D) \/k-r+w-32<=2*32*((k-r+w-32)/64)/\ 2*32*((k-r+w-32)/64)<=k-r+w-32:=M9 AE6 lh
  by_contra! hn
  have E:1+(2501)*k+(2504)*r+(-4999)*e+(-482)*w+(-2499)*g+(6332)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)+(7019)*0<=0:=OD hn g0
  obtain f|f:=f
  .obtain O|O:=O
   .obtain B|B:=B
    .obtain x|x:=lt_or_ge ((r-e)/2) 0
     .exact VU _E 0 x N.1 P T
     .obtain A|A|A:=A
      .exact _c2 _E 14 E F.1 A C.1 O B f P y K
      .exact _c2 _E 15 E H F.1 A C.1 U B f P T
      .obtain q|q:=lt_or_ge e 1
       .exact _c2 _E 16 E q A.1 C.1 O B f T K
       .obtain Q|Q:=lt_or_ge k 1
        .exact _c2 _E 17 x q Q m N.2 A.2 B K
        .exact _c2 _E 18 E x Q H N.2 A.1 C.1 B f P
    .obtain L|L:=L
     .exact _c2 _E 19 E H C.1 O L B f T K
     .exact _c2 _E 20 E H C.1 c O L.1 B f K
   .obtain B|B:=B
    .obtain x|x:=lt_or_ge ((r-e)/2) 0
     .exact VU _E 0 x N.1 P T
     .obtain A|A|A:=A
      .exact _c2 _E 21 E H F.1 A C.1 O B f P K
      .exact _c2 _E 15 E H F.1 A C.1 U B f P T
      .obtain q|q:=lt_or_ge e 1
       .exact _c2 _E 22 E q H C.1 O B f T K
       .obtain Q|Q:=lt_or_ge k 1
        .exact _c2 _E 17 x q Q m N.2 A.2 B K
        .exact _c2 _E 18 E x Q H N.2 A.1 C.1 B f P
    .obtain L|L:=L
     .exact _c2 _E 23 E H C.1 O L B f T K
     .obtain A|A|A:=A
      .exact _c2 _E 24 E H F.1 A C.1 c O B f K
      .exact _c2 _E 25 E H F.1 A C.1 c L.1 L.2 B f
      .exact _c2 _E 26 E H A.2 C.1 c L.1 L.2 B f
  .obtain O|O:=O
   .obtain G|G:=G
    .obtain B|B:=B
     .obtain V|V:=lt_or_ge ((r-e)/2) 0
      .exact VU _E 0 V N.1 P T
      .obtain A|A|A:=A
       .exact _c2 _E 27 E F.1 A C.1 O B G P y K
       .obtain W|W|W|W|W:=W
        .exact _c2 _E 28 E V H F.1 N.2 A C.1 U B W G
        .obtain M|M:=lt_or_ge ((r-e)/2) 1
         .exact _c1 _E 10 M N.1 W P
         .exact _c2 _E 29 E M H F.1 N.2 A C.1 U B G P
        .exact _c2 _E 30 E V H F.1 N.2 A C.1 U B W G
        .obtain M|M:=lt_or_ge ((r-e)/2) 1
         .exact _c2 _E 31 M m N.1 U B W P
         .exact _c2 _E 29 E M H F.1 N.2 A C.1 U B G P
        .exact _c3 _E 0 m F.1 A U B W
       .obtain Q|Q:=lt_or_ge e 1
        .exact _c3 _E 1 E Q A.1 C.1 O B G T K
        .obtain M|M:=lt_or_ge k 1
         .exact _c2 _E 17 V Q M m N.2 A.2 B K
         .exact _c3 _E 2 E V M H N.2 A.1 C.1 B G P
     .obtain A|A|A:=A
      .exact _c3 _E 3 E F.1 A C.1 c O B G y K
      .obtain L|L:=L
       .exact _c3 _E 4 E H F.1 A C.1 U L B G T
       .exact _c3 _E 5 E H F.1 A C.1 c L.1 L.2 B G
      .obtain L|L:=L
       .exact _c3 _E 6 E H C.1 U L B G T K
       .exact _c3 _E 7 E A.1 C.1 c O L.1 B G K
    .obtain B|B:=B
     .obtain V|V:=lt_or_ge ((r-e)/2) 0
      .exact VU _E 0 V N.1 P T
      .obtain A|A|A:=A
       .obtain Q|Q:=lt_or_ge e 1
        .exact _c3 _E 8 E Q F.1 A C.1 O B G y K
        .obtain M|M:=lt_or_ge ((r-e)/2) 16
         .exact _c3 _E 9 M m F.1 N.1 A O B P y
         .obtain S|S|S|S|S:=S
          .exact _c3 _E 10 E M F.1 N.2 A S C.1 O B P K
          .exact _c3 _E 11 E xa F.1 S C.1 O B P y K
          .exact _c3 _E 12 F.1 A S
          .exact _c3 _E 13 F.1 A S.2
          .obtain o|o:=lt_or_ge k 1
           .exact _c3 _E 14 Q M o m F.2 N.2 S.2 B K
           .exact _c3 _E 15 E M o H N.2 C.1 O B G P
       .exact _c3 _E 16 E H F.1 A C.1 U O B G P
       .obtain Q|Q:=lt_or_ge e 1
        .exact _c3 _E 17 E Q A.2 C.1 O B G T K
        .obtain M|M:=lt_or_ge k 1
         .exact _c2 _E 17 V Q M m N.2 A.2 B K
         .exact _c3 _E 18 E V M H N.2 C.1 O B G P
     .obtain A|A|A:=A
      .obtain q|q:=lt_or_ge i 1
       .exact _c3 _E 19 E q F.1 A C.1 O B G y K
       .exact _c3 _E 20 E q F.1 A C.1 c O B G y
      .exact _c3 _E 21 E H F.1 A C.1 c U B G T
      .obtain L|L:=L
       .exact _c3 _E 22 E A.2 C.1 O L B G T K
       .exact _c3 _E 23 E A.2 C.1 c O L.1 B G K
   .obtain G|G:=G
    .obtain B|B:=B
     .obtain V|V:=lt_or_ge ((r-e)/2) 0
      .exact VU _E 0 V N.1 P T
      .obtain A|A|A:=A
       .exact _c3 _E 24 E H F.1 A C.1 O B G P K
       .obtain W|W|W|W|W:=W
        .exact _c2 _E 28 E V H F.1 N.2 A C.1 U B W G
        .obtain M|M:=lt_or_ge ((r-e)/2) 1
         .exact _c1 _E 10 M N.1 W P
         .exact _c2 _E 29 E M H F.1 N.2 A C.1 U B G P
        .exact _c2 _E 30 E V H F.1 N.2 A C.1 U B W G
        .obtain M|M:=lt_or_ge ((r-e)/2) 1
         .exact _c2 _E 31 M m N.1 U B W P
         .exact _c2 _E 29 E M H F.1 N.2 A C.1 U B G P
        .exact _c3 _E 0 m F.1 A U B W
       .obtain Q|Q:=lt_or_ge e 1
        .exact _c3 _E 25 E Q H A.1 C.1 B G T K
        .obtain M|M:=lt_or_ge k 1
         .exact _c2 _E 17 V Q M m N.2 A.2 B K
         .exact _c3 _E 2 E V M H N.2 A.1 C.1 B G P
     .obtain A|A|A:=A
      .exact _c3 _E 26 E H F.1 A C.1 c O B G K
      .obtain L|L:=L
       .exact _c3 _E 4 E H F.1 A C.1 U L B G T
       .exact _c3 _E 5 E H F.1 A C.1 c L.1 L.2 B G
      .obtain L|L:=L
       .exact _c3 _E 6 E H C.1 U L B G T K
       .exact _c3 _E 27 E H A.2 C.1 c L.1 L.2 B G
    .obtain B|B:=B
     .obtain V|V:=lt_or_ge ((r-e)/2) 0
      .exact VU _E 0 V N.1 P T
      .obtain A|A|A:=A
       .obtain Q|Q:=lt_or_ge e 1
        .exact _c3 _E 28 E Q H F.1 A C.1 O B G K
        .obtain M|M:=lt_or_ge ((r-e)/2) 16
         .exact _c3 _E 29 M F.1 N.1 A O P
         .obtain S|S|S|S|S:=S
          .exact _c3 _E 30 E M H N.2 S C.1 O B P K
          .exact _c3 _E 31 E H xa F.1 S C.1 O B P K
          .exact _c3 _E 12 F.1 A S
          .exact _c3 _E 13 F.1 A S.2
          .obtain o|o:=lt_or_ge k 1
           .exact _c3 _E 14 Q M o m F.2 N.2 S.2 B K
           .exact _c4 _E 0 E M o H xa F.2 N.2 C.1 B G P
       .exact _c4 _E 1 E H F.1 A C.1 U B G P T
       .obtain Q|Q:=lt_or_ge e 1
        .exact _c4 _E 2 E Q H C.1 O B G T K
        .obtain M|M:=lt_or_ge k 1
         .exact _c2 _E 17 V Q M m N.2 A.2 B K
         .exact _c4 _E 3 E V M H N.2 A.2 C.1 B G P
     .obtain L|L:=L
      .exact _c4 _E 4 E H C.1 O L B G T K
      .obtain A|A|A:=A
       .obtain Q|Q:=lt_or_ge i 1
        .obtain s|s|s:=s
         .exact _c4 _E 5 E H F.1 A C.1 O s B G K
         .exact _c4 _E 6 E Q F.1 A C.1 O s B G K
         .obtain xb|xb:=lt_or_ge v 1
          .exact _c4 _E 7 E xb H F.1 A C.1 L.2 s B G
          .obtain o|o:=lt_or_ge ((r-e)/2) 17
           .exact _c4 _E 8 o F.1 N.1 A s B
           .obtain S|S|S|S|S:=S
            .exact _c4 _E 9 E o H N.2 S C.1 c s B K
            .exact _c4 _E 10 E H xa F.1 S C.1 c s B K
            .exact _c3 _E 12 F.1 A S
            .exact _c3 _E 13 F.1 A S.2
            .exact _c4 _E 11 E o H xa F.2 N.2 S.2 C.1 c B K
        .exact _c4 _E 12 E Q F.1 A C.1 c O L.2 B G
       .exact _c4 _E 13 E H F.1 A C.1 c L.1 L.2 B G
       .exact _c4 _E 14 E H A.2 C.1 c L.1 L.2 B G
 have gp:0<g:=by omega
 specialize K2 gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,X4,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .have B:0<=i:=ii
  have C:i+v<=1:=iv
  have M:0<=k+i:=LR ki
  have E:4*v-3*i<=2*k-w:=K7 so bn
  have F:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have G:32<=((2:ℤ)^l)/\ ((2:ℤ)^l)<=32:=K9 lh
  have H:8*((2:ℤ)^l)<=g:=K2
  have K:v<=e:=LI ii iv vn en ve
  have N:g<=r:=gr
  have A:5*g<=4*r \/2*g<=w+r:=fd
  by_contra! hn
  have L:1+(2501)*k+(2504)*r+(-4999)*e+(-482)*w+(-2499)*g+(6332)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)+(7019)*e<=0:=OC hn
  obtain A|A:=A
  .exact _c4 _E 15 L B F G.1 H C K A M E
  .exact _c4 _E 16 L B F G.1 H C K N A E
 .have K:0<=i:=ii
  have T:i+v<=1:=iv
  have U:e<=1:=eu
  have W:0<=r:=rn
  have E:4*v-3*i<=2*k-w:=K7 so bn
  have F:32<=((2:ℤ)^l)/\ ((2:ℤ)^l)<=32:=K9 lh
  have N:r-e<=2*((r-e)/2)/\ 2*((r-e)/2)<=r-e:=L9 er
  have G:8*((2:ℤ)^l)<=g:=K2
  have B:v<=e:=LI ii iv vn en ve
  have C:k<=r-w/\ r-w<=k:=Kj kn
  have L:g-((2:ℤ)^l*D)<=r+i:=lg
  have A:v<=0 \/2<=r:=N0 ii iv vn vr
  have V:g-((2:ℤ)^l*D)<=32*((g-(2:ℤ)^l*D)/32)/\ 32*((g-(2:ℤ)^l*D)/32)<=g-((2:ℤ)^l*D):=OI ds gd ii iv vn eu en
  by_contra! hn
  have H:1+(2501)*k+(2504)*r+(-4999)*e+(-482)*w+(-2499)*g+(6332)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)+(7019)*e<=0:=OC hn
  obtain A|A:=A
  .exact _c4 _E 17 H K F.1 G B C.2 L A W E
  .obtain O|O:=lt_or_ge i 1
   .obtain P|P:=lt_or_ge v 1
    .exact _c4 _E 18 H P K F.1 G B C.2 L A E
    .obtain M|M:=lt_or_ge ((r-e)/2) 1
     .exact _c1 _E 10 M N.1 A U
     .obtain Q|Q:=lt_or_ge k 3
      .exact _c4 _E 19 O P M Q N.2 B C.2 E
      .obtain S|S:=lt_or_ge ((g-(2:ℤ)^l*D)/32) 1
       .exact _c4 _E 20 H M Q S K F.1 N.2 G T B C.1 V.1
       .exact _c4 _E 21 H S K F.1 G B C.2 L V.2 U E
   .exact _c4 _E 22 H O F.1 G T B C.2 L A E
 .have T:0<=i:=ii
  have o:0<=v:=vn
  have q:i+v<=1:=iv
  have x:0<=e:=en
  have s:e<=1:=eu
  have W:4*v-3*i<=2*k-w:=K7 so bn
  have L:0<=a:=an
  have O:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have E:32<=((2:ℤ)^l)/\ ((2:ℤ)^l)<=32:=K9 lh
  have F:r-e<=2*((r-e)/2)/\ 2*((r-e)/2)<=r-e:=L9 er
  have c:k-r+w<=32*((k-r+w)/32)/\ 32*((k-r+w)/32)<=k-r+w:=OH td ii iv vn eu en
  have G:g<=8*32*(g/256)/\ 8*32*(g/256)<=g:=OH gd ii iv vn eu en
  have f:8*((2:ℤ)^l)<=g:=K2
  have Q:v<=e:=LI ii iv vn en ve
  have H:w<=2*g+a-r/\ 2*g+a-r<=w:=Kj wm
  have U:w<=2*r+i-4*v:=wv
  have P:5*w<=4*g+4*r-2*e+5*i+2:=wp
  have K:v<=0 \/a<=1/\ 1<=a:=N1 ii iv vn va
  have m:0<=((2:ℤ)^l*D) \/k-r+w-32<=2*32*((k-r+w-32)/64)/\ 2*32*((k-r+w-32)/64)<=k-r+w-32:=M9 AE6 lh
  by_contra! hn
  have M:1+(2501)*k+(2504)*r+(-4999)*e+(-482)*w+(-2499)*g+(6332)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)+(7019)*e<=0:=OC hn
  obtain m|m:=m
  .exact _c4 _E 23 M T L E.1 f q Q H.2 U m W
  .obtain V|V:=lt_or_ge ((k-r+w)/32) 11
   .obtain C|C:=lt_or_ge ((k-r+w-32)/64) 5
    .exact _c4 _E 24 M C T L O E.1 f q Q H.2 m.1 W
    .exact _c4 _E 25 V C c.1 m.2
   .obtain C|C:=lt_or_ge ((r-e)/2) 86
    .obtain S|S:=lt_or_ge i 1
     .obtain A|A:=lt_or_ge e 1
      .exact _c4 _E 26 C S A o L E.1 F.1 f H.2 U
      .obtain B|B:=lt_or_ge ((r-e)/2) 85
       .exact _c4 _E 27 S B L E.1 F.1 f H.2 P s
       .obtain N|N:=lt_or_ge k 182
        .obtain y|y:=lt_or_ge (g/256) 2
         .exact _c4 _E 28 V S A B N y F.2 c.2 G.1 P
         .exact _c4 _E 29 C S y L F.1 G.2 H.2 P s
        .obtain K|K:=K
         .obtain xa|xa:=lt_or_ge (g/256) 2
          .exact _c4 _E 30 M A B N xa T O E.2 F.2 G.1 P K
          .exact _c4 _E 29 C S xa L F.1 G.2 H.2 P s
         .exact _c4 _E 31 C S E.1 F.1 f H.2 P K.2 s
     .obtain A|A:=lt_or_ge e 1
      .exact _c5 _E 0 C A o L E.1 F.1 f q H.2 U
      .obtain B|B:=lt_or_ge (g/256) 2
       .exact _c5 _E 1 M V C S A B o O E.2 F.1 c.2 G.1 U
       .exact _c5 _E 2 C B o L F.1 G.2 q H.2 P s
    .obtain K|K:=K
     .obtain A|A:=lt_or_ge i 1
      .obtain B|B:=lt_or_ge k 182
       .obtain N|N:=lt_or_ge (g/256) 2
        .exact _c5 _E 3 V C A B N F.2 c.2 G.1 P x
        .exact _c5 _E 4 M A B N o L O E.2 G.2 H.2 x W
       .obtain N|N:=lt_or_ge (g/256) 2
        .exact _c5 _E 5 M C B N T O E.2 F.2 G.1 Q P K
        .exact _c5 _E 6 M N T L O E.2 G.2 Q H.2 U K W
      .obtain B|B:=lt_or_ge (g/256) 2
       .exact _c5 _E 7 M V C A B O E.2 F.2 c.2 G.1 Q P K
       .exact _c5 _E 8 M A B L O E.2 G.2 Q H.2 U K W
     .obtain A|A:=lt_or_ge (g/256) 2
      .exact _c5 _E 9 M V C A T O E.2 F.2 c.2 G.1 Q H.1 K.1 x
      .exact _c5 _E 10 M A T O E.2 G.2 q Q H.2 U K.2 W
def HWa:ueU:=⟨2501,2504,-4999,-482,-2499,6551,-9999,2500,7019⟩
theorem Ok0 {j l:ℕ} (lj:l+3<=j) (hl:l=5):HWa.Afq 0 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node WW O7 pos floor
 let _E:List Int:=[r,w,e,k,i,v,g,2 ^ l*D,2 ^ l,(r -e)/2,0,0,a,0,0,0,0,0,0,g/256,0,0,0,0,0,0,0,0,0,(k -r+w)/32,0,0,0,0,0,0,(g -(2 ^ l*D))/32,(k -r+w -32)/64]
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=Lw ft lj
 have pd:32∣(2:ℤ)^l:=show (2:ℤ)^5∣2^l from pow_dvd_pow _ (by omega)
 have MN:2∣(2:ℤ)^l:=dvd_trans (by decide:(2:ℤ)∣32) pd
 have gd:256∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have K2:0<g ->8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have YU (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(2:ℤ)^l=32:=by rw[hl];decide
 have AE6 (hn:(2:ℤ)^l*D<0):=(ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [ueU.value,HWa,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .have nd:=node g0
  have sh:=WW g0
  try simp only [g0,lt_self_iff_false,if_false]
  have H:0<=i:=ii
  have f:0<=v:=vn
  have c:i+v<=1:=iv
  have P:e<=1:=eu
  have V:0<=r:=rn
  have s:0<=k+i:=LR ki
  have L:4*v-3*i<=2*k-w:=K7 so bn
  have y:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have G:32<=((2:ℤ)^l)/\ ((2:ℤ)^l)<=32:=K9 lh
  have M:r-e<=2*((r-e)/2)/\ 2*((r-e)/2)<=r-e:=L9 er
  have A:k-r+w<= -((2:ℤ)^l) \/((2:ℤ)^l)<=k-r+w \/k-r+w<=0/\ 0<=k-r+w:=Mc stp
  have O:0<=((2:ℤ)^l*D) \/k-r+w<= -3*((2:ℤ)^l) \/3*((2:ℤ)^l)<=k-r+w \/k-r+w<=((2:ℤ)^l)/\ ((2:ℤ)^l)<=k-r+w \/k-r+w<= -((2:ℤ)^l)/\ -((2:ℤ)^l)<=k-r+w:=N7 YU
  have C:g<=0/\ 0<=g:=Kj g0
  have W:w<=r+i:=wi
  have Q:0<=w \/ -w<=k:=MZ zero
  have N:v<=0 \/2<=r/\ w<=0:=Mo ii iv vn z3
  have o:v<=0 \/0<=w \/1-w<=k:=Mx ii iv vn z3
  have B:i+v<=0 \/e<=0:=Mp ii iv vn en eu nd
  have U:r<=0 \/2<=r \/w<=0 \/2<=w \/k<=1:=N2 sh
  have F:r-k-w<=((2:ℤ)^l*D) \/k-r+w<=((2:ℤ)^l*D):=Md zl
  have q:0<=((2:ℤ)^l*D) \/k-r+w-32<=2*32*((k-r+w-32)/64)/\ 2*32*((k-r+w-32)/64)<=k-r+w-32:=M9 AE6 lh
  by_contra! hn
  have E:1+(2501)*k+(2504)*r+(-4999)*e+(-482)*w+(-2499)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)+(7019)*0<=0:=OD hn g0
  obtain q|q:=q
  .obtain A|A|A:=A
   .exact _c5 _E 11 E H G.1 A C.1 c q P V s
   .exact _c5 _E 12 E H G.1 A C.1 c W q P V
   .obtain B|B:=B
    .obtain xa|xa:=lt_or_ge ((r-e)/2) 0
     .exact VU _E 0 xa M.1 P V
     .obtain S|S:=lt_or_ge e 1
      .exact _c5 _E 13 E S H A.2 C.1 B q V L
      .obtain x|x:=lt_or_ge k 1
       .exact _c2 _E 17 xa S x f M.2 A.2 B L
       .exact _c5 _E 14 E xa x H M.2 A.1 C.1 B q P
    .obtain N|N:=N
     .exact _c5 _E 15 E H A.2 C.1 N B q V L
     .exact _c5 _E 16 E H A.2 C.1 c N.1 N.2 B q
  .obtain Q|Q:=Q
   .obtain F|F:=F
    .obtain B|B:=B
     .obtain S|S:=lt_or_ge ((r-e)/2) 0
      .exact VU _E 0 S M.1 P V
      .obtain A|A|A:=A
       .exact _c5 _E 17 E G.1 A C.1 Q B F P s L
       .obtain U|U|U|U|U:=U
        .exact _c5 _E 18 E S H G.1 M.2 A C.1 W B U F
        .obtain K|K:=lt_or_ge ((r-e)/2) 1
         .exact _c1 _E 10 K M.1 U P
         .exact _c5 _E 19 E K H G.1 M.2 A C.1 W B F P
        .exact _c5 _E 20 E S H G.1 M.2 A C.1 W B U F
        .obtain K|K:=lt_or_ge ((r-e)/2) 1
         .exact _c2 _E 31 K f M.1 W B U P
         .exact _c5 _E 19 E K H G.1 M.2 A C.1 W B F P
        .exact _c3 _E 0 f G.1 A W B U
       .obtain T|T:=lt_or_ge e 1
        .exact _c5 _E 21 E T A.1 C.1 Q B F V L
        .obtain K|K:=lt_or_ge k 1
         .exact _c2 _E 17 S T K f M.2 A.2 B L
         .exact _c5 _E 22 E S K H M.2 A.1 C.1 B F P
     .obtain A|A|A:=A
      .exact _c5 _E 23 E G.1 A C.1 c Q B F s L
      .obtain N|N:=N
       .exact _c5 _E 24 E H G.1 A C.1 W N B F V
       .exact _c5 _E 25 E H G.1 A C.1 c N.1 N.2 B F
      .obtain N|N:=N
       .exact _c5 _E 26 E H C.1 W N B F V L
       .exact _c5 _E 27 E A.1 C.1 c Q N.1 B F L
    .obtain B|B:=B
     .obtain S|S:=lt_or_ge ((r-e)/2) 0
      .exact VU _E 0 S M.1 P V
      .obtain A|A|A:=A
       .obtain T|T:=lt_or_ge e 1
        .exact _c5 _E 28 E T G.1 A C.1 Q B F s L
        .obtain K|K:=lt_or_ge ((r-e)/2) 16
         .exact _c3 _E 9 K f G.1 M.1 A Q B P s
         .obtain O|O|O|O|O:=O
          .exact _c5 _E 29 E K G.1 M.2 A O C.1 Q B P L
          .exact _c5 _E 30 E y G.1 O C.1 Q B P s L
          .exact _c3 _E 12 G.1 A O
          .exact _c3 _E 13 G.1 A O.2
          .obtain m|m:=lt_or_ge k 1
           .exact _c3 _E 14 T K m f G.2 M.2 O.2 B L
           .exact _c5 _E 31 E K m H M.2 C.1 Q B F P
       .exact _c6 _E 0 E H G.1 A C.1 W Q B F P
       .obtain T|T:=lt_or_ge e 1
        .exact _c6 _E 1 E T A.2 C.1 Q B F V L
        .obtain K|K:=lt_or_ge k 1
         .exact _c2 _E 17 S T K f M.2 A.2 B L
         .exact _c6 _E 2 E S K H M.2 C.1 Q B F P
     .obtain A|A|A:=A
      .obtain x|x:=lt_or_ge i 1
       .exact _c6 _E 3 E x G.1 A C.1 Q B F s L
       .exact _c6 _E 4 E x G.1 A C.1 c Q B F s
      .exact _c6 _E 5 E H G.1 A C.1 c W B F V
      .obtain N|N:=N
       .exact _c6 _E 6 E A.2 C.1 Q N B F V L
       .exact _c6 _E 7 E A.2 C.1 c Q N.1 B F L
   .obtain F|F:=F
    .obtain B|B:=B
     .obtain S|S:=lt_or_ge ((r-e)/2) 0
      .exact VU _E 0 S M.1 P V
      .obtain A|A|A:=A
       .exact _c6 _E 8 E H G.1 A C.1 Q B F P L
       .obtain U|U|U|U|U:=U
        .exact _c5 _E 18 E S H G.1 M.2 A C.1 W B U F
        .obtain K|K:=lt_or_ge ((r-e)/2) 1
         .exact _c1 _E 10 K M.1 U P
         .exact _c5 _E 19 E K H G.1 M.2 A C.1 W B F P
        .exact _c5 _E 20 E S H G.1 M.2 A C.1 W B U F
        .obtain K|K:=lt_or_ge ((r-e)/2) 1
         .exact _c2 _E 31 K f M.1 W B U P
         .exact _c5 _E 19 E K H G.1 M.2 A C.1 W B F P
        .exact _c3 _E 0 f G.1 A W B U
       .obtain T|T:=lt_or_ge e 1
        .exact _c6 _E 9 E T H A.1 C.1 B F V L
        .obtain K|K:=lt_or_ge k 1
         .exact _c2 _E 17 S T K f M.2 A.2 B L
         .exact _c5 _E 22 E S K H M.2 A.1 C.1 B F P
     .obtain A|A|A:=A
      .exact _c6 _E 10 E H G.1 A C.1 c Q B F L
      .obtain N|N:=N
       .exact _c5 _E 24 E H G.1 A C.1 W N B F V
       .exact _c5 _E 25 E H G.1 A C.1 c N.1 N.2 B F
      .obtain N|N:=N
       .exact _c5 _E 26 E H C.1 W N B F V L
       .exact _c6 _E 11 E H A.2 C.1 c N.1 N.2 B F
    .obtain B|B:=B
     .obtain S|S:=lt_or_ge ((r-e)/2) 0
      .exact VU _E 0 S M.1 P V
      .obtain A|A|A:=A
       .obtain T|T:=lt_or_ge e 1
        .exact _c6 _E 12 E T H G.1 A C.1 Q B F L
        .obtain K|K:=lt_or_ge ((r-e)/2) 16
         .exact _c3 _E 29 K G.1 M.1 A Q P
         .obtain O|O|O|O|O:=O
          .exact _c6 _E 13 E K H M.2 O C.1 Q B P L
          .exact _c6 _E 14 E H y G.1 O C.1 Q B P L
          .exact _c3 _E 12 G.1 A O
          .exact _c3 _E 13 G.1 A O.2
          .obtain m|m:=lt_or_ge k 1
           .exact _c3 _E 14 T K m f G.2 M.2 O.2 B L
           .exact _c6 _E 15 E K m H y G.2 M.2 C.1 B F P
       .exact _c6 _E 16 E H G.1 A C.1 W B F P V
       .obtain T|T:=lt_or_ge e 1
        .exact _c6 _E 17 E T H C.1 Q B F V L
        .obtain K|K:=lt_or_ge k 1
         .exact _c2 _E 17 S T K f M.2 A.2 B L
         .exact _c6 _E 18 E S K H M.2 A.2 C.1 B F P
     .obtain N|N:=N
      .exact _c6 _E 19 E H C.1 Q N B F V L
      .obtain A|A|A:=A
       .obtain T|T:=lt_or_ge i 1
        .obtain o|o|o:=o
         .exact _c6 _E 20 E H G.1 A C.1 Q o B F L
         .exact _c6 _E 21 E T G.1 A C.1 Q o B F L
         .obtain xb|xb:=lt_or_ge v 1
          .exact _c6 _E 22 E xb H G.1 A C.1 N.2 o B F
          .obtain m|m:=lt_or_ge ((r-e)/2) 17
           .exact _c4 _E 8 m G.1 M.1 A o B
           .obtain O|O|O|O|O:=O
            .exact _c6 _E 23 E m H M.2 O C.1 c o B L
            .exact _c6 _E 24 E H y G.1 O C.1 c o B L
            .exact _c3 _E 12 G.1 A O
            .exact _c3 _E 13 G.1 A O.2
            .exact _c6 _E 25 E m H y G.2 M.2 O.2 C.1 c B L
        .exact _c6 _E 26 E T G.1 A C.1 c Q N.2 B F
       .exact _c6 _E 27 E H G.1 A C.1 c N.1 N.2 B F
       .exact _c6 _E 28 E H A.2 C.1 c N.1 N.2 B F
 have gp:0<g:=by omega
 specialize K2 gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,X4,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .have B:0<=i:=ii
  have C:i+v<=1:=iv
  have M:0<=k+i:=LR ki
  have E:4*v-3*i<=2*k-w:=K7 so bn
  have F:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have G:32<=((2:ℤ)^l)/\ ((2:ℤ)^l)<=32:=K9 lh
  have H:8*((2:ℤ)^l)<=g:=K2
  have K:v<=e:=LI ii iv vn en ve
  have N:g<=r:=gr
  have A:5*g<=4*r \/2*g<=w+r:=fd
  by_contra! hn
  have L:1+(2501)*k+(2504)*r+(-4999)*e+(-482)*w+(-2499)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)+(7019)*e<=0:=OC hn
  obtain A|A:=A
  .exact _c6 _E 29 L B F G.1 H C K A M E
  .exact _c6 _E 30 L B F G.1 H C K N A E
 .have K:0<=i:=ii
  have T:i+v<=1:=iv
  have U:e<=1:=eu
  have W:0<=r:=rn
  have E:4*v-3*i<=2*k-w:=K7 so bn
  have F:32<=((2:ℤ)^l)/\ ((2:ℤ)^l)<=32:=K9 lh
  have N:r-e<=2*((r-e)/2)/\ 2*((r-e)/2)<=r-e:=L9 er
  have G:8*((2:ℤ)^l)<=g:=K2
  have B:v<=e:=LI ii iv vn en ve
  have C:k<=r-w/\ r-w<=k:=Kj kn
  have L:g-((2:ℤ)^l*D)<=r+i:=lg
  have A:v<=0 \/2<=r:=N0 ii iv vn vr
  have V:g-((2:ℤ)^l*D)<=32*((g-(2:ℤ)^l*D)/32)/\ 32*((g-(2:ℤ)^l*D)/32)<=g-((2:ℤ)^l*D):=OI ds gd ii iv vn eu en
  by_contra! hn
  have H:1+(2501)*k+(2504)*r+(-4999)*e+(-482)*w+(-2499)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)+(7019)*e<=0:=OC hn
  obtain A|A:=A
  .exact _c6 _E 31 H K F.1 G B C.2 L A W E
  .obtain O|O:=lt_or_ge i 1
   .obtain P|P:=lt_or_ge v 1
    .exact _c7 _E 0 H P K F.1 G B C.2 L A E
    .obtain M|M:=lt_or_ge ((r-e)/2) 1
     .exact _c1 _E 10 M N.1 A U
     .obtain Q|Q:=lt_or_ge k 3
      .exact _c4 _E 19 O P M Q N.2 B C.2 E
      .obtain S|S:=lt_or_ge ((g-(2:ℤ)^l*D)/32) 1
       .exact _c7 _E 1 H M Q S K F.1 N.2 G T B C.1 V.1
       .exact _c7 _E 2 H S K F.1 G B C.2 L V.2 U E
   .exact _c7 _E 3 H O F.1 G T B C.2 L A E
 .have T:0<=i:=ii
  have o:0<=v:=vn
  have q:i+v<=1:=iv
  have x:0<=e:=en
  have s:e<=1:=eu
  have W:4*v-3*i<=2*k-w:=K7 so bn
  have L:0<=a:=an
  have O:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have E:32<=((2:ℤ)^l)/\ ((2:ℤ)^l)<=32:=K9 lh
  have F:r-e<=2*((r-e)/2)/\ 2*((r-e)/2)<=r-e:=L9 er
  have c:k-r+w<=32*((k-r+w)/32)/\ 32*((k-r+w)/32)<=k-r+w:=OH td ii iv vn eu en
  have G:g<=8*32*(g/256)/\ 8*32*(g/256)<=g:=OH gd ii iv vn eu en
  have f:8*((2:ℤ)^l)<=g:=K2
  have Q:v<=e:=LI ii iv vn en ve
  have H:w<=2*g+a-r/\ 2*g+a-r<=w:=Kj wm
  have U:w<=2*r+i-4*v:=wv
  have P:5*w<=4*g+4*r-2*e+5*i+2:=wp
  have K:v<=0 \/a<=1/\ 1<=a:=N1 ii iv vn va
  have m:0<=((2:ℤ)^l*D) \/k-r+w-32<=2*32*((k-r+w-32)/64)/\ 2*32*((k-r+w-32)/64)<=k-r+w-32:=M9 AE6 lh
  by_contra! hn
  have M:1+(2501)*k+(2504)*r+(-4999)*e+(-482)*w+(-2499)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)+(7019)*e<=0:=OC hn
  obtain m|m:=m
  .exact _c7 _E 4 M T L E.1 f q Q H.2 U m W
  .obtain V|V:=lt_or_ge ((k-r+w)/32) 11
   .obtain C|C:=lt_or_ge ((k-r+w-32)/64) 5
    .exact _c7 _E 5 M C T L O E.1 f q Q H.2 m.1 W
    .exact _c4 _E 25 V C c.1 m.2
   .obtain C|C:=lt_or_ge ((r-e)/2) 86
    .obtain S|S:=lt_or_ge i 1
     .obtain A|A:=lt_or_ge e 1
      .exact _c4 _E 26 C S A o L E.1 F.1 f H.2 U
      .obtain B|B:=lt_or_ge ((r-e)/2) 85
       .exact _c4 _E 27 S B L E.1 F.1 f H.2 P s
       .obtain N|N:=lt_or_ge k 182
        .obtain y|y:=lt_or_ge (g/256) 2
         .exact _c4 _E 28 V S A B N y F.2 c.2 G.1 P
         .exact _c4 _E 29 C S y L F.1 G.2 H.2 P s
        .obtain K|K:=K
         .obtain xa|xa:=lt_or_ge (g/256) 2
          .exact _c7 _E 6 M A B N xa T O E.2 F.2 G.1 P K
          .exact _c4 _E 29 C S xa L F.1 G.2 H.2 P s
         .exact _c4 _E 31 C S E.1 F.1 f H.2 P K.2 s
     .obtain A|A:=lt_or_ge e 1
      .exact _c5 _E 0 C A o L E.1 F.1 f q H.2 U
      .obtain B|B:=lt_or_ge (g/256) 2
       .exact _c7 _E 7 M V C S A B o O E.2 F.1 c.2 G.1 U
       .exact _c5 _E 2 C B o L F.1 G.2 q H.2 P s
    .obtain K|K:=K
     .obtain A|A:=lt_or_ge i 1
      .obtain B|B:=lt_or_ge k 182
       .obtain N|N:=lt_or_ge (g/256) 2
        .exact _c5 _E 3 V C A B N F.2 c.2 G.1 P x
        .exact _c7 _E 8 M A B N o L O E.2 G.2 H.2 x W
       .obtain N|N:=lt_or_ge (g/256) 2
        .exact _c7 _E 9 M C B N T O E.2 F.2 G.1 Q P K
        .exact _c7 _E 10 M N T L O E.2 G.2 Q H.2 U K W
      .obtain B|B:=lt_or_ge (g/256) 2
       .exact _c7 _E 11 M V C A B O E.2 F.2 c.2 G.1 Q P K
       .exact _c7 _E 12 M A B L O E.2 G.2 Q H.2 U K W
     .obtain A|A:=lt_or_ge (g/256) 2
      .exact _c7 _E 13 M V C A T O E.2 F.2 c.2 G.1 Q H.1 K.1 x
      .exact _c7 _E 14 M A T O E.2 G.2 q Q H.2 U K.2 W
def HWc:ueU:=⟨2501,2505,-4999,-441,-2499,2943,-9999,2500,0⟩
theorem Ok2 {j l:ℕ} (lj:l+3<=j) (hl:4<=l):HWc.Afq 0 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node WW O7 pos floor
 let _E:List Int:=[r,w,e,k,i,v,g,2 ^ l*D,2 ^ l,(r -e)/2,0,(g -(2 ^ l*D))/16,a,0,0,0,0,0,0,0,0,0,0,0,0,0,(r -(2 ^ l) -e)/2]
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=Lw ft lj
 have pd:16∣(2:ℤ)^l:=show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)
 have MN:2∣(2:ℤ)^l:=dvd_trans (by decide:(2:ℤ)∣16) pd
 have gd:128∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have K2:0<g ->8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have YU (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(16:ℤ)<=2^l:=show (2:ℤ)^4<=2^l from pow_le_pow_right₀ (by decide) hl
 have AE6 (hn:(2:ℤ)^l*D<0):=(ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [ueU.value,HWc,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .have nd:=node g0
  have sh:=WW g0
  try simp only [g0,lt_self_iff_false,if_false]
  have N:0<=i:=ii
  have S:0<=v:=vn
  have H:i+v<=1:=iv
  have P:e<=1:=eu
  have xb:0<=r:=rn
  have L:0<=k+i:=LR ki
  have m:4*v-3*i<=2*k-w:=K7 so bn
  have xY:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have V:16<=((2:ℤ)^l):=lh
  have C:r-e<=2*((r-e)/2)/\ 2*((r-e)/2)<=r-e:=L9 er
  have M:k-r+w<= -((2:ℤ)^l) \/((2:ℤ)^l)<=k-r+w \/k-r+w<=0/\ 0<=k-r+w:=Mc stp
  have W:0<=((2:ℤ)^l*D) \/k-r+w<= -3*((2:ℤ)^l) \/3*((2:ℤ)^l)<=k-r+w \/k-r+w<=((2:ℤ)^l)/\ ((2:ℤ)^l)<=k-r+w \/k-r+w<= -((2:ℤ)^l)/\ -((2:ℤ)^l)<=k-r+w:=N7 YU
  have B:g<=0/\ 0<=g:=Kj g0
  have xa:w<=r+i:=wi
  have K:0<=w \/ -w<=k:=MZ zero
  have O:v<=0 \/2<=r/\ w<=0:=Mo ii iv vn z3
  have q:v<=0 \/0<=w \/1-w<=k:=Mx ii iv vn z3
  have A:i+v<=0 \/e<=0:=Mp ii iv vn en eu nd
  have y:r<=0 \/2<=r \/w<=0 \/2<=w \/k<=1:=N2 sh
  have G:r-k-w<=((2:ℤ)^l*D) \/k-r+w<=((2:ℤ)^l*D):=Md zl
  have E:g-((2:ℤ)^l*D)<=16*((g-(2:ℤ)^l*D)/16)/\ 16*((g-(2:ℤ)^l*D)/16)<=g-((2:ℤ)^l*D):=OI ds gd ii iv vn eu en
  have xZ:r-((2:ℤ)^l)-e<=2*((r-(2:ℤ)^l-e)/2)/\ 2*((r-(2:ℤ)^l-e)/2)<=r-((2:ℤ)^l)-e:=OI er MN ii iv vn eu en
  by_contra! hn
  have F:1+(2501)*k+(2505)*r+(-4999)*e+(-441)*w+(-2499)*g+(2943)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)<=0:=OD hn g0
  obtain K|K:=K
  .obtain G|G:=G
   .obtain A|A:=A
    .obtain x|x:=lt_or_ge ((r-e)/2) 0
     .exact VU _E 0 x C.1 P xb
     .obtain M|M|M:=M
      .exact _c7 _E 15 F V M B.1 K A G P L m
      .obtain y|y|y|y|y:=y
       .exact _c7 _E 16 F x N V C.2 M B.1 xa A y G
       .obtain c|c:=lt_or_ge ((r-e)/2) 1
        .exact _c1 _E 10 c C.1 y P
        .exact _c7 _E 17 F c N V C.2 M B.1 xa A G P
       .exact _c7 _E 18 F x N V C.2 M B.1 xa A y G
       .obtain c|c:=lt_or_ge ((r-e)/2) 1
        .exact _c2 _E 31 c S C.1 xa A y P
        .exact _c7 _E 17 F c N V C.2 M B.1 xa A G P
       .exact _c7 _E 19 S V M xa A y
      .obtain s|s:=lt_or_ge e 1
       .exact _c7 _E 20 F s M.1 B.1 K A G xb m
       .obtain c|c:=lt_or_ge k 1
        .exact _c2 _E 17 x s c S C.2 M.2 A m
        .exact _c7 _E 21 F x c N C.2 M.1 B.1 A G P
    .obtain M|M|M:=M
     .exact _c7 _E 22 F V M B.1 H K A G L m
     .obtain O|O:=O
      .exact _c7 _E 23 F N V M B.1 xa O A G xb
      .exact _c7 _E 24 F N V M B.1 H O.1 O.2 A G
     .obtain O|O:=O
      .exact _c7 _E 25 F M.1 B.1 K O A G xb m
      .exact _c7 _E 26 F M.1 B.1 H K O.1 A G m
   .obtain A|A:=A
    .obtain x|x:=lt_or_ge ((r-e)/2) 0
     .exact VU _E 0 x C.1 P xb
     .obtain M|M|M:=M
      .obtain s|s:=lt_or_ge ((r-e)/2) 8
       .exact _c7 _E 27 s S V C.1 M K A P L
       .obtain c|c:=lt_or_ge e 1
        .exact _c7 _E 28 F s c C.2 B.1 K A G L m
        .obtain W|W|W|W|W:=W
         .exact _c7 _E 29 F s V C.2 M W B.1 K A P m
         .exact _c7 _E 30 F xY V W B.1 K A P L m
         .exact _c7 _E 31 V M W
         .exact _c8 _E 0 V M W.2
         .obtain Q|Q:=lt_or_ge k 1
          .obtain f|f:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 1
           .exact _c8 _E 1 F s Q f C.2 B.2 K A E.1 P m
           .obtain U|U:=lt_or_ge ((r-(2:ℤ)^l-e)/2) 0
            .exact _c8 _E 2 U S M K A xZ.1 P L
            .exact _c8 _E 3 U c Q S W.2 A xZ.2 m
          .exact _c8 _E 4 F s Q N C.2 B.1 K A G P
      .exact _c8 _E 5 F N V M B.1 xa A G P xb
      .obtain s|s:=lt_or_ge e 1
       .exact _c8 _E 6 F s M.2 B.1 K A G xb m
       .obtain c|c:=lt_or_ge k 1
        .exact _c2 _E 17 x s c S C.2 M.2 A m
        .exact _c8 _E 7 F x c N C.2 B.1 K A G P
    .obtain M|M|M:=M
     .obtain xW|xW:=lt_or_ge ((r-e)/2) 8
      .exact _c8 _E 8 xW S V C.1 M H K A L
      .obtain W|W|W|W|W:=W
       .exact _c8 _E 9 F xW V C.2 M W B.1 H K A m
       .exact _c8 _E 10 F xY V W B.1 H K A L m
       .exact _c7 _E 31 V M W
       .exact _c8 _E 0 V M W.2
       .obtain O|O:=O
        .obtain T|T:=lt_or_ge w 1
         .obtain Q|Q:=lt_or_ge i 1
          .exact _c8 _E 11 F xW Q C.2 B.1 K O A G L
          .obtain f|f:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 2
           .exact _c8 _E 12 F xW T Q f C.2 B.2 O A E.1 L
           .obtain U|U:=lt_or_ge ((r-e)/2) 16
            .exact _c8 _E 13 U f S C.1 B.1 H K A G E.2 L
            .obtain o|o:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 3
             .exact _c8 _E 14 F U o T Q C.2 B.2 O A E.1 L
             .obtain xc|xc:=lt_or_ge ((r-e)/2) 24
              .exact _c8 _E 15 o xc S C.1 B.1 H K A G E.2 L
              .obtain xd|xd:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 4
               .exact _c8 _E 16 F xc xd T Q C.2 B.2 O A E.1 L
               .obtain xe|xe:=lt_or_ge ((r-e)/2) 32
                .exact _c8 _E 17 xd xe S C.1 B.1 H K A G E.2 L
                .obtain xf|xf:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 5
                 .exact _c8 _E 18 F xe xf T Q C.2 B.2 O A E.1 L
                 .obtain xg|xg:=lt_or_ge ((r-e)/2) 40
                  .exact _c8 _E 19 xf xg S C.1 B.1 H K A G E.2 L
                  .obtain xh|xh:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 6
                   .exact _c8 _E 20 F xg xh T Q C.2 B.2 O A E.1 L
                   .obtain xi|xi:=lt_or_ge ((r-e)/2) 48
                    .exact _c8 _E 21 xh xi S C.1 B.1 H K A G E.2 L
                    .obtain xj|xj:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 7
                     .exact _c8 _E 22 F xi xj T Q C.2 B.2 O A E.1 L
                     .obtain xk|xk:=lt_or_ge ((r-e)/2) 56
                      .exact _c8 _E 23 xj xk S C.1 B.1 H K A G E.2 L
                      .obtain xl|xl:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 8
                       .exact _c8 _E 24 F xk xl T Q C.2 B.2 O A E.1 L
                       .obtain xm|xm:=lt_or_ge ((r-e)/2) 64
                        .exact _c8 _E 25 xl xm S C.1 B.1 H K A G E.2 L
                        .obtain xn|xn:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 9
                         .exact _c8 _E 26 F xm xn T Q C.2 B.2 O A E.1 L
                         .obtain xo|xo:=lt_or_ge ((r-e)/2) 72
                          .exact _c8 _E 27 xn xo S C.1 B.1 H K A G E.2 L
                          .obtain xp|xp:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 10
                           .exact _c8 _E 28 F xo xp T Q C.2 B.2 O A E.1 L
                           .obtain xq|xq:=lt_or_ge ((r-e)/2) 80
                            .exact _c8 _E 29 xp xq S C.1 B.1 H K A G E.2 L
                            .obtain xr|xr:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 11
                             .exact _c8 _E 30 F xq xr T Q C.2 B.2 O A E.1 L
                             .obtain xs|xs:=lt_or_ge ((r-e)/2) 88
                              .exact _c8 _E 31 xr xs S C.1 B.1 H K A G E.2 L
                              .obtain xt|xt:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 12
                               .exact _c9 _E 0 F xs xt T Q C.2 B.2 O A E.1 L
                               .obtain xu|xu:=lt_or_ge ((r-e)/2) 96
                                .exact _c9 _E 1 xt xu S C.1 B.1 H K A G E.2 L
                                .obtain xv|xv:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 13
                                 .exact _c9 _E 2 F xu xv T Q C.2 B.2 O A E.1 L
                                 .obtain xw|xw:=lt_or_ge ((r-e)/2) 104
                                  .exact _c9 _E 3 xv xw S C.1 B.1 H K A G E.2 L
                                  .obtain xx|xx:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 14
                                   .exact _c9 _E 4 F xw xx T Q C.2 B.2 O A E.1 L
                                   .obtain xy|xy:=lt_or_ge ((r-e)/2) 112
                                    .exact _c9 _E 5 xx xy S C.1 B.1 H K A G E.2 L
                                    .obtain xz|xz:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 15
                                     .exact _c9 _E 6 F xy xz T Q C.2 B.2 O A E.1 L
                                     .obtain xA|xA:=lt_or_ge ((r-e)/2) 120
                                      .exact _c9 _E 7 xz xA S C.1 B.1 H K A G E.2 L
                                      .obtain xB|xB:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 16
                                       .exact _c9 _E 8 F xA xB T Q C.2 B.2 O A E.1 L
                                       .obtain xC|xC:=lt_or_ge ((r-e)/2) 128
                                        .exact _c9 _E 9 xB xC S C.1 B.1 H K A G E.2 L
                                        .obtain xD|xD:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 17
                                         .exact _c9 _E 10 F xC xD T Q C.2 B.2 O A E.1 L
                                         .obtain xE|xE:=lt_or_ge ((r-e)/2) 136
                                          .exact _c9 _E 11 xD xE S C.1 B.1 H K A G E.2 L
                                          .obtain xF|xF:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 18
                                           .exact _c9 _E 12 F xE xF T Q C.2 B.2 O A E.1 L
                                           .obtain xG|xG:=lt_or_ge ((r-e)/2) 144
                                            .exact _c9 _E 13 xF xG S C.1 B.1 H K A G E.2 L
                                            .obtain xH|xH:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 19
                                             .exact _c9 _E 14 F xG xH T Q C.2 B.2 O A E.1 L
                                             .obtain xI|xI:=lt_or_ge ((r-e)/2) 152
                                              .exact _c9 _E 15 xH xI S C.1 B.1 H K A G E.2 L
                                              .obtain xJ|xJ:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 20
                                               .exact _c9 _E 16 F xI xJ T Q C.2 B.2 O A E.1 L
                                               .obtain xK|xK:=lt_or_ge ((r-e)/2) 160
                                                .exact _c9 _E 17 xJ xK S C.1 B.1 H K A G E.2 L
                                                .obtain xL|xL:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 21
                                                 .exact _c9 _E 18 F xK xL T Q C.2 B.2 O A E.1 L
                                                 .obtain xM|xM:=lt_or_ge ((r-e)/2) 168
                                                  .exact _c9 _E 19 xL xM S C.1 B.1 H K A G E.2 L
                                                  .obtain xN|xN:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 22
                                                   .exact _c9 _E 20 F xM xN T Q C.2 B.2 O A E.1 L
                                                   .obtain xO|xO:=lt_or_ge ((r-e)/2) 176
                                                    .exact _c9 _E 21 xN xO S C.1 B.1 H K A G E.2 L
                                                    .obtain xP|xP:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 23
                                                     .exact _c9 _E 22 F xO xP T Q C.2 B.2 O A E.1 L
                                                     .obtain xQ|xQ:=lt_or_ge ((r-e)/2) 184
                                                      .exact _c9 _E 23 xP xQ S C.1 B.1 H K A G E.2 L
                                                      .obtain xR|xR:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 24
                                                       .exact _c9 _E 24 F xQ xR T Q C.2 B.2 O A E.1 L
                                                       .obtain xS|xS:=lt_or_ge ((r-e)/2) 192
                                                        .exact _c9 _E 25 xR xS S C.1 B.1 H K A G E.2 L
                                                        .obtain xT|xT:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 25
                                                         .exact _c9 _E 26 F xS xT T Q C.2 B.2 O A E.1 L
                                                         .obtain xU|xU:=lt_or_ge ((r-e)/2) 200
                                                          .exact _c9 _E 27 xT xU S C.1 B.1 H K A G E.2 L
                                                          .obtain xV|xV:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 26
                                                           .exact _c9 _E 28 F xU xV T Q C.2 B.2 O A E.1 L
                                                           .exact _c9 _E 29 F xV B.1 H K O A G E.2 L
         .exact _c9 _E 30 F xW T C.2 B.1 H A G L m
        .obtain T|T:=lt_or_ge i 1
         .exact _c9 _E 31 F xW T C.2 B.1 K A G L m
         .obtain Q|Q:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 2
          .exact AUM _E 0 F xW T Q C.2 B.2 H O.2 A E.1 L
          .obtain f|f:=lt_or_ge ((r-e)/2) 16
           .exact AUM _E 1 Q f S C.1 B.1 H K A G E.2 L
           .obtain U|U:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 3
            .exact AUM _E 2 F U T f C.2 B.2 H O.2 A E.1 L
            .obtain o|o:=lt_or_ge ((r-e)/2) 24
             .exact _c8 _E 15 U o S C.1 B.1 H K A G E.2 L
             .obtain xc|xc:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 4
              .exact AUM _E 3 F o xc T C.2 B.2 H O.2 A E.1 L
              .obtain xd|xd:=lt_or_ge ((r-e)/2) 32
               .exact _c8 _E 17 xc xd S C.1 B.1 H K A G E.2 L
               .obtain xe|xe:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 5
                .exact AUM _E 4 F xd xe T C.2 B.2 H O.2 A E.1 L
                .obtain xf|xf:=lt_or_ge ((r-e)/2) 40
                 .exact _c8 _E 19 xe xf S C.1 B.1 H K A G E.2 L
                 .obtain xg|xg:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 6
                  .exact AUM _E 5 F xf xg T C.2 B.2 H O.2 A E.1 L
                  .obtain xh|xh:=lt_or_ge ((r-e)/2) 48
                   .exact _c8 _E 21 xg xh S C.1 B.1 H K A G E.2 L
                   .obtain xi|xi:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 7
                    .exact AUM _E 6 F xh xi T C.2 B.2 H O.2 A E.1 L
                    .obtain xj|xj:=lt_or_ge ((r-e)/2) 56
                     .exact _c8 _E 23 xi xj S C.1 B.1 H K A G E.2 L
                     .obtain xk|xk:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 8
                      .exact AUM _E 7 F xj xk T C.2 B.2 H O.2 A E.1 L
                      .obtain xl|xl:=lt_or_ge ((r-e)/2) 64
                       .exact _c8 _E 25 xk xl S C.1 B.1 H K A G E.2 L
                       .obtain xm|xm:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 9
                        .exact AUM _E 8 F xl xm T C.2 B.2 H O.2 A E.1 L
                        .obtain xn|xn:=lt_or_ge ((r-e)/2) 72
                         .exact _c8 _E 27 xm xn S C.1 B.1 H K A G E.2 L
                         .obtain xo|xo:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 10
                          .exact AUM _E 9 F xn xo T C.2 B.2 H O.2 A E.1 L
                          .obtain xp|xp:=lt_or_ge ((r-e)/2) 80
                           .exact _c8 _E 29 xo xp S C.1 B.1 H K A G E.2 L
                           .obtain xq|xq:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 11
                            .exact AUM _E 10 F xp xq T C.2 B.2 H O.2 A E.1 L
                            .obtain xr|xr:=lt_or_ge ((r-e)/2) 88
                             .exact _c8 _E 31 xq xr S C.1 B.1 H K A G E.2 L
                             .obtain xs|xs:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 12
                              .exact AUM _E 11 F xr xs T C.2 B.2 H O.2 A E.1 L
                              .obtain xt|xt:=lt_or_ge ((r-e)/2) 96
                               .exact _c9 _E 1 xs xt S C.1 B.1 H K A G E.2 L
                               .obtain xu|xu:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 13
                                .exact AUM _E 12 F xt xu T C.2 B.2 H O.2 A E.1 L
                                .obtain xv|xv:=lt_or_ge ((r-e)/2) 104
                                 .exact _c9 _E 3 xu xv S C.1 B.1 H K A G E.2 L
                                 .obtain xw|xw:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 14
                                  .exact AUM _E 13 F xv xw T C.2 B.2 H O.2 A E.1 L
                                  .obtain xx|xx:=lt_or_ge ((r-e)/2) 112
                                   .exact _c9 _E 5 xw xx S C.1 B.1 H K A G E.2 L
                                   .obtain xy|xy:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 15
                                    .exact AUM _E 14 F xx xy T C.2 B.2 H O.2 A E.1 L
                                    .obtain xz|xz:=lt_or_ge ((r-e)/2) 120
                                     .exact _c9 _E 7 xy xz S C.1 B.1 H K A G E.2 L
                                     .obtain xA|xA:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 16
                                      .exact AUM _E 15 F xz xA T C.2 B.2 H O.2 A E.1 L
                                      .obtain xB|xB:=lt_or_ge ((r-e)/2) 128
                                       .exact _c9 _E 9 xA xB S C.1 B.1 H K A G E.2 L
                                       .obtain xC|xC:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 17
                                        .exact AUM _E 16 F xB xC T C.2 B.2 H O.2 A E.1 L
                                        .obtain xD|xD:=lt_or_ge ((r-e)/2) 136
                                         .exact _c9 _E 11 xC xD S C.1 B.1 H K A G E.2 L
                                         .obtain xE|xE:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 18
                                          .exact AUM _E 17 F xD xE T C.2 B.2 H O.2 A E.1 L
                                          .obtain xF|xF:=lt_or_ge ((r-e)/2) 144
                                           .exact _c9 _E 13 xE xF S C.1 B.1 H K A G E.2 L
                                           .obtain xG|xG:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 19
                                            .exact AUM _E 18 F xF xG T C.2 B.2 H O.2 A E.1 L
                                            .obtain xH|xH:=lt_or_ge ((r-e)/2) 152
                                             .exact _c9 _E 15 xG xH S C.1 B.1 H K A G E.2 L
                                             .obtain xI|xI:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 20
                                              .exact AUM _E 19 F xH xI T C.2 B.2 H O.2 A E.1 L
                                              .obtain xJ|xJ:=lt_or_ge ((r-e)/2) 160
                                               .exact _c9 _E 17 xI xJ S C.1 B.1 H K A G E.2 L
                                               .obtain xK|xK:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 21
                                                .exact AUM _E 20 F xJ xK T C.2 B.2 H O.2 A E.1 L
                                                .obtain xL|xL:=lt_or_ge ((r-e)/2) 168
                                                 .exact _c9 _E 19 xK xL S C.1 B.1 H K A G E.2 L
                                                 .obtain xM|xM:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 22
                                                  .exact AUM _E 21 F xL xM T C.2 B.2 H O.2 A E.1 L
                                                  .obtain xN|xN:=lt_or_ge ((r-e)/2) 176
                                                   .exact _c9 _E 21 xM xN S C.1 B.1 H K A G E.2 L
                                                   .obtain xO|xO:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 23
                                                    .exact AUM _E 22 F xN xO T C.2 B.2 H O.2 A E.1 L
                                                    .obtain xP|xP:=lt_or_ge ((r-e)/2) 184
                                                     .exact _c9 _E 23 xO xP S C.1 B.1 H K A G E.2 L
                                                     .obtain xQ|xQ:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 24
                                                      .exact AUM _E 23 F xP xQ T C.2 B.2 H O.2 A E.1 L
                                                      .obtain xR|xR:=lt_or_ge ((r-e)/2) 192
                                                       .exact _c9 _E 25 xQ xR S C.1 B.1 H K A G E.2 L
                                                       .obtain xS|xS:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 25
                                                        .exact AUM _E 24 F xR xS T C.2 B.2 H O.2 A E.1 L
                                                        .obtain xT|xT:=lt_or_ge ((r-e)/2) 200
                                                         .exact _c9 _E 27 xS xT S C.1 B.1 H K A G E.2 L
                                                         .obtain xU|xU:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 26
                                                          .exact AUM _E 25 F xT xU T C.2 B.2 H O.2 A E.1 L
                                                          .exact AUM _E 26 F xU T B.1 H K A G E.2 L
     .exact AUM _E 27 F N V M B.1 H xa K A G
     .obtain O|O:=O
      .exact AUM _E 28 F M.2 B.1 K O A G xb m
      .exact AUM _E 29 F M.2 B.1 H K O.1 A G m
  .obtain G|G:=G
   .obtain A|A:=A
    .obtain x|x:=lt_or_ge ((r-e)/2) 0
     .exact VU _E 0 x C.1 P xb
     .obtain M|M|M:=M
      .exact AUM _E 30 F N V M B.1 K A G P m
      .obtain y|y|y|y|y:=y
       .exact _c7 _E 16 F x N V C.2 M B.1 xa A y G
       .obtain c|c:=lt_or_ge ((r-e)/2) 1
        .exact _c1 _E 10 c C.1 y P
        .exact _c7 _E 17 F c N V C.2 M B.1 xa A G P
       .exact _c7 _E 18 F x N V C.2 M B.1 xa A y G
       .obtain c|c:=lt_or_ge ((r-e)/2) 1
        .exact _c2 _E 31 c S C.1 xa A y P
        .exact _c7 _E 17 F c N V C.2 M B.1 xa A G P
       .exact _c7 _E 19 S V M xa A y
      .obtain s|s:=lt_or_ge e 1
       .exact AUM _E 31 F s N M.1 B.1 A G xb m
       .obtain c|c:=lt_or_ge k 1
        .exact _c2 _E 17 x s c S C.2 M.2 A m
        .exact _c7 _E 21 F x c N C.2 M.1 B.1 A G P
    .obtain M|M|M:=M
     .exact AOc _E 0 F N V M B.1 H K A G m
     .obtain O|O:=O
      .exact _c7 _E 23 F N V M B.1 xa O A G xb
      .exact _c7 _E 24 F N V M B.1 H O.1 O.2 A G
     .obtain O|O:=O
      .exact AOc _E 1 F N M.1 B.1 O A G xb m
      .exact AOc _E 2 F N M.2 B.1 H O.1 O.2 A G
   .obtain A|A:=A
    .obtain x|x:=lt_or_ge ((r-e)/2) 0
     .exact VU _E 0 x C.1 P xb
     .obtain M|M|M:=M
      .obtain s|s:=lt_or_ge e 1
       .exact AOc _E 3 F s N V M B.1 K A G m
       .obtain c|c:=lt_or_ge ((r-e)/2) 8
        .exact AOc _E 4 c V C.1 M K P
        .obtain W|W|W|W|W:=W
         .exact AOc _E 5 F c N C.2 W B.1 K A P m
         .exact AOc _E 6 F N xY V W B.1 K A P m
         .exact _c7 _E 31 V M W
         .exact _c8 _E 0 V M W.2
         .obtain Q|Q:=lt_or_ge k 1
          .obtain f|f:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 1
           .exact AOc _E 7 F c Q f C.2 B.2 K A E.1 P m
           .obtain U|U:=lt_or_ge ((r-(2:ℤ)^l-e)/2) 0
            .exact AOc _E 8 U M K xZ.1 P
            .exact _c8 _E 3 U s Q S W.2 A xZ.2 m
          .obtain f|f:=lt_or_ge w 0
           .obtain U|U:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 2
            .exact AOc _E 9 F U c Q f N C.2 B.2 A E.1 P
            .obtain o|o:=lt_or_ge ((r-e)/2) 16
             .exact AOc _E 10 U o C.1 B.1 K G E.2 P
             .obtain xc|xc:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 3
              .exact AOc _E 11 F o xc Q f N C.2 B.2 A E.1 P
              .obtain xd|xd:=lt_or_ge ((r-e)/2) 24
               .exact AOc _E 12 xc xd C.1 B.1 K G E.2 P
               .obtain xe|xe:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 4
                .exact AOc _E 13 F xd xe Q f N C.2 B.2 A E.1 P
                .obtain xf|xf:=lt_or_ge ((r-e)/2) 32
                 .exact AOc _E 14 xe xf C.1 B.1 K G E.2 P
                 .obtain xg|xg:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 5
                  .exact AOc _E 15 F xf xg Q f N C.2 B.2 A E.1 P
                  .obtain xh|xh:=lt_or_ge ((r-e)/2) 40
                   .exact AOc _E 16 xg xh C.1 B.1 K G E.2 P
                   .obtain xi|xi:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 6
                    .exact AOc _E 17 F xh xi Q f N C.2 B.2 A E.1 P
                    .obtain xj|xj:=lt_or_ge ((r-e)/2) 48
                     .exact AOc _E 18 xi xj C.1 B.1 K G E.2 P
                     .obtain xk|xk:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 7
                      .exact AOc _E 19 F xj xk Q f N C.2 B.2 A E.1 P
                      .obtain xl|xl:=lt_or_ge ((r-e)/2) 56
                       .exact AOc _E 20 xk xl C.1 B.1 K G E.2 P
                       .obtain xm|xm:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 8
                        .exact AOc _E 21 F xl xm Q f N C.2 B.2 A E.1 P
                        .obtain xn|xn:=lt_or_ge ((r-e)/2) 64
                         .exact AOc _E 22 xm xn C.1 B.1 K G E.2 P
                         .obtain xo|xo:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 9
                          .exact AOc _E 23 F xn xo Q f N C.2 B.2 A E.1 P
                          .obtain xp|xp:=lt_or_ge ((r-e)/2) 72
                           .exact AOc _E 24 xo xp C.1 B.1 K G E.2 P
                           .obtain xq|xq:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 10
                            .exact AOc _E 25 F xp xq Q f N C.2 B.2 A E.1 P
                            .obtain xr|xr:=lt_or_ge ((r-e)/2) 80
                             .exact AOc _E 26 xq xr C.1 B.1 K G E.2 P
                             .obtain xs|xs:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 11
                              .exact AOc _E 27 F xr xs Q f N C.2 B.2 A E.1 P
                              .obtain xt|xt:=lt_or_ge ((r-e)/2) 88
                               .exact AOc _E 28 xs xt C.1 B.1 K G E.2 P
                               .obtain xu|xu:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 12
                                .exact AOc _E 29 F xt xu Q f N C.2 B.2 A E.1 P
                                .obtain xv|xv:=lt_or_ge ((r-e)/2) 96
                                 .exact AOc _E 30 xu xv C.1 B.1 K G E.2 P
                                 .obtain xw|xw:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 13
                                  .exact AOc _E 31 F xv xw Q f N C.2 B.2 A E.1 P
                                  .obtain xx|xx:=lt_or_ge ((r-e)/2) 104
                                   .exact ASA _E 0 xw xx C.1 B.1 K G E.2 P
                                   .obtain xy|xy:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 14
                                    .exact ASA _E 1 F xx xy Q f N C.2 B.2 A E.1 P
                                    .obtain xz|xz:=lt_or_ge ((r-e)/2) 112
                                     .exact ASA _E 2 xy xz C.1 B.1 K G E.2 P
                                     .obtain xA|xA:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 15
                                      .exact ASA _E 3 F xz xA Q f N C.2 B.2 A E.1 P
                                      .obtain xB|xB:=lt_or_ge ((r-e)/2) 120
                                       .exact ASA _E 4 xA xB C.1 B.1 K G E.2 P
                                       .obtain xC|xC:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 16
                                        .exact ASA _E 5 F xB xC Q f N C.2 B.2 A E.1 P
                                        .obtain xD|xD:=lt_or_ge ((r-e)/2) 128
                                         .exact ASA _E 6 xC xD C.1 B.1 K G E.2 P
                                         .obtain xE|xE:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 17
                                          .exact ASA _E 7 F xD xE Q f N C.2 B.2 A E.1 P
                                          .obtain xF|xF:=lt_or_ge ((r-e)/2) 136
                                           .exact ASA _E 8 xE xF C.1 B.1 K G E.2 P
                                           .obtain xG|xG:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 18
                                            .exact ASA _E 9 F xF xG Q f N C.2 B.2 A E.1 P
                                            .obtain xH|xH:=lt_or_ge ((r-e)/2) 144
                                             .exact ASA _E 10 xG xH C.1 B.1 K G E.2 P
                                             .obtain xI|xI:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 19
                                              .exact ASA _E 11 F xH xI Q f N C.2 B.2 A E.1 P
                                              .obtain xJ|xJ:=lt_or_ge ((r-e)/2) 152
                                               .exact ASA _E 12 xI xJ C.1 B.1 K G E.2 P
                                               .obtain xK|xK:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 20
                                                .exact ASA _E 13 F xJ xK Q f N C.2 B.2 A E.1 P
                                                .obtain xL|xL:=lt_or_ge ((r-e)/2) 160
                                                 .exact ASA _E 14 xK xL C.1 B.1 K G E.2 P
                                                 .obtain xM|xM:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 21
                                                  .exact ASA _E 15 F xL xM Q f N C.2 B.2 A E.1 P
                                                  .obtain xN|xN:=lt_or_ge ((r-e)/2) 168
                                                   .exact ASA _E 16 xM xN C.1 B.1 K G E.2 P
                                                   .obtain xO|xO:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 22
                                                    .exact ASA _E 17 F xN xO Q f N C.2 B.2 A E.1 P
                                                    .obtain xP|xP:=lt_or_ge ((r-e)/2) 176
                                                     .exact ASA _E 18 xO xP C.1 B.1 K G E.2 P
                                                     .obtain xQ|xQ:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 23
                                                      .exact ASA _E 19 F xP xQ Q f N C.2 B.2 A E.1 P
                                                      .obtain xR|xR:=lt_or_ge ((r-e)/2) 184
                                                       .exact ASA _E 20 xQ xR C.1 B.1 K G E.2 P
                                                       .obtain xS|xS:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 24
                                                        .exact ASA _E 21 F xR xS Q f N C.2 B.2 A E.1 P
                                                        .obtain xT|xT:=lt_or_ge ((r-e)/2) 192
                                                         .exact ASA _E 22 xS xT C.1 B.1 K G E.2 P
                                                         .obtain xU|xU:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 25
                                                          .exact ASA _E 23 F xT xU Q f N C.2 B.2 A E.1 P
                                                          .obtain xV|xV:=lt_or_ge ((r-e)/2) 200
                                                           .exact ASA _E 24 xU xV C.1 B.1 K G E.2 P
                                                           .obtain xX|xX:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 26
                                                            .exact ASA _E 25 F xV xX Q f N C.2 B.2 A E.1 P
                                                            .exact ASA _E 26 F xX Q N B.1 K A G E.2 P
           .exact ASA _E 27 F c Q f N C.2 B.1 A G P
      .exact _c8 _E 5 F N V M B.1 xa A G P xb
      .obtain s|s:=lt_or_ge e 1
       .exact ASA _E 28 F s N B.1 K A G xb m
       .obtain c|c:=lt_or_ge k 1
        .exact _c2 _E 17 x s c S C.2 M.2 A m
        .exact ASA _E 29 F x c N C.2 M.2 B.1 A G P
    .obtain O|O:=O
     .exact ASA _E 30 F N B.1 K O A G xb m
     .obtain M|M|M:=M
      .obtain s|s:=lt_or_ge i 1
       .obtain q|q|q:=q
        .exact ASA _E 31 F N V M B.1 K q A G m
        .exact AQJ _E 0 F s V M B.1 K q A G m
        .obtain T|T:=lt_or_ge v 1
         .exact AQJ _E 1 F T N V M B.1 O.2 q A G
         .obtain Q|Q:=lt_or_ge ((r-e)/2) 9
          .exact AQJ _E 2 Q V C.1 M q A
          .obtain W|W|W|W|W:=W
           .exact AQJ _E 3 F Q N C.2 W B.1 H q A m
           .exact AQJ _E 4 F N xY V W B.1 H q A m
           .exact _c7 _E 31 V M W
           .exact _c8 _E 0 V M W.2
           .obtain U|U:=lt_or_ge k 2
            .exact AQJ _E 5 U s T q m
            .obtain o|o:=lt_or_ge w 0
             .obtain xc|xc:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 2
              .exact AQJ _E 6 F U o xc Q N C.2 B.2 H A E.1
              .obtain xd|xd:=lt_or_ge ((r-e)/2) 17
               .exact AQJ _E 7 xc xd C.1 B.1 q A G E.2
               .obtain xe|xe:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 3
                .exact AQJ _E 8 F U o xd xe N C.2 B.2 H A E.1
                .obtain xf|xf:=lt_or_ge ((r-e)/2) 25
                 .exact AQJ _E 9 xe xf C.1 B.1 q A G E.2
                 .obtain xg|xg:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 4
                  .exact AQJ _E 10 F U o xf xg N C.2 B.2 H A E.1
                  .obtain xh|xh:=lt_or_ge ((r-e)/2) 33
                   .exact AQJ _E 11 xg xh C.1 B.1 q A G E.2
                   .obtain xi|xi:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 5
                    .exact AQJ _E 12 F U o xh xi N C.2 B.2 H A E.1
                    .obtain xj|xj:=lt_or_ge ((r-e)/2) 41
                     .exact AQJ _E 13 xi xj C.1 B.1 q A G E.2
                     .obtain xk|xk:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 6
                      .exact AQJ _E 14 F U o xj xk N C.2 B.2 H A E.1
                      .obtain xl|xl:=lt_or_ge ((r-e)/2) 49
                       .exact AQJ _E 15 xk xl C.1 B.1 q A G E.2
                       .obtain xm|xm:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 7
                        .exact AQJ _E 16 F U o xl xm N C.2 B.2 H A E.1
                        .obtain xn|xn:=lt_or_ge ((r-e)/2) 57
                         .exact AQJ _E 17 xm xn C.1 B.1 q A G E.2
                         .obtain xo|xo:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 8
                          .exact AQJ _E 18 F U o xn xo N C.2 B.2 H A E.1
                          .obtain xp|xp:=lt_or_ge ((r-e)/2) 65
                           .exact AQJ _E 19 xo xp C.1 B.1 q A G E.2
                           .obtain xq|xq:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 9
                            .exact AQJ _E 20 F U o xp xq N C.2 B.2 H A E.1
                            .obtain xr|xr:=lt_or_ge ((r-e)/2) 73
                             .exact AQJ _E 21 xq xr C.1 B.1 q A G E.2
                             .obtain xs|xs:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 10
                              .exact AQJ _E 22 F U o xr xs N C.2 B.2 H A E.1
                              .obtain xt|xt:=lt_or_ge ((r-e)/2) 81
                               .exact AQJ _E 23 xs xt C.1 B.1 q A G E.2
                               .obtain xu|xu:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 11
                                .exact AQJ _E 24 F U o xt xu N C.2 B.2 H A E.1
                                .obtain xv|xv:=lt_or_ge ((r-e)/2) 89
                                 .exact AQJ _E 25 xu xv C.1 B.1 q A G E.2
                                 .obtain xw|xw:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 12
                                  .exact AQJ _E 26 F U o xv xw N C.2 B.2 H A E.1
                                  .obtain xx|xx:=lt_or_ge ((r-e)/2) 97
                                   .exact AQJ _E 27 xw xx C.1 B.1 q A G E.2
                                   .obtain xy|xy:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 13
                                    .exact AQJ _E 28 F U o xx xy N C.2 B.2 H A E.1
                                    .obtain xz|xz:=lt_or_ge ((r-e)/2) 105
                                     .exact AQJ _E 29 xy xz C.1 B.1 q A G E.2
                                     .obtain xA|xA:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 14
                                      .exact AQJ _E 30 F U o xz xA N C.2 B.2 H A E.1
                                      .obtain xB|xB:=lt_or_ge ((r-e)/2) 113
                                       .exact AQJ _E 31 xA xB C.1 B.1 q A G E.2
                                       .obtain xC|xC:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 15
                                        .exact APV _E 0 F U o xB xC N C.2 B.2 H A E.1
                                        .obtain xD|xD:=lt_or_ge ((r-e)/2) 121
                                         .exact APV _E 1 xC xD C.1 B.1 q A G E.2
                                         .obtain xE|xE:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 16
                                          .exact APV _E 2 F U o xD xE N C.2 B.2 H A E.1
                                          .obtain xF|xF:=lt_or_ge ((r-e)/2) 129
                                           .exact APV _E 3 xE xF C.1 B.1 q A G E.2
                                           .obtain xG|xG:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 17
                                            .exact APV _E 4 F U o xF xG N C.2 B.2 H A E.1
                                            .obtain xH|xH:=lt_or_ge ((r-e)/2) 137
                                             .exact APV _E 5 xG xH C.1 B.1 q A G E.2
                                             .obtain xI|xI:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 18
                                              .exact APV _E 6 F U o xH xI N C.2 B.2 H A E.1
                                              .obtain xJ|xJ:=lt_or_ge ((r-e)/2) 145
                                               .exact APV _E 7 xI xJ C.1 B.1 q A G E.2
                                               .obtain xK|xK:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 19
                                                .exact APV _E 8 F U o xJ xK N C.2 B.2 H A E.1
                                                .obtain xL|xL:=lt_or_ge ((r-e)/2) 153
                                                 .exact APV _E 9 xK xL C.1 B.1 q A G E.2
                                                 .obtain xM|xM:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 20
                                                  .exact APV _E 10 F U o xL xM N C.2 B.2 H A E.1
                                                  .obtain xN|xN:=lt_or_ge ((r-e)/2) 161
                                                   .exact APV _E 11 xM xN C.1 B.1 q A G E.2
                                                   .obtain xO|xO:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 21
                                                    .exact APV _E 12 F U o xN xO N C.2 B.2 H A E.1
                                                    .obtain xP|xP:=lt_or_ge ((r-e)/2) 169
                                                     .exact APV _E 13 xO xP C.1 B.1 q A G E.2
                                                     .obtain xQ|xQ:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 22
                                                      .exact APV _E 14 F U o xP xQ N C.2 B.2 H A E.1
                                                      .obtain xR|xR:=lt_or_ge ((r-e)/2) 177
                                                       .exact APV _E 15 xQ xR C.1 B.1 q A G E.2
                                                       .obtain xS|xS:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 23
                                                        .exact APV _E 16 F U o xR xS N C.2 B.2 H A E.1
                                                        .obtain xT|xT:=lt_or_ge ((r-e)/2) 185
                                                         .exact APV _E 17 xS xT C.1 B.1 q A G E.2
                                                         .obtain xU|xU:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 24
                                                          .exact APV _E 18 F U o xT xU N C.2 B.2 H A E.1
                                                          .obtain xV|xV:=lt_or_ge ((r-e)/2) 193
                                                           .exact APV _E 19 xU xV C.1 B.1 q A G E.2
                                                           .obtain xX|xX:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 25
                                                            .exact APV _E 20 F U o xV xX N C.2 B.2 H A E.1
                                                            .obtain ya|ya:=lt_or_ge ((r-e)/2) 201
                                                             .exact APV _E 21 xX ya C.1 B.1 q A G E.2
                                                             .obtain yb|yb:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 26
                                                              .exact APV _E 22 F U o ya yb N C.2 B.2 H A E.1
                                                              .exact APV _E 23 F U yb N B.1 H q A G E.2
             .exact APV _E 24 F U o Q C.2 B.1 H A G m
       .exact APV _E 25 F s V M B.1 H K O.2 A G
      .exact APV _E 26 F N V M B.1 H O.1 O.2 A G
      .exact APV _E 27 F N M.2 B.1 H O.1 O.2 A G
 have gp:0<g:=by omega
 specialize K2 gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,X4,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .have O:0<=i:=ii
  have B:i+v<=1:=iv
  have C:e<=1:=eu
  have M:0<=k+i:=LR ki
  have E:4*v-3*i<=2*k-w:=K7 so bn
  have F:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have G:16<=((2:ℤ)^l):=lh
  have H:8*((2:ℤ)^l)<=g:=K2
  have K:v<=e:=LI ii iv vn en ve
  have N:g<=r:=gr
  have A:2*g<=w+r \/2*g-i<=r:=X4
  by_contra! hn
  have L:1+(2501)*k+(2505)*r+(-4999)*e+(-441)*w+(-2499)*g+(2943)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)<=0:=OC hn
  obtain A|A:=A
  .exact APV _E 28 L F G H B K N A C E
  .exact APV _E 29 L F G H B K A C M E
 .have T:0<=i:=ii
  have c:0<=v:=vn
  have U:i+v<=1:=iv
  have B:e<=1:=eu
  have f:0<=r:=rn
  have H:4*v-3*i<=2*k-w:=K7 so bn
  have K:16<=((2:ℤ)^l):=lh
  have L:r-e<=2*((r-e)/2)/\ 2*((r-e)/2)<=r-e:=L9 er
  have M:8*((2:ℤ)^l)<=g:=K2
  have m:v<=e:=LI ii iv vn en ve
  have A:k<=r-w/\ r-w<=k:=Kj kn
  have V:g-((2:ℤ)^l*D)<=r+i:=lg
  have P:v<=0 \/2<=r:=N0 ii iv vn vr
  have E:g-((2:ℤ)^l*D)<=16*((g-(2:ℤ)^l*D)/16)/\ 16*((g-(2:ℤ)^l*D)/16)<=g-((2:ℤ)^l*D):=OI ds gd ii iv vn eu en
  by_contra! hn
  have N:1+(2501)*k+(2505)*r+(-4999)*e+(-441)*w+(-2499)*g+(2943)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)<=0:=OC hn
  obtain S|S:=lt_or_ge ((r-e)/2) 0
  .exact VU _E 0 S L.1 B f
  .obtain O|O:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 1
   .obtain P|P:=P
    .obtain F|F:=lt_or_ge e 1
     .exact APV _E 30 N O F K M A.2 V P E.1 f H
     .obtain G|G:=lt_or_ge k 0
      .exact _c1 _E 4 S F G c L.2 U A.2 H
      .obtain C|C:=lt_or_ge i 1
       .obtain Q|Q:=lt_or_ge k 1
        .exact _c1 _E 5 S F C Q c L.2 A.2 H
        .exact APV _E 31 N S O Q T K L.2 M A.1 P E.1 B
       .exact AQ6 _E 0 N S O G C K L.2 M A.1 P E.1 B
    .obtain F|F:=lt_or_ge i 1
     .obtain G|G:=lt_or_ge v 1
      .exact AQ6 _E 1 N O G T K M A.2 P E.1 B H
      .obtain C|C:=lt_or_ge ((r-e)/2) 1
       .exact _c1 _E 10 C L.1 P B
       .obtain Q|Q:=lt_or_ge k 3
        .exact _c4 _E 19 F G C Q L.2 m A.2 H
        .exact AQ6 _E 2 N O C Q T K L.2 M m A.1 E.1 B
     .exact AQ6 _E 3 N O F K M U A.2 P E.1 B H
   .obtain W|W:=lt_or_ge i 1
    .obtain F|F:=lt_or_ge v 1
     .exact AQ6 _E 4 N O W F K M A.2 V E.2 B H
     .obtain G|G:=lt_or_ge ((r-e)/2) 8
      .exact AQ6 _E 5 O W G L.1 V E.2 B
      .obtain C|C:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 2
       .exact AQ6 _E 6 N G C T K L.2 M U A.2 E.1 B H
       .exact AQ6 _E 7 N C T K M U A.2 V E.2 B H
    .exact AQ6 _E 8 N O W K M U A.2 V E.2 B H
 .have DQk:0<=(2:ℤ)^l*D \/k-r+w<=1*(2:ℤ)^l \/3*(2:ℤ)^l<=k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    .exact Or.inl ok
    obtain ⟨p,hp'⟩:=AE6 ngt
    rcases lt_or_ge p 1 with pp|pp
    .right;left;have mul:=mul_le_mul_of_nonneg_left (show p<=0 by omega) hp.le
     linarith only[hp',mul]
    .right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have Hg7:0<=(2:ℤ)^l*D \/k-r+w<=3*(2:ℤ)^l \/5*(2:ℤ)^l<=k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    .exact Or.inl ok
    obtain ⟨p,hp'⟩:=AE6 ngt
    rcases lt_or_ge p 2 with pp|pp
    .right;left;have mul:=mul_le_mul_of_nonneg_left (show p<=1 by omega) hp.le
     linarith only[hp',mul]
    .right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have FLi:0<=(2:ℤ)^l*D \/k-r+w<=5*(2:ℤ)^l \/7*(2:ℤ)^l<=k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    .exact Or.inl ok
    obtain ⟨p,hp'⟩:=AE6 ngt
    rcases lt_or_ge p 3 with pp|pp
    .right;left;have mul:=mul_le_mul_of_nonneg_left (show p<=2 by omega) hp.le
     linarith only[hp',mul]
    .right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have Hg8:0<=(2:ℤ)^l*D \/k-r+w<=7*(2:ℤ)^l \/9*(2:ℤ)^l<=k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    .exact Or.inl ok
    obtain ⟨p,hp'⟩:=AE6 ngt
    rcases lt_or_ge p 4 with pp|pp
    .right;left;have mul:=mul_le_mul_of_nonneg_left (show p<=3 by omega) hp.le
     linarith only[hp',mul]
    .right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have FIH:0<=(2:ℤ)^l*D \/k-r+w<=9*(2:ℤ)^l \/11*(2:ℤ)^l<=k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    .exact Or.inl ok
    obtain ⟨p,hp'⟩:=AE6 ngt
    rcases lt_or_ge p 5 with pp|pp
    .right;left;have mul:=mul_le_mul_of_nonneg_left (show p<=4 by omega) hp.le
     linarith only[hp',mul]
    .right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have Haz:0<=(2:ℤ)^l*D \/k-r+w<=11*(2:ℤ)^l \/13*(2:ℤ)^l<=k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    .exact Or.inl ok
    obtain ⟨p,hp'⟩:=AE6 ngt
    rcases lt_or_ge p 6 with pp|pp
    .right;left;have mul:=mul_le_mul_of_nonneg_left (show p<=5 by omega) hp.le
     linarith only[hp',mul]
    .right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have Ha0:0<=(2:ℤ)^l*D \/k-r+w<=13*(2:ℤ)^l \/15*(2:ℤ)^l<=k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    .exact Or.inl ok
    obtain ⟨p,hp'⟩:=AE6 ngt
    rcases lt_or_ge p 7 with pp|pp
    .right;left;have mul:=mul_le_mul_of_nonneg_left (show p<=6 by omega) hp.le
     linarith only[hp',mul]
    .right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have Ha1:0<=(2:ℤ)^l*D \/k-r+w<=15*(2:ℤ)^l \/17*(2:ℤ)^l<=k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    .exact Or.inl ok
    obtain ⟨p,hp'⟩:=AE6 ngt
    rcases lt_or_ge p 8 with pp|pp
    .right;left;have mul:=mul_le_mul_of_nonneg_left (show p<=7 by omega) hp.le
     linarith only[hp',mul]
    .right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have Etp:g<=8*(2:ℤ)^l \/16*(2:ℤ)^l<=g:=by
    rcases le_or_gt g (8*(2:ℤ)^l) with e0|e0
    .exact Or.inl e0
    right
    have v75:=Int.le_of_dvd (sub_pos.mpr e0) (dvd_sub gg dvd_rfl)
    omega
  have C:0<=i:=ii
  have N:i+v<=1:=iv
  have E:e<=1:=eu
  have O:4*v-3*i<=2*k-w:=K7 so bn
  have P:0<=a:=an
  have K:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have F:16<=((2:ℤ)^l):=lh
  have Q:8*((2:ℤ)^l)<=g:=K2
  have L:w<=2*g+a-r/\ 2*g+a-r<=w:=Kj wm
  have M:w<=2*r+i-4*v:=wv
  have S:5*w<=4*g+4*r-2*e+5*i+2:=wp
  have G:v<=0 \/a<=1/\ 1<=a:=N1 ii iv vn va
  have A:0<=((2:ℤ)^l*D) \/k-r+w<=9*((2:ℤ)^l) \/11*((2:ℤ)^l)<=k-r+w:=OH FIH ii iv vn eu en
  have B:g<=8*((2:ℤ)^l) \/16*((2:ℤ)^l)<=g:=OH Etp ii iv vn eu en
  by_contra! hn
  have H:1+(2501)*k+(2505)*r+(-4999)*e+(-441)*w+(-2499)*g+(2943)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)<=0:=OC hn
  obtain A|A|A:=A
  .exact AQ6 _E 9 H C P F Q N L.2 M A E O
  .exact AQ6 _E 10 H C P K F Q N L.2 A E O
  .obtain B|B:=B
   .obtain G|G:=G
    .exact AQ6 _E 11 H C K F M S G A B E
    .exact AQ6 _E 12 H C K F L.1 M S G.1 A B E
   .exact AQ6 _E 13 H C P K F N L.2 M B E O
def HWd:ueU:=⟨2501,2505,-4999,-441,-2500,6551,-9999,2500,0⟩
theorem Ok3 {j l:ℕ} (lj:l+3<=j) (hl:4<=l):HWd.Afq 0 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node WW O7 pos floor
 let _E:List Int:=[r,w,e,k,i,v,g,2 ^ l*D,2 ^ l,(r -e)/2,0,(g -(2 ^ l*D))/16,a,0,0,0,0,0,0,0,0,0,0,0,0,0,(r -(2 ^ l) -e)/2]
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=Lw ft lj
 have pd:16∣(2:ℤ)^l:=show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)
 have MN:2∣(2:ℤ)^l:=dvd_trans (by decide:(2:ℤ)∣16) pd
 have gd:128∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have K2:0<g ->8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have YU (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(16:ℤ)<=2^l:=show (2:ℤ)^4<=2^l from pow_le_pow_right₀ (by decide) hl
 have AE6 (hn:(2:ℤ)^l*D<0):=(ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [ueU.value,HWd,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .have nd:=node g0
  have sh:=WW g0
  try simp only [g0,lt_self_iff_false,if_false]
  have K:0<=i:=ii
  have y:0<=v:=vn
  have P:i+v<=1:=iv
  have L:e<=1:=eu
  have x:0<=r:=rn
  have xa:0<=k+i:=LR ki
  have T:4*v-3*i<=2*k-w:=K7 so bn
  have xX:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have N:16<=((2:ℤ)^l):=lh
  have B:r-e<=2*((r-e)/2)/\ 2*((r-e)/2)<=r-e:=L9 er
  have H:k-r+w<= -((2:ℤ)^l) \/((2:ℤ)^l)<=k-r+w \/k-r+w<=0/\ 0<=k-r+w:=Mc stp
  have c:0<=((2:ℤ)^l*D) \/k-r+w<= -3*((2:ℤ)^l) \/3*((2:ℤ)^l)<=k-r+w \/k-r+w<=((2:ℤ)^l)/\ ((2:ℤ)^l)<=k-r+w \/k-r+w<= -((2:ℤ)^l)/\ -((2:ℤ)^l)<=k-r+w:=N7 YU
  have E:g<=0/\ 0<=g:=Kj g0
  have s:w<=r+i:=wi
  have M:0<=w \/ -w<=k:=MZ zero
  have V:v<=0 \/2<=r/\ w<=0:=Mo ii iv vn z3
  have U:v<=0 \/0<=w \/1-w<=k:=Mx ii iv vn z3
  have A:i+v<=0 \/e<=0:=Mp ii iv vn en eu nd
  have q:r<=0 \/2<=r \/w<=0 \/2<=w \/k<=1:=N2 sh
  have F:r-k-w<=((2:ℤ)^l*D) \/k-r+w<=((2:ℤ)^l*D):=Md zl
  have G:g-((2:ℤ)^l*D)<=16*((g-(2:ℤ)^l*D)/16)/\ 16*((g-(2:ℤ)^l*D)/16)<=g-((2:ℤ)^l*D):=OI ds gd ii iv vn eu en
  have xW:r-((2:ℤ)^l)-e<=2*((r-(2:ℤ)^l-e)/2)/\ 2*((r-(2:ℤ)^l-e)/2)<=r-((2:ℤ)^l)-e:=OI er MN ii iv vn eu en
  by_contra! hn
  have C:1+(2501)*k+(2505)*r+(-4999)*e+(-441)*w+(-2500)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)<=0:=OD hn g0
  obtain M|M:=M
  .obtain F|F:=F
   .obtain A|A:=A
    .obtain o|o:=lt_or_ge ((r-e)/2) 0
     .exact VU _E 0 o B.1 L x
     .obtain H|H|H:=H
      .exact AQ6 _E 14 C N H E.1 M A F L xa T
      .obtain q|q|q|q|q:=q
       .exact AQ6 _E 15 C o K N B.2 H E.1 s A q F
       .obtain O|O:=lt_or_ge ((r-e)/2) 1
        .exact _c1 _E 10 O B.1 q L
        .exact AQ6 _E 16 C O K N B.2 H E.1 s A F L
       .exact AQ6 _E 17 C o K N B.2 H E.1 s A q F
       .obtain O|O:=lt_or_ge ((r-e)/2) 1
        .exact _c2 _E 31 O y B.1 s A q L
        .exact AQ6 _E 16 C O K N B.2 H E.1 s A F L
       .exact _c7 _E 19 y N H s A q
      .obtain f|f:=lt_or_ge e 1
       .exact AQ6 _E 18 C f H.1 E.1 M A F x T
       .obtain O|O:=lt_or_ge k 1
        .exact _c2 _E 17 o f O y B.2 H.2 A T
        .exact AQ6 _E 19 C o O K B.2 H.1 E.1 A F L
    .obtain H|H|H:=H
     .exact AQ6 _E 20 C N H E.1 P M A F xa T
     .obtain V|V:=V
      .exact AQ6 _E 21 C K N H E.1 s V A F x
      .exact AQ6 _E 22 C K N H E.1 P V.1 V.2 A F
     .obtain V|V:=V
      .exact AQ6 _E 23 C H.1 E.1 M V A F x T
      .exact AQ6 _E 24 C H.1 E.1 P M V.1 A F T
   .obtain A|A:=A
    .obtain o|o:=lt_or_ge ((r-e)/2) 0
     .exact VU _E 0 o B.1 L x
     .obtain H|H|H:=H
      .obtain f|f:=lt_or_ge ((r-e)/2) 8
       .exact _c7 _E 27 f y N B.1 H M A L xa
       .obtain O|O:=lt_or_ge e 1
        .exact AQ6 _E 25 C f O B.2 E.1 M A F xa T
        .obtain c|c|c|c|c:=c
         .exact AQ6 _E 26 C f N B.2 H c E.1 M A L T
         .exact AQ6 _E 27 C xX N c E.1 M A L xa T
         .exact _c7 _E 31 N H c
         .exact _c8 _E 0 N H c.2
         .obtain Q|Q:=lt_or_ge k 1
          .obtain W|W:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 1
           .exact AQ6 _E 28 C f Q W B.2 M A G.1 L T
           .obtain S|S:=lt_or_ge ((r-(2:ℤ)^l-e)/2) 0
            .exact _c8 _E 2 S y H M A xW.1 L xa
            .exact _c8 _E 3 S O Q y c.2 A xW.2 T
          .exact AQ6 _E 29 C f Q K B.2 E.1 M A F L
      .exact AQ6 _E 30 C K N H E.1 s A F L x
      .obtain f|f:=lt_or_ge e 1
       .exact AQ6 _E 31 C f H.2 E.1 M A F x T
       .obtain O|O:=lt_or_ge k 1
        .exact _c2 _E 17 o f O y B.2 H.2 A T
        .exact AWa _E 0 C o O K B.2 E.1 M A F L
    .obtain H|H|H:=H
     .obtain xY|xY:=lt_or_ge i 1
      .exact AWa _E 1 C xY N H E.1 M A F xa T
      .exact AWa _E 2 C xY N H E.1 P M A F xa
     .exact AWa _E 3 C K N H E.1 P s M A F
     .obtain V|V:=V
      .exact AWa _E 4 C H.2 E.1 M V A F x T
      .exact AWa _E 5 C H.2 E.1 P M V.1 A F T
  .obtain F|F:=F
   .obtain A|A:=A
    .obtain o|o:=lt_or_ge ((r-e)/2) 0
     .exact VU _E 0 o B.1 L x
     .obtain H|H|H:=H
      .exact AWa _E 6 C K N H E.1 M A F L T
      .obtain q|q|q|q|q:=q
       .exact AQ6 _E 15 C o K N B.2 H E.1 s A q F
       .obtain O|O:=lt_or_ge ((r-e)/2) 1
        .exact _c1 _E 10 O B.1 q L
        .exact AQ6 _E 16 C O K N B.2 H E.1 s A F L
       .exact AQ6 _E 17 C o K N B.2 H E.1 s A q F
       .obtain O|O:=lt_or_ge ((r-e)/2) 1
        .exact _c2 _E 31 O y B.1 s A q L
        .exact AQ6 _E 16 C O K N B.2 H E.1 s A F L
       .exact _c7 _E 19 y N H s A q
      .obtain f|f:=lt_or_ge e 1
       .exact AWa _E 7 C f K H.1 E.1 A F x T
       .obtain O|O:=lt_or_ge k 1
        .exact _c2 _E 17 o f O y B.2 H.2 A T
        .exact AQ6 _E 19 C o O K B.2 H.1 E.1 A F L
    .obtain H|H|H:=H
     .exact AWa _E 8 C K N H E.1 P M A F T
     .obtain V|V:=V
      .exact AQ6 _E 21 C K N H E.1 s V A F x
      .exact AQ6 _E 22 C K N H E.1 P V.1 V.2 A F
     .obtain V|V:=V
      .exact AWa _E 9 C K H.1 E.1 V A F x T
      .exact AWa _E 10 C K H.2 E.1 P V.1 V.2 A F
   .obtain A|A:=A
    .obtain o|o:=lt_or_ge ((r-e)/2) 0
     .exact VU _E 0 o B.1 L x
     .obtain H|H|H:=H
      .obtain f|f:=lt_or_ge e 1
       .exact AWa _E 11 C f K N H E.1 M A F T
       .obtain O|O:=lt_or_ge ((r-e)/2) 8
        .exact AOc _E 4 O N B.1 H M L
        .obtain c|c|c|c|c:=c
         .exact AWa _E 12 C O K B.2 c E.1 M A L T
         .exact AWa _E 13 C K xX N c E.1 M A L T
         .exact _c7 _E 31 N H c
         .exact _c8 _E 0 N H c.2
         .obtain Q|Q:=lt_or_ge k 1
          .obtain W|W:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 1
           .exact AWa _E 14 C O Q W B.2 M A G.1 L T
           .obtain S|S:=lt_or_ge ((r-(2:ℤ)^l-e)/2) 0
            .exact AOc _E 8 S H M xW.1 L
            .exact _c8 _E 3 S f Q y c.2 A xW.2 T
          .obtain W|W:=lt_or_ge w 0
           .obtain S|S:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 2
            .exact AWa _E 15 C S O Q W K B.2 A G.1 L
            .obtain m|m:=lt_or_ge ((r-e)/2) 16
             .exact AOc _E 10 S m B.1 E.1 M F G.2 L
             .obtain xb|xb:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 3
              .exact AWa _E 16 C m xb Q W K B.2 A G.1 L
              .obtain xc|xc:=lt_or_ge ((r-e)/2) 24
               .exact AOc _E 12 xb xc B.1 E.1 M F G.2 L
               .obtain xd|xd:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 4
                .exact AWa _E 17 C xc xd Q W K B.2 A G.1 L
                .obtain xe|xe:=lt_or_ge ((r-e)/2) 32
                 .exact AOc _E 14 xd xe B.1 E.1 M F G.2 L
                 .obtain xf|xf:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 5
                  .exact AWa _E 18 C xe xf Q W K B.2 A G.1 L
                  .obtain xg|xg:=lt_or_ge ((r-e)/2) 40
                   .exact AOc _E 16 xf xg B.1 E.1 M F G.2 L
                   .obtain xh|xh:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 6
                    .exact AWa _E 19 C xg xh Q W K B.2 A G.1 L
                    .obtain xi|xi:=lt_or_ge ((r-e)/2) 48
                     .exact AOc _E 18 xh xi B.1 E.1 M F G.2 L
                     .obtain xj|xj:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 7
                      .exact AWa _E 20 C xi xj Q W K B.2 A G.1 L
                      .obtain xk|xk:=lt_or_ge ((r-e)/2) 56
                       .exact AOc _E 20 xj xk B.1 E.1 M F G.2 L
                       .obtain xl|xl:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 8
                        .exact AWa _E 21 C xk xl Q W K B.2 A G.1 L
                        .obtain xm|xm:=lt_or_ge ((r-e)/2) 64
                         .exact AOc _E 22 xl xm B.1 E.1 M F G.2 L
                         .obtain xn|xn:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 9
                          .exact AWa _E 22 C xm xn Q W K B.2 A G.1 L
                          .obtain xo|xo:=lt_or_ge ((r-e)/2) 72
                           .exact AOc _E 24 xn xo B.1 E.1 M F G.2 L
                           .obtain xp|xp:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 10
                            .exact AWa _E 23 C xo xp Q W K B.2 A G.1 L
                            .obtain xq|xq:=lt_or_ge ((r-e)/2) 80
                             .exact AOc _E 26 xp xq B.1 E.1 M F G.2 L
                             .obtain xr|xr:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 11
                              .exact AWa _E 24 C xq xr Q W K B.2 A G.1 L
                              .obtain xs|xs:=lt_or_ge ((r-e)/2) 88
                               .exact AOc _E 28 xr xs B.1 E.1 M F G.2 L
                               .obtain xt|xt:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 12
                                .exact AWa _E 25 C xs xt Q W K B.2 A G.1 L
                                .obtain xu|xu:=lt_or_ge ((r-e)/2) 96
                                 .exact AOc _E 30 xt xu B.1 E.1 M F G.2 L
                                 .obtain xv|xv:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 13
                                  .exact AWa _E 26 C xu xv Q W K B.2 A G.1 L
                                  .obtain xw|xw:=lt_or_ge ((r-e)/2) 104
                                   .exact ASA _E 0 xv xw B.1 E.1 M F G.2 L
                                   .obtain xx|xx:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 14
                                    .exact AWa _E 27 C xw xx Q W K B.2 A G.1 L
                                    .obtain xy|xy:=lt_or_ge ((r-e)/2) 112
                                     .exact ASA _E 2 xx xy B.1 E.1 M F G.2 L
                                     .obtain xz|xz:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 15
                                      .exact AWa _E 28 C xy xz Q W K B.2 A G.1 L
                                      .obtain xA|xA:=lt_or_ge ((r-e)/2) 120
                                       .exact ASA _E 4 xz xA B.1 E.1 M F G.2 L
                                       .obtain xB|xB:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 16
                                        .exact AWa _E 29 C xA xB Q W K B.2 A G.1 L
                                        .obtain xC|xC:=lt_or_ge ((r-e)/2) 128
                                         .exact ASA _E 6 xB xC B.1 E.1 M F G.2 L
                                         .obtain xD|xD:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 17
                                          .exact AWa _E 30 C xC xD Q W K B.2 A G.1 L
                                          .obtain xE|xE:=lt_or_ge ((r-e)/2) 136
                                           .exact ASA _E 8 xD xE B.1 E.1 M F G.2 L
                                           .obtain xF|xF:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 18
                                            .exact AWa _E 31 C xE xF Q W K B.2 A G.1 L
                                            .obtain xG|xG:=lt_or_ge ((r-e)/2) 144
                                             .exact ASA _E 10 xF xG B.1 E.1 M F G.2 L
                                             .obtain xH|xH:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 19
                                              .exact Aer _E 0 C xG xH Q W K B.2 A G.1 L
                                              .obtain xI|xI:=lt_or_ge ((r-e)/2) 152
                                               .exact ASA _E 12 xH xI B.1 E.1 M F G.2 L
                                               .obtain xJ|xJ:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 20
                                                .exact Aer _E 1 C xI xJ Q W K B.2 A G.1 L
                                                .obtain xK|xK:=lt_or_ge ((r-e)/2) 160
                                                 .exact ASA _E 14 xJ xK B.1 E.1 M F G.2 L
                                                 .obtain xL|xL:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 21
                                                  .exact Aer _E 2 C xK xL Q W K B.2 A G.1 L
                                                  .obtain xM|xM:=lt_or_ge ((r-e)/2) 168
                                                   .exact ASA _E 16 xL xM B.1 E.1 M F G.2 L
                                                   .obtain xN|xN:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 22
                                                    .exact Aer _E 3 C xM xN Q W K B.2 A G.1 L
                                                    .obtain xO|xO:=lt_or_ge ((r-e)/2) 176
                                                     .exact ASA _E 18 xN xO B.1 E.1 M F G.2 L
                                                     .obtain xP|xP:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 23
                                                      .exact Aer _E 4 C xO xP Q W K B.2 A G.1 L
                                                      .obtain xQ|xQ:=lt_or_ge ((r-e)/2) 184
                                                       .exact ASA _E 20 xP xQ B.1 E.1 M F G.2 L
                                                       .obtain xR|xR:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 24
                                                        .exact Aer _E 5 C xQ xR Q W K B.2 A G.1 L
                                                        .obtain xS|xS:=lt_or_ge ((r-e)/2) 192
                                                         .exact ASA _E 22 xR xS B.1 E.1 M F G.2 L
                                                         .obtain xT|xT:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 25
                                                          .exact Aer _E 6 C xS xT Q W K B.2 A G.1 L
                                                          .obtain xU|xU:=lt_or_ge ((r-e)/2) 200
                                                           .exact ASA _E 24 xT xU B.1 E.1 M F G.2 L
                                                           .obtain xV|xV:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 26
                                                            .exact Aer _E 7 C xU xV Q W K B.2 A G.1 L
                                                            .exact Aer _E 8 C xV Q K E.1 M A F G.2 L
           .exact Aer _E 9 C O Q W K B.2 E.1 A F L
      .exact AQ6 _E 30 C K N H E.1 s A F L x
      .obtain f|f:=lt_or_ge e 1
       .exact Aer _E 10 C f K E.1 M A F x T
       .obtain O|O:=lt_or_ge k 1
        .exact _c2 _E 17 o f O y B.2 H.2 A T
        .exact Aer _E 11 C o O K B.2 H.2 E.1 A F L
    .obtain V|V:=V
     .exact Aer _E 12 C K E.1 M V A F x T
     .obtain H|H|H:=H
      .obtain f|f:=lt_or_ge i 1
       .obtain U|U|U:=U
        .exact Aer _E 13 C K N H E.1 M U A F T
        .exact Aer _E 14 C f N H E.1 M U A F T
        .obtain xZ|xZ:=lt_or_ge v 1
         .exact Aer _E 15 C xZ K N H E.1 V.2 U A F
         .obtain Q|Q:=lt_or_ge ((r-e)/2) 9
          .exact AQJ _E 2 Q N B.1 H U A
          .obtain c|c|c|c|c:=c
           .exact Aer _E 16 C Q K B.2 c E.1 P U A T
           .exact Aer _E 17 C K xX N c E.1 P U A T
           .exact _c7 _E 31 N H c
           .exact _c8 _E 0 N H c.2
           .obtain S|S:=lt_or_ge k 2
            .exact AQJ _E 5 S f xZ U T
            .obtain m|m:=lt_or_ge w 0
             .obtain xb|xb:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 2
              .exact Aer _E 18 C S m xb Q K B.2 P A G.1
              .obtain xc|xc:=lt_or_ge ((r-e)/2) 17
               .exact AQJ _E 7 xb xc B.1 E.1 U A F G.2
               .obtain xd|xd:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 3
                .exact Aer _E 19 C S m xc xd K B.2 P A G.1
                .obtain xe|xe:=lt_or_ge ((r-e)/2) 25
                 .exact AQJ _E 9 xd xe B.1 E.1 U A F G.2
                 .obtain xf|xf:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 4
                  .exact Aer _E 20 C S m xe xf K B.2 P A G.1
                  .obtain xg|xg:=lt_or_ge ((r-e)/2) 33
                   .exact AQJ _E 11 xf xg B.1 E.1 U A F G.2
                   .obtain xh|xh:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 5
                    .exact Aer _E 21 C S m xg xh K B.2 P A G.1
                    .obtain xi|xi:=lt_or_ge ((r-e)/2) 41
                     .exact AQJ _E 13 xh xi B.1 E.1 U A F G.2
                     .obtain xj|xj:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 6
                      .exact Aer _E 22 C S m xi xj K B.2 P A G.1
                      .obtain xk|xk:=lt_or_ge ((r-e)/2) 49
                       .exact AQJ _E 15 xj xk B.1 E.1 U A F G.2
                       .obtain xl|xl:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 7
                        .exact Aer _E 23 C S m xk xl K B.2 P A G.1
                        .obtain xm|xm:=lt_or_ge ((r-e)/2) 57
                         .exact AQJ _E 17 xl xm B.1 E.1 U A F G.2
                         .obtain xn|xn:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 8
                          .exact Aer _E 24 C S m xm xn K B.2 P A G.1
                          .obtain xo|xo:=lt_or_ge ((r-e)/2) 65
                           .exact AQJ _E 19 xn xo B.1 E.1 U A F G.2
                           .obtain xp|xp:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 9
                            .exact Aer _E 25 C S m xo xp K B.2 P A G.1
                            .obtain xq|xq:=lt_or_ge ((r-e)/2) 73
                             .exact AQJ _E 21 xp xq B.1 E.1 U A F G.2
                             .obtain xr|xr:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 10
                              .exact Aer _E 26 C S m xq xr K B.2 P A G.1
                              .obtain xs|xs:=lt_or_ge ((r-e)/2) 81
                               .exact AQJ _E 23 xr xs B.1 E.1 U A F G.2
                               .obtain xt|xt:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 11
                                .exact Aer _E 27 C S m xs xt K B.2 P A G.1
                                .obtain xu|xu:=lt_or_ge ((r-e)/2) 89
                                 .exact AQJ _E 25 xt xu B.1 E.1 U A F G.2
                                 .obtain xv|xv:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 12
                                  .exact Aer _E 28 C S m xu xv K B.2 P A G.1
                                  .obtain xw|xw:=lt_or_ge ((r-e)/2) 97
                                   .exact AQJ _E 27 xv xw B.1 E.1 U A F G.2
                                   .obtain xx|xx:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 13
                                    .exact Aer _E 29 C S m xw xx K B.2 P A G.1
                                    .obtain xy|xy:=lt_or_ge ((r-e)/2) 105
                                     .exact AQJ _E 29 xx xy B.1 E.1 U A F G.2
                                     .obtain xz|xz:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 14
                                      .exact Aer _E 30 C S m xy xz K B.2 P A G.1
                                      .obtain xA|xA:=lt_or_ge ((r-e)/2) 113
                                       .exact AQJ _E 31 xz xA B.1 E.1 U A F G.2
                                       .obtain xB|xB:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 15
                                        .exact Aer _E 31 C S m xA xB K B.2 P A G.1
                                        .obtain xC|xC:=lt_or_ge ((r-e)/2) 121
                                         .exact APV _E 1 xB xC B.1 E.1 U A F G.2
                                         .obtain xD|xD:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 16
                                          .exact AZY _E 0 C S m xC xD K B.2 P A G.1
                                          .obtain xE|xE:=lt_or_ge ((r-e)/2) 129
                                           .exact APV _E 3 xD xE B.1 E.1 U A F G.2
                                           .obtain xF|xF:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 17
                                            .exact AZY _E 1 C S m xE xF K B.2 P A G.1
                                            .obtain xG|xG:=lt_or_ge ((r-e)/2) 137
                                             .exact APV _E 5 xF xG B.1 E.1 U A F G.2
                                             .obtain xH|xH:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 18
                                              .exact AZY _E 2 C S m xG xH K B.2 P A G.1
                                              .obtain xI|xI:=lt_or_ge ((r-e)/2) 145
                                               .exact APV _E 7 xH xI B.1 E.1 U A F G.2
                                               .obtain xJ|xJ:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 19
                                                .exact AZY _E 3 C S m xI xJ K B.2 P A G.1
                                                .obtain xK|xK:=lt_or_ge ((r-e)/2) 153
                                                 .exact APV _E 9 xJ xK B.1 E.1 U A F G.2
                                                 .obtain xL|xL:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 20
                                                  .exact AZY _E 4 C S m xK xL K B.2 P A G.1
                                                  .obtain xM|xM:=lt_or_ge ((r-e)/2) 161
                                                   .exact APV _E 11 xL xM B.1 E.1 U A F G.2
                                                   .obtain xN|xN:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 21
                                                    .exact AZY _E 5 C S m xM xN K B.2 P A G.1
                                                    .obtain xO|xO:=lt_or_ge ((r-e)/2) 169
                                                     .exact APV _E 13 xN xO B.1 E.1 U A F G.2
                                                     .obtain xP|xP:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 22
                                                      .exact AZY _E 6 C S m xO xP K B.2 P A G.1
                                                      .obtain xQ|xQ:=lt_or_ge ((r-e)/2) 177
                                                       .exact APV _E 15 xP xQ B.1 E.1 U A F G.2
                                                       .obtain xR|xR:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 23
                                                        .exact AZY _E 7 C S m xQ xR K B.2 P A G.1
                                                        .obtain xS|xS:=lt_or_ge ((r-e)/2) 185
                                                         .exact APV _E 17 xR xS B.1 E.1 U A F G.2
                                                         .obtain xT|xT:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 24
                                                          .exact AZY _E 8 C S m xS xT K B.2 P A G.1
                                                          .obtain xU|xU:=lt_or_ge ((r-e)/2) 193
                                                           .exact APV _E 19 xT xU B.1 E.1 U A F G.2
                                                           .obtain xV|xV:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 25
                                                            .exact AZY _E 9 C S m xU xV K B.2 P A G.1
                                                            .obtain ya|ya:=lt_or_ge ((r-e)/2) 201
                                                             .exact APV _E 21 xV ya B.1 E.1 U A F G.2
                                                             .obtain yb|yb:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 26
                                                              .exact AZY _E 10 C S m ya yb K B.2 P A G.1
                                                              .exact AZY _E 11 C S yb K E.1 P U A F G.2
             .exact AZY _E 12 C S m Q B.2 E.1 P A F T
       .exact AZY _E 13 C f N H E.1 P M V.2 A F
      .exact AZY _E 14 C K N H E.1 P V.1 V.2 A F
      .exact AZY _E 15 C K H.2 E.1 P V.1 V.2 A F
 have gp:0<g:=by omega
 specialize K2 gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,X4,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .have B:0<=i:=ii
  have L:i+v<=1:=iv
  have C:e<=1:=eu
  have M:0<=k+i:=LR ki
  have E:4*v-3*i<=2*k-w:=K7 so bn
  have F:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have G:16<=((2:ℤ)^l):=lh
  have H:8*((2:ℤ)^l)<=g:=K2
  have N:v<=e:=LI ii iv vn en ve
  have O:g<=r:=gr
  have A:5*g<=4*r \/2*g<=w+r:=fd
  by_contra! hn
  have K:1+(2501)*k+(2505)*r+(-4999)*e+(-441)*w+(-2500)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)<=0:=OC hn
  obtain A|A:=A
  .exact AZY _E 16 K B F G H L A C M E
  .exact AZY _E 17 K B F G H N O A C E
 .have N:0<=i:=ii
  have c:0<=v:=vn
  have T:i+v<=1:=iv
  have B:e<=1:=eu
  have f:0<=r:=rn
  have G:4*v-3*i<=2*k-w:=K7 so bn
  have E:r-e<=2*((r-e)/2)/\ 2*((r-e)/2)<=r-e:=L9 er
  have m:v<=e:=LI ii iv vn en ve
  have C:k<=r-w/\ r-w<=k:=Kj kn
  have O:g-((2:ℤ)^l*D)<=r+i:=lg
  have M:v<=0 \/2<=r:=N0 ii iv vn vr
  have H:g-((2:ℤ)^l*D)<=16*((g-(2:ℤ)^l*D)/16)/\ 16*((g-(2:ℤ)^l*D)/16)<=g-((2:ℤ)^l*D):=OI ds gd ii iv vn eu en
  by_contra! hn
  have K:1+(2501)*k+(2505)*r+(-4999)*e+(-441)*w+(-2500)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)<=0:=OC hn
  obtain Q|Q:=lt_or_ge ((r-e)/2) 0
  .exact VU _E 0 Q E.1 B f
  .obtain U|U:=lt_or_ge e 1
   .exact AZY _E 18 K U N m C.2 O f G
   .obtain V|V:=lt_or_ge k 0
    .exact _c1 _E 4 Q U V c E.2 T C.2 G
    .obtain M|M:=M
     .obtain L|L:=lt_or_ge i 1
      .obtain A|A:=lt_or_ge k 1
       .exact _c1 _E 5 Q U L A c E.2 C.2 G
       .obtain F|F:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 1
        .exact AZY _E 19 K Q A F N E.2 C.1 M H.1 B
        .exact AZY _E 20 K F N C.2 O M H.2 B G
      .obtain A|A:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 1
       .exact AZY _E 21 K Q V L A E.2 C.1 M H.1 B
       .exact AZY _E 22 K L A C.2 O M H.2 B G
     .obtain L|L:=lt_or_ge i 1
      .obtain A|A:=lt_or_ge ((r-e)/2) 1
       .exact _c1 _E 10 A E.1 M B
       .obtain F|F:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 1
        .obtain S|S:=lt_or_ge v 1
         .exact AZY _E 23 K A F S N E.2 C.2 H.1 B G
         .obtain P|P:=lt_or_ge k 3
          .exact AZY _E 24 U L A S P E.2 C.2 G
          .exact AZY _E 25 K A F P N E.2 T C.1 H.1 B
        .obtain S|S:=lt_or_ge v 1
         .exact AZY _E 26 K F S N C.2 O H.2 B G
         .obtain P|P:=lt_or_ge ((r-e)/2) 8
          .exact AZY _E 27 L F P E.1 O H.2 B
          .obtain W|W:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 2
           .exact AZY _E 28 K P W N E.2 T C.2 H.1 B G
           .exact AZY _E 29 K W N m C.2 O H.2 B G
      .obtain A|A:=lt_or_ge ((r-e)/2) 1
       .exact _c1 _E 10 A E.1 M B
       .obtain F|F:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 1
        .exact AZY _E 30 K L A F E.2 T C.2 H.1 B G
        .exact AZY _E 31 K L F T C.2 O H.2 B G
 .have DQk:0<=(2:ℤ)^l*D \/k-r+w<=1*(2:ℤ)^l \/3*(2:ℤ)^l<=k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    .exact Or.inl ok
    obtain ⟨p,hp'⟩:=AE6 ngt
    rcases lt_or_ge p 1 with pp|pp
    .right;left;have mul:=mul_le_mul_of_nonneg_left (show p<=0 by omega) hp.le
     linarith only[hp',mul]
    .right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have Hg7:0<=(2:ℤ)^l*D \/k-r+w<=3*(2:ℤ)^l \/5*(2:ℤ)^l<=k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    .exact Or.inl ok
    obtain ⟨p,hp'⟩:=AE6 ngt
    rcases lt_or_ge p 2 with pp|pp
    .right;left;have mul:=mul_le_mul_of_nonneg_left (show p<=1 by omega) hp.le
     linarith only[hp',mul]
    .right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have FLi:0<=(2:ℤ)^l*D \/k-r+w<=5*(2:ℤ)^l \/7*(2:ℤ)^l<=k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    .exact Or.inl ok
    obtain ⟨p,hp'⟩:=AE6 ngt
    rcases lt_or_ge p 3 with pp|pp
    .right;left;have mul:=mul_le_mul_of_nonneg_left (show p<=2 by omega) hp.le
     linarith only[hp',mul]
    .right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have Hg8:0<=(2:ℤ)^l*D \/k-r+w<=7*(2:ℤ)^l \/9*(2:ℤ)^l<=k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    .exact Or.inl ok
    obtain ⟨p,hp'⟩:=AE6 ngt
    rcases lt_or_ge p 4 with pp|pp
    .right;left;have mul:=mul_le_mul_of_nonneg_left (show p<=3 by omega) hp.le
     linarith only[hp',mul]
    .right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have FIH:0<=(2:ℤ)^l*D \/k-r+w<=9*(2:ℤ)^l \/11*(2:ℤ)^l<=k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    .exact Or.inl ok
    obtain ⟨p,hp'⟩:=AE6 ngt
    rcases lt_or_ge p 5 with pp|pp
    .right;left;have mul:=mul_le_mul_of_nonneg_left (show p<=4 by omega) hp.le
     linarith only[hp',mul]
    .right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have Haz:0<=(2:ℤ)^l*D \/k-r+w<=11*(2:ℤ)^l \/13*(2:ℤ)^l<=k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    .exact Or.inl ok
    obtain ⟨p,hp'⟩:=AE6 ngt
    rcases lt_or_ge p 6 with pp|pp
    .right;left;have mul:=mul_le_mul_of_nonneg_left (show p<=5 by omega) hp.le
     linarith only[hp',mul]
    .right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have Ha0:0<=(2:ℤ)^l*D \/k-r+w<=13*(2:ℤ)^l \/15*(2:ℤ)^l<=k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    .exact Or.inl ok
    obtain ⟨p,hp'⟩:=AE6 ngt
    rcases lt_or_ge p 7 with pp|pp
    .right;left;have mul:=mul_le_mul_of_nonneg_left (show p<=6 by omega) hp.le
     linarith only[hp',mul]
    .right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have Ha1:0<=(2:ℤ)^l*D \/k-r+w<=15*(2:ℤ)^l \/17*(2:ℤ)^l<=k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    .exact Or.inl ok
    obtain ⟨p,hp'⟩:=AE6 ngt
    rcases lt_or_ge p 8 with pp|pp
    .right;left;have mul:=mul_le_mul_of_nonneg_left (show p<=7 by omega) hp.le
     linarith only[hp',mul]
    .right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have Etp:g<=8*(2:ℤ)^l \/16*(2:ℤ)^l<=g:=by
    rcases le_or_gt g (8*(2:ℤ)^l) with e0|e0
    .exact Or.inl e0
    right
    have v75:=Int.le_of_dvd (sub_pos.mpr e0) (dvd_sub gg dvd_rfl)
    omega
  have C:0<=i:=ii
  have N:i+v<=1:=iv
  have E:e<=1:=eu
  have O:4*v-3*i<=2*k-w:=K7 so bn
  have P:0<=a:=an
  have K:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have F:16<=((2:ℤ)^l):=lh
  have Q:8*((2:ℤ)^l)<=g:=K2
  have L:w<=2*g+a-r/\ 2*g+a-r<=w:=Kj wm
  have M:w<=2*r+i-4*v:=wv
  have S:5*w<=4*g+4*r-2*e+5*i+2:=wp
  have G:v<=0 \/a<=1/\ 1<=a:=N1 ii iv vn va
  have A:0<=((2:ℤ)^l*D) \/k-r+w<=9*((2:ℤ)^l) \/11*((2:ℤ)^l)<=k-r+w:=OH FIH ii iv vn eu en
  have B:g<=8*((2:ℤ)^l) \/16*((2:ℤ)^l)<=g:=OH Etp ii iv vn eu en
  by_contra! hn
  have H:1+(2501)*k+(2505)*r+(-4999)*e+(-441)*w+(-2500)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)<=0:=OC hn
  obtain A|A|A:=A
  .exact Aa2 _E 0 H C P F Q N L.2 M A E O
  .exact Aa2 _E 1 H C P K F Q N L.2 A E O
  .obtain B|B:=B
   .obtain G|G:=G
    .exact Aa2 _E 2 H C K F M S G A B E
    .exact Aa2 _E 3 H C K F L.1 M S G.1 A B E
   .exact Aa2 _E 4 H C P K F N L.2 M B E O
def HWX:ueU:=⟨2501,2505,1,-500,-2499,3002,-9999,2500,0⟩
theorem Okx {j l:ℕ} (lj:l+3<=j) (hl:l=3):HWX.Afq 0 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node WW O7 pos floor
 let _E:List Int:=[r,w,e,k,i,v,g,2 ^ l*D,2 ^ l,(r -e)/2,0,0,a,0,0,0,g/64,0,0,0,(k -r+w)/8,0,0,0,(g -(2 ^ l*D))/8,0,0,(k -r+w -8)/16]
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=Lw ft lj
 have pd:8∣(2:ℤ)^l:=show (2:ℤ)^3∣2^l from pow_dvd_pow _ (by omega)
 have MN:2∣(2:ℤ)^l:=dvd_trans (by decide:(2:ℤ)∣8) pd
 have gd:64∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have K2:0<g ->8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have YU (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(2:ℤ)^l=8:=by rw[hl];decide
 have AE6 (hn:(2:ℤ)^l*D<0):=(ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [ueU.value,HWX,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .have nd:=node g0
  have sh:=WW g0
  try simp only [g0,lt_self_iff_false,if_false]
  have N:0<=i:=ii
  have s:0<=v:=vn
  have L:i+v<=1:=iv
  have C:0<=e:=en
  have x:e<=1:=eu
  have U:0<=r:=rn
  have V:0<=k+i:=LR ki
  have M:4*v-3*i<=2*k-w:=K7 so bn
  have m:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have H:8<=((2:ℤ)^l)/\ ((2:ℤ)^l)<=8:=K9 lh
  have T:r-e<=2*((r-e)/2)/\ 2*((r-e)/2)<=r-e:=L9 er
  have A:k-r+w<= -((2:ℤ)^l) \/((2:ℤ)^l)<=k-r+w \/k-r+w<=0/\ 0<=k-r+w:=Mc stp
  have O:0<=((2:ℤ)^l*D) \/k-r+w<= -3*((2:ℤ)^l) \/3*((2:ℤ)^l)<=k-r+w \/k-r+w<=((2:ℤ)^l)/\ ((2:ℤ)^l)<=k-r+w \/k-r+w<= -((2:ℤ)^l)/\ -((2:ℤ)^l)<=k-r+w:=N7 YU
  have E:g<=0/\ 0<=g:=Kj g0
  have f:w<=r+i:=wi
  have K:0<=w \/ -w<=k:=MZ zero
  have B:v<=0 \/2<=r/\ w<=0:=Mo ii iv vn z3
  have Q:v<=0 \/0<=w \/1-w<=k:=Mx ii iv vn z3
  have S:i+v<=0 \/e<=0:=Mp ii iv vn en eu nd
  have G:r-k-w<=((2:ℤ)^l*D) \/k-r+w<=((2:ℤ)^l*D):=Md zl
  have P:0<=((2:ℤ)^l*D) \/k-r+w-8<=2*8*((k-r+w-8)/16)/\ 2*8*((k-r+w-8)/16)<=k-r+w-8:=M9 AE6 lh
  by_contra! hn
  have F:1+(2501)*k+(2505)*r+(1)*e+(-500)*w+(-2499)*g+(3002)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)<=0:=OD hn g0
  obtain K|K:=K
  .obtain P|P:=P
   .obtain A|A|A:=A
    .exact Aa2 _E 5 F H.1 A E.1 L K C P V M
    .exact Aa2 _E 6 F N H.1 A E.1 L f K C P
    .obtain B|B:=B
     .exact Aa2 _E 7 F A.2 E.1 K B C P U M
     .exact Aa2 _E 8 F A.1 E.1 L K B.1 C P M
   .obtain G|G:=G
    .obtain A|A|A:=A
     .exact Aa2 _E 9 F H.1 A E.1 L K G C V M
     .obtain B|B:=B
      .exact Aa2 _E 10 F H.1 A E.1 f K B G C U
      .exact Aa2 _E 11 F N H.1 A E.1 L B.1 B.2 G C
     .obtain B|B:=B
      .exact Aa2 _E 12 F N E.1 f B G C U M
      .exact Aa2 _E 13 F A.1 E.1 L K B.1 G C M
    .obtain A|A|A:=A
     .obtain W|W:=lt_or_ge ((r-e)/2) 4
      .obtain S|S:=S
       .exact Aa2 _E 14 W s H.1 T.1 A K S x V
       .exact Aa2 _E 15 W s H.1 T.1 A L K S V
      .obtain O|O|O|O|O:=O
       .exact Aa2 _E 16 F W H.1 T.2 A O E.1 L K C M
       .exact Aa2 _E 17 F m H.1 O E.1 L K C V M
       .exact Aa2 _E 18 H.1 A O
       .exact Aa2 _E 19 H.1 A O.2
       .obtain B|B:=B
        .exact Aa2 _E 20 F W m H.2 T.2 E.1 K B G C V
        .obtain c|c:=lt_or_ge i 1
         .exact Aa2 _E 21 F W c T.2 E.1 K G C V M
         .exact Aa2 _E 22 F W c m H.2 T.2 O.2 E.1 L B.2 C
     .exact Aa2 _E 23 F N H.1 A E.1 L f K G C
     .obtain B|B:=B
      .exact Aa2 _E 24 F A.2 E.1 K B G C U M
      .exact Aa2 _E 25 F A.2 E.1 L K B.1 G C M
  .obtain G|G:=G
   .obtain P|P:=P
    .obtain B|B:=B
     .exact Aa2 _E 26 F N E.1 K B C P U M
     .exact Aa2 _E 27 F N E.1 L B.1 B.2 G C M
    .obtain A|A|A:=A
     .exact Aa2 _E 28 F N H.1 A E.1 L K G C M
     .obtain B|B:=B
      .exact Aa2 _E 29 F N H.1 A E.1 f B G C U
      .exact Aa2 _E 11 F N H.1 A E.1 L B.1 B.2 G C
     .obtain B|B:=B
      .exact Aa2 _E 12 F N E.1 f B G C U M
      .exact Aa2 _E 30 F N A.2 E.1 L B.1 B.2 G C
   .obtain B|B:=B
    .exact Aa2 _E 31 F N E.1 K B G C U M
    .obtain P|P:=P
     .obtain A|A|A:=A
      .exact Adk _E 0 F N H.1 A E.1 L K C P M
      .exact Adk _E 1 F N H.1 A E.1 L B.1 B.2 G C
      .exact Adk _E 2 F N A.2 E.1 L B.1 B.2 C P
     .obtain A|A|A:=A
      .obtain q|q:=lt_or_ge i 1
       .obtain Q|Q|Q:=Q
        .exact Adk _E 3 F N H.1 A E.1 K Q G C M
        .exact Adk _E 4 F q H.1 A E.1 K Q G C M
        .obtain c|c:=lt_or_ge v 1
         .exact Adk _E 5 F c N H.1 A E.1 B.2 Q G C
         .obtain o|o:=lt_or_ge ((r-e)/2) 5
          .obtain S|S:=S
           .exact Adk _E 6 c N S
           .exact Adk _E 7 o H.1 T.1 A Q S
          .obtain O|O|O|O|O:=O
           .exact Adk _E 8 F o N T.2 O E.1 L Q C M
           .exact Adk _E 9 F N m H.1 O E.1 L Q C M
           .exact Aa2 _E 18 H.1 A O
           .exact Aa2 _E 19 H.1 A O.2
           .exact Adk _E 10 F o N m H.2 T.2 O.2 E.1 L C M
       .exact Adk _E 11 F q H.1 A E.1 L K B.2 G C
      .exact Adk _E 1 F N H.1 A E.1 L B.1 B.2 G C
      .exact Adk _E 12 F N A.2 E.1 L B.1 B.2 G C
 have gp:0<g:=by omega
 specialize K2 gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,X4,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .have B:0<=i:=ii
  have C:i+v<=1:=iv
  have M:0<=k+i:=LR ki
  have E:4*v-3*i<=2*k-w:=K7 so bn
  have F:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have G:8<=((2:ℤ)^l)/\ ((2:ℤ)^l)<=8:=K9 lh
  have H:8*((2:ℤ)^l)<=g:=K2
  have K:v<=e:=LI ii iv vn en ve
  have N:g<=r:=gr
  have A:2*g<=w+r \/2*g-i<=r:=X4
  by_contra! hn
  have L:1+(2501)*k+(2505)*r+(1)*e+(-500)*w+(-2499)*g+(3002)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)<=0:=OC hn
  obtain A|A:=A
  .exact Adk _E 13 L B F G.1 H C K N A E
  .exact Adk _E 14 L B F G.1 H C K A M E
 .have P:0<=i:=ii
  have M:i+v<=1:=iv
  have c:e<=1:=eu
  have f:0<=r:=rn
  have B:4*v-3*i<=2*k-w:=K7 so bn
  have C:8<=((2:ℤ)^l)/\ ((2:ℤ)^l)<=8:=K9 lh
  have Q:r-e<=2*((r-e)/2)/\ 2*((r-e)/2)<=r-e:=L9 er
  have E:8*((2:ℤ)^l)<=g:=K2
  have F:v<=e:=LI ii iv vn en ve
  have A:k<=r-w/\ r-w<=k:=Kj kn
  have K:g-((2:ℤ)^l*D)<=r+i:=lg
  have N:v<=0 \/2<=r:=N0 ii iv vn vr
  have G:g-((2:ℤ)^l*D)<=8*((g-(2:ℤ)^l*D)/8)/\ 8*((g-(2:ℤ)^l*D)/8)<=g-((2:ℤ)^l*D):=OI ds gd ii iv vn eu en
  by_contra! hn
  have H:1+(2501)*k+(2505)*r+(1)*e+(-500)*w+(-2499)*g+(3002)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)<=0:=OC hn
  obtain L|L:=lt_or_ge ((g-(2:ℤ)^l*D)/8) 1
  .obtain N|N:=N
   .exact Adk _E 15 H L C.1 E F A.2 K N G.1 f B
   .exact Adk _E 16 H L P C.1 E M F A.2 N G.1 B
  .obtain O|O:=lt_or_ge i 1
   .obtain S|S:=lt_or_ge v 1
    .exact Adk _E 17 H L O S C.1 E F A.2 K G.2 B
    .obtain T|T:=lt_or_ge ((r-e)/2) 4
     .exact Adk _E 18 L O T Q.1 K G.2 c
     .obtain U|U:=lt_or_ge k 5
      .exact Adk _E 19 O S T U Q.2 F A.2 B
      .obtain V|V:=lt_or_ge ((r-e)/2) 5
       .exact Adk _E 20 H U V P C.1 Q.1 E M A.1 K c
       .obtain W|W:=lt_or_ge ((g-(2:ℤ)^l*D)/8) 2
        .exact Adk _E 21 H V W P C.1 Q.2 E M F A.2 G.1 B
        .exact Adk _E 22 H W P C.1 E M F A.2 K G.2 B
   .exact Adk _E 23 H L O C.1 E M F A.2 K G.2 B
 .have m:0<=i:=ii
  have o:0<=v:=vn
  have L:i+v<=1:=iv
  have xb:0<=e:=en
  have s:e<=1:=eu
  have U:4*v-3*i<=2*k-w:=K7 so bn
  have Q:0<=a:=an
  have P:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have G:8<=((2:ℤ)^l)/\ ((2:ℤ)^l)<=8:=K9 lh
  have B:r-e<=2*((r-e)/2)/\ 2*((r-e)/2)<=r-e:=L9 er
  have c:k-r+w<=8*((k-r+w)/8)/\ 8*((k-r+w)/8)<=k-r+w:=OH td ii iv vn eu en
  have C:g<=8*8*(g/64)/\ 8*8*(g/64)<=g:=OH gd ii iv vn eu en
  have x:8*((2:ℤ)^l)<=g:=K2
  have S:v<=e:=LI ii iv vn en ve
  have A:w<=2*g+a-r/\ 2*g+a-r<=w:=Kj wm
  have y:w<=2*r+i-4*v:=wv
  have W:5*w<=4*g+4*r-2*e+5*i+2:=wp
  have F:v<=0 \/a<=1/\ 1<=a:=N1 ii iv vn va
  have f:0<=((2:ℤ)^l*D) \/k-r+w-8<=2*8*((k-r+w-8)/16)/\ 2*8*((k-r+w-8)/16)<=k-r+w-8:=M9 AE6 lh
  by_contra! hn
  have N:1+(2501)*k+(2505)*r+(1)*e+(-500)*w+(-2499)*g+(3002)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)<=0:=OC hn
  obtain f|f:=f
  .exact Adk _E 24 N m Q G.1 x L S A.2 y f U
  .obtain q|q:=lt_or_ge ((k-r+w)/8) 11
   .obtain H|H:=lt_or_ge ((k-r+w-8)/16) 5
    .obtain O|O:=lt_or_ge ((r-e)/2) 24
     .exact Adk _E 25 H O o Q G.1 B.1 x L A.2 f.1 s U
     .obtain E|E:=lt_or_ge ((k-r+w)/8) 9
      .exact Adk _E 26 N E m Q P G.1 c.1 x L S A.2 U
      .obtain M|M:=lt_or_ge (g/64) 2
       .obtain F|F:=F
        .exact Adk _E 27 N O E M Q P G.2 B.2 c.2 C.1 S A.2 F U
        .obtain K|K:=lt_or_ge i 1
         .obtain T|T:=lt_or_ge v 1
          .exact Adk _E 28 N H O K T P B.2 x S A.2 F.2 f.1 U
          .obtain xa|xa:=lt_or_ge ((r-e)/2) 25
           .exact Adk _E 29 H K T xa G.1 B.1 x A.2 F.2 f.1 s U
           .exact Adk _E 30 N E M xa m P G.2 B.2 c.2 C.1 L S A.1 F.1
         .exact Adk _E 31 N H O K P G.2 B.2 L S A.2 F.2 f.1 U
       .exact AvG _E 0 N H M m Q P G.2 C.2 L S A.2 f.1 U
    .exact AvG _E 1 q H c.1 f.2
   .obtain H|H:=lt_or_ge ((r-e)/2) 22
    .obtain O|O:=lt_or_ge e 1
     .exact AvG _E 2 H O o Q G.1 B.1 x L A.2 y
     .obtain E|E:=lt_or_ge ((r-e)/2) 21
      .exact AvG _E 3 E o Q G.1 B.1 x L A.2 y s
      .obtain M|M:=lt_or_ge k 45
       .obtain V|V:=lt_or_ge (g/64) 2
        .exact AvG _E 4 q O E M V o B.2 c.2 C.1 L W
        .exact AvG _E 5 H V o Q B.1 C.2 L A.2 W s
       .obtain V|V:=lt_or_ge i 1
        .obtain K|K:=lt_or_ge k 46
         .obtain T|T:=lt_or_ge (g/64) 2
          .exact AvG _E 6 q O E V K T B.2 c.2 C.1 W
          .exact AvG _E 7 H V T Q B.1 C.2 A.2 W s
         .obtain F|F:=F
          .obtain xa|xa:=lt_or_ge (g/64) 2
           .exact AvG _E 8 N O E K xa m P G.2 B.2 C.1 W F
           .exact AvG _E 7 H V xa Q B.1 C.2 A.2 W s
          .exact AvG _E 9 H V G.1 B.1 x A.2 W F.2 s
        .obtain K|K:=lt_or_ge (g/64) 2
         .exact AvG _E 10 N O E M V K P G.2 B.2 C.1 L W
         .exact AvG _E 5 H K o Q B.1 C.2 L A.2 W s
    .obtain O|O:=lt_or_ge k 45
     .obtain E|E:=lt_or_ge (g/64) 2
      .exact AvG _E 11 q H O E o B.2 c.2 C.1 L W xb
      .exact AvG _E 12 q O E o Q c.2 C.2 L A.2 U
     .obtain E|E:=lt_or_ge i 1
      .obtain M|M:=lt_or_ge k 46
       .obtain V|V:=lt_or_ge (g/64) 2
        .exact AvG _E 13 q H E M V B.2 c.2 C.1 W xb
        .exact AvG _E 14 q E M V o Q c.2 C.2 A.2 U
       .obtain F|F:=F
        .obtain K|K:=lt_or_ge (g/64) 2
         .exact AvG _E 15 N H M K m P G.2 B.2 C.1 S W F
         .exact AvG _E 16 N E K Q P G.2 C.2 S A.2 y F U
        .obtain K|K:=lt_or_ge v 1
         .obtain T|T:=lt_or_ge (g/64) 2
          .exact AvG _E 17 N H M K T m P G.2 B.2 C.1 S A.1 F.1
          .exact AvG _E 18 N E K T P G.2 C.2 S A.2 y F.2 U
         .obtain T|T:=lt_or_ge (g/64) 2
          .exact AvG _E 19 N q H T m P G.2 B.2 c.2 C.1 L S A.1 F.1
          .exact AvG _E 20 N T m P G.2 C.2 L S A.2 y F.2 U
      .obtain M|M:=lt_or_ge (g/64) 2
       .exact AvG _E 21 N H O E M P G.2 B.2 C.1 L S W
       .exact AvG _E 22 N E M Q P G.2 C.2 L S A.2 y U
def HWY:ueU:=⟨2501,2505,-2654,-469,-2499,6551,-9999,2500,0⟩
theorem Oky {j l:ℕ} (lj:l+3<=j) (hl:l=3):HWY.Afq 0 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node WW O7 pos floor
 let _E:List Int:=[r,w,e,k,i,v,g,2 ^ l*D,2 ^ l,(r -e)/2,0,0,a,0,0,0,g/64,0,0,0,(k -r+w)/8,0,0,0,(g -(2 ^ l*D))/8,0,0,(k -r+w -8)/16]
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=Lw ft lj
 have pd:8∣(2:ℤ)^l:=show (2:ℤ)^3∣2^l from pow_dvd_pow _ (by omega)
 have MN:2∣(2:ℤ)^l:=dvd_trans (by decide:(2:ℤ)∣8) pd
 have gd:64∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have K2:0<g ->8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have YU (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(2:ℤ)^l=8:=by rw[hl];decide
 have AE6 (hn:(2:ℤ)^l*D<0):=(ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [ueU.value,HWY,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .have nd:=node g0
  have sh:=WW g0
  try simp only [g0,lt_self_iff_false,if_false]
  have G:0<=i:=ii
  have y:0<=v:=vn
  have T:i+v<=1:=iv
  have xc:0<=e:=en
  have Q:e<=1:=eu
  have V:0<=r:=rn
  have o:0<=k+i:=LR ki
  have L:4*v-3*i<=2*k-w:=K7 so bn
  have q:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have F:8<=((2:ℤ)^l)/\ ((2:ℤ)^l)<=8:=K9 lh
  have P:r-e<=2*((r-e)/2)/\ 2*((r-e)/2)<=r-e:=L9 er
  have A:k-r+w<= -((2:ℤ)^l) \/((2:ℤ)^l)<=k-r+w \/k-r+w<=0/\ 0<=k-r+w:=Mc stp
  have N:0<=((2:ℤ)^l*D) \/k-r+w<= -3*((2:ℤ)^l) \/3*((2:ℤ)^l)<=k-r+w \/k-r+w<=((2:ℤ)^l)/\ ((2:ℤ)^l)<=k-r+w \/k-r+w<= -((2:ℤ)^l)/\ -((2:ℤ)^l)<=k-r+w:=N7 YU
  have C:g<=0/\ 0<=g:=Kj g0
  have U:w<=r+i:=wi
  have M:0<=w \/ -w<=k:=MZ zero
  have K:v<=0 \/2<=r/\ w<=0:=Mo ii iv vn z3
  have f:v<=0 \/0<=w \/1-w<=k:=Mx ii iv vn z3
  have B:i+v<=0 \/e<=0:=Mp ii iv vn en eu nd
  have S:r<=0 \/2<=r \/w<=0 \/2<=w \/k<=1:=N2 sh
  have H:r-k-w<=((2:ℤ)^l*D) \/k-r+w<=((2:ℤ)^l*D):=Md zl
  have O:0<=((2:ℤ)^l*D) \/k-r+w-8<=2*8*((k-r+w-8)/16)/\ 2*8*((k-r+w-8)/16)<=k-r+w-8:=M9 AE6 lh
  by_contra! hn
  have E:1+(2501)*k+(2505)*r+(-2654)*e+(-469)*w+(-2499)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)<=0:=OD hn g0
  obtain M|M:=M
  .obtain O|O:=O
   .obtain B|B:=B
    .obtain W|W:=lt_or_ge ((r-e)/2) 0
     .exact VU _E 0 W P.1 Q V
     .obtain A|A|A:=A
      .exact AvG _E 23 E F.1 A C.1 M B O Q o L
      .exact AvG _E 24 E W G F.1 P.2 A C.1 U B O Q
      .exact AvG _E 25 E W G P.2 A.2 C.1 M B O L
    .obtain K|K:=K
     .exact AvG _E 26 E G C.1 U M K B O L
     .exact AvG _E 27 E G C.1 T M K.1 B O L
   .obtain H|H:=H
    .obtain B|B:=B
     .obtain m|m:=lt_or_ge ((r-e)/2) 0
      .exact VU _E 0 m P.1 Q V
      .obtain A|A|A:=A
       .exact AvG _E 28 E F.1 A C.1 M B H Q o L
       .obtain S|S|S|S|S:=S
        .exact AvG _E 29 E m G F.1 P.2 A C.1 U B S H
        .exact AvG _E 30 E G F.1 A C.1 U B S H Q
        .exact AvG _E 31 E m G F.1 P.2 A C.1 U B S H
        .exact Aqd _E 0 E G F.1 A C.1 U B S H Q
        .exact Aqd _E 1 y F.1 A U B S
       .exact Aqd _E 2 E m G P.2 A.1 C.1 M B H L
     .obtain A|A|A:=A
      .exact Aqd _E 3 E F.1 A C.1 T M B H o L
      .obtain K|K:=K
       .exact Aqd _E 4 E G F.1 A C.1 U K B H V
       .exact Aqd _E 5 E G F.1 A C.1 T K.1 K.2 B H
      .obtain K|K:=K
       .exact Aqd _E 6 E G C.1 U K B H V L
       .exact Aqd _E 7 E A.1 C.1 T M K.1 B H L
    .obtain B|B:=B
     .obtain m|m:=lt_or_ge ((r-e)/2) 0
      .exact VU _E 0 m P.1 Q V
      .obtain A|A|A:=A
       .obtain c|c:=lt_or_ge e 1
        .exact Aqd _E 8 E c F.1 A C.1 M B H o L
        .obtain s|s:=lt_or_ge ((r-e)/2) 4
         .exact Aa2 _E 14 s y F.1 P.1 A M B Q o
         .obtain N|N|N|N|N:=N
          .exact Aqd _E 9 E s F.1 P.2 A N C.1 M B Q L
          .exact Aqd _E 10 E q F.1 N C.1 M B Q o L
          .exact Aa2 _E 18 F.1 A N
          .exact Aa2 _E 19 F.1 A N.2
          .exact Aqd _E 11 E c s G q F.2 P.2 N.2 C.1 B L
       .exact Aqd _E 12 E G F.1 A C.1 U M B H Q
       .exact Aqd _E 13 E m G P.2 A.2 C.1 M B H L
     .obtain A|A|A:=A
      .obtain xa|xa:=lt_or_ge i 1
       .exact Aqd _E 14 E xa F.1 A C.1 M B H o L
       .exact Aqd _E 15 E xa F.1 A C.1 T M B H o
      .exact Aqd _E 16 E G F.1 A C.1 T U B H V
      .obtain K|K:=K
       .exact Aqd _E 17 E A.2 C.1 M K B H V L
       .exact Aqd _E 18 E A.2 C.1 T M K.1 B H L
  .obtain H|H:=H
   .obtain B|B:=B
    .obtain W|W:=lt_or_ge ((r-e)/2) 0
     .exact VU _E 0 W P.1 Q V
     .obtain O|O:=O
      .exact Aqd _E 19 E W G P.2 C.1 B H O V L
      .obtain A|A|A:=A
       .exact Aqd _E 20 E G F.1 A C.1 M B H Q L
       .obtain S|S|S|S|S:=S
        .exact AvG _E 29 E W G F.1 P.2 A C.1 U B S H
        .exact AvG _E 30 E G F.1 A C.1 U B S H Q
        .exact AvG _E 31 E W G F.1 P.2 A C.1 U B S H
        .exact Aqd _E 0 E G F.1 A C.1 U B S H Q
        .exact Aqd _E 1 y F.1 A U B S
       .exact Aqd _E 21 E W G P.2 A.1 C.1 B H V L
    .obtain O|O:=O
     .obtain K|K:=K
      .exact Aqd _E 22 E G C.1 M K B O V L
      .exact Aqd _E 23 E G C.1 T K.1 K.2 B H L
     .obtain A|A|A:=A
      .exact Aqd _E 24 E G F.1 A C.1 T M B H L
      .obtain K|K:=K
       .exact Aqd _E 4 E G F.1 A C.1 U K B H V
       .exact Aqd _E 5 E G F.1 A C.1 T K.1 K.2 B H
      .obtain K|K:=K
       .exact Aqd _E 6 E G C.1 U K B H V L
       .exact Aqd _E 25 E G A.2 C.1 T K.1 K.2 B H
   .obtain B|B:=B
    .obtain W|W:=lt_or_ge ((r-e)/2) 0
     .exact VU _E 0 W P.1 Q V
     .obtain O|O:=O
      .obtain A|A|A:=A
       .exact Aqd _E 26 E G F.1 A C.1 M B O Q L
       .exact Aqd _E 27 E G F.1 A C.1 U B H Q V
       .exact Aqd _E 28 E W G P.2 A.2 C.1 M B O L
      .obtain A|A|A:=A
       .obtain c|c:=lt_or_ge ((r-e)/2) 4
        .exact Aqd _E 29 c F.1 P.1 A M Q
        .obtain N|N|N|N|N:=N
         .exact Aqd _E 30 E c G P.2 N C.1 M B Q L
         .exact Aqd _E 31 E G q F.1 N C.1 M B Q L
         .exact Aa2 _E 18 F.1 A N
         .exact Aa2 _E 19 F.1 A N.2
         .exact A0P _E 0 E c G q F.2 P.2 N.2 C.1 M B L
       .exact Aqd _E 27 E G F.1 A C.1 U B H Q V
       .exact A0P _E 1 E W G P.2 A.2 C.1 M B H L
    .obtain K|K:=K
     .exact A0P _E 2 E G C.1 M K B H V L
     .obtain O|O:=O
      .obtain A|A|A:=A
       .exact A0P _E 3 E G F.1 A C.1 T M B O L
       .exact A0P _E 4 E G F.1 A C.1 T K.1 K.2 B H
       .exact A0P _E 5 E G A.2 C.1 T K.1 K.2 B O
      .obtain A|A|A:=A
       .obtain c|c:=lt_or_ge i 1
        .obtain f|f|f:=f
         .exact A0P _E 6 E G F.1 A C.1 M f B H L
         .exact A0P _E 7 E c F.1 A C.1 M f B H L
         .obtain xb|xb:=lt_or_ge v 1
          .exact A0P _E 8 E xb G F.1 A C.1 K.2 f B H
          .obtain x|x:=lt_or_ge ((r-e)/2) 5
           .exact Adk _E 7 x F.1 P.1 A f B
           .obtain N|N|N|N|N:=N
            .exact A0P _E 9 E x G P.2 N C.1 T f B L
            .exact A0P _E 10 E G q F.1 N C.1 T f B L
            .exact Aa2 _E 18 F.1 A N
            .exact Aa2 _E 19 F.1 A N.2
            .exact A0P _E 11 E x G q F.2 P.2 N.2 C.1 T xc L
        .exact A0P _E 12 E c F.1 A C.1 T M K.2 B H
       .exact A0P _E 4 E G F.1 A C.1 T K.1 K.2 B H
       .exact A0P _E 13 E G A.2 C.1 T K.1 K.2 B H
 have gp:0<g:=by omega
 specialize K2 gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,X4,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .have B:0<=i:=ii
  have L:i+v<=1:=iv
  have C:e<=1:=eu
  have M:0<=k+i:=LR ki
  have E:4*v-3*i<=2*k-w:=K7 so bn
  have F:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have G:8<=((2:ℤ)^l)/\ ((2:ℤ)^l)<=8:=K9 lh
  have H:8*((2:ℤ)^l)<=g:=K2
  have N:v<=e:=LI ii iv vn en ve
  have O:g<=r:=gr
  have A:5*g<=4*r \/2*g<=w+r:=fd
  by_contra! hn
  have K:1+(2501)*k+(2505)*r+(-2654)*e+(-469)*w+(-2499)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)<=0:=OC hn
  obtain A|A:=A
  .exact A0P _E 14 K B F G.1 H L A C M E
  .exact A0P _E 15 K B F G.1 H N O A C E
 .have P:0<=i:=ii
  have q:0<=v:=vn
  have V:i+v<=1:=iv
  have C:e<=1:=eu
  have s:0<=r:=rn
  have E:4*v-3*i<=2*k-w:=K7 so bn
  have F:8<=((2:ℤ)^l)/\ ((2:ℤ)^l)<=8:=K9 lh
  have B:r-e<=2*((r-e)/2)/\ 2*((r-e)/2)<=r-e:=L9 er
  have G:8*((2:ℤ)^l)<=g:=K2
  have c:v<=e:=LI ii iv vn en ve
  have A:k<=r-w/\ r-w<=k:=Kj kn
  have Q:g-((2:ℤ)^l*D)<=r+i:=lg
  have S:v<=0 \/2<=r:=N0 ii iv vn vr
  have T:g-((2:ℤ)^l*D)<=8*((g-(2:ℤ)^l*D)/8)/\ 8*((g-(2:ℤ)^l*D)/8)<=g-((2:ℤ)^l*D):=OI ds gd ii iv vn eu en
  by_contra! hn
  have H:1+(2501)*k+(2505)*r+(-2654)*e+(-469)*w+(-2499)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)<=0:=OC hn
  obtain U|U:=lt_or_ge ((r-e)/2) 0
  .exact VU _E 0 U B.1 C s
  .obtain S|S:=S
   .obtain K|K:=lt_or_ge e 1
    .exact A0P _E 16 H K P F.1 G A.2 Q S s E
    .obtain N|N:=lt_or_ge k 0
     .exact _c1 _E 4 U K N q B.2 V A.2 E
     .obtain O|O:=lt_or_ge i 1
      .obtain L|L:=lt_or_ge k 1
       .exact _c1 _E 5 U K O L q B.2 A.2 E
       .obtain M|M:=lt_or_ge ((g-(2:ℤ)^l*D)/8) 1
        .exact A0P _E 17 H U L M P F.1 B.2 G A.1 S T.1 C
        .exact A0P _E 18 H M P F.1 G A.2 Q S T.2 C E
      .exact A0P _E 19 H N O F.1 G A.1 Q S C E
   .obtain K|K:=lt_or_ge ((r-e)/2) 1
    .exact _c1 _E 10 K B.1 S C
    .obtain N|N:=lt_or_ge i 1
     .obtain O|O:=lt_or_ge v 1
      .obtain L|L:=lt_or_ge e 1
       .exact A0P _E 20 H O L P F.1 G A.2 Q S E
       .obtain M|M:=lt_or_ge ((g-(2:ℤ)^l*D)/8) 1
        .exact A0P _E 21 H K O L M P F.1 B.2 G A.2 T.1 E
        .exact A0P _E 22 H O M P F.1 G A.2 Q T.2 C E
      .obtain L|L:=lt_or_ge k 3
       .exact A0P _E 23 K N O L B.2 c A.2 E
       .obtain M|M:=lt_or_ge ((g-(2:ℤ)^l*D)/8) 1
        .exact A0P _E 24 H K L M P F.1 B.2 G V A.1 T.1 C
        .obtain W|W:=lt_or_ge ((r-e)/2) 4
         .exact A0P _E 25 N M W B.1 Q T.2 C
         .obtain f|f:=lt_or_ge k 5
          .exact Adk _E 19 N O W f B.2 c A.2 E
          .obtain m|m:=lt_or_ge ((g-(2:ℤ)^l*D)/8) 2
           .exact A0P _E 26 H W f m P F.1 B.2 G V A.1 T.1 C
           .obtain o|o:=lt_or_ge ((r-e)/2) 8
            .exact A0P _E 27 o N m B.1 Q T.2 C
            .exact A0P _E 28 H o P F.1 B.2 G c A.2 Q C E
     .exact A0P _E 29 H K N F.1 B.2 G V A.2 Q C E
 .have O:0<=i:=ii
  have y:0<=v:=vn
  have V:i+v<=1:=iv
  have E:e<=1:=eu
  have P:4*v-3*i<=2*k-w:=K7 so bn
  have S:0<=a:=an
  have K:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have B:8<=((2:ℤ)^l)/\ ((2:ℤ)^l)<=8:=K9 lh
  have M:r-e<=2*((r-e)/2)/\ 2*((r-e)/2)<=r-e:=L9 er
  have q:k-r+w<=8*((k-r+w)/8)/\ 8*((k-r+w)/8)<=k-r+w:=OH td ii iv vn eu en
  have L:g<=8*8*(g/64)/\ 8*8*(g/64)<=g:=OH gd ii iv vn eu en
  have T:8*((2:ℤ)^l)<=g:=K2
  have s:v<=e:=LI ii iv vn en ve
  have F:w<=2*g+a-r/\ 2*g+a-r<=w:=Kj wm
  have m:w<=2*r+i-4*v:=wv
  have U:5*w<=4*g+4*r-2*e+5*i+2:=wp
  have A:v<=0 \/a<=1/\ 1<=a:=N1 ii iv vn va
  have Q:0<=((2:ℤ)^l*D) \/k-r+w-8<=2*8*((k-r+w-8)/16)/\ 2*8*((k-r+w-8)/16)<=k-r+w-8:=M9 AE6 lh
  by_contra! hn
  have H:1+(2501)*k+(2505)*r+(-2654)*e+(-469)*w+(-2499)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)<=0:=OC hn
  obtain Q|Q:=Q
  .exact A0P _E 30 H O S B.1 T s F.2 m Q E P
  .obtain o|o:=lt_or_ge ((k-r+w)/8) 11
   .obtain C|C:=lt_or_ge ((k-r+w-8)/16) 5
    .obtain A|A:=A
     .exact A0P _E 31 H C O S K B.1 T F.2 A Q.1 E P
     .obtain W|W:=lt_or_ge i 1
      .obtain G|G:=lt_or_ge v 1
       .exact ArQ _E 0 H C G O K B.1 T F.2 A.2 Q.1 E P
       .obtain c|c:=lt_or_ge ((r-e)/2) 25
        .exact Adk _E 29 C W G c B.1 M.1 T F.2 A.2 Q.1 E P
        .obtain f|f:=lt_or_ge (g/64) 2
         .exact ArQ _E 1 H c f O K B.2 M.2 L.1 V F.2 A.2 E P
         .exact ArQ _E 2 H C f O K B.2 L.2 V F.2 A.2 Q.1 E P
      .exact ArQ _E 3 H C W K B.1 T V F.2 A.2 Q.1 E P
    .exact AvG _E 1 o C q.1 Q.2
   .obtain C|C:=lt_or_ge i 1
    .obtain N|N:=lt_or_ge ((r-e)/2) 22
     .obtain W|W:=lt_or_ge e 1
      .exact ArQ _E 4 C N W y S B.1 M.1 T F.2 m
      .obtain G|G:=lt_or_ge ((r-e)/2) 21
       .exact ArQ _E 5 C G S B.1 M.1 T F.2 U E
       .obtain c|c:=lt_or_ge k 46
        .obtain f|f:=lt_or_ge (g/64) 2
         .exact ArQ _E 6 o C W G c f M.2 q.2 L.1 U
         .exact ArQ _E 7 C N f S M.1 L.2 F.2 U E
        .obtain A|A:=A
         .obtain x|x:=lt_or_ge (g/64) 2
          .exact ArQ _E 8 H G c x O K B.2 M.2 L.1 U A E
          .exact ArQ _E 7 C N x S M.1 L.2 F.2 U E
         .exact ArQ _E 9 C N B.1 M.1 T F.2 U A.2 E
     .obtain A|A:=A
      .obtain G|G:=lt_or_ge (g/64) 2
       .exact ArQ _E 10 H o N G O K B.2 M.2 q.2 L.1 s U A
       .exact ArQ _E 11 H G O S K B.2 L.2 F.2 m A E P
      .obtain G|G:=lt_or_ge (g/64) 2
       .exact ArQ _E 12 H o N G O K B.2 M.2 q.2 L.1 V s F.1 A.1
       .exact ArQ _E 13 H G O K B.2 L.2 V F.2 m A.2 E P
    .obtain N|N:=lt_or_ge (g/64) 2
     .exact ArQ _E 14 H o C N K B.2 q.2 L.1 V m U E
     .exact ArQ _E 15 H C N S K B.2 L.2 V F.2 m E P
def HWb:ueU:=⟨2501,2504,-4999,-472,-2499,6551,-9999,2500,7029⟩
theorem Ok1 {j l:ℕ} (lj:l+3<=j) (hl:l=6):HWb.Afq 0 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node WW O7 pos floor
 let _E:List Int:=[r,w,e,k,i,v,g,2 ^ l*D,2 ^ l,(r -e)/2,0,0,a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,g/512,0,(k -r+w)/64,0,0,(k -r+w -64)/128,0,0,(g -(2 ^ l*D))/64]
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=Lw ft lj
 have pd:64∣(2:ℤ)^l:=show (2:ℤ)^6∣2^l from pow_dvd_pow _ (by omega)
 have MN:2∣(2:ℤ)^l:=dvd_trans (by decide:(2:ℤ)∣64) pd
 have gd:512∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have K2:0<g ->8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have YU (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(2:ℤ)^l=64:=by rw[hl];decide
 have AE6 (hn:(2:ℤ)^l*D<0):=(ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [ueU.value,HWb,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .have nd:=node g0
  have sh:=WW g0
  try simp only [g0,lt_self_iff_false,if_false]
  have G:0<=i:=ii
  have m:0<=v:=vn
  have f:i+v<=1:=iv
  have O:e<=1:=eu
  have T:0<=r:=rn
  have y:0<=k+i:=LR ki
  have L:4*v-3*i<=2*k-w:=K7 so bn
  have xa:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have F:64<=((2:ℤ)^l)/\ ((2:ℤ)^l)<=64:=K9 lh
  have M:r-e<=2*((r-e)/2)/\ 2*((r-e)/2)<=r-e:=L9 er
  have A:k-r+w<= -((2:ℤ)^l) \/((2:ℤ)^l)<=k-r+w \/k-r+w<=0/\ 0<=k-r+w:=Mc stp
  have S:0<=((2:ℤ)^l*D) \/k-r+w<= -3*((2:ℤ)^l) \/3*((2:ℤ)^l)<=k-r+w \/k-r+w<=((2:ℤ)^l)/\ ((2:ℤ)^l)<=k-r+w \/k-r+w<= -((2:ℤ)^l)/\ -((2:ℤ)^l)<=k-r+w:=N7 YU
  have C:g<=0/\ 0<=g:=Kj g0
  have W:w<=r+i:=wi
  have N:0<=w \/ -w<=k:=MZ zero
  have Q:v<=0 \/2<=r/\ w<=0:=Mo ii iv vn z3
  have s:v<=0 \/0<=w \/1-w<=k:=Mx ii iv vn z3
  have B:i+v<=0 \/e<=0:=Mp ii iv vn en eu nd
  have V:r<=0 \/2<=r \/w<=0 \/2<=w \/k<=1:=N2 sh
  have H:r-k-w<=((2:ℤ)^l*D) \/k-r+w<=((2:ℤ)^l*D):=Md zl
  have c:0<=((2:ℤ)^l*D) \/k-r+w-64<=2*64*((k-r+w-64)/128)/\ 2*64*((k-r+w-64)/128)<=k-r+w-64:=M9 AE6 lh
  by_contra! hn
  have E:1+(2501)*k+(2504)*r+(-4999)*e+(-472)*w+(-2499)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)+(7029)*0<=0:=OD hn g0
  obtain c|c:=c
  .obtain N|N:=N
   .obtain B|B:=B
    .obtain x|x:=lt_or_ge ((r-e)/2) 0
     .exact VU _E 0 x M.1 O T
     .obtain A|A|A:=A
      .exact ArQ _E 16 E F.1 A C.1 N B c O y L
      .exact ArQ _E 17 E G F.1 A C.1 W B c O T
      .obtain q|q:=lt_or_ge e 1
       .exact ArQ _E 18 E q A.1 C.1 N B c T L
       .obtain P|P:=lt_or_ge k 1
        .exact _c2 _E 17 x q P m M.2 A.2 B L
        .exact ArQ _E 19 E x P G M.2 A.1 C.1 B c O
    .obtain Q|Q:=Q
     .exact ArQ _E 20 E G C.1 N Q B c T L
     .exact ArQ _E 21 E G C.1 f N Q.1 B c L
   .obtain B|B:=B
    .obtain x|x:=lt_or_ge ((r-e)/2) 0
     .exact VU _E 0 x M.1 O T
     .obtain A|A|A:=A
      .exact ArQ _E 22 E G F.1 A C.1 N B c O L
      .exact ArQ _E 17 E G F.1 A C.1 W B c O T
      .obtain q|q:=lt_or_ge e 1
       .exact ArQ _E 23 E q G C.1 N B c T L
       .obtain P|P:=lt_or_ge k 1
        .exact _c2 _E 17 x q P m M.2 A.2 B L
        .exact ArQ _E 19 E x P G M.2 A.1 C.1 B c O
    .obtain Q|Q:=Q
     .exact ArQ _E 24 E G C.1 N Q B c T L
     .obtain A|A|A:=A
      .exact ArQ _E 25 E G F.1 A C.1 f N B c L
      .exact ArQ _E 26 E G F.1 A C.1 f Q.1 Q.2 B c
      .exact ArQ _E 27 E G A.2 C.1 f Q.1 Q.2 B c
  .obtain H|H:=H
   .obtain B|B:=B
    .obtain N|N:=N
     .obtain U|U:=lt_or_ge ((r-e)/2) 0
      .exact VU _E 0 U M.1 O T
      .obtain A|A|A:=A
       .exact ArQ _E 28 E F.1 A C.1 N B H O y L
       .obtain V|V|V|V|V:=V
        .exact ArQ _E 29 E U G F.1 M.2 A C.1 W B V H
        .obtain K|K:=lt_or_ge ((r-e)/2) 1
         .exact _c1 _E 10 K M.1 V O
         .exact ArQ _E 30 E K G F.1 M.2 A C.1 W B H O
        .exact ArQ _E 31 E U G F.1 M.2 A C.1 W B V H
        .obtain K|K:=lt_or_ge ((r-e)/2) 1
         .exact _c2 _E 31 K m M.1 W B V O
         .exact ArQ _E 30 E K G F.1 M.2 A C.1 W B H O
        .exact Avl _E 0 m F.1 A W B V
       .obtain P|P:=lt_or_ge e 1
        .exact Avl _E 1 E P A.1 C.1 N B H T L
        .obtain K|K:=lt_or_ge k 1
         .exact _c2 _E 17 U P K m M.2 A.2 B L
         .exact Avl _E 2 E U K G M.2 A.1 C.1 B H O
     .obtain U|U:=lt_or_ge ((r-e)/2) 0
      .exact VU _E 0 U M.1 O T
      .obtain A|A|A:=A
       .exact Avl _E 3 E G F.1 A C.1 N B H O L
       .obtain V|V|V|V|V:=V
        .exact ArQ _E 29 E U G F.1 M.2 A C.1 W B V H
        .obtain K|K:=lt_or_ge ((r-e)/2) 1
         .exact _c1 _E 10 K M.1 V O
         .exact ArQ _E 30 E K G F.1 M.2 A C.1 W B H O
        .exact ArQ _E 31 E U G F.1 M.2 A C.1 W B V H
        .obtain K|K:=lt_or_ge ((r-e)/2) 1
         .exact _c2 _E 31 K m M.1 W B V O
         .exact ArQ _E 30 E K G F.1 M.2 A C.1 W B H O
        .exact Avl _E 0 m F.1 A W B V
       .obtain P|P:=lt_or_ge e 1
        .exact Avl _E 4 E P G A.1 C.1 B H T L
        .obtain K|K:=lt_or_ge k 1
         .exact _c2 _E 17 U P K m M.2 A.2 B L
         .exact Avl _E 2 E U K G M.2 A.1 C.1 B H O
    .obtain A|A|A:=A
     .exact Avl _E 5 E G F.1 A C.1 f B H T y
     .obtain Q|Q:=Q
      .exact Avl _E 6 E G F.1 A C.1 W Q B H T
      .exact Avl _E 7 E G F.1 A C.1 f Q.1 Q.2 B H
     .obtain Q|Q:=Q
      .exact Avl _E 8 E G C.1 W Q B H T L
      .exact Avl _E 9 E G A.2 C.1 f Q.1 Q.2 B H
   .obtain N|N:=N
    .obtain B|B:=B
     .obtain U|U:=lt_or_ge ((r-e)/2) 0
      .exact VU _E 0 U M.1 O T
      .obtain A|A|A:=A
       .obtain P|P:=lt_or_ge e 1
        .exact Avl _E 10 E P F.1 A C.1 N B H y L
        .obtain K|K:=lt_or_ge ((r-e)/2) 32
         .exact Avl _E 11 K m F.1 M.1 A N B O y
         .obtain S|S|S|S|S:=S
          .exact Avl _E 12 E K F.1 M.2 A S C.1 N B O L
          .exact Avl _E 13 E xa F.1 S C.1 N B O y L
          .exact Avl _E 14 F.1 A S
          .exact Avl _E 15 F.1 A S.2
          .obtain o|o:=lt_or_ge k 1
           .exact Avl _E 16 P K o m F.2 M.2 S.2 B L
           .exact Avl _E 17 E K o G M.2 C.1 N B H O
       .exact Avl _E 18 E G F.1 A C.1 W B H O T
       .obtain P|P:=lt_or_ge e 1
        .exact Avl _E 19 E P A.2 C.1 N B H T L
        .obtain K|K:=lt_or_ge k 1
         .exact _c2 _E 17 U P K m M.2 A.2 B L
         .exact Avl _E 20 E U K G M.2 C.1 N B H O
     .obtain A|A|A:=A
      .obtain q|q:=lt_or_ge i 1
       .exact Avl _E 21 E q F.1 A C.1 N B H y L
       .exact Avl _E 22 E q F.1 A C.1 f N B H y
      .exact Avl _E 23 E G F.1 A C.1 f W B H T
      .obtain Q|Q:=Q
       .exact Avl _E 24 E A.2 C.1 N Q B H T L
       .exact Avl _E 25 E A.2 C.1 f N Q.1 B H L
    .obtain B|B:=B
     .obtain U|U:=lt_or_ge ((r-e)/2) 0
      .exact VU _E 0 U M.1 O T
      .obtain A|A|A:=A
       .obtain P|P:=lt_or_ge e 1
        .exact Avl _E 26 E P G F.1 A C.1 N B H L
        .obtain K|K:=lt_or_ge ((r-e)/2) 32
         .exact Avl _E 27 K F.1 M.1 A N O
         .obtain S|S|S|S|S:=S
          .exact Avl _E 28 E K G M.2 S C.1 N B O L
          .exact Avl _E 29 E G xa F.1 S C.1 N B O L
          .exact Avl _E 14 F.1 A S
          .exact Avl _E 15 F.1 A S.2
          .obtain o|o:=lt_or_ge k 1
           .exact Avl _E 16 P K o m F.2 M.2 S.2 B L
           .exact Avl _E 30 E K o G xa F.2 M.2 C.1 B H O
       .exact Avl _E 18 E G F.1 A C.1 W B H O T
       .obtain P|P:=lt_or_ge e 1
        .exact Avl _E 31 E P G C.1 N B H T L
        .obtain K|K:=lt_or_ge k 1
         .exact _c2 _E 17 U P K m M.2 A.2 B L
         .exact AyM _E 0 E U K G M.2 A.2 C.1 B H O
     .obtain Q|Q:=Q
      .exact AyM _E 1 E G C.1 N Q B H T L
      .obtain A|A|A:=A
       .obtain P|P:=lt_or_ge i 1
        .obtain s|s|s:=s
         .exact AyM _E 2 E G F.1 A C.1 N s B H L
         .exact AyM _E 3 E P F.1 A C.1 N s B H L
         .obtain xb|xb:=lt_or_ge v 1
          .exact AyM _E 4 E xb G F.1 A C.1 Q.2 s B H
          .obtain o|o:=lt_or_ge ((r-e)/2) 33
           .exact AyM _E 5 o F.1 M.1 A s B
           .obtain S|S|S|S|S:=S
            .exact AyM _E 6 E o G M.2 S C.1 f s B L
            .exact AyM _E 7 E G xa F.1 S C.1 f s B L
            .exact Avl _E 14 F.1 A S
            .exact Avl _E 15 F.1 A S.2
            .exact AyM _E 8 E o G xa F.2 M.2 S.2 C.1 f B L
        .exact AyM _E 9 E P F.1 A C.1 f N Q.2 B H
       .exact AyM _E 10 E G F.1 A C.1 f Q.1 Q.2 B H
       .exact AyM _E 11 E G A.2 C.1 f Q.1 Q.2 B H
 have gp:0<g:=by omega
 specialize K2 gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,X4,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .have B:0<=i:=ii
  have C:i+v<=1:=iv
  have M:0<=k+i:=LR ki
  have E:4*v-3*i<=2*k-w:=K7 so bn
  have F:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have G:64<=((2:ℤ)^l)/\ ((2:ℤ)^l)<=64:=K9 lh
  have H:8*((2:ℤ)^l)<=g:=K2
  have K:v<=e:=LI ii iv vn en ve
  have N:g<=r:=gr
  have A:5*g<=4*r \/2*g<=w+r:=fd
  by_contra! hn
  have L:1+(2501)*k+(2504)*r+(-4999)*e+(-472)*w+(-2499)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)+(7029)*e<=0:=OC hn
  obtain A|A:=A
  .exact AyM _E 12 L B F G.1 H C K A M E
  .exact AyM _E 13 L B F G.1 H C K N A E
 .have K:0<=i:=ii
  have M:i+v<=1:=iv
  have W:e<=1:=eu
  have c:0<=r:=rn
  have E:4*v-3*i<=2*k-w:=K7 so bn
  have F:64<=((2:ℤ)^l)/\ ((2:ℤ)^l)<=64:=K9 lh
  have N:r-e<=2*((r-e)/2)/\ 2*((r-e)/2)<=r-e:=L9 er
  have G:8*((2:ℤ)^l)<=g:=K2
  have A:v<=e:=LI ii iv vn en ve
  have B:k<=r-w/\ r-w<=k:=Kj kn
  have L:g-((2:ℤ)^l*D)<=r+i:=lg
  have C:v<=0 \/2<=r:=N0 ii iv vn vr
  have V:g-((2:ℤ)^l*D)<=64*((g-(2:ℤ)^l*D)/64)/\ 64*((g-(2:ℤ)^l*D)/64)<=g-((2:ℤ)^l*D):=OI ds gd ii iv vn eu en
  by_contra! hn
  have H:1+(2501)*k+(2504)*r+(-4999)*e+(-472)*w+(-2499)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)+(7029)*e<=0:=OC hn
  obtain C|C:=C
  .exact AyM _E 14 H K F.1 G A B.2 L C c E
  .obtain O|O:=lt_or_ge i 1
   .obtain P|P:=lt_or_ge v 1
    .exact AyM _E 15 H P K F.1 G A B.2 L C E
    .obtain Q|Q:=lt_or_ge ((r-e)/2) 1
     .exact _c1 _E 10 Q N.1 C W
     .obtain S|S:=lt_or_ge k 3
      .exact _c4 _E 19 O P Q S N.2 A B.2 E
      .obtain T|T:=lt_or_ge ((r-e)/2) 2
       .exact AyM _E 16 H S T K F.1 N.1 G M A B.1 L
       .obtain U|U:=lt_or_ge ((g-(2:ℤ)^l*D)/64) 1
        .exact AyM _E 17 H T U K F.1 N.2 G M A B.2 V.1 E
        .exact AyM _E 18 H U K F.1 G M A B.2 L V.2 E
   .exact AyM _E 19 H O F.1 G M A B.2 L C E
 .have M:0<=i:=ii
  have V:i+v<=1:=iv
  have m:0<=e:=en
  have o:e<=1:=eu
  have P:4*v-3*i<=2*k-w:=K7 so bn
  have Q:0<=a:=an
  have G:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have A:64<=((2:ℤ)^l)/\ ((2:ℤ)^l)<=64:=K9 lh
  have W:r-e<=2*((r-e)/2)/\ 2*((r-e)/2)<=r-e:=L9 er
  have U:k-r+w<=64*((k-r+w)/64)/\ 64*((k-r+w)/64)<=k-r+w:=OH td ii iv vn eu en
  have N:g<=8*64*(g/512)/\ 8*64*(g/512)<=g:=OH gd ii iv vn eu en
  have c:8*((2:ℤ)^l)<=g:=K2
  have B:v<=e:=LI ii iv vn en ve
  have H:w<=2*g+a-r/\ 2*g+a-r<=w:=Kj wm
  have S:w<=2*r+i-4*v:=wv
  have f:5*w<=4*g+4*r-2*e+5*i+2:=wp
  have K:v<=0 \/a<=1/\ 1<=a:=N1 ii iv vn va
  have O:0<=((2:ℤ)^l*D) \/k-r+w-64<=2*64*((k-r+w-64)/128)/\ 2*64*((k-r+w-64)/128)<=k-r+w-64:=M9 AE6 lh
  by_contra! hn
  have C:1+(2501)*k+(2504)*r+(-4999)*e+(-472)*w+(-2499)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)+(7029)*e<=0:=OC hn
  obtain O|O:=O
  .exact AyM _E 20 C M Q A.1 c B H.2 S O o P
  .obtain T|T:=lt_or_ge ((k-r+w)/64) 11
   .obtain E|E:=lt_or_ge ((k-r+w-64)/128) 5
    .exact AyM _E 21 C E M Q G A.1 c V B H.2 O.1 P
    .exact AyM _E 22 T E U.1 O.2
   .obtain E|E:=lt_or_ge i 1
    .obtain F|F:=lt_or_ge ((r-e)/2) 171
     .exact AyM _E 23 E F Q A.1 W.1 c H.2 f o
     .obtain K|K:=K
      .obtain L|L:=lt_or_ge (g/512) 2
       .exact AyM _E 24 C T F L M G A.2 W.2 U.2 N.1 B f K
       .exact AyM _E 25 C L M Q G A.2 N.2 B H.2 S K P
      .obtain L|L:=lt_or_ge (g/512) 2
       .exact AyM _E 26 C T F L M G A.2 W.2 U.2 N.1 B H.1 K.1 m
       .exact AyM _E 27 C L M G A.2 N.2 V B H.2 S K.2 P
    .obtain F|F:=lt_or_ge (g/512) 2
     .exact AyM _E 28 C T E F G A.2 U.2 N.1 B S f m
     .exact AyM _E 29 C E F Q G A.2 N.2 V B H.2 S P
def HWi:ueU:=⟨2133,10004,-9999,2132,-9999,10002,-9999,10000,10001⟩
theorem Ok8 {j l:ℕ} (lj:l+3<=j) (hl:l=6):HWi.Afq 1135 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node WW O7 pos floor
 let _E:List Int:=[r,w,e,k,i,v,g,2 ^ l*D,2 ^ l,(r -e)/2,O7,0,a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,g/512,0,(k -r+w)/64,0,0,(k -r+w -64)/128,0,0,(g -(2 ^ l*D))/64]
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=Lw ft lj
 have pd:64∣(2:ℤ)^l:=show (2:ℤ)^6∣2^l from pow_dvd_pow _ (by omega)
 have MN:2∣(2:ℤ)^l:=dvd_trans (by decide:(2:ℤ)∣64) pd
 have gd:512∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have K2:0<g ->8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have YU (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(2:ℤ)^l=64:=by rw[hl];decide
 have AE6 (hn:(2:ℤ)^l*D<0):=(ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [ueU.value,HWi,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .have nd:=node g0
  have sh:=WW g0
  try simp only [g0,lt_self_iff_false,if_false]
  have N:0<=i:=ii
  have q:0<=v:=vn
  have S:i+v<=1:=iv
  have T:e<=1:=eu
  have K:0<=r:=rn
  have c:0<=k+i:=LR ki
  have L:4*v-3*i<=2*k-w:=K7 so bn
  have V:8*k-4*w-34-31*i<=O7:=floor
  have F:0<=O7:=pos
  have s:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have M:64<=((2:ℤ)^l)/\ ((2:ℤ)^l)<=64:=K9 lh
  have O:r-e<=2*((r-e)/2)/\ 2*((r-e)/2)<=r-e:=L9 er
  have A:k-r+w<= -((2:ℤ)^l) \/((2:ℤ)^l)<=k-r+w \/k-r+w<=0/\ 0<=k-r+w:=Mc stp
  have C:g<=0/\ 0<=g:=Kj g0
  have W:w<=r+i:=wi
  have H:0<=w \/ -w<=k:=MZ zero
  have P:v<=0 \/2<=r/\ w<=0:=Mo ii iv vn z3
  have f:v<=0 \/0<=w \/1-w<=k:=Mx ii iv vn z3
  have B:i+v<=0 \/e<=0:=Mp ii iv vn en eu nd
  have G:r-k-w<=((2:ℤ)^l*D) \/k-r+w<=((2:ℤ)^l*D):=Md zl
  have U:0<=((2:ℤ)^l*D) \/k-r+w-64<=2*64*((k-r+w-64)/128)/\ 2*64*((k-r+w-64)/128)<=k-r+w-64:=M9 AE6 lh
  by_contra! hn
  have E:1+(2133)*k+(10004)*r+(-9999)*e+(2132)*w+(-9999)*g+(10002)*i+(-9999)*v+(10000)*((2:ℤ)^l*D)+(10001)*0+(1135)*O7<=0:=OD hn g0
  obtain U|U:=U
  .obtain H|H:=H
   .obtain B|B:=B
    .obtain Q|Q:=lt_or_ge ((r-e)/2) 0
     .exact VU _E 0 Q O.1 T K
     .exact AyM _E 30 E Q N O.2 C.1 W H B U L F
    .obtain A|A|A:=A
     .exact AyM _E 31 E M.1 A C.1 S H B U c L F
     .exact A2V _E 0 E M.1 A C.1 S W B U K V F
     .exact A2V _E 1 E N A.1 C.1 H B U K L F
   .obtain B|B:=B
    .obtain Q|Q:=lt_or_ge ((r-e)/2) 0
     .exact VU _E 0 Q O.1 T K
     .exact A2V _E 2 E Q N O.2 C.1 H B U K L F
    .obtain P|P:=P
     .exact A2V _E 3 E N C.1 H P B U K L F
     .exact A2V _E 4 E N C.1 S H P.1 B U L F
  .obtain G|G:=G
   .obtain B|B:=B
    .obtain Q|Q:=lt_or_ge ((r-e)/2) 0
     .exact VU _E 0 Q O.1 T K
     .obtain A|A|A:=A
      .exact A2V _E 5 E M.1 A C.1 B G T K c V F
      .exact A2V _E 6 E Q q M.1 O.2 A C.1 W B G T V
      .exact A2V _E 7 E Q N O.2 A.1 C.1 B G K L F
    .obtain A|A|A:=A
     .exact A2V _E 8 E M.1 A C.1 S B G K c V F
     .exact A2V _E 9 E q M.1 A C.1 S W B G K V
     .obtain P|P:=P
      .exact A2V _E 10 E N A.1 C.1 W P B G K F
      .exact A2V _E 11 E N A.1 C.1 S P.1 P.2 B G F
   .obtain H|H:=H
    .obtain B|B:=B
     .obtain m|m:=lt_or_ge ((r-e)/2) 0
      .exact VU _E 0 m O.1 T K
      .obtain A|A|A:=A
       .obtain o|o:=lt_or_ge ((r-e)/2) 32
        .exact Avl _E 11 o q M.1 O.1 A H B T c
        .exact A2V _E 12 E o N s M.2 O.2 C.1 H B G L F
       .exact A2V _E 13 E M.1 A C.1 W B G T K V F
       .exact A2V _E 14 E m N O.2 A.2 C.1 H B G L F
     .obtain A|A|A:=A
      .obtain x|x:=lt_or_ge ((r-e)/2) 32
       .exact A2V _E 15 x q M.1 O.1 A S H B c
       .exact A2V _E 16 E x s M.2 O.2 C.1 H B G c L F
      .exact A2V _E 17 E M.1 A C.1 S W B G K V F
      .exact A2V _E 18 E A.2 C.1 H B G K c L F
    .obtain B|B:=B
     .obtain m|m:=lt_or_ge ((r-e)/2) 0
      .exact VU _E 0 m O.1 T K
      .obtain A|A|A:=A
       .obtain o|o:=lt_or_ge ((r-e)/2) 32
        .exact Avl _E 27 o M.1 O.1 A H T
        .exact A2V _E 19 E o N s M.2 O.2 C.1 H B G L F
       .exact A2V _E 13 E M.1 A C.1 W B G T K V F
       .exact A2V _E 20 E m N O.2 A.2 C.1 H B G L F
     .obtain P|P:=P
      .exact A2V _E 21 E N C.1 H P B G K L F
      .obtain A|A|A:=A
       .obtain f|f|f:=f
        .exact A2V _E 22 E N M.1 A C.1 H f B G L F
        .exact A2V _E 23 E N M.1 A C.1 H f B G L F
        .exact A2V _E 24 E N M.1 A C.1 S f B G L F
       .exact A2V _E 25 E M.1 A C.1 S P.1 P.2 B G V F
       .exact A2V _E 26 E N A.2 C.1 S P.1 P.2 B G F
 have gp:0<g:=by omega
 specialize K2 gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,X4,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .have S:0<=i:=ii
  have L:0<=v:=vn
  have B:i+v<=1:=iv
  have M:0<=e:=en
  have N:0<=k+i:=LR ki
  have O:4*v-3*i<=2*k-w:=K7 so bn
  have C:8*k-4*w-34-31*i<=O7:=floor
  have E:0<=O7:=pos
  have F:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have G:64<=((2:ℤ)^l)/\ ((2:ℤ)^l)<=64:=K9 lh
  have H:8*((2:ℤ)^l)<=g:=K2
  have P:v<=e:=LI ii iv vn en ve
  have Q:g<=r:=gr
  have A:5*g<=4*r \/2*g<=w+r:=fd
  by_contra! hn
  have K:1+(2133)*k+(10004)*r+(-9999)*e+(2132)*w+(-9999)*g+(10002)*i+(-9999)*v+(10000)*((2:ℤ)^l*D)+(10001)*e+(1135)*O7<=0:=OC hn
  obtain A|A:=A
  .exact A2V _E 27 K L F G.1 H B A M N C E
  .exact A2V _E 28 K F G.1 H B P Q A O C E
 .have L:0<=i:=ii
  have U:i+v<=1:=iv
  have W:e<=1:=eu
  have c:0<=r:=rn
  have E:4*v-3*i<=2*k-w:=K7 so bn
  have F:0<=O7:=pos
  have G:64<=((2:ℤ)^l)/\ ((2:ℤ)^l)<=64:=K9 lh
  have P:r-e<=2*((r-e)/2)/\ 2*((r-e)/2)<=r-e:=L9 er
  have H:8*((2:ℤ)^l)<=g:=K2
  have B:v<=e:=LI ii iv vn en ve
  have C:k<=r-w/\ r-w<=k:=Kj kn
  have M:g-((2:ℤ)^l*D)<=r+i:=lg
  have A:v<=0 \/2<=r:=N0 ii iv vn vr
  have V:g-((2:ℤ)^l*D)<=64*((g-(2:ℤ)^l*D)/64)/\ 64*((g-(2:ℤ)^l*D)/64)<=g-((2:ℤ)^l*D):=OI ds gd ii iv vn eu en
  by_contra! hn
  have K:1+(2133)*k+(10004)*r+(-9999)*e+(2132)*w+(-9999)*g+(10002)*i+(-9999)*v+(10000)*((2:ℤ)^l*D)+(10001)*e+(1135)*O7<=0:=OC hn
  obtain A|A:=A
  .exact A2V _E 29 K L G.1 H B C.2 M A c E F
  .obtain Q|Q:=lt_or_ge i 1
   .obtain N|N:=lt_or_ge v 1
    .exact A2V _E 30 K N L G.1 H B C.2 M A E F
    .obtain O|O:=lt_or_ge ((r-e)/2) 1
     .exact _c1 _E 10 O P.1 A W
     .obtain S|S:=lt_or_ge k 3
      .exact _c4 _E 19 Q N O S P.2 B C.2 E
      .obtain T|T:=lt_or_ge ((g-(2:ℤ)^l*D)/64) 1
       .exact A2V _E 31 K N O S T L G.1 P.2 H B C.2 V.1 F
       .exact Axi _E 0 K T L G.1 H U B C.2 M V.2 E F
   .exact Axi _E 1 K Q G.1 H U B C.2 M A E F
 .have L:0<=i:=ii
  have U:0<=v:=vn
  have M:i+v<=1:=iv
  have V:0<=e:=en
  have q:e<=1:=eu
  have N:4*v-3*i<=2*k-w:=K7 so bn
  have W:8*k-4*w-34-31*i<=O7:=floor
  have O:0<=O7:=pos
  have F:0<=a:=an
  have G:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have C:64<=((2:ℤ)^l)/\ ((2:ℤ)^l)<=64:=K9 lh
  have c:r-e<=2*((r-e)/2)/\ 2*((r-e)/2)<=r-e:=L9 er
  have P:k-r+w<=64*((k-r+w)/64)/\ 64*((k-r+w)/64)<=k-r+w:=OH td ii iv vn eu en
  have f:g<=8*64*(g/512)/\ 8*64*(g/512)<=g:=OH gd ii iv vn eu en
  have m:8*((2:ℤ)^l)<=g:=K2
  have o:v<=e:=LI ii iv vn en ve
  have H:w<=2*g+a-r/\ 2*g+a-r<=w:=Kj wm
  have Q:w<=2*r+i-4*v:=wv
  have S:5*w<=4*g+4*r-2*e+5*i+2:=wp
  have B:0<=((2:ℤ)^l*D) \/k-r+w-64<=2*64*((k-r+w-64)/128)/\ 2*64*((k-r+w-64)/128)<=k-r+w-64:=M9 AE6 lh
  by_contra! hn
  have E:1+(2133)*k+(10004)*r+(-9999)*e+(2132)*w+(-9999)*g+(10002)*i+(-9999)*v+(10000)*((2:ℤ)^l*D)+(10001)*e+(1135)*O7<=0:=OC hn
  obtain B|B:=B
  .exact Axi _E 2 E L F C.1 m o H.2 Q S B N O
  .obtain K|K:=lt_or_ge ((k-r+w)/64) 11
   .obtain A|A:=lt_or_ge ((k-r+w-64)/128) 5
    .exact Axi _E 3 E A L F G C.1 m M o H.2 B.1 N O
    .exact AyM _E 22 K A P.1 B.2
   .obtain A|A:=lt_or_ge ((r-e)/2) 171
    .exact Axi _E 4 E K A U F G C.2 c.1 P.2 M H.2 Q q W
    .obtain T|T:=lt_or_ge (g/512) 2
     .exact Axi _E 5 E K A T U G C.2 c.2 P.2 f.1 M S V W
     .exact Axi _E 6 E T L F G C.2 f.2 H.2 Q S V N O
def HWe:ueU:=⟨2135,10011,-9997,2132,-9997,10005,2,9999,10000⟩
theorem Ok4 {j l:ℕ} (lj:l+3<=j) (hl:l=6):HWe.Afq 1136 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node WW O7 pos floor
 let _E:List Int:=[r,w,e,k,i,v,g,2 ^ l*D,2 ^ l,(r -e)/2,O7,0,a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,g/512,0,(k -r+w)/64,0,0,(k -r+w -64)/128]
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=Lw ft lj
 have pd:64∣(2:ℤ)^l:=show (2:ℤ)^6∣2^l from pow_dvd_pow _ (by omega)
 have MN:2∣(2:ℤ)^l:=dvd_trans (by decide:(2:ℤ)∣64) pd
 have gd:512∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have K2:0<g ->8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have YU (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(2:ℤ)^l=64:=by rw[hl];decide
 have AE6 (hn:(2:ℤ)^l*D<0):=(ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [ueU.value,HWe,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .have nd:=node g0
  have sh:=WW g0
  try simp only [g0,lt_self_iff_false,if_false]
  have S:0<=i:=ii
  have C:0<=v:=vn
  have o:i+v<=1:=iv
  have Q:e<=1:=eu
  have H:0<=r:=rn
  have N:0<=k+i:=LR ki
  have U:8*k-4*w-34-31*i<=O7:=floor
  have L:0<=O7:=pos
  have f:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have O:64<=((2:ℤ)^l)/\ ((2:ℤ)^l)<=64:=K9 lh
  have M:r-e<=2*((r-e)/2)/\ 2*((r-e)/2)<=r-e:=L9 er
  have A:k-r+w<= -((2:ℤ)^l) \/((2:ℤ)^l)<=k-r+w \/k-r+w<=0/\ 0<=k-r+w:=Mc stp
  have E:g<=0/\ 0<=g:=Kj g0
  have T:w<=r+i:=wi
  have F:0<=w \/ -w<=k:=MZ zero
  have B:i+v<=0 \/e<=0:=Mp ii iv vn en eu nd
  have K:r-k-w<=((2:ℤ)^l*D) \/k-r+w<=((2:ℤ)^l*D):=Md zl
  have V:0<=((2:ℤ)^l*D) \/k-r+w-64<=2*64*((k-r+w-64)/128)/\ 2*64*((k-r+w-64)/128)<=k-r+w-64:=M9 AE6 lh
  by_contra! hn
  have G:1+(2135)*k+(10011)*r+(-9997)*e+(2132)*w+(-9997)*g+(10005)*i+(2)*v+(9999)*((2:ℤ)^l*D)+(10000)*0+(1136)*O7<=0:=OD hn g0
  obtain V|V:=V
  .obtain F|F:=F
   .obtain B|B:=B
    .obtain P|P:=lt_or_ge ((r-e)/2) 0
     .exact VU _E 0 P M.1 Q H
     .exact Axi _E 7 G P S C M.2 E.1 F V H N L
    .exact Axi _E 8 G C E.1 T F B V H N L
   .obtain B|B:=B
    .obtain P|P:=lt_or_ge ((r-e)/2) 0
     .exact VU _E 0 P M.1 Q H
     .exact Axi _E 9 G P S C M.2 E.1 F V H N L
    .exact Axi _E 10 G S C E.1 T F B V H L
  .obtain K|K:=K
   .obtain B|B:=B
    .obtain P|P:=lt_or_ge ((r-e)/2) 0
     .exact VU _E 0 P M.1 Q H
     .obtain A|A|A:=A
      .exact Axi _E 11 G C O.1 A E.1 K Q H N U L
      .exact Axi _E 12 G P C O.1 M.2 A E.1 T B K Q U
      .exact Axi _E 13 G P S C M.2 A.1 E.1 T K H L
    .obtain A|A|A:=A
     .exact Axi _E 14 G C O.1 A E.1 B K H N U L
     .exact Axi _E 15 G C O.1 A E.1 o T B K H U
     .exact Axi _E 16 G S C A.1 E.1 T B K H L
   .obtain F|F:=F
    .obtain B|B:=B
     .obtain W|W:=lt_or_ge ((r-e)/2) 0
      .exact VU _E 0 W M.1 Q H
      .obtain A|A|A:=A
       .obtain c|c:=lt_or_ge ((r-e)/2) 32
        .exact Avl _E 11 c C O.1 M.1 A F B Q N
        .exact Axi _E 17 G c S C f O.2 M.2 E.1 F K N L
       .exact Axi _E 18 G C O.1 A E.1 T K Q H U L
       .exact Axi _E 19 G W S C M.2 A.2 E.1 F K N L
     .obtain A|A|A:=A
      .obtain m|m:=lt_or_ge ((r-e)/2) 32
       .exact A2V _E 15 m C O.1 M.1 A o F B N
       .exact Axi _E 20 G m C f O.2 M.2 E.1 F B K N L
      .exact Axi _E 21 G C O.1 A E.1 T B K H U L
      .exact Axi _E 22 G C A.2 E.1 F B K H N L
    .obtain B|B:=B
     .obtain W|W:=lt_or_ge ((r-e)/2) 0
      .exact VU _E 0 W M.1 Q H
      .obtain A|A|A:=A
       .obtain c|c:=lt_or_ge ((r-e)/2) 32
        .exact Avl _E 27 c O.1 M.1 A F Q
        .exact Axi _E 23 G c S C f O.2 M.2 E.1 F K N L
       .exact Axi _E 18 G C O.1 A E.1 T K Q H U L
       .exact Axi _E 24 G W S C M.2 A.2 E.1 F K N L
     .exact Axi _E 25 G S C E.1 T F B K H L
 have gp:0<g:=by omega
 specialize K2 gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,X4,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .have L:0<=i:=ii
  have B:0<=v:=vn
  have M:i+v<=1:=iv
  have C:0<=e:=en
  have N:0<=k+i:=LR ki
  have O:4*v-3*i<=2*k-w:=K7 so bn
  have P:8*k-4*w-34-31*i<=O7:=floor
  have E:0<=O7:=pos
  have F:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have G:64<=((2:ℤ)^l)/\ ((2:ℤ)^l)<=64:=K9 lh
  have H:8*((2:ℤ)^l)<=g:=K2
  have Q:g<=r:=gr
  have A:5*g<=4*r \/2*g<=w+r:=fd
  by_contra! hn
  have K:1+(2135)*k+(10011)*r+(-9997)*e+(2132)*w+(-9997)*g+(10005)*i+(2)*v+(9999)*((2:ℤ)^l*D)+(10000)*e+(1136)*O7<=0:=OC hn
  obtain A|A:=A
  .exact Axi _E 26 K B F G.1 H M A C N P E
  .exact Axi _E 27 K L B F G.1 H Q A C O E
 .have A:0<=i:=ii
  have B:0<=v:=vn
  have C:0<=e:=en
  have E:0<=r:=rn
  have F:0<=k+i:=LR ki
  have G:0<=O7:=pos
  have H:64<=((2:ℤ)^l)/\ ((2:ℤ)^l)<=64:=K9 lh
  have K:8*((2:ℤ)^l)<=g:=K2
  have L:k<=r-w/\ r-w<=k:=Kj kn
  have M:g-((2:ℤ)^l*D)<=r+i:=lg
  by_contra! hn
  have N:1+(2135)*k+(10011)*r+(-9997)*e+(2132)*w+(-9997)*g+(10005)*i+(2)*v+(9999)*((2:ℤ)^l*D)+(10000)*e+(1136)*O7<=0:=OC hn
  exact Axi _E 28 N A B H.1 K L.2 M C E F G
 .have H:0<=i:=ii
  have C:0<=v:=vn
  have V:i+v<=1:=iv
  have E:0<=e:=en
  have K:4*v-3*i<=2*k-w:=K7 so bn
  have W:8*k-4*w-34-31*i<=O7:=floor
  have L:0<=O7:=pos
  have M:0<=a:=an
  have N:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have F:64<=((2:ℤ)^l)/\ ((2:ℤ)^l)<=64:=K9 lh
  have S:k-r+w<=64*((k-r+w)/64)/\ 64*((k-r+w)/64)<=k-r+w:=OH td ii iv vn eu en
  have T:g<=8*64*(g/512)/\ 8*64*(g/512)<=g:=OH gd ii iv vn eu en
  have U:8*((2:ℤ)^l)<=g:=K2
  have O:w<=2*g+a-r/\ 2*g+a-r<=w:=Kj wm
  have c:w<=2*r+i-4*v:=wv
  have P:5*w<=4*g+4*r-2*e+5*i+2:=wp
  have B:0<=((2:ℤ)^l*D) \/k-r+w-64<=2*64*((k-r+w-64)/128)/\ 2*64*((k-r+w-64)/128)<=k-r+w-64:=M9 AE6 lh
  by_contra! hn
  have G:1+(2135)*k+(10011)*r+(-9997)*e+(2132)*w+(-9997)*g+(10005)*i+(2)*v+(9999)*((2:ℤ)^l*D)+(10000)*e+(1136)*O7<=0:=OC hn
  obtain B|B:=B
  .exact Axi _E 29 G H C M F.1 U O.2 P B E K L
  .obtain Q|Q:=lt_or_ge ((k-r+w)/64) 11
   .obtain A|A:=lt_or_ge ((k-r+w-64)/128) 5
    .exact Axi _E 30 G A H C M N F.1 U O.2 B.1 E K L
    .exact AyM _E 22 Q A S.1 B.2
   .obtain A|A:=lt_or_ge (g/512) 2
    .exact Axi _E 31 G Q A C N F.2 S.2 T.1 V c P E W
    .exact A05 _E 0 G A H C M N F.2 T.2 O.2 P E K L
def HWh:ueU:=⟨955,4483,-4574,952,-4469,10005,-6748,4471,10000⟩
theorem Ok7 {j l:ℕ} (lj:l+3<=j) (hl:l=4):HWh.Afq 909 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node WW O7 pos floor
 let _E:List Int:=[r,w,e,k,i,v,g,2 ^ l*D,2 ^ l,(r -e)/2,O7,0,a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,g/128,0,0,0,0,(k -r+w)/16,0,0,0,0,0,0,0,0,(k -r+w -16)/32]
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=Lw ft lj
 have pd:16∣(2:ℤ)^l:=show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)
 have MN:2∣(2:ℤ)^l:=dvd_trans (by decide:(2:ℤ)∣16) pd
 have gd:128∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have K2:0<g ->8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have YU (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(2:ℤ)^l=16:=by rw[hl];decide
 have AE6 (hn:(2:ℤ)^l*D<0):=(ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [ueU.value,HWh,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .have nd:=node g0
  have sh:=WW g0
  try simp only [g0,lt_self_iff_false,if_false]
  have H:0<=i:=ii
  have q:0<=v:=vn
  have W:i+v<=1:=iv
  have P:e<=1:=eu
  have Q:0<=r:=rn
  have m:0<=k+i:=LR ki
  have K:4*v-3*i<=2*k-w:=K7 so bn
  have V:8*k-4*w-34-31*i<=O7:=floor
  have F:0<=O7:=pos
  have s:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have M:16<=((2:ℤ)^l)/\ ((2:ℤ)^l)<=16:=K9 lh
  have O:r-e<=2*((r-e)/2)/\ 2*((r-e)/2)<=r-e:=L9 er
  have A:k-r+w<= -((2:ℤ)^l) \/((2:ℤ)^l)<=k-r+w \/k-r+w<=0/\ 0<=k-r+w:=Mc stp
  have C:g<=0/\ 0<=g:=Kj g0
  have U:w<=r+i:=wi
  have N:0<=w \/ -w<=k:=MZ zero
  have S:v<=0 \/2<=r/\ w<=0:=Mo ii iv vn z3
  have c:v<=0 \/0<=w \/1-w<=k:=Mx ii iv vn z3
  have B:i+v<=0 \/e<=0:=Mp ii iv vn en eu nd
  have G:r-k-w<=((2:ℤ)^l*D) \/k-r+w<=((2:ℤ)^l*D):=Md zl
  have L:0<=((2:ℤ)^l*D) \/k-r+w-16<=2*16*((k-r+w-16)/32)/\ 2*16*((k-r+w-16)/32)<=k-r+w-16:=M9 AE6 lh
  by_contra! hn
  have E:1+(955)*k+(4483)*r+(-4574)*e+(952)*w+(-4469)*g+(10005)*i+(-6748)*v+(4471)*((2:ℤ)^l*D)+(10000)*0+(909)*O7<=0:=OD hn g0
  obtain N|N:=N
  .obtain L|L:=L
   .obtain B|B:=B
    .obtain T|T:=lt_or_ge ((r-e)/2) 0
     .exact VU _E 0 T O.1 P Q
     .obtain A|A|A:=A
      .exact A05 _E 1 E H M.1 A C.1 N L P m K F
      .exact A05 _E 2 E M.1 A C.1 U B L P Q V F
      .exact A05 _E 3 E T H O.2 A.2 C.1 N B L K F
    .obtain A|A|A:=A
     .exact A05 _E 4 E H M.1 A C.1 N B L m K F
     .exact A05 _E 5 E M.1 A C.1 W U B L Q V F
     .exact A05 _E 6 E H A.1 C.1 N B L Q K F
   .obtain G|G:=G
    .obtain B|B:=B
     .obtain f|f:=lt_or_ge ((r-e)/2) 0
      .exact VU _E 0 f O.1 P Q
      .obtain A|A|A:=A
       .exact A05 _E 7 E H M.1 A C.1 N G P m K F
       .exact A05 _E 8 E f q M.1 O.2 A C.1 U B G P V
       .exact A05 _E 9 E f H O.2 A.1 C.1 N B G K F
     .obtain A|A|A:=A
      .exact A05 _E 10 E H M.1 A C.1 N B G m K F
      .exact A05 _E 11 E q M.1 A C.1 W U B G Q V
      .exact A05 _E 12 E H A.1 C.1 U N B G K F
    .obtain B|B:=B
     .obtain f|f:=lt_or_ge ((r-e)/2) 0
      .exact VU _E 0 f O.1 P Q
      .obtain A|A|A:=A
       .obtain o|o:=lt_or_ge ((r-e)/2) 8
        .exact _c7 _E 27 o q M.1 O.1 A N B P m
        .exact A05 _E 13 E o H s M.2 O.2 C.1 N B P K F
       .exact A05 _E 14 E M.1 A C.1 U B G P Q V F
       .exact A05 _E 15 E f H O.2 A.2 C.1 N B G K F
     .exact A05 _E 16 E H C.1 U N B G m K F
  .obtain G|G:=G
   .obtain B|B:=B
    .obtain T|T:=lt_or_ge ((r-e)/2) 0
     .exact VU _E 0 T O.1 P Q
     .obtain L|L:=L
      .exact A05 _E 17 E T H O.2 C.1 B G L Q K F
      .obtain A|A|A:=A
       .exact A05 _E 18 E M.1 A C.1 N B G P K V F
       .exact A05 _E 8 E T q M.1 O.2 A C.1 U B G P V
       .exact A05 _E 19 E T H O.2 A.1 C.1 B G Q K F
    .obtain L|L:=L
     .obtain S|S:=S
      .exact A05 _E 20 E H C.1 S B G L Q K F
      .exact A05 _E 21 E H C.1 W S.1 S.2 B G L F
     .obtain A|A|A:=A
      .exact A05 _E 22 E M.1 A C.1 W N B G K V F
      .exact A05 _E 11 E q M.1 A C.1 W U B G Q V
      .obtain S|S:=S
       .exact A05 _E 23 E H A.1 C.1 U S B G Q F
       .exact A05 _E 24 E H A.1 C.1 W S.1 S.2 B G F
   .obtain B|B:=B
    .obtain T|T:=lt_or_ge ((r-e)/2) 0
     .exact VU _E 0 T O.1 P Q
     .obtain L|L:=L
      .obtain A|A|A:=A
       .exact A05 _E 25 E H M.1 A C.1 N B L P K F
       .exact A05 _E 14 E M.1 A C.1 U B G P Q V F
       .exact A05 _E 26 E T H O.2 A.2 C.1 N B L K F
      .obtain A|A|A:=A
       .obtain o|o:=lt_or_ge ((r-e)/2) 8
        .exact AOc _E 4 o M.1 O.1 A N P
        .exact A05 _E 27 E o H s M.2 O.2 C.1 N B P K F
       .exact A05 _E 14 E M.1 A C.1 U B G P Q V F
       .exact A05 _E 28 E T H O.2 A.2 C.1 N B G K F
    .obtain S|S:=S
     .exact A05 _E 29 E H C.1 N S B G Q K F
     .obtain L|L:=L
      .exact A05 _E 30 E H C.1 W N S.1 B L K F
      .obtain A|A|A:=A
       .obtain c|c|c:=c
        .exact A05 _E 31 E H M.1 A C.1 N c B G K F
        .exact A0Q _E 0 E H M.1 A C.1 c B G m K F
        .obtain y|y:=lt_or_ge v 1
         .exact A0Q _E 1 E y H M.1 A C.1 S.2 c B G F
         .obtain x|x:=lt_or_ge ((r-e)/2) 9
          .exact AQJ _E 2 x M.1 O.1 A c B
          .exact A0Q _E 2 E x H s M.2 O.2 C.1 W c B K F
       .exact A0Q _E 3 E M.1 A C.1 W S.1 S.2 B G V F
       .exact A0Q _E 4 E H A.2 C.1 W S.1 S.2 B G F
 have gp:0<g:=by omega
 specialize K2 gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,X4,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .have L:0<=i:=ii
  have M:i+v<=1:=iv
  have N:0<=e:=en
  have O:0<=k+i:=LR ki
  have B:4*v-3*i<=2*k-w:=K7 so bn
  have P:8*k-4*w-34-31*i<=O7:=floor
  have C:0<=O7:=pos
  have E:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have F:16<=((2:ℤ)^l)/\ ((2:ℤ)^l)<=16:=K9 lh
  have G:8*((2:ℤ)^l)<=g:=K2
  have H:v<=e:=LI ii iv vn en ve
  have Q:g<=r:=gr
  have A:5*g<=4*r \/2*g<=w+r:=fd
  by_contra! hn
  have K:1+(955)*k+(4483)*r+(-4574)*e+(952)*w+(-4469)*g+(10005)*i+(-6748)*v+(4471)*((2:ℤ)^l*D)+(10000)*e+(909)*O7<=0:=OC hn
  obtain A|A:=A
  .exact A0Q _E 5 K E F.1 G M H A O B P C
  .exact A0Q _E 6 K L E F.1 G H Q A N B C
 .have B:0<=i:=ii
  have N:e<=1:=eu
  have O:0<=r:=rn
  have C:4*v-3*i<=2*k-w:=K7 so bn
  have E:0<=O7:=pos
  have F:16<=((2:ℤ)^l)/\ ((2:ℤ)^l)<=16:=K9 lh
  have G:8*((2:ℤ)^l)<=g:=K2
  have H:v<=e:=LI ii iv vn en ve
  have K:k<=r-w/\ r-w<=k:=Kj kn
  have L:g-((2:ℤ)^l*D)<=r+i:=lg
  have A:v<=0 \/2<=r:=N0 ii iv vn vr
  by_contra! hn
  have M:1+(955)*k+(4483)*r+(-4574)*e+(952)*w+(-4469)*g+(10005)*i+(-6748)*v+(4471)*((2:ℤ)^l*D)+(10000)*e+(909)*O7<=0:=OC hn
  obtain A|A:=A
  .exact A0Q _E 7 M B F.1 G H K.2 L A O C E
  .exact A0Q _E 8 M B F.1 G H K.2 L A N C E
 .have c:0<=i:=ii
  have o:0<=v:=vn
  have A:0<=e:=en
  have x:e<=1:=eu
  have S:4*v-3*i<=2*k-w:=K7 so bn
  have s:8*k-4*w-34-31*i<=O7:=floor
  have G:0<=O7:=pos
  have H:0<=a:=an
  have F:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have B:16<=((2:ℤ)^l)/\ ((2:ℤ)^l)<=16:=K9 lh
  have f:r-e<=2*((r-e)/2)/\ 2*((r-e)/2)<=r-e:=L9 er
  have K:k-r+w<=16*((k-r+w)/16)/\ 16*((k-r+w)/16)<=k-r+w:=OH td ii iv vn eu en
  have L:g<=8*16*(g/128)/\ 8*16*(g/128)<=g:=OH gd ii iv vn eu en
  have m:8*((2:ℤ)^l)<=g:=K2
  have M:v<=e:=LI ii iv vn en ve
  have N:w<=2*g+a-r/\ 2*g+a-r<=w:=Kj wm
  have W:w<=2*r+i-4*v:=wv
  have q:5*w<=4*g+4*r-2*e+5*i+2:=wp
  have U:0<=((2:ℤ)^l*D) \/k-r+w-16<=2*16*((k-r+w-16)/32)/\ 2*16*((k-r+w-16)/32)<=k-r+w-16:=M9 AE6 lh
  by_contra! hn
  have C:1+(955)*k+(4483)*r+(-4574)*e+(952)*w+(-4469)*g+(10005)*i+(-6748)*v+(4471)*((2:ℤ)^l*D)+(10000)*e+(909)*O7<=0:=OC hn
  obtain U|U:=U
  .exact A0Q _E 9 C c H B.1 m M N.2 W U A S G
  .obtain V|V:=lt_or_ge ((k-r+w)/16) 11
   .obtain O|O:=lt_or_ge i 1
    .obtain E|E:=lt_or_ge ((k-r+w-16)/32) 5
     .exact A0Q _E 10 C E c H F B.1 m M N.2 U.1 A S G
     .exact A0Q _E 11 V E K.1 U.2
    .exact A0Q _E 12 C V O H F B.1 K.1 m M N.2 A S G
   .obtain O|O:=lt_or_ge ((r-e)/2) 43
    .exact A0Q _E 13 C V O o H F B.1 f.1 K.2 m N.2 W x G
    .obtain E|E:=lt_or_ge i 1
     .obtain P|P:=lt_or_ge k 91
      .obtain Q|Q:=lt_or_ge (g/128) 2
       .exact A0Q _E 14 V O E P Q f.2 K.2 L.1 q A
       .exact A0Q _E 15 C E P Q o H F B.2 L.2 N.2 A S G
      .obtain Q|Q:=lt_or_ge ((k-r+w)/16) 12
       .obtain T|T:=lt_or_ge (g/128) 2
        .exact A0Q _E 16 C O E P Q T F B.2 f.2 K.1 L.1 M A s
        .exact A0Q _E 17 C Q T c H F B.2 K.1 L.2 M N.2 A S G
       .obtain T|T:=lt_or_ge (g/128) 2
        .exact A0Q _E 18 C E Q T o F B.2 K.2 L.1 W q A s
        .exact A0Q _E 19 C T c H F B.2 L.2 M N.2 W A S G
     .obtain P|P:=lt_or_ge (g/128) 2
      .exact A0Q _E 20 C V O E P F B.2 f.2 K.2 L.1 M q A G
      .exact A0Q _E 21 C E P H F B.2 L.2 M N.2 W A S G
def HWg:ueU:=⟨35516,160525,2700,35513,-160510,1000005,-176028,160513,0⟩
theorem Ok6 {j l:ℕ} (lj:l+3<=j) (hl:l=3):HWg.Afq 33334 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node WW O7 pos floor
 let _E:List Int:=[r,w,e,k,i,v,g,2 ^ l*D,2 ^ l,(r -e)/2,O7,0,a,0,0,0,g/64,0,0,0,(k -r+w)/8,0,0,0,(g -(2 ^ l*D))/8]
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=Lw ft lj
 have pd:8∣(2:ℤ)^l:=show (2:ℤ)^3∣2^l from pow_dvd_pow _ (by omega)
 have MN:2∣(2:ℤ)^l:=dvd_trans (by decide:(2:ℤ)∣8) pd
 have gd:64∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have K2:0<g ->8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have YU (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(2:ℤ)^l=8:=by rw[hl];decide
 have AE6 (hn:(2:ℤ)^l*D<0):=(ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [ueU.value,HWg,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .have nd:=node g0
  have sh:=WW g0
  try simp only [g0,lt_self_iff_false,if_false]
  have H:0<=i:=ii
  have Q:i+v<=1:=iv
  have E:0<=e:=en
  have P:0<=r:=rn
  have W:0<=k+i:=LR ki
  have L:4*v-3*i<=2*k-w:=K7 so bn
  have S:8*k-4*w-34-31*i<=O7:=floor
  have K:0<=O7:=pos
  have c:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have N:8<=((2:ℤ)^l)/\ ((2:ℤ)^l)<=8:=K9 lh
  have A:k-r+w<= -((2:ℤ)^l) \/((2:ℤ)^l)<=k-r+w \/k-r+w<=0/\ 0<=k-r+w:=Mc stp
  have F:g<=0/\ 0<=g:=Kj g0
  have V:w<=r+i:=wi
  have O:0<=w \/ -w<=k:=MZ zero
  have B:v<=0 \/2<=r/\ w<=0:=Mo ii iv vn z3
  have T:v<=0 \/0<=w \/1-w<=k:=Mx ii iv vn z3
  have C:r-k-w<=((2:ℤ)^l*D) \/k-r+w<=((2:ℤ)^l*D):=Md zl
  have M:0<=((2:ℤ)^l*D) \/k-r+w-8<=2*8*((k-r+w-8)/16)/\ 2*8*((k-r+w-8)/16)<=k-r+w-8:=M9 AE6 lh
  by_contra! hn
  have G:1+(35516)*k+(160525)*r+(2700)*e+(35513)*w+(-160510)*g+(1000005)*i+(-176028)*v+(160513)*((2:ℤ)^l*D)+(33334)*O7<=0:=OD hn g0
  obtain O|O:=O
  .obtain M|M:=M
   .obtain A|A|A:=A
    .exact A0Q _E 22 G H N.1 A F.1 O E M W L K
    .exact A0Q _E 23 G N.1 A F.1 Q V E M P S K
    .exact A0Q _E 24 G H A.1 F.1 O E M P L K
   .obtain C|C:=C
    .obtain A|A|A:=A
     .exact A0Q _E 25 G H N.1 A F.1 O C E W L K
     .obtain B|B:=B
      .obtain U|U:=lt_or_ge i 1
       .exact A0Q _E 26 G U N.1 A F.1 V B C E P S
       .exact A0Q _E 27 G U c N.2 F.1 V B C E P K
      .exact A0Q _E 28 G H N.1 A F.1 Q B.1 B.2 C E S
     .exact A0Q _E 29 G H A.1 F.1 O C E P L K
    .exact A0Q _E 30 G H F.1 V O C E W L K
  .obtain C|C:=C
   .obtain M|M:=M
    .obtain B|B:=B
     .exact A0Q _E 31 G H F.1 B C E M P L K
     .exact ApQ _E 0 G H F.1 Q B.1 B.2 C E M K
    .obtain A|A|A:=A
     .exact ApQ _E 1 G H N.1 A F.1 O C E L S K
     .obtain B|B:=B
      .obtain U|U:=lt_or_ge i 1
       .exact A0Q _E 26 G U N.1 A F.1 V B C E P S
       .exact A0Q _E 27 G U c N.2 F.1 V B C E P K
      .exact A0Q _E 28 G H N.1 A F.1 Q B.1 B.2 C E S
     .obtain B|B:=B
      .exact ApQ _E 2 G H A.1 F.1 B C E P L K
      .exact ApQ _E 3 G H A.1 F.1 Q B.1 B.2 C E K
   .obtain B|B:=B
    .exact ApQ _E 4 G H F.1 O B C E P L K
    .obtain M|M:=M
     .exact ApQ _E 5 G H F.1 Q O B.1 E M L K
     .obtain A|A|A:=A
      .obtain T|T|T:=T
       .exact ApQ _E 6 G H N.1 A F.1 O T C E L K
       .exact ApQ _E 7 G H N.1 A F.1 O T C E L K
       .exact ApQ _E 8 G H N.1 A F.1 Q T C E L K
      .exact ApQ _E 9 G H N.1 A F.1 Q B.1 B.2 C E S
      .exact ApQ _E 10 G H A.2 F.1 Q B.1 B.2 C E K
 have gp:0<g:=by omega
 specialize K2 gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,X4,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .have B:0<=i:=ii
  have C:i+v<=1:=iv
  have M:0<=k+i:=LR ki
  have N:4*v-3*i<=2*k-w:=K7 so bn
  have O:8*k-4*w-34-31*i<=O7:=floor
  have E:0<=O7:=pos
  have F:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have G:8<=((2:ℤ)^l)/\ ((2:ℤ)^l)<=8:=K9 lh
  have H:8*((2:ℤ)^l)<=g:=K2
  have K:v<=e:=LI ii iv vn en ve
  have P:g<=r:=gr
  have A:5*g<=4*r \/2*g<=w+r:=fd
  by_contra! hn
  have L:1+(35516)*k+(160525)*r+(2700)*e+(35513)*w+(-160510)*g+(1000005)*i+(-176028)*v+(160513)*((2:ℤ)^l*D)+(33334)*O7<=0:=OC hn
  obtain A|A:=A
  .exact ApQ _E 11 L B F G.1 H C K A M O E
  .exact ApQ _E 12 L B F G.1 H C K P A N E
 .have E:0<=i:=ii
  have T:i+v<=1:=iv
  have V:e<=1:=eu
  have W:0<=r:=rn
  have F:4*v-3*i<=2*k-w:=K7 so bn
  have G:0<=O7:=pos
  have H:8<=((2:ℤ)^l)/\ ((2:ℤ)^l)<=8:=K9 lh
  have O:r-e<=2*((r-e)/2)/\ 2*((r-e)/2)<=r-e:=L9 er
  have K:8*((2:ℤ)^l)<=g:=K2
  have B:v<=e:=LI ii iv vn en ve
  have C:k<=r-w/\ r-w<=k:=Kj kn
  have P:g-((2:ℤ)^l*D)<=r+i:=lg
  have A:v<=0 \/2<=r:=N0 ii iv vn vr
  have U:g-((2:ℤ)^l*D)<=8*((g-(2:ℤ)^l*D)/8)/\ 8*((g-(2:ℤ)^l*D)/8)<=g-((2:ℤ)^l*D):=OI ds gd ii iv vn eu en
  by_contra! hn
  have L:1+(35516)*k+(160525)*r+(2700)*e+(35513)*w+(-160510)*g+(1000005)*i+(-176028)*v+(160513)*((2:ℤ)^l*D)+(33334)*O7<=0:=OC hn
  obtain A|A:=A
  .exact ApQ _E 13 L E H.1 K B C.2 P A W F G
  .obtain M|M:=lt_or_ge v 1
   .exact ApQ _E 14 L M E H.1 K B C.2 P A F G
   .obtain N|N:=lt_or_ge ((r-e)/2) 1
    .exact _c1 _E 10 N O.1 A V
    .obtain Q|Q:=lt_or_ge k 3
     .exact ApQ _E 15 M N Q O.2 T B C.2 F
     .obtain S|S:=lt_or_ge ((g-(2:ℤ)^l*D)/8) 1
      .exact ApQ _E 16 L M N Q S E H.1 O.2 K B C.2 U.1 G
      .exact ApQ _E 17 L S E H.1 K T B C.2 P U.2 F G
 .have N:0<=i:=ii
  have s:0<=v:=vn
  have y:i+v<=1:=iv
  have U:0<=e:=en
  have m:e<=1:=eu
  have V:4*v-3*i<=2*k-w:=K7 so bn
  have C:0<=O7:=pos
  have E:0<=a:=an
  have K:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have A:8<=((2:ℤ)^l)/\ ((2:ℤ)^l)<=8:=K9 lh
  have L:r-e<=2*((r-e)/2)/\ 2*((r-e)/2)<=r-e:=L9 er
  have W:k-r+w<=8*((k-r+w)/8)/\ 8*((k-r+w)/8)<=k-r+w:=OH td ii iv vn eu en
  have c:g<=8*8*(g/64)/\ 8*8*(g/64)<=g:=OH gd ii iv vn eu en
  have M:8*((2:ℤ)^l)<=g:=K2
  have x:v<=e:=LI ii iv vn en ve
  have B:w<=2*g+a-r/\ 2*g+a-r<=w:=Kj wm
  have O:w<=2*r+i-4*v:=wv
  have F:5*w<=4*g+4*r-2*e+5*i+2:=wp
  have P:v<=0 \/a<=1/\ 1<=a:=N1 ii iv vn va
  have f:0<=((2:ℤ)^l*D) \/k-r+w-8<=2*8*((k-r+w-8)/16)/\ 2*8*((k-r+w-8)/16)<=k-r+w-8:=M9 AE6 lh
  by_contra! hn
  have G:1+(35516)*k+(160525)*r+(2700)*e+(35513)*w+(-160510)*g+(1000005)*i+(-176028)*v+(160513)*((2:ℤ)^l*D)+(33334)*O7<=0:=OC hn
  obtain f|f:=f
  .exact ApQ _E 18 G N E A.1 M B.2 O F f U V C
  .obtain Q|Q:=lt_or_ge i 1
   .obtain S|S:=lt_or_ge ((k-r+w)/8) 11
    .exact ApQ _E 19 G S N E K A.1 W.1 M y x B.2 V C
    .obtain T|T:=lt_or_ge ((r-e)/2) 22
     .obtain H|H:=lt_or_ge e 1
      .exact ArQ _E 4 Q T H s E A.1 L.1 M B.2 O
      .obtain o|o:=lt_or_ge ((r-e)/2) 21
       .exact ArQ _E 5 Q o E A.1 L.1 M B.2 F m
       .obtain P|P:=P
        .obtain q|q:=lt_or_ge (g/64) 2
         .exact ApQ _E 20 G S H o q N K A.2 L.2 W.2 c.1 F P C
         .exact ArQ _E 7 Q T q E L.1 c.2 B.2 F m
        .exact ApQ _E 21 G S T K A.1 L.1 W.2 M B.2 O F P.2 m C
     .obtain H|H:=lt_or_ge (g/64) 2
      .exact ApQ _E 22 G S T H N K A.2 L.2 W.2 c.1 x F U C
      .exact ApQ _E 23 G H N E K A.2 c.2 B.2 O F U V C
   .exact ApQ _E 24 G Q s E K A.2 M B.2 O U V C
set_option maxHeartbeats 14000000
def HWf:ueU:=⟨3404,4412,-2458,-381,-4397,10005,-9382,4400,0⟩
theorem Ok5 {j l:ℕ} (lj:l+3<=j) (hl:l=2):HWf.EXz 1000 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node WW O7 pos floor AB3
 let _E:List Int:=[r,w,e,k,i,v,g,2 ^ l*D,2 ^ l,(r -e)/2,O7,0,a,0,0,0,0,g/32,0,0,0,0,(k -r+w -4)/8,(k -r+w)/4,0,(g -(2 ^ l*D))/4]
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=Lw ft lj
 have pd:4∣(2:ℤ)^l:=show (2:ℤ)^2∣2^l from pow_dvd_pow _ (by omega)
 have MN:2∣(2:ℤ)^l:=dvd_trans (by decide:(2:ℤ)∣4) pd
 have gd:32∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have K2:0<g ->8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have YU (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(2:ℤ)^l=4:=by rw[hl];decide
 have AE6 (hn:(2:ℤ)^l*D<0):=(ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [ueU.value,HWf,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .have nd:=node g0
  have sh:=WW g0
  try simp only [g0,lt_self_iff_false,if_false]
  have L:0<=i:=ii
  have f:0<=v:=vn
  have m:i+v<=1:=iv
  have W:e<=1:=eu
  have T:0<=r:=rn
  have o:0<=k+i:=LR ki
  have S:4*v-3*i<=2*k-w:=K7 so bn
  have x:8*k-4*w-34-31*i<=O7:=floor
  have H:0<=O7:=pos
  have c:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have M:4<=((2:ℤ)^l)/\ ((2:ℤ)^l)<=4:=K9 lh
  have V:r-e<=2*((r-e)/2)/\ 2*((r-e)/2)<=r-e:=L9 er
  have B:k-r+w<= -((2:ℤ)^l) \/((2:ℤ)^l)<=k-r+w \/k-r+w<=0/\ 0<=k-r+w:=Mc stp
  have C:g<=0/\ 0<=g:=Kj g0
  have P:w<=r+i:=wi
  have N:0<=w \/ -w<=k:=MZ zero
  have Q:v<=0 \/2<=r/\ w<=0:=Mo ii iv vn z3
  have q:v<=0 \/0<=w \/1-w<=k:=Mx ii iv vn z3
  have A:i+v<=0 \/e<=0:=Mp ii iv vn en eu nd
  have K:r<=0 \/2<=r \/w<=0 \/2<=w \/k<=1:=N2 sh
  have F:r-k-w<=((2:ℤ)^l*D) \/k-r+w<=((2:ℤ)^l*D):=Md zl
  have G:k <= 2 \/ 1 <= r \/ w <= -1 \/ 1 <= w \/ 1 <= i \/ 1 <= v \/ 4 <= O7:=by clear * - AB3 rn g0 ii iv vn eu en;omega
  have O:0<=((2:ℤ)^l*D) \/k-r+w-4<=2*4*((k-r+w-4)/8)/\ 2*4*((k-r+w-4)/8)<=k-r+w-4:=M9 AE6 lh
  by_contra! hn
  have E:1+(3404)*k+(4412)*r+(-2458)*e+(-381)*w+(-4397)*g+(10005)*i+(-9382)*v+(4400)*((2:ℤ)^l*D)+(1000)*O7<=0:=OD hn g0
  obtain F|F:=F
  .obtain A|A:=A
   .obtain N|N:=N
    .obtain U|U:=lt_or_ge ((r-e)/2) 0
     .exact VU _E 0 U V.1 W T
     .obtain O|O:=O
      .exact ApQ _E 25 E U L V.2 C.1 N A O T S H
      .obtain B|B|B:=B
       .exact ApQ _E 26 E M.1 B C.1 N A F W o S H
       .obtain G|G|G|G|G|G|G:=G
        .exact ApQ _E 27 f M.1 B P A G
        .obtain K|K|K|K|K:=K
         .exact ApQ _E 28 K G
         .exact ApQ _E 29 E L c M.2 C.1 P A K F W H
         .exact ApQ _E 30 E M.1 B C.1 A K F G W x H
         .exact ApQ _E 31 E L c M.2 C.1 P A K F W H
         .exact AYd _E 0 f M.1 B P A K
        .exact AYd _E 1 N G
        .obtain K|K|K|K|K:=K
         .exact AYd _E 2 f P A K G
         .exact ApQ _E 29 E L c M.2 C.1 P A K F W H
         .exact AYd _E 3 K G
         .exact ApQ _E 31 E L c M.2 C.1 P A K F W H
         .exact AYd _E 0 f M.1 B P A K
        .exact AYd _E 4 f A G
        .exact AYd _E 5 L A G
        .exact AYd _E 6 E U L c M.2 V.2 C.1 P A F G T
       .exact AYd _E 7 E U L V.2 B.1 C.1 N F T S H
    .obtain U|U:=lt_or_ge ((r-e)/2) 0
     .exact VU _E 0 U V.1 W T
     .obtain O|O:=O
      .exact AYd _E 8 E U L V.2 C.1 N A O T S H
      .obtain B|B|B:=B
       .exact AYd _E 9 E L M.1 B C.1 N A F W S H
       .obtain G|G|G|G|G|G|G:=G
        .exact ApQ _E 27 f M.1 B P A G
        .obtain K|K|K|K|K:=K
         .exact ApQ _E 28 K G
         .exact ApQ _E 29 E L c M.2 C.1 P A K F W H
         .exact ApQ _E 30 E M.1 B C.1 A K F G W x H
         .exact ApQ _E 31 E L c M.2 C.1 P A K F W H
         .exact AYd _E 0 f M.1 B P A K
        .exact AYd _E 10 E U f M.1 V.2 B C.1 A F G T x
        .obtain K|K|K|K|K:=K
         .exact AYd _E 2 f P A K G
         .exact ApQ _E 29 E L c M.2 C.1 P A K F W H
         .exact AYd _E 3 K G
         .exact ApQ _E 31 E L c M.2 C.1 P A K F W H
         .exact AYd _E 0 f M.1 B P A K
        .exact AYd _E 4 f A G
        .exact AYd _E 5 L A G
        .exact AYd _E 6 E U L c M.2 V.2 C.1 P A F G T
       .exact AYd _E 11 E U L V.2 B.1 C.1 A F T S H
   .obtain O|O:=O
    .obtain Q|Q:=Q
     .exact AYd _E 12 E L C.1 Q A F O T S H
     .exact AYd _E 13 E L C.1 m Q.1 Q.2 A F O H
    .obtain B|B|B:=B
     .exact AYd _E 14 E L M.1 B C.1 m A F T S H
     .obtain Q|Q:=Q
      .obtain G|G|G|G|G|G|G:=G
       .exact AYd _E 15 E M.1 B C.1 m P A F G T H
       .exact AYd _E 16 E L c M.2 C.1 P Q A F G H
       .exact AYd _E 17 E M.1 B C.1 Q A F G T x H
       .exact AYd _E 18 E L c M.2 C.1 P Q A F G H
       .exact AYd _E 19 E c M.2 C.1 P Q A F G T H
       .exact AYd _E 20 Q G
       .exact AYd _E 21 E L c M.2 C.1 P Q A F G T
      .exact AYd _E 22 E M.1 B C.1 m Q.1 Q.2 A F x H
     .obtain Q|Q:=Q
      .exact AYd _E 23 E L B.1 C.1 P Q A F T H
      .exact AYd _E 24 E L B.1 C.1 m Q.1 Q.2 A F H
  .obtain N|N:=N
   .obtain A|A:=A
    .obtain U|U:=lt_or_ge ((r-e)/2) 0
     .exact VU _E 0 U V.1 W T
     .obtain O|O:=O
      .exact AYd _E 25 E U L V.2 C.1 P N F O S H
      .obtain B|B|B:=B
       .obtain s|s:=lt_or_ge ((r-e)/2) 2
        .exact VU _E 11 s f M.1 V.1 B N A W o
        .exact AYd _E 26 E s L c M.2 V.2 C.1 N F o S H
       .exact AYd _E 27 E U L M.1 V.2 B C.1 P A F T H
       .exact AYd _E 28 E U L V.2 B.2 C.1 N F o S H
    .obtain O|O:=O
     .exact AYd _E 29 E L C.1 N A F O T S H
     .obtain B|B|B:=B
      .obtain y|y:=lt_or_ge i 1
       .exact AYd _E 30 E y M.1 B C.1 N A F o S H
       .exact AYd _E 31 E y M.1 B C.1 m N A F o H
      .exact Bm3 _E 0 E L M.1 B C.1 m P N A F H
      .exact Bm3 _E 1 E B.2 C.1 N A F T o S H
   .obtain A|A:=A
    .obtain U|U:=lt_or_ge ((r-e)/2) 0
     .exact VU _E 0 U V.1 W T
     .obtain O|O:=O
      .exact AYd _E 8 E U L V.2 C.1 N A O T S H
      .obtain B|B|B:=B
       .obtain s|s:=lt_or_ge ((r-e)/2) 2
        .exact VU _E 21 s M.1 V.1 B N W
        .exact Bm3 _E 2 E s L c M.2 V.2 C.1 N A F S H
       .exact AYd _E 27 E U L M.1 V.2 B C.1 P A F T H
       .exact Bm3 _E 3 E U L V.2 B.2 C.1 N A F S H
    .obtain Q|Q:=Q
     .exact Bm3 _E 4 E L C.1 N Q A F T S H
     .obtain O|O:=O
      .exact Bm3 _E 5 E L C.1 m N Q.1 A O S H
      .obtain B|B|B:=B
       .obtain q|q|q:=q
        .exact Bm3 _E 6 E L M.1 B C.1 N q A F S H
        .exact Bm3 _E 7 E L M.1 B C.1 N q A F S H
        .exact Bm3 _E 8 E L M.1 B C.1 m q A F S H
       .exact Bm3 _E 9 E L M.1 B C.1 m Q.1 Q.2 A F H
       .exact Bm3 _E 10 E L B.2 C.1 m Q.1 Q.2 A F H
 have gp:0<g:=by omega
 specialize K2 gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,X4,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .have L:0<=i:=ii
  have M:i+v<=1:=iv
  have B:e<=1:=eu
  have N:0<=k+i:=LR ki
  have C:4*v-3*i<=2*k-w:=K7 so bn
  have O:8*k-4*w-34-31*i<=O7:=floor
  have E:0<=O7:=pos
  have F:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have G:4<=((2:ℤ)^l)/\ ((2:ℤ)^l)<=4:=K9 lh
  have H:8*((2:ℤ)^l)<=g:=K2
  have P:v<=e:=LI ii iv vn en ve
  have Q:g<=r:=gr
  have A:2*g<=w+r \/2*g-i<=r:=X4
  by_contra! hn
  have K:1+(3404)*k+(4412)*r+(-2458)*e+(-381)*w+(-4397)*g+(10005)*i+(-9382)*v+(4400)*((2:ℤ)^l*D)+(1000)*O7<=0:=OC hn
  obtain A|A:=A
  .exact Bm3 _E 11 K L F G.1 H P Q A B C E
  .exact Bm3 _E 12 K F G.1 H M A B N C O E
 .have Q:0<=i:=ii
  have q:0<=v:=vn
  have S:i+v<=1:=iv
  have F:e<=1:=eu
  have o:0<=r:=rn
  have B:4*v-3*i<=2*k-w:=K7 so bn
  have G:0<=O7:=pos
  have H:4<=((2:ℤ)^l)/\ ((2:ℤ)^l)<=4:=K9 lh
  have C:r-e<=2*((r-e)/2)/\ 2*((r-e)/2)<=r-e:=L9 er
  have K:8*((2:ℤ)^l)<=g:=K2
  have V:v<=e:=LI ii iv vn en ve
  have A:k<=r-w/\ r-w<=k:=Kj kn
  have O:g-((2:ℤ)^l*D)<=r+i:=lg
  have L:v<=0 \/2<=r:=N0 ii iv vn vr
  have T:g-((2:ℤ)^l*D)<=4*((g-(2:ℤ)^l*D)/4)/\ 4*((g-(2:ℤ)^l*D)/4)<=g-((2:ℤ)^l*D):=OI ds gd ii iv vn eu en
  by_contra! hn
  have M:1+(3404)*k+(4412)*r+(-2458)*e+(-381)*w+(-4397)*g+(10005)*i+(-9382)*v+(4400)*((2:ℤ)^l*D)+(1000)*O7<=0:=OC hn
  obtain U|U:=lt_or_ge ((r-e)/2) 0
  .exact VU _E 0 U C.1 F o
  .obtain L|L:=L
   .obtain N|N:=lt_or_ge e 1
    .exact Bm3 _E 13 M N Q H.1 K A.2 O L o B G
    .obtain E|E:=lt_or_ge i 1
     .obtain P|P:=lt_or_ge k 1
      .exact _c1 _E 5 U N E P q C.2 A.2 B
      .exact Bm3 _E 14 M P Q H.1 K A.1 O L F B G
     .exact Bm3 _E 15 M U E H.1 C.2 K A.2 O L F B G
   .obtain N|N:=lt_or_ge i 1
    .obtain E|E:=lt_or_ge ((r-e)/2) 1
     .exact _c1 _E 10 E C.1 L F
     .obtain P|P:=lt_or_ge v 1
      .exact Bm3 _E 16 M E P Q H.1 C.2 K A.2 O F B G
      .obtain W|W:=lt_or_ge k 3
       .exact _c1 _E 14 N E P W C.2 V A.2 B
       .obtain c|c:=lt_or_ge ((g-(2:ℤ)^l*D)/4) 1
        .exact Bm3 _E 17 M E W c Q H.1 C.2 K S V A.1 T.1 G
        .obtain f|f:=lt_or_ge ((r-e)/2) 2
         .exact _c1 _E 16 N c f C.1 O T.2 F
         .obtain m|m:=lt_or_ge ((g-(2:ℤ)^l*D)/4) 2
          .exact Bm3 _E 18 M f m Q H.1 C.2 K S V A.2 T.1 B G
          .exact Bm3 _E 19 M m Q H.1 K S A.2 O T.2 F B G
    .exact Bm3 _E 20 M N H.1 K S A.2 O L F B G
 .have M:0<=i:=ii
  have s:0<=v:=vn
  have xa:i+v<=1:=iv
  have xb:0<=e:=en
  have N:e<=1:=eu
  have H:4*v-3*i<=2*k-w:=K7 so bn
  have E:0<=O7:=pos
  have O:0<=a:=an
  have F:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have B:4<=((2:ℤ)^l)/\ ((2:ℤ)^l)<=4:=K9 lh
  have f:r-e<=2*((r-e)/2)/\ 2*((r-e)/2)<=r-e:=L9 er
  have V:k-r+w<=4*((k-r+w)/4)/\ 4*((k-r+w)/4)<=k-r+w:=OH td ii iv vn eu en
  have P:g<=8*4*(g/32)/\ 8*4*(g/32)<=g:=OH gd ii iv vn eu en
  have m:8*((2:ℤ)^l)<=g:=K2
  have x:v<=e:=LI ii iv vn en ve
  have C:w<=2*g+a-r/\ 2*g+a-r<=w:=Kj wm
  have W:w<=2*r+i-4*v:=wv
  have o:5*w<=4*g+4*r-2*e+5*i+2:=wp
  have G:v<=0 \/a<=1/\ 1<=a:=N1 ii iv vn va
  have S:0<=((2:ℤ)^l*D) \/k-r+w-4<=2*4*((k-r+w-4)/8)/\ 2*4*((k-r+w-4)/8)<=k-r+w-4:=M9 AE6 lh
  by_contra! hn
  have A:1+(3404)*k+(4412)*r+(-2458)*e+(-381)*w+(-4397)*g+(10005)*i+(-9382)*v+(4400)*((2:ℤ)^l*D)+(1000)*O7<=0:=OC hn
  obtain S|S:=S
  .exact Bm3 _E 21 A M O B.1 m C.2 W o S N H E
  .obtain q|q:=lt_or_ge ((k-r+w)/4) 11
   .obtain K|K:=lt_or_ge ((k-r+w-4)/8) 5
    .obtain Q|Q:=lt_or_ge i 1
     .obtain U|U:=lt_or_ge e 1
      .exact Bm3 _E 22 A K U M O F B.1 m x C.2 S.1 H E
      .obtain c|c:=lt_or_ge ((r-e)/2) 12
       .exact _c1 _E 24 K Q c s O B.1 f.1 m C.2 S.1 N H
       .obtain G|G:=G
        .obtain L|L:=lt_or_ge (g/32) 2
         .exact Bm3 _E 23 A U c L M O F B.2 f.2 P.1 C.2 G H E
         .exact Bm3 _E 24 A K L M O F B.2 P.2 C.2 G S.1 N H E
        .exact Bm3 _E 25 A K M F B.1 m xa C.2 G.2 S.1 N H E
     .exact Bm3 _E 26 A K Q O F B.1 m xa C.2 S.1 N H E
    .exact _c1 _E 31 q K V.1 S.2
   .obtain K|K:=lt_or_ge i 1
    .obtain Q|Q:=lt_or_ge ((r-e)/2) 11
     .exact _c2 _E 0 K Q O B.1 f.1 m C.2 o N
     .obtain U|U:=lt_or_ge k 23
      .obtain c|c:=lt_or_ge (g/32) 2
       .exact _c2 _E 1 q K Q U c f.2 V.2 P.1 o xb
       .exact _c2 _E 2 q K U c s O V.2 P.2 C.2 H
      .obtain G|G:=G
       .obtain T|T:=lt_or_ge (g/32) 2
        .exact Bm3 _E 27 A Q U T M F B.2 f.2 P.1 x o G E
        .obtain L|L:=lt_or_ge e 1
         .exact Bm3 _E 28 A T L M s O F B.2 P.2 C.2 W H E
         .obtain y|y:=lt_or_ge ((k-r+w)/4) 22
          .exact Bm3 _E 29 A T y M O F B.2 V.1 P.2 C.2 G N H E
          .exact Bm3 _E 30 A y M O F B.2 V.2 C.2 W o N H E
       .obtain T|T:=lt_or_ge v 1
        .obtain L|L:=lt_or_ge (g/32) 2
         .exact Bm3 _E 31 A Q U T L M F B.2 f.2 P.1 x C.1 G.1 E
         .exact BJ4 _E 0 A T L M F B.2 P.2 C.2 o G.2 N H E
        .obtain L|L:=lt_or_ge (g/32) 2
         .exact BJ4 _E 1 A q T L M F B.2 V.2 P.1 C.2 W G.2 N E
         .exact BJ4 _E 2 A T L M F B.2 P.2 C.2 W G.2 N H E
    .obtain Q|Q:=lt_or_ge (g/32) 2
     .exact BJ4 _E 3 A q K Q s O F B.2 V.2 P.1 C.2 W N E
     .exact BJ4 _E 4 A K Q s O F B.2 P.2 C.2 W N H E
set_option maxHeartbeats 3500000 in
theorem ONN {j l:ℕ} {i b v k r e w g a z u n D:ℤ}
 (ft:Frame j l i b v k r e w g a z u n D) (lj:l+3<=j) (hl:l=1)
 (node:g=0 ->(i=1 \/v=1) ->e=0)
 (WW:g=0 ->r=1 ->w=1 ->k<=1):
 0<=39*k+39*r-77*e-7*w-36*g+100*i-100*v+39*((2:ℤ)^l*D)+65*b:=by
 let _E:List Int:=[r,w,e,k,i,v,g,0,0,0,0,0,a,b,D]
 obtain ⟨_,lo,gd,_,td,_,neg⟩:=Lw ft lj
 have AEK:(2:ℤ)^l=2:=by simp [hl]
 rw[AEK] at lo gd td neg ⊢
 have cases:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft
 let rh:=(r-e)/2
 let gh:=g/16
 let th:=(k-r+w)/2
 let zh:=(k-r+w-2)/4
 have dlo:-1<=D:=OC lo
 have re:r-e=2*rh:=by clear * - er; unfold rh; omega
 have gt:g=16*gh:=by clear * - gd; unfold gh; omega
 have t2:k-r+w=2*th:=by clear * - td; unfold th; omega
 have t4:0<=D\/k-r+w=4*zh+2:=by
  rcases le_or_gt 0 D with h|h
  .exact .inl h
  .have div:4∣k-r+w-2:=by have z:2*D<0:=by omega
                          exact (neg z).2
   right
   clear * - div
   unfold zh
   omega
 clear neg
 simp only[cond_true] at cases
 try rw[AEK] at cases
 by_contra! h
 have A:39*k+39*r-77*e-7*w-36*g+100*i-100*v+78*D+65*b<=-1:=OC h
 rcases cases with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .have sh:=WW g0
  have nh:=node g0
  have nd:i+v=0\/e=0:=OF nh ii iv vn
  have zw:0<=w∨-w<=k:=OC zero
  have zv:v=0\/2<=r/\w<=0:=OF z3 vn iv ii
  have zk:v=0\/0<=w\/1-w<=k:=OF z3 vn iv ii
  have zd:r-k-w<=2*D\/k-r+w<=2*D:=OC zl
  have sk:r=0\/2<=r\/w<=0\/2<=w\/k<=1:=OD sh rn
  obtain nd|nd:=nd
  .obtain h1|h1:=lt_or_ge rh 0
   .exact BJ4 [r,0,e,0,0,0,0,0,0,0,0,0,0,0,0,rh] 5 eu rn re h1
   .obtain zd|zd:=zd
    .obtain t4|t4:=t4
     .obtain h4|h4:=lt_or_ge e 1
      .exact BJ4 _E 6 ii bn rn so A g0 nd zd t4 h4
      .obtain h5|h5:=lt_or_ge th 0
       .exact BJ4 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh,0,0,th] 7 ii bn eu ki re t2 A g0 nd h1 zd h5
       .obtain h6|h6:=lt_or_ge D 1
        .obtain h7|h7:=lt_or_ge k 1
         .exact BJ4 [r,w,e,k,i,v,0,0,0,0,0,0,0,b,0,rh,0,0,th] 8 bn vn so re t2 nd h1 h4 h5 h7
         .obtain h8|h8:=lt_or_ge th 1
          .exact BJ4 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh,0,0,th] 9 ii bn eu re t2 A g0 nd h1 t4 h7 h8
          .exact BJ4 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh,0,0,th] 10 ii bn eu re t2 A g0 wi nd h1 t4 h8
        .exact BJ4 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh,0,0,th] 11 ii bn eu so re t2 A g0 nd h1 h5 h6
     .obtain h4|h4:=lt_or_ge e 1
      .exact BJ4 _E 12 ii bn rn A g0 wi nd zd h4
      .obtain h5|h5:=lt_or_ge th 0
       .exact BJ4 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh,0,0,th] 7 ii bn eu ki re t2 A g0 nd h1 zd h5
       .obtain h6|h6:=lt_or_ge zh 0
        .exact BJ4 [r,w,0,k,0,0,0,0,0,0,0,0,0,0,0,0,0,0,th,0,0,0,0,0,0,0,0,0,0,0,0,zh] 13 t2 t4 h5 h6
        .obtain sk|sk|sk|sk|sk:=sk
         .exact BJ4 [r,0,e,0,0,0,0,0,0,0,0,0,0,0,0,rh] 14 re h1 h4 sk
         .obtain h8|h8:=lt_or_ge rh 1
          .exact BJ4 [r,0,e,0,0,0,0,0,0,0,0,0,0,0,0,rh] 15 eu re sk h8
          .exact BJ4 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh] 16 ii bn eu re A g0 wi nd zd h8
         .exact BJ4 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh] 17 ii bn re A g0 nd h1 zd h4 sk
         .obtain h8|h8:=lt_or_ge rh 1
          .exact BJ4 [r,w,e,0,i,v,0,0,0,0,0,0,0,0,0,rh] 18 vn eu re wi nd sk h8
          .exact BJ4 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh] 16 ii bn eu re A g0 wi nd zd h8
         .exact BJ4 [r,w,0,k,i,v,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,zh] 19 vn wi nd t4 h6 sk
    .obtain zw|zw:=zw
     .obtain t4|t4:=t4
      .obtain h5|h5:=lt_or_ge e 1
       .exact BJ4 _E 20 ii bn rn so A g0 zd zw t4 h5
       .obtain h6|h6:=lt_or_ge th 0
        .exact BJ4 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,0,0,0,th] 21 bn eu ki so t2 A g0 nd zw t4 h6
        .obtain h7|h7:=lt_or_ge D 1
         .obtain h8|h8:=lt_or_ge k 1
          .exact BJ4 [r,w,e,k,i,v,0,0,0,0,0,0,0,b,0,rh,0,0,th] 8 bn vn so re t2 nd h1 h5 h6 h8
          .exact BJ4 _E 22 ii bn eu A g0 nd zd zw h8
         .exact BJ4 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh,0,0,th] 11 ii bn eu so re t2 A g0 nd h1 h6 h7
      .obtain h5|h5:=lt_or_ge e 1
       .exact BJ4 _E 23 bn ki so A g0 nd zd zw h5
       .obtain h6|h6:=lt_or_ge th 0
        .obtain h7|h7:=lt_or_ge rh 1
         .exact BJ4 [r,w,e,k,i,v,0,0,0,0,0,0,0,0,0,rh,0,0,th] 24 vn eu ki re t2 nd zw h6 h7
         .obtain h8|h8:=lt_or_ge th (-1:ℤ)
          .exact BJ4 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,0,0,0,th] 25 bn eu ki so dlo t2 A g0 nd zw h8
          .obtain h9|h9:=lt_or_ge D 0
           .obtain TD|TD:=lt_or_ge k 1
            .exact BJ4 [r,w,e,k,i,v,0,0,0,0,0,0,0,b,0,rh,0,0,th] 26 bn vn so re t2 nd h5 h7 h8 TD
            .exact BJ4 _E 22 ii bn eu A g0 nd zd zw TD
           .exact BJ4 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh,0,0,th] 27 ii bn eu so re t2 A g0 nd h7 h8 h9
        .obtain h7|h7:=lt_or_ge zh 0
         .exact BJ4 [r,w,0,k,0,0,0,0,0,0,0,0,0,0,0,0,0,0,th,0,0,0,0,0,0,0,0,0,0,0,0,zh] 13 t2 t4 h6 h7
         .exact BJ4 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,zh] 28 ii bn eu re A g0 wi nd h1 zd t4 h7
     .obtain t4|t4:=t4
      .obtain h5|h5:=lt_or_ge e 1
       .exact BJ4 _E 29 ii bn so A g0 nd zd zw h5
       .obtain h6|h6:=lt_or_ge th 0
        .exact BJ4 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,0,0,0,th] 30 ii bn eu so t2 A g0 nd zw t4 h6
        .obtain h7|h7:=lt_or_ge D 1
         .obtain h8|h8:=lt_or_ge k 1
          .exact BJ4 [r,w,e,k,i,v,0,0,0,0,0,0,0,b,0,rh,0,0,th] 8 bn vn so re t2 nd h1 h5 h6 h8
          .exact BJ4 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh] 31 ii bn eu re A g0 nd h1 zd t4 h8
         .exact BJ4 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh,0,0,th] 11 ii bn eu so re t2 A g0 nd h1 h6 h7
      .obtain h5|h5:=lt_or_ge e 1
       .exact BJ4 _E 29 ii bn so A g0 nd zd zw h5
       .obtain h6|h6:=lt_or_ge th 0
        .obtain h7|h7:=lt_or_ge rh 1
         .exact BkS [r,w,e,k,0,0,0,0,0,0,0,0,0,0,0,rh,0,0,th] 0 eu re t2 zw h6 h7
         .obtain h8|h8:=lt_or_ge th (-1:ℤ)
          .exact BkS [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,0,0,0,th] 1 ii bn eu so dlo t2 A g0 nd zw h8
          .obtain h9|h9:=lt_or_ge D 0
           .obtain TD|TD:=lt_or_ge k 1
            .exact BJ4 [r,w,e,k,i,v,0,0,0,0,0,0,0,b,0,rh,0,0,th] 26 bn vn so re t2 nd h5 h7 h8 TD
            .exact BkS [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh] 2 ii bn eu dlo re A g0 nd zd h7 TD
           .exact BJ4 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh,0,0,th] 27 ii bn eu so re t2 A g0 nd h7 h8 h9
        .obtain h7|h7:=lt_or_ge zh 0
         .exact BJ4 [r,w,0,k,0,0,0,0,0,0,0,0,0,0,0,0,0,0,th,0,0,0,0,0,0,0,0,0,0,0,0,zh] 13 t2 t4 h6 h7
         .exact BJ4 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,zh] 28 ii bn eu re A g0 wi nd h1 zd t4 h7
  .obtain zd|zd:=zd
   .obtain t4|t4:=t4
    .obtain zv|zv:=zv
     .exact BkS _E 3 ii bn rn so A g0 nd zd t4 zv
     .exact BkS _E 4 ii bn iv so A g0 nd zd t4 zv.1
    .obtain zv|zv:=zv
     .exact BkS _E 5 ii bn rn A g0 wi nd zd zv
     .exact BkS _E 6 ii bn iv A g0 nd zd zv.1 zv.2
   .obtain t4|t4:=t4
    .obtain zw|zw:=zw
     .exact BkS _E 7 ii bn rn so A g0 nd zd t4 zw
     .obtain zv|zv:=zv
      .exact BkS _E 8 ii bn so A g0 nd zd zw zv
      .exact BkS _E 9 ii bn iv so A g0 nd t4 zw zv.1
    .obtain zw|zw:=zw
     .obtain zv|zv:=zv
      .exact BkS _E 10 bn ki so A g0 nd zd zw zv
      .exact BkS _E 11 bn ki so dlo A g0 nd zd zw zv.1
     .obtain zv|zv:=zv
      .exact BkS _E 8 ii bn so A g0 nd zd zw zv
      .obtain zk|zk|zk:=zk
       .exact BkS _E 12 ii bn so dlo A g0 nd zw zv.1 zk
       .exact BkS _E 13 ii bn so dlo A g0 nd zd zv.1 zk
       .exact BkS _E 14 ii bn iv so A g0 nd zd zk
 have gp:16<=g:=OD ge gd
 have ve:v<=e:=OF ve iv ii en
 rcases ht with ⟨gr,X4,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .omega
 .have rv:v=0\/2<=r:=OF vr vn iv ii
  obtain h0|h0:=lt_or_ge rh 0
  .exact BJ4 [r,0,e,0,0,0,0,0,0,0,0,0,0,0,0,rh] 5 eu rn re h0
  .obtain h1|h1:=lt_or_ge e 1
   .exact BkS _E 15 ii bn rn so A gp ve kn lg h1
   .obtain h2|h2:=lt_or_ge D 8
    .obtain h3|h3:=lt_or_ge k 0
     .exact BkS [r,w,e,k,i,v,0,0,0,0,0,0,0,b,0,rh] 16 bn vn iv so re kn h0 h1 h3
     .obtain rv|rv:=rv
      .obtain h5|h5:=lt_or_ge i 1
       .obtain h6|h6:=lt_or_ge rh 1
        .exact BkS [r,0,e,0,i,0,g,0,0,0,0,0,0,0,D,rh] 17 eu re gp lg h2 h5 h6
        .obtain h7|h7:=lt_or_ge D 7
         .exact BkS _E 18 ii bn eu so A gp kn lg rv h7
         .obtain h8|h8:=lt_or_ge gh 2
          .exact BkS [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh,0,0,0,0,0,gh] 19 ii bn eu so re gt A kn rv h6 h7 h8
          .exact BkS [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,0,0,0,0,0,0,gh] 20 ii bn eu so gt A kn lg h2 rv h8
       .exact BkS _E 21 bn eu so A gp lg h3 rv h5
      .obtain h5|h5:=lt_or_ge i 1
       .obtain h6|h6:=lt_or_ge rh 1
        .exact BJ4 [r,0,e,0,0,0,0,0,0,0,0,0,0,0,0,rh] 15 eu re rv h6
        .obtain h7|h7:=lt_or_ge D 7
         .obtain h8|h8:=lt_or_ge v 1
          .exact BkS _E 22 ii bn eu so A gp kn lg h7 h8
          .obtain h9|h9:=lt_or_ge rh 2
           .exact BkS [r,0,e,0,i,0,g,0,0,0,0,0,0,0,D,rh] 23 eu re gp lg h5 h7 h9
           .obtain TD|TD:=lt_or_ge D 6
            .obtain Qr|Qr:=lt_or_ge rh 3
             .exact BkS [r,0,e,0,i,0,g,0,0,0,0,0,0,0,D,rh] 24 eu re gp lg h5 TD Qr
             .obtain UJ|UJ:=lt_or_ge D 5
              .obtain yR|yR:=lt_or_ge rh 4
               .exact BkS [r,0,e,0,i,0,g,0,0,0,0,0,0,0,D,rh] 25 eu re gp lg h5 UJ yR
               .exact BkS [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh] 26 ii bn iv eu so re A gp kn lg yR
              .obtain yR|yR:=lt_or_ge gh 2
               .exact BkS [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh,0,0,0,0,0,gh] 27 ii bn eu so re gt A ve kn Qr UJ yR
               .exact BkS [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,0,0,0,0,0,0,gh] 28 ii bn eu so gt A ve kn lg TD yR
            .obtain Qr|Qr:=lt_or_ge gh 2
             .exact BkS [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh,0,0,0,0,0,gh] 29 ii bn eu so re gt A ve kn h9 TD Qr
             .exact BkS [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,0,0,0,0,0,0,gh] 30 ii bn eu so gt A ve kn lg h7 Qr
         .obtain h8|h8:=lt_or_ge gh 2
          .obtain h9|h9:=lt_or_ge v 1
           .exact BkS [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh,0,0,0,0,0,gh] 31 ii bn eu so re gt A kn h6 h7 h8 h9
           .obtain TD|TD:=lt_or_ge k 3
            .exact BGK [r,w,e,k,i,v,0,0,0,0,0,0,0,b,0,rh] 0 bn so re kn h1 h5 h6 h9 TD
            .exact BGK [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh,0,0,0,0,0,gh] 1 ii bn iv eu re gt A kn h6 h7 h8 TD
          .exact BGK [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,0,0,0,0,0,0,gh] 2 ii bn eu so gt A ve kn lg h2 h8
       .exact BGK _E 3 bn iv eu so A gp lg h3 h5
    .obtain h3|h3:=lt_or_ge gh 2
     .obtain rv|rv:=rv
      .exact BGK [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh,0,0,0,0,0,gh] 4 ii bn eu so re gt A kn h0 h2 h3 rv
      .exact BGK [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,0,0,0,0,0,0,gh] 5 ii bn iv eu so gt A kn h2 h3 rv
     .obtain rv|rv:=rv
      .exact BGK [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh,0,0,0,0,0,gh] 6 ii bn eu so re gt A kn lg h0 h3 rv
      .obtain h5|h5:=lt_or_ge i 1
       .obtain h6|h6:=lt_or_ge v 1
        .exact BGK [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,0,0,0,0,0,0,gh] 7 ii bn eu so gt A kn lg h3 rv h6
        .obtain h7|h7:=lt_or_ge rh 1
         .exact BJ4 [r,0,e,0,0,0,0,0,0,0,0,0,0,0,0,rh] 15 eu re rv h7
         .exact BGK [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh,0,0,0,0,0,gh] 8 ii bn eu so re gt A ve kn lg h3 h7
       .exact BGK [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,0,0,0,0,0,0,gh] 9 bn iv eu so gt A kn lg h3 rv h5
 .have va:v=0\/a=1:=OF va vn iv ii
  obtain t4|t4:=t4
  .exact BGK _E 10 ii bn eu so an A gp wm wv wp t4
  .obtain h1|h1:=lt_or_ge rh 5
   .exact BGK [r,w,e,0,i,v,g,0,0,0,0,0,a,0,0,rh] 11 vn iv eu an re gp wm wv h1
   .obtain h2|h2:=lt_or_ge i 1
    .obtain h3|h3:=lt_or_ge e 1
     .exact BGK _E 12 ii bn vn so an dlo A gp wm wv h3
     .obtain h4|h4:=lt_or_ge th 11
      .obtain h5|h5:=lt_or_ge rh 6
       .exact BGK [r,w,e,k,i,v,g,0,0,0,0,0,a,b,0,rh,0,0,th] 13 bn vn eu so an re t2 gp wm h2 h4 h5
       .obtain va|va:=va
        .obtain h7|h7:=lt_or_ge th 10
         .exact BGK [r,w,e,k,i,v,g,0,0,0,0,0,a,b,D,rh,0,0,th] 14 ii bn eu so an dlo re t2 A wm h5 va h7
         .obtain h8|h8:=lt_or_ge zh 5
          .exact BGK [r,w,0,k,0,0,0,0,0,0,0,0,0,0,0,0,0,0,th,0,0,0,0,0,0,0,0,0,0,0,0,zh] 15 t2 t4 h7 h8
          .exact BGK [r,w,0,k,0,0,0,0,0,0,0,0,0,0,0,0,0,0,th,0,0,0,0,0,0,0,0,0,0,0,0,zh] 16 t2 t4 h4 h8
        .exact BGK [r,w,e,k,i,v,g,0,0,0,0,0,a,b,D,rh,0,0,th] 17 ii bn iv eu so dlo re t2 A wm h4 h5 va
      .obtain va|va:=va
       .obtain h6|h6:=lt_or_ge gh 2
        .obtain h7|h7:=lt_or_ge D 0
         .obtain h8|h8:=lt_or_ge k 12
          .exact BGK [r,w,e,k,i,0,g,0,0,0,0,0,0,0,0,rh,0,0,th,0,0,gh] 18 re gt t2 wp h1 h2 h3 h4 h6 h8
          .exact BGK [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh,0,0,0,0,0,gh] 19 ii bn eu dlo re gt A wp h1 va h6 h8
         .exact BGK [r,w,e,k,i,v,g,0,0,0,0,0,a,b,D,0,0,0,th] 20 ii bn eu so an t2 A wm wv wp h4 h7
        .exact BGK [r,w,e,k,i,v,g,0,0,0,0,0,a,b,D,0,0,0,0,0,0,gh] 21 ii bn eu so an dlo gt A wm wv wp h6
       .obtain h6|h6:=lt_or_ge v 1
        .obtain h7|h7:=lt_or_ge rh 6
         .exact BGK [r,w,e,0,i,0,g,0,0,0,0,0,a,0,0,rh] 22 eu re gp wm wp h2 va h7
         .obtain h8|h8:=lt_or_ge th 13
          .exact BGK [r,w,e,k,i,v,g,0,0,0,0,0,a,b,D,rh,0,0,th] 23 ii bn eu so dlo re t2 A wm va h6 h7 h8
          .exact BGK [r,w,e,k,i,v,g,0,0,0,0,0,a,b,D,0,0,0,th] 24 ii bn eu so dlo t2 A wm wp va h6 h8
        .obtain h7|h7:=lt_or_ge rh 6
         .exact BGK [r,w,e,0,i,v,g,0,0,0,0,0,a,0,0,rh] 25 eu re gp wm wv h2 va h6 h7
         .obtain h8|h8:=lt_or_ge gh 2
          .exact BGK [r,w,e,k,i,v,g,0,0,0,0,0,a,b,D,rh,0,0,th,0,0,gh] 26 ii bn eu dlo re gt t2 A ve wm h4 va h7 h8
          .exact BGK [r,w,e,k,i,v,g,0,0,0,0,0,a,b,D,0,0,0,0,0,0,gh] 27 ii bn eu so dlo gt A wm wv va h6 h8
    .obtain h3|h3:=lt_or_ge th 10
     .exact BGK [r,w,e,k,i,v,g,0,0,0,0,0,a,b,D,0,0,0,th] 28 bn iv eu so an dlo t2 A gp wm h2 h3
     .obtain h4|h4:=lt_or_ge e 1
      .exact BGK _E 29 bn vn so an dlo A gp wm wv h2 h4
      .obtain h5|h5:=lt_or_ge zh 5
       .exact BGK [r,w,0,k,0,0,0,0,0,0,0,0,0,0,0,0,0,0,th,0,0,0,0,0,0,0,0,0,0,0,0,zh] 15 t2 t4 h3 h5
       .obtain h6|h6:=lt_or_ge gh 2
        .exact BGK [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh,0,0,0,0,0,gh,0,0,0,0,0,0,0,0,0,zh] 30 bn eu so dlo re gt A wv t4 h1 h2 h5 h6
        .exact BGK [r,w,e,k,i,v,g,0,0,0,0,0,a,b,D,0,0,0,0,0,0,gh] 31 bn eu so an dlo gt A wm wv wp h2 h6
def HWj:ueU:=⟨4245,6441,-3179,-130,-6426,10005,2,6429,0⟩
theorem Ok9 {j l:ℕ} (lj:l+3<=j) (hl:l=1):HWj.EXz 1094 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node WW O7 pos floor AB3
 let _E:List Int:=[r,w,e,k,i,v,g,2 ^ l*D,2 ^ l,(r -e)/2,O7,0,a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,g/16,0,0,0,0,(g -(2 ^ l*D))/2,(k -r+w -2)/4,(k -r+w)/2]
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=Lw ft lj
 have pd:2∣(2:ℤ)^l:=show (2:ℤ)^1∣2^l from pow_dvd_pow _ (by omega)
 have MN:2∣(2:ℤ)^l:=dvd_trans (by decide:(2:ℤ)∣2) pd
 have gd:16∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have K2:0<g ->8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have YU (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(2:ℤ)^l=2:=by rw[hl];decide
 have AE6 (hn:(2:ℤ)^l*D<0):=(ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [ueU.value,HWj,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .have nd:=node g0
  have sh:=WW g0
  try simp only [g0,lt_self_iff_false,if_false]
  have O:0<=i:=ii
  have B:0<=v:=vn
  have s:i+v<=1:=iv
  have U:e<=1:=eu
  have P:0<=r:=rn
  have V:0<=k+i:=LR ki
  have K:0<=O7:=pos
  have Q:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have L:2<=((2:ℤ)^l)/\ ((2:ℤ)^l)<=2:=K9 lh
  have S:r-e<=2*((r-e)/2)/\ 2*((r-e)/2)<=r-e:=L9 er
  have F:k-r+w<= -((2:ℤ)^l) \/((2:ℤ)^l)<=k-r+w \/k-r+w<=0/\ 0<=k-r+w:=Mc stp
  have G:g<=0/\ 0<=g:=Kj g0
  have N:w<=r+i:=wi
  have T:0<=w \/ -w<=k:=MZ zero
  have f:v<=0 \/2<=r/\ w<=0:=Mo ii iv vn z3
  have E:i+v<=0 \/e<=0:=Mp ii iv vn en eu nd
  have M:r<=0 \/2<=r \/w<=0 \/2<=w \/k<=1:=N2 sh
  have C:r-k-w<=((2:ℤ)^l*D) \/k-r+w<=((2:ℤ)^l*D):=Md zl
  have A:k <= 1 \/ 1 <= r \/ w <= -1 \/ 1 <= w \/ 1 <= i \/ 1 <= v \/ 4 <= O7:=by clear * - AB3 rn g0 ii iv vn eu en;omega
  have W:0<=((2:ℤ)^l*D) \/k-r+w-2<=2*2*((k-r+w-2)/4)/\ 2*2*((k-r+w-2)/4)<=k-r+w-2:=M9 AE6 lh
  by_contra! hn
  have H:1+(4245)*k+(6441)*r+(-3179)*e+(-130)*w+(-6426)*g+(10005)*i+(2)*v+(6429)*((2:ℤ)^l*D)+(1094)*O7<=0:=OD hn g0
  obtain T|T:=T
  .obtain W|W:=W
   .obtain E|E:=E
    .obtain c|c:=lt_or_ge ((r-e)/2) 0
     .exact VU _E 0 c S.1 U P
     .exact Akz _E 0 H c O B S.2 G.1 N W P V K
    .exact Akz _E 1 H O B G.1 N E W P V K
   .obtain E|E:=E
    .obtain C|C:=C
     .obtain m|m:=lt_or_ge ((r-e)/2) 0
      .exact VU _E 0 m S.1 U P
      .obtain F|F|F:=F
       .exact Akz _E 2 H B L.1 F G.1 T E C U V K
       .obtain A|A|A|A|A|A|A:=A
        .exact Akz _E 3 B L.1 F N E A
        .obtain M|M|M|M|M:=M
         .exact ApQ _E 28 M A
         .exact Akz _E 4 H O B Q L.2 G.1 N M C U K
         .exact Akz _E 5 H O B Q L.2 G.1 M C A U K
         .exact Akz _E 6 H B Q L.2 G.1 N E M C U K
         .exact Akz _E 3 B L.1 F N E M
        .exact AYd _E 1 T A
        .obtain M|M|M|M|M:=M
         .exact AYd _E 2 B N E M A
         .exact Akz _E 4 H O B Q L.2 G.1 N M C U K
         .exact AYd _E 3 M A
         .exact Akz _E 6 H B Q L.2 G.1 N E M C U K
         .exact Akz _E 3 B L.1 F N E M
        .exact AYd _E 4 B E A
        .exact AYd _E 5 O E A
        .exact Akz _E 7 H m O B Q L.2 S.2 G.1 N T C A
       .exact Akz _E 8 H m O B S.2 F.1 G.1 N T C K
     .obtain m|m:=lt_or_ge ((r-e)/2) 0
      .exact VU _E 0 m S.1 U P
      .obtain F|F|F:=F
       .obtain o|o:=lt_or_ge ((r-e)/2) 1
        .exact Akz _E 9 o B L.1 S.1 F T E U V
        .exact Akz _E 10 H o O B Q L.2 S.2 G.1 T C V K
       .exact Akz _E 11 H m O B L.1 S.2 F G.1 N C P K
       .exact Akz _E 12 H m O B S.2 F.2 G.1 T C V K
    .obtain C|C:=C
     .obtain F|F|F:=F
      .exact Akz _E 13 H B L.1 F G.1 T E C P V K
      .obtain A|A|A|A|A|A|A:=A
       .exact Akz _E 14 H B L.1 F G.1 N E C A P K
       .exact Akz _E 15 H O B Q L.2 G.1 N E C A K
       .exact AYd _E 1 T A
       .exact Akz _E 16 H B Q L.2 G.1 N E C A P K
       .exact Akz _E 17 H B Q L.2 G.1 N E C A P K
       .obtain f|f:=f
        .exact AYd _E 20 f A
        .exact Akz _E 18 H O Q L.2 G.1 f.1 f.2 E C A K
       .exact Akz _E 19 H O B Q L.2 G.1 N E C A P
      .exact Akz _E 20 H O B F.1 G.1 N E C P K
     .obtain F|F|F:=F
      .obtain q|q:=lt_or_ge ((r-e)/2) 1
       .exact Akz _E 21 q B L.1 S.1 F s T E V
       .exact Akz _E 22 H q B Q L.2 S.2 G.1 T E C V K
      .exact Akz _E 23 H O B L.1 F G.1 N E C P K
      .exact Akz _E 24 H B F.2 G.1 T E C P V K
  .obtain C|C:=C
   .obtain E|E:=E
    .obtain c|c:=lt_or_ge ((r-e)/2) 0
     .exact VU _E 0 c S.1 U P
     .obtain W|W:=W
      .exact Akz _E 25 H c O B S.2 G.1 N C W P K
      .obtain F|F|F:=F
       .exact Akz _E 26 H O B L.1 F G.1 T C U V K
       .obtain A|A|A|A|A|A|A:=A
        .exact Akz _E 3 B L.1 F N E A
        .obtain M|M|M|M|M:=M
         .exact ApQ _E 28 M A
         .exact Akz _E 4 H O B Q L.2 G.1 N M C U K
         .exact Akz _E 5 H O B Q L.2 G.1 M C A U K
         .exact Akz _E 6 H B Q L.2 G.1 N E M C U K
         .exact Akz _E 3 B L.1 F N E M
        .exact Akz _E 27 H c O B Q L.2 S.2 G.1 C A P K
        .obtain M|M|M|M|M:=M
         .exact AYd _E 2 B N E M A
         .exact Akz _E 4 H O B Q L.2 G.1 N M C U K
         .exact AYd _E 3 M A
         .exact Akz _E 6 H B Q L.2 G.1 N E M C U K
         .exact Akz _E 3 B L.1 F N E M
        .exact AYd _E 4 B E A
        .exact AYd _E 5 O E A
        .exact Akz _E 28 H c O B Q L.2 S.2 G.1 N C A P
       .exact Akz _E 29 H c O B S.2 F.1 G.1 N C P K
    .obtain W|W:=W
     .exact Akz _E 1 H O B G.1 N E W P V K
     .obtain F|F|F:=F
      .exact Akz _E 30 H O B L.1 F G.1 T E C V K
      .obtain A|A|A|A|A|A|A:=A
       .exact Akz _E 14 H B L.1 F G.1 N E C A P K
       .exact Akz _E 15 H O B Q L.2 G.1 N E C A K
       .exact Akz _E 31 H O B Q L.2 G.1 E C A P K
       .exact Akz _E 16 H B Q L.2 G.1 N E C A P K
       .exact Akz _E 17 H B Q L.2 G.1 N E C A P K
       .obtain f|f:=f
        .exact AYd _E 20 f A
        .exact Akz _E 18 H O Q L.2 G.1 f.1 f.2 E C A K
       .exact Akz _E 19 H O B Q L.2 G.1 N E C A P
      .exact Akz _E 20 H O B F.1 G.1 N E C P K
   .obtain E|E:=E
    .obtain c|c:=lt_or_ge ((r-e)/2) 0
     .exact VU _E 0 c S.1 U P
     .obtain W|W:=W
      .exact Auj _E 0 H c O B S.2 G.1 T C W V K
      .obtain F|F|F:=F
       .obtain o|o:=lt_or_ge ((r-e)/2) 1
        .exact Auj _E 1 o L.1 S.1 F T U
        .exact Auj _E 2 H o O B Q L.2 S.2 G.1 T C V K
       .exact Akz _E 11 H c O B L.1 S.2 F G.1 N C P K
       .exact Auj _E 3 H c O B S.2 F.2 G.1 T C V K
    .exact Auj _E 4 H O B G.1 N T E C V K
 have gp:0<g:=by omega
 specialize K2 gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,X4,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .have B:0<=i:=ii
  have C:0<=v:=vn
  have E:e<=1:=eu
  have N:0<=k+i:=LR ki
  have F:4*v-3*i<=2*k-w:=K7 so bn
  have G:0<=O7:=pos
  have H:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have K:2<=((2:ℤ)^l)/\ ((2:ℤ)^l)<=2:=K9 lh
  have L:8*((2:ℤ)^l)<=g:=K2
  have O:g<=r:=gr
  have A:5*g<=4*r \/2*g<=w+r:=fd
  by_contra! hn
  have M:1+(4245)*k+(6441)*r+(-3179)*e+(-130)*w+(-6426)*g+(10005)*i+(2)*v+(6429)*((2:ℤ)^l*D)+(1094)*O7<=0:=OC hn
  obtain A|A:=A
  .exact Auj _E 5 M B C H K.1 L A E N F G
  .exact Auj _E 6 M B C H K.1 L O A E F G
 .have V:0<=i:=ii
  have B:0<=v:=vn
  have W:i+v<=1:=iv
  have G:e<=1:=eu
  have c:0<=r:=rn
  have f:0<=k+i:=LR ki
  have C:4*v-3*i<=2*k-w:=K7 so bn
  have H:0<=O7:=pos
  have K:2<=((2:ℤ)^l)/\ ((2:ℤ)^l)<=2:=K9 lh
  have L:r-e<=2*((r-e)/2)/\ 2*((r-e)/2)<=r-e:=L9 er
  have M:8*((2:ℤ)^l)<=g:=K2
  have N:k<=r-w/\ r-w<=k:=Kj kn
  have A:g-((2:ℤ)^l*D)<=r+i:=lg
  have O:g-((2:ℤ)^l*D)<=2*((g-(2:ℤ)^l*D)/2)/\ 2*((g-(2:ℤ)^l*D)/2)<=g-((2:ℤ)^l*D):=OI ds gd ii iv vn eu en
  by_contra! hn
  have P:1+(4245)*k+(6441)*r+(-3179)*e+(-130)*w+(-6426)*g+(10005)*i+(2)*v+(6429)*((2:ℤ)^l*D)+(1094)*O7<=0:=OC hn
  obtain Q|Q:=lt_or_ge ((r-e)/2) 0
  .exact VU _E 0 Q L.1 G c
  .obtain E|E:=lt_or_ge ((g-(2:ℤ)^l*D)/2) 1
   .exact Auj _E 7 P Q E V B K.1 L.2 M A O.1 f C H
   .obtain S|S:=lt_or_ge k 0
    .exact Auj _E 8 E S B W N.2 A O.2 C
    .obtain F|F:=lt_or_ge i 1
     .obtain U|U:=lt_or_ge e 1
      .exact Auj _E 9 P E F U B K.1 M N.2 A O.2 C H
      .obtain T|T:=lt_or_ge ((r-e)/2) 1
       .exact Auj _E 10 E F T L.1 A O.2 G
       .exact Auj _E 11 P F T B K.1 L.2 M N.2 A G C H
     .exact Auj _E 12 P S F B K.1 M N.1 A G C H
 .have U:0<=i:=ii
  have E:0<=v:=vn
  have s:i+v<=1:=iv
  have x:0<=e:=en
  have K:e<=1:=eu
  have M:4*v-3*i<=2*k-w:=K7 so bn
  have N:0<=O7:=pos
  have F:0<=a:=an
  have S:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have G:2<=((2:ℤ)^l)/\ ((2:ℤ)^l)<=2:=K9 lh
  have L:r-e<=2*((r-e)/2)/\ 2*((r-e)/2)<=r-e:=L9 er
  have f:k-r+w<=2*((k-r+w)/2)/\ 2*((k-r+w)/2)<=k-r+w:=OH td ii iv vn eu en
  have O:g<=8*2*(g/16)/\ 8*2*(g/16)<=g:=OH gd ii iv vn eu en
  have W:8*((2:ℤ)^l)<=g:=K2
  have H:w<=2*g+a-r/\ 2*g+a-r<=w:=Kj wm
  have q:w<=2*r+i-4*v:=wv
  have V:5*w<=4*g+4*r-2*e+5*i+2:=wp
  have P:0<=((2:ℤ)^l*D) \/k-r+w-2<=2*2*((k-r+w-2)/4)/\ 2*2*((k-r+w-2)/4)<=k-r+w-2:=M9 AE6 lh
  by_contra! hn
  have Q:1+(4245)*k+(6441)*r+(-3179)*e+(-130)*w+(-6426)*g+(10005)*i+(2)*v+(6429)*((2:ℤ)^l*D)+(1094)*O7<=0:=OC hn
  obtain P|P:=P
  .exact Auj _E 13 Q U E F G.1 W H.2 V P K M N
  .obtain c|c:=lt_or_ge ((k-r+w)/2) 11
   .obtain A|A:=lt_or_ge ((k-r+w-2)/4) 5
    .obtain B|B:=lt_or_ge e 1
     .exact Auj _E 14 Q A B U E F S G.1 W H.2 P.1 M N
     .obtain C|C:=lt_or_ge ((r-e)/2) 6
      .exact Auj _E 15 A C E F G.1 L.1 W s H.2 P.1 K M
      .exact Auj _E 16 Q A C U E F S G.2 L.2 H.2 P.1 K M N
    .exact Auj _E 17 c A f.1 P.2
   .obtain A|A:=lt_or_ge i 1
    .obtain B|B:=lt_or_ge ((r-e)/2) 6
     .obtain C|C:=lt_or_ge e 1
      .exact Auj _E 18 A B C E F G.1 L.1 W H.2 q
      .obtain m|m:=lt_or_ge ((r-e)/2) 5
       .exact Auj _E 19 A m F G.1 L.1 W H.2 V K
       .obtain o|o:=lt_or_ge k 12
        .obtain T|T:=lt_or_ge (g/16) 2
         .exact Auj _E 20 c A C m o T L.2 f.2 O.1 V
         .exact Auj _E 21 A B o T E F L.1 O.2 H.2 K M
        .obtain T|T:=lt_or_ge (g/16) 2
         .exact Auj _E 22 Q C m o T U E S G.2 L.2 O.1 V N
         .exact Auj _E 23 A B T F L.1 O.2 H.2 V K
     .obtain C|C:=lt_or_ge (g/16) 2
      .exact Auj _E 24 Q c B C U E S G.2 L.2 f.2 O.1 x M N
      .exact Auj _E 25 Q C U E F S G.2 O.2 H.2 V K M N
    .obtain B|B:=lt_or_ge (g/16) 2
     .exact Auj _E 26 Q c A B E F S G.2 f.2 O.1 H.2 q K N
     .exact Auj _E 27 Q A B E F S G.2 O.2 H.2 q K M N
set_option maxHeartbeats 14000000
def HZW:ueU:=⟨21,104,-99,20,-99,102,-99,100,100⟩
theorem OrX {j l:ℕ} (lj:l+3<=j) (hl:l=7):HZW.EXz 11 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node WW O7 pos floor _bonus
 let _E:List Int:=[r,w,e,k,i,v,g,2 ^ l*D,2 ^ l,(r -e)/2,O7,0,a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(k -r+w)/128,g/1024]
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=Lw ft lj
 have pd:128∣(2:ℤ)^l:=show (2:ℤ)^7∣2^l from pow_dvd_pow _ (by omega)
 have MN:2∣(2:ℤ)^l:=dvd_trans (by decide:(2:ℤ)∣128) pd
 have gd:1024∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have K2:0<g ->8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have YU (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(2:ℤ)^l=128:=by rw[hl];decide
 have AE6 (hn:(2:ℤ)^l*D<0):=(ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [ueU.value,HZW,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .have nd:=node g0
  have sh:=WW g0
  try simp only [g0,lt_self_iff_false,if_false]
  have N:0<=i:=ii
  have m:0<=v:=vn
  have Q:i+v<=1:=iv
  have S:e<=1:=eu
  have K:0<=r:=rn
  have f:0<=k+i:=LR ki
  have L:4*v-3*i<=2*k-w:=K7 so bn
  have V:8*k-4*w-34-31*i<=O7:=floor
  have F:0<=O7:=pos
  have O:128<=((2:ℤ)^l)/\ ((2:ℤ)^l)<=128:=K9 lh
  have T:r-e<=2*((r-e)/2)/\ 2*((r-e)/2)<=r-e:=L9 er
  have A:k-r+w<= -((2:ℤ)^l) \/((2:ℤ)^l)<=k-r+w \/k-r+w<=0/\ 0<=k-r+w:=Mc stp
  have C:g<=0/\ 0<=g:=Kj g0
  have W:w<=r+i:=wi
  have H:0<=w \/ -w<=k:=MZ zero
  have M:v<=0 \/2<=r/\ w<=0:=Mo ii iv vn z3
  have B:i+v<=0 \/e<=0:=Mp ii iv vn en eu nd
  have G:r-k-w<=((2:ℤ)^l*D) \/k-r+w<=((2:ℤ)^l*D):=Md zl
  have U:0<=((2:ℤ)^l*D) \/k-r+w-128<=2*128*((k-r+w-128)/256)/\ 2*128*((k-r+w-128)/256)<=k-r+w-128:=M9 AE6 lh
  by_contra! hn
  have E:1+(21)*k+(104)*r+(-99)*e+(20)*w+(-99)*g+(102)*i+(-99)*v+(100)*((2:ℤ)^l*D)+(100)*0+(11)*O7<=0:=OD hn g0
  obtain U|U:=U
  .obtain H|H:=H
   .obtain B|B:=B
    .obtain P|P:=lt_or_ge ((r-e)/2) 0
     .exact VU _E 0 P T.1 S K
     .exact Auj _E 28 E P N T.2 C.1 W H B U L F
    .obtain A|A|A:=A
     .exact Auj _E 29 E O.1 A C.1 Q H B U f L F
     .exact Auj _E 30 E O.1 A C.1 Q W B U K V F
     .exact Auj _E 31 E N A.1 C.1 H B U K L F
   .obtain B|B:=B
    .obtain P|P:=lt_or_ge ((r-e)/2) 0
     .exact VU _E 0 P T.1 S K
     .exact BTy _E 0 E P N T.2 C.1 H B U K L F
    .obtain M|M:=M
     .exact BTy _E 1 E N C.1 H M B U K L F
     .exact BTy _E 2 E N C.1 Q H M.1 B U L F
  .obtain G|G:=G
   .obtain B|B:=B
    .obtain P|P:=lt_or_ge ((r-e)/2) 0
     .exact VU _E 0 P T.1 S K
     .obtain A|A|A:=A
      .exact BTy _E 3 E O.1 A C.1 B G S K f V F
      .exact BTy _E 4 E P m O.1 T.2 A C.1 W B G S V
      .exact BTy _E 5 E P N T.2 A.1 C.1 B G K L F
    .obtain A|A|A:=A
     .exact BTy _E 6 E O.1 A C.1 Q B G K f V F
     .exact BTy _E 7 E m O.1 A C.1 Q W B G K V
     .obtain M|M:=M
      .exact BTy _E 8 E N A.1 C.1 W M B G K F
      .exact BTy _E 9 E N A.1 C.1 Q M.1 M.2 B G F
   .obtain H|H:=H
    .obtain B|B:=B
     .obtain c|c:=lt_or_ge ((r-e)/2) 0
      .exact VU _E 0 c T.1 S K
      .obtain A|A|A:=A
       .exact BTy _E 10 E O.1 A C.1 H B G S f L F
       .exact BTy _E 11 E O.1 A C.1 W B G S K V F
       .exact BTy _E 12 E c N T.2 A.2 C.1 H B G L F
     .obtain A|A|A:=A
      .exact BTy _E 13 E O.1 A C.1 Q H B G f L F
      .exact BTy _E 14 E O.1 A C.1 Q W B G K V F
      .exact BTy _E 15 E A.2 C.1 H B G K f L F
    .obtain B|B:=B
     .obtain c|c:=lt_or_ge ((r-e)/2) 0
      .exact VU _E 0 c T.1 S K
      .obtain A|A|A:=A
       .exact BTy _E 16 E N O.1 A C.1 H B G S L F
       .exact BTy _E 11 E O.1 A C.1 W B G S K V F
       .exact BTy _E 17 E c N T.2 A.2 C.1 H B G L F
     .obtain M|M:=M
      .exact BTy _E 18 E N C.1 H M B G K L F
      .obtain A|A|A:=A
       .exact BTy _E 19 E N O.1 A C.1 Q H B G L F
       .exact BTy _E 20 E O.1 A C.1 Q M.1 M.2 B G V F
       .exact BTy _E 21 E N A.2 C.1 Q M.1 M.2 B G F
 have gp:0<g:=by omega
 specialize K2 gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,X4,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .have S:0<=i:=ii
  have L:0<=v:=vn
  have B:i+v<=1:=iv
  have M:0<=e:=en
  have N:0<=k+i:=LR ki
  have O:4*v-3*i<=2*k-w:=K7 so bn
  have C:8*k-4*w-34-31*i<=O7:=floor
  have E:0<=O7:=pos
  have F:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have G:128<=((2:ℤ)^l)/\ ((2:ℤ)^l)<=128:=K9 lh
  have H:8*((2:ℤ)^l)<=g:=K2
  have P:v<=e:=LI ii iv vn en ve
  have Q:g<=r:=gr
  have A:5*g<=4*r \/2*g<=w+r:=fd
  by_contra! hn
  have K:1+(21)*k+(104)*r+(-99)*e+(20)*w+(-99)*g+(102)*i+(-99)*v+(100)*((2:ℤ)^l*D)+(100)*e+(11)*O7<=0:=OC hn
  obtain A|A:=A
  .exact BTy _E 22 K L F G.1 H B A M N C E
  .exact BTy _E 23 K F G.1 H B P Q A O C E
 .have O:0<=i:=ii
  have A:i+v<=1:=iv
  have B:0<=r:=rn
  have C:4*v-3*i<=2*k-w:=K7 so bn
  have E:8*k-4*w-34-31*i<=O7:=floor
  have F:0<=O7:=pos
  have G:128<=((2:ℤ)^l)/\ ((2:ℤ)^l)<=128:=K9 lh
  have H:8*((2:ℤ)^l)<=g:=K2
  have K:v<=e:=LI ii iv vn en ve
  have L:k<=r-w/\ r-w<=k:=Kj kn
  have M:g-((2:ℤ)^l*D)<=r+i:=lg
  by_contra! hn
  have N:1+(21)*k+(104)*r+(-99)*e+(20)*w+(-99)*g+(102)*i+(-99)*v+(100)*((2:ℤ)^l*D)+(100)*e+(11)*O7<=0:=OC hn
  exact BTy _E 24 N G.1 H A K L.2 M B C E F
 .have E:0<=i:=ii
  have S:0<=v:=vn
  have W:i+v<=1:=iv
  have F:0<=e:=en
  have G:4*v-3*i<=2*k-w:=K7 so bn
  have c:8*k-4*w-34-31*i<=O7:=floor
  have H:0<=O7:=pos
  have K:0<=a:=an
  have L:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have A:128<=((2:ℤ)^l)/\ ((2:ℤ)^l)<=128:=K9 lh
  have T:k-r+w<=128*((k-r+w)/128)/\ 128*((k-r+w)/128)<=k-r+w:=OH td ii iv vn eu en
  have U:g<=8*128*(g/1024)/\ 8*128*(g/1024)<=g:=OH gd ii iv vn eu en
  have V:8*((2:ℤ)^l)<=g:=K2
  have f:v<=e:=LI ii iv vn en ve
  have M:w<=2*g+a-r/\ 2*g+a-r<=w:=Kj wm
  have N:w<=2*r+i-4*v:=wv
  have O:5*w<=4*g+4*r-2*e+5*i+2:=wp
  have B:0<=((2:ℤ)^l*D) \/k-r+w-128<=2*128*((k-r+w-128)/256)/\ 2*128*((k-r+w-128)/256)<=k-r+w-128:=M9 AE6 lh
  by_contra! hn
  have C:1+(21)*k+(104)*r+(-99)*e+(20)*w+(-99)*g+(102)*i+(-99)*v+(100)*((2:ℤ)^l*D)+(100)*e+(11)*O7<=0:=OC hn
  obtain B|B:=B
  .exact BTy _E 25 C E K A.1 V f M.2 N O B G H
  .obtain P|P:=lt_or_ge ((k-r+w)/128) 11
   .exact BTy _E 26 C P E S K L A.1 T.1 V M.2 F G H
   .obtain Q|Q:=lt_or_ge (g/1024) 2
    .exact BTy _E 27 C P Q S L A.2 T.2 U.1 W N O F c
    .exact BTy _E 28 C Q E K L A.2 U.2 M.2 N O F G H
def HZX:ueU:=⟨762,3469,-4224,761,-3464,10002,-3459,3464,0⟩
theorem OrY {j l:ℕ} (lj:l+3<=j) (hl:4<=l):HZX.EXz 652 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node WW O7 pos floor _bonus
 let _E:List Int:=[r,w,e,k,i,v,g,2 ^ l*D,2 ^ l,(r -e)/2,O7,(g -(2 ^ l*D))/16,a,0,0,0,0,0,0,0,0,0,0,0,0,0,(r -(2 ^ l) -e)/2,0,g/128]
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=Lw ft lj
 have pd:16∣(2:ℤ)^l:=show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)
 have MN:2∣(2:ℤ)^l:=dvd_trans (by decide:(2:ℤ)∣16) pd
 have gd:128∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have K2:0<g ->8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have YU (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(16:ℤ)<=2^l:=show (2:ℤ)^4<=2^l from pow_le_pow_right₀ (by decide) hl
 have AE6 (hn:(2:ℤ)^l*D<0):=(ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [ueU.value,HZX,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .have nd:=node g0
  have sh:=WW g0
  try simp only [g0,lt_self_iff_false,if_false]
  have K:0<=i:=ii
  have o:0<=v:=vn
  have y:i+v<=1:=iv
  have N:e<=1:=eu
  have S:0<=r:=rn
  have s:0<=k+i:=LR ki
  have L:4*v-3*i<=2*k-w:=K7 so bn
  have V:8*k-4*w-34-31*i<=O7:=floor
  have G:0<=O7:=pos
  have xb:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have M:16<=((2:ℤ)^l):=lh
  have P:r-e<=2*((r-e)/2)/\ 2*((r-e)/2)<=r-e:=L9 er
  have A:k-r+w<= -((2:ℤ)^l) \/((2:ℤ)^l)<=k-r+w \/k-r+w<=0/\ 0<=k-r+w:=Mc stp
  have O:0<=((2:ℤ)^l*D) \/k-r+w<= -3*((2:ℤ)^l) \/3*((2:ℤ)^l)<=k-r+w \/k-r+w<=((2:ℤ)^l)/\ ((2:ℤ)^l)<=k-r+w \/k-r+w<= -((2:ℤ)^l)/\ -((2:ℤ)^l)<=k-r+w:=N7 YU
  have F:g<=0/\ 0<=g:=Kj g0
  have q:w<=r+i:=wi
  have H:0<=w \/ -w<=k:=MZ zero
  have T:v<=0 \/2<=r/\ w<=0:=Mo ii iv vn z3
  have x:v<=0 \/0<=w \/1-w<=k:=Mx ii iv vn z3
  have B:i+v<=0 \/e<=0:=Mp ii iv vn en eu nd
  have E:r-k-w<=((2:ℤ)^l*D) \/k-r+w<=((2:ℤ)^l*D):=Md zl
  have xc:g-((2:ℤ)^l*D)<=16*((g-(2:ℤ)^l*D)/16)/\ 16*((g-(2:ℤ)^l*D)/16)<=g-((2:ℤ)^l*D):=OI ds gd ii iv vn eu en
  have xa:r-((2:ℤ)^l)-e<=2*((r-(2:ℤ)^l-e)/2)/\ 2*((r-(2:ℤ)^l-e)/2)<=r-((2:ℤ)^l)-e:=OI er MN ii iv vn eu en
  by_contra! hn
  have C:1+(762)*k+(3469)*r+(-4224)*e+(761)*w+(-3464)*g+(10002)*i+(-3459)*v+(3464)*((2:ℤ)^l*D)+(652)*O7<=0:=OD hn g0
  obtain H|H:=H
  .obtain E|E:=E
   .obtain B|B:=B
    .obtain Q|Q:=lt_or_ge ((r-e)/2) 0
     .exact VU _E 0 Q P.1 N S
     .obtain A|A|A:=A
      .exact BTy _E 29 C K M A F.1 H E N s L G
      .exact BTy _E 30 C Q o M P.2 A F.1 q B E N V
      .exact BTy _E 31 C Q K P.2 A.1 F.1 H B E L G
    .obtain A|A|A:=A
     .exact Ls _E 0 C K M A F.1 H B E s L G
     .exact Ls _E 1 C o M A F.1 y q B E S V
     .exact Ls _E 2 C K A.1 F.1 H B E S L G
   .obtain B|B:=B
    .obtain Q|Q:=lt_or_ge ((r-e)/2) 0
     .exact VU _E 0 Q P.1 N S
     .obtain A|A|A:=A
      .obtain W|W:=lt_or_ge ((r-e)/2) 8
       .exact _c7 _E 27 W o M P.1 A H B N s
       .obtain U|U:=lt_or_ge e 1
        .exact Ls _E 3 C U K M A F.1 H E s L G
        .obtain O|O|O|O|O:=O
         .exact Ls _E 4 C W K M P.2 A O F.1 H N L G
         .exact Ls _E 5 C K xb M O F.1 H N s L G
         .exact _c7 _E 31 M A O
         .exact _c8 _E 0 M A O.2
         .obtain f|f:=lt_or_ge k 1
          .obtain m|m:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 1
           .exact Ls _E 6 C W f m K P.2 H xc.1 N L G
           .obtain c|c:=lt_or_ge ((r-(2:ℤ)^l-e)/2) 0
            .exact _c8 _E 2 c o A H B xa.1 N s
            .exact _c8 _E 3 c U f o O.2 B xa.2 L
          .exact Ls _E 7 C W f K P.2 F.1 H B E N G
      .exact Ls _E 8 C M A F.1 q B E N S V G
      .exact Ls _E 9 C Q K P.2 A.2 F.1 H B E L G
    .exact Ls _E 10 C K F.1 H B E S s L G
  .obtain E|E:=E
   .obtain B|B:=B
    .obtain Q|Q:=lt_or_ge ((r-e)/2) 0
     .exact VU _E 0 Q P.1 N S
     .obtain A|A|A:=A
      .exact Ls _E 11 C K M A F.1 H E N L V G
      .exact BTy _E 30 C Q o M P.2 A F.1 q B E N V
      .exact Ls _E 12 C Q K P.2 A.1 F.1 B E S L G
    .obtain A|A|A:=A
     .exact Ls _E 13 C K M A F.1 H B E L V G
     .exact Ls _E 1 C o M A F.1 y q B E S V
     .obtain T|T:=T
      .exact Ls _E 14 C K A.1 F.1 q T B E S G
      .exact Ls _E 15 C K A.1 F.1 y T.1 T.2 B E G
   .obtain B|B:=B
    .obtain Q|Q:=lt_or_ge ((r-e)/2) 0
     .exact VU _E 0 Q P.1 N S
     .obtain A|A|A:=A
      .obtain W|W:=lt_or_ge e 1
       .exact Ls _E 16 C W K M A F.1 H B E L G
       .obtain U|U:=lt_or_ge ((r-e)/2) 8
        .exact AOc _E 4 U M P.1 A H N
        .obtain O|O|O|O|O:=O
         .exact Ls _E 17 C U K P.2 O F.1 H B N L G
         .exact Ls _E 18 C K xb M O F.1 H N L V G
         .exact _c7 _E 31 M A O
         .exact _c8 _E 0 M A O.2
         .obtain f|f:=lt_or_ge k 1
          .obtain m|m:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 1
           .exact Ls _E 19 C U f m K P.2 H xc.1 N L G
           .obtain c|c:=lt_or_ge ((r-(2:ℤ)^l-e)/2) 0
            .exact AOc _E 8 c A H xa.1 N
            .exact _c8 _E 3 c W f o O.2 B xa.2 L
          .obtain m|m:=lt_or_ge w 0
           .obtain c|c:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 1
            .exact Ls _E 20 C c U K P.2 H B xc.1 N L G
            .obtain xd|xd:=lt_or_ge ((r-(2:ℤ)^l-e)/2) 0
             .exact AOc _E 8 xd A H xa.1 N
             .exact Ls _E 21 C xd W U m K xb P.2 O.2 F.1 B xa.2 G
           .exact Ls _E 22 C U f m K P.2 F.1 B E N G
      .exact Ls _E 8 C M A F.1 q B E N S V G
      .exact Ls _E 23 C Q K P.2 A.2 F.1 H B E L G
    .obtain T|T:=T
     .exact Ls _E 24 C K F.1 H T B E S L G
     .obtain A|A|A:=A
      .obtain x|x|x:=x
       .exact Ls _E 25 C K M A F.1 H x B E L G
       .exact Ls _E 26 C K M A F.1 H x B E L G
       .exact Ls _E 27 C K M A F.1 y x B E L G
      .exact Ls _E 28 C M A F.1 y T.1 T.2 B E V G
      .exact Ls _E 29 C K A.2 F.1 y T.1 T.2 B E G
 have gp:0<g:=by omega
 specialize K2 gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,X4,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .have M:0<=i:=ii
  have N:i+v<=1:=iv
  have B:e<=1:=eu
  have O:0<=k+i:=LR ki
  have C:4*v-3*i<=2*k-w:=K7 so bn
  have E:8*k-4*w-34-31*i<=O7:=floor
  have F:0<=O7:=pos
  have G:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have H:16<=((2:ℤ)^l):=lh
  have K:8*((2:ℤ)^l)<=g:=K2
  have P:g<=r:=gr
  have A:5*g<=4*r \/2*g<=w+r:=fd
  by_contra! hn
  have L:1+(762)*k+(3469)*r+(-4224)*e+(761)*w+(-3464)*g+(10002)*i+(-3459)*v+(3464)*((2:ℤ)^l*D)+(652)*O7<=0:=OC hn
  obtain A|A:=A
  .exact Ls _E 30 L G H K N A B O C E F
  .exact Ls _E 31 L M G H K P A B C E F
 .have K:0<=i:=ii
  have c:0<=v:=vn
  have U:i+v<=1:=iv
  have O:e<=1:=eu
  have V:0<=r:=rn
  have E:4*v-3*i<=2*k-w:=K7 so bn
  have F:0<=O7:=pos
  have M:r-e<=2*((r-e)/2)/\ 2*((r-e)/2)<=r-e:=L9 er
  have W:v<=e:=LI ii iv vn en ve
  have A:k<=r-w/\ r-w<=k:=Kj kn
  have P:g-((2:ℤ)^l*D)<=r+i:=lg
  have L:v<=0 \/2<=r:=N0 ii iv vn vr
  have Q:g-((2:ℤ)^l*D)<=16*((g-(2:ℤ)^l*D)/16)/\ 16*((g-(2:ℤ)^l*D)/16)<=g-((2:ℤ)^l*D):=OI ds gd ii iv vn eu en
  by_contra! hn
  have G:1+(762)*k+(3469)*r+(-4224)*e+(761)*w+(-3464)*g+(10002)*i+(-3459)*v+(3464)*((2:ℤ)^l*D)+(652)*O7<=0:=OC hn
  obtain S|S:=lt_or_ge i 1
  .obtain T|T:=lt_or_ge ((r-e)/2) 0
   .exact VU _E 0 T M.1 O V
   .obtain L|L:=L
    .obtain C|C:=lt_or_ge e 1
     .exact L8 _E 0 G C K A.2 P L V E F
     .obtain H|H:=lt_or_ge k 1
      .exact L8 _E 1 S T C H c M.2 A.2 E
      .obtain B|B:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 1
       .exact L8 _E 2 G T C H B K M.2 A.2 L Q.1 F
       .exact L8 _E 3 G B K A.2 P L Q.2 O E F
    .obtain C|C:=lt_or_ge ((r-e)/2) 1
     .exact _c1 _E 10 C M.1 L O
     .obtain H|H:=lt_or_ge v 1
      .obtain B|B:=lt_or_ge e 1
       .exact L8 _E 4 G H B K A.2 P L E F
       .obtain N|N:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 1
        .exact L8 _E 5 G C H B N K M.2 A.2 Q.1 E F
        .exact L8 _E 6 G H N K A.2 P Q.2 O E F
      .obtain B|B:=lt_or_ge k 3
       .exact _c1 _E 14 S C H B M.2 W A.2 E
       .obtain N|N:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 1
        .exact L8 _E 7 G C B N K M.2 U W A.2 Q.1 F
        .exact L8 _E 8 G N K U A.2 P Q.2 O E F
  .exact L8 _E 9 G S U A.2 P O V E F
 .have DQk:0<=(2:ℤ)^l*D \/k-r+w<=1*(2:ℤ)^l \/3*(2:ℤ)^l<=k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    .exact Or.inl ok
    obtain ⟨p,hp'⟩:=AE6 ngt
    rcases lt_or_ge p 1 with pp|pp
    .right;left;have mul:=mul_le_mul_of_nonneg_left (show p<=0 by omega) hp.le
     linarith only[hp',mul]
    .right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have Hg7:0<=(2:ℤ)^l*D \/k-r+w<=3*(2:ℤ)^l \/5*(2:ℤ)^l<=k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    .exact Or.inl ok
    obtain ⟨p,hp'⟩:=AE6 ngt
    rcases lt_or_ge p 2 with pp|pp
    .right;left;have mul:=mul_le_mul_of_nonneg_left (show p<=1 by omega) hp.le
     linarith only[hp',mul]
    .right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have FLi:0<=(2:ℤ)^l*D \/k-r+w<=5*(2:ℤ)^l \/7*(2:ℤ)^l<=k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    .exact Or.inl ok
    obtain ⟨p,hp'⟩:=AE6 ngt
    rcases lt_or_ge p 3 with pp|pp
    .right;left;have mul:=mul_le_mul_of_nonneg_left (show p<=2 by omega) hp.le
     linarith only[hp',mul]
    .right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have Hg8:0<=(2:ℤ)^l*D \/k-r+w<=7*(2:ℤ)^l \/9*(2:ℤ)^l<=k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    .exact Or.inl ok
    obtain ⟨p,hp'⟩:=AE6 ngt
    rcases lt_or_ge p 4 with pp|pp
    .right;left;have mul:=mul_le_mul_of_nonneg_left (show p<=3 by omega) hp.le
     linarith only[hp',mul]
    .right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have FIH:0<=(2:ℤ)^l*D \/k-r+w<=9*(2:ℤ)^l \/11*(2:ℤ)^l<=k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    .exact Or.inl ok
    obtain ⟨p,hp'⟩:=AE6 ngt
    rcases lt_or_ge p 5 with pp|pp
    .right;left;have mul:=mul_le_mul_of_nonneg_left (show p<=4 by omega) hp.le
     linarith only[hp',mul]
    .right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have Haz:0<=(2:ℤ)^l*D \/k-r+w<=11*(2:ℤ)^l \/13*(2:ℤ)^l<=k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    .exact Or.inl ok
    obtain ⟨p,hp'⟩:=AE6 ngt
    rcases lt_or_ge p 6 with pp|pp
    .right;left;have mul:=mul_le_mul_of_nonneg_left (show p<=5 by omega) hp.le
     linarith only[hp',mul]
    .right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have Ha0:0<=(2:ℤ)^l*D \/k-r+w<=13*(2:ℤ)^l \/15*(2:ℤ)^l<=k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    .exact Or.inl ok
    obtain ⟨p,hp'⟩:=AE6 ngt
    rcases lt_or_ge p 7 with pp|pp
    .right;left;have mul:=mul_le_mul_of_nonneg_left (show p<=6 by omega) hp.le
     linarith only[hp',mul]
    .right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have Ha1:0<=(2:ℤ)^l*D \/k-r+w<=15*(2:ℤ)^l \/17*(2:ℤ)^l<=k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    .exact Or.inl ok
    obtain ⟨p,hp'⟩:=AE6 ngt
    rcases lt_or_ge p 8 with pp|pp
    .right;left;have mul:=mul_le_mul_of_nonneg_left (show p<=7 by omega) hp.le
     linarith only[hp',mul]
    .right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have Etp:g<=8*(2:ℤ)^l \/16*(2:ℤ)^l<=g:=by
    rcases le_or_gt g (8*(2:ℤ)^l) with e0|e0
    .exact Or.inl e0
    right
    have v75:=Int.le_of_dvd (sub_pos.mpr e0) (dvd_sub gg dvd_rfl)
    omega
  have W:0<=i:=ii
  have o:0<=v:=vn
  have q:i+v<=1:=iv
  have x:0<=e:=en
  have E:e<=1:=eu
  have U:4*v-3*i<=2*k-w:=K7 so bn
  have Q:8*k-4*w-34-31*i<=O7:=floor
  have S:0<=O7:=pos
  have L:0<=a:=an
  have F:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have T:16<=((2:ℤ)^l):=lh
  have c:r-e<=2*((r-e)/2)/\ 2*((r-e)/2)<=r-e:=L9 er
  have O:g<=8*16*(g/128)/\ 8*16*(g/128)<=g:=OH gd ii iv vn eu en
  have f:8*((2:ℤ)^l)<=g:=K2
  have s:v<=e:=LI ii iv vn en ve
  have G:w<=2*g+a-r/\ 2*g+a-r<=w:=Kj wm
  have M:w<=2*r+i-4*v:=wv
  have H:5*w<=4*g+4*r-2*e+5*i+2:=wp
  have P:v<=0 \/a<=1/\ 1<=a:=N1 ii iv vn va
  have B:0<=((2:ℤ)^l*D) \/k-r+w<=9*((2:ℤ)^l) \/11*((2:ℤ)^l)<=k-r+w:=OH FIH ii iv vn eu en
  have A:g<=8*((2:ℤ)^l) \/16*((2:ℤ)^l)<=g:=OH Etp ii iv vn eu en
  by_contra! hn
  have C:1+(762)*k+(3469)*r+(-4224)*e+(761)*w+(-3464)*g+(10002)*i+(-3459)*v+(3464)*((2:ℤ)^l*D)+(652)*O7<=0:=OC hn
  obtain B|B|B:=B
  .exact L8 _E 10 C W L T f G.2 M H B E U S
  .exact L8 _E 11 C W L F T f q G.2 B E U S
  .obtain K|K:=lt_or_ge i 1
   .obtain V|V:=lt_or_ge ((r-e)/2) 43
    .exact L8 _E 12 K V L T c.1 f G.2 H E
    .obtain A|A:=A
     .obtain P|P:=P
      .obtain N|N:=lt_or_ge (g/128) 2
       .exact L8 _E 13 C K V N F c.2 O.1 s H P B A Q
       .exact L8 _E 14 C K N L F O.2 G.2 M H B A E Q
      .obtain N|N:=lt_or_ge (g/128) 2
       .exact L8 _E 15 C K V N F c.2 O.1 s G.1 P.1 x B A Q
       .exact L8 _E 16 C K N F O.2 G.2 M H P.2 B A E Q
     .exact L8 _E 17 C W L F T G.2 M H A E U S
   .obtain A|A:=A
    .obtain m|m:=lt_or_ge (g/128) 2
     .exact L8 _E 18 C K m o L F O.1 G.2 M B A E S
     .exact L8 _E 19 C m o F O.2 q M H B A E Q
    .exact L8 _E 20 C K L F T G.2 M H A E U S
def HZT:ueU:=⟨363,520,-263,-26,-514,1002,-999,515,0⟩
theorem OrU {j l:ℕ} (lj:l+3<=j) (hl:l=2):HZT.EXz 22 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node WW O7 pos floor AB3
 let _E:List Int:=[r,w,e,k,i,v,g,2 ^ l*D,2 ^ l,(r -e)/2,O7,0,a,0,0,0,0,g/32,0,0,0,0,(k -r+w -4)/8,(k -r+w)/4,0,(g -(2 ^ l*D))/4]
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=Lw ft lj
 have pd:4∣(2:ℤ)^l:=show (2:ℤ)^2∣2^l from pow_dvd_pow _ (by omega)
 have MN:2∣(2:ℤ)^l:=dvd_trans (by decide:(2:ℤ)∣4) pd
 have gd:32∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have K2:0<g ->8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have YU (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(2:ℤ)^l=4:=by rw[hl];decide
 have AE6 (hn:(2:ℤ)^l*D<0):=(ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [ueU.value,HZT,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .have nd:=node g0
  have sh:=WW g0
  try simp only [g0,lt_self_iff_false,if_false]
  have K:0<=i:=ii
  have c:0<=v:=vn
  have o:i+v<=1:=iv
  have U:e<=1:=eu
  have V:0<=r:=rn
  have s:0<=k+i:=LR ki
  have W:4*v-3*i<=2*k-w:=K7 so bn
  have q:8*k-4*w-34-31*i<=O7:=floor
  have O:0<=O7:=pos
  have Q:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have E:4<=((2:ℤ)^l)/\ ((2:ℤ)^l)<=4:=K9 lh
  have m:r-e<=2*((r-e)/2)/\ 2*((r-e)/2)<=r-e:=L9 er
  have C:k-r+w<= -((2:ℤ)^l) \/((2:ℤ)^l)<=k-r+w \/k-r+w<=0/\ 0<=k-r+w:=Mc stp
  have F:g<=0/\ 0<=g:=Kj g0
  have M:w<=r+i:=wi
  have S:0<=w \/ -w<=k:=MZ zero
  have P:v<=0 \/2<=r/\ w<=0:=Mo ii iv vn z3
  have x:v<=0 \/0<=w \/1-w<=k:=Mx ii iv vn z3
  have B:i+v<=0 \/e<=0:=Mp ii iv vn en eu nd
  have A:r<=0 \/2<=r \/w<=0 \/2<=w \/k<=1:=N2 sh
  have H:r-k-w<=((2:ℤ)^l*D) \/k-r+w<=((2:ℤ)^l*D):=Md zl
  have L:k <= 1 \/ 1 <= r \/ w <= -1 \/ 1 <= w \/ 1 <= i \/ 1 <= v \/ 4 <= O7:=by clear * - AB3 rn g0 ii iv vn eu en;omega
  have N:k <= 1 \/ 1 <= r \/ w <= -1 \/ 1 <= w \/ 1 <= i \/ 1 <= v \/ 20*k-43 <= O7:=by clear * - AB3 rn g0 ii iv vn eu en;omega
  have T:0<=((2:ℤ)^l*D) \/k-r+w-4<=2*4*((k-r+w-4)/8)/\ 2*4*((k-r+w-4)/8)<=k-r+w-4:=M9 AE6 lh
  by_contra! hn
  have G:1+(363)*k+(520)*r+(-263)*e+(-26)*w+(-514)*g+(1002)*i+(-999)*v+(515)*((2:ℤ)^l*D)+(22)*O7<=0:=OD hn g0
  obtain H|H:=H
  .obtain B|B:=B
   .obtain S|S:=S
    .obtain f|f:=lt_or_ge ((r-e)/2) 0
     .exact VU _E 0 f m.1 U V
     .obtain T|T:=T
      .exact L8 _E 21 G f K m.2 F.1 S B T V W O
      .obtain C|C|C:=C
       .exact L8 _E 22 G E.1 C F.1 S B H U s W O
       .obtain L|L|L|L|L|L|L:=L
        .exact AYd _E 0 c E.1 C M B L
        .obtain A|A|A|A|A:=A
         .exact ApQ _E 28 A L
         .exact L8 _E 23 G K Q E.2 F.1 M B A H U O
         .exact L8 _E 24 G K E.1 C F.1 B A H L U q
         .exact L8 _E 25 G K Q E.2 F.1 M B A H U O
         .exact AYd _E 0 c E.1 C M B A
        .exact AYd _E 1 S L
        .obtain A|A|A|A|A:=A
         .exact AYd _E 2 c M B A L
         .exact L8 _E 23 G K Q E.2 F.1 M B A H U O
         .exact AYd _E 3 A L
         .exact L8 _E 25 G K Q E.2 F.1 M B A H U O
         .exact AYd _E 0 c E.1 C M B A
        .exact AYd _E 4 c B L
        .exact AYd _E 5 K B L
        .obtain N|N|N|N|N|N|N:=N
         .exact AYd _E 0 c E.1 C M B N
         .obtain A|A|A|A|A:=A
          .exact ApQ _E 28 A N
          .exact L8 _E 26 G K Q E.2 F.1 M B A H L U
          .exact L8 _E 24 G K E.1 C F.1 B A H N U q
          .exact L8 _E 27 G K Q E.2 F.1 M B A H L U
          .exact AYd _E 0 c E.1 C M B A
         .exact AYd _E 1 S N
         .obtain A|A|A|A|A:=A
          .exact AYd _E 2 c M B A N
          .exact L8 _E 26 G K Q E.2 F.1 M B A H L U
          .exact AYd _E 3 A N
          .exact L8 _E 27 G K Q E.2 F.1 M B A H L U
          .exact AYd _E 0 c E.1 C M B A
         .exact AYd _E 4 c B N
         .exact AYd _E 5 K B N
         .exact L8 _E 28 G f K E.1 m.2 C F.1 M B H N V
       .exact L8 _E 29 G f K m.2 C.1 F.1 S H V W O
    .obtain f|f:=lt_or_ge ((r-e)/2) 0
     .exact VU _E 0 f m.1 U V
     .obtain T|T:=T
      .exact L8 _E 30 G f K m.2 F.1 S B T V W O
      .obtain C|C|C:=C
       .exact L8 _E 31 G K E.1 C F.1 S B H U W O
       .obtain L|L|L|L|L|L|L:=L
        .exact AYd _E 0 c E.1 C M B L
        .obtain A|A|A|A|A:=A
         .exact ApQ _E 28 A L
         .exact L8 _E 23 G K Q E.2 F.1 M B A H U O
         .exact L8 _E 24 G K E.1 C F.1 B A H L U q
         .exact L8 _E 25 G K Q E.2 F.1 M B A H U O
         .exact AYd _E 0 c E.1 C M B A
        .exact LP _E 0 G f K E.1 m.2 C F.1 B H L V q
        .obtain A|A|A|A|A:=A
         .exact AYd _E 2 c M B A L
         .exact L8 _E 23 G K Q E.2 F.1 M B A H U O
         .exact AYd _E 3 A L
         .exact L8 _E 25 G K Q E.2 F.1 M B A H U O
         .exact AYd _E 0 c E.1 C M B A
        .exact AYd _E 4 c B L
        .exact AYd _E 5 K B L
        .obtain N|N|N|N|N|N|N:=N
         .exact AYd _E 0 c E.1 C M B N
         .obtain A|A|A|A|A:=A
          .exact ApQ _E 28 A N
          .exact L8 _E 26 G K Q E.2 F.1 M B A H L U
          .exact L8 _E 24 G K E.1 C F.1 B A H N U q
          .exact L8 _E 27 G K Q E.2 F.1 M B A H L U
          .exact AYd _E 0 c E.1 C M B A
         .exact LP _E 0 G f K E.1 m.2 C F.1 B H N V q
         .obtain A|A|A|A|A:=A
          .exact AYd _E 2 c M B A N
          .exact L8 _E 26 G K Q E.2 F.1 M B A H L U
          .exact AYd _E 3 A N
          .exact L8 _E 27 G K Q E.2 F.1 M B A H L U
          .exact AYd _E 0 c E.1 C M B A
         .exact AYd _E 4 c B N
         .exact AYd _E 5 K B N
         .exact L8 _E 28 G f K E.1 m.2 C F.1 M B H N V
       .exact LP _E 1 G f K m.2 C.1 F.1 B H V W O
   .obtain T|T:=T
    .obtain P|P:=P
     .exact LP _E 2 G K F.1 P B H T V W O
     .exact LP _E 3 G K F.1 o P.1 P.2 B H T O
    .obtain C|C|C:=C
     .exact LP _E 4 G K E.1 C F.1 o B H V W O
     .obtain P|P:=P
      .obtain L|L|L|L|L|L|L:=L
       .exact LP _E 5 c E.1 C o M L
       .obtain A|A|A|A|A:=A
        .exact ApQ _E 28 A L
        .exact LP _E 6 G K Q E.2 F.1 M P B A H O
        .exact LP _E 7 G K E.1 C F.1 P B A H L q
        .exact LP _E 8 G K Q E.2 F.1 M P B A H O
        .exact LP _E 9 G E.1 C F.1 o M B A H L O
       .exact LP _E 10 G K E.1 C F.1 P B H L V q
       .obtain A|A|A|A|A:=A
        .exact LP _E 11 G Q E.2 F.1 M P B A H L O
        .exact LP _E 6 G K Q E.2 F.1 M P B A H O
        .exact AYd _E 3 A L
        .exact LP _E 8 G K Q E.2 F.1 M P B A H O
        .exact LP _E 5 c E.1 C o M A
       .exact LP _E 12 G Q E.2 F.1 M P B H L V O
       .exact AYd _E 20 P L
       .obtain N|N|N|N|N|N|N:=N
        .exact LP _E 5 c E.1 C o M N
        .obtain A|A|A|A|A:=A
         .exact ApQ _E 28 A N
         .exact LP _E 13 G K Q E.2 F.1 M P B A H L
         .exact LP _E 14 G K F.1 P B A H L N q
         .exact LP _E 15 G K Q E.2 F.1 M P B A H L
         .exact LP _E 16 G E.1 C F.1 o M B A H L N
        .exact LP _E 10 G K E.1 C F.1 P B H N V q
        .obtain A|A|A|A|A:=A
         .exact LP _E 17 G Q E.2 F.1 M P B A H L N
         .exact LP _E 13 G K Q E.2 F.1 M P B A H L
         .exact AYd _E 3 A N
         .exact LP _E 15 G K Q E.2 F.1 M P B A H L
         .exact LP _E 5 c E.1 C o M A
        .exact LP _E 18 G Q E.2 F.1 M P B H L N V
        .exact AYd _E 20 P N
        .exact LP _E 19 G K E.1 C F.1 M P B H N V
      .exact LP _E 20 G K E.1 C F.1 o P.1 P.2 B H q
     .obtain P|P:=P
      .exact LP _E 21 G K C.1 F.1 M P B H V O
      .exact LP _E 22 G K C.1 F.1 o P.1 P.2 B H O
  .obtain S|S:=S
   .obtain B|B:=B
    .obtain f|f:=lt_or_ge ((r-e)/2) 0
     .exact VU _E 0 f m.1 U V
     .obtain T|T:=T
      .exact LP _E 23 G f K m.2 F.1 S H T V W O
      .obtain C|C|C:=C
       .obtain y|y:=lt_or_ge ((r-e)/2) 2
        .exact VU _E 11 y c E.1 m.1 C S B U s
        .exact LP _E 24 G y K Q E.2 m.2 F.1 S H s W O
       .exact LP _E 25 G f K E.1 m.2 C F.1 M B H V O
       .exact LP _E 26 G f K m.2 C.2 F.1 S H s W O
    .obtain T|T:=T
     .exact LP _E 27 G K F.1 S B H T V W O
     .obtain C|C|C:=C
      .obtain xa|xa:=lt_or_ge i 1
       .exact LP _E 28 G xa E.1 C F.1 S B H s W O
       .exact LP _E 29 G xa E.1 C F.1 o S B H s O
      .exact LP _E 30 G K E.1 C F.1 o M S B H O
      .exact LP _E 31 G C.2 F.1 S B H V s W O
   .obtain B|B:=B
    .obtain f|f:=lt_or_ge ((r-e)/2) 0
     .exact VU _E 0 f m.1 U V
     .obtain T|T:=T
      .exact L8 _E 30 G f K m.2 F.1 S B T V W O
      .obtain C|C|C:=C
       .obtain y|y:=lt_or_ge ((r-e)/2) 2
        .exact VU _E 21 y E.1 m.1 C S U
        .exact Lx _E 0 G y K Q E.2 m.2 F.1 S B H W O
       .exact LP _E 25 G f K E.1 m.2 C F.1 M B H V O
       .exact Lx _E 1 G f K m.2 C.2 F.1 S B H W O
    .obtain P|P:=P
     .exact Lx _E 2 G K F.1 S P B H V W O
     .obtain T|T:=T
      .exact Lx _E 3 G K F.1 o S P.1 B T W O
      .obtain C|C|C:=C
       .obtain x|x|x:=x
        .exact Lx _E 4 G K E.1 C F.1 S x B H W O
        .exact Lx _E 5 G K E.1 C F.1 S x B H W O
        .exact Lx _E 6 G K E.1 C F.1 o x B H W O
       .exact Lx _E 7 G K E.1 C F.1 o P.1 P.2 B H O
       .exact Lx _E 8 G K C.2 F.1 o P.1 P.2 B H O
 have gp:0<g:=by omega
 specialize K2 gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,X4,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .have L:0<=i:=ii
  have M:i+v<=1:=iv
  have B:e<=1:=eu
  have N:0<=k+i:=LR ki
  have C:4*v-3*i<=2*k-w:=K7 so bn
  have O:8*k-4*w-34-31*i<=O7:=floor
  have E:0<=O7:=pos
  have F:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have G:4<=((2:ℤ)^l)/\ ((2:ℤ)^l)<=4:=K9 lh
  have H:8*((2:ℤ)^l)<=g:=K2
  have P:v<=e:=LI ii iv vn en ve
  have Q:g<=r:=gr
  have A:2*g<=w+r \/2*g-i<=r:=X4
  by_contra! hn
  have K:1+(363)*k+(520)*r+(-263)*e+(-26)*w+(-514)*g+(1002)*i+(-999)*v+(515)*((2:ℤ)^l*D)+(22)*O7<=0:=OC hn
  obtain A|A:=A
  .exact Lx _E 9 K L F G.1 H P Q A B C E
  .exact Lx _E 10 K F G.1 H M A B N C O E
 .have S:0<=i:=ii
  have o:0<=v:=vn
  have T:i+v<=1:=iv
  have C:e<=1:=eu
  have q:0<=r:=rn
  have B:4*v-3*i<=2*k-w:=K7 so bn
  have H:0<=O7:=pos
  have K:4<=((2:ℤ)^l)/\ ((2:ℤ)^l)<=4:=K9 lh
  have E:r-e<=2*((r-e)/2)/\ 2*((r-e)/2)<=r-e:=L9 er
  have L:8*((2:ℤ)^l)<=g:=K2
  have W:v<=e:=LI ii iv vn en ve
  have A:k<=r-w/\ r-w<=k:=Kj kn
  have O:g-((2:ℤ)^l*D)<=r+i:=lg
  have M:v<=0 \/2<=r:=N0 ii iv vn vr
  have U:g-((2:ℤ)^l*D)<=4*((g-(2:ℤ)^l*D)/4)/\ 4*((g-(2:ℤ)^l*D)/4)<=g-((2:ℤ)^l*D):=OI ds gd ii iv vn eu en
  by_contra! hn
  have N:1+(363)*k+(520)*r+(-263)*e+(-26)*w+(-514)*g+(1002)*i+(-999)*v+(515)*((2:ℤ)^l*D)+(22)*O7<=0:=OC hn
  obtain V|V:=lt_or_ge ((r-e)/2) 0
  .exact VU _E 0 V E.1 C q
  .obtain M|M:=M
   .obtain F|F:=lt_or_ge e 1
    .exact Lx _E 11 N F S K.1 L A.2 O M q B H
    .obtain G|G:=lt_or_ge k 0
     .exact _c1 _E 4 V F G o E.2 T A.2 B
     .obtain P|P:=lt_or_ge i 1
      .obtain Q|Q:=lt_or_ge k 1
       .exact _c1 _E 5 V F P Q o E.2 A.2 B
       .exact Lx _E 12 N Q S K.1 L A.1 O M C B H
      .exact Lx _E 13 N G P K.1 L A.1 O M C B H
   .obtain F|F:=lt_or_ge i 1
    .obtain G|G:=lt_or_ge ((r-e)/2) 1
     .exact _c1 _E 10 G E.1 M C
     .obtain P|P:=lt_or_ge v 1
      .exact Lx _E 14 N G P S K.1 E.2 L A.2 O C B H
      .obtain Q|Q:=lt_or_ge k 3
       .exact _c1 _E 14 F G P Q E.2 W A.2 B
       .obtain c|c:=lt_or_ge ((g-(2:ℤ)^l*D)/4) 1
        .exact Lx _E 15 N G Q c S K.1 E.2 L W A.1 U.1 C H
        .obtain f|f:=lt_or_ge ((r-e)/2) 2
         .exact _c1 _E 16 F c f E.1 O U.2 C
         .obtain m|m:=lt_or_ge ((g-(2:ℤ)^l*D)/4) 2
          .exact Lx _E 16 N f m S K.1 E.2 L T W A.2 U.1 B H
          .exact Lx _E 17 N m S K.1 L T A.2 O U.2 C B H
    .exact Lx _E 18 N F K.1 L T A.2 O M C B H
 .have N:0<=i:=ii
  have c:0<=v:=vn
  have y:i+v<=1:=iv
  have xa:0<=e:=en
  have K:e<=1:=eu
  have M:4*v-3*i<=2*k-w:=K7 so bn
  have E:0<=O7:=pos
  have O:0<=a:=an
  have L:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have B:4<=((2:ℤ)^l)/\ ((2:ℤ)^l)<=4:=K9 lh
  have V:r-e<=2*((r-e)/2)/\ 2*((r-e)/2)<=r-e:=L9 er
  have s:k-r+w<=4*((k-r+w)/4)/\ 4*((k-r+w)/4)<=k-r+w:=OH td ii iv vn eu en
  have P:g<=8*4*(g/32)/\ 8*4*(g/32)<=g:=OH gd ii iv vn eu en
  have f:8*((2:ℤ)^l)<=g:=K2
  have x:v<=e:=LI ii iv vn en ve
  have A:w<=2*g+a-r/\ 2*g+a-r<=w:=Kj wm
  have m:w<=2*r+i-4*v:=wv
  have o:5*w<=4*g+4*r-2*e+5*i+2:=wp
  have F:v<=0 \/a<=1/\ 1<=a:=N1 ii iv vn va
  have Q:0<=((2:ℤ)^l*D) \/k-r+w-4<=2*4*((k-r+w-4)/8)/\ 2*4*((k-r+w-4)/8)<=k-r+w-4:=M9 AE6 lh
  by_contra! hn
  have G:1+(363)*k+(520)*r+(-263)*e+(-26)*w+(-514)*g+(1002)*i+(-999)*v+(515)*((2:ℤ)^l*D)+(22)*O7<=0:=OC hn
  obtain Q|Q:=Q
  .exact Lx _E 19 G N O B.1 f A.2 m o Q K M E
  .obtain q|q:=lt_or_ge ((k-r+w)/4) 11
   .obtain C|C:=lt_or_ge ((k-r+w-4)/8) 5
    .obtain H|H:=lt_or_ge i 1
     .obtain T|T:=lt_or_ge e 1
      .exact Lx _E 20 G C T N c O L B.1 f A.2 Q.1 M E
      .obtain U|U:=lt_or_ge ((r-e)/2) 12
       .exact _c1 _E 24 C H U c O B.1 V.1 f A.2 Q.1 K M
       .obtain F|F:=F
        .exact Lx _E 21 G C U N O L B.2 V.2 A.2 F Q.1 K M E
        .exact Lx _E 22 G C U N L V.2 f y A.2 F.2 Q.1 K M E
     .exact Lx _E 23 G C H c O L B.1 f A.2 Q.1 K M E
    .exact _c1 _E 31 q C s.1 Q.2
   .obtain C|C:=lt_or_ge i 1
    .obtain H|H:=lt_or_ge ((r-e)/2) 11
     .exact _c2 _E 0 C H O B.1 V.1 f A.2 o K
     .obtain T|T:=lt_or_ge k 23
      .obtain U|U:=lt_or_ge (g/32) 2
       .exact _c2 _E 1 q C H T U V.2 s.2 P.1 o xa
       .exact _c2 _E 2 q C T U c O s.2 P.2 A.2 M
      .obtain F|F:=F
       .obtain S|S:=lt_or_ge (g/32) 2
        .exact Lx _E 24 G H T S N L B.2 V.2 P.1 x o F E
        .exact Lx _E 25 G S N O L B.2 P.2 A.2 m o K M E
       .obtain S|S:=lt_or_ge v 1
        .obtain W|W:=lt_or_ge (g/32) 2
         .exact Lx _E 26 G H T S W N L B.2 V.2 P.1 x A.1 F.1 E
         .exact Lx _E 27 G S W N L B.2 P.2 A.2 o F.2 K M E
        .obtain W|W:=lt_or_ge (g/32) 2
         .exact Lx _E 28 G q S W N L B.2 s.2 P.1 A.2 m F.2 K E
         .exact Lx _E 29 G S W N L B.2 P.2 A.2 m F.2 K M E
    .obtain H|H:=lt_or_ge (g/32) 2
     .exact Lx _E 30 G q C H c O L B.2 s.2 P.1 A.2 m K E
     .exact Lx _E 31 G C H c O L B.2 P.2 A.2 m K M E
def HZV:ueU:=⟨34946,42568,-23215,-4117,-42562,100002,-95795,42563,0⟩
theorem OrW {j l:ℕ} (lj:l+3<=j) (hl:l=3):HZV.EXz 521 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node WW O7 pos floor AB3
 let _E:List Int:=[r,w,e,k,i,v,g,2 ^ l*D,2 ^ l,(r -e)/2,O7,0,a,0,0,0,g/64,0,0,0,(k -r+w)/8,0,0,0,(g -(2 ^ l*D))/8,0,0,(k -r+w -8)/16]
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=Lw ft lj
 have pd:8∣(2:ℤ)^l:=show (2:ℤ)^3∣2^l from pow_dvd_pow _ (by omega)
 have MN:2∣(2:ℤ)^l:=dvd_trans (by decide:(2:ℤ)∣8) pd
 have gd:64∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have K2:0<g ->8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have YU (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(2:ℤ)^l=8:=by rw[hl];decide
 have AE6 (hn:(2:ℤ)^l*D<0):=(ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [ueU.value,HZV,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .have nd:=node g0
  have sh:=WW g0
  try simp only [g0,lt_self_iff_false,if_false]
  have K:0<=i:=ii
  have o:0<=v:=vn
  have q:i+v<=1:=iv
  have c:e<=1:=eu
  have U:0<=r:=rn
  have s:0<=k+i:=LR ki
  have V:4*v-3*i<=2*k-w:=K7 so bn
  have S:8*k-4*w-34-31*i<=O7:=floor
  have P:0<=O7:=pos
  have O:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have H:8<=((2:ℤ)^l)/\ ((2:ℤ)^l)<=8:=K9 lh
  have f:r-e<=2*((r-e)/2)/\ 2*((r-e)/2)<=r-e:=L9 er
  have C:k-r+w<= -((2:ℤ)^l) \/((2:ℤ)^l)<=k-r+w \/k-r+w<=0/\ 0<=k-r+w:=Mc stp
  have F:g<=0/\ 0<=g:=Kj g0
  have M:w<=r+i:=wi
  have T:0<=w \/ -w<=k:=MZ zero
  have N:v<=0 \/2<=r/\ w<=0:=Mo ii iv vn z3
  have x:v<=0 \/0<=w \/1-w<=k:=Mx ii iv vn z3
  have B:i+v<=0 \/e<=0:=Mp ii iv vn en eu nd
  have A:r<=0 \/2<=r \/w<=0 \/2<=w \/k<=1:=N2 sh
  have E:r-k-w<=((2:ℤ)^l*D) \/k-r+w<=((2:ℤ)^l*D):=Md zl
  have m:k <= 1 \/ 1 <= r \/ w <= -1 \/ 1 <= w \/ 1 <= i \/ 1 <= v \/ 4 <= O7:=by clear * - AB3 rn g0 ii iv vn eu en;omega
  have L:k <= 1 \/ 1 <= r \/ w <= -1 \/ 1 <= w \/ 1 <= i \/ 1 <= v \/ 20*k-43 <= O7:=by clear * - AB3 rn g0 ii iv vn eu en;omega
  have Q:0<=((2:ℤ)^l*D) \/k-r+w-8<=2*8*((k-r+w-8)/16)/\ 2*8*((k-r+w-8)/16)<=k-r+w-8:=M9 AE6 lh
  by_contra! hn
  have G:1+(34946)*k+(42568)*r+(-23215)*e+(-4117)*w+(-42562)*g+(100002)*i+(-95795)*v+(42563)*((2:ℤ)^l*D)+(521)*O7<=0:=OD hn g0
  obtain E|E:=E
  .obtain B|B:=B
   .obtain T|T:=T
    .obtain W|W:=lt_or_ge ((r-e)/2) 0
     .exact VU _E 0 W f.1 c U
     .obtain Q|Q:=Q
      .exact L5 _E 0 G W K f.2 F.1 T B Q U V P
      .obtain C|C|C:=C
       .exact L5 _E 1 G H.1 C F.1 T B E c s V P
       .obtain L|L|L|L|L|L|L:=L
        .exact Aqd _E 1 o H.1 C M B L
        .obtain A|A|A|A|A:=A
         .exact ApQ _E 28 A L
         .exact L5 _E 2 G K O H.2 F.1 M B A E c S
         .exact L5 _E 3 G K O H.2 F.1 B A E L c S
         .exact L5 _E 4 G K O H.2 F.1 M B A E c S
         .exact Aqd _E 1 o H.1 C M B A
        .exact AYd _E 1 T L
        .obtain A|A|A|A|A:=A
         .exact AYd _E 2 o M B A L
         .exact L5 _E 2 G K O H.2 F.1 M B A E c S
         .exact AYd _E 3 A L
         .exact L5 _E 4 G K O H.2 F.1 M B A E c S
         .exact Aqd _E 1 o H.1 C M B A
        .exact AYd _E 4 o B L
        .exact AYd _E 5 K B L
        .exact L5 _E 5 G W K H.1 f.2 C F.1 M B E L U
       .exact L5 _E 6 G W K f.2 C.1 F.1 T E U V P
    .obtain W|W:=lt_or_ge ((r-e)/2) 0
     .exact VU _E 0 W f.1 c U
     .obtain Q|Q:=Q
      .exact L5 _E 7 G W K f.2 F.1 B E Q U V P
      .obtain C|C|C:=C
       .exact L5 _E 8 G K H.1 C F.1 T B E c V P
       .obtain L|L|L|L|L|L|L:=L
        .exact Aqd _E 1 o H.1 C M B L
        .obtain A|A|A|A|A:=A
         .exact ApQ _E 28 A L
         .exact L5 _E 2 G K O H.2 F.1 M B A E c S
         .exact L5 _E 3 G K O H.2 F.1 B A E L c S
         .exact L5 _E 4 G K O H.2 F.1 M B A E c S
         .exact Aqd _E 1 o H.1 C M B A
        .exact L5 _E 9 G W K O H.2 f.2 F.1 B E L U S
        .obtain A|A|A|A|A:=A
         .exact AYd _E 2 o M B A L
         .exact L5 _E 2 G K O H.2 F.1 M B A E c S
         .exact AYd _E 3 A L
         .exact L5 _E 4 G K O H.2 F.1 M B A E c S
         .exact Aqd _E 1 o H.1 C M B A
        .exact AYd _E 4 o B L
        .exact AYd _E 5 K B L
        .exact L5 _E 5 G W K H.1 f.2 C F.1 M B E L U
       .exact L5 _E 10 G W K f.2 C.1 F.1 B E U V P
   .obtain Q|Q:=Q
    .obtain N|N:=N
     .exact L5 _E 11 G K F.1 N B E Q U V P
     .exact L5 _E 12 G K F.1 q N.1 N.2 B E Q P
    .obtain C|C|C:=C
     .exact L5 _E 13 G K H.1 C F.1 q B E U s P
     .obtain N|N:=N
      .obtain m|m|m|m|m|m|m:=m
       .exact L5 _E 14 o H.1 C q M m
       .obtain A|A|A|A|A:=A
        .exact ApQ _E 28 A m
        .exact L5 _E 15 G K O H.2 F.1 M N B A E S
        .exact L5 _E 16 G K O H.2 F.1 N B A E m S
        .exact L5 _E 17 G K O H.2 F.1 M N B A E S
        .exact L5 _E 14 o H.1 C q M A
       .exact L5 _E 18 G K O H.2 F.1 N B E m U S
       .obtain A|A|A|A|A:=A
        .exact L5 _E 19 G O H.2 F.1 M N B A E m P
        .exact L5 _E 15 G K O H.2 F.1 M N B A E S
        .exact AYd _E 3 A m
        .exact L5 _E 17 G K O H.2 F.1 M N B A E S
        .exact L5 _E 14 o H.1 C q M A
       .exact L5 _E 20 G O H.2 F.1 M N B E m U P
       .exact AYd _E 20 N m
       .obtain L|L|L|L|L|L|L:=L
        .exact L5 _E 14 o H.1 C q M L
        .obtain A|A|A|A|A:=A
         .exact ApQ _E 28 A L
         .exact L5 _E 15 G K O H.2 F.1 M N B A E S
         .exact L5 _E 16 G K O H.2 F.1 N B A E L S
         .exact L5 _E 17 G K O H.2 F.1 M N B A E S
         .exact L5 _E 14 o H.1 C q M A
        .exact L5 _E 18 G K O H.2 F.1 N B E L U S
        .obtain A|A|A|A|A:=A
         .exact L5 _E 21 G O H.2 F.1 M N B A E m L
         .exact L5 _E 15 G K O H.2 F.1 M N B A E S
         .exact AYd _E 3 A L
         .exact L5 _E 17 G K O H.2 F.1 M N B A E S
         .exact L5 _E 14 o H.1 C q M A
        .exact L5 _E 22 G O H.2 F.1 M N B E m L U
        .exact AYd _E 20 N L
        .exact L5 _E 23 G K H.1 C F.1 M N B E L U
      .exact L5 _E 24 G K O H.2 F.1 q N.1 N.2 B E S
     .obtain N|N:=N
      .exact L5 _E 25 G K C.1 F.1 M N B E U P
      .exact L5 _E 26 G K C.1 F.1 q N.1 N.2 B E P
  .obtain T|T:=T
   .obtain B|B:=B
    .obtain W|W:=lt_or_ge ((r-e)/2) 0
     .exact VU _E 0 W f.1 c U
     .obtain Q|Q:=Q
      .exact L5 _E 27 G W K f.2 F.1 T E Q s V P
      .obtain C|C|C:=C
       .obtain y|y:=lt_or_ge ((r-e)/2) 4
        .exact Aa2 _E 14 y o H.1 f.1 C T B c s
        .exact L5 _E 28 G y K O H.2 f.2 F.1 T E s V P
       .exact L5 _E 29 G K H.1 C F.1 M B E c U S
       .exact L5 _E 30 G W K f.2 C.2 F.1 T E s V P
    .obtain Q|Q:=Q
     .exact L5 _E 31 G F.1 T B E Q U s V P
     .obtain C|C|C:=C
      .obtain xa|xa:=lt_or_ge i 1
       .exact M5 _E 0 G xa H.1 C F.1 T B E s V P
       .exact M5 _E 1 G xa H.1 C F.1 q T B E s P
      .exact M5 _E 2 G K H.1 C F.1 q M T B E S
      .exact M5 _E 3 G C.2 F.1 T B E U s V P
   .obtain B|B:=B
    .obtain W|W:=lt_or_ge ((r-e)/2) 0
     .exact VU _E 0 W f.1 c U
     .obtain Q|Q:=Q
      .exact M5 _E 4 G W K f.2 F.1 T B E Q V P
      .obtain C|C|C:=C
       .obtain y|y:=lt_or_ge ((r-e)/2) 4
        .exact Aqd _E 29 y H.1 f.1 C T c
        .exact M5 _E 5 G y K O H.2 f.2 F.1 T B E V P
       .exact L5 _E 29 G K H.1 C F.1 M B E c U S
       .exact M5 _E 6 G W K f.2 C.2 F.1 T B E V P
    .obtain N|N:=N
     .exact M5 _E 7 G K F.1 T N B E U V P
     .obtain Q|Q:=Q
      .exact M5 _E 8 G K F.1 q T N.1 B Q V P
      .obtain C|C|C:=C
       .obtain x|x|x:=x
        .exact M5 _E 9 G K H.1 C F.1 T x B E V P
        .exact M5 _E 10 G K H.1 C F.1 T x B E V P
        .exact M5 _E 11 G K H.1 C F.1 q x B E V P
       .exact M5 _E 12 G K H.1 C F.1 q N.1 N.2 B E S
       .exact M5 _E 13 G K C.2 F.1 q N.1 N.2 B E P
 have gp:0<g:=by omega
 specialize K2 gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,X4,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .have M:0<=i:=ii
  have N:i+v<=1:=iv
  have B:e<=1:=eu
  have O:0<=k+i:=LR ki
  have C:4*v-3*i<=2*k-w:=K7 so bn
  have E:8*k-4*w-34-31*i<=O7:=floor
  have F:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have G:8<=((2:ℤ)^l)/\ ((2:ℤ)^l)<=8:=K9 lh
  have H:8*((2:ℤ)^l)<=g:=K2
  have K:v<=e:=LI ii iv vn en ve
  have P:g<=r:=gr
  have A:2*g<=w+r \/2*g-i<=r:=X4
  by_contra! hn
  have L:1+(34946)*k+(42568)*r+(-23215)*e+(-4117)*w+(-42562)*g+(100002)*i+(-95795)*v+(42563)*((2:ℤ)^l*D)+(521)*O7<=0:=OC hn
  obtain A|A:=A
  .exact M5 _E 14 L M F G.1 H K P A B C E
  .exact M5 _E 15 L F G.1 H N K A B O C E
 .have Q:0<=i:=ii
  have m:0<=v:=vn
  have T:i+v<=1:=iv
  have F:e<=1:=eu
  have W:0<=r:=rn
  have C:4*v-3*i<=2*k-w:=K7 so bn
  have G:0<=O7:=pos
  have H:8<=((2:ℤ)^l)/\ ((2:ℤ)^l)<=8:=K9 lh
  have K:r-e<=2*((r-e)/2)/\ 2*((r-e)/2)<=r-e:=L9 er
  have L:8*((2:ℤ)^l)<=g:=K2
  have c:v<=e:=LI ii iv vn en ve
  have A:k<=r-w/\ r-w<=k:=Kj kn
  have P:g-((2:ℤ)^l*D)<=r+i:=lg
  have E:v<=0 \/2<=r:=N0 ii iv vn vr
  have f:g-((2:ℤ)^l*D)<=8*((g-(2:ℤ)^l*D)/8)/\ 8*((g-(2:ℤ)^l*D)/8)<=g-((2:ℤ)^l*D):=OI ds gd ii iv vn eu en
  by_contra! hn
  have M:1+(34946)*k+(42568)*r+(-23215)*e+(-4117)*w+(-42562)*g+(100002)*i+(-95795)*v+(42563)*((2:ℤ)^l*D)+(521)*O7<=0:=OC hn
  obtain S|S:=lt_or_ge ((r-e)/2) 0
  .exact VU _E 0 S K.1 F W
  .obtain E|E:=E
   .obtain N|N:=lt_or_ge e 1
    .exact M5 _E 16 M N Q H.1 L A.2 P E W C G
    .obtain B|B:=lt_or_ge i 1
     .obtain O|O:=lt_or_ge k 1
      .exact _c1 _E 5 S N B O m K.2 A.2 C
      .exact M5 _E 17 M O Q H.1 L A.1 P E F C G
     .exact M5 _E 18 M S B H.1 K.2 L A.2 P E F C G
   .obtain N|N:=lt_or_ge i 1
    .obtain B|B:=lt_or_ge ((r-e)/2) 1
     .exact _c1 _E 10 B K.1 E F
     .obtain O|O:=lt_or_ge v 1
      .exact M5 _E 19 M B O Q H.1 K.2 L A.2 P F C G
      .obtain U|U:=lt_or_ge k 3
       .exact _c1 _E 14 N B O U K.2 c A.2 C
       .obtain V|V:=lt_or_ge ((g-(2:ℤ)^l*D)/8) 1
        .exact M5 _E 20 M B U V Q H.1 K.2 L T c A.1 f.1 G
        .exact M5 _E 21 M V Q H.1 L T A.2 P f.2 F C G
    .exact M5 _E 22 M N H.1 L T A.2 P E F C G
 .have S:0<=i:=ii
  have x:0<=v:=vn
  have xb:i+v<=1:=iv
  have F:e<=1:=eu
  have c:4*v-3*i<=2*k-w:=K7 so bn
  have y:8*k-4*w-34-31*i<=O7:=floor
  have L:0<=O7:=pos
  have N:0<=a:=an
  have O:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have A:8<=((2:ℤ)^l)/\ ((2:ℤ)^l)<=8:=K9 lh
  have P:r-e<=2*((r-e)/2)/\ 2*((r-e)/2)<=r-e:=L9 er
  have T:k-r+w<=8*((k-r+w)/8)/\ 8*((k-r+w)/8)<=k-r+w:=OH td ii iv vn eu en
  have Q:g<=8*8*(g/64)/\ 8*8*(g/64)<=g:=OH gd ii iv vn eu en
  have f:8*((2:ℤ)^l)<=g:=K2
  have xa:v<=e:=LI ii iv vn en ve
  have B:w<=2*g+a-r/\ 2*g+a-r<=w:=Kj wm
  have U:w<=2*r+i-4*v:=wv
  have G:5*w<=4*g+4*r-2*e+5*i+2:=wp
  have H:v<=0 \/a<=1/\ 1<=a:=N1 ii iv vn va
  have V:0<=((2:ℤ)^l*D) \/k-r+w-8<=2*8*((k-r+w-8)/16)/\ 2*8*((k-r+w-8)/16)<=k-r+w-8:=M9 AE6 lh
  by_contra! hn
  have M:1+(34946)*k+(42568)*r+(-23215)*e+(-4117)*w+(-42562)*g+(100002)*i+(-95795)*v+(42563)*((2:ℤ)^l*D)+(521)*O7<=0:=OC hn
  obtain V|V:=V
  .exact M5 _E 23 M S N A.1 f B.2 U G V F c L
  .obtain W|W:=lt_or_ge ((k-r+w)/8) 11
   .obtain C|C:=lt_or_ge ((k-r+w-8)/16) 5
    .exact M5 _E 24 M C S N O A.1 f xb B.2 V.1 F c L
    .exact AvG _E 1 W C T.1 V.2
   .obtain C|C:=lt_or_ge i 1
    .obtain E|E:=lt_or_ge ((r-e)/2) 22
     .obtain m|m:=lt_or_ge e 1
      .exact ArQ _E 4 C E m x N A.1 P.1 f B.2 U
      .obtain K|K:=lt_or_ge ((r-e)/2) 21
       .exact ArQ _E 5 C K N A.1 P.1 f B.2 G F
       .obtain o|o:=lt_or_ge k 46
        .obtain q|q:=lt_or_ge (g/64) 2
         .exact ArQ _E 6 W C m K o q P.2 T.2 Q.1 G
         .exact ArQ _E 7 C E q N P.1 Q.2 B.2 G F
        .obtain H|H:=H
         .obtain s|s:=lt_or_ge ((k-r+w)/8) 12
          .exact M5 _E 25 M E o s S N O A.2 P.1 T.1 B.2 H F L
          .exact M5 _E 26 M E s N O A.2 P.1 T.2 B.2 U G F y L
         .exact ArQ _E 9 C E A.1 P.1 f B.2 G H.2 F
     .obtain H|H:=H
      .obtain K|K:=lt_or_ge (g/64) 2
       .exact M5 _E 27 M W E K S O A.2 P.2 T.2 Q.1 xa G H L
       .exact M5 _E 28 M K S N O A.2 Q.2 B.2 U G F c L
      .obtain K|K:=lt_or_ge (g/64) 2
       .exact M5 _E 29 M W E K S O A.2 P.2 T.2 Q.1 xa B.1 H.1 y L
       .exact M5 _E 30 M K S O A.2 Q.2 B.2 U G H.2 F c L
    .obtain E|E:=lt_or_ge (g/64) 2
     .exact M5 _E 31 M W C E x O A.2 T.2 Q.1 U G F L
     .exact Rv _E 0 M C E N O A.2 Q.2 B.2 U G F c L
set_option maxHeartbeats 12000000
def FCx:ueU:=⟨60,60,-29,-12,-58,72,-240,60,0⟩
theorem OIz {j l:ℕ} (lj:l+3<=j) (hl:l=2):FCx.Afq 0 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node WW O7 pos floor
 have Ln:(2:ℤ)^l=4:=by rw[hl];decide
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=Lw ft lj
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so₀⟩:=ft.st
 have so:4*v-3*i<=2*k-w:=OD so₀ bn
 simp only[Ln,cond_true] at lo gg tt ng cs
 have YU:0<=D \/k-r+w<= -3*4 \/3*4<=k-r+w \/k-r+w=4 \/k-r+w= -4:=by
  by_cases hd:0<=D
  .exact Or.inl hd
  exact Or.inr (ng (by omega)).1
 obtain ⟨pg,pge⟩:=gg
 obtain ⟨pt,pte⟩:=tt
 obtain ⟨pe,pee⟩:=Int.dvd_of_emod_eq_zero er
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .have APx:0<=w \/ -w<=k:=OC zero
  have K3:v<=0 \/2<=r/\ w<=0:=OE z3 ii iv
  have K8:v<=0 \/0<=w \/1-w<=k:=OE z3 ii iv
  have nd:=node g0
  have K4:i+v<=0 \/e=0:=OF nd ii vn iv
  have sh:=WW g0
  have Mr:r<=0 \/2<=r \/w<=0 \/2<=w \/k<=1:=OC sh
  have gp:¬0<g:=OC g0
  suffices answer:0<=60*k+60*r-29*e-12*w-58*g+72*i-240*v+60*(4*D) by
   simp only[ueU.value,FCx,Ln,if_neg gp]
   linarith only[answer]
  by_contra! hn
  have KG:0<=-1-(60*k+60*r-29*e-12*w-58*g+72*i-240*v+60*(4*D)):=OC hn
  obtain UB|UB:=lt_or_ge e (1:ℤ)
  .obtain zz1|zz1:=lt_or_ge pe (2:ℤ)
   .obtain zz2|zz2:=lt_or_ge k (2:ℤ)
    .obtain APx|APx:=APx
     .obtain YU|YU|YU|YU|YU:=YU
      .obtain K3|K3:=K3
       .linarith only[KG,g0,ki,YU,rn,so,K3,UB]
       .linarith only[KG,g0,ii,iv,YU,so,K3,APx,UB]
      .linarith only[KG,g0,iv,lo,YU,so,vn,APx,UB]
      .linarith only[iv,YU,vn,wi,zz2]
      .linarith only[iv,YU,vn,wi,zz2]
      .linarith only[iv,ki,YU,pee,vn,APx,UB,zz1]
     .obtain YU|YU|YU|YU|YU:=YU
      .obtain K3|K3:=K3
       .linarith only[KG,g0,ki,YU,rn,so,K3,UB]
       .obtain K8|K8|K8:=K8
        .linarith only[KG,g0,ki,YU,rn,so,K8,UB]
        .linarith only[KG,g0,iv,YU,so,K8,K3,UB,zz2]
        .linarith only[KG,g0,iv,YU,so,K8,K3,UB,zz2]
      .linarith only[KG,g0,iv,lo,YU,so,APx,UB,zz2]
      .linarith only[iv,YU,vn,wi,zz2]
      .linarith only[iv,YU,vn,wi,zz2]
      .linarith only[YU,pee,APx,UB,zz1]
    .obtain APx|APx:=APx
     .obtain K3|K3:=K3
      .obtain YU|YU|YU|YU|YU:=YU
       .linarith only[KG,g0,ki,YU,rn,so,K3,UB]
       .linarith only[KG,g0,ii,lo,YU,K3,APx,UB,zz2]
       .linarith only[KG,g0,lo,YU,rn,K3,wi,UB]
       .linarith only[KG,g0,lo,YU,rn,K3,wi,UB]
       .linarith only[KG,g0,ii,lo,YU,K3,APx,UB,zz2]
      .obtain YU|YU|YU|YU|YU:=YU
       .linarith only[KG,g0,ii,iv,YU,K3,UB,zz2]
       .linarith only[KG,g0,ii,iv,lo,YU,APx,UB,zz2]
       .linarith only[KG,g0,ii,iv,lo,YU,K3,UB]
       .linarith only[KG,g0,ii,iv,lo,YU,K3,UB]
       .linarith only[KG,g0,ii,iv,lo,YU,APx,UB,zz2]
     .obtain K3|K3:=K3
      .obtain YU|YU|YU|YU|YU:=YU
       .linarith only[KG,g0,ii,YU,rn,K3,wi,UB,zz2]
       .linarith only[KG,g0,ii,lo,YU,K3,APx,UB,zz2]
       .linarith only[KG,g0,lo,YU,rn,K3,wi,UB]
       .linarith only[KG,g0,lo,YU,rn,K3,wi,UB]
       .linarith only[KG,g0,ii,lo,YU,K3,APx,UB,zz2]
      .obtain YU|YU|YU|YU|YU:=YU
       .linarith only[KG,g0,ii,iv,YU,K3,UB,zz2]
       .linarith only[YU,pee,APx,UB,zz1]
       .linarith only[KG,g0,ii,iv,lo,YU,K3,UB]
       .linarith only[KG,g0,ii,iv,lo,YU,K3,UB]
       .linarith only[YU,pee,APx,UB,zz1]
   .obtain zz2|zz2:=lt_or_ge pe (3:ℤ)
    .obtain zz3|zz3:=lt_or_ge i (1:ℤ)
     .obtain K3|K3:=K3
      .linarith only[KG,en,g0,ki,lo,pee,so,K3,zz1]
      .obtain K8|K8|K8:=K8
       .linarith only[KG,en,g0,ki,lo,pee,so,K8,zz1]
       .obtain zl|zl:=zl
        .linarith only[KG,en,g0,ii,iv,pee,K3,zl,zz1]
        .linarith only[KG,g0,so,K8,zl,UB,zz3]
       .obtain YU|YU|YU|YU|YU:=YU
        .linarith only[KG,en,g0,ii,iv,ki,YU,pee,K3,zz1]
        .linarith only[YU,pee,K8,UB,zz2]
        .linarith only[KG,en,g0,ii,iv,lo,YU,pee,K3,zz1]
        .linarith only[KG,en,g0,ii,iv,lo,YU,pee,K3,zz1]
        .linarith only[YU,pee,K8,UB,zz2]
     .linarith only[KG,en,g0,iv,ki,lo,pee,so,zz1,zz3]
    .obtain K3|K3:=K3
     .linarith only[KG,en,g0,ki,lo,pee,so,K3,zz1]
     .obtain K8|K8|K8:=K8
      .linarith only[KG,en,g0,ki,lo,pee,so,K8,zz1]
      .linarith only[KG,en,g0,ii,iv,lo,pee,so,K8,zz2]
      .obtain YU|YU|YU|YU|YU:=YU
       .linarith only[KG,en,g0,ii,iv,ki,YU,pee,K3,zz1]
       .linarith only[KG,g0,ii,iv,lo,YU,so,K8,UB]
       .linarith only[KG,en,g0,ii,iv,lo,YU,pee,so,zz2]
       .linarith only[KG,en,g0,ii,iv,lo,YU,pee,so,zz2]
       .linarith only[KG,en,g0,ii,iv,lo,YU,pee,so,zz2]
  .obtain zz1|zz1:=lt_or_ge pe (0:ℤ)
   .linarith only[eu,pee,rn,zz1]
   .obtain zz2|zz2:=lt_or_ge pe (2:ℤ)
    .obtain K4|K4:=K4
     .obtain APx|APx:=APx
      .obtain YU|YU|YU|YU|YU:=YU
       .linarith only[KG,g0,ii,ki,YU,K4,pee,so,UB,zz1]
       .linarith only[KG,eu,g0,ii,ki,lo,YU,K4,APx]
       .linarith only[KG,g0,ii,lo,YU,K4,pee,wi,UB,zz1]
       .linarith only[KG,g0,ii,lo,YU,K4,pee,wi,UB,zz1]
       .linarith only[eu,ki,YU,K4,pee,vn,APx,zz2]
      .obtain YU|YU|YU|YU|YU:=YU
       .linarith only[KG,g0,ii,ki,YU,K4,pee,so,UB,zz1]
       .linarith only[KG,eu,g0,ii,ki,lo,YU,K4,APx]
       .linarith only[KG,g0,ii,lo,YU,K4,pee,wi,UB,zz1]
       .linarith only[KG,g0,ii,lo,YU,K4,pee,wi,UB,zz1]
       .linarith only[eu,YU,pee,APx,zz2]
     .linarith only[K4,UB]
    .obtain K4|K4:=K4
     .linarith only[KG,g0,ii,ki,lo,K4,pee,so,UB,zz2]
     .linarith only[K4,UB]
 have gp:0<g:=OC ge
 have K2:32<=g:=OD gp pge
 have K6:v<=0 \/e=1:=OE ii iv ve
 rcases ht with ⟨gr,X4,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .suffices answer:0<=60*k+60*r-29*e-12*w-58*g+72*i-240*v+60*(4*D) by
   simp only[ueU.value,FCx,Ln,if_pos gp]
   linarith only[answer]
  by_contra! hn
  have KG:0<=-1-(60*k+60*r-29*e-12*w-58*g+72*i-240*v+60*(4*D)):=OC hn
  obtain X4|X4:=X4
  .linarith only[KG,eu,X4,gr,ii,iv,lo,so,K2]
  .linarith only[KG,eu,X4,ii,iv,ki,lo,so,K2]
 .have M8:v<=0 \/2<=r:=OE ii iv vr
  have AwR:0<=D:=OD YU kn
  let Lg:=8*pg-D
  have Lq:4*Lg=g-4*D:=by unfold Lg;clear * - pge;omega
  let Lo:=pe-2*Lg
  have L7:2*Lo=r-g+4*D-e:=by unfold Lo;clear * - pee Lq;omega
  suffices answer:0<=60*k+60*r-29*e-12*w-58*g+72*i-240*v+60*(4*D) by
   simp only[ueU.value,FCx,Ln,if_pos gp]
   linarith only[answer]
  by_contra! hn
  have KG:0<=-1-(60*k+60*r-29*e-12*w-58*g+72*i-240*v+60*(4*D)):=OC hn
  obtain UB|UB:=lt_or_ge i (1:ℤ)
  .obtain zz1|zz1:=lt_or_ge v (1:ℤ)
   .linarith only[KG,eu,kn,lg,rn,so,K2,UB,zz1]
   .obtain zz2|zz2:=lt_or_ge Lo (0:ℤ)
    .linarith only[L7,eu,lg,UB,zz2]
    .obtain zz3|zz3:=lt_or_ge Lg (1:ℤ)
     .obtain M8|M8:=M8
      .linarith only[M8,zz1]
      .linarith only[KG,eu,Lq,ii,iv,kn,so,K2,M8,zz3]
     .obtain K6|K6:=K6
      .linarith only[K6,zz1]
      .linarith only[KG,L7,Lq,ii,iv,kn,so,K2,K6,zz2,zz3]
  .obtain zz1|zz1:=lt_or_ge Lg (1:ℤ)
   .linarith only[KG,eu,Lq,iv,kn,rn,so,K2,UB,zz1]
   .linarith only[KG,eu,Lq,iv,kn,lg,so,K2,UB,zz1]
 .have K5:v<=0 \/a=1:=OE ii iv va
  let L6:=pt/2
  have ABU:0<=D \/pt=2*L6+1:=by
   by_cases hd:0<=D
   .exact Or.inl hd
   obtain ⟨E2K,hz75⟩:=(ng (by omega)).2
   unfold L6;clear * - hz75 pte;omega
  suffices answer:0<=60*k+60*r-29*e-12*w-58*g+72*i-240*v+60*(4*D) by
   simp only[ueU.value,FCx,Ln,if_pos gp]
   linarith only[answer]
  by_contra! hn
  have KG:0<=-1-(60*k+60*r-29*e-12*w-58*g+72*i-240*v+60*(4*D)):=OC hn
  obtain UB|UB:=lt_or_ge pe (13:ℤ)
  .obtain zz1|zz1:=lt_or_ge D (0:ℤ)
   .obtain zz2|zz2:=lt_or_ge pt (10:ℤ)
    .obtain zz3|zz3:=lt_or_ge pe (12:ℤ)
     .linarith only[an,eu,iv,pee,pte,so,K2,vn,wm,zz2,zz3]
     .obtain K5|K5:=K5
      .linarith only[an,KG,eu,iv,lo,pee,pte,so,K5,wm,zz2,zz3]
      .linarith only[KG,eu,iv,lo,pee,pte,so,K2,K5,wm,UB,zz2]
    .obtain zz3|zz3:=lt_or_ge pe (12:ℤ)
     .obtain zz4|zz4:=lt_or_ge L6 (5:ℤ)
      .obtain ABU|ABU:=ABU
       .linarith only[ABU,zz1]
       .linarith only[ABU,zz2,zz4]
      .obtain zz5|zz5:=lt_or_ge k (22:ℤ)
       .obtain zz6|zz6:=lt_or_ge pe (11:ℤ)
        .obtain ABU|ABU:=ABU
         .linarith only[ABU,zz1]
         .linarith only[eu,iv,ABU,pee,pte,vn,wv,zz4,zz5,zz6]
        .obtain zz7|zz7:=lt_or_ge pg (2:ℤ)
         .obtain ABU|ABU:=ABU
          .linarith only[ABU,zz1]
          .linarith only[KG,en,iv,lo,ABU,pee,pge,pte,so,zz4,zz5,zz6,zz7]
         .linarith only[an,eu,iv,pee,pge,so,vn,wm,zz3,zz5,zz7]
       .obtain zz6|zz6:=lt_or_ge pt (12:ℤ)
        .obtain zz7|zz7:=lt_or_ge pg (2:ℤ)
         .obtain zz8|zz8:=lt_or_ge v (1:ℤ)
          .obtain ABU|ABU:=ABU
           .linarith only[ABU,zz1]
           .linarith only[KG,eu,lo,ABU,pge,pte,wp,wv,zz4,zz7,zz8]
          .obtain ABU|ABU:=ABU
           .linarith only[ABU,zz1]
           .linarith only[KG,eu,lo,ABU,pee,pge,pte,wv,zz3,zz4,zz7,zz8]
         .linarith only[an,eu,iv,pee,pge,vn,wm,wv,zz3,zz7]
        .linarith only[an,KG,eu,iv,lo,pee,pte,vn,wm,wv,zz3,zz6]
     .obtain zz4|zz4:=lt_or_ge k (25:ℤ)
      .obtain zz5|zz5:=lt_or_ge pt (13:ℤ)
       .obtain zz6|zz6:=lt_or_ge k (24:ℤ)
        .obtain zz7|zz7:=lt_or_ge pt (12:ℤ)
         .obtain zz8|zz8:=lt_or_ge pg (2:ℤ)
          .obtain K6|K6:=K6
           .linarith only[an,KG,en,iv,lo,pee,pge,so,K6,wm,zz3,zz8]
           .linarith only[KG,ii,iv,lo,pee,pge,pte,so,K6,zz2,zz3,zz8]
          .linarith only[an,eu,iv,pee,pge,so,vn,wm,UB,zz6,zz8]
         .obtain zz8|zz8:=lt_or_ge L6 (6:ℤ)
          .obtain ABU|ABU:=ABU
           .linarith only[ABU,zz1]
           .linarith only[ABU,zz7,zz8]
          .obtain ABU|ABU:=ABU
           .linarith only[ABU,zz1]
           .linarith only[ABU,zz5,zz8]
        .obtain zz7|zz7:=lt_or_ge i (1:ℤ)
         .obtain zz8|zz8:=lt_or_ge pt (12:ℤ)
          .obtain zz9|zz9:=lt_or_ge v (1:ℤ)
           .linarith only[an,KG,eu,ii,lo,pee,pte,wm,UB,zz6,zz8,zz9]
           .obtain zz10|zz10:=lt_or_ge pt (11:ℤ)
            .linarith only[an,KG,eu,ii,iv,lo,pee,pte,wm,UB,zz10,zz6]
            .obtain K6|K6:=K6
             .linarith only[K6,zz9]
             .linarith only[pee,pte,so,K6,zz10,zz3,zz4,zz7,zz9]
          .obtain zz9|zz9:=lt_or_ge L6 (6:ℤ)
           .obtain ABU|ABU:=ABU
            .linarith only[ABU,zz1]
            .linarith only[ABU,zz8,zz9]
           .obtain ABU|ABU:=ABU
            .linarith only[ABU,zz1]
            .linarith only[ABU,zz5,zz9]
         .linarith only[an,KG,eu,iv,lo,pee,pte,wm,UB,zz5,zz6,zz7]
       .linarith only[en,iv,pee,pte,so,vn,zz3,zz4,zz5]
      .obtain zz5|zz5:=lt_or_ge i (1:ℤ)
       .obtain zz6|zz6:=lt_or_ge pt (13:ℤ)
        .obtain zz7|zz7:=lt_or_ge v (1:ℤ)
         .linarith only[an,KG,eu,ii,lo,pee,pte,wm,UB,zz4,zz6,zz7]
         .obtain zz8|zz8:=lt_or_ge pt (12:ℤ)
          .obtain zz9|zz9:=lt_or_ge pg (2:ℤ)
           .linarith only[KG,en,ii,iv,lo,pee,pge,pte,zz3,zz4,zz8,zz9]
           .linarith only[an,eu,pee,pge,pte,wm,UB,zz4,zz8,zz9]
          .linarith only[an,KG,eu,lo,pee,pte,wm,wv,UB,zz5,zz7,zz8]
        .linarith only[an,KG,eu,lo,pee,pte,vn,wm,wv,UB,zz5,zz6]
       .obtain zz6|zz6:=lt_or_ge k (26:ℤ)
        .obtain zz7|zz7:=lt_or_ge pt (13:ℤ)
         .linarith only[an,KG,eu,iv,lo,pee,pte,wm,UB,zz4,zz5,zz7]
         .linarith only[eu,iv,pee,pte,vn,wv,UB,zz6,zz7]
        .linarith only[an,KG,eu,iv,lo,pee,wm,wv,UB,zz5,zz6]
   .linarith only[an,KG,eu,ii,iv,so,K2,wm,wv,zz1]
  .obtain zz1|zz1:=lt_or_ge k (24:ℤ)
   .obtain K5|K5:=K5
    .linarith only[an,KG,en,iv,lo,pee,so,K5,wm,UB,zz1]
    .linarith only[KG,en,ii,iv,lo,pee,so,K5,wm,UB,zz1]
   .obtain zz2|zz2:=lt_or_ge i (1:ℤ)
    .obtain zz3|zz3:=lt_or_ge pt (11:ℤ)
     .obtain K5|K5:=K5
      .linarith only[an,KG,eu,ii,lo,pte,so,K5,wm,zz1,zz3]
      .linarith only[KG,eu,ii,iv,lo,pte,so,K5,wm,zz1,zz3]
     .obtain zz4|zz4:=lt_or_ge v (1:ℤ)
      .obtain zz5|zz5:=lt_or_ge k (26:ℤ)
       .linarith only[an,KG,en,lo,pee,so,wm,UB,zz2,zz4,zz5]
       .obtain zz6|zz6:=lt_or_ge pg (2:ℤ)
        .linarith only[KG,en,ii,lo,pee,pge,so,UB,zz1,zz4,zz6]
        .linarith only[an,KG,eu,lo,pge,so,wm,wv,zz2,zz4,zz6]
      .obtain zz5|zz5:=lt_or_ge pt (17:ℤ)
       .obtain zz6|zz6:=lt_or_ge pe (17:ℤ)
        .obtain zz7|zz7:=lt_or_ge pt (16:ℤ)
         .obtain zz8|zz8:=lt_or_ge pe (16:ℤ)
          .obtain zz9|zz9:=lt_or_ge pt (15:ℤ)
           .obtain zz10|zz10:=lt_or_ge pe (15:ℤ)
            .obtain zz11|zz11:=lt_or_ge pt (14:ℤ)
             .obtain zz12|zz12:=lt_or_ge k (29:ℤ)
              .obtain zz13|zz13:=lt_or_ge pt (13:ℤ)
               .obtain zz14|zz14:=lt_or_ge k (28:ℤ)
                .obtain zz15|zz15:=lt_or_ge D (0:ℤ)
                 .obtain zz16|zz16:=lt_or_ge L6 (6:ℤ)
                  .obtain zz17|zz17:=lt_or_ge pe (14:ℤ)
                   .obtain zz18|zz18:=lt_or_ge pg (2:ℤ)
                    .linarith only[KG,en,ii,iv,lo,pee,pge,so,UB,zz1,zz18]
                    .linarith only[an,eu,pee,pge,so,wm,zz14,zz17,zz18,zz2,zz4]
                   .obtain ABU|ABU:=ABU
                    .linarith only[ABU,zz15]
                    .obtain K5|K5:=K5
                     .linarith only[K5,zz4]
                     .linarith only[KG,eu,ii,iv,lo,ABU,pee,pte,so,K5,wm,zz16,zz17]
                  .obtain ABU|ABU:=ABU
                   .linarith only[ABU,zz15]
                   .linarith only[ABU,zz13,zz16]
                 .linarith only[an,KG,eu,ii,iv,pee,pte,so,wm,UB,zz13,zz15]
                .linarith only[an,KG,eu,ii,iv,lo,pte,so,wm,zz13,zz14]
               .obtain zz14|zz14:=lt_or_ge pe (14:ℤ)
                .linarith only[eu,pee,pte,wv,zz12,zz13,zz14,zz2,zz4]
                .obtain K6|K6:=K6
                 .linarith only[K6,zz4]
                 .linarith only[pee,pte,so,K6,zz12,zz13,zz14,zz2,zz4]
              .obtain K5|K5:=K5
               .linarith only[K5,zz4]
               .linarith only[KG,eu,ii,iv,lo,pee,pte,K5,wm,zz10,zz11,zz12]
             .linarith only[an,KG,eu,lo,pee,pte,wm,wv,zz10,zz11,zz2,zz4]
            .obtain zz11|zz11:=lt_or_ge k (31:ℤ)
             .obtain zz12|zz12:=lt_or_ge D (0:ℤ)
              .obtain zz13|zz13:=lt_or_ge pt (14:ℤ)
               .obtain K5|K5:=K5
                .linarith only[K5,zz4]
                .linarith only[KG,eu,ii,iv,lo,pee,pte,so,K5,wm,zz10,zz13]
               .obtain K6|K6:=K6
                .linarith only[K6,zz4]
                .linarith only[pee,pte,so,K6,zz10,zz11,zz13,zz2,zz4]
              .linarith only[an,KG,en,ii,iv,pee,so,wm,zz10,zz11,zz12]
             .linarith only[an,KG,eu,ii,iv,lo,pee,pte,wm,zz11,zz8,zz9]
           .linarith only[an,KG,eu,lo,pee,pte,wm,wv,zz2,zz4,zz8,zz9]
          .obtain zz9|zz9:=lt_or_ge k (33:ℤ)
           .obtain K5|K5:=K5
            .linarith only[K5,zz4]
            .linarith only[KG,en,ii,iv,lo,pee,so,K5,wm,zz8,zz9]
           .linarith only[an,KG,eu,ii,iv,lo,pee,pte,wm,zz6,zz7,zz9]
         .linarith only[an,KG,eu,lo,pee,pte,wm,wv,zz2,zz4,zz6,zz7]
        .obtain K5|K5:=K5
         .linarith only[K5,zz4]
         .linarith only[KG,eu,ii,iv,lo,pee,pte,so,K5,wm,zz5,zz6]
       .obtain K5|K5:=K5
        .linarith only[K5,zz4]
        .linarith only[KG,eu,ii,iv,lo,pte,so,K5,wm,wv,zz5]
    .obtain zz3|zz3:=lt_or_ge pt (17:ℤ)
     .obtain zz4|zz4:=lt_or_ge pe (16:ℤ)
      .obtain zz5|zz5:=lt_or_ge pt (16:ℤ)
       .obtain zz6|zz6:=lt_or_ge pe (15:ℤ)
        .obtain zz7|zz7:=lt_or_ge pt (15:ℤ)
         .obtain zz8|zz8:=lt_or_ge k (28:ℤ)
          .obtain zz9|zz9:=lt_or_ge pt (14:ℤ)
           .obtain zz10|zz10:=lt_or_ge pe (14:ℤ)
            .obtain zz11|zz11:=lt_or_ge k (26:ℤ)
             .obtain zz12|zz12:=lt_or_ge pt (13:ℤ)
              .obtain zz13|zz13:=lt_or_ge L6 (6:ℤ)
               .obtain ABU|ABU:=ABU
                .linarith only[an,KG,en,iv,ABU,pee,so,wm,UB,zz11,zz2]
                .linarith only[an,KG,eu,iv,lo,ABU,pee,pte,wm,zz1,zz10,zz13,zz2]
               .obtain ABU|ABU:=ABU
                .linarith only[an,KG,eu,iv,ABU,pee,pte,wm,zz1,zz10,zz12,zz2]
                .linarith only[ABU,zz12,zz13]
              .obtain zz13|zz13:=lt_or_ge D (0:ℤ)
               .obtain zz14|zz14:=lt_or_ge pg (2:ℤ)
                .linarith only[KG,en,ii,iv,lo,pee,pge,so,UB,zz1,zz14,zz2]
                .linarith only[an,iv,pge,pte,so,vn,wm,zz11,zz12,zz14]
               .linarith only[an,KG,iv,pee,pte,so,wm,UB,zz11,zz13,zz2,zz9]
             .linarith only[an,KG,eu,iv,lo,pee,pte,wm,zz10,zz11,zz2,zz9]
            .linarith only[an,KG,eu,iv,lo,pee,pte,so,wm,zz10,zz2,zz9]
           .obtain zz10|zz10:=lt_or_ge L6 (7:ℤ)
            .obtain ABU|ABU:=ABU
             .linarith only[an,KG,eu,iv,ABU,pee,pte,so,wm,UB,zz2,zz7]
             .linarith only[ABU,zz10,zz9]
            .obtain ABU|ABU:=ABU
             .linarith only[an,KG,eu,iv,ABU,pee,pte,so,wm,UB,zz2,zz7]
             .linarith only[ABU,zz10,zz7]
          .linarith only[an,KG,eu,iv,lo,pte,so,wm,zz2,zz7,zz8]
         .linarith only[an,KG,eu,iv,lo,pee,pte,vn,wm,wv,zz6,zz7]
        .obtain zz7|zz7:=lt_or_ge k (30:ℤ)
         .linarith only[an,KG,en,iv,lo,pee,so,wm,zz2,zz6,zz7]
         .linarith only[an,KG,eu,iv,lo,pee,pte,wm,zz2,zz4,zz5,zz7]
       .linarith only[an,KG,eu,iv,lo,pee,pte,vn,wm,wv,zz4,zz5]
      .linarith only[an,KG,eu,iv,lo,pee,pte,so,wm,zz2,zz3,zz4]
     .linarith only[an,KG,eu,iv,lo,pte,so,wm,wv,zz2,zz3]
def FCy:ueU:=⟨12,12,-24,-2,-12,14,-40,12,33⟩
theorem OI0 {j l:ℕ} (lj:l+3<=j) (hl:l=6):FCy.Afq 0 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node WW O7 pos floor
 have Ln:(2:ℤ)^l=64:=by rw[hl];decide
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=Lw ft lj
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so₀⟩:=ft.st
 have so:4*v-3*i<=2*k-w:=OD so₀ bn
 simp only[Ln,cond_true] at lo gg tt ng cs
 have YU:0<=D \/k-r+w<= -3*64 \/3*64<=k-r+w \/k-r+w=64 \/k-r+w= -64:=by
  by_cases hd:0<=D
  .exact Or.inl hd
  exact Or.inr (ng (by omega)).1
 obtain ⟨pg,pge⟩:=gg
 obtain ⟨pt,pte⟩:=tt
 obtain ⟨pe,pee⟩:=Int.dvd_of_emod_eq_zero er
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .have APx:0<=w \/ -w<=k:=OC zero
  have K3:v<=0 \/2<=r/\ w<=0:=OE z3 ii iv
  have K8:v<=0 \/0<=w \/1-w<=k:=OE z3 ii iv
  have nd:=node g0
  have K4:i+v<=0 \/e=0:=OF nd ii vn iv
  have sh:=WW g0
  have Mr:r<=0 \/2<=r \/w<=0 \/2<=w \/k<=1:=OC sh
  have gp:¬0<g:=OC g0
  suffices answer:0<=12*k+12*r-24*e-2*w-12*g+14*i-40*v+12*(64*D)+33*0 by
   simp only[ueU.value,FCy,Ln,if_neg gp]
   linarith only[answer]
  by_contra! hn
  have KG:0<=-1-(12*k+12*r-24*e-2*w-12*g+14*i-40*v+12*(64*D)+33*0):=OC hn
  obtain UB|UB:=lt_or_ge e (1:ℤ)
  .obtain zz1|zz1:=lt_or_ge pe (32:ℤ)
   .obtain K3|K3:=K3
    .obtain APx|APx:=APx
     .obtain YU|YU|YU|YU|YU:=YU
      .linarith only[KG,g0,ki,YU,rn,so,K3,UB]
      .linarith only[iv,ki,YU,pee,vn,APx,UB,zz1]
      .linarith only[KG,g0,lo,YU,rn,K3,wi,UB]
      .linarith only[KG,g0,lo,YU,rn,K3,wi,UB]
      .linarith only[iv,ki,YU,pee,vn,APx,UB,zz1]
     .obtain YU|YU|YU|YU|YU:=YU
      .linarith only[KG,g0,ki,YU,rn,so,K3,UB]
      .linarith only[KG,g0,ki,lo,YU,K3,APx,UB]
      .linarith only[KG,g0,lo,YU,rn,K3,wi,UB]
      .linarith only[KG,g0,lo,YU,rn,K3,wi,UB]
      .linarith only[KG,g0,ki,lo,YU,K3,APx,UB]
    .obtain APx|APx:=APx
     .obtain YU|YU|YU|YU|YU:=YU
      .linarith only[KG,g0,ii,iv,YU,so,K3,APx,UB]
      .linarith only[KG,g0,iv,lo,YU,so,vn,APx,UB]
      .linarith only[KG,g0,ii,iv,lo,YU,K3,UB]
      .linarith only[KG,g0,ii,iv,lo,YU,K3,UB]
      .linarith only[iv,ki,YU,pee,vn,APx,UB,zz1]
     .obtain YU|YU|YU|YU|YU:=YU
      .linarith only[KG,g0,ii,iv,YU,so,K3,APx,UB]
      .linarith only[KG,g0,ii,iv,lo,YU,so,APx,UB]
      .linarith only[KG,g0,ii,iv,lo,YU,K3,UB]
      .linarith only[KG,g0,ii,iv,lo,YU,K3,UB]
      .linarith only[YU,pee,APx,UB,zz1]
   .obtain zz2|zz2:=lt_or_ge pe (33:ℤ)
    .obtain zz3|zz3:=lt_or_ge i (1:ℤ)
     .obtain YU|YU|YU|YU|YU:=YU
      .linarith only[KG,g0,ii,iv,ki,YU,pee,so,UB,zz1]
      .linarith only[KG,g0,ii,iv,ki,lo,YU,pee,UB,zz1]
      .linarith only[KG,g0,ii,iv,lo,YU,pee,so,UB,zz1]
      .linarith only[KG,g0,ii,iv,lo,YU,pee,so,UB,zz1]
      .obtain K8|K8|K8:=K8
       .linarith only[KG,g0,lo,YU,pee,so,K8,UB,zz1]
       .linarith only[KG,g0,lo,YU,pee,so,K8,UB,zz1,zz3]
       .linarith only[YU,pee,K8,UB,zz2]
     .linarith only[KG,g0,iv,ki,lo,pee,so,UB,zz1,zz3]
    .obtain YU|YU|YU|YU|YU:=YU
     .linarith only[KG,g0,ii,iv,ki,YU,pee,so,UB,zz1]
     .linarith only[KG,g0,ii,iv,ki,lo,YU,pee,UB,zz2]
     .linarith only[KG,g0,ii,iv,lo,YU,pee,so,UB,zz2]
     .linarith only[KG,g0,ii,iv,lo,YU,pee,so,UB,zz2]
     .linarith only[KG,g0,ii,iv,lo,YU,pee,so,UB,zz2]
  .obtain zz1|zz1:=lt_or_ge pe (32:ℤ)
   .obtain zz2|zz2:=lt_or_ge pe (0:ℤ)
    .linarith only[eu,pee,rn,zz2]
    .obtain zz3|zz3:=lt_or_ge pe (1:ℤ)
     .obtain zz4|zz4:=lt_or_ge k (1:ℤ)
      .obtain zz5|zz5:=lt_or_ge D (1:ℤ)
       .obtain zz6|zz6:=lt_or_ge pt (0:ℤ)
        .obtain APx|APx:=APx
         .linarith only[eu,iv,ki,pee,pte,vn,APx,zz3,zz6]
         .linarith only[eu,pee,pte,APx,zz3,zz6]
        .obtain K4|K4:=K4
         .linarith only[K4,pee,pte,so,vn,UB,zz2,zz4,zz6]
         .linarith only[K4,UB]
       .linarith only[KG,eu,g0,ii,iv,ki,pee,so,zz2,zz5]
      .obtain zz5|zz5:=lt_or_ge D (1:ℤ)
       .obtain zz6|zz6:=lt_or_ge pt (1:ℤ)
        .obtain K3|K3:=K3
         .obtain zl|zl:=zl
          .linarith only[KG,eu,g0,ii,pee,pte,K3,zl,zz2,zz4,zz6]
          .obtain APx|APx:=APx
           .linarith only[KG,eu,g0,ii,K3,APx,zl,zz4]
           .obtain YU|YU|YU|YU|YU:=YU
            .linarith only[KG,eu,g0,ii,YU,pee,pte,K3,zz2,zz4,zz6]
            .linarith only[eu,YU,pee,APx,zz3]
            .linarith only[YU,pte,zz6]
            .linarith only[YU,pte,zz6]
            .linarith only[eu,YU,pee,APx,zz3]
         .linarith only[eu,pee,K3,zz3]
        .obtain K4|K4:=K4
         .obtain Mr|Mr|Mr|Mr|Mr:=Mr
          .linarith only[pee,Mr,UB,zz2]
          .linarith only[eu,pee,Mr,zz3]
          .linarith only[KG,g0,ii,lo,K4,pee,pte,Mr,zz2,zz6]
          .linarith only[eu,K4,pee,Mr,vn,wi,zz3]
          .linarith only[K4,pte,Mr,vn,wi,zz6]
         .linarith only[K4,UB]
       .linarith only[KG,eu,g0,ii,iv,pee,wi,zz2,zz4,zz5]
     .obtain K4|K4:=K4
      .obtain zl|zl:=zl
       .linarith only[KG,eu,g0,ii,K4,pee,wi,zl,zz3]
       .obtain APx|APx:=APx
        .obtain YU|YU|YU|YU|YU:=YU
         .linarith only[KG,eu,g0,ii,ki,YU,K4,pee,so,zz3]
         .linarith only[KG,eu,g0,ii,ki,lo,YU,K4,APx]
         .linarith only[KG,eu,g0,ii,lo,YU,K4,pee,wi,zz3]
         .linarith only[KG,eu,g0,ii,lo,YU,K4,pee,wi,zz3]
         .linarith only[eu,ki,YU,K4,pee,vn,APx,zz1]
        .obtain YU|YU|YU|YU|YU:=YU
         .linarith only[KG,eu,g0,ii,ki,YU,K4,pee,wi,zz3]
         .linarith only[eu,YU,pee,APx,zz1]
         .linarith only[KG,eu,g0,ii,lo,YU,K4,pee,wi,zz3]
         .linarith only[KG,eu,g0,ii,lo,YU,K4,pee,wi,zz3]
         .linarith only[eu,YU,pee,APx,zz1]
      .linarith only[K4,UB]
   .obtain zz2|zz2:=lt_or_ge k (1:ℤ)
    .obtain K4|K4:=K4
     .obtain YU|YU|YU|YU|YU:=YU
      .linarith only[KG,eu,g0,ii,ki,YU,K4,pee,so,zz1]
      .linarith only[KG,eu,g0,ii,ki,lo,YU,K4,pee,zz1]
      .linarith only[YU,K4,vn,wi,zz2]
      .linarith only[YU,K4,vn,wi,zz2]
      .linarith only[YU,K4,pee,so,vn,UB,zz1,zz2]
     .linarith only[K4,UB]
    .obtain K4|K4:=K4
     .obtain YU|YU|YU|YU|YU:=YU
      .linarith only[KG,eu,g0,ii,ki,YU,K4,pee,so,UB,zz1]
      .linarith only[KG,eu,g0,ii,lo,YU,K4,pee,zz1,zz2]
      .linarith only[KG,eu,g0,ii,lo,YU,K4,pee,so,zz1]
      .linarith only[KG,eu,g0,ii,lo,YU,K4,pee,so,zz1]
      .linarith only[KG,eu,g0,ii,lo,YU,K4,pee,zz1,zz2]
     .linarith only[K4,UB]
 have gp:0<g:=OC ge
 have K2:512<=g:=OD gp pge
 have K6:v<=0 \/e=1:=OE ii iv ve
 rcases ht with ⟨gr,X4,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .suffices answer:0<=12*k+12*r-24*e-2*w-12*g+14*i-40*v+12*(64*D)+33*e by
   simp only[ueU.value,FCy,Ln,if_pos gp]
   linarith only[answer]
  by_contra! hn
  have KG:0<=-1-(12*k+12*r-24*e-2*w-12*g+14*i-40*v+12*(64*D)+33*e):=OC hn
  obtain X4|X4:=X4
  .linarith only[KG,en,X4,gr,ii,iv,lo,so,K2]
  .linarith only[KG,en,X4,ii,iv,ki,lo,so,K2]
 .have M8:v<=0 \/2<=r:=OE ii iv vr
  have AwR:0<=D:=OD YU kn
  let Lg:=8*pg-D
  have Lq:64*Lg=g-64*D:=by unfold Lg;clear * - pge;omega
  let Lo:=pe-32*Lg
  have L7:2*Lo=r-g+64*D-e:=by unfold Lo;clear * - pee Lq;omega
  suffices answer:0<=12*k+12*r-24*e-2*w-12*g+14*i-40*v+12*(64*D)+33*e by
   simp only[ueU.value,FCy,Ln,if_pos gp]
   linarith only[answer]
  by_contra! hn
  have KG:0<=-1-(12*k+12*r-24*e-2*w-12*g+14*i-40*v+12*(64*D)+33*e):=OC hn
  obtain UB|UB:=lt_or_ge i (1:ℤ)
  .obtain zz1|zz1:=lt_or_ge v (1:ℤ)
   .linarith only[KG,en,kn,lg,rn,so,UB,zz1]
   .obtain zz2|zz2:=lt_or_ge Lo (0:ℤ)
    .linarith only[L7,eu,lg,UB,zz2]
    .obtain K6|K6:=K6
     .linarith only[K6,zz1]
     .linarith only[KG,L7,ii,iv,kn,rn,so,K6,zz2]
  .obtain zz1|zz1:=lt_or_ge Lo (0:ℤ)
   .obtain zz2|zz2:=lt_or_ge Lg (1:ℤ)
    .linarith only[L7,eu,Lq,rn,zz1,zz2]
    .linarith only[KG,en,Lq,iv,kn,lg,so,UB,zz2]
   .linarith only[KG,en,L7,iv,kn,rn,so,UB,zz1]
 .have K5:v<=0 \/a=1:=OE ii iv va
  let L6:=pt/2
  have ABU:0<=D \/pt=2*L6+1:=by
   by_cases hd:0<=D
   .exact Or.inl hd
   obtain ⟨E2K,hz75⟩:=(ng (by omega)).2
   unfold L6;clear * - hz75 pte;omega
  suffices answer:0<=12*k+12*r-24*e-2*w-12*g+14*i-40*v+12*(64*D)+33*e by
   simp only[ueU.value,FCy,Ln,if_pos gp]
   linarith only[answer]
  by_contra! hn
  have KG:0<=-1-(12*k+12*r-24*e-2*w-12*g+14*i-40*v+12*(64*D)+33*e):=OC hn
  obtain UB|UB:=lt_or_ge pe (176:ℤ)
  .obtain zz1|zz1:=lt_or_ge D (0:ℤ)
   .obtain zz2|zz2:=lt_or_ge pt (11:ℤ)
    .linarith only[an,eu,iv,pee,pte,so,K2,vn,wm,UB,zz2]
    .obtain zz3|zz3:=lt_or_ge pg (2:ℤ)
     .linarith only[KG,en,lo,pge,pte,vn,wp,wv,zz2,zz3]
     .linarith only[an,eu,iv,pee,pge,vn,wm,wv,UB,zz3]
   .linarith only[an,KG,en,iv,so,K2,vn,wm,wv,zz1]
  .obtain zz1|zz1:=lt_or_ge D (0:ℤ)
   .obtain zz2|zz2:=lt_or_ge pt (12:ℤ)
    .obtain zz3|zz3:=lt_or_ge k (352:ℤ)
     .obtain zz4|zz4:=lt_or_ge pt (11:ℤ)
      .linarith only[an,KG,en,ii,iv,lo,pte,so,K2,wm,zz4]
      .obtain zz5|zz5:=lt_or_ge pg (2:ℤ)
       .linarith only[an,en,iv,pge,pte,vn,wm,wp,zz3,zz4,zz5]
       .linarith only[an,iv,pge,pte,so,vn,wm,zz3,zz4,zz5]
     .obtain zz4|zz4:=lt_or_ge pe (178:ℤ)
      .obtain zz5|zz5:=lt_or_ge pg (2:ℤ)
       .linarith only[KG,en,ii,iv,lo,pee,pge,pte,UB,zz2,zz3,zz5]
       .linarith only[an,eu,iv,pee,pge,pte,so,vn,wm,zz2,zz4,zz5]
      .obtain zz5|zz5:=lt_or_ge pe (184:ℤ)
       .obtain zz6|zz6:=lt_or_ge k (356:ℤ)
        .obtain zz7|zz7:=lt_or_ge pt (11:ℤ)
         .linarith only[an,eu,pee,pte,K2,wm,zz3,zz5,zz7]
         .obtain zz8|zz8:=lt_or_ge pe (182:ℤ)
          .obtain zz9|zz9:=lt_or_ge pg (2:ℤ)
           .linarith only[KG,en,ii,iv,lo,pee,pge,pte,zz2,zz3,zz4,zz9]
           .linarith only[an,iv,pge,pte,so,vn,wm,zz6,zz7,zz9]
          .obtain zz9|zz9:=lt_or_ge pg (2:ℤ)
           .linarith only[KG,en,ii,iv,lo,pee,pge,pte,zz2,zz3,zz8,zz9]
           .linarith only[an,iv,pge,pte,so,vn,wm,zz6,zz7,zz9]
        .obtain zz7|zz7:=lt_or_ge i (1:ℤ)
         .obtain zz8|zz8:=lt_or_ge pe (183:ℤ)
          .obtain zz9|zz9:=lt_or_ge pg (2:ℤ)
           .linarith only[an,KG,en,ii,iv,lo,pge,pte,wm,zz2,zz6,zz9]
           .linarith only[an,eu,pee,pge,pte,so,vn,wm,zz2,zz7,zz8,zz9]
          .obtain K6|K6:=K6
           .linarith only[an,KG,en,lo,pee,pte,so,K6,wm,zz2,zz7,zz8]
           .linarith only[an,KG,ii,iv,lo,pee,pte,so,K6,wm,zz2,zz8]
         .linarith only[an,KG,en,iv,lo,pee,pte,wm,zz2,zz5,zz6,zz7]
       .obtain K6|K6:=K6
        .linarith only[an,KG,en,iv,lo,pee,pte,so,K6,wm,zz2,zz5]
        .linarith only[an,KG,ii,iv,lo,pee,pte,so,K6,wm,zz2,zz5]
    .obtain zz3|zz3:=lt_or_ge e (1:ℤ)
     .obtain zz4|zz4:=lt_or_ge L6 (6:ℤ)
      .obtain ABU|ABU:=ABU
       .linarith only[ABU,zz1]
       .linarith only[ABU,zz2,zz4]
      .obtain ABU|ABU:=ABU
       .linarith only[ABU,zz1]
       .linarith only[an,KG,en,iv,lo,ABU,pte,so,vn,wm,wv,zz4]
     .linarith only[an,KG,iv,lo,pte,so,vn,wm,wv,zz2,zz3]
   .linarith only[an,KG,en,iv,so,K2,vn,wm,wv,zz1]
def FCz:ueU:=⟨45,45,-36,-9,-45,119,-125,45,0⟩
theorem OI1 {j l:ℕ} (lj:l+3<=j) (hl:l=1):FCz.Afq 0 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node WW O7 pos floor
 have Ln:(2:ℤ)^l=2:=by rw[hl];decide
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=Lw ft lj
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so₀⟩:=ft.st
 have so:4*v-3*i<=2*k-w:=OD so₀ bn
 simp only[Ln,cond_true] at lo gg tt ng cs
 have YU:0<=D \/k-r+w<= -3*2 \/3*2<=k-r+w \/k-r+w=2 \/k-r+w= -2:=by
  by_cases hd:0<=D
  .exact Or.inl hd
  exact Or.inr (ng (by omega)).1
 obtain ⟨pg,pge⟩:=gg
 obtain ⟨pt,pte⟩:=tt
 obtain ⟨pe,pee⟩:=Int.dvd_of_emod_eq_zero er
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .have APx:0<=w \/ -w<=k:=OC zero
  have K3:v<=0 \/2<=r/\ w<=0:=OE z3 ii iv
  have K8:v<=0 \/0<=w \/1-w<=k:=OE z3 ii iv
  have nd:=node g0
  have K4:i+v<=0 \/e=0:=OF nd ii vn iv
  have sh:=WW g0
  have Mr:r<=0 \/2<=r \/w<=0 \/2<=w \/k<=1:=OC sh
  have gp:¬0<g:=OC g0
  suffices answer:0<=45*k+45*r-36*e-9*w-45*g+119*i-125*v+45*(2*D) by
   simp only[ueU.value,FCz,Ln,if_neg gp]
   linarith only[answer]
  by_contra! hn
  have KG:0<=-1-(45*k+45*r-36*e-9*w-45*g+119*i-125*v+45*(2*D)):=OC hn
  obtain UB|UB:=lt_or_ge e (1:ℤ)
  .obtain APx|APx:=APx
   .obtain K3|K3:=K3
    .obtain zl|zl:=zl
     .linarith only[KG,g0,ii,rn,K3,wi,zl,UB]
     .linarith only[KG,g0,ii,ki,K3,APx,zl,UB]
    .obtain zl|zl:=zl
     .linarith only[KG,g0,ii,iv,K3,zl,UB]
     .linarith only[KG,g0,ki,lo,so,K3,APx,zl,UB]
   .obtain K3|K3:=K3
    .obtain zl|zl:=zl
     .linarith only[KG,g0,ii,rn,K3,wi,zl,UB]
     .linarith only[KG,g0,ii,ki,K3,APx,zl,UB]
    .obtain zl|zl:=zl
     .linarith only[KG,g0,ii,iv,K3,zl,UB]
     .obtain K8|K8|K8:=K8
      .linarith only[KG,g0,ii,ki,lo,K8,K3,zl,UB]
      .linarith only[KG,g0,ki,lo,so,K8,K3,zl,UB]
      .linarith only[KG,g0,ii,iv,so,K8,zl,UB]
  .obtain zz1|zz1:=lt_or_ge pe (1:ℤ)
   .obtain zz2|zz2:=lt_or_ge pe (0:ℤ)
    .linarith only[eu,pee,rn,zz2]
    .obtain K3|K3:=K3
     .obtain zl|zl:=zl
      .linarith only[KG,g0,ii,pee,K3,wi,zl,zz2]
      .obtain K4|K4:=K4
       .obtain APx|APx:=APx
        .obtain YU|YU|YU|YU|YU:=YU
         .linarith only[KG,g0,ii,ki,YU,pee,so,K3,UB,zz2]
         .linarith only[eu,ki,YU,K4,pee,vn,APx,zz1]
         .linarith only[KG,g0,ii,lo,YU,pee,K3,wi,zz2]
         .linarith only[KG,g0,ii,ki,YU,pee,so,K3,zl,UB,zz2]
         .linarith only[eu,ki,YU,K4,pee,vn,APx,zz1]
        .obtain YU|YU|YU|YU|YU:=YU
         .linarith only[KG,g0,ii,ki,YU,pee,so,K3,UB,zz2]
         .linarith only[eu,YU,pee,APx,zz1]
         .linarith only[KG,g0,ii,lo,YU,pee,K3,wi,zz2]
         .linarith only[KG,g0,ii,lo,YU,pee,K3,wi,zz2]
         .linarith only[eu,YU,pee,APx,zz1]
       .linarith only[K4,UB]
     .linarith only[eu,pee,K3,zz1]
   .obtain K4|K4:=K4
    .linarith only[KG,g0,ii,ki,lo,K4,pee,so,UB,zz1]
    .linarith only[K4,UB]
 have gp:0<g:=OC ge
 have K2:16<=g:=OD gp pge
 have K6:v<=0 \/e=1:=OE ii iv ve
 rcases ht with ⟨gr,X4,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .suffices answer:0<=45*k+45*r-36*e-9*w-45*g+119*i-125*v+45*(2*D) by
   simp only[ueU.value,FCz,Ln,if_pos gp]
   linarith only[answer]
  by_contra! hn
  have KG:0<=-1-(45*k+45*r-36*e-9*w-45*g+119*i-125*v+45*(2*D)):=OC hn
  obtain X4|X4:=X4
  .linarith only[KG,eu,X4,gr,ii,iv,lo,so,K2]
  .linarith only[KG,eu,X4,ii,iv,ki,lo,so,K2]
 .have M8:v<=0 \/2<=r:=OE ii iv vr
  have AwR:0<=D:=OD YU kn
  let Lg:=8*pg-D
  have Lq:2*Lg=g-2*D:=by unfold Lg;clear * - pge;omega
  let Lo:=pe-1*Lg
  have L7:2*Lo=r-g+2*D-e:=by unfold Lo;clear * - pee Lq;omega
  suffices answer:0<=45*k+45*r-36*e-9*w-45*g+119*i-125*v+45*(2*D) by
   simp only[ueU.value,FCz,Ln,if_pos gp]
   linarith only[answer]
  by_contra! hn
  have KG:0<=-1-(45*k+45*r-36*e-9*w-45*g+119*i-125*v+45*(2*D)):=OC hn
  obtain UB|UB:=lt_or_ge Lo (0:ℤ)
  .obtain zz1|zz1:=lt_or_ge Lg (1:ℤ)
   .linarith only[L7,eu,Lq,rn,UB,zz1]
   .obtain zz2|zz2:=lt_or_ge k (0:ℤ)
    .linarith only[Lq,iv,kn,lg,so,vn,zz1,zz2]
    .linarith only[KG,L7,eu,iv,lg,so,UB,zz2]
  .obtain zz1|zz1:=lt_or_ge v (1:ℤ)
   .linarith only[KG,en,L7,ii,kn,rn,so,UB,zz1]
   .obtain zz2|zz2:=lt_or_ge Lo (1:ℤ)
    .obtain zz3|zz3:=lt_or_ge Lg (1:ℤ)
     .obtain M8|M8:=M8
      .linarith only[M8,zz1]
      .linarith only[L7,eu,Lq,M8,zz2,zz3]
     .obtain zz4|zz4:=lt_or_ge k (3:ℤ)
      .obtain K6|K6:=K6
       .linarith only[K6,zz1]
       .linarith only[L7,Lq,iv,kn,so,K6,UB,zz1,zz3,zz4]
      .obtain K6|K6:=K6
       .linarith only[K6,zz1]
       .linarith only[KG,L7,ii,iv,so,K6,UB,zz4]
    .linarith only[KG,en,L7,ii,iv,kn,rn,so,zz2]
 .have K5:v<=0 \/a=1:=OE ii iv va
  let L6:=pt/2
  have ABU:0<=D \/pt=2*L6+1:=by
   by_cases hd:0<=D
   .exact Or.inl hd
   obtain ⟨E2K,hz75⟩:=(ng (by omega)).2
   unfold L6;clear * - hz75 pte;omega
  suffices answer:0<=45*k+45*r-36*e-9*w-45*g+119*i-125*v+45*(2*D) by
   simp only[ueU.value,FCz,Ln,if_pos gp]
   linarith only[answer]
  by_contra! hn
  have KG:0<=-1-(45*k+45*r-36*e-9*w-45*g+119*i-125*v+45*(2*D)):=OC hn
  obtain UB|UB:=lt_or_ge pe (7:ℤ)
  .obtain zz1|zz1:=lt_or_ge pt (10:ℤ)
   .obtain zz2|zz2:=lt_or_ge i (1:ℤ)
    .obtain zz3|zz3:=lt_or_ge v (1:ℤ)
     .obtain zz4|zz4:=lt_or_ge pe (6:ℤ)
      .linarith only[an,eu,pee,pte,so,K2,vn,wm,zz1,zz2,zz4]
      .obtain zz5|zz5:=lt_or_ge e (1:ℤ)
       .linarith only[an,KG,ii,lo,pee,pte,so,wm,zz1,zz3,zz4,zz5]
       .obtain zz6|zz6:=lt_or_ge k (11:ℤ)
        .obtain zz7|zz7:=lt_or_ge D (0:ℤ)
         .obtain zz8|zz8:=lt_or_ge pt (9:ℤ)
          .obtain zz9|zz9:=lt_or_ge k (10:ℤ)
           .linarith only[an,eu,pee,so,K2,vn,wm,UB,zz2,zz9]
           .linarith only[an,KG,eu,ii,lo,pee,pte,wm,UB,zz3,zz8,zz9]
          .linarith only[pee,pte,so,vn,zz2,zz4,zz5,zz6,zz8]
         .linarith only[an,KG,eu,ii,pee,so,vn,wm,zz4,zz6,zz7]
        .linarith only[an,KG,eu,ii,lo,pee,pte,wm,UB,zz1,zz3,zz6]
     .obtain K5|K5:=K5
      .linarith only[K5,zz3]
      .linarith only[eu,pee,pte,so,K2,K5,wm,UB,zz1,zz2,zz3]
    .obtain zz3|zz3:=lt_or_ge pe (6:ℤ)
     .linarith only[an,eu,iv,pee,pte,so,K2,vn,wm,zz1,zz3]
     .linarith only[an,KG,eu,iv,lo,pee,pte,so,wm,zz1,zz2,zz3]
   .obtain zz2|zz2:=lt_or_ge k (11:ℤ)
    .obtain zz3|zz3:=lt_or_ge pe (6:ℤ)
     .obtain zz4|zz4:=lt_or_ge pg (2:ℤ)
      .obtain zz5|zz5:=lt_or_ge pe (5:ℤ)
       .linarith only[an,eu,iv,pee,K2,vn,wm,wv,zz5]
       .obtain zz6|zz6:=lt_or_ge i (1:ℤ)
        .linarith only[an,eu,pee,so,K2,vn,wm,zz2,zz3,zz6]
        .obtain zz7|zz7:=lt_or_ge e (1:ℤ)
         .linarith only[an,iv,pee,K2,vn,wm,wv,zz3,zz7]
         .obtain zz8|zz8:=lt_or_ge k (10:ℤ)
          .linarith only[iv,pee,pte,so,vn,zz1,zz5,zz7,zz8]
          .linarith only[KG,iv,lo,pee,pge,so,zz4,zz5,zz6,zz7,zz8]
      .linarith only[an,eu,iv,pee,pge,so,vn,wm,zz2,zz3,zz4]
     .linarith only[an,KG,eu,lo,pee,pte,so,vn,wm,zz1,zz2,zz3]
    .obtain zz3|zz3:=lt_or_ge i (1:ℤ)
     .obtain zz4|zz4:=lt_or_ge D (0:ℤ)
      .obtain zz5|zz5:=lt_or_ge L6 (5:ℤ)
       .obtain ABU|ABU:=ABU
        .linarith only[ABU,zz4]
        .linarith only[ABU,zz1,zz5]
       .obtain zz6|zz6:=lt_or_ge k (12:ℤ)
        .obtain zz7|zz7:=lt_or_ge pe (6:ℤ)
         .obtain zz8|zz8:=lt_or_ge pg (2:ℤ)
          .obtain ABU|ABU:=ABU
           .linarith only[ABU,zz4]
           .linarith only[an,ABU,pee,pge,pte,wm,wp,zz3,zz5,zz6,zz7,zz8]
          .linarith only[an,eu,pee,pge,vn,wm,wv,zz3,zz7,zz8]
         .obtain ABU|ABU:=ABU
          .linarith only[ABU,zz4]
          .linarith only[en,ABU,pee,pte,so,vn,zz3,zz5,zz6,zz7]
        .obtain zz7|zz7:=lt_or_ge pt (12:ℤ)
         .obtain zz8|zz8:=lt_or_ge pg (2:ℤ)
          .obtain zz9|zz9:=lt_or_ge v (1:ℤ)
           .linarith only[an,KG,eu,ii,lo,pge,pte,wm,zz6,zz7,zz8,zz9]
           .obtain ABU|ABU:=ABU
            .linarith only[ABU,zz4]
            .linarith only[KG,eu,ii,lo,ABU,pge,pte,so,wv,zz5,zz8,zz9]
          .linarith only[an,eu,pee,pge,pte,so,vn,wm,UB,zz3,zz7,zz8]
         .obtain zz8|zz8:=lt_or_ge k (13:ℤ)
          .obtain zz9|zz9:=lt_or_ge L6 (6:ℤ)
           .obtain ABU|ABU:=ABU
            .linarith only[ABU,zz4]
            .linarith only[ABU,zz7,zz9]
           .obtain ABU|ABU:=ABU
            .linarith only[ABU,zz4]
            .linarith only[ABU,pte,so,vn,wv,zz3,zz8,zz9]
          .obtain zz9|zz9:=lt_or_ge pg (2:ℤ)
           .linarith only[an,KG,eu,ii,lo,pge,pte,wm,wv,zz7,zz8,zz9]
           .linarith only[an,eu,pee,pge,vn,wm,wv,UB,zz3,zz9]
      .linarith only[an,KG,eu,ii,so,vn,wm,wv,zz2,zz4]
     .obtain zz4|zz4:=lt_or_ge pe (6:ℤ)
      .linarith only[an,KG,eu,lo,pee,vn,wm,wv,zz2,zz3,zz4]
      .obtain zz5|zz5:=lt_or_ge pg (2:ℤ)
       .linarith only[KG,en,iv,lo,pee,pge,so,zz2,zz3,zz4,zz5]
       .linarith only[an,eu,iv,pee,pge,vn,wm,wv,UB,zz5]
  .obtain zz1|zz1:=lt_or_ge D (0:ℤ)
   .obtain zz2|zz2:=lt_or_ge pg (2:ℤ)
    .linarith only[an,KG,eu,ii,iv,lo,pee,pge,so,wm,UB,zz2]
    .obtain zz3|zz3:=lt_or_ge i (1:ℤ)
     .obtain zz4|zz4:=lt_or_ge pe (11:ℤ)
      .linarith only[an,eu,pee,pge,vn,wm,wv,zz2,zz3,zz4]
      .obtain zz5|zz5:=lt_or_ge pg (3:ℤ)
       .obtain K5|K5:=K5
        .linarith only[an,KG,eu,ii,lo,pee,pge,so,K5,wm,zz4,zz5]
        .linarith only[KG,eu,ii,iv,lo,pee,pge,so,K5,wm,zz4,zz5]
       .linarith only[an,KG,eu,ii,lo,pge,so,vn,wm,wv,zz5]
     .linarith only[an,KG,eu,lo,pge,so,vn,wm,wv,zz2,zz3]
   .linarith only[an,KG,eu,ii,so,K2,vn,wm,wv,zz1]
set_option maxHeartbeats 12000000
def FC1:ueU:=⟨17,27,-8,0,-27,75,-9,27,14⟩
theorem OI3 {j l:ℕ} (lj:l+3<=j) (hl:l=4):FC1.Afq 2 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node WW O7 pos floor
 have Ln:(2:ℤ)^l=16:=by rw[hl];decide
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=Lw ft lj
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so₀⟩:=ft.st
 have so:4*v-3*i<=2*k-w:=OD so₀ bn
 simp only[Ln,cond_true] at lo gg tt ng cs
 have YU:0<=D \/k-r+w<= -3*16 \/3*16<=k-r+w \/k-r+w=16 \/k-r+w= -16:=by
  by_cases hd:0<=D
  .exact Or.inl hd
  exact Or.inr (ng (by omega)).1
 obtain ⟨pg,pge⟩:=gg
 obtain ⟨pt,pte⟩:=tt
 obtain ⟨pe,pee⟩:=Int.dvd_of_emod_eq_zero er
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .have APx:0<=w \/ -w<=k:=OC zero
  have K3:v<=0 \/2<=r/\ w<=0:=OE z3 ii iv
  have K8:v<=0 \/0<=w \/1-w<=k:=OE z3 ii iv
  have nd:=node g0
  have K4:i+v<=0 \/e=0:=OF nd ii vn iv
  have sh:=WW g0
  have Mr:r<=0 \/2<=r \/w<=0 \/2<=w \/k<=1:=OC sh
  have gp:¬0<g:=OC g0
  suffices answer:0<=17*k+27*r-8*e-27*g+75*i-9*v+27*(16*D)+14*0+2*O7 by
   simp only[ueU.value,FC1,Ln,if_neg gp]
   linarith only[answer]
  by_contra! hn
  have KG:0<=-1-(17*k+27*r-8*e-27*g+75*i-9*v+27*(16*D)+14*0+2*O7):=OC hn
  obtain UB|UB:=lt_or_ge e (1:ℤ)
  .obtain APx|APx:=APx
   .obtain YU|YU|YU|YU|YU:=YU
    .linarith only[KG,g0,ii,YU,pos,rn,so,vn,APx,UB]
    .linarith only[KG,g0,ii,lo,YU,pos,so,vn,APx,UB]
    .linarith only[KG,g0,ii,iv,lo,YU,pos,rn,wi,UB]
    .linarith only[KG,floor,g0,iv,lo,YU,rn,vn,wi,UB]
    .linarith only[KG,g0,ii,ki,lo,YU,pos,so,APx,UB]
   .obtain YU|YU|YU|YU|YU:=YU
    .linarith only[KG,g0,ii,YU,pos,rn,so,vn,APx,UB]
    .linarith only[KG,g0,ii,lo,YU,pos,so,vn,APx,UB]
    .linarith only[KG,floor,g0,iv,lo,YU,rn,vn,wi,UB]
    .linarith only[KG,floor,g0,iv,lo,YU,rn,vn,wi,UB]
    .linarith only[KG,g0,ii,lo,YU,pos,so,vn,APx,UB]
  .obtain zz1|zz1:=lt_or_ge pe (8:ℤ)
   .obtain zz2|zz2:=lt_or_ge pe (0:ℤ)
    .linarith only[eu,pee,rn,zz2]
    .obtain K4|K4:=K4
     .obtain APx|APx:=APx
      .obtain YU|YU|YU|YU|YU:=YU
       .linarith only[KG,g0,ii,ki,YU,K4,pee,pos,UB,zz2]
       .linarith only[eu,ki,YU,K4,pee,vn,APx,zz1]
       .linarith only[KG,floor,g0,lo,YU,K4,pee,vn,wi,UB,zz2]
       .linarith only[KG,floor,g0,lo,YU,K4,pee,vn,wi,UB,zz2]
       .linarith only[eu,ki,YU,K4,pee,vn,APx,zz1]
      .obtain YU|YU|YU|YU|YU:=YU
       .linarith only[KG,g0,ii,ki,YU,K4,pee,pos,UB,zz2]
       .linarith only[KG,eu,floor,g0,ki,lo,YU,K4,vn,APx]
       .linarith only[KG,floor,g0,lo,YU,K4,pee,vn,wi,UB,zz2]
       .linarith only[KG,floor,g0,lo,YU,K4,pee,vn,wi,UB,zz2]
       .linarith only[eu,YU,pee,APx,zz1]
     .linarith only[K4,UB]
   .linarith only[KG,g0,ii,iv,ki,lo,pee,pos,UB,zz1]
 have gp:0<g:=OC ge
 have K2:128<=g:=OD gp pge
 have K6:v<=0 \/e=1:=OE ii iv ve
 rcases ht with ⟨gr,X4,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .suffices answer:0<=17*k+27*r-8*e-27*g+75*i-9*v+27*(16*D)+14*e+2*O7 by
   simp only[ueU.value,FC1,Ln,if_pos gp]
   linarith only[answer]
  by_contra! hn
  have KG:0<=-1-(17*k+27*r-8*e-27*g+75*i-9*v+27*(16*D)+14*e+2*O7):=OC hn
  obtain X4|X4:=X4
  .linarith only[KG,en,X4,gr,ii,lo,pos,so,K2,vn]
  .linarith only[KG,en,X4,ii,iv,ki,lo,pos,K2]
 .have M8:v<=0 \/2<=r:=OE ii iv vr
  have AwR:0<=D:=OD YU kn
  let Lg:=8*pg-D
  have Lq:16*Lg=g-16*D:=by unfold Lg;clear * - pge;omega
  let Lo:=pe-8*Lg
  have L7:2*Lo=r-g+16*D-e:=by unfold Lo;clear * - pee Lq;omega
  suffices answer:0<=17*k+27*r-8*e-27*g+75*i-9*v+27*(16*D)+14*e+2*O7 by
   simp only[ueU.value,FC1,Ln,if_pos gp]
   linarith only[answer]
  by_contra! hn
  have KG:0<=-1-(17*k+27*r-8*e-27*g+75*i-9*v+27*(16*D)+14*e+2*O7):=OC hn
  linarith only[KG,en,ii,kn,lg,pos,rn,so,vn]
 .have K5:v<=0 \/a=1:=OE ii iv va
  let L6:=pt/2
  have ABU:0<=D \/pt=2*L6+1:=by
   by_cases hd:0<=D
   .exact Or.inl hd
   obtain ⟨E2K,hz75⟩:=(ng (by omega)).2
   unfold L6;clear * - hz75 pte;omega
  suffices answer:0<=17*k+27*r-8*e-27*g+75*i-9*v+27*(16*D)+14*e+2*O7 by
   simp only[ueU.value,FC1,Ln,if_pos gp]
   linarith only[answer]
  by_contra! hn
  have KG:0<=-1-(17*k+27*r-8*e-27*g+75*i-9*v+27*(16*D)+14*e+2*O7):=OC hn
  obtain UB|UB:=lt_or_ge pe (46:ℤ)
  .obtain zz1|zz1:=lt_or_ge k (84:ℤ)
   .obtain zz2|zz2:=lt_or_ge pt (10:ℤ)
    .linarith only[an,eu,iv,pee,pte,so,K2,vn,wm,UB,zz2]
    .obtain zz3|zz3:=lt_or_ge i (1:ℤ)
     .linarith only[an,pte,so,K2,vn,wm,zz1,zz2,zz3]
     .obtain zz4|zz4:=lt_or_ge pt (11:ℤ)
      .obtain zz5|zz5:=lt_or_ge k (83:ℤ)
       .obtain zz6|zz6:=lt_or_ge pe (45:ℤ)
        .obtain zz7|zz7:=lt_or_ge D (0:ℤ)
         .obtain zz8|zz8:=lt_or_ge L6 (5:ℤ)
          .obtain ABU|ABU:=ABU
           .linarith only[ABU,zz7]
           .linarith only[ABU,zz2,zz8]
          .obtain ABU|ABU:=ABU
           .linarith only[ABU,zz7]
           .linarith only[ABU,zz4,zz8]
         .linarith only[an,KG,en,pos,pte,so,K2,vn,wm,zz3,zz4,zz7]
        .linarith only[en,iv,pee,pte,so,vn,zz2,zz5,zz6]
       .linarith only[an,KG,en,iv,lo,pos,pte,wm,zz3,zz4,zz5]
      .linarith only[an,iv,pte,so,K2,vn,wm,zz1,zz4]
   .obtain zz2|zz2:=lt_or_ge D (0:ℤ)
    .obtain zz3|zz3:=lt_or_ge pg (2:ℤ)
     .obtain zz4|zz4:=lt_or_ge pe (43:ℤ)
      .obtain zz5|zz5:=lt_or_ge pt (11:ℤ)
       .linarith only[an,eu,pee,pte,K2,wm,zz1,zz4,zz5]
       .linarith only[an,KG,eu,lo,pee,pos,pte,K2,vn,wm,wv,zz4,zz5]
      .obtain zz5|zz5:=lt_or_ge k (91:ℤ)
       .obtain zz6|zz6:=lt_or_ge pt (11:ℤ)
        .obtain zz7|zz7:=lt_or_ge pe (45:ℤ)
         .linarith only[an,eu,pee,pte,K2,wm,zz1,zz6,zz7]
         .obtain zz8|zz8:=lt_or_ge L6 (5:ℤ)
          .obtain ABU|ABU:=ABU
           .linarith only[ABU,zz2]
           .linarith only[an,eu,ABU,pee,pte,K2,wm,UB,zz1,zz8]
          .obtain ABU|ABU:=ABU
           .linarith only[ABU,zz2]
           .linarith only[ABU,zz6,zz8]
        .obtain zz7|zz7:=lt_or_ge i (1:ℤ)
         .linarith only[en,pee,pge,pte,wp,zz3,zz4,zz5,zz6,zz7]
         .linarith only[KG,en,iv,lo,pee,pge,pos,pte,wp,zz3,zz4,zz6,zz7]
       .obtain zz6|zz6:=lt_or_ge pt (12:ℤ)
        .obtain K6|K6:=K6
         .linarith only[KG,en,floor,ii,lo,pee,pge,pte,K6,zz3,zz4,zz5,zz6]
         .linarith only[KG,floor,ii,iv,lo,pee,pge,pte,K6,zz3,zz4,zz5,zz6]
        .linarith only[KG,en,ii,lo,pee,pge,pos,pte,so,vn,zz3,zz4,zz6]
     .linarith only[an,eu,iv,pee,pge,vn,wm,wv,UB,zz3]
    .linarith only[an,KG,en,ii,pos,rn,so,vn,wm,wv,zz2]
  .obtain zz1|zz1:=lt_or_ge D (0:ℤ)
   .obtain zz2|zz2:=lt_or_ge pt (12:ℤ)
    .obtain zz3|zz3:=lt_or_ge k (90:ℤ)
     .obtain zz4|zz4:=lt_or_ge i (1:ℤ)
      .obtain zz5|zz5:=lt_or_ge pt (11:ℤ)
       .obtain zz6|zz6:=lt_or_ge pe (48:ℤ)
        .obtain zz7|zz7:=lt_or_ge k (85:ℤ)
         .obtain zz8|zz8:=lt_or_ge pt (10:ℤ)
          .linarith only[an,KG,en,ii,lo,pos,pte,so,K2,vn,wm,zz8]
          .obtain zz9|zz9:=lt_or_ge L6 (5:ℤ)
           .obtain ABU|ABU:=ABU
            .linarith only[ABU,zz1]
            .linarith only[ABU,zz8,zz9]
           .obtain ABU|ABU:=ABU
            .linarith only[ABU,zz1]
            .linarith only[ABU,zz5,zz9]
         .obtain K6|K6:=K6
          .linarith only[an,KG,en,ii,lo,pos,pte,K6,wm,zz5,zz7]
          .linarith only[an,KG,ii,lo,pee,pos,pte,so,K6,wm,UB,zz5,zz7]
        .linarith only[an,KG,en,ii,lo,pee,pos,pte,so,vn,wm,zz5,zz6]
       .linarith only[en,pee,pte,so,vn,UB,zz3,zz4,zz5]
      .obtain zz5|zz5:=lt_or_ge pg (2:ℤ)
       .linarith only[an,KG,en,lo,pee,pge,pos,so,vn,wm,UB,zz4,zz5]
       .linarith only[an,KG,en,iv,lo,pge,pos,so,vn,wm,zz3,zz5]
     .obtain zz4|zz4:=lt_or_ge i (1:ℤ)
      .obtain zz5|zz5:=lt_or_ge pg (2:ℤ)
       .linarith only[KG,en,ii,iv,lo,pee,pge,pos,UB,zz3,zz5]
       .linarith only[an,KG,en,ii,lo,pge,pos,pte,so,vn,wm,zz2,zz5]
      .linarith only[an,KG,en,iv,lo,pos,pte,wm,zz2,zz3,zz4]
    .obtain zz3|zz3:=lt_or_ge pe (48:ℤ)
     .obtain zz4|zz4:=lt_or_ge L6 (6:ℤ)
      .obtain ABU|ABU:=ABU
       .linarith only[ABU,zz1]
       .linarith only[ABU,zz2,zz4]
      .obtain ABU|ABU:=ABU
       .linarith only[ABU,zz1]
       .linarith only[an,KG,eu,ii,lo,ABU,pee,pos,pte,vn,wm,wv,zz3,zz4]
     .obtain zz4|zz4:=lt_or_ge pe (51:ℤ)
      .obtain zz5|zz5:=lt_or_ge k (106:ℤ)
       .obtain zz6|zz6:=lt_or_ge pt (13:ℤ)
        .obtain zz7|zz7:=lt_or_ge k (98:ℤ)
         .obtain zz8|zz8:=lt_or_ge i (1:ℤ)
          .obtain zz9|zz9:=lt_or_ge L6 (6:ℤ)
           .obtain ABU|ABU:=ABU
            .linarith only[ABU,zz1]
            .linarith only[ABU,zz2,zz9]
           .obtain ABU|ABU:=ABU
            .linarith only[ABU,zz1]
            .linarith only[ABU,zz6,zz9]
          .obtain zz9|zz9:=lt_or_ge pe (50:ℤ)
           .obtain zz10|zz10:=lt_or_ge k (97:ℤ)
            .obtain zz11|zz11:=lt_or_ge L6 (6:ℤ)
             .obtain ABU|ABU:=ABU
              .linarith only[ABU,zz1]
              .linarith only[ABU,zz11,zz2]
             .obtain ABU|ABU:=ABU
              .linarith only[ABU,zz1]
              .linarith only[ABU,zz11,zz6]
            .linarith only[an,KG,en,iv,lo,pos,pte,wm,zz10,zz6,zz8]
           .obtain zz10|zz10:=lt_or_ge k (97:ℤ)
            .linarith only[en,iv,pee,pte,so,vn,zz10,zz2,zz9]
            .linarith only[an,KG,en,iv,lo,pos,pte,wm,zz10,zz6,zz8]
         .obtain zz8|zz8:=lt_or_ge i (1:ℤ)
          .obtain zz9|zz9:=lt_or_ge L6 (6:ℤ)
           .obtain ABU|ABU:=ABU
            .linarith only[ABU,zz1]
            .linarith only[ABU,zz2,zz9]
           .obtain ABU|ABU:=ABU
            .linarith only[ABU,zz1]
            .linarith only[ABU,zz6,zz9]
          .linarith only[an,KG,en,iv,lo,pos,pte,wm,zz6,zz7,zz8]
        .linarith only[eu,iv,pee,pte,vn,wv,zz4,zz5,zz6]
       .linarith only[an,KG,eu,ii,lo,pee,pos,vn,wm,wv,zz4,zz5]
      .obtain zz5|zz5:=lt_or_ge i (1:ℤ)
       .obtain zz6|zz6:=lt_or_ge k (107:ℤ)
        .obtain zz7|zz7:=lt_or_ge pt (14:ℤ)
         .obtain zz8|zz8:=lt_or_ge pg (2:ℤ)
          .linarith only[an,KG,en,ii,lo,pee,pge,pos,so,vn,wm,zz4,zz8]
          .linarith only[an,pge,pte,so,vn,wm,zz2,zz5,zz6,zz8]
         .linarith only[en,pee,pte,so,vn,zz4,zz5,zz6,zz7]
        .obtain zz7|zz7:=lt_or_ge pe (54:ℤ)
         .obtain zz8|zz8:=lt_or_ge pt (14:ℤ)
          .linarith only[an,KG,en,ii,iv,lo,pos,pte,wm,zz6,zz8]
          .linarith only[an,KG,eu,floor,lo,pee,pte,vn,wm,wv,zz5,zz7,zz8]
         .obtain zz8|zz8:=lt_or_ge k (112:ℤ)
          .obtain zz9|zz9:=lt_or_ge pt (14:ℤ)
           .linarith only[an,KG,en,ii,iv,lo,pos,pte,wm,zz6,zz9]
           .linarith only[pte,so,vn,wv,zz5,zz8,zz9]
          .obtain zz9|zz9:=lt_or_ge pe (56:ℤ)
           .obtain zz10|zz10:=lt_or_ge pt (14:ℤ)
            .linarith only[an,KG,eu,floor,ii,iv,lo,pee,pte,wm,zz10,zz8,zz9]
            .obtain zz11|zz11:=lt_or_ge L6 (7:ℤ)
             .obtain ABU|ABU:=ABU
              .linarith only[ABU,zz1]
              .linarith only[ABU,zz10,zz11]
             .obtain ABU|ABU:=ABU
              .linarith only[ABU,zz1]
              .linarith only[an,KG,eu,floor,lo,ABU,pee,pte,vn,wm,wv,zz11,zz5,zz9]
           .obtain zz10|zz10:=lt_or_ge k (115:ℤ)
            .obtain zz11|zz11:=lt_or_ge pt (15:ℤ)
             .obtain zz12|zz12:=lt_or_ge pt (14:ℤ)
              .linarith only[an,KG,en,ii,iv,lo,pos,pte,wm,zz12,zz8]
              .obtain zz13|zz13:=lt_or_ge k (113:ℤ)
               .obtain zz14|zz14:=lt_or_ge L6 (7:ℤ)
                .obtain ABU|ABU:=ABU
                 .linarith only[ABU,zz1]
                 .linarith only[ABU,zz12,zz14]
                .obtain ABU|ABU:=ABU
                 .linarith only[ABU,zz1]
                 .linarith only[ABU,zz11,zz14]
               .obtain zz14|zz14:=lt_or_ge L6 (7:ℤ)
                .obtain ABU|ABU:=ABU
                 .linarith only[ABU,zz1]
                 .linarith only[ABU,zz12,zz14]
                .obtain ABU|ABU:=ABU
                 .linarith only[ABU,zz1]
                 .linarith only[ABU,zz11,zz14]
             .linarith only[en,pee,pte,so,vn,zz10,zz11,zz5,zz9]
            .obtain zz11|zz11:=lt_or_ge pe (57:ℤ)
             .linarith only[an,KG,eu,ii,lo,pee,pos,vn,wm,wv,zz10,zz11]
             .obtain zz12|zz12:=lt_or_ge pt (15:ℤ)
              .linarith only[an,KG,en,ii,iv,lo,pos,pte,wm,zz10,zz12]
              .obtain zz13|zz13:=lt_or_ge pg (2:ℤ)
               .linarith only[KG,en,ii,lo,pge,pos,pte,rn,vn,wv,zz12,zz13]
               .linarith only[an,KG,en,ii,lo,pge,pos,so,vn,wm,wv,zz13]
       .obtain zz6|zz6:=lt_or_ge pe (56:ℤ)
        .obtain zz7|zz7:=lt_or_ge pt (14:ℤ)
         .obtain zz8|zz8:=lt_or_ge pe (54:ℤ)
          .obtain zz9|zz9:=lt_or_ge k (104:ℤ)
           .obtain zz10|zz10:=lt_or_ge pe (53:ℤ)
            .obtain zz11|zz11:=lt_or_ge pt (13:ℤ)
             .linarith only[an,KG,en,lo,pee,pos,pte,so,vn,wm,zz11,zz4,zz5]
             .obtain zz12|zz12:=lt_or_ge pe (52:ℤ)
              .linarith only[eu,iv,pee,pte,vn,wv,zz11,zz12,zz9]
              .obtain zz13|zz13:=lt_or_ge pg (2:ℤ)
               .linarith only[KG,lo,pee,pge,pos,pte,vn,wv,zz10,zz11,zz13,zz5,zz9]
               .linarith only[an,iv,pge,pte,so,vn,wm,zz11,zz13,zz9]
            .linarith only[an,KG,en,lo,pee,pos,so,vn,wm,zz10,zz5,zz9]
           .linarith only[an,KG,en,iv,lo,pos,pte,wm,zz5,zz7,zz9]
          .linarith only[an,KG,en,lo,pee,pos,pte,so,vn,wm,zz5,zz7,zz8]
         .linarith only[an,KG,en,lo,pos,pte,so,vn,wm,wv,zz5,zz7]
        .linarith only[an,KG,en,lo,pee,pos,so,vn,wm,wv,zz5,zz6]
   .linarith only[an,KG,en,ii,pos,rn,so,vn,wm,wv,zz1]
set_option maxHeartbeats 12000000
def FC3:ueU:=⟨8,10,-5,-1,-10,18,-14,10,0⟩
theorem OI5 {j l:ℕ} (lj:l+3<=j) (hl:l=1):FC3.EXz 1 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node WW O7 pos floor fee9
 have Ln:(2:ℤ)^l=2:=by rw[hl];decide
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=Lw ft lj
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so₀⟩:=ft.st
 have so:4*v-3*i<=2*k-w:=OD so₀ bn
 simp only[Ln,cond_true] at lo gg tt ng cs
 have YU:0<=D \/k-r+w<= -3*2 \/3*2<=k-r+w \/k-r+w=2 \/k-r+w= -2:=by
  by_cases hd:0<=D
  .exact Or.inl hd
  exact Or.inr (ng (by omega)).1
 obtain ⟨pg,pge⟩:=gg
 obtain ⟨pt,pte⟩:=tt
 obtain ⟨pe,pee⟩:=Int.dvd_of_emod_eq_zero er
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .have APx:0<=w \/ -w<=k:=OC zero
  have K3:v<=0 \/2<=r/\ w<=0:=OE z3 ii iv
  have K8:v<=0 \/0<=w \/1-w<=k:=OE z3 ii iv
  have LC:k<=1 \/1<=r \/w<= -1 \/1<=w \/1<=i \/1<=v \/4<=O7/\ 20*k-43<=O7:=by
   clear * - ii vn rn g0 fee9
   by_cases ck:2<=k/\ r=0/\ w=0/\ i=0/\ v=0
   .obtain ⟨hc,hr,hw,hi,hv⟩:=ck
    have:=fee9 hc hr hw g0 hi hv
    omega
   omega
  have nd:=node g0
  have K4:i+v<=0 \/e=0:=OF nd ii vn iv
  have sh:=WW g0
  have Mr:r<=0 \/2<=r \/w<=0 \/2<=w \/k<=1:=OC sh
  have gp:¬0<g:=OC g0
  suffices answer:0<=8*k+10*r-5*e-1*w-10*g+18*i-14*v+10*(2*D)+1*O7 by
   simp only[ueU.value,FC3,Ln,if_neg gp]
   linarith only[answer]
  by_contra! hn
  have KG:0<=-1-(8*k+10*r-5*e-1*w-10*g+18*i-14*v+10*(2*D)+1*O7):=OC hn
  obtain UB|UB:=lt_or_ge pe (0:ℤ)
  .linarith only[eu,pee,rn,UB]
  .obtain zz1|zz1:=lt_or_ge pe (1:ℤ)
   .obtain K3|K3:=K3
    .obtain APx|APx:=APx
     .obtain K4|K4:=K4
      .obtain YU|YU|YU|YU|YU:=YU
       .linarith only[KG,en,g0,ii,ki,YU,pee,pos,K3,wi,UB]
       .linarith only[eu,ki,YU,K4,pee,vn,APx,zz1]
       .linarith only[KG,en,g0,ii,lo,YU,pee,pos,K3,wi,UB]
       .obtain LC|LC|LC|LC|LC|LC|LC:=LC
        .linarith only[YU,K4,LC,vn,wi]
        .linarith only[KG,g0,ii,lo,YU,pee,pos,LC,K3,wi,UB]
        .linarith only[LC,APx]
        .linarith only[KG,g0,ii,lo,YU,pee,pos,LC,K3,wi,UB]
        .linarith only[K4,LC,vn]
        .linarith only[LC,K3]
        .linarith only[KG,en,g0,ii,lo,YU,pee,LC,K3,wi,UB]
       .linarith only[eu,ki,YU,K4,pee,vn,APx,zz1]
      .obtain YU|YU|YU|YU|YU:=YU
       .linarith only[KG,en,g0,ii,ki,YU,pee,pos,K3,wi,UB]
       .linarith only[iv,ki,YU,K4,pee,vn,APx,zz1]
       .linarith only[KG,en,g0,ii,lo,YU,pee,pos,K3,wi,UB]
       .obtain LC|LC|LC|LC|LC|LC|LC:=LC
        .linarith only[KG,en,g0,lo,YU,pee,pos,LC,K3,wi,UB]
        .linarith only[K4,pee,LC,zz1]
        .linarith only[LC,APx]
        .linarith only[KG,g0,lo,YU,K4,pos,LC,K3,wi]
        .linarith only[KG,en,g0,lo,YU,pee,pos,LC,K3,wi,UB]
        .linarith only[LC,K3]
        .linarith only[KG,en,g0,ii,lo,YU,pee,LC,K3,wi,UB]
       .linarith only[iv,ki,YU,K4,pee,vn,APx,zz1]
     .obtain YU|YU|YU|YU|YU:=YU
      .linarith only[KG,en,g0,ii,ki,YU,pee,pos,K3,wi,UB]
      .linarith only[eu,YU,pee,APx,zz1]
      .linarith only[KG,en,g0,ii,lo,YU,pee,pos,K3,wi,UB]
      .obtain LC|LC|LC|LC|LC|LC|LC:=LC
       .linarith only[KG,en,g0,lo,YU,pee,pos,LC,K3,wi,UB]
       .linarith only[KG,g0,ii,lo,YU,pee,pos,LC,K3,wi,UB]
       .linarith only[KG,en,g0,ii,lo,YU,pee,pos,LC,K3,UB]
       .linarith only[KG,g0,ii,lo,YU,pee,pos,LC,K3,wi,UB]
       .linarith only[KG,en,g0,lo,YU,pee,pos,LC,K3,wi,UB]
       .linarith only[LC,K3]
       .linarith only[KG,en,g0,ii,lo,YU,pee,LC,K3,wi,UB]
      .linarith only[eu,YU,pee,APx,zz1]
    .linarith only[eu,pee,K3,zz1]
   .obtain K8|K8|K8:=K8
    .linarith only[KG,en,g0,ii,ki,lo,pee,pos,so,K8,zz1]
    .linarith only[KG,en,g0,ii,ki,lo,pee,pos,so,K8,zz1]
    .linarith only[KG,en,g0,ii,iv,lo,pee,pos,so,K8,zz1]
 have gp:0<g:=OC ge
 have K2:16<=g:=OD gp pge
 have K6:v<=0 \/e=1:=OE ii iv ve
 rcases ht with ⟨gr,X4,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .suffices answer:0<=8*k+10*r-5*e-1*w-10*g+18*i-14*v+10*(2*D)+1*O7 by
   simp only[ueU.value,FC3,Ln,if_pos gp]
   linarith only[answer]
  by_contra! hn
  have KG:0<=-1-(8*k+10*r-5*e-1*w-10*g+18*i-14*v+10*(2*D)+1*O7):=OC hn
  obtain X4|X4:=X4
  .linarith only[KG,eu,X4,gr,ii,lo,pos,so,K2,vn]
  .linarith only[KG,eu,X4,ii,iv,ki,lo,pos,so,K2]
 .have M8:v<=0 \/2<=r:=OE ii iv vr
  have AwR:0<=D:=OD YU kn
  let Lg:=8*pg-D
  have Lq:2*Lg=g-2*D:=by unfold Lg;clear * - pge;omega
  let Lo:=pe-1*Lg
  have L7:2*Lo=r-g+2*D-e:=by unfold Lo;clear * - pee Lq;omega
  suffices answer:0<=8*k+10*r-5*e-1*w-10*g+18*i-14*v+10*(2*D)+1*O7 by
   simp only[ueU.value,FC3,Ln,if_pos gp]
   linarith only[answer]
  by_contra! hn
  have KG:0<=-1-(8*k+10*r-5*e-1*w-10*g+18*i-14*v+10*(2*D)+1*O7):=OC hn
  obtain UB|UB:=lt_or_ge Lo (0:ℤ)
  .obtain zz1|zz1:=lt_or_ge Lg (1:ℤ)
   .linarith only[L7,eu,Lq,rn,UB,zz1]
   .obtain zz2|zz2:=lt_or_ge k (0:ℤ)
    .linarith only[Lq,iv,kn,lg,so,vn,zz1,zz2]
    .linarith only[KG,L7,eu,iv,lg,pos,so,UB,zz2]
  .obtain M8|M8:=M8
   .linarith only[KG,L7,ii,kn,lg,pos,rn,so,M8,UB]
   .linarith only[KG,L7,ii,iv,kn,lg,pos,so,M8,UB]
 .have K5:v<=0 \/a=1:=OE ii iv va
  let L6:=pt/2
  have ABU:0<=D \/pt=2*L6+1:=by
   by_cases hd:0<=D
   .exact Or.inl hd
   obtain ⟨E2K,hz75⟩:=(ng (by omega)).2
   unfold L6;clear * - hz75 pte;omega
  suffices answer:0<=8*k+10*r-5*e-1*w-10*g+18*i-14*v+10*(2*D)+1*O7 by
   simp only[ueU.value,FC3,Ln,if_pos gp]
   linarith only[answer]
  by_contra! hn
  have KG:0<=-1-(8*k+10*r-5*e-1*w-10*g+18*i-14*v+10*(2*D)+1*O7):=OC hn
  obtain UB|UB:=lt_or_ge v (1:ℤ)
  .obtain zz1|zz1:=lt_or_ge pe (6:ℤ)
   .obtain zz2|zz2:=lt_or_ge D (0:ℤ)
    .obtain zz3|zz3:=lt_or_ge pg (2:ℤ)
     .obtain zz4|zz4:=lt_or_ge pe (5:ℤ)
      .linarith only[an,eu,iv,pee,K2,vn,wm,wv,zz4]
      .obtain zz5|zz5:=lt_or_ge k (11:ℤ)
       .obtain zz6|zz6:=lt_or_ge i (1:ℤ)
        .linarith only[an,eu,pee,so,K2,vn,wm,zz1,zz5,zz6]
        .obtain zz7|zz7:=lt_or_ge e (1:ℤ)
         .linarith only[an,iv,pee,K2,vn,wm,wv,zz1,zz7]
         .obtain zz8|zz8:=lt_or_ge k (10:ℤ)
          .obtain zz9|zz9:=lt_or_ge pt (10:ℤ)
           .linarith only[an,eu,iv,pee,pte,so,K2,vn,wm,zz1,zz9]
           .linarith only[iv,pee,pte,so,vn,zz4,zz7,zz8,zz9]
          .linarith only[KG,lo,pee,pge,pos,so,UB,zz3,zz4,zz6,zz7,zz8]
       .obtain zz6|zz6:=lt_or_ge pt (11:ℤ)
        .linarith only[an,eu,pee,pte,K2,wm,zz1,zz5,zz6]
        .obtain zz7|zz7:=lt_or_ge i (1:ℤ)
         .obtain zz8|zz8:=lt_or_ge k (12:ℤ)
          .linarith only[an,pee,pge,pte,wm,wp,zz1,zz3,zz6,zz7,zz8]
          .obtain zz9|zz9:=lt_or_ge e (1:ℤ)
           .linarith only[an,KG,ii,lo,pee,pos,wm,wp,UB,zz1,zz8,zz9]
           .linarith only[KG,ii,lo,pee,pge,pos,wp,UB,zz3,zz4,zz8,zz9]
         .linarith only[KG,en,lo,pee,pge,pos,so,UB,zz3,zz4,zz5,zz7]
     .linarith only[an,eu,iv,pee,pge,vn,wm,wv,zz1,zz3]
    .linarith only[an,KG,eu,ii,pos,so,K2,vn,wm,wv,zz2]
   .obtain zz2|zz2:=lt_or_ge k (11:ℤ)
    .linarith only[an,KG,lo,pee,pos,so,vn,wm,zz1,zz2]
    .obtain zz3|zz3:=lt_or_ge pt (11:ℤ)
     .obtain zz4|zz4:=lt_or_ge L6 (5:ℤ)
      .obtain ABU|ABU:=ABU
       .linarith only[an,KG,eu,ii,ABU,pee,pos,pte,so,vn,wm,zz1,zz3]
       .linarith only[an,KG,eu,ii,lo,ABU,pos,pte,so,wm,UB,zz2,zz4]
      .obtain ABU|ABU:=ABU
       .linarith only[an,KG,eu,ii,ABU,pee,pos,pte,so,vn,wm,zz1,zz3]
       .linarith only[ABU,zz3,zz4]
     .obtain zz4|zz4:=lt_or_ge k (12:ℤ)
      .obtain zz5|zz5:=lt_or_ge i (1:ℤ)
       .linarith only[en,pee,pte,so,vn,zz1,zz3,zz4,zz5]
       .obtain zz6|zz6:=lt_or_ge pt (12:ℤ)
        .linarith only[an,KG,eu,lo,pos,pte,so,wm,UB,zz2,zz5,zz6]
        .obtain zz7|zz7:=lt_or_ge L6 (6:ℤ)
         .obtain ABU|ABU:=ABU
          .linarith only[an,KG,ABU,pee,pos,so,vn,wm,zz1,zz4]
          .linarith only[ABU,zz6,zz7]
         .obtain ABU|ABU:=ABU
          .linarith only[an,KG,ABU,pee,pos,so,vn,wm,zz1,zz4]
          .linarith only[en,iv,ABU,pee,pte,so,vn,zz1,zz4,zz7]
      .obtain zz5|zz5:=lt_or_ge D (0:ℤ)
       .obtain zz6|zz6:=lt_or_ge pg (2:ℤ)
        .linarith only[KG,en,ii,lo,pee,pge,pos,wv,UB,zz1,zz4,zz6]
        .obtain zz7|zz7:=lt_or_ge i (1:ℤ)
         .obtain zz8|zz8:=lt_or_ge pe (11:ℤ)
          .linarith only[an,eu,pee,pge,vn,wm,wv,zz6,zz7,zz8]
          .obtain zz9|zz9:=lt_or_ge pg (3:ℤ)
           .linarith only[an,KG,en,ii,lo,pee,pge,pos,so,vn,wm,zz8,zz9]
           .linarith only[an,KG,eu,ii,lo,pge,pos,so,vn,wm,wv,zz9]
         .linarith only[an,KG,eu,lo,pge,pos,so,vn,wm,wv,zz6,zz7]
       .linarith only[an,KG,eu,ii,pos,so,vn,wm,wv,zz4,zz5]
  .obtain K5|K5:=K5
   .linarith only[K5,UB]
   .linarith only[KG,eu,ii,lo,pos,so,K2,K5,wm,wv,UB]
set_option maxHeartbeats 12000000
def FC2:ueU:=⟨22,31,-45,-1,-31,65,-60,31,0⟩
theorem OI4 {j l:ℕ} (lj:l+3<=j) (hl:4<=l):FC2.Afq 2 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node WW O7 pos floor
 have Q0:(16:ℤ)∣(2:ℤ)^l:=pow_dvd_pow (2:ℤ) hl
 have lh:(16:ℤ)<=(2:ℤ)^l:=Int.le_of_dvd (by positivity) Q0
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=Lw ft lj
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so₀⟩:=ft.st
 have so:4*v-3*i<=2*k-w:=OD so₀ bn
 have YU:0<=(2:ℤ)^l*D \/k-r+w<= -3*(2:ℤ)^l \/3*(2:ℤ)^l<=k-r+w \/k-r+w=(2:ℤ)^l \/k-r+w= -(2:ℤ)^l:=by
  by_cases hd:0<=(2:ℤ)^l*D
  .exact Or.inl hd
  exact Or.inr (ng (lt_of_not_ge hd)).1
 have hi9:k-r+w=0 \/k-r+w<= -(2:ℤ)^l \/(2:ℤ)^l<=k-r+w:=OC stp
 simp only[cond_true] at cs
 obtain ⟨pg,pge⟩:=(show (128:ℤ)∣g from (show (8:ℤ)*16∣8*(2:ℤ)^l from mul_dvd_mul_left _ Q0).trans gg)
 obtain ⟨pt,pte⟩:=Q0.trans tt
 obtain ⟨pd,pde⟩:=Q0.trans dd
 obtain ⟨pe,pee⟩:=Int.dvd_of_emod_eq_zero er
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .have APx:0<=w \/ -w<=k:=OC zero
  have K3:v<=0 \/2<=r/\ w<=0:=OE z3 ii iv
  have K8:v<=0 \/0<=w \/1-w<=k:=OE z3 ii iv
  have nd:=node g0
  have K4:i+v<=0 \/e=0:=OF nd ii vn iv
  have sh:=WW g0
  have Mr:r<=0 \/2<=r \/w<=0 \/2<=w \/k<=1:=OC sh
  have gp:¬0<g:=OC g0
  let Lo:=pe+8*pd
  have L7:2*Lo=r+(2:ℤ)^l*D-e:=by unfold Lo;clear * - pee pde;omega
  let L6:=pe+8*pt
  have QL:2*L6=k+w-e:=by unfold L6;clear * - pee pte;omega
  suffices answer:0<=22*k+31*r-45*e-1*w-31*g+65*i-60*v+31*((2:ℤ)^l*D)+2*O7 by
   simp only[ueU.value,FC2,if_neg gp]
   linarith only[answer]
  by_contra! hn
  have KG:0<=-1-(22*k+31*r-45*e-1*w-31*g+65*i-60*v+31*((2:ℤ)^l*D)+2*O7):=OC hn
  obtain UB|UB:=lt_or_ge e (1:ℤ)
  .obtain zz1|zz1:=lt_or_ge i (1:ℤ)
   .obtain APx|APx:=APx
    .obtain zl|zl:=zl
     .obtain K3|K3:=K3
      .obtain hi9|hi9|hi9:=hi9
       .linarith only[KG,g0,hi9,ii,pos,rn,K3,wi,zl,UB]
       .linarith only[KG,g0,hi9,ii,ki,lh,pos,K3,APx,zl,UB]
       .linarith only[KG,floor,g0,hi9,lh,lo,rn,K3,wi,UB,zz1]
      .linarith only[KG,floor,g0,ii,iv,so,K3,zl,UB]
     .linarith only[KG,g0,ii,ki,pos,so,APx,zl,UB,zz1]
    .obtain K3|K3:=K3
     .obtain zl|zl:=zl
      .obtain hi9|hi9|hi9:=hi9
       .linarith only[KG,g0,hi9,ii,pos,rn,K3,wi,zl,UB]
       .linarith only[KG,g0,hi9,ii,ki,lo,pos,K3,APx,UB]
       .linarith only[KG,floor,g0,hi9,lh,lo,rn,K3,wi,UB,zz1]
      .linarith only[KG,g0,ii,ki,pos,K3,APx,zl,UB]
     .obtain zl|zl:=zl
      .linarith only[KG,floor,g0,ii,iv,so,K3,zl,UB]
      .obtain K8|K8|K8:=K8
       .linarith only[KG,g0,ii,ki,pos,K8,APx,zl,UB]
       .linarith only[KG,g0,ki,pos,so,K8,zl,UB,zz1]
       .linarith only[KG,g0,ii,iv,pos,so,K8,zl,UB]
   .obtain APx|APx:=APx
    .obtain zl|zl:=zl
     .obtain hi9|hi9|hi9:=hi9
      .linarith only[KG,g0,hi9,ii,iv,pos,rn,wi,zl,UB,zz1]
      .linarith only[KG,g0,hi9,iv,ki,lo,pos,APx,UB,zz1]
      .linarith only[KG,floor,g0,hi9,iv,lh,lo,rn,wi,UB,zz1]
     .linarith only[KG,g0,ii,iv,ki,pos,APx,zl,UB,zz1]
    .obtain zl|zl:=zl
     .obtain hi9|hi9|hi9:=hi9
      .linarith only[KG,g0,hi9,ii,iv,pos,rn,wi,zl,UB,zz1]
      .linarith only[KG,g0,hi9,iv,ki,lh,pos,rn,zl,UB,zz1]
      .linarith only[KG,floor,g0,hi9,iv,lh,rn,wi,zl,UB,zz1]
     .linarith only[KG,g0,iv,ki,pos,APx,zl,UB,zz1]
  .obtain zz1|zz1:=lt_or_ge Lo (0:ℤ)
   .obtain zz2|zz2:=lt_or_ge Lo (-8:ℤ)
    .obtain K4|K4:=K4
     .obtain zl|zl:=zl
      .linarith only[KG,L7,eu,floor,g0,ii,K4,rn,wi,zl,zz2]
      .obtain APx|APx:=APx
       .linarith only[L7,eu,ki,K4,vn,APx,zl,zz2]
       .linarith only[L7,eu,APx,zl,zz2]
     .linarith only[K4,UB]
    .obtain K4|K4:=K4
     .obtain APx|APx:=APx
      .obtain YU|YU|YU|YU|YU:=YU
       .linarith only[L7,eu,YU,rn,zz1]
       .linarith only[L7,eu,ki,lh,lo,YU,K4,vn,APx,zz1]
       .linarith only[KG,eu,g0,ii,lh,lo,YU,K4,pos,rn,wi]
       .linarith only[KG,L7,eu,floor,g0,ii,lh,lo,YU,K4,wi,zz2]
       .linarith only[L7,eu,ki,lo,YU,K4,vn,APx,zz1]
      .obtain zl|zl:=zl
       .obtain YU|YU|YU|YU|YU:=YU
        .linarith only[L7,eu,YU,rn,zz1]
        .linarith only[L7,eu,lh,lo,YU,APx,zz1]
        .linarith only[KG,eu,floor,g0,ii,lh,lo,YU,K4,rn,wi]
        .linarith only[KG,L7,eu,floor,g0,ii,lh,lo,YU,K4,wi,zz2]
        .linarith only[KG,eu,g0,ii,ki,lh,YU,K4,pos,APx,zl]
       .linarith only[L7,eu,APx,zl,zz1]
     .linarith only[K4,UB]
   .obtain zz2|zz2:=lt_or_ge Lo (1:ℤ)
    .obtain zz3|zz3:=lt_or_ge L6 (0:ℤ)
     .obtain APx|APx:=APx
      .linarith only[KG,L7,eu,g0,ki,QL,pos,so,APx,zz1,zz3]
      .linarith only[eu,QL,APx,zz3]
     .obtain zz4|zz4:=lt_or_ge k (1:ℤ)
      .linarith only[KG,L7,g0,QL,pos,so,vn,UB,zz1,zz3,zz4]
      .obtain K4|K4:=K4
       .linarith only[KG,L7,eu,g0,ii,K4,pos,so,zz1,zz4]
       .linarith only[K4,UB]
    .obtain K4|K4:=K4
     .linarith only[KG,L7,eu,g0,ii,ki,K4,pos,so,zz2]
     .linarith only[K4,UB]
 have gp:0<g:=OC ge
 have K2:8*(2:ℤ)^l<=g:=Int.le_of_dvd gp gg
 have K6:v<=0 \/e=1:=OE ii iv ve
 rcases ht with ⟨gr,X4,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .suffices answer:0<=22*k+31*r-45*e-1*w-31*g+65*i-60*v+31*((2:ℤ)^l*D)+2*O7 by
   simp only[ueU.value,FC2,if_pos gp]
   linarith only[answer]
  by_contra! hn
  have KG:0<=-1-(22*k+31*r-45*e-1*w-31*g+65*i-60*v+31*((2:ℤ)^l*D)+2*O7):=OC hn
  obtain X4|X4:=X4
  .linarith only[KG,eu,X4,gr,ii,iv,lh,lo,pos,so,K2]
  .linarith only[KG,eu,X4,ii,iv,ki,lh,lo,pos,so,K2]
 .have M8:v<=0 \/2<=r:=OE ii iv vr
  let Lg:=8*pg-pd
  have Lq:16*Lg=g-(2:ℤ)^l*D:=by unfold Lg;clear * - pge pde;omega
  let Lo:=pe-8*Lg
  have L7:2*Lo=r-g+(2:ℤ)^l*D-e:=by unfold Lo;clear * - pee Lq;omega
  suffices answer:0<=22*k+31*r-45*e-1*w-31*g+65*i-60*v+31*((2:ℤ)^l*D)+2*O7 by
   simp only[ueU.value,FC2,if_pos gp]
   linarith only[answer]
  by_contra! hn
  have KG:0<=-1-(22*k+31*r-45*e-1*w-31*g+65*i-60*v+31*((2:ℤ)^l*D)+2*O7):=OC hn
  obtain UB|UB:=lt_or_ge Lo (0:ℤ)
  .obtain zz1|zz1:=lt_or_ge Lg (1:ℤ)
   .linarith only[L7,eu,Lq,rn,UB,zz1]
   .linarith only[KG,L7,eu,Lq,iv,kn,lg,pos,so,UB,zz1]
  .obtain zz1|zz1:=lt_or_ge Lg (1:ℤ)
   .obtain zz2|zz2:=lt_or_ge Lo (1:ℤ)
    .obtain zz3|zz3:=lt_or_ge k (1:ℤ)
     .obtain zz4|zz4:=lt_or_ge e (1:ℤ)
      .linarith only[KG,L7,ii,kn,pos,rn,so,UB,zz3,zz4]
      .obtain zz5|zz5:=lt_or_ge Lg (0:ℤ)
       .linarith only[L7,eu,Lq,rn,zz2,zz5]
       .linarith only[KG,L7,Lq,kn,pos,so,vn,UB,zz3,zz4,zz5]
     .obtain M8|M8:=M8
      .linarith only[KG,L7,eu,Lq,ii,kn,pos,M8,UB,zz1,zz3]
      .linarith only[KG,eu,Lq,ii,iv,kn,pos,so,M8,zz1]
    .linarith only[KG,L7,eu,ii,iv,kn,pos,rn,so,zz2]
   .linarith only[KG,eu,Lq,ii,iv,kn,lg,pos,so,zz1]
 .have K5:v<=0 \/a=1:=OE ii iv va
  have MM:g=8*(2:ℤ)^l \/16*(2:ℤ)^l<=g:=by
   obtain ⟨u9,h9⟩:=gg
   have z9:0<8*(2:ℤ)^l:=by positivity
   have z10:1<=u9:=(le_of_mul_le_mul_left (by rw[mul_one,<-h9];exact K2) z9)
   by_cases one:u9=1
   .left;rw[h9,one,mul_one]
   right
   have mx:=mul_le_mul_of_nonneg_left (show 2<=u9 by omega) z9.le
   linarith only[h9,mx]
  have LL:0<=(2:ℤ)^l*D \/k-r+w<=9*(2:ℤ)^l \/11*(2:ℤ)^l<=k-r+w:=by
   by_cases hd:0<=(2:ℤ)^l*D
   .exact Or.inl hd
   obtain ⟨u9,h9⟩:=(ng (lt_of_not_ge hd)).2
   right
   have pp:0<=2*(2:ℤ)^l:=by positivity
   rcases (show u9<=4 \/5<=u9 by omega) with TD|TD
   .left;linarith only[h9,mul_le_mul_of_nonneg_left TD pp]
   right;linarith only[h9,mul_le_mul_of_nonneg_left TD pp]
  suffices answer:0<=22*k+31*r-45*e-1*w-31*g+65*i-60*v+31*((2:ℤ)^l*D)+2*O7 by
   simp only[ueU.value,FC2,if_pos gp]
   linarith only[answer]
  by_contra! hn
  have KG:0<=-1-(22*k+31*r-45*e-1*w-31*g+65*i-60*v+31*((2:ℤ)^l*D)+2*O7):=OC hn
  obtain UB|UB:=lt_or_ge v (1:ℤ)
  .obtain zz1|zz1:=lt_or_ge pe (43:ℤ)
   .obtain LL|LL|LL:=LL
    .linarith only[an,KG,eu,lh,pee,pos,so,LL,K2,vn,wm,wv,zz1]
    .linarith only[an,eu,iv,lh,pee,so,LL,K2,vn,wm,zz1]
    .linarith only[an,KG,eu,lh,lo,pee,pos,LL,K2,vn,wm,wv,zz1]
   .obtain zz2|zz2:=lt_or_ge i (1:ℤ)
    .obtain zz3|zz3:=lt_or_ge e (1:ℤ)
     .obtain MM|MM:=MM
      .obtain LL|LL|LL:=LL
       .linarith only[an,KG,eu,ii,pee,pos,so,LL,vn,wm,wv,zz1]
       .linarith only[an,KG,eu,ii,lh,lo,pos,so,LL,K2,vn,wm]
       .linarith only[KG,floor,MM,ii,lo,pee,pos,LL,vn,wm,wv,zz1,zz2,zz3]
      .linarith only[an,KG,MM,ii,lh,lo,pos,so,vn,wm,wv,zz3]
     .obtain zz4|zz4:=lt_or_ge pt (12:ℤ)
      .obtain MM|MM:=MM
       .obtain LL|LL|LL:=LL
        .linarith only[an,KG,eu,ii,pee,pos,so,LL,vn,wm,wv,zz1]
        .linarith only[an,KG,eu,ii,lh,lo,pos,so,LL,K2,vn,wm]
        .linarith only[KG,floor,MM,lo,pee,pte,LL,wp,UB,zz1,zz2,zz3,zz4]
       .linarith only[an,KG,eu,floor,MM,lo,pee,so,vn,wm,wp,zz1,zz2]
      .obtain zz5|zz5:=lt_or_ge pe (46:ℤ)
       .linarith only[an,KG,eu,floor,lo,pee,pte,K2,wm,wp,UB,zz2,zz4,zz5]
       .obtain zz6|zz6:=lt_or_ge pg (2:ℤ)
        .linarith only[KG,floor,lo,pee,pge,pte,K2,wp,UB,zz2,zz3,zz4,zz5,zz6]
        .obtain MM|MM:=MM
         .obtain LL|LL|LL:=LL
          .linarith only[an,KG,eu,ii,pee,pos,so,LL,vn,wm,wv,zz1]
          .linarith only[an,KG,eu,ii,lh,lo,pos,so,LL,K2,vn,wm]
          .linarith only[an,KG,eu,floor,MM,lo,pge,LL,wm,wp,UB,zz2,zz6]
         .linarith only[an,KG,eu,MM,ii,lo,pge,pos,so,wm,wp,UB,zz6]
    .obtain MM|MM:=MM
     .obtain LL|LL|LL:=LL
      .linarith only[an,KG,eu,ii,pee,pos,so,LL,vn,wm,wv,zz1]
      .linarith only[an,KG,eu,ii,lh,lo,pos,so,LL,K2,vn,wm]
      .linarith only[an,KG,eu,MM,lh,lo,pos,LL,vn,wm,wv,zz2]
     .linarith only[an,KG,eu,MM,ii,lh,lo,pge,pos,so,wm,wp,UB]
  .obtain MM|MM:=MM
   .obtain LL|LL|LL:=LL
    .linarith only[an,KG,eu,ii,lh,pos,so,LL,K2,wm,wv,UB]
    .linarith only[an,KG,eu,ii,lh,lo,pos,so,LL,K2,vn,wm]
    .linarith only[KG,eu,floor,MM,ii,lh,lo,pos,LL,wv,UB]
   .linarith only[an,KG,eu,MM,ii,lh,lo,pos,so,wm,wv,UB]
set_option maxHeartbeats 12000000
def FC0:ueU:=⟨21,24,-14,-3,-24,24,-49,24,0⟩
theorem OI2 {j l:ℕ} (lj:l+3<=j) (hl:l=3):FC0.Idp 1 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node WW O7 pos floor fee9 low
 have Ln:(2:ℤ)^l=8:=by rw[hl];decide
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=Lw ft lj
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so₀⟩:=ft.st
 have so:4*v-3*i<=2*k-w:=OD so₀ bn
 simp only[Ln,cond_true] at lo gg tt ng cs
 have YU:0<=D \/k-r+w<= -3*8 \/3*8<=k-r+w \/k-r+w=8 \/k-r+w= -8:=by
  by_cases hd:0<=D
  .exact Or.inl hd
  exact Or.inr (ng (by omega)).1
 obtain ⟨pg,pge⟩:=gg
 obtain ⟨pt,pte⟩:=tt
 obtain ⟨pe,pee⟩:=Int.dvd_of_emod_eq_zero er
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .have APx:0<=w \/ -w<=k:=OC zero
  have K3:v<=0 \/2<=r/\ w<=0:=OE z3 ii iv
  have K8:v<=0 \/0<=w \/1-w<=k:=OE z3 ii iv
  have LC:k<=1 \/1<=r \/w<= -1 \/1<=w \/1<=i \/1<=v \/4<=O7/\ 20*k-43<=O7:=by
   clear * - ii vn rn g0 fee9
   by_cases ck:2<=k/\ r=0/\ w=0/\ i=0/\ v=0
   .obtain ⟨hc,hr,hw,hi,hv⟩:=ck
    have:=fee9 hc hr hw g0 hi hv
    omega
   omega
  have AqA:k<=5 \/1<=r \/w<=0 \/2<=w \/i<=0 \/20*k-54<=O7:=by
   clear * - ii vn rn g0 iv low
   by_cases ck:6<=k/\ r=0/\ w=1/\ i=1
   .obtain ⟨hc,hr,hw,hi⟩:=ck
    have:=low hc hr hw g0 hi
    omega
   omega
  have nd:=node g0
  have K4:i+v<=0 \/e=0:=OF nd ii vn iv
  have sh:=WW g0
  have Mr:r<=0 \/2<=r \/w<=0 \/2<=w \/k<=1:=OC sh
  have gp:¬0<g:=OC g0
  suffices answer:0<=21*k+24*r-14*e-3*w-24*g+24*i-49*v+24*(8*D)+1*O7 by
   simp only[ueU.value,FC0,Ln,if_neg gp]
   linarith only[answer]
  by_contra! hn
  have KG:0<=-1-(21*k+24*r-14*e-3*w-24*g+24*i-49*v+24*(8*D)+1*O7):=OC hn
  obtain UB|UB:=lt_or_ge e (1:ℤ)
  .obtain zz1|zz1:=lt_or_ge pe (1:ℤ)
   .obtain K3|K3:=K3
    .obtain APx|APx:=APx
     .obtain YU|YU|YU|YU|YU:=YU
      .linarith only[KG,g0,ki,YU,pos,rn,so,K3,UB]
      .linarith only[iv,ki,YU,pee,vn,APx,UB,zz1]
      .linarith only[KG,floor,g0,iv,lo,YU,rn,K3,wi,UB]
      .obtain AqA|AqA|AqA|AqA|AqA|AqA:=AqA
       .linarith only[iv,AqA,YU,vn,wi]
       .linarith only[AqA,pee,UB,zz1]
       .linarith only[KG,floor,g0,lo,AqA,YU,pos,rn,K3,UB]
       .linarith only[iv,AqA,pee,vn,wi,UB,zz1]
       .linarith only[KG,floor,g0,lo,AqA,YU,rn,K3,wi,UB]
       .linarith only[KG,g0,iv,lo,AqA,YU,rn,K3,wi,UB]
      .linarith only[iv,ki,YU,pee,vn,APx,UB,zz1]
     .obtain YU|YU|YU|YU|YU:=YU
      .linarith only[KG,g0,ki,YU,pos,rn,so,K3,UB]
      .linarith only[YU,pee,APx,UB,zz1]
      .linarith only[KG,floor,g0,iv,lo,YU,rn,K3,wi,UB]
      .obtain AqA|AqA|AqA|AqA|AqA|AqA:=AqA
       .linarith only[iv,AqA,YU,vn,wi]
       .linarith only[AqA,pee,UB,zz1]
       .linarith only[KG,floor,g0,lo,AqA,YU,pos,rn,K3,UB]
       .linarith only[iv,AqA,pee,vn,wi,UB,zz1]
       .linarith only[KG,floor,g0,lo,AqA,YU,rn,K3,wi,UB]
       .linarith only[KG,g0,iv,lo,AqA,YU,rn,K3,wi,UB]
      .linarith only[KG,g0,ki,lo,YU,pos,K3,APx,UB]
    .linarith only[pee,K3,UB,zz1]
   .obtain zz2|zz2:=lt_or_ge i (1:ℤ)
    .obtain APx|APx:=APx
     .obtain YU|YU|YU|YU|YU:=YU
      .linarith only[KG,en,g0,iv,YU,pee,pos,so,APx,zz1,zz2]
      .linarith only[KG,g0,lo,YU,pos,so,vn,APx,UB,zz2]
      .linarith only[KG,en,g0,ii,iv,lo,YU,pee,pos,wi,zz1]
      .obtain K3|K3:=K3
       .linarith only[KG,en,floor,g0,lo,YU,pee,K3,wi,zz1,zz2]
       .linarith only[KG,en,floor,g0,ii,iv,lo,YU,pee,K3,zz1]
      .linarith only[KG,g0,ki,lo,YU,pos,so,APx,UB,zz2]
     .obtain K3|K3:=K3
      .obtain YU|YU|YU|YU|YU:=YU
       .linarith only[KG,g0,ki,YU,pos,rn,so,K3,UB]
       .linarith only[KG,floor,g0,ki,lo,YU,K3,APx,UB,zz2]
       .linarith only[KG,en,g0,lo,YU,pee,pos,K3,wi,zz1]
       .linarith only[KG,en,g0,lo,YU,pee,pos,K3,wi,zz1]
       .linarith only[KG,g0,ki,lo,YU,pos,K3,APx,UB]
      .obtain YU|YU|YU|YU|YU:=YU
       .linarith only[KG,g0,ii,iv,YU,pos,so,K3,APx,UB]
       .linarith only[KG,floor,g0,ii,iv,ki,lo,YU,APx,UB]
       .linarith only[KG,floor,g0,ii,iv,lo,YU,K3,UB]
       .linarith only[KG,floor,g0,ii,iv,lo,YU,K3,UB]
       .obtain K8|K8|K8:=K8
        .linarith only[KG,g0,ki,lo,YU,pos,K8,APx,UB]
        .linarith only[KG,g0,ki,lo,YU,pos,so,K8,UB,zz2]
        .linarith only[KG,g0,ii,iv,lo,YU,pos,so,K8,UB]
    .obtain zz3|zz3:=lt_or_ge pe (4:ℤ)
     .obtain APx|APx:=APx
      .obtain YU|YU|YU|YU|YU:=YU
       .linarith only[KG,g0,iv,ki,YU,pos,rn,so,UB,zz2]
       .linarith only[KG,g0,iv,ki,lo,YU,pos,APx,UB,zz2]
       .linarith only[KG,en,floor,g0,iv,lo,YU,pee,wi,zz1,zz2]
       .linarith only[KG,en,g0,iv,lo,YU,pee,pos,wi,zz1,zz2]
       .linarith only[iv,ki,YU,pee,vn,APx,UB,zz3]
      .obtain YU|YU|YU|YU|YU:=YU
       .linarith only[KG,en,g0,ii,iv,YU,pee,pos,so,APx,UB,zz1]
       .linarith only[KG,g0,iv,ki,lo,YU,pos,APx,UB,zz2]
       .linarith only[KG,en,floor,g0,iv,lo,YU,pee,wi,zz1,zz2]
       .linarith only[KG,en,g0,iv,lo,YU,pee,pos,wi,zz1,zz2]
       .linarith only[YU,pee,APx,UB,zz3]
     .linarith only[KG,en,g0,iv,ki,lo,pee,pos,so,zz2,zz3]
  .obtain zz1|zz1:=lt_or_ge pe (4:ℤ)
   .obtain zz2|zz2:=lt_or_ge pe (0:ℤ)
    .linarith only[eu,pee,rn,zz2]
    .obtain K4|K4:=K4
     .obtain APx|APx:=APx
      .obtain YU|YU|YU|YU|YU:=YU
       .linarith only[KG,g0,ii,ki,YU,K4,pee,pos,so,UB,zz2]
       .linarith only[KG,eu,g0,ii,ki,lo,YU,K4,pos,APx]
       .linarith only[KG,floor,g0,ii,lo,YU,K4,pee,wi,UB,zz2]
       .linarith only[KG,floor,g0,ii,lo,YU,K4,pee,wi,UB,zz2]
       .linarith only[eu,ki,YU,K4,pee,vn,APx,zz1]
      .obtain YU|YU|YU|YU|YU:=YU
       .linarith only[KG,g0,ii,ki,YU,K4,pee,pos,wi,UB,zz2]
       .linarith only[eu,YU,pee,APx,zz1]
       .linarith only[KG,floor,g0,ii,lo,YU,K4,pee,wi,UB,zz2]
       .linarith only[KG,floor,g0,ii,lo,YU,K4,pee,wi,UB,zz2]
       .linarith only[eu,YU,pee,APx,zz1]
     .linarith only[K4,UB]
   .obtain K4|K4:=K4
    .linarith only[KG,g0,ii,ki,lo,K4,pee,pos,so,UB,zz1]
    .linarith only[K4,UB]
 have gp:0<g:=OC ge
 have K2:64<=g:=OD gp pge
 have K6:v<=0 \/e=1:=OE ii iv ve
 rcases ht with ⟨gr,X4,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .suffices answer:0<=21*k+24*r-14*e-3*w-24*g+24*i-49*v+24*(8*D)+1*O7 by
   simp only[ueU.value,FC0,Ln,if_pos gp]
   linarith only[answer]
  by_contra! hn
  have KG:0<=-1-(21*k+24*r-14*e-3*w-24*g+24*i-49*v+24*(8*D)+1*O7):=OC hn
  obtain X4|X4:=X4
  .linarith only[KG,eu,X4,gr,iv,lo,pos,so,K2,vn]
  .linarith only[KG,eu,X4,ii,iv,ki,lo,pos,so,K2]
 .have M8:v<=0 \/2<=r:=OE ii iv vr
  have AwR:0<=D:=OD YU kn
  let Lg:=8*pg-D
  have Lq:8*Lg=g-8*D:=by unfold Lg;clear * - pge;omega
  let Lo:=pe-4*Lg
  have L7:2*Lo=r-g+8*D-e:=by unfold Lo;clear * - pee Lq;omega
  suffices answer:0<=21*k+24*r-14*e-3*w-24*g+24*i-49*v+24*(8*D)+1*O7 by
   simp only[ueU.value,FC0,Ln,if_pos gp]
   linarith only[answer]
  by_contra! hn
  have KG:0<=-1-(21*k+24*r-14*e-3*w-24*g+24*i-49*v+24*(8*D)+1*O7):=OC hn
  obtain UB|UB:=lt_or_ge Lo (0:ℤ)
  .obtain zz1|zz1:=lt_or_ge Lg (1:ℤ)
   .linarith only[L7,eu,Lq,rn,UB,zz1]
   .obtain zz2|zz2:=lt_or_ge k (2:ℤ)
    .linarith only[Lq,iv,kn,lg,so,vn,zz1,zz2]
    .linarith only[KG,L7,eu,iv,lg,pos,so,UB,zz2]
  .obtain M8|M8:=M8
   .linarith only[KG,en,L7,kn,pos,rn,so,M8,UB]
   .obtain K6|K6:=K6
    .linarith only[KG,en,L7,kn,pos,so,K6,M8,UB]
    .linarith only[KG,L7,ii,iv,kn,pos,so,K6,M8,UB]
 .have K5:v<=0 \/a=1:=OE ii iv va
  let L6:=pt/2
  have ABU:0<=D \/pt=2*L6+1:=by
   by_cases hd:0<=D
   .exact Or.inl hd
   obtain ⟨E2K,hz75⟩:=(ng (by omega)).2
   unfold L6;clear * - hz75 pte;omega
  suffices answer:0<=21*k+24*r-14*e-3*w-24*g+24*i-49*v+24*(8*D)+1*O7 by
   simp only[ueU.value,FC0,Ln,if_pos gp]
   linarith only[answer]
  by_contra! hn
  have KG:0<=-1-(21*k+24*r-14*e-3*w-24*g+24*i-49*v+24*(8*D)+1*O7):=OC hn
  obtain UB|UB:=lt_or_ge i (1:ℤ)
  .obtain zz1|zz1:=lt_or_ge pe (24:ℤ)
   .obtain zz2|zz2:=lt_or_ge D (0:ℤ)
    .obtain zz3|zz3:=lt_or_ge pt (10:ℤ)
     .linarith only[an,eu,pee,pte,so,K2,vn,wm,UB,zz1,zz3]
     .obtain zz4|zz4:=lt_or_ge k (44:ℤ)
      .obtain zz5|zz5:=lt_or_ge v (1:ℤ)
       .obtain zz6|zz6:=lt_or_ge pt (11:ℤ)
        .obtain zz7|zz7:=lt_or_ge k (43:ℤ)
         .obtain zz8|zz8:=lt_or_ge pe (23:ℤ)
          .obtain zz9|zz9:=lt_or_ge k (42:ℤ)
           .linarith only[an,pte,so,K2,vn,wm,UB,zz3,zz9]
           .obtain zz10|zz10:=lt_or_ge L6 (5:ℤ)
            .obtain ABU|ABU:=ABU
             .linarith only[ABU,zz2]
             .linarith only[ABU,zz10,zz3]
            .obtain ABU|ABU:=ABU
             .linarith only[ABU,zz2]
             .linarith only[ABU,zz10,zz6]
          .obtain zz9|zz9:=lt_or_ge L6 (5:ℤ)
           .obtain ABU|ABU:=ABU
            .linarith only[ABU,zz2]
            .linarith only[ABU,zz3,zz9]
           .obtain ABU|ABU:=ABU
            .linarith only[ABU,zz2]
            .linarith only[ABU,zz6,zz9]
         .linarith only[an,KG,eu,ii,lo,pee,pos,pte,wm,zz1,zz5,zz6,zz7]
        .linarith only[an,pte,so,K2,vn,wm,UB,zz4,zz6]
       .linarith only[an,pte,so,K2,wm,UB,zz3,zz4,zz5]
      .obtain zz5|zz5:=lt_or_ge pt (11:ℤ)
       .obtain K5|K5:=K5
        .linarith only[an,KG,eu,ii,lo,pee,pos,pte,K5,wm,zz1,zz4,zz5]
        .linarith only[KG,eu,ii,iv,lo,pee,pos,pte,K5,wm,zz1,zz4,zz5]
       .obtain zz6|zz6:=lt_or_ge pg (2:ℤ)
        .obtain zz7|zz7:=lt_or_ge pe (22:ℤ)
         .obtain zz8|zz8:=lt_or_ge e (1:ℤ)
          .linarith only[an,pee,K2,vn,wm,wv,UB,zz7,zz8]
          .obtain zz9|zz9:=lt_or_ge pe (21:ℤ)
           .linarith only[an,eu,pee,K2,vn,wm,wv,UB,zz9]
           .obtain zz10|zz10:=lt_or_ge k (46:ℤ)
            .linarith only[pee,pge,pte,wp,UB,zz10,zz5,zz6,zz8,zz9]
            .obtain K5|K5:=K5
             .linarith only[KG,ii,lo,pee,pge,pos,K5,wp,zz10,zz6,zz8,zz9]
             .linarith only[KG,eu,ii,lo,pee,pge,pos,K2,K5,wm,wp,wv,UB,zz10,zz6,zz7,zz8,zz9]
         .linarith only[KG,lo,pee,pge,pos,pte,vn,wp,wv,zz5,zz6,zz7]
        .linarith only[an,eu,pee,pge,vn,wm,wv,UB,zz1,zz6]
    .linarith only[an,KG,eu,pos,so,K2,vn,wm,wv,UB,zz2]
   .obtain zz2|zz2:=lt_or_ge k (43:ℤ)
    .linarith only[an,KG,eu,lo,pee,pos,so,vn,wm,UB,zz1,zz2]
    .obtain zz3|zz3:=lt_or_ge pe (25:ℤ)
     .obtain zz4|zz4:=lt_or_ge pt (11:ℤ)
      .obtain zz5|zz5:=lt_or_ge L6 (5:ℤ)
       .obtain ABU|ABU:=ABU
        .linarith only[an,KG,eu,iv,ABU,pee,pos,pte,so,wm,UB,zz1,zz4]
        .linarith only[an,KG,eu,ii,iv,lo,ABU,pee,pos,pte,wm,zz2,zz3,zz5]
       .obtain ABU|ABU:=ABU
        .linarith only[an,KG,eu,iv,ABU,pee,pos,pte,so,wm,UB,zz1,zz4]
        .linarith only[ABU,zz4,zz5]
      .obtain zz5|zz5:=lt_or_ge v (1:ℤ)
       .obtain zz6|zz6:=lt_or_ge k (49:ℤ)
        .obtain zz7|zz7:=lt_or_ge D (0:ℤ)
         .obtain zz8|zz8:=lt_or_ge pt (12:ℤ)
          .obtain zz9|zz9:=lt_or_ge k (47:ℤ)
           .obtain zz10|zz10:=lt_or_ge pg (2:ℤ)
            .linarith only[KG,en,ii,lo,pee,pge,pos,pte,zz1,zz10,zz2,zz5,zz8]
            .linarith only[an,eu,pee,pge,pte,wm,zz10,zz2,zz3,zz8]
           .linarith only[an,KG,eu,ii,lo,pee,pos,pte,wm,zz3,zz5,zz8,zz9]
          .obtain zz9|zz9:=lt_or_ge L6 (6:ℤ)
           .obtain ABU|ABU:=ABU
            .linarith only[ABU,zz7]
            .linarith only[ABU,zz8,zz9]
           .obtain ABU|ABU:=ABU
            .linarith only[ABU,zz7]
            .linarith only[en,ABU,pee,pte,so,vn,UB,zz1,zz6,zz9]
         .linarith only[an,KG,eu,pee,pos,so,vn,wm,UB,zz1,zz6,zz7]
        .obtain zz7|zz7:=lt_or_ge D (0:ℤ)
         .obtain zz8|zz8:=lt_or_ge pt (13:ℤ)
          .obtain zz9|zz9:=lt_or_ge L6 (6:ℤ)
           .obtain ABU|ABU:=ABU
            .linarith only[ABU,zz7]
            .linarith only[an,KG,eu,floor,lo,ABU,pee,pte,wm,UB,zz3,zz5,zz6,zz9]
           .obtain ABU|ABU:=ABU
            .linarith only[ABU,zz7]
            .linarith only[ABU,zz8,zz9]
          .linarith only[an,KG,eu,floor,lo,pee,pte,vn,wm,wv,UB,zz3,zz8]
         .linarith only[an,KG,eu,floor,pee,vn,wm,wv,UB,zz3,zz6,zz7]
       .obtain zz6|zz6:=lt_or_ge D (0:ℤ)
        .obtain zz7|zz7:=lt_or_ge pt (12:ℤ)
         .obtain zz8|zz8:=lt_or_ge pg (2:ℤ)
          .linarith only[KG,en,ii,iv,lo,pee,pge,pos,pte,so,zz1,zz4,zz8]
          .linarith only[an,eu,pee,pge,pte,wm,zz2,zz3,zz7,zz8]
         .obtain K5|K5:=K5
          .linarith only[K5,zz5]
          .linarith only[KG,eu,lo,pee,pos,pte,K5,wm,wv,UB,zz3,zz5,zz7]
        .linarith only[an,KG,eu,ii,pee,pos,wm,wv,zz2,zz3,zz5,zz6]
     .obtain zz4|zz4:=lt_or_ge D (0:ℤ)
      .obtain zz5|zz5:=lt_or_ge pt (13:ℤ)
       .obtain zz6|zz6:=lt_or_ge k (51:ℤ)
        .obtain zz7|zz7:=lt_or_ge pt (12:ℤ)
         .obtain zz8|zz8:=lt_or_ge pe (26:ℤ)
          .obtain zz9|zz9:=lt_or_ge k (47:ℤ)
           .obtain zz10|zz10:=lt_or_ge pt (11:ℤ)
            .linarith only[an,KG,eu,iv,lo,pee,pos,pte,so,wm,UB,zz10,zz3]
            .obtain zz11|zz11:=lt_or_ge pg (2:ℤ)
             .linarith only[KG,en,ii,iv,lo,pee,pge,pos,pte,zz11,zz2,zz3,zz7]
             .linarith only[an,pge,pte,so,vn,wm,UB,zz10,zz11,zz9]
           .obtain K5|K5:=K5
            .linarith only[an,KG,eu,ii,lo,pee,pos,pte,K5,wm,zz7,zz8,zz9]
            .linarith only[KG,eu,iv,lo,pee,pos,pte,so,K5,wm,UB,zz3,zz7]
          .linarith only[an,KG,eu,iv,lo,pee,pos,pte,so,wm,UB,zz7,zz8]
         .obtain zz8|zz8:=lt_or_ge L6 (6:ℤ)
          .obtain ABU|ABU:=ABU
           .linarith only[ABU,zz4]
           .linarith only[ABU,zz7,zz8]
          .obtain ABU|ABU:=ABU
           .linarith only[ABU,zz4]
           .linarith only[ABU,zz5,zz8]
        .obtain zz7|zz7:=lt_or_ge v (1:ℤ)
         .linarith only[an,KG,eu,ii,lo,pos,pte,so,wm,zz5,zz6,zz7]
         .obtain zz8|zz8:=lt_or_ge pe (26:ℤ)
          .obtain K5|K5:=K5
           .linarith only[K5,zz7]
           .linarith only[KG,eu,ii,iv,lo,pee,pos,pte,K5,wm,zz5,zz6,zz8]
          .obtain zz9|zz9:=lt_or_ge L6 (6:ℤ)
           .obtain ABU|ABU:=ABU
            .linarith only[ABU,zz4]
            .linarith only[an,KG,eu,ii,iv,lo,ABU,pos,pte,so,wm,zz6,zz9]
           .obtain ABU|ABU:=ABU
            .linarith only[ABU,zz4]
            .linarith only[ABU,zz5,zz9]
       .obtain zz6|zz6:=lt_or_ge pe (27:ℤ)
        .obtain zz7|zz7:=lt_or_ge v (1:ℤ)
         .obtain zz8|zz8:=lt_or_ge pt (14:ℤ)
          .obtain zz9|zz9:=lt_or_ge pe (26:ℤ)
           .obtain zz10|zz10:=lt_or_ge pg (2:ℤ)
            .linarith only[KG,en,floor,lo,pee,pge,pte,wp,UB,zz10,zz3,zz5,zz7]
            .linarith only[an,eu,pee,pge,pte,so,vn,wm,UB,zz10,zz8,zz9]
           .obtain zz10|zz10:=lt_or_ge k (53:ℤ)
            .obtain zz11|zz11:=lt_or_ge pg (2:ℤ)
             .linarith only[KG,en,ii,lo,pee,pge,pos,pte,zz11,zz2,zz7,zz8,zz9]
             .linarith only[an,eu,pee,pge,pte,wm,zz11,zz2,zz6,zz8]
            .obtain zz11|zz11:=lt_or_ge pg (2:ℤ)
             .linarith only[KG,en,ii,lo,pee,pge,pos,pte,zz10,zz11,zz7,zz8,zz9]
             .linarith only[an,eu,pee,pge,pte,wm,zz10,zz11,zz6,zz8]
          .linarith only[an,KG,eu,floor,lo,pee,pte,vn,wm,wv,UB,zz6,zz8]
         .linarith only[an,KG,eu,lo,pee,pos,pte,wm,wv,UB,zz5,zz6,zz7]
        .obtain zz7|zz7:=lt_or_ge k (56:ℤ)
         .obtain zz8|zz8:=lt_or_ge pt (14:ℤ)
          .obtain zz9|zz9:=lt_or_ge k (55:ℤ)
           .obtain zz10|zz10:=lt_or_ge v (1:ℤ)
            .obtain zz11|zz11:=lt_or_ge pe (29:ℤ)
             .obtain zz12|zz12:=lt_or_ge e (1:ℤ)
              .obtain zz13|zz13:=lt_or_ge pe (28:ℤ)
               .obtain zz14|zz14:=lt_or_ge k (53:ℤ)
                .linarith only[en,pee,pte,so,vn,UB,zz14,zz5,zz6]
                .obtain zz15|zz15:=lt_or_ge pg (2:ℤ)
                 .linarith only[KG,en,ii,lo,pee,pge,pos,pte,zz10,zz14,zz15,zz6,zz8]
                 .linarith only[an,pee,pge,pte,wm,zz12,zz13,zz14,zz15,zz8]
               .linarith only[an,KG,lo,pee,pos,pte,so,wm,UB,zz10,zz12,zz13,zz8]
              .obtain zz13|zz13:=lt_or_ge k (54:ℤ)
               .obtain zz14|zz14:=lt_or_ge pg (2:ℤ)
                .linarith only[an,KG,ii,lo,pee,pge,pos,pte,so,K2,vn,wm,wp,UB,zz1,zz10,zz12,zz14,zz5]
                .linarith only[an,pge,pte,so,vn,wm,UB,zz13,zz14,zz5]
               .linarith only[an,KG,eu,ii,lo,pee,pos,pte,wm,zz10,zz11,zz13,zz8]
             .linarith only[an,KG,lo,pee,pos,pte,so,vn,wm,UB,zz11,zz5,zz9]
            .obtain K6|K6:=K6
             .linarith only[K6,zz10]
             .linarith only[pee,pte,so,K6,UB,zz10,zz5,zz6,zz9]
           .obtain K5|K5:=K5
            .linarith only[an,KG,eu,ii,lo,pos,pte,so,K5,wm,zz8,zz9]
            .linarith only[KG,eu,ii,iv,lo,pos,pte,so,K5,wm,zz8,zz9]
          .linarith only[en,pee,pte,so,vn,UB,zz6,zz7,zz8]
         .obtain zz8|zz8:=lt_or_ge L6 (7:ℤ)
          .obtain ABU|ABU:=ABU
           .linarith only[ABU,zz4]
           .linarith only[an,KG,eu,ii,iv,lo,ABU,pos,pte,so,wm,zz7,zz8]
          .obtain zz9|zz9:=lt_or_ge pg (2:ℤ)
           .linarith only[an,KG,eu,ii,iv,lo,pge,pos,wm,wv,zz7,zz9]
           .linarith only[an,KG,eu,lo,pge,pos,so,vn,wm,wv,UB,zz9]
      .linarith only[an,KG,eu,pos,so,vn,wm,wv,UB,zz2,zz4]
  .obtain zz1|zz1:=lt_or_ge pe (21:ℤ)
   .linarith only[an,eu,iv,pee,K2,vn,wm,wv,zz1]
   .obtain zz2|zz2:=lt_or_ge D (0:ℤ)
    .obtain zz3|zz3:=lt_or_ge pt (11:ℤ)
     .obtain zz4|zz4:=lt_or_ge pe (22:ℤ)
      .linarith only[an,eu,iv,pee,pte,so,K2,vn,wm,zz3,zz4]
      .obtain zz5|zz5:=lt_or_ge e (1:ℤ)
       .obtain zz6|zz6:=lt_or_ge pe (23:ℤ)
        .linarith only[an,iv,pee,pte,so,K2,vn,wm,zz3,zz5,zz6]
        .obtain zz7|zz7:=lt_or_ge L6 (5:ℤ)
         .obtain ABU|ABU:=ABU
          .linarith only[ABU,zz2]
          .linarith only[an,KG,iv,lo,ABU,pos,pte,so,K2,vn,wm,zz5,zz7]
         .obtain ABU|ABU:=ABU
          .linarith only[ABU,zz2]
          .linarith only[ABU,zz3,zz7]
       .obtain zz6|zz6:=lt_or_ge k (42:ℤ)
        .obtain zz7|zz7:=lt_or_ge pt (10:ℤ)
         .obtain zz8|zz8:=lt_or_ge pe (24:ℤ)
          .linarith only[an,eu,iv,pee,pte,so,K2,vn,wm,zz7,zz8]
          .linarith only[an,KG,eu,iv,lo,pee,pos,pte,so,vn,wm,zz7,zz8]
         .obtain zz8|zz8:=lt_or_ge pe (23:ℤ)
          .obtain zz9|zz9:=lt_or_ge k (41:ℤ)
           .linarith only[iv,pee,pte,so,vn,zz4,zz5,zz7,zz9]
           .obtain zz10|zz10:=lt_or_ge L6 (5:ℤ)
            .obtain ABU|ABU:=ABU
             .linarith only[ABU,zz2]
             .linarith only[ABU,zz10,zz7]
            .obtain ABU|ABU:=ABU
             .linarith only[ABU,zz2]
             .linarith only[ABU,zz10,zz3]
          .linarith only[iv,pee,pte,so,vn,zz5,zz6,zz7,zz8]
        .obtain zz7|zz7:=lt_or_ge L6 (5:ℤ)
         .obtain ABU|ABU:=ABU
          .linarith only[ABU,zz2]
          .linarith only[an,KG,eu,iv,lo,ABU,pos,pte,so,wm,UB,zz6,zz7]
         .obtain ABU|ABU:=ABU
          .linarith only[ABU,zz2]
          .linarith only[ABU,zz3,zz7]
     .obtain zz4|zz4:=lt_or_ge pg (2:ℤ)
      .obtain zz5|zz5:=lt_or_ge pe (22:ℤ)
       .obtain zz6|zz6:=lt_or_ge e (1:ℤ)
        .linarith only[an,iv,pee,K2,vn,wm,wv,zz5,zz6]
        .obtain zz7|zz7:=lt_or_ge k (45:ℤ)
         .linarith only[iv,pee,pge,pte,vn,wp,zz1,zz3,zz4,zz6,zz7]
         .linarith only[KG,iv,lo,pee,pge,pos,wp,UB,zz1,zz4,zz6,zz7]
       .linarith only[KG,en,iv,lo,pee,pge,pos,pte,wp,UB,zz3,zz4,zz5]
      .linarith only[an,KG,eu,iv,lo,pge,pos,so,vn,wm,wv,zz4]
    .linarith only[an,KG,eu,iv,pos,so,K2,vn,wm,wv,zz2]
end ProximityPrize.SubmissionBinaryLower.T60
