import ProximityPrize.SubmissionBinaryLower.BetaPlans76x3
import ProximityPrize.SubmissionBinaryLower.BetaReceiptEarlyOther76
import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.BPSplitDeep78
import ProximityPrize.SubmissionBinaryLower.CrossPrelude76

set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000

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
private abbrev _v0:FQ.E:=.v 0
private abbrev _v1:FQ.E:=.v 1
private abbrev _v2:FQ.E:=.v 2
private abbrev _v3:FQ.E:=.v 3
private abbrev _v4:FQ.E:=.v 4
private abbrev _v5:FQ.E:=.v 5
private abbrev _v6:FQ.E:=.v 6
private abbrev _v7:FQ.E:=.v 7
private abbrev _v8:FQ.E:=.v 8
private abbrev _v9:FQ.E:=.v 9
private abbrev _v10:FQ.E:=.v 10
private abbrev _v11:FQ.E:=.v 11
private abbrev _v12:FQ.E:=.v 12
private abbrev _v13:FQ.E:=.v 13
private abbrev _v14:FQ.E:=.v 14
private abbrev _v15:FQ.E:=.v 15
private abbrev _v16:FQ.E:=.v 16
private abbrev _v17:FQ.E:=.v 17
private abbrev _v18:FQ.E:=.v 18
private abbrev _v19:FQ.E:=.v 19
private abbrev _v20:FQ.E:=.v 20
private abbrev _v21:FQ.E:=.v 21
private abbrev _v22:FQ.E:=.v 22
private abbrev _v23:FQ.E:=.v 23
private abbrev _v24:FQ.E:=.v 24
private abbrev _v25:FQ.E:=.v 25
private abbrev _ra:FQ.R:=(_l (_k 0) _v8)
private abbrev _rb:FQ.R:=(_l (_k 0) _v9)
private abbrev _rc:FQ.R:=(_l (_k 0) _v7)
private abbrev _rd:FQ.R:=(_l (_k 0) (_s (_k 1) _v6))
private abbrev _re:FQ.R:=(_l (_k 0) (_s (_k 1) _v2))
private abbrev _rf:FQ.R:=(_l (_k 0) (_g (_s (_s (_s (_m 2 _v5) _v1) _v4) _v2)))
private abbrev _rg:FQ.R:=(_l (_k 0) (_a _v4 (_k 1)))
private abbrev _rh:FQ.R:=(_l (_k 0) (_s (_k (-1)) (_a (_s (_a (_a (_a (_a (_s (_a (_a (_m 316136 (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0))) (_m 1470912 _v4)) (_m 314511 _v2)) (_m 1480734 _v0)) (_m 13000 _v7)) (_m 1562000 _v10)) (_m 56791 _v9)) (_m 224671 _v8)) (_m 979588 _v6)) (_k 0))))
private abbrev _ri:FQ.R:=(_l (_k 0) _v4)
private abbrev _rj:FQ.R:=(_l (_k 0) (_g _v2))
private abbrev _rk:FQ.R:=(_l (_k 0) (_s _v0 (_m 2 _v11)))
private abbrev _rl:FQ.R:=(_l (_k 1) _v11)
private abbrev _rm:FQ.R:=(_l (_k 0) (_a _v10 (_k 1)))
private abbrev _rn:FQ.R:=(_l (_k 0) _v2)
private abbrev _ro:FQ.R:=(_l (_k 0) _v1)
private abbrev _rp:FQ.R:=(_l (_k 0) (_s (_s (_s (_m 2 _v5) _v1) _v4) _v2))
private abbrev _rq:FQ.R:=(_l (_k 0) _v20)
private abbrev _rr:FQ.R:=(_l (_k 0) (_s _v0 (_k 1)))
private abbrev _rs:FQ.R:=(_l (_k 0) (_g _v0))
private abbrev _rt:FQ.R:=(_l (_k 0) (_s _v1 _v6))
private abbrev _ru:FQ.R:=(_l (_k 0) _v10)
private abbrev _rv:FQ.R:=(_l (_k 0) (_s (_k (-1)) (_a (_s (_a (_a (_a (_a (_s (_a (_a (_m 316136 (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0))) (_m 1470912 _v4)) (_m 315511 _v2)) (_m 1472734 _v0)) (_m 5000 _v7)) (_m 1562000 _v10)) (_m 76791 _v9)) (_m 244671 _v8)) (_m 913588 _v6)) (_k 2984490))))
private abbrev _rw:FQ.R:=(_l (_k 0) (_s (_k (-1)) (_a (_s (_a (_a (_a (_a (_s (_a (_a (_m 316136 (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0))) (_m 1470912 _v4)) (_m 314511 _v2)) (_m 1480734 _v0)) (_m 13000 _v7)) (_m 1562000 _v10)) (_m 56791 _v9)) (_m 224671 _v8)) (_m 979588 _v6)) (_k 3014490))))
private abbrev _rx:FQ.R:=(_l (_k 0) (_a (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0)) (_k 7)))
private abbrev _ry:FQ.R:=(_l (_k 0) (_g (_a (_s _v6 _v1) (_m 2 _v13))))
private abbrev _rz:FQ.R:=(_l (_k 0) (_s (_a _v10 _v5) (_m 2 _v12)))
private abbrev _rA:FQ.R:=(_l (_k 0) (_s (_a (_a _v1 _v2) _v3) (_m 2 _v0)))
private abbrev _rB:FQ.R:=(_l (_k 0) (_a _v10 (_s (_a (_a _v1 _v2) _v3) (_m 2 _v0))))
private abbrev _rC:FQ.R:=(_l (_k 0) (_s _v2 (_k 1)))
private abbrev _rD:FQ.R:=(_l (_k 0) (_s (_k (-1)) (_a (_s (_a (_a (_a (_s (_s (_a (_m 217832 (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0))) (_m 2257344 _v4)) (_m 255312 _v2)) (_m 2257169 _v0)) (_m 2906816 _v7)) (_m 76791 _v9)) (_m 244671 _v8)) (_m 933588 _v6)) (_k 2964490))))
private abbrev _rE:FQ.R:=(_l (_k 0) (_g (_s (_s (_a (_a _v1 _v2) _v3) (_m 2 _v0)) (_m 2 _v14))))
private abbrev _rF:FQ.R:=(_t _v10 (_k 0))
private abbrev _rG:FQ.R:=(_l (_k 0) _v17)
private abbrev _rH:FQ.R:=(_l (_k 0) _v15)
private abbrev _rI:FQ.R:=(_l (_k 0) (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0)))
private abbrev _rJ:FQ.R:=(_l (_k 0) _v19)
private abbrev _rK:FQ.R:=(_l (_k 0) (_s (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0)) (_k 1)))
private abbrev _rL:FQ.R:=(_l (_k 0) _v0)
private abbrev _rM:FQ.R:=(_l _v16 (_a (_k 0) (_k 8000)))
private abbrev _rN:FQ.R:=(_l (_a (_a _v5 (_m 4 _v20)) (_m 2 _v15)) (_a (_m 2 _v19) (_k 286160)))
private abbrev _rO:FQ.R:=(_l (_k 0) _v18)
private abbrev _rP:FQ.R:=(_l (_k 0) (_s (_s (_a (_a _v1 _v2) _v3) (_m 2 _v0)) (_m 2 _v14)))
private abbrev _rQ:FQ.R:=(_l (_k 0) _v12)
private abbrev _rR:FQ.R:=(_l _v18 _v15)
private abbrev _rS:FQ.R:=(_l (_a (_a (_a (_a (_m 4000000 _v5) (_m 6291243 _v20)) (_m 3002490 _v15)) (_m 113582 _v17)) (_m 449342 _v18)) (_a (_a (_a (_m 3936928 _v19) (_m 283376 _v16)) (_m 1003588 _v21)) (_k 0xf44a40967f)))
private abbrev _rT:FQ.R:=(_l (_a (_k 0) (_k 45000)) _v16)
private abbrev _rU:FQ.R:=(_l (_k 0) (_a (_s _v6 _v1) (_m 2 _v13)))
private abbrev _rV:FQ.R:=(_l (_k 2) _v13)
private abbrev _rW:FQ.R:=(_l (_k 0) (_a (_s _v7 _v0) (_k 2)))
private abbrev _rX:FQ.R:=(_l (_k 0) (_s (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0)) _v1))
private abbrev _rY:FQ.R:=(_l (_k 1) _v12)
private abbrev _rZ:FQ.R:=(_l (_k 0) _v3)
private abbrev _r0:FQ.R:=(_l (_k 0) (_a (_s (_a (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0)) (_m 4 _v4)) (_m 4 _v1)) (_k 12)))
private abbrev _r1:FQ.R:=(_l (_k 0) (_s (_a (_a (_a _v10 (_s (_a (_a _v1 _v2) _v3) (_m 2 _v0))) _v5) (_k 1)) (_s (_a _v5 (_m 4 _v0)) _v2)))
private abbrev _r2:FQ.R:=(_l (_k 1) _v5)
private abbrev _r3:FQ.R:=(_l (_k 0) (_a (_a (_s (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0)) (_m 4 _v1)) (_m 4 _v4)) (_k 12)))
private abbrev _r4:FQ.R:=(_l (_a (_a (_m 1000000 _v5) (_m 2284487 _v20)) (_m 1142110 _v15)) (_a (_a (_m 1125920 _v19) (_m 108072 _v21)) (_k 284992999999)))
private abbrev _r5:FQ.R:=(_t _v14 (_k 0))
private abbrev _r6:FQ.R:=(_l (_k 0) (_s (_a (_a (_a (_m 2 _v10) (_m 2 (_s (_a (_a _v1 _v2) _v3) (_m 2 _v0)))) (_m 2 _v5)) (_k 3)) (_a (_m 3 _v1) (_k 1))))
private abbrev _r7:FQ.R:=(_l (_k 0) (_s (_k (-1)) (_a (_s (_a (_a (_a (_a (_s (_a (_a (_m 316136 (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0))) (_m 1470912 _v4)) (_m 314511 _v2)) (_m 1480734 _v0)) (_m 13000 _v7)) (_m 1562000 _v10)) (_m 56791 _v9)) (_m 224671 _v8)) (_m 979588 _v6)) (_k 6291243))))
private abbrev _r8:FQ.R:=(_l (_k 2) (_s (_a (_m 2 _v1) (_m 5 _v3)) (_m 2 _v0)))
private abbrev _r9:FQ.R:=(_l (_k 0) (_g _v1))
private abbrev _rba:FQ.R:=(_t _v14 (_k 1))
private abbrev _rbb:FQ.R:=(_l (_k 0) (_s (_s (_s (_a (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0)) (_m 3 _v2)) _v1) (_m 16 _v0)) (_m 3 _v4)))
private abbrev _rbc:FQ.R:=(_l (_k 0) (_s (_g (_a (_s (_a _v5 (_m 4 _v0)) _v2) (_s (_a (_a _v1 _v2) _v3) (_m 2 _v0)))) (_k 1)))
private abbrev _rbd:FQ.R:=(_l (_k 0) (_s (_s _v4 _v1) (_k 1)))
private abbrev _rbe:FQ.R:=(_l (_k 0) (_a (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0)) (_k 8)))
private abbrev _rbf:FQ.R:=(_l (_a (_a (_a (_m 3936928 _v19) (_m 283376 _v16)) (_m 1003588 _v21)) (_k 0xf43dc09680)) (_a (_a (_a (_a (_m 4000250 _v5) (_m 6291493 _v20)) (_m 3014740 _v15)) (_m 56791 _v17)) (_m 224671 _v18)))
private abbrev _rbg:FQ.R:=(_l (_a (_a (_a (_m 3936928 _v19) (_m 274000 _v16)) (_m 1003588 _v21)) (_k 0xf43dc09680)) (_a (_a (_a (_a (_m 4000250 _v5) (_m 6291493 _v20)) (_m 3014740 _v15)) (_m 56791 _v17)) (_m 224671 _v18)))
private abbrev _rbh:FQ.R:=(_l (_a (_a (_a (_m 3936928 _v19) (_m 283376 _v16)) (_m 1003588 _v21)) (_k 0xf41e809680)) (_a (_a (_a (_a (_m 4000125 _v5) (_m 6226368 _v20)) (_m 3014615 _v15)) (_m 56791 _v17)) (_m 224671 _v18)))
private abbrev _rbi:FQ.R:=(_t _v3 (_k 0))
private abbrev _rbj:FQ.R:=(_t _v3 (_k 1))
private abbrev _rbk:FQ.R:=(_l (_k 0) (_s (_s (_s (_k 1) _v1) _v3) (_m 6 _v0)))
private abbrev _rbl:FQ.R:=(_l (_k 0) (_s (_a (_a (_a _v10 (_s (_a (_a _v1 _v2) _v3) (_m 2 _v0))) _v5) (_k 1)) (_a (_s (_a _v5 (_m 4 _v0)) _v2) (_s (_a (_a _v1 _v2) _v3) (_m 2 _v0)))))
private abbrev _rbm:FQ.R:=(_l (_k 1) _v3)
private abbrev _rbn:FQ.R:=(_l (_k 0) (_s (_g (_a (_a (_a (_m 4 _v1) (_m 3 _v2)) (_m 4 _v3)) (_k 1))) (_k 1)))
private abbrev _rbo:FQ.R:=(_l (_k 0) (_s (_g (_s (_a _v5 (_m 4 _v0)) _v2)) (_k 1)))
private abbrev _rbp:FQ.R:=(_l (_k 2) _v5)
private abbrev _rbq:FQ.R:=(_l (_k 0) (_s (_a (_a (_a (_m 2 _v10) (_m 2 (_s (_a (_a _v1 _v2) _v3) (_m 2 _v0)))) (_m 2 _v5)) (_k 3)) (_a (_a (_a (_m 4 _v1) (_m 3 _v2)) (_m 4 _v3)) (_k 1))))
private abbrev _rbr:FQ.R:=(_l (_k 1) _v1)
private abbrev _rbs:FQ.R:=(_l (_a (_a (_m 16 _v19) _v16) (_k 2097176)) (_a (_a (_m 8 _v5) (_m 12 _v20)) (_m 7 _v15)))
private abbrev _rbt:FQ.R:=(_l (_k 1) _v0)
private abbrev _rbu:FQ.R:=(_l (_k 0) (_s (_s (_a (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0)) (_m 5 _v2)) (_m 3 _v1)) (_m 32 _v0)))
private abbrev _rbv:FQ.R:=(_l (_k 0) (_a (_s (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0)) (_m 4 _v1)) (_m 4 _v4)))
private abbrev _rbw:FQ.R:=(_l (_k 0) (_s _v5 (_m 2 _v12)))
private abbrev _rbx:FQ.R:=(_l (_k 1) _v14)
private abbrev _rby:FQ.R:=(_l (_k 0) _v5)
private abbrev _rbz:FQ.R:=(_t _v5 (_k 2))
private abbrev _rbA:FQ.R:=(_l (_k 0) (_a (_s (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0)) _v1) (_k 11)))
private abbrev _rbB:FQ.R:=(_t _v5 (_k 3))
private abbrev _rbC:FQ.R:=(_l (_a (_a (_a (_m 3936928 _v19) (_m 271000 _v16)) (_m 979588 _v21)) (_k 0xf537c09680)) (_a (_a (_a (_a (_m 4000250 _v5) (_m 6291493 _v20)) (_m 3014740 _v15)) (_m 56791 _v17)) (_m 224671 _v18)))
private abbrev _rbD:FQ.R:=(_l (_a (_a (_a (_m 3936928 _v19) (_m 344000 _v16)) (_m 913588 _v21)) (_k 0xf43dc09680)) (_a (_a (_a (_a (_m 4000250 _v5) (_m 6291493 _v20)) (_m 2984740 _v15)) (_m 76791 _v17)) (_m 244671 _v18)))
private abbrev _rbE:FQ.R:=(_l (_a (_a (_a (_m 3936928 _v19) (_m 348376 _v16)) (_m 933588 _v21)) (_k 0xf41e809680)) (_a (_a (_a (_a (_m 4000125 _v5) (_m 6226368 _v20)) (_m 2964615 _v15)) (_m 76791 _v17)) (_m 244671 _v18)))
private abbrev _rbF:FQ.R:=(_l _v18 _v17)
private abbrev _rbG:FQ.R:=(_l (_k 0) (_a (_s (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0)) _v1) (_m 3 _v2)))
private abbrev _rbH:FQ.R:=(_l (_k 0) (_s (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0)) (_k 16)))
private abbrev _rbI:FQ.R:=(_l (_k 0) (_s (_s (_a (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0)) (_m 4 _v4)) (_m 4 _v1)) (_m 4 _v2)))
private abbrev _rbJ:FQ.R:=(_t _v13 (_k 2))
private abbrev _rbK:FQ.R:=(_l (_k 3) _v5)
private abbrev _rbL:FQ.R:=(_l (_k 0) (_s (_k (-1)) (_s (_s (_a (_a (_a (_a (_s (_a (_a (_m 316136 (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0))) (_m 1470912 _v4)) (_m 314511 _v2)) (_m 1480734 _v0)) (_m 13000 _v7)) (_m 1562000 _v10)) (_m 56791 _v9)) (_m 224671 _v8)) (_m 979588 _v6)) (_k 3936928))))
private abbrev _rbM:FQ.R:=(_l (_k 2) _v14)
private abbrev _rbN:FQ.R:=(_l (_k 4) _v5)
private abbrev _rbO:FQ.R:=(_l (_k 0) (_g (_s _v0 (_m 2 _v11))))
private abbrev _rbP:FQ.R:=(_l (_k 1) _v13)
private abbrev _rbQ:FQ.R:=(_l (_k 0) (_a (_s (_s (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0)) (_m 3 _v1)) (_m 32 _v0)) (_k 15)))
private abbrev _rbR:FQ.R:=(_l (_k 0) (_a (_s (_k 1) _v5) (_m 2 _v12)))
private abbrev _rbS:FQ.R:=(_l (_k 0) (_a (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0)) (_k 12)))
private abbrev _rbT:FQ.R:=(_l (_k 0) (_s _v1 (_k 1)))
private abbrev _rbU:FQ.R:=(_l (_k 0) (_g (_s _v5 (_m 2 _v12))))
private abbrev _rbV:FQ.R:=(_t _v12 (_k 1))
private abbrev _rbW:FQ.R:=(_l (_k 2) _v12)
private abbrev _rbX:FQ.R:=(_l (_k 0) _v6)
private abbrev _rbY:FQ.R:=(_l (_k 0) (_a (_s (_s (_s (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0)) _v1) (_m 16 _v0)) (_m 3 _v4)) (_k 11)))
private abbrev _rbZ:FQ.R:=(_l (_a (_m 2 _v19) (_k 266160)) (_a (_a _v5 (_m 4 _v20)) (_m 2 _v15)))
private abbrev _rb0:FQ.R:=(_t _v5 (_k 1))
private abbrev _rb1:FQ.R:=(_l (_k 4) _v13)
private abbrev _rb2:FQ.R:=(_t _v1 (_k 1))
private abbrev _rb3:FQ.R:=(_t (_s (_a (_m 2 _v1) (_m 5 _v3)) (_m 2 _v0)) (_k 2))
private abbrev _rb4:FQ.R:=(_t _v13 (_k 4))
private abbrev _rb5:FQ.R:=(_t _v5 (_k 4))
private abbrev _rb6:FQ.R:=(_l (_k 2) _v11)
private abbrev _rb7:FQ.R:=(_l (_k 0) (_s _v0 (_k 5)))
private abbrev _rb8:FQ.R:=(_l (_k 3) _v11)
private abbrev _rb9:FQ.R:=(_t _v4 (_k 0))
private abbrev _rca:FQ.R:=(_t (_s (_a (_m 2 _v1) (_m 5 _v3)) (_m 2 _v0)) (_k 1))
private abbrev _rcb:FQ.R:=(_l (_k 1) (_s (_a (_m 2 _v1) (_m 5 _v3)) (_m 2 _v0)))
private abbrev _rcc:FQ.R:=(_l (_k 0) _v21)
private abbrev _rcd:FQ.R:=(_l (_m 2 _v16) (_a _v5 _v21))
private abbrev _rce:FQ.R:=(_l (_k 0) (_g (_s _v1 (_k 1))))
private abbrev _rcf:FQ.R:=(_l (_k 0) (_a (_s (_k 1) (_a (_s (_a (_a _v1 _v2) _v3) (_m 2 _v0)) _v5)) (_m 2 _v22)))
private abbrev _rcg:FQ.R:=(_t _v12 (_k 2))
private abbrev _rch:FQ.R:=(_t _v11 (_k 1))
private abbrev _rci:FQ.R:=(_l (_k 0) (_s (_g _v5) (_k 1)))
private abbrev _rcj:FQ.R:=(_l (_k 0) (_s (_a (_s (_a (_a _v1 _v2) _v3) (_m 2 _v0)) _v5) (_m 2 _v22)))
private abbrev _rck:FQ.R:=(_l (_k 0) (_s _v22 (_m 2 _v23)))
private abbrev _rcl:FQ.R:=(_l (_k 0) (_s (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0)) (_k (-3))))
private abbrev _rcm:FQ.R:=(_l (_k 2) _v1)
private abbrev _rcn:FQ.R:=(_t (_s (_a (_m 2 _v1) (_m 5 _v3)) (_m 2 _v0)) (_k 0))
private abbrev _rco:FQ.R:=(_t _v13 (_k 1))
private abbrev _rcp:FQ.R:=(_t _v0 (_k 3))
private abbrev _rcq:FQ.R:=(_l (_k 0) _v14)
private abbrev _rcr:FQ.R:=(_l (_k 0) (_s _v7 _v0))
private abbrev _rcs:FQ.R:=(_t _v23 (_k 0))
private abbrev _rct:FQ.R:=(_l (_k 0) (_s (_m 2 _v23) _v22))
private abbrev _rcu:FQ.R:=(_l (_k 0) (_s _v0 (_k 9)))
private abbrev _rcv:FQ.R:=(_t _v3 (_k (-1)))
private abbrev _rcw:FQ.R:=(_l (_k 5) _v13)
private abbrev _rcx:FQ.R:=(_l (_k (-4)) _v3)
private abbrev _rcy:FQ.R:=(_l (_k 0) (_s _v4 (_k 5)))
private abbrev _rcz:FQ.R:=(_l (_k (-1)) _v3)
private abbrev _rcA:FQ.R:=(_l (_k 4) _v1)
private abbrev _rcB:FQ.R:=(_t (_a (_a (_a (_k 11001363863) (_m (-2622) (_a (_a _v20 _v15) _v16))) (_m (-748) _v19)) (_m 260 _v17)) (_a (_k 9724484550) (_m 3172 _v21)))
private abbrev _rcC:FQ.R:=(_l (_a (_a (_a (_m 3936928 _v19) (_m 279000 _v16)) (_m 1003588 _v21)) (_k 0xf43dc09680)) (_a (_a (_a (_a (_m 4000250 _v5) (_m 6291493 _v20)) (_m 3014740 _v15)) (_m 56791 _v17)) (_m 224671 _v18)))
private abbrev _rcD:FQ.R:=(_t (_s (_a (_a (_a (_k 11001363863) (_m (-2622) (_a (_a _v20 _v15) _v16))) (_m (-748) _v19)) (_m 260 _v17)) (_a _v5 (_k 5242874))) (_a (_k 9719241675) (_m 3171 _v21)))
private abbrev _rcE:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_k (-0x10109224e79469415d2)) (_m 0x409b01b839e574 _v5)) (_m 0x605c8da607269c _v20)) (_m 0x2d4ce1972538b8 _v15)) (_m (-0x39072429d54dc2) _v19)) (_m (-0x5ba2eae9b6c76) _v16)) (_m 453370820096090 _v17)) (_m 0x5bc24d549cd50 _v18)) (_m (-4729563786424984) _v21)) (_k 0))
private abbrev _rcF:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_k (-0x1011ff6c15078097654)) (_m 0x409b018d915485 _v5)) (_m 0x605d0585f88ab6 _v20)) (_m 0x2d4d5998cdb67c _v15)) (_m (-0x3906173dfb0d7a) _v19)) (_m (-0x5b9b68b41842c) _v16)) (_m 453168984477820 _v17)) (_m 0x5bc24d549cd50 _v18)) (_m (-4729760504685216) _v21)) (_k 0))
private abbrev _rcG:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_k (-0x10128fd2a7262ce62aa)) (_m 0x409ad3c03ee47d _v5)) (_m 0x605d7728733f66 _v20)) (_m 0x2d4dcb3b486b2c _v15)) (_m (-0x3905f6d3184a9a) _v19)) (_m (-0x5b944e8c6cf7c) _v16)) (_m 453120588258780 _v17)) (_m 0x5bc24d549cd50 _v18)) (_m (-4729366882025448) _v21)) (_k 0))
private abbrev _rcH:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_k (-0x2021244985c4f3c700a)) (_m 0x8136036f4ca465 _v5)) (_m 0xc0b91b4a56132e _v20)) (_m 0x5a99c32d7b7d48 _v15)) (_m (-0x720e4852a61330) _v19)) (_m (-0xb745d5d1cae86) _v16)) (_m 906741639709880 _v17)) (_m 0xb7849aa796770 _v18)) (_m (-9459127567819176) _v21)) (_k 0))
private abbrev _rcI:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_k (-0x2023fed7e0ab227310e)) (_m 0x81360319fb8287 _v5)) (_m 0xc0ba0b0a38db62 _v20)) (_m 0x5a9ab330cc78d0 _v15)) (_m (-0x720c2e7af192a0) _v19)) (_m (-0xb736d1668ddf2) _v16)) (_m 906337968473340 _v17)) (_m 0xb7849aa796770 _v18)) (_m (-9459521004339640) _v21)) (_k 0))
private abbrev _rcJ:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_k (-0x20251fa504e87b109ba)) (_m 0x8135a77f56a277 _v5)) (_m 0xc0baee4f2e44c2 _v20)) (_m 0x5a9b9675c1e230 _v15)) (_m (-0x720beda52c0ce0) _v19)) (_m (-0xb7289d1737492) _v16)) (_m 906241176035260 _v17)) (_m 0xb7849aa796770 _v18)) (_m (-9458733759020104) _v21)) (_k 0))
private abbrev _rcK:FQ.R:=(_t (_a (_a (_a (_k 10588658839) (_m (-2290) (_a (_a _v20 _v15) _v16))) (_m (-1122) _v19)) (_m 166 _v17)) (_a (_k 9833536350) (_m 3104 _v21)))
private abbrev _rcL:FQ.R:=(_t (_s (_a (_a (_a (_k 10588658839) (_m (-2290) (_a (_a _v20 _v15) _v16))) (_m (-1122) _v19)) (_m 166 _v17)) (_a _v5 (_k 5242874))) (_a (_k 9828293475) (_m 3103 _v21)))
private abbrev _rcM:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_k (-0x100fab8e8aae666d782)) (_m 0x4035f6cdf8b0b2 _v5)) (_m 0x653238f4e95b00 _v20)) (_m 0x306ab57c741f1c _v15)) (_m (-0x3796becb486a1e) _v19)) (_m (-0x45440f464c9ee) _v16)) (_m 311830737802170 _v17)) (_m 982611025934516 _v18)) (_m (-0xfe4d994122ba0) _v21)) (_k 0))
private abbrev _rcN:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_k (-0x1010dfb18ceec440f96)) (_m 0x4035f6a30ce66d _v5)) (_m 0x65329c15092e2c _v20)) (_m 0x306b18bfdb90ba _v15)) (_m (-0x3795f738b4fb3e) _v19)) (_m (-0x453dd8dbb711a) _v16)) (_m 311709797946568 _v17)) (_m 982611025934516 _v18)) (_m (-0xfe5047f3df180) _v21)) (_k 0))
private abbrev _rcO:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_k (-0x1011537017596e6d306)) (_m 0x4035cbb7e1208d _v5)) (_m 0x6532fb1e66222c _v20)) (_m 0x306b77c93884ba _v15)) (_m (-0x3795c8a861a73e) _v19)) (_m (-0x4537e845e7d1a) _v16)) (_m 311680209426632 _v17)) (_m 982611025934516 _v18)) (_m (-0xfe4ae9e469bc0) _v21)) (_k 0))
private abbrev _rcP:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_k (-0x201f571ccb15376e1fa)) (_m 0x806bed9ac869c3 _v5)) (_m 0xca6471e7feb122 _v20)) (_m 0x60d56af8085264 _v15)) (_m (-0x6f2d7d958fbcae) _v19)) (_m (-0x8a881e8b58e32) _v16)) (_m 623661475268522 _v17)) (_m 0x6fb5bea3e4c44 _v18)) (_m (-8947495583012160) _v21)) (_k 0))
private abbrev _rcQ:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_k (-0x2021bf62cf95f315222)) (_m 0x806bed44f0d539 _v5)) (_m 0xca6538283e577a _v20)) (_m 0x60d6317ed735a0 _v15)) (_m (-0x6f2bee7068deee) _v19)) (_m (-0x8a7bb1b62dc8a) _v16)) (_m 623419595557318 _v17)) (_m 0x6fb5bea3e4c44 _v18)) (_m (-8947864251293952) _v21)) (_k 0))
private abbrev _rcR:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_k (-0x2022a6dfe46b476d902)) (_m 0x806b976e994979 _v5)) (_m 0xca65f63af83f7a _v20)) (_m 0x60d6ef91911da0 _v15)) (_m (-0x6f2b914fc236ee) _v19)) (_m (-0x8a6fd08a8f48a) _v16)) (_m 623360418517446 _v17)) (_m 0x6fb5bea3e4c44 _v18)) (_m (-8947126558242176) _v21)) (_k 0))
private abbrev _rcS:FQ.R:=(_l (_k 0) (_a (_a (_s (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0)) (_m 4 _v1)) (_m 4 _v4)) (_k 16)))
private abbrev _rcT:FQ.R:=(_t _v6 (_k 1))
private abbrev _rcU:FQ.R:=(_l (_k 1) _v2)
private abbrev _rcV:FQ.R:=(_l (_k 0) (_a (_s (_k 1) _v22) (_m 2 _v23)))
private abbrev _rcW:FQ.R:=(_l (_k 0) (_s (_k 3) _v0))
private abbrev _rcX:FQ.R:=(_l (_k 0) (_s (_a (_m 2 _v1) (_m 5 _v3)) (_m 2 _v0)))
private abbrev _rcY:FQ.R:=(_l (_k 0) (_s _v1 (_k 8)))
private abbrev _rcZ:FQ.R:=(_l (_k 0) (_s (_k 6) _v1))
private abbrev _rc0:FQ.R:=(_l (_k 0) (_s _v3 (_m 2 _v24)))
private abbrev _rc1:FQ.R:=(_l (_k 0) (_a (_s (_a (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0)) (_m 4 _v4)) (_m 4 _v1)) (_k 16)))
private abbrev _rc2:FQ.R:=(_l (_k 0) (_a (_s (_s (_s (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0)) _v1) (_m 16 _v0)) (_m 3 _v4)) (_k 13)))
private abbrev _rc3:FQ.R:=(_l (_k 0) (_a (_s (_s (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0)) (_m 3 _v1)) (_m 32 _v0)) (_k 20)))
private abbrev _rc4:FQ.R:=(_l (_k 1) (_s (_a _v5 (_m 4 _v0)) _v2))
private abbrev _rc5:FQ.R:=(_l (_k 0) (_s (_s (_m 2 _v22) (_s (_a (_a _v1 _v2) _v3) (_m 2 _v0))) _v5))
private abbrev _rc6:FQ.R:=(_l (_k 0) (_a (_s (_k 1) _v3) (_m 2 _v24)))
private abbrev _rc7:FQ.R:=(_l (_k 0) (_s (_k (-5)) (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0))))
private abbrev _rc8:FQ.R:=(_t (_s (_a (_a _v1 _v2) _v3) (_m 2 _v0)) (_k 0))
private abbrev _rc9:FQ.R:=(_t (_s (_a _v5 (_m 4 _v0)) _v2) (_k 1))
private abbrev _rda:FQ.R:=(_l (_k 0) (_s (_k 3) (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0))))
private def _wa:Int:=1562000
private def _wb:Int:=13000
private def _wc:Int:=224671
private def _wd:Int:=56791
private def _we:Int:=1470912
private def _wf:Int:=979588
private def _wg:Int:=244671
private def _wh:Int:=76791
private def _wi:Int:=6322720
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
private def _wba:Int:=0x585f62717607c
private def _wbb:Int:=0x16312dd8cfe8b670
private def _wbc:Int:=0xb0bec4e2ec0f8
private def _wbd:Int:=0x1c566dbe34ce9250
private def _wbe:Int:=0x3f6fbd2843e30
private abbrev _L0:List FQ.C:=[⟨[_rg,_rn,_rp,_ro,(_t _v5 (_k 0))],[1,1,1,1,2]⟩,⟨[_rx,_rL,_rbi,(_t _v1 (_k 2))],[1,8,20,8]⟩,⟨[_rg,_rn,_rp,_rcm,_rb0],[1,1,1,1,2]⟩,⟨[_rbU,_r2,_rbV],[1,1,2]⟩,⟨[_rs,_rr],[1,1]⟩,⟨[_rD,_ra,_rc,_rn,_rs,_rx,_rbw,_rcf,_rd,_rf,_rb,_rY,(_t _v22 (_k 2))],[1,_wg,_wn,1249584,8276753,405944,8276928,3762240,_wo,_wJ,_wh,16553856,7524480]⟩,⟨[_rcV,(_l (_k 2) _v22),(_t _v23 (_k 1))],[1,1,2]⟩,⟨[_rD,_ra,_rc,_rs,_rj,_rx,_rU,_rbw,_rd,_rf,_rb,_rbJ,_rY],[1,_wg,_wn,2257169,2512656,_wG,_wJ,4514688,3190932,_wJ,_wh,4514688,9029376]⟩,⟨[_rD,_ra,_rc,_rs,_rj,_rx,_ry,_rbw,_rf,_rb,_rV,(_t _v1 (_k 5)),_rY],[1,_wg,_wn,2257169,2512656,_wG,_wo,4514688,_wJ,_wh,1867176,3190932,9029376]⟩,⟨[_rn,_rs,_rx,_rE,(_l (_k 5) _v1),(_t _v14 (_k 2))],[20,32,1,20,12,40]⟩,⟨[_rg,_rP,_rbU,_rp,_rL,_rbM,(_t _v3 (_k (-2))),_rcg],[1,1,2,1,2,2,1,4]⟩,⟨[_rD,_ra,_rc,_rj,_rU,_rP,_rbw,_rd,_rf,_rL,_rb,_rbM,_rb4,_rbW],[1,_wg,_wn,6869296,4871328,_wW,4514688,5804916,_wJ,4713455,_wh,8713280,9742656,9029376]⟩,⟨[_rg,_rn,_ry,_rbX,_rp,_rb1,_rb5],[1,1,1,1,1,2,2]⟩,⟨[_rD,_ra,_rc,_rn,_rs,_rx,_ry,_rcf,_rcV,_rf,_rb,_rb1,_rbN,(_t _v23 (_k 2))],[1,_wg,_wn,2805564,10766321,483743,_wo,5318220,10636440,_wJ,_wh,1867176,9832908,21272880]⟩,⟨[_rD,_ra,_rc,_rs,_rj,_rbA,_ry,_rf,_rb,_rb1,_rbN,_rcn],[1,_wg,_wn,2257169,2512656,3190932,_wo,_wJ,_wh,1867176,4514688,11892400]⟩,⟨[_rg,_rn,_rx,_rbU,_rp,_rL,(_t _v12 (_k 3)),(_t _v3 (_k (-3)))],[8,8,1,16,8,8,32,20]⟩,⟨[_rD,_ra,_rg,_rc,_rs,_rj,_ry,_rbX,_rb,_rb1,(_l (_k (-3)) _v3)],[1,_wg,_wJ,_wn,3999825,255312,1742656,809068,_wh,3485312,_wW]⟩,⟨[_rD,_ra,_rg,_rc,_rs,_rj,_rbA,_rbw,_rd,_rf,_rb,(_l (_k 3) _v12)],[1,_wg,2039512,_wn,2257169,473144,_wG,435664,_wo,_wG,_wh,871328]⟩,⟨[_rD,_ra,_rg,_rc,_rs,_rj,_rP,_rd,_rb,_rbM,(_l (_k (-2)) _v3)],[1,_wg,_wJ,_wn,514513,1997968,1742656,_wo,_wh,3485312,2613984]⟩,⟨[_rD,_ra,_rg,_rc,_rs,_rj,_rt,_ro,_rb,_rZ],[1,_wg,_wJ,_wn,3999825,255312,_wo,809068,_wh,_wW]⟩,⟨[_rbO,_rr,_rch],[1,1,2]⟩,⟨[_rr,_rs],[1,1]⟩,⟨[_rk,_rg,_rC,_rx,_rbU,_rp,_rl,_rbj,_rbV],[8,8,8,1,16,8,16,20,32]⟩,⟨[_rx,(_t (_s (_a (_m 2 _v1) (_m 5 _v3)) (_m 2 _v0)) (_k (-1)))],[1,4]⟩,⟨[_rk,_rx,_rl,_rbj,(_t _v1 (_k 2))],[8,1,16,20,8]⟩,⟨[_rU,_rd,_rcm,_rco],[1,1,1,2]⟩,⟨[_rC,_rx,_rE,_r5,_rcp,_rcm],[20,1,20,40,32,12]⟩,⟨[_rbO,(_l (_k 3) _v0),(_t _v11 (_k 2))],[1,1,2]⟩,⟨[_rD,_ra,_rk,_rW,_rC,_r0,_rE,_rd,_rb,_r5,_rb6,_rbj],[1,_wg,2392303,_wn,259376,564336,514688,_wo,_wh,1029376,4784606,6415392]⟩,⟨[_rD,_ra,_rk,_rc,_re,_r0,_rP,_rd,_rb,_rcn,_rcq,_rl],[1,_wg,3762415,_wn,4017552,564336,3762240,_wo,_wh,2138464,7524480,7524830]⟩,⟨[_rk,(_l (_k 0) (_s (_k 1) _v0)),_rl],[1,1,2]⟩,⟨[_rbO,(_l (_k 0) (_s _v0 (_k 3))),(_t _v11 (_k 2))],[1,1,2]⟩]
private theorem _H0:FQ.allOkW 0 _L0=true:=by decide +kernel
private theorem _c0 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L0 i).rs:=FQ.applyCW e 0 _L0 _H0 i
private abbrev _L1:List FQ.C:=[⟨[_rk,_rcW,_rb6],[1,1,2]⟩,⟨[_rD,_ra,_rg,_rW,_rb7,_re,_r0,_rd,_rb,_rbj],[1,_wg,514688,_wn,2392303,255312,435664,_wo,_wh,_wW]⟩,⟨[_rD,_ra,_rk,_rg,_rcr,_re,_rx,_rd,_rb,_rb6],[1,_wg,649647,_wJ,_wn,255312,_wG,_wo,_wh,1299294]⟩,⟨[_rbw,(_l (_k 0) (_s (_k 1) _v5)),_rY],[1,1,2]⟩,⟨[_rbU,(_l (_k 0) (_s _v5 (_k 3))),_rcg],[1,1,2]⟩,⟨[_rD,_ra,_rg,_rc,_rW,_re,_r0,_rbw,_rd,_rf,_rb,_rbW],[1,_wg,514688,649647,2257169,1126640,_wG,1742656,_wo,871328,_wh,3485312]⟩,⟨[_rD,_ra,_rc,_rW,_rC,_ry,_rbw,_rf,_rb,(_l (_k 0) (_s (_s (_k 3) _v1) _v2)),_rcX,_rY,_rbP],[1,_wg,649647,2257169,678276,_wo,4514688,_wJ,_wh,3190932,871328,9029376,1867176]⟩,⟨[_re,_rU,_rd,(_l (_k 0) (_s (_a _v1 _v2) (_k 5))),_rbJ],[1,1,1,1,2]⟩,⟨[_rC,_r0,_ry,_rE,_rbX,_rp,_rV,_rba,(_t (_s (_a _v5 (_m 4 _v0)) _v2) (_k 11))],[16,1,20,20,20,4,40,40,8]⟩,⟨[_rC,_r0,_ry,_rE,_rbX,_rV,_rba,(_t _v4 (_k 1)),_rcp],[20,1,16,20,16,32,40,4,32]⟩,⟨[_rk,_rC,_r0,_rp,_rbB,_rb6,_rbj],[8,4,1,4,8,16,20]⟩,⟨[_rC,_r0,_rE,_rba,(_t _v4 (_k 1)),_rbi],[4,1,4,8,4,16]⟩,⟨[_rD,_ra,_rg,_rW,_rcW,_re,_rd,_rf,_rb,_rbK,_rZ],[1,_wg,514688,_wn,1093009,1997968,_wo,1742656,_wh,3485312,_wW]⟩,⟨[_rD,_ra,_rg,_rcr,_re,_rx,_ry,_rd,_rb,_rV,_rZ],[8,1957368,18058752,23254528,2042496,1093009,5197176,2271528,614328,10394352,12992940]⟩,⟨[_rD,_ra,_rc,_rW,_re,_r0,_ry,_rd,_rb,_rV,(_l (_k 1) _v4)],[1,_wg,649647,2257169,255312,_wG,871328,62260,_wh,1742656,1386016]⟩,⟨[_rD,_ra,_rk,_rg,_rc,_re,_rP,_rd,_rp,_rb,_rbx,_rbB,_rl],[1,_wg,4713455,4871328,_wn,1997968,_wW,_wo,2613984,_wh,8713280,5227968,9426910]⟩,⟨[_rbU,_rbK,_rcg],[1,1,2]⟩,⟨[(_l (_k 0) (_s _v3 (_k 1))),_rbj],[1,1]⟩,⟨[_rk,_rC,_r0,_rp,(_l (_k 0) (_s (_g _v3) (_k 1))),_rb5,_rl],[8,4,1,4,20,8,16]⟩,⟨[_rD,_ra,_rg,_rc,_rW,_re,_r0,_rd,_rf,_rb,_rbN],[1,_wg,514688,649647,2257169,1126640,_wG,_wo,871328,_wh,1742656]⟩,⟨[_rn,(_l (_k 0) (_s (_g _v2) (_k 1)))],[1,1]⟩,⟨[_re,(_l (_k 0) (_s _v2 (_k 2)))],[1,1]⟩,⟨[_rk,_rg,_rC,_rbY,_rp,_rl,_rbj,_rbB],[24,10,7,1,7,48,20,14]⟩,⟨[_rD,_ra,_rk,_rg,_rc,_re,_rbY,_rd,_rf,_rb,_rl,_rbK],[1,_wg,1228143,2693008,_wn,473144,_wG,_wo,_wG,_wh,2456286,435664]⟩,⟨[_rD,_ra,_rk,_rg,_rc,_re,_rbQ,_rd,_rb,_rl,_rbj],[5,1223355,49707115,11286720,14534080,1276560,1742656,4667940,383955,99414230,13069920]⟩,⟨[_rci,_rby],[1,1]⟩,⟨[_rk,_rbk,_ro,_rl,_rbm],[6,1,1,12,1]⟩,⟨[_rC,_rbn,_ro,_rbm],[3,1,4,4]⟩,⟨[_rk,_re,_rbo,_rby,_rl],[4,1,1,1,8]⟩,⟨[_rk,_rbc,_ro,_rby,_rl,_rbm],[2,1,1,1,4,1]⟩,⟨[_rcV,(_l (_k 0) _v22),_rcs],[1,1,2]⟩,⟨[_rr,_rbk,_ro,_rbm],[6,1,1,1]⟩]
private theorem _H1:FQ.allOkW 0 _L1=true:=by decide +kernel
private theorem _c1 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L1 i).rs:=FQ.applyCW e 0 _L1 _H1 i
private abbrev _L2:List FQ.C:=[⟨[_rr,_rcf,_rbo,_rct,_ro,_rby,_rbm,_rcs],[2,1,1,2,1,2,1,4]⟩,⟨[_rr,_rbc,_ro,_rby,_rbm],[2,1,1,1,1]⟩,⟨[_rcf,(_l (_k 0) (_a (_s (_a (_a _v1 _v2) _v3) (_m 2 _v0)) _v5)),_rct,_rcs],[1,1,2,4]⟩,⟨[_rbO,_rC,_rc5,_rct,_ro,_rby,_rbm,_rcs,(_t _v11 (_k 2))],[2,1,1,2,1,1,1,4,4]⟩,⟨[_rbO,_rb7,(_t _v11 (_k 3))],[1,1,2]⟩,⟨[(_l (_k 0) (_s (_k 7) _v0)),_rC,_rx,_rc5,_rct,_ro,_rby,(_t _v23 (_k (-2)))],[32,20,1,20,40,12,20,80]⟩,⟨[_rbO,_rcu,(_t _v11 (_k 5))],[1,1,2]⟩,⟨[_rD,_ra,_rk,_rg,_rW,_re,_r0,_rd,_rb,(_l (_k 5) _v11),(_t _v3 (_k 4))],[1,_wg,2392303,514688,_wn,255312,435664,_wo,_wh,4784606,_wW]⟩,⟨[_rD,_ra,_rk,_rg,_rW,_re,_rbY,_rd,_rb,(_l (_k 5) _v11),(_t _v3 (_k 4))],[7,1712697,34172681,21029376,20347712,1787184,1742656,6535116,537537,68345362,_wW]⟩,⟨[_rD,_ra,_rk,_rg,_rW,_re,_rbQ,_rd,_rb,(_l (_k 5) _v11),(_t _v3 (_k 4))],[5,1223355,64241195,11286720,14534080,1276560,1742656,4667940,383955,128482390,13069920]⟩,⟨[_rD,_ra,_rg,_rW,_re,_r0,_rx,_rt,_rb,(_l (_k 4) _v3)],[8,1957368,15787224,23254528,2042496,567882,525127,7468704,614328,12992940]⟩,⟨[_rD,_ra,_rg,_rW,_re,_rbY,_rx,_rt,_rb,(_l (_k 4) _v3)],[136,33275256,313813368,395326976,34722432,2271528,11766569,126967968,10443576,311741100]⟩,⟨[_rD,_ra,_rg,_rW,_re,_rbQ,_rx,_rt,_rb,(_l (_k 4) _v3)],[40,9786840,90293760,116272640,10212480,324504,3842525,37343520,3071640,90925020]⟩,⟨[_rD,_ra,_rk,_rg,_rcr,_re,_rx,_rd,_rb,_rb8],[1,_wg,649647,_wJ,_wn,255312,_wG,_wo,_wh,1299294]⟩,⟨[_rD,_ra,_rW,(_l (_k 0) (_s (_k 7) _v0)),_rC,_rx,_rE,_rcj,_rck,_rd,_rf,_rb,(_t _v14 (_k (-4))),(_l (_k (-2)) _v23)],[1,_wg,_wn,5369937,1249584,405944,8276928,4514688,9029376,_wo,_wJ,_wh,16553856,18058752]⟩,⟨[_rD,_ra,_rg,_rW,_rcu,_re,_r0,_rcj,_rck,_rd,_rf,_rb,(_l (_k (-2)) _v23)],[13,3180723,15404224,37788608,22386659,16388976,2396152,8713280,17426560,12136644,_wW,998283,34853120]⟩,⟨[_rD,_ra,_rg,_rW,_rcu,_re,_rbY,_rd,_ro,_rb],[1,_wg,2910840,_wn,4134959,255312,_wG,_wo,_wG,_wh]⟩,⟨[_rD,_ra,_rg,_rW,_rcu,_re,_rbQ,_rcj,_rck,_rd,_rf,_rb,(_l (_k (-2)) _v23)],[25,6116775,49898640,72670400,190506775,25987680,4792304,13069920,26139840,23339700,6534960,1919775,52279680]⟩,⟨[_rD,_ra,_rk,_rg,_rW,_re,_rP,_rd,_rp,_rb,_rb8,(_l (_k (-4)) _v14),_rb0],[1,_wg,7620271,4871328,_wn,1997968,_wW,_wo,2613984,_wh,15240542,8713280,5227968]⟩,⟨[_rD,_ra,_rg,_rW,_re,_r0,_rE,_rbw,_rd,_rf,_rb,_rY,(_t _v14 (_k (-3)))],[32,7829472,3477076,93018112,33453892,7620271,12992940,76553696,29874816,38276848,2457312,153107392,25985880]⟩,⟨[_rD,_ra,_rk,_rg,_rW,_re,_rU,_rP,_rd,_rb,_rb8,(_l (_k (-3)) _v14),_rbJ],[1,_wg,7620271,_wJ,_wn,4611952,2613984,_wW,3547572,_wh,15240542,8713280,5227968]⟩,⟨[_rD,_ra,_rk,_rg,_rW,_re,_r0,_ry,_rb,_rb8,_rV,_rbm],[1,_wg,525127,1448276,_wn,255312,202267,_wo,_wh,1050254,1867176,311300]⟩,⟨[_rD,_ra,_rk,_rg,_rW,_re,_rbY,_rbw,_rd,_rf,_rb,_rb8,_rY],[1,_wg,4134959,2693008,_wn,473144,_wG,435664,_wo,_wG,_wh,8269918,871328]⟩,⟨[_rD,_ra,_rk,_rg,_rW,_re,_rbQ,_rbw,_rd,_rf,_rb,_rb8,_rY],[1,_wg,7620271,1603848,_wn,908808,_wG,1306992,_wo,653496,_wh,15240542,2613984]⟩,⟨[_rD,_ra,_rg,_rcr,_re,_rx,_rd,_rt,_rb,_rbm],[8,1957368,18058752,23254528,2042496,1093009,2271528,5197176,614328,12992940]⟩,⟨[_rD,_ra,_rk,_rg,_rc,_re,_rcj,_rck,_rd,_rp,_rb,_rl,(_l (_k 0) _v23),_rb0],[1,_wg,4713455,4871328,_wn,1997968,_wW,8713280,_wo,2613984,_wh,9426910,17426560,9584608]⟩,⟨[_rD,_ra,_rg,_rW,_re,_rbw,_rcj,_rck,_rd,_rf,_rb,_rbm,(_l (_k 0) _v23),_rY],[2,489342,2122385,5813632,3995936,3691597,1093009,2186018,1867176,2392303,153582,7620271,4372036,7383194]⟩,⟨[_rC,_rbd,_rbU,_rp,_ro,_rbV],[1,1,2,1,2,4]⟩,⟨[_rD,_ra,_rbe,_rc,_rW,_re,_rbd,_rbw,_rd,_rf,_rb,_rY],[1,_wg,_wG,649647,2257169,1383984,1128672,_wJ,_wo,1128672,_wh,4514688]⟩,⟨[(_l (_k 0) (_s (_m 2 _v11) _v0)),_rr,_rch],[1,1,2]⟩,⟨[_ri,_rC,_rbU,_rp,_ro,_rbV],[1,1,2,1,1,4]⟩,⟨[_ri,_rC,_ry,_rbX,_rp,_rbP,_rbz],[1,1,1,1,1,2,2]⟩]
private theorem _H2:FQ.allOkW 0 _L2=true:=by decide +kernel
private theorem _c2 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L2 i).rs:=FQ.applyCW e 0 _L2 _H2 i
private abbrev _L3:List FQ.C:=[⟨[_rk,_rC,(_l (_k 0) (_a (_s (_a (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0)) (_m 4 _v4)) (_m 4 _v1)) (_k (-4)))),_rp,_rl,_rbB,_rbj],[8,4,1,4,16,8,20]⟩,⟨[(_l (_k 0) (_s (_m 2 _v11) _v0)),_rb7,(_t _v11 (_k 3))],[1,1,2]⟩,⟨[_rbR,_rby,(_t _v12 (_k 0))],[1,1,2]⟩,⟨[_rn,_rs,_rx,_rE,_rcm,_rba],[20,32,1,20,12,40]⟩,⟨[_rg,_rn,_rx,_rp,_rL,_rcv,_rbz],[8,8,1,8,8,20,16]⟩,⟨[_rbR,_rbp,_rbV],[1,1,2]⟩,⟨[_rn,_rs,_rx,_rE,_rcv,(_t _v14 (_k 2))],[8,8,1,8,12,16]⟩,⟨[_rc6,_rcl,_rU,_rd,_rL,(_t _v24 (_k (-1))),_rb4],[20,1,8,8,8,40,16]⟩,⟨[_rbR,_rbN,_rcg],[1,1,2]⟩,⟨[_rv,_rc,_ra,_rs,_rj,_rcl,_rU,_rz,_rd,_rf,_rb,_rbW,(_t _v13 (_k 5)),_rF],[1,_wj,_wg,1472734,1155401,_wk,_we,_wv,2384500,_we,_wh,_wD,_wv,_wX]⟩,⟨[_rcl,_rU,_rd,_rL,(_t _v13 (_k 6)),(_t _v3 (_k (-4)))],[1,8,8,8,16,20]⟩,⟨[_rv,_rc,_ra,_rs,_rj,_ry,_rz,_rf,_rb,_rbW,_rcw,_rb9,_rcx,_rF],[1,_wj,_wg,4001822,1299989,_wl,3231000,1615500,_wh,6462000,1827176,144588,_wi,1669000]⟩,⟨[_rbA,_ry,_rbX,(_l (_k 6) _v13),_rca],[1,1,1,2,4]⟩,⟨[_rv,_rc,_ra,_rn,_rs,_rbA,_ry,_rm,_rd,_rb,_rcw,_ri],[1,_wj,_wg,315511,1472734,_wk,_wk,_wa,597452,_wh,632272,_we]⟩,⟨[_rc7,(_l (_k (-1)) (_s (_a (_m 2 _v1) (_m 5 _v3)) (_m 2 _v0)))],[1,4]⟩,⟨[(_l (_k 0) (_s (_k (-1)) _v0)),_rL],[1,1]⟩,⟨[_rcY,_rU,_rd,_rb4],[1,1,1,2]⟩,⟨[_rg,_rn,_rcY,_rbR,_rp,_rcg],[1,1,1,2,1,4]⟩,⟨[_rbA,_rL,(_t _v3 (_k (-4))),_rca],[2,2,5,7]⟩,⟨[_rv,_rc,_ra,_rs,_rj,_rbA,_rz,_rd,_rf,_rb,_rbW,_rcx,_rF],[1,_wj,_wg,2792478,1155401,151168,_wv,_wl,_we,_wh,_wD,3299360,_wX]⟩,⟨[_rc6,_rx,_rcZ,_rL,(_t _v24 (_k (-1)))],[20,1,8,8,40]⟩,⟨[_rv,_rc,_ra,_rn,_rs,_rx,_rcy,_rm,_rd,_rb],[1,_wj,_wg,315511,1472734,_wk,_we,_wa,_wl,_wh]⟩,⟨[_rv,_rc,_ra,_rc0,_rg,_rj,_rP,_rm,_rd,_rL,_rb,_rbM,(_l (_k (-1)) _v24)],[1,_wj,_wg,_wm,_we,2213577,_wS,_wa,_wl,1056354,_wh,5058176,7587264]⟩,⟨[_rv,_rc,_ra,_rg,_rj,_rP,_rm,_rd,_rL,_rb,_rcz,_rbx],[1,_wj,_wg,_we,2213577,_wS,_wa,_wl,1056354,_wh,_wm,5058176]⟩,⟨[_rv,_rc,_ra,_rg,_rn,_rs,_rm,_rd,_rb,_rcb],[1,_wj,_wg,_we,315511,1472734,_wa,_wl,_wh,_wy]⟩,⟨[_rv,_rc,_ra,_rn,_rs,_rx,_ry,_rE,_rf,_rb,_rba,_ru,_r2,_rbP],[3,15000,734013,8456297,23494202,1544533,2740764,11922500,4412736,230373,23845000,4686000,8825472,5481528]⟩,⟨[_rv,_rc,_ra,_rg,_rj,_rU,_rP,_rd,_rL,_rb,_rbx,_rbJ,_ru],[1,_wj,_wg,_we,6007209,_wm,_wi,4707220,8643618,_wh,12645440,7587264,_wa]⟩,⟨[_rg,_rn,_ry,_rbX,_rp,_rV,_rbz],[1,1,1,1,1,2,2]⟩,⟨[_rv,_rc,_ra,_rs,_rj,_rx,_ry,_rf,_rb,_rV,_rbp,(_t _v1 (_k 5)),_ru],[1,_wj,_wg,1472734,1155401,_wk,_wl,_we,_wh,1827176,_wv,2384500,_wa]⟩,⟨[_rcl,_rcn],[1,4]⟩,⟨[_rj,_rbA,_rc7,_rP,_rL,_rbM],[20,12,13,20,32,40]⟩,⟨[_rbA,_rcY,_rcn],[1,1,4]⟩]
private theorem _H3:FQ.allOkW 0 _L3=true:=by decide +kernel
private theorem _c3 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L3 i).rs:=FQ.applyCW e 0 _L3 _H3 i
private abbrev _L4:List FQ.C:=[⟨[_rv,_rc,_ra,_rg,_rj,_rcZ,_rP,_rd,_rL,_rb,_rbM,_ru],[1,_wj,_wg,_we,6007209,_wm,_wi,_wl,8643618,_wh,12645440,_wa]⟩,⟨[_rv,_rc,_ra,_rn,_rs,_rx,_rcy,_rd,_rb,_ru],[1,_wj,_wg,315511,1472734,_wk,_we,_wl,_wh,_wa]⟩,⟨[_rv,_rc,_ra,_rg,_rn,_rs,_rd,_rb,_rcX,_ru],[1,_wj,_wg,_we,315511,1472734,_wl,_wh,_wy,_wa]⟩,⟨[_rv,_rc,_ra,_rn,_rs,_r3,_rx,_ry,_rf,_rb,_rV,_rbp,_ru],[2,10000,489342,73698,2945468,596125,36147,1827176,557324,153582,3654352,1114648,_wE]⟩,⟨[_rc0,_rbi,(_l (_k 0) _v24)],[1,1,2]⟩,⟨[_rv,_rc,_ra,_rs,_rj,_rm,_rd,_rf,_ro,_rb,_rby,_rZ],[1,_wj,_wg,4001822,1155401,_wa,_wl,_we,1058176,_wh,_wv,_wi]⟩,⟨[_rk,_rx,_rbk,_ro,_rl],[128,1,20,12,256]⟩,⟨[_rr,_rC,_rx,_rbn,_ro],[8,15,1,5,12]⟩,⟨[_rk,_rx,_rbc,_ro,_rby,_rl],[48,1,20,12,20,96]⟩,⟨[_rv,_rc,_ra,_rk,_rg,_re,_rm,_rd,_rA,_rp,_rb,_rl,_rbz],[1,_wj,_wg,8643618,5264544,2213577,_wa,_wl,_wi,_wm,_wh,17287236,7587264]⟩,⟨[_rv,_rc,_ra,_rk,_re,_rz,_rd,_rA,_rf,_rb,_rl,_rbp,_rY,(_t _v1 (_k 4))],[1,_wj,_wg,8643618,7478121,_wa,_wl,_wi,_we,_wh,17287236,_wX,_wE,5264544]⟩,⟨[_rU,_rd,_rcA,_rbJ],[1,1,1,2]⟩,⟨[_rv,_rc,_ra,_rg,_re,_r0,_ry,_rz,_rA,_rp,_rb,_rbB,_rY,_rV],[16,80000,3914736,12413932,3512588,4321809,14617408,_wz,14727340,6166576,1228656,37325152,49984000,29234816]⟩,⟨[_rg,_rC,_rX,_rE,_rp,_rba,_rb5,_rbi],[3,7,1,4,3,8,6,16]⟩,⟨[_rv,_rc,_ra,_rg,_re,_rm,_rd,_rA,_rf,_rb,_rbK,_rZ],[1,_wj,_wg,942735,2213577,_wa,_wl,2000911,528177,_wh,1056354,4321809]⟩,⟨[_rv,_rc,_ra,_re,_r0,_rX,_rm,_rd,_rA,_rf,_rb,_rbN],[112,560000,27403152,120299544,28049187,2203476,174944000,102321856,103091380,52545396,8600592,105090792]⟩,⟨[_rv,_rc,_ra,_rk,_rg,_re,_r0,_rP,_rm,_rd,_rb,_rbx,_rl],[1,_wj,_wg,1056354,_wT,1265169,_wY,_wZ,_wa,_wl,_wh,3161360,2112708]⟩,⟨[_rv,_rc,_ra,_rk,_rg,_re,_rbQ,_ry,_rz,_rd,_rf,_rb,_rl,_rY,_rV],[1,_wj,_wg,8643618,_w0,465489,_wk,167408,_wa,746180,_wq,_wh,17287236,_wE,334816]⟩,⟨[_rv,_rc,_ra,_rg,_re,_r3,_ry,_rz,_rA,_rp,_rb,_rbB,_rY,_rV],[16,80000,3914736,12413932,3512588,4321809,14617408,_wz,14727340,6166576,1228656,37325152,49984000,29234816]⟩,⟨[_rv,_rc,_ra,_rC,_r3,_ry,_rE,_rm,_rb,_rba,_rcp,_rcA,_rV],[1,_wj,_wg,1347351,367728,_wl,1031840,_wa,_wh,2063680,3123678,1176428,1827176]⟩,⟨[_rv,_rc,_ra,_rk,_rg,_re,_r3,_rm,_rd,_rA,_rb,_rb6],[1,_wj,_wg,1056354,_wT,1265169,_wY,_wa,_wl,_wZ,_wh,2112708]⟩,⟨[_rv,_rc,_ra,_rk,_rg,_re,_r3,_rP,_rm,_rd,_rb,_rbx,_rl],[1,_wj,_wg,1056354,_wT,1265169,_wY,_wZ,_wa,_wl,_wh,3161360,2112708]⟩,⟨[_rv,_rc,_ra,_rk,_rg,_re,_rX,_rd,_r6,_rf,_rb,_rl,_rbj],[7,35000,1712697,14087950,4829384,14192423,_wS,6395116,5467000,5467000,537537,28175900,17256720]⟩,⟨[_rv,_rc,_ra,_rk,_re,_rx,_rd,_r6,_rf,_rb,_rl,_rbj,(_t _v10 (_k 2))],[1,_wj,_wg,4410914,4097225,_wk,_wl,_we,_we,_wh,8821828,_wv,_wX]⟩,⟨[_rv,_rc,_ra,_rg,_re,_rx,_r6,_rt,_rf,_ro,_rb,_rbm],[4,20000,978684,2759648,8109956,438911,_wE,3654352,_wE,2950712,307164,10264660]⟩,⟨[_rv,_rc,_ra,_rk,_rg,_rC,_rx,_rd,_rbq,_rf,_rb,_rby,_rl],[1,_wj,_wg,2276066,533712,159311,394236,_wl,_wq,937200,_wh,312400,4552132]⟩,⟨[_rv,_rc,_ra,_rk,_rg,_re,_rX,_rm,_rd,_r1,_rb,_rl],[13,65000,3180723,16261690,19121856,8543797,_wm,_w8,11876644,_wi,998283,32523380]⟩,⟨[_rv,_rc,_ra,_rk,_rg,_re,_r3,_rbA,_rd,_r1,_rb,_rl],[3,15000,734013,21823398,1616080,8425467,699164,14944,2740764,4686000,230373,43646796]⟩,⟨[_rv,_rc,_ra,_rk,_rg,_re,_r3,_rx,_rd,_r1,_rb,_rl],[1,_wj,_wg,7274466,533712,2808489,234300,3736,_wl,_wa,_wh,14548932]⟩,⟨[_rv,_rc,_ra,_rk,_rg,_re,_rx,_rd,_rbl,_rb,_rl],[1,_wj,_wg,4775266,_we,1246489,_wk,_wl,_wa,_wh,9550532]⟩,⟨[_rv,_rc,_ra,_rk,_rg,_re,_rX,_rd,_rB,_rb,_rl,_rca],[1,_wj,_wg,_w9,_we,1246489,937200,_wl,_wa,_wh,2052932,2796656]⟩,⟨[_rv,_rc,_ra,_rk,_rg,_re,_rd,_rB,_rp,_rb,_rl,_rcb,_rbz],[1,_wj,_wg,_w9,2408112,309289,_wl,_wa,937200,_wh,2052932,952144,1874400]⟩]
private theorem _H4:FQ.allOkW 0 _L4=true:=by decide +kernel
private theorem _c4 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L4 i).rs:=FQ.applyCW e 0 _L4 _H4 i
private abbrev _L5:List FQ.C:=[⟨[_rv,_rc,_ra,_rk,_re,_rX,_rU,_rd,_rB,_rf,_rb,_rl,_rbJ,_rbp],[1,_wj,_wg,_w9,2717401,_ww,2170076,3083664,_wa,_we,_wh,2052932,4340152,_wv]⟩,⟨[_rv,_rc,_ra,_rk,_rC,_r0,_rX,_rm,_rd,_rb,_rl,_rbi],[1,_wj,_wg,149346,315511,367728,151168,_wa,_wl,_wh,298692,4055200]⟩,⟨[_rv,_rc,_ra,_rg,_re,_rX,_ry,_rd,_rB,_rb,_rV,_rZ],[4,20000,978684,_wD,4985956,438911,795975,2858377,_wU,307164,1591950,10264660]⟩,⟨[_rv,_rc,_ra,_rk,_rg,_re,_rbY,_rm,_rd,_rB,_rb,_rl],[13,65000,3180723,51668922,30502752,2221077,_wm,_w8,11876644,_wi,998283,103337844]⟩,⟨[_rv,_rc,_ra,_rk,_rg,_re,_rbQ,_rm,_rd,_rB,_rb,_rl],[5,25000,1223355,43218090,_wL,4745165,_wy,1487280,4567940,_wi,383955,86436180]⟩,⟨[_rv,_rc,_ra,_rk,_rg,_re,_rx,_rB,_rt,_rb,_rl,_rb2],[1,_wj,_wg,_w9,_we,1246489,_ww,_wa,_wl,_wh,2052932,1850788]⟩,⟨[_rg,_rC,_rp,_rbr,_rb0],[1,1,1,1,2]⟩,⟨[_re,_rU,_rd,_rf,_rb9,_r2,_rco],[1,1,1,1,1,2,2]⟩,⟨[_rv,_rc,_ra,_rk,_rg,_re,_r3,_ry,_rB,_rb,(_t _v1 (_k 3)),_rl,_rbP],[1,_wj,_wg,_w9,518768,1246489,_ww,_wl,_wa,_wh,898644,2052932,1827176]⟩,⟨[_rg,_rC,_rp,(_l (_k 3) _v1),_rbz],[1,1,1,1,2]⟩,⟨[_re,_rU,_rd,_rf,_rbp,_rbJ,_rb9],[1,1,1,1,2,2,1]⟩,⟨[_rv,_rc,_ra,_rk,_rg,_re,_r3,_ry,_rB,_rp,_rb,_rV,_rbB,_rl],[1,_wj,_wg,_w9,1417412,347845,_ww,_wl,_wa,898644,_wh,1827176,1797288,2052932]⟩,⟨[_rv,_rc,_ra,_re,_r3,_rm,_rd,_rB,_rf,_rb,_rbK,_rb9],[16,80000,3914736,18129996,4321809,10264660,14617408,14727340,8450832,1228656,16901664,2203476]⟩,⟨[_rv,_rc,_ra,_rk,_re,_rx,_rU,_rd,_rB,_rb,_rl,_ri,_rco],[1,_wj,_wg,_w9,1246489,_ww,937200,1850788,_wa,_wh,2052932,_we,1874400]⟩,⟨[_rv,_rc,_ra,_rk,_re,_r3,_ry,_rd,_rB,_rb,_rl,_ri,_rbP],[1,_wj,_wg,_w9,1246489,_ww,14944,898644,_wa,_wh,2052932,518768,29888]⟩,⟨[_rk,_rbe,_rbk,_ro,_rl],[128,1,20,12,256]⟩,⟨[_rbe,_rr,_rC,_rbn,_ro],[1,8,15,5,12]⟩,⟨[_re,_rbd,_rr,_rbo,_rp,_ro],[1,1,8,2,1,2]⟩,⟨[_rbe,_rr,_rC,_rbd,_rbc,_rp,_ro],[1,48,10,10,20,10,32]⟩,⟨[_rv,_rc,_ra,_rbe,_re,_rbd,_rr,_rm,_rd,_rA,_rb],[1,_wj,_wg,193560,2136009,_we,2449698,_wa,_wl,2451520,_wh]⟩,⟨[_rv,_rc,_ra,_rk,_rbe,_re,_rbd,_r6,_rt,_rf,_ro,_rb,_rl],[1,_wj,_wg,_w9,_ww,2027489,_w0,_wq,_wl,_wq,401124,_wh,2052932]⟩,⟨[_rv,_rc,_ra,_rbe,_rr,_rC,_rbd,_rd,_rbq,_rf,_ro,_rb],[1,_wj,_wg,394236,2276066,315511,_w0,_wl,_wq,_wq,846112,_wh]⟩,⟨[_rv,_rc,_ra,_rbe,_re,_rbd,_rr,_rd,_r1,_ro,_rb],[1,_wj,_wg,_ww,2808489,_we,7274466,_wl,_wa,533712,_wh]⟩,⟨[_rv,_rc,_ra,_rbe,_re,_rbd,_rr,_rd,_rbl,_ro,_rb],[1,_wj,_wg,_wk,1246489,_we,4775266,_wl,_wa,_we,_wh]⟩,⟨[_rv,_rc,_ra,_rbe,_re,_rbd,_rr,_rd,_rB,_ro,_rb],[1,_wj,_wg,_ww,1246489,_we,_w9,_wl,_wa,533712,_wh]⟩,⟨[_ri,_rn,_rbR,_rp,_ro,(_t _v12 (_k 0))],[1,1,2,1,1,4]⟩,⟨[_ri,_rC,_rci,_rp,_ro],[1,1,2,1,1]⟩,⟨[_rk,_rI,_rbk,_ro,_rl],[128,1,20,12,256]⟩,⟨[_rI,_rr,_rC,_rbn,_ro],[1,8,15,5,12]⟩,⟨[_rk,_re,_rz,_rbo,_rF,_rQ,_rl],[4,1,1,1,1,2,8]⟩,⟨[_rk,_rI,_rz,_rbc,_ro,_rF,_rQ,_rl],[48,1,20,20,12,20,40,96]⟩,⟨[_rk,_re,_rbl,_rF,_rl],[4,1,1,1,8]⟩]
private theorem _H5:FQ.allOkW 0 _L5=true:=by decide +kernel
private theorem _c5 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L5 i).rs:=FQ.applyCW e 0 _L5 _H5 i
private abbrev _L6:List FQ.C:=[⟨[_ri,_rC,_rp,_ro,_rb0],[1,1,1,1,2]⟩,⟨[_rci,_r2],[1,1]⟩,⟨[_rK,_rbk,_ro,(_l (_k 2) _v0)],[1,20,12,128]⟩,⟨[_rr,_rC,_rK,_rbn,_ro],[8,15,1,5,12]⟩,⟨[_re,_rbo,_r2,(_l (_k 2) _v0)],[1,1,1,4]⟩,⟨[_rK,_rbc,_ro,_r2,(_l (_k 2) _v0)],[1,20,12,20,48]⟩,⟨[_ri,_rn,_rp,(_l (_k 3) _v1),_rbz],[1,1,1,1,2]⟩,⟨[_rj,(_l (_k 0) (_a (_s (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0)) _v1) (_k 0))),_rL,_rb3,(_l (_k 4) (_s (_a (_a _v1 _v2) _v3) (_m 2 _v0)))],[5,3,8,13,5]⟩,⟨[(_l (_a (_g _v1) (_k 3)) (_k 0)),(_l _v1 (_k 0))],[1,1]⟩,⟨[(_l (_g _v7) (_k 0)),(_l _v0 (_k 0)),(_l (_s _v7 _v0) (_k (-2)))],[1,1,1]⟩,⟨[_rk,_re,_rbo,_r2,_rl],[4,1,1,1,8]⟩,⟨[_ri,_rC,_ry,_rcf,_rbX,(_l (_k 0) (_a (_s (_k 1) (_a _v22 _v5)) (_m 2 _v25))),_rA,_rp,_rbP,(_t _v25 (_k 1))],[3,3,3,2,3,4,2,3,6,8]⟩,⟨[_ri,_rC,_rbR,_rp,_rbV,(_l (_k 3) _v1)],[1,1,2,1,4,1]⟩,⟨[_rcB,_r4,_rbZ,_rq,_rH,_rM,_rS,_rcC,_rR],[_wba,48412989005783,0x6da6454fb71beaf8,0x9b774ad6cf810a7b,0x2d124cfa5f6eed8e,0x118abd1e47a94708,3009594593106,0xbf2a361f234,_wbb]⟩,⟨[_rcD,_r4,_rbZ,_rq,_rH,_rM,_rS,_rcC,_rR],[_wba,48405688181987,0x6da800220ea98fe8,0x9b6951bd461240b8,0x2d0a54d117d66bf8,0x118d046798bac048,3007259290395,0xbf18cfe29c6,_wbb]⟩,⟨[_rcE,_rN,_rq,_rH,_rG,_rO,_rM,_rS,_rbC],[12251940250,0x1263e74b34b6438e791566,0x1dacfec605f2313ac37b1e,0xc6693250205a2b846fa36,0x5bc056e95e9797bd189a1,0x14de5a75b0df9198b78735,0x37bb7d391ca073017afc4,0x4a2b351a80d88a837,0x7f4b2c6bee859d7a3]⟩,⟨[_rcF,_rN,_rq,_rH,_rG,_rO,_rM,_rS,_rbC],[6125970125,0x9336cbbfcabb100545727,0xedabe2d13d99eaeda881a,0x635bd64ae257ba567e722,0x2ddf9f6fad86e6d18de58,0xa7013c6d8550b12bc25bc,0x1bd24e98eecb6aa1ffe1c,0x251a3142bf801859c,0x3faa8fa10c1287f64]⟩,⟨[_rcG,_rN,_rq,_rH,_rG,_rO,_rM,_rS,_rbC],[6125970125,0x93359d9dc9a108323a6f7,0xedb99d2831037aede11f4,0x63641fafd8a51be633286,0x2deeef61c357dfbd2e788,0xa741c971f72c85b9f168c,0x1bcc13e9b5ac6b54d8f2c,0x252cef31fe4f8c096,0x3fbd37308dd663828]⟩,⟨[_rcH,_rN,_rq,_rH,_rG,_rO,_rM,_rS,_rbC],[12251940250,0x24c7ce961568ba8fe8e6d0,0x3b59fd8b84531c54bfd19e,0x18cd2649cb652024571636,0xb780add11a02f63118313,0x29bcb4eb026ab033b5db2b,0x6f76fa713a9ef863fd2d4,0x94566a33aee371089,0xfe9658d5978a2acbd]⟩,⟨[_rcI,_rN,_rq,_rH,_rG,_rO,_rM,_rS,_rbC],[12251940250,0x24cdb2ef9eaaf7744818a0,0x3b6af8b3c7d5349aa2fbca,0x18d6f5927fefc94968be52,0xb77e7dbd12ef61fd1e931,0x29c04f1b01ffb94d3763b1,0x6f493a62bc8bbce906bbc,0x9468c509ab32bd68b,0xfeaa3e81eac90fb07]⟩,⟨[_rcJ,_rN,_rq,_rH,_rG,_rO,_rM,_rS,_rbC],[12251940250,0x24cd67671e64757f8557e0,0x3b6e674984af989ab12332,0x18d907ebbd8321ad55ebe2,0xb7bbbd856a3345aba0df1,0x29d0725c1e76ae70c326f1,0x6f304fa5d80fbfb46affc,0x94b3bcc6a6708c273,0xfef4dcbff1d87de17]⟩,⟨[_rcB,_r4,_rbZ,_rq,_rH,_rM,_rS,_rbf,_rR],[_wba,48412989005783,0x6da6454fb71beaf8,0x9b774ad6cf810a7b,0x2d124cfa5f6eed8e,0x10be818575651e28,3009594593106,0xbf2a361f234,_wbb]⟩,⟨[_rcD,_r4,_rbZ,_rq,_rH,_rM,_rS,_rbf,_rR],[_wba,48405688181987,0x6da800220ea98fe8,0x9b6951bd461240b8,0x2d0a54d117d66bf8,0x10c0db658020afb8,3007259290395,0xbf18cfe29c6,_wbb]⟩,⟨[_rcE,_rN,_rq,_rJ,_rG,_rO,_rcc,_rM,_rbf],[311610,0xced9cff07b40a76e6,0x66cb93388b8ae84e1,0x1208d3c92db09a5e20,0x31d2983bd32eb4aff,0x94a1b4e34a9982063,0x6ab5e1d4bb5ccedc,0x48e262ddb5affc1ec,0x53e921d94e923]⟩,⟨[_rcF,_rN,_rq,_rJ,_rG,_rO,_rcc,_rM,_rbf],[2492880,0x675e9599de59dd9546,0x3354e050632f87e7b5,0x907d19c571406b62b4,0x18e284b3ee6ab79b1f,0x4a51a8b7fee33512e7,0x34b476917c573a4dc,0x24605bc0f179a27f30,0x29f454c12a7947]⟩,⟨[_rcG,_rN,_rq,_rJ,_rG,_rO,_rcc,_rM,_rbf],[498576,0x14a8fc02b2841cc6ce,0xa411e6c2c69747851,0x1ce90844fec75ac0a4,0x4f9d69a06bc3aeff3,0xedd681a95fe29541b,0xaa26cfd843eb502c,0x74371002fa3b79870,0x863fc6d5222fb]⟩,⟨[_rcH,_rN,_rq,_rJ,_rG,_rO,_rcc,_rM,_rbf],[2492880,0xced9cfeea2b992086a,0x66cb9337a0b6b12023,0x1208d3c9047f4d2d2cc,0x31d2983b6157ebbb69,0x94a1b4e1f718101b21,0x6ab5e1d3c79ee16c4,0x48e262dd0f2ec14bf0,0x53e921d88ee5c1]⟩,⟨[_rcI,_rN,_rq,_rJ,_rG,_rO,_rcc,_rM,_rbf],[2492880,0xcebd2b31e42ca5c496,0x66a9c09fdb8ad8a17d,0x120fa33884f6c03b634,0x31c509676afea641b7,0x94a3516eaa44f83abf,0x6968ed2204f0872bc,0x48c0b7813c720a2b90,0x53e8a98195461f]⟩,⟨[_rcJ,_rN,_rq,_rJ,_rG,_rO,_rcc,_rM,_rbf],[2492880,0xce99d81920a20a5e16,0x668b3038d14a55853d,0x1211a52af60b4b87734,0x31c26203d183846af7,0x94a61108886c2b5dff,0x6a5841e636b524abc,0x48a26a0135e3f12190,0x53e7dc4475b15f]⟩,⟨[_rcB,_r4,_rbZ,_rq,_rH,_rM,_rS,_rbg,_rR],[_wba,48412989005783,0x6da6454fb71beaf8,0x9b774ad6cf810a7b,0x2d124cfa5f6eed8e,0x1274182558abcea8,3009594593106,0xbf2a361f234,_wbb]⟩,⟨[_rcD,_r4,_rbZ,_rq,_rH,_rM,_rS,_rbg,_rR],[_wba,48405688181987,0x6da800220ea98fe8,0x9b6951bd461240b8,0x2d0a54d117d66bf8,0x12764a315cdaa378,3007259290395,0xbf18cfe29c6,_wbb]⟩,⟨[_rcE,_rN,_rq,_rJ,_rG,_rO,_rM,_rbg,_rbD],[1068808125,0xabd0b9daf699e4210df0,0x52aeadb8f97715558fd2,0xf30d74c494620a8b6d26,0x2893ee856489911fb3b4,0x7b60e005a788edcaef42,0x431c503914538bef670e,0x426e9a4ac659d5c1,0x3cfa37e7467e2d1]⟩]
private theorem _H6:FQ.allOkW 1 _L6=true:=by decide +kernel
private theorem _c6 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L6 i).rs:=FQ.applyCW e 1 _L6 _H6 i
private abbrev _L7:List FQ.C:=[⟨[_rcF,_rN,_rq,_rJ,_rG,_rO,_rM,_rbg,_rbD],[59853255000,0x25915e069ea61d08a74560,0x121255913f59b45660e2a4,0x353deee09858399cf72ed0,0x8dea823f3672df5190d1c,0x1afe3a0f206918ce8a091c,0xeaaba06512e97813d6550,0xe8ab9a04e68cf6ec5,0xd2d1da45f15ce937]⟩,⟨[_rcG,_rN,_rq,_rJ,_rG,_rO,_rM,_rbg,_rbD],[11970651000,0x7820abe2de31304999100,0x39bd051287cf88f9f3f24,0xaa74d8e11e07900fcf550,0x1c5ec05a37267d258975c,0x5660a25fd405fb0ae0edc,0x2ed70e1abf71cd8ff7b90,0x2e823b2999fc75a31,0x2a89b3f610fad40b]⟩,⟨[_rcH,_rN,_rq,_rJ,_rG,_rO,_rM,_rbg,_rbD],[59853255000,0x4b2b514f202c12e9771550,0x242c6c009a812857095f6c,0x6a55e3150e095648541960,0x11c0b85a336bed2d7c9e14,0x35fa6201fdffd662f52bb4,0x1d5c6318b5d16cf3413b60,0x1d10638074637db423,0x1aad7874f1e7b85b1]⟩,⟨[_rcI,_rN,_rq,_rJ,_rG,_rO,_rM,_rbg,_rbD],[59853255000,0x4b22bc0c9194f92c4f8710,0x2424ab222c1077ae5c38d4,0x6a7bddc03dcee4e542b660,0x11bd5047be3e1999d0198c,0x35fc741dc5861ff740910c,0x1d55740c5f4a0ebcfeefe0,0x1d1573405a6dcf0d3d,0x1a5a3b48813c21caf]⟩,⟨[_rcJ,_rN,_rq,_rJ,_rG,_rO,_rM,_rbg,_rbD],[59853255000,0x4b146b6d1f277d4900a650,0x2416232b423ec49dd2eaf4,0x6a89078bbfe32bb535ede0,0x11bb383839e7cbe713e8ec,0x35fc657b6937ab40f9136c,0x1d4668d0749400347ef8e0,0x1d1164f9bdd9f9b59d,0x1a9610798dad492af]⟩,⟨[_rcB,_r4,(_l _v17 (_a _v15 _v16)),_rbZ,_rq,_rH,_rM,_rbh,_rR],[18253535994,568314217,2006103700404,92729419439500,0x7ea7e8ff89e3,28624877495774,0xeb62ccdf080,118892484,26711693272764]⟩,⟨[_rcD,_r4,(_l _v17 (_a _v15 _v16)),_rbZ,_rq,_rH,_rM,_rbh,_rR],[24338047992,757638059,2672729109240,0x7074c7c53380,0xa8d0fdb7b8dd,38141229552850,21575746842504,158486760,35607378855960]⟩,⟨[_rcE,_rN,_rq,_rJ,_rG,_rO,_rM,_rbh,_rbE],[16632243750,0xa5b50c4d95b34a2ae2938,0x90af253951129d4497408,0xedf0d32c1aebd497774c4,0x27406342e54ce86652d6c,0x77d6048abbff318a86070,0x371d7d7d2fd9cadf6ac7c,0x3fd45d48ea3ab311b,0x477b6f9a185e6c15]⟩,⟨[_rcF,_rN,_rq,_rJ,_rG,_rO,_rM,_rbh,_rbE],[49896731250,0x1f0f2a2a80569b3f2d517a,0x1b1f7e8d266ba63c7dfff4,0x2cac2d456f926c0d852b38,0x75ac60506031e5f07543c,0x1679142cdb5d4e974ec584,0xa52dade0bed20b5506f60,0xbfa5fb14dbecb2189,0xd3d868366be6a63b]⟩,⟨[_rcG,_rN,_rq,_rJ,_rG,_rO,_rM,_rbh,_rbE],[4989673125,0x31a766c7e0a20867b7ae9,0x2b5974705cf51fcbf58e2,0x4783974ab4593b7145e2c,0xbc2e6faeca4dc100e79e,0x23f4c99d9bfba47f871d2,0x107a53a257e0d6917120c,0x1326fb0e36197baa2,0x155f1ad0ae93a9e0]⟩,⟨[_rcH,_rN,_rq,_rJ,_rG,_rO,_rM,_rbh,_rbE],[24948365625,0x1f11f24e4517ae0c7b6221,0x1b20d6fa813af06b397d42,0x2c9d2797df2522f3591bce,0x75c129c7a2d7baaa85ebe,0x167820d9cfecc98fa2fb86,0xa558787615d076e5b940e,0xbf7d17d90946e90ad,0xd6724ecc5f47b1c9]⟩,⟨[_rcI,_rN,_rq,_rJ,_rG,_rO,_rM,_rbh,_rbE],[8316121875,0xa5a63636874392134bd51,0x90a7f844d7bb30e490b0a,0xee40f1703391d0c27f83e,0x2739756fc660f7cd56392,0x77db16438036a49a8353e,0x370f39f517070b342a9fe,0x3fe1fe5bb7812b4f7,0x469d781180b10697]⟩,⟨[_rcJ,_rN,_rq,_rJ,_rG,_rO,_rM,_rbh,_rbE],[24948365625,0x1f08a03ca56b556543b393,0x1b17e8c5fc20a6cdd699fe,0x2cb23e8e4ad0b03dbe6b3a,0x759d05cc31619a181e2a6,0x1678fe024e2a37155e4c6a,0xa4c74455f50b77f5e4312,0xbf85ce8c6795a47b0,0xd5b70c24e7f1104a]⟩,⟨[_rcK,_r4,_rbs,_rq,_rH,_rT,_rS,_rcC,_rR],[_wbc,97534556346523,0x1d926573725834b9,0x371c57450e5d51bef,0x1701c83e4fd41c837,0x7fd43f0a26b0549,0xa0870398bbe,31151296725804,_wbd]⟩,⟨[_rcL,_r4,_rbs,_rq,_rH,_rT,_rS,_rcC,_rR],[_wbc,97519954698931,0x1d92d428083b9df5,0x371b2283988bbc119,0x1701077ebb30f7827,0x7f92412962b7c05,0xa0759d5c350,31141955514960,_wbd]⟩,⟨[_rcM,_r4,_rcd,_rq,_rH,_rG,_rO,_rS,_rbC],[_wbe,0xdc8a39b7f311da0819125,0xe23ac690eeb549758c47720,0x96c3a2de9d74131949e67f1965,0x43cb42b1f1f854a590e058ccf2,0x3ff5c17ae5ae10122556a81374,0xf97f132cbd4a6dfba3ca9697b4,0x4c59dd258bfb226953fc26,0x53f63dd6a3d0cdc35642c0]⟩,⟨[_rcN,_r4,_rcd,_rq,_rH,_rG,_rO,_rS,_rbC],[_wbe,0xdca5e723b160ddfd1e055,0xd6f994cbf021739ffd7a120,0x96d6e0b33de2587b1c0ff2bcc5,0x43d49b9ce489f4cb184865ba62,0x3ffdf48b26856e678694a43e6c,0xf9a13cf3e435d553baa6176d4c,0x4c6445beb5793de4cb33ee,0x540117e9893856c0ae1ee8]⟩,⟨[_rcO,_r4,_rcd,_rq,_rH,_rG,_rO,_rS,_rbC],[_wbe,0xdca891e544f9052446055,0xd1e27b58b677d7b4db3dd20,0x96dab75c89e3ccd6f4f50ad4c5,0x43d65ef1c2c8e256eed78c8c62,0x4002542c041f3506a6828b916c,0xf9b2f65f8ee42952015289e84c,0x4c697a6e31a947dbb612ee,0x540655ba7613d75f2e37e8]⟩,⟨[_rcP,_r4,_rcd,_rq,_rH,_rG,_rO,_rS,_rbC],[_wbe,0x1b914736bea2d975c5a3dd,0x1c4758d1dc4d4024aa4965a0,0x12d8745ba81a6af62100d3de22d,0x87968562aa67fe092257672332,0x7feb82f4a38e909ce264ee231c,0x1f2fe2654f8b7518d0e41955c1c,0x98b3ba49b6dae9115a1b8e,0xa7ec7babc35346541083f8]⟩,⟨[_rcQ,_r4,_rcd,_rq,_rH,_rG,_rO,_rS,_rbC],[_wbe,0x1b94bce4366cb9f466423d,0x1adf32993c7ac569f86fb9a0,0x12dadc163c2833a25b4602528ed,0x87a937388f8b3e54312780fe12,0x7ffbe915253d4d47a4e0e6790c,0x1f34279e3468e203d3bf897074c,0x98c88b7c09d72008488b1e,0xa8022fd18e22584ec03c48]⟩,⟨[_rcR,_r4,_rcd,_rq,_rH,_rG,_rO,_rS,_rbC],[_wbe,0x1b95123c68dfbed94b423d,0x1a3c4f6ad54591ec942831a0,0x12db56eb65a8622dd662a5558ed,0x87acbde24c09196bde45cea212,0x8004a856e070da85e4bcb51f0c,0x1f365ecba9beac839c9517bfd4c,0x98d2f4db023733f61e491e,0xa80cab7367d9598bc06e48]⟩,⟨[_rcK,_r4,_rbs,_rq,_rH,_rT,_rS,_rbf,_rR],[_wbc,97534556346523,0x1d926573725834b9,0x371c57450e5d51bef,0x1701c83e4fd41c837,0x9e19081a7cb3d69,0xa0870398bbe,31151296725804,_wbd]⟩,⟨[_rcL,_r4,_rbs,_rq,_rH,_rT,_rS,_rbf,_rR],[_wbc,97519954698931,0x1d92d428083b9df5,0x371b2283988bbc119,0x1701077ebb30f7827,0x9dd4b7628378385,0xa0759d5c350,31141955514960,_wbd]⟩,⟨[_rcM,_rbF,_rbs,_rN,_rq,_rJ,_rG,_rT,_rbf],[2258073,0x250cca860e91d0b44,0x3ffda246de306fdc8,0x26ba2e35a0449eeee,0xf565f172d699e8990,0x124184947e1dc5723b6,0x4ddc2a5fdb589cf4e,0x97811a44a4d134c0a,0x23c2e98d28e228]⟩,⟨[_rcN,_rbF,_rbs,_rN,_rq,_rJ,_rG,_rT,_rbf],[2258073,0x25217b58e3481a90c,0x3fb2c9059f3e3a220,0x25d426237af59799b,0xf3e20f2b607160c58,0x1241bb670d231994abc,0x4d859b395311de8dc,0x98266863052df6b96,0x23c34a1e4b5f60]⟩,⟨[_rcO,_rbF,_rbs,_rN,_rq,_rJ,_rG,_rT,_rbf],[2258073,0x24f8149409d2763fc,0x3fed973ab3a98dc60,0x2525de06f7667b41b,0xf3bb4b7c6b45cb208,0x124453a5878858c37bc,0x4daaa33486c250b7c,0x98f9a6e69e9ecb8d6,0x23c288e41ede70]⟩,⟨[_rcP,_rbF,_rbs,_rN,_rq,_rJ,_rG,_rT,_rbf],[2258073,0x4a19950b71b78ad8c,0x7ffb448c947007942,0x4d745c6a8d0ae19a5,0x1eacbe2e13e0c823be,0x24830928a7cda6146d8,0x9bb854be4e633675e,0x12f0234868d2f64860,0x4785d319ac5fd0]⟩,⟨[_rcQ,_rbF,_rbs,_rN,_rq,_rJ,_rG,_rT,_rbf],[2258073,0x4a42f6b11b241e91c,0x7f65920a168b9c1f2,0x4ba84c46426cd2eff,0x1e7c41e5251bb7294e,0x248376cdc5d84e594e4,0x9b0b36713dd5b9a7a,0x1304cd0c34de8e8778,0x4786943bf15a40]⟩,⟨[_rcR,_rbF,_rbs,_rN,_rq,_rJ,_rG,_rT,_rbf],[2258073,0x49f029276838d5efc,0x7fdb2e743f6243672,0x4a4bbc0d3b4e9a3ff,0x1e77696f46764474ae,0x2488a74abaa2ccb6ee4,0x9b554667a5369dfba,0x131f34dca80ca921f8,0x478511c7985860]⟩,⟨[_rcK,_r4,_rbs,_rq,_rH,_rT,_rS,_rbg,_rR],[_wbc,97534556346523,0x1d926573725834b9,0x371c57450e5d51bef,0x1701c83e4fd41c837,0x5d3e83e4c3f11e9,0xa0870398bbe,31151296725804,_wbd]⟩,⟨[_rcL,_r4,_rbs,_rq,_rH,_rT,_rS,_rbg,_rR],[_wbc,97519954698931,0x1d92d428083b9df5,0x371b2283988bbc119,0x1701077ebb30f7827,0x5cff2dad9c4d185,0xa0759d5c350,31141955514960,_wbd]⟩,⟨[_rcM,_rbF,_rq,_rH,_rJ,_rT,_rbg,_rbD,_rR],[9000562500,0x4f9cca343489755a265c,0x6f1383815950f7ccaf3c,0x2c04f36f1903dc98ad50,0xff02ce7f3d4709d993e88,0x7ee5b1605e29b7d1abb8,0x1e03a7dab379f0d87,0x541fcd831421eeed,0x7fa3dab6c32f8240180]⟩]
private theorem _H7:FQ.allOkW 2 _L7=true:=by decide +kernel
private theorem _c7 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L7 i).rs:=FQ.applyCW e 2 _L7 _H7 i
private abbrev _L8:List FQ.C:=[⟨[_rcN,_rbF,_rq,_rH,_rJ,_rT,_rbg,_rbD,_rR],[90005625000,0x31a99ebb97bf633586cd4,0x45ee5f178d6385bf595fc,0x1be6a8355f64e04d80cd8,0x9f7213dbde5c2effe2c3d0,0x4fa5f84e7aeb554e308e0,0x12c4d86bac62b68897,0x346ae75663715bb7d,0x50842025ea7f8900cf18]⟩,⟨[_rcO,_rbF,_rq,_rH,_rJ,_rT,_rbg,_rbD,_rR],[30001875000,0x1083d82f6e4d9fa90a71c,0x17966b3201e23c2234fd4,0x97f2a6b66d13786e6d48,0x352624d3f16ca920a33bf0,0x1ace5eb550b88473e5da0,0x6401a8092436f25dd,0x1190d8bbcd4167cff,0x1bdaed810f3bc7b97608]⟩,⟨[_rcP,_rbF,_rq,_rH,_rJ,_rT,_rbg,_rbD,_rR],[90005625000,0x6383fcc05b5b42a06ccbc,0x8ad864606f01d477cc774,0x3706304a602b719ad0be8,0x13ec3821c2b7a96e44ba150,0x9e9f1db7071d788114c40,0x258491d109959ed4d9,0x6927c0e2e60d0a1d3,0x9f8cd16305e51de63bd8]⟩,⟨[_rcQ,_rbF,_rq,_rH,_rJ,_rT,_rbg,_rbD,_rR],[6000375000,0x69f263b15f2039fa718c,0x952fb9ca82482d071584,0x3b85ab1bffab0f6dd728,0x1542690c0ea3e0926804b0,0xa9ea9a3f7f33305d3260,0x280a563aaccf985d5,0x6fd2fe952627d427,0xabc488d7e53c967fb78]⟩,⟨[_rcR,_rbF,_rq,_rH,_rJ,_rT,_rbg,_rbD,_rR],[90005625000,0x6317111baf812de5fb834,0x8d86832acaaa07852f5bc,0x38fafe83e9cdeb0561158,0x13ee4dcf4c76dc158262650,0xa0d6383e75bc6d72613a0,0x25809f0316d1cca97b,0x69651465dc6b0e549,0xa7219104ed50696ee208]⟩,⟨[_rcK,_r4,_rbs,_rq,_rH,_rT,_rS,_rbh,_rR],[6219435781002024,0xb1675c6721b2,0x3b21190b7f238471,0x71b8897c33d58e10e,0x2e02b68dd9dd11dc5,0x13ba5246693d6561,22061596424292,62302593451608,0x38aea5b5ee94b470]⟩,⟨[_rcL,_r4,_rbs,_rq,_rH,_rT,_rS,_rbh,_rR],[6219435781002024,0xb160902c87dd,0x3b21f6e8fa495c7f,0x71b5db64d53707ddf,0x2e01352fcdb48d8dd,0x13b1c8a3b974f72f,22052255213448,62283911029920,0x38aea5b5ee94b470]⟩,⟨[_rcM,_rq,_rH,_rJ,_rG,_rT,_rbh,_rbE,_rR],[333343750,0x18d26cc0412863501100,0xd4c658413efcb2b68,0x9726f17847985d5ab4cc,0x2ac66279327543e1db8,0x858ea8c7b0c3319c8f4,0x10e3052a554b4b1f,0x403e12cb6fe397d,0x3854e7233c7ff4fca4c]⟩,⟨[_rcN,_rq,_rH,_rJ,_rG,_rT,_rbh,_rbE,_rR],[70002187500,0x1462f11346d6b7519fd390,0x1010a7582411d64db990,0x7c0aa427cd534fc0d9ae58,0x23068f308f54152d600cc,0x6dcba2018328883e82290,0xddcc9bdbf46724ccf,0x3489f2a32bf65765d,0x2e29223a4c66197192004]⟩,⟨[_rcO,_rq,_rH,_rJ,_rG,_rT,_rbh,_rbE,_rR],[70002187500,0x146d3ededff586be12a390,0x1a60bf6b2e0a57cc1390,0x7c0aea9e25064109384e58,0x22ea4d2e1060db897c64c,0x6e7064d81f5ad1f515f10,0xdd8442486932b2c7f,0x34d194d874e61fa2d,0x2e3c89fb02b7e42594684]⟩,⟨[_rcP,_rq,_rH,_rJ,_rG,_rT,_rbh,_rbE,_rR],[70002187500,0x28b93a6b0cbfeec08f6058,0x15d1568c82a90115bb38,0xf7fbe427180411597a3c18,0x462d798e34596b3c4eb8c,0xdb1e0ce5a37ad74795960,0x1bb4747933ddd6a431,0x6965d6d4cfe4729e3,0x5c6b4b34f989ba26e2a1c]⟩,⟨[_rcQ,_rq,_rH,_rJ,_rG,_rT,_rbh,_rbE,_rR],[666687500,0x63688dc5f038540118b8,0x4e56152e9281dec2f8,0x25cd9add770a78a3b6658,0xaacaa6b59a250cba8a4,0x217622be54b15209b6b0,0x4398910578a3d8fb,0x1003081e1426f821,0xe1169843afbbb98eb54]⟩,⟨[_rcR,_rq,_rH,_rJ,_rG,_rT,_rbh,_rbE,_rR],[23334062500,0xd9e29e9cb419319c84128,0x1195d4f20f5817c8e3e8,0x52b1f1be043388c108be08,0x1746de1e7f70ea503e76c,0x49a0433a16babf444cd10,0x93ad818445c373f71,0x2336633aa75fc4463,0x1ed306a70fe7dc2bd9b7c]⟩,⟨[_rg,_rn,_rbR,_rp,_ro,(_t _v12 (_k 0))],[1,1,2,1,1,4]⟩,⟨[_rg,_rbS,_rn,_rp,_rL,_rcv,_rbz],[8,1,8,8,8,20,16]⟩,⟨[_r7,_rc,_ra,_rg,_rs,_rj,(_l (_k 0) (_a (_s (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0)) _v1) (_k 13))),_rz,_rm,_rd,_rf,_rb,_rY],[1,_wb,_wc,1154776,_wp,1625,_wk,632272,929728,_wf,_wk,_wd,_wy]⟩,⟨[_r7,_rc,_ra,_rg,_rbS,_rs,_rj,_rz,_rt,_rf,_rb,_rQ,_rcz],[2,26000,449342,_wX,192125,6482644,932978,_wE,_wK,_wa,113582,_wU,8802940]⟩,⟨[_rg,_rC,_rci,_rp,_ro],[1,1,2,1,1]⟩,⟨[_rbS,_rr,_rbk,_ro],[1,128,20,12]⟩,⟨[_rbS,_rr,_rC,_rbn,_ro],[1,8,15,5,12]⟩,⟨[_rg,_re,_rr,_rbo,_rp,_ro],[1,1,8,2,1,1]⟩,⟨[_rg,_rbS,_rr,_rC,_rbc,_rp,_ro],[10,1,48,10,20,10,22]⟩,⟨[_r7,_rc,_ra,_rc1,_rg,_re,_rX,_rm,_rA,_rd,_rb],[48,624000,10784208,4566595,52337396,29325492,8386832,74976000,44422020,47020224,2725968]⟩,⟨[_r7,_rc,_ra,_rc2,_rg,_re,_rX,_rm,_rA,_rd,_rb],[104,1352000,23365784,4566595,166674633,17872616,25782461,162448000,50581760,101877152,5906264]⟩,⟨[_r7,_rc,_ra,_rc3,_rg,_re,_rX,_rm,_rA,_rd,_rb],[48,624000,10784208,913319,70603776,11059112,12953427,74976000,26155640,47020224,2725968]⟩,⟨[_r7,_rc,_ra,_rk,_rg,_re,_rcS,_rm,_rA,_rd,_rb,_rl],[1,_wb,_wc,_wV,_wT,1266169,_wY,_wa,_wZ,_wf,_wd,2096708]⟩,⟨[_r7,_rc,_ra,_rg,_re,_rr,_rX,_r6,_rd,_rt,_rf,_rb],[1,_wb,_wc,_w0,2028489,_wM,_ww,_wq,116752,862836,_wq,_wd]⟩,⟨[_r7,_rc,_ra,_rg,_rbS,_re,_rr,_rcS,_r6,_rt,_rf,_rb],[1,_wb,_wc,335124,149339,2028489,_wM,88697,_wq,_wf,_wq,_wd]⟩,⟨[_r7,_rc,_ra,_rg,_rbS,_rr,_rC,_rbq,_rd,_rt,_rf,_rb],[1,_wb,_wc,_w0,394236,2268066,_wr,_wq,823388,156200,_wq,_wd]⟩,⟨[_r7,_rc,_ra,_rg,_re,_rr,_rX,_rm,_r1,_rd,_rb],[13,169000,_w2,19121856,8556797,16157690,_wm,_w8,_wi,_w3,738283]⟩,⟨[_r7,_rc,_ra,_rg,_rbS,_re,_rr,_rcS,_r1,_rd,_rb],[1,_wb,_wc,533712,3736,2809489,7266466,234300,_wa,_wf,_wd]⟩,⟨[_r7,_rc,_ra,_rg,_rbS,_re,_rr,_rbl,_rd,_rb],[1,_wb,_wc,_we,_wk,_w1,4767266,_wa,_wf,_wd]⟩]
private theorem _H8:FQ.allOkW 1 _L8=true:=by decide +kernel
private theorem _c8 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L8 i).rs:=FQ.applyCW e 1 _L8 _H8 i
private abbrev _L9:List FQ.C:=[⟨[_r7,_rc,_ra,_rcW,_rg,_re,_rX,_rm,_rB,_rd,_rb],[13,169000,_w2,9133190,19121856,2234077,_wm,_w8,_wi,_w3,738283]⟩,⟨[_r7,_rc,_ra,_rb7,_rc1,_rg,_re,_rX,_rB,_rd,_rb],[3,39000,674013,3055398,699164,1616080,3742467,14944,4686000,2938764,170373]⟩,⟨[_r7,_rc,_ra,_rb7,_rc2,_rg,_re,_rm,_rB,_rd,_rb],[13,169000,_w2,51564922,_wm,30502752,2234077,_w8,_wi,_w3,738283]⟩,⟨[_r7,_rc,_ra,_rb7,_rc3,_rg,_re,_rm,_rB,_rd,_rb],[5,65000,_wO,43178090,_wy,_wL,4750165,1487280,_wi,_wP,_wQ]⟩,⟨[_r7,_rc,_ra,_rc1,_rg,_re,_rX,_rm,_rB,_rd,_rb],[48,624000,10784208,4566595,52337396,29325492,8386832,30553980,44422020,47020224,2725968]⟩,⟨[_r7,_rc,_ra,_rc2,_rg,_re,_rX,_rm,_rB,_rd,_rb],[104,1352000,23365784,4566595,166674633,17872616,25782461,111866240,50581760,101877152,5906264]⟩,⟨[_r7,_rc,_ra,_rc3,_rg,_re,_rX,_rm,_rB,_rd,_rb],[48,624000,10784208,913319,70603776,11059112,12953427,48820360,26155640,47020224,2725968]⟩,⟨[_r7,_rc,_ra,_rg,_re,_rr,_rcS,_rB,_rd,_rt,_rb],[1,_wb,_wc,518768,_w1,_wM,_ww,_wa,964644,14944,_wd]⟩,⟨[_rw,_rc,_ra,_rs,_rj,_rcl,_rU,_rz,_rd,_rf,_rb,_rbW,(_t _v13 (_k 5)),_rF],[1,_wb,_wc,_wp,1156401,_wk,_we,_wv,2450500,_we,_wd,_wD,_wv,_wX]⟩,⟨[_rw,_rc,_ra,_rs,_rj,_ry,_rz,_rf,_rb,_rbW,_rcw,_rb9,_rcx,_rF],[1,_wb,_wc,4009822,1234989,_wf,3099000,1549500,_wd,6198000,_wK,78588,_wi,1537000]⟩,⟨[_rw,_rc,_ra,_rn,_rs,_rbA,_ry,_rm,_rd,_rb,_rcw,_ri],[1,_wb,_wc,_wr,_wp,_wk,_wk,_wa,663452,_wd,632272,_we]⟩,⟨[_rw,_rc,_ra,_rs,_rj,_rbA,_rz,_rd,_rf,_rb,_rbW,_rcx,_rF],[1,_wb,_wc,2800478,1156401,151168,_wv,_wf,_we,_wd,_wD,3299360,_wX]⟩,⟨[_rw,_rc,_ra,_rn,_rs,_rx,_rcy,_rm,_rd,_rb],[1,_wb,_wc,_wr,_wp,_wk,_we,_wa,_wf,_wd]⟩,⟨[_rw,_rc,_ra,_rc0,_rg,_rj,_rP,_rm,_rd,_rL,_rb,_rbM,(_l (_k (-1)) _v24)],[1,_wb,_wc,_wm,_we,2214577,_wS,_wa,_wf,_wV,_wd,5058176,7587264]⟩,⟨[_rw,_rc,_ra,_rg,_rj,_rP,_rm,_rd,_rL,_rb,_rcz,_rbx],[1,_wb,_wc,_we,2214577,_wS,_wa,_wf,_wV,_wd,_wm,5058176]⟩,⟨[_rw,_rc,_ra,_rg,_rn,_rs,_rm,_rd,_rb,_rcb],[1,_wb,_wc,_we,_wr,_wp,_wa,_wf,_wd,_wy]⟩,⟨[_rw,_rc,_ra,_rn,_rs,_rx,_ry,_rE,_rf,_rb,_rba,_ru,_r2,_rbP],[3,39000,674013,8783297,24046202,1561033,2938764,12252500,4412736,170373,24505000,4686000,8825472,5877528]⟩,⟨[_rw,_rc,_ra,_rg,_rj,_rU,_rP,_rd,_rL,_rb,_rbx,_rbJ,_ru],[1,_wb,_wc,_we,6008209,_wm,_wi,4773220,_wH,_wd,12645440,7587264,_wa]⟩,⟨[_rw,_rc,_ra,_rs,_rj,_rx,_ry,_rf,_rb,_rV,_rbp,(_t _v1 (_k 5)),_ru],[1,_wb,_wc,_wp,1156401,_wk,_wf,_we,_wd,_wK,_wv,2450500,_wa]⟩,⟨[_rw,_rc,_ra,_rg,_rj,_rcZ,_rP,_rd,_rL,_rb,_rbM,_ru],[1,_wb,_wc,_we,6008209,_wm,_wi,_wf,_wH,_wd,12645440,_wa]⟩,⟨[_rw,_rc,_ra,_rn,_rs,_rx,_rcy,_rd,_rb,_ru],[1,_wb,_wc,_wr,_wp,_wk,_we,_wf,_wd,_wa]⟩,⟨[_rw,_rc,_ra,_rg,_rn,_rs,_rd,_rb,_rcX,_ru],[1,_wb,_wc,_we,_wr,_wp,_wf,_wd,_wy,_wa]⟩,⟨[_rw,_rc,_ra,_rn,_rs,_r3,_rx,_ry,_rf,_rb,_rV,_rbp,_ru],[2,26000,449342,137698,2961468,612625,19647,_wK,491324,113582,_wI,982648,_wE]⟩,⟨[_rw,_rc,_ra,_rs,_rj,_rm,_rd,_rf,_ro,_rb,_rby,_rZ],[1,_wb,_wc,4009822,1156401,_wa,_wf,_we,1058176,_wd,_wv,_wi]⟩,⟨[_rw,_rc,_ra,_rk,_rg,_re,_rm,_rd,_rA,_rp,_rb,_rl,_rbz],[1,_wb,_wc,_wH,5264544,2214577,_wa,_wf,_wi,_wm,_wd,_w4,7587264]⟩,⟨[_rw,_rc,_ra,_rk,_re,_rz,_rd,_rA,_rf,_rb,_rl,_rbp,_rY,(_t _v1 (_k 4))],[1,_wb,_wc,_wH,7479121,_wa,_wf,_wi,_we,_wd,_w4,_wX,_wE,5264544]⟩,⟨[_rw,_rc,_ra,_rg,_re,_r0,_ry,_rz,_rA,_rp,_rb,_rbB,_rY,_rV],[16,_ws,_wt,13549932,2488588,_wF,_wx,_wz,_w5,7286576,_wu,39565152,49984000,31346816]⟩,⟨[_rw,_rc,_ra,_rg,_re,_rm,_rd,_rA,_rf,_rb,_rbK,_rZ],[1,_wb,_wc,946735,2214577,_wa,_wf,_w6,524177,_wd,_wV,_wF]⟩,⟨[_rw,_rc,_ra,_re,_r0,_rX,_rm,_rd,_rA,_rf,_rb,_rbN],[112,1456000,25163152,120763544,28101187,2123476,174944000,109713856,103651380,52337396,6360592,104674792]⟩,⟨[_rw,_rc,_ra,_rk,_rg,_re,_r0,_rP,_rm,_rd,_rb,_rbx,_rl],[1,_wb,_wc,_wV,_wT,1266169,_wY,_wZ,_wa,_wf,_wd,3161360,2096708]⟩,⟨[_rw,_rc,_ra,_rk,_rg,_re,_rbQ,_ry,_rz,_rd,_rf,_rb,_rl,_rY,_rV],[1,_wb,_wc,_wH,_w0,466489,_wk,167408,_wa,812180,_wq,_wd,_w4,_wE,334816]⟩,⟨[_rw,_rc,_ra,_rg,_re,_r3,_ry,_rz,_rA,_rp,_rb,_rbB,_rY,_rV],[16,_ws,_wt,13549932,2488588,_wF,_wx,_wz,_w5,7286576,_wu,39565152,49984000,31346816]⟩]
private theorem _H9:FQ.allOkW 0 _L9=true:=by decide +kernel
private theorem _c9 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L9 i).rs:=FQ.applyCW e 0 _L9 _H9 i
private abbrev _L10:List FQ.C:=[⟨[_rw,_rc,_ra,_rC,_r3,_ry,_rE,_rm,_rb,_rba,_rcp,_rcA,_rV],[1,_wb,_wc,1346351,367728,_wf,1031840,_wa,_wd,2063680,3131678,1110428,_wK]⟩,⟨[_rw,_rc,_ra,_rk,_rg,_re,_r3,_rm,_rd,_rA,_rb,_rb6],[1,_wb,_wc,_wV,_wT,1266169,_wY,_wa,_wf,_wZ,_wd,2096708]⟩,⟨[_rw,_rc,_ra,_rk,_rg,_re,_r3,_rP,_rm,_rd,_rb,_rbx,_rl],[1,_wb,_wc,_wV,_wT,1266169,_wY,_wZ,_wa,_wf,_wd,3161360,2096708]⟩,⟨[_rw,_rc,_ra,_rk,_rg,_re,_rX,_rd,_r6,_rf,_rb,_rl,_rbj],[7,91000,1572697,14031950,4829384,14199423,_wS,6857116,5467000,5467000,397537,28063900,17256720]⟩,⟨[_rw,_rc,_ra,_rk,_re,_rx,_rd,_r6,_rf,_rb,_rl,_rbj,(_t _v10 (_k 2))],[1,_wb,_wc,4402914,4098225,_wk,_wf,_we,_we,_wd,8805828,_wv,_wX]⟩,⟨[_rw,_rc,_ra,_rg,_re,_rx,_r6,_rt,_rf,_ro,_rb,_rbm],[4,_wA,_wB,2759648,8113956,442911,_wE,_wI,_wE,2654712,_wC,_w7]⟩,⟨[_rw,_rc,_ra,_rk,_rg,_rC,_rx,_rd,_rbq,_rf,_rb,_rby,_rl],[1,_wb,_wc,2268066,533712,158311,394236,_wf,_wq,937200,_wd,312400,4536132]⟩,⟨[_rw,_rc,_ra,_rk,_rg,_re,_rX,_rm,_rd,_r1,_rb,_rl],[13,169000,_w2,16157690,19121856,8556797,_wm,_w8,_w3,_wi,738283,32315380]⟩,⟨[_rw,_rc,_ra,_rk,_rg,_re,_r3,_rbA,_rd,_r1,_rb,_rl],[3,39000,674013,21799398,1616080,8428467,699164,14944,2938764,4686000,170373,43598796]⟩,⟨[_rw,_rc,_ra,_rk,_rg,_re,_r3,_rx,_rd,_r1,_rb,_rl],[1,_wb,_wc,7266466,533712,2809489,234300,3736,_wf,_wa,_wd,14532932]⟩,⟨[_rw,_rc,_ra,_rk,_rg,_re,_rx,_rd,_rbl,_rb,_rl],[1,_wb,_wc,4767266,_we,_w1,_wk,_wf,_wa,_wd,9534532]⟩,⟨[_rw,_rc,_ra,_rk,_rg,_re,_rX,_rd,_rB,_rb,_rl,_rca],[1,_wb,_wc,_wM,_we,_w1,937200,_wf,_wa,_wd,2036932,2796656]⟩,⟨[_rw,_rc,_ra,_rk,_rg,_re,_rd,_rB,_rp,_rb,_rl,_rcb,_rbz],[1,_wb,_wc,_wM,2408112,310289,_wf,_wa,937200,_wd,2036932,952144,1874400]⟩,⟨[_rw,_rc,_ra,_rk,_re,_rX,_rU,_rd,_rB,_rf,_rb,_rl,_rbJ,_rbp],[1,_wb,_wc,_wM,2718401,_ww,2170076,3149664,_wa,_we,_wd,2036932,4340152,_wv]⟩,⟨[_rw,_rc,_ra,_rk,_rC,_r0,_rX,_rm,_rd,_rb,_rl,_rbi],[1,_wb,_wc,141346,_wr,367728,151168,_wa,_wf,_wd,282692,4055200]⟩,⟨[_rw,_rc,_ra,_rg,_re,_rX,_ry,_rd,_rB,_rb,_rV,_rZ],[4,_wA,_wB,_wD,4989956,442911,767975,3150377,_wU,_wC,1535950,_w7]⟩,⟨[_rw,_rc,_ra,_rk,_rg,_re,_rbY,_rm,_rd,_rB,_rb,_rl],[13,169000,_w2,51564922,30502752,2234077,_wm,_w8,_w3,_wi,738283,103129844]⟩,⟨[_rw,_rc,_ra,_rk,_rg,_re,_rbQ,_rm,_rd,_rB,_rb,_rl],[5,65000,_wO,43178090,_wL,4750165,_wy,1487280,_wP,_wi,_wQ,86356180]⟩,⟨[_rw,_rc,_ra,_rk,_rg,_re,_rx,_rB,_rt,_rb,_rl,_rb2],[1,_wb,_wc,_wM,_we,_w1,_ww,_wa,_wf,_wd,2036932,1916788]⟩,⟨[_rw,_rc,_ra,_rk,_rg,_re,_r3,_ry,_rB,_rb,(_t _v1 (_k 3)),_rl,_rbP],[1,_wb,_wc,_wM,518768,_w1,_ww,_wf,_wa,_wd,964644,2036932,_wK]⟩,⟨[_rw,_rc,_ra,_rk,_rg,_re,_r3,_ry,_rB,_rp,_rb,_rV,_rbB,_rl],[1,_wb,_wc,_wM,1483412,282845,_ww,_wf,_wa,964644,_wd,_wK,1929288,2036932]⟩,⟨[_rw,_rc,_ra,_re,_r3,_rm,_rd,_rB,_rf,_rb,_rbK,_rb9],[16,_ws,_wt,18161996,_wF,_w7,_wx,_w5,8386832,_wu,16773664,2123476]⟩,⟨[_rw,_rc,_ra,_rk,_re,_rx,_rU,_rd,_rB,_rb,_rl,_ri,_rco],[1,_wb,_wc,_wM,_w1,_ww,937200,1916788,_wa,_wd,2036932,_we,1874400]⟩,⟨[_rw,_rc,_ra,_rk,_re,_r3,_ry,_rd,_rB,_rb,_rl,_ri,_rbP],[1,_wb,_wc,_wM,_w1,_ww,14944,964644,_wa,_wd,2036932,518768,29888]⟩,⟨[_rw,_rc,_ra,_rbe,_re,_rbd,_rr,_rm,_rd,_rA,_rb],[1,_wb,_wc,193560,2137009,_we,2441698,_wa,_wf,2451520,_wd]⟩,⟨[_rw,_rc,_ra,_rk,_rbe,_re,_rbd,_r6,_rt,_rf,_ro,_rb,_rl],[1,_wb,_wc,_wM,_ww,2028489,_w0,_wq,_wf,_wq,335124,_wd,2036932]⟩,⟨[_rw,_rc,_ra,_rbe,_rr,_rC,_rbd,_rd,_rbq,_rf,_ro,_rb],[1,_wb,_wc,394236,2268066,_wr,_w0,_wf,_wq,_wq,846112,_wd]⟩,⟨[_rw,_rc,_ra,_rbe,_re,_rbd,_rr,_rd,_r1,_ro,_rb],[1,_wb,_wc,_ww,2809489,_we,7266466,_wf,_wa,533712,_wd]⟩,⟨[_rw,_rc,_ra,_rbe,_re,_rbd,_rr,_rd,_rbl,_ro,_rb],[1,_wb,_wc,_wk,_w1,_we,4767266,_wf,_wa,_we,_wd]⟩,⟨[_rw,_rc,_ra,_rbe,_re,_rbd,_rr,_rd,_rB,_ro,_rb],[1,_wb,_wc,_ww,_w1,_we,_wM,_wf,_wa,533712,_wd]⟩,⟨[_ri,_rn,_rbT,_rp,_rb0],[1,1,1,1,2]⟩,⟨[_rbL,_rc,_ra,_rbH,_rs,_rj,_rce,_rm,_rd,_rf,_rb,_r2],[1,_wb,_wc,_wk,_wp,1156401,_we,_wa,_wf,_we,_wd,_wv]⟩]
private theorem _H10:FQ.allOkW 0 _L10=true:=by decide +kernel
private theorem _c10 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L10 i).rs:=FQ.applyCW e 0 _L10 _H10 i
private abbrev _L11:List FQ.C:=[⟨[_rk,_rbH,_rbT,_rbk,_rl],[128,1,12,20,256]⟩,⟨[_rbH,_rr,_rC,_rbT,_rbn],[1,8,15,12,5]⟩,⟨[_rk,_rbH,_rbT,_rbc,_r2,_rl],[48,1,12,20,20,96]⟩,⟨[_rbL,_rc,_ra,_rk,_ri,_re,_rce,_rm,_rA,_rd,_rb,_rl],[1,_wb,_wc,_wH,_we,6008209,_wm,_wa,_wi,_wf,_wd,_w4]⟩,⟨[_rk,_rbH,_rce,_rl,(_t _v3 (_k 2))],[8,1,8,16,20]⟩,⟨[_rbL,_rc,_ra,_ri,_rbH,_re,_rbT,_r6,_rd,_rf,_rb,(_l (_k 2) _v3)],[4,_wA,_wB,2759648,442911,8113956,6573064,_wE,_wI,_wE,_wC,_w7]⟩,⟨[_rbL,_rc,_ra,_rk,_rP,_ri,_re,_rce,_rm,_rd,_rb,_rl,_rcq],[1,_wb,_wc,_wH,_wi,_we,6008209,_wm,_wa,_wf,_wd,_w4,12645440]⟩,⟨[_rC,_rbT,_rp,(_l (_k 1) _v4),_rbz],[1,1,1,1,2]⟩,⟨[_rbL,_rc,_ra,(_l (_k 0) (_s (_m 2 _v14) (_s (_a (_a _v1 _v2) _v3) (_m 2 _v0)))),_rbH,_re,_rbT,_r6,_rd,_rf,_rb,_rbp,_r5],[16,_ws,_wt,_w7,_wF,33309756,5069004,12496000,_wx,_wN,_wu,22077184,20369320]⟩,⟨[_rbL,_rc,_ra,_rk,_rP,_re,_rce,_rm,_rd,_rf,_rb,_rl,_rbp,_rcq],[1,_wb,_wc,_wH,_wi,7479121,5264544,_wa,_wf,_we,_wd,_w4,_wv,12645440]⟩,⟨[_rbL,_rc,_ra,_ri,_rbH,_rr,_rC,_rbT,_rbq,_rd,_rf,_rb],[1,_wb,_wc,_w0,394236,2268066,_wr,156200,_wq,_wf,_wq,_wd]⟩,⟨[_rbL,_rc,_ra,_rk,_ri,_rbH,_re,_rce,_r1,_rd,_rb,_rl],[1,_wb,_wc,7266466,_we,_ww,2809489,937200,_wa,_wf,_wd,14532932]⟩,⟨[_rbL,_rc,_ra,_rk,_ri,_rbH,_re,_rbl,_rd,_rb,_rl],[1,_wb,_wc,4767266,_we,_wk,_w1,_wa,_wf,_wd,9534532]⟩,⟨[_rbL,_rc,_ra,_ri,_rbH,_re,_rbT,_rB,_rd,_rb,(_l (_k 2) _v3)],[4,_wA,_wB,_wD,442911,4989956,325064,_wU,_wI,_wC,_w7]⟩,⟨[_rn,_rK,_rE,_ro,_rba,(_t _v0 (_k 1))],[20,1,20,12,40,32]⟩,⟨[_rs,_rbt],[1,1]⟩,⟨[_ri,_rn,_rci,_rp,_ro],[1,1,2,1,1]⟩,⟨[_rh,_rc,_ra,_rj,_rK,_rz,_rbk,_rt,_rf,_rb,_rF,_rQ,_rbt],[3,39000,674013,3469203,1561033,8825472,12252500,2938764,4412736,170373,4139472,17650944,73973798]⟩,⟨[_rh,_rc,_ra,_rn,_rK,_rz,_rbn,_rt,_rf,_rb,_rF,_rQ,_rbt],[3,39000,674013,5720172,1561033,8825472,3063125,2938764,4412736,170373,4139472,17650944,458798]⟩,⟨[_rj,_rz,_rbo,_rF,_rQ,_rbt],[1,1,1,1,2,4]⟩,⟨[_rh,_rc,_ra,_rj,_rK,_rz,_rbc,_rt,_rf,_rb,_rF,_rQ,_rbt],[3,39000,674013,3469203,1561033,21077972,12252500,2938764,4412736,170373,16391972,42155944,24963798]⟩,⟨[_rbO,_rch,_rbt],[1,2,1]⟩,⟨[_rk,_rj,_rbG,_rA,_rl,_rb3],[8,14,3,5,16,13]⟩,⟨[_rh,_rc,_ra,_ri,_rj,_rbb,_rm,_rd,_rA,_rb,_rbt],[13,169000,_w2,30502752,13614973,_wm,20306000,_w3,_wi,738283,51564922]⟩,⟨[_rh,_rc,_ra,_ri,_rj,_rbu,_rm,_rd,_rA,_rb,_rbt],[5,65000,_wO,_wL,11072885,_wy,7810000,_wP,_wi,_wQ,43178090]⟩,⟨[_rbO,_rbt,_rch],[1,1,2]⟩,⟨[_rh,_rc,_ra,_rk,_rj,_rbv,_rm,_rd,_rA,_rb,_rb3,_rl],[1,_wb,_wc,2441698,2137009,367728,_wa,_wf,2451520,_wd,696672,4883396]⟩,⟨[_rh,_rc,_ra,_rj,_rK,_rz,_r6,_rt,_rf,_rb,_rF,_rQ,_rbt],[9,117000,2022039,34912609,1619974,1971416,12252500,8816292,13238208,511119,12418416,3942832,25881394]⟩,⟨[_rh,_rc,_ra,_rn,_rK,_rd,_rbq,_rt,_rf,_rb,_rF,_rbt],[5,65000,_wO,1572555,2316136,3427028,_wL,_we,_wL,_wQ,6899120,27898218]⟩,⟨[_rj,_rE,_r1,_rF,_rba,_rbt],[1,1,1,1,2,4]⟩,⟨[_rj,_rbl,_rF,_rbt],[1,1,1,4]⟩,⟨[_rE,_rB,_rF,_rba],[1,1,1,2]⟩]
private theorem _H11:FQ.allOkW 0 _L11=true:=by decide +kernel
private theorem _c11 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L11 i).rs:=FQ.applyCW e 0 _L11 _H11 i
private abbrev _L12:List FQ.C:=[⟨[_rn,_rs,_rK,_rE,_ro,_rba],[20,32,1,20,12,40]⟩,⟨[_rn,_rK,_rE,_rs,_ro,_rba],[20,1,20,32,12,40]⟩,⟨[_rh,_rc,_ra,_ri,_rn,_rz,_rm,_rd,_rbk,_rf,_rb,_rQ,_r8],[16,_ws,_wt,21313491,2811075,4442202,20549798,_wx,3701835,2221101,_wu,8884404,20973071]⟩,⟨[_rh,_rc,_ra,_rn,_rz,_rd,_rbn,_rt,_rf,_rb,_rF,_rQ,_r8],[4,_wA,_wB,6479901,11767296,917596,3701835,3000756,_wD,_wC,5519296,_wN,8019644]⟩,⟨[_rh,_rc,_ra,_ri,_rj,_rz,_rm,_rd,_rbo,_rb,_rQ,_r8],[2,26000,449342,_wv,111345,_wR,2383633,_wK,_wR,113582,_wp,_wS]⟩,⟨[_rh,_rc,_ra,_ri,_rj,_rz,_rm,_rd,_rbc,_rf,_rb,_rQ,_r8],[2,26000,449342,2201457,111345,2714679,409321,_wK,1233945,_wR,113582,5429358,2775877]⟩,⟨[_rbO,_rn,_rK,_rE,_ro,_rba,_rch],[32,20,1,20,12,40,64]⟩,⟨[_rh,_rc,_ra,_rk,_ri,_rj,_rU,_rm,_rd,_rA,_rb,_rbJ,_rl],[1,_wb,_wc,_wH,_we,6008209,_wm,_wa,4773220,_wi,_wd,7587264,_w4]⟩,⟨[_rh,_rc,_ra,_rk,_ri,_rj,_ry,_rm,_rA,_rp,_rb,_rV,_rl,_rbB],[1,_wb,_wc,_wH,6244132,1234989,_wf,_wa,_wi,4773220,_wd,_wK,_w4,9546440]⟩,⟨[_rh,_rc,_ra,_rk,_rj,_rbI,_rm,_rd,_rA,_rf,_rb,_rl,_rbK],[5,65000,_wO,1061738,543797,1316136,7810000,_wP,5290880,2090016,_wQ,2123476,4180032]⟩,⟨[_rh,_rc,_ra,_rk,_ri,_rj,_rbb,_rm,_rd,_rA,_rb,_rl],[13,169000,_w2,51564922,30502752,13614973,_wm,20306000,_w3,_wi,738283,103129844]⟩,⟨[_rh,_rc,_ra,_rk,_ri,_rj,_rbu,_rm,_rd,_rA,_rb,_rl],[5,65000,_wO,43178090,_wL,11072885,_wy,7810000,_wP,_wi,_wQ,86356180]⟩,⟨[_rh,_rc,_ra,_ri,_rj,_rz,_rd,_r6,_rf,_rb,_rF,_rQ,_r8],[8,104000,1797368,5103993,11550885,5922936,7836704,3701835,6663303,454328,830606,11845872,_wH]⟩,⟨[_rh,_rc,_ra,_ri,_rn,_rz,_rm,_rd,_rbq,_rf,_rb,_rQ,_r8],[4,_wA,_wB,4402914,1011255,493578,3286532,_wI,1233945,_wp,_wC,987156,5551754]⟩,⟨[_rh,_rc,_ra,_rj,_rE,_rz,_rd,_r1,_rf,_rb,_rF,_rQ,_rba,_r8],[2,26000,449342,111345,7604623,_wD,_wK,2701583,_wv,113582,5461231,11767296,15209246,3509696]⟩,⟨[_rh,_rc,_ra,_rj,_rE,_rz,_rd,_rbl,_rf,_rb,_rF,_rQ,_rba,_r8],[2,26000,449342,111345,4903040,_wD,_wK,2701583,_wv,113582,5461231,11767296,9806080,3509696]⟩,⟨[_rh,_rc,_ra,_ri,_re,_rP,_rm,_rd,_rp,_rL,_rb,_rbx,_rbz],[1,_wb,_wc,5264544,2214577,_wi,_wa,_wf,_wm,_wH,_wd,12645440,7587264]⟩,⟨[_rh,_rc,_ra,_rK,_rbI,_rP,_rz,_rm,_rd,_rf,_ro,_rb,_rbx,_rY],[32,416000,7189472,308179,8327439,29614680,27518856,22465144,31346816,13759428,1781520,1817312,59229360,55037712]⟩,⟨[_rK,_rca],[1,4]⟩,⟨[_rK,_rL,(_t _v1 (_k 6)),_rcv],[1,8,8,20]⟩,⟨[_ri,_rbb,_rL,(_l (_k 6) _v1),(_t (_s (_a (_a _v1 _v2) _v3) (_m 2 _v0)) (_k 5)),_rb3],[15,5,56,14,15,17]⟩,⟨[_ri,_rbb,_rE,_rL,(_l (_k 6) _v1),(_t _v14 (_k 3)),_rb3],[15,5,15,56,14,30,17]⟩,⟨[_ri,_re,_rbb,_rP,_rL,(_l (_k 3) _v14),_rb3],[9,14,3,5,56,10,13]⟩,⟨[_rh,_rc,_ra,_re,_rbb,_rz,_rd,_rf,_rb,_rF,_rb3,_rY,_rcz],[7,91000,1572697,16949745,1475823,29447706,6857116,14723853,397537,18513706,3675499,58895412,33120075]⟩,⟨[_rh,_rc,_ra,_ri,_re,_rbu,_rz,_rd,_rf,_rL,_rb,_rF,_rY],[1,_wb,_wc,_wT,2214577,_wk,1896816,_wf,948408,_wH,_wd,334816,_wm]⟩,⟨[_rL,_r8,_rbi,(_t _v1 (_k 4))],[2,1,5,2]⟩,⟨[_rh,_rc,_ra,_ri,_rn,_ry,_rm,_rp,_rb,_r8,_rbi,_rV,_rbB],[1,_wb,_wc,3931234,2774833,_wf,_wa,2460322,_wd,_w6,3701835,_wK,4920644]⟩,⟨[_rh,_rc,_ra,_ri,_rs,_rU,_rm,_rd,_rf,_rb,_r8,_rbK,(_t _v13 (_k 3))],[1,_wb,_wc,1156401,_wp,_wr,_wa,1294099,_wr,_wd,_wy,629022,629022]⟩,⟨[_rh,_rc,_ra,_rj,_rU,_rP,_rm,_rd,_rf,_rb,_rbx,_r8,_rbK,(_t _v13 (_k 3))],[4,_wA,_wB,8327439,8104749,3701835,_wU,12023101,_wD,_wC,7403670,_wF,11767296,16209498]⟩,⟨[_rh,_rc,_ra,_rn,_ry,_rbI,_rm,_rp,_rb,_rb5,_rbi,_rcA,(_l (_k 3) _v13)],[4,_wA,_wB,11413684,_wI,_w6,_wU,2135996,_wC,4271992,_w5,314352,7836704]⟩,⟨[_rh,_rc,_ra,_ri,_rn,_ry,_rbb,_rm,_rp,_rb,_rb5,_r8,(_l (_k 3) _v13)],[8,104000,1797368,21084734,7391324,7836704,_wR,12496000,7096337,454328,14192674,7154884,_wx]⟩,⟨[_rh,_rc,_ra,_ri,_rn,_ry,_rbu,_rm,_rp,_rb,_rb5,_r8,(_l (_k 3) _v13)],[16,_ws,_wt,36986899,14782648,_wx,_wR,_wz,13452307,_wu,26904614,_w4,31346816]⟩]
private theorem _H12:FQ.allOkW 0 _L12=true:=by decide +kernel
private theorem _c12 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L12 i).rs:=FQ.applyCW e 0 _L12 _H12 i
private abbrev _L13:List FQ.C:=[⟨[_rh,_rc,_ra,_ri,_rs,_rU,_rm,_rd,_rf,_rb,_rbN,_rb4,_r8],[1,_wb,_wc,1156401,_wp,_wr,_wa,1294099,_wr,_wd,629022,629022,_wy]⟩,⟨[_rh,_rc,_ra,_rj,_rU,_rbb,_rm,_rd,_rf,_rb,_rbN,_rb4,_r8],[8,104000,1797368,13693410,13248030,_wR,12496000,21084734,13988397,454328,27976794,26496060,7154884]⟩,⟨[_rh,_rc,_ra,_rj,_rU,_rbu,_rm,_rd,_rf,_rb,_rbN,_rb4,_r8],[16,_ws,_wt,22204251,21313491,_wR,_wz,36986899,_wN,_wu,47069184,42626982,_w4]⟩,⟨[_rh,_rc,_ra,_ri,_rs,_rbG,_ry,_rm,_rd,_rb,_rb1,_r8],[1,_wb,_wc,_we,_wp,104837,104837,_wa,874751,_wd,209674,845196]⟩,⟨[_rh,_rc,_ra,_ri,_rj,_rbG,_ry,_rbb,_rm,_rd,_rb,_rb1],[8,104000,1797368,13988397,5071176,1788721,_wS,_wR,12496000,5307616,454328,5058176]⟩,⟨[_rh,_rc,_ra,_ri,_rj,_rbG,_ry,_rbu,_rm,_rd,_rb,_rb1],[16,_ws,_wt,_wN,11623086,_wF,6538910,_wR,_wz,9134498,_wu,13077820]⟩,⟨[_rh,_rc,_ra,_ri,_re,_rP,_rm,_rd,_rL,_rb,_rbx,_rZ],[1,_wb,_wc,_we,2214577,_wS,_wa,_wf,_wV,_wd,5058176,_wm]⟩,⟨[_rI,_rr,_rbk,_ro],[1,128,20,12]⟩,⟨[_rI,_rn,_rr,_rbn,_ro],[1,15,8,5,12]⟩,⟨[_ri,_re,_rr,_rbo,_rp,_ro],[1,1,8,2,1,1]⟩,⟨[_rI,_rr,_rz,_rbc,_ro,_rF,_rQ],[1,48,20,20,12,20,40]⟩,⟨[_rh,_rc,_ra,_rk,_ri,_rj,_rbR,_rm,_rd,_rA,_rp,_rb,_rl,_rbV],[1,_wb,_wc,_wH,5264544,2214577,7587264,_wa,_wf,_wi,_wm,_wd,_w4,15174528]⟩,⟨[_rh,_rc,_ra,_rk,_rj,_rbI,_rz,_rm,_rd,_rA,_rf,_rb,_rl,_rY],[5,65000,_wO,1061738,543797,1316136,4180032,3629968,_wP,5290880,2090016,_wQ,2123476,8360064]⟩,⟨[_rh,_rc,_ra,_rk,_rj,_rbv,_rz,_rm,_rd,_rA,_rf,_rb,_rl,_rY],[5,65000,_wO,1061738,5808341,1316136,4180032,3629968,_wP,5290880,2090016,_wQ,2123476,8360064]⟩,⟨[_rh,_rc,_ra,_rI,_rj,_rr,_rd,_r6,_rf,_ro,_rb,_rF],[5,65000,_wO,845224,20491125,16130922,_wP,_wL,_wL,_wD,_wQ,6899120]⟩,⟨[_rh,_rc,_ra,_rI,_rn,_rr,_rd,_rbq,_rf,_ro,_rb,_rF],[5,65000,_wO,2316136,1572555,27898218,_wP,_wL,_wL,_we,_wQ,6899120]⟩,⟨[_rh,_rc,_ra,_ri,_rj,_rr,_rbI,_rd,_r1,_rb,_rF],[1,_wb,_wc,_wT,1898441,7371074,_wY,_wf,_wZ,_wd,18680]⟩,⟨[_rh,_rc,_ra,_ri,_rj,_rr,_rbb,_rm,_rd,_r1,_rb],[13,169000,_w2,30502752,19937693,76855802,_wm,_w8,_w3,_wi,738283]⟩,⟨[_rh,_rc,_ra,_ri,_rj,_rr,_rbu,_rm,_rd,_r1,_rb],[5,65000,_wO,_wL,17395605,68468970,_wy,1487280,_wP,_wi,_wQ]⟩,⟨[_re,_rr,_rbl,_rF],[1,4,1,1]⟩,⟨[_rh,_rc,_ra,_ri,_rj,_rr,_rbI,_rd,_rB,_rb,_rF],[1,_wb,_wc,_wT,317761,_wV,_wY,_wf,_wZ,_wd,18680]⟩,⟨[_rh,_rc,_ra,_ri,_rj,_rr,_rbb,_rm,_rd,_rB,_rb],[13,169000,_w2,30502752,13614973,51564922,_wm,_w8,_w3,_wi,738283]⟩,⟨[_rh,_rc,_ra,_ri,_rj,_rr,_rbu,_rm,_rd,_rB,_rb],[5,65000,_wO,_wL,11072885,43178090,_wy,1487280,_wP,_wi,_wQ]⟩,⟨[_rh,_rc,_ra,_rI,_re,_rs,_r9,_rz,_rt,_rf,_rb,_rF,_rQ],[1,_wb,_wc,_wk,1156401,_wp,2450500,_wv,_wf,_we,_wd,_wX,_wD]⟩,⟨[_rh,_rc,_ra,_rI,_rj,_r9,_rz,_rs,_rt,_rf,_rb,_rF,_rQ],[1,_wb,_wc,_wk,1156401,2450500,_wv,_wp,_wf,_we,_wd,_wX,_wD]⟩,⟨[_rh,_rc,_ra,_rI,_rj,_r9,_rz,_rbk,_rt,_rf,_rb,_rF,_rQ],[64,832000,14378944,20973071,74009664,147947596,188276736,_w5,62693632,94138368,3634624,88308736,376553472]⟩,⟨[_rh,_rc,_ra,_rI,_rn,_r9,_rz,_rbn,_rt,_rf,_rb,_rF,_rQ],[4,_wA,_wB,_w6,6479901,917596,11767296,3701835,_wI,_wD,_wC,5519296,_wN]⟩,⟨[_rh,_rc,_ra,_rI,_rj,_r9,_rz,_rbo,_rt,_rf,_rb,_rF,_rQ],[2,26000,449342,632272,3053169,4901000,6624015,_wR,_wK,_wv,113582,3500015,13248030]⟩,⟨[_rh,_rc,_ra,_rI,_rj,_r9,_rz,_rbc,_rt,_rf,_rb,_rF,_rQ],[8,104000,1797368,2775877,9251208,16642532,28470372,4935780,7836704,11767296,454328,15974372,56940744]⟩,⟨[_rh,_rc,_ra,_rI,_rj,_r9,_rz,_rA,_rt,_rf,_rb,_rF,_rQ],[16,_ws,_wt,_wF,33309756,48092404,47069184,_w5,_wx,_wN,_wu,22077184,94138368]⟩,⟨[_rh,_rc,_ra,_rI,_rj,_r9,_rz,_r6,_rt,_rf,_rb,_rF,_rQ],[16,_ws,_wt,_wF,33309756,25881394,32261844,7403670,_wx,_wN,_wu,22077184,64523688]⟩,⟨[_rh,_rc,_ra,_rI,_rj,_r9,_rz,_rbq,_rt,_rf,_rb,_rF,_rQ],[8,104000,1797368,2775877,6783318,16642532,18598812,2467890,7836704,11767296,454328,11038592,37197624]⟩]
private theorem _H13:FQ.allOkW 0 _L13=true:=by decide +kernel
private theorem _c13 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L13 i).rs:=FQ.applyCW e 0 _L13 _H13 i
private abbrev _L14:List FQ.C:=[⟨[_rh,_rc,_ra,_rI,_rj,_r9,_rz,_r1,_rt,_rf,_rb,_rF,_rQ],[56,728000,12581576,16963249,94373136,146112404,164742144,_w5,54856928,82371072,3180296,92077484,329484288]⟩,⟨[_rh,_rc,_ra,_rI,_rj,_r9,_rz,_rbl,_rt,_rf,_rb,_rF,_rQ],[2,26000,449342,632272,3053169,4901000,_wD,_wR,_wK,_wv,113582,3500015,11767296]⟩,⟨[_rh,_rc,_ra,_rI,_rj,_r9,_rz,_rB,_rt,_rf,_rb,_rF,_rQ],[16,_ws,_wt,_wF,33309756,48092404,47069184,_w5,_wx,_wN,_wu,36884524,94138368]⟩,⟨[_rh,_rc,_ra,_ri,_rn,_rK,_rs,_rt,_rb,_ru,_rb2],[1,_wb,_wc,_we,_wr,_wk,_wp,_wf,_wd,_wa,_wf]⟩,⟨[_rn,_rK,_rE,_rbk,_ro,_r5],[16,1,16,4,12,32]⟩,⟨[_rn,_rK,_rE,_rbn,_ro,_r5],[16,1,4,4,12,8]⟩,⟨[_ri,_rn,_rK,_rE,_rbo,_rp,_ro,_r5],[4,16,1,20,8,4,16,40]⟩,⟨[_ri,_rn,_rK,_rE,_rbc,_rp,_ro,_r5],[4,16,1,12,8,4,16,24]⟩,⟨[_rA,_rc8],[1,1]⟩,⟨[_rh,_rc,_ra,_ri,_rn,_rs,_rK,_rt,_rb,_ru,_rb2],[1,_wb,_wc,_we,_wr,_wp,_wk,_wf,_wd,_wa,_wf]⟩,⟨[_rh,_rc,_ra,_ri,_rn,_rK,_rE,_rbq,_rt,_rf,_ro,_rb,_r5],[16,_ws,_wt,11038592,27712836,7441809,22680660,12496000,_wx,12496000,434188,_wu,45361320]⟩,⟨[_rh,_rc,_ra,_ri,_rn,_rK,_rE,_r1,_rt,_ro,_rb,_r5],[16,_ws,_wt,_wN,27712836,7441809,72664660,_wz,_wx,12930188,_wu,145329320]⟩,⟨[_rh,_rc,_ra,_ri,_rn,_rK,_rE,_rbl,_rt,_ro,_rb,_r5],[16,_ws,_wt,_wN,27712836,7441809,47672660,_wz,_wx,12930188,_wu,95345320]⟩,⟨[_rh,_rc,_ra,_ri,_re,_rK,_rE,_rB,_rt,_rb,_rb2,_r5],[16,_ws,_wt,_wN,9775164,_wF,_w7,_wz,_wx,_wu,24557812,20369320]⟩,⟨[_rP,_rc8,_rcq],[1,1,2]⟩,⟨[_rh,_rc,_ra,_ri,_rj,_rK,_rt,_rb,_ru,_rb2,_rA],[16,_ws,_wt,_wN,9775164,_wF,_wx,_wu,_wz,24557812,_w5]⟩,⟨[_ri,_rn,_rp,_rbr,_rb0],[1,1,1,1,2]⟩,⟨[_rh,_rc,_ra,_ri,_rn,_rs,_rK,_rb,_ru,_rcT],[1,_wb,_wc,_we,_wr,_wp,_wk,_wd,_wa,_wf]⟩,⟨[_rh,_rc,_ra,_ri,_rn,_rbG,_rbI,_rb,_ru,_rbi,_rcT],[12,156000,2696052,1978844,13156108,2096708,3918025,681492,18744000,44422020,11755056]⟩,⟨[_rh,_rc,_ra,_ri,_rj,_rbG,_rbb,_rb,_ru,_rbi,_rcT],[56,728000,12581576,94125147,43085496,16314679,3918025,3180296,87472000,50581760,54856928]⟩,⟨[_rh,_rc,_ra,_ri,_rj,_rbG,_rbu,_rb,_ru,_rbi,_rcT],[24,312000,5392104,35301888,20704084,8111441,783605,1362984,37488000,26155640,23510112]⟩,⟨[_ri,_rn,_rK,_rp,_rL,_rbi,_rbz],[8,8,1,8,8,20,16]⟩,⟨[_rh,_rc,_ra,_ri,_rbG,_rbb,_rd,_rf,_rb,_ru,(_t _v2 (_k 1)),_rbp],[8,104000,1797368,11459309,1788721,_wR,7836704,_wS,454328,12496000,7600264,5058176]⟩,⟨[_rh,_rc,_ra,_ri,_rbG,_rbu,_rd,_rf,_rb,_ru,(_t _v2 (_k 1)),_rbp],[16,_ws,_wt,16995682,_wF,_wR,_wx,6538910,_wu,_wz,18161996,13077820]⟩,⟨[_ri,_rK,_rbR,_rp,_rL,_rbi,_rcU,_rbV],[8,1,16,8,8,20,8,32]⟩,⟨[_rs,_rK,_rE,(_t _v14 (_k 2)),_rbi,_rcU],[8,1,8,16,12,8]⟩,⟨[_rj,_rcU],[1,1]⟩,⟨[_re,_rbG,_rP,_rL,_rbM,_rca],[14,3,5,8,10,13]⟩,⟨[_rh,_rc,_ra,_ri,_rs,_rd,_rb,_ru,_rcb,_rcU],[1,_wb,_wc,_we,_wp,_wf,_wd,_wa,_wy,_wr]⟩,⟨[_rh,_rc,_ra,_ri,_rn,_rd,_rs,_rb,_ru,_rbr,_rZ],[1,_wb,_wc,_we,_wr,_wf,4009822,_wd,_wa,_wS,_wi]⟩,⟨[_rh,_rc,_ra,_ri,_rd,_rbk,_rf,_rb,_ru,_rbr,_r2,_rZ],[3,39000,674013,3469203,2938764,_w6,943533,170373,4686000,8648642,1887066,20973071]⟩,⟨[_rn,_rbn,_rbr,_rZ],[3,1,4,4]⟩]
private theorem _H14:FQ.allOkW 0 _L14=true:=by decide +kernel
private theorem _c14 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L14 i).rs:=FQ.applyCW e 0 _L14 _H14 i
private abbrev _L15:List FQ.C:=[⟨[_rh,_rc,_ra,_ri,_re,_rd,_rbo,_rp,_rb,_ru,_rbr,_rZ],[4,_wA,_wB,7888559,746867,_wI,4009822,_w6,_wC,_wU,12121263,25290880]⟩,⟨[_rh,_rc,_ra,_ri,_rd,_rbc,_rf,_rb,_ru,_rbr,_r2,_rZ],[1,_wb,_wc,1156401,_wf,_w6,_wr,_wd,_wa,4219488,2633933,8327631]⟩,⟨[_rh,_rc,_ra,_ri,_rn,_rs,_rd,_rb,_ru,_rbr,_rZ],[1,_wb,_wc,_we,_wr,4009822,_wf,_wd,_wa,_wS,_wi]⟩,⟨[_rh,_rc,_ra,_ri,_rj,_rd,_rA,_rf,_rb,_ru,_r2,_rZ],[1,_wb,_wc,946735,2214577,_wf,_w6,524177,_wd,_wa,_wV,_wF]⟩,⟨[_rh,_rc,_ra,_rj,_rd,_r6,_rf,_rb,_rbr,_r2,_rZ,_rcb],[1,_wb,_wc,2718401,_wf,_wq,_we,_wd,953354,_wX,2546165,442911]⟩,⟨[_rh,_rc,_ra,_ri,_rK,_rd,_rbq,_rf,_rb,_rbr,_r2,_rZ],[4,_wA,_wB,1501604,442911,_wI,_wE,4382044,_wC,8439020,2516088,22680660]⟩,⟨[_rh,_rc,_ra,_rj,_rd,_r1,_rf,_rb,_ru,_rbr,_r2,_rZ],[3,39000,674013,7479025,2938764,_w6,4412736,170373,2681089,1169617,8825472,16963249]⟩,⟨[_rh,_rc,_ra,_rj,_rd,_rbl,_rf,_rb,_ru,_rbr,_r2,_rZ],[2,26000,449342,4317713,_wK,_w6,_wv,113582,1119089,2116352,_wD,12645440]⟩,⟨[_rh,_rc,_ra,_ri,_rj,_rbI,_rd,_rB,_rf,_rb,_r2,_rZ],[4,_wA,_wB,2015296,5315020,442911,_wI,_wU,2096708,_wC,4193416,_w7]⟩,⟨[_rh,_rc,_ra,_ri,_rj,_rbb,_rd,_rB,_rf,_rb,_r2,_rZ],[4,_wA,_wB,3491666,8267760,147637,_wI,_wU,2834893,_wC,5669786,16090140]⟩,⟨[_rh,_rc,_ra,_ri,_rj,_rbu,_rd,_rB,_rf,_rb,_r2,_rZ],[20,260000,4493420,12291035,44291540,442911,19591760,31240000,17127205,1135820,34254410,86356180]⟩,⟨[_ri,_rI,_rn,_rr,_rbc,_rp,_ro],[10,1,10,48,20,10,22]⟩,⟨[_rh,_rc,_ra,_ri,_rj,_rr,_rbI,_rd,_rA,_rb,_ru],[1,_wb,_wc,_wT,317761,_wV,_wY,_wf,_wZ,_wd,_wa]⟩,⟨[_rh,_rc,_ra,_ri,_rj,_rr,_rbb,_rd,_rA,_rb,_ru],[13,169000,_w2,30502752,13614973,51564922,_wm,_w3,_wi,738283,20306000]⟩,⟨[_rh,_rc,_ra,_ri,_rj,_rr,_rbu,_rd,_rA,_rb,_ru],[5,65000,_wO,_wL,11072885,43178090,_wy,_wP,_wi,_wQ,7810000]⟩,⟨[_rh,_rc,_ra,_rk,_ri,_rI,_rj,_rd,_r6,_rt,_rf,_rb,_rl],[1,_wb,_wc,_wM,_w0,_ww,2028489,354788,_wq,624800,_wq,_wd,2036932]⟩,⟨[_rh,_rc,_ra,_ri,_rj,_rbG,_rr,_rd,_rbq,_rt,_rf,_rb],[1,_wb,_wc,_w0,868197,394236,2268066,429152,_wq,550436,_wq,_wd]⟩,⟨[_rh,_rc,_ra,_ri,_rj,_rbG,_rr,_rbI,_rd,_r1,_rb],[3,39000,674013,1616080,5676643,14944,21799398,699164,2938764,4686000,170373]⟩,⟨[_rh,_rc,_ra,_ri,_rj,_rr,_rbb,_rd,_r1,_rb,_ru],[13,169000,_w2,30502752,19937693,76855802,_wm,_w3,_wi,738283,_w8]⟩,⟨[_rh,_rc,_ra,_ri,_rj,_rr,_rbu,_rd,_r1,_rb,_ru],[5,65000,_wO,_wL,17395605,68468970,_wy,_wP,_wi,_wQ,1487280]⟩,⟨[_rh,_rc,_ra,_ri,_rI,_re,_rr,_rd,_rbl,_rb],[1,_wb,_wc,_we,_wk,_w1,4767266,_wf,_wa,_wd]⟩,⟨[_rh,_rc,_ra,_ri,_rj,_rr,_rbI,_rd,_rB,_rt,_rb],[1,_wb,_wc,518768,295345,_wM,_ww,964644,_wa,14944,_wd]⟩,⟨[_rh,_rc,_ra,_ri,_rj,_rr,_rbb,_rd,_rt,_rb,_ru],[1,_wb,_wc,2419320,633897,3577442,_wk,663452,_wk,_wd,_wa]⟩,⟨[_rh,_rc,_ra,_ri,_rj,_rr,_rbu,_rd,_rt,_rb,_ru],[1,_wb,_wc,_we,1266169,_wH,_wk,31180,948408,_wd,_wa]⟩,⟨[_rh,_rc,_ra,_ri,_rI,_rn,_r9,_rt,_rp,_rb,_ru,_rc9],[4,_wA,_wB,6624015,_wy,517677,3177985,_wI,_wR,_wC,_wU,_wp]⟩,⟨[_rh,_rc,_ra,_ri,_rI,_rn,_r9,_rs,_rt,_rb,_ru],[1,_wb,_wc,_we,_wk,_wr,_wf,_wp,_wf,_wd,_wa]⟩,⟨[_rI,_rn,_rE,_rbk,_ro,_r5],[1,16,16,4,12,32]⟩,⟨[_rI,_rn,_rE,_rbn,_ro,_r5],[1,16,4,4,12,8]⟩,⟨[_rbo,_rc4],[1,1]⟩,⟨[_ri,_rI,_rn,_rE,_rbc,_rp,_ro,_r5],[4,1,16,12,8,4,16,24]⟩,⟨[_rh,_rc,_ra,_ri,_rI,_rn,_r9,_rt,_rb,_ru,_rbj],[4,_wA,_wB,_wD,_w6,1258044,9841288,_wI,_wC,_wU,_w5]⟩,⟨[_rh,_rc,_ra,_ri,_rn,_rs,_rd,_ro,_rb,_ru,_rbm],[1,_wb,_wc,_we,_wr,4009822,_wf,_wS,_wd,_wa,_wi]⟩]
private theorem _H15:FQ.allOkW 0 _L15=true:=by decide +kernel
private theorem _c15 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L15 i).rs:=FQ.applyCW e 0 _L15 _H15 i
private abbrev _L16:List FQ.C:=[⟨[_rh,_rc,_ra,_ri,_rI,_rj,_r6,_rt,_rf,_ro,_rb,_rbm],[4,_wA,_wB,2759648,442911,8113956,_wE,_wI,_wE,2654712,_wC,_w7]⟩,⟨[_rh,_rc,_ra,_ri,_rI,_rn,_rE,_rbq,_rt,_rf,_ro,_rb,_r5],[16,_ws,_wt,11038592,7441809,27712836,22680660,12496000,_wx,12496000,434188,_wu,45361320]⟩,⟨[_rh,_rc,_ra,_ri,_rI,_rn,_rE,_r1,_rt,_ro,_rb,_r5],[16,_ws,_wt,_wN,7441809,27712836,72664660,_wz,_wx,12930188,_wu,145329320]⟩,⟨[_rh,_rc,_ra,_ri,_rI,_rn,_rE,_rbl,_rt,_ro,_rb,_r5],[16,_ws,_wt,_wN,7441809,27712836,47672660,_wz,_wx,12930188,_wu,95345320]⟩,⟨[_rh,_rc,_ra,_ri,_rI,_re,_r9,_rE,_rB,_rt,_rb,_r5],[16,_ws,_wt,_wN,_wF,9775164,24557812,_w7,_wz,_wx,_wu,20369320]⟩,⟨[_rh,_rc,_ra,_ri,_rI,_rn,_rs,_r9,_rt,_rb,_ru],[1,_wb,_wc,_we,_wk,_wr,_wp,_wf,_wf,_wd,_wa]⟩,⟨[_rh,_rc,_ra,_ri,_rj,_r9,_rt,_rf,_rb,_ru,_rc4,_rA],[4,_wA,_wB,1565839,19715027,23410689,_wI,_wF,_wC,_wU,_wH,25290880]⟩,⟨[_rh,_rc,_ra,_ri,_rI,_rn,_rbv,_rt,_rp,_rb,_ru,_rc9],[16,_ws,_wt,13784120,1880191,2070708,3177985,_wx,2961468,_wu,_wz,5922936]⟩,⟨[_rh,_rc,_ra,_ri,_rI,_rn,_rE,_rs,_rt,_rb,_ru,_r5],[3,39000,674013,4412736,1193305,5841473,_wP,12278906,2938764,170373,4686000,9795880]⟩,⟨[_rh,_rc,_ra,_rI,_rn,_rbv,_rE,_rd,_r6,_rf,_rb,_r5,_rbj],[4,_wA,_wB,2086177,1218756,_w0,9332712,_wI,_wE,_wE,_wC,18665424,27146188]⟩,⟨[_rh,_rc,_ra,_ri,_re,_rbv,_rE,_rd,_rB,_rt,_rb,_r5],[16,_ws,_wt,6263356,9775164,_wF,_w7,7286576,_wz,8386832,_wu,20369320]⟩,⟨[_rh,_rc,_ra,_ri,_rI,_rn,_rs,_rbv,_rt,_rb,_ru],[1,_wb,_wc,491324,71239,_wr,_wp,244897,_wf,_wd,_wa]⟩,⟨[_rh,_rc,_ra,_ri,_rj,_rt,_rf,_rb,_ru,_rc4,_rA,_rb2],[4,_wA,_wB,1565839,19715027,_wI,_wF,_wC,_wU,_wH,25290880,23410689]⟩,⟨[_rh,_rc,_ra,_ri,_rj,_rbv,(_l (_k 0) (_s _v0 (_k 2))),_rd,_rb,_ru,_rA],[1,_wb,_wc,_wT,1266169,_wY,_wV,_wf,_wd,_wa,_wZ]⟩,⟨[_rh,_rc,_ra,_ri,_rn,_rbv,(_l (_k 0) (_s (_k 0) _v0)),_rd,_rb,_ru,_rbr],[1,_wb,_wc,206368,_wr,_wk,_wp,_wf,_wd,_wa,_wy]⟩,⟨[_rh,_rc,_ra,_rj,_rbv,(_l (_k 0) (_s (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0)) (_k 5))),_rd,_rf,_rb,_ru,_rA,_r2],[32,416000,7189472,34200516,8104749,530869,31346816,14650188,1817312,49984000,29614680,29300376]⟩,⟨[_rh,_rc,_ra,_rn,_rbv,_rda,_rd,_rp,_rb,_ru,_rbr,(_t (_s (_a _v5 (_m 4 _v0)) _v2) (_k 2))],[16,_ws,_wt,2070708,6624015,1565839,_wx,2961468,_wu,_wz,29457528,5922936]⟩,⟨[_rh,_rc,_ra,_rj,_rbv,_rK,_rd,_rf,_rb,_ru,(_t _v0 (_k 1)),_r2],[1,_wb,_wc,420945,183864,132272,_wf,735456,_wd,_wa,_wp,_we]⟩,⟨[_rh,_rc,_ra,_rj,_rbv,_rda,_rd,_rb,_ru,_rbt,_rA],[1,_wb,_wc,2137009,367728,174168,_wf,_wd,_wa,2441698,2451520]⟩,⟨[_rh,_rc,_ra,_rj,_rbv,(_l (_k 0) (_s _v4 (_k 1))),_rK,_rd,_rb,_ru,_rA],[16,_ws,_wt,9775164,2221101,14650188,2096708,_wx,_wu,_wz,_w5]⟩,⟨[_rh,_rc,_ra,_ri,_rj,_rbv,_rr,_rd,_rb,_ru,_rA],[1,_wb,_wc,_wT,1266169,_wY,_wV,_wf,_wd,_wa,_wZ]⟩]
private theorem _H16:FQ.allOkW 0 _L16=true:=by decide +kernel
private theorem _c16 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L16 i).rs:=FQ.applyCW e 0 _L16 _H16 i
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60

private theorem _bfZ0 (x : ℤ) : 0 ≤ x - x ∧ 0 ≤ -(x - x) := by omega
private theorem _bfF0 (a ρ τ : ℤ) : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ ∧ 0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
private theorem _bfF1 (a y ρ τ : ℤ) : 0 ≤ (a+y+ρ-2*τ)-a-y-ρ+2*τ ∧ 0 ≤ -((a+y+ρ-2*τ)-a-y-ρ+2*τ) := by omega
private theorem _bfF2 (a ρ τ : ℤ) : 0 ≤ (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ) ∧ 0 ≤ -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)) := by omega
private theorem _bfF3 (a : ℤ) : 0 ≤ (a%2)-a+2*(a/2) ∧ 0 ≤ -((a%2)-a+2*(a/2)) := by omega
private theorem _bfF4 (a : ℤ) : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
private theorem _bfF5 {a : ℤ} (h : 0 ≤ a) : 0 ≤ a-(a%2) := by omega
private theorem _bfDiv2 (x : ℤ) : 0 ≤ x-2*(x/2) ∧ 0 ≤ 1-x+2*(x/2) := by omega
private theorem _bfDvd2 {x : ℤ} (h : (2:ℤ) ∣ x) : 0 ≤ x-2*(x/2) ∧ 0 ≤ -(x-2*(x/2)) := by omega
private theorem _bfDvd2' {x : ℤ} (h : (2:ℤ) ∣ x) : 0 ≤ x-2*(x/2) ∧ 0 ≤ 2*(x/2)-x := by omega
private theorem _bfDiv4 (x : ℤ) : 0 ≤ (x/2)-2*(x/4) ∧ 0 ≤ 1-(x/2)+2*(x/4) := by omega
private theorem _bfEq0 {x y : ℤ} (h : x = y) : 0 ≤ x-y ∧ 0 ≤ -(x-y) := by omega
private theorem _bfEq0' {a H y t : ℤ} (h : 2*t = a+H+y) : 0 ≤ 2*t-a-H-y ∧ 0 ≤ a+H+y-2*t := by omega
private theorem _bfQ10 (τ : ℤ) : 0 ≤ (ucQ76 1 τ) := by unfold ucQ76 ucQ; split_ifs <;> omega
private theorem _bfQ11 (τ : ℤ) : 0 ≤ (ucQ76 1 τ)-τ+1 := by unfold ucQ76 ucQ; split_ifs <;> omega
private theorem _bfQ12 {τ : ℤ} (h : 0 ≤ τ) : 0 ≤ 1-τ ∨ 0 ≤ τ-3 ∨ 0 ≤ (ucQ76 1 τ)-τ := by unfold ucQ76 ucQ; split_ifs <;> omega
private theorem _bfQ20 (τ : ℤ) : 0 ≤ (ucQ76 2 τ) := by unfold ucQ76 ucQ; split_ifs <;> omega
private theorem _bfQ21 (τ : ℤ) : 0 ≤ (ucQ76 2 τ)-τ+2 := by unfold ucQ76 ucQ; split_ifs <;> omega
private theorem _bfQ23 (τ : ℤ) : 0 ≤ 3-τ ∨ 0 ≤ τ-5 ∨ 0 ≤ (ucQ76 2 τ)-τ := by unfold ucQ76 ucQ; split_ifs <;> omega
private theorem _bfQ27 (τ : ℤ) : 0 ≤ 7-τ ∨ 0 ≤ τ-9 ∨ 0 ≤ (ucQ76 2 τ)-τ := by unfold ucQ76 ucQ; split_ifs <;> omega

def rateTwoDeepTrade76 : Rate:=⟨6226243,2964490,3936928,933588,76791,348376,244671⟩
private theorem uDJWTrade76 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2 ≤ j) :
 0  ≤  217832*((8*a+20*ρ-8*τ))+2257344*(H)-255312*(y)-2257169*(τ)+2906816*((ucQ76 2 τ))+76791*(i)+244671*(m)-933588*((a%2))+2964490:=by
 let _E:List Int:=[τ,a,y,ρ,H,t,a % 2,ucQ76 2 τ,m,i,0,τ / 2,t / 2,a / 2,(a + y + ρ - 2 * τ) / 2,0,0,0,0,0,0,0,(a + y + ρ - 2 * τ + t) / 2,(a + y + ρ - 2 * τ + t) / 4]
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have ze:=info.floor.firstEven (by omega)
 unfold zz at ze
 have te:=info.floor.secondEven lev
 have f0 := _bfF0 a ρ τ
 have f1 := _bfF1 a y ρ τ
 have f2 := _bfF2 a ρ τ
 have f3 := _bfF3 a
 have f4 := _bfF4 a
 have f5 := _bfF5 ha
 have f6 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ -(2*t-a-H-y) := by clear * - tt0;omega
 have f7 : 0 ≤ a := ha
 have f8 : 0 ≤ τ := ht
 have f9 : 0 ≤ i := hn
 have f10 : 0 ≤ m := mn
 have f11 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ -(τ-2*(τ/2)) := by clear * - dv;omega
 have f13 : 0 ≤ H+1 := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ)+8 := by clear * - d;omega
 have f15 := _bfQ20 τ
 have f16 := _bfQ21 τ
 have f17 := _bfQ23 τ
 have f18 := _bfQ27 τ
 have f19 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+12 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+11 ∨ 0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+15 := by clear * - hp;omega
 have f22 : 0 ≤ τ-1 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a+11 := by clear * - pol;omega
 have f26 : 0 ≤ (8*a+20*ρ-8*τ)+7 ∨ 0 ≤ H-a-1 ∧ 0 ≤ τ-1 := by clear * - d pos;omega
 have f31 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * - ze;omega
 have f32 : 0 ≤ t-2*(t/2) ∧ 0 ≤ -(t-2*(t/2)) := by clear * - te;omega
 have f33 : 0 ≤ ((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2) ∧ 0 ≤ 1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2) := by clear * -; omega
 have f34 := _bfZ0 ((a+y+ρ-2*τ+t)/2)
 have f35 := _bfDiv4 (a+y+ρ-2*τ+t)
 have f38 := _bfZ0 (4*a+3*y+4*ρ+1)
 have f39 := _bfZ0 (t+4*τ-y)
 have f40 := _bfZ0 (t+4*τ-y+(a+y+ρ-2*τ))
 have f42 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ)+t ∨ 0 ≤ 2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.2
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f43 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ ((a+y+ρ-2*τ+t)/2) ∨ 0 ≤ 2*((a+y+ρ-2*τ+t)/4)-((a+y+ρ-2*τ+t)/2) := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).shifted lev |>.1
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f97 : 0 ≤ 1-τ ∨ 0 ≤ τ-3 ∨ 0 ≤ 1-t ∨ 0 ≤ t-3 ∨ 0 ≤ 3-a-y ∨ 0 ≤ a+y-5 ∨ 0 ≤ ρ-1 ∨ 0 ≤ -ρ-1 ∨ 0 ≤ -y-1 ∨ 0 ≤ y-2 := by have q0:=info.jet74 lev; clear * - q0; by_contra! bad; apply q0 <;> omega
 have f98 := _bfQ20 τ
 have f110 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ 2*(τ/2)-τ := by clear * - dv; omega
 have f111 := _bfEq0' s.intt
 have f112 : 0 ≤ τ := by exact s.ht
 have f113 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear * - xx;omega
 have f114 : 0 ≤ t-2*(t/2) ∧ 0 ≤ 2*(t/2)-t := by have xx:=info.floor.secondEven lev;clear * - xx;omega
 have f104 := _bfQ23 τ
 have f108 := _bfQ27 τ
 by_contra! bad64
 have bad : 0 ≤ -1-(217832*((8*a+20*ρ-8*τ))+2257344*(H)-255312*(y)-2257169*(τ)+2906816*((ucQ76 2 τ))+76791*(i)+244671*(m)-933588*((a%2))+2964490) := by clear * - bad64;omega
 obtain hh0|hh0:=lt_or_ge t 0
 ·exact _c0 _E 0 f13 f19.1 f6.1 f7 hh0
 ·obtain f20|f20:=f20
  ·obtain f26|f26:=f26
   ·obtain hh3|hh3:=lt_or_ge ρ 0
    ·obtain hh4|hh4:=lt_or_ge a 2
     ·exact _c0 _E 1 f26 f8 hh3 hh4
     ·obtain hh5|hh5:=lt_or_ge t 1
      ·exact _c0 _E 2 f13 f19.1 f6.1 hh4 hh5
      ·obtain hh6|hh6:=lt_or_ge (t/2) 1
       ·exact _c0 _E 3 f32.2 hh5 hh6
       ·obtain f22|f22:=f22
        ·exact _c0 _E 4 f20.1 f22
        ·obtain hh8|hh8:=lt_or_ge ((a+y+ρ-2*τ+t)/2) 2
         ·exact _c0 _E 5 bad f10 f15 f19.1 f20.1 f26 f32.1 f33.2 f4.2 f6.2 f9 hh6 hh8
         ·obtain hh9|hh9:=lt_or_ge ((a+y+ρ-2*τ+t)/4) 1
          ·exact _c0 _E 6 f35.2 hh8 hh9
          ·obtain hh10|hh10:=lt_or_ge (a/2) 2
           ·exact _c0 _E 7 bad f10 f15 f20.1 f20.2 f26 f3.1 f32.1 f4.2 f6.2 f9 hh10 hh6
           ·obtain hh11|hh11:=lt_or_ge a 5
            ·exact _c0 _E 8 bad f10 f15 f20.1 f20.2 f26 f3.2 f32.1 f6.2 f9 hh10 hh11 hh6
            ·obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ)/2) 2
             ·exact _c0 _E 9 f19.1 f20.1 f26 f31.2 hh11 hh12
             ·obtain hh13|hh13:=lt_or_ge ρ (-2)
              ·obtain hh14|hh14:=lt_or_ge (a/2) 4
               ·obtain hh15|hh15:=lt_or_ge (t/2) 2
                ·exact _c0 _E 10 f13 f31.1 f32.2 f6.1 f8 hh12 hh13 hh15
                ·exact _c0 _E 11 bad f10 f15 f20.2 f3.1 f31.1 f32.1 f4.2 f6.2 f8 f9 hh12 hh14 hh15
               ·obtain hh15|hh15:=lt_or_ge t 4
                ·exact _c0 _E 12 f13 f19.1 f3.2 f4.1 f6.1 hh14 hh15
                ·obtain hh16|hh16:=lt_or_ge ((a+y+ρ-2*τ+t)/4) 2
                 ·exact _c0 _E 13 bad f10 f15 f19.1 f20.1 f26 f3.2 f33.2 f35.2 f6.2 f9 hh14 hh15 hh16
                 ·obtain hh17|hh17:=lt_or_ge (2*a+5*ρ-2*τ) 0
                  ·exact _c0 _E 14 bad f10 f15 f20.1 f20.2 f22 f3.2 f6.2 f9 hh14 hh15 hh17
                  ·obtain hh18|hh18:=lt_or_ge (t/2) 3
                   ·obtain hh19|hh19:=lt_or_ge ρ (-3)
                    ·exact _c0 _E 15 f13 f19.1 f26 f32.2 f6.1 f8 hh18 hh19
                    ·exact _c0 _E 16 bad f10 f13 f15 f20.1 f20.2 f3.2 f4.1 f9 hh14 hh19
                   ·exact _c0 _E 17 bad f10 f13 f15 f20.1 f20.2 f22 f32.1 f4.2 f6.2 f9 hh18
              ·exact _c0 _E 18 bad f10 f13 f15 f20.1 f20.2 f31.1 f4.2 f9 hh12 hh13
    ·exact _c0 _E 19 bad f10 f13 f15 f20.1 f20.2 f5 f7 f9 hh3
   ·exact _c0 _E 4 f20.1 f26.2
  ·obtain f26|f26:=f26
   ·obtain hh3|hh3:=lt_or_ge (τ/2) 1
    ·exact _c0 _E 20 f11.2 f20.1 hh3
    ·obtain hh4|hh4:=lt_or_ge ρ 1
     ·obtain f21|f21|f21|f21:=f21
      ·exact _c0 _E 21 f20.1 f21
      ·obtain hh6|hh6:=lt_or_ge (t/2) 1
       ·exact _c0 _E 22 f11.1 f13 f20.2 f26 f32.2 f6.1 hh3 hh4 hh6
       ·obtain hh7|hh7:=lt_or_ge (2*a+5*ρ-2*τ) (-1)
        ·exact _c0 _E 23 f26 hh7
        ·obtain hh8|hh8:=lt_or_ge a 2
         ·exact _c0 _E 24 f11.1 f26 hh3 hh4 hh8
         ·obtain hh9|hh9:=lt_or_ge (a/2) 1
          ·exact _c0 _E 25 f3.1 f4.2 hh8 hh9
          ·obtain hh10|hh10:=lt_or_ge (2*a+5*ρ-2*τ) 0
           ·obtain hh11|hh11:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
            ·obtain hh12|hh12:=lt_or_ge τ 3
             ·exact _c0 _E 26 f20.2 f26 f31.2 hh11 hh12 hh8
             ·obtain hh13|hh13:=lt_or_ge (τ/2) 2
              ·exact _c0 _E 27 f11.2 hh12 hh13
              ·exact _c0 _E 28 bad f10 f11.1 f16 f20.2 f21 f31.2 f4.2 f9 hh11 hh13 hh4
            ·exact _c0 _E 29 bad f10 f11.1 f15 f19.2 f21 f31.1 f4.2 f9 hh10 hh11 hh3
           ·obtain f97|f97|f97|f97|f97|f97|f97|f97|f97|f97:=f97
            ·exact _c0 _E 30 f11.1 f97 hh3
            ·obtain hh12|hh12:=lt_or_ge (τ/2) 2
             ·exact _c0 _E 31 f11.2 f97 hh12
             ·obtain f17|f17|f17:=f17
              ·exact _c1 _E 0 f11.1 f17 hh12
              ·exact _c1 _E 1 bad f10 f13 f16 f17 f19.2 f21 f4.2 f9 hh4
              ·exact _c1 _E 2 bad f10 f11.1 f13 f17 f19.2 f26 f4.2 f9 hh12
            ·exact _c1 _E 3 f32.1 f97 hh6
            ·obtain hh12|hh12:=lt_or_ge (t/2) 2
             ·exact _c1 _E 4 f32.2 f97 hh12
             ·exact _c1 _E 5 bad f10 f13 f15 f16 f19.2 f21 f32.1 f4.2 f6.2 f9 hh12
            ·exact _c1 _E 6 bad f10 f15 f16 f20.2 f3.2 f32.1 f6.2 f9 f97 hh10 hh6 hh9
            ·obtain hh12|hh12:=lt_or_ge (a/2) 2
             ·exact _c1 _E 7 f19.2 f3.1 f4.2 f97 hh12
             ·obtain hh13|hh13:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
              ·obtain hh14|hh14:=lt_or_ge (t+4*τ-y) 11
               ·exact _c1 _E 8 f20.2 f21 f3.2 f31.2 f4.1 f6.1 hh12 hh13 hh14
               ·obtain hh15|hh15:=lt_or_ge H 1
                ·obtain hh16|hh16:=lt_or_ge t 3
                 ·obtain hh17|hh17:=lt_or_ge τ 3
                  ·exact _c1 _E 9 f20.2 f21 f3.2 f31.2 f4.1 hh12 hh13 hh15 hh17
                  ·obtain hh18|hh18:=lt_or_ge (τ/2) 2
                   ·exact _c0 _E 27 f11.2 hh17 hh18
                   ·exact _c1 _E 10 f11.1 f20.2 f21 f6.1 hh16 hh18 hh4
                 ·obtain hh17|hh17:=lt_or_ge ρ 0
                  ·exact _c1 _E 11 f20.2 f21 f31.2 hh13 hh15 hh17
                  ·obtain f17|f17|f17:=f17
                   ·exact _c1 _E 12 bad f10 f13 f16 f17 f19.2 f4.2 f6.2 f9 hh16 hh17
                   ·exact _c1 _E 1 bad f10 f13 f16 f17 f19.2 f21 f4.2 f9 hh4
                   ·exact _c1 _E 13 bad f10 f13 f17 f19.2 f26 f3.2 f4.2 f9 hh12 hh17
                ·exact _c1 _E 14 bad f10 f15 f16 f19.2 f21 f3.2 f4.2 f9 hh12 hh15
              ·obtain hh14|hh14:=lt_or_ge t 3
               ·exact _c1 _E 15 bad f10 f11.1 f13 f15 f19.2 f31.1 f4.2 f6.1 f9 hh13 hh14 hh3
               ·obtain hh15|hh15:=lt_or_ge (t/2) 2
                ·exact _c1 _E 16 f32.2 hh14 hh15
                ·exact _c1 _E 5 bad f10 f13 f15 f16 f19.2 f21 f32.1 f4.2 f6.2 f9 hh15
            ·exact _c1 _E 17 f97 hh4
            ·obtain hh12|hh12:=lt_or_ge t 4
             ·exact _c1 _E 18 f11.1 f20.2 f21 f6.1 f97 hh12 hh3
             ·exact _c1 _E 19 bad f10 f13 f15 f16 f19.2 f21 f4.2 f6.2 f9 hh12
            ·exact _c1 _E 20 f19.1 f97
            ·exact _c1 _E 21 f19.2 f97
      ·obtain hh6|hh6:=lt_or_ge t 3
       ·exact _c1 _E 22 f11.1 f13 f20.2 f21 f6.1 hh3 hh4 hh6
       ·exact _c1 _E 23 bad f10 f11.1 f13 f15 f19.2 f21 f4.2 f6.2 f9 hh3 hh6
      ·exact _c1 _E 24 bad f10 f11.1 f13 f15 f19.2 f21 f4.2 f9 hh3 hh4
     ·obtain hh5|hh5:=lt_or_ge ((a+y+ρ-2*τ+t)/4) 0
      ·obtain f43|f43|f43|f43|f43|f43|f43|f43:=f43
       ·exact _c0 _E 21 f20.1 f43
       ·exact _c1 _E 25 f43 hh0
       ·exact _c1 _E 26 f11.1 f43 f7 hh3 hh4
       ·exact _c1 _E 27 f20.2 f43 f7 hh4
       ·exact _c1 _E 28 f11.1 f19.2 f43 hh0 hh3
       ·exact _c1 _E 29 f11.1 f43 f7 hh0 hh3 hh4
       ·exact _c1 _E 30 f35.2 f43 hh5
       ·obtain f42|f42|f42|f42|f42|f42|f42|f42:=f42
        ·exact _c0 _E 21 f20.1 f42
        ·exact _c1 _E 25 f42 hh0
        ·exact _c1 _E 31 f20.1 f42 f7 hh4
        ·exact _c1 _E 27 f20.2 f42 f7 hh4
        ·exact _c2 _E 0 f20.1 f33.2 f42 f43 f7 hh0 hh4 hh5
        ·exact _c2 _E 1 f20.1 f42 f7 hh0 hh4
        ·exact _c2 _E 2 f33.2 f42 f43 hh5
        ·obtain hh8|hh8:=lt_or_ge (τ/2) 2
         ·exact _c2 _E 3 f11.2 f20.2 f42 f43 f7 hh0 hh4 hh5 hh8
         ·obtain f17|f17|f17:=f17
          ·exact _c1 _E 0 f11.1 f17 hh8
          ·obtain hh10|hh10:=lt_or_ge (τ/2) 3
           ·exact _c2 _E 4 f11.2 f17 hh10
           ·obtain hh11|hh11:=lt_or_ge ((a+y+ρ-2*τ)/2) (-4)
            ·obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ+t)/4) (-2)
             ·obtain f18|f18|f18:=f18
              ·exact _c2 _E 5 f18 f20.2 f26 f42 f43 f7 hh0 hh12
              ·obtain hh14|hh14:=lt_or_ge (τ/2) 5
               ·exact _c2 _E 6 f11.2 f18 hh14
               ·obtain hh15|hh15:=lt_or_ge ρ 4
                ·obtain f21|f21|f21|f21:=f21
                 ·exact _c0 _E 21 f20.1 f21
                 ·exact _c2 _E 7 bad f10 f11.1 f13 f16 f19.2 f21 f4.2 f9 hh14 hh15
                 ·exact _c2 _E 8 bad f10 f11.1 f13 f16 f19.2 f21 f4.2 f9 hh14 hh15
                 ·exact _c2 _E 9 bad f10 f11.1 f13 f16 f19.2 f21 f4.2 f9 hh14 hh15
                ·obtain f21|f21|f21|f21:=f21
                 ·exact _c0 _E 21 f20.1 f21
                 ·exact _c2 _E 10 bad f10 f13 f16 f19.2 f21 f26 f5 f9 hh15
                 ·exact _c2 _E 11 bad f10 f13 f16 f19.2 f21 f26 f5 f9 hh15
                 ·exact _c2 _E 12 bad f10 f13 f16 f19.2 f21 f26 f5 f9 hh15
              ·exact _c2 _E 13 bad f10 f11.1 f13 f18 f19.2 f26 f4.2 f9 hh10
             ·obtain f18|f18|f18:=f18
              ·exact _c2 _E 14 bad f10 f16 f18 f20.2 f26 f31.2 f33.1 f35.1 f4.2 f6.2 f9 hh11 hh12
              ·obtain f21|f21|f21|f21:=f21
               ·exact _c0 _E 21 f20.1 f21
               ·exact _c2 _E 15 bad f10 f13 f16 f18 f19.2 f21 f33.1 f35.1 f4.2 f6.2 f9 hh12
               ·exact _c2 _E 16 bad f10 f13 f16 f18 f19.2 f21 f4.2 f7 f9
               ·exact _c2 _E 17 bad f10 f13 f16 f18 f19.2 f21 f33.1 f35.1 f4.2 f6.2 f9 hh12
              ·exact _c2 _E 13 bad f10 f11.1 f13 f18 f19.2 f26 f4.2 f9 hh10
            ·obtain hh12|hh12:=lt_or_ge t 1
             ·exact _c2 _E 18 bad f10 f11.1 f13 f16 f19.2 f31.1 f4.2 f6.1 f9 hh10 hh11 hh12
             ·obtain hh13|hh13:=lt_or_ge (t/2) 1
              ·exact _c0 _E 3 f32.2 hh12 hh13
              ·obtain f21|f21|f21|f21:=f21
               ·exact _c0 _E 21 f20.1 f21
               ·obtain hh15|hh15:=lt_or_ge ((a+y+ρ-2*τ)/2) (-3)
                ·exact _c2 _E 19 bad f10 f13 f16 f19.2 f21 f31.2 f32.1 f4.2 f6.2 f9 hh13 hh15
                ·obtain hh16|hh16:=lt_or_ge (a/2) 2
                 ·exact _c2 _E 20 bad f10 f11.1 f13 f16 f19.2 f3.1 f31.1 f4.2 f9 hh10 hh15 hh16
                 ·exact _c2 _E 21 bad f10 f11.1 f13 f16 f19.2 f21 f3.2 f9 hh10 hh16 hh4
               ·exact _c2 _E 22 bad f10 f11.1 f13 f16 f19.2 f21 f32.1 f4.2 f6.2 f9 hh10 hh13
               ·exact _c2 _E 23 bad f10 f11.1 f13 f16 f19.2 f21 f32.1 f4.2 f6.2 f9 hh10 hh13
          ·exact _c2 _E 24 bad f10 f13 f17 f19.2 f26 f4.2 f5 f9 hh4
      ·obtain hh6|hh6:=lt_or_ge t 1
       ·exact _c2 _E 25 bad f10 f11.1 f13 f15 f19.2 f33.1 f35.1 f4.2 f6.1 f9 hh3 hh5 hh6
       ·obtain hh7|hh7:=lt_or_ge (t/2) 1
        ·exact _c0 _E 3 f32.2 hh6 hh7
        ·exact _c2 _E 26 bad f10 f13 f16 f19.2 f32.1 f33.1 f35.1 f4.2 f6.2 f9 hh4 hh5 hh7
   ·obtain hh3|hh3:=lt_or_ge (t/2) 1
    ·exact _c2 _E 27 f20.2 f26.1 f32.2 f6.1 f7 hh3
    ·exact _c2 _E 28 bad f10 f14 f15 f16 f19.2 f26.1 f32.1 f4.2 f6.2 f9 hh3

private theorem uDJXTrade76 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2 ≤ j) :
 0  ≤  217832*((8*a+20*ρ-8*τ))+2257344*(H)-255312*(y)-2257169*(τ)+2906816*((ucQ76 2 τ))+76791*(i)+244671*(m)-933588*((a%2))-348376*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0:=by
 let _E:List Int:=[τ,a,y,ρ,H,t,a % 2,0,0,0,0,τ / 2,t / 2,a / 2]
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl
 have hp:=s.umi
 have te:=info.floor.secondEven lev
 have f0 := _bfF0 a ρ τ
 have f2 := _bfF2 a ρ τ
 have f3 := _bfF3 a
 have f4 := _bfF4 a
 have f5 := _bfF5 ha
 have f6 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ -(2*t-a-H-y) := by clear * - tt0;omega
 have f7 : 0 ≤ a := ha
 have f9 : 0 ≤ i := hn
 have f10 : 0 ≤ m := mn
 have f13 : 0 ≤ H := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ) := by clear * - d;omega
 have f15 := _bfQ20 τ
 have f16 := _bfQ21 τ
 have f17 := _bfQ23 τ
 have f19 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+(-4) ∨ 0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+3 ∨ 0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+5 := by clear * - hp;omega
 have f22 : 0 ≤ τ-1 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a+0 := by clear * - pol;omega
 have f26 : 0 ≤ -a ∧ 0 ≤ -(if (1:ℤ) ≤ a then (1:ℤ) else 0) ∨ 0 ≤ a-1 ∧ 0 ≤ (if (1:ℤ) ≤ a then (1:ℤ) else 0)-1 ∧ 0 ≤ 1-(if (1:ℤ) ≤ a then (1:ℤ) else 0) := by split_ifs <;> omega
 have f27 : 0 ≤ 1-(if (1:ℤ) ≤ a then (1:ℤ) else 0) := by split_ifs <;> omega
 have f36 : 0 ≤ t-2*(t/2) ∧ 0 ≤ -(t-2*(t/2)) := by clear * - te;omega
 have f97 : 0 ≤ 1-τ ∨ 0 ≤ τ-3 ∨ 0 ≤ 1-t ∨ 0 ≤ t-3 ∨ 0 ≤ 3-a-y ∨ 0 ≤ a+y-5 ∨ 0 ≤ ρ-1 ∨ 0 ≤ -ρ-1 ∨ 0 ≤ -y-1 ∨ 0 ≤ y-2 := by have q0:=info.jet74 lev; clear * - q0; by_contra! bad; apply q0 <;> omega
 have f98 := _bfQ20 τ
 have f110 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ 2*(τ/2)-τ := by clear * - dv; omega
 have f111 := _bfEq0' s.intt
 have f112 : 0 ≤ τ := by exact s.ht
 have f113 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear * - xx;omega
 have f114 : 0 ≤ t-2*(t/2) ∧ 0 ≤ 2*(t/2)-t := by have xx:=info.floor.secondEven lev;clear * - xx;omega
 have f104 := _bfQ23 τ
 have f108 := _bfQ27 τ
 by_contra! bad64
 have bad : 0 ≤ -1-(217832*((8*a+20*ρ-8*τ))+2257344*(H)-255312*(y)-2257169*(τ)+2906816*((ucQ76 2 τ))+76791*(i)+244671*(m)-933588*((a%2))-348376*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0) := by clear * - bad64;omega
 obtain f26|f26:=f26
 ·obtain f20|f20:=f20
  ·linarith only[bad,f10,f13,f14,f15,f20,f26,f5,f9]
  ·obtain f21|f21|f21|f21:=f21
   ·exact _c0 _E 21 f20.1 f21
   ·obtain hh3|hh3:=lt_or_ge (τ/2) 1
    ·exact _c2 _E 29 f110.2 f20.1 hh3
    ·obtain hh4|hh4:=lt_or_ge (t/2) 1
     ·exact _c2 _E 30 f13 f20.2 f36.2 f6.1 f7 hh4
     ·linarith only[bad,f10,f14,f15,f16,f19,f26,f36,f5,f6,f9,hh4]
   ·linarith only[bad,f10,f13,f15,f19,f20,f21,f26,f5,f9]
   ·linarith only[bad,f10,f13,f15,f19,f20,f21,f26,f4,f7,f9]
 ·obtain f20|f20:=f20
  ·obtain hh2|hh2:=lt_or_ge t 1
   ·linarith only[f13,f19,f26,f6,hh2]
   ·obtain f22|f22:=f22
    ·exact _c0 _E 4 f20.1 f22
    ·obtain hh4|hh4:=lt_or_ge (t/2) 1
     ·exact _c0 _E 3 f36.2 hh2 hh4
     ·obtain hh5|hh5:=lt_or_ge (a+y+ρ-2*τ) 3
      ·linarith only[bad,f10,f15,f19,f20,f22,f27,f36,f4,f6,f9,hh4,hh5]
      ·obtain hh6|hh6:=lt_or_ge ((a+y+ρ-2*τ)/2) 2
       ·linarith only[bad,f10,f113,f14,f15,f19,f20,f27,f36,f4,f6,f9,hh4,hh6]
       ·linarith only[bad,f10,f113,f13,f15,f20,f22,f27,f4,f9,hh6]
  ·obtain f21|f21|f21|f21:=f21
   ·exact _c0 _E 21 f20.1 f21
   ·obtain hh3|hh3:=lt_or_ge (τ/2) 1
    ·exact _c2 _E 29 f110.2 f20.1 hh3
    ·obtain hh4|hh4:=lt_or_ge (a/2) 1
     ·obtain hh5|hh5:=lt_or_ge (t/2) 1
      ·linarith only[f13,f20,f26,f36,f6,hh5]
      ·obtain hh6|hh6:=lt_or_ge ρ 1
       ·linarith only[bad,f10,f14,f15,f19,f27,f3,f36,f4,f6,f9,hh4,hh5,hh6]
       ·obtain hh7|hh7:=lt_or_ge (τ/2) 2
        ·linarith only[bad,f10,f110,f13,f16,f19,f27,f36,f4,f6,f9,hh5,hh6,hh7]
        ·obtain f17|f17|f17:=f17
         ·exact _c1 _E 0 f110.1 f17 hh7
         ·linarith only[bad,f10,f14,f16,f17,f19,f27,f3,f36,f4,f6,f9,hh4,hh5]
         ·linarith only[bad,f10,f13,f14,f17,f19,f26,f27,f4,f9,hh6]
     ·obtain hh5|hh5:=lt_or_ge t 3
      ·obtain hh6|hh6:=lt_or_ge t 2
       ·exact _c2 _E 31 f13 f20.2 f3.2 f4.1 f6.1 hh4 hh6
       ·obtain hh7|hh7:=lt_or_ge ρ 1
        ·exact _c3 _E 0 f110.1 f20.2 f21 f6.1 hh3 hh5 hh7
        ·obtain f17|f17|f17:=f17
         ·obtain hh9|hh9:=lt_or_ge (τ/2) 2
          ·linarith only[bad,f10,f110,f13,f16,f19,f27,f3,f6,f9,hh4,hh6,hh7,hh9]
          ·exact _c1 _E 0 f110.1 f17 hh9
         ·obtain hh9|hh9:=lt_or_ge (τ/2) 3
          ·exact _c3 _E 1 f110.2 f17 hh9
          ·linarith only[bad,f10,f110,f13,f16,f19,f21,f27,f3,f6,f9,hh4,hh5,hh9]
         ·linarith only[bad,f10,f13,f14,f17,f20,f27,f3,f6,f9,hh4,hh5,hh7]
      ·obtain hh6|hh6:=lt_or_ge (t/2) 2
       ·exact _c1 _E 16 f36.2 hh5 hh6
       ·linarith only[bad,f10,f13,f15,f16,f19,f21,f27,f36,f4,f6,f9,hh6]
   ·obtain hh3|hh3:=lt_or_ge (τ/2) 1
    ·exact _c2 _E 29 f110.2 f20.1 hh3
    ·linarith only[bad,f10,f110,f13,f15,f19,f21,f26,f27,f4,f9,hh3]
   ·linarith only[bad,f10,f13,f15,f19,f20,f21,f26,f27,f4,f9]


theorem uBYgTrade76 {j:ℕ} (lev:2≤j) :
 uAC676 ⟨217832,2257344,0,-255312,-2257169,2906816,0⟩ rateTwoDeepTrade76 2 5 j:=by
 intro k a H ρ τ y t φ i m site div pole info
 have cap:=site.kind
 have par:0≤a%2:=Int.emod_nonneg _ (by decide)
 have fi:=site.nn
 have fm:=site.mn
 interval_cases k
 ·have p:=uBYg76 lev site div pole info
  norm_num [rateTwoDeep76,rateTwoDeepTrade76,Rate.pen,Rate.node] at p ⊢
  linarith only[p,par,fi,fm]
 ·have p:=uDJWTrade76 site div info lev
  norm_num [rateTwoDeepTrade76,Rate.pen,Rate.node,Mix.eval] at p ⊢
  linarith only[p]
 ·have p:=uDJXTrade76 site div info lev
  by_cases ap:1≤a <;> norm_num [rateTwoDeepTrade76,Rate.pen,Rate.node,Mix.eval,ap] at p ⊢ <;> linarith only[p]
 ·have p:=uBYg76 lev site div pole info
  norm_num [rateTwoDeep76,rateTwoDeepTrade76,Rate.pen,Rate.node] at p ⊢
  linarith only[p,par,fi,fm]
 ·have p:=uBYg76 lev site div pole info
  norm_num [rateTwoDeep76,rateTwoDeepTrade76,Rate.pen,Rate.node] at p ⊢
  linarith only[p,par,fi,fm]
def rateTwoJ1Trade76 : Rate:=⟨6291243,2984490,3936928,913588,76791,344000,244671⟩
private theorem uDJhTrade76 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
 0  ≤  316136*((8*a+20*ρ-8*τ))+1470912*(H)+315511*(y)-1472734*(τ)+5000*((ucQ76 2 τ))+1562000*(φ)+76791*(i)+244671*(m)-913588*((a%2))+2984490:=by
 let _E:List Int:=[τ,a,y,ρ,H,t,a % 2,ucQ76 2 τ,m,i,φ,τ / 2,t / 2,a / 2,(a + y + ρ - 2 * τ) / 2,0,0,0,0,0,0,0,0,0,ρ / 2]
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have floor0:=info.floor.second lev
 have ze:=info.floor.firstEven (by omega)
 unfold zz at ze
 have f0 := _bfF0 a ρ τ
 have f1 := _bfF1 a y ρ τ
 have f2 := _bfF2 a ρ τ
 have f3 := _bfF3 a
 have f4 := _bfF4 a
 have f5 := _bfF5 ha
 have f6 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ -(2*t-a-H-y) := by clear * - tt0;omega
 have f7 : 0 ≤ a := ha
 have f8 : 0 ≤ τ := ht
 have f9 : 0 ≤ i := hn
 have f10 : 0 ≤ m := mn
 have f11 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ -(τ-2*(τ/2)) := by clear * - dv;omega
 have f12 := _bfDiv2 ρ
 have f13 : 0 ≤ H+1 := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ)+8 := by clear * - d;omega
 have f15 := _bfQ20 τ
 have f16 := _bfQ21 τ
 have f19 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+12 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+11 ∨ 0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+15 := by clear * - hp;omega
 have f23 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)-a ∨ 0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H+(12) := by clear * - pol;omega
 have f24 : 0 ≤ (8*a+20*ρ-8*τ)-a+11 ∨ 0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H+(12) := by clear * - pol;omega
 have f26 : 0 ≤ (8*a+20*ρ-8*τ)+7 ∨ 0 ≤ H-a-1 ∧ 0 ≤ τ-1 := by clear * - d pos;omega
 have f27 : 0 ≤ (8*a+20*ρ-8*τ)-(-3) ∨ 0 ≤ (-5)-(8*a+20*ρ-8*τ) ∨ 0 ≤ τ-(1) ∨ 0 ≤ (-1)-τ ∨ 0 ≤ a-(8) ∨ 0 ≤ (6)-a ∨ 0 ≤ H-5 := by clear * - first;omega
 have f31 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * - ze;omega
 have f32 : 0 ≤ (t)-2*(t/2) ∧ 0 ≤ 1-(t)+2*(t/2) := by clear * -; omega
 have f33 : 0 ≤ φ+t-2*(t/2) := by clear * - floor0;omega
 have f34 : 0 ≤ φ+1 := by clear * - floor0;omega
 have f39 := _bfZ0 (3*a+1)
 have f40 := _bfZ0 (4*a+3*y+4*ρ+1)
 have f41 := _bfZ0 (t+4*τ-y)
 have f42 : 0 ≤ (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ)) ∧ 0 ≤ -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))) := by clear * -; omega
 have f45 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ) ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1) ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1) ∨ 0 ≤ φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y) ∨ 0 ≤ φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ)) ∨ 0 ≤ φ+(a+y+ρ-2*τ) := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).second lev
   simp only[zz,root1,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98 := _bfQ20 τ
 have f110 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ 2*(τ/2)-τ := by clear * - dv; omega
 have f111 := _bfEq0' s.intt
 have f112 : 0 ≤ τ := by exact s.ht
 have f113 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear * - xx;omega
 have f104 := _bfQ23 τ
 have f108 := _bfQ27 τ
 by_contra! bad64
 have bad : 0 ≤ -1-(316136*((8*a+20*ρ-8*τ))+1470912*(H)+315511*(y)-1472734*(τ)+5000*((ucQ76 2 τ))+1562000*(φ)+76791*(i)+244671*(m)-913588*((a%2))+2984490) := by clear * - bad64;omega
 obtain hh0|hh0:=lt_or_ge t 0
 ·exact _c0 _E 0 f13 f19.1 f6.1 f7 hh0
 ·obtain f20|f20:=f20
  ·obtain hh2|hh2:=lt_or_ge (t/2) 0
   ·exact _c3 _E 2 f32.2 hh0 hh2
   ·obtain f26|f26:=f26
    ·obtain hh4|hh4:=lt_or_ge ρ 0
     ·obtain hh5|hh5:=lt_or_ge (ρ/2) 0
      ·obtain hh6|hh6:=lt_or_ge φ 0
       ·obtain hh7|hh7:=lt_or_ge a 2
        ·exact _c0 _E 1 f26 f8 hh4 hh7
        ·obtain hh8|hh8:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
         ·exact _c3 _E 3 f19.1 f20.1 f26 f31.2 hh7 hh8
         ·obtain hh9|hh9:=lt_or_ge (2*a+5*ρ-2*τ) 1
          ·obtain hh10|hh10:=lt_or_ge ρ (-1)
           ·obtain f24|f24:=f24
            ·obtain hh12|hh12:=lt_or_ge t 2
             ·exact _c3 _E 4 f13 f19.1 f26 f6.1 f8 hh10 hh12
             ·obtain hh13|hh13:=lt_or_ge (t/2) 1
              ·exact _c3 _E 5 f32.2 hh12 hh13
              ·obtain hh14|hh14:=lt_or_ge (2*a+5*ρ-2*τ) (-1)
               ·exact _c0 _E 23 f26 hh14
               ·obtain hh15|hh15:=lt_or_ge ((a+y+ρ-2*τ)/2) 2
                ·exact _c3 _E 6 f19.1 f20.1 f26 f31.2 hh10 hh15
                ·obtain hh16|hh16:=lt_or_ge (ρ/2) (-1)
                 ·obtain f27|f27|f27|f27|f27|f27|f27:=f27
                  ·obtain hh18|hh18:=lt_or_ge (a/2) 4
                   ·exact _c3 _E 7 f12.2 f27 f3.1 f4.2 f8 hh16 hh18
                   ·obtain hh19|hh19:=lt_or_ge t 4
                    ·exact _c0 _E 12 f13 f19.1 f3.2 f4.1 f6.1 hh18 hh19
                    ·obtain hh20|hh20:=lt_or_ge (t/2) 2
                     ·exact _c3 _E 8 f32.2 hh19 hh20
                     ·obtain hh21|hh21:=lt_or_ge (a/2) 5
                      ·exact _c3 _E 9 bad f98 f10 f20.1 f20.2 f27 f3.1 f33 f4.2 f6.2 f9 hh20 hh21 hh6
                      ·obtain hh22|hh22:=lt_or_ge H 0
                       ·obtain hh23|hh23:=lt_or_ge (a/2) 6
                        ·obtain hh24|hh24:=lt_or_ge ρ (-4)
                         ·exact _c3 _E 10 f27 f3.1 f4.2 f8 hh23 hh24
                         ·exact _c3 _E 11 bad f98 f10 f20.1 f20.2 f3.2 f33 f6.2 f9 hh20 hh21 hh22 hh24 hh6
                        ·exact _c3 _E 12 f24 f3.2 f4.1 hh23 hh9
                       ·exact _c3 _E 13 bad f98 f10 f19.1 f20.1 f24 f3.2 f34 f4.2 f9 hh21 hh22
                  ·exact _c3 _E 14 f27 hh14
                  ·exact _c0 _E 4 f20.1 f27
                  ·exact _c3 _E 15 f27 f8
                  ·obtain hh18|hh18:=lt_or_ge (a/2) 4
                   ·exact _c3 _E 16 f27 f3.1 f4.2 hh18
                   ·obtain hh19|hh19:=lt_or_ge (t/2) 2
                    ·exact _c3 _E 17 f13 f19.1 f27 f32.2 f6.1 hh19
                    ·obtain hh20|hh20:=lt_or_ge ρ (-4)
                     ·exact _c3 _E 18 f24 f8 hh20 hh9
                     ·exact _c3 _E 19 bad f98 f10 f20.1 f20.2 f24 f33 f4.2 f6.2 f9 hh19 hh20 hh6
                  ·exact _c3 _E 20 f12.2 f26 f27 f8 hh16
                  ·exact _c3 _E 21 bad f98 f10 f19.1 f20.1 f26 f27 f34 f4.2 f9
                 ·exact _c3 _E 22 bad f98 f10 f12.1 f13 f20.2 f31.1 f34 f4.2 f8 f9 hh15 hh16
            ·first | linarith only[bad,f98,f10,f19,f24,f26,f34,f4,f8,f9,hh10] | (unfold ucQ76 ucQ at bad64; split_ifs at bad64 <;> omega)
           ·exact _c3 _E 23 bad f98 f10 f13 f20.2 f31.1 f34 f4.2 f8 f9 hh10 hh8
          ·exact _c3 _E 24 bad f98 f10 f13 f19.1 f20.1 f34 f4.2 f9 hh9
       ·obtain hh7|hh7:=lt_or_ge a 2
        ·exact _c0 _E 1 f26 f8 hh4 hh7
        ·obtain hh8|hh8:=lt_or_ge t 1
         ·exact _c0 _E 2 f13 f19.1 f6.1 hh7 hh8
         ·obtain hh9|hh9:=lt_or_ge (a/2) 1
          ·exact _c0 _E 25 f3.1 f4.2 hh7 hh9
          ·obtain hh10|hh10:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
           ·exact _c3 _E 25 bad f98 f10 f19.1 f20.1 f26 f3.2 f31.2 f6.2 f9 hh10 hh6 hh8 hh9
           ·obtain hh11|hh11:=lt_or_ge (a/2) 2
            ·exact _c3 _E 26 bad f98 f10 f13 f20.2 f3.1 f31.1 f4.2 f8 f9 hh10 hh11 hh6
            ·obtain hh12|hh12:=lt_or_ge t 2
             ·exact _c3 _E 27 f13 f19.1 f3.2 f4.1 f6.1 hh11 hh12
             ·obtain f24|f24:=f24
              ·obtain hh14|hh14:=lt_or_ge (t/2) 1
               ·exact _c3 _E 5 f32.2 hh12 hh14
               ·obtain hh15|hh15:=lt_or_ge a 5
                ·exact _c3 _E 28 bad f98 f10 f20.1 f20.2 f26 f3.2 f6.2 f9 hh11 hh12 hh15 hh6
                ·obtain hh16|hh16:=lt_or_ge ((a+y+ρ-2*τ)/2) 2
                 ·exact _c0 _E 9 f19.1 f20.1 f26 f31.2 hh15 hh16
                 ·obtain hh17|hh17:=lt_or_ge (2*a+5*ρ-2*τ) 0
                  ·obtain f27|f27|f27|f27|f27|f27|f27:=f27
                   ·exact _c3 _E 29 f27 hh17
                   ·exact _c3 _E 30 f20.2 f24 f27 f31.1 f8 hh16
                   ·exact _c0 _E 4 f20.1 f27
                   ·exact _c3 _E 15 f27 f8
                   ·exact _c3 _E 31 f24 f27 hh17
                   ·exact _c4 _E 0 bad f98 f10 f13 f20.2 f27 f31.1 f4.2 f8 f9 hh16 hh6
                   ·exact _c4 _E 1 bad f98 f10 f19.1 f20.1 f26 f27 f4.2 f9 hh6
                  ·exact _c4 _E 2 bad f98 f10 f13 f19.1 f20.1 f4.2 f9 hh17 hh6
              ·exact _c4 _E 3 bad f98 f10 f19.1 f20.1 f24 f26 f3.2 f6.2 f9 hh11 hh12 hh6
      ·exact _c4 _E 4 f12.1 hh4 hh5
     ·exact _c4 _E 5 bad f98 f10 f20.1 f20.2 f34 f4.2 f6.2 f7 f9 hh0 hh4
    ·exact _c0 _E 4 f20.1 f26.2
  ·obtain f26|f26:=f26
   ·obtain hh3|hh3:=lt_or_ge (τ/2) 1
    ·exact _c0 _E 20 f11.2 f20.1 hh3
    ·obtain f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45:=f45
     ·exact _c0 _E 21 f20.1 f45
     ·exact _c1 _E 25 f45 hh0
     ·exact _c4 _E 6 f11.1 f26 f45 f7 hh3
     ·exact _c4 _E 7 f20.1 f20.2 f26 f45 f7
     ·exact _c1 _E 28 f11.1 f19.2 f45 hh0 hh3
     ·exact _c4 _E 8 f11.1 f26 f45 f7 hh0 hh3
     ·obtain hh5|hh5:=lt_or_ge t 2
      ·exact _c4 _E 9 bad f98 f10 f11.1 f13 f19.2 f34 f4.2 f45 f6.1 f9 hh3 hh5
      ·obtain hh6|hh6:=lt_or_ge (t/2) 1
       ·exact _c3 _E 5 f32.2 hh5 hh6
       ·obtain f23|f23|f23:=f23
        ·exact _c0 _E 21 f20.1 f23
        ·obtain hh8|hh8:=lt_or_ge a 4
         ·exact _c4 _E 10 bad f98 f10 f11.1 f19.2 f33 f4.2 f45 f6.2 f9 hh3 hh5 hh6 hh8
         ·obtain hh9|hh9:=lt_or_ge (a/2) 2
          ·exact _c4 _E 11 f3.1 f4.2 hh8 hh9
          ·obtain f21|f21|f21|f21:=f21
           ·exact _c0 _E 21 f20.1 f21
           ·obtain hh11|hh11:=lt_or_ge t 3
            ·exact _c4 _E 12 bad f98 f10 f13 f19.2 f21 f3.2 f33 f45 f6.1 f9 hh11 hh6 hh9
            ·obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
             ·obtain hh13|hh13:=lt_or_ge t 4
              ·obtain hh14|hh14:=lt_or_ge ρ 0
               ·exact _c4 _E 13 f13 f20.2 f23 f31.2 f6.1 hh12 hh13 hh14
               ·exact _c4 _E 14 bad f98 f10 f13 f19.2 f34 f4.2 f45 f6.2 f9 hh11 hh14
              ·exact _c4 _E 15 bad f98 f10 f19.2 f21 f23 f34 f4.2 f45 f6.2 f9 hh13
             ·exact _c4 _E 16 bad f98 f10 f11.1 f13 f19.2 f21 f31.1 f34 f4.2 f9 hh12 hh3
           ·first | linarith only[bad,f98,f10,f11,f13,f21,f33,f34,f4,f6,f9,hh3,hh6] | (unfold ucQ76 ucQ at bad64; split_ifs at bad64 <;> omega)
           ·exact _c4 _E 17 bad f98 f10 f11.1 f13 f19.2 f21 f3.2 f33 f4.2 f6.2 f9 hh3 hh6 hh9
        ·obtain hh8|hh8:=lt_or_ge a 4
         ·exact _c4 _E 10 bad f98 f10 f11.1 f19.2 f33 f4.2 f45 f6.2 f9 hh3 hh5 hh6 hh8
         ·obtain hh9|hh9:=lt_or_ge (a/2) 2
          ·exact _c4 _E 11 f3.1 f4.2 hh8 hh9
          ·obtain hh10|hh10:=lt_or_ge t 3
           ·exact _c4 _E 18 bad f98 f10 f13 f19.2 f23 f3.2 f33 f45 f6.1 f9 hh10 hh6 hh9
           ·obtain hh11|hh11:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
            ·obtain hh12|hh12:=lt_or_ge τ 3
             ·exact _c4 _E 19 bad f98 f10 f20.2 f23 f3.2 f31.2 f34 f9 hh11 hh12 hh8 hh9
             ·obtain hh13|hh13:=lt_or_ge (τ/2) 2
              ·exact _c0 _E 27 f11.2 hh12 hh13
              ·exact _c4 _E 20 bad f98 f10 f11.1 f13 f19.2 f23 f34 f4.2 f45 f9 hh13
            ·exact _c4 _E 21 bad f98 f10 f11.1 f13 f19.2 f23 f31.1 f34 f4.2 f9 hh11 hh3
     ·obtain hh5|hh5:=lt_or_ge ρ 1
      ·obtain f23|f23|f23:=f23
       ·exact _c0 _E 21 f20.1 f23
       ·exact _c4 _E 22 bad f98 f10 f11.1 f13 f19.2 f23 f4.2 f45 f6.2 f9 hh3 hh5
       ·obtain hh7|hh7:=lt_or_ge φ 2
        ·exact _c4 _E 23 bad f98 f10 f11.1 f19.2 f26 f4.2 f45 f6.2 f9 hh3 hh5 hh7
        ·first | linarith only[bad,f98,f10,f11,f20,f23,f26,f4,f9,hh3,hh5,hh7] | (unfold ucQ76 ucQ at bad64; split_ifs at bad64 <;> omega)
      ·exact _c4 _E 24 bad f98 f10 f13 f19.2 f26 f45 f5 f6.2 f7 f9 hh5
     ·exact _c4 _E 25 bad f98 f10 f11.1 f13 f20.2 f26 f4.2 f45 f6.2 f9 hh0 hh3
     ·obtain f24|f24:=f24
      ·obtain f23|f23|f23:=f23
       ·exact _c0 _E 21 f20.1 f23
       ·exact _c4 _E 26 bad f98 f10 f11.1 f13 f19.2 f23 f34 f4.2 f45 f9 hh3
       ·exact _c4 _E 27 bad f98 f10 f11.1 f13 f19.2 f23 f24 f4.2 f45 f9 hh3
      ·exact _c4 _E 28 bad f98 f10 f11.1 f13 f19.2 f24 f26 f4.2 f45 f9 hh3
     ·exact _c4 _E 29 bad f98 f10 f11.1 f13 f19.2 f26 f4.2 f45 f9 hh3
     ·obtain f23|f23|f23:=f23
      ·exact _c0 _E 21 f20.1 f23
      ·obtain hh6|hh6:=lt_or_ge (2*a+5*ρ-2*τ) 1
       ·exact _c4 _E 30 bad f98 f10 f11.1 f13 f19.2 f23 f4.2 f45 f9 hh3 hh6
       ·obtain f21|f21|f21|f21:=f21
        ·exact _c0 _E 21 f20.1 f21
        ·obtain hh8|hh8:=lt_or_ge (a/2) 2
         ·obtain hh9|hh9:=lt_or_ge t 2
          ·exact _c4 _E 31 bad f98 f10 f11.1 f13 f19.2 f4.2 f45 f6.1 f9 hh3 hh6 hh9
          ·exact _c5 _E 0 bad f98 f10 f11.1 f19.2 f23 f3.1 f4.2 f45 f6.2 f9 hh3 hh8 hh9
         ·obtain hh9|hh9:=lt_or_ge ρ 0
          ·exact _c5 _E 1 bad f98 f10 f11.1 f20.2 f21 f23 f34 f4.2 f9 hh3 hh9
          ·exact _c5 _E 2 bad f98 f10 f13 f19.2 f23 f3.2 f4.2 f45 f9 hh8 hh9
        ·exact _c5 _E 3 bad f98 f10 f11.1 f13 f19.2 f21 f34 f4.2 f45 f9 hh3
        ·exact _c5 _E 4 bad f98 f10 f11.1 f13 f19.2 f21 f34 f4.2 f45 f9 hh3
      ·obtain hh6|hh6:=lt_or_ge H 0
       ·obtain hh7|hh7:=lt_or_ge a 1
        ·exact _c5 _E 5 bad f98 f10 f11.1 f13 f19.2 f26 f45 f5 f9 hh3 hh7
        ·obtain hh8|hh8:=lt_or_ge t 1
         ·exact _c5 _E 6 f13 f20.2 f6.1 hh7 hh8
         ·obtain hh9|hh9:=lt_or_ge (a/2) 1
          ·exact _c5 _E 7 f19.2 f3.1 f4.2 f6.2 hh6 hh8 hh9
          ·obtain hh10|hh10:=lt_or_ge a 3
           ·exact _c5 _E 8 bad f98 f10 f11.1 f13 f19.2 f23 f3.2 f45 f9 hh10 hh3 hh9
           ·obtain hh11|hh11:=lt_or_ge t 2
            ·exact _c5 _E 9 f13 f20.2 f6.1 hh10 hh11
            ·obtain hh12|hh12:=lt_or_ge (a/2) 2
             ·exact _c5 _E 10 f19.2 f3.1 f4.2 f6.2 hh11 hh12 hh6
             ·obtain hh13|hh13:=lt_or_ge t 3
              ·exact _c5 _E 11 bad f98 f10 f11.1 f13 f19.2 f23 f3.2 f45 f6.1 f9 hh12 hh13 hh3
              ·exact _c5 _E 12 bad f98 f10 f19.2 f23 f34 f4.2 f45 f6.2 f9 hh13 hh6
       ·obtain hh7|hh7:=lt_or_ge (2*a+5*ρ-2*τ) (-1)
        ·exact _c0 _E 23 f26 hh7
        ·obtain hh8|hh8:=lt_or_ge (a/2) 1
         ·exact _c5 _E 13 bad f98 f10 f11.1 f19.2 f26 f3.1 f4.2 f45 f9 hh3 hh6 hh8
         ·exact _c5 _E 14 bad f98 f10 f11.1 f19.2 f23 f3.2 f4.2 f45 f9 hh3 hh6 hh8
   ·obtain hh3|hh3:=lt_or_ge (τ/2) 1
    ·exact _c0 _E 20 f11.2 f20.1 hh3
    ·obtain f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45:=f45
     ·exact _c0 _E 21 f20.1 f45
     ·exact _c1 _E 25 f45 hh0
     ·exact _c5 _E 15 f11.1 f14 f45 f7 hh3
     ·exact _c5 _E 16 f14 f20.1 f20.2 f45 f7
     ·exact _c5 _E 17 f19.2 f26.1 f26.2 f45 f6.1 f7
     ·exact _c5 _E 18 f14 f20.1 f20.2 f26.1 f45 f6.1 f7
     ·exact _c5 _E 19 bad f98 f10 f14 f19.2 f26.1 f26.2 f34 f4.2 f45 f9
     ·exact _c5 _E 20 bad f98 f10 f11.1 f14 f19.2 f26.1 f45 f5 f6.2 f7 f9 hh3
     ·exact _c5 _E 21 bad f98 f10 f14 f20.1 f20.2 f26.1 f4.2 f45 f6.2 f7 f9
     ·exact _c5 _E 22 bad f98 f10 f14 f19.2 f26.1 f26.2 f4.2 f45 f7 f9
     ·exact _c5 _E 23 bad f98 f10 f14 f19.2 f26.1 f26.2 f4.2 f45 f7 f9
     ·exact _c5 _E 24 bad f98 f10 f14 f19.2 f26.1 f26.2 f4.2 f45 f7 f9

private theorem uDJiTrade76 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
 0  ≤  316136*((8*a+20*ρ-8*τ))+1470912*(H)+315511*(y)-1472734*(τ)+5000*((ucQ76 2 τ))+1562000*(φ)+76791*(i)+244671*(m)-913588*((a%2))-344000*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0:=by
 let _E:List Int:=[τ,a,y,ρ,H,t,a % 2,ucQ76 2 τ,0,0,φ,τ / 2,t / 2,a / 2,0,0,0,0,0,0,0,0,(a + y + ρ - 2 * τ + t) / 2,0,0,(((a + y + ρ - 2 * τ + t) / 2) + t) / 2]
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl
 have hp:=s.umi
 have floor0:=info.floor.second lev
 have ze:=info.floor.firstEven (by omega)
 unfold zz at ze
 have f0 := _bfF0 a ρ τ
 have f1 := _bfF1 a y ρ τ
 have f2 := _bfF2 a ρ τ
 have f3 := _bfF3 a
 have f4 := _bfF4 a
 have f5 := _bfF5 ha
 have f6 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ -(2*t-a-H-y) := by clear * - tt0;omega
 have f7 : 0 ≤ a := ha
 have f8 : 0 ≤ τ := ht
 have f9 : 0 ≤ i := hn
 have f10 : 0 ≤ m := mn
 have f11 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ -(τ-2*(τ/2)) := by clear * - dv;omega
 have f13 : 0 ≤ H := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ) := by clear * - d;omega
 have f15 := _bfQ20 τ
 have f16 := _bfQ21 τ
 have f19 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+(-4) ∨ 0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+3 ∨ 0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+5 := by clear * - hp;omega
 have f22 : 0 ≤ τ-1 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a+0 := by clear * - pol;omega
 have f26 : 0 ≤ -a ∧ 0 ≤ -(if (1:ℤ) ≤ a then (1:ℤ) else 0) ∨ 0 ≤ a-1 ∧ 0 ≤ (if (1:ℤ) ≤ a then (1:ℤ) else 0)-1 ∧ 0 ≤ 1-(if (1:ℤ) ≤ a then (1:ℤ) else 0) := by split_ifs <;> omega
 have f27 : 0 ≤ 1-(if (1:ℤ) ≤ a then (1:ℤ) else 0) := by split_ifs <;> omega
 have f28 : 0 ≤ (8*a+20*ρ-8*τ)-1 ∨ 0 ≤ -τ ∨ 0 ≤ H-a-1 := by clear * - pos d;omega
 have f35 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * - ze;omega
 have f36 : 0 ≤ (t)-2*(t/2) ∧ 0 ≤ 1-(t)+2*(t/2) := by clear * -; omega
 have f37 : 0 ≤ φ+t-2*(t/2) := by clear * - floor0;omega
 have f38 : 0 ≤ φ+1 := by clear * - floor0;omega
 have f39 : 0 ≤ ((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2) ∧ 0 ≤ 1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2) := by clear * -; omega
 have f40 : 0 ≤ ((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2) ∧ 0 ≤ -(((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)) := by clear * -; omega
 have f42 : 0 ≤ (((a+y+ρ-2*τ+t)/2)+t)-2*(((a+y+ρ-2*τ+t)/2+t)/2) ∧ 0 ≤ 1-(((a+y+ρ-2*τ+t)/2)+t)+2*(((a+y+ρ-2*τ+t)/2+t)/2) := by clear * -; omega
 have f43 := _bfZ0 (3*a+1)
 have f44 := _bfZ0 (4*a+3*y+4*ρ+1)
 have f45 := _bfZ0 (t+4*τ-y)
 have f46 : 0 ≤ (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ)) ∧ 0 ≤ -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))) := by clear * -; omega
 have f48 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ)+t ∨ 0 ≤ 2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.2
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f49 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ) ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1) ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1) ∨ 0 ≤ φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y) ∨ 0 ≤ φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ)) ∨ 0 ≤ φ+(a+y+ρ-2*τ) := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).second lev
   simp only[zz,root1,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98 := _bfQ20 τ
 have f110 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ 2*(τ/2)-τ := by clear * - dv; omega
 have f111 := _bfEq0' s.intt
 have f112 : 0 ≤ τ := by exact s.ht
 have f113 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear * - xx;omega
 have f104 := _bfQ23 τ
 have f108 := _bfQ27 τ
 by_contra! bad64
 have bad : 0 ≤ -1-(316136*((8*a+20*ρ-8*τ))+1470912*(H)+315511*(y)-1472734*(τ)+5000*((ucQ76 2 τ))+1562000*(φ)+76791*(i)+244671*(m)-913588*((a%2))-344000*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0) := by clear * - bad64;omega
 obtain f26|f26:=f26
 ·obtain hh1|hh1:=lt_or_ge φ 0
  ·obtain hh2|hh2:=lt_or_ge (t/2) 0
   ·exact _c5 _E 25 f13 f19.1 f36.2 f6.1 f7 hh2
   ·obtain f20|f20:=f20
    ·linarith only[bad,f98,f10,f14,f20,f26,f37,f5,f6,f9,hh1,hh2]
    ·obtain hh4|hh4:=lt_or_ge (τ/2) 1
     ·exact _c0 _E 20 f11.2 f20.1 hh4
     ·obtain f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49:=f49
      ·exact _c0 _E 21 f20.1 f49
      ·exact _c5 _E 26 f13 f20.2 f49 f6.1 f7
      ·exact _c5 _E 27 f11.1 f14 f49 f7 hh4
      ·exact _c5 _E 28 f14 f20.1 f20.2 f49 f7
      ·exact _c5 _E 29 f11.1 f19.2 f37 f49 hh1 hh2 hh4
      ·exact _c5 _E 30 f11.1 f14 f37 f49 f7 hh1 hh2 hh4
      ·linarith only[bad,f98,f10,f11,f19,f26,f37,f4,f49,f6,f9,hh1,hh2,hh4]
      ·linarith only[bad,f98,f10,f11,f14,f19,f26,f49,f5,f6,f7,f9,hh1,hh4]
      ·linarith only[bad,f98,f10,f11,f14,f20,f26,f4,f49,f6,f7,f9,hh1,hh4]
      ·linarith only[bad,f98,f10,f11,f19,f26,f37,f4,f49,f6,f9,hh1,hh2,hh4]
      ·exact _c5 _E 31 f11.1 f19.2 f49 hh1 hh4
      ·linarith only[bad,f98,f10,f11,f19,f26,f37,f4,f49,f6,f9,hh1,hh2,hh4]
  ·obtain f20|f20:=f20
   ·linarith only[bad,f98,f10,f13,f14,f19,f20,f26,f5,f9,hh1]
   ·obtain f28|f28|f28:=f28
    ·obtain f21|f21|f21|f21:=f21
     ·exact _c0 _E 21 f20.1 f21
     ·obtain hh5|hh5:=lt_or_ge t 1
      ·exact _c6 _E 0 f13 f20.2 f6.1 f7 hh5
      ·obtain hh6|hh6:=lt_or_ge τ 2
       ·linarith only[bad,f98,f10,f19,f26,f28,f5,f6,f9,hh1,hh5,hh6]
       ·obtain f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49:=f49
        ·exact _c0 _E 21 f20.1 f49
        ·exact _c6 _E 1 f49 hh5
        ·exact _c6 _E 2 f28 f49 f7 hh6
        ·exact _c6 _E 3 f20.1 f20.2 f28 f49 f7
        ·exact _c6 _E 4 f19.2 f49 hh5 hh6
        ·exact _c6 _E 5 f28 f49 f7 hh5 hh6
        ·linarith only[bad,f98,f10,f19,f26,f4,f49,f6,f9,hh1,hh5,hh6]
        ·obtain hh8|hh8:=lt_or_ge ((a+y+ρ-2*τ+t)/2) 0
         ·obtain f48|f48|f48|f48|f48|f48|f48|f48:=f48
          ·exact _c0 _E 21 f20.1 f48
          ·exact _c6 _E 1 f48 hh5
          ·exact _c6 _E 2 f28 f48 f7 hh6
          ·exact _c6 _E 3 f20.1 f20.2 f28 f48 f7
          ·exact _c6 _E 4 f19.2 f48 hh5 hh6
          ·exact _c6 _E 5 f28 f48 f7 hh5 hh6
          ·linarith only[bad,f98,f10,f19,f26,f28,f48,f5,f6,f9,hh1,hh6]
          ·obtain hh10|hh10:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
           ·linarith only[bad,f98,f10,f19,f26,f28,f35,f49,f5,f6,f9,hh10,hh5]
           ·linarith only[bad,f98,f10,f19,f26,f35,f5,f6,f9,hh1,hh10,hh5,hh6]
         ·linarith only[bad,f98,f10,f19,f26,f28,f39,f5,f6,f9,hh1,hh6,hh8]
        ·linarith only[bad,f98,f10,f19,f26,f28,f4,f49,f6,f9,hh5,hh6]
        ·linarith only[bad,f98,f10,f19,f26,f28,f4,f49,f6,f9,hh5,hh6]
        ·linarith only[bad,f98,f10,f19,f26,f28,f4,f49,f6,f9,hh5,hh6]
        ·linarith only[bad,f98,f10,f19,f26,f28,f4,f49,f6,f9,hh5,hh6]
     ·linarith only[bad,f98,f10,f13,f20,f21,f26,f4,f7,f9,hh1]
     ·linarith only[bad,f98,f10,f13,f20,f21,f26,f4,f7,f9,hh1]
    ·exact _c0 _E 21 f20.1 f28
    ·obtain hh4|hh4:=lt_or_ge ρ 1
     ·linarith only[f14,f20,f26,hh4]
     ·obtain f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49:=f49
      ·exact _c0 _E 21 f20.1 f49
      ·exact _c5 _E 26 f13 f20.2 f49 f6.1 f7
      ·linarith only[bad,f98,f10,f20,f26,f28,f49,f5,f7,f9,hh1,hh4]
      ·exact _c1 _E 27 f20.2 f49 f7 hh4
      ·linarith only[bad,f98,f10,f19,f26,f28,f49,f5,f6,f7,f9,hh1,hh4]
      ·linarith only[bad,f98,f10,f20,f26,f28,f49,f5,f6,f7,f9,hh1,hh4]
      ·linarith only[bad,f98,f10,f19,f26,f28,f49,f5,f7,f9,hh1,hh4]
      ·obtain hh6|hh6:=lt_or_ge (t+4*τ-y) 9
       ·linarith only[bad,f98,f10,f19,f26,f28,f49,f5,f6,f7,f9,hh4,hh6]
       ·obtain hh7|hh7:=lt_or_ge φ 1
        ·linarith only[bad,f98,f10,f19,f26,f28,f49,f5,f6,f7,f9,hh4,hh7]
        ·obtain hh8|hh8:=lt_or_ge τ 3
         ·linarith only[bad,f98,f10,f13,f20,f26,f5,f7,f9,hh4,hh7,hh8]
         ·linarith only[bad,f98,f10,f14,f19,f26,f28,f49,f5,f6,f7,f9,hh8]
      ·linarith only[bad,f98,f10,f14,f20,f26,f28,f49,f5,f6,f7,f9,hh4]
      ·linarith only[bad,f98,f10,f19,f26,f28,f49,f5,f7,f9,hh1,hh4]
      ·linarith only[bad,f98,f10,f19,f26,f28,f49,f5,f7,f9,hh1,hh4]
      ·linarith only[bad,f98,f10,f14,f19,f26,f28,f49,f5,f7,f9,hh4]
 ·obtain hh1|hh1:=lt_or_ge t 1
  ·linarith only[f13,f19,f26,f6,hh1]
  ·obtain f20|f20:=f20
   ·obtain hh3|hh3:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
    ·linarith only[f14,f19,f20,f26,f35,hh3]
    ·obtain hh4|hh4:=lt_or_ge a 3
     ·linarith only[bad,f98,f10,f20,f27,f35,f38,f4,f6,f8,f9,hh1,hh3,hh4]
     ·obtain hh5|hh5:=lt_or_ge t 2
      ·exact _c6 _E 6 f13 f19.1 f6.1 hh4 hh5
      ·obtain hh6|hh6:=lt_or_ge (t/2) 1
       ·exact _c3 _E 5 f36.2 hh5 hh6
       ·obtain f22|f22:=f22
        ·exact _c0 _E 4 f20.1 f22
        ·obtain hh8|hh8:=lt_or_ge (a/2) 2
         ·linarith only[bad,f98,f10,f14,f20,f27,f3,f37,f4,f6,f9,hh5,hh6,hh8]
         ·obtain hh9|hh9:=lt_or_ge (a+y+ρ-2*τ) 4
          ·linarith only[bad,f98,f10,f13,f19,f20,f22,f27,f3,f37,f6,f9,hh6,hh8,hh9]
          ·obtain hh10|hh10:=lt_or_ge (2*a+5*ρ-2*τ) 2
           ·exact _c6 _E 7 f20.2 f22 f8 hh10 hh9
           ·obtain hh11|hh11:=lt_or_ge (((a+y+ρ-2*τ+t)/2+t)/2) 3
            ·linarith only[bad,f98,f10,f13,f20,f27,f37,f39,f4,f42,f6,f8,f9,hh11,hh6,hh9]
            ·obtain hh12|hh12:=lt_or_ge (a/2) 3
             ·linarith only[bad,f98,f10,f20,f22,f27,f3,f37,f39,f4,f42,f6,f9,hh11,hh12,hh6]
             ·obtain hh13|hh13:=lt_or_ge t 4
              ·have divided : τ % 4 = 0 ∨ τ % 4 = 2 := by clear * - dv; omega
               rcases divided with hParity|hParity
               ·by_cases hExc:1≤a
                ·have negLinear : 1615500*a+6322720*ρ-4001822*τ+1470912*H+315511*y+5000*(ucQ76 2 τ)+1562000*φ+76791*i+244671*m+1827176*((a)/2)-344000*(if 1≤a then (1:ℤ) else 0) < 0 := by clear * - bad64; omega
                 have dual2 : -m≤(0:ℤ) := by clear * - mn hParity dv ht hExc; omega
                 have dual3 : -i≤(0:ℤ) := by clear * - hn hParity dv ht hExc; omega
                 have dual5 : -2*t+a+H+y≤(0:ℤ) := by clear * - tt0 hParity dv ht hExc; omega
                 have dual6 : -H≤(0:ℤ) := by clear * - mh hParity dv ht hExc; omega
                 have dual40 : -(ucQ76 2 τ)≤(0:ℤ) := by clear * - f15 hParity dv ht hExc; first | omega | (unfold ucQ76 ucQ at *; split_ifs at * <;> omega)
                 have dual42 : -y≤(0:ℤ) := by clear * - f19 hParity dv ht hExc; omega
                 have dual44 : (if 1≤a then (1:ℤ) else 0)-1≤(0:ℤ) := by clear * - f27 hParity dv ht hExc; omega
                 have dual50 : -φ-1≤(0:ℤ) := by clear * - f38 hParity dv ht hExc; omega
                 have dual81 : τ≤(0:ℤ) := by clear * - f20 hParity dv ht hExc; omega
                 have dual90 : -2*a-5*ρ+2*τ+2≤(0:ℤ) := by clear * - hh10 hParity dv ht hExc; omega
                 have dual92 : -((a)/2)+3≤(0:ℤ) := by clear * - hh12 hParity dv ht hExc; omega
                 have dual93 : t-4≤(-1:ℤ) := by clear * - hh13 hParity dv ht hExc; omega
                 linarith only[dual2,dual3,dual5,dual6,dual40,dual42,dual44,dual50,dual81,dual90,dual92,dual93,negLinear]
                ·have dual84 : -a+3≤(0:ℤ) := by clear * - hh4 hParity dv ht hExc; omega
                 have dual108 : a≤(0:ℤ) := by clear * - hParity dv ht hExc; omega
                 exact _c6 _E 8 dual84 dual108
               ·by_cases hExc:1≤a
                ·have dual40 : -(ucQ76 2 τ)≤(0:ℤ) := by clear * - f15 hParity dv ht hExc; first | omega | (unfold ucQ76 ucQ at *; split_ifs at * <;> omega)
                 have dual81 : τ≤(0:ℤ) := by clear * - f20 hParity dv ht hExc; omega
                 have dual104 : (ucQ76 2 τ)-τ≤(-2:ℤ) := by clear * - hParity dv ht hExc; first | omega | (unfold ucQ76 ucQ at *; split_ifs at * <;> omega)
                 exact _c6 _E 9 dual40 dual81 dual104
                ·have dual84 : -a+3≤(0:ℤ) := by clear * - hh4 hParity dv ht hExc; omega
                 have dual108 : a≤(0:ℤ) := by clear * - hParity dv ht hExc; omega
                 exact _c6 _E 8 dual84 dual108
              ·obtain hh14|hh14:=lt_or_ge (a/2) 4
               ·linarith only[bad,f98,f10,f20,f22,f27,f3,f38,f4,f6,f9,hh13,hh14]
               ·obtain hh15|hh15:=lt_or_ge t 5
                ·linarith only[bad,f98,f10,f13,f19,f20,f22,f27,f3,f38,f6,f9,hh14,hh15]
                ·linarith only[bad,f98,f10,f13,f20,f22,f27,f38,f4,f6,f9,hh15]
   ·obtain f28|f28|f28:=f28
    ·obtain f21|f21|f21|f21:=f21
     ·exact _c0 _E 21 f20.1 f21
     ·obtain hh5|hh5:=lt_or_ge (τ/2) 1
      ·exact _c0 _E 20 f11.2 f20.1 hh5
      ·obtain f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49:=f49
       ·exact _c0 _E 21 f20.1 f49
       ·exact _c6 _E 1 f49 hh1
       ·linarith only[f11,f26,f28,f49,hh5]
       ·linarith only[f11,f20,f26,f28,f49,hh5]
       ·exact _c6 _E 10 f11.1 f19.2 f49 hh1 hh5
       ·linarith only[f11,f13,f20,f21,f26,f49,f6,hh5]
       ·obtain hh7|hh7:=lt_or_ge (a/2) 1
        ·linarith only[bad,f98,f10,f11,f13,f19,f27,f3,f38,f4,f49,f9,hh5,hh7]
        ·obtain hh8|hh8:=lt_or_ge (((a+y+ρ-2*τ+t)/2+t)/2) 1
         ·exact _c6 _E 11 f13 f20.2 f3.2 f39.2 f4.1 f42.2 f49 f6.1 hh7 hh8
         ·obtain hh9|hh9:=lt_or_ge a 3
          ·linarith only[bad,f98,f10,f11,f13,f19,f27,f3,f38,f49,f9,hh5,hh7,hh9]
          ·obtain hh10|hh10:=lt_or_ge (t/2) 1
           ·exact _c6 _E 12 f13 f20.2 f36.2 f6.1 hh10 hh9
           ·first | linarith only[bad,f98,f10,f19,f21,f27,f37,f38,f4,f49,f6,f9,hh10,hh9] | (unfold ucQ76 ucQ at bad64; split_ifs at bad64 <;> omega)
       ·obtain hh7|hh7:=lt_or_ge (((a+y+ρ-2*τ+t)/2+t)/2) 1
        ·obtain f48|f48|f48|f48|f48|f48|f48|f48:=f48
         ·exact _c0 _E 21 f20.1 f48
         ·exact _c6 _E 1 f48 hh1
         ·linarith only[f13,f20,f21,f26,f39,f42,f48,f6,hh7]
         ·linarith only[f13,f20,f21,f26,f39,f42,f48,f6,hh7]
         ·exact _c6 _E 10 f11.1 f19.2 f48 hh1 hh5
         ·linarith only[f13,f20,f21,f26,f39,f42,f48,f6,hh7]
         ·obtain hh9|hh9:=lt_or_ge t 2
          ·linarith only[bad,f98,f10,f11,f13,f19,f27,f4,f48,f49,f6,f9,hh5,hh9]
          ·linarith only[bad,f98,f10,f19,f26,f27,f28,f39,f4,f42,f49,f6,f9,hh7,hh9]
         ·obtain hh9|hh9:=lt_or_ge τ 3
          ·obtain hh10|hh10:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
           ·linarith only[f20,f26,f28,f35,hh10,hh9]
           ·linarith only[bad,f98,f10,f11,f13,f19,f27,f35,f38,f4,f42,f48,f6,f9,hh10,hh5,hh7]
          ·linarith only[bad,f98,f10,f19,f21,f26,f27,f4,f42,f48,f49,f6,f9,hh7,hh9]
        ·obtain hh8|hh8:=lt_or_ge ρ 1
         ·linarith only[bad,f98,f10,f11,f19,f21,f27,f28,f4,f49,f6,f9,hh5,hh8]
         ·linarith only[bad,f98,f10,f19,f26,f27,f38,f39,f4,f42,f49,f6,f9,hh7,hh8]
       ·linarith only[bad,f98,f10,f11,f20,f21,f26,f27,f28,f4,f49,f6,f9,hh5]
       ·linarith only[bad,f98,f10,f11,f13,f19,f21,f26,f27,f4,f49,f9,hh5]
       ·linarith only[bad,f98,f10,f11,f13,f19,f21,f26,f27,f4,f49,f9,hh5]
       ·linarith only[bad,f98,f10,f11,f13,f19,f21,f26,f27,f4,f49,f9,hh5]
     ·linarith only[bad,f98,f10,f13,f20,f21,f26,f27,f38,f4,f9]
     ·linarith only[bad,f98,f10,f13,f20,f21,f26,f27,f38,f4,f9]
    ·exact _c0 _E 21 f20.1 f28
    ·obtain hh4|hh4:=lt_or_ge (τ/2) 1
     ·exact _c0 _E 20 f11.2 f20.1 hh4
     ·obtain f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49:=f49
      ·exact _c0 _E 21 f20.1 f49
      ·exact _c6 _E 1 f49 hh1
      ·linarith only[f11,f14,f26,f49,hh4]
      ·linarith only[f11,f14,f20,f26,f49,hh4]
      ·linarith only[f11,f19,f26,f28,f49,f6,hh4]
      ·linarith only[f11,f14,f20,f26,f28,f49,f6,hh4]
      ·linarith only[bad,f98,f10,f11,f14,f19,f27,f28,f38,f4,f49,f9,hh4]
      ·obtain hh6|hh6:=lt_or_ge ρ 1
       ·linarith only[bad,f98,f10,f11,f14,f19,f27,f28,f4,f49,f6,f9,hh4,hh6]
       ·linarith only[bad,f98,f10,f14,f19,f26,f27,f28,f4,f49,f6,f9,hh6]
      ·linarith only[bad,f98,f10,f11,f14,f20,f26,f27,f28,f4,f49,f6,f9,hh4]
      ·linarith only[bad,f98,f10,f11,f14,f19,f26,f27,f28,f4,f49,f9,hh4]
      ·linarith only[bad,f98,f10,f11,f14,f19,f26,f27,f28,f4,f49,f9,hh4]
      ·linarith only[bad,f98,f10,f11,f14,f19,f26,f27,f28,f4,f49,f9,hh4]


theorem uBYiTrade76 {j:ℕ} (lev:j=1) :
 uAC676 ⟨316136,1470912,0,315511,-1472734,5000,1562000⟩ rateTwoJ1Trade76 2 5 j:=by
 intro k a H ρ τ y t φ i m site div pole info
 have cap:=site.kind
 have par:0≤a%2:=Int.emod_nonneg _ (by decide)
 have fi:=site.nn
 have fm:=site.mn
 interval_cases k
 ·have p:=uBYi76 lev site div pole info
  norm_num [rateTwoJ176,rateTwoJ1Trade76,Rate.pen,Rate.node] at p ⊢
  linarith only[p,par,fi,fm]
 ·have p:=uDJhTrade76 site div info lev
  norm_num [rateTwoJ1Trade76,Rate.pen,Rate.node,Mix.eval] at p ⊢
  linarith only[p]
 ·have p:=uDJiTrade76 site div info lev
  by_cases ap:1≤a <;> norm_num [rateTwoJ1Trade76,Rate.pen,Rate.node,Mix.eval,ap] at p ⊢ <;> linarith only[p]
 ·have p:=uBYi76 lev site div pole info
  norm_num [rateTwoJ176,rateTwoJ1Trade76,Rate.pen,Rate.node] at p ⊢
  linarith only[p,par,fi,fm]
 ·have p:=uBYi76 lev site div pole info
  norm_num [rateTwoJ176,rateTwoJ1Trade76,Rate.pen,Rate.node] at p ⊢
  linarith only[p,par,fi,fm]
theorem uBYgTradeEnvelope76 {W A R H Y₀ S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Y₀ S U C B) (uc:4*U≤W+n0+n1)
 (paid:(⟨6226243,2964490,3936928,933588,76791,348376,244671⟩:Rate).total
  ((⟨217832,2257344,0,-255312,-2257169,2906816,0⟩:Mix).eval
   (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m):
  boostedPaid76 ⟨6226243,2964490,3936928,933588,76791,348376,244671⟩
   3999610 500 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold boostedPaid76
 simp only[Rate.total, Mix.eval] at paid
 norm_num
 rcases ha with ha|ha <;> linarith only[hm,hu,hy,he,hc,hn,hb,ha,paid,uc]
theorem uBYiTradeEnvelope76 {W A R H Y₀ S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Y₀ S U C B) (uc:4*U≤W+n0+n1)
 (paid:(⟨6291243,2984490,3936928,913588,76791,344000,244671⟩:Rate).total
  ((⟨316136,1470912,0,315511,-1472734,5000,1562000⟩:Mix).eval
   (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m):
  boostedPaid76 ⟨6291243,2984490,3936928,913588,76791,344000,244671⟩
   4001610 1000 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold boostedPaid76
 simp only[Rate.total, Mix.eval] at paid
 norm_num
 rcases ha with ha|ha <;> linarith only[hm,hu,hy,he,hc,hn,hb,ha,paid,uc]

end ProximityPrize.SubmissionBinaryLower.ufn.J60

namespace ProximityPrize.SubmissionBinaryLower.ufn.uADfEarlydirectrefund076
open ubl (wY N)
open udo (CapWitness)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucb ubx ucV ucT.Weighted ucZ udR uzs uld ueS ucK
open ucF (cut)
open udH (diagonalTop)
open udj (three)
open udD (G_val)
open ucg (count)
open ucu (exceptionalCount)
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem ufcStep0:
  affineMoments 1048575 3172 6102 3173 = ![5035551,10648511848,0,11165757986760676,26566129690000338373,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufcStep1:
  affineMoments 1048575 3172 6102 6103 = ![14330976,53756046018,0,56367225888847866,243160989282954462883,0,0,0]:=by
 apply udB 1048575 3172 6102 3173 1465 0 3172 0 3173 0 (0) (by decide) _ _ ufcStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufcStep2:
  affineMoments 1048575 3172 6102 9275 = ![19361768,89775679330,5321740528,94136502250529588,516531414464262085662,42902300822325755135,40914873501736,8441612799880]:=by
 apply udB 1048575 3172 6102 6103 1586 1 3171 2 3171 2 (-2) (by decide) _ _ ufcStep1
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufc:
  affineMoments 1048575 3172 6102 9275 = ![19361768,89775679330,5321740528,94136502250529588,516531414464262085662,42902300822325755135,40914873501736,8441612799880]:=
 ufcStep2
private theorem ufaStep0:
  affineMoments 1048575 3171 6098 3172 = ![5032378,10638447092,0,11155204340270354,26532653523333036989,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufaStep1:
  affineMoments 1048575 3171 6098 6098 = ![14312187,53645722634,0,56251543580905421,242473981353950595389,0,0,0]:=by
 apply udB 1048575 3171 6098 3172 1463 0 3171 0 3172 0 (0) (by decide) _ _ ufaStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufaStep2:
  affineMoments 1048575 3171 6098 6099 = ![14315358,53665059392,0,56271819616899236,242597624621440879259,0,0,0]:=by
 rw[show (6099:ℕ)=6098+1 by decide,momentsNext,ufaStep1]
 decide +kernel
private theorem ufaStep3:
  affineMoments 1048575 3171 6098 9269 = ![19342978,89640192717,5316706565,93994434414772431,515466755545889978334,42836625887018355965,40852240927745,8430964294375]:=by
 apply udB 1048575 3171 6098 6099 1585 1 3171 2 3169 2 (-2) (by decide) _ _ ufaStep2
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufaStep4:
  affineMoments 1048575 3171 6098 9270 = ![19342979,89640201986,5316709736,93994444134010935,515466845633511671910,42836656706723652149,40852270319744,8430974349616]:=by
 rw[show (9270:ℕ)=9269+1 by decide,momentsNext,ufaStep3]
 decide +kernel
theorem ufa:
  affineMoments 1048575 3171 6098 9270 = ![19342979,89640201986,5316709736,93994444134010935,515466845633511671910,42836656706723652149,40852270319744,8430974349616]:=
 ufaStep4
private abbrev cfg : BP76Core.Cfg :=
 ⟨1863,3172,1311,937,130,6102,18790,20358415981,162768839,983928002,984061226,5939915999411919616,
  ⟨true,585,10857794765,120,202,427883,6005094098,16243667220,0,0⟩,⟨true,585,10857794765,120,202,427883,6005094098,29794437042,0,0⟩,
  19361768,89775679330,5321740528,94136502250529588,516531414464262085662,42902300822325755135,40914873501736,8441612799880,
  19342979,89640201986,5316709736,93994444134010935,515466845633511671910,42836656706723652149,40852270319744,8430974349616,
  5554707,92232534784,
  6569985072,17027109088731,6577623927,17050689379458,6585267816,17074291711554,6587004132,17081954652834,21281926562,71705793011853,21317165899,71860166245727,16101268400,50633232481300,16058964312,50463851452353,7624199577,20343725052384,7605604072,20281666273506,7613905732,20308213056918⟩
private theorem cert : BP76Core.Cert cfg :=
 ⟨ufc,ufa,by decide +kernel,by decide +kernel,by decide,by decide +kernel,
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)⟩
abbrev AffinePassFor {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (tau:ℕ) (marks:Bool:=true):Prop:=
 cfg.AffinePassFor f tau marks
abbrev NativeSurplus {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (d:K[X][X]) (marks:Bool:=true):Prop:=
 cfg.NativeSurplus f d marks
theorem uzX {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2) (f:Model u₀ u₁ q)
  (wfLo:5242874≤ f.WF) (height:mixed q f.F≤42*q) (cap: ∀ i,f.k i≤3)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (pass:AffinePassFor f d.natDegree marks):NativeSurplus f d marks:=
 BP76Core.uzX cert hq f wfLo height cap d red pass
private theorem _aw : cfg.checkAW 9724484550 3172 9719241675 3171 11000767703 (-2622) (-748) 260 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-4973379078818331928138) 19032008962624056 28386956579676116 13344930982931864 (-16799739574741810) (-1687188470811262) 474494470098090 1689443738271120 (-4949901106435064) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-4975024571516685656588) 19032008246933833 28387471437923310 13345446406826844 (-16798584566557418) (-1686672481641012) 474292634479820 1689443738271120 (-4950097824695296) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-4975674783338473410658) 19031811528673601 28387959495178398 13345934464081932 (-16798445334358026) (-1686184424385924) 474244238260780 1689443738271120 (-4949704202035528) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-9946758152582132141370) 38064017905905133 56773913130501534 26689861952300808 (-33599479132409360) (-3374376939907734) 948988939713880 3378887474825200 (-9899802207839336) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-9950049137978839598270) 38064016474524687 56774942846995922 26690892800090768 (-33597169116040576) (-3373344961567234) 948585268477340 3378887474825200 (-9900195644359800) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-9951349561622415106410) 38063623038004223 56775918961506098 26691868914600944 (-33596890651641792) (-3372368847057058) 948488476039260 3378887474825200 (-9899408399040264) = true := by decide +kernel
theorem paid_oneBoost76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+284992999999)
  (hGlo:2*n₃+265680≤t+4*n₀+2*n₁)
  (hG:t+4*n₀+2*n₁≤2*n₃+285680)
  (hn0:0≤n₀)
  (hn1:0≤n₁)
  (hf:0≤f)
  (hr:0≤r₄)
  (hEhi:E≤0+8000)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄≤3936928*n₃+283376*E+1003588*tau+1051571033727)
  (hInvoice:3936928*n₃+279000*E+1003588*tau+1049008051840≤4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hTrade:3936928*n₃+271000*E+979588*tau+1053202355840≤4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hFourthCount:r₄≤n₁):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 let _E:List Int:=[0,0,0,0,0,t,0,0,0,0,0,0,0,0,0,n₁,E,f,r₄,n₃,n₀,tau]
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hNo,hGlo,hG,hn0,hn1,hf,hr,hEhi,hNoDirect,hInvoice,hTrade,hFourthCount])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hNo,hGlo,hG,hn0,hn1,hf,hr,hEhi,hNoDirect,hInvoice,hTrade,hFourthCount])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hNo,hGlo,hG,hn0,hn1,hf,hr,hEhi,hNoDirect,hInvoice,hTrade,hFourthCount]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hNo,hGlo,hG,hn0,hn1,hf,hr,hEhi,hNoDirect,hInvoice,hTrade,hFourthCount]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hNo,hGlo,hG,hn0,hn1,hf,hr,hEhi,hNoDirect,hInvoice,hTrade,hFourthCount]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hNo,hGlo,hG,hn0,hn1,hf,hr,hEhi,hNoDirect,hInvoice,hTrade,hFourthCount]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hNo,hGlo,hG,hn0,hn1,hf,hr,hEhi,hNoDirect,hInvoice,hTrade,hFourthCount]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hNo,hGlo,hG,hn0,hn1,hf,hr,hEhi,hNoDirect,hInvoice,hTrade,hFourthCount]
theorem paid_twoZero76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+284992999999)
  (hGlo:2*n₃+265680≤t+4*n₀+2*n₁)
  (hG:t+4*n₀+2*n₁≤2*n₃+285680)
  (hn0:0≤n₀)
  (hn1:0≤n₁)
  (hn3:0≤n₃)
  (hf:0≤f)
  (hr:0≤r₄)
  (htau0:0≤tau)
  (hEhi:E≤0+8000)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄≤3936928*n₃+283376*E+1003588*tau+1051571033727)
  (hInvoice:3936928*n₃+283376*E+1003588*tau+1049008051840≤4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hFourthCount:r₄≤n₁)
  (hBPzero0:393693*n₃+38338*E+763068*tau+1101014013568≤4000000*t+6350769*n₀+2779489*n₁+5679*f+22467*r₄)
  (hBPzero1:393693*n₃+38338*E+1689698*tau+1101014800000≤4000000*t+7440737*n₀+5727531*n₁+107903*f+426875*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 let _E:List Int:=[0,0,0,0,0,t,0,0,0,0,0,0,0,0,0,n₁,E,f,r₄,n₃,n₀,tau]
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hNo,hGlo,hG,hn0,hn1,hn3,hf,hr,htau0,hEhi,hNoDirect,hInvoice,hFourthCount,hBPzero0,hBPzero1])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hNo,hGlo,hG,hn0,hn1,hn3,hf,hr,htau0,hEhi,hNoDirect,hInvoice,hFourthCount,hBPzero0,hBPzero1])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hNo,hGlo,hG,hn0,hn1,hn3,hf,hr,htau0,hEhi,hNoDirect,hInvoice,hFourthCount,hBPzero0,hBPzero1]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hNo,hGlo,hG,hn0,hn1,hn3,hf,hr,htau0,hEhi,hNoDirect,hInvoice,hFourthCount,hBPzero0,hBPzero1]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hNo,hGlo,hG,hn0,hn1,hn3,hf,hr,htau0,hEhi,hNoDirect,hInvoice,hFourthCount,hBPzero0,hBPzero1]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hNo,hGlo,hG,hn0,hn1,hn3,hf,hr,htau0,hEhi,hNoDirect,hInvoice,hFourthCount,hBPzero0,hBPzero1]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hNo,hGlo,hG,hn0,hn1,hn3,hf,hr,htau0,hEhi,hNoDirect,hInvoice,hFourthCount,hBPzero0,hBPzero1]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hNo,hGlo,hG,hn0,hn1,hn3,hf,hr,htau0,hEhi,hNoDirect,hInvoice,hFourthCount,hBPzero0,hBPzero1]
theorem paid_j1Trade76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+284992999999)
  (hGlo:2*n₃+265680≤t+4*n₀+2*n₁)
  (hG:t+4*n₀+2*n₁≤2*n₃+285680)
  (hn0:0≤n₀)
  (hn1:0≤n₁)
  (hn3:0≤n₃)
  (hf:0≤f)
  (hr:0≤r₄)
  (hEhi:E≤0+8000)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄≤3936928*n₃+283376*E+1003588*tau+1051571033727)
  (hInvoice:3936928*n₃+274000*E+1003588*tau+1049008051840≤4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hTrade:3936928*n₃+344000*E+913588*tau+1049008051840≤4000250*t+6291493*n₀+2984740*n₁+76791*f+244671*r₄)
  (hFourthCount:r₄≤n₁)
  (hBPj10:393693*n₃+728414*E+1782685*tau+1101015586432≤4000000*t+7271588*n₀+4827139*n₁+5679*f+22467*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 let _E:List Int:=[0,0,0,0,0,t,0,0,0,0,0,0,0,0,0,n₁,E,f,r₄,n₃,n₀,tau]
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hNo,hGlo,hG,hn0,hn1,hn3,hf,hr,hEhi,hNoDirect,hInvoice,hTrade,hFourthCount,hBPj10])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hNo,hGlo,hG,hn0,hn1,hn3,hf,hr,hEhi,hNoDirect,hInvoice,hTrade,hFourthCount,hBPj10])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hNo,hGlo,hG,hn0,hn1,hn3,hf,hr,hEhi,hNoDirect,hInvoice,hTrade,hFourthCount,hBPj10]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hNo,hGlo,hG,hn0,hn1,hn3,hf,hr,hEhi,hNoDirect,hInvoice,hTrade,hFourthCount,hBPj10]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hNo,hGlo,hG,hn0,hn1,hn3,hf,hr,hEhi,hNoDirect,hInvoice,hTrade,hFourthCount,hBPj10]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hNo,hGlo,hG,hn0,hn1,hn3,hf,hr,hEhi,hNoDirect,hInvoice,hTrade,hFourthCount,hBPj10]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hNo,hGlo,hG,hn0,hn1,hn3,hf,hr,hEhi,hNoDirect,hInvoice,hTrade,hFourthCount,hBPj10]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hNo,hGlo,hG,hn0,hn1,hn3,hf,hr,hEhi,hNoDirect,hInvoice,hTrade,hFourthCount,hBPj10]
theorem paid_deepTrade76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+284992999999)
  (hMark:f≤n₁+E)
  (hGlo:2*n₃+265680≤t+4*n₀+2*n₁)
  (hG:t+4*n₀+2*n₁≤2*n₃+285680)
  (hn0:0≤n₀)
  (hn1:0≤n₁)
  (hn3:0≤n₃)
  (hf:0≤f)
  (hr:0≤r₄)
  (hEhi:E≤0+8000)
  (hInvoice:3936928*n₃+283376*E+1003588*tau+1048483763840≤4000125*t+6226368*n₀+3014615*n₁+56791*f+224671*r₄)
  (hTrade:3936928*n₃+348376*E+933588*tau+1048483763840≤4000125*t+6226368*n₀+2964615*n₁+76791*f+244671*r₄)
  (hFourthCount:r₄≤n₁)
  (hBPdeep0:7092643*n₃+728414*E+1038170*tau+1048580232832≤4000000*t+6220307*n₀+3110141*n₁+107903*f+426875*r₄)
  (hBPdeep1:4364467*n₃+38338*E+1088896*tau+1048580494976≤4000000*t+5816317*n₀+2909609*n₁+107903*f+426875*r₄)
  (hBPdeep2:393693*n₃+728414*E+1906817*tau+1048580757120≤4000000*t+6939399*n₀+4130270*n₁+107903*f+22467*r₄)
  (hBPdeep3:393693*n₃+728414*E+314632*tau+1048580494976≤4000000*t+5093669*n₀+2177929*n₁+5679*f+426875*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 let _E:List Int:=[0,0,0,0,0,t,0,0,0,0,0,0,0,0,0,n₁,E,f,r₄,n₃,n₀,tau]
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hNo,hMark,hGlo,hG,hn0,hn1,hn3,hf,hr,hEhi,hInvoice,hTrade,hFourthCount,hBPdeep0,hBPdeep1,hBPdeep2,hBPdeep3])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hNo,hMark,hGlo,hG,hn0,hn1,hn3,hf,hr,hEhi,hInvoice,hTrade,hFourthCount,hBPdeep0,hBPdeep1,hBPdeep2,hBPdeep3])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hNo,hMark,hGlo,hG,hn0,hn1,hn3,hf,hr,hEhi,hInvoice,hTrade,hFourthCount,hBPdeep0,hBPdeep1,hBPdeep2,hBPdeep3]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hNo,hMark,hGlo,hG,hn0,hn1,hn3,hf,hr,hEhi,hInvoice,hTrade,hFourthCount,hBPdeep0,hBPdeep1,hBPdeep2,hBPdeep3]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hNo,hMark,hGlo,hG,hn0,hn1,hn3,hf,hr,hEhi,hInvoice,hTrade,hFourthCount,hBPdeep0,hBPdeep1,hBPdeep2,hBPdeep3]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hNo,hMark,hGlo,hG,hn0,hn1,hn3,hf,hr,hEhi,hInvoice,hTrade,hFourthCount,hBPdeep0,hBPdeep1,hBPdeep2,hBPdeep3]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hNo,hMark,hGlo,hG,hn0,hn1,hn3,hf,hr,hEhi,hInvoice,hTrade,hFourthCount,hBPdeep0,hBPdeep1,hBPdeep2,hBPdeep3]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hNo,hMark,hGlo,hG,hn0,hn1,hn3,hf,hr,hEhi,hInvoice,hTrade,hFourthCount,hBPdeep0,hBPdeep1,hBPdeep2,hBPdeep3]
theorem uzB {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5671495)
  (height:mixed q f.F≤42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i≤3) (ev:exceptionalCount f+3*(three f).card≤289395)
  (smallOnes:count f.k 1≤262535) (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (credit: ∀ z∈S,(3172:ℤ)*G_val f.WF f.k (Az z)+2*(130:ℤ)*(((uhD f).card:ℤ)-(Az z ∩ uhD f).card)≤162768839+1)
  (surplus:NativeSurplus f den marks):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=
 BP76Core.uzB_credit cert hq f wfLo wfHi height den red cap ev smallOnes S P Az native credit surplus
end ProximityPrize.SubmissionBinaryLower.ufn.uADfEarlydirectrefund076


namespace ProximityPrize.SubmissionBinaryLower.ufn.uADfEarlydirectrefund376
open ubl (wY N)
open udo (CapWitness)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucb ubx ucV ucT.Weighted ucZ udR uzs uld ueS ucK
open ucF (cut)
open udH (diagonalTop)
open udj (three)
open udD (G_val)
open ucg (count)
open ucu (exceptionalCount)
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem ufcStep0:
  affineMoments 1048575 3104 6274 3105 = ![4822065,9978459840,0,10463158537498080,24360848864929904760,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufcStep1:
  affineMoments 1048575 3104 6274 6275 = ![14663330,56129072850,0,58855522303275470,259938313319988307620,0,0,0]:=by
 apply udB 1048575 3104 6274 3105 1585 0 3104 0 3105 0 (0) (by decide) _ _ ufcStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufcStep2:
  affineMoments 1048575 3104 6274 9379 = ![19480738,91340311858,4986821216,95777137277265598,532508415915907267468,40923890249104896776,39028111349024,7740795039840]:=by
 apply udB 1048575 3104 6274 6275 1552 1 3103 2 3103 2 (-2) (by decide) _ _ ufcStep1
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufc:
  affineMoments 1048575 3104 6274 9379 = ![19480738,91340311858,4986821216,95777137277265598,532508415915907267468,40923890249104896776,39028111349024,7740795039840]:=
 ufcStep2
private theorem ufaStep0:
  affineMoments 1048575 3103 6270 3104 = ![4818960,9968821920,0,10453052460353040,24329479601471700600,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufaStep1:
  affineMoments 1048575 3103 6270 6270 = ![14644641,56016876718,0,58737876278077843,259222337050277219410,0,0,0]:=by
 apply udB 1048575 3103 6270 3104 1583 0 3103 0 3104 0 (0) (by decide) _ _ ufaStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufaStep2:
  affineMoments 1048575 3103 6270 6271 = ![14647744,56036332528,0,58758277149235840,259350250512437860600,0,0,0]:=by
 rw[show (6271:ℕ)=6270+1 by decide,momentsNext,ufaStep1]
 decide +kernel
private theorem ufaStep3:
  affineMoments 1048575 3103 6270 9373 = ![19462048,91204019313,4982000705,95634224360627007,531423257646573495830,40860818118713018140,38967961006557,7730816586207]:=by
 apply udB 1048575 3103 6270 6271 1551 1 3103 2 3101 2 (-2) (by decide) _ _ ufaStep2
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufaStep4:
  affineMoments 1048575 3103 6270 9374 = ![19462049,91204028686,4982003808,95634234188917379,531423349767139152586,40860848615898042456,38967990090976,7730826214816]:=by
 rw[show (9374:ℕ)=9373+1 by decide,momentsNext,ufaStep3]
 decide +kernel
theorem ufa:
  affineMoments 1048575 3103 6270 9374 = ![19462049,91204028686,4982003808,95634234188917379,531423349767139152586,40860848615898042456,38967990090976,7730826214816]:=
 ufaStep4
private abbrev cfg : BP76Core.Cfg :=
 ⟨1959,3104,1145,584,83,6274,18690,20255241783,164784709,971934150,972064518,5939915999411919616,
  ⟨true,593,11272392598,115,199,427886,6087283835,16724751533,0,0⟩,⟨true,593,11272392598,115,199,427886,6087283835,30723362232,0,0⟩,
  19480738,91340311858,4986821216,95777137277265598,532508415915907267468,40923890249104896776,39028111349024,7740795039840,
  19462049,91204028686,4982003808,95634234188917379,531423349767139152586,40860848615898042456,38967990090976,7730826214816,
  4940675,81433992695,
  7196131668,18814395452457,7204125203,18839468246500,7212123800,18864563761330,7214043620,18873028887650,19913567663,65632317995002,19947281760,65776784052600,12784596824,37834792663772,12748002190,37697777104295,7895838156,21037208529561,7876912940,20973871907170,7885330024,21000871920626⟩
private theorem cert : BP76Core.Cert cfg :=
 ⟨ufc,ufa,by decide +kernel,by decide +kernel,by decide,by decide +kernel,
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)⟩
abbrev AffinePassFor {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (tau:ℕ) (marks:Bool:=true):Prop:=
 cfg.AffinePassFor f tau marks
abbrev NativeSurplus {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (d:K[X][X]) (marks:Bool:=true):Prop:=
 cfg.NativeSurplus f d marks
theorem uzX {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2) (f:Model u₀ u₁ q)
  (wfLo:5242874≤ f.WF) (height:mixed q f.F≤42*q) (cap: ∀ i,f.k i≤3)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (pass:AffinePassFor f d.natDegree marks):NativeSurplus f d marks:=
 BP76Core.uzX cert hq f wfLo height cap d red pass
private theorem _aw : cfg.checkAW 9833536350 3104 9828293475 3103 10588031959 (-2290) (-1122) 166 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-4972659084362117191574) 18915738770196468 29811190392427708 14263021494671044 (-16375815655704890) (-1275307587233090) 326359568425806 1028387974226684 (-4682168143261600) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-4974047260342239318890) 18915738050100655 29811616133146600 14263447827286114 (-16374958498077274) (-1274880663096430) 326238628570204 1028387974226684 (-4682352477402496) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-4974568414588996851418) 18915553715959759 29812024312126440 14263856006265954 (-16374758508201562) (-1274472484116590) 326209040050268 1028387974226684 (-4681983630876608) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-9945318163608061743458) 37831477520930887 59622380754183322 28526042974667188 (-32751631294560998) (-2550615173154010) 652719136515794 2056775947395284 (-9364336281705792) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-9948094515568305998090) 37831476080739261 59623232235621106 28526895639897328 (-32749916979305766) (-2549761324880690) 652477256804590 2056775947395284 (-9364704949987584) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-9949136824061821063146) 37831107412457469 59624048593580786 28527711997857008 (-32749516999554342) (-2548944966921010) 652418079764718 2056775947395284 (-9363967256935808) = true := by decide +kernel
theorem paid_oneBoost76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+284992999999)
  (hSites:2*E≤t+tau)
  (hGeo:16*n₃+E+2097176≤8*t+12*n₀+7*n₁)
  (hn0:0≤n₀)
  (hn1:0≤n₁)
  (hf:0≤f)
  (hr:0≤r₄)
  (hElo:0+45000≤E)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄≤3936928*n₃+283376*E+1003588*tau+1051571033727)
  (hInvoice:3936928*n₃+279000*E+1003588*tau+1049008051840≤4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hTrade:3936928*n₃+271000*E+979588*tau+1053202355840≤4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hFourthCount:r₄≤n₁)
  (extrahUncap:f<45000)
  (extrahn3:0≤n₃)
  (extrahr_le:r₄≤f)
  (extrahtau0:0≤tau)
  (newbxone0:393693*n₃+728414*E+850122*tau+1101014800000≤4000000*t+11839362*n₀+5727531*n₁+107903*f+426875*r₄)
  (newbxone1:393693*n₃+38338*E+1250057*tau+1101013489280≤4000000*t+11839362*n₀+5727531*n₁+107903*f+426875*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hNo,hSites,hGeo,hn0,hn1,hf,hr,hElo,hNoDirect,hInvoice,hTrade,hFourthCount,extrahUncap,extrahn3,extrahr_le,extrahtau0,newbxone0,newbxone1])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hNo,hSites,hGeo,hn0,hn1,hf,hr,hElo,hNoDirect,hInvoice,hTrade,hFourthCount,extrahUncap,extrahn3,extrahr_le,extrahtau0,newbxone0,newbxone1])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hNo,hSites,hGeo,hn0,hn1,hf,hr,hElo,hNoDirect,hInvoice,hTrade,hFourthCount,extrahUncap,extrahn3,extrahr_le,extrahtau0,newbxone0,newbxone1]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hNo,hSites,hGeo,hn0,hn1,hf,hr,hElo,hNoDirect,hInvoice,hTrade,hFourthCount,extrahUncap,extrahn3,extrahr_le,extrahtau0,newbxone0,newbxone1]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hNo,hSites,hGeo,hn0,hn1,hf,hr,hElo,hNoDirect,hInvoice,hTrade,hFourthCount,extrahUncap,extrahn3,extrahr_le,extrahtau0,newbxone0,newbxone1]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hNo,hSites,hGeo,hn0,hn1,hf,hr,hElo,hNoDirect,hInvoice,hTrade,hFourthCount,extrahUncap,extrahn3,extrahr_le,extrahtau0,newbxone0,newbxone1]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hNo,hSites,hGeo,hn0,hn1,hf,hr,hElo,hNoDirect,hInvoice,hTrade,hFourthCount,extrahUncap,extrahn3,extrahr_le,extrahtau0,newbxone0,newbxone1]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hNo,hSites,hGeo,hn0,hn1,hf,hr,hElo,hNoDirect,hInvoice,hTrade,hFourthCount,extrahUncap,extrahn3,extrahr_le,extrahtau0,newbxone0,newbxone1]

theorem paid_twoZero76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hr_le:r₄≤f)
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+284992999999)
  (hGeo:16*n₃+E+2097176≤8*t+12*n₀+7*n₁)
  (hG:t+4*n₀+2*n₁≤2*n₃+285680)
  (hn0:0≤n₀)
  (hn1:0≤n₁)
  (hn3:0≤n₃)
  (hf:0≤f)
  (hElo:0+45000≤E)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄≤3936928*n₃+283376*E+1003588*tau+1051571033727)
  (hInvoice:3936928*n₃+283376*E+1003588*tau+1049008051840≤4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hFourthCount:r₄≤n₁)
  (hBPzero0:393693*n₃+38338*E+763068*tau+1101014013568≤4000000*t+6350769*n₀+2779489*n₁+5679*f+22467*r₄)
  (hBPzero1:393693*n₃+38338*E+1689698*tau+1101014800000≤4000000*t+7440737*n₀+5727531*n₁+107903*f+426875*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 let _E:List Int:=[0,0,0,0,0,t,0,0,0,0,0,0,0,0,0,n₁,E,f,r₄,n₃,n₀,tau]
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hr_le,hNo,hGeo,hG,hn0,hn1,hn3,hf,hElo,hNoDirect,hInvoice,hFourthCount,hBPzero0,hBPzero1])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hr_le,hNo,hGeo,hG,hn0,hn1,hn3,hf,hElo,hNoDirect,hInvoice,hFourthCount,hBPzero0,hBPzero1])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hr_le,hNo,hGeo,hG,hn0,hn1,hn3,hf,hElo,hNoDirect,hInvoice,hFourthCount,hBPzero0,hBPzero1]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hr_le,hNo,hGeo,hG,hn0,hn1,hn3,hf,hElo,hNoDirect,hInvoice,hFourthCount,hBPzero0,hBPzero1]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hr_le,hNo,hGeo,hG,hn0,hn1,hn3,hf,hElo,hNoDirect,hInvoice,hFourthCount,hBPzero0,hBPzero1]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hr_le,hNo,hGeo,hG,hn0,hn1,hn3,hf,hElo,hNoDirect,hInvoice,hFourthCount,hBPzero0,hBPzero1]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hr_le,hNo,hGeo,hG,hn0,hn1,hn3,hf,hElo,hNoDirect,hInvoice,hFourthCount,hBPzero0,hBPzero1]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hr_le,hNo,hGeo,hG,hn0,hn1,hn3,hf,hElo,hNoDirect,hInvoice,hFourthCount,hBPzero0,hBPzero1]
theorem paid_j1Trade76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hr_le:r₄≤f)
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+284992999999)
  (hGeo:16*n₃+E+2097176≤8*t+12*n₀+7*n₁)
  (hn0:0≤n₀)
  (hn1:0≤n₁)
  (hn3:0≤n₃)
  (hElo:0+45000≤E)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄≤3936928*n₃+283376*E+1003588*tau+1051571033727)
  (hInvoice:3936928*n₃+274000*E+1003588*tau+1049008051840≤4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hTrade:3936928*n₃+344000*E+913588*tau+1049008051840≤4000250*t+6291493*n₀+2984740*n₁+76791*f+244671*r₄)
  (hFourthCount:r₄≤n₁)
  (hBPj10:393693*n₃+728414*E+1782685*tau+1101015586432≤4000000*t+7271588*n₀+4827139*n₁+5679*f+22467*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 let _E:List Int:=[0,0,0,0,0,t,0,0,0,0,0,0,0,0,0,n₁,E,f,r₄,n₃,n₀,tau]
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hr_le,hNo,hGeo,hn0,hn1,hn3,hElo,hNoDirect,hInvoice,hTrade,hFourthCount,hBPj10])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hr_le,hNo,hGeo,hn0,hn1,hn3,hElo,hNoDirect,hInvoice,hTrade,hFourthCount,hBPj10])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hr_le,hNo,hGeo,hn0,hn1,hn3,hElo,hNoDirect,hInvoice,hTrade,hFourthCount,hBPj10]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hr_le,hNo,hGeo,hn0,hn1,hn3,hElo,hNoDirect,hInvoice,hTrade,hFourthCount,hBPj10]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hr_le,hNo,hGeo,hn0,hn1,hn3,hElo,hNoDirect,hInvoice,hTrade,hFourthCount,hBPj10]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hr_le,hNo,hGeo,hn0,hn1,hn3,hElo,hNoDirect,hInvoice,hTrade,hFourthCount,hBPj10]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hr_le,hNo,hGeo,hn0,hn1,hn3,hElo,hNoDirect,hInvoice,hTrade,hFourthCount,hBPj10]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hr_le,hNo,hGeo,hn0,hn1,hn3,hElo,hNoDirect,hInvoice,hTrade,hFourthCount,hBPj10]
theorem paid_deepTrade76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+284992999999)
  (hGeo:16*n₃+E+2097176≤8*t+12*n₀+7*n₁)
  (hn0:0≤n₀)
  (hn1:0≤n₁)
  (hn3:0≤n₃)
  (hf:0≤f)
  (hElo:0+45000≤E)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄≤3936928*n₃+283376*E+1003588*tau+1051571033727)
  (hInvoice:3936928*n₃+283376*E+1003588*tau+1048483763840≤4000125*t+6226368*n₀+3014615*n₁+56791*f+224671*r₄)
  (hTrade:3936928*n₃+348376*E+933588*tau+1048483763840≤4000125*t+6226368*n₀+2964615*n₁+76791*f+244671*r₄)
  (hFourthCount:r₄≤n₁)
  (hBPdeep0:7092643*n₃+728414*E+1038170*tau+1048580232832≤4000000*t+6220307*n₀+3110141*n₁+107903*f+426875*r₄)
  (hBPdeep1:4364467*n₃+38338*E+1088896*tau+1048580494976≤4000000*t+5816317*n₀+2909609*n₁+107903*f+426875*r₄)
  (hBPdeep2:393693*n₃+728414*E+1906817*tau+1048580757120≤4000000*t+6939399*n₀+4130270*n₁+107903*f+22467*r₄)
  (hBPdeep3:393693*n₃+728414*E+314632*tau+1048580494976≤4000000*t+5093669*n₀+2177929*n₁+5679*f+426875*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 let _E:List Int:=[0,0,0,0,0,t,0,0,0,0,0,0,0,0,0,n₁,E,f,r₄,n₃,n₀,tau]
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hNo,hGeo,hn0,hn1,hn3,hf,hElo,hNoDirect,hInvoice,hTrade,hFourthCount,hBPdeep0,hBPdeep1,hBPdeep2,hBPdeep3])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hNo,hGeo,hn0,hn1,hn3,hf,hElo,hNoDirect,hInvoice,hTrade,hFourthCount,hBPdeep0,hBPdeep1,hBPdeep2,hBPdeep3])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hNo,hGeo,hn0,hn1,hn3,hf,hElo,hNoDirect,hInvoice,hTrade,hFourthCount,hBPdeep0,hBPdeep1,hBPdeep2,hBPdeep3]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hNo,hGeo,hn0,hn1,hn3,hf,hElo,hNoDirect,hInvoice,hTrade,hFourthCount,hBPdeep0,hBPdeep1,hBPdeep2,hBPdeep3]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hNo,hGeo,hn0,hn1,hn3,hf,hElo,hNoDirect,hInvoice,hTrade,hFourthCount,hBPdeep0,hBPdeep1,hBPdeep2,hBPdeep3]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hNo,hGeo,hn0,hn1,hn3,hf,hElo,hNoDirect,hInvoice,hTrade,hFourthCount,hBPdeep0,hBPdeep1,hBPdeep2,hBPdeep3]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hNo,hGeo,hn0,hn1,hn3,hf,hElo,hNoDirect,hInvoice,hTrade,hFourthCount,hBPdeep0,hBPdeep1,hBPdeep2,hBPdeep3]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hNo,hGeo,hn0,hn1,hn3,hf,hElo,hNoDirect,hInvoice,hTrade,hFourthCount,hBPdeep0,hBPdeep1,hBPdeep2,hBPdeep3]
theorem uzB {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5671495)
  (height:mixed q f.F≤42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i≤3) (ev:exceptionalCount f+3*(three f).card≤289395)
  (smallOnes:count f.k 1≤262535) (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (credit: ∀ z∈S,(3104:ℤ)*G_val f.WF f.k (Az z)+2*(83:ℤ)*(((uhD f).card:ℤ)-(Az z ∩ uhD f).card)≤164784709+1)
  (surplus:NativeSurplus f den marks):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=
 BP76Core.uzB_credit cert hq f wfLo wfHi height den red cap ev smallOnes S P Az native credit surplus
end ProximityPrize.SubmissionBinaryLower.ufn.uADfEarlydirectrefund376


namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
def rateTwoJ1Flat76 : Rate:=⟨6291243,3014490,3936928,979588,56791,271000,224671⟩
private theorem uDJgFlat76 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
 0  ≤  316136*((8*a+20*ρ-8*τ))+1470912*(H)+314511*(y)-1480734*(τ)+13000*((ucQ76 2 τ))+1562000*(φ)+56791*(i)+224671*(m)-979588*((a%2))+6291243:=by
 let _E:List Int:=[τ,a,y,ρ,H,t,a % 2,ucQ76 2 τ,m,i,φ,τ / 2,t / 2]
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol⟩:=s.z rfl
 have floor0:=info.floor.second lev
 have f0 := _bfF0 a ρ τ
 have f1 := _bfF1 a y ρ τ
 have f2 := _bfF2 a ρ τ
 have f4 := _bfF4 a
 have f5 := _bfF5 ha
 have f6 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ -(2*t-a-H-y) := by clear * - tt0;omega
 have f7 : 0 ≤ a := ha
 have f8 : 0 ≤ τ := ht
 have f9 : 0 ≤ i := hn
 have f10 : 0 ≤ m := mn
 have f11 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ -(τ-2*(τ/2)) := by clear * - dv;omega
 have f13 : 0 ≤ H+1 := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ)+12 := by clear * - d;omega
 have f15 := _bfQ20 τ
 have f16 := _bfQ21 τ
 have f19 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f22 : 0 ≤ τ-1 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a+13 := by clear * - pol;omega
 have f23 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)-a ∨ 0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H+(16) := by clear * - pol;omega
 have f26 : 0 ≤ (t)-2*(t/2) ∧ 0 ≤ 1-(t)+2*(t/2) := by clear * -; omega
 have f27 : 0 ≤ φ+t-2*(t/2) := by clear * - floor0;omega
 have f28 : 0 ≤ φ+1 := by clear * - floor0;omega
 have f33 := _bfZ0 (3*a+1)
 have f34 := _bfZ0 (4*a+3*y+4*ρ+1)
 have f35 := _bfZ0 (t+4*τ-y)
 have f36 : 0 ≤ (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ)) ∧ 0 ≤ -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))) := by clear * -; omega
 have f39 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ) ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1) ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1) ∨ 0 ≤ φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y) ∨ 0 ≤ φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ)) ∨ 0 ≤ φ+(a+y+ρ-2*τ) := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).second lev
   simp only[zz,root1,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98 := _bfQ20 τ
 have f110 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ 2*(τ/2)-τ := by clear * - dv; omega
 have f111 := _bfEq0' s.intt
 have f112 : 0 ≤ τ := by exact s.ht
 have f113 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear * - xx;omega
 have f116 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+16 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+13 ∨ 0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+20 := by
  have hp0 (h:0<τ):=s.uv5 (by decide) h
  norm_num [ubQ.uhx,ubQ.ufX] at hp0
  clear * - hp0;omega
 have f104 := _bfQ23 τ
 have f108 := _bfQ27 τ
 by_contra! bad64
 have bad : 0 ≤ -1-(316136*((8*a+20*ρ-8*τ))+1470912*(H)+314511*(y)-1480734*(τ)+13000*((ucQ76 2 τ))+1562000*(φ)+56791*(i)+224671*(m)-979588*((a%2))+6291243) := by clear * - bad64;omega
 obtain hh0|hh0:=lt_or_ge (t/2) 0
 ·exact _c8 _E 13 f13 f19.1 f26.2 f6.1 f7 hh0
 ·obtain f20|f20:=f20
  ·obtain f22|f22:=f22
   ·exact _c0 _E 4 f20.1 f22
   ·obtain hh3|hh3:=lt_or_ge ρ (-1)
    ·obtain hh4|hh4:=lt_or_ge t 2
     ·exact _c8 _E 14 f13 f14 f19.1 f6.1 f8 hh3 hh4
     ·obtain hh5|hh5:=lt_or_ge (t/2) 1
      ·exact _c3 _E 5 f26.2 hh4 hh5
      ·exact _c8 _E 15 bad f98 f10 f13 f20.1 f20.2 f22 f27 f28 f4.2 f6.2 f9 hh5
    ·exact _c8 _E 16 bad f98 f10 f13 f14 f20.1 f20.2 f27 f5 f6.2 f9 hh0 hh3
  ·obtain f39|f39|f39|f39|f39|f39|f39|f39|f39|f39|f39|f39:=f39
   ·exact _c0 _E 21 f20.1 f39
   ·exact _c8 _E 17 f13 f20.2 f39 f6.1 f7
   ·exact _c8 _E 18 f14 f20.1 f39 f7
   ·exact _c8 _E 19 f14 f20.1 f20.2 f39 f7
   ·exact _c8 _E 20 f13 f19.2 f20.1 f39 f6.1 f7
   ·exact _c8 _E 21 f13 f14 f20.1 f20.2 f39 f6.1 f7
   ·obtain hh3|hh3:=lt_or_ge (τ/2) 1
    ·exact _c0 _E 20 f11.2 f20.1 hh3
    ·obtain f23|f23|f23:=f23
     ·exact _c0 _E 21 f20.1 f23
     ·obtain f116|f116|f116|f116:=f116
      ·exact _c0 _E 4 f116 f20.1
      ·exact _c8 _E 22 bad f98 f10 f116 f13 f19.2 f23 f28 f39 f4.2 f9
      ·exact _c8 _E 23 bad f98 f10 f116 f13 f19.2 f23 f28 f39 f4.2 f9
      ·exact _c8 _E 24 bad f98 f10 f116 f13 f19.2 f23 f28 f39 f4.2 f9
     ·exact _c8 _E 25 bad f98 f10 f11.1 f13 f19.2 f23 f28 f39 f4.2 f9 hh3
   ·obtain f23|f23|f23:=f23
    ·exact _c0 _E 21 f20.1 f23
    ·exact _c8 _E 26 bad f98 f10 f13 f19.2 f20.1 f23 f39 f4.2 f5 f6.2 f9
    ·exact _c8 _E 27 bad f98 f10 f13 f14 f19.2 f20.1 f23 f39 f5 f6.2 f9
   ·exact _c8 _E 28 bad f98 f10 f13 f14 f20.1 f20.2 f39 f4.2 f5 f6.2 f9
   ·obtain f23|f23|f23:=f23
    ·exact _c0 _E 21 f20.1 f23
    ·exact _c8 _E 29 bad f98 f10 f13 f19.2 f20.1 f23 f28 f39 f4.2 f9
    ·exact _c8 _E 30 bad f98 f10 f13 f14 f19.2 f20.1 f23 f39 f4.2 f9
   ·exact _c8 _E 31 bad f98 f10 f13 f14 f19.2 f20.1 f39 f4.2 f9
   ·obtain f23|f23|f23:=f23
    ·exact _c0 _E 21 f20.1 f23
    ·obtain f104|f104|f104:=f104
     ·exact _c9 _E 0 bad f98 f10 f104 f13 f19.2 f23 f28 f39 f4.2 f9
     ·obtain f116|f116|f116|f116:=f116
      ·exact _c0 _E 4 f116 f20.1
      ·exact _c9 _E 1 bad f98 f10 f104 f116 f13 f19.2 f23 f39 f4.2 f9
      ·exact _c9 _E 2 bad f98 f10 f104 f116 f13 f19.2 f28 f39 f4.2 f9
      ·exact _c9 _E 3 bad f98 f10 f104 f116 f13 f19.2 f28 f39 f4.2 f9
     ·obtain f116|f116|f116|f116:=f116
      ·exact _c0 _E 4 f116 f20.1
      ·exact _c9 _E 4 bad f98 f10 f116 f13 f19.2 f23 f28 f39 f4.2 f9
      ·exact _c9 _E 5 bad f98 f10 f116 f13 f19.2 f23 f28 f39 f4.2 f9
      ·exact _c9 _E 6 bad f98 f10 f116 f13 f19.2 f23 f28 f39 f4.2 f9
    ·exact _c9 _E 7 bad f98 f10 f13 f19.2 f20.1 f23 f39 f4.2 f5 f9

private theorem uDJhFlat76 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
 0  ≤  316136*((8*a+20*ρ-8*τ))+1470912*(H)+314511*(y)-1480734*(τ)+13000*((ucQ76 2 τ))+1562000*(φ)+56791*(i)+224671*(m)-979588*((a%2))+3014490:=by
 let _E:List Int:=[τ,a,y,ρ,H,t,a % 2,ucQ76 2 τ,m,i,φ,τ / 2,t / 2,a / 2,(a + y + ρ - 2 * τ) / 2,0,0,0,0,0,0,0,0,0,ρ / 2]
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have floor0:=info.floor.second lev
 have ze:=info.floor.firstEven (by omega)
 unfold zz at ze
 have f0 := _bfF0 a ρ τ
 have f1 := _bfF1 a y ρ τ
 have f2 := _bfF2 a ρ τ
 have f3 := _bfF3 a
 have f4 := _bfF4 a
 have f5 := _bfF5 ha
 have f6 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ -(2*t-a-H-y) := by clear * - tt0;omega
 have f7 : 0 ≤ a := ha
 have f8 : 0 ≤ τ := ht
 have f9 : 0 ≤ i := hn
 have f10 : 0 ≤ m := mn
 have f11 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ -(τ-2*(τ/2)) := by clear * - dv;omega
 have f12 := _bfDiv2 ρ
 have f13 : 0 ≤ H+1 := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ)+8 := by clear * - d;omega
 have f15 := _bfQ20 τ
 have f16 := _bfQ21 τ
 have f19 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+12 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+11 ∨ 0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+15 := by clear * - hp;omega
 have f23 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)-a ∨ 0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H+(12) := by clear * - pol;omega
 have f24 : 0 ≤ (8*a+20*ρ-8*τ)-a+11 ∨ 0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H+(12) := by clear * - pol;omega
 have f26 : 0 ≤ (8*a+20*ρ-8*τ)+7 ∨ 0 ≤ H-a-1 ∧ 0 ≤ τ-1 := by clear * - d pos;omega
 have f27 : 0 ≤ (8*a+20*ρ-8*τ)-(-3) ∨ 0 ≤ (-5)-(8*a+20*ρ-8*τ) ∨ 0 ≤ τ-(1) ∨ 0 ≤ (-1)-τ ∨ 0 ≤ a-(8) ∨ 0 ≤ (6)-a ∨ 0 ≤ H-5 := by clear * - first;omega
 have f31 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * - ze;omega
 have f32 : 0 ≤ (t)-2*(t/2) ∧ 0 ≤ 1-(t)+2*(t/2) := by clear * -; omega
 have f33 : 0 ≤ φ+t-2*(t/2) := by clear * - floor0;omega
 have f34 : 0 ≤ φ+1 := by clear * - floor0;omega
 have f39 := _bfZ0 (3*a+1)
 have f40 := _bfZ0 (4*a+3*y+4*ρ+1)
 have f41 := _bfZ0 (t+4*τ-y)
 have f42 : 0 ≤ (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ)) ∧ 0 ≤ -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))) := by clear * -; omega
 have f45 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ) ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1) ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1) ∨ 0 ≤ φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y) ∨ 0 ≤ φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ)) ∨ 0 ≤ φ+(a+y+ρ-2*τ) := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).second lev
   simp only[zz,root1,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98 := _bfQ20 τ
 have f110 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ 2*(τ/2)-τ := by clear * - dv; omega
 have f111 := _bfEq0' s.intt
 have f112 : 0 ≤ τ := by exact s.ht
 have f113 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear * - xx;omega
 have f104 := _bfQ23 τ
 have f108 := _bfQ27 τ
 by_contra! bad64
 have bad : 0 ≤ -1-(316136*((8*a+20*ρ-8*τ))+1470912*(H)+314511*(y)-1480734*(τ)+13000*((ucQ76 2 τ))+1562000*(φ)+56791*(i)+224671*(m)-979588*((a%2))+3014490) := by clear * - bad64;omega
 obtain hh0|hh0:=lt_or_ge t 0
 ·exact _c0 _E 0 f13 f19.1 f6.1 f7 hh0
 ·obtain f20|f20:=f20
  ·obtain hh2|hh2:=lt_or_ge (t/2) 0
   ·exact _c3 _E 2 f32.2 hh0 hh2
   ·obtain f26|f26:=f26
    ·obtain hh4|hh4:=lt_or_ge ρ 0
     ·obtain hh5|hh5:=lt_or_ge (ρ/2) 0
      ·obtain hh6|hh6:=lt_or_ge φ 0
       ·obtain hh7|hh7:=lt_or_ge a 2
        ·exact _c0 _E 1 f26 f8 hh4 hh7
        ·obtain hh8|hh8:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
         ·exact _c3 _E 3 f19.1 f20.1 f26 f31.2 hh7 hh8
         ·obtain hh9|hh9:=lt_or_ge (2*a+5*ρ-2*τ) 1
          ·obtain hh10|hh10:=lt_or_ge ρ (-1)
           ·obtain f24|f24:=f24
            ·obtain hh12|hh12:=lt_or_ge t 2
             ·exact _c3 _E 4 f13 f19.1 f26 f6.1 f8 hh10 hh12
             ·obtain hh13|hh13:=lt_or_ge (t/2) 1
              ·exact _c3 _E 5 f32.2 hh12 hh13
              ·obtain hh14|hh14:=lt_or_ge (2*a+5*ρ-2*τ) (-1)
               ·exact _c0 _E 23 f26 hh14
               ·obtain hh15|hh15:=lt_or_ge ((a+y+ρ-2*τ)/2) 2
                ·exact _c3 _E 6 f19.1 f20.1 f26 f31.2 hh10 hh15
                ·obtain hh16|hh16:=lt_or_ge (ρ/2) (-1)
                 ·obtain f27|f27|f27|f27|f27|f27|f27:=f27
                  ·obtain hh18|hh18:=lt_or_ge (a/2) 4
                   ·exact _c3 _E 7 f12.2 f27 f3.1 f4.2 f8 hh16 hh18
                   ·obtain hh19|hh19:=lt_or_ge t 4
                    ·exact _c0 _E 12 f13 f19.1 f3.2 f4.1 f6.1 hh18 hh19
                    ·obtain hh20|hh20:=lt_or_ge (t/2) 2
                     ·exact _c3 _E 8 f32.2 hh19 hh20
                     ·obtain hh21|hh21:=lt_or_ge (a/2) 5
                      ·exact _c9 _E 8 bad f98 f10 f20.1 f20.2 f27 f3.1 f33 f4.2 f6.2 f9 hh20 hh21 hh6
                      ·obtain hh22|hh22:=lt_or_ge H 0
                       ·obtain hh23|hh23:=lt_or_ge (a/2) 6
                        ·obtain hh24|hh24:=lt_or_ge ρ (-4)
                         ·exact _c3 _E 10 f27 f3.1 f4.2 f8 hh23 hh24
                         ·exact _c9 _E 9 bad f98 f10 f20.1 f20.2 f3.2 f33 f6.2 f9 hh20 hh21 hh22 hh24 hh6
                        ·exact _c3 _E 12 f24 f3.2 f4.1 hh23 hh9
                       ·exact _c9 _E 10 bad f98 f10 f19.1 f20.1 f24 f3.2 f34 f4.2 f9 hh21 hh22
                  ·exact _c3 _E 14 f27 hh14
                  ·exact _c0 _E 4 f20.1 f27
                  ·exact _c3 _E 15 f27 f8
                  ·obtain hh18|hh18:=lt_or_ge (a/2) 4
                   ·exact _c3 _E 16 f27 f3.1 f4.2 hh18
                   ·obtain hh19|hh19:=lt_or_ge (t/2) 2
                    ·exact _c3 _E 17 f13 f19.1 f27 f32.2 f6.1 hh19
                    ·obtain hh20|hh20:=lt_or_ge ρ (-4)
                     ·exact _c3 _E 18 f24 f8 hh20 hh9
                     ·exact _c9 _E 11 bad f98 f10 f20.1 f20.2 f24 f33 f4.2 f6.2 f9 hh19 hh20 hh6
                  ·exact _c3 _E 20 f12.2 f26 f27 f8 hh16
                  ·exact _c9 _E 12 bad f98 f10 f19.1 f20.1 f26 f27 f34 f4.2 f9
                 ·exact _c9 _E 13 bad f98 f10 f12.1 f13 f20.2 f31.1 f34 f4.2 f8 f9 hh15 hh16
            ·first | linarith only[bad,f98,f10,f19,f24,f26,f34,f4,f8,f9,hh10] | (unfold ucQ76 ucQ at bad64; split_ifs at bad64 <;> omega)
           ·exact _c9 _E 14 bad f98 f10 f13 f20.2 f31.1 f34 f4.2 f8 f9 hh10 hh8
          ·exact _c9 _E 15 bad f98 f10 f13 f19.1 f20.1 f34 f4.2 f9 hh9
       ·obtain hh7|hh7:=lt_or_ge a 2
        ·exact _c0 _E 1 f26 f8 hh4 hh7
        ·obtain hh8|hh8:=lt_or_ge t 1
         ·exact _c0 _E 2 f13 f19.1 f6.1 hh7 hh8
         ·obtain hh9|hh9:=lt_or_ge (a/2) 1
          ·exact _c0 _E 25 f3.1 f4.2 hh7 hh9
          ·obtain hh10|hh10:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
           ·exact _c9 _E 16 bad f98 f10 f19.1 f20.1 f26 f3.2 f31.2 f6.2 f9 hh10 hh6 hh8 hh9
           ·obtain hh11|hh11:=lt_or_ge (a/2) 2
            ·exact _c9 _E 17 bad f98 f10 f13 f20.2 f3.1 f31.1 f4.2 f8 f9 hh10 hh11 hh6
            ·obtain hh12|hh12:=lt_or_ge t 2
             ·exact _c3 _E 27 f13 f19.1 f3.2 f4.1 f6.1 hh11 hh12
             ·obtain f24|f24:=f24
              ·obtain hh14|hh14:=lt_or_ge (t/2) 1
               ·exact _c3 _E 5 f32.2 hh12 hh14
               ·obtain hh15|hh15:=lt_or_ge a 5
                ·exact _c9 _E 18 bad f98 f10 f20.1 f20.2 f26 f3.2 f6.2 f9 hh11 hh12 hh15 hh6
                ·obtain hh16|hh16:=lt_or_ge ((a+y+ρ-2*τ)/2) 2
                 ·exact _c0 _E 9 f19.1 f20.1 f26 f31.2 hh15 hh16
                 ·obtain hh17|hh17:=lt_or_ge (2*a+5*ρ-2*τ) 0
                  ·obtain f27|f27|f27|f27|f27|f27|f27:=f27
                   ·exact _c3 _E 29 f27 hh17
                   ·exact _c3 _E 30 f20.2 f24 f27 f31.1 f8 hh16
                   ·exact _c0 _E 4 f20.1 f27
                   ·exact _c3 _E 15 f27 f8
                   ·exact _c3 _E 31 f24 f27 hh17
                   ·exact _c9 _E 19 bad f98 f10 f13 f20.2 f27 f31.1 f4.2 f8 f9 hh16 hh6
                   ·exact _c9 _E 20 bad f98 f10 f19.1 f20.1 f26 f27 f4.2 f9 hh6
                  ·exact _c9 _E 21 bad f98 f10 f13 f19.1 f20.1 f4.2 f9 hh17 hh6
              ·exact _c9 _E 22 bad f98 f10 f19.1 f20.1 f24 f26 f3.2 f6.2 f9 hh11 hh12 hh6
      ·exact _c4 _E 4 f12.1 hh4 hh5
     ·exact _c9 _E 23 bad f98 f10 f20.1 f20.2 f34 f4.2 f6.2 f7 f9 hh0 hh4
    ·exact _c0 _E 4 f20.1 f26.2
  ·obtain f26|f26:=f26
   ·obtain hh3|hh3:=lt_or_ge (τ/2) 1
    ·exact _c0 _E 20 f11.2 f20.1 hh3
    ·obtain f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45:=f45
     ·exact _c0 _E 21 f20.1 f45
     ·exact _c1 _E 25 f45 hh0
     ·exact _c4 _E 6 f11.1 f26 f45 f7 hh3
     ·exact _c4 _E 7 f20.1 f20.2 f26 f45 f7
     ·exact _c1 _E 28 f11.1 f19.2 f45 hh0 hh3
     ·exact _c4 _E 8 f11.1 f26 f45 f7 hh0 hh3
     ·obtain hh5|hh5:=lt_or_ge t 2
      ·exact _c9 _E 24 bad f98 f10 f11.1 f13 f19.2 f34 f4.2 f45 f6.1 f9 hh3 hh5
      ·obtain hh6|hh6:=lt_or_ge (t/2) 1
       ·exact _c3 _E 5 f32.2 hh5 hh6
       ·obtain f23|f23|f23:=f23
        ·exact _c0 _E 21 f20.1 f23
        ·obtain hh8|hh8:=lt_or_ge a 4
         ·exact _c9 _E 25 bad f98 f10 f11.1 f19.2 f33 f4.2 f45 f6.2 f9 hh3 hh5 hh6 hh8
         ·obtain hh9|hh9:=lt_or_ge (a/2) 2
          ·exact _c4 _E 11 f3.1 f4.2 hh8 hh9
          ·obtain f21|f21|f21|f21:=f21
           ·exact _c0 _E 21 f20.1 f21
           ·obtain hh11|hh11:=lt_or_ge t 3
            ·exact _c9 _E 26 bad f98 f10 f13 f19.2 f21 f3.2 f33 f45 f6.1 f9 hh11 hh6 hh9
            ·obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
             ·obtain hh13|hh13:=lt_or_ge t 4
              ·obtain hh14|hh14:=lt_or_ge ρ 0
               ·exact _c4 _E 13 f13 f20.2 f23 f31.2 f6.1 hh12 hh13 hh14
               ·exact _c9 _E 27 bad f98 f10 f13 f19.2 f34 f4.2 f45 f6.2 f9 hh11 hh14
              ·exact _c9 _E 28 bad f98 f10 f19.2 f21 f23 f34 f4.2 f45 f6.2 f9 hh13
             ·exact _c9 _E 29 bad f98 f10 f11.1 f13 f19.2 f21 f31.1 f34 f4.2 f9 hh12 hh3
           ·first | linarith only[bad,f98,f10,f11,f13,f21,f33,f34,f4,f6,f9,hh3,hh6] | (unfold ucQ76 ucQ at bad64; split_ifs at bad64 <;> omega)
           ·exact _c9 _E 30 bad f98 f10 f11.1 f13 f19.2 f21 f3.2 f33 f4.2 f6.2 f9 hh3 hh6 hh9
        ·obtain hh8|hh8:=lt_or_ge a 4
         ·exact _c9 _E 25 bad f98 f10 f11.1 f19.2 f33 f4.2 f45 f6.2 f9 hh3 hh5 hh6 hh8
         ·obtain hh9|hh9:=lt_or_ge (a/2) 2
          ·exact _c4 _E 11 f3.1 f4.2 hh8 hh9
          ·obtain hh10|hh10:=lt_or_ge t 3
           ·exact _c9 _E 31 bad f98 f10 f13 f19.2 f23 f3.2 f33 f45 f6.1 f9 hh10 hh6 hh9
           ·obtain hh11|hh11:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
            ·obtain hh12|hh12:=lt_or_ge τ 3
             ·exact _c10 _E 0 bad f98 f10 f20.2 f23 f3.2 f31.2 f34 f9 hh11 hh12 hh8 hh9
             ·obtain hh13|hh13:=lt_or_ge (τ/2) 2
              ·exact _c0 _E 27 f11.2 hh12 hh13
              ·exact _c10 _E 1 bad f98 f10 f11.1 f13 f19.2 f23 f34 f4.2 f45 f9 hh13
            ·exact _c10 _E 2 bad f98 f10 f11.1 f13 f19.2 f23 f31.1 f34 f4.2 f9 hh11 hh3
     ·obtain hh5|hh5:=lt_or_ge ρ 1
      ·obtain f23|f23|f23:=f23
       ·exact _c0 _E 21 f20.1 f23
       ·exact _c10 _E 3 bad f98 f10 f11.1 f13 f19.2 f23 f4.2 f45 f6.2 f9 hh3 hh5
       ·obtain hh7|hh7:=lt_or_ge φ 2
        ·exact _c10 _E 4 bad f98 f10 f11.1 f19.2 f26 f4.2 f45 f6.2 f9 hh3 hh5 hh7
        ·first | linarith only[bad,f98,f10,f11,f20,f23,f26,f4,f9,hh3,hh5,hh7] | (unfold ucQ76 ucQ at bad64; split_ifs at bad64 <;> omega)
      ·exact _c10 _E 5 bad f98 f10 f13 f19.2 f26 f45 f5 f6.2 f7 f9 hh5
     ·exact _c10 _E 6 bad f98 f10 f11.1 f13 f20.2 f26 f4.2 f45 f6.2 f9 hh0 hh3
     ·obtain f24|f24:=f24
      ·obtain f23|f23|f23:=f23
       ·exact _c0 _E 21 f20.1 f23
       ·exact _c10 _E 7 bad f98 f10 f11.1 f13 f19.2 f23 f34 f4.2 f45 f9 hh3
       ·exact _c10 _E 8 bad f98 f10 f11.1 f13 f19.2 f23 f24 f4.2 f45 f9 hh3
      ·exact _c10 _E 9 bad f98 f10 f11.1 f13 f19.2 f24 f26 f4.2 f45 f9 hh3
     ·exact _c10 _E 10 bad f98 f10 f11.1 f13 f19.2 f26 f4.2 f45 f9 hh3
     ·obtain f23|f23|f23:=f23
      ·exact _c0 _E 21 f20.1 f23
      ·obtain hh6|hh6:=lt_or_ge (2*a+5*ρ-2*τ) 1
       ·exact _c10 _E 11 bad f98 f10 f11.1 f13 f19.2 f23 f4.2 f45 f9 hh3 hh6
       ·obtain f21|f21|f21|f21:=f21
        ·exact _c0 _E 21 f20.1 f21
        ·obtain hh8|hh8:=lt_or_ge (a/2) 2
         ·obtain hh9|hh9:=lt_or_ge t 2
          ·exact _c10 _E 12 bad f98 f10 f11.1 f13 f19.2 f4.2 f45 f6.1 f9 hh3 hh6 hh9
          ·exact _c10 _E 13 bad f98 f10 f11.1 f19.2 f23 f3.1 f4.2 f45 f6.2 f9 hh3 hh8 hh9
         ·obtain hh9|hh9:=lt_or_ge ρ 0
          ·exact _c10 _E 14 bad f98 f10 f11.1 f20.2 f21 f23 f34 f4.2 f9 hh3 hh9
          ·exact _c10 _E 15 bad f98 f10 f13 f19.2 f23 f3.2 f4.2 f45 f9 hh8 hh9
        ·exact _c10 _E 16 bad f98 f10 f11.1 f13 f19.2 f21 f34 f4.2 f45 f9 hh3
        ·exact _c10 _E 17 bad f98 f10 f11.1 f13 f19.2 f21 f34 f4.2 f45 f9 hh3
      ·obtain hh6|hh6:=lt_or_ge H 0
       ·obtain hh7|hh7:=lt_or_ge a 1
        ·exact _c10 _E 18 bad f98 f10 f11.1 f13 f19.2 f26 f45 f5 f9 hh3 hh7
        ·obtain hh8|hh8:=lt_or_ge t 1
         ·exact _c5 _E 6 f13 f20.2 f6.1 hh7 hh8
         ·obtain hh9|hh9:=lt_or_ge (a/2) 1
          ·exact _c5 _E 7 f19.2 f3.1 f4.2 f6.2 hh6 hh8 hh9
          ·obtain hh10|hh10:=lt_or_ge a 3
           ·exact _c10 _E 19 bad f98 f10 f11.1 f13 f19.2 f23 f3.2 f45 f9 hh10 hh3 hh9
           ·obtain hh11|hh11:=lt_or_ge t 2
            ·exact _c5 _E 9 f13 f20.2 f6.1 hh10 hh11
            ·obtain hh12|hh12:=lt_or_ge (a/2) 2
             ·exact _c5 _E 10 f19.2 f3.1 f4.2 f6.2 hh11 hh12 hh6
             ·obtain hh13|hh13:=lt_or_ge t 3
              ·exact _c10 _E 20 bad f98 f10 f11.1 f13 f19.2 f23 f3.2 f45 f6.1 f9 hh12 hh13 hh3
              ·exact _c10 _E 21 bad f98 f10 f19.2 f23 f34 f4.2 f45 f6.2 f9 hh13 hh6
       ·obtain hh7|hh7:=lt_or_ge (2*a+5*ρ-2*τ) (-1)
        ·exact _c0 _E 23 f26 hh7
        ·obtain hh8|hh8:=lt_or_ge (a/2) 1
         ·exact _c10 _E 22 bad f98 f10 f11.1 f19.2 f26 f3.1 f4.2 f45 f9 hh3 hh6 hh8
         ·exact _c10 _E 23 bad f98 f10 f11.1 f19.2 f23 f3.2 f4.2 f45 f9 hh3 hh6 hh8
   ·obtain hh3|hh3:=lt_or_ge (τ/2) 1
    ·exact _c0 _E 20 f11.2 f20.1 hh3
    ·obtain f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45:=f45
     ·exact _c0 _E 21 f20.1 f45
     ·exact _c1 _E 25 f45 hh0
     ·exact _c5 _E 15 f11.1 f14 f45 f7 hh3
     ·exact _c5 _E 16 f14 f20.1 f20.2 f45 f7
     ·exact _c5 _E 17 f19.2 f26.1 f26.2 f45 f6.1 f7
     ·exact _c5 _E 18 f14 f20.1 f20.2 f26.1 f45 f6.1 f7
     ·exact _c10 _E 24 bad f98 f10 f14 f19.2 f26.1 f26.2 f34 f4.2 f45 f9
     ·exact _c10 _E 25 bad f98 f10 f11.1 f14 f19.2 f26.1 f45 f5 f6.2 f7 f9 hh3
     ·exact _c10 _E 26 bad f98 f10 f14 f20.1 f20.2 f26.1 f4.2 f45 f6.2 f7 f9
     ·exact _c10 _E 27 bad f98 f10 f14 f19.2 f26.1 f26.2 f4.2 f45 f7 f9
     ·exact _c10 _E 28 bad f98 f10 f14 f19.2 f26.1 f26.2 f4.2 f45 f7 f9
     ·exact _c10 _E 29 bad f98 f10 f14 f19.2 f26.1 f26.2 f4.2 f45 f7 f9

private theorem uDJiFlat76 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
 0  ≤  316136*((8*a+20*ρ-8*τ))+1470912*(H)+314511*(y)-1480734*(τ)+13000*((ucQ76 2 τ))+1562000*(φ)+56791*(i)+224671*(m)-979588*((a%2))-271000*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0:=by
 let _E:List Int:=[τ,a,y,ρ,H,t,a % 2,0,0,0,φ,τ / 2,t / 2,a / 2,0,0,0,0,0,0,0,0,(a + y + ρ - 2 * τ + t) / 2,0,0,(((a + y + ρ - 2 * τ + t) / 2) + t) / 2]
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl
 have hp:=s.umi
 have floor0:=info.floor.second lev
 have ze:=info.floor.firstEven (by omega)
 unfold zz at ze
 have f0 := _bfF0 a ρ τ
 have f1 := _bfF1 a y ρ τ
 have f2 := _bfF2 a ρ τ
 have f3 := _bfF3 a
 have f4 := _bfF4 a
 have f5 := _bfF5 ha
 have f6 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ -(2*t-a-H-y) := by clear * - tt0;omega
 have f7 : 0 ≤ a := ha
 have f8 : 0 ≤ τ := ht
 have f9 : 0 ≤ i := hn
 have f10 : 0 ≤ m := mn
 have f11 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ -(τ-2*(τ/2)) := by clear * - dv;omega
 have f13 : 0 ≤ H := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ) := by clear * - d;omega
 have f15 := _bfQ20 τ
 have f16 := _bfQ21 τ
 have f19 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+(-4) ∨ 0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+3 ∨ 0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+5 := by clear * - hp;omega
 have f22 : 0 ≤ τ-1 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a+0 := by clear * - pol;omega
 have f26 : 0 ≤ -a ∧ 0 ≤ -(if (1:ℤ) ≤ a then (1:ℤ) else 0) ∨ 0 ≤ a-1 ∧ 0 ≤ (if (1:ℤ) ≤ a then (1:ℤ) else 0)-1 ∧ 0 ≤ 1-(if (1:ℤ) ≤ a then (1:ℤ) else 0) := by split_ifs <;> omega
 have f27 : 0 ≤ 1-(if (1:ℤ) ≤ a then (1:ℤ) else 0) := by split_ifs <;> omega
 have f28 : 0 ≤ (8*a+20*ρ-8*τ)-1 ∨ 0 ≤ -τ ∨ 0 ≤ H-a-1 := by clear * - pos d;omega
 have f35 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * - ze;omega
 have f36 : 0 ≤ (t)-2*(t/2) ∧ 0 ≤ 1-(t)+2*(t/2) := by clear * -; omega
 have f37 : 0 ≤ φ+t-2*(t/2) := by clear * - floor0;omega
 have f38 : 0 ≤ φ+1 := by clear * - floor0;omega
 have f39 : 0 ≤ ((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2) ∧ 0 ≤ 1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2) := by clear * -; omega
 have f40 : 0 ≤ ((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2) ∧ 0 ≤ -(((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)) := by clear * -; omega
 have f42 : 0 ≤ (((a+y+ρ-2*τ+t)/2)+t)-2*(((a+y+ρ-2*τ+t)/2+t)/2) ∧ 0 ≤ 1-(((a+y+ρ-2*τ+t)/2)+t)+2*(((a+y+ρ-2*τ+t)/2+t)/2) := by clear * -; omega
 have f43 := _bfZ0 (3*a+1)
 have f44 := _bfZ0 (4*a+3*y+4*ρ+1)
 have f45 := _bfZ0 (t+4*τ-y)
 have f46 : 0 ≤ (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ)) ∧ 0 ≤ -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))) := by clear * -; omega
 have f48 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ)+t ∨ 0 ≤ 2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.2
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f49 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ) ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1) ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1) ∨ 0 ≤ φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y) ∨ 0 ≤ φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ)) ∨ 0 ≤ φ+(a+y+ρ-2*τ) := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).second lev
   simp only[zz,root1,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98 := _bfQ20 τ
 have f110 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ 2*(τ/2)-τ := by clear * - dv; omega
 have f111 := _bfEq0' s.intt
 have f112 : 0 ≤ τ := by exact s.ht
 have f113 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear * - xx;omega
 have f104 := _bfQ23 τ
 have f108 := _bfQ27 τ
 by_contra! bad64
 have bad : 0 ≤ -1-(316136*((8*a+20*ρ-8*τ))+1470912*(H)+314511*(y)-1480734*(τ)+13000*((ucQ76 2 τ))+1562000*(φ)+56791*(i)+224671*(m)-979588*((a%2))-271000*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0) := by clear * - bad64;omega
 obtain f26|f26:=f26
 ·obtain hh1|hh1:=lt_or_ge φ 0
  ·obtain hh2|hh2:=lt_or_ge (t/2) 0
   ·exact _c5 _E 25 f13 f19.1 f36.2 f6.1 f7 hh2
   ·obtain f20|f20:=f20
    ·linarith only[bad,f98,f10,f14,f20,f26,f37,f5,f6,f9,hh1,hh2]
    ·obtain hh4|hh4:=lt_or_ge (τ/2) 1
     ·exact _c0 _E 20 f11.2 f20.1 hh4
     ·obtain f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49:=f49
      ·exact _c0 _E 21 f20.1 f49
      ·exact _c5 _E 26 f13 f20.2 f49 f6.1 f7
      ·exact _c5 _E 27 f11.1 f14 f49 f7 hh4
      ·exact _c5 _E 28 f14 f20.1 f20.2 f49 f7
      ·exact _c5 _E 29 f11.1 f19.2 f37 f49 hh1 hh2 hh4
      ·exact _c5 _E 30 f11.1 f14 f37 f49 f7 hh1 hh2 hh4
      ·linarith only[bad,f98,f10,f11,f19,f26,f37,f4,f49,f6,f9,hh1,hh2,hh4]
      ·linarith only[bad,f98,f10,f11,f14,f19,f26,f49,f5,f6,f7,f9,hh1,hh4]
      ·linarith only[bad,f98,f10,f11,f14,f20,f26,f4,f49,f6,f7,f9,hh1,hh4]
      ·linarith only[bad,f98,f10,f11,f19,f26,f37,f4,f49,f6,f9,hh1,hh2,hh4]
      ·exact _c5 _E 31 f11.1 f19.2 f49 hh1 hh4
      ·linarith only[bad,f98,f10,f11,f19,f26,f37,f4,f49,f6,f9,hh1,hh2,hh4]
  ·obtain f20|f20:=f20
   ·linarith only[bad,f98,f10,f13,f14,f19,f20,f26,f5,f9,hh1]
   ·obtain f28|f28|f28:=f28
    ·obtain f21|f21|f21|f21:=f21
     ·exact _c0 _E 21 f20.1 f21
     ·obtain hh5|hh5:=lt_or_ge t 1
      ·exact _c6 _E 0 f13 f20.2 f6.1 f7 hh5
      ·obtain hh6|hh6:=lt_or_ge τ 2
       ·linarith only[bad,f98,f10,f19,f26,f28,f5,f6,f9,hh1,hh5,hh6]
       ·obtain f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49:=f49
        ·exact _c0 _E 21 f20.1 f49
        ·exact _c6 _E 1 f49 hh5
        ·exact _c6 _E 2 f28 f49 f7 hh6
        ·exact _c6 _E 3 f20.1 f20.2 f28 f49 f7
        ·exact _c6 _E 4 f19.2 f49 hh5 hh6
        ·exact _c6 _E 5 f28 f49 f7 hh5 hh6
        ·linarith only[bad,f98,f10,f19,f26,f4,f49,f6,f9,hh1,hh5,hh6]
        ·obtain hh8|hh8:=lt_or_ge ((a+y+ρ-2*τ+t)/2) 0
         ·obtain f48|f48|f48|f48|f48|f48|f48|f48:=f48
          ·exact _c0 _E 21 f20.1 f48
          ·exact _c6 _E 1 f48 hh5
          ·exact _c6 _E 2 f28 f48 f7 hh6
          ·exact _c6 _E 3 f20.1 f20.2 f28 f48 f7
          ·exact _c6 _E 4 f19.2 f48 hh5 hh6
          ·exact _c6 _E 5 f28 f48 f7 hh5 hh6
          ·linarith only[bad,f98,f10,f19,f26,f28,f48,f5,f6,f9,hh1,hh6]
          ·obtain hh10|hh10:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
           ·linarith only[bad,f98,f10,f19,f26,f28,f35,f49,f5,f6,f9,hh10,hh5]
           ·linarith only[bad,f98,f10,f19,f26,f35,f5,f6,f9,hh1,hh10,hh5,hh6]
         ·linarith only[bad,f98,f10,f19,f26,f28,f39,f5,f6,f9,hh1,hh6,hh8]
        ·linarith only[bad,f98,f10,f19,f26,f28,f4,f49,f6,f9,hh5,hh6]
        ·linarith only[bad,f98,f10,f19,f26,f28,f4,f49,f6,f9,hh5,hh6]
        ·linarith only[bad,f98,f10,f19,f26,f28,f4,f49,f6,f9,hh5,hh6]
        ·linarith only[bad,f98,f10,f19,f26,f28,f4,f49,f6,f9,hh5,hh6]
     ·linarith only[bad,f98,f10,f13,f20,f21,f26,f4,f7,f9,hh1]
     ·linarith only[bad,f98,f10,f13,f20,f21,f26,f4,f7,f9,hh1]
    ·exact _c0 _E 21 f20.1 f28
    ·obtain hh4|hh4:=lt_or_ge ρ 1
     ·linarith only[f14,f20,f26,hh4]
     ·obtain f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49:=f49
      ·exact _c0 _E 21 f20.1 f49
      ·exact _c5 _E 26 f13 f20.2 f49 f6.1 f7
      ·linarith only[bad,f98,f10,f20,f26,f28,f49,f5,f7,f9,hh1,hh4]
      ·exact _c1 _E 27 f20.2 f49 f7 hh4
      ·linarith only[bad,f98,f10,f19,f26,f28,f49,f5,f6,f7,f9,hh1,hh4]
      ·linarith only[bad,f98,f10,f20,f26,f28,f49,f5,f6,f7,f9,hh1,hh4]
      ·linarith only[bad,f98,f10,f19,f26,f28,f49,f5,f7,f9,hh1,hh4]
      ·obtain hh6|hh6:=lt_or_ge (t+4*τ-y) 9
       ·linarith only[bad,f98,f10,f19,f26,f28,f49,f5,f6,f7,f9,hh4,hh6]
       ·obtain hh7|hh7:=lt_or_ge φ 1
        ·linarith only[bad,f98,f10,f19,f26,f28,f49,f5,f6,f7,f9,hh4,hh7]
        ·obtain hh8|hh8:=lt_or_ge τ 3
         ·linarith only[bad,f98,f10,f13,f20,f26,f5,f7,f9,hh4,hh7,hh8]
         ·linarith only[bad,f98,f10,f14,f19,f26,f28,f49,f5,f6,f7,f9,hh8]
      ·linarith only[bad,f98,f10,f14,f20,f26,f28,f49,f5,f6,f7,f9,hh4]
      ·linarith only[bad,f98,f10,f19,f26,f28,f49,f5,f7,f9,hh1,hh4]
      ·linarith only[bad,f98,f10,f19,f26,f28,f49,f5,f7,f9,hh1,hh4]
      ·linarith only[bad,f98,f10,f14,f19,f26,f28,f49,f5,f7,f9,hh4]
 ·obtain hh1|hh1:=lt_or_ge t 1
  ·linarith only[f13,f19,f26,f6,hh1]
  ·obtain f20|f20:=f20
   ·obtain hh3|hh3:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
    ·linarith only[f14,f19,f20,f26,f35,hh3]
    ·obtain hh4|hh4:=lt_or_ge a 3
     ·linarith only[bad,f98,f10,f20,f27,f35,f38,f4,f6,f8,f9,hh1,hh3,hh4]
     ·obtain hh5|hh5:=lt_or_ge t 2
      ·exact _c6 _E 6 f13 f19.1 f6.1 hh4 hh5
      ·obtain hh6|hh6:=lt_or_ge (t/2) 1
       ·exact _c3 _E 5 f36.2 hh5 hh6
       ·obtain f22|f22:=f22
        ·exact _c0 _E 4 f20.1 f22
        ·obtain hh8|hh8:=lt_or_ge (a/2) 2
         ·linarith only[bad,f98,f10,f14,f20,f27,f3,f37,f4,f6,f9,hh5,hh6,hh8]
         ·obtain hh9|hh9:=lt_or_ge (a+y+ρ-2*τ) 4
          ·linarith only[bad,f98,f10,f13,f19,f20,f22,f27,f3,f37,f6,f9,hh6,hh8,hh9]
          ·obtain hh10|hh10:=lt_or_ge (2*a+5*ρ-2*τ) 2
           ·exact _c6 _E 7 f20.2 f22 f8 hh10 hh9
           ·obtain hh11|hh11:=lt_or_ge (((a+y+ρ-2*τ+t)/2+t)/2) 3
            ·linarith only[bad,f98,f10,f13,f20,f27,f37,f39,f4,f42,f6,f8,f9,hh11,hh6,hh9]
            ·obtain hh12|hh12:=lt_or_ge (a/2) 3
             ·linarith only[bad,f98,f10,f20,f22,f27,f3,f37,f39,f4,f42,f6,f9,hh11,hh12,hh6]
             ·obtain hh13|hh13:=lt_or_ge t 4
              ·linarith only[bad,f98,f10,f13,f19,f20,f22,f27,f3,f38,f6,f9,hh12,hh13]
              ·obtain hh14|hh14:=lt_or_ge (a/2) 4
               ·linarith only[bad,f98,f10,f20,f22,f27,f3,f38,f4,f6,f9,hh13,hh14]
               ·obtain hh15|hh15:=lt_or_ge t 5
                ·linarith only[bad,f98,f10,f13,f19,f20,f22,f27,f3,f38,f6,f9,hh14,hh15]
                ·linarith only[bad,f98,f10,f13,f20,f22,f27,f38,f4,f6,f9,hh15]
   ·obtain f28|f28|f28:=f28
    ·obtain f21|f21|f21|f21:=f21
     ·exact _c0 _E 21 f20.1 f21
     ·obtain hh5|hh5:=lt_or_ge (τ/2) 1
      ·exact _c0 _E 20 f11.2 f20.1 hh5
      ·obtain f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49:=f49
       ·exact _c0 _E 21 f20.1 f49
       ·exact _c6 _E 1 f49 hh1
       ·linarith only[f11,f26,f28,f49,hh5]
       ·linarith only[f11,f20,f26,f28,f49,hh5]
       ·exact _c6 _E 10 f11.1 f19.2 f49 hh1 hh5
       ·linarith only[f11,f13,f20,f21,f26,f49,f6,hh5]
       ·obtain hh7|hh7:=lt_or_ge (a/2) 1
        ·linarith only[bad,f98,f10,f11,f13,f19,f27,f3,f38,f4,f49,f9,hh5,hh7]
        ·obtain hh8|hh8:=lt_or_ge (((a+y+ρ-2*τ+t)/2+t)/2) 1
         ·exact _c6 _E 11 f13 f20.2 f3.2 f39.2 f4.1 f42.2 f49 f6.1 hh7 hh8
         ·obtain hh9|hh9:=lt_or_ge a 3
          ·linarith only[bad,f98,f10,f11,f13,f19,f27,f3,f38,f49,f9,hh5,hh7,hh9]
          ·obtain hh10|hh10:=lt_or_ge (t/2) 1
           ·exact _c6 _E 12 f13 f20.2 f36.2 f6.1 hh10 hh9
           ·first | linarith only[bad,f98,f10,f19,f21,f27,f37,f38,f4,f49,f6,f9,hh10,hh9] | (unfold ucQ76 ucQ at bad64; split_ifs at bad64 <;> omega)
       ·obtain hh7|hh7:=lt_or_ge (((a+y+ρ-2*τ+t)/2+t)/2) 1
        ·obtain f48|f48|f48|f48|f48|f48|f48|f48:=f48
         ·exact _c0 _E 21 f20.1 f48
         ·exact _c6 _E 1 f48 hh1
         ·linarith only[f13,f20,f21,f26,f39,f42,f48,f6,hh7]
         ·linarith only[f13,f20,f21,f26,f39,f42,f48,f6,hh7]
         ·exact _c6 _E 10 f11.1 f19.2 f48 hh1 hh5
         ·linarith only[f13,f20,f21,f26,f39,f42,f48,f6,hh7]
         ·obtain hh9|hh9:=lt_or_ge t 2
          ·linarith only[bad,f98,f10,f11,f13,f19,f27,f4,f48,f49,f6,f9,hh5,hh9]
          ·linarith only[bad,f98,f10,f19,f26,f27,f28,f39,f4,f42,f49,f6,f9,hh7,hh9]
         ·obtain hh9|hh9:=lt_or_ge τ 3
          ·obtain hh10|hh10:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
           ·linarith only[f20,f26,f28,f35,hh10,hh9]
           ·linarith only[bad,f98,f10,f11,f13,f19,f27,f35,f38,f4,f42,f48,f6,f9,hh10,hh5,hh7]
          ·linarith only[bad,f98,f10,f19,f21,f26,f27,f4,f42,f48,f49,f6,f9,hh7,hh9]
        ·obtain hh8|hh8:=lt_or_ge ρ 1
         ·linarith only[bad,f98,f10,f11,f19,f21,f27,f28,f4,f49,f6,f9,hh5,hh8]
         ·linarith only[bad,f98,f10,f19,f26,f27,f38,f39,f4,f42,f49,f6,f9,hh7,hh8]
       ·linarith only[bad,f98,f10,f11,f20,f21,f26,f27,f28,f4,f49,f6,f9,hh5]
       ·linarith only[bad,f98,f10,f11,f13,f19,f21,f26,f27,f4,f49,f9,hh5]
       ·linarith only[bad,f98,f10,f11,f13,f19,f21,f26,f27,f4,f49,f9,hh5]
       ·linarith only[bad,f98,f10,f11,f13,f19,f21,f26,f27,f4,f49,f9,hh5]
     ·linarith only[bad,f98,f10,f13,f20,f21,f26,f27,f38,f4,f9]
     ·linarith only[bad,f98,f10,f13,f20,f21,f26,f27,f38,f4,f9]
    ·exact _c0 _E 21 f20.1 f28
    ·obtain hh4|hh4:=lt_or_ge (τ/2) 1
     ·exact _c0 _E 20 f11.2 f20.1 hh4
     ·obtain f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49:=f49
      ·exact _c0 _E 21 f20.1 f49
      ·exact _c6 _E 1 f49 hh1
      ·linarith only[f11,f14,f26,f49,hh4]
      ·linarith only[f11,f14,f20,f26,f49,hh4]
      ·linarith only[f11,f19,f26,f28,f49,f6,hh4]
      ·linarith only[f11,f14,f20,f26,f28,f49,f6,hh4]
      ·linarith only[bad,f98,f10,f11,f14,f19,f27,f28,f38,f4,f49,f9,hh4]
      ·obtain hh6|hh6:=lt_or_ge ρ 1
       ·linarith only[bad,f98,f10,f11,f14,f19,f27,f28,f4,f49,f6,f9,hh4,hh6]
       ·linarith only[bad,f98,f10,f14,f19,f26,f27,f28,f4,f49,f6,f9,hh6]
      ·linarith only[bad,f98,f10,f11,f14,f20,f26,f27,f28,f4,f49,f6,f9,hh4]
      ·linarith only[bad,f98,f10,f11,f14,f19,f26,f27,f28,f4,f49,f9,hh4]
      ·linarith only[bad,f98,f10,f11,f14,f19,f26,f27,f28,f4,f49,f9,hh4]
      ·linarith only[bad,f98,f10,f11,f14,f19,f26,f27,f28,f4,f49,f9,hh4]

private theorem uDJjFlat76 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
 0  ≤  316136*((8*a+20*ρ-8*τ))+1470912*(H)+314511*(y)-1480734*(τ)+13000*((ucQ76 2 τ))+1562000*(φ)+56791*(i)+224671*(m)-979588*((a%2))-3936928:=by
 let _E:List Int:=[τ,a,y,ρ,H,t,a % 2,ucQ76 2 τ,m,i,φ,τ / 2,0,0,(a + y + ρ - 2 * τ) / 2]
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have floor0:=info.floor.second lev
 have f0 := _bfF0 a ρ τ
 have f1 := _bfF1 a y ρ τ
 have f4 := _bfF4 a
 have f5 := _bfF5 ha
 have f6 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ -(2*t-a-H-y) := by clear * - tt0;omega
 have f9 : 0 ≤ i := hn
 have f10 : 0 ≤ m := mn
 have f11 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ -(τ-2*(τ/2)) := by clear * - dv;omega
 have f13 : 0 ≤ H := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ)-16 := by clear * - d;omega
 have f15 := _bfQ20 τ
 have f16 := _bfQ21 τ
 have f19 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f22 : 0 ≤ a-1 ∧ 0 ≤ -(a-1) := by clear * - sim;omega
 have f27 : 0 ≤ φ+1 := by clear * - floor0;omega
 have f32 := _bfZ0 (3*a+1)
 have f33 := _bfZ0 (4*a+3*y+4*ρ+1)
 have f34 := _bfZ0 (t+4*τ-y)
 have f35 : 0 ≤ (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ)) ∧ 0 ≤ -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))) := by clear * -; omega
 have f38 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ) ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1) ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1) ∨ 0 ≤ φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y) ∨ 0 ≤ φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ)) ∨ 0 ≤ φ+(a+y+ρ-2*τ) := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).second lev
   simp only[zz,root1,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98 := _bfQ20 τ
 have f110 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ 2*(τ/2)-τ := by clear * - dv; omega
 have f111 := _bfEq0' s.intt
 have f112 : 0 ≤ τ := by exact s.ht
 have f113 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear * - xx;omega
 have f104 := _bfQ23 τ
 have f108 := _bfQ27 τ
 by_contra! bad64
 have bad : 0 ≤ -1-(316136*((8*a+20*ρ-8*τ))+1470912*(H)+314511*(y)-1480734*(τ)+13000*((ucQ76 2 τ))+1562000*(φ)+56791*(i)+224671*(m)-979588*((a%2))-3936928) := by clear * - bad64;omega
 obtain hh0|hh0:=lt_or_ge t 1
 ·exact _c10 _E 30 f13 f19.1 f22.1 f6.1 hh0
 ·obtain f20|f20:=f20
  ·exact _c10 _E 31 bad f98 f10 f14 f20.1 f20.2 f22.2 f27 f4.2 f6.2 f9 hh0
  ·obtain hh2|hh2:=lt_or_ge (τ/2) 1
   ·exact _c0 _E 20 f11.2 f20.1 hh2
   ·obtain f38|f38|f38|f38|f38|f38|f38|f38|f38|f38|f38|f38:=f38
    ·exact _c0 _E 21 f20.1 f38
    ·exact _c6 _E 1 f38 hh0
    ·exact _c11 _E 0 f11.1 f14 f22.1 f38 hh2
    ·exact _c11 _E 1 f14 f20.1 f20.2 f22.1 f38
    ·exact _c6 _E 10 f11.1 f19.2 f38 hh0 hh2
    ·exact _c11 _E 2 f11.1 f14 f22.1 f38 hh0 hh2
    ·exact _c11 _E 3 bad f98 f10 f11.1 f13 f19.2 f22.2 f27 f38 f4.2 f9 hh2
    ·obtain hh4|hh4:=lt_or_ge H 1
     ·obtain hh5|hh5:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
      ·obtain hh6|hh6:=lt_or_ge ρ 2
       ·exact _c11 _E 4 f11.1 f14 f22.2 hh2 hh6
       ·exact _c11 _E 5 bad f98 f10 f13 f14 f19.2 f22.1 f38 f4.2 f6.2 f9 hh6
      ·exact _c11 _E 6 bad f98 f10 f11.1 f113.1 f13 f19.2 f22.2 f27 f4.2 f9 hh2 hh5
     ·obtain hh5|hh5:=lt_or_ge t 2
      ·exact _c11 _E 7 f20.2 f22.1 f6.1 hh4 hh5
      ·obtain hh6|hh6:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
       ·exact _c11 _E 8 bad f98 f10 f113.2 f14 f19.2 f22.1 f38 f4.2 f6.2 f9 hh5 hh6
       ·exact _c11 _E 9 bad f98 f10 f11.1 f113.1 f19.2 f22.2 f27 f4.2 f6.2 f9 hh2 hh5 hh6
    ·exact _c11 _E 10 bad f98 f10 f13 f14 f20.1 f20.2 f22.1 f38 f4.2 f6.2 f9
    ·exact _c11 _E 11 bad f98 f10 f11.1 f13 f14 f19.2 f22.2 f38 f4.2 f9 hh2
    ·exact _c11 _E 12 bad f98 f10 f11.1 f13 f14 f19.2 f38 f4.2 f9 hh2
    ·obtain hh4|hh4:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
     ·obtain hh5|hh5:=lt_or_ge ρ 2
      ·exact _c11 _E 4 f11.1 f14 f22.2 hh2 hh5
      ·exact _c11 _E 13 bad f98 f10 f13 f14 f19.2 f22.1 f38 f4.2 f9 hh5
     ·exact _c11 _E 6 bad f98 f10 f11.1 f113.1 f13 f19.2 f22.2 f27 f4.2 f9 hh2 hh4

private theorem uDJkFlat76 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
 0  ≤  316136*((8*a+20*ρ-8*τ))+1470912*(H)+314511*(y)-1480734*(τ)+13000*((ucQ76 2 τ))+1562000*(φ)+56791*(i)+224671*(m)-979588*((a%2))+0:=by
 let _E:List Int:=[τ,a,y,ρ,H,t,a % 2,ucQ76 2 τ,m,i,φ,τ / 2,t / 2,a / 2,(a + y + ρ - 2 * τ) / 2,0,0,0,0,0,0,0,0,0,ρ / 2]
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have ext0:=s.uuO
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have floor0:=info.floor.second lev
 have ze:=info.floor.firstEven (by omega)
 unfold zz at ze
 have f0 := _bfF0 a ρ τ
 have f1 := _bfF1 a y ρ τ
 have f2 := _bfF2 a ρ τ
 have f3 := _bfF3 a
 have f4 := _bfF4 a
 have f5 := _bfF5 ha
 have f6 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ -(2*t-a-H-y) := by clear * - tt0;omega
 have f7 : 0 ≤ a := ha
 have f8 : 0 ≤ τ := ht
 have f9 : 0 ≤ i := hn
 have f10 : 0 ≤ m := mn
 have f11 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ -(τ-2*(τ/2)) := by clear * - dv;omega
 have f12 := _bfDiv2 ρ
 have f13 : 0 ≤ H := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ) := by clear * - d;omega
 have f15 := _bfQ20 τ
 have f16 := _bfQ21 τ
 have f19 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - yl yh;omega
 have f20 : 0 ≤ -τ ∨ 0 ≤ -y := by clear * - yu;omega
 have f22 : 0 ≤ (8*a+20*ρ-8*τ)-a+3*y ∨ 0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H := by clear * - pol;omega
 have f24 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)-1 ∨ 0 ≤ -(a%2) ∨ 0 ≤ -ρ-2 ∧ 0 ≤ 3*a-8*τ := by clear * - pos d;omega
 have f28 : 0 ≤ τ-(2) ∨ 0 ≤ (0)-τ ∨ 0 ≤ (8*a+20*ρ-8*τ)-(5) ∨ 0 ≤ (3)-(8*a+20*ρ-8*τ) ∨ 0 ≤ H-1 := by clear * - e1 mh;omega
 have f30 : 0 ≤ (8*a+20*ρ-8*τ)-1 ∨ 0 ≤ τ-1 ∨ 0 ≤ -a := by have hn70:=s.ht;clear * - d e0 hn70;omega
 have f31 : 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a-4*y ∨ 0 ≤ (8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H ∨ 0 ≤ (8*a+20*ρ-8*τ)+5*y-3*a-32*τ := by clear * - ext0;omega
 have f33 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * - ze;omega
 have f34 : 0 ≤ (t)-2*(t/2) ∧ 0 ≤ 1-(t)+2*(t/2) := by clear * -; omega
 have f35 : 0 ≤ φ+t-2*(t/2) := by clear * - floor0;omega
 have f36 : 0 ≤ φ+1 := by clear * - floor0;omega
 have f37 : 0 ≤ ((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2) ∧ 0 ≤ 1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2) := by clear * -; omega
 have f41 := _bfZ0 (3*a+1)
 have f42 := _bfZ0 (4*a+3*y+4*ρ+1)
 have f43 := _bfZ0 (t+4*τ-y)
 have f44 : 0 ≤ (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ)) ∧ 0 ≤ -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))) := by clear * -; omega
 have f47 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ) ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1) ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1) ∨ 0 ≤ φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y) ∨ 0 ≤ φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ)) ∨ 0 ≤ φ+(a+y+ρ-2*τ) := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).second lev
   simp only[zz,root1,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98 := _bfQ20 τ
 have f110 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ 2*(τ/2)-τ := by clear * - dv; omega
 have f111 := _bfEq0' s.intt
 have f112 : 0 ≤ τ := by exact s.ht
 have f113 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear * - xx;omega
 have f104 := _bfQ23 τ
 have f108 := _bfQ27 τ
 by_contra! bad64
 have bad : 0 ≤ -1-(316136*((8*a+20*ρ-8*τ))+1470912*(H)+314511*(y)-1480734*(τ)+13000*((ucQ76 2 τ))+1562000*(φ)+56791*(i)+224671*(m)-979588*((a%2))+0) := by clear * - bad64;omega
 obtain hh0|hh0:=lt_or_ge φ 0
 ·obtain hh1|hh1:=lt_or_ge (t/2) 0
  ·exact _c5 _E 25 f13 f19.1 f34.2 f6.1 f7 hh1
  ·obtain f30|f30|f30:=f30
   ·obtain hh3|hh3:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
    ·obtain hh4|hh4:=lt_or_ge (2*a+5*ρ-2*τ) 2
     ·obtain hh5|hh5:=lt_or_ge τ 1
      ·exact _c11 _E 14 f19.1 f30 f33.2 f7 hh3 hh5
      ·obtain f20|f20:=f20
       ·exact _c11 _E 15 f20 hh5
       ·obtain f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47:=f47
        ·exact _c11 _E 15 f47 hh5
        ·exact _c11 _E 16 f13 f19.1 f47 f6.1 f7
        ·exact _c11 _E 17 bad f98 f10 f20 f30 f35 f47 f5 f6.2 f9 hh0 hh1 hh5
        ·exact _c11 _E 18 bad f98 f10 f19.1 f30 f35 f47 f5 f6.2 f9 hh0 hh1 hh5
        ·exact _c11 _E 19 f20 f35 f47 hh0 hh1 hh5
        ·exact _c11 _E 20 bad f98 f10 f20 f30 f35 f47 f5 f6.2 f9 hh0 hh1 hh5
        ·obtain f22|f22:=f22
         ·obtain f31|f31|f31:=f31
          ·obtain hh10|hh10:=lt_or_ge (τ/2) 1
           ·exact _c11 _E 21 f11.2 hh10 hh5
           ·exact _c11 _E 22 f11.1 f20 f22 f47 hh10 hh4
          ·exact _c11 _E 23 bad f98 f10 f13 f20 f31 f36 f4.2 f47 f9 hh5
          ·exact _c11 _E 24 bad f98 f10 f13 f20 f31 f36 f4.2 f47 f9 hh5
         ·obtain hh9|hh9:=lt_or_ge (τ/2) 1
          ·exact _c11 _E 25 f11.2 hh5 hh9
          ·exact _c11 _E 26 bad f98 f10 f11.1 f20 f22 f36 f4.2 f47 f9 hh4 hh9
        ·exact _c11 _E 27 bad f98 f10 f20 f30 f35 f47 f5 f6.2 f9 hh0 hh1 hh5
        ·exact _c11 _E 28 bad f98 f10 f19.1 f30 f4.2 f47 f5 f6.2 f9 hh0 hh5
        ·exact _c11 _E 29 f20 f33.2 f47 hh0 hh3 hh5
        ·exact _c11 _E 30 f20 f47 hh0 hh5
        ·exact _c11 _E 31 f33.2 f47 hh0 hh3
     ·obtain f20|f20:=f20
      ·exact _c12 _E 0 f19.1 f20 f30 f33.2 f7 hh3
      ·obtain f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47:=f47
       ·exact _c12 _E 1 f19.1 f30 f33.2 f47 f7 hh3
       ·exact _c11 _E 16 f13 f19.1 f47 f6.1 f7
       ·exact _c12 _E 2 bad f98 f10 f13 f19.1 f35 f36 f4.2 f47 f6.2 f9 hh1 hh4
       ·exact _c12 _E 3 bad f98 f10 f19.1 f35 f4.2 f47 f5 f6.2 f9 hh0 hh1 hh4
       ·exact _c12 _E 4 bad f98 f10 f13 f20 f35 f36 f4.2 f47 f9 hh1 hh4
       ·exact _c12 _E 5 bad f98 f10 f13 f20 f35 f36 f4.2 f47 f6.2 f9 hh1 hh4
       ·obtain hh7|hh7:=lt_or_ge (τ/2) 1
        ·exact _c12 _E 6 f11.2 f19.1 f30 f33.2 f7 hh3 hh7
        ·obtain f31|f31|f31:=f31
         ·obtain hh9|hh9:=lt_or_ge t 3
          ·obtain hh10|hh10:=lt_or_ge (a/2) 2
           ·exact _c12 _E 7 bad f98 f10 f11.1 f13 f20 f3.1 f36 f4.2 f47 f9 hh10 hh7
           ·exact _c12 _E 8 bad f98 f10 f11.1 f13 f20 f3.2 f36 f47 f6.1 f9 hh10 hh7 hh9
          ·exact _c12 _E 9 bad f98 f10 f11.1 f20 f31 f36 f4.2 f47 f6.2 f9 hh7 hh9
         ·exact _c12 _E 10 bad f98 f10 f11.1 f13 f20 f31 f36 f4.2 f47 f9 hh7
         ·exact _c12 _E 11 bad f98 f10 f11.1 f13 f20 f31 f36 f4.2 f47 f9 hh7
       ·exact _c12 _E 12 bad f98 f10 f13 f20 f35 f4.2 f47 f6.2 f9 hh0 hh1 hh4
       ·exact _c12 _E 13 bad f98 f10 f13 f19.1 f35 f36 f4.2 f47 f6.2 f9 hh1 hh4
       ·exact _c12 _E 14 bad f98 f10 f20 f33.2 f35 f4.2 f47 f6.2 f9 hh0 hh1 hh3 hh4
       ·exact _c12 _E 15 bad f98 f10 f20 f33.2 f35 f4.2 f47 f6.2 f9 hh0 hh1 hh3 hh4
       ·exact _c11 _E 31 f33.2 f47 hh0 hh3
    ·obtain hh4|hh4:=lt_or_ge (2*a+5*ρ-2*τ) 2
     ·obtain hh5|hh5:=lt_or_ge t 2
      ·exact _c12 _E 16 bad f98 f10 f13 f19.2 f33.1 f36 f4.2 f6.1 f8 f9 hh3 hh5
      ·obtain hh6|hh6:=lt_or_ge (t/2) 1
       ·exact _c3 _E 5 f34.2 hh5 hh6
       ·obtain f31|f31|f31:=f31
        ·exact _c12 _E 17 bad f98 f10 f30 f31 f33.1 f35 f36 f4.2 f6.2 f7 f9 hh3 hh6
        ·obtain hh8|hh8:=lt_or_ge (2*a+5*ρ-2*τ) 1
         ·exact _c12 _E 18 f30 hh8
         ·obtain hh9|hh9:=lt_or_ge ρ (-1)
          ·obtain hh10|hh10:=lt_or_ge a 6
           ·exact _c12 _E 19 f30 f8 hh10 hh9
           ·obtain hh11|hh11:=lt_or_ge (a+y+ρ-2*τ) 5
            ·exact _c12 _E 20 f13 f31 f8 hh10 hh11 hh4
            ·obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ)/2) 3
             ·exact _c12 _E 21 f13 f31 f33.2 f8 hh10 hh12 hh4
             ·exact _c12 _E 22 f13 f19.2 f31 f33.1 f8 hh12 hh4
          ·exact _c12 _E 23 bad f98 f10 f19.2 f31 f35 f4.2 f6.2 f9 hh0 hh4 hh6 hh9
        ·exact _c12 _E 24 bad f98 f10 f13 f19.2 f31 f35 f4.2 f6.2 f8 f9 hh0 hh6
     ·obtain hh5|hh5:=lt_or_ge ρ 0
      ·obtain hh6|hh6:=lt_or_ge a 4
       ·exact _c12 _E 25 f8 hh4 hh5 hh6
       ·obtain hh7|hh7:=lt_or_ge (a/2) 2
        ·exact _c4 _E 11 f3.1 f4.2 hh6 hh7
        ·obtain hh8|hh8:=lt_or_ge t 3
         ·exact _c12 _E 26 bad f98 f10 f13 f19.1 f3.2 f36 f6.1 f9 hh4 hh5 hh7 hh8
         ·obtain hh9|hh9:=lt_or_ge (a/2) 3
          ·obtain f20|f20:=f20
           ·exact _c12 _E 27 bad f98 f10 f13 f20 f3.1 f36 f4.2 f6.2 f9 hh4 hh8 hh9
           ·exact _c12 _E 28 bad f98 f10 f20 f3.1 f33.1 f36 f4.2 f6.2 f9 hh3 hh4 hh8 hh9
          ·obtain hh10|hh10:=lt_or_ge t 4
           ·obtain f31|f31|f31:=f31
            ·exact _c12 _E 29 bad f98 f10 f19.1 f3.2 f31 f36 f6.1 f9 hh10 hh5 hh6 hh9
            ·exact _c12 _E 30 bad f98 f10 f13 f19.1 f3.2 f31 f36 f6.1 f9 hh10 hh4 hh9
            ·exact _c12 _E 31 bad f98 f10 f13 f19.1 f3.2 f31 f36 f6.1 f9 hh10 hh4 hh9
           ·obtain hh11|hh11:=lt_or_ge (a/2) 4
            ·obtain f20|f20:=f20
             ·exact _c13 _E 0 bad f98 f10 f13 f20 f3.1 f36 f4.2 f6.2 f9 hh10 hh11 hh4
             ·obtain f31|f31|f31:=f31
              ·first | linarith only[bad,f98,f10,f19,f3,f30,f31,f36,f4,f9,hh5,hh9] | (unfold ucQ76 ucQ at bad64; split_ifs at bad64 <;> omega)
              ·exact _c13 _E 1 bad f98 f10 f20 f3.1 f31 f36 f4.2 f6.2 f9 hh10 hh11 hh4
              ·exact _c13 _E 2 bad f98 f10 f20 f3.1 f31 f36 f4.2 f6.2 f9 hh10 hh11 hh4
            ·obtain f22|f22:=f22
             ·obtain f20|f20:=f20
              ·exact _c13 _E 3 bad f98 f10 f13 f20 f22 f3.2 f36 f4.2 f9 hh11 hh4
              ·obtain f31|f31|f31:=f31
               ·first | linarith only[bad,f98,f10,f19,f3,f30,f31,f36,f4,f9,hh11,hh5] | (unfold ucQ76 ucQ at bad64; split_ifs at bad64 <;> omega)
               ·exact _c13 _E 4 bad f98 f10 f13 f20 f22 f3.2 f31 f36 f4.2 f9 hh11
               ·exact _c13 _E 5 bad f98 f10 f13 f20 f22 f3.2 f31 f36 f4.2 f9 hh11
             ·first | linarith only[bad,f98,f10,f19,f22,f3,f30,f36,f4,f9,hh11,hh5] | (unfold ucQ76 ucQ at bad64; split_ifs at bad64 <;> omega)
      ·exact _c13 _E 6 bad f98 f10 f13 f19.2 f33.1 f36 f4.2 f8 f9 hh3 hh5
   ·obtain f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47:=f47
    ·exact _c0 _E 21 f30 f47
    ·exact _c11 _E 16 f13 f19.1 f47 f6.1 f7
    ·exact _c13 _E 7 f14 f30 f47 f7
    ·exact _c13 _E 8 f14 f19.1 f30 f47 f7
    ·exact _c13 _E 9 f13 f19.2 f30 f47 f6.1 f7
    ·exact _c13 _E 10 f14 f30 f35 f47 f7 hh0 hh1
    ·obtain f20|f20:=f20
     ·exact _c0 _E 4 f20 f30
     ·obtain hh5|hh5:=lt_or_ge (τ/2) 1
      ·exact _c0 _E 20 f11.2 f30 hh5
      ·obtain hh6|hh6:=lt_or_ge (t/2) 1
       ·exact _c13 _E 11 bad f98 f10 f11.1 f13 f20 f34.2 f36 f4.2 f47 f6.1 f9 hh5 hh6
       ·obtain f22|f22:=f22
        ·obtain f31|f31|f31:=f31
         ·exact _c13 _E 12 bad f98 f10 f11.1 f20 f31 f35 f36 f4.2 f47 f6.2 f9 hh5 hh6
         ·exact _c12 _E 10 bad f98 f10 f11.1 f13 f20 f31 f36 f4.2 f47 f9 hh5
         ·exact _c12 _E 11 bad f98 f10 f11.1 f13 f20 f31 f36 f4.2 f47 f9 hh5
        ·exact _c13 _E 13 bad f98 f10 f11.1 f20 f22 f35 f36 f4.2 f47 f6.2 f9 hh5 hh6
    ·obtain f20|f20:=f20
     ·exact _c0 _E 4 f20 f30
     ·exact _c13 _E 14 bad f98 f10 f14 f20 f30 f4.2 f47 f6.2 f7 f9 hh0
    ·exact _c13 _E 15 bad f98 f10 f14 f19.1 f30 f4.2 f47 f6.2 f7 f9 hh0
    ·obtain f20|f20:=f20
     ·exact _c0 _E 4 f20 f30
     ·obtain f31|f31|f31:=f31
      ·exact _c13 _E 16 bad f98 f10 f13 f20 f30 f31 f4.2 f47 f9 hh0
      ·exact _c13 _E 17 bad f98 f10 f13 f20 f30 f31 f36 f4.2 f47 f9
      ·exact _c13 _E 18 bad f98 f10 f13 f20 f30 f31 f36 f4.2 f47 f9
    ·exact _c13 _E 19 f19.2 f30 f47 hh0
    ·obtain f20|f20:=f20
     ·exact _c0 _E 4 f20 f30
     ·obtain f31|f31|f31:=f31
      ·exact _c13 _E 20 bad f98 f10 f13 f20 f30 f31 f4.2 f47 f9 hh0
      ·exact _c13 _E 21 bad f98 f10 f13 f20 f30 f31 f36 f4.2 f47 f9
      ·exact _c13 _E 22 bad f98 f10 f13 f20 f30 f31 f36 f4.2 f47 f9
   ·obtain f20|f20:=f20
    ·exact _c13 _E 23 bad f98 f10 f14 f19.2 f20 f30 f35 f5 f6.2 f9 hh0 hh1
    ·obtain f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47:=f47
     ·exact _c13 _E 24 bad f98 f10 f14 f20 f30 f35 f47 f5 f6.2 f9 hh0 hh1
     ·exact _c11 _E 16 f13 f19.1 f47 f6.1 f7
     ·exact _c13 _E 25 bad f98 f10 f14 f20 f30 f35 f47 f5 f6.2 f9 hh0 hh1
     ·exact _c13 _E 26 bad f98 f10 f14 f19.1 f30 f35 f47 f5 f6.2 f9 hh0 hh1
     ·exact _c13 _E 27 bad f98 f10 f14 f20 f30 f35 f47 f5 f6.2 f9 hh0 hh1
     ·exact _c13 _E 28 bad f98 f10 f14 f20 f30 f35 f47 f5 f6.2 f9 hh0 hh1
     ·exact _c13 _E 29 bad f98 f10 f14 f20 f30 f35 f47 f5 f6.2 f9 hh0 hh1
     ·exact _c13 _E 30 bad f98 f10 f14 f20 f30 f35 f47 f5 f6.2 f9 hh0 hh1
     ·exact _c13 _E 31 bad f98 f10 f14 f20 f30 f35 f47 f5 f6.2 f9 hh0 hh1
     ·exact _c14 _E 0 bad f98 f10 f14 f20 f30 f35 f47 f5 f6.2 f9 hh0 hh1
     ·exact _c14 _E 1 bad f98 f10 f14 f20 f30 f35 f47 f5 f6.2 f9 hh0 hh1
     ·exact _c14 _E 2 bad f98 f10 f14 f20 f30 f35 f47 f5 f6.2 f9 hh0 hh1
 ·obtain f22|f22:=f22
  ·obtain f30|f30|f30:=f30
   ·obtain hh3|hh3:=lt_or_ge a 1
    ·obtain hh4|hh4:=lt_or_ge (a+y+ρ-2*τ) 0
     ·obtain hh5|hh5:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
      ·obtain f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47:=f47
       ·exact _c14 _E 3 bad f98 f10 f13 f19.1 f30 f47 f5 f9 hh0 hh3
       ·exact _c11 _E 16 f13 f19.1 f47 f6.1 f7
       ·exact _c14 _E 4 f19.1 f30 f33.2 f47 f7 hh5
       ·exact _c14 _E 5 f19.1 f30 f33.2 f47 f7 hh5
       ·exact _c14 _E 6 f13 f19.1 f30 f33.2 f47 f6.1 f7 hh5
       ·exact _c14 _E 7 f13 f19.1 f30 f33.2 f47 f6.1 f7 hh5
       ·exact _c14 _E 8 f47 hh4
       ·obtain f20|f20:=f20
        ·exact _c14 _E 9 bad f98 f10 f13 f19.1 f20 f30 f5 f9 hh0 hh3
        ·first
         | (clear * - bad f98 ha ht mn hn tt0 mh yl yh yu dv d mi hh0 hh3 hh4 hh5 f20 f30 f47 ze; omega)
         | linarith only[bad,f98,f8,f9,f10,f11,f19,f20,f30,f47,ze,hh0,hh3,hh4,hh5]
         | (clear * - bad f98 ha ht mn hn tt0 mh yl yh yu dv d mi hh0 hh3 hh4 hh5 f20 f30 f47 ze
            obtain hτ|hτ:=lt_or_ge (τ/2) 3 <;> omega)
       ·exact _c14 _E 10 bad f98 f10 f13 f19.1 f30 f33.2 f47 f5 f6.2 f7 f9 hh5
       ·exact _c14 _E 11 bad f98 f10 f13 f19.1 f30 f33.2 f47 f5 f7 f9 hh5
       ·exact _c14 _E 12 bad f98 f10 f13 f19.1 f30 f33.2 f47 f5 f7 f9 hh5
       ·exact _c14 _E 13 bad f98 f10 f13 f19.2 f30 f33.2 f47 f5 f9 hh3 hh5
      ·exact _c14 _E 14 f33.1 hh4 hh5
     ·obtain f20|f20:=f20
      ·exact _c14 _E 9 bad f98 f10 f13 f19.1 f20 f30 f5 f9 hh0 hh3
      ·exact _c14 _E 15 bad f98 f10 f13 f20 f30 f5 f9 hh0 hh3 hh4
    ·obtain hh4|hh4:=lt_or_ge t 1
     ·exact _c14 _E 16 f13 f19.1 f6.1 hh3 hh4
     ·obtain hh5|hh5:=lt_or_ge ρ 0
      ·obtain hh6|hh6:=lt_or_ge (ρ/2) 0
       ·obtain hh7|hh7:=lt_or_ge (a%2) 1
        ·obtain f20|f20:=f20
         ·exact _c14 _E 17 bad f98 f10 f13 f19.1 f20 f30 f9 hh0 hh7
         ·obtain f31|f31|f31:=f31
          ·exact _c14 _E 18 bad f98 f10 f13 f19.1 f22 f31 f9 hh0 hh5 hh7
          ·exact _c14 _E 19 bad f98 f10 f13 f20 f22 f31 f9 hh0 hh5 hh7
          ·exact _c14 _E 20 bad f98 f10 f13 f20 f22 f31 f9 hh0 hh5 hh7
        ·obtain hh8|hh8:=lt_or_ge y 1
         ·obtain hh9|hh9:=lt_or_ge t 2
          ·exact _c14 _E 21 f13 f19.1 f30 f6.1 f8 hh5 hh9
          ·obtain f31|f31|f31:=f31
           ·first | linarith only[bad,f98,f10,f19,f30,f31,f4,f9,hh0,hh3,hh5] | (unfold ucQ76 ucQ at bad64; split_ifs at bad64 <;> omega)
           ·exact _c14 _E 22 bad f98 f10 f13 f22 f31 f4.2 f6.2 f9 hh0 hh8 hh9
           ·exact _c14 _E 23 bad f98 f10 f13 f22 f31 f4.2 f6.2 f9 hh0 hh8 hh9
         ·obtain hh9|hh9:=lt_or_ge (t/2) 1
          ·exact _c14 _E 24 f13 f30 f34.2 f6.1 f8 hh5 hh8 hh9
          ·obtain hh10|hh10:=lt_or_ge ((a+y+ρ-2*τ)/2) 2
           ·obtain f20|f20:=f20
            ·exact _c14 _E 25 f20 f30 f33.2 hh10 hh5 hh8
            ·exact _c14 _E 26 f20 hh8
           ·obtain hh11|hh11:=lt_or_ge (2*a+5*ρ-2*τ) 1
            ·exact _c14 _E 27 f19.2 f22 f33.1 f8 hh10 hh11
            ·obtain f20|f20:=f20
             ·exact _c14 _E 28 bad f98 f10 f13 f20 f4.2 f9 hh0 hh11 hh8
             ·exact _c14 _E 26 f20 hh8
       ·exact _c4 _E 4 f12.1 hh5 hh6
      ·obtain f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47:=f47
       ·exact _c14 _E 29 bad f98 f10 f13 f19.1 f4.2 f47 f9 hh0 hh3 hh5
       ·exact _c6 _E 1 f47 hh4
       ·exact _c14 _E 30 bad f98 f10 f13 f4.2 f47 f6.2 f9 hh0 hh3 hh4 hh5
       ·exact _c14 _E 31 f19.1 f47 hh3 hh5
       ·exact _c15 _E 0 bad f98 f10 f13 f19.2 f4.2 f47 f6.1 f9 hh0 hh3 hh5
       ·exact _c15 _E 1 bad f98 f10 f13 f4.2 f47 f6.2 f9 hh0 hh3 hh4 hh5
       ·obtain f20|f20:=f20
        ·exact _c15 _E 2 bad f98 f10 f13 f19.1 f20 f4.2 f9 hh0 hh3 hh5
        ·exact _c15 _E 3 bad f98 f10 f13 f20 f4.2 f47 f6.2 f9 hh0 hh4 hh5
       ·obtain f20|f20:=f20
        ·exact _c15 _E 2 bad f98 f10 f13 f19.1 f20 f4.2 f9 hh0 hh3 hh5
        ·obtain hh8|hh8:=lt_or_ge (2*a+5*ρ-2*τ) 1
         ·exact _c12 _E 18 f30 hh8
         ·exact _c15 _E 4 bad f98 f10 f20 f4.2 f47 f6.2 f9 hh3 hh4 hh5 hh8
       ·exact _c15 _E 5 bad f98 f10 f13 f30 f4.2 f47 f6.2 f9 hh3 hh4 hh5
       ·obtain f20|f20:=f20
        ·exact _c15 _E 2 bad f98 f10 f13 f19.1 f20 f4.2 f9 hh0 hh3 hh5
        ·exact _c15 _E 6 bad f98 f10 f20 f4.2 f47 f6.2 f9 hh0 hh3 hh4 hh5
       ·obtain f20|f20:=f20
        ·exact _c15 _E 2 bad f98 f10 f13 f19.1 f20 f4.2 f9 hh0 hh3 hh5
        ·exact _c15 _E 7 bad f98 f10 f20 f4.2 f47 f6.2 f9 hh0 hh3 hh4 hh5
       ·obtain f20|f20:=f20
        ·exact _c15 _E 2 bad f98 f10 f13 f19.1 f20 f4.2 f9 hh0 hh3 hh5
        ·obtain f31|f31|f31:=f31
         ·exact _c15 _E 8 bad f98 f10 f13 f20 f31 f4.2 f47 f6.2 f9 hh4 hh5
         ·exact _c15 _E 9 bad f98 f10 f13 f20 f31 f4.2 f47 f6.2 f9 hh4 hh5
         ·exact _c15 _E 10 bad f98 f10 f13 f20 f31 f4.2 f47 f6.2 f9 hh4 hh5
   ·obtain f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47:=f47
    ·exact _c0 _E 21 f30 f47
    ·exact _c11 _E 16 f13 f19.1 f47 f6.1 f7
    ·exact _c13 _E 7 f14 f30 f47 f7
    ·exact _c13 _E 8 f14 f19.1 f30 f47 f7
    ·exact _c13 _E 9 f13 f19.2 f30 f47 f6.1 f7
    ·exact _c15 _E 11 f13 f14 f19.1 f30 f47 f6.1 f7
    ·obtain f20|f20:=f20
     ·exact _c0 _E 4 f20 f30
     ·obtain f31|f31|f31:=f31
      ·exact _c15 _E 12 bad f98 f10 f13 f20 f30 f31 f4.2 f47 f9 hh0
      ·exact _c15 _E 13 bad f98 f10 f13 f20 f30 f31 f4.2 f47 f9 hh0
      ·exact _c15 _E 14 bad f98 f10 f13 f20 f30 f31 f4.2 f47 f9 hh0
    ·obtain hh4|hh4:=lt_or_ge (τ/2) 1
     ·exact _c0 _E 20 f11.2 f30 hh4
     ·obtain f20|f20:=f20
      ·exact _c0 _E 4 f20 f30
      ·exact _c15 _E 15 bad f98 f10 f11.1 f13 f14 f20 f4.2 f47 f5 f6.2 f9 hh4
    ·obtain f20|f20:=f20
     ·exact _c0 _E 4 f20 f30
     ·exact _c15 _E 16 bad f98 f10 f13 f20 f22 f30 f4.2 f47 f5 f6.2 f9
    ·obtain f20|f20:=f20
     ·exact _c0 _E 4 f20 f30
     ·obtain f31|f31|f31:=f31
      ·exact _c15 _E 17 bad f98 f10 f13 f20 f22 f30 f31 f4.2 f47 f9
      ·exact _c15 _E 18 bad f98 f10 f13 f20 f30 f31 f4.2 f47 f9 hh0
      ·exact _c15 _E 19 bad f98 f10 f13 f20 f30 f31 f4.2 f47 f9 hh0
    ·exact _c15 _E 20 bad f98 f10 f13 f14 f19.2 f30 f4.2 f47 f9
    ·obtain f20|f20:=f20
     ·exact _c0 _E 4 f20 f30
     ·obtain f31|f31|f31:=f31
      ·exact _c15 _E 21 bad f98 f10 f13 f20 f30 f31 f4.2 f47 f5 f9
      ·exact _c15 _E 22 bad f98 f10 f13 f20 f30 f31 f4.2 f5 f9 hh0
      ·exact _c15 _E 23 bad f98 f10 f13 f20 f30 f31 f4.2 f5 f9 hh0
   ·obtain hh3|hh3:=lt_or_ge (t+4*τ-y) 1
    ·exact _c15 _E 24 bad f98 f10 f13 f14 f19.1 f30 f5 f6.1 f9 hh0 hh3
    ·obtain hh4|hh4:=lt_or_ge (a+y+ρ-2*τ) 0
     ·obtain hh5|hh5:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
      ·obtain f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47:=f47
       ·exact _c15 _E 25 bad f98 f10 f13 f14 f19.1 f30 f47 f5 f9 hh0
       ·exact _c11 _E 16 f13 f19.1 f47 f6.1 f7
       ·exact _c15 _E 26 f14 f19.1 f33.2 f47 f7 hh5
       ·exact _c15 _E 27 f14 f19.1 f33.2 f47 f7 hh5
       ·exact _c15 _E 28 f47 hh3
       ·exact _c15 _E 29 f13 f14 f19.1 f33.2 f47 f6.1 f7 hh5
       ·exact _c14 _E 8 f47 hh4
       ·obtain hh7|hh7:=lt_or_ge ρ 1
        ·exact _c15 _E 30 bad f98 f10 f13 f14 f19.1 f30 f5 f9 hh0 hh7
        ·obtain f20|f20:=f20
         ·exact _c15 _E 31 bad f98 f10 f13 f19.1 f20 f4.2 f7 f9 hh0 hh7
         ·exact _c16 _E 0 bad f98 f10 f13 f14 f20 f47 f5 f6.2 f7 f9 hh7
       ·exact _c16 _E 1 bad f98 f10 f13 f14 f19.1 f33.2 f47 f5 f6.2 f7 f9 hh5
       ·exact _c16 _E 2 bad f98 f10 f13 f14 f19.1 f33.2 f47 f5 f7 f9 hh5
       ·exact _c16 _E 3 bad f98 f10 f13 f14 f19.1 f33.2 f47 f5 f7 f9 hh5
       ·exact _c16 _E 4 bad f98 f10 f13 f14 f19.2 f30 f33.2 f47 f5 f9 hh5
      ·exact _c14 _E 14 f33.1 hh4 hh5
     ·obtain f20|f20:=f20
      ·exact _c16 _E 5 bad f98 f10 f13 f14 f19.1 f20 f30 f5 f9 hh0
      ·exact _c16 _E 6 bad f98 f10 f13 f20 f30 f5 f6.2 f9 hh0 hh3 hh4
  ·obtain hh2|hh2:=lt_or_ge (t+4*τ-y) 1
   ·exact _c16 _E 7 bad f98 f10 f13 f14 f19.1 f22 f5 f6.1 f9 hh0 hh2
   ·obtain hh3|hh3:=lt_or_ge (a+y+ρ-2*τ) 0
    ·obtain hh4|hh4:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
     ·obtain f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47:=f47
      ·exact _c16 _E 8 bad f98 f10 f13 f14 f19.1 f33.2 f47 f5 f9 hh0 hh4
      ·exact _c11 _E 16 f13 f19.1 f47 f6.1 f7
      ·exact _c15 _E 26 f14 f19.1 f33.2 f47 f7 hh4
      ·exact _c15 _E 27 f14 f19.1 f33.2 f47 f7 hh4
      ·exact _c15 _E 28 f47 hh2
      ·exact _c15 _E 29 f13 f14 f19.1 f33.2 f47 f6.1 f7 hh4
      ·exact _c14 _E 8 f47 hh3
      ·obtain hh6|hh6:=lt_or_ge ρ 1
       ·exact _c16 _E 9 bad f98 f10 f14 f19.1 f22 f33.2 f4.2 f47 f6.2 f9 hh4 hh6
       ·obtain f20|f20:=f20
        ·exact _c15 _E 31 bad f98 f10 f13 f19.1 f20 f4.2 f7 f9 hh0 hh6
        ·exact _c16 _E 0 bad f98 f10 f13 f14 f20 f47 f5 f6.2 f7 f9 hh6
      ·exact _c16 _E 1 bad f98 f10 f13 f14 f19.1 f33.2 f47 f5 f6.2 f7 f9 hh4
      ·exact _c16 _E 2 bad f98 f10 f13 f14 f19.1 f33.2 f47 f5 f7 f9 hh4
      ·exact _c16 _E 3 bad f98 f10 f13 f14 f19.1 f33.2 f47 f5 f7 f9 hh4
      ·exact _c16 _E 10 bad f98 f10 f13 f19.2 f22 f33.2 f4.2 f47 f5 f9 hh4
     ·exact _c14 _E 14 f33.1 hh3 hh4
    ·obtain f20|f20:=f20
     ·exact _c16 _E 11 bad f98 f10 f13 f14 f19.1 f20 f22 f5 f9 hh0
     ·obtain f30|f30|f30:=f30
      ·obtain hh6|hh6:=lt_or_ge a 1
       ·exact _c16 _E 12 bad f98 f10 f13 f20 f5 f6.2 f9 hh0 hh2 hh3 hh6
       ·obtain f28|f28|f28|f28|f28:=f28
        ·exact _c16 _E 13 bad f98 f10 f13 f20 f22 f28 f4.2 f9 hh0 hh3
        ·exact _c16 _E 14 bad f98 f10 f13 f19.1 f22 f28 f4.2 f9 hh0 hh6
        ·obtain hh8|hh8:=lt_or_ge t 1
         ·exact _c14 _E 16 f13 f19.1 f6.1 hh6 hh8
         ·exact _c16 _E 15 bad f98 f10 f20 f22 f28 f4.2 f6.2 f9 hh0 hh3 hh8
        ·obtain hh8|hh8:=lt_or_ge (t+4*τ-y) 2
         ·exact _c16 _E 16 bad f98 f10 f19.1 f22 f28 f4.2 f6.1 f9 hh0 hh6 hh8
         ·obtain hh9|hh9:=lt_or_ge t 1
          ·exact _c14 _E 16 f13 f19.1 f6.1 hh6 hh9
          ·obtain hh10|hh10:=lt_or_ge τ 1
           ·exact _c16 _E 17 bad f98 f10 f20 f22 f30 f4.2 f6.2 f9 hh0 hh10 hh9
           ·exact _c16 _E 18 bad f98 f10 f20 f22 f28 f4.2 f9 hh0 hh10 hh3
        ·exact _c16 _E 19 bad f98 f10 f20 f22 f28 f30 f4.2 f9 hh0 hh3
      ·exact _c16 _E 20 bad f98 f10 f13 f20 f22 f30 f4.2 f9 hh0 hh3
      ·exact _c16 _E 6 bad f98 f10 f13 f20 f30 f5 f6.2 f9 hh0 hh2 hh3

theorem uBYiFlat76 {j:ℕ} (lev:j=1) :
 uAC676 ⟨316136,1470912,0,314511,-1480734,13000,1562000⟩ rateTwoJ1Flat76 2 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have cap:=s.kind
 interval_cases k
 ·have v:=uDJgFlat76 s div info lev
  norm_num [rateTwoJ1Flat76,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=uDJhFlat76 s div info lev
  norm_num [rateTwoJ1Flat76,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=uDJiFlat76 s div info lev
  by_cases ap : (1:ℤ) ≤ a <;> norm_num [rateTwoJ1Flat76,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 ·have v:=uDJjFlat76 s div info lev
  norm_num [rateTwoJ1Flat76,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=uDJkFlat76 s div info lev
  norm_num [rateTwoJ1Flat76,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]

theorem uBYiFlatEnvelope76 {W A R H Y₀ S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Y₀ S U C B) (uc:4*U≤W+n0+n1)
 (paid:(⟨6291243,3014490,3936928,979588,56791,271000,224671⟩:Rate).total
  ((⟨316136,1470912,0,314511,-1480734,13000,1562000⟩:Mix).eval
   (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m):
  boostedPaid76 ⟨6291243,3014490,3936928,979588,56791,271000,224671⟩
   4009610 1000 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold boostedPaid76
 simp only[Rate.total, Mix.eval] at paid
 norm_num
 rcases ha with ha|ha <;> linarith only[hm,hu,hy,he,hc,hn,hb,ha,paid,uc]


end ProximityPrize.SubmissionBinaryLower.ufn.J60
