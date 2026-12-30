import ProximityPrize.SubmissionBinaryLower.BetaReceiptDefs76
import ProximityPrize.SubmissionBinaryLower.BetaTapeOne70
import ProximityPrize.SubmissionBinaryLower.BetaTapeSecond70
import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.BetaReceiptFourTilt76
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
private abbrev _ra:FQ.R:=(_l (_k 0) _v7)
private abbrev _rb:FQ.R:=(_l (_k 0) _v6)
private abbrev _rc:FQ.R:=(_l (_k 0) (_s (_k 1) _v5))
private abbrev _rd:FQ.R:=(_l (_k 0) _v9)
private abbrev _re:FQ.R:=(_l (_k 0) _v4)
private abbrev _rf:FQ.R:=(_l (_k 0) (_g (_s (_s (_s (_m 2 _v8) _v1) _v4) _v2)))
private abbrev _rg:FQ.R:=(_l (_k 0) (_s (_k 1) _v2))
private abbrev _rh:FQ.R:=(_l (_k 0) (_a _v4 (_k 1)))
private abbrev _ri:FQ.R:=(_l (_k 0) (_s (_k (-1)) (_a (_s (_a (_a (_a (_a (_s (_a (_a (_m 316136 (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0))) (_m 1470912 _v4)) (_m 315511 _v2)) (_m 1472734 _v0)) (_m 5000 _v9)) (_m 1562000 _v10)) (_m 56791 _v6)) (_m 224671 _v7)) (_m 1003588 _v5)) (_k 0))))
private abbrev _rj:FQ.R:=(_l (_k 0) (_g _v2))
private abbrev _rk:FQ.R:=(_t _v2 (_k 1))
private abbrev _rl:FQ.R:=(_l (_k 0) (_s _v0 (_m 2 _v11)))
private abbrev _rm:FQ.R:=(_l (_k 0) (_s _v1 _v5))
private abbrev _rn:FQ.R:=(_l (_k 0) _v2)
private abbrev _ro:FQ.R:=(_l (_k 0) _v1)
private abbrev _rp:FQ.R:=(_l (_k 0) _v13)
private abbrev _rq:FQ.R:=(_l (_k 0) (_g _v0))
private abbrev _rr:FQ.R:=(_l (_k 0) (_s (_s (_s (_m 2 _v8) _v1) _v4) _v2))
private abbrev _rs:FQ.R:=(_l (_k 0) (_s (_a (_a _v1 _v2) _v3) (_m 2 _v0)))
private abbrev _rt:FQ.R:=(_l (_k 0) (_s _v0 (_k 1)))
private abbrev _ru:FQ.R:=(_l (_k 1) _v11)
private abbrev _rv:FQ.R:=(_l (_k 0) (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0)))
private abbrev _rw:FQ.R:=(_l (_k 0) (_a (_s _v9 _v0) (_k 2)))
private abbrev _rx:FQ.R:=(_l (_k 0) (_a _v10 (_k 1)))
private abbrev _ry:FQ.R:=(_l (_k 0) (_s (_k (-1)) (_a (_s (_a (_a (_a (_s (_s (_a (_m 217832 (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0))) (_m 2257344 _v4)) (_m 255312 _v2)) (_m 2257169 _v0)) (_m 2906816 _v9)) (_m 56791 _v6)) (_m 224671 _v7)) (_m 1003588 _v5)) (_k 0))))
private abbrev _rz:FQ.R:=(_l (_k 0) (_s (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0)) (_k 1)))
private abbrev _rA:FQ.R:=(_l (_k 0) (_g (_a (_s _v5 _v1) (_m 2 _v14))))
private abbrev _rB:FQ.R:=(_l (_k 1) _v12)
private abbrev _rC:FQ.R:=(_l (_k 0) (_s (_k (-1)) (_a (_s (_a (_a (_a (_a (_s (_a (_a (_m 316136 (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0))) (_m 1470912 _v4)) (_m 315511 _v2)) (_m 1472734 _v0)) (_m 5000 _v9)) (_m 1562000 _v10)) (_m 56791 _v6)) (_m 224671 _v7)) (_m 1003588 _v5)) (_k 3014490))))
private abbrev _rD:FQ.R:=(_l (_k 0) (_s _v8 (_m 2 _v12)))
private abbrev _rE:FQ.R:=(_l (_k 0) (_a (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0)) (_k 7)))
private abbrev _rF:FQ.R:=(_l (_k 0) _v10)
private abbrev _rG:FQ.R:=(_l (_k 0) (_s _v2 (_k 1)))
private abbrev _rH:FQ.R:=(_l (_k 1) _v8)
private abbrev _rI:FQ.R:=(_l (_k 0) (_g (_s (_s (_a (_a _v1 _v2) _v3) (_m 2 _v0)) (_m 2 _v15))))
private abbrev _rJ:FQ.R:=(_l (_k 0) _v0)
private abbrev _rK:FQ.R:=(_l (_k 0) (_s (_k (-1)) (_a (_s (_a (_a (_a (_s (_s (_a (_m 217832 (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0))) (_m 2257344 _v4)) (_m 255312 _v2)) (_m 2257169 _v0)) (_m 2906816 _v9)) (_m 56791 _v6)) (_m 224671 _v7)) (_m 1003588 _v5)) (_k 3014490))))
private abbrev _rL:FQ.R:=(_l (_k 0) (_s (_a _v10 _v8) (_m 2 _v12)))
private abbrev _rM:FQ.R:=(_l (_k 0) (_a (_s (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0)) (_m 4 _v1)) (_m 4 _v4)))
private abbrev _rN:FQ.R:=(_l (_k 0) (_a (_s _v5 _v1) (_m 2 _v14)))
private abbrev _rO:FQ.R:=(_t _v10 (_k 0))
private abbrev _rP:FQ.R:=(_l (_k 0) (_s (_s (_a (_a _v1 _v2) _v3) (_m 2 _v0)) (_m 2 _v15)))
private abbrev _rQ:FQ.R:=(_l (_k 0) (_s (_k (-1)) (_a (_s (_a (_a (_a (_s (_s (_a (_m 315536 (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0))) (_m 1475712 _v4)) (_m 191351 _v2)) (_m 1477322 _v0)) (_m 2766709 _v13)) (_m 56791 _v6)) (_m 224671 _v7)) (_m 1003588 _v5)) (_k 0))))
private abbrev _rR:FQ.R:=(_l (_k 0) (_a _v10 (_s (_a (_a _v1 _v2) _v3) (_m 2 _v0))))
private abbrev _rS:FQ.R:=(_l (_k 0) (_s (_k (-1)) (_a (_s (_a (_a (_a (_s (_s (_a (_m 315536 (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0))) (_m 1475712 _v4)) (_m 193351 _v2)) (_m 1493322 _v0)) (_m 2782709 _v13)) (_m 56791 _v6)) (_m 224671 _v7)) (_m 979588 _v5)) (_k 0))))
private abbrev _rT:FQ.R:=(_l (_k 0) _v3)
private abbrev _rU:FQ.R:=(_l (_k 0) (_s (_s (_a (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0)) (_m 4 _v4)) (_m 4 _v1)) (_m 4 _v2)))
private abbrev _rV:FQ.R:=(_l (_k 0) (_g _v5))
private abbrev _rW:FQ.R:=(_l (_k 0) _v12)
private abbrev _rX:FQ.R:=(_l (_k 0) (_s (_s (_s (_a (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0)) (_m 3 _v2)) _v1) (_m 16 _v0)) (_m 3 _v4)))
private abbrev _rY:FQ.R:=(_l (_k 0) (_a (_s _v13 _v0) (_k 1)))
private abbrev _rZ:FQ.R:=(_l (_k 1) _v0)
private abbrev _r0:FQ.R:=(_l (_k 0) (_s (_s (_a (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0)) (_m 5 _v2)) (_m 3 _v1)) (_m 32 _v0)))
private abbrev _r1:FQ.R:=(_l (_k 0) (_s (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0)) _v1))
private abbrev _r2:FQ.R:=(_t _v3 (_k 0))
private abbrev _r3:FQ.R:=(_l (_k 2) _v14)
private abbrev _r4:FQ.R:=(_l (_k 0) (_s (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0)) (_k 16)))
private abbrev _r5:FQ.R:=(_t _v3 (_k 1))
private abbrev _r6:FQ.R:=(_l (_k 1) _v3)
private abbrev _r7:FQ.R:=(_l (_k 0) (_g _v1))
private abbrev _r8:FQ.R:=(_t _v15 (_k 0))
private abbrev _r9:FQ.R:=(_l (_k 0) (_s (_k (-1)) (_a (_s (_a (_a (_a (_s (_s (_a (_m 217832 (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0))) (_m 2257344 _v4)) (_m 255312 _v2)) (_m 2257169 _v0)) (_m 2906816 _v9)) (_m 56791 _v6)) (_m 224671 _v7)) (_m 1003588 _v5)) (_k 6226243))))
private abbrev _rba:FQ.R:=(_l (_k 0) _v5)
private abbrev _rbb:FQ.R:=(_l (_k 0) (_a (_s (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0)) _v1) (_m 3 _v2)))
private abbrev _rbc:FQ.R:=(_l (_k 0) (_a (_s (_a (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0)) (_m 4 _v4)) (_m 4 _v1)) (_k 12)))
private abbrev _rbd:FQ.R:=(_l (_k 0) (_s (_k (-1)) (_a (_s (_a (_a (_a (_a (_s (_a (_a (_m 316136 (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0))) (_m 1470912 _v4)) (_m 315511 _v2)) (_m 1472734 _v0)) (_m 5000 _v9)) (_m 1562000 _v10)) (_m 56791 _v6)) (_m 224671 _v7)) (_m 1003588 _v5)) (_k 6291243))))
private abbrev _rbe:FQ.R:=(_l (_k 2) (_s (_a (_m 2 _v1) (_m 5 _v3)) (_m 2 _v0)))
private abbrev _rbf:FQ.R:=(_l (_k 0) (_s (_a (_a (_a _v10 (_s (_a (_a _v1 _v2) _v3) (_m 2 _v0))) _v8) (_k 1)) (_s (_a _v8 (_m 4 _v0)) _v2)))
private abbrev _rbg:FQ.R:=(_l (_k 0) (_a (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0)) (_k 12)))
private abbrev _rbh:FQ.R:=(_l (_k 1) _v14)
private abbrev _rbi:FQ.R:=(_l (_k 0) (_s (_g (_a (_s (_a _v8 (_m 4 _v0)) _v2) (_s (_a (_a _v1 _v2) _v3) (_m 2 _v0)))) (_k 1)))
private abbrev _rbj:FQ.R:=(_l (_k 2) _v8)
private abbrev _rbk:FQ.R:=(_t _v1 (_k 1))
private abbrev _rbl:FQ.R:=(_l (_k 0) (_s (_s (_s (_k 1) _v1) _v3) (_m 6 _v0)))
private abbrev _rbm:FQ.R:=(_l (_k 0) (_s (_a (_a (_a (_m 2 _v10) (_m 2 (_s (_a (_a _v1 _v2) _v3) (_m 2 _v0)))) (_m 2 _v8)) (_k 3)) (_a (_m 3 _v1) (_k 1))))
private abbrev _rbn:FQ.R:=(_l (_k 0) (_s (_k (-1)) (_a (_s (_a (_a (_a (_s (_s (_a (_m 315536 (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0))) (_m 1475712 _v4)) (_m 191351 _v2)) (_m 1477322 _v0)) (_m 2766709 _v13)) (_m 56791 _v6)) (_m 224671 _v7)) (_m 1003588 _v5)) (_k 3014490))))
private abbrev _rbo:FQ.R:=(_t _v14 (_k 2))
private abbrev _rbp:FQ.R:=(_t _v8 (_k 2))
private abbrev _rbq:FQ.R:=(_l (_k 1) _v1)
private abbrev _rbr:FQ.R:=(_l (_k 0) (_s (_g (_a (_a (_a (_m 4 _v1) (_m 3 _v2)) (_m 4 _v3)) (_k 1))) (_k 1)))
private abbrev _rbs:FQ.R:=(_l (_k 0) (_s (_g (_s (_a _v8 (_m 4 _v0)) _v2)) (_k 1)))
private abbrev _rbt:FQ.R:=(_t _v15 (_k 1))
private abbrev _rbu:FQ.R:=(_l (_k 0) (_s (_k (-1)) (_a (_s (_a (_a (_a (_s (_s (_a (_m 315536 (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0))) (_m 1475712 _v4)) (_m 193351 _v2)) (_m 1493322 _v0)) (_m 2782709 _v13)) (_m 56791 _v6)) (_m 224671 _v7)) (_m 979588 _v5)) (_k 3014490))))
private abbrev _rbv:FQ.R:=(_t _v0 (_k 1))
private abbrev _rbw:FQ.R:=(_l (_k 0) (_s _v9 _v0))
private abbrev _rbx:FQ.R:=(_t _v8 (_k 3))
private abbrev _rby:FQ.R:=(_l (_k 0) (_g (_s _v1 (_k 1))))
private abbrev _rbz:FQ.R:=(_l (_k 0) (_s _v1 (_k 1)))
private abbrev _rbA:FQ.R:=(_l (_k 0) (_g (_s _v0 (_m 2 _v11))))
private abbrev _rbB:FQ.R:=(_l (_k 0) (_s (_a (_a (_a _v10 (_s (_a (_a _v1 _v2) _v3) (_m 2 _v0))) _v8) (_k 1)) (_a (_s (_a _v8 (_m 4 _v0)) _v2) (_s (_a (_a _v1 _v2) _v3) (_m 2 _v0)))))
private abbrev _rbC:FQ.R:=(_t _v8 (_k 1))
private abbrev _rbD:FQ.R:=(_l (_k 0) (_a (_s (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0)) _v1) (_k 11)))
private abbrev _rbE:FQ.R:=(_l (_k 0) (_a (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0)) (_k 8)))
private abbrev _rbF:FQ.R:=(_l (_k 0) (_s (_s _v4 _v1) (_k 1)))
private abbrev _rbG:FQ.R:=(_l (_k 3) _v11)
private abbrev _rbH:FQ.R:=(_l (_k 0) (_a (_s (_k 1) (_a (_s (_a (_a _v1 _v2) _v3) (_m 2 _v0)) _v8)) (_m 2 _v16)))
private abbrev _rbI:FQ.R:=(_l (_k 0) (_s (_a (_a (_a (_m 2 _v10) (_m 2 (_s (_a (_a _v1 _v2) _v3) (_m 2 _v0)))) (_m 2 _v8)) (_k 3)) (_a (_a (_a (_m 4 _v1) (_m 3 _v2)) (_m 4 _v3)) (_k 1))))
private abbrev _rbJ:FQ.R:=(_l (_k 3) _v8)
private abbrev _rbK:FQ.R:=(_l (_k 1) _v2)
private abbrev _rbL:FQ.R:=(_l (_k 0) (_s _v0 (_k 5)))
private abbrev _rbM:FQ.R:=(_l (_k 0) _v8)
private abbrev _rbN:FQ.R:=(_l (_k 3) _v1)
private abbrev _rbO:FQ.R:=(_l (_k 0) (_a (_a (_s (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0)) (_m 4 _v1)) (_m 4 _v4)) (_k 12)))
private abbrev _rbP:FQ.R:=(_t _v14 (_k 1))
private abbrev _rbQ:FQ.R:=(_l (_k 0) (_s (_k 1) _v0))
private abbrev _rbR:FQ.R:=(_l (_k 0) (_s _v0 (_k 3)))
private abbrev _rbS:FQ.R:=(_l (_k 0) (_s (_k (-1)) (_s (_s (_a (_a (_a (_a (_s (_a (_a (_m 316136 (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0))) (_m 1470912 _v4)) (_m 315511 _v2)) (_m 1472734 _v0)) (_m 5000 _v9)) (_m 1562000 _v10)) (_m 56791 _v6)) (_m 224671 _v7)) (_m 1003588 _v5)) (_k 3936928))))
private abbrev _rbT:FQ.R:=(_t _v4 (_k 0))
private abbrev _rbU:FQ.R:=(_t (_s (_a (_a _v1 _v2) _v3) (_m 2 _v0)) (_k 0))
private abbrev _rbV:FQ.R:=(_l (_k 0) (_s _v13 _v0))
private abbrev _rbW:FQ.R:=(_l (_k 0) (_s (_k 3) _v0))
private abbrev _rbX:FQ.R:=(_t _v12 (_k 1))
private abbrev _rbY:FQ.R:=(_l (_k 0) (_g (_s _v8 (_m 2 _v12))))
private abbrev _rbZ:FQ.R:=(_l (_k 2) _v15)
private abbrev _rb0:FQ.R:=(_l (_k 0) _v15)
private abbrev _rb1:FQ.R:=(_l (_k 1) _v15)
private abbrev _rb2:FQ.R:=(_l (_k 0) (_a (_s (_k 1) _v8) (_m 2 _v12)))
private abbrev _rb3:FQ.R:=(_l (_k 0) (_s _v3 (_m 2 _v17)))
private abbrev _rb4:FQ.R:=(_l (_k 0) (_a (_a (_s (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0)) (_m 4 _v1)) (_m 4 _v4)) (_k 16)))
private abbrev _rb5:FQ.R:=(_l (_k 2) _v11)
private abbrev _rb6:FQ.R:=(_l (_k 0) (_s (_a (_s (_a (_a _v1 _v2) _v3) (_m 2 _v0)) _v8) (_m 2 _v16)))
private abbrev _rb7:FQ.R:=(_l (_k 2) _v12)
private abbrev _rb8:FQ.R:=(_l (_k 4) _v14)
private abbrev _rb9:FQ.R:=(_l (_k 4) _v8)
private abbrev _rca:FQ.R:=(_l (_k (-1)) _v3)
private abbrev _rcb:FQ.R:=(_l (_k (-1)) (_s (_a (_m 2 _v1) (_m 5 _v3)) (_m 2 _v0)))
private abbrev _rcc:FQ.R:=(_l (_k 0) (_a (_s (_k 1) _v3) (_m 2 _v17)))
private abbrev _rcd:FQ.R:=(_t (_s (_a (_m 2 _v1) (_m 5 _v3)) (_m 2 _v0)) (_k 1))
private abbrev _rce:FQ.R:=(_l (_k 0) (_s _v16 (_m 2 _v18)))
private abbrev _rcf:FQ.R:=(_t _v14 (_k 4))
private abbrev _rcg:FQ.R:=(_l (_k 0) (_s (_s (_k 3) _v1) _v2))
private abbrev _rch:FQ.R:=(_l (_k 0) (_a (_s (_s (_s (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0)) _v1) (_m 16 _v0)) (_m 3 _v4)) (_k 11)))
private abbrev _rci:FQ.R:=(_l (_k 0) (_a (_s (_s (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0)) (_m 3 _v1)) (_m 32 _v0)) (_k 15)))
private abbrev _rcj:FQ.R:=(_t (_s (_a (_m 2 _v1) (_m 5 _v3)) (_m 2 _v0)) (_k 2))
private abbrev _rck:FQ.R:=(_t _v3 (_k (-1)))
private abbrev _rcl:FQ.R:=(_l (_k 3) _v14)
private abbrev _rcm:FQ.R:=(_t _v1 (_k 3))
private abbrev _rcn:FQ.R:=(_l (_k 1) (_s (_a (_m 2 _v1) (_m 5 _v3)) (_m 2 _v0)))
private abbrev _rco:FQ.R:=(_l (_k (-1)) _v15)
private abbrev _rcp:FQ.R:=(_l (_k 0) (_a (_s (_k 1) _v16) (_m 2 _v18)))
private abbrev _rcq:FQ.R:=(_t _v18 (_k 0))
private abbrev _rcr:FQ.R:=(_t _v12 (_k 2))
private abbrev _rcs:FQ.R:=(_t _v8 (_k 4))
private abbrev _rct:FQ.R:=(_l (_k 0) (_s _v3 (_k 1)))
private abbrev _rcu:FQ.R:=(_t _v14 (_k 3))
private abbrev _rcv:FQ.R:=(_l (_k 0) (_s (_k (-1)) (_s (_s (_a (_a (_a (_s (_s (_a (_m 315536 (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0))) (_m 1475712 _v4)) (_m 191351 _v2)) (_m 1477322 _v0)) (_m 2766709 _v13)) (_m 56791 _v6)) (_m 224671 _v7)) (_m 1003588 _v5)) (_k 3936928))))
private abbrev _rcw:FQ.R:=(_t _v11 (_k 1))
private abbrev _rcx:FQ.R:=(_t _v11 (_k 2))
private abbrev _rcy:FQ.R:=(_l (_k 0) (_s (_g _v8) (_k 1)))
private abbrev _rcz:FQ.R:=(_l (_k 2) _v1)
private abbrev _rcA:FQ.R:=(_t _v15 (_k 2))
private abbrev _rcB:FQ.R:=(_l (_k 0) (_s _v0 (_k 9)))
private abbrev _rcC:FQ.R:=(_l (_k 0) (_s (_k (-1)) (_s (_s (_a (_a (_a (_s (_s (_a (_m 217832 (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0))) (_m 2257344 _v4)) (_m 255312 _v2)) (_m 2257169 _v0)) (_m 2906816 _v9)) (_m 56791 _v6)) (_m 224671 _v7)) (_m 1003588 _v5)) (_k 3936928))))
private abbrev _rcD:FQ.R:=(_l (_k 0) (_s (_k (-1)) (_a (_s (_a (_a (_a (_s (_s (_a (_m 315536 (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0))) (_m 1475712 _v4)) (_m 193351 _v2)) (_m 1493322 _v0)) (_m 2782709 _v13)) (_m 56791 _v6)) (_m 224671 _v7)) (_m 979588 _v5)) (_k 6291243))))
private abbrev _rcE:FQ.R:=(_l (_k 0) (_s (_k (-1)) (_s (_s (_a (_a (_a (_s (_s (_a (_m 315536 (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0))) (_m 1475712 _v4)) (_m 193351 _v2)) (_m 1493322 _v0)) (_m 2782709 _v13)) (_m 56791 _v6)) (_m 224671 _v7)) (_m 979588 _v5)) (_k 3936928))))
private abbrev _rcF:FQ.R:=(_l (_k 0) (_s (_a (_m 2 _v1) (_m 5 _v3)) (_m 2 _v0)))
private abbrev _rcG:FQ.R:=(_t _v3 (_k (-2)))
private abbrev _rcH:FQ.R:=(_l (_k (-2)) _v3)
private abbrev _rcI:FQ.R:=(_l (_k 0) (_s (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0)) (_k (-3))))
private abbrev _rcJ:FQ.R:=(_t (_s (_a (_m 2 _v1) (_m 5 _v3)) (_m 2 _v0)) (_k 0))
private abbrev _rcK:FQ.R:=(_l (_k 0) (_s _v0 (_k 2)))
private abbrev _rcL:FQ.R:=(_l (_k 0) _v17)
private abbrev _rcM:FQ.R:=(_l (_k 4) _v11)
private abbrev _rcN:FQ.R:=(_l (_k 0) (_a (_s (_a (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0)) (_m 4 _v4)) (_m 4 _v1)) (_k 16)))
private abbrev _rcO:FQ.R:=(_l (_k 0) (_a (_s (_s (_s (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0)) _v1) (_m 16 _v0)) (_m 3 _v4)) (_k 13)))
private abbrev _rcP:FQ.R:=(_l (_k 0) (_a (_s (_s (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0)) (_m 3 _v1)) (_m 32 _v0)) (_k 20)))
private abbrev _rcQ:FQ.R:=(_l (_k 0) _v18)
private abbrev _rcR:FQ.R:=(_t _v1 (_k 2))
private abbrev _rcS:FQ.R:=(_t _v0 (_k 3))
private abbrev _rcT:FQ.R:=(_l (_k 0) (_s (_a _v1 _v2) (_k 5)))
private abbrev _rcU:FQ.R:=(_l (_k 0) (_s (_g _v3) (_k 1)))
private abbrev _rcV:FQ.R:=(_l (_k 0) (_s (_m 2 _v18) _v16))
private abbrev _rcW:FQ.R:=(_l (_k 2) _v3)
private abbrev _rcX:FQ.R:=(_l (_k 2) _v0)
private abbrev _rcY:FQ.R:=(_l (_k 1) (_s (_a _v8 (_m 4 _v0)) _v2))
private abbrev _rcZ:FQ.R:=(_t _v16 (_k 0))
private abbrev _rc0:FQ.R:=(_t (_s (_a (_a _v1 _v2) _v3) (_m 2 _v0)) (_k (-1)))
private abbrev _rc1:FQ.R:=(_t _v5 (_k 1))
private abbrev _rc2:FQ.R:=(_l (_k 0) (_s (_k (-1)) (_a (_s (_a (_a (_a (_s (_s (_a (_m 315536 (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0))) (_m 1475712 _v4)) (_m 191351 _v2)) (_m 1477322 _v0)) (_m 2766709 _v13)) (_m 56791 _v6)) (_m 224671 _v7)) (_m 1003588 _v5)) (_k 6291243))))
private abbrev _rc3:FQ.R:=(_l (_k 0) (_s (_k (-5)) (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0))))
private abbrev _rc4:FQ.R:=(_l (_k 0) (_s _v1 (_k 8)))
private abbrev _rc5:FQ.R:=(_l (_k 0) (_s (_k 6) _v1))
private abbrev _rc6:FQ.R:=(_l (_k 0) (_s _v4 (_k 5)))
private abbrev _rc7:FQ.R:=(_l (_k 0) (_s (_s (_m 2 _v16) (_s (_a (_a _v1 _v2) _v3) (_m 2 _v0))) _v8))
private abbrev _rc8:FQ.R:=(_l (_k 0) (_s _v8 (_k 3)))
private abbrev _rc9:FQ.R:=(_l (_k 0) (_s (_k 7) _v0))
private abbrev _rda:FQ.R:=(_t (_s (_a _v8 (_m 4 _v0)) _v2) (_k 1))
private abbrev _rdb:FQ.R:=(_l (_k 0) (_a (_s (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0)) _v1) (_k 0)))
private abbrev _rdc:FQ.R:=(_l (_k 0) (_s (_a (_a _v1 _v4) _v2) (_m 2 _v8)))
private abbrev _rdd:FQ.R:=(_t (_s (_a (_a _v1 _v2) _v3) (_m 2 _v0)) (_k 2))
private abbrev _rde:FQ.R:=(_l (_k 0) (_s (_m 2 _v15) (_s (_a (_a _v1 _v2) _v3) (_m 2 _v0))))
private abbrev _rdf:FQ.R:=(_l (_k 0) (_a (_s (_a (_a _v1 _v2) _v3) (_m 2 _v0)) _v8))
private abbrev _rdg:FQ.R:=(_t (_s (_a _v8 (_m 4 _v0)) _v2) (_k 13))
private abbrev _rdh:FQ.R:=(_t (_s (_a _v8 (_m 4 _v0)) _v2) (_k 8))
private abbrev _rdi:FQ.R:=(_l (_k 8) (_s (_a _v8 (_m 4 _v0)) _v2))
private abbrev _rdj:FQ.R:=(_l (_k 0) (_s (_k 3) (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0))))
private def _wa:Int:=224671
private def _wb:Int:=56791
private def _wc:Int:=1003588
private def _wd:Int:=5000
private def _we:Int:=1562000
private def _wf:Int:=2906816
private def _wg:Int:=1475712
private def _wh:Int:=217832
private def _wi:Int:=1470912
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
private def _wba:Int:=2392303
private def _wbb:Int:=14727340
private def _wbc:Int:=1026466
private def _wbd:Int:=5883648
private def _wbe:Int:=1477322
private def _wbf:Int:=1262144
private def _wbg:Int:=3010764
private def _wbh:Int:=7354560
private def _wbi:Int:=1493322
private def _wbj:Int:=2524288
private def _wbk:Int:=1299294
private def _wbl:Int:=23254528
private def _wbm:Int:=4713455
private def _wbn:Int:=3124000
private def _wbo:Int:=1056354
private def _wbp:Int:=13046644
private def _wbq:Int:=10264660
private def _wbr:Int:=12992940
private def _wbs:Int:=17287236
private def _wbt:Int:=12496000
private abbrev _L0:List FQ.C:=[⟨[_rc2,_ra,_rh,_rbg,_rp,_rq,_rj,_rc,_rb],[1,_wa,_wg,_wk,_wr,_wbe,_wR,_wc,_wb]⟩,⟨[_rt,_rq],[1,1]⟩,⟨[_rc2,_ra,_rh,_rp,_rY,_rg,_r1,_rc,_rb,_r2],[7,1572697,10329984,11549997,7816966,1339457,_wbj,7025116,397537,_wI]⟩,⟨[_rc2,_ra,_rh,_rbg,_rY,_rg,_rm,_ro,_rb,_rT],[8,_wB,11805696,1234901,22133672,1530808,_wU,2286392,_wC,25787740]⟩,⟨[_rh,_rn,_rr,_ro,(_t _v8 (_k 0))],[1,1,1,1,2]⟩,⟨[_rE,_rN,_rc,_rJ,_rbP,_r2],[1,8,8,8,16,20]⟩,⟨[_rbn,_ra,_rh,_rp,_rq,_rj,_rc,_ro,_rb,_rT],[1,_wa,_wg,_wr,4001610,_wR,_wc,_wbj,_wb,_wI]⟩,⟨[_rh,_rn,_rA,_rba,_rr,_rbh,_rbC],[1,1,1,1,1,2,2]⟩,⟨[_rE,_rN,_rc,_rJ,_rbo,_rck],[1,8,8,8,16,20]⟩,⟨[_rbn,_ra,_rh,_rp,_rq,_rj,_rA,_rba,_rb,_rbh,_rca],[1,_wa,_wg,_wr,4001610,_wR,_wbj,1520700,_wb,5048576,_wI]⟩,⟨[_rbn,_ra,_rh,_rp,_rq,_rj,_rc,_rb,_rcF],[1,_wa,_wg,_wr,_wbe,_wR,_wc,_wb,_wbf]⟩,⟨[_rh,_rn,_rA,_rba,_rr,_r3,_rbp],[1,1,1,1,1,2,2]⟩,⟨[_rE,_rN,_rc,_rJ,_rcG,_rcu],[1,8,8,8,20,16]⟩,⟨[_rbn,_ra,_rp,_rq,_rj,_rA,_rf,_rb,_rcH,_rbT,_r3,_rbj],[1,_wa,_wr,4001610,1712051,_wc,1520700,_wb,_wI,44988,_wx,3041400]⟩,⟨[_rh,_rn,_rA,_rba,_rr,_rcl,_rbx],[1,1,1,1,1,2,2]⟩,⟨[_rq,_rt],[1,1]⟩,⟨[_rcI,_rcJ],[1,4]⟩,⟨[_rj,_rbD,_rc3,_rf,_rbT,_rbJ],[1,1,1,1,1,2]⟩,⟨[(_l (_k 0) (_s (_k (-1)) _v0)),_rJ],[1,1]⟩,⟨[_rbD,_rc4,_rcJ],[1,1,4]⟩,⟨[_rj,_rc5,_rf,_rbT,_rbJ],[1,1,1,1,2]⟩,⟨[_rc6,_rbT],[1,1]⟩,⟨[_rbn,_ra,_rp,_rn,_rq,_rE,_rm,_rr,_rb,_re,_rbC],[1,_wa,_wr,812237,_wbe,_wk,_wc,_wc,_wb,2479300,_wx]⟩,⟨[_rbn,_ra,_rp,_rq,_rj,_rE,_rN,_rc,_rf,_rb,_rH,_rbP],[1,_wa,_wr,_wbe,1667063,_wk,_wg,2479300,_wg,_wb,_w0,_w0]⟩,⟨[_rE,_rN,_rc,_rJ,_rck,_rbo],[1,8,8,8,20,16]⟩,⟨[_rbn,_ra,_rp,_rq,_rj,_rbD,_rA,_rc,_rb,_re,_r3],[1,_wa,_wr,_wbe,_wR,_wk,_wk,688052,_wb,_wg,631072]⟩,⟨[_rbn,_ra,_rp,_rq,_rj,_rA,_rba,_rb,_re,_rbh,_rca],[1,_wa,_wr,4001610,_wR,_wbj,1520700,_wb,_wg,5048576,_wI]⟩,⟨[_rE,(_t (_s (_a (_m 2 _v1) (_m 5 _v3)) (_m 2 _v0)) (_k (-1)))],[1,4]⟩,⟨[_rh,_rt,_rG,_rE,_rr,_rbC,_r5],[8,8,8,1,8,16,20]⟩,⟨[_rbn,_ra,_rh,_rY,_rg,_rE,_rm,_ro,_rb,_r6],[8,_wB,11805696,22133672,1530808,1234901,_wU,2286392,_wC,25787740]⟩,⟨[_rbn,_ra,_rp,_rbQ,_rG,_rm,_rf,_rb,_rH,_rcb,_rbU],[3,_wV,8300127,24266366,7395311,_wbg,4427136,_wW,8854272,6265732,12396500]⟩,⟨[_rbn,_ra,_rh,_rY,_rbR,_rg,_rc,_rb,_rcb],[1,_wa,_wg,_wr,_wO,_wR,_wc,_wb,_wbf]⟩]
private lemma _H0:FQ.allOkW 0 _L0=true:=by decide +kernel
private lemma _c0(e:List Int)(i:Nat):FQ.ApplyRows e (FQ.getC _L0 i).rs:=FQ.applyCW e 0 _L0 _H0 i
private abbrev _L1:List FQ.C:=[⟨[_rbn,_ra,_rh,_rbV,_rg,_rt,_rc,_rb,_rcb],[1,_wa,_wg,_wr,_wR,_wO,_wc,_wb,_wbf]⟩,⟨[_rbn,_ra,_rh,_rp,_rY,_rg,_r1,_rc,_rb,_r2],[7,1572697,10329984,11549997,7816966,1339457,_wbj,7025116,397537,_wI]⟩,⟨[_rbn,_ra,_rY,_rg,_rc,_rm,_rf,_rb,_rH,_rs,_rT],[2,_w4,5533418,4569027,1144925,862251,_w0,_w5,5902848,1234901,11386539]⟩,⟨[_rbn,_ra,_rbE,_rp,_rY,_rg,_rbF,_rm,_ro,_rb],[1,_wa,_wk,_wO,_wbe,_wR,_wg,_wc,472124,_wb]⟩,⟨[_rr,_rJ,_re,_rv,_rn,_r2,_rbp],[8,8,8,1,8,20,16]⟩,⟨[_rr,_re,_rt,_rG,_rdb,_rbp,_r5],[7,7,8,7,1,14,20]⟩,⟨[_rcv,_ra,_re,_r4,_rp,_rq,_rj,_rc,_rb],[1,_wa,_wg,_wk,_wr,_wbe,_wR,_wc,_wb]⟩,⟨[_rcK,_rbQ],[1,1]⟩,⟨[_rcv,_ra,_re,_r4,_rY,_rbR,_rg,_rc,_rb],[1,_wa,_wg,_wk,_wr,_wO,_wR,_wc,_wb]⟩,⟨[_rcv,_ra,_rcK,_re,_r4,_rbV,_rg,_rc,_rb],[1,_wa,_wO,_wg,_wk,_wr,_wR,_wc,_wb]⟩,⟨[(_l (_k 0) (_g _v3)),_r4,_rt,_rby],[20,1,8,8]⟩,⟨[_rcv,_ra,(_l (_k 0) (_s _v3 (_k 2))),_re,_r4,_rY,_rg,_rbz,_rc,_rb],[8,_wB,25787740,11805696,1234901,22133672,1530808,10315096,_wU,_wC]⟩,⟨[_rr,(_l (_k 0) (_s _v4 (_k 1))),_rG,_rbz,_rbp],[1,1,1,1,2]⟩,⟨[_rcv,_ra,_rdc,_r4,_rp,_rY,_rg,_rby,_rc,_rb,_rbj],[1,_wa,_wg,_wk,_wO,_wbe,1667063,_wg,_wc,_wb,_w0]⟩,⟨[_rQ,_ra,_re,_rv,_rp,_rn,_rm,_rb,_rbU,_rbv],[3,_wV,4427136,1197505,8300127,4443887,_wbg,_wW,_wK,12460670]⟩,⟨[_rbQ,_rn,_rbb,_rbU,_r5],[6,4,1,7,13]⟩,⟨[_rQ,_ra,_re,_rv,_rY,_rbR,_rc,_rb,_rk],[1,_wa,_wg,_wk,_wr,_wO,_wc,_wb,_wR]⟩,⟨[_rQ,_ra,_re,_rv,_rbV,_rc,_rb,_rk,_rZ],[1,_wa,_wg,_wk,_wr,_wc,_wb,_wR,_wO]⟩,⟨[_rq,_rZ],[1,1]⟩,⟨[_rbQ,_rn,_rz,_rbU,_r5],[8,8,1,8,12]⟩,⟨[_rQ,_ra,_re,_rY,_rbR,_rz,_rc,_rb,_rk],[1,_wa,_wg,_wr,_wO,_wk,_wc,_wb,_wR]⟩,⟨[_rQ,_ra,_re,_rbV,_rz,_rc,_rb,_rk,_rZ],[1,_wa,_wg,_wr,_wk,_wc,_wb,_wR,_wO]⟩,⟨[_rv,_rn,(_l (_k 0) (_s (_m 3 _v1) (_m 8 _v0))),_rbU],[1,20,4,20]⟩,⟨[_rQ,_ra,_re,_rv,_rY,_rm,_ro,_rb,_rk,_r6],[8,_wB,11805696,1234901,22133672,_wU,2286392,_wC,1530808,25787740]⟩,⟨[_rQ,_ra,_re,_rp,_rt,_rU,_rc,_rb,_rk,_rs],[1,_wa,529104,_wr,1046966,236652,_wc,_wb,822423,1577680]⟩,⟨[_rQ,_ra,_re,_rp,_rt,_rX,_rc,_rb,_rk,_rs],[1,_wa,2349504,_wr,3959606,291264,_wc,_wb,1550583,485440]⟩,⟨[_rQ,_ra,_re,_rp,_rt,_r0,_rc,_rb,_rk,_rs],[5,_wF,7378560,13833545,43099150,_wbf,_wK,_wG,13578195,_wI]⟩,⟨[_rQ,_ra,_re,_rp,_rV,_rz,_rU,_rb,_rk,_rs],[16,_wl,14747460,44267344,_wu,2093932,2215983,_wm,8970904,14773220]⟩,⟨[_rQ,_ra,_re,_rp,_rV,_rz,_rX,_rb,_rk,_rs],[16,_wl,27410220,44267344,_wu,3676777,1266276,_wm,8970904,2110460]⟩,⟨[_rQ,_ra,_re,_rp,_rV,_rz,_r0,_rb,_rk,_rs],[80,17973680,118056960,221336720,80287040,21549575,2954644,4543280,44854520,14773220]⟩,⟨[_rQ,_ra,_re,_rp,_rV,_rt,_rU,_rb,_rk,_rs],[1,_wa,529104,_wr,_wc,1046966,236652,_wb,822423,1577680]⟩,⟨[_rQ,_ra,_re,_rp,_rV,_rt,_rX,_rb,_rk,_rs],[1,_wa,2349504,_wr,_wc,3959606,291264,_wb,1550583,485440]⟩]
private lemma _H1:FQ.allOkW 0 _L1=true:=by decide +kernel
private lemma _c1(e:List Int)(i:Nat):FQ.ApplyRows e (FQ.getC _L1 i).rs:=FQ.applyCW e 0 _L1 _H1 i
private abbrev _L2:List FQ.C:=[⟨[_rQ,_ra,_re,_rp,_rV,_rt,_r0,_rb,_rk,_rs],[5,_wF,7378560,13833545,_wK,43099150,_wbf,_wG,13578195,_wI]⟩,⟨[_rQ,_ra,_re,_rv,_rp,_rV,_r7,_rb,_rk,_rs],[16,_wl,23611392,4309915,44267344,_wu,8863932,_wm,17834836,14773220]⟩,⟨[_rQ,_ra,_re,_rp,_rz,_rm,_rb,_rk,_rs,_rbk],[16,_wl,23611392,44267344,4309915,_wu,_wm,17834836,14773220,24921340]⟩,⟨[_re,_rn,_rr,_rbq,_rbC],[1,1,1,1,2]⟩,⟨[_rQ,_ra,_rp,_rbb,_rU,_rc,_rf,_rb,_rk,_rH,_rbv],[7,1572697,19366963,1048576,1160176,7025116,5689280,397537,5533761,11378560,10341254]⟩,⟨[_rQ,_ra,_rp,_rz,_rN,_rc,_rf,_rb,_rk,_rH,_rbv,_rbP],[1,_wa,_wr,_wk,_wg,2479300,_wg,_wb,1667063,_w0,_wbe,_w0]⟩,⟨[_rJ,_rcc,_re,_rn,_rz,_rr,_rbp,(_t _v17 (_k 0))],[8,20,8,8,1,8,16,40]⟩,⟨[_rQ,_ra,_re,_rp,_rbb,_rc,_rf,_rb,_rk,_rbj,_rbv],[1,_wa,1160176,_wr,_wk,_wc,_wk,_wb,1453495,631072,_wbe]⟩,⟨[_rQ,_ra,_rb3,_re,_rp,_rA,_rba,_rb,_rk,_rbv,_rbh,_rcL],[1,_wa,_wI,_wg,_wr,_wbj,1520700,_wb,_wR,4001610,5048576,12621440]⟩,⟨[_rQ,_ra,_rJ,_re,_rp,_r0,_rc,_rf,_rb,_rk,_rH],[1,_wa,8619830,529104,_wr,_wk,_wc,946608,_wb,2715639,1893216]⟩,⟨[_rQ,_ra,_re,_rp,_rU,_rc,_rb,_rk,_rs,_rZ],[1,_wa,529104,_wr,236652,_wc,_wb,822423,1577680,1046966]⟩,⟨[_rQ,_ra,_re,_rp,_rX,_rc,_rb,_rk,_rs,_rZ],[1,_wa,2349504,_wr,291264,_wc,_wb,1550583,485440,3959606]⟩,⟨[_rQ,_ra,_re,_rp,_r0,_rc,_rb,_rk,_rs,_rZ],[5,_wF,7378560,13833545,_wbf,_wK,_wG,13578195,_wI,43099150]⟩,⟨[_rQ,_ra,_re,_rp,_rt,_rM,_rc,_rb,_rk,_rs],[1,_wa,529104,_wr,1046966,236652,_wc,_wb,1769031,1577680]⟩,⟨[_rQ,_ra,_re,_rv,_rp,_rV,_rM,_rb,_rk,_rs],[16,_wl,14747460,2093932,44267344,_wu,2215983,_wm,17834836,14773220]⟩,⟨[_rQ,_ra,_rp,_rz,_rM,_rc,_rf,_rb,_rk,_rH,_rbv],[1,_wa,_wr,131072,184464,_wc,737856,_wb,929207,_wg,_wbe]⟩,⟨[_rQ,_ra,_re,_rp,_rM,_rc,_rb,_rk,_rs,_rZ],[1,_wa,529104,_wr,236652,_wc,_wb,1769031,1577680,1046966]⟩,⟨[_re,_rr,_ro,_rbK,_rbC],[1,1,1,1,2]⟩,⟨[_rQ,_ra,_re,_rp,_rg,_rq,_rV,_rz,_rb],[1,_wa,_wg,_wr,_wR,_wbe,_wc,_wk,_wb]⟩,⟨[_rQ,_ra,_rv,_rp,_rg,_rq,_rV,_r7,_rf,_rb,_rH],[1,_wa,_wk,_wr,1667063,_wbe,_wc,_wg,_wg,_wb,_w0]⟩,⟨[_rQ,_ra,_rp,_rq,_rz,_rm,_rf,_rb,_rbK,_rH,_rdd],[3,_wV,8300127,24266366,1566433,_wbg,4427136,_wW,7395311,8854272,12396500]⟩,⟨[_rJ,_rz,_r2,_rcm],[8,1,20,8]⟩,⟨[_rz,_rcd],[1,4]⟩,⟨[_rQ,_ra,_re,_rp,_rg,_rq,_rc,_rb,_rcn],[1,_wa,_wg,_wr,_wR,_wbe,_wc,_wb,_wbf]⟩,⟨[_rb3,_r2,_rcL],[1,1,2]⟩,⟨[_rQ,_ra,_rp,_rg,_rq,_rc,_rf,_ro,_rb,_rH,_rT],[1,_wa,_wr,1667063,4001610,_wc,_wg,1048576,_wb,_w0,_wI]⟩,⟨[_rj,_rbK],[1,1]⟩,⟨[_r9,_ra,_rh,_rbg,_rd,_rq,_rj,_rc,_rb],[1,_wa,_wj,_wh,_wf,_wt,_wo,_wc,_wb]⟩,⟨[_rbA,_rt,_rcw],[1,1,2]⟩,⟨[_rde,_rbg,_rbW,_rG,(_t _v15 (_k (-1))),_r5],[8,1,8,8,16,12]⟩,⟨[_r9,_ra,_rh,_rw,_rbL,_rg,_r1,_rc,_rb,_r5],[7,1572697,15801408,20347712,6290185,1787184,_wy,7025116,397537,_wn]⟩,⟨[_r9,_ra,_rh,_rw,_rbL,_rg,_rb4,_rc,_rb,_r5],[1,_wa,_wv,_wf,_wba,_wo,435664,_wc,_wb,_wn]⟩]
private lemma _H2:FQ.allOkW 0 _L2=true:=by decide +kernel
private lemma _c2(e:List Int)(i:Nat):FQ.ApplyRows e (FQ.getC _L2 i).rs:=FQ.applyCW e 0 _L2 _H2 i
private abbrev _L3:List FQ.C:=[⟨[_r9,_ra,_rl,_rh,_rbg,_rbw,_rg,_rc,_rb,_ru],[1,_wa,_wp,_wj,_wh,_wf,_wo,_wc,_wb,_wbk]⟩,⟨[_r9,_ra,_rbA,_rh,_rd,_rg,_rm,_ro,_rb,_r6,_rcx],[1,_wa,3999825,_wj,_wf,_wo,_wc,739068,_wb,_wn,7999650]⟩,⟨[_rl,_rbW,_rb5],[1,1,2]⟩,⟨[_rbA,_rbL,(_t _v11 (_k 3))],[1,1,2]⟩,⟨[_r9,_ra,_rl,_rcc,_rh,_rw,_rg,_r1,_rc,_rb,_rbG,(_t _v17 (_k 1))],[7,1572697,6290185,_wn,15801408,20347712,1787184,_wy,7025116,397537,12580370,_w6]⟩,⟨[_r9,_ra,_rl,_rcc,_rh,_rw,_rg,_rb4,_rc,_rb,_rbG,(_t _v17 (_k 1))],[1,_wa,_wba,_wn,_wv,_wf,_wo,435664,_wc,_wb,4784606,_w6]⟩,⟨[_r9,_ra,_rb3,_rh,_rw,_rg,_rm,_ro,_rb,(_l (_k 1) _v17),(_t _v0 (_k 7))],[1,_wa,_wn,_wj,_wf,_wo,_wc,739068,_wb,_w6,_wX]⟩,⟨[_rbA,(_t _v11 (_k 4)),(_l (_k 7) _v0)],[1,2,1]⟩,⟨[_r9,_ra,_rl,_rh,_rw,_rg,_r1,_rc,_rm,_rb,_rcM],[1,_wa,_wp,_wj,_wf,_wo,_wh,785756,_wh,_wb,_wbk]⟩,⟨[_r9,_ra,_rl,_rh,_rw,_rg,_rb4,_rc,_rm,_rb,_rcM],[1,_wa,_wp,1386016,_wf,_wo,_wh,132260,_wH,_wb,_wbk]⟩,⟨[_r9,_ra,_rP,_rb3,_rh,_rw,_rg,_rm,_ro,_rb,(_l (_k 1) _v17),(_l (_k (-4)) _v15)],[2,_w4,_wX,7620271,_wN,5813632,1603633,_wx,385127,_w5,15240542,2186018]⟩,⟨[_r9,_ra,_rh,_rbg,_rbw,_rg,_rc,_rm,_rb,_r6],[8,_wB,18058752,_wX,_wbl,2042496,2831528,5197176,_wC,_wbr]⟩,⟨[_rh,_rG,_rcy,_rr,_ro],[1,1,2,1,1]⟩,⟨[_rl,_rP,_rg,_rbl,_ru,_rco],[8,1,1,1,16,2]⟩,⟨[_rl,_rP,_rg,_rbr,_ru,_rco],[8,4,1,1,16,8]⟩,⟨[_r9,_ra,_rl,_rP,_rh,_rd,_rg,_rbs,_rm,_rr,_rb,_ru,_rco],[1,_wa,33654031,_wn,5874916,_wf,8229524,7235144,_wc,3617572,_wb,67308062,_w6]⟩,⟨[_r9,_ra,_rl,_rP,_rh,_rd,_rg,_rbi,_rm,_rr,_rb,_ru,_rco],[1,_wa,33654031,11591784,5874916,_wf,8229524,7235144,_wc,3617572,_wb,67308062,23183568]⟩,⟨[_rbH,_rcp,_rdf,_rcq],[1,2,1,4]⟩,⟨[_r9,_ra,_rl,_rP,_rh,_rd,_rg,_rcp,_rc7,_rm,_rr,_rb,_ru,_rco,_rcq],[1,_wa,_wbm,11591784,5874916,_wf,994380,14470288,7235144,_wc,3617572,_wb,9426910,23183568,28940576]⟩,⟨[_r9,_ra,_rh,_rd,_rw,_rg,_rcN,_rc,_rb,_r2],[1,_wa,_wv,_wba,514513,_wo,435664,_wc,_wb,_wn]⟩,⟨[_r9,_ra,_rl,_rh,_rd,_rg,_rcO,_rc,_rb,_ru,_r2],[7,1572697,13824969,21029376,20347712,1787184,_wy,7025116,397537,27649938,_wn]⟩,⟨[_r9,_ra,_rl,_rh,_rd,_rg,_rcP,_rc,_rb,_ru,_r2],[5,_wF,49707115,11286720,14534080,1276560,_wy,_wK,_wG,99414230,13069920]⟩,⟨[_r9,_ra,_rh,_rd,_rw,_rg,_rb4,_rc,_rb,_r2],[1,_wa,_wv,_wba,514513,_wo,435664,_wc,_wb,_wn]⟩,⟨[_r9,_ra,_rl,_rh,_rd,_rg,_rb6,_rce,_rc,_rf,_rb,_ru,_rcQ,_rcR],[1,_wa,_wbm,79024,_wf,6790272,_wn,_w6,_wc,2178320,_wb,9426910,17426560,4792304]⟩,⟨[(_l (_k 0) (_s (_m 2 _v12) _v8)),_rh,_rG,_rr,_rcz,_rbX],[2,1,1,1,1,4]⟩,⟨[_r9,_ra,_rD,_rh,_rw,_rg,_rb6,_rce,_rc,_rf,_rb,_rcQ,_rT,_rB],[2,_w4,3691597,2122385,5813632,3995936,_wX,2186018,_wx,_wba,_w5,4372036,7620271,7383194]⟩,⟨[_rE,_rJ,_r2,_rcR],[1,8,20,8]⟩,⟨[_rh,_rn,_rr,_rcz,_rbC],[1,1,1,1,2]⟩,⟨[_rbY,_rH,_rbX],[1,1,2]⟩,⟨[_rK,_ra,_rd,_rn,_rq,_rE,_rD,_rbH,_rc,_rf,_rb,_rB,(_t _v16 (_k 2))],[1,_wa,_wf,1249584,8276753,405944,8276928,3762240,_wc,_wj,_wb,16553856,7524480]⟩,⟨[_rcp,(_l (_k 2) _v16),(_t _v18 (_k 1))],[1,1,2]⟩,⟨[_rK,_ra,_rd,_rq,_rj,_rE,_rN,_rD,_rc,_rf,_rb,_rbo,_rB],[1,_wa,_wf,_wt,2512656,_wh,_wj,_wN,3260932,_wj,_wb,_wN,_w7]⟩]
private lemma _H3:FQ.allOkW 0 _L3=true:=by decide +kernel
private lemma _c3(e:List Int)(i:Nat):FQ.ApplyRows e (FQ.getC _L3 i).rs:=FQ.applyCW e 0 _L3 _H3 i
private abbrev _L4:List FQ.C:=[⟨[_rK,_ra,_rd,_rq,_rj,_rE,_rA,_rD,_rf,_rb,_r3,(_t _v1 (_k 5)),_rB],[1,_wa,_wf,_wt,2512656,_wh,_wc,_wN,_wj,_wb,_wx,3260932,_w7]⟩,⟨[_rn,_rq,_rE,_rI,(_l (_k 5) _v1),_rcA],[20,32,1,20,12,40]⟩,⟨[_rh,_rP,_rbY,_rr,_rJ,_rbZ,_rcG,_rcr],[1,1,2,1,2,2,1,4]⟩,⟨[_rK,_ra,_rd,_rj,_rN,_rP,_rD,_rc,_rf,_rJ,_rb,_rbZ,_rcf,_rb7],[1,_wa,_wf,6869296,4871328,_wn,_wN,5874916,_wj,_wbm,_wb,_w6,9742656,_w7]⟩,⟨[_rh,_rn,_rA,_rba,_rr,_rb8,_rcs],[1,1,1,1,1,2,2]⟩,⟨[_rK,_ra,_rd,_rn,_rq,_rE,_rA,_rbH,_rcp,_rf,_rb,_rb8,_rb9,(_t _v18 (_k 2))],[3,_wV,8720448,8766692,32858963,1468729,_wbg,16304660,32609320,6772032,_wW,6021528,29848724,65218640]⟩,⟨[_rK,_ra,_rd,_rq,_rj,_rbD,_rA,_rf,_rb,_rb8,_rb9,_rcJ],[1,_wa,_wf,_wt,2512656,3260932,_wc,_wj,_wb,_wx,_wN,12172400]⟩,⟨[_rh,_rn,_rE,_rbY,_rr,_rJ,(_t _v12 (_k 3)),(_t _v3 (_k (-3)))],[8,8,1,16,8,8,32,20]⟩,⟨[_rK,_ra,_rh,_rd,_rq,_rj,_rA,_rba,_rb,_rb8,(_l (_k (-3)) _v3)],[1,_wa,_wj,_wf,3999825,_wo,_wy,739068,_wb,_w8,_wn]⟩,⟨[_rK,_ra,_rh,_rd,_rq,_rj,_rbD,_rD,_rc,_rf,_rb,(_l (_k 3) _v12)],[1,_wa,2039512,_wf,_wt,473144,_wh,435664,_wc,_wh,_wb,_wH]⟩,⟨[_rK,_ra,_rh,_rd,_rq,_rj,_rP,_rc,_rb,_rbZ,_rcH],[1,_wa,_wj,_wf,514513,1997968,_wy,_wc,_wb,_w8,2613984]⟩,⟨[_rK,_ra,_rh,_rd,_rq,_rj,_rm,_ro,_rb,_rT],[1,_wa,_wj,_wf,3999825,_wo,_wc,739068,_wb,_wn]⟩,⟨[_rl,_rh,_rG,_rE,_rbY,_rr,_ru,_r5,_rbX],[8,8,8,1,16,8,16,20,32]⟩,⟨[_rl,_rE,_ru,_r5,_rcR],[8,1,16,20,8]⟩,⟨[_rN,_rc,_rcz,_rbP],[1,1,1,2]⟩,⟨[_rG,_rE,_rI,_r8,_rcS,_rcz],[20,1,20,40,32,12]⟩,⟨[_rbA,(_l (_k 3) _v0),_rcx],[1,1,2]⟩,⟨[_rK,_ra,_rl,_rw,_rG,_rbc,_rI,_rc,_rb,_r8,_rb5,_r5],[1,_wa,_wba,_wf,259376,564336,_wv,_wc,_wb,1029376,4784606,6415392]⟩,⟨[_rK,_ra,_rl,_rd,_rg,_rbc,_rP,_rc,_rb,_rcJ,_rb0,_ru],[1,_wa,3762415,_wf,4017552,564336,3762240,_wc,_wb,2138464,7524480,7524830]⟩,⟨[_rl,_rbQ,_ru],[1,1,2]⟩,⟨[_rbA,_rbR,_rcx],[1,1,2]⟩,⟨[_rK,_ra,_rh,_rw,_rbL,_rg,_rbc,_rc,_rb,_r5],[1,_wa,_wv,_wf,_wba,_wo,435664,_wc,_wb,_wn]⟩,⟨[_rK,_ra,_rl,_rh,_rbw,_rg,_rE,_rc,_rb,_rb5],[1,_wa,_wp,_wj,_wf,_wo,_wh,_wc,_wb,_wbk]⟩,⟨[_rD,(_l (_k 0) (_s (_k 1) _v8)),_rB],[1,1,2]⟩,⟨[_rbY,_rc8,_rcr],[1,1,2]⟩,⟨[_rK,_ra,_rh,_rd,_rw,_rg,_rbc,_rD,_rc,_rf,_rb,_rb7],[1,_wa,_wv,_wp,_wt,1126640,_wh,_wy,_wc,_wH,_wb,_w8]⟩,⟨[_rK,_ra,_rd,_rw,_rG,_rA,_rD,_rf,_rb,_rcg,_rcF,_rB,_rbh],[1,_wa,_wp,_wt,748276,_wc,_wN,_wj,_wb,3260932,_wH,_w7,_wx]⟩,⟨[_rg,_rN,_rc,_rcT,_rbo],[1,1,1,1,2]⟩,⟨[_rG,_rbc,_rA,_rI,_rba,_rr,_r3,_rbt,(_t (_s (_a _v8 (_m 4 _v0)) _v2) (_k 11))],[16,1,20,20,20,4,40,40,8]⟩,⟨[_rG,_rbc,_rA,_rI,_rba,_r3,_rbt,(_t _v4 (_k 1)),_rcS],[20,1,16,20,16,32,40,4,32]⟩,⟨[_rl,_rG,_rbc,_rr,_rbx,_rb5,_r5],[8,4,1,4,8,16,20]⟩,⟨[_rG,_rbc,_rI,_rbt,(_t _v4 (_k 1)),_r2],[4,1,4,8,4,16]⟩]
private lemma _H4:FQ.allOkW 0 _L4=true:=by decide +kernel
private lemma _c4(e:List Int)(i:Nat):FQ.ApplyRows e (FQ.getC _L4 i).rs:=FQ.applyCW e 0 _L4 _H4 i
private abbrev _L5:List FQ.C:=[⟨[_rK,_ra,_rh,_rw,_rbW,_rg,_rc,_rf,_rb,_rbJ,_rT],[1,_wa,_wv,_wf,_wX,1997968,_wc,_wy,_wb,_w8,_wn]⟩,⟨[_rK,_ra,_rh,_rbw,_rg,_rE,_rA,_rc,_rb,_r3,_rT],[8,_wB,18058752,_wbl,2042496,_wX,5197176,2831528,_wC,10394352,_wbr]⟩,⟨[_rK,_ra,_rd,_rw,_rg,_rbc,_rA,_rc,_rb,_r3,(_l (_k 1) _v4)],[1,_wa,_wp,_wt,_wo,_wh,_wH,132260,_wb,_wy,1386016]⟩,⟨[_rK,_ra,_rl,_rh,_rd,_rg,_rP,_rc,_rr,_rb,_rb1,_rbx,_ru],[1,_wa,_wbm,4871328,_wf,1997968,_wn,_wc,2613984,_wb,_w6,5227968,9426910]⟩,⟨[_rbY,_rbJ,_rcr],[1,1,2]⟩,⟨[_rct,_r5],[1,1]⟩,⟨[_rl,_rG,_rbc,_rr,_rcU,_rcs,_ru],[8,4,1,4,20,8,16]⟩,⟨[_rK,_ra,_rh,_rd,_rw,_rg,_rbc,_rc,_rf,_rb,_rb9],[1,_wa,_wv,_wp,_wt,1126640,_wh,_wc,_wH,_wb,_wy]⟩,⟨[_rn,(_l (_k 0) (_s (_g _v2) (_k 1)))],[1,1]⟩,⟨[_rg,(_l (_k 0) (_s _v2 (_k 2)))],[1,1]⟩,⟨[_rl,_rh,_rG,_rch,_rr,_ru,_r5,_rbx],[24,10,7,1,7,48,20,14]⟩,⟨[_rK,_ra,_rl,_rh,_rd,_rg,_rch,_rc,_rf,_rb,_ru,_rbJ],[1,_wa,1228143,2693008,_wf,473144,_wh,_wc,_wh,_wb,2456286,435664]⟩,⟨[_rK,_ra,_rl,_rh,_rd,_rg,_rci,_rc,_rb,_ru,_r5],[5,_wF,49707115,11286720,14534080,1276560,_wy,_wK,_wG,99414230,13069920]⟩,⟨[_rcy,_rbM],[1,1]⟩,⟨[_rl,_rbl,_ro,_ru,_r6],[6,1,1,12,1]⟩,⟨[_rG,_rbr,_ro,_r6],[3,1,4,4]⟩,⟨[_rl,_rg,_rbs,_rbM,_ru],[4,1,1,1,8]⟩,⟨[_rl,_rbi,_ro,_rbM,_ru,_r6],[2,1,1,1,4,1]⟩,⟨[_rcp,(_l (_k 0) _v16),_rcq],[1,1,2]⟩,⟨[_rt,_rbl,_ro,_r6],[6,1,1,1]⟩,⟨[_rt,_rbH,_rbs,_rcV,_ro,_rbM,_r6,_rcq],[2,1,1,2,1,2,1,4]⟩,⟨[_rt,_rbi,_ro,_rbM,_r6],[2,1,1,1,1]⟩,⟨[_rbH,_rdf,_rcV,_rcq],[1,1,2,4]⟩,⟨[_rbA,_rG,_rc7,_rcV,_ro,_rbM,_r6,_rcq,_rcx],[2,1,1,2,1,1,1,4,4]⟩,⟨[_rc9,_rG,_rE,_rc7,_rcV,_ro,_rbM,(_t _v18 (_k (-2)))],[32,20,1,20,40,12,20,80]⟩,⟨[_rbA,_rcB,(_t _v11 (_k 5))],[1,1,2]⟩,⟨[_rK,_ra,_rl,_rh,_rw,_rg,_rbc,_rc,_rb,(_l (_k 5) _v11),(_t _v3 (_k 4))],[1,_wa,_wba,_wv,_wf,_wo,435664,_wc,_wb,4784606,_wn]⟩,⟨[_rK,_ra,_rl,_rh,_rw,_rg,_rch,_rc,_rb,(_l (_k 5) _v11),(_t _v3 (_k 4))],[7,1572697,34172681,21029376,20347712,1787184,_wy,7025116,397537,68345362,_wn]⟩,⟨[_rK,_ra,_rl,_rh,_rw,_rg,_rci,_rc,_rb,(_l (_k 5) _v11),(_t _v3 (_k 4))],[5,_wF,64241195,11286720,14534080,1276560,_wy,_wK,_wG,128482390,13069920]⟩,⟨[_rK,_ra,_rh,_rw,_rg,_rbc,_rE,_rm,_rb,(_l (_k 4) _v3)],[8,_wB,15227224,_wbl,2042496,707882,385127,_wU,_wC,_wbr]⟩,⟨[_rK,_ra,_rh,_rw,_rg,_rch,_rE,_rm,_rb,(_l (_k 4) _v3)],[136,30555256,315493368,395326976,34722432,2831528,10086569,136487968,7723576,334141100]⟩,⟨[_rK,_ra,_rh,_rw,_rg,_rci,_rE,_rm,_rb,(_l (_k 4) _v3)],[40,8986840,90293760,116272640,10212480,404504,3442525,40143520,2271640,97325020]⟩]
private lemma _H5:FQ.allOkW 0 _L5=true:=by decide +kernel
private lemma _c5(e:List Int)(i:Nat):FQ.ApplyRows e (FQ.getC _L5 i).rs:=FQ.applyCW e 0 _L5 _H5 i
private abbrev _L6:List FQ.C:=[⟨[_rK,_ra,_rl,_rh,_rbw,_rg,_rE,_rc,_rb,_rbG],[1,_wa,_wp,_wj,_wf,_wo,_wh,_wc,_wb,_wbk]⟩,⟨[_rK,_ra,_rw,_rc9,_rG,_rE,_rI,_rb6,_rce,_rc,_rf,_rb,(_t _v15 (_k (-4))),(_l (_k (-2)) _v18)],[1,_wa,_wf,5369937,1249584,405944,8276928,_wN,_w7,_wc,_wj,_wb,16553856,18058752]⟩,⟨[_rK,_ra,_rh,_rw,_rcB,_rg,_rbc,_rb6,_rce,_rc,_rf,_rb,(_l (_k (-2)) _v18)],[13,2920723,15404224,37788608,22386659,16388976,2396152,_w6,17426560,_wbp,_wn,738283,34853120]⟩,⟨[_rK,_ra,_rh,_rw,_rcB,_rg,_rch,_rc,_ro,_rb],[1,_wa,2910840,_wf,4134959,_wo,_wh,_wc,_wh,_wb]⟩,⟨[_rK,_ra,_rh,_rw,_rcB,_rg,_rci,_rb6,_rce,_rc,_rf,_rb,(_l (_k (-2)) _v18)],[25,5616775,49898640,72670400,190506775,25987680,4792304,13069920,26139840,25089700,6534960,1419775,52279680]⟩,⟨[_rK,_ra,_rl,_rh,_rw,_rg,_rP,_rc,_rr,_rb,_rbG,(_l (_k (-4)) _v15),_rbC],[1,_wa,7620271,4871328,_wf,1997968,_wn,_wc,2613984,_wb,15240542,_w6,5227968]⟩,⟨[_rK,_ra,_rh,_rw,_rg,_rbc,_rI,_rD,_rc,_rf,_rb,_rB,(_t _v15 (_k (-3)))],[32,7189472,3477076,93018112,33453892,7620271,_wbr,76553696,32114816,38276848,1817312,153107392,25985880]⟩,⟨[_rK,_ra,_rl,_rh,_rw,_rg,_rN,_rP,_rc,_rb,_rbG,(_l (_k (-3)) _v15),_rbo],[1,_wa,7620271,_wj,_wf,4611952,2613984,_wn,3617572,_wb,15240542,_w6,5227968]⟩,⟨[_rK,_ra,_rl,_rh,_rw,_rg,_rbc,_rA,_rb,_rbG,_r3,_r6],[1,_wa,385127,1518276,_wf,_wo,184767,_wc,_wb,770254,_wx,661300]⟩,⟨[_rK,_ra,_rl,_rh,_rw,_rg,_rch,_rD,_rc,_rf,_rb,_rbG,_rB],[1,_wa,4134959,2693008,_wf,473144,_wh,435664,_wc,_wh,_wb,8269918,_wH]⟩,⟨[_rK,_ra,_rl,_rh,_rw,_rg,_rci,_rD,_rc,_rf,_rb,_rbG,_rB],[1,_wa,7620271,1603848,_wf,908808,_wh,1306992,_wc,653496,_wb,15240542,2613984]⟩,⟨[_rK,_ra,_rh,_rbw,_rg,_rE,_rc,_rm,_rb,_r6],[8,_wB,18058752,_wbl,2042496,_wX,2831528,5197176,_wC,_wbr]⟩,⟨[_rK,_ra,_rl,_rh,_rd,_rg,_rb6,_rce,_rc,_rr,_rb,_ru,_rcQ,_rbC],[1,_wa,_wbm,4871328,_wf,1997968,_wn,_w6,_wc,2613984,_wb,9426910,17426560,9584608]⟩,⟨[_rK,_ra,_rh,_rw,_rg,_rD,_rb6,_rce,_rc,_rf,_rb,_r6,_rcQ,_rB],[2,_w4,2122385,5813632,3995936,3691597,_wX,2186018,_wx,_wba,_w5,7620271,4372036,7383194]⟩,⟨[_rG,_rbF,_rbY,_rr,_ro,_rbX],[1,1,2,1,2,4]⟩,⟨[_rK,_ra,_rbE,_rd,_rw,_rg,_rbF,_rD,_rc,_rf,_rb,_rB],[1,_wa,_wh,_wp,_wt,1383984,1128672,_wj,_wc,1128672,_wb,_wN]⟩,⟨[(_l (_k 0) (_s (_m 2 _v11) _v0)),_rt,_rcw],[1,1,2]⟩,⟨[_re,_rG,_rbY,_rr,_ro,_rbX],[1,1,2,1,1,4]⟩,⟨[_re,_rG,_rA,_rba,_rr,_rbh,_rbp],[1,1,1,1,1,2,2]⟩,⟨[_rl,_rG,(_l (_k 0) (_a (_s (_a (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0)) (_m 4 _v4)) (_m 4 _v1)) (_k (-4)))),_rr,_ru,_rbx,_r5],[8,4,1,4,16,8,20]⟩,⟨[(_l (_k 0) (_s (_m 2 _v11) _v0)),_rbL,(_t _v11 (_k 3))],[1,1,2]⟩,⟨[_re,_rn,_rbz,_rr,_rbC],[1,1,1,1,2]⟩,⟨[_rcC,_ra,_r4,_rd,_rq,_rj,_rby,_rc,_rf,_rb,_rH],[1,_wa,_wh,_wf,_wt,2512656,_wj,_wc,_wj,_wb,_wN]⟩,⟨[_rl,_r4,_rby,_ru,(_t _v3 (_k 2))],[8,1,8,16,20]⟩,⟨[_rcC,_ra,_rbW,_rw,_rg,_rby,_rD,_rc,_rf,_rb,_rB,_rcW],[1,_wa,_wX,_wf,2512656,_wv,_wN,_wc,_wj,_wb,_w7,_wn]⟩,⟨[_rcC,_ra,_rbL,_r4,_rw,_rg,_rby,_rD,_rc,_rf,_rb,_rB],[1,_wa,_wp,_wh,_wf,2512656,_wj,_wN,_wc,_wj,_wb,_w7]⟩,⟨[_rcC,_ra,_rbw,_re,_r4,_rg,_rbz,_rc,_rb,_rcW],[8,_wB,_wbl,18058752,_wX,2042496,5197176,_wU,_wC,_wbr]⟩,⟨[_rcC,_ra,_rl,_rP,_rd,_rg,_rby,_rD,_rc,_rf,_rb,_ru,_rB,_rb0],[1,_wa,_wbm,_wn,_wf,6869296,4871328,_wN,_wc,_wj,_wb,9426910,_w7,_w6]⟩,⟨[_ry,_ra,_re,_rv,_rd,_rm,_rr,_rb,_rk,_rbk,_rda],[8,_wB,20315921,_wy,_wbl,_wU,_wt,_wC,4299665,5771535,4514338]⟩,⟨[_ry,_ra,_re,_rv,_rd,_rm,_rb,_rk,_rbk,_r5],[8,_wB,18058752,3999825,_wbl,_wU,_wC,2042496,26086056,45143380]⟩,⟨[_ry,_ra,_re,_rd,_rm,_ro,_rb,_rk,_r6,(_t _v0 (_k 2))],[1,_wa,_wj,_wf,_wc,739068,_wb,_wo,_wn,3999825]⟩,⟨[_rn,_rI,_ro,_r6,(_t _v15 (_k (-1))),_rcS],[1,1,1,1,2,2]⟩]
private lemma _H6:FQ.allOkW 0 _L6=true:=by decide +kernel
private lemma _c6(e:List Int)(i:Nat):FQ.ApplyRows e (FQ.getC _L6 i).rs:=FQ.applyCW e 0 _L6 _H6 i
private abbrev _L7:List FQ.C:=[⟨[_rbA,_rcx,(_l (_k 3) _v0)],[1,2,1]⟩,⟨[_rl,_rv,_rbG,(_t _v3 (_k 3)),_rbk],[8,1,16,20,8]⟩,⟨[_ry,_ra,_re,_rw,_rm,_rr,_ro,_rb,_rk,(_l (_k 3) _v3),(_t (_s (_a _v8 (_m 4 _v0)) _v2) (_k 27))],[8,_wB,19151761,_wbl,_wU,_wX,7005553,_wC,3135505,34853120,2186018]⟩,⟨[_ry,_ra,_rbA,_re,_rw,_rm,_ro,_rb,_rk,(_l (_k 3) _v3),(_t _v11 (_k 4))],[1,_wa,_wX,_wj,_wf,_wc,739068,_wb,_wo,_wn,2186018]⟩,⟨[_rl,_rc9,_rcM],[1,1,2]⟩,⟨[_ry,_ra,_re,_rv,_rw,_rcB,_rm,_rb,_rk,_rbk],[1,_wa,_wj,_wh,_wf,_wp,_wc,_wb,_wo,_wc]⟩,⟨[_ry,_ra,_rl,_re,_rv,_rbw,_rc,_rb,_rk,_rcM],[1,_wa,_wp,_wj,_wh,_wf,_wc,_wb,_wo,_wbk]⟩,⟨[_ry,_ra,_re,_rw,_rm,_rf,_rb,_rk,(_l (_k 27) (_s (_a _v8 (_m 4 _v0)) _v2)),_rbe,_rbk],[8,_wB,17409105,_wbl,_wU,_wp,_wC,1392849,_wbk,6970624,8678351]⟩,⟨[_ry,_ra,_rl,_re,_rv,_rbw,_rc,_rb,_rk,_rb5],[1,_wa,_wp,_wj,_wh,_wf,_wc,_wb,_wo,_wbk]⟩,⟨[_ry,_ra,_re,_rd,_rP,_rm,_rb,_rk,_rbk,_rcX,_rco],[1,_wa,_wj,_wf,_wn,_wc,_wb,4611952,3617572,_wbm,_w6]⟩,⟨[_ry,_ra,_re,_rv,_rd,_rP,_rm,_rb,_rk,_rbk,_rb0],[32,7189472,72235008,_wbm,93018112,45143380,32114816,1817312,53313364,59200844,90286760]⟩,⟨[_ry,_ra,_re,_rd,_rm,_rf,_rb,_rk,_rbk,_rcY,_rs],[8,_wB,13345297,_wbl,_wU,_wbm,_wC,32182161,33654031,9426910,34853120]⟩,⟨[_ry,_ra,_rd,_rw,_rbb,_rD,_rc,_rf,_rb,_rk,_rB,_rcd],[1,_wa,_wp,_wt,_wj,_wN,_wc,_wj,_wb,9284688,_w7,8158048]⟩,⟨[_ry,_ra,_re,_rd,_rU,_rD,_rc,_rf,_rb,_rbQ,_rk,_rB],[1,_wa,_wv,_wf,_wh,_wy,_wc,_wH,_wb,_wt,_wo,_w8]⟩,⟨[_ry,_ra,_rl,_re,_rw,_rU,_rD,_rc,_rf,_rb,_rk,_rbG,_rB],[1,_wa,_wp,_wv,_wf,_wh,_wy,_wc,_wH,_wb,_wo,_wbk,_w8]⟩,⟨[_ry,_ra,_re,_rd,_rw,_rU,_rD,_rc,_rf,_rb,_rk,_rb7],[1,_wa,_wv,_wp,_wt,_wh,_wy,_wc,_wH,_wb,_wo,_w8]⟩,⟨[_ry,_ra,_rv,_rd,_rw,_rN,_rD,_rc,_rf,_rb,_rk,_rB,_rbP],[1,_wa,_wh,_wp,_wt,_wj,_wN,3260932,_wj,_wb,2512656,_w7,_wN]⟩,⟨[_ry,_ra,_rv,_rd,_rw,_rA,_rD,_rf,_rb,_rk,_rcm,_rB,_rbh],[1,_wa,_wh,_wp,_wt,_wc,_wN,_wj,_wb,2512656,3260932,_w7,_wx]⟩,⟨[_rbW,_rn,_rbb,_rD,_rbH,_rbN,_rcZ,_rB],[32,17,1,20,20,13,40,40]⟩,⟨[_ry,_ra,_rw,_rbL,_rU,_rD,_rc,_rf,_rb,_rcg,_rk,_rB],[1,_wa,_wf,_wp,_wh,2772032,_wc,1386016,_wb,_wv,_wo,5544064]⟩,⟨[_ry,_ra,_re,_rv,_rbw,_rD,_rbH,_rc,_rf,_rb,_rk,_rcZ,_rB],[32,7189472,64439244,7620271,93018112,28584468,_wbr,32114816,7795764,1817312,2972808,25985880,57168936]⟩,⟨[_rn,_rU,_rr,_rc0,_rbN,_rdg],[20,1,4,20,20,8]⟩,⟨[_rn,_rU,_rr,_rc0,_rbN,_r5,_rbx],[12,1,4,4,4,16,8]⟩,⟨[_ry,_ra,_re,_rw,_rD,_rb6,_rc,_rf,_rb,_rk,(_l (_k 0) _v16),_r6,_rB],[2,_w4,2122385,5813632,3691597,_wX,_wx,_wba,_w5,3995936,2186018,7620271,7383194]⟩,⟨[_rI,(_l (_k (-1)) (_s (_a (_a _v1 _v2) _v3) (_m 2 _v0))),_r8],[1,1,2]⟩,⟨[_rP,_rD,_rbH,_rb0,(_t _v16 (_k 1)),_rB],[1,1,1,2,2,2]⟩,⟨[_ry,_ra,_rd,_rU,_rD,_rc,_rf,_rb,_rcg,_rk,_rdh,_rB],[4,_wL,11627264,_wH,13345297,_wY,5544064,_wM,2058752,3278417,_wt,26690594]⟩,⟨[_ry,_ra,_rd,_rP,_rD,_rc,_rf,_rb,_rcg,_rk,_rb0,_rdi,_rB],[4,_wL,11627264,17426560,13345297,_wY,_w7,_wM,19485312,3278417,34853120,_wbm,26690594]⟩,⟨[_ry,_ra,_rd,_rw,_rU,_rc,_rf,_rb,_rcg,_rk,_rbJ],[1,_wa,_wp,_wt,_wh,_wc,1386016,_wb,_wv,_wo,2772032]⟩,⟨[_re,_rbY,_rr,_rcT,_rcr],[1,2,1,1,4]⟩,⟨[_ry,_ra,_re,_rw,_rbW,_rD,_rc,_rf,_rb,_rct,_rk,_rB],[1,_wa,_wv,_wf,_wX,_w8,_wc,_wy,_wb,_wn,1997968,6970624]⟩,⟨[_ry,_ra,_rl,_re,_rw,_rU,_rD,_rc,_rf,_rb,_rk,_rB,_rbG],[1,_wa,_wp,_wv,_wf,_wh,_wy,_wc,_wH,_wb,_wo,_w8,_wbk]⟩]
private lemma _H7:FQ.allOkW 0 _L7=true:=by decide +kernel
private lemma _c7(e:List Int)(i:Nat):FQ.ApplyRows e (FQ.getC _L7 i).rs:=FQ.applyCW e 0 _L7 _H7 i
private abbrev _L8:List FQ.C:=[⟨[_ry,_ra,_re,_rv,_rbw,_rc,_rf,_rb,_rct,_rk,_rH],[8,_wB,12861576,_wX,_wbl,_wU,5197176,_wC,_wbr,7239672,10394352]⟩,⟨[_ry,_ra,_re,_rd,_rw,_rn,_rU,_rc,_rb,_rcU],[1,_wa,_wv,_wba,514513,1487344,435664,_wc,_wb,_wn]⟩,⟨[_ry,_ra,_rd,_rN,_rX,_rD,_rc,_rf,_rJ,_rb,_rk,_rB,_rbo],[1,_wa,_wf,2693008,_wh,5821680,3696596,2910840,1228143,_wb,3819648,11643360,5386016]⟩,⟨[_ry,_ra,_re,_rd,_rbb,_rA,_rX,_rc,_rb,_rk,_r3],[16,_wl,42889011,46509056,1228143,_w8,_wt,12572096,_wm,14540928,6970624]⟩,⟨[_ry,_ra,_re,_rd,_r0,_rD,_rc,_rf,_rJ,_rb,_rk,_rB],[1,_wa,1603848,_wf,_wh,1306992,_wc,653496,_wbm,_wb,1997968,2613984]⟩,⟨[_ry,_ra,_re,_rd,_rM,_rq,_rc,_rf,_rb,_rk,_rH],[1,_wa,_wv,_wf,_wh,_wt,_wc,_wH,_wb,1126640,_wy]⟩,⟨[_ry,_ra,_rd,_rw,_rz,_rD,_rc,_rf,_rb,_rk,_rB,_rcR],[1,_wa,_wp,_wt,_wh,_wN,_wc,_wj,_wb,2512656,_w7,_wj]⟩,⟨[_ry,_ra,_re,_rd,_rM,_rD,_rc,_rf,_rb,_rbQ,_rk,_rB],[1,_wa,_wv,_wf,_wh,_wy,_wc,_wH,_wb,_wt,1126640,_w8]⟩,⟨[_ry,_ra,_rl,_re,_rw,_rM,_rD,_rc,_rf,_rb,_rk,_rbG,_rB],[1,_wa,_wp,_wv,_wf,_wh,_wy,_wc,_wH,_wb,1126640,_wbk,_w8]⟩,⟨[_ry,_ra,_rl,_re,_rbw,_rz,_rc,_rb,_rk,_rb5],[1,_wa,_wp,_wj,_wf,_wh,_wc,_wb,_wo,_wbk]⟩,⟨[_ry,_ra,_rd,_rw,_rM,_rN,_rc,_rf,_rb,_rc8,_rk,_rcu],[1,_wa,_wp,_wt,_wh,_wv,1518276,1386016,_wb,2772032,1641328,1029376]⟩,⟨[_ry,_ra,_re,_rd,_rw,_rM,_rA,_rc,_rb,_rk,_rcl],[1,_wa,1386016,_wp,_wt,_wh,_wH,132260,_wb,_wo,_wy]⟩,⟨[_ry,_ra,_rd,_rw,_rz,_rA,_rD,_rf,_rb,_rk,_rcm,_rB,_rbh],[1,_wa,_wp,_wt,_wh,_wc,_wN,_wj,_wb,2512656,3260932,_w7,_wx]⟩,⟨[_rbW,_rn,_rz,_rD,_rbH,_rbN,_rcZ,_rB],[32,20,1,20,20,12,40,40]⟩,⟨[_ry,_ra,_rw,_rbL,_rM,_rD,_rc,_rf,_rb,_rcg,_rk,_rB],[1,_wa,_wf,_wp,_wh,2772032,_wc,1386016,_wb,_wv,1126640,5544064]⟩,⟨[_ry,_ra,_re,_rbw,_rz,_rD,_rbH,_rc,_rf,_rb,_rk,_rcZ,_rB],[32,7189472,64439244,93018112,7620271,28584468,_wbr,32114816,7795764,1817312,2972808,25985880,57168936]⟩,⟨[_rn,_rM,_rr,_rc0,_rbN,_rdg],[16,1,4,20,20,8]⟩,⟨[_ry,_ra,_rw,_rn,_rM,_rc,_rb,_rc0,_rbN,_r5],[2,_w4,5813632,2911055,1128672,_wx,_w5,3421679,_wba,10438481]⟩,⟨[_ry,_ra,_rd,_rM,_rN,_rD,_rc,_rf,_rb,_rk,_rbo,_rdh,_rB],[4,_wL,11627264,_wH,2058752,13345297,6073104,5544064,_wM,8822481,4117504,_wt,26690594]⟩,⟨[_ry,_ra,_rd,_rN,_rP,_rD,_rc,_rf,_rb,_rk,_rbo,_rb0,_rdi,_rB],[4,_wL,11627264,19485312,17426560,13345297,23499664,_w7,_wM,22763729,38970624,34853120,_wbm,26690594]⟩,⟨[_rn,_rA,_rba,_rcg,_r3],[1,1,1,1,2]⟩,⟨[_re,_rr,_rcT,_rbx],[1,1,1,2]⟩,⟨[_ry,_ra,_re,_rd,_rw,_rM,_rD,_rc,_rf,_rb,_rk,_rb7],[1,_wa,_wv,_wp,_wt,_wh,_wy,_wc,_wH,_wb,1126640,_w8]⟩,⟨[_ry,_ra,_re,_rw,_rbW,_rA,_rD,_rf,_rb,_rct,_rk,_rB,_rbh],[1,_wa,1518276,_wf,_wX,_wc,1478136,739068,_wb,_wn,994380,2956272,_wx]⟩,⟨[_ry,_ra,_re,_rbw,_rz,_rA,_rc,_rb,_rct,_rk,_rbh],[8,_wB,18058752,_wbl,_wX,5197176,2831528,_wC,_wbr,2042496,10394352]⟩,⟨[_ry,_ra,_re,_rd,_rw,_rM,_rc,_rb,_rcU,_rk],[1,_wa,_wv,_wba,514513,435664,_wc,_wb,_wn,_wo]⟩,⟨[_rV,_rN,_rbq,_rbP],[1,1,1,2]⟩,⟨[_ry,_ra,_re,_rd,_rM,_rV,_rD,_rf,_rb,_rbQ,_rk,_rB],[1,_wa,_wv,_wf,_wh,_wc,_wy,_wH,_wb,_wt,1126640,_w8]⟩,⟨[_ry,_ra,_rl,_re,_rw,_rM,_rV,_rD,_rf,_rb,_rk,_rB,_rb5],[1,_wa,_wp,_wv,_wf,_wh,_wc,_wy,_wH,_wb,1126640,_w8,_wbk]⟩,⟨[_ry,_ra,_re,_rd,_rw,_rM,_rV,_rf,_rb,_rc8,_rk],[1,_wa,_wv,_wp,_wt,_wh,_wc,_wH,_wb,_wy,1126640]⟩,⟨[_ry,_ra,_rd,_rw,_rM,_rV,_rD,_rf,_rb,_rk,_rB,_rcd],[1,_wa,_wp,_wt,282168,_wc,_wj,1128672,_wb,1383984,_wN,257344]⟩,⟨[_ry,_ra,_rv,_rd,_rw,_rV,_rD,_rf,_rb,_rk,_rB,_rcm],[1,_wa,_wh,_wp,_wt,_wc,_wN,_wj,_wb,2512656,_w7,_wj]⟩]
private lemma _H8:FQ.allOkW 0 _L8=true:=by decide +kernel
private lemma _c8(e:List Int)(i:Nat):FQ.ApplyRows e (FQ.getC _L8 i).rs:=FQ.applyCW e 0 _L8 _H8 i
private abbrev _L9:List FQ.C:=[⟨[_rV,_rN,_rbo,_rbN],[1,1,2,1]⟩,⟨[_rV,_rN,_rcT,_rk,_rcu],[1,1,1,1,2]⟩,⟨[_ry,_ra,_re,_rd,_rw,_rM,_rV,_rA,_rb,_rk,_rcl],[1,_wa,1386016,_wp,_wt,_wh,132260,_wH,_wb,_wo,_wy]⟩,⟨[_ry,_ra,_re,_rw,_rM,_rV,_rD,_rf,_rb,_rct,_rk,_rB],[8,_wB,4117504,_wbl,_wX,_wU,19138424,9569212,_wC,_wbr,11611708,38276848]⟩,⟨[_ry,_ra,_re,_rd,_rw,_rM,_rV,_rb,_rcU,_rk],[1,_wa,_wv,_wba,514513,435664,_wc,_wb,_wn,_wo]⟩,⟨[_ry,_ra,_re,_rd,_rw,_rM,(_l (_k 0) (_s (_g _v3) (_k 2))),_rc,_rb,_rk],[1,_wa,_wv,_wba,514513,435664,_wn,_wc,_wb,_wo]⟩,⟨[_ry,_ra,_re,_rd,_rg,_rq,_rU,_rD,_rc,_rf,_rb,_rB],[1,_wa,_wv,_wf,_wo,_wt,_wh,_wy,_wc,_wH,_wb,_w8]⟩,⟨[_ry,_ra,_rv,_rd,_rq,_rD,_rbH,_rcp,_rc,_rf,_rb,_rbK,_rB,(_t _v18 (_k 1))],[1,_wa,405944,_wf,8276753,8276928,3762240,7524480,_wc,_wj,_wb,1249584,16553856,15048960]⟩,⟨[_rcc,_rv,_rJ,(_t _v17 (_k 0)),_rcm],[20,1,8,40,8]⟩,⟨[_rv,_rq,_rI,_rbK,_rbN,_rcA],[1,32,20,20,12,40]⟩,⟨[_ry,_ra,_re,_rd,_rg,_rN,_rP,_rc,_rJ,_rb,_rbo,_rbZ],[1,_wa,_wj,_wf,4611952,2613984,_wn,3617572,_wbm,_wb,5227968,_w6]⟩,⟨[_ry,_ra,_rb3,_re,_rd,_rg,_rq,_rm,_rf,_rb,_rH,_rcL],[1,_wa,_wn,1518276,_wf,994380,3999825,_wc,739068,_wb,1478136,_w6]⟩,⟨[_re,_rA,_rba,_rr,_rbK,_r3,_rbx],[1,1,1,1,1,2,2]⟩,⟨[_rv,_rN,_rc,_rJ,_rcf,_rcG],[1,8,8,8,16,20]⟩,⟨[_ry,_ra,_re,_rd,_rg,_rA,_rX,_rc,_rJ,_rb,_rb8],[1,_wa,2910840,_wf,908808,_wh,_wh,785756,1228143,_wb,435664]⟩,⟨[_rb3,_rcG,(_l (_k (-1)) _v17)],[1,1,2]⟩,⟨[_ry,_ra,_re,_rd,_rg,_rq,_rA,_rD,_rf,_rb,_r3,_rb7,_rcH],[1,_wa,1518276,_wf,994380,3999825,_wc,1478136,739068,_wb,_wx,2956272,_wn]⟩,⟨[_rcc,_rv,_rq,_rI,_rbK,(_t _v17 (_k 0)),_rcA],[12,1,8,8,8,24,16]⟩,⟨[_ry,_ra,_re,_rd,_rg,_r0,_rP,_rc,_rJ,_rb,_rbZ],[5,_wF,11286720,14534080,9989840,_wH,_wn,_wK,23567275,_wG,_w6]⟩,⟨[_rh,_rn,_rb2,_rr,_ro,(_t _v12 (_k 0))],[1,1,2,1,1,4]⟩,⟨[_rh,_rbg,_rn,_rr,_rJ,_rck,_rbp],[8,1,8,8,8,20,16]⟩,⟨[_rb2,_rbj,_rbX],[1,1,2]⟩,⟨[_rbd,_rd,_ra,_rh,_rq,_rj,(_l (_k 0) (_a (_s (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0)) _v1) (_k 13))),_rL,_rx,_rc,_rf,_rb,_rB],[1,_wd,_wa,1154776,_wE,625,_wA,632272,929728,_wc,_wA,_wb,_w9]⟩,⟨[_rbd,_rd,_ra,_rh,_rbg,_rq,_rj,_rL,_rm,_rf,_rb,_rW,_rca],[2,10000,_w4,1379824,186125,6514644,930978,_wbn,_wx,_we,_w5,6248000,8922940]⟩,⟨[_rbg,_rt,_rbl,_ro],[1,128,20,12]⟩,⟨[_rbg,_rt,_rG,_rbr,_ro],[1,8,15,5,12]⟩,⟨[_rh,_rg,_rt,_rbs,_rr,_ro],[1,1,8,2,1,1]⟩,⟨[_rh,_rbg,_rt,_rG,_rbi,_rr,_ro],[10,1,48,10,20,10,22]⟩,⟨[_rbd,_rd,_ra,_rcN,_rh,_rg,_r1,_rx,_rs,_rc,_rb],[16,_wz,_wl,1504865,17515132,9679164,2816944,_wS,_wbb,_wu,_wm]⟩,⟨[_rbd,_rd,_ra,_rcO,_rh,_rg,_r1,_rx,_rs,_rc,_rb],[104,520000,23365784,4514595,166518633,17768616,25834461,162448000,50581760,104373152,5906264]⟩,⟨[_rbd,_rd,_ra,_rcP,_rh,_rg,_r1,_rx,_rs,_rc,_rb],[16,_wz,_wl,300973,_w1,3659704,_wP,_wS,8707880,_wu,_wm]⟩,⟨[_rbd,_rd,_ra,_rl,_rh,_rg,_rb4,_rx,_rs,_rc,_rb,_ru],[1,_wd,_wa,_wbo,522504,1265169,237102,_we,1580680,_wc,_wb,2112708]⟩]
private lemma _H9:FQ.allOkW 0 _L9=true:=by decide +kernel
private lemma _c9(e:List Int)(i:Nat):FQ.ApplyRows e (FQ.getC _L9 i).rs:=FQ.applyCW e 0 _L9 _H9 i
private abbrev _L10:List FQ.C:=[⟨[_rbd,_rd,_ra,_rh,_rg,_rt,_r1,_rbm,_rc,_rm,_rf,_rb],[1,_wd,_wa,689912,2027489,_wbc,238036,_wT,140752,862836,_wT,_wb]⟩,⟨[_rbd,_rd,_ra,_rh,_rbg,_rg,_rt,_rb4,_rbm,_rm,_rf,_rb],[1,_wd,_wa,311124,143339,2027489,_wbc,94697,_wT,_wc,_wT,_wb]⟩,⟨[_rbd,_rd,_ra,_rh,_rbg,_rt,_rG,_rbI,_rc,_rm,_rf,_rb],[1,_wd,_wa,689912,394236,2276066,_wD,_wT,847388,156200,_wT,_wb]⟩,⟨[_rbd,_rd,_ra,_rh,_rg,_rt,_r1,_rx,_rbf,_rc,_rb],[13,65000,2920723,19121856,8543797,16261690,_wJ,13983280,_ws,_wbp,738283]⟩,⟨[_rbd,_rd,_ra,_rh,_rbg,_rg,_rt,_rb4,_rbf,_rc,_rb],[1,_wd,_wa,533712,3736,2808489,7274466,234300,_we,_wc,_wb]⟩,⟨[_rbd,_rd,_ra,_rh,_rbg,_rg,_rt,_rbB,_rc,_rb],[1,_wd,_wa,_wi,_wA,1246489,4775266,_we,_wc,_wb]⟩,⟨[_rbd,_rd,_ra,_rbW,_rh,_rg,_r1,_rx,_rR,_rc,_rb],[13,65000,2920723,9029190,19121856,2221077,_wJ,13983280,_ws,_wbp,738283]⟩,⟨[_rbd,_rd,_ra,_rbL,_rcN,_rh,_rg,_r1,_rR,_rc,_rb],[3,15000,_wV,3079398,699164,1616080,3739467,14944,4686000,_wbg,_wW]⟩,⟨[_rbd,_rd,_ra,_rbL,_rcO,_rh,_rg,_rx,_rR,_rc,_rb],[13,65000,2920723,51668922,_wJ,30502752,2221077,13983280,_ws,_wbp,738283]⟩,⟨[_rbd,_rd,_ra,_rbL,_rcP,_rh,_rg,_rx,_rR,_rc,_rb],[5,25000,_wF,43218090,_w9,_wbh,4745165,1487280,_ws,_wK,_wG]⟩,⟨[_rbd,_rd,_ra,_rcN,_rh,_rg,_r1,_rx,_rR,_rc,_rb],[16,_wz,_wl,1504865,17515132,9679164,2816944,_wbq,_wbb,_wu,_wm]⟩,⟨[_rbd,_rd,_ra,_rcO,_rh,_rg,_r1,_rx,_rR,_rc,_rb],[104,520000,23365784,4514595,166518633,17768616,25834461,111866240,50581760,104373152,5906264]⟩,⟨[_rbd,_rd,_ra,_rcP,_rh,_rg,_r1,_rx,_rR,_rc,_rb],[16,_wz,_wl,300973,_w1,3659704,_wP,16284120,8707880,_wu,_wm]⟩,⟨[_rbd,_rd,_ra,_rh,_rg,_rt,_rb4,_rR,_rc,_rm,_rb],[1,_wd,_wa,518768,1246489,_wbc,238036,_we,988644,14944,_wb]⟩,⟨[_rb2,_rbM,(_t _v12 (_k 0))],[1,1,2]⟩,⟨[_rn,_rq,_rE,_rI,_rcz,_rbt],[20,32,1,20,12,40]⟩,⟨[_rh,_rn,_rE,_rr,_rJ,_rck,_rbp],[8,8,1,8,8,20,16]⟩,⟨[_rn,_rq,_rE,_rI,_rck,_rcA],[8,8,1,8,12,16]⟩,⟨[_rcc,_rcI,_rN,_rc,_rJ,(_t _v17 (_k (-1))),_rcf],[20,1,8,8,8,40,16]⟩,⟨[_rb2,_rb9,_rcr],[1,1,2]⟩,⟨[_rC,_rd,_ra,_rq,_rj,_rcI,_rN,_rL,_rc,_rf,_rb,_rb7,(_t _v14 (_k 5)),_rO],[1,_wd,_wa,_wE,1155401,_wA,_wi,_w2,2474500,_wi,_wb,_wbd,_w2,1379824]⟩,⟨[_rcI,_rN,_rc,_rJ,(_t _v14 (_k 6)),(_t _v3 (_k (-4)))],[1,8,8,8,16,20]⟩,⟨[_rC,_rd,_ra,_rq,_rj,_rA,_rL,_rf,_rb,_rb7,(_l (_k 5) _v14),_rbT,(_l (_k (-4)) _v3),_rO],[1,_wd,_wa,4001822,1209989,_wc,3051000,1525500,_wb,6102000,_wx,54588,_ws,1489000]⟩,⟨[_rbD,_rA,_rba,(_l (_k 6) _v14),_rcd],[1,1,1,2,4]⟩,⟨[_rC,_rd,_ra,_rn,_rq,_rbD,_rA,_rx,_rc,_rb,(_l (_k 5) _v14),_re],[1,_wd,_wa,_wD,_wE,_wA,_wA,_we,687452,_wb,632272,_wi]⟩,⟨[_rc3,_rcb],[1,4]⟩,⟨[_rc4,_rN,_rc,_rcf],[1,1,1,2]⟩,⟨[_rh,_rn,_rc4,_rb2,_rr,_rcr],[1,1,1,2,1,4]⟩,⟨[_rbD,_rJ,(_t _v3 (_k (-4))),_rcd],[2,2,5,7]⟩,⟨[_rC,_rd,_ra,_rq,_rj,_rbD,_rL,_rc,_rf,_rb,_rb7,(_l (_k (-4)) _v3),_rO],[1,_wd,_wa,2792478,1155401,151168,_w2,_wc,_wi,_wb,_wbd,3299360,1379824]⟩,⟨[_rcc,_rE,_rc5,_rJ,(_t _v17 (_k (-1)))],[20,1,8,8,40]⟩,⟨[_rC,_rd,_ra,_rn,_rq,_rE,_rc6,_rx,_rc,_rb],[1,_wd,_wa,_wD,_wE,_wA,_wi,_we,_wc,_wb]⟩]
private lemma _H10:FQ.allOkW 0 _L10=true:=by decide +kernel
private lemma _c10(e:List Int)(i:Nat):FQ.ApplyRows e (FQ.getC _L10 i).rs:=FQ.applyCW e 0 _L10 _H10 i
private abbrev _L11:List FQ.C:=[⟨[_rC,_rd,_ra,_rb3,_rh,_rj,_rP,_rx,_rc,_rJ,_rb,_rbZ,(_l (_k (-1)) _v17)],[1,_wd,_wa,_wJ,_wi,2213577,2529088,_we,_wc,_wbo,_wb,5058176,7587264]⟩,⟨[_rC,_rd,_ra,_rh,_rj,_rP,_rx,_rc,_rJ,_rb,_rca,_rb1],[1,_wd,_wa,_wi,2213577,2529088,_we,_wc,_wbo,_wb,_wJ,5058176]⟩,⟨[_rC,_rd,_ra,_rh,_rn,_rq,_rx,_rc,_rb,_rcn],[1,_wd,_wa,_wi,_wD,_wE,_we,_wc,_wb,_w9]⟩,⟨[_rC,_rd,_ra,_rn,_rq,_rE,_rA,_rI,_rf,_rb,_rbt,_rF,_rH,_rbh],[3,15000,_wV,8906297,24214202,1567033,_wbg,12372500,4412736,_wW,24745000,4686000,8825472,6021528]⟩,⟨[_rC,_rd,_ra,_rh,_rj,_rN,_rP,_rc,_rJ,_rb,_rb1,_rbo,_rF],[1,_wd,_wa,_wi,6007209,_wJ,_ws,4797220,_w3,_wb,12645440,7587264,_we]⟩,⟨[_rC,_rd,_ra,_rq,_rj,_rE,_rA,_rf,_rb,_r3,_rbj,(_t _v1 (_k 5)),_rF],[1,_wd,_wa,_wE,1155401,_wA,_wc,_wi,_wb,_wx,_w2,2474500,_we]⟩,⟨[_rj,_rbD,_rc3,_rP,_rJ,_rbZ],[20,12,13,20,32,40]⟩,⟨[_rC,_rd,_ra,_rh,_rj,_rc5,_rP,_rc,_rJ,_rb,_rbZ,_rF],[1,_wd,_wa,_wi,6007209,_wJ,_ws,_wc,_w3,_wb,12645440,_we]⟩,⟨[_rC,_rd,_ra,_rn,_rq,_rE,_rc6,_rc,_rb,_rF],[1,_wd,_wa,_wD,_wE,_wA,_wi,_wc,_wb,_we]⟩,⟨[_rC,_rd,_ra,_rh,_rn,_rq,_rc,_rb,_rcF,_rF],[1,_wd,_wa,_wi,_wD,_wE,_wc,_wb,_w9,_we]⟩,⟨[_rC,_rd,_ra,_rn,_rq,_rbO,_rE,_rA,_rf,_rb,_r3,_rbj,_rF],[2,10000,_w4,163698,2945468,618625,13647,_wx,467324,_w5,_wY,934648,_wbn]⟩,⟨[_rC,_rd,_ra,_rq,_rj,_rx,_rc,_rf,_ro,_rb,_rbM,_rT],[1,_wd,_wa,4001822,1155401,_we,_wc,_wi,1058176,_wb,_w2,_ws]⟩,⟨[_rl,_rE,_rbl,_ro,_ru],[128,1,20,12,256]⟩,⟨[_rt,_rG,_rE,_rbr,_ro],[8,15,1,5,12]⟩,⟨[_rl,_rE,_rbi,_ro,_rbM,_ru],[48,1,20,12,20,96]⟩,⟨[_rC,_rd,_ra,_rl,_rh,_rg,_rx,_rc,_rs,_rr,_rb,_ru,_rbp],[1,_wd,_wa,_w3,5264544,2213577,_we,_wc,_ws,_wJ,_wb,_wbs,7587264]⟩,⟨[_rC,_rd,_ra,_rl,_rg,_rL,_rc,_rs,_rf,_rb,_ru,_rbj,_rB,(_t _v1 (_k 4))],[1,_wd,_wa,_w3,7478121,_we,_wc,_ws,_wi,_wb,_wbs,1379824,_wbn,5264544]⟩,⟨[_rN,_rc,(_l (_k 4) _v1),_rbo],[1,1,1,2]⟩,⟨[_rC,_rd,_ra,_rh,_rg,_rbc,_rA,_rL,_rs,_rr,_rb,_rbx,_rB,_r3],[16,_wz,_wl,13853932,2072588,_wP,_wu,_wS,_wbb,7606576,_wm,40205152,49984000,32114816]⟩,⟨[_rh,_rG,_r1,_rI,_rr,_rbt,_rcs,_r2],[3,7,1,4,3,8,6,16]⟩,⟨[_rC,_rd,_ra,_rh,_rg,_rx,_rc,_rs,_rf,_rb,_rbJ,_rT],[1,_wd,_wa,942735,2213577,_we,_wc,2000911,528177,_wb,_wbo,_wP]⟩,⟨[_rC,_rd,_ra,_rg,_rbc,_r1,_rx,_rc,_rs,_rf,_rb,_rb9],[112,560000,25163152,120299544,28049187,2203476,174944000,112401856,103091380,52545396,6360592,105090792]⟩,⟨[_rC,_rd,_ra,_rl,_rh,_rg,_rbc,_rP,_rx,_rc,_rb,_rb1,_ru],[1,_wd,_wa,_wbo,522504,1265169,237102,1580680,_we,_wc,_wb,3161360,2112708]⟩,⟨[_rC,_rd,_ra,_rl,_rh,_rg,_rci,_rA,_rL,_rc,_rf,_rb,_ru,_rB,_r3],[1,_wd,_wa,_w3,689912,465489,_wA,167408,_we,836180,_wT,_wb,_wbs,_wbn,334816]⟩,⟨[_rC,_rd,_ra,_rh,_rg,_rbO,_rA,_rL,_rs,_rr,_rb,_rbx,_rB,_r3],[16,_wz,_wl,13853932,2072588,_wP,_wu,_wS,_wbb,7606576,_wm,40205152,49984000,32114816]⟩,⟨[_rC,_rd,_ra,_rG,_rbO,_rA,_rI,_rx,_rb,_rbt,_rcS,(_l (_k 4) _v1),_r3],[1,_wd,_wa,1347351,367728,_wc,1031840,_we,_wb,2063680,3123678,1086428,_wx]⟩,⟨[_rC,_rd,_ra,_rl,_rh,_rg,_rbO,_rx,_rc,_rs,_rb,_rb5],[1,_wd,_wa,_wbo,522504,1265169,237102,_we,_wc,1580680,_wb,2112708]⟩,⟨[_rC,_rd,_ra,_rl,_rh,_rg,_rbO,_rP,_rx,_rc,_rb,_rb1,_ru],[1,_wd,_wa,_wbo,522504,1265169,237102,1580680,_we,_wc,_wb,3161360,2112708]⟩,⟨[_rC,_rd,_ra,_rl,_rh,_rg,_r1,_rc,_rbm,_rf,_rb,_ru,_r5],[7,35000,1572697,14087950,4829384,14192423,2529088,7025116,5467000,5467000,397537,28175900,17256720]⟩,⟨[_rC,_rd,_ra,_rl,_rg,_rE,_rc,_rbm,_rf,_rb,_ru,_r5,(_t _v10 (_k 2))],[1,_wd,_wa,4410914,4097225,_wA,_wc,_wi,_wi,_wb,8821828,_w2,1379824]⟩,⟨[_rC,_rd,_ra,_rh,_rg,_rE,_rbm,_rm,_rf,_ro,_rb,_r6],[4,_wZ,_wL,2759648,8109956,438911,_wbn,_wY,_wbn,2590712,_wM,_wbq]⟩,⟨[_rC,_rd,_ra,_rl,_rh,_rG,_rE,_rc,_rbI,_rf,_rb,_rbM,_ru],[1,_wd,_wa,2276066,533712,159311,394236,_wc,_wT,937200,_wb,312400,4552132]⟩]
private lemma _H11:FQ.allOkW 0 _L11=true:=by decide +kernel
private lemma _c11(e:List Int)(i:Nat):FQ.ApplyRows e (FQ.getC _L11 i).rs:=FQ.applyCW e 0 _L11 _H11 i
private abbrev _L12:List FQ.C:=[⟨[_rC,_rd,_ra,_rl,_rh,_rg,_r1,_rx,_rc,_rbf,_rb,_ru],[13,65000,2920723,16261690,19121856,8543797,_wJ,13983280,_wbp,_ws,738283,32523380]⟩,⟨[_rC,_rd,_ra,_rl,_rh,_rg,_rbO,_rbD,_rc,_rbf,_rb,_ru],[3,15000,_wV,21823398,1616080,8425467,699164,14944,_wbg,4686000,_wW,43646796]⟩,⟨[_rC,_rd,_ra,_rl,_rh,_rg,_rbO,_rE,_rc,_rbf,_rb,_ru],[1,_wd,_wa,7274466,533712,2808489,234300,3736,_wc,_we,_wb,14548932]⟩,⟨[_rC,_rd,_ra,_rl,_rh,_rg,_rE,_rc,_rbB,_rb,_ru],[1,_wd,_wa,4775266,_wi,1246489,_wA,_wc,_we,_wb,9550532]⟩,⟨[_rC,_rd,_ra,_rl,_rh,_rg,_r1,_rc,_rR,_rb,_ru,_rcd],[1,_wd,_wa,_wbc,_wi,1246489,937200,_wc,_we,_wb,2052932,2796656]⟩,⟨[_rC,_rd,_ra,_rl,_rh,_rg,_rc,_rR,_rr,_rb,_ru,_rcn,_rbp],[1,_wd,_wa,_wbc,2408112,309289,_wc,_we,937200,_wb,2052932,952144,1874400]⟩,⟨[_rC,_rd,_ra,_rl,_rg,_r1,_rN,_rc,_rR,_rf,_rb,_ru,_rbo,_rbj],[1,_wd,_wa,_wbc,2717401,238036,2170076,3173664,_we,_wi,_wb,2052932,4340152,_w2]⟩,⟨[_rC,_rd,_ra,_rl,_rG,_rbc,_r1,_rx,_rc,_rb,_ru,_r2],[1,_wd,_wa,149346,_wD,367728,151168,_we,_wc,_wb,298692,4055200]⟩,⟨[_rC,_rd,_ra,_rh,_rg,_r1,_rA,_rc,_rR,_rb,_r3,_rT],[4,_wZ,_wL,_wbd,4985956,438911,795975,3218377,6248000,_wM,1591950,_wbq]⟩,⟨[_rC,_rd,_ra,_rl,_rh,_rg,_rch,_rx,_rc,_rR,_rb,_ru],[13,65000,2920723,51668922,30502752,2221077,_wJ,13983280,_wbp,_ws,738283,103337844]⟩,⟨[_rC,_rd,_ra,_rl,_rh,_rg,_rci,_rx,_rc,_rR,_rb,_ru],[5,25000,_wF,43218090,_wbh,4745165,_w9,1487280,_wK,_ws,_wG,86436180]⟩,⟨[_rC,_rd,_ra,_rl,_rh,_rg,_rE,_rR,_rm,_rb,_ru,_rbk],[1,_wd,_wa,_wbc,_wi,1246489,238036,_we,_wc,_wb,2052932,1940788]⟩,⟨[_rh,_rG,_rr,_rbq,_rbC],[1,1,1,1,2]⟩,⟨[_rg,_rN,_rc,_rf,_rbT,_rH,_rbP],[1,1,1,1,1,2,2]⟩,⟨[_rC,_rd,_ra,_rl,_rh,_rg,_rbO,_rA,_rR,_rb,_rcm,_ru,_rbh],[1,_wd,_wa,_wbc,518768,1246489,238036,_wc,_we,_wb,988644,2052932,_wx]⟩,⟨[_rh,_rG,_rr,_rbN,_rbp],[1,1,1,1,2]⟩,⟨[_rg,_rN,_rc,_rf,_rbj,_rbo,_rbT],[1,1,1,1,2,2,1]⟩,⟨[_rC,_rd,_ra,_rl,_rh,_rg,_rbO,_rA,_rR,_rr,_rb,_r3,_rbx,_ru],[1,_wd,_wa,_wbc,1507412,257845,238036,_wc,_we,988644,_wb,_wx,1977288,2052932]⟩,⟨[_rC,_rd,_ra,_rg,_rbO,_rx,_rc,_rR,_rf,_rb,_rbJ,_rbT],[16,_wz,_wl,18129996,_wP,_wbq,_wu,_wbb,8450832,_wm,16901664,2203476]⟩,⟨[_rC,_rd,_ra,_rl,_rg,_rE,_rN,_rc,_rR,_rb,_ru,_re,_rbP],[1,_wd,_wa,_wbc,1246489,238036,937200,1940788,_we,_wb,2052932,_wi,1874400]⟩,⟨[_rC,_rd,_ra,_rl,_rg,_rbO,_rA,_rc,_rR,_rb,_ru,_re,_rbh],[1,_wd,_wa,_wbc,1246489,238036,14944,988644,_we,_wb,2052932,518768,29888]⟩,⟨[_rl,_rbE,_rbl,_ro,_ru],[128,1,20,12,256]⟩,⟨[_rbE,_rt,_rG,_rbr,_ro],[1,8,15,5,12]⟩,⟨[_rg,_rbF,_rt,_rbs,_rr,_ro],[1,1,8,2,1,2]⟩,⟨[_rbE,_rt,_rG,_rbF,_rbi,_rr,_ro],[1,48,10,10,20,10,32]⟩,⟨[_rC,_rd,_ra,_rbE,_rg,_rbF,_rt,_rx,_rc,_rs,_rb],[1,_wd,_wa,193560,2136009,_wi,2449698,_we,_wc,2451520,_wb]⟩,⟨[_rC,_rd,_ra,_rl,_rbE,_rg,_rbF,_rbm,_rm,_rf,_ro,_rb,_ru],[1,_wd,_wa,_wbc,238036,2027489,689912,_wT,_wc,_wT,311124,_wb,2052932]⟩,⟨[_rC,_rd,_ra,_rbE,_rt,_rG,_rbF,_rc,_rbI,_rf,_ro,_rb],[1,_wd,_wa,394236,2276066,_wD,689912,_wc,_wT,_wT,846112,_wb]⟩,⟨[_rC,_rd,_ra,_rbE,_rg,_rbF,_rt,_rc,_rbf,_ro,_rb],[1,_wd,_wa,238036,2808489,_wi,7274466,_wc,_we,533712,_wb]⟩,⟨[_rC,_rd,_ra,_rbE,_rg,_rbF,_rt,_rc,_rbB,_ro,_rb],[1,_wd,_wa,_wA,1246489,_wi,4775266,_wc,_we,_wi,_wb]⟩,⟨[_rC,_rd,_ra,_rbE,_rg,_rbF,_rt,_rc,_rR,_ro,_rb],[1,_wd,_wa,238036,1246489,_wi,_wbc,_wc,_we,533712,_wb]⟩,⟨[_re,_rn,_rb2,_rr,_ro,(_t _v12 (_k 0))],[1,1,2,1,1,4]⟩]
private lemma _H12:FQ.allOkW 0 _L12=true:=by decide +kernel
private lemma _c12(e:List Int)(i:Nat):FQ.ApplyRows e (FQ.getC _L12 i).rs:=FQ.applyCW e 0 _L12 _H12 i
private abbrev _L13:List FQ.C:=[⟨[_re,_rG,_rcy,_rr,_ro],[1,1,2,1,1]⟩,⟨[_rl,_rv,_rbl,_ro,_ru],[128,1,20,12,256]⟩,⟨[_rv,_rt,_rG,_rbr,_ro],[1,8,15,5,12]⟩,⟨[_rl,_rg,_rL,_rbs,_rO,_rW,_ru],[4,1,1,1,1,2,8]⟩,⟨[_rl,_rv,_rL,_rbi,_ro,_rO,_rW,_ru],[48,1,20,20,12,20,40,96]⟩,⟨[_rl,_rg,_rbB,_rO,_ru],[4,1,1,1,8]⟩,⟨[_re,_rG,_rr,_ro,_rbC],[1,1,1,1,2]⟩,⟨[_rcy,_rH],[1,1]⟩,⟨[_rz,_rbl,_ro,_rcX],[1,20,12,128]⟩,⟨[_rt,_rG,_rz,_rbr,_ro],[8,15,1,5,12]⟩,⟨[_rg,_rbs,_rH,_rcX],[1,1,1,4]⟩,⟨[_rz,_rbi,_ro,_rH,_rcX],[1,20,12,20,48]⟩,⟨[_re,_rn,_rr,_rbN,_rbp],[1,1,1,1,2]⟩,⟨[_rj,_rdb,_rJ,_rcj,(_l (_k 4) (_s (_a (_a _v1 _v2) _v3) (_m 2 _v0)))],[5,3,8,13,5]⟩,⟨[_rl,_rg,_rbs,_rH,_ru],[4,1,1,1,8]⟩,⟨[_re,_rG,_rA,_rbH,_rba,(_l (_k 0) (_a (_s (_k 1) (_a _v16 _v8)) (_m 2 _v19))),_rs,_rr,_rbh,(_t _v19 (_k 1))],[3,3,3,2,3,4,2,3,6,8]⟩,⟨[_re,_rG,_rb2,_rr,_rbX,_rbN],[1,1,2,1,4,1]⟩,⟨[_rbS,_rd,_ra,_r4,_rq,_rj,_rby,_rx,_rc,_rf,_rb,_rH],[1,_wd,_wa,_wA,_wE,1155401,_wi,_we,_wc,_wi,_wb,_w2]⟩,⟨[_rl,_r4,_rbz,_rbl,_ru],[128,1,12,20,256]⟩,⟨[_r4,_rt,_rG,_rbz,_rbr],[1,8,15,12,5]⟩,⟨[_rl,_r4,_rbz,_rbi,_rH,_ru],[48,1,12,20,20,96]⟩,⟨[_rbS,_rd,_ra,_rl,_re,_rg,_rby,_rx,_rs,_rc,_rb,_ru],[1,_wd,_wa,_w3,_wi,6007209,_wJ,_we,_ws,_wc,_wb,_wbs]⟩,⟨[_rbS,_rd,_ra,_re,_r4,_rg,_rbz,_rbm,_rc,_rf,_rb,_rcW],[4,_wZ,_wL,2759648,438911,8109956,6605064,_wbn,_wY,_wbn,_wM,_wbq]⟩,⟨[_rbS,_rd,_ra,_rl,_rP,_re,_rg,_rby,_rx,_rc,_rb,_ru,_rb0],[1,_wd,_wa,_w3,_ws,_wi,6007209,_wJ,_we,_wc,_wb,_wbs,12645440]⟩,⟨[_rG,_rbz,_rr,(_l (_k 1) _v4),_rbp],[1,1,1,1,2]⟩,⟨[_rbS,_rd,_ra,_rde,_r4,_rg,_rbz,_rbm,_rc,_rf,_rb,_rbj,_r8],[16,_wz,_wl,_wbq,_wP,33213756,5117004,_wbt,_wu,_w1,_wm,22077184,20529320]⟩,⟨[_rbS,_rd,_ra,_rl,_rP,_rg,_rby,_rx,_rc,_rf,_rb,_ru,_rbj,_rb0],[1,_wd,_wa,_w3,_ws,7478121,5264544,_we,_wc,_wi,_wb,_wbs,_w2,12645440]⟩,⟨[_rbS,_rd,_ra,_re,_r4,_rt,_rG,_rbz,_rbI,_rc,_rf,_rb],[1,_wd,_wa,689912,394236,2276066,_wD,156200,_wT,_wc,_wT,_wb]⟩,⟨[_rbS,_rd,_ra,_rl,_re,_r4,_rg,_rby,_rbf,_rc,_rb,_ru],[1,_wd,_wa,7274466,_wi,238036,2808489,937200,_we,_wc,_wb,14548932]⟩,⟨[_rbS,_rd,_ra,_rl,_re,_r4,_rg,_rbB,_rc,_rb,_ru],[1,_wd,_wa,4775266,_wi,_wA,1246489,_we,_wc,_wb,9550532]⟩,⟨[_rbS,_rd,_ra,_re,_r4,_rg,_rbz,_rR,_rc,_rb,_rcW],[4,_wZ,_wL,_wbd,438911,4985956,357064,6248000,_wY,_wM,_wbq]⟩,⟨[_rn,_rz,_rI,_ro,_rbt,_rbv],[20,1,20,12,40,32]⟩]
private lemma _H13:FQ.allOkW 0 _L13=true:=by decide +kernel
private lemma _c13(e:List Int)(i:Nat):FQ.ApplyRows e (FQ.getC _L13 i).rs:=FQ.applyCW e 0 _L13 _H13 i
private abbrev _L14:List FQ.C:=[⟨[_re,_rn,_rcy,_rr,_ro],[1,1,2,1,1]⟩,⟨[_ri,_rd,_ra,_rj,_rz,_rL,_rbl,_rm,_rf,_rb,_rO,_rW,_rZ],[3,15000,_wV,3466203,1567033,8825472,12372500,_wbg,4412736,_wW,4139472,17650944,74765798]⟩,⟨[_ri,_rd,_ra,_rn,_rz,_rL,_rbr,_rm,_rf,_rb,_rO,_rW,_rZ],[3,15000,_wV,5813172,1567033,8825472,3093125,_wbg,4412736,_wW,4139472,17650944,530798]⟩,⟨[_rj,_rL,_rbs,_rO,_rW,_rZ],[1,1,1,1,2,4]⟩,⟨[_ri,_rd,_ra,_rj,_rz,_rL,_rbi,_rm,_rf,_rb,_rO,_rW,_rZ],[3,15000,_wV,3466203,1567033,21197972,12372500,_wbg,4412736,_wW,16511972,42395944,25275798]⟩,⟨[_rbA,_rcw,_rZ],[1,2,1]⟩,⟨[_rl,_rj,_rbb,_rs,_ru,_rcj],[8,14,3,5,16,13]⟩,⟨[_ri,_rd,_ra,_re,_rj,_rX,_rx,_rc,_rs,_rb,_rZ],[13,65000,2920723,30502752,13601973,_wJ,20306000,_wbp,_ws,738283,51668922]⟩,⟨[_ri,_rd,_ra,_re,_rj,_r0,_rx,_rc,_rs,_rb,_rZ],[5,25000,_wF,_wbh,11067885,_w9,7810000,_wK,_ws,_wG,43218090]⟩,⟨[_rbA,_rZ,_rcw],[1,1,2]⟩,⟨[_ri,_rd,_ra,_rl,_rj,_rM,_rx,_rc,_rs,_rb,_rcj,_ru],[1,_wd,_wa,2449698,2136009,367728,_we,_wc,2451520,_wb,696672,4899396]⟩,⟨[_ri,_rd,_ra,_rj,_rz,_rL,_rbm,_rm,_rf,_rb,_rO,_rW,_rZ],[9,45000,2022039,35143609,1607974,1731416,12372500,9032292,13238208,511119,12418416,3462832,26337394]⟩,⟨[_ri,_rd,_ra,_rn,_rz,_rc,_rbI,_rm,_rf,_rb,_rO,_rZ],[5,25000,_wF,1577555,2316136,3547028,_wbh,_wi,_wbh,_wG,6899120,27938218]⟩,⟨[_rj,_rI,_rbf,_rO,_rbt,_rZ],[1,1,1,1,2,4]⟩,⟨[_rj,_rbB,_rO,_rZ],[1,1,1,4]⟩,⟨[_rI,_rR,_rO,_rbt],[1,1,1,2]⟩,⟨[_rn,_rq,_rz,_rI,_ro,_rbt],[20,32,1,20,12,40]⟩,⟨[_rn,_rz,_rI,_rq,_ro,_rbt],[20,1,20,32,12,40]⟩,⟨[_ri,_rd,_ra,_re,_rn,_rL,_rx,_rc,_rbl,_rf,_rb,_rW,_rbe],[16,_wz,_wl,21325491,2839075,4418202,20573798,_wu,3681835,2209101,_wm,8836404,20969071]⟩,⟨[_ri,_rd,_ra,_rn,_rL,_rc,_rbr,_rm,_rf,_rb,_rO,_rW,_rbe],[4,_wZ,_wL,6423901,11767296,1061596,3681835,2952756,_wbd,_wM,5519296,_w1,8003644]⟩,⟨[_ri,_rd,_ra,_re,_rj,_rL,_rx,_rc,_rbs,_rb,_rW,_rbe],[2,10000,_w4,_w2,105345,736367,2387633,_wx,736367,_w5,_wE,2529088]⟩,⟨[_ri,_rd,_ra,_re,_rj,_rL,_rx,_rc,_rbi,_rf,_rb,_rW,_rbe],[6,30000,1348026,6616371,316035,8100037,1271963,6021528,3681835,2209101,340746,16200074,8323631]⟩,⟨[_rbA,_rn,_rz,_rI,_ro,_rbt,_rcw],[32,20,1,20,12,40,64]⟩,⟨[_ri,_rd,_ra,_rl,_re,_rj,_rN,_rx,_rc,_rs,_rb,_rbo,_ru],[1,_wd,_wa,_w3,_wi,6007209,_wJ,_we,4797220,_ws,_wb,7587264,_wbs]⟩,⟨[_ri,_rd,_ra,_rl,_re,_rj,_rA,_rx,_rs,_rr,_rb,_r3,_ru,_rbx],[1,_wd,_wa,_w3,6268132,1209989,_wc,_we,_ws,4797220,_wb,_wx,_wbs,9594440]⟩,⟨[_ri,_rd,_ra,_rl,_rj,_rU,_rx,_rc,_rs,_rf,_rb,_ru,_rbJ],[5,25000,_wF,1101738,538797,1316136,7810000,_wK,5290880,2090016,_wG,2203476,4180032]⟩,⟨[_ri,_rd,_ra,_rl,_re,_rj,_rX,_rx,_rc,_rs,_rb,_ru],[13,65000,2920723,51668922,30502752,13601973,_wJ,20306000,_wbp,_ws,738283,103337844]⟩,⟨[_ri,_rd,_ra,_rl,_re,_rj,_r0,_rx,_rc,_rs,_rb,_ru],[5,25000,_wF,43218090,_wbh,11067885,_w9,7810000,_wK,_ws,_wG,86436180]⟩,⟨[_ri,_rd,_ra,_re,_rj,_rL,_rc,_rbm,_rf,_rb,_rO,_rW,_rbe],[8,40000,_wB,5139993,11466885,5890936,_wU,3681835,6627303,_wC,758606,11781872,_w3]⟩,⟨[_ri,_rd,_ra,_re,_rn,_rL,_rx,_rc,_rbI,_rf,_rb,_rW,_rbe],[12,60000,2696052,13232742,3049765,_wE,9907596,12043056,3681835,4418202,681492,2945468,16647262]⟩,⟨[_ri,_rd,_ra,_rj,_rI,_rL,_rc,_rbf,_rf,_rb,_rO,_rW,_rbt,_rbe],[2,10000,_w4,105345,7600623,_wbd,_wx,2697583,_w2,_w5,5457231,11767296,15201246,3509696]⟩,⟨[_ri,_rd,_ra,_rj,_rI,_rL,_rc,_rbB,_rf,_rb,_rO,_rW,_rbt,_rbe],[2,10000,_w4,105345,4903040,_wbd,_wx,2697583,_w2,_w5,5457231,11767296,9806080,3509696]⟩]
private lemma _H14:FQ.allOkW 0 _L14=true:=by decide +kernel
private lemma _c14(e:List Int)(i:Nat):FQ.ApplyRows e (FQ.getC _L14 i).rs:=FQ.applyCW e 0 _L14 _H14 i
private abbrev _L15:List FQ.C:=[⟨[_ri,_rd,_ra,_re,_rg,_rP,_rx,_rc,_rr,_rJ,_rb,_rb1,_rbp],[1,_wd,_wa,5264544,2213577,_ws,_we,_wc,_wJ,_w3,_wb,12645440,7587264]⟩,⟨[_ri,_rd,_ra,_rz,_rU,_rP,_rL,_rx,_rc,_rf,_ro,_rb,_rb1,_rB],[32,160000,7189472,340179,8303439,29454680,27710856,22273144,32114816,13855428,1685520,1817312,58909360,55421712]⟩,⟨[_rz,_rJ,(_t _v1 (_k 6)),_rck],[1,8,8,20]⟩,⟨[_re,_rX,_rJ,(_l (_k 6) _v1),(_t (_s (_a (_a _v1 _v2) _v3) (_m 2 _v0)) (_k 5)),_rcj],[15,5,56,14,15,17]⟩,⟨[_re,_rX,_rI,_rJ,(_l (_k 6) _v1),(_t _v15 (_k 3)),_rcj],[15,5,15,56,14,30,17]⟩,⟨[_re,_rg,_rX,_rP,_rJ,(_l (_k 3) _v15),_rcj],[9,14,3,5,56,10,13]⟩,⟨[_ri,_rd,_ra,_rg,_rX,_rL,_rc,_rf,_rb,_rO,_rcj,_rB,_rca],[7,35000,1572697,16918745,1471823,29423706,7025116,14711853,397537,18489706,3655499,58847412,33100075]⟩,⟨[_ri,_rd,_ra,_re,_rg,_r0,_rL,_rc,_rf,_rJ,_rb,_rO,_rB],[1,_wd,_wa,522504,2213577,_wA,1896816,_wc,948408,_w3,_wb,334816,_wJ]⟩,⟨[_rJ,_rbe,_r2,(_t _v1 (_k 4))],[2,1,5,2]⟩,⟨[_ri,_rd,_ra,_re,_rn,_rA,_rx,_rr,_rb,_rbe,_r2,_r3,_rbx],[1,_wd,_wa,3947234,2791833,_wc,_we,2476322,_wb,2000911,3681835,_wx,4952644]⟩,⟨[_ri,_rd,_ra,_re,_rq,_rN,_rx,_rc,_rf,_rb,_rbe,_rbJ,_rcu],[1,_wd,_wa,1155401,_wE,_wD,_we,1319099,_wD,_wb,_w9,631022,631022]⟩,⟨[_ri,_rd,_ra,_rj,_rN,_rP,_rx,_rc,_rf,_rb,_rb1,_rbe,_rbJ,_rcu],[4,_wZ,_wL,8303439,8092749,3681835,6248000,12107101,_wbd,_wM,7363670,_wP,11767296,16185498]⟩,⟨[_ri,_rd,_ra,_rn,_rA,_rU,_rx,_rr,_rb,_rcs,_r2,(_l (_k 4) _v1),_rcl],[4,_wZ,_wL,11385684,_wY,2000911,6248000,2119996,_wM,4239992,_wbb,218352,_wU]⟩,⟨[_ri,_rd,_ra,_re,_rn,_rA,_rX,_rx,_rr,_rb,_rcs,_rbe,_rcl],[8,40000,_wB,21268734,7607324,_wU,736367,_wbt,7292337,_wC,14584674,7170884,_wu]⟩,⟨[_ri,_rd,_ra,_re,_rn,_rA,_r0,_rx,_rr,_rb,_rcs,_rbe,_rcl],[16,_wz,_wl,37382899,15214648,_wu,736367,_wS,13848307,_wm,27696614,_wbs,32114816]⟩,⟨[_ri,_rd,_ra,_re,_rq,_rN,_rx,_rc,_rf,_rb,_rb9,_rcf,_rbe],[1,_wd,_wa,1155401,_wE,_wD,_we,1319099,_wD,_wb,631022,631022,_w9]⟩,⟨[_ri,_rd,_ra,_rj,_rN,_rX,_rx,_rc,_rf,_rb,_rb9,_rcf,_rbe],[8,40000,_wB,13661410,13240030,736367,_wbt,21268734,13976397,_wC,27952794,26480060,7170884]⟩,⟨[_ri,_rd,_ra,_rj,_rN,_r0,_rx,_rc,_rf,_rb,_rb9,_rcf,_rbe],[16,_wz,_wl,22168251,21325491,736367,_wS,37382899,_w1,_wm,47069184,42650982,_wbs]⟩,⟨[_ri,_rd,_ra,_re,_rq,_rbb,_rA,_rx,_rc,_rb,_rb8,_rbe],[3,15000,_wV,4412736,4418202,_wD,_wD,4686000,2695253,_wW,631022,2531588]⟩,⟨[_ri,_rd,_ra,_re,_rj,_rbb,_rA,_rX,_rx,_rc,_rb,_rb8],[8,40000,_wB,13976397,5063176,1792721,2529088,736367,_wbt,5499616,_wC,5058176]⟩,⟨[_ri,_rd,_ra,_re,_rj,_rbb,_rA,_r0,_rx,_rc,_rb,_rb8],[16,_wz,_wl,_w1,11599086,_wP,6530910,736367,_wS,9526498,_wm,13061820]⟩,⟨[_ri,_rd,_ra,_re,_rg,_rP,_rx,_rc,_rJ,_rb,_rb1,_rT],[1,_wd,_wa,_wi,2213577,2529088,_we,_wc,_wbo,_wb,5058176,_wJ]⟩,⟨[_rv,_rt,_rbl,_ro],[1,128,20,12]⟩,⟨[_rv,_rn,_rt,_rbr,_ro],[1,15,8,5,12]⟩,⟨[_re,_rg,_rt,_rbs,_rr,_ro],[1,1,8,2,1,1]⟩,⟨[_rv,_rt,_rL,_rbi,_ro,_rO,_rW],[1,48,20,20,12,20,40]⟩,⟨[_ri,_rd,_ra,_rl,_re,_rj,_rb2,_rx,_rc,_rs,_rr,_rb,_ru,_rbX],[1,_wd,_wa,_w3,5264544,2213577,7587264,_we,_wc,_ws,_wJ,_wb,_wbs,15174528]⟩,⟨[_ri,_rd,_ra,_rl,_rj,_rU,_rL,_rx,_rc,_rs,_rf,_rb,_ru,_rB],[5,25000,_wF,1101738,538797,1316136,4180032,3629968,_wK,5290880,2090016,_wG,2203476,8360064]⟩,⟨[_ri,_rd,_ra,_rl,_rj,_rM,_rL,_rx,_rc,_rs,_rf,_rb,_ru,_rB],[5,25000,_wF,1101738,5803341,1316136,4180032,3629968,_wK,5290880,2090016,_wG,2203476,8360064]⟩,⟨[_ri,_rd,_ra,_rv,_rj,_rt,_rc,_rbm,_rf,_ro,_rb,_rO],[5,25000,_wF,845224,20486125,16170922,_wK,_wbh,_wbh,_wbd,_wG,6899120]⟩,⟨[_ri,_rd,_ra,_rv,_rn,_rt,_rc,_rbI,_rf,_ro,_rb,_rO],[5,25000,_wF,2316136,1577555,27938218,_wK,_wbh,_wbh,_wi,_wG,6899120]⟩,⟨[_ri,_rd,_ra,_re,_rj,_rt,_rU,_rc,_rbf,_rb,_rO],[1,_wd,_wa,522504,1897441,7379074,237102,_wc,1580680,_wb,18680]⟩]
private lemma _H15:FQ.allOkW 0 _L15=true:=by decide +kernel
private lemma _c15(e:List Int)(i:Nat):FQ.ApplyRows e (FQ.getC _L15 i).rs:=FQ.applyCW e 0 _L15 _H15 i
private abbrev _L16:List FQ.C:=[⟨[_ri,_rd,_ra,_re,_rj,_rt,_rX,_rx,_rc,_rbf,_rb],[13,65000,2920723,30502752,19924693,76959802,_wJ,13983280,_wbp,_ws,738283]⟩,⟨[_ri,_rd,_ra,_re,_rj,_rt,_r0,_rx,_rc,_rbf,_rb],[5,25000,_wF,_wbh,17390605,68508970,_w9,1487280,_wK,_ws,_wG]⟩,⟨[_rg,_rt,_rbB,_rO],[1,4,1,1]⟩,⟨[_ri,_rd,_ra,_re,_rj,_rt,_rU,_rc,_rR,_rb,_rO],[1,_wd,_wa,522504,316761,_wbo,237102,_wc,1580680,_wb,18680]⟩,⟨[_ri,_rd,_ra,_re,_rj,_rt,_rX,_rx,_rc,_rR,_rb],[13,65000,2920723,30502752,13601973,51668922,_wJ,13983280,_wbp,_ws,738283]⟩,⟨[_ri,_rd,_ra,_re,_rj,_rt,_r0,_rx,_rc,_rR,_rb],[5,25000,_wF,_wbh,11067885,43218090,_w9,1487280,_wK,_ws,_wG]⟩,⟨[_ri,_rd,_ra,_rv,_rg,_rq,_r7,_rL,_rm,_rf,_rb,_rO,_rW],[1,_wd,_wa,_wA,1155401,_wE,2474500,_w2,_wc,_wi,_wb,1379824,_wbd]⟩,⟨[_ri,_rd,_ra,_rv,_rj,_r7,_rL,_rq,_rm,_rf,_rb,_rO,_rW],[1,_wd,_wa,_wA,1155401,2474500,_w2,_wE,_wc,_wi,_wb,1379824,_wbd]⟩,⟨[_ri,_rd,_ra,_rv,_rj,_r7,_rL,_rbl,_rm,_rf,_rb,_rO,_rW],[64,320000,14378944,20969071,73945664,149531596,188276736,_wbb,64229632,94138368,3634624,88308736,376553472]⟩,⟨[_ri,_rd,_ra,_rv,_rn,_r7,_rL,_rbr,_rm,_rf,_rb,_rO,_rW],[4,_wZ,_wL,2000911,6423901,1061596,11767296,3681835,_wY,_wbd,_wM,5519296,_w1]⟩,⟨[_ri,_rd,_ra,_rv,_rj,_r7,_rL,_rbs,_rm,_rf,_rb,_rO,_rW],[2,10000,_w4,632272,3047169,4949000,6620015,736367,_wx,_w2,_w5,3496015,13240030]⟩,⟨[_ri,_rd,_ra,_rv,_rj,_r7,_rL,_rbi,_rm,_rf,_rb,_rO,_rW],[24,120000,5392104,8323631,27729624,50551596,85331116,_wbb,24086112,35301888,1362984,47843116,170662232]⟩,⟨[_ri,_rd,_ra,_rv,_rj,_r7,_rL,_rs,_rm,_rf,_rb,_rO,_rW],[16,_wz,_wl,_wP,33213756,48428404,47069184,_wbb,_wu,_w1,_wm,22077184,94138368]⟩,⟨[_ri,_rd,_ra,_rv,_rj,_r7,_rL,_rbm,_rm,_rf,_rb,_rO,_rW],[16,_wz,_wl,_wP,33213756,26337394,32341844,7363670,_wu,_w1,_wm,22077184,64683688]⟩,⟨[_ri,_rd,_ra,_rv,_rj,_r7,_rL,_rbI,_rm,_rf,_rb,_rO,_rW],[24,120000,5392104,8323631,20365954,50551596,55876436,7363670,24086112,35301888,1362984,33115776,111752872]⟩,⟨[_ri,_rd,_ra,_rv,_rj,_r7,_rL,_rbf,_rm,_rf,_rb,_rO,_rW],[56,280000,12581576,16967249,94157136,147408404,164742144,_wbb,56200928,82371072,3180296,91997484,329484288]⟩,⟨[_ri,_rd,_ra,_rv,_rj,_r7,_rL,_rbB,_rm,_rf,_rb,_rO,_rW],[2,10000,_w4,632272,3047169,4949000,_wbd,736367,_wx,_w2,_w5,3496015,11767296]⟩,⟨[_ri,_rd,_ra,_rv,_rj,_r7,_rL,_rR,_rm,_rf,_rb,_rO,_rW],[16,_wz,_wl,_wP,33213756,48428404,47069184,_wbb,_wu,_w1,_wm,36804524,94138368]⟩,⟨[_ri,_rd,_ra,_re,_rn,_rz,_rq,_rm,_rb,_rF,_rbk],[1,_wd,_wa,_wi,_wD,_wA,_wE,_wc,_wb,_we,_wc]⟩,⟨[_rn,_rz,_rI,_rbl,_ro,_r8],[16,1,16,4,12,32]⟩,⟨[_rn,_rz,_rI,_rbr,_ro,_r8],[16,1,4,4,12,8]⟩,⟨[_re,_rn,_rz,_rI,_rbs,_rr,_ro,_r8],[4,16,1,20,8,4,16,40]⟩,⟨[_re,_rn,_rz,_rI,_rbi,_rr,_ro,_r8],[4,16,1,12,8,4,16,24]⟩,⟨[_rs,_rbU],[1,1]⟩,⟨[_ri,_rd,_ra,_re,_rn,_rq,_rz,_rm,_rb,_rF,_rbk],[1,_wd,_wa,_wi,_wD,_wE,_wA,_wc,_wb,_we,_wc]⟩,⟨[_ri,_rd,_ra,_re,_rn,_rz,_rI,_rbI,_rm,_rf,_ro,_rb,_r8],[16,_wz,_wl,11038592,27808836,7445809,22760660,_wbt,_wu,_wbt,98188,_wm,45521320]⟩,⟨[_ri,_rd,_ra,_re,_rn,_rz,_rI,_rbf,_rm,_ro,_rb,_r8],[16,_wz,_wl,_w1,27808836,7445809,72744660,_wS,_wu,12594188,_wm,145489320]⟩,⟨[_ri,_rd,_ra,_re,_rn,_rz,_rI,_rbB,_rm,_ro,_rb,_r8],[16,_wz,_wl,_w1,27808836,7445809,47752660,_wS,_wu,12594188,_wm,95505320]⟩,⟨[_ri,_rd,_ra,_re,_rg,_rz,_rI,_rR,_rm,_rb,_rbk,_r8],[16,_wz,_wl,_w1,9679164,_wP,_wbq,_wS,_wu,_wm,24893812,20529320]⟩,⟨[_rP,_rbU,_rb0],[1,1,2]⟩,⟨[_ri,_rd,_ra,_re,_rj,_rz,_rm,_rb,_rF,_rbk,_rs],[16,_wz,_wl,_w1,9679164,_wP,_wu,_wm,_wS,24893812,_wbb]⟩,⟨[_ri,_rd,_ra,_re,_rn,_rq,_rz,_rb,_rF,_rc1],[1,_wd,_wa,_wi,_wD,_wE,_wA,_wb,_we,_wc]⟩]
private lemma _H16:FQ.allOkW 0 _L16=true:=by decide +kernel
private lemma _c16(e:List Int)(i:Nat):FQ.ApplyRows e (FQ.getC _L16 i).rs:=FQ.applyCW e 0 _L16 _H16 i
private abbrev _L17:List FQ.C:=[⟨[_ri,_rd,_ra,_re,_rn,_rbb,_rU,_rb,_rF,_r2,_rc1],[4,_wZ,_wL,696948,4336036,704236,1296675,_wM,6248000,_wbb,_wY]⟩,⟨[_ri,_rd,_ra,_re,_rj,_rbb,_rX,_rb,_rF,_r2,_rc1],[56,280000,12581576,94041147,43029496,16342679,3890025,3180296,87472000,50581760,56200928]⟩,⟨[_ri,_rd,_ra,_re,_rj,_rbb,_r0,_rb,_rF,_r2,_rc1],[8,40000,_wB,11767296,6888028,2705147,259335,_wC,_wbt,8707880,_wU]⟩,⟨[_re,_rn,_rz,_rr,_rJ,_r2,_rbp],[8,8,1,8,8,20,16]⟩,⟨[_ri,_rd,_ra,_re,_rbb,_rX,_rc,_rf,_rb,_rF,_rk,_rbj],[8,40000,_wB,11447309,1792721,736367,_wU,2529088,_wC,_wbt,7592264,5058176]⟩,⟨[_ri,_rd,_ra,_re,_rbb,_r0,_rc,_rf,_rb,_rF,_rk,_rbj],[16,_wz,_wl,17003682,_wP,736367,_wu,6530910,_wm,_wS,18129996,13061820]⟩,⟨[_re,_rz,_rb2,_rr,_rJ,_r2,_rbK,_rbX],[8,1,16,8,8,20,8,32]⟩,⟨[_rq,_rz,_rI,_rcA,_r2,_rbK],[8,1,8,16,12,8]⟩,⟨[_rg,_rbb,_rP,_rJ,_rbZ,_rcd],[14,3,5,8,10,13]⟩,⟨[_ri,_rd,_ra,_re,_rq,_rc,_rb,_rF,_rcn,_rbK],[1,_wd,_wa,_wi,_wE,_wc,_wb,_we,_w9,_wD]⟩,⟨[_ri,_rd,_ra,_re,_rn,_rc,_rq,_rb,_rF,_rbq,_rT],[1,_wd,_wa,_wi,_wD,_wc,4001822,_wb,_we,2529088,_ws]⟩,⟨[_ri,_rd,_ra,_re,_rc,_rbl,_rf,_rb,_rF,_rbq,_rH,_rT],[3,15000,_wV,3466203,_wbg,2000911,946533,_wW,4686000,8641642,1893066,20969071]⟩,⟨[_rn,_rbr,_rbq,_rT],[3,1,4,4]⟩,⟨[_ri,_rd,_ra,_re,_rg,_rc,_rbs,_rr,_rb,_rF,_rbq,_rT],[4,_wZ,_wL,7884559,738867,_wY,4001822,2000911,_wM,6248000,12117263,25290880]⟩,⟨[_ri,_rd,_ra,_re,_rc,_rbi,_rf,_rb,_rF,_rbq,_rH,_rT],[1,_wd,_wa,1155401,_wc,2000911,_wD,_wb,_we,4214488,2631933,8323631]⟩,⟨[_ri,_rd,_ra,_re,_rn,_rq,_rc,_rb,_rF,_rbq,_rT],[1,_wd,_wa,_wi,_wD,4001822,_wc,_wb,_we,2529088,_ws]⟩,⟨[_ri,_rd,_ra,_re,_rj,_rc,_rs,_rf,_rb,_rF,_rH,_rT],[1,_wd,_wa,942735,2213577,_wc,2000911,528177,_wb,_we,_wbo,_wP]⟩,⟨[_ri,_rd,_ra,_rj,_rc,_rbm,_rf,_rb,_rbq,_rH,_rT,_rcn],[1,_wd,_wa,2717401,_wc,_wT,_wi,_wb,961354,1379824,2566165,438911]⟩,⟨[_ri,_rd,_ra,_re,_rz,_rc,_rbI,_rf,_rb,_rbq,_rH,_rT],[4,_wZ,_wL,1497604,438911,_wY,_wbn,4386044,_wM,8467020,2524088,22760660]⟩,⟨[_ri,_rd,_ra,_rj,_rc,_rbf,_rf,_rb,_rF,_rbq,_rH,_rT],[3,15000,_wV,7468025,_wbg,2000911,4412736,_wW,2685089,1173617,8825472,16967249]⟩,⟨[_ri,_rd,_ra,_rj,_rc,_rbB,_rf,_rb,_rF,_rbq,_rH,_rT],[2,10000,_w4,4311713,_wx,2000911,_w2,_w5,1123089,2116352,_wbd,12645440]⟩,⟨[_ri,_rd,_ra,_re,_rj,_rU,_rc,_rR,_rf,_rb,_rH,_rT],[4,_wZ,_wL,2015296,5343020,438911,_wY,6248000,2112708,_wM,4225416,_wbq]⟩,⟨[_ri,_rd,_ra,_re,_rj,_rX,_rc,_rR,_rf,_rb,_rH,_rT],[12,60000,2696052,10434998,24807280,438911,12043056,18744000,8532679,681492,17065358,48350420]⟩,⟨[_ri,_rd,_ra,_re,_rj,_r0,_rc,_rR,_rf,_rb,_rH,_rT],[20,100000,4493420,12271035,44271540,438911,20071760,31240000,17147205,1135820,34294410,86436180]⟩,⟨[_re,_rv,_rn,_rt,_rbi,_rr,_ro],[10,1,10,48,20,10,22]⟩,⟨[_ri,_rd,_ra,_re,_rj,_rt,_rU,_rc,_rs,_rb,_rF],[1,_wd,_wa,522504,316761,_wbo,237102,_wc,1580680,_wb,_we]⟩,⟨[_ri,_rd,_ra,_re,_rj,_rt,_rX,_rc,_rs,_rb,_rF],[13,65000,2920723,30502752,13601973,51668922,_wJ,_wbp,_ws,738283,20306000]⟩,⟨[_ri,_rd,_ra,_re,_rj,_rt,_r0,_rc,_rs,_rb,_rF],[5,25000,_wF,_wbh,11067885,43218090,_w9,_wK,_ws,_wG,7810000]⟩,⟨[_ri,_rd,_ra,_rl,_re,_rv,_rj,_rc,_rbm,_rm,_rf,_rb,_ru],[1,_wd,_wa,_wbc,689912,238036,2027489,378788,_wT,624800,_wT,_wb,2052932]⟩,⟨[_ri,_rd,_ra,_re,_rj,_rbb,_rt,_rc,_rbI,_rm,_rf,_rb],[1,_wd,_wa,689912,867197,394236,2276066,453152,_wT,550436,_wT,_wb]⟩,⟨[_ri,_rd,_ra,_re,_rj,_rbb,_rt,_rU,_rc,_rbf,_rb],[3,15000,_wV,1616080,5673643,14944,21823398,699164,_wbg,4686000,_wW]⟩,⟨[_ri,_rd,_ra,_re,_rj,_rt,_rX,_rc,_rbf,_rb,_rF],[13,65000,2920723,30502752,19924693,76959802,_wJ,_wbp,_ws,738283,13983280]⟩]
private lemma _H17:FQ.allOkW 0 _L17=true:=by decide +kernel
private lemma _c17(e:List Int)(i:Nat):FQ.ApplyRows e (FQ.getC _L17 i).rs:=FQ.applyCW e 0 _L17 _H17 i
private abbrev _L18:List FQ.C:=[⟨[_ri,_rd,_ra,_re,_rj,_rt,_r0,_rc,_rbf,_rb,_rF],[5,25000,_wF,_wbh,17390605,68508970,_w9,_wK,_ws,_wG,1487280]⟩,⟨[_ri,_rd,_ra,_re,_rv,_rg,_rt,_rc,_rbB,_rb],[1,_wd,_wa,_wi,_wA,1246489,4775266,_wc,_we,_wb]⟩,⟨[_ri,_rd,_ra,_re,_rj,_rt,_rU,_rc,_rR,_rm,_rb],[1,_wd,_wa,518768,294345,_wbc,238036,988644,_we,14944,_wb]⟩,⟨[_ri,_rd,_ra,_re,_rj,_rt,_rX,_rc,_rm,_rb,_rF],[1,_wd,_wa,2419320,632897,3585442,_wA,687452,_wA,_wb,_we]⟩,⟨[_ri,_rd,_ra,_re,_rj,_rt,_r0,_rc,_rm,_rb,_rF],[1,_wd,_wa,_wi,1265169,_w3,_wA,55180,948408,_wb,_we]⟩,⟨[_ri,_rd,_ra,_re,_rv,_rn,_r7,_rm,_rr,_rb,_rF,_rda],[4,_wZ,_wL,6620015,_w9,525677,3277985,_wY,736367,_wM,6248000,_wE]⟩,⟨[_ri,_rd,_ra,_re,_rv,_rn,_r7,_rq,_rm,_rb,_rF],[1,_wd,_wa,_wi,_wA,_wD,_wc,_wE,_wc,_wb,_we]⟩,⟨[_rv,_rn,_rI,_rbl,_ro,_r8],[1,16,16,4,12,32]⟩,⟨[_rv,_rn,_rI,_rbr,_ro,_r8],[1,16,4,4,12,8]⟩,⟨[_rbs,_rcY],[1,1]⟩,⟨[_re,_rv,_rn,_rI,_rbi,_rr,_ro,_r8],[4,1,16,12,8,4,16,24]⟩,⟨[_ri,_rd,_ra,_re,_rv,_rn,_r7,_rm,_rb,_rF,_r5],[4,_wZ,_wL,_wbd,2000911,1262044,9905288,_wY,_wM,6248000,_wbb]⟩,⟨[_ri,_rd,_ra,_re,_rn,_rq,_rc,_ro,_rb,_rF,_r6],[1,_wd,_wa,_wi,_wD,4001822,_wc,2529088,_wb,_we,_ws]⟩,⟨[_ri,_rd,_ra,_re,_rv,_rj,_rbm,_rm,_rf,_ro,_rb,_r6],[4,_wZ,_wL,2759648,438911,8109956,_wbn,_wY,_wbn,2590712,_wM,_wbq]⟩,⟨[_ri,_rd,_ra,_re,_rv,_rn,_rI,_rbI,_rm,_rf,_ro,_rb,_r8],[16,_wz,_wl,11038592,7445809,27808836,22760660,_wbt,_wu,_wbt,98188,_wm,45521320]⟩,⟨[_ri,_rd,_ra,_re,_rv,_rn,_rI,_rbf,_rm,_ro,_rb,_r8],[16,_wz,_wl,_w1,7445809,27808836,72744660,_wS,_wu,12594188,_wm,145489320]⟩,⟨[_ri,_rd,_ra,_re,_rv,_rn,_rI,_rbB,_rm,_ro,_rb,_r8],[16,_wz,_wl,_w1,7445809,27808836,47752660,_wS,_wu,12594188,_wm,95505320]⟩,⟨[_ri,_rd,_ra,_re,_rv,_rg,_r7,_rI,_rR,_rm,_rb,_r8],[16,_wz,_wl,_w1,_wP,9679164,24893812,_wbq,_wS,_wu,_wm,20529320]⟩,⟨[_ri,_rd,_ra,_re,_rv,_rn,_rq,_r7,_rm,_rb,_rF],[1,_wd,_wa,_wi,_wA,_wD,_wE,_wc,_wc,_wb,_we]⟩,⟨[_ri,_rd,_ra,_re,_rj,_r7,_rm,_rf,_rb,_rF,_rcY,_rs],[4,_wZ,_wL,1561839,19707027,23510689,_wY,_wP,_wM,6248000,_w3,25290880]⟩,⟨[_ri,_rd,_ra,_re,_rv,_rn,_rM,_rm,_rr,_rb,_rF,_rda],[16,_wz,_wl,13368120,1780191,2102708,3277985,_wu,2945468,_wm,_wS,5890936]⟩,⟨[_ri,_rd,_ra,_re,_rv,_rn,_rI,_rq,_rm,_rb,_rF,_r8],[3,15000,_wV,4412736,1199305,5964473,_wK,12446906,_wbg,_wW,4686000,10035880]⟩,⟨[_ri,_rd,_ra,_rv,_rn,_rM,_rI,_rc,_rbm,_rf,_rb,_r8,_r5],[4,_wZ,_wL,2090177,1254756,689912,9364712,_wY,_wbn,_wbn,_wM,18729424,27194188]⟩,⟨[_ri,_rd,_ra,_re,_rg,_rM,_rI,_rc,_rR,_rm,_rb,_r8],[16,_wz,_wl,6247356,9679164,_wP,_wbq,7606576,_wS,8450832,_wm,20529320]⟩,⟨[_ri,_rd,_ra,_re,_rv,_rn,_rq,_rM,_rm,_rb,_rF],[1,_wd,_wa,467324,65239,_wD,_wE,250897,_wc,_wb,_we]⟩,⟨[_ri,_rd,_ra,_re,_rj,_rm,_rf,_rb,_rF,_rcY,_rs,_rbk],[4,_wZ,_wL,1561839,19707027,_wY,_wP,_wM,6248000,_w3,25290880,23510689]⟩,⟨[_ri,_rd,_ra,_re,_rj,_rM,_rcK,_rc,_rb,_rF,_rs],[1,_wd,_wa,522504,1265169,237102,_wbo,_wc,_wb,_we,1580680]⟩,⟨[_ri,_rd,_ra,_re,_rn,_rM,(_l (_k 0) (_s (_k 0) _v0)),_rc,_rb,_rF,_rbq],[1,_wd,_wa,206368,_wD,_wA,_wE,_wc,_wb,_we,_w9]⟩,⟨[_ri,_rd,_ra,_rj,_rM,(_l (_k 0) (_s (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0)) (_k 5))),_rc,_rf,_rb,_rF,_rs,_rH],[32,160000,7189472,34056516,8092749,550869,32114816,14698188,1817312,49984000,29454680,29396376]⟩,⟨[_ri,_rd,_ra,_rn,_rM,_rdj,_rc,_rr,_rb,_rF,_rbq,(_t (_s (_a _v8 (_m 4 _v0)) _v2) (_k 2))],[16,_wz,_wl,2102708,6620015,1561839,_wu,2945468,_wm,_wS,29425528,5890936]⟩,⟨[_ri,_rd,_ra,_rj,_rM,_rz,_rc,_rf,_rb,_rF,_rbv,_rH],[1,_wd,_wa,419945,183864,132272,_wc,735456,_wb,_we,_wE,_wi]⟩,⟨[_ri,_rd,_ra,_rj,_rM,_rdj,_rc,_rb,_rF,_rZ,_rs],[1,_wd,_wa,2136009,367728,174168,_wc,_wb,_we,2449698,2451520]⟩]
private lemma _H18:FQ.allOkW 0 _L18=true:=by decide +kernel
private lemma _c18(e:List Int)(i:Nat):FQ.ApplyRows e (FQ.getC _L18 i).rs:=FQ.applyCW e 0 _L18 _H18 i
private abbrev _L19:List FQ.C:=[⟨[_ri,_rd,_ra,_rj,_rM,(_l (_k 0) (_s _v4 (_k 1))),_rz,_rc,_rb,_rF,_rs],[16,_wz,_wl,9679164,2209101,14698188,2112708,_wu,_wm,_wS,_wbb]⟩,⟨[_ri,_rd,_ra,_re,_rj,_rM,_rt,_rc,_rb,_rF,_rs],[1,_wd,_wa,522504,1265169,237102,_wbo,_wc,_wb,_we,1580680]⟩,⟨[_rcD,_ra,_rh,_rbg,_rp,_rq,_rj,_rc,_rb],[1,_wa,_wg,_wk,_wq,_wbi,_wQ,_ww,_wb]⟩,⟨[_rcD,_ra,_rh,_rp,_rY,_rg,_r1,_rc,_rb,_r2],[7,1572697,10329984,11549997,7928966,1353457,_wbj,6857116,397537,_wI]⟩,⟨[_rcD,_ra,_rh,_rY,_rg,_rba,_rm,_rb,_rT,_rbQ],[1,_wa,_wg,_wq,_wQ,1544700,_wbj,_wb,_wI,1234901]⟩,⟨[_rcD,_ra,_rh,_rbg,_rY,_rg,_rm,_rb,_rT,_rbR],[2,_w4,_w0,386175,5565418,386702,1959176,_w5,4897940,619598]⟩,⟨[_rcD,_ra,_rh,_rbg,_rg,_rba,_rm,_rb,_rT,_rbV],[8,_wB,11805696,1234901,1546808,2478392,10315096,_wC,25787740,22261672]⟩,⟨[_rbu,_ra,_rh,_rp,_rq,_rj,_rc,_ro,_rb,_rT],[1,_wa,_wg,_wq,4017610,_wQ,_ww,_wbj,_wb,_wI]⟩,⟨[_rbu,_ra,_rh,_rp,_rq,_rj,_rA,_rba,_rb,_rbh,_rca],[1,_wa,_wg,_wq,4017610,_wQ,_wbj,1544700,_wb,5048576,_wI]⟩,⟨[_rbu,_ra,_rh,_rp,_rq,_rj,_rc,_rb,_rcF],[1,_wa,_wg,_wq,_wbi,_wQ,_ww,_wb,_wbf]⟩,⟨[_rbu,_ra,_rp,_rq,_rj,_rA,_rf,_rb,_rcH,_rbT,_r3,_rbj],[1,_wa,_wq,4017610,1738051,_ww,1544700,_wb,_wI,68988,1959176,3089400]⟩,⟨[_rbu,_ra,_rp,_rn,_rq,_rE,_rm,_rr,_rb,_re,_rbC],[1,_wa,_wq,786237,_wbi,_wk,_ww,_ww,_wb,2455300,1959176]⟩,⟨[_rbu,_ra,_rp,_rq,_rj,_rE,_rN,_rc,_rf,_rb,_rH,_rbP],[1,_wa,_wq,_wbi,1669063,_wk,_wg,2455300,_wg,_wb,_w0,_w0]⟩,⟨[_rbu,_ra,_rp,_rq,_rj,_rbD,_rA,_rc,_rb,_re,_r3],[1,_wa,_wq,_wbi,_wQ,_wk,_wk,664052,_wb,_wg,631072]⟩,⟨[_rbu,_ra,_rp,_rq,_rj,_rA,_rba,_rb,_re,_rbh,_rca],[1,_wa,_wq,4017610,_wQ,_wbj,1544700,_wb,_wg,5048576,_wI]⟩,⟨[_rbu,_ra,_rh,_rY,_rg,_rE,_rm,_ro,_rb,_r6],[8,_wB,11805696,22261672,1546808,1234901,7836704,2478392,_wC,25787740]⟩,⟨[_rbu,_ra,_rp,_rbQ,_rG,_rm,_rf,_rb,_rH,_rcb,_rbU],[3,_wV,8348127,24122366,7269311,2938764,4427136,_wW,8854272,6241732,12276500]⟩,⟨[_rbu,_ra,_rh,_rY,_rbR,_rg,_rc,_rb,_rcb],[1,_wa,_wg,_wq,_wO,_wQ,_ww,_wb,_wbf]⟩,⟨[_rbu,_ra,_rh,_rbV,_rg,_rt,_rc,_rb,_rcb],[1,_wa,_wg,_wq,_wQ,_wO,_ww,_wb,_wbf]⟩,⟨[_rbu,_ra,_rh,_rp,_rY,_rg,_r1,_rc,_rb,_r2],[7,1572697,10329984,11549997,7928966,1353457,_wbj,6857116,397537,_wI]⟩,⟨[_rbu,_ra,_rY,_rg,_rc,_rm,_rf,_rb,_rH,_rs,_rT],[2,_w4,5565418,4573027,1096925,862251,_w0,_w5,5902848,1234901,11386539]⟩,⟨[_rbu,_ra,_rbE,_rp,_rY,_rg,_rbF,_rm,_ro,_rb],[1,_wa,_wk,_wO,_wbi,_wQ,_wg,_ww,496124,_wb]⟩,⟨[_rcE,_ra,_re,_r4,_rp,_rq,_rj,_rc,_rb],[1,_wa,_wg,_wk,_wq,_wbi,_wQ,_ww,_wb]⟩,⟨[_rcE,_ra,_re,_r4,_rY,_rbR,_rg,_rc,_rb],[1,_wa,_wg,_wk,_wq,_wO,_wQ,_ww,_wb]⟩,⟨[_rcE,_ra,_rcK,_re,_r4,_rbV,_rg,_rc,_rb],[1,_wa,_wO,_wg,_wk,_wq,_wQ,_ww,_wb]⟩,⟨[_rcE,_ra,(_l (_k 0) (_s _v3 (_k 2))),_re,_r4,_rY,_rg,_rbz,_rc,_rb],[8,_wB,25787740,11805696,1234901,22261672,1546808,10315096,7836704,_wC]⟩,⟨[_rcE,_ra,_rdc,_r4,_rp,_rY,_rg,_rby,_rc,_rb,_rbj],[1,_wa,_wg,_wk,_wO,_wbi,1669063,_wg,_ww,_wb,_w0]⟩,⟨[_rS,_ra,_re,_rv,_rp,_rn,_rm,_rb,_rbU,_rbv],[3,_wV,4427136,1191505,8348127,4317887,2938764,_wW,4897940,12316670]⟩,⟨[_rS,_ra,_re,_rv,_rY,_rbR,_rc,_rb,_rk],[1,_wa,_wg,_wk,_wq,_wO,_ww,_wb,_wQ]⟩,⟨[_rS,_ra,_re,_rv,_rbV,_rc,_rb,_rk,_rZ],[1,_wa,_wg,_wk,_wq,_ww,_wb,_wQ,_wO]⟩,⟨[_rS,_ra,_re,_rY,_rbR,_rz,_rc,_rb,_rk],[1,_wa,_wg,_wq,_wO,_wk,_ww,_wb,_wQ]⟩,⟨[_rS,_ra,_re,_rbV,_rz,_rc,_rb,_rk,_rZ],[1,_wa,_wg,_wq,_wk,_ww,_wb,_wQ,_wO]⟩]
private lemma _H19:FQ.allOkW 0 _L19=true:=by decide +kernel
private lemma _c19(e:List Int)(i:Nat):FQ.ApplyRows e (FQ.getC _L19 i).rs:=FQ.applyCW e 0 _L19 _H19 i
private abbrev _L20:List FQ.C:=[⟨[_rS,_ra,_re,_rv,_rY,_rm,_ro,_rb,_rk,_r6],[8,_wB,11805696,1234901,22261672,7836704,2478392,_wC,1546808,25787740]⟩,⟨[_rS,_ra,_re,_rp,_rt,_rU,_rc,_rb,_rk,_rs],[1,_wa,529104,_wq,1030966,236652,_ww,_wb,824423,1577680]⟩,⟨[_rS,_ra,_re,_rp,_rt,_rX,_rc,_rb,_rk,_rs],[1,_wa,2349504,_wq,3943606,291264,_ww,_wb,1552583,485440]⟩,⟨[_rS,_ra,_re,_rp,_rt,_r0,_rc,_rb,_rk,_rs],[5,_wF,7378560,13913545,43019150,_wbf,4897940,_wG,13588195,_wI]⟩,⟨[_rS,_ra,_re,_rp,_rV,_rz,_rU,_rb,_rk,_rs],[16,_wl,14651460,44523344,15673408,2061932,2239983,_wm,9066904,14933220]⟩,⟨[_rS,_ra,_re,_rp,_rV,_rz,_rX,_rb,_rk,_rs],[112,25163152,192159540,311663408,109713856,25633439,8959932,6360592,63468328,14933220]⟩,⟨[_rS,_ra,_re,_rp,_rV,_rz,_r0,_rb,_rk,_rs],[80,17973680,118056960,222616720,78367040,21509575,2986644,4543280,45334520,14933220]⟩,⟨[_rS,_ra,_re,_rp,_rV,_rt,_rU,_rb,_rk,_rs],[1,_wa,529104,_wq,_ww,1030966,236652,_wb,824423,1577680]⟩,⟨[_rS,_ra,_re,_rp,_rV,_rt,_rX,_rb,_rk,_rs],[1,_wa,2349504,_wq,_ww,3943606,291264,_wb,1552583,485440]⟩,⟨[_rS,_ra,_re,_rp,_rV,_rt,_r0,_rb,_rk,_rs],[5,_wF,7378560,13913545,4897940,43019150,_wbf,_wG,13588195,_wI]⟩,⟨[_rS,_ra,_re,_rv,_rp,_rV,_r7,_rb,_rk,_rs],[16,_wl,23611392,4301915,44523344,15673408,8959932,_wm,18026836,14933220]⟩,⟨[_rS,_ra,_re,_rp,_rz,_rm,_rb,_rk,_rs,_rbk],[16,_wl,23611392,44523344,4301915,15673408,_wm,18026836,14933220,24633340]⟩,⟨[_rS,_ra,_rp,_rbb,_rU,_rc,_rf,_rb,_rk,_rH,_rbv],[7,1572697,19478963,1048576,1160176,6857116,5689280,397537,5547761,11378560,10453254]⟩,⟨[_rS,_ra,_rp,_rz,_rN,_rc,_rf,_rb,_rk,_rH,_rbv,_rbP],[1,_wa,_wq,_wk,_wg,2455300,_wg,_wb,1669063,_w0,_wbi,_w0]⟩,⟨[_rS,_ra,_re,_rp,_rbb,_rc,_rf,_rb,_rk,_rbj,_rbv],[1,_wa,1160176,_wq,_wk,_ww,_wk,_wb,1455495,631072,_wbi]⟩,⟨[_rS,_ra,_rb3,_re,_rp,_rA,_rba,_rb,_rk,_rbv,_rbh,_rcL],[1,_wa,_wI,_wg,_wq,_wbj,1544700,_wb,_wQ,4017610,5048576,12621440]⟩,⟨[_rS,_ra,_rJ,_re,_rp,_r0,_rc,_rf,_rb,_rk,_rH],[1,_wa,8603830,529104,_wq,_wk,_ww,946608,_wb,2717639,1893216]⟩,⟨[_rS,_ra,_re,_rp,_rU,_rc,_rb,_rk,_rs,_rZ],[1,_wa,529104,_wq,236652,_ww,_wb,824423,1577680,1030966]⟩,⟨[_rS,_ra,_re,_rp,_rX,_rc,_rb,_rk,_rs,_rZ],[1,_wa,2349504,_wq,291264,_ww,_wb,1552583,485440,3943606]⟩,⟨[_rS,_ra,_re,_rp,_r0,_rc,_rb,_rk,_rs,_rZ],[5,_wF,7378560,13913545,_wbf,4897940,_wG,13588195,_wI,43019150]⟩,⟨[_rS,_ra,_re,_rp,_rt,_rM,_rc,_rb,_rk,_rs],[1,_wa,529104,_wq,1030966,236652,_ww,_wb,1771031,1577680]⟩,⟨[_rS,_ra,_re,_rv,_rp,_rV,_rM,_rb,_rk,_rs],[16,_wl,14651460,2061932,44523344,15673408,2239983,_wm,18026836,14933220]⟩,⟨[_rS,_ra,_rp,_rz,_rM,_rc,_rf,_rb,_rk,_rH,_rbv],[1,_wa,_wq,131072,184464,_ww,737856,_wb,931207,_wg,_wbi]⟩,⟨[_rS,_ra,_re,_rp,_rM,_rc,_rb,_rk,_rs,_rZ],[1,_wa,529104,_wq,236652,_ww,_wb,1771031,1577680,1030966]⟩,⟨[_rS,_ra,_re,_rp,_rg,_rq,_rV,_rz,_rb],[1,_wa,_wg,_wq,_wQ,_wbi,_ww,_wk,_wb]⟩,⟨[_rS,_ra,_rv,_rp,_rg,_rq,_rV,_r7,_rf,_rb,_rH],[1,_wa,_wk,_wq,1669063,_wbi,_ww,_wg,_wg,_wb,_w0]⟩,⟨[_rS,_ra,_rp,_rq,_rz,_rm,_rf,_rb,_rbK,_rH,_rdd],[3,_wV,8348127,24122366,1560433,2938764,4427136,_wW,7269311,8854272,12276500]⟩,⟨[_rS,_ra,_re,_rp,_rg,_rq,_rc,_rb,_rcn],[1,_wa,_wg,_wq,_wQ,_wbi,_ww,_wb,_wbf]⟩,⟨[_rS,_ra,_rp,_rg,_rq,_rc,_rf,_ro,_rb,_rH,_rT],[1,_wa,_wq,1669063,4017610,_ww,_wg,1048576,_wb,_w0,_wI]⟩]
private lemma _H20:FQ.allOkW 0 _L20=true:=by decide +kernel
private lemma _c20(e:List Int)(i:Nat):FQ.ApplyRows e (FQ.getC _L20 i).rs:=FQ.applyCW e 0 _L20 _H20 i
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
private lemma _bfZ0(x:ℤ):0<=x - x/\0 <=-(x - x):=by omega
private lemma _bfF0(a ρ τ:ℤ):0<=(8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ /\ 0 <=-((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
private lemma _bfF1(a y ρ τ:ℤ):0<=(a+y+ρ-2*τ)-a-y-ρ+2*τ /\ 0 <=-((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
private lemma _bfF2(a ρ τ:ℤ):0<=(8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)/\0 <=-((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
private lemma _bfF3(a:ℤ):0<=(a%2)-a+2*(a/2)/\0 <=-((a%2)-a+2*(a/2)):=by omega
private lemma _bfF4(a:ℤ):0<=(a%2)/\0<=1-(a%2):=by omega
private lemma _bfF5{a:ℤ}(h:0<=a):0<=a-(a%2):=by omega
private lemma _bfDiv2(x:ℤ):0<=x-2*(x/2)/\0<=1-x+2*(x/2):=by omega
private lemma _bfDvd2{x:ℤ}(h:(2:ℤ) ∣ x):0<=x-2*(x/2)/\0 <=-(x-2*(x/2)):=by omega
private lemma _bfDvd2'{x:ℤ}(h:(2:ℤ) ∣ x):0<=x-2*(x/2)/\0<=2*(x/2)-x:=by omega
private lemma _bfDiv4(x:ℤ):0<=(x/2)-2*(x/4)/\0<=1-(x/2)+2*(x/4):=by omega
private lemma _bfEq0{x y:ℤ}(h:x=y):0<=x-y/\0 <=-(x-y):=by omega
private lemma _bfEq0'{a H y t:ℤ}(h:2*t=a+H+y):0<=2*t-a-H-y/\0<=a+H+y-2*t:=by omega
private lemma _bfQ10(τ:ℤ):0<=(ucQ76 1 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
private lemma _bfQ11(τ:ℤ):0<=(ucQ76 1 τ)-τ+1:=by unfold ucQ76 ucQ;split_ifs <;> omega
private lemma _bfQ12{τ:ℤ}(h:0 <= τ):0<=1-τ \/ 0 <= τ-3\/0<=(ucQ76 1 τ)-τ:=by unfold ucQ76 ucQ;split_ifs <;> omega
private lemma _bfQ20(τ:ℤ):0<=(ucQ76 2 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
private lemma _bfQ21(τ:ℤ):0<=(ucQ76 2 τ)-τ+2:=by unfold ucQ76 ucQ;split_ifs <;> omega
private lemma _bfQ23(τ:ℤ):0<=3-τ \/ 0 <= τ-5\/0<=(ucQ76 2 τ)-τ:=by unfold ucQ76 ucQ;split_ifs <;> omega
private lemma _bfQ27(τ:ℤ):0<=7-τ \/ 0 <= τ-9\/0<=(ucQ76 2 τ)-τ:=by unfold ucQ76 ucQ;split_ifs <;> omega
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
def rateOne76:Rate:=⟨6291243,3014490,3936928,1003588,56791,279000,224671⟩
private lemma uDJb76{j:ℕ}{a H ρ τ y t φ i m:ℤ}(s:Site 0 5 a H ρ τ y t φ i m)(dv:(1:ℤ)∣τ)(ad:EarlyInfo68 j a ρ τ y t φ)(aj:True) :
 0<=315536*((8*a+20*ρ-8*τ))+1475712*(H)-191351*(y)-1477322*(τ)+2766709*((ucQ76 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))+6291243:=by
 let _E:List Int:=[τ,a,y,ρ,H,a % 2,i,m,0,0,0,0,0,ucQ76 1 τ];have ha:=s.ha;have mn:=s.mn;have hn:=s.nn;have mh:=s.low (by decide)
 have k:=s.node (by decide)
 obtain ⟨d,pol⟩:=s.z rfl;have v (h:0<τ):=s.uv5 (by decide) h
 norm_num[ubQ.uhx,ubQ.ufX] at v;have f0:=_bfF0 a ρ τ;have f1:=_bfF1 a y ρ τ;have q:=_bfF4 a;have w:=_bfF5 ha;have x:0<=a:=ha;have g:0<=i:=hn;have f:0<=m:=mn;have ae:=_bfDiv2 τ;have af:=_bfDiv2 ρ;have l:0<=H+1:=by clear*-mh;omega
 have n:0<=(8*a+20*ρ-8*τ)+12:=by clear*-d;omega
 have o:=_bfQ10 τ;have r:=_bfQ11 τ;have p:0<=y/\0<=1-y:=by clear*-k;split_ifs at k <;> omega
 have b:0 <= -τ /\ 0 <=-y\/0 <= τ-1/\0<=y-1:=by clear*-k;split_ifs at k <;> omega
 have ag:0 <= -τ \/ 0<=(8*a+20*ρ-8*τ)+4*H-4*a+16\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+13\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+20:=by clear*-v;omega
 have ah:0 <= τ-1\/0<=(8*a+20*ρ-8*τ)-a+13:=by clear*-pol;omega
 have c:0 <= -τ \/ 0<=(8*a+20*ρ-8*τ)-a\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(16):=by clear*-pol;omega
 have ai:=_bfQ10 τ;have ab:=_bfEq0' s.intt;have ac:0 <= τ:=by exact s.ht
 have aa:=_bfQ12 s.ht
 by_contra! bad64
 have e:0 <=-1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)-191351*(y)-1477322*(τ)+2766709*((ucQ76 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))+6291243):=by clear*-bad64;omega
 obtain b|b:=b
 .exact _c0 _E 0 e f l n o b.1 b.2 q.2 g
 .obtain hh1|hh1:=lt_or_ge ρ 0
  .obtain c|c|c:=c
   .exact _c0 _E 1 b.1 c
   .exact _c0 _E 2 e f l o r p.2 c q.2 g hh1
   .first | linarith only[e,f,n,o,p,b,c,q,g,hh1] | (unfold ucQ76 ucQ at bad64;split_ifs at bad64 <;> omega)
  .exact _c0 _E 3 e f l n r p.2 w x g hh1
private lemma uDJc76{j:ℕ}{a H ρ τ y t φ i m:ℤ}(s:Site 1 5 a H ρ τ y t φ i m)(dv:(1:ℤ)∣τ)(ag:EarlyInfo68 j a ρ τ y t φ)(ak:True) :
 0<=315536*((8*a+20*ρ-8*τ))+1475712*(H)-191351*(y)-1477322*(τ)+2766709*((ucQ76 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))+3014490:=by
 let _E:List Int:=[τ,a,y,ρ,H,a % 2,i,m,t,0,0,0,0,ucQ76 1 τ,a / 2];have ha:=s.ha;have ht:=s.ht;have mn:=s.mn;have hn:=s.nn;have ac:=s.intt;have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl;have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num[ubQ.uhx,ubQ.ufX] at hp;have f0:=_bfF0 a ρ τ;have f1:=_bfF1 a y ρ τ;have f2:=_bfF2 a ρ τ;have r:=_bfF3 a;have c:=_bfF4 a;have f5:=_bfF5 ha;have v:0<=2*t-a-H-y/\0 <=-(2*t-a-H-y):=by clear*-ac;omega
 have f7:0<=a:=ha;have f8:0 <= τ:=ht;have k:0<=i:=hn;have f:0<=m:=mn;have ah:=_bfDiv2 τ;have n:0<=H+1:=by clear*-mh;omega
 have ab:0<=(8*a+20*ρ-8*τ)+8:=by clear*-d;omega
 have p:=_bfQ10 τ;have aa:=_bfQ11 τ;have x:0<=1-τ \/ 0 <= τ-3\/0<=(ucQ76 1 τ)-τ:=by clear*-;unfold ucQ76 ucQ;split_ifs <;> omega
 have q:0<=y/\0<=1-y:=by clear*-hy;split_ifs at hy <;> omega
 have b:0 <= -τ /\ 0 <=-y\/0 <= τ-1/\0<=y-1:=by clear*-hy;split_ifs at hy <;> omega
 have ai:0 <= -τ \/ 0<=(8*a+20*ρ-8*τ)+4*H-4*a+12\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+11\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+15:=by clear*-hp;omega
 have w:0 <= τ-1\/0<=(8*a+20*ρ-8*τ)-a+11:=by clear*-pol;omega
 have z:0 <= -τ \/ 0<=(8*a+20*ρ-8*τ)-a\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(12):=by clear*-pol;omega
 have g:0<=(8*a+20*ρ-8*τ)+7\/0<=H-a-1/\0 <= τ-1:=by clear*-d pos;omega
 have l:0<=(8*a+20*ρ-8*τ)-(-3)\/0<=(-5)-(8*a+20*ρ-8*τ)\/0 <= τ-(1)\/0<=(-1)-τ \/ 0<=a-(8)\/0<=(6)-a\/0<=H-5:=by clear*-first;omega
 have aj:=_bfQ10 τ;have ae:=_bfEq0' s.intt;have af:0 <= τ:=by exact s.ht
 have ad:=_bfQ12 s.ht
 by_contra! bad64
 have e:0 <=-1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)-191351*(y)-1477322*(τ)+2766709*((ucQ76 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))+3014490):=by clear*-bad64;omega
 obtain b|b:=b
 .obtain g|g:=g
  .obtain hh2|hh2:=lt_or_ge H 0
   .obtain hh3|hh3:=lt_or_ge t 0
    .exact _c0 _E 4 n q.1 v.1 f7 hh3
    .obtain hh4|hh4:=lt_or_ge (a/2) 1
     .obtain hh5|hh5:=lt_or_ge ρ 0
      .exact _c0 _E 5 g r.1 c.2 f8 hh4 hh5
      .exact _c0 _E 6 e f n p b.1 b.2 c.2 f7 k hh5
     .obtain hh5|hh5:=lt_or_ge t 1
      .exact _c0 _E 7 n q.1 r.2 c.1 v.1 hh4 hh5
      .obtain hh6|hh6:=lt_or_ge (a/2) 2
       .obtain hh7|hh7:=lt_or_ge (2*a+5*ρ-2*τ) 0
        .obtain hh8|hh8:=lt_or_ge ρ (-1)
         .exact _c0 _E 8 g r.1 c.2 f8 hh6 hh8
         .exact _c0 _E 9 e f n p b.1 b.2 r.2 c.1 k hh4 hh8
        .exact _c0 _E 10 e f n p b.1 b.2 c.2 k hh7
       .obtain hh7|hh7:=lt_or_ge t 2
        .exact _c0 _E 11 n q.1 r.2 c.1 v.1 hh6 hh7
        .obtain hh8|hh8:=lt_or_ge (a/2) 3
         .obtain hh9|hh9:=lt_or_ge (2*a+5*ρ-2*τ) 0
          .obtain hh10|hh10:=lt_or_ge ρ (-2)
           .exact _c0 _E 12 g r.1 c.2 f8 hh10 hh8
           .exact _c0 _E 13 e f p b.1 b.2 r.2 v.2 k hh10 hh2 hh6 hh7
          .exact _c0 _E 10 e f n p b.1 b.2 c.2 k hh9
         .obtain hh9|hh9:=lt_or_ge t 3
          .exact _c0 _E 14 n q.1 r.2 c.1 v.1 hh8 hh9
          .obtain w|w:=w
           .exact _c0 _E 15 b.1 w
           .obtain hh11|hh11:=lt_or_ge (2*a+5*ρ-2*τ) 0
            .obtain l|l|l|l|l|l|l:=l
             .exact _c0 _E 16 l hh11
             .exact _c0 _E 17 b.2 w l v.2 hh2 hh9
             .exact _c0 _E 15 b.1 l
             .exact _c0 _E 18 l f8
             .exact _c0 _E 19 w l hh11
             .exact _c0 _E 20 b.2 l v.2 hh2 hh9
             .exact _c0 _E 21 l hh2
            .exact _c0 _E 10 e f n p b.1 b.2 c.2 k hh11
   .obtain hh3|hh3:=lt_or_ge t 1
    .exact _c0 _E 22 e f p q.1 b.1 g f5 v.1 k hh2 hh3
    .obtain hh4|hh4:=lt_or_ge (a/2) 1
     .exact _c0 _E 23 e f p b.1 b.2 g r.1 c.2 v.2 k hh3 hh4
     .obtain hh5|hh5:=lt_or_ge ρ (-1)
      .obtain w|w:=w
       .exact _c0 _E 15 b.1 w
       .obtain hh7|hh7:=lt_or_ge (a/2) 2
        .exact _c0 _E 24 g r.1 c.2 f8 hh5 hh7
        .exact _c0 _E 25 e f p b.1 b.2 w r.2 c.2 k hh2 hh7
      .exact _c0 _E 26 e f p b.1 b.2 r.2 c.1 k hh2 hh4 hh5
  .exact _c0 _E 15 b.1 g.2
 .obtain g|g:=g
  .obtain hh2|hh2:=lt_or_ge t 1
   .obtain hh3|hh3:=lt_or_ge (2*a+5*ρ-2*τ) (-1)
    .exact _c0 _E 27 g hh3
    .obtain hh4|hh4:=lt_or_ge ρ 1
     .exact _c0 _E 28 n b.1 b.2 g v.1 hh2 hh4
     .exact _c0 _E 29 e f n aa q.2 g f5 f7 k hh4
   .obtain hh3|hh3:=lt_or_ge (2*a+5*ρ-2*τ) (-1)
    .exact _c0 _E 27 g hh3
    .obtain hh4|hh4:=lt_or_ge (a+y+ρ-2*τ) 0
     .obtain x|x|x:=x
      .exact _c0 _E 30 e f p x b.2 f5 v.2 k hh2 hh3 hh4
      .exact _c0 _E 31 e f n aa x q.2 c.2 k hh3
      .exact _c1 _E 0 e f n x q.2 b.1 c.2 k hh3
     .obtain hh5|hh5:=lt_or_ge ρ 0
      .obtain z|z|z:=z
       .exact _c0 _E 1 b.1 z
       .exact _c1 _E 1 e f n p aa q.2 z c.2 k hh5
       .first | linarith only[e,f,p,q,b,z,c,k,hh3,hh5] | (unfold ucQ76 ucQ at bad64;split_ifs at bad64 <;> omega)
      .exact _c1 _E 2 e f aa q.2 c.2 f5 v.2 k hh2 hh4 hh5
  .exact _c1 _E 3 e f ab p aa q.2 g.1 f5 f7 k
private lemma uDJd76{j:ℕ}{a H ρ τ y t φ i m:ℤ}(s:Site 2 5 a H ρ τ y t φ i m)(dv:(1:ℤ)∣τ)(ac:EarlyInfo68 j a ρ τ y t φ)(ae:True) :
 0<=315536*((8*a+20*ρ-8*τ))+1475712*(H)-191351*(y)-1477322*(τ)+2766709*((ucQ76 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))-279000*(if (1:ℤ)<=a then (1:ℤ) else 0)+0:=by
 have ha:=s.ha;have mn:=s.mn;have hn:=s.nn;have mh:=s.mid (by decide)
 have x:=s.node (by decide)
 obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl;have hp:=s.umi;have f0:=_bfF0 a ρ τ;have f2:=_bfF2 a ρ τ;have f3:=_bfF3 a;have p:=_bfF4 a;have f5:=_bfF5 ha;have z:0<=a:=ha;have f:0<=i:=hn;have e:0<=m:=mn;have k:0<=H:=by clear*-mh;omega
 have r:0<=(8*a+20*ρ-8*τ):=by clear*-d;omega
 have l:=_bfQ10 τ;have v:=_bfQ11 τ;have n:0<=y/\0<=1-y:=by clear*-x;split_ifs at x <;> omega
 have b:0 <= -τ /\ 0 <=-y\/0 <= τ-1/\0<=y-1:=by clear*-x;split_ifs at x <;> omega
 have g:0 <= -τ \/ 0<=(8*a+20*ρ-8*τ)+4*H-4*a+(-4)\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+3\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+5:=by clear*-hp;omega
 have q:0<=(8*a+20*ρ-8*τ)-a+0\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(-4):=by clear*-pol;omega
 have h:0 <=-a/\0 <=-(if (1:ℤ)<=a then (1:ℤ) else 0)\/0<=a-1/\0<=(if (1:ℤ)<=a then (1:ℤ) else 0)-1/\0<=1-(if (1:ℤ)<=a then (1:ℤ) else 0):=by split_ifs <;> omega
 have o:0<=1-(if (1:ℤ)<=a then (1:ℤ) else 0):=by split_ifs <;> omega
 have ad:=_bfQ10 τ;have w:=_bfEq0' s.intt;have aa:0 <= τ:=by exact s.ht
 have ab:=_bfQ12 s.ht
 by_contra! bad64
 have c:0 <=-1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)-191351*(y)-1477322*(τ)+2766709*((ucQ76 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))-279000*(if (1:ℤ)<=a then (1:ℤ) else 0)+0):=by clear*-bad64;omega
 obtain h|h:=h
 .obtain b|b:=b
  .linarith only[c,e,k,r,l,b,h,f5,f]
  .obtain g|g|g|g:=g
   .exact _c0 [τ] 1 b.1 g
   .obtain hh3|hh3:=lt_or_ge ρ 1
    .linarith only[r,b,h,hh3]
    .linarith only[c,e,k,r,v,n,h,f5,z,f,hh3]
   .linarith only[c,e,k,l,n,b,g,h,p,z,f]
   .linarith only[c,e,k,l,n,b,g,h,p,z,f]
 .obtain b|b:=b
  .obtain q|q:=q
   .obtain hh3|hh3:=lt_or_ge t 1
    .linarith only[w,k,n,h,hh3]
    .obtain hh4|hh4:=lt_or_ge ρ 0
     .obtain hh5|hh5:=lt_or_ge t 2
      .exact _c1 [τ,a,y,ρ,H,0,0,0,t] 4 w.1 aa k r n.1 hh4 hh5
      .obtain hh6|hh6:=lt_or_ge (a/2) 2
       .linarith only[c,e,w,r,l,b,o,f3,p,f,hh5,hh6]
       .linarith only[c,e,k,l,b,q,o,f3,p,f,hh6]
     .linarith only[c,e,k,l,b,h,o,p,f,hh4]
   .linarith only[c,e,k,l,b,q,h,o,p,f]
  .obtain q|q:=q
   .obtain g|g|g|g:=g
    .exact _c0 [τ] 1 b.1 g
    .obtain hh4|hh4:=lt_or_ge H 2
     .obtain hh5|hh5:=lt_or_ge t 2
      .obtain hh6|hh6:=lt_or_ge (a%2) 1
       .linarith only[c,e,k,l,v,n,g,h,o,f,hh6]
       .obtain hh7|hh7:=lt_or_ge ρ 1
        .exact _c1 [τ,a,y,ρ,H,0,0,0,t] 5 w.1 k b.1 b.2 q hh5 hh7
        .linarith only[c,e,k,r,v,n,h,o,p,f,hh7]
      .linarith only[c,e,w,l,v,n,g,o,p,f,hh4,hh5]
     .first | linarith only[c,e,r,l,v,n,o,p,f,hh4] | (unfold ucQ76 ucQ at bad64;split_ifs at bad64 <;> omega)
    .linarith only[c,e,k,l,n,b,g,h,o,p,f]
    .linarith only[c,e,k,l,n,b,g,h,o,p,f]
   .obtain hh3|hh3:=lt_or_ge H 2
    .obtain hh4|hh4:=lt_or_ge t 2
     .obtain hh5|hh5:=lt_or_ge (a%2) 1
      .linarith only[c,e,k,l,v,n,q,h,o,f,hh5]
      .obtain hh6|hh6:=lt_or_ge ρ 1
       .linarith only[c,e,l,n,b,q,o,p,f,hh3,hh6]
       .linarith only[c,e,k,r,v,n,h,o,p,f,hh6]
     .linarith only[c,e,w,l,v,n,q,o,p,f,hh3,hh4]
    .first | linarith only[c,e,r,l,v,n,o,p,f,hh3] | (unfold ucQ76 ucQ at bad64;split_ifs at bad64 <;> (first | omega | (obtain ht|ht:=lt_or_ge t 3 <;> omega)))
private lemma uDJe76{j:ℕ}{a H ρ τ y t φ i m:ℤ}(s:Site 3 5 a H ρ τ y t φ i m)(dv:(1:ℤ)∣τ)(ac:EarlyInfo68 j a ρ τ y t φ)(ae:True) :
 0<=315536*((8*a+20*ρ-8*τ))+1475712*(H)-191351*(y)-1477322*(τ)+2766709*((ucQ76 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))-3936928:=by
 let _E:List Int:=[τ,a,y,ρ,H,a % 2,i,m,t,0,0,0,0,ucQ76 1 τ];have ha:=s.ha;have mn:=s.mn;have hn:=s.nn;have mh:=s.mid (by decide)
 have n:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl;have f0:=_bfF0 a ρ τ;have k:=_bfF4 a;have f5:=_bfF5 ha;have l:0<=i:=hn;have h:0<=m:=mn;have o:0<=H:=by clear*-mh;omega
 have f:0<=(8*a+20*ρ-8*τ)-16:=by clear*-d;omega
 have x:=_bfQ10 τ;have v:=_bfQ11 τ;have e:0<=1-τ \/ 0 <= τ-3\/0<=(ucQ76 1 τ)-τ:=by clear*-;unfold ucQ76 ucQ;split_ifs <;> omega
 have p:0<=y/\0<=1-y:=by clear*-n;split_ifs at n <;> omega
 have c:0 <= -τ /\ 0 <=-y\/0 <= τ-1/\0<=y-1:=by clear*-n;split_ifs at n <;> omega
 have r:0<=a-1/\0 <=-(a-1):=by clear*-sim;omega
 have ad:=_bfQ10 τ;have w:=_bfEq0' s.intt;have ab:0 <= τ:=by exact s.ht
 have b:0 <= -τ \/ 0 <= τ-2\/0 <= -ρ \/ 0 <= ρ-2\/0<=H-1:=by
  obtain ⟨θ,γ,u,B⟩:=s.node63 (by decide)
  have wr:=B.middle_wronskian_contact;norm_num[ubQ.uhx] at wr;have eq:=B.wronskian_order;have af:=B.middle_high_odd_contact (by decide)
  by_contra! q
  have sy:y=1:=n.trans (if_pos (by omega))
  have hu:u<0:=by omega
  have z:=(B.unique_minimum_contact (a+3+y+4*ρ-8*τ)
    (Or.inr (Or.inr ⟨rfl,by omega,by omega⟩))).1
  norm_num[ubQ.ufX] at z;omega
 have aa:=_bfQ12 s.ht
 by_contra! bad64
 have g:0 <=-1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)-191351*(y)-1477322*(τ)+2766709*((ucQ76 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))-3936928):=by clear*-bad64;omega
 obtain c|c:=c
 .exact _c1 _E 6 g h o f x c.1 c.2 k.2 l
 .obtain b|b|b|b|b:=b
  .exact _c0 _E 15 b c.1
  .obtain e|e|e:=e
   .exact _c1 _E 7 b e
   .exact _c1 _E 8 g h o f v e p.2 k.2 l
   .exact _c1 _E 9 g h b o f e p.2 k.2 l
  .exact _c1 _E 10 b f c.1 r.2
  .exact _c1 _E 11 g h b o f v p.2 r.1 k.2 l
  .obtain hh2|hh2:=lt_or_ge t 2
   .exact _c1 _E 12 w.1 b c.2 r.1 hh2
   .exact _c1 _E 13 g h w.2 f x v p.2 r.2 k.2 l hh2
private lemma uDJf76{j:ℕ}{a H ρ τ y t φ i m:ℤ}(s:Site 4 5 a H ρ τ y t φ i m)(dv:(1:ℤ)∣τ)(ai:EarlyInfo68 j a ρ τ y t φ)(al:True) :
 0<=315536*((8*a+20*ρ-8*τ))+1475712*(H)-191351*(y)-1477322*(τ)+2766709*((ucQ76 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))+0:=by
 let _E:List Int:=[τ,a,y,ρ,H,a % 2,i,m,t,0,0,0,0,ucQ76 1 τ,a / 2,0,0,ρ / 2];have ha:=s.ha;have mn:=s.mn;have hn:=s.nn;have af:=s.intt;have mh:=s.mid (by decide)
 have ae:=s.uuO;obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl;obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl;have f0:=_bfF0 a ρ τ;have f1:=_bfF1 a y ρ τ;have f2:=_bfF2 a ρ τ;have f3:=_bfF3 a;have l:=_bfF4 a;have z:=_bfF5 ha;have q:0<=2*t-a-H-y/\0 <=-(2*t-a-H-y):=by clear*-af;omega
 have f7:0<=a:=ha;have e:0<=i:=hn;have c:0<=m:=mn;have aj:=_bfDiv2 τ;have ac:=_bfDiv2 ρ;have h:0<=H:=by clear*-mh;omega
 have x:0<=(8*a+20*ρ-8*τ):=by clear*-d;omega
 have k:=_bfQ10 τ;have ad:=_bfQ11 τ;have o:0<=1-τ \/ 0 <= τ-3\/0<=(ucQ76 1 τ)-τ:=by clear*-;unfold ucQ76 ucQ;split_ifs <;> omega
 have r:0<=y/\0<=1-y:=by clear*-yl yh;omega
 have v:0 <= -τ \/ 0 <=-y:=by clear*-yu;omega
 have f:0 <= τ-1\/0 <=-(a%2)\/0<=(8*a+20*ρ-8*τ)-1:=by have ab:=s.ht;clear*-do0 ab;omega
 have p:0<=(8*a+20*ρ-8*τ)-a+3*y\/0<=(8*a+20*ρ-8*τ)-4*a+4*H:=by clear*-pol;omega
 have w:0 <= -τ \/ 0<=(8*a+20*ρ-8*τ)-1\/0 <=-(a%2)\/0 <= -ρ-2/\0<=3*a-8*τ:=by clear*-pos d;omega
 have n:0<=(8*a+20*ρ-8*τ)-1\/0 <= τ-1\/0 <=-a:=by have ab:=s.ht;clear*-d e0 ab;omega
 have g:0<=(8*a+20*ρ-8*τ)+4*H-4*a-4*y\/0<=(8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H\/0<=(8*a+20*ρ-8*τ)+5*y-3*a-32*τ:=by clear*-ae;omega
 have ak:=_bfQ10 τ;have ah:=_bfEq0' s.intt;have aa:0 <= τ:=by exact s.ht
 have ag:=_bfQ12 s.ht
 by_contra! bad64
 have b:0 <=-1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)-191351*(y)-1477322*(τ)+2766709*((ucQ76 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))+0):=by clear*-bad64;omega
 obtain hh0|hh0:=lt_or_ge y 1
 .obtain hh1|hh1:=lt_or_ge (a+y+ρ-2*τ) 0
  .obtain hh2|hh2:=lt_or_ge τ 1
   .exact _c1 _E 14 b c h x k r.1 z e hh1 hh2
   .obtain hh3|hh3:=lt_or_ge ρ 1
    .obtain p|p:=p
     .obtain o|o|o:=o
      .exact _c1 _E 15 o r.1 p hh1 hh3
      .exact _c1 _E 16 b c h x ad o l.2 e hh0
      .exact _c1 _E 17 b c h x o l.2 e hh0 hh2
     .obtain w|w|w|w:=w
      .exact _c1 _E 18 w hh2
      .obtain o|o|o:=o
       .exact _c1 _E 19 o r.1 w hh1 hh3
       .exact _c1 _E 20 b c h ad o w l.2 e hh0
       .exact _c1 _E 21 b c h o w l.2 e hh0 hh2
      .first | linarith only[b,c,x,k,p,w,e,hh0,hh2,hh3] | (unfold ucQ76 ucQ at bad64;split_ifs at bad64 <;> omega)
      .exact _c1 _E 22 x r.1 w.2 hh1
    .exact _c1 _E 23 b c h x ad z f7 e hh0 hh3
  .obtain p|p:=p
   .obtain f|f|f:=f
    .obtain g|g|g:=g
     .exact _c1 _E 24 b c h k f g l.2 e hh0 hh1
     .exact _c1 _E 25 b c h k f g l.2 e hh0 hh1
     .exact _c1 _E 26 b c h k f g l.2 e hh0 hh1
    .obtain n|n|n:=n
     .obtain g|g|g:=g
      .exact _c1 _E 27 b c h k f n g e hh0 hh1
      .exact _c1 _E 28 b c h k f n g e hh0 hh1
      .exact _c1 _E 29 b c h k f n g e hh0 hh1
     .obtain g|g|g:=g
      .exact _c1 _E 30 b c h k f n g e hh0 hh1
      .exact _c1 _E 31 b c h k f n g e hh0 hh1
      .exact _c2 _E 0 b c h k f n g e hh0 hh1
     .exact _c2 _E 1 b c h x k f n e hh0 hh1
    .obtain hh4|hh4:=lt_or_ge a 1
     .exact _c2 _E 2 b c h k f z e hh0 hh1 hh4
     .obtain hh5|hh5:=lt_or_ge t 1
      .exact _c2 _E 3 h r.1 q.1 hh4 hh5
      .obtain hh6|hh6:=lt_or_ge τ 1
       .obtain g|g|g:=g
        .exact _c2 _E 4 b c k p g l.2 q.2 e hh0 hh5 hh6
        .obtain hh8|hh8:=lt_or_ge (a/2) 1
         .exact _c2 _E 5 b c k f f3.1 l.2 q.2 e hh0 hh5 hh6 hh8
         .obtain hh9|hh9:=lt_or_ge (ρ/2) 0
          .obtain hh10|hh10:=lt_or_ge t 2
           .exact _c2 _E 6 aa ac.2 h r.1 f q.1 hh10 hh9
           .exact _c2 _E 7 b c h k p l.2 q.2 e hh0 hh10 hh6
          .exact _c2 _E 8 b c ac.1 h k f3.2 l.1 e hh0 hh6 hh8 hh9
        .exact _c2 _E 9 b c aa h k g l.2 q.2 e hh0 hh5
       .obtain g|g|g:=g
        .exact _c2 _E 10 b c h k g l.2 e hh0 hh1 hh6
        .exact _c2 _E 11 b c h k g l.2 e hh0 hh1 hh6
        .exact _c2 _E 12 b c h k g l.2 e hh0 hh1 hh6
   .obtain f|f|f:=f
    .exact _c2 _E 13 b c h k f p l.2 e hh0 hh1
    .exact _c2 _E 14 b c h x k f p e hh0 hh1
    .obtain hh4|hh4:=lt_or_ge a 1
     .exact _c2 _E 2 b c h k f z e hh0 hh1 hh4
     .obtain hh5|hh5:=lt_or_ge t 1
      .exact _c2 _E 3 h r.1 q.1 hh4 hh5
      .obtain hh6|hh6:=lt_or_ge τ 1
       .exact _c2 _E 15 b c k f p l.2 q.2 e hh0 hh5 hh6
       .exact _c2 _E 16 b c h k p l.2 e hh0 hh1 hh6
 .obtain hh1|hh1:=lt_or_ge t 1
  .exact _c2 _E 17 h q.1 f7 hh0 hh1
  .obtain v|v:=v
   .obtain f|f|f:=f
    .exact _c0 _E 15 v f
    .obtain n|n|n:=n
     .exact _c2 _E 18 b c h k r.2 v f n e
     .exact _c0 _E 15 v n
     .exact _c2 _E 19 b c x k r.2 v f n q.2 e hh1
    .obtain hh4|hh4:=lt_or_ge (a+y+ρ-2*τ) 2
     .exact _c2 _E 20 b c k v f z q.2 e hh0 hh1 hh4
     .obtain hh5|hh5:=lt_or_ge ρ 0
      .obtain hh6|hh6:=lt_or_ge (ρ/2) 0
       .obtain hh7|hh7:=lt_or_ge a 3
        .exact _c2 _E 21 aa f hh5 hh7
        .obtain hh8|hh8:=lt_or_ge (2*a+5*ρ-2*τ) 1
         .exact _c2 _E 22 f hh8
         .exact _c2 _E 23 b c h k r.2 v l.2 e hh8
       .exact _c2 _E 24 ac.1 hh5 hh6
      .exact _c2 _E 25 b c k r.2 v l.2 q.2 f7 e hh1 hh5
   .exact _c2 _E 26 v hh0
lemma uBYh76{j:ℕ}(b:True) :
 uAC676 ⟨315536,1475712,0,-191351,-1477322,2766709,0⟩ rateOne76 1 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info;have cap:=s.kind
 interval_cases k
 .have v:=uDJb76 s div info b
  norm_num[rateOne76,Rate.pen,Rate.node,Mix.eval] at v ⊢;linarith only[v]
 .have v:=uDJc76 s div info b
  norm_num[rateOne76,Rate.pen,Rate.node,Mix.eval] at v ⊢;linarith only[v]
 .have v:=uDJd76 s div info b
  by_cases c:(1:ℤ)<=a <;> norm_num[rateOne76,Rate.pen,Rate.node,Mix.eval,c] at v ⊢ <;> linarith only[v]
 .have v:=uDJe76 s div info b
  norm_num[rateOne76,Rate.pen,Rate.node,Mix.eval] at v ⊢;linarith only[v]
 .have v:=uDJf76 s div info b
  norm_num[rateOne76,Rate.pen,Rate.node,Mix.eval] at v ⊢;linarith only[v]
def rateTwoDeep76:Rate:=⟨6226243,3014490,3936928,1003588,56791,283376,224671⟩
private lemma uDJV76{j:ℕ}{a H ρ τ y t φ i m:ℤ}(s:Site 0 5 a H ρ τ y t φ i m)(dv:(2:ℤ)∣τ)(ab:EarlyInfo68 j a ρ τ y t φ)(ac:2<=j) :
 0<=217832*((8*a+20*ρ-8*τ))+2257344*(H)-255312*(y)-2257169*(τ)+2906816*((ucQ76 2 τ))+56791*(i)+224671*(m)-1003588*((a%2))+6226243:=by
 let _E:List Int:=[τ,a,y,ρ,H,a % 2,i,m,t,ucQ76 2 τ,0,τ / 2,t / 2,0,0,(a + y + ρ - 2 * τ) / 2,(a + y + ρ - 2 * τ + t) / 2,ρ / 2,(a + y + ρ - 2 * τ + t) / 4];have ha:=s.ha;have mn:=s.mn;have hn:=s.nn;have ai:=s.intt;have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol⟩:=s.z rfl;have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num[ubQ.uhx,ubQ.ufX] at hp;have f0:=_bfF0 a ρ τ;have f1:=_bfF1 a y ρ τ;have q:=_bfF4 a;have x:=_bfF5 ha;have f6:0<=2*t-a-H-y/\0 <=-(2*t-a-H-y):=by clear*-ai;omega
 have f7:0<=a:=ha;have k:0<=i:=hn;have g:0<=m:=mn;have l:0 <= τ-2*(τ/2)/\0 <=-(τ-2*(τ/2)):=by clear*-dv;omega
 have ad:=_bfDiv2 ρ;have c:0<=H+1:=by clear*-mh;omega
 have ae:0<=(8*a+20*ρ-8*τ)+12:=by clear*-d;omega
 have v:=_bfQ20 τ;have r:=_bfQ21 τ;have o:=_bfQ23 τ;have f:0<=y/\0<=1-y:=by clear*-hy;split_ifs at hy <;> omega
 have p:0 <= -τ /\ 0 <=-y\/0 <= τ-1/\0<=y-1:=by clear*-hy;split_ifs at hy <;> omega
 have w:0 <= -τ \/ 0<=(8*a+20*ρ-8*τ)+4*H-4*a+16\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+13\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+20:=by clear*-hp;omega
 have ao:0 <= τ-1\/0<=(8*a+20*ρ-8*τ)-a+13:=by clear*-pol;omega
 have b:0 <= -τ \/ 0<=(8*a+20*ρ-8*τ)-a\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(16):=by clear*-pol;omega
 have ag:0<=((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\0<=1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by clear*-;omega
 have ap:0<=((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)/\0 <=-(((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)):=by clear*-;omega
 have af:0<=(((a+y+ρ-2*τ+t)/2))-2*((a+y+ρ-2*τ+t)/4)/\0<=1-(((a+y+ρ-2*τ+t)/2))+2*((a+y+ρ-2*τ+t)/4):=by clear*-;omega
 have aq:=_bfZ0 (4*a+3*y+4*ρ+1);have ar:=_bfZ0 (t+4*τ-y);have au:0<=(t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))/\0 <=-((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=by clear*-;omega
 have n:0 <= -τ \/ 0 <=-t-1\/0<=1-a-ρ-6*τ \/ 0 <=-(4*a+3*y+4*ρ+1)-1\/0 <=-(t+4*τ-y)-1\/0 <=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)+t\/0<=2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t:=by
  clear*-ab ac ha;by_cases eq:uiu a ρ τ y t
  .have law:=(ab.law eq).parity.2
   simp only[zz,root1] at law;omega
  unfold uiu ufA at eq;omega
 have av:0 <= -τ \/ 0 <=-t-1\/0<=1-a-ρ-6*τ \/ 0 <=-(4*a+3*y+4*ρ+1)-1\/0 <=-(t+4*τ-y)-1\/0 <=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=((a+y+ρ-2*τ+t)/2)\/0<=2*((a+y+ρ-2*τ+t)/4)-((a+y+ρ-2*τ+t)/2):=by
  clear*-ab ac ha;by_cases eq:uiu a ρ τ y t
  .have law:=(ab.law eq).shifted ac |>.1
   simp only[zz,root1] at law;omega
  unfold uiu ufA at eq;omega
 have aw:0<=1-τ \/ 0 <= τ-3\/0<=1-t\/0<=t-3\/0<=3-a-y\/0<=a+y-5\/0 <= ρ-1\/0 <= -ρ-1\/0 <=-y-1\/0<=y-2:=by have q0:=ab.jet74 ac;clear*-q0;by_contra! e;apply q0 <;> omega
 have ax:=_bfQ20 τ;have al:0 <= τ-2*(τ/2)/\0<=2*(τ/2)-τ:=by clear*-dv;omega
 have am:=_bfEq0' s.intt;have an:0 <= τ:=by exact s.ht
 have aa:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=ab.floor.firstEven (by omega);unfold zz at xx;clear*-xx;omega
 have ah:0<=t-2*(t/2)/\0<=2*(t/2)-t:=by have xx:=ab.floor.secondEven ac;clear*-xx;omega
 have aj:=_bfQ23 τ;have ak:=_bfQ27 τ
 by_contra! bad64
 have e:0 <=-1-(217832*((8*a+20*ρ-8*τ))+2257344*(H)-255312*(y)-2257169*(τ)+2906816*((ucQ76 2 τ))+56791*(i)+224671*(m)-1003588*((a%2))+6226243):=by clear*-bad64;omega
 obtain p|p:=p
 .exact _c2 _E 27 e g c ae v p.1 p.2 q.2 k
 .obtain hh1|hh1:=lt_or_ge (τ/2) 1
  .exact _c2 _E 28 l.2 p.1 hh1
  .obtain hh2|hh2:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
   .obtain hh3|hh3:=lt_or_ge ρ 1
    .obtain o|o|o:=o
     .exact _c2 _E 29 aa.2 ae o p.2 hh2 hh3
     .obtain b|b|b:=b
      .exact _c0 _E 1 p.1 b
      .exact _c2 _E 30 e g c r o f.2 b q.2 k hh3
      .exact _c2 _E 31 e g c r o f.2 b q.2 k hh3
     .exact _c3 _E 0 e g l.1 c ae o f.2 q.2 k hh1
    .obtain hh4|hh4:=lt_or_ge (τ/2) 2
     .exact _c3 _E 1 e g l.2 c v f.2 x f7 k hh3 hh4
     .obtain o|o|o:=o
      .exact _c3 _E 2 l.1 o hh4
      .obtain hh6|hh6:=lt_or_ge (τ/2) 3
       .exact _c3 _E 3 l.2 o hh6
       .obtain hh7|hh7:=lt_or_ge (ρ/2) 1
        .obtain b|b|b:=b
         .exact _c0 _E 1 p.1 b
         .exact _c3 _E 4 e g l.1 ad.2 c r f.2 b q.2 k hh6 hh7
         .exact _c3 _E 5 e g l.1 ad.2 c r f.2 b q.2 k hh6 hh7
        .obtain hh8|hh8:=lt_or_ge ((a+y+ρ-2*τ)/2) (-4)
         .obtain hh9|hh9:=lt_or_ge τ 7
          .exact _c3 _E 6 e g ad.1 c r f.2 x f7 k hh7 hh9
          .obtain hh10|hh10:=lt_or_ge (τ/2) 4
           .exact _c3 _E 7 l.2 hh10 hh9
           .obtain b|b|b:=b
            .exact _c0 _E 1 p.1 b
            .exact _c3 _E 8 e g l.1 c r f.2 b q.2 x k hh10
            .exact _c3 _E 9 e g l.1 c r f.2 b q.2 x k hh10
         .exact _c3 _E 10 e g aa.1 ad.1 c r f.2 x f7 k hh7 hh8
      .exact _c3 _E 11 e g c ae o f.2 q.2 x k hh3
   .obtain hh3|hh3:=lt_or_ge ((a+y+ρ-2*τ+t)/4) 0
    .obtain n|n|n|n|n|n|n|n:=n
     .exact _c0 _E 1 p.1 n
     .exact _c3 _E 12 c p.2 n f6.1 f7
     .exact _c3 _E 13 l.1 aa.1 f.2 n hh1 hh2
     .exact _c3 _E 14 l.1 aa.1 f.2 n hh1 hh2
     .exact _c3 _E 15 e g l.1 aa.1 c v f.2 n x f6.1 k hh1 hh2
     .exact _c3 _E 16 e g l.1 aa.1 c v f.2 n x f6.1 k hh1 hh2
     .exact _c3 _E 17 ag.2 af.2 n hh3
     .exact _c3 _E 18 e g l.1 aa.1 c v f.2 af.2 n x f6.1 k hh1 hh2 hh3
    .obtain hh4|hh4:=lt_or_ge ρ 0
     .obtain b|b|b:=b
      .exact _c0 _E 1 p.1 b
      .obtain w|w|w|w:=w
       .exact _c0 _E 1 p.1 w
       .exact _c3 _E 19 e g c v r f.2 w q.2 k hh4
       .exact _c3 _E 20 e g l.1 c v f.2 w q.2 k hh1 hh4
       .exact _c3 _E 21 e g l.1 c v f.2 w q.2 k hh1 hh4
      .exact _c3 _E 22 e g c v r f.2 b q.2 k hh4
     .obtain hh5|hh5:=lt_or_ge a 2
      .exact _c3 _E 23 e g l.1 c v f.2 ag.1 af.1 q.2 f6.2 k hh1 hh3 hh5
      .obtain hh6|hh6:=lt_or_ge (t/2) 1
       .exact _c3 _E 24 ah.2 c p.2 f6.1 hh5 hh6
       .exact _c3 _E 25 e g ah.1 c r f.2 ag.1 af.1 q.2 f6.2 k hh3 hh4 hh6
private lemma uDJW76{j:ℕ}{a H ρ τ y t φ i m:ℤ}(s:Site 1 5 a H ρ τ y t φ i m)(dv:(2:ℤ)∣τ)(af:EarlyInfo68 j a ρ τ y t φ)(aj:2<=j) :
 0<=217832*((8*a+20*ρ-8*τ))+2257344*(H)-255312*(y)-2257169*(τ)+2906816*((ucQ76 2 τ))+56791*(i)+224671*(m)-1003588*((a%2))+3014490:=by
 let _E:List Int:=[τ,a,y,ρ,H,a % 2,i,m,t,ucQ76 2 τ,0,τ / 2,t / 2,0,a / 2,(a + y + ρ - 2 * τ) / 2,(a + y + ρ - 2 * τ + t) / 2,0,(a + y + ρ - 2 * τ + t) / 4];have ha:=s.ha;have ht:=s.ht;have mn:=s.mn;have hn:=s.nn;have al:=s.intt;have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl;have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num[ubQ.uhx,ubQ.ufX] at hp;have ze:=af.floor.firstEven (by omega)
 unfold zz at ze;have te:=af.floor.secondEven aj;have f0:=_bfF0 a ρ τ;have f1:=_bfF1 a y ρ τ;have f2:=_bfF2 a ρ τ;have f3:=_bfF3 a;have l:=_bfF4 a;have f5:=_bfF5 ha;have q:0<=2*t-a-H-y/\0 <=-(2*t-a-H-y):=by clear*-al;omega
 have f7:0<=a:=ha;have f8:0 <= τ:=ht;have g:0<=i:=hn;have f:0<=m:=mn;have p:0 <= τ-2*(τ/2)/\0 <=-(τ-2*(τ/2)):=by clear*-dv;omega
 have n:0<=H+1:=by clear*-mh;omega
 have ak:0<=(8*a+20*ρ-8*τ)+8:=by clear*-d;omega
 have x:=_bfQ20 τ;have v:=_bfQ21 τ;have z:=_bfQ23 τ;have ad:=_bfQ27 τ;have k:0<=y/\0<=1-y:=by clear*-hy;split_ifs at hy <;> omega
 have c:0 <= -τ /\ 0 <=-y\/0 <= τ-1/\0<=y-1:=by clear*-hy;split_ifs at hy <;> omega
 have b:0 <= -τ \/ 0<=(8*a+20*ρ-8*τ)+4*H-4*a+12\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+11\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+15:=by clear*-hp;omega
 have ai:0 <= τ-1\/0<=(8*a+20*ρ-8*τ)-a+11:=by clear*-pol;omega
 have r:0<=(8*a+20*ρ-8*τ)+7\/0<=H-a-1/\0 <= τ-1:=by clear*-d pos;omega
 have ae:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 <=-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=by clear*-ze;omega
 have w:0<=t-2*(t/2)/\0 <=-(t-2*(t/2)):=by clear*-te;omega
 have ag:0<=((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\0<=1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by clear*-;omega
 have av:=_bfZ0 ((a+y+ρ-2*τ+t)/2);have ah:=_bfDiv4 (a+y+ρ-2*τ+t);have aw:=_bfZ0 (4*a+3*y+4*ρ+1);have ax:=_bfZ0 (t+4*τ-y);have ay:=_bfZ0 (t+4*τ-y+(a+y+ρ-2*τ))
 have ac:0 <= -τ \/ 0 <=-t-1\/0<=1-a-ρ-6*τ \/ 0 <=-(4*a+3*y+4*ρ+1)-1\/0 <=-(t+4*τ-y)-1\/0 <=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)+t\/0<=2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t:=by
  clear*-af aj ha;by_cases eq:uiu a ρ τ y t
  .have law:=(af.law eq).parity.2
   simp only[zz,root1] at law;omega
  unfold uiu ufA at eq;omega
 have ab:0 <= -τ \/ 0 <=-t-1\/0<=1-a-ρ-6*τ \/ 0 <=-(4*a+3*y+4*ρ+1)-1\/0 <=-(t+4*τ-y)-1\/0 <=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=((a+y+ρ-2*τ+t)/2)\/0<=2*((a+y+ρ-2*τ+t)/4)-((a+y+ρ-2*τ+t)/2):=by
  clear*-af aj ha;by_cases eq:uiu a ρ τ y t
  .have law:=(af.law eq).shifted aj |>.1
   simp only[zz,root1] at law;omega
  unfold uiu ufA at eq;omega
 have aa:0<=1-τ \/ 0 <= τ-3\/0<=1-t\/0<=t-3\/0<=3-a-y\/0<=a+y-5\/0 <= ρ-1\/0 <= -ρ-1\/0 <=-y-1\/0<=y-2:=by have q0:=af.jet74 aj;clear*-q0;by_contra! e;apply q0 <;> omega
 have az:=_bfQ20 τ;have ao:0 <= τ-2*(τ/2)/\0<=2*(τ/2)-τ:=by clear*-dv;omega
 have ap:=_bfEq0' s.intt;have aq:0 <= τ:=by exact s.ht
 have ar:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=af.floor.firstEven (by omega);unfold zz at xx;clear*-xx;omega
 have au:0<=t-2*(t/2)/\0<=2*(t/2)-t:=by have xx:=af.floor.secondEven aj;clear*-xx;omega
 have am:=_bfQ23 τ;have an:=_bfQ27 τ
 by_contra! bad64
 have e:0 <=-1-(217832*((8*a+20*ρ-8*τ))+2257344*(H)-255312*(y)-2257169*(τ)+2906816*((ucQ76 2 τ))+56791*(i)+224671*(m)-1003588*((a%2))+3014490):=by clear*-bad64;omega
 obtain hh0|hh0:=lt_or_ge t 0
 .exact _c0 _E 4 n k.1 q.1 f7 hh0
 .obtain c|c:=c
  .obtain r|r:=r
   .obtain hh3|hh3:=lt_or_ge ρ 0
    .obtain hh4|hh4:=lt_or_ge a 2
     .exact _c3 _E 26 r f8 hh3 hh4
     .obtain hh5|hh5:=lt_or_ge t 1
      .exact _c3 _E 27 n k.1 q.1 hh4 hh5
      .obtain hh6|hh6:=lt_or_ge (t/2) 1
       .exact _c3 _E 28 w.2 hh5 hh6
       .obtain ai|ai:=ai
        .exact _c0 _E 15 c.1 ai
        .obtain hh8|hh8:=lt_or_ge ((a+y+ρ-2*τ+t)/2) 2
         .exact _c3 _E 29 e f x k.1 c.1 r w.1 ag.2 l.2 q.2 g hh6 hh8
         .obtain hh9|hh9:=lt_or_ge ((a+y+ρ-2*τ+t)/4) 1
          .exact _c3 _E 30 ah.2 hh8 hh9
          .obtain hh10|hh10:=lt_or_ge (a/2) 2
           .exact _c3 _E 31 e f x c.1 c.2 r f3.1 w.1 l.2 q.2 g hh10 hh6
           .obtain hh11|hh11:=lt_or_ge a 5
            .exact _c4 _E 0 e f x c.1 c.2 r f3.2 w.1 q.2 g hh10 hh11 hh6
            .obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ)/2) 2
             .exact _c4 _E 1 k.1 c.1 r ae.2 hh11 hh12
             .obtain hh13|hh13:=lt_or_ge ρ (-2)
              .obtain hh14|hh14:=lt_or_ge (a/2) 4
               .obtain hh15|hh15:=lt_or_ge (t/2) 2
                .exact _c4 _E 2 n ae.1 w.2 q.1 f8 hh12 hh13 hh15
                .exact _c4 _E 3 e f x c.2 f3.1 ae.1 w.1 l.2 q.2 f8 g hh12 hh14 hh15
               .obtain hh15|hh15:=lt_or_ge t 4
                .exact _c4 _E 4 n k.1 f3.2 l.1 q.1 hh14 hh15
                .obtain hh16|hh16:=lt_or_ge ((a+y+ρ-2*τ+t)/4) 2
                 .exact _c4 _E 5 e f x k.1 c.1 r f3.2 ag.2 ah.2 q.2 g hh14 hh15 hh16
                 .obtain hh17|hh17:=lt_or_ge (2*a+5*ρ-2*τ) 0
                  .exact _c4 _E 6 e f x c.1 c.2 ai f3.2 q.2 g hh14 hh15 hh17
                  .obtain hh18|hh18:=lt_or_ge (t/2) 3
                   .obtain hh19|hh19:=lt_or_ge ρ (-3)
                    .exact _c4 _E 7 n k.1 r w.2 q.1 f8 hh18 hh19
                    .exact _c4 _E 8 e f n x c.1 c.2 f3.2 l.1 g hh14 hh19
                   .exact _c4 _E 9 e f n x c.1 c.2 ai w.1 l.2 q.2 g hh18
              .exact _c4 _E 10 e f n x c.1 c.2 ae.1 l.2 g hh12 hh13
    .exact _c4 _E 11 e f n x c.1 c.2 f5 f7 g hh3
   .exact _c0 _E 15 c.1 r.2
  .obtain r|r:=r
   .obtain hh3|hh3:=lt_or_ge (τ/2) 1
    .exact _c2 _E 28 p.2 c.1 hh3
    .obtain hh4|hh4:=lt_or_ge ρ 1
     .obtain b|b|b|b:=b
      .exact _c0 _E 1 c.1 b
      .obtain hh6|hh6:=lt_or_ge (t/2) 1
       .exact _c4 _E 12 p.1 n c.2 r w.2 q.1 hh3 hh4 hh6
       .obtain hh7|hh7:=lt_or_ge (2*a+5*ρ-2*τ) (-1)
        .exact _c0 _E 27 r hh7
        .obtain hh8|hh8:=lt_or_ge a 2
         .exact _c4 _E 13 p.1 r hh3 hh4 hh8
         .obtain hh9|hh9:=lt_or_ge (a/2) 1
          .exact _c4 _E 14 f3.1 l.2 hh8 hh9
          .obtain hh10|hh10:=lt_or_ge (2*a+5*ρ-2*τ) 0
           .obtain hh11|hh11:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
            .obtain hh12|hh12:=lt_or_ge τ 3
             .exact _c4 _E 15 c.2 r ae.2 hh11 hh12 hh8
             .obtain hh13|hh13:=lt_or_ge (τ/2) 2
              .exact _c4 _E 16 p.2 hh12 hh13
              .exact _c4 _E 17 e f p.1 v c.2 b ae.2 l.2 g hh11 hh13 hh4
            .exact _c4 _E 18 e f p.1 x k.2 b ae.1 l.2 g hh10 hh11 hh3
           .obtain aa|aa|aa|aa|aa|aa|aa|aa|aa|aa:=aa
            .exact _c4 _E 19 p.1 aa hh3
            .obtain hh12|hh12:=lt_or_ge (τ/2) 2
             .exact _c4 _E 20 p.2 aa hh12
             .obtain z|z|z:=z
              .exact _c3 _E 2 p.1 z hh12
              .exact _c4 _E 21 e f n v z k.2 b l.2 g hh4
              .exact _c4 _E 22 e f p.1 n z k.2 r l.2 g hh12
            .exact _c4 _E 23 w.1 aa hh6
            .obtain hh12|hh12:=lt_or_ge (t/2) 2
             .exact _c4 _E 24 w.2 aa hh12
             .exact _c4 _E 25 e f n x v k.2 b w.1 l.2 q.2 g hh12
            .exact _c4 _E 26 e f x v c.2 f3.2 w.1 q.2 g aa hh10 hh6 hh9
            .obtain hh12|hh12:=lt_or_ge (a/2) 2
             .exact _c4 _E 27 k.2 f3.1 l.2 aa hh12
             .obtain hh13|hh13:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
              .obtain hh14|hh14:=lt_or_ge (t+4*τ-y) 11
               .exact _c4 _E 28 c.2 b f3.2 ae.2 l.1 q.1 hh12 hh13 hh14
               .obtain hh15|hh15:=lt_or_ge H 1
                .obtain hh16|hh16:=lt_or_ge t 3
                 .obtain hh17|hh17:=lt_or_ge τ 3
                  .exact _c4 _E 29 c.2 b f3.2 ae.2 l.1 hh12 hh13 hh15 hh17
                  .obtain hh18|hh18:=lt_or_ge (τ/2) 2
                   .exact _c4 _E 16 p.2 hh17 hh18
                   .exact _c4 _E 30 p.1 c.2 b q.1 hh16 hh18 hh4
                 .obtain hh17|hh17:=lt_or_ge ρ 0
                  .exact _c4 _E 31 c.2 b ae.2 hh13 hh15 hh17
                  .obtain z|z|z:=z
                   .exact _c5 _E 0 e f n v z k.2 l.2 q.2 g hh16 hh17
                   .exact _c4 _E 21 e f n v z k.2 b l.2 g hh4
                   .exact _c5 _E 1 e f n z k.2 r f3.2 l.2 g hh12 hh17
                .exact _c5 _E 2 e f x v k.2 b f3.2 l.2 g hh12 hh15
              .obtain hh14|hh14:=lt_or_ge t 3
               .exact _c5 _E 3 e f p.1 n x k.2 ae.1 l.2 q.1 g hh13 hh14 hh3
               .obtain hh15|hh15:=lt_or_ge (t/2) 2
                .exact _c5 _E 4 w.2 hh14 hh15
                .exact _c4 _E 25 e f n x v k.2 b w.1 l.2 q.2 g hh15
            .exact _c5 _E 5 aa hh4
            .obtain hh12|hh12:=lt_or_ge t 4
             .exact _c5 _E 6 p.1 c.2 b q.1 aa hh12 hh3
             .exact _c5 _E 7 e f n x v k.2 b l.2 q.2 g hh12
            .exact _c5 _E 8 k.1 aa
            .exact _c5 _E 9 k.2 aa
      .obtain hh6|hh6:=lt_or_ge t 3
       .exact _c5 _E 10 p.1 n c.2 b q.1 hh3 hh4 hh6
       .exact _c5 _E 11 e f p.1 n x k.2 b l.2 q.2 g hh3 hh6
      .exact _c5 _E 12 e f p.1 n x k.2 b l.2 g hh3 hh4
     .obtain hh5|hh5:=lt_or_ge ((a+y+ρ-2*τ+t)/4) 0
      .obtain ab|ab|ab|ab|ab|ab|ab|ab:=ab
       .exact _c0 _E 1 c.1 ab
       .exact _c5 _E 13 ab hh0
       .exact _c5 _E 14 p.1 ab f7 hh3 hh4
       .exact _c5 _E 15 c.2 ab f7 hh4
       .exact _c5 _E 16 p.1 k.2 ab hh0 hh3
       .exact _c5 _E 17 p.1 ab f7 hh0 hh3 hh4
       .exact _c5 _E 18 ah.2 ab hh5
       .obtain ac|ac|ac|ac|ac|ac|ac|ac:=ac
        .exact _c0 _E 1 c.1 ac
        .exact _c5 _E 13 ac hh0
        .exact _c5 _E 19 c.1 ac f7 hh4
        .exact _c5 _E 15 c.2 ac f7 hh4
        .exact _c5 _E 20 c.1 ag.2 ac ab f7 hh0 hh4 hh5
        .exact _c5 _E 21 c.1 ac f7 hh0 hh4
        .exact _c5 _E 22 ag.2 ac ab hh5
        .obtain hh8|hh8:=lt_or_ge (τ/2) 2
         .exact _c5 _E 23 p.2 c.2 ac ab f7 hh0 hh4 hh5 hh8
         .obtain z|z|z:=z
          .exact _c3 _E 2 p.1 z hh8
          .obtain hh10|hh10:=lt_or_ge (τ/2) 3
           .exact _c3 _E 3 p.2 z hh10
           .obtain hh11|hh11:=lt_or_ge ((a+y+ρ-2*τ)/2) (-4)
            .obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ+t)/4) (-2)
             .obtain ad|ad|ad:=ad
              .exact _c5 _E 24 ad c.2 r ac ab f7 hh0 hh12
              .obtain hh14|hh14:=lt_or_ge (τ/2) 5
               .exact _c5 _E 25 p.2 ad hh14
               .obtain hh15|hh15:=lt_or_ge ρ 4
                .obtain b|b|b|b:=b
                 .exact _c0 _E 1 c.1 b
                 .exact _c5 _E 26 e f p.1 n v k.2 b l.2 g hh14 hh15
                 .exact _c5 _E 27 e f p.1 n v k.2 b l.2 g hh14 hh15
                 .exact _c5 _E 28 e f p.1 n v k.2 b l.2 g hh14 hh15
                .obtain b|b|b|b:=b
                 .exact _c0 _E 1 c.1 b
                 .exact _c5 _E 29 e f n v k.2 b r f5 g hh15
                 .exact _c5 _E 30 e f n v k.2 b r f5 g hh15
                 .exact _c5 _E 31 e f n v k.2 b r f5 g hh15
              .exact _c6 _E 0 e f p.1 n ad k.2 r l.2 g hh10
             .obtain ad|ad|ad:=ad
              .exact _c6 _E 1 e f v ad c.2 r ae.2 ag.1 ah.1 l.2 q.2 g hh11 hh12
              .obtain b|b|b|b:=b
               .exact _c0 _E 1 c.1 b
               .exact _c6 _E 2 e f n v ad k.2 b ag.1 ah.1 l.2 q.2 g hh12
               .exact _c6 _E 3 e f n v ad k.2 b l.2 f7 g
               .exact _c6 _E 4 e f n v ad k.2 b ag.1 ah.1 l.2 q.2 g hh12
              .exact _c6 _E 0 e f p.1 n ad k.2 r l.2 g hh10
            .obtain hh12|hh12:=lt_or_ge t 1
             .exact _c6 _E 5 e f p.1 n v k.2 ae.1 l.2 q.1 g hh10 hh11 hh12
             .obtain hh13|hh13:=lt_or_ge (t/2) 1
              .exact _c3 _E 28 w.2 hh12 hh13
              .obtain b|b|b|b:=b
               .exact _c0 _E 1 c.1 b
               .obtain hh15|hh15:=lt_or_ge ((a+y+ρ-2*τ)/2) (-3)
                .exact _c6 _E 6 e f n v k.2 b ae.2 w.1 l.2 q.2 g hh13 hh15
                .obtain hh16|hh16:=lt_or_ge (a/2) 2
                 .exact _c6 _E 7 e f p.1 n v k.2 f3.1 ae.1 l.2 g hh10 hh15 hh16
                 .exact _c6 _E 8 e f p.1 n v k.2 b f3.2 g hh10 hh16 hh4
               .exact _c6 _E 9 e f p.1 n v k.2 b w.1 l.2 q.2 g hh10 hh13
               .exact _c6 _E 10 e f p.1 n v k.2 b w.1 l.2 q.2 g hh10 hh13
          .exact _c6 _E 11 e f n z k.2 r l.2 f5 g hh4
      .obtain hh6|hh6:=lt_or_ge t 1
       .exact _c6 _E 12 e f p.1 n x k.2 ag.1 ah.1 l.2 q.1 g hh3 hh5 hh6
       .obtain hh7|hh7:=lt_or_ge (t/2) 1
        .exact _c3 _E 28 w.2 hh6 hh7
        .exact _c6 _E 13 e f n v k.2 w.1 ag.1 ah.1 l.2 q.2 g hh4 hh5 hh7
   .obtain hh3|hh3:=lt_or_ge (t/2) 1
    .exact _c6 _E 14 c.2 r.1 w.2 q.1 f7 hh3
    .exact _c6 _E 15 e f ak x v k.2 r.1 w.1 l.2 q.2 g hh3
private lemma uDJX76{j:ℕ}{a H ρ τ y t φ i m:ℤ}(s:Site 2 5 a H ρ τ y t φ i m)(dv:(2:ℤ)∣τ)(ab:EarlyInfo68 j a ρ τ y t φ)(ac:2<=j) :
 0<=217832*((8*a+20*ρ-8*τ))+2257344*(H)-255312*(y)-2257169*(τ)+2906816*((ucQ76 2 τ))+56791*(i)+224671*(m)-1003588*((a%2))-283376*(if (1:ℤ)<=a then (1:ℤ) else 0)+0:=by
 let _E:List Int:=[τ,a,y,ρ,H,a % 2,0,0,t,0,0,τ / 2,t / 2,0,a / 2];have ha:=s.ha;have mn:=s.mn;have hn:=s.nn;have ae:=s.intt;have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl;have hp:=s.umi;have te:=ab.floor.secondEven ac;have f0:=_bfF0 a ρ τ;have f2:=_bfF2 a ρ τ;have f3:=_bfF3 a;have q:=_bfF4 a;have f5:=_bfF5 ha;have l:0<=2*t-a-H-y/\0 <=-(2*t-a-H-y):=by clear*-ae;omega
 have f7:0<=a:=ha;have g:0<=i:=hn;have f:0<=m:=mn;have h:0<=H:=by clear*-mh;omega
 have x:0<=(8*a+20*ρ-8*τ):=by clear*-d;omega
 have v:=_bfQ20 τ;have z:=_bfQ21 τ;have n:=_bfQ23 τ;have k:0<=y/\0<=1-y:=by clear*-hy;split_ifs at hy <;> omega
 have b:0 <= -τ /\ 0 <=-y\/0 <= τ-1/\0<=y-1:=by clear*-hy;split_ifs at hy <;> omega
 have c:0 <= -τ \/ 0<=(8*a+20*ρ-8*τ)+4*H-4*a+(-4)\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+3\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+5:=by clear*-hp;omega
 have aa:0 <= τ-1\/0<=(8*a+20*ρ-8*τ)-a+0:=by clear*-pol;omega
 have p:0 <=-a/\0 <=-(if (1:ℤ)<=a then (1:ℤ) else 0)\/0<=a-1/\0<=(if (1:ℤ)<=a then (1:ℤ) else 0)-1/\0<=1-(if (1:ℤ)<=a then (1:ℤ) else 0):=by split_ifs <;> omega
 have o:0<=1-(if (1:ℤ)<=a then (1:ℤ) else 0):=by split_ifs <;> omega
 have w:0<=t-2*(t/2)/\0 <=-(t-2*(t/2)):=by clear*-te;omega
 have ak:0<=1-τ \/ 0 <= τ-3\/0<=1-t\/0<=t-3\/0<=3-a-y\/0<=a+y-5\/0 <= ρ-1\/0 <= -ρ-1\/0 <=-y-1\/0<=y-2:=by have q0:=ab.jet74 ac;clear*-q0;by_contra! e;apply q0 <;> omega
 have al:=_bfQ20 τ;have r:0 <= τ-2*(τ/2)/\0<=2*(τ/2)-τ:=by clear*-dv;omega
 have ah:=_bfEq0' s.intt;have ai:0 <= τ:=by exact s.ht
 have ad:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=ab.floor.firstEven (by omega);unfold zz at xx;clear*-xx;omega
 have aj:0<=t-2*(t/2)/\0<=2*(t/2)-t:=by have xx:=ab.floor.secondEven ac;clear*-xx;omega
 have af:=_bfQ23 τ;have ag:=_bfQ27 τ
 by_contra! bad64
 have e:0 <=-1-(217832*((8*a+20*ρ-8*τ))+2257344*(H)-255312*(y)-2257169*(τ)+2906816*((ucQ76 2 τ))+56791*(i)+224671*(m)-1003588*((a%2))-283376*(if (1:ℤ)<=a then (1:ℤ) else 0)+0):=by clear*-bad64;omega
 obtain p|p:=p
 .obtain b|b:=b
  .linarith only[e,f,h,x,v,b,p,f5,g]
  .obtain c|c|c|c:=c
   .exact _c0 _E 1 b.1 c
   .obtain hh3|hh3:=lt_or_ge (τ/2) 1
    .exact _c6 _E 16 r.2 b.1 hh3
    .obtain hh4|hh4:=lt_or_ge (t/2) 1
     .exact _c6 _E 17 h b.2 w.2 l.1 f7 hh4
     .linarith only[e,f,x,v,z,k,p,w,f5,l,g,hh4]
   .linarith only[e,f,h,v,k,b,c,p,f5,g]
   .linarith only[e,f,h,v,k,b,c,p,q,f7,g]
 .obtain b|b:=b
  .obtain hh2|hh2:=lt_or_ge t 1
   .linarith only[h,k,p,l,hh2]
   .obtain aa|aa:=aa
    .exact _c0 _E 15 b.1 aa
    .obtain hh4|hh4:=lt_or_ge (t/2) 1
     .exact _c3 _E 28 w.2 hh2 hh4
     .obtain hh5|hh5:=lt_or_ge (a+y+ρ-2*τ) 3
      .linarith only[e,f,v,k,b,aa,o,w,q,l,g,hh4,hh5]
      .obtain hh6|hh6:=lt_or_ge ((a+y+ρ-2*τ)/2) 2
       .linarith only[e,f,ad,x,v,k,b,o,w,q,l,g,hh4,hh6]
       .linarith only[e,f,ad,h,v,b,aa,o,q,g,hh6]
  .obtain c|c|c|c:=c
   .exact _c0 _E 1 b.1 c
   .obtain hh3|hh3:=lt_or_ge (τ/2) 1
    .exact _c6 _E 16 r.2 b.1 hh3
    .obtain hh4|hh4:=lt_or_ge (a/2) 1
     .obtain hh5|hh5:=lt_or_ge (t/2) 1
      .linarith only[h,b,p,w,l,hh5]
      .obtain hh6|hh6:=lt_or_ge ρ 1
       .linarith only[e,f,x,v,k,o,f3,w,q,l,g,hh4,hh5,hh6]
       .obtain hh7|hh7:=lt_or_ge (τ/2) 2
        .linarith only[e,f,r,h,z,k,o,w,q,l,g,hh5,hh6,hh7]
        .obtain n|n|n:=n
         .exact _c3 _E 2 r.1 n hh7
         .linarith only[e,f,x,z,n,k,o,f3,w,q,l,g,hh4,hh5]
         .linarith only[e,f,h,x,n,k,p,o,q,g,hh6]
     .obtain hh5|hh5:=lt_or_ge t 3
      .obtain hh6|hh6:=lt_or_ge t 2
       .exact _c6 _E 18 h b.2 f3.2 q.1 l.1 hh4 hh6
       .obtain hh7|hh7:=lt_or_ge ρ 1
        .exact _c6 _E 19 r.1 b.2 c l.1 hh3 hh5 hh7
        .obtain n|n|n:=n
         .obtain hh9|hh9:=lt_or_ge (τ/2) 2
          .linarith only[e,f,r,h,z,k,o,f3,l,g,hh4,hh6,hh7,hh9]
          .exact _c3 _E 2 r.1 n hh9
         .obtain hh9|hh9:=lt_or_ge (τ/2) 3
          .exact _c6 _E 20 r.2 n hh9
          .linarith only[e,f,r,h,z,k,c,o,f3,l,g,hh4,hh5,hh9]
         .linarith only[e,f,h,x,n,b,o,f3,l,g,hh4,hh5,hh7]
      .obtain hh6|hh6:=lt_or_ge (t/2) 2
       .exact _c5 _E 4 w.2 hh5 hh6
       .linarith only[e,f,h,v,z,k,c,o,w,q,l,g,hh6]
   .obtain hh3|hh3:=lt_or_ge (τ/2) 1
    .exact _c6 _E 16 r.2 b.1 hh3
    .linarith only[e,f,r,h,v,k,c,p,o,q,g,hh3]
   .linarith only[e,f,h,v,k,b,c,p,o,q,g]
private lemma uDJY76{j:ℕ}{a H ρ τ y t φ i m:ℤ}(s:Site 3 5 a H ρ τ y t φ i m)(dv:(2:ℤ)∣τ)(o:EarlyInfo68 j a ρ τ y t φ)(x:2<=j) :
 0<=217832*((8*a+20*ρ-8*τ))+2257344*(H)-255312*(y)-2257169*(τ)+2906816*((ucQ76 2 τ))+56791*(i)+224671*(m)-1003588*((a%2))-3936928:=by
 let _E:List Int:=[τ,a,y,ρ,H,a % 2,i,m,t,ucQ76 2 τ,0,τ / 2,t / 2,0,0,(a + y + ρ - 2 * τ) / 2];have ha:=s.ha;have ht:=s.ht;have mn:=s.mn;have hn:=s.nn;have ad:=s.intt;have mh:=s.mid (by decide)
 have r:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl;have te:=o.floor.secondEven x;have f0:=_bfF0 a ρ τ;have k:=_bfF4 a;have f5:=_bfF5 ha;have l:0<=2*t-a-H-y/\0 <=-(2*t-a-H-y):=by clear*-ad;omega
 have f8:0 <= τ:=ht;have n:0<=i:=hn;have g:0<=m:=mn;have w:0 <= τ-2*(τ/2)/\0 <=-(τ-2*(τ/2)):=by clear*-dv;omega
 have z:0<=H:=by clear*-mh;omega
 have p:0<=(8*a+20*ρ-8*τ)-16:=by clear*-d;omega
 have aa:=_bfQ20 τ;have ab:=_bfQ21 τ;have h:0<=y/\0<=1-y:=by clear*-r;split_ifs at r <;> omega
 have f:0 <= -τ /\ 0 <=-y\/0 <= τ-1/\0<=y-1:=by clear*-r;split_ifs at r <;> omega
 have c:0<=a-1/\0 <=-(a-1):=by clear*-sim;omega
 have q:0<=t-2*(t/2)/\0 <=-(t-2*(t/2)):=by clear*-te;omega
 have aj:0<=1-τ \/ 0 <= τ-3\/0<=1-t\/0<=t-3\/0<=3-a-y\/0<=a+y-5\/0 <= ρ-1\/0 <= -ρ-1\/0 <=-y-1\/0<=y-2:=by have q0:=o.jet74 x;clear*-q0;by_contra! e;apply q0 <;> omega
 have ak:=_bfQ20 τ;have af:0 <= τ-2*(τ/2)/\0<=2*(τ/2)-τ:=by clear*-dv;omega
 have ag:=_bfEq0' s.intt;have ah:0 <= τ:=by exact s.ht
 have ac:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have v:=o.floor.firstEven (by omega);unfold zz at v;clear*-v;omega
 have ai:0<=t-2*(t/2)/\0<=2*(t/2)-t:=by have v:=o.floor.secondEven x;clear*-v;omega
 have b:=_bfQ23 τ;have ae:=_bfQ27 τ
 by_contra! bad64
 have e:0 <=-1-(217832*((8*a+20*ρ-8*τ))+2257344*(H)-255312*(y)-2257169*(τ)+2906816*((ucQ76 2 τ))+56791*(i)+224671*(m)-1003588*((a%2))-3936928):=by clear*-bad64;omega
 obtain hh0|hh0:=lt_or_ge t 1
 .exact _c6 _E 21 z h.1 c.1 l.1 hh0
 .obtain f|f:=f
  .exact _c6 _E 22 e g p aa f.1 f.2 c.2 k.2 l.2 n hh0
  .obtain hh2|hh2:=lt_or_ge (τ/2) 1
   .exact _c2 _E 28 w.2 f.1 hh2
   .obtain hh3|hh3:=lt_or_ge (t/2) 1
    .exact _c3 _E 28 q.2 hh0 hh3
    .obtain hh4|hh4:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
     .obtain hh5|hh5:=lt_or_ge ρ 2
      .exact _c6 _E 23 w.1 p c.2 hh2 hh5
      .obtain b|b|b:=b
       .exact _c6 _E 24 e g b ab h.2 c.2 q.1 k.2 l.2 n hh3 hh5
       .exact _c6 _E 25 e g b p ab h.2 c.2 q.1 k.2 l.2 n hh3
       .exact _c6 _E 26 e g b z p h.2 c.1 k.2 n hh5
     .exact _c6 _E 27 e g w.1 ac.1 aa h.2 c.2 q.1 k.2 l.2 n hh2 hh3 hh4
private lemma uDJZ76{j:ℕ}{a H ρ τ y t φ i m:ℤ}(s:Site 4 5 a H ρ τ y t φ i m)(dv:(2:ℤ)∣τ)(ad:EarlyInfo68 j a ρ τ y t φ)(af:2<=j) :
 0<=217832*((8*a+20*ρ-8*τ))+2257344*(H)-255312*(y)-2257169*(τ)+2906816*((ucQ76 2 τ))+56791*(i)+224671*(m)-1003588*((a%2))+0:=by
 let _E:List Int:=[τ,a,y,ρ,H,a % 2,i,m,t,ucQ76 2 τ,0,τ / 2,t / 2,0,a / 2,(a + y + ρ - 2 * τ) / 2,(a + y + ρ - 2 * τ + t) / 2,ρ / 2,(a + y + ρ - 2 * τ + t) / 4];have ha:=s.ha;have ht:=s.ht;have mn:=s.mn;have hn:=s.nn;have aj:=s.intt;have mh:=s.mid (by decide)
 have ah:=s.uuO;obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl;obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl;have ze:=ad.floor.firstEven (by omega)
 unfold zz at ze;have te:=ad.floor.secondEven af;have f0:=_bfF0 a ρ τ;have f1:=_bfF1 a y ρ τ;have f2:=_bfF2 a ρ τ;have f3:=_bfF3 a;have l:=_bfF4 a;have f5:=_bfF5 ha;have h:0<=2*t-a-H-y/\0 <=-(2*t-a-H-y):=by clear*-aj;omega
 have f7:0<=a:=ha;have f8:0 <= τ:=ht;have e:0<=i:=hn;have c:0<=m:=mn;have q:0 <= τ-2*(τ/2)/\0 <=-(τ-2*(τ/2)):=by clear*-dv;omega
 have ag:=_bfDiv2 ρ;have f:0<=H:=by clear*-mh;omega
 have w:0<=(8*a+20*ρ-8*τ):=by clear*-d;omega
 have o:=_bfQ20 τ;have p:=_bfQ21 τ;have k:=_bfQ23 τ;have ab:=_bfQ27 τ;have r:0<=y/\0<=1-y:=by clear*-yl yh;omega
 have ac:0 <= -τ \/ 0 <=-y:=by clear*-yu;omega
 have v:0<=(8*a+20*ρ-8*τ)-a+3*y\/0<=(8*a+20*ρ-8*τ)-4*a+4*H:=by clear*-pol;omega
 have x:0 <= -τ \/ 0<=(8*a+20*ρ-8*τ)-1\/0 <=-(a%2)\/0 <= -ρ-2/\0<=3*a-8*τ:=by clear*-pos d;omega
 have z:0<=(8*a+20*ρ-8*τ)+4*H-4*a-4*y\/0<=(8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H\/0<=(8*a+20*ρ-8*τ)+5*y-3*a-32*τ:=by clear*-ah;omega
 have aa:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 <=-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=by clear*-ze;omega
 have n:0<=t-2*(t/2)/\0 <=-(t-2*(t/2)):=by clear*-te;omega
 have ae:0<=((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\0<=1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by clear*-;omega
 have ar:0<=((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)/\0 <=-(((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)):=by clear*-;omega
 have ai:0<=(((a+y+ρ-2*τ+t)/2))-2*((a+y+ρ-2*τ+t)/4)/\0<=1-(((a+y+ρ-2*τ+t)/2))+2*((a+y+ρ-2*τ+t)/4):=by clear*-;omega
 have au:=_bfZ0 (4*a+3*y+4*ρ+1);have av:=_bfZ0 (t+4*τ-y);have aw:0<=(t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))/\0 <=-((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=by clear*-;omega
 have ax:0 <= -τ \/ 0 <=-t-1\/0<=1-a-ρ-6*τ \/ 0 <=-(4*a+3*y+4*ρ+1)-1\/0 <=-(t+4*τ-y)-1\/0 <=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)+t\/0<=2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t:=by
  clear*-ad af ha;by_cases eq:uiu a ρ τ y t
  .have law:=(ad.law eq).parity.2
   simp only[zz,root1] at law;omega
  unfold uiu ufA at eq;omega
 have ay:0 <= -τ \/ 0 <=-t-1\/0<=1-a-ρ-6*τ \/ 0 <=-(4*a+3*y+4*ρ+1)-1\/0 <=-(t+4*τ-y)-1\/0 <=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=((a+y+ρ-2*τ+t)/2)\/0<=2*((a+y+ρ-2*τ+t)/4)-((a+y+ρ-2*τ+t)/2):=by
  clear*-ad af ha;by_cases eq:uiu a ρ τ y t
  .have law:=(ad.law eq).shifted af |>.1
   simp only[zz,root1] at law;omega
  unfold uiu ufA at eq;omega
 have g:0<=1-τ \/ 0 <= τ-3\/0<=1-t\/0<=t-3\/0<=3-a-y\/0<=a+y-5\/0 <= ρ-1\/0 <= -ρ-1\/0 <=-y-1\/0<=y-2:=by have q0:=ad.jet74 af;clear*-q0;by_contra! b;apply q0 <;> omega
 have az:=_bfQ20 τ;have am:0 <= τ-2*(τ/2)/\0<=2*(τ/2)-τ:=by clear*-dv;omega
 have an:=_bfEq0' s.intt;have ao:0 <= τ:=by exact s.ht
 have ap:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=ad.floor.firstEven (by omega);unfold zz at xx;clear*-xx;omega
 have aq:0<=t-2*(t/2)/\0<=2*(t/2)-t:=by have xx:=ad.floor.secondEven af;clear*-xx;omega
 have ak:=_bfQ23 τ;have al:=_bfQ27 τ
 by_contra! bad64
 have b:0 <=-1-(217832*((8*a+20*ρ-8*τ))+2257344*(H)-255312*(y)-2257169*(τ)+2906816*((ucQ76 2 τ))+56791*(i)+224671*(m)-1003588*((a%2))+0):=by clear*-bad64;omega
 obtain hh0|hh0:=lt_or_ge y 1
 .obtain v|v:=v
  .obtain hh2|hh2:=lt_or_ge a 1
   .obtain hh3|hh3:=lt_or_ge (t+4*τ-y) 1
    .exact _c6 _E 28 b c f w o f5 h.1 e hh0 hh2 hh3
    .obtain hh4|hh4:=lt_or_ge (a+y+ρ-2*τ) 0
     .obtain hh5|hh5:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
      .obtain hh6|hh6:=lt_or_ge ρ 1
       .exact _c6 _E 29 b c f w o f5 e hh0 hh2 hh6
       .obtain hh7|hh7:=lt_or_ge τ 2
        .exact _c6 _E 30 b c f o f5 f7 e hh0 hh6 hh7
        .obtain hh8|hh8:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
         .obtain hh9|hh9:=lt_or_ge τ 3
          .exact _c6 _E 31 r.1 aa.2 f7 hh6 hh8 hh9
          .obtain hh10|hh10:=lt_or_ge (τ/2) 2
           .exact _c7 _E 0 q.2 hh10 hh9
           .obtain k|k|k:=k
            .exact _c3 _E 2 q.1 k hh10
            .obtain hh12|hh12:=lt_or_ge (τ/2) 3
             .exact _c3 _E 3 q.2 k hh12
             .obtain hh13|hh13:=lt_or_ge ρ 3
              .exact _c7 _E 1 q.1 w hh12 hh13 hh2
              .obtain hh14|hh14:=lt_or_ge (t+4*τ-y) 27
               .exact _c7 _E 2 b c f p f5 h.1 f7 e hh0 hh13 hh14
               .obtain hh15|hh15:=lt_or_ge (2*a+5*ρ-2*τ) 2
                .obtain hh16|hh16:=lt_or_ge (τ/2) 4
                 .exact _c7 _E 3 b c q.2 f p f5 f7 e hh0 hh13 hh16
                 .obtain ab|ab|ab:=ab
                  .exact _c7 _E 4 q.1 ab hh16
                  .exact _c7 _E 5 b c f w p ab f5 e hh0 hh2
                  .exact _c7 _E 6 b c q.1 f w ab l.2 e hh0 hh16
                .exact _c7 _E 7 b c f p f5 h.2 e hh0 hh14 hh15 hh2
            .exact _c7 _E 8 b c q.1 f w k l.2 e hh0 hh10
         .exact _c7 _E 9 b c f o aa.1 f5 e hh0 hh2 hh7 hh8
      .exact _c7 _E 10 b c f w o aa.1 f5 e hh0 hh2 hh5
     .exact _c7 _E 11 b c f o f5 h.2 e hh0 hh2 hh3 hh4
   .obtain hh3|hh3:=lt_or_ge t 1
    .exact _c2 _E 3 f r.1 h.1 hh2 hh3
    .obtain hh4|hh4:=lt_or_ge (t/2) 1
     .exact _c3 _E 28 n.2 hh3 hh4
     .obtain hh5|hh5:=lt_or_ge (2*a+5*ρ-2*τ) 1
      .exact _c7 _E 12 b c o p v n.1 l.2 h.2 e hh0 hh4 hh5
      .obtain z|z|z:=z
       .obtain g|g|g|g|g|g|g|g|g|g:=g
        .exact _c7 _E 13 b c f o z n.1 l.2 h.2 e g hh0 hh4
        .obtain hh8|hh8:=lt_or_ge (τ/2) 2
         .exact _c4 _E 20 q.2 g hh8
         .obtain k|k|k:=k
          .exact _c3 _E 2 q.1 k hh8
          .obtain hh10|hh10:=lt_or_ge (τ/2) 3
           .exact _c3 _E 3 q.2 k hh10
           .exact _c7 _E 14 b c q.1 f p z n.1 l.2 h.2 e hh0 hh10 hh4
          .exact _c7 _E 8 b c q.1 f w k l.2 e hh0 hh8
        .exact _c4 _E 23 n.1 g hh4
        .obtain hh8|hh8:=lt_or_ge (t/2) 2
         .exact _c4 _E 24 n.2 g hh8
         .exact _c7 _E 15 b c f o p z n.1 l.2 h.2 e hh0 hh8
        .obtain hh8|hh8:=lt_or_ge t 3
         .obtain hh9|hh9:=lt_or_ge (a/2) 1
          .exact _c7 _E 16 b c w o p f3.1 n.1 l.2 h.2 e hh0 hh4 hh9
          .obtain hh10|hh10:=lt_or_ge (a+y+ρ-2*τ) (-1)
           .obtain hh11|hh11:=lt_or_ge a 3
            .first | exact _c7 _E 17 b c w o p f3.2 n.1 h.2 e hh0 hh11 hh4 hh9 | (unfold ucQ76 ucQ at bad64;split_ifs at bad64 <;> omega)
            .obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ+t)/2) 0
             .obtain k|k|k:=k
              .exact _c7 _E 18 k r.1 v n.1 ae.2 hh11 hh12 hh4
              .exact _c7 _E 19 b c p k z n.1 l.2 h.2 e g hh0 hh4
              .exact _c7 _E 20 b c f w k n.1 ae.2 l.2 h.2 e hh0 hh12 hh4
             .obtain hh13|hh13:=lt_or_ge (t+4*τ-y) 13
              .exact _c7 _E 21 r.1 z h.1 hh10 hh11 hh13
              .obtain hh14|hh14:=lt_or_ge ρ 1
               .exact _c7 _E 22 r.1 z h.1 hh10 hh11 hh14 hh8
               .exact _c7 _E 23 b c f p n.1 ae.1 l.2 h.2 e hh0 hh12 hh14 hh4
           .obtain hh11|hh11:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
            .exact _c7 _E 24 aa.2 hh10 hh11
            .obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ+t)/2) 1
             .exact _c7 _E 25 aa.1 n.1 ae.2 hh11 hh12 hh4
             .obtain hh13|hh13:=lt_or_ge (t+4*τ-y) 8
              .exact _c7 _E 26 b c o z n.1 l.2 h.2 e g hh0 hh13 hh4
              .exact _c7 _E 27 b c o aa.1 n.1 l.2 h.2 e g hh0 hh11 hh13 hh4
         .exact _c7 _E 28 b c o p z l.2 h.2 e g hh0 hh8
        .obtain hh8|hh8:=lt_or_ge (t/2) 2
         .exact _c7 _E 29 f n.2 h.1 g hh8
         .exact _c7 _E 15 b c f o p z n.1 l.2 h.2 e hh0 hh8
        .obtain k|k|k:=k
         .exact _c7 _E 30 b c f p k n.1 l.2 h.2 e g hh0 hh4
         .obtain hh9|hh9:=lt_or_ge (τ/2) 3
          .exact _c3 _E 3 q.2 k hh9
          .exact _c7 _E 31 b c q.1 f p z n.1 l.2 h.2 e hh0 hh4 hh9
         .exact _c8 _E 0 b c f w k l.2 h.2 e g hh0 hh3
        .exact _c8 _E 1 b c f o p r.1 z l.2 e g
        .exact _c5 _E 8 r.1 g
        .exact _c5 _E 9 r.2 g
       .obtain hh7|hh7:=lt_or_ge (a/2) 2
        .exact _c8 _E 2 b c o f3.1 z n.1 l.2 h.2 f8 e hh0 hh4 hh7
        .exact _c8 _E 3 b c f o v f3.2 z l.2 e hh0 hh7
       .exact _c8 _E 4 b c f o z n.1 l.2 h.2 f8 e hh0 hh4
  .obtain hh2|hh2:=lt_or_ge a 1
   .obtain hh3|hh3:=lt_or_ge (t+4*τ-y) 1
    .exact _c6 _E 28 b c f w o f5 h.1 e hh0 hh2 hh3
    .obtain hh4|hh4:=lt_or_ge (a+y+ρ-2*τ) 0
     .obtain hh5|hh5:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
      .obtain hh6|hh6:=lt_or_ge ρ 1
       .exact _c6 _E 29 b c f w o f5 e hh0 hh2 hh6
       .obtain hh7|hh7:=lt_or_ge τ 2
        .exact _c6 _E 30 b c f o f5 f7 e hh0 hh6 hh7
        .obtain hh8|hh8:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
         .obtain hh9|hh9:=lt_or_ge τ 3
          .exact _c6 _E 31 r.1 aa.2 f7 hh6 hh8 hh9
          .obtain hh10|hh10:=lt_or_ge (τ/2) 2
           .exact _c7 _E 0 q.2 hh10 hh9
           .obtain k|k|k:=k
            .exact _c3 _E 2 q.1 k hh10
            .obtain hh12|hh12:=lt_or_ge (τ/2) 3
             .exact _c3 _E 3 q.2 k hh12
             .obtain hh13|hh13:=lt_or_ge ρ 3
              .exact _c7 _E 1 q.1 w hh12 hh13 hh2
              .obtain hh14|hh14:=lt_or_ge (t+4*τ-y) 27
               .exact _c7 _E 2 b c f p f5 h.1 f7 e hh0 hh13 hh14
               .obtain hh15|hh15:=lt_or_ge (2*a+5*ρ-2*τ) 2
                .obtain hh16|hh16:=lt_or_ge (τ/2) 4
                 .exact _c7 _E 3 b c q.2 f p f5 f7 e hh0 hh13 hh16
                 .obtain ab|ab|ab:=ab
                  .exact _c7 _E 4 q.1 ab hh16
                  .exact _c7 _E 5 b c f w p ab f5 e hh0 hh2
                  .exact _c7 _E 6 b c q.1 f w ab l.2 e hh0 hh16
                .exact _c7 _E 7 b c f p f5 h.2 e hh0 hh14 hh15 hh2
            .exact _c7 _E 8 b c q.1 f w k l.2 e hh0 hh10
         .exact _c7 _E 9 b c f o aa.1 f5 e hh0 hh2 hh7 hh8
      .exact _c7 _E 10 b c f w o aa.1 f5 e hh0 hh2 hh5
     .exact _c7 _E 11 b c f o f5 h.2 e hh0 hh2 hh3 hh4
   .obtain hh3|hh3:=lt_or_ge t 1
    .exact _c2 _E 3 f r.1 h.1 hh2 hh3
    .obtain x|x|x|x:=x
     .exact _c8 _E 5 b c f o v x l.2 h.2 e hh0 hh3
     .obtain hh5|hh5:=lt_or_ge (t/2) 1
      .exact _c3 _E 28 n.2 hh3 hh5
      .obtain hh6|hh6:=lt_or_ge a 2
       .exact _c8 _E 6 b c o p x n.1 l.2 h.2 e hh0 hh5 hh6
       .obtain hh7|hh7:=lt_or_ge (a/2) 1
        .exact _c4 _E 14 f3.1 l.2 hh6 hh7
        .obtain hh8|hh8:=lt_or_ge (2*a+5*ρ-2*τ) 1
         .exact _c2 _E 22 x hh8
         .obtain g|g|g|g|g|g|g|g|g|g:=g
          .exact _c8 _E 7 b c f o v n.1 l.2 h.2 e g hh0 hh5
          .obtain hh10|hh10:=lt_or_ge (τ/2) 2
           .exact _c4 _E 20 q.2 g hh10
           .obtain k|k|k:=k
            .exact _c3 _E 2 q.1 k hh10
            .obtain hh12|hh12:=lt_or_ge (τ/2) 3
             .exact _c3 _E 3 q.2 k hh12
             .exact _c8 _E 8 b c q.1 f p v n.1 l.2 h.2 e hh0 hh12 hh5
            .exact _c8 _E 9 b c q.1 f k x l.2 e hh0 hh10
          .exact _c4 _E 23 n.1 g hh5
          .obtain hh10|hh10:=lt_or_ge (a/2) 3
           .exact _c8 _E 10 b c o p v f3.1 l.2 h.2 e g hh0 hh10
           .exact _c8 _E 11 b c f o p v f3.2 l.2 e hh0 hh10
          .obtain hh10|hh10:=lt_or_ge (a+y+ρ-2*τ) (-1)
           .obtain hh11|hh11:=lt_or_ge a 3
            .exact _c8 _E 12 b c o p x f3.2 n.1 h.2 e hh0 hh11 hh5 hh7
            .obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ+t)/2) 0
             .obtain k|k|k:=k
              .exact _c8 _E 13 k r.1 x n.1 ae.2 hh11 hh12 hh5
              .exact _c8 _E 14 b c p k v n.1 l.2 h.2 e g hh0 hh5
              .exact _c8 _E 15 b c f k x n.1 ae.2 l.2 h.2 e hh0 hh12 hh5
             .obtain hh13|hh13:=lt_or_ge (t+4*τ-y) 13
              .exact _c8 _E 16 r.1 v h.1 hh10 hh11 hh13
              .obtain hh14|hh14:=lt_or_ge ρ 1
               .exact _c8 _E 17 b c p r.1 v l.2 e hh10 hh11 hh14
               .exact _c7 _E 23 b c f p n.1 ae.1 l.2 h.2 e hh0 hh12 hh14 hh5
           .obtain hh11|hh11:=lt_or_ge (a/2) 2
            .obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
             .exact _c7 _E 24 aa.2 hh10 hh12
             .obtain hh13|hh13:=lt_or_ge ((a+y+ρ-2*τ+t)/2) 1
              .exact _c7 _E 25 aa.1 n.1 ae.2 hh12 hh13 hh5
              .obtain hh14|hh14:=lt_or_ge (t+4*τ-y) 8
               .exact _c8 _E 18 b c o v f3.1 n.1 l.2 h.2 e hh0 hh11 hh14 hh5
               .exact _c8 _E 19 b c o f3.1 aa.1 n.1 l.2 h.2 e hh0 hh11 hh12 hh14 hh5
            .exact _c8 _E 20 r.1 f3.2 l.1 g hh11
          .obtain hh10|hh10:=lt_or_ge t 3
           .exact _c8 _E 21 f h.1 g hh10
           .obtain hh11|hh11:=lt_or_ge (t/2) 2
            .exact _c5 _E 4 n.2 hh10 hh11
            .exact _c8 _E 22 b c f o p v n.1 l.2 h.2 e hh0 hh11
          .obtain k|k|k:=k
           .exact _c8 _E 23 b c f p k f3.2 n.1 h.2 e g hh0 hh5 hh7
           .obtain hh11|hh11:=lt_or_ge (τ/2) 3
            .exact _c3 _E 3 q.2 k hh11
            .exact _c8 _E 8 b c q.1 f p v n.1 l.2 h.2 e hh0 hh11 hh5
           .exact _c8 _E 24 b c f k x f3.2 l.2 e g hh0 hh7
          .exact _c8 _E 25 b c f o p v l.2 e g hh0
          .exact _c5 _E 8 r.1 g
          .exact _c5 _E 9 r.2 g
     .obtain hh5|hh5:=lt_or_ge (a/2) 1
      .exact _c8 _E 26 x f3.1 hh2 hh5
      .obtain hh6|hh6:=lt_or_ge (t/2) 1
       .exact _c3 _E 28 n.2 hh3 hh6
       .obtain g|g|g|g|g|g|g|g|g|g:=g
        .exact _c8 _E 27 b c f o v x n.1 h.2 e g hh0 hh6
        .obtain hh8|hh8:=lt_or_ge (τ/2) 2
         .exact _c4 _E 20 q.2 g hh8
         .exact _c8 _E 28 b c q.1 f p v x n.1 h.2 e hh0 hh6 hh8
        .exact _c4 _E 23 n.1 g hh6
        .exact _c8 _E 29 b c f o p v x h.2 e g hh0
        .obtain hh8|hh8:=lt_or_ge (2*a+5*ρ-2*τ) 1
         .first | exact _c8 _E 30 b c o p v x n.1 h.2 e hh0 hh6 hh8 | (unfold ucQ76 ucQ at bad64;split_ifs at bad64 <;> omega)
         .obtain hh9|hh9:=lt_or_ge a 3
          .first | exact _c8 _E 31 b c w o p x n.1 h.2 e hh0 hh6 hh9 | (unfold ucQ76 ucQ at bad64;split_ifs at bad64 <;> omega)
          .obtain hh10|hh10:=lt_or_ge (a/2) 2
           .exact _c9 _E 0 x f3.1 hh10 hh9
           .exact _c8 _E 20 r.1 f3.2 l.1 g hh10
        .obtain hh8|hh8:=lt_or_ge (a/2) 3
         .exact _c9 _E 1 x f3.1 g hh0 hh8
         .exact _c9 _E 2 b c f o p v x f3.2 e hh0 hh8
        .exact _c9 _E 3 b c f p v x n.1 h.2 e g hh0 hh6
        .exact _c9 _E 4 b c f o p v x e g hh0
        .exact _c5 _E 8 r.1 g
        .exact _c5 _E 9 r.2 g
     .exact _c9 _E 5 b c f o p v x.1 l.2 e hh0
 .obtain hh1|hh1:=lt_or_ge t 1
  .exact _c2 _E 17 f h.1 f7 hh0 hh1
  .obtain ac|ac:=ac
   .obtain hh3|hh3:=lt_or_ge (t/2) 1
    .exact _c3 _E 28 n.2 hh1 hh3
    .obtain z|z|z:=z
     .exact _c9 _E 6 b c f o r.2 ac z n.1 l.2 h.2 e hh3
     .obtain hh5|hh5:=lt_or_ge (a/2) 2
      .obtain hh6|hh6:=lt_or_ge ((a+y+ρ-2*τ+t)/4) 1
       .exact _c9 _E 7 b c w o ac n.1 ae.2 ai.2 l.2 h.2 e hh0 hh3 hh6
       .obtain hh7|hh7:=lt_or_ge (ρ/2) 0
        .obtain hh8|hh8:=lt_or_ge a 3
         .exact _c9 _E 8 ag.2 w f8 hh7 hh8
         .obtain hh9|hh9:=lt_or_ge ((a+y+ρ-2*τ)/2) 2
          .exact _c9 _E 9 w ac aa.2 hh0 hh8 hh9
          .exact _c9 _E 10 b c f o r.2 f3.1 aa.1 l.2 f8 e hh5 hh9
        .exact _c9 _E 11 b c ag.1 f o r.2 ac f5 h.2 e hh1 hh7
      .obtain hh6|hh6:=lt_or_ge t 3
       .exact _c9 _E 12 f f3.2 l.1 h.1 hh0 hh5 hh6
       .obtain hh7|hh7:=lt_or_ge (t/2) 2
        .exact _c5 _E 4 n.2 hh6 hh7
        .obtain hh8|hh8:=lt_or_ge ρ (-2)
         .obtain hh9|hh9:=lt_or_ge (ρ/2) (-1)
          .obtain hh10|hh10:=lt_or_ge (a/2) 4
           .exact _c9 _E 13 w f3.1 l.2 f8 hh10 hh8
           .exact _c9 _E 14 b c f o r.2 f3.2 z l.2 f8 e hh10
          .exact _c9 _E 15 ag.1 hh8 hh9
         .exact _c9 _E 16 b c f o r.2 ac f3.2 n.1 h.2 e hh5 hh7 hh8
     .obtain hh5|hh5:=lt_or_ge (ρ/2) 0
      .obtain hh6|hh6:=lt_or_ge ((a+y+ρ-2*τ)/2) 2
       .exact _c9 _E 17 ag.2 w ac aa.2 hh0 hh5 hh6
       .exact _c9 _E 18 b c f o r.2 z aa.1 l.2 f8 e hh6
      .exact _c9 _E 11 b c ag.1 f o r.2 ac f5 h.2 e hh1 hh5
   .exact _c2 _E 26 ac hh0
lemma uBYg76{j:ℕ}(b:2<=j) :
 uAC676 ⟨217832,2257344,0,-255312,-2257169,2906816,0⟩ rateTwoDeep76 2 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info;have cap:=s.kind
 interval_cases k
 .have v:=uDJV76 s div info b
  norm_num[rateTwoDeep76,Rate.pen,Rate.node,Mix.eval] at v ⊢;linarith only[v]
 .have v:=uDJW76 s div info b
  norm_num[rateTwoDeep76,Rate.pen,Rate.node,Mix.eval] at v ⊢;linarith only[v]
 .have v:=uDJX76 s div info b
  by_cases c:(1:ℤ)<=a <;> norm_num[rateTwoDeep76,Rate.pen,Rate.node,Mix.eval,c] at v ⊢ <;> linarith only[v]
 .have v:=uDJY76 s div info b
  norm_num[rateTwoDeep76,Rate.pen,Rate.node,Mix.eval] at v ⊢;linarith only[v]
 .have v:=uDJZ76 s div info b
  norm_num[rateTwoDeep76,Rate.pen,Rate.node,Mix.eval] at v ⊢;linarith only[v]
def rateTwoJ176:Rate:=⟨6291243,3014490,3936928,1003588,56791,274000,224671⟩
private lemma uDJg76{j:ℕ}{a H ρ τ y t φ i m:ℤ}(s:Site 0 5 a H ρ τ y t φ i m)(dv:(2:ℤ)∣τ)(ab:EarlyInfo68 j a ρ τ y t φ)(ac:j=1) :
 0<=316136*((8*a+20*ρ-8*τ))+1470912*(H)+315511*(y)-1472734*(τ)+5000*((ucQ76 2 τ))+1562000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+6291243:=by
 let _E:List Int:=[τ,a,y,ρ,H,a % 2,i,m,t,ucQ76 2 τ,φ,τ / 2,t / 2];have ha:=s.ha;have ht:=s.ht;have mn:=s.mn;have hn:=s.nn;have ai:=s.intt;have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol⟩:=s.z rfl;have ad:=ab.floor.second ac;have f0:=_bfF0 a ρ τ;have f1:=_bfF1 a y ρ τ;have f2:=_bfF2 a ρ τ;have q:=_bfF4 a;have f5:=_bfF5 ha;have v:0<=2*t-a-H-y/\0 <=-(2*t-a-H-y):=by clear*-ai;omega
 have f7:0<=a:=ha;have f8:0 <= τ:=ht;have p:0<=i:=hn;have l:0<=m:=mn;have ae:0 <= τ-2*(τ/2)/\0 <=-(τ-2*(τ/2)):=by clear*-dv;omega
 have g:0<=H+1:=by clear*-mh;omega
 have w:0<=(8*a+20*ρ-8*τ)+12:=by clear*-d;omega
 have ao:=_bfQ20 τ;have ap:=_bfQ21 τ;have n:0<=y/\0<=1-y:=by clear*-hy;split_ifs at hy <;> omega
 have e:0 <= -τ /\ 0 <=-y\/0 <= τ-1/\0<=y-1:=by clear*-hy;split_ifs at hy <;> omega
 have aa:0 <= τ-1\/0<=(8*a+20*ρ-8*τ)-a+13:=by clear*-pol;omega
 have c:0 <= -τ \/ 0<=(8*a+20*ρ-8*τ)-a\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(16):=by clear*-pol;omega
 have af:0<=(t)-2*(t/2)/\0<=1-(t)+2*(t/2):=by clear*-;omega
 have ag:0 <= φ+t-2*(t/2):=by clear*-ad;omega
 have r:0 <= φ+1:=by clear*-ad;omega
 have aq:=_bfZ0 (3*a+1);have ar:=_bfZ0 (4*a+3*y+4*ρ+1);have au:=_bfZ0 (t+4*τ-y);have av:0<=(t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))/\0 <=-((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=by clear*-;omega
 have b:0 <= -τ \/ 0 <=-t-1\/0<=1-a-ρ-6*τ \/ 0 <=-(4*a+3*y+4*ρ+1)-1\/0 <=-(t+4*τ-y)-1\/0 <=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1)\/0 <= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y)\/0 <= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ))\/0 <= φ+(a+y+ρ-2*τ):=by
  clear*-ab ac ha;by_cases eq:uiu a ρ τ y t
  .have law:=(ab.law eq).second ac
   simp only[zz,root1,fee64,ufA] at law;omega
  unfold uiu ufA at eq;omega
 have o:=_bfQ20 τ;have ak:0 <= τ-2*(τ/2)/\0<=2*(τ/2)-τ:=by clear*-dv;omega
 have al:=_bfEq0' s.intt;have am:0 <= τ:=by exact s.ht
 have an:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=ab.floor.firstEven (by omega);unfold zz at xx;clear*-xx;omega
 have f:0 <= -τ \/ 0<=(8*a+20*ρ-8*τ)+4*H-4*a+16\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+13\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+20:=by
  have ah (h:0<τ):=s.uv5 (by decide) h
  norm_num[ubQ.uhx,ubQ.ufX] at ah;clear*-ah;omega
 have x:=_bfQ23 τ;have aj:=_bfQ27 τ
 by_contra! bad64
 have k:0 <=-1-(316136*((8*a+20*ρ-8*τ))+1470912*(H)+315511*(y)-1472734*(τ)+5000*((ucQ76 2 τ))+1562000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+6291243):=by clear*-bad64;omega
 obtain hh0|hh0:=lt_or_ge (t/2) 0
 .exact _c9 _E 19 g n.1 af.2 v.1 f7 hh0
 .obtain e|e:=e
  .obtain aa|aa:=aa
   .exact _c0 _E 15 e.1 aa
   .obtain hh3|hh3:=lt_or_ge ρ (-1)
    .obtain hh4|hh4:=lt_or_ge t 2
     .exact _c9 _E 20 g w n.1 v.1 f8 hh3 hh4
     .obtain hh5|hh5:=lt_or_ge (t/2) 1
      .exact _c9 _E 21 af.2 hh4 hh5
      .exact _c9 _E 22 k o l g e.1 e.2 aa ag r q.2 v.2 p hh5
    .exact _c9 _E 23 k o l g w e.1 e.2 ag f5 v.2 p hh0 hh3
  .obtain b|b|b|b|b|b|b|b|b|b|b|b:=b
   .exact _c0 _E 1 e.1 b
   .exact _c3 _E 12 g e.2 b v.1 f7
   .exact _c9 _E 24 w e.1 b f7
   .exact _c9 _E 25 w e.1 e.2 b f7
   .exact _c9 _E 26 g n.2 e.1 b v.1 f7
   .exact _c9 _E 27 g w e.1 e.2 b v.1 f7
   .obtain hh3|hh3:=lt_or_ge (τ/2) 1
    .exact _c2 _E 28 ae.2 e.1 hh3
    .obtain c|c|c:=c
     .exact _c0 _E 1 e.1 c
     .obtain f|f|f|f:=f
      .exact _c0 _E 15 f e.1
      .exact _c9 _E 28 k o l f g n.2 c r b q.2 p
      .exact _c9 _E 29 k o l f g n.2 c r b q.2 p
      .exact _c9 _E 30 k o l f g n.2 c r b q.2 p
     .exact _c9 _E 31 k o l ae.1 g n.2 c r b q.2 p hh3
   .obtain c|c|c:=c
    .exact _c0 _E 1 e.1 c
    .exact _c10 _E 0 k o l g n.2 e.1 c b q.2 f5 v.2 p
    .exact _c10 _E 1 k o l g w n.2 e.1 c b f5 v.2 p
   .exact _c10 _E 2 k o l g w e.1 e.2 b q.2 f5 v.2 p
   .obtain c|c|c:=c
    .exact _c0 _E 1 e.1 c
    .exact _c10 _E 3 k o l g n.2 e.1 c r b q.2 p
    .exact _c10 _E 4 k o l g w n.2 e.1 c b q.2 p
   .exact _c10 _E 5 k o l g w n.2 e.1 b q.2 p
   .obtain c|c|c:=c
    .exact _c0 _E 1 e.1 c
    .obtain x|x|x:=x
     .exact _c10 _E 6 k o l x g n.2 c r b q.2 p
     .obtain f|f|f|f:=f
      .exact _c0 _E 15 f e.1
      .exact _c10 _E 7 k o l x f g n.2 c b q.2 p
      .exact _c10 _E 8 k o l x f g n.2 r b q.2 p
      .exact _c10 _E 9 k o l x f g n.2 r b q.2 p
     .obtain f|f|f|f:=f
      .exact _c0 _E 15 f e.1
      .exact _c10 _E 10 k o l f g n.2 c r b q.2 p
      .exact _c10 _E 11 k o l f g n.2 c r b q.2 p
      .exact _c10 _E 12 k o l f g n.2 c r b q.2 p
    .exact _c10 _E 13 k o l g n.2 e.1 c b q.2 f5 p
private lemma uDJh76{j:ℕ}{a H ρ τ y t φ i m:ℤ}(s:Site 1 5 a H ρ τ y t φ i m)(dv:(2:ℤ)∣τ)(ah:EarlyInfo68 j a ρ τ y t φ)(aj:j=1) :
 0<=316136*((8*a+20*ρ-8*τ))+1470912*(H)+315511*(y)-1472734*(τ)+5000*((ucQ76 2 τ))+1562000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+3014490:=by
 let _E:List Int:=[τ,a,y,ρ,H,a % 2,i,m,t,ucQ76 2 τ,φ,τ / 2,t / 2,0,a / 2,(a + y + ρ - 2 * τ) / 2,0,ρ / 2];have ha:=s.ha;have ht:=s.ht;have mn:=s.mn;have hn:=s.nn;have al:=s.intt;have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl;have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num[ubQ.uhx,ubQ.ufX] at hp;have ak:=ah.floor.second aj;have ze:=ah.floor.firstEven (by omega)
 unfold zz at ze;have f0:=_bfF0 a ρ τ;have f1:=_bfF1 a y ρ τ;have f2:=_bfF2 a ρ τ;have z:=_bfF3 a;have k:=_bfF4 a;have f5:=_bfF5 ha;have r:0<=2*t-a-H-y/\0 <=-(2*t-a-H-y):=by clear*-al;omega
 have f7:0<=a:=ha;have f8:0 <= τ:=ht;have g:0<=i:=hn;have e:0<=m:=mn;have w:0 <= τ-2*(τ/2)/\0 <=-(τ-2*(τ/2)):=by clear*-dv;omega
 have ai:=_bfDiv2 ρ;have q:0<=H+1:=by clear*-mh;omega
 have ae:0<=(8*a+20*ρ-8*τ)+8:=by clear*-d;omega
 have au:=_bfQ20 τ;have av:=_bfQ21 τ;have l:0<=y/\0<=1-y:=by clear*-hy;split_ifs at hy <;> omega
 have n:0 <= -τ /\ 0 <=-y\/0 <= τ-1/\0<=y-1:=by clear*-hy;split_ifs at hy <;> omega
 have ab:0 <= -τ \/ 0<=(8*a+20*ρ-8*τ)+4*H-4*a+12\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+11\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+15:=by clear*-hp;omega
 have v:0 <= -τ \/ 0<=(8*a+20*ρ-8*τ)-a\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(12):=by clear*-pol;omega
 have ac:0<=(8*a+20*ρ-8*τ)-a+11\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(12):=by clear*-pol;omega
 have p:0<=(8*a+20*ρ-8*τ)+7\/0<=H-a-1/\0 <= τ-1:=by clear*-d pos;omega
 have x:0<=(8*a+20*ρ-8*τ)-(-3)\/0<=(-5)-(8*a+20*ρ-8*τ)\/0 <= τ-(1)\/0<=(-1)-τ \/ 0<=a-(8)\/0<=(6)-a\/0<=H-5:=by clear*-first;omega
 have ad:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 <=-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=by clear*-ze;omega
 have ag:0<=(t)-2*(t/2)/\0<=1-(t)+2*(t/2):=by clear*-;omega
 have af:0 <= φ+t-2*(t/2):=by clear*-ak;omega
 have aa:0 <= φ+1:=by clear*-ak;omega
 have aw:=_bfZ0 (3*a+1);have ax:=_bfZ0 (4*a+3*y+4*ρ+1);have ay:=_bfZ0 (t+4*τ-y);have az:0<=(t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))/\0 <=-((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=by clear*-;omega
 have b:0 <= -τ \/ 0 <=-t-1\/0<=1-a-ρ-6*τ \/ 0 <=-(4*a+3*y+4*ρ+1)-1\/0 <=-(t+4*τ-y)-1\/0 <=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1)\/0 <= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y)\/0 <= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ))\/0 <= φ+(a+y+ρ-2*τ):=by
  clear*-ah aj ha;by_cases eq:uiu a ρ τ y t
  .have law:=(ah.law eq).second aj
   simp only[zz,root1,fee64,ufA] at law;omega
  unfold uiu ufA at eq;omega
 have f:=_bfQ20 τ;have ao:0 <= τ-2*(τ/2)/\0<=2*(τ/2)-τ:=by clear*-dv;omega
 have ap:=_bfEq0' s.intt;have aq:0 <= τ:=by exact s.ht
 have ar:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=ah.floor.firstEven (by omega);unfold zz at xx;clear*-xx;omega
 have am:=_bfQ23 τ;have an:=_bfQ27 τ
 by_contra! bad64
 have c:0 <=-1-(316136*((8*a+20*ρ-8*τ))+1470912*(H)+315511*(y)-1472734*(τ)+5000*((ucQ76 2 τ))+1562000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+3014490):=by clear*-bad64;omega
 obtain hh0|hh0:=lt_or_ge t 0
 .exact _c0 _E 4 q l.1 r.1 f7 hh0
 .obtain n|n:=n
  .obtain hh2|hh2:=lt_or_ge (t/2) 0
   .exact _c10 _E 14 ag.2 hh0 hh2
   .obtain p|p:=p
    .obtain hh4|hh4:=lt_or_ge ρ 0
     .obtain hh5|hh5:=lt_or_ge (ρ/2) 0
      .obtain hh6|hh6:=lt_or_ge φ 0
       .obtain hh7|hh7:=lt_or_ge a 2
        .exact _c3 _E 26 p f8 hh4 hh7
        .obtain hh8|hh8:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
         .exact _c10 _E 15 l.1 n.1 p ad.2 hh7 hh8
         .obtain hh9|hh9:=lt_or_ge (2*a+5*ρ-2*τ) 1
          .obtain hh10|hh10:=lt_or_ge ρ (-1)
           .obtain ac|ac:=ac
            .obtain hh12|hh12:=lt_or_ge t 2
             .exact _c10 _E 16 q l.1 p r.1 f8 hh10 hh12
             .obtain hh13|hh13:=lt_or_ge (t/2) 1
              .exact _c9 _E 21 ag.2 hh12 hh13
              .obtain hh14|hh14:=lt_or_ge (2*a+5*ρ-2*τ) (-1)
               .exact _c0 _E 27 p hh14
               .obtain hh15|hh15:=lt_or_ge ((a+y+ρ-2*τ)/2) 2
                .exact _c10 _E 17 l.1 n.1 p ad.2 hh10 hh15
                .obtain hh16|hh16:=lt_or_ge (ρ/2) (-1)
                 .obtain x|x|x|x|x|x|x:=x
                  .obtain hh18|hh18:=lt_or_ge (a/2) 4
                   .exact _c10 _E 18 ai.2 x z.1 k.2 f8 hh16 hh18
                   .obtain hh19|hh19:=lt_or_ge t 4
                    .exact _c4 _E 4 q l.1 z.2 k.1 r.1 hh18 hh19
                    .obtain hh20|hh20:=lt_or_ge (t/2) 2
                     .exact _c10 _E 19 ag.2 hh19 hh20
                     .obtain hh21|hh21:=lt_or_ge (a/2) 5
                      .exact _c10 _E 20 c f e n.1 n.2 x z.1 af k.2 r.2 g hh20 hh21 hh6
                      .obtain hh22|hh22:=lt_or_ge H 0
                       .obtain hh23|hh23:=lt_or_ge (a/2) 6
                        .obtain hh24|hh24:=lt_or_ge ρ (-4)
                         .exact _c10 _E 21 x z.1 k.2 f8 hh23 hh24
                         .exact _c10 _E 22 c f e n.1 n.2 z.2 af r.2 g hh20 hh21 hh22 hh24 hh6
                        .exact _c10 _E 23 ac z.2 k.1 hh23 hh9
                       .exact _c10 _E 24 c f e l.1 n.1 ac z.2 aa k.2 g hh21 hh22
                  .exact _c10 _E 25 x hh14
                  .exact _c0 _E 15 n.1 x
                  .exact _c0 _E 18 x f8
                  .obtain hh18|hh18:=lt_or_ge (a/2) 4
                   .exact _c10 _E 26 x z.1 k.2 hh18
                   .obtain hh19|hh19:=lt_or_ge (t/2) 2
                    .exact _c10 _E 27 q l.1 x ag.2 r.1 hh19
                    .obtain hh20|hh20:=lt_or_ge ρ (-4)
                     .exact _c10 _E 28 ac f8 hh20 hh9
                     .exact _c10 _E 29 c f e n.1 n.2 ac af k.2 r.2 g hh19 hh20 hh6
                  .exact _c10 _E 30 ai.2 p x f8 hh16
                  .exact _c10 _E 31 c f e l.1 n.1 p x aa k.2 g
                 .exact _c11 _E 0 c f e ai.1 q n.2 ad.1 aa k.2 f8 g hh15 hh16
            .first | linarith only[c,f,e,l,ac,p,aa,k,f8,g,hh10] | (unfold ucQ76 ucQ at bad64;split_ifs at bad64 <;> omega)
           .exact _c11 _E 1 c f e q n.2 ad.1 aa k.2 f8 g hh10 hh8
          .exact _c11 _E 2 c f e q l.1 n.1 aa k.2 g hh9
       .obtain hh7|hh7:=lt_or_ge a 2
        .exact _c3 _E 26 p f8 hh4 hh7
        .obtain hh8|hh8:=lt_or_ge t 1
         .exact _c3 _E 27 q l.1 r.1 hh7 hh8
         .obtain hh9|hh9:=lt_or_ge (a/2) 1
          .exact _c4 _E 14 z.1 k.2 hh7 hh9
          .obtain hh10|hh10:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
           .exact _c11 _E 3 c f e l.1 n.1 p z.2 ad.2 r.2 g hh10 hh6 hh8 hh9
           .obtain hh11|hh11:=lt_or_ge (a/2) 2
            .exact _c11 _E 4 c f e q n.2 z.1 ad.1 k.2 f8 g hh10 hh11 hh6
            .obtain hh12|hh12:=lt_or_ge t 2
             .exact _c0 _E 11 q l.1 z.2 k.1 r.1 hh11 hh12
             .obtain ac|ac:=ac
              .obtain hh14|hh14:=lt_or_ge (t/2) 1
               .exact _c9 _E 21 ag.2 hh12 hh14
               .obtain hh15|hh15:=lt_or_ge a 5
                .exact _c11 _E 5 c f e n.1 n.2 p z.2 r.2 g hh11 hh12 hh15 hh6
                .obtain hh16|hh16:=lt_or_ge ((a+y+ρ-2*τ)/2) 2
                 .exact _c4 _E 1 l.1 n.1 p ad.2 hh15 hh16
                 .obtain hh17|hh17:=lt_or_ge (2*a+5*ρ-2*τ) 0
                  .obtain x|x|x|x|x|x|x:=x
                   .exact _c0 _E 16 x hh17
                   .exact _c11 _E 6 n.2 ac x ad.1 f8 hh16
                   .exact _c0 _E 15 n.1 x
                   .exact _c0 _E 18 x f8
                   .exact _c0 _E 19 ac x hh17
                   .exact _c11 _E 7 c f e q n.2 x ad.1 k.2 f8 g hh16 hh6
                   .exact _c11 _E 8 c f e l.1 n.1 p x k.2 g hh6
                  .exact _c11 _E 9 c f e q l.1 n.1 k.2 g hh17 hh6
              .exact _c11 _E 10 c f e l.1 n.1 ac p z.2 r.2 g hh11 hh12 hh6
      .exact _c2 _E 24 ai.1 hh4 hh5
     .exact _c11 _E 11 c f e n.1 n.2 aa k.2 r.2 f7 g hh0 hh4
    .exact _c0 _E 15 n.1 p.2
  .obtain p|p:=p
   .obtain hh3|hh3:=lt_or_ge (τ/2) 1
    .exact _c2 _E 28 w.2 n.1 hh3
    .obtain b|b|b|b|b|b|b|b|b|b|b|b:=b
     .exact _c0 _E 1 n.1 b
     .exact _c5 _E 13 b hh0
     .exact _c11 _E 12 w.1 p b f7 hh3
     .exact _c11 _E 13 n.1 n.2 p b f7
     .exact _c5 _E 16 w.1 l.2 b hh0 hh3
     .exact _c11 _E 14 w.1 p b f7 hh0 hh3
     .obtain hh5|hh5:=lt_or_ge t 2
      .exact _c11 _E 15 c f e w.1 q l.2 aa k.2 b r.1 g hh3 hh5
      .obtain hh6|hh6:=lt_or_ge (t/2) 1
       .exact _c9 _E 21 ag.2 hh5 hh6
       .obtain v|v|v:=v
        .exact _c0 _E 1 n.1 v
        .obtain hh8|hh8:=lt_or_ge a 4
         .exact _c11 _E 16 c f e w.1 l.2 af k.2 b r.2 g hh3 hh5 hh6 hh8
         .obtain hh9|hh9:=lt_or_ge (a/2) 2
          .exact _c11 _E 17 z.1 k.2 hh8 hh9
          .obtain ab|ab|ab|ab:=ab
           .exact _c0 _E 1 n.1 ab
           .obtain hh11|hh11:=lt_or_ge t 3
            .exact _c11 _E 18 c f e q l.2 ab z.2 af b r.1 g hh11 hh6 hh9
            .obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
             .obtain hh13|hh13:=lt_or_ge t 4
              .obtain hh14|hh14:=lt_or_ge ρ 0
               .exact _c11 _E 19 q n.2 v ad.2 r.1 hh12 hh13 hh14
               .exact _c11 _E 20 c f e q l.2 aa k.2 b r.2 g hh11 hh14
              .exact _c11 _E 21 c f e l.2 ab v aa k.2 b r.2 g hh13
             .exact _c11 _E 22 c f e w.1 q l.2 ab ad.1 aa k.2 g hh12 hh3
           .first | linarith only[c,f,e,w,q,ab,af,aa,k,r,g,hh3,hh6] | (unfold ucQ76 ucQ at bad64;split_ifs at bad64 <;> omega)
           .exact _c11 _E 23 c f e w.1 q l.2 ab z.2 af k.2 r.2 g hh3 hh6 hh9
        .obtain hh8|hh8:=lt_or_ge a 4
         .exact _c11 _E 16 c f e w.1 l.2 af k.2 b r.2 g hh3 hh5 hh6 hh8
         .obtain hh9|hh9:=lt_or_ge (a/2) 2
          .exact _c11 _E 17 z.1 k.2 hh8 hh9
          .obtain hh10|hh10:=lt_or_ge t 3
           .exact _c11 _E 24 c f e q l.2 v z.2 af b r.1 g hh10 hh6 hh9
           .obtain hh11|hh11:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
            .obtain hh12|hh12:=lt_or_ge τ 3
             .exact _c11 _E 25 c f e n.2 v z.2 ad.2 aa g hh11 hh12 hh8 hh9
             .obtain hh13|hh13:=lt_or_ge (τ/2) 2
              .exact _c4 _E 16 w.2 hh12 hh13
              .exact _c11 _E 26 c f e w.1 q l.2 v aa k.2 b g hh13
            .exact _c11 _E 27 c f e w.1 q l.2 v ad.1 aa k.2 g hh11 hh3
     .obtain hh5|hh5:=lt_or_ge ρ 1
      .obtain v|v|v:=v
       .exact _c0 _E 1 n.1 v
       .exact _c11 _E 28 c f e w.1 q l.2 v k.2 b r.2 g hh3 hh5
       .obtain hh7|hh7:=lt_or_ge φ 2
        .exact _c11 _E 29 c f e w.1 l.2 p k.2 b r.2 g hh3 hh5 hh7
        .first | linarith only[c,f,e,w,n,v,p,k,g,hh3,hh5,hh7] | (unfold ucQ76 ucQ at bad64;split_ifs at bad64 <;> omega)
      .exact _c11 _E 30 c f e q l.2 p b f5 r.2 f7 g hh5
     .exact _c11 _E 31 c f e w.1 q n.2 p k.2 b r.2 g hh0 hh3
     .obtain ac|ac:=ac
      .obtain v|v|v:=v
       .exact _c0 _E 1 n.1 v
       .exact _c12 _E 0 c f e w.1 q l.2 v aa k.2 b g hh3
       .exact _c12 _E 1 c f e w.1 q l.2 v ac k.2 b g hh3
      .exact _c12 _E 2 c f e w.1 q l.2 ac p k.2 b g hh3
     .exact _c12 _E 3 c f e w.1 q l.2 p k.2 b g hh3
     .obtain v|v|v:=v
      .exact _c0 _E 1 n.1 v
      .obtain hh6|hh6:=lt_or_ge (2*a+5*ρ-2*τ) 1
       .exact _c12 _E 4 c f e w.1 q l.2 v k.2 b g hh3 hh6
       .obtain ab|ab|ab|ab:=ab
        .exact _c0 _E 1 n.1 ab
        .obtain hh8|hh8:=lt_or_ge (a/2) 2
         .obtain hh9|hh9:=lt_or_ge t 2
          .exact _c12 _E 5 c f e w.1 q l.2 k.2 b r.1 g hh3 hh6 hh9
          .exact _c12 _E 6 c f e w.1 l.2 v z.1 k.2 b r.2 g hh3 hh8 hh9
         .obtain hh9|hh9:=lt_or_ge ρ 0
          .exact _c12 _E 7 c f e w.1 n.2 ab v aa k.2 g hh3 hh9
          .exact _c12 _E 8 c f e q l.2 v z.2 k.2 b g hh8 hh9
        .exact _c12 _E 9 c f e w.1 q l.2 ab aa k.2 b g hh3
        .exact _c12 _E 10 c f e w.1 q l.2 ab aa k.2 b g hh3
      .obtain hh6|hh6:=lt_or_ge H 0
       .obtain hh7|hh7:=lt_or_ge a 1
        .exact _c12 _E 11 c f e w.1 q l.2 p b f5 g hh3 hh7
        .obtain hh8|hh8:=lt_or_ge t 1
         .exact _c12 _E 12 q n.2 r.1 hh7 hh8
         .obtain hh9|hh9:=lt_or_ge (a/2) 1
          .exact _c12 _E 13 l.2 z.1 k.2 r.2 hh6 hh8 hh9
          .obtain hh10|hh10:=lt_or_ge a 3
           .exact _c12 _E 14 c f e w.1 q l.2 v z.2 b g hh10 hh3 hh9
           .obtain hh11|hh11:=lt_or_ge t 2
            .exact _c12 _E 15 q n.2 r.1 hh10 hh11
            .obtain hh12|hh12:=lt_or_ge (a/2) 2
             .exact _c12 _E 16 l.2 z.1 k.2 r.2 hh11 hh12 hh6
             .obtain hh13|hh13:=lt_or_ge t 3
              .exact _c12 _E 17 c f e w.1 q l.2 v z.2 b r.1 g hh12 hh13 hh3
              .exact _c12 _E 18 c f e l.2 v aa k.2 b r.2 g hh13 hh6
       .obtain hh7|hh7:=lt_or_ge (2*a+5*ρ-2*τ) (-1)
        .exact _c0 _E 27 p hh7
        .obtain hh8|hh8:=lt_or_ge (a/2) 1
         .exact _c12 _E 19 c f e w.1 l.2 p z.1 k.2 b g hh3 hh6 hh8
         .exact _c12 _E 20 c f e w.1 l.2 v z.2 k.2 b g hh3 hh6 hh8
   .obtain hh3|hh3:=lt_or_ge (τ/2) 1
    .exact _c2 _E 28 w.2 n.1 hh3
    .obtain b|b|b|b|b|b|b|b|b|b|b|b:=b
     .exact _c0 _E 1 n.1 b
     .exact _c5 _E 13 b hh0
     .exact _c12 _E 21 w.1 ae b f7 hh3
     .exact _c12 _E 22 ae n.1 n.2 b f7
     .exact _c12 _E 23 l.2 p.1 p.2 b r.1 f7
     .exact _c12 _E 24 ae n.1 n.2 p.1 b r.1 f7
     .exact _c12 _E 25 c f e ae l.2 p.1 p.2 aa k.2 b g
     .exact _c12 _E 26 c f e w.1 ae l.2 p.1 b f5 r.2 f7 g hh3
     .exact _c12 _E 27 c f e ae n.1 n.2 p.1 k.2 b r.2 f7 g
     .exact _c12 _E 28 c f e ae l.2 p.1 p.2 k.2 b f7 g
     .exact _c12 _E 29 c f e ae l.2 p.1 p.2 k.2 b f7 g
     .exact _c12 _E 30 c f e ae l.2 p.1 p.2 k.2 b f7 g
private lemma uDJi76{j:ℕ}{a H ρ τ y t φ i m:ℤ}(s:Site 2 5 a H ρ τ y t φ i m)(dv:(2:ℤ)∣τ)(ag:EarlyInfo68 j a ρ τ y t φ)(ai:j=1) :
 0<=316136*((8*a+20*ρ-8*τ))+1470912*(H)+315511*(y)-1472734*(τ)+5000*((ucQ76 2 τ))+1562000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))-274000*(if (1:ℤ)<=a then (1:ℤ) else 0)+0:=by
 let _E:List Int:=[τ,a,y,ρ,H,a % 2,0,0,t,0,φ,τ / 2,t / 2,0,a / 2,0,(a + y + ρ - 2 * τ + t) / 2,0,0,(((a + y + ρ - 2 * τ + t) / 2) + t) / 2];have ha:=s.ha;have ht:=s.ht;have mn:=s.mn;have hn:=s.nn;have al:=s.intt;have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl;have hp:=s.umi;have ak:=ag.floor.second ai;have ze:=ag.floor.firstEven (by omega)
 unfold zz at ze;have f0:=_bfF0 a ρ τ;have f1:=_bfF1 a y ρ τ;have f2:=_bfF2 a ρ τ;have f3:=_bfF3 a;have p:=_bfF4 a;have f5:=_bfF5 ha;have l:0<=2*t-a-H-y/\0 <=-(2*t-a-H-y):=by clear*-al;omega
 have x:0<=a:=ha;have f8:0 <= τ:=ht;have k:0<=i:=hn;have f:0<=m:=mn;have q:0 <= τ-2*(τ/2)/\0 <=-(τ-2*(τ/2)):=by clear*-dv;omega
 have w:0<=H:=by clear*-mh;omega
 have aa:0<=(8*a+20*ρ-8*τ):=by clear*-d;omega
 have au:=_bfQ20 τ;have av:=_bfQ21 τ;have n:0<=y/\0<=1-y:=by clear*-hy;split_ifs at hy <;> omega
 have c:0 <= -τ /\ 0 <=-y\/0 <= τ-1/\0<=y-1:=by clear*-hy;split_ifs at hy <;> omega
 have z:0 <= -τ \/ 0<=(8*a+20*ρ-8*τ)+4*H-4*a+(-4)\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+3\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+5:=by clear*-hp;omega
 have ac:0 <= τ-1\/0<=(8*a+20*ρ-8*τ)-a+0:=by clear*-pol;omega
 have g:0 <=-a/\0 <=-(if (1:ℤ)<=a then (1:ℤ) else 0)\/0<=a-1/\0<=(if (1:ℤ)<=a then (1:ℤ) else 0)-1/\0<=1-(if (1:ℤ)<=a then (1:ℤ) else 0):=by split_ifs <;> omega
 have v:0<=1-(if (1:ℤ)<=a then (1:ℤ) else 0):=by split_ifs <;> omega
 have o:0<=(8*a+20*ρ-8*τ)-1\/0 <= -τ \/ 0<=H-a-1:=by clear*-pos d;omega
 have ah:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 <=-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=by clear*-ze;omega
 have aj:0<=(t)-2*(t/2)/\0<=1-(t)+2*(t/2):=by clear*-;omega
 have ad:0 <= φ+t-2*(t/2):=by clear*-ak;omega
 have ab:0 <= φ+1:=by clear*-ak;omega
 have af:0<=((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\0<=1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by clear*-;omega
 have aw:0<=((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)/\0 <=-(((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)):=by clear*-;omega
 have ae:0<=(((a+y+ρ-2*τ+t)/2)+t)-2*(((a+y+ρ-2*τ+t)/2+t)/2)/\0<=1-(((a+y+ρ-2*τ+t)/2)+t)+2*(((a+y+ρ-2*τ+t)/2+t)/2):=by clear*-;omega
 have ax:=_bfZ0 (3*a+1);have ay:=_bfZ0 (4*a+3*y+4*ρ+1);have az:=_bfZ0 (t+4*τ-y);have aA:0<=(t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))/\0 <=-((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=by clear*-;omega
 have r:0 <= -τ \/ 0 <=-t-1\/0<=1-a-ρ-6*τ \/ 0 <=-(4*a+3*y+4*ρ+1)-1\/0 <=-(t+4*τ-y)-1\/0 <=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)+t\/0<=2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t:=by
  clear*-ag ai ha;by_cases eq:uiu a ρ τ y t
  .have law:=(ag.law eq).parity.2
   simp only[zz,root1] at law;omega
  unfold uiu ufA at eq;omega
 have b:0 <= -τ \/ 0 <=-t-1\/0<=1-a-ρ-6*τ \/ 0 <=-(4*a+3*y+4*ρ+1)-1\/0 <=-(t+4*τ-y)-1\/0 <=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1)\/0 <= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y)\/0 <= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ))\/0 <= φ+(a+y+ρ-2*τ):=by
  clear*-ag ai ha;by_cases eq:uiu a ρ τ y t
  .have law:=(ag.law eq).second ai
   simp only[zz,root1,fee64,ufA] at law;omega
  unfold uiu ufA at eq;omega
 have h:=_bfQ20 τ;have ao:0 <= τ-2*(τ/2)/\0<=2*(τ/2)-τ:=by clear*-dv;omega
 have ap:=_bfEq0' s.intt;have aq:0 <= τ:=by exact s.ht
 have ar:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=ag.floor.firstEven (by omega);unfold zz at xx;clear*-xx;omega
 have am:=_bfQ23 τ;have an:=_bfQ27 τ
 by_contra! bad64
 have e:0 <=-1-(316136*((8*a+20*ρ-8*τ))+1470912*(H)+315511*(y)-1472734*(τ)+5000*((ucQ76 2 τ))+1562000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))-274000*(if (1:ℤ)<=a then (1:ℤ) else 0)+0):=by clear*-bad64;omega
 obtain g|g:=g
 .obtain hh1|hh1:=lt_or_ge φ 0
  .obtain hh2|hh2:=lt_or_ge (t/2) 0
   .exact _c12 _E 31 w n.1 aj.2 l.1 x hh2
   .obtain c|c:=c
    .linarith only[e,h,f,aa,c,g,ad,f5,l,k,hh1,hh2]
    .obtain hh4|hh4:=lt_or_ge (τ/2) 1
     .exact _c2 _E 28 q.2 c.1 hh4
     .obtain b|b|b|b|b|b|b|b|b|b|b|b:=b
      .exact _c0 _E 1 c.1 b
      .exact _c13 _E 0 w c.2 b l.1 x
      .exact _c13 _E 1 q.1 aa b x hh4
      .exact _c13 _E 2 aa c.1 c.2 b x
      .exact _c13 _E 3 q.1 n.2 ad b hh1 hh2 hh4
      .exact _c13 _E 4 q.1 aa ad b x hh1 hh2 hh4
      .linarith only[e,h,f,q,n,g,ad,p,b,l,k,hh1,hh2,hh4]
      .linarith only[e,h,f,q,aa,n,g,b,f5,l,x,k,hh1,hh4]
      .linarith only[e,h,f,q,aa,c,g,p,b,l,x,k,hh1,hh4]
      .linarith only[e,h,f,q,n,g,ad,p,b,l,k,hh1,hh2,hh4]
      .exact _c13 _E 5 q.1 n.2 b hh1 hh4
      .linarith only[e,h,f,q,n,g,ad,p,b,l,k,hh1,hh2,hh4]
  .obtain c|c:=c
   .linarith only[e,h,f,w,aa,n,c,g,f5,k,hh1]
   .obtain o|o|o:=o
    .obtain z|z|z|z:=z
     .exact _c0 _E 1 c.1 z
     .obtain hh5|hh5:=lt_or_ge t 1
      .exact _c13 _E 6 w c.2 l.1 x hh5
      .obtain hh6|hh6:=lt_or_ge τ 2
       .linarith only[e,h,f,n,g,o,f5,l,k,hh1,hh5,hh6]
       .obtain b|b|b|b|b|b|b|b|b|b|b|b:=b
        .exact _c0 _E 1 c.1 b
        .exact _c13 _E 7 b hh5
        .exact _c13 _E 8 o b x hh6
        .exact _c13 _E 9 c.1 c.2 o b x
        .exact _c13 _E 10 n.2 b hh5 hh6
        .exact _c13 _E 11 o b x hh5 hh6
        .linarith only[e,h,f,n,g,p,b,l,k,hh1,hh5,hh6]
        .obtain hh8|hh8:=lt_or_ge ((a+y+ρ-2*τ+t)/2) 0
         .obtain r|r|r|r|r|r|r|r:=r
          .exact _c0 _E 1 c.1 r
          .exact _c13 _E 7 r hh5
          .exact _c13 _E 8 o r x hh6
          .exact _c13 _E 9 c.1 c.2 o r x
          .exact _c13 _E 10 n.2 r hh5 hh6
          .exact _c13 _E 11 o r x hh5 hh6
          .linarith only[e,h,f,n,g,o,r,f5,l,k,hh1,hh6]
          .obtain hh10|hh10:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
           .linarith only[e,h,f,n,g,o,ah,b,f5,l,k,hh10,hh5]
           .linarith only[e,h,f,n,g,ah,f5,l,k,hh1,hh10,hh5,hh6]
         .linarith only[e,h,f,n,g,o,af,f5,l,k,hh1,hh6,hh8]
        .linarith only[e,h,f,n,g,o,p,b,l,k,hh5,hh6]
        .linarith only[e,h,f,n,g,o,p,b,l,k,hh5,hh6]
        .linarith only[e,h,f,n,g,o,p,b,l,k,hh5,hh6]
        .linarith only[e,h,f,n,g,o,p,b,l,k,hh5,hh6]
     .linarith only[e,h,f,w,c,z,g,p,x,k,hh1]
     .linarith only[e,h,f,w,c,z,g,p,x,k,hh1]
    .exact _c0 _E 1 c.1 o
    .obtain hh4|hh4:=lt_or_ge ρ 1
     .linarith only[aa,c,g,hh4]
     .obtain b|b|b|b|b|b|b|b|b|b|b|b:=b
      .exact _c0 _E 1 c.1 b
      .exact _c13 _E 0 w c.2 b l.1 x
      .linarith only[e,h,f,c,g,o,b,f5,x,k,hh1,hh4]
      .exact _c5 _E 15 c.2 b x hh4
      .linarith only[e,h,f,n,g,o,b,f5,l,x,k,hh1,hh4]
      .linarith only[e,h,f,c,g,o,b,f5,l,x,k,hh1,hh4]
      .linarith only[e,h,f,n,g,o,b,f5,x,k,hh1,hh4]
      .obtain hh6|hh6:=lt_or_ge (t+4*τ-y) 9
       .linarith only[e,h,f,n,g,o,b,f5,l,x,k,hh4,hh6]
       .obtain hh7|hh7:=lt_or_ge φ 1
        .linarith only[e,h,f,n,g,o,b,f5,l,x,k,hh4,hh7]
        .obtain hh8|hh8:=lt_or_ge τ 3
         .linarith only[e,h,f,w,c,g,f5,x,k,hh4,hh7,hh8]
         .linarith only[e,h,f,aa,n,g,o,b,f5,l,x,k,hh8]
      .linarith only[e,h,f,aa,c,g,o,b,f5,l,x,k,hh4]
      .linarith only[e,h,f,n,g,o,b,f5,x,k,hh1,hh4]
      .linarith only[e,h,f,n,g,o,b,f5,x,k,hh1,hh4]
      .linarith only[e,h,f,aa,n,g,o,b,f5,x,k,hh4]
 .obtain hh1|hh1:=lt_or_ge t 1
  .linarith only[w,n,g,l,hh1]
  .obtain c|c:=c
   .obtain hh3|hh3:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
    .linarith only[aa,n,c,g,ah,hh3]
    .obtain hh4|hh4:=lt_or_ge a 3
     .linarith only[e,h,f,c,v,ah,ab,p,l,f8,k,hh1,hh3,hh4]
     .obtain hh5|hh5:=lt_or_ge t 2
      .exact _c13 _E 12 w n.1 l.1 hh4 hh5
      .obtain hh6|hh6:=lt_or_ge (t/2) 1
       .exact _c9 _E 21 aj.2 hh5 hh6
       .obtain ac|ac:=ac
        .exact _c0 _E 15 c.1 ac
        .obtain hh8|hh8:=lt_or_ge (a/2) 2
         .linarith only[e,h,f,aa,c,v,f3,ad,p,l,k,hh5,hh6,hh8]
         .obtain hh9|hh9:=lt_or_ge (a+y+ρ-2*τ) 4
          .linarith only[e,h,f,w,n,c,ac,v,f3,ad,l,k,hh6,hh8,hh9]
          .obtain hh10|hh10:=lt_or_ge (2*a+5*ρ-2*τ) 2
           .exact _c13 _E 13 c.2 ac f8 hh10 hh9
           .obtain hh11|hh11:=lt_or_ge (((a+y+ρ-2*τ+t)/2+t)/2) 3
            .linarith only[e,h,f,w,c,v,ad,af,p,ae,l,f8,k,hh11,hh6,hh9]
            .obtain hh12|hh12:=lt_or_ge (a/2) 3
             .linarith only[e,h,f,c,ac,v,f3,ad,af,p,ae,l,k,hh11,hh12,hh6]
             .obtain hh13|hh13:=lt_or_ge t 4
              .linarith only[e,h,f,w,n,c,ac,v,f3,ab,l,k,hh12,hh13]
              .obtain hh14|hh14:=lt_or_ge (a/2) 4
               .linarith only[e,h,f,c,ac,v,f3,ab,p,l,k,hh13,hh14]
               .obtain hh15|hh15:=lt_or_ge t 5
                .linarith only[e,h,f,w,n,c,ac,v,f3,ab,l,k,hh14,hh15]
                .linarith only[e,h,f,w,c,ac,v,ab,p,l,k,hh15]
   .obtain o|o|o:=o
    .obtain z|z|z|z:=z
     .exact _c0 _E 1 c.1 z
     .obtain hh5|hh5:=lt_or_ge (τ/2) 1
      .exact _c2 _E 28 q.2 c.1 hh5
      .obtain b|b|b|b|b|b|b|b|b|b|b|b:=b
       .exact _c0 _E 1 c.1 b
       .exact _c13 _E 7 b hh1
       .linarith only[q,g,o,b,hh5]
       .linarith only[q,c,g,o,b,hh5]
       .exact _c13 _E 14 q.1 n.2 b hh1 hh5
       .linarith only[q,w,c,z,g,b,l,hh5]
       .obtain hh7|hh7:=lt_or_ge (a/2) 1
        .linarith only[e,h,f,q,w,n,v,f3,ab,p,b,k,hh5,hh7]
        .obtain hh8|hh8:=lt_or_ge (((a+y+ρ-2*τ+t)/2+t)/2) 1
         .exact _c13 _E 15 w c.2 f3.2 af.2 p.1 ae.2 b l.1 hh7 hh8
         .obtain hh9|hh9:=lt_or_ge a 3
          .linarith only[e,h,f,q,w,n,v,f3,ab,b,k,hh5,hh7,hh9]
          .obtain hh10|hh10:=lt_or_ge (t/2) 1
           .exact _c13 _E 16 w c.2 aj.2 l.1 hh10 hh9
           .first | linarith only[e,h,f,n,z,v,ad,ab,p,b,l,k,hh10,hh9] | (unfold ucQ76 ucQ at bad64;split_ifs at bad64 <;> omega)
       .obtain hh7|hh7:=lt_or_ge (((a+y+ρ-2*τ+t)/2+t)/2) 1
        .obtain r|r|r|r|r|r|r|r:=r
         .exact _c0 _E 1 c.1 r
         .exact _c13 _E 7 r hh1
         .linarith only[w,c,z,g,af,ae,r,l,hh7]
         .linarith only[w,c,z,g,af,ae,r,l,hh7]
         .exact _c13 _E 14 q.1 n.2 r hh1 hh5
         .linarith only[w,c,z,g,af,ae,r,l,hh7]
         .obtain hh9|hh9:=lt_or_ge t 2
          .linarith only[e,h,f,q,w,n,v,p,r,b,l,k,hh5,hh9]
          .linarith only[e,h,f,n,g,v,o,af,p,ae,b,l,k,hh7,hh9]
         .obtain hh9|hh9:=lt_or_ge τ 3
          .obtain hh10|hh10:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
           .linarith only[c,g,o,ah,hh10,hh9]
           .linarith only[e,h,f,q,w,n,v,ah,ab,p,ae,r,l,k,hh10,hh5,hh7]
          .linarith only[e,h,f,n,z,g,v,p,ae,r,b,l,k,hh7,hh9]
        .obtain hh8|hh8:=lt_or_ge ρ 1
         .linarith only[e,h,f,q,n,z,v,o,p,b,l,k,hh5,hh8]
         .linarith only[e,h,f,n,g,v,ab,af,p,ae,b,l,k,hh7,hh8]
       .linarith only[e,h,f,q,c,z,g,v,o,p,b,l,k,hh5]
       .linarith only[e,h,f,q,w,n,z,g,v,p,b,k,hh5]
       .linarith only[e,h,f,q,w,n,z,g,v,p,b,k,hh5]
       .linarith only[e,h,f,q,w,n,z,g,v,p,b,k,hh5]
     .linarith only[e,h,f,w,c,z,g,v,ab,p,k]
     .linarith only[e,h,f,w,c,z,g,v,ab,p,k]
    .exact _c0 _E 1 c.1 o
    .obtain hh4|hh4:=lt_or_ge (τ/2) 1
     .exact _c2 _E 28 q.2 c.1 hh4
     .obtain b|b|b|b|b|b|b|b|b|b|b|b:=b
      .exact _c0 _E 1 c.1 b
      .exact _c13 _E 7 b hh1
      .linarith only[q,aa,g,b,hh4]
      .linarith only[q,aa,c,g,b,hh4]
      .linarith only[q,n,g,o,b,l,hh4]
      .linarith only[q,aa,c,g,o,b,l,hh4]
      .linarith only[e,h,f,q,aa,n,v,o,ab,p,b,k,hh4]
      .obtain hh6|hh6:=lt_or_ge ρ 1
       .linarith only[e,h,f,q,aa,n,v,o,p,b,l,k,hh4,hh6]
       .linarith only[e,h,f,aa,n,g,v,o,p,b,l,k,hh6]
      .linarith only[e,h,f,q,aa,c,g,v,o,p,b,l,k,hh4]
      .linarith only[e,h,f,q,aa,n,g,v,o,p,b,k,hh4]
      .linarith only[e,h,f,q,aa,n,g,v,o,p,b,k,hh4]
      .linarith only[e,h,f,q,aa,n,g,v,o,p,b,k,hh4]
private lemma uDJj76{j:ℕ}{a H ρ τ y t φ i m:ℤ}(s:Site 3 5 a H ρ τ y t φ i m)(dv:(2:ℤ)∣τ)(x:EarlyInfo68 j a ρ τ y t φ)(aa:j=1) :
 0<=316136*((8*a+20*ρ-8*τ))+1470912*(H)+315511*(y)-1472734*(τ)+5000*((ucQ76 2 τ))+1562000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))-3936928:=by
 let _E:List Int:=[τ,a,y,ρ,H,a % 2,i,m,t,ucQ76 2 τ,φ,τ / 2,0,0,0,(a + y + ρ - 2 * τ) / 2];have ha:=s.ha;have mn:=s.mn;have hn:=s.nn;have ac:=s.intt;have mh:=s.mid (by decide)
 have z:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl;have ab:=x.floor.second aa;have f0:=_bfF0 a ρ τ;have f1:=_bfF1 a y ρ τ;have o:=_bfF4 a;have f5:=_bfF5 ha;have r:0<=2*t-a-H-y/\0 <=-(2*t-a-H-y):=by clear*-ac;omega
 have p:0<=i:=hn;have k:0<=m:=mn;have e:0 <= τ-2*(τ/2)/\0 <=-(τ-2*(τ/2)):=by clear*-dv;omega
 have q:0<=H:=by clear*-mh;omega
 have f:0<=(8*a+20*ρ-8*τ)-16:=by clear*-d;omega
 have ai:=_bfQ20 τ;have aj:=_bfQ21 τ;have l:0<=y/\0<=1-y:=by clear*-z;split_ifs at z <;> omega
 have g:0 <= -τ /\ 0 <=-y\/0 <= τ-1/\0<=y-1:=by clear*-z;split_ifs at z <;> omega
 have c:0<=a-1/\0 <=-(a-1):=by clear*-sim;omega
 have v:0 <= φ+1:=by clear*-ab;omega
 have ak:=_bfZ0 (3*a+1);have al:=_bfZ0 (4*a+3*y+4*ρ+1);have am:=_bfZ0 (t+4*τ-y);have an:0<=(t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))/\0 <=-((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=by clear*-;omega
 have b:0 <= -τ \/ 0 <=-t-1\/0<=1-a-ρ-6*τ \/ 0 <=-(4*a+3*y+4*ρ+1)-1\/0 <=-(t+4*τ-y)-1\/0 <=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1)\/0 <= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y)\/0 <= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ))\/0 <= φ+(a+y+ρ-2*τ):=by
  clear*-x aa ha;by_cases eq:uiu a ρ τ y t
  .have law:=(x.law eq).second aa
   simp only[zz,root1,fee64,ufA] at law;omega
  unfold uiu ufA at eq;omega
 have n:=_bfQ20 τ;have af:0 <= τ-2*(τ/2)/\0<=2*(τ/2)-τ:=by clear*-dv;omega
 have ag:=_bfEq0' s.intt;have ah:0 <= τ:=by exact s.ht
 have w:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=x.floor.firstEven (by omega);unfold zz at xx;clear*-xx;omega
 have ad:=_bfQ23 τ;have ae:=_bfQ27 τ
 by_contra! bad64
 have h:0 <=-1-(316136*((8*a+20*ρ-8*τ))+1470912*(H)+315511*(y)-1472734*(τ)+5000*((ucQ76 2 τ))+1562000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))-3936928):=by clear*-bad64;omega
 obtain hh0|hh0:=lt_or_ge t 1
 .exact _c6 _E 21 q l.1 c.1 r.1 hh0
 .obtain g|g:=g
  .exact _c13 _E 17 h n k f g.1 g.2 c.2 v o.2 r.2 p hh0
  .obtain hh2|hh2:=lt_or_ge (τ/2) 1
   .exact _c2 _E 28 e.2 g.1 hh2
   .obtain b|b|b|b|b|b|b|b|b|b|b|b:=b
    .exact _c0 _E 1 g.1 b
    .exact _c13 _E 7 b hh0
    .exact _c13 _E 18 e.1 f c.1 b hh2
    .exact _c13 _E 19 f g.1 g.2 c.1 b
    .exact _c13 _E 14 e.1 l.2 b hh0 hh2
    .exact _c13 _E 20 e.1 f c.1 b hh0 hh2
    .exact _c13 _E 21 h n k e.1 q l.2 c.2 v b o.2 p hh2
    .obtain hh4|hh4:=lt_or_ge H 1
     .obtain hh5|hh5:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
      .obtain hh6|hh6:=lt_or_ge ρ 2
       .exact _c6 _E 23 e.1 f c.2 hh2 hh6
       .exact _c13 _E 22 h n k q f l.2 c.1 b o.2 r.2 p hh6
      .exact _c13 _E 23 h n k e.1 w.1 q l.2 c.2 v o.2 p hh2 hh5
     .obtain hh5|hh5:=lt_or_ge t 2
      .exact _c13 _E 24 g.2 c.1 r.1 hh4 hh5
      .obtain hh6|hh6:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
       .exact _c13 _E 25 h n k w.2 f l.2 c.1 b o.2 r.2 p hh5 hh6
       .exact _c13 _E 26 h n k e.1 w.1 l.2 c.2 v o.2 r.2 p hh2 hh5 hh6
    .exact _c13 _E 27 h n k q f g.1 g.2 c.1 b o.2 r.2 p
    .exact _c13 _E 28 h n k e.1 q f l.2 c.2 b o.2 p hh2
    .exact _c13 _E 29 h n k e.1 q f l.2 b o.2 p hh2
    .obtain hh4|hh4:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
     .obtain hh5|hh5:=lt_or_ge ρ 2
      .exact _c6 _E 23 e.1 f c.2 hh2 hh5
      .exact _c13 _E 30 h n k q f l.2 c.1 b o.2 p hh5
     .exact _c13 _E 23 h n k e.1 w.1 q l.2 c.2 v o.2 p hh2 hh4
private lemma uDJk76{j:ℕ}{a H ρ τ y t φ i m:ℤ}(s:Site 4 5 a H ρ τ y t φ i m)(dv:(2:ℤ)∣τ)(ae:EarlyInfo68 j a ρ τ y t φ)(ag:j=1) :
 0<=316136*((8*a+20*ρ-8*τ))+1470912*(H)+315511*(y)-1472734*(τ)+5000*((ucQ76 2 τ))+1562000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+0:=by
 let _E:List Int:=[τ,a,y,ρ,H,a % 2,i,m,t,ucQ76 2 τ,φ,τ / 2,t / 2,0,a / 2,(a + y + ρ - 2 * τ) / 2,0,ρ / 2];have ha:=s.ha;have ht:=s.ht;have mn:=s.mn;have hn:=s.nn;have ah:=s.intt;have mh:=s.mid (by decide)
 have aj:=s.uuO;obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl;obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl;have ai:=ae.floor.second ag;have ze:=ae.floor.firstEven (by omega)
 unfold zz at ze;have f0:=_bfF0 a ρ τ;have f1:=_bfF1 a y ρ τ;have f2:=_bfF2 a ρ τ;have f3:=_bfF3 a;have q:=_bfF4 a;have r:=_bfF5 ha;have p:0<=2*t-a-H-y/\0 <=-(2*t-a-H-y):=by clear*-ah;omega
 have v:0<=a:=ha;have f8:0 <= τ:=ht;have h:0<=i:=hn;have g:0<=m:=mn;have ac:0 <= τ-2*(τ/2)/\0 <=-(τ-2*(τ/2)):=by clear*-dv;omega
 have al:=_bfDiv2 ρ;have k:0<=H:=by clear*-mh;omega
 have w:0<=(8*a+20*ρ-8*τ):=by clear*-d;omega
 have au:=_bfQ20 τ;have av:=_bfQ21 τ;have o:0<=y/\0<=1-y:=by clear*-yl yh;omega
 have c:0 <= -τ \/ 0 <=-y:=by clear*-yu;omega
 have z:0<=(8*a+20*ρ-8*τ)-a+3*y\/0<=(8*a+20*ρ-8*τ)-4*a+4*H:=by clear*-pol;omega
 have aw:0 <= -τ \/ 0<=(8*a+20*ρ-8*τ)-1\/0 <=-(a%2)\/0 <= -ρ-2/\0<=3*a-8*τ:=by clear*-pos d;omega
 have ad:0 <= τ-(2)\/0<=(0)-τ \/ 0<=(8*a+20*ρ-8*τ)-(5)\/0<=(3)-(8*a+20*ρ-8*τ)\/0<=H-1:=by clear*-e1 mh;omega
 have l:0<=(8*a+20*ρ-8*τ)-1\/0 <= τ-1\/0 <=-a:=by have ak:=s.ht;clear*-d e0 ak;omega
 have n:0<=(8*a+20*ρ-8*τ)+4*H-4*a-4*y\/0<=(8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H\/0<=(8*a+20*ρ-8*τ)+5*y-3*a-32*τ:=by clear*-aj;omega
 have x:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 <=-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=by clear*-ze;omega
 have af:0<=(t)-2*(t/2)/\0<=1-(t)+2*(t/2):=by clear*-;omega
 have ab:0 <= φ+t-2*(t/2):=by clear*-ai;omega
 have aa:0 <= φ+1:=by clear*-ai;omega
 have ax:0<=((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\0<=1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by clear*-;omega
 have ay:=_bfZ0 (3*a+1);have az:=_bfZ0 (4*a+3*y+4*ρ+1);have aA:=_bfZ0 (t+4*τ-y);have aB:0<=(t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))/\0 <=-((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=by clear*-;omega
 have b:0 <= -τ \/ 0 <=-t-1\/0<=1-a-ρ-6*τ \/ 0 <=-(4*a+3*y+4*ρ+1)-1\/0 <=-(t+4*τ-y)-1\/0 <=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1)\/0 <= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y)\/0 <= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ))\/0 <= φ+(a+y+ρ-2*τ):=by
  clear*-ae ag ha;by_cases eq:uiu a ρ τ y t
  .have law:=(ae.law eq).second ag
   simp only[zz,root1,fee64,ufA] at law;omega
  unfold uiu ufA at eq;omega
 have f:=_bfQ20 τ;have ao:0 <= τ-2*(τ/2)/\0<=2*(τ/2)-τ:=by clear*-dv;omega
 have ap:=_bfEq0' s.intt;have aq:0 <= τ:=by exact s.ht
 have ar:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=ae.floor.firstEven (by omega);unfold zz at xx;clear*-xx;omega
 have am:=_bfQ23 τ;have an:=_bfQ27 τ
 by_contra! bad64
 have e:0 <=-1-(316136*((8*a+20*ρ-8*τ))+1470912*(H)+315511*(y)-1472734*(τ)+5000*((ucQ76 2 τ))+1562000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+0):=by clear*-bad64;omega
 obtain hh0|hh0:=lt_or_ge φ 0
 .obtain hh1|hh1:=lt_or_ge (t/2) 0
  .exact _c12 _E 31 k o.1 af.2 p.1 v hh1
  .obtain l|l|l:=l
   .obtain hh3|hh3:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
    .obtain hh4|hh4:=lt_or_ge (2*a+5*ρ-2*τ) 2
     .obtain hh5|hh5:=lt_or_ge τ 1
      .exact _c13 _E 31 o.1 l x.2 v hh3 hh5
      .obtain c|c:=c
       .exact _c1 _E 18 c hh5
       .obtain b|b|b|b|b|b|b|b|b|b|b|b:=b
        .exact _c1 _E 18 b hh5
        .exact _c14 _E 0 k o.1 b p.1 v
        .exact _c14 _E 1 e f g c l ab b r p.2 h hh0 hh1 hh5
        .exact _c14 _E 2 e f g o.1 l ab b r p.2 h hh0 hh1 hh5
        .exact _c14 _E 3 c ab b hh0 hh1 hh5
        .exact _c14 _E 4 e f g c l ab b r p.2 h hh0 hh1 hh5
        .obtain z|z:=z
         .obtain n|n|n:=n
          .obtain hh10|hh10:=lt_or_ge (τ/2) 1
           .exact _c14 _E 5 ac.2 hh10 hh5
           .exact _c14 _E 6 ac.1 c z b hh10 hh4
          .exact _c14 _E 7 e f g k c n aa q.2 b h hh5
          .exact _c14 _E 8 e f g k c n aa q.2 b h hh5
         .obtain hh9|hh9:=lt_or_ge (τ/2) 1
          .exact _c14 _E 9 ac.2 hh5 hh9
          .exact _c14 _E 10 e f g ac.1 c z aa q.2 b h hh4 hh9
        .exact _c14 _E 11 e f g c l ab b r p.2 h hh0 hh1 hh5
        .exact _c14 _E 12 e f g o.1 l q.2 b r p.2 h hh0 hh5
        .exact _c14 _E 13 c x.2 b hh0 hh3 hh5
        .exact _c14 _E 14 c b hh0 hh5
        .exact _c14 _E 15 x.2 b hh0 hh3
     .obtain c|c:=c
      .exact _c14 _E 16 o.1 c l x.2 v hh3
      .obtain b|b|b|b|b|b|b|b|b|b|b|b:=b
       .exact _c14 _E 17 o.1 l x.2 b v hh3
       .exact _c14 _E 0 k o.1 b p.1 v
       .exact _c14 _E 18 e f g k o.1 ab aa q.2 b p.2 h hh1 hh4
       .exact _c14 _E 19 e f g o.1 ab q.2 b r p.2 h hh0 hh1 hh4
       .exact _c14 _E 20 e f g k c ab aa q.2 b h hh1 hh4
       .exact _c14 _E 21 e f g k c ab aa q.2 b p.2 h hh1 hh4
       .obtain hh7|hh7:=lt_or_ge (τ/2) 1
        .exact _c14 _E 22 ac.2 o.1 l x.2 v hh3 hh7
        .obtain n|n|n:=n
         .obtain hh9|hh9:=lt_or_ge t 3
          .obtain hh10|hh10:=lt_or_ge (a/2) 2
           .exact _c14 _E 23 e f g ac.1 k c f3.1 aa q.2 b h hh10 hh7
           .exact _c14 _E 24 e f g ac.1 k c f3.2 aa b p.1 h hh10 hh7 hh9
          .exact _c14 _E 25 e f g ac.1 c n aa q.2 b p.2 h hh7 hh9
         .exact _c14 _E 26 e f g ac.1 k c n aa q.2 b h hh7
         .exact _c14 _E 27 e f g ac.1 k c n aa q.2 b h hh7
       .exact _c14 _E 28 e f g k c ab q.2 b p.2 h hh0 hh1 hh4
       .exact _c14 _E 29 e f g k o.1 ab aa q.2 b p.2 h hh1 hh4
       .exact _c14 _E 30 e f g c x.2 ab q.2 b p.2 h hh0 hh1 hh3 hh4
       .exact _c14 _E 31 e f g c x.2 ab q.2 b p.2 h hh0 hh1 hh3 hh4
       .exact _c14 _E 15 x.2 b hh0 hh3
    .obtain hh4|hh4:=lt_or_ge (2*a+5*ρ-2*τ) 2
     .obtain hh5|hh5:=lt_or_ge t 2
      .exact _c15 _E 0 e f g k o.2 x.1 aa q.2 p.1 f8 h hh3 hh5
      .obtain hh6|hh6:=lt_or_ge (t/2) 1
       .exact _c9 _E 21 af.2 hh5 hh6
       .obtain n|n|n:=n
        .exact _c15 _E 1 e f g l n x.1 ab aa q.2 p.2 v h hh3 hh6
        .obtain hh8|hh8:=lt_or_ge (2*a+5*ρ-2*τ) 1
         .exact _c2 _E 22 l hh8
         .obtain hh9|hh9:=lt_or_ge ρ (-1)
          .obtain hh10|hh10:=lt_or_ge a 6
           .exact _c15 _E 2 l f8 hh10 hh9
           .obtain hh11|hh11:=lt_or_ge (a+y+ρ-2*τ) 5
            .exact _c15 _E 3 k n f8 hh10 hh11 hh4
            .obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ)/2) 3
             .exact _c15 _E 4 k n x.2 f8 hh10 hh12 hh4
             .exact _c15 _E 5 k o.2 n x.1 f8 hh12 hh4
          .exact _c15 _E 6 e f g o.2 n ab q.2 p.2 h hh0 hh4 hh6 hh9
        .exact _c15 _E 7 e f g k o.2 n ab q.2 p.2 f8 h hh0 hh6
     .obtain hh5|hh5:=lt_or_ge ρ 0
      .obtain hh6|hh6:=lt_or_ge a 4
       .exact _c15 _E 8 f8 hh4 hh5 hh6
       .obtain hh7|hh7:=lt_or_ge (a/2) 2
        .exact _c11 _E 17 f3.1 q.2 hh6 hh7
        .obtain hh8|hh8:=lt_or_ge t 3
         .exact _c15 _E 9 e f g k o.1 f3.2 aa p.1 h hh4 hh5 hh7 hh8
         .obtain hh9|hh9:=lt_or_ge (a/2) 3
          .obtain c|c:=c
           .exact _c15 _E 10 e f g k c f3.1 aa q.2 p.2 h hh4 hh8 hh9
           .exact _c15 _E 11 e f g c f3.1 x.1 aa q.2 p.2 h hh3 hh4 hh8 hh9
          .obtain hh10|hh10:=lt_or_ge t 4
           .obtain n|n|n:=n
            .exact _c15 _E 12 e f g o.1 f3.2 n aa p.1 h hh10 hh5 hh6 hh9
            .exact _c15 _E 13 e f g k o.1 f3.2 n aa p.1 h hh10 hh4 hh9
            .exact _c15 _E 14 e f g k o.1 f3.2 n aa p.1 h hh10 hh4 hh9
           .obtain hh11|hh11:=lt_or_ge (a/2) 4
            .obtain c|c:=c
             .exact _c15 _E 15 e f g k c f3.1 aa q.2 p.2 h hh10 hh11 hh4
             .obtain n|n|n:=n
              .first | linarith only[e,f,g,o,f3,l,n,aa,q,h,hh5,hh9] | (unfold ucQ76 ucQ at bad64;split_ifs at bad64 <;> omega)
              .exact _c15 _E 16 e f g c f3.1 n aa q.2 p.2 h hh10 hh11 hh4
              .exact _c15 _E 17 e f g c f3.1 n aa q.2 p.2 h hh10 hh11 hh4
            .obtain z|z:=z
             .obtain c|c:=c
              .exact _c15 _E 18 e f g k c z f3.2 aa q.2 h hh11 hh4
              .obtain n|n|n:=n
               .first | linarith only[e,f,g,o,f3,l,n,aa,q,h,hh11,hh5] | (unfold ucQ76 ucQ at bad64;split_ifs at bad64 <;> omega)
               .exact _c15 _E 19 e f g k c z f3.2 n aa q.2 h hh11
               .exact _c15 _E 20 e f g k c z f3.2 n aa q.2 h hh11
             .first | linarith only[e,f,g,o,z,f3,l,aa,q,h,hh11,hh5] | (unfold ucQ76 ucQ at bad64;split_ifs at bad64 <;> omega)
      .exact _c15 _E 21 e f g k o.2 x.1 aa q.2 f8 h hh3 hh5
   .obtain b|b|b|b|b|b|b|b|b|b|b|b:=b
    .exact _c0 _E 1 l b
    .exact _c14 _E 0 k o.1 b p.1 v
    .exact _c15 _E 22 w l b v
    .exact _c15 _E 23 w o.1 l b v
    .exact _c15 _E 24 k o.2 l b p.1 v
    .exact _c15 _E 25 w l ab b v hh0 hh1
    .obtain c|c:=c
     .exact _c0 _E 15 c l
     .obtain hh5|hh5:=lt_or_ge (τ/2) 1
      .exact _c2 _E 28 ac.2 l hh5
      .obtain hh6|hh6:=lt_or_ge (t/2) 1
       .exact _c15 _E 26 e f g ac.1 k c af.2 aa q.2 b p.1 h hh5 hh6
       .obtain z|z:=z
        .obtain n|n|n:=n
         .exact _c15 _E 27 e f g ac.1 c n ab aa q.2 b p.2 h hh5 hh6
         .exact _c14 _E 26 e f g ac.1 k c n aa q.2 b h hh5
         .exact _c14 _E 27 e f g ac.1 k c n aa q.2 b h hh5
        .exact _c15 _E 28 e f g ac.1 c z ab aa q.2 b p.2 h hh5 hh6
    .obtain c|c:=c
     .exact _c0 _E 15 c l
     .exact _c15 _E 29 e f g w c l q.2 b p.2 v h hh0
    .exact _c15 _E 30 e f g w o.1 l q.2 b p.2 v h hh0
    .obtain c|c:=c
     .exact _c0 _E 15 c l
     .obtain n|n|n:=n
      .exact _c15 _E 31 e f g k c l n q.2 b h hh0
      .exact _c16 _E 0 e f g k c l n aa q.2 b h
      .exact _c16 _E 1 e f g k c l n aa q.2 b h
    .exact _c16 _E 2 o.2 l b hh0
    .obtain c|c:=c
     .exact _c0 _E 15 c l
     .obtain n|n|n:=n
      .exact _c16 _E 3 e f g k c l n q.2 b h hh0
      .exact _c16 _E 4 e f g k c l n aa q.2 b h
      .exact _c16 _E 5 e f g k c l n aa q.2 b h
   .obtain c|c:=c
    .exact _c16 _E 6 e f g w o.2 c l ab r p.2 h hh0 hh1
    .obtain b|b|b|b|b|b|b|b|b|b|b|b:=b
     .exact _c16 _E 7 e f g w c l ab b r p.2 h hh0 hh1
     .exact _c14 _E 0 k o.1 b p.1 v
     .exact _c16 _E 8 e f g w c l ab b r p.2 h hh0 hh1
     .exact _c16 _E 9 e f g w o.1 l ab b r p.2 h hh0 hh1
     .exact _c16 _E 10 e f g w c l ab b r p.2 h hh0 hh1
     .exact _c16 _E 11 e f g w c l ab b r p.2 h hh0 hh1
     .exact _c16 _E 12 e f g w c l ab b r p.2 h hh0 hh1
     .exact _c16 _E 13 e f g w c l ab b r p.2 h hh0 hh1
     .exact _c16 _E 14 e f g w c l ab b r p.2 h hh0 hh1
     .exact _c16 _E 15 e f g w c l ab b r p.2 h hh0 hh1
     .exact _c16 _E 16 e f g w c l ab b r p.2 h hh0 hh1
     .exact _c16 _E 17 e f g w c l ab b r p.2 h hh0 hh1
 .obtain z|z:=z
  .obtain l|l|l:=l
   .obtain hh3|hh3:=lt_or_ge a 1
    .obtain hh4|hh4:=lt_or_ge (a+y+ρ-2*τ) 0
     .obtain hh5|hh5:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
      .obtain b|b|b|b|b|b|b|b|b|b|b|b:=b
       .exact _c16 _E 18 e f g k o.1 l b r h hh0 hh3
       .exact _c14 _E 0 k o.1 b p.1 v
       .exact _c16 _E 19 o.1 l x.2 b v hh5
       .exact _c16 _E 20 o.1 l x.2 b v hh5
       .exact _c16 _E 21 k o.1 l x.2 b p.1 v hh5
       .exact _c16 _E 22 k o.1 l x.2 b p.1 v hh5
       .exact _c16 _E 23 b hh4
       .obtain c|c:=c
        .exact _c16 _E 24 e f g k o.1 c l r h hh0 hh3
        .first
         | (clear*-e f ha ht mn hn ah mh yl yh yu dv d mi hh0 hh3 hh4 hh5 c l b ze;omega)
         | linarith only[e,f,f8,h,g,ac,o,c,l,b,ze,hh0,hh3,hh4,hh5]
         | (clear*-e f ha ht mn hn ah mh yl yh yu dv d mi hh0 hh3 hh4 hh5 c l b ze
            obtain hτ|hτ:=lt_or_ge (τ/2) 3 <;> omega)
       .exact _c16 _E 25 e f g k o.1 l x.2 b r p.2 v h hh5
       .exact _c16 _E 26 e f g k o.1 l x.2 b r v h hh5
       .exact _c16 _E 27 e f g k o.1 l x.2 b r v h hh5
       .exact _c16 _E 28 e f g k o.2 l x.2 b r h hh3 hh5
      .exact _c16 _E 29 x.1 hh4 hh5
     .obtain c|c:=c
      .exact _c16 _E 24 e f g k o.1 c l r h hh0 hh3
      .exact _c16 _E 30 e f g k c l r h hh0 hh3 hh4
    .obtain hh4|hh4:=lt_or_ge t 1
     .exact _c2 _E 3 k o.1 p.1 hh3 hh4
     .obtain hh5|hh5:=lt_or_ge ρ 0
      .obtain hh6|hh6:=lt_or_ge (ρ/2) 0
       .obtain hh7|hh7:=lt_or_ge (a%2) 1
        .obtain c|c:=c
         .exact _c16 _E 31 e f g k o.1 c l h hh0 hh7
         .obtain n|n|n:=n
          .exact _c17 _E 0 e f g k o.1 z n h hh0 hh5 hh7
          .exact _c17 _E 1 e f g k c z n h hh0 hh5 hh7
          .exact _c17 _E 2 e f g k c z n h hh0 hh5 hh7
        .obtain hh8|hh8:=lt_or_ge y 1
         .obtain hh9|hh9:=lt_or_ge t 2
          .exact _c17 _E 3 k o.1 l p.1 f8 hh5 hh9
          .obtain n|n|n:=n
           .first | linarith only[e,f,g,o,l,n,q,h,hh0,hh3,hh5] | (unfold ucQ76 ucQ at bad64;split_ifs at bad64 <;> omega)
           .exact _c17 _E 4 e f g k z n q.2 p.2 h hh0 hh8 hh9
           .exact _c17 _E 5 e f g k z n q.2 p.2 h hh0 hh8 hh9
         .obtain hh9|hh9:=lt_or_ge (t/2) 1
          .exact _c17 _E 6 k l af.2 p.1 f8 hh5 hh8 hh9
          .obtain hh10|hh10:=lt_or_ge ((a+y+ρ-2*τ)/2) 2
           .obtain c|c:=c
            .exact _c17 _E 7 c l x.2 hh10 hh5 hh8
            .exact _c2 _E 26 c hh8
           .obtain hh11|hh11:=lt_or_ge (2*a+5*ρ-2*τ) 1
            .exact _c17 _E 8 o.2 z x.1 f8 hh10 hh11
            .obtain c|c:=c
             .exact _c17 _E 9 e f g k c q.2 h hh0 hh11 hh8
             .exact _c2 _E 26 c hh8
       .exact _c2 _E 24 al.1 hh5 hh6
      .obtain b|b|b|b|b|b|b|b|b|b|b|b:=b
       .exact _c17 _E 10 e f g k o.1 q.2 b h hh0 hh3 hh5
       .exact _c13 _E 7 b hh4
       .exact _c17 _E 11 e f g k q.2 b p.2 h hh0 hh3 hh4 hh5
       .exact _c17 _E 12 o.1 b hh3 hh5
       .exact _c17 _E 13 e f g k o.2 q.2 b p.1 h hh0 hh3 hh5
       .exact _c17 _E 14 e f g k q.2 b p.2 h hh0 hh3 hh4 hh5
       .obtain c|c:=c
        .exact _c17 _E 15 e f g k o.1 c q.2 h hh0 hh3 hh5
        .exact _c17 _E 16 e f g k c q.2 b p.2 h hh0 hh4 hh5
       .obtain c|c:=c
        .exact _c17 _E 15 e f g k o.1 c q.2 h hh0 hh3 hh5
        .obtain hh8|hh8:=lt_or_ge (2*a+5*ρ-2*τ) 1
         .exact _c2 _E 22 l hh8
         .exact _c17 _E 17 e f g c q.2 b p.2 h hh3 hh4 hh5 hh8
       .exact _c17 _E 18 e f g k l q.2 b p.2 h hh3 hh4 hh5
       .obtain c|c:=c
        .exact _c17 _E 15 e f g k o.1 c q.2 h hh0 hh3 hh5
        .exact _c17 _E 19 e f g c q.2 b p.2 h hh0 hh3 hh4 hh5
       .obtain c|c:=c
        .exact _c17 _E 15 e f g k o.1 c q.2 h hh0 hh3 hh5
        .exact _c17 _E 20 e f g c q.2 b p.2 h hh0 hh3 hh4 hh5
       .obtain c|c:=c
        .exact _c17 _E 15 e f g k o.1 c q.2 h hh0 hh3 hh5
        .obtain n|n|n:=n
         .exact _c17 _E 21 e f g k c n q.2 b p.2 h hh4 hh5
         .exact _c17 _E 22 e f g k c n q.2 b p.2 h hh4 hh5
         .exact _c17 _E 23 e f g k c n q.2 b p.2 h hh4 hh5
   .obtain b|b|b|b|b|b|b|b|b|b|b|b:=b
    .exact _c0 _E 1 l b
    .exact _c14 _E 0 k o.1 b p.1 v
    .exact _c15 _E 22 w l b v
    .exact _c15 _E 23 w o.1 l b v
    .exact _c15 _E 24 k o.2 l b p.1 v
    .exact _c17 _E 24 k w o.1 l b p.1 v
    .obtain c|c:=c
     .exact _c0 _E 15 c l
     .obtain n|n|n:=n
      .exact _c17 _E 25 e f g k c l n q.2 b h hh0
      .exact _c17 _E 26 e f g k c l n q.2 b h hh0
      .exact _c17 _E 27 e f g k c l n q.2 b h hh0
    .obtain hh4|hh4:=lt_or_ge (τ/2) 1
     .exact _c2 _E 28 ac.2 l hh4
     .obtain c|c:=c
      .exact _c0 _E 15 c l
      .exact _c17 _E 28 e f g ac.1 k w c q.2 b r p.2 h hh4
    .obtain c|c:=c
     .exact _c0 _E 15 c l
     .exact _c17 _E 29 e f g k c z l q.2 b r p.2 h
    .obtain c|c:=c
     .exact _c0 _E 15 c l
     .obtain n|n|n:=n
      .exact _c17 _E 30 e f g k c z l n q.2 b h
      .exact _c17 _E 31 e f g k c l n q.2 b h hh0
      .exact _c18 _E 0 e f g k c l n q.2 b h hh0
    .exact _c18 _E 1 e f g k w o.2 l q.2 b h
    .obtain c|c:=c
     .exact _c0 _E 15 c l
     .obtain n|n|n:=n
      .exact _c18 _E 2 e f g k c l n q.2 b r h
      .exact _c18 _E 3 e f g k c l n q.2 r h hh0
      .exact _c18 _E 4 e f g k c l n q.2 r h hh0
   .obtain hh3|hh3:=lt_or_ge (t+4*τ-y) 1
    .exact _c18 _E 5 e f g k w o.1 l r p.1 h hh0 hh3
    .obtain hh4|hh4:=lt_or_ge (a+y+ρ-2*τ) 0
     .obtain hh5|hh5:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
      .obtain b|b|b|b|b|b|b|b|b|b|b|b:=b
       .exact _c18 _E 6 e f g k w o.1 l b r h hh0
       .exact _c14 _E 0 k o.1 b p.1 v
       .exact _c18 _E 7 w o.1 x.2 b v hh5
       .exact _c18 _E 8 w o.1 x.2 b v hh5
       .exact _c18 _E 9 b hh3
       .exact _c18 _E 10 k w o.1 x.2 b p.1 v hh5
       .exact _c16 _E 23 b hh4
       .obtain hh7|hh7:=lt_or_ge ρ 1
        .exact _c18 _E 11 e f g k w o.1 l r h hh0 hh7
        .obtain c|c:=c
         .exact _c18 _E 12 e f g k o.1 c q.2 v h hh0 hh7
         .exact _c18 _E 13 e f g k w c b r p.2 v h hh7
       .exact _c18 _E 14 e f g k w o.1 x.2 b r p.2 v h hh5
       .exact _c18 _E 15 e f g k w o.1 x.2 b r v h hh5
       .exact _c18 _E 16 e f g k w o.1 x.2 b r v h hh5
       .exact _c18 _E 17 e f g k w o.2 l x.2 b r h hh5
      .exact _c16 _E 29 x.1 hh4 hh5
     .obtain c|c:=c
      .exact _c18 _E 18 e f g k w o.1 c l r h hh0
      .exact _c18 _E 19 e f g k c l r p.2 h hh0 hh3 hh4
  .obtain hh2|hh2:=lt_or_ge (t+4*τ-y) 1
   .exact _c18 _E 20 e f g k w o.1 z r p.1 h hh0 hh2
   .obtain hh3|hh3:=lt_or_ge (a+y+ρ-2*τ) 0
    .obtain hh4|hh4:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
     .obtain b|b|b|b|b|b|b|b|b|b|b|b:=b
      .exact _c18 _E 21 e f g k w o.1 x.2 b r h hh0 hh4
      .exact _c14 _E 0 k o.1 b p.1 v
      .exact _c18 _E 7 w o.1 x.2 b v hh4
      .exact _c18 _E 8 w o.1 x.2 b v hh4
      .exact _c18 _E 9 b hh2
      .exact _c18 _E 10 k w o.1 x.2 b p.1 v hh4
      .exact _c16 _E 23 b hh3
      .obtain hh6|hh6:=lt_or_ge ρ 1
       .exact _c18 _E 22 e f g w o.1 z x.2 q.2 b p.2 h hh4 hh6
       .obtain c|c:=c
        .exact _c18 _E 12 e f g k o.1 c q.2 v h hh0 hh6
        .exact _c18 _E 13 e f g k w c b r p.2 v h hh6
      .exact _c18 _E 14 e f g k w o.1 x.2 b r p.2 v h hh4
      .exact _c18 _E 15 e f g k w o.1 x.2 b r v h hh4
      .exact _c18 _E 16 e f g k w o.1 x.2 b r v h hh4
      .exact _c18 _E 23 e f g k o.2 z x.2 q.2 b r h hh4
     .exact _c16 _E 29 x.1 hh3 hh4
    .obtain c|c:=c
     .exact _c18 _E 24 e f g k w o.1 c z r h hh0
     .obtain l|l|l:=l
      .obtain hh6|hh6:=lt_or_ge a 1
       .exact _c18 _E 25 e f g k c r p.2 h hh0 hh2 hh3 hh6
       .obtain ad|ad|ad|ad|ad:=ad
        .exact _c18 _E 26 e f g k c z ad q.2 h hh0 hh3
        .exact _c18 _E 27 e f g k o.1 z ad q.2 h hh0 hh6
        .obtain hh8|hh8:=lt_or_ge t 1
         .exact _c2 _E 3 k o.1 p.1 hh6 hh8
         .exact _c18 _E 28 e f g c z ad q.2 p.2 h hh0 hh3 hh8
        .obtain hh8|hh8:=lt_or_ge (t+4*τ-y) 2
         .exact _c18 _E 29 e f g o.1 z ad q.2 p.1 h hh0 hh6 hh8
         .obtain hh9|hh9:=lt_or_ge t 1
          .exact _c2 _E 3 k o.1 p.1 hh6 hh9
          .obtain hh10|hh10:=lt_or_ge τ 1
           .exact _c18 _E 30 e f g c z l q.2 p.2 h hh0 hh10 hh9
           .exact _c18 _E 31 e f g c z ad q.2 h hh0 hh10 hh3
        .exact _c19 _E 0 e f g c z ad l q.2 h hh0 hh3
      .exact _c19 _E 1 e f g k c z l q.2 h hh0 hh3
      .exact _c18 _E 19 e f g k c l r p.2 h hh0 hh2 hh3
lemma uBYi76{j:ℕ}(b:j=1) :
 uAC676 ⟨316136,1470912,0,315511,-1472734,5000,1562000⟩ rateTwoJ176 2 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info;have cap:=s.kind
 interval_cases k
 .have v:=uDJg76 s div info b
  norm_num[rateTwoJ176,Rate.pen,Rate.node,Mix.eval] at v ⊢;linarith only[v]
 .have v:=uDJh76 s div info b
  norm_num[rateTwoJ176,Rate.pen,Rate.node,Mix.eval] at v ⊢;linarith only[v]
 .have v:=uDJi76 s div info b
  by_cases c:(1:ℤ)<=a <;> norm_num[rateTwoJ176,Rate.pen,Rate.node,Mix.eval,c] at v ⊢ <;> linarith only[v]
 .have v:=uDJj76 s div info b
  norm_num[rateTwoJ176,Rate.pen,Rate.node,Mix.eval] at v ⊢;linarith only[v]
 .have v:=uDJk76 s div info b
  norm_num[rateTwoJ176,Rate.pen,Rate.node,Mix.eval] at v ⊢;linarith only[v]
def rateOneBoost76:Rate:=⟨6291243,3014490,3936928,979588,56791,271000,224671⟩
private lemma uDJbBoost76{j:ℕ}{a H ρ τ y t φ i m:ℤ}(s:Site 0 5 a H ρ τ y t φ i m)(dv:(1:ℤ)∣τ)(ac:EarlyInfo68 j a ρ τ y t φ)(ai:True) :
 0<=315536*((8*a+20*ρ-8*τ))+1475712*(H)-193351*(y)-1493322*(τ)+2782709*((ucQ76 1 τ))+56791*(i)+224671*(m)-979588*((a%2))+6291243:=by
 let _E:List Int:=[τ,a,y,ρ,H,a % 2,i,m,0,0,0,0,0,ucQ76 1 τ];have ha:=s.ha;have mn:=s.mn;have hn:=s.nn;have mh:=s.low (by decide)
 have p:=s.node (by decide)
 obtain ⟨d,pol⟩:=s.z rfl;have w (h:0<τ):=s.uv5 (by decide) h
 norm_num[ubQ.uhx,ubQ.ufX] at w;have f0:=_bfF0 a ρ τ;have f1:=_bfF1 a y ρ τ;have n:=_bfF4 a;have v:=_bfF5 ha;have f7:0<=a:=ha;have g:0<=i:=hn;have f:0<=m:=mn;have ad:=_bfDiv2 τ;have ae:=_bfDiv2 ρ;have k:0<=H+1:=by clear*-mh;omega
 have o:0<=(8*a+20*ρ-8*τ)+12:=by clear*-d;omega
 have q:=_bfQ10 τ;have r:=_bfQ11 τ;have l:0<=y/\0<=1-y:=by clear*-p;split_ifs at p <;> omega
 have b:0 <= -τ /\ 0 <=-y\/0 <= τ-1/\0<=y-1:=by clear*-p;split_ifs at p <;> omega
 have af:0 <= -τ \/ 0<=(8*a+20*ρ-8*τ)+4*H-4*a+16\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+13\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+20:=by clear*-w;omega
 have ag:0 <= τ-1\/0<=(8*a+20*ρ-8*τ)-a+13:=by clear*-pol;omega
 have c:0 <= -τ \/ 0<=(8*a+20*ρ-8*τ)-a\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(16):=by clear*-pol;omega
 have ah:=_bfQ10 τ;have aa:=_bfEq0' s.intt;have ab:0 <= τ:=by exact s.ht
 have x:=_bfQ12 s.ht
 by_contra! bad64
 have e:0 <=-1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)-193351*(y)-1493322*(τ)+2782709*((ucQ76 1 τ))+56791*(i)+224671*(m)-979588*((a%2))+6291243):=by clear*-bad64;omega
 obtain b|b:=b
 .exact _c19 _E 2 e f k o q b.1 b.2 n.2 g
 .obtain hh1|hh1:=lt_or_ge ρ 0
  .obtain c|c|c:=c
   .exact _c0 _E 1 b.1 c
   .exact _c19 _E 3 e f k q r l.2 c n.2 g hh1
   .first | linarith only[e,f,o,q,l,b,c,n,g,hh1] | (unfold ucQ76 ucQ at bad64;split_ifs at bad64 <;> omega)
  .rcases x with u|u|u
   .exact _c19 _E 4 e f k r l.2 n.1 v g hh1 u
   .exact _c19 _E 5 e f k o r l.2 v g hh1 u
   .exact _c19 _E 6 e f k o l.2 n.1 v g hh1 u
private lemma uDJcBoost76{j:ℕ}{a H ρ τ y t φ i m:ℤ}(s:Site 1 5 a H ρ τ y t φ i m)(dv:(1:ℤ)∣τ)(ag:EarlyInfo68 j a ρ τ y t φ)(ak:True) :
 0<=315536*((8*a+20*ρ-8*τ))+1475712*(H)-193351*(y)-1493322*(τ)+2782709*((ucQ76 1 τ))+56791*(i)+224671*(m)-979588*((a%2))+3014490:=by
 let _E:List Int:=[τ,a,y,ρ,H,a % 2,i,m,t,0,0,0,0,ucQ76 1 τ,a / 2];have ha:=s.ha;have ht:=s.ht;have mn:=s.mn;have hn:=s.nn;have ac:=s.intt;have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl;have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num[ubQ.uhx,ubQ.ufX] at hp;have f0:=_bfF0 a ρ τ;have f1:=_bfF1 a y ρ τ;have f2:=_bfF2 a ρ τ;have r:=_bfF3 a;have c:=_bfF4 a;have f5:=_bfF5 ha;have v:0<=2*t-a-H-y/\0 <=-(2*t-a-H-y):=by clear*-ac;omega
 have f7:0<=a:=ha;have f8:0 <= τ:=ht;have k:0<=i:=hn;have f:0<=m:=mn;have ah:=_bfDiv2 τ;have n:0<=H+1:=by clear*-mh;omega
 have ab:0<=(8*a+20*ρ-8*τ)+8:=by clear*-d;omega
 have p:=_bfQ10 τ;have aa:=_bfQ11 τ;have x:0<=1-τ \/ 0 <= τ-3\/0<=(ucQ76 1 τ)-τ:=by clear*-;unfold ucQ76 ucQ;split_ifs <;> omega
 have q:0<=y/\0<=1-y:=by clear*-hy;split_ifs at hy <;> omega
 have b:0 <= -τ /\ 0 <=-y\/0 <= τ-1/\0<=y-1:=by clear*-hy;split_ifs at hy <;> omega
 have ai:0 <= -τ \/ 0<=(8*a+20*ρ-8*τ)+4*H-4*a+12\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+11\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+15:=by clear*-hp;omega
 have w:0 <= τ-1\/0<=(8*a+20*ρ-8*τ)-a+11:=by clear*-pol;omega
 have z:0 <= -τ \/ 0<=(8*a+20*ρ-8*τ)-a\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(12):=by clear*-pol;omega
 have g:0<=(8*a+20*ρ-8*τ)+7\/0<=H-a-1/\0 <= τ-1:=by clear*-d pos;omega
 have l:0<=(8*a+20*ρ-8*τ)-(-3)\/0<=(-5)-(8*a+20*ρ-8*τ)\/0 <= τ-(1)\/0<=(-1)-τ \/ 0<=a-(8)\/0<=(6)-a\/0<=H-5:=by clear*-first;omega
 have aj:=_bfQ10 τ;have ae:=_bfEq0' s.intt;have af:0 <= τ:=by exact s.ht
 have ad:=_bfQ12 s.ht
 by_contra! bad64
 have e:0 <=-1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)-193351*(y)-1493322*(τ)+2782709*((ucQ76 1 τ))+56791*(i)+224671*(m)-979588*((a%2))+3014490):=by clear*-bad64;omega
 obtain b|b:=b
 .obtain g|g:=g
  .obtain hh2|hh2:=lt_or_ge H 0
   .obtain hh3|hh3:=lt_or_ge t 0
    .exact _c0 _E 4 n q.1 v.1 f7 hh3
    .obtain hh4|hh4:=lt_or_ge (a/2) 1
     .obtain hh5|hh5:=lt_or_ge ρ 0
      .exact _c0 _E 5 g r.1 c.2 f8 hh4 hh5
      .exact _c19 _E 7 e f n p b.1 b.2 c.2 f7 k hh5
     .obtain hh5|hh5:=lt_or_ge t 1
      .exact _c0 _E 7 n q.1 r.2 c.1 v.1 hh4 hh5
      .obtain hh6|hh6:=lt_or_ge (a/2) 2
       .obtain hh7|hh7:=lt_or_ge (2*a+5*ρ-2*τ) 0
        .obtain hh8|hh8:=lt_or_ge ρ (-1)
         .exact _c0 _E 8 g r.1 c.2 f8 hh6 hh8
         .exact _c19 _E 8 e f n p b.1 b.2 r.2 c.1 k hh4 hh8
        .exact _c19 _E 9 e f n p b.1 b.2 c.2 k hh7
       .obtain hh7|hh7:=lt_or_ge t 2
        .exact _c0 _E 11 n q.1 r.2 c.1 v.1 hh6 hh7
        .obtain hh8|hh8:=lt_or_ge (a/2) 3
         .obtain hh9|hh9:=lt_or_ge (2*a+5*ρ-2*τ) 0
          .obtain hh10|hh10:=lt_or_ge ρ (-2)
           .exact _c0 _E 12 g r.1 c.2 f8 hh10 hh8
           .exact _c19 _E 10 e f p b.1 b.2 r.2 v.2 k hh10 hh2 hh6 hh7
          .exact _c19 _E 9 e f n p b.1 b.2 c.2 k hh9
         .obtain hh9|hh9:=lt_or_ge t 3
          .exact _c0 _E 14 n q.1 r.2 c.1 v.1 hh8 hh9
          .obtain w|w:=w
           .exact _c0 _E 15 b.1 w
           .obtain hh11|hh11:=lt_or_ge (2*a+5*ρ-2*τ) 0
            .obtain l|l|l|l|l|l|l:=l
             .exact _c0 _E 16 l hh11
             .exact _c0 _E 17 b.2 w l v.2 hh2 hh9
             .exact _c0 _E 15 b.1 l
             .exact _c0 _E 18 l f8
             .exact _c0 _E 19 w l hh11
             .exact _c0 _E 20 b.2 l v.2 hh2 hh9
             .exact _c0 _E 21 l hh2
            .exact _c19 _E 9 e f n p b.1 b.2 c.2 k hh11
   .obtain hh3|hh3:=lt_or_ge t 1
    .exact _c19 _E 11 e f p q.1 b.1 g f5 v.1 k hh2 hh3
    .obtain hh4|hh4:=lt_or_ge (a/2) 1
     .exact _c19 _E 12 e f p b.1 b.2 g r.1 c.2 v.2 k hh3 hh4
     .obtain hh5|hh5:=lt_or_ge ρ (-1)
      .obtain w|w:=w
       .exact _c0 _E 15 b.1 w
       .obtain hh7|hh7:=lt_or_ge (a/2) 2
        .exact _c0 _E 24 g r.1 c.2 f8 hh5 hh7
        .exact _c19 _E 13 e f p b.1 b.2 w r.2 c.2 k hh2 hh7
      .exact _c19 _E 14 e f p b.1 b.2 r.2 c.1 k hh2 hh4 hh5
  .exact _c0 _E 15 b.1 g.2
 .obtain g|g:=g
  .obtain hh2|hh2:=lt_or_ge t 1
   .obtain hh3|hh3:=lt_or_ge (2*a+5*ρ-2*τ) (-1)
    .exact _c0 _E 27 g hh3
    .obtain hh4|hh4:=lt_or_ge ρ 1
     .exact _c0 _E 28 n b.1 b.2 g v.1 hh2 hh4
     .exact _c19 _E 15 e f n aa q.2 g f5 f7 k hh4
   .obtain hh3|hh3:=lt_or_ge (2*a+5*ρ-2*τ) (-1)
    .exact _c0 _E 27 g hh3
    .obtain hh4|hh4:=lt_or_ge (a+y+ρ-2*τ) 0
     .obtain x|x|x:=x
      .exact _c19 _E 16 e f p x b.2 f5 v.2 k hh2 hh3 hh4
      .exact _c19 _E 17 e f n aa x q.2 c.2 k hh3
      .exact _c19 _E 18 e f n x q.2 b.1 c.2 k hh3
     .obtain hh5|hh5:=lt_or_ge ρ 0
      .obtain z|z|z:=z
       .exact _c0 _E 1 b.1 z
       .exact _c19 _E 19 e f n p aa q.2 z c.2 k hh5
       .first | linarith only[e,f,p,q,b,z,c,k,hh3,hh5] | (unfold ucQ76 ucQ at bad64;split_ifs at bad64 <;> omega)
      .exact _c19 _E 20 e f aa q.2 c.2 f5 v.2 k hh2 hh4 hh5
  .exact _c19 _E 21 e f ab p aa q.2 g.1 f5 f7 k
private lemma uDJdBoost76{j:ℕ}{a H ρ τ y t φ i m:ℤ}(s:Site 2 5 a H ρ τ y t φ i m)(dv:(1:ℤ)∣τ)(ac:EarlyInfo68 j a ρ τ y t φ)(ae:True) :
 0<=315536*((8*a+20*ρ-8*τ))+1475712*(H)-193351*(y)-1493322*(τ)+2782709*((ucQ76 1 τ))+56791*(i)+224671*(m)-979588*((a%2))-271000*(if (1:ℤ)<=a then (1:ℤ) else 0)+0:=by
 have ha:=s.ha;have mn:=s.mn;have hn:=s.nn;have mh:=s.mid (by decide)
 have x:=s.node (by decide)
 obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl;have hp:=s.umi;have f0:=_bfF0 a ρ τ;have f2:=_bfF2 a ρ τ;have f3:=_bfF3 a;have p:=_bfF4 a;have f5:=_bfF5 ha;have z:0<=a:=ha;have f:0<=i:=hn;have e:0<=m:=mn;have k:0<=H:=by clear*-mh;omega
 have r:0<=(8*a+20*ρ-8*τ):=by clear*-d;omega
 have l:=_bfQ10 τ;have v:=_bfQ11 τ;have n:0<=y/\0<=1-y:=by clear*-x;split_ifs at x <;> omega
 have b:0 <= -τ /\ 0 <=-y\/0 <= τ-1/\0<=y-1:=by clear*-x;split_ifs at x <;> omega
 have g:0 <= -τ \/ 0<=(8*a+20*ρ-8*τ)+4*H-4*a+(-4)\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+3\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+5:=by clear*-hp;omega
 have q:0<=(8*a+20*ρ-8*τ)-a+0\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(-4):=by clear*-pol;omega
 have h:0 <=-a/\0 <=-(if (1:ℤ)<=a then (1:ℤ) else 0)\/0<=a-1/\0<=(if (1:ℤ)<=a then (1:ℤ) else 0)-1/\0<=1-(if (1:ℤ)<=a then (1:ℤ) else 0):=by split_ifs <;> omega
 have o:0<=1-(if (1:ℤ)<=a then (1:ℤ) else 0):=by split_ifs <;> omega
 have ad:=_bfQ10 τ;have w:=_bfEq0' s.intt;have aa:0 <= τ:=by exact s.ht
 have ab:=_bfQ12 s.ht
 by_contra! bad64
 have c:0 <=-1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)-193351*(y)-1493322*(τ)+2782709*((ucQ76 1 τ))+56791*(i)+224671*(m)-979588*((a%2))-271000*(if (1:ℤ)<=a then (1:ℤ) else 0)+0):=by clear*-bad64;omega
 obtain h|h:=h
 .obtain b|b:=b
  .linarith only[c,e,k,r,l,b,h,f5,f]
  .obtain g|g|g|g:=g
   .exact _c0 [τ] 1 b.1 g
   .obtain hh3|hh3:=lt_or_ge ρ 1
    .linarith only[r,b,h,hh3]
    .linarith only[c,e,k,r,v,n,h,f5,z,f,hh3]
   .linarith only[c,e,k,l,n,b,g,h,p,z,f]
   .linarith only[c,e,k,l,n,b,g,h,p,z,f]
 .obtain b|b:=b
  .obtain q|q:=q
   .obtain hh3|hh3:=lt_or_ge t 1
    .linarith only[w,k,n,h,hh3]
    .obtain hh4|hh4:=lt_or_ge ρ 0
     .obtain hh5|hh5:=lt_or_ge t 2
      .exact _c1 [τ,a,y,ρ,H,0,0,0,t] 4 w.1 aa k r n.1 hh4 hh5
      .obtain hh6|hh6:=lt_or_ge (a/2) 2
       .linarith only[c,e,w,r,l,b,o,f3,p,f,hh5,hh6]
       .linarith only[c,e,k,l,b,q,o,f3,p,f,hh6]
     .linarith only[c,e,k,l,b,h,o,p,f,hh4]
   .linarith only[c,e,k,l,b,q,h,o,p,f]
  .obtain q|q:=q
   .obtain g|g|g|g:=g
    .exact _c0 [τ] 1 b.1 g
    .obtain hh4|hh4:=lt_or_ge H 2
     .obtain hh5|hh5:=lt_or_ge t 2
      .obtain hh6|hh6:=lt_or_ge (a%2) 1
       .linarith only[c,e,k,l,v,n,g,h,o,f,hh6]
       .obtain hh7|hh7:=lt_or_ge ρ 1
        .exact _c1 [τ,a,y,ρ,H,0,0,0,t] 5 w.1 k b.1 b.2 q hh5 hh7
        .linarith only[c,e,k,r,v,n,h,o,p,f,hh7]
      .linarith only[c,e,w,l,v,n,g,o,p,f,hh4,hh5]
     .first | linarith only[c,e,r,l,v,n,o,p,f,hh4] | (unfold ucQ76 ucQ at bad64;split_ifs at bad64 <;> omega)
    .linarith only[c,e,k,l,n,b,g,h,o,p,f]
    .linarith only[c,e,k,l,n,b,g,h,o,p,f]
   .obtain hh3|hh3:=lt_or_ge H 2
    .obtain hh4|hh4:=lt_or_ge t 2
     .obtain hh5|hh5:=lt_or_ge (a%2) 1
      .linarith only[c,e,k,l,v,n,q,h,o,f,hh5]
      .obtain hh6|hh6:=lt_or_ge ρ 1
       .linarith only[c,e,l,n,b,q,o,p,f,hh3,hh6]
       .linarith only[c,e,k,r,v,n,h,o,p,f,hh6]
     .linarith only[c,e,w,l,v,n,q,o,p,f,hh3,hh4]
    .first | linarith only[c,e,r,l,v,n,o,p,f,hh3] | (unfold ucQ76 ucQ at bad64;split_ifs at bad64 <;> (first | omega | (obtain ht|ht:=lt_or_ge t 3 <;> omega)))
private lemma uDJeBoost76{j:ℕ}{a H ρ τ y t φ i m:ℤ}(s:Site 3 5 a H ρ τ y t φ i m)(dv:(1:ℤ)∣τ)(ac:EarlyInfo68 j a ρ τ y t φ)(ae:True) :
 0<=315536*((8*a+20*ρ-8*τ))+1475712*(H)-193351*(y)-1493322*(τ)+2782709*((ucQ76 1 τ))+56791*(i)+224671*(m)-979588*((a%2))-3936928:=by
 let _E:List Int:=[τ,a,y,ρ,H,a % 2,i,m,t,0,0,0,0,ucQ76 1 τ];have ha:=s.ha;have mn:=s.mn;have hn:=s.nn;have mh:=s.mid (by decide)
 have n:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl;have f0:=_bfF0 a ρ τ;have k:=_bfF4 a;have f5:=_bfF5 ha;have l:0<=i:=hn;have h:0<=m:=mn;have o:0<=H:=by clear*-mh;omega
 have f:0<=(8*a+20*ρ-8*τ)-16:=by clear*-d;omega
 have x:=_bfQ10 τ;have v:=_bfQ11 τ;have e:0<=1-τ \/ 0 <= τ-3\/0<=(ucQ76 1 τ)-τ:=by clear*-;unfold ucQ76 ucQ;split_ifs <;> omega
 have p:0<=y/\0<=1-y:=by clear*-n;split_ifs at n <;> omega
 have c:0 <= -τ /\ 0 <=-y\/0 <= τ-1/\0<=y-1:=by clear*-n;split_ifs at n <;> omega
 have r:0<=a-1/\0 <=-(a-1):=by clear*-sim;omega
 have ad:=_bfQ10 τ;have w:=_bfEq0' s.intt;have ab:0 <= τ:=by exact s.ht
 have b:0 <= -τ \/ 0 <= τ-2\/0 <= -ρ \/ 0 <= ρ-2\/0<=H-1:=by
  obtain ⟨θ,γ,u,B⟩:=s.node63 (by decide)
  have wr:=B.middle_wronskian_contact;norm_num[ubQ.uhx] at wr;have eq:=B.wronskian_order;have af:=B.middle_high_odd_contact (by decide)
  by_contra! q
  have sy:y=1:=n.trans (if_pos (by omega))
  have hu:u<0:=by omega
  have z:=(B.unique_minimum_contact (a+3+y+4*ρ-8*τ)
    (Or.inr (Or.inr ⟨rfl,by omega,by omega⟩))).1
  norm_num[ubQ.ufX] at z;omega
 have aa:=_bfQ12 s.ht
 by_contra! bad64
 have g:0 <=-1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)-193351*(y)-1493322*(τ)+2782709*((ucQ76 1 τ))+56791*(i)+224671*(m)-979588*((a%2))-3936928):=by clear*-bad64;omega
 obtain c|c:=c
 .exact _c19 _E 22 g h o f x c.1 c.2 k.2 l
 .obtain b|b|b|b|b:=b
  .exact _c0 _E 15 b c.1
  .obtain e|e|e:=e
   .exact _c1 _E 7 b e
   .exact _c19 _E 23 g h o f v e p.2 k.2 l
   .exact _c19 _E 24 g h b o f e p.2 k.2 l
  .exact _c1 _E 10 b f c.1 r.2
  .exact _c19 _E 25 g h b o f v p.2 r.1 k.2 l
  .obtain hh2|hh2:=lt_or_ge t 2
   .exact _c1 _E 12 w.1 b c.2 r.1 hh2
   .exact _c19 _E 26 g h w.2 f x v p.2 r.2 k.2 l hh2
private lemma uDJfBoost76{j:ℕ}{a H ρ τ y t φ i m:ℤ}(s:Site 4 5 a H ρ τ y t φ i m)(dv:(1:ℤ)∣τ)(ai:EarlyInfo68 j a ρ τ y t φ)(al:True) :
 0<=315536*((8*a+20*ρ-8*τ))+1475712*(H)-193351*(y)-1493322*(τ)+2782709*((ucQ76 1 τ))+56791*(i)+224671*(m)-979588*((a%2))+0:=by
 let _E:List Int:=[τ,a,y,ρ,H,a % 2,i,m,t,0,0,0,0,ucQ76 1 τ,a / 2,0,0,ρ / 2];have ha:=s.ha;have mn:=s.mn;have hn:=s.nn;have af:=s.intt;have mh:=s.mid (by decide)
 have ae:=s.uuO;obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl;obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl;have f0:=_bfF0 a ρ τ;have f1:=_bfF1 a y ρ τ;have f2:=_bfF2 a ρ τ;have f3:=_bfF3 a;have l:=_bfF4 a;have z:=_bfF5 ha;have q:0<=2*t-a-H-y/\0 <=-(2*t-a-H-y):=by clear*-af;omega
 have f7:0<=a:=ha;have e:0<=i:=hn;have c:0<=m:=mn;have aj:=_bfDiv2 τ;have ac:=_bfDiv2 ρ;have h:0<=H:=by clear*-mh;omega
 have x:0<=(8*a+20*ρ-8*τ):=by clear*-d;omega
 have k:=_bfQ10 τ;have ad:=_bfQ11 τ;have o:0<=1-τ \/ 0 <= τ-3\/0<=(ucQ76 1 τ)-τ:=by clear*-;unfold ucQ76 ucQ;split_ifs <;> omega
 have r:0<=y/\0<=1-y:=by clear*-yl yh;omega
 have v:0 <= -τ \/ 0 <=-y:=by clear*-yu;omega
 have f:0 <= τ-1\/0 <=-(a%2)\/0<=(8*a+20*ρ-8*τ)-1:=by have ab:=s.ht;clear*-do0 ab;omega
 have p:0<=(8*a+20*ρ-8*τ)-a+3*y\/0<=(8*a+20*ρ-8*τ)-4*a+4*H:=by clear*-pol;omega
 have w:0 <= -τ \/ 0<=(8*a+20*ρ-8*τ)-1\/0 <=-(a%2)\/0 <= -ρ-2/\0<=3*a-8*τ:=by clear*-pos d;omega
 have n:0<=(8*a+20*ρ-8*τ)-1\/0 <= τ-1\/0 <=-a:=by have ab:=s.ht;clear*-d e0 ab;omega
 have g:0<=(8*a+20*ρ-8*τ)+4*H-4*a-4*y\/0<=(8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H\/0<=(8*a+20*ρ-8*τ)+5*y-3*a-32*τ:=by clear*-ae;omega
 have ak:=_bfQ10 τ;have ah:=_bfEq0' s.intt;have aa:0 <= τ:=by exact s.ht
 have ag:=_bfQ12 s.ht
 by_contra! bad64
 have b:0 <=-1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)-193351*(y)-1493322*(τ)+2782709*((ucQ76 1 τ))+56791*(i)+224671*(m)-979588*((a%2))+0):=by clear*-bad64;omega
 obtain hh0|hh0:=lt_or_ge y 1
 .obtain hh1|hh1:=lt_or_ge (a+y+ρ-2*τ) 0
  .obtain hh2|hh2:=lt_or_ge τ 1
   .exact _c19 _E 27 b c h x k r.1 z e hh1 hh2
   .obtain hh3|hh3:=lt_or_ge ρ 1
    .obtain p|p:=p
     .obtain o|o|o:=o
      .exact _c1 _E 15 o r.1 p hh1 hh3
      .exact _c19 _E 28 b c h x ad o l.2 e hh0
      .exact _c19 _E 29 b c h x o l.2 e hh0 hh2
     .obtain w|w|w|w:=w
      .exact _c1 _E 18 w hh2
      .obtain o|o|o:=o
       .exact _c1 _E 19 o r.1 w hh1 hh3
       .exact _c19 _E 30 b c h ad o w l.2 e hh0
       .exact _c19 _E 31 b c h o w l.2 e hh0 hh2
      .first | linarith only[b,c,x,k,p,w,e,hh0,hh2,hh3] | (unfold ucQ76 ucQ at bad64;split_ifs at bad64 <;> omega)
      .exact _c1 _E 22 x r.1 w.2 hh1
    .exact _c20 _E 0 b c h x ad z f7 e hh0 hh3
  .obtain p|p:=p
   .obtain f|f|f:=f
    .obtain g|g|g:=g
     .exact _c20 _E 1 b c h k f g l.2 e hh0 hh1
     .exact _c20 _E 2 b c h k f g l.2 e hh0 hh1
     .exact _c20 _E 3 b c h k f g l.2 e hh0 hh1
    .obtain n|n|n:=n
     .obtain g|g|g:=g
      .exact _c20 _E 4 b c h k f n g e hh0 hh1
      .exact _c20 _E 5 b c h k f n g e hh0 hh1
      .exact _c20 _E 6 b c h k f n g e hh0 hh1
     .obtain g|g|g:=g
      .exact _c20 _E 7 b c h k f n g e hh0 hh1
      .exact _c20 _E 8 b c h k f n g e hh0 hh1
      .exact _c20 _E 9 b c h k f n g e hh0 hh1
     .exact _c20 _E 10 b c h x k f n e hh0 hh1
    .obtain hh4|hh4:=lt_or_ge a 1
     .exact _c20 _E 11 b c h k f z e hh0 hh1 hh4
     .obtain hh5|hh5:=lt_or_ge t 1
      .exact _c2 _E 3 h r.1 q.1 hh4 hh5
      .obtain hh6|hh6:=lt_or_ge τ 1
       .obtain g|g|g:=g
        .exact _c20 _E 12 b c k p g l.2 q.2 e hh0 hh5 hh6
        .obtain hh8|hh8:=lt_or_ge (a/2) 1
         .exact _c20 _E 13 b c k f f3.1 l.2 q.2 e hh0 hh5 hh6 hh8
         .obtain hh9|hh9:=lt_or_ge (ρ/2) 0
          .obtain hh10|hh10:=lt_or_ge t 2
           .exact _c2 _E 6 aa ac.2 h r.1 f q.1 hh10 hh9
           .exact _c20 _E 14 b c h k p l.2 q.2 e hh0 hh10 hh6
          .exact _c20 _E 15 b c ac.1 h k f3.2 l.1 e hh0 hh6 hh8 hh9
        .exact _c20 _E 16 b c aa h k g l.2 q.2 e hh0 hh5
       .obtain g|g|g:=g
        .exact _c20 _E 17 b c h k g l.2 e hh0 hh1 hh6
        .exact _c20 _E 18 b c h k g l.2 e hh0 hh1 hh6
        .exact _c20 _E 19 b c h k g l.2 e hh0 hh1 hh6
   .obtain f|f|f:=f
    .exact _c20 _E 20 b c h k f p l.2 e hh0 hh1
    .exact _c20 _E 21 b c h x k f p e hh0 hh1
    .obtain hh4|hh4:=lt_or_ge a 1
     .exact _c20 _E 11 b c h k f z e hh0 hh1 hh4
     .obtain hh5|hh5:=lt_or_ge t 1
      .exact _c2 _E 3 h r.1 q.1 hh4 hh5
      .obtain hh6|hh6:=lt_or_ge τ 1
       .exact _c20 _E 22 b c k f p l.2 q.2 e hh0 hh5 hh6
       .exact _c20 _E 23 b c h k p l.2 e hh0 hh1 hh6
 .obtain hh1|hh1:=lt_or_ge t 1
  .exact _c2 _E 17 h q.1 f7 hh0 hh1
  .obtain v|v:=v
   .obtain f|f|f:=f
    .exact _c0 _E 15 v f
    .obtain n|n|n:=n
     .exact _c20 _E 24 b c h k r.2 v f n e
     .exact _c0 _E 15 v n
     .exact _c20 _E 25 b c x k r.2 v f n q.2 e hh1
    .obtain hh4|hh4:=lt_or_ge (a+y+ρ-2*τ) 2
     .exact _c20 _E 26 b c k v f z q.2 e hh0 hh1 hh4
     .obtain hh5|hh5:=lt_or_ge ρ 0
      .obtain hh6|hh6:=lt_or_ge (ρ/2) 0
       .obtain hh7|hh7:=lt_or_ge a 3
        .exact _c2 _E 21 aa f hh5 hh7
        .obtain hh8|hh8:=lt_or_ge (2*a+5*ρ-2*τ) 1
         .exact _c2 _E 22 f hh8
         .exact _c20 _E 27 b c h k r.2 v l.2 e hh8
       .exact _c2 _E 24 ac.1 hh5 hh6
      .exact _c20 _E 28 b c k r.2 v l.2 q.2 f7 e hh1 hh5
   .exact _c2 _E 26 v hh0
lemma uBYhBoost76{j:ℕ}(b:True) :
 uAC676 ⟨315536,1475712,0,-193351,-1493322,2782709,0⟩ rateOneBoost76 1 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info;have cap:=s.kind
 interval_cases k
 .have v:=uDJbBoost76 s div info b
  norm_num[rateOneBoost76,Rate.pen,Rate.node,Mix.eval] at v ⊢;linarith only[v]
 .have v:=uDJcBoost76 s div info b
  norm_num[rateOneBoost76,Rate.pen,Rate.node,Mix.eval] at v ⊢;linarith only[v]
 .have v:=uDJdBoost76 s div info b
  by_cases c:(1:ℤ)<=a <;> norm_num[rateOneBoost76,Rate.pen,Rate.node,Mix.eval,c] at v ⊢ <;> linarith only[v]
 .have v:=uDJeBoost76 s div info b
  norm_num[rateOneBoost76,Rate.pen,Rate.node,Mix.eval] at v ⊢;linarith only[v]
 .have v:=uDJfBoost76 s div info b
  norm_num[rateOneBoost76,Rate.pen,Rate.node,Mix.eval] at v ⊢;linarith only[v]
