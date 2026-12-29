import ProximityPrize.SubmissionBinaryLower.TMoveAt69
import ProximityPrize.SubmissionBinaryLower.BetaReceiptFourPlain76
import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.CombJoint73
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
private abbrev _v26:FQ.E:=.v 26
private abbrev _v27:FQ.E:=.v 27
private abbrev _v28:FQ.E:=.v 28
private abbrev _v29:FQ.E:=.v 29
private abbrev _v30:FQ.E:=.v 30
private abbrev _v31:FQ.E:=.v 31
private abbrev _v32:FQ.E:=.v 32
private abbrev _v33:FQ.E:=.v 33
private abbrev _v34:FQ.E:=.v 34
private abbrev _v35:FQ.E:=.v 35
private abbrev _v36:FQ.E:=.v 36
private abbrev _v37:FQ.E:=.v 37
private abbrev _v38:FQ.E:=.v 38
private abbrev _v39:FQ.E:=.v 39
private abbrev _v40:FQ.E:=.v 40
private abbrev _v41:FQ.E:=.v 41
private abbrev _v42:FQ.E:=.v 42
private abbrev _v43:FQ.E:=.v 43
private abbrev _v44:FQ.E:=.v 44
private abbrev _ra:FQ.R:=(_l (_k 0) _v4)
private abbrev _rb:FQ.R:=(_l _v6 (_k 0))
private abbrev _rc:FQ.R:=(_l (_s (_m 4 _v5) (_m 3 _v4)) (_s (_m 2 _v3) _v1))
private abbrev _rd:FQ.R:=(_l _v2 (_k 0))
private abbrev _re:FQ.R:=(_l _v2 (_k 1))
private abbrev _rf:FQ.R:=(_l (_m 2 _v9) (_s _v0 _v2))
private abbrev _rg:FQ.R:=(_l (_a _v4 _v5) (_k 1))
private abbrev _rh:FQ.R:=(_l (_k 0) _v10)
private abbrev _ri:FQ.R:=(_l (_a (_s _v3 _v0) _v1) _v7)
private abbrev _rj:FQ.R:=(_l (_a _v4 _v5) (_k 0))
private abbrev _rk:FQ.R:=(_l (_g _v8) _v7)
private abbrev _rl:FQ.R:=(_l (_k 0) _v1)
private abbrev _rm:FQ.R:=(_l (_s (_s _v0 _v3) _v1) _v7)
private abbrev _rn:FQ.R:=(_l (_k 0) _v0)
private abbrev _ro:FQ.R:=(_l (_k 0) (_a _v3 _v4))
private abbrev _rp:FQ.R:=(_l _v5 (_k 0))
private abbrev _rq:FQ.R:=(_l (_g _v1) _v3)
private abbrev _rr:FQ.R:=(_l (_m 8 _v8) _v6)
private abbrev _rs:FQ.R:=(_l (_a (_s _v3 _v0) _v1) (_g _v8))
private abbrev _rt:FQ.R:=(_l (_k 0) _v5)
private abbrev _ru:FQ.R:=(_l _v1 (_a _v0 _v4))
private abbrev _rv:FQ.R:=(_l (_s _v6 _v7) (_m 16 _v11))
private abbrev _rw:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 2501 _v3)) (_m 2505 _v0)) (_m (-4999) _v2)) (_m (-441) _v1)) (_m (-2499) _v6)) (_m 2943 _v4)) (_m (-9999) _v5)) (_m 2500 _v7)) (_k 0))
private abbrev _rx:FQ.R:=(_l (_k 0) _v7)
private abbrev _ry:FQ.R:=(_l (_s (_a (_m 2 _v6) _v12) _v0) _v1)
private abbrev _rz:FQ.R:=(_l _v5 _v2)
private abbrev _rA:FQ.R:=(_l (_s _v0 _v2) (_m 2 _v9))
private abbrev _rB:FQ.R:=(_l (_k 2) _v0)
private abbrev _rC:FQ.R:=(_l (_k 1) _v4)
private abbrev _rD:FQ.R:=(_l _v8 (_a (_s _v3 _v0) _v1))
private abbrev _rE:FQ.R:=(_l _v1 (_k 0))
private abbrev _rF:FQ.R:=(_l (_k 8) _v8)
private abbrev _rG:FQ.R:=(_l (_k 0) _v12)
private abbrev _rH:FQ.R:=(_l (_k 0) _v9)
private abbrev _rI:FQ.R:=(_l (_k 16) _v8)
private abbrev _rJ:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 2501 _v3)) (_m 2505 _v0)) (_m (-4999) _v2)) (_m (-441) _v1)) (_m (-2500) _v6)) (_m 6551 _v4)) (_m (-9999) _v5)) (_m 2500 _v7)) (_k 0))
private abbrev _rK:FQ.R:=(_l (_k 0) _v6)
private abbrev _rL:FQ.R:=(_l (_k 4) _v8)
private abbrev _rM:FQ.R:=(_l _v1 (_s (_a (_m 2 _v0) _v4) (_m 4 _v5)))
private abbrev _rN:FQ.R:=(_t _v1 (_k 0))
private abbrev _rO:FQ.R:=(_l (_s _v0 _v1) _v3)
private abbrev _rP:FQ.R:=(_l (_k 0) _v2)
private abbrev _rQ:FQ.R:=(_l (_m 5 _v1) (_a (_a (_s (_a (_m 4 _v6) (_m 4 _v0)) (_m 2 _v2)) (_m 5 _v4)) (_k 2)))
private abbrev _rR:FQ.R:=(_l (_k 1) _v3)
private abbrev _rS:FQ.R:=(_t _v4 (_k 1))
private abbrev _rT:FQ.R:=(_l (_m 16 _v11) (_s _v6 _v7))
private abbrev _rU:FQ.R:=(_l (_k 0) (_a (_s _v3 _v0) _v1))
private abbrev _rV:FQ.R:=(_l (_s _v6 _v7) (_a _v0 _v4))
private abbrev _rW:FQ.R:=(_l (_s (_s (_s (_m 8 _v3) (_m 4 _v1)) (_k 34)) (_m 31 _v4)) _v10)
private abbrev _rX:FQ.R:=(_l (_k 32) _v8)
private abbrev _rY:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 2501 _v3)) (_m 2505 _v0)) (_m (-2654) _v2)) (_m (-469) _v1)) (_m (-2499) _v6)) (_m 6551 _v4)) (_m (-9999) _v5)) (_m 2500 _v7)) (_k 0))
private abbrev _rZ:FQ.R:=(_l (_k 64) _v8)
private abbrev _r0:FQ.R:=(_l (_a (_s _v3 _v0) _v1) (_k 0))
private abbrev _r1:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 363 _v3)) (_m 520 _v0)) (_m (-263) _v2)) (_m (-26) _v1)) (_m (-514) _v6)) (_m 1002 _v4)) (_m (-999) _v5)) (_m 515 _v7)) (_m 22 _v10)) (_k 0))
private abbrev _r2:FQ.R:=(_l (_k 0) _v13)
private abbrev _r3:FQ.R:=(_t _v2 (_k 1))
private abbrev _r4:FQ.R:=(_l (_a (_a (_s (_a (_s (_s (_s (_a (_m 39 _v3) (_m 39 _v0)) (_m 77 _v2)) (_m 7 _v1)) (_m 36 _v6)) (_m 100 _v4)) (_m 100 _v5)) (_m 78 _v14)) (_m 65 _v13)) (_k (-1)))
private abbrev _r5:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 3404 _v3)) (_m 4412 _v0)) (_m (-2458) _v2)) (_m (-381) _v1)) (_m (-4397) _v6)) (_m 10005 _v4)) (_m (-9382) _v5)) (_m 4400 _v7)) (_m 1000 _v10)) (_k 0))
private abbrev _r6:FQ.R:=(_l (_s (_k 1) _v1) _v3)
private abbrev _r7:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 34946 _v3)) (_m 42568 _v0)) (_m (-23215) _v2)) (_m (-4117) _v1)) (_m (-42562) _v6)) (_m 100002 _v4)) (_m (-95795) _v5)) (_m 42563 _v7)) (_m 521 _v10)) (_k 0))
private abbrev _r8:FQ.R:=(_l _v8 (_k 4))
private abbrev _r9:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 3399 _v3)) (_m 3403 _v0)) (_m (-2230) _v2)) (_m (-680) _v1)) (_m (-3397) _v6)) (_m 8746 _v4)) (_m (-9999) _v5)) (_m 3398 _v7)) (_k 0))
private abbrev _rba:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 2501 _v3)) (_m 2505 _v0)) (_m 1 _v2)) (_m (-500) _v1)) (_m (-2499) _v6)) (_m 3002 _v4)) (_m (-9999) _v5)) (_m 2500 _v7)) (_k 0))
private abbrev _rbb:FQ.R:=(_l (_a (_s (_m 4 _v5) (_m 3 _v4)) _v13) (_s (_m 2 _v3) _v1))
private abbrev _rbc:FQ.R:=(_l _v8 (_k 8))
private abbrev _rbd:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 2501 _v3)) (_m 2504 _v0)) (_m (-4999) _v2)) (_m (-482) _v1)) (_m (-2499) _v6)) (_m 6332 _v4)) (_m (-9999) _v5)) (_m 2500 _v7)) (_m 7019 (_k 0))) (_k 0))
private abbrev _rbe:FQ.R:=(_l (_k 2) _v3)
private abbrev _rbf:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 762 _v3)) (_m 3469 _v0)) (_m (-4224) _v2)) (_m 761 _v1)) (_m (-3464) _v6)) (_m 10002 _v4)) (_m (-3459) _v5)) (_m 3464 _v7)) (_m 652 _v10)) (_k 0))
private abbrev _rbg:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 2501 _v3)) (_m 2504 _v0)) (_m (-4999) _v2)) (_m (-472) _v1)) (_m (-2499) _v6)) (_m 6551 _v4)) (_m (-9999) _v5)) (_m 2500 _v7)) (_m 7029 (_k 0))) (_k 0))
private abbrev _rbh:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 2501 _v3)) (_m 2504 _v0)) (_m (-4999) _v2)) (_m (-482) _v1)) (_m (-2499) _v6)) (_m 6551 _v4)) (_m (-9999) _v5)) (_m 2500 _v7)) (_m 7019 (_k 0))) (_k 0))
private abbrev _rbi:FQ.R:=(_t _v5 (_k 1))
private abbrev _rbj:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 4245 _v3)) (_m 6441 _v0)) (_m (-3179) _v2)) (_m (-130) _v1)) (_m (-6426) _v6)) (_m 10005 _v4)) (_m 2 _v5)) (_m 6429 _v7)) (_m 1094 _v10)) (_k 0))
private abbrev _rbk:FQ.R:=(_e (_s _v0 _v2) (_m 2 _v15))
private abbrev _rbl:FQ.R:=(_l (_k 1) _v2)
private abbrev _rbm:FQ.R:=(_l (_k 1) _v9)
private abbrev _rbn:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 955 _v3)) (_m 4483 _v0)) (_m (-4574) _v2)) (_m 952 _v1)) (_m (-4469) _v6)) (_m 10005 _v4)) (_m (-6748) _v5)) (_m 4471 _v7)) (_m 10000 (_k 0))) (_m 909 _v10)) (_k 0))
private abbrev _rbo:FQ.R:=(_l (_k 8) _v9)
private abbrev _rbp:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 35516 _v3)) (_m 160525 _v0)) (_m 2700 _v2)) (_m 35513 _v1)) (_m (-160510) _v6)) (_m 1000005 _v4)) (_m (-176028) _v5)) (_m 160513 _v7)) (_m 33334 _v10)) (_k 0))
private abbrev _rbq:FQ.R:=(_l (_k 1) _v12)
private abbrev _rbr:FQ.R:=(_e _v6 (_k 0))
private abbrev _rbs:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 2133 _v3)) (_m 10004 _v0)) (_m (-9999) _v2)) (_m 2132 _v1)) (_m (-9999) _v6)) (_m 10002 _v4)) (_m (-9999) _v5)) (_m 10000 _v7)) (_m 10001 (_k 0))) (_m 1135 _v10)) (_k 0))
private abbrev _rbt:FQ.R:=(_l _v3 (_s _v0 _v1))
private abbrev _rbu:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 21 _v3)) (_m 104 _v0)) (_m (-99) _v2)) (_m 20 _v1)) (_m (-99) _v6)) (_m 102 _v4)) (_m (-99) _v5)) (_m 100 _v7)) (_m 100 (_k 0))) (_m 11 _v10)) (_k 0))
private abbrev _rbv:FQ.R:=(_t _v1 (_k 1))
private abbrev _rbw:FQ.R:=(_e (_a (_s _v3 _v0) _v1) (_m 2 _v18))
private abbrev _rbx:FQ.R:=(_l (_k 1) _v5)
private abbrev _rby:FQ.R:=(_e (_a _v4 _v5) (_k 0))
private abbrev _rbz:FQ.R:=(_l (_a (_s _v3 _v0) _v1) (_m (-3) _v8))
private abbrev _rbA:FQ.R:=(_l _v8 (_k 32))
private abbrev _rbB:FQ.R:=(_t _v16 (_k 2))
private abbrev _rbC:FQ.R:=(_l _v6 (_m 64 _v16))
private abbrev _rbD:FQ.R:=(_e _v6 (_m 16 _v21))
private abbrev _rbE:FQ.R:=(_l (_k 2) _v8)
private abbrev _rbF:FQ.R:=(_t _v11 (_k 1))
private abbrev _rbG:FQ.R:=(_e _v3 (_s _v0 _v1))
private abbrev _rbH:FQ.R:=(_l _v8 (_k 2))
private abbrev _rbI:FQ.R:=(_l (_m 8 _v20) (_a (_s _v3 _v0) _v1))
private abbrev _rbJ:FQ.R:=(_l _v8 (_k 64))
private abbrev _rbK:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 2135 _v3)) (_m 10011 _v0)) (_m (-9997) _v2)) (_m 2132 _v1)) (_m (-9997) _v6)) (_m 10005 _v4)) (_m 2 _v5)) (_m 9999 _v7)) (_m 10000 (_k 0))) (_m 1136 _v10)) (_k 0))
private abbrev _rbL:FQ.R:=(_l (_k (-1)) _v14)
private abbrev _rbM:FQ.R:=(_l _v6 _v0)
private abbrev _rbN:FQ.R:=(_l (_m 2 _v6) (_a _v1 _v0))
private abbrev _rbO:FQ.R:=(_l (_m 32 _v17) _v6)
private abbrev _rbP:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 2501 _v3)) (_m 2504 _v0)) (_m (-4999) _v2)) (_m (-482) _v1)) (_m (-2499) _v6)) (_m 6332 _v4)) (_m (-9999) _v5)) (_m 2500 _v7)) (_m 7019 _v2)) (_k 0))
private abbrev _rbQ:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 2501 _v3)) (_m 2504 _v0)) (_m (-4999) _v2)) (_m (-482) _v1)) (_m (-2499) _v6)) (_m 6551 _v4)) (_m (-9999) _v5)) (_m 2500 _v7)) (_m 7019 _v2)) (_k 0))
private abbrev _rbR:FQ.R:=(_l (_k 2) _v16)
private abbrev _rbS:FQ.R:=(_l (_m 64 _v16) _v6)
private abbrev _rbT:FQ.R:=(_l (_k 16) _v6)
private abbrev _rbU:FQ.R:=(_l (_s _v6 (_m 2 _v14)) (_a _v0 _v4))
private abbrev _rbV:FQ.R:=(_l (_k 128) _v8)
private abbrev _rbW:FQ.R:=(_l (_k 2) _v17)
private abbrev _rbX:FQ.R:=(_l (_k 11) _v20)
private abbrev _rbY:FQ.R:=(_e _v1 (_s (_a (_m 2 _v6) _v12) _v0))
private abbrev _rbZ:FQ.R:=(_l _v6 (_m 32 _v17))
private abbrev _rb0:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 2501 _v3)) (_m 2504 _v0)) (_m (-4999) _v2)) (_m (-472) _v1)) (_m (-2499) _v6)) (_m 6551 _v4)) (_m (-9999) _v5)) (_m 2500 _v7)) (_m 7029 _v2)) (_k 0))
private abbrev _rb1:FQ.R:=(_t _v22 (_k 5))
private abbrev _rb2:FQ.R:=(_l (_s (_a (_s _v3 _v0) _v1) (_k 4)) (_m 8 _v22))
private abbrev _rb3:FQ.R:=(_t _v17 (_k 2))
private abbrev _rb4:FQ.R:=(_l _v1 (_s (_a (_m 2 _v6) _v12) _v0))
private abbrev _rb5:FQ.R:=(_l _v12 (_k 1))
private abbrev _rb6:FQ.R:=(_l (_k 32) _v9)
private abbrev _rb7:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 955 _v3)) (_m 4483 _v0)) (_m (-4574) _v2)) (_m 952 _v1)) (_m (-4469) _v6)) (_m 10005 _v4)) (_m (-6748) _v5)) (_m 4471 _v7)) (_m 10000 _v2)) (_m 909 _v10)) (_k 0))
private abbrev _rb8:FQ.R:=(_l (_k 4) _v10)
private abbrev _rb9:FQ.R:=(_t _v3 (_k 1))
private abbrev _rca:FQ.R:=(_l (_k 3) _v3)
private abbrev _rcb:FQ.R:=(_l (_k 0) _v14)
private abbrev _rcc:FQ.R:=(_l (_k 4) _v9)
private abbrev _rcd:FQ.R:=(_l (_k 16) _v9)
private abbrev _rce:FQ.R:=(_l (_a (_s _v3 _v0) _v1) (_m 2 _v14))
private abbrev _rcf:FQ.R:=(_e _v5 (_k 0))
private abbrev _rcg:FQ.R:=(_l _v0 (_k 0))
private abbrev _rch:FQ.R:=(_l _v3 (_k 1))
private abbrev _rci:FQ.R:=(_l (_g _v8) (_a (_s _v3 _v0) _v1))
private abbrev _rcj:FQ.R:=(_l (_m 5 _v6) (_m 4 _v0))
private abbrev _rck:FQ.R:=(_t _v19 (_k 2))
private abbrev _rcl:FQ.R:=(_l _v6 (_m 256 _v19))
private abbrev _rcm:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 2133 _v3)) (_m 10004 _v0)) (_m (-9999) _v2)) (_m 2132 _v1)) (_m (-9999) _v6)) (_m 10002 _v4)) (_m (-9999) _v5)) (_m 10000 _v7)) (_m 10001 _v2)) (_m 1135 _v10)) (_k 0))
private abbrev _rcn:FQ.R:=(_l (_k 1) _v0)
private abbrev _rco:FQ.R:=(_l (_k 0) _v15)
private abbrev _rcp:FQ.R:=(_e _v2 (_k 0))
private abbrev _rcq:FQ.R:=(_l (_k 2) _v1)
private abbrev _rcr:FQ.R:=(_l (_k 1) _v11)
private abbrev _rcs:FQ.R:=(_l (_k 22) _v9)
private abbrev _rct:FQ.R:=(_t _v21 (_k 2))
private abbrev _rcu:FQ.R:=(_l (_k 2) _v21)
private abbrev _rcv:FQ.R:=(_l (_k 2) _v9)
private abbrev _rcw:FQ.R:=(_l (_m 4 _v23) (_a (_s _v3 _v0) _v1))
private abbrev _rcx:FQ.R:=(_l (_k 2) _v19)
private abbrev _rcy:FQ.R:=(_l (_m 256 _v19) _v6)
private abbrev _rcz:FQ.R:=(_l (_m 11 _v8) (_a (_s _v3 _v0) _v1))
private abbrev _rcA:FQ.R:=(_l _v6 (_m 8 _v8))
private abbrev _rcB:FQ.R:=(_l (_m 8 _v24) (_s _v6 _v7))
private abbrev _rcC:FQ.R:=(_t _v27 (_k 5))
private abbrev _rcD:FQ.R:=(_l (_s (_a (_s _v3 _v0) _v1) (_k 8)) (_m 16 _v27))
private abbrev _rcE:FQ.R:=(_t _v9 (_k 22))
private abbrev _rcF:FQ.R:=(_l _v8 (_k 16))
private abbrev _rcG:FQ.R:=(_l (_k 1) _v1)
private abbrev _rcH:FQ.R:=(_l (_s _v6 _v7) (_m 8 _v24))
private abbrev _rcI:FQ.R:=(_l _v1 (_k (-1)))
private abbrev _rcJ:FQ.R:=(_l (_s (_s _v0 _v3) _v1) (_m 2 _v14))
private abbrev _rcK:FQ.R:=(_l (_k 1) _v15)
private abbrev _rcL:FQ.R:=(_l (_s _v6 _v7) (_m 4 _v25))
private abbrev _rcM:FQ.R:=(_l (_k 0) _v3)
private abbrev _rcN:FQ.R:=(_l (_k 11) _v23)
private abbrev _rcO:FQ.R:=(_l (_k 11) _v29)
private abbrev _rcP:FQ.R:=(_l (_m 32 _v29) (_a (_s _v3 _v0) _v1))
private abbrev _rcQ:FQ.R:=(_t _v11 (_k 2))
private abbrev _rcR:FQ.R:=(_l (_k 1) _v24)
private abbrev _rcS:FQ.R:=(_t _v9 (_k 1))
private abbrev _rcT:FQ.R:=(_l (_k 11) _v9)
private abbrev _rcU:FQ.R:=(_t _v9 (_k 86))
private abbrev _rcV:FQ.R:=(_l (_k 86) _v9)
private abbrev _rcW:FQ.R:=(_l (_k 24) _v9)
private abbrev _rcX:FQ.R:=(_l (_k 9) _v9)
private abbrev _rcY:FQ.R:=(_l (_k 5) _v9)
private abbrev _rcZ:FQ.R:=(_t _v24 (_k 1))
private abbrev _rc0:FQ.R:=(_l (_k 21) _v9)
private abbrev _rc1:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 2135 _v3)) (_m 10011 _v0)) (_m (-9997) _v2)) (_m 2132 _v1)) (_m (-9997) _v6)) (_m 10005 _v4)) (_m 2 _v5)) (_m 9999 _v7)) (_m 10000 _v2)) (_m 1136 _v10)) (_k 0))
private abbrev _rc2:FQ.R:=(_t _v28 (_k 2))
private abbrev _rc3:FQ.R:=(_l _v6 (_m 128 _v28))
private abbrev _rc4:FQ.R:=(_l (_k 2) _v28)
private abbrev _rc5:FQ.R:=(_l (_m 128 _v28) _v6)
private abbrev _rc6:FQ.R:=(_l (_g _v4) _v3)
private abbrev _rc7:FQ.R:=(_e _v12 (_k 1))
private abbrev _rc8:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 21 _v3)) (_m 104 _v0)) (_m (-99) _v2)) (_m 20 _v1)) (_m (-99) _v6)) (_m 102 _v4)) (_m (-99) _v5)) (_m 100 _v7)) (_m 100 _v2)) (_m 11 _v10)) (_k 0))
private abbrev _rc9:FQ.R:=(_l (_s (_m 2 _v6) _v4) _v0)
private abbrev _rda:FQ.R:=(_l (_m 4 _v25) (_s _v6 _v7))
private abbrev _rdb:FQ.R:=(_t _v3 (_k 3))
private abbrev _rdc:FQ.R:=(_t _v9 (_k 4))
private abbrev _rdd:FQ.R:=(_l (_k 23) _v3)
private abbrev _rde:FQ.R:=(_l (_k 17) _v9)
private abbrev _rdf:FQ.R:=(_t _v9 (_k 8))
private abbrev _rdg:FQ.R:=(_l (_k 2) _v11)
private abbrev _rdh:FQ.R:=(_t _v11 (_k 3))
private abbrev _rdi:FQ.R:=(_t _v11 (_k 4))
private abbrev _rdj:FQ.R:=(_t _v11 (_k 5))
private abbrev _rdk:FQ.R:=(_t _v11 (_k 6))
private abbrev _rdl:FQ.R:=(_t _v11 (_k 7))
private abbrev _rdm:FQ.R:=(_t _v11 (_k 8))
private abbrev _rdn:FQ.R:=(_t _v11 (_k 9))
private abbrev _rdo:FQ.R:=(_t _v11 (_k 10))
private abbrev _rdp:FQ.R:=(_t _v11 (_k 11))
private abbrev _rdq:FQ.R:=(_t _v11 (_k 12))
private abbrev _rdr:FQ.R:=(_t _v11 (_k 13))
private abbrev _rds:FQ.R:=(_t _v11 (_k 14))
private abbrev _rdt:FQ.R:=(_t _v11 (_k 15))
private abbrev _rdu:FQ.R:=(_t _v11 (_k 16))
private abbrev _rdv:FQ.R:=(_t _v11 (_k 17))
private abbrev _rdw:FQ.R:=(_t _v11 (_k 18))
private abbrev _rdx:FQ.R:=(_t _v11 (_k 19))
private abbrev _rdy:FQ.R:=(_t _v11 (_k 20))
private abbrev _rdz:FQ.R:=(_t _v11 (_k 21))
private abbrev _rdA:FQ.R:=(_t _v11 (_k 22))
private abbrev _rdB:FQ.R:=(_t _v11 (_k 23))
private abbrev _rdC:FQ.R:=(_t _v11 (_k 24))
private abbrev _rdD:FQ.R:=(_t _v11 (_k 25))
private abbrev _rdE:FQ.R:=(_t _v11 (_k 26))
private abbrev _rdF:FQ.R:=(_l (_k 26) _v11)
private abbrev _rdG:FQ.R:=(_l (_k 11) _v32)
private abbrev _rdH:FQ.R:=(_l (_m 64 _v32) (_a (_s _v3 _v0) _v1))
private abbrev _rdI:FQ.R:=(_e (_a (_s _v3 _v0) _v1) (_a (_m 4 _v31) (_k 2)))
private abbrev _rdJ:FQ.R:=(_t _v25 (_k 1))
private abbrev _rdK:FQ.R:=(_l (_k 12) _v9)
private abbrev _rdL:FQ.R:=(_t _v9 (_k 16))
private abbrev _rdM:FQ.R:=(_t _v9 (_k 32))
private abbrev _rdN:FQ.R:=(_l (_k 46) _v3)
private abbrev _rdO:FQ.R:=(_t _v30 (_k 2))
private abbrev _rdP:FQ.R:=(_l _v6 (_m 512 _v30))
private abbrev _rdQ:FQ.R:=(_l (_k 2) _v30)
private abbrev _rdR:FQ.R:=(_l (_m 512 _v30) _v6)
private abbrev _rdS:FQ.R:=(_l (_k 43) _v9)
private abbrev _rdT:FQ.R:=(_t _v18 (_k 0))
private abbrev _rdU:FQ.R:=(_t _v15 (_k 1))
private abbrev _rdV:FQ.R:=(_t _v9 (_k 2))
private abbrev _rdW:FQ.R:=(_l (_m 3 _v8) (_a (_s _v3 _v0) _v1))
private abbrev _rdX:FQ.R:=(_t _v3 (_k 182))
private abbrev _rdY:FQ.R:=(_l (_k 182) _v3)
private abbrev _rdZ:FQ.R:=(_l (_k 40) _v9)
private abbrev _rd0:FQ.R:=(_l (_k 48) _v9)
private abbrev _rd1:FQ.R:=(_l (_k 56) _v9)
private abbrev _rd2:FQ.R:=(_l (_k 64) _v9)
private abbrev _rd3:FQ.R:=(_l (_k 72) _v9)
private abbrev _rd4:FQ.R:=(_l (_k 80) _v9)
private abbrev _rd5:FQ.R:=(_l (_k 88) _v9)
private abbrev _rd6:FQ.R:=(_l (_k 96) _v9)
private abbrev _rd7:FQ.R:=(_l (_k 104) _v9)
private abbrev _rd8:FQ.R:=(_l (_k 112) _v9)
private abbrev _rd9:FQ.R:=(_l (_k 120) _v9)
private abbrev _rea:FQ.R:=(_l (_k 128) _v9)
private abbrev _reb:FQ.R:=(_l (_k 136) _v9)
private abbrev _rec:FQ.R:=(_l (_k 144) _v9)
private abbrev _red:FQ.R:=(_l (_k 152) _v9)
private abbrev _ree:FQ.R:=(_l (_k 160) _v9)
private abbrev _ref:FQ.R:=(_l (_k 168) _v9)
private abbrev _reg:FQ.R:=(_l (_k 176) _v9)
private abbrev _reh:FQ.R:=(_l (_k 184) _v9)
private abbrev _rei:FQ.R:=(_l (_k 192) _v9)
private abbrev _rej:FQ.R:=(_l (_k 200) _v9)
private abbrev _rek:FQ.R:=(_l (_k 25) _v9)
private abbrev _rel:FQ.R:=(_l (_k 33) _v9)
private abbrev _rem:FQ.R:=(_l (_m 16 _v8) _v6)
private abbrev _ren:FQ.R:=(_l (_a (_s _v3 _v0) _v1) (_m 8 _v20))
private abbrev _reo:FQ.R:=(_t _v3 (_k 46))
private abbrev _rep:FQ.R:=(_l (_a (_s _v3 _v0) _v1) (_m 16 _v33))
private abbrev _req:FQ.R:=(_l (_m 16 _v33) (_a (_s _v3 _v0) _v1))
private abbrev _rer:FQ.R:=(_t _v14 (_k 7))
private abbrev _res:FQ.R:=(_l (_k 6) _v15)
private abbrev _ret:FQ.R:=(_t _v9 (_k 6))
private abbrev _reu:FQ.R:=(_t _v34 (_k 2))
private abbrev _rev:FQ.R:=(_l _v6 (_m 16 _v34))
private abbrev _rew:FQ.R:=(_l (_k 2) _v34)
private abbrev _rex:FQ.R:=(_l (_m 16 _v34) _v6)
private abbrev _rey:FQ.R:=(_l (_s (_m 20 _v3) (_k 43)) _v10)
private abbrev _rez:FQ.R:=(_l (_a (_s _v3 _v0) _v1) (_m 4 _v23))
private abbrev _reA:FQ.R:=(_l (_a (_s _v3 _v0) _v1) (_m 9 _v8))
private abbrev _reB:FQ.R:=(_l (_s (_a (_s _v3 _v0) _v1) (_k 64)) (_m 128 _v35))
private abbrev _reC:FQ.R:=(_l (_m 2 _v39) (_s _v6 _v7))
private abbrev _reD:FQ.R:=(_l (_s (_a (_s _v3 _v0) _v1) (_k 2)) (_m 4 _v40))
private abbrev _reE:FQ.R:=(_l (_m 2 _v41) (_a (_s _v3 _v0) _v1))
private abbrev _reF:FQ.R:=(_l (_s (_a (_s _v3 _v0) _v1) (_k 32)) (_m 64 _v37))
private abbrev _reG:FQ.R:=(_l (_s (_s _v0 _v8) _v2) (_m 2 _v26))
private abbrev _reH:FQ.R:=(_l (_m 2 _v26) (_s (_s _v0 _v8) _v2))
private def _wa:Int:=2500
private def _wb:Int:=9999
private def _wc:Int:=2501
private def _wd:Int:=2499
private def _we:Int:=2505
private def _wf:Int:=40000
private def _wg:Int:=5010
private def _wh:Int:=2494
private def _wi:Int:=16550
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
private abbrev _L0:List FQ.C:=[⟨[(_t _v9 (_k 0)),_rA,_re,_rn],[2,1,1,1]⟩,⟨[_r9,_rH,_ra,_rf,_rb,_ru,_rj,_rm,_rn,_rc],[2,8920,29328,4460,6794,8155,19994,6796,987,1]⟩,⟨[_r9,_ra,_rb,_rp,_rd,_rm,_rx,_rn,_rc],[3,14001,10191,13681,6690,2039,8155,12248,4079]⟩,⟨[_r9,_ra,_rb,_rg,_rB,_rE,_rd,_rm,_rc],[2,37483,6794,19994,13602,8155,4460,6796,1]⟩,⟨[_r9,_ra,_rL,_rs,_rb,_rg,_rd,_rm,_rn,_rc],[3,27682,8155,8155,10191,13681,6690,10194,12248,4079]⟩,⟨[_r9,_ra,_rL,_rD,_rb,_ru,_rp,_rd,_rm,_rn],[1,4667,1,1,3397,4079,_wb,2230,3398,2723]⟩,⟨[_r9,_ra,_rL,_rD,_rb,_rg,_rB,_rE,_rd,_rm],[1,18745,1,1,3397,_wb,6802,4079,2230,3398]⟩,⟨[_r9,_ra,_r0,_rb,_rp,_rd,_rm,_rn,_rc],[3,14001,8155,10191,13681,6690,10194,12248,4079]⟩,⟨[_r9,_ra,_rU,_rb,_rg,_rB,_rE,_rd,_rm],[1,18745,1,3397,_wb,6802,4079,2230,3398]⟩,⟨[_r9,_rH,_ra,_rf,_rb,_rl,_rj,_ri,_rx,_rc],[1,4460,2743,2230,3397,2779,855,1173,2225,2286]⟩,⟨[_r9,_r3,_rL,_rs,_rb,_rl,_rj,_ri,_ro,_rc],[5,11150,25,25,16985,25558,2223,16990,10124,11943]⟩,⟨[_rdV,_rt,_rL,_rA,_rs,_rl,_rj,_re,_ro],[2,1,1,1,1,1,1,1,1]⟩,⟨[_r9,_rbl,_rcv,_ra,_rk,_r8,_rf,_rb,_rl,_rj,_rc],[2,2346,13612,13697,6796,6796,6806,6794,2039,6402,3399]⟩,⟨[_r9,_rH,_ra,_rL,_rf,_rD,_rb,_ru,_rj,_ri,_rn],[1,4460,14666,6797,2230,6797,3397,4079,_wb,3398,493]⟩,⟨[_r9,_rH,_ra,_rf,_rU,_rb,_rl,_rj,_ri,_rc],[1,4460,2743,2230,2225,3397,2779,855,3398,2286]⟩,⟨[_r9,_ra,_rb,_rl,_rd,_ri,_rx,_rn,_rc],[4,4987,13588,13681,8920,6402,7190,7210,_wb]⟩,⟨[_r9,_rS,_rL,_rs,_rb,_rl,_rd,_ri,_ro,_rc],[4,2223,20,20,13588,20891,8920,13592,7210,_wb]⟩,⟨[_r9,_rC,_rL,_rs,_rb,_rg,_rl,_rd,_ri,_ro],[1,11943,5,5,3397,_wb,2723,2230,3398,6802]⟩,⟨[_r9,_ra,_rL,_rD,_rb,_rg,_ru,_rd,_ri,_rn],[1,14666,6797,6797,3397,_wb,4079,2230,3398,2723]⟩,⟨[_r9,_rU,_rb,_rl,_rd,_ri,_rn,_ro,_rc],[4,2203,13588,18668,8920,13592,2223,4987,_wb]⟩,⟨[_r9,_rH,_ra,_rf,_rb,_rq,_rj,_rx,_rn,_rc],[3,13380,27682,6690,10191,2039,13681,10194,3519,4079]⟩,⟨[_rdV,_rL,_rA,_rs,_rq,_re],[2,1,1,1,1,1]⟩,⟨[_r9,_rcv,_ra,_rk,_r8,_rf,_rb,_rq,_rj,_ri,_rc],[3,13380,27682,6675,6675,6690,10191,5558,13681,3519,4079]⟩,⟨[_r9,_rH,_ra,_rf,_rU,_rb,_rq,_rj,_ri,_rc],[3,13380,27682,6690,6675,10191,5558,13681,10194,4079]⟩,⟨[_r9,_ra,_rb,_rq,_rp,_rd,_ri,_rn,_rc],[3,14001,10191,12233,13681,6690,10194,15,4079]⟩,⟨[_r9,_ra,_rb,_rg,_rq,_rB,_rd,_rx,_rc],[3,27682,10191,13681,2039,10209,6690,10194,4079]⟩,⟨[_r9,_ra,_rL,_rs,_rb,_rq,_rp,_rd,_ri,_rc],[3,14001,15,15,10191,12248,13681,6690,10194,4079]⟩,⟨[_r9,_rL,_rs,_rb,_rq,_rl,_rd,_ri,_ro,_rc],[4,20,20,13588,2223,18668,8920,13592,4987,_wb]⟩,⟨[_r9,_rbi,_ra,_rL,_rs,_rb,_rE,_r6,_rd,_ri],[1,_wb,8746,5,5,3397,4079,6802,2230,3398]⟩,⟨[(_t _v9 (_k 3)),_rL,_rA,_rs,_r6,_rd],[2,1,1,1,1,1]⟩,⟨[_r9,(_l (_k 3) _v9),_ra,_rk,_r8,_rf,_rb,_rg,_r6,_rP,_rc],[3,20418,27682,10194,10194,10209,10191,13681,2039,3519,4079]⟩,⟨[_r9,_ra,_rL,_rD,_rb,_rg,_rB,_rE,_rd,_ri],[1,18745,6797,6797,3397,_wb,6802,4079,2230,3398]⟩]
private theorem _H0:FQ.allOkW 0 _L0=true:=by decide +kernel
private theorem _c0 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L0 i).rs:=FQ.applyCW e 0 _L0 _H0 i
private abbrev _L1:List FQ.C:=[⟨[_r9,_ra,_rU,_rb,_rg,_rB,_rE,_rd,_ri],[1,18745,6797,3397,_wb,6802,4079,2230,3398]⟩,⟨[_r9,_ra,_rk,_rL,_rr,_rz,_rbM,_rbN,_re,_rc],[2,7295,6796,9612,2051,6402,4767,2039,10862,3399]⟩,⟨[_r9,_ra,_rk,_rL,_rr,_rz,_rc9,_re,_ro,_rc],[1,1264,3398,23874,3409,7279,3403,9509,2039,680]⟩,⟨[_r9,_r3,_ra,_rL,_rr,_rO,_rV,_rp,_rn,_rc],[3,6690,3807,24,3,2039,10194,13681,2054,4079]⟩,⟨[_rH,_rbl,(_t _v3 (_k 0)),_rt,_rf,_rg,_rO,_rc],[2,1,3,7,1,3,1,1]⟩,⟨[_rH,_rbl,_rS,_rb9,_rt,_rf,_rO,_rc],[2,1,3,3,4,1,1,1]⟩,⟨[_r9,_rR,_rcS,_ra,_rL,_rA,_rr,_rbt,_rV,_rp,_re],[1,4079,1350,5348,8,675,1,680,3398,_wb,2905]⟩,⟨[_r9,_rbl,_rR,_rbm,_rdJ,_ra,_rL,_rf,_rr,_rp,_rcL,_rc],[1,1173,2039,6806,13592,6706,8,3403,1,7279,3398,680]⟩,⟨[_r9,(_l (_k 1) _v25),_ra,_rL,_rr,_rO,_rV,_rp,_rda,_re,_rc],[3,8216,1753,24,3,2039,12248,13681,2054,6690,4079]⟩,⟨[_r9,_rcM,_rC,_rL,_rr,_rbt,_rV,_rp,_re,_rc],[1,2054,3323,8,1,5,3398,7299,2230,675]⟩,⟨[_rcS,_rA,_rB,_re],[2,1,1,1]⟩,⟨[_r9,_rbi,_r3,_ra,_rL,_rr,_rO,_rV,_rB,_rc],[3,13681,6690,3807,24,3,2039,10194,2054,4079]⟩,⟨[_r9,_rbm,_rbi,_rbl,_rdJ,_ra,_rL,_rf,_rr,_rO,_rcL,_rc],[3,24496,13681,5558,40776,14001,24,12248,3,2039,10194,4079]⟩,⟨[_r9,_rbi,(_l (_k 1) _v25),_ra,_rL,_rr,_rO,_rV,_rda,_re,_rc],[3,13681,8216,1753,24,3,2039,12248,2054,6690,4079]⟩,⟨[_rS,_rbm,_rbx,_rdb,_rf,_rz,_rO,_rc],[3,2,5,3,1,1,1,1]⟩,⟨[_r9,_rbm,_rca,_rdJ,_ra,_rL,_rf,_rr,_rg,_rz,_rbt,_rcL],[1,5446,4079,13592,18252,8,2723,1,9506,493,680,3398]⟩,⟨[_rS,(_l (_k 1) _v25),_rdV,_rA,_rV,_rda,_re],[1,4,2,1,1,1,1]⟩,⟨[_r9,_rcv,(_t _v25 (_k 2)),_ra,_rL,_rf,_rr,_rg,_rz,_rO,_rcL,_rc],[3,24496,40776,22124,24,12248,3,8123,5558,2039,10194,4079]⟩,⟨[_rS,(_l (_k 2) _v25),_rdc,_rA,_rV,_rda,_re],[1,4,2,1,1,1,1]⟩,⟨[(_t _v3 (_k 5)),_rS,_rbx,_rcc,_rf,_rz,_rO,_rc],[3,3,5,2,1,1,1,1]⟩,⟨[_r9,(_l (_k 5) _v3),_ra,_rL,_rr,_rg,_rbt,_rV,_re,_rc],[1,2054,10622,8,1,7299,5,3398,2230,675]⟩,⟨[_r9,_rC,_rL,_rr,_rg,_rO,_rV,_rB,_re,_rc],[3,17488,24,3,13681,2039,10194,2054,6690,4079]⟩,⟨[_r9,_ra,_rG,_rL,_rr,_rz,_ry,_rM,_rx,_re,_rc],[2,5706,3628,3696,462,46,3628,1589,6796,4506,3399]⟩,⟨[_r9,_rb1,_r3,_ra,_rG,_rk,_rL,_rr,_rz,_ry,_rb2,_rc],[5,38136,17621,11087,12248,16990,43098,7511,6471,12248,4767,10881]⟩,⟨[_rb1,_rS,(_t _v9 (_k 12)),_rt,_rG,_rL,_rA,_rr,_ry,_rb2,_re,_rc],[16,3,10,4,3,48,5,6,3,2,5,1]⟩,⟨[_r9,_rbl,_rdK,_rb3,_ra,_rG,_rk,_r8,_rf,_rbZ,_ry,_rp,_rc],[2,307,9534,86912,7295,2039,6796,6796,4767,2716,2039,6402,3399]⟩,⟨[_r9,_rb1,_rbW,_ra,_rG,_rk,_r8,_rbO,_ry,_rp,_rb2,_re,_rc],[5,38136,240352,11087,12248,16990,16990,7511,12248,6471,4767,11150,10881]⟩,⟨[_r9,_rb1,_rdK,_rbi,_ra,_rk,_r8,_rf,_ry,_rbq,_rb2,_re,_rc],[6,21728,15022,13774,17811,20388,20388,7511,10191,10191,2716,5869,11555]⟩,⟨[_rb1,_rS,_rbx,(_t _v9 (_k 13)),_rL,_rA,_rr,_ry,_rbq,_rb2,_re,_rc],[16,3,4,10,48,5,6,3,3,2,5,1]⟩,⟨[_r9,_rb1,(_l (_k 13) _v9),_ra,_rk,_r8,_rf,_rz,_ry,_rbq,_rb2,_re,_rc],[6,21728,15022,17811,20388,20388,7511,13774,10191,10191,2716,19643,11555]⟩,⟨[_r9,_rb1,_rC,_rG,_rk,_rL,_rr,_rg,_ry,_rb2,_re,_rc],[5,38136,17558,12248,16990,43098,7511,6471,12248,4767,11150,10881]⟩,⟨[(_t _v23 (_k 11)),(_l (_k 5) _v22),_rez,(_l (_m 8 _v22) (_s (_a (_s _v3 _v0) _v1) (_k 4)))],[4,8,1,1]⟩]
private theorem _H1:FQ.allOkW 0 _L1=true:=by decide +kernel
private theorem _c1 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L1 i).rs:=FQ.applyCW e 0 _L1 _H1 i
private abbrev _L2:List FQ.C:=[⟨[_rS,(_t _v9 (_k 11)),_rG,_rL,_rA,_rr,_ry,_rQ,_re],[5,18,5,48,9,6,5,1,7]⟩,⟨[_rcN,_rS,_rcT,(_t _v3 (_k 23)),_rb3,_rf,_rcw,_rbZ,_rQ,_rP],[20,5,2,5,128,1,5,4,1,3]⟩,⟨[_rcN,_rS,(_t _v3 (_k 23)),_rbW,_rt,_rG,_rcw,_rbO,_ry,_rc],[4,6,5,64,8,1,1,2,1,2]⟩,⟨[_r9,_rcT,_rdd,_rb3,_ra,_rk,_r8,_rf,_rbZ,_rz,_rQ,_rp],[1,5718,3399,126112,8066,3398,3398,2859,3941,901,136,9098]⟩,⟨[_r9,_rbW,_r3,_ra,_rG,_rk,_r8,_rbO,_ry,_rM,_rp,_rc],[2,14784,4460,5706,3628,6796,6796,462,3628,1589,46,3399]⟩,⟨[_r9,_rbW,(_t _v23 (_k 22)),_ra,_rG,_rk,_r8,_rez,_rbO,_ry,_rp,_re,_rc],[5,240352,19068,11087,12248,16990,16990,4767,7511,12248,6471,11150,10881]⟩,⟨[_r9,(_l (_k 22) _v23),(_t _v17 (_k 3)),_ra,_rG,_rk,_r8,_rcw,_rbZ,_ry,_rM,_rQ,_re],[4,54384,550528,17470,1198,13592,13592,13596,17204,1198,_wb,1503,5914]⟩,⟨[_r9,(_l (_k 3) _v17),_ra,_rG,_rk,_r8,_rbO,_ry,_rM,_rp,_re,_rc],[2,14784,5706,3628,6796,6796,462,3628,1589,46,4460,3399]⟩,⟨[_r9,_rcT,_rdd,_rbi,_rb3,_ra,_rk,_r8,_rf,_rbZ,_rz,_rb4,_rb5],[1,8166,3399,8146,152224,8746,3398,3398,4083,4757,1853,680,680]⟩,⟨[_r9,_rbi,_rbW,_ra,_rk,_r8,_rbO,_ry,_rQ,_rbq,_re,_rc],[6,19206,44352,13940,20388,20388,1386,14062,1589,14062,10202,10197]⟩,⟨[_r9,_rcN,_rbx,_rb3,_ra,_rk,_r8,_rcw,_rbZ,_rb4,_rM,_rb5,_re],[1,13596,4509,137632,5119,3398,3398,3399,4301,452,3627,452,2230]⟩,⟨[_r9,_rbW,_ra,_rk,_r8,_rbO,_rg,_ry,_rM,_rbq,_re,_rc],[2,14784,5752,6796,6796,462,46,3628,1589,3628,4460,3399]⟩,⟨[_r9,_rcN,_rC,_rb3,_rt,_rk,_r8,_rcw,_rbZ,_rM,_rQ,_re],[1,13596,4667,137632,1797,3398,3398,3399,4301,2949,226,1778]⟩,⟨[_r9,_rC,_rbW,_rG,_rk,_r8,_rbO,_rg,_ry,_rM,_re,_rc],[2,5752,14784,3628,6796,6796,462,46,3628,1589,4460,3399]⟩,⟨[_rbd,_rX,_rs,_rb,_rl,_rj,_rx,_re,_ro,_rc],[5,12520,12520,12495,21436,4691,_wr,24995,2373,11326]⟩,⟨[_rbd,_ra,_rX,_rD,_rb,_ru,_rj,_rx,_re,_rn],[1,13348,_wc,_wc,_wd,_wl,_wb,_wa,_wk,2022]⟩,⟨[_rbd,_r3,_r0,_rb,_rl,_rj,_rx,_rn,_rc],[1,_wk,2165,_wd,4016,667,_wa,339,2333]⟩,⟨[_rH,_rbl,_rb9,_rt,_rf,_rU,_rj,_rc],[2,1,3,7,1,1,3,1]⟩,⟨[_rbd,_rH,_rR,_ra,_rf,_r0,_rb,_rj,_rx,_re],[1,4044,_wl,16331,2022,482,_wd,_wb,_wa,2977]⟩,⟨[_rbd,_ra,_rb,_rl,_rp,_rd,_rx,_rn,_rc],[2,5161,4998,1537,9994,9998,_ws,5008,_wc]⟩,⟨[_rbd,_ra,_rb,_rg,_rl,_rB,_rd,_rx,_rc],[2,15155,4998,9994,1537,5008,9998,_ws,_wc]⟩,⟨[_rbd,_ra,_rX,_rs,_rb,_rq,_rj,_rx,_re,_rc],[3,28112,7512,7512,_wp,9049,_wB,_wj,_wq,_wl]⟩,⟨[_rbd,_r3,_ra,_rb,_rq,_rj,_rx,_rn,_rc],[3,_wq,28112,_wp,1537,_wB,_wj,7512,_wl]⟩,⟨[_rbd,_ra,_rb,_rq,_rp,_rd,_rx,_rn,_rc],[3,10047,_wp,1537,_wB,_wq,_wj,7512,_wl]⟩,⟨[_rbd,_ra,_rX,_rs,_rb,_rg,_rq,_rd,_rx,_rc],[3,28112,7512,7512,_wp,_wB,9049,_wq,_wj,_wl]⟩,⟨[_rbd,_ra,_rX,_rD,_rb,_rg,_rB,_rE,_rd,_rx],[1,16331,_wc,_wc,_wd,_wb,_wC,_wl,_wk,_wa]⟩,⟨[_rbd,_ra,_rU,_rb,_rg,_rB,_rE,_rd,_rx],[1,16331,_wc,_wd,_wb,_wC,_wl,_wk,_wa]⟩,⟨[_rbd,_rX,_rs,_rb,_rl,_rj,_rm,_re,_ro,_rc],[5,25020,25020,12495,21436,4691,_wr,24995,2373,11326]⟩,⟨[_rbd,_rH,_ra,_rX,_rf,_rD,_rb,_ru,_rj,_rcg,_rm],[1,9998,13348,1,_wk,1,_wd,_wl,_wb,2977,_wa]⟩,⟨[_rbd,_rbm,_ra,_rX,_rf,_rD,_rb,_ru,_rj,_rm,_re],[1,4044,13348,1,2022,1,_wd,_wl,_wb,_wa,2977]⟩,⟨[_rbd,_rH,_ra,_rX,_rf,_rD,_rb,_ru,_rj,_rE,_rm],[1,9998,16325,1,_wk,1,_wd,6,_wb,2977,_wa]⟩,⟨[_rcS,_rt,_rA,_ru,_rj,_rcq,_re],[2,1,1,1,1,1,1]⟩]
private theorem _H2:FQ.allOkW 0 _L2=true:=by decide +kernel
private theorem _c2 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L2 i).rs:=FQ.applyCW e 0 _L2 _H2 i
private abbrev _L3:List FQ.C:=[⟨[_rt,_rX,_rD,_ru,_rj,_rch],[1,1,1,1,1,1]⟩,⟨[_rbd,_r3,_r0,_rb,_rl,_rj,_rm,_rn,_rc],[1,_wk,4665,_wd,4016,667,_wa,339,2333]⟩,⟨[_rbd,_rH,_rR,_ra,_rf,_r0,_rb,_rj,_rm,_re],[1,4044,_wl,16331,2022,2982,_wd,_wb,_wa,2977]⟩,⟨[_rbd,_rX,_rs,_rb,_rg,_rl,_rd,_rm,_ro,_rc],[5,25020,25020,12495,4691,21436,24995,_wr,2373,11326]⟩,⟨[_rbd,_ra,_rX,_rD,_rb,_ru,_rp,_rd,_rm,_rn],[1,3349,1,1,_wd,_wl,_wb,_wk,_wa,2022]⟩,⟨[_rbd,_ra,_rX,_rD,_rb,_rg,_rB,_rE,_rd,_rm],[1,16331,1,1,_wd,_wb,_wC,_wl,_wk,_wa]⟩,⟨[_rbd,_ra,_rb,_ru,_rp,_rd,_rm,_rn,_rc],[2,6698,4998,5963,19994,9998,_ws,4045,1]⟩,⟨[_rbd,_r0,_rb,_rg,_rl,_rB,_rd,_rm,_rc],[1,4665,_wd,667,4016,339,_wk,_wa,2333]⟩,⟨[_rbd,_r3,_rX,_rs,_rb,_rl,_rj,_ri,_ro,_rc],[5,24995,20,20,12495,21436,4691,_wr,2373,11326]⟩,⟨[_rdL,_rt,_rX,_rA,_rs,_rl,_rj,_re,_ro],[2,1,1,1,1,1,1,1,1]⟩,⟨[_rbd,_rcd,_rX,_rf,_rs,_rx,_rb,_rl,_rj,_re,_rc],[1,678,2165,339,2165,_wa,_wd,4016,667,4660,2333]⟩,⟨[_rbd,_rk,_rX,_rbz,_rb,_rl,_rj,_re,_ro,_rc],[5,_wr,25060,12520,12495,21436,4691,24995,2373,11326]⟩,⟨[_rX,_rs,_rdW],[4,1,1]⟩,⟨[_rX,_rs,_rD],[2,1,1]⟩,⟨[_rbl,_rcd,_rb9,_rt,_rbA,_rf,_rci,_rj,_rc],[1,2,3,7,1,1,1,3,1]⟩,⟨[_rbd,_rcd,_rR,_ra,_rf,_rb,_rl,_rj,_ri,_re],[1,8,_wo,16331,4,_wd,2018,_wb,_wa,4995]⟩,⟨[_rbd,_ra,_rX,_rD,_rb,_ru,_rl,_rj,_ri,_re],[1,11326,_wo,_wo,_wd,_wC,2022,_wb,_wa,_wk]⟩,⟨[_rbd,_r3,_rU,_rb,_rl,_rj,_ri,_rn,_rc],[1,_wk,335,_wd,4016,667,_wa,339,2333]⟩,⟨[_rbd,_rH,_rR,_ra,_rf,_rb,_rl,_rj,_ri,_re],[1,8,_wo,16331,4,_wd,2018,_wb,_wa,4995]⟩,⟨[_rbd,_rS,_rX,_rs,_rb,_rl,_rd,_ri,_ro,_rc],[4,4691,16,16,9996,18087,19996,_wG,22,_wb]⟩,⟨[_rbd,_rC,_rX,_rs,_rb,_rg,_rl,_rd,_ri,_ro],[1,11326,4,4,_wd,_wb,2022,_wk,_wa,_wC]⟩,⟨[_rbd,_ra,_rX,_rD,_rb,_rg,_ru,_rd,_ri,_rn],[1,13348,_wo,_wo,_wd,_wb,_wl,_wk,_wa,2022]⟩,⟨[_rbd,_rU,_rb,_rl,_rp,_rd,_ri,_rn,_rc],[3,2339,_wp,10047,4669,_wq,_wj,2351,6332]⟩,⟨[_rbd,_rU,_rb,_rg,_rl,_rB,_rd,_ri,_rc],[1,335,_wd,667,4016,339,_wk,_wa,2333]⟩,⟨[_rbd,_ra,_rX,_rs,_rb,_rq,_rj,_rm,_re,_rc],[3,28112,15012,15012,_wp,9049,_wB,_wj,_wq,_wl]⟩,⟨[_rbd,_r3,_ra,_r0,_rb,_rj,_rm,_rn,_rc],[3,_wq,28112,5963,_wp,_wB,_wj,9049,_wl]⟩,⟨[_rbd,_ra,_rX,_rs,_rb,_rg,_rq,_rd,_rm,_rc],[3,28112,15012,15012,_wp,_wB,9049,_wq,_wj,_wl]⟩,⟨[_rbd,_ra,_rU,_rb,_rg,_rB,_rE,_rd,_rm],[1,16331,1,_wd,_wb,_wC,_wl,_wk,_wa]⟩,⟨[_rbd,_r3,_ra,_rX,_rs,_rb,_rq,_rj,_ri,_rc],[3,_wq,28112,12,12,_wp,9049,_wB,_wj,_wl]⟩,⟨[_rdL,_rX,_rA,_rs,_rq,_re],[2,1,1,1,1,1]⟩,⟨[_rbd,_rcd,_ra,_rf,_rx,_rb,_rq,_rj,_re,_rc],[3,15024,28112,7512,_wj,_wp,1537,_wB,7485,_wl]⟩,⟨[_rbd,_ra,_rk,_rX,_rbz,_rb,_rq,_rj,_re,_rc],[3,28112,_wj,15036,7512,_wp,9049,_wB,_wq,_wl]⟩]
private theorem _H3:FQ.allOkW 0 _L3=true:=by decide +kernel
private theorem _c3 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L3 i).rs:=FQ.applyCW e 0 _L3 _H3 i
private abbrev _L4:List FQ.C:=[⟨[_rbd,_rcd,_rR,_ra,_rk,_rbA,_rf,_rb,_rj,_ri,_re],[1,4044,_wl,16331,2018,2018,2022,_wd,_wb,482,2977]⟩,⟨[_rbd,_ra,_rX,_rD,_rb,_ru,_rj,_ri,_re,_rn],[1,13348,_wo,_wo,_wd,_wl,_wb,_wa,_wk,2022]⟩,⟨[_rbd,_r3,_ra,_rb,_rq,_rj,_ri,_rn,_rc],[3,_wq,28112,_wp,9037,_wB,_wj,12,_wl]⟩,⟨[_rbd,_rH,_rR,_ra,_rf,_rU,_rb,_rj,_ri,_re],[1,4044,_wl,16331,2022,2018,_wd,_wb,_wa,2977]⟩,⟨[_rbd,_ra,_rb,_rq,_rp,_rd,_ri,_rn,_rc],[3,10047,_wp,9037,_wB,_wq,_wj,12,_wl]⟩,⟨[_rbd,_ra,_rX,_rs,_rb,_rq,_rp,_rd,_ri,_rc],[3,10047,12,12,_wp,9049,_wB,_wq,_wj,_wl]⟩,⟨[_rbd,_rS,_rX,_rs,_rb,_rq,_rl,_rd,_ri,_rc],[4,4669,16,16,9996,22,_wB,19996,_wG,_wb]⟩,⟨[_rbd,_rbi,_ra,_rX,_rs,_rb,_rE,_r6,_rd,_ri],[1,_wb,6332,4,4,_wd,_wl,_wC,_wk,_wa]⟩,⟨[(_t _v9 (_k 17)),_rX,_rA,_rs,_r6,_rd],[2,1,1,1,1,1]⟩,⟨[_rbd,_rde,_ra,_rf,_rx,_rb,_rg,_r6,_rd,_rc],[3,15024,28112,7512,_wj,_wp,_wB,1537,7485,_wl]⟩,⟨[_rbd,_ra,_rk,_rX,_rbz,_rb,_rg,_r6,_rd,_rc],[3,28112,_wj,15036,7512,_wp,_wB,9049,_wq,_wl]⟩,⟨[_rbd,_rde,_ra,_rk,_rbA,_rf,_rci,_rb,_rg,_rd,_rc],[3,18098,28112,_wj,9037,9049,1537,_wp,_wB,5948,_wl]⟩,⟨[_rbd,_rC,_rX,_rs,_rb,_rg,_rq,_rE,_rd,_ri],[1,16331,4,4,_wd,_wb,_wC,_wl,_wk,_wa]⟩,⟨[_rbd,_ra,_rX,_rD,_rb,_rg,_rB,_rE,_rd,_ri],[1,16331,_wo,_wo,_wd,_wb,_wC,_wl,_wk,_wa]⟩,⟨[_rbd,_ra,_rU,_rb,_rg,_rB,_rE,_rd,_ri],[1,16331,_wo,_wd,_wb,_wC,_wl,_wk,_wa]⟩,⟨[_rbP,_ra,_rk,_rX,_rr,_rg,_rz,_rcj,_ro,_rc],[1,9400,_wa,2548,631,6051,2020,626,1537,482]⟩,⟨[_rbP,_ra,_rk,_rX,_rr,_rg,_rz,_rbM,_rbN,_rc],[2,11115,_ws,7376,1547,5954,4040,3471,1537,_wc]⟩,⟨[_rbP,_ra,_rX,_rr,_rz,_rO,_rV,_rp,_rn,_rc],[3,2547,24,3,6060,1537,_wj,12005,1549,_wl]⟩,⟨[_rbP,_rbi,_ra,_rX,_rr,_rz,_rO,_rV,_rB,_rc],[3,12005,2547,24,3,6060,1537,_wj,1549,_wl]⟩,⟨[_rS,_rbx,_rbm,_rdb,_rf,_rz,_rO,_rc],[3,5,2,3,1,1,1,1]⟩,⟨[_rbP,_rbm,_rca,(_t _v36 (_k 1)),_ra,_rX,_rf,_rr,_rg,_rz,_rbt,(_l (_s _v6 _v7) (_m 32 _v36))],[1,4044,_wl,80000,12289,8,2022,1,5957,4042,482,_wa]⟩,⟨[_rbP,(_l (_k 1) _v36),_ra,_rX,_rr,_rz,_rO,_rV,(_l (_m 32 _v36) (_s _v6 _v7)),_re,_rc],[3,49568,998,24,3,_wB,1537,9049,1549,12005,_wl]⟩,⟨[_rbP,_rC,_rX,_rr,_rg,_rz,_rO,_rV,_rB,_rc],[3,14552,24,3,12005,6060,1537,_wj,1549,_wl]⟩,⟨[_rbP,_ra,_rG,_rX,_rr,_rg,_rz,_ry,_rM,_rx,_rc],[2,5330,2694,3120,390,1326,4040,2694,1157,_ws,_wc]⟩,⟨[_rbP,(_t _v37 (_k 5)),_ra,_rG,_rk,_rX,_rr,_rg,_rz,_ry,_reF,_rc],[5,222144,15639,9049,_wr,32324,5603,7943,10100,9049,3471,7988]⟩,⟨[(_t _v29 (_k 11)),(_l (_k 5) _v37),(_l (_a (_s _v3 _v0) _v1) (_m 32 _v29)),(_l (_m 64 _v37) (_s (_a (_s _v3 _v0) _v1) (_k 32)))],[32,64,1,1]⟩,⟨[_rcU,_rS,_r3,_rt,_rG,_rX,_rA,_rr,_ry,_rM],[6,1,3,4,1,16,3,2,1,1]⟩,⟨[_rS,(_t _v9 (_k 85)),_rG,_rX,_rA,_rr,_ry,_rQ,_re],[5,18,5,48,9,6,5,1,7]⟩,⟨[_rcO,_rS,_rbl,(_l (_k 85) _v9),_rdX,_rck,_rf,_rcP,_rcl,_rQ],[160,5,3,2,5,1024,1,5,4,1]⟩,⟨[_rcU,_rS,_rcx,_rG,_rA,_rcy,_ry,_rQ,_re],[18,5,1536,5,9,6,5,1,7]⟩,⟨[_rbP,_rbl,(_l (_k 85) _v9),_rdY,_rck,_ra,_rk,_rbA,_rf,_rcl,_rQ,_rp],[5,21656,21184,12505,3692288,29250,_wr,_wr,10592,14423,482,49995]⟩,⟨[_rcU,_rS,_rX,_rA,_rr,_ry,_rQ,_rbq,_re],[18,5,48,9,6,5,1,5,7]⟩]
private theorem _H4:FQ.allOkW 0 _L4=true:=by decide +kernel
private theorem _c4 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L4 i).rs:=FQ.applyCW e 0 _L4 _H4 i
private abbrev _L5:List FQ.C:=[⟨[_rcU,_r3,_rt,_rG,_rX,_rA,_rr,_rg,_ry,_rM],[6,3,5,1,16,3,2,1,1,1]⟩,⟨[_rbP,_rcO,_rcU,_rC,_rbl,_rck,_rt,_rk,_rbA,_rA,_rcP,_rcl,_rM],[1,80032,1922,3349,1059,639744,1933,_wa,_wa,961,_wc,_wd,_wl]⟩,⟨[_rcU,_rcx,_rt,_rG,_rA,_rcy,_rg,_ry,_rQ,_re],[18,1536,5,5,9,6,5,5,1,7]⟩,⟨[_rcO,_rcV,_rS,_rdX,_rck,_rf,_rcP,_rcl,_rQ,_rP],[160,2,5,5,1024,1,5,4,1,3]⟩,⟨[_rbP,_rS,_rdX,_rcx,_rt,_rG,_rk,_rbA,_rcy,_ry,_rP,_rc],[1,2626,3471,642304,1945,2504,_wa,_wa,2509,2504,2020,2986]⟩,⟨[_rbP,_rcV,_rdY,_rck,_ra,_rk,_rbA,_rf,_rcl,_rz,_rQ,_rp],[5,21184,12505,3692288,29250,_wr,_wr,10592,14423,21656,482,28339]⟩,⟨[_rbP,_rcx,_ra,_rG,_rk,_rbA,_rcy,_rz,_ry,_rM,_rp,_rc],[2,99840,4004,2694,_ws,_ws,390,4040,2694,1157,1326,_wc]⟩,⟨[_rbP,_rcO,_rcV,_rC,_rck,_rk,_rbA,_rf,_rcP,_rcl,_rz,_rQ,_rp],[5,400160,26186,16745,6253312,_wr,_wr,13093,12505,24427,29159,_wl,20836]⟩,⟨[_rbP,_rC,_rcx,_rG,_rk,_rbA,_rcy,_rz,_ry,_rM,_rp,_rc],[2,4004,99840,2694,_ws,_ws,390,4040,2694,1157,1326,_wc]⟩,⟨[_rbP,_rcO,_rcV,_rck,_ra,_rk,_rbA,_rf,_rcP,_rcl,_rz,_rb4,_rb5,_rP],[1,80032,15976,2167040,6332,_wa,_wa,7988,_wc,8465,_wb,_wl,_wl,9]⟩,⟨[_rbP,_rcx,_ra,_rk,_rbA,_rcy,_rg,_rz,_ry,_rM,_rbq,_rc],[2,99840,5330,_ws,_ws,390,1326,4040,2694,1157,2694,_wc]⟩,⟨[_rbh,_ra,_rX,_rs,_rb,_rg,_rx,_re,_rn,_ro],[1,13567,482,482,_wd,_wb,_wa,_wk,2022,_wl]⟩,⟨[_rbh,_ra,_rX,_rD,_rb,_rg,_ru,_rx,_re,_rn],[1,13567,_wc,_wc,_wd,_wb,_wl,_wa,_wk,2022]⟩,⟨[_rbh,_r3,_ra,_rU,_rb,_rj,_rx,_rn,_rc],[3,_wq,28769,1537,_wp,_wB,_wj,9049,_wl]⟩,⟨[_rbh,_rH,_rR,_ra,_rf,_r0,_rb,_rj,_rx,_re],[1,4044,_wl,_wi,2022,482,_wd,_wb,_wa,2977]⟩,⟨[_rbh,_ra,_rU,_rb,_rp,_rd,_rx,_rn,_rc],[3,10704,1537,_wp,_wB,_wq,_wj,9049,_wl]⟩,⟨[_rbh,_ra,_rU,_rb,_rg,_rB,_rE,_rd,_rx],[1,_wi,_wc,_wd,_wb,_wC,_wl,_wk,_wa]⟩,⟨[_rbh,_rX,_rs,_rb,_rl,_rj,_rm,_re,_ro,_rc],[1,5004,5004,_wd,4331,763,_wa,_wk,387,2309]⟩,⟨[_rbh,_rH,_ra,_rX,_rf,_rD,_rb,_ru,_rj,_rcg,_rm],[1,9998,13567,1,_wk,1,_wd,_wl,_wb,2977,_wa]⟩,⟨[_rbh,_rbm,_ra,_rX,_rf,_rD,_rb,_ru,_rj,_rm,_re],[1,4044,13567,1,2022,1,_wd,_wl,_wb,_wa,2977]⟩,⟨[_rbh,_rH,_ra,_rX,_rf,_rD,_rb,_ru,_rj,_rE,_rm],[1,9998,16544,1,_wk,1,_wd,6,_wb,2977,_wa]⟩,⟨[_rbh,_r3,_r0,_rb,_rl,_rj,_rm,_rn,_rc],[7,34993,33093,_wJ,28769,3793,_wu,1935,_wi]⟩,⟨[_rbh,_rH,_rR,_ra,_rf,_r0,_rb,_rj,_rm,_re],[1,4044,_wl,_wi,2022,2982,_wd,_wb,_wa,2977]⟩,⟨[_rbh,_rX,_rs,_rb,_rg,_rl,_rd,_rm,_ro,_rc],[1,5004,5004,_wd,763,4331,_wk,_wa,387,2309]⟩,⟨[_rbh,_ra,_rX,_rD,_rb,_ru,_rp,_rd,_rm,_rn],[1,3568,1,1,_wd,_wl,_wb,_wk,_wa,2022]⟩,⟨[_rbh,_ra,_rX,_rD,_rb,_rg,_rB,_rE,_rd,_rm],[1,_wi,1,1,_wd,_wb,_wC,_wl,_wk,_wa]⟩,⟨[_rbh,_ra,_rb,_ru,_rp,_rd,_rm,_rn,_rc],[2,7136,4998,5963,19994,9998,_ws,4045,1]⟩,⟨[_rbh,_r0,_rb,_rg,_rl,_rB,_rd,_rm,_rc],[7,33093,_wJ,3793,28769,1935,34993,_wu,_wi]⟩,⟨[_rbh,_r3,_rX,_rs,_rb,_rl,_rj,_ri,_ro,_rc],[1,_wk,4,4,_wd,4331,763,_wa,387,2309]⟩,⟨[_rbh,_rcd,_rX,_rf,_rs,_rx,_rb,_rl,_rj,_re,_rc],[7,3870,15593,1935,15593,_wu,_wJ,28769,3793,33058,_wi]⟩,⟨[_rbh,_rk,_rX,_rbz,_rb,_rl,_rj,_re,_ro,_rc],[1,_wa,5012,2504,_wd,4331,763,_wk,387,2309]⟩,⟨[_rbh,_rcd,_rR,_ra,_rf,_rb,_rl,_rj,_ri,_re],[1,8,_wo,_wi,4,_wd,2018,_wb,_wa,4995]⟩]
private theorem _H5:FQ.allOkW 0 _L5=true:=by decide +kernel
private theorem _c5 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L5 i).rs:=FQ.applyCW e 0 _L5 _H5 i
private abbrev _L6:List FQ.C:=[⟨[_rbh,_ra,_rX,_rD,_rb,_ru,_rl,_rj,_ri,_re],[1,11545,_wo,_wo,_wd,_wC,2022,_wb,_wa,_wk]⟩,⟨[_rbh,_r3,_rU,_rb,_rl,_rj,_ri,_rn,_rc],[7,34993,1907,_wJ,28769,3793,_wu,1935,_wi]⟩,⟨[_rbh,_rH,_rR,_ra,_rf,_rb,_rl,_rj,_ri,_re],[1,8,_wo,_wi,4,_wd,2018,_wb,_wa,4995]⟩,⟨[_rbh,_rS,_rX,_rs,_rb,_rl,_rd,_ri,_ro,_rc],[4,3815,16,16,9996,18087,19996,_wG,22,_wb]⟩,⟨[_rbh,_rC,_rX,_rs,_rb,_rg,_rl,_rd,_ri,_ro],[1,11545,4,4,_wd,_wb,2022,_wk,_wa,_wC]⟩,⟨[_rbh,_ra,_rX,_rD,_rb,_rg,_ru,_rd,_ri,_rn],[1,13567,_wo,_wo,_wd,_wb,_wl,_wk,_wa,2022]⟩,⟨[_rbh,_rU,_rb,_rl,_rp,_rd,_ri,_rn,_rc],[3,1901,_wp,10704,3793,_wq,_wj,1913,6551]⟩,⟨[_rbh,_rU,_rb,_rg,_rl,_rB,_rd,_ri,_rc],[7,1907,_wJ,3793,28769,1935,34993,_wu,_wi]⟩,⟨[_rbh,_ra,_rX,_rs,_rb,_rq,_rj,_rm,_re,_rc],[3,28769,15012,15012,_wp,9049,_wB,_wj,_wq,_wl]⟩,⟨[_rbh,_r3,_ra,_r0,_rb,_rj,_rm,_rn,_rc],[3,_wq,28769,5963,_wp,_wB,_wj,9049,_wl]⟩,⟨[_rbh,_ra,_rX,_rs,_rb,_rg,_rq,_rd,_rm,_rc],[3,28769,15012,15012,_wp,_wB,9049,_wq,_wj,_wl]⟩,⟨[_rbh,_ra,_rU,_rb,_rg,_rB,_rE,_rd,_rm],[1,_wi,1,_wd,_wb,_wC,_wl,_wk,_wa]⟩,⟨[_rbh,_r3,_ra,_rX,_rs,_rb,_rq,_rj,_ri,_rc],[3,_wq,28769,12,12,_wp,9049,_wB,_wj,_wl]⟩,⟨[_rbh,_rcd,_ra,_rf,_rx,_rb,_rq,_rj,_re,_rc],[3,15024,28769,7512,_wj,_wp,1537,_wB,7485,_wl]⟩,⟨[_rbh,_ra,_rk,_rX,_rbz,_rb,_rq,_rj,_re,_rc],[3,28769,_wj,15036,7512,_wp,9049,_wB,_wq,_wl]⟩,⟨[_rbh,_rcd,_rR,_ra,_rk,_rbA,_rf,_rb,_rj,_ri,_re],[1,4044,_wl,_wi,2018,2018,2022,_wd,_wb,482,2977]⟩,⟨[_rbh,_ra,_rX,_rD,_rb,_ru,_rj,_ri,_re,_rn],[1,13567,_wo,_wo,_wd,_wl,_wb,_wa,_wk,2022]⟩,⟨[_rbh,_r3,_ra,_rb,_rq,_rj,_ri,_rn,_rc],[3,_wq,28769,_wp,9037,_wB,_wj,12,_wl]⟩,⟨[_rbh,_rH,_rR,_ra,_rf,_rU,_rb,_rj,_ri,_re],[1,4044,_wl,_wi,2022,2018,_wd,_wb,_wa,2977]⟩,⟨[_rbh,_ra,_rb,_rq,_rp,_rd,_ri,_rn,_rc],[3,10704,_wp,9037,_wB,_wq,_wj,12,_wl]⟩,⟨[_rbh,_ra,_rX,_rs,_rb,_rq,_rp,_rd,_ri,_rc],[3,10704,12,12,_wp,9049,_wB,_wq,_wj,_wl]⟩,⟨[_rbh,_rS,_rX,_rs,_rb,_rq,_rl,_rd,_ri,_rc],[4,3793,16,16,9996,22,_wB,19996,_wG,_wb]⟩,⟨[_rbh,_rbi,_ra,_rX,_rs,_rb,_rE,_r6,_rd,_ri],[1,_wb,6551,4,4,_wd,_wl,_wC,_wk,_wa]⟩,⟨[_rbh,_rde,_ra,_rf,_rx,_rb,_rg,_r6,_rd,_rc],[3,15024,28769,7512,_wj,_wp,_wB,1537,7485,_wl]⟩,⟨[_rbh,_ra,_rk,_rX,_rbz,_rb,_rg,_r6,_rd,_rc],[3,28769,_wj,15036,7512,_wp,_wB,9049,_wq,_wl]⟩,⟨[_rbh,_rde,_ra,_rk,_rbA,_rf,_rci,_rb,_rg,_rd,_rc],[3,18098,28769,_wj,9037,9049,1537,_wp,_wB,5948,_wl]⟩,⟨[_rbh,_rC,_rX,_rs,_rb,_rg,_rq,_rE,_rd,_ri],[1,_wi,4,4,_wd,_wb,_wC,_wl,_wk,_wa]⟩,⟨[_rbh,_ra,_rX,_rD,_rb,_rg,_rB,_rE,_rd,_ri],[1,_wi,_wo,_wo,_wd,_wb,_wC,_wl,_wk,_wa]⟩,⟨[_rbh,_ra,_rU,_rb,_rg,_rB,_rE,_rd,_ri],[1,_wi,_wo,_wd,_wb,_wC,_wl,_wk,_wa]⟩,⟨[_rbQ,_ra,_rk,_rX,_rr,_rg,_rz,_rcj,_ro,_rc],[1,9619,_wa,2548,631,6051,2020,626,1537,482]⟩,⟨[_rbQ,_ra,_rk,_rX,_rr,_rg,_rz,_rbM,_rbN,_rc],[2,11553,_ws,7376,1547,5954,4040,3471,1537,_wc]⟩,⟨[_rbQ,_ra,_rX,_rr,_rz,_rO,_rV,_rp,_rn,_rc],[3,3204,24,3,6060,1537,_wj,12005,1549,_wl]⟩]
private theorem _H6:FQ.allOkW 0 _L6=true:=by decide +kernel
private theorem _c6 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L6 i).rs:=FQ.applyCW e 0 _L6 _H6 i
private abbrev _L7:List FQ.C:=[⟨[_rbQ,_rbi,_ra,_rX,_rr,_rz,_rO,_rV,_rB,_rc],[3,12005,3204,24,3,6060,1537,_wj,1549,_wl]⟩,⟨[_rbQ,_rbm,_rca,(_t _v36 (_k 1)),_ra,_rX,_rf,_rr,_rg,_rz,_rbt,(_l (_s _v6 _v7) (_m 32 _v36))],[1,4044,_wl,80000,12508,8,2022,1,5957,4042,482,_wa]⟩,⟨[_rbQ,(_l (_k 1) _v36),_ra,_rX,_rr,_rz,_rO,_rV,(_l (_m 32 _v36) (_s _v6 _v7)),_re,_rc],[3,49568,1655,24,3,_wB,1537,9049,1549,12005,_wl]⟩,⟨[_rbQ,_rC,_rX,_rr,_rg,_rz,_rO,_rV,_rB,_rc],[3,15209,24,3,12005,6060,1537,_wj,1549,_wl]⟩,⟨[_rbQ,_ra,_rG,_rX,_rr,_rg,_rz,_ry,_rM,_rx,_rc],[2,5768,2694,3120,390,1326,4040,2694,1157,_ws,_wc]⟩,⟨[_rbQ,(_t _v37 (_k 5)),_ra,_rG,_rk,_rX,_rr,_rg,_rz,_ry,_reF,_rc],[5,222144,16734,9049,_wr,32324,5603,7943,10100,9049,3471,7988]⟩,⟨[_rbQ,_rbl,(_l (_k 85) _v9),_rdY,_rck,_ra,_rk,_rbA,_rf,_rcl,_rQ,_rp],[5,21656,21184,12505,3692288,30345,_wr,_wr,10592,14423,482,49995]⟩,⟨[_rbQ,_rcO,_rcU,_rC,_rbl,_rck,_rt,_rk,_rbA,_rA,_rcP,_rcl,_rM],[1,80032,1922,3568,1059,639744,1933,_wa,_wa,961,_wc,_wd,_wl]⟩,⟨[_rbQ,_rS,_rdX,_rcx,_rt,_rG,_rk,_rbA,_rcy,_ry,_rP,_rc],[1,2407,3471,642304,1945,2504,_wa,_wa,2509,2504,2020,2986]⟩,⟨[_rbQ,_rcV,_rdY,_rck,_ra,_rk,_rbA,_rf,_rcl,_rz,_rQ,_rp],[5,21184,12505,3692288,30345,_wr,_wr,10592,14423,21656,482,28339]⟩,⟨[_rbQ,_rcx,_ra,_rG,_rk,_rbA,_rcy,_rz,_ry,_rM,_rp,_rc],[2,99840,4442,2694,_ws,_ws,390,4040,2694,1157,1326,_wc]⟩,⟨[_rbQ,_rcO,_rcV,_rC,_rck,_rk,_rbA,_rf,_rcP,_rcl,_rz,_rQ,_rp],[5,400160,26186,17840,6253312,_wr,_wr,13093,12505,24427,29159,_wl,20836]⟩,⟨[_rbQ,_rC,_rcx,_rG,_rk,_rbA,_rcy,_rz,_ry,_rM,_rp,_rc],[2,4442,99840,2694,_ws,_ws,390,4040,2694,1157,1326,_wc]⟩,⟨[_rbQ,_rcO,_rcV,_rck,_ra,_rk,_rbA,_rf,_rcP,_rcl,_rz,_rb4,_rb5,_rP],[1,80032,15976,2167040,6551,_wa,_wa,7988,_wc,8465,_wb,_wl,_wl,9]⟩,⟨[_rbQ,_rcx,_ra,_rk,_rbA,_rcy,_rg,_rz,_ry,_rM,_rbq,_rc],[2,99840,5768,_ws,_ws,390,1326,4040,2694,1157,2694,_wc]⟩,⟨[_rw,_rI,_rs,_rb,_rl,_rj,_rm,_re,_ro,_rc],[5,25025,25025,12495,18256,18251,_wr,24995,9158,7936]⟩,⟨[_rw,_rH,_ra,_rI,_rf,_rD,_rb,_ru,_rj,_rcg,_rm],[1,9998,_wG,1,_wk,1,_wd,_wm,_wb,2935,_wa]⟩,⟨[_rw,_rbm,_ra,_rI,_rf,_rD,_rb,_ru,_rj,_rm,_re],[1,4128,_wG,1,2064,1,_wd,_wm,_wb,_wa,2935]⟩,⟨[_rw,_rH,_ra,_rI,_rf,_rD,_rb,_ru,_rj,_rE,_rm],[1,9998,12935,1,_wk,1,_wd,7,_wb,2935,_wa]⟩,⟨[_rt,_rI,_rD,_ru,_rj,_rch],[1,1,1,1,1,1]⟩,⟨[_rw,_r3,_r0,_rb,_rl,_rj,_rm,_rn,_rc],[7,34993,25877,_wJ,_wU,18225,_wu,9158,_wn]⟩,⟨[_rw,_rH,_rR,_ra,_rf,_r0,_rb,_rj,_rm,_re],[1,4128,_wm,_wn,2064,2941,_wd,_wb,_wa,2935]⟩,⟨[_rw,_rI,_rs,_rb,_rg,_rl,_rd,_rm,_ro,_rc],[5,25025,25025,12495,18251,18256,24995,_wr,9158,7936]⟩,⟨[_rw,_ra,_rI,_rD,_rb,_ru,_rp,_rd,_rm,_rn],[1,1,1,1,_wd,_wm,_wb,_wk,_wa,2064]⟩,⟨[_rw,_ra,_rI,_rD,_rb,_rg,_rB,_rE,_rd,_rm],[1,_wn,1,1,_wd,_wb,_wx,_wm,_wk,_wa]⟩,⟨[_rw,_r0,_rb,_rl,_rp,_rd,_rm,_rn,_rc],[1,1961,_wd,1,6075,_wk,_wa,3044,981]⟩,⟨[_rw,_r0,_rb,_rg,_rl,_rB,_rd,_rm,_rc],[7,25877,_wJ,18225,_wU,9158,34993,_wu,_wn]⟩,⟨[_rdf,_rt,_rI,_rA,_rs,_rl,_rj,_re,_ro],[2,1,1,1,1,1,1,1,1]⟩,⟨[_rw,_rbo,_r3,_rf,_rb,_rl,_rj,_ri,_ro,_rc],[5,50,24970,25,12495,18236,18231,_wr,9123,7941]⟩,⟨[_rw,_rbo,_rI,_rf,_rs,_rx,_rb,_rl,_rj,_re,_rc],[7,18316,8377,9158,8377,_wu,_wJ,_wU,18225,25835,_wn]⟩,⟨[_rw,_rk,_rI,_rbz,_rb,_rl,_rj,_re,_ro,_rc],[5,_wr,25075,12525,12495,18256,18251,24995,9158,7936]⟩,⟨[_rI,_rs,_rdW],[4,1,1]⟩]
private theorem _H7:FQ.allOkW 0 _L7=true:=by decide +kernel
private theorem _c7 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L7 i).rs:=FQ.applyCW e 0 _L7 _H7 i
private abbrev _L8:List FQ.C:=[⟨[_rI,_rs,_rD],[2,1,1]⟩,⟨[_rw,_rbo,_rb9,_rbF,_rf,_rK,_rl,_rj,_rv,_re,_rc],[7,35070,8377,280000,17535,7,9855,18225,_wu,17458,_wn]⟩,⟨[(_t _v26 (_k 0)),_rt,_rs,_rl,_rj,_reG,_re,_ro],[2,1,1,1,1,1,1,1]⟩,⟨[(_l (_k 0) _v26),_rbl,_rb9,_rt,_rci,_rj,_reH,_rc],[2,1,3,7,1,3,1,1]⟩,⟨[_rw,_rbo,_rR,_ra,_rf,_rb,_rl,_rj,_ri,_re],[1,10,_wo,_wn,5,_wd,2059,_wb,_wa,4994]⟩,⟨[_rw,_ra,_rI,_rD,_rb,_ru,_rj,_ri,_re,_rn],[1,_wG,_wo,_wo,_wd,_wm,_wb,_wa,_wk,2064]⟩,⟨[_rw,_r3,_rU,_rb,_rl,_rj,_ri,_rn,_rc],[7,34993,9123,_wJ,_wU,18225,_wu,9158,_wn]⟩,⟨[_rw,_rH,_rR,_ra,_rf,_rb,_rl,_rj,_ri,_re],[1,10,_wo,_wn,5,_wd,2059,_wb,_wa,4994]⟩,⟨[_rdf,_rt,_rI,_rA,_rs,_rg,_rl,_rd,_ro],[2,1,1,1,1,1,1,1,1]⟩,⟨[_rw,_rbo,_rI,_rf,_rs,_rx,_rb,_rg,_rl,_rd,_rc],[7,18316,8377,9158,8377,_wu,_wJ,18225,_wU,25835,_wn]⟩,⟨[_rw,_rk,_rI,_rbz,_rb,_rg,_rl,_rd,_ro,_rc],[5,_wr,25075,12525,12495,18251,18256,24995,9158,7936]⟩,⟨[_rw,_rbo,_rS,_rf,_rb,_rl,_rp,_rd,_ri,_ro],[1,10,2058,5,_wd,2059,_wb,4994,_wa,_wo]⟩,⟨[_rw,_rbo,_rbv,_rC,_rcQ,_rf,_rK,_rp,_rd,_rv,_ro],[1,_wg,441,442,_wf,_we,1,_wb,_wh,_wa,_wc]⟩,⟨[_rdL,_rdg,_rt,_rA,_rb,_rg,_rl,_rd,_ri,_rT,_ro],[2,16,1,1,1,1,1,1,1,1,1]⟩,⟨[_rw,_rcd,_rdh,_rbv,_rC,_rf,_rK,_rp,_rd,_rv,_ro],[1,_wg,_wf,441,442,_we,1,_wb,_wh,_wa,_wc]⟩,⟨[(_l (_k 3) _v11),(_t _v9 (_k 24)),_rt,_rA,_rb,_rg,_rl,_rd,_ri,_rT,_ro],[16,2,1,1,1,1,1,1,1,1,1]⟩,⟨[_rw,_rcW,_rdi,_rbv,_rC,_rf,_rK,_rp,_rd,_rv,_ro],[1,_wg,_wf,441,442,_we,1,_wb,_wh,_wa,_wc]⟩,⟨[(_l (_k 4) _v11),_rdM,_rt,_rA,_rb,_rg,_rl,_rd,_ri,_rT,_ro],[16,2,1,1,1,1,1,1,1,1,1]⟩,⟨[_rw,_rb6,_rdj,_rbv,_rC,_rf,_rK,_rp,_rd,_rv,_ro],[1,_wg,_wf,441,442,_we,1,_wb,_wh,_wa,_wc]⟩,⟨[(_l (_k 5) _v11),(_t _v9 (_k 40)),_rt,_rA,_rb,_rg,_rl,_rd,_ri,_rT,_ro],[16,2,1,1,1,1,1,1,1,1,1]⟩,⟨[_rw,_rdZ,_rdk,_rbv,_rC,_rf,_rK,_rp,_rd,_rv,_ro],[1,_wg,_wf,441,442,_we,1,_wb,_wh,_wa,_wc]⟩,⟨[(_l (_k 6) _v11),(_t _v9 (_k 48)),_rt,_rA,_rb,_rg,_rl,_rd,_ri,_rT,_ro],[16,2,1,1,1,1,1,1,1,1,1]⟩,⟨[_rw,_rd0,_rdl,_rbv,_rC,_rf,_rK,_rp,_rd,_rv,_ro],[1,_wg,_wf,441,442,_we,1,_wb,_wh,_wa,_wc]⟩,⟨[(_l (_k 7) _v11),(_t _v9 (_k 56)),_rt,_rA,_rb,_rg,_rl,_rd,_ri,_rT,_ro],[16,2,1,1,1,1,1,1,1,1,1]⟩,⟨[_rw,_rd1,_rdm,_rbv,_rC,_rf,_rK,_rp,_rd,_rv,_ro],[1,_wg,_wf,441,442,_we,1,_wb,_wh,_wa,_wc]⟩,⟨[(_l (_k 8) _v11),(_t _v9 (_k 64)),_rt,_rA,_rb,_rg,_rl,_rd,_ri,_rT,_ro],[16,2,1,1,1,1,1,1,1,1,1]⟩,⟨[_rw,_rd2,_rdn,_rbv,_rC,_rf,_rK,_rp,_rd,_rv,_ro],[1,_wg,_wf,441,442,_we,1,_wb,_wh,_wa,_wc]⟩,⟨[(_l (_k 9) _v11),(_t _v9 (_k 72)),_rt,_rA,_rb,_rg,_rl,_rd,_ri,_rT,_ro],[16,2,1,1,1,1,1,1,1,1,1]⟩,⟨[_rw,_rd3,_rdo,_rbv,_rC,_rf,_rK,_rp,_rd,_rv,_ro],[1,_wg,_wf,441,442,_we,1,_wb,_wh,_wa,_wc]⟩,⟨[(_l (_k 10) _v11),(_t _v9 (_k 80)),_rt,_rA,_rb,_rg,_rl,_rd,_ri,_rT,_ro],[16,2,1,1,1,1,1,1,1,1,1]⟩,⟨[_rw,_rd4,_rdp,_rbv,_rC,_rf,_rK,_rp,_rd,_rv,_ro],[1,_wg,_wf,441,442,_we,1,_wb,_wh,_wa,_wc]⟩,⟨[(_l (_k 11) _v11),(_t _v9 (_k 88)),_rt,_rA,_rb,_rg,_rl,_rd,_ri,_rT,_ro],[16,2,1,1,1,1,1,1,1,1,1]⟩]
private theorem _H8:FQ.allOkW 0 _L8=true:=by decide +kernel
private theorem _c8 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L8 i).rs:=FQ.applyCW e 0 _L8 _H8 i
private abbrev _L9:List FQ.C:=[⟨[_rw,_rd5,_rdq,_rbv,_rC,_rf,_rK,_rp,_rd,_rv,_ro],[1,_wg,_wf,441,442,_we,1,_wb,_wh,_wa,_wc]⟩,⟨[(_l (_k 12) _v11),(_t _v9 (_k 96)),_rt,_rA,_rb,_rg,_rl,_rd,_ri,_rT,_ro],[16,2,1,1,1,1,1,1,1,1,1]⟩,⟨[_rw,_rd6,_rdr,_rbv,_rC,_rf,_rK,_rp,_rd,_rv,_ro],[1,_wg,_wf,441,442,_we,1,_wb,_wh,_wa,_wc]⟩,⟨[(_l (_k 13) _v11),(_t _v9 (_k 104)),_rt,_rA,_rb,_rg,_rl,_rd,_ri,_rT,_ro],[16,2,1,1,1,1,1,1,1,1,1]⟩,⟨[_rw,_rd7,_rds,_rbv,_rC,_rf,_rK,_rp,_rd,_rv,_ro],[1,_wg,_wf,441,442,_we,1,_wb,_wh,_wa,_wc]⟩,⟨[(_l (_k 14) _v11),(_t _v9 (_k 112)),_rt,_rA,_rb,_rg,_rl,_rd,_ri,_rT,_ro],[16,2,1,1,1,1,1,1,1,1,1]⟩,⟨[_rw,_rd8,_rdt,_rbv,_rC,_rf,_rK,_rp,_rd,_rv,_ro],[1,_wg,_wf,441,442,_we,1,_wb,_wh,_wa,_wc]⟩,⟨[(_l (_k 15) _v11),(_t _v9 (_k 120)),_rt,_rA,_rb,_rg,_rl,_rd,_ri,_rT,_ro],[16,2,1,1,1,1,1,1,1,1,1]⟩,⟨[_rw,_rd9,_rdu,_rbv,_rC,_rf,_rK,_rp,_rd,_rv,_ro],[1,_wg,_wf,441,442,_we,1,_wb,_wh,_wa,_wc]⟩,⟨[(_l (_k 16) _v11),(_t _v9 (_k 128)),_rt,_rA,_rb,_rg,_rl,_rd,_ri,_rT,_ro],[16,2,1,1,1,1,1,1,1,1,1]⟩,⟨[_rw,_rea,_rdv,_rbv,_rC,_rf,_rK,_rp,_rd,_rv,_ro],[1,_wg,_wf,441,442,_we,1,_wb,_wh,_wa,_wc]⟩,⟨[(_l (_k 17) _v11),(_t _v9 (_k 136)),_rt,_rA,_rb,_rg,_rl,_rd,_ri,_rT,_ro],[16,2,1,1,1,1,1,1,1,1,1]⟩,⟨[_rw,_reb,_rdw,_rbv,_rC,_rf,_rK,_rp,_rd,_rv,_ro],[1,_wg,_wf,441,442,_we,1,_wb,_wh,_wa,_wc]⟩,⟨[(_l (_k 18) _v11),(_t _v9 (_k 144)),_rt,_rA,_rb,_rg,_rl,_rd,_ri,_rT,_ro],[16,2,1,1,1,1,1,1,1,1,1]⟩,⟨[_rw,_rec,_rdx,_rbv,_rC,_rf,_rK,_rp,_rd,_rv,_ro],[1,_wg,_wf,441,442,_we,1,_wb,_wh,_wa,_wc]⟩,⟨[(_l (_k 19) _v11),(_t _v9 (_k 152)),_rt,_rA,_rb,_rg,_rl,_rd,_ri,_rT,_ro],[16,2,1,1,1,1,1,1,1,1,1]⟩,⟨[_rw,_red,_rdy,_rbv,_rC,_rf,_rK,_rp,_rd,_rv,_ro],[1,_wg,_wf,441,442,_we,1,_wb,_wh,_wa,_wc]⟩,⟨[(_l (_k 20) _v11),(_t _v9 (_k 160)),_rt,_rA,_rb,_rg,_rl,_rd,_ri,_rT,_ro],[16,2,1,1,1,1,1,1,1,1,1]⟩,⟨[_rw,_ree,_rdz,_rbv,_rC,_rf,_rK,_rp,_rd,_rv,_ro],[1,_wg,_wf,441,442,_we,1,_wb,_wh,_wa,_wc]⟩,⟨[(_l (_k 21) _v11),(_t _v9 (_k 168)),_rt,_rA,_rb,_rg,_rl,_rd,_ri,_rT,_ro],[16,2,1,1,1,1,1,1,1,1,1]⟩,⟨[_rw,_ref,_rdA,_rbv,_rC,_rf,_rK,_rp,_rd,_rv,_ro],[1,_wg,_wf,441,442,_we,1,_wb,_wh,_wa,_wc]⟩,⟨[(_l (_k 22) _v11),(_t _v9 (_k 176)),_rt,_rA,_rb,_rg,_rl,_rd,_ri,_rT,_ro],[16,2,1,1,1,1,1,1,1,1,1]⟩,⟨[_rw,_reg,_rdB,_rbv,_rC,_rf,_rK,_rp,_rd,_rv,_ro],[1,_wg,_wf,441,442,_we,1,_wb,_wh,_wa,_wc]⟩,⟨[(_l (_k 23) _v11),(_t _v9 (_k 184)),_rt,_rA,_rb,_rg,_rl,_rd,_ri,_rT,_ro],[16,2,1,1,1,1,1,1,1,1,1]⟩,⟨[_rw,_reh,_rdC,_rbv,_rC,_rf,_rK,_rp,_rd,_rv,_ro],[1,_wg,_wf,441,442,_we,1,_wb,_wh,_wa,_wc]⟩,⟨[(_l (_k 24) _v11),(_t _v9 (_k 192)),_rt,_rA,_rb,_rg,_rl,_rd,_ri,_rT,_ro],[16,2,1,1,1,1,1,1,1,1,1]⟩,⟨[_rw,_rei,_rdD,_rbv,_rC,_rf,_rK,_rp,_rd,_rv,_ro],[1,_wg,_wf,441,442,_we,1,_wb,_wh,_wa,_wc]⟩,⟨[(_l (_k 25) _v11),(_t _v9 (_k 200)),_rt,_rA,_rb,_rg,_rl,_rd,_ri,_rT,_ro],[16,2,1,1,1,1,1,1,1,1,1]⟩,⟨[_rw,_rej,_rdE,_rbv,_rC,_rf,_rK,_rp,_rd,_rv,_ro],[1,_wg,_wf,441,442,_we,1,_wb,_wh,_wa,_wc]⟩,⟨[_rw,_rdF,_rb,_rg,_rl,_rp,_rd,_ri,_rT,_ro],[1,80,2504,2063,2064,7936,_wk,_we,5,_wx]⟩,⟨[_rw,_rbo,_rcG,_rf,_rb,_rg,_rd,_ri,_ro,_rc],[5,50,18236,25,12495,18231,24970,_wr,9123,7941]⟩,⟨[_rw,_rbo,_rS,_rf,_rb,_rl,_rd,_ri,_ro,_rc],[4,40,18231,20,9996,18235,19976,_wG,6,_wb]⟩]
private theorem _H9:FQ.allOkW 0 _L9=true:=by decide +kernel
private theorem _c9 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L9 i).rs:=FQ.applyCW e 0 _L9 _H9 i
private abbrev _L10:List FQ.C:=[⟨[_rw,_rbo,_rC,_rcQ,_rf,_rK,_rg,_rE,_rd,_rv,_ro],[1,_wg,_wI,_wf,_we,1,_wb,441,_wh,_wa,_wc]⟩,⟨[_rdg,_rdL,_rt,_rA,_rb,_rg,_rl,_rd,_ri,_rT,_ro],[16,2,1,1,1,1,1,1,1,1,1]⟩,⟨[_rw,_rdh,_rC,_rcd,_rf,_rK,_rg,_rE,_rd,_rv,_ro],[1,_wf,_wI,_wg,_we,1,_wb,441,_wh,_wa,_wc]⟩,⟨[_rw,_rcW,_rdi,_rC,_rf,_rK,_rg,_rE,_rd,_rv,_ro],[1,_wg,_wf,_wI,_we,1,_wb,441,_wh,_wa,_wc]⟩,⟨[_rw,_rb6,_rdj,_rC,_rf,_rK,_rg,_rE,_rd,_rv,_ro],[1,_wg,_wf,_wI,_we,1,_wb,441,_wh,_wa,_wc]⟩,⟨[_rw,_rdZ,_rdk,_rC,_rf,_rK,_rg,_rE,_rd,_rv,_ro],[1,_wg,_wf,_wI,_we,1,_wb,441,_wh,_wa,_wc]⟩,⟨[_rw,_rd0,_rdl,_rC,_rf,_rK,_rg,_rE,_rd,_rv,_ro],[1,_wg,_wf,_wI,_we,1,_wb,441,_wh,_wa,_wc]⟩,⟨[_rw,_rd1,_rdm,_rC,_rf,_rK,_rg,_rE,_rd,_rv,_ro],[1,_wg,_wf,_wI,_we,1,_wb,441,_wh,_wa,_wc]⟩,⟨[_rw,_rd2,_rdn,_rC,_rf,_rK,_rg,_rE,_rd,_rv,_ro],[1,_wg,_wf,_wI,_we,1,_wb,441,_wh,_wa,_wc]⟩,⟨[_rw,_rd3,_rdo,_rC,_rf,_rK,_rg,_rE,_rd,_rv,_ro],[1,_wg,_wf,_wI,_we,1,_wb,441,_wh,_wa,_wc]⟩,⟨[_rw,_rd4,_rdp,_rC,_rf,_rK,_rg,_rE,_rd,_rv,_ro],[1,_wg,_wf,_wI,_we,1,_wb,441,_wh,_wa,_wc]⟩,⟨[_rw,_rd5,_rdq,_rC,_rf,_rK,_rg,_rE,_rd,_rv,_ro],[1,_wg,_wf,_wI,_we,1,_wb,441,_wh,_wa,_wc]⟩,⟨[_rw,_rd6,_rdr,_rC,_rf,_rK,_rg,_rE,_rd,_rv,_ro],[1,_wg,_wf,_wI,_we,1,_wb,441,_wh,_wa,_wc]⟩,⟨[_rw,_rd7,_rds,_rC,_rf,_rK,_rg,_rE,_rd,_rv,_ro],[1,_wg,_wf,_wI,_we,1,_wb,441,_wh,_wa,_wc]⟩,⟨[_rw,_rd8,_rdt,_rC,_rf,_rK,_rg,_rE,_rd,_rv,_ro],[1,_wg,_wf,_wI,_we,1,_wb,441,_wh,_wa,_wc]⟩,⟨[_rw,_rd9,_rdu,_rC,_rf,_rK,_rg,_rE,_rd,_rv,_ro],[1,_wg,_wf,_wI,_we,1,_wb,441,_wh,_wa,_wc]⟩,⟨[_rw,_rea,_rdv,_rC,_rf,_rK,_rg,_rE,_rd,_rv,_ro],[1,_wg,_wf,_wI,_we,1,_wb,441,_wh,_wa,_wc]⟩,⟨[_rw,_reb,_rdw,_rC,_rf,_rK,_rg,_rE,_rd,_rv,_ro],[1,_wg,_wf,_wI,_we,1,_wb,441,_wh,_wa,_wc]⟩,⟨[_rw,_rec,_rdx,_rC,_rf,_rK,_rg,_rE,_rd,_rv,_ro],[1,_wg,_wf,_wI,_we,1,_wb,441,_wh,_wa,_wc]⟩,⟨[_rw,_red,_rdy,_rC,_rf,_rK,_rg,_rE,_rd,_rv,_ro],[1,_wg,_wf,_wI,_we,1,_wb,441,_wh,_wa,_wc]⟩,⟨[_rw,_ree,_rdz,_rC,_rf,_rK,_rg,_rE,_rd,_rv,_ro],[1,_wg,_wf,_wI,_we,1,_wb,441,_wh,_wa,_wc]⟩,⟨[_rw,_ref,_rdA,_rC,_rf,_rK,_rg,_rE,_rd,_rv,_ro],[1,_wg,_wf,_wI,_we,1,_wb,441,_wh,_wa,_wc]⟩,⟨[_rw,_reg,_rdB,_rC,_rf,_rK,_rg,_rE,_rd,_rv,_ro],[1,_wg,_wf,_wI,_we,1,_wb,441,_wh,_wa,_wc]⟩,⟨[_rw,_reh,_rdC,_rC,_rf,_rK,_rg,_rE,_rd,_rv,_ro],[1,_wg,_wf,_wI,_we,1,_wb,441,_wh,_wa,_wc]⟩,⟨[_rw,_rei,_rdD,_rC,_rf,_rK,_rg,_rE,_rd,_rv,_ro],[1,_wg,_wf,_wI,_we,1,_wb,441,_wh,_wa,_wc]⟩,⟨[_rw,_rej,_rdE,_rC,_rf,_rK,_rg,_rE,_rd,_rv,_ro],[1,_wg,_wf,_wI,_we,1,_wb,441,_wh,_wa,_wc]⟩,⟨[_rw,_rdF,_rC,_rb,_rg,_rl,_rd,_ri,_rT,_ro],[1,80,7936,2504,_wb,2064,_wk,_we,5,_wx]⟩,⟨[_rw,_ra,_rI,_rD,_rb,_rg,_ru,_rl,_rd,_ri],[1,7936,_wo,_wo,_wd,_wb,_wx,2064,_wk,_wa]⟩,⟨[_rw,_rU,_rb,_rl,_rp,_rd,_ri,_rn,_rc],[1,3039,_wd,1,6075,_wk,_wa,3044,981]⟩,⟨[_rw,_rU,_rb,_rg,_rl,_rB,_rd,_ri,_rc],[7,9123,_wJ,18225,_wU,9158,34993,_wu,_wn]⟩,⟨[_rw,_ra,_rI,_rs,_rb,_rq,_rj,_rm,_re,_rc],[3,_wU,15015,15015,_wp,_wD,_wt,_wj,_wq,_wm]⟩,⟨[_rw,_r3,_ra,_r0,_rb,_rj,_rm,_rn,_rc],[3,_wq,_wU,5881,_wp,_wt,_wj,_wD,_wm]⟩]
private theorem _H10:FQ.allOkW 0 _L10=true:=by decide +kernel
private theorem _c10 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L10 i).rs:=FQ.applyCW e 0 _L10 _H10 i
private abbrev _L11:List FQ.C:=[⟨[_rw,_ra,_rI,_rs,_rb,_rg,_rq,_rd,_rm,_rc],[3,_wU,15015,15015,_wp,_wt,_wD,_wq,_wj,_wm]⟩,⟨[_rw,_ra,_r0,_rb,_rp,_rd,_rm,_rn,_rc],[3,3,5881,_wp,_wt,_wq,_wj,_wD,_wm]⟩,⟨[_rw,_ra,_rU,_rb,_rg,_rB,_rE,_rd,_rm],[1,_wn,1,_wd,_wb,_wx,_wm,_wk,_wa]⟩,⟨[_rw,_r3,_ra,_rI,_rs,_rb,_rq,_rj,_ri,_rc],[3,_wq,_wU,15,15,_wp,_wD,_wt,_wj,_wm]⟩,⟨[_rdf,_rI,_rA,_rs,_rq,_re],[2,1,1,1,1,1]⟩,⟨[_rw,_rbo,_ra,_rf,_rx,_rb,_rq,_rj,_re,_rc],[3,15030,_wU,7515,_wj,_wp,1619,_wt,7482,_wm]⟩,⟨[_rw,_ra,_rk,_rI,_rbz,_rb,_rq,_rj,_re,_rc],[3,_wU,_wj,15045,7515,_wp,_wD,_wt,_wq,_wm]⟩,⟨[_rw,_rbo,_rb9,_rbF,_rf,_rK,_rq,_rj,_rv,_re,_rc],[7,35070,_wU,280000,17535,7,9855,18225,_wu,17458,_wn]⟩,⟨[(_t _v26 (_k 0)),_rs,_rq,_reG,_re],[2,1,1,1,1]⟩,⟨[_rw,_rcQ,_rbo,_rR,_rN,_ra,_rf,_rK,_rj,_rv,_re],[1,_wf,_wg,_wc,441,_wn,_we,1,_wb,_wa,_wh]⟩,⟨[_rdg,_rdL,_rA,_rb,_rq,_ri,_rT,_re],[16,2,1,1,1,1,1,1]⟩,⟨[_rw,_rcd,_rdh,_rR,_rN,_ra,_rf,_rK,_rj,_rv,_re],[1,_wg,_wf,_wc,441,_wn,_we,1,_wb,_wa,_wh]⟩,⟨[(_l (_k 3) _v11),(_t _v9 (_k 24)),_rA,_rb,_rq,_ri,_rT,_re],[16,2,1,1,1,1,1,1]⟩,⟨[_rw,_rcW,_rdi,_rR,_rN,_ra,_rf,_rK,_rj,_rv,_re],[1,_wg,_wf,_wc,441,_wn,_we,1,_wb,_wa,_wh]⟩,⟨[(_l (_k 4) _v11),_rdM,_rA,_rb,_rq,_ri,_rT,_re],[16,2,1,1,1,1,1,1]⟩,⟨[_rw,_rb6,_rdj,_rR,_rN,_ra,_rf,_rK,_rj,_rv,_re],[1,_wg,_wf,_wc,441,_wn,_we,1,_wb,_wa,_wh]⟩,⟨[(_l (_k 5) _v11),(_t _v9 (_k 40)),_rA,_rb,_rq,_ri,_rT,_re],[16,2,1,1,1,1,1,1]⟩,⟨[_rw,_rdZ,_rdk,_rR,_rN,_ra,_rf,_rK,_rj,_rv,_re],[1,_wg,_wf,_wc,441,_wn,_we,1,_wb,_wa,_wh]⟩,⟨[(_l (_k 6) _v11),(_t _v9 (_k 48)),_rA,_rb,_rq,_ri,_rT,_re],[16,2,1,1,1,1,1,1]⟩,⟨[_rw,_rd0,_rdl,_rR,_rN,_ra,_rf,_rK,_rj,_rv,_re],[1,_wg,_wf,_wc,441,_wn,_we,1,_wb,_wa,_wh]⟩,⟨[(_l (_k 7) _v11),(_t _v9 (_k 56)),_rA,_rb,_rq,_ri,_rT,_re],[16,2,1,1,1,1,1,1]⟩,⟨[_rw,_rd1,_rdm,_rR,_rN,_ra,_rf,_rK,_rj,_rv,_re],[1,_wg,_wf,_wc,441,_wn,_we,1,_wb,_wa,_wh]⟩,⟨[(_l (_k 8) _v11),(_t _v9 (_k 64)),_rA,_rb,_rq,_ri,_rT,_re],[16,2,1,1,1,1,1,1]⟩,⟨[_rw,_rd2,_rdn,_rR,_rN,_ra,_rf,_rK,_rj,_rv,_re],[1,_wg,_wf,_wc,441,_wn,_we,1,_wb,_wa,_wh]⟩,⟨[(_l (_k 9) _v11),(_t _v9 (_k 72)),_rA,_rb,_rq,_ri,_rT,_re],[16,2,1,1,1,1,1,1]⟩,⟨[_rw,_rd3,_rdo,_rR,_rN,_ra,_rf,_rK,_rj,_rv,_re],[1,_wg,_wf,_wc,441,_wn,_we,1,_wb,_wa,_wh]⟩,⟨[(_l (_k 10) _v11),(_t _v9 (_k 80)),_rA,_rb,_rq,_ri,_rT,_re],[16,2,1,1,1,1,1,1]⟩,⟨[_rw,_rd4,_rdp,_rR,_rN,_ra,_rf,_rK,_rj,_rv,_re],[1,_wg,_wf,_wc,441,_wn,_we,1,_wb,_wa,_wh]⟩,⟨[(_l (_k 11) _v11),(_t _v9 (_k 88)),_rA,_rb,_rq,_ri,_rT,_re],[16,2,1,1,1,1,1,1]⟩,⟨[_rw,_rd5,_rdq,_rR,_rN,_ra,_rf,_rK,_rj,_rv,_re],[1,_wg,_wf,_wc,441,_wn,_we,1,_wb,_wa,_wh]⟩,⟨[(_l (_k 12) _v11),(_t _v9 (_k 96)),_rA,_rb,_rq,_ri,_rT,_re],[16,2,1,1,1,1,1,1]⟩,⟨[_rw,_rd6,_rdr,_rR,_rN,_ra,_rf,_rK,_rj,_rv,_re],[1,_wg,_wf,_wc,441,_wn,_we,1,_wb,_wa,_wh]⟩]
private theorem _H11:FQ.allOkW 0 _L11=true:=by decide +kernel
private theorem _c11 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L11 i).rs:=FQ.applyCW e 0 _L11 _H11 i
private abbrev _L12:List FQ.C:=[⟨[(_l (_k 13) _v11),(_t _v9 (_k 104)),_rA,_rb,_rq,_ri,_rT,_re],[16,2,1,1,1,1,1,1]⟩,⟨[_rw,_rd7,_rds,_rR,_rN,_ra,_rf,_rK,_rj,_rv,_re],[1,_wg,_wf,_wc,441,_wn,_we,1,_wb,_wa,_wh]⟩,⟨[(_l (_k 14) _v11),(_t _v9 (_k 112)),_rA,_rb,_rq,_ri,_rT,_re],[16,2,1,1,1,1,1,1]⟩,⟨[_rw,_rd8,_rdt,_rR,_rN,_ra,_rf,_rK,_rj,_rv,_re],[1,_wg,_wf,_wc,441,_wn,_we,1,_wb,_wa,_wh]⟩,⟨[(_l (_k 15) _v11),(_t _v9 (_k 120)),_rA,_rb,_rq,_ri,_rT,_re],[16,2,1,1,1,1,1,1]⟩,⟨[_rw,_rd9,_rdu,_rR,_rN,_ra,_rf,_rK,_rj,_rv,_re],[1,_wg,_wf,_wc,441,_wn,_we,1,_wb,_wa,_wh]⟩,⟨[(_l (_k 16) _v11),(_t _v9 (_k 128)),_rA,_rb,_rq,_ri,_rT,_re],[16,2,1,1,1,1,1,1]⟩,⟨[_rw,_rea,_rdv,_rR,_rN,_ra,_rf,_rK,_rj,_rv,_re],[1,_wg,_wf,_wc,441,_wn,_we,1,_wb,_wa,_wh]⟩,⟨[(_l (_k 17) _v11),(_t _v9 (_k 136)),_rA,_rb,_rq,_ri,_rT,_re],[16,2,1,1,1,1,1,1]⟩,⟨[_rw,_reb,_rdw,_rR,_rN,_ra,_rf,_rK,_rj,_rv,_re],[1,_wg,_wf,_wc,441,_wn,_we,1,_wb,_wa,_wh]⟩,⟨[(_l (_k 18) _v11),(_t _v9 (_k 144)),_rA,_rb,_rq,_ri,_rT,_re],[16,2,1,1,1,1,1,1]⟩,⟨[_rw,_rec,_rdx,_rR,_rN,_ra,_rf,_rK,_rj,_rv,_re],[1,_wg,_wf,_wc,441,_wn,_we,1,_wb,_wa,_wh]⟩,⟨[(_l (_k 19) _v11),(_t _v9 (_k 152)),_rA,_rb,_rq,_ri,_rT,_re],[16,2,1,1,1,1,1,1]⟩,⟨[_rw,_red,_rdy,_rR,_rN,_ra,_rf,_rK,_rj,_rv,_re],[1,_wg,_wf,_wc,441,_wn,_we,1,_wb,_wa,_wh]⟩,⟨[(_l (_k 20) _v11),(_t _v9 (_k 160)),_rA,_rb,_rq,_ri,_rT,_re],[16,2,1,1,1,1,1,1]⟩,⟨[_rw,_ree,_rdz,_rR,_rN,_ra,_rf,_rK,_rj,_rv,_re],[1,_wg,_wf,_wc,441,_wn,_we,1,_wb,_wa,_wh]⟩,⟨[(_l (_k 21) _v11),(_t _v9 (_k 168)),_rA,_rb,_rq,_ri,_rT,_re],[16,2,1,1,1,1,1,1]⟩,⟨[_rw,_ref,_rdA,_rR,_rN,_ra,_rf,_rK,_rj,_rv,_re],[1,_wg,_wf,_wc,441,_wn,_we,1,_wb,_wa,_wh]⟩,⟨[(_l (_k 22) _v11),(_t _v9 (_k 176)),_rA,_rb,_rq,_ri,_rT,_re],[16,2,1,1,1,1,1,1]⟩,⟨[_rw,_reg,_rdB,_rR,_rN,_ra,_rf,_rK,_rj,_rv,_re],[1,_wg,_wf,_wc,441,_wn,_we,1,_wb,_wa,_wh]⟩,⟨[(_l (_k 23) _v11),(_t _v9 (_k 184)),_rA,_rb,_rq,_ri,_rT,_re],[16,2,1,1,1,1,1,1]⟩,⟨[_rw,_reh,_rdC,_rR,_rN,_ra,_rf,_rK,_rj,_rv,_re],[1,_wg,_wf,_wc,441,_wn,_we,1,_wb,_wa,_wh]⟩,⟨[(_l (_k 24) _v11),(_t _v9 (_k 192)),_rA,_rb,_rq,_ri,_rT,_re],[16,2,1,1,1,1,1,1]⟩,⟨[_rw,_rei,_rdD,_rR,_rN,_ra,_rf,_rK,_rj,_rv,_re],[1,_wg,_wf,_wc,441,_wn,_we,1,_wb,_wa,_wh]⟩,⟨[(_l (_k 25) _v11),(_t _v9 (_k 200)),_rA,_rb,_rq,_ri,_rT,_re],[16,2,1,1,1,1,1,1]⟩,⟨[_rw,_rej,_rdE,_rR,_rN,_ra,_rf,_rK,_rj,_rv,_re],[1,_wg,_wf,_wc,441,_wn,_we,1,_wb,_wa,_wh]⟩,⟨[_rw,_rdF,_rR,_ra,_rb,_rq,_rj,_ri,_rT,_re],[1,80,_wm,_wn,2504,2064,_wb,_we,5,_wk]⟩,⟨[_rw,_rbo,_rR,_rl,_ra,_rf,_rb,_rj,_ri,_re],[1,10,_wo,2059,_wn,5,_wd,_wb,_wa,4994]⟩,⟨[_rw,_r3,_ra,_rb,_rq,_rj,_ri,_rn,_rc],[3,_wq,_wU,_wp,9119,_wt,_wj,15,_wm]⟩,⟨[_rw,_rH,_rR,_ra,_rf,_rU,_rb,_rj,_ri,_re],[1,4128,_wm,_wn,2064,2059,_wd,_wb,_wa,2935]⟩,⟨[_rw,_ra,_rb,_rq,_rp,_rd,_ri,_rn,_rc],[3,3,_wp,9119,_wt,_wq,_wj,15,_wm]⟩,⟨[_rw,_ra,_rI,_rs,_rb,_rq,_rp,_rd,_ri,_rc],[3,3,15,15,_wp,_wD,_wt,_wq,_wj,_wm]⟩]
private theorem _H12:FQ.allOkW 0 _L12=true:=by decide +kernel
private theorem _c12 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L12 i).rs:=FQ.applyCW e 0 _L12 _H12 i
private abbrev _L13:List FQ.C:=[⟨[_rw,_rS,_rI,_rs,_rb,_rq,_rl,_rd,_ri,_rc],[4,18225,20,20,9996,26,_wt,19996,_wG,_wb]⟩,⟨[_rw,_rbi,_ra,_rI,_rs,_rb,_rE,_r6,_rd,_ri],[1,_wb,2943,5,5,_wd,_wm,_wx,_wk,_wa]⟩,⟨[(_t _v9 (_k 9)),_rI,_rA,_rs,_r6,_rd],[2,1,1,1,1,1]⟩,⟨[_rw,_rcX,_ra,_rf,_rx,_rb,_rg,_r6,_rd,_rc],[3,15030,_wU,7515,_wj,_wp,_wt,1619,7482,_wm]⟩,⟨[_rw,_ra,_rk,_rI,_rbz,_rb,_rg,_r6,_rd,_rc],[3,_wU,_wj,15045,7515,_wp,_wt,_wD,_wq,_wm]⟩,⟨[(_t _v3 (_k 2)),_rS,_rbx,_r6,_rc],[3,3,4,1,1]⟩,⟨[_rw,_rbe,_rN,_rcQ,_rcX,_ra,_rf,_rK,_rg,_rd,_rv],[1,_wc,441,_wf,_wg,_wn,_we,1,_wb,_wh,_wa]⟩,⟨[_rdg,(_t _v9 (_k 17)),_rA,_rb,_r6,_rd,_ri,_rT],[16,2,1,1,1,1,1,1]⟩,⟨[_rw,_rbe,_rN,_rde,_rdh,_ra,_rf,_rK,_rg,_rd,_rv],[1,_wc,441,_wg,_wf,_wn,_we,1,_wb,_wh,_wa]⟩,⟨[(_l (_k 3) _v11),(_t _v9 (_k 25)),_rA,_rb,_r6,_rd,_ri,_rT],[16,2,1,1,1,1,1,1]⟩,⟨[_rw,_rbe,_rN,_rek,_rdi,_ra,_rf,_rK,_rg,_rd,_rv],[1,_wc,441,_wg,_wf,_wn,_we,1,_wb,_wh,_wa]⟩,⟨[(_l (_k 4) _v11),(_t _v9 (_k 33)),_rA,_rb,_r6,_rd,_ri,_rT],[16,2,1,1,1,1,1,1]⟩,⟨[_rw,_rbe,_rN,_rel,_rdj,_ra,_rf,_rK,_rg,_rd,_rv],[1,_wc,441,_wg,_wf,_wn,_we,1,_wb,_wh,_wa]⟩,⟨[(_l (_k 5) _v11),(_t _v9 (_k 41)),_rA,_rb,_r6,_rd,_ri,_rT],[16,2,1,1,1,1,1,1]⟩,⟨[_rw,_rbe,_rN,(_l (_k 41) _v9),_rdk,_ra,_rf,_rK,_rg,_rd,_rv],[1,_wc,441,_wg,_wf,_wn,_we,1,_wb,_wh,_wa]⟩,⟨[(_l (_k 6) _v11),(_t _v9 (_k 49)),_rA,_rb,_r6,_rd,_ri,_rT],[16,2,1,1,1,1,1,1]⟩,⟨[_rw,_rbe,_rN,(_l (_k 49) _v9),_rdl,_ra,_rf,_rK,_rg,_rd,_rv],[1,_wc,441,_wg,_wf,_wn,_we,1,_wb,_wh,_wa]⟩,⟨[(_l (_k 7) _v11),(_t _v9 (_k 57)),_rA,_rb,_r6,_rd,_ri,_rT],[16,2,1,1,1,1,1,1]⟩,⟨[_rw,_rbe,_rN,(_l (_k 57) _v9),_rdm,_ra,_rf,_rK,_rg,_rd,_rv],[1,_wc,441,_wg,_wf,_wn,_we,1,_wb,_wh,_wa]⟩,⟨[(_l (_k 8) _v11),(_t _v9 (_k 65)),_rA,_rb,_r6,_rd,_ri,_rT],[16,2,1,1,1,1,1,1]⟩,⟨[_rw,_rbe,_rN,(_l (_k 65) _v9),_rdn,_ra,_rf,_rK,_rg,_rd,_rv],[1,_wc,441,_wg,_wf,_wn,_we,1,_wb,_wh,_wa]⟩,⟨[(_l (_k 9) _v11),(_t _v9 (_k 73)),_rA,_rb,_r6,_rd,_ri,_rT],[16,2,1,1,1,1,1,1]⟩,⟨[_rw,_rbe,_rN,(_l (_k 73) _v9),_rdo,_ra,_rf,_rK,_rg,_rd,_rv],[1,_wc,441,_wg,_wf,_wn,_we,1,_wb,_wh,_wa]⟩,⟨[(_l (_k 10) _v11),(_t _v9 (_k 81)),_rA,_rb,_r6,_rd,_ri,_rT],[16,2,1,1,1,1,1,1]⟩,⟨[_rw,_rbe,_rN,(_l (_k 81) _v9),_rdp,_ra,_rf,_rK,_rg,_rd,_rv],[1,_wc,441,_wg,_wf,_wn,_we,1,_wb,_wh,_wa]⟩,⟨[(_l (_k 11) _v11),(_t _v9 (_k 89)),_rA,_rb,_r6,_rd,_ri,_rT],[16,2,1,1,1,1,1,1]⟩,⟨[_rw,_rbe,_rN,(_l (_k 89) _v9),_rdq,_ra,_rf,_rK,_rg,_rd,_rv],[1,_wc,441,_wg,_wf,_wn,_we,1,_wb,_wh,_wa]⟩,⟨[(_l (_k 12) _v11),(_t _v9 (_k 97)),_rA,_rb,_r6,_rd,_ri,_rT],[16,2,1,1,1,1,1,1]⟩,⟨[_rw,_rbe,_rN,(_l (_k 97) _v9),_rdr,_ra,_rf,_rK,_rg,_rd,_rv],[1,_wc,441,_wg,_wf,_wn,_we,1,_wb,_wh,_wa]⟩,⟨[(_l (_k 13) _v11),(_t _v9 (_k 105)),_rA,_rb,_r6,_rd,_ri,_rT],[16,2,1,1,1,1,1,1]⟩,⟨[_rw,_rbe,_rN,(_l (_k 105) _v9),_rds,_ra,_rf,_rK,_rg,_rd,_rv],[1,_wc,441,_wg,_wf,_wn,_we,1,_wb,_wh,_wa]⟩,⟨[(_l (_k 14) _v11),(_t _v9 (_k 113)),_rA,_rb,_r6,_rd,_ri,_rT],[16,2,1,1,1,1,1,1]⟩]
private theorem _H13:FQ.allOkW 0 _L13=true:=by decide +kernel
private theorem _c13 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L13 i).rs:=FQ.applyCW e 0 _L13 _H13 i
private abbrev _L14:List FQ.C:=[⟨[_rw,_rbe,_rN,(_l (_k 113) _v9),_rdt,_ra,_rf,_rK,_rg,_rd,_rv],[1,_wc,441,_wg,_wf,_wn,_we,1,_wb,_wh,_wa]⟩,⟨[(_l (_k 15) _v11),(_t _v9 (_k 121)),_rA,_rb,_r6,_rd,_ri,_rT],[16,2,1,1,1,1,1,1]⟩,⟨[_rw,_rbe,_rN,(_l (_k 121) _v9),_rdu,_ra,_rf,_rK,_rg,_rd,_rv],[1,_wc,441,_wg,_wf,_wn,_we,1,_wb,_wh,_wa]⟩,⟨[(_l (_k 16) _v11),(_t _v9 (_k 129)),_rA,_rb,_r6,_rd,_ri,_rT],[16,2,1,1,1,1,1,1]⟩,⟨[_rw,_rbe,_rN,(_l (_k 129) _v9),_rdv,_ra,_rf,_rK,_rg,_rd,_rv],[1,_wc,441,_wg,_wf,_wn,_we,1,_wb,_wh,_wa]⟩,⟨[(_l (_k 17) _v11),(_t _v9 (_k 137)),_rA,_rb,_r6,_rd,_ri,_rT],[16,2,1,1,1,1,1,1]⟩,⟨[_rw,_rbe,_rN,(_l (_k 137) _v9),_rdw,_ra,_rf,_rK,_rg,_rd,_rv],[1,_wc,441,_wg,_wf,_wn,_we,1,_wb,_wh,_wa]⟩,⟨[(_l (_k 18) _v11),(_t _v9 (_k 145)),_rA,_rb,_r6,_rd,_ri,_rT],[16,2,1,1,1,1,1,1]⟩,⟨[_rw,_rbe,_rN,(_l (_k 145) _v9),_rdx,_ra,_rf,_rK,_rg,_rd,_rv],[1,_wc,441,_wg,_wf,_wn,_we,1,_wb,_wh,_wa]⟩,⟨[(_l (_k 19) _v11),(_t _v9 (_k 153)),_rA,_rb,_r6,_rd,_ri,_rT],[16,2,1,1,1,1,1,1]⟩,⟨[_rw,_rbe,_rN,(_l (_k 153) _v9),_rdy,_ra,_rf,_rK,_rg,_rd,_rv],[1,_wc,441,_wg,_wf,_wn,_we,1,_wb,_wh,_wa]⟩,⟨[(_l (_k 20) _v11),(_t _v9 (_k 161)),_rA,_rb,_r6,_rd,_ri,_rT],[16,2,1,1,1,1,1,1]⟩,⟨[_rw,_rbe,_rN,(_l (_k 161) _v9),_rdz,_ra,_rf,_rK,_rg,_rd,_rv],[1,_wc,441,_wg,_wf,_wn,_we,1,_wb,_wh,_wa]⟩,⟨[(_l (_k 21) _v11),(_t _v9 (_k 169)),_rA,_rb,_r6,_rd,_ri,_rT],[16,2,1,1,1,1,1,1]⟩,⟨[_rw,_rbe,_rN,(_l (_k 169) _v9),_rdA,_ra,_rf,_rK,_rg,_rd,_rv],[1,_wc,441,_wg,_wf,_wn,_we,1,_wb,_wh,_wa]⟩,⟨[(_l (_k 22) _v11),(_t _v9 (_k 177)),_rA,_rb,_r6,_rd,_ri,_rT],[16,2,1,1,1,1,1,1]⟩,⟨[_rw,_rbe,_rN,(_l (_k 177) _v9),_rdB,_ra,_rf,_rK,_rg,_rd,_rv],[1,_wc,441,_wg,_wf,_wn,_we,1,_wb,_wh,_wa]⟩,⟨[(_l (_k 23) _v11),(_t _v9 (_k 185)),_rA,_rb,_r6,_rd,_ri,_rT],[16,2,1,1,1,1,1,1]⟩,⟨[_rw,_rbe,_rN,(_l (_k 185) _v9),_rdC,_ra,_rf,_rK,_rg,_rd,_rv],[1,_wc,441,_wg,_wf,_wn,_we,1,_wb,_wh,_wa]⟩,⟨[(_l (_k 24) _v11),(_t _v9 (_k 193)),_rA,_rb,_r6,_rd,_ri,_rT],[16,2,1,1,1,1,1,1]⟩,⟨[_rw,_rbe,_rN,(_l (_k 193) _v9),_rdD,_ra,_rf,_rK,_rg,_rd,_rv],[1,_wc,441,_wg,_wf,_wn,_we,1,_wb,_wh,_wa]⟩,⟨[(_l (_k 25) _v11),(_t _v9 (_k 201)),_rA,_rb,_r6,_rd,_ri,_rT],[16,2,1,1,1,1,1,1]⟩,⟨[_rw,_rbe,_rN,(_l (_k 201) _v9),_rdE,_ra,_rf,_rK,_rg,_rd,_rv],[1,_wc,441,_wg,_wf,_wn,_we,1,_wb,_wh,_wa]⟩,⟨[_rw,_rbe,_rdF,_ra,_rb,_rg,_r6,_rd,_ri,_rT],[1,_wm,80,_wn,2504,_wb,2064,_wk,_we,5]⟩,⟨[_rw,_rbe,_rl,_rcX,_rf,_rb,_rg,_rd,_ri,_rc],[7,9123,27355,70,35,_wJ,18225,34958,_wu,_wn]⟩,⟨[_rw,_rC,_rI,_rs,_rb,_rg,_rq,_rE,_rd,_ri],[1,_wn,5,5,_wd,_wb,_wx,_wm,_wk,_wa]⟩,⟨[_rw,_ra,_rI,_rD,_rb,_rg,_rB,_rE,_rd,_ri],[1,_wn,_wo,_wo,_wd,_wb,_wx,_wm,_wk,_wa]⟩,⟨[_rw,_ra,_rU,_rb,_rg,_rB,_rE,_rd,_ri],[1,_wn,_wo,_wd,_wb,_wx,_wm,_wk,_wa]⟩,⟨[_rw,_rk,_rI,_rr,_rg,_rz,_rbM,_rbN,_re,_rc],[2,_ws,8048,1631,1617,8377,3391,1619,18375,_wc]⟩,⟨[_rw,_rk,_rI,_rr,_rg,_rz,_rc9,_re,_ro,_rc],[1,_wa,17588,2511,2504,5731,_we,10730,1619,441]⟩,⟨[_rw,_rbF,_r3,_rI,_rr,_rO,_rV,_rp,_rv,_rn,_rc],[3,119952,_wq,24,3,1619,3,_wt,_wp,9131,_wm]⟩,⟨[_rw,_rH,_rbF,_rR,_ra,_rI,_rf,_rr,_rbt,_rp,_rv,_re],[1,4128,_wf,_wm,2943,8,2064,1,441,_wb,_wa,2935]⟩]
private theorem _H14:FQ.allOkW 0 _L14=true:=by decide +kernel
private theorem _c14 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L14 i).rs:=FQ.applyCW e 0 _L14 _H14 i
private abbrev _L15:List FQ.C:=[⟨[_rw,_rH,_rbF,_rcM,_rC,_rI,_rf,_rr,_rbt,_rp,_rv,_re],[1,4128,_wf,_wm,2943,8,2064,1,441,_wb,_wa,2935]⟩,⟨[_rw,_rbF,_rbi,_ra,_rI,_rr,_rO,_rB,_rv,_re,_rc],[3,120000,_wt,3,24,3,1619,_wD,_wj,_wq,_wm]⟩,⟨[_rw,_rbF,_rbm,_rca,_ra,_rI,_rf,_rr,_rz,_rbt,_rv,_re],[1,_wf,4128,_wm,2943,8,2064,1,_wb,441,_wa,12934]⟩,⟨[_rw,_rbF,_rC,_rI,_rr,_rg,_rO,_rB,_rv,_re,_rc],[3,120000,_wU,24,3,_wt,1619,_wD,_wj,_wq,_wm]⟩,⟨[_rw,_rcr,_rS,_rbi,_rI,_rr,_rO,_rV,_rT,_re,_rc],[3,26144,9131,_wt,24,3,1619,_wD,1634,_wq,_wm]⟩,⟨[_rcr,_rS,_rdf,_rA,_rV,_rT,_re],[16,1,2,1,1,1,1]⟩,⟨[_rw,_rbo,_rcQ,_ra,_rI,_rf,_rr,_rg,_rO,_rv,_re,_rc],[3,18268,120000,_wU,24,_wD,3,_wt,1619,_wj,5863,_wm]⟩,⟨[_rw,_rdg,_ra,_rI,_rr,_rg,_rO,_rV,_rT,_re,_rc],[3,26144,9098,24,3,_wt,1619,_wD,1634,_wq,_wm]⟩,⟨[_rw,_rcr,_rC,_rI,_rr,_rg,_rO,_rV,_rT,_re,_rc],[3,26144,9098,24,3,_wt,1619,_wD,1634,_wq,_wm]⟩,⟨[_rw,_ra,_rG,_rI,_rr,_rg,_ry,_rM,_rx,_re,_rc],[6,8176,8248,12016,1502,16418,8248,3391,_wK,29994,7503]⟩,⟨[_rw,_ra,_rG,_rk,_rI,_rr,_rg,_ry,_reA,_re,_rc],[5,9074,_wD,_wr,3165,5773,18203,_wD,3391,24995,7948]⟩,⟨[_rw,_ra,_rk,_rI,_rM,_rQ,_rp,_rcz,_rcA,_re],[3,3,_wj,1009,6631,439,3473,7503,9253,14119]⟩,⟨[_rw,_ra,_rk,_rI,_rb4,_rM,_rQ,_rb5,_rcz,_rcA,_re],[36,6982,90000,12108,6946,89991,1795,6946,90036,111036,176374]⟩,⟨[_rw,_ra,_rG,_rk,_rI,_rg,_ry,_rM,_rem,_re,_rc],[6,8176,8248,_wK,9032,16418,8248,3391,1502,29994,7503]⟩,⟨[_rJ,_rI,_rs,_rb,_rl,_rj,_rm,_re,_ro,_rc],[5,25025,25025,_wr,21864,3819,_wr,24995,1942,11544]⟩,⟨[_rJ,_rH,_ra,_rI,_rf,_rD,_rb,_ru,_rj,_rcg,_rm],[1,9998,13608,1,_wk,1,_wa,_wm,_wb,2935,_wa]⟩,⟨[_rJ,_rbm,_ra,_rI,_rf,_rD,_rb,_ru,_rj,_rm,_re],[1,4128,13608,1,2064,1,_wa,_wm,_wb,_wa,2935]⟩,⟨[_rJ,_rH,_ra,_rI,_rf,_rD,_rb,_ru,_rj,_rE,_rm],[1,9998,16543,1,_wk,1,_wa,7,_wb,2935,_wa]⟩,⟨[_rJ,_r3,_r0,_rb,_rl,_rj,_rm,_rn,_rc],[7,34993,33093,_wu,29056,3793,_wu,1942,_wi]⟩,⟨[_rJ,_rH,_rR,_ra,_rf,_r0,_rb,_rj,_rm,_re],[1,4128,_wm,_wi,2064,2941,_wa,_wb,_wa,2935]⟩,⟨[_rJ,_rI,_rs,_rb,_rg,_rl,_rd,_rm,_ro,_rc],[5,25025,25025,_wr,3819,21864,24995,_wr,1942,11544]⟩,⟨[_rJ,_ra,_rI,_rD,_rb,_ru,_rp,_rd,_rm,_rn],[1,3609,1,1,_wa,_wm,_wb,_wk,_wa,2064]⟩,⟨[_rJ,_ra,_rI,_rD,_rb,_rg,_rB,_rE,_rd,_rm],[1,_wi,1,1,_wa,_wb,_wx,_wm,_wk,_wa]⟩,⟨[_rJ,_r0,_rb,_rl,_rp,_rd,_rm,_rn,_rc],[3,13099,_wj,10827,3793,_wq,_wj,1916,6551]⟩,⟨[_rJ,_r0,_rb,_rg,_rl,_rB,_rd,_rm,_rc],[7,33093,_wu,3793,29056,1942,34993,_wu,_wi]⟩,⟨[_rJ,_rbo,_r3,_rf,_rb,_rl,_rj,_ri,_ro,_rc],[5,50,24970,25,_wr,21844,3799,_wr,1907,11549]⟩,⟨[_rJ,_rbo,_rI,_rf,_rs,_rx,_rb,_rl,_rj,_re,_rc],[7,3884,15593,1942,15593,_wu,_wu,29056,3793,33051,_wi]⟩,⟨[_rJ,_rk,_rI,_rbz,_rb,_rl,_rj,_re,_ro,_rc],[5,_wr,25075,12525,_wr,21864,3819,24995,1942,11544]⟩,⟨[_rJ,_rbo,_rb9,_rbF,_rf,_rl,_rj,_rv,_re,_rc],[7,35070,15593,280000,17535,13463,3793,_wu,17458,_wi]⟩,⟨[_rJ,_rbo,_rR,_ra,_rf,_rb,_rl,_rj,_ri,_re],[1,10,_wo,_wi,5,_wa,2059,_wb,_wa,4994]⟩,⟨[_rJ,_ra,_rI,_rD,_rb,_ru,_rj,_ri,_re,_rn],[1,13608,_wo,_wo,_wa,_wm,_wb,_wa,_wk,2064]⟩,⟨[_rJ,_r3,_rU,_rb,_rl,_rj,_ri,_rn,_rc],[7,34993,1907,_wu,29056,3793,_wu,1942,_wi]⟩]
private theorem _H15:FQ.allOkW 0 _L15=true:=by decide +kernel
private theorem _c15 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L15 i).rs:=FQ.applyCW e 0 _L15 _H15 i
private abbrev _L16:List FQ.C:=[⟨[_rJ,_rH,_rR,_ra,_rf,_rb,_rl,_rj,_ri,_re],[1,10,_wo,_wi,5,_wa,2059,_wb,_wa,4994]⟩,⟨[_rJ,_rS,_rI,_rs,_rb,_rl,_rd,_ri,_ro,_rc],[4,3819,20,20,_wG,18255,19996,_wG,26,_wb]⟩,⟨[_rJ,_rC,_rI,_rs,_rb,_rg,_rl,_rd,_ri,_ro],[1,11544,5,5,_wa,_wb,2064,_wk,_wa,_wx]⟩,⟨[_rJ,_ra,_rI,_rD,_rb,_rg,_ru,_rl,_rd,_ri],[1,11544,_wo,_wo,_wa,_wb,_wx,2064,_wk,_wa]⟩,⟨[_rJ,_rU,_rb,_rl,_rp,_rd,_ri,_rn,_rc],[3,1901,_wj,10827,3793,_wq,_wj,1916,6551]⟩,⟨[_rJ,_rU,_rb,_rg,_rl,_rB,_rd,_ri,_rc],[7,1907,_wu,3793,29056,1942,34993,_wu,_wi]⟩,⟨[_rJ,_ra,_rI,_rs,_rb,_rq,_rj,_rm,_re,_rc],[3,29056,15015,15015,_wj,_wD,_wt,_wj,_wq,_wm]⟩,⟨[_rJ,_r3,_ra,_r0,_rb,_rj,_rm,_rn,_rc],[3,_wq,29056,5881,_wj,_wt,_wj,_wD,_wm]⟩,⟨[_rJ,_ra,_rI,_rs,_rb,_rg,_rq,_rd,_rm,_rc],[3,29056,15015,15015,_wj,_wt,_wD,_wq,_wj,_wm]⟩,⟨[_rJ,_ra,_r0,_rb,_rp,_rd,_rm,_rn,_rc],[3,10827,5881,_wj,_wt,_wq,_wj,_wD,_wm]⟩,⟨[_rJ,_ra,_rU,_rb,_rg,_rB,_rE,_rd,_rm],[1,_wi,1,_wa,_wb,_wx,_wm,_wk,_wa]⟩,⟨[_rJ,_r3,_ra,_rI,_rs,_rb,_rq,_rj,_ri,_rc],[3,_wq,29056,15,15,_wj,_wD,_wt,_wj,_wm]⟩,⟨[_rJ,_rbo,_ra,_rf,_rx,_rb,_rq,_rj,_re,_rc],[3,15030,29056,7515,_wj,_wj,1619,_wt,7482,_wm]⟩,⟨[_rJ,_ra,_rk,_rI,_rbz,_rb,_rq,_rj,_re,_rc],[3,29056,_wj,15045,7515,_wj,_wD,_wt,_wq,_wm]⟩,⟨[_rJ,_rbo,_rb9,_rbF,_rf,_rq,_rj,_rv,_re,_rc],[7,35070,29056,280000,17535,13463,3793,_wu,17458,_wi]⟩,⟨[_rJ,_rcQ,_rbo,_rR,_rN,_ra,_rf,_rj,_rv,_re],[1,_wf,_wg,_wc,441,_wi,_we,_wb,_wa,_wh]⟩,⟨[_rJ,_rcd,_rdh,_rR,_rN,_ra,_rf,_rj,_rv,_re],[1,_wg,_wf,_wc,441,_wi,_we,_wb,_wa,_wh]⟩,⟨[_rJ,_rcW,_rdi,_rR,_rN,_ra,_rf,_rj,_rv,_re],[1,_wg,_wf,_wc,441,_wi,_we,_wb,_wa,_wh]⟩,⟨[_rJ,_rb6,_rdj,_rR,_rN,_ra,_rf,_rj,_rv,_re],[1,_wg,_wf,_wc,441,_wi,_we,_wb,_wa,_wh]⟩,⟨[_rJ,_rdZ,_rdk,_rR,_rN,_ra,_rf,_rj,_rv,_re],[1,_wg,_wf,_wc,441,_wi,_we,_wb,_wa,_wh]⟩,⟨[_rJ,_rd0,_rdl,_rR,_rN,_ra,_rf,_rj,_rv,_re],[1,_wg,_wf,_wc,441,_wi,_we,_wb,_wa,_wh]⟩,⟨[_rJ,_rd1,_rdm,_rR,_rN,_ra,_rf,_rj,_rv,_re],[1,_wg,_wf,_wc,441,_wi,_we,_wb,_wa,_wh]⟩,⟨[_rJ,_rd2,_rdn,_rR,_rN,_ra,_rf,_rj,_rv,_re],[1,_wg,_wf,_wc,441,_wi,_we,_wb,_wa,_wh]⟩,⟨[_rJ,_rd3,_rdo,_rR,_rN,_ra,_rf,_rj,_rv,_re],[1,_wg,_wf,_wc,441,_wi,_we,_wb,_wa,_wh]⟩,⟨[_rJ,_rd4,_rdp,_rR,_rN,_ra,_rf,_rj,_rv,_re],[1,_wg,_wf,_wc,441,_wi,_we,_wb,_wa,_wh]⟩,⟨[_rJ,_rd5,_rdq,_rR,_rN,_ra,_rf,_rj,_rv,_re],[1,_wg,_wf,_wc,441,_wi,_we,_wb,_wa,_wh]⟩,⟨[_rJ,_rd6,_rdr,_rR,_rN,_ra,_rf,_rj,_rv,_re],[1,_wg,_wf,_wc,441,_wi,_we,_wb,_wa,_wh]⟩,⟨[_rJ,_rd7,_rds,_rR,_rN,_ra,_rf,_rj,_rv,_re],[1,_wg,_wf,_wc,441,_wi,_we,_wb,_wa,_wh]⟩,⟨[_rJ,_rd8,_rdt,_rR,_rN,_ra,_rf,_rj,_rv,_re],[1,_wg,_wf,_wc,441,_wi,_we,_wb,_wa,_wh]⟩,⟨[_rJ,_rd9,_rdu,_rR,_rN,_ra,_rf,_rj,_rv,_re],[1,_wg,_wf,_wc,441,_wi,_we,_wb,_wa,_wh]⟩,⟨[_rJ,_rea,_rdv,_rR,_rN,_ra,_rf,_rj,_rv,_re],[1,_wg,_wf,_wc,441,_wi,_we,_wb,_wa,_wh]⟩,⟨[_rJ,_reb,_rdw,_rR,_rN,_ra,_rf,_rj,_rv,_re],[1,_wg,_wf,_wc,441,_wi,_we,_wb,_wa,_wh]⟩]
private theorem _H16:FQ.allOkW 0 _L16=true:=by decide +kernel
private theorem _c16 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L16 i).rs:=FQ.applyCW e 0 _L16 _H16 i
private abbrev _L17:List FQ.C:=[⟨[_rJ,_rec,_rdx,_rR,_rN,_ra,_rf,_rj,_rv,_re],[1,_wg,_wf,_wc,441,_wi,_we,_wb,_wa,_wh]⟩,⟨[_rJ,_red,_rdy,_rR,_rN,_ra,_rf,_rj,_rv,_re],[1,_wg,_wf,_wc,441,_wi,_we,_wb,_wa,_wh]⟩,⟨[_rJ,_ree,_rdz,_rR,_rN,_ra,_rf,_rj,_rv,_re],[1,_wg,_wf,_wc,441,_wi,_we,_wb,_wa,_wh]⟩,⟨[_rJ,_ref,_rdA,_rR,_rN,_ra,_rf,_rj,_rv,_re],[1,_wg,_wf,_wc,441,_wi,_we,_wb,_wa,_wh]⟩,⟨[_rJ,_reg,_rdB,_rR,_rN,_ra,_rf,_rj,_rv,_re],[1,_wg,_wf,_wc,441,_wi,_we,_wb,_wa,_wh]⟩,⟨[_rJ,_reh,_rdC,_rR,_rN,_ra,_rf,_rj,_rv,_re],[1,_wg,_wf,_wc,441,_wi,_we,_wb,_wa,_wh]⟩,⟨[_rJ,_rei,_rdD,_rR,_rN,_ra,_rf,_rj,_rv,_re],[1,_wg,_wf,_wc,441,_wi,_we,_wb,_wa,_wh]⟩,⟨[_rJ,_rej,_rdE,_rR,_rN,_ra,_rf,_rj,_rv,_re],[1,_wg,_wf,_wc,441,_wi,_we,_wb,_wa,_wh]⟩,⟨[_rJ,_rdF,_rR,_ra,_rb,_rq,_rj,_ri,_rT,_re],[1,80,_wm,_wi,_we,2064,_wb,_we,5,_wk]⟩,⟨[_rJ,_rbo,_rR,_rl,_ra,_rf,_rb,_rj,_ri,_re],[1,10,_wo,2059,_wi,5,_wa,_wb,_wa,4994]⟩,⟨[_rJ,_r3,_ra,_rb,_rq,_rj,_ri,_rn,_rc],[3,_wq,29056,_wj,9119,_wt,_wj,15,_wm]⟩,⟨[_rJ,_rH,_rR,_ra,_rf,_rU,_rb,_rj,_ri,_re],[1,4128,_wm,_wi,2064,2059,_wa,_wb,_wa,2935]⟩,⟨[_rJ,_ra,_rb,_rq,_rp,_rd,_ri,_rn,_rc],[3,10827,_wj,9119,_wt,_wq,_wj,15,_wm]⟩,⟨[_rJ,_ra,_rI,_rs,_rb,_rq,_rp,_rd,_ri,_rc],[3,10827,15,15,_wj,_wD,_wt,_wq,_wj,_wm]⟩,⟨[_rJ,_rS,_rI,_rs,_rb,_rq,_rl,_rd,_ri,_rc],[4,3793,20,20,_wG,26,_wt,19996,_wG,_wb]⟩,⟨[_rJ,_rbi,_ra,_rI,_rs,_rb,_rE,_r6,_rd,_ri],[1,_wb,6551,5,5,_wa,_wm,_wx,_wk,_wa]⟩,⟨[_rJ,_rcX,_ra,_rf,_rx,_rb,_rg,_r6,_rd,_rc],[3,15030,29056,7515,_wj,_wj,_wt,1619,7482,_wm]⟩,⟨[_rJ,_ra,_rk,_rI,_rbz,_rb,_rg,_r6,_rd,_rc],[3,29056,_wj,15045,7515,_wj,_wt,_wD,_wq,_wm]⟩,⟨[_rJ,_rbe,_rN,_rcQ,_rcX,_ra,_rf,_rg,_rd,_rv],[1,_wc,441,_wf,_wg,_wi,_we,_wb,_wh,_wa]⟩,⟨[_rJ,_rbe,_rN,_rde,_rdh,_ra,_rf,_rg,_rd,_rv],[1,_wc,441,_wg,_wf,_wi,_we,_wb,_wh,_wa]⟩,⟨[_rJ,_rbe,_rN,_rek,_rdi,_ra,_rf,_rg,_rd,_rv],[1,_wc,441,_wg,_wf,_wi,_we,_wb,_wh,_wa]⟩,⟨[_rJ,_rbe,_rN,_rel,_rdj,_ra,_rf,_rg,_rd,_rv],[1,_wc,441,_wg,_wf,_wi,_we,_wb,_wh,_wa]⟩,⟨[_rJ,_rbe,_rN,(_l (_k 41) _v9),_rdk,_ra,_rf,_rg,_rd,_rv],[1,_wc,441,_wg,_wf,_wi,_we,_wb,_wh,_wa]⟩,⟨[_rJ,_rbe,_rN,(_l (_k 49) _v9),_rdl,_ra,_rf,_rg,_rd,_rv],[1,_wc,441,_wg,_wf,_wi,_we,_wb,_wh,_wa]⟩,⟨[_rJ,_rbe,_rN,(_l (_k 57) _v9),_rdm,_ra,_rf,_rg,_rd,_rv],[1,_wc,441,_wg,_wf,_wi,_we,_wb,_wh,_wa]⟩,⟨[_rJ,_rbe,_rN,(_l (_k 65) _v9),_rdn,_ra,_rf,_rg,_rd,_rv],[1,_wc,441,_wg,_wf,_wi,_we,_wb,_wh,_wa]⟩,⟨[_rJ,_rbe,_rN,(_l (_k 73) _v9),_rdo,_ra,_rf,_rg,_rd,_rv],[1,_wc,441,_wg,_wf,_wi,_we,_wb,_wh,_wa]⟩,⟨[_rJ,_rbe,_rN,(_l (_k 81) _v9),_rdp,_ra,_rf,_rg,_rd,_rv],[1,_wc,441,_wg,_wf,_wi,_we,_wb,_wh,_wa]⟩,⟨[_rJ,_rbe,_rN,(_l (_k 89) _v9),_rdq,_ra,_rf,_rg,_rd,_rv],[1,_wc,441,_wg,_wf,_wi,_we,_wb,_wh,_wa]⟩,⟨[_rJ,_rbe,_rN,(_l (_k 97) _v9),_rdr,_ra,_rf,_rg,_rd,_rv],[1,_wc,441,_wg,_wf,_wi,_we,_wb,_wh,_wa]⟩,⟨[_rJ,_rbe,_rN,(_l (_k 105) _v9),_rds,_ra,_rf,_rg,_rd,_rv],[1,_wc,441,_wg,_wf,_wi,_we,_wb,_wh,_wa]⟩,⟨[_rJ,_rbe,_rN,(_l (_k 113) _v9),_rdt,_ra,_rf,_rg,_rd,_rv],[1,_wc,441,_wg,_wf,_wi,_we,_wb,_wh,_wa]⟩]
private theorem _H17:FQ.allOkW 0 _L17=true:=by decide +kernel
private theorem _c17 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L17 i).rs:=FQ.applyCW e 0 _L17 _H17 i
private abbrev _L18:List FQ.C:=[⟨[_rJ,_rbe,_rN,(_l (_k 121) _v9),_rdu,_ra,_rf,_rg,_rd,_rv],[1,_wc,441,_wg,_wf,_wi,_we,_wb,_wh,_wa]⟩,⟨[_rJ,_rbe,_rN,(_l (_k 129) _v9),_rdv,_ra,_rf,_rg,_rd,_rv],[1,_wc,441,_wg,_wf,_wi,_we,_wb,_wh,_wa]⟩,⟨[_rJ,_rbe,_rN,(_l (_k 137) _v9),_rdw,_ra,_rf,_rg,_rd,_rv],[1,_wc,441,_wg,_wf,_wi,_we,_wb,_wh,_wa]⟩,⟨[_rJ,_rbe,_rN,(_l (_k 145) _v9),_rdx,_ra,_rf,_rg,_rd,_rv],[1,_wc,441,_wg,_wf,_wi,_we,_wb,_wh,_wa]⟩,⟨[_rJ,_rbe,_rN,(_l (_k 153) _v9),_rdy,_ra,_rf,_rg,_rd,_rv],[1,_wc,441,_wg,_wf,_wi,_we,_wb,_wh,_wa]⟩,⟨[_rJ,_rbe,_rN,(_l (_k 161) _v9),_rdz,_ra,_rf,_rg,_rd,_rv],[1,_wc,441,_wg,_wf,_wi,_we,_wb,_wh,_wa]⟩,⟨[_rJ,_rbe,_rN,(_l (_k 169) _v9),_rdA,_ra,_rf,_rg,_rd,_rv],[1,_wc,441,_wg,_wf,_wi,_we,_wb,_wh,_wa]⟩,⟨[_rJ,_rbe,_rN,(_l (_k 177) _v9),_rdB,_ra,_rf,_rg,_rd,_rv],[1,_wc,441,_wg,_wf,_wi,_we,_wb,_wh,_wa]⟩,⟨[_rJ,_rbe,_rN,(_l (_k 185) _v9),_rdC,_ra,_rf,_rg,_rd,_rv],[1,_wc,441,_wg,_wf,_wi,_we,_wb,_wh,_wa]⟩,⟨[_rJ,_rbe,_rN,(_l (_k 193) _v9),_rdD,_ra,_rf,_rg,_rd,_rv],[1,_wc,441,_wg,_wf,_wi,_we,_wb,_wh,_wa]⟩,⟨[_rJ,_rbe,_rN,(_l (_k 201) _v9),_rdE,_ra,_rf,_rg,_rd,_rv],[1,_wc,441,_wg,_wf,_wi,_we,_wb,_wh,_wa]⟩,⟨[_rJ,_rbe,_rdF,_ra,_rb,_rg,_r6,_rd,_ri,_rT],[1,_wm,80,_wi,_we,_wb,2064,_wk,_we,5]⟩,⟨[_rJ,_rbe,_rl,_rcX,_rf,_rb,_rg,_rd,_ri,_rc],[7,1907,30963,70,35,_wu,3793,34958,_wu,_wi]⟩,⟨[_rJ,_rC,_rI,_rs,_rb,_rg,_rq,_rE,_rd,_ri],[1,_wi,5,5,_wa,_wb,_wx,_wm,_wk,_wa]⟩,⟨[_rJ,_ra,_rI,_rD,_rb,_rg,_rB,_rE,_rd,_ri],[1,_wi,_wo,_wo,_wa,_wb,_wx,_wm,_wk,_wa]⟩,⟨[_rJ,_ra,_rU,_rb,_rg,_rB,_rE,_rd,_ri],[1,_wi,_wo,_wa,_wb,_wx,_wm,_wk,_wa]⟩,⟨[_rJ,_ra,_rk,_rI,_rr,_rg,_rcj,_re,_ro,_rc],[4,47376,_wG,10200,2525,32940,_we,19996,6476,1764]⟩,⟨[_rJ,_ra,_rk,_rI,_rr,_rz,_rbM,_rbN,_re,_rc],[2,5599,_ws,8032,1629,9994,3391,1619,19992,_wc]⟩,⟨[_rJ,_r3,_ra,_rz,_rO,_rV,_rn,_rc],[3,33226,3327,_wt,1619,_wj,1634,_wm]⟩,⟨[_rJ,_rH,_rR,_rbF,_ra,_rf,_rbt,_rp,_rv,_re],[1,4128,_wm,_wf,6551,2064,441,_wb,_wa,2935]⟩,⟨[_rJ,_rcr,_ra,_rO,_rV,_rp,_rT,_re,_rc],[3,26144,1693,1619,_wD,_wt,1634,_wq,_wm]⟩,⟨[_rJ,_rH,_rcM,_rC,_rbF,_rf,_rbt,_rp,_rv,_re],[1,4128,_wm,6551,_wf,2064,441,_wb,_wa,2935]⟩,⟨[_rJ,_rC,_rcr,_rO,_rV,_rp,_rT,_re,_rc],[3,1693,26144,1619,_wD,_wt,1634,_wq,_wm]⟩,⟨[_rJ,_rbm,_rbF,_rbi,_ra,_rf,_rO,_rv,_re,_rc],[3,18268,120000,_wt,10827,_wD,1619,_wj,5863,_wm]⟩,⟨[_rbl,_rS,_rbm,_rbx,_rdb,_rf,_rO,_rc],[1,3,2,4,3,1,1,1]⟩,⟨[_rJ,_rbm,_rbF,_rca,_ra,_rf,_rg,_rbt,_rv,_re],[1,4128,_wf,_wm,_wi,2064,_wb,441,_wa,2935]⟩,⟨[_rJ,_rcr,_rbi,_ra,_rO,_rV,_rT,_re,_rc],[3,26144,_wt,1693,1619,_wD,1634,_wq,_wm]⟩,⟨[_rS,_rcr,_rdf,_rA,_rV,_rT,_re],[1,16,2,1,1,1,1]⟩,⟨[_rJ,_rbo,_rcQ,_ra,_rf,_rg,_rO,_rv,_re,_rc],[3,18268,120000,29056,_wD,_wt,1619,_wj,5863,_wm]⟩,⟨[_rJ,_rdg,_ra,_rz,_rO,_rV,_rT,_re,_rc],[3,26144,1693,_wt,1619,_wD,1634,33226,_wm]⟩,⟨[_rJ,_rC,_rbm,_rbF,_rf,_rg,_rO,_rv,_re,_rc],[3,29056,18268,120000,_wD,_wt,1619,_wj,5863,_wm]⟩,⟨[_rJ,_rC,_rcr,_rg,_rO,_rV,_rT,_re,_rc],[3,19922,26144,_wt,1619,_wD,1634,_wq,_wm]⟩]
private theorem _H18:FQ.allOkW 0 _L18=true:=by decide +kernel
private theorem _c18 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L18 i).rs:=FQ.applyCW e 0 _L18 _H18 i
private abbrev _L19:List FQ.C:=[⟨[_rJ,_ra,_rG,_rI,_rr,_rg,_ry,_rM,_rx,_re,_rc],[6,29824,8248,11968,1496,16418,8248,3391,_wK,29994,7503]⟩,⟨[_rJ,_ra,_rG,_rk,_rI,_rr,_rg,_ry,_reA,_re,_rc],[5,27114,_wD,_wr,3125,5768,18203,_wD,3391,24995,7948]⟩,⟨[_rJ,_ra,_rk,_rI,_rM,_rQ,_rp,_rcz,_rcA,_re],[3,10827,_wj,985,6631,439,3473,7503,9256,14119]⟩,⟨[_rJ,_ra,_rk,_rI,_rb4,_rM,_rQ,_rb5,_rcz,_rcA,_re],[36,136870,90000,11820,6946,89991,1795,6946,90036,111072,176374]⟩,⟨[_rJ,_ra,_rG,_rk,_rI,_rg,_ry,_rM,_rem,_re,_rc],[6,29824,8248,_wK,8936,16418,8248,3391,1496,29994,7503]⟩,⟨[_rba,_rF,_rs,_rb,_rg,_rl,_rP,_rx,_ro,_rc],[1,_we,_we,_wd,3603,3604,1,_wa,1808,1599]⟩,⟨[_rba,_ra,_rF,_rD,_rb,_rg,_ru,_rl,_rP,_rx],[1,7995,_wc,_wc,_wd,_wb,_wx,2005,1,_wa]⟩,⟨[_rba,_rU,_rb,_rl,_rp,_rP,_rx,_rn,_rc],[3,1499,_wp,3,17989,3,_wj,9014,3002]⟩,⟨[_rba,_r0,_rb,_rg,_rl,_rB,_rP,_rx,_rc],[7,8495,_wJ,17989,17996,9040,7,_wu,13001]⟩,⟨[_rba,_rF,_rs,_rb,_rg,_rl,_rm,_rP,_ro,_rc],[1,_wC,_wC,_wd,3603,3604,_wa,1,1808,1599]⟩,⟨[_rba,_rF,_rD,_rb,_ru,_rl,_rp,_rm,_rP,_rn],[1,1,1,_wd,3002,1,_wb,_wa,1,2004]⟩,⟨[_rba,_ra,_rF,_rD,_rb,_rg,_rB,_rE,_rm,_rP],[1,13001,1,1,_wd,_wb,_wx,3001,_wa,1]⟩,⟨[_rba,_ra,_rb,_ru,_rp,_rm,_rP,_rn,_rc],[2,2,4998,5999,19994,_ws,2,4011,1]⟩,⟨[_rba,_r0,_rb,_rg,_rl,_rB,_rm,_rP,_rc],[7,25995,_wJ,17989,17996,9040,_wu,7,13001]⟩,⟨[_rdc,_rt,_rF,_rA,_rs,_rl,_rj,_re,_ro],[2,1,1,1,1,1,1,1,1]⟩,⟨[_rdc,_rt,_rF,_rA,_rs,_rg,_rl,_rd,_ro],[2,1,1,1,1,1,1,1,1]⟩,⟨[_rba,_rcc,_rF,_rf,_rs,_rx,_rb,_rg,_rl,_rP,_rc],[7,18080,8495,9040,8495,_wu,_wJ,17989,17996,9047,13001]⟩,⟨[_rba,_rk,_rF,_rbz,_rb,_rg,_rl,_rP,_ro,_rc],[1,_wa,5015,_we,_wd,3603,3604,1,1808,1599]⟩,⟨[_rF,_rs,_rdW],[4,1,1]⟩,⟨[_rF,_rs,_rD],[2,1,1]⟩,⟨[_rba,_rcc,_rk,_rbc,_rf,_rb,_rl,_rp,_ri,_rP,_ro],[1,4008,1999,1999,2004,_wd,1,_wb,501,2005,3002]⟩,⟨[_rba,_rcc,_rS,_rf,_rb,_rl,_ri,_rP,_ro,_rc],[4,40,17995,20,9996,17999,_wG,24,6,_wb]⟩,⟨[_rba,_rcc,_rC,_rk,_rbc,_rf,_rci,_rb,_rg,_rE,_rP],[1,10012,13001,_wa,_wo,_wx,_wc,_wd,_wb,3001,5007]⟩,⟨[_rba,_ra,_rF,_rD,_rb,_rg,_ru,_rl,_ri,_rP],[1,7995,_wo,_wo,_wd,_wb,_wx,2005,_wa,1]⟩,⟨[_rba,_rU,_rb,_rl,_rp,_ri,_rP,_rn,_rc],[3,8999,_wp,3,17989,_wj,3,9014,3002]⟩,⟨[_rba,_rU,_rb,_rg,_rl,_rB,_ri,_rP,_rc],[7,9005,_wJ,17989,17996,9040,_wu,7,13001]⟩,⟨[_rba,_ra,_rb,_rq,_rp,_rP,_rx,_rn,_rc],[3,3,_wp,1501,17993,3,_wj,7515,3001]⟩,⟨[_rba,_ra,_rb,_rg,_rB,_rE,_rm,_rP,_rc],[2,25995,4998,19994,10010,5999,_ws,2,1]⟩,⟨[_rba,_ra,_rF,_rs,_rb,_rg,_rq,_rm,_rP,_rc],[3,17996,15015,15015,_wp,17993,9016,_wj,3,3001]⟩,⟨[_rba,_ra,_rF,_rD,_rb,_ru,_rp,_rm,_rP,_rn],[1,1,1,1,_wd,3001,_wb,_wa,1,2005]⟩,⟨[_rba,_ra,_rU,_rb,_rg,_rB,_rE,_rm,_rP],[1,13001,1,_wd,_wb,_wx,3001,_wa,1]⟩,⟨[_rba,_ra,_rb,_rq,_rp,_ri,_rP,_rn,_rc],[3,3,_wp,9001,17993,_wj,3,15,3001]⟩]
private theorem _H19:FQ.allOkW 0 _L19=true:=by decide +kernel
private theorem _c19 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L19 i).rs:=FQ.applyCW e 0 _L19 _H19 i
private abbrev _L20:List FQ.C:=[⟨[_rba,_ra,_rF,_rs,_rb,_rg,_rq,_rP,_rx,_rc],[3,17996,7515,7515,_wp,17993,9016,3,_wj,3001]⟩,⟨[_rba,_ra,_rF,_rD,_rb,_rg,_rB,_rE,_ri,_rP],[1,13001,_wo,_wo,_wd,_wb,_wx,3001,_wa,1]⟩,⟨[_rba,_ra,_rU,_rb,_rg,_rB,_rE,_rP,_rx],[1,13001,_wc,_wd,_wb,_wx,3001,1,_wa]⟩,⟨[_rba,_ra,_rF,_rs,_rb,_rq,_rp,_ri,_rP,_rc],[3,3,15,15,_wp,9016,17993,_wj,3,3001]⟩,⟨[_rba,_rS,_rF,_rs,_rb,_rq,_rl,_ri,_rP,_rc],[4,17989,20,20,9996,26,17993,_wG,4,_wb]⟩,⟨[_rba,_rbi,_ra,_rF,_rs,_rb,_rE,_r6,_ri,_rP],[1,_wb,3002,5,5,_wd,3001,_wx,_wa,1]⟩,⟨[_rbx,_ra,_rj],[1,1,1]⟩,⟨[(_t _v9 (_k 5)),_rF,_rA,_rs,_r6,_rd],[2,1,1,1,1,1]⟩,⟨[_rba,_rcY,_ra,_rf,_rx,_rb,_rg,_r6,_rP,_rc],[3,15030,17996,7515,_wj,_wp,17993,1501,7518,3001]⟩,⟨[_rba,_ra,_rk,_rF,_rbz,_rb,_rg,_r6,_rP,_rc],[3,17996,_wj,15045,7515,_wp,17993,9016,3,3001]⟩,⟨[_rba,_rcY,_ra,_rk,_rbc,_rf,_rci,_rb,_rg,_rP,_rc],[3,18032,17996,_wj,9001,9016,1501,_wp,17993,9019,3001]⟩,⟨[_rba,_rC,_rF,_rs,_rb,_rg,_rq,_rE,_ri,_rP],[1,13001,5,5,_wd,_wb,_wx,3001,_wa,1]⟩,⟨[_rba,_ra,_rU,_rb,_rg,_rB,_rE,_ri,_rP],[1,13001,_wo,_wd,_wb,_wx,3001,_wa,1]⟩,⟨[_rba,_ra,_rk,_rF,_rr,_rg,_rz,_rbM,_rbN,_rc],[2,8493,_ws,7104,1513,9992,2,3509,1501,_wc]⟩,⟨[_rba,_ra,_rk,_rF,_rr,_rg,_rz,_rc9,_ro,_rc],[1,5494,_wa,17588,2511,7998,1,_we,1501,500]⟩,⟨[_rba,_rcZ,_rF,_rr,_rz,_rO,_rV,_rp,_rcH,_rn,_rc],[3,59976,24,3,3,1501,3,17990,_wp,9013,3001]⟩,⟨[_rba,_rcZ,_ra,_rF,_rr,_rg,_rz,_rO,_rB,_rcH,_rc],[3,60000,17993,24,3,17990,3,1501,9016,_wj,3001]⟩,⟨[_rba,_rcR,_rS,_rbi,_rF,_rr,_rz,_rO,_rV,_rcB,_rc],[3,12128,9013,17990,24,3,3,1501,9016,1516,3001]⟩,⟨[_rcR,_rS,_rdc,_rA,_rV,_rcB,_re],[8,1,2,1,1,1,1]⟩,⟨[_rS,_rbx,_rcc,(_t _v3 (_k 5)),_rf,_rz,_rO,_rc],[3,5,2,3,1,1,1,1]⟩,⟨[_rba,(_l (_k 5) _v3),(_t _v9 (_k 5)),_ra,_rF,_rA,_rr,_rg,_rbt,_rV,_re],[1,3001,990,10501,8,495,1,_wb,500,_wa,494]⟩,⟨[_rba,_rcY,(_t _v24 (_k 2)),_ra,_rF,_rf,_rr,_rg,_rz,_rO,_rcH,_rc],[3,18032,60000,8977,24,9016,3,8974,9019,1501,_wj,3001]⟩,⟨[_rba,(_l (_k 2) _v24),_ra,_rF,_rr,_rg,_rz,_rO,_rV,_rcB,_rc],[3,12128,8977,24,3,17990,3,1501,9016,1516,3001]⟩,⟨[_rba,_rcR,_rC,_rF,_rr,_rg,_rz,_rO,_rV,_rcB,_rc],[3,12128,8977,24,3,17990,3,1501,9016,1516,3001]⟩,⟨[_rba,_ra,_rG,_rF,_rr,_rg,_rz,_ry,_rM,_rx,_rc],[6,7934,8012,8240,1030,15940,6,8012,3509,_wK,7503]⟩,⟨[_rcC,(_t _v9 (_k 24)),_rt,_rG,_rF,_rA,_rr,_rg,_ry,_rcD,_re,_rc],[32,10,7,3,48,5,6,3,3,2,5,1]⟩,⟨[_rba,(_t _v20 (_k 9)),_ra,_rG,_rk,_rF,_ren,_rr,_rg,_rz,_ry,_rc],[5,28072,8951,9016,_wr,31796,3509,5537,17962,5,9016,8007]⟩,⟨[_rba,_rcW,(_l (_k 9) _v20),_rbB,_rG,_rk,_rbc,_rf,_rbI,_rbC,_rz,_ry,_rp,_rc],[3,18022,11992,479424,3,_wj,_wj,9011,1499,7491,9014,3,8975,3002]⟩,⟨[_rba,_rcC,_rcW,_rS,_rbi,_rk,_rf,_rr,_rz,_ry,_rbq,_rcD,_rc],[12,83872,15898,16857,41519,30000,7949,3750,7961,16869,16869,5242,17627]⟩,⟨[_rcC,_rS,_rbx,(_t _v9 (_k 25)),_rF,_rA,_rr,_ry,_rbq,_rcD,_re,_rc],[32,3,4,10,48,5,6,3,3,2,5,1]⟩,⟨[_rba,(_l (_k 9) _v20),_rbB,_rek,_ra,_rk,_rbc,_rf,_rbI,_rbC,_rg,_rz,_rb4,_rb5],[1,20008,544064,16014,4993,_wa,_wa,8007,_wc,8501,1991,8008,3001,3001]⟩,⟨[_rba,_rcC,_rcW,_rC,_rk,_rbc,_rf,_rg,_rz,_ry,_rbq,_rcD,_rc],[6,31936,11074,12956,_wK,_wK,5537,20447,5543,_wp,_wp,1996,8501]⟩]
private theorem _H20:FQ.allOkW 0 _L20=true:=by decide +kernel
private theorem _c20 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L20 i).rs:=FQ.applyCW e 0 _L20 _H20 i
private abbrev _L21:List FQ.C:=[⟨[_rba,_rcC,_rbR,_ra,_rG,_rk,_rbc,_rbS,_rg,_rz,_ry,_rcD,_rc],[5,56144,354368,8951,9016,_wr,_wr,5537,17962,5,9016,3509,8007]⟩,⟨[(_t _v20 (_k 11)),(_l (_k 5) _v27),_ren,(_l (_m 16 _v27) (_s (_a (_s _v3 _v0) _v1) (_k 8)))],[8,16,1,1]⟩,⟨[_rcE,_r3,_rt,_rG,_rF,_rA,_rr,_rg,_ry,_rM],[6,3,5,1,16,3,2,1,1,1]⟩,⟨[(_t _v9 (_k 21)),_rt,_rG,_rF,_rA,_rr,_rg,_ry,_rM,_re],[6,5,1,16,3,2,1,1,1,3]⟩,⟨[_rbX,_rbl,_rc0,(_t _v3 (_k 45)),_rbB,_rt,_rf,_rbI,_rbC,_rg,_rQ],[40,3,2,5,256,5,1,5,4,5,1]⟩,⟨[_rcE,_rbR,_rt,_rG,_rA,_rbS,_rg,_ry,_rQ,_re],[18,384,5,5,9,6,5,5,1,7]⟩,⟨[_rbX,_rbl,_rc0,_rS,_reo,_rbB,_rf,_rbI,_rbC,_rQ],[40,3,2,5,5,256,1,5,4,1]⟩,⟨[_rcE,_rS,_rbR,_rG,_rA,_rbS,_ry,_rQ,_re],[18,5,384,5,9,6,5,1,7]⟩,⟨[_rba,_rbl,_rc0,_rdN,_rbB,_ra,_rk,_rbc,_rf,_rbC,_rQ,_rp],[1,2306,4210,_wc,185536,2502,_wa,_wa,2105,2899,100,_wb]⟩,⟨[_rcE,_rS,_rF,_rA,_rr,_ry,_rQ,_rbq,_re],[18,5,48,9,6,5,1,5,7]⟩,⟨[_rba,_rbl,_rc0,(_l (_k 45) _v3),_rC,_rbB,_rk,_rbc,_rf,_rbC,_rg,_rQ],[1,2306,4210,_wc,12501,185536,_wa,_wa,2105,2899,_wb,100]⟩,⟨[_rbX,_rcs,(_t _v3 (_k 45)),_rbB,_rt,_rf,_rbI,_rbC,_rg,_rQ,_rP],[40,2,5,256,5,1,5,4,5,1,3]⟩,⟨[_rbX,(_t _v3 (_k 45)),_rbR,_rt,_rG,_rbI,_rbS,_rg,_ry,_rc],[8,5,128,14,1,1,2,6,1,2]⟩,⟨[_rbX,_rcs,_rS,_reo,_rbB,_rf,_rbI,_rbC,_rQ,_rP],[40,2,5,5,256,1,5,4,1,3]⟩,⟨[_rbX,_rS,_reo,_rbR,_rt,_rG,_rbI,_rbS,_ry,_rc],[8,6,5,128,8,1,1,2,1,2]⟩,⟨[_rba,_rcs,_rdN,_rbB,_ra,_rk,_rbc,_rf,_rbC,_rz,_rQ,_rp],[1,4210,_wc,185536,2502,_wa,_wa,2105,2899,2306,100,7693]⟩,⟨[_rba,_rS,_rbR,_rG,_rk,_rbc,_rbS,_rz,_ry,_rM,_rp,_rc],[6,8006,65920,8012,_wK,_wK,1030,6,8012,3509,15940,7503]⟩,⟨[_rba,_rcs,_rdN,_rbi,_rbB,_ra,_rk,_rbc,_rf,_rbC,_rz,_rb4,_rb5],[1,6010,_wc,6993,223936,3002,_wa,_wa,3005,3499,3006,500,500]⟩,⟨[_rba,_rS,_rbi,_rbR,_rk,_rbc,_rbS,_rz,_ry,_rM,_rbq,_rc],[6,8006,15940,65920,_wK,_wK,1030,6,8012,3509,8012,7503]⟩,⟨[_rba,_rbX,_rcs,_rbB,_ra,_rk,_rbc,_rf,_rbI,_rbC,_rg,_rz,_rb4,_rb5],[1,20008,16014,544064,4993,_wa,_wa,8007,_wc,8501,1991,8008,3001,3001]⟩,⟨[_rba,_rbR,_ra,_rk,_rbc,_rbS,_rg,_rz,_ry,_rM,_rbq,_rc],[6,65920,7934,_wK,_wK,1030,15940,6,8012,3509,8012,7503]⟩,⟨[_rba,_rcs,(_l (_k 45) _v3),_rC,_rbB,_rk,_rbc,_rf,_rbC,_rg,_rz,_rQ],[1,4210,_wc,10195,185536,_wa,_wa,2105,2899,7693,2306,100]⟩,⟨[_rba,_rC,_rbR,_rG,_rk,_rbc,_rbS,_rg,_rz,_ry,_rM,_rc],[6,7934,65920,8012,_wK,_wK,1030,15940,6,8012,3509,7503]⟩,⟨[_rY,_rF,_rs,_rb,_rl,_rj,_rx,_re,_ro,_rc],[5,12525,12525,12495,21724,3819,_wr,13270,1942,11544]⟩,⟨[_rY,_rH,_ra,_rF,_rf,_rD,_rb,_ru,_rj,_rx,_re],[1,4072,13580,_wc,2036,_wc,_wd,2970,_wb,_wa,618]⟩,⟨[_rY,_rH,_ra,_rf,_rU,_rb,_rl,_rj,_rx,_rc],[1,5308,8318,_ww,149,_wd,558,5295,_wa,1176]⟩,⟨[_rY,_ra,_rb,_ru,_rl,_rp,_rd,_rx,_rc],[2,589,4998,_wg,6573,9994,5308,_ws,_wc]⟩,⟨[_rY,_ra,_rb,_rg,_rl,_rB,_rd,_rx,_rc],[2,15593,4998,9994,1563,_wg,5308,_ws,_wc]⟩,⟨[_rY,_rF,_rs,_rb,_rl,_rj,_rm,_re,_ro,_rc],[5,25025,25025,12495,21724,3819,_wr,13270,1942,11544]⟩,⟨[_rY,_rH,_ra,_rF,_rf,_rD,_rb,_ru,_rj,_rcg,_rm],[1,5308,13580,1,_ww,1,_wd,2970,_wb,618,_wa]⟩,⟨[_rY,_ra,_rF,_rD,_rb,_ru,_rj,_rB,_rm,_re],[1,13580,1,1,_wd,2970,_wb,2036,_wa,_ww]⟩,⟨[_rY,_rH,_ra,_rF,_rf,_rD,_rb,_ru,_rj,_rE,_rm],[1,5308,14198,1,_ww,1,_wd,2352,_wb,618,_wa]⟩]
private theorem _H21:FQ.allOkW 0 _L21=true:=by decide +kernel
private theorem _c21 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L21 i).rs:=FQ.applyCW e 0 _L21 _H21 i
private abbrev _L22:List FQ.C:=[⟨[_rY,_ra,_rF,_rD,_rb,_ru,_rj,_rcq,_rm,_re],[1,11544,1,1,_wd,_wx,_wb,2036,_wa,_ww]⟩,⟨[_rt,_rF,_rD,_ru,_rj,_rch],[1,1,1,1,1,1]⟩,⟨[_rY,_rH,_ra,_rf,_r0,_rb,_rl,_rj,_rm,_rc],[1,5308,8318,_ww,2351,_wd,558,5295,_wa,1176]⟩,⟨[_rY,_rF,_rs,_rb,_rg,_rl,_rd,_rm,_ro,_rc],[5,25025,25025,12495,3819,21724,13270,_wr,1942,11544]⟩,⟨[_rY,_ra,_rF,_rD,_rb,_ru,_rp,_rd,_rm,_rn],[1,3581,1,1,_wd,2970,_wb,_ww,_wa,2036]⟩,⟨[_rY,_ra,_rF,_rD,_rb,_rg,_rB,_rE,_rd,_rm],[1,_wi,1,1,_wd,_wb,_wx,2970,_ww,_wa]⟩,⟨[_rY,_ra,_rb,_ru,_rp,_rd,_rm,_rn,_rc],[2,7162,4998,5937,19994,5308,_ws,4073,1]⟩,⟨[_rY,_r0,_rb,_rg,_rl,_rB,_rd,_rm,_rc],[7,33093,_wJ,3793,28860,1942,18578,_wu,_wi]⟩,⟨[_rY,_r3,_rF,_rs,_rb,_rl,_rj,_ri,_ro,_rc],[5,13270,25,25,12495,21724,3819,_wr,1942,11544]⟩,⟨[_rY,_rcc,_rF,_rf,_rs,_rx,_rb,_rl,_rj,_re,_rc],[7,3884,15593,1942,15593,_wu,_wJ,28860,3793,16636,_wi]⟩,⟨[_rY,_rk,_rF,_rbz,_rb,_rl,_rj,_re,_ro,_rc],[5,_wr,25075,12525,12495,21724,3819,13270,1942,11544]⟩,⟨[_rY,_rbl,_rcc,_ra,_rk,_rbc,_rf,_rci,_rb,_rj,_rc],[1,372,6052,9620,_wa,3021,3026,521,_wd,6039,990]⟩,⟨[_rY,_ra,_rF,_rD,_rb,_ru,_rl,_rj,_ri,_re],[1,11544,_wo,_wo,_wd,_wx,2036,_wb,_wa,_ww]⟩,⟨[_rY,_rH,_ra,_rf,_rU,_rb,_rl,_rj,_ri,_rc],[1,5308,8318,_ww,2649,_wd,558,5295,_wa,1176]⟩,⟨[_rY,_rS,_rF,_rs,_rb,_rl,_rd,_ri,_ro,_rc],[4,3819,20,20,9996,18143,10616,_wG,26,_wb]⟩,⟨[_rY,_rC,_rF,_rs,_rb,_rg,_rl,_rd,_ri,_ro],[1,11544,5,5,_wd,_wb,2036,_ww,_wa,_wx]⟩,⟨[_rY,_ra,_rF,_rD,_rb,_rg,_ru,_rd,_ri,_rn],[1,13580,_wo,_wo,_wd,_wb,2970,_ww,_wa,2036]⟩,⟨[_rY,_rU,_rb,_rl,_rp,_rd,_ri,_rn,_rc],[3,1901,_wp,10743,3793,7962,_wj,1916,6551]⟩,⟨[_rY,_rU,_rb,_rg,_rl,_rB,_rd,_ri,_rc],[7,1907,_wJ,3793,28860,1942,18578,_wu,_wi]⟩,⟨[_rY,_rH,_ra,_rf,_rb,_rj,_rm,_rx,_rn,_rc],[1,5308,9620,_ww,_wd,6039,521,1979,372,990]⟩,⟨[_rY,_ra,_rF,_rs,_rb,_rq,_rj,_rm,_re,_rc],[1,9620,_wC,_wC,_wd,3026,6039,_wa,_ww,990]⟩,⟨[_rY,_rH,_ra,_rf,_r0,_rb,_rj,_rm,_rn,_rc],[1,5308,9620,_ww,1979,_wd,6039,_wa,372,990]⟩,⟨[_rY,_ra,_rb,_rq,_rp,_rd,_rx,_rn,_rc],[1,3581,_wd,521,6039,_ww,_wa,_we,990]⟩,⟨[_rY,_ra,_rb,_rg,_rB,_rE,_rd,_rm,_rc],[2,33093,4998,19994,10010,5937,5308,_ws,1]⟩,⟨[_rY,_ra,_rF,_rs,_rb,_rg,_rq,_rd,_rm,_rc],[1,9620,_wC,_wC,_wd,6039,3026,_ww,_wa,990]⟩,⟨[_rY,_ra,_rU,_rb,_rg,_rB,_rE,_rd,_rm],[1,_wi,1,_wd,_wb,_wx,2970,_ww,_wa]⟩,⟨[_rY,_ra,_rF,_rs,_rb,_rq,_rj,_rx,_re,_rc],[1,9620,_we,_we,_wd,3026,6039,_wa,_ww,990]⟩,⟨[_rY,_ra,_rF,_rD,_rb,_ru,_rj,_ri,_re,_rn],[1,13580,_wo,_wo,_wd,2970,_wb,_wa,_ww,2036]⟩,⟨[_rY,_rH,_ra,_rf,_rU,_rb,_rq,_rj,_rx,_rc],[1,5308,9620,_ww,149,_wd,372,6039,_wa,990]⟩,⟨[_rdc,_rF,_rA,_rs,_rq,_re],[2,1,1,1,1,1]⟩,⟨[_rY,_rcc,_ra,_rf,_rx,_rb,_rq,_rj,_re,_rc],[1,_wg,9620,_we,_wa,_wd,521,6039,149,990]⟩,⟨[_rY,_ra,_rk,_rF,_rbz,_rb,_rq,_rj,_re,_rc],[1,9620,_wa,5015,_we,_wd,3026,6039,_ww,990]⟩]
private theorem _H22:FQ.allOkW 0 _L22=true:=by decide +kernel
private theorem _c22 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L22 i).rs:=FQ.applyCW e 0 _L22 _H22 i
private abbrev _L23:List FQ.C:=[⟨[_rY,_rcc,_ra,_rk,_rbc,_rf,_rci,_rb,_rq,_rj,_rc],[1,5308,9620,_wa,2649,_ww,149,_wd,372,6039,990]⟩,⟨[_rY,_rH,_ra,_rf,_rU,_rb,_rq,_rj,_ri,_rc],[1,5308,9620,_ww,2649,_wd,372,6039,_wa,990]⟩,⟨[_rY,_ra,_rb,_rq,_rp,_rd,_ri,_rn,_rc],[1,3581,_wd,3021,6039,_ww,_wa,5,990]⟩,⟨[_rY,_ra,_rF,_rs,_rb,_rg,_rq,_rd,_rx,_rc],[1,9620,_we,_we,_wd,6039,3026,_ww,_wa,990]⟩,⟨[_rY,_ra,_rF,_rD,_rb,_rg,_rB,_rE,_rd,_ri],[1,_wi,_wo,_wo,_wd,_wb,_wx,2970,_ww,_wa]⟩,⟨[_rY,_ra,_rU,_rb,_rg,_rB,_rE,_rd,_rx],[1,_wi,_wc,_wd,_wb,_wx,2970,_ww,_wa]⟩,⟨[_rY,_ra,_rF,_rs,_rb,_rq,_rp,_rd,_ri,_rc],[1,3581,5,5,_wd,3026,6039,_ww,_wa,990]⟩,⟨[_rY,_rS,_rF,_rs,_rb,_rq,_rl,_rd,_ri,_rc],[4,3793,20,20,9996,26,18117,10616,_wG,_wb]⟩,⟨[_rY,_rbi,_ra,_rF,_rs,_rb,_rE,_r6,_rd,_ri],[1,_wb,6551,5,5,_wd,2970,_wx,_ww,_wa]⟩,⟨[_rY,_rcY,_ra,_rf,_rx,_rb,_rg,_r6,_rd,_rc],[1,_wg,9620,_we,_wa,_wd,6039,521,149,990]⟩,⟨[_rY,_ra,_rk,_rF,_rbz,_rb,_rg,_r6,_rd,_rc],[1,9620,_wa,5015,_we,_wd,6039,3026,_ww,990]⟩,⟨[_rY,_rcY,_ra,_rk,_rbc,_rf,_rci,_rb,_rg,_rP,_rc],[1,6052,9620,_wa,3021,3026,521,_wd,6039,372,990]⟩,⟨[_rY,_rC,_rF,_rs,_rb,_rg,_rq,_rE,_rd,_ri],[1,_wi,5,5,_wd,_wb,_wx,2970,_ww,_wa]⟩,⟨[_rY,_ra,_rU,_rb,_rg,_rB,_rE,_rd,_ri],[1,_wi,_wo,_wd,_wb,_wx,2970,_ww,_wa]⟩,⟨[_rY,_ra,_rk,_rF,_rr,_rg,_rcj,_re,_ro,_rc],[4,46816,_wG,10232,2529,32492,_we,10616,6252,1876]⟩,⟨[_rY,_ra,_rk,_rF,_rr,_rz,_rbM,_rbN,_re,_rc],[2,5599,_ws,7600,1575,9994,3447,1563,15302,_wc]⟩,⟨[_rY,_r3,_ra,_rF,_rr,_rO,_rV,_rp,_rn,_rc],[1,_ww,1081,8,1,521,_wa,6039,526,990]⟩,⟨[_rY,_rH,_rR,_rcZ,_ra,_rF,_rf,_rr,_rbt,_rp,_rcH,_re],[1,4072,2970,20000,6551,8,2036,1,469,_wb,_wa,618]⟩,⟨[_rY,_rcR,_ra,_rF,_rr,_rO,_rV,_rp,_rcB,_re,_rc],[1,4208,555,8,1,521,3026,6039,526,_ww,990]⟩,⟨[_rY,_rcM,_rC,_rF,_rr,_rbt,_rV,_rp,_re,_rc],[1,1578,2659,8,1,5,_wa,8143,_ww,464]⟩,⟨[_rY,_rbi,_r3,_ra,_rF,_rr,_rO,_rV,_rB,_rc],[1,6039,_ww,1081,8,1,521,_wa,526,990]⟩,⟨[_rY,_rbm,_rbi,_rbl,_rcZ,_ra,_rF,_rf,_rr,_rO,_rcH,_rc],[1,6052,6039,372,20000,3581,8,3026,1,521,_wa,990]⟩,⟨[_rY,_rbi,_rcR,_ra,_rF,_rr,_rO,_rV,_rcB,_re,_rc],[1,6039,4208,555,8,1,521,3026,526,_ww,990]⟩,⟨[_rbm,_rS,_rbx,_rdb,_rf,_rz,_rO,_rc],[2,3,5,3,1,1,1,1]⟩,⟨[_rY,_rbm,_rca,_rcZ,_ra,_rF,_rf,_rr,_rg,_rbt,_rcH,_re],[1,4072,2970,20000,_wi,8,2036,1,_wb,469,_wa,618]⟩,⟨[_rS,_rcR,_rdc,_rA,_rV,_rcB,_re],[1,8,2,1,1,1,1]⟩,⟨[_rY,_rcc,(_l (_k 5) _v3),(_t _v24 (_k 2)),_ra,_rF,_rf,_rr,_rg,_rbt,_rcH,_re],[1,4072,2970,20000,_wi,8,2036,1,_wb,469,_wa,618]⟩,⟨[_rdf,_rS,(_l (_k 2) _v24),_rA,_rV,_rcB,_re],[2,1,8,1,1,1,1]⟩,⟨[_rY,_rbo,_ra,_rF,_rf,_rr,_rz,_rO,_rV,_re,_rc],[1,1052,1081,8,526,1,6039,521,_wa,8167,990]⟩,⟨[_rY,_rbm,_rC,_rF,_rf,_rr,_rg,_rO,_rV,_re,_rc],[1,1052,7120,8,526,1,6039,521,_wa,2128,990]⟩,⟨[_rY,_ra,_rG,_rF,_rr,_rz,_ry,_rM,_rx,_re,_rc],[2,4450,2712,3408,426,5398,2712,1149,_ws,10706,_wc]⟩,⟨[_rY,_rcC,_ra,_rG,_rk,_rF,_rr,_ry,_rp,_rcD,_re,_rc],[5,55152,8827,9078,_wr,32788,5661,9078,18091,3447,13270,7976]⟩]
private theorem _H23:FQ.allOkW 0 _L23=true:=by decide +kernel
private theorem _c23 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L23 i).rs:=FQ.applyCW e 0 _L23 _H23 i
private abbrev _L24:List FQ.C:=[⟨[_rY,_rcC,_rbi,_ra,_rk,_rF,_rr,_ry,_rbq,_rcD,_re,_rc],[5,55152,18091,8827,_wr,32788,5661,9078,9078,3447,13270,7976]⟩,⟨[_rY,_rek,_rbB,_ra,_rk,_rbc,_rf,_rbC,_rg,_ry,_rbq,_re,_rc],[2,6894,119808,15593,_ws,_ws,3447,1872,9994,1563,1563,1861,_wc]⟩,⟨[_rY,_rcC,_rbR,_ra,_rk,_rbc,_rbS,_rg,_ry,_rbq,_rcD,_re,_rc],[5,55152,362304,26918,_wr,_wr,5661,18091,9078,9078,3447,13270,7976]⟩,⟨[_rY,_rcC,_rC,_rk,_rF,_rr,_rg,_ry,_rbq,_rcD,_re,_rc],[5,55152,26918,_wr,32788,5661,18091,9078,9078,3447,13270,7976]⟩,⟨[_rS,_rcE,_r3,_rt,_rG,_rF,_rA,_rr,_ry,_rM],[1,6,3,4,1,16,3,2,1,1]⟩,⟨[_rS,(_t _v9 (_k 21)),_rG,_rF,_rA,_rr,_ry,_rQ,_re],[5,18,5,48,9,6,5,1,7]⟩,⟨[_rbX,_rS,_rbl,_rc0,_reo,_rbB,_rf,_rbI,_rbC,_rQ],[40,5,3,2,5,256,1,5,4,1]⟩,⟨[_rS,_rcE,_rbR,_rG,_rA,_rbS,_ry,_rQ,_re],[5,18,384,5,9,6,5,1,7]⟩,⟨[_rY,_rc0,_rdN,_rbB,_ra,_rk,_rbc,_rf,_rbC,_rQ,_rp,_re],[5,21298,12505,919744,30410,_wr,_wr,10649,14371,469,49995,1683]⟩,⟨[_rS,_rcE,_rF,_rA,_rr,_ry,_rQ,_rbq,_re],[5,18,48,9,6,5,1,5,7]⟩,⟨[_rY,_rbX,_rcs,_rbB,_ra,_rk,_rbc,_rf,_rbI,_rbC,_rz,_rQ,_rp],[1,20008,5260,312000,3581,_wa,_wa,2630,_wc,4875,1164,594,8835]⟩,⟨[_rY,_rbR,_ra,_rG,_rk,_rbc,_rbS,_ry,_rM,_rp,_re,_rc],[2,27264,4450,2712,_ws,_ws,426,2712,1149,5398,5308,_wc]⟩,⟨[_rY,_rbX,_rcs,_rbB,_ra,_rk,_rbc,_rf,_rbI,_rbC,_rg,_rz,_rb4,_rb5],[1,20008,15952,540096,11228,_wa,_wa,7976,_wc,8439,4677,5322,2970,2970]⟩,⟨[_rY,_rbR,_ra,_rk,_rbc,_rbS,_rg,_ry,_rM,_rbq,_re,_rc],[2,27264,9848,_ws,_ws,426,5398,2712,1149,2712,5308,_wc]⟩,⟨[_rY,_rbX,_rC,_rbB,_rk,_rbc,_rbI,_rbC,_rg,_rM,_rQ,_re],[3,60024,14440,599360,_wj,_wj,7503,9365,3697,6575,467,7028]⟩,⟨[_rY,_rC,_rbR,_rG,_rk,_rbc,_rbS,_rg,_ry,_rM,_re,_rc],[2,9848,27264,2712,_ws,_ws,426,5398,2712,1149,5308,_wc]⟩,⟨[_rbg,_rZ,_rs,_rb,_rl,_rj,_rx,_re,_ro,_rc],[1,2504,2504,_wd,4341,763,_wa,_wk,387,2309]⟩,⟨[_rbg,_ra,_rZ,_rD,_rb,_ru,_rj,_rx,_re,_rn],[1,13577,_wc,_wc,_wd,2973,_wb,_wa,_wk,2032]⟩,⟨[_rbg,_r3,_r0,_rb,_rl,_rj,_rx,_rn,_rc],[7,34993,15593,_wJ,28839,3793,_wu,1935,_wi]⟩,⟨[_rbg,_rH,_rR,_ra,_rf,_r0,_rb,_rj,_rx,_re],[1,4064,2973,_wi,2032,472,_wd,_wb,_wa,2967]⟩,⟨[_rbg,_ra,_rb,_rl,_rp,_rd,_rx,_rn,_rc],[2,5599,4998,1557,9994,9998,_ws,5008,_wc]⟩,⟨[_rbg,_ra,_rb,_rg,_rl,_rB,_rd,_rx,_rc],[2,15593,4998,9994,1557,5008,9998,_ws,_wc]⟩,⟨[_rbg,_ra,_rZ,_rs,_rb,_rq,_rj,_rx,_re,_rc],[1,9613,2504,2504,_wd,3023,6035,_wa,_wk,991]⟩,⟨[_rbg,_r3,_ra,_rb,_rq,_rj,_rx,_rn,_rc],[1,_wk,9613,_wd,519,6035,_wa,2504,991]⟩,⟨[_rbg,_ra,_rb,_rq,_rp,_rd,_rx,_rn,_rc],[1,3578,_wd,519,6035,_wk,_wa,2504,991]⟩,⟨[_rbg,_ra,_rZ,_rs,_rb,_rg,_rq,_rd,_rx,_rc],[1,9613,2504,2504,_wd,6035,3023,_wk,_wa,991]⟩,⟨[_rbg,_ra,_rZ,_rD,_rb,_rg,_rB,_rE,_rd,_rx],[1,_wi,_wc,_wc,_wd,_wb,_wC,2973,_wk,_wa]⟩,⟨[_rbg,_ra,_rU,_rb,_rg,_rB,_rE,_rd,_rx],[1,_wi,_wc,_wd,_wb,_wC,2973,_wk,_wa]⟩,⟨[_rbg,_rZ,_rs,_rb,_rl,_rj,_rm,_re,_ro,_rc],[1,5004,5004,_wd,4341,763,_wa,_wk,387,2309]⟩,⟨[_rbg,_rH,_ra,_rZ,_rf,_rD,_rb,_ru,_rj,_rcg,_rm],[1,9998,13577,1,_wk,1,_wd,2973,_wb,2967,_wa]⟩,⟨[_rbg,_rbm,_ra,_rZ,_rf,_rD,_rb,_ru,_rj,_rm,_re],[1,4064,13577,1,2032,1,_wd,2973,_wb,_wa,2967]⟩,⟨[_rbg,_rH,_ra,_rZ,_rf,_rD,_rb,_ru,_rj,_rE,_rm],[1,9998,16544,1,_wk,1,_wd,6,_wb,2967,_wa]⟩]
private theorem _H24:FQ.allOkW 0 _L24=true:=by decide +kernel
private theorem _c24 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L24 i).rs:=FQ.applyCW e 0 _L24 _H24 i
private abbrev _L25:List FQ.C:=[⟨[_rt,_rZ,_rD,_ru,_rj,_rch],[1,1,1,1,1,1]⟩,⟨[_rbg,_r3,_r0,_rb,_rl,_rj,_rm,_rn,_rc],[7,34993,33093,_wJ,28839,3793,_wu,1935,_wi]⟩,⟨[_rbg,_rH,_rR,_ra,_rf,_r0,_rb,_rj,_rm,_re],[1,4064,2973,_wi,2032,2972,_wd,_wb,_wa,2967]⟩,⟨[_rbg,_ra,_rZ,_rs,_rb,_rq,_rj,_rm,_re,_rc],[1,9613,5004,5004,_wd,3023,6035,_wa,_wk,991]⟩,⟨[_rbg,_r3,_ra,_r0,_rb,_rj,_rm,_rn,_rc],[1,_wk,9613,1981,_wd,6035,_wa,3023,991]⟩,⟨[_rbg,_ra,_rZ,_rs,_rb,_rg,_rd,_rm,_rn,_ro],[1,13577,2972,2972,_wd,_wb,_wk,_wa,2032,2973]⟩,⟨[_rbg,_ra,_rZ,_rD,_rb,_ru,_rp,_rd,_rm,_rn],[1,3578,1,1,_wd,2973,_wb,_wk,_wa,2032]⟩,⟨[_rbg,_ra,_rZ,_rD,_rb,_rg,_rB,_rE,_rd,_rm],[1,_wi,1,1,_wd,_wb,_wC,2973,_wk,_wa]⟩,⟨[_rbg,_ra,_rb,_ru,_rp,_rd,_rm,_rn,_rc],[2,7156,4998,5943,19994,9998,_ws,4065,1]⟩,⟨[_rbg,_ra,_rU,_rb,_rg,_rB,_rE,_rd,_rm],[1,_wi,1,_wd,_wb,_wC,2973,_wk,_wa]⟩,⟨[_rbg,_r3,_rZ,_rs,_rb,_rl,_rj,_ri,_ro,_rc],[1,_wk,4,4,_wd,4341,763,_wa,387,2309]⟩,⟨[_rdM,_rt,_rZ,_rA,_rs,_rl,_rj,_re,_ro],[2,1,1,1,1,1,1,1,1]⟩,⟨[_rbg,_rb6,_rZ,_rf,_rs,_rx,_rb,_rl,_rj,_re,_rc],[7,3870,15593,1935,15593,_wu,_wJ,28839,3793,33058,_wi]⟩,⟨[_rbg,_rk,_rZ,_rbz,_rb,_rl,_rj,_re,_ro,_rc],[1,_wa,5012,2504,_wd,4341,763,_wk,387,2309]⟩,⟨[_rZ,_rs,_rdW],[4,1,1]⟩,⟨[_rZ,_rs,_rD],[2,1,1]⟩,⟨[_rbl,_rb6,_rb9,_rt,_rbJ,_rf,_rci,_rj,_rc],[1,2,3,7,1,1,1,3,1]⟩,⟨[_rbg,_rb6,_rR,_ra,_rf,_rb,_rl,_rj,_ri,_re],[1,8,_wo,_wi,4,_wd,2028,_wb,_wa,4995]⟩,⟨[_rbg,_ra,_rZ,_rD,_rb,_ru,_rj,_ri,_re,_rn],[1,13577,_wo,_wo,_wd,2973,_wb,_wa,_wk,2032]⟩,⟨[_rbg,_r3,_rU,_rb,_rl,_rj,_ri,_rn,_rc],[7,34993,1907,_wJ,28839,3793,_wu,1935,_wi]⟩,⟨[_rbg,_rH,_rR,_ra,_rf,_rb,_rl,_rj,_ri,_re],[1,8,_wo,_wi,4,_wd,2028,_wb,_wa,4995]⟩,⟨[_rbg,_rS,_rZ,_rs,_rb,_rl,_rd,_ri,_ro,_rc],[4,3815,16,16,9996,18127,19996,_wG,22,_wb]⟩,⟨[_rbg,_rC,_rZ,_rs,_rb,_rg,_rl,_rd,_ri,_ro],[1,11545,4,4,_wd,_wb,2032,_wk,_wa,_wC]⟩,⟨[_rbg,_ra,_rZ,_rD,_rb,_rg,_ru,_rd,_ri,_rn],[1,13577,_wo,_wo,_wd,_wb,2973,_wk,_wa,2032]⟩,⟨[_rbg,_rU,_rb,_rl,_rp,_rd,_ri,_rn,_rc],[3,1901,_wp,10734,3793,_wq,_wj,1913,6551]⟩,⟨[_rbg,_rU,_rb,_rg,_rl,_rB,_rd,_ri,_rc],[7,1907,_wJ,3793,28839,1935,34993,_wu,_wi]⟩,⟨[_rbg,_r3,_ra,_rZ,_rs,_rb,_rq,_rj,_ri,_rc],[1,_wk,9613,4,4,_wd,3023,6035,_wa,991]⟩,⟨[_rdM,_rZ,_rA,_rs,_rq,_re],[2,1,1,1,1,1]⟩,⟨[_rbg,_rb6,_ra,_rf,_rx,_rb,_rq,_rj,_re,_rc],[1,5008,9613,2504,_wa,_wd,519,6035,2495,991]⟩,⟨[_rbg,_ra,_rk,_rZ,_rbz,_rb,_rq,_rj,_re,_rc],[1,9613,_wa,5012,2504,_wd,3023,6035,_wk,991]⟩,⟨[_rbg,_rb6,_rR,_ra,_rk,_rbJ,_rf,_rb,_rj,_ri,_re],[1,4064,2973,_wi,2028,2028,2032,_wd,_wb,472,2967]⟩,⟨[_rbg,_r3,_ra,_rb,_rq,_rj,_ri,_rn,_rc],[1,_wk,9613,_wd,3019,6035,_wa,4,991]⟩]
private theorem _H25:FQ.allOkW 0 _L25=true:=by decide +kernel
private theorem _c25 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L25 i).rs:=FQ.applyCW e 0 _L25 _H25 i
private abbrev _L26:List FQ.C:=[⟨[_rbg,_rH,_rR,_ra,_rf,_rU,_rb,_rj,_ri,_re],[1,4064,2973,_wi,2032,2028,_wd,_wb,_wa,2967]⟩,⟨[_rbg,_ra,_rb,_rq,_rp,_rd,_ri,_rn,_rc],[1,3578,_wd,3019,6035,_wk,_wa,4,991]⟩,⟨[_rbg,_ra,_rZ,_rs,_rb,_rq,_rp,_rd,_ri,_rc],[1,3578,4,4,_wd,3023,6035,_wk,_wa,991]⟩,⟨[_rbg,_rS,_rZ,_rs,_rb,_rq,_rl,_rd,_ri,_rc],[4,3793,16,16,9996,22,18105,19996,_wG,_wb]⟩,⟨[_rbg,_rbi,_ra,_rZ,_rs,_rb,_rE,_r6,_rd,_ri],[1,_wb,6551,4,4,_wd,2973,_wC,_wk,_wa]⟩,⟨[(_t _v9 (_k 33)),_rZ,_rA,_rs,_r6,_rd],[2,1,1,1,1,1]⟩,⟨[_rbg,_rel,_ra,_rf,_rx,_rb,_rg,_r6,_rd,_rc],[1,5008,9613,2504,_wa,_wd,6035,519,2495,991]⟩,⟨[_rbg,_ra,_rk,_rZ,_rbz,_rb,_rg,_r6,_rd,_rc],[1,9613,_wa,5012,2504,_wd,6035,3023,_wk,991]⟩,⟨[_rbg,_rel,_ra,_rk,_rbJ,_rf,_rci,_rb,_rg,_rd,_rc],[1,6046,9613,_wa,3019,3023,519,_wd,6035,1976,991]⟩,⟨[_rbg,_rC,_rZ,_rs,_rb,_rg,_rq,_rE,_rd,_ri],[1,_wi,4,4,_wd,_wb,_wC,2973,_wk,_wa]⟩,⟨[_rbg,_ra,_rZ,_rD,_rb,_rg,_rB,_rE,_rd,_ri],[1,_wi,_wo,_wo,_wd,_wb,_wC,2973,_wk,_wa]⟩,⟨[_rbg,_ra,_rU,_rb,_rg,_rB,_rE,_rd,_ri],[1,_wi,_wo,_wd,_wb,_wC,2973,_wk,_wa]⟩,⟨[_rb0,_ra,_rk,_rZ,_rr,_rg,_rz,_rcj,_ro,_rc],[1,9659,_wa,2548,631,6081,2030,626,1557,472]⟩,⟨[_rb0,_ra,_rk,_rZ,_rr,_rg,_rz,_rbM,_rbN,_rc],[2,11533,_ws,7536,1567,5934,4060,3451,1557,_wc]⟩,⟨[_rb0,_ra,_rZ,_rr,_rz,_rO,_rV,_rp,_rn,_rc],[1,1078,8,1,2030,519,_wa,4005,523,991]⟩,⟨[_rb0,_rbi,_ra,_rZ,_rr,_rz,_rO,_rV,_rB,_rc],[1,4005,1078,8,1,2030,519,_wa,523,991]⟩,⟨[_rb0,_rca,_rdV,_ra,_rZ,_rA,_rr,_rg,_rz,_rbt,_rV],[1,2973,936,12488,8,468,1,8437,1562,472,_wa]⟩,⟨[_rb0,_rcv,(_t _v38 (_k 1)),_ra,_rZ,_rf,_rr,_rg,_rz,_rO,(_l (_s _v6 _v7) (_m 64 _v38)),_rc],[1,6046,160000,4560,8,3023,1,982,5053,519,_wa,991]⟩,⟨[_rb0,(_l (_k 1) _v38),_ra,_rZ,_rr,_rg,_rz,_rO,_rV,(_l (_m 64 _v38) (_s _v6 _v7)),_rc],[1,33472,4560,8,1,4005,2030,519,3023,523,991]⟩,⟨[_rb0,_rC,_rZ,_rr,_rg,_rz,_rO,_rV,_rB,_rc],[1,5083,8,1,4005,2030,519,_wa,523,991]⟩,⟨[_rb0,_ra,_rG,_rZ,_rr,_rz,_ry,_rM,_rx,_re,_rc],[6,13346,8122,_wG,1250,16178,8122,3451,_wK,3998,7503]⟩,⟨[_rb0,(_t _v35 (_k 5)),_ra,_rG,_rk,_rZ,_rr,_rg,_rz,_ry,_reB,_rc],[5,441728,16754,9069,_wr,32644,5643,7933,10150,9069,3451,7978]⟩,⟨[(_t _v32 (_k 11)),(_l (_k 5) _v35),(_l (_a (_s _v3 _v0) _v1) (_m 64 _v32)),(_l (_m 128 _v35) (_s (_a (_s _v3 _v0) _v1) (_k 64)))],[64,128,1,1]⟩,⟨[_rS,(_t _v9 (_k 171)),_rG,_rZ,_rA,_rr,_ry,_rQ,_re],[5,18,5,48,9,6,5,1,7]⟩,⟨[_rb0,_rdG,(_l (_k 171) _v9),_rdO,_ra,_rk,_rbJ,_rf,_rdH,_rdP,_rz,_rQ,_rp],[5,800320,26266,12486144,17890,_wr,_wr,13133,12505,24387,29229,2973,20766]⟩,⟨[_rb0,_rdQ,_ra,_rG,_rk,_rbJ,_rdR,_rz,_ry,_rM,_rp,_rc],[6,640000,13346,8122,_wK,_wK,1250,12180,8122,3451,3998,7503]⟩,⟨[_rb0,_rdG,(_l (_k 171) _v9),_rdO,_ra,_rk,_rbJ,_rf,_rdH,_rdP,_rz,_rb4,_rb5,_rP],[1,160064,15956,4323840,6551,_wa,_wa,7978,_wc,8445,_wb,2973,2973,9]⟩,⟨[_rb0,_rdQ,_ra,_rk,_rbJ,_rdR,_rg,_rz,_ry,_rM,_rbq,_rc],[6,640000,17344,_wK,_wK,1250,3998,12180,8122,3451,8122,7503]⟩,⟨[_rb0,_rdG,_rC,_rdO,_rk,_rbJ,_rdH,_rdP,_rz,_rM,_rQ,_rP],[6,960384,21468,9604096,_wK,_wK,15006,18758,7462,13133,941,6600]⟩,⟨[_rb0,_rC,_rdQ,_rG,_rk,_rbJ,_rdR,_rg,_rz,_ry,_rM,_rc],[6,17344,640000,8122,_wK,_wK,1250,3998,12180,8122,3451,7503]⟩,⟨[_rbs,_rH,_ra,_rf,_rb,_ru,_rl,_rj,_rx,_rc,_rh],[2,39996,25061,19998,19998,10,6407,11466,20000,2133,2270]⟩,⟨[_rbs,_rZ,_rs,_rb,_rg,_rl,_rd,_rx,_ro,_rc,_rh],[5,50020,50020,49995,18539,68544,49995,50000,44957,7864,5675]⟩]
private theorem _H26:FQ.allOkW 0 _L26=true:=by decide +kernel
private theorem _c26 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L26 i).rs:=FQ.applyCW e 0 _L26 _H26 i
private abbrev _L27:List FQ.C:=[⟨[_rbs,_rZ,_rD,_rb,_rg,_ru,_rd,_rx,_rn,_rW,_rh],[43,251719,251719,_wR,_wR,240043,_wR,430000,441848,20000,28805]⟩,⟨[_rbs,_ra,_r0,_rb,_rl,_rd,_rx,_rn,_rc,_rh],[4,10011,11466,39996,29993,39996,_wf,28550,_wb,4540]⟩,⟨[_rbs,_rH,_ra,_rf,_rb,_rq,_rj,_rx,_rn,_rc,_rh],[3,59994,59996,_wV,_wV,6397,29993,30000,15,1,3405]⟩,⟨[_rbs,_ra,_rb,_rq,_rp,_rd,_rx,_rn,_rc,_rh],[3,30003,_wV,6397,29993,_wV,30000,30012,1,3405]⟩,⟨[_rbs,_ra,_rb,_rg,_rq,_rB,_rd,_rx,_rc,_rh],[3,59996,_wV,29993,6397,30012,_wV,30000,1,3405]⟩,⟨[_rbs,_rZ,_rs,_rb,_rj,_rm,_re,_rn,_ro,_rW,_rh],[43,418324,418324,_wR,_wR,430000,_wR,441848,240043,20000,28805]⟩,⟨[_rbs,_rH,_rt,_rZ,_rf,_rD,_rb,_ru,_rj,_rm,_re,_rW],[1,15192,28805,1213,7596,1213,_wb,13621,38804,_wG,2403,1135]⟩,⟨[_rbs,_rH,_ra,_rf,_r0,_rb,_rj,_rm,_rn,_rc,_rh],[3,59994,59996,_wV,23603,_wV,29993,30000,6412,1,3405]⟩,⟨[_rbs,_rZ,_rs,_rb,_rg,_rd,_rm,_rn,_ro,_rW,_rh],[43,418324,418324,_wR,_wR,_wR,430000,441848,240043,20000,28805]⟩,⟨[_rbs,_rt,_rZ,_rD,_rb,_rg,_ru,_rd,_rm,_rn,_rW],[1,28805,1213,1213,_wb,38804,13621,_wb,_wG,7596,1135]⟩,⟨[_rbs,_ra,_r0,_rb,_ru,_rp,_rd,_rm,_rn,_rh],[1,10001,7867,_wb,1,_wb,_wb,_wG,12136,1135]⟩,⟨[_rbs,_ra,_r0,_rb,_rg,_rB,_rE,_rd,_rm,_rh],[1,20001,7867,_wb,_wb,12137,1,_wb,_wG,1135]⟩,⟨[_rbs,_rb6,_ra,_rk,_rbJ,_rf,_rb,_rl,_rj,_ri,_rc,_rh],[1,19998,12518,9995,9995,_wb,_wb,3206,5723,5,1069,1135]⟩,⟨[_rbs,_rZ,_rD,_rb,_ru,_rj,_ri,_re,_rn,_rW,_rh],[43,681719,681719,_wR,240043,_wR,430000,_wR,441848,20000,28805]⟩,⟨[_rbs,_rH,_ra,_rf,_rU,_rb,_rl,_rj,_ri,_rc,_rh],[1,19998,12518,_wb,9995,_wb,3206,5723,_wG,1069,1135]⟩,⟨[_rdM,_rt,_rZ,_rA,_rs,_rg,_rl,_rd,_ro],[2,1,1,1,1,1,1,1,1]⟩,⟨[_rbs,_rb6,_rk,_rbJ,_rf,_rb,_rl,_rd,_ri,_ro,_rc,_rh],[4,37078,18523,18523,18539,39996,40004,21457,21477,10011,_wb,4540]⟩,⟨[_rbs,_rZ,_rD,_rb,_rg,_ru,_rd,_ri,_rn,_rW,_rh],[43,681719,681719,_wR,_wR,240043,_wR,430000,441848,20000,28805]⟩,⟨[_rbs,_rU,_rb,_rl,_rd,_ri,_rn,_ro,_rc,_rh],[4,18523,39996,40004,39996,_wf,18539,10011,_wb,4540]⟩,⟨[_rbs,_rb6,_ra,_rk,_rbJ,_rf,_rb,_rq,_rj,_ri,_rc,_rh],[3,59994,59996,29985,29985,_wV,_wV,6412,29993,15,1,3405]⟩,⟨[_rbs,_rH,_ra,_rf,_rU,_rb,_rq,_rj,_ri,_rc,_rh],[3,59994,59996,_wV,29985,_wV,6412,29993,30000,1,3405]⟩,⟨[_rbs,_ra,_rb,_rq,_rp,_rd,_ri,_rn,_rc,_rh],[3,30003,_wV,36397,29993,_wV,30000,12,1,3405]⟩,⟨[_rbs,_ra,_rZ,_rs,_rb,_rq,_rp,_rd,_ri,_rc,_rh],[3,30003,12,12,_wV,36409,29993,_wV,30000,1,3405]⟩,⟨[_rbs,_ra,_rZ,_rs,_rb,_rq,_rl,_rd,_ri,_rc,_rh],[4,10011,16,16,39996,28550,29993,39996,_wf,_wb,4540]⟩,⟨[_rbs,_ra,_rZ,_rs,_rb,_rg,_r6,_rd,_ri,_rc,_rh],[3,59996,12,12,_wV,29993,36409,_wV,30000,1,3405]⟩,⟨[_rbs,_rZ,_rD,_rb,_rg,_rB,_rE,_rd,_ri,_rW,_rh],[31,536131,536131,309969,309969,536255,240043,309969,310000,20001,15184]⟩,⟨[_rbs,_ra,_rU,_rb,_rg,_rB,_rE,_rd,_ri,_rh],[1,20001,12133,_wb,_wb,12137,1,_wb,_wG,1135]⟩,⟨[_rcm,_rt,_rk,_rZ,_rr,_rg,_rcj,_rP,_ro,_rW,_rh],[1,2919,_wG,10048,2506,12918,_wc,2,6397,533,602]⟩,⟨[_rcm,_rk,_rZ,_rr,_rg,_rz,_rbM,_rbN,_rc,_rW,_rh],[118,1180000,1844104,378013,275186,236,803049,377423,226115,25067,108863]⟩,⟨[_rcm,_ra,_rZ,_rr,_rz,_rO,_rV,_rp,_rn,_rc,_rh],[3,3,24,3,6,6397,30000,29987,6409,1,3405]⟩,⟨[_rcm,_rbi,_ra,_rZ,_rr,_rz,_rO,_rV,_rB,_rc,_rh],[3,29987,3,24,3,6,6397,30000,6409,1,3405]⟩,⟨[_rcm,_rbx,_rbm,_rca,(_t _v38 (_k 1)),_ra,_rZ,_rf,_rr,_rz,_rO,(_l (_s _v6 _v7) (_m 64 _v38)),_rh],[1,2139,24272,1,640000,_wM,8,12136,1,12138,2132,_wG,1135]⟩]
private theorem _H27:FQ.allOkW 0 _L27=true:=by decide +kernel
private theorem _c27 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L27 i).rs:=FQ.applyCW e 0 _L27 _H27 i
private abbrev _L28:List FQ.C:=[⟨[_rcm,(_l (_k 1) _v38),_ra,_rZ,_rr,_rg,_rz,_rO,_rV,(_l (_m 64 _v38) (_s _v6 _v7)),_rc,_rh],[3,410176,23581,24,3,29987,6,6397,36409,6409,1,3405]⟩,⟨[_rcm,_rC,_rZ,_rr,_rg,_rz,_rO,_rV,_rB,_rc,_rh],[3,29990,24,3,29987,6,6397,30000,6409,1,3405]⟩,⟨[_rcm,_ra,_rG,_rZ,_rr,_rz,_ry,_rM,_rQ,_rx,_rc,_rh],[10,38654,61356,74800,9350,6706,61356,12656,3343,100000,10665,11350]⟩,⟨[_rcm,(_t _v35 (_k 5)),_ra,_rG,_rk,_rZ,_rr,_rg,_rz,_ry,_reB,_rc,_rh],[5,1742208,15029,36409,50000,132584,22823,1433,10,36409,13611,12138,5675]⟩,⟨[_rcm,_rdG,(_t _v9 (_k 171)),_rt,_rG,_rk,_rbJ,_rA,_rdH,_rg,_ry,_rM,_re,_rW],[2,1435264,84094,216573,_wb,20000,20000,42047,22426,87607,_wb,37241,42043,2270]⟩,⟨[_rcm,_rdG,(_l (_k 171) _v9),_rdO,_rt,_rk,_rbJ,_rf,_rdH,_rdP,_rg,_rQ,_rP,_rW],[5,3588160,103202,53493248,144025,50000,50000,51601,56065,104479,194020,13621,78853,5675]⟩,⟨[_rcm,_rdQ,_ra,_rG,_rk,_rbJ,_rdR,_ry,_rM,_rQ,_rP,_rc,_rh],[12,5744640,47726,72286,120000,120000,11220,72286,17199,3341,6706,12798,13620]⟩,⟨[_rbK,_rH,_ra,_rt,_rf,_rb,_rl,_rx,_rn,_ro,_rh],[1,19994,7870,2,9997,9997,2132,_wb,14,2135,1136]⟩,⟨[_rbK,_rt,_rb,_ru,_rl,_rd,_rx,_rn,_ro,_rh],[1,2,9997,7870,_wM,9997,_wb,2141,2135,1136]⟩,⟨[_rbK,_rH,_ra,_rt,_rf,_rb,_rq,_rx,_rn,_ro,_rh],[1,19994,_wM,2,9997,9997,2132,_wb,14,3,1136]⟩,⟨[_rbK,_ra,_rt,_rb,_ru,_rq,_rd,_rx,_rn,_rh],[1,_wM,2,9997,3,2135,9997,_wb,10008,1136]⟩,⟨[_rbK,_rt,_rZ,_rs,_rb,_rm,_re,_rn,_ro,_rW,_rh],[43,86,378289,378289,429871,_wR,429871,482141,120153,_wM,38846]⟩,⟨[_rbK,_rH,_rt,_rZ,_rf,_rD,_rb,_ru,_rj,_rm,_re,_rW],[1,15198,38848,1224,7599,1224,9997,13635,38846,_wb,2398,1136]⟩,⟨[_rbK,_rH,_ra,_rt,_rf,_r0,_rb,_ru,_rm,_rn,_rh],[1,19994,_wM,2,9997,7864,9997,3,_wb,2146,1136]⟩,⟨[_rbK,_rt,_rZ,_rs,_rb,_rd,_rm,_rn,_ro,_rW,_rh],[43,86,378289,378289,429871,429871,_wR,482141,120153,_wM,38846]⟩,⟨[_rbK,_rt,_rZ,_rD,_rb,_rg,_ru,_rd,_rm,_rn,_rW],[1,38848,1224,1224,9997,38846,13635,9997,_wb,7599,1136]⟩,⟨[_rbK,_ra,_rt,_r0,_rb,_ru,_rd,_rm,_rn,_rh],[1,_wM,2,7864,9997,3,9997,_wb,12143,1136]⟩,⟨[_rbK,_rb6,_ra,_rt,_rk,_rbJ,_rf,_rb,_rl,_ri,_ro,_rh],[1,19994,7856,2,9985,9985,9997,9997,2146,14,2149,1136]⟩,⟨[_rbK,_rt,_rZ,_rD,_rb,_ru,_ri,_re,_rn,_rW,_rh],[43,86,601778,601778,429871,120153,_wR,429871,482141,_wM,38846]⟩,⟨[_rbK,_rH,_ra,_rt,_rf,_rU,_rb,_rl,_ri,_ro,_rh],[1,19994,7856,2,9997,9985,9997,2146,_wb,2149,1136]⟩,⟨[_rbK,_rb6,_rt,_rk,_rbJ,_rf,_rb,_rl,_rd,_ri,_ro,_rh],[1,4282,2,2129,2129,2141,9997,_wM,7856,7870,10005,1136]⟩,⟨[_rbK,_rt,_rZ,_rD,_rb,_ru,_rd,_ri,_rn,_rW,_rh],[43,86,601778,601778,429871,120153,429871,_wR,482141,_wM,38846]⟩,⟨[_rbK,_rt,_rU,_rb,_rl,_rd,_ri,_rn,_ro,_rh],[1,2,2129,9997,_wM,9997,_wb,2141,10005,1136]⟩,⟨[_rbK,_rb6,_ra,_rt,_rk,_rbJ,_rf,_rb,_rq,_ri,_ro,_rh],[1,19994,_wM,2,9985,9985,9997,9997,2146,14,3,1136]⟩,⟨[_rbK,_rH,_ra,_rt,_rf,_rU,_rb,_rq,_ri,_ro,_rh],[1,19994,_wM,2,9997,9985,9997,2146,_wb,3,1136]⟩,⟨[_rbK,_ra,_rt,_rb,_ru,_rq,_rd,_ri,_rn,_rh],[1,_wM,2,9997,3,12134,9997,_wb,9,1136]⟩,⟨[_rc1,_rt,_rk,_rZ,_rr,_rg,_rcj,_rP,_ro,_rW,_rh],[4,51676,39996,40540,10067,51668,10011,12,25596,2132,2412]⟩,⟨[_rc1,_ra,_rt,_rk,_rZ,_rr,_rbM,_rbN,_rP,_rc,_rh],[2,13605,8544,19998,31418,6427,13623,6399,6,2135,2272]⟩,⟨[_rc1,_ra,_rt,_rZ,_rr,_rO,_rV,_rP,_rn,_ro,_rh],[1,3,2,16,2,2132,_wb,3,2144,3,1136]⟩,⟨[_rc1,_ra,_rt,_rG,_rZ,_rr,_ry,_rQ,_rx,_rP,_rc,_rh],[6,18110,25632,41902,45264,5658,41902,4541,59994,9100,6405,6816]⟩,⟨[_rc1,(_t _v35 (_k 5)),_ra,_rt,_rG,_rk,_rZ,_rr,_ry,_reB,_rP,_rc,_rh],[5,1743744,13578,48606,36432,49995,133037,22879,36432,13623,15,12149,5680]⟩,⟨[_rc1,_rdG,_rdO,_rt,_rk,_rbJ,_rdH,_rdP,_rg,_rM,_rQ,_rP,_rW],[1,718272,7178752,73268,_wb,_wb,11223,14021,38846,8605,1006,2015,1136]⟩]
private theorem _H28:FQ.allOkW 0 _L28=true:=by decide +kernel
private theorem _c28 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L28 i).rs:=FQ.applyCW e 0 _L28 _H28 i
private abbrev _L29:List FQ.C:=[⟨[_rc1,_rdQ,_ra,_rt,_rG,_rk,_rbJ,_rdR,_ry,_rQ,_rP,_rc,_rh],[6,2896896,18110,25632,41902,59994,59994,5658,41902,4541,9100,6405,6816]⟩,⟨[_rbn,_ra,_rI,_rs,_rb,_rl,_rx,_re,_ro,_rc,_rh],[1,2880,4483,4483,4469,7122,_wA,4574,2064,1687,909]⟩,⟨[_rbn,_rI,_rD,_rb,_ru,_rj,_rx,_re,_rn,_rW,_rh],[43,175065,175065,192167,201129,290164,192253,196682,166705,16750,22337]⟩,⟨[_rbn,_rH,_ra,_rf,_rU,_rb,_rl,_rj,_rx,_rc,_rh],[1,9148,13729,4574,91,4469,1293,5020,_wA,432,909]⟩,⟨[_rbn,_ra,_rI,_rs,_rb,_rl,_rd,_rx,_ro,_rc,_rh],[1,2880,4483,4483,4469,7122,4574,_wA,2064,1687,909]⟩,⟨[_rbn,_rI,_rD,_rb,_rg,_ru,_rd,_rx,_rn,_rW,_rh],[43,175065,175065,192167,290164,201129,196682,192253,166705,16750,22337]⟩,⟨[_rbn,_ra,_r0,_rb,_rl,_rd,_rx,_rn,_rc,_rh],[1,4944,2419,4469,5058,4574,_wA,2064,1687,909]⟩,⟨[_rbn,_ra,_rI,_rs,_rb,_rl,_rm,_re,_ro,_rc,_rh],[1,2880,8954,8954,4469,7122,_wA,4574,2064,1687,909]⟩,⟨[_rbn,_rH,_rt,_rI,_rf,_rD,_rb,_ru,_rj,_rm,_re,_rW],[1,3598,22337,3756,1799,3756,4469,10911,29085,_wA,2775,909]⟩,⟨[_rbn,_rH,_ra,_rf,_r0,_rb,_rl,_rj,_rm,_rc,_rh],[1,9148,13729,4574,4380,4469,1293,5020,_wA,432,909]⟩,⟨[_rbn,_ra,_rI,_rs,_rb,_rl,_rd,_rm,_ro,_rc,_rh],[1,2880,8954,8954,4469,7122,4574,_wA,2064,1687,909]⟩,⟨[_rbn,_rt,_rI,_rD,_rb,_rg,_ru,_rd,_rm,_rn,_rW],[1,22337,3756,3756,4469,29085,10911,4574,_wA,1799,909]⟩,⟨[_rbn,_ra,_r0,_rb,_ru,_rl,_rd,_rm,_rc,_rh],[1,2880,6890,4469,2064,7122,4574,_wA,1687,909]⟩,⟨[_rbn,_rbo,_ra,_rk,_rcF,_rf,_rb,_rl,_rj,_re,_rc,_rh],[2,17932,26821,8942,8942,8966,8938,2859,9676,182,955,1818]⟩,⟨[_rbn,_rI,_rD,_rb,_ru,_rj,_ri,_re,_rn,_rW,_rh],[43,367318,367318,192167,201129,290164,192253,196682,166705,16750,22337]⟩,⟨[_rbn,_rH,_ra,_rf,_rU,_rb,_rl,_rj,_ri,_rc,_rh],[1,9148,13729,4574,4562,4469,1293,5020,_wA,432,909]⟩,⟨[_rbn,_ra,_rb,_ru,_rl,_rd,_ri,_ro,_rc,_rh],[1,2880,4469,12,7122,4574,_wA,2052,1687,909]⟩,⟨[_rbn,_rH,_ra,_rf,_rb,_rj,_rm,_rx,_rn,_rc,_rh],[1,9148,16746,4574,4469,6744,953,3518,862,1,909]⟩,⟨[_rbn,_rI,_rs,_rb,_rq,_rj,_rm,_re,_rc,_rW,_rh],[59,528286,528286,263671,320724,129960,263789,269866,67043,16746,36885]⟩,⟨[_rbn,_rH,_ra,_rf,_r0,_rb,_rj,_rm,_rn,_rc,_rh],[1,9148,16746,4574,3518,4469,6744,_wA,862,1,909]⟩,⟨[_rbn,_ra,_rb,_rp,_rd,_rm,_rx,_rn,_rc,_rh],[1,_wM,4469,6744,4574,953,3518,5436,1,909]⟩,⟨[_rbn,_ra,_rb,_rg,_rB,_rE,_rd,_rm,_rx,_rh],[1,16753,4469,6748,5438,3,4574,955,3516,909]⟩,⟨[_rbn,_rI,_rs,_rb,_rg,_rq,_rd,_rm,_rc,_rW,_rh],[59,528286,528286,263671,129960,320724,269866,263789,67043,16746,36885]⟩,⟨[_rbn,_ra,_r0,_rb,_ru,_rp,_rd,_rm,_rn,_rh],[1,_wM,3516,4469,3,6748,4574,_wA,5435,909]⟩,⟨[_rbn,_ra,_r0,_rb,_rg,_rB,_rE,_rd,_rm,_rh],[1,16753,3516,4469,6748,5438,3,4574,_wA,909]⟩,⟨[_rbn,_ra,_rI,_rs,_rb,_rq,_rj,_rx,_re,_rc,_rh],[1,16746,4483,4483,4469,5436,6744,_wA,4574,1,909]⟩,⟨[_rbn,_rH,_ra,_rf,_rU,_rb,_rq,_rj,_rx,_rc,_rh],[1,9148,16746,4574,91,4469,862,6744,_wA,1,909]⟩,⟨[_rbn,_rbo,_ra,_rk,_rcF,_rf,_rb,_rq,_rj,_re,_rc,_rh],[1,8966,16746,_wA,_wA,4483,4469,953,6744,91,1,909]⟩,⟨[_rbn,_rH,_ra,_rf,_rU,_rb,_rq,_rj,_ri,_rc,_rh],[1,9148,16746,4574,4562,4469,862,6744,_wA,1,909]⟩,⟨[_rbn,_ra,_rb,_rq,_rp,_rd,_ri,_rn,_rc,_rh],[1,_wM,4469,5424,6744,4574,_wA,12,1,909]⟩,⟨[_rbn,_ra,_rb,_rg,_rq,_rB,_rd,_rx,_rc,_rh],[1,16746,4469,6744,953,4483,4574,_wA,1,909]⟩,⟨[_rbn,_ra,_rI,_rs,_rb,_rq,_rp,_rd,_ri,_rc,_rh],[1,_wM,12,12,4469,5436,6744,4574,_wA,1,909]⟩]
private theorem _H29:FQ.allOkW 0 _L29=true:=by decide +kernel
private theorem _c29 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L29 i).rs:=FQ.applyCW e 0 _L29 _H29 i
private abbrev _L30:List FQ.C:=[⟨[_rbn,_ra,_rI,_rs,_rb,_rl,_rd,_ri,_ro,_rc,_rh],[1,2880,12,12,4469,7122,4574,_wA,2064,1687,909]⟩,⟨[_rbn,_rbi,_ra,_rI,_rs,_rb,_rE,_r6,_rd,_ri,_rh],[1,6748,10005,12,12,4469,3,5438,4574,_wA,909]⟩,⟨[_rbn,_rcX,_ra,_rk,_rcF,_rf,_rb,_rg,_r6,_rd,_rc,_rh],[1,8966,16746,_wA,_wA,4483,4469,6744,953,91,1,909]⟩,⟨[_rbn,_rI,_rD,_rb,_rg,_rB,_rE,_rd,_ri,_rW,_rh],[31,302230,302230,138539,209188,302602,201129,141794,138601,16753,11426]⟩,⟨[_rbn,_ra,_rU,_rb,_rg,_rB,_rE,_rd,_ri,_rh],[1,16753,5426,4469,6748,5438,3,4574,_wA,909]⟩,⟨[_rb7,_rk,_rI,_rr,_rg,_rz,_rcj,_ro,_rc,_rW,_rh],[236,1055156,1087252,267801,242232,1280536,264497,674724,17440,60528,153996]⟩,⟨[_rb7,_ra,_rk,_rI,_rr,_rz,_rbM,_rbN,_rP,_rc,_rh],[2,17145,8942,14154,2887,9676,6107,2859,1176,955,1818]⟩,⟨[_rb7,_ra,_rI,_rr,_rz,_rO,_rV,_rp,_rn,_rc,_rh],[1,5531,16,2,5426,953,_wA,1318,965,1,909]⟩,⟨[_rb7,_ra,_rI,_rr,_rz,_rO,_rV,_rB,_re,_rc,_rh],[1,5531,16,2,6744,953,_wA,965,1318,1,909]⟩,⟨[_rb7,_ra,_rG,_rI,_rr,_rz,_ry,_rM,_rx,_rP,_rc,_rh],[6,45328,14684,20432,2554,4600,14684,6107,26826,27956,2865,5454]⟩,⟨[_rb7,(_t _v42 (_k 5)),_ra,_rG,_rk,_rI,_rr,_rz,_ry,(_l (_s (_a (_s _v3 _v0) _v1) (_k 16)) (_m 32 _v42)),_rP,_rc,_rh],[5,195424,33702,16308,22355,59813,10271,11976,16308,6107,15154,5441,4545]⟩,⟨[(_t _v33 (_k 11)),(_l (_k 5) _v42),_rep,(_l (_m 32 _v42) (_s (_a (_s _v3 _v0) _v1) (_k 16)))],[16,32,1,1]⟩,⟨[_rb7,(_t _v33 (_k 11)),_rC,_rG,_rk,_rI,_rep,_rr,_rz,_ry,_rP,_rc,_rh],[5,97712,33702,16308,22355,59813,6107,10271,11976,16308,15154,5441,4545]⟩,⟨[_rb7,(_l (_k 11) _v33),(_t _v9 (_k 43)),_rt,_rG,_rk,_rI,_rA,_req,_rr,_ry,_rM,_re,_rh],[1,15280,49148,33272,_wM,_wA,119809,24574,955,15535,_wM,10005,19148,909]⟩,⟨[(_l (_k 11) _v33),_rdS,_rS,(_t _v3 (_k 91)),_rc2,_rf,_req,_rc3,_rQ,_rP],[80,2,5,5,512,1,5,4,1,3]⟩,⟨[_rb7,_rS,(_t _v3 (_k 91)),_rc4,_rt,_rG,_rk,_rcF,_rc5,_ry,_rP,_rc,_rh],[1,588,6107,575616,7376,4483,_wA,_wA,4497,4483,5426,3531,909]⟩,⟨[_rb7,_rdS,_rS,(_l (_k 91) _v3),(_t _v33 (_k 12)),_rc2,_rk,_rcF,_rf,_rep,_rc3,_rz,_rP,_rW],[1,3598,18174,10911,42944,572032,_wA,_wA,1799,2684,4469,6748,477,909]⟩,⟨[_rb7,(_t _v33 (_k 12)),_rc4,_ra,_rG,_rk,_rcF,_rep,_rc5,_rz,_ry,_rP,_rc,_rh],[5,97712,1314688,33702,16308,22355,22355,6107,10271,11976,16308,15154,5441,4545]⟩,⟨[_rb7,_rS,(_l (_k 12) _v33),_rc2,_rt,_rk,_rcF,_req,_rc3,_rM,_rQ,_rP,_rW],[3,87255,394896,4048768,19568,13413,13413,24681,31631,9953,4556,25390,2727]⟩,⟨[_rb7,_rc4,_ra,_rG,_rk,_rcF,_rc5,_rz,_ry,_rM,_rP,_rc,_rh],[6,326912,45328,14684,26826,26826,2554,4600,14684,6107,27956,2865,5454]⟩,⟨[_rb7,(_l (_k 11) _v33),_rdS,_rC,_rc2,_rk,_rcF,_rf,_req,_rc3,_rz,_rQ,_rP,_rh],[5,76400,54356,50010,2861696,22355,22355,27178,4775,22357,33740,3,20574,4545]⟩,⟨[_rb7,_rC,_rc4,_rG,_rk,_rcF,_rc5,_rz,_ry,_rM,_rP,_rc,_rh],[6,45328,326912,14684,26826,26826,2554,4600,14684,6107,27956,2865,5454]⟩,⟨[_rbp,_ra,_rF,_rs,_rb,_rl,_rP,_rx,_ro,_rc,_rh],[1,759957,160525,160525,_wS,240045,2700,_wO,108027,44007,_wL]⟩,⟨[_rbp,_rF,_rD,_rb,_rg,_ru,_rP,_rx,_rn,_rW,_rh],[43,10935428,10935428,6901930,7569204,14112489,116100,6902059,3725514,1176030,257332]⟩,⟨[_rbp,_ra,_r0,_rb,_rl,_rP,_rx,_rn,_rc,_rh],[1,867984,52498,_wS,132018,2700,_wO,108027,44007,_wL]⟩,⟨[_rbp,_ra,_rF,_rs,_rb,_rl,_rm,_rP,_ro,_rc,_rh],[1,759957,321038,321038,_wS,240045,_wO,2700,108027,44007,_wL]⟩,⟨[_rbp,_rS,_rF,_rD,_rb,_ru,_rp,_rm,_rP,_rn,_rW],[1,433360,141675,141675,_wS,400011,176028,_wO,2700,62702,_wL]⟩,⟨[_rbp,_rC,_rk,_rbc,_rb,_ru,_rp,_rm,_rP,_rn,_rh],[1,1000002,124997,124997,_wS,3,176028,35516,2700,196038,_wL]⟩,⟨[_rbp,_ra,_rF,_rD,_rb,_rg,_rB,_rE,_rm,_rP,_rW],[1,142679,141675,141675,_wS,176028,462713,400011,_wO,2700,_wL]⟩,⟨[_rbp,_ra,_r0,_rb,_rl,_rm,_rP,_rn,_rc,_rh],[1,867984,213011,_wS,132018,_wO,2700,108027,44007,_wL]⟩,⟨[_rbp,_ra,_rb,_ru,_rl,_ri,_rP,_ro,_rc,_rh],[1,759957,_wS,12,240045,_wO,2700,108015,44007,_wL]⟩,⟨[_rbp,_ra,_rb,_rp,_rm,_rP,_rx,_rn,_rc,_rh],[1,1000002,_wS,176024,35514,2700,124999,196039,1,_wL]⟩]
private theorem _H30:FQ.allOkW 0 _L30=true:=by decide +kernel
private theorem _c30 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L30 i).rs:=FQ.applyCW e 0 _L30 _H30 i
private abbrev _L31:List FQ.C:=[⟨[_rbp,_ra,_rb,_rg,_rB,_rE,_rm,_rP,_rx,_rh],[1,1176033,_wS,176028,196041,3,35516,2700,124997,_wL]⟩,⟨[_rbp,_ra,_rF,_rs,_rb,_rq,_rm,_rP,_rc,_rW,_rh],[2,1053875,642076,642076,321020,392078,321026,5400,88014,22003,44665]⟩,⟨[_rbp,_ra,_r0,_rb,_rp,_rm,_rP,_rn,_rc,_rh],[1,1000002,124999,_wS,176024,_wO,2700,196039,1,_wL]⟩,⟨[_rbp,_ra,_r0,_rb,_rg,_rB,_rE,_rm,_rP,_rh],[1,1176033,124997,_wS,176028,196041,3,_wO,2700,_wL]⟩,⟨[_rbp,_ra,_rb,_rq,_rp,_ri,_rP,_rn,_rc,_rh],[1,1000002,_wS,196027,176024,_wO,2700,12,1,_wL]⟩,⟨[_rbp,_ra,_rb,_rg,_rq,_rB,_rP,_rx,_rc,_rh],[1,1176026,_wS,176024,35514,160525,2700,_wO,1,_wL]⟩,⟨[_rbp,_ra,_rF,_rs,_rb,_rq,_rp,_ri,_rP,_rc,_rh],[1,1000002,12,12,_wS,196039,176024,_wO,2700,1,_wL]⟩,⟨[_rbp,_ra,_rF,_rs,_rb,_rq,_rl,_ri,_rP,_rc,_rh],[1,867984,12,12,_wS,108027,132018,_wO,2700,44007,_wL]⟩,⟨[_rbp,_ra,_rF,_rs,_rb,_rg,_r6,_ri,_rP,_rc,_rh],[1,1176026,12,12,_wS,176024,196039,_wO,2700,1,_wL]⟩,⟨[_rbp,_ra,_rF,_rD,_rb,_rg,_rB,_rE,_ri,_rP,_rW],[1,142679,462701,462701,_wS,176028,462713,400011,_wO,2700,_wL]⟩,⟨[_rbp,_ra,_rU,_rb,_rg,_rB,_rE,_ri,_rP,_rh],[1,1176033,196029,_wS,176028,196041,3,_wO,2700,_wL]⟩,⟨[_rbp,_ra,_rk,_rF,_rr,_rg,_rz,_rcj,_ro,_rW,_rh],[4,3166261,642052,642628,160585,693312,10800,160525,426168,35513,97823]⟩,⟨[_rbp,_ra,_rk,_rF,_rr,_rg,_rz,_rbM,_rbN,_rc,_rh],[1,1049027,_wO,265775,53286,102296,2700,107254,53271,17758,_wL]⟩,⟨[_rbp,_ra,_rF,_rr,_rz,_rO,_rV,_rp,_rn,_rc,_rh],[1,839489,24,3,2700,35514,_wO,173324,35526,1,_wL]⟩,⟨[_rbp,_rbi,_ra,_rF,_rr,_rz,_rO,_rV,_rB,_rc,_rh],[1,173324,839489,24,3,2700,35514,_wO,35526,1,_wL]⟩,⟨[_rbx,_rbm,_rdb,_rf,_rg,_rz,_rO,_rc],[8,2,3,1,3,1,1,1]⟩,⟨[_rbp,_rbx,_rbm,_rca,_rcZ,_ra,_rF,_rf,_rr,_rz,_rO,_rcH,_rh],[1,22710,392076,3,1284104,1000005,24,196038,3,198738,35513,_wO,_wL]⟩,⟨[_rbp,_rcR,_ra,_rF,_rr,_rg,_rz,_rO,_rV,_rcB,_rc,_rh],[1,284208,977287,24,3,173324,2700,35514,196039,35526,1,_wL]⟩,⟨[_rbp,_ra,_rG,_rF,_rr,_ry,_rM,_rQ,_rx,_rP,_rc,_rh],[9,8141803,858215,1262496,157812,858215,236241,28507,1444617,81314,159822,300006]⟩,⟨[_rbp,(_t _v20 (_k 11)),_ra,_rG,_rk,_rF,_ren,_rr,_rg,_rz,_ry,_rc,_rh],[5,1716064,4494357,588117,802565,2186907,214508,373684,82464,13500,588117,196044,166670]⟩,⟨[_rbp,_rbX,_rbl,_rc0,_rbB,_ra,_rk,_rbc,_rf,_rbI,_rbC,_rQ,_rp,_rh],[5,1420640,993699,1960386,51363968,5000010,802565,802565,980193,177580,802562,3,880140,166670]⟩,⟨[_rbp,_rbX,_rcE,_rk,_rF,_rA,_rbI,_rr,_ry,_rM,_rQ,_rbq,_re,_rh],[5,1420640,16567734,802565,42185259,8283867,177580,5373478,5000010,220035,955998,5000010,6358371,166670]⟩,⟨[_rbp,_rbX,_rcs,_rbB,_ra,_rk,_rbc,_rf,_rbI,_rbC,_rz,_rQ,_rP,_rh],[5,1420640,1960386,51363968,5000010,802565,802565,980193,177580,802562,880140,3,113559,166670]⟩,⟨[_rbp,_rbR,_ra,_rG,_rk,_rbc,_rbS,_ry,_rM,_rQ,_rP,_rc,_rh],[9,10099968,8141803,858215,1444617,1444617,157812,858215,236241,28507,81314,159822,300006]⟩,⟨[_rbp,_rC,_rt,_rG,_rk,_rbc,_rr,_ry,_rM,_rP,_rc,_rh],[3,2732939,114028,267067,481539,60707,52604,267067,107254,8100,53274,100002]⟩,⟨[_r5,_rH,_ra,_rf,_rb,_rl,_rj,_rx,_rn,_rc,_rh],[1,4916,7473,2458,4397,1321,2574,4400,1954,1702,1000]⟩,⟨[_r5,_rL,_rs,_rb,_rl,_rj,_rm,_re,_ro,_rc,_rh],[5,44060,44060,21985,31726,626,22000,12290,15938,11571,_ws]⟩,⟨[_rt,_rL,_rD,_ru,_rj,(_l _v3 (_k 2))],[1,1,1,1,1,1]⟩,⟨[_rcg,_rcn],[1,1]⟩,⟨[_r5,_ra,_rk,_r8,_rb,_ru,_rj,_rB,_rm,_re,_rh],[1,15602,996,996,4397,3785,9382,4031,3404,2458,1000]⟩,⟨[_r5,_rL,_rD,_rb,_rj,_rE,_rm,_rcn,_re,_rW,_rh],[31,124220,124220,136307,290842,349979,136400,397392,76198,19387,11613]⟩,⟨[_r5,_ra,_rk,_r8,_rb,_ru,_rj,_rcq,_rm,_re,_rh],[1,11571,996,996,4397,7816,9382,4031,3404,2458,1000]⟩]
private theorem _H31:FQ.allOkW 0 _L31=true:=by decide +kernel
private theorem _c31 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L31 i).rs:=FQ.applyCW e 0 _L31 _H31 i
private abbrev _L32:List FQ.C:=[⟨[_rt,_rL,_rD,_ru,_rj,_rch],[1,1,1,1,1,1]⟩,⟨[_rl,_rcI],[1,1]⟩,⟨[_rt,_ru,_rj,_rcg,_rcG],[1,1,1,1,1]⟩,⟨[_rE,_rcG],[1,1]⟩,⟨[_rt,_rj,_rC],[1,1,1]⟩,⟨[_ra,_rj,_rbx],[1,1,1]⟩,⟨[_r5,_rH,_ra,_rk,_r8,_rf,_rb,_ru,_rj,_rm,_rb8,_rn],[1,4916,15602,996,996,2458,4397,3785,9382,3404,1000,1573]⟩,⟨[_r5,_rH,_ra,_rf,_r0,_rb,_rl,_rm,_rn,_rc,_rh],[2,9832,5937,4916,11374,8794,6503,8800,1334,4691,2000]⟩,⟨[_r5,_rH,_ra,_rf,_rb,_rq,_rj,_rx,_rn,_rc,_rh],[3,14748,31666,7374,13191,2642,13006,_wP,5862,3785,3000]⟩,⟨[_r5,_ra,_rL,_rs,_rb,_rq,_rj,_rm,_re,_rc,_rh],[3,31666,26436,26436,13191,15878,13006,_wP,7374,3785,3000]⟩,⟨[_r5,_rH,_rt,_rL,_rf,_rD,_rb,_rj,_rm,_rcI,_rn,_rW],[1,4916,11613,7004,2458,7004,4397,20995,4400,15785,13358,1000]⟩,⟨[_r5,_rH,_ra,_rf,_r0,_rb,_rj,_rm,_rn,_rc,_rh],[3,14748,31666,7374,10558,13191,13006,_wP,8504,3785,3000]⟩,⟨[_r5,_ra,_rb,_rp,_rd,_rm,_rx,_rn,_rc,_rh],[3,18660,13191,13006,7374,2642,10558,15878,3785,3000]⟩,⟨[_r5,_ra,_rb,_rg,_rB,_rE,_rd,_rm,_rx,_rh],[1,19387,4397,9382,7816,3785,2458,3404,996,1000]⟩,⟨[_r5,_ra,_rL,_rs,_rb,_rg,_rd,_rm,_rn,_rc,_rh],[3,31666,10558,10558,13191,13006,7374,_wP,15878,3785,3000]⟩,⟨[_r5,_rL,_rD,_rb,_rg,_ru,_rd,_rm,(_l _v3 (_k 2)),_rn,_rh],[1,14606,14606,4397,9382,19387,2458,4400,15602,4031,1000]⟩,⟨[_r5,_ra,_rk,_r8,_rb,_ru,_rp,_rd,_rm,_rcn,_rh],[1,6220,996,996,4397,3785,9382,2458,3404,4031,1000]⟩,⟨[_r5,_rL,_rD,_rb,_rp,_rd,_rm,_rcI,_rn,_rW,_rh],[31,49164,49164,136307,290842,76198,136400,237395,322336,10005,20995]⟩,⟨[_r5,_ra,_rk,_r8,_rb,_ru,_rp,_rd,_rm,_rcG,_rh],[1,2189,996,996,4397,7816,9382,2458,3404,4031,1000]⟩,⟨[_r5,_rk,_r8,_rb,_ru,_rp,_rd,_rm,_rC,_rn,_rh],[1,996,996,4397,3785,9382,2458,3404,6220,4031,1000]⟩,⟨[_rp,_rbx],[1,1]⟩,⟨[_r5,_ra,_rk,_r8,_rb,_ru,_rp,_rd,_rm,_rb8,_rn],[1,6220,996,996,4397,3785,9382,2458,3404,1000,4031]⟩,⟨[_r5,_rL,_rD,_rb,_rg,_rB,_rE,_rd,_rm,_rW,_rh],[31,124220,124220,136307,290842,397392,349979,76198,136400,19387,11613]⟩,⟨[_r5,_ra,_r0,_rb,_ru,_rp,_rd,_rm,_rn,_rh],[1,6220,996,4397,3785,9382,2458,4400,4031,1000]⟩,⟨[_r5,_ra,_r0,_rb,_rg,_rB,_rE,_rd,_rm,_rh],[1,19387,996,4397,9382,7816,3785,2458,4400,1000]⟩,⟨[_r5,_rH,_ra,_rf,_rb,_ru,_rl,_ri,_rx,_rc,_rh],[2,9832,4603,4916,8794,1334,7837,2574,6226,4691,2000]⟩,⟨[_r5,_rcv,_ra,_rk,_r8,_rf,_rb,_rl,_ri,_ro,_rc,_rh],[2,9832,4603,4892,4892,4916,8794,7837,3908,1334,4691,2000]⟩,⟨[_r5,_rH,_ra,_rL,_rf,_rD,_rb,_ru,_rj,_ri,_rn,_rh],[1,4916,15602,7804,2458,7804,4397,3785,9382,4400,1573,1000]⟩,⟨[_r5,_rH,_ra,_rf,_rU,_rb,_rl,_ri,_ro,_rc,_rh],[2,9832,4603,4916,4892,8794,7837,8800,1334,4691,2000]⟩,⟨[_r5,_ra,_rb,_rl,_rd,_ri,_rx,_rn,_rc,_rh],[2,5937,8794,6503,4916,2574,6226,6250,4691,2000]⟩,⟨[_r5,_rS,_rL,_rs,_rb,_rl,_rd,_ri,_ro,_rc,_rh],[2,313,24,24,8794,12753,4916,8800,6250,4691,2000]⟩,⟨[_r5,_rC,_rL,_rs,_rb,_rg,_rl,_rd,_ri,_ro,_rh],[1,11571,12,12,4397,9382,4031,2458,4400,7816,1000]⟩]
private theorem _H32:FQ.allOkW 0 _L32=true:=by decide +kernel
private theorem _c32 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L32 i).rs:=FQ.applyCW e 0 _L32 _H32 i
private abbrev _L33:List FQ.C:=[⟨[_r5,_ra,_rL,_rD,_rb,_rg,_ru,_rl,_rd,_ri,_rh],[1,11571,7804,7804,4397,9382,7816,4031,2458,4400,1000]⟩,⟨[_r5,_rU,_rb,_rl,_rd,_ri,_rn,_ro,_rc,_rh],[2,289,8794,12440,4916,8800,313,5937,4691,2000]⟩,⟨[_r5,_rcv,_ra,_rk,_r8,_rf,_rb,_rq,_rj,_ri,_rc,_rh],[3,14748,31666,7338,7338,7374,13191,8504,13006,5862,3785,3000]⟩,⟨[_r5,_rH,_ra,_rf,_rU,_rb,_rq,_rj,_ri,_rc,_rh],[3,14748,31666,7374,7338,13191,8504,13006,_wP,3785,3000]⟩,⟨[_r5,_ra,_rb,_rq,_rp,_rd,_ri,_rn,_rc,_rh],[3,18660,13191,15842,13006,7374,_wP,36,3785,3000]⟩,⟨[_r5,_ra,_rb,_rg,_rq,_rB,_rd,_rx,_rc,_rh],[3,31666,13191,13006,2642,13236,7374,_wP,3785,3000]⟩,⟨[_r5,_ra,_rL,_rs,_rb,_rq,_rp,_rd,_ri,_rc,_rh],[3,18660,36,36,13191,15878,13006,7374,_wP,3785,3000]⟩,⟨[_r5,_ra,_rL,_rs,_rb,_rq,_rl,_rd,_ri,_rc,_rh],[2,5937,24,24,8794,6250,6503,4916,8800,4691,2000]⟩,⟨[_r5,_ra,_rL,_rs,_rb,_rg,_r6,_rd,_ri,_rc,_rh],[3,31666,36,36,13191,13006,15878,7374,_wP,3785,3000]⟩,⟨[_r5,_ra,_rL,_rD,_rb,_rg,_rB,_rE,_rd,_ri,_rh],[1,19387,7804,7804,4397,9382,7816,3785,2458,4400,1000]⟩,⟨[_r5,_ra,_rU,_rb,_rg,_rB,_rE,_rd,_ri,_rh],[1,19387,7804,4397,9382,7816,3785,2458,4400,1000]⟩,⟨[_r5,_ra,_rk,_rL,_rr,_rz,_rbM,_rbN,_re,_rc,_rh],[1,4899,4400,6288,1336,2574,3091,1321,5032,1702,1000]⟩,⟨[_r5,_rk,_rL,_rr,_rg,_rc9,_re,_ro,_rc,_rW,_rh],[59,259600,1829944,261193,308966,260308,145022,155878,61143,9666,49334]⟩,⟨[_r5,_r3,_ra,_rL,_rr,_rO,_rV,_rp,_rn,_rc,_rh],[3,7374,5460,72,9,2642,_wP,13006,2678,3785,3000]⟩,⟨[_r5,_rR,_ra,_rL,_rr,_rbt,_rV,_rp,_re,_rc,_rh],[1,2678,4498,24,3,12,4400,7906,2458,369,1000]⟩,⟨[_r5,_rH,_rC,_rL,_rf,_rr,_rO,_rV,_rp,_re,_rc,_rh],[3,5356,5460,72,2678,9,2642,_wP,13006,4696,3785,3000]⟩,⟨[_r5,_rbm,_rbi,_ra,_rL,_rf,_rr,_rO,_rV,_re,_rc,_rh],[3,5356,13006,5460,72,2678,9,2642,_wP,4696,3785,3000]⟩,⟨[_r5,_rbm,_rca,_rdJ,_ra,_rL,_rf,_rr,_rg,_rz,_rbt,_rcL,_rh],[1,8062,3785,17600,17814,24,4031,3,7809,1573,381,4400,1000]⟩,⟨[_r5,_rcv,(_t _v25 (_k 2)),_ra,_rL,_rf,_rr,_rg,_rz,_rO,_rcL,_rc,_rh],[3,31756,52800,23162,72,15878,9,4502,8504,2642,_wP,3785,3000]⟩,⟨[_r5,(_l (_k 2) _v25),_ra,_rL,_rr,_rg,_rO,_rV,_rda,_re,_rc,_rh],[3,10712,15788,72,9,13006,2642,15878,2678,7374,3785,3000]⟩,⟨[_r5,_rC,_rL,_rr,_rg,_rO,_rV,_rB,_re,_rc,_rh],[3,18466,72,9,13006,2642,_wP,2678,7374,3785,3000]⟩,⟨[_r5,_ra,_rG,_rL,_rr,_ry,_rM,_rQ,_rx,_re,_rc,_rh],[18,64994,46966,44016,5502,46966,11583,2321,79200,39602,30636,18000]⟩,⟨[_r5,_rb1,_r3,_ra,_rG,_rk,_rL,_rr,_rz,_ry,_rb2,_rc,_rh],[5,49456,12796,15222,15878,22000,56168,9771,506,15878,6182,11601,_ws]⟩,⟨[_r5,_rbl,_rdK,_rb3,_ra,_rG,_rk,_r8,_rf,_rbZ,_ry,_rp,_rc,_rh],[1,633,6182,56160,4899,1321,4400,4400,3091,1755,1321,2574,1702,1000]⟩,⟨[_r5,_rb1,_rbW,_ra,_rG,_rk,_r8,_rbO,_ry,_rp,_rb2,_re,_rc,_rh],[5,49456,312672,15222,15878,22000,22000,9771,15878,506,6182,12290,11601,_ws]⟩,⟨[_r5,_rb1,_ra,_rk,_rL,_rr,_rg,_ry,_rbq,_rb2,_re,_rc,_rh],[5,49456,15728,22000,56168,9771,506,15878,15878,6182,12290,11601,_ws]⟩,⟨[_r5,_rb1,_rC,_rG,_rk,_rL,_rr,_rg,_ry,_rb2,_re,_rc,_rh],[5,49456,15728,15878,22000,56168,9771,506,15878,6182,12290,11601,_ws]⟩,⟨[_r5,_rcT,_rdd,_rb3,_ra,_rk,_r8,_rf,_rbZ,_rz,_rQ,_rp,_rh],[5,41072,17020,752288,48120,22000,22000,20536,23509,9008,381,37902,_ws]⟩,⟨[_r5,_rbW,_r3,_ra,_rt,_rG,_rk,_r8,_rbO,_ry,_rM,_rc,_rh],[3,29344,7374,11606,4642,7054,_wP,_wP,917,7054,3091,5106,3000]⟩,⟨[_r5,_rbW,(_t _v23 (_k 22)),_ra,_rG,_rk,_r8,_rez,_rbO,_ry,_rp,_re,_rc,_rh],[5,312672,24728,15222,15878,22000,22000,6182,9771,15878,506,12290,11601,_ws]⟩,⟨[_r5,(_l (_k 22) _v23),_ra,_rG,_rk,_r8,_rcw,_ry,_rM,_rQ,_re,_rc,_rh],[24,22008,89104,60176,105600,105600,5502,60176,18195,3706,51580,38097,24000]⟩,⟨[_r5,_rcT,_rdd,_rbi,_rb3,_ra,_rk,_r8,_rf,_rbZ,_rz,_rb4,_rb5,_rh],[1,9586,3404,7047,165088,10005,4400,4400,4793,5159,2335,381,381,1000]⟩]
private theorem _H33:FQ.allOkW 0 _L33=true:=by decide +kernel
private theorem _c33 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L33 i).rs:=FQ.applyCW e 0 _L33 _H33 i
private abbrev _L34:List FQ.C:=[⟨[_r5,_rbi,_rbW,_ra,_rk,_r8,_rbO,_ry,_rQ,_rbq,_re,_rc,_rh],[9,23166,88032,28636,39600,39600,2751,27344,3091,27344,15940,15318,9000]⟩,⟨[_r5,_rcN,_rbx,_rb3,_ra,_rk,_r8,_rcw,_rbZ,_ry,_rM,_rbq,_re,_rh],[1,13616,6086,135456,6138,4400,4400,3404,4233,82,3867,82,2458,1000]⟩,⟨[_r5,_rbx,_rbW,_ra,_rk,_r8,_rbO,_ry,_rM,_rbq,_re,_rc,_rh],[3,4642,29344,11606,_wP,_wP,917,7054,3091,7054,7374,5106,3000]⟩,⟨[_r5,_rcN,_rC,_rb3,_rt,_rG,_rk,_r8,_rcw,_rbZ,_ry,_rM,_re,_rh],[1,13616,6138,135456,6086,82,4400,4400,3404,4233,82,3867,2458,1000]⟩,⟨[_r5,_rC,_rbW,_rt,_rG,_rk,_r8,_rbO,_ry,_rM,_re,_rc,_rh],[3,11606,29344,4642,7054,_wP,_wP,917,7054,3091,7374,5106,3000]⟩,⟨[_re,_rn,_rbk,(_t _v15 (_k 0))],[1,1,1,2]⟩,⟨[_ra,_r2,_rn,_rbb,_r4,_rbr,_rby,_rcJ,_rcb,_r3],[278,241,142,46,3,108,116,25,184,231]⟩,⟨[_ra,_r2,_re,_rc6,_rbk,_rbw,_r4,_rbr,_rby,_rco,_rcJ,_rdT],[154,65,45,46,-32,46,1,36,100,64,39,92]⟩,⟨[_r2,_rt,_rbb,_rbk,_rbw,_rby,_rco,_rbl,(_l (_k 0) _v18),_rb9],[1,7,1,-1,-1,3,2,1,2,3]⟩,⟨[_ra,_r2,_re,_rbk,_rbw,_r4,_rbr,_rby,_rco,_rcb,_rR,(_t _v18 (_k 1))],[200,65,45,-32,7,1,36,100,64,78,46,14]⟩,⟨[_ra,_r2,_re,_rbk,_rbw,_r4,_rbr,_ru,_rby,_rco,_rcb,(_l (_k 1) _v18)],[154,65,45,-32,-39,1,36,46,100,64,78,78]⟩,⟨[_ra,_r2,_re,_rbb,_rbk,_rbw,_r4,_rbr,_rby,_rco,(_l (_k 0) _v18),(_l (_k 1) _v14)],[278,241,89,46,-142,-25,3,108,116,284,50,234]⟩,⟨[_ra,_r2,_rn,_r4,_rbr,_ru,_rby,_rcJ,_r3],[154,65,32,1,36,46,100,39,77]⟩,⟨[_rbw,_rdI,(_l (_k 0) _v18),(_t _v31 (_k 0))],[-1,1,2,4]⟩,⟨[_rbk,_rco,_rbl,(_e _v0 (_k 0))],[-1,2,1,1]⟩,⟨[_re,_rbk,_rB,_rdU],[1,1,1,2]⟩,⟨[_ra,_r2,_re,_rbk,_r4,_rbr,_ru,_rby,_rcJ,_rcK],[154,65,45,-32,1,36,46,100,39,64]⟩,⟨[_ra,_r2,_rbk,_r4,_rbr,_rby,_rco,_rcJ,_rbl,_rE],[200,65,-78,1,36,100,156,39,1,46]⟩,⟨[_rt,_re,_rbk,_ru,_rby,_rcq,_rdU],[1,1,1,1,1,1,2]⟩,⟨[_rt,_ru,_rby,_rdI,(_l (_k 0) _v31),_rch],[1,1,1,-1,4,1]⟩,⟨[_ra,_r2,_rn,_rbb,_r4,_rbr,_rce,_rl,_rcb,_r3],[25,90,28,25,1,36,11,29,56,77]⟩,⟨[_r2,_re,_rc6,_rbb,_rbw,_r4,_rbr,_rby,_rl,_rcb,_rdT],[447,385,146,122,195,5,180,12,282,390,390]⟩,⟨[_ra,_r2,_re,_r4,_rbr,_rby,_rce,_rl,_rR],[200,65,77,1,36,100,39,32,78]⟩,⟨[_r2,_rc6,_rbb,_r4,_rbr,_rby,_rce,_rl,_r3],[447,146,122,5,180,12,195,282,385]⟩,⟨[_rt,_re,_rc6,_rbk,_rbw,_rby,_rl,_rdT,_rdU],[1,1,1,1,1,1,1,2,2]⟩,⟨[_r2,_re,_rc6,_rbb,_rbL,_rbw,_r4,_rbr,_rby,_rl,(_t _v18 (_k (-1)))],[447,385,146,122,390,195,5,180,12,282,390]⟩,⟨[_r2,_rt,_rbb,_rbk,_rbw,_rby,_rbl,_rcK,(_l (_k (-1)) _v18),_rb9],[1,7,1,-1,-1,3,1,2,2,3]⟩,⟨[_ra,_r2,_re,_rbb,_rbk,_rbw,_r4,_rbr,_rby,_rcK,(_l (_k (-1)) _v18),_rcb],[278,241,89,46,-142,-25,3,108,116,284,50,234]⟩,⟨[_ra,_r2,_re,_rbk,_r4,_rbr,_ru,_rby,_rco,_rce,_rdI,(_l (_k 0) _v31)],[154,65,45,-32,1,36,46,100,64,39,-78,312]⟩,⟨[_ra,_r2,_rbb,_r4,_rbr,_rby,_rce,_rq,_r3],[278,241,46,3,108,116,117,142,231]⟩,⟨[_ra,_r2,_re,_rbb,_rbw,_r4,_rbr,_rby,_rq,_rcb,_rdT],[278,241,231,46,117,3,108,116,142,234,234]⟩,⟨[_ra,_r2,_re,_rbk,_r4,_rbr,_rby,_rco,_rce,_rcb,_rR],[200,65,45,-32,1,36,100,64,7,64,46]⟩]
private theorem _H34:FQ.allOkW 0 _L34=true:=by decide +kernel
private theorem _c34 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L34 i).rs:=FQ.applyCW e 0 _L34 _H34 i
private abbrev _L35:List FQ.C:=[⟨[_re,_rbk,_rbw,_rq,_rdT,_rdU],[1,1,1,1,2,2]⟩,⟨[_ra,_r2,_re,_rbb,_rbL,_rbw,_r4,_rbr,_rby,_rq,(_t _v18 (_k (-1)))],[278,241,231,46,234,117,3,108,116,142,234]⟩,⟨[_ra,_r2,_re,_rbL,_rbk,_r4,_rbr,_rby,_rce,_rcK,_rR],[200,65,45,64,-32,1,36,100,7,64,46]⟩,⟨[_ra,_r2,_rn,_rbb,_r4,_rbr,_rcp,_rcJ,_rcb,_rcf],[162,241,142,46,3,108,231,25,184,116]⟩,⟨[_ra,_r2,_rg,_rbb,_r4,_rbr,_rcp,_rcJ,_rcb,_rB],[278,241,116,46,3,108,231,25,184,142]⟩,⟨[_ra,_r2,_rn,_r4,_rbr,_ru,_rcp,_rcJ,_rcf],[54,65,32,1,36,46,77,39,100]⟩,⟨[_ra,_r2,_rg,_r4,_rbr,_rcp,_rcJ,_rB,_rE],[200,65,100,1,36,77,39,78,46]⟩,⟨[_ra,_r2,_rn,_rbb,_r4,_rbr,_rcp,_rce,_rcb,_rl],[25,90,28,25,1,36,77,11,56,29]⟩,⟨[_ra,_r2,_rbb,_r4,_rbr,_rcp,_rce,_rq,_rcf],[162,241,46,3,108,231,117,142,116]⟩,⟨[_ra,_r2,_rg,_rbb,_r4,_rbr,_rcp,_rcb,_rq,_rB],[278,241,116,46,3,108,231,234,25,117]⟩,⟨[_r2,_rc6,_rbb,_r4,_rbr,_rcp,_rce,_rl,_rcf],[87,34,22,1,36,77,39,54,12]⟩,⟨[_r2,_rc6,_rbb,_rbL,_r4,_rbr,_rcp,_rce,_rl,_rB],[90,25,25,6,1,36,77,36,54,3]⟩,⟨[_ra,_r2,_rbb,_rbL,_r4,_rbr,_rcp,_rq,_rB,_rcf],[162,241,46,234,3,108,231,25,117,116]⟩,⟨[_ra,_r2,_rbb,_rbL,_r4,_rbr,_rcp,_rce,_rB,_rl],[25,90,25,56,1,36,77,11,28,29]⟩,⟨[_ra,_r2,_rg,_rbb,_r4,_rbr,_rcp,_rce,_r6],[278,241,116,46,3,108,231,117,142]⟩,⟨[_ra,_r2,_rn,_rbb,_r4,_rbT,_rz,_rbG,_rbU,_r3],[45,241,25,46,3,9,116,-25,117,347]⟩,⟨[_r2,_rt,_rg,_rbb,_rbk,_rbG,_rco,_rbl,(_t _v3 (_k 0))],[1,7,3,1,-1,-1,2,1,3]⟩,⟨[_re,_rbk,_rbT,_rbU,(_t _v14 (_k 8)),_rS,_rdU],[1,1,1,1,2,1,2]⟩,⟨[_ra,_r2,_re,_rbb,_r4,_rbT,_rbG,_rbU,_rcf,_rer],[20,241,231,46,3,34,-25,142,116,50]⟩,⟨[_ra,_r2,_re,_rbb,_rbk,_rbD,_r4,_rbG,_rcf,_rcK,(_l (_k 7) _v14),_rct],[162,241,89,46,-142,108,3,-25,116,284,234,1728]⟩,⟨[_ra,_r2,_re,_rbb,_rbD,_r4,_rbG,_rbU,(_t _v14 (_k 8)),_rcf,_rcu],[20,241,231,46,-34,3,-25,142,50,116,544]⟩,⟨[_r2,_re,_rbb,_r4,_rbT,_rbU,_rcM,_rcf,_rC],[72,77,7,1,3,39,25,72,40]⟩,⟨[_ra,_r2,_re,_rbb,_r4,_rbT,_rbG,_rbU,_rer,_rbi],[20,241,231,46,3,34,-25,142,50,116]⟩,⟨[_re,_rbk,_rbT,_rbU,_rS,_rer,(_t _v15 (_k 2))],[1,1,1,1,1,2,2]⟩,⟨[_re,_rbk,_rbT,_rbU,_rS,(_t _v14 (_k 6)),(_t _v15 (_k 3))],[1,1,1,1,1,2,2]⟩,⟨[_re,_rbk,_rbT,_rbU,_rS,(_t _v14 (_k 5)),(_t _v15 (_k 4))],[1,1,1,1,1,2,2]⟩,⟨[_ra,_r2,_rg,_re,_rbb,_rbk,_r4,_rbT,_rbG,_rbU,(_l (_k 4) _v15)],[161,241,116,206,46,-25,3,9,-25,117,50]⟩,⟨[_ra,_r2,_re,_rbb,_rbk,_rbD,_r4,_rz,_rbG,(_l (_k 3) _v15),(_l (_k 5) _v14),_rct],[162,241,205,46,-142,108,3,116,-25,284,234,1728]⟩,⟨[_ra,_r2,_re,_rbb,_rbD,_r4,_rz,_rbG,_rbU,(_t _v14 (_k 6)),_rcu],[20,241,347,46,-34,3,116,-25,142,50,544]⟩,⟨[_ra,_r2,_re,_rbb,_rbk,_rbD,_r4,_rz,_rbG,(_l (_k 2) _v15),(_l (_k 6) _v14),_rct],[162,241,205,46,-142,108,3,116,-25,284,234,1728]⟩,⟨[_ra,_r2,_re,_rbb,_rbD,_r4,_rz,_rbG,_rbU,_rer,_rcu],[20,241,347,46,-34,3,116,-25,142,50,544]⟩,⟨[_ra,_r2,_re,_rbb,_rbk,_rbD,_r4,_rbG,_rcK,(_l (_k 7) _v14),_rct,_rbi],[162,241,89,46,-142,108,3,-25,284,234,1728,116]⟩]
private theorem _H35:FQ.allOkW 0 _L35=true:=by decide +kernel
private theorem _c35 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L35 i).rs:=FQ.applyCW e 0 _L35 _H35 i
private abbrev _L36:List FQ.C:=[⟨[_r2,_rbb,_rbk,_rbG,_rbl,_rS,_rcK,_rbx,_rdb],[1,1,-1,-1,1,3,2,4,3]⟩,⟨[_ra,_r2,_rg,_re,_rbk,_rbD,_r4,_rbG,_rcK,(_l (_k 7) _v14),_rct,_rca],[200,65,100,45,-32,36,1,7,64,78,576,46]⟩,⟨[_ra,_r2,_re,_rbb,_rbD,_r4,_rz,_rbG,_rbU,(_t _v14 (_k 8)),_rcu],[20,241,347,46,-34,3,116,-25,142,50,544]⟩,⟨[_r2,_rg,_re,_rbb,_r4,_rbT,_rbU,_rcM,_rC],[72,72,77,7,1,3,39,25,112]⟩,⟨[_ra,_r2,_re,_rbb,_rbk,_rbD,_r4,_rbG,_rco,(_l (_k 8) _v14),_rct,_rcf],[162,241,89,46,-142,108,3,-25,284,234,1728,116]⟩,⟨[_ra,_r2,_rg,_re,_rbb,_rbD,_r4,_rbG,(_l (_k 8) _v14),_rct,_rB],[278,241,116,231,46,108,3,-25,234,1728,142]⟩,⟨[_ra,_r2,_re,_rbb,_rbk,_rbD,_r4,_rbG,_rbU,_rco,_rcu,_rcf],[45,241,206,46,-25,-9,3,-25,117,50,144,116]⟩,⟨[_ra,_r2,_re,_rbb,_rbD,_r4,_rbG,_rbU,_rcu,_rB,_rbi],[45,241,231,46,-9,3,-25,117,144,25,116]⟩,⟨[_ra,_r2,_re,_rbb,_rbk,_rbD,_r4,_rz,_rbG,_rbU,_rcu,_rcK],[45,241,322,46,-25,-9,3,116,-25,117,144,50]⟩,⟨[_r2,_rg,_re,_rbb,_rbD,_r4,_rbG,_rbU,_rcu,_rB,_rC],[241,116,231,46,-9,3,-25,117,144,25,161]⟩,⟨[_ra,_r2,_re,_rbb,_rG,_r4,_rbT,_rbY,_rM,_rQ,_rcb],[548,1521,1346,351,424,18,120,-424,99,20,1404]⟩,⟨[_rt,_rg,_re,_rG,_rbk,_rbT,_rbY,_rM,(_t _v15 (_k 5))],[5,1,3,1,3,2,-1,1,6]⟩,⟨[_ra,_r2,_rt,_rbb,_rG,_rbL,_r4,_rbT,_rbY,_rM,_r3],[196,507,80,117,128,468,6,40,-128,53,462]⟩,⟨[_r2,_rt,_re,_rbb,_rG,_rbk,_rbw,_rbT,_rbY,_rS,(_t _v18 (_k 11)),(_t _v15 (_k 6))],[1,4,5,1,3,5,2,6,-3,3,4,10]⟩,⟨[_ra,_r2,_re,_rbb,_rG,_rbL,_rbk,_rbw,_r4,_rbY,_res,_rcf,(_t _v18 (_k 10))],[108,259,179,64,54,234,-52,11,3,-54,104,44,22]⟩,⟨[_rbw,_rdI,(_l (_k 10) _v18),(_t _v31 (_k 5))],[-1,1,2,4]⟩,⟨[_rbw,_rdI,(_t _v18 (_k 11)),(_l (_k 5) _v31)],[1,-1,2,4]⟩,⟨[_ra,_r2,_rg,_re,_rbb,_rbL,_rbk,_rbw,_r4,_rbY,(_t _v18 (_k 11)),_res,_rc7],[152,259,44,179,64,234,-52,11,3,-54,22,104,-54]⟩,⟨[_rbk,_rbD,_rbw,_rQ,(_l (_k 5) _v15),_rS,_rbl,(_l (_k 11) _v18),_rct,(_t _v3 (_k 12))],[-1,4,-5,1,2,5,3,10,64,5]⟩,⟨[_ra,_r2,_re,_rbL,_rbk,_rbD,_r4,_rQ,(_l (_k 5) _v15),_rcf,_rct,(_l (_k 12) _v3)],[465,325,204,390,-167,208,5,7,334,500,3328,195]⟩,⟨[_ra,_r2,_re,_rbb,_rG,_rbw,_r4,_rbY,_rM,_rQ,(_l (_k 11) _v18),_rcb],[98,246,221,51,64,-15,3,-64,24,5,30,234]⟩,⟨[_ra,_r2,_re,_rbb,_rG,_rbL,_rbD,_r4,_rbY,_rM,_rQ,_rcu],[548,1521,1346,351,424,1404,-120,18,-424,99,20,1920]⟩,⟨[_re,_rbk,_rbT,_rbY,_rQ,_rS,_rc7,(_t _v15 (_k 6))],[7,9,6,-5,1,5,-5,18]⟩,⟨[_ra,_r2,_re,_rbb,_rbL,_rbk,_rbw,_r4,_rbY,_rc7,_rbi,_res,(_t _v18 (_k 13))],[108,259,179,64,234,-52,11,3,-54,-54,44,104,22]⟩,⟨[_ra,_r2,_re,_rbb,_rbL,_rbw,_r4,_rbY,_rQ,_rc7,_rbi,(_l (_k 13) _v18)],[82,246,205,51,234,-15,3,-80,13,-80,96,30]⟩,⟨[_re,_rbk,_rbT,_rbY,_rM,_rS,_rc7,_rbx,(_t _v15 (_k 6))],[3,3,2,-1,1,1,-1,4,6]⟩,⟨[_ra,_r2,_re,_rbL,_rbk,_rbD,_rbw,_r4,_rz,_rbY,(_l (_k 11) _v18),_rc7,_res,_rct],[100,65,53,78,-124,128,-39,1,100,46,78,46,248,2048]⟩,⟨[_ra,_r2,_re,_rbb,_rbL,_rbD,_r4,_rbY,_rM,_rc7,_rbx,_rcu],[196,507,462,117,468,-40,6,-128,53,-128,80,640]⟩,⟨[_r2,_rg,_re,_rbb,_rG,_rbL,_rbw,_r4,_rbT,_rbY,_rC,(_t _v18 (_k 10))],[449,4,385,124,142,390,53,5,104,-142,132,106]⟩,⟨[_r2,_rt,_rbb,_rG,_rbL,_r4,_rbT,_rbY,_rM,_rC,_r3],[507,80,117,128,468,6,40,-128,53,196,462]⟩,⟨[_r2,_re,_rbb,_rbL,_rbk,_rbD,_r4,_rM,_rdI,(_l (_k 5) _v15),_rC,(_l (_k 5) _v31),_rct],[151,98,21,156,-56,72,2,29,-36,112,108,144,1152]⟩,⟨[_r2,_re,_rbb,_rG,_rbL,_rbD,_r4,_rbY,_rM,_rQ,_rC,_rcu],[1521,1346,351,424,1404,-120,18,-424,99,20,548,1920]⟩]
private theorem _H36:FQ.allOkW 0 _L36=true:=by decide +kernel
private theorem _c36 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L36 i).rs:=FQ.applyCW e 0 _L36 _H36 i
private abbrev _L37:List FQ.C:=[⟨[_rbj,_rH,_ra,_rt,_rf,_rb,_ru,_rx,_rn,_ro,_rh],[1,6358,5630,2,_wE,6426,130,6429,3132,4245,_wy]⟩,⟨[_rbj,_ra,_rt,_rb,_ru,_rd,_rx,_rn,_ro,_rh],[1,5630,2,6426,130,_wE,6429,6311,4245,_wy]⟩,⟨[_rbj,_rt,_rbE,_rs,_rb,_rl,_rj,_rm,_re,_ro,_rh],[1,683,12870,12870,6426,6311,681,6429,_wE,10686,_wy]⟩,⟨[_rt,_rbE,_rD,_ru,_rj,_rch],[1,1,1,1,1,1]⟩,⟨[_rbj,_ra,_rt,_rk,_rbH,_rb,_ru,_rB,_rm,_re,_rh],[1,5630,2,2184,2184,6426,4375,6311,4245,_wE,_wy]⟩,⟨[_rbj,_ra,_rt,_rk,_rbH,_rb,_rE,_rm,_rcn,_re,_rh],[1,10005,2,2184,2184,6426,4375,4245,10686,_wE,_wy]⟩,⟨[_rbj,_rt,_rk,_rbH,_rb,_ru,_rj,_rcq,_rm,_re,_rh],[1,683,2184,2184,6426,10686,681,6311,4245,_wE,_wy]⟩,⟨[_rbj,_rH,_ra,_rt,_rk,_rbH,_rf,_rb,_ru,_rl,_rm,_rb8],[1,6358,2498,2,2184,2184,_wE,6426,7507,3132,4245,_wy]⟩,⟨[_rbj,_rH,_ra,_rt,_rf,_r0,_rb,_ru,_rl,_rm,_rh],[1,6358,2498,2,_wE,2184,6426,7507,3132,6429,_wy]⟩,⟨[_rcS,_rt,_rbE,_rA,_rs,_rl,_rj,_re,_ro],[2,1,1,1,1,1,1,1,1]⟩,⟨[_rbj,_rbm,_ra,_rt,_rk,_rbH,_rf,_rb,_rl,_ri,_ro,_rh],[1,6358,2498,2,3167,3167,_wE,6426,3132,3262,7507,_wy]⟩,⟨[_rbj,_rH,_ra,_rt,_rbE,_rf,_rD,_rb,_ru,_ri,_rn,_rh],[1,6358,5630,2,10674,_wE,10674,6426,4375,6429,3132,_wy]⟩,⟨[_rbj,_rH,_ra,_rt,_rf,_rU,_rb,_rl,_ri,_ro,_rh],[1,6358,2498,2,_wE,3167,6426,3132,6429,7507,_wy]⟩,⟨[_rbj,_rt,_rbE,_rs,_rb,_rl,_rd,_rm,_rn,_ro,_rh],[1,2,12189,12189,6426,5630,_wE,6429,681,10005,_wy]⟩,⟨[_rbj,_rt,_rbE,_rD,_rb,_ru,_rd,_rm,_rch,_rn,_rh],[1,2,3446,3446,6426,10005,_wE,6429,5630,6311,_wy]⟩,⟨[_rbj,_ra,_rt,_rk,_rbH,_rb,_ru,_rd,_rm,_rcn,_rh],[1,5630,2,2184,2184,6426,4375,_wE,4245,6311,_wy]⟩,⟨[_rbj,_rt,_rk,_rbH,_rb,_ru,_rd,_rm,_rcG,_rn,_rh],[1,2,2184,2184,6426,10005,_wE,4245,5630,681,_wy]⟩,⟨[_rbj,_rt,_rk,_rbH,_rb,_ru,_rd,_rm,_rC,_rn,_rh],[1,2,2184,2184,6426,4375,_wE,4245,5630,6311,_wy]⟩,⟨[_rbj,_ra,_rk,_rbH,_rb,_rB,_rE,_rd,_rm,_rbx,_rh],[1,10005,2184,2184,6426,10686,4375,_wE,4245,2,_wy]⟩,⟨[_rbj,_ra,_rt,_rk,_rbH,_rb,_ru,_rd,_rm,_rb8,_rn],[1,5630,2,2184,2184,6426,4375,_wE,4245,_wy,6311]⟩,⟨[_rbj,_ra,_rt,_r0,_rb,_ru,_rd,_rm,_rn,_rh],[1,5630,2,2184,6426,4375,_wE,6429,6311,_wy]⟩,⟨[_rcS,_rt,_rbE,_rA,_rs,_rg,_rl,_rd,_ro],[2,1,1,1,1,1,1,1,1]⟩,⟨[_rbj,_rbm,_rt,_rk,_rbH,_rf,_rb,_rl,_rd,_ri,_ro,_rh],[1,1362,2,669,669,681,6426,5630,2498,5760,10005,_wy]⟩,⟨[_rbj,_ra,_rt,_rbE,_rD,_rb,_ru,_rd,_ri,_rn,_rh],[1,5630,2,10674,10674,6426,4375,_wE,6429,6311,_wy]⟩,⟨[_rbj,_rt,_rU,_rb,_rl,_rd,_ri,_rn,_ro,_rh],[1,2,669,6426,5630,_wE,6429,681,10005,_wy]⟩,⟨[_rbj,_rH,_ra,_rt,_rf,_rb,_ru,_rm,_rx,_rn,_rh],[1,6358,5630,2,_wE,6426,4375,4245,2184,3132,_wy]⟩,⟨[_rbj,_ra,_rt,_rbE,_rs,_rb,_rq,_rm,_re,_ro,_rh],[1,5630,2,12870,12870,6426,6311,6429,_wE,4375,_wy]⟩,⟨[_rbj,_rH,_ra,_rt,_rk,_rbH,_rf,_rb,_rm,_rcI,_rn,_rh],[1,6358,10005,2,2184,2184,_wE,6426,4245,4375,7507,_wy]⟩,⟨[_rbj,_rH,_ra,_rt,_rk,_rbH,_rf,_rb,_ru,_rm,_rb8,_rn],[1,6358,5630,2,2184,2184,_wE,6426,4375,4245,_wy,3132]⟩,⟨[_rbj,_rH,_ra,_rt,_rf,_r0,_rb,_ru,_rm,_rn,_rh],[1,6358,5630,2,_wE,2184,6426,4375,6429,3132,_wy]⟩,⟨[_rbj,_ra,_rt,_rbE,_rs,_rb,_rq,_rd,_rm,_ro,_rh],[1,5630,2,12870,12870,6426,6311,_wE,6429,4375,_wy]⟩,⟨[_rbj,_ra,_rt,_rk,_rbH,_rb,_rd,_rm,_rcI,_rn,_rh],[1,10005,2,2184,2184,6426,_wE,4245,4375,10686,_wy]⟩]
private theorem _H37:FQ.allOkW 0 _L37=true:=by decide +kernel
private theorem _c37 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L37 i).rs:=FQ.applyCW e 0 _L37 _H37 i
private abbrev _L38:List FQ.C:=[⟨[_rbj,_rH,_ra,_rt,_rf,_rb,_rq,_ri,_rx,_ro,_rh],[1,6358,5630,2,_wE,6426,3132,3262,3167,4375,_wy]⟩,⟨[_rcS,_rbE,_rA,_rs,_rq,_re],[2,1,1,1,1,1]⟩,⟨[_rbj,_rbm,_ra,_rt,_rk,_rbH,_rf,_rb,_rq,_ri,_ro,_rh],[1,6358,5630,2,3167,3167,_wE,6426,3132,3262,4375,_wy]⟩,⟨[_rbj,_rH,_ra,_rt,_rf,_rU,_rb,_rq,_ri,_ro,_rh],[1,6358,5630,2,_wE,3167,6426,3132,6429,4375,_wy]⟩,⟨[_rbj,_ra,_rt,_rb,_ru,_rq,_rd,_ri,_ro,_rh],[1,5630,2,6426,12,6311,_wE,6429,4363,_wy]⟩,⟨[_rbj,_ra,_rt,_rk,_rbE,_rr,_rcj,_re,_ro,_rc,_rh],[4,22520,2088,25716,26292,6501,6441,12716,15940,520,4376]⟩,⟨[_rbj,_ra,_rt,_rk,_rbE,_rr,_rbM,_rbN,_re,_rc,_rh],[2,7275,16984,12858,19262,4015,8897,3985,6358,4245,2188]⟩,⟨[_rbj,_rH,(_t _v39 (_k 1)),_ra,_rt,_rbE,_rf,_rr,_rV,(_l (_s _v6 _v7) (_m 2 _v39)),_ro,_rc,_rh],[1,6358,6334,2368,522,24,_wE,3,3262,3167,3985,130,_wy]⟩,⟨[(_l (_k 1) _v39),(_t _v3 (_k 0)),_rt,_rg,_rO,_rV,_reC,_rc],[2,3,8,4,1,1,1,1]⟩,⟨[_rbj,(_l (_k 1) _v39),_rS,_r3,_rt,_rbE,_rr,_rO,_rV,_reC,_rc,_rh],[3,8042,6418,9537,17506,72,9,3985,23308,4021,4375,3282]⟩,⟨[(_l (_k 1) _v39),_rS,_rcS,_rA,_rV,_reC,_re],[2,1,2,1,1,1,1]⟩,⟨[_rbj,_rS,_rbm,_rt,_rbE,_rf,_rr,_rO,_rV,_re,_rc,_rh],[3,2397,8042,17506,72,4021,9,3985,19287,5516,4375,3282]⟩,⟨[_rbj,_rcM,_rC,_rt,_rbE,_rr,_rbt,_rV,_re,_rc,_rh],[1,4021,3222,474,24,3,12,6429,_wE,118,_wy]⟩,⟨[_rbj,_ra,_rt,_rG,_rbE,_rr,_ry,_rQ,_rx,_re,_rc,_rh],[18,20990,152856,80350,75552,9444,80350,8897,115722,39428,38205,19692]⟩,⟨[_rbj,(_t _v40 (_k 5)),_r3,_ra,_rt,_rG,_rk,_rbE,_rr,_ry,_reD,_rc,_rh],[5,35588,15895,4842,60254,23308,32145,83743,14486,23308,8897,15061,5470]⟩,⟨[(_t _v40 (_k 5)),_ret,_rt,_rG,_rbE,_rA,_rr,_rg,_ry,_reD,_re,_rc],[8,10,7,3,48,5,6,3,3,2,5,1]⟩,⟨[_rbj,(_t _v40 (_k 5)),(_l (_k 6) _v9),_ra,_rt,_rG,_rk,_rbH,_rf,_ry,_reD,_re,_rc,_rh],[3,9764,14486,7251,30358,9639,19287,19287,7243,9639,2441,2294,7588,3282]⟩,⟨[(_t _v41 (_k 11)),(_l (_k 5) _v40),(_l (_a (_s _v3 _v0) _v1) (_m 2 _v41)),(_l (_m 4 _v40) (_s (_a (_s _v3 _v0) _v1) (_k 2)))],[2,4,1,1]⟩,⟨[_rS,_ret,_r3,_rt,_rG,_rbE,_rA,_rr,_ry,_rM],[1,6,3,4,1,16,3,2,1,1]⟩,⟨[_rS,(_t _v9 (_k 5)),_rG,_rbE,_rA,_rr,_ry,_rQ,_re],[5,18,5,48,9,6,5,1,7]⟩,⟨[(_l (_k 11) _v41),_rS,_rbl,_rcY,(_t _v3 (_k 12)),_reu,_rf,_reE,_rev,_rQ],[10,5,3,2,5,64,1,5,4,1]⟩,⟨[_rS,_ret,(_t _v3 (_k 12)),_rew,_rt,_rG,_rA,_rex,_ry,_re,_rc],[3,2,2,32,4,1,1,2,1,1,1]⟩,⟨[_rbj,_rbl,_rcY,(_l (_k 12) _v3),_reu,_ra,_rt,_rk,_rbH,_rf,_rev,_rQ,_rh],[1,3210,12674,4245,104480,9875,2,6429,6429,6337,6530,26,_wy]⟩,⟨[_rS,_ret,_rew,_rG,_rA,_rex,_ry,_rQ,_re],[5,18,96,5,9,6,5,1,7]⟩,⟨[_rbj,(_l (_k 11) _v41),(_l (_k 6) _v9),_reu,_ra,_rt,_rk,_rbH,_rf,_reE,_rev,_rP,_rc,_rh],[3,7970,46616,308448,16890,17506,19287,19287,23308,3985,19278,13771,4375,3282]⟩,⟨[_rbj,_rew,_ra,_rt,_rG,_rk,_rbH,_rex,_ry,_rQ,_re,_rc,_rh],[18,151104,20990,152856,80350,115722,115722,9444,80350,8897,39428,38205,19692]⟩,⟨[_rbj,(_l (_k 11) _v41),_rC,_reu,_rt,_rG,_rk,_rbH,_reE,_rev,_ry,_rM,_re,_rh],[3,25470,14954,246496,60250,1936,19287,19287,12735,15406,1936,15061,9537,3282]⟩,⟨[_rbj,_rC,_rew,_rt,_rG,_rk,_rbH,_rex,_ry,_rM,_re,_rc,_rh],[6,12928,50368,86540,20852,38574,38574,3148,20852,8897,19074,12735,6564]⟩,⟨[_rbu,_rH,_ra,_rf,_rb,_ru,_rl,_rj,_rx,_rc,_rh],[2,396,245,198,198,10,71,114,200,21,22]⟩,⟨[_rbu,_rbV,_rs,_rb,_rg,_rl,_rd,_rx,_ro,_rc,_rh],[5,520,520,495,191,696,495,500,473,76,55]⟩,⟨[_rbu,_rbV,_rD,_rb,_rg,_ru,_rd,_rx,_rn,_rW,_rh],[43,2503,2503,4257,4257,2443,4257,4300,4532,200,273]⟩,⟨[_rbu,_ra,_r0,_rb,_rl,_rd,_rx,_rn,_rc,_rh],[4,111,114,396,293,396,400,302,99,44]⟩]
private theorem _H38:FQ.allOkW 0 _L38=true:=by decide +kernel
private theorem _c38 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L38 i).rs:=FQ.applyCW e 0 _L38 _H38 i
private abbrev _L39:List FQ.C:=[⟨[_rbu,_rH,_ra,_rf,_rb,_rq,_rj,_rx,_rn,_rc,_rh],[3,594,596,297,297,61,293,300,15,1,33]⟩,⟨[_rbu,_ra,_rb,_rq,_rp,_rd,_rx,_rn,_rc,_rh],[3,303,297,61,293,297,300,312,1,33]⟩,⟨[_rbu,_ra,_rb,_rg,_rq,_rB,_rd,_rx,_rc,_rh],[3,596,297,293,61,312,297,300,1,33]⟩,⟨[_rbu,_rbV,_rs,_rb,_rj,_rm,_re,_rn,_ro,_rW,_rh],[43,4240,4240,4257,4257,4300,4257,4532,2443,200,273]⟩,⟨[_rbu,_rH,_rt,_rbV,_rf,_rD,_rb,_ru,_rj,_rm,_re,_rW],[1,160,273,9,80,9,99,133,372,100,19,11]⟩,⟨[_rbu,_rH,_ra,_rf,_r0,_rb,_rj,_rm,_rn,_rc,_rh],[3,594,596,297,239,297,293,300,76,1,33]⟩,⟨[_rbu,_rbV,_rs,_rb,_rg,_rd,_rm,_rn,_ro,_rW,_rh],[43,4240,4240,4257,4257,4257,4300,4532,2443,200,273]⟩,⟨[_rbu,_rt,_rbV,_rD,_rb,_rg,_ru,_rd,_rm,_rn,_rW],[1,273,9,9,99,372,133,99,100,80,11]⟩,⟨[_rbu,_ra,_r0,_rb,_ru,_rp,_rd,_rm,_rn,_rh],[1,101,79,99,1,99,99,100,124,11]⟩,⟨[_rbu,_ra,_r0,_rb,_rg,_rB,_rE,_rd,_rm,_rh],[1,201,79,99,99,125,1,99,100,11]⟩,⟨[_rbu,_rbV,_rs,_rb,_rl,_rj,_ri,_re,_ro,_rc,_rh],[5,20,20,495,696,191,500,495,473,76,55]⟩,⟨[_rbu,_rbV,_rD,_rb,_ru,_rj,_ri,_re,_rn,_rW,_rh],[43,6803,6803,4257,2443,4257,4300,4257,4532,200,273]⟩,⟨[_rbu,_rH,_ra,_rf,_rU,_rb,_rl,_rj,_ri,_rc,_rh],[1,198,110,99,95,99,38,47,100,13,11]⟩,⟨[_rbu,_rbV,_rs,_rb,_rg,_rl,_rd,_ri,_ro,_rc,_rh],[5,20,20,495,191,696,495,500,473,76,55]⟩,⟨[_rbu,_rbV,_rD,_rb,_rg,_ru,_rd,_ri,_rn,_rW,_rh],[43,6803,6803,4257,4257,2443,4257,4300,4532,200,273]⟩,⟨[_rbu,_rU,_rb,_rl,_rd,_ri,_rn,_ro,_rc,_rh],[4,175,396,404,396,400,191,111,99,44]⟩,⟨[_rbu,_ra,_rbV,_rs,_rb,_rq,_rj,_ri,_re,_rc,_rh],[3,596,12,12,297,373,293,300,297,1,33]⟩,⟨[_rbu,_rH,_ra,_rf,_rU,_rb,_rq,_rj,_ri,_rc,_rh],[3,594,596,297,285,297,76,293,300,1,33]⟩,⟨[_rbu,_ra,_rb,_rq,_rp,_rd,_ri,_rn,_rc,_rh],[3,303,297,361,293,297,300,12,1,33]⟩,⟨[_rbu,_ra,_rbV,_rs,_rb,_rg,_rq,_rd,_ri,_rc,_rh],[3,596,12,12,297,293,373,297,300,1,33]⟩,⟨[_rbu,_rbV,_rD,_rb,_rg,_rB,_rE,_rd,_ri,_rW,_rh],[31,5359,5359,3069,3069,5483,2443,3069,3100,201,140]⟩,⟨[_rbu,_ra,_rU,_rb,_rg,_rB,_rE,_rd,_ri,_rh],[1,201,121,99,99,125,1,99,100,11]⟩,⟨[_rc8,_rt,_rk,_rbV,_rr,_rg,_rcj,_rP,_ro,_rW,_rh],[1,15,100,148,31,114,26,1,61,5,6]⟩,⟨[_rc8,_rk,_rbV,_rr,_rg,_rz,_rbM,_rbN,_rc,_rW,_rh],[118,11800,21712,4189,2560,118,8673,3599,2251,253,1045]⟩,⟨[_rc8,_rbV,_rr,_rg,_rz,_rO,_rV,_rn,_rc,_rW,_rh],[177,1416,177,12422,177,3599,17700,4307,1231,293,1654]⟩,⟨[_rc8,_ra,_rG,_rbV,_rr,_rz,_ry,_rM,_rQ,_rx,_rc,_rh],[10,376,634,880,110,94,634,119,42,1000,105,110]⟩,⟨[_rc8,(_t _v43 (_k 11)),_ra,_rt,_rG,_rk,_rbV,(_l (_a (_s _v3 _v0) _v1) (_m 128 _v43)),_rr,_ry,_rP,_rc,_rh],[5,18816,132,9,373,500,1508,147,251,373,5,126,55]⟩,⟨[_rc8,(_l (_k 11) _v43),(_t _v44 (_k 2)),_rt,_rk,(_l _v8 (_k 128)),(_l (_m 128 _v43) (_a (_s _v3 _v0) _v1)),(_l _v6 (_m 1024 _v44)),_rg,_rM,_rQ,_rP,_rW],[6,83712,825344,3770,600,600,654,806,2232,533,53,112,66]⟩,⟨[_rc8,(_l (_k 2) _v44),_ra,_rG,_rk,(_l _v8 (_k 128)),(_l (_m 1024 _v44) _v6),_ry,_rM,_rQ,_rP,_rc,_rh],[12,135168,470,742,1200,1200,132,742,171,41,94,126,132]⟩,⟨[_rbf,_ra,_rI,_rs,_rb,_rl,_rm,_re,_ro,_rc,_rh],[4,19625,27732,27732,_wQ,20379,_wQ,16896,10006,3459,2608]⟩,⟨[_rbf,_rH,_rt,_rI,_rf,_rD,_rb,_ru,_rj,_rm,_re,_rW],[1,3244,14576,2514,1622,2514,3464,7825,18035,3464,2602,652]⟩,⟨[_rbf,_rH,_ra,_rf,_r0,_rb,_rl,_rj,_rm,_rc,_rh],[2,16896,26873,8448,5418,6928,19,6890,6928,7,1304]⟩]
private theorem _H39:FQ.allOkW 0 _L39=true:=by decide +kernel
private theorem _c39 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L39 i).rs:=FQ.applyCW e 0 _L39 _H39 i
private abbrev _L40:List FQ.C:=[⟨[_rbf,_ra,_rI,_rs,_rb,_rl,_rd,_rm,_ro,_rc,_rh],[4,19625,27732,27732,_wQ,20379,16896,_wQ,10006,3459,2608]⟩,⟨[_rbf,_rt,_rI,_rD,_rb,_rg,_ru,_rd,_rm,_rn,_rW],[1,14576,2514,2514,3464,18035,7825,4224,3464,1622,652]⟩,⟨[_rbf,_ra,_r0,_rb,_rl,_rd,_rm,_rn,_rc,_rh],[4,29631,17726,_wQ,_wN,16896,_wQ,10006,3459,2608]⟩,⟨[_rbf,_r3,_ra,_rI,_rs,_rb,_rl,_ri,_ro,_rc,_rh],[4,16896,19625,20,20,_wQ,20379,_wQ,10006,3459,2608]⟩,⟨[_rbf,_rbo,_ra,_rI,_rf,_rs,_rx,_rb,_rl,_re,_rc,_rh],[4,20012,29631,3870,10006,3870,_wQ,_wQ,_wN,6890,3459,2608]⟩,⟨[_rbf,_ra,_rk,_rI,_rbz,_rb,_rl,_re,_ro,_rc,_rh],[4,19625,_wQ,27772,13876,_wQ,20379,16896,10006,3459,2608]⟩,⟨[_rbf,_rbo,_rb9,_rbF,_ra,_rf,_rl,_rv,_re,_rc,_rh],[4,27752,3870,221696,29631,13876,6503,_wQ,3020,3459,2608]⟩,⟨[_rbf,_rbo,_rR,_ra,_rf,_rb,_rl,_rj,_ri,_re,_rh],[1,10,4226,13461,5,3464,4225,3459,3464,4219,652]⟩,⟨[_rbf,_rI,_rD,_rb,_ru,_rj,_ri,_re,_rn,_rW,_rh],[43,289398,289398,148952,161563,148737,148952,181632,128050,13460,14576]⟩,⟨[_rbf,_rH,_ra,_rf,_rU,_rb,_rl,_rj,_ri,_rc,_rh],[2,16896,26873,8448,8438,6928,19,6890,6928,7,1304]⟩,⟨[_rbf,_ra,_rb,_rl,_rd,_ri,_rn,_ro,_rc,_rh],[4,19645,_wQ,20359,16896,_wQ,20,9986,3459,2608]⟩,⟨[_rbf,_ra,_rI,_rs,_rb,_rq,_rm,_re,_rc,_rW,_rh],[48,34009,332784,332784,166272,203056,166272,202752,41508,_wN,20923]⟩,⟨[_rbf,_rH,_ra,_rf,_r0,_rb,_rj,_rm,_rn,_rc,_rh],[3,25344,40376,12672,8108,_wT,_wN,_wT,19,1,1956]⟩,⟨[_rbf,_ra,_rI,_rs,_rb,_rq,_rd,_rm,_rc,_rW,_rh],[48,34009,332784,332784,166272,203056,202752,166272,41508,_wN,20923]⟩,⟨[_rbf,_ra,_r0,_rb,_ru,_rp,_rd,_rm,_rn,_rh],[1,10001,2702,3464,1,3459,4224,3464,4230,652]⟩,⟨[_rbf,_ra,_r0,_rb,_rg,_rB,_rE,_rd,_rm,_rh],[1,13461,2702,3464,3459,4231,1,4224,3464,652]⟩,⟨[_rbf,_r3,_ra,_rI,_rs,_rb,_rq,_rj,_ri,_rc,_rh],[3,12672,40376,15,15,_wT,12691,_wN,_wT,1,1956]⟩,⟨[_rbf,_rbo,_ra,_rf,_rx,_rb,_rq,_rj,_re,_rc,_rh],[3,20814,40376,10407,_wT,_wT,2284,_wN,2265,1,1956]⟩,⟨[_rbf,_ra,_rk,_rI,_rbz,_rb,_rq,_re,_rc,_rW,_rh],[48,34009,166272,333264,166512,166272,203056,202752,41508,_wN,20923]⟩,⟨[_rbf,_rbo,_rb9,_rbF,_ra,_rf,_rq,_rv,_re,_rc,_rh],[4,27752,_wN,221696,29631,13876,6503,_wQ,3020,3459,2608]⟩,⟨[_rbf,_rbF,_rbo,_ra,_rf,_rq,_rj,_rv,_re,_rc,_rh],[3,166272,20814,40376,10407,2284,_wN,_wT,2265,1,1956]⟩,⟨[_rbf,(_l (_k 0) _v26),_rbl,_rbo,_rN,_ra,_rk,_rf,_rci,_rb,_rj,_reH,_rh],[1,8452,7,10,1,13461,3464,5,762,3464,3459,4226,652]⟩,⟨[_rbf,_rbo,_rR,_rl,_ra,_rf,_rb,_rj,_ri,_re,_rh],[1,10,4226,4225,13461,5,3464,3459,3464,4219,652]⟩,⟨[_rbf,_rH,_ra,_rf,_rU,_rb,_rq,_rj,_ri,_rc,_rh],[3,25344,40376,12672,12657,_wT,19,_wN,_wT,1,1956]⟩,⟨[_rbf,_ra,_rb,_rq,_rp,_rd,_ri,_rn,_rc,_rh],[3,30003,_wT,12676,_wN,12672,_wT,15,1,1956]⟩,⟨[_rbf,_ra,_rI,_rs,_rb,_rq,_rp,_rd,_ri,_rc,_rh],[3,30003,15,15,_wT,12691,_wN,12672,_wT,1,1956]⟩,⟨[_rbf,_ra,_rI,_rs,_rb,_rq,_rl,_rd,_ri,_rc,_rh],[4,29631,20,20,_wQ,10006,_wN,16896,_wQ,3459,2608]⟩,⟨[_rbf,_ra,_rI,_rs,_rb,_rg,_r6,_rd,_ri,_rc,_rh],[3,40376,15,15,_wT,_wN,12691,12672,_wT,1,1956]⟩,⟨[_rbf,_rI,_rD,_rb,_rg,_rB,_rE,_rd,_ri,_rW,_rh],[31,238694,238694,107384,107229,238849,161563,130944,107384,13461,6751]⟩,⟨[_rbf,_ra,_rU,_rb,_rg,_rB,_rE,_rd,_ri,_rh],[1,13461,4226,3464,3459,4231,1,4224,3464,652]⟩,⟨[_rbf,_rk,_rI,_rr,_rg,_rcj,_re,_ro,_rc,_rW,_rh],[236,817504,829304,205851,478452,204671,996864,539024,84468,66016,87856]⟩,⟨[_rbf,_ra,_rk,_rI,_rr,_rbM,_rbN,_re,_rc,_rW,_rh],[16,58539,55424,91392,18352,37232,18272,67584,13836,1935,8497]⟩]
private theorem _H40:FQ.allOkW 0 _L40=true:=by decide +kernel
private theorem _c40 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L40 i).rs:=FQ.applyCW e 0 _L40 _H40 i
private abbrev _L41:List FQ.C:=[⟨[_rbf,_r3,_ra,_rO,_rV,_rp,_rn,_rc,_rh],[3,12672,19611,2284,_wT,_wN,2299,1,1956]⟩,⟨[_rS,_rH,_rbl,_rb9,_rt,_rf,_rO,_rc],[3,2,1,3,4,1,1,1]⟩,⟨[_rbf,_rH,_rbl,_rR,_rbF,_ra,_rf,_rO,_rp,_rv,_rh],[1,8460,6,1,55424,_wM,4230,761,3459,3464,652]⟩,⟨[_rbf,_rcr,_ra,_rO,_rV,_rp,_rT,_re,_rc,_rh],[3,36784,17312,2284,12691,_wN,2299,12672,1,1956]⟩,⟨[_rbf,_rbi,_r3,_ra,_rO,_rV,_rB,_rc,_rh],[3,_wN,12672,19611,2284,_wT,2299,1,1956]⟩,⟨[_rbf,_rbm,_rbi,_rbl,_rbF,_ra,_rf,_rO,_rv,_rc,_rh],[3,25382,_wN,19,166272,30003,12691,2284,_wT,1,1956]⟩,⟨[_rbf,_rbi,_rcr,_ra,_rO,_rV,_rT,_re,_rc,_rh],[3,_wN,36784,17312,2284,12691,2299,12672,1,1956]⟩,⟨[_rbf,_rbm,_rca,_rbF,_ra,_rf,_rg,_rz,_rO,_rv,_rh],[1,8460,1,55424,13455,4230,3453,6,761,3464,652]⟩,⟨[_rbf,_rcr,_ra,_rg,_rO,_rV,_rT,_re,_rc,_rh],[3,36784,27685,_wN,2284,12691,2299,12672,1,1956]⟩,⟨[_rbf,_rC,_rg,_rO,_rV,_re,_rn,_rc,_rh],[3,29984,_wN,2284,_wT,12672,2299,1,1956]⟩,⟨[_rbf,_ra,_rG,_rI,_rr,_ry,_rM,_rQ,_rx,_re,_rc,_rh],[36,283994,76042,106944,13368,76042,17415,3503,124704,145058,13716,23472]⟩,⟨[_rbf,_ra,_rG,_rk,_rI,_rr,_rg,_ry,_reA,_re,_rc,_rh],[5,37681,12691,17320,5290,8062,367,12691,4654,21120,4232,3260]⟩,⟨[_rS,(_t _v9 (_k 43)),_rG,_rI,_rA,_rr,_ry,_rQ,_re],[5,18,5,48,9,6,5,1,7]⟩,⟨[_rbf,_rS,_rdS,_rc2,_rk,_rf,_rc3,_rz,_rQ,_rp,_rcz,_rcA,_rW],[4,72140,25496,991872,_wQ,12748,7749,8372,6260,5464,23912,31147,2608]⟩,⟨[_rbf,_rS,_rc4,_rG,_rk,_rc5,_ry,_rM,_rQ,_rcz,_rcA,_re,_rW],[36,692246,863616,42986,124704,6747,42986,31131,58711,215208,280323,34642,23472]⟩,⟨[_rbf,_rS,_rdS,_rc2,_rk,_rf,_rc3,_rz,_rb4,_rb5,_rP,_rcz,_rcA,_rW],[4,40840,138176,5799552,_wQ,69088,45309,13836,31300,31300,38356,23912,31147,2608]⟩,⟨[_rbf,_rS,_rc4,_rk,_rc5,_ry,_rM,_rQ,_rbq,_rcz,_rcA,_re,_rW],[36,692246,863616,124704,6747,42986,31131,58711,42986,215208,280323,34642,23472]⟩,⟨[_rbf,_ra,_rG,_rk,_rI,_ry,_rM,_rQ,_rem,_re,_rc,_rh],[36,283994,76042,124704,89184,76042,17415,3503,13368,145058,13716,23472]⟩,⟨[_rbf,_rC,_rc2,_rt,_rG,_rk,_rc3,_ry,_rM,_rcz,_rcA,_re,_rh],[12,103096,45952,26204,16916,41568,359,16916,16928,9144,7377,50688,7824]⟩,⟨[_rbf,_rc4,_rt,_rk,_rc5,_rg,_rM,_rQ,_rcz,_rcA,_re,_rW],[12,287872,302392,41568,2249,216420,31870,12406,71736,93441,25876,7824]⟩,⟨[_rbf,_rC,_rG,_rk,_rI,_ry,_rM,_rQ,_rem,_re,_rc,_rh],[36,283994,76042,124704,89184,76042,17415,3503,13368,145058,13716,23472]⟩,⟨[_r1,_rH,_ra,_rf,_rb,_rl,_rj,_rx,_rn,_rc,_rh],[2,1052,1461,526,1028,311,546,1030,514,363,44]⟩,⟨[_r1,_rL,_rs,_rb,_rl,_rj,_rm,_re,_ro,_rc,_rh],[5,5175,5175,2570,3588,523,2575,1315,2179,1118,110]⟩,⟨[_r1,_ra,_rk,_r8,_rb,_ru,_rj,_rB,_rm,_re,_rh],[1,1612,152,152,514,389,999,494,363,263,22]⟩,⟨[_r1,_ra,_rL,_rD,_rb,_rj,_rE,_rm,_rcn,_re,_rW],[1,1319,24,24,514,999,653,515,1059,263,22]⟩,⟨[_r1,_ra,_rk,_r8,_rb,_ru,_rj,_rcq,_rm,_re,_rh],[1,1118,152,152,514,883,999,494,363,263,22]⟩,⟨[_r1,_ra,_rk,_r8,_rb,_ru,_rj,_rB,_rm,_rb8,_re],[1,1612,152,152,514,389,999,494,363,22,263]⟩,⟨[_r1,_ra,_rk,_r8,_rb,_ru,_rj,_rcq,_rm,_rb8,_re],[1,1118,152,152,514,883,999,494,363,22,263]⟩,⟨[_r1,_rH,_ra,_rL,_rf,_rD,_rb,_ru,_rj,_rm,_rey,_rn],[1,526,1172,288,263,288,514,829,999,515,22,231]⟩,⟨[_r1,_rH,_ra,_rf,_r0,_rb,_rl,_rm,_rn,_rc,_rh],[4,2104,1011,1052,2606,2056,1441,2060,482,999,88]⟩,⟨[_r1,_rH,_ra,_rf,_rb,_rq,_rj,_rx,_rn,_rc,_rh],[3,1578,3280,789,1542,311,1441,1545,771,389,66]⟩,⟨[_r1,_ra,_rL,_rs,_rb,_rq,_rj,_rm,_re,_rc,_rh],[3,3280,3105,3105,1542,1871,1441,1545,789,389,66]⟩]
private theorem _H41:FQ.allOkW 0 _L41=true:=by decide +kernel
private theorem _c41 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L41 i).rs:=FQ.applyCW e 0 _L41 _H41 i
private abbrev _L42:List FQ.C:=[⟨[_r1,_rH,_ra,_rL,_rf,_rD,_rb,_rj,_rm,_rcI,_rn,_rW],[1,526,1319,24,263,24,514,999,515,653,796,22]⟩,⟨[_r1,_rH,_ra,_rf,_r0,_rb,_rj,_rm,_rn,_rc,_rh],[3,1578,3280,789,1234,1542,1441,1545,1082,389,66]⟩,⟨[_r1,_ra,_rb,_rp,_rd,_rm,_rx,_rn,_rc,_rh],[3,1839,1542,1441,789,311,1234,1871,389,66]⟩,⟨[_r1,_ra,_rb,_rg,_rB,_rE,_rd,_rm,_rx,_rh],[1,2001,514,999,883,389,263,363,152,22]⟩,⟨[_r1,_ra,_rL,_rs,_rb,_rg,_rd,_rm,_rn,_rc,_rh],[3,3280,1234,1234,1542,1441,789,1545,1871,389,66]⟩,⟨[_rt,_rL,_rD,_rg,_ru,_rch],[1,1,1,1,1,1]⟩,⟨[_r1,_ra,_rk,_r8,_rb,_ru,_rp,_rd,_rB,_rm,_rh],[1,613,152,152,514,389,999,263,494,363,22]⟩,⟨[_r1,_ra,_rL,_rD,_rb,_rp,_rd,_rE,_rm,_rcn,_rW],[1,320,24,24,514,999,263,653,515,1059,22]⟩,⟨[_r1,_ra,_rk,_r8,_rb,_ru,_rp,_rd,_rcq,_rm,_rh],[1,119,152,152,514,883,999,263,494,363,22]⟩,⟨[_r1,_rL,_rD,_rb,_rg,_ru,_rd,_rch,_rm,_rcn,_rh],[1,1460,1460,514,999,2001,263,1612,515,494,22]⟩,⟨[_r1,_ra,_rL,_rD,_rb,_rp,_rd,_rm,_rcI,_rn,_rW],[1,320,24,24,514,999,263,515,653,1059,22]⟩,⟨[_r1,_rk,_r8,_rb,_ru,_rp,_rd,_rcg,_rm,_rcG,_rh],[1,152,152,514,1002,999,263,119,363,613,22]⟩,⟨[_r1,_rk,_r8,_rb,_ru,_rp,_rd,_rm,_rC,_rn,_rh],[1,152,152,514,389,999,263,363,613,494,22]⟩,⟨[_r1,_ra,_rk,_r8,_rb,_ru,_rp,_rd,_rB,_rm,_rb8],[1,613,152,152,514,389,999,263,494,363,22]⟩,⟨[_r1,_ra,_rb,_rp,_rd,_rE,_rm,_rb8,_rcn,_rW],[1,413,514,999,263,617,515,3,1035,19]⟩,⟨[_r1,_ra,_rk,_r8,_rb,_ru,_rp,_rd,_rcq,_rm,_rb8],[1,119,152,152,514,883,999,263,494,363,22]⟩,⟨[_r1,_rL,_rD,_rb,_rg,_ru,_rd,_rch,_rm,_rb8,_rcn],[1,1460,1460,514,999,2001,263,1612,515,22,494]⟩,⟨[_r1,_rk,_r8,_rb,_ru,_rp,_rd,_rcg,_rm,_rb8,_rcG],[1,152,152,514,1002,999,263,119,363,22,613]⟩,⟨[_r1,_rk,_r8,_rb,_ru,_rp,_rd,_rm,_rb8,_rC,_rn],[1,152,152,514,389,999,263,363,22,613,494]⟩,⟨[_r1,_ra,_rL,_rD,_rb,_ru,_rp,_rd,_rm,_rey,_rn],[1,173,288,288,514,829,999,263,515,22,494]⟩,⟨[_r1,_ra,_rL,_rD,_rb,_rg,_rB,_rE,_rd,_rm,_rW],[1,1319,24,24,514,999,1059,653,263,515,22]⟩,⟨[_r1,_ra,_r0,_rb,_ru,_rp,_rd,_rm,_rn,_rh],[1,613,152,514,389,999,263,515,494,22]⟩,⟨[_r1,_ra,_r0,_rb,_rg,_rB,_rE,_rd,_rm,_rh],[1,2001,152,514,999,883,389,263,515,22]⟩,⟨[_r1,_rH,_ra,_rf,_rb,_rl,_ri,_rx,_rn,_rc,_rh],[4,2104,1011,1052,2056,1441,546,1514,482,999,88]⟩,⟨[_r1,_rcv,_ra,_rk,_r8,_rf,_rb,_rl,_ri,_ro,_rc,_rh],[4,2104,529,1032,1032,1052,2056,1923,1028,482,999,88]⟩,⟨[_r1,_rH,_ra,_rL,_rf,_rD,_rb,_ru,_rj,_ri,_rn,_rh],[1,526,1612,878,263,878,514,389,999,515,231,22]⟩,⟨[_r1,_rH,_ra,_rf,_rU,_rb,_rl,_ri,_ro,_rc,_rh],[4,2104,529,1052,1032,2056,1923,2060,482,999,88]⟩,⟨[_r1,_ra,_rb,_rl,_rd,_ri,_rx,_rn,_rc,_rh],[4,1011,2056,1441,1052,546,1514,1534,999,88]⟩,⟨[_r1,_rS,_rL,_rs,_rb,_rl,_rd,_ri,_ro,_rc,_rh],[4,523,20,20,2056,2975,1052,2060,1534,999,88]⟩,⟨[_r1,_rC,_rL,_rs,_rb,_rg,_rl,_rd,_ri,_ro,_rh],[1,1118,5,5,514,999,494,263,515,883,22]⟩,⟨[_r1,_ra,_rL,_rD,_rb,_rg,_ru,_rl,_rd,_ri,_rh],[1,1118,878,878,514,999,883,494,263,515,22]⟩,⟨[_r1,_rU,_rb,_rl,_rd,_ri,_rn,_ro,_rc,_rh],[4,503,2056,2452,1052,2060,523,1011,999,88]⟩]
private theorem _H42:FQ.allOkW 0 _L42=true:=by decide +kernel
private theorem _c42 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L42 i).rs:=FQ.applyCW e 0 _L42 _H42 i
private abbrev _L43:List FQ.C:=[⟨[_r1,_rcv,_ra,_rk,_r8,_rf,_rb,_rq,_rj,_ri,_rc,_rh],[3,1578,3280,774,774,789,1542,1082,1441,771,389,66]⟩,⟨[_r1,_rH,_ra,_rf,_rU,_rb,_rq,_rj,_ri,_rc,_rh],[3,1578,3280,789,774,1542,1082,1441,1545,389,66]⟩,⟨[_r1,_ra,_rb,_rq,_rp,_rd,_ri,_rn,_rc,_rh],[3,1839,1542,1856,1441,789,1545,15,389,66]⟩,⟨[_r1,_ra,_rb,_rg,_rq,_rB,_rd,_rx,_rc,_rh],[3,3280,1542,1441,311,1560,789,1545,389,66]⟩,⟨[_r1,_ra,_rL,_rs,_rb,_rq,_rp,_rd,_ri,_rc,_rh],[3,1839,15,15,1542,1871,1441,789,1545,389,66]⟩,⟨[_r1,_ra,_rL,_rs,_rb,_rq,_rl,_rd,_ri,_rc,_rh],[4,1011,20,20,2056,1534,1441,1052,2060,999,88]⟩,⟨[_r1,_ra,_rL,_rs,_rb,_rg,_r6,_rd,_ri,_rc,_rh],[3,3280,15,15,1542,1441,1871,789,1545,389,66]⟩,⟨[_r1,_ra,_rL,_rD,_rb,_rg,_rB,_rE,_rd,_ri,_rh],[1,2001,878,878,514,999,883,389,263,515,22]⟩,⟨[_r1,_ra,_rU,_rb,_rg,_rB,_rE,_rd,_ri,_rh],[1,2001,878,514,999,883,389,263,515,22]⟩,⟨[_r1,_ra,_rk,_rL,_rr,_rz,_rbM,_rbN,_re,_rc,_rh],[2,915,1030,1554,323,546,729,311,1072,363,44]⟩,⟨[_r1,_rk,_rL,_rr,_rg,_rc9,_re,_ro,_rc,_rW,_rh],[59,30385,217887,31034,36997,30680,15517,18349,5486,988,310]⟩,⟨[_r1,_r3,_ra,_rL,_rr,_rO,_rV,_rp,_rn,_rc,_rh],[3,789,294,24,3,311,1545,1441,326,389,66]⟩,⟨[_r1,_rR,_ra,_rL,_rr,_rbt,_rV,_rp,_re,_rc,_rh],[1,326,424,8,1,5,515,915,263,21,22]⟩,⟨[_r1,_rcM,_rC,_rL,_rr,_rbt,_rV,_rp,_re,_rc,_rh],[1,326,424,8,1,5,515,915,263,21,22]⟩,⟨[_r1,_rbm,_rbi,_ra,_rL,_rf,_rr,_rO,_rV,_re,_rc,_rh],[3,652,1441,294,24,326,3,311,1545,463,389,66]⟩,⟨[_r1,_rbm,_rca,_rdJ,_ra,_rL,_rf,_rr,_rz,_rbt,_rcL,_re,_rh],[1,988,389,2060,1002,8,494,1,999,26,515,768,22]⟩,⟨[_r1,_rcv,(_t _v25 (_k 2)),_ra,_rL,_rf,_rr,_rg,_rz,_rO,_rcL,_rc,_rh],[3,3742,6180,2198,24,1871,3,359,1082,311,1545,389,66]⟩,⟨[_r1,(_l (_k 2) _v25),_ra,_rL,_rr,_rg,_rO,_rV,_rda,_re,_rc,_rh],[3,1304,1409,24,3,1441,311,1871,326,789,389,66]⟩,⟨[_r1,_rC,_rL,_rr,_rg,_rO,_rV,_rB,_re,_rc,_rh],[3,1735,24,3,1441,311,1545,326,789,389,66]⟩,⟨[_r1,_ra,_rG,_rL,_rr,_ry,_rM,_rQ,_rx,_re,_rc,_rh],[4,1202,1250,1280,160,1250,273,71,2060,910,726,88]⟩,⟨[_r1,_rb1,_r3,_ra,_rt,_rG,_rk,_rL,_rr,_ry,_rb2,_rc,_rh],[5,5832,1315,1194,93,1871,2575,6801,1172,1871,729,1272,110]⟩,⟨[_r1,_rb1,_rdK,_ra,_rG,_rk,_r8,_rf,_ry,_rp,_rb2,_re,_rc,_rh],[3,1624,1172,1068,771,1545,1545,586,771,413,203,203,646,66]⟩,⟨[_r1,_rb1,_rdK,_ra,_rk,_rf,_rr,_rg,_ry,_rbq,_rb2,_re,_rc,_rh],[16,11408,4534,6697,8240,2267,1030,1516,4627,4627,1426,1941,3617,352]⟩,⟨[_r1,_rb1,_rC,_rt,_rG,_rk,_rL,_rr,_ry,_rb2,_re,_rc,_rh],[5,5832,1194,93,1871,2575,6801,1172,1871,729,1315,1272,110]⟩,⟨[_r1,_rcT,_rdd,_rb3,_ra,_rk,_r8,_rf,_rbZ,_rz,_rQ,_rp,_rh],[5,4992,1815,85568,4880,2575,2575,2496,2674,1233,26,3762,110]⟩,⟨[_r1,_rbW,_ra,_rG,_rk,_r8,_rbO,_ry,_rM,_rQ,_re,_rc,_rh],[4,5120,1202,1250,2060,2060,160,1250,273,71,910,726,88]⟩,⟨[_r1,_rcT,_rdd,_rbi,_rb3,_ra,_rk,_r8,_rf,_rbZ,_rz,_rb4,_rb5,_rh],[1,1092,363,716,18112,1002,515,515,546,566,283,26,26,22]⟩,⟨[_r1,_rbi,_rbW,_ra,_rk,_r8,_rbO,_ry,_rQ,_rbq,_re,_rc,_rh],[2,546,2560,510,1030,1030,80,716,81,716,364,363,44]⟩,⟨[_r1,_rcN,_rbx,_rb3,_ra,_rk,_r8,_rcw,_rbZ,_ry,_rM,_rbq,_re,_rh],[1,1452,697,14208,578,515,515,363,444,35,424,35,263,22]⟩,⟨[_r1,_rbx,_rbW,_ra,_rk,_r8,_rbO,_ry,_rM,_rbq,_re,_rc,_rh],[2,426,2560,672,1030,1030,80,554,243,554,526,363,44]⟩,⟨[_r1,_rcN,_rC,_rb3,_rt,_rG,_rk,_r8,_rcw,_rbZ,_ry,_rM,_re,_rh],[1,1452,578,14208,697,35,515,515,363,444,35,424,263,22]⟩,⟨[_r1,_rC,_rbW,_rt,_rG,_rk,_r8,_rbO,_ry,_rM,_re,_rc,_rh],[2,672,2560,426,554,1030,1030,80,554,243,526,363,44]⟩]
private theorem _H43:FQ.allOkW 0 _L43=true:=by decide +kernel
private theorem _c43 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L43 i).rs:=FQ.applyCW e 0 _L43 _H43 i
private abbrev _L44:List FQ.C:=[⟨[_r7,_rH,_ra,_rf,_rb,_rl,_rj,_rx,_rn,_rc,_rh],[1,46430,73486,_wv,_wz,13356,25903,_wH,19353,17473,521]⟩,⟨[_r7,_rF,_rs,_rb,_rl,_rj,_rm,_re,_ro,_rc,_rh],[5,425655,425655,212810,310538,5843,212815,116075,151004,118283,2605]⟩,⟨[_r7,_ra,_rk,_rbc,_rb,_ru,_rj,_rB,_rm,_re,_rW],[1,134331,3449,3449,_wz,45315,_wF,36367,39114,_wv,521]⟩,⟨[_r7,_ra,_rk,_rbc,_rb,_rj,_rE,_rm,_rcn,_re,_rW],[1,179646,3449,3449,_wz,_wF,45315,39114,81682,_wv,521]⟩,⟨[_r7,_ra,_rk,_rbc,_rb,_ru,_rj,_rcq,_rm,_re,_rW],[1,97964,3449,3449,_wz,81682,_wF,36367,39114,_wv,521]⟩,⟨[_r7,_rH,_ra,_rF,_rf,_rD,_rb,_ru,_rj,_rm,_rey,_rn],[1,46430,146314,2803,_wv,2803,_wz,49483,_wF,_wH,521,15236]⟩,⟨[_r7,_rH,_ra,_rf,_r0,_rb,_rl,_rm,_rn,_rc,_rh],[4,185720,112623,92860,222058,170248,131133,170252,25606,_wF,2084]⟩,⟨[_r7,_rH,_ra,_rf,_rb,_rj,_rm,_rx,_rn,_rc,_rh],[1,46430,104650,_wv,_wz,43711,8904,33659,28257,13021,521]⟩,⟨[_r7,_ra,_rF,_rs,_rb,_rq,_rj,_rm,_re,_rc,_rh],[1,104650,85131,85131,_wz,51472,43711,_wH,_wv,13021,521]⟩,⟨[_r7,_rH,_ra,_rk,_rbc,_rf,_rb,_rj,_rm,_rcI,_rn,_rW],[1,46430,179646,3449,3449,_wv,_wz,_wF,39114,45315,58467,521]⟩,⟨[_r7,_rH,_ra,_rf,_r0,_rb,_rj,_rm,_rn,_rc,_rh],[1,46430,104650,_wv,33659,_wz,43711,_wH,28257,13021,521]⟩,⟨[_r7,_ra,_rb,_rp,_rd,_rm,_rx,_rn,_rc,_rh],[1,60939,_wz,43711,_wv,8904,33659,51472,13021,521]⟩,⟨[_r7,_ra,_rb,_rg,_rB,_rE,_rd,_rm,_rx,_rh],[1,195797,_wz,_wF,77514,39063,_wv,34946,7617,521]⟩,⟨[_r7,_ra,_rF,_rs,_rb,_rg,_rd,_rm,_rn,_ro,_rh],[1,156734,46680,46680,_wz,_wF,_wv,_wH,38451,39063,521]⟩,⟨[_rt,_rF,_rD,_rg,_ru,_rch],[1,1,1,1,1,1]⟩,⟨[_r7,_ra,_rk,_rbc,_rb,_ru,_rp,_rd,_rB,_rm,_rW],[1,38536,3449,3449,_wz,45315,_wF,_wv,36367,39114,521]⟩,⟨[_r7,_ra,_rk,_rbc,_rb,_rp,_rd,_rE,_rm,_rcn,_rW],[1,83851,3449,3449,_wz,_wF,_wv,45315,39114,81682,521]⟩,⟨[_r7,_ra,_rk,_rbc,_rb,_ru,_rp,_rd,_rcq,_rm,_rW],[1,2169,3449,3449,_wz,81682,_wF,_wv,36367,39114,521]⟩,⟨[_r7,_ra,_rk,_rbc,_rb,_rp,_rd,_rm,_rcI,_rn,_rW],[1,83851,3449,3449,_wz,_wF,_wv,39114,45315,81682,521]⟩,⟨[_r7,_rk,_rbc,_rb,_ru,_rp,_rd,_rcg,_rm,_rcG,_rh],[1,7617,7617,_wz,100002,_wF,_wv,22488,34946,60939,521]⟩,⟨[_r7,_rk,_rbc,_rb,_ru,_rp,_rd,_rm,_rC,_rn,_rh],[1,7617,7617,_wz,39063,_wF,_wv,34946,60939,38451,521]⟩,⟨[_r7,_rk,_rbc,_rb,_ru,_rp,_rd,_rcg,_rm,_rb8,_rcG],[1,7617,7617,_wz,100002,_wF,_wv,22488,34946,521,60939]⟩,⟨[_r7,_rk,_rbc,_rb,_ru,_rp,_rd,_rm,_rb8,_rC,_rn],[1,7617,7617,_wz,39063,_wF,_wv,34946,521,60939,38451]⟩,⟨[_r7,_ra,_rF,_rD,_rb,_ru,_rp,_rd,_rm,_rey,_rn],[1,50519,2803,2803,_wz,49483,_wF,_wv,_wH,521,38451]⟩,⟨[_r7,_ra,_rk,_rbc,_rb,_rg,_rB,_rE,_rd,_rm,_rW],[1,179646,3449,3449,_wz,_wF,81682,45315,_wv,39114,521]⟩,⟨[_r7,_ra,_r0,_rb,_ru,_rp,_rd,_rm,_rn,_rh],[1,60939,7617,_wz,39063,_wF,_wv,_wH,38451,521]⟩,⟨[_r7,_ra,_r0,_rb,_rg,_rB,_rE,_rd,_rm,_rh],[1,195797,7617,_wz,_wF,77514,39063,_wv,_wH,521]⟩,⟨[_r7,_rH,_ra,_rf,_rb,_rl,_ri,_rx,_ro,_rc,_rh],[4,185720,87017,92860,170248,156739,77412,92840,25606,_wF,2084]⟩,⟨[_r7,_rcc,_ra,_rk,_rbc,_rf,_rb,_rl,_ri,_ro,_rc,_rh],[4,185720,87017,92840,92840,92860,170248,156739,77412,25606,_wF,2084]⟩,⟨[_r7,_ra,_rF,_rD,_rb,_ru,_rj,_ri,_re,_rn,_rW],[1,134331,81677,81677,_wz,45315,_wF,_wH,_wv,36367,521]⟩,⟨[_r7,_rH,_ra,_rf,_rU,_rb,_rl,_ri,_ro,_rc,_rh],[4,185720,87017,92860,92840,170248,156739,170252,25606,_wF,2084]⟩,⟨[_r7,_rb,_rl,_rd,_ri,_rx,_rn,_ro,_rc,_rh],[4,170248,243756,92860,164429,5823,5843,112623,_wF,2084]⟩]
private theorem _H44:FQ.allOkW 0 _L44=true:=by decide +kernel
private theorem _c44 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L44 i).rs:=FQ.applyCW e 0 _L44 _H44 i
private abbrev _L45:List FQ.C:=[⟨[_r7,_rS,_rF,_rs,_rb,_rl,_rd,_ri,_ro,_rc,_rh],[4,5843,20,20,170248,249599,92860,170252,118466,_wF,2084]⟩,⟨[_r7,_rC,_rF,_rs,_rb,_rg,_rl,_rd,_ri,_ro,_rh],[1,118283,5,5,_wz,_wF,38451,_wv,_wH,77514,521]⟩,⟨[_r7,_ra,_rF,_rD,_rb,_rg,_ru,_rl,_rd,_ri,_rW],[1,97964,81677,81677,_wz,_wF,81682,36367,_wv,_wH,521]⟩,⟨[_r7,_rU,_rb,_rl,_rd,_ri,_rn,_ro,_rc,_rh],[4,5823,170248,243756,92860,170252,5843,112623,_wF,2084]⟩,⟨[_r7,_rH,_ra,_rf,_rb,_rq,_rj,_ri,_rx,_rc,_rh],[1,46430,104650,_wv,_wz,28257,43711,19353,23210,13021,521]⟩,⟨[_r7,_rcc,_ra,_rk,_rbc,_rf,_rb,_rq,_rj,_ri,_rc,_rh],[1,46430,104650,23210,23210,_wv,_wz,28257,43711,19353,13021,521]⟩,⟨[_r7,_rH,_ra,_rf,_rU,_rb,_rq,_rj,_ri,_rc,_rh],[1,46430,104650,_wv,23210,_wz,28257,43711,_wH,13021,521]⟩,⟨[_r7,_ra,_rb,_rq,_rp,_rd,_ri,_rn,_rc,_rh],[1,60939,_wz,51467,43711,_wv,_wH,5,13021,521]⟩,⟨[_r7,_ra,_rb,_rg,_rq,_rB,_rd,_rx,_rc,_rh],[1,104650,_wz,43711,8904,42568,_wv,_wH,13021,521]⟩,⟨[_r7,_ra,_rF,_rs,_rb,_rq,_rp,_rd,_ri,_rc,_rh],[1,60939,5,5,_wz,51472,43711,_wv,_wH,13021,521]⟩,⟨[_r7,_ra,_rF,_rs,_rb,_rq,_rl,_rd,_ri,_rc,_rh],[4,112623,20,20,170248,118466,131133,92860,170252,_wF,2084]⟩,⟨[_r7,_ra,_rF,_rs,_rb,_rg,_r6,_rd,_ri,_rc,_rh],[1,104650,5,5,_wz,43711,51472,_wv,_wH,13021,521]⟩,⟨[_r7,_ra,_rF,_rD,_rb,_rg,_rB,_rE,_rd,_ri,_rW],[1,179646,81677,81677,_wz,_wF,81682,45315,_wv,_wH,521]⟩,⟨[_r7,_ra,_rU,_rb,_rg,_rB,_rE,_rd,_ri,_rh],[1,195797,77509,_wz,_wF,77514,39063,_wv,_wH,521]⟩,⟨[_r7,_ra,_rk,_rF,_rr,_rz,_rbM,_rbN,_re,_rc,_rW],[1,25180,_wH,64333,13362,17567,29212,13356,40782,19557,521]⟩,⟨[_r7,_rk,_rF,_rr,_rg,_rz,_rc9,_re,_ro,_rc,_rW],[1,_wH,298029,42574,4032,66959,42568,90174,26712,6201,521]⟩,⟨[_r7,_r3,_ra,_rF,_rr,_rO,_rV,_rp,_rn,_rc,_rh],[1,_wv,18376,8,1,8904,_wH,43711,8909,13021,521]⟩,⟨[_r7,_rR,_ra,_rF,_rr,_rbt,_rV,_rp,_re,_rc,_rh],[1,26727,45103,8,1,5,_wH,79347,_wv,4112,521]⟩,⟨[_r7,_rH,_rC,_rF,_rf,_rr,_rO,_rV,_rp,_re,_rc,_rh],[1,17818,18376,8,8909,1,8904,_wH,43711,14306,13021,521]⟩,⟨[_r7,_rbm,_rbi,_ra,_rF,_rf,_rr,_rO,_rV,_re,_rc,_rh],[1,17818,43711,18376,8,8909,1,8904,_wH,14306,13021,521]⟩,⟨[_r7,_rbm,_rca,_rcZ,_ra,_rF,_rf,_rr,_rg,_rz,_rbt,_rcH,_rh],[1,76902,39063,340504,180561,8,38451,1,80559,15236,4117,_wH,521]⟩,⟨[_r7,_rcR,_ra,_rF,_rr,_rg,_rO,_rV,_rcB,_re,_rc,_rh],[1,71272,53178,8,1,43711,8904,51472,8909,_wv,13021,521]⟩,⟨[_r7,_rC,_rF,_rr,_rg,_rO,_rV,_rB,_re,_rc,_rh],[1,62087,8,1,43711,8904,_wH,8909,_wv,13021,521]⟩,⟨[_r7,_ra,_rG,_rF,_rr,_ry,_rM,_rQ,_rx,_re,_rc,_rh],[36,1284166,909638,1043904,130488,909638,233127,39139,1532268,757462,629028,18756]⟩,⟨[_r7,_rcC,_ra,_rG,_rk,_rF,_rr,_rg,_ry,_rcD,_re,_rc,_rh],[5,934784,162946,154416,212815,555361,96022,12667,154416,58424,116075,116577,2605]⟩,⟨[_r7,_rcE,_rdN,(_t _v20 (_k 12)),_ra,_rG,_rk,_rbc,_rA,_ren,_ry,_rp,_re,_rh],[1,8222,60344,203184,100002,21281,_wH,_wH,4111,25398,21281,_wF,27326,521]⟩,⟨[_r7,_rcE,(_l (_k 12) _v20),_rG,_rk,_rbc,_rA,_rbI,_ry,_rM,_rQ,_re,_rW,_rh],[68,9422712,20324288,3261234,2894284,2894284,4711356,2540536,3261234,1628515,907063,4475850,20526,14902]⟩,⟨[_r7,_rbX,_rcs,_rbB,_ra,_rk,_rbc,_rf,_rbI,_rbC,_rz,_rQ,_rp,_rh],[5,1397840,462636,23619968,304695,212815,212815,231318,174730,369062,193369,39063,285606,2605]⟩,⟨[_r7,_rbR,_ra,_rG,_rk,_rbc,_rbS,_ry,_rM,_rQ,_re,_rc,_rh],[36,8351232,1284166,909638,1532268,1532268,130488,909638,233127,39139,757462,629028,18756]⟩,⟨[_r7,_rbX,_rcs,_rbB,_ra,_rk,_rbc,_rf,_rbI,_rbC,_rz,_rb4,_rb5,_rW,_rh],[20,5747072,4760400,158217728,1924617,851260,851260,2380200,718384,2472152,1915900,810456,810456,2433,7987]⟩,⟨[_r7,_rbR,_ra,_rk,_rbc,_rbS,_ry,_rM,_rQ,_rbq,_re,_rc,_rh],[36,8351232,1284166,1532268,1532268,130488,909638,233127,39139,909638,757462,629028,18756]⟩,⟨[_r7,_rbX,_rC,_rbB,_rt,_rk,_rbc,_rbI,_rbC,_rM,_rQ,_re,_rh],[1,279568,60939,2750080,58417,_wH,_wH,34946,42970,38553,102,23011,521]⟩]
private theorem _H45:FQ.allOkW 0 _L45=true:=by decide +kernel
private theorem _c45 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L45 i).rs:=FQ.applyCW e 0 _L45 _H45 i
private abbrev _L46:List FQ.C:=[⟨[_r7,_rC,_rbR,_rG,_rk,_rbc,_rbS,_ry,_rM,_rQ,_re,_rc,_rh],[36,1284166,8351232,909638,1532268,1532268,130488,909638,233127,39139,757462,629028,18756]⟩]
private theorem _H46:FQ.allOkW 0 _L46=true:=by decide +kernel
private theorem _c46 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L46 i).rs:=FQ.applyCW e 0 _L46 _H46 i
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
private theorem _elEq {a b : ℤ} (h : a = b) : b <= a /\ a <= b := ⟨h.ge, h.le⟩
private theorem _elEq' {a b : ℤ} (h : a = b) : a <= b /\ b <= a := ⟨h.le, h.ge⟩
private theorem _elMod2 {x : ℤ} (h : x % 2 = 0) : x <= 2 * (x / 2) /\ 2 * (x / 2) <= x := by omega
private theorem _elKI {k i : ℤ} (h : -i <= k) : 0 <= k + i := by omega
private theorem _elSO {v i b k w : ℤ} (so : 4 * v - 3 * i + b <= 2 * k - w) (bn : 0 <= b) :
    4 * v - 3 * i <= 2 * k - w := by omega
private theorem _elVE {i v e : ℤ} (ii : 0 <= i) (iv : i + v <= 1) (vn : 0 <= v) (en : 0 <= e)
    (ve : v = 1 -> e = 1) : v <= e := by omega
private theorem _elZL {k r w d : ℤ} (zl : -(k - r + w) <= d \/ k - r + w <= d) :
    r - k - w <= d \/ k - r + w <= d := by omega
private theorem _elZ3a {i v r w k : ℤ} (ii : 0 <= i) (iv : i + v <= 1) (vn : 0 <= v)
    (z3 : v = 1 -> 2 <= r /\ w <= 0 /\ (w < 0 -> 1 - w <= k)) : v <= 0 \/ 2 <= r /\ w <= 0 := by omega
private theorem _elZ3b {i v r w k : ℤ} (ii : 0 <= i) (iv : i + v <= 1) (vn : 0 <= v)
    (z3 : v = 1 -> 2 <= r /\ w <= 0 /\ (w < 0 -> 1 - w <= k)) : v <= 0 \/ 0 <= w \/ 1 - w <= k := by omega
private theorem _elVR {i v r : ℤ} (ii : 0 <= i) (iv : i + v <= 1) (vn : 0 <= v)
    (vr : v = 1 -> 2 <= r) : v <= 0 \/ 2 <= r := by omega
private theorem _elVA {i v a : ℤ} (ii : 0 <= i) (iv : i + v <= 1) (vn : 0 <= v)
    (va : v = 1 -> a = 1) : v <= 0 \/ a <= 1 /\ 1 <= a := by omega
private theorem _elDvd2 {a c : ℤ} (h : 2 * c ∣ a) : a <= 2 * c * (a / (2 * c)) /\ 2 * c * (a / (2 * c)) <= a := by
  have := Int.mul_ediv_cancel' h; omega
private theorem _elStp {t h : ℤ} (s : t <= -h \/ h <= t \/ t = 0) :
    t <= -h \/ h <= t \/ t <= 0 /\ 0 <= t := by
  rcases s with h1 | h2 | h3
  . exact Or.inl h1
  . exact Or.inr (Or.inl h2)
  . exact Or.inr (Or.inr ⟨h3.le, h3.ge⟩)
private theorem _elHB {i v : ℤ} (ii : 0 <= i) (iv : i + v <= 1) (vn : 0 <= v) :
    i = 0 /\ v = 0 \/ i = 0 /\ v = 1 \/ i = 1 /\ v = 0 := by omega
private theorem _elHE {e : ℤ} (en : 0 <= e) (eu : e <= 1) : e = 0 \/ e = 1 := by omega
private theorem _elND {i v e : ℤ} (ii : 0 <= i) (iv : i + v <= 1) (vn : 0 <= v) (en : 0 <= e) (eu : e <= 1)
    (nd : i = 1 \/ v = 1 -> e = 0) : i + v <= 0 \/ e <= 0 := by omega
private theorem _elSH {r w k : ℤ} (sh : r = 1 -> w = 1 -> k <= 1) :
    r <= 0 \/ 2 <= r \/ w <= 0 \/ 2 <= w \/ k <= 1 := by omega
private theorem _elZero {k w : ℤ} (z : w < 0 -> -w <= k) : 0 <= w \/ -w <= k := by omega
private theorem _elPar {d t h c : ℤ} (p : d < 0 -> 2 * h ∣ t - h) (hc : h = c) :
    0 <= d \/ t - c <= 2 * c * ((t - c) / (2 * c)) /\ 2 * c * ((t - c) / (2 * c)) <= t - c := by
  rw [hc] at p; by_cases hd : d < 0
  . exact Or.inr (_elDvd2 (p hd))
  . exact Or.inl (Int.not_lt.mp hd)
private theorem _elMov {d t h : ℤ} (m : d < 0 -> t <= -3 * h \/ 3 * h <= t \/ t = h \/ t = -h) :
    0 <= d \/ t <= -3 * h \/ 3 * h <= t \/ t <= h /\ h <= t \/ t <= -h /\ -h <= t := by
  by_cases hd : d < 0
  . rcases m hd with h1 | h2 | h3 | h4
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Or.inl h2))
    . exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h3.le, h3.ge⟩)))
    . exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h4.le, h4.ge⟩)))
  . exact Or.inl (Int.not_lt.mp hd)
private theorem u4V {j l:ℕ} {i b v k r e w g a z u n D:ℤ}
 (ft:Frame j l i b v k r e w g a z u n D) (lj:l+3<=j) :
 let h:ℤ:=2^l
 let d:=h*D
 let t:=k-r+w
 0<h /\ -h<=d /\ 8*h∣g /\ h∣d /\ h∣t /\
 (t<= -h \/ h<=t \/ t=0) /\ (d<0 -> (t<= -3*h \/ 3*h<=t \/ t=h \/ t= -h) /\ 2*h∣t-h) := by
 let h:ℤ:=2^l
 have hp:0<h:=by unfold h;positivity
 have hd:8*h∣(2:ℤ)^j:=by
   change (2:ℤ)^3*2^l ∣ _
   rw [mul_comm,<-pow_add];exact pow_dvd_pow _ lj
 have zz:h∣z:=(show h∣8*h from dvd_mul_left _ _).trans (hd.trans ft.zd)
 obtain ⟨v₀,hz⟩:=zz
 have hc:h*(u-v₀)=k-r+w:=by rw[mul_sub,<-hz];have ho:=ft.ord;change h*u=_ at ho;omega
 have lo : -h <= h*D := by
  have h₁:D>= -1:=by have:=ft.lo;omega
  simpa only[mul_neg_one] using mul_le_mul_of_nonneg_left h₁ hp.le
 refine ⟨hp,lo,hd.trans ft.gd,dvd_mul_right _ _,⟨u-v₀,hc.symm⟩,?_,?_⟩
 .rw [<-hc]
  rcases lt_trichotomy (u-v₀) 0 with h0|h0|h0
  .left; simpa only[mul_neg_one] using mul_le_mul_of_nonneg_left (show u-v₀<= -1 by omega) hp.le
  .right;right;rw[h0,mul_zero]
  .right;left;simpa only[mul_one] using mul_le_mul_of_nonneg_left (show 1<=u-v₀ by omega) hp.le
 .intro neg
  have nd:D<0:=lt_of_not_ge (fun dn=>not_lt.mpr (mul_nonneg hp.le dn) neg)
  have hmod:u%2=1:=by have:=ft.lo;omega
  obtain ⟨b₀,hb⟩:=hd.trans ft.zd
  have ev:v₀=8*b₀:=by apply mul_left_cancel₀ hp.ne';rw [<-hz,hb,mul_assoc, mul_left_comm]
  rw [<-hc]
  constructor
  .rcases (show u-v₀<= -3 \/ 3<=u-v₀ \/ u-v₀=1 \/ u-v₀= -1 by omega) with h0|h0|h0|h0
   .left;simpa only[mul_comm h (-3)] using mul_le_mul_of_nonneg_left h0 hp.le
   .right;left;simpa only[mul_comm h 3] using mul_le_mul_of_nonneg_left h0 hp.le
   .right;right;left;rw[h0,mul_one]
   .right;right;right;rw[h0,mul_neg_one]
  .have he:2∣u-v₀-1:=by omega
   rw[mul_comm 2]
   simpa only[mul_sub,mul_one] using mul_dvd_mul_left h he
def uAUr : ueU := ⟨3,10,0,2,-10,14,0,10,0⟩
theorem uCVQ {j l:ℕ} (lj:l+3<=j) (hl:l=6) : uAUr.Good72 1 j l := by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:64∣(2:ℤ)^l:=show (2:ℤ)^6∣2^l from pow_dvd_pow _ (by omega)
 have gd:512∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g -> 8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0) := (ng hn).1
 have lh:(2:ℤ)^l=64:=by rw[hl];decide
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd gg pd
 simp only [ueU.value,uAUr,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false, if_false]
  omega
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .omega
 .omega
 .omega
def uAA9 : ueU := ⟨13,13,15,-2,-13,28,-50,13,0⟩
theorem uA8S {j l:ℕ} (lj:l+3<=j) (hl:l=2 \/ l=3) : uAA9.Good72 0 j l := by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:4∣(2:ℤ)^l:=show (2:ℤ)^2∣2^l from pow_dvd_pow _ (by omega)
 have gd:32∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g -> 8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0) := (ng hn).1
 have lh:(2:ℤ)^l=4 \/ (2:ℤ)^l=8:=by rcases hl with rfl|rfl <;> decide
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd gg pd
 simp only [ueU.value,uAA9,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false, if_false]
  omega
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .omega
 .have hb74:i=0 /\ v=0 \/ i=0 /\ v=1 \/ i=1 /\ v=0:=_elHB ii iv vn
  have he74:e=0 \/ e=1:=_elHE en eu
  rcases hb74 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases he74 with rfl|rfl <;> first | omega | grind -ring (liaSteps := 2400)
 .omega
def uABA : ueU := ⟨14,14,-15,-3,-13,17,-56,14,0⟩
theorem uA8T {j l:ℕ} (lj:l+3<=j) (hl:l=2 \/ l=3) : uABA.Good72 0 j l := by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:4∣(2:ℤ)^l:=show (2:ℤ)^2∣2^l from pow_dvd_pow _ (by omega)
 have gd:32∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g -> 8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0) := (ng hn).1
 have lh:(2:ℤ)^l=4 \/ (2:ℤ)^l=8:=by rcases hl with rfl|rfl <;> decide
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd gg pd
 simp only [ueU.value,uABA,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false, if_false]
  have hb74:i=0 /\ v=0 \/ i=0 /\ v=1 \/ i=1 /\ v=0:=_elHB ii iv vn
  have he74:e=0 \/ e=1:=_elHE en eu
  rcases hb74 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases he74 with rfl|rfl <;> first | omega | (have hw : w<=0 \/ 1<=w:=(by omega); rcases hw with hw|hw <;> by_cases ht:r<=3 <;> omega)
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .omega
 .have hb74:i=0 /\ v=0 \/ i=0 /\ v=1 \/ i=1 /\ v=0:=_elHB ii iv vn
  have he74:e=0 \/ e=1:=_elHE en eu
  rcases hb74 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases he74 with rfl|rfl <;> first | omega | grind -ring (liaSteps := 2400)
 .have hb74:i=0 /\ v=0 \/ i=0 /\ v=1 \/ i=1 /\ v=0:=_elHB ii iv vn
  have he74:e=0 \/ e=1:=_elHE en eu
  have hgg : g=32 \/ g=64 \/ g>=96:=(by clear * - gd ge;omega)
  have pp : (2:ℤ)^l=8 -> 8∣k-r+w:=by intro h8; rw[<-h8];exact tt
  clear * - hb74 he74 hgg an so wm wv wp va ve bn bi er td lo lh upp floor pos pp
  rcases hb74 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases he74 with rfl|rfl <;> rcases hgg with gg|gg|gg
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
def uAUs : ueU := ⟨5,5,-6,-1,-5,14,-2,5,0⟩
theorem uCVR {j l:ℕ} (lj:l+3<=j) (hl:l=2) : uAUs.Good72 1 j l := by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:4∣(2:ℤ)^l:=show (2:ℤ)^2∣2^l from pow_dvd_pow _ (by omega)
 have gd:32∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g -> 8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0) := (ng hn).1
 have parity (hn:(2:ℤ)^l*D<0) := (ng hn).2
 have lh:(2:ℤ)^l=4:=by rw[hl];decide
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd gg pd
 simp only [ueU.value,uAUs,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false, if_false]
  omega
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .omega
 .have hb74:i=0 /\ v=0 \/ i=0 /\ v=1 \/ i=1 /\ v=0:=_elHB ii iv vn
  have he74:e=0 \/ e=1:=_elHE en eu
  rcases hb74 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases he74 with rfl|rfl <;> first | omega | grind -ring (liaSteps := 2400)
 .have hb74:i=0 /\ v=0 \/ i=0 /\ v=1 \/ i=1 /\ v=0:=_elHB ii iv vn
  have he74:e=0 \/ e=1:=_elHE en eu
  have hgg : g=32 \/ g=64 \/ g>=96:=(by clear * - gd ge;omega)
  have pp:(2:ℤ)^l*D<0 -> 8∣k-r+w-4 := by intro hn; specialize parity hn; rw[lh] at parity; exact parity
  clear * - hb74 he74 hgg an so wm wv wp va ve bn bi er td lo lh upp floor pos pp
  rcases hb74 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases he74 with rfl|rfl <;> rcases hgg with gg|gg|gg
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
def uAUt : ueU := ⟨3,13,0,3,-13,58,0,13,0⟩
theorem uCVS {j l:ℕ} (lj:l+3<=j) (hl:l=4) : uAUt.Good72 2 j l := by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:16∣(2:ℤ)^l:=show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)
 have gd:128∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g -> 8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0) := (ng hn).1
 have lh:(2:ℤ)^l=16:=by rw[hl];decide
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng tt dd gg pd
 simp only [ueU.value,uAUt,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false, if_false]
  omega
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .omega
 .omega
 .omega
def uAUu : ueU := ⟨3,13,0,3,-13,13,-14,13,5⟩
theorem uCVT {j l:ℕ} (lj:l+3<=j) (hl:l=6) : uAUu.Good72 4 j l := by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:64∣(2:ℤ)^l:=show (2:ℤ)^6∣2^l from pow_dvd_pow _ (by omega)
 have gd:512∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g -> 8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0) := (ng hn).1
 have lh:(2:ℤ)^l=64:=by rw[hl];decide
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng tt dd gg pd
 simp only [ueU.value,uAUu,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false, if_false]
  have hb74:i=0 /\ v=0 \/ i=0 /\ v=1 \/ i=1 /\ v=0:=_elHB ii iv vn
  have he74:e=0 \/ e=1:=_elHE en eu
  rcases hb74 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases he74 with rfl|rfl <;> first | omega | grind -ring (liaSteps := 2400)
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .omega
 .omega
 .omega
def uAUv : ueU := ⟨7,7,-7,-1,-7,8,-28,7,0⟩
theorem uCVU {j l:ℕ} (lj:l+3<=j) (hl:4<=l) : uAUv.Good72 0 j l := by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:16∣(2:ℤ)^l:=show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)
 have gd:128∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g -> 8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0) := (ng hn).1
 have lh:(16:ℤ)<=2^l:=show (2:ℤ)^4<=2^l from pow_le_pow_right₀ (by decide) hl
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng tt dd gg pd
 simp only [ueU.value,uAUv,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false, if_false]
  have hb74:i=0 /\ v=0 \/ i=0 /\ v=1 \/ i=1 /\ v=0:=_elHB ii iv vn
  have he74:e=0 \/ e=1:=_elHE en eu
  rcases hb74 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases he74 with rfl|rfl <;> first | omega | (have hw : w<=0 \/ 1<=w:=(by omega); rcases hw with hw|hw <;> by_cases ht:r<=3 <;> omega)
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .omega
 .omega
 .omega
def uAUw : ueU := ⟨7,7,-6,-1,-7,8,-28,7,0⟩
theorem uCVV {j l:ℕ} (lj:l+3<=j) (hl:4<=l) : uAUw.Good72 0 j l := by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:16∣(2:ℤ)^l:=show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)
 have gd:128∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g -> 8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0) := (ng hn).1
 have lh:(16:ℤ)<=2^l:=show (2:ℤ)^4<=2^l from pow_le_pow_right₀ (by decide) hl
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng tt dd gg pd
 simp only [ueU.value,uAUw,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false, if_false]
  have hb74:i=0 /\ v=0 \/ i=0 /\ v=1 \/ i=1 /\ v=0:=_elHB ii iv vn
  have he74:e=0 \/ e=1:=_elHE en eu
  rcases hb74 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases he74 with rfl|rfl <;> first | omega | (have hw : w<=0 \/ 1<=w:=(by omega); rcases hw with hw|hw <;> by_cases ht:r<=3 <;> omega)
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .omega
 .omega
 .omega
set_option maxHeartbeats 12000000
def T75L83 : ueU  :=  ⟨3399,3403,-2230,-680,-3397,8746,-9999,3398,0⟩
theorem T75gL83 {j l:ℕ} (lj:l+3 <= j) (hl:l=2) : T75L83.Good72 0 j l  :=  by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 let _E:List Int:=[r,w,e,k,i,v,g,2 ^ l * D,2 ^ l,(r - e) / 2,0,0,a,0,0,0,0,g / 32,0,0,0,0,(k - r + w - 4) / 8,(k - r + w) / 4,0,(g - (2 ^ l * D)) / 4]
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩ := u4V ft lj
 have pd:4∣(2:ℤ)^l := show (2:ℤ)^2∣2^l from pow_dvd_pow _ (by omega)
 have hh75:2∣(2:ℤ)^l := dvd_trans (by decide : (2:ℤ)∣4) pd
 have gd:32∣g := (mul_dvd_mul_left 8 pd).trans gg
 have td := pd.trans tt
 have ds := pd.trans dd
 have upp:0<g -> 8*(2:ℤ)^l <= g := fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0)  :=  (ng hn).1
 have lh:(2:ℤ)^l=4 := by rw[hl];decide
 have parity (hn:(2:ℤ)^l*D<0)  :=  (ng hn).2
 have cs := ft.cases
 have an := ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩ := ft.st
 clear ft ng dd pd
 simp only [ueU.value,T75L83,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .have nd := node g0
  have sh := sharp g0
  try simp only [g0,lt_self_iff_false, if_false]
  have G:0 <= i:=ii
  have s:0 <= v:=vn
  have S:i+v <= 1:=iv
  have x:0 <= e:=en
  have V:e <= 1:=eu
  have Q:0 <= r:=rn
  have W:0 <= k+i:=_elKI ki
  have H:4*v-3*i <= 2*k-w:=_elSO so bn
  have m:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=lo
  have N:4 <= ((2:ℤ)^l) /\ ((2:ℤ)^l) <= 4:=_elEq lh
  have P:r-e <= 2*((r-e)/2) /\ 2*((r-e)/2) <= r-e:=_elMod2 er
  have A:k-r+w <= -((2:ℤ)^l) \/ ((2:ℤ)^l) <= k-r+w \/ k-r+w <= 0 /\ 0 <= k-r+w:=_elStp stp
  have C:g <= 0 /\ 0 <= g:=_elEq' g0
  have c:w <= r+i:=wi
  have K:0 <= w \/ -w <= k:=_elZero zero
  have L:v <= 0 \/ 2 <= r /\ w <= 0:=_elZ3a ii iv vn z3
  have T:v <= 0 \/ 0 <= w \/ 1-w <= k:=_elZ3b ii iv vn z3
  have B:i+v <= 0 \/ e <= 0:=_elND ii iv vn en eu nd
  have F:r-k-w <= ((2:ℤ)^l*D) \/ k-r+w <= ((2:ℤ)^l*D):=_elZL zl
  have M:0 <= ((2:ℤ)^l*D) \/ k-r+w-4 <= 2*4*((k-r+w-4)/8) /\ 2*4*((k-r+w-4)/8) <= k-r+w-4:=_elPar parity lh
  by_contra! hn
  have E:1+(3399)*k+(3403)*r+(-2230)*e+(-680)*w+(-3397)*g+(8746)*i+(-9999)*v+(3398)*((2:ℤ)^l*D) <= 0:=by clear * - hn g0;omega
  obtain F|F:=F
  .obtain B|B:=B
   .obtain K|K:=K
    .obtain O|O:=lt_or_ge ((r-e)/2) 0
     .exact _c0 _E 0 O P.1 V Q
     .exact _c0 _E 1 E O G P.2 C.1 c B F Q H
    .obtain O|O:=lt_or_ge ((r-e)/2) 0
     .exact _c0 _E 0 O P.1 V Q
     .exact _c0 _E 1 E O G P.2 C.1 c B F Q H
   .obtain M|M:=M
    .obtain L|L:=L
     .exact _c0 _E 2 E G C.1 L B F M Q H
     .exact _c0 _E 3 E G C.1 S L.1 L.2 B F H
    .obtain A|A|A:=A
     .exact _c0 _E 4 E G N.1 A C.1 S B F Q H
     .obtain L|L:=L
      .exact _c0 _E 5 E G N.1 A C.1 c L B F Q
      .exact _c0 _E 6 E G N.1 A C.1 S L.1 L.2 B F
     .obtain L|L:=L
      .exact _c0 _E 7 E G A.1 C.1 L B F Q H
      .exact _c0 _E 8 E G A.2 C.1 S L.1 L.2 B F
  .obtain K|K:=K
   .obtain B|B:=B
    .obtain O|O:=lt_or_ge ((r-e)/2) 0
     .exact _c0 _E 0 O P.1 V Q
     .obtain M|M:=M
      .exact _c0 _E 9 E O G P.2 C.1 K B F M H
      .obtain A|A|A:=A
       .obtain U|U:=lt_or_ge e 1
        .exact _c0 _E 10 E U N.1 A C.1 K B F W H
        .obtain f|f:=lt_or_ge ((r-e)/2) 2
         .exact _c0 _E 11 f s N.1 P.1 A K B V W
         .exact _c0 _E 12 E U f G m N.2 P.2 C.1 K B H
       .exact _c0 _E 13 E O G N.1 P.2 A C.1 c B F Q
       .exact _c0 _E 14 E O G P.2 A.2 C.1 K B F H
    .obtain M|M:=M
     .exact _c0 _E 15 E G C.1 K B F M Q H
     .obtain A|A|A:=A
      .obtain o|o:=lt_or_ge i 1
       .exact _c0 _E 16 E o N.1 A C.1 K B F W H
       .exact _c0 _E 17 E o N.1 A C.1 S K B F W
      .exact _c0 _E 18 E G N.1 A C.1 S c B F Q
      .exact _c0 _E 19 E A.2 C.1 K B F Q W H
   .obtain B|B:=B
    .obtain O|O:=lt_or_ge ((r-e)/2) 0
     .exact _c0 _E 0 O P.1 V Q
     .obtain M|M:=M
      .exact _c0 _E 20 E O G P.2 C.1 K B M Q H
      .obtain A|A|A:=A
       .obtain U|U:=lt_or_ge ((r-e)/2) 2
        .exact _c0 _E 21 U N.1 P.1 A K V
        .exact _c0 _E 22 E U G m N.2 P.2 C.1 K B F H
       .exact _c0 _E 13 E O G N.1 P.2 A C.1 c B F Q
       .exact _c0 _E 23 E O G P.2 A.2 C.1 K B F H
    .obtain L|L:=L
     .exact _c0 _E 24 E G C.1 K L B F Q H
     .obtain M|M:=M
      .exact _c0 _E 25 E G C.1 S K L.1 B M H
      .obtain A|A|A:=A
       .obtain T|T|T:=T
        .exact _c0 _E 26 E G N.1 A C.1 K T B F H
        .exact _c0 _E 27 E N.1 A C.1 K T B F W H
        .obtain f|f:=lt_or_ge v 1
         .exact _c0 _E 28 E f G N.1 A C.1 L.2 T B F
         .obtain q|q:=lt_or_ge ((r-e)/2) 3
          .exact _c0 _E 29 q N.1 P.1 A T B
          .exact _c0 _E 30 E q G m N.2 P.2 C.1 S T x H
       .exact _c0 _E 31 E G N.1 A C.1 S L.1 L.2 B F
       .exact _c1 _E 0 E G A.2 C.1 S L.1 L.2 B F
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .have B:0 <= i:=ii
  have C:e <= 1:=eu
  have M:0 <= k+i:=_elKI ki
  have E:4*v-3*i <= 2*k-w:=_elSO so bn
  have F:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=lo
  have G:4 <= ((2:ℤ)^l) /\ ((2:ℤ)^l) <= 4:=_elEq lh
  have H:8*((2:ℤ)^l) <= g:=upp
  have K:v <= e:=_elVE ii iv vn en ve
  have N:g <= r:=gr
  have A:2*g <= w+r \/ 2*g-i <= r:=far
  by_contra! hn
  have L:1+(3399)*k+(3403)*r+(-2230)*e+(-680)*w+(-3397)*g+(8746)*i+(-9999)*v+(3398)*((2:ℤ)^l*D) <= 0:=by clear * - hn;omega
  obtain A|A:=A
  .exact _c1 _E 1 L B F G.1 H K N A C E
  .exact _c1 _E 2 L B F G.1 H K A C M E
 .have N:0 <= i:=ii
  have q:0 <= v:=vn
  have V:i+v <= 1:=iv
  have O:e <= 1:=eu
  have s:0 <= r:=rn
  have B:4*v-3*i <= 2*k-w:=_elSO so bn
  have E:4 <= ((2:ℤ)^l) /\ ((2:ℤ)^l) <= 4:=_elEq lh
  have C:r-e <= 2*((r-e)/2) /\ 2*((r-e)/2) <= r-e:=_elMod2 er
  have F:8*((2:ℤ)^l) <= g:=upp
  have W:v <= e:=_elVE ii iv vn en ve
  have A:k <= r-w /\ r-w <= k:=_elEq' kn
  have P:g-((2:ℤ)^l*D) <= r+i:=lg
  have L:v <= 0 \/ 2 <= r:=_elVR ii iv vn vr
  have T:g-((2:ℤ)^l*D) <= 4*((g-(2:ℤ)^l*D)/4) /\ 4*((g-(2:ℤ)^l*D)/4) <= g-((2:ℤ)^l*D):=by clear * - ds gd ii iv vn eu en;omega
  by_contra! hn
  have G:1+(3399)*k+(3403)*r+(-2230)*e+(-680)*w+(-3397)*g+(8746)*i+(-9999)*v+(3398)*((2:ℤ)^l*D) <= 0:=by clear * - hn;omega
  obtain c|c:=lt_or_ge ((r-e)/2) 0
  .exact _c0 _E 0 c C.1 O s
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
 .have M:0 <= i:=ii
  have x:0 <= v:=vn
  have y:i+v <= 1:=iv
  have xb:0 <= e:=en
  have H:e <= 1:=eu
  have K:4*v-3*i <= 2*k-w:=_elSO so bn
  have P:0 <= a:=an
  have G:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=lo
  have A:4 <= ((2:ℤ)^l) /\ ((2:ℤ)^l) <= 4:=_elEq lh
  have S:r-e <= 2*((r-e)/2) /\ 2*((r-e)/2) <= r-e:=_elMod2 er
  have c:k-r+w <= 4*((k-r+w)/4) /\ 4*((k-r+w)/4) <= k-r+w:=by clear * - td ii iv vn eu en;omega
  have N:g <= 8*4*(g/32) /\ 8*4*(g/32) <= g:=by clear * - gd ii iv vn eu en;omega
  have m:8*((2:ℤ)^l) <= g:=upp
  have s:v <= e:=_elVE ii iv vn en ve
  have B:w <= 2*g+a-r /\ 2*g+a-r <= w:=_elEq' wm
  have V:w <= 2*r+i-4*v:=wv
  have o:5*w <= 4*g+4*r-2*e+5*i+2:=wp
  have C:v <= 0 \/ a <= 1 /\ 1 <= a:=_elVA ii iv vn va
  have Q:0 <= ((2:ℤ)^l*D) \/ k-r+w-4 <= 2*4*((k-r+w-4)/8) /\ 2*4*((k-r+w-4)/8) <= k-r+w-4:=_elPar parity lh
  by_contra! hn
  have E:1+(3399)*k+(3403)*r+(-2230)*e+(-680)*w+(-3397)*g+(8746)*i+(-9999)*v+(3398)*((2:ℤ)^l*D) <= 0:=by clear * - hn;omega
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
def T75L183 : ueU := ⟨2501,2504,-4999,-482,-2499,6332,-9999,2500,7019⟩
theorem T75gL183 {j l:ℕ} (lj:l+3 <= j) (hl:l=5) : T75L183.Good72 0 j l := by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 let _E:List Int:=[r,w,e,k,i,v,g,2 ^ l * D,2 ^ l,(r - e) / 2,0,0,a,0,0,0,0,0,0,g / 256,0,0,0,0,0,0,0,0,0,(k - r + w) / 32,0,0,0,0,0,0,(g - (2 ^ l * D)) / 32,(k - r + w - 32) / 64]
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:32∣(2:ℤ)^l:=show (2:ℤ)^5∣2^l from pow_dvd_pow _ (by omega)
 have hh75:2∣(2:ℤ)^l:=dvd_trans (by decide : (2:ℤ)∣32) pd
 have gd:256∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g -> 8*(2:ℤ)^l <= g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0) := (ng hn).1
 have lh:(2:ℤ)^l=32:=by rw[hl];decide
 have parity (hn:(2:ℤ)^l*D<0) := (ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [ueU.value,T75L183,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false, if_false]
  have H:0 <= i:=ii
  have m:0 <= v:=vn
  have c:i+v <= 1:=iv
  have P:e <= 1:=eu
  have T:0 <= r:=rn
  have y:0 <= k+i:=_elKI ki
  have K:4*v-3*i <= 2*k-w:=_elSO so bn
  have xa:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=lo
  have F:32 <= ((2:ℤ)^l) /\ ((2:ℤ)^l) <= 32:=_elEq lh
  have N:r-e <= 2*((r-e)/2) /\ 2*((r-e)/2) <= r-e:=_elMod2 er
  have A:k-r+w <= -((2:ℤ)^l) \/ ((2:ℤ)^l) <= k-r+w \/ k-r+w <= 0 /\ 0 <= k-r+w:=_elStp stp
  have S:0 <= ((2:ℤ)^l*D) \/ k-r+w <= -3*((2:ℤ)^l) \/ 3*((2:ℤ)^l) <= k-r+w \/ k-r+w <= ((2:ℤ)^l) /\ ((2:ℤ)^l) <= k-r+w \/ k-r+w <= -((2:ℤ)^l) /\ -((2:ℤ)^l) <= k-r+w:=_elMov mov
  have C:g <= 0 /\ 0 <= g:=_elEq' g0
  have U:w <= r+i:=wi
  have O:0 <= w \/ -w <= k:=_elZero zero
  have L:v <= 0 \/ 2 <= r /\ w <= 0:=_elZ3a ii iv vn z3
  have s:v <= 0 \/ 0 <= w \/ 1-w <= k:=_elZ3b ii iv vn z3
  have B:i+v <= 0 \/ e <= 0:=_elND ii iv vn en eu nd
  have W:r <= 0 \/ 2 <= r \/ w <= 0 \/ 2 <= w \/ k <= 1:=_elSH sh
  have G:r-k-w <= ((2:ℤ)^l*D) \/ k-r+w <= ((2:ℤ)^l*D):=_elZL zl
  have f:0 <= ((2:ℤ)^l*D) \/ k-r+w-32 <= 2*32*((k-r+w-32)/64) /\ 2*32*((k-r+w-32)/64) <= k-r+w-32:=_elPar parity lh
  by_contra! hn
  have E:1+(2501)*k+(2504)*r+(-4999)*e+(-482)*w+(-2499)*g+(6332)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)+(7019)*0 <= 0:=by clear * - hn g0;omega
  obtain f|f:=f
  .obtain O|O:=O
   .obtain B|B:=B
    .obtain x|x:=lt_or_ge ((r-e)/2) 0
     .exact _c0 _E 0 x N.1 P T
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
     .exact _c0 _E 0 x N.1 P T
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
      .exact _c0 _E 0 V N.1 P T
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
      .exact _c0 _E 0 V N.1 P T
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
      .exact _c0 _E 0 V N.1 P T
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
      .exact _c0 _E 0 V N.1 P T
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
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .have B:0 <= i:=ii
  have C:i+v <= 1:=iv
  have M:0 <= k+i:=_elKI ki
  have E:4*v-3*i <= 2*k-w:=_elSO so bn
  have F:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=lo
  have G:32 <= ((2:ℤ)^l) /\ ((2:ℤ)^l) <= 32:=_elEq lh
  have H:8*((2:ℤ)^l) <= g:=upp
  have K:v <= e:=_elVE ii iv vn en ve
  have N:g <= r:=gr
  have A:5*g <= 4*r \/ 2*g <= w+r:=fd
  by_contra! hn
  have L:1+(2501)*k+(2504)*r+(-4999)*e+(-482)*w+(-2499)*g+(6332)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)+(7019)*e <= 0:=by clear * - hn;omega
  obtain A|A:=A
  .exact _c4 _E 15 L B F G.1 H C K A M E
  .exact _c4 _E 16 L B F G.1 H C K N A E
 .have K:0 <= i:=ii
  have T:i+v <= 1:=iv
  have U:e <= 1:=eu
  have W:0 <= r:=rn
  have E:4*v-3*i <= 2*k-w:=_elSO so bn
  have F:32 <= ((2:ℤ)^l) /\ ((2:ℤ)^l) <= 32:=_elEq lh
  have N:r-e <= 2*((r-e)/2) /\ 2*((r-e)/2) <= r-e:=_elMod2 er
  have G:8*((2:ℤ)^l) <= g:=upp
  have B:v <= e:=_elVE ii iv vn en ve
  have C:k <= r-w /\ r-w <= k:=_elEq' kn
  have L:g-((2:ℤ)^l*D) <= r+i:=lg
  have A:v <= 0 \/ 2 <= r:=_elVR ii iv vn vr
  have V:g-((2:ℤ)^l*D) <= 32*((g-(2:ℤ)^l*D)/32) /\ 32*((g-(2:ℤ)^l*D)/32) <= g-((2:ℤ)^l*D):=by clear * - ds gd ii iv vn eu en;omega
  by_contra! hn
  have H:1+(2501)*k+(2504)*r+(-4999)*e+(-482)*w+(-2499)*g+(6332)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)+(7019)*e <= 0:=by clear * - hn;omega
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
 .have T:0 <= i:=ii
  have o:0 <= v:=vn
  have q:i+v <= 1:=iv
  have x:0 <= e:=en
  have s:e <= 1:=eu
  have W:4*v-3*i <= 2*k-w:=_elSO so bn
  have L:0 <= a:=an
  have O:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=lo
  have E:32 <= ((2:ℤ)^l) /\ ((2:ℤ)^l) <= 32:=_elEq lh
  have F:r-e <= 2*((r-e)/2) /\ 2*((r-e)/2) <= r-e:=_elMod2 er
  have c:k-r+w <= 32*((k-r+w)/32) /\ 32*((k-r+w)/32) <= k-r+w:=by clear * - td ii iv vn eu en;omega
  have G:g <= 8*32*(g/256) /\ 8*32*(g/256) <= g:=by clear * - gd ii iv vn eu en;omega
  have f:8*((2:ℤ)^l) <= g:=upp
  have Q:v <= e:=_elVE ii iv vn en ve
  have H:w <= 2*g+a-r /\ 2*g+a-r <= w:=_elEq' wm
  have U:w <= 2*r+i-4*v:=wv
  have P:5*w <= 4*g+4*r-2*e+5*i+2:=wp
  have K:v <= 0 \/ a <= 1 /\ 1 <= a:=_elVA ii iv vn va
  have m:0 <= ((2:ℤ)^l*D) \/ k-r+w-32 <= 2*32*((k-r+w-32)/64) /\ 2*32*((k-r+w-32)/64) <= k-r+w-32:=_elPar parity lh
  by_contra! hn
  have M:1+(2501)*k+(2504)*r+(-4999)*e+(-482)*w+(-2499)*g+(6332)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)+(7019)*e <= 0:=by clear * - hn;omega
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
def T75L192 : ueU := ⟨2501,2504,-4999,-482,-2499,6551,-9999,2500,7019⟩
theorem T75gL192 {j l:ℕ} (lj:l+3 <= j) (hl:l=5) : T75L192.Good72 0 j l := by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 let _E:List Int:=[r,w,e,k,i,v,g,2 ^ l * D,2 ^ l,(r - e) / 2,0,0,a,0,0,0,0,0,0,g / 256,0,0,0,0,0,0,0,0,0,(k - r + w) / 32,0,0,0,0,0,0,(g - (2 ^ l * D)) / 32,(k - r + w - 32) / 64]
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:32∣(2:ℤ)^l:=show (2:ℤ)^5∣2^l from pow_dvd_pow _ (by omega)
 have hh75:2∣(2:ℤ)^l:=dvd_trans (by decide : (2:ℤ)∣32) pd
 have gd:256∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g -> 8*(2:ℤ)^l <= g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0) := (ng hn).1
 have lh:(2:ℤ)^l=32:=by rw[hl];decide
 have parity (hn:(2:ℤ)^l*D<0) := (ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [ueU.value,T75L192,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false, if_false]
  have H:0 <= i:=ii
  have f:0 <= v:=vn
  have c:i+v <= 1:=iv
  have P:e <= 1:=eu
  have V:0 <= r:=rn
  have s:0 <= k+i:=_elKI ki
  have L:4*v-3*i <= 2*k-w:=_elSO so bn
  have y:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=lo
  have G:32 <= ((2:ℤ)^l) /\ ((2:ℤ)^l) <= 32:=_elEq lh
  have M:r-e <= 2*((r-e)/2) /\ 2*((r-e)/2) <= r-e:=_elMod2 er
  have A:k-r+w <= -((2:ℤ)^l) \/ ((2:ℤ)^l) <= k-r+w \/ k-r+w <= 0 /\ 0 <= k-r+w:=_elStp stp
  have O:0 <= ((2:ℤ)^l*D) \/ k-r+w <= -3*((2:ℤ)^l) \/ 3*((2:ℤ)^l) <= k-r+w \/ k-r+w <= ((2:ℤ)^l) /\ ((2:ℤ)^l) <= k-r+w \/ k-r+w <= -((2:ℤ)^l) /\ -((2:ℤ)^l) <= k-r+w:=_elMov mov
  have C:g <= 0 /\ 0 <= g:=_elEq' g0
  have W:w <= r+i:=wi
  have Q:0 <= w \/ -w <= k:=_elZero zero
  have N:v <= 0 \/ 2 <= r /\ w <= 0:=_elZ3a ii iv vn z3
  have o:v <= 0 \/ 0 <= w \/ 1-w <= k:=_elZ3b ii iv vn z3
  have B:i+v <= 0 \/ e <= 0:=_elND ii iv vn en eu nd
  have U:r <= 0 \/ 2 <= r \/ w <= 0 \/ 2 <= w \/ k <= 1:=_elSH sh
  have F:r-k-w <= ((2:ℤ)^l*D) \/ k-r+w <= ((2:ℤ)^l*D):=_elZL zl
  have q:0 <= ((2:ℤ)^l*D) \/ k-r+w-32 <= 2*32*((k-r+w-32)/64) /\ 2*32*((k-r+w-32)/64) <= k-r+w-32:=_elPar parity lh
  by_contra! hn
  have E:1+(2501)*k+(2504)*r+(-4999)*e+(-482)*w+(-2499)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)+(7019)*0 <= 0:=by clear * - hn g0;omega
  obtain q|q:=q
  .obtain A|A|A:=A
   .exact _c5 _E 11 E H G.1 A C.1 c q P V s
   .exact _c5 _E 12 E H G.1 A C.1 c W q P V
   .obtain B|B:=B
    .obtain xa|xa:=lt_or_ge ((r-e)/2) 0
     .exact _c0 _E 0 xa M.1 P V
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
      .exact _c0 _E 0 S M.1 P V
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
      .exact _c0 _E 0 S M.1 P V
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
      .exact _c0 _E 0 S M.1 P V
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
      .exact _c0 _E 0 S M.1 P V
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
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .have B:0 <= i:=ii
  have C:i+v <= 1:=iv
  have M:0 <= k+i:=_elKI ki
  have E:4*v-3*i <= 2*k-w:=_elSO so bn
  have F:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=lo
  have G:32 <= ((2:ℤ)^l) /\ ((2:ℤ)^l) <= 32:=_elEq lh
  have H:8*((2:ℤ)^l) <= g:=upp
  have K:v <= e:=_elVE ii iv vn en ve
  have N:g <= r:=gr
  have A:5*g <= 4*r \/ 2*g <= w+r:=fd
  by_contra! hn
  have L:1+(2501)*k+(2504)*r+(-4999)*e+(-482)*w+(-2499)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)+(7019)*e <= 0:=by clear * - hn;omega
  obtain A|A:=A
  .exact _c6 _E 29 L B F G.1 H C K A M E
  .exact _c6 _E 30 L B F G.1 H C K N A E
 .have K:0 <= i:=ii
  have T:i+v <= 1:=iv
  have U:e <= 1:=eu
  have W:0 <= r:=rn
  have E:4*v-3*i <= 2*k-w:=_elSO so bn
  have F:32 <= ((2:ℤ)^l) /\ ((2:ℤ)^l) <= 32:=_elEq lh
  have N:r-e <= 2*((r-e)/2) /\ 2*((r-e)/2) <= r-e:=_elMod2 er
  have G:8*((2:ℤ)^l) <= g:=upp
  have B:v <= e:=_elVE ii iv vn en ve
  have C:k <= r-w /\ r-w <= k:=_elEq' kn
  have L:g-((2:ℤ)^l*D) <= r+i:=lg
  have A:v <= 0 \/ 2 <= r:=_elVR ii iv vn vr
  have V:g-((2:ℤ)^l*D) <= 32*((g-(2:ℤ)^l*D)/32) /\ 32*((g-(2:ℤ)^l*D)/32) <= g-((2:ℤ)^l*D):=by clear * - ds gd ii iv vn eu en;omega
  by_contra! hn
  have H:1+(2501)*k+(2504)*r+(-4999)*e+(-482)*w+(-2499)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)+(7019)*e <= 0:=by clear * - hn;omega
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
 .have T:0 <= i:=ii
  have o:0 <= v:=vn
  have q:i+v <= 1:=iv
  have x:0 <= e:=en
  have s:e <= 1:=eu
  have W:4*v-3*i <= 2*k-w:=_elSO so bn
  have L:0 <= a:=an
  have O:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=lo
  have E:32 <= ((2:ℤ)^l) /\ ((2:ℤ)^l) <= 32:=_elEq lh
  have F:r-e <= 2*((r-e)/2) /\ 2*((r-e)/2) <= r-e:=_elMod2 er
  have c:k-r+w <= 32*((k-r+w)/32) /\ 32*((k-r+w)/32) <= k-r+w:=by clear * - td ii iv vn eu en;omega
  have G:g <= 8*32*(g/256) /\ 8*32*(g/256) <= g:=by clear * - gd ii iv vn eu en;omega
  have f:8*((2:ℤ)^l) <= g:=upp
  have Q:v <= e:=_elVE ii iv vn en ve
  have H:w <= 2*g+a-r /\ 2*g+a-r <= w:=_elEq' wm
  have U:w <= 2*r+i-4*v:=wv
  have P:5*w <= 4*g+4*r-2*e+5*i+2:=wp
  have K:v <= 0 \/ a <= 1 /\ 1 <= a:=_elVA ii iv vn va
  have m:0 <= ((2:ℤ)^l*D) \/ k-r+w-32 <= 2*32*((k-r+w-32)/64) /\ 2*32*((k-r+w-32)/64) <= k-r+w-32:=_elPar parity lh
  by_contra! hn
  have M:1+(2501)*k+(2504)*r+(-4999)*e+(-482)*w+(-2499)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)+(7019)*e <= 0:=by clear * - hn;omega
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
def T75L299 : ueU := ⟨2501,2505,-4999,-441,-2499,2943,-9999,2500,0⟩
theorem T75gL299 {j l:ℕ} (lj:l+3 <= j) (hl:4 <= l) : T75L299.Good72 0 j l := by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 let _E:List Int:=[r,w,e,k,i,v,g,2 ^ l * D,2 ^ l,(r - e) / 2,0,(g - (2 ^ l * D)) / 16,a,0,0,0,0,0,0,0,0,0,0,0,0,0,(r - (2 ^ l) - e) / 2]
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:16∣(2:ℤ)^l:=show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)
 have hh75:2∣(2:ℤ)^l:=dvd_trans (by decide : (2:ℤ)∣16) pd
 have gd:128∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g -> 8*(2:ℤ)^l <= g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0) := (ng hn).1
 have lh:(16:ℤ) <= 2^l:=show (2:ℤ)^4 <= 2^l from pow_le_pow_right₀ (by decide) hl
 have parity (hn:(2:ℤ)^l*D<0) := (ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [ueU.value,T75L299,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false, if_false]
  have N:0 <= i:=ii
  have S:0 <= v:=vn
  have H:i+v <= 1:=iv
  have P:e <= 1:=eu
  have xb:0 <= r:=rn
  have L:0 <= k+i:=_elKI ki
  have m:4*v-3*i <= 2*k-w:=_elSO so bn
  have xY:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=lo
  have V:16 <= ((2:ℤ)^l):=lh
  have C:r-e <= 2*((r-e)/2) /\ 2*((r-e)/2) <= r-e:=_elMod2 er
  have M:k-r+w <= -((2:ℤ)^l) \/ ((2:ℤ)^l) <= k-r+w \/ k-r+w <= 0 /\ 0 <= k-r+w:=_elStp stp
  have W:0 <= ((2:ℤ)^l*D) \/ k-r+w <= -3*((2:ℤ)^l) \/ 3*((2:ℤ)^l) <= k-r+w \/ k-r+w <= ((2:ℤ)^l) /\ ((2:ℤ)^l) <= k-r+w \/ k-r+w <= -((2:ℤ)^l) /\ -((2:ℤ)^l) <= k-r+w:=_elMov mov
  have B:g <= 0 /\ 0 <= g:=_elEq' g0
  have xa:w <= r+i:=wi
  have K:0 <= w \/ -w <= k:=_elZero zero
  have O:v <= 0 \/ 2 <= r /\ w <= 0:=_elZ3a ii iv vn z3
  have q:v <= 0 \/ 0 <= w \/ 1-w <= k:=_elZ3b ii iv vn z3
  have A:i+v <= 0 \/ e <= 0:=_elND ii iv vn en eu nd
  have y:r <= 0 \/ 2 <= r \/ w <= 0 \/ 2 <= w \/ k <= 1:=_elSH sh
  have G:r-k-w <= ((2:ℤ)^l*D) \/ k-r+w <= ((2:ℤ)^l*D):=_elZL zl
  have E:g-((2:ℤ)^l*D) <= 16*((g-(2:ℤ)^l*D)/16) /\ 16*((g-(2:ℤ)^l*D)/16) <= g-((2:ℤ)^l*D):=by clear * - ds gd ii iv vn eu en;omega
  have xZ:r-((2:ℤ)^l)-e <= 2*((r-(2:ℤ)^l-e)/2) /\ 2*((r-(2:ℤ)^l-e)/2) <= r-((2:ℤ)^l)-e:=by clear * - er hh75 ii iv vn eu en;omega
  by_contra! hn
  have F:1+(2501)*k+(2505)*r+(-4999)*e+(-441)*w+(-2499)*g+(2943)*i+(-9999)*v+(2500)*((2:ℤ)^l*D) <= 0:=by clear * - hn g0;omega
  obtain K|K:=K
  .obtain G|G:=G
   .obtain A|A:=A
    .obtain x|x:=lt_or_ge ((r-e)/2) 0
     .exact _c0 _E 0 x C.1 P xb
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
     .exact _c0 _E 0 x C.1 P xb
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
          .exact _c10 _E 0 F xW T Q C.2 B.2 H O.2 A E.1 L
          .obtain f|f:=lt_or_ge ((r-e)/2) 16
           .exact _c10 _E 1 Q f S C.1 B.1 H K A G E.2 L
           .obtain U|U:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 3
            .exact _c10 _E 2 F U T f C.2 B.2 H O.2 A E.1 L
            .obtain o|o:=lt_or_ge ((r-e)/2) 24
             .exact _c8 _E 15 U o S C.1 B.1 H K A G E.2 L
             .obtain xc|xc:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 4
              .exact _c10 _E 3 F o xc T C.2 B.2 H O.2 A E.1 L
              .obtain xd|xd:=lt_or_ge ((r-e)/2) 32
               .exact _c8 _E 17 xc xd S C.1 B.1 H K A G E.2 L
               .obtain xe|xe:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 5
                .exact _c10 _E 4 F xd xe T C.2 B.2 H O.2 A E.1 L
                .obtain xf|xf:=lt_or_ge ((r-e)/2) 40
                 .exact _c8 _E 19 xe xf S C.1 B.1 H K A G E.2 L
                 .obtain xg|xg:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 6
                  .exact _c10 _E 5 F xf xg T C.2 B.2 H O.2 A E.1 L
                  .obtain xh|xh:=lt_or_ge ((r-e)/2) 48
                   .exact _c8 _E 21 xg xh S C.1 B.1 H K A G E.2 L
                   .obtain xi|xi:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 7
                    .exact _c10 _E 6 F xh xi T C.2 B.2 H O.2 A E.1 L
                    .obtain xj|xj:=lt_or_ge ((r-e)/2) 56
                     .exact _c8 _E 23 xi xj S C.1 B.1 H K A G E.2 L
                     .obtain xk|xk:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 8
                      .exact _c10 _E 7 F xj xk T C.2 B.2 H O.2 A E.1 L
                      .obtain xl|xl:=lt_or_ge ((r-e)/2) 64
                       .exact _c8 _E 25 xk xl S C.1 B.1 H K A G E.2 L
                       .obtain xm|xm:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 9
                        .exact _c10 _E 8 F xl xm T C.2 B.2 H O.2 A E.1 L
                        .obtain xn|xn:=lt_or_ge ((r-e)/2) 72
                         .exact _c8 _E 27 xm xn S C.1 B.1 H K A G E.2 L
                         .obtain xo|xo:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 10
                          .exact _c10 _E 9 F xn xo T C.2 B.2 H O.2 A E.1 L
                          .obtain xp|xp:=lt_or_ge ((r-e)/2) 80
                           .exact _c8 _E 29 xo xp S C.1 B.1 H K A G E.2 L
                           .obtain xq|xq:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 11
                            .exact _c10 _E 10 F xp xq T C.2 B.2 H O.2 A E.1 L
                            .obtain xr|xr:=lt_or_ge ((r-e)/2) 88
                             .exact _c8 _E 31 xq xr S C.1 B.1 H K A G E.2 L
                             .obtain xs|xs:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 12
                              .exact _c10 _E 11 F xr xs T C.2 B.2 H O.2 A E.1 L
                              .obtain xt|xt:=lt_or_ge ((r-e)/2) 96
                               .exact _c9 _E 1 xs xt S C.1 B.1 H K A G E.2 L
                               .obtain xu|xu:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 13
                                .exact _c10 _E 12 F xt xu T C.2 B.2 H O.2 A E.1 L
                                .obtain xv|xv:=lt_or_ge ((r-e)/2) 104
                                 .exact _c9 _E 3 xu xv S C.1 B.1 H K A G E.2 L
                                 .obtain xw|xw:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 14
                                  .exact _c10 _E 13 F xv xw T C.2 B.2 H O.2 A E.1 L
                                  .obtain xx|xx:=lt_or_ge ((r-e)/2) 112
                                   .exact _c9 _E 5 xw xx S C.1 B.1 H K A G E.2 L
                                   .obtain xy|xy:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 15
                                    .exact _c10 _E 14 F xx xy T C.2 B.2 H O.2 A E.1 L
                                    .obtain xz|xz:=lt_or_ge ((r-e)/2) 120
                                     .exact _c9 _E 7 xy xz S C.1 B.1 H K A G E.2 L
                                     .obtain xA|xA:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 16
                                      .exact _c10 _E 15 F xz xA T C.2 B.2 H O.2 A E.1 L
                                      .obtain xB|xB:=lt_or_ge ((r-e)/2) 128
                                       .exact _c9 _E 9 xA xB S C.1 B.1 H K A G E.2 L
                                       .obtain xC|xC:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 17
                                        .exact _c10 _E 16 F xB xC T C.2 B.2 H O.2 A E.1 L
                                        .obtain xD|xD:=lt_or_ge ((r-e)/2) 136
                                         .exact _c9 _E 11 xC xD S C.1 B.1 H K A G E.2 L
                                         .obtain xE|xE:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 18
                                          .exact _c10 _E 17 F xD xE T C.2 B.2 H O.2 A E.1 L
                                          .obtain xF|xF:=lt_or_ge ((r-e)/2) 144
                                           .exact _c9 _E 13 xE xF S C.1 B.1 H K A G E.2 L
                                           .obtain xG|xG:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 19
                                            .exact _c10 _E 18 F xF xG T C.2 B.2 H O.2 A E.1 L
                                            .obtain xH|xH:=lt_or_ge ((r-e)/2) 152
                                             .exact _c9 _E 15 xG xH S C.1 B.1 H K A G E.2 L
                                             .obtain xI|xI:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 20
                                              .exact _c10 _E 19 F xH xI T C.2 B.2 H O.2 A E.1 L
                                              .obtain xJ|xJ:=lt_or_ge ((r-e)/2) 160
                                               .exact _c9 _E 17 xI xJ S C.1 B.1 H K A G E.2 L
                                               .obtain xK|xK:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 21
                                                .exact _c10 _E 20 F xJ xK T C.2 B.2 H O.2 A E.1 L
                                                .obtain xL|xL:=lt_or_ge ((r-e)/2) 168
                                                 .exact _c9 _E 19 xK xL S C.1 B.1 H K A G E.2 L
                                                 .obtain xM|xM:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 22
                                                  .exact _c10 _E 21 F xL xM T C.2 B.2 H O.2 A E.1 L
                                                  .obtain xN|xN:=lt_or_ge ((r-e)/2) 176
                                                   .exact _c9 _E 21 xM xN S C.1 B.1 H K A G E.2 L
                                                   .obtain xO|xO:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 23
                                                    .exact _c10 _E 22 F xN xO T C.2 B.2 H O.2 A E.1 L
                                                    .obtain xP|xP:=lt_or_ge ((r-e)/2) 184
                                                     .exact _c9 _E 23 xO xP S C.1 B.1 H K A G E.2 L
                                                     .obtain xQ|xQ:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 24
                                                      .exact _c10 _E 23 F xP xQ T C.2 B.2 H O.2 A E.1 L
                                                      .obtain xR|xR:=lt_or_ge ((r-e)/2) 192
                                                       .exact _c9 _E 25 xQ xR S C.1 B.1 H K A G E.2 L
                                                       .obtain xS|xS:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 25
                                                        .exact _c10 _E 24 F xR xS T C.2 B.2 H O.2 A E.1 L
                                                        .obtain xT|xT:=lt_or_ge ((r-e)/2) 200
                                                         .exact _c9 _E 27 xS xT S C.1 B.1 H K A G E.2 L
                                                         .obtain xU|xU:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 26
                                                          .exact _c10 _E 25 F xT xU T C.2 B.2 H O.2 A E.1 L
                                                          .exact _c10 _E 26 F xU T B.1 H K A G E.2 L
     .exact _c10 _E 27 F N V M B.1 H xa K A G
     .obtain O|O:=O
      .exact _c10 _E 28 F M.2 B.1 K O A G xb m
      .exact _c10 _E 29 F M.2 B.1 H K O.1 A G m
  .obtain G|G:=G
   .obtain A|A:=A
    .obtain x|x:=lt_or_ge ((r-e)/2) 0
     .exact _c0 _E 0 x C.1 P xb
     .obtain M|M|M:=M
      .exact _c10 _E 30 F N V M B.1 K A G P m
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
       .exact _c10 _E 31 F s N M.1 B.1 A G xb m
       .obtain c|c:=lt_or_ge k 1
        .exact _c2 _E 17 x s c S C.2 M.2 A m
        .exact _c7 _E 21 F x c N C.2 M.1 B.1 A G P
    .obtain M|M|M:=M
     .exact _c11 _E 0 F N V M B.1 H K A G m
     .obtain O|O:=O
      .exact _c7 _E 23 F N V M B.1 xa O A G xb
      .exact _c7 _E 24 F N V M B.1 H O.1 O.2 A G
     .obtain O|O:=O
      .exact _c11 _E 1 F N M.1 B.1 O A G xb m
      .exact _c11 _E 2 F N M.2 B.1 H O.1 O.2 A G
   .obtain A|A:=A
    .obtain x|x:=lt_or_ge ((r-e)/2) 0
     .exact _c0 _E 0 x C.1 P xb
     .obtain M|M|M:=M
      .obtain s|s:=lt_or_ge e 1
       .exact _c11 _E 3 F s N V M B.1 K A G m
       .obtain c|c:=lt_or_ge ((r-e)/2) 8
        .exact _c11 _E 4 c V C.1 M K P
        .obtain W|W|W|W|W:=W
         .exact _c11 _E 5 F c N C.2 W B.1 K A P m
         .exact _c11 _E 6 F N xY V W B.1 K A P m
         .exact _c7 _E 31 V M W
         .exact _c8 _E 0 V M W.2
         .obtain Q|Q:=lt_or_ge k 1
          .obtain f|f:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 1
           .exact _c11 _E 7 F c Q f C.2 B.2 K A E.1 P m
           .obtain U|U:=lt_or_ge ((r-(2:ℤ)^l-e)/2) 0
            .exact _c11 _E 8 U M K xZ.1 P
            .exact _c8 _E 3 U s Q S W.2 A xZ.2 m
          .obtain f|f:=lt_or_ge w 0
           .obtain U|U:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 2
            .exact _c11 _E 9 F U c Q f N C.2 B.2 A E.1 P
            .obtain o|o:=lt_or_ge ((r-e)/2) 16
             .exact _c11 _E 10 U o C.1 B.1 K G E.2 P
             .obtain xc|xc:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 3
              .exact _c11 _E 11 F o xc Q f N C.2 B.2 A E.1 P
              .obtain xd|xd:=lt_or_ge ((r-e)/2) 24
               .exact _c11 _E 12 xc xd C.1 B.1 K G E.2 P
               .obtain xe|xe:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 4
                .exact _c11 _E 13 F xd xe Q f N C.2 B.2 A E.1 P
                .obtain xf|xf:=lt_or_ge ((r-e)/2) 32
                 .exact _c11 _E 14 xe xf C.1 B.1 K G E.2 P
                 .obtain xg|xg:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 5
                  .exact _c11 _E 15 F xf xg Q f N C.2 B.2 A E.1 P
                  .obtain xh|xh:=lt_or_ge ((r-e)/2) 40
                   .exact _c11 _E 16 xg xh C.1 B.1 K G E.2 P
                   .obtain xi|xi:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 6
                    .exact _c11 _E 17 F xh xi Q f N C.2 B.2 A E.1 P
                    .obtain xj|xj:=lt_or_ge ((r-e)/2) 48
                     .exact _c11 _E 18 xi xj C.1 B.1 K G E.2 P
                     .obtain xk|xk:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 7
                      .exact _c11 _E 19 F xj xk Q f N C.2 B.2 A E.1 P
                      .obtain xl|xl:=lt_or_ge ((r-e)/2) 56
                       .exact _c11 _E 20 xk xl C.1 B.1 K G E.2 P
                       .obtain xm|xm:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 8
                        .exact _c11 _E 21 F xl xm Q f N C.2 B.2 A E.1 P
                        .obtain xn|xn:=lt_or_ge ((r-e)/2) 64
                         .exact _c11 _E 22 xm xn C.1 B.1 K G E.2 P
                         .obtain xo|xo:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 9
                          .exact _c11 _E 23 F xn xo Q f N C.2 B.2 A E.1 P
                          .obtain xp|xp:=lt_or_ge ((r-e)/2) 72
                           .exact _c11 _E 24 xo xp C.1 B.1 K G E.2 P
                           .obtain xq|xq:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 10
                            .exact _c11 _E 25 F xp xq Q f N C.2 B.2 A E.1 P
                            .obtain xr|xr:=lt_or_ge ((r-e)/2) 80
                             .exact _c11 _E 26 xq xr C.1 B.1 K G E.2 P
                             .obtain xs|xs:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 11
                              .exact _c11 _E 27 F xr xs Q f N C.2 B.2 A E.1 P
                              .obtain xt|xt:=lt_or_ge ((r-e)/2) 88
                               .exact _c11 _E 28 xs xt C.1 B.1 K G E.2 P
                               .obtain xu|xu:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 12
                                .exact _c11 _E 29 F xt xu Q f N C.2 B.2 A E.1 P
                                .obtain xv|xv:=lt_or_ge ((r-e)/2) 96
                                 .exact _c11 _E 30 xu xv C.1 B.1 K G E.2 P
                                 .obtain xw|xw:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 13
                                  .exact _c11 _E 31 F xv xw Q f N C.2 B.2 A E.1 P
                                  .obtain xx|xx:=lt_or_ge ((r-e)/2) 104
                                   .exact _c12 _E 0 xw xx C.1 B.1 K G E.2 P
                                   .obtain xy|xy:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 14
                                    .exact _c12 _E 1 F xx xy Q f N C.2 B.2 A E.1 P
                                    .obtain xz|xz:=lt_or_ge ((r-e)/2) 112
                                     .exact _c12 _E 2 xy xz C.1 B.1 K G E.2 P
                                     .obtain xA|xA:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 15
                                      .exact _c12 _E 3 F xz xA Q f N C.2 B.2 A E.1 P
                                      .obtain xB|xB:=lt_or_ge ((r-e)/2) 120
                                       .exact _c12 _E 4 xA xB C.1 B.1 K G E.2 P
                                       .obtain xC|xC:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 16
                                        .exact _c12 _E 5 F xB xC Q f N C.2 B.2 A E.1 P
                                        .obtain xD|xD:=lt_or_ge ((r-e)/2) 128
                                         .exact _c12 _E 6 xC xD C.1 B.1 K G E.2 P
                                         .obtain xE|xE:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 17
                                          .exact _c12 _E 7 F xD xE Q f N C.2 B.2 A E.1 P
                                          .obtain xF|xF:=lt_or_ge ((r-e)/2) 136
                                           .exact _c12 _E 8 xE xF C.1 B.1 K G E.2 P
                                           .obtain xG|xG:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 18
                                            .exact _c12 _E 9 F xF xG Q f N C.2 B.2 A E.1 P
                                            .obtain xH|xH:=lt_or_ge ((r-e)/2) 144
                                             .exact _c12 _E 10 xG xH C.1 B.1 K G E.2 P
                                             .obtain xI|xI:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 19
                                              .exact _c12 _E 11 F xH xI Q f N C.2 B.2 A E.1 P
                                              .obtain xJ|xJ:=lt_or_ge ((r-e)/2) 152
                                               .exact _c12 _E 12 xI xJ C.1 B.1 K G E.2 P
                                               .obtain xK|xK:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 20
                                                .exact _c12 _E 13 F xJ xK Q f N C.2 B.2 A E.1 P
                                                .obtain xL|xL:=lt_or_ge ((r-e)/2) 160
                                                 .exact _c12 _E 14 xK xL C.1 B.1 K G E.2 P
                                                 .obtain xM|xM:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 21
                                                  .exact _c12 _E 15 F xL xM Q f N C.2 B.2 A E.1 P
                                                  .obtain xN|xN:=lt_or_ge ((r-e)/2) 168
                                                   .exact _c12 _E 16 xM xN C.1 B.1 K G E.2 P
                                                   .obtain xO|xO:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 22
                                                    .exact _c12 _E 17 F xN xO Q f N C.2 B.2 A E.1 P
                                                    .obtain xP|xP:=lt_or_ge ((r-e)/2) 176
                                                     .exact _c12 _E 18 xO xP C.1 B.1 K G E.2 P
                                                     .obtain xQ|xQ:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 23
                                                      .exact _c12 _E 19 F xP xQ Q f N C.2 B.2 A E.1 P
                                                      .obtain xR|xR:=lt_or_ge ((r-e)/2) 184
                                                       .exact _c12 _E 20 xQ xR C.1 B.1 K G E.2 P
                                                       .obtain xS|xS:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 24
                                                        .exact _c12 _E 21 F xR xS Q f N C.2 B.2 A E.1 P
                                                        .obtain xT|xT:=lt_or_ge ((r-e)/2) 192
                                                         .exact _c12 _E 22 xS xT C.1 B.1 K G E.2 P
                                                         .obtain xU|xU:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 25
                                                          .exact _c12 _E 23 F xT xU Q f N C.2 B.2 A E.1 P
                                                          .obtain xV|xV:=lt_or_ge ((r-e)/2) 200
                                                           .exact _c12 _E 24 xU xV C.1 B.1 K G E.2 P
                                                           .obtain xX|xX:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 26
                                                            .exact _c12 _E 25 F xV xX Q f N C.2 B.2 A E.1 P
                                                            .exact _c12 _E 26 F xX Q N B.1 K A G E.2 P
           .exact _c12 _E 27 F c Q f N C.2 B.1 A G P
      .exact _c8 _E 5 F N V M B.1 xa A G P xb
      .obtain s|s:=lt_or_ge e 1
       .exact _c12 _E 28 F s N B.1 K A G xb m
       .obtain c|c:=lt_or_ge k 1
        .exact _c2 _E 17 x s c S C.2 M.2 A m
        .exact _c12 _E 29 F x c N C.2 M.2 B.1 A G P
    .obtain O|O:=O
     .exact _c12 _E 30 F N B.1 K O A G xb m
     .obtain M|M|M:=M
      .obtain s|s:=lt_or_ge i 1
       .obtain q|q|q:=q
        .exact _c12 _E 31 F N V M B.1 K q A G m
        .exact _c13 _E 0 F s V M B.1 K q A G m
        .obtain T|T:=lt_or_ge v 1
         .exact _c13 _E 1 F T N V M B.1 O.2 q A G
         .obtain Q|Q:=lt_or_ge ((r-e)/2) 9
          .exact _c13 _E 2 Q V C.1 M q A
          .obtain W|W|W|W|W:=W
           .exact _c13 _E 3 F Q N C.2 W B.1 H q A m
           .exact _c13 _E 4 F N xY V W B.1 H q A m
           .exact _c7 _E 31 V M W
           .exact _c8 _E 0 V M W.2
           .obtain U|U:=lt_or_ge k 2
            .exact _c13 _E 5 U s T q m
            .obtain o|o:=lt_or_ge w 0
             .obtain xc|xc:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 2
              .exact _c13 _E 6 F U o xc Q N C.2 B.2 H A E.1
              .obtain xd|xd:=lt_or_ge ((r-e)/2) 17
               .exact _c13 _E 7 xc xd C.1 B.1 q A G E.2
               .obtain xe|xe:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 3
                .exact _c13 _E 8 F U o xd xe N C.2 B.2 H A E.1
                .obtain xf|xf:=lt_or_ge ((r-e)/2) 25
                 .exact _c13 _E 9 xe xf C.1 B.1 q A G E.2
                 .obtain xg|xg:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 4
                  .exact _c13 _E 10 F U o xf xg N C.2 B.2 H A E.1
                  .obtain xh|xh:=lt_or_ge ((r-e)/2) 33
                   .exact _c13 _E 11 xg xh C.1 B.1 q A G E.2
                   .obtain xi|xi:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 5
                    .exact _c13 _E 12 F U o xh xi N C.2 B.2 H A E.1
                    .obtain xj|xj:=lt_or_ge ((r-e)/2) 41
                     .exact _c13 _E 13 xi xj C.1 B.1 q A G E.2
                     .obtain xk|xk:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 6
                      .exact _c13 _E 14 F U o xj xk N C.2 B.2 H A E.1
                      .obtain xl|xl:=lt_or_ge ((r-e)/2) 49
                       .exact _c13 _E 15 xk xl C.1 B.1 q A G E.2
                       .obtain xm|xm:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 7
                        .exact _c13 _E 16 F U o xl xm N C.2 B.2 H A E.1
                        .obtain xn|xn:=lt_or_ge ((r-e)/2) 57
                         .exact _c13 _E 17 xm xn C.1 B.1 q A G E.2
                         .obtain xo|xo:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 8
                          .exact _c13 _E 18 F U o xn xo N C.2 B.2 H A E.1
                          .obtain xp|xp:=lt_or_ge ((r-e)/2) 65
                           .exact _c13 _E 19 xo xp C.1 B.1 q A G E.2
                           .obtain xq|xq:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 9
                            .exact _c13 _E 20 F U o xp xq N C.2 B.2 H A E.1
                            .obtain xr|xr:=lt_or_ge ((r-e)/2) 73
                             .exact _c13 _E 21 xq xr C.1 B.1 q A G E.2
                             .obtain xs|xs:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 10
                              .exact _c13 _E 22 F U o xr xs N C.2 B.2 H A E.1
                              .obtain xt|xt:=lt_or_ge ((r-e)/2) 81
                               .exact _c13 _E 23 xs xt C.1 B.1 q A G E.2
                               .obtain xu|xu:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 11
                                .exact _c13 _E 24 F U o xt xu N C.2 B.2 H A E.1
                                .obtain xv|xv:=lt_or_ge ((r-e)/2) 89
                                 .exact _c13 _E 25 xu xv C.1 B.1 q A G E.2
                                 .obtain xw|xw:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 12
                                  .exact _c13 _E 26 F U o xv xw N C.2 B.2 H A E.1
                                  .obtain xx|xx:=lt_or_ge ((r-e)/2) 97
                                   .exact _c13 _E 27 xw xx C.1 B.1 q A G E.2
                                   .obtain xy|xy:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 13
                                    .exact _c13 _E 28 F U o xx xy N C.2 B.2 H A E.1
                                    .obtain xz|xz:=lt_or_ge ((r-e)/2) 105
                                     .exact _c13 _E 29 xy xz C.1 B.1 q A G E.2
                                     .obtain xA|xA:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 14
                                      .exact _c13 _E 30 F U o xz xA N C.2 B.2 H A E.1
                                      .obtain xB|xB:=lt_or_ge ((r-e)/2) 113
                                       .exact _c13 _E 31 xA xB C.1 B.1 q A G E.2
                                       .obtain xC|xC:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 15
                                        .exact _c14 _E 0 F U o xB xC N C.2 B.2 H A E.1
                                        .obtain xD|xD:=lt_or_ge ((r-e)/2) 121
                                         .exact _c14 _E 1 xC xD C.1 B.1 q A G E.2
                                         .obtain xE|xE:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 16
                                          .exact _c14 _E 2 F U o xD xE N C.2 B.2 H A E.1
                                          .obtain xF|xF:=lt_or_ge ((r-e)/2) 129
                                           .exact _c14 _E 3 xE xF C.1 B.1 q A G E.2
                                           .obtain xG|xG:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 17
                                            .exact _c14 _E 4 F U o xF xG N C.2 B.2 H A E.1
                                            .obtain xH|xH:=lt_or_ge ((r-e)/2) 137
                                             .exact _c14 _E 5 xG xH C.1 B.1 q A G E.2
                                             .obtain xI|xI:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 18
                                              .exact _c14 _E 6 F U o xH xI N C.2 B.2 H A E.1
                                              .obtain xJ|xJ:=lt_or_ge ((r-e)/2) 145
                                               .exact _c14 _E 7 xI xJ C.1 B.1 q A G E.2
                                               .obtain xK|xK:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 19
                                                .exact _c14 _E 8 F U o xJ xK N C.2 B.2 H A E.1
                                                .obtain xL|xL:=lt_or_ge ((r-e)/2) 153
                                                 .exact _c14 _E 9 xK xL C.1 B.1 q A G E.2
                                                 .obtain xM|xM:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 20
                                                  .exact _c14 _E 10 F U o xL xM N C.2 B.2 H A E.1
                                                  .obtain xN|xN:=lt_or_ge ((r-e)/2) 161
                                                   .exact _c14 _E 11 xM xN C.1 B.1 q A G E.2
                                                   .obtain xO|xO:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 21
                                                    .exact _c14 _E 12 F U o xN xO N C.2 B.2 H A E.1
                                                    .obtain xP|xP:=lt_or_ge ((r-e)/2) 169
                                                     .exact _c14 _E 13 xO xP C.1 B.1 q A G E.2
                                                     .obtain xQ|xQ:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 22
                                                      .exact _c14 _E 14 F U o xP xQ N C.2 B.2 H A E.1
                                                      .obtain xR|xR:=lt_or_ge ((r-e)/2) 177
                                                       .exact _c14 _E 15 xQ xR C.1 B.1 q A G E.2
                                                       .obtain xS|xS:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 23
                                                        .exact _c14 _E 16 F U o xR xS N C.2 B.2 H A E.1
                                                        .obtain xT|xT:=lt_or_ge ((r-e)/2) 185
                                                         .exact _c14 _E 17 xS xT C.1 B.1 q A G E.2
                                                         .obtain xU|xU:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 24
                                                          .exact _c14 _E 18 F U o xT xU N C.2 B.2 H A E.1
                                                          .obtain xV|xV:=lt_or_ge ((r-e)/2) 193
                                                           .exact _c14 _E 19 xU xV C.1 B.1 q A G E.2
                                                           .obtain xX|xX:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 25
                                                            .exact _c14 _E 20 F U o xV xX N C.2 B.2 H A E.1
                                                            .obtain ya|ya:=lt_or_ge ((r-e)/2) 201
                                                             .exact _c14 _E 21 xX ya C.1 B.1 q A G E.2
                                                             .obtain yb|yb:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 26
                                                              .exact _c14 _E 22 F U o ya yb N C.2 B.2 H A E.1
                                                              .exact _c14 _E 23 F U yb N B.1 H q A G E.2
             .exact _c14 _E 24 F U o Q C.2 B.1 H A G m
       .exact _c14 _E 25 F s V M B.1 H K O.2 A G
      .exact _c14 _E 26 F N V M B.1 H O.1 O.2 A G
      .exact _c14 _E 27 F N M.2 B.1 H O.1 O.2 A G
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .have O:0 <= i:=ii
  have B:i+v <= 1:=iv
  have C:e <= 1:=eu
  have M:0 <= k+i:=_elKI ki
  have E:4*v-3*i <= 2*k-w:=_elSO so bn
  have F:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=lo
  have G:16 <= ((2:ℤ)^l):=lh
  have H:8*((2:ℤ)^l) <= g:=upp
  have K:v <= e:=_elVE ii iv vn en ve
  have N:g <= r:=gr
  have A:2*g <= w+r \/ 2*g-i <= r:=far
  by_contra! hn
  have L:1+(2501)*k+(2505)*r+(-4999)*e+(-441)*w+(-2499)*g+(2943)*i+(-9999)*v+(2500)*((2:ℤ)^l*D) <= 0:=by clear * - hn;omega
  obtain A|A:=A
  .exact _c14 _E 28 L F G H B K N A C E
  .exact _c14 _E 29 L F G H B K A C M E
 .have T:0 <= i:=ii
  have c:0 <= v:=vn
  have U:i+v <= 1:=iv
  have B:e <= 1:=eu
  have f:0 <= r:=rn
  have H:4*v-3*i <= 2*k-w:=_elSO so bn
  have K:16 <= ((2:ℤ)^l):=lh
  have L:r-e <= 2*((r-e)/2) /\ 2*((r-e)/2) <= r-e:=_elMod2 er
  have M:8*((2:ℤ)^l) <= g:=upp
  have m:v <= e:=_elVE ii iv vn en ve
  have A:k <= r-w /\ r-w <= k:=_elEq' kn
  have V:g-((2:ℤ)^l*D) <= r+i:=lg
  have P:v <= 0 \/ 2 <= r:=_elVR ii iv vn vr
  have E:g-((2:ℤ)^l*D) <= 16*((g-(2:ℤ)^l*D)/16) /\ 16*((g-(2:ℤ)^l*D)/16) <= g-((2:ℤ)^l*D):=by clear * - ds gd ii iv vn eu en;omega
  by_contra! hn
  have N:1+(2501)*k+(2505)*r+(-4999)*e+(-441)*w+(-2499)*g+(2943)*i+(-9999)*v+(2500)*((2:ℤ)^l*D) <= 0:=by clear * - hn;omega
  obtain S|S:=lt_or_ge ((r-e)/2) 0
  .exact _c0 _E 0 S L.1 B f
  .obtain O|O:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 1
   .obtain P|P:=P
    .obtain F|F:=lt_or_ge e 1
     .exact _c14 _E 30 N O F K M A.2 V P E.1 f H
     .obtain G|G:=lt_or_ge k 0
      .exact _c1 _E 4 S F G c L.2 U A.2 H
      .obtain C|C:=lt_or_ge i 1
       .obtain Q|Q:=lt_or_ge k 1
        .exact _c1 _E 5 S F C Q c L.2 A.2 H
        .exact _c14 _E 31 N S O Q T K L.2 M A.1 P E.1 B
       .exact _c15 _E 0 N S O G C K L.2 M A.1 P E.1 B
    .obtain F|F:=lt_or_ge i 1
     .obtain G|G:=lt_or_ge v 1
      .exact _c15 _E 1 N O G T K M A.2 P E.1 B H
      .obtain C|C:=lt_or_ge ((r-e)/2) 1
       .exact _c1 _E 10 C L.1 P B
       .obtain Q|Q:=lt_or_ge k 3
        .exact _c4 _E 19 F G C Q L.2 m A.2 H
        .exact _c15 _E 2 N O C Q T K L.2 M m A.1 E.1 B
     .exact _c15 _E 3 N O F K M U A.2 P E.1 B H
   .obtain W|W:=lt_or_ge i 1
    .obtain F|F:=lt_or_ge v 1
     .exact _c15 _E 4 N O W F K M A.2 V E.2 B H
     .obtain G|G:=lt_or_ge ((r-e)/2) 8
      .exact _c15 _E 5 O W G L.1 V E.2 B
      .obtain C|C:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 2
       .exact _c15 _E 6 N G C T K L.2 M U A.2 E.1 B H
       .exact _c15 _E 7 N C T K M U A.2 V E.2 B H
    .exact _c15 _E 8 N O W K M U A.2 V E.2 B H
 .have step2:0 <= (2:ℤ)^l*D \/ k-r+w <= 1*(2:ℤ)^l \/ 3*(2:ℤ)^l <= k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    .exact Or.inl ok
    obtain ⟨p,hp'⟩:=parity ngt
    rcases lt_or_ge p 1 with pp|pp
    .right;left;have mul:=mul_le_mul_of_nonneg_left (show p <= 0 by omega) hp.le
     linarith only[hp',mul]
    .right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have step4:0 <= (2:ℤ)^l*D \/ k-r+w <= 3*(2:ℤ)^l \/ 5*(2:ℤ)^l <= k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    .exact Or.inl ok
    obtain ⟨p,hp'⟩:=parity ngt
    rcases lt_or_ge p 2 with pp|pp
    .right;left;have mul:=mul_le_mul_of_nonneg_left (show p <= 1 by omega) hp.le
     linarith only[hp',mul]
    .right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have step6:0 <= (2:ℤ)^l*D \/ k-r+w <= 5*(2:ℤ)^l \/ 7*(2:ℤ)^l <= k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    .exact Or.inl ok
    obtain ⟨p,hp'⟩:=parity ngt
    rcases lt_or_ge p 3 with pp|pp
    .right;left;have mul:=mul_le_mul_of_nonneg_left (show p <= 2 by omega) hp.le
     linarith only[hp',mul]
    .right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have step8:0 <= (2:ℤ)^l*D \/ k-r+w <= 7*(2:ℤ)^l \/ 9*(2:ℤ)^l <= k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    .exact Or.inl ok
    obtain ⟨p,hp'⟩:=parity ngt
    rcases lt_or_ge p 4 with pp|pp
    .right;left;have mul:=mul_le_mul_of_nonneg_left (show p <= 3 by omega) hp.le
     linarith only[hp',mul]
    .right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have step10:0 <= (2:ℤ)^l*D \/ k-r+w <= 9*(2:ℤ)^l \/ 11*(2:ℤ)^l <= k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    .exact Or.inl ok
    obtain ⟨p,hp'⟩:=parity ngt
    rcases lt_or_ge p 5 with pp|pp
    .right;left;have mul:=mul_le_mul_of_nonneg_left (show p <= 4 by omega) hp.le
     linarith only[hp',mul]
    .right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have step12:0 <= (2:ℤ)^l*D \/ k-r+w <= 11*(2:ℤ)^l \/ 13*(2:ℤ)^l <= k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    .exact Or.inl ok
    obtain ⟨p,hp'⟩:=parity ngt
    rcases lt_or_ge p 6 with pp|pp
    .right;left;have mul:=mul_le_mul_of_nonneg_left (show p <= 5 by omega) hp.le
     linarith only[hp',mul]
    .right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have step14:0 <= (2:ℤ)^l*D \/ k-r+w <= 13*(2:ℤ)^l \/ 15*(2:ℤ)^l <= k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    .exact Or.inl ok
    obtain ⟨p,hp'⟩:=parity ngt
    rcases lt_or_ge p 7 with pp|pp
    .right;left;have mul:=mul_le_mul_of_nonneg_left (show p <= 6 by omega) hp.le
     linarith only[hp',mul]
    .right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have step16:0 <= (2:ℤ)^l*D \/ k-r+w <= 15*(2:ℤ)^l \/ 17*(2:ℤ)^l <= k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    .exact Or.inl ok
    obtain ⟨p,hp'⟩:=parity ngt
    rcases lt_or_ge p 8 with pp|pp
    .right;left;have mul:=mul_le_mul_of_nonneg_left (show p <= 7 by omega) hp.le
     linarith only[hp',mul]
    .right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have gap75:g <= 8*(2:ℤ)^l \/ 16*(2:ℤ)^l <= g:=by
    rcases le_or_gt g (8*(2:ℤ)^l) with e0|e0
    .exact Or.inl e0
    right
    have v75:=Int.le_of_dvd (sub_pos.mpr e0) (dvd_sub gg dvd_rfl)
    omega
  have C:0 <= i:=ii
  have N:i+v <= 1:=iv
  have E:e <= 1:=eu
  have O:4*v-3*i <= 2*k-w:=_elSO so bn
  have P:0 <= a:=an
  have K:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=lo
  have F:16 <= ((2:ℤ)^l):=lh
  have Q:8*((2:ℤ)^l) <= g:=upp
  have L:w <= 2*g+a-r /\ 2*g+a-r <= w:=_elEq' wm
  have M:w <= 2*r+i-4*v:=wv
  have S:5*w <= 4*g+4*r-2*e+5*i+2:=wp
  have G:v <= 0 \/ a <= 1 /\ 1 <= a:=_elVA ii iv vn va
  have A:0 <= ((2:ℤ)^l*D) \/ k-r+w <= 9*((2:ℤ)^l) \/ 11*((2:ℤ)^l) <= k-r+w:=by clear * - step10 ii iv vn eu en;omega
  have B:g <= 8*((2:ℤ)^l) \/ 16*((2:ℤ)^l) <= g:=by clear * - gap75 ii iv vn eu en;omega
  by_contra! hn
  have H:1+(2501)*k+(2505)*r+(-4999)*e+(-441)*w+(-2499)*g+(2943)*i+(-9999)*v+(2500)*((2:ℤ)^l*D) <= 0:=by clear * - hn;omega
  obtain A|A|A:=A
  .exact _c15 _E 9 H C P F Q N L.2 M A E O
  .exact _c15 _E 10 H C P K F Q N L.2 A E O
  .obtain B|B:=B
   .obtain G|G:=G
    .exact _c15 _E 11 H C K F M S G A B E
    .exact _c15 _E 12 H C K F L.1 M S G.1 A B E
   .exact _c15 _E 13 H C P K F N L.2 M B E O
def T75L302 : ueU := ⟨2501,2505,-4999,-441,-2500,6551,-9999,2500,0⟩
theorem T75gL302 {j l:ℕ} (lj:l+3 <= j) (hl:4 <= l) : T75L302.Good72 0 j l := by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 let _E:List Int:=[r,w,e,k,i,v,g,2 ^ l * D,2 ^ l,(r - e) / 2,0,(g - (2 ^ l * D)) / 16,a,0,0,0,0,0,0,0,0,0,0,0,0,0,(r - (2 ^ l) - e) / 2]
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:16∣(2:ℤ)^l:=show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)
 have hh75:2∣(2:ℤ)^l:=dvd_trans (by decide : (2:ℤ)∣16) pd
 have gd:128∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g -> 8*(2:ℤ)^l <= g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0) := (ng hn).1
 have lh:(16:ℤ) <= 2^l:=show (2:ℤ)^4 <= 2^l from pow_le_pow_right₀ (by decide) hl
 have parity (hn:(2:ℤ)^l*D<0) := (ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [ueU.value,T75L302,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false, if_false]
  have K:0 <= i:=ii
  have y:0 <= v:=vn
  have P:i+v <= 1:=iv
  have L:e <= 1:=eu
  have x:0 <= r:=rn
  have xa:0 <= k+i:=_elKI ki
  have T:4*v-3*i <= 2*k-w:=_elSO so bn
  have xX:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=lo
  have N:16 <= ((2:ℤ)^l):=lh
  have B:r-e <= 2*((r-e)/2) /\ 2*((r-e)/2) <= r-e:=_elMod2 er
  have H:k-r+w <= -((2:ℤ)^l) \/ ((2:ℤ)^l) <= k-r+w \/ k-r+w <= 0 /\ 0 <= k-r+w:=_elStp stp
  have c:0 <= ((2:ℤ)^l*D) \/ k-r+w <= -3*((2:ℤ)^l) \/ 3*((2:ℤ)^l) <= k-r+w \/ k-r+w <= ((2:ℤ)^l) /\ ((2:ℤ)^l) <= k-r+w \/ k-r+w <= -((2:ℤ)^l) /\ -((2:ℤ)^l) <= k-r+w:=_elMov mov
  have E:g <= 0 /\ 0 <= g:=_elEq' g0
  have s:w <= r+i:=wi
  have M:0 <= w \/ -w <= k:=_elZero zero
  have V:v <= 0 \/ 2 <= r /\ w <= 0:=_elZ3a ii iv vn z3
  have U:v <= 0 \/ 0 <= w \/ 1-w <= k:=_elZ3b ii iv vn z3
  have A:i+v <= 0 \/ e <= 0:=_elND ii iv vn en eu nd
  have q:r <= 0 \/ 2 <= r \/ w <= 0 \/ 2 <= w \/ k <= 1:=_elSH sh
  have F:r-k-w <= ((2:ℤ)^l*D) \/ k-r+w <= ((2:ℤ)^l*D):=_elZL zl
  have G:g-((2:ℤ)^l*D) <= 16*((g-(2:ℤ)^l*D)/16) /\ 16*((g-(2:ℤ)^l*D)/16) <= g-((2:ℤ)^l*D):=by clear * - ds gd ii iv vn eu en;omega
  have xW:r-((2:ℤ)^l)-e <= 2*((r-(2:ℤ)^l-e)/2) /\ 2*((r-(2:ℤ)^l-e)/2) <= r-((2:ℤ)^l)-e:=by clear * - er hh75 ii iv vn eu en;omega
  by_contra! hn
  have C:1+(2501)*k+(2505)*r+(-4999)*e+(-441)*w+(-2500)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D) <= 0:=by clear * - hn g0;omega
  obtain M|M:=M
  .obtain F|F:=F
   .obtain A|A:=A
    .obtain o|o:=lt_or_ge ((r-e)/2) 0
     .exact _c0 _E 0 o B.1 L x
     .obtain H|H|H:=H
      .exact _c15 _E 14 C N H E.1 M A F L xa T
      .obtain q|q|q|q|q:=q
       .exact _c15 _E 15 C o K N B.2 H E.1 s A q F
       .obtain O|O:=lt_or_ge ((r-e)/2) 1
        .exact _c1 _E 10 O B.1 q L
        .exact _c15 _E 16 C O K N B.2 H E.1 s A F L
       .exact _c15 _E 17 C o K N B.2 H E.1 s A q F
       .obtain O|O:=lt_or_ge ((r-e)/2) 1
        .exact _c2 _E 31 O y B.1 s A q L
        .exact _c15 _E 16 C O K N B.2 H E.1 s A F L
       .exact _c7 _E 19 y N H s A q
      .obtain f|f:=lt_or_ge e 1
       .exact _c15 _E 18 C f H.1 E.1 M A F x T
       .obtain O|O:=lt_or_ge k 1
        .exact _c2 _E 17 o f O y B.2 H.2 A T
        .exact _c15 _E 19 C o O K B.2 H.1 E.1 A F L
    .obtain H|H|H:=H
     .exact _c15 _E 20 C N H E.1 P M A F xa T
     .obtain V|V:=V
      .exact _c15 _E 21 C K N H E.1 s V A F x
      .exact _c15 _E 22 C K N H E.1 P V.1 V.2 A F
     .obtain V|V:=V
      .exact _c15 _E 23 C H.1 E.1 M V A F x T
      .exact _c15 _E 24 C H.1 E.1 P M V.1 A F T
   .obtain A|A:=A
    .obtain o|o:=lt_or_ge ((r-e)/2) 0
     .exact _c0 _E 0 o B.1 L x
     .obtain H|H|H:=H
      .obtain f|f:=lt_or_ge ((r-e)/2) 8
       .exact _c7 _E 27 f y N B.1 H M A L xa
       .obtain O|O:=lt_or_ge e 1
        .exact _c15 _E 25 C f O B.2 E.1 M A F xa T
        .obtain c|c|c|c|c:=c
         .exact _c15 _E 26 C f N B.2 H c E.1 M A L T
         .exact _c15 _E 27 C xX N c E.1 M A L xa T
         .exact _c7 _E 31 N H c
         .exact _c8 _E 0 N H c.2
         .obtain Q|Q:=lt_or_ge k 1
          .obtain W|W:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 1
           .exact _c15 _E 28 C f Q W B.2 M A G.1 L T
           .obtain S|S:=lt_or_ge ((r-(2:ℤ)^l-e)/2) 0
            .exact _c8 _E 2 S y H M A xW.1 L xa
            .exact _c8 _E 3 S O Q y c.2 A xW.2 T
          .exact _c15 _E 29 C f Q K B.2 E.1 M A F L
      .exact _c15 _E 30 C K N H E.1 s A F L x
      .obtain f|f:=lt_or_ge e 1
       .exact _c15 _E 31 C f H.2 E.1 M A F x T
       .obtain O|O:=lt_or_ge k 1
        .exact _c2 _E 17 o f O y B.2 H.2 A T
        .exact _c16 _E 0 C o O K B.2 E.1 M A F L
    .obtain H|H|H:=H
     .obtain xY|xY:=lt_or_ge i 1
      .exact _c16 _E 1 C xY N H E.1 M A F xa T
      .exact _c16 _E 2 C xY N H E.1 P M A F xa
     .exact _c16 _E 3 C K N H E.1 P s M A F
     .obtain V|V:=V
      .exact _c16 _E 4 C H.2 E.1 M V A F x T
      .exact _c16 _E 5 C H.2 E.1 P M V.1 A F T
  .obtain F|F:=F
   .obtain A|A:=A
    .obtain o|o:=lt_or_ge ((r-e)/2) 0
     .exact _c0 _E 0 o B.1 L x
     .obtain H|H|H:=H
      .exact _c16 _E 6 C K N H E.1 M A F L T
      .obtain q|q|q|q|q:=q
       .exact _c15 _E 15 C o K N B.2 H E.1 s A q F
       .obtain O|O:=lt_or_ge ((r-e)/2) 1
        .exact _c1 _E 10 O B.1 q L
        .exact _c15 _E 16 C O K N B.2 H E.1 s A F L
       .exact _c15 _E 17 C o K N B.2 H E.1 s A q F
       .obtain O|O:=lt_or_ge ((r-e)/2) 1
        .exact _c2 _E 31 O y B.1 s A q L
        .exact _c15 _E 16 C O K N B.2 H E.1 s A F L
       .exact _c7 _E 19 y N H s A q
      .obtain f|f:=lt_or_ge e 1
       .exact _c16 _E 7 C f K H.1 E.1 A F x T
       .obtain O|O:=lt_or_ge k 1
        .exact _c2 _E 17 o f O y B.2 H.2 A T
        .exact _c15 _E 19 C o O K B.2 H.1 E.1 A F L
    .obtain H|H|H:=H
     .exact _c16 _E 8 C K N H E.1 P M A F T
     .obtain V|V:=V
      .exact _c15 _E 21 C K N H E.1 s V A F x
      .exact _c15 _E 22 C K N H E.1 P V.1 V.2 A F
     .obtain V|V:=V
      .exact _c16 _E 9 C K H.1 E.1 V A F x T
      .exact _c16 _E 10 C K H.2 E.1 P V.1 V.2 A F
   .obtain A|A:=A
    .obtain o|o:=lt_or_ge ((r-e)/2) 0
     .exact _c0 _E 0 o B.1 L x
     .obtain H|H|H:=H
      .obtain f|f:=lt_or_ge e 1
       .exact _c16 _E 11 C f K N H E.1 M A F T
       .obtain O|O:=lt_or_ge ((r-e)/2) 8
        .exact _c11 _E 4 O N B.1 H M L
        .obtain c|c|c|c|c:=c
         .exact _c16 _E 12 C O K B.2 c E.1 M A L T
         .exact _c16 _E 13 C K xX N c E.1 M A L T
         .exact _c7 _E 31 N H c
         .exact _c8 _E 0 N H c.2
         .obtain Q|Q:=lt_or_ge k 1
          .obtain W|W:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 1
           .exact _c16 _E 14 C O Q W B.2 M A G.1 L T
           .obtain S|S:=lt_or_ge ((r-(2:ℤ)^l-e)/2) 0
            .exact _c11 _E 8 S H M xW.1 L
            .exact _c8 _E 3 S f Q y c.2 A xW.2 T
          .obtain W|W:=lt_or_ge w 0
           .obtain S|S:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 2
            .exact _c16 _E 15 C S O Q W K B.2 A G.1 L
            .obtain m|m:=lt_or_ge ((r-e)/2) 16
             .exact _c11 _E 10 S m B.1 E.1 M F G.2 L
             .obtain xb|xb:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 3
              .exact _c16 _E 16 C m xb Q W K B.2 A G.1 L
              .obtain xc|xc:=lt_or_ge ((r-e)/2) 24
               .exact _c11 _E 12 xb xc B.1 E.1 M F G.2 L
               .obtain xd|xd:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 4
                .exact _c16 _E 17 C xc xd Q W K B.2 A G.1 L
                .obtain xe|xe:=lt_or_ge ((r-e)/2) 32
                 .exact _c11 _E 14 xd xe B.1 E.1 M F G.2 L
                 .obtain xf|xf:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 5
                  .exact _c16 _E 18 C xe xf Q W K B.2 A G.1 L
                  .obtain xg|xg:=lt_or_ge ((r-e)/2) 40
                   .exact _c11 _E 16 xf xg B.1 E.1 M F G.2 L
                   .obtain xh|xh:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 6
                    .exact _c16 _E 19 C xg xh Q W K B.2 A G.1 L
                    .obtain xi|xi:=lt_or_ge ((r-e)/2) 48
                     .exact _c11 _E 18 xh xi B.1 E.1 M F G.2 L
                     .obtain xj|xj:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 7
                      .exact _c16 _E 20 C xi xj Q W K B.2 A G.1 L
                      .obtain xk|xk:=lt_or_ge ((r-e)/2) 56
                       .exact _c11 _E 20 xj xk B.1 E.1 M F G.2 L
                       .obtain xl|xl:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 8
                        .exact _c16 _E 21 C xk xl Q W K B.2 A G.1 L
                        .obtain xm|xm:=lt_or_ge ((r-e)/2) 64
                         .exact _c11 _E 22 xl xm B.1 E.1 M F G.2 L
                         .obtain xn|xn:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 9
                          .exact _c16 _E 22 C xm xn Q W K B.2 A G.1 L
                          .obtain xo|xo:=lt_or_ge ((r-e)/2) 72
                           .exact _c11 _E 24 xn xo B.1 E.1 M F G.2 L
                           .obtain xp|xp:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 10
                            .exact _c16 _E 23 C xo xp Q W K B.2 A G.1 L
                            .obtain xq|xq:=lt_or_ge ((r-e)/2) 80
                             .exact _c11 _E 26 xp xq B.1 E.1 M F G.2 L
                             .obtain xr|xr:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 11
                              .exact _c16 _E 24 C xq xr Q W K B.2 A G.1 L
                              .obtain xs|xs:=lt_or_ge ((r-e)/2) 88
                               .exact _c11 _E 28 xr xs B.1 E.1 M F G.2 L
                               .obtain xt|xt:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 12
                                .exact _c16 _E 25 C xs xt Q W K B.2 A G.1 L
                                .obtain xu|xu:=lt_or_ge ((r-e)/2) 96
                                 .exact _c11 _E 30 xt xu B.1 E.1 M F G.2 L
                                 .obtain xv|xv:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 13
                                  .exact _c16 _E 26 C xu xv Q W K B.2 A G.1 L
                                  .obtain xw|xw:=lt_or_ge ((r-e)/2) 104
                                   .exact _c12 _E 0 xv xw B.1 E.1 M F G.2 L
                                   .obtain xx|xx:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 14
                                    .exact _c16 _E 27 C xw xx Q W K B.2 A G.1 L
                                    .obtain xy|xy:=lt_or_ge ((r-e)/2) 112
                                     .exact _c12 _E 2 xx xy B.1 E.1 M F G.2 L
                                     .obtain xz|xz:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 15
                                      .exact _c16 _E 28 C xy xz Q W K B.2 A G.1 L
                                      .obtain xA|xA:=lt_or_ge ((r-e)/2) 120
                                       .exact _c12 _E 4 xz xA B.1 E.1 M F G.2 L
                                       .obtain xB|xB:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 16
                                        .exact _c16 _E 29 C xA xB Q W K B.2 A G.1 L
                                        .obtain xC|xC:=lt_or_ge ((r-e)/2) 128
                                         .exact _c12 _E 6 xB xC B.1 E.1 M F G.2 L
                                         .obtain xD|xD:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 17
                                          .exact _c16 _E 30 C xC xD Q W K B.2 A G.1 L
                                          .obtain xE|xE:=lt_or_ge ((r-e)/2) 136
                                           .exact _c12 _E 8 xD xE B.1 E.1 M F G.2 L
                                           .obtain xF|xF:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 18
                                            .exact _c16 _E 31 C xE xF Q W K B.2 A G.1 L
                                            .obtain xG|xG:=lt_or_ge ((r-e)/2) 144
                                             .exact _c12 _E 10 xF xG B.1 E.1 M F G.2 L
                                             .obtain xH|xH:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 19
                                              .exact _c17 _E 0 C xG xH Q W K B.2 A G.1 L
                                              .obtain xI|xI:=lt_or_ge ((r-e)/2) 152
                                               .exact _c12 _E 12 xH xI B.1 E.1 M F G.2 L
                                               .obtain xJ|xJ:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 20
                                                .exact _c17 _E 1 C xI xJ Q W K B.2 A G.1 L
                                                .obtain xK|xK:=lt_or_ge ((r-e)/2) 160
                                                 .exact _c12 _E 14 xJ xK B.1 E.1 M F G.2 L
                                                 .obtain xL|xL:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 21
                                                  .exact _c17 _E 2 C xK xL Q W K B.2 A G.1 L
                                                  .obtain xM|xM:=lt_or_ge ((r-e)/2) 168
                                                   .exact _c12 _E 16 xL xM B.1 E.1 M F G.2 L
                                                   .obtain xN|xN:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 22
                                                    .exact _c17 _E 3 C xM xN Q W K B.2 A G.1 L
                                                    .obtain xO|xO:=lt_or_ge ((r-e)/2) 176
                                                     .exact _c12 _E 18 xN xO B.1 E.1 M F G.2 L
                                                     .obtain xP|xP:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 23
                                                      .exact _c17 _E 4 C xO xP Q W K B.2 A G.1 L
                                                      .obtain xQ|xQ:=lt_or_ge ((r-e)/2) 184
                                                       .exact _c12 _E 20 xP xQ B.1 E.1 M F G.2 L
                                                       .obtain xR|xR:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 24
                                                        .exact _c17 _E 5 C xQ xR Q W K B.2 A G.1 L
                                                        .obtain xS|xS:=lt_or_ge ((r-e)/2) 192
                                                         .exact _c12 _E 22 xR xS B.1 E.1 M F G.2 L
                                                         .obtain xT|xT:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 25
                                                          .exact _c17 _E 6 C xS xT Q W K B.2 A G.1 L
                                                          .obtain xU|xU:=lt_or_ge ((r-e)/2) 200
                                                           .exact _c12 _E 24 xT xU B.1 E.1 M F G.2 L
                                                           .obtain xV|xV:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 26
                                                            .exact _c17 _E 7 C xU xV Q W K B.2 A G.1 L
                                                            .exact _c17 _E 8 C xV Q K E.1 M A F G.2 L
           .exact _c17 _E 9 C O Q W K B.2 E.1 A F L
      .exact _c15 _E 30 C K N H E.1 s A F L x
      .obtain f|f:=lt_or_ge e 1
       .exact _c17 _E 10 C f K E.1 M A F x T
       .obtain O|O:=lt_or_ge k 1
        .exact _c2 _E 17 o f O y B.2 H.2 A T
        .exact _c17 _E 11 C o O K B.2 H.2 E.1 A F L
    .obtain V|V:=V
     .exact _c17 _E 12 C K E.1 M V A F x T
     .obtain H|H|H:=H
      .obtain f|f:=lt_or_ge i 1
       .obtain U|U|U:=U
        .exact _c17 _E 13 C K N H E.1 M U A F T
        .exact _c17 _E 14 C f N H E.1 M U A F T
        .obtain xZ|xZ:=lt_or_ge v 1
         .exact _c17 _E 15 C xZ K N H E.1 V.2 U A F
         .obtain Q|Q:=lt_or_ge ((r-e)/2) 9
          .exact _c13 _E 2 Q N B.1 H U A
          .obtain c|c|c|c|c:=c
           .exact _c17 _E 16 C Q K B.2 c E.1 P U A T
           .exact _c17 _E 17 C K xX N c E.1 P U A T
           .exact _c7 _E 31 N H c
           .exact _c8 _E 0 N H c.2
           .obtain S|S:=lt_or_ge k 2
            .exact _c13 _E 5 S f xZ U T
            .obtain m|m:=lt_or_ge w 0
             .obtain xb|xb:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 2
              .exact _c17 _E 18 C S m xb Q K B.2 P A G.1
              .obtain xc|xc:=lt_or_ge ((r-e)/2) 17
               .exact _c13 _E 7 xb xc B.1 E.1 U A F G.2
               .obtain xd|xd:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 3
                .exact _c17 _E 19 C S m xc xd K B.2 P A G.1
                .obtain xe|xe:=lt_or_ge ((r-e)/2) 25
                 .exact _c13 _E 9 xd xe B.1 E.1 U A F G.2
                 .obtain xf|xf:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 4
                  .exact _c17 _E 20 C S m xe xf K B.2 P A G.1
                  .obtain xg|xg:=lt_or_ge ((r-e)/2) 33
                   .exact _c13 _E 11 xf xg B.1 E.1 U A F G.2
                   .obtain xh|xh:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 5
                    .exact _c17 _E 21 C S m xg xh K B.2 P A G.1
                    .obtain xi|xi:=lt_or_ge ((r-e)/2) 41
                     .exact _c13 _E 13 xh xi B.1 E.1 U A F G.2
                     .obtain xj|xj:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 6
                      .exact _c17 _E 22 C S m xi xj K B.2 P A G.1
                      .obtain xk|xk:=lt_or_ge ((r-e)/2) 49
                       .exact _c13 _E 15 xj xk B.1 E.1 U A F G.2
                       .obtain xl|xl:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 7
                        .exact _c17 _E 23 C S m xk xl K B.2 P A G.1
                        .obtain xm|xm:=lt_or_ge ((r-e)/2) 57
                         .exact _c13 _E 17 xl xm B.1 E.1 U A F G.2
                         .obtain xn|xn:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 8
                          .exact _c17 _E 24 C S m xm xn K B.2 P A G.1
                          .obtain xo|xo:=lt_or_ge ((r-e)/2) 65
                           .exact _c13 _E 19 xn xo B.1 E.1 U A F G.2
                           .obtain xp|xp:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 9
                            .exact _c17 _E 25 C S m xo xp K B.2 P A G.1
                            .obtain xq|xq:=lt_or_ge ((r-e)/2) 73
                             .exact _c13 _E 21 xp xq B.1 E.1 U A F G.2
                             .obtain xr|xr:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 10
                              .exact _c17 _E 26 C S m xq xr K B.2 P A G.1
                              .obtain xs|xs:=lt_or_ge ((r-e)/2) 81
                               .exact _c13 _E 23 xr xs B.1 E.1 U A F G.2
                               .obtain xt|xt:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 11
                                .exact _c17 _E 27 C S m xs xt K B.2 P A G.1
                                .obtain xu|xu:=lt_or_ge ((r-e)/2) 89
                                 .exact _c13 _E 25 xt xu B.1 E.1 U A F G.2
                                 .obtain xv|xv:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 12
                                  .exact _c17 _E 28 C S m xu xv K B.2 P A G.1
                                  .obtain xw|xw:=lt_or_ge ((r-e)/2) 97
                                   .exact _c13 _E 27 xv xw B.1 E.1 U A F G.2
                                   .obtain xx|xx:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 13
                                    .exact _c17 _E 29 C S m xw xx K B.2 P A G.1
                                    .obtain xy|xy:=lt_or_ge ((r-e)/2) 105
                                     .exact _c13 _E 29 xx xy B.1 E.1 U A F G.2
                                     .obtain xz|xz:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 14
                                      .exact _c17 _E 30 C S m xy xz K B.2 P A G.1
                                      .obtain xA|xA:=lt_or_ge ((r-e)/2) 113
                                       .exact _c13 _E 31 xz xA B.1 E.1 U A F G.2
                                       .obtain xB|xB:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 15
                                        .exact _c17 _E 31 C S m xA xB K B.2 P A G.1
                                        .obtain xC|xC:=lt_or_ge ((r-e)/2) 121
                                         .exact _c14 _E 1 xB xC B.1 E.1 U A F G.2
                                         .obtain xD|xD:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 16
                                          .exact _c18 _E 0 C S m xC xD K B.2 P A G.1
                                          .obtain xE|xE:=lt_or_ge ((r-e)/2) 129
                                           .exact _c14 _E 3 xD xE B.1 E.1 U A F G.2
                                           .obtain xF|xF:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 17
                                            .exact _c18 _E 1 C S m xE xF K B.2 P A G.1
                                            .obtain xG|xG:=lt_or_ge ((r-e)/2) 137
                                             .exact _c14 _E 5 xF xG B.1 E.1 U A F G.2
                                             .obtain xH|xH:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 18
                                              .exact _c18 _E 2 C S m xG xH K B.2 P A G.1
                                              .obtain xI|xI:=lt_or_ge ((r-e)/2) 145
                                               .exact _c14 _E 7 xH xI B.1 E.1 U A F G.2
                                               .obtain xJ|xJ:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 19
                                                .exact _c18 _E 3 C S m xI xJ K B.2 P A G.1
                                                .obtain xK|xK:=lt_or_ge ((r-e)/2) 153
                                                 .exact _c14 _E 9 xJ xK B.1 E.1 U A F G.2
                                                 .obtain xL|xL:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 20
                                                  .exact _c18 _E 4 C S m xK xL K B.2 P A G.1
                                                  .obtain xM|xM:=lt_or_ge ((r-e)/2) 161
                                                   .exact _c14 _E 11 xL xM B.1 E.1 U A F G.2
                                                   .obtain xN|xN:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 21
                                                    .exact _c18 _E 5 C S m xM xN K B.2 P A G.1
                                                    .obtain xO|xO:=lt_or_ge ((r-e)/2) 169
                                                     .exact _c14 _E 13 xN xO B.1 E.1 U A F G.2
                                                     .obtain xP|xP:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 22
                                                      .exact _c18 _E 6 C S m xO xP K B.2 P A G.1
                                                      .obtain xQ|xQ:=lt_or_ge ((r-e)/2) 177
                                                       .exact _c14 _E 15 xP xQ B.1 E.1 U A F G.2
                                                       .obtain xR|xR:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 23
                                                        .exact _c18 _E 7 C S m xQ xR K B.2 P A G.1
                                                        .obtain xS|xS:=lt_or_ge ((r-e)/2) 185
                                                         .exact _c14 _E 17 xR xS B.1 E.1 U A F G.2
                                                         .obtain xT|xT:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 24
                                                          .exact _c18 _E 8 C S m xS xT K B.2 P A G.1
                                                          .obtain xU|xU:=lt_or_ge ((r-e)/2) 193
                                                           .exact _c14 _E 19 xT xU B.1 E.1 U A F G.2
                                                           .obtain xV|xV:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 25
                                                            .exact _c18 _E 9 C S m xU xV K B.2 P A G.1
                                                            .obtain ya|ya:=lt_or_ge ((r-e)/2) 201
                                                             .exact _c14 _E 21 xV ya B.1 E.1 U A F G.2
                                                             .obtain yb|yb:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 26
                                                              .exact _c18 _E 10 C S m ya yb K B.2 P A G.1
                                                              .exact _c18 _E 11 C S yb K E.1 P U A F G.2
             .exact _c18 _E 12 C S m Q B.2 E.1 P A F T
       .exact _c18 _E 13 C f N H E.1 P M V.2 A F
      .exact _c18 _E 14 C K N H E.1 P V.1 V.2 A F
      .exact _c18 _E 15 C K H.2 E.1 P V.1 V.2 A F
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .have B:0 <= i:=ii
  have L:i+v <= 1:=iv
  have C:e <= 1:=eu
  have M:0 <= k+i:=_elKI ki
  have E:4*v-3*i <= 2*k-w:=_elSO so bn
  have F:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=lo
  have G:16 <= ((2:ℤ)^l):=lh
  have H:8*((2:ℤ)^l) <= g:=upp
  have N:v <= e:=_elVE ii iv vn en ve
  have O:g <= r:=gr
  have A:5*g <= 4*r \/ 2*g <= w+r:=fd
  by_contra! hn
  have K:1+(2501)*k+(2505)*r+(-4999)*e+(-441)*w+(-2500)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D) <= 0:=by clear * - hn;omega
  obtain A|A:=A
  .exact _c18 _E 16 K B F G H L A C M E
  .exact _c18 _E 17 K B F G H N O A C E
 .have N:0 <= i:=ii
  have c:0 <= v:=vn
  have T:i+v <= 1:=iv
  have B:e <= 1:=eu
  have f:0 <= r:=rn
  have G:4*v-3*i <= 2*k-w:=_elSO so bn
  have E:r-e <= 2*((r-e)/2) /\ 2*((r-e)/2) <= r-e:=_elMod2 er
  have m:v <= e:=_elVE ii iv vn en ve
  have C:k <= r-w /\ r-w <= k:=_elEq' kn
  have O:g-((2:ℤ)^l*D) <= r+i:=lg
  have M:v <= 0 \/ 2 <= r:=_elVR ii iv vn vr
  have H:g-((2:ℤ)^l*D) <= 16*((g-(2:ℤ)^l*D)/16) /\ 16*((g-(2:ℤ)^l*D)/16) <= g-((2:ℤ)^l*D):=by clear * - ds gd ii iv vn eu en;omega
  by_contra! hn
  have K:1+(2501)*k+(2505)*r+(-4999)*e+(-441)*w+(-2500)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D) <= 0:=by clear * - hn;omega
  obtain Q|Q:=lt_or_ge ((r-e)/2) 0
  .exact _c0 _E 0 Q E.1 B f
  .obtain U|U:=lt_or_ge e 1
   .exact _c18 _E 18 K U N m C.2 O f G
   .obtain V|V:=lt_or_ge k 0
    .exact _c1 _E 4 Q U V c E.2 T C.2 G
    .obtain M|M:=M
     .obtain L|L:=lt_or_ge i 1
      .obtain A|A:=lt_or_ge k 1
       .exact _c1 _E 5 Q U L A c E.2 C.2 G
       .obtain F|F:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 1
        .exact _c18 _E 19 K Q A F N E.2 C.1 M H.1 B
        .exact _c18 _E 20 K F N C.2 O M H.2 B G
      .obtain A|A:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 1
       .exact _c18 _E 21 K Q V L A E.2 C.1 M H.1 B
       .exact _c18 _E 22 K L A C.2 O M H.2 B G
     .obtain L|L:=lt_or_ge i 1
      .obtain A|A:=lt_or_ge ((r-e)/2) 1
       .exact _c1 _E 10 A E.1 M B
       .obtain F|F:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 1
        .obtain S|S:=lt_or_ge v 1
         .exact _c18 _E 23 K A F S N E.2 C.2 H.1 B G
         .obtain P|P:=lt_or_ge k 3
          .exact _c18 _E 24 U L A S P E.2 C.2 G
          .exact _c18 _E 25 K A F P N E.2 T C.1 H.1 B
        .obtain S|S:=lt_or_ge v 1
         .exact _c18 _E 26 K F S N C.2 O H.2 B G
         .obtain P|P:=lt_or_ge ((r-e)/2) 8
          .exact _c18 _E 27 L F P E.1 O H.2 B
          .obtain W|W:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 2
           .exact _c18 _E 28 K P W N E.2 T C.2 H.1 B G
           .exact _c18 _E 29 K W N m C.2 O H.2 B G
      .obtain A|A:=lt_or_ge ((r-e)/2) 1
       .exact _c1 _E 10 A E.1 M B
       .obtain F|F:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 1
        .exact _c18 _E 30 K L A F E.2 T C.2 H.1 B G
        .exact _c18 _E 31 K L F T C.2 O H.2 B G
 .have step2:0 <= (2:ℤ)^l*D \/ k-r+w <= 1*(2:ℤ)^l \/ 3*(2:ℤ)^l <= k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    .exact Or.inl ok
    obtain ⟨p,hp'⟩:=parity ngt
    rcases lt_or_ge p 1 with pp|pp
    .right;left;have mul:=mul_le_mul_of_nonneg_left (show p <= 0 by omega) hp.le
     linarith only[hp',mul]
    .right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have step4:0 <= (2:ℤ)^l*D \/ k-r+w <= 3*(2:ℤ)^l \/ 5*(2:ℤ)^l <= k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    .exact Or.inl ok
    obtain ⟨p,hp'⟩:=parity ngt
    rcases lt_or_ge p 2 with pp|pp
    .right;left;have mul:=mul_le_mul_of_nonneg_left (show p <= 1 by omega) hp.le
     linarith only[hp',mul]
    .right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have step6:0 <= (2:ℤ)^l*D \/ k-r+w <= 5*(2:ℤ)^l \/ 7*(2:ℤ)^l <= k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    .exact Or.inl ok
    obtain ⟨p,hp'⟩:=parity ngt
    rcases lt_or_ge p 3 with pp|pp
    .right;left;have mul:=mul_le_mul_of_nonneg_left (show p <= 2 by omega) hp.le
     linarith only[hp',mul]
    .right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have step8:0 <= (2:ℤ)^l*D \/ k-r+w <= 7*(2:ℤ)^l \/ 9*(2:ℤ)^l <= k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    .exact Or.inl ok
    obtain ⟨p,hp'⟩:=parity ngt
    rcases lt_or_ge p 4 with pp|pp
    .right;left;have mul:=mul_le_mul_of_nonneg_left (show p <= 3 by omega) hp.le
     linarith only[hp',mul]
    .right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have step10:0 <= (2:ℤ)^l*D \/ k-r+w <= 9*(2:ℤ)^l \/ 11*(2:ℤ)^l <= k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    .exact Or.inl ok
    obtain ⟨p,hp'⟩:=parity ngt
    rcases lt_or_ge p 5 with pp|pp
    .right;left;have mul:=mul_le_mul_of_nonneg_left (show p <= 4 by omega) hp.le
     linarith only[hp',mul]
    .right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have step12:0 <= (2:ℤ)^l*D \/ k-r+w <= 11*(2:ℤ)^l \/ 13*(2:ℤ)^l <= k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    .exact Or.inl ok
    obtain ⟨p,hp'⟩:=parity ngt
    rcases lt_or_ge p 6 with pp|pp
    .right;left;have mul:=mul_le_mul_of_nonneg_left (show p <= 5 by omega) hp.le
     linarith only[hp',mul]
    .right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have step14:0 <= (2:ℤ)^l*D \/ k-r+w <= 13*(2:ℤ)^l \/ 15*(2:ℤ)^l <= k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    .exact Or.inl ok
    obtain ⟨p,hp'⟩:=parity ngt
    rcases lt_or_ge p 7 with pp|pp
    .right;left;have mul:=mul_le_mul_of_nonneg_left (show p <= 6 by omega) hp.le
     linarith only[hp',mul]
    .right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have step16:0 <= (2:ℤ)^l*D \/ k-r+w <= 15*(2:ℤ)^l \/ 17*(2:ℤ)^l <= k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    .exact Or.inl ok
    obtain ⟨p,hp'⟩:=parity ngt
    rcases lt_or_ge p 8 with pp|pp
    .right;left;have mul:=mul_le_mul_of_nonneg_left (show p <= 7 by omega) hp.le
     linarith only[hp',mul]
    .right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have gap75:g <= 8*(2:ℤ)^l \/ 16*(2:ℤ)^l <= g:=by
    rcases le_or_gt g (8*(2:ℤ)^l) with e0|e0
    .exact Or.inl e0
    right
    have v75:=Int.le_of_dvd (sub_pos.mpr e0) (dvd_sub gg dvd_rfl)
    omega
  have C:0 <= i:=ii
  have N:i+v <= 1:=iv
  have E:e <= 1:=eu
  have O:4*v-3*i <= 2*k-w:=_elSO so bn
  have P:0 <= a:=an
  have K:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=lo
  have F:16 <= ((2:ℤ)^l):=lh
  have Q:8*((2:ℤ)^l) <= g:=upp
  have L:w <= 2*g+a-r /\ 2*g+a-r <= w:=_elEq' wm
  have M:w <= 2*r+i-4*v:=wv
  have S:5*w <= 4*g+4*r-2*e+5*i+2:=wp
  have G:v <= 0 \/ a <= 1 /\ 1 <= a:=_elVA ii iv vn va
  have A:0 <= ((2:ℤ)^l*D) \/ k-r+w <= 9*((2:ℤ)^l) \/ 11*((2:ℤ)^l) <= k-r+w:=by clear * - step10 ii iv vn eu en;omega
  have B:g <= 8*((2:ℤ)^l) \/ 16*((2:ℤ)^l) <= g:=by clear * - gap75 ii iv vn eu en;omega
  by_contra! hn
  have H:1+(2501)*k+(2505)*r+(-4999)*e+(-441)*w+(-2500)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D) <= 0:=by clear * - hn;omega
  obtain A|A|A:=A
  .exact _c19 _E 0 H C P F Q N L.2 M A E O
  .exact _c19 _E 1 H C P K F Q N L.2 A E O
  .obtain B|B:=B
   .obtain G|G:=G
    .exact _c19 _E 2 H C K F M S G A B E
    .exact _c19 _E 3 H C K F L.1 M S G.1 A B E
   .exact _c19 _E 4 H C P K F N L.2 M B E O
def T75L118 : ueU := ⟨2501,2505,1,-500,-2499,3002,-9999,2500,0⟩
theorem T75gL118 {j l:ℕ} (lj:l+3 <= j) (hl:l=3) : T75L118.Good72 0 j l := by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 let _E:List Int:=[r,w,e,k,i,v,g,2 ^ l * D,2 ^ l,(r - e) / 2,0,0,a,0,0,0,g / 64,0,0,0,(k - r + w) / 8,0,0,0,(g - (2 ^ l * D)) / 8,0,0,(k - r + w - 8) / 16]
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:8∣(2:ℤ)^l:=show (2:ℤ)^3∣2^l from pow_dvd_pow _ (by omega)
 have hh75:2∣(2:ℤ)^l:=dvd_trans (by decide : (2:ℤ)∣8) pd
 have gd:64∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g -> 8*(2:ℤ)^l <= g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0) := (ng hn).1
 have lh:(2:ℤ)^l=8:=by rw[hl];decide
 have parity (hn:(2:ℤ)^l*D<0) := (ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [ueU.value,T75L118,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false, if_false]
  have N:0 <= i:=ii
  have s:0 <= v:=vn
  have L:i+v <= 1:=iv
  have C:0 <= e:=en
  have x:e <= 1:=eu
  have U:0 <= r:=rn
  have V:0 <= k+i:=_elKI ki
  have M:4*v-3*i <= 2*k-w:=_elSO so bn
  have m:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=lo
  have H:8 <= ((2:ℤ)^l) /\ ((2:ℤ)^l) <= 8:=_elEq lh
  have T:r-e <= 2*((r-e)/2) /\ 2*((r-e)/2) <= r-e:=_elMod2 er
  have A:k-r+w <= -((2:ℤ)^l) \/ ((2:ℤ)^l) <= k-r+w \/ k-r+w <= 0 /\ 0 <= k-r+w:=_elStp stp
  have O:0 <= ((2:ℤ)^l*D) \/ k-r+w <= -3*((2:ℤ)^l) \/ 3*((2:ℤ)^l) <= k-r+w \/ k-r+w <= ((2:ℤ)^l) /\ ((2:ℤ)^l) <= k-r+w \/ k-r+w <= -((2:ℤ)^l) /\ -((2:ℤ)^l) <= k-r+w:=_elMov mov
  have E:g <= 0 /\ 0 <= g:=_elEq' g0
  have f:w <= r+i:=wi
  have K:0 <= w \/ -w <= k:=_elZero zero
  have B:v <= 0 \/ 2 <= r /\ w <= 0:=_elZ3a ii iv vn z3
  have Q:v <= 0 \/ 0 <= w \/ 1-w <= k:=_elZ3b ii iv vn z3
  have S:i+v <= 0 \/ e <= 0:=_elND ii iv vn en eu nd
  have G:r-k-w <= ((2:ℤ)^l*D) \/ k-r+w <= ((2:ℤ)^l*D):=_elZL zl
  have P:0 <= ((2:ℤ)^l*D) \/ k-r+w-8 <= 2*8*((k-r+w-8)/16) /\ 2*8*((k-r+w-8)/16) <= k-r+w-8:=_elPar parity lh
  by_contra! hn
  have F:1+(2501)*k+(2505)*r+(1)*e+(-500)*w+(-2499)*g+(3002)*i+(-9999)*v+(2500)*((2:ℤ)^l*D) <= 0:=by clear * - hn g0;omega
  obtain K|K:=K
  .obtain P|P:=P
   .obtain A|A|A:=A
    .exact _c19 _E 5 F H.1 A E.1 L K C P V M
    .exact _c19 _E 6 F N H.1 A E.1 L f K C P
    .obtain B|B:=B
     .exact _c19 _E 7 F A.2 E.1 K B C P U M
     .exact _c19 _E 8 F A.1 E.1 L K B.1 C P M
   .obtain G|G:=G
    .obtain A|A|A:=A
     .exact _c19 _E 9 F H.1 A E.1 L K G C V M
     .obtain B|B:=B
      .exact _c19 _E 10 F H.1 A E.1 f K B G C U
      .exact _c19 _E 11 F N H.1 A E.1 L B.1 B.2 G C
     .obtain B|B:=B
      .exact _c19 _E 12 F N E.1 f B G C U M
      .exact _c19 _E 13 F A.1 E.1 L K B.1 G C M
    .obtain A|A|A:=A
     .obtain W|W:=lt_or_ge ((r-e)/2) 4
      .obtain S|S:=S
       .exact _c19 _E 14 W s H.1 T.1 A K S x V
       .exact _c19 _E 15 W s H.1 T.1 A L K S V
      .obtain O|O|O|O|O:=O
       .exact _c19 _E 16 F W H.1 T.2 A O E.1 L K C M
       .exact _c19 _E 17 F m H.1 O E.1 L K C V M
       .exact _c19 _E 18 H.1 A O
       .exact _c19 _E 19 H.1 A O.2
       .obtain B|B:=B
        .exact _c19 _E 20 F W m H.2 T.2 E.1 K B G C V
        .obtain c|c:=lt_or_ge i 1
         .exact _c19 _E 21 F W c T.2 E.1 K G C V M
         .exact _c19 _E 22 F W c m H.2 T.2 O.2 E.1 L B.2 C
     .exact _c19 _E 23 F N H.1 A E.1 L f K G C
     .obtain B|B:=B
      .exact _c19 _E 24 F A.2 E.1 K B G C U M
      .exact _c19 _E 25 F A.2 E.1 L K B.1 G C M
  .obtain G|G:=G
   .obtain P|P:=P
    .obtain B|B:=B
     .exact _c19 _E 26 F N E.1 K B C P U M
     .exact _c19 _E 27 F N E.1 L B.1 B.2 G C M
    .obtain A|A|A:=A
     .exact _c19 _E 28 F N H.1 A E.1 L K G C M
     .obtain B|B:=B
      .exact _c19 _E 29 F N H.1 A E.1 f B G C U
      .exact _c19 _E 11 F N H.1 A E.1 L B.1 B.2 G C
     .obtain B|B:=B
      .exact _c19 _E 12 F N E.1 f B G C U M
      .exact _c19 _E 30 F N A.2 E.1 L B.1 B.2 G C
   .obtain B|B:=B
    .exact _c19 _E 31 F N E.1 K B G C U M
    .obtain P|P:=P
     .obtain A|A|A:=A
      .exact _c20 _E 0 F N H.1 A E.1 L K C P M
      .exact _c20 _E 1 F N H.1 A E.1 L B.1 B.2 G C
      .exact _c20 _E 2 F N A.2 E.1 L B.1 B.2 C P
     .obtain A|A|A:=A
      .obtain q|q:=lt_or_ge i 1
       .obtain Q|Q|Q:=Q
        .exact _c20 _E 3 F N H.1 A E.1 K Q G C M
        .exact _c20 _E 4 F q H.1 A E.1 K Q G C M
        .obtain c|c:=lt_or_ge v 1
         .exact _c20 _E 5 F c N H.1 A E.1 B.2 Q G C
         .obtain o|o:=lt_or_ge ((r-e)/2) 5
          .obtain S|S:=S
           .exact _c20 _E 6 c N S
           .exact _c20 _E 7 o H.1 T.1 A Q S
          .obtain O|O|O|O|O:=O
           .exact _c20 _E 8 F o N T.2 O E.1 L Q C M
           .exact _c20 _E 9 F N m H.1 O E.1 L Q C M
           .exact _c19 _E 18 H.1 A O
           .exact _c19 _E 19 H.1 A O.2
           .exact _c20 _E 10 F o N m H.2 T.2 O.2 E.1 L C M
       .exact _c20 _E 11 F q H.1 A E.1 L K B.2 G C
      .exact _c20 _E 1 F N H.1 A E.1 L B.1 B.2 G C
      .exact _c20 _E 12 F N A.2 E.1 L B.1 B.2 G C
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .have B:0 <= i:=ii
  have C:i+v <= 1:=iv
  have M:0 <= k+i:=_elKI ki
  have E:4*v-3*i <= 2*k-w:=_elSO so bn
  have F:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=lo
  have G:8 <= ((2:ℤ)^l) /\ ((2:ℤ)^l) <= 8:=_elEq lh
  have H:8*((2:ℤ)^l) <= g:=upp
  have K:v <= e:=_elVE ii iv vn en ve
  have N:g <= r:=gr
  have A:2*g <= w+r \/ 2*g-i <= r:=far
  by_contra! hn
  have L:1+(2501)*k+(2505)*r+(1)*e+(-500)*w+(-2499)*g+(3002)*i+(-9999)*v+(2500)*((2:ℤ)^l*D) <= 0:=by clear * - hn;omega
  obtain A|A:=A
  .exact _c20 _E 13 L B F G.1 H C K N A E
  .exact _c20 _E 14 L B F G.1 H C K A M E
 .have P:0 <= i:=ii
  have M:i+v <= 1:=iv
  have c:e <= 1:=eu
  have f:0 <= r:=rn
  have B:4*v-3*i <= 2*k-w:=_elSO so bn
  have C:8 <= ((2:ℤ)^l) /\ ((2:ℤ)^l) <= 8:=_elEq lh
  have Q:r-e <= 2*((r-e)/2) /\ 2*((r-e)/2) <= r-e:=_elMod2 er
  have E:8*((2:ℤ)^l) <= g:=upp
  have F:v <= e:=_elVE ii iv vn en ve
  have A:k <= r-w /\ r-w <= k:=_elEq' kn
  have K:g-((2:ℤ)^l*D) <= r+i:=lg
  have N:v <= 0 \/ 2 <= r:=_elVR ii iv vn vr
  have G:g-((2:ℤ)^l*D) <= 8*((g-(2:ℤ)^l*D)/8) /\ 8*((g-(2:ℤ)^l*D)/8) <= g-((2:ℤ)^l*D):=by clear * - ds gd ii iv vn eu en;omega
  by_contra! hn
  have H:1+(2501)*k+(2505)*r+(1)*e+(-500)*w+(-2499)*g+(3002)*i+(-9999)*v+(2500)*((2:ℤ)^l*D) <= 0:=by clear * - hn;omega
  obtain L|L:=lt_or_ge ((g-(2:ℤ)^l*D)/8) 1
  .obtain N|N:=N
   .exact _c20 _E 15 H L C.1 E F A.2 K N G.1 f B
   .exact _c20 _E 16 H L P C.1 E M F A.2 N G.1 B
  .obtain O|O:=lt_or_ge i 1
   .obtain S|S:=lt_or_ge v 1
    .exact _c20 _E 17 H L O S C.1 E F A.2 K G.2 B
    .obtain T|T:=lt_or_ge ((r-e)/2) 4
     .exact _c20 _E 18 L O T Q.1 K G.2 c
     .obtain U|U:=lt_or_ge k 5
      .exact _c20 _E 19 O S T U Q.2 F A.2 B
      .obtain V|V:=lt_or_ge ((r-e)/2) 5
       .exact _c20 _E 20 H U V P C.1 Q.1 E M A.1 K c
       .obtain W|W:=lt_or_ge ((g-(2:ℤ)^l*D)/8) 2
        .exact _c20 _E 21 H V W P C.1 Q.2 E M F A.2 G.1 B
        .exact _c20 _E 22 H W P C.1 E M F A.2 K G.2 B
   .exact _c20 _E 23 H L O C.1 E M F A.2 K G.2 B
 .have m:0 <= i:=ii
  have o:0 <= v:=vn
  have L:i+v <= 1:=iv
  have xb:0 <= e:=en
  have s:e <= 1:=eu
  have U:4*v-3*i <= 2*k-w:=_elSO so bn
  have Q:0 <= a:=an
  have P:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=lo
  have G:8 <= ((2:ℤ)^l) /\ ((2:ℤ)^l) <= 8:=_elEq lh
  have B:r-e <= 2*((r-e)/2) /\ 2*((r-e)/2) <= r-e:=_elMod2 er
  have c:k-r+w <= 8*((k-r+w)/8) /\ 8*((k-r+w)/8) <= k-r+w:=by clear * - td ii iv vn eu en;omega
  have C:g <= 8*8*(g/64) /\ 8*8*(g/64) <= g:=by clear * - gd ii iv vn eu en;omega
  have x:8*((2:ℤ)^l) <= g:=upp
  have S:v <= e:=_elVE ii iv vn en ve
  have A:w <= 2*g+a-r /\ 2*g+a-r <= w:=_elEq' wm
  have y:w <= 2*r+i-4*v:=wv
  have W:5*w <= 4*g+4*r-2*e+5*i+2:=wp
  have F:v <= 0 \/ a <= 1 /\ 1 <= a:=_elVA ii iv vn va
  have f:0 <= ((2:ℤ)^l*D) \/ k-r+w-8 <= 2*8*((k-r+w-8)/16) /\ 2*8*((k-r+w-8)/16) <= k-r+w-8:=_elPar parity lh
  by_contra! hn
  have N:1+(2501)*k+(2505)*r+(1)*e+(-500)*w+(-2499)*g+(3002)*i+(-9999)*v+(2500)*((2:ℤ)^l*D) <= 0:=by clear * - hn;omega
  obtain f|f:=f
  .exact _c20 _E 24 N m Q G.1 x L S A.2 y f U
  .obtain q|q:=lt_or_ge ((k-r+w)/8) 11
   .obtain H|H:=lt_or_ge ((k-r+w-8)/16) 5
    .obtain O|O:=lt_or_ge ((r-e)/2) 24
     .exact _c20 _E 25 H O o Q G.1 B.1 x L A.2 f.1 s U
     .obtain E|E:=lt_or_ge ((k-r+w)/8) 9
      .exact _c20 _E 26 N E m Q P G.1 c.1 x L S A.2 U
      .obtain M|M:=lt_or_ge (g/64) 2
       .obtain F|F:=F
        .exact _c20 _E 27 N O E M Q P G.2 B.2 c.2 C.1 S A.2 F U
        .obtain K|K:=lt_or_ge i 1
         .obtain T|T:=lt_or_ge v 1
          .exact _c20 _E 28 N H O K T P B.2 x S A.2 F.2 f.1 U
          .obtain xa|xa:=lt_or_ge ((r-e)/2) 25
           .exact _c20 _E 29 H K T xa G.1 B.1 x A.2 F.2 f.1 s U
           .exact _c20 _E 30 N E M xa m P G.2 B.2 c.2 C.1 L S A.1 F.1
         .exact _c20 _E 31 N H O K P G.2 B.2 L S A.2 F.2 f.1 U
       .exact _c21 _E 0 N H M m Q P G.2 C.2 L S A.2 f.1 U
    .exact _c21 _E 1 q H c.1 f.2
   .obtain H|H:=lt_or_ge ((r-e)/2) 22
    .obtain O|O:=lt_or_ge e 1
     .exact _c21 _E 2 H O o Q G.1 B.1 x L A.2 y
     .obtain E|E:=lt_or_ge ((r-e)/2) 21
      .exact _c21 _E 3 E o Q G.1 B.1 x L A.2 y s
      .obtain M|M:=lt_or_ge k 45
       .obtain V|V:=lt_or_ge (g/64) 2
        .exact _c21 _E 4 q O E M V o B.2 c.2 C.1 L W
        .exact _c21 _E 5 H V o Q B.1 C.2 L A.2 W s
       .obtain V|V:=lt_or_ge i 1
        .obtain K|K:=lt_or_ge k 46
         .obtain T|T:=lt_or_ge (g/64) 2
          .exact _c21 _E 6 q O E V K T B.2 c.2 C.1 W
          .exact _c21 _E 7 H V T Q B.1 C.2 A.2 W s
         .obtain F|F:=F
          .obtain xa|xa:=lt_or_ge (g/64) 2
           .exact _c21 _E 8 N O E K xa m P G.2 B.2 C.1 W F
           .exact _c21 _E 7 H V xa Q B.1 C.2 A.2 W s
          .exact _c21 _E 9 H V G.1 B.1 x A.2 W F.2 s
        .obtain K|K:=lt_or_ge (g/64) 2
         .exact _c21 _E 10 N O E M V K P G.2 B.2 C.1 L W
         .exact _c21 _E 5 H K o Q B.1 C.2 L A.2 W s
    .obtain O|O:=lt_or_ge k 45
     .obtain E|E:=lt_or_ge (g/64) 2
      .exact _c21 _E 11 q H O E o B.2 c.2 C.1 L W xb
      .exact _c21 _E 12 q O E o Q c.2 C.2 L A.2 U
     .obtain E|E:=lt_or_ge i 1
      .obtain M|M:=lt_or_ge k 46
       .obtain V|V:=lt_or_ge (g/64) 2
        .exact _c21 _E 13 q H E M V B.2 c.2 C.1 W xb
        .exact _c21 _E 14 q E M V o Q c.2 C.2 A.2 U
       .obtain F|F:=F
        .obtain K|K:=lt_or_ge (g/64) 2
         .exact _c21 _E 15 N H M K m P G.2 B.2 C.1 S W F
         .exact _c21 _E 16 N E K Q P G.2 C.2 S A.2 y F U
        .obtain K|K:=lt_or_ge v 1
         .obtain T|T:=lt_or_ge (g/64) 2
          .exact _c21 _E 17 N H M K T m P G.2 B.2 C.1 S A.1 F.1
          .exact _c21 _E 18 N E K T P G.2 C.2 S A.2 y F.2 U
         .obtain T|T:=lt_or_ge (g/64) 2
          .exact _c21 _E 19 N q H T m P G.2 B.2 c.2 C.1 L S A.1 F.1
          .exact _c21 _E 20 N T m P G.2 C.2 L S A.2 y F.2 U
      .obtain M|M:=lt_or_ge (g/64) 2
       .exact _c21 _E 21 N H O E M P G.2 B.2 C.1 L S W
       .exact _c21 _E 22 N E M Q P G.2 C.2 L S A.2 y U
def T75L121 : ueU := ⟨2501,2505,-2654,-469,-2499,6551,-9999,2500,0⟩
theorem T75gL121 {j l:ℕ} (lj:l+3 <= j) (hl:l=3) : T75L121.Good72 0 j l := by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 let _E:List Int:=[r,w,e,k,i,v,g,2 ^ l * D,2 ^ l,(r - e) / 2,0,0,a,0,0,0,g / 64,0,0,0,(k - r + w) / 8,0,0,0,(g - (2 ^ l * D)) / 8,0,0,(k - r + w - 8) / 16]
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:8∣(2:ℤ)^l:=show (2:ℤ)^3∣2^l from pow_dvd_pow _ (by omega)
 have hh75:2∣(2:ℤ)^l:=dvd_trans (by decide : (2:ℤ)∣8) pd
 have gd:64∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g -> 8*(2:ℤ)^l <= g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0) := (ng hn).1
 have lh:(2:ℤ)^l=8:=by rw[hl];decide
 have parity (hn:(2:ℤ)^l*D<0) := (ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [ueU.value,T75L121,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false, if_false]
  have G:0 <= i:=ii
  have y:0 <= v:=vn
  have T:i+v <= 1:=iv
  have xc:0 <= e:=en
  have Q:e <= 1:=eu
  have V:0 <= r:=rn
  have o:0 <= k+i:=_elKI ki
  have L:4*v-3*i <= 2*k-w:=_elSO so bn
  have q:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=lo
  have F:8 <= ((2:ℤ)^l) /\ ((2:ℤ)^l) <= 8:=_elEq lh
  have P:r-e <= 2*((r-e)/2) /\ 2*((r-e)/2) <= r-e:=_elMod2 er
  have A:k-r+w <= -((2:ℤ)^l) \/ ((2:ℤ)^l) <= k-r+w \/ k-r+w <= 0 /\ 0 <= k-r+w:=_elStp stp
  have N:0 <= ((2:ℤ)^l*D) \/ k-r+w <= -3*((2:ℤ)^l) \/ 3*((2:ℤ)^l) <= k-r+w \/ k-r+w <= ((2:ℤ)^l) /\ ((2:ℤ)^l) <= k-r+w \/ k-r+w <= -((2:ℤ)^l) /\ -((2:ℤ)^l) <= k-r+w:=_elMov mov
  have C:g <= 0 /\ 0 <= g:=_elEq' g0
  have U:w <= r+i:=wi
  have M:0 <= w \/ -w <= k:=_elZero zero
  have K:v <= 0 \/ 2 <= r /\ w <= 0:=_elZ3a ii iv vn z3
  have f:v <= 0 \/ 0 <= w \/ 1-w <= k:=_elZ3b ii iv vn z3
  have B:i+v <= 0 \/ e <= 0:=_elND ii iv vn en eu nd
  have S:r <= 0 \/ 2 <= r \/ w <= 0 \/ 2 <= w \/ k <= 1:=_elSH sh
  have H:r-k-w <= ((2:ℤ)^l*D) \/ k-r+w <= ((2:ℤ)^l*D):=_elZL zl
  have O:0 <= ((2:ℤ)^l*D) \/ k-r+w-8 <= 2*8*((k-r+w-8)/16) /\ 2*8*((k-r+w-8)/16) <= k-r+w-8:=_elPar parity lh
  by_contra! hn
  have E:1+(2501)*k+(2505)*r+(-2654)*e+(-469)*w+(-2499)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D) <= 0:=by clear * - hn g0;omega
  obtain M|M:=M
  .obtain O|O:=O
   .obtain B|B:=B
    .obtain W|W:=lt_or_ge ((r-e)/2) 0
     .exact _c0 _E 0 W P.1 Q V
     .obtain A|A|A:=A
      .exact _c21 _E 23 E F.1 A C.1 M B O Q o L
      .exact _c21 _E 24 E W G F.1 P.2 A C.1 U B O Q
      .exact _c21 _E 25 E W G P.2 A.2 C.1 M B O L
    .obtain K|K:=K
     .exact _c21 _E 26 E G C.1 U M K B O L
     .exact _c21 _E 27 E G C.1 T M K.1 B O L
   .obtain H|H:=H
    .obtain B|B:=B
     .obtain m|m:=lt_or_ge ((r-e)/2) 0
      .exact _c0 _E 0 m P.1 Q V
      .obtain A|A|A:=A
       .exact _c21 _E 28 E F.1 A C.1 M B H Q o L
       .obtain S|S|S|S|S:=S
        .exact _c21 _E 29 E m G F.1 P.2 A C.1 U B S H
        .exact _c21 _E 30 E G F.1 A C.1 U B S H Q
        .exact _c21 _E 31 E m G F.1 P.2 A C.1 U B S H
        .exact _c22 _E 0 E G F.1 A C.1 U B S H Q
        .exact _c22 _E 1 y F.1 A U B S
       .exact _c22 _E 2 E m G P.2 A.1 C.1 M B H L
     .obtain A|A|A:=A
      .exact _c22 _E 3 E F.1 A C.1 T M B H o L
      .obtain K|K:=K
       .exact _c22 _E 4 E G F.1 A C.1 U K B H V
       .exact _c22 _E 5 E G F.1 A C.1 T K.1 K.2 B H
      .obtain K|K:=K
       .exact _c22 _E 6 E G C.1 U K B H V L
       .exact _c22 _E 7 E A.1 C.1 T M K.1 B H L
    .obtain B|B:=B
     .obtain m|m:=lt_or_ge ((r-e)/2) 0
      .exact _c0 _E 0 m P.1 Q V
      .obtain A|A|A:=A
       .obtain c|c:=lt_or_ge e 1
        .exact _c22 _E 8 E c F.1 A C.1 M B H o L
        .obtain s|s:=lt_or_ge ((r-e)/2) 4
         .exact _c19 _E 14 s y F.1 P.1 A M B Q o
         .obtain N|N|N|N|N:=N
          .exact _c22 _E 9 E s F.1 P.2 A N C.1 M B Q L
          .exact _c22 _E 10 E q F.1 N C.1 M B Q o L
          .exact _c19 _E 18 F.1 A N
          .exact _c19 _E 19 F.1 A N.2
          .exact _c22 _E 11 E c s G q F.2 P.2 N.2 C.1 B L
       .exact _c22 _E 12 E G F.1 A C.1 U M B H Q
       .exact _c22 _E 13 E m G P.2 A.2 C.1 M B H L
     .obtain A|A|A:=A
      .obtain xa|xa:=lt_or_ge i 1
       .exact _c22 _E 14 E xa F.1 A C.1 M B H o L
       .exact _c22 _E 15 E xa F.1 A C.1 T M B H o
      .exact _c22 _E 16 E G F.1 A C.1 T U B H V
      .obtain K|K:=K
       .exact _c22 _E 17 E A.2 C.1 M K B H V L
       .exact _c22 _E 18 E A.2 C.1 T M K.1 B H L
  .obtain H|H:=H
   .obtain B|B:=B
    .obtain W|W:=lt_or_ge ((r-e)/2) 0
     .exact _c0 _E 0 W P.1 Q V
     .obtain O|O:=O
      .exact _c22 _E 19 E W G P.2 C.1 B H O V L
      .obtain A|A|A:=A
       .exact _c22 _E 20 E G F.1 A C.1 M B H Q L
       .obtain S|S|S|S|S:=S
        .exact _c21 _E 29 E W G F.1 P.2 A C.1 U B S H
        .exact _c21 _E 30 E G F.1 A C.1 U B S H Q
        .exact _c21 _E 31 E W G F.1 P.2 A C.1 U B S H
        .exact _c22 _E 0 E G F.1 A C.1 U B S H Q
        .exact _c22 _E 1 y F.1 A U B S
       .exact _c22 _E 21 E W G P.2 A.1 C.1 B H V L
    .obtain O|O:=O
     .obtain K|K:=K
      .exact _c22 _E 22 E G C.1 M K B O V L
      .exact _c22 _E 23 E G C.1 T K.1 K.2 B H L
     .obtain A|A|A:=A
      .exact _c22 _E 24 E G F.1 A C.1 T M B H L
      .obtain K|K:=K
       .exact _c22 _E 4 E G F.1 A C.1 U K B H V
       .exact _c22 _E 5 E G F.1 A C.1 T K.1 K.2 B H
      .obtain K|K:=K
       .exact _c22 _E 6 E G C.1 U K B H V L
       .exact _c22 _E 25 E G A.2 C.1 T K.1 K.2 B H
   .obtain B|B:=B
    .obtain W|W:=lt_or_ge ((r-e)/2) 0
     .exact _c0 _E 0 W P.1 Q V
     .obtain O|O:=O
      .obtain A|A|A:=A
       .exact _c22 _E 26 E G F.1 A C.1 M B O Q L
       .exact _c22 _E 27 E G F.1 A C.1 U B H Q V
       .exact _c22 _E 28 E W G P.2 A.2 C.1 M B O L
      .obtain A|A|A:=A
       .obtain c|c:=lt_or_ge ((r-e)/2) 4
        .exact _c22 _E 29 c F.1 P.1 A M Q
        .obtain N|N|N|N|N:=N
         .exact _c22 _E 30 E c G P.2 N C.1 M B Q L
         .exact _c22 _E 31 E G q F.1 N C.1 M B Q L
         .exact _c19 _E 18 F.1 A N
         .exact _c19 _E 19 F.1 A N.2
         .exact _c23 _E 0 E c G q F.2 P.2 N.2 C.1 M B L
       .exact _c22 _E 27 E G F.1 A C.1 U B H Q V
       .exact _c23 _E 1 E W G P.2 A.2 C.1 M B H L
    .obtain K|K:=K
     .exact _c23 _E 2 E G C.1 M K B H V L
     .obtain O|O:=O
      .obtain A|A|A:=A
       .exact _c23 _E 3 E G F.1 A C.1 T M B O L
       .exact _c23 _E 4 E G F.1 A C.1 T K.1 K.2 B H
       .exact _c23 _E 5 E G A.2 C.1 T K.1 K.2 B O
      .obtain A|A|A:=A
       .obtain c|c:=lt_or_ge i 1
        .obtain f|f|f:=f
         .exact _c23 _E 6 E G F.1 A C.1 M f B H L
         .exact _c23 _E 7 E c F.1 A C.1 M f B H L
         .obtain xb|xb:=lt_or_ge v 1
          .exact _c23 _E 8 E xb G F.1 A C.1 K.2 f B H
          .obtain x|x:=lt_or_ge ((r-e)/2) 5
           .exact _c20 _E 7 x F.1 P.1 A f B
           .obtain N|N|N|N|N:=N
            .exact _c23 _E 9 E x G P.2 N C.1 T f B L
            .exact _c23 _E 10 E G q F.1 N C.1 T f B L
            .exact _c19 _E 18 F.1 A N
            .exact _c19 _E 19 F.1 A N.2
            .exact _c23 _E 11 E x G q F.2 P.2 N.2 C.1 T xc L
        .exact _c23 _E 12 E c F.1 A C.1 T M K.2 B H
       .exact _c23 _E 4 E G F.1 A C.1 T K.1 K.2 B H
       .exact _c23 _E 13 E G A.2 C.1 T K.1 K.2 B H
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .have B:0 <= i:=ii
  have L:i+v <= 1:=iv
  have C:e <= 1:=eu
  have M:0 <= k+i:=_elKI ki
  have E:4*v-3*i <= 2*k-w:=_elSO so bn
  have F:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=lo
  have G:8 <= ((2:ℤ)^l) /\ ((2:ℤ)^l) <= 8:=_elEq lh
  have H:8*((2:ℤ)^l) <= g:=upp
  have N:v <= e:=_elVE ii iv vn en ve
  have O:g <= r:=gr
  have A:5*g <= 4*r \/ 2*g <= w+r:=fd
  by_contra! hn
  have K:1+(2501)*k+(2505)*r+(-2654)*e+(-469)*w+(-2499)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D) <= 0:=by clear * - hn;omega
  obtain A|A:=A
  .exact _c23 _E 14 K B F G.1 H L A C M E
  .exact _c23 _E 15 K B F G.1 H N O A C E
 .have P:0 <= i:=ii
  have q:0 <= v:=vn
  have V:i+v <= 1:=iv
  have C:e <= 1:=eu
  have s:0 <= r:=rn
  have E:4*v-3*i <= 2*k-w:=_elSO so bn
  have F:8 <= ((2:ℤ)^l) /\ ((2:ℤ)^l) <= 8:=_elEq lh
  have B:r-e <= 2*((r-e)/2) /\ 2*((r-e)/2) <= r-e:=_elMod2 er
  have G:8*((2:ℤ)^l) <= g:=upp
  have c:v <= e:=_elVE ii iv vn en ve
  have A:k <= r-w /\ r-w <= k:=_elEq' kn
  have Q:g-((2:ℤ)^l*D) <= r+i:=lg
  have S:v <= 0 \/ 2 <= r:=_elVR ii iv vn vr
  have T:g-((2:ℤ)^l*D) <= 8*((g-(2:ℤ)^l*D)/8) /\ 8*((g-(2:ℤ)^l*D)/8) <= g-((2:ℤ)^l*D):=by clear * - ds gd ii iv vn eu en;omega
  by_contra! hn
  have H:1+(2501)*k+(2505)*r+(-2654)*e+(-469)*w+(-2499)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D) <= 0:=by clear * - hn;omega
  obtain U|U:=lt_or_ge ((r-e)/2) 0
  .exact _c0 _E 0 U B.1 C s
  .obtain S|S:=S
   .obtain K|K:=lt_or_ge e 1
    .exact _c23 _E 16 H K P F.1 G A.2 Q S s E
    .obtain N|N:=lt_or_ge k 0
     .exact _c1 _E 4 U K N q B.2 V A.2 E
     .obtain O|O:=lt_or_ge i 1
      .obtain L|L:=lt_or_ge k 1
       .exact _c1 _E 5 U K O L q B.2 A.2 E
       .obtain M|M:=lt_or_ge ((g-(2:ℤ)^l*D)/8) 1
        .exact _c23 _E 17 H U L M P F.1 B.2 G A.1 S T.1 C
        .exact _c23 _E 18 H M P F.1 G A.2 Q S T.2 C E
      .exact _c23 _E 19 H N O F.1 G A.1 Q S C E
   .obtain K|K:=lt_or_ge ((r-e)/2) 1
    .exact _c1 _E 10 K B.1 S C
    .obtain N|N:=lt_or_ge i 1
     .obtain O|O:=lt_or_ge v 1
      .obtain L|L:=lt_or_ge e 1
       .exact _c23 _E 20 H O L P F.1 G A.2 Q S E
       .obtain M|M:=lt_or_ge ((g-(2:ℤ)^l*D)/8) 1
        .exact _c23 _E 21 H K O L M P F.1 B.2 G A.2 T.1 E
        .exact _c23 _E 22 H O M P F.1 G A.2 Q T.2 C E
      .obtain L|L:=lt_or_ge k 3
       .exact _c23 _E 23 K N O L B.2 c A.2 E
       .obtain M|M:=lt_or_ge ((g-(2:ℤ)^l*D)/8) 1
        .exact _c23 _E 24 H K L M P F.1 B.2 G V A.1 T.1 C
        .obtain W|W:=lt_or_ge ((r-e)/2) 4
         .exact _c23 _E 25 N M W B.1 Q T.2 C
         .obtain f|f:=lt_or_ge k 5
          .exact _c20 _E 19 N O W f B.2 c A.2 E
          .obtain m|m:=lt_or_ge ((g-(2:ℤ)^l*D)/8) 2
           .exact _c23 _E 26 H W f m P F.1 B.2 G V A.1 T.1 C
           .obtain o|o:=lt_or_ge ((r-e)/2) 8
            .exact _c23 _E 27 o N m B.1 Q T.2 C
            .exact _c23 _E 28 H o P F.1 B.2 G c A.2 Q C E
     .exact _c23 _E 29 H K N F.1 B.2 G V A.2 Q C E
 .have O:0 <= i:=ii
  have y:0 <= v:=vn
  have V:i+v <= 1:=iv
  have E:e <= 1:=eu
  have P:4*v-3*i <= 2*k-w:=_elSO so bn
  have S:0 <= a:=an
  have K:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=lo
  have B:8 <= ((2:ℤ)^l) /\ ((2:ℤ)^l) <= 8:=_elEq lh
  have M:r-e <= 2*((r-e)/2) /\ 2*((r-e)/2) <= r-e:=_elMod2 er
  have q:k-r+w <= 8*((k-r+w)/8) /\ 8*((k-r+w)/8) <= k-r+w:=by clear * - td ii iv vn eu en;omega
  have L:g <= 8*8*(g/64) /\ 8*8*(g/64) <= g:=by clear * - gd ii iv vn eu en;omega
  have T:8*((2:ℤ)^l) <= g:=upp
  have s:v <= e:=_elVE ii iv vn en ve
  have F:w <= 2*g+a-r /\ 2*g+a-r <= w:=_elEq' wm
  have m:w <= 2*r+i-4*v:=wv
  have U:5*w <= 4*g+4*r-2*e+5*i+2:=wp
  have A:v <= 0 \/ a <= 1 /\ 1 <= a:=_elVA ii iv vn va
  have Q:0 <= ((2:ℤ)^l*D) \/ k-r+w-8 <= 2*8*((k-r+w-8)/16) /\ 2*8*((k-r+w-8)/16) <= k-r+w-8:=_elPar parity lh
  by_contra! hn
  have H:1+(2501)*k+(2505)*r+(-2654)*e+(-469)*w+(-2499)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D) <= 0:=by clear * - hn;omega
  obtain Q|Q:=Q
  .exact _c23 _E 30 H O S B.1 T s F.2 m Q E P
  .obtain o|o:=lt_or_ge ((k-r+w)/8) 11
   .obtain C|C:=lt_or_ge ((k-r+w-8)/16) 5
    .obtain A|A:=A
     .exact _c23 _E 31 H C O S K B.1 T F.2 A Q.1 E P
     .obtain W|W:=lt_or_ge i 1
      .obtain G|G:=lt_or_ge v 1
       .exact _c24 _E 0 H C G O K B.1 T F.2 A.2 Q.1 E P
       .obtain c|c:=lt_or_ge ((r-e)/2) 25
        .exact _c20 _E 29 C W G c B.1 M.1 T F.2 A.2 Q.1 E P
        .obtain f|f:=lt_or_ge (g/64) 2
         .exact _c24 _E 1 H c f O K B.2 M.2 L.1 V F.2 A.2 E P
         .exact _c24 _E 2 H C f O K B.2 L.2 V F.2 A.2 Q.1 E P
      .exact _c24 _E 3 H C W K B.1 T V F.2 A.2 Q.1 E P
    .exact _c21 _E 1 o C q.1 Q.2
   .obtain C|C:=lt_or_ge i 1
    .obtain N|N:=lt_or_ge ((r-e)/2) 22
     .obtain W|W:=lt_or_ge e 1
      .exact _c24 _E 4 C N W y S B.1 M.1 T F.2 m
      .obtain G|G:=lt_or_ge ((r-e)/2) 21
       .exact _c24 _E 5 C G S B.1 M.1 T F.2 U E
       .obtain c|c:=lt_or_ge k 46
        .obtain f|f:=lt_or_ge (g/64) 2
         .exact _c24 _E 6 o C W G c f M.2 q.2 L.1 U
         .exact _c24 _E 7 C N f S M.1 L.2 F.2 U E
        .obtain A|A:=A
         .obtain x|x:=lt_or_ge (g/64) 2
          .exact _c24 _E 8 H G c x O K B.2 M.2 L.1 U A E
          .exact _c24 _E 7 C N x S M.1 L.2 F.2 U E
         .exact _c24 _E 9 C N B.1 M.1 T F.2 U A.2 E
     .obtain A|A:=A
      .obtain G|G:=lt_or_ge (g/64) 2
       .exact _c24 _E 10 H o N G O K B.2 M.2 q.2 L.1 s U A
       .exact _c24 _E 11 H G O S K B.2 L.2 F.2 m A E P
      .obtain G|G:=lt_or_ge (g/64) 2
       .exact _c24 _E 12 H o N G O K B.2 M.2 q.2 L.1 V s F.1 A.1
       .exact _c24 _E 13 H G O K B.2 L.2 V F.2 m A.2 E P
    .obtain N|N:=lt_or_ge (g/64) 2
     .exact _c24 _E 14 H o C N K B.2 q.2 L.1 V m U E
     .exact _c24 _E 15 H C N S K B.2 L.2 V F.2 m E P
def T75L228 : ueU := ⟨2501,2504,-4999,-472,-2499,6551,-9999,2500,7029⟩
theorem T75gL228 {j l:ℕ} (lj:l+3 <= j) (hl:l=6) : T75L228.Good72 0 j l := by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 let _E:List Int:=[r,w,e,k,i,v,g,2 ^ l * D,2 ^ l,(r - e) / 2,0,0,a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,g / 512,0,(k - r + w) / 64,0,0,(k - r + w - 64) / 128,0,0,(g - (2 ^ l * D)) / 64]
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:64∣(2:ℤ)^l:=show (2:ℤ)^6∣2^l from pow_dvd_pow _ (by omega)
 have hh75:2∣(2:ℤ)^l:=dvd_trans (by decide : (2:ℤ)∣64) pd
 have gd:512∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g -> 8*(2:ℤ)^l <= g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0) := (ng hn).1
 have lh:(2:ℤ)^l=64:=by rw[hl];decide
 have parity (hn:(2:ℤ)^l*D<0) := (ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [ueU.value,T75L228,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false, if_false]
  have G:0 <= i:=ii
  have m:0 <= v:=vn
  have f:i+v <= 1:=iv
  have O:e <= 1:=eu
  have T:0 <= r:=rn
  have y:0 <= k+i:=_elKI ki
  have L:4*v-3*i <= 2*k-w:=_elSO so bn
  have xa:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=lo
  have F:64 <= ((2:ℤ)^l) /\ ((2:ℤ)^l) <= 64:=_elEq lh
  have M:r-e <= 2*((r-e)/2) /\ 2*((r-e)/2) <= r-e:=_elMod2 er
  have A:k-r+w <= -((2:ℤ)^l) \/ ((2:ℤ)^l) <= k-r+w \/ k-r+w <= 0 /\ 0 <= k-r+w:=_elStp stp
  have S:0 <= ((2:ℤ)^l*D) \/ k-r+w <= -3*((2:ℤ)^l) \/ 3*((2:ℤ)^l) <= k-r+w \/ k-r+w <= ((2:ℤ)^l) /\ ((2:ℤ)^l) <= k-r+w \/ k-r+w <= -((2:ℤ)^l) /\ -((2:ℤ)^l) <= k-r+w:=_elMov mov
  have C:g <= 0 /\ 0 <= g:=_elEq' g0
  have W:w <= r+i:=wi
  have N:0 <= w \/ -w <= k:=_elZero zero
  have Q:v <= 0 \/ 2 <= r /\ w <= 0:=_elZ3a ii iv vn z3
  have s:v <= 0 \/ 0 <= w \/ 1-w <= k:=_elZ3b ii iv vn z3
  have B:i+v <= 0 \/ e <= 0:=_elND ii iv vn en eu nd
  have V:r <= 0 \/ 2 <= r \/ w <= 0 \/ 2 <= w \/ k <= 1:=_elSH sh
  have H:r-k-w <= ((2:ℤ)^l*D) \/ k-r+w <= ((2:ℤ)^l*D):=_elZL zl
  have c:0 <= ((2:ℤ)^l*D) \/ k-r+w-64 <= 2*64*((k-r+w-64)/128) /\ 2*64*((k-r+w-64)/128) <= k-r+w-64:=_elPar parity lh
  by_contra! hn
  have E:1+(2501)*k+(2504)*r+(-4999)*e+(-472)*w+(-2499)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)+(7029)*0 <= 0:=by clear * - hn g0;omega
  obtain c|c:=c
  .obtain N|N:=N
   .obtain B|B:=B
    .obtain x|x:=lt_or_ge ((r-e)/2) 0
     .exact _c0 _E 0 x M.1 O T
     .obtain A|A|A:=A
      .exact _c24 _E 16 E F.1 A C.1 N B c O y L
      .exact _c24 _E 17 E G F.1 A C.1 W B c O T
      .obtain q|q:=lt_or_ge e 1
       .exact _c24 _E 18 E q A.1 C.1 N B c T L
       .obtain P|P:=lt_or_ge k 1
        .exact _c2 _E 17 x q P m M.2 A.2 B L
        .exact _c24 _E 19 E x P G M.2 A.1 C.1 B c O
    .obtain Q|Q:=Q
     .exact _c24 _E 20 E G C.1 N Q B c T L
     .exact _c24 _E 21 E G C.1 f N Q.1 B c L
   .obtain B|B:=B
    .obtain x|x:=lt_or_ge ((r-e)/2) 0
     .exact _c0 _E 0 x M.1 O T
     .obtain A|A|A:=A
      .exact _c24 _E 22 E G F.1 A C.1 N B c O L
      .exact _c24 _E 17 E G F.1 A C.1 W B c O T
      .obtain q|q:=lt_or_ge e 1
       .exact _c24 _E 23 E q G C.1 N B c T L
       .obtain P|P:=lt_or_ge k 1
        .exact _c2 _E 17 x q P m M.2 A.2 B L
        .exact _c24 _E 19 E x P G M.2 A.1 C.1 B c O
    .obtain Q|Q:=Q
     .exact _c24 _E 24 E G C.1 N Q B c T L
     .obtain A|A|A:=A
      .exact _c24 _E 25 E G F.1 A C.1 f N B c L
      .exact _c24 _E 26 E G F.1 A C.1 f Q.1 Q.2 B c
      .exact _c24 _E 27 E G A.2 C.1 f Q.1 Q.2 B c
  .obtain H|H:=H
   .obtain B|B:=B
    .obtain N|N:=N
     .obtain U|U:=lt_or_ge ((r-e)/2) 0
      .exact _c0 _E 0 U M.1 O T
      .obtain A|A|A:=A
       .exact _c24 _E 28 E F.1 A C.1 N B H O y L
       .obtain V|V|V|V|V:=V
        .exact _c24 _E 29 E U G F.1 M.2 A C.1 W B V H
        .obtain K|K:=lt_or_ge ((r-e)/2) 1
         .exact _c1 _E 10 K M.1 V O
         .exact _c24 _E 30 E K G F.1 M.2 A C.1 W B H O
        .exact _c24 _E 31 E U G F.1 M.2 A C.1 W B V H
        .obtain K|K:=lt_or_ge ((r-e)/2) 1
         .exact _c2 _E 31 K m M.1 W B V O
         .exact _c24 _E 30 E K G F.1 M.2 A C.1 W B H O
        .exact _c25 _E 0 m F.1 A W B V
       .obtain P|P:=lt_or_ge e 1
        .exact _c25 _E 1 E P A.1 C.1 N B H T L
        .obtain K|K:=lt_or_ge k 1
         .exact _c2 _E 17 U P K m M.2 A.2 B L
         .exact _c25 _E 2 E U K G M.2 A.1 C.1 B H O
     .obtain U|U:=lt_or_ge ((r-e)/2) 0
      .exact _c0 _E 0 U M.1 O T
      .obtain A|A|A:=A
       .exact _c25 _E 3 E G F.1 A C.1 N B H O L
       .obtain V|V|V|V|V:=V
        .exact _c24 _E 29 E U G F.1 M.2 A C.1 W B V H
        .obtain K|K:=lt_or_ge ((r-e)/2) 1
         .exact _c1 _E 10 K M.1 V O
         .exact _c24 _E 30 E K G F.1 M.2 A C.1 W B H O
        .exact _c24 _E 31 E U G F.1 M.2 A C.1 W B V H
        .obtain K|K:=lt_or_ge ((r-e)/2) 1
         .exact _c2 _E 31 K m M.1 W B V O
         .exact _c24 _E 30 E K G F.1 M.2 A C.1 W B H O
        .exact _c25 _E 0 m F.1 A W B V
       .obtain P|P:=lt_or_ge e 1
        .exact _c25 _E 4 E P G A.1 C.1 B H T L
        .obtain K|K:=lt_or_ge k 1
         .exact _c2 _E 17 U P K m M.2 A.2 B L
         .exact _c25 _E 2 E U K G M.2 A.1 C.1 B H O
    .obtain A|A|A:=A
     .exact _c25 _E 5 E G F.1 A C.1 f B H T y
     .obtain Q|Q:=Q
      .exact _c25 _E 6 E G F.1 A C.1 W Q B H T
      .exact _c25 _E 7 E G F.1 A C.1 f Q.1 Q.2 B H
     .obtain Q|Q:=Q
      .exact _c25 _E 8 E G C.1 W Q B H T L
      .exact _c25 _E 9 E G A.2 C.1 f Q.1 Q.2 B H
   .obtain N|N:=N
    .obtain B|B:=B
     .obtain U|U:=lt_or_ge ((r-e)/2) 0
      .exact _c0 _E 0 U M.1 O T
      .obtain A|A|A:=A
       .obtain P|P:=lt_or_ge e 1
        .exact _c25 _E 10 E P F.1 A C.1 N B H y L
        .obtain K|K:=lt_or_ge ((r-e)/2) 32
         .exact _c25 _E 11 K m F.1 M.1 A N B O y
         .obtain S|S|S|S|S:=S
          .exact _c25 _E 12 E K F.1 M.2 A S C.1 N B O L
          .exact _c25 _E 13 E xa F.1 S C.1 N B O y L
          .exact _c25 _E 14 F.1 A S
          .exact _c25 _E 15 F.1 A S.2
          .obtain o|o:=lt_or_ge k 1
           .exact _c25 _E 16 P K o m F.2 M.2 S.2 B L
           .exact _c25 _E 17 E K o G M.2 C.1 N B H O
       .exact _c25 _E 18 E G F.1 A C.1 W B H O T
       .obtain P|P:=lt_or_ge e 1
        .exact _c25 _E 19 E P A.2 C.1 N B H T L
        .obtain K|K:=lt_or_ge k 1
         .exact _c2 _E 17 U P K m M.2 A.2 B L
         .exact _c25 _E 20 E U K G M.2 C.1 N B H O
     .obtain A|A|A:=A
      .obtain q|q:=lt_or_ge i 1
       .exact _c25 _E 21 E q F.1 A C.1 N B H y L
       .exact _c25 _E 22 E q F.1 A C.1 f N B H y
      .exact _c25 _E 23 E G F.1 A C.1 f W B H T
      .obtain Q|Q:=Q
       .exact _c25 _E 24 E A.2 C.1 N Q B H T L
       .exact _c25 _E 25 E A.2 C.1 f N Q.1 B H L
    .obtain B|B:=B
     .obtain U|U:=lt_or_ge ((r-e)/2) 0
      .exact _c0 _E 0 U M.1 O T
      .obtain A|A|A:=A
       .obtain P|P:=lt_or_ge e 1
        .exact _c25 _E 26 E P G F.1 A C.1 N B H L
        .obtain K|K:=lt_or_ge ((r-e)/2) 32
         .exact _c25 _E 27 K F.1 M.1 A N O
         .obtain S|S|S|S|S:=S
          .exact _c25 _E 28 E K G M.2 S C.1 N B O L
          .exact _c25 _E 29 E G xa F.1 S C.1 N B O L
          .exact _c25 _E 14 F.1 A S
          .exact _c25 _E 15 F.1 A S.2
          .obtain o|o:=lt_or_ge k 1
           .exact _c25 _E 16 P K o m F.2 M.2 S.2 B L
           .exact _c25 _E 30 E K o G xa F.2 M.2 C.1 B H O
       .exact _c25 _E 18 E G F.1 A C.1 W B H O T
       .obtain P|P:=lt_or_ge e 1
        .exact _c25 _E 31 E P G C.1 N B H T L
        .obtain K|K:=lt_or_ge k 1
         .exact _c2 _E 17 U P K m M.2 A.2 B L
         .exact _c26 _E 0 E U K G M.2 A.2 C.1 B H O
     .obtain Q|Q:=Q
      .exact _c26 _E 1 E G C.1 N Q B H T L
      .obtain A|A|A:=A
       .obtain P|P:=lt_or_ge i 1
        .obtain s|s|s:=s
         .exact _c26 _E 2 E G F.1 A C.1 N s B H L
         .exact _c26 _E 3 E P F.1 A C.1 N s B H L
         .obtain xb|xb:=lt_or_ge v 1
          .exact _c26 _E 4 E xb G F.1 A C.1 Q.2 s B H
          .obtain o|o:=lt_or_ge ((r-e)/2) 33
           .exact _c26 _E 5 o F.1 M.1 A s B
           .obtain S|S|S|S|S:=S
            .exact _c26 _E 6 E o G M.2 S C.1 f s B L
            .exact _c26 _E 7 E G xa F.1 S C.1 f s B L
            .exact _c25 _E 14 F.1 A S
            .exact _c25 _E 15 F.1 A S.2
            .exact _c26 _E 8 E o G xa F.2 M.2 S.2 C.1 f B L
        .exact _c26 _E 9 E P F.1 A C.1 f N Q.2 B H
       .exact _c26 _E 10 E G F.1 A C.1 f Q.1 Q.2 B H
       .exact _c26 _E 11 E G A.2 C.1 f Q.1 Q.2 B H
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .have B:0 <= i:=ii
  have C:i+v <= 1:=iv
  have M:0 <= k+i:=_elKI ki
  have E:4*v-3*i <= 2*k-w:=_elSO so bn
  have F:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=lo
  have G:64 <= ((2:ℤ)^l) /\ ((2:ℤ)^l) <= 64:=_elEq lh
  have H:8*((2:ℤ)^l) <= g:=upp
  have K:v <= e:=_elVE ii iv vn en ve
  have N:g <= r:=gr
  have A:5*g <= 4*r \/ 2*g <= w+r:=fd
  by_contra! hn
  have L:1+(2501)*k+(2504)*r+(-4999)*e+(-472)*w+(-2499)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)+(7029)*e <= 0:=by clear * - hn;omega
  obtain A|A:=A
  .exact _c26 _E 12 L B F G.1 H C K A M E
  .exact _c26 _E 13 L B F G.1 H C K N A E
 .have K:0 <= i:=ii
  have M:i+v <= 1:=iv
  have W:e <= 1:=eu
  have c:0 <= r:=rn
  have E:4*v-3*i <= 2*k-w:=_elSO so bn
  have F:64 <= ((2:ℤ)^l) /\ ((2:ℤ)^l) <= 64:=_elEq lh
  have N:r-e <= 2*((r-e)/2) /\ 2*((r-e)/2) <= r-e:=_elMod2 er
  have G:8*((2:ℤ)^l) <= g:=upp
  have A:v <= e:=_elVE ii iv vn en ve
  have B:k <= r-w /\ r-w <= k:=_elEq' kn
  have L:g-((2:ℤ)^l*D) <= r+i:=lg
  have C:v <= 0 \/ 2 <= r:=_elVR ii iv vn vr
  have V:g-((2:ℤ)^l*D) <= 64*((g-(2:ℤ)^l*D)/64) /\ 64*((g-(2:ℤ)^l*D)/64) <= g-((2:ℤ)^l*D):=by clear * - ds gd ii iv vn eu en;omega
  by_contra! hn
  have H:1+(2501)*k+(2504)*r+(-4999)*e+(-472)*w+(-2499)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)+(7029)*e <= 0:=by clear * - hn;omega
  obtain C|C:=C
  .exact _c26 _E 14 H K F.1 G A B.2 L C c E
  .obtain O|O:=lt_or_ge i 1
   .obtain P|P:=lt_or_ge v 1
    .exact _c26 _E 15 H P K F.1 G A B.2 L C E
    .obtain Q|Q:=lt_or_ge ((r-e)/2) 1
     .exact _c1 _E 10 Q N.1 C W
     .obtain S|S:=lt_or_ge k 3
      .exact _c4 _E 19 O P Q S N.2 A B.2 E
      .obtain T|T:=lt_or_ge ((r-e)/2) 2
       .exact _c26 _E 16 H S T K F.1 N.1 G M A B.1 L
       .obtain U|U:=lt_or_ge ((g-(2:ℤ)^l*D)/64) 1
        .exact _c26 _E 17 H T U K F.1 N.2 G M A B.2 V.1 E
        .exact _c26 _E 18 H U K F.1 G M A B.2 L V.2 E
   .exact _c26 _E 19 H O F.1 G M A B.2 L C E
 .have M:0 <= i:=ii
  have V:i+v <= 1:=iv
  have m:0 <= e:=en
  have o:e <= 1:=eu
  have P:4*v-3*i <= 2*k-w:=_elSO so bn
  have Q:0 <= a:=an
  have G:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=lo
  have A:64 <= ((2:ℤ)^l) /\ ((2:ℤ)^l) <= 64:=_elEq lh
  have W:r-e <= 2*((r-e)/2) /\ 2*((r-e)/2) <= r-e:=_elMod2 er
  have U:k-r+w <= 64*((k-r+w)/64) /\ 64*((k-r+w)/64) <= k-r+w:=by clear * - td ii iv vn eu en;omega
  have N:g <= 8*64*(g/512) /\ 8*64*(g/512) <= g:=by clear * - gd ii iv vn eu en;omega
  have c:8*((2:ℤ)^l) <= g:=upp
  have B:v <= e:=_elVE ii iv vn en ve
  have H:w <= 2*g+a-r /\ 2*g+a-r <= w:=_elEq' wm
  have S:w <= 2*r+i-4*v:=wv
  have f:5*w <= 4*g+4*r-2*e+5*i+2:=wp
  have K:v <= 0 \/ a <= 1 /\ 1 <= a:=_elVA ii iv vn va
  have O:0 <= ((2:ℤ)^l*D) \/ k-r+w-64 <= 2*64*((k-r+w-64)/128) /\ 2*64*((k-r+w-64)/128) <= k-r+w-64:=_elPar parity lh
  by_contra! hn
  have C:1+(2501)*k+(2504)*r+(-4999)*e+(-472)*w+(-2499)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)+(7029)*e <= 0:=by clear * - hn;omega
  obtain O|O:=O
  .exact _c26 _E 20 C M Q A.1 c B H.2 S O o P
  .obtain T|T:=lt_or_ge ((k-r+w)/64) 11
   .obtain E|E:=lt_or_ge ((k-r+w-64)/128) 5
    .exact _c26 _E 21 C E M Q G A.1 c V B H.2 O.1 P
    .exact _c26 _E 22 T E U.1 O.2
   .obtain E|E:=lt_or_ge i 1
    .obtain F|F:=lt_or_ge ((r-e)/2) 171
     .exact _c26 _E 23 E F Q A.1 W.1 c H.2 f o
     .obtain K|K:=K
      .obtain L|L:=lt_or_ge (g/512) 2
       .exact _c26 _E 24 C T F L M G A.2 W.2 U.2 N.1 B f K
       .exact _c26 _E 25 C L M Q G A.2 N.2 B H.2 S K P
      .obtain L|L:=lt_or_ge (g/512) 2
       .exact _c26 _E 26 C T F L M G A.2 W.2 U.2 N.1 B H.1 K.1 m
       .exact _c26 _E 27 C L M G A.2 N.2 V B H.2 S K.2 P
    .obtain F|F:=lt_or_ge (g/512) 2
     .exact _c26 _E 28 C T E F G A.2 U.2 N.1 B S f m
     .exact _c26 _E 29 C E F Q G A.2 N.2 V B H.2 S P
def T75L556 : ueU := ⟨2133,10004,-9999,2132,-9999,10002,-9999,10000,10001⟩
theorem T75gL556 {j l:ℕ} (lj:l+3 <= j) (hl:l=6) : T75L556.Good72 1135 j l := by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 let _E:List Int:=[r,w,e,k,i,v,g,2 ^ l * D,2 ^ l,(r - e) / 2,cash,0,a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,g / 512,0,(k - r + w) / 64,0,0,(k - r + w - 64) / 128,0,0,(g - (2 ^ l * D)) / 64]
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:64∣(2:ℤ)^l:=show (2:ℤ)^6∣2^l from pow_dvd_pow _ (by omega)
 have hh75:2∣(2:ℤ)^l:=dvd_trans (by decide : (2:ℤ)∣64) pd
 have gd:512∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g -> 8*(2:ℤ)^l <= g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0) := (ng hn).1
 have lh:(2:ℤ)^l=64:=by rw[hl];decide
 have parity (hn:(2:ℤ)^l*D<0) := (ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [ueU.value,T75L556,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false, if_false]
  have N:0 <= i:=ii
  have q:0 <= v:=vn
  have S:i+v <= 1:=iv
  have T:e <= 1:=eu
  have K:0 <= r:=rn
  have c:0 <= k+i:=_elKI ki
  have L:4*v-3*i <= 2*k-w:=_elSO so bn
  have V:8*k-4*w-34-31*i <= cash:=floor
  have F:0 <= cash:=pos
  have s:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=lo
  have M:64 <= ((2:ℤ)^l) /\ ((2:ℤ)^l) <= 64:=_elEq lh
  have O:r-e <= 2*((r-e)/2) /\ 2*((r-e)/2) <= r-e:=_elMod2 er
  have A:k-r+w <= -((2:ℤ)^l) \/ ((2:ℤ)^l) <= k-r+w \/ k-r+w <= 0 /\ 0 <= k-r+w:=_elStp stp
  have C:g <= 0 /\ 0 <= g:=_elEq' g0
  have W:w <= r+i:=wi
  have H:0 <= w \/ -w <= k:=_elZero zero
  have P:v <= 0 \/ 2 <= r /\ w <= 0:=_elZ3a ii iv vn z3
  have f:v <= 0 \/ 0 <= w \/ 1-w <= k:=_elZ3b ii iv vn z3
  have B:i+v <= 0 \/ e <= 0:=_elND ii iv vn en eu nd
  have G:r-k-w <= ((2:ℤ)^l*D) \/ k-r+w <= ((2:ℤ)^l*D):=_elZL zl
  have U:0 <= ((2:ℤ)^l*D) \/ k-r+w-64 <= 2*64*((k-r+w-64)/128) /\ 2*64*((k-r+w-64)/128) <= k-r+w-64:=_elPar parity lh
  by_contra! hn
  have E:1+(2133)*k+(10004)*r+(-9999)*e+(2132)*w+(-9999)*g+(10002)*i+(-9999)*v+(10000)*((2:ℤ)^l*D)+(10001)*0+(1135)*cash <= 0:=by clear * - hn g0;omega
  obtain U|U:=U
  .obtain H|H:=H
   .obtain B|B:=B
    .obtain Q|Q:=lt_or_ge ((r-e)/2) 0
     .exact _c0 _E 0 Q O.1 T K
     .exact _c26 _E 30 E Q N O.2 C.1 W H B U L F
    .obtain A|A|A:=A
     .exact _c26 _E 31 E M.1 A C.1 S H B U c L F
     .exact _c27 _E 0 E M.1 A C.1 S W B U K V F
     .exact _c27 _E 1 E N A.1 C.1 H B U K L F
   .obtain B|B:=B
    .obtain Q|Q:=lt_or_ge ((r-e)/2) 0
     .exact _c0 _E 0 Q O.1 T K
     .exact _c27 _E 2 E Q N O.2 C.1 H B U K L F
    .obtain P|P:=P
     .exact _c27 _E 3 E N C.1 H P B U K L F
     .exact _c27 _E 4 E N C.1 S H P.1 B U L F
  .obtain G|G:=G
   .obtain B|B:=B
    .obtain Q|Q:=lt_or_ge ((r-e)/2) 0
     .exact _c0 _E 0 Q O.1 T K
     .obtain A|A|A:=A
      .exact _c27 _E 5 E M.1 A C.1 B G T K c V F
      .exact _c27 _E 6 E Q q M.1 O.2 A C.1 W B G T V
      .exact _c27 _E 7 E Q N O.2 A.1 C.1 B G K L F
    .obtain A|A|A:=A
     .exact _c27 _E 8 E M.1 A C.1 S B G K c V F
     .exact _c27 _E 9 E q M.1 A C.1 S W B G K V
     .obtain P|P:=P
      .exact _c27 _E 10 E N A.1 C.1 W P B G K F
      .exact _c27 _E 11 E N A.1 C.1 S P.1 P.2 B G F
   .obtain H|H:=H
    .obtain B|B:=B
     .obtain m|m:=lt_or_ge ((r-e)/2) 0
      .exact _c0 _E 0 m O.1 T K
      .obtain A|A|A:=A
       .obtain o|o:=lt_or_ge ((r-e)/2) 32
        .exact _c25 _E 11 o q M.1 O.1 A H B T c
        .exact _c27 _E 12 E o N s M.2 O.2 C.1 H B G L F
       .exact _c27 _E 13 E M.1 A C.1 W B G T K V F
       .exact _c27 _E 14 E m N O.2 A.2 C.1 H B G L F
     .obtain A|A|A:=A
      .obtain x|x:=lt_or_ge ((r-e)/2) 32
       .exact _c27 _E 15 x q M.1 O.1 A S H B c
       .exact _c27 _E 16 E x s M.2 O.2 C.1 H B G c L F
      .exact _c27 _E 17 E M.1 A C.1 S W B G K V F
      .exact _c27 _E 18 E A.2 C.1 H B G K c L F
    .obtain B|B:=B
     .obtain m|m:=lt_or_ge ((r-e)/2) 0
      .exact _c0 _E 0 m O.1 T K
      .obtain A|A|A:=A
       .obtain o|o:=lt_or_ge ((r-e)/2) 32
        .exact _c25 _E 27 o M.1 O.1 A H T
        .exact _c27 _E 19 E o N s M.2 O.2 C.1 H B G L F
       .exact _c27 _E 13 E M.1 A C.1 W B G T K V F
       .exact _c27 _E 20 E m N O.2 A.2 C.1 H B G L F
     .obtain P|P:=P
      .exact _c27 _E 21 E N C.1 H P B G K L F
      .obtain A|A|A:=A
       .obtain f|f|f:=f
        .exact _c27 _E 22 E N M.1 A C.1 H f B G L F
        .exact _c27 _E 23 E N M.1 A C.1 H f B G L F
        .exact _c27 _E 24 E N M.1 A C.1 S f B G L F
       .exact _c27 _E 25 E M.1 A C.1 S P.1 P.2 B G V F
       .exact _c27 _E 26 E N A.2 C.1 S P.1 P.2 B G F
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .have S:0 <= i:=ii
  have L:0 <= v:=vn
  have B:i+v <= 1:=iv
  have M:0 <= e:=en
  have N:0 <= k+i:=_elKI ki
  have O:4*v-3*i <= 2*k-w:=_elSO so bn
  have C:8*k-4*w-34-31*i <= cash:=floor
  have E:0 <= cash:=pos
  have F:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=lo
  have G:64 <= ((2:ℤ)^l) /\ ((2:ℤ)^l) <= 64:=_elEq lh
  have H:8*((2:ℤ)^l) <= g:=upp
  have P:v <= e:=_elVE ii iv vn en ve
  have Q:g <= r:=gr
  have A:5*g <= 4*r \/ 2*g <= w+r:=fd
  by_contra! hn
  have K:1+(2133)*k+(10004)*r+(-9999)*e+(2132)*w+(-9999)*g+(10002)*i+(-9999)*v+(10000)*((2:ℤ)^l*D)+(10001)*e+(1135)*cash <= 0:=by clear * - hn;omega
  obtain A|A:=A
  .exact _c27 _E 27 K L F G.1 H B A M N C E
  .exact _c27 _E 28 K F G.1 H B P Q A O C E
 .have L:0 <= i:=ii
  have U:i+v <= 1:=iv
  have W:e <= 1:=eu
  have c:0 <= r:=rn
  have E:4*v-3*i <= 2*k-w:=_elSO so bn
  have F:0 <= cash:=pos
  have G:64 <= ((2:ℤ)^l) /\ ((2:ℤ)^l) <= 64:=_elEq lh
  have P:r-e <= 2*((r-e)/2) /\ 2*((r-e)/2) <= r-e:=_elMod2 er
  have H:8*((2:ℤ)^l) <= g:=upp
  have B:v <= e:=_elVE ii iv vn en ve
  have C:k <= r-w /\ r-w <= k:=_elEq' kn
  have M:g-((2:ℤ)^l*D) <= r+i:=lg
  have A:v <= 0 \/ 2 <= r:=_elVR ii iv vn vr
  have V:g-((2:ℤ)^l*D) <= 64*((g-(2:ℤ)^l*D)/64) /\ 64*((g-(2:ℤ)^l*D)/64) <= g-((2:ℤ)^l*D):=by clear * - ds gd ii iv vn eu en;omega
  by_contra! hn
  have K:1+(2133)*k+(10004)*r+(-9999)*e+(2132)*w+(-9999)*g+(10002)*i+(-9999)*v+(10000)*((2:ℤ)^l*D)+(10001)*e+(1135)*cash <= 0:=by clear * - hn;omega
  obtain A|A:=A
  .exact _c27 _E 29 K L G.1 H B C.2 M A c E F
  .obtain Q|Q:=lt_or_ge i 1
   .obtain N|N:=lt_or_ge v 1
    .exact _c27 _E 30 K N L G.1 H B C.2 M A E F
    .obtain O|O:=lt_or_ge ((r-e)/2) 1
     .exact _c1 _E 10 O P.1 A W
     .obtain S|S:=lt_or_ge k 3
      .exact _c4 _E 19 Q N O S P.2 B C.2 E
      .obtain T|T:=lt_or_ge ((g-(2:ℤ)^l*D)/64) 1
       .exact _c27 _E 31 K N O S T L G.1 P.2 H B C.2 V.1 F
       .exact _c28 _E 0 K T L G.1 H U B C.2 M V.2 E F
   .exact _c28 _E 1 K Q G.1 H U B C.2 M A E F
 .have L:0 <= i:=ii
  have U:0 <= v:=vn
  have M:i+v <= 1:=iv
  have V:0 <= e:=en
  have q:e <= 1:=eu
  have N:4*v-3*i <= 2*k-w:=_elSO so bn
  have W:8*k-4*w-34-31*i <= cash:=floor
  have O:0 <= cash:=pos
  have F:0 <= a:=an
  have G:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=lo
  have C:64 <= ((2:ℤ)^l) /\ ((2:ℤ)^l) <= 64:=_elEq lh
  have c:r-e <= 2*((r-e)/2) /\ 2*((r-e)/2) <= r-e:=_elMod2 er
  have P:k-r+w <= 64*((k-r+w)/64) /\ 64*((k-r+w)/64) <= k-r+w:=by clear * - td ii iv vn eu en;omega
  have f:g <= 8*64*(g/512) /\ 8*64*(g/512) <= g:=by clear * - gd ii iv vn eu en;omega
  have m:8*((2:ℤ)^l) <= g:=upp
  have o:v <= e:=_elVE ii iv vn en ve
  have H:w <= 2*g+a-r /\ 2*g+a-r <= w:=_elEq' wm
  have Q:w <= 2*r+i-4*v:=wv
  have S:5*w <= 4*g+4*r-2*e+5*i+2:=wp
  have B:0 <= ((2:ℤ)^l*D) \/ k-r+w-64 <= 2*64*((k-r+w-64)/128) /\ 2*64*((k-r+w-64)/128) <= k-r+w-64:=_elPar parity lh
  by_contra! hn
  have E:1+(2133)*k+(10004)*r+(-9999)*e+(2132)*w+(-9999)*g+(10002)*i+(-9999)*v+(10000)*((2:ℤ)^l*D)+(10001)*e+(1135)*cash <= 0:=by clear * - hn;omega
  obtain B|B:=B
  .exact _c28 _E 2 E L F C.1 m o H.2 Q S B N O
  .obtain K|K:=lt_or_ge ((k-r+w)/64) 11
   .obtain A|A:=lt_or_ge ((k-r+w-64)/128) 5
    .exact _c28 _E 3 E A L F G C.1 m M o H.2 B.1 N O
    .exact _c26 _E 22 K A P.1 B.2
   .obtain A|A:=lt_or_ge ((r-e)/2) 171
    .exact _c28 _E 4 E K A U F G C.2 c.1 P.2 M H.2 Q q W
    .obtain T|T:=lt_or_ge (g/512) 2
     .exact _c28 _E 5 E K A T U G C.2 c.2 P.2 f.1 M S V W
     .exact _c28 _E 6 E T L F G C.2 f.2 H.2 Q S V N O
def T75L372 : ueU := ⟨2135,10011,-9997,2132,-9997,10005,2,9999,10000⟩
theorem T75gL372 {j l:ℕ} (lj:l+3 <= j) (hl:l=6) : T75L372.Good72 1136 j l := by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 let _E:List Int:=[r,w,e,k,i,v,g,2 ^ l * D,2 ^ l,(r - e) / 2,cash,0,a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,g / 512,0,(k - r + w) / 64,0,0,(k - r + w - 64) / 128]
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:64∣(2:ℤ)^l:=show (2:ℤ)^6∣2^l from pow_dvd_pow _ (by omega)
 have hh75:2∣(2:ℤ)^l:=dvd_trans (by decide : (2:ℤ)∣64) pd
 have gd:512∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g -> 8*(2:ℤ)^l <= g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0) := (ng hn).1
 have lh:(2:ℤ)^l=64:=by rw[hl];decide
 have parity (hn:(2:ℤ)^l*D<0) := (ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [ueU.value,T75L372,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false, if_false]
  have S:0 <= i:=ii
  have C:0 <= v:=vn
  have o:i+v <= 1:=iv
  have Q:e <= 1:=eu
  have H:0 <= r:=rn
  have N:0 <= k+i:=_elKI ki
  have U:8*k-4*w-34-31*i <= cash:=floor
  have L:0 <= cash:=pos
  have f:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=lo
  have O:64 <= ((2:ℤ)^l) /\ ((2:ℤ)^l) <= 64:=_elEq lh
  have M:r-e <= 2*((r-e)/2) /\ 2*((r-e)/2) <= r-e:=_elMod2 er
  have A:k-r+w <= -((2:ℤ)^l) \/ ((2:ℤ)^l) <= k-r+w \/ k-r+w <= 0 /\ 0 <= k-r+w:=_elStp stp
  have E:g <= 0 /\ 0 <= g:=_elEq' g0
  have T:w <= r+i:=wi
  have F:0 <= w \/ -w <= k:=_elZero zero
  have B:i+v <= 0 \/ e <= 0:=_elND ii iv vn en eu nd
  have K:r-k-w <= ((2:ℤ)^l*D) \/ k-r+w <= ((2:ℤ)^l*D):=_elZL zl
  have V:0 <= ((2:ℤ)^l*D) \/ k-r+w-64 <= 2*64*((k-r+w-64)/128) /\ 2*64*((k-r+w-64)/128) <= k-r+w-64:=_elPar parity lh
  by_contra! hn
  have G:1+(2135)*k+(10011)*r+(-9997)*e+(2132)*w+(-9997)*g+(10005)*i+(2)*v+(9999)*((2:ℤ)^l*D)+(10000)*0+(1136)*cash <= 0:=by clear * - hn g0;omega
  obtain V|V:=V
  .obtain F|F:=F
   .obtain B|B:=B
    .obtain P|P:=lt_or_ge ((r-e)/2) 0
     .exact _c0 _E 0 P M.1 Q H
     .exact _c28 _E 7 G P S C M.2 E.1 F V H N L
    .exact _c28 _E 8 G C E.1 T F B V H N L
   .obtain B|B:=B
    .obtain P|P:=lt_or_ge ((r-e)/2) 0
     .exact _c0 _E 0 P M.1 Q H
     .exact _c28 _E 9 G P S C M.2 E.1 F V H N L
    .exact _c28 _E 10 G S C E.1 T F B V H L
  .obtain K|K:=K
   .obtain B|B:=B
    .obtain P|P:=lt_or_ge ((r-e)/2) 0
     .exact _c0 _E 0 P M.1 Q H
     .obtain A|A|A:=A
      .exact _c28 _E 11 G C O.1 A E.1 K Q H N U L
      .exact _c28 _E 12 G P C O.1 M.2 A E.1 T B K Q U
      .exact _c28 _E 13 G P S C M.2 A.1 E.1 T K H L
    .obtain A|A|A:=A
     .exact _c28 _E 14 G C O.1 A E.1 B K H N U L
     .exact _c28 _E 15 G C O.1 A E.1 o T B K H U
     .exact _c28 _E 16 G S C A.1 E.1 T B K H L
   .obtain F|F:=F
    .obtain B|B:=B
     .obtain W|W:=lt_or_ge ((r-e)/2) 0
      .exact _c0 _E 0 W M.1 Q H
      .obtain A|A|A:=A
       .obtain c|c:=lt_or_ge ((r-e)/2) 32
        .exact _c25 _E 11 c C O.1 M.1 A F B Q N
        .exact _c28 _E 17 G c S C f O.2 M.2 E.1 F K N L
       .exact _c28 _E 18 G C O.1 A E.1 T K Q H U L
       .exact _c28 _E 19 G W S C M.2 A.2 E.1 F K N L
     .obtain A|A|A:=A
      .obtain m|m:=lt_or_ge ((r-e)/2) 32
       .exact _c27 _E 15 m C O.1 M.1 A o F B N
       .exact _c28 _E 20 G m C f O.2 M.2 E.1 F B K N L
      .exact _c28 _E 21 G C O.1 A E.1 T B K H U L
      .exact _c28 _E 22 G C A.2 E.1 F B K H N L
    .obtain B|B:=B
     .obtain W|W:=lt_or_ge ((r-e)/2) 0
      .exact _c0 _E 0 W M.1 Q H
      .obtain A|A|A:=A
       .obtain c|c:=lt_or_ge ((r-e)/2) 32
        .exact _c25 _E 27 c O.1 M.1 A F Q
        .exact _c28 _E 23 G c S C f O.2 M.2 E.1 F K N L
       .exact _c28 _E 18 G C O.1 A E.1 T K Q H U L
       .exact _c28 _E 24 G W S C M.2 A.2 E.1 F K N L
     .exact _c28 _E 25 G S C E.1 T F B K H L
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .have L:0 <= i:=ii
  have B:0 <= v:=vn
  have M:i+v <= 1:=iv
  have C:0 <= e:=en
  have N:0 <= k+i:=_elKI ki
  have O:4*v-3*i <= 2*k-w:=_elSO so bn
  have P:8*k-4*w-34-31*i <= cash:=floor
  have E:0 <= cash:=pos
  have F:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=lo
  have G:64 <= ((2:ℤ)^l) /\ ((2:ℤ)^l) <= 64:=_elEq lh
  have H:8*((2:ℤ)^l) <= g:=upp
  have Q:g <= r:=gr
  have A:5*g <= 4*r \/ 2*g <= w+r:=fd
  by_contra! hn
  have K:1+(2135)*k+(10011)*r+(-9997)*e+(2132)*w+(-9997)*g+(10005)*i+(2)*v+(9999)*((2:ℤ)^l*D)+(10000)*e+(1136)*cash <= 0:=by clear * - hn;omega
  obtain A|A:=A
  .exact _c28 _E 26 K B F G.1 H M A C N P E
  .exact _c28 _E 27 K L B F G.1 H Q A C O E
 .have A:0 <= i:=ii
  have B:0 <= v:=vn
  have C:0 <= e:=en
  have E:0 <= r:=rn
  have F:0 <= k+i:=_elKI ki
  have G:0 <= cash:=pos
  have H:64 <= ((2:ℤ)^l) /\ ((2:ℤ)^l) <= 64:=_elEq lh
  have K:8*((2:ℤ)^l) <= g:=upp
  have L:k <= r-w /\ r-w <= k:=_elEq' kn
  have M:g-((2:ℤ)^l*D) <= r+i:=lg
  by_contra! hn
  have N:1+(2135)*k+(10011)*r+(-9997)*e+(2132)*w+(-9997)*g+(10005)*i+(2)*v+(9999)*((2:ℤ)^l*D)+(10000)*e+(1136)*cash <= 0:=by clear * - hn;omega
  exact _c28 _E 28 N A B H.1 K L.2 M C E F G
 .have H:0 <= i:=ii
  have C:0 <= v:=vn
  have V:i+v <= 1:=iv
  have E:0 <= e:=en
  have K:4*v-3*i <= 2*k-w:=_elSO so bn
  have W:8*k-4*w-34-31*i <= cash:=floor
  have L:0 <= cash:=pos
  have M:0 <= a:=an
  have N:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=lo
  have F:64 <= ((2:ℤ)^l) /\ ((2:ℤ)^l) <= 64:=_elEq lh
  have S:k-r+w <= 64*((k-r+w)/64) /\ 64*((k-r+w)/64) <= k-r+w:=by clear * - td ii iv vn eu en;omega
  have T:g <= 8*64*(g/512) /\ 8*64*(g/512) <= g:=by clear * - gd ii iv vn eu en;omega
  have U:8*((2:ℤ)^l) <= g:=upp
  have O:w <= 2*g+a-r /\ 2*g+a-r <= w:=_elEq' wm
  have c:w <= 2*r+i-4*v:=wv
  have P:5*w <= 4*g+4*r-2*e+5*i+2:=wp
  have B:0 <= ((2:ℤ)^l*D) \/ k-r+w-64 <= 2*64*((k-r+w-64)/128) /\ 2*64*((k-r+w-64)/128) <= k-r+w-64:=_elPar parity lh
  by_contra! hn
  have G:1+(2135)*k+(10011)*r+(-9997)*e+(2132)*w+(-9997)*g+(10005)*i+(2)*v+(9999)*((2:ℤ)^l*D)+(10000)*e+(1136)*cash <= 0:=by clear * - hn;omega
  obtain B|B:=B
  .exact _c28 _E 29 G H C M F.1 U O.2 P B E K L
  .obtain Q|Q:=lt_or_ge ((k-r+w)/64) 11
   .obtain A|A:=lt_or_ge ((k-r+w-64)/128) 5
    .exact _c28 _E 30 G A H C M N F.1 U O.2 B.1 E K L
    .exact _c26 _E 22 Q A S.1 B.2
   .obtain A|A:=lt_or_ge (g/512) 2
    .exact _c28 _E 31 G Q A C N F.2 S.2 T.1 V c P E W
    .exact _c29 _E 0 G A H C M N F.2 T.2 O.2 P E K L
def T75L485 : ueU := ⟨955,4483,-4574,952,-4469,10005,-6748,4471,10000⟩
theorem T75gL485 {j l:ℕ} (lj:l+3 <= j) (hl:l=4) : T75L485.Good72 909 j l := by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 let _E:List Int:=[r,w,e,k,i,v,g,2 ^ l * D,2 ^ l,(r - e) / 2,cash,0,a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,g / 128,0,0,0,0,(k - r + w) / 16,0,0,0,0,0,0,0,0,(k - r + w - 16) / 32]
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:16∣(2:ℤ)^l:=show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)
 have hh75:2∣(2:ℤ)^l:=dvd_trans (by decide : (2:ℤ)∣16) pd
 have gd:128∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g -> 8*(2:ℤ)^l <= g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0) := (ng hn).1
 have lh:(2:ℤ)^l=16:=by rw[hl];decide
 have parity (hn:(2:ℤ)^l*D<0) := (ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [ueU.value,T75L485,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false, if_false]
  have H:0 <= i:=ii
  have q:0 <= v:=vn
  have W:i+v <= 1:=iv
  have P:e <= 1:=eu
  have Q:0 <= r:=rn
  have m:0 <= k+i:=_elKI ki
  have K:4*v-3*i <= 2*k-w:=_elSO so bn
  have V:8*k-4*w-34-31*i <= cash:=floor
  have F:0 <= cash:=pos
  have s:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=lo
  have M:16 <= ((2:ℤ)^l) /\ ((2:ℤ)^l) <= 16:=_elEq lh
  have O:r-e <= 2*((r-e)/2) /\ 2*((r-e)/2) <= r-e:=_elMod2 er
  have A:k-r+w <= -((2:ℤ)^l) \/ ((2:ℤ)^l) <= k-r+w \/ k-r+w <= 0 /\ 0 <= k-r+w:=_elStp stp
  have C:g <= 0 /\ 0 <= g:=_elEq' g0
  have U:w <= r+i:=wi
  have N:0 <= w \/ -w <= k:=_elZero zero
  have S:v <= 0 \/ 2 <= r /\ w <= 0:=_elZ3a ii iv vn z3
  have c:v <= 0 \/ 0 <= w \/ 1-w <= k:=_elZ3b ii iv vn z3
  have B:i+v <= 0 \/ e <= 0:=_elND ii iv vn en eu nd
  have G:r-k-w <= ((2:ℤ)^l*D) \/ k-r+w <= ((2:ℤ)^l*D):=_elZL zl
  have L:0 <= ((2:ℤ)^l*D) \/ k-r+w-16 <= 2*16*((k-r+w-16)/32) /\ 2*16*((k-r+w-16)/32) <= k-r+w-16:=_elPar parity lh
  by_contra! hn
  have E:1+(955)*k+(4483)*r+(-4574)*e+(952)*w+(-4469)*g+(10005)*i+(-6748)*v+(4471)*((2:ℤ)^l*D)+(10000)*0+(909)*cash <= 0:=by clear * - hn g0;omega
  obtain N|N:=N
  .obtain L|L:=L
   .obtain B|B:=B
    .obtain T|T:=lt_or_ge ((r-e)/2) 0
     .exact _c0 _E 0 T O.1 P Q
     .obtain A|A|A:=A
      .exact _c29 _E 1 E H M.1 A C.1 N L P m K F
      .exact _c29 _E 2 E M.1 A C.1 U B L P Q V F
      .exact _c29 _E 3 E T H O.2 A.2 C.1 N B L K F
    .obtain A|A|A:=A
     .exact _c29 _E 4 E H M.1 A C.1 N B L m K F
     .exact _c29 _E 5 E M.1 A C.1 W U B L Q V F
     .exact _c29 _E 6 E H A.1 C.1 N B L Q K F
   .obtain G|G:=G
    .obtain B|B:=B
     .obtain f|f:=lt_or_ge ((r-e)/2) 0
      .exact _c0 _E 0 f O.1 P Q
      .obtain A|A|A:=A
       .exact _c29 _E 7 E H M.1 A C.1 N G P m K F
       .exact _c29 _E 8 E f q M.1 O.2 A C.1 U B G P V
       .exact _c29 _E 9 E f H O.2 A.1 C.1 N B G K F
     .obtain A|A|A:=A
      .exact _c29 _E 10 E H M.1 A C.1 N B G m K F
      .exact _c29 _E 11 E q M.1 A C.1 W U B G Q V
      .exact _c29 _E 12 E H A.1 C.1 U N B G K F
    .obtain B|B:=B
     .obtain f|f:=lt_or_ge ((r-e)/2) 0
      .exact _c0 _E 0 f O.1 P Q
      .obtain A|A|A:=A
       .obtain o|o:=lt_or_ge ((r-e)/2) 8
        .exact _c7 _E 27 o q M.1 O.1 A N B P m
        .exact _c29 _E 13 E o H s M.2 O.2 C.1 N B P K F
       .exact _c29 _E 14 E M.1 A C.1 U B G P Q V F
       .exact _c29 _E 15 E f H O.2 A.2 C.1 N B G K F
     .exact _c29 _E 16 E H C.1 U N B G m K F
  .obtain G|G:=G
   .obtain B|B:=B
    .obtain T|T:=lt_or_ge ((r-e)/2) 0
     .exact _c0 _E 0 T O.1 P Q
     .obtain L|L:=L
      .exact _c29 _E 17 E T H O.2 C.1 B G L Q K F
      .obtain A|A|A:=A
       .exact _c29 _E 18 E M.1 A C.1 N B G P K V F
       .exact _c29 _E 8 E T q M.1 O.2 A C.1 U B G P V
       .exact _c29 _E 19 E T H O.2 A.1 C.1 B G Q K F
    .obtain L|L:=L
     .obtain S|S:=S
      .exact _c29 _E 20 E H C.1 S B G L Q K F
      .exact _c29 _E 21 E H C.1 W S.1 S.2 B G L F
     .obtain A|A|A:=A
      .exact _c29 _E 22 E M.1 A C.1 W N B G K V F
      .exact _c29 _E 11 E q M.1 A C.1 W U B G Q V
      .obtain S|S:=S
       .exact _c29 _E 23 E H A.1 C.1 U S B G Q F
       .exact _c29 _E 24 E H A.1 C.1 W S.1 S.2 B G F
   .obtain B|B:=B
    .obtain T|T:=lt_or_ge ((r-e)/2) 0
     .exact _c0 _E 0 T O.1 P Q
     .obtain L|L:=L
      .obtain A|A|A:=A
       .exact _c29 _E 25 E H M.1 A C.1 N B L P K F
       .exact _c29 _E 14 E M.1 A C.1 U B G P Q V F
       .exact _c29 _E 26 E T H O.2 A.2 C.1 N B L K F
      .obtain A|A|A:=A
       .obtain o|o:=lt_or_ge ((r-e)/2) 8
        .exact _c11 _E 4 o M.1 O.1 A N P
        .exact _c29 _E 27 E o H s M.2 O.2 C.1 N B P K F
       .exact _c29 _E 14 E M.1 A C.1 U B G P Q V F
       .exact _c29 _E 28 E T H O.2 A.2 C.1 N B G K F
    .obtain S|S:=S
     .exact _c29 _E 29 E H C.1 N S B G Q K F
     .obtain L|L:=L
      .exact _c29 _E 30 E H C.1 W N S.1 B L K F
      .obtain A|A|A:=A
       .obtain c|c|c:=c
        .exact _c29 _E 31 E H M.1 A C.1 N c B G K F
        .exact _c30 _E 0 E H M.1 A C.1 c B G m K F
        .obtain y|y:=lt_or_ge v 1
         .exact _c30 _E 1 E y H M.1 A C.1 S.2 c B G F
         .obtain x|x:=lt_or_ge ((r-e)/2) 9
          .exact _c13 _E 2 x M.1 O.1 A c B
          .exact _c30 _E 2 E x H s M.2 O.2 C.1 W c B K F
       .exact _c30 _E 3 E M.1 A C.1 W S.1 S.2 B G V F
       .exact _c30 _E 4 E H A.2 C.1 W S.1 S.2 B G F
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .have L:0 <= i:=ii
  have M:i+v <= 1:=iv
  have N:0 <= e:=en
  have O:0 <= k+i:=_elKI ki
  have B:4*v-3*i <= 2*k-w:=_elSO so bn
  have P:8*k-4*w-34-31*i <= cash:=floor
  have C:0 <= cash:=pos
  have E:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=lo
  have F:16 <= ((2:ℤ)^l) /\ ((2:ℤ)^l) <= 16:=_elEq lh
  have G:8*((2:ℤ)^l) <= g:=upp
  have H:v <= e:=_elVE ii iv vn en ve
  have Q:g <= r:=gr
  have A:5*g <= 4*r \/ 2*g <= w+r:=fd
  by_contra! hn
  have K:1+(955)*k+(4483)*r+(-4574)*e+(952)*w+(-4469)*g+(10005)*i+(-6748)*v+(4471)*((2:ℤ)^l*D)+(10000)*e+(909)*cash <= 0:=by clear * - hn;omega
  obtain A|A:=A
  .exact _c30 _E 5 K E F.1 G M H A O B P C
  .exact _c30 _E 6 K L E F.1 G H Q A N B C
 .have B:0 <= i:=ii
  have N:e <= 1:=eu
  have O:0 <= r:=rn
  have C:4*v-3*i <= 2*k-w:=_elSO so bn
  have E:0 <= cash:=pos
  have F:16 <= ((2:ℤ)^l) /\ ((2:ℤ)^l) <= 16:=_elEq lh
  have G:8*((2:ℤ)^l) <= g:=upp
  have H:v <= e:=_elVE ii iv vn en ve
  have K:k <= r-w /\ r-w <= k:=_elEq' kn
  have L:g-((2:ℤ)^l*D) <= r+i:=lg
  have A:v <= 0 \/ 2 <= r:=_elVR ii iv vn vr
  by_contra! hn
  have M:1+(955)*k+(4483)*r+(-4574)*e+(952)*w+(-4469)*g+(10005)*i+(-6748)*v+(4471)*((2:ℤ)^l*D)+(10000)*e+(909)*cash <= 0:=by clear * - hn;omega
  obtain A|A:=A
  .exact _c30 _E 7 M B F.1 G H K.2 L A O C E
  .exact _c30 _E 8 M B F.1 G H K.2 L A N C E
 .have c:0 <= i:=ii
  have o:0 <= v:=vn
  have A:0 <= e:=en
  have x:e <= 1:=eu
  have S:4*v-3*i <= 2*k-w:=_elSO so bn
  have s:8*k-4*w-34-31*i <= cash:=floor
  have G:0 <= cash:=pos
  have H:0 <= a:=an
  have F:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=lo
  have B:16 <= ((2:ℤ)^l) /\ ((2:ℤ)^l) <= 16:=_elEq lh
  have f:r-e <= 2*((r-e)/2) /\ 2*((r-e)/2) <= r-e:=_elMod2 er
  have K:k-r+w <= 16*((k-r+w)/16) /\ 16*((k-r+w)/16) <= k-r+w:=by clear * - td ii iv vn eu en;omega
  have L:g <= 8*16*(g/128) /\ 8*16*(g/128) <= g:=by clear * - gd ii iv vn eu en;omega
  have m:8*((2:ℤ)^l) <= g:=upp
  have M:v <= e:=_elVE ii iv vn en ve
  have N:w <= 2*g+a-r /\ 2*g+a-r <= w:=_elEq' wm
  have W:w <= 2*r+i-4*v:=wv
  have q:5*w <= 4*g+4*r-2*e+5*i+2:=wp
  have U:0 <= ((2:ℤ)^l*D) \/ k-r+w-16 <= 2*16*((k-r+w-16)/32) /\ 2*16*((k-r+w-16)/32) <= k-r+w-16:=_elPar parity lh
  by_contra! hn
  have C:1+(955)*k+(4483)*r+(-4574)*e+(952)*w+(-4469)*g+(10005)*i+(-6748)*v+(4471)*((2:ℤ)^l*D)+(10000)*e+(909)*cash <= 0:=by clear * - hn;omega
  obtain U|U:=U
  .exact _c30 _E 9 C c H B.1 m M N.2 W U A S G
  .obtain V|V:=lt_or_ge ((k-r+w)/16) 11
   .obtain O|O:=lt_or_ge i 1
    .obtain E|E:=lt_or_ge ((k-r+w-16)/32) 5
     .exact _c30 _E 10 C E c H F B.1 m M N.2 U.1 A S G
     .exact _c30 _E 11 V E K.1 U.2
    .exact _c30 _E 12 C V O H F B.1 K.1 m M N.2 A S G
   .obtain O|O:=lt_or_ge ((r-e)/2) 43
    .exact _c30 _E 13 C V O o H F B.1 f.1 K.2 m N.2 W x G
    .obtain E|E:=lt_or_ge i 1
     .obtain P|P:=lt_or_ge k 91
      .obtain Q|Q:=lt_or_ge (g/128) 2
       .exact _c30 _E 14 V O E P Q f.2 K.2 L.1 q A
       .exact _c30 _E 15 C E P Q o H F B.2 L.2 N.2 A S G
      .obtain Q|Q:=lt_or_ge ((k-r+w)/16) 12
       .obtain T|T:=lt_or_ge (g/128) 2
        .exact _c30 _E 16 C O E P Q T F B.2 f.2 K.1 L.1 M A s
        .exact _c30 _E 17 C Q T c H F B.2 K.1 L.2 M N.2 A S G
       .obtain T|T:=lt_or_ge (g/128) 2
        .exact _c30 _E 18 C E Q T o F B.2 K.2 L.1 W q A s
        .exact _c30 _E 19 C T c H F B.2 L.2 M N.2 W A S G
     .obtain P|P:=lt_or_ge (g/128) 2
      .exact _c30 _E 20 C V O E P F B.2 f.2 K.2 L.1 M q A G
      .exact _c30 _E 21 C E P H F B.2 L.2 M N.2 W A S G
def T75L449 : ueU := ⟨35516,160525,2700,35513,-160510,1000005,-176028,160513,0⟩
theorem T75gL449 {j l:ℕ} (lj:l+3 <= j) (hl:l=3) : T75L449.Good72 33334 j l := by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 let _E:List Int:=[r,w,e,k,i,v,g,2 ^ l * D,2 ^ l,(r - e) / 2,cash,0,a,0,0,0,g / 64,0,0,0,(k - r + w) / 8,0,0,0,(g - (2 ^ l * D)) / 8]
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:8∣(2:ℤ)^l:=show (2:ℤ)^3∣2^l from pow_dvd_pow _ (by omega)
 have hh75:2∣(2:ℤ)^l:=dvd_trans (by decide : (2:ℤ)∣8) pd
 have gd:64∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g -> 8*(2:ℤ)^l <= g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0) := (ng hn).1
 have lh:(2:ℤ)^l=8:=by rw[hl];decide
 have parity (hn:(2:ℤ)^l*D<0) := (ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [ueU.value,T75L449,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false, if_false]
  have H:0 <= i:=ii
  have Q:i+v <= 1:=iv
  have E:0 <= e:=en
  have P:0 <= r:=rn
  have W:0 <= k+i:=_elKI ki
  have L:4*v-3*i <= 2*k-w:=_elSO so bn
  have S:8*k-4*w-34-31*i <= cash:=floor
  have K:0 <= cash:=pos
  have c:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=lo
  have N:8 <= ((2:ℤ)^l) /\ ((2:ℤ)^l) <= 8:=_elEq lh
  have A:k-r+w <= -((2:ℤ)^l) \/ ((2:ℤ)^l) <= k-r+w \/ k-r+w <= 0 /\ 0 <= k-r+w:=_elStp stp
  have F:g <= 0 /\ 0 <= g:=_elEq' g0
  have V:w <= r+i:=wi
  have O:0 <= w \/ -w <= k:=_elZero zero
  have B:v <= 0 \/ 2 <= r /\ w <= 0:=_elZ3a ii iv vn z3
  have T:v <= 0 \/ 0 <= w \/ 1-w <= k:=_elZ3b ii iv vn z3
  have C:r-k-w <= ((2:ℤ)^l*D) \/ k-r+w <= ((2:ℤ)^l*D):=_elZL zl
  have M:0 <= ((2:ℤ)^l*D) \/ k-r+w-8 <= 2*8*((k-r+w-8)/16) /\ 2*8*((k-r+w-8)/16) <= k-r+w-8:=_elPar parity lh
  by_contra! hn
  have G:1+(35516)*k+(160525)*r+(2700)*e+(35513)*w+(-160510)*g+(1000005)*i+(-176028)*v+(160513)*((2:ℤ)^l*D)+(33334)*cash <= 0:=by clear * - hn g0;omega
  obtain O|O:=O
  .obtain M|M:=M
   .obtain A|A|A:=A
    .exact _c30 _E 22 G H N.1 A F.1 O E M W L K
    .exact _c30 _E 23 G N.1 A F.1 Q V E M P S K
    .exact _c30 _E 24 G H A.1 F.1 O E M P L K
   .obtain C|C:=C
    .obtain A|A|A:=A
     .exact _c30 _E 25 G H N.1 A F.1 O C E W L K
     .obtain B|B:=B
      .obtain U|U:=lt_or_ge i 1
       .exact _c30 _E 26 G U N.1 A F.1 V B C E P S
       .exact _c30 _E 27 G U c N.2 F.1 V B C E P K
      .exact _c30 _E 28 G H N.1 A F.1 Q B.1 B.2 C E S
     .exact _c30 _E 29 G H A.1 F.1 O C E P L K
    .exact _c30 _E 30 G H F.1 V O C E W L K
  .obtain C|C:=C
   .obtain M|M:=M
    .obtain B|B:=B
     .exact _c30 _E 31 G H F.1 B C E M P L K
     .exact _c31 _E 0 G H F.1 Q B.1 B.2 C E M K
    .obtain A|A|A:=A
     .exact _c31 _E 1 G H N.1 A F.1 O C E L S K
     .obtain B|B:=B
      .obtain U|U:=lt_or_ge i 1
       .exact _c30 _E 26 G U N.1 A F.1 V B C E P S
       .exact _c30 _E 27 G U c N.2 F.1 V B C E P K
      .exact _c30 _E 28 G H N.1 A F.1 Q B.1 B.2 C E S
     .obtain B|B:=B
      .exact _c31 _E 2 G H A.1 F.1 B C E P L K
      .exact _c31 _E 3 G H A.1 F.1 Q B.1 B.2 C E K
   .obtain B|B:=B
    .exact _c31 _E 4 G H F.1 O B C E P L K
    .obtain M|M:=M
     .exact _c31 _E 5 G H F.1 Q O B.1 E M L K
     .obtain A|A|A:=A
      .obtain T|T|T:=T
       .exact _c31 _E 6 G H N.1 A F.1 O T C E L K
       .exact _c31 _E 7 G H N.1 A F.1 O T C E L K
       .exact _c31 _E 8 G H N.1 A F.1 Q T C E L K
      .exact _c31 _E 9 G H N.1 A F.1 Q B.1 B.2 C E S
      .exact _c31 _E 10 G H A.2 F.1 Q B.1 B.2 C E K
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .have B:0 <= i:=ii
  have C:i+v <= 1:=iv
  have M:0 <= k+i:=_elKI ki
  have N:4*v-3*i <= 2*k-w:=_elSO so bn
  have O:8*k-4*w-34-31*i <= cash:=floor
  have E:0 <= cash:=pos
  have F:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=lo
  have G:8 <= ((2:ℤ)^l) /\ ((2:ℤ)^l) <= 8:=_elEq lh
  have H:8*((2:ℤ)^l) <= g:=upp
  have K:v <= e:=_elVE ii iv vn en ve
  have P:g <= r:=gr
  have A:5*g <= 4*r \/ 2*g <= w+r:=fd
  by_contra! hn
  have L:1+(35516)*k+(160525)*r+(2700)*e+(35513)*w+(-160510)*g+(1000005)*i+(-176028)*v+(160513)*((2:ℤ)^l*D)+(33334)*cash <= 0:=by clear * - hn;omega
  obtain A|A:=A
  .exact _c31 _E 11 L B F G.1 H C K A M O E
  .exact _c31 _E 12 L B F G.1 H C K P A N E
 .have E:0 <= i:=ii
  have T:i+v <= 1:=iv
  have V:e <= 1:=eu
  have W:0 <= r:=rn
  have F:4*v-3*i <= 2*k-w:=_elSO so bn
  have G:0 <= cash:=pos
  have H:8 <= ((2:ℤ)^l) /\ ((2:ℤ)^l) <= 8:=_elEq lh
  have O:r-e <= 2*((r-e)/2) /\ 2*((r-e)/2) <= r-e:=_elMod2 er
  have K:8*((2:ℤ)^l) <= g:=upp
  have B:v <= e:=_elVE ii iv vn en ve
  have C:k <= r-w /\ r-w <= k:=_elEq' kn
  have P:g-((2:ℤ)^l*D) <= r+i:=lg
  have A:v <= 0 \/ 2 <= r:=_elVR ii iv vn vr
  have U:g-((2:ℤ)^l*D) <= 8*((g-(2:ℤ)^l*D)/8) /\ 8*((g-(2:ℤ)^l*D)/8) <= g-((2:ℤ)^l*D):=by clear * - ds gd ii iv vn eu en;omega
  by_contra! hn
  have L:1+(35516)*k+(160525)*r+(2700)*e+(35513)*w+(-160510)*g+(1000005)*i+(-176028)*v+(160513)*((2:ℤ)^l*D)+(33334)*cash <= 0:=by clear * - hn;omega
  obtain A|A:=A
  .exact _c31 _E 13 L E H.1 K B C.2 P A W F G
  .obtain M|M:=lt_or_ge v 1
   .exact _c31 _E 14 L M E H.1 K B C.2 P A F G
   .obtain N|N:=lt_or_ge ((r-e)/2) 1
    .exact _c1 _E 10 N O.1 A V
    .obtain Q|Q:=lt_or_ge k 3
     .exact _c31 _E 15 M N Q O.2 T B C.2 F
     .obtain S|S:=lt_or_ge ((g-(2:ℤ)^l*D)/8) 1
      .exact _c31 _E 16 L M N Q S E H.1 O.2 K B C.2 U.1 G
      .exact _c31 _E 17 L S E H.1 K T B C.2 P U.2 F G
 .have N:0 <= i:=ii
  have s:0 <= v:=vn
  have y:i+v <= 1:=iv
  have U:0 <= e:=en
  have m:e <= 1:=eu
  have V:4*v-3*i <= 2*k-w:=_elSO so bn
  have C:0 <= cash:=pos
  have E:0 <= a:=an
  have K:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=lo
  have A:8 <= ((2:ℤ)^l) /\ ((2:ℤ)^l) <= 8:=_elEq lh
  have L:r-e <= 2*((r-e)/2) /\ 2*((r-e)/2) <= r-e:=_elMod2 er
  have W:k-r+w <= 8*((k-r+w)/8) /\ 8*((k-r+w)/8) <= k-r+w:=by clear * - td ii iv vn eu en;omega
  have c:g <= 8*8*(g/64) /\ 8*8*(g/64) <= g:=by clear * - gd ii iv vn eu en;omega
  have M:8*((2:ℤ)^l) <= g:=upp
  have x:v <= e:=_elVE ii iv vn en ve
  have B:w <= 2*g+a-r /\ 2*g+a-r <= w:=_elEq' wm
  have O:w <= 2*r+i-4*v:=wv
  have F:5*w <= 4*g+4*r-2*e+5*i+2:=wp
  have P:v <= 0 \/ a <= 1 /\ 1 <= a:=_elVA ii iv vn va
  have f:0 <= ((2:ℤ)^l*D) \/ k-r+w-8 <= 2*8*((k-r+w-8)/16) /\ 2*8*((k-r+w-8)/16) <= k-r+w-8:=_elPar parity lh
  by_contra! hn
  have G:1+(35516)*k+(160525)*r+(2700)*e+(35513)*w+(-160510)*g+(1000005)*i+(-176028)*v+(160513)*((2:ℤ)^l*D)+(33334)*cash <= 0:=by clear * - hn;omega
  obtain f|f:=f
  .exact _c31 _E 18 G N E A.1 M B.2 O F f U V C
  .obtain Q|Q:=lt_or_ge i 1
   .obtain S|S:=lt_or_ge ((k-r+w)/8) 11
    .exact _c31 _E 19 G S N E K A.1 W.1 M y x B.2 V C
    .obtain T|T:=lt_or_ge ((r-e)/2) 22
     .obtain H|H:=lt_or_ge e 1
      .exact _c24 _E 4 Q T H s E A.1 L.1 M B.2 O
      .obtain o|o:=lt_or_ge ((r-e)/2) 21
       .exact _c24 _E 5 Q o E A.1 L.1 M B.2 F m
       .obtain P|P:=P
        .obtain q|q:=lt_or_ge (g/64) 2
         .exact _c31 _E 20 G S H o q N K A.2 L.2 W.2 c.1 F P C
         .exact _c24 _E 7 Q T q E L.1 c.2 B.2 F m
        .exact _c31 _E 21 G S T K A.1 L.1 W.2 M B.2 O F P.2 m C
     .obtain H|H:=lt_or_ge (g/64) 2
      .exact _c31 _E 22 G S T H N K A.2 L.2 W.2 c.1 x F U C
      .exact _c31 _E 23 G H N E K A.2 c.2 B.2 O F U V C
   .exact _c31 _E 24 G Q s E K A.2 M B.2 O U V C
set_option maxHeartbeats 14000000
def T75L411 : ueU := ⟨3404,4412,-2458,-381,-4397,10005,-9382,4400,0⟩
theorem T75gL411 {j l:ℕ} (lj:l+3 <= j) (hl:l=2) : T75L411.Good75 1000 j l := by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor bonus
 let _E:List Int:=[r,w,e,k,i,v,g,2 ^ l * D,2 ^ l,(r - e) / 2,cash,0,a,0,0,0,0,g / 32,0,0,0,0,(k - r + w - 4) / 8,(k - r + w) / 4,0,(g - (2 ^ l * D)) / 4]
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:4∣(2:ℤ)^l:=show (2:ℤ)^2∣2^l from pow_dvd_pow _ (by omega)
 have hh75:2∣(2:ℤ)^l:=dvd_trans (by decide : (2:ℤ)∣4) pd
 have gd:32∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g -> 8*(2:ℤ)^l <= g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0) := (ng hn).1
 have lh:(2:ℤ)^l=4:=by rw[hl];decide
 have parity (hn:(2:ℤ)^l*D<0) := (ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [ueU.value,T75L411,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false, if_false]
  have L:0 <= i:=ii
  have f:0 <= v:=vn
  have m:i+v <= 1:=iv
  have W:e <= 1:=eu
  have T:0 <= r:=rn
  have o:0 <= k+i:=_elKI ki
  have S:4*v-3*i <= 2*k-w:=_elSO so bn
  have x:8*k-4*w-34-31*i <= cash:=floor
  have H:0 <= cash:=pos
  have c:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=lo
  have M:4 <= ((2:ℤ)^l) /\ ((2:ℤ)^l) <= 4:=_elEq lh
  have V:r-e <= 2*((r-e)/2) /\ 2*((r-e)/2) <= r-e:=_elMod2 er
  have B:k-r+w <= -((2:ℤ)^l) \/ ((2:ℤ)^l) <= k-r+w \/ k-r+w <= 0 /\ 0 <= k-r+w:=_elStp stp
  have C:g <= 0 /\ 0 <= g:=_elEq' g0
  have P:w <= r+i:=wi
  have N:0 <= w \/ -w <= k:=_elZero zero
  have Q:v <= 0 \/ 2 <= r /\ w <= 0:=_elZ3a ii iv vn z3
  have q:v <= 0 \/ 0 <= w \/ 1-w <= k:=_elZ3b ii iv vn z3
  have A:i+v <= 0 \/ e <= 0:=_elND ii iv vn en eu nd
  have K:r <= 0 \/ 2 <= r \/ w <= 0 \/ 2 <= w \/ k <= 1:=_elSH sh
  have F:r-k-w <= ((2:ℤ)^l*D) \/ k-r+w <= ((2:ℤ)^l*D):=_elZL zl
  have G:k <= 2 \/ 1 <= r \/ w <= -1 \/ 1 <= w \/ 1 <= i \/ 1 <= v \/ 4 <= cash:=by clear * - bonus rn g0 ii iv vn eu en;omega
  have O:0 <= ((2:ℤ)^l*D) \/ k-r+w-4 <= 2*4*((k-r+w-4)/8) /\ 2*4*((k-r+w-4)/8) <= k-r+w-4:=_elPar parity lh
  by_contra! hn
  have E:1+(3404)*k+(4412)*r+(-2458)*e+(-381)*w+(-4397)*g+(10005)*i+(-9382)*v+(4400)*((2:ℤ)^l*D)+(1000)*cash <= 0:=by clear * - hn g0;omega
  obtain F|F:=F
  .obtain A|A:=A
   .obtain N|N:=N
    .obtain U|U:=lt_or_ge ((r-e)/2) 0
     .exact _c0 _E 0 U V.1 W T
     .obtain O|O:=O
      .exact _c31 _E 25 E U L V.2 C.1 N A O T S H
      .obtain B|B|B:=B
       .exact _c31 _E 26 E M.1 B C.1 N A F W o S H
       .obtain G|G|G|G|G|G|G:=G
        .exact _c31 _E 27 f M.1 B P A G
        .obtain K|K|K|K|K:=K
         .exact _c31 _E 28 K G
         .exact _c31 _E 29 E L c M.2 C.1 P A K F W H
         .exact _c31 _E 30 E M.1 B C.1 A K F G W x H
         .exact _c31 _E 31 E L c M.2 C.1 P A K F W H
         .exact _c32 _E 0 f M.1 B P A K
        .exact _c32 _E 1 N G
        .obtain K|K|K|K|K:=K
         .exact _c32 _E 2 f P A K G
         .exact _c31 _E 29 E L c M.2 C.1 P A K F W H
         .exact _c32 _E 3 K G
         .exact _c31 _E 31 E L c M.2 C.1 P A K F W H
         .exact _c32 _E 0 f M.1 B P A K
        .exact _c32 _E 4 f A G
        .exact _c32 _E 5 L A G
        .exact _c32 _E 6 E U L c M.2 V.2 C.1 P A F G T
       .exact _c32 _E 7 E U L V.2 B.1 C.1 N F T S H
    .obtain U|U:=lt_or_ge ((r-e)/2) 0
     .exact _c0 _E 0 U V.1 W T
     .obtain O|O:=O
      .exact _c32 _E 8 E U L V.2 C.1 N A O T S H
      .obtain B|B|B:=B
       .exact _c32 _E 9 E L M.1 B C.1 N A F W S H
       .obtain G|G|G|G|G|G|G:=G
        .exact _c31 _E 27 f M.1 B P A G
        .obtain K|K|K|K|K:=K
         .exact _c31 _E 28 K G
         .exact _c31 _E 29 E L c M.2 C.1 P A K F W H
         .exact _c31 _E 30 E M.1 B C.1 A K F G W x H
         .exact _c31 _E 31 E L c M.2 C.1 P A K F W H
         .exact _c32 _E 0 f M.1 B P A K
        .exact _c32 _E 10 E U f M.1 V.2 B C.1 A F G T x
        .obtain K|K|K|K|K:=K
         .exact _c32 _E 2 f P A K G
         .exact _c31 _E 29 E L c M.2 C.1 P A K F W H
         .exact _c32 _E 3 K G
         .exact _c31 _E 31 E L c M.2 C.1 P A K F W H
         .exact _c32 _E 0 f M.1 B P A K
        .exact _c32 _E 4 f A G
        .exact _c32 _E 5 L A G
        .exact _c32 _E 6 E U L c M.2 V.2 C.1 P A F G T
       .exact _c32 _E 11 E U L V.2 B.1 C.1 A F T S H
   .obtain O|O:=O
    .obtain Q|Q:=Q
     .exact _c32 _E 12 E L C.1 Q A F O T S H
     .exact _c32 _E 13 E L C.1 m Q.1 Q.2 A F O H
    .obtain B|B|B:=B
     .exact _c32 _E 14 E L M.1 B C.1 m A F T S H
     .obtain Q|Q:=Q
      .obtain G|G|G|G|G|G|G:=G
       .exact _c32 _E 15 E M.1 B C.1 m P A F G T H
       .exact _c32 _E 16 E L c M.2 C.1 P Q A F G H
       .exact _c32 _E 17 E M.1 B C.1 Q A F G T x H
       .exact _c32 _E 18 E L c M.2 C.1 P Q A F G H
       .exact _c32 _E 19 E c M.2 C.1 P Q A F G T H
       .exact _c32 _E 20 Q G
       .exact _c32 _E 21 E L c M.2 C.1 P Q A F G T
      .exact _c32 _E 22 E M.1 B C.1 m Q.1 Q.2 A F x H
     .obtain Q|Q:=Q
      .exact _c32 _E 23 E L B.1 C.1 P Q A F T H
      .exact _c32 _E 24 E L B.1 C.1 m Q.1 Q.2 A F H
  .obtain N|N:=N
   .obtain A|A:=A
    .obtain U|U:=lt_or_ge ((r-e)/2) 0
     .exact _c0 _E 0 U V.1 W T
     .obtain O|O:=O
      .exact _c32 _E 25 E U L V.2 C.1 P N F O S H
      .obtain B|B|B:=B
       .obtain s|s:=lt_or_ge ((r-e)/2) 2
        .exact _c0 _E 11 s f M.1 V.1 B N A W o
        .exact _c32 _E 26 E s L c M.2 V.2 C.1 N F o S H
       .exact _c32 _E 27 E U L M.1 V.2 B C.1 P A F T H
       .exact _c32 _E 28 E U L V.2 B.2 C.1 N F o S H
    .obtain O|O:=O
     .exact _c32 _E 29 E L C.1 N A F O T S H
     .obtain B|B|B:=B
      .obtain y|y:=lt_or_ge i 1
       .exact _c32 _E 30 E y M.1 B C.1 N A F o S H
       .exact _c32 _E 31 E y M.1 B C.1 m N A F o H
      .exact _c33 _E 0 E L M.1 B C.1 m P N A F H
      .exact _c33 _E 1 E B.2 C.1 N A F T o S H
   .obtain A|A:=A
    .obtain U|U:=lt_or_ge ((r-e)/2) 0
     .exact _c0 _E 0 U V.1 W T
     .obtain O|O:=O
      .exact _c32 _E 8 E U L V.2 C.1 N A O T S H
      .obtain B|B|B:=B
       .obtain s|s:=lt_or_ge ((r-e)/2) 2
        .exact _c0 _E 21 s M.1 V.1 B N W
        .exact _c33 _E 2 E s L c M.2 V.2 C.1 N A F S H
       .exact _c32 _E 27 E U L M.1 V.2 B C.1 P A F T H
       .exact _c33 _E 3 E U L V.2 B.2 C.1 N A F S H
    .obtain Q|Q:=Q
     .exact _c33 _E 4 E L C.1 N Q A F T S H
     .obtain O|O:=O
      .exact _c33 _E 5 E L C.1 m N Q.1 A O S H
      .obtain B|B|B:=B
       .obtain q|q|q:=q
        .exact _c33 _E 6 E L M.1 B C.1 N q A F S H
        .exact _c33 _E 7 E L M.1 B C.1 N q A F S H
        .exact _c33 _E 8 E L M.1 B C.1 m q A F S H
       .exact _c33 _E 9 E L M.1 B C.1 m Q.1 Q.2 A F H
       .exact _c33 _E 10 E L B.2 C.1 m Q.1 Q.2 A F H
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .have L:0 <= i:=ii
  have M:i+v <= 1:=iv
  have B:e <= 1:=eu
  have N:0 <= k+i:=_elKI ki
  have C:4*v-3*i <= 2*k-w:=_elSO so bn
  have O:8*k-4*w-34-31*i <= cash:=floor
  have E:0 <= cash:=pos
  have F:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=lo
  have G:4 <= ((2:ℤ)^l) /\ ((2:ℤ)^l) <= 4:=_elEq lh
  have H:8*((2:ℤ)^l) <= g:=upp
  have P:v <= e:=_elVE ii iv vn en ve
  have Q:g <= r:=gr
  have A:2*g <= w+r \/ 2*g-i <= r:=far
  by_contra! hn
  have K:1+(3404)*k+(4412)*r+(-2458)*e+(-381)*w+(-4397)*g+(10005)*i+(-9382)*v+(4400)*((2:ℤ)^l*D)+(1000)*cash <= 0:=by clear * - hn;omega
  obtain A|A:=A
  .exact _c33 _E 11 K L F G.1 H P Q A B C E
  .exact _c33 _E 12 K F G.1 H M A B N C O E
 .have Q:0 <= i:=ii
  have q:0 <= v:=vn
  have S:i+v <= 1:=iv
  have F:e <= 1:=eu
  have o:0 <= r:=rn
  have B:4*v-3*i <= 2*k-w:=_elSO so bn
  have G:0 <= cash:=pos
  have H:4 <= ((2:ℤ)^l) /\ ((2:ℤ)^l) <= 4:=_elEq lh
  have C:r-e <= 2*((r-e)/2) /\ 2*((r-e)/2) <= r-e:=_elMod2 er
  have K:8*((2:ℤ)^l) <= g:=upp
  have V:v <= e:=_elVE ii iv vn en ve
  have A:k <= r-w /\ r-w <= k:=_elEq' kn
  have O:g-((2:ℤ)^l*D) <= r+i:=lg
  have L:v <= 0 \/ 2 <= r:=_elVR ii iv vn vr
  have T:g-((2:ℤ)^l*D) <= 4*((g-(2:ℤ)^l*D)/4) /\ 4*((g-(2:ℤ)^l*D)/4) <= g-((2:ℤ)^l*D):=by clear * - ds gd ii iv vn eu en;omega
  by_contra! hn
  have M:1+(3404)*k+(4412)*r+(-2458)*e+(-381)*w+(-4397)*g+(10005)*i+(-9382)*v+(4400)*((2:ℤ)^l*D)+(1000)*cash <= 0:=by clear * - hn;omega
  obtain U|U:=lt_or_ge ((r-e)/2) 0
  .exact _c0 _E 0 U C.1 F o
  .obtain L|L:=L
   .obtain N|N:=lt_or_ge e 1
    .exact _c33 _E 13 M N Q H.1 K A.2 O L o B G
    .obtain E|E:=lt_or_ge i 1
     .obtain P|P:=lt_or_ge k 1
      .exact _c1 _E 5 U N E P q C.2 A.2 B
      .exact _c33 _E 14 M P Q H.1 K A.1 O L F B G
     .exact _c33 _E 15 M U E H.1 C.2 K A.2 O L F B G
   .obtain N|N:=lt_or_ge i 1
    .obtain E|E:=lt_or_ge ((r-e)/2) 1
     .exact _c1 _E 10 E C.1 L F
     .obtain P|P:=lt_or_ge v 1
      .exact _c33 _E 16 M E P Q H.1 C.2 K A.2 O F B G
      .obtain W|W:=lt_or_ge k 3
       .exact _c1 _E 14 N E P W C.2 V A.2 B
       .obtain c|c:=lt_or_ge ((g-(2:ℤ)^l*D)/4) 1
        .exact _c33 _E 17 M E W c Q H.1 C.2 K S V A.1 T.1 G
        .obtain f|f:=lt_or_ge ((r-e)/2) 2
         .exact _c1 _E 16 N c f C.1 O T.2 F
         .obtain m|m:=lt_or_ge ((g-(2:ℤ)^l*D)/4) 2
          .exact _c33 _E 18 M f m Q H.1 C.2 K S V A.2 T.1 B G
          .exact _c33 _E 19 M m Q H.1 K S A.2 O T.2 F B G
    .exact _c33 _E 20 M N H.1 K S A.2 O L F B G
 .have M:0 <= i:=ii
  have s:0 <= v:=vn
  have xa:i+v <= 1:=iv
  have xb:0 <= e:=en
  have N:e <= 1:=eu
  have H:4*v-3*i <= 2*k-w:=_elSO so bn
  have E:0 <= cash:=pos
  have O:0 <= a:=an
  have F:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=lo
  have B:4 <= ((2:ℤ)^l) /\ ((2:ℤ)^l) <= 4:=_elEq lh
  have f:r-e <= 2*((r-e)/2) /\ 2*((r-e)/2) <= r-e:=_elMod2 er
  have V:k-r+w <= 4*((k-r+w)/4) /\ 4*((k-r+w)/4) <= k-r+w:=by clear * - td ii iv vn eu en;omega
  have P:g <= 8*4*(g/32) /\ 8*4*(g/32) <= g:=by clear * - gd ii iv vn eu en;omega
  have m:8*((2:ℤ)^l) <= g:=upp
  have x:v <= e:=_elVE ii iv vn en ve
  have C:w <= 2*g+a-r /\ 2*g+a-r <= w:=_elEq' wm
  have W:w <= 2*r+i-4*v:=wv
  have o:5*w <= 4*g+4*r-2*e+5*i+2:=wp
  have G:v <= 0 \/ a <= 1 /\ 1 <= a:=_elVA ii iv vn va
  have S:0 <= ((2:ℤ)^l*D) \/ k-r+w-4 <= 2*4*((k-r+w-4)/8) /\ 2*4*((k-r+w-4)/8) <= k-r+w-4:=_elPar parity lh
  by_contra! hn
  have A:1+(3404)*k+(4412)*r+(-2458)*e+(-381)*w+(-4397)*g+(10005)*i+(-9382)*v+(4400)*((2:ℤ)^l*D)+(1000)*cash <= 0:=by clear * - hn;omega
  obtain S|S:=S
  .exact _c33 _E 21 A M O B.1 m C.2 W o S N H E
  .obtain q|q:=lt_or_ge ((k-r+w)/4) 11
   .obtain K|K:=lt_or_ge ((k-r+w-4)/8) 5
    .obtain Q|Q:=lt_or_ge i 1
     .obtain U|U:=lt_or_ge e 1
      .exact _c33 _E 22 A K U M O F B.1 m x C.2 S.1 H E
      .obtain c|c:=lt_or_ge ((r-e)/2) 12
       .exact _c1 _E 24 K Q c s O B.1 f.1 m C.2 S.1 N H
       .obtain G|G:=G
        .obtain L|L:=lt_or_ge (g/32) 2
         .exact _c33 _E 23 A U c L M O F B.2 f.2 P.1 C.2 G H E
         .exact _c33 _E 24 A K L M O F B.2 P.2 C.2 G S.1 N H E
        .exact _c33 _E 25 A K M F B.1 m xa C.2 G.2 S.1 N H E
     .exact _c33 _E 26 A K Q O F B.1 m xa C.2 S.1 N H E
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
        .exact _c33 _E 27 A Q U T M F B.2 f.2 P.1 x o G E
        .obtain L|L:=lt_or_ge e 1
         .exact _c33 _E 28 A T L M s O F B.2 P.2 C.2 W H E
         .obtain y|y:=lt_or_ge ((k-r+w)/4) 22
          .exact _c33 _E 29 A T y M O F B.2 V.1 P.2 C.2 G N H E
          .exact _c33 _E 30 A y M O F B.2 V.2 C.2 W o N H E
       .obtain T|T:=lt_or_ge v 1
        .obtain L|L:=lt_or_ge (g/32) 2
         .exact _c33 _E 31 A Q U T L M F B.2 f.2 P.1 x C.1 G.1 E
         .exact _c34 _E 0 A T L M F B.2 P.2 C.2 o G.2 N H E
        .obtain L|L:=lt_or_ge (g/32) 2
         .exact _c34 _E 1 A q T L M F B.2 V.2 P.1 C.2 W G.2 N E
         .exact _c34 _E 2 A T L M F B.2 P.2 C.2 W G.2 N H E
    .obtain Q|Q:=lt_or_ge (g/32) 2
     .exact _c34 _E 3 A q K Q s O F B.2 V.2 P.1 C.2 W N E
     .exact _c34 _E 4 A K Q s O F B.2 P.2 C.2 W N H E
set_option maxHeartbeats 3500000 in
theorem h2VariationRow {j l:ℕ} {i b v k r e w g a z u n D:ℤ}
 (ft:Frame j l i b v k r e w g a z u n D) (lj:l+3<=j) (hl:l=1)
 (node:g=0 -> (i=1 \/ v=1) -> e=0)
 (sharp:g=0 -> r=1 -> w=1 -> k<=1) :
 0<=39*k+39*r-77*e-7*w-36*g+100*i-100*v+39*((2:ℤ)^l*D)+65*b:=by
 let _E:List Int:=[r,w,e,k,i,v,g,0,0,0,0,0,a,b,D]
 obtain ⟨_,lo,gd,_,td,_,neg⟩:=u4V ft lj
 have power:(2:ℤ)^l=2:=by simp [hl]
 rw[power] at lo gd td neg ⊢
 have cases:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft
 let rh:=(r-e)/2
 let gh:=g/16
 let th:=(k-r+w)/2
 let zh:=(k-r+w-2)/4
 have dlo:-1<=D:=by clear * - lo; omega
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
 try rw[power] at cases
 by_contra! h
 have A:39*k+39*r-77*e-7*w-36*g+100*i-100*v+78*D+65*b<=-1:=by clear * - h; omega
 rcases cases with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .have sh:=sharp g0
  have nh:=node g0
  have nd:i+v=0\/e=0:=by clear * - nh ii iv vn; omega
  have zw:0<=w∨-w<=k:=by clear * - zero; omega
  have zv:v=0\/2<=r/\w<=0:=by clear * - z3 vn iv ii; omega
  have zk:v=0\/0<=w\/1-w<=k:=by clear * - z3 vn iv ii; omega
  have zd:r-k-w<=2*D\/k-r+w<=2*D:=by clear * - zl; omega
  have sk:r=0\/2<=r\/w<=0\/2<=w\/k<=1:=by clear * - sh rn; omega
  obtain nd|nd:=nd
  .obtain h1|h1:=lt_or_ge rh 0
   .exact _c34 [r,0,e,0,0,0,0,0,0,0,0,0,0,0,0,rh] 5 eu rn re h1
   .obtain zd|zd:=zd
    .obtain t4|t4:=t4
     .obtain h4|h4:=lt_or_ge e 1
      .exact _c34 _E 6 ii bn rn so A g0 nd zd t4 h4
      .obtain h5|h5:=lt_or_ge th 0
       .exact _c34 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh,0,0,th] 7 ii bn eu ki re t2 A g0 nd h1 zd h5
       .obtain h6|h6:=lt_or_ge D 1
        .obtain h7|h7:=lt_or_ge k 1
         .exact _c34 [r,w,e,k,i,v,0,0,0,0,0,0,0,b,0,rh,0,0,th] 8 bn vn so re t2 nd h1 h4 h5 h7
         .obtain h8|h8:=lt_or_ge th 1
          .exact _c34 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh,0,0,th] 9 ii bn eu re t2 A g0 nd h1 t4 h7 h8
          .exact _c34 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh,0,0,th] 10 ii bn eu re t2 A g0 wi nd h1 t4 h8
        .exact _c34 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh,0,0,th] 11 ii bn eu so re t2 A g0 nd h1 h5 h6
     .obtain h4|h4:=lt_or_ge e 1
      .exact _c34 _E 12 ii bn rn A g0 wi nd zd h4
      .obtain h5|h5:=lt_or_ge th 0
       .exact _c34 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh,0,0,th] 7 ii bn eu ki re t2 A g0 nd h1 zd h5
       .obtain h6|h6:=lt_or_ge zh 0
        .exact _c34 [r,w,0,k,0,0,0,0,0,0,0,0,0,0,0,0,0,0,th,0,0,0,0,0,0,0,0,0,0,0,0,zh] 13 t2 t4 h5 h6
        .obtain sk|sk|sk|sk|sk:=sk
         .exact _c34 [r,0,e,0,0,0,0,0,0,0,0,0,0,0,0,rh] 14 re h1 h4 sk
         .obtain h8|h8:=lt_or_ge rh 1
          .exact _c34 [r,0,e,0,0,0,0,0,0,0,0,0,0,0,0,rh] 15 eu re sk h8
          .exact _c34 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh] 16 ii bn eu re A g0 wi nd zd h8
         .exact _c34 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh] 17 ii bn re A g0 nd h1 zd h4 sk
         .obtain h8|h8:=lt_or_ge rh 1
          .exact _c34 [r,w,e,0,i,v,0,0,0,0,0,0,0,0,0,rh] 18 vn eu re wi nd sk h8
          .exact _c34 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh] 16 ii bn eu re A g0 wi nd zd h8
         .exact _c34 [r,w,0,k,i,v,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,zh] 19 vn wi nd t4 h6 sk
    .obtain zw|zw:=zw
     .obtain t4|t4:=t4
      .obtain h5|h5:=lt_or_ge e 1
       .exact _c34 _E 20 ii bn rn so A g0 zd zw t4 h5
       .obtain h6|h6:=lt_or_ge th 0
        .exact _c34 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,0,0,0,th] 21 bn eu ki so t2 A g0 nd zw t4 h6
        .obtain h7|h7:=lt_or_ge D 1
         .obtain h8|h8:=lt_or_ge k 1
          .exact _c34 [r,w,e,k,i,v,0,0,0,0,0,0,0,b,0,rh,0,0,th] 8 bn vn so re t2 nd h1 h5 h6 h8
          .exact _c34 _E 22 ii bn eu A g0 nd zd zw h8
         .exact _c34 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh,0,0,th] 11 ii bn eu so re t2 A g0 nd h1 h6 h7
      .obtain h5|h5:=lt_or_ge e 1
       .exact _c34 _E 23 bn ki so A g0 nd zd zw h5
       .obtain h6|h6:=lt_or_ge th 0
        .obtain h7|h7:=lt_or_ge rh 1
         .exact _c34 [r,w,e,k,i,v,0,0,0,0,0,0,0,0,0,rh,0,0,th] 24 vn eu ki re t2 nd zw h6 h7
         .obtain h8|h8:=lt_or_ge th (-1:ℤ)
          .exact _c34 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,0,0,0,th] 25 bn eu ki so dlo t2 A g0 nd zw h8
          .obtain h9|h9:=lt_or_ge D 0
           .obtain h10|h10:=lt_or_ge k 1
            .exact _c34 [r,w,e,k,i,v,0,0,0,0,0,0,0,b,0,rh,0,0,th] 26 bn vn so re t2 nd h5 h7 h8 h10
            .exact _c34 _E 22 ii bn eu A g0 nd zd zw h10
           .exact _c34 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh,0,0,th] 27 ii bn eu so re t2 A g0 nd h7 h8 h9
        .obtain h7|h7:=lt_or_ge zh 0
         .exact _c34 [r,w,0,k,0,0,0,0,0,0,0,0,0,0,0,0,0,0,th,0,0,0,0,0,0,0,0,0,0,0,0,zh] 13 t2 t4 h6 h7
         .exact _c34 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,zh] 28 ii bn eu re A g0 wi nd h1 zd t4 h7
     .obtain t4|t4:=t4
      .obtain h5|h5:=lt_or_ge e 1
       .exact _c34 _E 29 ii bn so A g0 nd zd zw h5
       .obtain h6|h6:=lt_or_ge th 0
        .exact _c34 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,0,0,0,th] 30 ii bn eu so t2 A g0 nd zw t4 h6
        .obtain h7|h7:=lt_or_ge D 1
         .obtain h8|h8:=lt_or_ge k 1
          .exact _c34 [r,w,e,k,i,v,0,0,0,0,0,0,0,b,0,rh,0,0,th] 8 bn vn so re t2 nd h1 h5 h6 h8
          .exact _c34 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh] 31 ii bn eu re A g0 nd h1 zd t4 h8
         .exact _c34 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh,0,0,th] 11 ii bn eu so re t2 A g0 nd h1 h6 h7
      .obtain h5|h5:=lt_or_ge e 1
       .exact _c34 _E 29 ii bn so A g0 nd zd zw h5
       .obtain h6|h6:=lt_or_ge th 0
        .obtain h7|h7:=lt_or_ge rh 1
         .exact _c35 [r,w,e,k,0,0,0,0,0,0,0,0,0,0,0,rh,0,0,th] 0 eu re t2 zw h6 h7
         .obtain h8|h8:=lt_or_ge th (-1:ℤ)
          .exact _c35 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,0,0,0,th] 1 ii bn eu so dlo t2 A g0 nd zw h8
          .obtain h9|h9:=lt_or_ge D 0
           .obtain h10|h10:=lt_or_ge k 1
            .exact _c34 [r,w,e,k,i,v,0,0,0,0,0,0,0,b,0,rh,0,0,th] 26 bn vn so re t2 nd h5 h7 h8 h10
            .exact _c35 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh] 2 ii bn eu dlo re A g0 nd zd h7 h10
           .exact _c34 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh,0,0,th] 27 ii bn eu so re t2 A g0 nd h7 h8 h9
        .obtain h7|h7:=lt_or_ge zh 0
         .exact _c34 [r,w,0,k,0,0,0,0,0,0,0,0,0,0,0,0,0,0,th,0,0,0,0,0,0,0,0,0,0,0,0,zh] 13 t2 t4 h6 h7
         .exact _c34 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,zh] 28 ii bn eu re A g0 wi nd h1 zd t4 h7
  .obtain zd|zd:=zd
   .obtain t4|t4:=t4
    .obtain zv|zv:=zv
     .exact _c35 _E 3 ii bn rn so A g0 nd zd t4 zv
     .exact _c35 _E 4 ii bn iv so A g0 nd zd t4 zv.1
    .obtain zv|zv:=zv
     .exact _c35 _E 5 ii bn rn A g0 wi nd zd zv
     .exact _c35 _E 6 ii bn iv A g0 nd zd zv.1 zv.2
   .obtain t4|t4:=t4
    .obtain zw|zw:=zw
     .exact _c35 _E 7 ii bn rn so A g0 nd zd t4 zw
     .obtain zv|zv:=zv
      .exact _c35 _E 8 ii bn so A g0 nd zd zw zv
      .exact _c35 _E 9 ii bn iv so A g0 nd t4 zw zv.1
    .obtain zw|zw:=zw
     .obtain zv|zv:=zv
      .exact _c35 _E 10 bn ki so A g0 nd zd zw zv
      .exact _c35 _E 11 bn ki so dlo A g0 nd zd zw zv.1
     .obtain zv|zv:=zv
      .exact _c35 _E 8 ii bn so A g0 nd zd zw zv
      .obtain zk|zk|zk:=zk
       .exact _c35 _E 12 ii bn so dlo A g0 nd zw zv.1 zk
       .exact _c35 _E 13 ii bn so dlo A g0 nd zd zv.1 zk
       .exact _c35 _E 14 ii bn iv so A g0 nd zd zk
 have gp:16<=g:=by clear * - ge gd; omega
 have ve:v<=e:=by clear * - ve iv ii en; omega
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .omega
 .have rv:v=0\/2<=r:=by clear * - vr vn iv ii; omega
  obtain h0|h0:=lt_or_ge rh 0
  .exact _c34 [r,0,e,0,0,0,0,0,0,0,0,0,0,0,0,rh] 5 eu rn re h0
  .obtain h1|h1:=lt_or_ge e 1
   .exact _c35 _E 15 ii bn rn so A gp ve kn lg h1
   .obtain h2|h2:=lt_or_ge D 8
    .obtain h3|h3:=lt_or_ge k 0
     .exact _c35 [r,w,e,k,i,v,0,0,0,0,0,0,0,b,0,rh] 16 bn vn iv so re kn h0 h1 h3
     .obtain rv|rv:=rv
      .obtain h5|h5:=lt_or_ge i 1
       .obtain h6|h6:=lt_or_ge rh 1
        .exact _c35 [r,0,e,0,i,0,g,0,0,0,0,0,0,0,D,rh] 17 eu re gp lg h2 h5 h6
        .obtain h7|h7:=lt_or_ge D 7
         .exact _c35 _E 18 ii bn eu so A gp kn lg rv h7
         .obtain h8|h8:=lt_or_ge gh 2
          .exact _c35 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh,0,0,0,0,0,gh] 19 ii bn eu so re gt A kn rv h6 h7 h8
          .exact _c35 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,0,0,0,0,0,0,gh] 20 ii bn eu so gt A kn lg h2 rv h8
       .exact _c35 _E 21 bn eu so A gp lg h3 rv h5
      .obtain h5|h5:=lt_or_ge i 1
       .obtain h6|h6:=lt_or_ge rh 1
        .exact _c34 [r,0,e,0,0,0,0,0,0,0,0,0,0,0,0,rh] 15 eu re rv h6
        .obtain h7|h7:=lt_or_ge D 7
         .obtain h8|h8:=lt_or_ge v 1
          .exact _c35 _E 22 ii bn eu so A gp kn lg h7 h8
          .obtain h9|h9:=lt_or_ge rh 2
           .exact _c35 [r,0,e,0,i,0,g,0,0,0,0,0,0,0,D,rh] 23 eu re gp lg h5 h7 h9
           .obtain h10|h10:=lt_or_ge D 6
            .obtain h11|h11:=lt_or_ge rh 3
             .exact _c35 [r,0,e,0,i,0,g,0,0,0,0,0,0,0,D,rh] 24 eu re gp lg h5 h10 h11
             .obtain h12|h12:=lt_or_ge D 5
              .obtain h13|h13:=lt_or_ge rh 4
               .exact _c35 [r,0,e,0,i,0,g,0,0,0,0,0,0,0,D,rh] 25 eu re gp lg h5 h12 h13
               .exact _c35 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh] 26 ii bn iv eu so re A gp kn lg h13
              .obtain h13|h13:=lt_or_ge gh 2
               .exact _c35 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh,0,0,0,0,0,gh] 27 ii bn eu so re gt A ve kn h11 h12 h13
               .exact _c35 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,0,0,0,0,0,0,gh] 28 ii bn eu so gt A ve kn lg h10 h13
            .obtain h11|h11:=lt_or_ge gh 2
             .exact _c35 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh,0,0,0,0,0,gh] 29 ii bn eu so re gt A ve kn h9 h10 h11
             .exact _c35 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,0,0,0,0,0,0,gh] 30 ii bn eu so gt A ve kn lg h7 h11
         .obtain h8|h8:=lt_or_ge gh 2
          .obtain h9|h9:=lt_or_ge v 1
           .exact _c35 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh,0,0,0,0,0,gh] 31 ii bn eu so re gt A kn h6 h7 h8 h9
           .obtain h10|h10:=lt_or_ge k 3
            .exact _c36 [r,w,e,k,i,v,0,0,0,0,0,0,0,b,0,rh] 0 bn so re kn h1 h5 h6 h9 h10
            .exact _c36 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh,0,0,0,0,0,gh] 1 ii bn iv eu re gt A kn h6 h7 h8 h10
          .exact _c36 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,0,0,0,0,0,0,gh] 2 ii bn eu so gt A ve kn lg h2 h8
       .exact _c36 _E 3 bn iv eu so A gp lg h3 h5
    .obtain h3|h3:=lt_or_ge gh 2
     .obtain rv|rv:=rv
      .exact _c36 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh,0,0,0,0,0,gh] 4 ii bn eu so re gt A kn h0 h2 h3 rv
      .exact _c36 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,0,0,0,0,0,0,gh] 5 ii bn iv eu so gt A kn h2 h3 rv
     .obtain rv|rv:=rv
      .exact _c36 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh,0,0,0,0,0,gh] 6 ii bn eu so re gt A kn lg h0 h3 rv
      .obtain h5|h5:=lt_or_ge i 1
       .obtain h6|h6:=lt_or_ge v 1
        .exact _c36 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,0,0,0,0,0,0,gh] 7 ii bn eu so gt A kn lg h3 rv h6
        .obtain h7|h7:=lt_or_ge rh 1
         .exact _c34 [r,0,e,0,0,0,0,0,0,0,0,0,0,0,0,rh] 15 eu re rv h7
         .exact _c36 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh,0,0,0,0,0,gh] 8 ii bn eu so re gt A ve kn lg h3 h7
       .exact _c36 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,0,0,0,0,0,0,gh] 9 bn iv eu so gt A kn lg h3 rv h5
 .have va:v=0\/a=1:=by clear * - va vn iv ii; omega
  obtain t4|t4:=t4
  .exact _c36 _E 10 ii bn eu so an A gp wm wv wp t4
  .obtain h1|h1:=lt_or_ge rh 5
   .exact _c36 [r,w,e,0,i,v,g,0,0,0,0,0,a,0,0,rh] 11 vn iv eu an re gp wm wv h1
   .obtain h2|h2:=lt_or_ge i 1
    .obtain h3|h3:=lt_or_ge e 1
     .exact _c36 _E 12 ii bn vn so an dlo A gp wm wv h3
     .obtain h4|h4:=lt_or_ge th 11
      .obtain h5|h5:=lt_or_ge rh 6
       .exact _c36 [r,w,e,k,i,v,g,0,0,0,0,0,a,b,0,rh,0,0,th] 13 bn vn eu so an re t2 gp wm h2 h4 h5
       .obtain va|va:=va
        .obtain h7|h7:=lt_or_ge th 10
         .exact _c36 [r,w,e,k,i,v,g,0,0,0,0,0,a,b,D,rh,0,0,th] 14 ii bn eu so an dlo re t2 A wm h5 va h7
         .obtain h8|h8:=lt_or_ge zh 5
          .exact _c36 [r,w,0,k,0,0,0,0,0,0,0,0,0,0,0,0,0,0,th,0,0,0,0,0,0,0,0,0,0,0,0,zh] 15 t2 t4 h7 h8
          .exact _c36 [r,w,0,k,0,0,0,0,0,0,0,0,0,0,0,0,0,0,th,0,0,0,0,0,0,0,0,0,0,0,0,zh] 16 t2 t4 h4 h8
        .exact _c36 [r,w,e,k,i,v,g,0,0,0,0,0,a,b,D,rh,0,0,th] 17 ii bn iv eu so dlo re t2 A wm h4 h5 va
      .obtain va|va:=va
       .obtain h6|h6:=lt_or_ge gh 2
        .obtain h7|h7:=lt_or_ge D 0
         .obtain h8|h8:=lt_or_ge k 12
          .exact _c36 [r,w,e,k,i,0,g,0,0,0,0,0,0,0,0,rh,0,0,th,0,0,gh] 18 re gt t2 wp h1 h2 h3 h4 h6 h8
          .exact _c36 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh,0,0,0,0,0,gh] 19 ii bn eu dlo re gt A wp h1 va h6 h8
         .exact _c36 [r,w,e,k,i,v,g,0,0,0,0,0,a,b,D,0,0,0,th] 20 ii bn eu so an t2 A wm wv wp h4 h7
        .exact _c36 [r,w,e,k,i,v,g,0,0,0,0,0,a,b,D,0,0,0,0,0,0,gh] 21 ii bn eu so an dlo gt A wm wv wp h6
       .obtain h6|h6:=lt_or_ge v 1
        .obtain h7|h7:=lt_or_ge rh 6
         .exact _c36 [r,w,e,0,i,0,g,0,0,0,0,0,a,0,0,rh] 22 eu re gp wm wp h2 va h7
         .obtain h8|h8:=lt_or_ge th 13
          .exact _c36 [r,w,e,k,i,v,g,0,0,0,0,0,a,b,D,rh,0,0,th] 23 ii bn eu so dlo re t2 A wm va h6 h7 h8
          .exact _c36 [r,w,e,k,i,v,g,0,0,0,0,0,a,b,D,0,0,0,th] 24 ii bn eu so dlo t2 A wm wp va h6 h8
        .obtain h7|h7:=lt_or_ge rh 6
         .exact _c36 [r,w,e,0,i,v,g,0,0,0,0,0,a,0,0,rh] 25 eu re gp wm wv h2 va h6 h7
         .obtain h8|h8:=lt_or_ge gh 2
          .exact _c36 [r,w,e,k,i,v,g,0,0,0,0,0,a,b,D,rh,0,0,th,0,0,gh] 26 ii bn eu dlo re gt t2 A ve wm h4 va h7 h8
          .exact _c36 [r,w,e,k,i,v,g,0,0,0,0,0,a,b,D,0,0,0,0,0,0,gh] 27 ii bn eu so dlo gt A wm wv va h6 h8
    .obtain h3|h3:=lt_or_ge th 10
     .exact _c36 [r,w,e,k,i,v,g,0,0,0,0,0,a,b,D,0,0,0,th] 28 bn iv eu so an dlo t2 A gp wm h2 h3
     .obtain h4|h4:=lt_or_ge e 1
      .exact _c36 _E 29 bn vn so an dlo A gp wm wv h2 h4
      .obtain h5|h5:=lt_or_ge zh 5
       .exact _c36 [r,w,0,k,0,0,0,0,0,0,0,0,0,0,0,0,0,0,th,0,0,0,0,0,0,0,0,0,0,0,0,zh] 15 t2 t4 h3 h5
       .obtain h6|h6:=lt_or_ge gh 2
        .exact _c36 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh,0,0,0,0,0,gh,0,0,0,0,0,0,0,0,0,zh] 30 bn eu so dlo re gt A wv t4 h1 h2 h5 h6
        .exact _c36 [r,w,e,k,i,v,g,0,0,0,0,0,a,b,D,0,0,0,0,0,0,gh] 31 bn eu so an dlo gt A wm wv wp h2 h6
def T75L664 : ueU := ⟨4245,6441,-3179,-130,-6426,10005,2,6429,0⟩
theorem T75gL664 {j l:ℕ} (lj:l+3 <= j) (hl:l=1) : T75L664.Good75 1094 j l := by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor bonus
 let _E:List Int:=[r,w,e,k,i,v,g,2 ^ l * D,2 ^ l,(r - e) / 2,cash,0,a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,g / 16,0,0,0,0,(g - (2 ^ l * D)) / 2,(k - r + w - 2) / 4,(k - r + w) / 2]
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:2∣(2:ℤ)^l:=show (2:ℤ)^1∣2^l from pow_dvd_pow _ (by omega)
 have hh75:2∣(2:ℤ)^l:=dvd_trans (by decide : (2:ℤ)∣2) pd
 have gd:16∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g -> 8*(2:ℤ)^l <= g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0) := (ng hn).1
 have lh:(2:ℤ)^l=2:=by rw[hl];decide
 have parity (hn:(2:ℤ)^l*D<0) := (ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [ueU.value,T75L664,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false, if_false]
  have O:0 <= i:=ii
  have B:0 <= v:=vn
  have s:i+v <= 1:=iv
  have U:e <= 1:=eu
  have P:0 <= r:=rn
  have V:0 <= k+i:=_elKI ki
  have K:0 <= cash:=pos
  have Q:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=lo
  have L:2 <= ((2:ℤ)^l) /\ ((2:ℤ)^l) <= 2:=_elEq lh
  have S:r-e <= 2*((r-e)/2) /\ 2*((r-e)/2) <= r-e:=_elMod2 er
  have F:k-r+w <= -((2:ℤ)^l) \/ ((2:ℤ)^l) <= k-r+w \/ k-r+w <= 0 /\ 0 <= k-r+w:=_elStp stp
  have G:g <= 0 /\ 0 <= g:=_elEq' g0
  have N:w <= r+i:=wi
  have T:0 <= w \/ -w <= k:=_elZero zero
  have f:v <= 0 \/ 2 <= r /\ w <= 0:=_elZ3a ii iv vn z3
  have E:i+v <= 0 \/ e <= 0:=_elND ii iv vn en eu nd
  have M:r <= 0 \/ 2 <= r \/ w <= 0 \/ 2 <= w \/ k <= 1:=_elSH sh
  have C:r-k-w <= ((2:ℤ)^l*D) \/ k-r+w <= ((2:ℤ)^l*D):=_elZL zl
  have A:k <= 1 \/ 1 <= r \/ w <= -1 \/ 1 <= w \/ 1 <= i \/ 1 <= v \/ 4 <= cash:=by clear * - bonus rn g0 ii iv vn eu en;omega
  have W:0 <= ((2:ℤ)^l*D) \/ k-r+w-2 <= 2*2*((k-r+w-2)/4) /\ 2*2*((k-r+w-2)/4) <= k-r+w-2:=_elPar parity lh
  by_contra! hn
  have H:1+(4245)*k+(6441)*r+(-3179)*e+(-130)*w+(-6426)*g+(10005)*i+(2)*v+(6429)*((2:ℤ)^l*D)+(1094)*cash <= 0:=by clear * - hn g0;omega
  obtain T|T:=T
  .obtain W|W:=W
   .obtain E|E:=E
    .obtain c|c:=lt_or_ge ((r-e)/2) 0
     .exact _c0 _E 0 c S.1 U P
     .exact _c37 _E 0 H c O B S.2 G.1 N W P V K
    .exact _c37 _E 1 H O B G.1 N E W P V K
   .obtain E|E:=E
    .obtain C|C:=C
     .obtain m|m:=lt_or_ge ((r-e)/2) 0
      .exact _c0 _E 0 m S.1 U P
      .obtain F|F|F:=F
       .exact _c37 _E 2 H B L.1 F G.1 T E C U V K
       .obtain A|A|A|A|A|A|A:=A
        .exact _c37 _E 3 B L.1 F N E A
        .obtain M|M|M|M|M:=M
         .exact _c31 _E 28 M A
         .exact _c37 _E 4 H O B Q L.2 G.1 N M C U K
         .exact _c37 _E 5 H O B Q L.2 G.1 M C A U K
         .exact _c37 _E 6 H B Q L.2 G.1 N E M C U K
         .exact _c37 _E 3 B L.1 F N E M
        .exact _c32 _E 1 T A
        .obtain M|M|M|M|M:=M
         .exact _c32 _E 2 B N E M A
         .exact _c37 _E 4 H O B Q L.2 G.1 N M C U K
         .exact _c32 _E 3 M A
         .exact _c37 _E 6 H B Q L.2 G.1 N E M C U K
         .exact _c37 _E 3 B L.1 F N E M
        .exact _c32 _E 4 B E A
        .exact _c32 _E 5 O E A
        .exact _c37 _E 7 H m O B Q L.2 S.2 G.1 N T C A
       .exact _c37 _E 8 H m O B S.2 F.1 G.1 N T C K
     .obtain m|m:=lt_or_ge ((r-e)/2) 0
      .exact _c0 _E 0 m S.1 U P
      .obtain F|F|F:=F
       .obtain o|o:=lt_or_ge ((r-e)/2) 1
        .exact _c37 _E 9 o B L.1 S.1 F T E U V
        .exact _c37 _E 10 H o O B Q L.2 S.2 G.1 T C V K
       .exact _c37 _E 11 H m O B L.1 S.2 F G.1 N C P K
       .exact _c37 _E 12 H m O B S.2 F.2 G.1 T C V K
    .obtain C|C:=C
     .obtain F|F|F:=F
      .exact _c37 _E 13 H B L.1 F G.1 T E C P V K
      .obtain A|A|A|A|A|A|A:=A
       .exact _c37 _E 14 H B L.1 F G.1 N E C A P K
       .exact _c37 _E 15 H O B Q L.2 G.1 N E C A K
       .exact _c32 _E 1 T A
       .exact _c37 _E 16 H B Q L.2 G.1 N E C A P K
       .exact _c37 _E 17 H B Q L.2 G.1 N E C A P K
       .obtain f|f:=f
        .exact _c32 _E 20 f A
        .exact _c37 _E 18 H O Q L.2 G.1 f.1 f.2 E C A K
       .exact _c37 _E 19 H O B Q L.2 G.1 N E C A P
      .exact _c37 _E 20 H O B F.1 G.1 N E C P K
     .obtain F|F|F:=F
      .obtain q|q:=lt_or_ge ((r-e)/2) 1
       .exact _c37 _E 21 q B L.1 S.1 F s T E V
       .exact _c37 _E 22 H q B Q L.2 S.2 G.1 T E C V K
      .exact _c37 _E 23 H O B L.1 F G.1 N E C P K
      .exact _c37 _E 24 H B F.2 G.1 T E C P V K
  .obtain C|C:=C
   .obtain E|E:=E
    .obtain c|c:=lt_or_ge ((r-e)/2) 0
     .exact _c0 _E 0 c S.1 U P
     .obtain W|W:=W
      .exact _c37 _E 25 H c O B S.2 G.1 N C W P K
      .obtain F|F|F:=F
       .exact _c37 _E 26 H O B L.1 F G.1 T C U V K
       .obtain A|A|A|A|A|A|A:=A
        .exact _c37 _E 3 B L.1 F N E A
        .obtain M|M|M|M|M:=M
         .exact _c31 _E 28 M A
         .exact _c37 _E 4 H O B Q L.2 G.1 N M C U K
         .exact _c37 _E 5 H O B Q L.2 G.1 M C A U K
         .exact _c37 _E 6 H B Q L.2 G.1 N E M C U K
         .exact _c37 _E 3 B L.1 F N E M
        .exact _c37 _E 27 H c O B Q L.2 S.2 G.1 C A P K
        .obtain M|M|M|M|M:=M
         .exact _c32 _E 2 B N E M A
         .exact _c37 _E 4 H O B Q L.2 G.1 N M C U K
         .exact _c32 _E 3 M A
         .exact _c37 _E 6 H B Q L.2 G.1 N E M C U K
         .exact _c37 _E 3 B L.1 F N E M
        .exact _c32 _E 4 B E A
        .exact _c32 _E 5 O E A
        .exact _c37 _E 28 H c O B Q L.2 S.2 G.1 N C A P
       .exact _c37 _E 29 H c O B S.2 F.1 G.1 N C P K
    .obtain W|W:=W
     .exact _c37 _E 1 H O B G.1 N E W P V K
     .obtain F|F|F:=F
      .exact _c37 _E 30 H O B L.1 F G.1 T E C V K
      .obtain A|A|A|A|A|A|A:=A
       .exact _c37 _E 14 H B L.1 F G.1 N E C A P K
       .exact _c37 _E 15 H O B Q L.2 G.1 N E C A K
       .exact _c37 _E 31 H O B Q L.2 G.1 E C A P K
       .exact _c37 _E 16 H B Q L.2 G.1 N E C A P K
       .exact _c37 _E 17 H B Q L.2 G.1 N E C A P K
       .obtain f|f:=f
        .exact _c32 _E 20 f A
        .exact _c37 _E 18 H O Q L.2 G.1 f.1 f.2 E C A K
       .exact _c37 _E 19 H O B Q L.2 G.1 N E C A P
      .exact _c37 _E 20 H O B F.1 G.1 N E C P K
   .obtain E|E:=E
    .obtain c|c:=lt_or_ge ((r-e)/2) 0
     .exact _c0 _E 0 c S.1 U P
     .obtain W|W:=W
      .exact _c38 _E 0 H c O B S.2 G.1 T C W V K
      .obtain F|F|F:=F
       .obtain o|o:=lt_or_ge ((r-e)/2) 1
        .exact _c38 _E 1 o L.1 S.1 F T U
        .exact _c38 _E 2 H o O B Q L.2 S.2 G.1 T C V K
       .exact _c37 _E 11 H c O B L.1 S.2 F G.1 N C P K
       .exact _c38 _E 3 H c O B S.2 F.2 G.1 T C V K
    .exact _c38 _E 4 H O B G.1 N T E C V K
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .have B:0 <= i:=ii
  have C:0 <= v:=vn
  have E:e <= 1:=eu
  have N:0 <= k+i:=_elKI ki
  have F:4*v-3*i <= 2*k-w:=_elSO so bn
  have G:0 <= cash:=pos
  have H:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=lo
  have K:2 <= ((2:ℤ)^l) /\ ((2:ℤ)^l) <= 2:=_elEq lh
  have L:8*((2:ℤ)^l) <= g:=upp
  have O:g <= r:=gr
  have A:5*g <= 4*r \/ 2*g <= w+r:=fd
  by_contra! hn
  have M:1+(4245)*k+(6441)*r+(-3179)*e+(-130)*w+(-6426)*g+(10005)*i+(2)*v+(6429)*((2:ℤ)^l*D)+(1094)*cash <= 0:=by clear * - hn;omega
  obtain A|A:=A
  .exact _c38 _E 5 M B C H K.1 L A E N F G
  .exact _c38 _E 6 M B C H K.1 L O A E F G
 .have V:0 <= i:=ii
  have B:0 <= v:=vn
  have W:i+v <= 1:=iv
  have G:e <= 1:=eu
  have c:0 <= r:=rn
  have f:0 <= k+i:=_elKI ki
  have C:4*v-3*i <= 2*k-w:=_elSO so bn
  have H:0 <= cash:=pos
  have K:2 <= ((2:ℤ)^l) /\ ((2:ℤ)^l) <= 2:=_elEq lh
  have L:r-e <= 2*((r-e)/2) /\ 2*((r-e)/2) <= r-e:=_elMod2 er
  have M:8*((2:ℤ)^l) <= g:=upp
  have N:k <= r-w /\ r-w <= k:=_elEq' kn
  have A:g-((2:ℤ)^l*D) <= r+i:=lg
  have O:g-((2:ℤ)^l*D) <= 2*((g-(2:ℤ)^l*D)/2) /\ 2*((g-(2:ℤ)^l*D)/2) <= g-((2:ℤ)^l*D):=by clear * - ds gd ii iv vn eu en;omega
  by_contra! hn
  have P:1+(4245)*k+(6441)*r+(-3179)*e+(-130)*w+(-6426)*g+(10005)*i+(2)*v+(6429)*((2:ℤ)^l*D)+(1094)*cash <= 0:=by clear * - hn;omega
  obtain Q|Q:=lt_or_ge ((r-e)/2) 0
  .exact _c0 _E 0 Q L.1 G c
  .obtain E|E:=lt_or_ge ((g-(2:ℤ)^l*D)/2) 1
   .exact _c38 _E 7 P Q E V B K.1 L.2 M A O.1 f C H
   .obtain S|S:=lt_or_ge k 0
    .exact _c38 _E 8 E S B W N.2 A O.2 C
    .obtain F|F:=lt_or_ge i 1
     .obtain U|U:=lt_or_ge e 1
      .exact _c38 _E 9 P E F U B K.1 M N.2 A O.2 C H
      .obtain T|T:=lt_or_ge ((r-e)/2) 1
       .exact _c38 _E 10 E F T L.1 A O.2 G
       .exact _c38 _E 11 P F T B K.1 L.2 M N.2 A G C H
     .exact _c38 _E 12 P S F B K.1 M N.1 A G C H
 .have U:0 <= i:=ii
  have E:0 <= v:=vn
  have s:i+v <= 1:=iv
  have x:0 <= e:=en
  have K:e <= 1:=eu
  have M:4*v-3*i <= 2*k-w:=_elSO so bn
  have N:0 <= cash:=pos
  have F:0 <= a:=an
  have S:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=lo
  have G:2 <= ((2:ℤ)^l) /\ ((2:ℤ)^l) <= 2:=_elEq lh
  have L:r-e <= 2*((r-e)/2) /\ 2*((r-e)/2) <= r-e:=_elMod2 er
  have f:k-r+w <= 2*((k-r+w)/2) /\ 2*((k-r+w)/2) <= k-r+w:=by clear * - td ii iv vn eu en;omega
  have O:g <= 8*2*(g/16) /\ 8*2*(g/16) <= g:=by clear * - gd ii iv vn eu en;omega
  have W:8*((2:ℤ)^l) <= g:=upp
  have H:w <= 2*g+a-r /\ 2*g+a-r <= w:=_elEq' wm
  have q:w <= 2*r+i-4*v:=wv
  have V:5*w <= 4*g+4*r-2*e+5*i+2:=wp
  have P:0 <= ((2:ℤ)^l*D) \/ k-r+w-2 <= 2*2*((k-r+w-2)/4) /\ 2*2*((k-r+w-2)/4) <= k-r+w-2:=_elPar parity lh
  by_contra! hn
  have Q:1+(4245)*k+(6441)*r+(-3179)*e+(-130)*w+(-6426)*g+(10005)*i+(2)*v+(6429)*((2:ℤ)^l*D)+(1094)*cash <= 0:=by clear * - hn;omega
  obtain P|P:=P
  .exact _c38 _E 13 Q U E F G.1 W H.2 V P K M N
  .obtain c|c:=lt_or_ge ((k-r+w)/2) 11
   .obtain A|A:=lt_or_ge ((k-r+w-2)/4) 5
    .obtain B|B:=lt_or_ge e 1
     .exact _c38 _E 14 Q A B U E F S G.1 W H.2 P.1 M N
     .obtain C|C:=lt_or_ge ((r-e)/2) 6
      .exact _c38 _E 15 A C E F G.1 L.1 W s H.2 P.1 K M
      .exact _c38 _E 16 Q A C U E F S G.2 L.2 H.2 P.1 K M N
    .exact _c38 _E 17 c A f.1 P.2
   .obtain A|A:=lt_or_ge i 1
    .obtain B|B:=lt_or_ge ((r-e)/2) 6
     .obtain C|C:=lt_or_ge e 1
      .exact _c38 _E 18 A B C E F G.1 L.1 W H.2 q
      .obtain m|m:=lt_or_ge ((r-e)/2) 5
       .exact _c38 _E 19 A m F G.1 L.1 W H.2 V K
       .obtain o|o:=lt_or_ge k 12
        .obtain T|T:=lt_or_ge (g/16) 2
         .exact _c38 _E 20 c A C m o T L.2 f.2 O.1 V
         .exact _c38 _E 21 A B o T E F L.1 O.2 H.2 K M
        .obtain T|T:=lt_or_ge (g/16) 2
         .exact _c38 _E 22 Q C m o T U E S G.2 L.2 O.1 V N
         .exact _c38 _E 23 A B T F L.1 O.2 H.2 V K
     .obtain C|C:=lt_or_ge (g/16) 2
      .exact _c38 _E 24 Q c B C U E S G.2 L.2 f.2 O.1 x M N
      .exact _c38 _E 25 Q C U E F S G.2 O.2 H.2 V K M N
    .obtain B|B:=lt_or_ge (g/16) 2
     .exact _c38 _E 26 Q c A B E F S G.2 f.2 O.1 H.2 q K N
     .exact _c38 _E 27 Q A B E F S G.2 O.2 H.2 q K M N
set_option maxHeartbeats 14000000
def T75Q76 : ueU := ⟨21,104,-99,20,-99,102,-99,100,100⟩
theorem T75gQ76 {j l:ℕ} (lj:l+3 <= j) (hl:l=7) : T75Q76.Good75 11 j l := by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor _bonus
 let _E:List Int:=[r,w,e,k,i,v,g,2 ^ l * D,2 ^ l,(r - e) / 2,cash,0,a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(k - r + w) / 128,g / 1024]
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:128∣(2:ℤ)^l:=show (2:ℤ)^7∣2^l from pow_dvd_pow _ (by omega)
 have hh75:2∣(2:ℤ)^l:=dvd_trans (by decide : (2:ℤ)∣128) pd
 have gd:1024∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g -> 8*(2:ℤ)^l <= g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0) := (ng hn).1
 have lh:(2:ℤ)^l=128:=by rw[hl];decide
 have parity (hn:(2:ℤ)^l*D<0) := (ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [ueU.value,T75Q76,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false, if_false]
  have N:0 <= i:=ii
  have m:0 <= v:=vn
  have Q:i+v <= 1:=iv
  have S:e <= 1:=eu
  have K:0 <= r:=rn
  have f:0 <= k+i:=_elKI ki
  have L:4*v-3*i <= 2*k-w:=_elSO so bn
  have V:8*k-4*w-34-31*i <= cash:=floor
  have F:0 <= cash:=pos
  have O:128 <= ((2:ℤ)^l) /\ ((2:ℤ)^l) <= 128:=_elEq lh
  have T:r-e <= 2*((r-e)/2) /\ 2*((r-e)/2) <= r-e:=_elMod2 er
  have A:k-r+w <= -((2:ℤ)^l) \/ ((2:ℤ)^l) <= k-r+w \/ k-r+w <= 0 /\ 0 <= k-r+w:=_elStp stp
  have C:g <= 0 /\ 0 <= g:=_elEq' g0
  have W:w <= r+i:=wi
  have H:0 <= w \/ -w <= k:=_elZero zero
  have M:v <= 0 \/ 2 <= r /\ w <= 0:=_elZ3a ii iv vn z3
  have B:i+v <= 0 \/ e <= 0:=_elND ii iv vn en eu nd
  have G:r-k-w <= ((2:ℤ)^l*D) \/ k-r+w <= ((2:ℤ)^l*D):=_elZL zl
  have U:0 <= ((2:ℤ)^l*D) \/ k-r+w-128 <= 2*128*((k-r+w-128)/256) /\ 2*128*((k-r+w-128)/256) <= k-r+w-128:=_elPar parity lh
  by_contra! hn
  have E:1+(21)*k+(104)*r+(-99)*e+(20)*w+(-99)*g+(102)*i+(-99)*v+(100)*((2:ℤ)^l*D)+(100)*0+(11)*cash <= 0:=by clear * - hn g0;omega
  obtain U|U:=U
  .obtain H|H:=H
   .obtain B|B:=B
    .obtain P|P:=lt_or_ge ((r-e)/2) 0
     .exact _c0 _E 0 P T.1 S K
     .exact _c38 _E 28 E P N T.2 C.1 W H B U L F
    .obtain A|A|A:=A
     .exact _c38 _E 29 E O.1 A C.1 Q H B U f L F
     .exact _c38 _E 30 E O.1 A C.1 Q W B U K V F
     .exact _c38 _E 31 E N A.1 C.1 H B U K L F
   .obtain B|B:=B
    .obtain P|P:=lt_or_ge ((r-e)/2) 0
     .exact _c0 _E 0 P T.1 S K
     .exact _c39 _E 0 E P N T.2 C.1 H B U K L F
    .obtain M|M:=M
     .exact _c39 _E 1 E N C.1 H M B U K L F
     .exact _c39 _E 2 E N C.1 Q H M.1 B U L F
  .obtain G|G:=G
   .obtain B|B:=B
    .obtain P|P:=lt_or_ge ((r-e)/2) 0
     .exact _c0 _E 0 P T.1 S K
     .obtain A|A|A:=A
      .exact _c39 _E 3 E O.1 A C.1 B G S K f V F
      .exact _c39 _E 4 E P m O.1 T.2 A C.1 W B G S V
      .exact _c39 _E 5 E P N T.2 A.1 C.1 B G K L F
    .obtain A|A|A:=A
     .exact _c39 _E 6 E O.1 A C.1 Q B G K f V F
     .exact _c39 _E 7 E m O.1 A C.1 Q W B G K V
     .obtain M|M:=M
      .exact _c39 _E 8 E N A.1 C.1 W M B G K F
      .exact _c39 _E 9 E N A.1 C.1 Q M.1 M.2 B G F
   .obtain H|H:=H
    .obtain B|B:=B
     .obtain c|c:=lt_or_ge ((r-e)/2) 0
      .exact _c0 _E 0 c T.1 S K
      .obtain A|A|A:=A
       .exact _c39 _E 10 E O.1 A C.1 H B G S f L F
       .exact _c39 _E 11 E O.1 A C.1 W B G S K V F
       .exact _c39 _E 12 E c N T.2 A.2 C.1 H B G L F
     .obtain A|A|A:=A
      .exact _c39 _E 13 E O.1 A C.1 Q H B G f L F
      .exact _c39 _E 14 E O.1 A C.1 Q W B G K V F
      .exact _c39 _E 15 E A.2 C.1 H B G K f L F
    .obtain B|B:=B
     .obtain c|c:=lt_or_ge ((r-e)/2) 0
      .exact _c0 _E 0 c T.1 S K
      .obtain A|A|A:=A
       .exact _c39 _E 16 E N O.1 A C.1 H B G S L F
       .exact _c39 _E 11 E O.1 A C.1 W B G S K V F
       .exact _c39 _E 17 E c N T.2 A.2 C.1 H B G L F
     .obtain M|M:=M
      .exact _c39 _E 18 E N C.1 H M B G K L F
      .obtain A|A|A:=A
       .exact _c39 _E 19 E N O.1 A C.1 Q H B G L F
       .exact _c39 _E 20 E O.1 A C.1 Q M.1 M.2 B G V F
       .exact _c39 _E 21 E N A.2 C.1 Q M.1 M.2 B G F
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .have S:0 <= i:=ii
  have L:0 <= v:=vn
  have B:i+v <= 1:=iv
  have M:0 <= e:=en
  have N:0 <= k+i:=_elKI ki
  have O:4*v-3*i <= 2*k-w:=_elSO so bn
  have C:8*k-4*w-34-31*i <= cash:=floor
  have E:0 <= cash:=pos
  have F:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=lo
  have G:128 <= ((2:ℤ)^l) /\ ((2:ℤ)^l) <= 128:=_elEq lh
  have H:8*((2:ℤ)^l) <= g:=upp
  have P:v <= e:=_elVE ii iv vn en ve
  have Q:g <= r:=gr
  have A:5*g <= 4*r \/ 2*g <= w+r:=fd
  by_contra! hn
  have K:1+(21)*k+(104)*r+(-99)*e+(20)*w+(-99)*g+(102)*i+(-99)*v+(100)*((2:ℤ)^l*D)+(100)*e+(11)*cash <= 0:=by clear * - hn;omega
  obtain A|A:=A
  .exact _c39 _E 22 K L F G.1 H B A M N C E
  .exact _c39 _E 23 K F G.1 H B P Q A O C E
 .have O:0 <= i:=ii
  have A:i+v <= 1:=iv
  have B:0 <= r:=rn
  have C:4*v-3*i <= 2*k-w:=_elSO so bn
  have E:8*k-4*w-34-31*i <= cash:=floor
  have F:0 <= cash:=pos
  have G:128 <= ((2:ℤ)^l) /\ ((2:ℤ)^l) <= 128:=_elEq lh
  have H:8*((2:ℤ)^l) <= g:=upp
  have K:v <= e:=_elVE ii iv vn en ve
  have L:k <= r-w /\ r-w <= k:=_elEq' kn
  have M:g-((2:ℤ)^l*D) <= r+i:=lg
  by_contra! hn
  have N:1+(21)*k+(104)*r+(-99)*e+(20)*w+(-99)*g+(102)*i+(-99)*v+(100)*((2:ℤ)^l*D)+(100)*e+(11)*cash <= 0:=by clear * - hn;omega
  exact _c39 _E 24 N G.1 H A K L.2 M B C E F
 .have E:0 <= i:=ii
  have S:0 <= v:=vn
  have W:i+v <= 1:=iv
  have F:0 <= e:=en
  have G:4*v-3*i <= 2*k-w:=_elSO so bn
  have c:8*k-4*w-34-31*i <= cash:=floor
  have H:0 <= cash:=pos
  have K:0 <= a:=an
  have L:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=lo
  have A:128 <= ((2:ℤ)^l) /\ ((2:ℤ)^l) <= 128:=_elEq lh
  have T:k-r+w <= 128*((k-r+w)/128) /\ 128*((k-r+w)/128) <= k-r+w:=by clear * - td ii iv vn eu en;omega
  have U:g <= 8*128*(g/1024) /\ 8*128*(g/1024) <= g:=by clear * - gd ii iv vn eu en;omega
  have V:8*((2:ℤ)^l) <= g:=upp
  have f:v <= e:=_elVE ii iv vn en ve
  have M:w <= 2*g+a-r /\ 2*g+a-r <= w:=_elEq' wm
  have N:w <= 2*r+i-4*v:=wv
  have O:5*w <= 4*g+4*r-2*e+5*i+2:=wp
  have B:0 <= ((2:ℤ)^l*D) \/ k-r+w-128 <= 2*128*((k-r+w-128)/256) /\ 2*128*((k-r+w-128)/256) <= k-r+w-128:=_elPar parity lh
  by_contra! hn
  have C:1+(21)*k+(104)*r+(-99)*e+(20)*w+(-99)*g+(102)*i+(-99)*v+(100)*((2:ℤ)^l*D)+(100)*e+(11)*cash <= 0:=by clear * - hn;omega
  obtain B|B:=B
  .exact _c39 _E 25 C E K A.1 V f M.2 N O B G H
  .obtain P|P:=lt_or_ge ((k-r+w)/128) 11
   .exact _c39 _E 26 C P E S K L A.1 T.1 V M.2 F G H
   .obtain Q|Q:=lt_or_ge (g/1024) 2
    .exact _c39 _E 27 C P Q S L A.2 T.2 U.1 W N O F c
    .exact _c39 _E 28 C Q E K L A.2 U.2 M.2 N O F G H
def T75R76 : ueU := ⟨762,3469,-4224,761,-3464,10002,-3459,3464,0⟩
theorem T75gR76 {j l:ℕ} (lj:l+3 <= j) (hl:4 <= l) : T75R76.Good75 652 j l := by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor _bonus
 let _E:List Int:=[r,w,e,k,i,v,g,2 ^ l * D,2 ^ l,(r - e) / 2,cash,(g - (2 ^ l * D)) / 16,a,0,0,0,0,0,0,0,0,0,0,0,0,0,(r - (2 ^ l) - e) / 2,0,g / 128]
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:16∣(2:ℤ)^l:=show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)
 have hh75:2∣(2:ℤ)^l:=dvd_trans (by decide : (2:ℤ)∣16) pd
 have gd:128∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g -> 8*(2:ℤ)^l <= g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0) := (ng hn).1
 have lh:(16:ℤ) <= 2^l:=show (2:ℤ)^4 <= 2^l from pow_le_pow_right₀ (by decide) hl
 have parity (hn:(2:ℤ)^l*D<0) := (ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [ueU.value,T75R76,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false, if_false]
  have K:0 <= i:=ii
  have o:0 <= v:=vn
  have y:i+v <= 1:=iv
  have N:e <= 1:=eu
  have S:0 <= r:=rn
  have s:0 <= k+i:=_elKI ki
  have L:4*v-3*i <= 2*k-w:=_elSO so bn
  have V:8*k-4*w-34-31*i <= cash:=floor
  have G:0 <= cash:=pos
  have xb:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=lo
  have M:16 <= ((2:ℤ)^l):=lh
  have P:r-e <= 2*((r-e)/2) /\ 2*((r-e)/2) <= r-e:=_elMod2 er
  have A:k-r+w <= -((2:ℤ)^l) \/ ((2:ℤ)^l) <= k-r+w \/ k-r+w <= 0 /\ 0 <= k-r+w:=_elStp stp
  have O:0 <= ((2:ℤ)^l*D) \/ k-r+w <= -3*((2:ℤ)^l) \/ 3*((2:ℤ)^l) <= k-r+w \/ k-r+w <= ((2:ℤ)^l) /\ ((2:ℤ)^l) <= k-r+w \/ k-r+w <= -((2:ℤ)^l) /\ -((2:ℤ)^l) <= k-r+w:=_elMov mov
  have F:g <= 0 /\ 0 <= g:=_elEq' g0
  have q:w <= r+i:=wi
  have H:0 <= w \/ -w <= k:=_elZero zero
  have T:v <= 0 \/ 2 <= r /\ w <= 0:=_elZ3a ii iv vn z3
  have x:v <= 0 \/ 0 <= w \/ 1-w <= k:=_elZ3b ii iv vn z3
  have B:i+v <= 0 \/ e <= 0:=_elND ii iv vn en eu nd
  have E:r-k-w <= ((2:ℤ)^l*D) \/ k-r+w <= ((2:ℤ)^l*D):=_elZL zl
  have xc:g-((2:ℤ)^l*D) <= 16*((g-(2:ℤ)^l*D)/16) /\ 16*((g-(2:ℤ)^l*D)/16) <= g-((2:ℤ)^l*D):=by clear * - ds gd ii iv vn eu en;omega
  have xa:r-((2:ℤ)^l)-e <= 2*((r-(2:ℤ)^l-e)/2) /\ 2*((r-(2:ℤ)^l-e)/2) <= r-((2:ℤ)^l)-e:=by clear * - er hh75 ii iv vn eu en;omega
  by_contra! hn
  have C:1+(762)*k+(3469)*r+(-4224)*e+(761)*w+(-3464)*g+(10002)*i+(-3459)*v+(3464)*((2:ℤ)^l*D)+(652)*cash <= 0:=by clear * - hn g0;omega
  obtain H|H:=H
  .obtain E|E:=E
   .obtain B|B:=B
    .obtain Q|Q:=lt_or_ge ((r-e)/2) 0
     .exact _c0 _E 0 Q P.1 N S
     .obtain A|A|A:=A
      .exact _c39 _E 29 C K M A F.1 H E N s L G
      .exact _c39 _E 30 C Q o M P.2 A F.1 q B E N V
      .exact _c39 _E 31 C Q K P.2 A.1 F.1 H B E L G
    .obtain A|A|A:=A
     .exact _c40 _E 0 C K M A F.1 H B E s L G
     .exact _c40 _E 1 C o M A F.1 y q B E S V
     .exact _c40 _E 2 C K A.1 F.1 H B E S L G
   .obtain B|B:=B
    .obtain Q|Q:=lt_or_ge ((r-e)/2) 0
     .exact _c0 _E 0 Q P.1 N S
     .obtain A|A|A:=A
      .obtain W|W:=lt_or_ge ((r-e)/2) 8
       .exact _c7 _E 27 W o M P.1 A H B N s
       .obtain U|U:=lt_or_ge e 1
        .exact _c40 _E 3 C U K M A F.1 H E s L G
        .obtain O|O|O|O|O:=O
         .exact _c40 _E 4 C W K M P.2 A O F.1 H N L G
         .exact _c40 _E 5 C K xb M O F.1 H N s L G
         .exact _c7 _E 31 M A O
         .exact _c8 _E 0 M A O.2
         .obtain f|f:=lt_or_ge k 1
          .obtain m|m:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 1
           .exact _c40 _E 6 C W f m K P.2 H xc.1 N L G
           .obtain c|c:=lt_or_ge ((r-(2:ℤ)^l-e)/2) 0
            .exact _c8 _E 2 c o A H B xa.1 N s
            .exact _c8 _E 3 c U f o O.2 B xa.2 L
          .exact _c40 _E 7 C W f K P.2 F.1 H B E N G
      .exact _c40 _E 8 C M A F.1 q B E N S V G
      .exact _c40 _E 9 C Q K P.2 A.2 F.1 H B E L G
    .exact _c40 _E 10 C K F.1 H B E S s L G
  .obtain E|E:=E
   .obtain B|B:=B
    .obtain Q|Q:=lt_or_ge ((r-e)/2) 0
     .exact _c0 _E 0 Q P.1 N S
     .obtain A|A|A:=A
      .exact _c40 _E 11 C K M A F.1 H E N L V G
      .exact _c39 _E 30 C Q o M P.2 A F.1 q B E N V
      .exact _c40 _E 12 C Q K P.2 A.1 F.1 B E S L G
    .obtain A|A|A:=A
     .exact _c40 _E 13 C K M A F.1 H B E L V G
     .exact _c40 _E 1 C o M A F.1 y q B E S V
     .obtain T|T:=T
      .exact _c40 _E 14 C K A.1 F.1 q T B E S G
      .exact _c40 _E 15 C K A.1 F.1 y T.1 T.2 B E G
   .obtain B|B:=B
    .obtain Q|Q:=lt_or_ge ((r-e)/2) 0
     .exact _c0 _E 0 Q P.1 N S
     .obtain A|A|A:=A
      .obtain W|W:=lt_or_ge e 1
       .exact _c40 _E 16 C W K M A F.1 H B E L G
       .obtain U|U:=lt_or_ge ((r-e)/2) 8
        .exact _c11 _E 4 U M P.1 A H N
        .obtain O|O|O|O|O:=O
         .exact _c40 _E 17 C U K P.2 O F.1 H B N L G
         .exact _c40 _E 18 C K xb M O F.1 H N L V G
         .exact _c7 _E 31 M A O
         .exact _c8 _E 0 M A O.2
         .obtain f|f:=lt_or_ge k 1
          .obtain m|m:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 1
           .exact _c40 _E 19 C U f m K P.2 H xc.1 N L G
           .obtain c|c:=lt_or_ge ((r-(2:ℤ)^l-e)/2) 0
            .exact _c11 _E 8 c A H xa.1 N
            .exact _c8 _E 3 c W f o O.2 B xa.2 L
          .obtain m|m:=lt_or_ge w 0
           .obtain c|c:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 1
            .exact _c40 _E 20 C c U K P.2 H B xc.1 N L G
            .obtain xd|xd:=lt_or_ge ((r-(2:ℤ)^l-e)/2) 0
             .exact _c11 _E 8 xd A H xa.1 N
             .exact _c40 _E 21 C xd W U m K xb P.2 O.2 F.1 B xa.2 G
           .exact _c40 _E 22 C U f m K P.2 F.1 B E N G
      .exact _c40 _E 8 C M A F.1 q B E N S V G
      .exact _c40 _E 23 C Q K P.2 A.2 F.1 H B E L G
    .obtain T|T:=T
     .exact _c40 _E 24 C K F.1 H T B E S L G
     .obtain A|A|A:=A
      .obtain x|x|x:=x
       .exact _c40 _E 25 C K M A F.1 H x B E L G
       .exact _c40 _E 26 C K M A F.1 H x B E L G
       .exact _c40 _E 27 C K M A F.1 y x B E L G
      .exact _c40 _E 28 C M A F.1 y T.1 T.2 B E V G
      .exact _c40 _E 29 C K A.2 F.1 y T.1 T.2 B E G
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .have M:0 <= i:=ii
  have N:i+v <= 1:=iv
  have B:e <= 1:=eu
  have O:0 <= k+i:=_elKI ki
  have C:4*v-3*i <= 2*k-w:=_elSO so bn
  have E:8*k-4*w-34-31*i <= cash:=floor
  have F:0 <= cash:=pos
  have G:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=lo
  have H:16 <= ((2:ℤ)^l):=lh
  have K:8*((2:ℤ)^l) <= g:=upp
  have P:g <= r:=gr
  have A:5*g <= 4*r \/ 2*g <= w+r:=fd
  by_contra! hn
  have L:1+(762)*k+(3469)*r+(-4224)*e+(761)*w+(-3464)*g+(10002)*i+(-3459)*v+(3464)*((2:ℤ)^l*D)+(652)*cash <= 0:=by clear * - hn;omega
  obtain A|A:=A
  .exact _c40 _E 30 L G H K N A B O C E F
  .exact _c40 _E 31 L M G H K P A B C E F
 .have K:0 <= i:=ii
  have c:0 <= v:=vn
  have U:i+v <= 1:=iv
  have O:e <= 1:=eu
  have V:0 <= r:=rn
  have E:4*v-3*i <= 2*k-w:=_elSO so bn
  have F:0 <= cash:=pos
  have M:r-e <= 2*((r-e)/2) /\ 2*((r-e)/2) <= r-e:=_elMod2 er
  have W:v <= e:=_elVE ii iv vn en ve
  have A:k <= r-w /\ r-w <= k:=_elEq' kn
  have P:g-((2:ℤ)^l*D) <= r+i:=lg
  have L:v <= 0 \/ 2 <= r:=_elVR ii iv vn vr
  have Q:g-((2:ℤ)^l*D) <= 16*((g-(2:ℤ)^l*D)/16) /\ 16*((g-(2:ℤ)^l*D)/16) <= g-((2:ℤ)^l*D):=by clear * - ds gd ii iv vn eu en;omega
  by_contra! hn
  have G:1+(762)*k+(3469)*r+(-4224)*e+(761)*w+(-3464)*g+(10002)*i+(-3459)*v+(3464)*((2:ℤ)^l*D)+(652)*cash <= 0:=by clear * - hn;omega
  obtain S|S:=lt_or_ge i 1
  .obtain T|T:=lt_or_ge ((r-e)/2) 0
   .exact _c0 _E 0 T M.1 O V
   .obtain L|L:=L
    .obtain C|C:=lt_or_ge e 1
     .exact _c41 _E 0 G C K A.2 P L V E F
     .obtain H|H:=lt_or_ge k 1
      .exact _c41 _E 1 S T C H c M.2 A.2 E
      .obtain B|B:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 1
       .exact _c41 _E 2 G T C H B K M.2 A.2 L Q.1 F
       .exact _c41 _E 3 G B K A.2 P L Q.2 O E F
    .obtain C|C:=lt_or_ge ((r-e)/2) 1
     .exact _c1 _E 10 C M.1 L O
     .obtain H|H:=lt_or_ge v 1
      .obtain B|B:=lt_or_ge e 1
       .exact _c41 _E 4 G H B K A.2 P L E F
       .obtain N|N:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 1
        .exact _c41 _E 5 G C H B N K M.2 A.2 Q.1 E F
        .exact _c41 _E 6 G H N K A.2 P Q.2 O E F
      .obtain B|B:=lt_or_ge k 3
       .exact _c1 _E 14 S C H B M.2 W A.2 E
       .obtain N|N:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 1
        .exact _c41 _E 7 G C B N K M.2 U W A.2 Q.1 F
        .exact _c41 _E 8 G N K U A.2 P Q.2 O E F
  .exact _c41 _E 9 G S U A.2 P O V E F
 .have step2:0 <= (2:ℤ)^l*D \/ k-r+w <= 1*(2:ℤ)^l \/ 3*(2:ℤ)^l <= k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    .exact Or.inl ok
    obtain ⟨p,hp'⟩:=parity ngt
    rcases lt_or_ge p 1 with pp|pp
    .right;left;have mul:=mul_le_mul_of_nonneg_left (show p <= 0 by omega) hp.le
     linarith only[hp',mul]
    .right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have step4:0 <= (2:ℤ)^l*D \/ k-r+w <= 3*(2:ℤ)^l \/ 5*(2:ℤ)^l <= k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    .exact Or.inl ok
    obtain ⟨p,hp'⟩:=parity ngt
    rcases lt_or_ge p 2 with pp|pp
    .right;left;have mul:=mul_le_mul_of_nonneg_left (show p <= 1 by omega) hp.le
     linarith only[hp',mul]
    .right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have step6:0 <= (2:ℤ)^l*D \/ k-r+w <= 5*(2:ℤ)^l \/ 7*(2:ℤ)^l <= k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    .exact Or.inl ok
    obtain ⟨p,hp'⟩:=parity ngt
    rcases lt_or_ge p 3 with pp|pp
    .right;left;have mul:=mul_le_mul_of_nonneg_left (show p <= 2 by omega) hp.le
     linarith only[hp',mul]
    .right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have step8:0 <= (2:ℤ)^l*D \/ k-r+w <= 7*(2:ℤ)^l \/ 9*(2:ℤ)^l <= k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    .exact Or.inl ok
    obtain ⟨p,hp'⟩:=parity ngt
    rcases lt_or_ge p 4 with pp|pp
    .right;left;have mul:=mul_le_mul_of_nonneg_left (show p <= 3 by omega) hp.le
     linarith only[hp',mul]
    .right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have step10:0 <= (2:ℤ)^l*D \/ k-r+w <= 9*(2:ℤ)^l \/ 11*(2:ℤ)^l <= k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    .exact Or.inl ok
    obtain ⟨p,hp'⟩:=parity ngt
    rcases lt_or_ge p 5 with pp|pp
    .right;left;have mul:=mul_le_mul_of_nonneg_left (show p <= 4 by omega) hp.le
     linarith only[hp',mul]
    .right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have step12:0 <= (2:ℤ)^l*D \/ k-r+w <= 11*(2:ℤ)^l \/ 13*(2:ℤ)^l <= k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    .exact Or.inl ok
    obtain ⟨p,hp'⟩:=parity ngt
    rcases lt_or_ge p 6 with pp|pp
    .right;left;have mul:=mul_le_mul_of_nonneg_left (show p <= 5 by omega) hp.le
     linarith only[hp',mul]
    .right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have step14:0 <= (2:ℤ)^l*D \/ k-r+w <= 13*(2:ℤ)^l \/ 15*(2:ℤ)^l <= k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    .exact Or.inl ok
    obtain ⟨p,hp'⟩:=parity ngt
    rcases lt_or_ge p 7 with pp|pp
    .right;left;have mul:=mul_le_mul_of_nonneg_left (show p <= 6 by omega) hp.le
     linarith only[hp',mul]
    .right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have step16:0 <= (2:ℤ)^l*D \/ k-r+w <= 15*(2:ℤ)^l \/ 17*(2:ℤ)^l <= k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    .exact Or.inl ok
    obtain ⟨p,hp'⟩:=parity ngt
    rcases lt_or_ge p 8 with pp|pp
    .right;left;have mul:=mul_le_mul_of_nonneg_left (show p <= 7 by omega) hp.le
     linarith only[hp',mul]
    .right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have gap75:g <= 8*(2:ℤ)^l \/ 16*(2:ℤ)^l <= g:=by
    rcases le_or_gt g (8*(2:ℤ)^l) with e0|e0
    .exact Or.inl e0
    right
    have v75:=Int.le_of_dvd (sub_pos.mpr e0) (dvd_sub gg dvd_rfl)
    omega
  have W:0 <= i:=ii
  have o:0 <= v:=vn
  have q:i+v <= 1:=iv
  have x:0 <= e:=en
  have E:e <= 1:=eu
  have U:4*v-3*i <= 2*k-w:=_elSO so bn
  have Q:8*k-4*w-34-31*i <= cash:=floor
  have S:0 <= cash:=pos
  have L:0 <= a:=an
  have F:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=lo
  have T:16 <= ((2:ℤ)^l):=lh
  have c:r-e <= 2*((r-e)/2) /\ 2*((r-e)/2) <= r-e:=_elMod2 er
  have O:g <= 8*16*(g/128) /\ 8*16*(g/128) <= g:=by clear * - gd ii iv vn eu en;omega
  have f:8*((2:ℤ)^l) <= g:=upp
  have s:v <= e:=_elVE ii iv vn en ve
  have G:w <= 2*g+a-r /\ 2*g+a-r <= w:=_elEq' wm
  have M:w <= 2*r+i-4*v:=wv
  have H:5*w <= 4*g+4*r-2*e+5*i+2:=wp
  have P:v <= 0 \/ a <= 1 /\ 1 <= a:=_elVA ii iv vn va
  have B:0 <= ((2:ℤ)^l*D) \/ k-r+w <= 9*((2:ℤ)^l) \/ 11*((2:ℤ)^l) <= k-r+w:=by clear * - step10 ii iv vn eu en;omega
  have A:g <= 8*((2:ℤ)^l) \/ 16*((2:ℤ)^l) <= g:=by clear * - gap75 ii iv vn eu en;omega
  by_contra! hn
  have C:1+(762)*k+(3469)*r+(-4224)*e+(761)*w+(-3464)*g+(10002)*i+(-3459)*v+(3464)*((2:ℤ)^l*D)+(652)*cash <= 0:=by clear * - hn;omega
  obtain B|B|B:=B
  .exact _c41 _E 10 C W L T f G.2 M H B E U S
  .exact _c41 _E 11 C W L F T f q G.2 B E U S
  .obtain K|K:=lt_or_ge i 1
   .obtain V|V:=lt_or_ge ((r-e)/2) 43
    .exact _c41 _E 12 K V L T c.1 f G.2 H E
    .obtain A|A:=A
     .obtain P|P:=P
      .obtain N|N:=lt_or_ge (g/128) 2
       .exact _c41 _E 13 C K V N F c.2 O.1 s H P B A Q
       .exact _c41 _E 14 C K N L F O.2 G.2 M H B A E Q
      .obtain N|N:=lt_or_ge (g/128) 2
       .exact _c41 _E 15 C K V N F c.2 O.1 s G.1 P.1 x B A Q
       .exact _c41 _E 16 C K N F O.2 G.2 M H P.2 B A E Q
     .exact _c41 _E 17 C W L F T G.2 M H A E U S
   .obtain A|A:=A
    .obtain m|m:=lt_or_ge (g/128) 2
     .exact _c41 _E 18 C K m o L F O.1 G.2 M B A E S
     .exact _c41 _E 19 C m o F O.2 q M H B A E Q
    .exact _c41 _E 20 C K L F T G.2 M H A E U S
def T75L76 : ueU := ⟨363,520,-263,-26,-514,1002,-999,515,0⟩
theorem T75gL76 {j l:ℕ} (lj:l+3 <= j) (hl:l=2) : T75L76.Good75 22 j l := by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor bonus
 let _E:List Int:=[r,w,e,k,i,v,g,2 ^ l * D,2 ^ l,(r - e) / 2,cash,0,a,0,0,0,0,g / 32,0,0,0,0,(k - r + w - 4) / 8,(k - r + w) / 4,0,(g - (2 ^ l * D)) / 4]
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:4∣(2:ℤ)^l:=show (2:ℤ)^2∣2^l from pow_dvd_pow _ (by omega)
 have hh75:2∣(2:ℤ)^l:=dvd_trans (by decide : (2:ℤ)∣4) pd
 have gd:32∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g -> 8*(2:ℤ)^l <= g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0) := (ng hn).1
 have lh:(2:ℤ)^l=4:=by rw[hl];decide
 have parity (hn:(2:ℤ)^l*D<0) := (ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [ueU.value,T75L76,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false, if_false]
  have K:0 <= i:=ii
  have c:0 <= v:=vn
  have o:i+v <= 1:=iv
  have U:e <= 1:=eu
  have V:0 <= r:=rn
  have s:0 <= k+i:=_elKI ki
  have W:4*v-3*i <= 2*k-w:=_elSO so bn
  have q:8*k-4*w-34-31*i <= cash:=floor
  have O:0 <= cash:=pos
  have Q:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=lo
  have E:4 <= ((2:ℤ)^l) /\ ((2:ℤ)^l) <= 4:=_elEq lh
  have m:r-e <= 2*((r-e)/2) /\ 2*((r-e)/2) <= r-e:=_elMod2 er
  have C:k-r+w <= -((2:ℤ)^l) \/ ((2:ℤ)^l) <= k-r+w \/ k-r+w <= 0 /\ 0 <= k-r+w:=_elStp stp
  have F:g <= 0 /\ 0 <= g:=_elEq' g0
  have M:w <= r+i:=wi
  have S:0 <= w \/ -w <= k:=_elZero zero
  have P:v <= 0 \/ 2 <= r /\ w <= 0:=_elZ3a ii iv vn z3
  have x:v <= 0 \/ 0 <= w \/ 1-w <= k:=_elZ3b ii iv vn z3
  have B:i+v <= 0 \/ e <= 0:=_elND ii iv vn en eu nd
  have A:r <= 0 \/ 2 <= r \/ w <= 0 \/ 2 <= w \/ k <= 1:=_elSH sh
  have H:r-k-w <= ((2:ℤ)^l*D) \/ k-r+w <= ((2:ℤ)^l*D):=_elZL zl
  have L:k <= 1 \/ 1 <= r \/ w <= -1 \/ 1 <= w \/ 1 <= i \/ 1 <= v \/ 4 <= cash:=by clear * - bonus rn g0 ii iv vn eu en;omega
  have N:k <= 1 \/ 1 <= r \/ w <= -1 \/ 1 <= w \/ 1 <= i \/ 1 <= v \/ 20*k-43 <= cash:=by clear * - bonus rn g0 ii iv vn eu en;omega
  have T:0 <= ((2:ℤ)^l*D) \/ k-r+w-4 <= 2*4*((k-r+w-4)/8) /\ 2*4*((k-r+w-4)/8) <= k-r+w-4:=_elPar parity lh
  by_contra! hn
  have G:1+(363)*k+(520)*r+(-263)*e+(-26)*w+(-514)*g+(1002)*i+(-999)*v+(515)*((2:ℤ)^l*D)+(22)*cash <= 0:=by clear * - hn g0;omega
  obtain H|H:=H
  .obtain B|B:=B
   .obtain S|S:=S
    .obtain f|f:=lt_or_ge ((r-e)/2) 0
     .exact _c0 _E 0 f m.1 U V
     .obtain T|T:=T
      .exact _c41 _E 21 G f K m.2 F.1 S B T V W O
      .obtain C|C|C:=C
       .exact _c41 _E 22 G E.1 C F.1 S B H U s W O
       .obtain L|L|L|L|L|L|L:=L
        .exact _c32 _E 0 c E.1 C M B L
        .obtain A|A|A|A|A:=A
         .exact _c31 _E 28 A L
         .exact _c41 _E 23 G K Q E.2 F.1 M B A H U O
         .exact _c41 _E 24 G K E.1 C F.1 B A H L U q
         .exact _c41 _E 25 G K Q E.2 F.1 M B A H U O
         .exact _c32 _E 0 c E.1 C M B A
        .exact _c32 _E 1 S L
        .obtain A|A|A|A|A:=A
         .exact _c32 _E 2 c M B A L
         .exact _c41 _E 23 G K Q E.2 F.1 M B A H U O
         .exact _c32 _E 3 A L
         .exact _c41 _E 25 G K Q E.2 F.1 M B A H U O
         .exact _c32 _E 0 c E.1 C M B A
        .exact _c32 _E 4 c B L
        .exact _c32 _E 5 K B L
        .obtain N|N|N|N|N|N|N:=N
         .exact _c32 _E 0 c E.1 C M B N
         .obtain A|A|A|A|A:=A
          .exact _c31 _E 28 A N
          .exact _c41 _E 26 G K Q E.2 F.1 M B A H L U
          .exact _c41 _E 24 G K E.1 C F.1 B A H N U q
          .exact _c41 _E 27 G K Q E.2 F.1 M B A H L U
          .exact _c32 _E 0 c E.1 C M B A
         .exact _c32 _E 1 S N
         .obtain A|A|A|A|A:=A
          .exact _c32 _E 2 c M B A N
          .exact _c41 _E 26 G K Q E.2 F.1 M B A H L U
          .exact _c32 _E 3 A N
          .exact _c41 _E 27 G K Q E.2 F.1 M B A H L U
          .exact _c32 _E 0 c E.1 C M B A
         .exact _c32 _E 4 c B N
         .exact _c32 _E 5 K B N
         .exact _c41 _E 28 G f K E.1 m.2 C F.1 M B H N V
       .exact _c41 _E 29 G f K m.2 C.1 F.1 S H V W O
    .obtain f|f:=lt_or_ge ((r-e)/2) 0
     .exact _c0 _E 0 f m.1 U V
     .obtain T|T:=T
      .exact _c41 _E 30 G f K m.2 F.1 S B T V W O
      .obtain C|C|C:=C
       .exact _c41 _E 31 G K E.1 C F.1 S B H U W O
       .obtain L|L|L|L|L|L|L:=L
        .exact _c32 _E 0 c E.1 C M B L
        .obtain A|A|A|A|A:=A
         .exact _c31 _E 28 A L
         .exact _c41 _E 23 G K Q E.2 F.1 M B A H U O
         .exact _c41 _E 24 G K E.1 C F.1 B A H L U q
         .exact _c41 _E 25 G K Q E.2 F.1 M B A H U O
         .exact _c32 _E 0 c E.1 C M B A
        .exact _c42 _E 0 G f K E.1 m.2 C F.1 B H L V q
        .obtain A|A|A|A|A:=A
         .exact _c32 _E 2 c M B A L
         .exact _c41 _E 23 G K Q E.2 F.1 M B A H U O
         .exact _c32 _E 3 A L
         .exact _c41 _E 25 G K Q E.2 F.1 M B A H U O
         .exact _c32 _E 0 c E.1 C M B A
        .exact _c32 _E 4 c B L
        .exact _c32 _E 5 K B L
        .obtain N|N|N|N|N|N|N:=N
         .exact _c32 _E 0 c E.1 C M B N
         .obtain A|A|A|A|A:=A
          .exact _c31 _E 28 A N
          .exact _c41 _E 26 G K Q E.2 F.1 M B A H L U
          .exact _c41 _E 24 G K E.1 C F.1 B A H N U q
          .exact _c41 _E 27 G K Q E.2 F.1 M B A H L U
          .exact _c32 _E 0 c E.1 C M B A
         .exact _c42 _E 0 G f K E.1 m.2 C F.1 B H N V q
         .obtain A|A|A|A|A:=A
          .exact _c32 _E 2 c M B A N
          .exact _c41 _E 26 G K Q E.2 F.1 M B A H L U
          .exact _c32 _E 3 A N
          .exact _c41 _E 27 G K Q E.2 F.1 M B A H L U
          .exact _c32 _E 0 c E.1 C M B A
         .exact _c32 _E 4 c B N
         .exact _c32 _E 5 K B N
         .exact _c41 _E 28 G f K E.1 m.2 C F.1 M B H N V
       .exact _c42 _E 1 G f K m.2 C.1 F.1 B H V W O
   .obtain T|T:=T
    .obtain P|P:=P
     .exact _c42 _E 2 G K F.1 P B H T V W O
     .exact _c42 _E 3 G K F.1 o P.1 P.2 B H T O
    .obtain C|C|C:=C
     .exact _c42 _E 4 G K E.1 C F.1 o B H V W O
     .obtain P|P:=P
      .obtain L|L|L|L|L|L|L:=L
       .exact _c42 _E 5 c E.1 C o M L
       .obtain A|A|A|A|A:=A
        .exact _c31 _E 28 A L
        .exact _c42 _E 6 G K Q E.2 F.1 M P B A H O
        .exact _c42 _E 7 G K E.1 C F.1 P B A H L q
        .exact _c42 _E 8 G K Q E.2 F.1 M P B A H O
        .exact _c42 _E 9 G E.1 C F.1 o M B A H L O
       .exact _c42 _E 10 G K E.1 C F.1 P B H L V q
       .obtain A|A|A|A|A:=A
        .exact _c42 _E 11 G Q E.2 F.1 M P B A H L O
        .exact _c42 _E 6 G K Q E.2 F.1 M P B A H O
        .exact _c32 _E 3 A L
        .exact _c42 _E 8 G K Q E.2 F.1 M P B A H O
        .exact _c42 _E 5 c E.1 C o M A
       .exact _c42 _E 12 G Q E.2 F.1 M P B H L V O
       .exact _c32 _E 20 P L
       .obtain N|N|N|N|N|N|N:=N
        .exact _c42 _E 5 c E.1 C o M N
        .obtain A|A|A|A|A:=A
         .exact _c31 _E 28 A N
         .exact _c42 _E 13 G K Q E.2 F.1 M P B A H L
         .exact _c42 _E 14 G K F.1 P B A H L N q
         .exact _c42 _E 15 G K Q E.2 F.1 M P B A H L
         .exact _c42 _E 16 G E.1 C F.1 o M B A H L N
        .exact _c42 _E 10 G K E.1 C F.1 P B H N V q
        .obtain A|A|A|A|A:=A
         .exact _c42 _E 17 G Q E.2 F.1 M P B A H L N
         .exact _c42 _E 13 G K Q E.2 F.1 M P B A H L
         .exact _c32 _E 3 A N
         .exact _c42 _E 15 G K Q E.2 F.1 M P B A H L
         .exact _c42 _E 5 c E.1 C o M A
        .exact _c42 _E 18 G Q E.2 F.1 M P B H L N V
        .exact _c32 _E 20 P N
        .exact _c42 _E 19 G K E.1 C F.1 M P B H N V
      .exact _c42 _E 20 G K E.1 C F.1 o P.1 P.2 B H q
     .obtain P|P:=P
      .exact _c42 _E 21 G K C.1 F.1 M P B H V O
      .exact _c42 _E 22 G K C.1 F.1 o P.1 P.2 B H O
  .obtain S|S:=S
   .obtain B|B:=B
    .obtain f|f:=lt_or_ge ((r-e)/2) 0
     .exact _c0 _E 0 f m.1 U V
     .obtain T|T:=T
      .exact _c42 _E 23 G f K m.2 F.1 S H T V W O
      .obtain C|C|C:=C
       .obtain y|y:=lt_or_ge ((r-e)/2) 2
        .exact _c0 _E 11 y c E.1 m.1 C S B U s
        .exact _c42 _E 24 G y K Q E.2 m.2 F.1 S H s W O
       .exact _c42 _E 25 G f K E.1 m.2 C F.1 M B H V O
       .exact _c42 _E 26 G f K m.2 C.2 F.1 S H s W O
    .obtain T|T:=T
     .exact _c42 _E 27 G K F.1 S B H T V W O
     .obtain C|C|C:=C
      .obtain xa|xa:=lt_or_ge i 1
       .exact _c42 _E 28 G xa E.1 C F.1 S B H s W O
       .exact _c42 _E 29 G xa E.1 C F.1 o S B H s O
      .exact _c42 _E 30 G K E.1 C F.1 o M S B H O
      .exact _c42 _E 31 G C.2 F.1 S B H V s W O
   .obtain B|B:=B
    .obtain f|f:=lt_or_ge ((r-e)/2) 0
     .exact _c0 _E 0 f m.1 U V
     .obtain T|T:=T
      .exact _c41 _E 30 G f K m.2 F.1 S B T V W O
      .obtain C|C|C:=C
       .obtain y|y:=lt_or_ge ((r-e)/2) 2
        .exact _c0 _E 21 y E.1 m.1 C S U
        .exact _c43 _E 0 G y K Q E.2 m.2 F.1 S B H W O
       .exact _c42 _E 25 G f K E.1 m.2 C F.1 M B H V O
       .exact _c43 _E 1 G f K m.2 C.2 F.1 S B H W O
    .obtain P|P:=P
     .exact _c43 _E 2 G K F.1 S P B H V W O
     .obtain T|T:=T
      .exact _c43 _E 3 G K F.1 o S P.1 B T W O
      .obtain C|C|C:=C
       .obtain x|x|x:=x
        .exact _c43 _E 4 G K E.1 C F.1 S x B H W O
        .exact _c43 _E 5 G K E.1 C F.1 S x B H W O
        .exact _c43 _E 6 G K E.1 C F.1 o x B H W O
       .exact _c43 _E 7 G K E.1 C F.1 o P.1 P.2 B H O
       .exact _c43 _E 8 G K C.2 F.1 o P.1 P.2 B H O
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .have L:0 <= i:=ii
  have M:i+v <= 1:=iv
  have B:e <= 1:=eu
  have N:0 <= k+i:=_elKI ki
  have C:4*v-3*i <= 2*k-w:=_elSO so bn
  have O:8*k-4*w-34-31*i <= cash:=floor
  have E:0 <= cash:=pos
  have F:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=lo
  have G:4 <= ((2:ℤ)^l) /\ ((2:ℤ)^l) <= 4:=_elEq lh
  have H:8*((2:ℤ)^l) <= g:=upp
  have P:v <= e:=_elVE ii iv vn en ve
  have Q:g <= r:=gr
  have A:2*g <= w+r \/ 2*g-i <= r:=far
  by_contra! hn
  have K:1+(363)*k+(520)*r+(-263)*e+(-26)*w+(-514)*g+(1002)*i+(-999)*v+(515)*((2:ℤ)^l*D)+(22)*cash <= 0:=by clear * - hn;omega
  obtain A|A:=A
  .exact _c43 _E 9 K L F G.1 H P Q A B C E
  .exact _c43 _E 10 K F G.1 H M A B N C O E
 .have S:0 <= i:=ii
  have o:0 <= v:=vn
  have T:i+v <= 1:=iv
  have C:e <= 1:=eu
  have q:0 <= r:=rn
  have B:4*v-3*i <= 2*k-w:=_elSO so bn
  have H:0 <= cash:=pos
  have K:4 <= ((2:ℤ)^l) /\ ((2:ℤ)^l) <= 4:=_elEq lh
  have E:r-e <= 2*((r-e)/2) /\ 2*((r-e)/2) <= r-e:=_elMod2 er
  have L:8*((2:ℤ)^l) <= g:=upp
  have W:v <= e:=_elVE ii iv vn en ve
  have A:k <= r-w /\ r-w <= k:=_elEq' kn
  have O:g-((2:ℤ)^l*D) <= r+i:=lg
  have M:v <= 0 \/ 2 <= r:=_elVR ii iv vn vr
  have U:g-((2:ℤ)^l*D) <= 4*((g-(2:ℤ)^l*D)/4) /\ 4*((g-(2:ℤ)^l*D)/4) <= g-((2:ℤ)^l*D):=by clear * - ds gd ii iv vn eu en;omega
  by_contra! hn
  have N:1+(363)*k+(520)*r+(-263)*e+(-26)*w+(-514)*g+(1002)*i+(-999)*v+(515)*((2:ℤ)^l*D)+(22)*cash <= 0:=by clear * - hn;omega
  obtain V|V:=lt_or_ge ((r-e)/2) 0
  .exact _c0 _E 0 V E.1 C q
  .obtain M|M:=M
   .obtain F|F:=lt_or_ge e 1
    .exact _c43 _E 11 N F S K.1 L A.2 O M q B H
    .obtain G|G:=lt_or_ge k 0
     .exact _c1 _E 4 V F G o E.2 T A.2 B
     .obtain P|P:=lt_or_ge i 1
      .obtain Q|Q:=lt_or_ge k 1
       .exact _c1 _E 5 V F P Q o E.2 A.2 B
       .exact _c43 _E 12 N Q S K.1 L A.1 O M C B H
      .exact _c43 _E 13 N G P K.1 L A.1 O M C B H
   .obtain F|F:=lt_or_ge i 1
    .obtain G|G:=lt_or_ge ((r-e)/2) 1
     .exact _c1 _E 10 G E.1 M C
     .obtain P|P:=lt_or_ge v 1
      .exact _c43 _E 14 N G P S K.1 E.2 L A.2 O C B H
      .obtain Q|Q:=lt_or_ge k 3
       .exact _c1 _E 14 F G P Q E.2 W A.2 B
       .obtain c|c:=lt_or_ge ((g-(2:ℤ)^l*D)/4) 1
        .exact _c43 _E 15 N G Q c S K.1 E.2 L W A.1 U.1 C H
        .obtain f|f:=lt_or_ge ((r-e)/2) 2
         .exact _c1 _E 16 F c f E.1 O U.2 C
         .obtain m|m:=lt_or_ge ((g-(2:ℤ)^l*D)/4) 2
          .exact _c43 _E 16 N f m S K.1 E.2 L T W A.2 U.1 B H
          .exact _c43 _E 17 N m S K.1 L T A.2 O U.2 C B H
    .exact _c43 _E 18 N F K.1 L T A.2 O M C B H
 .have N:0 <= i:=ii
  have c:0 <= v:=vn
  have y:i+v <= 1:=iv
  have xa:0 <= e:=en
  have K:e <= 1:=eu
  have M:4*v-3*i <= 2*k-w:=_elSO so bn
  have E:0 <= cash:=pos
  have O:0 <= a:=an
  have L:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=lo
  have B:4 <= ((2:ℤ)^l) /\ ((2:ℤ)^l) <= 4:=_elEq lh
  have V:r-e <= 2*((r-e)/2) /\ 2*((r-e)/2) <= r-e:=_elMod2 er
  have s:k-r+w <= 4*((k-r+w)/4) /\ 4*((k-r+w)/4) <= k-r+w:=by clear * - td ii iv vn eu en;omega
  have P:g <= 8*4*(g/32) /\ 8*4*(g/32) <= g:=by clear * - gd ii iv vn eu en;omega
  have f:8*((2:ℤ)^l) <= g:=upp
  have x:v <= e:=_elVE ii iv vn en ve
  have A:w <= 2*g+a-r /\ 2*g+a-r <= w:=_elEq' wm
  have m:w <= 2*r+i-4*v:=wv
  have o:5*w <= 4*g+4*r-2*e+5*i+2:=wp
  have F:v <= 0 \/ a <= 1 /\ 1 <= a:=_elVA ii iv vn va
  have Q:0 <= ((2:ℤ)^l*D) \/ k-r+w-4 <= 2*4*((k-r+w-4)/8) /\ 2*4*((k-r+w-4)/8) <= k-r+w-4:=_elPar parity lh
  by_contra! hn
  have G:1+(363)*k+(520)*r+(-263)*e+(-26)*w+(-514)*g+(1002)*i+(-999)*v+(515)*((2:ℤ)^l*D)+(22)*cash <= 0:=by clear * - hn;omega
  obtain Q|Q:=Q
  .exact _c43 _E 19 G N O B.1 f A.2 m o Q K M E
  .obtain q|q:=lt_or_ge ((k-r+w)/4) 11
   .obtain C|C:=lt_or_ge ((k-r+w-4)/8) 5
    .obtain H|H:=lt_or_ge i 1
     .obtain T|T:=lt_or_ge e 1
      .exact _c43 _E 20 G C T N c O L B.1 f A.2 Q.1 M E
      .obtain U|U:=lt_or_ge ((r-e)/2) 12
       .exact _c1 _E 24 C H U c O B.1 V.1 f A.2 Q.1 K M
       .obtain F|F:=F
        .exact _c43 _E 21 G C U N O L B.2 V.2 A.2 F Q.1 K M E
        .exact _c43 _E 22 G C U N L V.2 f y A.2 F.2 Q.1 K M E
     .exact _c43 _E 23 G C H c O L B.1 f A.2 Q.1 K M E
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
        .exact _c43 _E 24 G H T S N L B.2 V.2 P.1 x o F E
        .exact _c43 _E 25 G S N O L B.2 P.2 A.2 m o K M E
       .obtain S|S:=lt_or_ge v 1
        .obtain W|W:=lt_or_ge (g/32) 2
         .exact _c43 _E 26 G H T S W N L B.2 V.2 P.1 x A.1 F.1 E
         .exact _c43 _E 27 G S W N L B.2 P.2 A.2 o F.2 K M E
        .obtain W|W:=lt_or_ge (g/32) 2
         .exact _c43 _E 28 G q S W N L B.2 s.2 P.1 A.2 m F.2 K E
         .exact _c43 _E 29 G S W N L B.2 P.2 A.2 m F.2 K M E
    .obtain H|H:=lt_or_ge (g/32) 2
     .exact _c43 _E 30 G q C H c O L B.2 s.2 P.1 A.2 m K E
     .exact _c43 _E 31 G C H c O L B.2 P.2 A.2 m K M E
def T75M76 : ueU := ⟨34946,42568,-23215,-4117,-42562,100002,-95795,42563,0⟩
theorem T75gM76 {j l:ℕ} (lj:l+3 <= j) (hl:l=3) : T75M76.Good75 521 j l := by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor bonus
 let _E:List Int:=[r,w,e,k,i,v,g,2 ^ l * D,2 ^ l,(r - e) / 2,cash,0,a,0,0,0,g / 64,0,0,0,(k - r + w) / 8,0,0,0,(g - (2 ^ l * D)) / 8,0,0,(k - r + w - 8) / 16]
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:8∣(2:ℤ)^l:=show (2:ℤ)^3∣2^l from pow_dvd_pow _ (by omega)
 have hh75:2∣(2:ℤ)^l:=dvd_trans (by decide : (2:ℤ)∣8) pd
 have gd:64∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g -> 8*(2:ℤ)^l <= g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0) := (ng hn).1
 have lh:(2:ℤ)^l=8:=by rw[hl];decide
 have parity (hn:(2:ℤ)^l*D<0) := (ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [ueU.value,T75M76,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false, if_false]
  have K:0 <= i:=ii
  have o:0 <= v:=vn
  have q:i+v <= 1:=iv
  have c:e <= 1:=eu
  have U:0 <= r:=rn
  have s:0 <= k+i:=_elKI ki
  have V:4*v-3*i <= 2*k-w:=_elSO so bn
  have S:8*k-4*w-34-31*i <= cash:=floor
  have P:0 <= cash:=pos
  have O:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=lo
  have H:8 <= ((2:ℤ)^l) /\ ((2:ℤ)^l) <= 8:=_elEq lh
  have f:r-e <= 2*((r-e)/2) /\ 2*((r-e)/2) <= r-e:=_elMod2 er
  have C:k-r+w <= -((2:ℤ)^l) \/ ((2:ℤ)^l) <= k-r+w \/ k-r+w <= 0 /\ 0 <= k-r+w:=_elStp stp
  have F:g <= 0 /\ 0 <= g:=_elEq' g0
  have M:w <= r+i:=wi
  have T:0 <= w \/ -w <= k:=_elZero zero
  have N:v <= 0 \/ 2 <= r /\ w <= 0:=_elZ3a ii iv vn z3
  have x:v <= 0 \/ 0 <= w \/ 1-w <= k:=_elZ3b ii iv vn z3
  have B:i+v <= 0 \/ e <= 0:=_elND ii iv vn en eu nd
  have A:r <= 0 \/ 2 <= r \/ w <= 0 \/ 2 <= w \/ k <= 1:=_elSH sh
  have E:r-k-w <= ((2:ℤ)^l*D) \/ k-r+w <= ((2:ℤ)^l*D):=_elZL zl
  have m:k <= 1 \/ 1 <= r \/ w <= -1 \/ 1 <= w \/ 1 <= i \/ 1 <= v \/ 4 <= cash:=by clear * - bonus rn g0 ii iv vn eu en;omega
  have L:k <= 1 \/ 1 <= r \/ w <= -1 \/ 1 <= w \/ 1 <= i \/ 1 <= v \/ 20*k-43 <= cash:=by clear * - bonus rn g0 ii iv vn eu en;omega
  have Q:0 <= ((2:ℤ)^l*D) \/ k-r+w-8 <= 2*8*((k-r+w-8)/16) /\ 2*8*((k-r+w-8)/16) <= k-r+w-8:=_elPar parity lh
  by_contra! hn
  have G:1+(34946)*k+(42568)*r+(-23215)*e+(-4117)*w+(-42562)*g+(100002)*i+(-95795)*v+(42563)*((2:ℤ)^l*D)+(521)*cash <= 0:=by clear * - hn g0;omega
  obtain E|E:=E
  .obtain B|B:=B
   .obtain T|T:=T
    .obtain W|W:=lt_or_ge ((r-e)/2) 0
     .exact _c0 _E 0 W f.1 c U
     .obtain Q|Q:=Q
      .exact _c44 _E 0 G W K f.2 F.1 T B Q U V P
      .obtain C|C|C:=C
       .exact _c44 _E 1 G H.1 C F.1 T B E c s V P
       .obtain L|L|L|L|L|L|L:=L
        .exact _c22 _E 1 o H.1 C M B L
        .obtain A|A|A|A|A:=A
         .exact _c31 _E 28 A L
         .exact _c44 _E 2 G K O H.2 F.1 M B A E c S
         .exact _c44 _E 3 G K O H.2 F.1 B A E L c S
         .exact _c44 _E 4 G K O H.2 F.1 M B A E c S
         .exact _c22 _E 1 o H.1 C M B A
        .exact _c32 _E 1 T L
        .obtain A|A|A|A|A:=A
         .exact _c32 _E 2 o M B A L
         .exact _c44 _E 2 G K O H.2 F.1 M B A E c S
         .exact _c32 _E 3 A L
         .exact _c44 _E 4 G K O H.2 F.1 M B A E c S
         .exact _c22 _E 1 o H.1 C M B A
        .exact _c32 _E 4 o B L
        .exact _c32 _E 5 K B L
        .exact _c44 _E 5 G W K H.1 f.2 C F.1 M B E L U
       .exact _c44 _E 6 G W K f.2 C.1 F.1 T E U V P
    .obtain W|W:=lt_or_ge ((r-e)/2) 0
     .exact _c0 _E 0 W f.1 c U
     .obtain Q|Q:=Q
      .exact _c44 _E 7 G W K f.2 F.1 B E Q U V P
      .obtain C|C|C:=C
       .exact _c44 _E 8 G K H.1 C F.1 T B E c V P
       .obtain L|L|L|L|L|L|L:=L
        .exact _c22 _E 1 o H.1 C M B L
        .obtain A|A|A|A|A:=A
         .exact _c31 _E 28 A L
         .exact _c44 _E 2 G K O H.2 F.1 M B A E c S
         .exact _c44 _E 3 G K O H.2 F.1 B A E L c S
         .exact _c44 _E 4 G K O H.2 F.1 M B A E c S
         .exact _c22 _E 1 o H.1 C M B A
        .exact _c44 _E 9 G W K O H.2 f.2 F.1 B E L U S
        .obtain A|A|A|A|A:=A
         .exact _c32 _E 2 o M B A L
         .exact _c44 _E 2 G K O H.2 F.1 M B A E c S
         .exact _c32 _E 3 A L
         .exact _c44 _E 4 G K O H.2 F.1 M B A E c S
         .exact _c22 _E 1 o H.1 C M B A
        .exact _c32 _E 4 o B L
        .exact _c32 _E 5 K B L
        .exact _c44 _E 5 G W K H.1 f.2 C F.1 M B E L U
       .exact _c44 _E 10 G W K f.2 C.1 F.1 B E U V P
   .obtain Q|Q:=Q
    .obtain N|N:=N
     .exact _c44 _E 11 G K F.1 N B E Q U V P
     .exact _c44 _E 12 G K F.1 q N.1 N.2 B E Q P
    .obtain C|C|C:=C
     .exact _c44 _E 13 G K H.1 C F.1 q B E U s P
     .obtain N|N:=N
      .obtain m|m|m|m|m|m|m:=m
       .exact _c44 _E 14 o H.1 C q M m
       .obtain A|A|A|A|A:=A
        .exact _c31 _E 28 A m
        .exact _c44 _E 15 G K O H.2 F.1 M N B A E S
        .exact _c44 _E 16 G K O H.2 F.1 N B A E m S
        .exact _c44 _E 17 G K O H.2 F.1 M N B A E S
        .exact _c44 _E 14 o H.1 C q M A
       .exact _c44 _E 18 G K O H.2 F.1 N B E m U S
       .obtain A|A|A|A|A:=A
        .exact _c44 _E 19 G O H.2 F.1 M N B A E m P
        .exact _c44 _E 15 G K O H.2 F.1 M N B A E S
        .exact _c32 _E 3 A m
        .exact _c44 _E 17 G K O H.2 F.1 M N B A E S
        .exact _c44 _E 14 o H.1 C q M A
       .exact _c44 _E 20 G O H.2 F.1 M N B E m U P
       .exact _c32 _E 20 N m
       .obtain L|L|L|L|L|L|L:=L
        .exact _c44 _E 14 o H.1 C q M L
        .obtain A|A|A|A|A:=A
         .exact _c31 _E 28 A L
         .exact _c44 _E 15 G K O H.2 F.1 M N B A E S
         .exact _c44 _E 16 G K O H.2 F.1 N B A E L S
         .exact _c44 _E 17 G K O H.2 F.1 M N B A E S
         .exact _c44 _E 14 o H.1 C q M A
        .exact _c44 _E 18 G K O H.2 F.1 N B E L U S
        .obtain A|A|A|A|A:=A
         .exact _c44 _E 21 G O H.2 F.1 M N B A E m L
         .exact _c44 _E 15 G K O H.2 F.1 M N B A E S
         .exact _c32 _E 3 A L
         .exact _c44 _E 17 G K O H.2 F.1 M N B A E S
         .exact _c44 _E 14 o H.1 C q M A
        .exact _c44 _E 22 G O H.2 F.1 M N B E m L U
        .exact _c32 _E 20 N L
        .exact _c44 _E 23 G K H.1 C F.1 M N B E L U
      .exact _c44 _E 24 G K O H.2 F.1 q N.1 N.2 B E S
     .obtain N|N:=N
      .exact _c44 _E 25 G K C.1 F.1 M N B E U P
      .exact _c44 _E 26 G K C.1 F.1 q N.1 N.2 B E P
  .obtain T|T:=T
   .obtain B|B:=B
    .obtain W|W:=lt_or_ge ((r-e)/2) 0
     .exact _c0 _E 0 W f.1 c U
     .obtain Q|Q:=Q
      .exact _c44 _E 27 G W K f.2 F.1 T E Q s V P
      .obtain C|C|C:=C
       .obtain y|y:=lt_or_ge ((r-e)/2) 4
        .exact _c19 _E 14 y o H.1 f.1 C T B c s
        .exact _c44 _E 28 G y K O H.2 f.2 F.1 T E s V P
       .exact _c44 _E 29 G K H.1 C F.1 M B E c U S
       .exact _c44 _E 30 G W K f.2 C.2 F.1 T E s V P
    .obtain Q|Q:=Q
     .exact _c44 _E 31 G F.1 T B E Q U s V P
     .obtain C|C|C:=C
      .obtain xa|xa:=lt_or_ge i 1
       .exact _c45 _E 0 G xa H.1 C F.1 T B E s V P
       .exact _c45 _E 1 G xa H.1 C F.1 q T B E s P
      .exact _c45 _E 2 G K H.1 C F.1 q M T B E S
      .exact _c45 _E 3 G C.2 F.1 T B E U s V P
   .obtain B|B:=B
    .obtain W|W:=lt_or_ge ((r-e)/2) 0
     .exact _c0 _E 0 W f.1 c U
     .obtain Q|Q:=Q
      .exact _c45 _E 4 G W K f.2 F.1 T B E Q V P
      .obtain C|C|C:=C
       .obtain y|y:=lt_or_ge ((r-e)/2) 4
        .exact _c22 _E 29 y H.1 f.1 C T c
        .exact _c45 _E 5 G y K O H.2 f.2 F.1 T B E V P
       .exact _c44 _E 29 G K H.1 C F.1 M B E c U S
       .exact _c45 _E 6 G W K f.2 C.2 F.1 T B E V P
    .obtain N|N:=N
     .exact _c45 _E 7 G K F.1 T N B E U V P
     .obtain Q|Q:=Q
      .exact _c45 _E 8 G K F.1 q T N.1 B Q V P
      .obtain C|C|C:=C
       .obtain x|x|x:=x
        .exact _c45 _E 9 G K H.1 C F.1 T x B E V P
        .exact _c45 _E 10 G K H.1 C F.1 T x B E V P
        .exact _c45 _E 11 G K H.1 C F.1 q x B E V P
       .exact _c45 _E 12 G K H.1 C F.1 q N.1 N.2 B E S
       .exact _c45 _E 13 G K C.2 F.1 q N.1 N.2 B E P
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .have M:0 <= i:=ii
  have N:i+v <= 1:=iv
  have B:e <= 1:=eu
  have O:0 <= k+i:=_elKI ki
  have C:4*v-3*i <= 2*k-w:=_elSO so bn
  have E:8*k-4*w-34-31*i <= cash:=floor
  have F:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=lo
  have G:8 <= ((2:ℤ)^l) /\ ((2:ℤ)^l) <= 8:=_elEq lh
  have H:8*((2:ℤ)^l) <= g:=upp
  have K:v <= e:=_elVE ii iv vn en ve
  have P:g <= r:=gr
  have A:2*g <= w+r \/ 2*g-i <= r:=far
  by_contra! hn
  have L:1+(34946)*k+(42568)*r+(-23215)*e+(-4117)*w+(-42562)*g+(100002)*i+(-95795)*v+(42563)*((2:ℤ)^l*D)+(521)*cash <= 0:=by clear * - hn;omega
  obtain A|A:=A
  .exact _c45 _E 14 L M F G.1 H K P A B C E
  .exact _c45 _E 15 L F G.1 H N K A B O C E
 .have Q:0 <= i:=ii
  have m:0 <= v:=vn
  have T:i+v <= 1:=iv
  have F:e <= 1:=eu
  have W:0 <= r:=rn
  have C:4*v-3*i <= 2*k-w:=_elSO so bn
  have G:0 <= cash:=pos
  have H:8 <= ((2:ℤ)^l) /\ ((2:ℤ)^l) <= 8:=_elEq lh
  have K:r-e <= 2*((r-e)/2) /\ 2*((r-e)/2) <= r-e:=_elMod2 er
  have L:8*((2:ℤ)^l) <= g:=upp
  have c:v <= e:=_elVE ii iv vn en ve
  have A:k <= r-w /\ r-w <= k:=_elEq' kn
  have P:g-((2:ℤ)^l*D) <= r+i:=lg
  have E:v <= 0 \/ 2 <= r:=_elVR ii iv vn vr
  have f:g-((2:ℤ)^l*D) <= 8*((g-(2:ℤ)^l*D)/8) /\ 8*((g-(2:ℤ)^l*D)/8) <= g-((2:ℤ)^l*D):=by clear * - ds gd ii iv vn eu en;omega
  by_contra! hn
  have M:1+(34946)*k+(42568)*r+(-23215)*e+(-4117)*w+(-42562)*g+(100002)*i+(-95795)*v+(42563)*((2:ℤ)^l*D)+(521)*cash <= 0:=by clear * - hn;omega
  obtain S|S:=lt_or_ge ((r-e)/2) 0
  .exact _c0 _E 0 S K.1 F W
  .obtain E|E:=E
   .obtain N|N:=lt_or_ge e 1
    .exact _c45 _E 16 M N Q H.1 L A.2 P E W C G
    .obtain B|B:=lt_or_ge i 1
     .obtain O|O:=lt_or_ge k 1
      .exact _c1 _E 5 S N B O m K.2 A.2 C
      .exact _c45 _E 17 M O Q H.1 L A.1 P E F C G
     .exact _c45 _E 18 M S B H.1 K.2 L A.2 P E F C G
   .obtain N|N:=lt_or_ge i 1
    .obtain B|B:=lt_or_ge ((r-e)/2) 1
     .exact _c1 _E 10 B K.1 E F
     .obtain O|O:=lt_or_ge v 1
      .exact _c45 _E 19 M B O Q H.1 K.2 L A.2 P F C G
      .obtain U|U:=lt_or_ge k 3
       .exact _c1 _E 14 N B O U K.2 c A.2 C
       .obtain V|V:=lt_or_ge ((g-(2:ℤ)^l*D)/8) 1
        .exact _c45 _E 20 M B U V Q H.1 K.2 L T c A.1 f.1 G
        .exact _c45 _E 21 M V Q H.1 L T A.2 P f.2 F C G
    .exact _c45 _E 22 M N H.1 L T A.2 P E F C G
 .have S:0 <= i:=ii
  have x:0 <= v:=vn
  have xb:i+v <= 1:=iv
  have F:e <= 1:=eu
  have c:4*v-3*i <= 2*k-w:=_elSO so bn
  have y:8*k-4*w-34-31*i <= cash:=floor
  have L:0 <= cash:=pos
  have N:0 <= a:=an
  have O:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=lo
  have A:8 <= ((2:ℤ)^l) /\ ((2:ℤ)^l) <= 8:=_elEq lh
  have P:r-e <= 2*((r-e)/2) /\ 2*((r-e)/2) <= r-e:=_elMod2 er
  have T:k-r+w <= 8*((k-r+w)/8) /\ 8*((k-r+w)/8) <= k-r+w:=by clear * - td ii iv vn eu en;omega
  have Q:g <= 8*8*(g/64) /\ 8*8*(g/64) <= g:=by clear * - gd ii iv vn eu en;omega
  have f:8*((2:ℤ)^l) <= g:=upp
  have xa:v <= e:=_elVE ii iv vn en ve
  have B:w <= 2*g+a-r /\ 2*g+a-r <= w:=_elEq' wm
  have U:w <= 2*r+i-4*v:=wv
  have G:5*w <= 4*g+4*r-2*e+5*i+2:=wp
  have H:v <= 0 \/ a <= 1 /\ 1 <= a:=_elVA ii iv vn va
  have V:0 <= ((2:ℤ)^l*D) \/ k-r+w-8 <= 2*8*((k-r+w-8)/16) /\ 2*8*((k-r+w-8)/16) <= k-r+w-8:=_elPar parity lh
  by_contra! hn
  have M:1+(34946)*k+(42568)*r+(-23215)*e+(-4117)*w+(-42562)*g+(100002)*i+(-95795)*v+(42563)*((2:ℤ)^l*D)+(521)*cash <= 0:=by clear * - hn;omega
  obtain V|V:=V
  .exact _c45 _E 23 M S N A.1 f B.2 U G V F c L
  .obtain W|W:=lt_or_ge ((k-r+w)/8) 11
   .obtain C|C:=lt_or_ge ((k-r+w-8)/16) 5
    .exact _c45 _E 24 M C S N O A.1 f xb B.2 V.1 F c L
    .exact _c21 _E 1 W C T.1 V.2
   .obtain C|C:=lt_or_ge i 1
    .obtain E|E:=lt_or_ge ((r-e)/2) 22
     .obtain m|m:=lt_or_ge e 1
      .exact _c24 _E 4 C E m x N A.1 P.1 f B.2 U
      .obtain K|K:=lt_or_ge ((r-e)/2) 21
       .exact _c24 _E 5 C K N A.1 P.1 f B.2 G F
       .obtain o|o:=lt_or_ge k 46
        .obtain q|q:=lt_or_ge (g/64) 2
         .exact _c24 _E 6 W C m K o q P.2 T.2 Q.1 G
         .exact _c24 _E 7 C E q N P.1 Q.2 B.2 G F
        .obtain H|H:=H
         .obtain s|s:=lt_or_ge ((k-r+w)/8) 12
          .exact _c45 _E 25 M E o s S N O A.2 P.1 T.1 B.2 H F L
          .exact _c45 _E 26 M E s N O A.2 P.1 T.2 B.2 U G F y L
         .exact _c24 _E 9 C E A.1 P.1 f B.2 G H.2 F
     .obtain H|H:=H
      .obtain K|K:=lt_or_ge (g/64) 2
       .exact _c45 _E 27 M W E K S O A.2 P.2 T.2 Q.1 xa G H L
       .exact _c45 _E 28 M K S N O A.2 Q.2 B.2 U G F c L
      .obtain K|K:=lt_or_ge (g/64) 2
       .exact _c45 _E 29 M W E K S O A.2 P.2 T.2 Q.1 xa B.1 H.1 y L
       .exact _c45 _E 30 M K S O A.2 Q.2 B.2 U G H.2 F c L
    .obtain E|E:=lt_or_ge (g/64) 2
     .exact _c45 _E 31 M W C E x O A.2 T.2 Q.1 U G F L
     .exact _c46 _E 0 M C E N O A.2 Q.2 B.2 U G F c L
set_option maxHeartbeats 12000000
def longRate77x9x196 : ueU := ⟨60,60,-29,-12,-58,72,-240,60,0⟩
theorem longRate77x9x196good {j l:ℕ} (lj:l+3<=j) (hl:l=2) : longRate77x9x196.Good72 0 j l := by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 have power75:(2:ℤ)^l=4:=by rw[hl];decide
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so₀⟩:=ft.st
 have so:4*v-3*i<=2*k-w:=by clear * - so₀ bn;omega
 simp only[power75,cond_true] at lo gg tt ng cs
 have mov:0<=D \/ k-r+w<= -3*4 \/ 3*4<=k-r+w \/ k-r+w=4 \/ k-r+w= -4:=by
  by_cases hd:0<=D
  .exact Or.inl hd
  exact Or.inr (ng (by omega)).1
 obtain ⟨pg,pge⟩:=gg
 obtain ⟨pt,pte⟩:=tt
 obtain ⟨pe,pee⟩:=Int.dvd_of_emod_eq_zero er
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .have zero75:0<=w \/ -w<=k:=by clear * - zero;omega
  have vz75:v<=0 \/ 2<=r /\ w<=0:=by clear * - z3 ii iv;omega
  have vt75:v<=0 \/ 0<=w \/ 1-w<=k:=by clear * - z3 ii iv;omega
  have nd:=node g0
  have nd75:i+v<=0 \/ e=0:=by clear * - nd ii vn iv;omega
  have sh:=sharp g0
  have sh75:r<=0 \/ 2<=r \/ w<=0 \/ 2<=w \/ k<=1:=by clear * - sh;omega
  have gp:¬0<g:=by clear * - g0;omega
  suffices answer:0<=60*k+60*r-29*e-12*w-58*g+72*i-240*v+60*(4*D) by
   simp only[ueU.value,longRate77x9x196,power75,if_neg gp]
   linarith only[answer]
  by_contra! hn
  have bad:0<=-1-(60*k+60*r-29*e-12*w-58*g+72*i-240*v+60*(4*D)):=by clear * - hn;omega
  obtain zz0|zz0:=lt_or_ge e (1:ℤ)
  .obtain zz1|zz1:=lt_or_ge pe (2:ℤ)
   .obtain zz2|zz2:=lt_or_ge k (2:ℤ)
    .obtain zero75|zero75:=zero75
     .obtain mov|mov|mov|mov|mov:=mov
      .obtain vz75|vz75:=vz75
       .linarith only[bad,g0,ki,mov,rn,so,vz75,zz0]
       .linarith only[bad,g0,ii,iv,mov,so,vz75,zero75,zz0]
      .linarith only[bad,g0,iv,lo,mov,so,vn,zero75,zz0]
      .linarith only[iv,mov,vn,wi,zz2]
      .linarith only[iv,mov,vn,wi,zz2]
      .linarith only[iv,ki,mov,pee,vn,zero75,zz0,zz1]
     .obtain mov|mov|mov|mov|mov:=mov
      .obtain vz75|vz75:=vz75
       .linarith only[bad,g0,ki,mov,rn,so,vz75,zz0]
       .obtain vt75|vt75|vt75:=vt75
        .linarith only[bad,g0,ki,mov,rn,so,vt75,zz0]
        .linarith only[bad,g0,iv,mov,so,vt75,vz75,zz0,zz2]
        .linarith only[bad,g0,iv,mov,so,vt75,vz75,zz0,zz2]
      .linarith only[bad,g0,iv,lo,mov,so,zero75,zz0,zz2]
      .linarith only[iv,mov,vn,wi,zz2]
      .linarith only[iv,mov,vn,wi,zz2]
      .linarith only[mov,pee,zero75,zz0,zz1]
    .obtain zero75|zero75:=zero75
     .obtain vz75|vz75:=vz75
      .obtain mov|mov|mov|mov|mov:=mov
       .linarith only[bad,g0,ki,mov,rn,so,vz75,zz0]
       .linarith only[bad,g0,ii,lo,mov,vz75,zero75,zz0,zz2]
       .linarith only[bad,g0,lo,mov,rn,vz75,wi,zz0]
       .linarith only[bad,g0,lo,mov,rn,vz75,wi,zz0]
       .linarith only[bad,g0,ii,lo,mov,vz75,zero75,zz0,zz2]
      .obtain mov|mov|mov|mov|mov:=mov
       .linarith only[bad,g0,ii,iv,mov,vz75,zz0,zz2]
       .linarith only[bad,g0,ii,iv,lo,mov,zero75,zz0,zz2]
       .linarith only[bad,g0,ii,iv,lo,mov,vz75,zz0]
       .linarith only[bad,g0,ii,iv,lo,mov,vz75,zz0]
       .linarith only[bad,g0,ii,iv,lo,mov,zero75,zz0,zz2]
     .obtain vz75|vz75:=vz75
      .obtain mov|mov|mov|mov|mov:=mov
       .linarith only[bad,g0,ii,mov,rn,vz75,wi,zz0,zz2]
       .linarith only[bad,g0,ii,lo,mov,vz75,zero75,zz0,zz2]
       .linarith only[bad,g0,lo,mov,rn,vz75,wi,zz0]
       .linarith only[bad,g0,lo,mov,rn,vz75,wi,zz0]
       .linarith only[bad,g0,ii,lo,mov,vz75,zero75,zz0,zz2]
      .obtain mov|mov|mov|mov|mov:=mov
       .linarith only[bad,g0,ii,iv,mov,vz75,zz0,zz2]
       .linarith only[mov,pee,zero75,zz0,zz1]
       .linarith only[bad,g0,ii,iv,lo,mov,vz75,zz0]
       .linarith only[bad,g0,ii,iv,lo,mov,vz75,zz0]
       .linarith only[mov,pee,zero75,zz0,zz1]
   .obtain zz2|zz2:=lt_or_ge pe (3:ℤ)
    .obtain zz3|zz3:=lt_or_ge i (1:ℤ)
     .obtain vz75|vz75:=vz75
      .linarith only[bad,en,g0,ki,lo,pee,so,vz75,zz1]
      .obtain vt75|vt75|vt75:=vt75
       .linarith only[bad,en,g0,ki,lo,pee,so,vt75,zz1]
       .obtain zl|zl:=zl
        .linarith only[bad,en,g0,ii,iv,pee,vz75,zl,zz1]
        .linarith only[bad,g0,so,vt75,zl,zz0,zz3]
       .obtain mov|mov|mov|mov|mov:=mov
        .linarith only[bad,en,g0,ii,iv,ki,mov,pee,vz75,zz1]
        .linarith only[mov,pee,vt75,zz0,zz2]
        .linarith only[bad,en,g0,ii,iv,lo,mov,pee,vz75,zz1]
        .linarith only[bad,en,g0,ii,iv,lo,mov,pee,vz75,zz1]
        .linarith only[mov,pee,vt75,zz0,zz2]
     .linarith only[bad,en,g0,iv,ki,lo,pee,so,zz1,zz3]
    .obtain vz75|vz75:=vz75
     .linarith only[bad,en,g0,ki,lo,pee,so,vz75,zz1]
     .obtain vt75|vt75|vt75:=vt75
      .linarith only[bad,en,g0,ki,lo,pee,so,vt75,zz1]
      .linarith only[bad,en,g0,ii,iv,lo,pee,so,vt75,zz2]
      .obtain mov|mov|mov|mov|mov:=mov
       .linarith only[bad,en,g0,ii,iv,ki,mov,pee,vz75,zz1]
       .linarith only[bad,g0,ii,iv,lo,mov,so,vt75,zz0]
       .linarith only[bad,en,g0,ii,iv,lo,mov,pee,so,zz2]
       .linarith only[bad,en,g0,ii,iv,lo,mov,pee,so,zz2]
       .linarith only[bad,en,g0,ii,iv,lo,mov,pee,so,zz2]
  .obtain zz1|zz1:=lt_or_ge pe (0:ℤ)
   .linarith only[eu,pee,rn,zz1]
   .obtain zz2|zz2:=lt_or_ge pe (2:ℤ)
    .obtain nd75|nd75:=nd75
     .obtain zero75|zero75:=zero75
      .obtain mov|mov|mov|mov|mov:=mov
       .linarith only[bad,g0,ii,ki,mov,nd75,pee,so,zz0,zz1]
       .linarith only[bad,eu,g0,ii,ki,lo,mov,nd75,zero75]
       .linarith only[bad,g0,ii,lo,mov,nd75,pee,wi,zz0,zz1]
       .linarith only[bad,g0,ii,lo,mov,nd75,pee,wi,zz0,zz1]
       .linarith only[eu,ki,mov,nd75,pee,vn,zero75,zz2]
      .obtain mov|mov|mov|mov|mov:=mov
       .linarith only[bad,g0,ii,ki,mov,nd75,pee,so,zz0,zz1]
       .linarith only[bad,eu,g0,ii,ki,lo,mov,nd75,zero75]
       .linarith only[bad,g0,ii,lo,mov,nd75,pee,wi,zz0,zz1]
       .linarith only[bad,g0,ii,lo,mov,nd75,pee,wi,zz0,zz1]
       .linarith only[eu,mov,pee,zero75,zz2]
     .linarith only[nd75,zz0]
    .obtain nd75|nd75:=nd75
     .linarith only[bad,g0,ii,ki,lo,nd75,pee,so,zz0,zz2]
     .linarith only[nd75,zz0]
 have gp:0<g:=by clear * - ge;omega
 have upp:32<=g:=by clear * - gp pge;omega
 have ve75:v<=0 \/ e=1:=by clear * - ii iv ve;omega
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .suffices answer:0<=60*k+60*r-29*e-12*w-58*g+72*i-240*v+60*(4*D) by
   simp only[ueU.value,longRate77x9x196,power75,if_pos gp]
   linarith only[answer]
  by_contra! hn
  have bad:0<=-1-(60*k+60*r-29*e-12*w-58*g+72*i-240*v+60*(4*D)):=by clear * - hn;omega
  obtain far|far:=far
  .linarith only[bad,eu,far,gr,ii,iv,lo,so,upp]
  .linarith only[bad,eu,far,ii,iv,ki,lo,so,upp]
 .have vr75:v<=0 \/ 2<=r:=by clear * - ii iv vr;omega
  have dn75:0<=D:=by clear * - mov kn;omega
  let gd43:=8*pg-D
  have gde43:4*gd43=g-4*D:=by unfold gd43;clear * - pge;omega
  let gap43:=pe-2*gd43
  have eq43:2*gap43=r-g+4*D-e:=by unfold gap43;clear * - pee gde43;omega
  suffices answer:0<=60*k+60*r-29*e-12*w-58*g+72*i-240*v+60*(4*D) by
   simp only[ueU.value,longRate77x9x196,power75,if_pos gp]
   linarith only[answer]
  by_contra! hn
  have bad:0<=-1-(60*k+60*r-29*e-12*w-58*g+72*i-240*v+60*(4*D)):=by clear * - hn;omega
  obtain zz0|zz0:=lt_or_ge i (1:ℤ)
  .obtain zz1|zz1:=lt_or_ge v (1:ℤ)
   .linarith only[bad,eu,kn,lg,rn,so,upp,zz0,zz1]
   .obtain zz2|zz2:=lt_or_ge gap43 (0:ℤ)
    .linarith only[eq43,eu,lg,zz0,zz2]
    .obtain zz3|zz3:=lt_or_ge gd43 (1:ℤ)
     .obtain vr75|vr75:=vr75
      .linarith only[vr75,zz1]
      .linarith only[bad,eu,gde43,ii,iv,kn,so,upp,vr75,zz3]
     .obtain ve75|ve75:=ve75
      .linarith only[ve75,zz1]
      .linarith only[bad,eq43,gde43,ii,iv,kn,so,upp,ve75,zz2,zz3]
  .obtain zz1|zz1:=lt_or_ge gd43 (1:ℤ)
   .linarith only[bad,eu,gde43,iv,kn,rn,so,upp,zz0,zz1]
   .linarith only[bad,eu,gde43,iv,kn,lg,so,upp,zz0,zz1]
 .have va75:v<=0 \/ a=1:=by clear * - ii iv va;omega
  let half75:=pt/2
  have odd75:0<=D \/ pt=2*half75+1:=by
   by_cases hd:0<=D
   .exact Or.inl hd
   obtain ⟨zz75,hz75⟩:=(ng (by omega)).2
   unfold half75;clear * - hz75 pte;omega
  suffices answer:0<=60*k+60*r-29*e-12*w-58*g+72*i-240*v+60*(4*D) by
   simp only[ueU.value,longRate77x9x196,power75,if_pos gp]
   linarith only[answer]
  by_contra! hn
  have bad:0<=-1-(60*k+60*r-29*e-12*w-58*g+72*i-240*v+60*(4*D)):=by clear * - hn;omega
  obtain zz0|zz0:=lt_or_ge pe (13:ℤ)
  .obtain zz1|zz1:=lt_or_ge D (0:ℤ)
   .obtain zz2|zz2:=lt_or_ge pt (10:ℤ)
    .obtain zz3|zz3:=lt_or_ge pe (12:ℤ)
     .linarith only[an,eu,iv,pee,pte,so,upp,vn,wm,zz2,zz3]
     .obtain va75|va75:=va75
      .linarith only[an,bad,eu,iv,lo,pee,pte,so,va75,wm,zz2,zz3]
      .linarith only[bad,eu,iv,lo,pee,pte,so,upp,va75,wm,zz0,zz2]
    .obtain zz3|zz3:=lt_or_ge pe (12:ℤ)
     .obtain zz4|zz4:=lt_or_ge half75 (5:ℤ)
      .obtain odd75|odd75:=odd75
       .linarith only[odd75,zz1]
       .linarith only[odd75,zz2,zz4]
      .obtain zz5|zz5:=lt_or_ge k (22:ℤ)
       .obtain zz6|zz6:=lt_or_ge pe (11:ℤ)
        .obtain odd75|odd75:=odd75
         .linarith only[odd75,zz1]
         .linarith only[eu,iv,odd75,pee,pte,vn,wv,zz4,zz5,zz6]
        .obtain zz7|zz7:=lt_or_ge pg (2:ℤ)
         .obtain odd75|odd75:=odd75
          .linarith only[odd75,zz1]
          .linarith only[bad,en,iv,lo,odd75,pee,pge,pte,so,zz4,zz5,zz6,zz7]
         .linarith only[an,eu,iv,pee,pge,so,vn,wm,zz3,zz5,zz7]
       .obtain zz6|zz6:=lt_or_ge pt (12:ℤ)
        .obtain zz7|zz7:=lt_or_ge pg (2:ℤ)
         .obtain zz8|zz8:=lt_or_ge v (1:ℤ)
          .obtain odd75|odd75:=odd75
           .linarith only[odd75,zz1]
           .linarith only[bad,eu,lo,odd75,pge,pte,wp,wv,zz4,zz7,zz8]
          .obtain odd75|odd75:=odd75
           .linarith only[odd75,zz1]
           .linarith only[bad,eu,lo,odd75,pee,pge,pte,wv,zz3,zz4,zz7,zz8]
         .linarith only[an,eu,iv,pee,pge,vn,wm,wv,zz3,zz7]
        .linarith only[an,bad,eu,iv,lo,pee,pte,vn,wm,wv,zz3,zz6]
     .obtain zz4|zz4:=lt_or_ge k (25:ℤ)
      .obtain zz5|zz5:=lt_or_ge pt (13:ℤ)
       .obtain zz6|zz6:=lt_or_ge k (24:ℤ)
        .obtain zz7|zz7:=lt_or_ge pt (12:ℤ)
         .obtain zz8|zz8:=lt_or_ge pg (2:ℤ)
          .obtain ve75|ve75:=ve75
           .linarith only[an,bad,en,iv,lo,pee,pge,so,ve75,wm,zz3,zz8]
           .linarith only[bad,ii,iv,lo,pee,pge,pte,so,ve75,zz2,zz3,zz8]
          .linarith only[an,eu,iv,pee,pge,so,vn,wm,zz0,zz6,zz8]
         .obtain zz8|zz8:=lt_or_ge half75 (6:ℤ)
          .obtain odd75|odd75:=odd75
           .linarith only[odd75,zz1]
           .linarith only[odd75,zz7,zz8]
          .obtain odd75|odd75:=odd75
           .linarith only[odd75,zz1]
           .linarith only[odd75,zz5,zz8]
        .obtain zz7|zz7:=lt_or_ge i (1:ℤ)
         .obtain zz8|zz8:=lt_or_ge pt (12:ℤ)
          .obtain zz9|zz9:=lt_or_ge v (1:ℤ)
           .linarith only[an,bad,eu,ii,lo,pee,pte,wm,zz0,zz6,zz8,zz9]
           .obtain zz10|zz10:=lt_or_ge pt (11:ℤ)
            .linarith only[an,bad,eu,ii,iv,lo,pee,pte,wm,zz0,zz10,zz6]
            .obtain ve75|ve75:=ve75
             .linarith only[ve75,zz9]
             .linarith only[pee,pte,so,ve75,zz10,zz3,zz4,zz7,zz9]
          .obtain zz9|zz9:=lt_or_ge half75 (6:ℤ)
           .obtain odd75|odd75:=odd75
            .linarith only[odd75,zz1]
            .linarith only[odd75,zz8,zz9]
           .obtain odd75|odd75:=odd75
            .linarith only[odd75,zz1]
            .linarith only[odd75,zz5,zz9]
         .linarith only[an,bad,eu,iv,lo,pee,pte,wm,zz0,zz5,zz6,zz7]
       .linarith only[en,iv,pee,pte,so,vn,zz3,zz4,zz5]
      .obtain zz5|zz5:=lt_or_ge i (1:ℤ)
       .obtain zz6|zz6:=lt_or_ge pt (13:ℤ)
        .obtain zz7|zz7:=lt_or_ge v (1:ℤ)
         .linarith only[an,bad,eu,ii,lo,pee,pte,wm,zz0,zz4,zz6,zz7]
         .obtain zz8|zz8:=lt_or_ge pt (12:ℤ)
          .obtain zz9|zz9:=lt_or_ge pg (2:ℤ)
           .linarith only[bad,en,ii,iv,lo,pee,pge,pte,zz3,zz4,zz8,zz9]
           .linarith only[an,eu,pee,pge,pte,wm,zz0,zz4,zz8,zz9]
          .linarith only[an,bad,eu,lo,pee,pte,wm,wv,zz0,zz5,zz7,zz8]
        .linarith only[an,bad,eu,lo,pee,pte,vn,wm,wv,zz0,zz5,zz6]
       .obtain zz6|zz6:=lt_or_ge k (26:ℤ)
        .obtain zz7|zz7:=lt_or_ge pt (13:ℤ)
         .linarith only[an,bad,eu,iv,lo,pee,pte,wm,zz0,zz4,zz5,zz7]
         .linarith only[eu,iv,pee,pte,vn,wv,zz0,zz6,zz7]
        .linarith only[an,bad,eu,iv,lo,pee,wm,wv,zz0,zz5,zz6]
   .linarith only[an,bad,eu,ii,iv,so,upp,wm,wv,zz1]
  .obtain zz1|zz1:=lt_or_ge k (24:ℤ)
   .obtain va75|va75:=va75
    .linarith only[an,bad,en,iv,lo,pee,so,va75,wm,zz0,zz1]
    .linarith only[bad,en,ii,iv,lo,pee,so,va75,wm,zz0,zz1]
   .obtain zz2|zz2:=lt_or_ge i (1:ℤ)
    .obtain zz3|zz3:=lt_or_ge pt (11:ℤ)
     .obtain va75|va75:=va75
      .linarith only[an,bad,eu,ii,lo,pte,so,va75,wm,zz1,zz3]
      .linarith only[bad,eu,ii,iv,lo,pte,so,va75,wm,zz1,zz3]
     .obtain zz4|zz4:=lt_or_ge v (1:ℤ)
      .obtain zz5|zz5:=lt_or_ge k (26:ℤ)
       .linarith only[an,bad,en,lo,pee,so,wm,zz0,zz2,zz4,zz5]
       .obtain zz6|zz6:=lt_or_ge pg (2:ℤ)
        .linarith only[bad,en,ii,lo,pee,pge,so,zz0,zz1,zz4,zz6]
        .linarith only[an,bad,eu,lo,pge,so,wm,wv,zz2,zz4,zz6]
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
                 .obtain zz16|zz16:=lt_or_ge half75 (6:ℤ)
                  .obtain zz17|zz17:=lt_or_ge pe (14:ℤ)
                   .obtain zz18|zz18:=lt_or_ge pg (2:ℤ)
                    .linarith only[bad,en,ii,iv,lo,pee,pge,so,zz0,zz1,zz18]
                    .linarith only[an,eu,pee,pge,so,wm,zz14,zz17,zz18,zz2,zz4]
                   .obtain odd75|odd75:=odd75
                    .linarith only[odd75,zz15]
                    .obtain va75|va75:=va75
                     .linarith only[va75,zz4]
                     .linarith only[bad,eu,ii,iv,lo,odd75,pee,pte,so,va75,wm,zz16,zz17]
                  .obtain odd75|odd75:=odd75
                   .linarith only[odd75,zz15]
                   .linarith only[odd75,zz13,zz16]
                 .linarith only[an,bad,eu,ii,iv,pee,pte,so,wm,zz0,zz13,zz15]
                .linarith only[an,bad,eu,ii,iv,lo,pte,so,wm,zz13,zz14]
               .obtain zz14|zz14:=lt_or_ge pe (14:ℤ)
                .linarith only[eu,pee,pte,wv,zz12,zz13,zz14,zz2,zz4]
                .obtain ve75|ve75:=ve75
                 .linarith only[ve75,zz4]
                 .linarith only[pee,pte,so,ve75,zz12,zz13,zz14,zz2,zz4]
              .obtain va75|va75:=va75
               .linarith only[va75,zz4]
               .linarith only[bad,eu,ii,iv,lo,pee,pte,va75,wm,zz10,zz11,zz12]
             .linarith only[an,bad,eu,lo,pee,pte,wm,wv,zz10,zz11,zz2,zz4]
            .obtain zz11|zz11:=lt_or_ge k (31:ℤ)
             .obtain zz12|zz12:=lt_or_ge D (0:ℤ)
              .obtain zz13|zz13:=lt_or_ge pt (14:ℤ)
               .obtain va75|va75:=va75
                .linarith only[va75,zz4]
                .linarith only[bad,eu,ii,iv,lo,pee,pte,so,va75,wm,zz10,zz13]
               .obtain ve75|ve75:=ve75
                .linarith only[ve75,zz4]
                .linarith only[pee,pte,so,ve75,zz10,zz11,zz13,zz2,zz4]
              .linarith only[an,bad,en,ii,iv,pee,so,wm,zz10,zz11,zz12]
             .linarith only[an,bad,eu,ii,iv,lo,pee,pte,wm,zz11,zz8,zz9]
           .linarith only[an,bad,eu,lo,pee,pte,wm,wv,zz2,zz4,zz8,zz9]
          .obtain zz9|zz9:=lt_or_ge k (33:ℤ)
           .obtain va75|va75:=va75
            .linarith only[va75,zz4]
            .linarith only[bad,en,ii,iv,lo,pee,so,va75,wm,zz8,zz9]
           .linarith only[an,bad,eu,ii,iv,lo,pee,pte,wm,zz6,zz7,zz9]
         .linarith only[an,bad,eu,lo,pee,pte,wm,wv,zz2,zz4,zz6,zz7]
        .obtain va75|va75:=va75
         .linarith only[va75,zz4]
         .linarith only[bad,eu,ii,iv,lo,pee,pte,so,va75,wm,zz5,zz6]
       .obtain va75|va75:=va75
        .linarith only[va75,zz4]
        .linarith only[bad,eu,ii,iv,lo,pte,so,va75,wm,wv,zz5]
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
              .obtain zz13|zz13:=lt_or_ge half75 (6:ℤ)
               .obtain odd75|odd75:=odd75
                .linarith only[an,bad,en,iv,odd75,pee,so,wm,zz0,zz11,zz2]
                .linarith only[an,bad,eu,iv,lo,odd75,pee,pte,wm,zz1,zz10,zz13,zz2]
               .obtain odd75|odd75:=odd75
                .linarith only[an,bad,eu,iv,odd75,pee,pte,wm,zz1,zz10,zz12,zz2]
                .linarith only[odd75,zz12,zz13]
              .obtain zz13|zz13:=lt_or_ge D (0:ℤ)
               .obtain zz14|zz14:=lt_or_ge pg (2:ℤ)
                .linarith only[bad,en,ii,iv,lo,pee,pge,so,zz0,zz1,zz14,zz2]
                .linarith only[an,iv,pge,pte,so,vn,wm,zz11,zz12,zz14]
               .linarith only[an,bad,iv,pee,pte,so,wm,zz0,zz11,zz13,zz2,zz9]
             .linarith only[an,bad,eu,iv,lo,pee,pte,wm,zz10,zz11,zz2,zz9]
            .linarith only[an,bad,eu,iv,lo,pee,pte,so,wm,zz10,zz2,zz9]
           .obtain zz10|zz10:=lt_or_ge half75 (7:ℤ)
            .obtain odd75|odd75:=odd75
             .linarith only[an,bad,eu,iv,odd75,pee,pte,so,wm,zz0,zz2,zz7]
             .linarith only[odd75,zz10,zz9]
            .obtain odd75|odd75:=odd75
             .linarith only[an,bad,eu,iv,odd75,pee,pte,so,wm,zz0,zz2,zz7]
             .linarith only[odd75,zz10,zz7]
          .linarith only[an,bad,eu,iv,lo,pte,so,wm,zz2,zz7,zz8]
         .linarith only[an,bad,eu,iv,lo,pee,pte,vn,wm,wv,zz6,zz7]
        .obtain zz7|zz7:=lt_or_ge k (30:ℤ)
         .linarith only[an,bad,en,iv,lo,pee,so,wm,zz2,zz6,zz7]
         .linarith only[an,bad,eu,iv,lo,pee,pte,wm,zz2,zz4,zz5,zz7]
       .linarith only[an,bad,eu,iv,lo,pee,pte,vn,wm,wv,zz4,zz5]
      .linarith only[an,bad,eu,iv,lo,pee,pte,so,wm,zz2,zz3,zz4]
     .linarith only[an,bad,eu,iv,lo,pte,so,wm,wv,zz2,zz3]
def longRate77x9x349 : ueU := ⟨12,12,-24,-2,-12,14,-40,12,33⟩
theorem longRate77x9x349good {j l:ℕ} (lj:l+3<=j) (hl:l=6) : longRate77x9x349.Good72 0 j l := by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 have power75:(2:ℤ)^l=64:=by rw[hl];decide
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so₀⟩:=ft.st
 have so:4*v-3*i<=2*k-w:=by clear * - so₀ bn;omega
 simp only[power75,cond_true] at lo gg tt ng cs
 have mov:0<=D \/ k-r+w<= -3*64 \/ 3*64<=k-r+w \/ k-r+w=64 \/ k-r+w= -64:=by
  by_cases hd:0<=D
  .exact Or.inl hd
  exact Or.inr (ng (by omega)).1
 obtain ⟨pg,pge⟩:=gg
 obtain ⟨pt,pte⟩:=tt
 obtain ⟨pe,pee⟩:=Int.dvd_of_emod_eq_zero er
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .have zero75:0<=w \/ -w<=k:=by clear * - zero;omega
  have vz75:v<=0 \/ 2<=r /\ w<=0:=by clear * - z3 ii iv;omega
  have vt75:v<=0 \/ 0<=w \/ 1-w<=k:=by clear * - z3 ii iv;omega
  have nd:=node g0
  have nd75:i+v<=0 \/ e=0:=by clear * - nd ii vn iv;omega
  have sh:=sharp g0
  have sh75:r<=0 \/ 2<=r \/ w<=0 \/ 2<=w \/ k<=1:=by clear * - sh;omega
  have gp:¬0<g:=by clear * - g0;omega
  suffices answer:0<=12*k+12*r-24*e-2*w-12*g+14*i-40*v+12*(64*D)+33*0 by
   simp only[ueU.value,longRate77x9x349,power75,if_neg gp]
   linarith only[answer]
  by_contra! hn
  have bad:0<=-1-(12*k+12*r-24*e-2*w-12*g+14*i-40*v+12*(64*D)+33*0):=by clear * - hn;omega
  obtain zz0|zz0:=lt_or_ge e (1:ℤ)
  .obtain zz1|zz1:=lt_or_ge pe (32:ℤ)
   .obtain vz75|vz75:=vz75
    .obtain zero75|zero75:=zero75
     .obtain mov|mov|mov|mov|mov:=mov
      .linarith only[bad,g0,ki,mov,rn,so,vz75,zz0]
      .linarith only[iv,ki,mov,pee,vn,zero75,zz0,zz1]
      .linarith only[bad,g0,lo,mov,rn,vz75,wi,zz0]
      .linarith only[bad,g0,lo,mov,rn,vz75,wi,zz0]
      .linarith only[iv,ki,mov,pee,vn,zero75,zz0,zz1]
     .obtain mov|mov|mov|mov|mov:=mov
      .linarith only[bad,g0,ki,mov,rn,so,vz75,zz0]
      .linarith only[bad,g0,ki,lo,mov,vz75,zero75,zz0]
      .linarith only[bad,g0,lo,mov,rn,vz75,wi,zz0]
      .linarith only[bad,g0,lo,mov,rn,vz75,wi,zz0]
      .linarith only[bad,g0,ki,lo,mov,vz75,zero75,zz0]
    .obtain zero75|zero75:=zero75
     .obtain mov|mov|mov|mov|mov:=mov
      .linarith only[bad,g0,ii,iv,mov,so,vz75,zero75,zz0]
      .linarith only[bad,g0,iv,lo,mov,so,vn,zero75,zz0]
      .linarith only[bad,g0,ii,iv,lo,mov,vz75,zz0]
      .linarith only[bad,g0,ii,iv,lo,mov,vz75,zz0]
      .linarith only[iv,ki,mov,pee,vn,zero75,zz0,zz1]
     .obtain mov|mov|mov|mov|mov:=mov
      .linarith only[bad,g0,ii,iv,mov,so,vz75,zero75,zz0]
      .linarith only[bad,g0,ii,iv,lo,mov,so,zero75,zz0]
      .linarith only[bad,g0,ii,iv,lo,mov,vz75,zz0]
      .linarith only[bad,g0,ii,iv,lo,mov,vz75,zz0]
      .linarith only[mov,pee,zero75,zz0,zz1]
   .obtain zz2|zz2:=lt_or_ge pe (33:ℤ)
    .obtain zz3|zz3:=lt_or_ge i (1:ℤ)
     .obtain mov|mov|mov|mov|mov:=mov
      .linarith only[bad,g0,ii,iv,ki,mov,pee,so,zz0,zz1]
      .linarith only[bad,g0,ii,iv,ki,lo,mov,pee,zz0,zz1]
      .linarith only[bad,g0,ii,iv,lo,mov,pee,so,zz0,zz1]
      .linarith only[bad,g0,ii,iv,lo,mov,pee,so,zz0,zz1]
      .obtain vt75|vt75|vt75:=vt75
       .linarith only[bad,g0,lo,mov,pee,so,vt75,zz0,zz1]
       .linarith only[bad,g0,lo,mov,pee,so,vt75,zz0,zz1,zz3]
       .linarith only[mov,pee,vt75,zz0,zz2]
     .linarith only[bad,g0,iv,ki,lo,pee,so,zz0,zz1,zz3]
    .obtain mov|mov|mov|mov|mov:=mov
     .linarith only[bad,g0,ii,iv,ki,mov,pee,so,zz0,zz1]
     .linarith only[bad,g0,ii,iv,ki,lo,mov,pee,zz0,zz2]
     .linarith only[bad,g0,ii,iv,lo,mov,pee,so,zz0,zz2]
     .linarith only[bad,g0,ii,iv,lo,mov,pee,so,zz0,zz2]
     .linarith only[bad,g0,ii,iv,lo,mov,pee,so,zz0,zz2]
  .obtain zz1|zz1:=lt_or_ge pe (32:ℤ)
   .obtain zz2|zz2:=lt_or_ge pe (0:ℤ)
    .linarith only[eu,pee,rn,zz2]
    .obtain zz3|zz3:=lt_or_ge pe (1:ℤ)
     .obtain zz4|zz4:=lt_or_ge k (1:ℤ)
      .obtain zz5|zz5:=lt_or_ge D (1:ℤ)
       .obtain zz6|zz6:=lt_or_ge pt (0:ℤ)
        .obtain zero75|zero75:=zero75
         .linarith only[eu,iv,ki,pee,pte,vn,zero75,zz3,zz6]
         .linarith only[eu,pee,pte,zero75,zz3,zz6]
        .obtain nd75|nd75:=nd75
         .linarith only[nd75,pee,pte,so,vn,zz0,zz2,zz4,zz6]
         .linarith only[nd75,zz0]
       .linarith only[bad,eu,g0,ii,iv,ki,pee,so,zz2,zz5]
      .obtain zz5|zz5:=lt_or_ge D (1:ℤ)
       .obtain zz6|zz6:=lt_or_ge pt (1:ℤ)
        .obtain vz75|vz75:=vz75
         .obtain zl|zl:=zl
          .linarith only[bad,eu,g0,ii,pee,pte,vz75,zl,zz2,zz4,zz6]
          .obtain zero75|zero75:=zero75
           .linarith only[bad,eu,g0,ii,vz75,zero75,zl,zz4]
           .obtain mov|mov|mov|mov|mov:=mov
            .linarith only[bad,eu,g0,ii,mov,pee,pte,vz75,zz2,zz4,zz6]
            .linarith only[eu,mov,pee,zero75,zz3]
            .linarith only[mov,pte,zz6]
            .linarith only[mov,pte,zz6]
            .linarith only[eu,mov,pee,zero75,zz3]
         .linarith only[eu,pee,vz75,zz3]
        .obtain nd75|nd75:=nd75
         .obtain sh75|sh75|sh75|sh75|sh75:=sh75
          .linarith only[pee,sh75,zz0,zz2]
          .linarith only[eu,pee,sh75,zz3]
          .linarith only[bad,g0,ii,lo,nd75,pee,pte,sh75,zz2,zz6]
          .linarith only[eu,nd75,pee,sh75,vn,wi,zz3]
          .linarith only[nd75,pte,sh75,vn,wi,zz6]
         .linarith only[nd75,zz0]
       .linarith only[bad,eu,g0,ii,iv,pee,wi,zz2,zz4,zz5]
     .obtain nd75|nd75:=nd75
      .obtain zl|zl:=zl
       .linarith only[bad,eu,g0,ii,nd75,pee,wi,zl,zz3]
       .obtain zero75|zero75:=zero75
        .obtain mov|mov|mov|mov|mov:=mov
         .linarith only[bad,eu,g0,ii,ki,mov,nd75,pee,so,zz3]
         .linarith only[bad,eu,g0,ii,ki,lo,mov,nd75,zero75]
         .linarith only[bad,eu,g0,ii,lo,mov,nd75,pee,wi,zz3]
         .linarith only[bad,eu,g0,ii,lo,mov,nd75,pee,wi,zz3]
         .linarith only[eu,ki,mov,nd75,pee,vn,zero75,zz1]
        .obtain mov|mov|mov|mov|mov:=mov
         .linarith only[bad,eu,g0,ii,ki,mov,nd75,pee,wi,zz3]
         .linarith only[eu,mov,pee,zero75,zz1]
         .linarith only[bad,eu,g0,ii,lo,mov,nd75,pee,wi,zz3]
         .linarith only[bad,eu,g0,ii,lo,mov,nd75,pee,wi,zz3]
         .linarith only[eu,mov,pee,zero75,zz1]
      .linarith only[nd75,zz0]
   .obtain zz2|zz2:=lt_or_ge k (1:ℤ)
    .obtain nd75|nd75:=nd75
     .obtain mov|mov|mov|mov|mov:=mov
      .linarith only[bad,eu,g0,ii,ki,mov,nd75,pee,so,zz1]
      .linarith only[bad,eu,g0,ii,ki,lo,mov,nd75,pee,zz1]
      .linarith only[mov,nd75,vn,wi,zz2]
      .linarith only[mov,nd75,vn,wi,zz2]
      .linarith only[mov,nd75,pee,so,vn,zz0,zz1,zz2]
     .linarith only[nd75,zz0]
    .obtain nd75|nd75:=nd75
     .obtain mov|mov|mov|mov|mov:=mov
      .linarith only[bad,eu,g0,ii,ki,mov,nd75,pee,so,zz0,zz1]
      .linarith only[bad,eu,g0,ii,lo,mov,nd75,pee,zz1,zz2]
      .linarith only[bad,eu,g0,ii,lo,mov,nd75,pee,so,zz1]
      .linarith only[bad,eu,g0,ii,lo,mov,nd75,pee,so,zz1]
      .linarith only[bad,eu,g0,ii,lo,mov,nd75,pee,zz1,zz2]
     .linarith only[nd75,zz0]
 have gp:0<g:=by clear * - ge;omega
 have upp:512<=g:=by clear * - gp pge;omega
 have ve75:v<=0 \/ e=1:=by clear * - ii iv ve;omega
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .suffices answer:0<=12*k+12*r-24*e-2*w-12*g+14*i-40*v+12*(64*D)+33*e by
   simp only[ueU.value,longRate77x9x349,power75,if_pos gp]
   linarith only[answer]
  by_contra! hn
  have bad:0<=-1-(12*k+12*r-24*e-2*w-12*g+14*i-40*v+12*(64*D)+33*e):=by clear * - hn;omega
  obtain far|far:=far
  .linarith only[bad,en,far,gr,ii,iv,lo,so,upp]
  .linarith only[bad,en,far,ii,iv,ki,lo,so,upp]
 .have vr75:v<=0 \/ 2<=r:=by clear * - ii iv vr;omega
  have dn75:0<=D:=by clear * - mov kn;omega
  let gd43:=8*pg-D
  have gde43:64*gd43=g-64*D:=by unfold gd43;clear * - pge;omega
  let gap43:=pe-32*gd43
  have eq43:2*gap43=r-g+64*D-e:=by unfold gap43;clear * - pee gde43;omega
  suffices answer:0<=12*k+12*r-24*e-2*w-12*g+14*i-40*v+12*(64*D)+33*e by
   simp only[ueU.value,longRate77x9x349,power75,if_pos gp]
   linarith only[answer]
  by_contra! hn
  have bad:0<=-1-(12*k+12*r-24*e-2*w-12*g+14*i-40*v+12*(64*D)+33*e):=by clear * - hn;omega
  obtain zz0|zz0:=lt_or_ge i (1:ℤ)
  .obtain zz1|zz1:=lt_or_ge v (1:ℤ)
   .linarith only[bad,en,kn,lg,rn,so,zz0,zz1]
   .obtain zz2|zz2:=lt_or_ge gap43 (0:ℤ)
    .linarith only[eq43,eu,lg,zz0,zz2]
    .obtain ve75|ve75:=ve75
     .linarith only[ve75,zz1]
     .linarith only[bad,eq43,ii,iv,kn,rn,so,ve75,zz2]
  .obtain zz1|zz1:=lt_or_ge gap43 (0:ℤ)
   .obtain zz2|zz2:=lt_or_ge gd43 (1:ℤ)
    .linarith only[eq43,eu,gde43,rn,zz1,zz2]
    .linarith only[bad,en,gde43,iv,kn,lg,so,zz0,zz2]
   .linarith only[bad,en,eq43,iv,kn,rn,so,zz0,zz1]
 .have va75:v<=0 \/ a=1:=by clear * - ii iv va;omega
  let half75:=pt/2
  have odd75:0<=D \/ pt=2*half75+1:=by
   by_cases hd:0<=D
   .exact Or.inl hd
   obtain ⟨zz75,hz75⟩:=(ng (by omega)).2
   unfold half75;clear * - hz75 pte;omega
  suffices answer:0<=12*k+12*r-24*e-2*w-12*g+14*i-40*v+12*(64*D)+33*e by
   simp only[ueU.value,longRate77x9x349,power75,if_pos gp]
   linarith only[answer]
  by_contra! hn
  have bad:0<=-1-(12*k+12*r-24*e-2*w-12*g+14*i-40*v+12*(64*D)+33*e):=by clear * - hn;omega
  obtain zz0|zz0:=lt_or_ge pe (176:ℤ)
  .obtain zz1|zz1:=lt_or_ge D (0:ℤ)
   .obtain zz2|zz2:=lt_or_ge pt (11:ℤ)
    .linarith only[an,eu,iv,pee,pte,so,upp,vn,wm,zz0,zz2]
    .obtain zz3|zz3:=lt_or_ge pg (2:ℤ)
     .linarith only[bad,en,lo,pge,pte,vn,wp,wv,zz2,zz3]
     .linarith only[an,eu,iv,pee,pge,vn,wm,wv,zz0,zz3]
   .linarith only[an,bad,en,iv,so,upp,vn,wm,wv,zz1]
  .obtain zz1|zz1:=lt_or_ge D (0:ℤ)
   .obtain zz2|zz2:=lt_or_ge pt (12:ℤ)
    .obtain zz3|zz3:=lt_or_ge k (352:ℤ)
     .obtain zz4|zz4:=lt_or_ge pt (11:ℤ)
      .linarith only[an,bad,en,ii,iv,lo,pte,so,upp,wm,zz4]
      .obtain zz5|zz5:=lt_or_ge pg (2:ℤ)
       .linarith only[an,en,iv,pge,pte,vn,wm,wp,zz3,zz4,zz5]
       .linarith only[an,iv,pge,pte,so,vn,wm,zz3,zz4,zz5]
     .obtain zz4|zz4:=lt_or_ge pe (178:ℤ)
      .obtain zz5|zz5:=lt_or_ge pg (2:ℤ)
       .linarith only[bad,en,ii,iv,lo,pee,pge,pte,zz0,zz2,zz3,zz5]
       .linarith only[an,eu,iv,pee,pge,pte,so,vn,wm,zz2,zz4,zz5]
      .obtain zz5|zz5:=lt_or_ge pe (184:ℤ)
       .obtain zz6|zz6:=lt_or_ge k (356:ℤ)
        .obtain zz7|zz7:=lt_or_ge pt (11:ℤ)
         .linarith only[an,eu,pee,pte,upp,wm,zz3,zz5,zz7]
         .obtain zz8|zz8:=lt_or_ge pe (182:ℤ)
          .obtain zz9|zz9:=lt_or_ge pg (2:ℤ)
           .linarith only[bad,en,ii,iv,lo,pee,pge,pte,zz2,zz3,zz4,zz9]
           .linarith only[an,iv,pge,pte,so,vn,wm,zz6,zz7,zz9]
          .obtain zz9|zz9:=lt_or_ge pg (2:ℤ)
           .linarith only[bad,en,ii,iv,lo,pee,pge,pte,zz2,zz3,zz8,zz9]
           .linarith only[an,iv,pge,pte,so,vn,wm,zz6,zz7,zz9]
        .obtain zz7|zz7:=lt_or_ge i (1:ℤ)
         .obtain zz8|zz8:=lt_or_ge pe (183:ℤ)
          .obtain zz9|zz9:=lt_or_ge pg (2:ℤ)
           .linarith only[an,bad,en,ii,iv,lo,pge,pte,wm,zz2,zz6,zz9]
           .linarith only[an,eu,pee,pge,pte,so,vn,wm,zz2,zz7,zz8,zz9]
          .obtain ve75|ve75:=ve75
           .linarith only[an,bad,en,lo,pee,pte,so,ve75,wm,zz2,zz7,zz8]
           .linarith only[an,bad,ii,iv,lo,pee,pte,so,ve75,wm,zz2,zz8]
         .linarith only[an,bad,en,iv,lo,pee,pte,wm,zz2,zz5,zz6,zz7]
       .obtain ve75|ve75:=ve75
        .linarith only[an,bad,en,iv,lo,pee,pte,so,ve75,wm,zz2,zz5]
        .linarith only[an,bad,ii,iv,lo,pee,pte,so,ve75,wm,zz2,zz5]
    .obtain zz3|zz3:=lt_or_ge e (1:ℤ)
     .obtain zz4|zz4:=lt_or_ge half75 (6:ℤ)
      .obtain odd75|odd75:=odd75
       .linarith only[odd75,zz1]
       .linarith only[odd75,zz2,zz4]
      .obtain odd75|odd75:=odd75
       .linarith only[odd75,zz1]
       .linarith only[an,bad,en,iv,lo,odd75,pte,so,vn,wm,wv,zz4]
     .linarith only[an,bad,iv,lo,pte,so,vn,wm,wv,zz2,zz3]
   .linarith only[an,bad,en,iv,so,upp,vn,wm,wv,zz1]
def longRate77x9x463 : ueU := ⟨45,45,-36,-9,-45,119,-125,45,0⟩
theorem longRate77x9x463good {j l:ℕ} (lj:l+3<=j) (hl:l=1) : longRate77x9x463.Good72 0 j l := by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 have power75:(2:ℤ)^l=2:=by rw[hl];decide
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so₀⟩:=ft.st
 have so:4*v-3*i<=2*k-w:=by clear * - so₀ bn;omega
 simp only[power75,cond_true] at lo gg tt ng cs
 have mov:0<=D \/ k-r+w<= -3*2 \/ 3*2<=k-r+w \/ k-r+w=2 \/ k-r+w= -2:=by
  by_cases hd:0<=D
  .exact Or.inl hd
  exact Or.inr (ng (by omega)).1
 obtain ⟨pg,pge⟩:=gg
 obtain ⟨pt,pte⟩:=tt
 obtain ⟨pe,pee⟩:=Int.dvd_of_emod_eq_zero er
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .have zero75:0<=w \/ -w<=k:=by clear * - zero;omega
  have vz75:v<=0 \/ 2<=r /\ w<=0:=by clear * - z3 ii iv;omega
  have vt75:v<=0 \/ 0<=w \/ 1-w<=k:=by clear * - z3 ii iv;omega
  have nd:=node g0
  have nd75:i+v<=0 \/ e=0:=by clear * - nd ii vn iv;omega
  have sh:=sharp g0
  have sh75:r<=0 \/ 2<=r \/ w<=0 \/ 2<=w \/ k<=1:=by clear * - sh;omega
  have gp:¬0<g:=by clear * - g0;omega
  suffices answer:0<=45*k+45*r-36*e-9*w-45*g+119*i-125*v+45*(2*D) by
   simp only[ueU.value,longRate77x9x463,power75,if_neg gp]
   linarith only[answer]
  by_contra! hn
  have bad:0<=-1-(45*k+45*r-36*e-9*w-45*g+119*i-125*v+45*(2*D)):=by clear * - hn;omega
  obtain zz0|zz0:=lt_or_ge e (1:ℤ)
  .obtain zero75|zero75:=zero75
   .obtain vz75|vz75:=vz75
    .obtain zl|zl:=zl
     .linarith only[bad,g0,ii,rn,vz75,wi,zl,zz0]
     .linarith only[bad,g0,ii,ki,vz75,zero75,zl,zz0]
    .obtain zl|zl:=zl
     .linarith only[bad,g0,ii,iv,vz75,zl,zz0]
     .linarith only[bad,g0,ki,lo,so,vz75,zero75,zl,zz0]
   .obtain vz75|vz75:=vz75
    .obtain zl|zl:=zl
     .linarith only[bad,g0,ii,rn,vz75,wi,zl,zz0]
     .linarith only[bad,g0,ii,ki,vz75,zero75,zl,zz0]
    .obtain zl|zl:=zl
     .linarith only[bad,g0,ii,iv,vz75,zl,zz0]
     .obtain vt75|vt75|vt75:=vt75
      .linarith only[bad,g0,ii,ki,lo,vt75,vz75,zl,zz0]
      .linarith only[bad,g0,ki,lo,so,vt75,vz75,zl,zz0]
      .linarith only[bad,g0,ii,iv,so,vt75,zl,zz0]
  .obtain zz1|zz1:=lt_or_ge pe (1:ℤ)
   .obtain zz2|zz2:=lt_or_ge pe (0:ℤ)
    .linarith only[eu,pee,rn,zz2]
    .obtain vz75|vz75:=vz75
     .obtain zl|zl:=zl
      .linarith only[bad,g0,ii,pee,vz75,wi,zl,zz2]
      .obtain nd75|nd75:=nd75
       .obtain zero75|zero75:=zero75
        .obtain mov|mov|mov|mov|mov:=mov
         .linarith only[bad,g0,ii,ki,mov,pee,so,vz75,zz0,zz2]
         .linarith only[eu,ki,mov,nd75,pee,vn,zero75,zz1]
         .linarith only[bad,g0,ii,lo,mov,pee,vz75,wi,zz2]
         .linarith only[bad,g0,ii,ki,mov,pee,so,vz75,zl,zz0,zz2]
         .linarith only[eu,ki,mov,nd75,pee,vn,zero75,zz1]
        .obtain mov|mov|mov|mov|mov:=mov
         .linarith only[bad,g0,ii,ki,mov,pee,so,vz75,zz0,zz2]
         .linarith only[eu,mov,pee,zero75,zz1]
         .linarith only[bad,g0,ii,lo,mov,pee,vz75,wi,zz2]
         .linarith only[bad,g0,ii,lo,mov,pee,vz75,wi,zz2]
         .linarith only[eu,mov,pee,zero75,zz1]
       .linarith only[nd75,zz0]
     .linarith only[eu,pee,vz75,zz1]
   .obtain nd75|nd75:=nd75
    .linarith only[bad,g0,ii,ki,lo,nd75,pee,so,zz0,zz1]
    .linarith only[nd75,zz0]
 have gp:0<g:=by clear * - ge;omega
 have upp:16<=g:=by clear * - gp pge;omega
 have ve75:v<=0 \/ e=1:=by clear * - ii iv ve;omega
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .suffices answer:0<=45*k+45*r-36*e-9*w-45*g+119*i-125*v+45*(2*D) by
   simp only[ueU.value,longRate77x9x463,power75,if_pos gp]
   linarith only[answer]
  by_contra! hn
  have bad:0<=-1-(45*k+45*r-36*e-9*w-45*g+119*i-125*v+45*(2*D)):=by clear * - hn;omega
  obtain far|far:=far
  .linarith only[bad,eu,far,gr,ii,iv,lo,so,upp]
  .linarith only[bad,eu,far,ii,iv,ki,lo,so,upp]
 .have vr75:v<=0 \/ 2<=r:=by clear * - ii iv vr;omega
  have dn75:0<=D:=by clear * - mov kn;omega
  let gd43:=8*pg-D
  have gde43:2*gd43=g-2*D:=by unfold gd43;clear * - pge;omega
  let gap43:=pe-1*gd43
  have eq43:2*gap43=r-g+2*D-e:=by unfold gap43;clear * - pee gde43;omega
  suffices answer:0<=45*k+45*r-36*e-9*w-45*g+119*i-125*v+45*(2*D) by
   simp only[ueU.value,longRate77x9x463,power75,if_pos gp]
   linarith only[answer]
  by_contra! hn
  have bad:0<=-1-(45*k+45*r-36*e-9*w-45*g+119*i-125*v+45*(2*D)):=by clear * - hn;omega
  obtain zz0|zz0:=lt_or_ge gap43 (0:ℤ)
  .obtain zz1|zz1:=lt_or_ge gd43 (1:ℤ)
   .linarith only[eq43,eu,gde43,rn,zz0,zz1]
   .obtain zz2|zz2:=lt_or_ge k (0:ℤ)
    .linarith only[gde43,iv,kn,lg,so,vn,zz1,zz2]
    .linarith only[bad,eq43,eu,iv,lg,so,zz0,zz2]
  .obtain zz1|zz1:=lt_or_ge v (1:ℤ)
   .linarith only[bad,en,eq43,ii,kn,rn,so,zz0,zz1]
   .obtain zz2|zz2:=lt_or_ge gap43 (1:ℤ)
    .obtain zz3|zz3:=lt_or_ge gd43 (1:ℤ)
     .obtain vr75|vr75:=vr75
      .linarith only[vr75,zz1]
      .linarith only[eq43,eu,gde43,vr75,zz2,zz3]
     .obtain zz4|zz4:=lt_or_ge k (3:ℤ)
      .obtain ve75|ve75:=ve75
       .linarith only[ve75,zz1]
       .linarith only[eq43,gde43,iv,kn,so,ve75,zz0,zz1,zz3,zz4]
      .obtain ve75|ve75:=ve75
       .linarith only[ve75,zz1]
       .linarith only[bad,eq43,ii,iv,so,ve75,zz0,zz4]
    .linarith only[bad,en,eq43,ii,iv,kn,rn,so,zz2]
 .have va75:v<=0 \/ a=1:=by clear * - ii iv va;omega
  let half75:=pt/2
  have odd75:0<=D \/ pt=2*half75+1:=by
   by_cases hd:0<=D
   .exact Or.inl hd
   obtain ⟨zz75,hz75⟩:=(ng (by omega)).2
   unfold half75;clear * - hz75 pte;omega
  suffices answer:0<=45*k+45*r-36*e-9*w-45*g+119*i-125*v+45*(2*D) by
   simp only[ueU.value,longRate77x9x463,power75,if_pos gp]
   linarith only[answer]
  by_contra! hn
  have bad:0<=-1-(45*k+45*r-36*e-9*w-45*g+119*i-125*v+45*(2*D)):=by clear * - hn;omega
  obtain zz0|zz0:=lt_or_ge pe (7:ℤ)
  .obtain zz1|zz1:=lt_or_ge pt (10:ℤ)
   .obtain zz2|zz2:=lt_or_ge i (1:ℤ)
    .obtain zz3|zz3:=lt_or_ge v (1:ℤ)
     .obtain zz4|zz4:=lt_or_ge pe (6:ℤ)
      .linarith only[an,eu,pee,pte,so,upp,vn,wm,zz1,zz2,zz4]
      .obtain zz5|zz5:=lt_or_ge e (1:ℤ)
       .linarith only[an,bad,ii,lo,pee,pte,so,wm,zz1,zz3,zz4,zz5]
       .obtain zz6|zz6:=lt_or_ge k (11:ℤ)
        .obtain zz7|zz7:=lt_or_ge D (0:ℤ)
         .obtain zz8|zz8:=lt_or_ge pt (9:ℤ)
          .obtain zz9|zz9:=lt_or_ge k (10:ℤ)
           .linarith only[an,eu,pee,so,upp,vn,wm,zz0,zz2,zz9]
           .linarith only[an,bad,eu,ii,lo,pee,pte,wm,zz0,zz3,zz8,zz9]
          .linarith only[pee,pte,so,vn,zz2,zz4,zz5,zz6,zz8]
         .linarith only[an,bad,eu,ii,pee,so,vn,wm,zz4,zz6,zz7]
        .linarith only[an,bad,eu,ii,lo,pee,pte,wm,zz0,zz1,zz3,zz6]
     .obtain va75|va75:=va75
      .linarith only[va75,zz3]
      .linarith only[eu,pee,pte,so,upp,va75,wm,zz0,zz1,zz2,zz3]
    .obtain zz3|zz3:=lt_or_ge pe (6:ℤ)
     .linarith only[an,eu,iv,pee,pte,so,upp,vn,wm,zz1,zz3]
     .linarith only[an,bad,eu,iv,lo,pee,pte,so,wm,zz1,zz2,zz3]
   .obtain zz2|zz2:=lt_or_ge k (11:ℤ)
    .obtain zz3|zz3:=lt_or_ge pe (6:ℤ)
     .obtain zz4|zz4:=lt_or_ge pg (2:ℤ)
      .obtain zz5|zz5:=lt_or_ge pe (5:ℤ)
       .linarith only[an,eu,iv,pee,upp,vn,wm,wv,zz5]
       .obtain zz6|zz6:=lt_or_ge i (1:ℤ)
        .linarith only[an,eu,pee,so,upp,vn,wm,zz2,zz3,zz6]
        .obtain zz7|zz7:=lt_or_ge e (1:ℤ)
         .linarith only[an,iv,pee,upp,vn,wm,wv,zz3,zz7]
         .obtain zz8|zz8:=lt_or_ge k (10:ℤ)
          .linarith only[iv,pee,pte,so,vn,zz1,zz5,zz7,zz8]
          .linarith only[bad,iv,lo,pee,pge,so,zz4,zz5,zz6,zz7,zz8]
      .linarith only[an,eu,iv,pee,pge,so,vn,wm,zz2,zz3,zz4]
     .linarith only[an,bad,eu,lo,pee,pte,so,vn,wm,zz1,zz2,zz3]
    .obtain zz3|zz3:=lt_or_ge i (1:ℤ)
     .obtain zz4|zz4:=lt_or_ge D (0:ℤ)
      .obtain zz5|zz5:=lt_or_ge half75 (5:ℤ)
       .obtain odd75|odd75:=odd75
        .linarith only[odd75,zz4]
        .linarith only[odd75,zz1,zz5]
       .obtain zz6|zz6:=lt_or_ge k (12:ℤ)
        .obtain zz7|zz7:=lt_or_ge pe (6:ℤ)
         .obtain zz8|zz8:=lt_or_ge pg (2:ℤ)
          .obtain odd75|odd75:=odd75
           .linarith only[odd75,zz4]
           .linarith only[an,odd75,pee,pge,pte,wm,wp,zz3,zz5,zz6,zz7,zz8]
          .linarith only[an,eu,pee,pge,vn,wm,wv,zz3,zz7,zz8]
         .obtain odd75|odd75:=odd75
          .linarith only[odd75,zz4]
          .linarith only[en,odd75,pee,pte,so,vn,zz3,zz5,zz6,zz7]
        .obtain zz7|zz7:=lt_or_ge pt (12:ℤ)
         .obtain zz8|zz8:=lt_or_ge pg (2:ℤ)
          .obtain zz9|zz9:=lt_or_ge v (1:ℤ)
           .linarith only[an,bad,eu,ii,lo,pge,pte,wm,zz6,zz7,zz8,zz9]
           .obtain odd75|odd75:=odd75
            .linarith only[odd75,zz4]
            .linarith only[bad,eu,ii,lo,odd75,pge,pte,so,wv,zz5,zz8,zz9]
          .linarith only[an,eu,pee,pge,pte,so,vn,wm,zz0,zz3,zz7,zz8]
         .obtain zz8|zz8:=lt_or_ge k (13:ℤ)
          .obtain zz9|zz9:=lt_or_ge half75 (6:ℤ)
           .obtain odd75|odd75:=odd75
            .linarith only[odd75,zz4]
            .linarith only[odd75,zz7,zz9]
           .obtain odd75|odd75:=odd75
            .linarith only[odd75,zz4]
            .linarith only[odd75,pte,so,vn,wv,zz3,zz8,zz9]
          .obtain zz9|zz9:=lt_or_ge pg (2:ℤ)
           .linarith only[an,bad,eu,ii,lo,pge,pte,wm,wv,zz7,zz8,zz9]
           .linarith only[an,eu,pee,pge,vn,wm,wv,zz0,zz3,zz9]
      .linarith only[an,bad,eu,ii,so,vn,wm,wv,zz2,zz4]
     .obtain zz4|zz4:=lt_or_ge pe (6:ℤ)
      .linarith only[an,bad,eu,lo,pee,vn,wm,wv,zz2,zz3,zz4]
      .obtain zz5|zz5:=lt_or_ge pg (2:ℤ)
       .linarith only[bad,en,iv,lo,pee,pge,so,zz2,zz3,zz4,zz5]
       .linarith only[an,eu,iv,pee,pge,vn,wm,wv,zz0,zz5]
  .obtain zz1|zz1:=lt_or_ge D (0:ℤ)
   .obtain zz2|zz2:=lt_or_ge pg (2:ℤ)
    .linarith only[an,bad,eu,ii,iv,lo,pee,pge,so,wm,zz0,zz2]
    .obtain zz3|zz3:=lt_or_ge i (1:ℤ)
     .obtain zz4|zz4:=lt_or_ge pe (11:ℤ)
      .linarith only[an,eu,pee,pge,vn,wm,wv,zz2,zz3,zz4]
      .obtain zz5|zz5:=lt_or_ge pg (3:ℤ)
       .obtain va75|va75:=va75
        .linarith only[an,bad,eu,ii,lo,pee,pge,so,va75,wm,zz4,zz5]
        .linarith only[bad,eu,ii,iv,lo,pee,pge,so,va75,wm,zz4,zz5]
       .linarith only[an,bad,eu,ii,lo,pge,so,vn,wm,wv,zz5]
     .linarith only[an,bad,eu,lo,pge,so,vn,wm,wv,zz2,zz3]
   .linarith only[an,bad,eu,ii,so,upp,vn,wm,wv,zz1]
set_option maxHeartbeats 12000000
def longRate77x9x638 : ueU := ⟨17,27,-8,0,-27,75,-9,27,14⟩
theorem longRate77x9x638good {j l:ℕ} (lj:l+3<=j) (hl:l=4) : longRate77x9x638.Good72 2 j l := by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 have power75:(2:ℤ)^l=16:=by rw[hl];decide
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so₀⟩:=ft.st
 have so:4*v-3*i<=2*k-w:=by clear * - so₀ bn;omega
 simp only[power75,cond_true] at lo gg tt ng cs
 have mov:0<=D \/ k-r+w<= -3*16 \/ 3*16<=k-r+w \/ k-r+w=16 \/ k-r+w= -16:=by
  by_cases hd:0<=D
  .exact Or.inl hd
  exact Or.inr (ng (by omega)).1
 obtain ⟨pg,pge⟩:=gg
 obtain ⟨pt,pte⟩:=tt
 obtain ⟨pe,pee⟩:=Int.dvd_of_emod_eq_zero er
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .have zero75:0<=w \/ -w<=k:=by clear * - zero;omega
  have vz75:v<=0 \/ 2<=r /\ w<=0:=by clear * - z3 ii iv;omega
  have vt75:v<=0 \/ 0<=w \/ 1-w<=k:=by clear * - z3 ii iv;omega
  have nd:=node g0
  have nd75:i+v<=0 \/ e=0:=by clear * - nd ii vn iv;omega
  have sh:=sharp g0
  have sh75:r<=0 \/ 2<=r \/ w<=0 \/ 2<=w \/ k<=1:=by clear * - sh;omega
  have gp:¬0<g:=by clear * - g0;omega
  suffices answer:0<=17*k+27*r-8*e-27*g+75*i-9*v+27*(16*D)+14*0+2*cash by
   simp only[ueU.value,longRate77x9x638,power75,if_neg gp]
   linarith only[answer]
  by_contra! hn
  have bad:0<=-1-(17*k+27*r-8*e-27*g+75*i-9*v+27*(16*D)+14*0+2*cash):=by clear * - hn;omega
  obtain zz0|zz0:=lt_or_ge e (1:ℤ)
  .obtain zero75|zero75:=zero75
   .obtain mov|mov|mov|mov|mov:=mov
    .linarith only[bad,g0,ii,mov,pos,rn,so,vn,zero75,zz0]
    .linarith only[bad,g0,ii,lo,mov,pos,so,vn,zero75,zz0]
    .linarith only[bad,g0,ii,iv,lo,mov,pos,rn,wi,zz0]
    .linarith only[bad,floor,g0,iv,lo,mov,rn,vn,wi,zz0]
    .linarith only[bad,g0,ii,ki,lo,mov,pos,so,zero75,zz0]
   .obtain mov|mov|mov|mov|mov:=mov
    .linarith only[bad,g0,ii,mov,pos,rn,so,vn,zero75,zz0]
    .linarith only[bad,g0,ii,lo,mov,pos,so,vn,zero75,zz0]
    .linarith only[bad,floor,g0,iv,lo,mov,rn,vn,wi,zz0]
    .linarith only[bad,floor,g0,iv,lo,mov,rn,vn,wi,zz0]
    .linarith only[bad,g0,ii,lo,mov,pos,so,vn,zero75,zz0]
  .obtain zz1|zz1:=lt_or_ge pe (8:ℤ)
   .obtain zz2|zz2:=lt_or_ge pe (0:ℤ)
    .linarith only[eu,pee,rn,zz2]
    .obtain nd75|nd75:=nd75
     .obtain zero75|zero75:=zero75
      .obtain mov|mov|mov|mov|mov:=mov
       .linarith only[bad,g0,ii,ki,mov,nd75,pee,pos,zz0,zz2]
       .linarith only[eu,ki,mov,nd75,pee,vn,zero75,zz1]
       .linarith only[bad,floor,g0,lo,mov,nd75,pee,vn,wi,zz0,zz2]
       .linarith only[bad,floor,g0,lo,mov,nd75,pee,vn,wi,zz0,zz2]
       .linarith only[eu,ki,mov,nd75,pee,vn,zero75,zz1]
      .obtain mov|mov|mov|mov|mov:=mov
       .linarith only[bad,g0,ii,ki,mov,nd75,pee,pos,zz0,zz2]
       .linarith only[bad,eu,floor,g0,ki,lo,mov,nd75,vn,zero75]
       .linarith only[bad,floor,g0,lo,mov,nd75,pee,vn,wi,zz0,zz2]
       .linarith only[bad,floor,g0,lo,mov,nd75,pee,vn,wi,zz0,zz2]
       .linarith only[eu,mov,pee,zero75,zz1]
     .linarith only[nd75,zz0]
   .linarith only[bad,g0,ii,iv,ki,lo,pee,pos,zz0,zz1]
 have gp:0<g:=by clear * - ge;omega
 have upp:128<=g:=by clear * - gp pge;omega
 have ve75:v<=0 \/ e=1:=by clear * - ii iv ve;omega
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .suffices answer:0<=17*k+27*r-8*e-27*g+75*i-9*v+27*(16*D)+14*e+2*cash by
   simp only[ueU.value,longRate77x9x638,power75,if_pos gp]
   linarith only[answer]
  by_contra! hn
  have bad:0<=-1-(17*k+27*r-8*e-27*g+75*i-9*v+27*(16*D)+14*e+2*cash):=by clear * - hn;omega
  obtain far|far:=far
  .linarith only[bad,en,far,gr,ii,lo,pos,so,upp,vn]
  .linarith only[bad,en,far,ii,iv,ki,lo,pos,upp]
 .have vr75:v<=0 \/ 2<=r:=by clear * - ii iv vr;omega
  have dn75:0<=D:=by clear * - mov kn;omega
  let gd43:=8*pg-D
  have gde43:16*gd43=g-16*D:=by unfold gd43;clear * - pge;omega
  let gap43:=pe-8*gd43
  have eq43:2*gap43=r-g+16*D-e:=by unfold gap43;clear * - pee gde43;omega
  suffices answer:0<=17*k+27*r-8*e-27*g+75*i-9*v+27*(16*D)+14*e+2*cash by
   simp only[ueU.value,longRate77x9x638,power75,if_pos gp]
   linarith only[answer]
  by_contra! hn
  have bad:0<=-1-(17*k+27*r-8*e-27*g+75*i-9*v+27*(16*D)+14*e+2*cash):=by clear * - hn;omega
  linarith only[bad,en,ii,kn,lg,pos,rn,so,vn]
 .have va75:v<=0 \/ a=1:=by clear * - ii iv va;omega
  let half75:=pt/2
  have odd75:0<=D \/ pt=2*half75+1:=by
   by_cases hd:0<=D
   .exact Or.inl hd
   obtain ⟨zz75,hz75⟩:=(ng (by omega)).2
   unfold half75;clear * - hz75 pte;omega
  suffices answer:0<=17*k+27*r-8*e-27*g+75*i-9*v+27*(16*D)+14*e+2*cash by
   simp only[ueU.value,longRate77x9x638,power75,if_pos gp]
   linarith only[answer]
  by_contra! hn
  have bad:0<=-1-(17*k+27*r-8*e-27*g+75*i-9*v+27*(16*D)+14*e+2*cash):=by clear * - hn;omega
  obtain zz0|zz0:=lt_or_ge pe (46:ℤ)
  .obtain zz1|zz1:=lt_or_ge k (84:ℤ)
   .obtain zz2|zz2:=lt_or_ge pt (10:ℤ)
    .linarith only[an,eu,iv,pee,pte,so,upp,vn,wm,zz0,zz2]
    .obtain zz3|zz3:=lt_or_ge i (1:ℤ)
     .linarith only[an,pte,so,upp,vn,wm,zz1,zz2,zz3]
     .obtain zz4|zz4:=lt_or_ge pt (11:ℤ)
      .obtain zz5|zz5:=lt_or_ge k (83:ℤ)
       .obtain zz6|zz6:=lt_or_ge pe (45:ℤ)
        .obtain zz7|zz7:=lt_or_ge D (0:ℤ)
         .obtain zz8|zz8:=lt_or_ge half75 (5:ℤ)
          .obtain odd75|odd75:=odd75
           .linarith only[odd75,zz7]
           .linarith only[odd75,zz2,zz8]
          .obtain odd75|odd75:=odd75
           .linarith only[odd75,zz7]
           .linarith only[odd75,zz4,zz8]
         .linarith only[an,bad,en,pos,pte,so,upp,vn,wm,zz3,zz4,zz7]
        .linarith only[en,iv,pee,pte,so,vn,zz2,zz5,zz6]
       .linarith only[an,bad,en,iv,lo,pos,pte,wm,zz3,zz4,zz5]
      .linarith only[an,iv,pte,so,upp,vn,wm,zz1,zz4]
   .obtain zz2|zz2:=lt_or_ge D (0:ℤ)
    .obtain zz3|zz3:=lt_or_ge pg (2:ℤ)
     .obtain zz4|zz4:=lt_or_ge pe (43:ℤ)
      .obtain zz5|zz5:=lt_or_ge pt (11:ℤ)
       .linarith only[an,eu,pee,pte,upp,wm,zz1,zz4,zz5]
       .linarith only[an,bad,eu,lo,pee,pos,pte,upp,vn,wm,wv,zz4,zz5]
      .obtain zz5|zz5:=lt_or_ge k (91:ℤ)
       .obtain zz6|zz6:=lt_or_ge pt (11:ℤ)
        .obtain zz7|zz7:=lt_or_ge pe (45:ℤ)
         .linarith only[an,eu,pee,pte,upp,wm,zz1,zz6,zz7]
         .obtain zz8|zz8:=lt_or_ge half75 (5:ℤ)
          .obtain odd75|odd75:=odd75
           .linarith only[odd75,zz2]
           .linarith only[an,eu,odd75,pee,pte,upp,wm,zz0,zz1,zz8]
          .obtain odd75|odd75:=odd75
           .linarith only[odd75,zz2]
           .linarith only[odd75,zz6,zz8]
        .obtain zz7|zz7:=lt_or_ge i (1:ℤ)
         .linarith only[en,pee,pge,pte,wp,zz3,zz4,zz5,zz6,zz7]
         .linarith only[bad,en,iv,lo,pee,pge,pos,pte,wp,zz3,zz4,zz6,zz7]
       .obtain zz6|zz6:=lt_or_ge pt (12:ℤ)
        .obtain ve75|ve75:=ve75
         .linarith only[bad,en,floor,ii,lo,pee,pge,pte,ve75,zz3,zz4,zz5,zz6]
         .linarith only[bad,floor,ii,iv,lo,pee,pge,pte,ve75,zz3,zz4,zz5,zz6]
        .linarith only[bad,en,ii,lo,pee,pge,pos,pte,so,vn,zz3,zz4,zz6]
     .linarith only[an,eu,iv,pee,pge,vn,wm,wv,zz0,zz3]
    .linarith only[an,bad,en,ii,pos,rn,so,vn,wm,wv,zz2]
  .obtain zz1|zz1:=lt_or_ge D (0:ℤ)
   .obtain zz2|zz2:=lt_or_ge pt (12:ℤ)
    .obtain zz3|zz3:=lt_or_ge k (90:ℤ)
     .obtain zz4|zz4:=lt_or_ge i (1:ℤ)
      .obtain zz5|zz5:=lt_or_ge pt (11:ℤ)
       .obtain zz6|zz6:=lt_or_ge pe (48:ℤ)
        .obtain zz7|zz7:=lt_or_ge k (85:ℤ)
         .obtain zz8|zz8:=lt_or_ge pt (10:ℤ)
          .linarith only[an,bad,en,ii,lo,pos,pte,so,upp,vn,wm,zz8]
          .obtain zz9|zz9:=lt_or_ge half75 (5:ℤ)
           .obtain odd75|odd75:=odd75
            .linarith only[odd75,zz1]
            .linarith only[odd75,zz8,zz9]
           .obtain odd75|odd75:=odd75
            .linarith only[odd75,zz1]
            .linarith only[odd75,zz5,zz9]
         .obtain ve75|ve75:=ve75
          .linarith only[an,bad,en,ii,lo,pos,pte,ve75,wm,zz5,zz7]
          .linarith only[an,bad,ii,lo,pee,pos,pte,so,ve75,wm,zz0,zz5,zz7]
        .linarith only[an,bad,en,ii,lo,pee,pos,pte,so,vn,wm,zz5,zz6]
       .linarith only[en,pee,pte,so,vn,zz0,zz3,zz4,zz5]
      .obtain zz5|zz5:=lt_or_ge pg (2:ℤ)
       .linarith only[an,bad,en,lo,pee,pge,pos,so,vn,wm,zz0,zz4,zz5]
       .linarith only[an,bad,en,iv,lo,pge,pos,so,vn,wm,zz3,zz5]
     .obtain zz4|zz4:=lt_or_ge i (1:ℤ)
      .obtain zz5|zz5:=lt_or_ge pg (2:ℤ)
       .linarith only[bad,en,ii,iv,lo,pee,pge,pos,zz0,zz3,zz5]
       .linarith only[an,bad,en,ii,lo,pge,pos,pte,so,vn,wm,zz2,zz5]
      .linarith only[an,bad,en,iv,lo,pos,pte,wm,zz2,zz3,zz4]
    .obtain zz3|zz3:=lt_or_ge pe (48:ℤ)
     .obtain zz4|zz4:=lt_or_ge half75 (6:ℤ)
      .obtain odd75|odd75:=odd75
       .linarith only[odd75,zz1]
       .linarith only[odd75,zz2,zz4]
      .obtain odd75|odd75:=odd75
       .linarith only[odd75,zz1]
       .linarith only[an,bad,eu,ii,lo,odd75,pee,pos,pte,vn,wm,wv,zz3,zz4]
     .obtain zz4|zz4:=lt_or_ge pe (51:ℤ)
      .obtain zz5|zz5:=lt_or_ge k (106:ℤ)
       .obtain zz6|zz6:=lt_or_ge pt (13:ℤ)
        .obtain zz7|zz7:=lt_or_ge k (98:ℤ)
         .obtain zz8|zz8:=lt_or_ge i (1:ℤ)
          .obtain zz9|zz9:=lt_or_ge half75 (6:ℤ)
           .obtain odd75|odd75:=odd75
            .linarith only[odd75,zz1]
            .linarith only[odd75,zz2,zz9]
           .obtain odd75|odd75:=odd75
            .linarith only[odd75,zz1]
            .linarith only[odd75,zz6,zz9]
          .obtain zz9|zz9:=lt_or_ge pe (50:ℤ)
           .obtain zz10|zz10:=lt_or_ge k (97:ℤ)
            .obtain zz11|zz11:=lt_or_ge half75 (6:ℤ)
             .obtain odd75|odd75:=odd75
              .linarith only[odd75,zz1]
              .linarith only[odd75,zz11,zz2]
             .obtain odd75|odd75:=odd75
              .linarith only[odd75,zz1]
              .linarith only[odd75,zz11,zz6]
            .linarith only[an,bad,en,iv,lo,pos,pte,wm,zz10,zz6,zz8]
           .obtain zz10|zz10:=lt_or_ge k (97:ℤ)
            .linarith only[en,iv,pee,pte,so,vn,zz10,zz2,zz9]
            .linarith only[an,bad,en,iv,lo,pos,pte,wm,zz10,zz6,zz8]
         .obtain zz8|zz8:=lt_or_ge i (1:ℤ)
          .obtain zz9|zz9:=lt_or_ge half75 (6:ℤ)
           .obtain odd75|odd75:=odd75
            .linarith only[odd75,zz1]
            .linarith only[odd75,zz2,zz9]
           .obtain odd75|odd75:=odd75
            .linarith only[odd75,zz1]
            .linarith only[odd75,zz6,zz9]
          .linarith only[an,bad,en,iv,lo,pos,pte,wm,zz6,zz7,zz8]
        .linarith only[eu,iv,pee,pte,vn,wv,zz4,zz5,zz6]
       .linarith only[an,bad,eu,ii,lo,pee,pos,vn,wm,wv,zz4,zz5]
      .obtain zz5|zz5:=lt_or_ge i (1:ℤ)
       .obtain zz6|zz6:=lt_or_ge k (107:ℤ)
        .obtain zz7|zz7:=lt_or_ge pt (14:ℤ)
         .obtain zz8|zz8:=lt_or_ge pg (2:ℤ)
          .linarith only[an,bad,en,ii,lo,pee,pge,pos,so,vn,wm,zz4,zz8]
          .linarith only[an,pge,pte,so,vn,wm,zz2,zz5,zz6,zz8]
         .linarith only[en,pee,pte,so,vn,zz4,zz5,zz6,zz7]
        .obtain zz7|zz7:=lt_or_ge pe (54:ℤ)
         .obtain zz8|zz8:=lt_or_ge pt (14:ℤ)
          .linarith only[an,bad,en,ii,iv,lo,pos,pte,wm,zz6,zz8]
          .linarith only[an,bad,eu,floor,lo,pee,pte,vn,wm,wv,zz5,zz7,zz8]
         .obtain zz8|zz8:=lt_or_ge k (112:ℤ)
          .obtain zz9|zz9:=lt_or_ge pt (14:ℤ)
           .linarith only[an,bad,en,ii,iv,lo,pos,pte,wm,zz6,zz9]
           .linarith only[pte,so,vn,wv,zz5,zz8,zz9]
          .obtain zz9|zz9:=lt_or_ge pe (56:ℤ)
           .obtain zz10|zz10:=lt_or_ge pt (14:ℤ)
            .linarith only[an,bad,eu,floor,ii,iv,lo,pee,pte,wm,zz10,zz8,zz9]
            .obtain zz11|zz11:=lt_or_ge half75 (7:ℤ)
             .obtain odd75|odd75:=odd75
              .linarith only[odd75,zz1]
              .linarith only[odd75,zz10,zz11]
             .obtain odd75|odd75:=odd75
              .linarith only[odd75,zz1]
              .linarith only[an,bad,eu,floor,lo,odd75,pee,pte,vn,wm,wv,zz11,zz5,zz9]
           .obtain zz10|zz10:=lt_or_ge k (115:ℤ)
            .obtain zz11|zz11:=lt_or_ge pt (15:ℤ)
             .obtain zz12|zz12:=lt_or_ge pt (14:ℤ)
              .linarith only[an,bad,en,ii,iv,lo,pos,pte,wm,zz12,zz8]
              .obtain zz13|zz13:=lt_or_ge k (113:ℤ)
               .obtain zz14|zz14:=lt_or_ge half75 (7:ℤ)
                .obtain odd75|odd75:=odd75
                 .linarith only[odd75,zz1]
                 .linarith only[odd75,zz12,zz14]
                .obtain odd75|odd75:=odd75
                 .linarith only[odd75,zz1]
                 .linarith only[odd75,zz11,zz14]
               .obtain zz14|zz14:=lt_or_ge half75 (7:ℤ)
                .obtain odd75|odd75:=odd75
                 .linarith only[odd75,zz1]
                 .linarith only[odd75,zz12,zz14]
                .obtain odd75|odd75:=odd75
                 .linarith only[odd75,zz1]
                 .linarith only[odd75,zz11,zz14]
             .linarith only[en,pee,pte,so,vn,zz10,zz11,zz5,zz9]
            .obtain zz11|zz11:=lt_or_ge pe (57:ℤ)
             .linarith only[an,bad,eu,ii,lo,pee,pos,vn,wm,wv,zz10,zz11]
             .obtain zz12|zz12:=lt_or_ge pt (15:ℤ)
              .linarith only[an,bad,en,ii,iv,lo,pos,pte,wm,zz10,zz12]
              .obtain zz13|zz13:=lt_or_ge pg (2:ℤ)
               .linarith only[bad,en,ii,lo,pge,pos,pte,rn,vn,wv,zz12,zz13]
               .linarith only[an,bad,en,ii,lo,pge,pos,so,vn,wm,wv,zz13]
       .obtain zz6|zz6:=lt_or_ge pe (56:ℤ)
        .obtain zz7|zz7:=lt_or_ge pt (14:ℤ)
         .obtain zz8|zz8:=lt_or_ge pe (54:ℤ)
          .obtain zz9|zz9:=lt_or_ge k (104:ℤ)
           .obtain zz10|zz10:=lt_or_ge pe (53:ℤ)
            .obtain zz11|zz11:=lt_or_ge pt (13:ℤ)
             .linarith only[an,bad,en,lo,pee,pos,pte,so,vn,wm,zz11,zz4,zz5]
             .obtain zz12|zz12:=lt_or_ge pe (52:ℤ)
              .linarith only[eu,iv,pee,pte,vn,wv,zz11,zz12,zz9]
              .obtain zz13|zz13:=lt_or_ge pg (2:ℤ)
               .linarith only[bad,lo,pee,pge,pos,pte,vn,wv,zz10,zz11,zz13,zz5,zz9]
               .linarith only[an,iv,pge,pte,so,vn,wm,zz11,zz13,zz9]
            .linarith only[an,bad,en,lo,pee,pos,so,vn,wm,zz10,zz5,zz9]
           .linarith only[an,bad,en,iv,lo,pos,pte,wm,zz5,zz7,zz9]
          .linarith only[an,bad,en,lo,pee,pos,pte,so,vn,wm,zz5,zz7,zz8]
         .linarith only[an,bad,en,lo,pos,pte,so,vn,wm,wv,zz5,zz7]
        .linarith only[an,bad,en,lo,pee,pos,so,vn,wm,wv,zz5,zz6]
   .linarith only[an,bad,en,ii,pos,rn,so,vn,wm,wv,zz1]
set_option maxHeartbeats 12000000
def longRate77x9x845 : ueU := ⟨8,10,-5,-1,-10,18,-14,10,0⟩
theorem longRate77x9x845good {j l:ℕ} (lj:l+3<=j) (hl:l=1) : longRate77x9x845.Good75 1 j l := by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor fee9
 have power75:(2:ℤ)^l=2:=by rw[hl];decide
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so₀⟩:=ft.st
 have so:4*v-3*i<=2*k-w:=by clear * - so₀ bn;omega
 simp only[power75,cond_true] at lo gg tt ng cs
 have mov:0<=D \/ k-r+w<= -3*2 \/ 3*2<=k-r+w \/ k-r+w=2 \/ k-r+w= -2:=by
  by_cases hd:0<=D
  .exact Or.inl hd
  exact Or.inr (ng (by omega)).1
 obtain ⟨pg,pge⟩:=gg
 obtain ⟨pt,pte⟩:=tt
 obtain ⟨pe,pee⟩:=Int.dvd_of_emod_eq_zero er
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .have zero75:0<=w \/ -w<=k:=by clear * - zero;omega
  have vz75:v<=0 \/ 2<=r /\ w<=0:=by clear * - z3 ii iv;omega
  have vt75:v<=0 \/ 0<=w \/ 1-w<=k:=by clear * - z3 ii iv;omega
  have rare9:k<=1 \/ 1<=r \/ w<= -1 \/ 1<=w \/ 1 <= i \/ 1<=v \/ 4<=cash /\ 20*k-43<=cash:=by
   clear * - ii vn rn g0 fee9
   by_cases ck:2<=k /\ r=0 /\ w=0 /\ i=0 /\ v=0
   .obtain ⟨hc,hr,hw,hi,hv⟩:=ck
    have :=fee9 hc hr hw g0 hi hv
    omega
   omega
  have nd:=node g0
  have nd75:i+v<=0 \/ e=0:=by clear * - nd ii vn iv;omega
  have sh:=sharp g0
  have sh75:r<=0 \/ 2<=r \/ w<=0 \/ 2<=w \/ k<=1:=by clear * - sh;omega
  have gp:¬0<g:=by clear * - g0;omega
  suffices answer:0<=8*k+10*r-5*e-1*w-10*g+18*i-14*v+10*(2*D)+1*cash by
   simp only[ueU.value,longRate77x9x845,power75,if_neg gp]
   linarith only[answer]
  by_contra! hn
  have bad:0<=-1-(8*k+10*r-5*e-1*w-10*g+18*i-14*v+10*(2*D)+1*cash):=by clear * - hn;omega
  obtain zz0|zz0:=lt_or_ge pe (0:ℤ)
  .linarith only[eu,pee,rn,zz0]
  .obtain zz1|zz1:=lt_or_ge pe (1:ℤ)
   .obtain vz75|vz75:=vz75
    .obtain zero75|zero75:=zero75
     .obtain nd75|nd75:=nd75
      .obtain mov|mov|mov|mov|mov:=mov
       .linarith only[bad,en,g0,ii,ki,mov,pee,pos,vz75,wi,zz0]
       .linarith only[eu,ki,mov,nd75,pee,vn,zero75,zz1]
       .linarith only[bad,en,g0,ii,lo,mov,pee,pos,vz75,wi,zz0]
       .obtain rare9|rare9|rare9|rare9|rare9|rare9|rare9:=rare9
        .linarith only[mov,nd75,rare9,vn,wi]
        .linarith only[bad,g0,ii,lo,mov,pee,pos,rare9,vz75,wi,zz0]
        .linarith only[rare9,zero75]
        .linarith only[bad,g0,ii,lo,mov,pee,pos,rare9,vz75,wi,zz0]
        .linarith only[nd75,rare9,vn]
        .linarith only[rare9,vz75]
        .linarith only[bad,en,g0,ii,lo,mov,pee,rare9,vz75,wi,zz0]
       .linarith only[eu,ki,mov,nd75,pee,vn,zero75,zz1]
      .obtain mov|mov|mov|mov|mov:=mov
       .linarith only[bad,en,g0,ii,ki,mov,pee,pos,vz75,wi,zz0]
       .linarith only[iv,ki,mov,nd75,pee,vn,zero75,zz1]
       .linarith only[bad,en,g0,ii,lo,mov,pee,pos,vz75,wi,zz0]
       .obtain rare9|rare9|rare9|rare9|rare9|rare9|rare9:=rare9
        .linarith only[bad,en,g0,lo,mov,pee,pos,rare9,vz75,wi,zz0]
        .linarith only[nd75,pee,rare9,zz1]
        .linarith only[rare9,zero75]
        .linarith only[bad,g0,lo,mov,nd75,pos,rare9,vz75,wi]
        .linarith only[bad,en,g0,lo,mov,pee,pos,rare9,vz75,wi,zz0]
        .linarith only[rare9,vz75]
        .linarith only[bad,en,g0,ii,lo,mov,pee,rare9,vz75,wi,zz0]
       .linarith only[iv,ki,mov,nd75,pee,vn,zero75,zz1]
     .obtain mov|mov|mov|mov|mov:=mov
      .linarith only[bad,en,g0,ii,ki,mov,pee,pos,vz75,wi,zz0]
      .linarith only[eu,mov,pee,zero75,zz1]
      .linarith only[bad,en,g0,ii,lo,mov,pee,pos,vz75,wi,zz0]
      .obtain rare9|rare9|rare9|rare9|rare9|rare9|rare9:=rare9
       .linarith only[bad,en,g0,lo,mov,pee,pos,rare9,vz75,wi,zz0]
       .linarith only[bad,g0,ii,lo,mov,pee,pos,rare9,vz75,wi,zz0]
       .linarith only[bad,en,g0,ii,lo,mov,pee,pos,rare9,vz75,zz0]
       .linarith only[bad,g0,ii,lo,mov,pee,pos,rare9,vz75,wi,zz0]
       .linarith only[bad,en,g0,lo,mov,pee,pos,rare9,vz75,wi,zz0]
       .linarith only[rare9,vz75]
       .linarith only[bad,en,g0,ii,lo,mov,pee,rare9,vz75,wi,zz0]
      .linarith only[eu,mov,pee,zero75,zz1]
    .linarith only[eu,pee,vz75,zz1]
   .obtain vt75|vt75|vt75:=vt75
    .linarith only[bad,en,g0,ii,ki,lo,pee,pos,so,vt75,zz1]
    .linarith only[bad,en,g0,ii,ki,lo,pee,pos,so,vt75,zz1]
    .linarith only[bad,en,g0,ii,iv,lo,pee,pos,so,vt75,zz1]
 have gp:0<g:=by clear * - ge;omega
 have upp:16<=g:=by clear * - gp pge;omega
 have ve75:v<=0 \/ e=1:=by clear * - ii iv ve;omega
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .suffices answer:0<=8*k+10*r-5*e-1*w-10*g+18*i-14*v+10*(2*D)+1*cash by
   simp only[ueU.value,longRate77x9x845,power75,if_pos gp]
   linarith only[answer]
  by_contra! hn
  have bad:0<=-1-(8*k+10*r-5*e-1*w-10*g+18*i-14*v+10*(2*D)+1*cash):=by clear * - hn;omega
  obtain far|far:=far
  .linarith only[bad,eu,far,gr,ii,lo,pos,so,upp,vn]
  .linarith only[bad,eu,far,ii,iv,ki,lo,pos,so,upp]
 .have vr75:v<=0 \/ 2<=r:=by clear * - ii iv vr;omega
  have dn75:0<=D:=by clear * - mov kn;omega
  let gd43:=8*pg-D
  have gde43:2*gd43=g-2*D:=by unfold gd43;clear * - pge;omega
  let gap43:=pe-1*gd43
  have eq43:2*gap43=r-g+2*D-e:=by unfold gap43;clear * - pee gde43;omega
  suffices answer:0<=8*k+10*r-5*e-1*w-10*g+18*i-14*v+10*(2*D)+1*cash by
   simp only[ueU.value,longRate77x9x845,power75,if_pos gp]
   linarith only[answer]
  by_contra! hn
  have bad:0<=-1-(8*k+10*r-5*e-1*w-10*g+18*i-14*v+10*(2*D)+1*cash):=by clear * - hn;omega
  obtain zz0|zz0:=lt_or_ge gap43 (0:ℤ)
  .obtain zz1|zz1:=lt_or_ge gd43 (1:ℤ)
   .linarith only[eq43,eu,gde43,rn,zz0,zz1]
   .obtain zz2|zz2:=lt_or_ge k (0:ℤ)
    .linarith only[gde43,iv,kn,lg,so,vn,zz1,zz2]
    .linarith only[bad,eq43,eu,iv,lg,pos,so,zz0,zz2]
  .obtain vr75|vr75:=vr75
   .linarith only[bad,eq43,ii,kn,lg,pos,rn,so,vr75,zz0]
   .linarith only[bad,eq43,ii,iv,kn,lg,pos,so,vr75,zz0]
 .have va75:v<=0 \/ a=1:=by clear * - ii iv va;omega
  let half75:=pt/2
  have odd75:0<=D \/ pt=2*half75+1:=by
   by_cases hd:0<=D
   .exact Or.inl hd
   obtain ⟨zz75,hz75⟩:=(ng (by omega)).2
   unfold half75;clear * - hz75 pte;omega
  suffices answer:0<=8*k+10*r-5*e-1*w-10*g+18*i-14*v+10*(2*D)+1*cash by
   simp only[ueU.value,longRate77x9x845,power75,if_pos gp]
   linarith only[answer]
  by_contra! hn
  have bad:0<=-1-(8*k+10*r-5*e-1*w-10*g+18*i-14*v+10*(2*D)+1*cash):=by clear * - hn;omega
  obtain zz0|zz0:=lt_or_ge v (1:ℤ)
  .obtain zz1|zz1:=lt_or_ge pe (6:ℤ)
   .obtain zz2|zz2:=lt_or_ge D (0:ℤ)
    .obtain zz3|zz3:=lt_or_ge pg (2:ℤ)
     .obtain zz4|zz4:=lt_or_ge pe (5:ℤ)
      .linarith only[an,eu,iv,pee,upp,vn,wm,wv,zz4]
      .obtain zz5|zz5:=lt_or_ge k (11:ℤ)
       .obtain zz6|zz6:=lt_or_ge i (1:ℤ)
        .linarith only[an,eu,pee,so,upp,vn,wm,zz1,zz5,zz6]
        .obtain zz7|zz7:=lt_or_ge e (1:ℤ)
         .linarith only[an,iv,pee,upp,vn,wm,wv,zz1,zz7]
         .obtain zz8|zz8:=lt_or_ge k (10:ℤ)
          .obtain zz9|zz9:=lt_or_ge pt (10:ℤ)
           .linarith only[an,eu,iv,pee,pte,so,upp,vn,wm,zz1,zz9]
           .linarith only[iv,pee,pte,so,vn,zz4,zz7,zz8,zz9]
          .linarith only[bad,lo,pee,pge,pos,so,zz0,zz3,zz4,zz6,zz7,zz8]
       .obtain zz6|zz6:=lt_or_ge pt (11:ℤ)
        .linarith only[an,eu,pee,pte,upp,wm,zz1,zz5,zz6]
        .obtain zz7|zz7:=lt_or_ge i (1:ℤ)
         .obtain zz8|zz8:=lt_or_ge k (12:ℤ)
          .linarith only[an,pee,pge,pte,wm,wp,zz1,zz3,zz6,zz7,zz8]
          .obtain zz9|zz9:=lt_or_ge e (1:ℤ)
           .linarith only[an,bad,ii,lo,pee,pos,wm,wp,zz0,zz1,zz8,zz9]
           .linarith only[bad,ii,lo,pee,pge,pos,wp,zz0,zz3,zz4,zz8,zz9]
         .linarith only[bad,en,lo,pee,pge,pos,so,zz0,zz3,zz4,zz5,zz7]
     .linarith only[an,eu,iv,pee,pge,vn,wm,wv,zz1,zz3]
    .linarith only[an,bad,eu,ii,pos,so,upp,vn,wm,wv,zz2]
   .obtain zz2|zz2:=lt_or_ge k (11:ℤ)
    .linarith only[an,bad,lo,pee,pos,so,vn,wm,zz1,zz2]
    .obtain zz3|zz3:=lt_or_ge pt (11:ℤ)
     .obtain zz4|zz4:=lt_or_ge half75 (5:ℤ)
      .obtain odd75|odd75:=odd75
       .linarith only[an,bad,eu,ii,odd75,pee,pos,pte,so,vn,wm,zz1,zz3]
       .linarith only[an,bad,eu,ii,lo,odd75,pos,pte,so,wm,zz0,zz2,zz4]
      .obtain odd75|odd75:=odd75
       .linarith only[an,bad,eu,ii,odd75,pee,pos,pte,so,vn,wm,zz1,zz3]
       .linarith only[odd75,zz3,zz4]
     .obtain zz4|zz4:=lt_or_ge k (12:ℤ)
      .obtain zz5|zz5:=lt_or_ge i (1:ℤ)
       .linarith only[en,pee,pte,so,vn,zz1,zz3,zz4,zz5]
       .obtain zz6|zz6:=lt_or_ge pt (12:ℤ)
        .linarith only[an,bad,eu,lo,pos,pte,so,wm,zz0,zz2,zz5,zz6]
        .obtain zz7|zz7:=lt_or_ge half75 (6:ℤ)
         .obtain odd75|odd75:=odd75
          .linarith only[an,bad,odd75,pee,pos,so,vn,wm,zz1,zz4]
          .linarith only[odd75,zz6,zz7]
         .obtain odd75|odd75:=odd75
          .linarith only[an,bad,odd75,pee,pos,so,vn,wm,zz1,zz4]
          .linarith only[en,iv,odd75,pee,pte,so,vn,zz1,zz4,zz7]
      .obtain zz5|zz5:=lt_or_ge D (0:ℤ)
       .obtain zz6|zz6:=lt_or_ge pg (2:ℤ)
        .linarith only[bad,en,ii,lo,pee,pge,pos,wv,zz0,zz1,zz4,zz6]
        .obtain zz7|zz7:=lt_or_ge i (1:ℤ)
         .obtain zz8|zz8:=lt_or_ge pe (11:ℤ)
          .linarith only[an,eu,pee,pge,vn,wm,wv,zz6,zz7,zz8]
          .obtain zz9|zz9:=lt_or_ge pg (3:ℤ)
           .linarith only[an,bad,en,ii,lo,pee,pge,pos,so,vn,wm,zz8,zz9]
           .linarith only[an,bad,eu,ii,lo,pge,pos,so,vn,wm,wv,zz9]
         .linarith only[an,bad,eu,lo,pge,pos,so,vn,wm,wv,zz6,zz7]
       .linarith only[an,bad,eu,ii,pos,so,vn,wm,wv,zz4,zz5]
  .obtain va75|va75:=va75
   .linarith only[va75,zz0]
   .linarith only[bad,eu,ii,lo,pos,so,upp,va75,wm,wv,zz0]
set_option maxHeartbeats 12000000
def longRate77x9x807 : ueU := ⟨22,31,-45,-1,-31,65,-60,31,0⟩
theorem longRate77x9x807good {j l:ℕ} (lj:l+3<=j) (hl:4<=l) : longRate77x9x807.Good72 2 j l := by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 have hd16:(16:ℤ)∣(2:ℤ)^l:=pow_dvd_pow (2:ℤ) hl
 have lh:(16:ℤ)<=(2:ℤ)^l:=Int.le_of_dvd (by positivity) hd16
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so₀⟩:=ft.st
 have so:4*v-3*i<=2*k-w:=by clear * - so₀ bn;omega
 have mov:0<=(2:ℤ)^l*D \/ k-r+w<= -3*(2:ℤ)^l \/ 3*(2:ℤ)^l<=k-r+w \/ k-r+w=(2:ℤ)^l \/ k-r+w= -(2:ℤ)^l:=by
  by_cases hd:0<=(2:ℤ)^l*D
  .exact Or.inl hd
  exact Or.inr (ng (lt_of_not_ge hd)).1
 have hi9:k-r+w=0 \/ k-r+w<= -(2:ℤ)^l \/ (2:ℤ)^l<=k-r+w:=by clear * - stp;omega
 simp only[cond_true] at cs
 obtain ⟨pg,pge⟩:=(show (128:ℤ)∣g from (show (8:ℤ)*16∣8*(2:ℤ)^l from mul_dvd_mul_left _ hd16).trans gg)
 obtain ⟨pt,pte⟩:=hd16.trans tt
 obtain ⟨pd,pde⟩:=hd16.trans dd
 obtain ⟨pe,pee⟩:=Int.dvd_of_emod_eq_zero er
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .have zero75:0<=w \/ -w<=k:=by clear * - zero;omega
  have vz75:v<=0 \/ 2<=r /\ w<=0:=by clear * - z3 ii iv;omega
  have vt75:v<=0 \/ 0<=w \/ 1-w<=k:=by clear * - z3 ii iv;omega
  have nd:=node g0
  have nd75:i+v<=0 \/ e=0:=by clear * - nd ii vn iv;omega
  have sh:=sharp g0
  have sh75:r<=0 \/ 2<=r \/ w<=0 \/ 2<=w \/ k<=1:=by clear * - sh;omega
  have gp:¬0<g:=by clear * - g0;omega
  let gap43:=pe+8*pd
  have eq43:2*gap43=r+(2:ℤ)^l*D-e:=by unfold gap43;clear * - pee pde;omega
  let half75:=pe+8*pt
  have par9:2*half75=k+w-e:=by unfold half75;clear * - pee pte;omega
  suffices answer:0<=22*k+31*r-45*e-1*w-31*g+65*i-60*v+31*((2:ℤ)^l*D)+2*cash by
   simp only[ueU.value,longRate77x9x807,if_neg gp]
   linarith only[answer]
  by_contra! hn
  have bad:0<=-1-(22*k+31*r-45*e-1*w-31*g+65*i-60*v+31*((2:ℤ)^l*D)+2*cash):=by clear * - hn;omega
  obtain zz0|zz0:=lt_or_ge e (1:ℤ)
  .obtain zz1|zz1:=lt_or_ge i (1:ℤ)
   .obtain zero75|zero75:=zero75
    .obtain zl|zl:=zl
     .obtain vz75|vz75:=vz75
      .obtain hi9|hi9|hi9:=hi9
       .linarith only[bad,g0,hi9,ii,pos,rn,vz75,wi,zl,zz0]
       .linarith only[bad,g0,hi9,ii,ki,lh,pos,vz75,zero75,zl,zz0]
       .linarith only[bad,floor,g0,hi9,lh,lo,rn,vz75,wi,zz0,zz1]
      .linarith only[bad,floor,g0,ii,iv,so,vz75,zl,zz0]
     .linarith only[bad,g0,ii,ki,pos,so,zero75,zl,zz0,zz1]
    .obtain vz75|vz75:=vz75
     .obtain zl|zl:=zl
      .obtain hi9|hi9|hi9:=hi9
       .linarith only[bad,g0,hi9,ii,pos,rn,vz75,wi,zl,zz0]
       .linarith only[bad,g0,hi9,ii,ki,lo,pos,vz75,zero75,zz0]
       .linarith only[bad,floor,g0,hi9,lh,lo,rn,vz75,wi,zz0,zz1]
      .linarith only[bad,g0,ii,ki,pos,vz75,zero75,zl,zz0]
     .obtain zl|zl:=zl
      .linarith only[bad,floor,g0,ii,iv,so,vz75,zl,zz0]
      .obtain vt75|vt75|vt75:=vt75
       .linarith only[bad,g0,ii,ki,pos,vt75,zero75,zl,zz0]
       .linarith only[bad,g0,ki,pos,so,vt75,zl,zz0,zz1]
       .linarith only[bad,g0,ii,iv,pos,so,vt75,zl,zz0]
   .obtain zero75|zero75:=zero75
    .obtain zl|zl:=zl
     .obtain hi9|hi9|hi9:=hi9
      .linarith only[bad,g0,hi9,ii,iv,pos,rn,wi,zl,zz0,zz1]
      .linarith only[bad,g0,hi9,iv,ki,lo,pos,zero75,zz0,zz1]
      .linarith only[bad,floor,g0,hi9,iv,lh,lo,rn,wi,zz0,zz1]
     .linarith only[bad,g0,ii,iv,ki,pos,zero75,zl,zz0,zz1]
    .obtain zl|zl:=zl
     .obtain hi9|hi9|hi9:=hi9
      .linarith only[bad,g0,hi9,ii,iv,pos,rn,wi,zl,zz0,zz1]
      .linarith only[bad,g0,hi9,iv,ki,lh,pos,rn,zl,zz0,zz1]
      .linarith only[bad,floor,g0,hi9,iv,lh,rn,wi,zl,zz0,zz1]
     .linarith only[bad,g0,iv,ki,pos,zero75,zl,zz0,zz1]
  .obtain zz1|zz1:=lt_or_ge gap43 (0:ℤ)
   .obtain zz2|zz2:=lt_or_ge gap43 (-8:ℤ)
    .obtain nd75|nd75:=nd75
     .obtain zl|zl:=zl
      .linarith only[bad,eq43,eu,floor,g0,ii,nd75,rn,wi,zl,zz2]
      .obtain zero75|zero75:=zero75
       .linarith only[eq43,eu,ki,nd75,vn,zero75,zl,zz2]
       .linarith only[eq43,eu,zero75,zl,zz2]
     .linarith only[nd75,zz0]
    .obtain nd75|nd75:=nd75
     .obtain zero75|zero75:=zero75
      .obtain mov|mov|mov|mov|mov:=mov
       .linarith only[eq43,eu,mov,rn,zz1]
       .linarith only[eq43,eu,ki,lh,lo,mov,nd75,vn,zero75,zz1]
       .linarith only[bad,eu,g0,ii,lh,lo,mov,nd75,pos,rn,wi]
       .linarith only[bad,eq43,eu,floor,g0,ii,lh,lo,mov,nd75,wi,zz2]
       .linarith only[eq43,eu,ki,lo,mov,nd75,vn,zero75,zz1]
      .obtain zl|zl:=zl
       .obtain mov|mov|mov|mov|mov:=mov
        .linarith only[eq43,eu,mov,rn,zz1]
        .linarith only[eq43,eu,lh,lo,mov,zero75,zz1]
        .linarith only[bad,eu,floor,g0,ii,lh,lo,mov,nd75,rn,wi]
        .linarith only[bad,eq43,eu,floor,g0,ii,lh,lo,mov,nd75,wi,zz2]
        .linarith only[bad,eu,g0,ii,ki,lh,mov,nd75,pos,zero75,zl]
       .linarith only[eq43,eu,zero75,zl,zz1]
     .linarith only[nd75,zz0]
   .obtain zz2|zz2:=lt_or_ge gap43 (1:ℤ)
    .obtain zz3|zz3:=lt_or_ge half75 (0:ℤ)
     .obtain zero75|zero75:=zero75
      .linarith only[bad,eq43,eu,g0,ki,par9,pos,so,zero75,zz1,zz3]
      .linarith only[eu,par9,zero75,zz3]
     .obtain zz4|zz4:=lt_or_ge k (1:ℤ)
      .linarith only[bad,eq43,g0,par9,pos,so,vn,zz0,zz1,zz3,zz4]
      .obtain nd75|nd75:=nd75
       .linarith only[bad,eq43,eu,g0,ii,nd75,pos,so,zz1,zz4]
       .linarith only[nd75,zz0]
    .obtain nd75|nd75:=nd75
     .linarith only[bad,eq43,eu,g0,ii,ki,nd75,pos,so,zz2]
     .linarith only[nd75,zz0]
 have gp:0<g:=by clear * - ge;omega
 have upp:8*(2:ℤ)^l<=g:=Int.le_of_dvd gp gg
 have ve75:v<=0 \/ e=1:=by clear * - ii iv ve;omega
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .suffices answer:0<=22*k+31*r-45*e-1*w-31*g+65*i-60*v+31*((2:ℤ)^l*D)+2*cash by
   simp only[ueU.value,longRate77x9x807,if_pos gp]
   linarith only[answer]
  by_contra! hn
  have bad:0<=-1-(22*k+31*r-45*e-1*w-31*g+65*i-60*v+31*((2:ℤ)^l*D)+2*cash):=by clear * - hn;omega
  obtain far|far:=far
  .linarith only[bad,eu,far,gr,ii,iv,lh,lo,pos,so,upp]
  .linarith only[bad,eu,far,ii,iv,ki,lh,lo,pos,so,upp]
 .have vr75:v<=0 \/ 2<=r:=by clear * - ii iv vr;omega
  let gd43:=8*pg-pd
  have gde43:16*gd43=g-(2:ℤ)^l*D:=by unfold gd43;clear * - pge pde;omega
  let gap43:=pe-8*gd43
  have eq43:2*gap43=r-g+(2:ℤ)^l*D-e:=by unfold gap43;clear * - pee gde43;omega
  suffices answer:0<=22*k+31*r-45*e-1*w-31*g+65*i-60*v+31*((2:ℤ)^l*D)+2*cash by
   simp only[ueU.value,longRate77x9x807,if_pos gp]
   linarith only[answer]
  by_contra! hn
  have bad:0<=-1-(22*k+31*r-45*e-1*w-31*g+65*i-60*v+31*((2:ℤ)^l*D)+2*cash):=by clear * - hn;omega
  obtain zz0|zz0:=lt_or_ge gap43 (0:ℤ)
  .obtain zz1|zz1:=lt_or_ge gd43 (1:ℤ)
   .linarith only[eq43,eu,gde43,rn,zz0,zz1]
   .linarith only[bad,eq43,eu,gde43,iv,kn,lg,pos,so,zz0,zz1]
  .obtain zz1|zz1:=lt_or_ge gd43 (1:ℤ)
   .obtain zz2|zz2:=lt_or_ge gap43 (1:ℤ)
    .obtain zz3|zz3:=lt_or_ge k (1:ℤ)
     .obtain zz4|zz4:=lt_or_ge e (1:ℤ)
      .linarith only[bad,eq43,ii,kn,pos,rn,so,zz0,zz3,zz4]
      .obtain zz5|zz5:=lt_or_ge gd43 (0:ℤ)
       .linarith only[eq43,eu,gde43,rn,zz2,zz5]
       .linarith only[bad,eq43,gde43,kn,pos,so,vn,zz0,zz3,zz4,zz5]
     .obtain vr75|vr75:=vr75
      .linarith only[bad,eq43,eu,gde43,ii,kn,pos,vr75,zz0,zz1,zz3]
      .linarith only[bad,eu,gde43,ii,iv,kn,pos,so,vr75,zz1]
    .linarith only[bad,eq43,eu,ii,iv,kn,pos,rn,so,zz2]
   .linarith only[bad,eu,gde43,ii,iv,kn,lg,pos,so,zz1]
 .have va75:v<=0 \/ a=1:=by clear * - ii iv va;omega
  have gsplit:g=8*(2:ℤ)^l \/ 16*(2:ℤ)^l<=g:=by
   obtain ⟨u9,h9⟩:=gg
   have z9:0<8*(2:ℤ)^l:=by positivity
   have z10:1<=u9:=(le_of_mul_le_mul_left (by rw[mul_one,<-h9];exact upp) z9)
   by_cases one:u9=1
   .left;rw[h9,one,mul_one]
   right
   have mx:=mul_le_mul_of_nonneg_left (show 2<=u9 by omega) z9.le
   linarith only[h9,mx]
  have tsplit:0<=(2:ℤ)^l*D \/ k-r+w<=9*(2:ℤ)^l \/ 11*(2:ℤ)^l<=k-r+w:=by
   by_cases hd:0<=(2:ℤ)^l*D
   .exact Or.inl hd
   obtain ⟨u9,h9⟩:=(ng (lt_of_not_ge hd)).2
   right
   have pp:0<=2*(2:ℤ)^l:=by positivity
   rcases (show u9<=4 \/ 5<=u9 by omega) with h10|h10
   .left;linarith only[h9,mul_le_mul_of_nonneg_left h10 pp]
   right;linarith only[h9,mul_le_mul_of_nonneg_left h10 pp]
  suffices answer:0<=22*k+31*r-45*e-1*w-31*g+65*i-60*v+31*((2:ℤ)^l*D)+2*cash by
   simp only[ueU.value,longRate77x9x807,if_pos gp]
   linarith only[answer]
  by_contra! hn
  have bad:0<=-1-(22*k+31*r-45*e-1*w-31*g+65*i-60*v+31*((2:ℤ)^l*D)+2*cash):=by clear * - hn;omega
  obtain zz0|zz0:=lt_or_ge v (1:ℤ)
  .obtain zz1|zz1:=lt_or_ge pe (43:ℤ)
   .obtain tsplit|tsplit|tsplit:=tsplit
    .linarith only[an,bad,eu,lh,pee,pos,so,tsplit,upp,vn,wm,wv,zz1]
    .linarith only[an,eu,iv,lh,pee,so,tsplit,upp,vn,wm,zz1]
    .linarith only[an,bad,eu,lh,lo,pee,pos,tsplit,upp,vn,wm,wv,zz1]
   .obtain zz2|zz2:=lt_or_ge i (1:ℤ)
    .obtain zz3|zz3:=lt_or_ge e (1:ℤ)
     .obtain gsplit|gsplit:=gsplit
      .obtain tsplit|tsplit|tsplit:=tsplit
       .linarith only[an,bad,eu,ii,pee,pos,so,tsplit,vn,wm,wv,zz1]
       .linarith only[an,bad,eu,ii,lh,lo,pos,so,tsplit,upp,vn,wm]
       .linarith only[bad,floor,gsplit,ii,lo,pee,pos,tsplit,vn,wm,wv,zz1,zz2,zz3]
      .linarith only[an,bad,gsplit,ii,lh,lo,pos,so,vn,wm,wv,zz3]
     .obtain zz4|zz4:=lt_or_ge pt (12:ℤ)
      .obtain gsplit|gsplit:=gsplit
       .obtain tsplit|tsplit|tsplit:=tsplit
        .linarith only[an,bad,eu,ii,pee,pos,so,tsplit,vn,wm,wv,zz1]
        .linarith only[an,bad,eu,ii,lh,lo,pos,so,tsplit,upp,vn,wm]
        .linarith only[bad,floor,gsplit,lo,pee,pte,tsplit,wp,zz0,zz1,zz2,zz3,zz4]
       .linarith only[an,bad,eu,floor,gsplit,lo,pee,so,vn,wm,wp,zz1,zz2]
      .obtain zz5|zz5:=lt_or_ge pe (46:ℤ)
       .linarith only[an,bad,eu,floor,lo,pee,pte,upp,wm,wp,zz0,zz2,zz4,zz5]
       .obtain zz6|zz6:=lt_or_ge pg (2:ℤ)
        .linarith only[bad,floor,lo,pee,pge,pte,upp,wp,zz0,zz2,zz3,zz4,zz5,zz6]
        .obtain gsplit|gsplit:=gsplit
         .obtain tsplit|tsplit|tsplit:=tsplit
          .linarith only[an,bad,eu,ii,pee,pos,so,tsplit,vn,wm,wv,zz1]
          .linarith only[an,bad,eu,ii,lh,lo,pos,so,tsplit,upp,vn,wm]
          .linarith only[an,bad,eu,floor,gsplit,lo,pge,tsplit,wm,wp,zz0,zz2,zz6]
         .linarith only[an,bad,eu,gsplit,ii,lo,pge,pos,so,wm,wp,zz0,zz6]
    .obtain gsplit|gsplit:=gsplit
     .obtain tsplit|tsplit|tsplit:=tsplit
      .linarith only[an,bad,eu,ii,pee,pos,so,tsplit,vn,wm,wv,zz1]
      .linarith only[an,bad,eu,ii,lh,lo,pos,so,tsplit,upp,vn,wm]
      .linarith only[an,bad,eu,gsplit,lh,lo,pos,tsplit,vn,wm,wv,zz2]
     .linarith only[an,bad,eu,gsplit,ii,lh,lo,pge,pos,so,wm,wp,zz0]
  .obtain gsplit|gsplit:=gsplit
   .obtain tsplit|tsplit|tsplit:=tsplit
    .linarith only[an,bad,eu,ii,lh,pos,so,tsplit,upp,wm,wv,zz0]
    .linarith only[an,bad,eu,ii,lh,lo,pos,so,tsplit,upp,vn,wm]
    .linarith only[bad,eu,floor,gsplit,ii,lh,lo,pos,tsplit,wv,zz0]
   .linarith only[an,bad,eu,gsplit,ii,lh,lo,pos,so,wm,wv,zz0]
set_option maxHeartbeats 12000000
def longRate77x9x598 : ueU := ⟨21,24,-14,-3,-24,24,-49,24,0⟩
theorem longRate77x9x598good {j l:ℕ} (lj:l+3<=j) (hl:l=3) : longRate77x9x598.GoodLow9 1 j l := by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor fee9 low
 have power75:(2:ℤ)^l=8:=by rw[hl];decide
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so₀⟩:=ft.st
 have so:4*v-3*i<=2*k-w:=by clear * - so₀ bn;omega
 simp only[power75,cond_true] at lo gg tt ng cs
 have mov:0<=D \/ k-r+w<= -3*8 \/ 3*8<=k-r+w \/ k-r+w=8 \/ k-r+w= -8:=by
  by_cases hd:0<=D
  .exact Or.inl hd
  exact Or.inr (ng (by omega)).1
 obtain ⟨pg,pge⟩:=gg
 obtain ⟨pt,pte⟩:=tt
 obtain ⟨pe,pee⟩:=Int.dvd_of_emod_eq_zero er
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .have zero75:0<=w \/ -w<=k:=by clear * - zero;omega
  have vz75:v<=0 \/ 2<=r /\ w<=0:=by clear * - z3 ii iv;omega
  have vt75:v<=0 \/ 0<=w \/ 1-w<=k:=by clear * - z3 ii iv;omega
  have rare9:k<=1 \/ 1<=r \/ w<= -1 \/ 1<=w \/ 1 <= i \/ 1<=v \/ 4<=cash /\ 20*k-43<=cash:=by
   clear * - ii vn rn g0 fee9
   by_cases ck:2<=k /\ r=0 /\ w=0 /\ i=0 /\ v=0
   .obtain ⟨hc,hr,hw,hi,hv⟩:=ck
    have :=fee9 hc hr hw g0 hi hv
    omega
   omega
  have low9:k<=5 \/ 1<=r \/ w<=0 \/ 2<=w \/ i<=0 \/ 20*k-54<=cash:=by
   clear * - ii vn rn g0 iv low
   by_cases ck:6<=k /\ r=0 /\ w=1 /\ i=1
   .obtain ⟨hc,hr,hw,hi⟩:=ck
    have :=low hc hr hw g0 hi
    omega
   omega
  have nd:=node g0
  have nd75:i+v<=0 \/ e=0:=by clear * - nd ii vn iv;omega
  have sh:=sharp g0
  have sh75:r<=0 \/ 2<=r \/ w<=0 \/ 2<=w \/ k<=1:=by clear * - sh;omega
  have gp:¬0<g:=by clear * - g0;omega
  suffices answer:0<=21*k+24*r-14*e-3*w-24*g+24*i-49*v+24*(8*D)+1*cash by
   simp only[ueU.value,longRate77x9x598,power75,if_neg gp]
   linarith only[answer]
  by_contra! hn
  have bad:0<=-1-(21*k+24*r-14*e-3*w-24*g+24*i-49*v+24*(8*D)+1*cash):=by clear * - hn;omega
  obtain zz0|zz0:=lt_or_ge e (1:ℤ)
  .obtain zz1|zz1:=lt_or_ge pe (1:ℤ)
   .obtain vz75|vz75:=vz75
    .obtain zero75|zero75:=zero75
     .obtain mov|mov|mov|mov|mov:=mov
      .linarith only[bad,g0,ki,mov,pos,rn,so,vz75,zz0]
      .linarith only[iv,ki,mov,pee,vn,zero75,zz0,zz1]
      .linarith only[bad,floor,g0,iv,lo,mov,rn,vz75,wi,zz0]
      .obtain low9|low9|low9|low9|low9|low9:=low9
       .linarith only[iv,low9,mov,vn,wi]
       .linarith only[low9,pee,zz0,zz1]
       .linarith only[bad,floor,g0,lo,low9,mov,pos,rn,vz75,zz0]
       .linarith only[iv,low9,pee,vn,wi,zz0,zz1]
       .linarith only[bad,floor,g0,lo,low9,mov,rn,vz75,wi,zz0]
       .linarith only[bad,g0,iv,lo,low9,mov,rn,vz75,wi,zz0]
      .linarith only[iv,ki,mov,pee,vn,zero75,zz0,zz1]
     .obtain mov|mov|mov|mov|mov:=mov
      .linarith only[bad,g0,ki,mov,pos,rn,so,vz75,zz0]
      .linarith only[mov,pee,zero75,zz0,zz1]
      .linarith only[bad,floor,g0,iv,lo,mov,rn,vz75,wi,zz0]
      .obtain low9|low9|low9|low9|low9|low9:=low9
       .linarith only[iv,low9,mov,vn,wi]
       .linarith only[low9,pee,zz0,zz1]
       .linarith only[bad,floor,g0,lo,low9,mov,pos,rn,vz75,zz0]
       .linarith only[iv,low9,pee,vn,wi,zz0,zz1]
       .linarith only[bad,floor,g0,lo,low9,mov,rn,vz75,wi,zz0]
       .linarith only[bad,g0,iv,lo,low9,mov,rn,vz75,wi,zz0]
      .linarith only[bad,g0,ki,lo,mov,pos,vz75,zero75,zz0]
    .linarith only[pee,vz75,zz0,zz1]
   .obtain zz2|zz2:=lt_or_ge i (1:ℤ)
    .obtain zero75|zero75:=zero75
     .obtain mov|mov|mov|mov|mov:=mov
      .linarith only[bad,en,g0,iv,mov,pee,pos,so,zero75,zz1,zz2]
      .linarith only[bad,g0,lo,mov,pos,so,vn,zero75,zz0,zz2]
      .linarith only[bad,en,g0,ii,iv,lo,mov,pee,pos,wi,zz1]
      .obtain vz75|vz75:=vz75
       .linarith only[bad,en,floor,g0,lo,mov,pee,vz75,wi,zz1,zz2]
       .linarith only[bad,en,floor,g0,ii,iv,lo,mov,pee,vz75,zz1]
      .linarith only[bad,g0,ki,lo,mov,pos,so,zero75,zz0,zz2]
     .obtain vz75|vz75:=vz75
      .obtain mov|mov|mov|mov|mov:=mov
       .linarith only[bad,g0,ki,mov,pos,rn,so,vz75,zz0]
       .linarith only[bad,floor,g0,ki,lo,mov,vz75,zero75,zz0,zz2]
       .linarith only[bad,en,g0,lo,mov,pee,pos,vz75,wi,zz1]
       .linarith only[bad,en,g0,lo,mov,pee,pos,vz75,wi,zz1]
       .linarith only[bad,g0,ki,lo,mov,pos,vz75,zero75,zz0]
      .obtain mov|mov|mov|mov|mov:=mov
       .linarith only[bad,g0,ii,iv,mov,pos,so,vz75,zero75,zz0]
       .linarith only[bad,floor,g0,ii,iv,ki,lo,mov,zero75,zz0]
       .linarith only[bad,floor,g0,ii,iv,lo,mov,vz75,zz0]
       .linarith only[bad,floor,g0,ii,iv,lo,mov,vz75,zz0]
       .obtain vt75|vt75|vt75:=vt75
        .linarith only[bad,g0,ki,lo,mov,pos,vt75,zero75,zz0]
        .linarith only[bad,g0,ki,lo,mov,pos,so,vt75,zz0,zz2]
        .linarith only[bad,g0,ii,iv,lo,mov,pos,so,vt75,zz0]
    .obtain zz3|zz3:=lt_or_ge pe (4:ℤ)
     .obtain zero75|zero75:=zero75
      .obtain mov|mov|mov|mov|mov:=mov
       .linarith only[bad,g0,iv,ki,mov,pos,rn,so,zz0,zz2]
       .linarith only[bad,g0,iv,ki,lo,mov,pos,zero75,zz0,zz2]
       .linarith only[bad,en,floor,g0,iv,lo,mov,pee,wi,zz1,zz2]
       .linarith only[bad,en,g0,iv,lo,mov,pee,pos,wi,zz1,zz2]
       .linarith only[iv,ki,mov,pee,vn,zero75,zz0,zz3]
      .obtain mov|mov|mov|mov|mov:=mov
       .linarith only[bad,en,g0,ii,iv,mov,pee,pos,so,zero75,zz0,zz1]
       .linarith only[bad,g0,iv,ki,lo,mov,pos,zero75,zz0,zz2]
       .linarith only[bad,en,floor,g0,iv,lo,mov,pee,wi,zz1,zz2]
       .linarith only[bad,en,g0,iv,lo,mov,pee,pos,wi,zz1,zz2]
       .linarith only[mov,pee,zero75,zz0,zz3]
     .linarith only[bad,en,g0,iv,ki,lo,pee,pos,so,zz2,zz3]
  .obtain zz1|zz1:=lt_or_ge pe (4:ℤ)
   .obtain zz2|zz2:=lt_or_ge pe (0:ℤ)
    .linarith only[eu,pee,rn,zz2]
    .obtain nd75|nd75:=nd75
     .obtain zero75|zero75:=zero75
      .obtain mov|mov|mov|mov|mov:=mov
       .linarith only[bad,g0,ii,ki,mov,nd75,pee,pos,so,zz0,zz2]
       .linarith only[bad,eu,g0,ii,ki,lo,mov,nd75,pos,zero75]
       .linarith only[bad,floor,g0,ii,lo,mov,nd75,pee,wi,zz0,zz2]
       .linarith only[bad,floor,g0,ii,lo,mov,nd75,pee,wi,zz0,zz2]
       .linarith only[eu,ki,mov,nd75,pee,vn,zero75,zz1]
      .obtain mov|mov|mov|mov|mov:=mov
       .linarith only[bad,g0,ii,ki,mov,nd75,pee,pos,wi,zz0,zz2]
       .linarith only[eu,mov,pee,zero75,zz1]
       .linarith only[bad,floor,g0,ii,lo,mov,nd75,pee,wi,zz0,zz2]
       .linarith only[bad,floor,g0,ii,lo,mov,nd75,pee,wi,zz0,zz2]
       .linarith only[eu,mov,pee,zero75,zz1]
     .linarith only[nd75,zz0]
   .obtain nd75|nd75:=nd75
    .linarith only[bad,g0,ii,ki,lo,nd75,pee,pos,so,zz0,zz1]
    .linarith only[nd75,zz0]
 have gp:0<g:=by clear * - ge;omega
 have upp:64<=g:=by clear * - gp pge;omega
 have ve75:v<=0 \/ e=1:=by clear * - ii iv ve;omega
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .suffices answer:0<=21*k+24*r-14*e-3*w-24*g+24*i-49*v+24*(8*D)+1*cash by
   simp only[ueU.value,longRate77x9x598,power75,if_pos gp]
   linarith only[answer]
  by_contra! hn
  have bad:0<=-1-(21*k+24*r-14*e-3*w-24*g+24*i-49*v+24*(8*D)+1*cash):=by clear * - hn;omega
  obtain far|far:=far
  .linarith only[bad,eu,far,gr,iv,lo,pos,so,upp,vn]
  .linarith only[bad,eu,far,ii,iv,ki,lo,pos,so,upp]
 .have vr75:v<=0 \/ 2<=r:=by clear * - ii iv vr;omega
  have dn75:0<=D:=by clear * - mov kn;omega
  let gd43:=8*pg-D
  have gde43:8*gd43=g-8*D:=by unfold gd43;clear * - pge;omega
  let gap43:=pe-4*gd43
  have eq43:2*gap43=r-g+8*D-e:=by unfold gap43;clear * - pee gde43;omega
  suffices answer:0<=21*k+24*r-14*e-3*w-24*g+24*i-49*v+24*(8*D)+1*cash by
   simp only[ueU.value,longRate77x9x598,power75,if_pos gp]
   linarith only[answer]
  by_contra! hn
  have bad:0<=-1-(21*k+24*r-14*e-3*w-24*g+24*i-49*v+24*(8*D)+1*cash):=by clear * - hn;omega
  obtain zz0|zz0:=lt_or_ge gap43 (0:ℤ)
  .obtain zz1|zz1:=lt_or_ge gd43 (1:ℤ)
   .linarith only[eq43,eu,gde43,rn,zz0,zz1]
   .obtain zz2|zz2:=lt_or_ge k (2:ℤ)
    .linarith only[gde43,iv,kn,lg,so,vn,zz1,zz2]
    .linarith only[bad,eq43,eu,iv,lg,pos,so,zz0,zz2]
  .obtain vr75|vr75:=vr75
   .linarith only[bad,en,eq43,kn,pos,rn,so,vr75,zz0]
   .obtain ve75|ve75:=ve75
    .linarith only[bad,en,eq43,kn,pos,so,ve75,vr75,zz0]
    .linarith only[bad,eq43,ii,iv,kn,pos,so,ve75,vr75,zz0]
 .have va75:v<=0 \/ a=1:=by clear * - ii iv va;omega
  let half75:=pt/2
  have odd75:0<=D \/ pt=2*half75+1:=by
   by_cases hd:0<=D
   .exact Or.inl hd
   obtain ⟨zz75,hz75⟩:=(ng (by omega)).2
   unfold half75;clear * - hz75 pte;omega
  suffices answer:0<=21*k+24*r-14*e-3*w-24*g+24*i-49*v+24*(8*D)+1*cash by
   simp only[ueU.value,longRate77x9x598,power75,if_pos gp]
   linarith only[answer]
  by_contra! hn
  have bad:0<=-1-(21*k+24*r-14*e-3*w-24*g+24*i-49*v+24*(8*D)+1*cash):=by clear * - hn;omega
  obtain zz0|zz0:=lt_or_ge i (1:ℤ)
  .obtain zz1|zz1:=lt_or_ge pe (24:ℤ)
   .obtain zz2|zz2:=lt_or_ge D (0:ℤ)
    .obtain zz3|zz3:=lt_or_ge pt (10:ℤ)
     .linarith only[an,eu,pee,pte,so,upp,vn,wm,zz0,zz1,zz3]
     .obtain zz4|zz4:=lt_or_ge k (44:ℤ)
      .obtain zz5|zz5:=lt_or_ge v (1:ℤ)
       .obtain zz6|zz6:=lt_or_ge pt (11:ℤ)
        .obtain zz7|zz7:=lt_or_ge k (43:ℤ)
         .obtain zz8|zz8:=lt_or_ge pe (23:ℤ)
          .obtain zz9|zz9:=lt_or_ge k (42:ℤ)
           .linarith only[an,pte,so,upp,vn,wm,zz0,zz3,zz9]
           .obtain zz10|zz10:=lt_or_ge half75 (5:ℤ)
            .obtain odd75|odd75:=odd75
             .linarith only[odd75,zz2]
             .linarith only[odd75,zz10,zz3]
            .obtain odd75|odd75:=odd75
             .linarith only[odd75,zz2]
             .linarith only[odd75,zz10,zz6]
          .obtain zz9|zz9:=lt_or_ge half75 (5:ℤ)
           .obtain odd75|odd75:=odd75
            .linarith only[odd75,zz2]
            .linarith only[odd75,zz3,zz9]
           .obtain odd75|odd75:=odd75
            .linarith only[odd75,zz2]
            .linarith only[odd75,zz6,zz9]
         .linarith only[an,bad,eu,ii,lo,pee,pos,pte,wm,zz1,zz5,zz6,zz7]
        .linarith only[an,pte,so,upp,vn,wm,zz0,zz4,zz6]
       .linarith only[an,pte,so,upp,wm,zz0,zz3,zz4,zz5]
      .obtain zz5|zz5:=lt_or_ge pt (11:ℤ)
       .obtain va75|va75:=va75
        .linarith only[an,bad,eu,ii,lo,pee,pos,pte,va75,wm,zz1,zz4,zz5]
        .linarith only[bad,eu,ii,iv,lo,pee,pos,pte,va75,wm,zz1,zz4,zz5]
       .obtain zz6|zz6:=lt_or_ge pg (2:ℤ)
        .obtain zz7|zz7:=lt_or_ge pe (22:ℤ)
         .obtain zz8|zz8:=lt_or_ge e (1:ℤ)
          .linarith only[an,pee,upp,vn,wm,wv,zz0,zz7,zz8]
          .obtain zz9|zz9:=lt_or_ge pe (21:ℤ)
           .linarith only[an,eu,pee,upp,vn,wm,wv,zz0,zz9]
           .obtain zz10|zz10:=lt_or_ge k (46:ℤ)
            .linarith only[pee,pge,pte,wp,zz0,zz10,zz5,zz6,zz8,zz9]
            .obtain va75|va75:=va75
             .linarith only[bad,ii,lo,pee,pge,pos,va75,wp,zz10,zz6,zz8,zz9]
             .linarith only[bad,eu,ii,lo,pee,pge,pos,upp,va75,wm,wp,wv,zz0,zz10,zz6,zz7,zz8,zz9]
         .linarith only[bad,lo,pee,pge,pos,pte,vn,wp,wv,zz5,zz6,zz7]
        .linarith only[an,eu,pee,pge,vn,wm,wv,zz0,zz1,zz6]
    .linarith only[an,bad,eu,pos,so,upp,vn,wm,wv,zz0,zz2]
   .obtain zz2|zz2:=lt_or_ge k (43:ℤ)
    .linarith only[an,bad,eu,lo,pee,pos,so,vn,wm,zz0,zz1,zz2]
    .obtain zz3|zz3:=lt_or_ge pe (25:ℤ)
     .obtain zz4|zz4:=lt_or_ge pt (11:ℤ)
      .obtain zz5|zz5:=lt_or_ge half75 (5:ℤ)
       .obtain odd75|odd75:=odd75
        .linarith only[an,bad,eu,iv,odd75,pee,pos,pte,so,wm,zz0,zz1,zz4]
        .linarith only[an,bad,eu,ii,iv,lo,odd75,pee,pos,pte,wm,zz2,zz3,zz5]
       .obtain odd75|odd75:=odd75
        .linarith only[an,bad,eu,iv,odd75,pee,pos,pte,so,wm,zz0,zz1,zz4]
        .linarith only[odd75,zz4,zz5]
      .obtain zz5|zz5:=lt_or_ge v (1:ℤ)
       .obtain zz6|zz6:=lt_or_ge k (49:ℤ)
        .obtain zz7|zz7:=lt_or_ge D (0:ℤ)
         .obtain zz8|zz8:=lt_or_ge pt (12:ℤ)
          .obtain zz9|zz9:=lt_or_ge k (47:ℤ)
           .obtain zz10|zz10:=lt_or_ge pg (2:ℤ)
            .linarith only[bad,en,ii,lo,pee,pge,pos,pte,zz1,zz10,zz2,zz5,zz8]
            .linarith only[an,eu,pee,pge,pte,wm,zz10,zz2,zz3,zz8]
           .linarith only[an,bad,eu,ii,lo,pee,pos,pte,wm,zz3,zz5,zz8,zz9]
          .obtain zz9|zz9:=lt_or_ge half75 (6:ℤ)
           .obtain odd75|odd75:=odd75
            .linarith only[odd75,zz7]
            .linarith only[odd75,zz8,zz9]
           .obtain odd75|odd75:=odd75
            .linarith only[odd75,zz7]
            .linarith only[en,odd75,pee,pte,so,vn,zz0,zz1,zz6,zz9]
         .linarith only[an,bad,eu,pee,pos,so,vn,wm,zz0,zz1,zz6,zz7]
        .obtain zz7|zz7:=lt_or_ge D (0:ℤ)
         .obtain zz8|zz8:=lt_or_ge pt (13:ℤ)
          .obtain zz9|zz9:=lt_or_ge half75 (6:ℤ)
           .obtain odd75|odd75:=odd75
            .linarith only[odd75,zz7]
            .linarith only[an,bad,eu,floor,lo,odd75,pee,pte,wm,zz0,zz3,zz5,zz6,zz9]
           .obtain odd75|odd75:=odd75
            .linarith only[odd75,zz7]
            .linarith only[odd75,zz8,zz9]
          .linarith only[an,bad,eu,floor,lo,pee,pte,vn,wm,wv,zz0,zz3,zz8]
         .linarith only[an,bad,eu,floor,pee,vn,wm,wv,zz0,zz3,zz6,zz7]
       .obtain zz6|zz6:=lt_or_ge D (0:ℤ)
        .obtain zz7|zz7:=lt_or_ge pt (12:ℤ)
         .obtain zz8|zz8:=lt_or_ge pg (2:ℤ)
          .linarith only[bad,en,ii,iv,lo,pee,pge,pos,pte,so,zz1,zz4,zz8]
          .linarith only[an,eu,pee,pge,pte,wm,zz2,zz3,zz7,zz8]
         .obtain va75|va75:=va75
          .linarith only[va75,zz5]
          .linarith only[bad,eu,lo,pee,pos,pte,va75,wm,wv,zz0,zz3,zz5,zz7]
        .linarith only[an,bad,eu,ii,pee,pos,wm,wv,zz2,zz3,zz5,zz6]
     .obtain zz4|zz4:=lt_or_ge D (0:ℤ)
      .obtain zz5|zz5:=lt_or_ge pt (13:ℤ)
       .obtain zz6|zz6:=lt_or_ge k (51:ℤ)
        .obtain zz7|zz7:=lt_or_ge pt (12:ℤ)
         .obtain zz8|zz8:=lt_or_ge pe (26:ℤ)
          .obtain zz9|zz9:=lt_or_ge k (47:ℤ)
           .obtain zz10|zz10:=lt_or_ge pt (11:ℤ)
            .linarith only[an,bad,eu,iv,lo,pee,pos,pte,so,wm,zz0,zz10,zz3]
            .obtain zz11|zz11:=lt_or_ge pg (2:ℤ)
             .linarith only[bad,en,ii,iv,lo,pee,pge,pos,pte,zz11,zz2,zz3,zz7]
             .linarith only[an,pge,pte,so,vn,wm,zz0,zz10,zz11,zz9]
           .obtain va75|va75:=va75
            .linarith only[an,bad,eu,ii,lo,pee,pos,pte,va75,wm,zz7,zz8,zz9]
            .linarith only[bad,eu,iv,lo,pee,pos,pte,so,va75,wm,zz0,zz3,zz7]
          .linarith only[an,bad,eu,iv,lo,pee,pos,pte,so,wm,zz0,zz7,zz8]
         .obtain zz8|zz8:=lt_or_ge half75 (6:ℤ)
          .obtain odd75|odd75:=odd75
           .linarith only[odd75,zz4]
           .linarith only[odd75,zz7,zz8]
          .obtain odd75|odd75:=odd75
           .linarith only[odd75,zz4]
           .linarith only[odd75,zz5,zz8]
        .obtain zz7|zz7:=lt_or_ge v (1:ℤ)
         .linarith only[an,bad,eu,ii,lo,pos,pte,so,wm,zz5,zz6,zz7]
         .obtain zz8|zz8:=lt_or_ge pe (26:ℤ)
          .obtain va75|va75:=va75
           .linarith only[va75,zz7]
           .linarith only[bad,eu,ii,iv,lo,pee,pos,pte,va75,wm,zz5,zz6,zz8]
          .obtain zz9|zz9:=lt_or_ge half75 (6:ℤ)
           .obtain odd75|odd75:=odd75
            .linarith only[odd75,zz4]
            .linarith only[an,bad,eu,ii,iv,lo,odd75,pos,pte,so,wm,zz6,zz9]
           .obtain odd75|odd75:=odd75
            .linarith only[odd75,zz4]
            .linarith only[odd75,zz5,zz9]
       .obtain zz6|zz6:=lt_or_ge pe (27:ℤ)
        .obtain zz7|zz7:=lt_or_ge v (1:ℤ)
         .obtain zz8|zz8:=lt_or_ge pt (14:ℤ)
          .obtain zz9|zz9:=lt_or_ge pe (26:ℤ)
           .obtain zz10|zz10:=lt_or_ge pg (2:ℤ)
            .linarith only[bad,en,floor,lo,pee,pge,pte,wp,zz0,zz10,zz3,zz5,zz7]
            .linarith only[an,eu,pee,pge,pte,so,vn,wm,zz0,zz10,zz8,zz9]
           .obtain zz10|zz10:=lt_or_ge k (53:ℤ)
            .obtain zz11|zz11:=lt_or_ge pg (2:ℤ)
             .linarith only[bad,en,ii,lo,pee,pge,pos,pte,zz11,zz2,zz7,zz8,zz9]
             .linarith only[an,eu,pee,pge,pte,wm,zz11,zz2,zz6,zz8]
            .obtain zz11|zz11:=lt_or_ge pg (2:ℤ)
             .linarith only[bad,en,ii,lo,pee,pge,pos,pte,zz10,zz11,zz7,zz8,zz9]
             .linarith only[an,eu,pee,pge,pte,wm,zz10,zz11,zz6,zz8]
          .linarith only[an,bad,eu,floor,lo,pee,pte,vn,wm,wv,zz0,zz6,zz8]
         .linarith only[an,bad,eu,lo,pee,pos,pte,wm,wv,zz0,zz5,zz6,zz7]
        .obtain zz7|zz7:=lt_or_ge k (56:ℤ)
         .obtain zz8|zz8:=lt_or_ge pt (14:ℤ)
          .obtain zz9|zz9:=lt_or_ge k (55:ℤ)
           .obtain zz10|zz10:=lt_or_ge v (1:ℤ)
            .obtain zz11|zz11:=lt_or_ge pe (29:ℤ)
             .obtain zz12|zz12:=lt_or_ge e (1:ℤ)
              .obtain zz13|zz13:=lt_or_ge pe (28:ℤ)
               .obtain zz14|zz14:=lt_or_ge k (53:ℤ)
                .linarith only[en,pee,pte,so,vn,zz0,zz14,zz5,zz6]
                .obtain zz15|zz15:=lt_or_ge pg (2:ℤ)
                 .linarith only[bad,en,ii,lo,pee,pge,pos,pte,zz10,zz14,zz15,zz6,zz8]
                 .linarith only[an,pee,pge,pte,wm,zz12,zz13,zz14,zz15,zz8]
               .linarith only[an,bad,lo,pee,pos,pte,so,wm,zz0,zz10,zz12,zz13,zz8]
              .obtain zz13|zz13:=lt_or_ge k (54:ℤ)
               .obtain zz14|zz14:=lt_or_ge pg (2:ℤ)
                .linarith only[an,bad,ii,lo,pee,pge,pos,pte,so,upp,vn,wm,wp,zz0,zz1,zz10,zz12,zz14,zz5]
                .linarith only[an,pge,pte,so,vn,wm,zz0,zz13,zz14,zz5]
               .linarith only[an,bad,eu,ii,lo,pee,pos,pte,wm,zz10,zz11,zz13,zz8]
             .linarith only[an,bad,lo,pee,pos,pte,so,vn,wm,zz0,zz11,zz5,zz9]
            .obtain ve75|ve75:=ve75
             .linarith only[ve75,zz10]
             .linarith only[pee,pte,so,ve75,zz0,zz10,zz5,zz6,zz9]
           .obtain va75|va75:=va75
            .linarith only[an,bad,eu,ii,lo,pos,pte,so,va75,wm,zz8,zz9]
            .linarith only[bad,eu,ii,iv,lo,pos,pte,so,va75,wm,zz8,zz9]
          .linarith only[en,pee,pte,so,vn,zz0,zz6,zz7,zz8]
         .obtain zz8|zz8:=lt_or_ge half75 (7:ℤ)
          .obtain odd75|odd75:=odd75
           .linarith only[odd75,zz4]
           .linarith only[an,bad,eu,ii,iv,lo,odd75,pos,pte,so,wm,zz7,zz8]
          .obtain zz9|zz9:=lt_or_ge pg (2:ℤ)
           .linarith only[an,bad,eu,ii,iv,lo,pge,pos,wm,wv,zz7,zz9]
           .linarith only[an,bad,eu,lo,pge,pos,so,vn,wm,wv,zz0,zz9]
      .linarith only[an,bad,eu,pos,so,vn,wm,wv,zz0,zz2,zz4]
  .obtain zz1|zz1:=lt_or_ge pe (21:ℤ)
   .linarith only[an,eu,iv,pee,upp,vn,wm,wv,zz1]
   .obtain zz2|zz2:=lt_or_ge D (0:ℤ)
    .obtain zz3|zz3:=lt_or_ge pt (11:ℤ)
     .obtain zz4|zz4:=lt_or_ge pe (22:ℤ)
      .linarith only[an,eu,iv,pee,pte,so,upp,vn,wm,zz3,zz4]
      .obtain zz5|zz5:=lt_or_ge e (1:ℤ)
       .obtain zz6|zz6:=lt_or_ge pe (23:ℤ)
        .linarith only[an,iv,pee,pte,so,upp,vn,wm,zz3,zz5,zz6]
        .obtain zz7|zz7:=lt_or_ge half75 (5:ℤ)
         .obtain odd75|odd75:=odd75
          .linarith only[odd75,zz2]
          .linarith only[an,bad,iv,lo,odd75,pos,pte,so,upp,vn,wm,zz5,zz7]
         .obtain odd75|odd75:=odd75
          .linarith only[odd75,zz2]
          .linarith only[odd75,zz3,zz7]
       .obtain zz6|zz6:=lt_or_ge k (42:ℤ)
        .obtain zz7|zz7:=lt_or_ge pt (10:ℤ)
         .obtain zz8|zz8:=lt_or_ge pe (24:ℤ)
          .linarith only[an,eu,iv,pee,pte,so,upp,vn,wm,zz7,zz8]
          .linarith only[an,bad,eu,iv,lo,pee,pos,pte,so,vn,wm,zz7,zz8]
         .obtain zz8|zz8:=lt_or_ge pe (23:ℤ)
          .obtain zz9|zz9:=lt_or_ge k (41:ℤ)
           .linarith only[iv,pee,pte,so,vn,zz4,zz5,zz7,zz9]
           .obtain zz10|zz10:=lt_or_ge half75 (5:ℤ)
            .obtain odd75|odd75:=odd75
             .linarith only[odd75,zz2]
             .linarith only[odd75,zz10,zz7]
            .obtain odd75|odd75:=odd75
             .linarith only[odd75,zz2]
             .linarith only[odd75,zz10,zz3]
          .linarith only[iv,pee,pte,so,vn,zz5,zz6,zz7,zz8]
        .obtain zz7|zz7:=lt_or_ge half75 (5:ℤ)
         .obtain odd75|odd75:=odd75
          .linarith only[odd75,zz2]
          .linarith only[an,bad,eu,iv,lo,odd75,pos,pte,so,wm,zz0,zz6,zz7]
         .obtain odd75|odd75:=odd75
          .linarith only[odd75,zz2]
          .linarith only[odd75,zz3,zz7]
     .obtain zz4|zz4:=lt_or_ge pg (2:ℤ)
      .obtain zz5|zz5:=lt_or_ge pe (22:ℤ)
       .obtain zz6|zz6:=lt_or_ge e (1:ℤ)
        .linarith only[an,iv,pee,upp,vn,wm,wv,zz5,zz6]
        .obtain zz7|zz7:=lt_or_ge k (45:ℤ)
         .linarith only[iv,pee,pge,pte,vn,wp,zz1,zz3,zz4,zz6,zz7]
         .linarith only[bad,iv,lo,pee,pge,pos,wp,zz0,zz1,zz4,zz6,zz7]
       .linarith only[bad,en,iv,lo,pee,pge,pos,pte,wp,zz0,zz3,zz4,zz5]
      .linarith only[an,bad,eu,iv,lo,pge,pos,so,vn,wm,wv,zz4]
    .linarith only[an,bad,eu,iv,pos,so,upp,vn,wm,wv,zz2]
end ProximityPrize.SubmissionBinaryLower.T60
