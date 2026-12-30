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
import ProximityPrize.SubmissionBinaryLower.BetaReceiptEarlyOther76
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
private theorem _qLB {a b:Int} (h:b < a -> False) : a <= b := Int.not_lt.mp h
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
private abbrev _ra:FQ.R:=(_l (_k 0) _v6)
private abbrev _rb:FQ.R:=(_l (_k 0) _v5)
private abbrev _rc:FQ.R:=(_l (_k 0) _v7)
private abbrev _rd:FQ.R:=(_l (_k 0) (_a (_s (_s (_m 2 _v3) _v9) (_m 4 _v4)) (_m 3 _v5)))
private abbrev _re:FQ.R:=(_l (_k 0) (_s (_s (_k 1) _v5) _v4))
private abbrev _rf:FQ.R:=(_l (_k 0) (_s (_k 1) _v1))
private abbrev _rg:FQ.R:=(_l (_k 0) (_a _v8 _v10))
private abbrev _rh:FQ.R:=(_l (_k 0) (_g _v2))
private abbrev _ri:FQ.R:=(_l (_k 0) _v11)
private abbrev _rj:FQ.R:=(_l (_s (_s (_s (_m 8 _v3) (_m 4 _v9)) (_k 34)) (_m 31 _v5)) _v11)
private abbrev _rk:FQ.R:=(_l (_k 0) (_g _v4))
private abbrev _rl:FQ.R:=(_l (_k 0) (_s (_s _v0 _v1) (_m 2 _v12)))
private abbrev _rm:FQ.R:=(_l (_k 0) (_a (_s _v7 _v2) (_m 4 _v10)))
private abbrev _rn:FQ.R:=(_l (_k 0) (_s _v1 _v4))
private abbrev _ro:FQ.R:=(_l (_k 0) (_a (_s _v3 _v0) _v9))
private abbrev _rp:FQ.R:=(_l (_k 0) _v8)
private abbrev _rq:FQ.R:=(_l (_k 0) _v13)
private abbrev _rr:FQ.R:=(_l (_k 0) (_a (_s (_s _v9 (_m 2 _v2)) _v13) _v0))
private abbrev _rs:FQ.R:=(_l (_k 0) (_s (_a _v0 _v5) _v9))
private abbrev _rt:FQ.R:=(_e _v10 (_k 16))
private abbrev _ru:FQ.R:=(_l (_k 0) (_s _v0 (_k 2)))
private abbrev _rv:FQ.R:=(_e _v10 (_k 32))
private abbrev _rw:FQ.R:=(_l (_k 0) _v12)
private abbrev _rx:FQ.R:=(_l (_k 0) (_a (_a (_s _v8 _v2) _v0) _v5))
private abbrev _ry:FQ.R:=(_e _v10 (_k 8))
private abbrev _rz:FQ.R:=(_l (_k 0) (_s (_a (_s _v3 _v0) _v9) _v10))
private abbrev _rA:FQ.R:=(_l (_k 0) (_s _v2 (_m 4 _v10)))
private abbrev _rB:FQ.R:=(_l (_k 0) (_s _v2 (_m 8 _v10)))
private abbrev _rC:FQ.R:=(_l (_k 0) _v0)
private abbrev _rD:FQ.R:=(_l (_k 0) (_g _v9))
private abbrev _rE:FQ.R:=(_l (_k 0) (_s (_a (_s (_m 5 _v10) _v3) _v0) _v9))
private abbrev _rF:FQ.R:=(_l (_k 0) (_s _v6 (_m 4 _v10)))
private abbrev _rG:FQ.R:=(_l (_k 0) (_s (_a (_s _v3 _v0) _v9) (_m 3 _v10)))
private abbrev _rH:FQ.R:=(_e _v10 (_k 64))
private abbrev _rI:FQ.R:=(_e _v10 (_k 128))
private abbrev _rJ:FQ.R:=(_l (_k 0) (_s _v2 (_m 12 _v10)))
private abbrev _rK:FQ.R:=(_l (_k 0) (_s (_m 4 _v10) _v2))
private abbrev _rL:FQ.R:=(_l (_k 0) (_s (_s (_s _v0 _v9) _v3) _v10))
private abbrev _rM:FQ.R:=(_l (_k 0) (_s (_s (_a (_m 2 _v0) _v5) (_m 4 _v4)) _v9))
private abbrev _rN:FQ.R:=(_e _v10 (_k 256))
private abbrev _rO:FQ.R:=(_l (_k 1) _v12)
private abbrev _rP:FQ.R:=(_l (_k 0) _v9)
private abbrev _rQ:FQ.R:=(_l (_k 0) (_a _v3 _v5))
private abbrev _rR:FQ.R:=(_l (_k 0) _v1)
private abbrev _rS:FQ.R:=(_l (_k 0) (_s (_a (_a (_s (_a (_m 4 _v2) (_m 4 _v0)) (_m 2 _v1)) (_m 5 _v5)) (_k 2)) (_m 5 _v9)))
private abbrev _rT:FQ.R:=(_l (_k 0) (_s _v7 _v2))
private abbrev _rU:FQ.R:=(_l (_k 0) (_s (_a (_m 2 _v12) _v1) _v0))
private abbrev _rV:FQ.R:=(_l (_k 0) (_a _v3 _v9))
private abbrev _rW:FQ.R:=(_l (_k 0) (_s _v8 (_m 6 _v10)))
private abbrev _rX:FQ.R:=(_l (_k 0) (_g _v0))
private abbrev _rY:FQ.R:=(_l (_k 0) (_s _v9 (_k 2)))
private abbrev _rZ:FQ.R:=(_l (_k 0) (_s (_s _v0 _v9) _v3))
private abbrev _r0:FQ.R:=(_l (_k 1) _v1)
private abbrev _r1:FQ.R:=(_l (_k 0) _v4)
private abbrev _r2:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 700 _v3)) (_m 4482 _v0)) (_m (-5174) _v1)) (_m (-3011) _v2)) (_m 701 _v5)) (_m (-9999) _v4)) (_m 2008 _v8)) (_m 1 _v1)) (_m 1507 _v7)) (_m 350 _v6)) (_k 0))
private abbrev _r3:FQ.R:=(_l (_k 0) (_s _v8 _v2))
private abbrev _r4:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 82344 _v0)) (_m (-82344) _v1)) (_m (-48957) _v2)) (_m 97943 _v5)) (_m (-100000) _v4)) (_m 32638 _v8)) (_m 24479 _v7)) (_m 5692 _v6)) (_m 1423 _v11)) (_k 0))
private abbrev _r5:FQ.R:=(_l (_k 256) _v10)
private abbrev _r6:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 _v3)) (_m 821296 _v0)) (_m (-821293) _v1)) (_m (-492088) _v2)) (_m 749795 _v5)) (_m (-999999) _v4)) (_m 328144 _v8)) (_m 1 _v1)) (_m 246109 _v7)) (_m 54996 _v6)) (_m 13749 _v11)) (_k 0))
private abbrev _r7:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 _v3)) (_m 5002 _v0)) (_m (-4999) _v1)) (_m (-3073) _v2)) (_m 4754 _v5)) (_m (-9999) _v4)) (_m 2049 _v8)) (_m 4753 _v1)) (_m 1538 _v7)) (_m 415 _v6)) (_m 105 _v11)) (_k 0))
private abbrev _r8:FQ.R:=(_l (_k 1) _v5)
private abbrev _r9:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 657 _v3)) (_m 4349 _v0)) (_m (-4999) _v1)) (_m (-2919) _v2)) (_m 658 _v5)) (_m (-9999) _v4)) (_m 1947 _v8)) (_m 1 _v1)) (_m 1461 _v7)) (_m 329 _v6)) (_k 0))
private abbrev _rba:FQ.R:=(_l (_k 0) (_s (_a (_s _v10 _v3) _v0) _v9))
private abbrev _rbb:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1320 _v3)) (_m 8686 _v0)) (_m (-9999) _v1)) (_m (-5906) _v2)) (_m 1321 _v5)) (_m (-9999) _v4)) (_m 3938 _v8)) (_m 1 _v1)) (_m 2954 _v7)) (_m 661 _v6)) (_k 0))
private abbrev _rbc:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 712 _v3)) (_m 4531 _v0)) (_m (-5237) _v1)) (_m (-3066) _v2)) (_m 713 _v5)) (_m (-9999) _v4)) (_m 2045 _v8)) (_m 712 _v1)) (_m 1535 _v7)) (_m 357 _v6)) (_k 0))
private abbrev _rbd:FQ.R:=(_l (_k 0) (_a (_a (_s (_m 6 _v10) (_m 2 _v2)) _v0) _v5))
private abbrev _rbe:FQ.R:=(_l (_k 0) (_s (_a (_s _v3 _v0) _v9) (_m 5 _v10)))
private abbrev _rbf:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 712 _v3)) (_m 4531 _v0)) (_m (-5237) _v1)) (_m (-3066) _v2)) (_m 713 _v5)) (_m (-9999) _v4)) (_m 2045 _v8)) (_m 712 (_k 0))) (_m 1535 _v7)) (_m 357 _v6)) (_k 0))
private abbrev _rbg:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 700 _v3)) (_m 4482 _v0)) (_m (-5174) _v1)) (_m (-3011) _v2)) (_m 701 _v5)) (_m (-9999) _v4)) (_m 2008 _v8)) (_m 1 (_k 0))) (_m 1507 _v7)) (_m 350 _v6)) (_k 0))
private abbrev _rbh:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 _v3)) (_m 81565 _v0)) (_m (-81559) _v1)) (_m (-49048) _v2)) (_m 100002 _v5)) (_m (-99013) _v4)) (_m 32699 _v8)) (_m 100001 _v1)) (_m 24526 _v7)) (_m 5512 _v6)) (_m 1378 _v11)) (_k 0))
private abbrev _rbi:FQ.R:=(_l (_k 0) (_s _v0 _v2))
private abbrev _rbj:FQ.R:=(_l (_k 0) (_a (_a (_s (_s (_m 3 _v10) _v13) (_m 2 _v2)) _v9) _v0))
private abbrev _rbk:FQ.R:=(_l (_k 0) (_s (_a (_s _v3 _v0) _v9) (_m 9 _v10)))
private abbrev _rbl:FQ.R:=(_l (_k 0) (_s (_a _v0 _v5) _v10))
private abbrev _rbm:FQ.R:=(_l (_k 0) (_s _v13 (_k 1)))
private abbrev _rbn:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 727 _v3)) (_m 4642 _v0)) (_m (-5362) _v1)) (_m (-3264) _v2)) (_m 6856 _v5)) (_m (-6488) _v4)) (_m 2177 _v8)) (_m 10001 _v1)) (_m 1633 _v7)) (_m 364 _v6)) (_k 0))
private abbrev _rbo:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 _v3)) (_m 5002 _v0)) (_m (-4999) _v1)) (_m (-3079) _v2)) (_m 4517 _v5)) (_m (-6088) _v4)) (_m 2054 _v8)) (_m 10001 _v1)) (_m 1541 _v7)) (_m 377 _v6)) (_m 94 _v11)) (_k 0))
private abbrev _rbp:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 _v3)) (_m 5002 _v0)) (_m (-4999) _v1)) (_m (-3079) _v2)) (_m 4509 _v5)) (_m (-6095) _v4)) (_m 2054 _v8)) (_m 10001 _v1)) (_m 1541 _v7)) (_m 377 _v6)) (_m 94 _v11)) (_k 0))
private abbrev _rbq:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 2088 _v3)) (_m 498961 _v0)) (_m (-501043) _v1)) (_m (-308566) _v2)) (_m 455142 _v5)) (_m (-610751) _v4)) (_m 205711 _v8)) (_m 1000001 _v1)) (_m 154284 _v7)) (_m 37515 _v6)) (_m 9118 _v11)) (_k 0))
private abbrev _rbr:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 _v3)) (_m 8158 _v0)) (_m (-8155) _v1)) (_m (-4904) _v2)) (_m 10002 _v5)) (_m (-9900) _v4)) (_m 3270 _v8)) (_m 10001 _v1)) (_m 2453 _v7)) (_m 552 _v6)) (_m 138 _v11)) (_k 0))
private abbrev _rbs:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 _v3)) (_m 500005 _v0)) (_m (-499999) _v1)) (_m (-300501) _v2)) (_m 456491 _v5)) (_m (-608794) _v4)) (_m 200335 _v8)) (_m 1000001 _v1)) (_m 150252 _v7)) (_m 33576 _v6)) (_m 8394 _v11)) (_k 0))
private abbrev _rbt:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 292 _v3)) (_m 49860 _v0)) (_m (-50144) _v1)) (_m (-30877) _v2)) (_m 45770 _v5)) (_m (-61055) _v4)) (_m 20585 _v8)) (_m 100001 _v1)) (_m 15440 _v7)) (_m 3751 _v6)) (_m 901 _v11)) (_k 0))
private abbrev _rbu:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 727 _v3)) (_m 4642 _v0)) (_m (-5362) _v1)) (_m (-3264) _v2)) (_m 6856 _v5)) (_m (-6488) _v4)) (_m 2177 _v8)) (_m 10001 (_k 0))) (_m 1633 _v7)) (_m 364 _v6)) (_k 0))
private abbrev _rbv:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 _v3)) (_m 8215 _v0)) (_m (-8212) _v1)) (_m (-4949) _v2)) (_m 7502 _v5)) (_m (-9999) _v4)) (_m 3300 _v8)) (_m 10001 _v1)) (_m 2476 _v7)) (_m 563 _v6)) (_m 141 _v11)) (_k 0))
private abbrev _rbw:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 _v3)) (_m 5002 _v0)) (_m (-4999) _v1)) (_m (-3073) _v2)) (_m 4754 _v5)) (_m (-9999) _v4)) (_m 2049 _v8)) (_m 4753 (_k 0))) (_m 1538 _v7)) (_m 415 _v6)) (_m 105 _v11)) (_k 0))
private abbrev _rbx:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 _v3)) (_m 891846 _v0)) (_m (-891843) _v1)) (_m (-525550) _v2)) (_m 833787 _v5)) (_m (-999999) _v4)) (_m 350367 _v8)) (_m 1 (_k 0))) (_m 262776 _v7)) (_m 70961 _v6)) (_m 17740 _v11)) (_k 0))
private abbrev _rby:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 2088 _v3)) (_m 498961 _v0)) (_m (-501043) _v1)) (_m (-308566) _v2)) (_m 455142 _v5)) (_m (-610751) _v4)) (_m 205711 _v8)) (_m 1000001 (_k 0))) (_m 154284 _v7)) (_m 37515 _v6)) (_m 9118 _v11)) (_k 0))
private abbrev _rbz:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 18 _v3)) (_m 8000 _v0)) (_m (-8010) _v1)) (_m (-4853) _v2)) (_m 7283 _v5)) (_m (-9765) _v4)) (_m 3236 _v8)) (_m 10001 (_k 0))) (_m 2428 _v7)) (_m 592 _v6)) (_m 146 _v11)) (_k 0))
private abbrev _rbA:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 18 _v3)) (_m 8000 _v0)) (_m (-8010) _v1)) (_m (-4853) _v2)) (_m 7283 _v5)) (_m (-9765) _v4)) (_m 3236 _v8)) (_m 10001 _v1)) (_m 2428 _v7)) (_m 592 _v6)) (_m 146 _v11)) (_k 0))
private abbrev _rbB:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 661 _v3)) (_m 4342 _v0)) (_m (-4999) _v1)) (_m (-2971) _v2)) (_m 6551 _v5)) (_m (-9999) _v4)) (_m 1981 _v8)) (_m 10001 (_k 0))) (_m 1487 _v7)) (_m 331 _v6)) (_k 0))
private abbrev _rbC:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 657 _v3)) (_m 4349 _v0)) (_m (-4999) _v1)) (_m (-2919) _v2)) (_m 658 _v5)) (_m (-9999) _v4)) (_m 1947 _v8)) (_m 1 (_k 0))) (_m 1461 _v7)) (_m 329 _v6)) (_k 0))
private abbrev _rbD:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 292 _v3)) (_m 49860 _v0)) (_m (-50144) _v1)) (_m (-30877) _v2)) (_m 45770 _v5)) (_m (-61055) _v4)) (_m 20585 _v8)) (_m 100001 (_k 0))) (_m 15440 _v7)) (_m 3751 _v6)) (_m 901 _v11)) (_k 0))
private abbrev _rbE:FQ.R:=(_t _v1 (_k 1))
private abbrev _rbF:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 _v3)) (_m 5002 _v0)) (_m (-4999) _v1)) (_m (-3079) _v2)) (_m 4517 _v5)) (_m (-6088) _v4)) (_m 2054 _v8)) (_m 10001 (_k 0))) (_m 1541 _v7)) (_m 377 _v6)) (_m 94 _v11)) (_k 0))
private abbrev _rbG:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 _v3)) (_m 5002 _v0)) (_m (-4999) _v1)) (_m (-3079) _v2)) (_m 4509 _v5)) (_m (-6095) _v4)) (_m 2054 _v8)) (_m 10001 (_k 0))) (_m 1541 _v7)) (_m 377 _v6)) (_m 94 _v11)) (_k 0))
private abbrev _rbH:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1320 _v3)) (_m 8686 _v0)) (_m (-9999) _v1)) (_m (-5906) _v2)) (_m 1321 _v5)) (_m (-9999) _v4)) (_m 3938 _v8)) (_m 1 (_k 0))) (_m 2954 _v7)) (_m 661 _v6)) (_k 0))
private abbrev _rbI:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 _v3)) (_m 82135 _v0)) (_m (-82129) _v1)) (_m (-49497) _v2)) (_m 75032 _v5)) (_m (-99999) _v4)) (_m 32999 _v8)) (_m 100001 _v1)) (_m 24750 _v7)) (_m 5756 _v6)) (_m 1439 _v11)) (_k 0))
private abbrev _rbJ:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 _v3)) (_m 8218 _v0)) (_m (-8212) _v1)) (_m (-4949) _v2)) (_m 7502 _v5)) (_m (-9999) _v4)) (_m 3300 _v8)) (_m 10001 _v1)) (_m 2476 _v7)) (_m 563 _v6)) (_m 141 _v11)) (_k 0))
private abbrev _rbK:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 _v3)) (_m 891846 _v0)) (_m (-891843) _v1)) (_m (-525550) _v2)) (_m 833787 _v5)) (_m (-999999) _v4)) (_m 350367 _v8)) (_m 1 _v1)) (_m 262776 _v7)) (_m 70961 _v6)) (_m 17740 _v11)) (_k 0))
private abbrev _rbL:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 _v3)) (_m 8229 _v0)) (_m (-8226) _v1)) (_m (-4957) _v2)) (_m 8959 _v5)) (_m (-9999) _v4)) (_m 3305 _v8)) (_m 10001 (_k 0))) (_m 2480 _v7)) (_m 577 _v6)) (_m 144 _v11)) (_k 0))
private abbrev _rbM:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 _v3)) (_m 8229 _v0)) (_m (-8226) _v1)) (_m (-4957) _v2)) (_m 8959 _v5)) (_m (-9999) _v4)) (_m 3305 _v8)) (_m 10001 _v1)) (_m 2480 _v7)) (_m 577 _v6)) (_m 144 _v11)) (_k 0))
private abbrev _rbN:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 _v3)) (_m 821298 _v0)) (_m (-821295) _v1)) (_m (-492226) _v2)) (_m 749856 _v5)) (_m (-999999) _v4)) (_m 328152 _v8)) (_m 1 (_k 0))) (_m 246115 _v7)) (_m 55305 _v6)) (_m 13826 _v11)) (_k 0))
private abbrev _rbO:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 _v3)) (_m 821298 _v0)) (_m (-821295) _v1)) (_m (-492226) _v2)) (_m 749856 _v5)) (_m (-999999) _v4)) (_m 328152 _v8)) (_m 1 _v1)) (_m 246115 _v7)) (_m 55305 _v6)) (_m 13826 _v11)) (_k 0))
private abbrev _rbP:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 _v3)) (_m 821296 _v0)) (_m (-821293) _v1)) (_m (-492088) _v2)) (_m 749795 _v5)) (_m (-999999) _v4)) (_m 328144 _v8)) (_m 1 (_k 0))) (_m 246109 _v7)) (_m 54996 _v6)) (_m 13749 _v11)) (_k 0))
private abbrev _rbQ:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 _v3)) (_m 81565 _v0)) (_m (-81559) _v1)) (_m (-49048) _v2)) (_m 100002 _v5)) (_m (-99013) _v4)) (_m 32699 _v8)) (_m 100001 (_k 0))) (_m 24526 _v7)) (_m 5512 _v6)) (_m 1378 _v11)) (_k 0))
private abbrev _rbR:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 _v3)) (_m 500005 _v0)) (_m (-499999) _v1)) (_m (-300501) _v2)) (_m 456491 _v5)) (_m (-608794) _v4)) (_m 200335 _v8)) (_m 1000001 (_k 0))) (_m 150252 _v7)) (_m 33576 _v6)) (_m 8394 _v11)) (_k 0))
private abbrev _rbS:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 _v3)) (_m 8218 _v0)) (_m (-8212) _v1)) (_m (-4949) _v2)) (_m 7505 _v5)) (_m (-9999) _v4)) (_m 3300 _v8)) (_m 10001 (_k 0))) (_m 2476 _v7)) (_m 576 _v6)) (_m 144 _v11)) (_k 0))
private abbrev _rbT:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 _v3)) (_m 82135 _v0)) (_m (-82129) _v1)) (_m (-49497) _v2)) (_m 75032 _v5)) (_m (-99999) _v4)) (_m 32999 _v8)) (_m 100001 (_k 0))) (_m 24750 _v7)) (_m 5756 _v6)) (_m 1439 _v11)) (_k 0))
private abbrev _rbU:FQ.R:=(_t _v12 (_k 23))
private abbrev _rbV:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 _v3)) (_m 8203 _v0)) (_m (-8197) _v1)) (_m (-4940) _v2)) (_m 6397 _v5)) (_m (-9999) _v4)) (_m 3294 _v8)) (_m 10001 _v1)) (_m 2471 _v7)) (_m 578 _v6)) (_m 144 _v11)) (_k 0))
private abbrev _rbW:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 _v3)) (_m 8218 _v0)) (_m (-8212) _v1)) (_m (-4949) _v2)) (_m 7505 _v5)) (_m (-9999) _v4)) (_m 3300 _v8)) (_m 10001 _v1)) (_m 2476 _v7)) (_m 576 _v6)) (_m 144 _v11)) (_k 0))
private abbrev _rbX:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 _v3)) (_m 8215 _v0)) (_m (-8212) _v1)) (_m (-4949) _v2)) (_m 7502 _v5)) (_m (-9999) _v4)) (_m 3300 _v8)) (_m 10001 (_k 0))) (_m 2476 _v7)) (_m 563 _v6)) (_m 141 _v11)) (_k 0))
private abbrev _rbY:FQ.R:=(_t _v3 (_k 1))
private abbrev _rbZ:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 _v3)) (_m 8203 _v0)) (_m (-8197) _v1)) (_m (-4940) _v2)) (_m 6397 _v5)) (_m (-9999) _v4)) (_m 3294 _v8)) (_m 10001 (_k 0))) (_m 2471 _v7)) (_m 578 _v6)) (_m 144 _v11)) (_k 0))
private abbrev _rb0:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 _v3)) (_m 8218 _v0)) (_m (-8212) _v1)) (_m (-4949) _v2)) (_m 7502 _v5)) (_m (-9999) _v4)) (_m 3300 _v8)) (_m 10001 (_k 0))) (_m 2476 _v7)) (_m 563 _v6)) (_m 141 _v11)) (_k 0))
private abbrev _rb1:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 _v3)) (_m 8223 _v0)) (_m (-8220) _v1)) (_m (-4932) _v2)) (_m 8339 _v5)) (_m (-9999) _v4)) (_m 3288 _v8)) (_m 10001 _v1)) (_m 2468 _v7)) (_m 552 _v6)) (_m 138 _v11)) (_k 0))
private abbrev _rb2:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 _v3)) (_m 8158 _v0)) (_m (-8155) _v1)) (_m (-4904) _v2)) (_m 10002 _v5)) (_m (-9900) _v4)) (_m 3270 _v8)) (_m 10001 (_k 0))) (_m 2453 _v7)) (_m 552 _v6)) (_m 138 _v11)) (_k 0))
private abbrev _rb3:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 _v3)) (_m 8223 _v0)) (_m (-8220) _v1)) (_m (-4932) _v2)) (_m 8339 _v5)) (_m (-9999) _v4)) (_m 3288 _v8)) (_m 10001 (_k 0))) (_m 2468 _v7)) (_m 552 _v6)) (_m 138 _v11)) (_k 0))
private abbrev _rb4:FQ.R:=(_l (_k 11) _v12)
private abbrev _rb5:FQ.R:=(_l (_k 22) _v12)
private abbrev _rb6:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 661 _v3)) (_m 4342 _v0)) (_m (-4999) _v1)) (_m (-2971) _v2)) (_m 6551 _v5)) (_m (-9999) _v4)) (_m 1981 _v8)) (_m 10001 _v1)) (_m 1487 _v7)) (_m 331 _v6)) (_k 0))
private abbrev _rb7:FQ.R:=(_l (_k 1) _v3)
private abbrev _rb8:FQ.R:=(_t _v5 (_k 1))
private abbrev _rb9:FQ.R:=(_l (_k 23) _v12)
private abbrev _rca:FQ.R:=(_t _v12 (_k 180))
private abbrev _rcb:FQ.R:=(_t _v12 (_k 12))
private abbrev _rcc:FQ.R:=(_l (_k 45) _v12)
private abbrev _rcd:FQ.R:=(_l (_k 179) _v12)
private abbrev _rce:FQ.R:=(_l (_k 12) _v12)
private abbrev _rcf:FQ.R:=(_t _v4 (_k 1))
private abbrev _rcg:FQ.R:=(_t _v12 (_k 45))
private abbrev _rch:FQ.R:=(_l (_k 89) _v12)
private abbrev _rci:FQ.R:=(_t _v12 (_k 359))
private abbrev _rcj:FQ.R:=(_l (_k 0) _v3)
private abbrev _rck:FQ.R:=(_l (_k 0) (_s (_s (_a (_m 2 _v2) _v13) _v0) _v9))
private abbrev _rcl:FQ.R:=(_l (_k 0) (_s (_k 1) _v13))
private abbrev _rcm:FQ.R:=(_t _v12 (_k 90))
private abbrev _rcn:FQ.R:=(_l (_k 358) _v12)
private abbrev _rco:FQ.R:=(_l (_k 3) _v3)
private abbrev _rcp:FQ.R:=(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_m 82344 _v0) (_m (-82344) _v1)) (_m (-48957) _v2)) (_m 97943 _v5)) (_m (-100000) _v4)) (_m 32638 _v8)) (_m 24479 _v7)) (_m 5692 _v6)) (_m 1423 _v11)))
private def _wa:Int:=9999
private def _wb:Int:=4999
private def _wc:Int:=9998
private def _wd:Int:=15007
private def _we:Int:=5692
private def _wf:Int:=3300
private def _wg:Int:=1129
private def _wh:Int:=2476
private def _wi:Int:=4949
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
private def _wba:Int:=1500016
private def _wbb:Int:=1051101
private def _wbc:Int:=2249385
private abbrev _L0:List FQ.C:=[⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 _v3) (_m 5002 _v0)) (_m (-4999) _v1)) (_m (-3073) _v2)) (_m 4754 _v5)) (_m (-9999) _v4)) (_m 2049 _v8)) (_m 4753 (_k 0))) (_m 1538 _v7)) (_m 415 _v6)) (_m 105 _v11)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 _v3) (_m 5002 _v0)) (_m (-4999) _v1)) (_m (-3073) _v2)) (_m 4754 _v5)) (_m (-9999) _v4)) (_m 2049 _v8)) (_m 4753 (_k 0))) (_m 1538 _v7)) (_m 415 _v6)) (_m 105 _v11)))],[1,1]⟩,⟨[(_t _v12 (_k 0)),_rU,_rf,_rC],[2,1,1,1]⟩,⟨[_rbw,_ry,_ri,_ra,_rh,_rP,_re,_rL,_rp,_rf,_rQ,_rd,_rc],[1,-5002,105,415,3073,6952,2199,5002,2049,_wb,1103,1950,1538]⟩,⟨[_rbw,_rj,_ry,_rw,_rb,_ra,_rl,_rh,_rs,_rk,_rz,_rp,_rf,_rc],[1,105,-841,9164,238,415,4582,3073,1261,_wa,841,2049,417,1538]⟩,⟨[(_t _v12 (_k 1)),_rU,_ru,_rf],[2,1,1,1]⟩,⟨[_rbw,_rj,_ry,_rO,_rb,_ra,_rl,_rh,_ru,_rD,_re,_rz,_rp,_rc],[1,105,-841,_wc,11498,415,_wb,3073,844,1261,_wa,841,2049,1538]⟩,⟨[_rbw,_rw,_ri,_rb,_ra,_rl,_rh,_rs,_rP,_rk,_rp,_rd,_rc],[2,19996,210,9499,830,_wc,6146,6,7,19994,4098,1,3076]⟩,⟨[_rbw,_rO,_ri,_rb,_ra,_rl,_rh,_rP,_re,_rZ,_rp,_rd,_rc],[1,_wc,105,14739,415,_wb,3073,5,9991,3,2049,2,1538]⟩,⟨[_rbw,_ry,_ri,_ra,_rg,_rh,_rP,_re,_rL,_rf,_rQ,_rd,_rc],[1,-2953,105,415,2049,3073,6952,2199,5002,_wb,1103,1950,1538]⟩,⟨[_rbw,_rj,_ry,_rw,_rb,_ra,_rl,_rh,_rs,_rk,_rp,_rz,_rf,_rc],[1,105,-841,9164,238,415,4582,3073,1261,_wa,2049,841,417,1538]⟩,⟨[_rbw,_rj,_ry,_rO,_rb,_ra,_rl,_rh,_ru,_rD,_re,_rp,_rz,_rc],[1,105,-841,_wc,11498,415,_wb,3073,844,1261,_wa,2049,841,1538]⟩,⟨[_ry,_rL,_rz],[-2,1,1]⟩,⟨[_rbw,_rj,_ry,_rb,_ra,_rg,_rh,_rs,_rk,_ru,_rG,_rf,_rc],[1,105,-474,238,415,2049,3073,1261,_wa,4582,841,_wb,1538]⟩,⟨[_rbw,_rj,_ry,_rw,_rb,_ra,_rg,_rl,_rh,_rs,_rk,_rX,_rG,_rc],[1,105,-474,_wc,238,415,2049,_wb,3073,1261,_wa,417,841,1538]⟩,⟨[_rbw,_rj,_ry,_ra,_rg,_rh,_rs,_rk,_rY,_re,_rG,_rf,_rc],[1,105,-474,415,2049,3073,5843,5655,4582,4344,841,_wb,1538]⟩,⟨[_rbw,_rj,_ry,_rw,_rb,_ra,_rg,_rl,_rh,_rs,_rk,_rD,_rG,_rc],[1,105,-474,_wc,655,415,2049,_wb,3073,844,_wa,417,841,1538]⟩,⟨[_rbw,_rj,_ry,_rO,_rb,_ra,_rg,_rl,_rh,_ru,_rD,_re,_rG,_rc],[1,105,-474,_wc,11498,415,2049,_wb,3073,844,1261,_wa,841,1538]⟩,⟨[_rbw,_rj,_ry,_rb,_rg,_rh,_rs,_rk,_ru,_rF,_rz,_rf,_rc],[1,105,-452,238,2049,3073,1261,_wa,4582,415,841,_wb,1538]⟩,⟨[_rbw,_rj,_ry,_rO,_rb,_rg,_rl,_rh,_ru,_rD,_re,_rF,_rz,_rc],[1,105,-452,_wc,11498,2049,_wb,3073,844,1261,_wa,415,841,1538]⟩,⟨[_rbw,_rj,_ry,_rw,_rb,_rg,_rl,_rh,_rs,_rk,_rX,_rF,_rz,_rc],[1,105,-452,_wc,238,2049,_wb,3073,1261,_wa,417,415,841,1538]⟩,⟨[_ru,_rX],[1,1]⟩,⟨[_rbw,_ry,_ri,_rg,_rh,_rs,_rk,_rY,_re,_rF,_rz,_rf,_rc],[1,388,105,2049,3073,5003,9750,5002,249,415,1,_wb,1538]⟩,⟨[_rD,_rY],[1,1]⟩,⟨[_rbw,_rj,_ry,_rw,_rb,_rg,_rl,_rh,_rs,_rk,_rD,_rF,_rz,_rc],[1,105,-452,_wc,655,2049,_wb,3073,844,_wa,417,415,841,1538]⟩,⟨[_rbw,_ry,_ri,_rb,_ra,_rh,_rV,_re,_rL,_rp,_rf,_rd,_rc],[3,-15006,315,44252,1245,9219,_wd,_wz,_wF,6147,14997,1,4614]⟩,⟨[_rbw,_rw,_ri,_rb,_ra,_rl,_rh,_rV,_rk,_rp,_rC,_rd,_rc],[3,29994,315,14259,1245,14997,9219,1,_wz,6147,9,1,4614]⟩,⟨[_rbw,_rO,_ri,_rb,_ra,_rl,_rh,_ru,_rD,_re,_ro,_rp,_rc],[1,_wc,105,14753,415,_wb,3073,4,1,_wa,1,2049,1538]⟩,⟨[_rbw,_ry,_ri,_rb,_ra,_rg,_rh,_rV,_re,_rL,_rf,_rd,_rc],[3,-8859,315,44252,1245,6147,9219,_wd,_wz,_wF,14997,1,4614]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 _v3) (_m 5002 _v0)) (_m (-4999) _v1)) (_m (-3073) _v2)) (_m 4754 _v5)) (_m (-9999) _v4)) (_m 2049 _v8)) (_m 4753 _v1)) (_m 1538 _v7)) (_m 415 _v6)) (_m 105 _v11)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 _v3) (_m 5002 _v0)) (_m (-4999) _v1)) (_m (-3073) _v2)) (_m 4754 _v5)) (_m (-9999) _v4)) (_m 2049 _v8)) (_m 4753 _v1)) (_m 1538 _v7)) (_m 415 _v6)) (_m 105 _v11)))],[1,1]⟩,⟨[_r7,_ry,_ri,_rb,_ra,_rg,_rA,_re,_rbi,_rf,_rQ,_rc],[1,-5667,105,14752,415,2049,1929,_wa,5002,246,1,1538]⟩,⟨[_r7,_ry,_rw,_ri,_rb,_ra,_rl,_rm,_rJ,_ro,_rx,_rk,_rC,_rd],[3,-48,1476,315,8112,1245,738,4614,1542,1,6147,_wz,8122,1]⟩,⟨[_r7,_ry,_rO,_ri,_rb,_ra,_rl,_rn,_rm,_rJ,_re,_ro,_r3,_rd],[3,-48,30014,315,29983,1245,_wd,14269,4614,1542,15724,1,6147,1]⟩]
private theorem _H0:FQ.allOkW 0 _L0=true:=by decide +kernel
private theorem _c0 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L0 i).rs:=FQ.applyCW e 0 _L0 _H0 i
private abbrev _L1:List FQ.C:=[⟨[_r7,_ry,_ri,_rb,_ra,_rm,_rJ,_re,_ro,_rx,_rbl,_rf,_rd],[3,-8908,315,29245,1245,4614,1542,_wz,1,6147,8860,738,1]⟩,⟨[_ry,_rK,_rB],[-4,1,1]⟩,⟨[_r7,_ry,_ri,_rb,_ra,_rn,_rT,_ro,_rx,_rB,_rf,_rC,_rd],[3,-12336,315,8112,1245,_wz,4614,1,6147,1542,30731,8860,1]⟩,⟨[_ry,_rB,_rK],[-4,1,1]⟩,⟨[_r7,_ry,_ri,_rb,_ra,_rB,_rT,_ro,_rx,_rk,_rf,_rC,_rd],[3,-12336,315,8112,1245,1542,4614,1,6147,_wz,738,8860,1]⟩,⟨[_r7,_ry,_rw,_ri,_rb,_ra,_rl,_rK,_rm,_ro,_rk,_rW,_rC,_rd],[3,-6,1476,315,14259,1245,738,4605,4614,1,_wz,6147,14269,1]⟩,⟨[_r7,_ry,_ri,_rb,_ra,_rB,_rT,_re,_ro,_rx,_ru,_rf,_rd],[3,-12336,315,38105,1245,1542,4614,_wz,1,6147,8860,738,1]⟩,⟨[_r7,_ry,_rO,_ri,_rb,_ra,_rl,_rn,_rK,_rm,_re,_ro,_rW,_rd],[3,-6,30014,315,29983,1245,_wd,14269,4605,4614,15724,1,6147,1]⟩,⟨[_r7,_ry,_ri,_rb,_ra,_rA,_rn,_rZ,_rx,_rbj,_rf,_rd,_rq,_rc],[1,-4764,105,932,415,2520,7635,1181,2049,1772,7881,591,1772,1538]⟩,⟨[_r7,_ry,_ri,_ra,_rA,_rn,_re,_ro,_rx,_rbd,_rf,_rd,_rc],[3,-5432,315,1245,14648,29245,748,1,6147,8860,29983,1,4614]⟩,⟨[_r7,_rj,_ry,_rb,_ra,_rg,_rm,_rB,_re,_rr,_rM,_rf,_rd,_rq],[6,630,-37210,1312,2490,12294,9228,10802,9890,10006,10003,1476,2523,10006]⟩,⟨[_r7,_ry,_ri,_rb,_ra,_rA,_rp,_re,_rr,_rM,_rf,_rd,_rq,_rc],[6,-6296,630,38482,2490,1574,12294,19970,10006,10003,1476,3,10006,9228]⟩,⟨[_ry,_rcb,_rbE,_rb8,_r1,_rU,_rA,_rE,_rr,_rd,_rq],[-14,10,5,3,4,5,6,2,3,1,3]⟩,⟨[_r7,_ry,_rcb,_rbE,_ri,_ra,_rg,_rU,_rm,_rE,_re,_rB,_rr,_rd,_rq],[7,-417170,77474,40459,735,2905,14343,38737,10766,29499,10981,77759,44252,14753,44252]⟩,⟨[_r7,_ry,_rbE,_r8,_ri,_ra,_rA,_rn,_rp,_rr,_rM,_rd,_rq,_rc],[6,-6296,21446,18512,630,2490,1574,19970,12294,10006,10003,3,10006,9228]⟩,⟨[_r7,_ry,_rbE,_r8,_ri,_ra,_rg,_rA,_re,_rba,_rr,_rd,_rq,_rc],[5,-38348,1230,38737,525,2075,10245,14649,29979,10003,_wd,5004,_wd,7690]⟩,⟨[_ry,_rbE,(_t _v12 (_k 11)),_r1,_rU,_rA,_rE,_re,_rr,_rd,_rq],[-14,5,10,7,5,6,2,3,3,1,3]⟩,⟨[_r7,_ry,_rcb,_rbE,_ri,_ra,_rg,_rU,_rB,_rm,_rE,_re,_rr,_rd,_rq],[7,-417170,77474,40459,735,2905,14343,38737,77759,10766,29499,10981,44252,14753,44252]⟩,⟨[_r7,_ry,_rbE,_r8,_rb4,_ri,_ra,_rg,_rl,_rn,_rK,_rm,_rbe,_rd],[3,43018,15724,14259,30014,315,1245,6147,_wd,_wz,4605,4614,1,1]⟩,⟨[_ry,(_t _v12 (_k 11)),_r1,_rU,_rA,_rE,_re,_rr,_rf,_rd,_rq],[-14,10,7,5,6,2,3,3,5,1,3]⟩,⟨[_r7,_ry,_rcb,_ri,_ra,_rg,_rU,_rm,_rE,_re,_rB,_rr,_rf,_rd,_rq],[7,-417170,77474,735,2905,14343,38737,10766,29499,10981,77759,44252,40459,14753,44252]⟩,⟨[_r7,_rb4,_ri,_rb,_ra,_rl,_rn,_re,_rp,_rr,_rM,_rd,_rq,_rc],[2,1574,210,13844,830,787,295,7411,4098,3073,3072,1,3073,3076]⟩,⟨[_r7,_rj,_ry,_rb,_ra,_rg,_rA,_re,_rba,_rr,_rf,_rd,_rq,_rc],[5,525,-38348,7762,2075,10245,14649,21579,10003,_wd,1230,7104,_wd,7690]⟩,⟨[_r7,_ry,_rcb,_ri,_ra,_rg,_rU,_rB,_rm,_rE,_re,_rr,_rf,_rd,_rq],[7,-417170,77474,735,2905,14343,38737,77759,10766,29499,10981,44252,40459,14753,44252]⟩,⟨[_r7,_ry,_r0,_rb4,_ri,_rb,_ra,_rg,_rl,_rK,_rm,_rbe,_rk,_rd],[3,43018,14269,30014,315,14259,1245,6147,_wd,4605,4614,1,_wz,1]⟩,⟨[_r7,_ry,_rcb,_rb8,_ri,_ra,_rg,_rU,_rA,_rE,_rr,_rbm,_rf,_rd,_rc],[4,-82610,59958,10981,420,1660,8196,29979,47694,19994,_wz,_wz,30963,_wa,6152]⟩,⟨[_r7,_ry,_r0,_rb4,_r8,_ri,_ra,_rg,_rl,_rm,_rE,_re,_rr,_rbm,_rd],[6,64546,20863,44678,77759,630,2490,12294,22339,9228,3068,53846,4605,4605,1537]⟩,⟨[_r7,_rj,_ry,_rb,_ra,_rg,_rm,_rE,_re,_rB,_rr,_rf,_rd,_rq],[5,525,-87692,7762,2075,10245,7690,10003,21579,22339,_wd,1230,7104,_wd]⟩,⟨[_r7,_ry,_rce,_ri,_rb,_ra,_rl,_rn,_rm,_rE,_re,_rp,_rr,_rd,_rq],[6,52252,44678,630,56896,2490,22339,20863,9228,3068,32983,12294,4605,1537,4605]⟩,⟨[_r7,_ry,_rce,_ri,_rb,_ra,_rg,_rl,_rn,_rm,_rE,_rr,_rk,_rd,_rq],[6,64546,44678,630,23913,2490,12294,22339,20863,9228,3068,4605,32983,1537,4605]⟩,⟨[_r7,_rj,_ry,_rb,_ra,_rg,_rB,_rm,_rE,_re,_rr,_rbm,_rf,_rd],[5,525,-87692,7762,2075,10245,22339,7690,10003,21579,_wd,_wd,1230,7104]⟩,⟨[_r7,_rj,_ry,_rce,_rb,_ra,_rg,_rl,_rn,_rK,_rm,_re,_rbe,_rck,_rcl],[1,105,20224,14208,4640,415,2049,7104,6858,4057,1538,3141,841,1261,1261]⟩]
private theorem _H1:FQ.allOkW 0 _L1=true:=by decide +kernel
private theorem _c1 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L1 i).rs:=FQ.applyCW e 0 _L1 _H1 i
private abbrev _L2:List FQ.C:=[⟨[_r7,_rj,_ry,_ra,_rg,_rm,_rbk,_re,_rr,_rM,_rS,_rf,_rq,_rc],[5,525,-10420,2075,10245,4295,4205,4687,5877,11327,171,888,5877,3395]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 _v3) (_m 891846 _v0)) (_m (-891843) _v1)) (_m (-525550) _v2)) (_m 833787 _v5)) (_m (-999999) _v4)) (_m 350367 _v8)) (_m 1 (_k 0))) (_m 262776 _v7)) (_m 70961 _v6)) (_m 17740 _v11)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 _v3) (_m 891846 _v0)) (_m (-891843) _v1)) (_m (-525550) _v2)) (_m 833787 _v5)) (_m (-999999) _v4)) (_m 350367 _v8)) (_m 1 (_k 0))) (_m 262776 _v7)) (_m 70961 _v6)) (_m 17740 _v11)))],[1,1]⟩,⟨[_rbx,_ry,_ri,_ra,_rh,_rP,_re,_rL,_rp,_rf,_rQ,_rd,_rc],[5,-4459230,88700,354805,2627750,5401169,1232239,4459230,1751835,4459215,2575357,941939,1313880]⟩,⟨[_rbx,_rj,_ry,_rw,_rb,_ra,_rl,_rh,_rs,_rk,_rz,_rp,_rf,_rc],[1,_wN,-141921,1641772,70966,_wO,820886,_wW,212881,_wm,141921,_wP,70957,_wQ]⟩,⟨[_rbx,_rj,_ry,_rb,_ra,_rh,_ru,_rD,_re,_rz,_rp,_rf,_rc],[1,_wN,-141921,1283846,_wO,_wW,1033767,212881,_wm,141921,_wP,_w1,_wQ]⟩,⟨[_rbx,_rw,_ri,_rb,_ra,_rl,_rh,_rP,_rk,_rp,_rC,_rd,_rc],[2,3567372,35480,1667571,141922,1783686,1051100,1,1999994,700734,6,1,525552]⟩,⟨[_rbx,_rO,_ri,_rb,_ra,_rl,_rh,_rP,_re,_rZ,_rp,_rd,_rc],[1,1783686,_wN,1833772,_wO,_w1,_wW,5,999991,3,_wP,2,_wQ]⟩,⟨[_rbx,_ry,_ri,_ra,_rg,_rh,_rP,_re,_rL,_rf,_rQ,_rd,_rc],[5,-2707395,88700,354805,1751835,2627750,5401169,1232239,4459230,4459215,2575357,941939,1313880]⟩,⟨[_rbx,_rj,_ry,_rw,_rb,_ra,_rl,_rh,_rs,_rk,_rp,_rz,_rf,_rc],[1,_wN,-141921,1641772,70966,_wO,820886,_wW,212881,_wm,_wP,141921,70957,_wQ]⟩,⟨[_rbx,_rj,_ry,_rb,_ra,_rh,_ru,_rD,_re,_rp,_rz,_rf,_rc],[1,_wN,-141921,1283846,_wO,_wW,1033767,212881,_wm,_wP,141921,_w1,_wQ]⟩,⟨[_rbx,_rj,_ry,_rb,_ra,_rg,_rh,_rs,_rk,_ru,_rG,_rf,_rc],[1,_wN,-75396,70966,_wO,_wP,_wW,212881,_wm,820886,141921,_w1,_wQ]⟩,⟨[_rbx,_rj,_ry,_rw,_rb,_ra,_rg,_rl,_rh,_rs,_rk,_rX,_rG,_rc],[1,_wN,-75396,1783686,70966,_wO,_wP,_w1,_wW,212881,_wm,70957,141921,_wQ]⟩,⟨[_rbx,_rj,_ry,_ra,_rg,_rh,_rs,_rk,_rY,_re,_rG,_rf,_rc],[1,_wN,-75396,_wO,_wP,_wW,1033767,250079,820886,749920,141921,_w1,_wQ]⟩,⟨[_rbx,_rj,_ry,_rw,_rb,_ra,_rg,_rl,_rh,_rs,_rk,_rD,_rG,_rc],[1,_wN,-75396,1783686,141923,_wO,_wP,_w1,_wW,141924,_wm,70957,141921,_wQ]⟩,⟨[_rbx,_rj,_ry,_rb,_ra,_rg,_rh,_ru,_rD,_re,_rG,_rf,_rc],[1,_wN,-75396,1283846,_wO,_wP,_wW,1033767,212881,_wm,141921,_w1,_wQ]⟩,⟨[_rbx,_rj,_ry,_rb,_rg,_rh,_rs,_rk,_ru,_rF,_rz,_rf,_rc],[1,_wN,-75398,70966,_wP,_wW,212881,_wm,820886,_wO,141921,_w1,_wQ]⟩,⟨[_rbx,_rj,_ry,_rb,_rg,_rh,_ru,_rD,_re,_rF,_rz,_rf,_rc],[1,_wN,-75398,1283846,_wP,_wW,1033767,212881,_wm,_wO,141921,_w1,_wQ]⟩,⟨[_rbx,_rj,_ry,_rw,_rb,_rg,_rl,_rh,_rs,_rk,_rX,_rF,_rz,_rc],[1,_wN,-75398,1783686,70966,_wP,_w1,_wW,212881,_wm,70957,_wO,141921,_wQ]⟩,⟨[_rbx,_ry,_ri,_rg,_rh,_rs,_rk,_rY,_re,_rF,_rz,_rf,_rc],[1,66522,_wN,_wP,_wW,891847,941939,891846,58060,_wO,1,_w1,_wQ]⟩,⟨[_rbx,_rj,_ry,_rw,_rb,_rg,_rl,_rh,_rs,_rk,_rD,_rF,_rz,_rc],[1,_wN,-75398,1783686,141923,_wP,_w1,_wW,141924,_wm,70957,_wO,141921,_wQ]⟩,⟨[_rbx,_ry,_ri,_rb,_ra,_rh,_rV,_re,_rL,_rp,_rf,_rd,_rc],[3,-2675538,53220,5501351,_w2,1576650,2675539,_wE,2675538,_wbb,2675529,1,_w3]⟩,⟨[_rbx,_rw,_ri,_rb,_ra,_rl,_rh,_rV,_rk,_rp,_rC,_rd,_rc],[3,5351058,53220,2501358,_w2,2675529,1576650,1,_wE,_wbb,9,1,_w3]⟩,⟨[_rbx,_rO,_ri,_rb,_ra,_rl,_rh,_ru,_rD,_re,_ro,_rp,_rc],[1,1783686,_wN,1833786,_wO,_w1,_wW,4,1,_wm,1,_wP,_wQ]⟩,⟨[_rbx,_ry,_ri,_rb,_ra,_rg,_rh,_rV,_re,_rL,_rf,_rd,_rc],[3,-1624437,53220,5501351,_w2,_wbb,1576650,2675539,_wE,2675538,2675529,1,_w3]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 _v3) (_m 891846 _v0)) (_m (-891843) _v1)) (_m (-525550) _v2)) (_m 833787 _v5)) (_m (-999999) _v4)) (_m 350367 _v8)) (_m 1 _v1)) (_m 262776 _v7)) (_m 70961 _v6)) (_m 17740 _v11)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 _v3) (_m 891846 _v0)) (_m (-891843) _v1)) (_m (-525550) _v2)) (_m 833787 _v5)) (_m (-999999) _v4)) (_m 350367 _v8)) (_m 1 _v1)) (_m 262776 _v7)) (_m 70961 _v6)) (_m 17740 _v11)))],[1,1]⟩,⟨[_rbK,_rj,_ry,_rb,_ra,_rg,_rA,_re,_rbi,_rf,_rQ,_rd,_rc],[1,_wN,-1114817,787125,_wO,_wP,366296,716159,891846,891842,1,70960,_wQ]⟩,⟨[_rbK,_ry,_rw,_ri,_rb,_ra,_rl,_rm,_rJ,_ro,_rx,_r3,_rk,_rd],[3,-36,5351052,53220,2501345,_w2,2675526,_w3,262779,1,13,1051088,_wE,1]⟩,⟨[_rbK,_ry,_rO,_ri,_rb,_ra,_rl,_rn,_rm,_rJ,_re,_ro,_r3,_rd],[3,-36,5351078,53220,5501338,_w2,2675539,13,_w3,262779,2999980,1,_wbb,1]⟩,⟨[_rbK,_ry,_ri,_rb,_ra,_rm,_rJ,_re,_ro,_rx,_rbl,_rf,_rd],[3,-1624474,53220,2825812,_w2,_w3,262779,_wE,1,_wbb,1624438,2675526,1]⟩,⟨[_rbK,_ry,_ri,_rb,_ra,_rT,_re,_ro,_rx,_rB,_rf,_rC,_rd],[3,-2102232,53220,4450250,_w2,_w3,_wE,1,_wbb,262779,2675526,1624438,1]⟩,⟨[_rbK,_ry,_ri,_ra,_rm,_rJ,_re,_ro,_rx,_rbl,_rk,_rf,_rd],[3,-1624474,53220,_w2,_w3,262779,174181,1,_wbb,1624438,2825812,2675526,1]⟩,⟨[_rbK,_ry,_ri,_rb,_ra,_rB,_rT,_ro,_rx,_rk,_rf,_rC,_rd],[3,-2102232,53220,1450257,_w2,262779,_w3,1,_wbb,_wE,2675526,1624438,1]⟩]
private theorem _H2:FQ.allOkW 0 _L2=true:=by decide +kernel
private theorem _c2 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L2 i).rs:=FQ.applyCW e 0 _L2 _H2 i
private abbrev _L3:List FQ.C:=[⟨[_rbK,_ry,_rw,_ri,_rb,_ra,_rl,_rK,_rm,_ro,_rk,_rW,_rC,_rd],[3,-6,5351052,53220,2501358,_w2,2675526,788322,_w3,1,_wE,_wbb,13,1]⟩,⟨[_rbK,_ry,_rO,_ri,_rb,_ra,_rl,_rn,_rm,_rJ,_ro,_r3,_rf,_rd],[3,-36,5351078,53220,2501358,_w2,2675539,_wE,_w3,262779,1,_wbb,2999980,1]⟩,⟨[_rbK,_rj,_ry,_rb,_ra,_rB,_rT,_re,_ro,_rx,_ru,_rf,_rd],[3,53220,-2102232,1310270,_w2,262779,_w3,2148473,1,_wbb,1624438,2675526,212881]⟩,⟨[_rbK,_ry,_rO,_ri,_rb,_ra,_rl,_rn,_rK,_rm,_ro,_rW,_rf,_rd],[3,-6,5351078,53220,2501358,_w2,2675539,_wE,788322,_w3,1,_wbb,2999980,1]⟩,⟨[_rbK,_rj,_ry,_ri,_ra,_rA,_re,_rZ,_rx,_rbj,_rf,_rd,_rq,_rc],[295,3626728,-272493270,1606572,20933495,140004699,109182541,63894463,103358265,95841842,263093390,46454291,95841842,77518920]⟩,⟨[_rbK,_ry,_ri,_ra,_rA,_rn,_re,_ro,_rx,_rbd,_rf,_rd,_rc],[3,-1146680,53220,_w2,2723327,2825812,174181,1,_wbb,1624438,5501338,1,_w3]⟩,⟨[_rbK,_ry,_ri,_rb,_ra,_rg,_rm,_rB,_rr,_rM,_rS,_rf,_rd,_rq],[36,-45102756,638640,18179350,2554596,12613212,9459936,11944464,11836946,8999973,567391,30971530,18,11836946]⟩,⟨[_rbK,_ry,_ri,_rb,_ra,_rA,_rp,_rr,_rM,_rS,_rf,_rd,_rq,_rc],[36,-9938112,638640,18179350,2554596,2484528,12613212,11836946,8999973,567391,30971530,18,11836946,9459936]⟩,⟨[_rbK,_ry,_ri,_rb,_ra,_rg,_rB,_rm,_rE,_rr,_rk,_rf,_rd,_rq],[5,-16371854,88700,1493391,354805,1751835,4037208,1313880,1783691,2675539,1432603,4459210,891848,2675539]⟩,⟨[_rbK,_ry,_rb4,_ri,_rb,_ra,_rg,_rl,_rK,_rm,_rE,_rr,_rk,_rd,_rq],[5,12262766,8918420,88700,4168917,354805,1751835,4459210,1313844,1313880,7,13,4999971,6,13]⟩,⟨[_rbK,_ry,_rcb,_ri,_rb,_ra,_rg,_rU,_rA,_rE,_rr,_rbm,_rf,_rd,_rc],[4,-4189706,2865206,70960,335151,283844,1401468,1432603,3897786,1999994,_wE,_wE,4999971,_wm,1051104]⟩,⟨[_rbK,_ry,_rce,_ri,_rb,_ra,_rg,_rl,_rm,_rE,_re,_rr,_rbm,_rf,_rd],[1,1839426,1345736,_wN,1527214,_wO,_wP,672868,_wQ,87591,824815,131387,131387,218974,43796]⟩,⟨[_rbK,_rj,_ry,_ra,_rg,_rm,_rbk,_re,_rr,_rM,_rS,_rf,_rq,_rc],[15,266100,-6691030,1064415,5255505,1803200,2128815,4357237,5421727,2660687,1190851,10995928,5421727,2138440]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 727 _v3) (_m 4642 _v0)) (_m (-5362) _v1)) (_m (-3264) _v2)) (_m 6856 _v5)) (_m (-6488) _v4)) (_m 2177 _v8)) (_m 10001 (_k 0))) (_m 1633 _v7)) (_m 364 _v6)) (_m 0 _v11)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 727 _v3) (_m 4642 _v0)) (_m (-5362) _v1)) (_m (-3264) _v2)) (_m 6856 _v5)) (_m (-6488) _v4)) (_m 2177 _v8)) (_m 10001 (_k 0))) (_m 1633 _v7)) (_m 364 _v6)))],[1,1]⟩,⟨[_rbu,_rt,_ra,_rh,_rP,_re,_rL,_rp,_rf,_rQ,_rd,_rc],[1,-4642,364,3264,6237,108,4642,2177,5362,2179,1595,1633]⟩,⟨[_rbu,_rt,_rb,_ra,_rh,_rV,_re,_rL,_rp,_rf,_rd,_rc],[3,-13926,34943,1092,9792,14653,16556,13926,6531,16086,727,4899]⟩,⟨[_rbu,_rt,_rw,_rb,_ra,_rl,_rh,_rs,_re,_rz,_rp,_rf,_rc],[1,-727,9284,12617,364,4642,3264,727,6488,727,2177,720,1633]⟩,⟨[_rbu,_rb,_ra,_rh,_rk,_ru,_ro,_rp,_rf,_rd,_rc],[3,18387,1092,9792,16556,14653,727,6531,16086,727,4899]⟩,⟨[_rbu,_rO,_rb,_ra,_rl,_rh,_ru,_rD,_re,_ro,_rp,_rc],[1,10724,13344,364,5362,3264,7,727,6488,727,2177,1633]⟩,⟨[_rbu,_rw,_rb,_ra,_rl,_rh,_rk,_rX,_ro,_rp,_rd,_rc],[3,32172,18387,1092,16086,9792,16556,1433,727,6531,727,4899]⟩,⟨[_rbu,_ra,_rh,_rs,_rY,_re,_rZ,_rp,_rf,_rd,_rc],[1,364,3264,2179,6237,108,2463,2177,5362,1595,1633]⟩,⟨[_rbu,_rw,_rb,_ra,_rl,_rh,_rk,_rD,_ro,_rp,_rd,_rc],[2,21448,13691,728,10724,6528,12948,1433,1440,4354,7,3266]⟩,⟨[_rbu,_rO,_rb,_ra,_rl,_rh,_rD,_re,_ro,_rp,_rd,_rc],[2,21448,26639,728,10724,6528,1433,12948,1440,4354,7,3266]⟩,⟨[_rbu,_rt,_ra,_rg,_rh,_rP,_re,_rL,_rf,_rQ,_rd,_rc],[1,-2465,364,2177,3264,6237,108,4642,5362,2179,1595,1633]⟩,⟨[_rbu,_rt,_rb,_ra,_rg,_rh,_rV,_re,_rL,_rf,_rd,_rc],[3,-7395,34943,1092,6531,9792,14653,16556,13926,16086,727,4899]⟩,⟨[_rbu,_rt,_rb,_ra,_rh,_rs,_rk,_rp,_rz,_rf,_rC,_rc],[1,-727,6129,364,3264,727,6488,2177,727,5362,4642,1633]⟩,⟨[_rbu,_rt,_rb,_ra,_rh,_ru,_rD,_re,_rp,_rz,_rf,_rc],[1,-727,13344,364,3264,5369,727,6488,2177,727,5362,1633]⟩,⟨[_rt,_rL,_rz],[-2,1,1]⟩,⟨[_rbu,_rt,_rb,_ra,_rg,_rh,_rs,_rk,_ru,_rG,_rf,_rc],[1,-4,6129,364,2177,3264,727,6488,4642,727,5362,1633]⟩,⟨[_rbu,_rt,_rO,_rb,_ra,_rg,_rl,_rh,_ru,_rD,_re,_rG,_rc],[1,-4,10724,13344,364,2177,5362,3264,7,727,6488,727,1633]⟩,⟨[_rbu,_rt,_rw,_rb,_ra,_rg,_rl,_rh,_rs,_rk,_rX,_rG,_rc],[1,-4,10724,6129,364,2177,5362,3264,727,6488,720,727,1633]⟩,⟨[_rbu,_rt,_rb,_ra,_rg,_rh,_rs,_rk,_rY,_rG,_rf,_rc],[1,-4,1487,364,2177,3264,5369,6488,4642,727,5362,1633]⟩]
private theorem _H3:FQ.allOkW 0 _L3=true:=by decide +kernel
private theorem _c3 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L3 i).rs:=FQ.applyCW e 0 _L3 _H3 i
private abbrev _L4:List FQ.C:=[⟨[_rbu,_rt,_rw,_rb,_ra,_rg,_rl,_rh,_rs,_rk,_rD,_rG,_rc],[1,-4,10724,6849,364,2177,5362,3264,7,6488,720,727,1633]⟩,⟨[_rbu,_rt,_rb,_rg,_rh,_rs,_rk,_ru,_rF,_rz,_rf,_rc],[1,-6,6129,2177,3264,727,6488,4642,364,727,5362,1633]⟩,⟨[_rbu,_rt,_rO,_rb,_rg,_rl,_rh,_ru,_rD,_re,_rF,_rz,_rc],[1,-6,10724,13344,2177,5362,3264,7,727,6488,364,727,1633]⟩,⟨[_rbu,_rt,_rw,_rb,_rg,_rl,_rh,_rs,_rk,_rX,_rF,_rz,_rc],[1,-6,10724,6129,2177,5362,3264,727,6488,720,364,727,1633]⟩,⟨[_rbu,_rt,_rb,_rg,_rh,_rs,_rk,_rY,_rF,_rz,_rf,_rc],[1,-6,1487,2177,3264,5369,6488,4642,364,727,5362,1633]⟩,⟨[_rbu,_rt,_rw,_rb,_rg,_rl,_rh,_rs,_rk,_rD,_rF,_rz,_rc],[1,-6,10724,6849,2177,5362,3264,7,6488,720,364,727,1633]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 727 _v3) (_m 4642 _v0)) (_m (-5362) _v1)) (_m (-3264) _v2)) (_m 6856 _v5)) (_m (-6488) _v4)) (_m 2177 _v8)) (_m 10001 _v1)) (_m 1633 _v7)) (_m 364 _v6)) (_m 0 _v11)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 727 _v3) (_m 4642 _v0)) (_m (-5362) _v1)) (_m (-3264) _v2)) (_m 6856 _v5)) (_m (-6488) _v4)) (_m 2177 _v8)) (_m 10001 _v1)) (_m 1633 _v7)) (_m 364 _v6)))],[1,1]⟩,⟨[_rbn,_rt,_rb,_ra,_rg,_rA,_rn,_re,_rbi,_rQ,_rc],[1,-3335,7978,364,2177,1378,4639,1849,4642,727,1633]⟩,⟨[_rbn,_rt,_rb,_ra,_rn,_rm,_rJ,_ro,_rx,_rk,_rC,_rd],[3,-60,11856,1092,13917,4899,1638,727,6531,2639,8122,727]⟩,⟨[_rbn,_rt,_rb,_ra,_rn,_rm,_rJ,_re,_ro,_rx,_ru,_rd],[3,-60,14495,1092,13917,4899,1638,2639,727,6531,8122,727]⟩,⟨[_rt,_rK,_rB],[-4,1,1]⟩,⟨[_rbn,_rt,_rb,_ra,_rn,_rT,_re,_ro,_rx,_rB,_rC,_rd],[3,-13104,14495,1092,13917,4899,2639,727,6531,1638,8122,727]⟩,⟨[_rt,_rB,_rK],[-4,1,1]⟩,⟨[_rbn,_rt,_rb,_ra,_rn,_rB,_rT,_re,_ro,_rx,_rC,_rd],[3,-13104,14495,1092,13917,1638,4899,2639,727,6531,8122,727]⟩,⟨[_rbn,_rt,_rb,_ra,_rn,_rK,_rm,_ro,_rk,_rW,_rC,_rd],[3,-18,18387,1092,13917,4893,4899,727,2639,6531,14653,727]⟩,⟨[_rbn,_rt,_rb,_ra,_rn,_rK,_rm,_re,_ro,_ru,_rW,_rd],[3,-18,21026,1092,13917,4893,4899,2639,727,14653,6531,727]⟩,⟨[_rbn,_rt,_rb,_ra,_rA,_rn,_rZ,_rx,_rR,_rbj,_rd,_rq,_rc],[5,-18870,11638,1820,10809,16764,4203,10885,6431,8122,3919,8122,8165]⟩,⟨[_rbn,_rt,_rb,_ra,_rA,_rn,_ro,_rx,_rbd,_rf,_rd,_rc],[3,-3200,3734,1092,12983,16556,727,6531,8122,2639,727,4899]⟩,⟨[_rbn,_rt,_rb,_ra,_rg,_rm,_rB,_rr,_rM,_rS,_rR,_rd,_rq],[18,-123798,76096,6552,39186,29394,35070,34226,22653,1006,85514,6543,34226]⟩,⟨[_rbn,_rt,_rb,_ra,_rA,_rp,_rr,_rM,_rS,_rR,_rd,_rq,_rc],[18,-22704,76096,6552,5676,39186,34226,22653,1006,85514,6543,34226,29394]⟩,⟨[_rbn,_rt,(_t _v12 (_k 22)),_r1,_ra,_rg,_rU,_rA,_rE,_rr,_rf,_rd,_rq,_rc],[3,-43742,31984,7960,1092,6531,15992,26982,11531,18387,2075,6856,18387,4899]⟩,⟨[_rt,_rbU,_rbE,_r1,_rU,_rA,_rE,_re,_rr,_rd,_rq],[-14,10,5,7,5,6,2,3,3,1,3]⟩,⟨[_rbn,_rt,_rbU,_rb,_r1,_ra,_rg,_rU,_rm,_rE,_rB,_rr,_rd,_rq],[1,-51832,9278,415,2100,364,2177,4639,1633,3567,9797,5714,2147,5714]⟩,⟨[_rbn,_rb5,_r0,_rb,_ra,_rl,_rp,_rr,_rM,_rS,_rd,_rq,_rc],[6,5676,30712,26942,2184,2838,13062,9832,7551,20,2181,9832,9798]⟩,⟨[_rbn,_rt,_r0,_rb,_ra,_rg,_rA,_rn,_rba,_rr,_rd,_rq,_rc],[5,-32502,15139,15992,1820,10885,12986,8056,8557,14653,6096,14653,8165]⟩,⟨[_rbn,_rt,_rbU,_rb,_r1,_ra,_rg,_rU,_rB,_rm,_rE,_rr,_rd,_rq],[1,-51832,9278,415,2100,364,2177,4639,9797,1633,3567,5714,2147,5714]⟩,⟨[_rbn,_rt,_rb5,_r0,_rb,_ra,_rg,_rl,_rK,_rm,_rbe,_rk,_rd],[3,42064,29306,28570,18387,1092,6531,14653,4893,4899,727,16556,727]⟩,⟨[_rbn,_rt,_rbU,_r0,_rb,_ra,_rg,_rU,_rA,_rE,_rr,_rbm,_rd,_rc],[1,-5294,4028,2625,1990,364,2177,2014,5014,2517,4139,4139,1622,1633]⟩,⟨[_rbn,_rt,_rb,_ra,_rg,_rn,_rm,_rE,_rB,_rr,_rR,_rd,_rq],[5,-82878,15992,1820,10885,8056,8165,8557,21151,14653,15139,6096,14653]⟩,⟨[_rbn,_rt,_rb9,_rb,_ra,_rl,_rn,_rE,_rp,_rr,_rR,_rd,_rq,_rc],[3,12685,12986,13491,1092,6493,10028,2537,6531,4896,10382,2359,4896,4899]⟩,⟨[_rbn,_rt,_rb,_ra,_rg,_rA,_rn,_rba,_rr,_rR,_rd,_rq,_rc],[5,-32502,15992,1820,10885,12986,8056,8557,14653,15139,6096,14653,8165]⟩,⟨[_rbn,_rt,_rb,_ra,_rg,_rn,_rB,_rm,_rE,_rr,_rR,_rd,_rq],[5,-82878,15992,1820,10885,8056,21151,8165,8557,14653,15139,6096,14653]⟩]
private theorem _H4:FQ.allOkW 0 _L4=true:=by decide +kernel
private theorem _c4 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L4 i).rs:=FQ.applyCW e 0 _L4 _H4 i
private abbrev _L5:List FQ.C:=[⟨[_rbn,_rt,_rb9,_rb,_ra,_rg,_rl,_rn,_rK,_rm,_rbe,_rR,_rd],[3,42064,29306,18387,1092,6531,14653,16556,4893,4899,727,12014,727]⟩,⟨[_rbn,_rt,_rb,_ra,_rg,_rm,_rbk,_rr,_rM,_rS,_rR,_rq,_rc],[3,-5250,13652,1092,6531,1962,2181,4735,4866,410,14737,4735,2937]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 _v3) (_m 5002 _v0)) (_m (-4999) _v1)) (_m (-3079) _v2)) (_m 4517 _v5)) (_m (-6088) _v4)) (_m 2054 _v8)) (_m 10001 (_k 0))) (_m 1541 _v7)) (_m 377 _v6)) (_m 94 _v11)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 _v3) (_m 5002 _v0)) (_m (-4999) _v1)) (_m (-3079) _v2)) (_m 4517 _v5)) (_m (-6088) _v4)) (_m 2054 _v8)) (_m 10001 (_k 0))) (_m 1541 _v7)) (_m 377 _v6)) (_m 94 _v11)))],[1,1]⟩,⟨[_rbF,_rt,_ri,_ra,_rh,_rP,_re,_rL,_rp,_rf,_rQ,_rd,_rc],[5,-25010,470,1885,15395,30612,8032,25010,10270,24995,13811,5602,7705]⟩,⟨[_rbF,_rj,_rt,_rw,_rb,_ra,_rl,_rh,_rs,_re,_rz,_rp,_rf,_rc],[1,94,-753,9252,6562,377,4626,_ws,_wg,6088,753,_wo,373,_wp]⟩,⟨[_rbF,_rw,_ri,_rb,_ra,_rl,_rh,_rs,_rP,_rk,_rp,_rd,_rc],[2,19996,188,9025,754,_wc,6158,6,7,12172,4108,1,3082]⟩,⟨[_rbF,_rO,_ri,_rb,_ra,_rl,_rh,_rP,_re,_rZ,_rp,_rd,_rc],[1,_wc,94,10591,377,_wb,_ws,5,6080,3,_wo,2,_wp]⟩,⟨[_rbF,_rt,_ri,_ra,_rg,_rh,_rP,_re,_rL,_rf,_rQ,_rd,_rc],[5,-14740,470,1885,10270,15395,30612,8032,25010,24995,13811,5602,7705]⟩,⟨[_rbF,_rj,_rt,_rb,_ra,_rh,_rs,_rk,_rp,_rz,_rf,_rC,_rc],[1,94,-753,474,377,_ws,_wg,6088,_wo,753,_wb,4626,_wp]⟩,⟨[_rbF,_rj,_rt,_rb,_ra,_rh,_ru,_rD,_re,_rp,_rz,_rf,_rc],[1,94,-753,7691,377,_ws,5755,_wg,6088,_wo,753,_wb,_wp]⟩,⟨[_rbF,_rj,_rt,_rb,_ra,_rg,_rh,_rs,_rk,_ru,_rG,_rf,_rc],[1,94,-205,474,377,_wo,_ws,_wg,6088,4626,753,_wb,_wp]⟩,⟨[_rbF,_rj,_rt,_rw,_rb,_ra,_rg,_rl,_rh,_rs,_rk,_rX,_rG,_rc],[1,94,-205,_wc,474,377,_wo,_wb,_ws,_wg,6088,373,753,_wp]⟩,⟨[_rbF,_rj,_rt,_ra,_rg,_rh,_rs,_rk,_rY,_re,_rG,_rf,_rc],[1,94,-205,377,_wo,_ws,5755,1936,4626,4152,753,_wb,_wp]⟩,⟨[_rbF,_rj,_rt,_rw,_rb,_ra,_rg,_rl,_rh,_rs,_rk,_rD,_rG,_rc],[1,94,-205,_wc,847,377,_wo,_wb,_ws,756,6088,373,753,_wp]⟩,⟨[_rbF,_rj,_rt,_rb,_ra,_rg,_rh,_ru,_rD,_re,_rG,_rf,_rc],[1,94,-205,7691,377,_wo,_ws,5755,_wg,6088,753,_wb,_wp]⟩,⟨[_rbF,_rj,_rt,_rb,_rg,_rh,_rs,_rk,_ru,_rF,_rz,_rf,_rc],[1,94,-207,474,_wo,_ws,_wg,6088,4626,377,753,_wb,_wp]⟩,⟨[_rbF,_rj,_rt,_rw,_rb,_rg,_rl,_rh,_rs,_rk,_rX,_rF,_rz,_rc],[1,94,-207,_wc,474,_wo,_wb,_ws,_wg,6088,373,377,753,_wp]⟩,⟨[_rbF,_rj,_rt,_rg,_rh,_rs,_rk,_rY,_re,_rF,_rz,_rf,_rc],[1,94,-207,_wo,_ws,5755,1936,4626,4152,377,753,_wb,_wp]⟩,⟨[_rbF,_rj,_rt,_rw,_rb,_rg,_rl,_rh,_rs,_rk,_rD,_rF,_rz,_rc],[1,94,-207,_wc,847,_wo,_wb,_ws,756,6088,373,377,753,_wp]⟩,⟨[_rbF,_rj,_rt,_rb,_rg,_rh,_ru,_rD,_re,_rF,_rz,_rf,_rc],[1,94,-207,7691,_wo,_ws,5755,_wg,6088,377,753,_wb,_wp]⟩,⟨[_rbF,_rj,_rt,_rb,_ra,_rh,_rV,_re,_rL,_rp,_rf,_rd,_rc],[3,282,-15006,15170,1131,9237,_wd,13748,_wF,6162,14997,_wg,4623]⟩,⟨[_rbF,_rw,_ri,_rb,_ra,_rl,_rh,_rV,_rk,_rp,_rC,_rd,_rc],[3,29994,282,13548,1131,14997,9237,1,18260,6162,9,1,4623]⟩,⟨[_rbF,_rO,_ri,_rb,_ra,_rl,_rh,_ru,_rD,_re,_ro,_rp,_rc],[1,_wc,94,10605,377,_wb,_ws,4,1,6088,1,_wo,_wp]⟩,⟨[_rbF,_rj,_rt,_rb,_ra,_rg,_rh,_rV,_re,_rL,_rf,_rd,_rc],[3,282,-8844,15170,1131,6162,9237,_wd,13748,_wF,14997,_wg,4623]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 _v3) (_m 5002 _v0)) (_m (-4999) _v1)) (_m (-3079) _v2)) (_m 4517 _v5)) (_m (-6088) _v4)) (_m 2054 _v8)) (_m 10001 _v1)) (_m 1541 _v7)) (_m 377 _v6)) (_m 94 _v11)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 _v3) (_m 5002 _v0)) (_m (-4999) _v1)) (_m (-3079) _v2)) (_m 4517 _v5)) (_m (-6088) _v4)) (_m 2054 _v8)) (_m 10001 _v1)) (_m 1541 _v7)) (_m 377 _v6)) (_m 94 _v11)))],[1,1]⟩,⟨[_rbo,_rj,_rt,_ri,_rb,_ra,_rg,_rA,_rn,_rbi,_rQ,_rd,_rc],[8,543,-45104,209,12779,3016,16432,15384,40016,40016,8,2172,12328]⟩,⟨[_rbo,_rt,_ri,_rb,_ra,_rn,_rm,_rJ,_ro,_rx,_rk,_rC,_rd],[3,-84,282,7386,1131,_wF,4623,1548,1,6162,3254,8845,1]⟩,⟨[_rbo,_rt,_ri,_rb,_ra,_rn,_rm,_rJ,_ro,_rx,_ru,_rf,_rd],[3,-84,282,7386,1131,18260,4623,1548,1,6162,8845,3254,1]⟩,⟨[_rbo,_rj,_rt,_ri,_ra,_rn,_rT,_re,_ro,_rx,_rB,_rC,_rd],[177,10640,-730656,5998,66729,885354,272757,21746,59,363558,91332,521855,42619]⟩,⟨[_rbo,_rt,_ri,_rb,_ra,_rn,_rm,_rJ,_re,_ro,_rx,_ru,_rd],[3,-84,282,10640,1131,_wF,4623,1548,3254,1,6162,8845,1]⟩,⟨[_rbo,_rj,_rt,_ri,_ra,_rn,_rB,_rT,_re,_ro,_rx,_rC,_rd],[177,10640,-730656,5998,66729,885354,91332,272757,21746,59,363558,521855,42619]⟩,⟨[_rbo,_rt,_ri,_rb,_ra,_rn,_rK,_rm,_ro,_rk,_rW,_rC,_rd],[3,-24,282,13548,1131,_wF,4614,4623,1,3254,6162,_wd,1]⟩]
private theorem _H5:FQ.allOkW 0 _L5=true:=by decide +kernel
private theorem _c5 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L5 i).rs:=FQ.applyCW e 0 _L5 _H5 i
private abbrev _L6:List FQ.C:=[⟨[_rbo,_rt,_ri,_rb,_ra,_rn,_rK,_rm,_ro,_ru,_rW,_rf,_rd],[3,-24,282,13548,1131,18260,4614,4623,1,_wd,6162,3254,1]⟩,⟨[_rbo,_rt,_ri,_rb,_ra,_rA,_rn,_rZ,_rx,_rR,_rbj,_rd,_rq,_rc],[1,-4745,94,693,377,2513,3728,1179,_wo,1274,1769,590,1769,_wp]⟩,⟨[_rbo,_rt,_ri,_rb,_ra,_rA,_rn,_re,_ro,_rx,_rbd,_rd,_rc],[3,-5390,282,1795,1131,14615,_wF,3254,1,6162,8845,1,4623]⟩,⟨[_rbo,_rt,_ri,_rb,_ra,_rg,_rm,_rB,_rr,_rM,_rS,_rR,_rd,_rq],[18,-110892,1692,49522,6786,36972,27738,32352,31766,27387,874,91784,9,31766]⟩,⟨[_rbo,_rt,_ri,_rb,_ra,_rA,_rp,_rr,_rM,_rS,_rR,_rd,_rq,_rc],[18,-18456,1692,49522,6786,4614,36972,31766,27387,874,91784,9,31766,27738]⟩,⟨[_rt,(_t _v12 (_k 22)),_r1,_rU,_rA,_rE,_re,_rr,_rf,_rd,_rq],[-14,10,7,5,6,2,3,3,5,1,3]⟩,⟨[_rbo,_rt,_rbU,_r0,_ri,_ra,_rg,_rU,_rm,_rE,_re,_rB,_rr,_rd,_rq],[1,-37037,5142,2431,94,377,_wo,2571,_wp,3029,28,7550,4544,1515,4544]⟩,⟨[_rbo,_r0,_rb5,_ri,_rb,_ra,_rl,_rp,_rr,_rM,_rS,_rd,_rq,_rc],[6,32389,4614,564,17789,2262,2307,12324,9307,9129,35,3,9307,9246]⟩,⟨[_rbo,_rt,_r0,_ri,_rb,_ra,_rg,_rA,_rn,_rba,_rr,_rd,_rq,_rc],[5,-38203,14586,470,7573,1885,10270,14619,10424,10003,_wd,5004,_wd,7705]⟩,⟨[_rbo,_rt,_rbU,_r0,_ri,_ra,_rg,_rU,_rB,_rm,_rE,_re,_rr,_rd,_rq],[1,-37037,5142,2431,94,377,_wo,2571,7550,_wp,3029,28,4544,1515,4544]⟩,⟨[_rbo,_rt,_r0,_rb5,_ri,_rb,_ra,_rg,_rl,_rK,_rm,_rbe,_rk,_rd],[3,43105,30013,30014,282,13548,1131,6162,_wd,4614,4623,1,18260,1]⟩,⟨[_rbo,_rt,_rbU,_r0,_ri,_ra,_rg,_rU,_rA,_rE,_re,_rr,_rbm,_rd,_rc],[1,-6837,5142,2431,94,377,_wo,2571,6009,3029,28,4544,4544,1515,_wp]⟩,⟨[_rbo,_rt,_ri,_rb,_ra,_rg,_rn,_rm,_rE,_rB,_rr,_rR,_rd,_rq],[5,-87487,470,7573,1885,10270,10424,7705,10003,22324,_wd,14586,5004,_wd]⟩,⟨[_rbo,_rt,_rb9,_ri,_rb,_ra,_rl,_rn,_rE,_rp,_rr,_rR,_rd,_rq,_rc],[2,10260,9746,188,5953,754,4873,8068,2052,4108,_ws,6809,1027,_ws,3082]⟩,⟨[_rbo,_rt,_ri,_rb,_ra,_rg,_rA,_rn,_rba,_rr,_rR,_rd,_rq,_rc],[5,-38203,470,7573,1885,10270,14619,10424,10003,_wd,14586,5004,_wd,7705]⟩,⟨[_rbo,_rt,_ri,_rb,_ra,_rg,_rn,_rB,_rm,_rE,_rr,_rR,_rd,_rq],[5,-87487,470,7573,1885,10270,10424,22324,7705,10003,_wd,14586,5004,_wd]⟩,⟨[_rbo,_rt,_rb9,_ri,_rb,_ra,_rg,_rl,_rn,_rK,_rm,_rbe,_rR,_rd],[3,43105,30014,282,13548,1131,6162,_wd,18260,4614,4623,1,11753,1]⟩,⟨[_rbo,_rj,_rt,_r1,_ra,_rg,_rm,_rbk,_re,_rr,_rM,_rR,_rq,_rc],[3,282,-5197,11347,1131,6162,2243,2259,2075,3497,6884,_wF,3497,2380]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 _v3) (_m 5002 _v0)) (_m (-4999) _v1)) (_m (-3079) _v2)) (_m 4509 _v5)) (_m (-6095) _v4)) (_m 2054 _v8)) (_m 10001 (_k 0))) (_m 1541 _v7)) (_m 377 _v6)) (_m 94 _v11)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 _v3) (_m 5002 _v0)) (_m (-4999) _v1)) (_m (-3079) _v2)) (_m 4509 _v5)) (_m (-6095) _v4)) (_m 2054 _v8)) (_m 10001 (_k 0))) (_m 1541 _v7)) (_m 377 _v6)) (_m 94 _v11)))],[1,1]⟩,⟨[_rbG,_rt,_ri,_ra,_rh,_rP,_re,_rL,_rp,_rf,_rQ,_rd,_rc],[5,-25010,470,1885,15395,30611,8071,25010,10270,24995,13813,5601,7705]⟩,⟨[_rbG,_rj,_rt,_rw,_rb,_ra,_rl,_rh,_rs,_re,_rz,_rp,_rf,_rc],[1,94,-753,9252,6561,377,4626,_ws,_wg,6095,753,_wo,373,_wp]⟩,⟨[_rbG,_rw,_ri,_rb,_ra,_rl,_rh,_rs,_rP,_rk,_rp,_rd,_rc],[2,19996,188,9009,754,_wc,6158,6,7,12186,4108,1,3082]⟩,⟨[_rbG,_rO,_ri,_rb,_ra,_rl,_rh,_rP,_re,_rZ,_rp,_rd,_rc],[1,_wc,94,10590,377,_wb,_ws,5,6087,3,_wo,2,_wp]⟩,⟨[_rbG,_rt,_ri,_ra,_rg,_rh,_rP,_re,_rL,_rf,_rQ,_rd,_rc],[5,-14740,470,1885,10270,15395,30611,8071,25010,24995,13813,5601,7705]⟩,⟨[_rbG,_rj,_rt,_rb,_ra,_rh,_rs,_rk,_rp,_rz,_rf,_rC,_rc],[1,94,-753,466,377,_ws,_wg,6095,_wo,753,_wb,4626,_wp]⟩,⟨[_rbG,_rj,_rt,_rb,_ra,_rh,_ru,_rD,_re,_rp,_rz,_rf,_rc],[1,94,-753,7690,377,_ws,5755,_wg,6095,_wo,753,_wb,_wp]⟩,⟨[_rbG,_rj,_rt,_rb,_ra,_rg,_rh,_rs,_rk,_ru,_rG,_rf,_rc],[1,94,-205,466,377,_wo,_ws,_wg,6095,4626,753,_wb,_wp]⟩,⟨[_rbG,_rj,_rt,_rw,_rb,_ra,_rg,_rl,_rh,_rs,_rk,_rX,_rG,_rc],[1,94,-205,_wc,466,377,_wo,_wb,_ws,_wg,6095,373,753,_wp]⟩,⟨[_rbG,_rj,_rt,_ra,_rg,_rh,_rs,_rk,_rY,_re,_rG,_rf,_rc],[1,94,-205,377,_wo,_ws,5755,1935,4626,4160,753,_wb,_wp]⟩,⟨[_rbG,_rj,_rt,_rw,_rb,_ra,_rg,_rl,_rh,_rs,_rk,_rD,_rG,_rc],[1,94,-205,_wc,839,377,_wo,_wb,_ws,756,6095,373,753,_wp]⟩,⟨[_rbG,_rj,_rt,_rb,_ra,_rg,_rh,_ru,_rD,_re,_rG,_rf,_rc],[1,94,-205,7690,377,_wo,_ws,5755,_wg,6095,753,_wb,_wp]⟩,⟨[_rbG,_rj,_rt,_rb,_rg,_rh,_rs,_rk,_ru,_rF,_rz,_rf,_rc],[1,94,-207,466,_wo,_ws,_wg,6095,4626,377,753,_wb,_wp]⟩]
private theorem _H6:FQ.allOkW 0 _L6=true:=by decide +kernel
private theorem _c6 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L6 i).rs:=FQ.applyCW e 0 _L6 _H6 i
private abbrev _L7:List FQ.C:=[⟨[_rbG,_rj,_rt,_rw,_rb,_rg,_rl,_rh,_rs,_rk,_rX,_rF,_rz,_rc],[1,94,-207,_wc,466,_wo,_wb,_ws,_wg,6095,373,377,753,_wp]⟩,⟨[_rbG,_rj,_rt,_rg,_rh,_rs,_rk,_rY,_re,_rF,_rz,_rf,_rc],[1,94,-207,_wo,_ws,5755,1935,4626,4160,377,753,_wb,_wp]⟩,⟨[_rbG,_rj,_rt,_rw,_rb,_rg,_rl,_rh,_rs,_rk,_rD,_rF,_rz,_rc],[1,94,-207,_wc,839,_wo,_wb,_ws,756,6095,373,377,753,_wp]⟩,⟨[_rbG,_rj,_rt,_rb,_rg,_rh,_ru,_rD,_re,_rF,_rz,_rf,_rc],[1,94,-207,7690,_wo,_ws,5755,_wg,6095,377,753,_wb,_wp]⟩,⟨[_rbG,_rj,_rt,_rb,_ra,_rh,_rV,_re,_rL,_rp,_rf,_rd,_rc],[3,282,-15006,15167,1131,9237,_wd,13769,_wF,6162,14997,_wg,4623]⟩,⟨[_rbG,_rw,_ri,_rb,_ra,_rl,_rh,_rV,_rk,_rp,_rC,_rd,_rc],[3,29994,282,13524,1131,14997,9237,1,18281,6162,9,1,4623]⟩,⟨[_rbG,_rO,_ri,_rb,_ra,_rl,_rh,_ru,_rD,_re,_ro,_rp,_rc],[1,_wc,94,10604,377,_wb,_ws,4,1,6095,1,_wo,_wp]⟩,⟨[_rbG,_rj,_rt,_rb,_ra,_rg,_rh,_rV,_re,_rL,_rf,_rd,_rc],[3,282,-8844,15167,1131,6162,9237,_wd,13769,_wF,14997,_wg,4623]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 _v3) (_m 5002 _v0)) (_m (-4999) _v1)) (_m (-3079) _v2)) (_m 4509 _v5)) (_m (-6095) _v4)) (_m 2054 _v8)) (_m 10001 _v1)) (_m 1541 _v7)) (_m 377 _v6)) (_m 94 _v11)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 _v3) (_m 5002 _v0)) (_m (-4999) _v1)) (_m (-3079) _v2)) (_m 4509 _v5)) (_m (-6095) _v4)) (_m 2054 _v8)) (_m 10001 _v1)) (_m 1541 _v7)) (_m 377 _v6)) (_m 94 _v11)))],[1,1]⟩,⟨[_rbp,_rj,_rt,_ri,_rb,_ra,_rg,_rA,_rn,_rbi,_rQ,_rd,_rc],[16,1093,-90208,411,25129,6032,32864,30768,80032,80032,16,4372,24656]⟩,⟨[_rbp,_rt,_ri,_rb,_ra,_rn,_rm,_rJ,_ro,_rx,_rk,_rC,_rd],[3,-84,282,7362,1131,_wF,4623,1548,1,6162,3275,8845,1]⟩,⟨[_rbp,_rt,_ri,_rb,_ra,_rn,_rm,_rJ,_ro,_rx,_ru,_rf,_rd],[3,-84,282,7362,1131,18281,4623,1548,1,6162,8845,3275,1]⟩,⟨[_rbp,_rj,_rt,_ri,_ra,_rn,_rT,_re,_ro,_rx,_rB,_rC,_rd],[177,10637,-730656,6001,66729,885354,272757,23033,59,363558,91332,521855,42607]⟩,⟨[_rbp,_rt,_ri,_rb,_ra,_rn,_rm,_rJ,_re,_ro,_rx,_ru,_rd],[3,-84,282,10637,1131,_wF,4623,1548,3275,1,6162,8845,1]⟩,⟨[_rbp,_rj,_rt,_ri,_ra,_rn,_rB,_rT,_re,_ro,_rx,_rC,_rd],[177,10637,-730656,6001,66729,885354,91332,272757,23033,59,363558,521855,42607]⟩,⟨[_rbp,_rt,_ri,_rb,_ra,_rn,_rK,_rm,_ro,_rk,_rW,_rC,_rd],[3,-24,282,13524,1131,_wF,4614,4623,1,3275,6162,_wd,1]⟩,⟨[_rbp,_rt,_ri,_rb,_ra,_rn,_rK,_rm,_ro,_ru,_rW,_rf,_rd],[3,-24,282,13524,1131,18281,4614,4623,1,_wd,6162,3275,1]⟩,⟨[_rbp,_rt,_ri,_rb,_ra,_rA,_rn,_rZ,_rx,_rR,_rbj,_rd,_rq,_rc],[1,-4745,94,685,377,2513,3735,1179,_wo,1267,1769,590,1769,_wp]⟩,⟨[_rbp,_rt,_ri,_rb,_ra,_rA,_rn,_re,_ro,_rx,_rbd,_rd,_rc],[3,-5390,282,1792,1131,14615,_wF,3275,1,6162,8845,1,4623]⟩,⟨[_rbp,_rt,_ri,_rb,_ra,_rg,_rm,_rB,_rr,_rM,_rS,_rR,_rd,_rq],[36,-221784,3384,98798,13572,73944,55476,64704,63490,54837,1727,183526,18,63490]⟩,⟨[_rbp,_rt,_ri,_rb,_ra,_rA,_rp,_rr,_rM,_rS,_rR,_rd,_rq,_rc],[36,-36912,3384,98798,13572,9228,73944,63490,54837,1727,183526,18,63490,55476]⟩,⟨[_rbp,_rt,_rbU,_r0,_ri,_ra,_rg,_rU,_rm,_rE,_re,_rB,_rr,_rd,_rq],[7,-259221,35984,17022,658,2639,14378,17992,10787,21201,249,52844,31805,10604,31805]⟩,⟨[_rbp,_r0,_rb5,_ri,_rb,_ra,_rl,_rp,_rr,_rM,_rS,_rd,_rq,_rc],[4,21588,3076,376,11832,1508,1538,8216,6200,6093,21,2,6200,6164]⟩,⟨[_rbp,_rt,_r0,_ri,_rb,_ra,_rg,_rA,_rn,_rba,_rr,_rd,_rq,_rc],[5,-38203,14551,470,7533,1885,10270,14619,10459,10003,_wd,5004,_wd,7705]⟩,⟨[_rbp,_rt,_rbU,_r0,_ri,_ra,_rg,_rU,_rB,_rm,_rE,_re,_rr,_rd,_rq],[7,-259221,35984,17022,658,2639,14378,17992,52844,10787,21201,249,31805,10604,31805]⟩,⟨[_rbp,_rt,_r0,_rb5,_ri,_rb,_ra,_rg,_rl,_rK,_rm,_rbe,_rk,_rd],[3,43105,30013,30014,282,13524,1131,6162,_wd,4614,4623,1,18281,1]⟩,⟨[_rbp,_rt,_rbU,_r0,_ri,_ra,_rg,_rU,_rA,_rE,_re,_rr,_rbm,_rd,_rc],[7,-47845,35984,17022,658,2639,14378,17992,42057,21201,249,31805,31805,10604,10787]⟩,⟨[_rbp,_rt,_ri,_rb,_ra,_rg,_rn,_rm,_rE,_rB,_rr,_rR,_rd,_rq],[5,-87487,470,7533,1885,10270,10459,7705,10003,22324,_wd,14551,5004,_wd]⟩,⟨[_rbp,_rt,_rb9,_ri,_rb,_ra,_rl,_rn,_rE,_rp,_rr,_rR,_rd,_rq,_rc],[2,10260,9746,188,5937,754,4873,8082,2052,4108,_ws,6795,1027,_ws,3082]⟩,⟨[_rbp,_rt,_ri,_rb,_ra,_rg,_rA,_rn,_rba,_rr,_rR,_rd,_rq,_rc],[5,-38203,470,7533,1885,10270,14619,10459,10003,_wd,14551,5004,_wd,7705]⟩,⟨[_rbp,_rt,_ri,_rb,_ra,_rg,_rn,_rB,_rm,_rE,_rr,_rR,_rd,_rq],[5,-87487,470,7533,1885,10270,10459,22324,7705,10003,_wd,14551,5004,_wd]⟩,⟨[_rbp,_rt,_rb9,_ri,_rb,_ra,_rg,_rl,_rn,_rK,_rm,_rbe,_rR,_rd],[3,43105,30014,282,13524,1131,6162,_wd,18281,4614,4623,1,11732,1]⟩]
private theorem _H7:FQ.allOkW 0 _L7=true:=by decide +kernel
private theorem _c7 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L7 i).rs:=FQ.applyCW e 0 _L7 _H7 i
private abbrev _L8:List FQ.C:=[⟨[_rbp,_rj,_rt,_r1,_ra,_rg,_rm,_rbk,_re,_rr,_rM,_rR,_rq,_rc],[3,282,-5197,11350,1131,6162,2243,2259,2099,3497,6884,_wF,3497,2380]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 2088 _v3) (_m 498961 _v0)) (_m (-501043) _v1)) (_m (-308566) _v2)) (_m 455142 _v5)) (_m (-610751) _v4)) (_m 205711 _v8)) (_m 1000001 (_k 0))) (_m 154284 _v7)) (_m 37515 _v6)) (_m 9118 _v11)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 2088 _v3) (_m 498961 _v0)) (_m (-501043) _v1)) (_m (-308566) _v2)) (_m 455142 _v5)) (_m (-610751) _v4)) (_m 205711 _v8)) (_m 1000001 (_k 0))) (_m 154284 _v7)) (_m 37515 _v6)) (_m 9118 _v11)))],[1,1]⟩,⟨[_rby,_rt,_ri,_ra,_rh,_rP,_re,_rL,_rp,_rf,_rQ,_rd,_rc],[5,-2494805,45590,187575,1542830,3059649,794379,2494805,1028555,2505215,1375557,564844,771420]⟩,⟨[_rby,_rj,_rt,_rw,_rb,_ra,_rl,_rh,_rs,_re,_rz,_rp,_rf,_rc],[1,9118,-75032,924978,671731,_wA,462489,_wL,111504,610751,75032,_wB,38554,_wC]⟩,⟨[_rby,_ri,_rb,_ra,_rh,_rk,_ru,_ro,_rp,_rf,_rd,_rc],[1,9118,453054,_wA,_wL,607967,499657,696,_wB,_wR,696,_wC]⟩,⟨[_rby,_rw,_ri,_rb,_ra,_rl,_rh,_rk,_rX,_ro,_rp,_rd,_rc],[1,1002086,9118,453054,_wA,_wR,_wL,607967,1386,696,_wB,696,_wC]⟩,⟨[_rby,_rw,_ri,_ra,_rl,_rh,_rY,_re,_rZ,_rp,_rf,_rd,_rc],[7,2751114,63826,262605,1375557,2159962,3183063,11685,2117170,1439977,2131744,1065893,1079988]⟩,⟨[_rby,_rw,_ri,_rb,_ra,_rl,_rh,_rk,_rD,_ro,_rp,_rd,_rc],[1,1002086,9118,455133,_wA,_wR,_wL,610739,2079,2082,_wB,3,_wC]⟩,⟨[_rby,_rO,_ri,_rb,_ra,_rl,_rh,_ru,_rD,_re,_ro,_rp,_rc],[1,1002086,9118,1065893,_wA,_wR,_wL,6,2088,610751,2088,_wB,_wC]⟩,⟨[_rby,_rt,_ri,_ra,_rg,_rh,_rP,_re,_rL,_rf,_rQ,_rd,_rc],[5,-1466250,45590,187575,1028555,1542830,3059649,794379,2494805,2505215,1375557,564844,771420]⟩,⟨[_rby,_rj,_rt,_rb,_ra,_rh,_rs,_rk,_rp,_rz,_rf,_rC,_rc],[1,9118,-75032,60980,_wA,_wL,111504,610751,_wB,75032,_wR,462489,_wC]⟩,⟨[_rby,_rj,_rt,_rb,_ra,_rh,_ru,_rD,_re,_rp,_rz,_rf,_rc],[1,9118,-75032,783235,_wA,_wL,573993,111504,610751,_wB,75032,_wR,_wC]⟩,⟨[_rby,_rj,_rt,_rb,_ra,_rg,_rh,_rs,_rk,_ru,_rG,_rf,_rc],[1,9118,-19385,60980,_wA,_wB,_wL,111504,610751,462489,75032,_wR,_wC]⟩,⟨[_rby,_rj,_rt,_rw,_rb,_ra,_rg,_rl,_rh,_rs,_rk,_rX,_rG,_rc],[1,9118,-19385,1002086,60980,_wA,_wB,_wR,_wL,111504,610751,38554,75032,_wC]⟩,⟨[_rby,_rj,_rt,_ra,_rg,_rh,_rs,_rk,_rY,_re,_rG,_rf,_rc],[1,9118,-19385,_wA,_wB,_wL,573993,209242,462489,401509,75032,_wR,_wC]⟩,⟨[_rby,_rj,_rt,_rw,_rb,_ra,_rg,_rl,_rh,_rs,_rk,_rD,_rG,_rc],[1,9118,-19385,1002086,99534,_wA,_wB,_wR,_wL,72950,610751,38554,75032,_wC]⟩,⟨[_rby,_rj,_rt,_rb,_ra,_rg,_rh,_ru,_rD,_re,_rG,_rf,_rc],[1,9118,-19385,783235,_wA,_wB,_wL,573993,111504,610751,75032,_wR,_wC]⟩,⟨[_rby,_rj,_rt,_rb,_rg,_rh,_rs,_rk,_ru,_rF,_rz,_rf,_rc],[1,9118,-19381,60980,_wB,_wL,111504,610751,462489,_wA,75032,_wR,_wC]⟩,⟨[_rby,_rj,_rt,_rw,_rb,_rg,_rl,_rh,_rs,_rk,_rX,_rF,_rz,_rc],[1,9118,-19381,1002086,60980,_wB,_wR,_wL,111504,610751,38554,_wA,75032,_wC]⟩,⟨[_rby,_rj,_rt,_rg,_rh,_rs,_rk,_rY,_re,_rF,_rz,_rf,_rc],[1,9118,-19381,_wB,_wL,573993,209242,462489,401509,_wA,75032,_wR,_wC]⟩,⟨[_rby,_rj,_rt,_rw,_rb,_rg,_rl,_rh,_rs,_rk,_rD,_rF,_rz,_rc],[1,9118,-19381,1002086,99534,_wB,_wR,_wL,72950,610751,38554,_wA,75032,_wC]⟩,⟨[_rby,_rj,_rt,_rb,_rg,_rh,_ru,_rD,_re,_rF,_rz,_rf,_rc],[1,9118,-19381,783235,_wB,_wL,573993,111504,610751,_wA,75032,_wR,_wC]⟩,⟨[_rby,_rj,_rt,_rb,_ra,_rh,_rV,_re,_rL,_rp,_rf,_rd,_rc],[1,9118,-498961,523059,_wA,_wL,499657,462079,498961,_wB,_wR,37168,_wC]⟩,⟨[_rby,_rj,_rt,_rb,_ra,_rg,_rh,_rV,_re,_rL,_rf,_rd,_rc],[1,9118,-293250,523059,_wA,_wB,_wL,499657,462079,498961,_wR,37168,_wC]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 2088 _v3) (_m 498961 _v0)) (_m (-501043) _v1)) (_m (-308566) _v2)) (_m 455142 _v5)) (_m (-610751) _v4)) (_m 205711 _v8)) (_m 1000001 _v1)) (_m 154284 _v7)) (_m 37515 _v6)) (_m 9118 _v11)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 2088 _v3) (_m 498961 _v0)) (_m (-501043) _v1)) (_m (-308566) _v2)) (_m 455142 _v5)) (_m (-610751) _v4)) (_m 205711 _v8)) (_m 1000001 _v1)) (_m 154284 _v7)) (_m 37515 _v6)) (_m 9118 _v11)))],[1,1]⟩,⟨[_rbq,_rj,_rt,_ri,_rb,_ra,_rg,_rA,_rn,_rbi,_rQ,_rd,_rc],[16,111793,-8893904,34095,2441765,600240,3291376,3046320,7983328,7983376,33408,447172,2468544]⟩,⟨[_rbq,_rt,_ri,_rb,_ra,_rn,_rm,_rJ,_ro,_rx,_rk,_rC,_rd],[1,-12,9118,247343,_wA,498958,_wC,51429,696,_wB,109009,293946,696]⟩,⟨[_rbq,_rt,_ri,_rb,_ra,_rn,_rm,_rJ,_ro,_rx,_ru,_rf,_rd],[1,-12,9118,247343,_wA,607967,_wC,51429,696,_wB,293946,109009,696]⟩,⟨[_rbq,_rj,_rt,_ri,_ra,_rn,_rT,_re,_ro,_rx,_rB,_rC,_rd],[59,356352,-24274488,181610,2213385,29438522,9102756,729899,41064,12136949,3034311,17342814,1466472]⟩,⟨[_rbq,_rt,_ri,_rb,_ra,_rn,_rm,_rJ,_re,_ro,_rx,_ru,_rd],[1,-12,9118,356352,_wA,498958,_wC,51429,109009,696,_wB,293946,696]⟩,⟨[_rbq,_rj,_rt,_ri,_ra,_rn,_rB,_rT,_re,_ro,_rx,_rC,_rd],[59,356352,-24274488,181610,2213385,29438522,3034311,9102756,729899,41064,12136949,17342814,1466472]⟩,⟨[_rbq,_rt,_ri,_rb,_ra,_rn,_rK,_rm,_ro,_rk,_rW,_rC,_rd],[1,-2,9118,453054,_wA,498958,154282,_wC,696,109009,_wB,499657,696]⟩]
private theorem _H8:FQ.allOkW 0 _L8=true:=by decide +kernel
private theorem _c8 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L8 i).rs:=FQ.applyCW e 0 _L8 _H8 i
private abbrev _L9:List FQ.C:=[⟨[_rbq,_rt,_ri,_rb,_ra,_rn,_rK,_rm,_ro,_ru,_rW,_rf,_rd],[1,-2,9118,453054,_wA,607967,154282,_wC,696,499657,_wB,109009,696]⟩,⟨[_rbq,_rt,_ri,_rb,_ra,_rA,_rn,_rZ,_rx,_rR,_rbj,_rd,_rq,_rc],[5,-2352090,45590,354877,187575,1249401,1864051,584412,1028555,630739,881838,297426,881838,771420]⟩,⟨[_rbq,_rt,_ri,_rb,_ra,_rA,_rn,_re,_ro,_rx,_rbd,_rd,_rc],[1,-176472,9118,62406,_wA,485037,498958,109009,696,_wB,293946,696,_wC]⟩,⟨[_rbq,_rt,_ri,_rb,_ra,_rg,_rm,_rB,_rr,_rM,_rS,_rR,_rd,_rq],[36,-22145700,328248,9953470,1350540,7405596,5554224,6471024,6356474,5459175,171943,18306374,37584,6356474]⟩,⟨[_rbq,_rt,_ri,_rb,_ra,_rA,_rp,_rr,_rM,_rS,_rR,_rd,_rq,_rc],[36,-3667200,328248,9953470,1350540,916800,7405596,6356474,5459175,171943,18306374,37584,6356474,5554224]⟩,⟨[_rbq,_rt,_rbU,_r0,_ri,_ra,_rg,_rU,_rm,_rE,_re,_rB,_rr,_rd,_rq],[7,-25943437,3615012,1685200,63826,262605,1439977,1807506,1079988,2117170,11685,5286152,3183063,1065893,3183063]⟩,⟨[_rbq,_r0,_rb5,_ri,_rb,_ra,_rl,_rp,_rr,_rM,_rS,_rd,_rq,_rc],[4,2152886,305600,36472,1190830,150060,152800,822844,621386,606575,2127,4176,621386,617136]⟩,⟨[_rbq,_rt,_r0,_ri,_rb,_ra,_rg,_rA,_rn,_rba,_rr,_rd,_rq,_rc],[5,-3796059,1453583,45590,766299,187575,1028555,1455112,1041207,995834,1498971,503137,1498971,771420]⟩,⟨[_rbq,_rt,_r0,_rb5,(_t _v3 (_k 42)),_ri,_ra,_rg,_rl,_rm,_re,_rbe,_rr,_rd,_rq],[7,3130399,6971352,6957292,2643076,63826,262605,1439977,3478646,1079988,11685,525906,539987,1065893,539987]⟩,⟨[_rbq,_rt,_r0,_rb5,(_l (_k 42) _v3),_ri,_rb,_ra,_rg,_rl,_rE,_rr,_rk,_rq,_rc],[1,977126,689353,380790,156371,9118,455142,_wA,_wB,190395,154283,154283,610751,154283,_wC]⟩,⟨[_rbq,_rt,_rbU,(_l (_k 42) _v3),_ri,_ra,_rg,_rU,_rA,_rE,_re,_rr,_rbm,_rd,_rc],[7,-7326629,6985412,842600,63826,262605,1439977,3492706,5891364,2959770,11685,4025663,4025663,1065893,1079988]⟩,⟨[_rbq,_rt,_ri,_rb,_ra,_rg,_rn,_rm,_rE,_rB,_rr,_rR,_rd,_rq],[5,-8718851,45590,766299,187575,1028555,1041207,771420,995834,2226532,1498971,1453583,503137,1498971]⟩,⟨[_rbq,_rt,_rb9,_ri,_rb,_ra,_rl,_rn,_rE,_rp,_rr,_rR,_rd,_rq,_rc],[3,1532390,1455112,27354,896313,112545,727556,1206769,306478,617133,462849,1017661,156371,462849,462852]⟩,⟨[_rbq,_rt,_ri,_rb,_ra,_rg,_rA,_rn,_rba,_rr,_rR,_rd,_rq,_rc],[5,-3796059,45590,766299,187575,1028555,1455112,1041207,995834,1498971,1453583,503137,1498971,771420]⟩,⟨[_rbq,_rt,_ri,_rb,_ra,_rg,_rn,_rB,_rm,_rE,_rr,_rR,_rd,_rq],[5,-8718851,45590,766299,187575,1028555,1041207,2226532,771420,995834,1498971,1453583,503137,1498971]⟩,⟨[_rbq,_rt,_rb9,_ri,_rb,_ra,_rg,_rl,_rn,_rK,_rm,_rbe,_rR,_rd],[1,1436495,999314,9118,453054,_wA,_wB,499657,607967,154282,_wC,696,390648,696]⟩,⟨[_rbq,_rj,_rt,_r1,_ra,_rg,_rm,_rbk,_re,_rr,_rM,_rR,_rq,_rc],[1,9118,-171273,359260,_wA,_wB,74576,75032,56015,116995,228499,498958,116995,79708]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 18 _v3) (_m 8000 _v0)) (_m (-8010) _v1)) (_m (-4853) _v2)) (_m 7283 _v5)) (_m (-9765) _v4)) (_m 3236 _v8)) (_m 10001 (_k 0))) (_m 2428 _v7)) (_m 592 _v6)) (_m 146 _v11)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 18 _v3) (_m 8000 _v0)) (_m (-8010) _v1)) (_m (-4853) _v2)) (_m 7283 _v5)) (_m (-9765) _v4)) (_m 3236 _v8)) (_m 10001 (_k 0))) (_m 2428 _v7)) (_m 592 _v6)) (_m 146 _v11)))],[1,1]⟩,⟨[_rbz,_rt,_ri,_ra,_rh,_rP,_re,_rL,_rp,_rf,_rQ,_rd,_rc],[1,-8000,146,592,4853,9806,2541,8000,3236,8010,4406,1806,2428]⟩,⟨[_rbz,_rj,_rt,_rw,_rb,_ra,_rl,_rh,_rs,_re,_rz,_rp,_rf,_rc],[1,146,-1186,14832,10752,592,7416,4853,1770,9765,1186,3236,594,2428]⟩,⟨[_rbz,_ri,_rb,_ra,_rh,_rk,_ru,_ro,_rp,_rf,_rd,_rc],[1,146,7265,592,4853,9741,8006,6,3236,8010,6,2428]⟩,⟨[_rbz,_rw,_ri,_rb,_ra,_rl,_rh,_rk,_rX,_ro,_rp,_rd,_rc],[1,16020,146,7265,592,8010,4853,9741,4,6,3236,6,2428]⟩,⟨[_rbz,_rw,_ri,_ra,_rl,_rh,_rY,_re,_rZ,_rp,_rf,_rd,_rc],[7,44060,1022,4144,22030,33971,51018,163,33970,22652,34040,17048,16996]⟩,⟨[_rbz,_rw,_ri,_rb,_ra,_rl,_rh,_rk,_rD,_ro,_rp,_rd,_rc],[1,16020,146,7271,592,8010,4853,9749,6,10,3236,4,2428]⟩,⟨[_rbz,_rO,_ri,_rb,_ra,_rl,_rh,_ru,_rD,_re,_ro,_rp,_rc],[1,16020,146,17048,592,8010,4853,8,18,9765,18,3236,2428]⟩,⟨[_rbz,_rt,_ri,_ra,_rg,_rh,_rP,_re,_rL,_rf,_rQ,_rd,_rc],[1,-4764,146,592,3236,4853,9806,2541,8000,8010,4406,1806,2428]⟩,⟨[_rbz,_rj,_rt,_rb,_ra,_rh,_rs,_rk,_rp,_rz,_rf,_rC,_rc],[1,146,-1186,987,592,4853,1770,9765,3236,1186,8010,7416,2428]⟩,⟨[_rbz,_rj,_rt,_rb,_ra,_rh,_ru,_rD,_re,_rp,_rz,_rf,_rc],[1,146,-1186,12522,592,4853,9186,1770,9765,3236,1186,8010,2428]⟩,⟨[_rbz,_rj,_rt,_rb,_ra,_rg,_rh,_rs,_rk,_ru,_rG,_rf,_rc],[1,146,-322,987,592,3236,4853,1770,9765,7416,1186,8010,2428]⟩,⟨[_rbz,_rj,_rt,_rw,_rb,_ra,_rg,_rl,_rh,_rs,_rk,_rX,_rG,_rc],[1,146,-322,16020,987,592,3236,8010,4853,1770,9765,594,1186,2428]⟩,⟨[_rbz,_rj,_rt,_ra,_rg,_rh,_rs,_rk,_rY,_re,_rG,_rf,_rc],[1,146,-322,592,3236,4853,9186,3336,7416,6429,1186,8010,2428]⟩,⟨[_rbz,_rj,_rt,_rw,_rb,_ra,_rg,_rl,_rh,_rs,_rk,_rD,_rG,_rc],[1,146,-322,16020,1581,592,3236,8010,4853,1176,9765,594,1186,2428]⟩]
private theorem _H9:FQ.allOkW 0 _L9=true:=by decide +kernel
private theorem _c9 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L9 i).rs:=FQ.applyCW e 0 _L9 _H9 i
private abbrev _L10:List FQ.C:=[⟨[_rbz,_rj,_rt,_rb,_ra,_rg,_rh,_ru,_rD,_re,_rG,_rf,_rc],[1,146,-322,12522,592,3236,4853,9186,1770,9765,1186,8010,2428]⟩,⟨[_rbz,_rj,_rt,_rb,_rg,_rh,_rs,_rk,_ru,_rF,_rz,_rf,_rc],[1,146,-318,987,3236,4853,1770,9765,7416,592,1186,8010,2428]⟩,⟨[_rbz,_rj,_rt,_rw,_rb,_rg,_rl,_rh,_rs,_rk,_rX,_rF,_rz,_rc],[1,146,-318,16020,987,3236,8010,4853,1770,9765,594,592,1186,2428]⟩,⟨[_rbz,_rj,_rt,_rg,_rh,_rs,_rk,_rY,_re,_rF,_rz,_rf,_rc],[1,146,-318,3236,4853,9186,3336,7416,6429,592,1186,8010,2428]⟩,⟨[_rbz,_rj,_rt,_rw,_rb,_rg,_rl,_rh,_rs,_rk,_rD,_rF,_rz,_rc],[1,146,-318,16020,1581,3236,8010,4853,1176,9765,594,592,1186,2428]⟩,⟨[_rbz,_rj,_rt,_rb,_rg,_rh,_ru,_rD,_re,_rF,_rz,_rf,_rc],[1,146,-318,12522,3236,4853,9186,1770,9765,592,1186,8010,2428]⟩,⟨[_rbz,_rj,_rt,_rb,_ra,_rh,_rV,_re,_rL,_rp,_rf,_rd,_rc],[1,146,-8000,8392,592,4853,8006,7405,8000,3236,8010,590,2428]⟩,⟨[_rbz,_rj,_rt,_rb,_ra,_rg,_rh,_rV,_re,_rL,_rf,_rd,_rc],[1,146,-4764,8392,592,3236,4853,8006,7405,8000,8010,590,2428]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 18 _v3) (_m 8000 _v0)) (_m (-8010) _v1)) (_m (-4853) _v2)) (_m 7283 _v5)) (_m (-9765) _v4)) (_m 3236 _v8)) (_m 10001 _v1)) (_m 2428 _v7)) (_m 592 _v6)) (_m 146 _v11)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 18 _v3) (_m 8000 _v0)) (_m (-8010) _v1)) (_m (-4853) _v2)) (_m 7283 _v5)) (_m (-9765) _v4)) (_m 3236 _v8)) (_m 10001 _v1)) (_m 2428 _v7)) (_m 592 _v6)) (_m 146 _v11)))],[1,1]⟩,⟨[_rbA,_rj,_rt,_rb,_ra,_rg,_rA,_rn,_re,_rbi,_rQ,_rd,_rc],[1,146,-9352,6425,592,3236,3147,1991,5438,8000,18,584,2428]⟩,⟨[_rbA,_rt,_ri,_rb,_ra,_rn,_rm,_rJ,_ro,_rx,_rk,_rC,_rd],[1,-20,146,4029,592,1991,2428,811,6,3236,7750,4770,6]⟩,⟨[_rbA,_rt,_ri,_rb,_ra,_rn,_rm,_rJ,_re,_ro,_r3,_ru,_rd],[1,-20,146,15015,592,1991,2428,811,7750,6,3236,8006,6]⟩,⟨[_rbA,_rj,_rt,_ri,_ra,_rn,_rm,_rJ,_re,_ro,_rx,_rbl,_rd],[59,7009,-282610,1605,34928,117469,143252,47849,345106,354,190924,281430,28390]⟩,⟨[_rbA,_rj,_rt,_rb,_ra,_rn,_rT,_re,_ro,_rx,_rB,_rC,_rd],[1,146,-6488,3165,592,1991,2428,5414,6,3236,811,4770,590]⟩,⟨[_rbA,_rt,_ri,_rb,_ra,_rn,_rB,_rT,_ro,_rx,_rk,_rC,_rd],[1,-6488,146,4029,592,1991,811,2428,6,3236,7750,4770,6]⟩,⟨[_rbA,_rt,_ri,_rb,_ra,_rn,_rK,_rm,_ro,_rk,_rW,_rC,_rd],[1,-4,146,7265,592,1991,2425,2428,6,7750,3236,8006,6]⟩,⟨[_rbA,_rt,_ri,_rb,_ra,_rn,_rm,_rJ,_re,_ro,_rx,_ru,_rd],[1,-20,146,11779,592,1991,2428,811,7750,6,3236,4770,6]⟩,⟨[_rbA,_rj,_rt,_rb,_ra,_rn,_rB,_rT,_re,_ro,_rx,_ru,_rd],[1,146,-6488,3165,592,1991,811,2428,5414,6,3236,4770,590]⟩,⟨[_rbA,_rt,_ri,_rb,_ra,_rn,_rK,_rm,_ro,_ru,_rW,_rf,_rd],[1,-4,146,7265,592,9741,2425,2428,6,8006,3236,7750,6]⟩,⟨[_rbA,_rj,_rt,_ri,_ra,_rA,_rn,_re,_rZ,_rx,_rbj,_rd,_rq,_rc],[59,5101,-462678,3513,34928,242313,117469,150490,112218,190924,168858,77044,168858,143252]⟩,⟨[_rbA,_rt,_ri,_rb,_ra,_rA,_rn,_re,_ro,_rx,_rbd,_rd,_rc],[1,-3072,146,7009,592,7923,1991,7750,6,3236,4770,6,2428]⟩,⟨[_rbA,_rt,_ri,_rb,_ra,_rg,_rn,_rm,_rB,_rr,_rM,_rS,_rd,_rq],[3,-31244,438,12027,1776,9708,7723,7284,8761,9768,5366,875,27,9768]⟩,⟨[_rbA,_rt,_ri,_rb,_ra,_rA,_rp,_rr,_rM,_rS,_rR,_rd,_rq,_rc],[36,-70896,5256,159770,21312,17724,116496,101770,87561,2777,77230,324,101770,87408]⟩,⟨[_rbA,_rt,_rbU,_ri,_ra,_rg,_rU,_rm,_rE,_re,_rB,_rr,_rf,_rd,_rq],[7,-420002,57976,1022,4144,22652,28988,16996,33970,163,85061,51018,15051,17048,51018]⟩,⟨[_rbA,_r0,_rb5,_ri,_rb,_ra,_rl,_rn,_rp,_rr,_rM,_rd,_rq,_rc],[2,5341,2954,292,9677,1184,1477,118,6472,4853,4835,18,4853,4856]⟩,⟨[_rbA,_rj,_rt,_ri,_ra,_rg,_rA,_rn,_re,_rba,_rr,_rd,_rq,_rc],[295,19033,-3712398,24037,174640,954620,1402489,587345,92306,942938,1417062,550256,1417062,716260]⟩,⟨[_rbA,_rj,_rt,_rbU,_ri,_ra,_rg,_rU,_rB,_rm,_rE,_rr,_rk,_rd,_rq],[215,6334,-9386728,856130,25056,127280,695740,428065,2057851,522020,858452,1289613,273487,456497,1289613]⟩,⟨[_rbA,_rt,_r0,_rb5,_ri,_rb,_ra,_rg,_rl,_rK,_rm,_rbe,_rk,_rd],[1,22618,9997,16012,146,7265,592,3236,8006,2425,2428,6,9741,6]⟩,⟨[_rbA,_rt,_rbU,_ri,_ra,_rg,_rU,_rA,_rE,_re,_rr,_rbm,_rf,_rd,_rc],[7,-79758,57976,1022,4144,22652,28988,68065,33970,163,51018,51018,15051,17048,16996]⟩,⟨[_rbA,_rt,_rb9,_ri,_rb,_ra,_rg,_rl,_rn,_rm,_rE,_re,_rr,_rd,_rq],[6,101758,71822,876,37204,3552,19416,35911,47857,14568,4814,889,7275,2461,7275]⟩,⟨[_rbA,_rj,_rt,_ra,_rg,_rm,_rbk,_re,_rr,_rM,_rS,_rR,_rq,_rc],[5,730,-15410,2960,16180,5445,5930,10213,15148,9653,2869,15693,15148,6695]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 _v3) (_m 8229 _v0)) (_m (-8226) _v1)) (_m (-4957) _v2)) (_m 8959 _v5)) (_m (-9999) _v4)) (_m 3305 _v8)) (_m 10001 (_k 0))) (_m 2480 _v7)) (_m 577 _v6)) (_m 144 _v11)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 _v3) (_m 8229 _v0)) (_m (-8226) _v1)) (_m (-4957) _v2)) (_m 8959 _v5)) (_m (-9999) _v4)) (_m 3305 _v8)) (_m 10001 (_k 0))) (_m 2480 _v7)) (_m 577 _v6)) (_m 144 _v11)))],[1,1]⟩]
private theorem _H10:FQ.allOkW 0 _L10=true:=by decide +kernel
private theorem _c10 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L10 i).rs:=FQ.applyCW e 0 _L10 _H10 i
private abbrev _L11:List FQ.C:=[⟨[_rbL,_rv,_ri,_ra,_rh,_rP,_re,_rL,_rp,_rf,_rQ,_rd,_rc],[5,-41145,720,2885,24785,51873,7083,41145,16525,41130,19694,10728,12400]⟩,⟨[_rbL,_rj,_rv,_rw,_rb,_ra,_rl,_rh,_rs,_re,_rz,_rp,_rf,_rc],[1,144,-1153,15306,12765,577,7653,4957,_wn,_wa,_wt,3305,573,2480]⟩,⟨[_rbL,_rw,_ri,_rb,_ra,_rl,_rh,_rs,_rP,_rk,_rp,_rd,_rc],[2,32904,288,17909,1154,16452,9914,6,7,19994,6610,1,4960]⟩,⟨[_rbL,_rO,_ri,_rb,_ra,_rl,_rh,_rP,_re,_rZ,_rp,_rd,_rc],[1,16452,144,18944,577,8226,4957,5,9991,3,3305,2,2480]⟩,⟨[_rbL,_rj,_rv,_rb,_ra,_rh,_rV,_re,_rL,_rp,_rf,_rd,_rc],[3,432,-24687,31379,1731,14871,24688,23081,24687,9915,24678,_wn,7440]⟩,⟨[_rbL,_rw,_ri,_rb,_ra,_rl,_rh,_rV,_rk,_rp,_rC,_rd,_rc],[3,49356,432,26874,1731,24678,14871,1,_wz,9915,9,1,7440]⟩,⟨[_rbL,_rO,_ri,_rb,_ra,_rl,_rh,_ru,_rD,_re,_ro,_rp,_rc],[1,16452,144,18958,577,8226,4957,4,1,_wa,1,3305,2480]⟩,⟨[_rbL,_rv,_ri,_ra,_rg,_rh,_rP,_re,_rL,_rf,_rQ,_rd,_rc],[5,-24620,720,2885,16525,24785,51873,7083,41145,41130,19694,10728,12400]⟩,⟨[_rbL,_rj,_rv,_rb,_ra,_rg,_rh,_rV,_re,_rL,_rf,_rd,_rc],[3,432,-14772,31379,1731,9915,14871,24688,23081,24687,24678,_wn,7440]⟩,⟨[_rbL,_rj,_rv,_rb,_ra,_rh,_rs,_re,_rp,_rz,_rf,_rC,_rc],[1,144,-1153,12765,577,4957,_wn,_wa,3305,_wt,8226,7653,2480]⟩,⟨[_rv,_rL,_rz],[-2,1,1]⟩,⟨[_rbL,_rj,_rv,_rb,_ra,_rg,_rh,_rs,_rk,_ru,_rG,_rf,_rc],[1,144,-154,2766,577,3305,4957,_wn,_wa,7653,_wt,8226,2480]⟩,⟨[_rbL,_rj,_rv,_rw,_rb,_ra,_rg,_rl,_rh,_rs,_rk,_rX,_rG,_rc],[1,144,-154,16452,2766,577,3305,8226,4957,_wn,_wa,573,_wt,2480]⟩,⟨[_rbL,_rj,_rv,_ra,_rg,_rh,_rs,_rk,_rY,_re,_rG,_rf,_rc],[1,144,-154,577,3305,4957,9382,5112,7653,4887,_wt,8226,2480]⟩,⟨[_rbL,_rj,_rv,_rw,_rb,_ra,_rg,_rl,_rh,_rs,_rk,_rD,_rG,_rc],[1,144,-154,16452,3339,577,3305,8226,4957,1156,_wa,573,_wt,2480]⟩,⟨[_rbL,_rj,_rv,_rb,_ra,_rg,_rh,_ru,_rD,_re,_rG,_rf,_rc],[1,144,-154,14494,577,3305,4957,9382,_wn,_wa,_wt,8226,2480]⟩,⟨[_rbL,_rj,_rv,_rb,_rg,_rh,_rs,_rk,_ru,_rF,_rz,_rf,_rc],[1,144,-156,2766,3305,4957,_wn,_wa,7653,577,_wt,8226,2480]⟩,⟨[_rbL,_rj,_rv,_rw,_rb,_rg,_rl,_rh,_rs,_rk,_rX,_rF,_rz,_rc],[1,144,-156,16452,2766,3305,8226,4957,_wn,_wa,573,577,_wt,2480]⟩,⟨[_rbL,_rj,_rv,_rg,_rh,_rs,_rk,_rY,_re,_rF,_rz,_rf,_rc],[1,144,-156,3305,4957,9382,5112,7653,4887,577,_wt,8226,2480]⟩,⟨[_rbL,_rj,_rv,_rw,_rb,_rg,_rl,_rh,_rs,_rk,_rD,_rF,_rz,_rc],[1,144,-156,16452,3339,3305,8226,4957,1156,_wa,573,577,_wt,2480]⟩,⟨[_rbL,_rj,_rv,_rb,_rg,_rh,_ru,_rD,_re,_rF,_rz,_rf,_rc],[1,144,-156,14494,3305,4957,9382,_wn,_wa,577,_wt,8226,2480]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 _v3) (_m 8229 _v0)) (_m (-8226) _v1)) (_m (-4957) _v2)) (_m 8959 _v5)) (_m (-9999) _v4)) (_m 3305 _v8)) (_m 10001 _v1)) (_m 2480 _v7)) (_m 577 _v6)) (_m 144 _v11)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 _v3) (_m 8229 _v0)) (_m (-8226) _v1)) (_m (-4957) _v2)) (_m 8959 _v5)) (_m (-9999) _v4)) (_m 3305 _v8)) (_m 10001 _v1)) (_m 2480 _v7)) (_m 577 _v6)) (_m 144 _v11)))],[1,1]⟩,⟨[_rbM,_rj,_rv,_rb,_ra,_rg,_rA,_rn,_re,_rbi,_rQ,_rd,_rc],[1,144,-9783,8686,577,3305,3272,1775,5920,8229,1,576,2480]⟩,⟨[_rbM,_rv,_ri,_rb,_ra,_rn,_rm,_rJ,_ro,_rx,_rk,_rC,_rd],[3,-48,432,16959,1731,5325,7440,2484,1,9915,24668,14773,1]⟩,⟨[_rbM,_rv,_ri,_rb,_ra,_rn,_rm,_rJ,_ro,_rx,_ru,_rf,_rd],[3,-48,432,16959,1731,_wz,7440,2484,1,9915,14773,24668,1]⟩,⟨[_rv,_rK,_rB],[-4,1,1]⟩,⟨[_rbM,_rj,_rv,_rb,_ra,_rn,_rT,_re,_ro,_rx,_rB,_rC,_rd],[3,432,-19872,16139,1731,5325,7440,17756,1,9915,2484,14773,_wn]⟩,⟨[_rv,_rB,_rK],[-4,1,1]⟩,⟨[_rbM,_rj,_rv,_ri,_ra,_rn,_rB,_rT,_ro,_rx,_rk,_rC,_rd],[129,16959,-854496,1617,74433,228975,106812,319920,43,426345,789380,635239,67879]⟩,⟨[_rbM,_rv,_ri,_rb,_ra,_rn,_rK,_rm,_ro,_rk,_rW,_rC,_rd],[3,-6,432,26874,1731,5325,7431,7440,1,24668,9915,24688,1]⟩,⟨[_rbM,_rv,_ri,_rb,_ra,_rn,_rm,_rJ,_re,_ro,_rx,_ru,_rd],[3,-48,432,41627,1731,5325,7440,2484,24668,1,9915,14773,1]⟩,⟨[_rbM,_rj,_rv,_rb,_ra,_rn,_rB,_rT,_re,_ro,_rx,_ru,_rd],[3,432,-19872,16139,1731,5325,2484,7440,17756,1,9915,14773,_wn]⟩]
private theorem _H11:FQ.allOkW 0 _L11=true:=by decide +kernel
private theorem _c11 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L11 i).rs:=FQ.applyCW e 0 _L11 _H11 i
private abbrev _L12:List FQ.C:=[⟨[_rbM,_rv,_ri,_rb,_ra,_rn,_rK,_rm,_ro,_ru,_rW,_rf,_rd],[3,-6,432,26874,1731,_wz,7431,7440,1,24688,9915,24668,1]⟩,⟨[_rbM,_rj,_rv,_ri,_ra,_rA,_rn,_re,_rZ,_rx,_rbj,_rd,_rq,_rc],[295,34908,-2408675,7572,170215,1255874,523625,705016,580973,974975,871607,430266,871607,731600]⟩,⟨[_rbM,_rj,_rv,_rb,_ra,_rA,_rn,_re,_ro,_rx,_rbd,_rd,_rc],[3,432,-9722,1366,1731,24590,5325,17756,1,9915,14773,_wn,7440]⟩,⟨[_rbM,_rv,_ri,_rb,_ra,_rg,_rn,_rm,_rB,_rr,_rM,_rS,_rd,_rq],[30,-325570,4320,169944,17310,99150,69746,74400,90290,98796,57541,8248,15,98796]⟩,⟨[_rbM,_rv,_ri,_rb,_ra,_rA,_rp,_rr,_rM,_rS,_rR,_rd,_rq,_rc],[36,-76272,5184,217882,20772,19068,118980,104606,89973,2923,69746,18,104606,89280]⟩,⟨[_rbM,_rv,_rcg,_ri,_r1,_ra,_rg,_rU,_rA,_rE,_rr,_rf,_rd,_rq,_rc],[3,-56018,40204,432,5839,1731,9915,20102,38877,17915,26874,14777,8959,26874,7440]⟩,⟨[_rbM,_rj,_rv,_ri,_ra,_rg,_rn,_rm,_rE,_re,_rB,_rr,_rd,_rq],[295,28298,-8703562,14182,170215,974975,523625,731600,970963,30796,2182469,1456592,598821,1456592]⟩,⟨[_rbM,_rcc,_ri,_rb,_ra,_rl,_rn,_rp,_rr,_rM,_rR,_rd,_rq,_rc],[2,3178,288,12959,1154,1589,170,6610,4957,4956,4969,1,4957,4960]⟩,⟨[_rbM,_rj,_rv,_ri,_ra,_rg,_rA,_rn,_re,_rba,_rr,_rd,_rq,_rc],[295,28298,-3857538,14182,170215,974975,1450869,523625,30796,970963,1456592,598821,1456592,731600]⟩,⟨[_rbM,_rj,_rv,_ri,_ra,_rg,_rn,_rB,_rm,_rE,_re,_rr,_rd,_rq],[295,28298,-8703562,14182,170215,974975,523625,2182469,731600,970963,30796,1456592,598821,1456592]⟩,⟨[_rbM,_rv,_rcc,_ri,_rb,_ra,_rg,_rl,_rn,_rK,_rm,_rbe,_rR,_rd],[3,69394,49376,432,26874,1731,9915,24688,_wz,7431,7440,1,20,1]⟩,⟨[_rbM,_rj,_rv,_ra,_rg,_rm,_rbk,_re,_rr,_rM,_rS,_rR,_rq,_rc],[30,4320,-91240,17310,99150,30230,34590,406,83386,74891,12073,77396,83386,44170]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 0 _v3) (_m 82344 _v0)) (_m (-82344) _v1)) (_m (-48957) _v2)) (_m 97943 _v5)) (_m (-100000) _v4)) (_m 32638 _v8)) (_m 0 (_k 0))) (_m 24479 _v7)) (_m 5692 _v6)) (_m 1423 _v11)) (_k 0)),_rcp],[1,1]⟩,⟨[_r4,_rv,_ri,_ra,_rh,_rP,_re,_rL,_rp,_rf,_rQ,_rd,_rc],[5,-411720,7115,28460,244785,527319,37604,411720,163190,411720,180522,115599,122395]⟩,⟨[_r4,_rj,_rv,_rb,_ra,_rh,_rs,_rP,_re,_rz,_rp,_rf,_rc],[1,1423,-11384,60102,_we,48957,93728,76652,_wJ,11384,_wx,_ww,_wy]⟩,⟨[_r4,_rw,_ri,_rb,_ra,_rl,_rh,_rk,_rp,_rc],[1,164688,1423,97943,_we,_ww,48957,_wJ,_wx,_wy]⟩,⟨[_r4,_rO,_ri,_rb,_ra,_rl,_rh,_re,_rp,_rc],[1,164688,1423,197943,_we,_ww,48957,_wJ,_wx,_wy]⟩,⟨[_r4,_rj,_rv,_rb,_ra,_rh,_rV,_re,_rL,_rp,_rf,_rd,_rc],[1,1423,-82344,113986,_we,48957,_ww,77232,_ww,_wx,_ww,_we,_wy]⟩,⟨[_r4,_rj,_rv,_rb,_ra,_rh,_rs,_re,_rz,_rp,_rf,_rC,_rc],[1,1423,-11384,136754,_we,48957,17076,_wJ,11384,_wx,_ww,76652,_wy]⟩,⟨[_r4,_rv,_ri,_ra,_rg,_rh,_rP,_re,_rL,_rf,_rQ,_rd,_rc],[5,-248530,7115,28460,163190,244785,527319,37604,411720,411720,180522,115599,122395]⟩,⟨[_r4,_rj,_rv,_rb,_ra,_rg,_rh,_rV,_re,_rL,_rf,_rd,_rc],[1,1423,-49706,113986,_we,_wx,48957,_ww,77232,_ww,_ww,_we,_wy]⟩,⟨[_r4,_rj,_rv,_rb,_ra,_rh,_rs,_re,_rp,_rz,_rf,_rC,_rc],[1,1423,-11384,136754,_we,48957,17076,_wJ,_wx,11384,_ww,76652,_wy]⟩,⟨[_r4,_rj,_rv,_rb,_ra,_rg,_rh,_rs,_rk,_ru,_rG,_rf,_rc],[1,1423,-1514,36754,_we,_wx,48957,17076,_wJ,76652,11384,_ww,_wy]⟩,⟨[_r4,_rj,_rv,_rb,_ra,_rg,_rh,_ru,_rD,_re,_rG,_rf,_rc],[1,1423,-1514,153830,_we,_wx,48957,93728,17076,_wJ,11384,_ww,_wy]⟩,⟨[_r4,_rj,_rv,_rw,_rb,_ra,_rg,_rl,_rh,_rs,_rk,_rX,_rG,_rc],[1,1423,-1514,164688,36754,_we,_wx,_ww,48957,17076,_wJ,_we,11384,_wy]⟩,⟨[_r4,_rj,_rv,_ra,_rg,_rh,_rs,_rk,_rY,_re,_rG,_rf,_rc],[1,1423,-1514,_we,_wx,48957,93728,60102,76652,39898,11384,_ww,_wy]⟩,⟨[_r4,_rj,_rv,_rw,_rb,_ra,_rg,_rl,_rh,_rs,_rk,_rD,_rG,_rc],[1,1423,-1514,164688,42446,_we,_wx,_ww,48957,11384,_wJ,_we,11384,_wy]⟩,⟨[_r4,_rj,_rv,_rb,_rg,_rh,_rs,_rk,_ru,_rF,_rz,_rf,_rc],[1,1423,-1514,36754,_wx,48957,17076,_wJ,76652,_we,11384,_ww,_wy]⟩,⟨[_r4,_rj,_rv,_rb,_rg,_rh,_ru,_rD,_re,_rF,_rz,_rf,_rc],[1,1423,-1514,153830,_wx,48957,93728,17076,_wJ,_we,11384,_ww,_wy]⟩,⟨[_r4,_rj,_rv,_rw,_rb,_rg,_rl,_rh,_rs,_rk,_rX,_rF,_rz,_rc],[1,1423,-1514,164688,36754,_wx,_ww,48957,17076,_wJ,_we,_we,11384,_wy]⟩,⟨[_r4,_rj,_rv,_rg,_rh,_rs,_rk,_rY,_re,_rF,_rz,_rf,_rc],[1,1423,-1514,_wx,48957,93728,60102,76652,39898,_we,11384,_ww,_wy]⟩,⟨[_r4,_rj,_rv,_rw,_rb,_rg,_rl,_rh,_rs,_rk,_rD,_rF,_rz,_rc],[1,1423,-1514,164688,42446,_wx,_ww,48957,11384,_wJ,_we,_we,11384,_wy]⟩]
private theorem _H12:FQ.allOkW 0 _L12=true:=by decide +kernel
private theorem _c12 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L12 i).rs:=FQ.applyCW e 0 _L12 _H12 i
private abbrev _L13:List FQ.C:=[⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 0 _v3) (_m 82344 _v0)) (_m (-82344) _v1)) (_m (-48957) _v2)) (_m 97943 _v5)) (_m (-100000) _v4)) (_m 32638 _v8)) (_m 0 _v1)) (_m 24479 _v7)) (_m 5692 _v6)) (_m 1423 _v11)) (_k 0)),_rcp],[1,1]⟩,⟨[_r4,_rj,_rv,_rb,_ra,_rg,_rA,_re,_rbi,_rf,_rd,_rc],[1,1423,-100910,113986,_we,_wx,33387,77232,_ww,_ww,_we,_wy]⟩,⟨[_r4,_rv,_rw,_ri,_rb,_ra,_rl,_rm,_rJ,_r3,_rk],[1,-4,164688,1423,97943,_we,_ww,_wy,8160,_wx,_wJ]⟩,⟨[_r4,_rv,_ri,_rb,_ra,_rm,_rJ,_rx,_rbl,_rk,_rf],[1,-49710,1423,15599,_we,_wy,8160,_wx,49706,_wJ,_ww]⟩,⟨[_r4,_rv,_rO,_ri,_rb,_ra,_rl,_rm,_rJ,_re,_r3],[1,-4,164688,1423,197943,_we,_ww,_wy,8160,_wJ,_wx]⟩,⟨[_r4,_rj,_rv,_rb,_ra,_rm,_rJ,_re,_rx,_rbl,_rf,_rd],[1,1423,-49710,31642,_we,_wy,8160,77232,_wx,49706,_ww,_we]⟩,⟨[_r4,_rj,_rv,_rb,_ra,_rn,_rT,_rx,_rB,_rf,_rC,_rd],[1,1423,-65280,4116,_we,77232,_wy,_wx,8160,159576,49706,_we]⟩,⟨[_r4,_rj,_rv,_rb,_ra,_rB,_rT,_rx,_rk,_rf,_rC,_rd],[1,1423,-65280,4116,_we,8160,_wy,_wx,77232,_ww,49706,_we]⟩,⟨[_r4,_rw,_ri,_rb,_ra,_rl,_rK,_rm,_rk,_rW],[1,164688,1423,97943,_we,_ww,24478,_wy,_wJ,_wx]⟩,⟨[_r4,_rv,_rO,_ri,_rb,_ra,_rl,_rn,_rm,_rJ,_r3,_rf],[1,-4,164688,1423,97943,_we,_ww,_wJ,_wy,8160,_wx,_wJ]⟩,⟨[_r4,_rj,_rv,_rb,_ra,_rB,_rT,_re,_rx,_ru,_rf,_rd],[1,1423,-65280,81348,_we,8160,_wy,77232,_wx,49706,_ww,_we]⟩,⟨[_r4,_rO,_ri,_rb,_ra,_rl,_rn,_rK,_rm,_rW,_rf],[1,164688,1423,97943,_we,_ww,_wJ,24478,_wy,_wx,_wJ]⟩,⟨[_r4,_rj,_rv,_ra,_rA,_rn,_re,_rZ,_rx,_rbj,_rf,_rd,_rq,_rc],[5,7115,-419210,28460,216641,58798,128538,99412,163190,149118,470518,78166,149118,122395]⟩,⟨[_r4,_rj,_rv,_ra,_rA,_rn,_re,_rx,_rbd,_rf,_rd,_rc],[1,1423,-34136,_we,83093,31642,45590,_wx,49706,113986,_we,_wy]⟩,⟨[_r4,_rv,_ri,_rb,_ra,_rg,_rm,_rB,_rr,_rM,_rS,_rf,_rq],[1,-112790,1423,68863,_we,_wx,_wy,30418,29080,25000,816,80712,29080]⟩,⟨[_r4,_rv,_ri,_rb,_ra,_rA,_rp,_rr,_rM,_rS,_rf,_rq,_rc],[1,-23756,1423,68863,_we,5939,_wx,29080,25000,816,80712,29080,_wy]⟩,⟨[_r4,_rj,_rv,_ri,_ra,_rg,_rm,_rE,_rB,_rr,_rk,_rf,_rd,_rq],[215,242683,-64378826,63262,1223780,7017170,5262985,7081584,15981982,10622376,3453904,17703960,4511524,10622376]⟩,⟨[_r4,_rj,_rv,_ri,_ra,_rg,_rA,_rba,_rr,_rk,_rf,_rd,_rq,_rc],[215,242683,-28777234,63262,1223780,7017170,10718997,7081584,10622376,3453904,17703960,4511524,10622376,5262985]⟩,⟨[_r4,_rv,_rcg,_ri,_r1,_ra,_rg,_rU,_rA,_rE,_rr,_rf,_rd,_rq,_rc],[3,-685804,485366,4269,91772,17076,97914,242683,440787,195886,293829,489715,97943,293829,73437]⟩,⟨[_r4,_rv,_rcc,_ri,_rb,_ra,_rg,_rl,_rm,_rE,_rr,_rk,_rf,_rd,_rq],[3,514052,371674,4269,257112,17076,97914,185837,73437,24478,36717,251044,61195,12239,36717]⟩,⟨[_r4,_rv,_ri,_rb,_ra,_rg,_rA,_rE,_re,_rr,_rbm,_rf,_rd,_rc],[5,-10486,7115,413307,28460,163190,249279,164688,170624,247032,247032,411720,_ww,122395]⟩,⟨[_r4,_rj,_rv,_rb,_ra,_rg,_rm,_rbk,_rr,_rM,_rS,_rf,_rq,_rc],[9,12807,-295734,80450,51228,293742,83157,102456,250336,225000,35804,669488,250336,137154]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 _v3) (_m 8215 _v0)) (_m (-8212) _v1)) (_m (-4949) _v2)) (_m 7502 _v5)) (_m (-9999) _v4)) (_m 3300 _v8)) (_m 10001 (_k 0))) (_m 2476 _v7)) (_m 563 _v6)) (_m 141 _v11)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 _v3) (_m 8215 _v0)) (_m (-8212) _v1)) (_m (-4949) _v2)) (_m 7502 _v5)) (_m (-9999) _v4)) (_m 3300 _v8)) (_m 10001 (_k 0))) (_m 2476 _v7)) (_m 563 _v6)) (_m 141 _v11)))],[1,1]⟩,⟨[_rbX,_rH,_ri,_ra,_rh,_rP,_re,_rL,_rp,_rf,_rQ,_rd,_rc],[1,-8215,141,563,_wi,10072,2571,8215,_wf,_wq,4502,1857,_wh]⟩,⟨[_rbX,_rj,_rH,_rb,_ra,_rh,_rs,_re,_rz,_rp,_rf,_rC,_rc],[1,141,-1129,11437,563,_wi,1693,_wa,_wg,_wf,_wq,7651,_wh]⟩,⟨[_rbX,_rw,_ri,_rb,_ra,_rl,_rh,_rs,_rP,_rk,_rp,_rd,_rc],[2,32848,282,14995,1126,16424,9898,6,7,19994,6600,1,4952]⟩,⟨[_rbX,_rO,_ri,_rb,_ra,_rl,_rh,_rP,_re,_rZ,_rp,_rd,_rc],[1,16424,141,17487,563,_wq,_wi,5,9991,3,_wf,2,_wh]⟩,⟨[_rbX,_rj,_rH,_rb,_ra,_rh,_rV,_re,_rL,_rp,_rf,_rd,_rc],[3,423,-24645,27539,1689,14847,24646,23225,24645,_wj,24636,1693,7428]⟩,⟨[_rbX,_rw,_ri,_rb,_ra,_rl,_rh,_rV,_rk,_rp,_rC,_rd,_rc],[3,49272,423,22503,1689,24636,14847,1,_wz,_wj,9,1,7428]⟩,⟨[_rbX,_rO,_ri,_rb,_ra,_rl,_rh,_ru,_rD,_re,_ro,_rp,_rc],[1,16424,141,17501,563,_wq,_wi,4,1,_wa,1,_wf,_wh]⟩,⟨[_rbX,_rH,_ri,_ra,_rg,_rh,_rP,_re,_rL,_rf,_rQ,_rd,_rc],[1,-4915,141,563,_wf,_wi,10072,2571,8215,_wq,4502,1857,_wh]⟩,⟨[_rbX,_rj,_rH,_rb,_ra,_rg,_rh,_rV,_re,_rL,_rf,_rd,_rc],[3,423,-14745,27539,1689,_wj,14847,24646,23225,24645,24636,1693,7428]⟩]
private theorem _H13:FQ.allOkW 0 _L13=true:=by decide +kernel
private theorem _c13 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L13 i).rs:=FQ.applyCW e 0 _L13 _H13 i
private abbrev _L14:List FQ.C:=[⟨[_rbX,_rj,_rH,_rb,_ra,_rh,_rs,_re,_rp,_rz,_rf,_rC,_rc],[1,141,-1129,11437,563,_wi,1693,_wa,_wf,_wg,_wq,7651,_wh]⟩,⟨[_rH,_rL,_rz],[-2,1,1]⟩,⟨[_rbX,_rj,_rH,_rw,_rb,_ra,_rg,_rl,_rh,_rs,_rk,_rG,_rf,_rc],[1,141,-87,15302,1438,563,_wf,7651,_wi,1693,_wa,_wg,561,_wh]⟩,⟨[_rbX,_rj,_rH,_rb,_ra,_rg,_rh,_ru,_rD,_re,_rG,_rf,_rc],[1,141,-87,13130,563,_wf,_wi,9344,1693,_wa,_wg,_wq,_wh]⟩,⟨[_rbX,_rj,_rH,_rb,_rg,_rh,_rs,_rk,_ru,_rF,_rz,_rf,_rc],[1,141,-81,1438,_wf,_wi,1693,_wa,7651,563,_wg,_wq,_wh]⟩,⟨[_rbX,_rj,_rH,_rw,_rb,_rg,_rl,_rh,_rs,_rk,_rX,_rF,_rz,_rc],[1,141,-81,16424,1438,_wf,_wq,_wi,1693,_wa,561,563,_wg,_wh]⟩,⟨[_rbX,_rj,_rH,_rg,_rh,_rs,_rk,_rY,_re,_rF,_rz,_rf,_rc],[1,141,-81,_wf,_wi,9344,3786,7651,6213,563,_wg,_wq,_wh]⟩,⟨[_rbX,_rj,_rH,_rw,_rb,_rg,_rl,_rh,_rs,_rk,_rD,_rF,_rz,_rc],[1,141,-81,16424,1999,_wf,_wq,_wi,1132,_wa,561,563,_wg,_wh]⟩,⟨[_rbX,_rj,_rH,_rb,_rg,_rh,_ru,_rD,_re,_rF,_rz,_rf,_rc],[1,141,-81,13130,_wf,_wi,9344,1693,_wa,563,_wg,_wq,_wh]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 _v3) (_m 8215 _v0)) (_m (-8212) _v1)) (_m (-4949) _v2)) (_m 7502 _v5)) (_m (-9999) _v4)) (_m 3300 _v8)) (_m 10001 _v1)) (_m 2476 _v7)) (_m 563 _v6)) (_m 141 _v11)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 _v3) (_m 8215 _v0)) (_m (-8212) _v1)) (_m (-4949) _v2)) (_m 7502 _v5)) (_m (-9999) _v4)) (_m 3300 _v8)) (_m 10001 _v1)) (_m 2476 _v7)) (_m 563 _v6)) (_m 141 _v11)))],[1,1]⟩,⟨[_rbv,_rj,_rH,_rb,_ra,_rg,_rA,_rn,_re,_rbi,_rQ,_rd,_rc],[1,141,-9764,7392,563,_wf,3266,1789,5954,8215,1,564,_wh]⟩,⟨[_rbv,_rH,_ri,_rb,_ra,_rn,_rm,_rJ,_ro,_rx,_rk,_rC,_rd],[3,-60,423,12603,1689,5367,7428,2481,1,_wj,24626,14746,1]⟩,⟨[_rbv,_rH,_ri,_rb,_ra,_rn,_rm,_rJ,_re,_ro,_r3,_ru,_rd],[3,-60,423,47129,1689,5367,7428,2481,24626,1,_wj,24646,1]⟩,⟨[_rbv,_rj,_rH,_ri,_ra,_rn,_rm,_rJ,_re,_ro,_rx,_rbl,_rd],[177,22483,-873554,2474,99651,316653,438252,146379,1093206,59,584100,870014,89991]⟩,⟨[_rH,_rK,_rB],[-4,1,1]⟩,⟨[_rbv,_rj,_rH,_rb,_ra,_rn,_rT,_re,_ro,_rx,_rB,_rC,_rd],[3,423,-19848,12272,1689,5367,7428,17858,1,_wj,2481,14746,1693]⟩,⟨[_rH,_rB,_rK],[-4,1,1]⟩,⟨[_rbv,_rj,_rH,_ri,_ra,_rn,_rB,_rT,_ro,_rx,_rk,_rC,_rd],[129,12603,-853464,5586,72627,230781,106683,319404,43,425700,857270,634078,50455]⟩,⟨[_rbv,_rH,_ri,_rb,_ra,_rn,_rK,_rm,_ro,_rk,_rW,_rC,_rd],[3,-12,423,22503,1689,5367,7419,7428,1,24626,_wj,24646,1]⟩,⟨[_rbv,_rH,_ri,_rb,_ra,_rn,_rm,_rJ,_re,_ro,_rx,_ru,_rd],[3,-60,423,37229,1689,5367,7428,2481,24626,1,_wj,14746,1]⟩,⟨[_rbv,_rj,_rH,_rb,_ra,_rn,_rB,_rT,_re,_ro,_rx,_ru,_rd],[3,423,-19848,12272,1689,5367,2481,7428,17858,1,_wj,14746,1693]⟩,⟨[_rbv,_rH,_ri,_rb,_ra,_rn,_rK,_rm,_ro,_ru,_rW,_rf,_rd],[3,-12,423,22503,1689,_wz,7419,7428,1,24646,_wj,24626,1]⟩,⟨[_rbv,_rj,_rH,_ri,_ra,_rA,_rn,_re,_rZ,_rx,_rbj,_rd,_rq,_rc],[295,27641,-2404250,13954,166085,1253573,527755,819282,579911,973500,870014,400667,870014,730420]⟩,⟨[_rbv,_rj,_rH,_ri,_ra,_rA,_rn,_re,_ro,_rx,_rbd,_rd,_rc],[177,22483,-572536,2474,99651,1448155,316653,1093206,59,584100,870014,89991,438252]⟩,⟨[_rbv,_rH,_ri,_rb,_ra,_rg,_rn,_rm,_rB,_rr,_rM,_rS,_rd,_rq],[30,-324920,4230,126402,16890,99000,70138,74280,90130,98628,57443,8234,15,98628]⟩,⟨[_rbv,_rH,_ri,_rb,_ra,_rA,_rn,_rp,_rr,_rM,_rS,_rd,_rq,_rc],[30,-63400,4230,126402,16890,15850,70138,99000,98628,57443,8234,15,98628,74280]⟩,⟨[_rH,_rcm,_rb8,_r1,_rU,_rA,_rE,_rr,_rf,_rd,_rq],[-14,10,3,4,5,6,2,3,5,1,3]⟩,⟨[_rH,_rcm,_rbE,_r1,_rU,_rA,_rE,_re,_rr,_rd,_rq],[-14,10,5,7,5,6,2,3,3,1,3]⟩,⟨[_rbv,_rj,_rH,_rcm,_ri,_ra,_rg,_rU,_rm,_rE,_rB,_rr,_rf,_rd,_rq],[124,11,-7685274,1061434,17473,69812,409200,530717,307024,619726,1552650,929651,308881,309969,929651]⟩,⟨[_rbv,_rH,_r8,_r0,_ri,_ra,_rA,_rp,_rr,_rM,_rS,_rd,_rq,_rc],[36,-76080,165710,70138,5076,20268,19020,118800,104326,89973,2867,18,104326,89136]⟩,⟨[_rbv,_rj,_rH,_ri,_ra,_rg,_rA,_rn,_re,_rba,_rr,_rd,_rq,_rc],[295,21041,-3850281,20554,166085,973500,1448273,527755,146082,969311,1454114,568967,1454114,730420]⟩,⟨[_rH,(_t _v12 (_k 89)),_r1,_rU,_rA,_rE,_re,_rr,_rf,_rd,_rq],[-14,10,7,5,6,2,3,3,5,1,3]⟩]
private theorem _H14:FQ.allOkW 0 _L14=true:=by decide +kernel
private theorem _c14 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L14 i).rs:=FQ.applyCW e 0 _L14 _H14 i
private abbrev _L15:List FQ.C:=[⟨[_rbv,_rH,_r8,_r0,_rch,_ri,_ra,_rg,_rl,_rm,_rE,_re,_rr,_rd,_rq],[2,34648,29227,15887,24618,282,1126,6600,12309,4952,1648,16698,2473,825,2473]⟩,⟨[_rbv,_rj,_rH,_ri,_ra,_rg,_rn,_rm,_rE,_re,_rB,_rr,_rd,_rq],[295,21041,-8687809,20554,166085,973500,527755,730420,969311,146082,2178693,1454114,568967,1454114]⟩,⟨[_rbv,(_l (_k 90) _v12),_ri,_rb,_ra,_rl,_rn,_rp,_rr,_rM,_rS,_rd,_rq,_rc],[20,31700,2820,90608,11260,15850,61552,66000,59412,34597,4961,10,59412,49520]⟩,⟨[_rbv,_rj,_rH,_ri,_ra,_rg,_rn,_rB,_rm,_rE,_re,_rr,_rd,_rq],[295,21041,-8687809,20554,166085,973500,527755,2178693,730420,969311,146082,1454114,568967,1454114]⟩,⟨[_rbv,_rH,(_l (_k 90) _v12),_ri,_rb,_ra,_rg,_rl,_rn,_rK,_rm,_rbe,_rR,_rd],[3,69283,49292,423,22503,1689,_wj,24646,_wz,7419,7428,1,20,1]⟩,⟨[_rbv,_rj,_rH,_ra,_rg,_rm,_rbk,_re,_rr,_rM,_rS,_rR,_rq,_rc],[2,282,-5906,1126,6600,1954,2258,3202,6078,4199,1053,5684,6078,2998]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 _v3) (_m 8158 _v0)) (_m (-8155) _v1)) (_m (-4904) _v2)) (_m 10002 _v5)) (_m (-9900) _v4)) (_m 3270 _v8)) (_m 10001 (_k 0))) (_m 2453 _v7)) (_m 552 _v6)) (_m 138 _v11)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 _v3) (_m 8158 _v0)) (_m (-8155) _v1)) (_m (-4904) _v2)) (_m 10002 _v5)) (_m (-9900) _v4)) (_m 3270 _v8)) (_m 10001 (_k 0))) (_m 2453 _v7)) (_m 552 _v6)) (_m 138 _v11)))],[1,1]⟩,⟨[_rb2,_rI,_ri,_ra,_rh,_rP,_re,_rL,_rp,_rf,_rQ,_rd,_rc],[5,-40790,690,2760,24520,52533,2528,40790,16350,40775,17309,11743,12265]⟩,⟨[_rb2,_rj,_rI,_rb,_ra,_rh,_rs,_re,_rz,_rp,_rf,_rC,_rc],[1,138,-1105,13967,552,4904,1657,_wj,1105,3270,8155,7606,2453]⟩,⟨[_rb2,_rw,_ri,_rb,_ra,_rl,_rh,_rs,_rP,_rk,_rp,_rd,_rc],[2,32620,276,19995,1104,16310,9808,6,7,19796,6540,1,4906]⟩,⟨[_rb2,_rO,_ri,_rb,_ra,_rl,_rh,_rP,_re,_rZ,_rp,_rd,_rc],[1,16310,138,19888,552,8155,4904,5,9892,3,3270,2,2453]⟩,⟨[_rb2,_rj,_rI,_rb,_ra,_rh,_rV,_re,_rL,_rp,_rf,_rd,_rc],[3,414,-24474,35273,1656,14712,24475,23072,24474,9810,24465,1657,7359]⟩,⟨[_rb2,_rw,_ri,_rb,_ra,_rl,_rh,_rV,_rk,_rp,_rC,_rd,_rc],[3,48930,414,30003,1656,24465,14712,1,29696,9810,9,1,7359]⟩,⟨[_rb2,_rO,_ri,_rb,_ra,_rl,_rh,_ru,_rD,_re,_ro,_rp,_rc],[1,16310,138,19902,552,8155,4904,4,1,_wj,1,3270,2453]⟩,⟨[_rb2,_rI,_ri,_ra,_rg,_rh,_rP,_re,_rL,_rf,_rQ,_rd,_rc],[5,-24440,690,2760,16350,24520,52533,2528,40790,40775,17309,11743,12265]⟩,⟨[_rb2,_rj,_rI,_rb,_ra,_rg,_rh,_rV,_re,_rL,_rf,_rd,_rc],[3,414,-14664,35273,1656,9810,14712,24475,23072,24474,24465,1657,7359]⟩,⟨[_rb2,_rj,_rI,_rb,_ra,_rh,_rs,_re,_rp,_rz,_rf,_rC,_rc],[1,138,-1105,13967,552,4904,1657,_wj,3270,1105,8155,7606,2453]⟩,⟨[_rI,_rL,_rz],[-2,1,1]⟩,⟨[_rb2,_rj,_rI,_rw,_rb,_ra,_rg,_rl,_rh,_rs,_rk,_rG,_rf,_rc],[1,138,-45,15212,4067,552,3270,7606,4904,1657,_wj,1105,549,2453]⟩,⟨[_rb2,_rj,_rI,_rb,_ra,_rg,_rh,_ru,_rD,_re,_rG,_rf,_rc],[1,138,-45,15624,552,3270,4904,9263,1657,_wj,1105,8155,2453]⟩,⟨[_rb2,_rj,_rI,_rw,_rb,_rg,_rl,_rh,_rs,_rk,_rF,_rz,_rf,_rc],[1,138,-43,15212,4067,3270,7606,4904,1657,_wj,552,1105,549,2453]⟩,⟨[_rb2,_rj,_rI,_rb,_rg,_rh,_ru,_rD,_re,_rF,_rz,_rf,_rc],[1,138,-43,15624,3270,4904,9263,1657,_wj,552,1105,8155,2453]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 _v3) (_m 8158 _v0)) (_m (-8155) _v1)) (_m (-4904) _v2)) (_m 10002 _v5)) (_m (-9900) _v4)) (_m 3270 _v8)) (_m 10001 _v1)) (_m 2453 _v7)) (_m 552 _v6)) (_m 138 _v11)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 _v3) (_m 8158 _v0)) (_m (-8155) _v1)) (_m (-4904) _v2)) (_m 10002 _v5)) (_m (-9900) _v4)) (_m 3270 _v8)) (_m 10001 _v1)) (_m 2453 _v7)) (_m 552 _v6)) (_m 138 _v11)))],[1,1]⟩,⟨[_rbr,_rj,_rI,_rb,_ra,_rg,_rA,_rn,_re,_rbi,_rQ,_rd,_rc],[1,138,-9746,9913,552,3270,3254,1846,5846,8158,1,552,2453]⟩,⟨[_rbr,_rI,_ri,_rb,_ra,_rn,_rm,_rJ,_ro,_rx,_rk,_rC,_rd],[3,-48,414,20193,1656,5538,7359,2457,1,9810,24158,14665,1]⟩,⟨[_rbr,_rI,_ri,_rb,_ra,_rn,_rm,_rJ,_ro,_rx,_ru,_rf,_rd],[3,-48,414,20193,1656,29696,7359,2457,1,9810,14665,24158,1]⟩,⟨[_rI,_rK,_rB],[-4,1,1]⟩,⟨[_rbr,_rj,_rI,_rb,_ra,_rn,_rT,_re,_ro,_rx,_rB,_rC,_rd],[3,414,-19656,19925,1656,5538,7359,17534,1,9810,2457,14665,1657]⟩,⟨[_rI,_rB,_rK],[-4,1,1]⟩,⟨[_rbr,_rj,_rI,_rb,_ra,_rn,_rB,_rT,_ro,_rx,_rk,_rC,_rd],[3,414,-19656,2391,1656,5538,2457,7359,1,9810,17534,14665,1657]⟩,⟨[_rbr,_rI,_ri,_rb,_ra,_rn,_rK,_rm,_ro,_rk,_rW,_rC,_rd],[3,-12,414,30003,1656,5538,7353,7359,1,24158,9810,24475,1]⟩,⟨[_rbr,_rI,_ri,_rb,_ra,_rn,_rm,_rJ,_re,_ro,_rx,_ru,_rd],[3,-48,414,44351,1656,5538,7359,2457,24158,1,9810,14665,1]⟩]
private theorem _H15:FQ.allOkW 0 _L15=true:=by decide +kernel
private theorem _c15 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L15 i).rs:=FQ.applyCW e 0 _L15 _H15 i
private abbrev _L16:List FQ.C:=[⟨[_rbr,_rj,_rI,_rb,_ra,_rn,_rB,_rT,_re,_ro,_rx,_ru,_rd],[3,414,-19656,19925,1656,5538,2457,7359,17534,1,9810,14665,1657]⟩,⟨[_rbr,_rI,_ri,_rb,_ra,_rn,_rK,_rm,_ro,_ru,_rW,_rf,_rd],[3,-12,414,30003,1656,29696,7353,7359,1,24475,9810,24158,1]⟩,⟨[_rbr,_rj,_rI,_ri,_ra,_rA,_rn,_re,_rZ,_rx,_rbj,_rd,_rq,_rc],[59,7940,-479611,202,32568,249688,108914,117338,115345,192930,173047,89462,173047,144727]⟩,⟨[_rbr,_rj,_rI,_rb,_ra,_rA,_rn,_re,_ro,_rx,_rbd,_rd,_rc],[3,414,-9722,5260,1656,24428,5538,17534,1,9810,14665,1657,7359]⟩,⟨[_rbr,_rI,_ri,_rb,_ra,_rg,_rn,_rm,_rB,_rr,_rM,_rS,_rd,_rq],[30,-324740,4140,201492,16560,98100,72328,73590,89650,98538,56153,8474,15,98538]⟩,⟨[_rbr,_rI,_ri,_rb,_ra,_rA,_rn,_rp,_rr,_rM,_rS,_rd,_rq,_rc],[30,-64240,4140,201492,16560,16060,72328,98100,98538,56153,8474,15,98538,73590]⟩,⟨[_rI,_rca,_rbE,_rb8,_r1,_rU,_rA,_rE,_rr,_rd,_rq],[-14,10,5,3,4,5,6,2,3,1,3]⟩,⟨[_rbr,_rj,_rI,_rca,_rbE,_ri,_ra,_rg,_rU,_rm,_rE,_rB,_rr,_rd,_rq],[31,2577,-1510115,158250,21899,1701,17112,101370,79125,76043,132803,322459,199220,76725,199220]⟩,⟨[_rbr,_rI,_r8,_ri,_ra,_rA,_rn,_rp,_rr,_rM,_rS,_rd,_rq,_rc],[30,-64240,201492,4140,16560,16060,72328,98100,98538,56153,8474,15,98538,73590]⟩,⟨[_rbr,_rj,_rI,_r8,_ri,_ra,_rg,_rA,_rn,_rba,_rr,_rd,_rq,_rc],[8,763,-104088,8039,341,4416,26160,39088,14768,26104,39160,16108,39160,19624]⟩,⟨[_rI,_rbE,(_t _v12 (_k 179)),_r1,_rU,_rA,_rE,_re,_rr,_rd,_rq],[-14,5,10,7,5,6,2,3,3,1,3]⟩,⟨[_rbr,_rI,_rbE,_r8,_rcd,_ri,_ra,_rg,_rl,_rn,_rm,_rE,_rr,_rd,_rq],[6,102992,1817,52653,73390,828,3312,19620,36695,49588,14718,4900,7353,2453,7353]⟩,⟨[_rI,(_t _v12 (_k 179)),_r1,_rU,_rA,_rE,_re,_rr,_rf,_rd,_rq],[-14,10,7,5,6,2,3,3,5,1,3]⟩,⟨[_rbr,_rj,_rI,_rca,_ri,_ra,_rg,_rU,_rm,_rE,_rB,_rr,_rf,_rd,_rq],[31,2577,-1510115,158250,1701,17112,101370,79125,76043,132803,322459,199220,21899,76725,199220]⟩,⟨[_rbr,_r0,_rcd,_ri,_rb,_ra,_rl,_rn,_rp,_rr,_rM,_rd,_rq,_rc],[2,5114,3212,276,15098,1104,1606,184,6540,4904,4903,1,4904,4906]⟩,⟨[_rbr,_rj,_rI,_ri,_rb,_ra,_rg,_rA,_rn,_rba,_rr,_rd,_rq,_rc],[8,763,-104088,341,8039,4416,26160,39088,14768,26104,39160,16108,39160,19624]⟩,⟨[_rbr,_rI,_r0,_rcd,_ri,_rb,_ra,_rg,_rl,_rm,_rE,_rr,_rk,_rd,_rq],[6,102992,47771,73390,828,52653,3312,19620,36695,14718,4900,7353,49588,2453,7353]⟩,⟨[_rbr,_rI,_rca,_ri,_rb,_ra,_rg,_rU,_rA,_rE,_rr,_rbm,_rf,_rd,_rc],[1,-11761,8430,138,2577,552,3270,4215,9944,_wi,7424,7424,2369,2475,2453]⟩,⟨[_rbr,_rI,(_l (_k 180) _v12),_ri,_rb,_ra,_rg,_rl,_rn,_rm,_rE,_re,_rr,_rd,_rq],[6,102992,73390,828,54470,3312,19620,36695,47771,14718,4900,1817,7353,2453,7353]⟩,⟨[_rbr,_rj,_rI,_rb,_ra,_rg,_rn,_rm,_rbk,_rr,_rM,_rS,_rq,_rc],[5,690,-14615,3914,2760,16350,15736,4690,5525,16421,8441,3253,16421,7575]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 _v3) (_m 821298 _v0)) (_m (-821295) _v1)) (_m (-492226) _v2)) (_m 749856 _v5)) (_m (-999999) _v4)) (_m 328152 _v8)) (_m 1 (_k 0))) (_m 246115 _v7)) (_m 55305 _v6)) (_m 13826 _v11)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 _v3) (_m 821298 _v0)) (_m (-821295) _v1)) (_m (-492226) _v2)) (_m 749856 _v5)) (_m (-999999) _v4)) (_m 328152 _v8)) (_m 1 (_k 0))) (_m 246115 _v7)) (_m 55305 _v6)) (_m 13826 _v11)))],[1,1]⟩,⟨[_rbN,_rI,_ri,_ra,_rh,_rP,_re,_rL,_rp,_rf,_rQ,_rd,_rc],[5,-4106490,69130,276525,2461130,5035046,1285771,4106490,1640760,4106475,2249383,928556,1230575]⟩,⟨[_rbN,_rj,_rI,_rb,_ra,_rh,_rs,_re,_rz,_rp,_rf,_rC,_rc],[1,13826,-110609,1155336,55305,_w4,_w5,_wm,110609,_wX,_w6,765994,_wY]⟩,⟨[_rbN,_rw,_ri,_rb,_ra,_rl,_rh,_rP,_rk,_rp,_rC,_rd,_rc],[2,3285180,27652,1499709,110610,1642590,984452,1,1999994,656304,6,1,492230]⟩,⟨[_rbN,_rO,_ri,_rb,_ra,_rl,_rh,_rP,_re,_rZ,_rp,_rd,_rc],[1,1642590,13826,1749841,55305,_w6,_w4,5,999991,3,_wX,2,_wY]⟩,⟨[_rbN,_rj,_rI,_rb,_ra,_rh,_rV,_re,_rL,_rp,_rf,_rd,_rc],[3,41478,-2463894,2802356,165915,1476678,2463895,2336345,2463894,984456,2463885,_w5,738345]⟩,⟨[_rbN,_rw,_ri,_rb,_ra,_rl,_rh,_rV,_rk,_rp,_rC,_rd,_rc],[3,4927770,41478,2249565,165915,2463885,1476678,1,_wE,984456,9,1,738345]⟩,⟨[_rbN,_rO,_ri,_rb,_ra,_rl,_rh,_ru,_rD,_re,_ro,_rp,_rc],[1,1642590,13826,1749855,55305,_w6,_w4,4,1,_wm,1,_wX,_wY]⟩,⟨[_rbN,_rI,_ri,_ra,_rg,_rh,_rP,_re,_rL,_rf,_rQ,_rd,_rc],[5,-2465730,69130,276525,1640760,2461130,5035046,1285771,4106490,4106475,2249383,928556,1230575]⟩,⟨[_rbN,_rj,_rI,_rb,_ra,_rg,_rh,_rV,_re,_rL,_rf,_rd,_rc],[3,41478,-1479438,2802356,165915,984456,1476678,2463895,2336345,2463894,2463885,_w5,738345]⟩,⟨[_rbN,_rj,_rI,_rb,_ra,_rh,_rs,_re,_rp,_rz,_rf,_rC,_rc],[1,13826,-110609,1155336,55305,_w4,_w5,_wm,_wX,110609,_w6,765994,_wY]⟩,⟨[_rbN,_rj,_rI,_rb,_ra,_rg,_rh,_rs,_rk,_ru,_rG,_rf,_rc],[1,13826,-3675,155337,55305,_wX,_w4,_w5,_wm,765994,110609,_w6,_wY]⟩]
private theorem _H16:FQ.allOkW 0 _L16=true:=by decide +kernel
private theorem _c16 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L16 i).rs:=FQ.applyCW e 0 _L16 _H16 i
private abbrev _L17:List FQ.C:=[⟨[_rbN,_rj,_rI,_rw,_rb,_ra,_rg,_rl,_rh,_rs,_rk,_rX,_rG,_rc],[1,13826,-3675,1642590,155337,55305,_wX,_w6,_w4,_w5,_wm,55301,110609,_wY]⟩,⟨[_rbN,_rj,_rI,_ra,_rg,_rh,_rs,_rk,_rY,_re,_rG,_rf,_rc],[1,13826,-3675,55305,_wX,_w4,931907,389342,765994,610657,110609,_w6,_wY]⟩,⟨[_rbN,_rj,_rI,_rw,_rb,_ra,_rg,_rl,_rh,_rs,_rk,_rD,_rG,_rc],[1,13826,-3675,1642590,210638,55305,_wX,_w6,_w4,110612,_wm,55301,110609,_wY]⟩,⟨[_rbN,_rj,_rI,_rb,_ra,_rg,_rh,_ru,_rD,_re,_rG,_rf,_rc],[1,13826,-3675,1321249,55305,_wX,_w4,931907,_w5,_wm,110609,_w6,_wY]⟩,⟨[_rbN,_rj,_rI,_rb,_rg,_rh,_rs,_rk,_ru,_rF,_rz,_rf,_rc],[1,13826,-3677,155337,_wX,_w4,_w5,_wm,765994,55305,110609,_w6,_wY]⟩,⟨[_rbN,_rj,_rI,_rw,_rb,_rg,_rl,_rh,_rs,_rk,_rX,_rF,_rz,_rc],[1,13826,-3677,1642590,155337,_wX,_w6,_w4,_w5,_wm,55301,55305,110609,_wY]⟩,⟨[_rbN,_rj,_rI,_rg,_rh,_rs,_rk,_rY,_re,_rF,_rz,_rf,_rc],[1,13826,-3677,_wX,_w4,931907,389342,765994,610657,55305,110609,_w6,_wY]⟩,⟨[_rbN,_rj,_rI,_rw,_rb,_rg,_rl,_rh,_rs,_rk,_rD,_rF,_rz,_rc],[1,13826,-3677,1642590,210638,_wX,_w6,_w4,110612,_wm,55301,55305,110609,_wY]⟩,⟨[_rbN,_rj,_rI,_rb,_rg,_rh,_ru,_rD,_re,_rF,_rz,_rf,_rc],[1,13826,-3677,1321249,_wX,_w4,931907,_w5,_wm,55305,110609,_w6,_wY]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 _v3) (_m 821298 _v0)) (_m (-821295) _v1)) (_m (-492226) _v2)) (_m 749856 _v5)) (_m (-999999) _v4)) (_m 328152 _v8)) (_m 1 _v1)) (_m 246115 _v7)) (_m 55305 _v6)) (_m 13826 _v11)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 _v3) (_m 821298 _v0)) (_m (-821295) _v1)) (_m (-492226) _v2)) (_m 749856 _v5)) (_m (-999999) _v4)) (_m 328152 _v8)) (_m 1 _v1)) (_m 246115 _v7)) (_m 55305 _v6)) (_m 13826 _v11)))],[1,1]⟩,⟨[_rbO,_rj,_rI,_rb,_ra,_rg,_rA,_re,_rbi,_rf,_rQ,_rd,_rc],[1,13826,-988136,934120,55305,_wX,329072,778783,821298,821294,1,55304,_wY]⟩,⟨[_rbO,_rI,_rw,_ri,_rb,_ra,_rl,_rm,_rJ,_ro,_rx,_r3,_rk,_rd],[3,-96,4927764,41478,2249552,165915,2463882,738345,246123,1,13,984443,_wE,1]⟩,⟨[_rbO,_rI,_rO,_ri,_rb,_ra,_rl,_rn,_rm,_rJ,_re,_ro,_r3,_rd],[3,-96,4927790,41478,5249545,165915,2463895,13,738345,246123,2999980,1,984456,1]⟩,⟨[_rbO,_rj,_rI,_rb,_ra,_rm,_rJ,_re,_ro,_rx,_rbl,_rf,_rd],[3,41478,-1479535,338461,165915,738345,246123,2336345,1,984456,1479439,2463882,_w5]⟩,⟨[_rbO,_rj,_rI,_rb,_ra,_rT,_re,_ro,_rx,_rB,_rf,_rC,_rd],[3,41478,-1968984,1817900,165915,738345,2336345,1,984456,246123,2463882,1479439,_w5]⟩,⟨[_rbO,_rI,_ri,_ra,_rm,_rJ,_re,_ro,_rx,_rbl,_rk,_rf,_rd],[3,-1479535,41478,165915,738345,246123,214330,1,984456,1479439,2785663,2463882,1]⟩,⟨[_rbO,_rj,_rI,_ri,_ra,_rB,_rT,_ro,_rx,_rk,_rf,_rC,_rd],[129,1265109,-84666312,518445,7134345,10583289,31748835,43,42331608,108757955,105946926,63615877,5060479]⟩,⟨[_rbO,_rI,_rw,_ri,_rb,_ra,_rl,_rK,_rm,_ro,_rk,_rW,_rC,_rd],[3,-24,4927764,41478,2249565,165915,2463882,738333,738345,1,_wE,984456,13,1]⟩,⟨[_rbO,_rI,_rO,_ri,_rb,_ra,_rl,_rn,_rm,_rJ,_ro,_r3,_rf,_rd],[3,-96,4927790,41478,2249565,165915,2463895,_wE,738345,246123,1,984456,2999980,1]⟩,⟨[_rbO,_rj,_rI,_rb,_ra,_rB,_rT,_re,_ro,_rx,_ru,_rf,_rd],[3,41478,-1968984,1817900,165915,246123,738345,2336345,1,984456,1479439,2463882,_w5]⟩,⟨[_rbO,_rI,_rO,_ri,_rb,_ra,_rl,_rn,_rK,_rm,_ro,_rW,_rf,_rd],[3,-24,4927790,41478,2249565,165915,2463895,_wE,738333,738345,1,984456,2999980,1]⟩,⟨[_rbO,_rj,_rI,_ri,_ra,_rA,_re,_rZ,_rx,_rbj,_rf,_rd,_rq,_rc],[295,3656479,-242827185,422191,16314975,126171972,120113113,58191169,96804840,87286901,242281730,43721648,87286901,72603925]⟩,⟨[_rbO,_rj,_rI,_ra,_rA,_rn,_re,_ro,_rx,_rbd,_rf,_rd,_rc],[3,41478,-989990,165915,2466656,338461,1997884,1,984456,1479439,2802343,_w5,738345]⟩,⟨[_rbO,_rj,_rI,_ri,_ra,_rg,_rm,_rB,_rr,_rM,_rS,_rf,_rd,_rq],[1644,16568794,-1806363632,6161150,90921420,539481888,404613060,495537220,520303478,344723591,35115813,1279975710,66275998,520303478]⟩,⟨[_rbO,_rI,_ri,_rb,_ra,_rA,_rp,_rr,_rM,_rS,_rf,_rd,_rq,_rc],[36,-7964160,497736,16568794,1990980,1991040,11813472,10425986,8999973,285199,28996186,18,10425986,8860140]⟩,⟨[_rbO,_rj,_rI,_ri,_ra,_rg,_rB,_rm,_rE,_rr,_rk,_rf,_rd,_rq],[43,257076,-127295867,337442,2378115,14110536,31796221,10582945,14126317,21189497,10634021,35315642,8091484,21189497]⟩,⟨[_rbO,_rI,_rcd,_ri,_rb,_ra,_rg,_rl,_rK,_rm,_rE,_rr,_rk,_rd,_rq],[5,11485211,8212940,69130,3749262,276525,1640760,4106470,1230529,1230575,7,13,4999971,6,13]⟩,⟨[_rbO,_rI,_rca,_ri,_ra,_rg,_rU,_rA,_rE,_re,_rr,_rbm,_rf,_rd,_rc],[7,-8418557,6000350,96782,387135,2297064,3000175,7053534,3499703,573,5249558,5249558,8749233,1749855,1722805]⟩,⟨[_rbO,_rI,(_l (_k 180) _v12),_ri,_rb,_ra,_rg,_rl,_rm,_rE,_re,_rr,_rbm,_rf,_rd],[6,10336772,7394470,82956,8776339,331830,1968912,3697235,1476690,492220,5015542,738333,738333,1230529,246113]⟩,⟨[_rbO,_rj,_rI,_ra,_rg,_rm,_rbk,_re,_rr,_rM,_rS,_rf,_rq,_rc],[10,138260,-2986410,553050,3281520,921720,1106090,1463802,3017172,2134047,508451,7196038,3017172,1539430]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 661 _v3) (_m 4342 _v0)) (_m (-4999) _v1)) (_m (-2971) _v2)) (_m 6551 _v5)) (_m (-9999) _v4)) (_m 1981 _v8)) (_m 10001 (_k 0))) (_m 1487 _v7)) (_m 331 _v6)) (_m 0 _v11)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 661 _v3) (_m 4342 _v0)) (_m (-4999) _v1)) (_m (-2971) _v2)) (_m 6551 _v5)) (_m (-9999) _v4)) (_m 1981 _v8)) (_m 10001 (_k 0))) (_m 1487 _v7)) (_m 331 _v6)))],[1,1]⟩,⟨[_rbB,_rN,_ra,_rh,_rP,_re,_rL,_rp,_rf,_rQ,_rd,_rc],[5,-21710,1655,14855,33257,3807,21710,9905,24995,1921,11547,7435]⟩]
private theorem _H17:FQ.allOkW 0 _L17=true:=by decide +kernel
private theorem _c17 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L17 i).rs:=FQ.applyCW e 0 _L17 _H17 i
private abbrev _L18:List FQ.C:=[⟨[_rbB,_rN,_rb,_ra,_rh,_rV,_re,_rL,_rp,_rf,_rd,_rc],[3,-13026,45023,993,8913,13687,27353,13026,5943,14997,661,4461]⟩,⟨[_rbB,_rN,_rb,_ra,_rh,_rs,_re,_rz,_rp,_rf,_rC,_rc],[1,-661,15889,331,2971,661,_wa,661,1981,_wb,4342,1487]⟩,⟨[_rbB,_rb,_ra,_rh,_rk,_ru,_ro,_rp,_rf,_rd,_rc],[3,17670,993,8913,27353,13687,661,5943,14997,661,4461]⟩,⟨[_rbB,_rO,_rb,_ra,_rl,_rh,_ru,_rD,_re,_ro,_rp,_rc],[1,_wc,16550,331,_wb,2971,4,661,_wa,661,1981,1487]⟩,⟨[_rbB,_rw,_rb,_ra,_rl,_rh,_rk,_rX,_ro,_rp,_rd,_rc],[3,29994,17670,993,14997,8913,27353,1310,661,5943,661,4461]⟩,⟨[_rbB,_ra,_rh,_rs,_rY,_re,_rZ,_rp,_rf,_rd,_rc],[5,1655,14855,1921,33257,3807,19789,9905,24995,11547,7435]⟩,⟨[_rbB,_rw,_rb,_ra,_rl,_rh,_rk,_rD,_ro,_rp,_rd,_rc],[1,_wc,6545,331,_wb,2971,9991,655,657,1981,2,1487]⟩,⟨[_rbB,_rO,_rb,_ra,_rl,_rh,_rD,_re,_ro,_rp,_rd,_rc],[1,_wc,16536,331,_wb,2971,655,9991,657,1981,2,1487]⟩,⟨[_rbB,_rN,_ra,_rg,_rh,_rP,_re,_rL,_rf,_rQ,_rd,_rc],[5,-11805,1655,9905,14855,33257,3807,21710,24995,1921,11547,7435]⟩,⟨[_rbB,_rN,_rb,_ra,_rg,_rh,_rV,_re,_rL,_rf,_rd,_rc],[3,-7083,45023,993,5943,8913,13687,27353,13026,14997,661,4461]⟩,⟨[_rbB,_rN,_rb,_ra,_rh,_rs,_re,_rp,_rz,_rf,_rC,_rc],[1,-661,15889,331,2971,661,_wa,1981,661,_wb,4342,1487]⟩,⟨[_rN,_rL,_rz],[-2,1,1]⟩,⟨[_rbB,_rN,_rb,_ra,_rg,_rh,_rs,_rk,_ru,_rG,_rf,_rc],[1,-2,5890,331,1981,2971,661,_wa,4342,661,_wb,1487]⟩,⟨[_rbB,_rN,_rO,_rb,_ra,_rg,_rl,_rh,_ru,_rD,_re,_rG,_rc],[1,-2,_wc,16550,331,1981,_wb,2971,4,661,_wa,661,1487]⟩,⟨[_rbB,_rN,_rw,_rb,_ra,_rg,_rl,_rh,_rs,_rk,_rX,_rG,_rc],[1,-2,_wc,5890,331,1981,_wb,2971,661,_wa,657,661,1487]⟩,⟨[_rbB,_rN,_rb,_ra,_rg,_rh,_rs,_rk,_rY,_rG,_rf,_rc],[1,-2,1548,331,1981,2971,5003,_wa,4342,661,_wb,1487]⟩,⟨[_rbB,_rN,_rw,_rb,_ra,_rg,_rl,_rh,_rs,_rk,_rD,_rG,_rc],[1,-2,_wc,6547,331,1981,_wb,2971,4,_wa,657,661,1487]⟩,⟨[_rbB,_rN,_rb,_rg,_rh,_rs,_rk,_ru,_rF,_rz,_rf,_rc],[1,-4,5890,1981,2971,661,_wa,4342,331,661,_wb,1487]⟩,⟨[_rbB,_rN,_rO,_rb,_rg,_rl,_rh,_ru,_rD,_re,_rF,_rz,_rc],[1,-4,_wc,16550,1981,_wb,2971,4,661,_wa,331,661,1487]⟩,⟨[_rbB,_rN,_rw,_rb,_rg,_rl,_rh,_rs,_rk,_rX,_rF,_rz,_rc],[1,-4,_wc,5890,1981,_wb,2971,661,_wa,657,331,661,1487]⟩,⟨[_rbB,_rN,_rb,_rg,_rh,_rs,_rk,_rY,_rF,_rz,_rf,_rc],[1,-4,1548,1981,2971,5003,_wa,4342,331,661,_wb,1487]⟩,⟨[_rbB,_rN,_rw,_rb,_rg,_rl,_rh,_rs,_rk,_rD,_rF,_rz,_rc],[1,-4,_wc,6547,1981,_wb,2971,4,_wa,657,331,661,1487]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 661 _v3) (_m 4342 _v0)) (_m (-4999) _v1)) (_m (-2971) _v2)) (_m 6551 _v5)) (_m (-9999) _v4)) (_m 1981 _v8)) (_m 10001 _v1)) (_m 1487 _v7)) (_m 331 _v6)) (_m 0 _v11)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 661 _v3) (_m 4342 _v0)) (_m (-4999) _v1)) (_m (-2971) _v2)) (_m 6551 _v5)) (_m (-9999) _v4)) (_m 1981 _v8)) (_m 10001 _v1)) (_m 1487 _v7)) (_m 331 _v6)))],[1,1]⟩,⟨[_rb6,_rN,_rb,_ra,_rg,_rA,_rn,_re,_rbi,_rQ,_rc],[1,-3503,10887,331,1981,1371,5002,4997,4342,661,1487]⟩,⟨[_rb6,_rN,_rb,_ra,_rn,_rm,_rJ,_ro,_rx,_rk,_rC,_rd],[3,-48,11727,993,_wF,4461,1491,661,5943,12347,7744,661]⟩,⟨[_rb6,_rN,_rb,_ra,_rn,_rm,_rJ,_re,_ro,_rx,_ru,_rd],[3,-48,24074,993,_wF,4461,1491,12347,661,5943,7744,661]⟩,⟨[_rN,_rK,_rB],[-4,1,1]⟩,⟨[_rb6,_rN,_rb,_ra,_rn,_rT,_re,_ro,_rx,_rB,_rC,_rd],[3,-11928,24074,993,_wF,4461,12347,661,5943,1491,7744,661]⟩,⟨[_rN,_rB,_rK],[-4,1,1]⟩,⟨[_rb6,_rN,_rb,_ra,_rn,_rB,_rT,_re,_ro,_rx,_rC,_rd],[3,-11928,24074,993,_wF,1491,4461,12347,661,5943,7744,661]⟩,⟨[_rb6,_rN,_rb,_ra,_rn,_rK,_rm,_ro,_rk,_rW,_rC,_rd],[3,-6,17670,993,_wF,4452,4461,661,12347,5943,13687,661]⟩,⟨[_rb6,_rN,_rb,_ra,_rn,_rK,_rm,_re,_ro,_ru,_rW,_rd],[3,-6,30017,993,_wF,4452,4461,12347,661,13687,5943,661]⟩]
private theorem _H18:FQ.allOkW 0 _L18=true:=by decide +kernel
private theorem _c18 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L18 i).rs:=FQ.applyCW e 0 _L18 _H18 i
private abbrev _L19:List FQ.C:=[⟨[_rb6,_rN,_rb,_ra,_rA,_rn,_re,_rZ,_rx,_rbj,_rd,_rq,_rc],[5,-18920,22054,1655,10538,25010,10253,4061,9905,7744,3683,7744,7435]⟩,⟨[_rb6,_rN,_rb,_ra,_rA,_rn,_ro,_rx,_rbd,_rf,_rd,_rc],[3,-3608,3983,993,12518,27353,661,5943,7744,12347,661,4461]⟩,⟨[_rb6,_rN,_rb,_ra,_rg,_rn,_rm,_rB,_rr,_rM,_rS,_rd,_rq],[30,-206450,116628,9930,59430,160102,44610,55540,60072,25052,5021,9915,60072]⟩,⟨[_rb6,_rN,_rb,_ra,_rA,_rn,_rp,_rr,_rM,_rS,_rd,_rq,_rc],[30,-43720,116628,9930,10930,160102,59430,60072,25052,5021,9915,60072,44610]⟩,⟨[_rb6,_rN,_rb,_ra,_rg,_rA,_rn,_rE,_re,_rr,_rd,_rq,_rc],[5,-56,18092,1655,9905,12519,25010,8023,2329,13687,5664,13687,7435]⟩,⟨[_rb6,_rN,_rb,_ra,_rg,_rn,_rm,_rbk,_rr,_rM,_rS,_rq,_rc],[2,-3800,8304,662,3962,11026,1034,1322,3476,2243,511,3476,1940]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 _v3) (_m 8223 _v0)) (_m (-8220) _v1)) (_m (-4932) _v2)) (_m 8339 _v5)) (_m (-9999) _v4)) (_m 3288 _v8)) (_m 10001 (_k 0))) (_m 2468 _v7)) (_m 552 _v6)) (_m 138 _v11)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 _v3) (_m 8223 _v0)) (_m (-8220) _v1)) (_m (-4932) _v2)) (_m 8339 _v5)) (_m (-9999) _v4)) (_m 3288 _v8)) (_m 10001 (_k 0))) (_m 2468 _v7)) (_m 552 _v6)) (_m 138 _v11)))],[1,1]⟩,⟨[_rb3,_rN,_ri,_ra,_rh,_rP,_re,_rL,_rp,_rf,_rQ,_rd,_rc],[5,-41115,690,2760,24660,51229,9539,41115,16440,41100,20892,10114,12340]⟩,⟨[_rb3,_rj,_rN,_rb,_ra,_rh,_rs,_re,_rz,_rp,_rf,_rC,_rc],[1,138,-1105,12403,552,4932,1657,_wa,1105,3288,8220,7671,2468]⟩,⟨[_rb3,_rw,_ri,_rb,_ra,_rl,_rh,_rs,_rP,_rk,_rp,_rd,_rc],[2,32880,276,16669,1104,16440,9864,6,7,19994,6576,1,4936]⟩,⟨[_rb3,_rO,_ri,_rb,_ra,_rl,_rh,_rP,_re,_rZ,_rp,_rd,_rc],[1,16440,138,18324,552,8220,4932,5,9991,3,3288,2,2468]⟩,⟨[_rb3,_rj,_rN,_rb,_ra,_rh,_rV,_re,_rL,_rp,_rf,_rd,_rc],[3,414,-24669,30581,1656,14796,24670,23369,24669,9864,24660,1657,7404]⟩,⟨[_rb3,_rw,_ri,_rb,_ra,_rl,_rh,_rV,_rk,_rp,_rC,_rd,_rc],[3,49320,414,25014,1656,24660,14796,1,_wz,9864,9,1,7404]⟩,⟨[_rb3,_rO,_ri,_rb,_ra,_rl,_rh,_ru,_rD,_re,_ro,_rp,_rc],[1,16440,138,18338,552,8220,4932,4,1,_wa,1,3288,2468]⟩,⟨[_rb3,_rN,_ri,_ra,_rg,_rh,_rP,_re,_rL,_rf,_rQ,_rd,_rc],[5,-24675,690,2760,16440,24660,51229,9539,41115,41100,20892,10114,12340]⟩,⟨[_rb3,_rj,_rN,_rb,_ra,_rg,_rh,_rV,_re,_rL,_rf,_rd,_rc],[3,414,-14805,30581,1656,9864,14796,24670,23369,24669,24660,1657,7404]⟩,⟨[_rb3,_rj,_rN,_rb,_ra,_rh,_rs,_re,_rp,_rz,_rf,_rC,_rc],[1,138,-1105,12403,552,4932,1657,_wa,3288,1105,8220,7671,2468]⟩,⟨[_rb3,_rj,_rN,_rw,_rb,_ra,_rg,_rl,_rh,_rs,_rk,_rG,_rf,_rc],[1,138,-27,15342,2404,552,3288,7671,4932,1657,_wa,1105,549,2468]⟩,⟨[_rb3,_rj,_rN,_rb,_ra,_rg,_rh,_ru,_rD,_re,_rG,_rf,_rc],[1,138,-27,14060,552,3288,4932,9328,1657,_wa,1105,8220,2468]⟩,⟨[_rb3,_rj,_rN,_rw,_rb,_rg,_rl,_rh,_rs,_rk,_rF,_rz,_rf,_rc],[1,138,-25,15342,2404,3288,7671,4932,1657,_wa,552,1105,549,2468]⟩,⟨[_rb3,_rj,_rN,_rb,_rg,_rh,_ru,_rD,_re,_rF,_rz,_rf,_rc],[1,138,-25,14060,3288,4932,9328,1657,_wa,552,1105,8220,2468]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 _v3) (_m 8223 _v0)) (_m (-8220) _v1)) (_m (-4932) _v2)) (_m 8339 _v5)) (_m (-9999) _v4)) (_m 3288 _v8)) (_m 10001 _v1)) (_m 2468 _v7)) (_m 552 _v6)) (_m 138 _v11)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 _v3) (_m 8223 _v0)) (_m (-8220) _v1)) (_m (-4932) _v2)) (_m 8339 _v5)) (_m (-9999) _v4)) (_m 3288 _v8)) (_m 10001 _v1)) (_m 2468 _v7)) (_m 552 _v6)) (_m 138 _v11)))],[1,1]⟩,⟨[_rb1,_rj,_rN,_rb,_ra,_rg,_rA,_rn,_re,_rbi,_rQ,_rd,_rc],[1,138,-9876,8414,552,3288,3291,1781,6010,8223,1,552,2468]⟩,⟨[_rb1,_rN,_ri,_rb,_ra,_rn,_rm,_rJ,_ro,_rx,_rk,_rC,_rd],[3,-48,414,15150,1656,5343,7404,2472,1,9864,24650,14806,1]⟩,⟨[_rb1,_rN,_ri,_rb,_ra,_rn,_rm,_rJ,_ro,_rx,_ru,_rf,_rd],[3,-48,414,15150,1656,_wz,7404,2472,1,9864,14806,24650,1]⟩,⟨[_rb1,_rj,_rN,_rb,_ra,_rn,_rT,_re,_ro,_rx,_rB,_rC,_rd],[3,414,-19776,15374,1656,5343,7404,18026,1,9864,2472,14806,1657]⟩,⟨[_rb1,_rj,_rN,_ri,_ra,_rn,_rB,_rT,_ro,_rx,_rk,_rC,_rd],[129,15150,-850368,2652,71208,229749,106296,318372,43,424152,817550,636658,60643]⟩,⟨[_rb1,_ri,_rb,_ra,_rn,_rK,_rm,_ro,_rk,_rW,_rC,_rd],[3,414,25014,1656,5343,7392,7404,1,24650,9864,24670,1]⟩,⟨[_rb1,_rN,_ri,_rb,_ra,_rn,_rm,_rJ,_re,_ro,_rx,_ru,_rd],[3,-48,414,39800,1656,5343,7404,2472,24650,1,9864,14806,1]⟩,⟨[_rb1,_rj,_rN,_rb,_ra,_rn,_rB,_rT,_re,_ro,_rx,_ru,_rd],[3,414,-19776,15374,1656,5343,2472,7404,18026,1,9864,14806,1657]⟩,⟨[_rb1,_ri,_rb,_ra,_rn,_rK,_rm,_ro,_ru,_rW,_rf,_rd],[3,414,25014,1656,_wz,7392,7404,1,24670,9864,24650,1]⟩,⟨[_rb1,_rj,_rN,_ri,_ra,_rA,_rn,_re,_rZ,_rx,_rbj,_rd,_rq,_rc],[295,31786,-2427850,8924,162840,1262128,525395,750602,582271,969960,873554,418427,873554,728060]⟩]
private theorem _H19:FQ.allOkW 0 _L19=true:=by decide +kernel
private theorem _c19 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L19 i).rs:=FQ.applyCW e 0 _L19 _H19 i
private abbrev _L20:List FQ.C:=[⟨[_rb1,_rj,_rN,_rb,_ra,_rA,_rn,_re,_ro,_rx,_rbd,_rd,_rc],[3,414,-9884,568,1656,24680,5343,18026,1,9864,14806,1657,7404]⟩,⟨[_rb1,_rN,_ri,_rb,_ra,_rg,_rn,_rm,_rB,_rr,_rM,_rS,_rd,_rq],[30,-329680,4140,151416,16560,98640,69914,74040,90560,98724,57499,8242,15,98724]⟩,⟨[_rb1,_rN,_ri,_rb,_ra,_rA,_rn,_rp,_rr,_rM,_rS,_rd,_rq,_rc],[30,-66080,4140,151416,16560,16520,69914,98640,98724,57499,8242,15,98724,74040]⟩,⟨[_rb1,_rN,_ri,_rb,_ra,_rg,_rA,_rn,_rE,_re,_rr,_rd,_rq,_rc],[1,-11,138,5042,552,3288,4936,1781,3289,1638,4934,1645,4934,2468]⟩,⟨[_rb1,_rj,_rN,_ra,_rg,_rm,_rbk,_re,_rr,_rM,_rS,_rR,_rq,_rc],[6,828,-17798,3312,19728,5536,6630,2702,17126,14323,2549,15784,17126,9272]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 _v3) (_m 821296 _v0)) (_m (-821293) _v1)) (_m (-492088) _v2)) (_m 749795 _v5)) (_m (-999999) _v4)) (_m 328144 _v8)) (_m 1 (_k 0))) (_m 246109 _v7)) (_m 54996 _v6)) (_m 13749 _v11)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 _v3) (_m 821296 _v0)) (_m (-821293) _v1)) (_m (-492088) _v2)) (_m 749795 _v5)) (_m (-999999) _v4)) (_m 328144 _v8)) (_m 1 (_k 0))) (_m 246109 _v7)) (_m 54996 _v6)) (_m 13749 _v11)))],[1,1]⟩,⟨[_rbP,_r5,_ri,_ra,_rh,_rP,_re,_rL,_rp,_rf,_rQ,_rd,_rc],[5,4106480,68745,274980,2460440,5034977,1286007,4106480,1640720,4106465,2249491,928497,1230545]⟩,⟨[_rbP,_rj,_r5,_rb,_ra,_rh,_rs,_re,_rz,_rp,_rf,_rC,_rc],[1,_wS,_w7,1158586,_wM,_w8,_w9,_wm,_w7,_wT,821293,766300,_wU]⟩,⟨[_rbP,_rw,_ri,_rb,_ra,_rl,_rh,_rP,_rk,_rp,_rC,_rd,_rc],[2,3285172,27498,1499587,109992,1642586,984176,1,1999994,656288,6,1,492218]⟩,⟨[_rbP,_rO,_ri,_rb,_ra,_rl,_rh,_rP,_re,_rZ,_rp,_rd,_rc],[1,1642586,_wS,1749780,_wM,821293,_w8,5,999991,3,_wT,2,_wU]⟩,⟨[_rbP,_rj,_r5,_rb,_ra,_rh,_rV,_re,_rL,_rp,_rf,_rd,_rc],[3,_wG,2463888,2815802,_wH,1476264,2463889,2340041,2463888,_wK,2463879,_w9,_wI]⟩,⟨[_rbP,_rw,_ri,_rb,_ra,_rl,_rh,_rV,_rk,_rp,_rC,_rd,_rc],[3,4927758,_wG,2249382,_wH,2463879,1476264,1,_wE,_wK,9,1,_wI]⟩,⟨[_rbP,_rO,_ri,_rb,_ra,_rl,_rh,_ru,_rD,_re,_ro,_rp,_rc],[1,1642586,_wS,1749794,_wM,821293,_w8,4,1,_wm,1,_wT,_wU]⟩,⟨[_rbP,_r5,_ri,_ra,_rg,_rh,_rP,_re,_rL,_rf,_rQ,_rd,_rc],[5,2465760,68745,274980,1640720,2460440,5034977,1286007,4106480,4106465,2249491,928497,1230545]⟩,⟨[_rbP,_rj,_r5,_rb,_ra,_rg,_rh,_rV,_re,_rL,_rf,_rd,_rc],[3,_wG,1479456,2815802,_wH,_wK,1476264,2463889,2340041,2463888,2463879,_w9,_wI]⟩,⟨[_rbP,_rj,_r5,_rb,_ra,_rh,_rs,_re,_rp,_rz,_rf,_rC,_rc],[1,_wS,_w7,1158586,_wM,_w8,_w9,_wm,_wT,_w7,821293,766300,_wU]⟩,⟨[_r5,_rL,_rz],[2,1,1]⟩,⟨[_rbP,_rj,_r5,_rb,_ra,_rg,_rh,_rs,_rk,_ru,_rG,_rf,_rc],[1,_wS,1835,158587,_wM,_wT,_w8,_w9,_wm,766300,_w7,821293,_wU]⟩,⟨[_rbP,_rj,_r5,_rw,_rb,_ra,_rg,_rl,_rh,_rs,_rk,_rX,_rG,_rc],[1,_wS,1835,1642586,158587,_wM,_wT,821293,_w8,_w9,_wm,54993,_w7,_wU]⟩,⟨[_rbP,_rj,_r5,_ra,_rg,_rh,_rs,_rk,_rY,_re,_rG,_rf,_rc],[1,_wS,1835,_wM,_wT,_w8,931289,392286,766300,607713,_w7,821293,_wU]⟩,⟨[_rbP,_rj,_r5,_rw,_rb,_ra,_rg,_rl,_rh,_rs,_rk,_rD,_rG,_rc],[1,_wS,1835,1642586,213580,_wM,_wT,821293,_w8,109996,_wm,54993,_w7,_wU]⟩,⟨[_rbP,_rj,_r5,_rb,_ra,_rg,_rh,_ru,_rD,_re,_rG,_rf,_rc],[1,_wS,1835,1323575,_wM,_wT,_w8,931289,_w9,_wm,_w7,821293,_wU]⟩,⟨[_rbP,_rj,_r5,_rb,_rg,_rh,_rs,_rk,_ru,_rF,_rz,_rf,_rc],[1,_wS,1833,158587,_wT,_w8,_w9,_wm,766300,_wM,_w7,821293,_wU]⟩,⟨[_rbP,_rj,_r5,_rw,_rb,_rg,_rl,_rh,_rs,_rk,_rX,_rF,_rz,_rc],[1,_wS,1833,1642586,158587,_wT,821293,_w8,_w9,_wm,54993,_wM,_w7,_wU]⟩,⟨[_rbP,_rj,_r5,_rg,_rh,_rs,_rk,_rY,_re,_rF,_rz,_rf,_rc],[1,_wS,1833,_wT,_w8,931289,392286,766300,607713,_wM,_w7,821293,_wU]⟩,⟨[_rbP,_rj,_r5,_rw,_rb,_rg,_rl,_rh,_rs,_rk,_rD,_rF,_rz,_rc],[1,_wS,1833,1642586,213580,_wT,821293,_w8,109996,_wm,54993,_wM,_w7,_wU]⟩,⟨[_rbP,_rj,_r5,_rb,_rg,_rh,_ru,_rD,_re,_rF,_rz,_rf,_rc],[1,_wS,1833,1323575,_wT,_w8,931289,_w9,_wm,_wM,_w7,821293,_wU]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 _v3) (_m 821296 _v0)) (_m (-821293) _v1)) (_m (-492088) _v2)) (_m 749795 _v5)) (_m (-999999) _v4)) (_m 328144 _v8)) (_m 1 _v1)) (_m 246109 _v7)) (_m 54996 _v6)) (_m 13749 _v11)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 _v3) (_m 821296 _v0)) (_m (-821293) _v1)) (_m (-492088) _v2)) (_m 749795 _v5)) (_m (-999999) _v4)) (_m 328144 _v8)) (_m 1 _v1)) (_m 246109 _v7)) (_m 54996 _v6)) (_m 13749 _v11)))],[1,1]⟩,⟨[_r6,_rj,_r5,_rb,_ra,_rg,_rA,_re,_rbi,_rf,_rQ,_rd,_rc],[1,_wS,988688,938602,_wM,_wT,329208,780015,821296,821292,1,_wM,_wU]⟩,⟨[_r6,_r5,_rw,_ri,_rb,_ra,_rl,_rm,_rJ,_ro,_rx,_r3,_rk,_rd],[3,4632,4927752,_wG,2249369,_wH,2463876,_wI,246495,1,13,984419,_wE,1]⟩,⟨[_r6,_r5,_ri,_rb,_ra,_rm,_rJ,_re,_ro,_r3,_ru,_rf,_rd],[3,4632,_wG,5249375,_wH,_wI,246495,_wE,1,_wK,2463889,2463876,1]⟩,⟨[_r6,_rj,_r5,_rb,_ra,_rm,_rJ,_re,_ro,_rx,_rbl,_rf,_rd],[3,_wG,1484089,351913,_wH,_wI,246495,2340041,1,_wK,1479457,2463876,_w9]⟩]
private theorem _H20:FQ.allOkW 0 _L20=true:=by decide +kernel
private theorem _c20 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L20 i).rs:=FQ.applyCW e 0 _L20 _H20 i
private abbrev _L21:List FQ.C:=[⟨[_r5,_rK,_rB],[4,1,1]⟩,⟨[_r6,_rj,_r5,_rb,_ra,_rT,_re,_ro,_rx,_rB,_rf,_rC,_rd],[3,_wG,1971960,1831370,_wH,_wI,2340041,1,_wK,246495,2463876,1479457,_w9]⟩,⟨[_r6,_r5,_rw,_ri,_rb,_ra,_rl,_rm,_rJ,_ro,_rx,_rk,_rf,_rd],[3,4632,2958914,_wG,1264950,_wH,1479457,_wI,246495,1,_wK,_wE,984419,1]⟩,⟨[_r5,_rB,_rK],[4,1,1]⟩,⟨[_r6,_rj,_r5,_ri,_ra,_rB,_rT,_ro,_rx,_rk,_rf,_rC,_rd],[129,1264950,84794280,508671,7094484,10599285,31748061,43,42330576,108760499,105946668,63616651,5059843]⟩,⟨[_r6,_r5,_rw,_ri,_rb,_ra,_rl,_rK,_rm,_ro,_rk,_rW,_rC,_rd],[3,1536,4927752,_wG,2249382,_wH,2463876,737937,_wI,1,_wE,_wK,13,1]⟩,⟨[_r6,_r5,_rO,_ri,_rb,_ra,_rl,_rm,_rJ,_re,_ro,_rx,_rf,_rd],[3,4632,2958914,_wG,4264943,_wH,1479457,_wI,246495,_wE,1,_wK,984419,1]⟩,⟨[_r6,_rj,_r5,_ra,_rn,_rB,_rT,_re,_ro,_rx,_ru,_rf,_rd],[3,_wG,1971960,_wH,1831370,246495,_wI,508671,1,_wK,1479457,4295246,_w9]⟩,⟨[_r6,_r5,_rO,_ri,_rb,_ra,_rl,_rn,_rK,_rm,_re,_ro,_rW,_rd],[3,1536,4927778,_wG,5249362,_wH,2463889,13,737937,_wI,2999980,1,_wK,1]⟩,⟨[_r6,_rj,_r5,_ri,_ra,_rA,_re,_rZ,_rx,_rbj,_rf,_rd,_rq,_rc],[295,3656172,242985895,399783,16223820,126212446,120116609,58191877,96802480,87287963,242281140,43720774,87287963,72602155]⟩,⟨[_r6,_rj,_r5,_ra,_rA,_rn,_re,_ro,_rx,_rbd,_rf,_rd,_rc],[3,_wG,991586,_wH,2467082,351913,1988128,1,_wK,1479457,2815789,_w9,_wI]⟩,⟨[_r6,_rj,_r5,_ri,_ra,_rg,_rm,_rB,_rr,_rM,_rS,_rf,_rd,_rq],[1644,16566638,1808134768,6036718,90413424,539468736,404603196,495752036,520295902,344732215,35112573,1279978902,66267374,520295902]⟩,⟨[_r6,_rj,_r5,_ri,_ra,_rA,_rp,_rr,_rM,_rS,_rf,_rd,_rq,_rc],[1644,16566638,364595360,6036718,90413424,91148840,539468736,520295902,344732215,35112573,1279978902,66267374,520295902,404603196]⟩,⟨[_r5,(_t _v12 (_k 358)),_r1,_rU,_rA,_rE,_re,_rr,_rf,_rd,_rq],[14,10,7,5,6,2,3,3,5,1,3]⟩,⟨[_r6,_r5,_rbE,_ri,_rb,_ra,_rg,_rA,_rn,_rE,_rr,_rd,_rq,_rc],[5,15677,5821263,68745,1285081,274980,1640720,2467338,1714803,1642591,2463889,821298,2463889,1230545]⟩,⟨[_r6,_rj,_r5,_ri,_ra,_rg,_rm,_rE,_re,_rB,_rr,_rf,_rd,_rq],[295,2999884,873625331,1056071,16223820,96802480,72602155,96912869,53175233,218175097,145369451,242281140,60456118,145369451]⟩,⟨[_r6,_rj,_rcn,_ri,_ra,_rl,_rp,_rr,_rM,_rS,_rf,_rd,_rq,_rc],[548,6076646,91148840,1457806,30137808,45574420,179822912,149591334,112693005,7379611,389734374,24306858,149591334,134867732]⟩,⟨[_r6,_rj,_r5,_ri,_ra,_rg,_rA,_re,_rba,_rr,_rf,_rd,_rq,_rc],[295,2999884,388576419,1056071,16223820,96802480,145572942,53175233,96912869,145369451,242281140,60456118,145369451,72602155]⟩,⟨[_r6,_rcn,(_t _v3 (_k 666)),_ri,_r1,_ra,_rg,_rl,_rA,_re,_rr,_rf,_rd,_rq,_rc],[1,1068468,574123,_wS,259640,_wM,_wT,534234,82036,111391,287062,287058,287062,287062,_wU]⟩,⟨[_r6,(_l (_k 666) _v3),_rci,_ri,_rb,_ra,_rg,_rU,_rA,_rE,_rr,_rk,_rf,_rq,_rc],[3,2296499,4258208,_wG,_wbc,_wH,_wK,2129104,3116728,_wD,_wD,2999997,4592980,_wD,_wI]⟩,⟨[_r6,(_l (_k 359) _v12),(_t _v3 (_k 668)),_ri,_ra,_rg,_rl,_rA,_rE,_re,_rr,_rf,_rd,_rq,_rc],[21,15687188,8421623,288729,1154916,6891024,7843594,4319156,2077120,2451,7326502,9403538,5249382,7326502,5168289]⟩,⟨[_r6,(_l (_k 668) _v3),(_t _v12 (_k 360)),_ri,_rb,_ra,_rg,_rU,_rA,_rE,_rr,_rk,_rf,_rq,_rc],[3,2296499,4258208,_wG,_wbc,_wH,_wK,2129104,3116728,_wD,_wD,2999997,4592980,_wD,_wI]⟩,⟨[_r6,(_t _v3 (_k 670)),(_l (_k 360) _v12),_ri,_ra,_rg,_rl,_rA,_rE,_rr,_rk,_rf,_rd,_rq,_rc],[9,3607633,6720046,123741,494964,2953296,3360023,1852234,891128,3140513,2451,4031605,_wbc,3140513,2214981]⟩,⟨[_r6,(_l (_k 670) _v3),(_t _v12 (_k 361)),_ri,_rb,_ra,_rg,_rU,_rA,_rE,_rr,_rk,_rf,_rq,_rc],[3,2296499,4258208,_wG,_wbc,_wH,_wK,2129104,3116728,_wD,_wD,2999997,4592980,_wD,_wI]⟩,⟨[_r6,(_l (_k 361) _v12),(_t _v3 (_k 672)),_ri,_ra,_rg,_rl,_rA,_rE,_rr,_rk,_rf,_rd,_rq,_rc],[9,6720046,3607633,123741,494964,2953296,3360023,1852234,891128,3140513,2451,4031605,_wbc,3140513,2214981]⟩,⟨[_r6,(_l (_k 672) _v3),(_t _v12 (_k 362)),_ri,_rb,_ra,_rg,_rU,_rA,_rE,_rr,_rk,_rf,_rq,_rc],[3,2296499,4258208,_wG,_wbc,_wH,_wK,2129104,3116728,_wD,_wD,2999997,4592980,_wD,_wI]⟩,⟨[_r6,(_l (_k 362) _v12),(_t _v3 (_k 674)),_ri,_ra,_rg,_rl,_rA,_rE,_rr,_rk,_rf,_rd,_rq,_rc],[9,6720046,3607633,123741,494964,2953296,3360023,1852234,891128,3140513,2451,4031605,_wbc,3140513,2214981]⟩,⟨[_r6,(_l (_k 674) _v3),(_t _v12 (_k 363)),_ri,_rb,_ra,_rg,_rU,_rA,_rE,_rr,_rk,_rf,_rq,_rc],[3,2296499,4258208,_wG,_wbc,_wH,_wK,2129104,3116728,_wD,_wD,2999997,4592980,_wD,_wI]⟩,⟨[_r6,(_l (_k 363) _v12),(_t _v3 (_k 676)),_ri,_ra,_rg,_rl,_rA,_rE,_rr,_rk,_rf,_rd,_rq,_rc],[9,6720046,3607633,123741,494964,2953296,3360023,1852234,891128,3140513,2451,4031605,_wbc,3140513,2214981]⟩,⟨[_r6,(_l (_k 676) _v3),(_t _v12 (_k 364)),_ri,_rb,_ra,_rg,_rU,_rA,_rE,_rr,_rk,_rf,_rq,_rc],[3,2296499,4258208,_wG,_wbc,_wH,_wK,2129104,3116728,_wD,_wD,2999997,4592980,_wD,_wI]⟩,⟨[_r6,(_l (_k 364) _v12),(_t _v3 (_k 677)),_ri,_r1,_ra,_rg,_rl,_rA,_re,_rr,_rf,_rd,_rq,_rc],[1,1068468,574123,_wS,259640,_wM,_wT,534234,82036,111391,287062,287058,287062,287062,_wU]⟩,⟨[_r6,(_l (_k 677) _v3),(_t _v12 (_k 365)),_ri,_rb,_ra,_rg,_rU,_rA,_rE,_rr,_rk,_rf,_rq,_rc],[3,2296499,4258208,_wG,_wbc,_wH,_wK,2129104,3116728,_wD,_wD,2999997,4592980,_wD,_wI]⟩]
private theorem _H21:FQ.allOkW 0 _L21=true:=by decide +kernel
private theorem _c21 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L21 i).rs:=FQ.applyCW e 0 _L21 _H21 i
private abbrev _L22:List FQ.C:=[⟨[_r6,(_l (_k 365) _v12),(_t _v3 (_k 679)),_ri,_r1,_ra,_rg,_rl,_rA,_re,_rr,_rf,_rd,_rq,_rc],[1,1068468,574123,_wS,259640,_wM,_wT,534234,82036,111391,287062,287058,287062,287062,_wU]⟩,⟨[_r6,(_l (_k 679) _v3),(_t _v12 (_k 366)),_ri,_rb,_ra,_rg,_rU,_rA,_rE,_rr,_rk,_rf,_rq,_rc],[3,2296499,4258208,_wG,_wbc,_wH,_wK,2129104,3116728,_wD,_wD,2999997,4592980,_wD,_wI]⟩,⟨[_r6,(_l (_k 366) _v12),(_t _v3 (_k 681)),_ri,_ra,_rg,_rl,_rA,_rE,_re,_rr,_rf,_rd,_rq,_rc],[21,15687188,8421623,288729,1154916,6891024,7843594,4319156,2077120,2451,7326502,9403538,5249382,7326502,5168289]⟩,⟨[_r6,(_l (_k 681) _v3),(_t _v12 (_k 367)),_ri,_rb,_ra,_rg,_rU,_rA,_rE,_rr,_rk,_rf,_rq,_rc],[3,2296499,4258208,_wG,_wbc,_wH,_wK,2129104,3116728,_wD,_wD,2999997,4592980,_wD,_wI]⟩,⟨[_r6,(_l (_k 367) _v12),_ri,_rb,_ra,_rg,_rl,_rA,_rE,_rr,_rk,_rf,_rd,_rq,_rc],[14,31354,192486,3607633,769944,4594016,15677,6889734,4592984,6889483,4813990,11482411,2296499,6889483,3445526]⟩,⟨[_r6,_r5,_ri,_rb,_ra,_rg,_rA,_rE,_re,_rr,_rbm,_rf,_rd,_rc],[5,15677,68745,2999884,274980,1640720,2467338,1642591,1714803,2463889,2463889,4106460,821298,1230545]⟩,⟨[_r6,_rj,_r5,_ra,_rg,_rm,_rbk,_re,_rr,_rM,_rS,_rf,_rq,_rc],[2,27498,593874,109992,656288,182428,219986,285122,602296,428719,100711,1441162,602296,309790]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 657 _v3) (_m 4349 _v0)) (_m (-4999) _v1)) (_m (-2919) _v2)) (_m 658 _v5)) (_m (-9999) _v4)) (_m 1947 _v8)) (_m 1 (_k 0))) (_m 1461 _v7)) (_m 329 _v6)) (_m 0 _v11)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 657 _v3) (_m 4349 _v0)) (_m (-4999) _v1)) (_m (-2919) _v2)) (_m 658 _v5)) (_m (-9999) _v4)) (_m 1947 _v8)) (_m 1 (_k 0))) (_m 1461 _v7)) (_m 329 _v6)))],[1,1]⟩,⟨[_rbC,_rv,_ra,_rh,_rP,_re,_rL,_rp,_rf,_rQ,_rd,_rc],[5,-21745,1645,14595,27396,27391,21745,9735,24995,13728,5651,7305]⟩,⟨[_rbC,_rv,_rb,_ra,_rh,_rV,_re,_rL,_rp,_rf,_rd,_rc],[1,-4349,9124,329,2919,4568,9123,4349,_wk,_wb,219,_wl]⟩,⟨[_rbC,_rv,_rw,_rb,_ra,_rl,_rh,_rs,_re,_rz,_rp,_rf,_rc],[1,-657,8698,10000,329,4349,2919,657,_wa,657,_wk,650,_wl]⟩,⟨[_rbC,_rb,_ra,_rh,_rk,_ru,_ro,_rp,_rf,_rd,_rc],[1,1,329,2919,9123,4568,219,_wk,_wb,219,_wl]⟩,⟨[_rbC,_rO,_rb,_ra,_rl,_rh,_ru,_rD,_re,_ro,_rp,_rc],[1,_wc,10657,329,_wb,2919,7,657,_wa,657,_wk,_wl]⟩,⟨[_rbC,_rw,_rb,_ra,_rl,_rh,_rk,_rX,_ro,_rp,_rd,_rc],[1,_wc,1,329,_wb,2919,9123,431,219,_wk,219,_wl]⟩,⟨[_rbC,_r1,_ra,_rh,_rY,_re,_rZ,_rp,_rf,_rd,_rc],[1,6864,329,2919,6852,6851,4349,_wk,_wb,2503,_wl]⟩,⟨[_rbC,_rw,_rb,_ra,_rl,_rh,_rk,_rD,_ro,_rp,_rd,_rc],[2,19996,1295,658,_wc,5838,19970,1293,1300,3894,7,2922]⟩,⟨[_rbC,_rO,_rb,_ra,_rl,_rh,_rD,_re,_ro,_rp,_rd,_rc],[2,19996,21265,658,_wc,5838,1293,19970,1300,3894,7,2922]⟩,⟨[_rbC,_rv,_ra,_rg,_rh,_rP,_re,_rL,_rf,_rQ,_rd,_rc],[5,-12010,1645,9735,14595,27396,27391,21745,24995,13728,5651,7305]⟩,⟨[_rbC,_rv,_rb,_ra,_rg,_rh,_rV,_re,_rL,_rf,_rd,_rc],[1,-2402,9124,329,_wk,2919,4568,9123,4349,_wb,219,_wl]⟩,⟨[_rbC,_rv,_rb,_ra,_rh,_rs,_re,_rp,_rz,_rf,_rC,_rc],[1,-657,10000,329,2919,657,_wa,_wk,657,_wb,4349,_wl]⟩,⟨[_rbC,_rv,_rb,_ra,_rg,_rh,_rs,_rk,_ru,_rG,_rf,_rc],[1,-24,1,329,_wk,2919,657,_wa,4349,657,_wb,_wl]⟩,⟨[_rbC,_rv,_rO,_rb,_ra,_rg,_rl,_rh,_ru,_rD,_re,_rG,_rc],[1,-24,_wc,10657,329,_wk,_wb,2919,7,657,_wa,657,_wl]⟩,⟨[_rbC,_rv,_rw,_rb,_ra,_rg,_rl,_rh,_rs,_rk,_rX,_rG,_rc],[1,-24,_wc,1,329,_wk,_wb,2919,657,_wa,650,657,_wl]⟩,⟨[_rbC,_rv,_ra,_rg,_rh,_rs,_rk,_rY,_re,_rG,_rf,_rc],[1,-24,329,_wk,2919,5006,5651,4349,4348,657,_wb,_wl]⟩,⟨[_rbC,_rv,_rw,_rb,_ra,_rg,_rl,_rh,_rs,_rk,_rD,_rG,_rc],[1,-24,_wc,651,329,_wk,_wb,2919,7,_wa,650,657,_wl]⟩,⟨[_rbC,_rv,_rb,_rg,_rh,_rs,_rk,_ru,_rF,_rz,_rf,_rc],[1,-26,1,_wk,2919,657,_wa,4349,329,657,_wb,_wl]⟩,⟨[_rbC,_rv,_rO,_rb,_rg,_rl,_rh,_ru,_rD,_re,_rF,_rz,_rc],[1,-26,_wc,10657,_wk,_wb,2919,7,657,_wa,329,657,_wl]⟩,⟨[_rbC,_rv,_rw,_rb,_rg,_rl,_rh,_rs,_rk,_rX,_rF,_rz,_rc],[1,-26,_wc,1,_wk,_wb,2919,657,_wa,650,329,657,_wl]⟩,⟨[_rbC,_rv,_rg,_rh,_rs,_rk,_rY,_re,_rF,_rz,_rf,_rc],[1,-26,_wk,2919,5006,5651,4349,4348,329,657,_wb,_wl]⟩,⟨[_rbC,_rv,_rw,_rb,_rg,_rl,_rh,_rs,_rk,_rD,_rF,_rz,_rc],[1,-26,_wc,651,_wk,_wb,2919,7,_wa,650,329,657,_wl]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 657 _v3) (_m 4349 _v0)) (_m (-4999) _v1)) (_m (-2919) _v2)) (_m 658 _v5)) (_m (-9999) _v4)) (_m 1947 _v8)) (_m 1 _v1)) (_m 1461 _v7)) (_m 329 _v6)) (_m 0 _v11)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 657 _v3) (_m 4349 _v0)) (_m (-4999) _v1)) (_m (-2919) _v2)) (_m 658 _v5)) (_m (-9999) _v4)) (_m 1947 _v8)) (_m 1 _v1)) (_m 1461 _v7)) (_m 329 _v6)))],[1,1]⟩,⟨[_r9,_rv,_rb,_ra,_rg,_rA,_re,_rbi,_rf,_rQ,_rc],[1,-3773,10000,329,_wk,1430,_wa,4349,4998,657,_wl]⟩]
private theorem _H22:FQ.allOkW 0 _L22=true:=by decide +kernel
private theorem _c22 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L22 i).rs:=FQ.applyCW e 0 _L22 _H22 i
private abbrev _L23:List FQ.C:=[⟨[_r9,_rv,_rw,_rb,_ra,_rl,_rm,_rJ,_ro,_r3,_rk,_rf,_rd],[1,-24,9136,1,329,4568,_wl,489,219,_wk,9123,430,219]⟩,⟨[_r9,_rv,_rO,_rb,_ra,_rl,_rm,_rJ,_re,_ro,_r3,_rf,_rd],[1,-24,9136,9124,329,4568,_wl,489,9123,219,_wk,430,219]⟩,⟨[_r9,_rv,_ra,_rn,_rm,_rJ,_re,_ro,_rx,_rbl,_rf,_rd],[1,-2645,329,4556,_wl,489,4567,219,_wk,2621,9554,219]⟩,⟨[_r9,_rv,_rb,_ra,_rT,_re,_ro,_rx,_rB,_rf,_rC,_rd],[1,-3912,7177,329,_wl,9123,219,_wk,489,4998,2621,219]⟩,⟨[_r9,_rv,_rw,_rbY,_ra,_rl,_rm,_rJ,_ro,_r3,_rk,_rf,_rd],[3,-72,27410,3,987,13705,4383,1467,658,5841,27365,1289,658]⟩,⟨[_r9,_rv,_rbY,_ra,_rm,_rJ,_re,_ro,_r3,_ru,_rf,_rd],[7,-168,27372,2303,10227,3423,27365,10657,13629,41100,34986,10657]⟩,⟨[_r9,_rv,_rbY,_ra,_rm,_rJ,_re,_ro,_rx,_rbl,_rf,_rd],[2,-6429,3417,658,2922,978,13690,1577,3894,6381,9996,1577]⟩,⟨[_r9,_rv,_rbY,_ra,_rB,_rT,_re,_ro,_rx,_rf,_rC,_rd],[7,-27384,21531,2303,3423,10227,35153,8710,13629,34986,25524,8710]⟩,⟨[_r9,_rv,_rw,_rbY,_rb8,_ra,_rl,_rK,_rm,_ro,_rk,_rW,_rd],[1,-6,9996,1290,1289,329,4998,1458,_wl,649,7403,_wk,649]⟩,⟨[_r9,_rv,_r8,_rbE,_ra,_rK,_rm,_ro,_rk,_rW,_rC,_rd],[1,-6,1,4998,329,1458,_wl,219,9123,_wk,4568,219]⟩,⟨[_rw,_r0,(_t _v3 (_k 0)),_r1,_rl,_re,_ro,_rd],[2,1,3,7,1,3,1,1]⟩,⟨[_r9,_rv,_rw,_r8,_rcj,_ra,_rl,_rK,_rm,_rk,_rW,_rf],[1,-6,8698,658,657,329,4349,1458,_wl,_wa,_wk,649]⟩,⟨[_r9,_rv,_rbY,_ra,_rK,_rm,_re,_ro,_ru,_rW,_rf,_rd],[7,-42,27372,2303,10206,10227,27365,10657,41100,13629,34986,10657]⟩,⟨[_r9,_rv,_rw,_rb7,_rb,_ra,_rl,_rm,_rJ,_r3,_rk,_rf],[1,-24,8698,657,658,329,4349,_wl,489,_wk,_wa,649]⟩,⟨[_r9,_rv,_ra,_rm,_rJ,_re,_ro,_rx,_rbl,_rk,_rf,_rd],[1,-2645,329,_wl,489,4567,219,_wk,2621,4556,4998,219]⟩,⟨[_r9,_rv,_rb7,_ra,_rB,_rT,_re,_rx,_rk,_rf,_rC],[1,-3912,657,329,489,_wl,1289,_wk,8710,4998,2402]⟩,⟨[_r9,_rv,_rw,_rb7,_rb,_ra,_rl,_rK,_rm,_rk,_rW,_rf],[1,-6,8698,657,658,329,4349,1458,_wl,_wa,_wk,649]⟩,⟨[_r9,_rv,_rb7,_rO,_rcf,_ra,_rl,_rm,_rJ,_re,_rx,_rf],[1,-24,657,4804,8710,329,2402,_wl,489,1289,_wk,2596]⟩,⟨[_r9,_rv,_rb7,_rcf,_ra,_rB,_rT,_re,_rx,_ru,_rf],[1,-3912,657,8710,329,489,_wl,1289,_wk,2402,4998]⟩,⟨[_r9,_rv,_rO,_rcf,_rb,_ra,_rl,_rK,_rm,_ro,_rW,_rf,_rd],[1,-6,9136,9123,1,329,4568,1458,_wl,219,_wk,430,219]⟩,⟨[_rO,(_l (_k 1) _v4),(_t _v3 (_k 3)),_rl,_rn,_re,_ro,_rd],[2,8,3,1,1,3,1,1]⟩,⟨[_r9,_rv,_rO,_rco,_rb,_ra,_rl,_rn,_rm,_rJ,_r3,_rf],[1,-24,8698,657,658,329,4349,_wa,_wl,489,_wk,10648]⟩,⟨[_r9,_rv,_ra,_rn,_rB,_rT,_re,_ro,_rx,_ru,_rf,_rd],[1,-3912,329,7177,489,_wl,1946,219,_wk,2621,12175,219]⟩,⟨[_r9,_rv,_rO,_rco,_rb,_ra,_rl,_rK,_rm,_re,_rW,_rf],[1,-6,8698,657,10657,329,4349,1458,_wl,_wa,_wk,649]⟩,⟨[_r9,_rv,_ra,_rA,_rn,_re,_rZ,_rx,_rbj,_rf,_rd,_rq,_rc],[5,-19875,1645,10866,17538,17593,4147,9735,7863,42528,3716,7863,7305]⟩,⟨[_r9,_rv,_ra,_rA,_rn,_re,_ro,_rx,_rbd,_rf,_rd,_rc],[1,-1354,329,4270,4556,4567,219,_wk,2621,9554,219,_wl]⟩,⟨[_r9,_rv,_ra,_rg,_rn,_rm,_rB,_re,_rr,_rM,_rf,_rd,_rq],[6,-43462,1974,11682,9940,8766,11276,10006,10012,8041,39928,1971,10012]⟩,⟨[_r9,_rv,_ra,_rA,_rn,_rp,_re,_rr,_rM,_rf,_rd,_rq,_rc],[6,-10040,1974,2510,9940,11682,10006,10012,8041,39928,1971,10012,8766]⟩,⟨[_r9,_rv,_ra,_rg,_rA,_rE,_re,_rr,_rk,_rf,_rd,_rq,_rc],[5,-1312,1645,9735,12813,8041,13699,13704,13644,24990,5663,13704,7305]⟩,⟨[_r9,_rv,_rb,_ra,_rg,_rA,_rE,_re,_rr,_rbm,_rf,_rd,_rc],[5,-1312,13644,1645,9735,12813,8041,27343,13704,13704,24990,5663,7305]⟩,⟨[_r9,_rv,_rb,_ra,_rg,_rm,_rbk,_re,_rr,_rM,_rf,_rq,_rc],[3,-6406,3656,987,5841,1373,1971,7345,3692,5663,14994,3692,3010]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1320 _v3) (_m 8686 _v0)) (_m (-9999) _v1)) (_m (-5906) _v2)) (_m 1321 _v5)) (_m (-9999) _v4)) (_m 3938 _v8)) (_m 1 (_k 0))) (_m 2954 _v7)) (_m 661 _v6)) (_m 0 _v11)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1320 _v3) (_m 8686 _v0)) (_m (-9999) _v1)) (_m (-5906) _v2)) (_m 1321 _v5)) (_m (-9999) _v4)) (_m 3938 _v8)) (_m 1 (_k 0))) (_m 2954 _v7)) (_m 661 _v6)))],[1,1]⟩]
private theorem _H23:FQ.allOkW 0 _L23=true:=by decide +kernel
private theorem _c23 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L23 i).rs:=FQ.applyCW e 0 _L23 _H23 i
private abbrev _L24:List FQ.C:=[⟨[_rbH,_rH,_ra,_rh,_rP,_re,_rL,_rp,_rf,_rQ,_rd,_rc],[5,-43430,3305,29530,44744,44739,43430,19690,49995,47402,1314,14770]⟩,⟨[_rbH,_rH,_rb,_ra,_rh,_rV,_re,_rL,_rp,_rf,_rd,_rc],[1,-8686,8240,661,5906,9126,8239,8686,3938,_wa,440,2954]⟩,⟨[_rbH,_rH,_rb,_ra,_rh,_rs,_re,_rz,_rp,_rf,_rC,_rc],[1,-1320,10000,661,5906,1320,_wa,1320,3938,_wa,8686,2954]⟩,⟨[_rbH,_rb,_ra,_rh,_ru,_re,_ro,_rp,_rf,_rd,_rc],[1,8240,661,5906,9126,8239,440,3938,_wa,440,2954]⟩,⟨[_rbH,_rw,_rb,_ra,_rl,_rh,_rk,_rX,_ro,_rp,_rd,_rc],[1,19998,1,661,_wa,5906,8239,873,440,3938,440,2954]⟩,⟨[_rbH,_r1,_ra,_rh,_rY,_re,_rZ,_rp,_rf,_rd,_rc],[1,23701,661,5906,13689,13688,8686,3938,_wa,5003,2954]⟩,⟨[_rbH,_rw,_rb,_ra,_rl,_rh,_rk,_rD,_ro,_rp,_rd,_rc],[2,39996,2621,1322,19998,11812,19970,2619,2626,7876,7,5908]⟩,⟨[_rbH,_rb,_ra,_rh,_ru,_rD,_re,_ro,_rp,_rf,_rc],[1,11320,661,5906,10006,1320,_wa,1320,3938,_wa,2954]⟩,⟨[_rbH,_rH,_ra,_rg,_rh,_rP,_re,_rL,_rf,_rQ,_rd,_rc],[5,-23740,3305,19690,29530,44744,44739,43430,49995,47402,1314,14770]⟩,⟨[_rbH,_rH,_rb,_ra,_rg,_rh,_rV,_re,_rL,_rf,_rd,_rc],[1,-4748,8240,661,3938,5906,9126,8239,8686,_wa,440,2954]⟩,⟨[_rbH,_rH,_rb,_ra,_rh,_rs,_re,_rp,_rz,_rf,_rC,_rc],[1,-1320,10000,661,5906,1320,_wa,3938,1320,_wa,8686,2954]⟩,⟨[_rbH,_rH,_rb,_ra,_rg,_rh,_rs,_rk,_ru,_rG,_rf,_rc],[1,-22,1,661,3938,5906,1320,_wa,8686,1320,_wa,2954]⟩,⟨[_rbH,_rH,_rb,_ra,_rg,_rh,_ru,_rD,_re,_rG,_rf,_rc],[1,-22,11320,661,3938,5906,10006,1320,_wa,1320,_wa,2954]⟩,⟨[_rbH,_rH,_rw,_rb,_ra,_rg,_rl,_rh,_rs,_rk,_rX,_rG,_rc],[1,-22,19998,1,661,3938,_wa,5906,1320,_wa,1313,1320,2954]⟩,⟨[_rbH,_rH,_ra,_rg,_rh,_rs,_rk,_rY,_re,_rG,_rf,_rc],[1,-22,661,3938,5906,10006,1314,8686,8685,1320,_wa,2954]⟩,⟨[_rbH,_rH,_rw,_rb,_ra,_rg,_rl,_rh,_rs,_rk,_rD,_rG,_rc],[1,-22,19998,1314,661,3938,_wa,5906,7,_wa,1313,1320,2954]⟩,⟨[_rbH,_rH,_rb,_rg,_rh,_rs,_rk,_ru,_rF,_rz,_rf,_rc],[1,-26,1,3938,5906,1320,_wa,8686,661,1320,_wa,2954]⟩,⟨[_rbH,_rH,_rb,_rg,_rh,_ru,_rD,_re,_rF,_rz,_rf,_rc],[1,-26,11320,3938,5906,10006,1320,_wa,661,1320,_wa,2954]⟩,⟨[_rbH,_rH,_rw,_rb,_rg,_rl,_rh,_rs,_rk,_rX,_rF,_rz,_rc],[1,-26,19998,1,3938,_wa,5906,1320,_wa,1313,661,1320,2954]⟩,⟨[_rbH,_rH,_rg,_rh,_rs,_rk,_rY,_re,_rF,_rz,_rf,_rc],[1,-26,3938,5906,10006,1314,8686,8685,661,1320,_wa,2954]⟩,⟨[_rbH,_rH,_rw,_rb,_rg,_rl,_rh,_rs,_rk,_rD,_rF,_rz,_rc],[1,-26,19998,1314,3938,_wa,5906,7,_wa,1313,661,1320,2954]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1320 _v3) (_m 8686 _v0)) (_m (-9999) _v1)) (_m (-5906) _v2)) (_m 1321 _v5)) (_m (-9999) _v4)) (_m 3938 _v8)) (_m 1 _v1)) (_m 2954 _v7)) (_m 661 _v6)) (_m 0 _v11)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1320 _v3) (_m 8686 _v0)) (_m (-9999) _v1)) (_m (-5906) _v2)) (_m 1321 _v5)) (_m (-9999) _v4)) (_m 3938 _v8)) (_m 1 _v1)) (_m 2954 _v7)) (_m 661 _v6)))],[1,1]⟩,⟨[_rbb,_rH,_rb,_ra,_rg,_rA,_re,_rbi,_rf,_rQ,_rc],[1,-7182,10000,661,3938,2780,_wa,8686,_wc,1320,2954]⟩,⟨[_rbb,_rH,_rw,_rb,_ra,_rl,_rm,_rJ,_ro,_r3,_rk,_rf,_rd],[1,-16,18252,1,661,9126,2954,986,440,3938,8239,872,440]⟩,⟨[_rbb,_rH,_rb,_ra,_rm,_rJ,_re,_ro,_r3,_ru,_rf,_rd],[1,-16,8240,661,2954,986,8239,440,3938,9126,_wc,440]⟩,⟨[_rbb,_rH,_r1,_ra,_rm,_rJ,_re,_ro,_rx,_rbl,_rf,_rd],[1,-5204,886,661,2954,986,9125,440,3938,5188,_wc,440]⟩,⟨[_rbb,_rH,_rb,_ra,_rT,_re,_ro,_rx,_rB,_rf,_rC,_rd],[1,-7888,4302,661,2954,8239,440,3938,986,_wc,5188,440]⟩,⟨[_rbb,_rH,_rw,_rbY,_ra,_rl,_rm,_rJ,_ro,_r3,_rk,_rf,_rd],[3,-48,54758,3,1983,27379,8862,2958,1321,11814,24713,2615,1321]⟩,⟨[_rbb,_rH,_rbY,_ra,_rm,_rJ,_re,_ro,_r3,_ru,_rf,_rd],[7,-112,24720,4627,20678,6902,24713,11320,27566,72122,69986,11320]⟩,⟨[_rbb,_rH,_rbY,_ra,_rB,_rT,_re,_ro,_rx,_rf,_rC,_rd],[7,-55216,12906,4627,6902,20678,40465,7382,27566,69986,40618,7382]⟩,⟨[_rbb,_rH,_rw,_rbY,_rb8,_ra,_rl,_rK,_rm,_ro,_rk,_rW,_rd],[1,-4,19996,2616,2615,661,_wc,2952,2954,1312,4751,3938,1312]⟩,⟨[_rbb,_rH,_r8,_rbE,_ra,_rK,_rm,_ro,_rk,_rW,_rC,_rd],[1,-4,1,_wc,661,2952,2954,440,8239,3938,9126,440]⟩]
private theorem _H24:FQ.allOkW 0 _L24=true:=by decide +kernel
private theorem _c24 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L24 i).rs:=FQ.applyCW e 0 _L24 _H24 i
private abbrev _L25:List FQ.C:=[⟨[_rbb,_rH,_rw,_r8,_rcj,_ra,_rl,_rK,_rm,_rk,_rW,_rf],[1,-4,17372,1321,1320,661,8686,2952,2954,_wa,3938,1312]⟩,⟨[_rbb,_rH,_rbY,_ra,_rK,_rm,_re,_ro,_ru,_rW,_rf,_rd],[7,-28,24720,4627,20664,20678,24713,11320,72122,27566,69986,11320]⟩,⟨[_rbb,_rH,_rw,_rb7,_rb,_ra,_rl,_rm,_rJ,_r3,_rk,_rf],[1,-16,17372,1320,1321,661,8686,2954,986,3938,_wa,1312]⟩,⟨[_rbb,_rH,_rb,_ra,_rn,_rm,_rJ,_ro,_r3,_ru,_rf,_rd],[1,-16,1,661,8239,2954,986,440,3938,9126,18237,440]⟩,⟨[_rbb,_rH,_rb7,_ra,_rm,_rJ,_re,_ro,_rx,_rbl,_rf,_rd],[4,-20373,1329,2644,11816,3944,34728,1317,15752,20309,39992,1317]⟩,⟨[_rbb,_rH,_rb,_ra,_rB,_rT,_re,_ro,_rx,_rf,_rC,_rd],[1,-7888,4302,661,986,2954,8239,440,3938,_wc,5188,440]⟩,⟨[_rbb,_rH,_rw,_rb7,_rb,_ra,_rl,_rK,_rm,_rk,_rW,_rf],[1,-4,17372,1320,1321,661,8686,2952,2954,_wa,3938,1312]⟩,⟨[_rbb,_rH,_rb,_ra,_rK,_rm,_re,_ro,_ru,_rW,_rf,_rd],[1,-4,8240,661,2952,2954,8239,440,9126,3938,_wc,440]⟩,⟨[_rbb,_rH,_r1,_ra,_rA,_re,_rZ,_rx,_rbj,_rf,_rd,_rq,_rc],[5,-38460,14806,3305,21288,35249,8176,19690,15564,49990,7388,15564,14770]⟩,⟨[_rbb,_rH,_r1,_ra,_rA,_re,_ro,_rx,_rbd,_rf,_rd,_rc],[1,-2504,886,661,8408,9125,440,3938,5188,_wc,440,2954]⟩,⟨[_rbb,_rH,_ra,_rg,_rm,_rB,_re,_rr,_rM,_rS,_rf,_rd,_rq],[3,-41986,1983,11814,8862,11156,14009,14012,2017,2003,25988,1980,14012]⟩,⟨[_rbb,_rH,_ra,_rA,_rp,_re,_rr,_rM,_rS,_rf,_rd,_rq,_rc],[3,-9176,1983,2294,11814,14009,14012,2017,2003,25988,1980,14012,8862]⟩,⟨[_rbb,_rH,_r1,_ra,_rg,_rm,_rE,_re,_rB,_rr,_rf,_rd,_rq],[5,-160938,22682,3305,19690,14770,16052,27373,39996,27378,49990,11326,27378]⟩,⟨[_rbb,_rch,_ra,_rl,_re,_rp,_rr,_rM,_rS,_rf,_rd,_rq,_rc],[2,4588,1322,2294,7810,7876,7812,1727,953,15796,1320,7812,5908]⟩,⟨[_rbb,_rH,_r1,_ra,_rg,_rA,_re,_rba,_rr,_rf,_rd,_rq,_rc],[5,-65162,22682,3305,19690,25226,27373,16052,27378,49990,11326,27378,14770]⟩,⟨[_rbb,_rH,_r1,_ra,_rg,_rB,_rm,_rE,_re,_rr,_rf,_rd,_rq],[5,-160938,22682,3305,19690,39996,14770,16052,27373,27378,49990,11326,27378]⟩,⟨[_rbb,_rH,_rch,_ra,_rg,_rl,_rK,_rm,_rbe,_rr,_rk,_rf,_rd,_rq],[3,76072,54746,1983,11814,27373,8850,8862,1318,3,24713,2621,1321,3]⟩,⟨[_rbb,_rch,_r1,_ra,_rg,_rl,_rA,_rE,_re,_rr,_rbm,_rf,_rd,_rc],[7,954,31087,4627,27566,477,34744,22282,38036,38043,38043,69509,15761,20678]⟩,⟨[_rbb,_rH,_ra,_rg,_rm,_rbk,_re,_rr,_rM,_rS,_rf,_rq,_rc],[3,-11882,1983,11814,2986,3960,11897,11900,4525,2267,25460,11900,5876]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 712 _v3) (_m 4531 _v0)) (_m (-5237) _v1)) (_m (-3066) _v2)) (_m 713 _v5)) (_m (-9999) _v4)) (_m 2045 _v8)) (_m 712 (_k 0))) (_m 1535 _v7)) (_m 357 _v6)) (_m 0 _v11)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 712 _v3) (_m 4531 _v0)) (_m (-5237) _v1)) (_m (-3066) _v2)) (_m 713 _v5)) (_m (-9999) _v4)) (_m 2045 _v8)) (_m 712 (_k 0))) (_m 1535 _v7)) (_m 357 _v6)))],[1,1]⟩,⟨[_rbf,_ry,_ra,_rh,_rP,_re,_rL,_rp,_rf,_rQ,_rd,_rc],[5,-22655,1785,15330,28124,28119,22655,10225,26185,15277,5469,7675]⟩,⟨[_rbf,_ry,_rb,_ra,_rh,_rV,_re,_rL,_rp,_rf,_rd,_rc],[3,-13593,27152,1071,9198,14305,27149,13593,6135,15711,712,4605]⟩,⟨[_rbf,_ry,_rb,_ra,_rh,_rs,_rk,_ru,_rz,_rp,_rf,_rc],[1,-712,1,357,3066,712,_wa,4531,712,_wu,5237,1535]⟩,⟨[_rbf,_ry,_rb,_ra,_rh,_ru,_rD,_re,_rz,_rp,_rf,_rc],[1,-712,10712,357,3066,5243,712,_wa,712,_wu,5237,1535]⟩,⟨[_rbf,_ry,_rw,_rb,_ra,_rl,_rh,_rs,_rk,_rX,_rz,_rp,_rc],[1,-712,10474,1,357,5237,3066,712,_wa,706,712,_wu,1535]⟩,⟨[_rbf,_ry,_ra,_rh,_rs,_rk,_rY,_re,_rz,_rp,_rf,_rc],[1,-712,357,3066,5243,5469,4531,4530,712,_wu,5237,1535]⟩,⟨[_rbf,_ry,_rw,_rb,_ra,_rl,_rh,_rs,_rk,_rD,_rz,_rp,_rc],[1,-712,10474,707,357,5237,3066,6,_wa,706,712,_wu,1535]⟩,⟨[_rbf,_rb,_ra,_rh,_rk,_ru,_ro,_rp,_rf,_rd,_rc],[3,3,1071,9198,27149,14305,712,6135,15711,712,4605]⟩,⟨[_rbf,_rO,_rb,_ra,_rl,_rh,_ru,_rD,_re,_ro,_rp,_rc],[1,10474,10712,357,5237,3066,6,712,_wa,712,_wu,1535]⟩,⟨[_rbf,_rw,_rb,_ra,_rl,_rh,_rk,_rX,_ro,_rp,_rd,_rc],[3,31422,3,1071,15711,9198,27149,1406,712,6135,712,4605]⟩,⟨[_rbf,_r1,_ra,_rh,_rY,_re,_rZ,_rp,_rf,_rd,_rc],[2,15277,714,6132,14305,14303,9062,4090,10474,5243,3070]⟩,⟨[_rbf,_rw,_rb,_ra,_rl,_rh,_rk,_rD,_ro,_rp,_rd,_rc],[1,10474,704,357,5237,3066,9987,703,706,_wu,3,1535]⟩]
private theorem _H25:FQ.allOkW 0 _L25=true:=by decide +kernel
private theorem _c25 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L25 i).rs:=FQ.applyCW e 0 _L25 _H25 i
private abbrev _L26:List FQ.C:=[⟨[_rbf,_rO,_rb,_ra,_rl,_rh,_rD,_re,_ro,_rp,_rd,_rc],[1,10474,10691,357,5237,3066,703,9987,706,_wu,3,1535]⟩,⟨[_rbf,_ry,_ra,_rg,_rh,_rP,_re,_rL,_rf,_rQ,_rd,_rc],[5,-12430,1785,10225,15330,28124,28119,22655,26185,15277,5469,7675]⟩,⟨[_rbf,_ry,_rb,_ra,_rg,_rh,_rV,_re,_rL,_rf,_rd,_rc],[3,-7458,27152,1071,6135,9198,14305,27149,13593,15711,712,4605]⟩,⟨[_rbf,_ry,_rb,_ra,_rh,_rs,_rk,_rp,_rz,_rf,_rC,_rc],[1,-712,1,357,3066,712,_wa,_wu,712,5237,4531,1535]⟩,⟨[_rbf,_ry,_rb,_ra,_rh,_ru,_rD,_re,_rp,_rz,_rf,_rc],[1,-712,10712,357,3066,5243,712,_wa,_wu,712,5237,1535]⟩,⟨[_rbf,_ry,_rb,_ra,_rg,_rh,_rs,_rk,_ru,_rG,_rf,_rc],[1,-91,1,357,_wu,3066,712,_wa,4531,712,5237,1535]⟩,⟨[_rbf,_ry,_rO,_rb,_ra,_rg,_rl,_rh,_ru,_rD,_re,_rG,_rc],[1,-91,10474,10712,357,_wu,5237,3066,6,712,_wa,712,1535]⟩,⟨[_rbf,_ry,_rw,_rb,_ra,_rg,_rl,_rh,_rs,_rk,_rX,_rG,_rc],[1,-91,10474,1,357,_wu,5237,3066,712,_wa,706,712,1535]⟩,⟨[_rbf,_ry,_ra,_rg,_rh,_rs,_rk,_rY,_re,_rG,_rf,_rc],[1,-91,357,_wu,3066,5243,5469,4531,4530,712,5237,1535]⟩,⟨[_rbf,_ry,_rw,_rb,_ra,_rg,_rl,_rh,_rs,_rk,_rD,_rG,_rc],[1,-91,10474,707,357,_wu,5237,3066,6,_wa,706,712,1535]⟩,⟨[_rbf,_ry,_rb,_rg,_rh,_rs,_rk,_ru,_rF,_rz,_rf,_rc],[1,-95,1,_wu,3066,712,_wa,4531,357,712,5237,1535]⟩,⟨[_rbf,_ry,_rO,_rb,_rg,_rl,_rh,_ru,_rD,_re,_rF,_rz,_rc],[1,-95,10474,10712,_wu,5237,3066,6,712,_wa,357,712,1535]⟩,⟨[_rbf,_ry,_rw,_rb,_rg,_rl,_rh,_rs,_rk,_rX,_rF,_rz,_rc],[1,-95,10474,1,_wu,5237,3066,712,_wa,706,357,712,1535]⟩,⟨[_rbf,_ry,_rg,_rh,_rs,_rk,_rY,_re,_rF,_rz,_rf,_rc],[1,-95,_wu,3066,5243,5469,4531,4530,357,712,5237,1535]⟩,⟨[_rbf,_ry,_rw,_rb,_rg,_rl,_rh,_rs,_rk,_rD,_rF,_rz,_rc],[1,-95,10474,707,_wu,5237,3066,6,_wa,706,357,712,1535]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 712 _v3) (_m 4531 _v0)) (_m (-5237) _v1)) (_m (-3066) _v2)) (_m 713 _v5)) (_m (-9999) _v4)) (_m 2045 _v8)) (_m 712 _v1)) (_m 1535 _v7)) (_m 357 _v6)) (_m 0 _v11)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 712 _v3) (_m 4531 _v0)) (_m (-5237) _v1)) (_m (-3066) _v2)) (_m 713 _v5)) (_m (-9999) _v4)) (_m 2045 _v8)) (_m 712 _v1)) (_m 1535 _v7)) (_m 357 _v6)))],[1,1]⟩,⟨[_rbc,_ry,_rb,_ra,_rg,_rA,_re,_rbi,_rf,_rQ,_rc],[1,-3815,10000,357,_wu,1465,_wa,4531,4525,712,1535]⟩,⟨[_rbc,_ry,_rw,_ra,_rl,_rm,_rJ,_ro,_rx,_r3,_rk,_rC,_rd],[3,-84,27150,1071,13575,4605,1542,712,3,6132,27149,727,712]⟩,⟨[_rbc,_ry,_rO,_rb,_ra,_rl,_rn,_rm,_rJ,_re,_ro,_r3,_rd],[3,-84,28610,26422,1071,14305,730,4605,1542,26419,712,6135,712]⟩,⟨[_rbc,_ry,_ra,_rn,_rm,_rJ,_re,_ro,_rx,_rbl,_rf,_rd],[3,-8254,1071,12847,4605,1542,14302,712,6135,8170,26422,712]⟩,⟨[_rbc,_ry,_rb,_ra,_rT,_re,_ro,_rx,_rB,_rf,_rC,_rd],[3,-12336,21017,1071,4605,27149,712,6135,1542,13575,8170,712]⟩,⟨[_rbc,_ry,_ra,_rm,_rJ,_re,_ro,_rx,_rbl,_rk,_rf,_rd],[3,-8254,1071,4605,1542,14302,712,6135,8170,12847,13575,712]⟩,⟨[_rbc,_ry,_ra,_rB,_rT,_re,_ro,_rx,_rk,_rf,_rC,_rd],[3,-12336,1071,1542,4605,6132,712,6135,21017,13575,8170,712]⟩,⟨[_rbc,_ry,_rw,_rb,_ra,_rl,_rK,_rm,_ro,_rk,_rW,_rC,_rd],[3,-18,27150,3,1071,13575,4593,4605,712,27149,6135,730,712]⟩,⟨[_rbc,_ry,_ra,_rn,_rB,_rT,_re,_ro,_rx,_ru,_rf,_rd],[3,-12336,1071,21017,1542,4605,6132,712,6135,8170,34592,712]⟩,⟨[_rbc,_ry,_rO,_rb,_ra,_rl,_rn,_rK,_rm,_re,_ro,_rW,_rd],[3,-18,28610,26422,1071,14305,730,4593,4605,26419,712,6135,712]⟩,⟨[_rbc,_ry,_ra,_rA,_rn,_re,_rZ,_rx,_rbj,_rf,_rd,_rq,_rc],[1,-4086,357,2247,3193,3678,852,_wu,1634,7718,782,1634,1535]⟩,⟨[_rbc,_ry,(_t _v12 (_k 8)),_ra,_rU,_rA,_re,_ro,_rx,_rbd,_rf,_rd,_rc],[3,-29782,25694,1071,12847,38971,27149,712,6135,21017,26422,712,4605]⟩,⟨[_rbc,_ry,(_l (_k 8) _v12),_rb,_ra,_rl,_rm,_re,_ro,_rx,_rf,_rd,_rc],[3,12252,16340,21017,1071,8170,3063,27149,712,6135,5405,712,1542]⟩,⟨[_rbc,_ry,_ra,_rg,_rn,_rm,_rB,_re,_rr,_rM,_rf,_rd,_rq],[3,-22589,1071,6135,3785,4605,5893,5240,5243,4175,17360,1068,5243]⟩,⟨[_rbc,_ry,_ra,_rA,_rn,_rp,_re,_rr,_rM,_rf,_rd,_rq,_rc],[3,-5152,1071,1288,3785,6135,5240,5243,4175,17360,1068,5243,4605]⟩,⟨[_rbc,_ry,_rb,_ra,_rg,_rm,_rE,_re,_rB,_rr,_rf,_rd,_rq],[1,-16993,2375,357,_wu,1535,1670,5235,4191,2861,4525,1191,2861]⟩]
private theorem _H26:FQ.allOkW 0 _L26=true:=by decide +kernel
private theorem _c26 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L26 i).rs:=FQ.applyCW e 0 _L26 _H26 i
private abbrev _L27:List FQ.C:=[⟨[_rbc,_rb4,_ra,_rl,_rn,_re,_rp,_rr,_rM,_rf,_rd,_rq,_rc],[1,1288,357,644,2335,1532,_wu,1533,1177,6216,356,1533,1535]⟩,⟨[_rbc,_ry,_rb,_ra,_rg,_rA,_re,_rba,_rr,_rf,_rd,_rq,_rc],[1,-6909,2375,357,_wu,2656,5235,1670,2861,4525,1191,2861,1535]⟩,⟨[_rbc,_ry,_ra,_rg,_rB,_rm,_rE,_re,_rr,_rk,_rf,_rd,_rq],[1,-16993,357,_wu,4191,1535,1670,2860,2861,2375,4525,1191,2861]⟩,⟨[_rbc,_ry,_rb4,_rb8,_ra,_rg,_rl,_rK,_rm,_rbe,_rr,_rk,_rd,_rq],[1,12441,9050,145,357,_wu,4525,1239,1535,140,146,8855,286,146]⟩,⟨[_rbc,_ry,_rb8,_rcb,_ra,_rg,_rU,_rA,_rE,_rr,_rbm,_rf,_rd,_rc],[4,-74206,27145,52350,1428,8180,26175,42034,17150,27149,27149,44275,_wa,6140]⟩,⟨[_rbc,_ry,_rb,_ra,_rg,_rB,_rm,_rE,_re,_rr,_rbm,_rf,_rd],[1,-16993,2375,357,_wu,4191,1535,1670,5235,2861,2861,4525,1191]⟩,⟨[_rbc,_ry,_rce,_rb,_ra,_rg,_rl,_rn,_rK,_rm,_re,_rbe,_rck,_rcl],[1,16445,11910,9282,357,_wu,5955,1430,2955,1535,8569,712,712,712]⟩,⟨[_rbc,_ry,_r8,_ra,_rg,_rm,_rE,_re,_rB,_rr,_rf,_rd,_rq],[1,-16993,2375,357,_wu,1535,1670,5235,4191,2861,4525,1191,2861]⟩,⟨[_rbc,_ry,_rb4,_r8,_ra,_rl,_rE,_re,_rp,_rr,_rf,_rd,_rq,_rc],[3,11770,13280,16421,1071,6640,2354,21017,6135,4599,6935,2245,4599,4605]⟩,⟨[_rbc,_ry,_r8,_ra,_rg,_rA,_re,_rba,_rr,_rf,_rd,_rq,_rc],[1,-6909,2375,357,_wu,2656,5235,1670,2861,4525,1191,2861,1535]⟩,⟨[_ry,_rb4,(_t _v3 (_k 20)),_r1,_rl,_re,_rbe,_rR,_rd],[-5,2,3,7,1,3,1,1,1]⟩,⟨[_rbc,_ry,_r8,_ra,_rg,_rB,_rm,_rE,_re,_rr,_rf,_rd,_rq],[1,-16993,2375,357,_wu,4191,1535,1670,5235,2861,4525,1191,2861]⟩,⟨[_rbc,_ry,_rb4,_r8,(_l (_k 20) _v3),_ra,_rg,_rl,_rK,_rm,_rE,_re,_rr,_rq],[1,14300,9050,10712,715,357,_wu,4525,1525,1535,3,_wa,3,3]⟩,⟨[_rbc,_ry,_rb,_ra,_rg,_rm,_rbk,_re,_rr,_rM,_rf,_rq,_rc],[1,-2283,787,357,_wu,520,712,2059,1273,1985,4525,1273,1015]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 700 _v3) (_m 4482 _v0)) (_m (-5174) _v1)) (_m (-3011) _v2)) (_m 701 _v5)) (_m (-9999) _v4)) (_m 2008 _v8)) (_m 1 (_k 0))) (_m 1507 _v7)) (_m 350 _v6)) (_m 0 _v11)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 700 _v3) (_m 4482 _v0)) (_m (-5174) _v1)) (_m (-3011) _v2)) (_m 701 _v5)) (_m (-9999) _v4)) (_m 2008 _v8)) (_m 1 (_k 0))) (_m 1507 _v7)) (_m 350 _v6)))],[1,1]⟩,⟨[_rbg,_ry,_ra,_rh,_rP,_re,_rL,_rp,_rf,_rQ,_rd,_rc],[5,-22410,1750,15055,27928,27923,22410,10040,25870,14874,5518,7535]⟩,⟨[_rbg,_ry,_rb,_ra,_rh,_rV,_re,_rL,_rp,_rf,_rd,_rc],[3,-13446,27200,1050,9033,_wV,27197,13446,6024,15522,700,4521]⟩,⟨[_rbg,_ry,_rb,_ra,_rh,_rs,_rk,_ru,_rz,_rp,_rf,_rc],[1,-700,1,350,3011,700,_wa,4482,700,_wv,5174,_wr]⟩,⟨[_rbg,_ry,_rb,_ra,_rh,_ru,_rD,_re,_rz,_rp,_rf,_rc],[1,-700,10700,350,3011,5182,700,_wa,700,_wv,5174,_wr]⟩,⟨[_rbg,_ry,_rw,_rb,_ra,_rl,_rh,_rs,_rk,_rX,_rz,_rp,_rc],[1,-700,10348,1,350,5174,3011,700,_wa,692,700,_wv,_wr]⟩,⟨[_rbg,_ry,_ra,_rh,_rs,_rk,_rY,_re,_rz,_rp,_rf,_rc],[1,-700,350,3011,5182,5518,4482,4481,700,_wv,5174,_wr]⟩,⟨[_rbg,_ry,_rw,_rb,_ra,_rl,_rh,_rs,_rk,_rD,_rz,_rp,_rc],[1,-700,10348,693,350,5174,3011,8,_wa,692,700,_wv,_wr]⟩,⟨[_rbg,_rb,_ra,_rh,_rk,_ru,_ro,_rp,_rf,_rd,_rc],[3,3,1050,9033,27197,_wV,700,6024,15522,700,4521]⟩,⟨[_rbg,_rO,_rb,_ra,_rl,_rh,_ru,_rD,_re,_ro,_rp,_rc],[1,10348,10700,350,5174,3011,8,700,_wa,700,_wv,_wr]⟩,⟨[_rbg,_rw,_rb,_ra,_rl,_rh,_rk,_rX,_ro,_rp,_rd,_rc],[3,31044,3,1050,15522,9033,27197,1376,700,6024,700,4521]⟩,⟨[_rbg,_r1,_ra,_rh,_rY,_re,_rZ,_rp,_rf,_rd,_rc],[1,7437,350,3011,7073,7072,4482,_wv,5174,2591,_wr]⟩,⟨[_rbg,_rw,_rb,_ra,_rl,_rh,_rk,_rD,_ro,_rp,_rd,_rc],[1,10348,689,350,5174,3011,9983,688,692,_wv,4,_wr]⟩,⟨[_rbg,_rO,_rb,_ra,_rl,_rh,_rD,_re,_ro,_rp,_rd,_rc],[1,10348,10672,350,5174,3011,688,9983,692,_wv,4,_wr]⟩,⟨[_rbg,_ry,_ra,_rg,_rh,_rP,_re,_rL,_rf,_rQ,_rd,_rc],[5,-12370,1750,10040,15055,27928,27923,22410,25870,14874,5518,7535]⟩,⟨[_rbg,_ry,_rb,_ra,_rg,_rh,_rV,_re,_rL,_rf,_rd,_rc],[3,-7422,27200,1050,6024,9033,_wV,27197,13446,15522,700,4521]⟩,⟨[_rbg,_ry,_rb,_ra,_rh,_rs,_rk,_rp,_rz,_rf,_rC,_rc],[1,-700,1,350,3011,700,_wa,_wv,700,5174,4482,_wr]⟩,⟨[_rbg,_ry,_rb,_ra,_rh,_ru,_rD,_re,_rp,_rz,_rf,_rc],[1,-700,10700,350,3011,5182,700,_wa,_wv,700,5174,_wr]⟩]
private theorem _H27:FQ.allOkW 0 _L27=true:=by decide +kernel
private theorem _c27 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L27 i).rs:=FQ.applyCW e 0 _L27 _H27 i
private abbrev _L28:List FQ.C:=[⟨[_rbg,_ry,_rb,_ra,_rg,_rh,_rs,_rk,_ru,_rG,_rf,_rc],[1,-92,1,350,_wv,3011,700,_wa,4482,700,5174,_wr]⟩,⟨[_rbg,_ry,_rO,_rb,_ra,_rg,_rl,_rh,_ru,_rD,_re,_rG,_rc],[1,-92,10348,10700,350,_wv,5174,3011,8,700,_wa,700,_wr]⟩,⟨[_rbg,_ry,_rw,_rb,_ra,_rg,_rl,_rh,_rs,_rk,_rX,_rG,_rc],[1,-92,10348,1,350,_wv,5174,3011,700,_wa,692,700,_wr]⟩,⟨[_rbg,_ry,_ra,_rg,_rh,_rs,_rk,_rY,_re,_rG,_rf,_rc],[1,-92,350,_wv,3011,5182,5518,4482,4481,700,5174,_wr]⟩,⟨[_rbg,_ry,_rw,_rb,_ra,_rg,_rl,_rh,_rs,_rk,_rD,_rG,_rc],[1,-92,10348,693,350,_wv,5174,3011,8,_wa,692,700,_wr]⟩,⟨[_rbg,_ry,_rb,_rg,_rh,_rs,_rk,_ru,_rF,_rz,_rf,_rc],[1,-92,1,_wv,3011,700,_wa,4482,350,700,5174,_wr]⟩,⟨[_rbg,_ry,_rO,_rb,_rg,_rl,_rh,_ru,_rD,_re,_rF,_rz,_rc],[1,-92,10348,10700,_wv,5174,3011,8,700,_wa,350,700,_wr]⟩,⟨[_rbg,_ry,_rw,_rb,_rg,_rl,_rh,_rs,_rk,_rX,_rF,_rz,_rc],[1,-92,10348,1,_wv,5174,3011,700,_wa,692,350,700,_wr]⟩,⟨[_rbg,_ry,_rg,_rh,_rs,_rk,_rY,_re,_rF,_rz,_rf,_rc],[1,-92,_wv,3011,5182,5518,4482,4481,350,700,5174,_wr]⟩,⟨[_rbg,_ry,_rw,_rb,_rg,_rl,_rh,_rs,_rk,_rD,_rF,_rz,_rc],[1,-92,10348,693,_wv,5174,3011,8,_wa,692,350,700,_wr]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 700 _v3) (_m 4482 _v0)) (_m (-5174) _v1)) (_m (-3011) _v2)) (_m 701 _v5)) (_m (-9999) _v4)) (_m 2008 _v8)) (_m 1 _v1)) (_m 1507 _v7)) (_m 350 _v6)) (_m 0 _v11)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 700 _v3) (_m 4482 _v0)) (_m (-5174) _v1)) (_m (-3011) _v2)) (_m 701 _v5)) (_m (-9999) _v4)) (_m 2008 _v8)) (_m 1 _v1)) (_m 1507 _v7)) (_m 350 _v6)))],[1,1]⟩,⟨[_r2,_ry,_rb,_ra,_rg,_rA,_re,_rbi,_rf,_rQ,_rc],[1,-3876,10000,350,_wv,1471,_wa,4482,5173,700,_wr]⟩,⟨[_r2,_ry,_rw,_rbY,_rb8,_ra,_rl,_rm,_rJ,_ro,_r3,_rk,_rd],[1,-20,10346,1373,1372,350,5173,_wr,504,691,_wv,7235,691]⟩,⟨[_r2,_ry,_r8,_rbE,_ra,_rm,_rJ,_ro,_r3,_rk,_rC,_rd],[3,-60,3,15519,1050,4521,1512,700,6024,27197,_wV,700]⟩,⟨[_r2,_ry,_rw,_r8,_rcj,_ra,_rl,_rm,_rJ,_r3,_rk,_rf],[1,-20,8964,701,700,350,4482,_wr,504,_wv,_wa,691]⟩,⟨[_r2,_ry,_rbY,_ra,_rm,_rJ,_re,_ro,_r3,_ru,_rf,_rd],[7,-140,27200,2450,10549,3528,27193,10700,14056,42074,36211,10700]⟩,⟨[_r2,_ry,_rw,_rb7,_rb,_ra,_rl,_rm,_rJ,_r3,_rk,_rf],[1,-20,8964,700,701,350,4482,_wr,504,_wv,_wa,691]⟩,⟨[_r2,_ry,_rO,_rb,_ra,_rl,_rm,_rJ,_re,_ro,_r3,_rf,_rd],[3,-60,28292,27200,1050,_wV,4521,1512,27197,700,6024,1373,700]⟩,⟨[_r2,_ry,_ra,_rn,_rm,_rJ,_re,_ro,_rx,_rbl,_rf,_rd],[3,-8182,1050,13054,4521,1512,14143,700,6024,8122,28573,700]⟩,⟨[_r2,_ry,_rb,_ra,_rT,_re,_ro,_rx,_rB,_rf,_rC,_rd],[3,-12096,21176,1050,4521,27197,700,6024,1512,15519,8122,700]⟩,⟨[(_t _v3 (_k 0)),_rw,_r0,_r1,_rl,_re,_ro,_rd],[3,2,1,7,1,3,1,1]⟩,⟨[_r2,_ry,_rcj,_rw,_r8,_ra,_rl,_rm,_rJ,_r3,_rk,_rf],[1,-20,700,8964,701,350,4482,_wr,504,_wv,_wa,691]⟩,⟨[_r2,_ry,_rbY,_ra,_rm,_rJ,_re,_ro,_rx,_rbl,_rf,_rd],[4,-13085,6527,1400,6028,2016,27560,3109,8032,13005,20692,3109]⟩,⟨[_r2,_ry,_rw,_rbY,_ra,_rl,_rB,_rT,_re,_ro,_rx,_rf,_rd],[7,-28224,52020,21176,2450,26010,3528,10549,35225,8692,14056,10201,8692]⟩,⟨[_r2,_ry,_rw,_rbY,_rb8,_ra,_rl,_rK,_rm,_ro,_rk,_rW,_rd],[1,-4,10346,1373,1372,350,5173,1504,_wr,691,7235,_wv,691]⟩,⟨[_r2,_ry,_r8,_rbE,_ra,_rK,_rm,_ro,_rk,_rW,_rC,_rd],[3,-12,3,15519,1050,4512,4521,700,27197,6024,_wV,700]⟩,⟨[_r2,_ry,_rw,_r8,_rcj,_ra,_rl,_rK,_rm,_rk,_rW,_rf],[1,-4,8964,701,700,350,4482,1504,_wr,_wa,_wv,691]⟩,⟨[_r2,_ry,_rbY,_ra,_rK,_rm,_re,_ro,_ru,_rW,_rf,_rd],[7,-28,27200,2450,10528,10549,27193,10700,42074,14056,36211,10700]⟩,⟨[_r2,_ry,_ra,_rm,_rJ,_re,_ro,_rx,_rbl,_rk,_rf,_rd],[3,-8182,1050,4521,1512,14143,700,6024,8122,13054,15519,700]⟩,⟨[_r2,_ry,_rb7,_ra,_rB,_rT,_re,_rx,_rk,_rf,_rC],[1,-4032,700,350,504,_wr,1307,_wv,8692,5173,2474]⟩,⟨[_r2,_ry,_rw,_rb7,_rb,_ra,_rl,_rK,_rm,_rk,_rW,_rf],[1,-4,8964,700,701,350,4482,1504,_wr,_wa,_wv,691]⟩,⟨[_r2,_ry,_rb7,_rO,_rcf,_ra,_rl,_rm,_rJ,_re,_rx,_rf],[1,-20,700,4948,8692,350,2474,_wr,504,1307,_wv,2699]⟩]
private theorem _H28:FQ.allOkW 0 _L28=true:=by decide +kernel
private theorem _c28 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L28 i).rs:=FQ.applyCW e 0 _L28 _H28 i
private abbrev _L29:List FQ.C:=[⟨[_r2,_ry,_rO,_rcf,_rb,_ra,_rl,_rm,_rK,_ro,_rW,_rf,_rd],[3,-12,28292,27197,3,1050,_wV,4521,4512,700,6024,1373,700]⟩,⟨[_r2,_ry,_rb7,_rcf,_ra,_rT,_re,_rx,_ru,_rW,_rf],[1,-3024,700,9196,350,_wr,803,1504,2978,504,5173]⟩,⟨[_r2,_ry,_rO,_rco,_rb,_ra,_rl,_rn,_rm,_rJ,_r3,_rf],[1,-20,8964,700,701,350,4482,_wa,_wr,504,_wv,10690]⟩,⟨[_r2,_ry,_rO,_ra,_rl,_rn,_rB,_rT,_re,_ro,_rx,_rf,_rd],[3,-12096,16244,1050,8122,21176,1512,4521,6021,700,6024,28573,700]⟩,⟨[_r2,_ry,_rO,_rco,_rb,_ra,_rl,_rK,_rm,_re,_rW,_rf],[1,-4,8964,700,10700,350,4482,1504,_wr,_wa,_wv,691]⟩,⟨[_r2,_ry,_ra,_rA,_rn,_re,_rZ,_rx,_rbj,_rf,_rd,_rq,_rc],[5,-20550,1750,11229,16342,18157,4248,10040,8122,42207,3874,8122,7535]⟩,⟨[_r2,_ry,(_t _v12 (_k 8)),_ra,_rU,_rA,_re,_ro,_rx,_rbd,_rf,_rd,_rc],[3,-30316,26108,1050,13054,39343,27197,700,6024,21176,28573,700,4521]⟩,⟨[_r2,_ry,_rb,_ra,_rm,_re,_ro,_rx,_rB,_rbd,_rf,_rd],[3,-75232,13054,1050,4521,27197,700,6024,17756,8122,15519,700]⟩,⟨[_r2,_ry,(_l (_k 8) _v12),_rb,_ra,_rl,_rm,_re,_ro,(_l (_k 0) (_s _v8 (_m 2 _v10))),_rbd,_rf,_rd],[3,19572,23780,24944,1050,11890,4521,27197,700,6024,2256,3629,700]⟩,⟨[_r2,_ry,_ra,_rg,_rn,_rm,_rB,_re,_rr,_rM,_rf,_rd,_rq],[3,-22708,1050,6024,4090,4521,5852,5179,5182,4132,19609,1050,5182]⟩,⟨[_r2,_ry,_ra,_rA,_rn,_rp,_re,_rr,_rM,_rf,_rd,_rq,_rc],[3,-5324,1050,1331,4090,6024,5179,5182,4132,19609,1050,5182,4521]⟩,⟨[_r2,_ry,_rb,_ra,_rg,_rm,_rE,_re,_rB,_rr,_rf,_rd,_rq],[5,-84676,12326,1750,10040,7535,8264,26467,20772,_wV,25865,5882,_wV]⟩,⟨[_r2,_rb4,_rb,_ra,_rl,_re,_rp,_rr,_rM,_rf,_rd,_rq,_rc],[2,2662,4945,700,1331,7954,4016,3011,2311,9015,700,3011,3014]⟩,⟨[_r2,_ry,_rb,_ra,_rg,_rA,_re,_rba,_rr,_rf,_rd,_rq,_rc],[5,-34644,12326,1750,10040,13237,26467,8264,_wV,25865,5882,_wV,7535]⟩,⟨[_r2,_ry,_ra,_rg,_rB,_rm,_rE,_re,_rr,_rk,_rf,_rd,_rq],[5,-84676,1750,10040,20772,7535,8264,14141,_wV,12326,25865,5882,_wV]⟩,⟨[_r2,_ry,_rb4,_rb,_ra,_rg,_rl,_rK,_rm,_rbe,_rk,_rf,_rd],[3,38656,28292,3,1050,6024,_wV,4512,4521,700,27197,1373,700]⟩,⟨[_r2,_ry,_rb8,_rcb,_ra,_rg,_rU,_rA,_rE,_rr,_rbm,_rf,_rd,_rc],[4,-75378,27193,52934,1400,8032,26467,42350,17198,27197,27197,47159,_wa,6028]⟩,⟨[_r2,_ry,_rb,_ra,_rg,_rB,_rm,_rE,_re,_rr,_rbm,_rf,_rd],[5,-84676,12326,1750,10040,20772,7535,8264,26467,_wV,_wV,25865,5882]⟩,⟨[_r2,_ry,_rce,_rb,_ra,_rg,_rl,_rn,_rK,_rm,_re,_rbe,_rck,_rcl],[1,16152,11764,9991,350,_wv,5882,709,2904,_wr,9290,700,700,700]⟩,⟨[_r2,_ry,_r8,_ra,_rg,_rB,_rm,_rE,_re,_rr,_rbm,_rf,_rd],[5,-84676,12326,1750,10040,20772,7535,8264,26467,_wV,_wV,25865,5882]⟩,⟨[_r2,_ry,_rb4,_r8,_ra,_rg,_rl,_rK,_rm,_re,_rbe,_rck,_rcl,_rd],[5,70834,51730,48537,1750,10040,25865,10266,7535,47159,2082,1373,1373,709]⟩,⟨[_r2,_ry,_rb,_ra,_rg,_rm,_rbk,_re,_rr,_rM,_rf,_rq,_rc],[3,-7000,2690,1050,6024,1469,2100,6469,3782,5882,15519,3782,3052]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 _v3) (_m 81565 _v0)) (_m (-81559) _v1)) (_m (-49048) _v2)) (_m 100002 _v5)) (_m (-99013) _v4)) (_m 32699 _v8)) (_m 100001 (_k 0))) (_m 24526 _v7)) (_m 5512 _v6)) (_m 1378 _v11)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 _v3) (_m 81565 _v0)) (_m (-81559) _v1)) (_m (-49048) _v2)) (_m 100002 _v5)) (_m (-99013) _v4)) (_m 32699 _v8)) (_m 100001 (_k 0))) (_m 24526 _v7)) (_m 5512 _v6)) (_m 1378 _v11)))],[1,1]⟩,⟨[_rbQ,_rI,_ri,_ra,_rh,_rP,_re,_rL,_rp,_rf,_rQ,_rd,_rc],[5,-407825,6890,27560,245240,525274,25269,407825,163495,407795,172932,117449,122630]⟩,⟨[_rbQ,_rj,_rI,_rb,_ra,_rh,_rs,_re,_rz,_rp,_rf,_rC,_rc],[1,1378,-11025,139760,5512,49048,16537,99013,11025,32699,81559,76053,24526]⟩,⟨[_rbQ,_rw,_ri,_rb,_ra,_rl,_rh,_rP,_rk,_rp,_rC,_rd,_rc],[2,326236,2756,200001,11024,163118,98096,1,198022,65398,12,1,49052]⟩,⟨[_rbQ,_rO,_ri,_rb,_ra,_rl,_rh,_rP,_re,_rZ,_rp,_rd,_rc],[2,326236,2756,397981,11024,163118,98096,19,197998,12,65398,7,49052]⟩,⟨[_rbQ,_rj,_rI,_rb,_ra,_rh,_rV,_re,_rL,_rp,_rf,_rd,_rc],[3,4134,-244695,353132,16536,147144,244696,230891,244695,98097,244677,16537,73578]⟩,⟨[_rbQ,_rw,_ri,_rb,_ra,_rl,_rh,_rV,_rk,_rp,_rC,_rd,_rc],[3,489354,4134,300003,16536,244677,147144,1,297035,98097,18,1,73578]⟩,⟨[_rbQ,_rO,_ri,_rb,_ra,_rl,_rh,_ru,_rD,_re,_ro,_rp,_rc],[1,163118,1378,199015,5512,81559,49048,7,1,99013,1,32699,24526]⟩,⟨[_rbQ,_rI,_ri,_ra,_rg,_rh,_rP,_re,_rL,_rf,_rQ,_rd,_rc],[5,-244330,6890,27560,163495,245240,525274,25269,407825,407795,172932,117449,122630]⟩,⟨[_rbQ,_rj,_rI,_rb,_ra,_rg,_rh,_rV,_re,_rL,_rf,_rd,_rc],[3,4134,-146598,353132,16536,98097,147144,244696,230891,244695,244677,16537,73578]⟩]
private theorem _H29:FQ.allOkW 0 _L29=true:=by decide +kernel
private theorem _c29 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L29 i).rs:=FQ.applyCW e 0 _L29 _H29 i
private abbrev _L30:List FQ.C:=[⟨[_rbQ,_rj,_rI,_rb,_ra,_rh,_rs,_re,_rp,_rz,_rf,_rC,_rc],[1,1378,-11025,139760,5512,49048,16537,99013,32699,11025,81559,76053,24526]⟩,⟨[_rbQ,_rj,_rI,_rb,_ra,_rg,_rh,_rs,_rk,_ru,_rG,_rf,_rc],[1,1378,-376,40747,5512,32699,49048,16537,99013,76053,11025,81559,24526]⟩,⟨[_rbQ,_rj,_rI,_rw,_rb,_ra,_rg,_rl,_rh,_rs,_rk,_rX,_rG,_rc],[1,1378,-376,163118,40747,5512,32699,81559,49048,16537,99013,5506,11025,24526]⟩,⟨[_rbQ,_rj,_rI,_ra,_rg,_rh,_rs,_rk,_rY,_re,_rG,_rf,_rc],[1,1378,-376,5512,32699,49048,92590,63707,76053,35306,11025,81559,24526]⟩,⟨[_rbQ,_rj,_rI,_rw,_rb,_ra,_rg,_rl,_rh,_rs,_rk,_rD,_rG,_rc],[1,1378,-376,163118,46253,5512,32699,81559,49048,11031,99013,5506,11025,24526]⟩,⟨[_rbQ,_rj,_rI,_rb,_ra,_rg,_rh,_ru,_rD,_re,_rG,_rf,_rc],[1,1378,-376,156297,5512,32699,49048,92590,16537,99013,11025,81559,24526]⟩,⟨[_rbQ,_rj,_rI,_rb,_rg,_rh,_rs,_rk,_ru,_rF,_rz,_rf,_rc],[1,1378,-374,40747,32699,49048,16537,99013,76053,5512,11025,81559,24526]⟩,⟨[_rbQ,_rj,_rI,_rw,_rb,_rg,_rl,_rh,_rs,_rk,_rX,_rF,_rz,_rc],[1,1378,-374,163118,40747,32699,81559,49048,16537,99013,5506,5512,11025,24526]⟩,⟨[_rbQ,_rj,_rI,_rg,_rh,_rs,_rk,_rY,_re,_rF,_rz,_rf,_rc],[1,1378,-374,32699,49048,92590,63707,76053,35306,5512,11025,81559,24526]⟩,⟨[_rbQ,_rj,_rI,_rw,_rb,_rg,_rl,_rh,_rs,_rk,_rD,_rF,_rz,_rc],[1,1378,-374,163118,46253,32699,81559,49048,11031,99013,5506,5512,11025,24526]⟩,⟨[_rbQ,_rj,_rI,_rb,_rg,_rh,_ru,_rD,_re,_rF,_rz,_rf,_rc],[1,1378,-374,156297,32699,49048,92590,16537,99013,5512,11025,81559,24526]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 _v3) (_m 81565 _v0)) (_m (-81559) _v1)) (_m (-49048) _v2)) (_m 100002 _v5)) (_m (-99013) _v4)) (_m 32699 _v8)) (_m 100001 _v1)) (_m 24526 _v7)) (_m 5512 _v6)) (_m 1378 _v11)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 _v3) (_m 81565 _v0)) (_m (-81559) _v1)) (_m (-49048) _v2)) (_m 100002 _v5)) (_m (-99013) _v4)) (_m 32699 _v8)) (_m 100001 _v1)) (_m 24526 _v7)) (_m 5512 _v6)) (_m 1378 _v11)))],[1,1]⟩,⟨[_rbh,_rj,_rI,_rb,_ra,_rg,_rA,_rn,_re,_rbi,_rQ,_rd,_rc],[1,1378,-97369,99270,5512,32699,32517,18442,58523,81565,1,5512,24526]⟩,⟨[_rbh,_rI,_ri,_rb,_ra,_rn,_rm,_rJ,_ro,_rx,_rk,_rC,_rd],[3,-60,4134,201906,16536,55326,73578,24531,1,98097,241709,146599,1]⟩,⟨[_rbh,_rI,_ri,_rb,_ra,_rn,_rm,_rJ,_re,_ro,_r3,_ru,_rd],[3,-60,4134,541712,16536,55326,73578,24531,241709,1,98097,244696,1]⟩,⟨[_rbh,_rj,_rI,_ra,_rn,_rm,_rJ,_re,_ro,_rx,_rbl,_rf,_rd],[3,4134,-146659,16536,108436,73578,24531,122455,1,98097,146599,53110,16537]⟩,⟨[_rbh,_rj,_rI,_rb,_ra,_rn,_rT,_re,_ro,_rx,_rB,_rC,_rd],[3,4134,-196248,199709,16536,55326,73578,175565,1,98097,24531,146599,16537]⟩,⟨[_rbh,_rj,_rI,_rb,_ra,_rn,_rB,_rT,_ro,_rx,_rk,_rC,_rd],[3,4134,-196248,24144,16536,55326,24531,73578,1,98097,175565,146599,16537]⟩,⟨[_rbh,_rI,_ri,_rb,_ra,_rn,_rK,_rm,_ro,_rk,_rW,_rC,_rd],[3,-6,4134,300003,16536,55326,73566,73578,1,241709,98097,244696,1]⟩,⟨[_rbh,_rI,_ri,_rb,_ra,_rn,_rm,_rJ,_re,_ro,_rx,_ru,_rd],[3,-60,4134,443615,16536,55326,73578,24531,241709,1,98097,146599,1]⟩,⟨[_rbh,_rj,_rI,_rb,_ra,_rn,_rB,_rT,_re,_ro,_rx,_ru,_rd],[3,4134,-196248,199709,16536,55326,24531,73578,175565,1,98097,146599,16537]⟩,⟨[_rbh,_rI,_ri,_rb,_ra,_rn,_rK,_rm,_ro,_ru,_rW,_rf,_rd],[3,-6,4134,300003,16536,297035,73566,73578,1,244696,98097,241709,1]⟩,⟨[_rbh,_rj,_rI,_ri,_ra,_rA,_rn,_re,_rZ,_rx,_rbj,_rd,_rq,_rc],[295,397294,-23954885,9216,1626040,12475727,5440390,5878893,5766129,9646205,8649341,4472388,8649341,7235170]⟩,⟨[_rbh,_rj,_rI,_rb,_ra,_rA,_rn,_re,_ro,_rx,_rbd,_rd,_rc],[3,4134,-97010,53110,16536,244151,55326,175565,1,98097,146599,16537,73578]⟩,⟨[_rbh,_rI,_ri,_rb,_ra,_rg,_rn,_rm,_rB,_rr,_rM,_rS,_rd,_rq],[30,-3241190,41340,2015268,165360,980970,722362,735780,895660,984762,561992,84551,15,984762]⟩,⟨[_rbh,_rI,_ri,_rb,_ra,_rA,_rn,_rp,_rr,_rM,_rS,_rd,_rq,_rc],[30,-639520,41340,2015268,165360,159880,722362,980970,984762,561992,84551,15,984762,735780]⟩,⟨[_rbh,_rj,_rI,_rca,_rbE,_ri,_ra,_rg,_rU,_rm,_rE,_rB,_rr,_rd,_rq],[124,102969,-60439266,6346654,886519,67903,683488,4054676,3173327,3041224,5314930,12904186,7972457,3069403,7972457]⟩,⟨[_rbh,_rI,_r8,_ri,_ra,_rA,_rn,_rp,_rr,_rM,_rS,_rd,_rq,_rc],[30,-639520,2015268,41340,165360,159880,722362,980970,984762,561992,84551,15,984762,735780]⟩,⟨[_rbh,_rj,_rI,_r8,_ri,_ra,_rg,_rA,_rn,_rba,_rr,_rd,_rq,_rc],[80,76587,-10399744,791703,33653,440960,2615920,3906432,1475360,2610064,3915136,1611420,3915136,1962080]⟩,⟨[_rbh,_rj,_rI,_rca,_rbE,_ri,_ra,_rg,_rU,_rB,_rm,_rE,_rr,_rd,_rq],[124,102969,-60439266,6346654,886519,67903,683488,4054676,3173327,12904186,3041224,5314930,7972457,3069403,7972457]⟩,⟨[_rbh,_rI,_r8,_rcd,_ri,_ra,_rg,_rl,_rn,_rK,_rm,_rbe,_rR,_rd],[3,686668,300003,489392,4134,16536,98097,244696,297035,73566,73578,1,2987,1]⟩,⟨[_rbh,_rj,_rI,_rca,_ri,_ra,_rg,_rU,_rm,_rE,_rB,_rr,_rf,_rd,_rq],[124,102969,-60439266,6346654,67903,683488,4054676,3173327,3041224,5314930,12904186,7972457,886519,3069403,7972457]⟩]
private theorem _H30:FQ.allOkW 0 _L30=true:=by decide +kernel
private theorem _c30 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L30 i).rs:=FQ.applyCW e 0 _L30 _H30 i
private abbrev _L31:List FQ.C:=[⟨[_rbh,_r0,_rcd,_ri,_rb,_ra,_rl,_rn,_rp,_rr,_rM,_rd,_rq,_rc],[2,51038,31976,2756,150954,11024,15988,1834,65398,49048,49047,1,49048,49052]⟩,⟨[_rbh,_rj,_rI,_ri,_rb,_ra,_rg,_rA,_rn,_rba,_rr,_rd,_rq,_rc],[80,76587,-10399744,33653,791703,440960,2615920,3906432,1475360,2610064,3915136,1611420,3915136,1962080]⟩,⟨[_rbh,_rj,_rI,_rca,_ri,_ra,_rg,_rU,_rB,_rm,_rE,_rr,_rk,_rd,_rq],[215,199983,-93111856,7930060,96287,1185080,7030285,3965030,20529662,5273090,8600559,12900946,886519,5100319,12900946]⟩,⟨[_rbh,_rI,_r0,_rcd,_ri,_rb,_ra,_rg,_rl,_rK,_rm,_rbe,_rk,_rd],[3,686668,300022,489392,4134,300003,16536,98097,244696,73566,73578,1,297035,1]⟩,⟨[_rbh,_rI,_rca,_ri,_rb,_ra,_rg,_rU,_rA,_rE,_rr,_rbm,_rf,_rd,_rc],[4,-470606,337594,5512,102969,22048,130796,168797,397878,198022,297035,297035,95029,99013,98104]⟩,⟨[_rbh,_rI,(_l (_k 180) _v12),_ri,_rb,_ra,_rg,_rl,_rn,_rm,_rE,_re,_rr,_rd,_rq],[3,515014,366782,4134,272494,16536,98097,183391,238717,73578,24521,9274,36783,12262,36783]⟩,⟨[_rbh,_rj,_rI,_rb,_ra,_rg,_rn,_rm,_rbk,_rr,_rM,_rS,_rq,_rc],[6,8268,-174260,47532,33072,196194,188570,56224,66150,196950,101377,38959,196950,90932]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 _v3) (_m 500005 _v0)) (_m (-499999) _v1)) (_m (-300501) _v2)) (_m 456491 _v5)) (_m (-608794) _v4)) (_m 200335 _v8)) (_m 1000001 (_k 0))) (_m 150252 _v7)) (_m 33576 _v6)) (_m 8394 _v11)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 _v3) (_m 500005 _v0)) (_m (-499999) _v1)) (_m (-300501) _v2)) (_m 456491 _v5)) (_m (-608794) _v4)) (_m 200335 _v8)) (_m 1000001 (_k 0))) (_m 150252 _v7)) (_m 33576 _v6)) (_m 8394 _v11)))],[1,1]⟩,⟨[_rbR,_rN,_ri,_ra,_rh,_rP,_re,_rL,_rp,_rf,_rQ,_rd,_rc],[5,-2500025,41970,167880,1502505,3065304,782854,2500025,1001675,2499995,1369472,565279,751260]⟩,⟨[_rbR,_rj,_rN,_rb,_ra,_rh,_rs,_re,_rz,_rp,_rf,_rC,_rc],[1,8394,-67153,704342,33576,_wZ,100729,608794,67153,200335,499999,466429,150252]⟩,⟨[_rbR,_rw,_ri,_rb,_ra,_rl,_rh,_rP,_rk,_rp,_rC,_rd,_rc],[2,1999996,16788,912979,67152,999998,601002,1,1217584,400670,12,1,300504]⟩,⟨[_rbR,_rO,_ri,_rb,_ra,_rl,_rh,_rP,_re,_rZ,_rp,_rd,_rc],[2,1999996,16788,2130521,67152,999998,601002,19,1217560,12,400670,7,300504]⟩,⟨[_rbR,_rj,_rN,_rb,_ra,_rh,_rV,_re,_rL,_rp,_rf,_rd,_rc],[3,25182,-1500015,1710110,100728,901503,_wba,1423466,1500015,601005,1499997,100729,450756]⟩,⟨[_rbR,_rw,_ri,_rb,_ra,_rl,_rh,_rV,_rk,_rp,_rC,_rd,_rc],[3,2999994,25182,1369470,100728,1499997,901503,1,1826378,601005,18,1,450756]⟩,⟨[_rbR,_rO,_ri,_rb,_ra,_rl,_rh,_ru,_rD,_re,_ro,_rp,_rc],[1,999998,8394,1065285,33576,499999,_wZ,7,1,608794,1,200335,150252]⟩,⟨[_rbR,_rN,_ri,_ra,_rg,_rh,_rP,_re,_rL,_rf,_rQ,_rd,_rc],[5,-1498350,41970,167880,1001675,1502505,3065304,782854,2500025,2499995,1369472,565279,751260]⟩,⟨[_rbR,_rj,_rN,_rb,_ra,_rg,_rh,_rV,_re,_rL,_rf,_rd,_rc],[3,25182,-899010,1710110,100728,601005,901503,_wba,1423466,1500015,1499997,100729,450756]⟩,⟨[_rbR,_rj,_rN,_rb,_ra,_rh,_rs,_re,_rp,_rz,_rf,_rC,_rc],[1,8394,-67153,704342,33576,_wZ,100729,608794,200335,67153,499999,466429,150252]⟩,⟨[_rbR,_rj,_rN,_rb,_ra,_rg,_rh,_rs,_rk,_ru,_rG,_rf,_rc],[1,8394,-1124,95548,33576,200335,_wZ,100729,608794,466429,67153,499999,150252]⟩,⟨[_rbR,_rj,_rN,_rw,_rb,_ra,_rg,_rl,_rh,_rs,_rk,_rX,_rG,_rc],[1,8394,-1124,999998,95548,33576,200335,499999,_wZ,100729,608794,33570,67153,150252]⟩,⟨[_rbR,_rj,_rN,_ra,_rg,_rh,_rs,_rk,_rY,_re,_rG,_rf,_rc],[1,8394,-1124,33576,200335,_wZ,567158,237913,466429,370881,67153,499999,150252]⟩,⟨[_rbR,_rj,_rN,_rw,_rb,_ra,_rg,_rl,_rh,_rs,_rk,_rD,_rG,_rc],[1,8394,-1124,999998,129118,33576,200335,499999,_wZ,67159,608794,33570,67153,150252]⟩,⟨[_rbR,_rj,_rN,_rb,_ra,_rg,_rh,_ru,_rD,_re,_rG,_rf,_rc],[1,8394,-1124,805071,33576,200335,_wZ,567158,100729,608794,67153,499999,150252]⟩,⟨[_rbR,_rj,_rN,_rb,_rg,_rh,_rs,_rk,_ru,_rF,_rz,_rf,_rc],[1,8394,-1122,95548,200335,_wZ,100729,608794,466429,33576,67153,499999,150252]⟩,⟨[_rbR,_rj,_rN,_rw,_rb,_rg,_rl,_rh,_rs,_rk,_rX,_rF,_rz,_rc],[1,8394,-1122,999998,95548,200335,499999,_wZ,100729,608794,33570,33576,67153,150252]⟩,⟨[_rbR,_rj,_rN,_rg,_rh,_rs,_rk,_rY,_re,_rF,_rz,_rf,_rc],[1,8394,-1122,200335,_wZ,567158,237913,466429,370881,33576,67153,499999,150252]⟩,⟨[_rbR,_rj,_rN,_rw,_rb,_rg,_rl,_rh,_rs,_rk,_rD,_rF,_rz,_rc],[1,8394,-1122,999998,129118,200335,499999,_wZ,67159,608794,33570,33576,67153,150252]⟩,⟨[_rbR,_rj,_rN,_rb,_rg,_rh,_ru,_rD,_re,_rF,_rz,_rf,_rc],[1,8394,-1122,805071,200335,_wZ,567158,100729,608794,33576,67153,499999,150252]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 _v3) (_m 500005 _v0)) (_m (-499999) _v1)) (_m (-300501) _v2)) (_m 456491 _v5)) (_m (-608794) _v4)) (_m 200335 _v8)) (_m 1000001 _v1)) (_m 150252 _v7)) (_m 33576 _v6)) (_m 8394 _v11)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 _v3) (_m 500005 _v0)) (_m (-499999) _v1)) (_m (-300501) _v2)) (_m 456491 _v5)) (_m (-608794) _v4)) (_m 200335 _v8)) (_m 1000001 _v1)) (_m 150252 _v7)) (_m 33576 _v6)) (_m 8394 _v11)))],[1,1]⟩,⟨[_rbs,_rj,_rN,_ri,_rb,_ra,_rg,_rA,_rn,_rbi,_rQ,_rd,_rc],[2,13599,-1195362,3189,328223,67152,400670,399008,1000004,1000010,2,54396,300504]⟩,⟨[_rbs,_rN,_ri,_rb,_ra,_rn,_rm,_rJ,_ro,_rx,_rk,_rC,_rd],[3,-72,25182,768465,100728,1500006,450756,150258,1,601005,326372,899011,1]⟩,⟨[_rbs,_rN,_ri,_rb,_ra,_rn,_rm,_rJ,_ro,_rx,_ru,_rf,_rd],[3,-72,25182,768465,100728,1826378,450756,150258,1,601005,899011,326372,1]⟩]
private theorem _H31:FQ.allOkW 0 _L31=true:=by decide +kernel
private theorem _c31 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L31 i).rs:=FQ.applyCW e 0 _L31 _H31 i
private abbrev _L32:List FQ.C:=[⟨[_rbs,_rj,_rN,_ri,_ra,_rn,_rT,_re,_ro,_rx,_rB,_rC,_rd],[177,1094837,-70921776,390901,5942952,88500354,26594604,1738556,59,35459295,8865222,53041649,4379407]⟩,⟨[_rbs,_rN,_ri,_rb,_ra,_rn,_rm,_rJ,_re,_ro,_rx,_ru,_rd],[3,-72,25182,1094837,100728,1500006,450756,150258,326372,1,601005,899011,1]⟩,⟨[_rbs,_rj,_rN,_ri,_ra,_rn,_rB,_rT,_re,_ro,_rx,_rC,_rd],[177,1094837,-70921776,390901,5942952,88500354,8865222,26594604,1738556,59,35459295,53041649,4379407]⟩,⟨[_rbs,_rN,_ri,_rb,_ra,_rn,_rK,_rm,_ro,_rk,_rW,_rC,_rd],[3,-18,25182,1369470,100728,1500006,450747,450756,1,326372,601005,_wba,1]⟩,⟨[_rbs,_rN,_ri,_rb,_ra,_rn,_rK,_rm,_ro,_ru,_rW,_rf,_rd],[3,-18,25182,1369470,100728,1826378,450747,450756,1,_wba,601005,326372,1]⟩,⟨[_rbs,_rN,_ri,_rb,_ra,_rA,_rn,_rZ,_rx,_rR,_rbj,_rd,_rq,_rc],[5,-2491735,41970,381764,167880,1297192,1845282,599339,1001675,654728,899011,299672,899011,751260]⟩,⟨[_rbs,_rj,_rN,_ri,_ra,_rA,_rn,_re,_ro,_rx,_rbd,_rd,_rc],[177,195826,-35165770,1289912,5942952,88353916,88500354,16122732,59,35459295,53041649,783363,26594604]⟩,⟨[_rbs,_rN,_ri,_rb,_ra,_rg,_rn,_rm,_rB,_rr,_rS,_rR,_rd,_rq],[18,-11940546,151092,3216766,604368,3606030,10958256,2704536,3295590,5000054,1000009,41798,9,5000054]⟩,⟨[_rbs,_rN,_ri,_rb,_ra,_rA,_rn,_rp,_rr,_rS,_rR,_rd,_rq,_rc],[18,-2364216,151092,3216766,604368,591054,10958256,3606030,5000054,1000009,41798,9,5000054,2704536]⟩,⟨[_rN,_rci,_rbE,_r1,_rU,_rA,_rE,_re,_rr,_rd,_rq],[-14,10,5,7,5,6,2,3,3,1,3]⟩,⟨[_rN,(_t _v12 (_k 358)),_r1,_rU,_rA,_rE,_re,_rr,_rf,_rd,_rq],[-14,10,7,5,6,2,3,3,5,1,3]⟩,⟨[_rbs,_rN,_rci,_r0,_ri,_ra,_rg,_rU,_rn,_rm,_rE,_rB,_rr,_rd,_rq],[3,-11336620,1564868,717154,25182,100728,601005,782434,418,450756,912979,2288193,1369470,456491,1369470]⟩,⟨[_rbs,_r0,_rcn,_ri,_rb,_ra,_rl,_rn,_rp,_rr,_rM,_rd,_rq,_rc],[2,1082929,197018,16788,612479,67152,98509,15584,400670,_wZ,300500,1,_wZ,300504]⟩,⟨[_rbs,_rN,_r0,_ri,_rb,_ra,_rg,_rA,_rn,_rba,_rr,_rd,_rq,_rc],[5,-3988424,1456068,41970,782434,167880,1001675,1497527,1043942,1000009,_wba,500007,_wba,751260]⟩,⟨[_rbs,_rN,_rci,_r0,_ri,_ra,_rg,_rU,_rn,_rB,_rm,_rE,_rr,_rd,_rq],[3,-11336620,1564868,717154,25182,100728,601005,782434,418,2288193,450756,912979,1369470,456491,1369470]⟩,⟨[_rbs,_rN,_r0,_rcn,_ri,_rb,_ra,_rg,_rl,_rK,_rm,_rbe,_rk,_rd],[3,4207012,3000022,3000032,25182,1369470,100728,601005,_wba,450747,450756,1,1826378,1]⟩,⟨[_rbs,_rN,_rci,_r0,_ri,_ra,_rg,_rU,_rA,_rE,_re,_rr,_rbm,_rd,_rc],[7,-5097596,3652752,1673638,58758,235032,1402345,1826376,4288189,2130563,418,3195848,3195848,1065285,1051764]⟩,⟨[_rbs,_rN,_ri,_rb,_ra,_rg,_rn,_rm,_rE,_rB,_rr,_rR,_rd,_rq],[5,-8983536,41970,782434,167880,1001675,1043942,751260,1000009,2248787,_wba,1456068,500007,_wba]⟩,⟨[_rbs,(_l (_k 359) _v12),_ri,_rb,_ra,_rl,_rn,_rp,_rr,_rS,_rR,_rd,_rq,_rc],[6,591054,50364,1236437,201456,295527,3652752,1202010,1502503,300500,243787,3,1502503,901512]⟩,⟨[_rbs,_rN,_ri,_rb,_ra,_rg,_rA,_rn,_rba,_rr,_rR,_rd,_rq,_rc],[5,-3988424,41970,782434,167880,1001675,1497527,1043942,1000009,_wba,1456068,500007,_wba,751260]⟩,⟨[_rbs,_rN,_ri,_rb,_ra,_rg,_rn,_rB,_rm,_rE,_rr,_rR,_rd,_rq],[5,-8983536,41970,782434,167880,1001675,1043942,2248787,751260,1000009,_wba,1456068,500007,_wba]⟩,⟨[_rbs,_rN,(_l (_k 359) _v12),_ri,_rb,_ra,_rg,_rl,_rn,_rK,_rm,_rbe,_rR,_rd],[3,4207012,3000032,25182,1369470,100728,601005,_wba,1826378,450747,450756,1,1173644,1]⟩,⟨[_rbs,_rj,_rN,_ra,_rg,_rm,_rbk,_re,_rr,_rM,_rS,_rR,_rq,_rc],[5,41970,-886190,167880,1001675,283505,335765,439834,917574,651034,154037,2808084,917574,467755]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 _v3) (_m 8203 _v0)) (_m (-8197) _v1)) (_m (-4940) _v2)) (_m 6397 _v5)) (_m (-9999) _v4)) (_m 3294 _v8)) (_m 10001 (_k 0))) (_m 2471 _v7)) (_m 578 _v6)) (_m 144 _v11)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 _v3) (_m 8203 _v0)) (_m (-8197) _v1)) (_m (-4940) _v2)) (_m 6397 _v5)) (_m (-9999) _v4)) (_m 3294 _v8)) (_m 10001 (_k 0))) (_m 2471 _v7)) (_m 578 _v6)) (_m 144 _v11)))],[1,1]⟩,⟨[_rbZ,_rv,_ri,_ra,_rh,_rP,_re,_rL,_rp,_rf,_rQ,_rd,_rc],[5,-41015,720,2890,24700,49207,17227,41015,16470,40985,24636,8192,12355]⟩,⟨[_rbZ,_rj,_rv,_rw,_rb,_ra,_rl,_rh,_rs,_re,_rz,_rp,_rf,_rc],[1,144,-1153,15254,10203,578,7627,4940,_wn,_wa,_wt,3294,570,2471]⟩,⟨[_rbZ,_rw,_ri,_rb,_ra,_rl,_rh,_rs,_rP,_rk,_rp,_rd,_rc],[2,32788,288,12779,1156,16394,9880,12,13,19994,6588,1,4942]⟩,⟨[_rbZ,_rO,_ri,_rb,_ra,_rl,_rh,_rP,_re,_rZ,_rp,_rd,_rc],[2,32788,288,32743,1156,16394,9880,19,19970,12,6588,7,4942]⟩,⟨[_rbZ,_rj,_rv,_rb,_ra,_rh,_rV,_re,_rL,_rp,_rf,_rd,_rc],[3,432,-24609,23693,1734,14820,24610,23081,24609,9882,24591,_wn,7413]⟩,⟨[_rbZ,_rw,_ri,_rb,_ra,_rl,_rh,_rV,_rk,_rp,_rC,_rd,_rc],[3,49182,432,19188,1734,24591,14820,1,_wz,9882,18,1,7413]⟩,⟨[_rbZ,_rO,_ri,_rb,_ra,_rl,_rh,_ru,_rD,_re,_ro,_rp,_rc],[1,16394,144,16396,578,8197,4940,7,1,_wa,1,3294,2471]⟩,⟨[_rbZ,_rv,_ri,_ra,_rg,_rh,_rP,_re,_rL,_rf,_rQ,_rd,_rc],[5,-24545,720,2890,16470,24700,49207,17227,41015,40985,24636,8192,12355]⟩]
private theorem _H32:FQ.allOkW 0 _L32=true:=by decide +kernel
private theorem _c32 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L32 i).rs:=FQ.applyCW e 0 _L32 _H32 i
private abbrev _L33:List FQ.C:=[⟨[_rbZ,_rj,_rv,_rb,_ra,_rg,_rh,_rV,_re,_rL,_rf,_rd,_rc],[3,432,-14727,23693,1734,9882,14820,24610,23081,24609,24591,_wn,7413]⟩,⟨[_rbZ,_rj,_rv,_rb,_ra,_rh,_rs,_re,_rp,_rz,_rf,_rC,_rc],[1,144,-1153,10203,578,4940,_wn,_wa,3294,_wt,8197,7627,2471]⟩,⟨[_rbZ,_rj,_rv,_rb,_ra,_rg,_rh,_rs,_rk,_ru,_rG,_rf,_rc],[1,144,-165,204,578,3294,4940,_wn,_wa,7627,_wt,8197,2471]⟩,⟨[_rbZ,_rj,_rv,_rw,_rb,_ra,_rg,_rl,_rh,_rs,_rk,_rX,_rG,_rc],[1,144,-165,16394,204,578,3294,8197,4940,_wn,_wa,570,_wt,2471]⟩,⟨[_rbZ,_rj,_rv,_ra,_rg,_rh,_rs,_rk,_rY,_re,_rG,_rf,_rc],[1,144,-165,578,3294,4940,9356,2576,7627,7423,_wt,8197,2471]⟩,⟨[_rbZ,_rj,_rv,_rw,_rb,_ra,_rg,_rl,_rh,_rs,_rk,_rD,_rG,_rc],[1,144,-165,16394,774,578,3294,8197,4940,1159,_wa,570,_wt,2471]⟩,⟨[_rbZ,_rj,_rv,_rb,_ra,_rg,_rh,_ru,_rD,_re,_rG,_rf,_rc],[1,144,-165,11932,578,3294,4940,9356,_wn,_wa,_wt,8197,2471]⟩,⟨[_rbZ,_rj,_rv,_rw,_rb,_rg,_rl,_rh,_rs,_rk,_rF,_rz,_rf,_rc],[1,144,-171,15254,204,3294,7627,4940,_wn,_wa,578,_wt,570,2471]⟩,⟨[_rbZ,_rj,_rv,_rb,_rg,_rh,_ru,_rD,_re,_rF,_rz,_rf,_rc],[1,144,-171,11932,3294,4940,9356,_wn,_wa,578,_wt,8197,2471]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 _v3) (_m 8203 _v0)) (_m (-8197) _v1)) (_m (-4940) _v2)) (_m 6397 _v5)) (_m (-9999) _v4)) (_m 3294 _v8)) (_m 10001 _v1)) (_m 2471 _v7)) (_m 578 _v6)) (_m 144 _v11)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 _v3) (_m 8203 _v0)) (_m (-8197) _v1)) (_m (-4940) _v2)) (_m 6397 _v5)) (_m (-9999) _v4)) (_m 3294 _v8)) (_m 10001 _v1)) (_m 2471 _v7)) (_m 578 _v6)) (_m 144 _v11)))],[1,1]⟩,⟨[_rbV,_rj,_rv,_rb,_ra,_rg,_rA,_rn,_re,_rbi,_rQ,_rd,_rc],[1,144,-9758,6095,578,3294,3263,1804,5891,8203,1,576,2471]⟩,⟨[_rbV,_rv,_ri,_rb,_ra,_rn,_rm,_rJ,_ro,_rx,_rk,_rC,_rd],[3,-48,432,9306,1734,5412,7413,2475,1,9882,24581,14728,1]⟩,⟨[_rbV,_rv,_ri,_rb,_ra,_rn,_rm,_rJ,_re,_ro,_r3,_ru,_rd],[3,-48,432,43769,1734,5412,7413,2475,24581,1,9882,24610,1]⟩,⟨[_rbV,_rj,_rv,_ri,_ra,_rn,_rm,_rJ,_re,_ro,_rx,_rbl,_rd],[177,19159,-871784,6329,102306,319308,437367,146025,1143735,59,583038,868952,76695]⟩,⟨[_rbV,_rj,_rv,_rb,_ra,_rn,_rT,_re,_ro,_rx,_rB,_rC,_rd],[3,432,-19800,8399,1734,5412,7413,17669,1,9882,2475,14728,_wn]⟩,⟨[_rbV,_rj,_rv,_ri,_ra,_rn,_rB,_rT,_ro,_rx,_rk,_rC,_rd],[129,9306,-851400,9270,74562,232716,106425,318759,43,424926,908087,633304,37267]⟩,⟨[_rbV,_rv,_ri,_rb,_ra,_rn,_rK,_rm,_ro,_rk,_rW,_rC,_rd],[3,-12,432,19188,1734,5412,7407,7413,1,24581,9882,24610,1]⟩,⟨[_rbV,_rv,_ri,_rb,_ra,_rn,_rm,_rJ,_re,_ro,_rx,_ru,_rd],[3,-48,432,33887,1734,5412,7413,2475,24581,1,9882,14728,1]⟩,⟨[_rbV,_rj,_rv,_rb,_ra,_rn,_rB,_rT,_re,_ro,_rx,_ru,_rd],[3,432,-19800,8399,1734,5412,2475,7413,17669,1,9882,14728,_wn]⟩,⟨[_rbV,_rv,_ri,_rb,_ra,_rn,_rK,_rm,_ro,_ru,_rW,_rf,_rd],[3,-12,432,19188,1734,_wz,7407,7413,1,24610,9882,24581,1]⟩,⟨[_rbV,_rj,_rv,_ri,_ra,_rA,_rn,_re,_rZ,_rx,_rbj,_rd,_rq,_rc],[295,22113,-2402480,20367,170510,1252334,532180,904721,579203,971730,868952,378201,868952,728945]⟩,⟨[_rbV,_rj,_rv,_ri,_ra,_rA,_rn,_re,_ro,_rx,_rbd,_rd,_rc],[177,19159,-572536,6329,102306,1446562,319308,1143735,59,583038,868952,76695,437367]⟩,⟨[_rbV,_rv,_ri,_rb,_ra,_rg,_rn,_rm,_rB,_rr,_rM,_rS,_rd,_rq],[30,-324740,4320,93378,17340,98820,70582,74130,90010,98502,57332,8231,15,98502]⟩,⟨[_rbV,_rv,_ri,_rb,_ra,_rA,_rp,_rr,_rM,_rS,_rR,_rd,_rq,_rc],[36,-76224,5184,126170,20808,19056,118584,104086,89973,2819,70582,18,104086,88956]⟩,⟨[_rbV,_rv,_rcg,_ri,_ra,_rg,_rU,_rA,_rE,_re,_rr,_rf,_rd,_rq,_rc],[7,-68145,49090,1008,4046,23058,24545,63782,32785,4409,49181,11917,16396,49181,17297]⟩,⟨[_rbV,_rj,_rv,_ri,_ra,_rg,_rn,_rB,_rm,_rE,_re,_rr,_rd,_rq],[59,3105,-1735603,5391,34102,194346,106436,435125,145789,193579,46549,290398,109239,290398]⟩,⟨[_rbV,_rv,_rcc,_ri,_rb,_ra,_rg,_rl,_rn,_rK,_rm,_rr,_rR,_rd,_rq],[2,46100,32810,288,12791,1156,6588,16405,19994,4936,4942,1,19,1,1]⟩,⟨[_rbV,_rj,_rv,_ra,_rg,_rm,_rbk,_re,_rr,_rM,_rS,_rR,_rq,_rc],[10,1440,-30510,5780,32940,10080,11530,30706,32746,17321,6543,31126,32746,14630]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 _v3) (_m 8218 _v0)) (_m (-8212) _v1)) (_m (-4949) _v2)) (_m 7505 _v5)) (_m (-9999) _v4)) (_m 3300 _v8)) (_m 10001 (_k 0))) (_m 2476 _v7)) (_m 576 _v6)) (_m 144 _v11)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 _v3) (_m 8218 _v0)) (_m (-8212) _v1)) (_m (-4949) _v2)) (_m 7505 _v5)) (_m (-9999) _v4)) (_m 3300 _v8)) (_m 10001 (_k 0))) (_m 2476 _v7)) (_m 576 _v6)) (_m 144 _v11)))],[1,1]⟩,⟨[_rbS,_rv,_ri,_ra,_rh,_rP,_re,_rL,_rp,_rf,_rQ,_rd,_rc],[1,-8218,144,576,_wi,10075,2571,8218,_wf,_wq,4505,1857,_wh]⟩,⟨[_rbS,_rj,_rv,_rw,_rb,_ra,_rl,_rh,_rs,_re,_rz,_rp,_rf,_rc],[1,144,-1153,15284,11311,576,7642,_wi,_wn,_wa,_wt,_wf,570,_wh]⟩,⟨[_rbS,_rw,_ri,_rb,_ra,_rl,_rh,_rs,_rP,_rk,_rp,_rd,_rc],[2,32848,288,14995,1152,16424,9898,12,13,19994,6600,1,4952]⟩]
private theorem _H33:FQ.allOkW 0 _L33=true:=by decide +kernel
private theorem _c33 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L33 i).rs:=FQ.applyCW e 0 _L33 _H33 i
private abbrev _L34:List FQ.C:=[⟨[_rbS,_rO,_ri,_rb,_ra,_rl,_rh,_rP,_re,_rZ,_rp,_rd,_rc],[2,32848,288,34959,1152,16424,9898,19,19970,12,6600,7,4952]⟩,⟨[_rbS,_rj,_rv,_rb,_ra,_rh,_rV,_re,_rL,_rp,_rf,_rd,_rc],[3,432,-24654,27017,1728,14847,24655,23081,24654,_wj,24636,_wn,7428]⟩,⟨[_rbS,_rw,_ri,_rb,_ra,_rl,_rh,_rV,_rk,_rp,_rC,_rd,_rc],[3,49272,432,22512,1728,24636,14847,1,_wz,_wj,18,1,7428]⟩,⟨[_rbS,_rO,_ri,_rb,_ra,_rl,_rh,_ru,_rD,_re,_ro,_rp,_rc],[1,16424,144,17504,576,_wq,_wi,7,1,_wa,1,_wf,_wh]⟩,⟨[_rbS,_rv,_ri,_ra,_rg,_rh,_rP,_re,_rL,_rf,_rQ,_rd,_rc],[1,-4918,144,576,_wf,_wi,10075,2571,8218,_wq,4505,1857,_wh]⟩,⟨[_rbS,_rj,_rv,_rb,_ra,_rg,_rh,_rV,_re,_rL,_rf,_rd,_rc],[3,432,-14754,27017,1728,_wj,14847,24655,23081,24654,24636,_wn,7428]⟩,⟨[_rbS,_rj,_rv,_rb,_ra,_rh,_rs,_re,_rp,_rz,_rf,_rC,_rc],[1,144,-1153,11311,576,_wi,_wn,_wa,_wf,_wt,_wq,7642,_wh]⟩,⟨[_rbS,_rj,_rv,_rb,_ra,_rg,_rh,_rs,_rk,_ru,_rG,_rf,_rc],[1,144,-159,1312,576,_wf,_wi,_wn,_wa,7642,_wt,_wq,_wh]⟩,⟨[_rbS,_rj,_rv,_rw,_rb,_ra,_rg,_rl,_rh,_rs,_rk,_rX,_rG,_rc],[1,144,-159,16424,1312,576,_wf,_wq,_wi,_wn,_wa,570,_wt,_wh]⟩,⟨[_rbS,_rj,_rv,_ra,_rg,_rh,_rs,_rk,_rY,_re,_rG,_rf,_rc],[1,144,-159,576,_wf,_wi,9371,3669,7642,6330,_wt,_wq,_wh]⟩,⟨[_rbS,_rj,_rv,_rw,_rb,_ra,_rg,_rl,_rh,_rs,_rk,_rD,_rG,_rc],[1,144,-159,16424,1882,576,_wf,_wq,_wi,1159,_wa,570,_wt,_wh]⟩,⟨[_rbS,_rj,_rv,_rb,_ra,_rg,_rh,_ru,_rD,_re,_rG,_rf,_rc],[1,144,-159,13040,576,_wf,_wi,9371,_wn,_wa,_wt,_wq,_wh]⟩,⟨[_rbS,_rj,_rv,_rb,_rg,_rh,_rs,_rk,_ru,_rF,_rz,_rf,_rc],[1,144,-157,1312,_wf,_wi,_wn,_wa,7642,576,_wt,_wq,_wh]⟩,⟨[_rbS,_rj,_rv,_rw,_rb,_rg,_rl,_rh,_rs,_rk,_rX,_rF,_rz,_rc],[1,144,-157,16424,1312,_wf,_wq,_wi,_wn,_wa,570,576,_wt,_wh]⟩,⟨[_rbS,_rj,_rv,_rg,_rh,_rs,_rk,_rY,_re,_rF,_rz,_rf,_rc],[1,144,-157,_wf,_wi,9371,3669,7642,6330,576,_wt,_wq,_wh]⟩,⟨[_rbS,_rj,_rv,_rw,_rb,_rg,_rl,_rh,_rs,_rk,_rD,_rF,_rz,_rc],[1,144,-157,16424,1882,_wf,_wq,_wi,1159,_wa,570,576,_wt,_wh]⟩,⟨[_rbS,_rj,_rv,_rb,_rg,_rh,_ru,_rD,_re,_rF,_rz,_rf,_rc],[1,144,-157,13040,_wf,_wi,9371,_wn,_wa,576,_wt,_wq,_wh]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 _v3) (_m 8218 _v0)) (_m (-8212) _v1)) (_m (-4949) _v2)) (_m 7505 _v5)) (_m (-9999) _v4)) (_m 3300 _v8)) (_m 10001 _v1)) (_m 2476 _v7)) (_m 576 _v6)) (_m 144 _v11)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 _v3) (_m 8218 _v0)) (_m (-8212) _v1)) (_m (-4949) _v2)) (_m 7505 _v5)) (_m (-9999) _v4)) (_m 3300 _v8)) (_m 10001 _v1)) (_m 2476 _v7)) (_m 576 _v6)) (_m 144 _v11)))],[1,1]⟩,⟨[_rbW,_rj,_rv,_rb,_ra,_rg,_rA,_rn,_re,_rbi,_rQ,_rd,_rc],[1,144,-9776,7218,576,_wf,3269,1789,5906,8218,1,576,_wh]⟩,⟨[_rbW,_rv,_ri,_rb,_ra,_rn,_rm,_rJ,_ro,_rx,_rk,_rC,_rd],[3,-60,432,12612,1728,5367,7428,2481,1,_wj,24626,14755,1]⟩,⟨[_rbW,_rv,_ri,_rb,_ra,_rn,_rm,_rJ,_re,_ro,_r3,_ru,_rd],[3,-60,432,47138,1728,5367,7428,2481,24626,1,_wj,24655,1]⟩,⟨[_rbW,_rj,_rv,_ri,_ra,_rn,_rm,_rJ,_re,_ro,_rx,_rbl,_rd],[177,22483,-874085,3005,101952,316653,438252,146379,1093206,59,584100,870545,89991]⟩,⟨[_rbW,_rj,_rv,_rb,_ra,_rn,_rT,_re,_ro,_rx,_rB,_rC,_rd],[3,432,-19848,11750,1728,5367,7428,17714,1,_wj,2481,14755,_wn]⟩,⟨[_rbW,_rj,_rv,_ri,_ra,_rn,_rB,_rT,_ro,_rx,_rk,_rC,_rd],[129,12612,-853464,5964,74304,230781,106683,319404,43,425700,857126,634465,50491]⟩,⟨[_rbW,_rv,_ri,_rb,_ra,_rn,_rK,_rm,_ro,_rk,_rW,_rC,_rd],[3,-12,432,22512,1728,5367,7419,7428,1,24626,_wj,24655,1]⟩,⟨[_rbW,_rv,_ri,_rb,_ra,_rn,_rm,_rJ,_re,_ro,_rx,_ru,_rd],[3,-60,432,37238,1728,5367,7428,2481,24626,1,_wj,14755,1]⟩,⟨[_rbW,_rj,_rv,_rb,_ra,_rn,_rB,_rT,_re,_ro,_rx,_ru,_rd],[3,432,-19848,11750,1728,5367,2481,7428,17714,1,_wj,14755,_wn]⟩,⟨[_rbW,_rv,_ri,_rb,_ra,_rn,_rK,_rm,_ro,_ru,_rW,_rf,_rd],[3,-12,432,22512,1728,_wz,7419,7428,1,24655,_wj,24626,1]⟩,⟨[_rbW,_rj,_rv,_ri,_ra,_rA,_rn,_re,_rZ,_rx,_rbj,_rd,_rq,_rc],[59,5527,-481381,2969,33984,250927,105551,163734,116053,194700,174109,80164,174109,146084]⟩,⟨[_rbW,_rj,_rv,_ri,_ra,_rA,_rn,_re,_ro,_rx,_rbd,_rd,_rc],[177,22483,-573598,3005,101952,1449217,316653,1093206,59,584100,870545,89991,438252]⟩,⟨[_rbW,_rv,_ri,_rb,_ra,_rg,_rn,_rm,_rB,_rr,_rM,_rS,_rd,_rq],[30,-325400,4320,126438,17280,99000,70162,74280,90190,98682,57437,8246,15,98682]⟩,⟨[_rbW,_rv,_ri,_rb,_ra,_rA,_rp,_rr,_rM,_rS,_rR,_rd,_rq,_rc],[36,-76368,5184,165758,20736,19092,118800,104386,89973,2879,70162,18,104386,89136]⟩]
private theorem _H34:FQ.allOkW 0 _L34=true:=by decide +kernel
private theorem _c34 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L34 i).rs:=FQ.applyCW e 0 _L34 _H34 i
private abbrev _L35:List FQ.C:=[⟨[_rbW,_rv,_rcg,_ri,_r1,_ra,_rg,_rU,_rA,_rE,_rr,_rf,_rd,_rq,_rc],[3,-35773,25730,432,23,1728,_wj,12865,30177,_wd,22512,7498,7505,22512,7428]⟩,⟨[_rbW,_rj,_rv,_ri,_ra,_rg,_rn,_rB,_rm,_rE,_re,_rr,_rd,_rq],[59,4207,-1738907,4289,33984,194700,105551,435951,146084,193933,29094,290929,113824,290929]⟩,⟨[_rbW,_rv,_rcc,_ri,_rb,_ra,_rg,_rl,_rn,_rK,_rm,_rr,_rR,_rd,_rq],[2,46184,32870,288,_wd,1152,6600,16435,19994,4944,4952,1,19,1,1]⟩,⟨[_rbW,_rj,_rv,_ra,_rg,_rm,_rbk,_re,_rr,_rM,_rS,_rR,_rq,_rc],[1,144,-3049,576,_wf,1007,_wt,1751,3063,2062,546,2881,3063,1469]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 _v3) (_m 82135 _v0)) (_m (-82129) _v1)) (_m (-49497) _v2)) (_m 75032 _v5)) (_m (-99999) _v4)) (_m 32999 _v8)) (_m 100001 (_k 0))) (_m 24750 _v7)) (_m 5756 _v6)) (_m 1439 _v11)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 _v3) (_m 82135 _v0)) (_m (-82129) _v1)) (_m (-49497) _v2)) (_m 75032 _v5)) (_m (-99999) _v4)) (_m 32999 _v8)) (_m 100001 (_k 0))) (_m 24750 _v7)) (_m 5756 _v6)) (_m 1439 _v11)))],[1,1]⟩,⟨[_rbT,_rv,_ri,_ra,_rh,_rP,_re,_rL,_rp,_rf,_rQ,_rd,_rc],[1,-82135,1439,5756,49497,100714,25683,82135,32999,82129,44978,18579,24750]⟩,⟨[_rbT,_rj,_rv,_rw,_rb,_ra,_rl,_rh,_rs,_re,_rz,_rp,_rf,_rc],[1,1439,-11513,152758,113153,5756,76379,49497,17269,99999,11513,32999,5750,24750]⟩,⟨[_rbT,_rw,_ri,_rb,_ra,_rl,_rh,_rP,_rk,_rp,_rC,_rd,_rc],[2,328516,2878,150061,11512,164258,98994,1,199994,65998,12,1,49500]⟩,⟨[_rbT,_rO,_ri,_rb,_ra,_rl,_rh,_rP,_re,_rZ,_rp,_rd,_rc],[2,328516,2878,350013,11512,164258,98994,19,199970,12,65998,7,49500]⟩,⟨[_rbT,_rj,_rv,_rb,_ra,_rh,_rV,_re,_rL,_rp,_rf,_rd,_rc],[3,4317,-246405,270383,17268,148491,246406,230921,246405,98997,246387,17269,74250]⟩,⟨[_rbT,_rw,_ri,_rb,_ra,_rl,_rh,_rV,_rk,_rp,_rC,_rd,_rc],[3,492774,4317,225093,17268,246387,148491,1,299993,98997,18,1,74250]⟩,⟨[_rbT,_rO,_ri,_rb,_ra,_rl,_rh,_ru,_rD,_re,_ro,_rp,_rc],[1,164258,1439,175031,5756,82129,49497,7,1,99999,1,32999,24750]⟩,⟨[_rbT,_rv,_ri,_ra,_rg,_rh,_rP,_re,_rL,_rf,_rQ,_rd,_rc],[1,-49136,1439,5756,32999,49497,100714,25683,82135,82129,44978,18579,24750]⟩,⟨[_rbT,_rj,_rv,_rb,_ra,_rg,_rh,_rV,_re,_rL,_rf,_rd,_rc],[3,4317,-147408,270383,17268,98997,148491,246406,230921,246405,246387,17269,74250]⟩,⟨[_rbT,_rj,_rv,_rb,_ra,_rh,_rs,_re,_rp,_rz,_rf,_rC,_rc],[1,1439,-11513,113153,5756,49497,17269,99999,32999,11513,82129,76379,24750]⟩,⟨[_rbT,_rj,_rv,_rb,_ra,_rg,_rh,_rs,_rk,_ru,_rG,_rf,_rc],[1,1439,-1540,13154,5756,32999,49497,17269,99999,76379,11513,82129,24750]⟩,⟨[_rbT,_rj,_rv,_rw,_rb,_ra,_rg,_rl,_rh,_rs,_rk,_rX,_rG,_rc],[1,1439,-1540,164258,13154,5756,32999,82129,49497,17269,99999,5750,11513,24750]⟩,⟨[_rbT,_rj,_rv,_ra,_rg,_rh,_rs,_rk,_rY,_re,_rG,_rf,_rc],[1,1439,-1540,5756,32999,49497,93648,36774,76379,63225,11513,82129,24750]⟩,⟨[_rbT,_rj,_rv,_rw,_rb,_ra,_rg,_rl,_rh,_rs,_rk,_rD,_rG,_rc],[1,1439,-1540,164258,18904,5756,32999,82129,49497,11519,99999,5750,11513,24750]⟩,⟨[_rbT,_rj,_rv,_rb,_ra,_rg,_rh,_ru,_rD,_re,_rG,_rf,_rc],[1,1439,-1540,130422,5756,32999,49497,93648,17269,99999,11513,82129,24750]⟩,⟨[_rbT,_rj,_rv,_rb,_rg,_rh,_rs,_rk,_ru,_rF,_rz,_rf,_rc],[1,1439,-1538,13154,32999,49497,17269,99999,76379,5756,11513,82129,24750]⟩,⟨[_rbT,_rj,_rv,_rw,_rb,_rg,_rl,_rh,_rs,_rk,_rX,_rF,_rz,_rc],[1,1439,-1538,164258,13154,32999,82129,49497,17269,99999,5750,5756,11513,24750]⟩,⟨[_rbT,_rj,_rv,_rg,_rh,_rs,_rk,_rY,_re,_rF,_rz,_rf,_rc],[1,1439,-1538,32999,49497,93648,36774,76379,63225,5756,11513,82129,24750]⟩,⟨[_rbT,_rj,_rv,_rw,_rb,_rg,_rl,_rh,_rs,_rk,_rD,_rF,_rz,_rc],[1,1439,-1538,164258,18904,32999,82129,49497,11519,99999,5750,5756,11513,24750]⟩,⟨[_rbT,_rj,_rv,_rb,_rg,_rh,_ru,_rD,_re,_rF,_rz,_rf,_rc],[1,1439,-1538,130422,32999,49497,93648,17269,99999,5756,11513,82129,24750]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 _v3) (_m 82135 _v0)) (_m (-82129) _v1)) (_m (-49497) _v2)) (_m 75032 _v5)) (_m (-99999) _v4)) (_m 32999 _v8)) (_m 100001 _v1)) (_m 24750 _v7)) (_m 5756 _v6)) (_m 1439 _v11)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 _v3) (_m 82135 _v0)) (_m (-82129) _v1)) (_m (-49497) _v2)) (_m 75032 _v5)) (_m (-99999) _v4)) (_m 32999 _v8)) (_m 100001 _v1)) (_m 24750 _v7)) (_m 5756 _v6)) (_m 1439 _v11)))],[1,1]⟩,⟨[_rbI,_rj,_rv,_rb,_ra,_rg,_rA,_rn,_re,_rbi,_rQ,_rd,_rc],[1,1439,-97553,72257,5756,32999,_wx,17872,59103,82135,1,5756,24750]⟩,⟨[_rbI,_rv,_ri,_rb,_ra,_rn,_rm,_rJ,_ro,_rx,_rk,_rC,_rd],[3,-72,4317,126096,17268,53616,74250,24756,1,98997,246377,147409,1]⟩,⟨[_rbI,_rv,_ri,_rb,_ra,_rn,_rm,_rJ,_re,_ro,_r3,_ru,_rd],[3,-72,4317,471470,17268,53616,74250,24756,246377,1,98997,246406,1]⟩,⟨[_rbI,_rj,_rv,_ri,_ra,_rn,_rm,_rJ,_re,_ro,_rx,_rbl,_rd],[177,225064,-8701379,29639,1018812,3163344,4380750,1460604,10935219,59,5840823,8697131,900315]⟩,⟨[_rbI,_rj,_rv,_rb,_ra,_rn,_rT,_re,_ro,_rx,_rB,_rC,_rd],[3,4317,-198048,117770,17268,53616,74250,177305,1,98997,24756,147409,17269]⟩,⟨[_rbI,_rj,_rv,_ri,_ra,_rn,_rB,_rT,_ro,_rx,_rk,_rC,_rd],[129,126096,-8516064,59535,742524,2305488,1064508,3192750,43,4256871,8576675,6338587,504427]⟩]
private theorem _H35:FQ.allOkW 0 _L35=true:=by decide +kernel
private theorem _c35 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L35 i).rs:=FQ.applyCW e 0 _L35 _H35 i
private abbrev _L36:List FQ.C:=[⟨[_rbI,_rv,_ri,_rb,_ra,_rn,_rK,_rm,_ro,_rk,_rW,_rC,_rd],[3,-18,4317,225093,17268,53616,74241,74250,1,246377,98997,246406,1]⟩,⟨[_rbI,_rv,_ri,_rb,_ra,_rn,_rm,_rJ,_re,_ro,_rx,_ru,_rd],[3,-72,4317,372473,17268,53616,74250,24756,246377,1,98997,147409,1]⟩,⟨[_rbI,_rj,_rv,_rb,_ra,_rn,_rB,_rT,_re,_ro,_rx,_ru,_rd],[3,4317,-198048,117770,17268,53616,24756,74250,177305,1,98997,147409,17269]⟩,⟨[_rbI,_rv,_ri,_rb,_ra,_rn,_rK,_rm,_ro,_ru,_rW,_rf,_rd],[3,-18,4317,225093,17268,299993,74241,74250,1,246406,98997,246377,1]⟩,⟨[_rbI,_rj,_rv,_ri,_ra,_rA,_rn,_re,_rZ,_rx,_rbj,_rd,_rq,_rc],[295,276834,-24018015,147671,1698020,12527352,5272240,8201553,5797989,9734705,8697131,4006478,8697131,7301250]⟩,⟨[_rbI,_rj,_rv,_ri,_ra,_rA,_rn,_re,_ro,_rx,_rbd,_rd,_rc],[177,225064,-5713678,29639,1018812,14474116,3163344,10935219,59,5840823,8697131,900315,4380750]⟩,⟨[_rbI,_rv,_ri,_rb,_ra,_rg,_rn,_rm,_rB,_rr,_rM,_rS,_rd,_rq],[30,-3242510,43170,1265244,172680,989970,700486,742500,900310,985686,574856,82163,15,985686]⟩,⟨[_rbI,_rv,_ri,_rb,_ra,_rA,_rp,_rr,_rM,_rS,_rR,_rd,_rq,_rc],[36,-757488,51804,1658390,207216,189372,1187964,1042726,899973,28547,700486,18,1042726,891000]⟩,⟨[_rbI,_rv,_rcg,_ri,_r1,_ra,_rg,_rU,_rA,_rE,_rr,_rf,_rd,_rq,_rc],[3,-357478,257498,4317,131,17268,98997,128749,301695,150061,225093,75133,75032,225093,74250]⟩,⟨[_rbI,_rj,_rv,_ri,_ra,_rg,_rn,_rm,_rE,_re,_rB,_rr,_rd,_rq],[295,210836,-86805284,213669,1698020,9734705,5272240,7301250,9691871,1469757,21775543,14537954,5689427,14537954]⟩,⟨[_rbI,_rcc,_ri,_rb,_ra,_rl,_rn,_rp,_rr,_rM,_rR,_rd,_rq,_rc],[2,31562,2878,100565,11512,15781,2010,65998,49497,49496,49515,1,49497,49500]⟩,⟨[_rbI,_rj,_rv,_ri,_ra,_rg,_rA,_rn,_re,_rba,_rr,_rd,_rq,_rc],[295,210836,-38470596,213669,1698020,9734705,14474293,5272240,1469757,9691871,14537954,5689427,14537954,7301250]⟩,⟨[_rbI,_rj,_rv,_ri,_ra,_rg,_rn,_rB,_rm,_rE,_re,_rr,_rd,_rq],[295,210836,-86805284,213669,1698020,9734705,5272240,21775543,7301250,9691871,1469757,14537954,5689427,14537954]⟩,⟨[_rbI,_rv,_rcc,_ri,_rb,_ra,_rg,_rl,_rn,_rK,_rm,_rbe,_rR,_rd],[3,692956,492812,4317,225093,17268,98997,246406,299993,74241,74250,1,29,1]⟩,⟨[_rbI,_rj,_rv,_ra,_rg,_rm,_rbk,_re,_rr,_rM,_rS,_rR,_rq,_rc],[30,43170,-907700,172680,989970,302710,345390,523118,917738,619213,163319,862798,917738,439790]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 _v3) (_m 8218 _v0)) (_m (-8212) _v1)) (_m (-4949) _v2)) (_m 7502 _v5)) (_m (-9999) _v4)) (_m 3300 _v8)) (_m 10001 (_k 0))) (_m 2476 _v7)) (_m 563 _v6)) (_m 141 _v11)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 _v3) (_m 8218 _v0)) (_m (-8212) _v1)) (_m (-4949) _v2)) (_m 7502 _v5)) (_m (-9999) _v4)) (_m 3300 _v8)) (_m 10001 (_k 0))) (_m 2476 _v7)) (_m 563 _v6)) (_m 141 _v11)))],[1,1]⟩,⟨[_rb0,_rH,_ri,_ra,_rh,_rP,_re,_rL,_rp,_rf,_rQ,_rd,_rc],[5,-41090,705,2815,24745,50372,12867,41090,16500,41060,22531,9282,12380]⟩,⟨[_rb0,_rj,_rH,_rb,_ra,_rh,_rs,_re,_rz,_rp,_rf,_rC,_rc],[1,141,-1129,11437,563,_wi,1693,_wa,_wg,_wf,_wq,7654,_wh]⟩,⟨[_rb0,_rw,_ri,_rb,_ra,_rl,_rh,_rs,_rP,_rk,_rp,_rd,_rc],[2,32848,282,14989,1126,16424,9898,12,13,19994,6600,1,4952]⟩,⟨[_rb0,_rO,_ri,_rb,_ra,_rl,_rh,_rP,_re,_rZ,_rp,_rd,_rc],[2,32848,282,34953,1126,16424,9898,19,19970,12,6600,7,4952]⟩,⟨[_rb0,_rj,_rH,_rb,_ra,_rh,_rV,_re,_rL,_rp,_rf,_rd,_rc],[3,423,-24654,27539,1689,14847,24655,23225,24654,_wj,24636,1693,7428]⟩,⟨[_rb0,_rw,_ri,_rb,_ra,_rl,_rh,_rV,_rk,_rp,_rC,_rd,_rc],[3,49272,423,22503,1689,24636,14847,1,_wz,_wj,18,1,7428]⟩,⟨[_rb0,_rO,_ri,_rb,_ra,_rl,_rh,_ru,_rD,_re,_ro,_rp,_rc],[1,16424,141,17501,563,_wq,_wi,7,1,_wa,1,_wf,_wh]⟩,⟨[_rb0,_rH,_ri,_ra,_rg,_rh,_rP,_re,_rL,_rf,_rQ,_rd,_rc],[5,-24590,705,2815,16500,24745,50372,12867,41090,41060,22531,9282,12380]⟩,⟨[_rb0,_rj,_rH,_rb,_ra,_rg,_rh,_rV,_re,_rL,_rf,_rd,_rc],[3,423,-14754,27539,1689,_wj,14847,24655,23225,24654,24636,1693,7428]⟩,⟨[_rb0,_rj,_rH,_rb,_ra,_rh,_rs,_re,_rp,_rz,_rf,_rC,_rc],[1,141,-1129,11437,563,_wi,1693,_wa,_wf,_wg,_wq,7654,_wh]⟩,⟨[_rb0,_rj,_rH,_rw,_rb,_ra,_rg,_rl,_rh,_rs,_rk,_rG,_rf,_rc],[1,141,-87,15308,1438,563,_wf,7654,_wi,1693,_wa,_wg,558,_wh]⟩,⟨[_rb0,_rj,_rH,_rb,_ra,_rg,_rh,_ru,_rD,_re,_rG,_rf,_rc],[1,141,-87,13130,563,_wf,_wi,9347,1693,_wa,_wg,_wq,_wh]⟩,⟨[_rb0,_rj,_rH,_rb,_rg,_rh,_rs,_rk,_ru,_rF,_rz,_rf,_rc],[1,141,-81,1438,_wf,_wi,1693,_wa,7654,563,_wg,_wq,_wh]⟩,⟨[_rb0,_rj,_rH,_rw,_rb,_rg,_rl,_rh,_rs,_rk,_rX,_rF,_rz,_rc],[1,141,-81,16424,1438,_wf,_wq,_wi,1693,_wa,558,563,_wg,_wh]⟩,⟨[_rb0,_rj,_rH,_rg,_rh,_rs,_rk,_rY,_re,_rF,_rz,_rf,_rc],[1,141,-81,_wf,_wi,9347,3783,7654,6216,563,_wg,_wq,_wh]⟩,⟨[_rb0,_rj,_rH,_rw,_rb,_rg,_rl,_rh,_rs,_rk,_rD,_rF,_rz,_rc],[1,141,-81,16424,1996,_wf,_wq,_wi,1135,_wa,558,563,_wg,_wh]⟩]
private theorem _H36:FQ.allOkW 0 _L36=true:=by decide +kernel
private theorem _c36 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L36 i).rs:=FQ.applyCW e 0 _L36 _H36 i
private abbrev _L37:List FQ.C:=[⟨[_rb0,_rj,_rH,_rb,_rg,_rh,_ru,_rD,_re,_rF,_rz,_rf,_rc],[1,141,-81,13130,_wf,_wi,9347,1693,_wa,563,_wg,_wq,_wh]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 _v3) (_m 8218 _v0)) (_m (-8212) _v1)) (_m (-4949) _v2)) (_m 7502 _v5)) (_m (-9999) _v4)) (_m 3300 _v8)) (_m 10001 _v1)) (_m 2476 _v7)) (_m 563 _v6)) (_m 141 _v11)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 1 _v3) (_m 8218 _v0)) (_m (-8212) _v1)) (_m (-4949) _v2)) (_m 7502 _v5)) (_m (-9999) _v4)) (_m 3300 _v8)) (_m 10001 _v1)) (_m 2476 _v7)) (_m 563 _v6)) (_m 141 _v11)))],[1,1]⟩,⟨[_rbJ,_rj,_rH,_rb,_ra,_rg,_rA,_rn,_re,_rbi,_rQ,_rd,_rc],[1,141,-9776,7392,563,_wf,3269,1789,5954,8218,1,564,_wh]⟩,⟨[_rbJ,_rH,_ri,_rb,_ra,_rn,_rm,_rJ,_ro,_rx,_rk,_rC,_rd],[3,-60,423,12603,1689,5367,7428,2481,1,_wj,24626,14755,1]⟩,⟨[_rbJ,_rH,_ri,_rb,_ra,_rn,_rm,_rJ,_re,_ro,_r3,_ru,_rd],[3,-60,423,47129,1689,5367,7428,2481,24626,1,_wj,24655,1]⟩,⟨[_rbJ,_rj,_rH,_ri,_ra,_rn,_rm,_rJ,_re,_ro,_rx,_rbl,_rd],[177,22474,-874085,2483,99651,316653,438252,146379,1093350,59,584100,870545,89955]⟩,⟨[_rbJ,_rj,_rH,_rb,_ra,_rn,_rT,_re,_ro,_rx,_rB,_rC,_rd],[3,423,-19848,12272,1689,5367,7428,17858,1,_wj,2481,14755,1693]⟩,⟨[_rbJ,_rj,_rH,_ri,_ra,_rn,_rB,_rT,_ro,_rx,_rk,_rC,_rd],[129,12603,-853464,5586,72627,230781,106683,319404,43,425700,857270,634465,50455]⟩,⟨[_rbJ,_rH,_ri,_rb,_ra,_rn,_rK,_rm,_ro,_rk,_rW,_rC,_rd],[3,-12,423,22503,1689,5367,7419,7428,1,24626,_wj,24655,1]⟩,⟨[_rbJ,_rH,_ri,_rb,_ra,_rn,_rm,_rJ,_re,_ro,_rx,_ru,_rd],[3,-60,423,37229,1689,5367,7428,2481,24626,1,_wj,14755,1]⟩,⟨[_rbJ,_rj,_rH,_rb,_ra,_rn,_rB,_rT,_re,_ro,_rx,_ru,_rd],[3,423,-19848,12272,1689,5367,2481,7428,17858,1,_wj,14755,1693]⟩,⟨[_rbJ,_rH,_ri,_rb,_ra,_rn,_rK,_rm,_ro,_ru,_rW,_rf,_rd],[3,-12,423,22503,1689,_wz,7419,7428,1,24655,_wj,24626,1]⟩,⟨[_rbJ,_rj,_rH,_ri,_ra,_rA,_rn,_re,_rZ,_rx,_rbj,_rd,_rq,_rc],[59,5524,-481381,2795,33217,250927,105551,163782,116053,194700,174109,80152,174109,146084]⟩,⟨[_rbJ,_rj,_rH,_ri,_ra,_rA,_rn,_re,_ro,_rx,_rbd,_rd,_rc],[177,22474,-573598,2483,99651,1449217,316653,1093350,59,584100,870545,89955,438252]⟩,⟨[_rbJ,_rH,_ri,_rb,_ra,_rg,_rn,_rm,_rB,_rr,_rM,_rS,_rd,_rq],[30,-325400,4230,126348,16890,99000,70162,74280,90190,98682,57437,8246,15,98682]⟩,⟨[_rbJ,_rH,_ri,_rb,_ra,_rA,_rn,_rp,_rr,_rM,_rS,_rd,_rq,_rc],[30,-63640,4230,126348,16890,15910,70162,99000,98682,57437,8246,15,98682,74280]⟩,⟨[_rbJ,_rj,_rH,_rcm,_ri,_ra,_rg,_rU,_rm,_rE,_rB,_rr,_rf,_rd,_rq],[124,11,-7685274,1060690,17473,69812,409200,530345,307024,619726,1552650,929651,308509,309969,929651]⟩,⟨[_rbJ,_rH,_r8,_r0,_ri,_ra,_rA,_rp,_rr,_rM,_rS,_rd,_rq,_rc],[36,-76368,165650,70162,5076,20268,19092,118800,104386,89973,2879,18,104386,89136]⟩,⟨[_rbJ,_rj,_rH,_ri,_ra,_rg,_rA,_rn,_re,_rba,_rr,_rd,_rq,_rc],[59,4204,-770835,4115,33217,194700,289867,105551,29142,193933,290929,113812,290929,146084]⟩,⟨[_rbJ,_rH,_r8,_r0,_rch,_ri,_ra,_rg,_rl,_rm,_rE,_re,_rr,_rd,_rq],[2,34648,29227,15893,24630,282,1126,6600,12315,4952,1648,16698,2473,825,2473]⟩,⟨[_rbJ,_rj,_rH,_ri,_ra,_rg,_rn,_rB,_rm,_rE,_re,_rr,_rd,_rq],[59,4204,-1738907,4115,33217,194700,105551,435951,146084,193933,29142,290929,113812,290929]⟩,⟨[_rbJ,_rH,(_l (_k 90) _v12),_ri,_rb,_ra,_rg,_rl,_rn,_rK,_rm,_rr,_rR,_rd,_rq],[2,46184,32870,282,15001,1126,6600,16435,19994,4944,4952,1,19,1,1]⟩,⟨[_rbJ,_rj,_rH,_ra,_rg,_rm,_rbk,_re,_rr,_rM,_rS,_rR,_rq,_rc],[1,141,-2961,563,_wf,975,_wg,1603,3041,2099,527,2843,3041,1501]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 292 _v3) (_m 49860 _v0)) (_m (-50144) _v1)) (_m (-30877) _v2)) (_m 45770 _v5)) (_m (-61055) _v4)) (_m 20585 _v8)) (_m 100001 (_k 0))) (_m 15440 _v7)) (_m 3751 _v6)) (_m 901 _v11)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 292 _v3) (_m 49860 _v0)) (_m (-50144) _v1)) (_m (-30877) _v2)) (_m 45770 _v5)) (_m (-61055) _v4)) (_m 20585 _v8)) (_m 100001 (_k 0))) (_m 15440 _v7)) (_m 3751 _v6)) (_m 901 _v11)))],[1,1]⟩,⟨[_rbD,_rt,_ri,_ra,_rh,_rP,_re,_rL,_rp,_rf,_rQ,_rd,_rc],[5,-249300,4505,18755,154385,305973,78583,249300,102925,250720,137414,56673,77200]⟩,⟨[_rbD,_rj,_rt,_rw,_rb,_ra,_rl,_rh,_rs,_re,_rz,_rp,_rf,_rc],[1,901,-7500,92512,67790,3751,46256,30877,11104,61055,7500,20585,3888,15440]⟩,⟨[_rbD,_ri,_rb,_ra,_rh,_rk,_ru,_ro,_rp,_rf,_rd,_rc],[3,2703,136434,11253,92631,181997,_w0,292,61755,150432,292,46320]⟩,⟨[_rbD,_rw,_ri,_rb,_ra,_rl,_rh,_rk,_rX,_ro,_rp,_rd,_rc],[3,300864,2703,136434,11253,150432,92631,181997,560,292,61755,292,46320]⟩,⟨[_rbD,_rw,_ri,_ra,_rl,_rh,_rY,_re,_rZ,_rp,_rf,_rd,_rc],[7,274828,6307,26257,137414,216139,318431,85,211606,144095,213594,106825,108080]⟩,⟨[_rbD,_rw,_ri,_rb,_ra,_rl,_rh,_rk,_rD,_ro,_rp,_rd,_rc],[1,100288,901,45758,3751,50144,30877,61039,280,284,20585,4,15440]⟩,⟨[_rbD,_rO,_ri,_rb,_ra,_rl,_rh,_ru,_rD,_re,_ro,_rp,_rc],[1,100288,901,106825,3751,50144,30877,8,292,61055,292,20585,15440]⟩,⟨[_rbD,_rt,_ri,_ra,_rg,_rh,_rP,_re,_rL,_rf,_rQ,_rd,_rc],[5,-146375,4505,18755,102925,154385,305973,78583,249300,250720,137414,56673,77200]⟩]
private theorem _H37:FQ.allOkW 0 _L37=true:=by decide +kernel
private theorem _c37 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L37 i).rs:=FQ.applyCW e 0 _L37 _H37 i
private abbrev _L38:List FQ.C:=[⟨[_rbD,_rj,_rt,_rb,_ra,_rh,_rs,_rk,_rp,_rz,_rf,_rC,_rc],[1,901,-7500,6735,3751,30877,11104,61055,20585,7500,50144,46256,15440]⟩,⟨[_rbD,_rj,_rt,_rb,_ra,_rh,_ru,_rD,_re,_rp,_rz,_rf,_rc],[1,901,-7500,78894,3751,30877,57360,11104,61055,20585,7500,50144,15440]⟩,⟨[_rbD,_rj,_rt,_rb,_ra,_rg,_rh,_rs,_rk,_ru,_rG,_rf,_rc],[1,901,-1915,6735,3751,20585,30877,11104,61055,46256,7500,50144,15440]⟩,⟨[_rbD,_rj,_rt,_rw,_rb,_ra,_rg,_rl,_rh,_rs,_rk,_rX,_rG,_rc],[1,901,-1915,100288,6735,3751,20585,50144,30877,11104,61055,3888,7500,15440]⟩,⟨[_rbD,_rj,_rt,_ra,_rg,_rh,_rs,_rk,_rY,_re,_rG,_rf,_rc],[1,901,-1915,3751,20585,30877,57360,21534,46256,39521,7500,50144,15440]⟩,⟨[_rbD,_rj,_rt,_rw,_rb,_ra,_rg,_rl,_rh,_rs,_rk,_rD,_rG,_rc],[1,901,-1915,100288,10623,3751,20585,50144,30877,7216,61055,3888,7500,15440]⟩,⟨[_rbD,_rj,_rt,_rb,_ra,_rg,_rh,_ru,_rD,_re,_rG,_rf,_rc],[1,901,-1915,78894,3751,20585,30877,57360,11104,61055,7500,50144,15440]⟩,⟨[_rbD,_rj,_rt,_rb,_rg,_rh,_rs,_rk,_ru,_rF,_rz,_rf,_rc],[1,901,-1919,6735,20585,30877,11104,61055,46256,3751,7500,50144,15440]⟩,⟨[_rbD,_rj,_rt,_rw,_rb,_rg,_rl,_rh,_rs,_rk,_rX,_rF,_rz,_rc],[1,901,-1919,100288,6735,20585,50144,30877,11104,61055,3888,3751,7500,15440]⟩,⟨[_rbD,_rj,_rt,_rg,_rh,_rs,_rk,_rY,_re,_rF,_rz,_rf,_rc],[1,901,-1919,20585,30877,57360,21534,46256,39521,3751,7500,50144,15440]⟩,⟨[_rbD,_rj,_rt,_rw,_rb,_rg,_rl,_rh,_rs,_rk,_rD,_rF,_rz,_rc],[1,901,-1919,100288,10623,20585,50144,30877,7216,61055,3888,3751,7500,15440]⟩,⟨[_rbD,_rj,_rt,_rb,_rg,_rh,_ru,_rD,_re,_rF,_rz,_rf,_rc],[1,901,-1919,78894,20585,30877,57360,11104,61055,3751,7500,50144,15440]⟩,⟨[_rbD,_rj,_rt,_rb,_ra,_rh,_rV,_re,_rL,_rp,_rf,_rd,_rc],[3,2703,-149580,158954,11253,92631,_w0,138749,149580,61755,150432,11104,46320]⟩,⟨[_rbD,_rj,_rt,_rb,_ra,_rg,_rh,_rV,_re,_rL,_rf,_rd,_rc],[3,2703,-87825,158954,11253,61755,92631,_w0,138749,149580,150432,11104,46320]⟩,⟨[(_t (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 292 _v3) (_m 49860 _v0)) (_m (-50144) _v1)) (_m (-30877) _v2)) (_m 45770 _v5)) (_m (-61055) _v4)) (_m 20585 _v8)) (_m 100001 _v1)) (_m 15440 _v7)) (_m 3751 _v6)) (_m 901 _v11)) (_k 0)),(_l (_k 0) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 292 _v3) (_m 49860 _v0)) (_m (-50144) _v1)) (_m (-30877) _v2)) (_m 45770 _v5)) (_m (-61055) _v4)) (_m 20585 _v8)) (_m 100001 _v1)) (_m 15440 _v7)) (_m 3751 _v6)) (_m 901 _v11)))],[1,1]⟩,⟨[_rbt,_rj,_rt,_ri,_rb,_ra,_rg,_rA,_rn,_rbi,_rQ,_rd,_rc],[8,5599,-442776,1609,123067,30008,164680,151864,398856,398880,2336,22396,123520]⟩,⟨[_rbt,_rt,_ri,_rb,_ra,_rn,_rm,_rJ,_ro,_rx,_rk,_rC,_rd],[3,-48,2703,74679,11253,149571,46320,15444,292,61755,32426,88117,292]⟩,⟨[_rbt,_rt,_ri,_rb,_ra,_rn,_rm,_rJ,_ro,_rx,_ru,_rf,_rd],[3,-48,2703,74679,11253,181997,46320,15444,292,61755,88117,32426,292]⟩,⟨[_rbt,_rj,_rt,_ri,_ra,_rn,_rT,_re,_ro,_rx,_rB,_rC,_rd],[177,107105,-7289568,52372,663927,8824689,2732880,199454,17228,3643545,911196,5198903,445648]⟩,⟨[_rbt,_rt,_ri,_rb,_ra,_rn,_rm,_rJ,_re,_ro,_rx,_ru,_rd],[3,-48,2703,107105,11253,149571,46320,15444,32426,292,61755,88117,292]⟩,⟨[_rbt,_rj,_rt,_ri,_ra,_rn,_rB,_rT,_re,_ro,_rx,_rC,_rd],[177,107105,-7289568,52372,663927,8824689,911196,2732880,199454,17228,3643545,5198903,445648]⟩,⟨[_rbt,_rt,_ri,_rb,_ra,_rn,_rK,_rm,_ro,_rk,_rW,_rC,_rd],[3,-6,2703,136434,11253,149571,46311,46320,292,32426,61755,_w0,292]⟩,⟨[_rbt,_rt,_ri,_rb,_ra,_rn,_rK,_rm,_ro,_ru,_rW,_rf,_rd],[3,-6,2703,136434,11253,181997,46311,46320,292,_w0,61755,32426,292]⟩,⟨[_rbt,_rt,_ri,_rb,_ra,_rA,_rn,_rZ,_rx,_rR,_rbj,_rd,_rq,_rc],[5,-234745,4505,36348,18755,124774,185839,58258,102925,63446,88117,29859,88117,77200]⟩,⟨[_rbt,_rt,_ri,_rb,_ra,_rA,_rn,_re,_ro,_rx,_rbd,_rd,_rc],[3,-52730,2703,18988,11253,145358,149571,32426,292,61755,88117,292,46320]⟩,⟨[_rbt,_rt,_ri,_rb,_ra,_rg,_rm,_rB,_rr,_rM,_rS,_rR,_rd,_rq],[36,-2218908,32436,1000498,135036,741060,555840,647916,636710,544239,17443,1829738,5256,636710]⟩,⟨[_rbt,_rt,_ri,_rb,_ra,_rA,_rp,_rr,_rM,_rS,_rR,_rd,_rq,_rc],[36,-368304,32436,1000498,135036,92076,741060,636710,544239,17443,1829738,5256,636710,555840]⟩,⟨[_rbt,_rt,_rbU,_r0,_ri,_ra,_rg,_rU,_rm,_rE,_re,_rB,_rr,_rd,_rq],[7,-2595979,362034,167982,6307,26257,144095,181017,108080,211606,85,528803,318431,106825,318431]⟩,⟨[_rbt,_r0,_rb5,_ri,_rb,_ra,_rl,_rp,_rr,_rM,_rS,_rd,_rq,_rc],[4,215240,30692,3604,119692,15004,15346,82340,62220,60471,233,584,62220,61760]⟩,⟨[_rbt,_rt,_r0,_ri,_rb,_ra,_rg,_rA,_rn,_rba,_rr,_rd,_rq,_rc],[5,-379083,145786,4505,77518,18755,102925,145359,103499,99428,_w0,50444,_w0,77200]⟩,⟨[_rbt,_rt,_rbU,_r0,_ri,_ra,_rg,_rU,_rB,_rm,_rE,_re,_rr,_rd,_rq],[7,-2595979,362034,167982,6307,26257,144095,181017,528803,108080,211606,85,318431,106825,318431]⟩,⟨[_rbt,_rt,_r0,_rb5,_ri,_rb,_ra,_rg,_rl,_rK,_rm,_rbe,_rk,_rd],[3,430819,299443,299744,2703,136434,11253,61755,_w0,46311,46320,292,181997,292]⟩]
private theorem _H38:FQ.allOkW 0 _L38=true:=by decide +kernel
private theorem _c38 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L38 i).rs:=FQ.applyCW e 0 _L38 _H38 i
private abbrev _L39:List FQ.C:=[⟨[_rbt,_rt,_rbU,_r0,_ri,_ra,_rg,_rU,_rA,_rE,_re,_rr,_rbm,_rd,_rc],[7,-480767,362034,167982,6307,26257,144095,181017,420723,211606,85,318431,318431,106825,108080]⟩,⟨[_rbt,_rt,_ri,_rb,_ra,_rg,_rn,_rm,_rE,_rB,_rr,_rR,_rd,_rq],[5,-871607,4505,77518,18755,102925,103499,77200,99428,222559,_w0,145786,50444,_w0]⟩,⟨[_rbt,_rt,_rb9,_ri,_rb,_ra,_rl,_rn,_rE,_rp,_rr,_rR,_rd,_rq,_rc],[2,101950,96906,1802,60079,7502,48453,80162,20390,41170,30877,68005,10487,30877,30880]⟩,⟨[_rbt,_rt,_ri,_rb,_ra,_rg,_rA,_rn,_rba,_rr,_rR,_rd,_rq,_rc],[5,-379083,4505,77518,18755,102925,145359,103499,99428,_w0,145786,50444,_w0,77200]⟩,⟨[_rbt,_rt,_ri,_rb,_ra,_rg,_rn,_rB,_rm,_rE,_rr,_rR,_rd,_rq],[5,-871607,4505,77518,18755,102925,103499,222559,77200,99428,_w0,145786,50444,_w0]⟩,⟨[_rbt,_rt,_rb9,_ri,_rb,_ra,_rg,_rl,_rn,_rK,_rm,_rbe,_rR,_rd],[3,430819,299744,2703,136434,11253,61755,_w0,181997,46311,46320,292,117446,292]⟩,⟨[_rbt,_rj,_rt,_r1,_ra,_rg,_rm,_rbk,_re,_rr,_rM,_rR,_rq,_rc],[3,2703,-51437,105638,11253,61755,22327,22500,14947,35152,68464,149571,35152,23993]⟩]
private theorem _H39:FQ.allOkW 0 _L39=true:=by decide +kernel
private theorem _c39 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L39 i).rs:=FQ.applyCW e 0 _L39 _H39 i
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h fund:ℤ}
def Q75E1150 : EdgeRate70 :=⟨1,5002,-4999,-3073,4754,-9999,2049,4753,1538,415⟩
private theorem Q75E1150x0 (o:EdgeCore70 i v k r e w g a c x D h) (p:EdgeCase070 i v k r e w g a c x D h)
 (L:h=8) (d:0<=fund) (P:8*k-4*w-34-31*i<=fund):0<=Q75E1150.value i v k r e g c x D+105*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2]
 obtain ⟨N,q,V,s,M,j,n,m,t,F,S,T,B⟩:=o
 obtain ⟨E,U,f,A,u,y,C,G,W,H⟩:=p
 have hg:¬0<g:=by clear * - E L;omega
 suffices ans:0<=(1)*k+(5002)*r+(-4999)*e+(-3073)*g+(4754)*i+(-9999)*v+(2049)*D+(4753)*0+(1538)*c+(415)*x+(105)*fund by
  simp only[EdgeRate70.value,Q75E1150,if_neg hg]
  exact _qLB fun _J=>_c0 _E 0 _J ans
 by_contra! hn
 have K:1+(1)*k+(5002)*r+(-4999)*e+(-3073)*g+(4754)*i+(-9999)*v+(2049)*D+(4753)*0+(1538)*c+(415)*x+(105)*fund≤0:=by clear * - hn;omega
 obtain f|f:=f
 .obtain H|H|H:=H
  .obtain l|l:=lt_or_ge ((r-e)/2) 0
   .exact _c0 _E 1 l B.2 M j
   .obtain W|W|W:=W
    .exact _c0 _E 2 K L d S E.2 f V W H M n m F
    .obtain A|A:=A
     .exact _c0 _E 3 K P L l N S B.1 E.2 U A W H M F
     .obtain O|O:=lt_or_ge ((r-e)/2) 1
      .exact _c0 _E 4 O B.2 A.1 M
      .exact _c0 _E 5 K P L O N S B.1 E.2 A.1 A.2 V W H F
    .obtain A|A:=A
     .exact _c0 _E 6 K l d N S B.1 E.2 U f A H m F
     .obtain O|O:=lt_or_ge ((r-e)/2) 1
      .exact _c0 _E 4 O B.2 A.1 M
      .exact _c0 _E 7 K O d N S B.1 E.2 f V W.2 H m F
  .exact _c0 _E 8 K L d S T E.2 f V H M n m F
  .obtain G|G|G|G:=G
   .obtain Q|Q:=lt_or_ge ((r-e)/2) 0
    .exact _c0 _E 1 Q B.2 M j
    .obtain A|A:=A
     .exact _c0 _E 9 K P L Q N S B.1 E.2 U A G H M F
     .obtain O|O:=lt_or_ge ((r-e)/2) 1
      .exact _c0 _E 4 O B.2 A.1 M
      .exact _c0 _E 10 K P L O N S B.1 E.2 A.1 A.2 V G H F
   .exact _c0 _E 11 L G H
   .obtain Q|Q:=lt_or_ge ((r-e)/2) 0
    .exact _c0 _E 1 Q B.2 M j
    .obtain A|A:=A
     .obtain C|C|C|C:=C
      .exact _c0 _E 12 K P L N S T E.2 U A C G M F
      .exact _c0 _E 13 K P L Q N S T B.1 E.2 U A C G F
      .exact _c0 _E 14 K P L S T E.2 U A C V G M F
      .exact _c0 _E 15 K P L Q N S T B.1 E.2 U A C G F
     .obtain O|O:=lt_or_ge ((r-e)/2) 1
      .exact _c0 _E 4 O B.2 A.1 M
      .exact _c0 _E 16 K P L O N S T B.1 E.2 A.1 A.2 V G F
   .obtain Q|Q:=lt_or_ge ((r-e)/2) 0
    .exact _c0 _E 1 Q B.2 M j
    .obtain C|C|C|C:=C
     .obtain A|A:=A
      .exact _c0 _E 17 K P L N T E.2 U A C G H M F
      .obtain b|b:=lt_or_ge ((r-e)/2) 1
       .exact _c0 _E 4 b B.2 C M
       .exact _c0 _E 18 K P L b N T B.1 E.2 A.1 A.2 V G H F
     .obtain A|A:=A
      .exact _c0 _E 19 K P L Q N T B.1 E.2 U A C G H F
      .exact _c0 _E 20 A.1 C
     .obtain A|A:=A
      .exact _c0 _E 21 K L d T E.2 U A C V G H M F
      .exact _c0 _E 22 A.2 C
     .obtain A|A:=A
      .exact _c0 _E 23 K P L Q N T B.1 E.2 U A C G H F
      .obtain b|b:=lt_or_ge ((r-e)/2) 1
       .exact _c0 _E 4 b B.2 A.1 M
       .exact _c0 _E 18 K P L b N T B.1 E.2 A.1 A.2 V G H F
 .obtain H|H|H:=H
  .obtain l|l:=lt_or_ge ((r-e)/2) 0
   .exact _c0 _E 1 l B.2 M j
   .obtain W|W|W:=W
    .exact _c0 _E 24 K L d N S E.2 f V W H M m F
    .obtain A|A:=A
     .exact _c0 _E 3 K P L l N S B.1 E.2 U A W H M F
     .obtain O|O:=lt_or_ge ((r-e)/2) 1
      .exact _c0 _E 4 O B.2 A.1 M
      .exact _c0 _E 5 K P L O N S B.1 E.2 A.1 A.2 V W H F
    .obtain A|A:=A
     .exact _c0 _E 25 K l d N S B.1 E.2 f A H j m F
     .obtain O|O:=lt_or_ge ((r-e)/2) 1
      .exact _c0 _E 4 O B.2 A.1 M
      .exact _c0 _E 26 K O d N S B.1 E.2 A.1 A.2 V W.1 H F
  .exact _c0 _E 27 K L d N S T E.2 f V H M m F
  .obtain G|G|G|G:=G
   .obtain Q|Q:=lt_or_ge ((r-e)/2) 0
    .exact _c0 _E 1 Q B.2 M j
    .obtain A|A:=A
     .exact _c0 _E 9 K P L Q N S B.1 E.2 U A G H M F
     .obtain O|O:=lt_or_ge ((r-e)/2) 1
      .exact _c0 _E 4 O B.2 A.1 M
      .exact _c0 _E 10 K P L O N S B.1 E.2 A.1 A.2 V G H F
   .exact _c0 _E 11 L G H
   .obtain Q|Q:=lt_or_ge ((r-e)/2) 0
    .exact _c0 _E 1 Q B.2 M j
    .obtain A|A:=A
     .obtain C|C|C|C:=C
      .exact _c0 _E 12 K P L N S T E.2 U A C G M F
      .exact _c0 _E 13 K P L Q N S T B.1 E.2 U A C G F
      .exact _c0 _E 14 K P L S T E.2 U A C V G M F
      .exact _c0 _E 15 K P L Q N S T B.1 E.2 U A C G F
     .obtain O|O:=lt_or_ge ((r-e)/2) 1
      .exact _c0 _E 4 O B.2 A.1 M
      .exact _c0 _E 16 K P L O N S T B.1 E.2 A.1 A.2 V G F
   .obtain Q|Q:=lt_or_ge ((r-e)/2) 0
    .exact _c0 _E 1 Q B.2 M j
    .obtain C|C|C|C:=C
     .obtain A|A:=A
      .exact _c0 _E 17 K P L N T E.2 U A C G H M F
      .obtain b|b:=lt_or_ge ((r-e)/2) 1
       .exact _c0 _E 4 b B.2 C M
       .exact _c0 _E 18 K P L b N T B.1 E.2 A.1 A.2 V G H F
     .obtain A|A:=A
      .exact _c0 _E 19 K P L Q N T B.1 E.2 U A C G H F
      .exact _c0 _E 20 A.1 C
     .obtain A|A:=A
      .exact _c0 _E 21 K L d T E.2 U A C V G H M F
      .exact _c0 _E 22 A.2 C
     .obtain A|A:=A
      .exact _c0 _E 23 K P L Q N T B.1 E.2 U A C G H F
      .obtain b|b:=lt_or_ge ((r-e)/2) 1
       .exact _c0 _E 4 b B.2 A.1 M
       .exact _c0 _E 18 K P L b N T B.1 E.2 A.1 A.2 V G H F
private theorem Q75E1150x1 (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=8) (F:0<=fund) (S:8*k-4*w-34-31*i<=fund):0<=Q75E1150.value i v k r e g c x D+105*fund:=by
 obtain ⟨G,T,H,U,K,V,L,W,b,M,N,O,d⟩:=C
 obtain ⟨B,f,j,l,m,n,o,p,q,s,t,P,u,y,z,Ua⟩:=E
 have hg:0<g:=by clear * - B A;omega
 suffices ans:0<=(1)*k+(5002)*r+(-4999)*e+(-3073)*g+(4754)*i+(-9999)*v+(2049)*D+(4753)*e+(1538)*c+(415)*x+(105)*fund by
  simp only[EdgeRate70.value,Q75E1150,if_pos hg]
  exact _qLB fun _J=>_c0 [r,e,g,k,v,i,x,c,D,0,0,fund] 28 _J ans
 by_contra! hn
 have Q:1+(1)*k+(5002)*r+(-4999)*e+(-3073)*g+(4754)*i+(-9999)*v+(2049)*D+(4753)*e+(1538)*c+(415)*x+(105)*fund≤0:=by clear * - hn;omega
 exact _c0 [r,e,g,k,v,i,x,c,D,0,h,fund] 29 Q A F G N O B H P K L M
private theorem Q75E1150x2 (m:EdgeCore70 i v k r e w g a c x D h) (n:EdgeCase270 i v k r e w g a c x D h)
 (B:h=8) (C:0<=fund) (p:8*k-4*w-34-31*i<=fund):0<=Q75E1150.value i v k r e g c x D+105*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2,a]
 obtain ⟨L,q,V,s,N,W,t,E,o,l,F,u,P⟩:=m
 obtain ⟨f,b,M,T,A,y,z,Ua,Ub,Uc,Ud,G,S,Q,H,Ue,Uf,O⟩:=n
 have hg:0<g:=by clear * - f B;omega
 suffices ans:0<=(1)*k+(5002)*r+(-4999)*e+(-3073)*g+(4754)*i+(-9999)*v+(2049)*D+(4753)*e+(1538)*c+(415)*x+(105)*fund by
  simp only[EdgeRate70.value,Q75E1150,if_pos hg]
  exact _qLB fun _J=>_c0 _E 28 _J ans
 by_contra! hn
 have K:1+(1)*k+(5002)*r+(-4999)*e+(-3073)*g+(4754)*i+(-9999)*v+(2049)*D+(4753)*e+(1538)*c+(415)*x+(105)*fund≤0:=by clear * - hn;omega
 obtain O|O|O|O:=O
 .obtain A|A|A:=A
  .obtain Q|Q:=Q
   .obtain U|U:=lt_or_ge ((r-e)/2) 0
    .exact _c0 _E 1 U P.2 N W
    .obtain H|H:=H
     .exact _c0 _E 30 K B U C L F P.1 T A G.1 S H W E
     .obtain j|j:=lt_or_ge ((r-e)/2) 1
      .exact _c0 _E 4 j P.2 H N
      .exact _c0 _E 31 K B j C L F P.1 b T A V G.1 Q E
   .exact _c1 _E 0 K B C L F T A V G.1 S Q N E
  .exact _c1 _E 1 B A O
  .exact _c1 _E 2 K B C L F b A G.1 S O N W E
 .obtain d|d:=lt_or_ge ((r-e)/2) 0
  .exact _c0 _E 1 d P.2 N W
  .obtain H|H:=H
   .obtain M|M:=M
    .obtain A|A|A:=A
     .exact _c0 _E 30 K B d C L F P.1 T A G.1 S H W E
     .exact _c1 _E 3 B M A
     .exact _c1 _E 4 K B C L F M A G.1 S H N W E
    .exact _c1 _E 5 K B d C L F P.1 M T G.1 H O W E
   .obtain U|U:=lt_or_ge ((r-e)/2) 1
    .exact _c0 _E 4 U P.2 H N
    .obtain M|M:=M
     .obtain A|A|A:=A
      .obtain Q|Q:=Q
       .exact _c0 _E 31 K B U C L F P.1 b T A V G.1 Q E
       .exact _c1 _E 0 K B C L F T A V G.1 S Q N E
      .exact _c1 _E 3 B M A
      .exact _c1 _E 6 K B C L F M A V G.1 S H N E
     .exact _c1 _E 7 K B U C L F P.1 b M T V G.1 O E
 .exact _c1 _E 8 K B C L F f b G.2 S O N E o l
 .exact _c1 _E 9 K B C F f b V G.1 S O N E l
private theorem Q75E1150x3 (q:EdgeCore70 i v k r e w g a c x D h) (s:EdgeCase370 i v k r e w g a c x D h)
 (B:h=8) (P:0<=fund) (j:8*k-4*w-34-31*i<=fund):0<=Q75E1150.value i v k r e g c x D+105*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2,a]
 obtain ⟨T,n,K,u,U,y,z,C,L,f,F,M,N⟩:=q
 obtain ⟨W,l,O,Q,Ua,G,Ub,Uc,Ud,Ue,A,E,m,t,S⟩:=s
 have hg:0<g:=by clear * - W B;omega
 suffices ans:0<=(1)*k+(5002)*r+(-4999)*e+(-3073)*g+(4754)*i+(-9999)*v+(2049)*D+(4753)*e+(1538)*c+(415)*x+(105)*fund by
  simp only[EdgeRate70.value,Q75E1150,if_pos hg]
  exact _qLB fun _J=>_c0 _E 28 _J ans
 by_contra! hn
 have H:1+(1)*k+(5002)*r+(-4999)*e+(-3073)*g+(4754)*i+(-9999)*v+(2049)*D+(4753)*e+(1538)*c+(415)*x+(105)*fund≤0:=by clear * - hn;omega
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
theorem Q75E1150good (height:h=8):Q75E1150.Good72 105 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact Q75E1150x0 base cur height pos floor
 .exact Q75E1150x1 base cur height pos floor
 .exact Q75E1150x2 base cur height pos floor
 .exact Q75E1150x3 base cur height pos floor
def Q75E1188 : EdgeRate70 :=⟨1,891846,-891843,-525550,833787,-999999,350367,1,262776,70961⟩
private theorem Q75E1188x0 (n:EdgeCore70 i v k r e w g a c x D h) (o:EdgeCase070 i v k r e w g a c x D h)
 (K:h=8) (W:0<=fund) (N:8*k-4*w-34-31*i<=fund):0<=Q75E1188.value i v k r e g c x D+17740*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2]
 obtain ⟨M,p,T,q,L,b,m,j,s,E,P,S,Q⟩:=n
 obtain ⟨C,U,d,A,t,u,B,F,V,G⟩:=o
 have hg:¬0<g:=by clear * - C K;omega
 suffices ans:0<=(1)*k+(891846)*r+(-891843)*e+(-525550)*g+(833787)*i+(-999999)*v+(350367)*D+(1)*0+(262776)*c+(70961)*x+(17740)*fund by
  simp only[EdgeRate70.value,Q75E1188,if_neg hg]
  exact _qLB fun _J=>_c2 _E 1 _J ans
 by_contra! hn
 have H:1+(1)*k+(891846)*r+(-891843)*e+(-525550)*g+(833787)*i+(-999999)*v+(350367)*D+(1)*0+(262776)*c+(70961)*x+(17740)*fund≤0:=by clear * - hn;omega
 obtain d|d:=d
 .obtain G|G|G:=G
  .obtain f|f:=lt_or_ge ((r-e)/2) 0
   .exact _c0 _E 1 f Q.2 L b
   .obtain V|V|V:=V
    .exact _c2 _E 2 H K W P C.2 d T V G L m j E
    .obtain A|A:=A
     .exact _c2 _E 3 H N K f M P Q.1 C.2 U A V G L E
     .exact _c2 _E 4 H N K M P C.2 A.1 A.2 T V G L E
    .obtain A|A:=A
     .exact _c2 _E 5 H f W M P Q.1 C.2 d A G b j E
     .obtain l|l:=lt_or_ge ((r-e)/2) 1
      .exact _c0 _E 4 l Q.2 A.1 L
      .exact _c2 _E 6 H l W M P Q.1 C.2 d T V.2 G j E
  .exact _c2 _E 7 H K W P S C.2 d T G L m j E
  .obtain F|F|F|F:=F
   .obtain O|O:=lt_or_ge ((r-e)/2) 0
    .exact _c0 _E 1 O Q.2 L b
    .obtain A|A:=A
     .exact _c2 _E 8 H N K O M P Q.1 C.2 U A F G L E
     .exact _c2 _E 9 H N K M P C.2 A.1 A.2 T F G L E
   .exact _c0 _E 11 K F G
   .obtain O|O:=lt_or_ge ((r-e)/2) 0
    .exact _c0 _E 1 O Q.2 L b
    .obtain A|A:=A
     .obtain B|B|B|B:=B
      .exact _c2 _E 10 H N K M P S C.2 U A B F L E
      .exact _c2 _E 11 H N K O M P S Q.1 C.2 U A B F E
      .exact _c2 _E 12 H N K P S C.2 U A B T F L E
      .exact _c2 _E 13 H N K O M P S Q.1 C.2 U A B F E
     .exact _c2 _E 14 H N K M P S C.2 A.1 A.2 T F L E
   .obtain O|O:=lt_or_ge ((r-e)/2) 0
    .exact _c0 _E 1 O Q.2 L b
    .obtain B|B|B|B:=B
     .obtain A|A:=A
      .exact _c2 _E 15 H N K M S C.2 U A B F G L E
      .exact _c2 _E 16 H N K M S C.2 A.1 A.2 T F G L E
     .obtain A|A:=A
      .exact _c2 _E 17 H N K O M S Q.1 C.2 U A B F G E
      .exact _c0 _E 20 A.1 B
     .obtain A|A:=A
      .exact _c2 _E 18 H K W S C.2 U A B T F G L E
      .exact _c0 _E 22 A.2 B
     .obtain A|A:=A
      .exact _c2 _E 19 H N K O M S Q.1 C.2 U A B F G E
      .exact _c2 _E 16 H N K M S C.2 A.1 A.2 T F G L E
 .obtain G|G|G:=G
  .obtain f|f:=lt_or_ge ((r-e)/2) 0
   .exact _c0 _E 1 f Q.2 L b
   .obtain V|V|V:=V
    .exact _c2 _E 20 H K W M P C.2 d T V G L j E
    .obtain A|A:=A
     .exact _c2 _E 3 H N K f M P Q.1 C.2 U A V G L E
     .exact _c2 _E 4 H N K M P C.2 A.1 A.2 T V G L E
    .obtain A|A:=A
     .exact _c2 _E 21 H f W M P Q.1 C.2 d A G b j E
     .obtain l|l:=lt_or_ge ((r-e)/2) 1
      .exact _c0 _E 4 l Q.2 A.1 L
      .exact _c2 _E 22 H l W M P Q.1 C.2 A.1 A.2 T V.1 G E
  .exact _c2 _E 23 H K W M P S C.2 d T G L j E
  .obtain F|F|F|F:=F
   .obtain O|O:=lt_or_ge ((r-e)/2) 0
    .exact _c0 _E 1 O Q.2 L b
    .obtain A|A:=A
     .exact _c2 _E 8 H N K O M P Q.1 C.2 U A F G L E
     .exact _c2 _E 9 H N K M P C.2 A.1 A.2 T F G L E
   .exact _c0 _E 11 K F G
   .obtain O|O:=lt_or_ge ((r-e)/2) 0
    .exact _c0 _E 1 O Q.2 L b
    .obtain A|A:=A
     .obtain B|B|B|B:=B
      .exact _c2 _E 10 H N K M P S C.2 U A B F L E
      .exact _c2 _E 11 H N K O M P S Q.1 C.2 U A B F E
      .exact _c2 _E 12 H N K P S C.2 U A B T F L E
      .exact _c2 _E 13 H N K O M P S Q.1 C.2 U A B F E
     .exact _c2 _E 14 H N K M P S C.2 A.1 A.2 T F L E
   .obtain O|O:=lt_or_ge ((r-e)/2) 0
    .exact _c0 _E 1 O Q.2 L b
    .obtain B|B|B|B:=B
     .obtain A|A:=A
      .exact _c2 _E 15 H N K M S C.2 U A B F G L E
      .exact _c2 _E 16 H N K M S C.2 A.1 A.2 T F G L E
     .obtain A|A:=A
      .exact _c2 _E 17 H N K O M S Q.1 C.2 U A B F G E
      .exact _c0 _E 20 A.1 B
     .obtain A|A:=A
      .exact _c2 _E 18 H K W S C.2 U A B T F G L E
      .exact _c0 _E 22 A.2 B
     .obtain A|A:=A
      .exact _c2 _E 19 H N K O M S Q.1 C.2 U A B F G E
      .exact _c2 _E 16 H N K M S C.2 A.1 A.2 T F G L E
private theorem Q75E1188x1 (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=8) (T:0<=fund) (F:8*k-4*w-34-31*i<=fund):0<=Q75E1188.value i v k r e g c x D+17740*fund:=by
 obtain ⟨G,U,H,V,K,W,L,M,b,N,O,P,d⟩:=C
 obtain ⟨B,f,j,l,m,n,o,p,q,s,t,Q,u,y,z,Ua⟩:=E
 have hg:0<g:=by clear * - B A;omega
 suffices ans:0<=(1)*k+(891846)*r+(-891843)*e+(-525550)*g+(833787)*i+(-999999)*v+(350367)*D+(1)*e+(262776)*c+(70961)*x+(17740)*fund by
  simp only[EdgeRate70.value,Q75E1188,if_pos hg]
  exact _qLB fun _J=>_c2 [r,e,g,k,v,i,x,c,D,0,0,fund] 24 _J ans
 by_contra! hn
 have S:1+(1)*k+(891846)*r+(-891843)*e+(-525550)*g+(833787)*i+(-999999)*v+(350367)*D+(1)*e+(262776)*c+(70961)*x+(17740)*fund≤0:=by clear * - hn;omega
 exact _c2 [r,e,g,k,v,i,x,c,D,w,h,fund] 25 S F A G O P B H Q K L M N
private theorem Q75E1188x2 (n:EdgeCore70 i v k r e w g a c x D h) (o:EdgeCase270 i v k r e w g a c x D h)
 (B:h=8) (M:0<=fund) (l:8*k-4*w-34-31*i<=fund):0<=Q75E1188.value i v k r e g c x D+17740*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2,a]
 obtain ⟨O,q,U,s,E,W,t,F,p,m,G,u,Q⟩:=n
 obtain ⟨f,b,N,T,A,y,z,Ua,Ub,Uc,Ud,H,S,C,K,Ue,Uf,P⟩:=o
 have hg:0<g:=by clear * - f B;omega
 suffices ans:0<=(1)*k+(891846)*r+(-891843)*e+(-525550)*g+(833787)*i+(-999999)*v+(350367)*D+(1)*e+(262776)*c+(70961)*x+(17740)*fund by
  simp only[EdgeRate70.value,Q75E1188,if_pos hg]
  exact _qLB fun _J=>_c2 _E 24 _J ans
 by_contra! hn
 have L:1+(1)*k+(891846)*r+(-891843)*e+(-525550)*g+(833787)*i+(-999999)*v+(350367)*D+(1)*e+(262776)*c+(70961)*x+(17740)*fund≤0:=by clear * - hn;omega
 obtain P|P|P|P:=P
 .obtain A|A|A:=A
  .obtain C|C:=C
   .obtain V|V:=lt_or_ge ((r-e)/2) 0
    .exact _c0 _E 1 V Q.2 E W
    .obtain K|K:=K
     .exact _c2 _E 26 L B V M O G Q.1 T A H.1 S C K F
     .obtain j|j:=lt_or_ge ((r-e)/2) 1
      .exact _c0 _E 4 j Q.2 K E
      .exact _c2 _E 27 L B j M O G Q.1 b T A U H.1 C F
   .exact _c2 _E 28 L B M O G T A U H.1 S C E F
  .exact _c1 _E 1 B A P
  .exact _c2 _E 29 L B M O G A U H.1 S P E W F
 .obtain d|d:=lt_or_ge ((r-e)/2) 0
  .exact _c0 _E 1 d Q.2 E W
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
    .exact _c0 _E 4 V Q.2 K E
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
private theorem Q75E1188x3 (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase370 i v k r e w g a c x D h)
 (B:h=8) (L:0<=fund) (m:8*k-4*w-34-31*i<=fund):0<=Q75E1188.value i v k r e g c x D+17740*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2,a]
 obtain ⟨M,n,U,o,E,p,q,F,N,V,G,O,S⟩:=j
 obtain ⟨T,s,P,Q,t,A,u,y,z,Ua,Ub,C,W,b,H⟩:=l
 have hg:0<g:=by clear * - T B;omega
 suffices ans:0<=(1)*k+(891846)*r+(-891843)*e+(-525550)*g+(833787)*i+(-999999)*v+(350367)*D+(1)*e+(262776)*c+(70961)*x+(17740)*fund by
  simp only[EdgeRate70.value,Q75E1188,if_pos hg]
  exact _qLB fun _J=>_c2 _E 24 _J ans
 by_contra! hn
 have K:1+(1)*k+(891846)*r+(-891843)*e+(-525550)*g+(833787)*i+(-999999)*v+(350367)*D+(1)*e+(262776)*c+(70961)*x+(17740)*fund≤0:=by clear * - hn;omega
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
theorem Q75E1188good (height:h=8):Q75E1188.Good72 17740 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact Q75E1188x0 base cur height pos floor
 .exact Q75E1188x1 base cur height pos floor
 .exact Q75E1188x2 base cur height pos floor
 .exact Q75E1188x3 base cur height pos floor
def Q75E1089 : EdgeRate70 :=⟨727,4642,-5362,-3264,6856,-6488,2177,10001,1633,364⟩
private theorem Q75E1089x0 (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase070 i v k r e w g a c x D h)
 (N:h=16) (n:0<=fund) (o:8*k-4*w-34-31*i<=fund):0<=Q75E1089.value i v k r e g c x D+0*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2]
 obtain ⟨K,p,S,q,L,f,j,V,s,E,P,Q,M⟩:=l
 obtain ⟨C,U,W,A,t,u,B,O,T,G⟩:=m
 have hg:¬0<g:=by clear * - C N;omega
 suffices ans:0<=(727)*k+(4642)*r+(-5362)*e+(-3264)*g+(6856)*i+(-6488)*v+(2177)*D+(10001)*0+(1633)*c+(364)*x by
  simp only[EdgeRate70.value,Q75E1089,if_neg hg]
  exact _qLB fun _J=>_c3 _E 13 _J ans
 by_contra! hn
 have F:1+(727)*k+(4642)*r+(-5362)*e+(-3264)*g+(6856)*i+(-6488)*v+(2177)*D+(10001)*0+(1633)*c+(364)*x<=0:=by clear * - hn;omega
 obtain G|G|G:=G
 .obtain d|d:=lt_or_ge ((r-e)/2) 0
  .exact _c0 _E 1 d M.2 L f
  .obtain T|T|T:=T
   .obtain W|W:=W
    .exact _c3 _E 14 F N P C.2 W S T G L j V E
    .exact _c3 _E 15 F N K P C.2 W S T G L V E
   .exact _c3 _E 16 F N d K P M.1 C.2 U S T G L E
   .obtain B|B|B|B:=B
    .obtain A|A:=A
     .exact _c3 _E 17 F K P C.2 A B T.1 G L V E
     .obtain H|H:=lt_or_ge ((r-e)/2) 1
      .exact _c0 _E 4 H M.2 B L
      .exact _c3 _E 18 F H K P M.1 C.2 A.1 A.2 S T.1 G E
    .obtain A|A:=A
     .exact _c3 _E 19 F d K P M.1 C.2 A B T.1 G V E
     .exact _c0 _E 20 A.1 B
    .exact _c3 _E 20 F P C.2 U B S T.2 G L V E
    .obtain A|A:=A
     .exact _c3 _E 21 F d K P M.1 C.2 A B T.1 G V E
     .obtain H|H:=lt_or_ge ((r-e)/2) 1
      .exact _c0 _E 4 H M.2 A.1 L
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
   .exact _c0 _E 1 b M.2 L f
   .obtain B|B|B|B:=B
    .obtain A|A:=A
     .exact _c3 _E 28 F N K P Q C.2 U A B O L E
     .obtain H|H:=lt_or_ge ((r-e)/2) 1
      .exact _c0 _E 4 H M.2 B L
      .exact _c3 _E 29 F N H K P Q M.1 C.2 A.1 A.2 S O E
    .obtain A|A:=A
     .exact _c3 _E 30 F N b K P Q M.1 C.2 U A B O E
     .exact _c0 _E 20 A.1 B
    .obtain A|A:=A
     .exact _c3 _E 31 F N K P Q C.2 U A B O L E
     .exact _c0 _E 22 A.2 B
    .obtain A|A:=A
     .exact _c4 _E 0 F N b K P Q M.1 C.2 U A B O E
     .obtain H|H:=lt_or_ge ((r-e)/2) 1
      .exact _c0 _E 4 H M.2 A.1 L
      .exact _c3 _E 29 F N H K P Q M.1 C.2 A.1 A.2 S O E
  .obtain b|b:=lt_or_ge ((r-e)/2) 0
   .exact _c0 _E 1 b M.2 L f
   .obtain B|B|B|B:=B
    .obtain A|A:=A
     .exact _c4 _E 1 F N K Q C.2 U A B O G L E
     .obtain H|H:=lt_or_ge ((r-e)/2) 1
      .exact _c0 _E 4 H M.2 B L
      .exact _c4 _E 2 F N H K Q M.1 C.2 A.1 A.2 S O G E
    .obtain A|A:=A
     .exact _c4 _E 3 F N b K Q M.1 C.2 U A B O G E
     .exact _c0 _E 20 A.1 B
    .obtain A|A:=A
     .exact _c4 _E 4 F N K Q C.2 U A B O G L E
     .exact _c0 _E 22 A.2 B
    .obtain A|A:=A
     .exact _c4 _E 5 F N b K Q M.1 C.2 U A B O G E
     .obtain H|H:=lt_or_ge ((r-e)/2) 1
      .exact _c0 _E 4 H M.2 A.1 L
      .exact _c4 _E 2 F N H K Q M.1 C.2 A.1 A.2 S O G E
private theorem Q75E1089x1 (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=16) (Q:0<=fund) (S:8*k-4*w-34-31*i<=fund):0<=Q75E1089.value i v k r e g c x D+0*fund:=by
 obtain ⟨F,T,G,U,V,W,H,b,d,K,L,M,f⟩:=C
 obtain ⟨B,N,j,l,m,n,o,p,q,s,t,O,u,y,z,Ua⟩:=E
 have hg:0<g:=by clear * - B A;omega
 suffices ans:0<=(727)*k+(4642)*r+(-5362)*e+(-3264)*g+(6856)*i+(-6488)*v+(2177)*D+(10001)*e+(1633)*c+(364)*x by
  simp only[EdgeRate70.value,Q75E1089,if_pos hg]
  exact _qLB fun _J=>_c4 [r,e,g,k,v,i,x,c,D,0,0,fund] 6 _J ans
 by_contra! hn
 have P:1+(727)*k+(4642)*r+(-5362)*e+(-3264)*g+(6856)*i+(-6488)*v+(2177)*D+(10001)*e+(1633)*c+(364)*x<=0:=by clear * - hn;omega
 exact _c4 [r,e,g,k,v,i,x,c,D,0,h] 7 P A F L M B N G O H K
private theorem Q75E1089x2 (V:EdgeCore70 i v k r e w g a c x D h) (W:EdgeCase270 i v k r e w g a c x D h)
 (C:h=16) (j:0<=fund) (l:8*k-4*w-34-31*i<=fund):0<=Q75E1089.value i v k r e g c x D+0*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,0,a]
 obtain ⟨F,m,Q,b,d,S,n,G,f,U,H,o,p⟩:=V
 obtain ⟨T,K,O,P,A,q,s,t,u,y,z,L,N,Ua,B,Ub,Uc,E⟩:=W
 have hg:0<g:=by clear * - T C;omega
 suffices ans:0<=(727)*k+(4642)*r+(-5362)*e+(-3264)*g+(6856)*i+(-6488)*v+(2177)*D+(10001)*e+(1633)*c+(364)*x by
  simp only[EdgeRate70.value,Q75E1089,if_pos hg]
  exact _qLB fun _J=>_c4 _E 6 _J ans
 by_contra! hn
 have M:1+(727)*k+(4642)*r+(-5362)*e+(-3264)*g+(6856)*i+(-6488)*v+(2177)*D+(10001)*e+(1633)*c+(364)*x<=0:=by clear * - hn;omega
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
private theorem Q75E1089x3 (m:EdgeCore70 i v k r e w g a c x D h) (n:EdgeCase370 i v k r e w g a c x D h)
 (B:h=16) (q:0<=fund) (s:8*k-4*w-34-31*i<=fund):0<=Q75E1089.value i v k r e g c x D+0*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2,a]
 obtain ⟨H,d,o,P,p,t,u,E,L,Q,F,M,O⟩:=m
 obtain ⟨T,V,N,S,y,C,z,Ua,Ub,Uc,A,K,f,j,b⟩:=n
 have hg:0<g:=by clear * - T B;omega
 suffices ans:0<=(727)*k+(4642)*r+(-5362)*e+(-3264)*g+(6856)*i+(-6488)*v+(2177)*D+(10001)*e+(1633)*c+(364)*x by
  simp only[EdgeRate70.value,Q75E1089,if_pos hg]
  exact _qLB fun _J=>_c4 _E 6 _J ans
 by_contra! hn
 have G:1+(727)*k+(4642)*r+(-5362)*e+(-3264)*g+(6856)*i+(-6488)*v+(2177)*D+(10001)*e+(1633)*c+(364)*x<=0:=by clear * - hn;omega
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
theorem Q75E1089good (height:h=16):Q75E1089.Good72 0 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact Q75E1089x0 base cur height pos floor
 .exact Q75E1089x1 base cur height pos floor
 .exact Q75E1089x2 base cur height pos floor
 .exact Q75E1089x3 base cur height pos floor
def Q75E532 : EdgeRate70 :=⟨1,5002,-4999,-3079,4517,-6088,2054,10001,1541,377⟩
private theorem Q75E532x0 (n:EdgeCore70 i v k r e w g a c x D h) (o:EdgeCase070 i v k r e w g a c x D h)
 (K:h=16) (l:0<=fund) (M:8*k-4*w-34-31*i<=fund):0<=Q75E532.value i v k r e g c x D+94*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2]
 obtain ⟨N,p,U,q,L,b,m,f,s,F,O,P,Q⟩:=n
 obtain ⟨E,S,W,A,t,u,B,C,V,G⟩:=o
 have hg:¬0<g:=by clear * - E K;omega
 suffices ans:0<=(1)*k+(5002)*r+(-4999)*e+(-3079)*g+(4517)*i+(-6088)*v+(2054)*D+(10001)*0+(1541)*c+(377)*x+(94)*fund by
  simp only[EdgeRate70.value,Q75E532,if_neg hg]
  exact _qLB fun _J=>_c5 _E 2 _J ans
 by_contra! hn
 have H:1+(1)*k+(5002)*r+(-4999)*e+(-3079)*g+(4517)*i+(-6088)*v+(2054)*D+(10001)*0+(1541)*c+(377)*x+(94)*fund≤0:=by clear * - hn;omega
 obtain W|W:=W
 .obtain G|G|G:=G
  .obtain d|d:=lt_or_ge ((r-e)/2) 0
   .exact _c0 _E 1 d Q.2 L b
   .obtain V|V|V:=V
    .exact _c5 _E 3 H K l O E.2 W U V G L m f F
    .exact _c5 _E 4 H M K d N O Q.1 E.2 S U V G L F
    .obtain A|A:=A
     .exact _c5 _E 5 H d l N O Q.1 E.2 S W A G f F
     .obtain j|j:=lt_or_ge ((r-e)/2) 1
      .exact _c0 _E 4 j Q.2 A.1 L
      .exact _c5 _E 6 H j l N O Q.1 E.2 W U V.2 G f F
  .exact _c5 _E 7 H K l O P E.2 W U G L m f F
  .obtain C|C|C|C:=C
   .obtain A|A:=A
    .exact _c5 _E 8 H M K N O E.2 S A C G L b F
    .exact _c5 _E 9 H M K N O E.2 A.1 A.2 U C G L F
   .exact _c3 _E 27 K C G
   .obtain T|T:=lt_or_ge ((r-e)/2) 0
    .exact _c0 _E 1 T Q.2 L b
    .obtain A|A:=A
     .obtain B|B|B|B:=B
      .exact _c5 _E 10 H M K N O P E.2 S A B C L F
      .exact _c5 _E 11 H M K T N O P Q.1 E.2 S A B C F
      .exact _c5 _E 12 H M K O P E.2 S A B U C L F
      .exact _c5 _E 13 H M K T N O P Q.1 E.2 S A B C F
     .exact _c5 _E 14 H M K N O P E.2 A.1 A.2 U C L F
   .obtain T|T:=lt_or_ge ((r-e)/2) 0
    .exact _c0 _E 1 T Q.2 L b
    .obtain A|A:=A
     .obtain B|B|B|B:=B
      .exact _c5 _E 15 H M K N P E.2 S A B C G L F
      .exact _c5 _E 16 H M K T N P Q.1 E.2 S A B C G F
      .exact _c5 _E 17 H M K P E.2 S A B U C G L F
      .exact _c5 _E 18 H M K T N P Q.1 E.2 S A B C G F
     .exact _c5 _E 19 H M K N P E.2 A.1 A.2 U C G L F
 .obtain G|G|G:=G
  .obtain d|d:=lt_or_ge ((r-e)/2) 0
   .exact _c0 _E 1 d Q.2 L b
   .obtain V|V|V:=V
    .exact _c5 _E 20 H M K N O E.2 W U V G L f F
    .exact _c5 _E 4 H M K d N O Q.1 E.2 S U V G L F
    .obtain A|A:=A
     .exact _c5 _E 21 H d l N O Q.1 E.2 W A G b f F
     .obtain j|j:=lt_or_ge ((r-e)/2) 1
      .exact _c0 _E 4 j Q.2 A.1 L
      .exact _c5 _E 22 H j l N O Q.1 E.2 A.1 A.2 U V.1 G F
  .exact _c5 _E 23 H M K N O P E.2 W U G L f F
  .obtain C|C|C|C:=C
   .obtain A|A:=A
    .exact _c5 _E 8 H M K N O E.2 S A C G L b F
    .exact _c5 _E 9 H M K N O E.2 A.1 A.2 U C G L F
   .exact _c3 _E 27 K C G
   .obtain T|T:=lt_or_ge ((r-e)/2) 0
    .exact _c0 _E 1 T Q.2 L b
    .obtain A|A:=A
     .obtain B|B|B|B:=B
      .exact _c5 _E 10 H M K N O P E.2 S A B C L F
      .exact _c5 _E 11 H M K T N O P Q.1 E.2 S A B C F
      .exact _c5 _E 12 H M K O P E.2 S A B U C L F
      .exact _c5 _E 13 H M K T N O P Q.1 E.2 S A B C F
     .exact _c5 _E 14 H M K N O P E.2 A.1 A.2 U C L F
   .obtain T|T:=lt_or_ge ((r-e)/2) 0
    .exact _c0 _E 1 T Q.2 L b
    .obtain A|A:=A
     .obtain B|B|B|B:=B
      .exact _c5 _E 15 H M K N P E.2 S A B C G L F
      .exact _c5 _E 16 H M K T N P Q.1 E.2 S A B C G F
      .exact _c5 _E 17 H M K P E.2 S A B U C G L F
      .exact _c5 _E 18 H M K T N P Q.1 E.2 S A B C G F
     .exact _c5 _E 19 H M K N P E.2 A.1 A.2 U C G L F
private theorem Q75E532x1 (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=16) (F:0<=fund) (G:8*k-4*w-34-31*i<=fund):0<=Q75E532.value i v k r e g c x D+94*fund:=by
 obtain ⟨H,T,U,V,W,b,K,L,d,M,N,O,f⟩:=C
 obtain ⟨B,P,j,l,m,n,o,p,q,s,t,Q,u,y,z,Ua⟩:=E
 have hg:0<g:=by clear * - B A;omega
 suffices ans:0<=(1)*k+(5002)*r+(-4999)*e+(-3079)*g+(4517)*i+(-6088)*v+(2054)*D+(10001)*e+(1541)*c+(377)*x+(94)*fund by
  simp only[EdgeRate70.value,Q75E532,if_pos hg]
  exact _qLB fun _J=>_c5 [r,e,g,k,v,i,x,c,D,0,0,fund] 24 _J ans
 by_contra! hn
 have S:1+(1)*k+(5002)*r+(-4999)*e+(-3079)*g+(4517)*i+(-6088)*v+(2054)*D+(10001)*e+(1541)*c+(377)*x+(94)*fund≤0:=by clear * - hn;omega
 exact _c5 [r,e,g,k,v,i,x,c,D,w,h,fund] 25 S G A F H N O B P Q K L M
private theorem Q75E532x2 (d:EdgeCore70 i v k r e w g a c x D h) (f:EdgeCase270 i v k r e w g a c x D h)
 (C:h=16) (F:0<=fund) (V:8*k-4*w-34-31*i<=fund):0<=Q75E532.value i v k r e g c x D+94*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,0,a]
 obtain ⟨N,m,T,j,W,S,n,G,l,b,H,o,p⟩:=d
 obtain ⟨U,K,P,Q,A,q,s,t,u,y,z,L,O,Ua,B,Ub,Uc,E⟩:=f
 have hg:0<g:=by clear * - U C;omega
 suffices ans:0<=(1)*k+(5002)*r+(-4999)*e+(-3079)*g+(4517)*i+(-6088)*v+(2054)*D+(10001)*e+(1541)*c+(377)*x+(94)*fund by
  simp only[EdgeRate70.value,Q75E532,if_pos hg]
  exact _qLB fun _J=>_c5 _E 24 _J ans
 by_contra! hn
 have M:1+(1)*k+(5002)*r+(-4999)*e+(-3079)*g+(4517)*i+(-6088)*v+(2054)*D+(10001)*e+(1541)*c+(377)*x+(94)*fund≤0:=by clear * - hn;omega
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
private theorem Q75E532x3 (o:EdgeCore70 i v k r e w g a c x D h) (p:EdgeCase370 i v k r e w g a c x D h)
 (B:h=16) (K:0<=fund) (q:8*k-4*w-34-31*i<=fund):0<=Q75E532.value i v k r e g c x D+94*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2,a]
 obtain ⟨N,m,b,Q,s,t,u,E,L,U,F,M,P⟩:=o
 obtain ⟨V,d,O,S,y,C,z,Ua,Ub,Uc,A,G,j,n,f⟩:=p
 have hg:0<g:=by clear * - V B;omega
 suffices ans:0<=(1)*k+(5002)*r+(-4999)*e+(-3079)*g+(4517)*i+(-6088)*v+(2054)*D+(10001)*e+(1541)*c+(377)*x+(94)*fund by
  simp only[EdgeRate70.value,Q75E532,if_pos hg]
  exact _qLB fun _J=>_c5 _E 24 _J ans
 by_contra! hn
 have H:1+(1)*k+(5002)*r+(-4999)*e+(-3079)*g+(4517)*i+(-6088)*v+(2054)*D+(10001)*e+(1541)*c+(377)*x+(94)*fund≤0:=by clear * - hn;omega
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
theorem Q75E532good (height:h=16):Q75E532.Good72 94 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact Q75E532x0 base cur height pos floor
 .exact Q75E532x1 base cur height pos floor
 .exact Q75E532x2 base cur height pos floor
 .exact Q75E532x3 base cur height pos floor
def Q75E572 : EdgeRate70 :=⟨1,5002,-4999,-3079,4509,-6095,2054,10001,1541,377⟩
private theorem Q75E572x0 (n:EdgeCore70 i v k r e w g a c x D h) (o:EdgeCase070 i v k r e w g a c x D h)
 (K:h=16) (l:0<=fund) (M:8*k-4*w-34-31*i<=fund):0<=Q75E572.value i v k r e g c x D+94*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2]
 obtain ⟨N,p,U,q,L,b,m,f,s,F,O,P,Q⟩:=n
 obtain ⟨E,S,W,A,t,u,B,C,V,G⟩:=o
 have hg:¬0<g:=by clear * - E K;omega
 suffices ans:0<=(1)*k+(5002)*r+(-4999)*e+(-3079)*g+(4509)*i+(-6095)*v+(2054)*D+(10001)*0+(1541)*c+(377)*x+(94)*fund by
  simp only[EdgeRate70.value,Q75E572,if_neg hg]
  exact _qLB fun _J=>_c6 _E 18 _J ans
 by_contra! hn
 have H:1+(1)*k+(5002)*r+(-4999)*e+(-3079)*g+(4509)*i+(-6095)*v+(2054)*D+(10001)*0+(1541)*c+(377)*x+(94)*fund≤0:=by clear * - hn;omega
 obtain W|W:=W
 .obtain G|G|G:=G
  .obtain d|d:=lt_or_ge ((r-e)/2) 0
   .exact _c0 _E 1 d Q.2 L b
   .obtain V|V|V:=V
    .exact _c6 _E 19 H K l O E.2 W U V G L m f F
    .exact _c6 _E 20 H M K d N O Q.1 E.2 S U V G L F
    .obtain A|A:=A
     .exact _c6 _E 21 H d l N O Q.1 E.2 S W A G f F
     .obtain j|j:=lt_or_ge ((r-e)/2) 1
      .exact _c0 _E 4 j Q.2 A.1 L
      .exact _c6 _E 22 H j l N O Q.1 E.2 W U V.2 G f F
  .exact _c6 _E 23 H K l O P E.2 W U G L m f F
  .obtain C|C|C|C:=C
   .obtain A|A:=A
    .exact _c6 _E 24 H M K N O E.2 S A C G L b F
    .exact _c6 _E 25 H M K N O E.2 A.1 A.2 U C G L F
   .exact _c3 _E 27 K C G
   .obtain T|T:=lt_or_ge ((r-e)/2) 0
    .exact _c0 _E 1 T Q.2 L b
    .obtain A|A:=A
     .obtain B|B|B|B:=B
      .exact _c6 _E 26 H M K N O P E.2 S A B C L F
      .exact _c6 _E 27 H M K T N O P Q.1 E.2 S A B C F
      .exact _c6 _E 28 H M K O P E.2 S A B U C L F
      .exact _c6 _E 29 H M K T N O P Q.1 E.2 S A B C F
     .exact _c6 _E 30 H M K N O P E.2 A.1 A.2 U C L F
   .obtain T|T:=lt_or_ge ((r-e)/2) 0
    .exact _c0 _E 1 T Q.2 L b
    .obtain A|A:=A
     .obtain B|B|B|B:=B
      .exact _c6 _E 31 H M K N P E.2 S A B C G L F
      .exact _c7 _E 0 H M K T N P Q.1 E.2 S A B C G F
      .exact _c7 _E 1 H M K P E.2 S A B U C G L F
      .exact _c7 _E 2 H M K T N P Q.1 E.2 S A B C G F
     .exact _c7 _E 3 H M K N P E.2 A.1 A.2 U C G L F
 .obtain G|G|G:=G
  .obtain d|d:=lt_or_ge ((r-e)/2) 0
   .exact _c0 _E 1 d Q.2 L b
   .obtain V|V|V:=V
    .exact _c7 _E 4 H M K N O E.2 W U V G L f F
    .exact _c6 _E 20 H M K d N O Q.1 E.2 S U V G L F
    .obtain A|A:=A
     .exact _c7 _E 5 H d l N O Q.1 E.2 W A G b f F
     .obtain j|j:=lt_or_ge ((r-e)/2) 1
      .exact _c0 _E 4 j Q.2 A.1 L
      .exact _c7 _E 6 H j l N O Q.1 E.2 A.1 A.2 U V.1 G F
  .exact _c7 _E 7 H M K N O P E.2 W U G L f F
  .obtain C|C|C|C:=C
   .obtain A|A:=A
    .exact _c6 _E 24 H M K N O E.2 S A C G L b F
    .exact _c6 _E 25 H M K N O E.2 A.1 A.2 U C G L F
   .exact _c3 _E 27 K C G
   .obtain T|T:=lt_or_ge ((r-e)/2) 0
    .exact _c0 _E 1 T Q.2 L b
    .obtain A|A:=A
     .obtain B|B|B|B:=B
      .exact _c6 _E 26 H M K N O P E.2 S A B C L F
      .exact _c6 _E 27 H M K T N O P Q.1 E.2 S A B C F
      .exact _c6 _E 28 H M K O P E.2 S A B U C L F
      .exact _c6 _E 29 H M K T N O P Q.1 E.2 S A B C F
     .exact _c6 _E 30 H M K N O P E.2 A.1 A.2 U C L F
   .obtain T|T:=lt_or_ge ((r-e)/2) 0
    .exact _c0 _E 1 T Q.2 L b
    .obtain A|A:=A
     .obtain B|B|B|B:=B
      .exact _c6 _E 31 H M K N P E.2 S A B C G L F
      .exact _c7 _E 0 H M K T N P Q.1 E.2 S A B C G F
      .exact _c7 _E 1 H M K P E.2 S A B U C G L F
      .exact _c7 _E 2 H M K T N P Q.1 E.2 S A B C G F
     .exact _c7 _E 3 H M K N P E.2 A.1 A.2 U C G L F
private theorem Q75E572x1 (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=16) (F:0<=fund) (G:8*k-4*w-34-31*i<=fund):0<=Q75E572.value i v k r e g c x D+94*fund:=by
 obtain ⟨H,T,U,V,W,b,K,L,d,M,N,O,f⟩:=C
 obtain ⟨B,P,j,l,m,n,o,p,q,s,t,Q,u,y,z,Ua⟩:=E
 have hg:0<g:=by clear * - B A;omega
 suffices ans:0<=(1)*k+(5002)*r+(-4999)*e+(-3079)*g+(4509)*i+(-6095)*v+(2054)*D+(10001)*e+(1541)*c+(377)*x+(94)*fund by
  simp only[EdgeRate70.value,Q75E572,if_pos hg]
  exact _qLB fun _J=>_c7 [r,e,g,k,v,i,x,c,D,0,0,fund] 8 _J ans
 by_contra! hn
 have S:1+(1)*k+(5002)*r+(-4999)*e+(-3079)*g+(4509)*i+(-6095)*v+(2054)*D+(10001)*e+(1541)*c+(377)*x+(94)*fund≤0:=by clear * - hn;omega
 exact _c7 [r,e,g,k,v,i,x,c,D,w,h,fund] 9 S G A F H N O B P Q K L M
private theorem Q75E572x2 (d:EdgeCore70 i v k r e w g a c x D h) (f:EdgeCase270 i v k r e w g a c x D h)
 (C:h=16) (F:0<=fund) (V:8*k-4*w-34-31*i<=fund):0<=Q75E572.value i v k r e g c x D+94*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,0,a]
 obtain ⟨N,m,T,j,W,S,n,G,l,b,H,o,p⟩:=d
 obtain ⟨U,K,P,Q,A,q,s,t,u,y,z,L,O,Ua,B,Ub,Uc,E⟩:=f
 have hg:0<g:=by clear * - U C;omega
 suffices ans:0<=(1)*k+(5002)*r+(-4999)*e+(-3079)*g+(4509)*i+(-6095)*v+(2054)*D+(10001)*e+(1541)*c+(377)*x+(94)*fund by
  simp only[EdgeRate70.value,Q75E572,if_pos hg]
  exact _qLB fun _J=>_c7 _E 8 _J ans
 by_contra! hn
 have M:1+(1)*k+(5002)*r+(-4999)*e+(-3079)*g+(4509)*i+(-6095)*v+(2054)*D+(10001)*e+(1541)*c+(377)*x+(94)*fund≤0:=by clear * - hn;omega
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
private theorem Q75E572x3 (o:EdgeCore70 i v k r e w g a c x D h) (p:EdgeCase370 i v k r e w g a c x D h)
 (B:h=16) (K:0<=fund) (q:8*k-4*w-34-31*i<=fund):0<=Q75E572.value i v k r e g c x D+94*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2,a]
 obtain ⟨N,m,b,Q,s,t,u,E,L,U,F,M,P⟩:=o
 obtain ⟨V,d,O,S,y,C,z,Ua,Ub,Uc,A,G,j,n,f⟩:=p
 have hg:0<g:=by clear * - V B;omega
 suffices ans:0<=(1)*k+(5002)*r+(-4999)*e+(-3079)*g+(4509)*i+(-6095)*v+(2054)*D+(10001)*e+(1541)*c+(377)*x+(94)*fund by
  simp only[EdgeRate70.value,Q75E572,if_pos hg]
  exact _qLB fun _J=>_c7 _E 8 _J ans
 by_contra! hn
 have H:1+(1)*k+(5002)*r+(-4999)*e+(-3079)*g+(4509)*i+(-6095)*v+(2054)*D+(10001)*e+(1541)*c+(377)*x+(94)*fund≤0:=by clear * - hn;omega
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
theorem Q75E572good (height:h=16):Q75E572.Good72 94 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact Q75E572x0 base cur height pos floor
 .exact Q75E572x1 base cur height pos floor
 .exact Q75E572x2 base cur height pos floor
 .exact Q75E572x3 base cur height pos floor
def Q75E614 : EdgeRate70 :=⟨2088,498961,-501043,-308566,455142,-610751,205711,1000001,154284,37515⟩
private theorem Q75E614x0 (n:EdgeCore70 i v k r e w g a c x D h) (o:EdgeCase070 i v k r e w g a c x D h)
 (L:h=16) (d:0<=fund) (O:8*k-4*w-34-31*i<=fund):0<=Q75E614.value i v k r e g c x D+9118*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2]
 obtain ⟨M,p,T,q,K,f,m,W,s,E,N,Q,P⟩:=n
 obtain ⟨C,U,j,A,t,u,B,H,S,F⟩:=o
 have hg:¬0<g:=by clear * - C L;omega
 suffices ans:0<=(2088)*k+(498961)*r+(-501043)*e+(-308566)*g+(455142)*i+(-610751)*v+(205711)*D+(1000001)*0+(154284)*c+(37515)*x+(9118)*fund by
  simp only[EdgeRate70.value,Q75E614,if_neg hg]
  exact _qLB fun _J=>_c8 _E 1 _J ans
 by_contra! hn
 have G:1+(2088)*k+(498961)*r+(-501043)*e+(-308566)*g+(455142)*i+(-610751)*v+(205711)*D+(1000001)*0+(154284)*c+(37515)*x+(9118)*fund≤0:=by clear * - hn;omega
 obtain j|j:=j
 .obtain F|F|F:=F
  .obtain b|b:=lt_or_ge ((r-e)/2) 0
   .exact _c0 _E 1 b P.2 K f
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
      .exact _c0 _E 4 l P.2 A.1 K
      .exact _c8 _E 8 G l d M N P.1 C.2 A.1 A.2 T S.1 F E
  .exact _c8 _E 9 G L d N Q C.2 j T F K m W E
  .obtain H|H|H|H:=H
   .obtain A|A:=A
    .exact _c8 _E 10 G O L M N C.2 U A H F K f E
    .exact _c8 _E 11 G O L M N C.2 A.1 A.2 T H F K E
   .exact _c3 _E 27 L H F
   .obtain V|V:=lt_or_ge ((r-e)/2) 0
    .exact _c0 _E 1 V P.2 K f
    .obtain A|A:=A
     .obtain B|B|B|B:=B
      .exact _c8 _E 12 G O L M N Q C.2 U A B H K E
      .exact _c8 _E 13 G O L V M N Q P.1 C.2 U A B H E
      .exact _c8 _E 14 G O L N Q C.2 U A B T H K E
      .exact _c8 _E 15 G O L V M N Q P.1 C.2 U A B H E
     .exact _c8 _E 16 G O L M N Q C.2 A.1 A.2 T H K E
   .obtain V|V:=lt_or_ge ((r-e)/2) 0
    .exact _c0 _E 1 V P.2 K f
    .obtain A|A:=A
     .obtain B|B|B|B:=B
      .exact _c8 _E 17 G O L M Q C.2 U A B H F K E
      .exact _c8 _E 18 G O L V M Q P.1 C.2 U A B H F E
      .exact _c8 _E 19 G O L Q C.2 U A B T H F K E
      .exact _c8 _E 20 G O L V M Q P.1 C.2 U A B H F E
     .exact _c8 _E 21 G O L M Q C.2 A.1 A.2 T H F K E
 .obtain F|F|F:=F
  .obtain b|b:=lt_or_ge ((r-e)/2) 0
   .exact _c0 _E 1 b P.2 K f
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
      .exact _c0 _E 4 l P.2 A.1 K
      .exact _c8 _E 8 G l d M N P.1 C.2 A.1 A.2 T S.1 F E
  .exact _c8 _E 23 G O L M N Q C.2 j T F K W E
  .obtain H|H|H|H:=H
   .obtain A|A:=A
    .exact _c8 _E 10 G O L M N C.2 U A H F K f E
    .exact _c8 _E 11 G O L M N C.2 A.1 A.2 T H F K E
   .exact _c3 _E 27 L H F
   .obtain V|V:=lt_or_ge ((r-e)/2) 0
    .exact _c0 _E 1 V P.2 K f
    .obtain A|A:=A
     .obtain B|B|B|B:=B
      .exact _c8 _E 12 G O L M N Q C.2 U A B H K E
      .exact _c8 _E 13 G O L V M N Q P.1 C.2 U A B H E
      .exact _c8 _E 14 G O L N Q C.2 U A B T H K E
      .exact _c8 _E 15 G O L V M N Q P.1 C.2 U A B H E
     .exact _c8 _E 16 G O L M N Q C.2 A.1 A.2 T H K E
   .obtain V|V:=lt_or_ge ((r-e)/2) 0
    .exact _c0 _E 1 V P.2 K f
    .obtain A|A:=A
     .obtain B|B|B|B:=B
      .exact _c8 _E 17 G O L M Q C.2 U A B H F K E
      .exact _c8 _E 18 G O L V M Q P.1 C.2 U A B H F E
      .exact _c8 _E 19 G O L Q C.2 U A B T H F K E
      .exact _c8 _E 20 G O L V M Q P.1 C.2 U A B H F E
     .exact _c8 _E 21 G O L M Q C.2 A.1 A.2 T H F K E
private theorem Q75E614x1 (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=16) (F:0<=fund) (G:8*k-4*w-34-31*i<=fund):0<=Q75E614.value i v k r e g c x D+9118*fund:=by
 obtain ⟨H,T,U,V,W,b,K,L,d,M,N,O,f⟩:=C
 obtain ⟨B,P,j,l,m,n,o,p,q,s,t,Q,u,y,z,Ua⟩:=E
 have hg:0<g:=by clear * - B A;omega
 suffices ans:0<=(2088)*k+(498961)*r+(-501043)*e+(-308566)*g+(455142)*i+(-610751)*v+(205711)*D+(1000001)*e+(154284)*c+(37515)*x+(9118)*fund by
  simp only[EdgeRate70.value,Q75E614,if_pos hg]
  exact _qLB fun _J=>_c8 [r,e,g,k,v,i,x,c,D,0,0,fund] 24 _J ans
 by_contra! hn
 have S:1+(2088)*k+(498961)*r+(-501043)*e+(-308566)*g+(455142)*i+(-610751)*v+(205711)*D+(1000001)*e+(154284)*c+(37515)*x+(9118)*fund≤0:=by clear * - hn;omega
 exact _c8 [r,e,g,k,v,i,x,c,D,w,h,fund] 25 S G A F H N O B P Q K L M
private theorem Q75E614x2 (d:EdgeCore70 i v k r e w g a c x D h) (f:EdgeCase270 i v k r e w g a c x D h)
 (C:h=16) (F:0<=fund) (V:8*k-4*w-34-31*i<=fund):0<=Q75E614.value i v k r e g c x D+9118*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,0,a]
 obtain ⟨N,m,T,j,W,S,n,G,l,b,H,o,p⟩:=d
 obtain ⟨U,K,P,Q,A,q,s,t,u,y,z,L,O,Ua,B,Ub,Uc,E⟩:=f
 have hg:0<g:=by clear * - U C;omega
 suffices ans:0<=(2088)*k+(498961)*r+(-501043)*e+(-308566)*g+(455142)*i+(-610751)*v+(205711)*D+(1000001)*e+(154284)*c+(37515)*x+(9118)*fund by
  simp only[EdgeRate70.value,Q75E614,if_pos hg]
  exact _qLB fun _J=>_c8 _E 24 _J ans
 by_contra! hn
 have M:1+(2088)*k+(498961)*r+(-501043)*e+(-308566)*g+(455142)*i+(-610751)*v+(205711)*D+(1000001)*e+(154284)*c+(37515)*x+(9118)*fund≤0:=by clear * - hn;omega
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
private theorem Q75E614x3 (p:EdgeCore70 i v k r e w g a c x D h) (q:EdgeCase370 i v k r e w g a c x D h)
 (B:h=16) (L:0<=fund) (s:8*k-4*w-34-31*i<=fund):0<=Q75E614.value i v k r e g c x D+9118*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2,a]
 obtain ⟨N,n,V,P,t,u,y,F,G,Q,H,M,O⟩:=p
 obtain ⟨S,W,d,T,z,C,Ua,Ub,Uc,Ud,A,E,l,o,f⟩:=q
 have hg:0<g:=by clear * - S B;omega
 suffices ans:0<=(2088)*k+(498961)*r+(-501043)*e+(-308566)*g+(455142)*i+(-610751)*v+(205711)*D+(1000001)*e+(154284)*c+(37515)*x+(9118)*fund by
  simp only[EdgeRate70.value,Q75E614,if_pos hg]
  exact _qLB fun _J=>_c8 _E 24 _J ans
 by_contra! hn
 have K:1+(2088)*k+(498961)*r+(-501043)*e+(-308566)*g+(455142)*i+(-610751)*v+(205711)*D+(1000001)*e+(154284)*c+(37515)*x+(9118)*fund≤0:=by clear * - hn;omega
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
theorem Q75E614good (height:h=16):Q75E614.Good72 9118 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact Q75E614x0 base cur height pos floor
 .exact Q75E614x1 base cur height pos floor
 .exact Q75E614x2 base cur height pos floor
 .exact Q75E614x3 base cur height pos floor
def Q75E651 : EdgeRate70 :=⟨18,8000,-8010,-4853,7283,-9765,3236,10001,2428,592⟩
private theorem Q75E651x0 (n:EdgeCore70 i v k r e w g a c x D h) (o:EdgeCase070 i v k r e w g a c x D h)
 (L:h=16) (d:0<=fund) (O:8*k-4*w-34-31*i<=fund):0<=Q75E651.value i v k r e g c x D+146*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2]
 obtain ⟨M,p,T,q,K,f,m,W,s,E,N,Q,P⟩:=n
 obtain ⟨C,U,j,A,t,u,B,H,S,F⟩:=o
 have hg:¬0<g:=by clear * - C L;omega
 suffices ans:0<=(18)*k+(8000)*r+(-8010)*e+(-4853)*g+(7283)*i+(-9765)*v+(3236)*D+(10001)*0+(2428)*c+(592)*x+(146)*fund by
  simp only[EdgeRate70.value,Q75E651,if_neg hg]
  exact _qLB fun _J=>_c9 _E 17 _J ans
 by_contra! hn
 have G:1+(18)*k+(8000)*r+(-8010)*e+(-4853)*g+(7283)*i+(-9765)*v+(3236)*D+(10001)*0+(2428)*c+(592)*x+(146)*fund≤0:=by clear * - hn;omega
 obtain j|j:=j
 .obtain F|F|F:=F
  .obtain b|b:=lt_or_ge ((r-e)/2) 0
   .exact _c0 _E 1 b P.2 K f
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
      .exact _c0 _E 4 l P.2 A.1 K
      .exact _c9 _E 24 G l d M N P.1 C.2 A.1 A.2 T S.1 F E
  .exact _c9 _E 25 G L d N Q C.2 j T F K m W E
  .obtain H|H|H|H:=H
   .obtain A|A:=A
    .exact _c9 _E 26 G O L M N C.2 U A H F K f E
    .exact _c9 _E 27 G O L M N C.2 A.1 A.2 T H F K E
   .exact _c3 _E 27 L H F
   .obtain V|V:=lt_or_ge ((r-e)/2) 0
    .exact _c0 _E 1 V P.2 K f
    .obtain A|A:=A
     .obtain B|B|B|B:=B
      .exact _c9 _E 28 G O L M N Q C.2 U A B H K E
      .exact _c9 _E 29 G O L V M N Q P.1 C.2 U A B H E
      .exact _c9 _E 30 G O L N Q C.2 U A B T H K E
      .exact _c9 _E 31 G O L V M N Q P.1 C.2 U A B H E
     .exact _c10 _E 0 G O L M N Q C.2 A.1 A.2 T H K E
   .obtain V|V:=lt_or_ge ((r-e)/2) 0
    .exact _c0 _E 1 V P.2 K f
    .obtain A|A:=A
     .obtain B|B|B|B:=B
      .exact _c10 _E 1 G O L M Q C.2 U A B H F K E
      .exact _c10 _E 2 G O L V M Q P.1 C.2 U A B H F E
      .exact _c10 _E 3 G O L Q C.2 U A B T H F K E
      .exact _c10 _E 4 G O L V M Q P.1 C.2 U A B H F E
     .exact _c10 _E 5 G O L M Q C.2 A.1 A.2 T H F K E
 .obtain F|F|F:=F
  .obtain b|b:=lt_or_ge ((r-e)/2) 0
   .exact _c0 _E 1 b P.2 K f
   .obtain S|S|S:=S
    .exact _c10 _E 6 G O L M N C.2 j T S F K W E
    .exact _c9 _E 19 G O L b M N P.1 C.2 U T S F K E
    .obtain A|A:=A
     .obtain B|B|B|B:=B
      .exact _c9 _E 20 G d M N C.2 A B S.1 F K W E
      .exact _c9 _E 21 G b d M N P.1 C.2 A B S.1 F W E
      .exact _c9 _E 22 G b d N P.1 C.2 B T S.2 F K W E
      .exact _c9 _E 23 G b d M N P.1 C.2 A B S.1 F W E
     .obtain l|l:=lt_or_ge ((r-e)/2) 1
      .exact _c0 _E 4 l P.2 A.1 K
      .exact _c9 _E 24 G l d M N P.1 C.2 A.1 A.2 T S.1 F E
  .exact _c10 _E 7 G O L M N Q C.2 j T F K W E
  .obtain H|H|H|H:=H
   .obtain A|A:=A
    .exact _c9 _E 26 G O L M N C.2 U A H F K f E
    .exact _c9 _E 27 G O L M N C.2 A.1 A.2 T H F K E
   .exact _c3 _E 27 L H F
   .obtain V|V:=lt_or_ge ((r-e)/2) 0
    .exact _c0 _E 1 V P.2 K f
    .obtain A|A:=A
     .obtain B|B|B|B:=B
      .exact _c9 _E 28 G O L M N Q C.2 U A B H K E
      .exact _c9 _E 29 G O L V M N Q P.1 C.2 U A B H E
      .exact _c9 _E 30 G O L N Q C.2 U A B T H K E
      .exact _c9 _E 31 G O L V M N Q P.1 C.2 U A B H E
     .exact _c10 _E 0 G O L M N Q C.2 A.1 A.2 T H K E
   .obtain V|V:=lt_or_ge ((r-e)/2) 0
    .exact _c0 _E 1 V P.2 K f
    .obtain A|A:=A
     .obtain B|B|B|B:=B
      .exact _c10 _E 1 G O L M Q C.2 U A B H F K E
      .exact _c10 _E 2 G O L V M Q P.1 C.2 U A B H F E
      .exact _c10 _E 3 G O L Q C.2 U A B T H F K E
      .exact _c10 _E 4 G O L V M Q P.1 C.2 U A B H F E
     .exact _c10 _E 5 G O L M Q C.2 A.1 A.2 T H F K E
private theorem Q75E651x1 (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=16) (T:0<=fund) (F:8*k-4*w-34-31*i<=fund):0<=Q75E651.value i v k r e g c x D+146*fund:=by
 obtain ⟨G,U,H,V,W,b,K,L,d,M,N,O,f⟩:=C
 obtain ⟨B,P,j,l,m,n,o,p,q,s,t,Q,u,y,z,Ua⟩:=E
 have hg:0<g:=by clear * - B A;omega
 suffices ans:0<=(18)*k+(8000)*r+(-8010)*e+(-4853)*g+(7283)*i+(-9765)*v+(3236)*D+(10001)*e+(2428)*c+(592)*x+(146)*fund by
  simp only[EdgeRate70.value,Q75E651,if_pos hg]
  exact _qLB fun _J=>_c10 [r,e,g,k,v,i,x,c,D,0,0,fund] 8 _J ans
 by_contra! hn
 have S:1+(18)*k+(8000)*r+(-8010)*e+(-4853)*g+(7283)*i+(-9765)*v+(3236)*D+(10001)*e+(2428)*c+(592)*x+(146)*fund≤0:=by clear * - hn;omega
 exact _c10 [r,e,g,k,v,i,x,c,D,w,h,fund] 9 S F A G N O B P H Q K L M
private theorem Q75E651x2 (d:EdgeCore70 i v k r e w g a c x D h) (f:EdgeCase270 i v k r e w g a c x D h)
 (B:h=16) (N:0<=fund) (V:8*k-4*w-34-31*i<=fund):0<=Q75E651.value i v k r e g c x D+146*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,0,a]
 obtain ⟨O,m,Q,n,j,T,o,E,l,b,F,p,q⟩:=d
 obtain ⟨W,G,H,S,A,s,t,u,y,z,Ua,K,P,U,C,Ub,Uc,M⟩:=f
 have hg:0<g:=by clear * - W B;omega
 suffices ans:0<=(18)*k+(8000)*r+(-8010)*e+(-4853)*g+(7283)*i+(-9765)*v+(3236)*D+(10001)*e+(2428)*c+(592)*x+(146)*fund by
  simp only[EdgeRate70.value,Q75E651,if_pos hg]
  exact _qLB fun _J=>_c10 _E 8 _J ans
 by_contra! hn
 have L:1+(18)*k+(8000)*r+(-8010)*e+(-4853)*g+(7283)*i+(-9765)*v+(3236)*D+(10001)*e+(2428)*c+(592)*x+(146)*fund≤0:=by clear * - hn;omega
 obtain M|M|M|M:=M
 .obtain A|A|A:=A
  .obtain U|U:=U
   .obtain C|C:=C
    .exact _c10 _E 10 L B N O F G S A K.1 P C T E
    .exact _c10 _E 11 L B N O F G S A Q K.1 U C E
   .exact _c10 _E 12 L V B N F G S A Q K.1 P U E
  .exact _c4 _E 10 B A M
  .exact _c10 _E 13 L V B O F G A Q K.1 P M T E
 .obtain C|C:=C
  .obtain H|H:=H
   .obtain A|A|A:=A
    .exact _c10 _E 10 L B N O F G S A K.1 P C T E
    .exact _c4 _E 12 B H A
    .exact _c10 _E 14 L B N O F G H A K.1 P C T E
   .exact _c10 _E 15 L B N O F G H S K.1 C M T E
  .obtain H|H:=H
   .obtain A|A|A:=A
    .exact _c10 _E 16 L B N O F G S A Q K.1 P C E
    .exact _c4 _E 12 B H A
    .exact _c10 _E 17 L V B O F G H A Q K.1 P C E
   .exact _c10 _E 18 L B N O F G H S K.1 C M j E
 .exact _c10 _E 19 L V B N F W G Q K.2 P M E l b
 .exact _c10 _E 20 L B N O F W G Q K.1 P M E b
private theorem Q75E651x3 (q:EdgeCore70 i v k r e w g a c x D h) (s:EdgeCase370 i v k r e w g a c x D h)
 (B:h=16) (K:0<=fund) (l:8*k-4*w-34-31*i<=fund):0<=Q75E651.value i v k r e g c x D+146*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2,a]
 obtain ⟨U,o,O,p,m,t,u,C,F,V,G,M,N⟩:=q
 obtain ⟨P,b,W,Q,y,A,z,Ua,Ub,Uc,L,E,d,n,S⟩:=s
 have hg:0<g:=by clear * - P B;omega
 suffices ans:0<=(18)*k+(8000)*r+(-8010)*e+(-4853)*g+(7283)*i+(-9765)*v+(3236)*D+(10001)*e+(2428)*c+(592)*x+(146)*fund by
  simp only[EdgeRate70.value,Q75E651,if_pos hg]
  exact _qLB fun _J=>_c10 _E 8 _J ans
 by_contra! hn
 have H:1+(18)*k+(8000)*r+(-8010)*e+(-4853)*g+(7283)*i+(-9765)*v+(3236)*D+(10001)*e+(2428)*c+(592)*x+(146)*fund≤0:=by clear * - hn;omega
 obtain A|A|A|A:=A
 .exact _c10 _E 21 H B K U G M b Q A E.1 d n C F
 .exact _c10 _E 22 H B K U G P A E.1 d n p C F V
 .obtain T|T:=lt_or_ge ((r-e)/2) 23
  .obtain f|f:=lt_or_ge e 1
   .exact _c4 _E 21 B T f o N.2 P A O E.1 C F
   .obtain j|j:=lt_or_ge ((r-e)/2) 22
    .exact _c6 _E 5 B j o N.2 P A O E.1 m C F
    .obtain L|L|L|L:=L
     .exact _c10 _E 23 H B T K G M N.2 Q A O L E.1 m C F
     .exact _c10 _E 24 H f j K U G N.1 b L E.1 d C F V
     .exact _c10 _E 25 H l B K G M P b O L E.1 C F V
     .obtain S|S:=S
      .obtain W|W:=W
       .exact _c10 _E 26 H l B T K G M N.2 W Q A E.1 S C F
       .exact _c10 _E 27 H B f j K U G M N.1 W Q L S C
      .exact _c10 _E 28 H B T K G M N.2 P A O E.1 S.1 m C V
  .exact _c10 _E 29 H B T K U G M N.1 b Q A O E.1 C F
 .exact _c10 _E 30 H l B G M Q A O E.1 d n p F V
theorem Q75E651good (height:h=16):Q75E651.Good72 146 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact Q75E651x0 base cur height pos floor
 .exact Q75E651x1 base cur height pos floor
 .exact Q75E651x2 base cur height pos floor
 .exact Q75E651x3 base cur height pos floor
def Q75E210 : EdgeRate70 :=⟨1,8229,-8226,-4957,8959,-9999,3305,10001,2480,577⟩
private theorem Q75E210x0 (m:EdgeCore70 i v k r e w g a c x D h) (n:EdgeCase070 i v k r e w g a c x D h)
 (G:h=32) (f:0<=fund) (Q:8*k-4*w-34-31*i<=fund):0<=Q75E210.value i v k r e g c x D+144*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2]
 obtain ⟨M,o,T,p,H,j,l,b,q,C,O,V,P⟩:=m
 obtain ⟨B,W,U,A,s,t,L,N,S,E⟩:=n
 have hg:¬0<g:=by clear * - B G;omega
 suffices ans:0<=(1)*k+(8229)*r+(-8226)*e+(-4957)*g+(8959)*i+(-9999)*v+(3305)*D+(10001)*0+(2480)*c+(577)*x+(144)*fund by
  simp only[EdgeRate70.value,Q75E210,if_neg hg]
  exact _qLB fun _J=>_c10 _E 31 _J ans
 by_contra! hn
 have F:1+(1)*k+(8229)*r+(-8226)*e+(-4957)*g+(8959)*i+(-9999)*v+(3305)*D+(10001)*0+(2480)*c+(577)*x+(144)*fund≤0:=by clear * - hn;omega
 obtain E|E|E:=E
 .obtain U|U:=U
  .obtain K|K:=lt_or_ge ((r-e)/2) 0
   .exact _c0 _E 1 K P.2 H j
   .obtain S|S|S:=S
    .exact _c11 _E 0 F G f O B.2 U T S E H l b C
    .exact _c11 _E 1 F Q G K M O P.1 B.2 W T S E H C
    .obtain A|A:=A
     .exact _c11 _E 2 F K f M O P.1 B.2 W U A E b C
     .obtain d|d:=lt_or_ge ((r-e)/2) 1
      .exact _c0 _E 4 d P.2 A.1 H
      .exact _c11 _E 3 F d f M O P.1 B.2 U T S.2 E b C
  .obtain K|K:=lt_or_ge ((r-e)/2) 0
   .exact _c0 _E 1 K P.2 H j
   .obtain S|S|S:=S
    .exact _c11 _E 4 F Q G M O B.2 U T S E H b C
    .exact _c11 _E 1 F Q G K M O P.1 B.2 W T S E H C
    .obtain A|A:=A
     .exact _c11 _E 5 F K f M O P.1 B.2 U A E j b C
     .obtain d|d:=lt_or_ge ((r-e)/2) 1
      .exact _c0 _E 4 d P.2 A.1 H
      .exact _c11 _E 6 F d f M O P.1 B.2 A.1 A.2 T S.1 E C
 .obtain U|U:=U
  .exact _c11 _E 7 F G f O V B.2 U T E H l b C
  .exact _c11 _E 8 F Q G M O V B.2 U T E H b C
 .obtain N|N|N|N:=N
  .exact _c11 _E 9 F Q G M O B.2 W T N E H j C
  .exact _c11 _E 10 G N E
  .obtain K|K:=lt_or_ge ((r-e)/2) 0
   .exact _c0 _E 1 K P.2 H j
   .obtain A|A:=A
    .obtain L|L|L|L:=L
     .exact _c11 _E 11 F Q G M O V B.2 W A L N H C
     .exact _c11 _E 12 F Q G K M O V P.1 B.2 W A L N C
     .exact _c11 _E 13 F Q G O V B.2 W A L T N H C
     .exact _c11 _E 14 F Q G K M O V P.1 B.2 W A L N C
    .exact _c11 _E 15 F Q G M O V B.2 A.1 A.2 T N H C
  .obtain K|K:=lt_or_ge ((r-e)/2) 0
   .exact _c0 _E 1 K P.2 H j
   .obtain A|A:=A
    .obtain L|L|L|L:=L
     .exact _c11 _E 16 F Q G M V B.2 W A L N E H C
     .exact _c11 _E 17 F Q G K M V P.1 B.2 W A L N E C
     .exact _c11 _E 18 F Q G V B.2 W A L T N E H C
     .exact _c11 _E 19 F Q G K M V P.1 B.2 W A L N E C
    .exact _c11 _E 20 F Q G M V B.2 A.1 A.2 T N E H C
private theorem Q75E210x1 (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=32) (T:0<=fund) (F:8*k-4*w-34-31*i<=fund):0<=Q75E210.value i v k r e g c x D+144*fund:=by
 obtain ⟨G,U,H,V,W,b,K,L,d,M,N,O,f⟩:=C
 obtain ⟨B,P,j,l,m,n,o,p,q,s,t,Q,u,y,z,Ua⟩:=E
 have hg:0<g:=by clear * - B A;omega
 suffices ans:0<=(1)*k+(8229)*r+(-8226)*e+(-4957)*g+(8959)*i+(-9999)*v+(3305)*D+(10001)*e+(2480)*c+(577)*x+(144)*fund by
  simp only[EdgeRate70.value,Q75E210,if_pos hg]
  exact _qLB fun _J=>_c11 [r,e,g,k,v,i,x,c,D,0,0,fund] 21 _J ans
 by_contra! hn
 have S:1+(1)*k+(8229)*r+(-8226)*e+(-4957)*g+(8959)*i+(-9999)*v+(3305)*D+(10001)*e+(2480)*c+(577)*x+(144)*fund≤0:=by clear * - hn;omega
 exact _c11 [r,e,g,k,v,i,x,c,D,w,h,fund] 22 S F A G N O B P H Q K L M
private theorem Q75E210x2 (d:EdgeCore70 i v k r e w g a c x D h) (f:EdgeCase270 i v k r e w g a c x D h)
 (B:h=32) (P:0<=fund) (S:8*k-4*w-34-31*i<=fund):0<=Q75E210.value i v k r e g c x D+144*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,0,a]
 obtain ⟨N,l,T,m,W,U,n,F,j,b,G,o,p⟩:=d
 obtain ⟨V,H,E,Q,A,q,s,t,u,y,z,K,O,Ua,C,Ub,Uc,L⟩:=f
 have hg:0<g:=by clear * - V B;omega
 suffices ans:0<=(1)*k+(8229)*r+(-8226)*e+(-4957)*g+(8959)*i+(-9999)*v+(3305)*D+(10001)*e+(2480)*c+(577)*x+(144)*fund by
  simp only[EdgeRate70.value,Q75E210,if_pos hg]
  exact _qLB fun _J=>_c11 _E 21 _J ans
 by_contra! hn
 have M:1+(1)*k+(8229)*r+(-8226)*e+(-4957)*g+(8959)*i+(-9999)*v+(3305)*D+(10001)*e+(2480)*c+(577)*x+(144)*fund≤0:=by clear * - hn;omega
 obtain L|L|L|L:=L
 .obtain A|A|A:=A
  .obtain C|C:=C
   .exact _c11 _E 23 M B P N G H Q A K.1 O C U F
   .exact _c11 _E 24 M B P N G H Q A K.1 O C W F
  .exact _c11 _E 25 B A L
  .exact _c11 _E 26 M S B N G H A T K.1 O L U F
 .obtain C|C:=C
  .obtain E|E:=E
   .obtain A|A|A:=A
    .exact _c11 _E 23 M B P N G H Q A K.1 O C U F
    .exact _c11 _E 27 B E A
    .exact _c11 _E 28 M S B P G H E A K.1 O C U F
   .exact _c11 _E 29 M B P N G H E Q K.1 C L U F
  .obtain E|E:=E
   .obtain A|A|A:=A
    .exact _c11 _E 30 M B P N G H Q A T K.1 O C F
    .exact _c11 _E 27 B E A
    .exact _c11 _E 31 M S B N G H E A T K.1 O C F
   .exact _c12 _E 0 M B P N G H E Q K.1 C L W F
 .exact _c12 _E 1 M S B P G V H T K.2 O L F j b
 .exact _c12 _E 2 M S B N G V H T K.1 O L F b
private theorem Q75E210x3 (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase370 i v k r e w g a c x D h)
 (B:h=32) (G:0<=fund) (S:8*k-4*w-34-31*i<=fund):0<=Q75E210.value i v k r e g c x D+144*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2,a]
 obtain ⟨T,n,U,V,o,p,q,H,K,O,C,M,f⟩:=l
 obtain ⟨W,N,P,Q,s,A,t,u,y,z,E,L,b,j,Ua⟩:=m
 have hg:0<g:=by clear * - W B;omega
 suffices ans:0<=(1)*k+(8229)*r+(-8226)*e+(-4957)*g+(8959)*i+(-9999)*v+(3305)*D+(10001)*e+(2480)*c+(577)*x+(144)*fund by
  simp only[EdgeRate70.value,Q75E210,if_pos hg]
  exact _qLB fun _J=>_c11 _E 21 _J ans
 by_contra! hn
 have F:1+(1)*k+(8229)*r+(-8226)*e+(-4957)*g+(8959)*i+(-9999)*v+(3305)*D+(10001)*e+(2480)*c+(577)*x+(144)*fund≤0:=by clear * - hn;omega
 obtain A|A|A|A:=A
 .exact _c12 _E 3 F B G T C M N Q A L.1 b j H K
 .exact _c12 _E 4 F B G T C W A L.1 b j V H K O
 .obtain d|d:=lt_or_ge ((r-e)/2) 45
  .exact _c12 _E 5 F B d G n C M f.2 W A L.1 o H K O
  .obtain E|E|E|E:=E
   .exact _c12 _E 6 F S B G C M N Q A U E L.1 H K
   .exact _c12 _E 7 F d G T C f.1 N E L.1 b V H K O
   .exact _c12 _E 8 F S B G C M W N U E L.1 H K O
   .obtain P|P:=P
    .exact _c12 _E 9 F S B G C M N P Q A U L.1 H K
    .exact _c12 _E 10 F B d G T C M f.1 N P Q E V H
 .exact _c12 _E 11 F S B C M Q A U L.1 b j V K O
theorem Q75E210good (height:h=32):Q75E210.Good72 144 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact Q75E210x0 base cur height pos floor
 .exact Q75E210x1 base cur height pos floor
 .exact Q75E210x2 base cur height pos floor
 .exact Q75E210x3 base cur height pos floor
def Q75E249 : EdgeRate70 :=⟨0,82344,-82344,-48957,97943,-100000,32638,0,24479,5692⟩
private theorem Q75E249x0 (n:EdgeCore70 i v k r e w g a c x D h) (o:EdgeCase070 i v k r e w g a c x D h)
 (H:h=32) (f:0<=fund) (N:8*k-4*w-34-31*i<=fund):0<=Q75E249.value i v k r e g c x D+1423*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2]
 obtain ⟨L,p,P,q,K,j,m,l,s,E,O,Q,S⟩:=n
 obtain ⟨C,U,V,A,t,u,B,M,T,G⟩:=o
 have hg:¬0<g:=by clear * - C H;omega
 suffices ans:0<=(82344)*r+(-82344)*e+(-48957)*g+(97943)*i+(-100000)*v+(32638)*D+(24479)*c+(5692)*x+(1423)*fund by
  simp only[EdgeRate70.value,Q75E249,if_neg hg]
  exact _qLB fun _J=>_c12 _E 12 _J ans
 by_contra! hn
 have F:1+(82344)*r+(-82344)*e+(-48957)*g+(97943)*i+(-100000)*v+(32638)*D+(24479)*c+(5692)*x+(1423)*fund≤0:=by clear * - hn;omega
 obtain G|G|G:=G
 .obtain V|V:=V
  .obtain T|T|T:=T
   .exact _c12 _E 13 F H f O C.2 V P T G K m l E
   .exact _c12 _E 14 F N H L O C.2 U V P T G K E
   .obtain b|b:=lt_or_ge ((r-e)/2) 0
    .exact _c0 _E 1 b S.2 K j
    .obtain A|A:=A
     .exact _c12 _E 15 F b f L O S.1 C.2 A G E
     .obtain d|d:=lt_or_ge ((r-e)/2) 1
      .exact _c0 _E 4 d S.2 A.1 K
      .exact _c12 _E 16 F d f L O S.1 C.2 P G E
  .obtain T|T|T:=T
   .exact _c12 _E 17 F N H L O C.2 V P T G K l E
   .exact _c12 _E 18 F N H L O C.2 U P T G K j E
   .obtain b|b:=lt_or_ge ((r-e)/2) 0
    .exact _c0 _E 1 b S.2 K j
    .obtain A|A:=A
     .exact _c12 _E 15 F b f L O S.1 C.2 A G E
     .obtain d|d:=lt_or_ge ((r-e)/2) 1
      .exact _c0 _E 4 d S.2 A.1 K
      .exact _c12 _E 16 F d f L O S.1 C.2 P G E
 .obtain V|V:=V
  .exact _c12 _E 19 F H f O Q C.2 V P G K m l E
  .exact _c12 _E 20 F N H L O Q C.2 V P G K l E
 .obtain M|M|M|M:=M
  .exact _c12 _E 21 F N H L O C.2 U P M G K j E
  .exact _c11 _E 10 H M G
  .obtain W|W:=lt_or_ge ((r-e)/2) 0
   .exact _c0 _E 1 W S.2 K j
   .obtain B|B|B|B:=B
    .obtain A|A:=A
     .exact _c12 _E 22 F N H L O Q C.2 U A B M K E
     .exact _c12 _E 23 F N H L O Q C.2 A.1 A.2 P M K E
    .obtain A|A:=A
     .exact _c12 _E 24 F N H W L O Q S.1 C.2 U A B M E
     .exact _c0 _E 20 A.1 B
    .obtain A|A:=A
     .exact _c12 _E 25 F N H O Q C.2 U A B P M K E
     .exact _c0 _E 22 A.2 B
    .obtain A|A:=A
     .exact _c12 _E 26 F N H W L O Q S.1 C.2 U A B M E
     .exact _c12 _E 23 F N H L O Q C.2 A.1 A.2 P M K E
  .obtain W|W:=lt_or_ge ((r-e)/2) 0
   .exact _c0 _E 1 W S.2 K j
   .obtain B|B|B|B:=B
    .obtain A|A:=A
     .exact _c12 _E 27 F N H L Q C.2 U A B M G K E
     .exact _c12 _E 28 F N H L Q C.2 A.1 A.2 P M G K E
    .obtain A|A:=A
     .exact _c12 _E 29 F N H W L Q S.1 C.2 U A B M G E
     .exact _c0 _E 20 A.1 B
    .obtain A|A:=A
     .exact _c12 _E 30 F N H Q C.2 U A B P M G K E
     .exact _c0 _E 22 A.2 B
    .obtain A|A:=A
     .exact _c12 _E 31 F N H W L Q S.1 C.2 U A B M G E
     .exact _c12 _E 28 F N H L Q C.2 A.1 A.2 P M G K E
private theorem Q75E249x1 (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=32) (S:0<=fund) (F:8*k-4*w-34-31*i<=fund):0<=Q75E249.value i v k r e g c x D+1423*fund:=by
 obtain ⟨G,T,H,U,K,V,W,L,b,M,N,O,d⟩:=C
 obtain ⟨B,f,j,l,m,n,o,p,q,s,t,P,u,y,z,Ua⟩:=E
 have hg:0<g:=by clear * - B A;omega
 suffices ans:0<=(82344)*r+(-82344)*e+(-48957)*g+(97943)*i+(-100000)*v+(32638)*D+(24479)*c+(5692)*x+(1423)*fund by
  simp only[EdgeRate70.value,Q75E249,if_pos hg]
  exact _qLB fun _J=>_c13 [r,e,g,k,v,i,x,c,D,0,0,fund] 0 _J ans
 by_contra! hn
 have Q:1+(82344)*r+(-82344)*e+(-48957)*g+(97943)*i+(-100000)*v+(32638)*D+(24479)*c+(5692)*x+(1423)*fund≤0:=by clear * - hn;omega
 exact _c13 [r,e,g,k,v,i,x,c,D,w,h,fund] 1 Q F A G N O B H P K L M
private theorem Q75E249x2 (n:EdgeCore70 i v k r e w g a c x D h) (o:EdgeCase270 i v k r e w g a c x D h)
 (C:h=32) (Q:0<=fund) (S:8*k-4*w-34-31*i<=fund):0<=Q75E249.value i v k r e g c x D+1423*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2,a]
 obtain ⟨K,s,U,t,E,W,u,T,p,m,F,y,N⟩:=n
 obtain ⟨f,V,L,O,A,z,Ua,Ub,Uc,Ud,Ue,q,P,B,G,Uf,Ug,M⟩:=o
 have hg:0<g:=by clear * - f C;omega
 suffices ans:0<=(82344)*r+(-82344)*e+(-48957)*g+(97943)*i+(-100000)*v+(32638)*D+(24479)*c+(5692)*x+(1423)*fund by
  simp only[EdgeRate70.value,Q75E249,if_pos hg]
  exact _qLB fun _J=>_c13 _E 0 _J ans
 by_contra! hn
 have H:1+(82344)*r+(-82344)*e+(-48957)*g+(97943)*i+(-100000)*v+(32638)*D+(24479)*c+(5692)*x+(1423)*fund≤0:=by clear * - hn;omega
 obtain M|M|M|M:=M
 .obtain A|A|A:=A
  .obtain j|j:=lt_or_ge ((r-e)/2) 0
   .exact _c0 _E 1 j N.2 E W
   .obtain G|G:=G
    .obtain B|B:=B
     .exact _c13 _E 2 H C j Q K F N.1 O A B G
     .exact _c13 _E 3 H C Q K F O A P B G E
    .obtain B|B:=B
     .obtain l|l:=lt_or_ge ((r-e)/2) 1
      .exact _c0 _E 4 l N.2 G E
      .exact _c13 _E 4 H C l Q K F N.1 O A U B
     .exact _c13 _E 5 H S C K F O A U P B E T
  .exact _c11 _E 25 C A M
  .exact _c13 _E 6 H S C K F V A P M E W T
 .obtain b|b:=lt_or_ge ((r-e)/2) 0
  .exact _c0 _E 1 b N.2 E W
  .obtain G|G:=G
   .obtain L|L:=L
    .obtain A|A|A:=A
     .obtain B|B:=B
      .exact _c13 _E 2 H C b Q K F N.1 O A B G
      .exact _c13 _E 3 H C Q K F O A P B G E
     .exact _c11 _E 27 C L A
     .exact _c13 _E 7 H S C K F L A P G E W T
    .exact _c13 _E 8 H b Q K F N.1 L O G M
   .obtain d|d:=lt_or_ge ((r-e)/2) 1
    .exact _c0 _E 4 d N.2 G E
    .obtain L|L:=L
     .obtain A|A|A:=A
      .obtain B|B:=B
       .exact _c13 _E 9 H C d Q K F N.1 V O A B E
       .exact _c13 _E 5 H S C K F O A U P B E T
      .exact _c11 _E 27 C L A
      .exact _c13 _E 10 H S C K F L A U P G E T
     .exact _c13 _E 11 H d Q K F N.1 V L O M E
 .exact _c13 _E 12 H S C F f V U q.2 P M E T p m
 .exact _c13 _E 13 H S C F f V U P M E T m
private theorem Q75E249x3 (f:EdgeCore70 i v k r e w g a c x D h) (j:EdgeCase370 i v k r e w g a c x D h)
 (B:h=32) (H:0<=fund) (W:8*k-4*w-34-31*i<=fund):0<=Q75E249.value i v k r e g c x D+1423*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2,a]
 obtain ⟨O,l,m,n,C,o,p,S,K,P,E,M,d⟩:=f
 obtain ⟨Q,q,s,T,t,A,u,y,z,Ua,L,F,U,V,N⟩:=j
 have hg:0<g:=by clear * - Q B;omega
 suffices ans:0<=(82344)*r+(-82344)*e+(-48957)*g+(97943)*i+(-100000)*v+(32638)*D+(24479)*c+(5692)*x+(1423)*fund by
  simp only[EdgeRate70.value,Q75E249,if_pos hg]
  exact _qLB fun _J=>_c13 _E 0 _J ans
 by_contra! hn
 have G:1+(82344)*r+(-82344)*e+(-48957)*g+(97943)*i+(-100000)*v+(32638)*D+(24479)*c+(5692)*x+(1423)*fund≤0:=by clear * - hn;omega
 obtain A|A|A|A:=A
 .exact _c13 _E 14 G B H O E M T A F.1 U V C K
 .exact _c13 _E 15 G B H O E Q A F.1 U V C K P
 .obtain N|N:=N
  .obtain L|L|L|L:=L
   .exact _c13 _E 16 G W B H E M T A L F.1 N C S K
   .exact _c13 _E 15 G B H O E Q L F.1 U V C K P
   .exact _c13 _E 17 G W B H E M Q L F.1 N C S K P
   .obtain b|b:=lt_or_ge ((r-e)/2) 45
    .exact _c13 _E 18 G B b H l E M d.2 Q A F.1 C S K P
    .exact _c13 _E 19 G B b H O E M d.1 T A F.1 N C S K
  .exact _c13 _E 20 G B H O E M Q A m F.1 N.1 C S P
 .exact _c13 _E 21 G W B O E M T A F.1 U V C K P
theorem Q75E249good (height:h=32):Q75E249.Good72 1423 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact Q75E249x0 base cur height pos floor
 .exact Q75E249x1 base cur height pos floor
 .exact Q75E249x2 base cur height pos floor
 .exact Q75E249x3 base cur height pos floor
def Q75E290 : EdgeRate70 :=⟨1,8215,-8212,-4949,7502,-9999,3300,10001,2476,563⟩
private theorem Q75E290x0 (m:EdgeCore70 i v k r e w g a c x D h) (n:EdgeCase070 i v k r e w g a c x D h)
 (H:h=64) (j:0<=fund) (S:8*k-4*w-34-31*i<=fund):0<=Q75E290.value i v k r e g c x D+141*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2]
 obtain ⟨L,o,T,p,E,b,l,d,q,F,O,U,P⟩:=m
 obtain ⟨C,V,Q,A,s,t,W,M,N,B⟩:=n
 have hg:¬0<g:=by clear * - C H;omega
 suffices ans:0<=(1)*k+(8215)*r+(-8212)*e+(-4949)*g+(7502)*i+(-9999)*v+(3300)*D+(10001)*0+(2476)*c+(563)*x+(141)*fund by
  simp only[EdgeRate70.value,Q75E290,if_neg hg]
  exact _qLB fun _J=>_c13 _E 22 _J ans
 by_contra! hn
 have G:1+(1)*k+(8215)*r+(-8212)*e+(-4949)*g+(7502)*i+(-9999)*v+(3300)*D+(10001)*0+(2476)*c+(563)*x+(141)*fund≤0:=by clear * - hn;omega
 obtain B|B|B:=B
 .obtain Q|Q:=Q
  .obtain K|K:=lt_or_ge ((r-e)/2) 0
   .exact _c0 _E 1 K P.2 E b
   .obtain N|N|N:=N
    .exact _c13 _E 23 G H j O C.2 Q T N B E l d F
    .exact _c13 _E 24 G S H L O C.2 V T N B E b F
    .obtain A|A:=A
     .exact _c13 _E 25 G K j L O P.1 C.2 V Q A B d F
     .obtain f|f:=lt_or_ge ((r-e)/2) 1
      .exact _c0 _E 4 f P.2 A.1 E
      .exact _c13 _E 26 G f j L O P.1 C.2 Q T N.2 B d F
  .obtain K|K:=lt_or_ge ((r-e)/2) 0
   .exact _c0 _E 1 K P.2 E b
   .obtain N|N|N:=N
    .exact _c13 _E 27 G S H L O C.2 Q T N B E d F
    .exact _c13 _E 24 G S H L O C.2 V T N B E b F
    .obtain A|A:=A
     .exact _c13 _E 28 G K j L O P.1 C.2 Q A B b d F
     .obtain f|f:=lt_or_ge ((r-e)/2) 1
      .exact _c0 _E 4 f P.2 A.1 E
      .exact _c13 _E 29 G f j L O P.1 C.2 A.1 A.2 T N.1 B F
 .obtain Q|Q:=Q
  .exact _c13 _E 30 G H j O U C.2 Q T B E l d F
  .exact _c13 _E 31 G S H L O U C.2 Q T B E d F
 .obtain M|M|M|M:=M
  .exact _c14 _E 0 G S H L O C.2 V T M B E b F
  .exact _c14 _E 1 H M B
  .obtain K|K:=lt_or_ge ((r-e)/2) 0
   .exact _c0 _E 1 K P.2 E b
   .obtain A|A:=A
    .exact _c14 _E 2 G S H K L O U P.1 C.2 V A M E F
    .exact _c14 _E 3 G S H L O U C.2 A.1 A.2 T M E F
  .obtain K|K:=lt_or_ge ((r-e)/2) 0
   .exact _c0 _E 1 K P.2 E b
   .obtain A|A:=A
    .obtain W|W|W|W:=W
     .exact _c14 _E 4 G S H L U C.2 V A W M B E F
     .exact _c14 _E 5 G S H K L U P.1 C.2 V A W M B F
     .exact _c14 _E 6 G S H U C.2 V A W T M B E F
     .exact _c14 _E 7 G S H K L U P.1 C.2 V A W M B F
    .exact _c14 _E 8 G S H L U C.2 A.1 A.2 T M B E F
private theorem Q75E290x1 (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=64) (T:0<=fund) (F:8*k-4*w-34-31*i<=fund):0<=Q75E290.value i v k r e g c x D+141*fund:=by
 obtain ⟨G,U,H,V,W,b,K,L,d,M,N,O,f⟩:=C
 obtain ⟨B,P,j,l,m,n,o,p,q,s,t,Q,u,y,z,Ua⟩:=E
 have hg:0<g:=by clear * - B A;omega
 suffices ans:0<=(1)*k+(8215)*r+(-8212)*e+(-4949)*g+(7502)*i+(-9999)*v+(3300)*D+(10001)*e+(2476)*c+(563)*x+(141)*fund by
  simp only[EdgeRate70.value,Q75E290,if_pos hg]
  exact _qLB fun _J=>_c14 [r,e,g,k,v,i,x,c,D,0,0,fund] 9 _J ans
 by_contra! hn
 have S:1+(1)*k+(8215)*r+(-8212)*e+(-4949)*g+(7502)*i+(-9999)*v+(3300)*D+(10001)*e+(2476)*c+(563)*x+(141)*fund≤0:=by clear * - hn;omega
 exact _c14 [r,e,g,k,v,i,x,c,D,w,h,fund] 10 S F A G N O B P H Q K L M
private theorem Q75E290x2 (d:EdgeCore70 i v k r e w g a c x D h) (f:EdgeCase270 i v k r e w g a c x D h)
 (B:h=64) (N:0<=fund) (T:8*k-4*w-34-31*i<=fund):0<=Q75E290.value i v k r e g c x D+141*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,0,a]
 obtain ⟨P,m,Q,n,j,U,o,E,l,b,F,p,q⟩:=d
 obtain ⟨W,G,H,S,A,s,t,u,y,z,Ua,K,O,V,C,Ub,Uc,M⟩:=f
 have hg:0<g:=by clear * - W B;omega
 suffices ans:0<=(1)*k+(8215)*r+(-8212)*e+(-4949)*g+(7502)*i+(-9999)*v+(3300)*D+(10001)*e+(2476)*c+(563)*x+(141)*fund by
  simp only[EdgeRate70.value,Q75E290,if_pos hg]
  exact _qLB fun _J=>_c14 _E 9 _J ans
 by_contra! hn
 have L:1+(1)*k+(8215)*r+(-8212)*e+(-4949)*g+(7502)*i+(-9999)*v+(3300)*D+(10001)*e+(2476)*c+(563)*x+(141)*fund≤0:=by clear * - hn;omega
 obtain M|M|M|M:=M
 .obtain A|A|A:=A
  .obtain V|V:=V
   .obtain C|C:=C
    .exact _c14 _E 11 L B N P F G S A K.1 O C U E
    .exact _c14 _E 12 L B N P F G S A Q K.1 V C E
   .exact _c14 _E 13 L T B N F G S A Q K.1 O V E
  .exact _c14 _E 14 B A M
  .exact _c14 _E 15 L T B P F G A Q K.1 O M U E
 .obtain C|C:=C
  .obtain H|H:=H
   .obtain A|A|A:=A
    .exact _c14 _E 11 L B N P F G S A K.1 O C U E
    .exact _c14 _E 16 B H A
    .exact _c14 _E 17 L T B N F G H A K.1 O C U E
   .exact _c14 _E 18 L B N P F G H S K.1 C M U E
  .obtain H|H:=H
   .obtain A|A|A:=A
    .exact _c14 _E 19 L B N P F G S A Q K.1 O C E
    .exact _c14 _E 16 B H A
    .exact _c14 _E 20 L T B P F G H A Q K.1 O C E
   .exact _c14 _E 21 L B N P F G H S K.1 C M j E
 .exact _c14 _E 22 L T B N F W G Q K.2 O M E l b
 .exact _c14 _E 23 L T B N F W G Q K.1 O M E b
private theorem Q75E290x3 (q:EdgeCore70 i v k r e w g a c x D h) (s:EdgeCase370 i v k r e w g a c x D h)
 (B:h=64) (L:0<=fund) (T:8*k-4*w-34-31*i<=fund):0<=Q75E290.value i v k r e g c x D+141*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2,a]
 obtain ⟨f,m,N,p,n,t,u,E,F,U,H,M,Q⟩:=q
 obtain ⟨O,P,W,S,y,C,z,Ua,Ub,Uc,A,G,b,d,Ud⟩:=s
 have hg:0<g:=by clear * - O B;omega
 suffices ans:0<=(1)*k+(8215)*r+(-8212)*e+(-4949)*g+(7502)*i+(-9999)*v+(3300)*D+(10001)*e+(2476)*c+(563)*x+(141)*fund by
  simp only[EdgeRate70.value,Q75E290,if_pos hg]
  exact _qLB fun _J=>_c14 _E 9 _J ans
 by_contra! hn
 have K:1+(1)*k+(8215)*r+(-8212)*e+(-4949)*g+(7502)*i+(-9999)*v+(3300)*D+(10001)*e+(2476)*c+(563)*x+(141)*fund≤0:=by clear * - hn;omega
 obtain C|C|C|C:=C
 .exact _c14 _E 24 K B L f H M P S C G.1 b d E F
 .exact _c14 _E 25 K B L f H O P C G.1 b d E F U
 .obtain V|V:=lt_or_ge ((r-e)/2) 90
  .obtain j|j:=lt_or_ge i 1
   .exact _c14 _E 26 B V j m Q.2 O C G.1 n E F
   .obtain l|l:=lt_or_ge e 1
    .exact _c14 _E 27 B V l m Q.2 O C N G.1 E F
    .obtain A|A|A|A:=A
     .exact _c14 _E 28 K T B V L H M Q.2 S C A G.1 n E F
     .exact _c14 _E 29 K B j l L H O A G.1 b d E F U
     .exact _c14 _E 30 K T B L H M O P N A G.1 E F U
     .obtain o|o:=lt_or_ge ((r-e)/2) 89
      .exact _c14 _E 31 B o m Q.2 O C N G.1 n E F
      .exact _c15 _E 0 K B j l o L H M Q.1 S C N G.1 E F
  .obtain A|A|A|A:=A
   .exact _c15 _E 1 K T B L H M P S C N A G.1 E F
   .exact _c15 _E 2 K V L f H Q.1 P A G.1 b d E F U
   .exact _c14 _E 30 K T B L H M O P N A G.1 E F U
   .obtain W|W:=W
    .exact _c15 _E 3 K T B L H M P W S C N G.1 E F
    .exact _c15 _E 4 K B V L f H M Q.1 P W S A p E
 .exact _c15 _E 5 K T B H M S C N G.1 b d p F U
theorem Q75E290good (height:h=64):Q75E290.Good72 141 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact Q75E290x0 base cur height pos floor
 .exact Q75E290x1 base cur height pos floor
 .exact Q75E290x2 base cur height pos floor
 .exact Q75E290x3 base cur height pos floor
def Q75E850 : EdgeRate70 :=⟨1,8158,-8155,-4904,10002,-9900,3270,10001,2453,552⟩
private theorem Q75E850x0 (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase070 i v k r e w g a c x D h)
 (L:h=128) (b:0<=fund) (T:8*k-4*w-34-31*i<=fund):0<=Q75E850.value i v k r e g c x D+138*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2]
 obtain ⟨M,n,Q,o,C,U,j,V,p,F,N,d,P⟩:=l
 obtain ⟨E,f,O,A,q,s,t,S,K,B⟩:=m
 have hg:¬0<g:=by clear * - E L;omega
 suffices ans:0<=(1)*k+(8158)*r+(-8155)*e+(-4904)*g+(10002)*i+(-9900)*v+(3270)*D+(10001)*0+(2453)*c+(552)*x+(138)*fund by
  simp only[EdgeRate70.value,Q75E850,if_neg hg]
  exact _qLB fun _J=>_c15 _E 6 _J ans
 by_contra! hn
 have G:1+(1)*k+(8158)*r+(-8155)*e+(-4904)*g+(10002)*i+(-9900)*v+(3270)*D+(10001)*0+(2453)*c+(552)*x+(138)*fund≤0:=by clear * - hn;omega
 obtain B|B|B:=B
 .obtain O|O:=O
  .obtain H|H:=lt_or_ge ((r-e)/2) 0
   .exact _c0 _E 1 H P.2 C U
   .obtain K|K|K:=K
    .exact _c15 _E 7 G L b N E.2 O Q K B C j V F
    .exact _c15 _E 8 G T L M N E.2 f Q K B C U F
    .obtain A|A:=A
     .exact _c15 _E 9 G H b M N P.1 E.2 f O A B V F
     .obtain W|W:=lt_or_ge ((r-e)/2) 1
      .exact _c0 _E 4 W P.2 A.1 C
      .exact _c15 _E 10 G W b M N P.1 E.2 O Q K.2 B V F
  .obtain H|H:=lt_or_ge ((r-e)/2) 0
   .exact _c0 _E 1 H P.2 C U
   .obtain K|K|K:=K
    .exact _c15 _E 11 G T L M N E.2 O Q K B C V F
    .exact _c15 _E 8 G T L M N E.2 f Q K B C U F
    .obtain A|A:=A
     .exact _c15 _E 12 G H b M N P.1 E.2 O A B U V F
     .obtain W|W:=lt_or_ge ((r-e)/2) 1
      .exact _c0 _E 4 W P.2 A.1 C
      .exact _c15 _E 13 G W b M N P.1 E.2 A.1 A.2 Q K.1 B F
 .obtain O|O:=O
  .exact _c15 _E 14 G L b N d E.2 O Q B C j V F
  .exact _c15 _E 15 G T L M N d E.2 O Q B C V F
 .obtain S|S|S|S:=S
  .exact _c15 _E 16 G T L M N E.2 f Q S B C U F
  .exact _c15 _E 17 L S B
  .obtain H|H:=lt_or_ge ((r-e)/2) 0
   .exact _c0 _E 1 H P.2 C U
   .obtain A|A:=A
    .exact _c15 _E 18 G T L H M N d P.1 E.2 f A S C F
    .exact _c15 _E 19 G T L M N d E.2 A.1 A.2 Q S C F
  .obtain H|H:=lt_or_ge ((r-e)/2) 0
   .exact _c0 _E 1 H P.2 C U
   .obtain A|A:=A
    .exact _c15 _E 20 G T L H M d P.1 E.2 f A S B C F
    .exact _c15 _E 21 G T L M d E.2 A.1 A.2 Q S B C F
private theorem Q75E850x1 (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=128) (T:0<=fund) (F:8*k-4*w-34-31*i<=fund):0<=Q75E850.value i v k r e g c x D+138*fund:=by
 obtain ⟨G,U,H,V,W,b,K,L,d,M,N,O,f⟩:=C
 obtain ⟨B,P,j,l,m,n,o,p,q,s,t,Q,u,y,z,Ua⟩:=E
 have hg:0<g:=by clear * - B A;omega
 suffices ans:0<=(1)*k+(8158)*r+(-8155)*e+(-4904)*g+(10002)*i+(-9900)*v+(3270)*D+(10001)*e+(2453)*c+(552)*x+(138)*fund by
  simp only[EdgeRate70.value,Q75E850,if_pos hg]
  exact _qLB fun _J=>_c15 [r,e,g,k,v,i,x,c,D,0,0,fund] 22 _J ans
 by_contra! hn
 have S:1+(1)*k+(8158)*r+(-8155)*e+(-4904)*g+(10002)*i+(-9900)*v+(3270)*D+(10001)*e+(2453)*c+(552)*x+(138)*fund≤0:=by clear * - hn;omega
 exact _c15 [r,e,g,k,v,i,x,c,D,w,h,fund] 23 S F A G N O B P H Q K L M
private theorem Q75E850x2 (d:EdgeCore70 i v k r e w g a c x D h) (f:EdgeCase270 i v k r e w g a c x D h)
 (B:h=128) (P:0<=fund) (S:8*k-4*w-34-31*i<=fund):0<=Q75E850.value i v k r e g c x D+138*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,0,a]
 obtain ⟨N,l,T,m,W,U,n,F,j,b,G,o,p⟩:=d
 obtain ⟨V,H,E,Q,A,q,s,t,u,y,z,K,O,Ua,C,Ub,Uc,L⟩:=f
 have hg:0<g:=by clear * - V B;omega
 suffices ans:0<=(1)*k+(8158)*r+(-8155)*e+(-4904)*g+(10002)*i+(-9900)*v+(3270)*D+(10001)*e+(2453)*c+(552)*x+(138)*fund by
  simp only[EdgeRate70.value,Q75E850,if_pos hg]
  exact _qLB fun _J=>_c15 _E 22 _J ans
 by_contra! hn
 have M:1+(1)*k+(8158)*r+(-8155)*e+(-4904)*g+(10002)*i+(-9900)*v+(3270)*D+(10001)*e+(2453)*c+(552)*x+(138)*fund≤0:=by clear * - hn;omega
 obtain L|L|L|L:=L
 .obtain A|A|A:=A
  .obtain C|C:=C
   .exact _c15 _E 24 M B P N G H Q A K.1 O C U F
   .exact _c15 _E 25 M B P N G H Q A K.1 O C W F
  .exact _c15 _E 26 B A L
  .exact _c15 _E 27 M S B N G H A T K.1 O L U F
 .obtain C|C:=C
  .obtain E|E:=E
   .obtain A|A|A:=A
    .exact _c15 _E 24 M B P N G H Q A K.1 O C U F
    .exact _c15 _E 28 B E A
    .exact _c15 _E 29 M S B N G H E A K.1 O C U F
   .exact _c15 _E 30 M B P N G H E Q K.1 C L U F
  .obtain E|E:=E
   .obtain A|A|A:=A
    .exact _c15 _E 31 M B P N G H Q A T K.1 O C F
    .exact _c15 _E 28 B E A
    .exact _c16 _E 0 M S B N G H E A T K.1 O C F
   .exact _c16 _E 1 M B P N G H E Q K.1 C L W F
 .exact _c16 _E 2 M S B P G V H T K.2 O L F j b
 .exact _c16 _E 3 M S B N G V H T K.1 O L F b
private theorem Q75E850x3 (p:EdgeCore70 i v k r e w g a c x D h) (q:EdgeCase370 i v k r e w g a c x D h)
 (B:h=128) (L:0<=fund) (b:8*k-4*w-34-31*i<=fund):0<=Q75E850.value i v k r e g c x D+138*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2,a]
 obtain ⟨S,l,m,s,n,t,u,F,G,T,H,M,N⟩:=p
 obtain ⟨P,Q,y,U,z,A,Ua,Ub,Uc,Ud,C,E,d,j,f⟩:=q
 have hg:0<g:=by clear * - P B;omega
 suffices ans:0<=(1)*k+(8158)*r+(-8155)*e+(-4904)*g+(10002)*i+(-9900)*v+(3270)*D+(10001)*e+(2453)*c+(552)*x+(138)*fund by
  simp only[EdgeRate70.value,Q75E850,if_pos hg]
  exact _qLB fun _J=>_c15 _E 22 _J ans
 by_contra! hn
 have K:1+(1)*k+(8158)*r+(-8155)*e+(-4904)*g+(10002)*i+(-9900)*v+(3270)*D+(10001)*e+(2453)*c+(552)*x+(138)*fund≤0:=by clear * - hn;omega
 obtain A|A|A|A:=A
 .exact _c16 _E 4 K B L S H M Q U A E.1 d j F G
 .exact _c16 _E 5 K B L S H P Q A E.1 d j F G T
 .obtain W|W:=lt_or_ge ((r-e)/2) 180
  .obtain V|V:=lt_or_ge e 1
   .obtain O|O:=lt_or_ge i 1
    .exact _c16 _E 6 B W V O l N.2 P A E.1 F G
    .obtain C|C|C|C:=C
     .exact _c16 _E 7 K b B W V L H M N.2 U A C E.1 F G
     .exact _c16 _E 8 K B O L H P Q C E.1 d j F G T
     .exact _c16 _E 9 K b B O L H M P Q C E.1 F G T
     .obtain o|o:=lt_or_ge ((r-e)/2) 179
      .exact _c16 _E 10 B V o l N.2 P A m E.1 F G
      .exact _c16 _E 11 K B V O o L H M N.1 Q U A E.1 F G
   .obtain O|O:=lt_or_ge ((r-e)/2) 179
    .exact _c16 _E 12 B O l N.2 P A m E.1 n F G
    .obtain C|C|C|C:=C
     .exact _c16 _E 13 K b B W L H M N.2 U A C E.1 n F G
     .exact _c16 _E 14 K V O L S H N.1 Q C E.1 d F G T
     .exact _c16 _E 15 K b B L S H M P Q C E.1 F G T
     .obtain f|f:=f
      .exact _c16 _E 16 K B V O L S H M N.1 U A E.1 f F G
      .exact _c16 _E 17 K B W L S H M N.2 P A E.1 f.1 n F T
  .exact _c16 _E 18 K B W L S H M N.1 Q U A m E.1 F G
 .exact _c16 _E 19 K b B S H M Q U A E.1 d j G T
theorem Q75E850good (height:h=128):Q75E850.Good72 138 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact Q75E850x0 base cur height pos floor
 .exact Q75E850x1 base cur height pos floor
 .exact Q75E850x2 base cur height pos floor
 .exact Q75E850x3 base cur height pos floor
def Q75E887 : EdgeRate70 :=⟨1,821298,-821295,-492226,749856,-999999,328152,1,246115,55305⟩
private theorem Q75E887x0 (m:EdgeCore70 i v k r e w g a c x D h) (n:EdgeCase070 i v k r e w g a c x D h)
 (G:h=128) (j:0<=fund) (P:8*k-4*w-34-31*i<=fund):0<=Q75E887.value i v k r e g c x D+13826*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2]
 obtain ⟨L,o,T,p,H,b,l,d,q,C,O,V,Q⟩:=m
 obtain ⟨B,W,U,A,s,t,K,M,S,E⟩:=n
 have hg:¬0<g:=by clear * - B G;omega
 suffices ans:0<=(1)*k+(821298)*r+(-821295)*e+(-492226)*g+(749856)*i+(-999999)*v+(328152)*D+(1)*0+(246115)*c+(55305)*x+(13826)*fund by
  simp only[EdgeRate70.value,Q75E887,if_neg hg]
  exact _qLB fun _J=>_c16 _E 20 _J ans
 by_contra! hn
 have F:1+(1)*k+(821298)*r+(-821295)*e+(-492226)*g+(749856)*i+(-999999)*v+(328152)*D+(1)*0+(246115)*c+(55305)*x+(13826)*fund≤0:=by clear * - hn;omega
 obtain E|E|E:=E
 .obtain U|U:=U
  .obtain N|N:=lt_or_ge ((r-e)/2) 0
   .exact _c0 _E 1 N Q.2 H b
   .obtain S|S|S:=S
    .exact _c16 _E 21 F G j O B.2 U T S E H l d C
    .exact _c16 _E 22 F P G L O B.2 W T S E H b C
    .obtain A|A:=A
     .exact _c16 _E 23 F N j L O Q.1 B.2 U A E b d C
     .obtain f|f:=lt_or_ge ((r-e)/2) 1
      .exact _c0 _E 4 f Q.2 A.1 H
      .exact _c16 _E 24 F f j L O Q.1 B.2 U T S.2 E d C
  .obtain N|N:=lt_or_ge ((r-e)/2) 0
   .exact _c0 _E 1 N Q.2 H b
   .obtain S|S|S:=S
    .exact _c16 _E 25 F P G L O B.2 U T S E H d C
    .exact _c16 _E 22 F P G L O B.2 W T S E H b C
    .obtain A|A:=A
     .exact _c16 _E 26 F N j L O Q.1 B.2 U A E b d C
     .obtain f|f:=lt_or_ge ((r-e)/2) 1
      .exact _c0 _E 4 f Q.2 A.1 H
      .exact _c16 _E 27 F f j L O Q.1 B.2 A.1 A.2 T S.1 E C
 .obtain U|U:=U
  .exact _c16 _E 28 F G j O V B.2 U T E H l d C
  .exact _c16 _E 29 F P G L O V B.2 U T E H d C
 .obtain M|M|M|M:=M
  .exact _c16 _E 30 F P G L O B.2 W T M E H b C
  .exact _c15 _E 17 G M E
  .obtain N|N:=lt_or_ge ((r-e)/2) 0
   .exact _c0 _E 1 N Q.2 H b
   .obtain A|A:=A
    .obtain K|K|K|K:=K
     .exact _c16 _E 31 F P G L O V B.2 W A K M H C
     .exact _c17 _E 0 F P G N L O V Q.1 B.2 W A K M C
     .exact _c17 _E 1 F P G O V B.2 W A K T M H C
     .exact _c17 _E 2 F P G N L O V Q.1 B.2 W A K M C
    .exact _c17 _E 3 F P G L O V B.2 A.1 A.2 T M H C
  .obtain N|N:=lt_or_ge ((r-e)/2) 0
   .exact _c0 _E 1 N Q.2 H b
   .obtain A|A:=A
    .obtain K|K|K|K:=K
     .exact _c17 _E 4 F P G L V B.2 W A K M E H C
     .exact _c17 _E 5 F P G N L V Q.1 B.2 W A K M E C
     .exact _c17 _E 6 F P G V B.2 W A K T M E H C
     .exact _c17 _E 7 F P G N L V Q.1 B.2 W A K M E C
    .exact _c17 _E 8 F P G L V B.2 A.1 A.2 T M E H C
private theorem Q75E887x1 (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=128) (T:0<=fund) (F:8*k-4*w-34-31*i<=fund):0<=Q75E887.value i v k r e g c x D+13826*fund:=by
 obtain ⟨G,U,H,V,K,W,L,M,b,N,O,P,d⟩:=C
 obtain ⟨B,f,j,l,m,n,o,p,q,s,t,Q,u,y,z,Ua⟩:=E
 have hg:0<g:=by clear * - B A;omega
 suffices ans:0<=(1)*k+(821298)*r+(-821295)*e+(-492226)*g+(749856)*i+(-999999)*v+(328152)*D+(1)*e+(246115)*c+(55305)*x+(13826)*fund by
  simp only[EdgeRate70.value,Q75E887,if_pos hg]
  exact _qLB fun _J=>_c17 [r,e,g,k,v,i,x,c,D,0,0,fund] 9 _J ans
 by_contra! hn
 have S:1+(1)*k+(821298)*r+(-821295)*e+(-492226)*g+(749856)*i+(-999999)*v+(328152)*D+(1)*e+(246115)*c+(55305)*x+(13826)*fund≤0:=by clear * - hn;omega
 exact _c17 [r,e,g,k,v,i,x,c,D,w,h,fund] 10 S F A G O P B H Q K L M N
private theorem Q75E887x2 (n:EdgeCore70 i v k r e w g a c x D h) (o:EdgeCase270 i v k r e w g a c x D h)
 (B:h=128) (S:0<=fund) (W:8*k-4*w-34-31*i<=fund):0<=Q75E887.value i v k r e g c x D+13826*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2,a]
 obtain ⟨O,q,U,s,E,b,t,F,p,m,G,u,P⟩:=n
 obtain ⟨j,d,M,T,A,y,z,Ua,Ub,Uc,Ud,H,Q,C,K,Ue,Uf,N⟩:=o
 have hg:0<g:=by clear * - j B;omega
 suffices ans:0<=(1)*k+(821298)*r+(-821295)*e+(-492226)*g+(749856)*i+(-999999)*v+(328152)*D+(1)*e+(246115)*c+(55305)*x+(13826)*fund by
  simp only[EdgeRate70.value,Q75E887,if_pos hg]
  exact _qLB fun _J=>_c17 _E 9 _J ans
 by_contra! hn
 have L:1+(1)*k+(821298)*r+(-821295)*e+(-492226)*g+(749856)*i+(-999999)*v+(328152)*D+(1)*e+(246115)*c+(55305)*x+(13826)*fund≤0:=by clear * - hn;omega
 obtain N|N|N|N:=N
 .obtain A|A|A:=A
  .obtain C|C:=C
   .obtain V|V:=lt_or_ge ((r-e)/2) 0
    .exact _c0 _E 1 V P.2 E b
    .obtain K|K:=K
     .exact _c17 _E 11 L B V S O G P.1 T A H.1 Q C K F
     .obtain l|l:=lt_or_ge ((r-e)/2) 1
      .exact _c0 _E 4 l P.2 K E
      .exact _c17 _E 12 L B l S O G P.1 d T A U H.1 C F
   .exact _c17 _E 13 L W B O G T A U H.1 Q C E F
  .exact _c15 _E 26 B A N
  .exact _c17 _E 14 L W B O G A U H.1 Q N E b F
 .obtain f|f:=lt_or_ge ((r-e)/2) 0
  .exact _c0 _E 1 f P.2 E b
  .obtain K|K:=K
   .obtain M|M:=M
    .obtain A|A|A:=A
     .obtain C|C:=C
      .exact _c17 _E 11 L B f S O G P.1 T A H.1 Q C K F
      .exact _c17 _E 15 L B S G T A U H.1 Q C K E F
     .exact _c15 _E 28 B M A
     .exact _c17 _E 16 L W B S G M A H.1 Q K E b F
    .exact _c17 _E 17 L B f S O G P.1 M T H.1 K N b F
   .obtain V|V:=lt_or_ge ((r-e)/2) 1
    .exact _c0 _E 4 V P.2 K E
    .obtain M|M:=M
     .obtain A|A|A:=A
      .obtain C|C:=C
       .exact _c17 _E 18 L B V S O G P.1 d T A H.1 C E F
       .exact _c17 _E 13 L W B O G T A U H.1 Q C E F
      .exact _c15 _E 28 B M A
      .exact _c17 _E 19 L W B O G M A U H.1 Q K E F
     .exact _c17 _E 20 L B V S O G P.1 d M T H.1 N E F
 .exact _c17 _E 21 L W B S G j U H.2 Q N E F p m
 .exact _c17 _E 22 L W B G j d U H.1 Q N E F m
private theorem Q75E887x3 (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase370 i v k r e w g a c x D h)
 (B:h=128) (L:0<=fund) (U:8*k-4*w-34-31*i<=fund):0<=Q75E887.value i v k r e g c x D+13826*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2,a]
 obtain ⟨V,n,Q,o,E,p,q,F,M,W,G,N,S⟩:=l
 obtain ⟨T,s,O,P,t,A,u,y,z,Ua,Ub,C,b,d,H⟩:=m
 have hg:0<g:=by clear * - T B;omega
 suffices ans:0<=(1)*k+(821298)*r+(-821295)*e+(-492226)*g+(749856)*i+(-999999)*v+(328152)*D+(1)*e+(246115)*c+(55305)*x+(13826)*fund by
  simp only[EdgeRate70.value,Q75E887,if_pos hg]
  exact _qLB fun _J=>_c17 _E 9 _J ans
 by_contra! hn
 have K:1+(1)*k+(821298)*r+(-821295)*e+(-492226)*g+(749856)*i+(-999999)*v+(328152)*D+(1)*e+(246115)*c+(55305)*x+(13826)*fund≤0:=by clear * - hn;omega
 obtain A|A|A|A:=A
 .exact _c17 _E 23 K U B L G N P A C.1 b d E F M
 .exact _c17 _E 24 K B L V G T A C.1 b d E F M W
 .obtain f|f:=lt_or_ge ((r-e)/2) 179
  .exact _c16 _E 12 B f n S.2 T A Q C.1 E F M
  .obtain H|H:=H
   .obtain O|O:=O
    .exact _c17 _E 25 K U B L G N O P A C.1 H E F M
    .exact _c17 _E 26 K B f L V G N S.1 O P A C.1 H F M
   .obtain j|j:=lt_or_ge ((r-e)/2) 180
    .exact _c17 _E 27 K B j L G N S.2 T A Q C.1 H.1 E F W
    .exact _c17 _E 28 K B j L V G N S.1 P A Q C.1 H.1 E F
 .exact _c17 _E 29 K U B G N P A Q C.1 b d E M W
theorem Q75E887good (height:h=128):Q75E887.Good72 13826 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact Q75E887x0 base cur height pos floor
 .exact Q75E887x1 base cur height pos floor
 .exact Q75E887x2 base cur height pos floor
 .exact Q75E887x3 base cur height pos floor
def Q75E773 : EdgeRate70 :=⟨661,4342,-4999,-2971,6551,-9999,1981,10001,1487,331⟩
private theorem Q75E773x0 (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase070 i v k r e w g a c x D h)
 (N:h=256) (n:0<=fund) (o:8*k-4*w-34-31*i<=fund):0<=Q75E773.value i v k r e g c x D+0*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2]
 obtain ⟨K,p,S,q,L,d,j,V,s,E,P,Q,M⟩:=l
 obtain ⟨C,U,W,A,t,u,B,O,T,G⟩:=m
 have hg:¬0<g:=by clear * - C N;omega
 suffices ans:0<=(661)*k+(4342)*r+(-4999)*e+(-2971)*g+(6551)*i+(-9999)*v+(1981)*D+(10001)*0+(1487)*c+(331)*x by
  simp only[EdgeRate70.value,Q75E773,if_neg hg]
  exact _qLB fun _J=>_c17 _E 30 _J ans
 by_contra! hn
 have F:1+(661)*k+(4342)*r+(-4999)*e+(-2971)*g+(6551)*i+(-9999)*v+(1981)*D+(10001)*0+(1487)*c+(331)*x<=0:=by clear * - hn;omega
 obtain G|G|G:=G
 .obtain f|f:=lt_or_ge ((r-e)/2) 0
  .exact _c0 _E 1 f M.2 L d
  .obtain T|T|T:=T
   .obtain W|W:=W
    .exact _c17 _E 31 F N P C.2 W S T G L j V E
    .exact _c18 _E 0 F N K P C.2 W S T G L V E
   .exact _c18 _E 1 F N K P C.2 U S T G L d E
   .obtain B|B|B|B:=B
    .obtain A|A:=A
     .exact _c18 _E 2 F K P C.2 A B T.1 G L V E
     .obtain H|H:=lt_or_ge ((r-e)/2) 1
      .exact _c0 _E 4 H M.2 B L
      .exact _c18 _E 3 F H K P M.1 C.2 A.1 A.2 S T.1 G E
    .obtain A|A:=A
     .exact _c18 _E 4 F f K P M.1 C.2 A B T.1 G V E
     .exact _c0 _E 20 A.1 B
    .exact _c18 _E 5 F P C.2 U B S T.2 G L V E
    .obtain A|A:=A
     .exact _c18 _E 6 F f K P M.1 C.2 A B T.1 G V E
     .obtain H|H:=lt_or_ge ((r-e)/2) 1
      .exact _c0 _E 4 H M.2 A.1 L
      .exact _c18 _E 7 F H K P M.1 C.2 B S T.1 G V E
 .obtain W|W:=W
  .exact _c18 _E 8 F N P Q C.2 W S G L j V E
  .exact _c18 _E 9 F N K P Q C.2 W S G L V E
 .obtain O|O|O|O:=O
  .exact _c18 _E 10 F N K P C.2 U S O G L d E
  .exact _c18 _E 11 N O G
  .obtain b|b:=lt_or_ge ((r-e)/2) 0
   .exact _c0 _E 1 b M.2 L d
   .obtain B|B|B|B:=B
    .obtain A|A:=A
     .exact _c18 _E 12 F N K P Q C.2 U A B O L E
     .obtain H|H:=lt_or_ge ((r-e)/2) 1
      .exact _c0 _E 4 H M.2 B L
      .exact _c18 _E 13 F N H K P Q M.1 C.2 A.1 A.2 S O E
    .obtain A|A:=A
     .exact _c18 _E 14 F N b K P Q M.1 C.2 U A B O E
     .exact _c0 _E 20 A.1 B
    .obtain A|A:=A
     .exact _c18 _E 15 F N K P Q C.2 U A B O L E
     .exact _c0 _E 22 A.2 B
    .obtain A|A:=A
     .exact _c18 _E 16 F N b K P Q M.1 C.2 U A B O E
     .obtain H|H:=lt_or_ge ((r-e)/2) 1
      .exact _c0 _E 4 H M.2 A.1 L
      .exact _c18 _E 13 F N H K P Q M.1 C.2 A.1 A.2 S O E
  .obtain b|b:=lt_or_ge ((r-e)/2) 0
   .exact _c0 _E 1 b M.2 L d
   .obtain B|B|B|B:=B
    .obtain A|A:=A
     .exact _c18 _E 17 F N K Q C.2 U A B O G L E
     .obtain H|H:=lt_or_ge ((r-e)/2) 1
      .exact _c0 _E 4 H M.2 B L
      .exact _c18 _E 18 F N H K Q M.1 C.2 A.1 A.2 S O G E
    .obtain A|A:=A
     .exact _c18 _E 19 F N b K Q M.1 C.2 U A B O G E
     .exact _c0 _E 20 A.1 B
    .obtain A|A:=A
     .exact _c18 _E 20 F N K Q C.2 U A B O G L E
     .exact _c0 _E 22 A.2 B
    .obtain A|A:=A
     .exact _c18 _E 21 F N b K Q M.1 C.2 U A B O G E
     .obtain H|H:=lt_or_ge ((r-e)/2) 1
      .exact _c0 _E 4 H M.2 A.1 L
      .exact _c18 _E 18 F N H K Q M.1 C.2 A.1 A.2 S O G E
private theorem Q75E773x1 (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=256) (Q:0<=fund) (S:8*k-4*w-34-31*i<=fund):0<=Q75E773.value i v k r e g c x D+0*fund:=by
 obtain ⟨F,T,G,U,V,W,H,b,d,K,L,M,f⟩:=C
 obtain ⟨B,N,j,l,m,n,o,p,q,s,t,O,u,y,z,Ua⟩:=E
 have hg:0<g:=by clear * - B A;omega
 suffices ans:0<=(661)*k+(4342)*r+(-4999)*e+(-2971)*g+(6551)*i+(-9999)*v+(1981)*D+(10001)*e+(1487)*c+(331)*x by
  simp only[EdgeRate70.value,Q75E773,if_pos hg]
  exact _qLB fun _J=>_c18 [r,e,g,k,v,i,x,c,D,0,0,fund] 22 _J ans
 by_contra! hn
 have P:1+(661)*k+(4342)*r+(-4999)*e+(-2971)*g+(6551)*i+(-9999)*v+(1981)*D+(10001)*e+(1487)*c+(331)*x<=0:=by clear * - hn;omega
 exact _c18 [r,e,g,k,v,i,x,c,D,0,h] 23 P A F L M B N G O H K
private theorem Q75E773x2 (V:EdgeCore70 i v k r e w g a c x D h) (W:EdgeCase270 i v k r e w g a c x D h)
 (C:h=256) (f:0<=fund) (j:8*k-4*w-34-31*i<=fund):0<=Q75E773.value i v k r e g c x D+0*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,0,a]
 obtain ⟨F,l,P,m,b,S,n,G,d,U,H,o,p⟩:=V
 obtain ⟨T,K,O,Q,A,q,s,t,u,y,z,L,N,Ua,B,Ub,Uc,E⟩:=W
 have hg:0<g:=by clear * - T C;omega
 suffices ans:0<=(661)*k+(4342)*r+(-4999)*e+(-2971)*g+(6551)*i+(-9999)*v+(1981)*D+(10001)*e+(1487)*c+(331)*x by
  simp only[EdgeRate70.value,Q75E773,if_pos hg]
  exact _qLB fun _J=>_c18 _E 22 _J ans
 by_contra! hn
 have M:1+(661)*k+(4342)*r+(-4999)*e+(-2971)*g+(6551)*i+(-9999)*v+(1981)*D+(10001)*e+(1487)*c+(331)*x<=0:=by clear * - hn;omega
 obtain E|E|E|E:=E
 .obtain A|A|A:=A
  .obtain B|B:=B
   .exact _c18 _E 24 M C F H K Q A L.1 N B S G
   .exact _c18 _E 25 M C F H K Q A P L.1 N B G
  .exact _c18 _E 26 C A E
  .exact _c18 _E 27 M C F H K A P L.1 N E S G
 .obtain O|O:=O
  .obtain A|A|A:=A
   .obtain B|B:=B
    .exact _c18 _E 24 M C F H K Q A L.1 N B S G
    .exact _c18 _E 25 M C F H K Q A P L.1 N B G
   .exact _c18 _E 28 C O A
   .exact _c18 _E 29 M C F H K O A P L.1 N S G
  .obtain B|B:=B
   .exact _c18 _E 30 M C F H K O Q L.1 B E S G
   .exact _c18 _E 31 M C F H K O Q P L.1 B E G
 .exact _c19 _E 0 M C F H T K P L.2 N E G d U
 .exact _c19 _E 1 M C F H T K L.1 N E b G U
private theorem Q75E773x3 (T:EdgeCore70 i v k r e w g a c x D h) (U:EdgeCase370 i v k r e w g a c x D h)
 (B:h=256) (W:0<=fund) (b:8*k-4*w-34-31*i<=fund):0<=Q75E773.value i v k r e g c x D+0*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,0,a]
 obtain ⟨C,d,V,f,j,l,m,L,E,M,F,N,n⟩:=T
 obtain ⟨O,G,o,S,p,A,q,s,t,u,y,H,P,Q,z⟩:=U
 have hg:0<g:=by clear * - O B;omega
 suffices ans:0<=(661)*k+(4342)*r+(-4999)*e+(-2971)*g+(6551)*i+(-9999)*v+(1981)*D+(10001)*e+(1487)*c+(331)*x by
  simp only[EdgeRate70.value,Q75E773,if_pos hg]
  exact _qLB fun _J=>_c18 _E 22 _J ans
 by_contra! hn
 have K:1+(661)*k+(4342)*r+(-4999)*e+(-2971)*g+(6551)*i+(-9999)*v+(1981)*D+(10001)*e+(1487)*c+(331)*x<=0:=by clear * - hn;omega
 obtain A|A|A|A:=A
 .exact _c19 _E 2 K B C F N G S A H.1 P Q L E
 .exact _c19 _E 3 K B C F O G A H.1 P Q L E M
 .exact _c19 _E 4 K B C F N O G A V H.1 L E M
 .exact _c19 _E 5 K B C F N G S A H.1 P Q E M
theorem Q75E773good (height:h=256):Q75E773.Good72 0 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact Q75E773x0 base cur height pos floor
 .exact Q75E773x1 base cur height pos floor
 .exact Q75E773x2 base cur height pos floor
 .exact Q75E773x3 base cur height pos floor
def Q75E924 : EdgeRate70 :=⟨1,8223,-8220,-4932,8339,-9999,3288,10001,2468,552⟩
private theorem Q75E924x0 (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase070 i v k r e w g a c x D h)
 (L:h=256) (b:0<=fund) (T:8*k-4*w-34-31*i<=fund):0<=Q75E924.value i v k r e g c x D+138*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2]
 obtain ⟨M,n,Q,o,C,U,j,V,p,F,N,d,P⟩:=l
 obtain ⟨E,f,O,A,q,s,t,S,K,B⟩:=m
 have hg:¬0<g:=by clear * - E L;omega
 suffices ans:0<=(1)*k+(8223)*r+(-8220)*e+(-4932)*g+(8339)*i+(-9999)*v+(3288)*D+(10001)*0+(2468)*c+(552)*x+(138)*fund by
  simp only[EdgeRate70.value,Q75E924,if_neg hg]
  exact _qLB fun _J=>_c19 _E 6 _J ans
 by_contra! hn
 have G:1+(1)*k+(8223)*r+(-8220)*e+(-4932)*g+(8339)*i+(-9999)*v+(3288)*D+(10001)*0+(2468)*c+(552)*x+(138)*fund≤0:=by clear * - hn;omega
 obtain B|B|B:=B
 .obtain O|O:=O
  .obtain H|H:=lt_or_ge ((r-e)/2) 0
   .exact _c0 _E 1 H P.2 C U
   .obtain K|K|K:=K
    .exact _c19 _E 7 G L b N E.2 O Q K B C j V F
    .exact _c19 _E 8 G T L M N E.2 f Q K B C U F
    .obtain A|A:=A
     .exact _c19 _E 9 G H b M N P.1 E.2 f O A B V F
     .obtain W|W:=lt_or_ge ((r-e)/2) 1
      .exact _c0 _E 4 W P.2 A.1 C
      .exact _c19 _E 10 G W b M N P.1 E.2 O Q K.2 B V F
  .obtain H|H:=lt_or_ge ((r-e)/2) 0
   .exact _c0 _E 1 H P.2 C U
   .obtain K|K|K:=K
    .exact _c19 _E 11 G T L M N E.2 O Q K B C V F
    .exact _c19 _E 8 G T L M N E.2 f Q K B C U F
    .obtain A|A:=A
     .exact _c19 _E 12 G H b M N P.1 E.2 O A B U V F
     .obtain W|W:=lt_or_ge ((r-e)/2) 1
      .exact _c0 _E 4 W P.2 A.1 C
      .exact _c19 _E 13 G W b M N P.1 E.2 A.1 A.2 Q K.1 B F
 .obtain O|O:=O
  .exact _c19 _E 14 G L b N d E.2 O Q B C j V F
  .exact _c19 _E 15 G T L M N d E.2 O Q B C V F
 .obtain S|S|S|S:=S
  .exact _c19 _E 16 G T L M N E.2 f Q S B C U F
  .exact _c18 _E 11 L S B
  .obtain H|H:=lt_or_ge ((r-e)/2) 0
   .exact _c0 _E 1 H P.2 C U
   .obtain A|A:=A
    .exact _c19 _E 17 G T L H M N d P.1 E.2 f A S C F
    .exact _c19 _E 18 G T L M N d E.2 A.1 A.2 Q S C F
  .obtain H|H:=lt_or_ge ((r-e)/2) 0
   .exact _c0 _E 1 H P.2 C U
   .obtain A|A:=A
    .exact _c19 _E 19 G T L H M d P.1 E.2 f A S B C F
    .exact _c19 _E 20 G T L M d E.2 A.1 A.2 Q S B C F
private theorem Q75E924x1 (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=256) (T:0<=fund) (F:8*k-4*w-34-31*i<=fund):0<=Q75E924.value i v k r e g c x D+138*fund:=by
 obtain ⟨G,U,H,V,W,b,K,L,d,M,N,O,f⟩:=C
 obtain ⟨B,P,j,l,m,n,o,p,q,s,t,Q,u,y,z,Ua⟩:=E
 have hg:0<g:=by clear * - B A;omega
 suffices ans:0<=(1)*k+(8223)*r+(-8220)*e+(-4932)*g+(8339)*i+(-9999)*v+(3288)*D+(10001)*e+(2468)*c+(552)*x+(138)*fund by
  simp only[EdgeRate70.value,Q75E924,if_pos hg]
  exact _qLB fun _J=>_c19 [r,e,g,k,v,i,x,c,D,0,0,fund] 21 _J ans
 by_contra! hn
 have S:1+(1)*k+(8223)*r+(-8220)*e+(-4932)*g+(8339)*i+(-9999)*v+(3288)*D+(10001)*e+(2468)*c+(552)*x+(138)*fund≤0:=by clear * - hn;omega
 exact _c19 [r,e,g,k,v,i,x,c,D,w,h,fund] 22 S F A G N O B P H Q K L M
private theorem Q75E924x2 (d:EdgeCore70 i v k r e w g a c x D h) (f:EdgeCase270 i v k r e w g a c x D h)
 (C:h=256) (P:0<=fund) (S:8*k-4*w-34-31*i<=fund):0<=Q75E924.value i v k r e g c x D+138*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,0,a]
 obtain ⟨N,l,T,m,W,U,n,F,j,b,G,o,p⟩:=d
 obtain ⟨V,H,E,Q,A,q,s,t,u,y,z,K,O,Ua,B,Ub,Uc,L⟩:=f
 have hg:0<g:=by clear * - V C;omega
 suffices ans:0<=(1)*k+(8223)*r+(-8220)*e+(-4932)*g+(8339)*i+(-9999)*v+(3288)*D+(10001)*e+(2468)*c+(552)*x+(138)*fund by
  simp only[EdgeRate70.value,Q75E924,if_pos hg]
  exact _qLB fun _J=>_c19 _E 21 _J ans
 by_contra! hn
 have M:1+(1)*k+(8223)*r+(-8220)*e+(-4932)*g+(8339)*i+(-9999)*v+(3288)*D+(10001)*e+(2468)*c+(552)*x+(138)*fund≤0:=by clear * - hn;omega
 obtain L|L|L|L:=L
 .obtain A|A|A:=A
  .obtain B|B:=B
   .exact _c19 _E 23 M C P N G H Q A K.1 O B U F
   .exact _c19 _E 24 M C P N G H Q A K.1 O B W F
  .exact _c18 _E 26 C A L
  .exact _c19 _E 25 M S C N G H A T K.1 O L U F
 .obtain B|B:=B
  .obtain E|E:=E
   .obtain A|A|A:=A
    .exact _c19 _E 23 M C P N G H Q A K.1 O B U F
    .exact _c18 _E 28 C E A
    .exact _c19 _E 26 M S C P G H E A K.1 O B U F
   .exact _c19 _E 27 M P N G H E Q K.1 B L U F
  .obtain E|E:=E
   .obtain A|A|A:=A
    .exact _c19 _E 28 M C P N G H Q A T K.1 O B F
    .exact _c18 _E 28 C E A
    .exact _c19 _E 29 M S C N G H E A T K.1 O B F
   .exact _c19 _E 30 M P N G H E Q K.1 B L W F
 .exact _c19 _E 31 M S C P G V H T K.2 O L F j b
 .exact _c20 _E 0 M S C N G V H T K.1 O L F b
private theorem Q75E924x3 (V:EdgeCore70 i v k r e w g a c x D h) (W:EdgeCase370 i v k r e w g a c x D h)
 (B:h=256) (H:0<=fund) (b:8*k-4*w-34-31*i<=fund):0<=Q75E924.value i v k r e g c x D+138*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,0,a]
 obtain ⟨K,f,T,d,j,l,m,L,C,M,E,N,n⟩:=V
 obtain ⟨O,P,o,U,p,A,q,s,t,u,y,F,Q,S,z⟩:=W
 have hg:0<g:=by clear * - O B;omega
 suffices ans:0<=(1)*k+(8223)*r+(-8220)*e+(-4932)*g+(8339)*i+(-9999)*v+(3288)*D+(10001)*e+(2468)*c+(552)*x+(138)*fund by
  simp only[EdgeRate70.value,Q75E924,if_pos hg]
  exact _qLB fun _J=>_c19 _E 21 _J ans
 by_contra! hn
 have G:1+(1)*k+(8223)*r+(-8220)*e+(-4932)*g+(8339)*i+(-9999)*v+(3288)*D+(10001)*e+(2468)*c+(552)*x+(138)*fund≤0:=by clear * - hn;omega
 obtain A|A|A|A:=A
 .exact _c20 _E 1 G B H K E N P U A F.1 Q S L C
 .exact _c20 _E 2 G B H K E O P A F.1 Q S L C M
 .exact _c20 _E 3 G B H K E N O P A T F.1 L C M
 .exact _c20 _E 4 G b B E N U A T F.1 Q S d C M
theorem Q75E924good (height:h=256):Q75E924.Good72 138 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact Q75E924x0 base cur height pos floor
 .exact Q75E924x1 base cur height pos floor
 .exact Q75E924x2 base cur height pos floor
 .exact Q75E924x3 base cur height pos floor
def Q75E961 : EdgeRate70 :=⟨1,821296,-821293,-492088,749795,-999999,328144,1,246109,54996⟩
private theorem Q75E961x0 (m:EdgeCore70 i v k r e w g a c x D h) (n:EdgeCase070 i v k r e w g a c x D h)
 (G:256<=h) (j:0<=fund) (P:8*k-4*w-34-31*i<=fund):0<=Q75E961.value i v k r e g c x D+13749*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2]
 obtain ⟨L,o,T,p,H,b,l,d,q,C,O,V,Q⟩:=m
 obtain ⟨B,W,U,A,s,t,K,M,S,E⟩:=n
 have hg:¬0<g:=by clear * - B G;omega
 suffices ans:0<=(1)*k+(821296)*r+(-821293)*e+(-492088)*g+(749795)*i+(-999999)*v+(328144)*D+(1)*0+(246109)*c+(54996)*x+(13749)*fund by
  simp only[EdgeRate70.value,Q75E961,if_neg hg]
  exact _qLB fun _J=>_c20 _E 5 _J ans
 by_contra! hn
 have F:1+(1)*k+(821296)*r+(-821293)*e+(-492088)*g+(749795)*i+(-999999)*v+(328144)*D+(1)*0+(246109)*c+(54996)*x+(13749)*fund≤0:=by clear * - hn;omega
 obtain E|E|E:=E
 .obtain U|U:=U
  .obtain N|N:=lt_or_ge ((r-e)/2) 0
   .exact _c0 _E 1 N Q.2 H b
   .obtain S|S|S:=S
    .exact _c20 _E 6 F G j O B.2 U T S E H l d C
    .exact _c20 _E 7 F P G L O B.2 W T S E H b C
    .obtain A|A:=A
     .exact _c20 _E 8 F N j L O Q.1 B.2 U A E b d C
     .obtain f|f:=lt_or_ge ((r-e)/2) 1
      .exact _c0 _E 4 f Q.2 A.1 H
      .exact _c20 _E 9 F f j L O Q.1 B.2 U T S.2 E d C
  .obtain N|N:=lt_or_ge ((r-e)/2) 0
   .exact _c0 _E 1 N Q.2 H b
   .obtain S|S|S:=S
    .exact _c20 _E 10 F P G L O B.2 U T S E H d C
    .exact _c20 _E 7 F P G L O B.2 W T S E H b C
    .obtain A|A:=A
     .exact _c20 _E 11 F N j L O Q.1 B.2 U A E b d C
     .obtain f|f:=lt_or_ge ((r-e)/2) 1
      .exact _c0 _E 4 f Q.2 A.1 H
      .exact _c20 _E 12 F f j L O Q.1 B.2 A.1 A.2 T S.1 E C
 .obtain U|U:=U
  .exact _c20 _E 13 F G j O V B.2 U T E H l d C
  .exact _c20 _E 14 F P G L O V B.2 U T E H d C
 .obtain M|M|M|M:=M
  .exact _c20 _E 15 F P G L O B.2 W T M E H b C
  .exact _c20 _E 16 G M E
  .obtain N|N:=lt_or_ge ((r-e)/2) 0
   .exact _c0 _E 1 N Q.2 H b
   .obtain A|A:=A
    .obtain K|K|K|K:=K
     .exact _c20 _E 17 F P G L O V B.2 W A K M H C
     .exact _c20 _E 18 F P G N L O V Q.1 B.2 W A K M C
     .exact _c20 _E 19 F P G O V B.2 W A K T M H C
     .exact _c20 _E 20 F P G N L O V Q.1 B.2 W A K M C
    .exact _c20 _E 21 F P G L O V B.2 A.1 A.2 T M H C
  .obtain N|N:=lt_or_ge ((r-e)/2) 0
   .exact _c0 _E 1 N Q.2 H b
   .obtain A|A:=A
    .obtain K|K|K|K:=K
     .exact _c20 _E 22 F P G L V B.2 W A K M E H C
     .exact _c20 _E 23 F P G N L V Q.1 B.2 W A K M E C
     .exact _c20 _E 24 F P G V B.2 W A K T M E H C
     .exact _c20 _E 25 F P G N L V Q.1 B.2 W A K M E C
    .exact _c20 _E 26 F P G L V B.2 A.1 A.2 T M E H C
private theorem Q75E961x1 (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:256<=h) (T:0<=fund) (F:8*k-4*w-34-31*i<=fund):0<=Q75E961.value i v k r e g c x D+13749*fund:=by
 obtain ⟨G,U,H,V,K,W,L,M,b,N,O,P,d⟩:=C
 obtain ⟨B,f,j,l,m,n,o,p,q,s,t,Q,u,y,z,Ua⟩:=E
 have hg:0<g:=by clear * - B A;omega
 suffices ans:0<=(1)*k+(821296)*r+(-821293)*e+(-492088)*g+(749795)*i+(-999999)*v+(328144)*D+(1)*e+(246109)*c+(54996)*x+(13749)*fund by
  simp only[EdgeRate70.value,Q75E961,if_pos hg]
  exact _qLB fun _J=>_c20 [r,e,g,k,v,i,x,c,D,0,0,fund] 27 _J ans
 by_contra! hn
 have S:1+(1)*k+(821296)*r+(-821293)*e+(-492088)*g+(749795)*i+(-999999)*v+(328144)*D+(1)*e+(246109)*c+(54996)*x+(13749)*fund≤0:=by clear * - hn;omega
 exact _c20 [r,e,g,k,v,i,x,c,D,w,h,fund] 28 S F A G O P B H Q K L M N
private theorem Q75E961x2 (m:EdgeCore70 i v k r e w g a c x D h) (n:EdgeCase270 i v k r e w g a c x D h)
 (B:256<=h) (O:0<=fund) (V:8*k-4*w-34-31*i<=fund):0<=Q75E961.value i v k r e g c x D+13749*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2,a]
 obtain ⟨P,p,Q,q,E,b,s,F,o,l,G,t,S⟩:=m
 obtain ⟨f,j,H,U,A,u,y,z,Ua,Ub,Uc,K,N,W,C,Ud,Ue,M⟩:=n
 have hg:0<g:=by clear * - f B;omega
 suffices ans:0<=(1)*k+(821296)*r+(-821293)*e+(-492088)*g+(749795)*i+(-999999)*v+(328144)*D+(1)*e+(246109)*c+(54996)*x+(13749)*fund by
  simp only[EdgeRate70.value,Q75E961,if_pos hg]
  exact _qLB fun _J=>_c20 _E 27 _J ans
 by_contra! hn
 have L:1+(1)*k+(821296)*r+(-821293)*e+(-492088)*g+(749795)*i+(-999999)*v+(328144)*D+(1)*e+(246109)*c+(54996)*x+(13749)*fund≤0:=by clear * - hn;omega
 obtain M|M|M|M:=M
 .obtain A|A|A:=A
  .obtain W|W:=W
   .obtain T|T:=lt_or_ge ((r-e)/2) 0
    .exact _c0 _E 1 T S.2 E b
    .obtain C|C:=C
     .exact _c20 _E 29 L B T O P G S.1 U A K.1 N W C F
     .exact _c20 _E 30 L B O P G U A Q K.1 W C E F
   .exact _c20 _E 31 L V B P G U A Q K.1 N W E F
  .exact _c21 _E 0 B A M
  .exact _c21 _E 1 L V B P G A Q K.1 N M E b F
 .obtain d|d:=lt_or_ge ((r-e)/2) 0
  .exact _c0 _E 1 d S.2 E b
  .obtain C|C:=C
   .obtain H|H:=H
    .obtain A|A|A:=A
     .exact _c21 _E 2 L B d O P G S.1 U A K.1 N C E F
     .exact _c21 _E 3 B H A
     .exact _c21 _E 4 L V B O G H A K.1 N C E b F
    .exact _c21 _E 5 L B d O P G S.1 H U K.1 C M b F
   .obtain T|T:=lt_or_ge ((r-e)/2) 1
    .exact _c0 _E 4 T S.2 C E
    .obtain H|H:=H
     .obtain A|A|A:=A
      .exact _c21 _E 6 L B T O P G S.1 U A Q K.1 N E F
      .exact _c21 _E 3 B H A
      .exact _c21 _E 7 L V B G j H A Q K.1 N C E F
     .exact _c21 _E 8 L B T O P G S.1 j H U Q K.1 M F
 .exact _c21 _E 9 L V B O G f Q K.2 N M E F o l
 .exact _c21 _E 10 L V B G f j Q K.1 N M E F l
private theorem Q75E961x3 (Ui:EdgeCore70 i v k r e w g a c x D h) (Uj:EdgeCase370 i v k r e w g a c x D h)
 (T:256<=h) (H:0<=fund) (V:8*k-4*w-34-31*i<=fund):0<=Q75E961.value i v k r e g c x D+13749*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2,a]
 obtain ⟨Q,W,S,Ul,C,Um,Un,O,E,K,F,L,N⟩:=Ui
 obtain ⟨M,Uk,Uo,j,Up,A,Uq,Ur,Us,Ut,U,B,b,d,P⟩:=Uj
 have hg:0<g:=by clear * - M T;omega
 suffices ans:0<=(1)*k+(821296)*r+(-821293)*e+(-492088)*g+(749795)*i+(-999999)*v+(328144)*D+(1)*e+(246109)*c+(54996)*x+(13749)*fund by
  simp only[EdgeRate70.value,Q75E961,if_pos hg]
  exact _qLB fun _J=>_c20 _E 27 _J ans
 by_contra! hn
 have G:1+(1)*k+(821296)*r+(-821293)*e+(-492088)*g+(749795)*i+(-999999)*v+(328144)*D+(1)*e+(246109)*c+(54996)*x+(13749)*fund≤0:=by clear * - hn;omega
 obtain A|A|A|A:=A
 .exact _c21 _E 11 G V T H F L j A B.1 b d C O E
 .exact _c21 _E 12 G V T H F M A B.1 b d C O E K
 .obtain f|f:=lt_or_ge ((r-e)/2) 358
  .exact _c21 _E 13 T f W N.2 M A S B.1 C O E
  .obtain Uh|Uh:=lt_or_ge e 1
   .exact _c21 _E 14 G T Uh H Q F L M Uk A B.1 O E K
   .obtain U|U|U|U:=U
    .exact _c21 _E 15 G V T H F L j A S U B.1 C O E
    .exact _c21 _E 16 G V f H F N.1 U B.1 b d C O E K
    .exact _c21 _E 17 G V T H F L M S U B.1 C O E K
    .obtain P|P:=P
     .obtain l|l:=lt_or_ge k 666
      .exact _c21 _E 18 G f l H W F L N.1 M S B.1 C O E K
      .obtain m|m:=lt_or_ge ((r-e)/2) 359
       .exact _c21 _E 19 G l m H Q F L N.2 M A B.1 P C E K
       .obtain n|n:=lt_or_ge k 668
        .exact _c21 _E 20 G m n H F L N.1 M A S B.1 C O E K
        .obtain o|o:=lt_or_ge ((r-e)/2) 360
         .exact _c21 _E 21 G n o H Q F L N.2 M A B.1 P C E K
         .obtain p|p:=lt_or_ge k 670
          .exact _c21 _E 22 G p o H F L N.1 M A B.1 P C O E K
          .obtain q|q:=lt_or_ge ((r-e)/2) 361
           .exact _c21 _E 23 G p q H Q F L N.2 M A B.1 P C E K
           .obtain s|s:=lt_or_ge k 672
            .exact _c21 _E 24 G q s H F L N.1 M A B.1 P C O E K
            .obtain t|t:=lt_or_ge ((r-e)/2) 362
             .exact _c21 _E 25 G s t H Q F L N.2 M A B.1 P C E K
             .obtain u|u:=lt_or_ge k 674
              .exact _c21 _E 26 G t u H F L N.1 M A B.1 P C O E K
              .obtain y|y:=lt_or_ge ((r-e)/2) 363
               .exact _c21 _E 27 G u y H Q F L N.2 M A B.1 P C E K
               .obtain z|z:=lt_or_ge k 676
                .exact _c21 _E 28 G y z H F L N.1 M A B.1 P C O E K
                .obtain Ua|Ua:=lt_or_ge ((r-e)/2) 364
                 .exact _c21 _E 29 G z Ua H Q F L N.2 M A B.1 P C E K
                 .obtain Ub|Ub:=lt_or_ge k 677
                  .exact _c21 _E 30 G Ua Ub H W F L N.1 M S B.1 C O E K
                  .obtain Uc|Uc:=lt_or_ge ((r-e)/2) 365
                   .exact _c21 _E 31 G Ub Uc H Q F L N.2 M A B.1 P C E K
                   .obtain Ud|Ud:=lt_or_ge k 679
                    .exact _c22 _E 0 G Uc Ud H W F L N.1 M S B.1 C O E K
                    .obtain Ue|Ue:=lt_or_ge ((r-e)/2) 366
                     .exact _c22 _E 1 G Ud Ue H Q F L N.2 M A B.1 P C E K
                     .obtain Uf|Uf:=lt_or_ge k 681
                      .exact _c22 _E 2 G Ue Uf H F L N.1 M A S B.1 C O E K
                      .obtain Ug|Ug:=lt_or_ge ((r-e)/2) 367
                       .exact _c22 _E 3 G Uf Ug H Q F L N.2 M A B.1 P C E K
                       .exact _c22 _E 4 G Ug H Q F L N.1 M A B.1 P C O E K
     .exact _c22 _E 5 G T H Q F L M A S B.1 P.1 C O K
 .exact _c22 _E 6 G V T F L j A S B.1 b d C E K
theorem Q75E961good (height:256<=h):Q75E961.Good72 13749 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact Q75E961x0 base cur height pos floor
 .exact Q75E961x1 base cur height pos floor
 .exact Q75E961x2 base cur height pos floor
 .exact Q75E961x3 base cur height pos floor
def Q75F105 : EdgeRate70 :=⟨657,4349,-4999,-2919,658,-9999,1947,1,1461,329⟩
private theorem Q75F105x0 (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase070 i v k r e w g a c x D h)
 (M:h=32) (o:0<=fund) (p:8*k-4*w-34-31*i<=fund):0<=Q75F105.value i v k r e g c x D+0*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2]
 obtain ⟨N,n,Q,q,L,f,j,U,s,E,P,S,K⟩:=l
 obtain ⟨C,V,W,A,t,u,B,O,T,G⟩:=m
 have hg:¬0<g:=by clear * - C M;omega
 suffices ans:0<=(657)*k+(4349)*r+(-4999)*e+(-2919)*g+(658)*i+(-9999)*v+(1947)*D+(1)*0+(1461)*c+(329)*x by
  simp only[EdgeRate70.value,Q75F105,if_neg hg]
  exact _qLB fun _J=>_c22 _E 7 _J ans
 by_contra! hn
 have F:1+(657)*k+(4349)*r+(-4999)*e+(-2919)*g+(658)*i+(-9999)*v+(1947)*D+(1)*0+(1461)*c+(329)*x<=0:=by clear * - hn;omega
 obtain G|G|G:=G
 .obtain d|d:=lt_or_ge ((r-e)/2) 0
  .exact _c0 _E 1 d K.2 L f
  .obtain T|T|T:=T
   .obtain W|W:=W
    .exact _c22 _E 8 F M P C.2 W Q T G L j U E
    .exact _c22 _E 9 F M N P C.2 W Q T G L U E
   .exact _c22 _E 10 F M d N P K.1 C.2 V Q T G L E
   .obtain B|B|B|B:=B
    .obtain A|A:=A
     .exact _c22 _E 11 F N P C.2 A B T.1 G L U E
     .obtain H|H:=lt_or_ge ((r-e)/2) 1
      .exact _c0 _E 4 H K.2 B L
      .exact _c22 _E 12 F H N P K.1 C.2 A.1 A.2 Q T.1 G E
    .obtain A|A:=A
     .exact _c22 _E 13 F d N P K.1 C.2 A B T.1 G U E
     .exact _c0 _E 20 A.1 B
    .exact _c22 _E 14 F n P C.2 B Q T.2 G L U E
    .obtain A|A:=A
     .exact _c22 _E 15 F d N P K.1 C.2 A B T.1 G U E
     .obtain H|H:=lt_or_ge ((r-e)/2) 1
      .exact _c0 _E 4 H K.2 A.1 L
      .exact _c22 _E 16 F H N P K.1 C.2 B Q T.1 G U E
 .obtain W|W:=W
  .exact _c22 _E 17 F M P S C.2 W Q G L j U E
  .exact _c22 _E 18 F M N P S C.2 W Q G L U E
 .obtain O|O|O|O:=O
  .exact _c22 _E 19 F M N P C.2 V Q O G L f E
  .exact _c11 _E 10 M O G
  .obtain b|b:=lt_or_ge ((r-e)/2) 0
   .exact _c0 _E 1 b K.2 L f
   .obtain B|B|B|B:=B
    .obtain A|A:=A
     .exact _c22 _E 20 F M N P S C.2 V A B O L E
     .obtain H|H:=lt_or_ge ((r-e)/2) 1
      .exact _c0 _E 4 H K.2 B L
      .exact _c22 _E 21 F M H N P S K.1 C.2 A.1 A.2 Q O E
    .obtain A|A:=A
     .exact _c22 _E 22 F M b N P S K.1 C.2 V A B O E
     .exact _c0 _E 20 A.1 B
    .obtain A|A:=A
     .exact _c22 _E 23 F M P S C.2 V A B Q O L E
     .exact _c0 _E 22 A.2 B
    .obtain A|A:=A
     .exact _c22 _E 24 F M b N P S K.1 C.2 V A B O E
     .obtain H|H:=lt_or_ge ((r-e)/2) 1
      .exact _c0 _E 4 H K.2 A.1 L
      .exact _c22 _E 21 F M H N P S K.1 C.2 A.1 A.2 Q O E
  .obtain b|b:=lt_or_ge ((r-e)/2) 0
   .exact _c0 _E 1 b K.2 L f
   .obtain B|B|B|B:=B
    .obtain A|A:=A
     .exact _c22 _E 25 F M N S C.2 V A B O G L E
     .obtain H|H:=lt_or_ge ((r-e)/2) 1
      .exact _c0 _E 4 H K.2 B L
      .exact _c22 _E 26 F M H N S K.1 C.2 A.1 A.2 Q O G E
    .obtain A|A:=A
     .exact _c22 _E 27 F M b N S K.1 C.2 V A B O G E
     .exact _c0 _E 20 A.1 B
    .obtain A|A:=A
     .exact _c22 _E 28 F M S C.2 V A B Q O G L E
     .exact _c0 _E 22 A.2 B
    .obtain A|A:=A
     .exact _c22 _E 29 F M b N S K.1 C.2 V A B O G E
     .obtain H|H:=lt_or_ge ((r-e)/2) 1
      .exact _c0 _E 4 H K.2 A.1 L
      .exact _c22 _E 26 F M H N S K.1 C.2 A.1 A.2 Q O G E
private theorem Q75F105x1 (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=32) (Q:0<=fund) (S:8*k-4*w-34-31*i<=fund):0<=Q75F105.value i v k r e g c x D+0*fund:=by
 obtain ⟨F,T,G,U,H,V,K,W,b,L,M,N,d⟩:=C
 obtain ⟨B,f,j,l,m,n,o,p,q,s,t,O,u,y,z,Ua⟩:=E
 have hg:0<g:=by clear * - B A;omega
 suffices ans:0<=(657)*k+(4349)*r+(-4999)*e+(-2919)*g+(658)*i+(-9999)*v+(1947)*D+(1)*e+(1461)*c+(329)*x by
  simp only[EdgeRate70.value,Q75F105,if_pos hg]
  exact _qLB fun _J=>_c22 [r,e,g,k,v,i,x,c,D,0,0,fund] 30 _J ans
 by_contra! hn
 have P:1+(657)*k+(4349)*r+(-4999)*e+(-2919)*g+(658)*i+(-9999)*v+(1947)*D+(1)*e+(1461)*c+(329)*x<=0:=by clear * - hn;omega
 exact _c22 [r,e,g,k,v,i,x,c,D,0,h] 31 P A F M N B G O H K L
private theorem Q75F105x2 (p:EdgeCore70 i v k r e w g a c x D h) (q:EdgeCase270 i v k r e w g a c x D h)
 (B:h=32) (u:0<=fund) (y:8*k-4*w-34-31*i<=fund):0<=Q75F105.value i v k r e g c x D+0*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2,a]
 obtain ⟨V,s,N,z,C,j,Ua,L,t,o,G,Ub,P⟩:=p
 obtain ⟨l,d,E,O,A,Uc,Ud,Ue,Uf,Ug,Uh,M,T,K,F,Ui,Uj,Q⟩:=q
 have hg:0<g:=by clear * - l B;omega
 suffices ans:0<=(657)*k+(4349)*r+(-4999)*e+(-2919)*g+(658)*i+(-9999)*v+(1947)*D+(1)*e+(1461)*c+(329)*x by
  simp only[EdgeRate70.value,Q75F105,if_pos hg]
  exact _qLB fun _J=>_c22 _E 30 _J ans
 by_contra! hn
 have H:1+(657)*k+(4349)*r+(-4999)*e+(-2919)*g+(658)*i+(-9999)*v+(1947)*D+(1)*e+(1461)*c+(329)*x<=0:=by clear * - hn;omega
 obtain Q|Q|Q|Q:=Q
 .obtain A|A|A:=A
  .obtain K|K:=K
   .obtain m|m:=lt_or_ge ((r-e)/2) 0
    .exact _c0 _E 1 m P.2 C j
    .obtain F|F:=F
     .exact _c23 _E 0 H B m V G P.1 O A M.1 K F C L
     .obtain S|S:=lt_or_ge ((r-e)/2) 1
      .exact _c0 _E 4 S P.2 F C
      .exact _c23 _E 1 H B S V G P.1 O A N M.1 K C L
   .exact _c23 _E 2 H B G d O A N M.1 T K C L
  .exact _c11 _E 25 B A Q
  .exact _c23 _E 3 H B V G A N M.1 T Q C j L
 .obtain W|W:=lt_or_ge ((r-e)/2) 0
  .exact _c0 _E 1 W P.2 C j
  .obtain U|U:=lt_or_ge k 1
   .obtain E|E:=E
    .obtain A|A|A:=A
     .obtain K|K:=K
      .obtain F|F:=F
       .exact _c23 _E 4 H B W U G P.1 O A M.1 K F C L
       .exact _c23 _E 5 H B U G O A N M.1 K F C L
      .exact _c23 _E 6 H B U G O A N M.1 T K C L
     .exact _c11 _E 27 B E A
     .exact _c23 _E 7 H B U G E A N M.1 T C j L
    .obtain F|F:=F
     .obtain S|S:=lt_or_ge i 1
      .exact _c23 _E 8 H B W U S G P.1 E O M.1 F Q L
      .obtain b|b:=lt_or_ge e 1
       .exact _c23 _E 9 H B S b G E O M.1 F Q j L
       .obtain n|n:=lt_or_ge k 0
        .exact _c23 _E 10 W b n s P.1 N M.1 L
        .exact _c23 _E 11 H B W S n G P.1 E O F Q C
     .exact _c23 _E 12 H B U G E O N M.1 F Q C L
   .obtain F|F:=F
    .obtain E|E:=E
     .obtain A|A|A:=A
      .obtain K|K:=K
       .exact _c23 _E 13 H B W U V G P.1 O A K F C
       .exact _c23 _E 14 H B G O A N M.1 T K F C L
      .exact _c11 _E 27 B E A
      .exact _c23 _E 15 H B U G E A N T F C j
     .exact _c23 _E 16 H B W U V G P.1 E O F Q C
    .obtain f|f:=lt_or_ge ((r-e)/2) 1
     .exact _c0 _E 4 f P.2 F C
     .obtain S|S:=lt_or_ge v 1
      .obtain E|E:=E
       .obtain A|A|A:=A
        .exact _c23 _E 17 H B U f S G P.1 O A N T C
        .exact _c11 _E 27 B E A
        .exact _c23 _E 18 H B U S G E A N T F C
       .exact _c23 _E 19 H B f S V G P.1 E O M.1 Q C L
      .obtain b|b:=lt_or_ge k 3
       .exact _c23 _E 20 f S b P.1 d N M.1 L
       .obtain E|E:=E
        .obtain A|A|A:=A
         .obtain K|K:=K
          .exact _c23 _E 21 H B f b V G P.1 d O A K C
          .exact _c23 _E 2 H B G d O A N M.1 T K C L
         .exact _c11 _E 27 B E A
         .exact _c23 _E 22 H B G d E A N M.1 T F C L
        .exact _c23 _E 23 H B f b V G P.1 E O N Q C
 .exact _c23 _E 24 H B G l d N M.2 T Q C L t o
 .exact _c23 _E 25 H B G l d N M.1 T Q C L o
private theorem Q75F105x3 (V:EdgeCore70 i v k r e w g a c x D h) (W:EdgeCase370 i v k r e w g a c x D h)
 (B:h=32) (b:0<=fund) (d:8*k-4*w-34-31*i<=fund):0<=Q75F105.value i v k r e g c x D+0*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,0,a]
 obtain ⟨S,f,C,j,E,l,m,L,M,N,F,O,n⟩:=V
 obtain ⟨P,T,o,U,p,A,q,s,t,u,y,G,Q,z,H⟩:=W
 have hg:0<g:=by clear * - P B;omega
 suffices ans:0<=(657)*k+(4349)*r+(-4999)*e+(-2919)*g+(658)*i+(-9999)*v+(1947)*D+(1)*e+(1461)*c+(329)*x by
  simp only[EdgeRate70.value,Q75F105,if_pos hg]
  exact _qLB fun _J=>_c22 _E 30 _J ans
 by_contra! hn
 have K:1+(657)*k+(4349)*r+(-4999)*e+(-2919)*g+(658)*i+(-9999)*v+(1947)*D+(1)*e+(1461)*c+(329)*x<=0:=by clear * - hn;omega
 obtain A|A|A|A:=A
 .exact _c23 _E 26 K B F O T U A C G.1 Q E L M
 .exact _c23 _E 27 K B F P T A C G.1 Q E L M N
 .obtain H|H:=H
  .exact _c23 _E 28 K B F O P A C G.1 H E L M N
  .exact _c23 _E 29 K B S F O P A C G.1 H.1 E L N
 .exact _c23 _E 30 K B S F O U A C G.1 Q E M N
theorem Q75F105good (height:h=32):Q75F105.Good72 0 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact Q75F105x0 base cur height pos floor
 .exact Q75F105x1 base cur height pos floor
 .exact Q75F105x2 base cur height pos floor
 .exact Q75F105x3 base cur height pos floor
def Q75F183 : EdgeRate70 :=⟨1320,8686,-9999,-5906,1321,-9999,3938,1,2954,661⟩
private theorem Q75F183x0 (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase070 i v k r e w g a c x D h)
 (H:h=64) (n:0<=fund) (o:8*k-4*w-34-31*i<=fund):0<=Q75F183.value i v k r e g c x D+0*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2]
 obtain ⟨M,m,O,p,K,b,f,U,q,E,N,P,V⟩:=j
 obtain ⟨C,S,T,A,s,t,B,L,Q,G⟩:=l
 have hg:¬0<g:=by clear * - C H;omega
 suffices ans:0<=(1320)*k+(8686)*r+(-9999)*e+(-5906)*g+(1321)*i+(-9999)*v+(3938)*D+(1)*0+(2954)*c+(661)*x by
  simp only[EdgeRate70.value,Q75F183,if_neg hg]
  exact _qLB fun _J=>_c23 _E 31 _J ans
 by_contra! hn
 have F:1+(1320)*k+(8686)*r+(-9999)*e+(-5906)*g+(1321)*i+(-9999)*v+(3938)*D+(1)*0+(2954)*c+(661)*x<=0:=by clear * - hn;omega
 obtain G|G|G:=G
 .obtain d|d:=lt_or_ge ((r-e)/2) 0
  .exact _c0 _E 1 d V.2 K b
  .obtain Q|Q|Q:=Q
   .obtain T|T:=T
    .exact _c24 _E 0 F H N C.2 T O Q G K f U E
    .exact _c24 _E 1 F H M N C.2 T O Q G K U E
   .exact _c24 _E 2 F H M N C.2 S O Q G K b E
   .obtain B|B|B|B:=B
    .exact _c24 _E 3 F M N C.2 B O Q.1 G K U E
    .obtain A|A:=A
     .exact _c24 _E 4 F d M N V.1 C.2 A B Q.1 G U E
     .exact _c0 _E 20 A.1 B
    .exact _c24 _E 5 F m N C.2 B O Q.2 G K U E
    .obtain A|A:=A
     .exact _c24 _E 6 F d M N V.1 C.2 A B Q.1 G U E
     .exact _c24 _E 7 F M N C.2 A.1 A.2 O Q.1 G K E
 .obtain T|T:=T
  .exact _c24 _E 8 F H N P C.2 T O G K f U E
  .exact _c24 _E 9 F H M N P C.2 T O G K U E
 .obtain L|L|L|L:=L
  .exact _c24 _E 10 F H M N C.2 S O L G K b E
  .exact _c14 _E 1 H L G
  .obtain W|W:=lt_or_ge ((r-e)/2) 0
   .exact _c0 _E 1 W V.2 K b
   .obtain B|B|B|B:=B
    .obtain A|A:=A
     .exact _c24 _E 11 F H M N P C.2 S A B L K E
     .exact _c24 _E 12 F H M N P C.2 A.1 A.2 O L K E
    .obtain A|A:=A
     .exact _c24 _E 13 F H W M N P V.1 C.2 S A B L E
     .exact _c0 _E 20 A.1 B
    .obtain A|A:=A
     .exact _c24 _E 14 F H N P C.2 S A B O L K E
     .exact _c0 _E 22 A.2 B
    .obtain A|A:=A
     .exact _c24 _E 15 F H W M N P V.1 C.2 S A B L E
     .exact _c24 _E 12 F H M N P C.2 A.1 A.2 O L K E
  .obtain W|W:=lt_or_ge ((r-e)/2) 0
   .exact _c0 _E 1 W V.2 K b
   .obtain B|B|B|B:=B
    .obtain A|A:=A
     .exact _c24 _E 16 F H M P C.2 S A B L G K E
     .exact _c24 _E 17 F H M P C.2 A.1 A.2 O L G K E
    .obtain A|A:=A
     .exact _c24 _E 18 F H W M P V.1 C.2 S A B L G E
     .exact _c0 _E 20 A.1 B
    .obtain A|A:=A
     .exact _c24 _E 19 F H P C.2 S A B O L G K E
     .exact _c0 _E 22 A.2 B
    .obtain A|A:=A
     .exact _c24 _E 20 F H W M P V.1 C.2 S A B L G E
     .exact _c24 _E 17 F H M P C.2 A.1 A.2 O L G K E
private theorem Q75F183x1 (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=64) (Q:0<=fund) (S:8*k-4*w-34-31*i<=fund):0<=Q75F183.value i v k r e g c x D+0*fund:=by
 obtain ⟨F,T,G,U,H,V,K,W,b,L,M,N,d⟩:=C
 obtain ⟨B,f,j,l,m,n,o,p,q,s,t,O,u,y,z,Ua⟩:=E
 have hg:0<g:=by clear * - B A;omega
 suffices ans:0<=(1320)*k+(8686)*r+(-9999)*e+(-5906)*g+(1321)*i+(-9999)*v+(3938)*D+(1)*e+(2954)*c+(661)*x by
  simp only[EdgeRate70.value,Q75F183,if_pos hg]
  exact _qLB fun _J=>_c24 [r,e,g,k,v,i,x,c,D,0,0,fund] 21 _J ans
 by_contra! hn
 have P:1+(1320)*k+(8686)*r+(-9999)*e+(-5906)*g+(1321)*i+(-9999)*v+(3938)*D+(1)*e+(2954)*c+(661)*x<=0:=by clear * - hn;omega
 exact _c24 [r,e,g,k,v,i,x,c,D,0,h] 22 P A F M N B G O H K L
private theorem Q75F183x2 (o:EdgeCore70 i v k r e w g a c x D h) (p:EdgeCase270 i v k r e w g a c x D h)
 (C:h=64) (t:0<=fund) (u:8*k-4*w-34-31*i<=fund):0<=Q75F183.value i v k r e g c x D+0*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2,a]
 obtain ⟨T,b,P,y,E,W,z,H,q,n,F,Ua,Q⟩:=o
 obtain ⟨f,s,M,N,A,Ub,Uc,Ud,Ue,Uf,Ug,K,U,L,B,Uh,Ui,O⟩:=p
 have hg:0<g:=by clear * - f C;omega
 suffices ans:0<=(1320)*k+(8686)*r+(-9999)*e+(-5906)*g+(1321)*i+(-9999)*v+(3938)*D+(1)*e+(2954)*c+(661)*x by
  simp only[EdgeRate70.value,Q75F183,if_pos hg]
  exact _qLB fun _J=>_c24 _E 21 _J ans
 by_contra! hn
 have G:1+(1320)*k+(8686)*r+(-9999)*e+(-5906)*g+(1321)*i+(-9999)*v+(3938)*D+(1)*e+(2954)*c+(661)*x<=0:=by clear * - hn;omega
 obtain O|O|O|O:=O
 .obtain A|A|A:=A
  .obtain L|L:=L
   .obtain j|j:=lt_or_ge ((r-e)/2) 0
    .exact _c0 _E 1 j Q.2 E W
    .obtain B|B:=B
     .exact _c24 _E 23 G C j T F Q.1 N A K.1 L B E H
     .exact _c24 _E 24 G C T F N A P K.1 L B E H
   .exact _c24 _E 25 G C b F N A P K.1 U L E H
  .exact _c14 _E 14 C A O
  .exact _c24 _E 26 G C T F A P K.1 U O E W H
 .obtain V|V:=lt_or_ge ((r-e)/2) 0
  .exact _c0 _E 1 V Q.2 E W
  .obtain S|S:=lt_or_ge k 1
   .obtain M|M:=M
    .obtain A|A|A:=A
     .obtain L|L:=L
      .obtain B|B:=B
       .exact _c24 _E 27 G C V S F Q.1 N A K.1 L B E H
       .exact _c24 _E 28 G C S F N A P K.1 L B E H
      .exact _c24 _E 25 G C b F N A P K.1 U L E H
     .exact _c14 _E 16 C M A
     .exact _c24 _E 29 G C S F M A P K.1 U E W H
    .obtain B|B:=B
     .obtain d|d:=lt_or_ge i 1
      .exact _c24 _E 30 G C V S d F Q.1 M N K.1 B O H
      .obtain l|l:=lt_or_ge e 1
       .exact _c24 _E 31 G C d l F M N K.1 B O W H
       .obtain m|m:=lt_or_ge k 0
        .exact _c23 _E 10 V l m b Q.1 P K.1 H
        .exact _c25 _E 0 G C V d m F Q.1 M N B O E
     .exact _c25 _E 1 G C S F M N P K.1 B O E H
   .obtain M|M:=M
    .obtain A|A|A:=A
     .obtain L|L:=L
      .obtain B|B:=B
       .exact _c25 _E 2 G C V S T F Q.1 N A L B E
       .exact _c25 _E 3 G C T F s N A K.1 L B E H
      .exact _c25 _E 4 G C S F N A P K.1 U L E H
     .exact _c14 _E 16 C M A
     .exact _c25 _E 5 G C T F M A P K.1 U E W H
    .obtain B|B:=B
     .exact _c25 _E 6 G C V S T F Q.1 M N B O E
     .exact _c25 _E 7 G C T F M N P K.1 B O E H
 .exact _c25 _E 8 G C b F f P K.2 U O E H q n
 .exact _c25 _E 9 G C b F f P K.1 U O E H n
private theorem Q75F183x3 (f:EdgeCore70 i v k r e w g a c x D h) (j:EdgeCase370 i v k r e w g a c x D h)
 (E:h=64) (l:0<=fund) (m:8*k-4*w-34-31*i<=fund):0<=Q75F183.value i v k r e g c x D+0*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2,a]
 obtain ⟨n,O,F,o,B,p,q,G,H,P,K,N,W⟩:=f
 obtain ⟨Q,s,S,T,t,A,u,y,z,Ua,L,C,b,d,U⟩:=j
 have hg:0<g:=by clear * - Q E;omega
 suffices ans:0<=(1320)*k+(8686)*r+(-9999)*e+(-5906)*g+(1321)*i+(-9999)*v+(3938)*D+(1)*e+(2954)*c+(661)*x by
  simp only[EdgeRate70.value,Q75F183,if_pos hg]
  exact _qLB fun _J=>_c24 _E 21 _J ans
 by_contra! hn
 have M:1+(1320)*k+(8686)*r+(-9999)*e+(-5906)*g+(1321)*i+(-9999)*v+(3938)*D+(1)*e+(2954)*c+(661)*x<=0:=by clear * - hn;omega
 obtain A|A|A|A:=A
 .exact _c25 _E 10 M E K N T A F C.1 b d B G H
 .exact _c25 _E 11 M E K Q A F C.1 b d B G H P
 .obtain V|V:=lt_or_ge ((r-e)/2) 89
  .exact _c14 _E 31 E V O W.2 Q A F C.1 B G H
  .obtain L|L|L|L:=L
   .exact _c25 _E 12 M E O K N T A F L C.1 B G H
   .exact _c25 _E 13 M V K W.1 F L C.1 b d B G H P
   .exact _c25 _E 14 M E O K N Q F L C.1 B G H P
   .obtain U|U:=U
    .obtain S|S:=S
     .exact _c25 _E 15 M E O K N S T A F C.1 B G H
     .exact _c25 _E 16 M E V K N W.1 S T L C.1 U B G H
    .exact _c25 _E 17 M V O K N W.1 Q A F C.1 U.1 B G P
 .exact _c25 _E 18 M E K N T A F C.1 b d B H P
theorem Q75F183good (height:h=64):Q75F183.Good72 0 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact Q75F183x0 base cur height pos floor
 .exact Q75F183x1 base cur height pos floor
 .exact Q75F183x2 base cur height pos floor
 .exact Q75F183x3 base cur height pos floor
def Q75F1057 : EdgeRate70 :=⟨712,4531,-5237,-3066,713,-9999,2045,712,1535,357⟩
private theorem Q75F1057x0 (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase070 i v k r e w g a c x D h)
 (H:h=8) (o:0<=fund) (p:8*k-4*w-34-31*i<=fund):0<=Q75F1057.value i v k r e g c x D+0*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2]
 obtain ⟨L,n,S,q,K,f,j,V,s,E,M,T,N⟩:=l
 obtain ⟨C,U,W,A,t,u,B,P,Q,G⟩:=m
 have hg:¬0<g:=by clear * - C H;omega
 suffices ans:0<=(712)*k+(4531)*r+(-5237)*e+(-3066)*g+(713)*i+(-9999)*v+(2045)*D+(712)*0+(1535)*c+(357)*x by
  simp only[EdgeRate70.value,Q75F1057,if_neg hg]
  exact _qLB fun _J=>_c25 _E 19 _J ans
 by_contra! hn
 have F:1+(712)*k+(4531)*r+(-5237)*e+(-3066)*g+(713)*i+(-9999)*v+(2045)*D+(712)*0+(1535)*c+(357)*x<=0:=by clear * - hn;omega
 obtain G|G|G:=G
 .obtain d|d:=lt_or_ge ((r-e)/2) 0
  .exact _c0 _E 1 d N.2 K f
  .obtain Q|Q|Q:=Q
   .obtain W|W:=W
    .exact _c25 _E 20 F H M C.2 W S Q G K j V E
    .exact _c25 _E 21 F H L M C.2 W S Q G K V E
   .obtain B|B|B|B:=B
    .obtain A|A:=A
     .exact _c25 _E 22 F H L M C.2 U A B Q G K E
     .exact _c25 _E 23 F H L M C.2 A.1 A.2 S Q G K E
    .obtain A|A:=A
     .exact _c25 _E 24 F H d L M N.1 C.2 U A B Q G E
     .exact _c0 _E 20 A.1 B
    .obtain A|A:=A
     .exact _c25 _E 25 F H M C.2 U A B S Q G K E
     .exact _c0 _E 22 A.2 B
    .obtain A|A:=A
     .exact _c25 _E 26 F H d L M N.1 C.2 U A B Q G E
     .exact _c25 _E 23 F H L M C.2 A.1 A.2 S Q G K E
   .obtain B|B|B|B:=B
    .obtain A|A:=A
     .exact _c25 _E 27 F L M C.2 A B Q.1 G K V E
     .obtain O|O:=lt_or_ge ((r-e)/2) 1
      .exact _c0 _E 4 O N.2 B K
      .exact _c25 _E 28 F O L M N.1 C.2 A.1 A.2 S Q.1 G E
    .obtain A|A:=A
     .exact _c25 _E 29 F d L M N.1 C.2 A B Q.1 G V E
     .exact _c0 _E 20 A.1 B
    .exact _c25 _E 30 F n M C.2 B S Q.2 G K V E
    .obtain A|A:=A
     .exact _c25 _E 31 F d L M N.1 C.2 A B Q.1 G V E
     .obtain O|O:=lt_or_ge ((r-e)/2) 1
      .exact _c0 _E 4 O N.2 A.1 K
      .exact _c26 _E 0 F O L M N.1 C.2 B S Q.1 G V E
 .obtain W|W:=W
  .exact _c26 _E 1 F H M T C.2 W S G K j V E
  .exact _c26 _E 2 F H L M T C.2 W S G K V E
 .obtain P|P|P|P:=P
  .obtain A|A:=A
   .exact _c26 _E 3 F H L M C.2 U A P G K f E
   .exact _c26 _E 4 F H L M C.2 A.1 A.2 S P G K E
  .exact _c0 _E 11 H P G
  .obtain b|b:=lt_or_ge ((r-e)/2) 0
   .exact _c0 _E 1 b N.2 K f
   .obtain B|B|B|B:=B
    .obtain A|A:=A
     .exact _c26 _E 5 F H L M T C.2 U A B P K E
     .obtain O|O:=lt_or_ge ((r-e)/2) 1
      .exact _c0 _E 4 O N.2 B K
      .exact _c26 _E 6 F H O L M T N.1 C.2 A.1 A.2 S P E
    .obtain A|A:=A
     .exact _c26 _E 7 F H b L M T N.1 C.2 U A B P E
     .exact _c0 _E 20 A.1 B
    .obtain A|A:=A
     .exact _c26 _E 8 F H M T C.2 U A B S P K E
     .exact _c0 _E 22 A.2 B
    .obtain A|A:=A
     .exact _c26 _E 9 F H b L M T N.1 C.2 U A B P E
     .obtain O|O:=lt_or_ge ((r-e)/2) 1
      .exact _c0 _E 4 O N.2 A.1 K
      .exact _c26 _E 6 F H O L M T N.1 C.2 A.1 A.2 S P E
  .obtain b|b:=lt_or_ge ((r-e)/2) 0
   .exact _c0 _E 1 b N.2 K f
   .obtain B|B|B|B:=B
    .obtain A|A:=A
     .exact _c26 _E 10 F H L T C.2 U A B P G K E
     .obtain O|O:=lt_or_ge ((r-e)/2) 1
      .exact _c0 _E 4 O N.2 B K
      .exact _c26 _E 11 F H O L T N.1 C.2 A.1 A.2 S P G E
    .obtain A|A:=A
     .exact _c26 _E 12 F H b L T N.1 C.2 U A B P G E
     .exact _c0 _E 20 A.1 B
    .obtain A|A:=A
     .exact _c26 _E 13 F H T C.2 U A B S P G K E
     .exact _c0 _E 22 A.2 B
    .obtain A|A:=A
     .exact _c26 _E 14 F H b L T N.1 C.2 U A B P G E
     .obtain O|O:=lt_or_ge ((r-e)/2) 1
      .exact _c0 _E 4 O N.2 A.1 K
      .exact _c26 _E 11 F H O L T N.1 C.2 A.1 A.2 S P G E
private theorem Q75F1057x1 (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=8) (Q:0<=fund) (S:8*k-4*w-34-31*i<=fund):0<=Q75F1057.value i v k r e g c x D+0*fund:=by
 obtain ⟨F,T,G,U,H,V,K,W,b,L,M,N,d⟩:=C
 obtain ⟨B,f,j,l,m,n,o,p,q,s,t,O,u,y,z,Ua⟩:=E
 have hg:0<g:=by clear * - B A;omega
 suffices ans:0<=(712)*k+(4531)*r+(-5237)*e+(-3066)*g+(713)*i+(-9999)*v+(2045)*D+(712)*e+(1535)*c+(357)*x by
  simp only[EdgeRate70.value,Q75F1057,if_pos hg]
  exact _qLB fun _J=>_c26 [r,e,g,k,v,i,x,c,D,0,0,fund] 15 _J ans
 by_contra! hn
 have P:1+(712)*k+(4531)*r+(-5237)*e+(-3066)*g+(713)*i+(-9999)*v+(2045)*D+(712)*e+(1535)*c+(357)*x<=0:=by clear * - hn;omega
 exact _c26 [r,e,g,k,v,i,x,c,D,0,h] 16 P A F M N B G O H K L
private theorem Q75F1057x2 (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase270 i v k r e w g a c x D h)
 (B:h=8) (o:0<=fund) (p:8*k-4*w-34-31*i<=fund):0<=Q75F1057.value i v k r e g c x D+0*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2,a]
 obtain ⟨b,q,M,s,L,V,t,E,n,d,F,u,N⟩:=l
 obtain ⟨f,W,O,S,A,y,z,Ua,Ub,Uc,Ud,G,P,C,K,Ue,Uf,Q⟩:=m
 have hg:0<g:=by clear * - f B;omega
 suffices ans:0<=(712)*k+(4531)*r+(-5237)*e+(-3066)*g+(713)*i+(-9999)*v+(2045)*D+(712)*e+(1535)*c+(357)*x by
  simp only[EdgeRate70.value,Q75F1057,if_pos hg]
  exact _qLB fun _J=>_c26 _E 15 _J ans
 by_contra! hn
 have H:1+(712)*k+(4531)*r+(-5237)*e+(-3066)*g+(713)*i+(-9999)*v+(2045)*D+(712)*e+(1535)*c+(357)*x<=0:=by clear * - hn;omega
 obtain Q|Q|Q|Q:=Q
 .obtain A|A|A:=A
  .obtain C|C:=C
   .obtain T|T:=lt_or_ge ((r-e)/2) 0
    .exact _c0 _E 1 T N.2 L V
    .obtain K|K:=K
     .exact _c26 _E 17 H B T F N.1 S A G.1 P C K V E
     .obtain j|j:=lt_or_ge ((r-e)/2) 1
      .exact _c0 _E 4 j N.2 K L
      .exact _c26 _E 18 H B j b F N.1 W S A M G.1 C E
   .exact _c26 _E 19 H B F W S A M G.1 P C L E
  .exact _c1 _E 1 B A Q
  .exact _c26 _E 20 H B b F A M G.1 P Q L V E
 .obtain U|U:=lt_or_ge ((r-e)/2) 0
  .exact _c0 _E 1 U N.2 L V
  .obtain K|K:=K
   .obtain O|O:=O
    .obtain A|A|A:=A
     .obtain C|C:=C
      .exact _c26 _E 17 H B U F N.1 S A G.1 P C K V E
      .exact _c26 _E 21 H B F S A M G.1 P C K L E
     .exact _c1 _E 3 B O A
     .exact _c26 _E 22 H B F O A M G.1 P K L V E
    .exact _c26 _E 23 H B U b F N.1 O S G.1 K Q V E
   .obtain T|T:=lt_or_ge ((r-e)/2) 1
    .exact _c0 _E 4 T N.2 K L
    .obtain O|O:=O
     .obtain A|A|A:=A
      .obtain C|C:=C
       .exact _c26 _E 18 H B T b F N.1 W S A M G.1 C E
       .exact _c26 _E 19 H B F W S A M G.1 P C L E
      .exact _c1 _E 3 B O A
      .exact _c26 _E 24 H B F W O A M G.1 P K L E
     .exact _c26 _E 25 H B T b F N.1 W O S M G.1 Q E
 .exact _c26 _E 26 H B F f W M G.2 P Q L E n d
 .obtain U|U:=lt_or_ge ((r-e)/2) 8
  .exact _c26 _E 27 H B U F N.2 f M G.1 P Q L E d
  .exact _c26 _E 28 H B U b F N.1 S M G.1 P L E d
private theorem Q75F1057x3 (n:EdgeCore70 i v k r e w g a c x D h) (o:EdgeCase370 i v k r e w g a c x D h)
 (B:h=8) (q:0<=fund) (s:8*k-4*w-34-31*i<=fund):0<=Q75F1057.value i v k r e g c x D+0*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2,a]
 obtain ⟨b,m,F,p,M,t,u,K,N,U,G,O,Q⟩:=n
 obtain ⟨W,d,L,P,y,C,z,Ua,Ub,Uc,A,E,f,Ud,S⟩:=o
 have hg:0<g:=by clear * - W B;omega
 suffices ans:0<=(712)*k+(4531)*r+(-5237)*e+(-3066)*g+(713)*i+(-9999)*v+(2045)*D+(712)*e+(1535)*c+(357)*x by
  simp only[EdgeRate70.value,Q75F1057,if_pos hg]
  exact _qLB fun _J=>_c26 _E 15 _J ans
 by_contra! hn
 have H:1+(712)*k+(4531)*r+(-5237)*e+(-3066)*g+(713)*i+(-9999)*v+(2045)*D+(712)*e+(1535)*c+(357)*x<=0:=by clear * - hn;omega
 obtain C|C|C|C:=C
 .exact _c26 _E 29 H B G O d P C F E.1 f M K N
 .exact _c26 _E 30 H B G W d C F E.1 f M K N U
 .obtain V|V:=lt_or_ge ((r-e)/2) 11
  .exact _c1 _E 19 B V m Q.2 W C F E.1 M K N
  .obtain T|T:=lt_or_ge i 1
   .obtain A|A|A|A:=A
    .exact _c26 _E 31 H B b G O P C F A E.1 M K N
    .exact _c27 _E 0 H V G Q.1 d F A E.1 f M K N U
    .exact _c27 _E 1 H B b G O W F A E.1 M K N U
    .obtain S|S:=S
     .obtain L|L:=L
      .exact _c27 _E 2 H B G O L P C F E.1 S M K N
      .exact _c27 _E 3 H B V T G O Q.1 L P A E.1 S K N
     .obtain j|j:=lt_or_ge ((r-e)/2) 12
      .exact _c27 _E 4 H B T j G O Q.2 W C E.1 S.1 M K U
      .obtain L|L:=L
       .exact _c27 _E 5 H B b G O L P C F E.1 S.1 M K
       .exact _c27 _E 6 H B j b G O Q.1 d L P F A E.2 S.2
   .obtain A|A|A|A:=A
    .exact _c27 _E 7 H B T G O P C F A E.1 M K N
    .exact _c27 _E 8 H B V T G Q.1 C F A E.1 M K N U
    .exact _c27 _E 9 H B T G O W F A E.1 M K N U
    .obtain l|l:=lt_or_ge k 20
     .exact _c27 _E 10 B V l m Q.1 F A p K
     .obtain L|L:=L
      .exact _c27 _E 11 H B T G O L P C F E.1 M K N
      .exact _c27 _E 12 H B V T l G O Q.1 L P C F E.1 N
 .exact _c27 _E 13 H B b G O P C F E.1 f M N U
theorem Q75F1057good (height:h=8):Q75F1057.Good72 0 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact Q75F1057x0 base cur height pos floor
 .exact Q75F1057x1 base cur height pos floor
 .exact Q75F1057x2 base cur height pos floor
 .exact Q75F1057x3 base cur height pos floor
def Q75F1095 : EdgeRate70 :=⟨700,4482,-5174,-3011,701,-9999,2008,1,1507,350⟩
private theorem Q75F1095x0 (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase070 i v k r e w g a c x D h)
 (H:h=8) (o:0<=fund) (p:8*k-4*w-34-31*i<=fund):0<=Q75F1095.value i v k r e g c x D+0*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2]
 obtain ⟨L,n,S,q,K,f,j,V,s,E,M,T,N⟩:=l
 obtain ⟨C,U,W,A,t,u,B,P,Q,G⟩:=m
 have hg:¬0<g:=by clear * - C H;omega
 suffices ans:0<=(700)*k+(4482)*r+(-5174)*e+(-3011)*g+(701)*i+(-9999)*v+(2008)*D+(1)*0+(1507)*c+(350)*x by
  simp only[EdgeRate70.value,Q75F1095,if_neg hg]
  exact _qLB fun _J=>_c27 _E 14 _J ans
 by_contra! hn
 have F:1+(700)*k+(4482)*r+(-5174)*e+(-3011)*g+(701)*i+(-9999)*v+(2008)*D+(1)*0+(1507)*c+(350)*x<=0:=by clear * - hn;omega
 obtain G|G|G:=G
 .obtain d|d:=lt_or_ge ((r-e)/2) 0
  .exact _c0 _E 1 d N.2 K f
  .obtain Q|Q|Q:=Q
   .obtain W|W:=W
    .exact _c27 _E 15 F H M C.2 W S Q G K j V E
    .exact _c27 _E 16 F H L M C.2 W S Q G K V E
   .obtain B|B|B|B:=B
    .obtain A|A:=A
     .exact _c27 _E 17 F H L M C.2 U A B Q G K E
     .exact _c27 _E 18 F H L M C.2 A.1 A.2 S Q G K E
    .obtain A|A:=A
     .exact _c27 _E 19 F H d L M N.1 C.2 U A B Q G E
     .exact _c0 _E 20 A.1 B
    .obtain A|A:=A
     .exact _c27 _E 20 F H M C.2 U A B S Q G K E
     .exact _c0 _E 22 A.2 B
    .obtain A|A:=A
     .exact _c27 _E 21 F H d L M N.1 C.2 U A B Q G E
     .exact _c27 _E 18 F H L M C.2 A.1 A.2 S Q G K E
   .obtain B|B|B|B:=B
    .obtain A|A:=A
     .exact _c27 _E 22 F L M C.2 A B Q.1 G K V E
     .obtain O|O:=lt_or_ge ((r-e)/2) 1
      .exact _c0 _E 4 O N.2 B K
      .exact _c27 _E 23 F O L M N.1 C.2 A.1 A.2 S Q.1 G E
    .obtain A|A:=A
     .exact _c27 _E 24 F d L M N.1 C.2 A B Q.1 G V E
     .exact _c0 _E 20 A.1 B
    .exact _c27 _E 25 F n M C.2 B S Q.2 G K V E
    .obtain A|A:=A
     .exact _c27 _E 26 F d L M N.1 C.2 A B Q.1 G V E
     .obtain O|O:=lt_or_ge ((r-e)/2) 1
      .exact _c0 _E 4 O N.2 A.1 K
      .exact _c27 _E 27 F O L M N.1 C.2 B S Q.1 G V E
 .obtain W|W:=W
  .exact _c27 _E 28 F H M T C.2 W S G K j V E
  .exact _c27 _E 29 F H L M T C.2 W S G K V E
 .obtain P|P|P|P:=P
  .obtain A|A:=A
   .exact _c27 _E 30 F H L M C.2 U A P G K f E
   .exact _c27 _E 31 F H L M C.2 A.1 A.2 S P G K E
  .exact _c0 _E 11 H P G
  .obtain b|b:=lt_or_ge ((r-e)/2) 0
   .exact _c0 _E 1 b N.2 K f
   .obtain B|B|B|B:=B
    .obtain A|A:=A
     .exact _c28 _E 0 F H L M T C.2 U A B P K E
     .obtain O|O:=lt_or_ge ((r-e)/2) 1
      .exact _c0 _E 4 O N.2 B K
      .exact _c28 _E 1 F H O L M T N.1 C.2 A.1 A.2 S P E
    .obtain A|A:=A
     .exact _c28 _E 2 F H b L M T N.1 C.2 U A B P E
     .exact _c0 _E 20 A.1 B
    .obtain A|A:=A
     .exact _c28 _E 3 F H M T C.2 U A B S P K E
     .exact _c0 _E 22 A.2 B
    .obtain A|A:=A
     .exact _c28 _E 4 F H b L M T N.1 C.2 U A B P E
     .obtain O|O:=lt_or_ge ((r-e)/2) 1
      .exact _c0 _E 4 O N.2 A.1 K
      .exact _c28 _E 1 F H O L M T N.1 C.2 A.1 A.2 S P E
  .obtain b|b:=lt_or_ge ((r-e)/2) 0
   .exact _c0 _E 1 b N.2 K f
   .obtain B|B|B|B:=B
    .obtain A|A:=A
     .exact _c28 _E 5 F H L T C.2 U A B P G K E
     .obtain O|O:=lt_or_ge ((r-e)/2) 1
      .exact _c0 _E 4 O N.2 B K
      .exact _c28 _E 6 F H O L T N.1 C.2 A.1 A.2 S P G E
    .obtain A|A:=A
     .exact _c28 _E 7 F H b L T N.1 C.2 U A B P G E
     .exact _c0 _E 20 A.1 B
    .obtain A|A:=A
     .exact _c28 _E 8 F H T C.2 U A B S P G K E
     .exact _c0 _E 22 A.2 B
    .obtain A|A:=A
     .exact _c28 _E 9 F H b L T N.1 C.2 U A B P G E
     .obtain O|O:=lt_or_ge ((r-e)/2) 1
      .exact _c0 _E 4 O N.2 A.1 K
      .exact _c28 _E 6 F H O L T N.1 C.2 A.1 A.2 S P G E
private theorem Q75F1095x1 (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=8) (Q:0<=fund) (S:8*k-4*w-34-31*i<=fund):0<=Q75F1095.value i v k r e g c x D+0*fund:=by
 obtain ⟨F,T,G,U,H,V,K,W,b,L,M,N,d⟩:=C
 obtain ⟨B,f,j,l,m,n,o,p,q,s,t,O,u,y,z,Ua⟩:=E
 have hg:0<g:=by clear * - B A;omega
 suffices ans:0<=(700)*k+(4482)*r+(-5174)*e+(-3011)*g+(701)*i+(-9999)*v+(2008)*D+(1)*e+(1507)*c+(350)*x by
  simp only[EdgeRate70.value,Q75F1095,if_pos hg]
  exact _qLB fun _J=>_c28 [r,e,g,k,v,i,x,c,D,0,0,fund] 10 _J ans
 by_contra! hn
 have P:1+(700)*k+(4482)*r+(-5174)*e+(-3011)*g+(701)*i+(-9999)*v+(2008)*D+(1)*e+(1507)*c+(350)*x<=0:=by clear * - hn;omega
 exact _c28 [r,e,g,k,v,i,x,c,D,0,h] 11 P A F M N B G O H K L
private theorem Q75F1095x2 (u:EdgeCore70 i v k r e w g a c x D h) (y:EdgeCase270 i v k r e w g a c x D h)
 (B:h=8) (Ua:0<=fund) (Ub:8*k-4*w-34-31*i<=fund):0<=Q75F1095.value i v k r e g c x D+0*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2,a]
 obtain ⟨d,p,O,Uc,G,j,Ud,K,z,t,E,Ue,L⟩:=u
 obtain ⟨q,m,P,M,A,Uf,Ug,Uh,Ui,Uj,Uk,N,U,H,C,Ul,o,Q⟩:=y
 have hg:0<g:=by clear * - q B;omega
 suffices ans:0<=(700)*k+(4482)*r+(-5174)*e+(-3011)*g+(701)*i+(-9999)*v+(2008)*D+(1)*e+(1507)*c+(350)*x by
  simp only[EdgeRate70.value,Q75F1095,if_pos hg]
  exact _qLB fun _J=>_c28 _E 10 _J ans
 by_contra! hn
 have F:1+(700)*k+(4482)*r+(-5174)*e+(-3011)*g+(701)*i+(-9999)*v+(2008)*D+(1)*e+(1507)*c+(350)*x<=0:=by clear * - hn;omega
 obtain Q|Q|Q|Q:=Q
 .obtain A|A|A:=A
  .obtain H|H:=H
   .obtain n|n:=lt_or_ge ((r-e)/2) 0
    .exact _c0 _E 1 n L.2 G j
    .obtain V|V:=lt_or_ge k 1
     .obtain C|C:=C
      .obtain S|S:=lt_or_ge i 1
       .exact _c28 _E 12 F B n V S E L.1 M A N.1 H C K
       .obtain W|W:=lt_or_ge e 1
        .exact _c28 _E 13 F B S W E M A N.1 H C j K
        .obtain l|l:=lt_or_ge k 0
         .exact _c23 _E 10 n W l p L.1 O N.1 K
         .exact _c28 _E 14 F B n S l E L.1 M A H C G
      .exact _c28 _E 15 F B V E M A O N.1 H C G K
     .obtain C|C:=C
      .exact _c28 _E 16 F B n V d E L.1 M A H C G
      .obtain S|S:=lt_or_ge ((r-e)/2) 1
       .exact _c0 _E 4 S L.2 C G
       .exact _c28 _E 17 F B S d E L.1 M A O N.1 H G K
   .exact _c28 _E 18 F B E m M A O N.1 U H G K
  .exact _c1 _E 1 B A Q
  .exact _c28 _E 19 F B d E A O N.1 U Q G j K
 .obtain T|T:=lt_or_ge ((r-e)/2) 0
  .exact _c0 _E 1 T L.2 G j
  .obtain b|b:=lt_or_ge k 1
   .obtain P|P:=P
    .obtain A|A|A:=A
     .obtain H|H:=H
      .obtain C|C:=C
       .obtain W|W:=lt_or_ge i 1
        .exact _c28 _E 12 F B T b W E L.1 M A N.1 H C K
        .obtain l|l:=lt_or_ge e 1
         .exact _c28 _E 13 F B W l E M A N.1 H C j K
         .obtain s|s:=lt_or_ge k 0
          .exact _c28 _E 20 s T l p L.1 O N.1 K
          .exact _c28 _E 21 F B s T W E L.1 M A H C G
       .exact _c28 _E 15 F B b E M A O N.1 H C G K
      .exact _c28 _E 22 F B b E M A O N.1 U H G K
     .exact _c1 _E 3 B P A
     .exact _c28 _E 23 F B T b E L.1 P A O N.1 U G K
    .obtain C|C:=C
     .obtain f|f:=lt_or_ge i 1
      .exact _c28 _E 24 F B T b f E L.1 P M N.1 C Q K
      .obtain S|S:=lt_or_ge e 1
       .exact _c28 _E 25 F B f S E P M N.1 C Q j K
       .obtain W|W:=lt_or_ge k 0
        .exact _c23 _E 10 T S W p L.1 O N.1 K
        .exact _c28 _E 26 F B T f W E L.1 P M C Q G
     .exact _c28 _E 27 F B b E P M O N.1 C Q G K
   .obtain C|C:=C
    .obtain P|P:=P
     .obtain A|A|A:=A
      .obtain H|H:=H
       .exact _c28 _E 16 F B T b d E L.1 M A H C G
       .exact _c28 _E 28 F B E M A O N.1 U H C G K
      .exact _c1 _E 3 B P A
      .exact _c28 _E 29 F B b E P A O U C G j
     .exact _c28 _E 30 F B T b d E L.1 P M C Q G
    .obtain V|V:=lt_or_ge ((r-e)/2) 1
     .exact _c0 _E 4 V L.2 C G
     .obtain f|f:=lt_or_ge v 1
      .obtain A|A|A:=A
       .exact _c28 _E 31 F B b V f E L.1 M A O U G
       .exact _c29 _E 0 F B V f d E L.1 M A N.1 Q G K
       .exact _c29 _E 1 F B b f E A O U C Q G
      .obtain S|S:=lt_or_ge k 3
       .exact _c23 _E 20 V f S L.1 m O N.1 K
       .obtain P|P:=P
        .obtain A|A|A:=A
         .obtain H|H:=H
          .exact _c29 _E 2 F B V S d E L.1 m M A H G
          .exact _c28 _E 18 F B E m M A O N.1 U H G K
         .exact _c1 _E 3 B P A
         .exact _c29 _E 3 F B V E L.1 m P A O N.1 U G K
        .exact _c29 _E 4 F B V S d E L.1 P M O Q G
 .exact _c29 _E 5 F B E q m O N.2 U Q G K z t
 .obtain T|T:=lt_or_ge ((r-e)/2) 8
  .exact _c29 _E 6 F B T E L.2 q O N.1 U Q G K t
  .obtain o|o:=o
   .exact _c29 _E 7 F B d E M O N.1 U o Q G K
   .exact _c29 _E 8 F B T d E L.1 M O N.1 o Q G K
private theorem Q75F1095x3 (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase370 i v k r e w g a c x D h)
 (B:h=8) (o:0<=fund) (p:8*k-4*w-34-31*i<=fund):0<=Q75F1095.value i v k r e g c x D+0*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2,a]
 obtain ⟨S,n,H,q,K,s,t,L,Q,U,E,M,T⟩:=l
 obtain ⟨V,f,A,P,u,C,y,z,Ua,Ub,N,F,b,Uc,O⟩:=m
 have hg:0<g:=by clear * - V B;omega
 suffices ans:0<=(700)*k+(4482)*r+(-5174)*e+(-3011)*g+(701)*i+(-9999)*v+(2008)*D+(1)*e+(1507)*c+(350)*x by
  simp only[EdgeRate70.value,Q75F1095,if_pos hg]
  exact _qLB fun _J=>_c28 _E 10 _J ans
 by_contra! hn
 have G:1+(700)*k+(4482)*r+(-5174)*e+(-3011)*g+(701)*i+(-9999)*v+(2008)*D+(1)*e+(1507)*c+(350)*x<=0:=by clear * - hn;omega
 obtain C|C|C|C:=C
 .exact _c29 _E 9 G B E M f P C H F.1 b K L Q
 .exact _c29 _E 10 G B E V f C H F.1 b K L Q U
 .obtain W|W:=lt_or_ge ((r-e)/2) 11
  .exact _c1 _E 19 B W n T.2 V C H F.1 K L Q
  .obtain N|N|N|N:=N
   .exact _c29 _E 11 G B S E M P C H N F.1 K L Q
   .exact _c29 _E 12 G W S E T.1 H N F.1 b K L Q U
   .exact _c29 _E 13 G B S E M V H N F.1 K L Q U
   .obtain O|O:=O
    .obtain A|A:=A
     .exact _c29 _E 14 G B E M A P C H F.1 O K L Q
     .exact _c29 _E 15 G B W S E M T.1 A P N O K L
    .obtain d|d:=lt_or_ge i 1
     .obtain j|j:=lt_or_ge ((r-e)/2) 12
      .exact _c29 _E 16 G B d j E M T.2 V C F.1 O.1 K L U
      .obtain A|A:=A
       .exact _c29 _E 17 G B S E M A P C H F.1 O.1 K L
       .exact _c29 _E 18 G B j S E M T.1 f A P H N F.2 O.2
     .obtain A|A:=A
      .exact _c29 _E 19 G B d E M A P C H F.1 O.1 K L
      .exact _c29 _E 20 G B W d E M T.1 A P H N F.2 O.2 L
 .exact _c29 _E 21 G B S E M P C H F.1 b K Q U
theorem Q75F1095good (height:h=8):Q75F1095.Good72 0 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact Q75F1095x0 base cur height pos floor
 .exact Q75F1095x1 base cur height pos floor
 .exact Q75F1095x2 base cur height pos floor
 .exact Q75F1095x3 base cur height pos floor
def Q75F878 : EdgeRate70 :=⟨1,81565,-81559,-49048,100002,-99013,32699,100001,24526,5512⟩
private theorem Q75F878x0 (m:EdgeCore70 i v k r e w g a c x D h) (n:EdgeCase070 i v k r e w g a c x D h)
 (G:h=128) (j:0<=fund) (P:8*k-4*w-34-31*i<=fund):0<=Q75F878.value i v k r e g c x D+1378*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2]
 obtain ⟨L,o,T,p,H,b,l,d,q,C,O,V,Q⟩:=m
 obtain ⟨B,W,U,A,s,t,K,M,S,E⟩:=n
 have hg:¬0<g:=by clear * - B G;omega
 suffices ans:0<=(1)*k+(81565)*r+(-81559)*e+(-49048)*g+(100002)*i+(-99013)*v+(32699)*D+(100001)*0+(24526)*c+(5512)*x+(1378)*fund by
  simp only[EdgeRate70.value,Q75F878,if_neg hg]
  exact _qLB fun _J=>_c29 _E 22 _J ans
 by_contra! hn
 have F:1+(1)*k+(81565)*r+(-81559)*e+(-49048)*g+(100002)*i+(-99013)*v+(32699)*D+(100001)*0+(24526)*c+(5512)*x+(1378)*fund≤0:=by clear * - hn;omega
 obtain E|E|E:=E
 .obtain U|U:=U
  .obtain N|N:=lt_or_ge ((r-e)/2) 0
   .exact _c0 _E 1 N Q.2 H b
   .obtain S|S|S:=S
    .exact _c29 _E 23 F G j O B.2 U T S E H l d C
    .exact _c29 _E 24 F P G L O B.2 W T S E H b C
    .obtain A|A:=A
     .exact _c29 _E 25 F N j L O Q.1 B.2 U A E b d C
     .obtain f|f:=lt_or_ge ((r-e)/2) 1
      .exact _c0 _E 4 f Q.2 A.1 H
      .exact _c29 _E 26 F f j L O Q.1 B.2 U T S.2 E d C
  .obtain N|N:=lt_or_ge ((r-e)/2) 0
   .exact _c0 _E 1 N Q.2 H b
   .obtain S|S|S:=S
    .exact _c29 _E 27 F P G L O B.2 U T S E H d C
    .exact _c29 _E 24 F P G L O B.2 W T S E H b C
    .obtain A|A:=A
     .exact _c29 _E 28 F N j L O Q.1 B.2 U A E b d C
     .obtain f|f:=lt_or_ge ((r-e)/2) 1
      .exact _c0 _E 4 f Q.2 A.1 H
      .exact _c29 _E 29 F f j L O Q.1 B.2 A.1 A.2 T S.1 E C
 .obtain U|U:=U
  .exact _c29 _E 30 F G j O V B.2 U T E H l d C
  .exact _c29 _E 31 F P G L O V B.2 U T E H d C
 .obtain M|M|M|M:=M
  .exact _c30 _E 0 F P G L O B.2 W T M E H b C
  .exact _c15 _E 17 G M E
  .obtain N|N:=lt_or_ge ((r-e)/2) 0
   .exact _c0 _E 1 N Q.2 H b
   .obtain A|A:=A
    .obtain K|K|K|K:=K
     .exact _c30 _E 1 F P G L O V B.2 W A K M H C
     .exact _c30 _E 2 F P G N L O V Q.1 B.2 W A K M C
     .exact _c30 _E 3 F P G O V B.2 W A K T M H C
     .exact _c30 _E 4 F P G N L O V Q.1 B.2 W A K M C
    .exact _c30 _E 5 F P G L O V B.2 A.1 A.2 T M H C
  .obtain N|N:=lt_or_ge ((r-e)/2) 0
   .exact _c0 _E 1 N Q.2 H b
   .obtain A|A:=A
    .obtain K|K|K|K:=K
     .exact _c30 _E 6 F P G L V B.2 W A K M E H C
     .exact _c30 _E 7 F P G N L V Q.1 B.2 W A K M E C
     .exact _c30 _E 8 F P G V B.2 W A K T M E H C
     .exact _c30 _E 9 F P G N L V Q.1 B.2 W A K M E C
    .exact _c30 _E 10 F P G L V B.2 A.1 A.2 T M E H C
private theorem Q75F878x1 (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=128) (T:0<=fund) (F:8*k-4*w-34-31*i<=fund):0<=Q75F878.value i v k r e g c x D+1378*fund:=by
 obtain ⟨G,U,H,V,W,b,K,L,d,M,N,O,f⟩:=C
 obtain ⟨B,P,j,l,m,n,o,p,q,s,t,Q,u,y,z,Ua⟩:=E
 have hg:0<g:=by clear * - B A;omega
 suffices ans:0<=(1)*k+(81565)*r+(-81559)*e+(-49048)*g+(100002)*i+(-99013)*v+(32699)*D+(100001)*e+(24526)*c+(5512)*x+(1378)*fund by
  simp only[EdgeRate70.value,Q75F878,if_pos hg]
  exact _qLB fun _J=>_c30 [r,e,g,k,v,i,x,c,D,0,0,fund] 11 _J ans
 by_contra! hn
 have S:1+(1)*k+(81565)*r+(-81559)*e+(-49048)*g+(100002)*i+(-99013)*v+(32699)*D+(100001)*e+(24526)*c+(5512)*x+(1378)*fund≤0:=by clear * - hn;omega
 exact _c30 [r,e,g,k,v,i,x,c,D,w,h,fund] 12 S F A G N O B P H Q K L M
private theorem Q75F878x2 (f:EdgeCore70 i v k r e w g a c x D h) (j:EdgeCase270 i v k r e w g a c x D h)
 (B:h=128) (P:0<=fund) (T:8*k-4*w-34-31*i<=fund):0<=Q75F878.value i v k r e g c x D+1378*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,0,a]
 obtain ⟨N,m,Q,n,b,U,o,E,l,d,F,p,q⟩:=f
 obtain ⟨W,G,H,S,A,s,t,u,y,z,Ua,K,O,V,C,Ub,Uc,M⟩:=j
 have hg:0<g:=by clear * - W B;omega
 suffices ans:0<=(1)*k+(81565)*r+(-81559)*e+(-49048)*g+(100002)*i+(-99013)*v+(32699)*D+(100001)*e+(24526)*c+(5512)*x+(1378)*fund by
  simp only[EdgeRate70.value,Q75F878,if_pos hg]
  exact _qLB fun _J=>_c30 _E 11 _J ans
 by_contra! hn
 have L:1+(1)*k+(81565)*r+(-81559)*e+(-49048)*g+(100002)*i+(-99013)*v+(32699)*D+(100001)*e+(24526)*c+(5512)*x+(1378)*fund≤0:=by clear * - hn;omega
 obtain M|M|M|M:=M
 .obtain A|A|A:=A
  .obtain V|V:=V
   .obtain C|C:=C
    .exact _c30 _E 13 L B P N F G S A K.1 O C U E
    .exact _c30 _E 14 L B P N F G S A Q K.1 V C E
   .exact _c30 _E 15 L T B F G S A Q K.1 O V b E
  .exact _c15 _E 26 B A M
  .exact _c30 _E 16 L T B N F G A Q K.1 O M U E
 .obtain C|C:=C
  .obtain H|H:=H
   .obtain A|A|A:=A
    .exact _c30 _E 13 L B P N F G S A K.1 O C U E
    .exact _c15 _E 28 B H A
    .exact _c30 _E 17 L T B N F G H A K.1 O C U E
   .exact _c30 _E 18 L B P N F G H S K.1 C M U E
  .obtain H|H:=H
   .obtain A|A|A:=A
    .exact _c30 _E 19 L B P N F G S A Q K.1 O C E
    .exact _c15 _E 28 B H A
    .exact _c30 _E 20 L T B N F G H A Q K.1 O C E
   .exact _c30 _E 21 L B P N F G H S K.1 C M b E
 .exact _c30 _E 22 L T B P F W G Q K.2 O M E l d
 .exact _c30 _E 23 L T B N F W G Q K.1 O M E d
private theorem Q75F878x3 (q:EdgeCore70 i v k r e w g a c x D h) (s:EdgeCase370 i v k r e w g a c x D h)
 (A:h=128) (L:0<=fund) (W:8*k-4*w-34-31*i<=fund):0<=Q75F878.value i v k r e g c x D+1378*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2,a]
 obtain ⟨U,m,n,t,o,u,y,C,G,b,H,M,N⟩:=q
 obtain ⟨Q,S,O,T,z,E,Ua,Ub,Uc,Ud,B,F,j,l,f⟩:=s
 have hg:0<g:=by clear * - Q A;omega
 suffices ans:0<=(1)*k+(81565)*r+(-81559)*e+(-49048)*g+(100002)*i+(-99013)*v+(32699)*D+(100001)*e+(24526)*c+(5512)*x+(1378)*fund by
  simp only[EdgeRate70.value,Q75F878,if_pos hg]
  exact _qLB fun _J=>_c30 _E 11 _J ans
 by_contra! hn
 have K:1+(1)*k+(81565)*r+(-81559)*e+(-49048)*g+(100002)*i+(-99013)*v+(32699)*D+(100001)*e+(24526)*c+(5512)*x+(1378)*fund≤0:=by clear * - hn;omega
 obtain E|E|E|E:=E
 .exact _c30 _E 24 K A L U H M S T E F.1 j l C G
 .exact _c30 _E 25 K A L U H Q S E F.1 j l C G b
 .obtain V|V:=lt_or_ge ((r-e)/2) 180
  .obtain d|d:=lt_or_ge e 1
   .obtain P|P:=lt_or_ge i 1
    .exact _c16 _E 6 A V d P m N.2 Q E F.1 C G
    .obtain B|B|B|B:=B
     .exact _c30 _E 26 K W A V d L H M N.2 T E B F.1 C G
     .exact _c30 _E 27 K A P L H Q S B F.1 j l C G b
     .exact _c30 _E 28 K W A P L H M Q S B F.1 C G b
     .obtain p|p:=lt_or_ge ((r-e)/2) 179
      .exact _c16 _E 10 A d p m N.2 Q E n F.1 C G
      .obtain O|O:=O
       .exact _c30 _E 29 K W A V d L H M N.2 O T E F.1 C G
       .exact _c30 _E 30 K A P p L H M N.1 S O T B t C
   .obtain P|P:=lt_or_ge ((r-e)/2) 179
    .exact _c16 _E 12 A P m N.2 Q E n F.1 o C G
    .obtain B|B|B|B:=B
     .exact _c30 _E 31 K W A V L H M N.2 T E B F.1 o C G
     .exact _c31 _E 0 K d P L U H N.1 S B F.1 j C G b
     .exact _c31 _E 1 K W A L U H M Q S B F.1 C G b
     .obtain f|f:=f
      .obtain O|O:=O
       .exact _c31 _E 2 K W A V L H M N.2 O T E F.1 f C G
       .exact _c31 _E 3 K A d P L U H M N.1 O T B f C
      .exact _c31 _E 4 K A V L U H M N.2 Q E F.1 f.1 o C b
  .exact _c31 _E 5 K A V L U H M N.1 S T E n F.1 C G
 .exact _c31 _E 6 K W A U H M S T E F.1 j l G b
theorem Q75F878good (height:h=128):Q75F878.Good72 1378 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact Q75F878x0 base cur height pos floor
 .exact Q75F878x1 base cur height pos floor
 .exact Q75F878x2 base cur height pos floor
 .exact Q75F878x3 base cur height pos floor
def Q75F954 : EdgeRate70 :=⟨1,500005,-499999,-300501,456491,-608794,200335,1000001,150252,33576⟩
private theorem Q75F954x0 (m:EdgeCore70 i v k r e w g a c x D h) (n:EdgeCase070 i v k r e w g a c x D h)
 (G:h=256) (j:0<=fund) (P:8*k-4*w-34-31*i<=fund):0<=Q75F954.value i v k r e g c x D+8394*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2]
 obtain ⟨L,o,T,p,H,b,l,d,q,C,O,V,Q⟩:=m
 obtain ⟨B,W,U,A,s,t,K,M,S,E⟩:=n
 have hg:¬0<g:=by clear * - B G;omega
 suffices ans:0<=(1)*k+(500005)*r+(-499999)*e+(-300501)*g+(456491)*i+(-608794)*v+(200335)*D+(1000001)*0+(150252)*c+(33576)*x+(8394)*fund by
  simp only[EdgeRate70.value,Q75F954,if_neg hg]
  exact _qLB fun _J=>_c31 _E 7 _J ans
 by_contra! hn
 have F:1+(1)*k+(500005)*r+(-499999)*e+(-300501)*g+(456491)*i+(-608794)*v+(200335)*D+(1000001)*0+(150252)*c+(33576)*x+(8394)*fund≤0:=by clear * - hn;omega
 obtain E|E|E:=E
 .obtain U|U:=U
  .obtain N|N:=lt_or_ge ((r-e)/2) 0
   .exact _c0 _E 1 N Q.2 H b
   .obtain S|S|S:=S
    .exact _c31 _E 8 F G j O B.2 U T S E H l d C
    .exact _c31 _E 9 F P G L O B.2 W T S E H b C
    .obtain A|A:=A
     .exact _c31 _E 10 F N j L O Q.1 B.2 U A E b d C
     .obtain f|f:=lt_or_ge ((r-e)/2) 1
      .exact _c0 _E 4 f Q.2 A.1 H
      .exact _c31 _E 11 F f j L O Q.1 B.2 U T S.2 E d C
  .obtain N|N:=lt_or_ge ((r-e)/2) 0
   .exact _c0 _E 1 N Q.2 H b
   .obtain S|S|S:=S
    .exact _c31 _E 12 F P G L O B.2 U T S E H d C
    .exact _c31 _E 9 F P G L O B.2 W T S E H b C
    .obtain A|A:=A
     .exact _c31 _E 13 F N j L O Q.1 B.2 U A E b d C
     .obtain f|f:=lt_or_ge ((r-e)/2) 1
      .exact _c0 _E 4 f Q.2 A.1 H
      .exact _c31 _E 14 F f j L O Q.1 B.2 A.1 A.2 T S.1 E C
 .obtain U|U:=U
  .exact _c31 _E 15 F G j O V B.2 U T E H l d C
  .exact _c31 _E 16 F P G L O V B.2 U T E H d C
 .obtain M|M|M|M:=M
  .exact _c31 _E 17 F P G L O B.2 W T M E H b C
  .exact _c18 _E 11 G M E
  .obtain N|N:=lt_or_ge ((r-e)/2) 0
   .exact _c0 _E 1 N Q.2 H b
   .obtain A|A:=A
    .obtain K|K|K|K:=K
     .exact _c31 _E 18 F P G L O V B.2 W A K M H C
     .exact _c31 _E 19 F P G N L O V Q.1 B.2 W A K M C
     .exact _c31 _E 20 F P G O V B.2 W A K T M H C
     .exact _c31 _E 21 F P G N L O V Q.1 B.2 W A K M C
    .exact _c31 _E 22 F P G L O V B.2 A.1 A.2 T M H C
  .obtain N|N:=lt_or_ge ((r-e)/2) 0
   .exact _c0 _E 1 N Q.2 H b
   .obtain A|A:=A
    .obtain K|K|K|K:=K
     .exact _c31 _E 23 F P G L V B.2 W A K M E H C
     .exact _c31 _E 24 F P G N L V Q.1 B.2 W A K M E C
     .exact _c31 _E 25 F P G V B.2 W A K T M E H C
     .exact _c31 _E 26 F P G N L V Q.1 B.2 W A K M E C
    .exact _c31 _E 27 F P G L V B.2 A.1 A.2 T M E H C
private theorem Q75F954x1 (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=256) (F:0<=fund) (G:8*k-4*w-34-31*i<=fund):0<=Q75F954.value i v k r e g c x D+8394*fund:=by
 obtain ⟨H,T,U,V,W,b,K,L,d,M,N,O,f⟩:=C
 obtain ⟨B,P,j,l,m,n,o,p,q,s,t,Q,u,y,z,Ua⟩:=E
 have hg:0<g:=by clear * - B A;omega
 suffices ans:0<=(1)*k+(500005)*r+(-499999)*e+(-300501)*g+(456491)*i+(-608794)*v+(200335)*D+(1000001)*e+(150252)*c+(33576)*x+(8394)*fund by
  simp only[EdgeRate70.value,Q75F954,if_pos hg]
  exact _qLB fun _J=>_c31 [r,e,g,k,v,i,x,c,D,0,0,fund] 28 _J ans
 by_contra! hn
 have S:1+(1)*k+(500005)*r+(-499999)*e+(-300501)*g+(456491)*i+(-608794)*v+(200335)*D+(1000001)*e+(150252)*c+(33576)*x+(8394)*fund≤0:=by clear * - hn;omega
 exact _c31 [r,e,g,k,v,i,x,c,D,w,h,fund] 29 S G A F H N O B P Q K L M
private theorem Q75F954x2 (d:EdgeCore70 i v k r e w g a c x D h) (f:EdgeCase270 i v k r e w g a c x D h)
 (C:h=256) (F:0<=fund) (U:8*k-4*w-34-31*i<=fund):0<=Q75F954.value i v k r e g c x D+8394*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,0,a]
 obtain ⟨O,m,T,j,W,S,n,G,l,b,H,o,p⟩:=d
 obtain ⟨V,K,P,Q,A,q,s,t,u,y,z,L,N,Ua,B,Ub,Uc,E⟩:=f
 have hg:0<g:=by clear * - V C;omega
 suffices ans:0<=(1)*k+(500005)*r+(-499999)*e+(-300501)*g+(456491)*i+(-608794)*v+(200335)*D+(1000001)*e+(150252)*c+(33576)*x+(8394)*fund by
  simp only[EdgeRate70.value,Q75F954,if_pos hg]
  exact _qLB fun _J=>_c31 _E 28 _J ans
 by_contra! hn
 have M:1+(1)*k+(500005)*r+(-499999)*e+(-300501)*g+(456491)*i+(-608794)*v+(200335)*D+(1000001)*e+(150252)*c+(33576)*x+(8394)*fund≤0:=by clear * - hn;omega
 obtain E|E|E|E:=E
 .obtain A|A|A:=A
  .obtain B|B:=B
   .exact _c31 _E 30 M C F O H K Q A L.1 N B S G
   .exact _c31 _E 31 M C F O H K Q A L.1 N B W G
  .exact _c18 _E 26 C A E
  .exact _c32 _E 0 M U C F H K A T L.1 N E S G
 .obtain P|P:=P
  .obtain A|A|A:=A
   .obtain B|B:=B
    .exact _c31 _E 30 M C F O H K Q A L.1 N B S G
    .exact _c32 _E 1 M C F O H K Q A T L.1 N B G
   .exact _c18 _E 28 C P A
   .exact _c32 _E 2 M U C F H K P A T L.1 N S G
  .obtain B|B:=B
   .exact _c32 _E 3 M C F O H K P Q L.1 B E S G
   .exact _c32 _E 4 M C F O H K P Q L.1 B E W G
 .exact _c32 _E 5 M C F O H V K L.2 N j E G l b
 .exact _c32 _E 6 M U C F H V K T L.1 N E G b
private theorem Q75F954x3 (o:EdgeCore70 i v k r e w g a c x D h) (p:EdgeCase370 i v k r e w g a c x D h)
 (B:h=256) (K:0<=fund) (q:8*k-4*w-34-31*i<=fund):0<=Q75F954.value i v k r e g c x D+8394*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2,a]
 obtain ⟨O,m,f,S,s,t,u,C,L,V,F,M,Q⟩:=o
 obtain ⟨W,N,P,T,y,E,z,Ua,Ub,Uc,A,G,n,j,d⟩:=p
 have hg:0<g:=by clear * - W B;omega
 suffices ans:0<=(1)*k+(500005)*r+(-499999)*e+(-300501)*g+(456491)*i+(-608794)*v+(200335)*D+(1000001)*e+(150252)*c+(33576)*x+(8394)*fund by
  simp only[EdgeRate70.value,Q75F954,if_pos hg]
  exact _qLB fun _J=>_c31 _E 28 _J ans
 by_contra! hn
 have H:1+(1)*k+(500005)*r+(-499999)*e+(-300501)*g+(456491)*i+(-608794)*v+(200335)*D+(1000001)*e+(150252)*c+(33576)*x+(8394)*fund≤0:=by clear * - hn;omega
 obtain E|E|E|E:=E
 .exact _c32 _E 7 H B K O F M N T E G.1 j S C L
 .exact _c32 _E 8 H B K O F W N E G.1 j S C L V
 .obtain b|b:=lt_or_ge ((r-e)/2) 359
  .obtain U|U:=lt_or_ge e 1
   .exact _c32 _E 9 B b U m Q.2 W E f G.1 C L
   .obtain l|l:=lt_or_ge ((r-e)/2) 358
    .exact _c32 _E 10 B l m Q.2 W E f G.1 s C L
    .obtain A|A|A|A:=A
     .exact _c32 _E 11 H B b U K F M Q.2 N T E A G.1 C L
     .exact _c32 _E 12 H U l K O F Q.1 N A G.1 n C L V
     .exact _c32 _E 13 H B U K O F M W N A G.1 C L V
     .obtain d|d:=d
      .obtain P|P:=P
       .exact _c32 _E 14 H B b U K F M Q.2 N P T E G.1 C L
       .exact _c32 _E 15 H B U l K O F M Q.1 P T A d C
      .exact _c32 _E 16 H B b U K F M Q.2 W E f G.1 d.1 C V
  .obtain A|A|A|A:=A
   .exact _c32 _E 17 H B K O F M N T E A G.1 S C L
   .exact _c32 _E 18 H b K O F Q.1 N A G.1 j S C L V
   .exact _c32 _E 19 H B K O F M W N A G.1 S C L V
   .obtain P|P:=P
    .exact _c32 _E 20 H B K O F M N P T E G.1 S C L
    .exact _c32 _E 21 H B b K O F M Q.1 N P T A S C
 .exact _c32 _E 22 H q B F M T E f G.1 n j S L V
theorem Q75F954good (height:h=256):Q75F954.Good72 8394 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact Q75F954x0 base cur height pos floor
 .exact Q75F954x1 base cur height pos floor
 .exact Q75F954x2 base cur height pos floor
 .exact Q75F954x3 base cur height pos floor
def Q75F3481 : EdgeRate70 :=⟨1,8218,-8212,-4949,7502,-9999,3300,10001,2476,563⟩
private theorem Q75F3481x0 (m:EdgeCore70 i v k r e w g a c x D h) (n:EdgeCase070 i v k r e w g a c x D h)
 (H:h=64) (j:0<=fund) (S:8*k-4*w-34-31*i<=fund):0<=Q75F3481.value i v k r e g c x D+141*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2]
 obtain ⟨L,o,T,p,E,b,l,d,q,F,O,U,P⟩:=m
 obtain ⟨C,V,Q,A,s,t,W,M,N,B⟩:=n
 have hg:¬0<g:=by clear * - C H;omega
 suffices ans:0<=(1)*k+(8218)*r+(-8212)*e+(-4949)*g+(7502)*i+(-9999)*v+(3300)*D+(10001)*0+(2476)*c+(563)*x+(141)*fund by
  simp only[EdgeRate70.value,Q75F3481,if_neg hg]
  exact _qLB fun _J=>_c36 _E 15 _J ans
 by_contra! hn
 have G:1+(1)*k+(8218)*r+(-8212)*e+(-4949)*g+(7502)*i+(-9999)*v+(3300)*D+(10001)*0+(2476)*c+(563)*x+(141)*fund≤0:=by clear * - hn;omega
 obtain B|B|B:=B
 .obtain Q|Q:=Q
  .obtain K|K:=lt_or_ge ((r-e)/2) 0
   .exact _c0 _E 1 K P.2 E b
   .obtain N|N|N:=N
    .exact _c36 _E 16 G H j O C.2 Q T N B E l d F
    .exact _c36 _E 17 G S H L O C.2 V T N B E b F
    .obtain A|A:=A
     .exact _c36 _E 18 G K j L O P.1 C.2 V Q A B d F
     .obtain f|f:=lt_or_ge ((r-e)/2) 1
      .exact _c0 _E 4 f P.2 A.1 E
      .exact _c36 _E 19 G f j L O P.1 C.2 Q T N.2 B d F
  .obtain K|K:=lt_or_ge ((r-e)/2) 0
   .exact _c0 _E 1 K P.2 E b
   .obtain N|N|N:=N
    .exact _c36 _E 20 G S H L O C.2 Q T N B E d F
    .exact _c36 _E 17 G S H L O C.2 V T N B E b F
    .obtain A|A:=A
     .exact _c36 _E 21 G K j L O P.1 C.2 Q A B b d F
     .obtain f|f:=lt_or_ge ((r-e)/2) 1
      .exact _c0 _E 4 f P.2 A.1 E
      .exact _c36 _E 22 G f j L O P.1 C.2 A.1 A.2 T N.1 B F
 .obtain Q|Q:=Q
  .exact _c36 _E 23 G H j O U C.2 Q T B E l d F
  .exact _c36 _E 24 G S H L O U C.2 Q T B E d F
 .obtain M|M|M|M:=M
  .exact _c36 _E 25 G S H L O C.2 V T M B E b F
  .exact _c14 _E 1 H M B
  .obtain K|K:=lt_or_ge ((r-e)/2) 0
   .exact _c0 _E 1 K P.2 E b
   .obtain A|A:=A
    .exact _c36 _E 26 G S H K L O U P.1 C.2 V A M E F
    .exact _c36 _E 27 G S H L O U C.2 A.1 A.2 T M E F
  .obtain K|K:=lt_or_ge ((r-e)/2) 0
   .exact _c0 _E 1 K P.2 E b
   .obtain A|A:=A
    .obtain W|W|W|W:=W
     .exact _c36 _E 28 G S H L U C.2 V A W M B E F
     .exact _c36 _E 29 G S H K L U P.1 C.2 V A W M B F
     .exact _c36 _E 30 G S H U C.2 V A W T M B E F
     .exact _c36 _E 31 G S H K L U P.1 C.2 V A W M B F
    .exact _c37 _E 0 G S H L U C.2 A.1 A.2 T M B E F
private theorem Q75F3481x1 (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=64) (T:0<=fund) (F:8*k-4*w-34-31*i<=fund):0<=Q75F3481.value i v k r e g c x D+141*fund:=by
 obtain ⟨G,U,H,V,W,b,K,L,d,M,N,O,f⟩:=C
 obtain ⟨B,P,j,l,m,n,o,p,q,s,t,Q,u,y,z,Ua⟩:=E
 have hg:0<g:=by clear * - B A;omega
 suffices ans:0<=(1)*k+(8218)*r+(-8212)*e+(-4949)*g+(7502)*i+(-9999)*v+(3300)*D+(10001)*e+(2476)*c+(563)*x+(141)*fund by
  simp only[EdgeRate70.value,Q75F3481,if_pos hg]
  exact _qLB fun _J=>_c37 [r,e,g,k,v,i,x,c,D,0,0,fund] 1 _J ans
 by_contra! hn
 have S:1+(1)*k+(8218)*r+(-8212)*e+(-4949)*g+(7502)*i+(-9999)*v+(3300)*D+(10001)*e+(2476)*c+(563)*x+(141)*fund≤0:=by clear * - hn;omega
 exact _c37 [r,e,g,k,v,i,x,c,D,w,h,fund] 2 S F A G N O B P H Q K L M
private theorem Q75F3481x2 (d:EdgeCore70 i v k r e w g a c x D h) (f:EdgeCase270 i v k r e w g a c x D h)
 (B:h=64) (N:0<=fund) (T:8*k-4*w-34-31*i<=fund):0<=Q75F3481.value i v k r e g c x D+141*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,0,a]
 obtain ⟨P,m,Q,n,j,U,o,E,l,b,F,p,q⟩:=d
 obtain ⟨W,G,H,S,A,s,t,u,y,z,Ua,K,O,V,C,Ub,Uc,M⟩:=f
 have hg:0<g:=by clear * - W B;omega
 suffices ans:0<=(1)*k+(8218)*r+(-8212)*e+(-4949)*g+(7502)*i+(-9999)*v+(3300)*D+(10001)*e+(2476)*c+(563)*x+(141)*fund by
  simp only[EdgeRate70.value,Q75F3481,if_pos hg]
  exact _qLB fun _J=>_c37 _E 1 _J ans
 by_contra! hn
 have L:1+(1)*k+(8218)*r+(-8212)*e+(-4949)*g+(7502)*i+(-9999)*v+(3300)*D+(10001)*e+(2476)*c+(563)*x+(141)*fund≤0:=by clear * - hn;omega
 obtain M|M|M|M:=M
 .obtain A|A|A:=A
  .obtain V|V:=V
   .obtain C|C:=C
    .exact _c37 _E 3 L B N P F G S A K.1 O C U E
    .exact _c37 _E 4 L B N P F G S A Q K.1 V C E
   .exact _c37 _E 5 L T B N F G S A Q K.1 O V E
  .exact _c14 _E 14 B A M
  .exact _c37 _E 6 L T B P F G A Q K.1 O M U E
 .obtain C|C:=C
  .obtain H|H:=H
   .obtain A|A|A:=A
    .exact _c37 _E 3 L B N P F G S A K.1 O C U E
    .exact _c14 _E 16 B H A
    .exact _c37 _E 7 L T B N F G H A K.1 O C U E
   .exact _c37 _E 8 L B N P F G H S K.1 C M U E
  .obtain H|H:=H
   .obtain A|A|A:=A
    .exact _c37 _E 9 L B N P F G S A Q K.1 O C E
    .exact _c14 _E 16 B H A
    .exact _c37 _E 10 L T B P F G H A Q K.1 O C E
   .exact _c37 _E 11 L B N P F G H S K.1 C M j E
 .exact _c37 _E 12 L T B N F W G Q K.2 O M E l b
 .exact _c37 _E 13 L T B N F W G Q K.1 O M E b
private theorem Q75F3481x3 (q:EdgeCore70 i v k r e w g a c x D h) (s:EdgeCase370 i v k r e w g a c x D h)
 (B:h=64) (K:0<=fund) (V:8*k-4*w-34-31*i<=fund):0<=Q75F3481.value i v k r e g c x D+141*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2,a]
 obtain ⟨l,m,O,p,n,t,u,F,C,W,G,M,P⟩:=q
 obtain ⟨N,S,T,Q,y,A,z,Ua,Ub,Uc,L,E,b,d,Ud⟩:=s
 have hg:0<g:=by clear * - N B;omega
 suffices ans:0<=(1)*k+(8218)*r+(-8212)*e+(-4949)*g+(7502)*i+(-9999)*v+(3300)*D+(10001)*e+(2476)*c+(563)*x+(141)*fund by
  simp only[EdgeRate70.value,Q75F3481,if_pos hg]
  exact _qLB fun _J=>_c37 _E 1 _J ans
 by_contra! hn
 have H:1+(1)*k+(8218)*r+(-8212)*e+(-4949)*g+(7502)*i+(-9999)*v+(3300)*D+(10001)*e+(2476)*c+(563)*x+(141)*fund≤0:=by clear * - hn;omega
 obtain A|A|A|A:=A
 .exact _c37 _E 14 H B K l G M S Q A E.1 b d F C
 .exact _c37 _E 15 H B K l G N S A E.1 b d F C W
 .obtain U|U:=lt_or_ge ((r-e)/2) 90
  .obtain f|f:=lt_or_ge i 1
   .exact _c14 _E 26 B U f m P.2 N A E.1 n F C
   .obtain j|j:=lt_or_ge e 1
    .exact _c14 _E 27 B U j m P.2 N A O E.1 F C
    .obtain L|L|L|L:=L
     .exact _c37 _E 16 H V B U K G M P.2 Q A L E.1 n F C
     .exact _c37 _E 17 H B f j K G N L E.1 b d F C W
     .exact _c37 _E 18 H V B K G M N S O L E.1 F C W
     .obtain o|o:=lt_or_ge ((r-e)/2) 89
      .exact _c14 _E 31 B o m P.2 N A O E.1 n F C
      .exact _c37 _E 19 H B f j o K G M P.1 Q A O E.1 F C
  .obtain T|T:=T
   .exact _c37 _E 20 H V B K G M S T Q A O E.1 F C
   .exact _c37 _E 21 H B U K l G M P.1 S T Q E.1 p F C
 .exact _c37 _E 22 H V B G M Q A O E.1 b d p C W
theorem Q75F3481good (height:h=64):Q75F3481.Good72 141 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact Q75F3481x0 base cur height pos floor
 .exact Q75F3481x1 base cur height pos floor
 .exact Q75F3481x2 base cur height pos floor
 .exact Q75F3481x3 base cur height pos floor
def Q75F5951 : EdgeRate70 :=⟨292,49860,-50144,-30877,45770,-61055,20585,100001,15440,3751⟩
private theorem Q75F5951x0 (n:EdgeCore70 i v k r e w g a c x D h) (o:EdgeCase070 i v k r e w g a c x D h)
 (L:h=16) (d:0<=fund) (O:8*k-4*w-34-31*i<=fund):0<=Q75F5951.value i v k r e g c x D+901*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2]
 obtain ⟨M,p,T,q,K,f,m,W,s,E,N,Q,P⟩:=n
 obtain ⟨C,U,j,A,t,u,B,H,S,F⟩:=o
 have hg:¬0<g:=by clear * - C L;omega
 suffices ans:0<=(292)*k+(49860)*r+(-50144)*e+(-30877)*g+(45770)*i+(-61055)*v+(20585)*D+(100001)*0+(15440)*c+(3751)*x+(901)*fund by
  simp only[EdgeRate70.value,Q75F5951,if_neg hg]
  exact _qLB fun _J=>_c37 _E 23 _J ans
 by_contra! hn
 have G:1+(292)*k+(49860)*r+(-50144)*e+(-30877)*g+(45770)*i+(-61055)*v+(20585)*D+(100001)*0+(15440)*c+(3751)*x+(901)*fund≤0:=by clear * - hn;omega
 obtain j|j:=j
 .obtain F|F|F:=F
  .obtain b|b:=lt_or_ge ((r-e)/2) 0
   .exact _c0 _E 1 b P.2 K f
   .obtain S|S|S:=S
    .exact _c37 _E 24 G L d N C.2 j T S F K m W E
    .exact _c37 _E 25 G O L b M N P.1 C.2 U T S F K E
    .obtain A|A:=A
     .obtain B|B|B|B:=B
      .exact _c37 _E 26 G d M N C.2 A B S.1 F K W E
      .exact _c37 _E 27 G b d M N P.1 C.2 A B S.1 F W E
      .exact _c37 _E 28 G b d N P.1 C.2 B T S.2 F K W E
      .exact _c37 _E 29 G b d M N P.1 C.2 A B S.1 F W E
     .obtain l|l:=lt_or_ge ((r-e)/2) 1
      .exact _c0 _E 4 l P.2 A.1 K
      .exact _c37 _E 30 G l d M N P.1 C.2 A.1 A.2 T S.1 F E
  .exact _c37 _E 31 G L d N Q C.2 j T F K m W E
  .obtain H|H|H|H:=H
   .obtain A|A:=A
    .exact _c38 _E 0 G O L M N C.2 U A H F K f E
    .exact _c38 _E 1 G O L M N C.2 A.1 A.2 T H F K E
   .exact _c3 _E 27 L H F
   .obtain V|V:=lt_or_ge ((r-e)/2) 0
    .exact _c0 _E 1 V P.2 K f
    .obtain A|A:=A
     .obtain B|B|B|B:=B
      .exact _c38 _E 2 G O L M N Q C.2 U A B H K E
      .exact _c38 _E 3 G O L V M N Q P.1 C.2 U A B H E
      .exact _c38 _E 4 G O L N Q C.2 U A B T H K E
      .exact _c38 _E 5 G O L V M N Q P.1 C.2 U A B H E
     .exact _c38 _E 6 G O L M N Q C.2 A.1 A.2 T H K E
   .obtain V|V:=lt_or_ge ((r-e)/2) 0
    .exact _c0 _E 1 V P.2 K f
    .obtain A|A:=A
     .obtain B|B|B|B:=B
      .exact _c38 _E 7 G O L M Q C.2 U A B H F K E
      .exact _c38 _E 8 G O L V M Q P.1 C.2 U A B H F E
      .exact _c38 _E 9 G O L Q C.2 U A B T H F K E
      .exact _c38 _E 10 G O L V M Q P.1 C.2 U A B H F E
     .exact _c38 _E 11 G O L M Q C.2 A.1 A.2 T H F K E
 .obtain F|F|F:=F
  .obtain b|b:=lt_or_ge ((r-e)/2) 0
   .exact _c0 _E 1 b P.2 K f
   .obtain S|S|S:=S
    .exact _c38 _E 12 G O L M N C.2 j T S F K W E
    .exact _c37 _E 25 G O L b M N P.1 C.2 U T S F K E
    .obtain A|A:=A
     .obtain B|B|B|B:=B
      .exact _c37 _E 26 G d M N C.2 A B S.1 F K W E
      .exact _c37 _E 27 G b d M N P.1 C.2 A B S.1 F W E
      .exact _c37 _E 28 G b d N P.1 C.2 B T S.2 F K W E
      .exact _c37 _E 29 G b d M N P.1 C.2 A B S.1 F W E
     .obtain l|l:=lt_or_ge ((r-e)/2) 1
      .exact _c0 _E 4 l P.2 A.1 K
      .exact _c37 _E 30 G l d M N P.1 C.2 A.1 A.2 T S.1 F E
  .exact _c38 _E 13 G O L M N Q C.2 j T F K W E
  .obtain H|H|H|H:=H
   .obtain A|A:=A
    .exact _c38 _E 0 G O L M N C.2 U A H F K f E
    .exact _c38 _E 1 G O L M N C.2 A.1 A.2 T H F K E
   .exact _c3 _E 27 L H F
   .obtain V|V:=lt_or_ge ((r-e)/2) 0
    .exact _c0 _E 1 V P.2 K f
    .obtain A|A:=A
     .obtain B|B|B|B:=B
      .exact _c38 _E 2 G O L M N Q C.2 U A B H K E
      .exact _c38 _E 3 G O L V M N Q P.1 C.2 U A B H E
      .exact _c38 _E 4 G O L N Q C.2 U A B T H K E
      .exact _c38 _E 5 G O L V M N Q P.1 C.2 U A B H E
     .exact _c38 _E 6 G O L M N Q C.2 A.1 A.2 T H K E
   .obtain V|V:=lt_or_ge ((r-e)/2) 0
    .exact _c0 _E 1 V P.2 K f
    .obtain A|A:=A
     .obtain B|B|B|B:=B
      .exact _c38 _E 7 G O L M Q C.2 U A B H F K E
      .exact _c38 _E 8 G O L V M Q P.1 C.2 U A B H F E
      .exact _c38 _E 9 G O L Q C.2 U A B T H F K E
      .exact _c38 _E 10 G O L V M Q P.1 C.2 U A B H F E
     .exact _c38 _E 11 G O L M Q C.2 A.1 A.2 T H F K E
private theorem Q75F5951x1 (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=16) (F:0<=fund) (G:8*k-4*w-34-31*i<=fund):0<=Q75F5951.value i v k r e g c x D+901*fund:=by
 obtain ⟨H,T,U,V,W,b,K,L,d,M,N,O,f⟩:=C
 obtain ⟨B,P,j,l,m,n,o,p,q,s,t,Q,u,y,z,Ua⟩:=E
 have hg:0<g:=by clear * - B A;omega
 suffices ans:0<=(292)*k+(49860)*r+(-50144)*e+(-30877)*g+(45770)*i+(-61055)*v+(20585)*D+(100001)*e+(15440)*c+(3751)*x+(901)*fund by
  simp only[EdgeRate70.value,Q75F5951,if_pos hg]
  exact _qLB fun _J=>_c38 [r,e,g,k,v,i,x,c,D,0,0,fund] 14 _J ans
 by_contra! hn
 have S:1+(292)*k+(49860)*r+(-50144)*e+(-30877)*g+(45770)*i+(-61055)*v+(20585)*D+(100001)*e+(15440)*c+(3751)*x+(901)*fund≤0:=by clear * - hn;omega
 exact _c38 [r,e,g,k,v,i,x,c,D,w,h,fund] 15 S G A F H N O B P Q K L M
private theorem Q75F5951x2 (d:EdgeCore70 i v k r e w g a c x D h) (f:EdgeCase270 i v k r e w g a c x D h)
 (C:h=16) (F:0<=fund) (V:8*k-4*w-34-31*i<=fund):0<=Q75F5951.value i v k r e g c x D+901*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,0,a]
 obtain ⟨N,m,T,j,W,S,n,G,l,b,H,o,p⟩:=d
 obtain ⟨U,K,P,Q,A,q,s,t,u,y,z,L,O,Ua,B,Ub,Uc,E⟩:=f
 have hg:0<g:=by clear * - U C;omega
 suffices ans:0<=(292)*k+(49860)*r+(-50144)*e+(-30877)*g+(45770)*i+(-61055)*v+(20585)*D+(100001)*e+(15440)*c+(3751)*x+(901)*fund by
  simp only[EdgeRate70.value,Q75F5951,if_pos hg]
  exact _qLB fun _J=>_c38 _E 14 _J ans
 by_contra! hn
 have M:1+(292)*k+(49860)*r+(-50144)*e+(-30877)*g+(45770)*i+(-61055)*v+(20585)*D+(100001)*e+(15440)*c+(3751)*x+(901)*fund≤0:=by clear * - hn;omega
 obtain E|E|E|E:=E
 .obtain A|A|A:=A
  .obtain B|B:=B
   .exact _c38 _E 16 M C F N H K Q A L.1 O B S G
   .exact _c38 _E 17 M C F N H K Q A L.1 O B W G
  .exact _c4 _E 10 C A E
  .exact _c38 _E 18 M V C F H K A T L.1 O E S G
 .obtain P|P:=P
  .obtain A|A|A:=A
   .obtain B|B:=B
    .exact _c38 _E 16 M C F N H K Q A L.1 O B S G
    .exact _c38 _E 19 M C F N H K Q A T L.1 O B G
   .exact _c4 _E 12 C P A
   .exact _c38 _E 20 M V C F H K P A T L.1 O S G
  .obtain B|B:=B
   .exact _c38 _E 21 M C F N H K P Q L.1 B E S G
   .exact _c38 _E 22 M C F N H K P Q L.1 B E W G
 .exact _c38 _E 23 M C F N H U K L.2 O j E G l b
 .exact _c38 _E 24 M C F N H U K T L.1 O E G b
private theorem Q75F5951x3 (o:EdgeCore70 i v k r e w g a c x D h) (p:EdgeCase370 i v k r e w g a c x D h)
 (B:h=16) (K:0<=fund) (q:8*k-4*w-34-31*i<=fund):0<=Q75F5951.value i v k r e g c x D+901*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2,a]
 obtain ⟨N,m,b,Q,s,t,u,E,L,U,F,M,P⟩:=o
 obtain ⟨V,d,O,S,y,C,z,Ua,Ub,Uc,A,G,j,n,f⟩:=p
 have hg:0<g:=by clear * - V B;omega
 suffices ans:0<=(292)*k+(49860)*r+(-50144)*e+(-30877)*g+(45770)*i+(-61055)*v+(20585)*D+(100001)*e+(15440)*c+(3751)*x+(901)*fund by
  simp only[EdgeRate70.value,Q75F5951,if_pos hg]
  exact _qLB fun _J=>_c38 _E 14 _J ans
 by_contra! hn
 have H:1+(292)*k+(49860)*r+(-50144)*e+(-30877)*g+(45770)*i+(-61055)*v+(20585)*D+(100001)*e+(15440)*c+(3751)*x+(901)*fund≤0:=by clear * - hn;omega
 obtain C|C|C|C:=C
 .exact _c38 _E 25 H B K N F M S C G.1 j n Q E L
 .exact _c38 _E 26 H B K N F V C G.1 j n Q E L U
 .obtain W|W:=lt_or_ge ((r-e)/2) 23
  .obtain T|T:=lt_or_ge e 1
   .exact _c4 _E 21 B W T m P.2 V C b G.1 E L
   .obtain l|l:=lt_or_ge ((r-e)/2) 22
    .exact _c6 _E 5 B l m P.2 V C b G.1 s E L
    .obtain A|A|A|A:=A
     .exact _c38 _E 27 H B W T K F M P.2 S C b A G.1 E L
     .exact _c38 _E 28 H T l K N F P.1 A G.1 j n E L U
     .exact _c38 _E 29 H B T K N F M V d A G.1 E L U
     .obtain f|f:=f
      .obtain O|O:=O
       .exact _c38 _E 30 H B W T K F M P.2 O S C b G.1 E L
       .exact _c38 _E 31 H B T l K N F M P.1 O S A f E
      .exact _c39 _E 0 H B W T K F M P.2 V C b G.1 f.1 E U
  .obtain A|A|A|A:=A
   .exact _c39 _E 1 H B K N F M d S C A G.1 Q E L
   .exact _c39 _E 2 H B W K N F P.1 d C A G.1 Q E L U
   .exact _c39 _E 3 H B K N F M V d A G.1 Q E L U
   .obtain O|O:=O
    .exact _c39 _E 4 H B K N F M d O S C G.1 Q E L
    .exact _c39 _E 5 H B W K N F M P.1 d O S A Q E
 .exact _c39 _E 6 H q B m F M S C b G.1 j Q L U
theorem Q75F5951good (height:h=16):Q75F5951.Good72 901 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact Q75F5951x0 base cur height pos floor
 .exact Q75F5951x1 base cur height pos floor
 .exact Q75F5951x2 base cur height pos floor
 .exact Q75F5951x3 base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
section ProofsTEdgePart0x70
set_option maxHeartbeats 3700000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
set_option maxHeartbeats 5200000
section
def edgeRate9x1228 : EdgeRate70 :=⟨17,62,-79,-48,100,-94,32,42,24,4⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem edgeRate9x1228c0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=4) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) :
  0<=edgeRate9x1228.value i v k r e g c x D+0*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have hg:¬0<g:=by clear * - t13 height; omega
 suffices answer:0<=17*k+62*r-79*e-48*g+100*i-94*v+32*D+24*c+4*x by
  simp only[EdgeRate70.value,edgeRate9x1228,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(17*k+62*r-79*e-48*g+100*i-94*v+32*D+24*c+4*x):=by clear * - hn;omega
 obtain zz0|zz0:=lt_or_ge ((r-e)/2) (0:ℤ)
 .linarith only[t12,t4,t5,zz0]
 .obtain zz1|zz1:=lt_or_ge ((r-e)/2) (1:ℤ)
  .obtain t16|t16:=t16
   .obtain t15|t15:=t15
    .obtain t21|t21|t21:=t21
     .linarith only[height,t1,t12,t15,t2,t21,t4,t6,zz1]
     .obtain t20|t20|t20|t20:=t20
      .linarith only[bad,height,t0,t10,t12,t13,t16,t20,t21,t4,t7,t9,zz0]
      .linarith only[height,t20,t21]
      .linarith only[bad,height,t0,t10,t11,t12,t13,t14,t16,t20,t4,t9,zz0]
      .obtain t19|t19|t19|t19:=t19
       .linarith only[t12,t19,t4,zz1]
       .linarith only[bad,height,t0,t11,t12,t13,t14,t16,t19,t20,t21,t9,zz0,zz1]
       .linarith only[bad,height,t11,t12,t13,t14,t16,t19,t20,t4,t6,t9,zz1]
       .linarith only[bad,height,t0,t11,t12,t13,t16,t19,t20,t21,t9,zz0]
     .obtain t22|t22|t22:=t22
      .obtain t19|t19|t19|t19:=t19
       .linarith only[t12,t19,t4,zz1]
       .linarith only[bad,t0,t10,t12,t13,t16,t19,t22,t6,t9,zz0]
       .linarith only[t1,t12,t19,t2,t21,t4,t7,zz1]
       .linarith only[bad,t0,t10,t12,t13,t16,t19,t21,t22,t9,zz0]
      .linarith only[height,t21,t22]
      .linarith only[height,t21,t22]
    .obtain t21|t21|t21:=t21
     .linarith only[height,t12,t15,t21,t4,zz1]
     .obtain t20|t20|t20|t20:=t20
      .linarith only[bad,height,t0,t10,t12,t13,t16,t20,t21,t4,t7,t9,zz0]
      .linarith only[height,t12,t15,t20,t4,zz1]
      .linarith only[bad,height,t0,t10,t11,t12,t13,t14,t16,t20,t4,t9,zz0]
      .obtain t19|t19|t19|t19:=t19
       .linarith only[t12,t19,t4,zz1]
       .linarith only[bad,height,t0,t11,t12,t13,t14,t16,t19,t20,t21,t9,zz0,zz1]
       .linarith only[bad,height,t10,t11,t12,t13,t14,t16,t19,t21,t4,t9,zz1]
       .linarith only[bad,height,t0,t11,t12,t13,t16,t19,t20,t21,t9,zz0]
     .obtain t22|t22|t22:=t22
      .obtain t19|t19|t19|t19:=t19
       .linarith only[t12,t19,t4,zz1]
       .linarith only[bad,t0,t10,t12,t13,t16,t19,t21,t22,t7,t9,zz0]
       .linarith only[t1,t12,t19,t2,t21,t4,t7,zz1]
       .linarith only[bad,t0,t10,t12,t13,t16,t19,t21,t22,t9,zz0]
      .linarith only[height,t12,t15,t22,t4,zz1]
      .linarith only[height,t21,t22]
   .linarith only[t12,t16,t4,zz1]
  .obtain t15|t15:=t15
   .obtain t22|t22|t22:=t22
    .linarith only[bad,t0,t10,t12,t13,t2,t22,t4,t6,t9,zz1]
    .linarith only[bad,height,t1,t10,t11,t13,t15,t2,t22,t4,t7,t9]
    .obtain t16|t16:=t16
     .linarith only[bad,height,t0,t10,t11,t12,t13,t16,t22,t4,t7,t9,zz1]
     .linarith only[bad,height,t0,t10,t11,t12,t13,t16,t2,t22,t9,zz1]
   .obtain t16|t16:=t16
    .obtain t22|t22|t22:=t22
     .linarith only[bad,t0,t10,t12,t13,t2,t22,t4,t6,t9,zz1]
     .linarith only[bad,height,t0,t10,t11,t13,t15,t16,t22,t4,t6,t9]
     .linarith only[bad,height,t0,t10,t11,t12,t13,t16,t22,t4,t7,t9,zz1]
    .obtain t22|t22|t22:=t22
     .linarith only[bad,t0,t10,t12,t13,t2,t22,t4,t6,t9,zz1]
     .obtain t17|t17|t17:=t17
      .linarith only[bad,height,t0,t10,t11,t13,t15,t17,t22,t4,t6,t9]
      .linarith only[bad,height,t10,t11,t13,t17,t2,t22,t4,t6,t7,t9]
      .linarith only[bad,height,t0,t10,t11,t13,t17,t2,t22,t4,t7,t9]
     .linarith only[bad,height,t0,t10,t11,t12,t13,t16,t2,t22,t9,zz1]
private theorem edgeRate9x1228c1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=4) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) :
  0<=edgeRate9x1228.value i v k r e g c x D+0*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have hg:0<g:=by clear * - t13 height; omega
 suffices answer:0<=17*k+62*r-79*e-48*g+100*i-94*v+32*D+42*e+24*c+4*x by
  simp only[EdgeRate70.value,edgeRate9x1228,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(17*k+62*r-79*e-48*g+100*i-94*v+32*D+42*e+24*c+4*x):=by clear * - hn;omega
 obtain t25|t25:=t25
 .linarith only[bad,height,t0,t10,t11,t13,t2,t24,t25,t4,t7,t9]
 .linarith only[bad,height,t0,t10,t11,t13,t2,t25,t4,t6,t9]
private theorem edgeRate9x1228c2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=4) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) :
  0<=edgeRate9x1228.value i v k r e g c x D+0*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have hg:0<g:=by clear * - t13 height; omega
 suffices answer:0<=17*k+62*r-79*e-48*g+100*i-94*v+32*D+42*e+24*c+4*x by
  simp only[EdgeRate70.value,edgeRate9x1228,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(17*k+62*r-79*e-48*g+100*i-94*v+32*D+42*e+24*c+4*x):=by clear * - hn;omega
 obtain zz0|zz0:=lt_or_ge ((r-e)/2) (4:ℤ)
 .obtain zz1|zz1:=lt_or_ge ((r-e)/2) (0:ℤ)
  .linarith only[t12,t4,t5,zz1]
  .obtain t26|t26:=t26
   .obtain t27|t27:=t27
    .obtain t17|t17|t17:=t17
     .linarith only[bad,t0,t10,t12,t16,t17,t24,t26,t27,t3,t7,zz1]
     .obtain t30|t30|t30|t30:=t30
      .linarith only[height,t17,t30]
      .linarith only[bad,t0,t10,t12,t17,t24,t27,t3,t30,t7,t9,zz1]
      .linarith only[bad,height,t0,t10,t13,t24,t26,t27,t30,t4,t7,t8,t9]
      .linarith only[bad,height,t10,t12,t13,t24,t25,t27,t30,t4,t7,t9,zz0]
     .linarith only[bad,height,t0,t10,t13,t17,t24,t25,t27,t4,t5,t7]
    .obtain t17|t17|t17:=t17
     .linarith only[bad,t0,t10,t16,t17,t2,t24,t26,t27,t4,t7]
     .obtain t30|t30|t30|t30:=t30
      .linarith only[height,t17,t30]
      .linarith only[bad,t0,t10,t17,t2,t24,t27,t30,t4,t7,t9]
      .linarith only[bad,height,t0,t10,t12,t13,t2,t24,t26,t30,t4,t7,t8,t9,zz0]
      .linarith only[bad,height,t0,t10,t13,t2,t24,t26,t30,t4,t7,t9]
     .linarith only[bad,height,t0,t10,t13,t17,t2,t24,t25,t27,t4,t7]
   .obtain t17|t17|t17:=t17
    .linarith only[bad,height,t0,t10,t16,t17,t2,t24,t25,t26,t4,t7]
    .obtain t30|t30|t30|t30:=t30
     .linarith only[height,t17,t30]
     .linarith only[bad,height,t0,t1,t10,t17,t2,t24,t26,t30,t4,t7,t9]
     .linarith only[bad,height,t0,t10,t12,t13,t2,t24,t25,t30,t4,t7,t8,t9,zz0]
     .linarith only[bad,height,t10,t12,t13,t2,t24,t25,t30,t4,t7,t9,zz0]
    .linarith only[bad,height,t0,t10,t13,t17,t2,t24,t25,t4,t5,t7]
 .obtain zz1|zz1:=lt_or_ge v (1:ℤ)
  .linarith only[bad,height,t0,t10,t12,t16,t24,t25,t4,t7,t9,zz0,zz1]
  .obtain zz2|zz2:=lt_or_ge w (5:ℤ)
   .obtain t15|t15:=t15
    .linarith only[bad,height,t0,t10,t12,t14,t15,t16,t2,t24,t25,zz0,zz2]
    .obtain t29|t29:=t29
     .linarith only[height,t15,t29]
     .linarith only[bad,height,t0,t10,t12,t14,t15,t16,t2,t24,t29,zz0,zz2]
   .obtain t15|t15:=t15
    .linarith only[bad,height,t10,t15,t16,t2,t24,t25,t4,t7,zz1,zz2]
    .obtain t29|t29:=t29
     .linarith only[height,t15,t29]
     .linarith only[bad,height,t10,t15,t16,t2,t24,t29,t4,t7,zz1,zz2]
private theorem edgeRate9x1228c3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=4) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) :
  0<=edgeRate9x1228.value i v k r e g c x D+0*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have hg:0<g:=by clear * - t13 height; omega
 suffices answer:0<=17*k+62*r-79*e-48*g+100*i-94*v+32*D+42*e+24*c+4*x by
  simp only[EdgeRate70.value,edgeRate9x1228,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(17*k+62*r-79*e-48*g+100*i-94*v+32*D+42*e+24*c+4*x):=by clear * - hn;omega
 obtain zz0|zz0:=lt_or_ge ((r-e)/2) (6:ℤ)
 .obtain zz1|zz1:=lt_or_ge i (1:ℤ)
  .obtain t18|t18|t18|t18:=t18
   .linarith only[height,t1,t12,t18,t24,t25,t4,t8,zz0,zz1]
   .linarith only[bad,height,t0,t1,t10,t13,t18,t24,t25,t4,t7,t8,t9]
   .linarith only[height,t1,t12,t13,t18,t24,t4,t7,t8,zz0,zz1]
   .linarith only[bad,height,t0,t1,t10,t11,t16,t18,t24,t25,t4,t5,t8]
  .obtain zz2|zz2:=lt_or_ge ((r-e)/2) (5:ℤ)
   .linarith only[height,t1,t12,t13,t2,t24,t25,t4,t8,zz2]
   .obtain zz3|zz3:=lt_or_ge e (1:ℤ)
    .linarith only[height,t1,t12,t13,t2,t24,t25,t8,zz0,zz3]
    .obtain t15|t15:=t15
     .linarith only[bad,height,t0,t1,t10,t11,t12,t15,t16,t2,t24,t25,t4,t5,t7,t8,zz0]
     .linarith only[bad,height,t10,t11,t12,t15,t16,t2,t24,t7,t8,zz1,zz2,zz3]
 .obtain t27|t27:=t27
  .linarith only[bad,height,t0,t10,t11,t12,t16,t24,t25,t27,t3,t7,t8,zz0]
  .obtain t15|t15:=t15
   .linarith only[bad,height,t0,t1,t10,t11,t15,t16,t2,t24,t25,t27,t4,t5,t7,t8]
   .obtain t23|t23|t23|t23:=t23
    .linarith only[height,t15,t23]
    .linarith only[bad,height,t0,t1,t10,t13,t23,t24,t25,t4,t7,t8,t9]
    .linarith only[bad,height,t0,t10,t11,t13,t16,t2,t23,t24,t27,t4,t7]
    .linarith only[bad,height,t0,t10,t11,t12,t14,t15,t16,t2,t23,t24,t27,zz0]
theorem edgeRate9x1228good (height:h=4) : edgeRate9x1228.Good72 0 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact edgeRate9x1228c0 base cur height pos floor
 .exact edgeRate9x1228c1 base cur height pos floor
 .exact edgeRate9x1228c2 base cur height pos floor
 .exact edgeRate9x1228c3 base cur height pos floor
end
theorem extra9x1228 {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=16)):EdgeHyp9x1228 x db dp fund:=by
 have heq:=row
 have hh:=ac.hh
 have yd:=ac.yd
 have fee:=Int.cast_le (R:=ℚ).mpr (ac.mass)
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 edgeRate9x1228 0 (edgeRate9x1228good (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,edgeRate9x1228] at pay
 have cap75:=Int.cast_le (R:=ℚ).mpr pay
 have dh75:=Int.cast_le (R:=ℚ).mpr (show d<= -4 by omega)
 push_cast at cap75 dh75 fee
 unfold EdgeHyp9x1228
 unfold yDegree at ie ic bcap yd ⊢
 linarith only[ii,iv,ik,ir,ie,ig,ic,cap75,dh75,bcap,fee,yd,refund]
section
def edgeRate9x1352 : EdgeRate70 :=⟨18,51,-69,-43,100,-55,29,37,22,3⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem edgeRate9x1352c0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=4) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) :
  0<=edgeRate9x1352.value i v k r e g c x D+0*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have hg:¬0<g:=by clear * - t13 height; omega
 suffices answer:0<=18*k+51*r-69*e-43*g+100*i-55*v+29*D+22*c+3*x by
  simp only[EdgeRate70.value,edgeRate9x1352,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(18*k+51*r-69*e-43*g+100*i-55*v+29*D+22*c+3*x):=by clear * - hn;omega
 obtain zz0|zz0:=lt_or_ge ((r-e)/2) (0:ℤ)
 .linarith only[t12,t4,t5,zz0]
 .obtain t16|t16:=t16
  .obtain t15|t15:=t15
   .obtain t21|t21|t21:=t21
    .linarith only[bad,height,t0,t10,t11,t13,t15,t16,t21,t4,t6,t9]
    .obtain t20|t20|t20|t20:=t20
     .linarith only[bad,height,t0,t10,t12,t13,t14,t16,t20,t21,t4,t9,zz0]
     .linarith only[height,t20,t21]
     .linarith only[bad,height,t0,t10,t11,t12,t13,t14,t16,t20,t4,t9,zz0]
     .obtain t19|t19|t19|t19:=t19
      .linarith only[bad,height,t0,t11,t13,t14,t16,t19,t20,t21,t4,t9]
      .linarith only[bad,height,t0,t11,t12,t13,t14,t16,t19,t20,t21,t9,zz0]
      .linarith only[bad,height,t0,t11,t13,t14,t16,t19,t20,t21,t4,t9]
      .linarith only[bad,height,t0,t11,t12,t13,t16,t19,t20,t21,t9,zz0]
    .obtain t22|t22|t22:=t22
     .obtain t19|t19|t19|t19:=t19
      .linarith only[bad,t0,t10,t13,t16,t19,t21,t22,t4,t7,t9]
      .linarith only[bad,t0,t10,t12,t13,t16,t19,t22,t6,t9,zz0]
      .linarith only[bad,t1,t10,t13,t19,t2,t21,t22,t4,t7,t9]
      .linarith only[bad,t0,t10,t12,t13,t16,t19,t21,t22,t9,zz0]
     .linarith only[height,t21,t22]
     .linarith only[height,t21,t22]
   .obtain t21|t21|t21:=t21
    .linarith only[bad,height,t0,t10,t11,t13,t15,t16,t21,t4,t6,t9]
    .obtain t20|t20|t20|t20:=t20
     .linarith only[bad,height,t0,t10,t12,t13,t16,t20,t21,t4,t7,t9,zz0]
     .linarith only[height,t20,t21]
     .linarith only[bad,height,t0,t10,t11,t12,t13,t14,t16,t20,t4,t9,zz0]
     .obtain t19|t19|t19|t19:=t19
      .linarith only[bad,height,t0,t11,t13,t14,t16,t19,t20,t21,t4,t9]
      .linarith only[bad,height,t0,t11,t12,t13,t14,t16,t19,t20,t21,t9,zz0]
      .linarith only[bad,height,t0,t11,t13,t14,t16,t19,t20,t21,t4,t9]
      .linarith only[bad,height,t0,t11,t12,t13,t16,t19,t20,t21,t9,zz0]
    .obtain t22|t22|t22:=t22
     .obtain t19|t19|t19|t19:=t19
      .linarith only[bad,t0,t10,t13,t16,t19,t21,t22,t4,t7,t9]
      .linarith only[bad,t0,t10,t12,t13,t16,t19,t22,t6,t9,zz0]
      .linarith only[bad,t1,t10,t13,t19,t2,t21,t22,t4,t7,t9]
      .linarith only[bad,t0,t10,t12,t13,t16,t19,t21,t22,t9,zz0]
     .linarith only[height,t21,t22]
     .linarith only[height,t21,t22]
  .obtain t15|t15:=t15
   .obtain t22|t22|t22:=t22
    .linarith only[bad,t0,t10,t13,t15,t16,t2,t22,t4,t7,t9]
    .linarith only[bad,height,t0,t10,t11,t13,t15,t22,t4,t6,t7,t9]
    .obtain t20|t20|t20|t20:=t20
     .linarith only[bad,height,t0,t10,t13,t16,t2,t20,t22,t4,t9]
     .linarith only[bad,height,t0,t10,t11,t13,t15,t20,t4,t6,t7,t9]
     .linarith only[bad,height,t0,t10,t11,t13,t16,t2,t20,t4,t9]
     .linarith only[bad,height,t0,t11,t13,t16,t2,t20,t22,t4,t9]
   .obtain t22|t22|t22:=t22
    .linarith only[bad,t0,t10,t13,t15,t16,t2,t22,t4,t7,t9]
    .obtain t17|t17|t17:=t17
     .linarith only[bad,height,t0,t10,t11,t13,t15,t17,t22,t4,t6,t9]
     .linarith only[bad,height,t0,t10,t11,t13,t17,t22,t4,t6,t7,t9]
     .linarith only[bad,height,t0,t10,t11,t13,t17,t2,t22,t4,t6,t9]
    .obtain t20|t20|t20|t20:=t20
     .linarith only[bad,height,t0,t10,t13,t16,t2,t20,t22,t4,t9]
     .linarith only[height,t20,t22]
     .linarith only[bad,height,t0,t10,t11,t13,t16,t2,t20,t4,t9]
     .linarith only[bad,height,t0,t11,t13,t16,t2,t20,t22,t4,t9]
private theorem edgeRate9x1352c1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=4) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) :
  0<=edgeRate9x1352.value i v k r e g c x D+0*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have hg:0<g:=by clear * - t13 height; omega
 suffices answer:0<=18*k+51*r-69*e-43*g+100*i-55*v+29*D+37*e+22*c+3*x by
  simp only[EdgeRate70.value,edgeRate9x1352,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(18*k+51*r-69*e-43*g+100*i-55*v+29*D+37*e+22*c+3*x):=by clear * - hn;omega
 obtain t25|t25:=t25
 .linarith only[bad,height,t0,t1,t10,t11,t13,t2,t24,t25,t4,t7,t9]
 .linarith only[bad,height,t0,t10,t11,t13,t2,t25,t4,t6,t9]
private theorem edgeRate9x1352c2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=4) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) :
  0<=edgeRate9x1352.value i v k r e g c x D+0*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have hg:0<g:=by clear * - t13 height; omega
 suffices answer:0<=18*k+51*r-69*e-43*g+100*i-55*v+29*D+37*e+22*c+3*x by
  simp only[EdgeRate70.value,edgeRate9x1352,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(18*k+51*r-69*e-43*g+100*i-55*v+29*D+37*e+22*c+3*x):=by clear * - hn;omega
 obtain zz0|zz0:=lt_or_ge ((r-e)/2) (4:ℤ)
 .obtain zz1|zz1:=lt_or_ge w (6:ℤ)
  .obtain zz2|zz2:=lt_or_ge ((r-e)/2) (0:ℤ)
   .linarith only[t12,t4,t5,zz2]
   .obtain t27|t27:=t27
    .obtain t17|t17|t17:=t17
     .linarith only[bad,height,t0,t10,t16,t17,t24,t25,t27,t4,t5,t7]
     .obtain t30|t30|t30|t30:=t30
      .linarith only[height,t17,t30]
      .linarith only[bad,height,t0,t10,t12,t16,t17,t27,t3,t30,t6,zz2]
      .linarith only[bad,height,t0,t10,t13,t16,t24,t25,t27,t30,t4,t7,t8]
      .linarith only[bad,height,t10,t12,t13,t16,t24,t25,t27,t30,t4,zz0,zz1]
     .linarith only[bad,height,t0,t10,t13,t17,t24,t25,t27,t4,t5,zz1]
    .obtain t17|t17|t17:=t17
     .linarith only[bad,height,t0,t10,t16,t17,t2,t24,t25,t27,t4,t7]
     .obtain t30|t30|t30|t30:=t30
      .linarith only[height,t17,t30]
      .linarith only[bad,height,t0,t10,t17,t2,t27,t30,t4,t6,t9]
      .linarith only[bad,height,t0,t10,t13,t2,t24,t28,t30,t4,t8,t9,zz1]
      .linarith only[bad,height,t10,t12,t13,t2,t24,t25,t30,t4,t9,zz0,zz1]
     .linarith only[bad,height,t0,t10,t13,t17,t2,t24,t25,t27,t4,zz1]
  .linarith only[t1,t12,t2,t24,t4,t7,zz0,zz1]
 .obtain zz1|zz1:=lt_or_ge v (1:ℤ)
  .obtain t29|t29:=t29
   .linarith only[bad,height,t0,t10,t12,t16,t24,t25,t29,t4,t7,zz0,zz1]
   .linarith only[bad,height,t0,t10,t12,t16,t24,t25,t29,t3,t7,zz0,zz1]
  .obtain zz2|zz2:=lt_or_ge w (5:ℤ)
   .obtain t27|t27:=t27
    .linarith only[t27,zz1]
    .obtain t29|t29:=t29
     .linarith only[bad,height,t0,t10,t12,t14,t16,t2,t24,t25,t29,zz0,zz2]
     .obtain t17|t17|t17:=t17
      .linarith only[bad,height,t0,t10,t16,t17,t2,t24,t25,t27,t4,t7]
      .linarith only[bad,height,t0,t10,t12,t14,t17,t2,t24,t29,t9,zz0,zz2]
      .linarith only[bad,height,t0,t10,t12,t14,t17,t2,t24,t25,t29,zz0,zz2]
   .obtain t27|t27:=t27
    .linarith only[t27,zz1]
    .obtain t29|t29:=t29
     .linarith only[bad,height,t0,t10,t16,t24,t25,t29,t4,t7,zz1,zz2]
     .obtain t17|t17|t17:=t17
      .linarith only[bad,height,t0,t10,t16,t17,t2,t24,t25,t27,t4,t7]
      .linarith only[bad,height,t10,t17,t2,t24,t29,t4,t7,t9,zz1,zz2]
      .linarith only[bad,height,t0,t10,t17,t24,t25,t29,t4,t7,zz1,zz2]
private theorem edgeRate9x1352c3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=4) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) :
  0<=edgeRate9x1352.value i v k r e g c x D+0*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have hg:0<g:=by clear * - t13 height; omega
 suffices answer:0<=18*k+51*r-69*e-43*g+100*i-55*v+29*D+37*e+22*c+3*x by
  simp only[EdgeRate70.value,edgeRate9x1352,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(18*k+51*r-69*e-43*g+100*i-55*v+29*D+37*e+22*c+3*x):=by clear * - hn;omega
 obtain zz0|zz0:=lt_or_ge ((r-e)/2) (6:ℤ)
 .obtain zz1|zz1:=lt_or_ge i (1:ℤ)
  .obtain t18|t18|t18|t18:=t18
   .linarith only[height,t1,t12,t18,t24,t25,t4,t8,zz0,zz1]
   .linarith only[bad,height,t0,t1,t10,t13,t18,t24,t25,t4,t7,t8,t9]
   .linarith only[height,t1,t12,t13,t18,t24,t4,t7,t8,zz0,zz1]
   .linarith only[bad,height,t0,t1,t10,t11,t13,t16,t18,t24,t25,t4,t8]
  .obtain zz2|zz2:=lt_or_ge ((r-e)/2) (5:ℤ)
   .linarith only[height,t1,t12,t13,t2,t24,t25,t4,t8,zz2]
   .obtain zz3|zz3:=lt_or_ge w (22:ℤ)
    .obtain t23|t23|t23|t23:=t23
     .linarith only[height,t12,t23,t24,t4,t8,zz0,zz3]
     .linarith only[bad,height,t0,t1,t10,t13,t23,t24,t25,t4,t7,t8,t9]
     .linarith only[height,t1,t12,t13,t2,t23,t24,t4,t7,t8,zz0]
     .linarith only[bad,height,t10,t11,t12,t13,t2,t23,t24,t8,t9,zz1,zz2,zz3]
    .obtain t18|t18|t18|t18:=t18
     .linarith only[bad,height,t1,t10,t11,t12,t16,t18,t2,t24,t25,t4,t7,t8,zz0,zz1,zz2]
     .linarith only[bad,height,t0,t1,t10,t13,t18,t24,t25,t4,t7,t8,t9]
     .linarith only[height,t1,t12,t18,t2,t4,t7,zz0,zz3]
     .linarith only[bad,height,t1,t10,t11,t12,t16,t18,t24,t25,t4,t8,zz1,zz2]
 .obtain t15|t15:=t15
  .linarith only[bad,height,t0,t1,t10,t11,t15,t16,t24,t25,t4,t7,t8]
  .obtain t23|t23|t23|t23:=t23
   .linarith only[bad,height,t0,t1,t10,t11,t16,t23,t24,t25,t4,t7,t8]
   .linarith only[bad,height,t0,t1,t10,t13,t23,t24,t25,t4,t7,t8,t9]
   .linarith only[bad,height,t0,t1,t10,t11,t13,t16,t23,t24,t4,t7,t8]
   .obtain t27|t27:=t27
    .linarith only[bad,height,t0,t10,t11,t12,t14,t15,t16,t23,t27,t7,zz0]
    .linarith only[bad,height,t0,t10,t11,t12,t14,t15,t16,t23,t24,t27,zz0]
theorem edgeRate9x1352good (height:h=4) : edgeRate9x1352.Good72 0 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact edgeRate9x1352c0 base cur height pos floor
 .exact edgeRate9x1352c1 base cur height pos floor
 .exact edgeRate9x1352c2 base cur height pos floor
 .exact edgeRate9x1352c3 base cur height pos floor
end
theorem extra9x1352 {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=16)):EdgeHyp9x1352 x db dp fund:=by
 have heq:=row
 have hh:=ac.hh
 have yd:=ac.yd
 have fee:=Int.cast_le (R:=ℚ).mpr (ac.mass)
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 edgeRate9x1352 0 (edgeRate9x1352good (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,edgeRate9x1352] at pay
 have cap75:=Int.cast_le (R:=ℚ).mpr pay
 have dh75:=Int.cast_le (R:=ℚ).mpr (show d<= -4 by omega)
 push_cast at cap75 dh75 fee
 unfold EdgeHyp9x1352
 unfold yDegree at ie ic bcap yd ⊢
 linarith only[ii,iv,ik,ir,ie,ig,ic,cap75,dh75,bcap,fee,yd,refund]
section
def edgeRate9x873 : EdgeRate70 :=⟨0,1716,-1716,-1011,1495,-2100,674,0,506,123⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem edgeRate9x873c0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=16) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) :
  0<=edgeRate9x873.value i v k r e g c x D+31*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have hg:¬0<g:=by clear * - t13 height; omega
 suffices answer:0<=1716*r-1716*e-1011*g+1495*i-2100*v+674*D+506*c+123*x+31*fund by
  simp only[EdgeRate70.value,edgeRate9x873,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(1716*r-1716*e-1011*g+1495*i-2100*v+674*D+506*c+123*x+31*fund):=by clear * - hn;omega
 obtain zz0|zz0:=lt_or_ge ((r-e)/2) (0:ℤ)
 .linarith only[t12,t4,t5,zz0]
 .obtain zz1|zz1:=lt_or_ge ((r-e)/2) (1:ℤ)
  .obtain t16|t16:=t16
   .obtain t15|t15:=t15
    .obtain t22|t22|t22:=t22
     .linarith only[bad,pos,t0,t10,t12,t13,t16,t22,t9,zz0]
     .linarith only[height,t1,t12,t15,t2,t22,t4,t6,zz1]
     .obtain t20|t20|t20|t20:=t20
      .linarith only[bad,pos,t0,t10,t12,t13,t16,t20,t9,zz0]
      .linarith only[height,t1,t12,t15,t2,t20,t4,t6,zz1]
      .obtain t19|t19|t19|t19:=t19
       .linarith only[t12,t19,t4,zz1]
       .linarith only[bad,floor,height,t0,t10,t11,t12,t13,t14,t16,t19,t20,t9,zz0]
       .linarith only[bad,floor,height,t10,t11,t12,t13,t14,t16,t19,t20,t4,t9,zz0]
       .linarith only[bad,floor,height,t0,t10,t11,t12,t13,t14,t16,t19,t20,t9,zz0]
      .obtain t19|t19|t19|t19:=t19
       .linarith only[t12,t19,t4,zz1]
       .linarith only[bad,floor,height,t0,t11,t12,t13,t14,t16,t19,t20,t22,t9,zz0]
       .linarith only[bad,floor,height,t11,t12,t13,t14,t16,t19,t20,t22,t4,t9,zz0]
       .linarith only[bad,floor,height,t0,t11,t12,t13,t16,t19,t20,t22,t3,t9,zz0]
    .obtain t22|t22|t22:=t22
     .linarith only[bad,pos,t0,t10,t12,t13,t16,t22,t9,zz0]
     .linarith only[height,t12,t15,t22,t4,zz1]
     .obtain t20|t20|t20|t20:=t20
      .linarith only[bad,pos,t0,t10,t12,t13,t16,t20,t9,zz0]
      .linarith only[height,t12,t15,t20,t4,zz1]
      .obtain t19|t19|t19|t19:=t19
       .linarith only[t12,t19,t4,zz1]
       .linarith only[bad,floor,height,t0,t10,t11,t12,t13,t14,t16,t19,t20,t9,zz0]
       .linarith only[bad,floor,height,t10,t11,t12,t13,t14,t16,t19,t20,t4,t9,zz0]
       .linarith only[bad,floor,height,t0,t10,t11,t12,t13,t14,t16,t19,t20,t9,zz0]
      .obtain t19|t19|t19|t19:=t19
       .linarith only[t12,t19,t4,zz1]
       .linarith only[bad,floor,height,t0,t11,t12,t13,t14,t16,t19,t20,t22,t9,zz0]
       .linarith only[bad,floor,height,t11,t12,t13,t14,t16,t19,t20,t22,t4,t9,zz0]
       .linarith only[bad,floor,height,t0,t11,t12,t13,t16,t19,t20,t22,t3,t9,zz0]
   .linarith only[t12,t16,t4,zz1]
  .obtain t15|t15:=t15
   .obtain t22|t22|t22:=t22
    .linarith only[bad,floor,t0,t10,t12,t13,t2,t22,t7,t9,zz1]
    .linarith only[bad,height,pos,t0,t10,t11,t13,t15,t2,t22,t4,t6,t9]
    .obtain t20|t20|t20|t20:=t20
     .linarith only[bad,floor,t0,t10,t12,t13,t2,t20,t7,t9,zz1]
     .linarith only[bad,height,pos,t0,t10,t11,t13,t15,t2,t20,t4,t6,t9]
     .linarith only[bad,floor,height,t0,t10,t11,t12,t13,t14,t2,t20,t4,t9,zz1]
     .linarith only[bad,floor,height,t0,t11,t12,t13,t14,t2,t20,t22,t4,t9,zz1]
   .obtain t22|t22|t22:=t22
    .linarith only[bad,pos,t0,t10,t12,t13,t2,t22,t9,zz1]
    .linarith only[bad,height,pos,t0,t10,t11,t13,t15,t2,t22,t4,t9]
    .obtain t20|t20|t20|t20:=t20
     .linarith only[bad,floor,t0,t10,t12,t13,t2,t20,t7,t9,zz1]
     .linarith only[height,t20,t22]
     .linarith only[bad,floor,height,t0,t10,t11,t12,t13,t14,t2,t20,t4,t9,zz1]
     .linarith only[bad,floor,height,t0,t11,t12,t13,t14,t2,t20,t22,t4,t9,zz1]
private theorem edgeRate9x873c1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=16) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) :
  0<=edgeRate9x873.value i v k r e g c x D+31*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have hg:0<g:=by clear * - t13 height; omega
 suffices answer:0<=1716*r-1716*e-1011*g+1495*i-2100*v+674*D+506*c+123*x+31*fund by
  simp only[EdgeRate70.value,edgeRate9x873,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(1716*r-1716*e-1011*g+1495*i-2100*v+674*D+506*c+123*x+31*fund):=by clear * - hn;omega
 linarith only[bad,height,pos,t0,t10,t11,t13,t2,t24,t4,t9]
private theorem edgeRate9x873c2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=16) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) :
  0<=edgeRate9x873.value i v k r e g c x D+31*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have hg:0<g:=by clear * - t13 height; omega
 suffices answer:0<=1716*r-1716*e-1011*g+1495*i-2100*v+674*D+506*c+123*x+31*fund by
  simp only[EdgeRate70.value,edgeRate9x873,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(1716*r-1716*e-1011*g+1495*i-2100*v+674*D+506*c+123*x+31*fund):=by clear * - hn;omega
 obtain zz0|zz0:=lt_or_ge ((r-e)/2) (0:ℤ)
 .linarith only[t12,t4,t5,zz0]
 .obtain zz1|zz1:=lt_or_ge ((r-e)/2) (1:ℤ)
  .obtain t26|t26:=t26
   .obtain t27|t27:=t27
    .obtain t17|t17|t17:=t17
     .linarith only[bad,height,pos,t0,t10,t12,t16,t17,t26,t27,zz0]
     .obtain t30|t30|t30|t30:=t30
      .linarith only[height,t17,t30]
      .linarith only[bad,pos,t0,t10,t12,t16,t17,t27,t30,zz0]
      .linarith only[height,t1,t12,t13,t2,t24,t30,t4,t7,t8,zz1]
      .linarith only[height,t1,t12,t13,t2,t30,t4,zz1]
     .linarith only[bad,pos,t0,t10,t12,t17,t26,t27,t9,zz0]
    .linarith only[t12,t27,t4,zz1]
   .linarith only[height,t1,t12,t2,t26,t4,zz1]
  .obtain t26|t26:=t26
   .obtain t17|t17|t17:=t17
    .linarith only[bad,height,pos,t0,t10,t12,t16,t17,t2,t26,zz1]
    .obtain t30|t30|t30|t30:=t30
     .linarith only[height,t17,t30]
     .linarith only[bad,pos,t0,t10,t12,t16,t17,t2,t30,zz1]
     .linarith only[bad,height,pos,t0,t10,t13,t16,t2,t24,t28,t30,t4,t7,t8]
     .linarith only[bad,height,pos,t0,t10,t13,t16,t2,t25,t30,t4]
    .linarith only[bad,height,pos,t0,t10,t13,t17,t2,t25,t4,t5]
   .obtain t15|t15:=t15
    .linarith only[bad,height,pos,t0,t10,t15,t16,t2,t25,t26,t4]
    .obtain t30|t30|t30|t30:=t30
     .linarith only[bad,height,pos,t0,t10,t16,t2,t25,t26,t30,t4]
     .linarith only[bad,pos,t0,t10,t12,t15,t2,t30,t9,zz1]
     .linarith only[bad,height,pos,t0,t10,t13,t16,t2,t24,t28,t30,t4,t7,t8]
     .linarith only[bad,height,pos,t0,t10,t13,t2,t25,t30,t4,t9]
private theorem edgeRate9x873c3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=16) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) :
  0<=edgeRate9x873.value i v k r e g c x D+31*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have hg:0<g:=by clear * - t13 height; omega
 suffices answer:0<=1716*r-1716*e-1011*g+1495*i-2100*v+674*D+506*c+123*x+31*fund by
  simp only[EdgeRate70.value,edgeRate9x873,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(1716*r-1716*e-1011*g+1495*i-2100*v+674*D+506*c+123*x+31*fund):=by clear * - hn;omega
 obtain zz0|zz0:=lt_or_ge ((r-e)/2) (22:ℤ)
 .obtain t18|t18|t18|t18:=t18
  .linarith only[height,t1,t12,t18,t2,t24,t25,t4,t8,zz0]
  .linarith only[bad,floor,height,t1,t10,t13,t18,t2,t24,t25,t4,t7,t8,t9]
  .linarith only[height,t1,t12,t13,t18,t2,t24,t4,t7,t8,zz0]
  .linarith only[bad,floor,height,t1,t10,t11,t16,t18,t2,t24,t25,t4,t8,t9]
 .obtain zz1|zz1:=lt_or_ge ((r-e)/2) (23:ℤ)
  .obtain t15|t15:=t15
   .linarith only[height,t1,t12,t15,t2,t24,t25,t4,t8,zz1]
   .obtain t27|t27:=t27
    .linarith only[bad,height,pos,t0,t10,t11,t12,t15,t16,t27,zz0]
    .obtain t18|t18|t18|t18:=t18
     .linarith only[height,t15,t18]
     .linarith only[bad,floor,height,t1,t10,t13,t18,t2,t24,t25,t4,t7,t8,t9]
     .linarith only[bad,height,pos,t10,t11,t12,t13,t16,t18,t2,t24,t27,t4,t7,zz1]
     .linarith only[bad,floor,height,t1,t10,t11,t15,t18,t2,t24,t25,t4,t8,t9]
  .obtain t15|t15:=t15
   .linarith only[bad,height,pos,t0,t1,t10,t11,t15,t16,t24,t25,t4,t8]
   .linarith only[bad,height,pos,t0,t10,t11,t12,t15,t16,t2,zz1]
theorem edgeRate9x873good (height:h=16) : edgeRate9x873.Good72 31 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact edgeRate9x873c0 base cur height pos floor
 .exact edgeRate9x873c1 base cur height pos floor
 .exact edgeRate9x873c2 base cur height pos floor
 .exact edgeRate9x873c3 base cur height pos floor
end
theorem extra9x873 {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=64 /\ 14336<=y)):EdgeHyp9x873 x db dp fund:=by
 have heq:=row.1
 have hh:=ac.hh
 have yd:=ac.yd
 have fee:=Int.cast_le (R:=ℚ).mpr ((ac.extra75 heq).2)
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 edgeRate9x873 31 (edgeRate9x873good (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,edgeRate9x873] at pay
 have cap75:=Int.cast_le (R:=ℚ).mpr pay
 have dh75:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
 push_cast at cap75 dh75 fee
 unfold EdgeHyp9x873
 unfold yDegree at ie ic bcap yd ⊢
 linarith only[ii,iv,ik,ir,ie,ig,ic,cap75,dh75,bcap,fee,yd,refund]
theorem uB8j {x:ℕ->ℚ} {h H y m:ℤ} {db dp τ:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=16)) (wind78:EdgeWind4 x db dp fund):up6 x db dp fund τ:=by
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyC (uB9K (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyC] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -4 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 32<=y by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr mass
 push_cast at cash ds low fee
 left;refine ⟨wind78,?_⟩;refine ⟨extra9x1228 ac row,extra9x1352 ac row,?_, ?_⟩
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 ux7 0 (uB74 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ux7] at pay
  have cap73:=Int.cast_le (R:=ℚ).mpr pay
  have dh73:=Int.cast_le (R:=ℚ).mpr (show d<= -4 by omega)
  push_cast at cap73 dh73
  unfold yDegree at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap73,dh73,bcap,fee,yd,refund]
 refine ⟨by linarith only[low,yd],?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
theorem uB8q {x:ℕ->ℚ} {h H y m:ℤ} {db dp τ:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=32 /\ y<=18560 /\ 3*m<=17408+1*y)) (wind78:EdgeWind8 x db dp fund):up6 x db dp fund τ:=by
 have ext74:=uCCV ac row
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yh,uhy⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyD (uB9R (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyD] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -8 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 64<=y by omega)
 have high:=Int.cast_le (R:=ℚ).mpr (show y<=18560 by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at cash ds low fee high
 right;left;refine ⟨wind78,?_⟩;refine ⟨?_,?_⟩
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75F1057 0 (Q75F1057good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,Q75F1057] at pay
  have cv76:=Int.cast_le (R:=ℚ).mpr pay
  have dh76:=Int.cast_le (R:=ℚ).mpr (show d<= -8 by omega)
  push_cast at cv76 dh76
  linarith only[ii,iv,ik,ir,ie,ig,ic,cv76,dh76,bcap,yd,refund,fee]
 refine ⟨?_,?_⟩
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75E1150 105 (Q75E1150good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,Q75E1150] at pay
  have cv75:=Int.cast_le (R:=ℚ).mpr pay
  have dh75:=Int.cast_le (R:=ℚ).mpr (show d<= -8 by omega)
  push_cast at cv75 dh75
  linarith only[ii,iv,ik,ir,ie,ig,ic,cv75,dh75,bcap,fee,yd,refund]
 refine ⟨ext74,?_⟩;refine ⟨by linarith only[low,yd],by linarith only[high,yd],?_,?_,?_,?_,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uxp (uBUT (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uxp] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -8 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 64<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=18560 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvF (uApZ (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvF] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -8 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 64<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=18560 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uxo (uBUS (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uxo] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -8 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 64<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=18560 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvG (uApa (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvG] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -8 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 64<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=18560 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
theorem uB8r {x:ℕ->ℚ} {h H y m:ℤ} {db dp τ:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=32 /\ 18624<=y)) (wind78:EdgeWind8 x db dp fund):up6 x db dp fund τ:=by
 have ext74:=uCCb ac row
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyK (uB9S (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyK] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -8 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 18624<=y by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr mass
 push_cast at cash ds low fee
 right;right;left;refine ⟨wind78,?_⟩;refine ⟨?_,?_⟩
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75F1095 0 (Q75F1095good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,Q75F1095] at pay
  have cv76:=Int.cast_le (R:=ℚ).mpr pay
  have dh76:=Int.cast_le (R:=ℚ).mpr (show d<= -8 by omega)
  push_cast at cv76 dh76
  linarith only[ii,iv,ik,ir,ie,ig,ic,cv76,dh76,bcap,yd,refund,fee]
 refine ⟨?_,?_⟩
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75E1188 17740 (Q75E1188good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,Q75E1188] at pay
  have cv75:=Int.cast_le (R:=ℚ).mpr pay
  have dh75:=Int.cast_le (R:=ℚ).mpr (show d<= -8 by omega)
  push_cast at cv75 dh75
  linarith only[ii,iv,ik,ir,ie,ig,ic,cv75,dh75,bcap,fee,yd,refund]
 refine ⟨ext74,?_⟩;refine ⟨by linarith only[low,yd],?_,?_,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvF (uApZ (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvF] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -8 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 18624<=y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvG (uApa (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvG] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -8 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 18624<=y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
theorem uB8s {x:ℕ->ℚ} {h H y m:ℤ} {db dp τ:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=64 /\ y<=2560)) (wind78:EdgeWind15 x db dp fund):up6 x db dp fund τ:=by
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yh⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyL (uB9T (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyL] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 128<=y by omega)
 have high:=Int.cast_le (R:=ℚ).mpr (show y<=2560 by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr mass
 push_cast at cash ds low fee high
 right;right;right;left;refine ⟨wind78,?_⟩;refine ⟨?_,?_⟩
 .have sharper:=ac.extra75 (by omega)
  have tip:=Int.cast_le (R:=ℚ).mpr (show 20*m<=40+11*y by omega)
  push_cast at tip
  obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75E1089 0 (Q75E1089good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,Q75E1089] at pay
  have cv75:=Int.cast_le (R:=ℚ).mpr pay
  have dh75:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  push_cast at cv75 dh75
  linarith only[ii,iv,ik,ir,ie,ig,ic,cv75,dh75,bcap,fee,yd,refund,tip]
 refine ⟨by linarith only[low,yd],by linarith only[high,yd],?_,?_,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due ur1 (uAR5 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ur1] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 128<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=2560 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due ur2 (uAR6 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ur2] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 128<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=2560 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgePart0x70
section ProofsTEdgePart3x70
set_option maxHeartbeats 3700000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
set_option maxHeartbeats 5300000
section
def edgeRate9x1079 : EdgeRate70 :=⟨8,932,-927,-566,542,-1813,378,1959,289,90⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem edgeRate9x1079c0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (act:0<g -> i<=e) (height:h=128) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) :
  0<=edgeRate9x1079.value i v k r e g c x D+17*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have hg:¬0<g:=by clear * - t13 height; omega
 suffices answer:0<=8*k+932*r-927*e-566*g+542*i-1813*v+378*D+289*c+90*x+17*fund by
  simp only[EdgeRate70.value,edgeRate9x1079,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(8*k+932*r-927*e-566*g+542*i-1813*v+378*D+289*c+90*x+17*fund):=by clear * - hn;omega
 obtain zz0|zz0:=lt_or_ge ((r-e)/2) (0:ℤ)
 .linarith only[t12,t4,t5,zz0]
 .obtain zz1|zz1:=lt_or_ge ((r-e)/2) (1:ℤ)
  .obtain t16|t16:=t16
   .obtain t15|t15:=t15
    .obtain t22|t22|t22:=t22
     .linarith only[bad,pos,t0,t10,t12,t13,t15,t16,t22,t5,t7,t9,zz0]
     .linarith only[height,t1,t12,t15,t2,t22,t4,t6,zz1]
     .obtain t20|t20|t20|t20:=t20
      .linarith only[bad,pos,t0,t10,t12,t13,t15,t16,t20,t5,t7,t9,zz0]
      .linarith only[height,t1,t12,t15,t2,t20,t4,t6,zz1]
      .linarith only[bad,floor,height,t10,t11,t12,t13,t14,t16,t2,t20,t4,t9,zz0]
      .linarith only[bad,floor,height,t11,t12,t13,t14,t16,t2,t20,t22,t4,t9,zz0]
    .obtain t22|t22|t22:=t22
     .linarith only[bad,pos,t0,t10,t12,t13,t16,t22,t3,t6,t9,zz0]
     .linarith only[height,t12,t15,t22,t4,zz1]
     .obtain t20|t20|t20|t20:=t20
      .linarith only[bad,floor,height,pos,t0,t10,t12,t13,t16,t20,t22,t3,t5,t7,t9,zz0]
      .linarith only[height,t12,t15,t20,t4,zz1]
      .linarith only[bad,floor,height,t10,t11,t12,t13,t14,t16,t2,t20,t4,t9,zz0]
      .linarith only[bad,floor,height,t11,t12,t13,t14,t16,t2,t20,t22,t4,t9,zz0]
   .linarith only[t12,t16,t4,zz1]
  .obtain t15|t15:=t15
   .obtain t22|t22|t22:=t22
    .linarith only[bad,pos,t0,t10,t12,t13,t2,t22,t3,t6,t9,zz1]
    .linarith only[bad,height,pos,t0,t10,t11,t13,t15,t2,t22,t4,t6,t9]
    .obtain t20|t20|t20|t20:=t20
     .linarith only[bad,height,pos,t0,t10,t12,t13,t14,t2,t20,t22,t3,t9,zz1]
     .linarith only[height,t20,t22]
     .linarith only[bad,floor,height,t0,t10,t11,t12,t13,t14,t2,t20,t4,t9,zz1]
     .linarith only[bad,floor,height,t0,t11,t12,t13,t14,t2,t20,t22,t4,t9,zz1]
   .obtain t22|t22|t22:=t22
    .linarith only[bad,pos,t0,t10,t12,t13,t2,t22,t3,t6,t9,zz1]
    .linarith only[bad,height,pos,t0,t10,t11,t13,t15,t2,t22,t4,t7,t9]
    .obtain t20|t20|t20|t20:=t20
     .linarith only[bad,floor,height,t0,t10,t12,t13,t2,t20,t22,t3,t7,t9,zz1]
     .linarith only[bad,height,pos,t0,t10,t11,t13,t15,t2,t20,t4,t7,t9]
     .linarith only[bad,floor,height,t0,t10,t11,t12,t13,t14,t2,t20,t4,t9,zz1]
     .linarith only[bad,floor,height,t0,t11,t12,t13,t14,t2,t20,t22,t4,t9,zz1]
private theorem edgeRate9x1079c1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (act:0<g -> i<=e) (height:h=128) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) :
  0<=edgeRate9x1079.value i v k r e g c x D+17*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have hg:0<g:=by clear * - t13 height; omega
 have gi:=act hg
 suffices answer:0<=8*k+932*r-927*e-566*g+542*i-1813*v+378*D+1959*e+289*c+90*x+17*fund by
  simp only[EdgeRate70.value,edgeRate9x1079,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(8*k+932*r-927*e-566*g+542*i-1813*v+378*D+1959*e+289*c+90*x+17*fund):=by clear * - hn;omega
 linarith only[bad,height,pos,t0,t10,t11,t13,t2,t24,t3,t6,t9]
private theorem edgeRate9x1079c2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (act:0<g -> i<=e) (height:h=128) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) :
  0<=edgeRate9x1079.value i v k r e g c x D+17*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have hg:0<g:=by clear * - t13 height; omega
 have gi:=act hg
 suffices answer:0<=8*k+932*r-927*e-566*g+542*i-1813*v+378*D+1959*e+289*c+90*x+17*fund by
  simp only[EdgeRate70.value,edgeRate9x1079,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(8*k+932*r-927*e-566*g+542*i-1813*v+378*D+1959*e+289*c+90*x+17*fund):=by clear * - hn;omega
 obtain t17|t17|t17:=t17
 .linarith only[bad,height,pos,t0,t10,t14,t16,t17,t2,t24,t25,t5,t7]
 .obtain t15|t15:=t15
  .linarith only[height,t15,t17]
  .obtain t30|t30|t30|t30:=t30
   .linarith only[height,t17,t30]
   .obtain t27|t27:=t27
    .linarith only[bad,height,pos,t0,t10,t14,t17,t24,t27,t30,t5,t7,t9]
    .linarith only[bad,height,pos,t0,t10,t14,t17,t2,t24,t27,t30,t7,t9]
   .linarith only[bad,height,pos,t0,t10,t13,t14,t2,t24,t25,t30,t7,t8,t9]
   .linarith only[bad,height,pos,t0,t10,t13,t14,t2,t24,t25,t30,t7,t9]
 .linarith only[bad,height,pos,t0,t10,t13,t14,t17,t2,t24,t25,t5,t7]
private theorem edgeRate9x1079c3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (act:0<g -> i<=e) (height:h=128) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) :
  0<=edgeRate9x1079.value i v k r e g c x D+17*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have hg:0<g:=by clear * - t13 height; omega
 have gi:=act hg
 suffices answer:0<=8*k+932*r-927*e-566*g+542*i-1813*v+378*D+1959*e+289*c+90*x+17*fund by
  simp only[EdgeRate70.value,edgeRate9x1079,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(8*k+932*r-927*e-566*g+542*i-1813*v+378*D+1959*e+289*c+90*x+17*fund):=by clear * - hn;omega
 obtain zz0|zz0:=lt_or_ge ((r-e)/2) (180:ℤ)
 .obtain zz1|zz1:=lt_or_ge e (1:ℤ)
  .obtain t18|t18|t18|t18:=t18
   .linarith only[gi,height,t1,t12,t18,t24,t25,t8,zz0,zz1]
   .linarith only[bad,floor,height,t1,t10,t13,t18,t2,t24,t25,t3,t7,t8,t9]
   .linarith only[gi,height,t1,t12,t13,t18,t24,t7,t8,zz0,zz1]
   .linarith only[bad,floor,height,t1,t10,t11,t18,t2,t24,t25,t3,t7,t8,t9]
  .obtain zz2|zz2:=lt_or_ge ((r-e)/2) (179:ℤ)
   .obtain t18|t18|t18|t18:=t18
    .linarith only[height,t1,t12,t18,t2,t24,t25,t4,t8,zz2]
    .linarith only[bad,floor,height,pos,t0,t10,t13,t18,t2,t24,t25,t7,t8,t9,zz1]
    .linarith only[height,t1,t12,t13,t18,t2,t24,t4,t7,t8,zz2]
    .linarith only[bad,floor,height,t1,t10,t11,t18,t2,t24,t25,t7,t8,t9,zz1]
   .obtain zz3|zz3:=lt_or_ge i (1:ℤ)
    .obtain t15|t15:=t15
     .linarith only[height,t1,t12,t15,t24,t25,t4,t8,zz0,zz3]
     .obtain t27|t27:=t27
      .linarith only[bad,height,pos,t0,t10,t11,t12,t15,t16,t24,t27,t7,t8,zz1,zz2]
      .obtain t18|t18|t18|t18:=t18
       .linarith only[bad,floor,height,t0,t10,t11,t16,t18,t2,t24,t25,t27,t6,zz1]
       .linarith only[bad,height,pos,t0,t10,t12,t15,t16,t18,t2,t24,t27,t7,zz1,zz2]
       .linarith only[bad,height,pos,t10,t11,t12,t13,t16,t18,t24,t27,t4,t7,zz0,zz3]
       .linarith only[bad,floor,height,pos,t0,t10,t11,t12,t13,t15,t16,t18,t2,t24,t25,t27,t7,zz1,zz2]
    .obtain t15|t15:=t15
     .linarith only[height,t1,t12,t15,t2,t24,t25,t4,t8,zz0]
     .linarith only[bad,height,pos,t10,t11,t12,t15,t16,t2,t24,t7,t8,zz1,zz2,zz3]
 .obtain t15|t15:=t15
  .linarith only[bad,height,pos,t0,t1,t10,t11,t14,t15,t16,t24,t25,t7,t8]
  .linarith only[bad,height,pos,t0,t1,t10,t11,t12,t14,t15,t16,t24,t7,t8,zz0]
theorem edgeRate9x1079good (height:h=128) : edgeRate9x1079.GoodG9 17 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts act fund pos floor _cash9
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact edgeRate9x1079c0 base cur act height pos floor
 .exact edgeRate9x1079c1 base cur act height pos floor
 .exact edgeRate9x1079c2 base cur act height pos floor
 .exact edgeRate9x1079c3 base cur act height pos floor
end
theorem extra9x1079 {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=512 /\ 1024<=y /\ y<=3072 /\ 8*m<=y-1016)):EdgeHyp9x1079 x db dp fund:=by
 have heq:=row.1
 have hh:=ac.hh
 have yd:=ac.yd
 have fee:=Int.cast_le (R:=ℚ).mpr (row.2.2.2)
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,_,dn,bcap,refund,pay⟩:=
    ac.dueG9 edgeRate9x1079 17 (edgeRate9x1079good (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,edgeRate9x1079] at pay
 have cap75:=Int.cast_le (R:=ℚ).mpr pay
 have dh75:=Int.cast_le (R:=ℚ).mpr (show d<= -128 by omega)
 push_cast at cap75 dh75 fee
 unfold EdgeHyp9x1079
 unfold yDegree at ie ic bcap yd ⊢
 linarith only[ii,iv,ik,ir,ie,ig,ic,cap75,dh75,bcap,fee,yd,refund]
theorem uB8m {x:ℕ->ℚ} {h H y m:ℤ} {db dp τ:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=512 /\ 1024<=y /\ y<=3072 /\ 8*m<=y-1016)) (wind78:EdgeWind128 x db dp fund):up6 x db dp fund τ:=by
 have x9e1079:=extra9x1079 ac row
 have ext74:=uCCY ac row
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,uhy⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyG (uB9N (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyG] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -128 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 1024<=y by omega)
 have high:=Int.cast_le (R:=ℚ).mpr (show y<=3072 by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at cash ds low fee high
 right;right;right;right;right;right;right;right;right;right;right;right;left;refine ⟨wind78,?_⟩;refine ⟨x9e1079,?_,?_⟩
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75F878 1378 (Q75F878good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,Q75F878] at pay
  have cv76:=Int.cast_le (R:=ℚ).mpr pay
  have dh76:=Int.cast_le (R:=ℚ).mpr (show d<= -128 by omega)
  push_cast at cv76 dh76
  linarith only[ii,iv,ik,ir,ie,ig,ic,cv76,dh76,bcap,yd,refund,fee]
 refine ⟨?_,?_⟩
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75E850 138 (Q75E850good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,Q75E850] at pay
  have cv75:=Int.cast_le (R:=ℚ).mpr pay
  have dh75:=Int.cast_le (R:=ℚ).mpr (show d<= -128 by omega)
  push_cast at cv75 dh75
  linarith only[ii,iv,ik,ir,ie,ig,ic,cv75,dh75,bcap,fee,yd,refund]
 refine ⟨ext74,?_⟩;refine ⟨?_, ?_⟩
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 ux9 1 (uB8I (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ux9] at pay
  have cap73:=Int.cast_le (R:=ℚ).mpr pay
  have dh73:=Int.cast_le (R:=ℚ).mpr (show d<= -128 by omega)
  push_cast at cap73 dh73
  unfold yDegree at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap73,dh73,bcap,fee,yd,refund]
 refine ⟨⟨by linarith only[low,yd],by linarith only[high,yd],?_,?_,?_,?_⟩,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvD (uApX (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvD] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -128 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 1024<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=3072 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uxj (uBUN (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uxj] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -128 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 1024<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=3072 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvE (uApY (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvE] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -128 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 1024<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=3072 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uyT 1 (uB9j (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uyT] at pay
  have cap72:=Int.cast_le (R:=ℚ).mpr pay
  have dh72:=Int.cast_le (R:=ℚ).mpr (show d<= -128 by omega)
  push_cast at cap72 dh72
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap72,dh72,bcap,fee,yd,refund]
set_option maxHeartbeats 7300000
section
def edgeRate9x1119 : EdgeRate70 :=⟨0,911,-905,-546,793,-1772,364,0,273,33⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem edgeRate9x1119c0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (act:0<g -> i<=e) (cash9:g=0 -> 20*k+10*w-30*r-60-46*i<=fund) (height:h=128) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) :
  0<=edgeRate9x1119.value i v k r e g c x D+12*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have hg:¬0<g:=by clear * - t13 height; omega
 have zero9:=cash9 (by clear * - t13;omega)
 suffices answer:0<=911*r-905*e-546*g+793*i-1772*v+364*D+273*c+33*x+12*fund by
  simp only[EdgeRate70.value,edgeRate9x1119,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(911*r-905*e-546*g+793*i-1772*v+364*D+273*c+33*x+12*fund):=by clear * - hn;omega
 obtain zz0|zz0:=lt_or_ge ((r-e)/2) (0:ℤ)
 .linarith only[t12,t4,t5,zz0]
 .obtain zz1|zz1:=lt_or_ge ((r-e)/2) (1:ℤ)
  .obtain t16|t16:=t16
   .obtain t15|t15:=t15
    .obtain t22|t22|t22:=t22
     .linarith only[bad,pos,t0,t10,t12,t13,t16,t22,t5,t9,zz0]
     .linarith only[height,t1,t12,t15,t2,t22,t4,t6,zz1]
     .obtain t20|t20|t20|t20:=t20
      .linarith only[bad,pos,t0,t10,t12,t13,t16,t20,t5,t9,zz0]
      .linarith only[height,t20,t22]
      .linarith only[bad,height,t0,t10,t11,t12,t13,t14,t16,t20,t4,t9,zero9,zz0]
      .linarith only[bad,height,t0,t11,t12,t13,t14,t16,t20,t22,t4,t9,zero9,zz0]
    .obtain t22|t22|t22:=t22
     .linarith only[bad,pos,t0,t10,t12,t13,t16,t22,t5,t9,zz0]
     .linarith only[height,t12,t15,t22,t4,zz1]
     .obtain t20|t20|t20|t20:=t20
      .linarith only[bad,pos,t0,t10,t12,t13,t16,t20,t5,t9,zz0]
      .linarith only[height,t20,t22]
      .linarith only[bad,height,t0,t10,t11,t12,t13,t14,t16,t20,t4,t9,zero9,zz0]
      .linarith only[bad,height,t0,t11,t12,t13,t14,t16,t20,t22,t4,t9,zero9,zz0]
   .linarith only[t12,t16,t4,zz1]
  .obtain t16|t16:=t16
   .obtain t15|t15:=t15
    .obtain t22|t22|t22:=t22
     .linarith only[bad,pos,t0,t10,t12,t13,t16,t22,t3,t9,zz1]
     .linarith only[bad,floor,height,t10,t11,t13,t15,t16,t2,t22,t4,t6,t9]
     .obtain t20|t20|t20|t20:=t20
      .linarith only[bad,pos,t0,t10,t12,t13,t16,t20,t3,t9,zz1]
      .linarith only[bad,floor,height,t10,t11,t13,t15,t16,t2,t20,t4,t6,t9]
      .linarith only[bad,height,t0,t10,t11,t12,t13,t14,t16,t20,t4,t9,zero9,zz1]
      .linarith only[bad,height,t0,t11,t12,t13,t14,t16,t20,t22,t4,t9,zero9,zz1]
    .obtain t22|t22|t22:=t22
     .linarith only[bad,pos,t0,t10,t12,t13,t16,t22,t3,t9,zz1]
     .linarith only[bad,height,t0,t10,t11,t13,t15,t16,t22,t4,t6,t9,zero9]
     .obtain t20|t20|t20|t20:=t20
      .linarith only[bad,pos,t0,t10,t12,t13,t16,t20,t3,t9,zz1]
      .linarith only[bad,floor,height,t0,t10,t11,t12,t13,t2,t20,t22,t3,t4,t7,t9,zz1]
      .linarith only[bad,height,t0,t10,t11,t12,t13,t14,t16,t20,t4,t9,zero9,zz1]
      .linarith only[bad,height,t0,t11,t12,t13,t14,t16,t20,t22,t4,t9,zero9,zz1]
   .obtain t15|t15:=t15
    .obtain t22|t22|t22:=t22
     .linarith only[bad,pos,t0,t10,t12,t13,t16,t2,t22,t9,zz1]
     .linarith only[bad,floor,height,pos,t10,t11,t13,t15,t2,t22,t4,t6,t7,t9]
     .obtain t20|t20|t20|t20:=t20
      .linarith only[bad,pos,t0,t10,t12,t13,t16,t2,t20,t9,zz1]
      .linarith only[bad,floor,height,t0,t10,t11,t12,t13,t2,t20,t22,t3,t4,t7,t9,zz1]
      .linarith only[bad,height,t0,t10,t11,t12,t13,t16,t2,t20,t4,t9,zero9,zz1]
      .linarith only[bad,height,t0,t11,t12,t13,t16,t2,t20,t22,t4,t9,zero9,zz1]
    .obtain t22|t22|t22:=t22
     .linarith only[bad,pos,t0,t10,t12,t13,t16,t2,t22,t9,zz1]
     .linarith only[bad,height,t0,t10,t11,t13,t15,t2,t22,t4,t6,t9,zero9]
     .obtain t20|t20|t20|t20:=t20
      .linarith only[bad,pos,t0,t10,t12,t13,t16,t2,t20,t9,zz1]
      .linarith only[bad,floor,height,t0,t10,t11,t12,t13,t2,t20,t22,t3,t4,t7,t9,zz1]
      .linarith only[bad,height,t0,t10,t11,t12,t13,t16,t2,t20,t4,t9,zero9,zz1]
      .linarith only[bad,height,t0,t11,t12,t13,t16,t2,t20,t22,t4,t9,zero9,zz1]
private theorem edgeRate9x1119c1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (act:0<g -> i<=e) (cash9:g=0 -> 20*k+10*w-30*r-60-46*i<=fund) (height:h=128) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) :
  0<=edgeRate9x1119.value i v k r e g c x D+12*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have hg:0<g:=by clear * - t13 height; omega
 have gi:=act hg
 suffices answer:0<=911*r-905*e-546*g+793*i-1772*v+364*D+273*c+33*x+12*fund by
  simp only[EdgeRate70.value,edgeRate9x1119,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(911*r-905*e-546*g+793*i-1772*v+364*D+273*c+33*x+12*fund):=by clear * - hn;omega
 linarith only[bad,height,pos,t0,t10,t11,t13,t2,t24,t4,t9]
private theorem edgeRate9x1119c2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (act:0<g -> i<=e) (cash9:g=0 -> 20*k+10*w-30*r-60-46*i<=fund) (height:h=128) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) :
  0<=edgeRate9x1119.value i v k r e g c x D+12*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have hg:0<g:=by clear * - t13 height; omega
 have gi:=act hg
 suffices answer:0<=911*r-905*e-546*g+793*i-1772*v+364*D+273*c+33*x+12*fund by
  simp only[EdgeRate70.value,edgeRate9x1119,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(911*r-905*e-546*g+793*i-1772*v+364*D+273*c+33*x+12*fund):=by clear * - hn;omega
 obtain zz0|zz0:=lt_or_ge ((r-e)/2) (0:ℤ)
 .linarith only[t12,t4,t5,zz0]
 .obtain zz1|zz1:=lt_or_ge ((r-e)/2) (1:ℤ)
  .obtain t26|t26:=t26
   .obtain t27|t27:=t27
    .obtain t17|t17|t17:=t17
     .linarith only[bad,pos,t0,t10,t12,t16,t17,t26,t27,t3,zz0]
     .obtain t30|t30|t30|t30:=t30
      .linarith only[height,t17,t30]
      .linarith only[bad,pos,t0,t10,t12,t16,t17,t27,t3,t30,zz0]
      .linarith only[height,t1,t12,t13,t2,t24,t30,t4,t7,t8,zz1]
      .linarith only[height,t1,t12,t13,t2,t30,t4,zz1]
     .linarith only[bad,height,pos,t0,t10,t12,t13,t17,t26,t27,t3,zz0]
    .linarith only[t12,t27,t4,zz1]
   .linarith only[height,t1,t12,t2,t26,t4,zz1]
  .obtain t26|t26:=t26
   .obtain t17|t17|t17:=t17
    .linarith only[bad,pos,t0,t10,t12,t14,t16,t17,t2,t26,zz1]
    .obtain t30|t30|t30|t30:=t30
     .linarith only[height,t17,t30]
     .linarith only[bad,pos,t0,t1,t10,t12,t14,t17,t2,t30,t9,zz1]
     .linarith only[bad,height,pos,t0,t10,t13,t2,t24,t28,t30,t4,t7,t8,t9]
     .linarith only[bad,height,pos,t0,t10,t13,t2,t26,t30,t4,t9]
    .linarith only[bad,height,pos,t0,t10,t12,t13,t14,t17,t2,t26,zz1]
   .obtain t30|t30|t30|t30:=t30
    .linarith only[bad,height,pos,t0,t10,t16,t2,t25,t26,t30,t4]
    .linarith only[bad,height,pos,t0,t10,t16,t2,t25,t26,t30,t4]
    .linarith only[bad,height,pos,t0,t10,t13,t2,t24,t28,t30,t4,t7,t8,t9]
    .linarith only[bad,height,pos,t0,t10,t13,t2,t25,t30,t4,t9]
private theorem edgeRate9x1119c3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (act:0<g -> i<=e) (cash9:g=0 -> 20*k+10*w-30*r-60-46*i<=fund) (height:h=128) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) :
  0<=edgeRate9x1119.value i v k r e g c x D+12*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have hg:0<g:=by clear * - t13 height; omega
 have gi:=act hg
 suffices answer:0<=911*r-905*e-546*g+793*i-1772*v+364*D+273*c+33*x+12*fund by
  simp only[EdgeRate70.value,edgeRate9x1119,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(911*r-905*e-546*g+793*i-1772*v+364*D+273*c+33*x+12*fund):=by clear * - hn;omega
 obtain zz0|zz0:=lt_or_ge ((r-e)/2) (179:ℤ)
 .obtain t18|t18|t18|t18:=t18
  .linarith only[height,t1,t12,t18,t2,t24,t25,t4,t8,zz0]
  .linarith only[bad,floor,height,t0,t10,t13,t18,t2,t24,t25,t4,t7,t8,t9]
  .linarith only[height,t1,t12,t13,t18,t2,t24,t4,t7,t8,zz0]
  .linarith only[bad,floor,height,t0,t10,t11,t18,t2,t24,t25,t4,t7,t8,t9]
 .obtain zz1|zz1:=lt_or_ge e (1:ℤ)
  .obtain t18|t18|t18|t18:=t18
   .linarith only[bad,floor,height,t0,t10,t11,t14,t16,t18,t24,t25,t6,t8,zz1]
   .linarith only[bad,height,pos,t0,t10,t13,t14,t18,t24,t25,t4,t8,t9,zz1]
   .linarith only[bad,height,pos,t0,t10,t11,t13,t14,t18,t24,t7,t8,t9,zz1]
   .linarith only[bad,floor,height,t0,t10,t11,t12,t14,t16,t18,t24,t25,t8,zz0,zz1]
  .obtain zz2|zz2:=lt_or_ge i (1:ℤ)
   .obtain zz3|zz3:=lt_or_ge ((r-e)/2) (180:ℤ)
    .obtain t15|t15:=t15
     .linarith only[height,t1,t12,t15,t24,t25,t4,t8,zz2,zz3]
     .obtain t27|t27:=t27
      .linarith only[bad,height,pos,t0,t10,t11,t12,t15,t16,t27,zz0,zz1]
      .obtain t18|t18|t18|t18:=t18
       .linarith only[height,t15,t18]
       .linarith only[bad,height,pos,t0,t10,t12,t15,t16,t18,t2,zz0,zz1]
       .linarith only[bad,height,pos,t10,t11,t12,t13,t16,t18,t24,t27,t4,t7,zz2,zz3]
       .linarith only[bad,floor,height,t0,t10,t11,t13,t16,t18,t2,t24,t25,t27,t4]
    .obtain t15|t15:=t15
     .linarith only[bad,height,pos,t0,t10,t11,t15,t16,t2,t24,t25,t4,t8]
     .linarith only[bad,height,pos,t0,t10,t11,t12,t15,t16,t2,zz1,zz3]
   .obtain t15|t15:=t15
    .linarith only[bad,floor,height,t10,t11,t15,t16,t2,t24,t25,t4,t6,t8,zz2]
    .linarith only[bad,height,pos,t10,t11,t12,t15,t2,t9,zz0,zz1,zz2]
theorem edgeRate9x1119good (height:h=128) : edgeRate9x1119.GoodG9 12 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts act fund pos floor cash9
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact edgeRate9x1119c0 base cur act cash9 height pos floor
 .exact edgeRate9x1119c1 base cur act cash9 height pos floor
 .exact edgeRate9x1119c2 base cur act cash9 height pos floor
 .exact edgeRate9x1119c3 base cur act cash9 height pos floor
end
theorem extra9x1119 {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=512 /\ 4096<=y)):EdgeHyp9x1119 x db dp fund:=by
 have heq:=row.1
 have hh:=ac.hh
 have yd:=ac.yd
 have fee:=Int.cast_le (R:=ℚ).mpr (ac.mass)
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,charge9,dn,bcap,refund,pay⟩:=
    ac.dueG9 edgeRate9x1119 12 (edgeRate9x1119good (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,edgeRate9x1119] at pay
 have cap75:=Int.cast_le (R:=ℚ).mpr pay
 have dh75:=Int.cast_le (R:=ℚ).mpr (show d<= -128 by omega)
 push_cast at cap75 dh75 fee
 unfold EdgeHyp9x1119
 have hq: (h:ℚ)=128:=by exact_mod_cast (show h=128 by omega)
 unfold yDegree at ie ic charge9 bcap yd ⊢
 linarith only[ii,iv,ik,ir,ie,ig,ic,cap75,dh75,bcap,fee,yd,refund,charge9,hq]
theorem uB8n {x:ℕ->ℚ} {h H y m:ℤ} {db dp τ:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=512 /\ 4096<=y)) (wind78:EdgeWind64 x db dp fund):up6 x db dp fund τ:=by
 have x9e1119:=extra9x1119 ac row
 have ext74:=uCCZ ac row
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyH (uB9O (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyH] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -128 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 4096<=y by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr mass
 push_cast at cash ds low fee
 right;right;right;right;right;right;right;right;right;right;right;right;right;left;refine ⟨wind78,?_⟩;refine ⟨x9e1119,?_,?_⟩
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75E887 13826 (Q75E887good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,Q75E887] at pay
  have cv75:=Int.cast_le (R:=ℚ).mpr pay
  have dh75:=Int.cast_le (R:=ℚ).mpr (show d<= -128 by omega)
  push_cast at cv75 dh75
  linarith only[ii,iv,ik,ir,ie,ig,ic,cv75,dh75,bcap,fee,yd,refund]
 refine ⟨ext74,?_⟩;refine ⟨⟨by linarith only[low,yd],?_,?_,?_⟩,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvD (uApX (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvD] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -128 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 4096<=y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvE (uApY (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvE] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -128 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 4096<=y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uyU 2 (uB9o (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uyU] at pay
  have cap72:=Int.cast_le (R:=ℚ).mpr pay
  have dh72:=Int.cast_le (R:=ℚ).mpr (show d<= -128 by omega)
  push_cast at cap72 dh72
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap72,dh72,bcap,fee,yd,refund]
set_option maxHeartbeats 7200000
section
def edgeRate9x1160 : EdgeRate70 :=⟨0,599,-599,-360,532,-1198,240,1196,180,21⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem edgeRate9x1160c0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (act:0<g -> i<=e) (cash9:g=0 -> 20*k+10*w-30*r-60-46*i<=fund) (height:h=256) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) :
  0<=edgeRate9x1160.value i v k r e g c x D+8*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have hg:¬0<g:=by clear * - t13 height; omega
 have zero9:=cash9 (by clear * - t13;omega)
 suffices answer:0<=599*r-599*e-360*g+532*i-1198*v+240*D+180*c+21*x+8*fund by
  simp only[EdgeRate70.value,edgeRate9x1160,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(599*r-599*e-360*g+532*i-1198*v+240*D+180*c+21*x+8*fund):=by clear * - hn;omega
 obtain zz0|zz0:=lt_or_ge ((r-e)/2) (0:ℤ)
 .linarith only[t12,t4,t5,zz0]
 .obtain zz1|zz1:=lt_or_ge ((r-e)/2) (1:ℤ)
  .obtain t16|t16:=t16
   .obtain t15|t15:=t15
    .obtain t22|t22|t22:=t22
     .linarith only[bad,pos,t0,t10,t12,t13,t16,t22,t9,zz0]
     .linarith only[height,t1,t12,t15,t2,t22,t4,t6,zz1]
     .obtain t20|t20|t20|t20:=t20
      .linarith only[bad,pos,t0,t10,t12,t13,t16,t20,t9,zz0]
      .linarith only[height,t20,t22]
      .linarith only[bad,height,t0,t10,t11,t12,t13,t14,t16,t20,t4,t9,zero9,zz0]
      .linarith only[bad,height,t0,t11,t12,t13,t14,t16,t20,t22,t4,t9,zero9,zz0]
    .obtain t22|t22|t22:=t22
     .linarith only[bad,pos,t0,t10,t12,t13,t16,t22,t9,zz0]
     .linarith only[height,t12,t15,t22,t4,zz1]
     .obtain t20|t20|t20|t20:=t20
      .linarith only[bad,pos,t0,t10,t12,t13,t16,t20,t9,zz0]
      .linarith only[height,t20,t22]
      .linarith only[bad,height,t0,t10,t11,t12,t13,t14,t16,t20,t4,t9,zero9,zz0]
      .linarith only[bad,height,t0,t11,t12,t13,t14,t16,t20,t22,t4,t9,zero9,zz0]
   .linarith only[t12,t16,t4,zz1]
  .obtain t15|t15:=t15
   .obtain t22|t22|t22:=t22
    .linarith only[bad,pos,t0,t10,t12,t13,t2,t22,t9,zz1]
    .linarith only[bad,height,pos,t0,t10,t11,t13,t15,t2,t22,t4,t6,t9]
    .obtain t20|t20|t20|t20:=t20
     .linarith only[bad,pos,t0,t10,t12,t13,t2,t20,t9,zz1]
     .linarith only[bad,height,pos,t0,t10,t11,t12,t13,t2,t20,t22,t3,t4,t9,zz1]
     .linarith only[bad,height,t0,t10,t11,t12,t13,t14,t2,t20,t4,t9,zero9,zz1]
     .linarith only[bad,height,t0,t11,t12,t13,t14,t2,t20,t22,t4,t9,zero9,zz1]
   .obtain t22|t22|t22:=t22
    .linarith only[bad,pos,t0,t10,t12,t13,t2,t22,t9,zz1]
    .linarith only[bad,height,t0,t10,t11,t13,t15,t2,t22,t4,t6,t9,zero9]
    .obtain t20|t20|t20|t20:=t20
     .linarith only[bad,pos,t0,t10,t12,t13,t2,t20,t9,zz1]
     .linarith only[bad,height,pos,t0,t10,t11,t12,t13,t2,t20,t22,t3,t4,t9,zz1]
     .linarith only[bad,height,t0,t10,t11,t12,t13,t14,t2,t20,t4,t9,zero9,zz1]
     .linarith only[bad,height,t0,t11,t12,t13,t14,t2,t20,t22,t4,t9,zero9,zz1]
private theorem edgeRate9x1160c1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (act:0<g -> i<=e) (cash9:g=0 -> 20*k+10*w-30*r-60-46*i<=fund) (height:h=256) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) :
  0<=edgeRate9x1160.value i v k r e g c x D+8*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have hg:0<g:=by clear * - t13 height; omega
 have gi:=act hg
 suffices answer:0<=599*r-599*e-360*g+532*i-1198*v+240*D+1196*e+180*c+21*x+8*fund by
  simp only[EdgeRate70.value,edgeRate9x1160,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(599*r-599*e-360*g+532*i-1198*v+240*D+1196*e+180*c+21*x+8*fund):=by clear * - hn;omega
 linarith only[bad,height,pos,t0,t10,t11,t13,t2,t24,t3,t9]
private theorem edgeRate9x1160c2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (act:0<g -> i<=e) (cash9:g=0 -> 20*k+10*w-30*r-60-46*i<=fund) (height:h=256) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) :
  0<=edgeRate9x1160.value i v k r e g c x D+8*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have hg:0<g:=by clear * - t13 height; omega
 have gi:=act hg
 suffices answer:0<=599*r-599*e-360*g+532*i-1198*v+240*D+1196*e+180*c+21*x+8*fund by
  simp only[EdgeRate70.value,edgeRate9x1160,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(599*r-599*e-360*g+532*i-1198*v+240*D+1196*e+180*c+21*x+8*fund):=by clear * - hn;omega
 obtain t27|t27:=t27
 .obtain t17|t17|t17:=t17
  .linarith only[bad,gi,pos,t0,t10,t16,t17,t25,t27,t5]
  .obtain t30|t30|t30|t30:=t30
   .linarith only[height,t17,t30]
   .linarith only[bad,pos,t0,t10,t14,t17,t27,t30,t5,t9]
   .linarith only[bad,height,pos,t0,t10,t13,t14,t16,t2,t24,t28,t30,t7,t8]
   .linarith only[bad,gi,height,pos,t0,t10,t13,t25,t27,t30,t9]
  .linarith only[bad,height,pos,t0,t10,t13,t14,t17,t25,t27,t5]
 .obtain t17|t17|t17:=t17
  .linarith only[bad,pos,t0,t10,t14,t16,t17,t2,t25,t27]
  .obtain t30|t30|t30|t30:=t30
   .linarith only[height,t17,t30]
   .linarith only[bad,pos,t0,t10,t14,t16,t17,t2,t27,t30]
   .linarith only[bad,height,pos,t0,t10,t13,t14,t16,t2,t24,t28,t30,t7,t8]
   .linarith only[bad,height,pos,t0,t10,t13,t14,t2,t25,t30,t9]
  .linarith only[bad,height,pos,t0,t10,t13,t14,t17,t2,t25,t27]
private theorem edgeRate9x1160c3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (act:0<g -> i<=e) (cash9:g=0 -> 20*k+10*w-30*r-60-46*i<=fund) (height:h=256) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) :
  0<=edgeRate9x1160.value i v k r e g c x D+8*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have hg:0<g:=by clear * - t13 height; omega
 have gi:=act hg
 suffices answer:0<=599*r-599*e-360*g+532*i-1198*v+240*D+1196*e+180*c+21*x+8*fund by
  simp only[EdgeRate70.value,edgeRate9x1160,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(599*r-599*e-360*g+532*i-1198*v+240*D+1196*e+180*c+21*x+8*fund):=by clear * - hn;omega
 obtain zz0|zz0:=lt_or_ge ((r-e)/2) (359:ℤ)
 .obtain zz1|zz1:=lt_or_ge e (1:ℤ)
  .obtain t18|t18|t18|t18:=t18
   .linarith only[bad,height,pos,t0,t1,t10,t11,t14,t16,t18,t24,t25,t8]
   .linarith only[bad,height,pos,t0,t10,t13,t16,t18,t2,t24,t25,t3,t8]
   .linarith only[height,t1,t12,t13,t18,t2,t24,t7,t8,zz0,zz1]
   .linarith only[bad,floor,height,t0,t1,t10,t11,t13,t14,t16,t18,t24,t25,t8]
  .obtain zz2|zz2:=lt_or_ge ((r-e)/2) (358:ℤ)
   .obtain t18|t18|t18|t18:=t18
    .linarith only[bad,height,pos,t0,t1,t10,t11,t14,t16,t18,t24,t25,t8]
    .linarith only[bad,height,pos,t0,t10,t13,t16,t18,t2,t24,t25,t8,zz1]
    .linarith only[height,t1,t12,t13,t18,t2,t24,t4,t7,t8,zz2]
    .linarith only[bad,floor,height,t0,t1,t10,t11,t13,t14,t16,t18,t24,t25,t8]
   .obtain t15|t15:=t15
    .linarith only[bad,height,pos,t0,t1,t10,t11,t14,t15,t16,t24,t25,t8]
    .obtain t27|t27:=t27
     .linarith only[bad,height,pos,t0,t10,t11,t12,t15,t16,t27,zz1,zz2]
     .obtain t18|t18|t18|t18:=t18
      .linarith only[bad,height,pos,t0,t1,t10,t11,t14,t16,t18,t24,t25,t8]
      .linarith only[bad,height,pos,t0,t10,t12,t15,t16,t18,t2,zz1,zz2]
      .linarith only[bad,height,pos,t10,t11,t12,t13,t16,t18,t2,t24,t27,t4,t7,zz0]
      .linarith only[bad,floor,height,t0,t1,t10,t11,t13,t14,t16,t18,t24,t25,t8]
 .obtain t15|t15:=t15
  .linarith only[bad,height,pos,t0,t1,t10,t11,t14,t15,t16,t24,t25,t8]
  .linarith only[bad,height,pos,t0,t10,t11,t12,t14,t15,t16,t2,zz0]
theorem edgeRate9x1160good (height:h=256) : edgeRate9x1160.GoodG9 8 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts act fund pos floor cash9
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact edgeRate9x1160c0 base cur act cash9 height pos floor
 .exact edgeRate9x1160c1 base cur act cash9 height pos floor
 .exact edgeRate9x1160c2 base cur act cash9 height pos floor
 .exact edgeRate9x1160c3 base cur act cash9 height pos floor
end
theorem extra9x1160 {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=1024 /\ 2048<=y /\ y<=2048 /\ 1*m<=1+0*y)):EdgeHyp9x1160 x db dp fund:=by
 have heq:=row.1
 have hh:=ac.hh
 have yd:=ac.yd
 have fee:=Int.cast_le (R:=ℚ).mpr (row.2.2.2)
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,_,dn,bcap,refund,pay⟩:=
    ac.dueG9 edgeRate9x1160 8 (edgeRate9x1160good (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,edgeRate9x1160] at pay
 have cap75:=Int.cast_le (R:=ℚ).mpr pay
 have dh75:=Int.cast_le (R:=ℚ).mpr (show d<= -256 by omega)
 push_cast at cap75 dh75 fee
 unfold EdgeHyp9x1160
 unfold yDegree at ie ic bcap yd ⊢
 linarith only[ii,iv,ik,ir,ie,ig,ic,cap75,dh75,bcap,fee,yd,refund]
theorem uB8o {x:ℕ->ℚ} {h H y m:ℤ} {db dp τ:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=1024 /\ 2048<=y /\ y<=2048 /\ 1*m<=1+0*y)) (wind78:EdgeWind64 x db dp fund):up6 x db dp fund τ:=by
 have x9e1160:=extra9x1160 ac row
 have ext74:=uCCa ac row
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,uhy⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyI (uB9P (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyI] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -256 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 2048<=y by omega)
 have high:=Int.cast_le (R:=ℚ).mpr (show y<=2048 by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at cash ds low fee high
 right;right;right;right;right;right;right;right;right;right;right;right;right;right;left;refine ⟨wind78,?_⟩;refine ⟨x9e1160,?_,?_⟩
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75F954 8394 (Q75F954good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,Q75F954] at pay
  have cv76:=Int.cast_le (R:=ℚ).mpr pay
  have dh76:=Int.cast_le (R:=ℚ).mpr (show d<= -256 by omega)
  push_cast at cv76 dh76
  linarith only[ii,iv,ik,ir,ie,ig,ic,cv76,dh76,bcap,yd,refund,fee]
 refine ⟨?_,?_⟩
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75E773 0 (Q75E773good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,Q75E773] at pay
  have cv75:=Int.cast_le (R:=ℚ).mpr pay
  have dh75:=Int.cast_le (R:=ℚ).mpr (show d<= -256 by omega)
  push_cast at cv75 dh75
  linarith only[ii,iv,ik,ir,ie,ig,ic,cv75,dh75,bcap,fee,yd,refund]
 refine ⟨?_,?_⟩
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75E924 138 (Q75E924good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,Q75E924] at pay
  have cv75:=Int.cast_le (R:=ℚ).mpr pay
  have dh75:=Int.cast_le (R:=ℚ).mpr (show d<= -256 by omega)
  push_cast at cv75 dh75
  linarith only[ii,iv,ik,ir,ie,ig,ic,cv75,dh75,bcap,fee,yd,refund]
 refine ⟨ext74,?_⟩;refine ⟨⟨by linarith only[low,yd],by linarith only[high,yd],?_,?_⟩,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uxk (uBUO (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uxk] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -256 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 2048<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=2048 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uyV 1 (uB9t (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uyV] at pay
  have cap72:=Int.cast_le (R:=ℚ).mpr pay
  have dh72:=Int.cast_le (R:=ℚ).mpr (show d<= -256 by omega)
  push_cast at cap72 dh72
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap72,dh72,bcap,fee,yd,refund]
set_option maxHeartbeats 7200000
section
def edgeRate9x1200 : EdgeRate70 :=⟨0,4425,-4425,-2652,3861,-8000,1768,0,1326,255⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem edgeRate9x1200c0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (act:0<g -> i<=e) (cash9:g=0 -> 20*k+10*w-30*r-60-46*i<=fund) (height:h=256 \/ 512<=h) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) :
  0<=edgeRate9x1200.value i v k r e g c x D+38*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have hg:¬0<g:=by clear * - t13 height; omega
 have zero9:=cash9 (by clear * - t13;omega)
 suffices answer:0<=4425*r-4425*e-2652*g+3861*i-8000*v+1768*D+1326*c+255*x+38*fund by
  simp only[EdgeRate70.value,edgeRate9x1200,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(4425*r-4425*e-2652*g+3861*i-8000*v+1768*D+1326*c+255*x+38*fund):=by clear * - hn;omega
 obtain zz0|zz0:=lt_or_ge ((r-e)/2) (0:ℤ)
 .linarith only[t12,t4,t5,zz0]
 .obtain zz1|zz1:=lt_or_ge ((r-e)/2) (1:ℤ)
  .obtain t16|t16:=t16
   .obtain t15|t15:=t15
    .obtain height|height:=height
     .obtain t22|t22|t22:=t22
      .linarith only[bad,pos,t0,t10,t12,t13,t16,t22,t9,zz0]
      .linarith only[height,t1,t12,t15,t2,t22,t4,t6,zz1]
      .obtain t20|t20|t20|t20:=t20
       .linarith only[bad,pos,t0,t10,t12,t13,t16,t20,t9,zz0]
       .linarith only[height,t1,t12,t15,t2,t20,t4,t6,zz1]
       .linarith only[bad,height,t0,t10,t11,t12,t13,t14,t16,t20,t4,t9,zero9,zz0]
       .linarith only[bad,height,t0,t11,t12,t13,t14,t16,t20,t22,t4,t9,zero9,zz0]
     .obtain t22|t22|t22:=t22
      .linarith only[bad,pos,t0,t10,t12,t13,t16,t22,t9,zz0]
      .linarith only[height,t1,t12,t15,t2,t22,t4,t6,zz1]
      .obtain t20|t20|t20|t20:=t20
       .linarith only[bad,pos,t0,t10,t12,t13,t16,t20,t9,zz0]
       .linarith only[height,t1,t12,t15,t2,t20,t4,t6,zz1]
       .linarith only[bad,height,t0,t10,t11,t12,t13,t14,t16,t20,t4,t9,zero9,zz0]
       .linarith only[bad,height,t0,t11,t12,t13,t14,t16,t20,t22,t4,t9,zero9,zz0]
    .obtain height|height:=height
     .obtain t22|t22|t22:=t22
      .linarith only[bad,pos,t0,t10,t12,t13,t16,t22,t9,zz0]
      .linarith only[height,t12,t15,t22,t4,zz1]
      .obtain t20|t20|t20|t20:=t20
       .linarith only[bad,pos,t0,t10,t12,t13,t16,t20,t9,zz0]
       .linarith only[height,t20,t22]
       .linarith only[bad,height,t0,t10,t11,t12,t13,t14,t16,t20,t4,t9,zero9,zz0]
       .linarith only[bad,height,t0,t11,t12,t13,t14,t16,t20,t22,t4,t9,zero9,zz0]
     .obtain t22|t22|t22:=t22
      .linarith only[bad,pos,t0,t10,t12,t13,t16,t22,t9,zz0]
      .linarith only[height,t12,t15,t22,t4,zz1]
      .obtain t20|t20|t20|t20:=t20
       .linarith only[bad,pos,t0,t10,t12,t13,t16,t20,t9,zz0]
       .linarith only[height,t20,t22]
       .linarith only[bad,height,t0,t10,t11,t12,t13,t14,t16,t20,t4,t9,zero9,zz0]
       .linarith only[bad,height,t0,t11,t12,t13,t14,t16,t20,t22,t4,t9,zero9,zz0]
   .linarith only[t12,t16,t4,zz1]
  .obtain t15|t15:=t15
   .obtain t16|t16:=t16
    .obtain t22|t22|t22:=t22
     .linarith only[bad,t0,t10,t12,t13,t15,t16,t22,t4,t6,t9,zero9,zz1]
     .linarith only[bad,pos,t0,t10,t11,t12,t13,t15,t16,t22,t4,t6,t9,zz1]
     .obtain t20|t20|t20|t20:=t20
      .linarith only[bad,t0,t10,t11,t12,t13,t14,t16,t20,t22,t4,t9,zero9,zz1]
      .linarith only[bad,t0,t10,t11,t12,t13,t14,t16,t20,t22,t4,t9,zero9,zz1]
      .linarith only[bad,t0,t10,t11,t12,t13,t14,t16,t20,t22,t4,t9,zero9,zz1]
      .linarith only[bad,t0,t10,t11,t12,t13,t14,t16,t20,t22,t4,t9,zero9,zz1]
    .obtain height|height:=height
     .obtain t22|t22|t22:=t22
      .linarith only[bad,pos,t0,t10,t12,t13,t2,t22,t9,zz1]
      .linarith only[bad,height,t0,t10,t11,t13,t15,t2,t22,t4,t6,t9,zero9]
      .obtain t20|t20|t20|t20:=t20
       .linarith only[bad,pos,t0,t10,t12,t13,t2,t20,t9,zz1]
       .linarith only[bad,height,t0,t10,t11,t13,t15,t2,t20,t4,t6,t9,zero9]
       .linarith only[bad,height,t0,t10,t11,t12,t13,t16,t2,t20,t4,t9,zero9,zz1]
       .linarith only[bad,height,t0,t11,t12,t13,t16,t2,t20,t22,t4,t9,zero9,zz1]
     .obtain t22|t22|t22:=t22
      .linarith only[bad,pos,t0,t10,t12,t13,t2,t22,t9,zz1]
      .linarith only[bad,height,t0,t10,t11,t13,t15,t2,t22,t4,t6,t9,zero9]
      .obtain t20|t20|t20|t20:=t20
       .linarith only[bad,pos,t0,t10,t12,t13,t2,t20,t9,zz1]
       .linarith only[bad,height,t0,t10,t11,t13,t15,t2,t20,t4,t6,t9,zero9]
       .linarith only[bad,height,t0,t10,t11,t12,t13,t16,t2,t20,t4,t9,zero9,zz1]
       .linarith only[bad,height,t0,t11,t12,t13,t16,t2,t20,t22,t4,t9,zero9,zz1]
   .obtain t16|t16:=t16
    .obtain t22|t22|t22:=t22
     .linarith only[bad,pos,t0,t10,t12,t13,t2,t22,t9,zz1]
     .linarith only[bad,pos,t0,t10,t11,t12,t13,t15,t16,t22,t4,t9,zz1]
     .obtain t20|t20|t20|t20:=t20
      .linarith only[bad,pos,t0,t10,t12,t13,t2,t20,t9,zz1]
      .linarith only[bad,t0,t10,t11,t12,t13,t16,t20,t22,t4,t7,t9,zero9,zz1]
      .linarith only[bad,t0,t10,t11,t12,t13,t14,t16,t20,t22,t4,t9,zero9,zz1]
      .linarith only[bad,t0,t10,t11,t12,t13,t14,t16,t20,t22,t4,t9,zero9,zz1]
    .obtain height|height:=height
     .obtain t22|t22|t22:=t22
      .linarith only[bad,pos,t0,t10,t12,t13,t2,t22,t9,zz1]
      .linarith only[bad,height,pos,t0,t10,t11,t13,t15,t2,t22,t4,t9]
      .obtain t20|t20|t20|t20:=t20
       .linarith only[bad,pos,t0,t10,t12,t13,t2,t20,t9,zz1]
       .linarith only[height,t20,t22]
       .linarith only[bad,height,t0,t10,t11,t12,t13,t14,t2,t20,t4,t9,zero9,zz1]
       .linarith only[bad,height,t0,t11,t12,t13,t16,t2,t20,t22,t4,t9,zero9,zz1]
     .obtain t22|t22|t22:=t22
      .linarith only[bad,pos,t0,t10,t12,t13,t2,t22,t9,zz1]
      .linarith only[bad,height,pos,t0,t10,t11,t13,t15,t2,t22,t4,t9]
      .obtain t20|t20|t20|t20:=t20
       .linarith only[bad,pos,t0,t10,t12,t13,t2,t20,t9,zz1]
       .linarith only[height,t20,t22]
       .linarith only[bad,height,t0,t10,t11,t12,t13,t14,t2,t20,t4,t9,zero9,zz1]
       .linarith only[bad,height,t0,t11,t12,t13,t16,t2,t20,t22,t4,t9,zero9,zz1]
private theorem edgeRate9x1200c1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (act:0<g -> i<=e) (cash9:g=0 -> 20*k+10*w-30*r-60-46*i<=fund) (height:h=256 \/ 512<=h) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) :
  0<=edgeRate9x1200.value i v k r e g c x D+38*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have hg:0<g:=by clear * - t13 height; omega
 have gi:=act hg
 suffices answer:0<=4425*r-4425*e-2652*g+3861*i-8000*v+1768*D+1326*c+255*x+38*fund by
  simp only[EdgeRate70.value,edgeRate9x1200,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(4425*r-4425*e-2652*g+3861*i-8000*v+1768*D+1326*c+255*x+38*fund):=by clear * - hn;omega
 obtain height|height:=height
 .linarith only[bad,height,pos,t0,t10,t11,t13,t2,t24,t4,t9]
 .linarith only[bad,height,pos,t0,t10,t11,t13,t2,t24,t4,t9]
private theorem edgeRate9x1200c2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (act:0<g -> i<=e) (cash9:g=0 -> 20*k+10*w-30*r-60-46*i<=fund) (height:h=256 \/ 512<=h) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) :
  0<=edgeRate9x1200.value i v k r e g c x D+38*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have hg:0<g:=by clear * - t13 height; omega
 have gi:=act hg
 suffices answer:0<=4425*r-4425*e-2652*g+3861*i-8000*v+1768*D+1326*c+255*x+38*fund by
  simp only[EdgeRate70.value,edgeRate9x1200,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(4425*r-4425*e-2652*g+3861*i-8000*v+1768*D+1326*c+255*x+38*fund):=by clear * - hn;omega
 obtain zz0|zz0:=lt_or_ge ((r-e)/2) (0:ℤ)
 .linarith only[t12,t4,t5,zz0]
 .obtain zz1|zz1:=lt_or_ge ((r-e)/2) (1:ℤ)
  .obtain t27|t27:=t27
   .obtain height|height:=height
    .obtain t26|t26:=t26
     .obtain t17|t17|t17:=t17
      .linarith only[bad,pos,t0,t10,t12,t16,t17,t26,t27,zz0]
      .obtain t30|t30|t30|t30:=t30
       .linarith only[height,t17,t30]
       .linarith only[bad,pos,t0,t10,t12,t17,t27,t30,t9,zz0]
       .linarith only[height,t1,t12,t13,t2,t24,t30,t4,t6,t8,zz1]
       .linarith only[height,t1,t12,t13,t2,t30,t4,zz1]
      .linarith only[bad,height,pos,t0,t10,t12,t13,t17,t25,t27,t4,zz0]
     .linarith only[height,t1,t12,t2,t26,t4,zz1]
    .obtain t26|t26:=t26
     .obtain t17|t17|t17:=t17
      .linarith only[bad,pos,t0,t10,t12,t16,t17,t26,t27,zz0]
      .obtain t30|t30|t30|t30:=t30
       .linarith only[height,t17,t30]
       .linarith only[bad,pos,t0,t10,t12,t17,t27,t30,t9,zz0]
       .linarith only[height,t1,t12,t13,t2,t24,t30,t4,t6,t8,zz1]
       .linarith only[height,t1,t12,t13,t2,t30,t4,zz1]
      .linarith only[bad,height,pos,t0,t10,t12,t13,t17,t25,t27,t4,zz0]
     .linarith only[height,t1,t12,t2,t26,t4,zz1]
   .linarith only[t12,t27,t4,zz1]
  .obtain height|height:=height
   .obtain t26|t26:=t26
    .obtain t17|t17|t17:=t17
     .linarith only[bad,pos,t0,t10,t12,t16,t17,t2,t26,zz1]
     .obtain t30|t30|t30|t30:=t30
      .linarith only[height,t17,t30]
      .linarith only[bad,pos,t0,t10,t12,t17,t2,t30,t9,zz1]
      .linarith only[bad,height,pos,t0,t10,t13,t2,t24,t25,t30,t4,t7,t8,t9]
      .linarith only[bad,height,pos,t0,t10,t13,t2,t25,t30,t4,t9]
     .linarith only[bad,height,pos,t0,t10,t12,t13,t17,t2,t25,t4,zz1]
    .obtain t30|t30|t30|t30:=t30
     .linarith only[bad,height,pos,t0,t10,t16,t2,t25,t26,t30,t4]
     .linarith only[bad,height,pos,t0,t10,t16,t2,t25,t26,t30,t4]
     .linarith only[bad,height,pos,t0,t10,t13,t2,t24,t25,t30,t4,t7,t8,t9]
     .linarith only[bad,height,pos,t0,t10,t13,t2,t25,t30,t4,t9]
   .obtain t26|t26:=t26
    .obtain t17|t17|t17:=t17
     .linarith only[bad,pos,t0,t10,t12,t16,t17,t2,t26,zz1]
     .obtain t30|t30|t30|t30:=t30
      .linarith only[height,t17,t30]
      .linarith only[bad,pos,t0,t10,t12,t17,t2,t30,t9,zz1]
      .linarith only[bad,height,pos,t0,t10,t13,t2,t24,t25,t30,t4,t7,t8,t9]
      .linarith only[bad,height,pos,t0,t10,t13,t2,t25,t30,t4,t9]
     .linarith only[bad,height,pos,t0,t10,t12,t13,t17,t2,t25,t4,zz1]
    .obtain t30|t30|t30|t30:=t30
     .linarith only[bad,height,pos,t0,t10,t16,t2,t25,t26,t30,t4]
     .linarith only[bad,height,pos,t0,t10,t16,t2,t25,t26,t30,t4]
     .linarith only[bad,height,pos,t0,t10,t13,t2,t24,t25,t30,t4,t7,t8,t9]
     .linarith only[bad,height,pos,t0,t10,t13,t2,t25,t30,t4,t9]
private theorem edgeRate9x1200c3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (act:0<g -> i<=e) (cash9:g=0 -> 20*k+10*w-30*r-60-46*i<=fund) (height:h=256 \/ 512<=h) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) :
  0<=edgeRate9x1200.value i v k r e g c x D+38*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have hg:0<g:=by clear * - t13 height; omega
 have gi:=act hg
 suffices answer:0<=4425*r-4425*e-2652*g+3861*i-8000*v+1768*D+1326*c+255*x+38*fund by
  simp only[EdgeRate70.value,edgeRate9x1200,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(4425*r-4425*e-2652*g+3861*i-8000*v+1768*D+1326*c+255*x+38*fund):=by clear * - hn;omega
 obtain zz0|zz0:=lt_or_ge ((r-e)/2) (359:ℤ)
 .obtain zz1|zz1:=lt_or_ge ((r-e)/2) (358:ℤ)
  .obtain height|height:=height
   .obtain t18|t18|t18|t18:=t18
    .linarith only[height,t1,t12,t18,t2,t24,t25,t4,t8,zz1]
    .linarith only[bad,height,pos,t0,t10,t13,t18,t2,t24,t25,t4,t8,t9]
    .linarith only[height,t1,t12,t13,t18,t2,t24,t4,t7,t8,zz1]
    .linarith only[bad,floor,height,t0,t10,t11,t18,t2,t24,t25,t4,t7,t8,t9]
   .linarith only[height,t1,t12,t13,t2,t24,t25,t4,t8,zz1]
  .obtain t15|t15:=t15
   .linarith only[bad,pos,t0,t10,t11,t12,t15,t2,t24,t26,t4,t8,t9,zz1]
   .obtain height|height:=height
    .obtain t27|t27:=t27
     .linarith only[bad,height,pos,t0,t10,t11,t12,t15,t27,t9,zz1]
     .obtain t18|t18|t18|t18:=t18
      .linarith only[height,t15,t18]
      .linarith only[bad,floor,height,t0,t10,t12,t15,t18,t2,t24,t27,t3,t6,t9,zz1]
      .linarith only[bad,height,pos,t10,t11,t12,t13,t18,t2,t24,t27,t4,t7,t9,zz0]
      .linarith only[bad,floor,height,t0,t10,t11,t12,t15,t18,t2,t24,t27,t3,t9,zz1]
    .linarith only[height,t1,t12,t13,t2,t24,t25,t4,t8,zz0]
 .obtain t15|t15:=t15
  .linarith only[bad,pos,t0,t10,t11,t12,t15,t16,t2,t24,t25,t4,t8,zz0]
  .obtain height|height:=height
   .linarith only[bad,height,pos,t0,t10,t11,t12,t15,t16,t2,zz0]
   .obtain t18|t18|t18|t18:=t18
    .linarith only[height,t15,t18]
    .linarith only[bad,floor,height,t0,t10,t13,t16,t18,t2,t24,t25,t4,t7,t8]
    .obtain t27|t27:=t27
     .linarith only[bad,height,pos,t0,t10,t11,t13,t16,t18,t24,t27,t4,t7,t8]
     .linarith only[bad,height,pos,t0,t10,t11,t13,t16,t18,t2,t24,t27,t4,t7]
    .linarith only[bad,floor,height,t0,t10,t11,t13,t16,t18,t2,t24,t25,t4,t8]
theorem edgeRate9x1200good (height:h=256 \/ 512<=h) : edgeRate9x1200.GoodG9 38 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts act fund pos floor cash9
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact edgeRate9x1200c0 base cur act cash9 height pos floor
 .exact edgeRate9x1200c1 base cur act cash9 height pos floor
 .exact edgeRate9x1200c2 base cur act cash9 height pos floor
 .exact edgeRate9x1200c3 base cur act cash9 height pos floor
end
theorem extra9x1200 {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(1024<=H /\ 4096<=y)):EdgeHyp9x1200 x db dp fund:=by
 have heq:=row.1
 have gap:=ac.gap9
 have hh:=ac.hh
 have yd:=ac.yd
 have fee:=Int.cast_le (R:=ℚ).mpr (ac.mass)
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,_,dn,bcap,refund,pay⟩:=
    ac.dueG9 edgeRate9x1200 38 (edgeRate9x1200good (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,edgeRate9x1200] at pay
 have cap75:=Int.cast_le (R:=ℚ).mpr pay
 have dh75:=Int.cast_le (R:=ℚ).mpr (show d<= -256 by omega)
 push_cast at cap75 dh75 fee
 unfold EdgeHyp9x1200
 unfold yDegree at ie ic bcap yd ⊢
 linarith only[ii,iv,ik,ir,ie,ig,ic,cap75,dh75,bcap,fee,yd,refund]
theorem uB8p {x:ℕ->ℚ} {h H y m:ℤ} {db dp τ:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(1024<=H /\ 4096<=y)) (wind78:EdgeWind64 x db dp fund):up6 x db dp fund τ:=by
 have x9e1200:=extra9x1200 ac row
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyJ (uB9Q (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyJ] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -256 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 4096<=y by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr mass
 push_cast at cash ds low fee
 right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;refine ⟨wind78,?_⟩;refine ⟨x9e1200,?_,?_⟩
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75E961 13749 (Q75E961good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,Q75E961] at pay
  have cv75:=Int.cast_le (R:=ℚ).mpr pay
  have dh75:=Int.cast_le (R:=ℚ).mpr (show d<= -256 by omega)
  push_cast at cv75 dh75
  linarith only[ii,iv,ik,ir,ie,ig,ic,cv75,dh75,bcap,fee,yd,refund]
 refine ⟨?_, ?_⟩
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uyA 3 (uB8N (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uyA] at pay
  have cap73:=Int.cast_le (R:=ℚ).mpr pay
  have dh73:=Int.cast_le (R:=ℚ).mpr (show d<= -256 by omega)
  push_cast at cap73 dh73
  unfold yDegree at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap73,dh73,bcap,fee,yd,refund]
 refine ⟨by linarith only[low,yd],?_,?_,?_,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uxl (uBUP (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uxl] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -256 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 4096<=y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uxm (uBUQ (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uxm] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -256 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 4096<=y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uxn (uBUR (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uxn] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -256 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 4096<=y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgePart3x70
section ProofsTEdgePart1x70
set_option maxHeartbeats 3700000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
theorem uB8t {x:ℕ->ℚ} {h H y m:ℤ} {db dp τ:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=64 /\ 2560<=y /\ y<=9344 /\ 20*m<=0+11*y)) (wind78:EdgeWind17 x db dp fund):up6 x db dp fund τ:=by
 have ext74:=uCCc ac row
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,uhy⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyM (uB9U (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyM] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 2560<=y by omega)
 have high:=Int.cast_le (R:=ℚ).mpr (show y<=9344 by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at cash ds low fee high
 right;right;right;right;left;refine ⟨wind78,?_⟩;refine ⟨?_,?_⟩
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75E532 94 (Q75E532good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,Q75E532] at pay
  have cv75:=Int.cast_le (R:=ℚ).mpr pay
  have dh75:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  push_cast at cv75 dh75
  linarith only[ii,iv,ik,ir,ie,ig,ic,cv75,dh75,bcap,fee,yd,refund]
 refine ⟨ext74,?_⟩;refine ⟨by linarith only[low,yd],by linarith only[high,yd],?_,?_,?_,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due ur7 (uATE (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ur7] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 2560<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=9344 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due ur1 (uAR5 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ur1] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 2560<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=9344 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due ur2 (uAR6 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ur2] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 2560<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=9344 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
theorem uB8u {x:ℕ->ℚ} {h H y m:ℤ} {db dp τ:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=64 /\ 9472<=y /\ y<=11904 /\ 25*m<=0+13*y)) (wind78:EdgeWind16 x db dp fund):up6 x db dp fund τ:=by
 have ext74:=uCCd ac row
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,uhy⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyN (uB9V (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyN] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 9472<=y by omega)
 have high:=Int.cast_le (R:=ℚ).mpr (show y<=11904 by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at cash ds low fee high
 right;right;right;right;right;left;refine ⟨wind78,?_⟩;refine ⟨?_,?_⟩
 .have limit:=(ac.extra75 hh).2
  have cap:=(Int.cast_le (R:=ℚ).mpr limit)
  push_cast at cap
  obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75F5951 901 (Q75F5951good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,Q75F5951] at pay
  have cv76:=Int.cast_le (R:=ℚ).mpr pay
  have dh76:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  push_cast at cv76 dh76
  linarith only[ii,iv,ik,ir,ie,ig,ic,cv76,dh76,bcap,yd,refund,cap]
 refine ⟨?_,?_⟩
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75E572 94 (Q75E572good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,Q75E572] at pay
  have cv75:=Int.cast_le (R:=ℚ).mpr pay
  have dh75:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  push_cast at cv75 dh75
  linarith only[ii,iv,ik,ir,ie,ig,ic,cv75,dh75,bcap,fee,yd,refund]
 refine ⟨ext74,?_⟩;refine ⟨?_, ?_, ?_⟩
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 utb 0 (uAdw (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,utb] at pay
  have cap73:=Int.cast_le (R:=ℚ).mpr pay
  have dh73:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  push_cast at cap73 dh73
  unfold yDegree at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap73,dh73,bcap,fee,yd,refund]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uvn 1 (uAuE (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvn] at pay
  have cap73:=Int.cast_le (R:=ℚ).mpr pay
  have dh73:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  push_cast at cap73 dh73
  unfold yDegree at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap73,dh73,bcap,fee,yd,refund]
 refine ⟨by linarith only[low,yd],by linarith only[high,yd],?_,?_,?_,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due ur7 (uATE (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ur7] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 9472<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=11904 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due ur1 (uAR5 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ur1] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 9472<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=11904 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due ur2 (uAR6 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ur2] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 9472<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=11904 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
theorem uB8v {x:ℕ->ℚ} {h H y m:ℤ} {db dp τ:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=64 /\ 12032<=y /\ y<=14208 /\ 255*m<=13056+128*y)) (wind78:EdgeWind16 x db dp fund):up6 x db dp fund τ:=by
 have ext74:=uCCe ac row
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,uhy⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyO (uB9W (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyO] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 12032<=y by omega)
 have high:=Int.cast_le (R:=ℚ).mpr (show y<=14208 by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at cash ds low fee high
 right;right;right;right;right;right;left;refine ⟨wind78,?_⟩;refine ⟨?_,?_⟩
 .have sharper:=ac.extra75 (by omega)
  have tip:=Int.cast_le (R:=ℚ).mpr (show 3*m<=4550+y by omega)
  push_cast at tip
  obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75E614 9118 (Q75E614good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,Q75E614] at pay
  have cv75:=Int.cast_le (R:=ℚ).mpr pay
  have dh75:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  push_cast at cv75 dh75
  linarith only[ii,iv,ik,ir,ie,ig,ic,cv75,dh75,bcap,fee,yd,refund,tip]
 refine ⟨ext74,?_⟩;refine ⟨?_, ?_, ?_⟩
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 utb 0 (uAdw (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,utb] at pay
  have cap73:=Int.cast_le (R:=ℚ).mpr pay
  have dh73:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  push_cast at cap73 dh73
  unfold yDegree at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap73,dh73,bcap,fee,yd,refund]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uvn 1 (uAuE (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvn] at pay
  have cap73:=Int.cast_le (R:=ℚ).mpr pay
  have dh73:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  push_cast at cap73 dh73
  unfold yDegree at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap73,dh73,bcap,fee,yd,refund]
 refine ⟨⟨by linarith only[low,yd],by linarith only[high,yd],?_,?_,?_,?_,?_⟩,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due ur7 (uATE (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ur7] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 12032<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=14208 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due ur1 (uAR5 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ur1] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 12032<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=14208 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvH (uApb (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvH] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 12032<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=14208 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due ur2 (uAR6 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ur2] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 12032<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=14208 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uyW 1 (uB9y (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uyW] at pay
  have cap72:=Int.cast_le (R:=ℚ).mpr pay
  have dh72:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  push_cast at cap72 dh72
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap72,dh72,bcap,fee,yd,refund]
theorem uB8w {x:ℕ->ℚ} {h H y m:ℤ} {db dp τ:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=64 /\ 14336<=y)) (wind78:EdgeWind16 x db dp fund):up6 x db dp fund τ:=by
 have x9e873:=extra9x873 ac row
 have ext74:=uCCf ac row
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due ur7 (uATE (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,ur7] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 14336<=y by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr mass
 push_cast at cash ds low fee
 right;right;right;right;right;right;right;left;refine ⟨wind78,?_⟩;refine ⟨x9e873,?_,?_⟩
 .unfold EdgeWide64Price76
  by_cases wide:17280<=y
  .left
   have wide:=Int.cast_le (R:=ℚ).mpr wide
   push_cast at wide
   linarith only[yd,wide]
  .right
   have limit:=ac.extra76wide hh yl (by omega)
   have cap:=(Int.cast_le (R:=ℚ).mpr limit)
   push_cast at cap
   obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75F5951 901 (Q75F5951good (by omega))
   obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
   simp only[EdgeRate70.due,Q75F5951] at pay
   have cv76:=Int.cast_le (R:=ℚ).mpr pay
   have dh76:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
   push_cast at cv76 dh76
   linarith only[ii,iv,ik,ir,ie,ig,ic,cv76,dh76,bcap,yd,refund,cap]
 refine ⟨?_,?_⟩
 .have sharper:=ac.extra75 (by omega)
  have tip:=Int.cast_le (R:=ℚ).mpr (show 3*m<=4550+y by omega)
  push_cast at tip
  obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75E651 146 (Q75E651good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,Q75E651] at pay
  have cv75:=Int.cast_le (R:=ℚ).mpr pay
  have dh75:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  push_cast at cv75 dh75
  linarith only[ii,iv,ik,ir,ie,ig,ic,cv75,dh75,bcap,fee,yd,refund,tip]
 refine ⟨ext74,?_⟩;refine ⟨?_, ?_⟩
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 utb 0 (uAdw (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,utb] at pay
  have cap73:=Int.cast_le (R:=ℚ).mpr pay
  have dh73:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  push_cast at cap73 dh73
  unfold yDegree at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap73,dh73,bcap,fee,yd,refund]
 refine ⟨⟨by linarith only[low,yd],?_,?_⟩,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvH (uApb (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvH] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 14336<=y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uyX 2 (uB93 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uyX] at pay
  have cap72:=Int.cast_le (R:=ℚ).mpr pay
  have dh72:=Int.cast_le (R:=ℚ).mpr (show d<= -16 by omega)
  push_cast at cap72 dh72
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap72,dh72,bcap,fee,yd,refund]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgePart1x70
section ProofsTEdgePart2x70
set_option maxHeartbeats 3700000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
section
def edgeRate9x389 : EdgeRate70 :=⟨0,1344,-1344,-810,1063,-2000,540,2000,764,83⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem edgeRate9x389c0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (act:0<g -> i<=e) (cash9:g=0 -> 20*k+10*w-30*r-60-46*i<=fund) (height:h=32) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) :
  0<=edgeRate9x389.value i v k r e g c x D+12*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have hg:¬0<g:=by clear * - t13 height; omega
 have zero9:=cash9 (by clear * - t13;omega)
 suffices answer:0<=1344*r-1344*e-810*g+1063*i-2000*v+540*D+764*c+83*x+12*fund by
  simp only[EdgeRate70.value,edgeRate9x389,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(1344*r-1344*e-810*g+1063*i-2000*v+540*D+764*c+83*x+12*fund):=by clear * - hn;omega
 obtain zz0|zz0:=lt_or_ge ((r-e)/2) (0:ℤ)
 .linarith only[t12,t4,t5,zz0]
 .obtain zz1|zz1:=lt_or_ge ((r-e)/2) (1:ℤ)
  .obtain t16|t16:=t16
   .obtain t15|t15:=t15
    .obtain t22|t22|t22:=t22
     .linarith only[bad,pos,t0,t10,t12,t13,t16,t22,t9,zz0]
     .linarith only[height,t1,t12,t15,t2,t22,t4,t6,zz1]
     .obtain t20|t20|t20|t20:=t20
      .linarith only[bad,pos,t0,t10,t12,t13,t16,t20,t9,zz0]
      .linarith only[height,t20,t22]
      .linarith only[bad,height,t0,t10,t11,t12,t13,t14,t16,t20,t4,t9,zero9,zz0]
      .linarith only[bad,height,t0,t11,t12,t13,t14,t16,t20,t22,t4,t9,zero9,zz0]
    .obtain t22|t22|t22:=t22
     .linarith only[bad,pos,t0,t10,t12,t13,t16,t22,t9,zz0]
     .linarith only[height,t12,t15,t22,t4,zz1]
     .obtain t20|t20|t20|t20:=t20
      .linarith only[bad,pos,t0,t10,t12,t13,t16,t20,t9,zz0]
      .linarith only[height,t20,t22]
      .linarith only[bad,height,t0,t10,t11,t12,t13,t14,t16,t20,t4,t9,zero9,zz0]
      .linarith only[bad,height,t0,t11,t12,t13,t14,t16,t20,t22,t4,t9,zero9,zz0]
   .linarith only[t12,t16,t4,zz1]
  .obtain t15|t15:=t15
   .obtain t22|t22|t22:=t22
    .linarith only[bad,pos,t0,t10,t12,t13,t2,t22,t9,zz1]
    .linarith only[bad,height,pos,t0,t10,t11,t13,t15,t2,t22,t4,t6,t9]
    .obtain t20|t20|t20|t20:=t20
     .linarith only[bad,pos,t0,t10,t12,t13,t2,t20,t9,zz1]
     .linarith only[height,t20,t22]
     .linarith only[bad,height,t0,t10,t11,t12,t13,t14,t2,t20,t4,t9,zero9,zz1]
     .linarith only[bad,height,t0,t11,t12,t13,t14,t2,t20,t22,t4,t9,zero9,zz1]
   .obtain t22|t22|t22:=t22
    .linarith only[bad,pos,t0,t10,t12,t13,t2,t22,t9,zz1]
    .linarith only[bad,height,t0,t10,t11,t13,t15,t2,t22,t4,t6,t9,zero9]
    .obtain t20|t20|t20|t20:=t20
     .linarith only[bad,pos,t0,t10,t12,t13,t2,t20,t9,zz1]
     .linarith only[height,t20,t22]
     .linarith only[bad,height,t0,t10,t11,t12,t13,t14,t2,t20,t4,t9,zero9,zz1]
     .linarith only[bad,height,t0,t11,t12,t13,t14,t2,t20,t22,t4,t9,zero9,zz1]
private theorem edgeRate9x389c1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (act:0<g -> i<=e) (cash9:g=0 -> 20*k+10*w-30*r-60-46*i<=fund) (height:h=32) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) :
  0<=edgeRate9x389.value i v k r e g c x D+12*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have hg:0<g:=by clear * - t13 height; omega
 have gi:=act hg
 suffices answer:0<=1344*r-1344*e-810*g+1063*i-2000*v+540*D+2000*e+764*c+83*x+12*fund by
  simp only[EdgeRate70.value,edgeRate9x389,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(1344*r-1344*e-810*g+1063*i-2000*v+540*D+2000*e+764*c+83*x+12*fund):=by clear * - hn;omega
 linarith only[bad,height,pos,t0,t10,t11,t13,t2,t24,t3,t9]
private theorem edgeRate9x389c2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (act:0<g -> i<=e) (cash9:g=0 -> 20*k+10*w-30*r-60-46*i<=fund) (height:h=32) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) :
  0<=edgeRate9x389.value i v k r e g c x D+12*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have hg:0<g:=by clear * - t13 height; omega
 have gi:=act hg
 suffices answer:0<=1344*r-1344*e-810*g+1063*i-2000*v+540*D+2000*e+764*c+83*x+12*fund by
  simp only[EdgeRate70.value,edgeRate9x389,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(1344*r-1344*e-810*g+1063*i-2000*v+540*D+2000*e+764*c+83*x+12*fund):=by clear * - hn;omega
 obtain t15|t15:=t15
 .linarith only[bad,height,pos,t0,t10,t14,t15,t16,t2,t25,t5]
 .obtain t30|t30|t30|t30:=t30
  .linarith only[height,t15,t30]
  .obtain t27|t27:=t27
   .linarith only[bad,pos,t0,t10,t14,t15,t16,t27,t30,t5]
   .linarith only[bad,pos,t0,t10,t14,t15,t16,t2,t27,t30]
  .linarith only[bad,height,pos,t0,t10,t13,t14,t16,t2,t24,t28,t30,t7,t8]
  .linarith only[bad,height,pos,t0,t10,t13,t14,t16,t2,t25,t30]
private theorem edgeRate9x389c3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (act:0<g -> i<=e) (cash9:g=0 -> 20*k+10*w-30*r-60-46*i<=fund) (height:h=32) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) :
  0<=edgeRate9x389.value i v k r e g c x D+12*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have hg:0<g:=by clear * - t13 height; omega
 have gi:=act hg
 suffices answer:0<=1344*r-1344*e-810*g+1063*i-2000*v+540*D+2000*e+764*c+83*x+12*fund by
  simp only[EdgeRate70.value,edgeRate9x389,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(1344*r-1344*e-810*g+1063*i-2000*v+540*D+2000*e+764*c+83*x+12*fund):=by clear * - hn;omega
 obtain zz0|zz0:=lt_or_ge ((r-e)/2) (45:ℤ)
 .obtain t18|t18|t18|t18:=t18
  .linarith only[bad,height,pos,t0,t1,t10,t11,t14,t18,t24,t25,t8,t9]
  .linarith only[bad,height,pos,t0,t1,t10,t13,t14,t18,t24,t25,t8,t9]
  .linarith only[bad,height,pos,t10,t11,t12,t13,t16,t18,t2,t24,t4,t7,t8,zz0]
  .linarith only[bad,floor,height,t0,t1,t10,t11,t14,t16,t18,t24,t25,t3,t8,t9]
 .obtain t15|t15:=t15
  .linarith only[bad,height,pos,t0,t1,t10,t11,t14,t15,t24,t25,t8,t9]
  .linarith only[bad,height,pos,t0,t10,t11,t12,t14,t15,t16,zz0]
theorem edgeRate9x389good (height:h=32) : edgeRate9x389.GoodG9 12 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts act fund pos floor cash9
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact edgeRate9x389c0 base cur act cash9 height pos floor
 .exact edgeRate9x389c1 base cur act cash9 height pos floor
 .exact edgeRate9x389c2 base cur act cash9 height pos floor
 .exact edgeRate9x389c3 base cur act cash9 height pos floor
end
theorem extra9x389 {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=128 /\ 256<=y /\ y<=8192 /\ 5*m<=400+2*y)) (jcap:768*m<=161*y):EdgeHyp9x389 x db dp fund:=by
 have heq:=row.1
 have hh:=ac.hh
 have yd:=ac.yd
 have fee:=Int.cast_le (R:=ℚ).mpr jcap
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,charge9,dn,bcap,refund,pay⟩:=
    ac.dueG9 edgeRate9x389 12 (edgeRate9x389good (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,edgeRate9x389] at pay
 have cap75:=Int.cast_le (R:=ℚ).mpr pay
 have dh75:=Int.cast_le (R:=ℚ).mpr (show d<= -32 by omega)
 push_cast at cap75 dh75 fee
 unfold EdgeHyp9x389
 have hq: (h:ℚ)=32:=by exact_mod_cast (show h=32 by omega)
 unfold yDegree at ie ic charge9 bcap yd ⊢
 linarith only[ii,iv,ik,ir,ie,ig,ic,cap75,dh75,bcap,fee,yd,refund,charge9,hq]
section
def edgeRate9x390 : EdgeRate70 :=⟨0,1374,-1374,-828,1194,-1808,552,1796,414,94⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem edgeRate9x390c0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (act:0<g -> i<=e) (cash9:g=0 -> 20*k+10*w-30*r-60-46*i<=fund) (height:h=32) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) :
  0<=edgeRate9x390.value i v k r e g c x D+10*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have hg:¬0<g:=by clear * - t13 height; omega
 have zero9:=cash9 (by clear * - t13;omega)
 suffices answer:0<=1374*r-1374*e-828*g+1194*i-1808*v+552*D+414*c+94*x+10*fund by
  simp only[EdgeRate70.value,edgeRate9x390,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(1374*r-1374*e-828*g+1194*i-1808*v+552*D+414*c+94*x+10*fund):=by clear * - hn;omega
 obtain zz0|zz0:=lt_or_ge ((r-e)/2) (0:ℤ)
 .linarith only[t12,t4,t5,zz0]
 .obtain zz1|zz1:=lt_or_ge ((r-e)/2) (1:ℤ)
  .obtain t16|t16:=t16
   .obtain t15|t15:=t15
    .obtain t22|t22|t22:=t22
     .linarith only[bad,pos,t0,t10,t12,t13,t16,t22,t9,zz0]
     .linarith only[height,t1,t12,t15,t2,t22,t4,t6,zz1]
     .obtain t20|t20|t20|t20:=t20
      .linarith only[bad,pos,t0,t10,t12,t13,t16,t20,t9,zz0]
      .linarith only[height,t1,t12,t15,t2,t20,t4,t6,zz1]
      .linarith only[bad,height,t0,t10,t11,t12,t13,t14,t16,t20,t4,t9,zero9,zz0]
      .obtain t19|t19|t19|t19:=t19
       .linarith only[t12,t19,t4,zz1]
       .linarith only[bad,height,t0,t11,t12,t13,t14,t16,t19,t20,t22,t4,t9,zero9,zz0]
       .linarith only[bad,height,t11,t12,t13,t14,t16,t19,t20,t22,t4,t9,zero9,zz0]
       .linarith only[bad,height,t0,t11,t12,t13,t16,t19,t20,t22,t4,t9,zero9,zz0]
    .obtain t22|t22|t22:=t22
     .linarith only[bad,pos,t0,t10,t12,t13,t16,t22,t9,zz0]
     .linarith only[height,t12,t15,t22,t4,zz1]
     .obtain t20|t20|t20|t20:=t20
      .linarith only[bad,pos,t0,t10,t12,t13,t16,t20,t9,zz0]
      .linarith only[height,t20,t22]
      .linarith only[bad,height,t0,t10,t11,t12,t13,t14,t16,t20,t4,t9,zero9,zz0]
      .obtain t19|t19|t19|t19:=t19
       .linarith only[t12,t19,t4,zz1]
       .linarith only[bad,height,t0,t11,t12,t13,t14,t16,t19,t20,t22,t9,zero9,zz0]
       .linarith only[bad,height,t11,t12,t13,t14,t16,t19,t20,t22,t4,t9,zero9,zz0]
       .linarith only[bad,height,t0,t11,t12,t13,t16,t19,t20,t22,t4,t9,zero9,zz0]
   .linarith only[t12,t16,t4,zz1]
  .obtain t16|t16:=t16
   .obtain t15|t15:=t15
    .obtain t22|t22|t22:=t22
     .linarith only[bad,pos,t0,t10,t12,t13,t16,t22,t9,zz1]
     .linarith only[bad,height,pos,t10,t11,t13,t15,t16,t2,t22,t4,t6,t9]
     .obtain t20|t20|t20|t20:=t20
      .linarith only[bad,pos,t0,t10,t12,t13,t16,t20,t9,zz1]
      .linarith only[bad,floor,height,t0,t10,t11,t12,t13,t2,t20,t22,t3,t4,t7,t9,zz1]
      .linarith only[bad,height,t0,t10,t11,t12,t13,t14,t16,t20,t3,t4,t9,zero9,zz1]
      .linarith only[bad,height,t0,t11,t12,t13,t14,t16,t20,t22,t4,t9,zero9,zz1]
    .obtain t22|t22|t22:=t22
     .linarith only[bad,pos,t0,t10,t12,t13,t16,t22,t9,zz1]
     .linarith only[bad,height,pos,t0,t10,t11,t13,t15,t16,t22,t4,t9]
     .obtain t20|t20|t20|t20:=t20
      .linarith only[bad,pos,t0,t10,t12,t13,t16,t20,t9,zz1]
      .linarith only[bad,floor,height,t0,t10,t11,t12,t13,t2,t20,t22,t3,t4,t7,t9,zz1]
      .linarith only[bad,height,t0,t10,t11,t12,t13,t14,t16,t20,t3,t4,t9,zero9,zz1]
      .linarith only[bad,height,t0,t11,t12,t13,t14,t16,t20,t22,t4,t9,zero9,zz1]
   .obtain t15|t15:=t15
    .obtain t22|t22|t22:=t22
     .linarith only[bad,pos,t0,t10,t12,t13,t2,t22,t9,zz1]
     .linarith only[bad,height,pos,t0,t10,t11,t13,t15,t2,t22,t4,t6,t9]
     .obtain t20|t20|t20|t20:=t20
      .linarith only[bad,pos,t0,t10,t12,t13,t2,t20,t9,zz1]
      .linarith only[bad,floor,height,t0,t10,t11,t12,t13,t2,t20,t22,t3,t4,t7,t9,zz1]
      .linarith only[bad,height,t0,t10,t11,t12,t13,t16,t2,t20,t4,t9,zero9,zz1]
      .linarith only[bad,height,t0,t11,t12,t13,t16,t2,t20,t22,t4,t9,zero9,zz1]
    .obtain t22|t22|t22:=t22
     .linarith only[bad,pos,t0,t10,t12,t13,t2,t22,t9,zz1]
     .linarith only[bad,height,pos,t0,t10,t11,t13,t15,t2,t22,t4,t9]
     .obtain t20|t20|t20|t20:=t20
      .linarith only[bad,pos,t0,t10,t12,t13,t2,t20,t9,zz1]
      .linarith only[bad,floor,height,t0,t10,t11,t12,t13,t2,t20,t22,t3,t4,t7,t9,zz1]
      .linarith only[bad,height,t0,t10,t11,t12,t13,t16,t2,t20,t4,t9,zero9,zz1]
      .linarith only[bad,height,t0,t11,t12,t13,t16,t2,t20,t22,t4,t9,zero9,zz1]
private theorem edgeRate9x390c1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (act:0<g -> i<=e) (cash9:g=0 -> 20*k+10*w-30*r-60-46*i<=fund) (height:h=32) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) :
  0<=edgeRate9x390.value i v k r e g c x D+10*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have hg:0<g:=by clear * - t13 height; omega
 have gi:=act hg
 suffices answer:0<=1374*r-1374*e-828*g+1194*i-1808*v+552*D+1796*e+414*c+94*x+10*fund by
  simp only[EdgeRate70.value,edgeRate9x390,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(1374*r-1374*e-828*g+1194*i-1808*v+552*D+1796*e+414*c+94*x+10*fund):=by clear * - hn;omega
 linarith only[bad,height,pos,t0,t10,t11,t13,t2,t24,t3,t9]
private theorem edgeRate9x390c2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (act:0<g -> i<=e) (cash9:g=0 -> 20*k+10*w-30*r-60-46*i<=fund) (height:h=32) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) :
  0<=edgeRate9x390.value i v k r e g c x D+10*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have hg:0<g:=by clear * - t13 height; omega
 have gi:=act hg
 suffices answer:0<=1374*r-1374*e-828*g+1194*i-1808*v+552*D+1796*e+414*c+94*x+10*fund by
  simp only[EdgeRate70.value,edgeRate9x390,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(1374*r-1374*e-828*g+1194*i-1808*v+552*D+1796*e+414*c+94*x+10*fund):=by clear * - hn;omega
 obtain t15|t15:=t15
 .obtain t17|t17|t17:=t17
  .obtain t27|t27:=t27
   .linarith only[bad,pos,t0,t10,t14,t16,t17,t25,t27,t5]
   .linarith only[bad,pos,t0,t10,t14,t16,t17,t2,t25,t27]
  .linarith only[height,t15,t17]
  .linarith only[bad,height,pos,t0,t10,t14,t15,t17,t2,t25,t5]
 .obtain t30|t30|t30|t30:=t30
  .linarith only[height,t15,t30]
  .obtain t27|t27:=t27
   .linarith only[bad,pos,t0,t10,t14,t15,t27,t30,t5,t9]
   .linarith only[bad,pos,t0,t10,t14,t15,t2,t27,t30,t9]
  .linarith only[bad,height,pos,t0,t10,t13,t14,t16,t2,t24,t28,t30,t7,t8]
  .linarith only[bad,height,pos,t0,t10,t13,t14,t2,t25,t30,t9]
private theorem edgeRate9x390c3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (act:0<g -> i<=e) (cash9:g=0 -> 20*k+10*w-30*r-60-46*i<=fund) (height:h=32) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) :
  0<=edgeRate9x390.value i v k r e g c x D+10*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have hg:0<g:=by clear * - t13 height; omega
 have gi:=act hg
 suffices answer:0<=1374*r-1374*e-828*g+1194*i-1808*v+552*D+1796*e+414*c+94*x+10*fund by
  simp only[EdgeRate70.value,edgeRate9x390,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(1374*r-1374*e-828*g+1194*i-1808*v+552*D+1796*e+414*c+94*x+10*fund):=by clear * - hn;omega
 obtain zz0|zz0:=lt_or_ge ((r-e)/2) (45:ℤ)
 .obtain t18|t18|t18|t18:=t18
  .linarith only[bad,floor,height,t0,t1,t10,t11,t14,t16,t18,t24,t25,t6,t8]
  .linarith only[bad,height,pos,t0,t1,t10,t13,t14,t18,t24,t25,t8,t9]
  .linarith only[bad,height,pos,t10,t11,t12,t13,t18,t2,t24,t4,t7,t8,t9,zz0]
  .linarith only[bad,floor,height,t0,t1,t10,t11,t13,t14,t16,t18,t24,t25,t8]
 .obtain t15|t15:=t15
  .linarith only[bad,floor,height,t0,t1,t10,t11,t14,t15,t16,t24,t25,t6,t8]
  .linarith only[bad,height,pos,t0,t10,t11,t12,t14,t15,t16,t2,zz0]
theorem edgeRate9x390good (height:h=32) : edgeRate9x390.GoodG9 10 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts act fund pos floor cash9
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact edgeRate9x390c0 base cur act cash9 height pos floor
 .exact edgeRate9x390c1 base cur act cash9 height pos floor
 .exact edgeRate9x390c2 base cur act cash9 height pos floor
 .exact edgeRate9x390c3 base cur act cash9 height pos floor
end
theorem extra9x390 {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=128 /\ 256<=y /\ y<=8192 /\ 5*m<=400+2*y)) (jcap:100*m<=27*y):EdgeHyp9x390 x db dp fund:=by
 have heq:=row.1
 have hh:=ac.hh
 have yd:=ac.yd
 have fee:=Int.cast_le (R:=ℚ).mpr jcap
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,charge9,dn,bcap,refund,pay⟩:=
    ac.dueG9 edgeRate9x390 10 (edgeRate9x390good (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,edgeRate9x390] at pay
 have cap75:=Int.cast_le (R:=ℚ).mpr pay
 have dh75:=Int.cast_le (R:=ℚ).mpr (show d<= -32 by omega)
 push_cast at cap75 dh75 fee
 unfold EdgeHyp9x390
 have hq: (h:ℚ)=32:=by exact_mod_cast (show h=32 by omega)
 unfold yDegree at ie ic charge9 bcap yd ⊢
 linarith only[ii,iv,ik,ir,ie,ig,ic,cap75,dh75,bcap,fee,yd,refund,charge9,hq]
section
def edgeRate9x391 : EdgeRate70 :=⟨0,1565,-1565,-943,1364,-1940,629,1922,471,100⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem edgeRate9x391c0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (act:0<g -> i<=e) (cash9:g=0 -> 20*k+10*w-30*r-60-46*i<=fund) (height:h=32) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) :
  0<=edgeRate9x391.value i v k r e g c x D+13*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have hg:¬0<g:=by clear * - t13 height; omega
 have zero9:=cash9 (by clear * - t13;omega)
 suffices answer:0<=1565*r-1565*e-943*g+1364*i-1940*v+629*D+471*c+100*x+13*fund by
  simp only[EdgeRate70.value,edgeRate9x391,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(1565*r-1565*e-943*g+1364*i-1940*v+629*D+471*c+100*x+13*fund):=by clear * - hn;omega
 obtain zz0|zz0:=lt_or_ge ((r-e)/2) (0:ℤ)
 .linarith only[t12,t4,t5,zz0]
 .obtain zz1|zz1:=lt_or_ge ((r-e)/2) (1:ℤ)
  .obtain t16|t16:=t16
   .obtain t15|t15:=t15
    .obtain t22|t22|t22:=t22
     .linarith only[bad,pos,t0,t10,t12,t13,t16,t22,t9,zz0]
     .linarith only[height,t1,t12,t15,t2,t22,t4,t6,zz1]
     .obtain t20|t20|t20|t20:=t20
      .linarith only[bad,pos,t0,t10,t12,t13,t16,t20,t9,zz0]
      .linarith only[height,t20,t22]
      .linarith only[bad,height,t0,t10,t11,t12,t13,t14,t16,t20,t4,t9,zero9,zz0]
      .obtain t19|t19|t19|t19:=t19
       .linarith only[t12,t19,t4,zz1]
       .linarith only[bad,height,t0,t11,t12,t13,t14,t16,t19,t20,t22,t9,zero9,zz0]
       .linarith only[bad,height,t11,t12,t13,t14,t16,t19,t20,t22,t4,t9,zero9,zz0]
       .linarith only[bad,height,t0,t11,t12,t13,t16,t19,t20,t22,t4,t9,zero9,zz0]
    .obtain t22|t22|t22:=t22
     .linarith only[bad,pos,t0,t10,t12,t13,t16,t22,t9,zz0]
     .linarith only[height,t12,t15,t22,t4,zz1]
     .obtain t20|t20|t20|t20:=t20
      .linarith only[bad,pos,t0,t10,t12,t13,t16,t20,t9,zz0]
      .linarith only[height,t20,t22]
      .linarith only[bad,height,t0,t10,t11,t12,t13,t14,t16,t20,t4,t9,zero9,zz0]
      .obtain t19|t19|t19|t19:=t19
       .linarith only[t12,t19,t4,zz1]
       .linarith only[bad,height,t0,t11,t12,t13,t14,t16,t19,t20,t22,t4,t9,zero9,zz0]
       .linarith only[bad,height,t11,t12,t13,t14,t16,t19,t20,t22,t4,t9,zero9,zz0]
       .linarith only[bad,height,t0,t11,t12,t13,t16,t19,t20,t22,t4,t9,zero9,zz0]
   .linarith only[t12,t16,t4,zz1]
  .obtain t15|t15:=t15
   .obtain t22|t22|t22:=t22
    .linarith only[bad,pos,t0,t10,t12,t13,t2,t22,t9,zz1]
    .linarith only[bad,height,pos,t0,t10,t11,t13,t15,t2,t22,t4,t6,t9]
    .obtain t20|t20|t20|t20:=t20
     .linarith only[bad,height,t0,t10,t12,t13,t2,t20,t22,t4,t6,t9,zero9,zz1]
     .linarith only[height,t20,t22]
     .linarith only[bad,height,t0,t10,t11,t12,t13,t14,t2,t20,t4,t9,zero9,zz1]
     .linarith only[bad,height,t0,t11,t12,t13,t14,t2,t20,t22,t4,t9,zero9,zz1]
   .obtain t22|t22|t22:=t22
    .linarith only[bad,pos,t0,t10,t12,t13,t2,t22,t9,zz1]
    .linarith only[bad,height,t0,t10,t11,t13,t15,t2,t22,t4,t7,t9,zero9]
    .obtain t20|t20|t20|t20:=t20
     .linarith only[bad,height,t0,t10,t12,t13,t2,t20,t22,t4,t7,t9,zero9,zz1]
     .linarith only[bad,height,t0,t10,t11,t13,t15,t2,t20,t4,t7,t9,zero9]
     .linarith only[bad,height,t0,t10,t11,t12,t13,t14,t2,t20,t4,t9,zero9,zz1]
     .linarith only[bad,height,t0,t11,t12,t13,t14,t2,t20,t22,t4,t9,zero9,zz1]
private theorem edgeRate9x391c1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (act:0<g -> i<=e) (cash9:g=0 -> 20*k+10*w-30*r-60-46*i<=fund) (height:h=32) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) :
  0<=edgeRate9x391.value i v k r e g c x D+13*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have hg:0<g:=by clear * - t13 height; omega
 have gi:=act hg
 suffices answer:0<=1565*r-1565*e-943*g+1364*i-1940*v+629*D+1922*e+471*c+100*x+13*fund by
  simp only[EdgeRate70.value,edgeRate9x391,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(1565*r-1565*e-943*g+1364*i-1940*v+629*D+1922*e+471*c+100*x+13*fund):=by clear * - hn;omega
 linarith only[bad,height,pos,t0,t10,t11,t13,t2,t24,t3,t9]
private theorem edgeRate9x391c2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (act:0<g -> i<=e) (cash9:g=0 -> 20*k+10*w-30*r-60-46*i<=fund) (height:h=32) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) :
  0<=edgeRate9x391.value i v k r e g c x D+13*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have hg:0<g:=by clear * - t13 height; omega
 have gi:=act hg
 suffices answer:0<=1565*r-1565*e-943*g+1364*i-1940*v+629*D+1922*e+471*c+100*x+13*fund by
  simp only[EdgeRate70.value,edgeRate9x391,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(1565*r-1565*e-943*g+1364*i-1940*v+629*D+1922*e+471*c+100*x+13*fund):=by clear * - hn;omega
 obtain t15|t15:=t15
 .obtain t26|t26:=t26
  .obtain t17|t17|t17:=t17
   .obtain t27|t27:=t27
    .linarith only[bad,pos,t0,t10,t14,t16,t17,t26,t27,t5]
    .linarith only[bad,pos,t0,t10,t14,t16,t17,t2,t26,t27]
   .linarith only[height,t15,t17]
   .linarith only[bad,height,pos,t0,t10,t14,t15,t17,t2,t26,t5]
  .linarith only[bad,height,pos,t0,t10,t14,t15,t16,t2,t25,t26]
 .obtain t30|t30|t30|t30:=t30
  .linarith only[height,t15,t30]
  .obtain t27|t27:=t27
   .linarith only[bad,gi,height,pos,t0,t10,t15,t27,t30,t5,t9]
   .linarith only[bad,gi,height,pos,t0,t10,t15,t2,t27,t30,t9]
  .linarith only[bad,height,pos,t0,t10,t13,t14,t2,t24,t28,t30,t7,t8,t9]
  .linarith only[bad,height,pos,t0,t10,t13,t14,t2,t25,t30,t9]
private theorem edgeRate9x391c3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (act:0<g -> i<=e) (cash9:g=0 -> 20*k+10*w-30*r-60-46*i<=fund) (height:h=32) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) :
  0<=edgeRate9x391.value i v k r e g c x D+13*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have hg:0<g:=by clear * - t13 height; omega
 have gi:=act hg
 suffices answer:0<=1565*r-1565*e-943*g+1364*i-1940*v+629*D+1922*e+471*c+100*x+13*fund by
  simp only[EdgeRate70.value,edgeRate9x391,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(1565*r-1565*e-943*g+1364*i-1940*v+629*D+1922*e+471*c+100*x+13*fund):=by clear * - hn;omega
 obtain zz0|zz0:=lt_or_ge ((r-e)/2) (45:ℤ)
 .obtain t18|t18|t18|t18:=t18
  .linarith only[bad,floor,height,t0,t1,t10,t11,t12,t13,t16,t18,t2,t24,t25,t3,t4,t7,t8,zz0]
  .linarith only[bad,height,pos,t0,t1,t10,t13,t16,t18,t24,t25,t3,t8]
  .linarith only[bad,height,pos,t10,t11,t12,t13,t18,t2,t24,t4,t7,t8,t9,zz0]
  .linarith only[bad,floor,height,t0,t1,t10,t11,t13,t16,t18,t24,t25,t3,t8]
 .obtain t15|t15:=t15
  .linarith only[bad,floor,height,pos,t0,t1,t10,t11,t13,t14,t15,t16,t2,t24,t25,t3,t7,t8]
  .linarith only[bad,height,pos,t0,t10,t11,t12,t14,t15,t16,t2,zz0]
theorem edgeRate9x391good (height:h=32) : edgeRate9x391.GoodG9 13 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts act fund pos floor cash9
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact edgeRate9x391c0 base cur act cash9 height pos floor
 .exact edgeRate9x391c1 base cur act cash9 height pos floor
 .exact edgeRate9x391c2 base cur act cash9 height pos floor
 .exact edgeRate9x391c3 base cur act cash9 height pos floor
end
theorem extra9x391 {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=128 /\ 256<=y /\ y<=8192 /\ 5*m<=400+2*y)) (jcap:2*m<=y-1370):EdgeHyp9x391 x db dp fund:=by
 have heq:=row.1
 have hh:=ac.hh
 have yd:=ac.yd
 have fee:=Int.cast_le (R:=ℚ).mpr jcap
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,charge9,dn,bcap,refund,pay⟩:=
    ac.dueG9 edgeRate9x391 13 (edgeRate9x391good (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,edgeRate9x391] at pay
 have cap75:=Int.cast_le (R:=ℚ).mpr pay
 have dh75:=Int.cast_le (R:=ℚ).mpr (show d<= -32 by omega)
 push_cast at cap75 dh75 fee
 unfold EdgeHyp9x391
 have hq: (h:ℚ)=32:=by exact_mod_cast (show h=32 by omega)
 unfold yDegree at ie ic charge9 bcap yd ⊢
 linarith only[ii,iv,ik,ir,ie,ig,ic,cap75,dh75,bcap,fee,yd,refund,charge9,hq]
section
def edgeRate9x392 : EdgeRate70 :=⟨1,6510,-6511,-3924,5652,-7962,2616,7962,1962,383⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem edgeRate9x392c0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (act:0<g -> i<=e) (cash9:g=0 -> 20*k+10*w-30*r-60-46*i<=fund) (height:h=32) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) :
  0<=edgeRate9x392.value i v k r e g c x D+61*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have hg:¬0<g:=by clear * - t13 height; omega
 have zero9:=cash9 (by clear * - t13;omega)
 suffices answer:0<=1*k+6510*r-6511*e-3924*g+5652*i-7962*v+2616*D+1962*c+383*x+61*fund by
  simp only[EdgeRate70.value,edgeRate9x392,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(1*k+6510*r-6511*e-3924*g+5652*i-7962*v+2616*D+1962*c+383*x+61*fund):=by clear * - hn;omega
 obtain zz0|zz0:=lt_or_ge ((r-e)/2) (0:ℤ)
 .linarith only[t12,t4,t5,zz0]
 .obtain zz1|zz1:=lt_or_ge ((r-e)/2) (1:ℤ)
  .obtain t16|t16:=t16
   .obtain t15|t15:=t15
    .obtain t21|t21|t21:=t21
     .linarith only[height,t1,t12,t15,t2,t21,t4,t6,zz1]
     .obtain t20|t20|t20|t20:=t20
      .linarith only[bad,height,t0,t10,t12,t13,t14,t16,t20,t21,t4,t9,zero9,zz0]
      .linarith only[height,t1,t12,t15,t2,t20,t4,t6,zz1]
      .linarith only[bad,height,t0,t10,t11,t12,t13,t14,t16,t20,t4,t9,zero9,zz0]
      .obtain t19|t19|t19|t19:=t19
       .linarith only[t12,t19,t4,zz1]
       .linarith only[bad,height,t0,t11,t12,t13,t14,t16,t19,t20,t21,t9,zero9,zz0]
       .linarith only[bad,height,t11,t12,t13,t14,t16,t19,t20,t21,t4,t9,zero9,zz0]
       .linarith only[bad,height,t0,t11,t12,t13,t16,t19,t20,t21,t4,t9,zero9,zz0]
     .obtain t22|t22|t22:=t22
      .linarith only[bad,pos,t0,t10,t12,t13,t16,t21,t22,t4,t7,t9,zz0]
      .linarith only[height,t1,t12,t15,t2,t22,t4,t6,zz1]
      .linarith only[height,t21,t22]
    .obtain t21|t21|t21:=t21
     .linarith only[height,t12,t15,t21,t4,zz1]
     .obtain t20|t20|t20|t20:=t20
      .linarith only[bad,height,pos,t0,t1,t10,t12,t13,t16,t2,t20,t21,t4,t7,t9,zero9,zz0,zz1]
      .linarith only[height,t20,t21]
      .linarith only[bad,height,t0,t10,t11,t12,t13,t14,t16,t20,t4,t9,zero9,zz0]
      .obtain t19|t19|t19|t19:=t19
       .linarith only[t12,t19,t4,zz1]
       .linarith only[bad,height,t0,t11,t12,t13,t14,t16,t19,t20,t21,t9,zero9,zz0]
       .linarith only[bad,height,t11,t12,t13,t14,t16,t19,t20,t21,t4,t9,zero9,zz0]
       .linarith only[bad,height,t0,t11,t12,t13,t16,t19,t20,t21,t4,t9,zero9,zz0]
     .obtain t22|t22|t22:=t22
      .linarith only[bad,pos,t0,t10,t12,t13,t16,t21,t22,t4,t7,t9,zz0]
      .linarith only[height,t21,t22]
      .linarith only[height,t21,t22]
   .linarith only[t12,t16,t4,zz1]
  .obtain t15|t15:=t15
   .obtain t22|t22|t22:=t22
    .linarith only[bad,pos,t0,t10,t12,t13,t15,t2,t22,t4,t7,t9,zz1]
    .linarith only[bad,height,pos,t1,t10,t11,t13,t15,t2,t22,t4,t7,t9]
    .obtain t20|t20|t20|t20:=t20
     .linarith only[bad,height,t0,t10,t12,t13,t2,t20,t22,t4,t6,t9,zero9,zz1]
     .linarith only[height,t20,t22]
     .linarith only[bad,height,t0,t10,t11,t12,t13,t14,t2,t20,t4,t9,zero9,zz1]
     .linarith only[bad,height,t0,t11,t12,t13,t14,t2,t20,t22,t4,t9,zero9,zz1]
   .obtain t22|t22|t22:=t22
    .linarith only[bad,pos,t0,t10,t12,t13,t2,t22,t4,t6,t9,zz1]
    .linarith only[bad,height,pos,t0,t10,t11,t13,t15,t2,t22,t4,t7,t9]
    .obtain t20|t20|t20|t20:=t20
     .linarith only[bad,height,t0,t10,t12,t13,t2,t20,t22,t4,t7,t9,zero9,zz1]
     .linarith only[bad,height,pos,t0,t10,t11,t13,t15,t2,t20,t4,t7,t9]
     .linarith only[bad,height,t0,t10,t11,t12,t13,t14,t2,t20,t4,t9,zero9,zz1]
     .linarith only[bad,height,t0,t11,t12,t13,t14,t2,t20,t22,t4,t9,zero9,zz1]
private theorem edgeRate9x392c1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (act:0<g -> i<=e) (cash9:g=0 -> 20*k+10*w-30*r-60-46*i<=fund) (height:h=32) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) :
  0<=edgeRate9x392.value i v k r e g c x D+61*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have hg:0<g:=by clear * - t13 height; omega
 have gi:=act hg
 suffices answer:0<=1*k+6510*r-6511*e-3924*g+5652*i-7962*v+2616*D+7962*e+1962*c+383*x+61*fund by
  simp only[EdgeRate70.value,edgeRate9x392,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(1*k+6510*r-6511*e-3924*g+5652*i-7962*v+2616*D+7962*e+1962*c+383*x+61*fund):=by clear * - hn;omega
 linarith only[bad,height,pos,t0,t10,t11,t13,t2,t24,t3,t6,t9]
private theorem edgeRate9x392c2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (act:0<g -> i<=e) (cash9:g=0 -> 20*k+10*w-30*r-60-46*i<=fund) (height:h=32) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) :
  0<=edgeRate9x392.value i v k r e g c x D+61*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have hg:0<g:=by clear * - t13 height; omega
 have gi:=act hg
 suffices answer:0<=1*k+6510*r-6511*e-3924*g+5652*i-7962*v+2616*D+7962*e+1962*c+383*x+61*fund by
  simp only[EdgeRate70.value,edgeRate9x392,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(1*k+6510*r-6511*e-3924*g+5652*i-7962*v+2616*D+7962*e+1962*c+383*x+61*fund):=by clear * - hn;omega
 obtain t26|t26:=t26
 .obtain t27|t27:=t27
  .obtain t17|t17|t17:=t17
   .linarith only[bad,gi,pos,t0,t10,t16,t17,t24,t25,t27,t5,t7]
   .obtain t30|t30|t30|t30:=t30
    .linarith only[height,t17,t30]
    .linarith only[bad,pos,t0,t10,t14,t17,t27,t30,t5,t6,t9]
    .linarith only[bad,gi,height,pos,t0,t10,t13,t16,t24,t27,t28,t30,t7,t8]
    .linarith only[bad,height,pos,t0,t10,t13,t14,t2,t24,t25,t30,t7,t9]
   .linarith only[bad,height,pos,t0,t10,t13,t14,t17,t25,t27,t5,t6]
  .obtain t17|t17|t17:=t17
   .linarith only[bad,pos,t0,t10,t14,t16,t17,t2,t24,t26,t27,t7]
   .obtain t30|t30|t30|t30:=t30
    .linarith only[height,t17,t30]
    .linarith only[bad,pos,t0,t10,t14,t17,t2,t24,t27,t30,t7,t9]
    .linarith only[bad,height,pos,t0,t10,t13,t14,t2,t24,t26,t30,t7,t8,t9]
    .linarith only[bad,height,pos,t0,t10,t13,t14,t2,t24,t25,t30,t7,t9]
   .linarith only[bad,height,pos,t0,t10,t13,t14,t17,t2,t24,t26,t27,t7]
 .obtain t30|t30|t30|t30:=t30
  .linarith only[bad,height,pos,t0,t10,t14,t16,t2,t24,t25,t26,t30,t7]
  .linarith only[bad,height,pos,t0,t10,t14,t16,t2,t24,t25,t26,t30,t7]
  .linarith only[bad,height,pos,t0,t10,t14,t2,t24,t25,t26,t30,t7,t8,t9]
  .linarith only[bad,height,pos,t0,t10,t13,t14,t2,t24,t25,t30,t7,t9]
private theorem edgeRate9x392c3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (act:0<g -> i<=e) (cash9:g=0 -> 20*k+10*w-30*r-60-46*i<=fund) (height:h=32) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) :
  0<=edgeRate9x392.value i v k r e g c x D+61*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have hg:0<g:=by clear * - t13 height; omega
 have gi:=act hg
 suffices answer:0<=1*k+6510*r-6511*e-3924*g+5652*i-7962*v+2616*D+7962*e+1962*c+383*x+61*fund by
  simp only[EdgeRate70.value,edgeRate9x392,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(1*k+6510*r-6511*e-3924*g+5652*i-7962*v+2616*D+7962*e+1962*c+383*x+61*fund):=by clear * - hn;omega
 obtain zz0|zz0:=lt_or_ge ((r-e)/2) (45:ℤ)
 .obtain t18|t18|t18|t18:=t18
  .linarith only[bad,height,pos,t0,t1,t10,t11,t18,t24,t25,t3,t7,t8,t9]
  .linarith only[bad,height,pos,t0,t1,t10,t13,t18,t24,t25,t3,t7,t8,t9]
  .linarith only[bad,height,pos,t10,t11,t12,t13,t18,t2,t24,t4,t7,t8,t9,zz0]
  .linarith only[bad,floor,height,t0,t1,t10,t11,t16,t18,t24,t25,t3,t8,t9]
 .obtain t15|t15:=t15
  .linarith only[bad,height,pos,t0,t1,t10,t11,t15,t24,t25,t3,t7,t8,t9]
  .obtain t23|t23|t23|t23:=t23
   .linarith only[bad,height,pos,t0,t1,t10,t11,t23,t24,t25,t3,t7,t8,t9]
   .linarith only[bad,height,pos,t0,t1,t10,t13,t23,t24,t25,t3,t7,t8,t9]
   .linarith only[bad,height,pos,t0,t10,t11,t13,t14,t16,t2,t23,t24,t7,t8]
   .linarith only[bad,height,pos,t0,t1,t10,t11,t12,t14,t15,t16,t23,t7,zz0]
theorem edgeRate9x392good (height:h=32) : edgeRate9x392.GoodG9 61 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts act fund pos floor cash9
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact edgeRate9x392c0 base cur act cash9 height pos floor
 .exact edgeRate9x392c1 base cur act cash9 height pos floor
 .exact edgeRate9x392c2 base cur act cash9 height pos floor
 .exact edgeRate9x392c3 base cur act cash9 height pos floor
end
theorem extra9x392 {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=128 /\ 256<=y /\ y<=8192 /\ 5*m<=400+2*y)) (jcap:32*m<=11*y-1024):EdgeHyp9x392 x db dp fund:=by
 have heq:=row.1
 have hh:=ac.hh
 have yd:=ac.yd
 have fee:=Int.cast_le (R:=ℚ).mpr jcap
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,charge9,dn,bcap,refund,pay⟩:=
    ac.dueG9 edgeRate9x392 61 (edgeRate9x392good (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,edgeRate9x392] at pay
 have cap75:=Int.cast_le (R:=ℚ).mpr pay
 have dh75:=Int.cast_le (R:=ℚ).mpr (show d<= -32 by omega)
 push_cast at cap75 dh75 fee
 unfold EdgeHyp9x392
 have hq: (h:ℚ)=32:=by exact_mod_cast (show h=32 by omega)
 unfold yDegree at ie ic charge9 bcap yd ⊢
 linarith only[ii,iv,ik,ir,ie,ig,ic,cap75,dh75,bcap,fee,yd,refund,charge9,hq]
section
def edgeRate9x393 : EdgeRate70 :=⟨0,1568,-1568,-945,1383,-1911,630,1911,473,30⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem edgeRate9x393c0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 {δ:ℤ} (pole9:δ=0 \/ (δ=1 /\ v=0 /\ 3<=a /\ 2-i<=r /\ 2+e-2*i<=r)) (act:0<g -> i<=e) (cash9:g=0 -> 20*k+10*w-30*r-60-46*i<=fund) (height:h=32) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) :
  658*δ<=edgeRate9x393.value i v k r e g c x D+31*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have hg:¬0<g:=by clear * - t13 height; omega
 have zero9:=cash9 (by clear * - t13;omega)
 suffices answer:658*δ<=1568*r-1568*e-945*g+1383*i-1911*v+630*D+473*c+30*x+31*fund by
  simp only[EdgeRate70.value,edgeRate9x393,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=658*δ-1-(1568*r-1568*e-945*g+1383*i-1911*v+630*D+473*c+30*x+31*fund):=by clear * - hn;omega
 rcases pole9 with rfl|⟨rfl,pv,pa,pr9,ps9⟩
 .obtain zz0|zz0:=lt_or_ge ((r-e)/2) (0:ℤ)
  .linarith only[t12,t4,t5,zz0]
  .obtain zz1|zz1:=lt_or_ge ((r-e)/2) (1:ℤ)
   .obtain t16|t16:=t16
    .obtain t15|t15:=t15
     .obtain t22|t22|t22:=t22
      .linarith only[bad,pos,t0,t10,t12,t13,t16,t22,t9,zz0]
      .linarith only[height,t1,t12,t15,t2,t22,t4,t6,zz1]
      .obtain t20|t20|t20|t20:=t20
       .linarith only[bad,pos,t0,t10,t12,t13,t16,t20,t9,zz0]
       .linarith only[height,t20,t22]
       .linarith only[bad,height,t10,t11,t12,t13,t14,t16,t2,t20,t4,t9,zero9,zz0]
       .linarith only[bad,height,t11,t12,t13,t14,t16,t2,t20,t22,t4,t9,zero9,zz0]
     .obtain t22|t22|t22:=t22
      .linarith only[bad,pos,t0,t10,t12,t13,t16,t22,t9,zz0]
      .linarith only[height,t12,t15,t22,t4,zz1]
      .obtain t20|t20|t20|t20:=t20
       .linarith only[bad,pos,t0,t10,t12,t13,t16,t20,t9,zz0]
       .linarith only[height,t20,t22]
       .linarith only[bad,height,t10,t11,t12,t13,t14,t16,t2,t20,t4,t9,zero9,zz0]
       .linarith only[bad,height,t11,t12,t13,t14,t16,t2,t20,t22,t4,t9,zero9,zz0]
    .linarith only[t12,t16,t4,zz1]
   .obtain t15|t15:=t15
    .obtain t22|t22|t22:=t22
     .linarith only[bad,pos,t0,t10,t12,t13,t2,t22,t9,zz1]
     .linarith only[bad,height,pos,t0,t10,t11,t13,t15,t2,t22,t4,t6,t9]
     .obtain t20|t20|t20|t20:=t20
      .linarith only[bad,pos,t0,t10,t12,t13,t2,t20,t9,zz1]
      .linarith only[bad,height,pos,t0,t10,t11,t13,t15,t2,t20,t4,t6,t9]
      .linarith only[bad,height,t0,t10,t11,t12,t13,t14,t2,t20,t4,t9,zero9,zz1]
      .linarith only[bad,height,t0,t11,t12,t13,t14,t2,t20,t22,t4,t9,zero9,zz1]
    .obtain t22|t22|t22:=t22
     .linarith only[bad,pos,t0,t10,t12,t13,t2,t22,t9,zz1]
     .linarith only[bad,height,pos,t0,t10,t11,t13,t15,t2,t22,t4,t9]
     .obtain t20|t20|t20|t20:=t20
      .linarith only[bad,pos,t0,t10,t12,t13,t2,t20,t9,zz1]
      .linarith only[height,t20,t22]
      .linarith only[bad,floor,height,t0,t10,t11,t12,t13,t14,t2,t20,t4,t9,zz1]
      .linarith only[bad,height,t0,t11,t12,t13,t14,t2,t20,t22,t4,t9,zero9,zz1]
 .obtain t15|t15:=t15
  .obtain t22|t22|t22:=t22
   .linarith only[bad,pos,pr9,pv,t10,t13,t2,t22,t4,t9]
   .linarith only[bad,height,pos,pv,t10,t11,t13,t15,t2,t22,t4,t6,t9]
   .obtain t20|t20|t20|t20:=t20
    .linarith only[bad,pos,pr9,pv,t10,t13,t2,t20,t4,t9]
    .linarith only[bad,height,pos,pv,t0,t1,t10,t11,t13,t15,t2,t20,t22,t4,t6,t9]
    .linarith only[bad,floor,height,pr9,pv,t10,t11,t13,t14,t2,t20,t4,t9]
    .linarith only[bad,height,pr9,pv,t11,t13,t14,t2,t20,t22,t4,t9,zero9]
  .obtain t22|t22|t22:=t22
   .linarith only[bad,pos,pr9,pv,t10,t13,t2,t22,t4,t9]
   .linarith only[bad,height,pos,pv,t0,t10,t11,t13,t15,t22,t4,t9]
   .obtain t20|t20|t20|t20:=t20
    .linarith only[bad,pos,pr9,pv,t10,t13,t2,t20,t4,t9]
    .linarith only[bad,height,pos,pv,t0,t10,t11,t13,t15,t20,t4,t9]
    .linarith only[bad,floor,height,pr9,pv,t10,t11,t13,t14,t2,t20,t4,t9]
    .linarith only[bad,height,pr9,pv,t11,t13,t14,t2,t20,t22,t4,t9,zero9]
private theorem edgeRate9x393c1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 {δ:ℤ} (pole9:δ=0 \/ (δ=1 /\ v=0 /\ 3<=a /\ 2-i<=r /\ 2+e-2*i<=r)) (act:0<g -> i<=e) (cash9:g=0 -> 20*k+10*w-30*r-60-46*i<=fund) (height:h=32) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) :
  658*δ<=edgeRate9x393.value i v k r e g c x D+31*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have hg:0<g:=by clear * - t13 height; omega
 have gi:=act hg
 suffices answer:658*δ<=1568*r-1568*e-945*g+1383*i-1911*v+630*D+1911*e+473*c+30*x+31*fund by
  simp only[EdgeRate70.value,edgeRate9x393,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=658*δ-1-(1568*r-1568*e-945*g+1383*i-1911*v+630*D+1911*e+473*c+30*x+31*fund):=by clear * - hn;omega
 rcases pole9 with rfl|⟨rfl,pv,pa,pr9,ps9⟩
 .linarith only[bad,height,pos,t0,t10,t11,t13,t2,t24,t3,t9]
 .linarith only[bad,height,pos,pv,t0,t10,t11,t13,t24,t3,t9]
private theorem edgeRate9x393c2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 {δ:ℤ} (pole9:δ=0 \/ (δ=1 /\ v=0 /\ 3<=a /\ 2-i<=r /\ 2+e-2*i<=r)) (act:0<g -> i<=e) (cash9:g=0 -> 20*k+10*w-30*r-60-46*i<=fund) (height:h=32) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) :
  658*δ<=edgeRate9x393.value i v k r e g c x D+31*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have hg:0<g:=by clear * - t13 height; omega
 have gi:=act hg
 suffices answer:658*δ<=1568*r-1568*e-945*g+1383*i-1911*v+630*D+1911*e+473*c+30*x+31*fund by
  simp only[EdgeRate70.value,edgeRate9x393,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=658*δ-1-(1568*r-1568*e-945*g+1383*i-1911*v+630*D+1911*e+473*c+30*x+31*fund):=by clear * - hn;omega
 rcases pole9 with rfl|⟨rfl,pv,pa,pr9,ps9⟩
 .obtain t26|t26:=t26
  .obtain t15|t15:=t15
   .obtain t17|t17|t17:=t17
    .obtain t27|t27:=t27
     .linarith only[bad,height,pos,t0,t10,t14,t16,t17,t26,t27,t5]
     .linarith only[bad,height,pos,t0,t10,t14,t16,t17,t2,t26,t27]
    .linarith only[height,t15,t17]
    .linarith only[bad,height,pos,t0,t10,t14,t15,t17,t2,t26,t5]
   .obtain t30|t30|t30|t30:=t30
    .linarith only[height,t15,t30]
    .obtain t27|t27:=t27
     .linarith only[bad,pos,t0,t10,t14,t15,t27,t30,t5,t9]
     .linarith only[bad,pos,t0,t10,t14,t15,t2,t27,t30,t9]
    .linarith only[bad,height,pos,t0,t10,t13,t14,t2,t24,t26,t30,t7,t8,t9]
    .linarith only[bad,height,pos,t0,t10,t13,t14,t2,t25,t30,t9]
  .obtain t30|t30|t30|t30:=t30
   .linarith only[bad,height,pos,t0,t10,t14,t16,t2,t25,t26,t30]
   .linarith only[bad,height,pos,t0,t10,t14,t16,t2,t25,t26,t30]
   .linarith only[bad,height,pos,t0,t10,t14,t2,t24,t25,t26,t30,t7,t8,t9]
   .linarith only[bad,height,pos,t0,t10,t13,t14,t2,t25,t30,t9]
 .obtain t17|t17|t17:=t17
  .linarith only[bad,gi,height,pos,pr9,pv,t0,t10,t16,t17,t25]
  .obtain t30|t30|t30|t30:=t30
   .linarith only[height,t17,t30]
   .linarith only[bad,gi,pos,pr9,pv,t0,t10,t17,t30,t9]
   .linarith only[bad,gi,height,pa,pos,pv,t0,t10,t13,t24,t25,t30,t7,t9]
   .linarith only[bad,height,pos,pv,t10,t13,t2,t25,t3,t30,t9]
  .linarith only[bad,gi,height,pos,pr9,pv,t0,t10,t13,t17,t25]
private theorem edgeRate9x393c3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 {δ:ℤ} (pole9:δ=0 \/ (δ=1 /\ v=0 /\ 3<=a /\ 2-i<=r /\ 2+e-2*i<=r)) (act:0<g -> i<=e) (cash9:g=0 -> 20*k+10*w-30*r-60-46*i<=fund) (height:h=32) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) :
  658*δ<=edgeRate9x393.value i v k r e g c x D+31*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have hg:0<g:=by clear * - t13 height; omega
 have gi:=act hg
 suffices answer:658*δ<=1568*r-1568*e-945*g+1383*i-1911*v+630*D+1911*e+473*c+30*x+31*fund by
  simp only[EdgeRate70.value,edgeRate9x393,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=658*δ-1-(1568*r-1568*e-945*g+1383*i-1911*v+630*D+1911*e+473*c+30*x+31*fund):=by clear * - hn;omega
 rcases pole9 with rfl|⟨rfl,pv,pa,pr9,ps9⟩
 .obtain zz0|zz0:=lt_or_ge ((r-e)/2) (45:ℤ)
  .obtain t18|t18|t18|t18:=t18
   .linarith only[bad,floor,height,t1,t10,t11,t12,t16,t18,t2,t24,t25,t3,t4,t7,t8,t9,zz0]
   .linarith only[bad,height,pos,t0,t10,t13,t18,t24,t25,t3,t5,t8,t9]
   .linarith only[bad,height,pos,t10,t11,t12,t13,t18,t2,t24,t4,t7,t8,t9,zz0]
   .linarith only[bad,floor,height,t1,t10,t11,t16,t18,t2,t24,t25,t3,t8,t9]
  .obtain t15|t15:=t15
   .linarith only[bad,floor,height,pos,t0,t1,t10,t11,t14,t15,t16,t2,t24,t25,t3,t7,t8,t9]
   .linarith only[bad,height,pos,t0,t10,t11,t12,t14,t15,t16,zz0]
 .obtain t18|t18|t18|t18:=t18
  .linarith only[bad,floor,height,pa,pos,pv,t0,t10,t11,t16,t18,t2,t24,t26,t3,t7,t9]
  .linarith only[bad,pa,pos,pv,t0,t10,t18,t24,t25,t3,t5,t9]
  .linarith only[bad,height,pa,pos,pv,t0,t10,t11,t13,t18,t24,t3,t7,t9]
  .linarith only[bad,floor,height,pa,pv,t10,t11,t16,t18,t2,t24,t26,t3,t9]
theorem edgeRate9x393good (height:h=32) : edgeRate9x393.GoodP9 31 658 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts act δ pole9 fund pos floor cash9
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact edgeRate9x393c0 base cur pole9 act cash9 height pos floor
 .exact edgeRate9x393c1 base cur pole9 act cash9 height pos floor
 .exact edgeRate9x393c2 base cur pole9 act cash9 height pos floor
 .exact edgeRate9x393c3 base cur pole9 act cash9 height pos floor
end
theorem polePay9x393 {x:ℕ->ℚ} {h H y m:ℤ} {db dp τ:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (po:PoleLedger9 x h H y m db dp fund τ) (heq:H=128) (jcap:512*m<=28735+176*y):PoleHyp9x393 x db dp fund τ:=by
 have hh:=ac.hh
 have yd:=ac.yd
 have fee:=Int.cast_le (R:=ℚ).mpr jcap
 push_cast at fee
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,charge9,dn,bcap,refund,pay⟩:=
    po.duePole9 edgeRate9x393 31 658 (edgeRate9x393good (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,edgeRate9x393] at pay
 have cap75:=Int.cast_le (R:=ℚ).mpr pay
 have dh75:=Int.cast_le (R:=ℚ).mpr (show d<= -32 by omega)
 push_cast at cap75 dh75
 unfold PoleHyp9x393
 have hq: (h:ℚ)=32:=by exact_mod_cast (show h=32 by omega)
 unfold yDegree at ie ic charge9 bcap yd ⊢
 linarith only[ii,iv,ik,ir,ie,ig,ic,cap75,dh75,bcap,fee,yd,refund,charge9,hq]
section
def edgeRate9x440 : EdgeRate70 :=⟨0,1638,-1638,-987,1435,-2000,658,1972,494,33⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem edgeRate9x440c0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 {δ:ℤ} (pole9:δ=0 \/ (δ=1 /\ v=0 /\ 3<=a /\ 2-i<=r /\ 2+e-2*i<=r)) (act:0<g -> i<=e) (cash9:g=0 -> 20*k+10*w-30*r-60-46*i<=fund) (height:h=32) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) :
  639*δ<=edgeRate9x440.value i v k r e g c x D+32*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have hg:¬0<g:=by clear * - t13 height; omega
 have zero9:=cash9 (by clear * - t13;omega)
 suffices answer:639*δ<=1638*r-1638*e-987*g+1435*i-2000*v+658*D+494*c+33*x+32*fund by
  simp only[EdgeRate70.value,edgeRate9x440,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=639*δ-1-(1638*r-1638*e-987*g+1435*i-2000*v+658*D+494*c+33*x+32*fund):=by clear * - hn;omega
 rcases pole9 with rfl|⟨rfl,pv,pa,pr9,ps9⟩
 .obtain zz0|zz0:=lt_or_ge ((r-e)/2) (0:ℤ)
  .linarith only[t12,t4,t5,zz0]
  .obtain zz1|zz1:=lt_or_ge ((r-e)/2) (1:ℤ)
   .obtain t16|t16:=t16
    .obtain t15|t15:=t15
     .obtain t22|t22|t22:=t22
      .linarith only[bad,pos,t0,t10,t12,t13,t16,t22,t9,zz0]
      .linarith only[height,t1,t12,t15,t2,t22,t4,t6,zz1]
      .obtain t20|t20|t20|t20:=t20
       .linarith only[bad,pos,t0,t10,t12,t13,t16,t20,t9,zz0]
       .linarith only[bad,height,pos,t0,t10,t11,t12,t13,t2,t20,t22,t3,t4,t9,zz0]
       .linarith only[bad,floor,height,t0,t10,t11,t12,t13,t14,t16,t20,t4,t9,zz0]
       .linarith only[bad,height,t11,t12,t13,t14,t16,t2,t20,t22,t4,t9,zero9,zz0]
     .obtain t22|t22|t22:=t22
      .linarith only[bad,pos,t0,t10,t12,t13,t16,t22,t9,zz0]
      .linarith only[bad,height,pos,t0,t10,t11,t13,t15,t2,t22,t4,t9]
      .obtain t20|t20|t20|t20:=t20
       .linarith only[bad,pos,t0,t10,t12,t13,t16,t20,t9,zz0]
       .linarith only[bad,height,pos,t0,t10,t11,t13,t15,t2,t20,t4,t9]
       .linarith only[bad,floor,height,t0,t10,t11,t12,t13,t14,t16,t20,t4,t9,zz0]
       .linarith only[bad,height,t11,t12,t13,t14,t16,t2,t20,t22,t4,t9,zero9,zz0]
    .linarith only[t12,t16,t4,zz1]
   .obtain t16|t16:=t16
    .obtain t15|t15:=t15
     .obtain t22|t22|t22:=t22
      .linarith only[bad,pos,t0,t10,t12,t13,t2,t22,t9,zz1]
      .linarith only[bad,height,pos,t10,t11,t13,t15,t16,t2,t22,t4,t6,t9]
      .obtain t20|t20|t20|t20:=t20
       .linarith only[bad,pos,t0,t10,t12,t13,t2,t20,t9,zz1]
       .linarith only[bad,height,pos,t0,t10,t11,t12,t13,t2,t20,t22,t3,t4,t9,zz1]
       .linarith only[bad,floor,height,t0,t10,t11,t12,t13,t14,t16,t20,t4,t9,zz0]
       .linarith only[bad,height,t11,t12,t13,t14,t16,t2,t20,t22,t4,t9,zero9,zz1]
     .obtain t22|t22|t22:=t22
      .linarith only[bad,pos,t0,t10,t12,t13,t2,t22,t9,zz1]
      .linarith only[bad,height,pos,t0,t10,t11,t13,t15,t2,t22,t4,t9]
      .obtain t20|t20|t20|t20:=t20
       .linarith only[bad,pos,t0,t10,t12,t13,t2,t20,t9,zz1]
       .linarith only[bad,height,pos,t0,t10,t11,t13,t15,t2,t20,t4,t9]
       .linarith only[bad,floor,height,t0,t10,t11,t12,t13,t14,t16,t20,t4,t9,zz0]
       .linarith only[bad,height,t11,t12,t13,t14,t16,t2,t20,t22,t4,t9,zero9,zz1]
    .obtain t15|t15:=t15
     .obtain t22|t22|t22:=t22
      .linarith only[bad,pos,t0,t10,t12,t13,t2,t22,t9,zz1]
      .linarith only[bad,height,pos,t1,t10,t11,t13,t15,t2,t22,t4,t7,t9]
      .obtain t20|t20|t20|t20:=t20
       .linarith only[bad,pos,t0,t10,t12,t13,t2,t20,t9,zz1]
       .linarith only[bad,height,pos,t0,t10,t11,t13,t16,t2,t20,t22,t4,t9]
       .linarith only[bad,height,t0,t10,t11,t12,t13,t16,t2,t20,t4,t9,zero9,zz1]
       .linarith only[bad,height,t0,t11,t12,t13,t16,t2,t20,t22,t4,t9,zero9,zz1]
     .obtain t22|t22|t22:=t22
      .linarith only[bad,pos,t0,t10,t12,t13,t2,t22,t9,zz1]
      .linarith only[bad,height,pos,t0,t10,t11,t13,t15,t2,t22,t4,t9]
      .obtain t20|t20|t20|t20:=t20
       .linarith only[bad,pos,t0,t10,t12,t13,t2,t20,t9,zz1]
       .linarith only[bad,height,pos,t0,t10,t11,t13,t15,t2,t20,t4,t9]
       .linarith only[bad,height,t0,t10,t11,t12,t13,t16,t2,t20,t4,t9,zero9,zz1]
       .linarith only[bad,height,t0,t11,t12,t13,t16,t2,t20,t22,t4,t9,zero9,zz1]
 .obtain t15|t15:=t15
  .obtain t22|t22|t22:=t22
   .linarith only[bad,pos,pr9,pv,t10,t13,t2,t22,t4,t9]
   .linarith only[bad,height,pos,pv,t10,t11,t13,t15,t2,t22,t4,t6,t9]
   .obtain t20|t20|t20|t20:=t20
    .linarith only[bad,pos,pr9,pv,t10,t13,t2,t20,t4,t9]
    .linarith only[bad,height,pos,pv,t10,t11,t13,t15,t2,t20,t4,t6,t9]
    .linarith only[bad,height,pr9,pv,t10,t11,t13,t14,t2,t20,t4,t9,zero9]
    .linarith only[bad,height,pr9,pv,t11,t13,t14,t2,t20,t22,t4,t9,zero9]
  .obtain t22|t22|t22:=t22
   .linarith only[bad,pos,pr9,pv,t10,t13,t2,t22,t4,t9]
   .linarith only[bad,height,pos,pv,t0,t10,t11,t13,t15,t22,t4,t9]
   .obtain t20|t20|t20|t20:=t20
    .linarith only[bad,pos,pr9,pv,t10,t13,t2,t20,t4,t9]
    .linarith only[height,t20,t22]
    .linarith only[bad,height,pr9,pv,t10,t11,t13,t14,t2,t20,t4,t9,zero9]
    .linarith only[bad,height,pr9,pv,t11,t13,t14,t2,t20,t22,t4,t9,zero9]
private theorem edgeRate9x440c1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 {δ:ℤ} (pole9:δ=0 \/ (δ=1 /\ v=0 /\ 3<=a /\ 2-i<=r /\ 2+e-2*i<=r)) (act:0<g -> i<=e) (cash9:g=0 -> 20*k+10*w-30*r-60-46*i<=fund) (height:h=32) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) :
  639*δ<=edgeRate9x440.value i v k r e g c x D+32*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have hg:0<g:=by clear * - t13 height; omega
 have gi:=act hg
 suffices answer:639*δ<=1638*r-1638*e-987*g+1435*i-2000*v+658*D+1972*e+494*c+33*x+32*fund by
  simp only[EdgeRate70.value,edgeRate9x440,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=639*δ-1-(1638*r-1638*e-987*g+1435*i-2000*v+658*D+1972*e+494*c+33*x+32*fund):=by clear * - hn;omega
 rcases pole9 with rfl|⟨rfl,pv,pa,pr9,ps9⟩
 .linarith only[bad,height,pos,t0,t10,t11,t13,t2,t24,t3,t9]
 .linarith only[bad,height,pos,pv,t0,t10,t11,t13,t24,t3,t9]
private theorem edgeRate9x440c2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 {δ:ℤ} (pole9:δ=0 \/ (δ=1 /\ v=0 /\ 3<=a /\ 2-i<=r /\ 2+e-2*i<=r)) (act:0<g -> i<=e) (cash9:g=0 -> 20*k+10*w-30*r-60-46*i<=fund) (height:h=32) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) :
  639*δ<=edgeRate9x440.value i v k r e g c x D+32*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have hg:0<g:=by clear * - t13 height; omega
 have gi:=act hg
 suffices answer:639*δ<=1638*r-1638*e-987*g+1435*i-2000*v+658*D+1972*e+494*c+33*x+32*fund by
  simp only[EdgeRate70.value,edgeRate9x440,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=639*δ-1-(1638*r-1638*e-987*g+1435*i-2000*v+658*D+1972*e+494*c+33*x+32*fund):=by clear * - hn;omega
 rcases pole9 with rfl|⟨rfl,pv,pa,pr9,ps9⟩
 .obtain t27|t27:=t27
  .obtain t17|t17|t17:=t17
   .linarith only[bad,gi,height,pos,t0,t10,t16,t17,t25,t27,t5]
   .obtain t30|t30|t30|t30:=t30
    .linarith only[height,t17,t30]
    .linarith only[bad,gi,pos,t0,t10,t16,t17,t27,t30,t5]
    .linarith only[bad,gi,height,pos,t0,t10,t13,t24,t25,t27,t30,t7,t8,t9]
    .linarith only[bad,height,pos,t0,t10,t13,t14,t2,t25,t30,t9]
   .linarith only[bad,gi,pos,t0,t10,t17,t25,t27,t5,t9]
  .obtain t17|t17|t17:=t17
   .linarith only[bad,height,pos,t0,t10,t14,t16,t17,t2,t25,t27]
   .obtain t30|t30|t30|t30:=t30
    .linarith only[height,t17,t30]
    .linarith only[bad,pos,t0,t10,t14,t16,t17,t2,t27,t30]
    .linarith only[bad,height,pos,t0,t10,t13,t14,t2,t24,t25,t30,t7,t8,t9]
    .linarith only[bad,height,pos,t0,t10,t13,t14,t2,t25,t30,t9]
   .linarith only[bad,height,pos,t0,t10,t13,t14,t17,t2,t25,t27]
 .obtain t17|t17|t17:=t17
  .linarith only[bad,gi,height,pos,pr9,pv,t0,t10,t16,t17,t25]
  .obtain t30|t30|t30|t30:=t30
   .linarith only[height,t17,t30]
   .linarith only[bad,gi,pos,pr9,pv,t0,t10,t17,t30,t9]
   .linarith only[bad,gi,height,pa,pos,pv,t0,t10,t13,t24,t25,t30,t7,t9]
   .linarith only[bad,height,pos,pv,t10,t13,t2,t25,t3,t30,t9]
  .linarith only[bad,gi,height,pos,pr9,pv,t0,t10,t13,t17,t25]
private theorem edgeRate9x440c3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 {δ:ℤ} (pole9:δ=0 \/ (δ=1 /\ v=0 /\ 3<=a /\ 2-i<=r /\ 2+e-2*i<=r)) (act:0<g -> i<=e) (cash9:g=0 -> 20*k+10*w-30*r-60-46*i<=fund) (height:h=32) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) :
  639*δ<=edgeRate9x440.value i v k r e g c x D+32*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have hg:0<g:=by clear * - t13 height; omega
 have gi:=act hg
 suffices answer:639*δ<=1638*r-1638*e-987*g+1435*i-2000*v+658*D+1972*e+494*c+33*x+32*fund by
  simp only[EdgeRate70.value,edgeRate9x440,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=639*δ-1-(1638*r-1638*e-987*g+1435*i-2000*v+658*D+1972*e+494*c+33*x+32*fund):=by clear * - hn;omega
 rcases pole9 with rfl|⟨rfl,pv,pa,pr9,ps9⟩
 .obtain zz0|zz0:=lt_or_ge ((r-e)/2) (45:ℤ)
  .obtain t18|t18|t18|t18:=t18
   .linarith only[bad,floor,height,t1,t10,t11,t12,t16,t18,t2,t24,t25,t3,t4,t7,t8,t9,zz0]
   .linarith only[bad,height,pos,t0,t10,t13,t18,t24,t25,t3,t5,t8,t9]
   .linarith only[bad,height,pos,t10,t11,t12,t13,t18,t2,t24,t4,t7,t8,t9,zz0]
   .linarith only[bad,floor,height,t1,t10,t11,t16,t18,t2,t24,t25,t3,t8,t9]
  .obtain t15|t15:=t15
   .linarith only[bad,floor,height,pos,t0,t1,t10,t11,t14,t15,t16,t2,t24,t25,t3,t7,t8,t9]
   .linarith only[bad,height,pos,t0,t10,t11,t12,t14,t15,t16,t2,zz0]
 .obtain t18|t18|t18|t18:=t18
  .linarith only[bad,floor,height,pa,pos,pv,t0,t10,t11,t16,t18,t2,t24,t26,t3,t7,t9]
  .linarith only[bad,pa,pos,pv,t0,t10,t18,t24,t25,t3,t5,t9]
  .linarith only[bad,height,pa,pos,pv,t0,t10,t11,t13,t18,t24,t3,t7,t9]
  .linarith only[bad,floor,height,pa,pv,t10,t11,t16,t18,t2,t24,t26,t3,t9]
theorem edgeRate9x440good (height:h=32) : edgeRate9x440.GoodP9 32 639 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts act δ pole9 fund pos floor cash9
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact edgeRate9x440c0 base cur pole9 act cash9 height pos floor
 .exact edgeRate9x440c1 base cur pole9 act cash9 height pos floor
 .exact edgeRate9x440c2 base cur pole9 act cash9 height pos floor
 .exact edgeRate9x440c3 base cur pole9 act cash9 height pos floor
end
theorem polePay9x440 {x:ℕ->ℚ} {h H y m:ℤ} {db dp τ:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (po:PoleLedger9 x h H y m db dp fund τ) (heq:H=128) (jcap:1000*(m:ℚ)<=899376+246*(y:ℚ)-276*((x 18-x 19)/2)):PoleHyp9x440 x db dp fund τ:=by
 have hh:=ac.hh
 have yd:=ac.yd
 have fee:=jcap
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,charge9,dn,bcap,refund,pay⟩:=
    po.duePole9 edgeRate9x440 32 639 (edgeRate9x440good (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,edgeRate9x440] at pay
 have cap75:=Int.cast_le (R:=ℚ).mpr pay
 have dh75:=Int.cast_le (R:=ℚ).mpr (show d<= -32 by omega)
 push_cast at cap75 dh75
 unfold PoleHyp9x440
 have hq: (h:ℚ)=32:=by exact_mod_cast (show h=32 by omega)
 unfold yDegree at ie ic charge9 bcap yd ⊢
 linarith only[ii,iv,ik,ir,ie,ig,ic,cap75,dh75,bcap,fee,yd,refund,charge9,hq]
section
def edgeRate9x439 : EdgeRate70 :=⟨0,1578,-1578,-951,1361,-1962,634,1961,476,32⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem edgeRate9x439c0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 {δ:ℤ} (pole9:δ=0 \/ (δ=1 /\ v=0 /\ 3<=a /\ 2-i<=r /\ 2+e-2*i<=r)) (act:0<g -> i<=e) (cash9:g=0 -> 20*k+10*w-30*r-60-46*i<=fund) (height:h=32) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) :
  776*δ<=edgeRate9x439.value i v k r e g c x D+31*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have hg:¬0<g:=by clear * - t13 height; omega
 have zero9:=cash9 (by clear * - t13;omega)
 suffices answer:776*δ<=1578*r-1578*e-951*g+1361*i-1962*v+634*D+476*c+32*x+31*fund by
  simp only[EdgeRate70.value,edgeRate9x439,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=776*δ-1-(1578*r-1578*e-951*g+1361*i-1962*v+634*D+476*c+32*x+31*fund):=by clear * - hn;omega
 rcases pole9 with rfl|⟨rfl,pv,pa,pr9,ps9⟩
 .obtain zz0|zz0:=lt_or_ge ((r-e)/2) (0:ℤ)
  .linarith only[t12,t4,t5,zz0]
  .obtain zz1|zz1:=lt_or_ge ((r-e)/2) (1:ℤ)
   .obtain t16|t16:=t16
    .obtain t15|t15:=t15
     .obtain t22|t22|t22:=t22
      .linarith only[bad,pos,t0,t10,t12,t13,t16,t22,t9,zz0]
      .linarith only[height,t1,t12,t15,t2,t22,t4,t6,zz1]
      .obtain t20|t20|t20|t20:=t20
       .linarith only[bad,pos,t0,t10,t12,t13,t16,t20,t9,zz0]
       .linarith only[height,t1,t12,t15,t2,t20,t4,t6,zz1]
       .linarith only[bad,height,t10,t11,t12,t13,t14,t16,t2,t20,t4,t9,zero9,zz0]
       .linarith only[bad,height,t11,t12,t13,t14,t16,t2,t20,t22,t4,t9,zero9,zz0]
     .obtain t22|t22|t22:=t22
      .linarith only[bad,pos,t0,t10,t12,t13,t16,t22,t9,zz0]
      .linarith only[height,t12,t15,t22,t4,zz1]
      .obtain t20|t20|t20|t20:=t20
       .linarith only[bad,pos,t0,t10,t12,t13,t16,t20,t9,zz0]
       .linarith only[height,t20,t22]
       .linarith only[bad,height,t10,t11,t12,t13,t14,t16,t2,t20,t4,t9,zero9,zz0]
       .linarith only[bad,height,t11,t12,t13,t14,t16,t2,t20,t22,t4,t9,zero9,zz0]
    .linarith only[t12,t16,t4,zz1]
   .obtain t15|t15:=t15
    .obtain t22|t22|t22:=t22
     .linarith only[bad,pos,t0,t10,t12,t13,t2,t22,t9,zz1]
     .linarith only[bad,height,pos,t0,t10,t11,t13,t15,t2,t22,t4,t6,t9]
     .obtain t20|t20|t20|t20:=t20
      .linarith only[bad,pos,t0,t10,t12,t13,t2,t20,t9,zz1]
      .linarith only[bad,floor,height,t0,t10,t11,t12,t13,t2,t20,t22,t3,t4,t7,t9,zz1]
      .linarith only[bad,height,t0,t10,t11,t12,t13,t14,t2,t20,t4,t9,zero9,zz1]
      .linarith only[bad,height,t0,t11,t12,t13,t14,t2,t20,t22,t4,t9,zero9,zz1]
    .obtain t22|t22|t22:=t22
     .linarith only[bad,pos,t0,t10,t12,t13,t2,t22,t9,zz1]
     .linarith only[bad,height,pos,t0,t10,t11,t13,t15,t2,t22,t4,t9]
     .obtain t20|t20|t20|t20:=t20
      .linarith only[bad,pos,t0,t10,t12,t13,t2,t20,t9,zz1]
      .linarith only[bad,floor,height,t0,t10,t11,t12,t13,t2,t20,t22,t3,t4,t7,t9,zz1]
      .linarith only[bad,height,t0,t10,t11,t12,t13,t14,t2,t20,t4,t9,zero9,zz1]
      .linarith only[bad,height,t0,t11,t12,t13,t14,t2,t20,t22,t4,t9,zero9,zz1]
 .obtain t15|t15:=t15
  .obtain t22|t22|t22:=t22
   .linarith only[bad,pos,pr9,pv,t10,t13,t2,t22,t4,t9]
   .linarith only[bad,height,pos,pv,t10,t11,t13,t15,t2,t22,t4,t6,t9]
   .obtain t20|t20|t20|t20:=t20
    .linarith only[bad,pos,pr9,pv,t10,t13,t2,t20,t4,t9]
    .linarith only[bad,height,pos,pv,t10,t11,t13,t15,t2,t20,t4,t6,t9]
    .linarith only[bad,height,pr9,pv,t10,t11,t13,t14,t2,t20,t4,t9,zero9]
    .linarith only[bad,height,pr9,pv,t11,t13,t14,t2,t20,t22,t4,t9,zero9]
  .obtain t22|t22|t22:=t22
   .linarith only[bad,pos,pr9,pv,t10,t13,t2,t22,t4,t9]
   .linarith only[bad,height,pos,pv,t0,t10,t11,t13,t15,t22,t4,t9]
   .obtain t20|t20|t20|t20:=t20
    .linarith only[bad,pos,pr9,pv,t10,t13,t2,t20,t4,t9]
    .linarith only[height,t20,t22]
    .linarith only[bad,height,pr9,pv,t10,t11,t13,t14,t2,t20,t4,t9,zero9]
    .linarith only[bad,height,pr9,pv,t11,t13,t14,t2,t20,t22,t4,t9,zero9]
private theorem edgeRate9x439c1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 {δ:ℤ} (pole9:δ=0 \/ (δ=1 /\ v=0 /\ 3<=a /\ 2-i<=r /\ 2+e-2*i<=r)) (act:0<g -> i<=e) (cash9:g=0 -> 20*k+10*w-30*r-60-46*i<=fund) (height:h=32) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) :
  776*δ<=edgeRate9x439.value i v k r e g c x D+31*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have hg:0<g:=by clear * - t13 height; omega
 have gi:=act hg
 suffices answer:776*δ<=1578*r-1578*e-951*g+1361*i-1962*v+634*D+1961*e+476*c+32*x+31*fund by
  simp only[EdgeRate70.value,edgeRate9x439,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=776*δ-1-(1578*r-1578*e-951*g+1361*i-1962*v+634*D+1961*e+476*c+32*x+31*fund):=by clear * - hn;omega
 rcases pole9 with rfl|⟨rfl,pv,pa,pr9,ps9⟩
 .linarith only[bad,height,pos,t0,t10,t11,t13,t2,t24,t3,t9]
 .linarith only[bad,height,pos,pv,t0,t10,t11,t13,t24,t3,t9]
private theorem edgeRate9x439c2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 {δ:ℤ} (pole9:δ=0 \/ (δ=1 /\ v=0 /\ 3<=a /\ 2-i<=r /\ 2+e-2*i<=r)) (act:0<g -> i<=e) (cash9:g=0 -> 20*k+10*w-30*r-60-46*i<=fund) (height:h=32) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) :
  776*δ<=edgeRate9x439.value i v k r e g c x D+31*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have hg:0<g:=by clear * - t13 height; omega
 have gi:=act hg
 suffices answer:776*δ<=1578*r-1578*e-951*g+1361*i-1962*v+634*D+1961*e+476*c+32*x+31*fund by
  simp only[EdgeRate70.value,edgeRate9x439,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=776*δ-1-(1578*r-1578*e-951*g+1361*i-1962*v+634*D+1961*e+476*c+32*x+31*fund):=by clear * - hn;omega
 rcases pole9 with rfl|⟨rfl,pv,pa,pr9,ps9⟩
 .obtain t15|t15:=t15
  .obtain t17|t17|t17:=t17
   .obtain t27|t27:=t27
    .linarith only[bad,gi,height,pos,t0,t10,t16,t17,t25,t27,t5]
    .linarith only[bad,height,pos,t0,t10,t14,t16,t17,t2,t25,t27]
   .linarith only[height,t15,t17]
   .linarith only[bad,height,pos,t0,t10,t14,t15,t17,t2,t25,t5]
  .obtain t30|t30|t30|t30:=t30
   .linarith only[height,t15,t30]
   .obtain t27|t27:=t27
    .linarith only[bad,pos,t0,t10,t14,t15,t27,t30,t5,t9]
    .linarith only[bad,pos,t0,t10,t14,t15,t2,t27,t30,t9]
   .linarith only[bad,height,pos,t0,t10,t13,t14,t16,t2,t24,t28,t30,t7,t8]
   .linarith only[bad,height,pos,t0,t10,t13,t14,t2,t25,t30,t9]
 .obtain t17|t17|t17:=t17
  .linarith only[bad,gi,height,pos,pr9,pv,t0,t10,t16,t17,t25]
  .obtain t30|t30|t30|t30:=t30
   .linarith only[height,t17,t30]
   .linarith only[bad,pos,pr9,pv,t10,t17,t2,t3,t30,t9]
   .linarith only[bad,gi,height,pa,pos,pv,t0,t10,t13,t24,t28,t30,t7,t9]
   .linarith only[bad,gi,height,pos,pv,t0,t10,t13,t16,t25,t30]
  .linarith only[bad,gi,height,pos,pv,t0,t10,t13,t17,t25,t5]
private theorem edgeRate9x439c3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 {δ:ℤ} (pole9:δ=0 \/ (δ=1 /\ v=0 /\ 3<=a /\ 2-i<=r /\ 2+e-2*i<=r)) (act:0<g -> i<=e) (cash9:g=0 -> 20*k+10*w-30*r-60-46*i<=fund) (height:h=32) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) :
  776*δ<=edgeRate9x439.value i v k r e g c x D+31*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have hg:0<g:=by clear * - t13 height; omega
 have gi:=act hg
 suffices answer:776*δ<=1578*r-1578*e-951*g+1361*i-1962*v+634*D+1961*e+476*c+32*x+31*fund by
  simp only[EdgeRate70.value,edgeRate9x439,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=776*δ-1-(1578*r-1578*e-951*g+1361*i-1962*v+634*D+1961*e+476*c+32*x+31*fund):=by clear * - hn;omega
 rcases pole9 with rfl|⟨rfl,pv,pa,pr9,ps9⟩
 .obtain zz0|zz0:=lt_or_ge ((r-e)/2) (45:ℤ)
  .obtain t18|t18|t18|t18:=t18
   .linarith only[bad,floor,height,t1,t10,t11,t14,t18,t2,t24,t25,t7,t8,t9]
   .linarith only[bad,floor,gi,height,t1,t10,t13,t18,t2,t24,t25,t7,t8,t9]
   .linarith only[bad,height,pos,t10,t11,t12,t13,t18,t2,t24,t4,t7,t8,t9,zz0]
   .linarith only[bad,floor,height,t1,t10,t11,t16,t18,t2,t24,t25,t3,t8,t9]
  .obtain t15|t15:=t15
   .linarith only[bad,floor,height,t1,t10,t11,t14,t15,t2,t24,t25,t7,t8,t9]
   .linarith only[bad,height,pos,t0,t10,t11,t12,t14,t15,t16,t2,zz0]
 .obtain t18|t18|t18|t18:=t18
  .linarith only[bad,floor,height,pa,pos,pv,t0,t10,t11,t16,t18,t2,t24,t26,t3,t7,t9]
  .linarith only[bad,pa,pos,pv,t0,t10,t18,t24,t25,t3,t5,t9]
  .linarith only[bad,height,pa,pos,pv,t0,t10,t11,t13,t18,t24,t3,t7,t9]
  .linarith only[bad,floor,height,pa,pv,t10,t11,t16,t18,t2,t24,t26,t3,t9]
theorem edgeRate9x439good (height:h=32) : edgeRate9x439.GoodP9 31 776 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts act δ pole9 fund pos floor cash9
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact edgeRate9x439c0 base cur pole9 act cash9 height pos floor
 .exact edgeRate9x439c1 base cur pole9 act cash9 height pos floor
 .exact edgeRate9x439c2 base cur pole9 act cash9 height pos floor
 .exact edgeRate9x439c3 base cur pole9 act cash9 height pos floor
end
theorem polePay9x439 {x:ℕ->ℚ} {h H y m:ℤ} {db dp τ:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (po:PoleLedger9 x h H y m db dp fund τ) (heq:H=128) (jcap:1000*(m:ℚ)<=899376+246*(y:ℚ)-276*((x 18-x 19)/2)):PoleHyp9x439 x db dp fund τ:=by
 have hh:=ac.hh
 have yd:=ac.yd
 have fee:=jcap
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,charge9,dn,bcap,refund,pay⟩:=
    po.duePole9 edgeRate9x439 31 776 (edgeRate9x439good (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,edgeRate9x439] at pay
 have cap75:=Int.cast_le (R:=ℚ).mpr pay
 have dh75:=Int.cast_le (R:=ℚ).mpr (show d<= -32 by omega)
 push_cast at cap75 dh75
 unfold PoleHyp9x439
 have hq: (h:ℚ)=32:=by exact_mod_cast (show h=32 by omega)
 unfold yDegree at ie ic charge9 bcap yd ⊢
 linarith only[ii,iv,ik,ir,ie,ig,ic,cap75,dh75,bcap,fee,yd,refund,charge9,hq]
section
def edgeRate9x9439 : EdgeRate70 :=⟨0,1605,-1605,-954,1403,-1986,636,0,477,27⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem edgeRate9x9439c0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 {δ:ℤ} (pole9:δ=0 \/ (δ=1 /\ v=0 /\ 3<=a /\ 2-i<=r /\ 2+e-2*i<=r)) (act:0<g -> i<=e) (cash9:g=0 -> 20*k+10*w-30*r-60-46*i<=fund) (height:h=32) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) :
  635*δ<=edgeRate9x9439.value i v k r e g c x D+32*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have hg:¬0<g:=by clear * - t13 height; omega
 have zero9:=cash9 (by clear * - t13;omega)
 suffices answer:635*δ<=1605*r-1605*e-954*g+1403*i-1986*v+636*D+477*c+27*x+32*fund by
  simp only[EdgeRate70.value,edgeRate9x9439,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=635*δ-1-(1605*r-1605*e-954*g+1403*i-1986*v+636*D+477*c+27*x+32*fund):=by clear * - hn;omega
 rcases pole9 with rfl|⟨rfl,pv,pa,pr9,ps9⟩
 .obtain zz0|zz0:=lt_or_ge ((r-e)/2) (0:ℤ)
  .linarith only[t12,t4,t5,zz0]
  .obtain zz1|zz1:=lt_or_ge ((r-e)/2) (1:ℤ)
   .obtain t16|t16:=t16
    .obtain t15|t15:=t15
     .obtain t22|t22|t22:=t22
      .linarith only[bad,pos,t0,t10,t12,t13,t16,t22,t9,zz0]
      .linarith only[bad,height,pos,t0,t10,t11,t13,t15,t2,t22,t4,t6,t9]
      .obtain t20|t20|t20|t20:=t20
       .linarith only[bad,height,t10,t12,t13,t14,t16,t2,t20,t22,t4,t9,zero9,zz0]
       .linarith only[bad,height,pos,t0,t10,t11,t13,t15,t2,t20,t4,t6,t9]
       .linarith only[bad,height,t10,t11,t12,t13,t14,t16,t2,t20,t4,t9,zero9,zz0]
       .linarith only[bad,height,t11,t12,t13,t14,t16,t2,t20,t22,t4,t9,zero9,zz0]
     .obtain t22|t22|t22:=t22
      .linarith only[bad,pos,t0,t10,t12,t13,t16,t22,t9,zz0]
      .linarith only[height,t12,t15,t22,t4,zz1]
      .obtain t20|t20|t20|t20:=t20
       .linarith only[bad,pos,t0,t10,t12,t13,t16,t20,t9,zz0]
       .linarith only[height,t20,t22]
       .linarith only[bad,height,t10,t11,t12,t13,t14,t16,t2,t20,t4,t9,zero9,zz0]
       .linarith only[bad,height,t11,t12,t13,t14,t16,t2,t20,t22,t4,t9,zero9,zz0]
    .linarith only[t12,t16,t4,zz1]
   .obtain t15|t15:=t15
    .obtain t22|t22|t22:=t22
     .linarith only[bad,pos,t0,t10,t12,t13,t2,t22,t9,zz1]
     .linarith only[bad,height,pos,t0,t10,t11,t13,t15,t2,t22,t4,t6,t9]
     .obtain t20|t20|t20|t20:=t20
      .linarith only[bad,pos,t0,t10,t12,t13,t2,t20,t9,zz1]
      .linarith only[bad,height,pos,t0,t10,t11,t13,t15,t2,t20,t4,t6,t9]
      .linarith only[bad,height,t0,t10,t11,t12,t13,t2,t20,t4,t6,t9,zero9,zz1]
      .linarith only[bad,height,t0,t11,t12,t13,t14,t2,t20,t22,t4,t9,zero9,zz1]
    .obtain t22|t22|t22:=t22
     .linarith only[bad,pos,t0,t10,t12,t13,t2,t22,t9,zz1]
     .linarith only[bad,height,pos,t0,t10,t11,t13,t15,t2,t22,t4,t9]
     .obtain t20|t20|t20|t20:=t20
      .linarith only[bad,pos,t0,t10,t12,t13,t2,t20,t9,zz1]
      .linarith only[bad,height,pos,t0,t10,t11,t13,t15,t2,t20,t4,t9]
      .linarith only[bad,height,t0,t10,t11,t12,t13,t2,t20,t4,t6,t9,zero9,zz1]
      .linarith only[bad,height,t0,t11,t12,t13,t14,t2,t20,t22,t4,t9,zero9,zz1]
 .obtain t15|t15:=t15
  .obtain t22|t22|t22:=t22
   .linarith only[bad,pos,pr9,pv,t10,t13,t2,t22,t4,t9]
   .linarith only[bad,height,pos,pv,t10,t11,t13,t15,t2,t22,t4,t6,t9]
   .obtain t20|t20|t20|t20:=t20
    .linarith only[bad,pos,pr9,pv,t10,t13,t2,t20,t4,t9]
    .linarith only[bad,height,pos,pv,t10,t11,t13,t15,t2,t20,t4,t6,t9]
    .linarith only[bad,height,pr9,pv,t10,t11,t13,t14,t2,t20,t4,t9,zero9]
    .linarith only[bad,height,pr9,pv,t11,t13,t14,t2,t20,t22,t4,t9,zero9]
  .obtain t22|t22|t22:=t22
   .linarith only[bad,pos,pr9,pv,t10,t13,t2,t22,t4,t9]
   .linarith only[bad,height,pos,pv,t0,t10,t11,t13,t15,t22,t4,t9]
   .obtain t20|t20|t20|t20:=t20
    .linarith only[bad,pos,pr9,pv,t10,t13,t2,t20,t4,t9]
    .linarith only[height,t20,t22]
    .linarith only[bad,height,pr9,pv,t10,t11,t13,t14,t2,t20,t4,t9,zero9]
    .linarith only[bad,height,pr9,pv,t11,t13,t14,t2,t20,t22,t4,t9,zero9]
private theorem edgeRate9x9439c1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 {δ:ℤ} (pole9:δ=0 \/ (δ=1 /\ v=0 /\ 3<=a /\ 2-i<=r /\ 2+e-2*i<=r)) (act:0<g -> i<=e) (cash9:g=0 -> 20*k+10*w-30*r-60-46*i<=fund) (height:h=32) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) :
  635*δ<=edgeRate9x9439.value i v k r e g c x D+32*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have hg:0<g:=by clear * - t13 height; omega
 have gi:=act hg
 suffices answer:635*δ<=1605*r-1605*e-954*g+1403*i-1986*v+636*D+477*c+27*x+32*fund by
  simp only[EdgeRate70.value,edgeRate9x9439,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=635*δ-1-(1605*r-1605*e-954*g+1403*i-1986*v+636*D+477*c+27*x+32*fund):=by clear * - hn;omega
 rcases pole9 with rfl|⟨rfl,pv,pa,pr9,ps9⟩
 .linarith only[bad,height,pos,t0,t10,t11,t13,t2,t24,t4,t9]
 .linarith only[bad,height,pos,pv,t0,t10,t11,t13,t24,t4,t9]
private theorem edgeRate9x9439c2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 {δ:ℤ} (pole9:δ=0 \/ (δ=1 /\ v=0 /\ 3<=a /\ 2-i<=r /\ 2+e-2*i<=r)) (act:0<g -> i<=e) (cash9:g=0 -> 20*k+10*w-30*r-60-46*i<=fund) (height:h=32) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) :
  635*δ<=edgeRate9x9439.value i v k r e g c x D+32*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have hg:0<g:=by clear * - t13 height; omega
 have gi:=act hg
 suffices answer:635*δ<=1605*r-1605*e-954*g+1403*i-1986*v+636*D+477*c+27*x+32*fund by
  simp only[EdgeRate70.value,edgeRate9x9439,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=635*δ-1-(1605*r-1605*e-954*g+1403*i-1986*v+636*D+477*c+27*x+32*fund):=by clear * - hn;omega
 rcases pole9 with rfl|⟨rfl,pv,pa,pr9,ps9⟩
 .obtain zz0|zz0:=lt_or_ge ((r-e)/2) (1:ℤ)
  .obtain zz1|zz1:=lt_or_ge ((r-e)/2) (0:ℤ)
   .linarith only[t12,t4,t5,zz1]
   .obtain t27|t27:=t27
    .obtain t26|t26:=t26
     .obtain t17|t17|t17:=t17
      .linarith only[bad,pos,t0,t10,t12,t16,t17,t26,t27,zz1]
      .obtain t30|t30|t30|t30:=t30
       .linarith only[bad,height,pos,t0,t10,t12,t16,t17,t2,t25,t27,t30,t4,zz1]
       .linarith only[bad,pos,t0,t10,t12,t16,t17,t27,t30,zz1]
       .linarith only[height,t1,t12,t13,t2,t24,t30,t4,t7,t8,zz0]
       .linarith only[bad,height,pos,t0,t10,t13,t16,t2,t25,t30,t4]
      .linarith only[bad,height,pos,t0,t10,t12,t13,t17,t26,t27,zz1]
     .linarith only[height,t1,t12,t2,t26,t4,zz0]
    .linarith only[t12,t27,t4,zz0]
  .obtain t15|t15:=t15
   .obtain t26|t26:=t26
    .obtain t17|t17|t17:=t17
     .linarith only[bad,pos,t0,t10,t12,t16,t17,t2,t26,zz0]
     .linarith only[height,t15,t17]
     .linarith only[bad,height,pos,t0,t10,t12,t15,t17,t2,t25,t4,zz0]
    .linarith only[bad,height,pos,t0,t10,t15,t16,t2,t25,t26,t4]
   .obtain t30|t30|t30|t30:=t30
    .linarith only[bad,height,pos,t0,t10,t12,t15,t16,t2,t25,t30,t4,zz0]
    .linarith only[bad,pos,t0,t10,t12,t15,t16,t2,t30,zz0]
    .linarith only[bad,height,pos,t0,t10,t13,t2,t24,t28,t30,t4,t7,t8,t9]
    .linarith only[bad,height,pos,t0,t10,t13,t16,t2,t25,t30,t4]
 .obtain t26|t26:=t26
  .obtain t17|t17|t17:=t17
   .linarith only[bad,pos,pr9,pv,t10,t16,t17,t2,t26,t4]
   .obtain t30|t30|t30|t30:=t30
    .linarith only[bad,height,pos,ps9,pv,t10,t16,t17,t2,t25,t30,t4]
    .linarith only[bad,pos,ps9,pv,t10,t16,t17,t2,t30]
    .linarith only[bad,height,pa,pos,pv,t0,t10,t13,t16,t24,t25,t30,t4,t7]
    .linarith only[bad,height,pos,pv,t10,t13,t16,t2,t25,t30,t4]
   .linarith only[bad,height,pos,ps9,pv,t10,t13,t17,t2,t26]
  .obtain t30|t30|t30|t30:=t30
   .linarith only[bad,height,pos,pv,t10,t16,t2,t25,t26,t30,t4]
   .linarith only[bad,height,pos,pv,t10,t16,t2,t25,t26,t30,t4]
   .linarith only[bad,height,pa,pos,pv,t0,t10,t13,t16,t24,t25,t30,t4,t7]
   .linarith only[bad,height,pos,pv,t10,t13,t16,t2,t25,t30,t4]
private theorem edgeRate9x9439c3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 {δ:ℤ} (pole9:δ=0 \/ (δ=1 /\ v=0 /\ 3<=a /\ 2-i<=r /\ 2+e-2*i<=r)) (act:0<g -> i<=e) (cash9:g=0 -> 20*k+10*w-30*r-60-46*i<=fund) (height:h=32) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) :
  635*δ<=edgeRate9x9439.value i v k r e g c x D+32*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have hg:0<g:=by clear * - t13 height; omega
 have gi:=act hg
 suffices answer:635*δ<=1605*r-1605*e-954*g+1403*i-1986*v+636*D+477*c+27*x+32*fund by
  simp only[EdgeRate70.value,edgeRate9x9439,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=635*δ-1-(1605*r-1605*e-954*g+1403*i-1986*v+636*D+477*c+27*x+32*fund):=by clear * - hn;omega
 rcases pole9 with rfl|⟨rfl,pv,pa,pr9,ps9⟩
 .obtain zz0|zz0:=lt_or_ge ((r-e)/2) (45:ℤ)
  .obtain t18|t18|t18|t18:=t18
   .linarith only[bad,floor,height,t1,t10,t11,t12,t13,t16,t18,t2,t24,t25,t4,t7,t8,zz0]
   .linarith only[bad,floor,height,t1,t10,t13,t16,t18,t2,t24,t25,t4,t7,t8]
   .linarith only[bad,height,pos,t10,t11,t12,t13,t18,t2,t24,t4,t7,t8,t9,zz0]
   .linarith only[bad,floor,height,t1,t10,t11,t13,t16,t18,t2,t24,t25,t4,t8]
  .obtain t15|t15:=t15
   .linarith only[bad,floor,height,pos,t0,t1,t10,t11,t13,t15,t16,t2,t24,t25,t4,t7,t8]
   .linarith only[bad,height,pos,t0,t10,t11,t12,t15,t16,t2,zz0]
 .obtain t18|t18|t18|t18:=t18
  .linarith only[bad,floor,height,pa,pos,pv,t0,t10,t11,t16,t18,t2,t24,t26,t4,t7,t9]
  .linarith only[bad,height,pa,pos,t0,t1,t10,t13,t18,t24,t25,t4,t9]
  .linarith only[bad,height,pa,pos,pv,t0,t10,t11,t13,t18,t24,t4,t7,t9]
  .linarith only[bad,floor,height,pa,pv,t10,t11,t16,t18,t2,t24,t26,t4,t9]
theorem edgeRate9x9439good (height:h=32) : edgeRate9x9439.GoodP9 32 635 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts act δ pole9 fund pos floor cash9
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact edgeRate9x9439c0 base cur pole9 act cash9 height pos floor
 .exact edgeRate9x9439c1 base cur pole9 act cash9 height pos floor
 .exact edgeRate9x9439c2 base cur pole9 act cash9 height pos floor
 .exact edgeRate9x9439c3 base cur pole9 act cash9 height pos floor
end
theorem polePay9x9439 {x:ℕ->ℚ} {h H y m:ℤ} {db dp τ:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (po:PoleLedger9 x h H y m db dp fund τ) (heq:H=128) :PoleHyp9x9439 x db dp fund τ:=by
 have hh:=ac.hh
 have yd:=ac.yd
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,charge9,dn,bcap,refund,pay⟩:=
    po.duePole9 edgeRate9x9439 32 635 (edgeRate9x9439good (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,edgeRate9x9439] at pay
 have cap75:=Int.cast_le (R:=ℚ).mpr pay
 have dh75:=Int.cast_le (R:=ℚ).mpr (show d<= -32 by omega)
 push_cast at cap75 dh75
 unfold PoleHyp9x9439
 have hq: (h:ℚ)=32:=by exact_mod_cast (show h=32 by omega)
 unfold yDegree at ie ic charge9 bcap yd ⊢
 linarith only[ii,iv,ik,ir,ie,ig,ic,cap75,dh75,bcap,yd,refund,charge9,hq]
theorem uB8x {x:ℕ->ℚ} {h H y m:ℤ} {db dp τ:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (po:PoleLedger9 x h H y m db dp fund τ) (row:(H=128 /\ 256<=y /\ y<=8192 /\ 5*m<=400+2*y)) (wind78:EdgeWind32 x db dp fund):up6 x db dp fund τ:=by
 have ext74:=uCCg ac row
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,uhy⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyP (uB9X (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyP] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -32 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 256<=y by omega)
 have high:=Int.cast_le (R:=ℚ).mpr (show y<=8192 by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at cash ds low fee high
 right;right;right;right;right;right;right;right;left;refine ⟨wind78,?_⟩;refine ⟨?_,?_⟩
 .unfold EdgeLow128Price76
  rcases ac.extra76low hh yh with ⟨lo,cap⟩|⟨nl,nu,cap⟩|⟨nl,nu,cap⟩|⟨nl,nu,cap⟩|⟨nl,cap⟩
  .left
   refine ⟨?_,extra9x389 ac ⟨hh,yl,yh,uhy⟩ cap⟩
   have lo := Int.cast_le (R:=ℚ).mpr lo
   push_cast at lo
   linarith only[yd,lo]
  .right;left;refine ⟨?_,?_,?_⟩
   .have nl := Int.cast_le (R:=ℚ).mpr nl
    push_cast at nl
    linarith only[yd,nl]
   .have nu := Int.cast_le (R:=ℚ).mpr nu
    push_cast at nu
    linarith only[yd,nu]
   .exact extra9x390 ac ⟨hh,yl,yh,uhy⟩ cap
  .right;right;left;refine ⟨?_,?_,?_⟩
   .have nl := Int.cast_le (R:=ℚ).mpr nl
    push_cast at nl
    linarith only[yd,nl]
   .have nu := Int.cast_le (R:=ℚ).mpr nu
    push_cast at nu
    linarith only[yd,nu]
   .exact extra9x391 ac ⟨hh,yl,yh,uhy⟩ cap
  .right;right;right;left;refine ⟨?_,?_,?_⟩
   .have nl := Int.cast_le (R:=ℚ).mpr nl
    push_cast at nl
    linarith only[yd,nl]
   .have nu := Int.cast_le (R:=ℚ).mpr nu
    push_cast at nu
    linarith only[yd,nu]
   .exact extra9x392 ac ⟨hh,yl,yh,uhy⟩ cap
  .right;right;right;right;refine ⟨?_,?_⟩
   .have nl := Int.cast_le (R:=ℚ).mpr nl
    push_cast at nl
    linarith only[yd,nl]
   .exact polePay9x393 ac po hh cap
 refine ⟨?_,?_⟩
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75E210 144 (Q75E210good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,Q75E210] at pay
  have cv75:=Int.cast_le (R:=ℚ).mpr pay
  have dh75:=Int.cast_le (R:=ℚ).mpr (show d<= -32 by omega)
  push_cast at cv75 dh75
  linarith only[ii,iv,ik,ir,ie,ig,ic,cv75,dh75,bcap,fee,yd,refund]
 refine ⟨ext74,?_⟩;refine ⟨?_, ?_, ?_⟩
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uyB 1 (uB8a (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uyB] at pay
  have cap73:=Int.cast_le (R:=ℚ).mpr pay
  have dh73:=Int.cast_le (R:=ℚ).mpr (show d<= -32 by omega)
  push_cast at cap73 dh73
  unfold yDegree at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap73,dh73,bcap,fee,yd,refund]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uvo 9 (uAuF (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvo] at pay
  have cap73:=Int.cast_le (R:=ℚ).mpr pay
  have dh73:=Int.cast_le (R:=ℚ).mpr (show d<= -32 by omega)
  push_cast at cap73 dh73
  unfold yDegree at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap73,dh73,bcap,fee,yd,refund]
 refine ⟨⟨by linarith only[low,yd],by linarith only[high,yd],?_,?_,?_,?_,?_⟩,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uxq (uBUU (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uxq] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -32 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 256<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=8192 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvI (uApc (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvI] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -32 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 256<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=8192 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvJ (uApd (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvJ] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -32 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 256<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=8192 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvK (uApe (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvK] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -32 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 256<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=8192 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uyY 1 (uB98 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uyY] at pay
  have cap72:=Int.cast_le (R:=ℚ).mpr pay
  have dh72:=Int.cast_le (R:=ℚ).mpr (show d<= -32 by omega)
  push_cast at cap72 dh72
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap72,dh72,bcap,fee,yd,refund]
theorem uB8y {x:ℕ->ℚ} {h H y m:ℤ} {db dp τ:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (po:PoleLedger9 x h H y m db dp fund τ) (row:(H=128 /\ 8448<=y)) (wind78:EdgeWind33 x db dp fund):up6 x db dp fund τ:=by
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyQ (uB9Y (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyQ] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -32 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 8448<=y by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr mass
 push_cast at cash ds low fee
 right;right;right;right;right;right;right;right;right;left;refine ⟨wind78,?_⟩;refine ⟨?_,?_⟩
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75F105 0 (Q75F105good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,Q75F105] at pay
  have cv76:=Int.cast_le (R:=ℚ).mpr pay
  have dh76:=Int.cast_le (R:=ℚ).mpr (show d<= -32 by omega)
  push_cast at cv76 dh76
  linarith only[ii,iv,ik,ir,ie,ig,ic,cv76,dh76,bcap,yd,refund,fee]
 refine ⟨?_,?_⟩
 .unfold EdgeMid128Price76
  by_cases wide:10240<=y
  .left
   refine ⟨?_,polePay9x9439 ac po hh⟩
   have wide:=Int.cast_le (R:=ℚ).mpr wide
   push_cast at wide
   linarith only[yd,wide]
  right
  have cap:=po.shape hh yl (by omega)
  by_cases mid:9472<=y
  .left
   refine ⟨?_,polePay9x439 ac po hh cap⟩
   have mid:=Int.cast_le (R:=ℚ).mpr mid
   push_cast at mid
   linarith only[yd,mid]
  .right
   refine ⟨?_,polePay9x440 ac po hh cap⟩
   linarith only[yd,po.step hh yl]
 refine ⟨?_,?_⟩
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75E249 1423 (Q75E249good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,Q75E249] at pay
  have cv75:=Int.cast_le (R:=ℚ).mpr pay
  have dh75:=Int.cast_le (R:=ℚ).mpr (show d<= -32 by omega)
  push_cast at cv75 dh75
  linarith only[ii,iv,ik,ir,ie,ig,ic,cv75,dh75,bcap,fee,yd,refund]
 refine ⟨?_, ?_⟩
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uvo 9 (uAuF (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvo] at pay
  have cap73:=Int.cast_le (R:=ℚ).mpr pay
  have dh73:=Int.cast_le (R:=ℚ).mpr (show d<= -32 by omega)
  push_cast at cap73 dh73
  unfold yDegree at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap73,dh73,bcap,fee,yd,refund]
 refine ⟨⟨by linarith only[low,yd],?_,?_,?_,?_,?_⟩,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvI (uApc (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvI] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -32 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 8448<=y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uxr (uBUV (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uxr] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -32 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 8448<=y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvJ (uApd (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvJ] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -32 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 8448<=y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvK (uApe (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvK] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -32 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 8448<=y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uyZ 3 (uCAD (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uyZ] at pay
  have cap72:=Int.cast_le (R:=ℚ).mpr pay
  have dh72:=Int.cast_le (R:=ℚ).mpr (show d<= -32 by omega)
  push_cast at cap72 dh72
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap72,dh72,bcap,fee,yd,refund]
set_option maxHeartbeats 7300000
section
def edgeRate9x484 : EdgeRate70 :=⟨0,1583,-1583,-954,1366,-1992,636,1980,477,98⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem edgeRate9x484c0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (act:0<g -> i<=e) (cash9:g=0 -> 20*k+10*w-30*r-60-46*i<=fund) (height:h=64) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) :
  0<=edgeRate9x484.value i v k r e g c x D+13*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have hg:¬0<g:=by clear * - t13 height; omega
 have zero9:=cash9 (by clear * - t13;omega)
 suffices answer:0<=1583*r-1583*e-954*g+1366*i-1992*v+636*D+477*c+98*x+13*fund by
  simp only[EdgeRate70.value,edgeRate9x484,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(1583*r-1583*e-954*g+1366*i-1992*v+636*D+477*c+98*x+13*fund):=by clear * - hn;omega
 obtain zz0|zz0:=lt_or_ge ((r-e)/2) (0:ℤ)
 .linarith only[t12,t4,t5,zz0]
 .obtain zz1|zz1:=lt_or_ge ((r-e)/2) (1:ℤ)
  .obtain t16|t16:=t16
   .obtain t15|t15:=t15
    .obtain t22|t22|t22:=t22
     .linarith only[bad,pos,t0,t10,t12,t13,t16,t22,t9,zz0]
     .linarith only[height,t1,t12,t15,t2,t22,t4,t6,zz1]
     .obtain t20|t20|t20|t20:=t20
      .linarith only[bad,pos,t0,t10,t12,t13,t16,t20,t9,zz0]
      .linarith only[height,t20,t22]
      .linarith only[bad,height,t0,t10,t11,t12,t13,t14,t16,t20,t4,t9,zero9,zz0]
      .obtain t19|t19|t19|t19:=t19
       .linarith only[t12,t19,t4,zz1]
       .linarith only[bad,height,t0,t11,t12,t13,t14,t16,t19,t20,t22,t9,zero9,zz0]
       .linarith only[bad,height,t11,t12,t13,t14,t16,t19,t20,t22,t4,t9,zero9,zz0]
       .linarith only[bad,height,t0,t11,t12,t13,t16,t19,t20,t22,t4,t9,zero9,zz0]
    .obtain t22|t22|t22:=t22
     .linarith only[bad,pos,t0,t10,t12,t13,t16,t22,t9,zz0]
     .linarith only[height,t12,t15,t22,t4,zz1]
     .obtain t20|t20|t20|t20:=t20
      .linarith only[bad,pos,t0,t10,t12,t13,t16,t20,t9,zz0]
      .linarith only[height,t20,t22]
      .linarith only[bad,height,t0,t10,t11,t12,t13,t14,t16,t20,t4,t9,zero9,zz0]
      .obtain t19|t19|t19|t19:=t19
       .linarith only[t12,t19,t4,zz1]
       .linarith only[bad,height,t0,t11,t12,t13,t14,t16,t19,t20,t22,t9,zero9,zz0]
       .linarith only[bad,height,t11,t12,t13,t14,t16,t19,t20,t22,t4,t9,zero9,zz0]
       .linarith only[bad,height,t0,t11,t12,t13,t16,t19,t20,t22,t4,t9,zero9,zz0]
   .linarith only[t12,t16,t4,zz1]
  .obtain t15|t15:=t15
   .obtain t22|t22|t22:=t22
    .linarith only[bad,pos,t0,t10,t12,t13,t2,t22,t9,zz1]
    .linarith only[bad,height,pos,t1,t10,t11,t13,t15,t2,t22,t4,t7,t9]
    .obtain t20|t20|t20|t20:=t20
     .linarith only[bad,height,t0,t10,t12,t13,t2,t20,t22,t4,t6,t9,zero9,zz1]
     .linarith only[height,t20,t22]
     .linarith only[bad,height,t0,t10,t11,t12,t13,t14,t2,t20,t4,t9,zero9,zz1]
     .linarith only[bad,height,t0,t11,t12,t13,t14,t2,t20,t22,t4,t9,zero9,zz1]
   .obtain t22|t22|t22:=t22
    .linarith only[bad,pos,t0,t10,t12,t13,t2,t22,t9,zz1]
    .linarith only[bad,height,pos,t0,t10,t11,t13,t15,t2,t22,t4,t9]
    .obtain t20|t20|t20|t20:=t20
     .linarith only[bad,pos,t0,t10,t12,t13,t2,t20,t9,zz1]
     .linarith only[bad,height,pos,t0,t10,t11,t13,t15,t2,t20,t4,t9]
     .linarith only[bad,height,t0,t10,t11,t12,t13,t14,t2,t20,t4,t9,zero9,zz1]
     .linarith only[bad,height,t0,t11,t12,t13,t14,t2,t20,t22,t4,t9,zero9,zz1]
private theorem edgeRate9x484c1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (act:0<g -> i<=e) (cash9:g=0 -> 20*k+10*w-30*r-60-46*i<=fund) (height:h=64) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) :
  0<=edgeRate9x484.value i v k r e g c x D+13*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have hg:0<g:=by clear * - t13 height; omega
 have gi:=act hg
 suffices answer:0<=1583*r-1583*e-954*g+1366*i-1992*v+636*D+1980*e+477*c+98*x+13*fund by
  simp only[EdgeRate70.value,edgeRate9x484,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(1583*r-1583*e-954*g+1366*i-1992*v+636*D+1980*e+477*c+98*x+13*fund):=by clear * - hn;omega
 linarith only[bad,height,pos,t0,t10,t11,t13,t2,t24,t3,t9]
private theorem edgeRate9x484c2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (act:0<g -> i<=e) (cash9:g=0 -> 20*k+10*w-30*r-60-46*i<=fund) (height:h=64) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) :
  0<=edgeRate9x484.value i v k r e g c x D+13*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have hg:0<g:=by clear * - t13 height; omega
 have gi:=act hg
 suffices answer:0<=1583*r-1583*e-954*g+1366*i-1992*v+636*D+1980*e+477*c+98*x+13*fund by
  simp only[EdgeRate70.value,edgeRate9x484,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(1583*r-1583*e-954*g+1366*i-1992*v+636*D+1980*e+477*c+98*x+13*fund):=by clear * - hn;omega
 obtain t27|t27:=t27
 .obtain t17|t17|t17:=t17
  .linarith only[bad,gi,pos,t0,t10,t16,t17,t25,t27,t5]
  .obtain t30|t30|t30|t30:=t30
   .linarith only[height,t17,t30]
   .linarith only[bad,pos,t0,t10,t14,t17,t27,t30,t5,t9]
   .linarith only[bad,height,pos,t0,t10,t13,t14,t16,t2,t24,t28,t30,t7,t8]
   .linarith only[bad,gi,height,pos,t0,t10,t13,t25,t27,t30,t9]
  .linarith only[bad,height,pos,t0,t10,t13,t14,t17,t25,t27,t5]
 .obtain t17|t17|t17:=t17
  .linarith only[bad,pos,t0,t10,t14,t16,t17,t2,t25,t27]
  .obtain t30|t30|t30|t30:=t30
   .linarith only[height,t17,t30]
   .linarith only[bad,pos,t0,t10,t14,t16,t17,t2,t27,t30]
   .linarith only[bad,height,pos,t0,t10,t13,t14,t16,t2,t24,t28,t30,t7,t8]
   .linarith only[bad,height,pos,t0,t10,t13,t14,t2,t25,t30,t9]
  .linarith only[bad,height,pos,t0,t10,t13,t14,t17,t2,t25,t27]
private theorem edgeRate9x484c3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (act:0<g -> i<=e) (cash9:g=0 -> 20*k+10*w-30*r-60-46*i<=fund) (height:h=64) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) :
  0<=edgeRate9x484.value i v k r e g c x D+13*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have hg:0<g:=by clear * - t13 height; omega
 have gi:=act hg
 suffices answer:0<=1583*r-1583*e-954*g+1366*i-1992*v+636*D+1980*e+477*c+98*x+13*fund by
  simp only[EdgeRate70.value,edgeRate9x484,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(1583*r-1583*e-954*g+1366*i-1992*v+636*D+1980*e+477*c+98*x+13*fund):=by clear * - hn;omega
 obtain zz0|zz0:=lt_or_ge ((r-e)/2) (90:ℤ)
 .obtain zz1|zz1:=lt_or_ge ((r-e)/2) (89:ℤ)
  .obtain t18|t18|t18|t18:=t18
   .linarith only[bad,floor,height,t0,t1,t10,t11,t12,t13,t16,t18,t2,t24,t25,t3,t4,t7,t8,zz0]
   .linarith only[bad,height,pos,t0,t1,t10,t13,t16,t18,t24,t25,t3,t8]
   .linarith only[height,t1,t12,t13,t18,t2,t24,t4,t7,t8,zz1]
   .linarith only[bad,floor,height,t0,t1,t10,t11,t13,t16,t18,t24,t25,t3,t8]
  .obtain zz2|zz2:=lt_or_ge i (1:ℤ)
   .obtain t18|t18|t18|t18:=t18
    .linarith only[height,t1,t12,t18,t24,t25,t4,t8,zz0,zz2]
    .linarith only[bad,height,pos,t0,t1,t10,t13,t16,t18,t24,t25,t3,t8]
    .linarith only[height,t1,t12,t13,t18,t24,t4,t7,t8,zz0,zz2]
    .linarith only[bad,floor,height,t0,t10,t11,t12,t16,t18,t2,t24,t25,t3,t8,zz1]
   .obtain t15|t15:=t15
    .linarith only[height,t1,t12,t15,t2,t24,t26,t4,t8,zz0]
    .linarith only[bad,gi,height,pos,t10,t11,t12,t15,t16,t2,zz1,zz2]
 .obtain t15|t15:=t15
  .linarith only[bad,height,pos,t0,t1,t10,t11,t14,t15,t16,t24,t25,t8]
  .linarith only[bad,height,pos,t0,t10,t11,t12,t14,t15,t16,t2,zz0]
theorem edgeRate9x484good (height:h=64) : edgeRate9x484.GoodG9 13 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts act fund pos floor cash9
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact edgeRate9x484c0 base cur act cash9 height pos floor
 .exact edgeRate9x484c1 base cur act cash9 height pos floor
 .exact edgeRate9x484c2 base cur act cash9 height pos floor
 .exact edgeRate9x484c3 base cur act cash9 height pos floor
end
theorem extra9x484 {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=256 /\ 512<=y /\ y<=3584 /\ 3*m<=0+1*y)):EdgeHyp9x484 x db dp fund:=by
 have heq:=row.1
 have hh:=ac.hh
 have yd:=ac.yd
 have fee:=Int.cast_le (R:=ℚ).mpr (row.2.2.2)
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,charge9,dn,bcap,refund,pay⟩:=
    ac.dueG9 edgeRate9x484 13 (edgeRate9x484good (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,edgeRate9x484] at pay
 have cap75:=Int.cast_le (R:=ℚ).mpr pay
 have dh75:=Int.cast_le (R:=ℚ).mpr (show d<= -64 by omega)
 push_cast at cap75 dh75 fee
 unfold EdgeHyp9x484
 have hq: (h:ℚ)=64:=by exact_mod_cast (show h=64 by omega)
 unfold yDegree at ie ic charge9 bcap yd ⊢
 linarith only[ii,iv,ik,ir,ie,ig,ic,cap75,dh75,bcap,fee,yd,refund,charge9,hq]
theorem uB8k {x:ℕ->ℚ} {h H y m:ℤ} {db dp τ:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=256 /\ 512<=y /\ y<=3584 /\ 3*m<=0+1*y)) (wind78:EdgeWind64 x db dp fund):up6 x db dp fund τ:=by
 have x9e484:=extra9x484 ac row
 have ext74:=uCCW ac row
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,uhy⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyE (uB9L (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyE] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -64 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 512<=y by omega)
 have high:=Int.cast_le (R:=ℚ).mpr (show y<=3584 by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at cash ds low fee high
 right;right;right;right;right;right;right;right;right;right;left;refine ⟨wind78,?_⟩;refine ⟨x9e484,?_,?_⟩
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75E290 141 (Q75E290good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,Q75E290] at pay
  have cv75:=Int.cast_le (R:=ℚ).mpr pay
  have dh75:=Int.cast_le (R:=ℚ).mpr (show d<= -64 by omega)
  push_cast at cv75 dh75
  linarith only[ii,iv,ik,ir,ie,ig,ic,cv75,dh75,bcap,fee,yd,refund]
 refine ⟨ext74,?_⟩;refine ⟨?_, ?_, ?_⟩
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 ux8 0 (uB79 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ux8] at pay
  have cap73:=Int.cast_le (R:=ℚ).mpr pay
  have dh73:=Int.cast_le (R:=ℚ).mpr (show d<= -64 by omega)
  push_cast at cap73 dh73
  unfold yDegree at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap73,dh73,bcap,fee,yd,refund]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uvm 34 (uAuD (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvm] at pay
  have cap73:=Int.cast_le (R:=ℚ).mpr pay
  have dh73:=Int.cast_le (R:=ℚ).mpr (show d<= -64 by omega)
  push_cast at cap73 dh73
  unfold yDegree at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap73,dh73,bcap,fee,yd,refund]
 refine ⟨⟨by linarith only[low,yd],by linarith only[high,yd],?_,?_,?_⟩,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uxg (uBUK (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uxg] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -64 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 512<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=3584 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uxh (uBUL (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uxh] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -64 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 512<=y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y<=3584 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uyR 1 (uB9Z (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uyR] at pay
  have cap72:=Int.cast_le (R:=ℚ).mpr pay
  have dh72:=Int.cast_le (R:=ℚ).mpr (show d<= -64 by omega)
  push_cast at cap72 dh72
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap72,dh72,bcap,fee,yd,refund]
section
def edgeRate9x527 : EdgeRate70 :=⟨0,1273,-1273,-762,1136,-1556,508,0,381,85⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem edgeRate9x527c0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (act:0<g -> i<=e) (cash9:g=0 -> 20*k+10*w-30*r-60-46*i<=fund) (height:h=64) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) :
  0<=edgeRate9x527.value i v k r e g c x D+9*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have hg:¬0<g:=by clear * - t13 height; omega
 have zero9:=cash9 (by clear * - t13;omega)
 suffices answer:0<=1273*r-1273*e-762*g+1136*i-1556*v+508*D+381*c+85*x+9*fund by
  simp only[EdgeRate70.value,edgeRate9x527,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(1273*r-1273*e-762*g+1136*i-1556*v+508*D+381*c+85*x+9*fund):=by clear * - hn;omega
 obtain zz0|zz0:=lt_or_ge ((r-e)/2) (0:ℤ)
 .linarith only[t12,t4,t5,zz0]
 .obtain zz1|zz1:=lt_or_ge ((r-e)/2) (1:ℤ)
  .obtain t16|t16:=t16
   .obtain t15|t15:=t15
    .obtain t22|t22|t22:=t22
     .linarith only[bad,pos,t0,t10,t12,t13,t16,t22,t9,zz0]
     .linarith only[height,t1,t12,t15,t2,t22,t4,t6,zz1]
     .obtain t20|t20|t20|t20:=t20
      .linarith only[bad,pos,t0,t10,t12,t13,t16,t20,t9,zz0]
      .linarith only[height,t20,t22]
      .linarith only[bad,height,t0,t10,t11,t12,t13,t14,t16,t20,t4,t9,zero9,zz0]
      .linarith only[bad,height,t0,t11,t12,t13,t14,t16,t20,t22,t4,t9,zero9,zz0]
    .obtain t22|t22|t22:=t22
     .linarith only[bad,pos,t0,t10,t12,t13,t16,t22,t9,zz0]
     .linarith only[height,t12,t15,t22,t4,zz1]
     .obtain t20|t20|t20|t20:=t20
      .linarith only[bad,pos,t0,t10,t12,t13,t16,t20,t9,zz0]
      .linarith only[height,t20,t22]
      .linarith only[bad,height,t0,t10,t11,t12,t13,t14,t16,t20,t4,t9,zero9,zz0]
      .linarith only[bad,height,t0,t11,t12,t13,t14,t16,t20,t22,t4,t9,zero9,zz0]
   .linarith only[t12,t16,t4,zz1]
  .obtain t15|t15:=t15
   .obtain t22|t22|t22:=t22
    .linarith only[bad,pos,t0,t10,t12,t13,t2,t22,t9,zz1]
    .linarith only[bad,height,pos,t0,t10,t11,t13,t15,t2,t22,t4,t6,t9]
    .obtain t20|t20|t20|t20:=t20
     .linarith only[bad,pos,t0,t10,t12,t13,t2,t20,t9,zz1]
     .linarith only[height,t20,t22]
     .linarith only[bad,height,t0,t10,t11,t12,t13,t14,t2,t20,t4,t9,zero9,zz1]
     .linarith only[bad,height,t0,t11,t12,t13,t14,t2,t20,t22,t4,t9,zero9,zz1]
   .obtain t22|t22|t22:=t22
    .linarith only[bad,pos,t0,t10,t12,t13,t2,t22,t9,zz1]
    .linarith only[bad,height,t0,t10,t11,t13,t15,t2,t22,t4,t6,t9,zero9]
    .obtain t20|t20|t20|t20:=t20
     .linarith only[bad,pos,t0,t10,t12,t13,t2,t20,t9,zz1]
     .linarith only[height,t20,t22]
     .linarith only[bad,height,t0,t10,t11,t12,t13,t14,t2,t20,t4,t9,zero9,zz1]
     .linarith only[bad,height,t0,t11,t12,t13,t14,t2,t20,t22,t4,t9,zero9,zz1]
private theorem edgeRate9x527c1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (act:0<g -> i<=e) (cash9:g=0 -> 20*k+10*w-30*r-60-46*i<=fund) (height:h=64) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) :
  0<=edgeRate9x527.value i v k r e g c x D+9*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have hg:0<g:=by clear * - t13 height; omega
 have gi:=act hg
 suffices answer:0<=1273*r-1273*e-762*g+1136*i-1556*v+508*D+381*c+85*x+9*fund by
  simp only[EdgeRate70.value,edgeRate9x527,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(1273*r-1273*e-762*g+1136*i-1556*v+508*D+381*c+85*x+9*fund):=by clear * - hn;omega
 linarith only[bad,height,pos,t0,t10,t11,t13,t2,t24,t4,t9]
private theorem edgeRate9x527c2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (act:0<g -> i<=e) (cash9:g=0 -> 20*k+10*w-30*r-60-46*i<=fund) (height:h=64) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) :
  0<=edgeRate9x527.value i v k r e g c x D+9*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have hg:0<g:=by clear * - t13 height; omega
 have gi:=act hg
 suffices answer:0<=1273*r-1273*e-762*g+1136*i-1556*v+508*D+381*c+85*x+9*fund by
  simp only[EdgeRate70.value,edgeRate9x527,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(1273*r-1273*e-762*g+1136*i-1556*v+508*D+381*c+85*x+9*fund):=by clear * - hn;omega
 obtain zz0|zz0:=lt_or_ge ((r-e)/2) (0:ℤ)
 .linarith only[t12,t4,t5,zz0]
 .obtain zz1|zz1:=lt_or_ge ((r-e)/2) (1:ℤ)
  .obtain t26|t26:=t26
   .obtain t27|t27:=t27
    .obtain t17|t17|t17:=t17
     .linarith only[bad,pos,t0,t10,t12,t16,t17,t26,t27,zz0]
     .obtain t30|t30|t30|t30:=t30
      .linarith only[height,t17,t30]
      .linarith only[bad,pos,t0,t10,t12,t17,t27,t30,t9,zz0]
      .linarith only[height,t1,t12,t13,t2,t24,t30,t4,t6,t8,zz1]
      .linarith only[height,t1,t12,t13,t2,t30,t4,zz1]
     .linarith only[bad,height,pos,t0,t10,t12,t13,t17,t25,t27,t4,zz0]
    .linarith only[t12,t27,t4,zz1]
   .linarith only[height,t1,t12,t2,t26,t4,zz1]
  .obtain t26|t26:=t26
   .obtain t17|t17|t17:=t17
    .linarith only[bad,pos,t0,t10,t12,t16,t17,t2,t26,zz1]
    .obtain t30|t30|t30|t30:=t30
     .linarith only[height,t17,t30]
     .linarith only[bad,pos,t0,t10,t12,t17,t2,t30,t9,zz1]
     .linarith only[bad,height,pos,t0,t10,t13,t2,t24,t26,t30,t4,t7,t8,t9]
     .linarith only[bad,height,pos,t0,t10,t13,t2,t25,t30,t4,t9]
    .linarith only[bad,height,pos,t0,t10,t12,t13,t17,t2,t26,zz1]
   .obtain t30|t30|t30|t30:=t30
    .linarith only[bad,height,pos,t0,t10,t16,t2,t25,t26,t30,t4]
    .linarith only[bad,height,pos,t0,t10,t16,t2,t25,t26,t30,t4]
    .linarith only[bad,height,pos,t0,t10,t2,t24,t25,t26,t30,t4,t7,t8,t9]
    .linarith only[bad,height,pos,t0,t10,t13,t2,t25,t30,t4,t9]
private theorem edgeRate9x527c3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (act:0<g -> i<=e) (cash9:g=0 -> 20*k+10*w-30*r-60-46*i<=fund) (height:h=64) (pos:0<=fund) (floor:8*k-4*w-34-31*i<=fund) :
  0<=edgeRate9x527.value i v k r e g c x D+9*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have hg:0<g:=by clear * - t13 height; omega
 have gi:=act hg
 suffices answer:0<=1273*r-1273*e-762*g+1136*i-1556*v+508*D+381*c+85*x+9*fund by
  simp only[EdgeRate70.value,edgeRate9x527,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0<=-1-(1273*r-1273*e-762*g+1136*i-1556*v+508*D+381*c+85*x+9*fund):=by clear * - hn;omega
 obtain zz0|zz0:=lt_or_ge ((r-e)/2) (90:ℤ)
 .obtain zz1|zz1:=lt_or_ge i (1:ℤ)
  .obtain t18|t18|t18|t18:=t18
   .linarith only[height,t1,t12,t18,t24,t25,t4,t8,zz0,zz1]
   .linarith only[bad,height,pos,t0,t1,t10,t13,t16,t18,t24,t25,t4,t8]
   .linarith only[height,t1,t12,t13,t18,t24,t4,t7,t8,zz0,zz1]
   .linarith only[bad,floor,height,t0,t10,t11,t13,t16,t18,t24,t25,t26,t4,t7,t8,t9]
  .obtain zz2|zz2:=lt_or_ge ((r-e)/2) (89:ℤ)
   .obtain t18|t18|t18|t18:=t18
    .linarith only[height,t1,t12,t18,t2,t24,t25,t4,t8,zz2]
    .linarith only[bad,height,pos,t0,t1,t10,t13,t16,t18,t24,t25,t4,t8]
    .linarith only[height,t1,t12,t13,t18,t2,t24,t4,t7,t8,zz2]
    .linarith only[bad,floor,height,t0,t10,t11,t13,t16,t18,t2,t24,t26,t4,t8,zz1]
   .obtain t15|t15:=t15
    .linarith only[height,t1,t12,t15,t2,t24,t25,t4,t8,zz0]
    .linarith only[bad,height,pos,t10,t11,t12,t15,t16,t2,zz1,zz2]
 .obtain t15|t15:=t15
  .linarith only[bad,height,pos,t0,t1,t10,t11,t15,t16,t24,t25,t4,t8]
  .linarith only[bad,height,pos,t0,t10,t11,t12,t15,t16,t2,zz0]
theorem edgeRate9x527good (height:h=64) : edgeRate9x527.GoodG9 9 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts act fund pos floor cash9
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 .exact edgeRate9x527c0 base cur act cash9 height pos floor
 .exact edgeRate9x527c1 base cur act cash9 height pos floor
 .exact edgeRate9x527c2 base cur act cash9 height pos floor
 .exact edgeRate9x527c3 base cur act cash9 height pos floor
end
theorem extra9x527 {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=256 /\ 4096<=y)) (jcap:m<=y):EdgeHyp9x527 x db dp fund:=by
 have heq:=row.1
 have hh:=ac.hh
 have yd:=ac.yd
 have fee:=Int.cast_le (R:=ℚ).mpr jcap
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,charge9,dn,bcap,refund,pay⟩:=
    ac.dueG9 edgeRate9x527 9 (edgeRate9x527good (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,edgeRate9x527] at pay
 have cap75:=Int.cast_le (R:=ℚ).mpr pay
 have dh75:=Int.cast_le (R:=ℚ).mpr (show d<= -64 by omega)
 push_cast at cap75 dh75 fee
 unfold EdgeHyp9x527
 have hq: (h:ℚ)=64:=by exact_mod_cast (show h=64 by omega)
 unfold yDegree at ie ic charge9 bcap yd ⊢
 linarith only[ii,iv,ik,ir,ie,ig,ic,cap75,dh75,bcap,fee,yd,refund,charge9,hq]
theorem uB8l {x:ℕ->ℚ} {h H y m:ℤ} {db dp τ:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=256 /\ 4096<=y)) (wind78:EdgeWind64 x db dp fund):up6 x db dp fund τ:=by
 have ext74:=uCCX ac row
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyF (uB9M (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyF] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -64 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 4096<=y by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr mass
 push_cast at cash ds low fee
 right;right;right;right;right;right;right;right;right;right;right;left;refine ⟨wind78,?_⟩;refine ⟨?_,?_⟩
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75F183 0 (Q75F183good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,Q75F183] at pay
  have cv76:=Int.cast_le (R:=ℚ).mpr pay
  have dh76:=Int.cast_le (R:=ℚ).mpr (show d<= -64 by omega)
  push_cast at cv76 dh76
  linarith only[ii,iv,ik,ir,ie,ig,ic,cv76,dh76,bcap,yd,refund,fee]
 refine ⟨?_,?_⟩
 .unfold EdgeHigh256Price76
  rcases ac.extra76high hh yl with wide|limit
  .left
   refine ⟨?_,extra9x527 ac ⟨hh,yl⟩ ac.mass⟩
   have wide:=Int.cast_le (R:=ℚ).mpr wide
   push_cast at wide
   linarith only[yd,wide]
  .right
   have cap:=(Int.cast_le (R:=ℚ).mpr limit)
   push_cast at cap
   obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75F3481 141 (Q75F3481good (by omega))
   obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
   simp only[EdgeRate70.due,Q75F3481] at pay
   have cv76:=Int.cast_le (R:=ℚ).mpr pay
   have dh76:=Int.cast_le (R:=ℚ).mpr (show d<= -64 by omega)
   push_cast at cv76 dh76
   linarith only[ii,iv,ik,ir,ie,ig,ic,cv76,dh76,bcap,yd,refund,cap]
 refine ⟨ext74,?_⟩;refine ⟨?_, ?_⟩
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uvm 34 (uAuD (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvm] at pay
  have cap73:=Int.cast_le (R:=ℚ).mpr pay
  have dh73:=Int.cast_le (R:=ℚ).mpr (show d<= -64 by omega)
  push_cast at cap73 dh73
  unfold yDegree at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap73,dh73,bcap,fee,yd,refund]
 refine ⟨⟨by linarith only[low,yd],?_,?_⟩,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uxi (uBUM (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uxi] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d<= -64 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 4096<=y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 .obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uyS 2 (uB9e (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uyS] at pay
  have cap72:=Int.cast_le (R:=ℚ).mpr pay
  have dh72:=Int.cast_le (R:=ℚ).mpr (show d<= -64 by omega)
  push_cast at cap72 dh72
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap72,dh72,bcap,fee,yd,refund]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgePart2x70
