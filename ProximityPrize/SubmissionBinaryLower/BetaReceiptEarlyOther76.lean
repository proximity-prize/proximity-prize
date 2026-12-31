import ProximityPrize.SubmissionBinaryLower.BetaReceiptDefs76
import ProximityPrize.SubmissionBinaryLower.BetaTapeOne70
import ProximityPrize.SubmissionBinaryLower.BetaTapeSecond70
import ProximityPrize.SubmissionBinaryLower.FarkasCore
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
private abbrev _v13:FQ.E:=.v 13
private abbrev _v14:FQ.E:=.v 14
private abbrev _v15:FQ.E:=.v 15
private abbrev _v17:FQ.E:=.v 17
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
private abbrev _rm:FQ.R:=(_l (_k 0) (_s _v1 _v5))
private abbrev _rn:FQ.R:=(_l (_k 0) _v2)
private abbrev _ro:FQ.R:=(_l (_k 0) _v1)
private abbrev _rp:FQ.R:=(_l (_k 0) _v13)
private abbrev _rq:FQ.R:=(_l (_k 0) (_g _v0))
private abbrev _rr:FQ.R:=(_l (_k 0) (_s (_s (_s (_m 2 _v8) _v1) _v4) _v2))
private abbrev _rs:FQ.R:=(_l (_k 0) (_s (_a (_a _v1 _v2) _v3) (_m 2 _v0)))
private abbrev _rt:FQ.R:=(_l (_k 0) (_s _v0 (_k 1)))
private abbrev _rv:FQ.R:=(_l (_k 0) (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0)))
private abbrev _rw:FQ.R:=(_l (_k 0) (_a (_s _v9 _v0) (_k 2)))
private abbrev _rz:FQ.R:=(_l (_k 0) (_s (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0)) (_k 1)))
private abbrev _rA:FQ.R:=(_l (_k 0) (_g (_a (_s _v5 _v1) (_m 2 _v14))))
private abbrev _rE:FQ.R:=(_l (_k 0) (_a (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0)) (_k 7)))
private abbrev _rF:FQ.R:=(_l (_k 0) _v10)
private abbrev _rG:FQ.R:=(_l (_k 0) (_s _v2 (_k 1)))
private abbrev _rH:FQ.R:=(_l (_k 1) _v8)
private abbrev _rJ:FQ.R:=(_l (_k 0) _v0)
private abbrev _rM:FQ.R:=(_l (_k 0) (_a (_s (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0)) (_m 4 _v1)) (_m 4 _v4)))
private abbrev _rN:FQ.R:=(_l (_k 0) (_a (_s _v5 _v1) (_m 2 _v14)))
private abbrev _rQ:FQ.R:=(_l (_k 0) (_s (_k (-1)) (_a (_s (_a (_a (_a (_s (_s (_a (_m 315536 (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0))) (_m 1475712 _v4)) (_m 191351 _v2)) (_m 1477322 _v0)) (_m 2766709 _v13)) (_m 56791 _v6)) (_m 224671 _v7)) (_m 1003588 _v5)) (_k 0))))
private abbrev _rS:FQ.R:=(_l (_k 0) (_s (_k (-1)) (_a (_s (_a (_a (_a (_s (_s (_a (_m 315536 (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0))) (_m 1475712 _v4)) (_m 193351 _v2)) (_m 1493322 _v0)) (_m 2782709 _v13)) (_m 56791 _v6)) (_m 224671 _v7)) (_m 979588 _v5)) (_k 0))))
private abbrev _rT:FQ.R:=(_l (_k 0) _v3)
private abbrev _rU:FQ.R:=(_l (_k 0) (_s (_s (_a (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0)) (_m 4 _v4)) (_m 4 _v1)) (_m 4 _v2)))
private abbrev _rV:FQ.R:=(_l (_k 0) (_g _v5))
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
private abbrev _r9:FQ.R:=(_l (_k 0) (_s (_k (-1)) (_a (_s (_a (_a (_a (_s (_s (_a (_m 217832 (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0))) (_m 2257344 _v4)) (_m 255312 _v2)) (_m 2257169 _v0)) (_m 2906816 _v9)) (_m 56791 _v6)) (_m 224671 _v7)) (_m 1003588 _v5)) (_k 6226243))))
private abbrev _rba:FQ.R:=(_l (_k 0) _v5)
private abbrev _rbb:FQ.R:=(_l (_k 0) (_a (_s (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0)) _v1) (_m 3 _v2)))
private abbrev _rbg:FQ.R:=(_l (_k 0) (_a (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0)) (_k 12)))
private abbrev _rbh:FQ.R:=(_l (_k 1) _v14)
private abbrev _rbj:FQ.R:=(_l (_k 2) _v8)
private abbrev _rbk:FQ.R:=(_t _v1 (_k 1))
private abbrev _rbn:FQ.R:=(_l (_k 0) (_s (_k (-1)) (_a (_s (_a (_a (_a (_s (_s (_a (_m 315536 (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0))) (_m 1475712 _v4)) (_m 191351 _v2)) (_m 1477322 _v0)) (_m 2766709 _v13)) (_m 56791 _v6)) (_m 224671 _v7)) (_m 1003588 _v5)) (_k 3014490))))
private abbrev _rbo:FQ.R:=(_t _v14 (_k 2))
private abbrev _rbp:FQ.R:=(_t _v8 (_k 2))
private abbrev _rbq:FQ.R:=(_l (_k 1) _v1)
private abbrev _rbu:FQ.R:=(_l (_k 0) (_s (_k (-1)) (_a (_s (_a (_a (_a (_s (_s (_a (_m 315536 (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0))) (_m 1475712 _v4)) (_m 193351 _v2)) (_m 1493322 _v0)) (_m 2782709 _v13)) (_m 56791 _v6)) (_m 224671 _v7)) (_m 979588 _v5)) (_k 3014490))))
private abbrev _rbv:FQ.R:=(_t _v0 (_k 1))
private abbrev _rbx:FQ.R:=(_t _v8 (_k 3))
private abbrev _rby:FQ.R:=(_l (_k 0) (_g (_s _v1 (_k 1))))
private abbrev _rbz:FQ.R:=(_l (_k 0) (_s _v1 (_k 1)))
private abbrev _rbA:FQ.R:=(_l (_k 0) (_g (_s _v0 (_m 2 _v11))))
private abbrev _rbC:FQ.R:=(_t _v8 (_k 1))
private abbrev _rbD:FQ.R:=(_l (_k 0) (_a (_s (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0)) _v1) (_k 11)))
private abbrev _rbE:FQ.R:=(_l (_k 0) (_a (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0)) (_k 8)))
private abbrev _rbF:FQ.R:=(_l (_k 0) (_s (_s _v4 _v1) (_k 1)))
private abbrev _rbJ:FQ.R:=(_l (_k 3) _v8)
private abbrev _rbK:FQ.R:=(_l (_k 1) _v2)
private abbrev _rbL:FQ.R:=(_l (_k 0) (_s _v0 (_k 5)))
private abbrev _rbP:FQ.R:=(_t _v14 (_k 1))
private abbrev _rbQ:FQ.R:=(_l (_k 0) (_s (_k 1) _v0))
private abbrev _rbR:FQ.R:=(_l (_k 0) (_s _v0 (_k 3)))
private abbrev _rbT:FQ.R:=(_t _v4 (_k 0))
private abbrev _rbU:FQ.R:=(_t (_s (_a (_a _v1 _v2) _v3) (_m 2 _v0)) (_k 0))
private abbrev _rbV:FQ.R:=(_l (_k 0) (_s _v13 _v0))
private abbrev _rbW:FQ.R:=(_l (_k 0) (_s (_k 3) _v0))
private abbrev _rb3:FQ.R:=(_l (_k 0) (_s _v3 (_m 2 _v17)))
private abbrev _rb4:FQ.R:=(_l (_k 0) (_a (_a (_s (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0)) (_m 4 _v1)) (_m 4 _v4)) (_k 16)))
private abbrev _rca:FQ.R:=(_l (_k (-1)) _v3)
private abbrev _rcb:FQ.R:=(_l (_k (-1)) (_s (_a (_m 2 _v1) (_m 5 _v3)) (_m 2 _v0)))
private abbrev _rcc:FQ.R:=(_l (_k 0) (_a (_s (_k 1) _v3) (_m 2 _v17)))
private abbrev _rcd:FQ.R:=(_t (_s (_a (_m 2 _v1) (_m 5 _v3)) (_m 2 _v0)) (_k 1))
private abbrev _rck:FQ.R:=(_t _v3 (_k (-1)))
private abbrev _rcl:FQ.R:=(_l (_k 3) _v14)
private abbrev _rcm:FQ.R:=(_t _v1 (_k 3))
private abbrev _rcn:FQ.R:=(_l (_k 1) (_s (_a (_m 2 _v1) (_m 5 _v3)) (_m 2 _v0)))
private abbrev _rcu:FQ.R:=(_t _v14 (_k 3))
private abbrev _rcv:FQ.R:=(_l (_k 0) (_s (_k (-1)) (_s (_s (_a (_a (_a (_s (_s (_a (_m 315536 (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0))) (_m 1475712 _v4)) (_m 191351 _v2)) (_m 1477322 _v0)) (_m 2766709 _v13)) (_m 56791 _v6)) (_m 224671 _v7)) (_m 1003588 _v5)) (_k 3936928))))
private abbrev _rcw:FQ.R:=(_t _v11 (_k 1))
private abbrev _rcD:FQ.R:=(_l (_k 0) (_s (_k (-1)) (_a (_s (_a (_a (_a (_s (_s (_a (_m 315536 (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0))) (_m 1475712 _v4)) (_m 193351 _v2)) (_m 1493322 _v0)) (_m 2782709 _v13)) (_m 56791 _v6)) (_m 224671 _v7)) (_m 979588 _v5)) (_k 6291243))))
private abbrev _rcE:FQ.R:=(_l (_k 0) (_s (_k (-1)) (_s (_s (_a (_a (_a (_s (_s (_a (_m 315536 (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0))) (_m 1475712 _v4)) (_m 193351 _v2)) (_m 1493322 _v0)) (_m 2782709 _v13)) (_m 56791 _v6)) (_m 224671 _v7)) (_m 979588 _v5)) (_k 3936928))))
private abbrev _rcF:FQ.R:=(_l (_k 0) (_s (_a (_m 2 _v1) (_m 5 _v3)) (_m 2 _v0)))
private abbrev _rcG:FQ.R:=(_t _v3 (_k (-2)))
private abbrev _rcH:FQ.R:=(_l (_k (-2)) _v3)
private abbrev _rcI:FQ.R:=(_l (_k 0) (_s (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0)) (_k (-3))))
private abbrev _rcJ:FQ.R:=(_t (_s (_a (_m 2 _v1) (_m 5 _v3)) (_m 2 _v0)) (_k 0))
private abbrev _rcK:FQ.R:=(_l (_k 0) (_s _v0 (_k 2)))
private abbrev _rcL:FQ.R:=(_l (_k 0) _v17)
private abbrev _rc2:FQ.R:=(_l (_k 0) (_s (_k (-1)) (_a (_s (_a (_a (_a (_s (_s (_a (_m 315536 (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0))) (_m 1475712 _v4)) (_m 191351 _v2)) (_m 1477322 _v0)) (_m 2766709 _v13)) (_m 56791 _v6)) (_m 224671 _v7)) (_m 1003588 _v5)) (_k 6291243))))
private abbrev _rc3:FQ.R:=(_l (_k 0) (_s (_k (-5)) (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0))))
private abbrev _rc4:FQ.R:=(_l (_k 0) (_s _v1 (_k 8)))
private abbrev _rc5:FQ.R:=(_l (_k 0) (_s (_k 6) _v1))
private abbrev _rc6:FQ.R:=(_l (_k 0) (_s _v4 (_k 5)))
private abbrev _rdb:FQ.R:=(_l (_k 0) (_a (_s (_s (_a (_m 8 _v1) (_m 20 _v3)) (_m 8 _v0)) _v1) (_k 0)))
private abbrev _rdc:FQ.R:=(_l (_k 0) (_s (_a (_a _v1 _v4) _v2) (_m 2 _v8)))
private abbrev _rdd:FQ.R:=(_t (_s (_a (_a _v1 _v2) _v3) (_m 2 _v0)) (_k 2))
private abbrev _rde:FQ.R:=(_l (_k 0) (_s (_m 2 _v15) (_s (_a (_a _v1 _v2) _v3) (_m 2 _v0))))
private def _wa:Int:=224671
private def _wb:Int:=56791
private def _wc:Int:=1003588
private def _wd:Int:=5000
private def _we:Int:=1562000
private def _wf:Int:=2906816
private def _wg:Int:=1475712
private def _wh:Int:=217832
private def _wj:Int:=2257344
private def _wk:Int:=315536
private def _wl:Int:=3594736
private def _wm:Int:=908656
private def _wn:Int:=4356640
private def _wo:Int:=255312
private def _wq:Int:=2782709
private def _wr:Int:=2766709
private def _wt:Int:=2257169
private def _wu:Int:=16057408
private def _wv:Int:=514688
private def _ww:Int:=979588
private def _wx:Int:=2007176
private def _wy:Int:=1742656
private def _wz:Int:=80000
private def _wB:Int:=1797368
private def _wC:Int:=454328
private def _wF:Int:=1123355
private def _wG:Int:=283955
private def _wI:Int:=6310720
private def _wK:Int:=5017940
private def _wO:Int:=1289387
private def _wQ:Int:=193351
private def _wR:Int:=191351
private def _wS:Int:=24992000
private def _wU:Int:=8028704
private def _wV:Int:=674013
private def _wW:Int:=170373
private def _w0:Int:=2951424
private def _w4:Int:=449342
private def _w5:Int:=113582
private def _wba:Int:=2392303
private def _wbb:Int:=14727340
private def _wbe:Int:=1477322
private def _wbf:Int:=1262144
private def _wbg:Int:=3010764
private def _wbi:Int:=1493322
private def _wbj:Int:=2524288
private def _wbo:Int:=1056354
private abbrev _L0:List FQ.C:=[⟨[_rc2,_ra,_rh,_rbg,_rp,_rq,_rj,_rc,_rb],[1,_wa,_wg,_wk,_wr,_wbe,_wR,_wc,_wb]⟩,⟨[_rt,_rq],[1,1]⟩,⟨[_rc2,_ra,_rh,_rp,_rY,_rg,_r1,_rc,_rb,_r2],[7,1572697,10329984,11549997,7816966,1339457,_wbj,7025116,397537,_wI]⟩,⟨[_rc2,_ra,_rh,_rbg,_rY,_rg,_rm,_ro,_rb,_rT],[8,_wB,11805696,1234901,22133672,1530808,_wU,2286392,_wC,25787740]⟩,⟨[_rh,_rn,_rr,_ro,(_t _v8 (_k 0))],[1,1,1,1,2]⟩,⟨[_rE,_rN,_rc,_rJ,_rbP,_r2],[1,8,8,8,16,20]⟩,⟨[_rbn,_ra,_rh,_rp,_rq,_rj,_rc,_ro,_rb,_rT],[1,_wa,_wg,_wr,4001610,_wR,_wc,_wbj,_wb,_wI]⟩,⟨[_rh,_rn,_rA,_rba,_rr,_rbh,_rbC],[1,1,1,1,1,2,2]⟩,⟨[_rE,_rN,_rc,_rJ,_rbo,_rck],[1,8,8,8,16,20]⟩,⟨[_rbn,_ra,_rh,_rp,_rq,_rj,_rA,_rba,_rb,_rbh,_rca],[1,_wa,_wg,_wr,4001610,_wR,_wbj,1520700,_wb,5048576,_wI]⟩,⟨[_rbn,_ra,_rh,_rp,_rq,_rj,_rc,_rb,_rcF],[1,_wa,_wg,_wr,_wbe,_wR,_wc,_wb,_wbf]⟩,⟨[_rh,_rn,_rA,_rba,_rr,_r3,_rbp],[1,1,1,1,1,2,2]⟩,⟨[_rE,_rN,_rc,_rJ,_rcG,_rcu],[1,8,8,8,20,16]⟩,⟨[_rbn,_ra,_rp,_rq,_rj,_rA,_rf,_rb,_rcH,_rbT,_r3,_rbj],[1,_wa,_wr,4001610,1712051,_wc,1520700,_wb,_wI,44988,_wx,3041400]⟩,⟨[_rh,_rn,_rA,_rba,_rr,_rcl,_rbx],[1,1,1,1,1,2,2]⟩,⟨[_rq,_rt],[1,1]⟩,⟨[_rcI,_rcJ],[1,4]⟩,⟨[_rj,_rbD,_rc3,_rf,_rbT,_rbJ],[1,1,1,1,1,2]⟩,⟨[(_l (_k 0) (_s (_k (-1)) _v0)),_rJ],[1,1]⟩,⟨[_rbD,_rc4,_rcJ],[1,1,4]⟩,⟨[_rj,_rc5,_rf,_rbT,_rbJ],[1,1,1,1,2]⟩,⟨[_rc6,_rbT],[1,1]⟩,⟨[_rbn,_ra,_rp,_rn,_rq,_rE,_rm,_rr,_rb,_re,_rbC],[1,_wa,_wr,812237,_wbe,_wk,_wc,_wc,_wb,2479300,_wx]⟩,⟨[_rbn,_ra,_rp,_rq,_rj,_rE,_rN,_rc,_rf,_rb,_rH,_rbP],[1,_wa,_wr,_wbe,1667063,_wk,_wg,2479300,_wg,_wb,_w0,_w0]⟩,⟨[_rE,_rN,_rc,_rJ,_rck,_rbo],[1,8,8,8,20,16]⟩,⟨[_rbn,_ra,_rp,_rq,_rj,_rbD,_rA,_rc,_rb,_re,_r3],[1,_wa,_wr,_wbe,_wR,_wk,_wk,688052,_wb,_wg,631072]⟩,⟨[_rbn,_ra,_rp,_rq,_rj,_rA,_rba,_rb,_re,_rbh,_rca],[1,_wa,_wr,4001610,_wR,_wbj,1520700,_wb,_wg,5048576,_wI]⟩,⟨[_rE,(_t (_s (_a (_m 2 _v1) (_m 5 _v3)) (_m 2 _v0)) (_k (-1)))],[1,4]⟩,⟨[_rh,_rt,_rG,_rE,_rr,_rbC,_r5],[8,8,8,1,8,16,20]⟩,⟨[_rbn,_ra,_rh,_rY,_rg,_rE,_rm,_ro,_rb,_r6],[8,_wB,11805696,22133672,1530808,1234901,_wU,2286392,_wC,25787740]⟩,⟨[_rbn,_ra,_rp,_rbQ,_rG,_rm,_rf,_rb,_rH,_rcb,_rbU],[3,_wV,8300127,24266366,7395311,_wbg,4427136,_wW,8854272,6265732,12396500]⟩,⟨[_rbn,_ra,_rh,_rY,_rbR,_rg,_rc,_rb,_rcb],[1,_wa,_wg,_wr,_wO,_wR,_wc,_wb,_wbf]⟩]
private theorem _H0:FQ.allOkW 0 _L0=true:=by decide +kernel
private theorem _c0 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L0 i).rs:=FQ.applyCW e 0 _L0 _H0 i
private abbrev _L1:List FQ.C:=[⟨[_rbn,_ra,_rh,_rbV,_rg,_rt,_rc,_rb,_rcb],[1,_wa,_wg,_wr,_wR,_wO,_wc,_wb,_wbf]⟩,⟨[_rbn,_ra,_rh,_rp,_rY,_rg,_r1,_rc,_rb,_r2],[7,1572697,10329984,11549997,7816966,1339457,_wbj,7025116,397537,_wI]⟩,⟨[_rbn,_ra,_rY,_rg,_rc,_rm,_rf,_rb,_rH,_rs,_rT],[2,_w4,5533418,4569027,1144925,862251,_w0,_w5,5902848,1234901,11386539]⟩,⟨[_rbn,_ra,_rbE,_rp,_rY,_rg,_rbF,_rm,_ro,_rb],[1,_wa,_wk,_wO,_wbe,_wR,_wg,_wc,472124,_wb]⟩,⟨[_rr,_rJ,_re,_rv,_rn,_r2,_rbp],[8,8,8,1,8,20,16]⟩,⟨[_rr,_re,_rt,_rG,_rdb,_rbp,_r5],[7,7,8,7,1,14,20]⟩,⟨[_rcv,_ra,_re,_r4,_rp,_rq,_rj,_rc,_rb],[1,_wa,_wg,_wk,_wr,_wbe,_wR,_wc,_wb]⟩,⟨[_rcK,_rbQ],[1,1]⟩,⟨[_rcv,_ra,_re,_r4,_rY,_rbR,_rg,_rc,_rb],[1,_wa,_wg,_wk,_wr,_wO,_wR,_wc,_wb]⟩,⟨[_rcv,_ra,_rcK,_re,_r4,_rbV,_rg,_rc,_rb],[1,_wa,_wO,_wg,_wk,_wr,_wR,_wc,_wb]⟩,⟨[(_l (_k 0) (_g _v3)),_r4,_rt,_rby],[20,1,8,8]⟩,⟨[_rcv,_ra,(_l (_k 0) (_s _v3 (_k 2))),_re,_r4,_rY,_rg,_rbz,_rc,_rb],[8,_wB,25787740,11805696,1234901,22133672,1530808,10315096,_wU,_wC]⟩,⟨[_rr,(_l (_k 0) (_s _v4 (_k 1))),_rG,_rbz,_rbp],[1,1,1,1,2]⟩,⟨[_rcv,_ra,_rdc,_r4,_rp,_rY,_rg,_rby,_rc,_rb,_rbj],[1,_wa,_wg,_wk,_wO,_wbe,1667063,_wg,_wc,_wb,_w0]⟩,⟨[_rQ,_ra,_re,_rv,_rp,_rn,_rm,_rb,_rbU,_rbv],[3,_wV,4427136,1197505,8300127,4443887,_wbg,_wW,_wK,12460670]⟩,⟨[_rbQ,_rn,_rbb,_rbU,_r5],[6,4,1,7,13]⟩,⟨[_rQ,_ra,_re,_rv,_rY,_rbR,_rc,_rb,_rk],[1,_wa,_wg,_wk,_wr,_wO,_wc,_wb,_wR]⟩,⟨[_rQ,_ra,_re,_rv,_rbV,_rc,_rb,_rk,_rZ],[1,_wa,_wg,_wk,_wr,_wc,_wb,_wR,_wO]⟩,⟨[_rq,_rZ],[1,1]⟩,⟨[_rbQ,_rn,_rz,_rbU,_r5],[8,8,1,8,12]⟩,⟨[_rQ,_ra,_re,_rY,_rbR,_rz,_rc,_rb,_rk],[1,_wa,_wg,_wr,_wO,_wk,_wc,_wb,_wR]⟩,⟨[_rQ,_ra,_re,_rbV,_rz,_rc,_rb,_rk,_rZ],[1,_wa,_wg,_wr,_wk,_wc,_wb,_wR,_wO]⟩,⟨[_rv,_rn,(_l (_k 0) (_s (_m 3 _v1) (_m 8 _v0))),_rbU],[1,20,4,20]⟩,⟨[_rQ,_ra,_re,_rv,_rY,_rm,_ro,_rb,_rk,_r6],[8,_wB,11805696,1234901,22133672,_wU,2286392,_wC,1530808,25787740]⟩,⟨[_rQ,_ra,_re,_rp,_rt,_rU,_rc,_rb,_rk,_rs],[1,_wa,529104,_wr,1046966,236652,_wc,_wb,822423,1577680]⟩,⟨[_rQ,_ra,_re,_rp,_rt,_rX,_rc,_rb,_rk,_rs],[1,_wa,2349504,_wr,3959606,291264,_wc,_wb,1550583,485440]⟩,⟨[_rQ,_ra,_re,_rp,_rt,_r0,_rc,_rb,_rk,_rs],[5,_wF,7378560,13833545,43099150,_wbf,_wK,_wG,13578195,_wI]⟩,⟨[_rQ,_ra,_re,_rp,_rV,_rz,_rU,_rb,_rk,_rs],[16,_wl,14747460,44267344,_wu,2093932,2215983,_wm,8970904,14773220]⟩,⟨[_rQ,_ra,_re,_rp,_rV,_rz,_rX,_rb,_rk,_rs],[16,_wl,27410220,44267344,_wu,3676777,1266276,_wm,8970904,2110460]⟩,⟨[_rQ,_ra,_re,_rp,_rV,_rz,_r0,_rb,_rk,_rs],[80,17973680,118056960,221336720,80287040,21549575,2954644,4543280,44854520,14773220]⟩,⟨[_rQ,_ra,_re,_rp,_rV,_rt,_rU,_rb,_rk,_rs],[1,_wa,529104,_wr,_wc,1046966,236652,_wb,822423,1577680]⟩,⟨[_rQ,_ra,_re,_rp,_rV,_rt,_rX,_rb,_rk,_rs],[1,_wa,2349504,_wr,_wc,3959606,291264,_wb,1550583,485440]⟩]
private theorem _H1:FQ.allOkW 0 _L1=true:=by decide +kernel
private theorem _c1 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L1 i).rs:=FQ.applyCW e 0 _L1 _H1 i
private abbrev _L2:List FQ.C:=[⟨[_rQ,_ra,_re,_rp,_rV,_rt,_r0,_rb,_rk,_rs],[5,_wF,7378560,13833545,_wK,43099150,_wbf,_wG,13578195,_wI]⟩,⟨[_rQ,_ra,_re,_rv,_rp,_rV,_r7,_rb,_rk,_rs],[16,_wl,23611392,4309915,44267344,_wu,8863932,_wm,17834836,14773220]⟩,⟨[_rQ,_ra,_re,_rp,_rz,_rm,_rb,_rk,_rs,_rbk],[16,_wl,23611392,44267344,4309915,_wu,_wm,17834836,14773220,24921340]⟩,⟨[_re,_rn,_rr,_rbq,_rbC],[1,1,1,1,2]⟩,⟨[_rQ,_ra,_rp,_rbb,_rU,_rc,_rf,_rb,_rk,_rH,_rbv],[7,1572697,19366963,1048576,1160176,7025116,5689280,397537,5533761,11378560,10341254]⟩,⟨[_rQ,_ra,_rp,_rz,_rN,_rc,_rf,_rb,_rk,_rH,_rbv,_rbP],[1,_wa,_wr,_wk,_wg,2479300,_wg,_wb,1667063,_w0,_wbe,_w0]⟩,⟨[_rJ,_rcc,_re,_rn,_rz,_rr,_rbp,(_t _v17 (_k 0))],[8,20,8,8,1,8,16,40]⟩,⟨[_rQ,_ra,_re,_rp,_rbb,_rc,_rf,_rb,_rk,_rbj,_rbv],[1,_wa,1160176,_wr,_wk,_wc,_wk,_wb,1453495,631072,_wbe]⟩,⟨[_rQ,_ra,_rb3,_re,_rp,_rA,_rba,_rb,_rk,_rbv,_rbh,_rcL],[1,_wa,_wI,_wg,_wr,_wbj,1520700,_wb,_wR,4001610,5048576,12621440]⟩,⟨[_rQ,_ra,_rJ,_re,_rp,_r0,_rc,_rf,_rb,_rk,_rH],[1,_wa,8619830,529104,_wr,_wk,_wc,946608,_wb,2715639,1893216]⟩,⟨[_rQ,_ra,_re,_rp,_rU,_rc,_rb,_rk,_rs,_rZ],[1,_wa,529104,_wr,236652,_wc,_wb,822423,1577680,1046966]⟩,⟨[_rQ,_ra,_re,_rp,_rX,_rc,_rb,_rk,_rs,_rZ],[1,_wa,2349504,_wr,291264,_wc,_wb,1550583,485440,3959606]⟩,⟨[_rQ,_ra,_re,_rp,_r0,_rc,_rb,_rk,_rs,_rZ],[5,_wF,7378560,13833545,_wbf,_wK,_wG,13578195,_wI,43099150]⟩,⟨[_rQ,_ra,_re,_rp,_rt,_rM,_rc,_rb,_rk,_rs],[1,_wa,529104,_wr,1046966,236652,_wc,_wb,1769031,1577680]⟩,⟨[_rQ,_ra,_re,_rv,_rp,_rV,_rM,_rb,_rk,_rs],[16,_wl,14747460,2093932,44267344,_wu,2215983,_wm,17834836,14773220]⟩,⟨[_rQ,_ra,_rp,_rz,_rM,_rc,_rf,_rb,_rk,_rH,_rbv],[1,_wa,_wr,131072,184464,_wc,737856,_wb,929207,_wg,_wbe]⟩,⟨[_rQ,_ra,_re,_rp,_rM,_rc,_rb,_rk,_rs,_rZ],[1,_wa,529104,_wr,236652,_wc,_wb,1769031,1577680,1046966]⟩,⟨[_re,_rr,_ro,_rbK,_rbC],[1,1,1,1,2]⟩,⟨[_rQ,_ra,_re,_rp,_rg,_rq,_rV,_rz,_rb],[1,_wa,_wg,_wr,_wR,_wbe,_wc,_wk,_wb]⟩,⟨[_rQ,_ra,_rv,_rp,_rg,_rq,_rV,_r7,_rf,_rb,_rH],[1,_wa,_wk,_wr,1667063,_wbe,_wc,_wg,_wg,_wb,_w0]⟩,⟨[_rQ,_ra,_rp,_rq,_rz,_rm,_rf,_rb,_rbK,_rH,_rdd],[3,_wV,8300127,24266366,1566433,_wbg,4427136,_wW,7395311,8854272,12396500]⟩,⟨[_rJ,_rz,_r2,_rcm],[8,1,20,8]⟩,⟨[_rz,_rcd],[1,4]⟩,⟨[_rQ,_ra,_re,_rp,_rg,_rq,_rc,_rb,_rcn],[1,_wa,_wg,_wr,_wR,_wbe,_wc,_wb,_wbf]⟩,⟨[_rb3,_r2,_rcL],[1,1,2]⟩,⟨[_rQ,_ra,_rp,_rg,_rq,_rc,_rf,_ro,_rb,_rH,_rT],[1,_wa,_wr,1667063,4001610,_wc,_wg,1048576,_wb,_w0,_wI]⟩,⟨[_rj,_rbK],[1,1]⟩,⟨[_r9,_ra,_rh,_rbg,_rd,_rq,_rj,_rc,_rb],[1,_wa,_wj,_wh,_wf,_wt,_wo,_wc,_wb]⟩,⟨[_rbA,_rt,_rcw],[1,1,2]⟩,⟨[_rde,_rbg,_rbW,_rG,(_t _v15 (_k (-1))),_r5],[8,1,8,8,16,12]⟩,⟨[_r9,_ra,_rh,_rw,_rbL,_rg,_r1,_rc,_rb,_r5],[7,1572697,15801408,20347712,6290185,1787184,_wy,7025116,397537,_wn]⟩,⟨[_r9,_ra,_rh,_rw,_rbL,_rg,_rb4,_rc,_rb,_r5],[1,_wa,_wv,_wf,_wba,_wo,435664,_wc,_wb,_wn]⟩]
private theorem _H2:FQ.allOkW 0 _L2=true:=by decide +kernel
private theorem _c2 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L2 i).rs:=FQ.applyCW e 0 _L2 _H2 i
private abbrev _L19:List FQ.C:=[⟨[_ri,_rd,_ra,_rj,_rM,(_l (_k 0) (_s _v4 (_k 1))),_rz,_rc,_rb,_rF,_rs],[16,_wz,_wl,9679164,2209101,14698188,2112708,_wu,_wm,_wS,_wbb]⟩,⟨[_ri,_rd,_ra,_re,_rj,_rM,_rt,_rc,_rb,_rF,_rs],[1,_wd,_wa,522504,1265169,237102,_wbo,_wc,_wb,_we,1580680]⟩,⟨[_rcD,_ra,_rh,_rbg,_rp,_rq,_rj,_rc,_rb],[1,_wa,_wg,_wk,_wq,_wbi,_wQ,_ww,_wb]⟩,⟨[_rcD,_ra,_rh,_rp,_rY,_rg,_r1,_rc,_rb,_r2],[7,1572697,10329984,11549997,7928966,1353457,_wbj,6857116,397537,_wI]⟩,⟨[_rcD,_ra,_rh,_rY,_rg,_rba,_rm,_rb,_rT,_rbQ],[1,_wa,_wg,_wq,_wQ,1544700,_wbj,_wb,_wI,1234901]⟩,⟨[_rcD,_ra,_rh,_rbg,_rY,_rg,_rm,_rb,_rT,_rbR],[2,_w4,_w0,386175,5565418,386702,1959176,_w5,4897940,619598]⟩,⟨[_rcD,_ra,_rh,_rbg,_rg,_rba,_rm,_rb,_rT,_rbV],[8,_wB,11805696,1234901,1546808,2478392,10315096,_wC,25787740,22261672]⟩,⟨[_rbu,_ra,_rh,_rp,_rq,_rj,_rc,_ro,_rb,_rT],[1,_wa,_wg,_wq,4017610,_wQ,_ww,_wbj,_wb,_wI]⟩,⟨[_rbu,_ra,_rh,_rp,_rq,_rj,_rA,_rba,_rb,_rbh,_rca],[1,_wa,_wg,_wq,4017610,_wQ,_wbj,1544700,_wb,5048576,_wI]⟩,⟨[_rbu,_ra,_rh,_rp,_rq,_rj,_rc,_rb,_rcF],[1,_wa,_wg,_wq,_wbi,_wQ,_ww,_wb,_wbf]⟩,⟨[_rbu,_ra,_rp,_rq,_rj,_rA,_rf,_rb,_rcH,_rbT,_r3,_rbj],[1,_wa,_wq,4017610,1738051,_ww,1544700,_wb,_wI,68988,1959176,3089400]⟩,⟨[_rbu,_ra,_rp,_rn,_rq,_rE,_rm,_rr,_rb,_re,_rbC],[1,_wa,_wq,786237,_wbi,_wk,_ww,_ww,_wb,2455300,1959176]⟩,⟨[_rbu,_ra,_rp,_rq,_rj,_rE,_rN,_rc,_rf,_rb,_rH,_rbP],[1,_wa,_wq,_wbi,1669063,_wk,_wg,2455300,_wg,_wb,_w0,_w0]⟩,⟨[_rbu,_ra,_rp,_rq,_rj,_rbD,_rA,_rc,_rb,_re,_r3],[1,_wa,_wq,_wbi,_wQ,_wk,_wk,664052,_wb,_wg,631072]⟩,⟨[_rbu,_ra,_rp,_rq,_rj,_rA,_rba,_rb,_re,_rbh,_rca],[1,_wa,_wq,4017610,_wQ,_wbj,1544700,_wb,_wg,5048576,_wI]⟩,⟨[_rbu,_ra,_rh,_rY,_rg,_rE,_rm,_ro,_rb,_r6],[8,_wB,11805696,22261672,1546808,1234901,7836704,2478392,_wC,25787740]⟩,⟨[_rbu,_ra,_rp,_rbQ,_rG,_rm,_rf,_rb,_rH,_rcb,_rbU],[3,_wV,8348127,24122366,7269311,2938764,4427136,_wW,8854272,6241732,12276500]⟩,⟨[_rbu,_ra,_rh,_rY,_rbR,_rg,_rc,_rb,_rcb],[1,_wa,_wg,_wq,_wO,_wQ,_ww,_wb,_wbf]⟩,⟨[_rbu,_ra,_rh,_rbV,_rg,_rt,_rc,_rb,_rcb],[1,_wa,_wg,_wq,_wQ,_wO,_ww,_wb,_wbf]⟩,⟨[_rbu,_ra,_rh,_rp,_rY,_rg,_r1,_rc,_rb,_r2],[7,1572697,10329984,11549997,7928966,1353457,_wbj,6857116,397537,_wI]⟩,⟨[_rbu,_ra,_rY,_rg,_rc,_rm,_rf,_rb,_rH,_rs,_rT],[2,_w4,5565418,4573027,1096925,862251,_w0,_w5,5902848,1234901,11386539]⟩,⟨[_rbu,_ra,_rbE,_rp,_rY,_rg,_rbF,_rm,_ro,_rb],[1,_wa,_wk,_wO,_wbi,_wQ,_wg,_ww,496124,_wb]⟩,⟨[_rcE,_ra,_re,_r4,_rp,_rq,_rj,_rc,_rb],[1,_wa,_wg,_wk,_wq,_wbi,_wQ,_ww,_wb]⟩,⟨[_rcE,_ra,_re,_r4,_rY,_rbR,_rg,_rc,_rb],[1,_wa,_wg,_wk,_wq,_wO,_wQ,_ww,_wb]⟩,⟨[_rcE,_ra,_rcK,_re,_r4,_rbV,_rg,_rc,_rb],[1,_wa,_wO,_wg,_wk,_wq,_wQ,_ww,_wb]⟩,⟨[_rcE,_ra,(_l (_k 0) (_s _v3 (_k 2))),_re,_r4,_rY,_rg,_rbz,_rc,_rb],[8,_wB,25787740,11805696,1234901,22261672,1546808,10315096,7836704,_wC]⟩,⟨[_rcE,_ra,_rdc,_r4,_rp,_rY,_rg,_rby,_rc,_rb,_rbj],[1,_wa,_wg,_wk,_wO,_wbi,1669063,_wg,_ww,_wb,_w0]⟩,⟨[_rS,_ra,_re,_rv,_rp,_rn,_rm,_rb,_rbU,_rbv],[3,_wV,4427136,1191505,8348127,4317887,2938764,_wW,4897940,12316670]⟩,⟨[_rS,_ra,_re,_rv,_rY,_rbR,_rc,_rb,_rk],[1,_wa,_wg,_wk,_wq,_wO,_ww,_wb,_wQ]⟩,⟨[_rS,_ra,_re,_rv,_rbV,_rc,_rb,_rk,_rZ],[1,_wa,_wg,_wk,_wq,_ww,_wb,_wQ,_wO]⟩,⟨[_rS,_ra,_re,_rY,_rbR,_rz,_rc,_rb,_rk],[1,_wa,_wg,_wq,_wO,_wk,_ww,_wb,_wQ]⟩,⟨[_rS,_ra,_re,_rbV,_rz,_rc,_rb,_rk,_rZ],[1,_wa,_wg,_wq,_wk,_ww,_wb,_wQ,_wO]⟩]
private theorem _H19:FQ.allOkW 0 _L19=true:=by decide +kernel
private theorem _c19 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L19 i).rs:=FQ.applyCW e 0 _L19 _H19 i
private abbrev _L20:List FQ.C:=[⟨[_rS,_ra,_re,_rv,_rY,_rm,_ro,_rb,_rk,_r6],[8,_wB,11805696,1234901,22261672,7836704,2478392,_wC,1546808,25787740]⟩,⟨[_rS,_ra,_re,_rp,_rt,_rU,_rc,_rb,_rk,_rs],[1,_wa,529104,_wq,1030966,236652,_ww,_wb,824423,1577680]⟩,⟨[_rS,_ra,_re,_rp,_rt,_rX,_rc,_rb,_rk,_rs],[1,_wa,2349504,_wq,3943606,291264,_ww,_wb,1552583,485440]⟩,⟨[_rS,_ra,_re,_rp,_rt,_r0,_rc,_rb,_rk,_rs],[5,_wF,7378560,13913545,43019150,_wbf,4897940,_wG,13588195,_wI]⟩,⟨[_rS,_ra,_re,_rp,_rV,_rz,_rU,_rb,_rk,_rs],[16,_wl,14651460,44523344,15673408,2061932,2239983,_wm,9066904,14933220]⟩,⟨[_rS,_ra,_re,_rp,_rV,_rz,_rX,_rb,_rk,_rs],[112,25163152,192159540,311663408,109713856,25633439,8959932,6360592,63468328,14933220]⟩,⟨[_rS,_ra,_re,_rp,_rV,_rz,_r0,_rb,_rk,_rs],[80,17973680,118056960,222616720,78367040,21509575,2986644,4543280,45334520,14933220]⟩,⟨[_rS,_ra,_re,_rp,_rV,_rt,_rU,_rb,_rk,_rs],[1,_wa,529104,_wq,_ww,1030966,236652,_wb,824423,1577680]⟩,⟨[_rS,_ra,_re,_rp,_rV,_rt,_rX,_rb,_rk,_rs],[1,_wa,2349504,_wq,_ww,3943606,291264,_wb,1552583,485440]⟩,⟨[_rS,_ra,_re,_rp,_rV,_rt,_r0,_rb,_rk,_rs],[5,_wF,7378560,13913545,4897940,43019150,_wbf,_wG,13588195,_wI]⟩,⟨[_rS,_ra,_re,_rv,_rp,_rV,_r7,_rb,_rk,_rs],[16,_wl,23611392,4301915,44523344,15673408,8959932,_wm,18026836,14933220]⟩,⟨[_rS,_ra,_re,_rp,_rz,_rm,_rb,_rk,_rs,_rbk],[16,_wl,23611392,44523344,4301915,15673408,_wm,18026836,14933220,24633340]⟩,⟨[_rS,_ra,_rp,_rbb,_rU,_rc,_rf,_rb,_rk,_rH,_rbv],[7,1572697,19478963,1048576,1160176,6857116,5689280,397537,5547761,11378560,10453254]⟩,⟨[_rS,_ra,_rp,_rz,_rN,_rc,_rf,_rb,_rk,_rH,_rbv,_rbP],[1,_wa,_wq,_wk,_wg,2455300,_wg,_wb,1669063,_w0,_wbi,_w0]⟩,⟨[_rS,_ra,_re,_rp,_rbb,_rc,_rf,_rb,_rk,_rbj,_rbv],[1,_wa,1160176,_wq,_wk,_ww,_wk,_wb,1455495,631072,_wbi]⟩,⟨[_rS,_ra,_rb3,_re,_rp,_rA,_rba,_rb,_rk,_rbv,_rbh,_rcL],[1,_wa,_wI,_wg,_wq,_wbj,1544700,_wb,_wQ,4017610,5048576,12621440]⟩,⟨[_rS,_ra,_rJ,_re,_rp,_r0,_rc,_rf,_rb,_rk,_rH],[1,_wa,8603830,529104,_wq,_wk,_ww,946608,_wb,2717639,1893216]⟩,⟨[_rS,_ra,_re,_rp,_rU,_rc,_rb,_rk,_rs,_rZ],[1,_wa,529104,_wq,236652,_ww,_wb,824423,1577680,1030966]⟩,⟨[_rS,_ra,_re,_rp,_rX,_rc,_rb,_rk,_rs,_rZ],[1,_wa,2349504,_wq,291264,_ww,_wb,1552583,485440,3943606]⟩,⟨[_rS,_ra,_re,_rp,_r0,_rc,_rb,_rk,_rs,_rZ],[5,_wF,7378560,13913545,_wbf,4897940,_wG,13588195,_wI,43019150]⟩,⟨[_rS,_ra,_re,_rp,_rt,_rM,_rc,_rb,_rk,_rs],[1,_wa,529104,_wq,1030966,236652,_ww,_wb,1771031,1577680]⟩,⟨[_rS,_ra,_re,_rv,_rp,_rV,_rM,_rb,_rk,_rs],[16,_wl,14651460,2061932,44523344,15673408,2239983,_wm,18026836,14933220]⟩,⟨[_rS,_ra,_rp,_rz,_rM,_rc,_rf,_rb,_rk,_rH,_rbv],[1,_wa,_wq,131072,184464,_ww,737856,_wb,931207,_wg,_wbi]⟩,⟨[_rS,_ra,_re,_rp,_rM,_rc,_rb,_rk,_rs,_rZ],[1,_wa,529104,_wq,236652,_ww,_wb,1771031,1577680,1030966]⟩,⟨[_rS,_ra,_re,_rp,_rg,_rq,_rV,_rz,_rb],[1,_wa,_wg,_wq,_wQ,_wbi,_ww,_wk,_wb]⟩,⟨[_rS,_ra,_rv,_rp,_rg,_rq,_rV,_r7,_rf,_rb,_rH],[1,_wa,_wk,_wq,1669063,_wbi,_ww,_wg,_wg,_wb,_w0]⟩,⟨[_rS,_ra,_rp,_rq,_rz,_rm,_rf,_rb,_rbK,_rH,_rdd],[3,_wV,8348127,24122366,1560433,2938764,4427136,_wW,7269311,8854272,12276500]⟩,⟨[_rS,_ra,_re,_rp,_rg,_rq,_rc,_rb,_rcn],[1,_wa,_wg,_wq,_wQ,_wbi,_ww,_wb,_wbf]⟩,⟨[_rS,_ra,_rp,_rg,_rq,_rc,_rf,_ro,_rb,_rH,_rT],[1,_wa,_wq,1669063,4017610,_ww,_wg,1048576,_wb,_w0,_wI]⟩]
private theorem _H20:FQ.allOkW 0 _L20=true:=by decide +kernel
private theorem _c20 (e:List Int) (i:Nat):FQ.ApplyRows e (FQ.getC _L20 i).rs:=FQ.applyCW e 0 _L20 _H20 i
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
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000

def rateOne76 : Rate:=⟨6291243,3014490,3936928,1003588,56791,279000,224671⟩
private theorem uDJb76 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0  ≤  315536*((8*a+20*ρ-8*τ))+1475712*(H)-191351*(y)-1477322*(τ)+2766709*((ucQ76 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))+6291243:=by
 let _E:List Int:=[τ,a,y,ρ,H,a % 2,i,m,0,0,0,0,0,ucQ76 1 τ]
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol⟩:=s.z rfl
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have f0 := _bfF0 a ρ τ
 have f1 := _bfF1 a y ρ τ
 have f4 := _bfF4 a
 have f5 := _bfF5 ha
 have f7 : 0 ≤ a := ha
 have f9 : 0 ≤ i := hn
 have f10 : 0 ≤ m := mn
 have f11 := _bfDiv2 τ
 have f12 := _bfDiv2 ρ
 have f13 : 0 ≤ H+1 := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ)+12 := by clear * - d;omega
 have f15 := _bfQ10 τ
 have f16 := _bfQ11 τ
 have f18 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f19 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+16 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+13 ∨ 0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+20 := by clear * - hp;omega
 have f21 : 0 ≤ τ-1 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a+13 := by clear * - pol;omega
 have f22 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)-a ∨ 0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H+(16) := by clear * - pol;omega
 have f98 := _bfQ10 τ
 have f111 := _bfEq0' s.intt
 have f112 : 0 ≤ τ := by exact s.ht
 have f102 := _bfQ12 s.ht
 by_contra! bad64
 have bad : 0 ≤ -1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)-191351*(y)-1477322*(τ)+2766709*((ucQ76 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))+6291243) := by clear * - bad64;omega
 obtain f19|f19:=f19
 ·exact _c0 _E 0 bad f10 f13 f14 f15 f19.1 f19.2 f4.2 f9
 ·obtain hh1|hh1:=lt_or_ge ρ 0
  ·obtain f22|f22|f22:=f22
   ·exact _c0 _E 1 f19.1 f22
   ·exact _c0 _E 2 bad f10 f13 f15 f16 f18.2 f22 f4.2 f9 hh1
   ·first | linarith only[bad,f10,f14,f15,f18,f19,f22,f4,f9,hh1] | (unfold ucQ76 ucQ at bad64; split_ifs at bad64 <;> omega)
  ·exact _c0 _E 3 bad f10 f13 f14 f16 f18.2 f5 f7 f9 hh1

private theorem uDJc76 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0  ≤  315536*((8*a+20*ρ-8*τ))+1475712*(H)-191351*(y)-1477322*(τ)+2766709*((ucQ76 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))+3014490:=by
 let _E:List Int:=[τ,a,y,ρ,H,a % 2,i,m,t,0,0,0,0,ucQ76 1 τ,a / 2]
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
 have f11 := _bfDiv2 τ
 have f13 : 0 ≤ H+1 := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ)+8 := by clear * - d;omega
 have f15 := _bfQ10 τ
 have f16 := _bfQ11 τ
 have f17 : 0 ≤ 1-τ ∨ 0 ≤ τ-3 ∨ 0 ≤ (ucQ76 1 τ)-τ := by clear * -; unfold ucQ76 ucQ;split_ifs <;> omega
 have f18 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f19 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+12 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+11 ∨ 0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+15 := by clear * - hp;omega
 have f21 : 0 ≤ τ-1 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a+11 := by clear * - pol;omega
 have f22 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)-a ∨ 0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H+(12) := by clear * - pol;omega
 have f25 : 0 ≤ (8*a+20*ρ-8*τ)+7 ∨ 0 ≤ H-a-1 ∧ 0 ≤ τ-1 := by clear * - d pos;omega
 have f26 : 0 ≤ (8*a+20*ρ-8*τ)-(-3) ∨ 0 ≤ (-5)-(8*a+20*ρ-8*τ) ∨ 0 ≤ τ-(1) ∨ 0 ≤ (-1)-τ ∨ 0 ≤ a-(8) ∨ 0 ≤ (6)-a ∨ 0 ≤ H-5 := by clear * - first;omega
 have f98 := _bfQ10 τ
 have f111 := _bfEq0' s.intt
 have f112 : 0 ≤ τ := by exact s.ht
 have f102 := _bfQ12 s.ht
 by_contra! bad64
 have bad : 0 ≤ -1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)-191351*(y)-1477322*(τ)+2766709*((ucQ76 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))+3014490) := by clear * - bad64;omega
 obtain f19|f19:=f19
 ·obtain f25|f25:=f25
  ·obtain hh2|hh2:=lt_or_ge H 0
   ·obtain hh3|hh3:=lt_or_ge t 0
    ·exact _c0 _E 4 f13 f18.1 f6.1 f7 hh3
    ·obtain hh4|hh4:=lt_or_ge (a/2) 1
     ·obtain hh5|hh5:=lt_or_ge ρ 0
      ·exact _c0 _E 5 f25 f3.1 f4.2 f8 hh4 hh5
      ·exact _c0 _E 6 bad f10 f13 f15 f19.1 f19.2 f4.2 f7 f9 hh5
     ·obtain hh5|hh5:=lt_or_ge t 1
      ·exact _c0 _E 7 f13 f18.1 f3.2 f4.1 f6.1 hh4 hh5
      ·obtain hh6|hh6:=lt_or_ge (a/2) 2
       ·obtain hh7|hh7:=lt_or_ge (2*a+5*ρ-2*τ) 0
        ·obtain hh8|hh8:=lt_or_ge ρ (-1)
         ·exact _c0 _E 8 f25 f3.1 f4.2 f8 hh6 hh8
         ·exact _c0 _E 9 bad f10 f13 f15 f19.1 f19.2 f3.2 f4.1 f9 hh4 hh8
        ·exact _c0 _E 10 bad f10 f13 f15 f19.1 f19.2 f4.2 f9 hh7
       ·obtain hh7|hh7:=lt_or_ge t 2
        ·exact _c0 _E 11 f13 f18.1 f3.2 f4.1 f6.1 hh6 hh7
        ·obtain hh8|hh8:=lt_or_ge (a/2) 3
         ·obtain hh9|hh9:=lt_or_ge (2*a+5*ρ-2*τ) 0
          ·obtain hh10|hh10:=lt_or_ge ρ (-2)
           ·exact _c0 _E 12 f25 f3.1 f4.2 f8 hh10 hh8
           ·exact _c0 _E 13 bad f10 f15 f19.1 f19.2 f3.2 f6.2 f9 hh10 hh2 hh6 hh7
          ·exact _c0 _E 10 bad f10 f13 f15 f19.1 f19.2 f4.2 f9 hh9
         ·obtain hh9|hh9:=lt_or_ge t 3
          ·exact _c0 _E 14 f13 f18.1 f3.2 f4.1 f6.1 hh8 hh9
          ·obtain f21|f21:=f21
           ·exact _c0 _E 15 f19.1 f21
           ·obtain hh11|hh11:=lt_or_ge (2*a+5*ρ-2*τ) 0
            ·obtain f26|f26|f26|f26|f26|f26|f26:=f26
             ·exact _c0 _E 16 f26 hh11
             ·exact _c0 _E 17 f19.2 f21 f26 f6.2 hh2 hh9
             ·exact _c0 _E 15 f19.1 f26
             ·exact _c0 _E 18 f26 f8
             ·exact _c0 _E 19 f21 f26 hh11
             ·exact _c0 _E 20 f19.2 f26 f6.2 hh2 hh9
             ·exact _c0 _E 21 f26 hh2
            ·exact _c0 _E 10 bad f10 f13 f15 f19.1 f19.2 f4.2 f9 hh11
   ·obtain hh3|hh3:=lt_or_ge t 1
    ·exact _c0 _E 22 bad f10 f15 f18.1 f19.1 f25 f5 f6.1 f9 hh2 hh3
    ·obtain hh4|hh4:=lt_or_ge (a/2) 1
     ·exact _c0 _E 23 bad f10 f15 f19.1 f19.2 f25 f3.1 f4.2 f6.2 f9 hh3 hh4
     ·obtain hh5|hh5:=lt_or_ge ρ (-1)
      ·obtain f21|f21:=f21
       ·exact _c0 _E 15 f19.1 f21
       ·obtain hh7|hh7:=lt_or_ge (a/2) 2
        ·exact _c0 _E 24 f25 f3.1 f4.2 f8 hh5 hh7
        ·exact _c0 _E 25 bad f10 f15 f19.1 f19.2 f21 f3.2 f4.2 f9 hh2 hh7
      ·exact _c0 _E 26 bad f10 f15 f19.1 f19.2 f3.2 f4.1 f9 hh2 hh4 hh5
  ·exact _c0 _E 15 f19.1 f25.2
 ·obtain f25|f25:=f25
  ·obtain hh2|hh2:=lt_or_ge t 1
   ·obtain hh3|hh3:=lt_or_ge (2*a+5*ρ-2*τ) (-1)
    ·exact _c0 _E 27 f25 hh3
    ·obtain hh4|hh4:=lt_or_ge ρ 1
     ·exact _c0 _E 28 f13 f19.1 f19.2 f25 f6.1 hh2 hh4
     ·exact _c0 _E 29 bad f10 f13 f16 f18.2 f25 f5 f7 f9 hh4
   ·obtain hh3|hh3:=lt_or_ge (2*a+5*ρ-2*τ) (-1)
    ·exact _c0 _E 27 f25 hh3
    ·obtain hh4|hh4:=lt_or_ge (a+y+ρ-2*τ) 0
     ·obtain f17|f17|f17:=f17
      ·exact _c0 _E 30 bad f10 f15 f17 f19.2 f5 f6.2 f9 hh2 hh3 hh4
      ·exact _c0 _E 31 bad f10 f13 f16 f17 f18.2 f4.2 f9 hh3
      ·exact _c1 _E 0 bad f10 f13 f17 f18.2 f19.1 f4.2 f9 hh3
     ·obtain hh5|hh5:=lt_or_ge ρ 0
      ·obtain f22|f22|f22:=f22
       ·exact _c0 _E 1 f19.1 f22
       ·exact _c1 _E 1 bad f10 f13 f15 f16 f18.2 f22 f4.2 f9 hh5
       ·first | linarith only[bad,f10,f15,f18,f19,f22,f4,f9,hh3,hh5] | (unfold ucQ76 ucQ at bad64; split_ifs at bad64 <;> omega)
      ·exact _c1 _E 2 bad f10 f16 f18.2 f4.2 f5 f6.2 f9 hh2 hh4 hh5
  ·exact _c1 _E 3 bad f10 f14 f15 f16 f18.2 f25.1 f5 f7 f9

private theorem uDJd76 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0  ≤  315536*((8*a+20*ρ-8*τ))+1475712*(H)-191351*(y)-1477322*(τ)+2766709*((ucQ76 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))-279000*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl
 have hp:=s.umi
 have f0 := _bfF0 a ρ τ
 have f2 := _bfF2 a ρ τ
 have f3 := _bfF3 a
 have f4 := _bfF4 a
 have f5 := _bfF5 ha
 have f7 : 0 ≤ a := ha
 have f9 : 0 ≤ i := hn
 have f10 : 0 ≤ m := mn
 have f13 : 0 ≤ H := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ) := by clear * - d;omega
 have f15 := _bfQ10 τ
 have f16 := _bfQ11 τ
 have f18 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f19 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+(-4) ∨ 0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+3 ∨ 0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+5 := by clear * - hp;omega
 have f23 : 0 ≤ (8*a+20*ρ-8*τ)-a+0 ∨ 0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H+(-4) := by clear * - pol;omega
 have f25 : 0 ≤ -a ∧ 0 ≤ -(if (1:ℤ) ≤ a then (1:ℤ) else 0) ∨ 0 ≤ a-1 ∧ 0 ≤ (if (1:ℤ) ≤ a then (1:ℤ) else 0)-1 ∧ 0 ≤ 1-(if (1:ℤ) ≤ a then (1:ℤ) else 0) := by split_ifs <;> omega
 have f26 : 0 ≤ 1-(if (1:ℤ) ≤ a then (1:ℤ) else 0) := by split_ifs <;> omega
 have f98 := _bfQ10 τ
 have f111 := _bfEq0' s.intt
 have f112 : 0 ≤ τ := by exact s.ht
 have f102 := _bfQ12 s.ht
 by_contra! bad64
 have bad : 0 ≤ -1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)-191351*(y)-1477322*(τ)+2766709*((ucQ76 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))-279000*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0) := by clear * - bad64;omega
 obtain f25|f25:=f25
 ·obtain f19|f19:=f19
  ·linarith only[bad,f10,f13,f14,f15,f19,f25,f5,f9]
  ·obtain f20|f20|f20|f20:=f20
   ·exact _c0 [τ] 1 f19.1 f20
   ·obtain hh3|hh3:=lt_or_ge ρ 1
    ·linarith only[f14,f19,f25,hh3]
    ·linarith only[bad,f10,f13,f14,f16,f18,f25,f5,f7,f9,hh3]
   ·linarith only[bad,f10,f13,f15,f18,f19,f20,f25,f4,f7,f9]
   ·linarith only[bad,f10,f13,f15,f18,f19,f20,f25,f4,f7,f9]
 ·obtain f19|f19:=f19
  ·obtain f23|f23:=f23
   ·obtain hh3|hh3:=lt_or_ge t 1
    ·linarith only[f111,f13,f18,f25,hh3]
    ·obtain hh4|hh4:=lt_or_ge ρ 0
     ·obtain hh5|hh5:=lt_or_ge t 2
      ·exact _c1 [τ,a,y,ρ,H,0,0,0,t] 4 f111.1 f112 f13 f14 f18.1 hh4 hh5
      ·obtain hh6|hh6:=lt_or_ge (a/2) 2
       ·linarith only[bad,f10,f111,f14,f15,f19,f26,f3,f4,f9,hh5,hh6]
       ·linarith only[bad,f10,f13,f15,f19,f23,f26,f3,f4,f9,hh6]
     ·linarith only[bad,f10,f13,f15,f19,f25,f26,f4,f9,hh4]
   ·linarith only[bad,f10,f13,f15,f19,f23,f25,f26,f4,f9]
  ·obtain f23|f23:=f23
   ·obtain f20|f20|f20|f20:=f20
    ·exact _c0 [τ] 1 f19.1 f20
    ·obtain hh4|hh4:=lt_or_ge H 2
     ·obtain hh5|hh5:=lt_or_ge t 2
      ·obtain hh6|hh6:=lt_or_ge (a%2) 1
       ·linarith only[bad,f10,f13,f15,f16,f18,f20,f25,f26,f9,hh6]
       ·obtain hh7|hh7:=lt_or_ge ρ 1
        ·exact _c1 [τ,a,y,ρ,H,0,0,0,t] 5 f111.1 f13 f19.1 f19.2 f23 hh5 hh7
        ·linarith only[bad,f10,f13,f14,f16,f18,f25,f26,f4,f9,hh7]
      ·linarith only[bad,f10,f111,f15,f16,f18,f20,f26,f4,f9,hh4,hh5]
     ·first | linarith only[bad,f10,f14,f15,f16,f18,f26,f4,f9,hh4] | (unfold ucQ76 ucQ at bad64; split_ifs at bad64 <;> omega)
    ·linarith only[bad,f10,f13,f15,f18,f19,f20,f25,f26,f4,f9]
    ·linarith only[bad,f10,f13,f15,f18,f19,f20,f25,f26,f4,f9]
   ·obtain hh3|hh3:=lt_or_ge H 2
    ·obtain hh4|hh4:=lt_or_ge t 2
     ·obtain hh5|hh5:=lt_or_ge (a%2) 1
      ·linarith only[bad,f10,f13,f15,f16,f18,f23,f25,f26,f9,hh5]
      ·obtain hh6|hh6:=lt_or_ge ρ 1
       ·linarith only[bad,f10,f15,f18,f19,f23,f26,f4,f9,hh3,hh6]
       ·linarith only[bad,f10,f13,f14,f16,f18,f25,f26,f4,f9,hh6]
     ·linarith only[bad,f10,f111,f15,f16,f18,f23,f26,f4,f9,hh3,hh4]
    ·first | linarith only[bad,f10,f14,f15,f16,f18,f26,f4,f9,hh3] | (unfold ucQ76 ucQ at bad64; split_ifs at bad64 <;> (first | omega | (obtain ht|ht:=lt_or_ge t 3 <;> omega)))

private theorem uDJe76 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0  ≤  315536*((8*a+20*ρ-8*τ))+1475712*(H)-191351*(y)-1477322*(τ)+2766709*((ucQ76 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))-3936928:=by
 let _E:List Int:=[τ,a,y,ρ,H,a % 2,i,m,t,0,0,0,0,ucQ76 1 τ]
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have f0 := _bfF0 a ρ τ
 have f4 := _bfF4 a
 have f5 := _bfF5 ha
 have f9 : 0 ≤ i := hn
 have f10 : 0 ≤ m := mn
 have f13 : 0 ≤ H := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ)-16 := by clear * - d;omega
 have f15 := _bfQ10 τ
 have f16 := _bfQ11 τ
 have f17 : 0 ≤ 1-τ ∨ 0 ≤ τ-3 ∨ 0 ≤ (ucQ76 1 τ)-τ := by clear * -; unfold ucQ76 ucQ;split_ifs <;> omega
 have f18 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f19 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0 ≤ a-1 ∧ 0 ≤ -(a-1) := by clear * - sim;omega
 have f98 := _bfQ10 τ
 have f111 := _bfEq0' s.intt
 have f112 : 0 ≤ τ := by exact s.ht
 have f117 : 0 ≤ -τ ∨ 0 ≤ τ-2 ∨ 0 ≤ -ρ ∨ 0 ≤ ρ-2 ∨ 0 ≤ H-1 := by
  obtain ⟨θ,γ,u,B⟩:=s.node63 (by decide)
  have wr:=B.middle_wronskian_contact
  norm_num [ubQ.uhx] at wr
  have eq:=B.wronskian_order
  have odd:=B.middle_high_odd_contact (by decide)
  by_contra! q
  have sy:y=1:=hy.trans (if_pos (by omega))
  have hu:u<0:=by omega
  have ct:=(B.unique_minimum_contact (a+3+y+4*ρ-8*τ)
    (Or.inr (Or.inr ⟨rfl,by omega,by omega⟩))).1
  norm_num [ubQ.ufX] at ct
  omega
 have f102 := _bfQ12 s.ht
 by_contra! bad64
 have bad : 0 ≤ -1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)-191351*(y)-1477322*(τ)+2766709*((ucQ76 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))-3936928) := by clear * - bad64;omega
 obtain f19|f19:=f19
 ·exact _c1 _E 6 bad f10 f13 f14 f15 f19.1 f19.2 f4.2 f9
 ·obtain f117|f117|f117|f117|f117:=f117
  ·exact _c0 _E 15 f117 f19.1
  ·obtain f17|f17|f17:=f17
   ·exact _c1 _E 7 f117 f17
   ·exact _c1 _E 8 bad f10 f13 f14 f16 f17 f18.2 f4.2 f9
   ·exact _c1 _E 9 bad f10 f117 f13 f14 f17 f18.2 f4.2 f9
  ·exact _c1 _E 10 f117 f14 f19.1 f21.2
  ·exact _c1 _E 11 bad f10 f117 f13 f14 f16 f18.2 f21.1 f4.2 f9
  ·obtain hh2|hh2:=lt_or_ge t 2
   ·exact _c1 _E 12 f111.1 f117 f19.2 f21.1 hh2
   ·exact _c1 _E 13 bad f10 f111.2 f14 f15 f16 f18.2 f21.2 f4.2 f9 hh2

private theorem uDJf76 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0  ≤  315536*((8*a+20*ρ-8*τ))+1475712*(H)-191351*(y)-1477322*(τ)+2766709*((ucQ76 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))+0:=by
 let _E:List Int:=[τ,a,y,ρ,H,a % 2,i,m,t,0,0,0,0,ucQ76 1 τ,a / 2,0,0,ρ / 2]
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have ext0:=s.uuO
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have f0 := _bfF0 a ρ τ
 have f1 := _bfF1 a y ρ τ
 have f2 := _bfF2 a ρ τ
 have f3 := _bfF3 a
 have f4 := _bfF4 a
 have f5 := _bfF5 ha
 have f6 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ -(2*t-a-H-y) := by clear * - tt0;omega
 have f7 : 0 ≤ a := ha
 have f9 : 0 ≤ i := hn
 have f10 : 0 ≤ m := mn
 have f11 := _bfDiv2 τ
 have f12 := _bfDiv2 ρ
 have f13 : 0 ≤ H := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ) := by clear * - d;omega
 have f15 := _bfQ10 τ
 have f16 := _bfQ11 τ
 have f17 : 0 ≤ 1-τ ∨ 0 ≤ τ-3 ∨ 0 ≤ (ucQ76 1 τ)-τ := by clear * -; unfold ucQ76 ucQ;split_ifs <;> omega
 have f18 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - yl yh;omega
 have f19 : 0 ≤ -τ ∨ 0 ≤ -y := by clear * - yu;omega
 have f20 : 0 ≤ τ-1 ∨ 0 ≤ -(a%2) ∨ 0 ≤ (8*a+20*ρ-8*τ)-1 := by have hn70:=s.ht;clear * - do0 hn70;omega
 have f21 : 0 ≤ (8*a+20*ρ-8*τ)-a+3*y ∨ 0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H := by clear * - pol;omega
 have f23 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)-1 ∨ 0 ≤ -(a%2) ∨ 0 ≤ -ρ-2 ∧ 0 ≤ 3*a-8*τ := by clear * - pos d;omega
 have f29 : 0 ≤ (8*a+20*ρ-8*τ)-1 ∨ 0 ≤ τ-1 ∨ 0 ≤ -a := by have hn70:=s.ht;clear * - d e0 hn70;omega
 have f30 : 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a-4*y ∨ 0 ≤ (8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H ∨ 0 ≤ (8*a+20*ρ-8*τ)+5*y-3*a-32*τ := by clear * - ext0;omega
 have f98 := _bfQ10 τ
 have f111 := _bfEq0' s.intt
 have f112 : 0 ≤ τ := by exact s.ht
 have f102 := _bfQ12 s.ht
 by_contra! bad64
 have bad : 0 ≤ -1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)-191351*(y)-1477322*(τ)+2766709*((ucQ76 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))+0) := by clear * - bad64;omega
 obtain hh0|hh0:=lt_or_ge y 1
 ·obtain hh1|hh1:=lt_or_ge (a+y+ρ-2*τ) 0
  ·obtain hh2|hh2:=lt_or_ge τ 1
   ·exact _c1 _E 14 bad f10 f13 f14 f15 f18.1 f5 f9 hh1 hh2
   ·obtain hh3|hh3:=lt_or_ge ρ 1
    ·obtain f21|f21:=f21
     ·obtain f17|f17|f17:=f17
      ·exact _c1 _E 15 f17 f18.1 f21 hh1 hh3
      ·exact _c1 _E 16 bad f10 f13 f14 f16 f17 f4.2 f9 hh0
      ·exact _c1 _E 17 bad f10 f13 f14 f17 f4.2 f9 hh0 hh2
     ·obtain f23|f23|f23|f23:=f23
      ·exact _c1 _E 18 f23 hh2
      ·obtain f17|f17|f17:=f17
       ·exact _c1 _E 19 f17 f18.1 f23 hh1 hh3
       ·exact _c1 _E 20 bad f10 f13 f16 f17 f23 f4.2 f9 hh0
       ·exact _c1 _E 21 bad f10 f13 f17 f23 f4.2 f9 hh0 hh2
      ·first | linarith only[bad,f10,f14,f15,f21,f23,f9,hh0,hh2,hh3] | (unfold ucQ76 ucQ at bad64; split_ifs at bad64 <;> omega)
      ·exact _c1 _E 22 f14 f18.1 f23.2 hh1
    ·exact _c1 _E 23 bad f10 f13 f14 f16 f5 f7 f9 hh0 hh3
  ·obtain f21|f21:=f21
   ·obtain f20|f20|f20:=f20
    ·obtain f30|f30|f30:=f30
     ·exact _c1 _E 24 bad f10 f13 f15 f20 f30 f4.2 f9 hh0 hh1
     ·exact _c1 _E 25 bad f10 f13 f15 f20 f30 f4.2 f9 hh0 hh1
     ·exact _c1 _E 26 bad f10 f13 f15 f20 f30 f4.2 f9 hh0 hh1
    ·obtain f29|f29|f29:=f29
     ·obtain f30|f30|f30:=f30
      ·exact _c1 _E 27 bad f10 f13 f15 f20 f29 f30 f9 hh0 hh1
      ·exact _c1 _E 28 bad f10 f13 f15 f20 f29 f30 f9 hh0 hh1
      ·exact _c1 _E 29 bad f10 f13 f15 f20 f29 f30 f9 hh0 hh1
     ·obtain f30|f30|f30:=f30
      ·exact _c1 _E 30 bad f10 f13 f15 f20 f29 f30 f9 hh0 hh1
      ·exact _c1 _E 31 bad f10 f13 f15 f20 f29 f30 f9 hh0 hh1
      ·exact _c2 _E 0 bad f10 f13 f15 f20 f29 f30 f9 hh0 hh1
     ·exact _c2 _E 1 bad f10 f13 f14 f15 f20 f29 f9 hh0 hh1
    ·obtain hh4|hh4:=lt_or_ge a 1
     ·exact _c2 _E 2 bad f10 f13 f15 f20 f5 f9 hh0 hh1 hh4
     ·obtain hh5|hh5:=lt_or_ge t 1
      ·exact _c2 _E 3 f13 f18.1 f6.1 hh4 hh5
      ·obtain hh6|hh6:=lt_or_ge τ 1
       ·obtain f30|f30|f30:=f30
        ·exact _c2 _E 4 bad f10 f15 f21 f30 f4.2 f6.2 f9 hh0 hh5 hh6
        ·obtain hh8|hh8:=lt_or_ge (a/2) 1
         ·exact _c2 _E 5 bad f10 f15 f20 f3.1 f4.2 f6.2 f9 hh0 hh5 hh6 hh8
         ·obtain hh9|hh9:=lt_or_ge (ρ/2) 0
          ·obtain hh10|hh10:=lt_or_ge t 2
           ·exact _c2 _E 6 f112 f12.2 f13 f18.1 f20 f6.1 hh10 hh9
           ·exact _c2 _E 7 bad f10 f13 f15 f21 f4.2 f6.2 f9 hh0 hh10 hh6
          ·exact _c2 _E 8 bad f10 f12.1 f13 f15 f3.2 f4.1 f9 hh0 hh6 hh8 hh9
        ·exact _c2 _E 9 bad f10 f112 f13 f15 f30 f4.2 f6.2 f9 hh0 hh5
       ·obtain f30|f30|f30:=f30
        ·exact _c2 _E 10 bad f10 f13 f15 f30 f4.2 f9 hh0 hh1 hh6
        ·exact _c2 _E 11 bad f10 f13 f15 f30 f4.2 f9 hh0 hh1 hh6
        ·exact _c2 _E 12 bad f10 f13 f15 f30 f4.2 f9 hh0 hh1 hh6
   ·obtain f20|f20|f20:=f20
    ·exact _c2 _E 13 bad f10 f13 f15 f20 f21 f4.2 f9 hh0 hh1
    ·exact _c2 _E 14 bad f10 f13 f14 f15 f20 f21 f9 hh0 hh1
    ·obtain hh4|hh4:=lt_or_ge a 1
     ·exact _c2 _E 2 bad f10 f13 f15 f20 f5 f9 hh0 hh1 hh4
     ·obtain hh5|hh5:=lt_or_ge t 1
      ·exact _c2 _E 3 f13 f18.1 f6.1 hh4 hh5
      ·obtain hh6|hh6:=lt_or_ge τ 1
       ·exact _c2 _E 15 bad f10 f15 f20 f21 f4.2 f6.2 f9 hh0 hh5 hh6
       ·exact _c2 _E 16 bad f10 f13 f15 f21 f4.2 f9 hh0 hh1 hh6
 ·obtain hh1|hh1:=lt_or_ge t 1
  ·exact _c2 _E 17 f13 f6.1 f7 hh0 hh1
  ·obtain f19|f19:=f19
   ·obtain f20|f20|f20:=f20
    ·exact _c0 _E 15 f19 f20
    ·obtain f29|f29|f29:=f29
     ·exact _c2 _E 18 bad f10 f13 f15 f18.2 f19 f20 f29 f9
     ·exact _c0 _E 15 f19 f29
     ·exact _c2 _E 19 bad f10 f14 f15 f18.2 f19 f20 f29 f6.2 f9 hh1
    ·obtain hh4|hh4:=lt_or_ge (a+y+ρ-2*τ) 2
     ·exact _c2 _E 20 bad f10 f15 f19 f20 f5 f6.2 f9 hh0 hh1 hh4
     ·obtain hh5|hh5:=lt_or_ge ρ 0
      ·obtain hh6|hh6:=lt_or_ge (ρ/2) 0
       ·obtain hh7|hh7:=lt_or_ge a 3
        ·exact _c2 _E 21 f112 f20 hh5 hh7
        ·obtain hh8|hh8:=lt_or_ge (2*a+5*ρ-2*τ) 1
         ·exact _c2 _E 22 f20 hh8
         ·exact _c2 _E 23 bad f10 f13 f15 f18.2 f19 f4.2 f9 hh8
       ·exact _c2 _E 24 f12.1 hh5 hh6
      ·exact _c2 _E 25 bad f10 f15 f18.2 f19 f4.2 f6.2 f7 f9 hh1 hh5
   ·exact _c2 _E 26 f19 hh0

theorem uBYh76 {j:ℕ} (lev:True) :
 uAC676 ⟨315536,1475712,0,-191351,-1477322,2766709,0⟩ rateOne76 1 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have cap:=s.kind
 interval_cases k
 ·have v:=uDJb76 s div info lev
  norm_num [rateOne76,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=uDJc76 s div info lev
  norm_num [rateOne76,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=uDJd76 s div info lev
  by_cases ap : (1:ℤ) ≤ a <;> norm_num [rateOne76,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 ·have v:=uDJe76 s div info lev
  norm_num [rateOne76,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=uDJf76 s div info lev
  norm_num [rateOne76,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]

def rateOneBoost76 : Rate:=⟨6291243,3014490,3936928,979588,56791,271000,224671⟩
private theorem uDJbBoost76 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0  ≤  315536*((8*a+20*ρ-8*τ))+1475712*(H)-193351*(y)-1493322*(τ)+2782709*((ucQ76 1 τ))+56791*(i)+224671*(m)-979588*((a%2))+6291243:=by
 let _E:List Int:=[τ,a,y,ρ,H,a % 2,i,m,0,0,0,0,0,ucQ76 1 τ]
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol⟩:=s.z rfl
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have f0 := _bfF0 a ρ τ
 have f1 := _bfF1 a y ρ τ
 have f4 := _bfF4 a
 have f5 := _bfF5 ha
 have f7 : 0 ≤ a := ha
 have f9 : 0 ≤ i := hn
 have f10 : 0 ≤ m := mn
 have f11 := _bfDiv2 τ
 have f12 := _bfDiv2 ρ
 have f13 : 0 ≤ H+1 := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ)+12 := by clear * - d;omega
 have f15 := _bfQ10 τ
 have f16 := _bfQ11 τ
 have f18 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f19 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+16 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+13 ∨ 0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+20 := by clear * - hp;omega
 have f21 : 0 ≤ τ-1 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a+13 := by clear * - pol;omega
 have f22 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)-a ∨ 0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H+(16) := by clear * - pol;omega
 have f98 := _bfQ10 τ
 have f111 := _bfEq0' s.intt
 have f112 : 0 ≤ τ := by exact s.ht
 have f102 := _bfQ12 s.ht
 by_contra! bad64
 have bad : 0 ≤ -1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)-193351*(y)-1493322*(τ)+2782709*((ucQ76 1 τ))+56791*(i)+224671*(m)-979588*((a%2))+6291243) := by clear * - bad64;omega
 obtain f19|f19:=f19
 ·exact _c19 _E 2 bad f10 f13 f14 f15 f19.1 f19.2 f4.2 f9
 ·obtain hh1|hh1:=lt_or_ge ρ 0
  ·obtain f22|f22|f22:=f22
   ·exact _c0 _E 1 f19.1 f22
   ·exact _c19 _E 3 bad f10 f13 f15 f16 f18.2 f22 f4.2 f9 hh1
   ·first | linarith only[bad,f10,f14,f15,f18,f19,f22,f4,f9,hh1] | (unfold ucQ76 ucQ at bad64; split_ifs at bad64 <;> omega)
  ·rcases f102 with u|u|u
   ·exact _c19 _E 4 bad f10 f13 f16 f18.2 f4.1 f5 f9 hh1 u
   ·exact _c19 _E 5 bad f10 f13 f14 f16 f18.2 f5 f9 hh1 u
   ·exact _c19 _E 6 bad f10 f13 f14 f18.2 f4.1 f5 f9 hh1 u

private theorem uDJcBoost76 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0  ≤  315536*((8*a+20*ρ-8*τ))+1475712*(H)-193351*(y)-1493322*(τ)+2782709*((ucQ76 1 τ))+56791*(i)+224671*(m)-979588*((a%2))+3014490:=by
 let _E:List Int:=[τ,a,y,ρ,H,a % 2,i,m,t,0,0,0,0,ucQ76 1 τ,a / 2]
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
 have f11 := _bfDiv2 τ
 have f13 : 0 ≤ H+1 := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ)+8 := by clear * - d;omega
 have f15 := _bfQ10 τ
 have f16 := _bfQ11 τ
 have f17 : 0 ≤ 1-τ ∨ 0 ≤ τ-3 ∨ 0 ≤ (ucQ76 1 τ)-τ := by clear * -; unfold ucQ76 ucQ;split_ifs <;> omega
 have f18 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f19 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+12 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+11 ∨ 0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+15 := by clear * - hp;omega
 have f21 : 0 ≤ τ-1 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a+11 := by clear * - pol;omega
 have f22 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)-a ∨ 0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H+(12) := by clear * - pol;omega
 have f25 : 0 ≤ (8*a+20*ρ-8*τ)+7 ∨ 0 ≤ H-a-1 ∧ 0 ≤ τ-1 := by clear * - d pos;omega
 have f26 : 0 ≤ (8*a+20*ρ-8*τ)-(-3) ∨ 0 ≤ (-5)-(8*a+20*ρ-8*τ) ∨ 0 ≤ τ-(1) ∨ 0 ≤ (-1)-τ ∨ 0 ≤ a-(8) ∨ 0 ≤ (6)-a ∨ 0 ≤ H-5 := by clear * - first;omega
 have f98 := _bfQ10 τ
 have f111 := _bfEq0' s.intt
 have f112 : 0 ≤ τ := by exact s.ht
 have f102 := _bfQ12 s.ht
 by_contra! bad64
 have bad : 0 ≤ -1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)-193351*(y)-1493322*(τ)+2782709*((ucQ76 1 τ))+56791*(i)+224671*(m)-979588*((a%2))+3014490) := by clear * - bad64;omega
 obtain f19|f19:=f19
 ·obtain f25|f25:=f25
  ·obtain hh2|hh2:=lt_or_ge H 0
   ·obtain hh3|hh3:=lt_or_ge t 0
    ·exact _c0 _E 4 f13 f18.1 f6.1 f7 hh3
    ·obtain hh4|hh4:=lt_or_ge (a/2) 1
     ·obtain hh5|hh5:=lt_or_ge ρ 0
      ·exact _c0 _E 5 f25 f3.1 f4.2 f8 hh4 hh5
      ·exact _c19 _E 7 bad f10 f13 f15 f19.1 f19.2 f4.2 f7 f9 hh5
     ·obtain hh5|hh5:=lt_or_ge t 1
      ·exact _c0 _E 7 f13 f18.1 f3.2 f4.1 f6.1 hh4 hh5
      ·obtain hh6|hh6:=lt_or_ge (a/2) 2
       ·obtain hh7|hh7:=lt_or_ge (2*a+5*ρ-2*τ) 0
        ·obtain hh8|hh8:=lt_or_ge ρ (-1)
         ·exact _c0 _E 8 f25 f3.1 f4.2 f8 hh6 hh8
         ·exact _c19 _E 8 bad f10 f13 f15 f19.1 f19.2 f3.2 f4.1 f9 hh4 hh8
        ·exact _c19 _E 9 bad f10 f13 f15 f19.1 f19.2 f4.2 f9 hh7
       ·obtain hh7|hh7:=lt_or_ge t 2
        ·exact _c0 _E 11 f13 f18.1 f3.2 f4.1 f6.1 hh6 hh7
        ·obtain hh8|hh8:=lt_or_ge (a/2) 3
         ·obtain hh9|hh9:=lt_or_ge (2*a+5*ρ-2*τ) 0
          ·obtain hh10|hh10:=lt_or_ge ρ (-2)
           ·exact _c0 _E 12 f25 f3.1 f4.2 f8 hh10 hh8
           ·exact _c19 _E 10 bad f10 f15 f19.1 f19.2 f3.2 f6.2 f9 hh10 hh2 hh6 hh7
          ·exact _c19 _E 9 bad f10 f13 f15 f19.1 f19.2 f4.2 f9 hh9
         ·obtain hh9|hh9:=lt_or_ge t 3
          ·exact _c0 _E 14 f13 f18.1 f3.2 f4.1 f6.1 hh8 hh9
          ·obtain f21|f21:=f21
           ·exact _c0 _E 15 f19.1 f21
           ·obtain hh11|hh11:=lt_or_ge (2*a+5*ρ-2*τ) 0
            ·obtain f26|f26|f26|f26|f26|f26|f26:=f26
             ·exact _c0 _E 16 f26 hh11
             ·exact _c0 _E 17 f19.2 f21 f26 f6.2 hh2 hh9
             ·exact _c0 _E 15 f19.1 f26
             ·exact _c0 _E 18 f26 f8
             ·exact _c0 _E 19 f21 f26 hh11
             ·exact _c0 _E 20 f19.2 f26 f6.2 hh2 hh9
             ·exact _c0 _E 21 f26 hh2
            ·exact _c19 _E 9 bad f10 f13 f15 f19.1 f19.2 f4.2 f9 hh11
   ·obtain hh3|hh3:=lt_or_ge t 1
    ·exact _c19 _E 11 bad f10 f15 f18.1 f19.1 f25 f5 f6.1 f9 hh2 hh3
    ·obtain hh4|hh4:=lt_or_ge (a/2) 1
     ·exact _c19 _E 12 bad f10 f15 f19.1 f19.2 f25 f3.1 f4.2 f6.2 f9 hh3 hh4
     ·obtain hh5|hh5:=lt_or_ge ρ (-1)
      ·obtain f21|f21:=f21
       ·exact _c0 _E 15 f19.1 f21
       ·obtain hh7|hh7:=lt_or_ge (a/2) 2
        ·exact _c0 _E 24 f25 f3.1 f4.2 f8 hh5 hh7
        ·exact _c19 _E 13 bad f10 f15 f19.1 f19.2 f21 f3.2 f4.2 f9 hh2 hh7
      ·exact _c19 _E 14 bad f10 f15 f19.1 f19.2 f3.2 f4.1 f9 hh2 hh4 hh5
  ·exact _c0 _E 15 f19.1 f25.2
 ·obtain f25|f25:=f25
  ·obtain hh2|hh2:=lt_or_ge t 1
   ·obtain hh3|hh3:=lt_or_ge (2*a+5*ρ-2*τ) (-1)
    ·exact _c0 _E 27 f25 hh3
    ·obtain hh4|hh4:=lt_or_ge ρ 1
     ·exact _c0 _E 28 f13 f19.1 f19.2 f25 f6.1 hh2 hh4
     ·exact _c19 _E 15 bad f10 f13 f16 f18.2 f25 f5 f7 f9 hh4
   ·obtain hh3|hh3:=lt_or_ge (2*a+5*ρ-2*τ) (-1)
    ·exact _c0 _E 27 f25 hh3
    ·obtain hh4|hh4:=lt_or_ge (a+y+ρ-2*τ) 0
     ·obtain f17|f17|f17:=f17
      ·exact _c19 _E 16 bad f10 f15 f17 f19.2 f5 f6.2 f9 hh2 hh3 hh4
      ·exact _c19 _E 17 bad f10 f13 f16 f17 f18.2 f4.2 f9 hh3
      ·exact _c19 _E 18 bad f10 f13 f17 f18.2 f19.1 f4.2 f9 hh3
     ·obtain hh5|hh5:=lt_or_ge ρ 0
      ·obtain f22|f22|f22:=f22
       ·exact _c0 _E 1 f19.1 f22
       ·exact _c19 _E 19 bad f10 f13 f15 f16 f18.2 f22 f4.2 f9 hh5
       ·first | linarith only[bad,f10,f15,f18,f19,f22,f4,f9,hh3,hh5] | (unfold ucQ76 ucQ at bad64; split_ifs at bad64 <;> omega)
      ·exact _c19 _E 20 bad f10 f16 f18.2 f4.2 f5 f6.2 f9 hh2 hh4 hh5
  ·exact _c19 _E 21 bad f10 f14 f15 f16 f18.2 f25.1 f5 f7 f9

private theorem uDJdBoost76 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0  ≤  315536*((8*a+20*ρ-8*τ))+1475712*(H)-193351*(y)-1493322*(τ)+2782709*((ucQ76 1 τ))+56791*(i)+224671*(m)-979588*((a%2))-271000*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl
 have hp:=s.umi
 have f0 := _bfF0 a ρ τ
 have f2 := _bfF2 a ρ τ
 have f3 := _bfF3 a
 have f4 := _bfF4 a
 have f5 := _bfF5 ha
 have f7 : 0 ≤ a := ha
 have f9 : 0 ≤ i := hn
 have f10 : 0 ≤ m := mn
 have f13 : 0 ≤ H := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ) := by clear * - d;omega
 have f15 := _bfQ10 τ
 have f16 := _bfQ11 τ
 have f18 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f19 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+(-4) ∨ 0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+3 ∨ 0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+5 := by clear * - hp;omega
 have f23 : 0 ≤ (8*a+20*ρ-8*τ)-a+0 ∨ 0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H+(-4) := by clear * - pol;omega
 have f25 : 0 ≤ -a ∧ 0 ≤ -(if (1:ℤ) ≤ a then (1:ℤ) else 0) ∨ 0 ≤ a-1 ∧ 0 ≤ (if (1:ℤ) ≤ a then (1:ℤ) else 0)-1 ∧ 0 ≤ 1-(if (1:ℤ) ≤ a then (1:ℤ) else 0) := by split_ifs <;> omega
 have f26 : 0 ≤ 1-(if (1:ℤ) ≤ a then (1:ℤ) else 0) := by split_ifs <;> omega
 have f98 := _bfQ10 τ
 have f111 := _bfEq0' s.intt
 have f112 : 0 ≤ τ := by exact s.ht
 have f102 := _bfQ12 s.ht
 by_contra! bad64
 have bad : 0 ≤ -1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)-193351*(y)-1493322*(τ)+2782709*((ucQ76 1 τ))+56791*(i)+224671*(m)-979588*((a%2))-271000*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0) := by clear * - bad64;omega
 obtain f25|f25:=f25
 ·obtain f19|f19:=f19
  ·linarith only[bad,f10,f13,f14,f15,f19,f25,f5,f9]
  ·obtain f20|f20|f20|f20:=f20
   ·exact _c0 [τ] 1 f19.1 f20
   ·obtain hh3|hh3:=lt_or_ge ρ 1
    ·linarith only[f14,f19,f25,hh3]
    ·linarith only[bad,f10,f13,f14,f16,f18,f25,f5,f7,f9,hh3]
   ·linarith only[bad,f10,f13,f15,f18,f19,f20,f25,f4,f7,f9]
   ·linarith only[bad,f10,f13,f15,f18,f19,f20,f25,f4,f7,f9]
 ·obtain f19|f19:=f19
  ·obtain f23|f23:=f23
   ·obtain hh3|hh3:=lt_or_ge t 1
    ·linarith only[f111,f13,f18,f25,hh3]
    ·obtain hh4|hh4:=lt_or_ge ρ 0
     ·obtain hh5|hh5:=lt_or_ge t 2
      ·exact _c1 [τ,a,y,ρ,H,0,0,0,t] 4 f111.1 f112 f13 f14 f18.1 hh4 hh5
      ·obtain hh6|hh6:=lt_or_ge (a/2) 2
       ·linarith only[bad,f10,f111,f14,f15,f19,f26,f3,f4,f9,hh5,hh6]
       ·linarith only[bad,f10,f13,f15,f19,f23,f26,f3,f4,f9,hh6]
     ·linarith only[bad,f10,f13,f15,f19,f25,f26,f4,f9,hh4]
   ·linarith only[bad,f10,f13,f15,f19,f23,f25,f26,f4,f9]
  ·obtain f23|f23:=f23
   ·obtain f20|f20|f20|f20:=f20
    ·exact _c0 [τ] 1 f19.1 f20
    ·obtain hh4|hh4:=lt_or_ge H 2
     ·obtain hh5|hh5:=lt_or_ge t 2
      ·obtain hh6|hh6:=lt_or_ge (a%2) 1
       ·linarith only[bad,f10,f13,f15,f16,f18,f20,f25,f26,f9,hh6]
       ·obtain hh7|hh7:=lt_or_ge ρ 1
        ·exact _c1 [τ,a,y,ρ,H,0,0,0,t] 5 f111.1 f13 f19.1 f19.2 f23 hh5 hh7
        ·linarith only[bad,f10,f13,f14,f16,f18,f25,f26,f4,f9,hh7]
      ·linarith only[bad,f10,f111,f15,f16,f18,f20,f26,f4,f9,hh4,hh5]
     ·first | linarith only[bad,f10,f14,f15,f16,f18,f26,f4,f9,hh4] | (unfold ucQ76 ucQ at bad64; split_ifs at bad64 <;> omega)
    ·linarith only[bad,f10,f13,f15,f18,f19,f20,f25,f26,f4,f9]
    ·linarith only[bad,f10,f13,f15,f18,f19,f20,f25,f26,f4,f9]
   ·obtain hh3|hh3:=lt_or_ge H 2
    ·obtain hh4|hh4:=lt_or_ge t 2
     ·obtain hh5|hh5:=lt_or_ge (a%2) 1
      ·linarith only[bad,f10,f13,f15,f16,f18,f23,f25,f26,f9,hh5]
      ·obtain hh6|hh6:=lt_or_ge ρ 1
       ·linarith only[bad,f10,f15,f18,f19,f23,f26,f4,f9,hh3,hh6]
       ·linarith only[bad,f10,f13,f14,f16,f18,f25,f26,f4,f9,hh6]
     ·linarith only[bad,f10,f111,f15,f16,f18,f23,f26,f4,f9,hh3,hh4]
    ·first | linarith only[bad,f10,f14,f15,f16,f18,f26,f4,f9,hh3] | (unfold ucQ76 ucQ at bad64; split_ifs at bad64 <;> (first | omega | (obtain ht|ht:=lt_or_ge t 3 <;> omega)))

private theorem uDJeBoost76 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0  ≤  315536*((8*a+20*ρ-8*τ))+1475712*(H)-193351*(y)-1493322*(τ)+2782709*((ucQ76 1 τ))+56791*(i)+224671*(m)-979588*((a%2))-3936928:=by
 let _E:List Int:=[τ,a,y,ρ,H,a % 2,i,m,t,0,0,0,0,ucQ76 1 τ]
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have f0 := _bfF0 a ρ τ
 have f4 := _bfF4 a
 have f5 := _bfF5 ha
 have f9 : 0 ≤ i := hn
 have f10 : 0 ≤ m := mn
 have f13 : 0 ≤ H := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ)-16 := by clear * - d;omega
 have f15 := _bfQ10 τ
 have f16 := _bfQ11 τ
 have f17 : 0 ≤ 1-τ ∨ 0 ≤ τ-3 ∨ 0 ≤ (ucQ76 1 τ)-τ := by clear * -; unfold ucQ76 ucQ;split_ifs <;> omega
 have f18 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f19 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0 ≤ a-1 ∧ 0 ≤ -(a-1) := by clear * - sim;omega
 have f98 := _bfQ10 τ
 have f111 := _bfEq0' s.intt
 have f112 : 0 ≤ τ := by exact s.ht
 have f117 : 0 ≤ -τ ∨ 0 ≤ τ-2 ∨ 0 ≤ -ρ ∨ 0 ≤ ρ-2 ∨ 0 ≤ H-1 := by
  obtain ⟨θ,γ,u,B⟩:=s.node63 (by decide)
  have wr:=B.middle_wronskian_contact
  norm_num [ubQ.uhx] at wr
  have eq:=B.wronskian_order
  have odd:=B.middle_high_odd_contact (by decide)
  by_contra! q
  have sy:y=1:=hy.trans (if_pos (by omega))
  have hu:u<0:=by omega
  have ct:=(B.unique_minimum_contact (a+3+y+4*ρ-8*τ)
    (Or.inr (Or.inr ⟨rfl,by omega,by omega⟩))).1
  norm_num [ubQ.ufX] at ct
  omega
 have f102 := _bfQ12 s.ht
 by_contra! bad64
 have bad : 0 ≤ -1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)-193351*(y)-1493322*(τ)+2782709*((ucQ76 1 τ))+56791*(i)+224671*(m)-979588*((a%2))-3936928) := by clear * - bad64;omega
 obtain f19|f19:=f19
 ·exact _c19 _E 22 bad f10 f13 f14 f15 f19.1 f19.2 f4.2 f9
 ·obtain f117|f117|f117|f117|f117:=f117
  ·exact _c0 _E 15 f117 f19.1
  ·obtain f17|f17|f17:=f17
   ·exact _c1 _E 7 f117 f17
   ·exact _c19 _E 23 bad f10 f13 f14 f16 f17 f18.2 f4.2 f9
   ·exact _c19 _E 24 bad f10 f117 f13 f14 f17 f18.2 f4.2 f9
  ·exact _c1 _E 10 f117 f14 f19.1 f21.2
  ·exact _c19 _E 25 bad f10 f117 f13 f14 f16 f18.2 f21.1 f4.2 f9
  ·obtain hh2|hh2:=lt_or_ge t 2
   ·exact _c1 _E 12 f111.1 f117 f19.2 f21.1 hh2
   ·exact _c19 _E 26 bad f10 f111.2 f14 f15 f16 f18.2 f21.2 f4.2 f9 hh2

private theorem uDJfBoost76 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0  ≤  315536*((8*a+20*ρ-8*τ))+1475712*(H)-193351*(y)-1493322*(τ)+2782709*((ucQ76 1 τ))+56791*(i)+224671*(m)-979588*((a%2))+0:=by
 let _E:List Int:=[τ,a,y,ρ,H,a % 2,i,m,t,0,0,0,0,ucQ76 1 τ,a / 2,0,0,ρ / 2]
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have ext0:=s.uuO
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have f0 := _bfF0 a ρ τ
 have f1 := _bfF1 a y ρ τ
 have f2 := _bfF2 a ρ τ
 have f3 := _bfF3 a
 have f4 := _bfF4 a
 have f5 := _bfF5 ha
 have f6 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ -(2*t-a-H-y) := by clear * - tt0;omega
 have f7 : 0 ≤ a := ha
 have f9 : 0 ≤ i := hn
 have f10 : 0 ≤ m := mn
 have f11 := _bfDiv2 τ
 have f12 := _bfDiv2 ρ
 have f13 : 0 ≤ H := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ) := by clear * - d;omega
 have f15 := _bfQ10 τ
 have f16 := _bfQ11 τ
 have f17 : 0 ≤ 1-τ ∨ 0 ≤ τ-3 ∨ 0 ≤ (ucQ76 1 τ)-τ := by clear * -; unfold ucQ76 ucQ;split_ifs <;> omega
 have f18 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - yl yh;omega
 have f19 : 0 ≤ -τ ∨ 0 ≤ -y := by clear * - yu;omega
 have f20 : 0 ≤ τ-1 ∨ 0 ≤ -(a%2) ∨ 0 ≤ (8*a+20*ρ-8*τ)-1 := by have hn70:=s.ht;clear * - do0 hn70;omega
 have f21 : 0 ≤ (8*a+20*ρ-8*τ)-a+3*y ∨ 0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H := by clear * - pol;omega
 have f23 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)-1 ∨ 0 ≤ -(a%2) ∨ 0 ≤ -ρ-2 ∧ 0 ≤ 3*a-8*τ := by clear * - pos d;omega
 have f29 : 0 ≤ (8*a+20*ρ-8*τ)-1 ∨ 0 ≤ τ-1 ∨ 0 ≤ -a := by have hn70:=s.ht;clear * - d e0 hn70;omega
 have f30 : 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a-4*y ∨ 0 ≤ (8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H ∨ 0 ≤ (8*a+20*ρ-8*τ)+5*y-3*a-32*τ := by clear * - ext0;omega
 have f98 := _bfQ10 τ
 have f111 := _bfEq0' s.intt
 have f112 : 0 ≤ τ := by exact s.ht
 have f102 := _bfQ12 s.ht
 by_contra! bad64
 have bad : 0 ≤ -1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)-193351*(y)-1493322*(τ)+2782709*((ucQ76 1 τ))+56791*(i)+224671*(m)-979588*((a%2))+0) := by clear * - bad64;omega
 obtain hh0|hh0:=lt_or_ge y 1
 ·obtain hh1|hh1:=lt_or_ge (a+y+ρ-2*τ) 0
  ·obtain hh2|hh2:=lt_or_ge τ 1
   ·exact _c19 _E 27 bad f10 f13 f14 f15 f18.1 f5 f9 hh1 hh2
   ·obtain hh3|hh3:=lt_or_ge ρ 1
    ·obtain f21|f21:=f21
     ·obtain f17|f17|f17:=f17
      ·exact _c1 _E 15 f17 f18.1 f21 hh1 hh3
      ·exact _c19 _E 28 bad f10 f13 f14 f16 f17 f4.2 f9 hh0
      ·exact _c19 _E 29 bad f10 f13 f14 f17 f4.2 f9 hh0 hh2
     ·obtain f23|f23|f23|f23:=f23
      ·exact _c1 _E 18 f23 hh2
      ·obtain f17|f17|f17:=f17
       ·exact _c1 _E 19 f17 f18.1 f23 hh1 hh3
       ·exact _c19 _E 30 bad f10 f13 f16 f17 f23 f4.2 f9 hh0
       ·exact _c19 _E 31 bad f10 f13 f17 f23 f4.2 f9 hh0 hh2
      ·first | linarith only[bad,f10,f14,f15,f21,f23,f9,hh0,hh2,hh3] | (unfold ucQ76 ucQ at bad64; split_ifs at bad64 <;> omega)
      ·exact _c1 _E 22 f14 f18.1 f23.2 hh1
    ·exact _c20 _E 0 bad f10 f13 f14 f16 f5 f7 f9 hh0 hh3
  ·obtain f21|f21:=f21
   ·obtain f20|f20|f20:=f20
    ·obtain f30|f30|f30:=f30
     ·exact _c20 _E 1 bad f10 f13 f15 f20 f30 f4.2 f9 hh0 hh1
     ·exact _c20 _E 2 bad f10 f13 f15 f20 f30 f4.2 f9 hh0 hh1
     ·exact _c20 _E 3 bad f10 f13 f15 f20 f30 f4.2 f9 hh0 hh1
    ·obtain f29|f29|f29:=f29
     ·obtain f30|f30|f30:=f30
      ·exact _c20 _E 4 bad f10 f13 f15 f20 f29 f30 f9 hh0 hh1
      ·exact _c20 _E 5 bad f10 f13 f15 f20 f29 f30 f9 hh0 hh1
      ·exact _c20 _E 6 bad f10 f13 f15 f20 f29 f30 f9 hh0 hh1
     ·obtain f30|f30|f30:=f30
      ·exact _c20 _E 7 bad f10 f13 f15 f20 f29 f30 f9 hh0 hh1
      ·exact _c20 _E 8 bad f10 f13 f15 f20 f29 f30 f9 hh0 hh1
      ·exact _c20 _E 9 bad f10 f13 f15 f20 f29 f30 f9 hh0 hh1
     ·exact _c20 _E 10 bad f10 f13 f14 f15 f20 f29 f9 hh0 hh1
    ·obtain hh4|hh4:=lt_or_ge a 1
     ·exact _c20 _E 11 bad f10 f13 f15 f20 f5 f9 hh0 hh1 hh4
     ·obtain hh5|hh5:=lt_or_ge t 1
      ·exact _c2 _E 3 f13 f18.1 f6.1 hh4 hh5
      ·obtain hh6|hh6:=lt_or_ge τ 1
       ·obtain f30|f30|f30:=f30
        ·exact _c20 _E 12 bad f10 f15 f21 f30 f4.2 f6.2 f9 hh0 hh5 hh6
        ·obtain hh8|hh8:=lt_or_ge (a/2) 1
         ·exact _c20 _E 13 bad f10 f15 f20 f3.1 f4.2 f6.2 f9 hh0 hh5 hh6 hh8
         ·obtain hh9|hh9:=lt_or_ge (ρ/2) 0
          ·obtain hh10|hh10:=lt_or_ge t 2
           ·exact _c2 _E 6 f112 f12.2 f13 f18.1 f20 f6.1 hh10 hh9
           ·exact _c20 _E 14 bad f10 f13 f15 f21 f4.2 f6.2 f9 hh0 hh10 hh6
          ·exact _c20 _E 15 bad f10 f12.1 f13 f15 f3.2 f4.1 f9 hh0 hh6 hh8 hh9
        ·exact _c20 _E 16 bad f10 f112 f13 f15 f30 f4.2 f6.2 f9 hh0 hh5
       ·obtain f30|f30|f30:=f30
        ·exact _c20 _E 17 bad f10 f13 f15 f30 f4.2 f9 hh0 hh1 hh6
        ·exact _c20 _E 18 bad f10 f13 f15 f30 f4.2 f9 hh0 hh1 hh6
        ·exact _c20 _E 19 bad f10 f13 f15 f30 f4.2 f9 hh0 hh1 hh6
   ·obtain f20|f20|f20:=f20
    ·exact _c20 _E 20 bad f10 f13 f15 f20 f21 f4.2 f9 hh0 hh1
    ·exact _c20 _E 21 bad f10 f13 f14 f15 f20 f21 f9 hh0 hh1
    ·obtain hh4|hh4:=lt_or_ge a 1
     ·exact _c20 _E 11 bad f10 f13 f15 f20 f5 f9 hh0 hh1 hh4
     ·obtain hh5|hh5:=lt_or_ge t 1
      ·exact _c2 _E 3 f13 f18.1 f6.1 hh4 hh5
      ·obtain hh6|hh6:=lt_or_ge τ 1
       ·exact _c20 _E 22 bad f10 f15 f20 f21 f4.2 f6.2 f9 hh0 hh5 hh6
       ·exact _c20 _E 23 bad f10 f13 f15 f21 f4.2 f9 hh0 hh1 hh6
 ·obtain hh1|hh1:=lt_or_ge t 1
  ·exact _c2 _E 17 f13 f6.1 f7 hh0 hh1
  ·obtain f19|f19:=f19
   ·obtain f20|f20|f20:=f20
    ·exact _c0 _E 15 f19 f20
    ·obtain f29|f29|f29:=f29
     ·exact _c20 _E 24 bad f10 f13 f15 f18.2 f19 f20 f29 f9
     ·exact _c0 _E 15 f19 f29
     ·exact _c20 _E 25 bad f10 f14 f15 f18.2 f19 f20 f29 f6.2 f9 hh1
    ·obtain hh4|hh4:=lt_or_ge (a+y+ρ-2*τ) 2
     ·exact _c20 _E 26 bad f10 f15 f19 f20 f5 f6.2 f9 hh0 hh1 hh4
     ·obtain hh5|hh5:=lt_or_ge ρ 0
      ·obtain hh6|hh6:=lt_or_ge (ρ/2) 0
       ·obtain hh7|hh7:=lt_or_ge a 3
        ·exact _c2 _E 21 f112 f20 hh5 hh7
        ·obtain hh8|hh8:=lt_or_ge (2*a+5*ρ-2*τ) 1
         ·exact _c2 _E 22 f20 hh8
         ·exact _c20 _E 27 bad f10 f13 f15 f18.2 f19 f4.2 f9 hh8
       ·exact _c2 _E 24 f12.1 hh5 hh6
      ·exact _c20 _E 28 bad f10 f15 f18.2 f19 f4.2 f6.2 f7 f9 hh1 hh5
   ·exact _c2 _E 26 f19 hh0

theorem uBYhBoost76 {j:ℕ} (lev:True) :
 uAC676 ⟨315536,1475712,0,-193351,-1493322,2782709,0⟩ rateOneBoost76 1 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have cap:=s.kind
 interval_cases k
 ·have v:=uDJbBoost76 s div info lev
  norm_num [rateOneBoost76,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=uDJcBoost76 s div info lev
  norm_num [rateOneBoost76,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=uDJdBoost76 s div info lev
  by_cases ap : (1:ℤ) ≤ a <;> norm_num [rateOneBoost76,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 ·have v:=uDJeBoost76 s div info lev
  norm_num [rateOneBoost76,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=uDJfBoost76 s div info lev
  norm_num [rateOneBoost76,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]

end ProximityPrize.SubmissionBinaryLower.ufn.J60
