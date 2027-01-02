import ProximityPrize.SubmissionBinaryLower.Beta9bOne69
import ProximityPrize.SubmissionBinaryLower.FlatNative70
import ProximityPrize.SubmissionBinaryLower.CompanionNrEighthRoot71
import ProximityPrize.SubmissionBinaryLower.CompanionNrEighthFlat71
import ProximityPrize.SubmissionBinaryLower.TMoveAt69
import ProximityPrize.SubmissionBinaryLower.BetaReceiptFourPlain76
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
private abbrev L0:FQ.E:=.v 0
private abbrev L6:FQ.E:=.v 1
private abbrev K6:FQ.E:=.v 2
private abbrev L5:FQ.E:=.v 3
private abbrev X0:FQ.E:=.v 4
private abbrev C7:FQ.E:=.v 5
private abbrev S3:FQ.E:=.v 6
private abbrev X1:FQ.E:=.v 7
private abbrev U5:FQ.E:=.v 8
private abbrev pR:FQ.E:=.v 9
private abbrev M1:FQ.E:=.v 10
private abbrev y1Q:FQ.E:=.v 11
private abbrev P9:FQ.E:=.v 12
private abbrev y1o:FQ.E:=.v 13
private abbrev K4:FQ.E:=.v 14
private abbrev X8:FQ.E:=.v 15
private abbrev y1R:FQ.E:=.v 16
private abbrev y1S:FQ.E:=.v 17
private abbrev D2:FQ.E:=.v 18
private abbrev y1T:FQ.E:=.v 19
private abbrev y1U:FQ.E:=.v 20
private abbrev y1p:FQ.E:=.v 21
private abbrev y1V:FQ.E:=.v 22
private abbrev y1W:FQ.E:=.v 23
private abbrev y1X:FQ.E:=.v 24
private abbrev y1Y:FQ.E:=.v 25
private abbrev y1Z:FQ.E:=.v 26
private abbrev y10:FQ.E:=.v 27
private abbrev y11:FQ.E:=.v 28
private abbrev y12:FQ.E:=.v 29
private abbrev y13:FQ.E:=.v 30
private abbrev I0:FQ.E:=.v 31
private abbrev y14:FQ.E:=.v 32
private abbrev y15:FQ.E:=.v 33
private abbrev y16:FQ.E:=.v 34
private abbrev y17:FQ.E:=.v 35
private abbrev y18:FQ.E:=.v 36
private abbrev y19:FQ.E:=.v 37
private abbrev y1q:FQ.E:=.v 38
private abbrev y2a:FQ.E:=.v 39
private abbrev y2b:FQ.E:=.v 40
private abbrev y2c:FQ.E:=.v 41
private abbrev y2d:FQ.E:=.v 42
private abbrev y2e:FQ.E:=.v 43
private abbrev y2f:FQ.E:=.v 44
private abbrev G4:FQ.R:=(_l (_k 0) X0)
private abbrev _rb:FQ.R:=(_l S3 (_k 0))
private abbrev _rc:FQ.R:=(_l (_s (_m 4 C7) (_m 3 X0)) (_s (_m 2 L5) L6))
private abbrev _rd:FQ.R:=(_l K6 (_k 0))
private abbrev S2:FQ.R:=(_l K6 (_k 1))
private abbrev _rf:FQ.R:=(_l (_m 2 pR) (_s L0 K6))
private abbrev _rg:FQ.R:=(_l (_a X0 C7) (_k 1))
private abbrev _rh:FQ.R:=(_l (_k 0) M1)
private abbrev _ri:FQ.R:=(_l (_a (_s L5 L0) L6) X1)
private abbrev _rj:FQ.R:=(_l (_a X0 C7) (_k 0))
private abbrev _rk:FQ.R:=(_l (_g U5) X1)
private abbrev _rl:FQ.R:=(_l (_k 0) L6)
private abbrev _rm:FQ.R:=(_l (_s (_s L0 L5) L6) X1)
private abbrev _rn:FQ.R:=(_l (_k 0) L0)
private abbrev _ro:FQ.R:=(_l (_k 0) (_a L5 X0))
private abbrev _rp:FQ.R:=(_l C7 (_k 0))
private abbrev _rq:FQ.R:=(_l (_g L6) L5)
private abbrev _rr:FQ.R:=(_l (_m 8 U5) S3)
private abbrev _rs:FQ.R:=(_l (_a (_s L5 L0) L6) (_g U5))
private abbrev P8:FQ.R:=(_l (_k 0) C7)
private abbrev _ru:FQ.R:=(_l L6 (_a L0 X0))
private abbrev _rv:FQ.R:=(_l (_s S3 X1) (_m 16 y1Q))
private abbrev _rw:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 2501 L5)) (_m 2505 L0)) (_m (-4999) K6)) (_m (-441) L6)) (_m (-2499) S3)) (_m 2943 X0)) (_m (-9999) C7)) (_m 2500 X1)) (_k 0))
private abbrev _rx:FQ.R:=(_l (_k 0) X1)
private abbrev _ry:FQ.R:=(_l (_s (_a (_m 2 S3) P9) L0) L6)
private abbrev _rz:FQ.R:=(_l C7 K6)
private abbrev _rA:FQ.R:=(_l (_s L0 K6) (_m 2 pR))
private abbrev _rB:FQ.R:=(_l (_k 2) L0)
private abbrev _rC:FQ.R:=(_l (_k 1) X0)
private abbrev _rD:FQ.R:=(_l U5 (_a (_s L5 L0) L6))
private abbrev _rE:FQ.R:=(_l L6 (_k 0))
private abbrev _rF:FQ.R:=(_l (_k 8) U5)
private abbrev _rG:FQ.R:=(_l (_k 0) P9)
private abbrev _rI:FQ.R:=(_l (_k 16) U5)
private abbrev _rJ:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 2501 L5)) (_m 2505 L0)) (_m (-4999) K6)) (_m (-441) L6)) (_m (-2500) S3)) (_m 6551 X0)) (_m (-9999) C7)) (_m 2500 X1)) (_k 0))
private abbrev _rK:FQ.R:=(_l (_k 0) S3)
private abbrev _rL:FQ.R:=(_l (_k 4) U5)
private abbrev _rM:FQ.R:=(_l L6 (_s (_a (_m 2 L0) X0) (_m 4 C7)))
private abbrev _rO:FQ.R:=(_l (_s L0 L6) L5)
private abbrev _rP:FQ.R:=(_l (_k 0) K6)
private abbrev _rQ:FQ.R:=(_l (_m 5 L6) (_a (_a (_s (_a (_m 4 S3) (_m 4 L0)) (_m 2 K6)) (_m 5 X0)) (_k 2)))
private abbrev _rR:FQ.R:=(_l (_k 1) L5)
private abbrev _rS:FQ.R:=(_t X0 (_k 1))
private abbrev _rT:FQ.R:=(_l (_m 16 y1Q) (_s S3 X1))
private abbrev _rU:FQ.R:=(_l (_k 0) (_a (_s L5 L0) L6))
private abbrev _rV:FQ.R:=(_l (_s S3 X1) (_a L0 X0))
private abbrev _rW:FQ.R:=(_l (_s (_s (_s (_m 8 L5) (_m 4 L6)) (_k 34)) (_m 31 X0)) M1)
private abbrev _rX:FQ.R:=(_l (_k 32) U5)
private abbrev _rY:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 2501 L5)) (_m 2505 L0)) (_m (-2654) K6)) (_m (-469) L6)) (_m (-2499) S3)) (_m 6551 X0)) (_m (-9999) C7)) (_m 2500 X1)) (_k 0))
private abbrev _rZ:FQ.R:=(_l (_k 64) U5)
private abbrev iX:FQ.R:=(_l (_a (_s L5 L0) L6) (_k 0))
private abbrev _r1:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 363 L5)) (_m 520 L0)) (_m (-263) K6)) (_m (-26) L6)) (_m (-514) S3)) (_m 1002 X0)) (_m (-999) C7)) (_m 515 X1)) (_m 22 M1)) (_k 0))
private abbrev J7:FQ.R:=(_l (_k 0) y1o)
private abbrev _r3:FQ.R:=(_t K6 (_k 1))
private abbrev D0:FQ.R:=(_l (_a (_a (_s (_a (_s (_s (_s (_a (_m 39 L5) (_m 39 L0)) (_m 77 K6)) (_m 7 L6)) (_m 36 S3)) (_m 100 X0)) (_m 100 C7)) (_m 78 K4)) (_m 65 y1o)) (_k (-1)))
private abbrev _r5:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 3404 L5)) (_m 4412 L0)) (_m (-2458) K6)) (_m (-381) L6)) (_m (-4397) S3)) (_m 10005 X0)) (_m (-9382) C7)) (_m 4400 X1)) (_m 1000 M1)) (_k 0))
private abbrev _r6:FQ.R:=(_l (_s (_k 1) L6) L5)
private abbrev _r7:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 34946 L5)) (_m 42568 L0)) (_m (-23215) K6)) (_m (-4117) L6)) (_m (-42562) S3)) (_m 100002 X0)) (_m (-95795) C7)) (_m 42563 X1)) (_m 521 M1)) (_k 0))
private abbrev _r8:FQ.R:=(_l U5 (_k 4))
private abbrev _r9:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 3399 L5)) (_m 3403 L0)) (_m (-2230) K6)) (_m (-680) L6)) (_m (-3397) S3)) (_m 8746 X0)) (_m (-9999) C7)) (_m 3398 X1)) (_k 0))
private abbrev y0H:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 2501 L5)) (_m 2505 L0)) (_m 1 K6)) (_m (-500) L6)) (_m (-2499) S3)) (_m 3002 X0)) (_m (-9999) C7)) (_m 2500 X1)) (_k 0))
private abbrev j3:FQ.R:=(_l (_a (_s (_m 4 C7) (_m 3 X0)) y1o) (_s (_m 2 L5) L6))
private abbrev y2A:FQ.R:=(_l U5 (_k 8))
private abbrev y2B:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 2501 L5)) (_m 2504 L0)) (_m (-4999) K6)) (_m (-482) L6)) (_m (-2499) S3)) (_m 6332 X0)) (_m (-9999) C7)) (_m 2500 X1)) (_m 7019 (_k 0))) (_k 0))
private abbrev y0I:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 762 L5)) (_m 3469 L0)) (_m (-4224) K6)) (_m 761 L6)) (_m (-3464) S3)) (_m 10002 X0)) (_m (-3459) C7)) (_m 3464 X1)) (_m 652 M1)) (_k 0))
private abbrev y2C:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 2501 L5)) (_m 2504 L0)) (_m (-4999) K6)) (_m (-472) L6)) (_m (-2499) S3)) (_m 6551 X0)) (_m (-9999) C7)) (_m 2500 X1)) (_m 7029 (_k 0))) (_k 0))
private abbrev y2D:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 2501 L5)) (_m 2504 L0)) (_m (-4999) K6)) (_m (-482) L6)) (_m (-2499) S3)) (_m 6551 X0)) (_m (-9999) C7)) (_m 2500 X1)) (_m 7019 (_k 0))) (_k 0))
private abbrev y0p:FQ.R:=(_t C7 (_k 1))
private abbrev y0J:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 4245 L5)) (_m 6441 L0)) (_m (-3179) K6)) (_m (-130) L6)) (_m (-6426) S3)) (_m 10005 X0)) (_m 2 C7)) (_m 6429 X1)) (_m 1094 M1)) (_k 0))
private abbrev j4:FQ.R:=(_e (_s L0 K6) (_m 2 X8))
private abbrev I8:FQ.R:=(_l (_k 1) K6)
private abbrev y2E:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 955 L5)) (_m 4483 L0)) (_m (-4574) K6)) (_m 952 L6)) (_m (-4469) S3)) (_m 10005 X0)) (_m (-6748) C7)) (_m 4471 X1)) (_m 10000 (_k 0))) (_m 909 M1)) (_k 0))
private abbrev y0K:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 35516 L5)) (_m 160525 L0)) (_m 2700 K6)) (_m 35513 L6)) (_m (-160510) S3)) (_m 1000005 X0)) (_m (-176028) C7)) (_m 160513 X1)) (_m 33334 M1)) (_k 0))
private abbrev y1K:FQ.R:=(_l (_k 1) P9)
private abbrev D6:FQ.R:=(_e S3 (_k 0))
private abbrev y2F:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 2133 L5)) (_m 10004 L0)) (_m (-9999) K6)) (_m 2132 L6)) (_m (-9999) S3)) (_m 10002 X0)) (_m (-9999) C7)) (_m 10000 X1)) (_m 10001 (_k 0))) (_m 1135 M1)) (_k 0))
private abbrev y2G:FQ.R:=(_l L5 (_s L0 L6))
private abbrev y2H:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 21 L5)) (_m 104 L0)) (_m (-99) K6)) (_m 20 L6)) (_m (-99) S3)) (_m 102 X0)) (_m (-99) C7)) (_m 100 X1)) (_m 100 (_k 0))) (_m 11 M1)) (_k 0))
private abbrev S0:FQ.R:=(_e (_a (_s L5 L0) L6) (_m 2 D2))
private abbrev y0c:FQ.R:=(_l (_k 1) C7)
private abbrev S1:FQ.R:=(_e (_a X0 C7) (_k 0))
private abbrev y2I:FQ.R:=(_l (_a (_s L5 L0) L6) (_m (-3) U5))
private abbrev y04:FQ.R:=(_l U5 (_k 32))
private abbrev y0C:FQ.R:=(_l S3 (_m 64 y1R))
private abbrev K7:FQ.R:=(_e S3 (_m 16 y1p))
private abbrev y0D:FQ.R:=(_l (_k 2) U5)
private abbrev K9:FQ.R:=(_e L5 (_s L0 L6))
private abbrev y1I:FQ.R:=(_l U5 (_k 2))
private abbrev y0E:FQ.R:=(_l (_m 8 y1U) (_a (_s L5 L0) L6))
private abbrev y0b:FQ.R:=(_l U5 (_k 64))
private abbrev y2y:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 2135 L5)) (_m 10011 L0)) (_m (-9997) K6)) (_m 2132 L6)) (_m (-9997) S3)) (_m 10005 X0)) (_m 2 C7)) (_m 9999 X1)) (_m 10000 (_k 0))) (_m 1136 M1)) (_k 0))
private abbrev M6:FQ.R:=(_l (_k (-1)) K4)
private abbrev y2z:FQ.R:=(_l S3 L0)
private abbrev y1J:FQ.R:=(_l (_m 2 S3) (_a L6 L0))
private abbrev y05:FQ.R:=(_l (_m 32 y1S) S3)
private abbrev y06:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 2501 L5)) (_m 2504 L0)) (_m (-4999) K6)) (_m (-482) L6)) (_m (-2499) S3)) (_m 6332 X0)) (_m (-9999) C7)) (_m 2500 X1)) (_m 7019 K6)) (_k 0))
private abbrev y07:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 2501 L5)) (_m 2504 L0)) (_m (-4999) K6)) (_m (-482) L6)) (_m (-2499) S3)) (_m 6551 X0)) (_m (-9999) C7)) (_m 2500 X1)) (_m 7019 K6)) (_k 0))
private abbrev y0F:FQ.R:=(_l (_m 64 y1R) S3)
private abbrev C8:FQ.R:=(_l (_k 16) S3)
private abbrev C9:FQ.R:=(_l (_s S3 (_m 2 K4)) (_a L0 X0))
private abbrev y0G:FQ.R:=(_l (_k 128) U5)
private abbrev M7:FQ.R:=(_e L6 (_s (_a (_m 2 S3) P9) L0))
private abbrev y08:FQ.R:=(_l S3 (_m 32 y1S))
private abbrev y02:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 2501 L5)) (_m 2504 L0)) (_m (-4999) K6)) (_m (-472) L6)) (_m (-2499) S3)) (_m 6551 X0)) (_m (-9999) C7)) (_m 2500 X1)) (_m 7029 K6)) (_k 0))
private abbrev y2w:FQ.R:=(_l (_s (_a (_s L5 L0) L6) (_k 4)) (_m 8 y1V))
private abbrev y2x:FQ.R:=(_l L6 (_s (_a (_m 2 S3) P9) L0))
private abbrev y1G:FQ.R:=(_l P9 (_k 1))
private abbrev y03:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 955 L5)) (_m 4483 L0)) (_m (-4574) K6)) (_m 952 L6)) (_m (-4469) S3)) (_m 10005 X0)) (_m (-6748) C7)) (_m 4471 X1)) (_m 10000 K6)) (_m 909 M1)) (_k 0))
private abbrev y1H:FQ.R:=(_l (_k 4) M1)
private abbrev y0o:FQ.R:=(_t L5 (_k 1))
private abbrev y2N:FQ.R:=(_l (_k 3) L5)
private abbrev V4:FQ.R:=(_l (_k 0) K4)
private abbrev V7:FQ.R:=(_l (_a (_s L5 L0) L6) (_m 2 K4))
private abbrev I9:FQ.R:=(_e C7 (_k 0))
private abbrev y2O:FQ.R:=(_l L0 (_k 0))
private abbrev y0N:FQ.R:=(_l L5 (_k 1))
private abbrev y2P:FQ.R:=(_l (_g U5) (_a (_s L5 L0) L6))
private abbrev y2Q:FQ.R:=(_l (_m 5 S3) (_m 4 L0))
private abbrev y2R:FQ.R:=(_l S3 (_m 256 y1T))
private abbrev y1e:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 2133 L5)) (_m 10004 L0)) (_m (-9999) K6)) (_m 2132 L6)) (_m (-9999) S3)) (_m 10002 X0)) (_m (-9999) C7)) (_m 10000 X1)) (_m 10001 K6)) (_m 1135 M1)) (_k 0))
private abbrev y1f:FQ.R:=(_l (_k 1) L0)
private abbrev M0:FQ.R:=(_l (_k 0) X8)
private abbrev y2S:FQ.R:=(_e K6 (_k 0))
private abbrev y1P:FQ.R:=(_l (_k 2) L6)
private abbrev V8:FQ.R:=(_t y1p (_k 2))
private abbrev V9:FQ.R:=(_l (_k 2) y1p)
private abbrev y1g:FQ.R:=(_l (_m 4 y1W) (_a (_s L5 L0) L6))
private abbrev y2T:FQ.R:=(_l (_m 256 y1T) S3)
private abbrev y2U:FQ.R:=(_l (_m 11 U5) (_a (_s L5 L0) L6))
private abbrev y2K:FQ.R:=(_l S3 (_m 8 U5))
private abbrev y0L:FQ.R:=(_l (_m 8 y1X) (_s S3 X1))
private abbrev y2L:FQ.R:=(_l (_s (_a (_s L5 L0) L6) (_k 8)) (_m 16 y10))
private abbrev y1N:FQ.R:=(_l U5 (_k 16))
private abbrev y1b:FQ.R:=(_l (_k 1) L6)
private abbrev y0M:FQ.R:=(_l (_s S3 X1) (_m 8 y1X))
private abbrev y1c:FQ.R:=(_l L6 (_k (-1)))
private abbrev T7:FQ.R:=(_l (_s (_s L0 L5) L6) (_m 2 K4))
private abbrev V3:FQ.R:=(_l (_k 1) X8)
private abbrev y1d:FQ.R:=(_l (_s S3 X1) (_m 4 y1Y))
private abbrev y1O:FQ.R:=(_l (_k 0) L5)
private abbrev y2M:FQ.R:=(_l (_m 32 y12) (_a (_s L5 L0) L6))
private abbrev y09:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 2135 L5)) (_m 10011 L0)) (_m (-9997) K6)) (_m 2132 L6)) (_m (-9997) S3)) (_m 10005 X0)) (_m 2 C7)) (_m 9999 X1)) (_m 10000 K6)) (_m 1136 M1)) (_k 0))
private abbrev y1L:FQ.R:=(_l S3 (_m 128 y11))
private abbrev y1M:FQ.R:=(_l (_m 128 y11) S3)
private abbrev P5:FQ.R:=(_l (_g X0) L5)
private abbrev P6:FQ.R:=(_e P9 (_k 1))
private abbrev y1a:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 21 L5)) (_m 104 L0)) (_m (-99) K6)) (_m 20 L6)) (_m (-99) S3)) (_m 102 X0)) (_m (-99) C7)) (_m 100 X1)) (_m 100 K6)) (_m 11 M1)) (_k 0))
private abbrev y2J:FQ.R:=(_l (_s (_m 2 S3) X0) L0)
private abbrev y1k:FQ.R:=(_l (_m 4 y1Y) (_s S3 X1))
private abbrev y2W:FQ.R:=(_t L5 (_k 3))
private abbrev y1h:FQ.R:=(_l (_m 64 y14) (_a (_s L5 L0) L6))
private abbrev E0:FQ.R:=(_e (_a (_s L5 L0) L6) (_a (_m 4 I0) (_k 2)))
private abbrev y1i:FQ.R:=(_l S3 (_m 512 y13))
private abbrev y1j:FQ.R:=(_l (_m 512 y13) S3)
private abbrev y0d:FQ.R:=(_t D2 (_k 0))
private abbrev P7:FQ.R:=(_t X8 (_k 1))
private abbrev y2V:FQ.R:=(_l (_m 3 U5) (_a (_s L5 L0) L6))
private abbrev y23:FQ.R:=(_l (_m 16 U5) S3)
private abbrev y0O:FQ.R:=(_l (_a (_s L5 L0) L6) (_m 8 y1U))
private abbrev y24:FQ.R:=(_l (_a (_s L5 L0) L6) (_m 16 y15))
private abbrev y25:FQ.R:=(_l (_m 16 y15) (_a (_s L5 L0) L6))
private abbrev y0P:FQ.R:=(_t K4 (_k 7))
private abbrev y0Q:FQ.R:=(_l (_k 6) X8)
private abbrev y26:FQ.R:=(_l S3 (_m 16 y16))
private abbrev y27:FQ.R:=(_l (_m 16 y16) S3)
private abbrev y28:FQ.R:=(_l (_s (_m 20 L5) (_k 43)) M1)
private abbrev y1n:FQ.R:=(_l (_a (_s L5 L0) L6) (_m 4 y1W))
private abbrev y2X:FQ.R:=(_l (_a (_s L5 L0) L6) (_m 9 U5))
private abbrev y2Y:FQ.R:=(_l (_s (_a (_s L5 L0) L6) (_k 64)) (_m 128 y17))
private abbrev y2Z:FQ.R:=(_l (_m 2 y2a) (_s S3 X1))
private abbrev y20:FQ.R:=(_l (_s (_a (_s L5 L0) L6) (_k 2)) (_m 4 y2b))
private abbrev y21:FQ.R:=(_l (_m 2 y2c) (_a (_s L5 L0) L6))
private abbrev y22:FQ.R:=(_l (_s (_a (_s L5 L0) L6) (_k 32)) (_m 64 y19))
private abbrev y1l:FQ.R:=(_l (_s (_s L0 U5) K6) (_m 2 y1Z))
private abbrev y1m:FQ.R:=(_l (_m 2 y1Z) (_s (_s L0 U5) K6))
namespace a1K
section
noncomputable section
private def fc {α :Type} (x:Nat) (f:Nat->α) :α :=
 @Nat.rec (fun _=>α) (f 0) (fun m _=>f (Nat.succ m)) x
private def fc3 {α :Type} (x y z:Nat) (f:Nat->Nat->Nat->α) :α :=
 fc x fun x'=>fc y fun y'=>fc z fun z'=>f x' y' z'
private theorem y2k {α :Type} (x:Nat) (f:Nat->α):fc x f=f x:=by cases x<;>rfl
private theorem T2 {α :Type} (x y z:Nat) (f:Nat->Nat->Nat->α):fc3 x y z f=f x y z:=by
 simp only [fc3,y2k]
private theorem L7 (a b:Nat):Nat.add a b=a + b:=rfl
private theorem F5 (a b:Nat):Nat.mul a b=a * b:=rfl
private theorem I5 (a b:Nat):Nat.sub a b=a-b:=rfl
private theorem y0e (k:Nat):Nat.shiftLeft 1 k=2^k:=by
 change 1 <<< k=2^k;rw [Nat.shiftLeft_eq,one_mul]
private def P2:Nat:=281474976710656
private def H48:Nat:=140737488355328
private def M48:Nat:=281474976710655
inductive FT (α :Type) where
 | l (x :α)
 | b (m:Nat) (a c:FT α)
abbrev b2 {α :Type} (i:Nat) (x0 x1 :α):FT α :=
 .b (Nat.add i 1) (.l x0) (.l x1)
abbrev b3 {α :Type} (i:Nat) (x0 x1 x2 :α):FT α :=
 .b (Nat.add i 1) (.l x0) (b2 (Nat.add i 1) x1 x2)
abbrev b4 {α :Type} (i:Nat) (x0 x1 x2 x3 :α):FT α :=
 .b (Nat.add i 2) (b2 i x0 x1) (b2 (Nat.add i 2) x2 x3)
abbrev b8 {α :Type} (i:Nat) (x0 x1 x2 x3 x4 x5 x6 x7 :α):FT α :=
 .b (Nat.add i 4) (b4 i x0 x1 x2 x3) (b4 (Nat.add i 4) x4 x5 x6 x7)
abbrev b16 {α :Type} (i:Nat) (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 :α):FT α :=
 .b (Nat.add i 8) (b8 i x0 x1 x2 x3 x4 x5 x6 x7) (b8 (Nat.add i 8) x8 x9 x10 x11 x12 x13 x14 x15)
inductive FF where
 | r (x:FQ.R)
 | o (a c:FF)
 | a (x y:FF)
 | skip
structure N3 where
 p:Nat
 n:Nat
 r:Nat
structure OB where
 neg:Bool
 mag:Nat
 rad:Nat
inductive Ck where
 | atom (v:OB)
 | alt (a c:Ck)
 | both (a c:Ck)
private def K8 {α :Type} (t:FT α) (i:Nat) :α :=
 @FT.rec α (fun _=>α) (fun x=>x)
  (fun m _ _ l r => @Bool.casesOn (fun _=>α) (Nat.blt i m) r l) t
private def aNM {α :Type} (t:FT α) (i:Nat) (v :α):FT α :=
 @FT.rec α (fun _=>FT α) (fun _ => .l v)
  (fun m a b l r => @Bool.casesOn (fun _=>FT α) (Nat.blt i m) (.b m a r) (.b m l b)) t
private def w1 (e:FQ.E):N3 :=
  @FQ.E.rec (fun _=>N3)
    (fun i=>⟨Nat.shiftLeft 1 (Nat.mul 48 (Nat.succ i)),0,1⟩)
    (fun k => @Int.casesOn (fun _=>N3) k
      (fun m=>⟨m,0,m⟩)
      (fun m=>let m':=Nat.succ m;⟨0,m',m'⟩))
    (fun _ _ a b => @N3.casesOn (fun _=>N3) a fun ap an ar =>
      @N3.casesOn (fun _=>N3) b fun bp bn br=>⟨Nat.add ap bp,Nat.add an bn,Nat.add ar br⟩)
    (fun _ _ a b => @N3.casesOn (fun _=>N3) a fun ap an ar =>
      @N3.casesOn (fun _=>N3) b fun bp bn br=>⟨Nat.add ap bn,Nat.add an bp,Nat.add ar br⟩)
    (fun k _ a => @Int.casesOn (fun _=>N3) k
      (fun m => @N3.casesOn (fun _=>N3) a fun ap an ar=>⟨Nat.mul m ap,Nat.mul m an,Nat.mul m ar⟩)
      (fun m=>let m':=Nat.succ m; @N3.casesOn (fun _=>N3) a fun ap an ar=>⟨Nat.mul m' an,Nat.mul m' ap,Nat.mul m' ar⟩))
    (fun _ k a => @Int.casesOn (fun _=>N3) k
      (fun m => @N3.casesOn (fun _=>N3) a fun ap an ar=>⟨Nat.mul m ap,Nat.mul m an,Nat.mul m ar⟩)
      (fun m=>let m':=Nat.succ m; @N3.casesOn (fun _=>N3) a fun ap an ar=>⟨Nat.mul m' an,Nat.mul m' ap,Nat.mul m' ar⟩))
    (fun _ a => @N3.casesOn (fun _=>N3) a fun ap an ar=>⟨an,ap,ar⟩)
    e
private def S7 (p n r:Nat):OB :=
 @Bool.casesOn (fun _=>OB) (Nat.ble n p) ⟨true,Nat.sub n p,r⟩ ⟨false,Nat.sub p n,r⟩
private def Q3 (r:FQ.R):Ck :=
  @FQ.R.casesOn (fun _=>Ck) r
    (fun a b => @N3.casesOn (fun _=>Ck) (w1 a) fun ap an ar =>
      @N3.casesOn (fun _=>Ck) (w1 b) fun bp bn br =>
        .atom (S7 (Nat.add ap bn) (Nat.add an bp) (Nat.add ar br)))
    (fun a b => @N3.casesOn (fun _=>Ck) (w1 a) fun ap an ar =>
      @N3.casesOn (fun _=>Ck) (w1 b) fun bp bn br =>
        .atom (S7 (Nat.succ (Nat.add ap bn)) (Nat.add an bp) (Nat.succ (Nat.add ar br))))
    (fun a b => @N3.casesOn (fun _=>Ck) (w1 a) fun ap an ar =>
      @N3.casesOn (fun _=>Ck) (w1 b) fun bp bn br =>
        .atom (S7 (Nat.add bp an) (Nat.add bn ap) (Nat.add ar br)))
    (fun a b => @N3.casesOn (fun _=>Ck) (w1 a) fun ap an ar =>
      @N3.casesOn (fun _=>Ck) (w1 b) fun bp bn br =>
        .atom (S7 (Nat.succ (Nat.add bp an)) (Nat.add bn ap) (Nat.succ (Nat.add ar br))))
    (fun a b => @N3.casesOn (fun _=>Ck) (w1 a) fun ap an ar =>
      @N3.casesOn (fun _=>Ck) (w1 b) fun bp bn br =>
        .both (.atom (S7 (Nat.add ap bn) (Nat.add an bp) (Nat.add ar br)))
              (.atom (S7 (Nat.add bp an) (Nat.add bn ap) (Nat.add ar br))))
private def Z0 (f:FF):Ck :=
 @FF.rec (fun _=>Ck)
  (fun x=>Q3 x)
  (fun _ _ l r => .alt l r)
  (fun _ _ l r => .both l r)
  (.atom ⟨false,0,0⟩) f
private def Z1 (t:FT FF):FT Ck :=
 @FT.rec FF (fun _=>FT Ck) (fun f => .l (Z0 f)) (fun m _ _ l r => .b m l r) t
private def y2q (lo:Nat):FT Ck := .b (Nat.add lo 1) (.l (.atom ⟨false,0,0⟩)) (.l (.atom ⟨false,0,0⟩))
private def y2r (lo:Nat):FT Ck := .b (Nat.add lo 2) (y2q lo) (y2q (Nat.add lo 2))
private def y2s (lo:Nat):FT Ck := .b (Nat.add lo 4) (y2r lo) (y2r (Nat.add lo 4))
private def y2p (lo:Nat):FT Ck := .b (Nat.add lo 8) (y2s lo) (y2s (Nat.add lo 8))
private def T5 (n:Nat) (t:FT Ck):FT Ck := .b n t (y2p n)
private def T3 (s:Bool) (ef:Ck):Ck :=
 @Ck.casesOn (fun _=>Ck) ef (fun v => .atom v)
  (fun l r => @Bool.casesOn (fun _=>Ck) s l r) (fun l r => .both l r)
private def G7 (s:Bool) (i:Nat) (t:FT Ck):FT Ck :=
 aNM t i (T3 s (K8 t i))
private def S5 (s:Bool) (ef:Ck):OB :=
  @Ck.casesOn (fun _=>OB) ef (fun v=>v) (fun _ _=>⟨false,0,0⟩)
    (fun l r => @Ck.casesOn (fun _=>OB) (@Bool.casesOn (fun _=>Ck) s l r)
      (fun v=>v) (fun _ _=>⟨false,0,0⟩) (fun _ _=>⟨false,0,0⟩))
private def G6 (p neg r:Nat):Bool :=
 Nat.ble (Nat.add neg 1) p && Nat.ble (Nat.add r p) (Nat.add neg M48)
private def U2 (neg:Bool) (u v:Nat):Nat :=
  let sh:=Nat.mul 48 (Nat.add v 1)
  let y1r:=Nat.land (Nat.shiftRight u (Nat.sub sh 1)) 1
  let d:=Nat.add (Nat.land (Nat.shiftRight u sh) M48) y1r
  @Bool.casesOn (fun _=>Nat) (Nat.beq d P2)
    (@Bool.casesOn (fun _=>Nat) (Nat.blt d H48)
      (Nat.add (Nat.shiftLeft (Nat.sub P2 d) 1) (@Bool.casesOn (fun _=>Nat) neg 1 0))
      (Nat.add (Nat.shiftLeft d 1) (@Bool.casesOn (fun _=>Nat) neg 0 1)))
    0
private def F6 (p neg v T0 rmg:Nat) (rn:Bool) (rm:Nat):Nat :=
  let y0q:=Nat.blt p neg
  let y29 := @Bool.casesOn (fun _=>Nat) y0q (Nat.sub p neg) (Nat.sub neg p)
  let ta:=U2 y0q y29 v
  @Bool.casesOn (fun _=>Nat) (Nat.beq rmg 1)
    (@Bool.casesOn (fun _=>Nat) (Nat.beq rmg 0)
      (@Bool.casesOn (fun _=>Nat) (Nat.beq (Nat.land ta 1) T0)
        (Nat.div (Nat.shiftRight ta 1) rmg) 0)
      (let tr:=U2 rn rm v
       let rm2:=Nat.shiftRight tr 1
       @Bool.casesOn (fun _=>Nat) (Nat.beq rm2 0)
         (@Bool.casesOn (fun _=>Nat) (Nat.beq (Nat.land ta 1) (Nat.land tr 1))
           (Nat.div (Nat.shiftRight ta 1) rm2) 0) 0))
    (@Bool.casesOn (fun _=>Nat) (Nat.beq (Nat.land ta 1) T0)
      (Nat.shiftRight ta 1) 0)
private def aNm (cur:FT Ck) (gRule gTerm nRules:Nat) :
    Nat->Nat->Nat->Nat->Nat->(Nat->Nat->Nat->Bool)->Bool :=
  @Nat.rec (fun _=>Nat->Nat->Nat->Nat->(Nat->Nat->Nat->Bool)->Bool)
    (fun _ _ _ _ _=>false)
    (fun _ ih sid p neg r cont =>
      @Bool.casesOn (fun _=>Bool) (Nat.blt sid nRules)
        (let tv:=Nat.land (Nat.shiftRight gTerm (Nat.mul (Nat.sub sid nRules) 21)) 2097151
         let idx:=Nat.land tv 255
         let sd:=Nat.beq (Nat.land (Nat.shiftRight tv 8) 1) 1
         let v:=Nat.land (Nat.shiftRight tv 9) 63
         let T0:=Nat.land (Nat.shiftRight tv 15) 1
         let rmg:=Nat.shiftRight tv 16
         @OB.casesOn (fun _=>Bool) (S5 sd (K8 cur idx)) fun vn vm vr =>
           let a:=F6 p neg v T0 rmg vn vm
           @Bool.casesOn (fun _=>Bool) vn
             (fc3 (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)) cont)
             (fc3 p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr)) cont))
        (let pr:=Nat.land (Nat.shiftRight gRule (Nat.mul sid 24)) 16777215
         ih (Nat.land pr 4095) p neg r fun p1 n1 r1 =>
         ih (Nat.shiftRight pr 12) p1 n1 r1 cont))
private def a9b (u:Nat) (k:Nat->Nat->Bool):Bool :=
  @Bool.casesOn (fun _=>Bool) (Nat.beq (Nat.land u 1) 0)
    (@Bool.casesOn (fun _=>Bool) (Nat.beq (Nat.land u 2) 0)
      (k (Nat.land (Nat.shiftRight u 2) 4095) (Nat.shiftRight u 14))
      (k (Nat.add 64 (Nat.land (Nat.shiftRight u 2) 255)) (Nat.shiftRight u 10)))
    (k (Nat.land (Nat.shiftRight u 1) 63) (Nat.shiftRight u 7))
private def a5J (cur:FT Ck) (gRule gTerm nRules:Nat) :
    Nat->Nat->Nat->Nat->Nat->(Nat->Bool)->Bool :=
  @Nat.rec (fun _=>Nat->Nat->Nat->Nat->(Nat->Bool)->Bool)
    (fun p neg r u cont=>G6 p neg r && cont u)
    (fun _ ih p neg r u cont =>
      a9b u fun sid u' =>
      aNm cur gRule gTerm nRules 32 sid p neg r fun p' n' r' =>
      ih p' n' r' u' cont)
private def bi6 (u:Nat) (k:Nat->Nat->Bool):Bool :=
  @Bool.casesOn (fun _=>Bool) (Nat.beq (Nat.land u 1) 0)
    (@Bool.casesOn (fun _=>Bool) (Nat.beq (Nat.land u 2) 0)
      (let wb:=Nat.land (Nat.shiftRight u 2) 63
       let u1:=Nat.shiftRight u 8
       k (Nat.add 1 (Nat.land u1 (Nat.sub (Nat.shiftLeft 1 wb) 1))) (Nat.shiftRight u1 wb))
      (k (Nat.add 2 (Nat.land (Nat.shiftRight u 2) 15)) (Nat.shiftRight u 6)))
    (k 1 (Nat.shiftRight u 1))
private def aGc (cur:FT Ck) (gRule gTerm nRules np:Nat) :
    Nat->Nat->Nat->Nat->Nat->(Nat->Bool)->Bool :=
  @Nat.rec (fun _=>Nat->Nat->Nat->Nat->(Nat->Bool)->Bool)
    (fun p neg r u cont=>a5J cur gRule gTerm nRules np p neg r u cont)
    (fun _ ih p neg r u cont =>
      let idx:=Nat.land u 255
      let sd:=Nat.beq (Nat.land (Nat.shiftRight u 8) 1) 1
      bi6 (Nat.shiftRight u 9) fun w u' =>
      @OB.casesOn (fun _=>Bool) (S5 sd (K8 cur idx)) fun vn vm vr =>
        @Bool.casesOn (fun _=>Bool) vn
          (fc3 (Nat.add p (Nat.mul w vm)) neg (Nat.add r (Nat.mul w vr)) fun p' n' r'=>ih p' n' r' u' cont)
          (fc3 p (Nat.add neg (Nat.mul w vm)) (Nat.add r (Nat.mul w vr)) fun p' n' r'=>ih p' n' r' u' cont))
private def M8 (cur:FT Ck) (gRule gTerm nRules u:Nat) (cont:Nat->Bool):Bool :=
 aGc cur gRule gTerm nRules (Nat.land (Nat.shiftRight u 4) 63) (Nat.land u 15) 0 0 0 (Nat.shiftRight u 10) cont
private def y0v (zz:Nat):Int :=
 @Bool.casesOn (fun _=>Int) (Nat.beq (Nat.land zz 1) 0)
  (Int.negSucc (Nat.shiftRight zz 1)) (Int.ofNat (Nat.shiftRight zz 1))
private def aAW (gRule gTerm nRules:Nat) (zLD:FT Nat) :
    Nat->FT Ck->Nat->(Nat->Bool)->Bool :=
  @Nat.rec (fun _=>FT Ck->Nat->(Nat->Bool)->Bool)
    (fun _ _ _=>false)
    (fun _ ih cur u cont =>
      let tag:=Nat.land u 3
      let u1:=Nat.shiftRight u 2
      @Bool.casesOn (fun _=>Bool) (Nat.beq tag 0)
        (@Bool.casesOn (fun _=>Bool) (Nat.beq tag 1)
          (@Bool.casesOn (fun _=>Bool) (Nat.beq tag 2)
            (let v:=Nat.land u1 63
             let sl:=Nat.land (Nat.shiftRight u1 6) 255
             let k:=y0v (Nat.land (Nat.shiftRight u1 14) 4095)
             ih (aNM cur sl (Q3 (.lt (.v v) (.k k)))) (Nat.shiftRight u1 26)
               (fun uR=>ih (aNM cur sl (Q3 (.le (.k k) (.v v)))) uR cont))
            (M8 cur gRule gTerm nRules u1 cont))
          (ih cur (K8 zLD (Nat.land u1 4095)) (fun _=>cont (Nat.shiftRight u1 12))))
        (let idx:=Nat.land u1 255
         ih (G7 false idx cur) (Nat.shiftRight u1 8) (fun uR=>ih (G7 true idx cur) uR cont)))
inductive aNK where
 | d (i:Nat) (l r:aNK)
 | k (v sl:Nat) (c:Int) (l r:aNK)
 | c (u:Nat)
private def a5n (gRule gTerm nRules:Nat) (zLD:FT Nat):aNK->FT Ck->Bool :=
  @aNK.rec (fun _=>FT Ck->Bool)
    (fun i _ _ ihl ihr cur=>ihl (G7 false i cur) && ihr (G7 true i cur))
    (fun v sl c _ _ ihl ihr cur =>
      ihl (aNM cur sl (Q3 (.lt (.v v) (.k c)))) && ihr (aNM cur sl (Q3 (.le (.k c) (.v v)))))
    (fun u cur=>aAW gRule gTerm nRules zLD 256 cur u (fun _=>true))
private def K5 (lo:Nat):List FQ.R->FT Ck
 | [] => .l (.atom ⟨false,0,0⟩)
 | [r] => .l (Q3 r)
 | r ::rs => .b (Nat.add lo 1) (.l (Q3 r)) (K5 (Nat.add lo 1) rs)
private def H2:List Int->List Int->List Int
 | [],ys=>ys
 | x ::xs,[]=>x ::xs
 | x ::xs,y ::ys=>(x + y) ::H2 xs ys
private def p9 (c:Int):List Int->List Int
 | []=>[]
 | x ::xs=>c * x ::p9 c xs
private def F3:Nat->List Int
 | 0=>[1]
 | n + 1=>0 ::F3 n
private def anx (env:List Int) (i:Nat):List Int->Int
 | []=>0
 | c ::cs=>c * FQ.get env i + anx env (i + 1) cs
private def aqn (env:List Int):List Int->Int
 | []=>0
 | c ::cs=>c + anx env 0 cs
private def aau (B:Int):List Int->Int
 | []=>0
 | c ::cs=>c + B * aau B cs
private def H0:List Int->Nat
 | []=>0
 | c ::cs=>c.natAbs + H0 cs
private theorem E8 (env:List Int) : ∀ (i:Nat) (f g:List Int),
  anx env i (H2 f g)=anx env i f + anx env i g
 | _,[],g=>by simp [H2,anx]
 | _,x ::f,[]=>by simp [H2,anx]
 | i,x ::f,y ::g=>by simp only [H2,anx,E8 env (i + 1) f g];ring
private theorem Q9 (env:List Int) : ∀ (f g:List Int),
  aqn env (H2 f g)=aqn env f + aqn env g
 | [],g=>by simp [H2,aqn]
 | x ::f,[]=>by simp [H2,aqn]
 | x ::f,y ::g=>by simp only [H2,aqn,E8];ring
private theorem U8 (env:List Int) (c:Int) : ∀ (i:Nat) (f:List Int),
  anx env i (p9 c f)=c * anx env i f
 | _,[]=>by simp [p9,anx]
 | i,x ::f=>by simp only [p9,anx,U8 env c (i + 1) f];ring
private theorem S4 (env:List Int) (c:Int) : ∀ (f:List Int),
  aqn env (p9 c f)=c * aqn env f
 | []=>by simp [p9,aqn]
 | x ::f=>by simp only [p9,aqn,U8];ring
private theorem D3 (B:Int) : ∀ (f g:List Int),
  aau B (H2 f g)=aau B f + aau B g
 | [],g=>by simp [H2,aau]
 | x ::f,[]=>by simp [H2,aau]
 | x ::f,y ::g=>by simp only [aau,H2,D3 B f g];ring
private theorem L4 (B c:Int) : ∀ (f:List Int),
  aau B (p9 c f)=c * aau B f
 | []=>by simp [p9,aau]
 | x ::f=>by simp only [p9,aau,L4 B c f];ring
private theorem S6 : ∀ (f g:List Int),H0 (H2 f g)<=H0 f + H0 g
 | [],g=>by simp [H2,H0]
 | x ::f,[]=>by simp [H2,H0]
 | x ::f,y ::g=>by
  have ih:=S6 f g
  have hxy:(x + y).natAbs<=x.natAbs + y.natAbs:=Int.natAbs_add_le x y
  simp only [H2,H0];omega
private theorem H6 (c:Int) : ∀ (f:List Int),H0 (p9 c f)<=c.natAbs * H0 f
 | []=>by simp [p9,H0]
 | x ::f=>by
  have ih:=H6 c f
  simp only [p9,H0,Int.natAbs_mul,Nat.mul_add];omega
private theorem I1 (env:List Int) : ∀ (i j:Nat),anx env i (F3 j)=FQ.get env (i + j)
 | i,0=>by simp [F3,anx]
 | i,j + 1=>by simp only [F3,anx,zero_mul,zero_add,I1 env (i + 1) j];congr 1;omega
private theorem U9 (B:Int) : ∀ (j:Nat),aau B (F3 j)=B^j
 | 0=>by simp [F3,aau]
 | j + 1=>by simp only [F3,aau,zero_add,U9 B j,pow_succ']
private theorem U4 : ∀ (j:Nat),H0 (F3 j)=1
 | 0=>by decide
 | j + 1=>by simp [F3,H0,U4 j]
private theorem C0 (B:Int) (hB:0 < B) : ∀ (cs:List Int),
  (H0 cs:Int) < B->aau B cs=0 -> ∀ (env:List Int) (i:Nat),anx env i cs=0
 | [],_,_,_,_=>rfl
 | c ::cs,hrad,hev,env,i=>by
  simp only [H0,Nat.cast_add] at hrad;simp only [aau] at hev
  have P0:aau B cs=0:=by
   by_contra hne
   have y1s:1 <= |aau B cs| := Int.one_le_abs hne
   have hc : |c| = (c.natAbs:Int):=Int.abs_eq_natAbs c
   have y1t:B <= |B * aau B cs| := by rw [abs_mul,abs_of_pos hB];exact le_mul_of_one_le_right (le_of_lt hB) y1s
   have hbc:B * aau B cs=-c:=by omega
   rw [hbc,abs_neg,hc] at y1t;omega
  have hc0:c=0:=by rw [P0,mul_zero,add_zero] at hev;exact hev
  have ih:=C0 B hB cs (by omega) P0 env (i + 1)
  simp only [anx,hc0,zero_mul,zero_add,ih]
private def p3:FQ.E->List Int
 | .v i=>0 ::F3 i
 | .k c=>[c]
 | .add a b=>H2 (p3 a) (p3 b)
 | .sub a b=>H2 (p3 a) (p9 (-1) (p3 b))
 | .mul c a=>p9 c (p3 a)
 | .mulr a c=>p9 c (p3 a)
 | .neg a=>p9 (-1) (p3 a)
private theorem H8 (env:List Int) : ∀ (e:FQ.E),aqn env (p3 e)=FQ.den env e
 | .v i=>by simp [p3,aqn,FQ.den,I1]
 | .k c=>by simp [p3,aqn,anx,FQ.den]
 | .add a b=>by simp [p3,Q9,H8 env a,H8 env b,FQ.den]
 | .sub a b=>by simp [p3,Q9,S4,H8 env a,H8 env b,FQ.den];ring
 | .mul c a=>by simp [p3,S4,H8 env a,FQ.den]
 | .mulr a c=>by simp [p3,S4,H8 env a,FQ.den];ring
 | .neg a=>by simp [p3,S4,H8 env a,FQ.den]
private theorem H5 : ∀ (e:FQ.E),
    aau (P2:Int) (p3 e)=((w1 e).p:Int)-(w1 e).n/\H0 (p3 e)<=(w1 e).r
  | .v i=>by
    simp only [p3,w1,aau,U9,H0,U4,F5,y0e,Nat.succ_eq_add_one]
    constructor
    · simp only [Nat.cast_zero,sub_zero,zero_add,P2]
      have h48:((281474976710656:Nat):Int)=(2:Int)^48:=by norm_num
      rw [h48, <- pow_succ', <- pow_mul,mul_comm 48 (i + 1)];norm_cast
    ·omega
  | .k c=>by
    cases c with
    | ofNat m=>simp [p3,w1,aau,H0]
    | negSucc m =>
      simp only [p3,w1,aau,H0,Int.negSucc_eq,Nat.succ_eq_add_one]
      constructor
      ·push_cast;ring
      · have:(-(↑m + 1:Int)).natAbs=m + 1:=by omega
        omega
  | .add a b=>by
    obtain⟨ha1,ha2⟩ := H5 a;obtain⟨hb1,hb2⟩ := H5 b
    refine⟨?_,le_trans (S6 _ _) (Nat.add_le_add ha2 hb2)⟩
    change aau _ (H2 (p3 a) (p3 b)) = ↑((w1 a).p + (w1 b).p) - ↑((w1 a).n + (w1 b).n)
    rw [D3,ha1,hb1];push_cast;ring
  | .sub a b=>by
    obtain⟨ha1,ha2⟩ := H5 a;obtain⟨hb1,hb2⟩ := H5 b
    refine⟨?_, ?_⟩
    · change aau _ (H2 (p3 a) (p9 (-1) (p3 b))) = ↑((w1 a).p + (w1 b).n) - ↑((w1 a).n + (w1 b).p)
      rw [D3,L4,ha1,hb1];push_cast;ring
    · change H0 (H2 (p3 a) (p9 (-1) (p3 b)))<=(w1 a).r + (w1 b).r
      have h1:=H6 (-1) (p3 b);have h2:=S6 (p3 a) (p9 (-1) (p3 b))
      simp only [Int.natAbs_neg,Int.natAbs_one,one_mul] at h1;omega
  | .neg a=>by
    obtain⟨ha1,ha2⟩ := H5 a
    refine⟨?_, ?_⟩
    · change aau _ (p9 (-1) (p3 a)) = ↑(w1 a).n - ↑(w1 a).p
      rw [L4,ha1];ring
    ·have h1:=H6 (-1) (p3 a);simp only [Int.natAbs_neg,Int.natAbs_one,one_mul] at h1;exact le_trans h1 ha2
  | .mul c a | .mulr a c=>by
    obtain⟨ha1,ha2⟩ := H5 a
    cases c with
    | ofNat m =>
      refine⟨?_, ?_⟩
      · change aau _ (p9 (Int.ofNat m) (p3 a)) = ↑(m * (w1 a).p) - ↑(m * (w1 a).n)
        rw [L4,ha1];simp only [Int.ofNat_eq_natCast];push_cast;ring
      · have h1:=H6 (Int.ofNat m) (p3 a)
        change H0 _<=m * (w1 a).r;simp only [Int.ofNat_eq_natCast,Int.natAbs_natCast] at h1
        exact le_trans h1 (Nat.mul_le_mul_left m ha2)
    | negSucc m =>
      refine⟨?_, ?_⟩
      · change aau _ (p9 (Int.negSucc m) (p3 a)) = ↑((m + 1) * (w1 a).n) - ↑((m + 1) * (w1 a).p)
        rw [L4,ha1,Int.negSucc_eq];push_cast;ring
      · have h1:=H6 (Int.negSucc m) (p3 a)
        change H0 _<=(m + 1) * (w1 a).r
        have hna:(Int.negSucc m).natAbs=m + 1:=rfl
        rw [hna] at h1;exact le_trans h1 (Nat.mul_le_mul_left (m + 1) ha2)
private def Tt (env:List Int) (p n r:Nat):Prop :=
 ∃ cs:List Int,aqn env cs<=0/\aau (P2:Int) cs=(p:Int)-n/\H0 cs<=r
private def aoa (env:List Int) (nc:OB):Prop :=
 if nc.neg then Tt env 0 nc.mag nc.rad else Tt env nc.mag 0 nc.rad
private def abL (env:List Int):Ck->Prop
 | .atom nc=>aoa env nc
 | .alt l r=>abL env l\/abL env r
 | .both l r=>abL env l/\abL env r
private def axA (env:List Int):FT Ck->Prop
 | .l ef=>abL env ef
 | .b _ l r=>axA env l/\axA env r
def bpq (env:List Int):FF->Prop
 | .r x=>FQ.bx2 env x
 | .o l r=>bpq env l\/bpq env r
 | .a l r=>bpq env l/\bpq env r
 | .skip=>True
def bWn (env:List Int):FT FF->Prop
 | .l f=>bpq env f
 | .b _ l r=>bWn env l/\bWn env r
private theorem J3 (env:List Int):Tt env 0 0 0 :=
 ⟨[],by simp [aqn,anx],by simp [aau],by simp [H0]⟩
private theorem V1 {env:List Int} {p n r:Nat} (h:Tt env p n r):aoa env (S7 p n r):=by
 obtain⟨cs,hd,he,hr⟩ := h;unfold S7 aoa
 cases hb:Nat.ble n p with
 | false =>
  dsimp only;rw [if_pos rfl]
  have : ¬ (n<=p):=fun hle=>by rw [Nat.ble_eq.mpr hle] at hb;cases hb
  exact⟨cs,hd,by rw [he,I5];omega,hr⟩
 | true =>
  dsimp only;rw [if_neg Bool.false_ne_true]
  have hle:n<=p:=Nat.ble_eq.mp hb
  exact⟨cs,hd,by rw [he,I5];omega,hr⟩
private theorem V0 {env:List Int} {p n r:Nat} {nc:OB}
    (w:Nat) (h1:Tt env p n r) (h2:aoa env nc) :
    (nc.neg=false->Tt env (Nat.add p (Nat.mul w nc.mag)) n (Nat.add r (Nat.mul w nc.rad))) /\
    (nc.neg=true->Tt env p (Nat.add n (Nat.mul w nc.mag)) (Nat.add r (Nat.mul w nc.rad))):=by
  obtain⟨c1,hd1,he1,hr1⟩ := h1
  have y2t : ∀ {p2 n2 r2:Nat},Tt env p2 n2 r2 ->
      Tt env (Nat.add p (Nat.mul w p2)) (Nat.add n (Nat.mul w n2)) (Nat.add r (Nat.mul w r2)):=by
    rintro p2 n2 r2 ⟨c2,hd2,he2,hr2⟩
    refine⟨H2 c1 (p9 w c2), ?_, ?_, ?_⟩
    ·rw [Q9,S4];have hw:(0:Int)<=w:=Int.natCast_nonneg w;nlinarith
    ·simp only [L7,F5];rw [D3,L4,he1,he2];push_cast;ring
    · have ha:=S6 c1 (p9 w c2);have hs:=H6 (w:Int) c2
      simp only [Int.natAbs_natCast] at hs;have hm:=Nat.mul_le_mul_left w hr2
      simp only [L7,F5];omega
  constructor
  ·intro hf;unfold aoa at h2;rw [hf,if_neg Bool.false_ne_true] at h2;exact y2t h2
  ·intro ht;unfold aoa at h2;rw [ht,if_pos rfl] at h2;exact y2t h2
private theorem V6 {env:List Int} {a b:FQ.E} (h:FQ.den env a<=FQ.den env b) :
    aoa env (S7 (Nat.add (w1 a).p (w1 b).n) (Nat.add (w1 a).n (w1 b).p)
      (Nat.add (w1 a).r (w1 b).r)):=by
  obtain⟨ha1,ha2⟩ := H5 a;obtain⟨hb1,hb2⟩ := H5 b
  apply V1
  refine⟨H2 (p3 a) (p9 (-1) (p3 b)), ?_, ?_, ?_⟩
  ·rw [Q9,S4,H8,H8];omega
  ·rw [D3,L4,ha1,hb1];simp only [L7];push_cast;ring
  · have s1:=H6 (-1) (p3 b);have s2:=S6 (p3 a) (p9 (-1) (p3 b))
    simp only [Int.natAbs_neg,Int.natAbs_one,one_mul] at s1;simp only [L7];omega
private theorem Z5 {env:List Int} {a b:FQ.E} (h:FQ.den env a < FQ.den env b) :
    aoa env (S7 (Nat.succ (Nat.add (w1 a).p (w1 b).n)) (Nat.add (w1 a).n (w1 b).p)
      (Nat.succ (Nat.add (w1 a).r (w1 b).r))):=by
  obtain⟨ha1,ha2⟩ := H5 a;obtain⟨hb1,hb2⟩ := H5 b
  apply V1
  refine⟨H2 (H2 (p3 a) [1]) (p9 (-1) (p3 b)), ?_, ?_, ?_⟩
  ·rw [Q9,Q9,S4,H8,H8];simp only [aqn,anx,add_zero];omega
  · rw [D3,D3,L4,ha1,hb1]
    simp only [aau,mul_zero,add_zero,L7,Nat.succ_eq_add_one];push_cast;ring
  · have s1:=H6 (-1) (p3 b);have s2:=S6 (p3 a) [1]
    have s3:=S6 (H2 (p3 a) [1]) (p9 (-1) (p3 b))
    simp only [Int.natAbs_neg,Int.natAbs_one,one_mul,H0] at s1 s2
    simp only [L7,Nat.succ_eq_add_one];omega
private theorem J1 {env:List Int} : ∀ {r:FQ.R},FQ.bx2 env r->abL env (Q3 r)
  | .le a b,h=>by
    change aoa env (@N3.casesOn (fun _=>OB) (w1 a) fun ap an ar =>
      @N3.casesOn (fun _=>OB) (w1 b) fun bp bn br=>S7 (Nat.add ap bn) (Nat.add an bp) (Nat.add ar br))
    have g:=V6 h
    cases h1:w1 a with | mk ap an ar=>cases h2:w1 b with | mk bp bn br =>
    rw [h1,h2] at g;exact g
  | .lt a b,h=>by
    change aoa env (@N3.casesOn (fun _=>OB) (w1 a) fun ap an ar =>
      @N3.casesOn (fun _=>OB) (w1 b) fun bp bn br=>S7 (Nat.succ (Nat.add ap bn)) (Nat.add an bp) (Nat.succ (Nat.add ar br)))
    have g:=Z5 h
    cases h1:w1 a with | mk ap an ar=>cases h2:w1 b with | mk bp bn br =>
    rw [h1,h2] at g;exact g
  | .ge a b,h=>by
    change aoa env (@N3.casesOn (fun _=>OB) (w1 a) fun ap an ar =>
      @N3.casesOn (fun _=>OB) (w1 b) fun bp bn br=>S7 (Nat.add bp an) (Nat.add bn ap) (Nat.add ar br))
    have g:=V6 (show FQ.den env b<=FQ.den env a from h)
    cases h1:w1 a with | mk ap an ar=>cases h2:w1 b with | mk bp bn br =>
    rw [h1,h2] at g;dsimp only at g ⊢;simpa [L7,Nat.add_comm] using g
  | .gt a b,h=>by
    change aoa env (@N3.casesOn (fun _=>OB) (w1 a) fun ap an ar =>
      @N3.casesOn (fun _=>OB) (w1 b) fun bp bn br=>S7 (Nat.succ (Nat.add bp an)) (Nat.add bn ap) (Nat.succ (Nat.add ar br)))
    have g:=Z5 (show FQ.den env b < FQ.den env a from h)
    cases h1:w1 a with | mk ap an ar=>cases h2:w1 b with | mk bp bn br =>
    rw [h1,h2] at g;dsimp only at g ⊢;simpa [L7,Nat.add_comm] using g
  | .eq a b,h=>by
    change aoa env (@N3.casesOn (fun _=>OB) (w1 a) fun ap an ar =>
      @N3.casesOn (fun _=>OB) (w1 b) fun bp bn br=>S7 (Nat.add ap bn) (Nat.add an bp) (Nat.add ar br)) /\
      aoa env (@N3.casesOn (fun _=>OB) (w1 a) fun ap an ar =>
      @N3.casesOn (fun _=>OB) (w1 b) fun bp bn br=>S7 (Nat.add bp an) (Nat.add bn ap) (Nat.add ar br))
    have g1:=V6 (le_of_eq h);have g2:=V6 (le_of_eq h.symm)
    cases h1:w1 a with | mk ap an ar=>cases h2:w1 b with | mk bp bn br =>
    rw [h1,h2] at g1 g2;dsimp only at g1 g2 ⊢
    exact⟨g1,by simpa [L7,Nat.add_comm] using g2⟩
private theorem D7 {env:List Int} : ∀ {f:FF},bpq env f->abL env (Z0 f)
 | .r _,h=>J1 h
 | .o _ _,h=>h.imp D7 D7
 | .a _ _,h=>⟨D7 h.1,D7 h.2⟩
 | .skip,_=>by unfold Z0 abL aoa;exact J3 env
private theorem C2 {env:List Int} : ∀ {t:FT FF},bWn env t->axA env (Z1 t)
 | .l _,h=>D7 h
 | .b _ _ _,h=>⟨C2 h.1,C2 h.2⟩
private theorem E4 {env:List Int} {n:Nat} {t:FT Ck} (h:axA env t) :
  axA env (T5 n t):=by
 have hz:abL env (.atom ⟨false,0,0⟩):=by unfold abL aoa;exact J3 env
 exact⟨h,⟨⟨⟨⟨hz,hz⟩,⟨hz,hz⟩⟩,⟨⟨hz,hz⟩,⟨hz,hz⟩⟩⟩,⟨⟨⟨hz,hz⟩,⟨hz,hz⟩⟩,⟨⟨hz,hz⟩,⟨hz,hz⟩⟩⟩⟩⟩
private theorem Q2 {env:List Int} : ∀ {t:FT Ck},axA env t -> ∀ i,abL env (K8 t i)
 | .l _,h,_=>h
 | .b m _ _,h,i=>by
  change abL env (@Bool.casesOn (fun _=>Ck) (Nat.blt i m) (K8 _ i) (K8 _ i))
  cases Nat.blt i m
  ·exact Q2 h.2 i
  ·exact Q2 h.1 i
private theorem J0 {env:List Int} : ∀ {t:FT Ck},axA env t -> ∀ i {v},
    abL env v->axA env (aNM t i v)
  | .l _,_,_,_,hv=>hv
  | .b m _ _,h,i,v,hv=>by
    change axA env (@Bool.casesOn (fun _=>FT Ck) (Nat.blt i m)
      (.b m _ (aNM _ i v)) (.b m (aNM _ i v) _))
    cases Nat.blt i m
    ·exact⟨h.1,J0 h.2 i hv⟩
    ·exact⟨J0 h.1 i hv,h.2⟩
private theorem E2 {env:List Int} : ∀ {ef:Ck},abL env ef ->
  abL env (T3 false ef)\/abL env (T3 true ef)
 | .atom _,h=>Or.inl h
 | .alt _ _,h=>h
 | .both _ _,h=>Or.inl h
private theorem F2 {env:List Int} {t:FT Ck} (h:axA env t) (i:Nat) :
  axA env (G7 false i t)\/axA env (G7 true i t) :=
 (E2 (Q2 h i)).imp (J0 h i) (J0 h i)
private theorem M9 {env:List Int} (s:Bool) : ∀ {ef:Ck},abL env ef->aoa env (S5 s ef)
  | .atom _,h=>h
  | .alt _ _,_=>by unfold S5 aoa;exact J3 env
  | .both l r,h=>by
    cases s<;>dsimp only [S5]
    · cases l with
      | atom _=>exact h.1
      | alt _ _=>unfold aoa;exact J3 env
      | both _ _=>unfold aoa;exact J3 env
    · cases r with
      | atom _=>exact h.2
      | alt _ _=>unfold aoa;exact J3 env
      | both _ _=>unfold aoa;exact J3 env
private theorem V5 {env:List Int} {p n r:Nat} (hg:Tt env p n r) (ho:G6 p n r=true):False:=by
 obtain⟨cs,hd,hev,hr⟩ := hg
 simp only [G6,Bool.and_eq_true,Nat.ble_eq,L7,M48] at ho
 cases cs with
 | nil=>simp only [aau] at hev;omega
 | cons c0 tail =>
  simp only [aqn] at hd;simp only [aau] at hev;simp only [H0] at hr
  have hB:(P2:Int)=281474976710656:=rfl
  have y0x:(0:Int) < (P2:Int):=by rw [hB];omega
  have P0:aau (P2:Int) tail=0:=by
   by_contra hne
   have y1s:1 <= |aau (P2:Int) tail| := Int.one_le_abs hne
   have y1t:(P2:Int) <= |(P2:Int) * aau (P2:Int) tail| := by
    rw [abs_mul,abs_of_pos y0x];exact le_mul_of_one_le_right (le_of_lt y0x) y1s
   have hc0 : |c0| = (c0.natAbs:Int):=Int.abs_eq_natAbs c0
   have y2n:(P2:Int) * aau (P2:Int) tail=(p:Int)-n-c0:=by omega
   rw [y2n] at y1t
   have y3a : |(p:Int)-n-c0| <= |(p:Int)-n| + |c0| := abs_sub ((p:Int)-n) c0
   have hpn : |(p:Int)-n| = (p:Int)-n:=abs_of_nonneg (by omega)
   rw [hpn,hc0] at y3a;omega
  have hdv:=C0 (P2:Int) y0x tail (by omega) P0 env 0
  rw [P0,mul_zero,add_zero] at hev;rw [hdv,add_zero] at hd;omega
private theorem U1 (cur:FT Ck) (gRule gTerm nRules fuel sid p neg r:Nat) (cont:Nat->Nat->Nat->Bool) :
    aNm cur gRule gTerm nRules (fuel + 1) sid p neg r cont =
    @Bool.casesOn (fun _=>Bool) (Nat.blt sid nRules)
      (let tv:=Nat.land (Nat.shiftRight gTerm (Nat.mul (Nat.sub sid nRules) 21)) 2097151
       let idx:=Nat.land tv 255
       let sd:=Nat.beq (Nat.land (Nat.shiftRight tv 8) 1) 1
       let v:=Nat.land (Nat.shiftRight tv 9) 63
       let T0:=Nat.land (Nat.shiftRight tv 15) 1
       let rmg:=Nat.shiftRight tv 16
       @OB.casesOn (fun _=>Bool) (S5 sd (K8 cur idx)) fun vn vm vr =>
         let a:=F6 p neg v T0 rmg vn vm
         @Bool.casesOn (fun _=>Bool) vn
           (fc3 (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)) cont)
           (fc3 p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr)) cont))
      (let pr:=Nat.land (Nat.shiftRight gRule (Nat.mul sid 24)) 16777215
       aNm cur gRule gTerm nRules fuel (Nat.land pr 4095) p neg r fun p1 n1 r1 =>
       aNm cur gRule gTerm nRules fuel (Nat.shiftRight pr 12) p1 n1 r1 cont):=rfl
private theorem E1 {env:List Int} {cur:FT Ck} (X2:axA env cur)
    (gRule gTerm nRules:Nat) (fuel:Nat) :
    ∀ (sid p neg r:Nat) (cont:Nat->Nat->Nat->Bool),Tt env p neg r ->
    (∀ (p' n' r':Nat),Tt env p' n' r'->cont p' n' r'=false) ->
    aNm cur gRule gTerm nRules fuel sid p neg r cont=false:=by
  induction fuel with
  | zero=>intro _ _ _ _ _ _ _;rfl
  | succ fuel ih =>
    intro sid p neg r cont hg hcont;rw [U1]
    cases Nat.blt sid nRules<;>dsimp only
    · set tv:=Nat.land (Nat.shiftRight gTerm (Nat.mul (Nat.sub sid nRules) 21)) 2097151
      have hnc:=M9 (Nat.beq (Nat.land (Nat.shiftRight tv 8) 1) 1) (Q2 X2 (Nat.land tv 255))
      cases hpr:S5 (Nat.beq (Nat.land (Nat.shiftRight tv 8) 1) 1) (K8 cur (Nat.land tv 255)) with
      | mk vn vm vr =>
        rw [hpr] at hnc;dsimp only
        have T9:=V0 (F6 p neg (Nat.land (Nat.shiftRight tv 9) 63) (Nat.land (Nat.shiftRight tv 15) 1) (Nat.shiftRight tv 16) vn vm) hg hnc
        cases vn<;>dsimp only<;>rw [T2]
        ·exact hcont _ _ _ (T9.1 rfl)
        ·exact hcont _ _ _ (T9.2 rfl)
    ·exact ih _ p neg r _ hg fun p1 n1 r1 hg1=>ih _ p1 n1 r1 cont hg1 hcont
private theorem F4 (cur:FT Ck) (gRule gTerm nRules:Nat) (fuel:Nat) :
    ∀ (sid p neg r:Nat) (cont:Nat->Nat->Nat->Bool),
    (∀ (p' n' r':Nat),cont p' n' r'=false)->aNm cur gRule gTerm nRules fuel sid p neg r cont=false:=by
  induction fuel with
  | zero=>intro _ _ _ _ _ _;rfl
  | succ fuel ih =>
    intro sid p neg r cont hc;rw [U1]
    cases Nat.blt sid nRules<;>dsimp only
    · cases S5 _ (K8 cur _) with
      | mk vn _ _=>dsimp only;cases vn<;>dsimp only<;>rw [T2]<;>exact hc _ _ _
    ·exact ih _ p neg r _ fun p1 n1 r1=>ih _ p1 n1 r1 cont hc
private theorem F0 (u:Nat) (k:Nat->Nat->Bool) (h : ∀ s u',k s u'=false):a9b u k=false:=by
 unfold a9b;cases Nat.beq (Nat.land u 1) 0<;>dsimp only
 ·cases Nat.beq (Nat.land u 2) 0<;>exact h _ _
 ·exact h _ _
private theorem V2 (u:Nat) (k:Nat->Nat->Bool) (h : ∀ w u',k w u'=false):bi6 u k=false:=by
 unfold bi6;cases Nat.beq (Nat.land u 1) 0<;>dsimp only
 ·cases Nat.beq (Nat.land u 2) 0<;>exact h _ _
 ·exact h _ _
private theorem E3 {env:List Int} {cur:FT Ck} (X2:axA env cur)
  (gRule gTerm nRules:Nat) (np:Nat) :
  ∀ (p neg r u:Nat) (cont:Nat->Bool),Tt env p neg r ->
  a5J cur gRule gTerm nRules np p neg r u cont=false:=by
 induction np with
 | zero =>
  intro p neg r u cont hg;change (G6 p neg r && cont u)=false
  cases ho:G6 p neg r
  ·rfl
  ·exact False.elim (V5 hg ho)
 | succ np ih =>
  intro p neg r u cont hg
  change a9b u (fun sid u'=>aNm cur gRule gTerm nRules 32 sid p neg r fun p' n' r'=>a5J cur gRule gTerm nRules np p' n' r' u' cont)=false
  apply F0;intro sid u'
  exact E1 X2 gRule gTerm nRules 32 sid p neg r _ hg fun p' n' r' hg'=>ih p' n' r' u' cont hg'
private theorem F7 (cur:FT Ck) (gRule gTerm nRules:Nat) (np:Nat) :
  ∀ (p neg r u:Nat) (cont:Nat->Bool),(∀ (u':Nat),cont u'=false) ->
  a5J cur gRule gTerm nRules np p neg r u cont=false:=by
 induction np with
 | zero=>intro p neg r u cont hc;change (G6 p neg r && cont u)=false;rw [hc];cases G6 p neg r<;>rfl
 | succ np ih =>
  intro p neg r u cont hc
  change a9b u (fun sid u'=>aNm cur gRule gTerm nRules 32 sid p neg r fun p' n' r'=>a5J cur gRule gTerm nRules np p' n' r' u' cont)=false
  apply F0;intro sid u'
  exact F4 cur gRule gTerm nRules 32 sid p neg r _ fun p' n' r'=>ih p' n' r' u' cont hc
private theorem F1 (cur:FT Ck) (gRule gTerm nRules np ns p neg r u:Nat)
    (cont:Nat->Bool) :
    aGc cur gRule gTerm nRules np (ns + 1) p neg r u cont =
    bi6 (Nat.shiftRight u 9) (fun w u' =>
      @OB.casesOn (fun _=>Bool) (S5 (Nat.beq (Nat.land (Nat.shiftRight u 8) 1) 1) (K8 cur (Nat.land u 255))) fun vn vm vr =>
        @Bool.casesOn (fun _=>Bool) vn
          (fc3 (Nat.add p (Nat.mul w vm)) neg (Nat.add r (Nat.mul w vr)) fun p' n' r' =>
            aGc cur gRule gTerm nRules np ns p' n' r' u' cont)
          (fc3 p (Nat.add neg (Nat.mul w vm)) (Nat.add r (Nat.mul w vr)) fun p' n' r' =>
            aGc cur gRule gTerm nRules np ns p' n' r' u' cont)):=rfl
private theorem N0 {env:List Int} {cur:FT Ck} (X2:axA env cur)
  (gRule gTerm nRules np:Nat) (ns:Nat) :
  ∀ (p neg r u:Nat) (cont:Nat->Bool),Tt env p neg r ->
  aGc cur gRule gTerm nRules np ns p neg r u cont=false:=by
 induction ns with
 | zero=>intro p neg r u cont hg;exact E3 X2 gRule gTerm nRules np p neg r u cont hg
 | succ ns ih =>
  intro p neg r u cont hg
  rw [F1]
  apply V2;intro w u'
  have hnc:=M9 (Nat.beq (Nat.land (Nat.shiftRight u 8) 1) 1) (Q2 X2 (Nat.land u 255))
  cases hpr:S5 (Nat.beq (Nat.land (Nat.shiftRight u 8) 1) 1) (K8 cur (Nat.land u 255)) with
  | mk vn vm vr =>
   rw [hpr] at hnc;dsimp only
   have T9:=V0 w hg hnc
   cases vn<;>dsimp only<;>rw [T2]
   ·exact ih _ _ _ _ _ (T9.1 rfl)
   ·exact ih _ _ _ _ _ (T9.2 rfl)
private theorem N2 (cur:FT Ck) (gRule gTerm nRules np:Nat) (ns:Nat) :
  ∀ (p neg r u:Nat) (cont:Nat->Bool),(∀ (u':Nat),cont u'=false) ->
  aGc cur gRule gTerm nRules np ns p neg r u cont=false:=by
 induction ns with
 | zero=>intro p neg r u cont hc;exact F7 cur gRule gTerm nRules np p neg r u cont hc
 | succ ns ih =>
  intro p neg r u cont hc;rw [F1]
  apply V2;intro w u'
  cases S5 _ (K8 cur _) with
  | mk vn _ _=>dsimp only;cases vn<;>dsimp only<;>rw [T2]<;>exact ih _ _ _ _ _ hc
private theorem N9 (gRule gTerm nRules:Nat) (zLD:FT Nat) (depth:Nat)
    (cur:FT Ck) (u:Nat) (cont:Nat->Bool) :
    aAW gRule gTerm nRules zLD (depth + 1) cur u cont =
    (let tag:=Nat.land u 3
     let u1:=Nat.shiftRight u 2
     @Bool.casesOn (fun _=>Bool) (Nat.beq tag 0)
       (@Bool.casesOn (fun _=>Bool) (Nat.beq tag 1)
         (@Bool.casesOn (fun _=>Bool) (Nat.beq tag 2)
           (let v:=Nat.land u1 63
            let sl:=Nat.land (Nat.shiftRight u1 6) 255
            let k:=y0v (Nat.land (Nat.shiftRight u1 14) 4095)
            aAW gRule gTerm nRules zLD depth (aNM cur sl (Q3 (.lt (.v v) (.k k)))) (Nat.shiftRight u1 26)
              (fun uR=>aAW gRule gTerm nRules zLD depth (aNM cur sl (Q3 (.le (.k k) (.v v)))) uR cont))
           (M8 cur gRule gTerm nRules u1 cont))
         (aAW gRule gTerm nRules zLD depth cur (K8 zLD (Nat.land u1 4095)) (fun _=>cont (Nat.shiftRight u1 12))))
       (let idx:=Nat.land u1 255
        aAW gRule gTerm nRules zLD depth (G7 false idx cur) (Nat.shiftRight u1 8)
          (fun uR=>aAW gRule gTerm nRules zLD depth (G7 true idx cur) uR cont))):=rfl
private theorem Q7 (gRule gTerm nRules:Nat) (zLD:FT Nat) (depth:Nat) :
    ∀ (cur:FT Ck) (u:Nat) (cont:Nat->Bool),(∀ (u':Nat),cont u'=false) ->
    aAW gRule gTerm nRules zLD depth cur u cont=false:=by
  induction depth with
  | zero=>intro _ _ _ _;rfl
  | succ depth ih =>
    intro cur u cont hc;rw [N9];dsimp only
    cases Nat.beq (Nat.land u 3) 0<;>dsimp only
    · cases Nat.beq (Nat.land u 3) 1<;>dsimp only
      · cases Nat.beq (Nat.land u 3) 2<;>dsimp only
        ·exact ih _ _ _ fun _=>ih _ _ _ hc
        ·unfold M8;exact N2 cur gRule gTerm nRules _ _ 0 0 0 _ cont hc
      ·exact ih cur _ _ fun _=>hc _
    ·exact ih _ _ _ fun _=>ih _ _ _ hc
private theorem I4 {env:List Int} (gRule gTerm nRules:Nat) (zLD:FT Nat) (depth:Nat) :
    ∀ (cur:FT Ck) (u:Nat) (cont:Nat->Bool),axA env cur ->
    aAW gRule gTerm nRules zLD depth cur u cont=false:=by
  induction depth with
  | zero=>intro _ _ _ _;rfl
  | succ depth ih =>
    intro cur u cont X2;rw [N9];dsimp only
    cases Nat.beq (Nat.land u 3) 0<;>dsimp only
    · cases Nat.beq (Nat.land u 3) 1<;>dsimp only
      · cases Nat.beq (Nat.land u 3) 2<;>dsimp only
        · set u1:=Nat.shiftRight u 2
          set v:=Nat.land u1 63
          set k:=y0v (Nat.land (Nat.shiftRight u1 14) 4095)
          cases lt_or_ge (FQ.get env v) k with
          | inl hlt=>exact ih _ _ _ (J0 X2 _ (J1 (r := .lt (.v v) (.k k)) hlt))
          | inr hge =>
            exact Q7 gRule gTerm nRules zLD depth _ _ _ (fun _ =>
              ih _ _ _ (J0 X2 _ (J1 (r := .le (.k k) (.v v)) hge)))
        ·unfold M8;exact N0 X2 gRule gTerm nRules _ _ 0 0 0 _ cont (J3 env)
      ·exact ih cur _ _ X2
    · cases F2 X2 (Nat.land (Nat.shiftRight u 2) 255) with
      | inl hL=>exact ih _ _ _ hL
      | inr hR=>exact Q7 gRule gTerm nRules zLD depth _ _ _ fun _=>ih _ _ _ hR
private theorem L9 {env:List Int} (gRule gTerm nRules:Nat) (zLD:FT Nat) :
    ∀ (tr:aNK) (cur:FT Ck),axA env cur->a5n gRule gTerm nRules zLD tr cur=false
  | .d i l r,cur,X2=>by
    change (a5n gRule gTerm nRules zLD l (G7 false i cur) &&
      a5n gRule gTerm nRules zLD r (G7 true i cur))=false
    cases F2 X2 i with
    | inl hL=>rw [L9 gRule gTerm nRules zLD l _ hL];rfl
    | inr hR=>rw [L9 gRule gTerm nRules zLD r _ hR];cases a5n gRule gTerm nRules zLD l _<;>rfl
  | .k v sl c l r,cur,X2=>by
    change (a5n gRule gTerm nRules zLD l (aNM cur sl (Q3 (.lt (.v v) (.k c)))) &&
      a5n gRule gTerm nRules zLD r (aNM cur sl (Q3 (.le (.k c) (.v v)))))=false
    cases lt_or_ge (FQ.get env v) c with
    | inl hlt=>rw [L9 gRule gTerm nRules zLD l _ (J0 X2 sl (J1 (r := .lt (.v v) (.k c)) hlt))];rfl
    | inr hge =>
      rw [L9 gRule gTerm nRules zLD r _ (J0 X2 sl (J1 (r := .le (.k c) (.v v)) hge))]
      cases a5n gRule gTerm nRules zLD l _<;>rfl
  | .c u,cur,X2=>I4 gRule gTerm nRules zLD 256 cur u (fun _=>true) X2
theorem erq (gRule gTerm nRules:Nat) (zLD:FT Nat)
  (env:List Int) (n:Nat) (t:FT FF) (tr:aNK)
  (h:bWn env t)
  (ok:a5n gRule gTerm nRules zLD tr (T5 n (Z1 t))=true):False:=by
 have hf:=L9 gRule gTerm nRules zLD tr (T5 n (Z1 t)) (E4 (C2 h))
 rw [hf] at ok;exact Bool.false_ne_true ok
private theorem X9 {env:List Int} : ∀ (lo:Nat) (rs:List FQ.R),
  FQ.All env rs->axA env (K5 lo rs)
 | _,[],_=>by unfold K5 axA abL aoa;exact J3 env
 | _,[_],h=>J1 h.1
 | lo,_ ::_ ::_,h=>⟨J1 h.1,X9 (Nat.add lo 1) _ h.2⟩
theorem eqJ (gRule gTerm nRules:Nat) (env:List Int) (rs:List FQ.R) (u:Nat)
  (ok:M8 (K5 0 rs) gRule gTerm nRules u (fun _=>true)=true) :
  FQ.ApplyRows env rs :=
 FQ.cQB env rs fun hall=>by
  have X2:=X9 0 rs hall
  have hf:=N0 X2 gRule gTerm nRules
   (Nat.land (Nat.shiftRight u 4) 63) (Nat.land u 15) 0 0 0 (Nat.shiftRight u 10) (fun _=>true) (J3 env)
  change aGc (K5 0 rs) gRule gTerm nRules
   (Nat.land (Nat.shiftRight u 4) 63) (Nat.land u 15) 0 0 0 (Nat.shiftRight u 10) (fun _=>true)=true at ok
  rw [hf] at ok;exact Bool.false_ne_true ok
end
end
end a1K
private abbrev P1 {α :Type} := @a1K.FT.l α
private abbrev y9 {α :Type} := @a1K.FT.b α
private abbrev D4 {α :Type} := @a1K.b2 α
private abbrev w0 {α :Type} := @a1K.b3 α
private abbrev G0 {α :Type} := @a1K.b4 α
private abbrev _FH {α :Type} := @a1K.b8 α
private abbrev Z7 {α :Type} := @a1K.b16 α
private abbrev z4:=a1K.FF.r
private abbrev D9:=a1K.FF.o
private abbrev P3:=a1K.FF.a
private abbrev _FS:=a1K.FF.skip
private abbrev E6:=a1K.aNK.d
private abbrev _FK:=a1K.aNK.k
private abbrev H7:=a1K.aNK.c
private noncomputable def y1z:Nat:=0x2638c44e2931db55c1a52b805f3350f639e26048129227355e2aa3092210001b01d256956a34e1d044b2112882d820356c25d56b1f02ec1f93861a628138221d2db28125a1b72012731f920e2154585651af56300026d2b84b11f71e71fa1e91e81e11e21eb52c1ce20e3b852b25e1952152362c01902d126d21228408f23b4612313301b928c20e23b1f43561bb05d2113d827b4b11962261e01ea29521d2e12082c255b18c21823847d27f3532c22182262020402512891ed2943881e23121f235f2ae1f52ce21f28e1fc1eb39922120828421821922d2182152111e32762212c227620e2c23172ba36522847e20e00228926d31423831728120e2d120121b1df1a11de5311dd55c1dc1cc1d645c1c518f1c10901c02681bf3211b62071b427c1b101f1a018f19f01f1040fa0971d91ba18f0601ec0440900430421a30fd1a22810fe4c20953821c820109121718d1cb1b746e46d0003e43e14661b546356856725938b1c45130fb2c61cb26d1c926d56e26d5624445614430952c31d83181d755d1e255a38723700025b2602f101655933c2ee29c2be3144b12073422a134024223422633c1fb41727e28f0f625923d2591b924325d1e31da21123521109322622d22620e21833521f2c820729e22428c2102f621e22528d0fc1fa4003a23272640fe32c0613001b22791e21e72781e755522d1f325719e3fb1033fb1e92ff49520d1e620d0fd2891b32ca2851fc5522562642771ba23c01523c23c25427a23b1fd20a23e1f52b81ec24739a2042852a62092ae20927b1e81c21e12ae1f41ed1f41fb3ef22f2023e02da44f1ef1f12701ca29821426e1ff1e02881e01f11e02e22012832452781f32fc1f331f25123e1ee1051f81be22a23322a25722a1c32220302220622084982081cc2210131ff20c25123e2002182e825027601436518c3b82f108f18c2c22171c60f918e1923182c12111b72f618d21244a3861d31d45561d156d1cf1d51bd3141ae2ec1ad2251aa24319d09019b27f1022881012851a501f1a32930fa22702f27302425a1c81bc05920e0591c91b72c13511ac3890fb34c09334c55f4431f42c32c33161e02271ed4c604131200331223631023d2a119c2b819a22022d2202f92e522f27e0fc24320e3092332320912182d51ea1fb21f1e521f20a3325572243332103bf20f3be20e25527c1ab28c1f83622202b12b128b32139e21f30023836122621d2e01e418f22d31620d1e92ca28a2885542612a727622f23b24723b3fe2fc05e2851f51e11a21f420625f3f01f02ae20223d20209025e26025e1e91e63971e605a26e32620105a2452bb2510251ed0131ed2b31e53021e523a1e52d828126f28121723800e2082092962261fa0022732151f42c81912c118e1c622821a27f0022d11c72832851971fa1ca1c90f819304023d5662c14495604440201ff2313101ed26b2d721b0912e82c121a22f2591e51e319926825d21f1eb21f25333319827a02321224427920a1e710022d09628926055339c27822f29928e35626028527621521725f1ee2724301ef2031e039820126f2515641f92601f93971e51a91f71f122a1e522a21b29602018b2a71e31f54062173562033563df4661e022a2ae2001b83142122012ee1cd1c82f62823461931ff23e26b1e73af25a3ae2591ea3222242333621a82120ff21218c2122732122b61f42021fb2a62231a72012f31f90f72282f734820242c23827301f18b2892011f105c2810f81e224324d2321e621f2a721f2a621d05b3fb2ff20d0072891e02761fd2012a71f90201f83ca3532ec19431f4c62810221a42f41f344244e2921ee33409420627c1fc2ae2512d51e32170f72501f92732832f227f2501e323829223828821d2d52333b601420720720621720e23b35a1f71ec0921f425021f5581e82172c80022922880211ed1e22202010092510132d123d1f30131f825320d1e01f92380401e021f0022880072d11fd22d00247d23818b2812381e01e30f6284
private noncomputable def y1A:Nat:=0x4a8283480413e030ce0586902020a06084051090a8410584242c890000ca07068870244381a21a0910d10283c42424188030cc030a181c32824110080c50c862008310381a219085020488643080940200095060628282301619e0c09506861c182320608c0708f03860c0c31a0c181080cf0206901c25410183020920106f80c23c16100050c18304a824202061050208e020414102480811e050920386f81023c0c108040c20406040833c021a40a0860392001430c3e20c030d0100610743243c1061f090100448782083a1b61b09b0d84384420c06102160c00b06282d00c301b81a2400384e0682301818e010c807a0180c3043a110160810e861c2c00004002020ec0bd4180c3ac2c15817086080a002d628061561610907871064288320060d0e20c0510603882e14417281080710742883a182130a90b87406021c1814e13143020600542062a1060a0c10686b86c1140012e1b2050886086032832184110cc86800823f101e1b81909c0c8a003c3a83215419143008618143782c1c01509e0b04303c90018194130a00a87185828c2c006070010386f06c2783610c1428107083018280321c61a0a30d08100c3982214c11102038410403783413c1a1400706641c280301c6190a30c873048298241840b0d00d04806890022118000940c06d8643602c130160d80a84c05431c1418a180d00e8480743103c1a01f0900f84a06436c3418a1e0850f003828010141281b0000204484022c36101080c6008a00283143810a1c0c186060870204381870c0800d04183c314261a61b08c0404986c34c381261c0d30f84987c274321ca1a0a50d0720442902228010205080688742443a12e190d60d040434332081b2160990b06100c3100a1920b1430284482c1180c18106092060000183020e1aa0814e0386281c33c141810508e0406a82831a0829c080c38504181821004181000d2058604105381408a080030404005081424286120c10b0400543141240a130ca0584182c50c26084060c600066430a040e40a02084057e20403282040a0bfc40884400c21800187040808206200021006000000d10f0488783583618c0d0860600180036426132130c3808404043140bf881914307962014218241b81c09c0e0420203803240a0d4030106282090405f881208c0386f064278321030d28108868060240301b0140980a06c04c2602618419083080428743503608a040810a06584422c221961b0c18406d068202221341a0460184601432c24116120840686587022c381821b0810d86d07026838082070c40e84044822018388130c00c040c2c34c3a1261d0cc8406986424c321841c0830f06284871010106110c30d06886c314341221b08c02061054a04281060d0c20906104c2101c1860914301861030332121aa0b0cc0186782c2380a12a0b0808286f82c33c0e19c0408f0410280c33c10181030cf0486702020813a820600301040c3c1180419808a010187485c2a0301ce130ca00067008a040a1281a2050604184c370361381b0ca0b0650080000a1100d00a0180080c380305021508707041838340361201b0d00c8480643403c1201e0d00e04c044104081100708407840c0432c20116100840602302030c1e186180818806301021c081861e04503842074368361341b0810d044018202181020f2810606487421c1e108110c20504280825c341841b08007041850206101881708006040c1c31a0a11c090ce018a70242481610c0d0cc82861c08202041941800703021008114041980108003066804f04001c2180a10c04401020c0e194110040286102430c0c10a030d40c04042c30c365020f0840f046018240381b011080080a18282102018a0d0c90806086830e102860e0820a06587432c3c1161e0000380201c3101a1860e0840b0018282200a100110818484102c208341ae190c109001814218161840f087068400042102e1100b0c4020670142100a11e030c1048418240280411009143010418043081c1940f0840a06181032814136190850c8a182426c3418c16083028038102242210a0a0c20d02281831c0018a0f08003842070318041030e084048600642043000e070c20c06e8642243a480000c10a860c002021c10a1a0d70d0620543642a132150840a862840310022120d0c90b84083050c0c18406092050678182000818c080ca030628441140a194070c60a84103021810006030830d8400340100810612080090400202140a18c0e0cb0984485422c3a1000f0c40b0618583080e008030820c86286c21436192130c20b0618402142019c090c301865030318241020b0c3008628083280610c09080058610003142e110020cc8006a06430820182080870384083830028112140830b06204430c18188180820c04186825834106150c30384081801c0419a000c70806a06830c0440a070c60886603c3100c186110c9088618203301a10e060c10a0408402242e10c01083010640208141219c0a0cc0586501431402194080810686081431820199060c80586401c3102818c070c70886485422c261060c0800486203821418186170c4080648603103410a150890982100c20c08188120c38006503430c32190020960d84081c2082a1840508304062854208381000a0820d84204820824104110820b8408283281218a000820286501020402108130810904081431c2a1880f0c2008448643100e190040c30e06383420808104020c6030638502080218c140860186004c310361121a0cc04861034304221921c0890e06381830c28112120c80284283c30c24000030890c0640282180a18c0a082070430183242818c090c30506187420c3a1081b0810204206831816110010800184282020200184170cc0206400c3000410408143040430282103218c130c50a0428502081a18600088050428183000a10a160840c06384c20c38188190c90904084c31c12186130c80606384831c2e40a080c70b064864324361980c0c0018618542142e10c020c1020600183200210a130c000801818300181820e0c90d0400002141218a160c10180380c1040610a000c70106203032022108000c10804281c2080e1880a0c70286083c31c1c104130c009061008310261900608200040844310121820708508862020208061860b0c602843010210021820c0890d8428383002218e080c10504103c214301900008101060034214021800a0c10306080831016100020c10004283431c081800708505840824300161040a0c0020600242041010203045018600383201218e0c0c00406380c3001e18e0b0c0080418002040010a120c70386082c3040218000
private noncomputable def y2v:a1K.FT Nat:=(y9 128 (y9 64 (y9 32 (y9 16 (Z7 0 0x260d00f1e8cacb24cc9eb494c83f816710cc21210bc1e4944c1a49e3d1959665f8fd665db9a92590765b5938e051830020da7b43c493d64fba48e41fc0b38866109085e0f1ca6847a327accbb7349f7490c83b3a3cd8bc360ec2450c008389ed0f124f59596805907f02ce219842421783c729a11e8c9eb2b2d00720edcd3a3cd8bc360ec3848c008329e4c1f1253d997e4c9924e595a02e41f8fc605143197e65d917e4c9924e8098d966b781840c0083a9e2d8381e00436261013de53d9b1e52fd0405c83f214c0c206260c7a329eccbb27cc9f7400c7f33a4c9c7404c83b028c18010753c813254ca7b27cca771fcc9ef214ca33058918008702c813403c953297e810a64c981838c4f794be805907f40853264c0c1c66847a32b2d00720ec50323bce8f362f0d83b0f1230020ca78404f794bf4099348fc83f214c0c1c632ec993140cfff48ec6cb35bc0c1c60041f4f16c1e0f204c9ef254ca5f264ccb71fcc8530308182a8749c813254ca7b27cca771fcc9ef214ca3306c918008702c0086c4c2b0689d23748cc827450318813e24acb254c93327ad22f817638cc29f3337081050050d4b80b0cbb90264f795964a9941649993d702ce219842421783c82850 0x10be4159a499d02f210cda3147c07206 0x42f99a66be5210cc17147c071c6 0x191c81b40ff49266cda3147c071c6 0x217cd9722dd03f411ce8b1f3ceb3147c07246 0x20bcda7504bf966640f94fe2810206 0x20bcdab504bf966640f94fe2810206 0x857228c7d33a7c53f287cc1726ac03206 0x217c8571face9f4a1c9e3259c99b26ac03246 0x9df369cb232ccdb51f1c0a186 0x209665ba825fcb331f1c14186 0x82f36ac83b2e7c6c728ec0b186 0x1073277c7d20ecb9f28ec0f186 0xf0718b8b245dfd22bc503dd319810628e9251c80748ace871f2c8af140f74c66041ca0b5fd489cbf31f5c9d7203ca0f21dc0724600211933a0dc539aca2f263c97f02c618018503caaf1e0ce7f0343180084c9c7833a49171e4ca2f22bc503dd319810628008485c008444c8a328bce91e7c91722bc503dd31981062800 0x14467f99622ec1010605a4a929cc9e72afc807050518008609c442442d8f3e55d9af75680630c2202d25494e6088430010c1388848d832cacabb35eead00c61844 0x273d25bf448bb04441816d2a4acf21ef5104c418008609c3c24749904fc0d32018a30780b695256781e10c004304e1e12304c85be069900c5183c) (Z7 16 0x41225cb7b397c1810605c482f6d441331c1a1060021b271a1513a7d01f23dca17af4071861a017120bdb50682180086c9c6854525f331c8f7285ebd01c61868 0x243cc33874c2b04c41817517fcd6f219c8a3064418008689c48524a3f27ec8bf284eb900c6184805d45ff048118008689c48524c2f246c8bf284eb900c61848 0x14468479622ec1110605e49bf312cacf223f51050518008609c400c595904fc0a400c5184005e49bf312cacf040318008609c400c6e790b7c0a400c51840 0x238cb0b212c8a324fc79f2bfc593340324643dc8930202181447dc8a3054218140374afb01c1181c06141c2beccdf191c150c607014 0x52a46cc45bd290185186502c1182cd00a0230580748f2e058230000ce80045d8f1680140c60002c 0x2918cab0c5a52bcaa028c3049a1210ae40382e10c1201da1188000d880045d9a7e80170c600024 0x2d149fc78f1f7cb371f2c8cbea71b8334f8cc1439568964682d8f1e6159286675f022f07d7e191c143956896466138f1e93d9287b627078a0618a05004b4478f1f7cb37308c7cb1e6fe166e0c340c3940019cf688fbe59b98463e59197d4e370669f1982872800 0xf36431976e4978fe6050a30fde1a9006c01101451800 0x288d08f4b0c83722ec121460c40d911e437a400c518400c59590de28a400c518400c40d8f3e51fa400c518400c6e7947e28a400c51840 0x3d3ee526dcd33b4f006186294c84718ecd337b53cb4f1cb57018818a530541185400112b9f480b2f4de00c28c000fdf3e90163fbbc01851800 0xdd238c937317ca8b1edc1921cd0f3228fc2e0324607018507093701c1181c 0x708f073c94b644dbc299c061860a01890a078302811828 0x1ca3cbd2a3e5cc298ce330186180006640008b400 0x748f2f4a8faf30a6338cc0618600019d0008bb02c11800 0x3b4797a447cb178c8730145180006c40008b400 0xe11fbc0a0460a01890a07ef494a7302c31828)) (y9 48 (Z7 32 0x72846200033200117669fa005031800 0x6f5f94f4cb3301db102051800 0x604807190cc53354c80b24acae7216cb57014918807190c9bb202cd1f216c943227cd23014918008504c04 0x3c186a52db004405146 0x162aecb7b1f1c97735ec19186 0x3d12aecb7b1f1c9771f4c19186 0x162aecb7b1f1c9771f4c19186 0x7892bf7479700c4180910021a0f 0x7bdd1e5c9db00c4180910021a0f 0xf701e5c7e700c4180950021a0f 0xa46899b31ec82301c5181190021d0f 0x2e414a1f1f1c87f00c51811d0021c0f 0x12e9217c079700c4180990021a0f 0x4bbc10100c3180990021a0f 0x2022a3d3c53a8c16d3f0954360314a 0x5f71e4ead00c319e5776ad00c31824) (Z7 48 0x5e71e4e9900c318613216e9900c3182c 0xe0a8884d97331ebd01c51838 0x141c4dae4030c6bc645246eb900c41840 0x181ccf31f5f79040e20c30399664bdb62481c41800 0xad484f480186334a2a3a400c31820 0xa929cc0f086 0x26fcc4b2b3c0f0c6 0xe071edc517356c0d10618dc853212c8a324fc80b21cc5900c8181c 0x9296369e198ce0588324a31d9a6640f8faef0a6701871828 0x9747ef172c8032f6f6501851800 0x9747ef172ca57200f6501851800 0x79b218cbb720dc7f30285187efa44803178c87301451800 0x2c8cd4f228c7af296d1f3221d1ef2d9f5166e0324647ac7af31cc090c60000b27 0xa92b3c10086 0x28ac81b30ec130c6 0x26fc7e33eec100c6))) (y9 96 (y9 80 (Z7 64 0x306c8db37ec0e0c6 0x26fc9af397c0f0c6 0x2c9c80b358c120c6 0x306c7e3251c0e0c6 0xd640e046 0xd650e046 0x4123dc997246ce97285c1c186 0x21d22fc9272e6d283284c1b186 0x82f6d419086 0x17fc14046 0x27cc79f4e8c130c6 0x27cc7d3397c0e0c6 0x20bca6321bc150c6 0x20bc82721cc140c6 0x238d1522cc8376b485b15ac031c6 0x151edc79f2bfc1933403186) (Z7 80 0xa6963768d1ba7406146 0x83bdf5e1dd4a3f250c7ab451c02206 0x4b58ba46cc4a406146 0x192658a50c3201fa9aa4b09d4360314a 0x220a764d78fde3c79bff3889d847aab08e1018a 0x547b31e7ccd229fb20cc1f4a2660b14a 0x646262944fc80798a330954360314a 0x193f7d1eec7ef1ead14b201e771a4b095436021ca 0x175114a4f73c21384e6c4e0f10a 0x3a4dd8f7648dc8d0403186 0x1e19ecb2bab403106 0x1e1b485ba6403106 0xa468cc7af407106 0x2e41491bae403106 0x4ba3690b69003106 0x107b71e9c8b3290c85b15ac031c6)) (y9 112 (Z7 96 0xe86e326ec943227c82b348c051c6 0x6371f8c84b228c93f2bfc87316403206 0x4f240191365e9bc299c06186 0x79b167c80b237c89f1fdc06186 0x3c1cfa44d97a6f006146 0x18cc7b71eecc5b255ca3f250c7ab451c02246 0x1e0c5cb296cbdbd9406146 0x1e0c5cb295ca5bd9406146 0x1e0c5bf296cbdb4d406146 0x1fbc5bf200cbdb4d406146 0x1e0c5bf295ca5b4d406146 0x1fbc5bf295c8034d406146 0x1e0e91296c5e321cc05146 0x523195618b4d2321cc05186 0x2a577494324ac03106 0xfca7a6039007bc8208146) (Z7 112 0x6ed4af4070c6 0xa3632390366899b208c07186 0x148897332ccc71aac07146 0xb878b414a1f21fc03146 0xb890f2e5c91b19dc03146 0xe89ff1443590c6b004186 0xe89ff218d60a21ac04186 0xa40d8a8f0803106 0x18337c2213c03106 0x9847a7216c943242c03146 0x4c23d390b70803106 0x5db68913282c06106 0x5db68aa7227c06106 0x897231c12086 0x897231d12086 0x18c90563eda2471a460fe83e0c10a)))) (y9 160 (y9 144 (Z7 128 0x795ddcb670e6e060c6 0x588fb2decd871f1cca735ec181c6 0x184c85bcb670e6e040c6 0xf448fb2dece9b1f1ce971f4c181c6 0x6ed4c74070c6 0x507134db721fc03106 0x5c71fdc86f41fcdcb33ee70e6e05186 0x1a5151cd0b22ae70e6e07106 0x588fb2decd871f1cca71f4c181c6 0x29acbf3253cb737040f146 0x91f290c94f2dccc9211c0f186 0x22ec09046 0x1e5c09046 0x9cf1e0c0c086 0x9cf1e0d0c086 0x90f1ebc11086) (Z7 144 0x90f1ebd11086 0xd640b046 0xd650b046 0x19409046 0xcff1edc517356c0d106 0x79b494b1b319c0b106 0x12d669d961fcc0a106 0xf364b5961fcc0a106 0x12d68b5961fcc0a106 0x1e6c96b253cd571fcc0a146 0x218cd3b2edc8371fcc0a146 0x2c9c7bb3eec110c6 0x8631e0c0c086 0x8631e0d0c086 0x112b2c1c03086 0xa53449c0c086)) (w0 160 0x7b71e0c0b086 0x7b71e0d0b086 0x857201c14086)))
private abbrev J5:=a1K.erq y1z y1A 480 y2v
private abbrev H3:=a1K.eqJ y1z y1A 480
private abbrev p8:=(z4 G4)
private abbrev p5:=(z4 _rc)
private abbrev j0:=(z4 _rg)
private abbrev j6:=(z4 S2)
private abbrev H1:=(z4 _rk)
private abbrev L8:=(z4 _rr)
private abbrev L1:=(z4 _rA)
private abbrev L2:=(z4 _rf)
private abbrev L3:=(z4 P8)
private abbrev J2:=(z4 _rz)
private abbrev j9:=(z4 _rn)
private abbrev H4:=(z4 _ro)
private abbrev j7:=(z4 _rh)
private abbrev J6:=(z4 _rW)
private abbrev S8:=(z4 _ru)
private abbrev S9:=(z4 _rP)
private abbrev K1:=(z4 _rb)
private abbrev D5:=(D9 (z4 _rl) (z4 _rq))
private abbrev X4:=(D9 (z4 _rs) (D9 (z4 _rD) (P3 (z4 iX) (z4 _rU))))
private abbrev G2:=(D9 (z4 _rp) (P3 (z4 _rB) (z4 _rE)))
private abbrev G3:=(D9 (z4 _rx) _FS)
private abbrev X5:=(z4 y2z)
private abbrev G9:=(z4 _ry)
private abbrev Q0:=(z4 _rG)
private abbrev Q4:=(z4 _rM)
private abbrev Q5:=(z4 _rQ)
private abbrev C5:=(D9 (z4 _rj) (z4 _rd))
private abbrev Q1:=(D9 (z4 _rm) (z4 _ri))
private abbrev N5:=(z4 _rO)
private abbrev X6:=(z4 _rV)
private abbrev Q6:=(z4 _rF)
private abbrev K2:=(D9 (z4 _rp) (D9 (z4 _rl) (z4 _r6)))
private abbrev K3:=(D9 (z4 _rp) (z4 _rB))
private abbrev X7:=(z4 _rI)
private abbrev C6:=(z4 _rL)
private abbrev E7:=(z4 y2G)
private abbrev M4:=(z4 y2x)
private abbrev N6:=(D9 (z4 y2Q) (z4 y1J))
private abbrev M5:=(z4 _rZ)
private abbrev N7:=(D9 (z4 _rp) (P3 (z4 y1G) (z4 y1K)))
private abbrev N8:=(D9 (z4 y2O) (D9 (z4 _rB) (D9 (z4 _rE) (D9 (z4 y1P) (z4 y0N)))))
private abbrev U6:=(D9 (z4 _rx) (D9 (z4 y2I) (D9 (z4 y2V) (D9 (P3 _FS (z4 _rD)) (P3 _FS (z4 y2P))))))
private abbrev U7:=(z4 y2A)
private abbrev T6:=(D9 (z4 y1J) (z4 y2J))
private abbrev y0g:=(D9 (z4 _rx) (P3 (z4 y2w) (z4 (_l (_m 8 y1V) (_s (_a (_s L5 L0) L6) (_k 4))))))
private abbrev y0h:=(D9 (z4 _rx) (D9 (z4 y2X) (z4 y2U)))
private abbrev y0i:=(D9 (z4 y2K) (z4 y23))
private abbrev y0j:=(D9 (z4 _rx) (P3 (z4 y2L) (z4 (_l (_m 16 y10) (_s (_a (_s L5 L0) L6) (_k 8))))))
private abbrev y0k:=(D9 (z4 _rx) (P3 (z4 y2Y) (z4 (_l (_m 128 y17) (_s (_a (_s L5 L0) L6) (_k 64))))))
private abbrev y0l:=(z4 (_l (_a (_s L5 L0) L6) (_m 64 y14)))
private abbrev y0m:=(D9 (z4 y0N) (D9 (z4 y1f) (D9 (z4 y1c) (D9 (z4 y1b) (D9 (z4 _rC) (D9 (z4 y0c) (z4 y1H)))))))
private abbrev y1w:=(z4 (_l (_s S3 X1) (_m 32 y18)))
private abbrev y1x:=(z4 (_l (_m 32 y18) (_s S3 X1)))
private abbrev y1y:=(z4 (_l (_a (_s L5 L0) L6) (_m 32 y12)))
private abbrev y00:=(D9 (z4 _rx) (P3 (z4 y22) (z4 (_l (_m 64 y19) (_s (_a (_s L5 L0) L6) (_k 32))))))
private abbrev y0f:=(D9 (z4 y0N) (D9 (z4 y1f) (D9 (z4 y1c) (D9 (z4 y1b) (D9 (z4 _rC) (D9 (z4 y0c) (z4 y28)))))))
private abbrev y1B:=(y9 5 (y9 2 (D4 0 (z4 _rj) K1) (w0 2 (z4 _r9) (z4 _rm) p8)) (y9 8 (w0 5 p5 L1 L2) (w0 8 j9 j6 S8)))
private abbrev Z8:=(D4 6 L8 J2)
private abbrev Z9:=(D4 9 H4 X5)
private abbrev P4:=(D4 0 E7 N5)
private abbrev y0a:=(w0 0 X4 C5 K1)
private abbrev y01:=(y9 2 (D4 0 N6 p8) (w0 2 j0 p5 H1))
private abbrev y1C:=(y9 12 (G0 8 p8 X6 L1 L2) (y9 14 (D4 12 j0 j6) (w0 14 y1w y1x j9)))
private abbrev y1D:=(y9 3 (w0 0 (z4 _rX) (z4 y04) L1) (w0 3 L2 (z4 y2R) (z4 y2T)))
private abbrev y1E:=(y9 18 (y9 15 (w0 12 Q5 J2 p8) (w0 15 Q4 p5 y1y)) (y9 21 (w0 18 (z4 y2M) L8 y00) (G0 21 L3 j0 j6 S9)))
private abbrev y1F:=(D4 4 X7 (D9 (z4 _rp) (P3 (z4 y1G) _FS)))
private abbrev y0R:=(_FH 8 M4 G9 Q4 j0 p5 Q0 L8 Q5)
private abbrev y0S:=(w0 14 (z4 (_l (_m 64 y1q) (_s S3 X1))) j6 j9)
private abbrev Z3:=(D4 8 p8 j0)
private abbrev y0T:=(y9 3 (w0 0 T6 j6 p5) (G0 3 j7 H1 C6 L8))
private abbrev y0n:=(w0 11 X6 p8 j0)
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
private theorem w8 {a b :ℤ} (h:a=b):b<=a/\a<=b:=⟨h.ge,h.le⟩
private theorem aqa {a b :ℤ} (h:a=b):a<=b/\b<=a:=⟨h.le,h.ge⟩
private theorem w4 {x :ℤ} (h:x % 2=0):x<=2 * (x/2)/\2 * (x/2)<=x:=by omega
private theorem j1 {k i :ℤ} (h:-i<=k):0<=k + i:=by omega
private theorem w6 {v i b k w :ℤ} (so:4 * v-3 * i + b<=2 * k-w) (bn:0<=b) :
 4 * v-3 * i<=2 * k-w:=by omega
private theorem p4 {i v e :ℤ} (ii:0<=i) (iv:i + v<=1) (vn:0<=v) (en:0<=e)
 (ve:v=1->e=1):v<=e:=by omega
private theorem G1 {k r w d :ℤ} (zl:-(k-r + w)<=d\/k-r + w<=d) :
 r-k-w<=d\/k-r + w<=d:=by omega
private theorem J9 {i v r w k :ℤ} (ii:0<=i) (iv:i + v<=1) (vn:0<=v)
 (z3:v=1->2<=r/\w<=0/\(w < 0->1-w<=k)):v<=0\/2<=r/\w<=0:=by omega
private theorem D1 {i v r w k :ℤ} (ii:0<=i) (iv:i + v<=1) (vn:0<=v)
 (z3:v=1->2<=r/\w<=0/\(w < 0->1-w<=k)):v<=0\/0<=w\/1-w<=k:=by omega
private theorem K0 {i v r :ℤ} (ii:0<=i) (iv:i + v<=1) (vn:0<=v)
 (vr:v=1->2<=r):v<=0\/2<=r:=by omega
private theorem X3 {i v a :ℤ} (ii:0<=i) (iv:i + v<=1) (vn:0<=v)
 (va:v=1->a=1):v<=0\/a<=1/\1<=a:=by omega
private theorem y0B {a c :ℤ} (h:2 * c∣a):a<=2 * c * (a/(2 * c))/\2 * c * (a/(2 * c))<=a:=by
 have:=Int.mul_ediv_cancel' h;omega
private theorem J4 {t h :ℤ} (s:t <=-h\/h<=t\/t=0) :
  t <=-h\/h<=t\/t<=0/\0<=t:=by
 rcases s with h1 | h2 | h3
 ·exact Or.inl h1
 ·exact Or.inr (Or.inl h2)
 ·exact Or.inr (Or.inr ⟨h3.le,h3.ge⟩)
private theorem F8 {i v :ℤ} (ii:0<=i) (iv:i + v<=1) (vn:0<=v) :
 i=0/\v=0\/i=0/\v=1\/i=1/\v=0:=by omega
private theorem F9 {e :ℤ} (en:0<=e) (eu:e<=1):e=0\/e=1:=by omega
private theorem G8 {i v e :ℤ} (ii:0<=i) (iv:i + v<=1) (vn:0<=v) (en:0<=e) (eu:e<=1)
 (nd:i=1\/v=1->e=0):i + v<=0\/e<=0:=by omega
private theorem N4 {r w k :ℤ} (sh:r=1->w=1->k<=1) :
 r<=0\/2<=r\/w<=0\/2<=w\/k<=1:=by omega
private theorem H9 {k w :ℤ} (z:w < 0 -> -w<=k):0<=w \/ -w<=k:=by omega
private theorem p7 {d t h c :ℤ} (p:d < 0->2 * h∣t-h) (hc:h=c) :
  0<=d\/t-c<=2 * c * ((t-c)/(2 * c))/\2 * c * ((t-c)/(2 * c))<=t-c:=by
 rw [hc] at p;by_cases hd:d < 0
 ·exact Or.inr (y0B (p hd))
 ·exact Or.inl (Int.not_lt.mp hd)
private theorem M3 {d t h :ℤ} (m:d < 0->t <=-3 * h\/3 * h<=t\/t=h\/t=-h) :
    0<=d\/t <=-3 * h\/3 * h<=t\/t<=h/\h<=t\/t <=-h/\-h<=t:=by
  by_cases hd:d < 0
  · rcases m hd with h1 | h2 | h3 | h4
    ·exact Or.inr (Or.inl h1)
    ·exact Or.inr (Or.inr (Or.inl h2))
    ·exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h3.le,h3.ge⟩)))
    ·exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h4.le,h4.ge⟩)))
  ·exact Or.inl (Int.not_lt.mp hd)
private theorem Q8 {j l:ℕ} {i b v k r e w g a z u n D:ℤ}
 (ft:Frame j l i b v k r e w g a z u n D) (lj:l+3<=j) :
 let h:ℤ:=2^l
 let d:=h*D
 let t:=k-r+w
 0<h/\-h<=d/\8*h∣g/\h∣d/\h∣t /\
 (t<=-h\/h<=t\/t=0)/\(d<0->(t<=-3*h\/3*h<=t\/t=h\/t= -h)/\2*h∣t-h):=by
 let h:ℤ:=2^l
 have hp:0<h:=by unfold h;positivity
 have hd:8*h∣(2:ℤ)^j:=by
   change (2:ℤ)^3*2^l∣_
   rw [mul_comm,<-pow_add];exact pow_dvd_pow _ lj
 have zz:h∣z:=(show h∣8*h from dvd_mul_left _ _).trans (hd.trans ft.zd)
 obtain⟨v₀,hz⟩:=zz
 have hc:h*(u-v₀)=k-r+w:=by rw[mul_sub,<-hz];have ho:=ft.ord;change h*u=_ at ho;omega
 have lo:-h<=h*D:=by
  have h₁:D>=-1:=by have:=ft.lo;omega
  simpa only[mul_neg_one] using mul_le_mul_of_nonneg_left h₁ hp.le
 refine⟨hp,lo,hd.trans ft.gd,dvd_mul_right _ _,⟨u-v₀,hc.symm⟩,?_,?_⟩
 ·rw [<-hc]
  rcases lt_trichotomy (u-v₀) 0 with h0|h0|h0
  ·left;simpa only[mul_neg_one] using mul_le_mul_of_nonneg_left (show u-v₀<=-1 by omega) hp.le
  ·right;right;rw[h0,mul_zero]
  ·right;left;simpa only[mul_one] using mul_le_mul_of_nonneg_left (show 1<=u-v₀ by omega) hp.le
 ·intro neg
  have nd:D<0:=lt_of_not_ge (fun dn=>not_lt.mpr (mul_nonneg hp.le dn) neg)
  have y3b:u%2=1:=by have:=ft.lo;omega
  obtain⟨b₀,hb⟩:=hd.trans ft.zd
  have ev:v₀=8*b₀:=by apply mul_left_cancel₀ hp.ne';rw [<-hz,hb,mul_assoc,mul_left_comm]
  rw [<-hc]
  constructor
  ·rcases(show u-v₀<=-3\/3<=u-v₀ \/ u-v₀=1\/u-v₀= -1 by omega) with h0|h0|h0|h0
   ·left;simpa only[mul_comm h (-3)] using mul_le_mul_of_nonneg_left h0 hp.le
   ·right;left;simpa only[mul_comm h 3] using mul_le_mul_of_nonneg_left h0 hp.le
   ·right;right;left;rw[h0,mul_one]
   ·right;right;right;rw[h0,mul_neg_one]
  ·have he:2∣u-v₀-1:=by omega
   rw[mul_comm 2]
   simpa only[mul_sub,mul_one] using mul_dvd_mul_left h he
def egs:Kc:=⟨3,10,0,2,-10,14,0,10,0⟩
theorem l1G {j l:ℕ} (lj:l+3<=j) (hl:l=6):egs.afT 1 j l:=by
 refine⟨by decide,by decide,by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain⟨hp,lo,gg,dd,tt,stp,ng⟩:=Q8 ft lj
 have pd:64∣(2:ℤ)^l:=show (2:ℤ)^6∣2^l from pow_dvd_pow _ (by omega)
 have gd:512∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g->8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(2:ℤ)^l=64:=by rw[hl];decide
 have cs:=ft.cases
 have an:=ft.an
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd gg pd
 simp only [Kc.value,egs,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false,if_false]
  omega
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,HZ,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·omega
 ·omega
 ·omega
def cK9:Kc:=⟨13,13,15,-2,-13,28,-50,13,0⟩
theorem hAV {j l:ℕ} (lj:l+3<=j) (hl:l=2\/l=3):cK9.afT 0 j l:=by
 refine⟨by decide,by decide,by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain⟨hp,lo,gg,dd,tt,stp,ng⟩:=Q8 ft lj
 have pd:4∣(2:ℤ)^l:=show (2:ℤ)^2∣2^l from pow_dvd_pow _ (by omega)
 have gd:32∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g->8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(2:ℤ)^l=4\/(2:ℤ)^l=8:=by rcases hl with rfl|rfl<;>decide
 have cs:=ft.cases
 have an:=ft.an
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd gg pd
 simp only [Kc.value,cK9,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false,if_false]
  omega
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,HZ,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·omega
 ·have C3:i=0/\v=0\/i=0/\v=1\/i=1/\v=0:=F8 ii iv vn
  have C4:e=0\/e=1:=F9 en eu
  rcases C3 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>rcases C4 with rfl|rfl<;>first | omega | grind -ring (liaSteps:=2400)
 ·omega
def cLE:Kc:=⟨14,14,-15,-3,-13,17,-56,14,0⟩
theorem hAW {j l:ℕ} (lj:l+3<=j) (hl:l=2\/l=3):cLE.afT 0 j l:=by
 refine⟨by decide,by decide,by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain⟨hp,lo,gg,dd,tt,stp,ng⟩:=Q8 ft lj
 have pd:4∣(2:ℤ)^l:=show (2:ℤ)^2∣2^l from pow_dvd_pow _ (by omega)
 have gd:32∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g->8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(2:ℤ)^l=4\/(2:ℤ)^l=8:=by rcases hl with rfl|rfl<;>decide
 have cs:=ft.cases
 have an:=ft.an
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd gg pd
 simp only [Kc.value,cLE,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false,if_false]
  have C3:i=0/\v=0\/i=0/\v=1\/i=1/\v=0:=F8 ii iv vn
  have C4:e=0\/e=1:=F9 en eu
  rcases C3 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>rcases C4 with rfl|rfl<;>first | omega | (have hw:w<=0\/1<=w:=(by omega);rcases hw with hw|hw<;>by_cases ht:r<=3<;>omega)
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,HZ,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·omega
 ·have C3:i=0/\v=0\/i=0/\v=1\/i=1/\v=0:=F8 ii iv vn
  have C4:e=0\/e=1:=F9 en eu
  rcases C3 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>rcases C4 with rfl|rfl<;>first | omega | grind -ring (liaSteps:=2400)
 ·have C3:i=0/\v=0\/i=0/\v=1\/i=1/\v=0:=F8 ii iv vn
  have C4:e=0\/e=1:=F9 en eu
  have hgg:g=32\/g=64\/g>=96:=(by clear*-gd ge;omega)
  have pp:(2:ℤ)^l=8->8∣k-r+w:=by intro h8;rw[<-h8];exact tt
  clear*-C3 C4 hgg an so wm wv wp va ve bn bi er td lo lh upp floor pos pp
  rcases C3 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>rcases C4 with rfl|rfl<;>rcases hgg with gg|gg|gg
  ·by_cases h3:r<=20
   ·omega
   ·omega
  ·rcases lh with hl4|hl8
   ·omega
   ·specialize pp hl8
    by_cases h4:r<=42
    ·omega
    ·omega
  ·omega
  ·by_cases h3:r<=21
   ·omega
   ·by_cases h4:k-r+w<=36
    ·omega
    ·omega
  ·rcases lh with hl4|hl8
   ·omega
   ·specialize pp hl8
    by_cases h4:r<=41
    ·omega
    ·by_cases h5:k-r+w<=80
     ·omega
     ·omega
  ·omega
  ·omega
  ·omega
  ·omega
  ·by_cases h3:k-r+w<=40
   ·by_cases h4:r<=23
    ·omega
    ·by_cases h5:k-r+w<=36
     ·by_cases h6:r<=25
      ·omega
      ·omega
     ·omega
   ·omega
  ·rcases lh with hl4|hl8
   ·omega
   ·specialize pp hl8
    by_cases h4:r<=43
    ·omega
    ·by_cases h5:k-r+w<=80
     ·by_cases h6:r<=45
      ·omega
      ·by_cases h7:k-r+w<=72
       ·omega
       ·omega
     ·omega
  ·omega
  ·by_cases h3:r<=20
   ·omega
   ·omega
  ·rcases lh with hl4|hl8
   ·omega
   ·specialize pp hl8
    by_cases h4:r<=42
    ·omega
    ·omega
  ·omega
  ·by_cases h3:k-r+w<=40
   ·by_cases h4:r<=21
    ·omega
    ·by_cases h5:k-r+w<=36
     ·by_cases h6:r<=23
      ·omega
      ·omega
     ·omega
   ·omega
  ·rcases lh with hl4|hl8
   ·omega
   ·specialize pp hl8
    by_cases h4:r<=41
    ·omega
    ·by_cases h5:k-r+w<=80
     ·by_cases h6:r<=43
      ·omega
      ·by_cases h7:k-r+w<=72
       ·omega
       ·omega
     ·omega
  ·omega
def egt:Kc:=⟨5,5,-6,-1,-5,14,-2,5,0⟩
theorem l1H {j l:ℕ} (lj:l+3<=j) (hl:l=2):egt.afT 1 j l:=by
 refine⟨by decide,by decide,by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain⟨hp,lo,gg,dd,tt,stp,ng⟩:=Q8 ft lj
 have pd:4∣(2:ℤ)^l:=show (2:ℤ)^2∣2^l from pow_dvd_pow _ (by omega)
 have gd:32∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g->8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have z7 (hn:(2:ℤ)^l*D<0):=(ng hn).2
 have lh:(2:ℤ)^l=4:=by rw[hl];decide
 have cs:=ft.cases
 have an:=ft.an
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd gg pd
 simp only [Kc.value,egt,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false,if_false]
  omega
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,HZ,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·omega
 ·have C3:i=0/\v=0\/i=0/\v=1\/i=1/\v=0:=F8 ii iv vn
  have C4:e=0\/e=1:=F9 en eu
  rcases C3 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>rcases C4 with rfl|rfl<;>first | omega | grind -ring (liaSteps:=2400)
 ·have C3:i=0/\v=0\/i=0/\v=1\/i=1/\v=0:=F8 ii iv vn
  have C4:e=0\/e=1:=F9 en eu
  have hgg:g=32\/g=64\/g>=96:=(by clear*-gd ge;omega)
  have pp:(2:ℤ)^l*D<0->8∣k-r+w-4:=by intro hn;specialize z7 hn;rw[lh] at z7;exact z7
  clear*-C3 C4 hgg an so wm wv wp va ve bn bi er td lo lh upp floor pos pp
  rcases C3 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>rcases C4 with rfl|rfl<;>rcases hgg with gg|gg|gg
  ·by_cases hn:(2:ℤ)^l*D<0
   ·specialize pp hn
    by_cases h4:r<=20
    ·omega
    ·by_cases h5:k-r+w<=36
     ·omega
     ·by_cases h6:r<=22
      ·by_cases h7:a<=1
       ·omega
       ·omega
      ·omega
   ·omega
  ·by_cases hn:(2:ℤ)^l*D<0
   ·specialize pp hn
    omega
   ·omega
  ·omega
  ·by_cases hn:(2:ℤ)^l*D<0
   ·specialize pp hn
    by_cases h4:r<=21
    ·omega
    ·by_cases h5:k-r+w<=36
     ·by_cases h6:r<=23
      ·omega
      ·by_cases h7:k-r+w<=28
       ·omega
       ·omega
     ·omega
   ·omega
  ·by_cases hn:(2:ℤ)^l*D<0
   ·specialize pp hn
    by_cases h4:r<=41
    ·omega
    ·by_cases h5:k-r+w<=84
     ·by_cases h6:r<=43
      ·omega
      ·omega
     ·omega
   ·omega
  ·omega
  ·omega
  ·omega
  ·omega
  ·by_cases hn:(2:ℤ)^l*D<0
   ·specialize pp hn
    omega
   ·omega
  ·by_cases hn:(2:ℤ)^l*D<0
   ·specialize pp hn
    omega
   ·omega
  ·omega
  ·by_cases hn:(2:ℤ)^l*D<0
   ·specialize pp hn
    by_cases h4:r<=20
    ·omega
    ·omega
   ·omega
  ·by_cases hn:(2:ℤ)^l*D<0
   ·specialize pp hn
    omega
   ·omega
  ·omega
  ·by_cases hn:(2:ℤ)^l*D<0
   ·specialize pp hn
    by_cases h4:k-r+w<=36
    ·by_cases h5:r<=23
     ·omega
     ·omega
    ·omega
   ·omega
  ·by_cases hn:(2:ℤ)^l*D<0
   ·specialize pp hn
    omega
   ·omega
  ·omega
def egu:Kc:=⟨3,13,0,3,-13,58,0,13,0⟩
theorem l1I {j l:ℕ} (lj:l+3<=j) (hl:l=4):egu.afT 2 j l:=by
 refine⟨by decide,by decide,by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain⟨hp,lo,gg,dd,tt,stp,ng⟩:=Q8 ft lj
 have pd:16∣(2:ℤ)^l:=show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)
 have gd:128∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g->8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(2:ℤ)^l=16:=by rw[hl];decide
 have cs:=ft.cases
 have an:=ft.an
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng tt dd gg pd
 simp only [Kc.value,egu,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false,if_false]
  omega
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,HZ,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·omega
 ·omega
 ·omega
def egv:Kc:=⟨3,13,0,3,-13,13,-14,13,5⟩
theorem l1J {j l:ℕ} (lj:l+3<=j) (hl:l=6):egv.afT 4 j l:=by
 refine⟨by decide,by decide,by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain⟨hp,lo,gg,dd,tt,stp,ng⟩:=Q8 ft lj
 have pd:64∣(2:ℤ)^l:=show (2:ℤ)^6∣2^l from pow_dvd_pow _ (by omega)
 have gd:512∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g->8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(2:ℤ)^l=64:=by rw[hl];decide
 have cs:=ft.cases
 have an:=ft.an
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng tt dd gg pd
 simp only [Kc.value,egv,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false,if_false]
  have C3:i=0/\v=0\/i=0/\v=1\/i=1/\v=0:=F8 ii iv vn
  have C4:e=0\/e=1:=F9 en eu
  rcases C3 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>rcases C4 with rfl|rfl<;>first | omega | grind -ring (liaSteps:=2400)
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,HZ,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·omega
 ·omega
 ·omega
def egw:Kc:=⟨7,7,-7,-1,-7,8,-28,7,0⟩
theorem l1K {j l:ℕ} (lj:l+3<=j) (hl:4<=l):egw.afT 0 j l:=by
 refine⟨by decide,by decide,by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain⟨hp,lo,gg,dd,tt,stp,ng⟩:=Q8 ft lj
 have pd:16∣(2:ℤ)^l:=show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)
 have gd:128∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g->8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(16:ℤ)<=2^l:=show (2:ℤ)^4<=2^l from pow_le_pow_right₀ (by decide) hl
 have cs:=ft.cases
 have an:=ft.an
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng tt dd gg pd
 simp only [Kc.value,egw,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false,if_false]
  have C3:i=0/\v=0\/i=0/\v=1\/i=1/\v=0:=F8 ii iv vn
  have C4:e=0\/e=1:=F9 en eu
  rcases C3 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>rcases C4 with rfl|rfl<;>first | omega | (have hw:w<=0\/1<=w:=(by omega);rcases hw with hw|hw<;>by_cases ht:r<=3<;>omega)
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,HZ,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·omega
 ·omega
 ·omega
def egx:Kc:=⟨7,7,-6,-1,-7,8,-28,7,0⟩
theorem l1L {j l:ℕ} (lj:l+3<=j) (hl:4<=l):egx.afT 0 j l:=by
 refine⟨by decide,by decide,by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain⟨hp,lo,gg,dd,tt,stp,ng⟩:=Q8 ft lj
 have pd:16∣(2:ℤ)^l:=show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)
 have gd:128∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g->8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(16:ℤ)<=2^l:=show (2:ℤ)^4<=2^l from pow_le_pow_right₀ (by decide) hl
 have cs:=ft.cases
 have an:=ft.an
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng tt dd gg pd
 simp only [Kc.value,egx,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false,if_false]
  have C3:i=0/\v=0\/i=0/\v=1\/i=1/\v=0:=F8 ii iv vn
  have C4:e=0\/e=1:=F9 en eu
  rcases C3 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>rcases C4 with rfl|rfl<;>first | omega | (have hw:w<=0\/1<=w:=(by omega);rcases hw with hw|hw<;>by_cases ht:r<=3<;>omega)
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,HZ,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·omega
 ·omega
 ·omega
set_option maxHeartbeats 12000000
def dFx:Kc:=⟨3399,3403,-2230,-680,-3397,8746,-9999,3398,0⟩
theorem iUH {j l:ℕ} (lj:l+3<=j) (hl:l=2):dFx.afT 0 j l:=by
 refine⟨by decide,by decide,by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 let _E:List Int:=[r,w,e,k,i,v,g,2^l * D,2^l,(r-e)/2,0,0,a,0,0,0,0,g/32,0,0,0,0,(k-r + w-4)/8,(k-r + w)/4,0,(g-(2^l * D))/4]
 obtain⟨hp,lo,gg,dd,tt,stp,ng⟩ := Q8 ft lj
 have pd:4∣(2:ℤ)^l:=show (2:ℤ)^2∣2^l from pow_dvd_pow _ (by omega)
 have C1:2∣(2:ℤ)^l:=dvd_trans (by decide:(2:ℤ)∣4) pd
 have gd:32∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g->8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(2:ℤ)^l=4:=by rw[hl];decide
 have z7 (hn:(2:ℤ)^l*D<0):=(ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩ := ft.st
 clear ft ng dd pd
 simp only [Kc.value,dFx,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false,if_false]
  have G:0<=i:=ii
  have s:0<=v:=vn
  have S:i+v<=1:=iv
  have x:0<=e:=en
  have V:e<=1:=eu
  have Q:0<=r:=rn
  have W:0<=k+i:=j1 ki
  have H:4*v-3*i<=2*k-w:=w6 so bn
  have m:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have N:4<=((2:ℤ)^l)/\((2:ℤ)^l)<=4:=w8 lh
  have P:r-e<=2*((r-e)/2)/\2*((r-e)/2)<=r-e:=w4 er
  have A:k-r+w <=-((2:ℤ)^l)\/((2:ℤ)^l)<=k-r+w\/k-r+w<=0/\0<=k-r+w:=J4 stp
  have C:g<=0/\0<=g:=aqa g0
  have c:w<=r+i:=wi
  have K:0<=w \/ -w<=k:=H9 zero
  have L:v<=0\/2<=r/\w<=0:=J9 ii iv vn z3
  have T:v<=0\/0<=w\/1-w<=k:=D1 ii iv vn z3
  have B:i+v<=0\/e<=0:=G8 ii iv vn en eu nd
  have F:r-k-w<=((2:ℤ)^l*D)\/k-r+w<=((2:ℤ)^l*D):=G1 zl
  have M:0<=((2:ℤ)^l*D)\/k-r+w-4<=2*4*((k-r+w-4)/8)/\2*4*((k-r+w-4)/8)<=k-r+w-4:=p7 z7 lh
  by_contra! hn
  have E:1+(3399)*k+(3403)*r+(-2230)*e+(-680)*w+(-3397)*g+(8746)*i+(-9999)*v+(3398)*((2:ℤ)^l*D)<=0:=by clear*-hn g0;omega
  obtain F|F:=F
  ·obtain B|B:=B
   ·obtain K|K:=K
    ·exact J5 _E 11 y1B (H7 0xf1) ⟨⟨⟨B,C.1⟩,⟨E,⟨F,G⟩⟩⟩,⟨⟨H,⟨P.1,P.2⟩⟩,⟨Q,⟨V,c⟩⟩⟩⟩ (by decide +kernel)
    ·exact J5 _E 11 y1B (H7 0xf1) ⟨⟨⟨B,C.1⟩,⟨E,⟨F,G⟩⟩⟩,⟨⟨H,⟨P.1,P.2⟩⟩,⟨Q,⟨V,c⟩⟩⟩⟩ (by decide +kernel)
   ·exact J5 _E 13 (y9 6 (y9 3 (w0 0 X4 (z4 _rd) K1) (w0 3 (z4 _r9) (z4 _rm) p8)) (y9 9 (w0 6 p5 G2 G3) (G0 9 C6 j9 j0 S8))) (H7 0x207e3396c7dfcc018a308222c803247fb8cc0d3e89d8104281c103f19cb63ef8f6f200318610445900663d8f6f200318607000103db90063ef923fdc66069f44ec0829400081f8ce5b1f7cc7722af5166e04186104459046401914ffdc6606fec5e0414a07020) ⟨⟨⟨A,⟨B,C.1⟩⟩,⟨E,⟨F,G⟩⟩⟩,⟨⟨H,⟨L,(Or.imp id (fun _=>trivial)) M⟩⟩,⟨⟨N.1,Q⟩,⟨S,c⟩⟩⟩⟩ (by decide +kernel)
  ·exact J5 _E 23 (y9 11 (y9 5 (y9 2 (D4 0 (D9 (z4 _rs) (D9 (z4 _rD) (P3 _FS (z4 _rU)))) C5) (w0 2 K1 (z4 _r9) (z4 _ri))) (y9 8 (w0 5 p8 p5 D5) (w0 8 G2 G3 C6))) (y9 17 (y9 14 (w0 11 (z4 _r8) L1 L2) (w0 14 j9 j0 K2)) (y9 20 (w0 17 j6 H4 S8) (w0 20 H1 L3 S9)))) (H7 0x2066fcc4e580620c2066f26ee41396018a300034f9aa64e594165f798fe405914ffd8bc21fdc660620a2c9ca0726ec9d0404180185c9c41cce4dd97d6508e700c6180085c5c2137644796de50aa31efe70e3b030e3080209bb2f9cb6b1c6fd73b03cfa2760414a10000103d7922e4e5914ffd8bc0ffdc660614a090412f63dd96d6455df9076079f44ec082941003a63f96d64bb8fce555e884dc1b5b537038c502ca0003a6a9941663f96d63e79557a213706d6d4dc0e394593937653193a038830020b938000e922e3dde82453ff62f03ff7198185282409b40005c9c04084298f7798aa31efe70e3b030c30826ecb9246e400628c0004d84e63272c9c728018c304d84d57271ca0f7f3871d8186180085c4c0010429922e3dd954e3dfce1c76061860901d214cc7725dc7e7d040318605940007485331dcd53282c973270cc83d4acec3040c4dfec2531b32551900e0a8c30020c1391c7b094be50aa3201eea63b031a0318a002170b0001d214cc77245c7cfd040318609026d00017270101c) ⟨⟨⟨⟨(Or.imp id (Or.imp id (fun p=>⟨(fun _=>trivial) p.1,p.2⟩))) A,B⟩,⟨C.1,⟨E,F⟩⟩⟩,⟨⟨G,⟨H,K⟩⟩,⟨L,⟨(Or.imp id (fun _=>trivial)) M,N.1⟩⟩⟩⟩,⟨⟨⟨N.2,⟨P.1,P.2⟩⟩,⟨Q,⟨S,T⟩⟩⟩,⟨⟨V,⟨W,c⟩⟩,⟨m,⟨s,x⟩⟩⟩⟩⟩ (by decide +kernel)
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,HZ,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have B:0<=i:=ii
  have C:e<=1:=eu
  have M:0<=k+i:=j1 ki
  have E:4*v-3*i<=2*k-w:=w6 so bn
  have F:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have G:4<=((2:ℤ)^l)/\((2:ℤ)^l)<=4:=w8 lh
  have H:8*((2:ℤ)^l)<=g:=upp
  have K:v<=e:=p4 ii iv vn en ve
  have N:g<=r:=gr
  have A:2*g<=w+r\/2*g-i<=r:=HZ
  by_contra! hn
  have L:1+(3399)*k+(3403)*r+(-2230)*e+(-680)*w+(-3397)*g+(8746)*i+(-9999)*v+(3398)*((2:ℤ)^l*D)<=0:=by clear*-hn;omega
  exact J5 _E 11 (y9 5 (y9 2 (D4 0 T6 p8) (w0 2 j6 p5 H1)) (y9 8 (y9 6 (P1 C6) Z8) (y9 9 (P1 (z4 _r9)) Z9))) (H7 0xc0e3c19116d881020c3039116401ef2082041800) ⟨⟨⟨A,B⟩,⟨C,⟨E,F⟩⟩⟩,⟨⟨G.1,⟨H,K⟩⟩,⟨L,⟨M,N⟩⟩⟩⟩ (by decide +kernel)
 ·have N:0<=i:=ii
  have q:0<=v:=vn
  have V:i+v<=1:=iv
  have O:e<=1:=eu
  have s:0<=r:=rn
  have B:4*v-3*i<=2*k-w:=w6 so bn
  have E:4<=((2:ℤ)^l)/\((2:ℤ)^l)<=4:=w8 lh
  have C:r-e<=2*((r-e)/2)/\2*((r-e)/2)<=r-e:=w4 er
  have F:8*((2:ℤ)^l)<=g:=upp
  have W:v<=e:=p4 ii iv vn en ve
  have A:k<=r-w/\r-w<=k:=aqa kn
  have P:g-((2:ℤ)^l*D)<=r+i:=lg
  have L:v<=0\/2<=r:=K0 ii iv vn vr
  have T:g-((2:ℤ)^l*D)<=4*((g-(2:ℤ)^l*D)/4)/\4*((g-(2:ℤ)^l*D)/4)<=g-((2:ℤ)^l*D):=by clear*-ds gd ii iv vn eu en;omega
  by_contra! hn
  have G:1+(3399)*k+(3403)*r+(-2230)*e+(-680)*w+(-3397)*g+(8746)*i+(-9999)*v+(3398)*((2:ℤ)^l*D)<=0:=by clear*-hn;omega
  exact J5 _E 18 (y9 9 (y9 4 (y9 2 P4 (D4 2 p5 L1)) (y9 6 (D4 4 L2 C6) (w0 6 L8 (z4 _r9) K3))) (y9 13 (G0 9 p8 j6 X6 (z4 y1d)) (y9 15 (D4 13 (z4 y1k) j0) (w0 15 J2 L3 j9)))) (H7 0x1187af1f4caa31e8c82b1e1c503ff7198087289cf55482b23acb1283c7a301c71822500a150f2abcc971f4c97f29acd670346180204c9e310ae4159ac7a299263d98f0e281ffb8cc044140082ace557a4063e992fe5359ace068c30020993939e42b90566b1e8abaa3fe5078f66039230010b33844a00c2a1f1955252cc97357dbd140ffdc660218a8c42b9f9fa292966498f663c38a07fee33011050010ab3c61ebc8571e8ca67252c787140ffdc66021ca002120b00214172abc7af47ec0a0c600213270021213273c97b1f4c9d7326cb1283c7a301c81a312f6aa992e6afb7a281ffb8cc043144e792f642b923e7e58f9e4eb901e649941e3d980e58c0042ace4e792f6aa93a64bf93ae3cb941e3d180e48c004244e645f32647b82098830010a078010a8999167e3f32e082620c000281f1897b215c8271e8c8731e1c503ff7198087280084c2c20274c7d325fc110c60001227) ⟨⟨⟨⟨A.1,A.2⟩,⟨B,C.1⟩⟩,⟨⟨C.2,E.1⟩,⟨F,⟨G,L⟩⟩⟩⟩,⟨⟨⟨N,O⟩,⟨P,T.1⟩⟩,⟨⟨T.2,V⟩,⟨W,⟨q,s⟩⟩⟩⟩⟩ (by decide +kernel)
 ·have M:0<=i:=ii
  have x:0<=v:=vn
  have y:i+v<=1:=iv
  have xb:0<=e:=en
  have H:e<=1:=eu
  have K:4*v-3*i<=2*k-w:=w6 so bn
  have P:0<=a:=an
  have G:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have A:4<=((2:ℤ)^l)/\((2:ℤ)^l)<=4:=w8 lh
  have S:r-e<=2*((r-e)/2)/\2*((r-e)/2)<=r-e:=w4 er
  have c:k-r+w<=4*((k-r+w)/4)/\4*((k-r+w)/4)<=k-r+w:=by clear*-td ii iv vn eu en;omega
  have N:g<=8*4*(g/32)/\8*4*(g/32)<=g:=by clear*-gd ii iv vn eu en;omega
  have m:8*((2:ℤ)^l)<=g:=upp
  have s:v<=e:=p4 ii iv vn en ve
  have B:w<=2*g+a-r/\2*g+a-r<=w:=aqa wm
  have V:w<=2*r+i-4*v:=wv
  have o:5*w<=4*g+4*r-2*e+5*i+2:=wp
  have C:v<=0\/a<=1/\1<=a:=X3 ii iv vn va
  have Q:0<=((2:ℤ)^l*D)\/k-r+w-4<=2*4*((k-r+w-4)/8)/\2*4*((k-r+w-4)/8)<=k-r+w-4:=p7 z7 lh
  by_contra! hn
  have E:1+(3399)*k+(3403)*r+(-2230)*e+(-680)*w+(-3397)*g+(8746)*i+(-9999)*v+(3398)*((2:ℤ)^l*D)<=0:=by clear*-hn;omega
  exact J5 _E 25 (y9 12 (y9 6 (y9 3 (w0 0 C6 (z4 _r8) M4) (w0 3 G9 N7 (z4 _r9))) (y9 9 (w0 6 H1 j6 p5) (w0 9 p8 (z4 y08) (z4 y05)))) (y9 18 (y9 15 (w0 12 Q0 y0g L1) (w0 15 L2 Q4 (z4 y1n))) (y9 21 (w0 18 (z4 y1g) L8 Q5) (G0 21 J2 L3 S9 j0)))) (H7 0x260c65723ccab7205cfeb261d96342f086a319820828983195c8b335ccab73f8c95b488c9c7e1230a00a494008368e2f5902e7f5930ecb1a17843518cc102944c19fbe3759ae67f39fc64ad8fe64e3f15198400524a0041b4717add5328d96342f0a4fa8760810a260cfdf307bd328cfdb23dc7a7203ca1f014a18010651c008685cd5ed5d5658d0bc21a8c660810a260fb5ef4c9f23bd21f35aeef1785351b3b090e50030ca39abdabaa73bb294f1b846a803b040a50160d2f9aa6091e6ea9aeecb1a17843518cc1031400434166a9827edf7a47b8f4e7eb943e029030020ca38204599ae64c5924e3e3a4364c391e647782448c4b99ae64c591ee493a42e4ad8f4e6b782848c0083a8e05c381e409910fd693164179cde45782838c02c364e0043426909a41e90582218c4098cafd6924640b96eeca53c6e0daa00ec103942f595665bb93c63d3915e6b5d4d99836d223b040e51026903910e4a992ae5bb97f64ef9cde4579fa60416300d0e138bd65bb97ee4f18f4e4579ad7536660db488ec10394004362e6af6aea96eeca53c6e0daa00ec102946a982479f7a688f4e4579ad7a8c66082060041947040813221fad22cc9572ddc9df39bc8af3f4c082860181c27204cc1eb4b7729bcab36529e3706d50076081ca0021b0b002191300a1a5b016195f204c887215c8f3286c9532acd96342f086a31982082834) ⟨⟨⟨⟨A.1,⟨A.2,B.1⟩⟩,⟨B.2,⟨C,E⟩⟩⟩,⟨⟨G,⟨H,K⟩⟩,⟨M,⟨N.1,N.2⟩⟩⟩⟩,⟨⟨⟨P,⟨Q,S.1⟩⟩,⟨S.2,⟨V,c.1⟩⟩⟩,⟨⟨c.2,⟨m,o⟩⟩,⟨⟨s,x⟩,⟨xb,y⟩⟩⟩⟩⟩ (by decide +kernel)
def dCD:Kc:=⟨2501,2504,-4999,-482,-2499,6332,-9999,2500,7019⟩
theorem iJ7 {j l:ℕ} (lj:l+3<=j) (hl:l=5):dCD.afT 0 j l:=by
 refine⟨by decide,by decide,by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 let _E:List Int:=[r,w,e,k,i,v,g,2^l * D,2^l,(r-e)/2,0,0,a,0,0,0,0,0,0,g/256,0,0,0,0,0,0,0,0,0,(k-r + w)/32,0,0,0,0,0,0,(g-(2^l * D))/32,(k-r + w-32)/64]
 obtain⟨hp,lo,gg,dd,tt,stp,ng⟩:=Q8 ft lj
 have pd:32∣(2:ℤ)^l:=show (2:ℤ)^5∣2^l from pow_dvd_pow _ (by omega)
 have C1:2∣(2:ℤ)^l:=dvd_trans (by decide:(2:ℤ)∣32) pd
 have gd:256∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g->8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(2:ℤ)^l=32:=by rw[hl];decide
 have z7 (hn:(2:ℤ)^l*D<0):=(ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [Kc.value,dCD,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false,if_false]
  have H:0<=i:=ii
  have m:0<=v:=vn
  have c:i+v<=1:=iv
  have P:e<=1:=eu
  have T:0<=r:=rn
  have y:0<=k+i:=j1 ki
  have K:4*v-3*i<=2*k-w:=w6 so bn
  have xa:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have F:32<=((2:ℤ)^l)/\((2:ℤ)^l)<=32:=w8 lh
  have N:r-e<=2*((r-e)/2)/\2*((r-e)/2)<=r-e:=w4 er
  have A:k-r+w <=-((2:ℤ)^l)\/((2:ℤ)^l)<=k-r+w\/k-r+w<=0/\0<=k-r+w:=J4 stp
  have S:0<=((2:ℤ)^l*D)\/k-r+w <=-3*((2:ℤ)^l)\/3*((2:ℤ)^l)<=k-r+w\/k-r+w<=((2:ℤ)^l)/\((2:ℤ)^l)<=k-r+w\/k-r+w <=-((2:ℤ)^l)/\-((2:ℤ)^l)<=k-r+w:=M3 mov
  have C:g<=0/\0<=g:=aqa g0
  have U:w<=r+i:=wi
  have O:0<=w \/ -w<=k:=H9 zero
  have L:v<=0\/2<=r/\w<=0:=J9 ii iv vn z3
  have s:v<=0\/0<=w\/1-w<=k:=D1 ii iv vn z3
  have B:i+v<=0\/e<=0:=G8 ii iv vn en eu nd
  have W:r<=0\/2<=r\/w<=0\/2<=w\/k<=1:=N4 sh
  have G:r-k-w<=((2:ℤ)^l*D)\/k-r+w<=((2:ℤ)^l*D):=G1 zl
  have f:0<=((2:ℤ)^l*D)\/k-r+w-32<=2*32*((k-r+w-32)/64)/\2*32*((k-r+w-32)/64)<=k-r+w-32:=p7 z7 lh
  by_contra! hn
  have E:1+(2501)*k+(2504)*r+(-4999)*e+(-482)*w+(-2499)*g+(6332)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)+(7019)*0<=0:=by clear*-hn g0;omega
  exact J5 _E 24 (y9 12 (y9 6 (y9 3 y0a (w0 3 (z4 y2B) (z4 _rX) (z4 y04))) (y9 9 (w0 6 Q1 p8 p5) (w0 9 G2 L1 L2))) (y9 18 (y9 15 (w0 12 D5 j6 U6) (w0 15 j9 S8 N8)) (y9 21 (w0 18 j0 G3 L3) (w0 21 K2 H1 H4)))) (E6 19 (H7 0x2fb953e3c99256018836c19fc9431e4c92b00c51800d83c99257aac6b0760c1406214003ca3d39256453e002f065d31982042824027490f4e49597fe453e002f065d319820528008642c1b9002a524af558d60ec18280c328000354000609c0418fc7cb20cc793cb670e6e13146794833257c7a722ae70e6e1314609009d238c83367492bdd238660800c528008642c1b90005f324ac7832b6c3d3b041a0310a0000d5000182701030) (H7 0xbeee88f26018636c19ff051e4c0310600071afe5c3ea7a403146086c3944e3c991fe33d914f800be1d74c66081ca045438044438d83c991ffb4c6b07615eab9b8384283818fc8771e4c67b229f0017856e98cc102941c2da51194e63cb82a20c044304fb0d7f23af5102e018a30010c0b8e32bcb87d44978f7f3871d82061854d8559fe8d60ec19d4b37030650a80043026003ca3d392b1a61d833a966e060ca090f7ba65593b6018830122004341e4bd525634c3b06752cdc0c194004321752bbb8280618c003e234791ffd09fde5b580630c1028010d07822a1c02221c54a47fed3d57370746b0760c0ca0e0f10efd0914f800bc1974c660810a0e1d9251ca731e5c0c10602019277c0096fffa3583b06752cdc0c21400430160001aa000304e020bee3c9ba201863040212017a006c1e4ff46b0760cea59b81832800028497aa48dd319823a966e060ca002190b00e400a97f46b0760cea59b818228000354000609c0406020f96419ba27fbd34561200c5282116e4198f4ee898078bb37040c3049b1ddc1479300c418001c419bd2561ea00c518710664979587a87bf9c38ec1030c00430260012c47dd276c031060244008683c8e320cc7a7747748e198200314a002190b7c00e223cfe0a018a30004b11e84fef276c031460814008683c1150e01110e05f323fc837257c9c3944330be1ce760e14a0e05f321dfa1f36470cc1001885070ece225398f36581714602019277c41996ffa8adb0f4ec10680c528008602c000354000609c04083e590663cd93b67fbd34561200c6282010900bd00071067a8e631efe4a46e12b0f4ec102940001424719066ce93b7ba470cc10018a50010c858072000be7a8adb0f4ec10680c328000354000609c0406030)) ⟨⟨⟨⟨A,⟨B,C.1⟩⟩,⟨E,⟨F.1,F.2⟩⟩⟩,⟨⟨G,⟨H,K⟩⟩,⟨L,⟨N.1,N.2⟩⟩⟩⟩,⟨⟨⟨O,⟨P,(Or.imp id (Or.imp id (Or.imp id (Or.imp (fun p=>⟨(fun _=>trivial) p.1,p.2⟩) (fun p=>⟨(fun _=>trivial) p.1,p.2⟩))))) S⟩⟩,⟨T,⟨U,W⟩⟩⟩,⟨⟨c,⟨(Or.imp id (fun _=>trivial)) f,m⟩⟩,⟨s,⟨xa,y⟩⟩⟩⟩⟩ (by decide +kernel)
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,HZ,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have B:0<=i:=ii
  have C:i+v<=1:=iv
  have M:0<=k+i:=j1 ki
  have E:4*v-3*i<=2*k-w:=w6 so bn
  have F:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have G:32<=((2:ℤ)^l)/\((2:ℤ)^l)<=32:=w8 lh
  have H:8*((2:ℤ)^l)<=g:=upp
  have K:v<=e:=p4 ii iv vn en ve
  have N:g<=r:=gr
  have A:5*g<=4*r\/2*g<=w+r:=fd
  by_contra! hn
  have L:1+(2501)*k+(2504)*r+(-4999)*e+(-482)*w+(-2499)*g+(6332)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)+(7019)*e<=0:=by clear*-hn;omega
  exact J5 _E 11 (y9 5 y01 (y9 8 (y9 6 (P1 (z4 _rX)) Z8) (y9 9 (P1 (z4 y06)) Z9))) (H7 0x85) ⟨⟨⟨A,B⟩,⟨C,⟨E,F⟩⟩⟩,⟨⟨G.1,⟨H,K⟩⟩,⟨L,⟨M,N⟩⟩⟩⟩ (by decide +kernel)
 ·have K:0<=i:=ii
  have T:i+v<=1:=iv
  have U:e<=1:=eu
  have W:0<=r:=rn
  have E:4*v-3*i<=2*k-w:=w6 so bn
  have F:32<=((2:ℤ)^l)/\((2:ℤ)^l)<=32:=w8 lh
  have N:r-e<=2*((r-e)/2)/\2*((r-e)/2)<=r-e:=w4 er
  have G:8*((2:ℤ)^l)<=g:=upp
  have B:v<=e:=p4 ii iv vn en ve
  have C:k<=r-w/\r-w<=k:=aqa kn
  have L:g-((2:ℤ)^l*D)<=r+i:=lg
  have A:v<=0\/2<=r:=K0 ii iv vn vr
  have V:g-((2:ℤ)^l*D)<=32*((g-(2:ℤ)^l*D)/32)/\32*((g-(2:ℤ)^l*D)/32)<=g-((2:ℤ)^l*D):=by clear*-ds gd ii iv vn eu en;omega
  by_contra! hn
  have H:1+(2501)*k+(2504)*r+(-4999)*e+(-482)*w+(-2499)*g+(6332)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)+(7019)*e<=0:=by clear*-hn;omega
  exact J5 _E 17 (y9 8 (_FH 0 K3 J2 E7 N5 p5 (z4 _rX) L8 (z4 y06)) y1C) (H7 0x35) ⟨⟨⟨⟨A,B⟩,⟨C.1,C.2⟩⟩,⟨⟨E,F.1⟩,⟨G,H⟩⟩⟩,⟨⟨⟨K,L⟩,⟨N.1,N.2⟩⟩,⟨⟨T,U⟩,⟨V.1,⟨V.2,W⟩⟩⟩⟩⟩ (by decide +kernel)
 ·have T:0<=i:=ii
  have o:0<=v:=vn
  have q:i+v<=1:=iv
  have x:0<=e:=en
  have s:e<=1:=eu
  have W:4*v-3*i<=2*k-w:=w6 so bn
  have L:0<=a:=an
  have O:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have E:32<=((2:ℤ)^l)/\((2:ℤ)^l)<=32:=w8 lh
  have F:r-e<=2*((r-e)/2)/\2*((r-e)/2)<=r-e:=w4 er
  have c:k-r+w<=32*((k-r+w)/32)/\32*((k-r+w)/32)<=k-r+w:=by clear*-td ii iv vn eu en;omega
  have G:g<=8*32*(g/256)/\8*32*(g/256)<=g:=by clear*-gd ii iv vn eu en;omega
  have f:8*((2:ℤ)^l)<=g:=upp
  have Q:v<=e:=p4 ii iv vn en ve
  have H:w<=2*g+a-r/\2*g+a-r<=w:=aqa wm
  have U:w<=2*r+i-4*v:=wv
  have P:5*w<=4*g+4*r-2*e+5*i+2:=wp
  have K:v<=0\/a<=1/\1<=a:=X3 ii iv vn va
  have m:0<=((2:ℤ)^l*D)\/k-r+w-32<=2*32*((k-r+w-32)/64)/\2*32*((k-r+w-32)/64)<=k-r+w-32:=p7 z7 lh
  by_contra! hn
  have M:1+(2501)*k+(2504)*r+(-4999)*e+(-482)*w+(-2499)*g+(6332)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)+(7019)*e<=0:=by clear*-hn;omega
  exact J5 _E 25 (y9 12 (y9 6 y1D (y9 9 (w0 6 M4 G9 N7) (w0 9 Q0 (z4 y06) H1))) y1E) (H7 0x1) ⟨⟨⟨⟨E.1,⟨E.2,F.1⟩⟩,⟨F.2,⟨G.1,G.2⟩⟩⟩,⟨⟨H.1,⟨H.2,K⟩⟩,⟨L,⟨M,O⟩⟩⟩⟩,⟨⟨⟨P,⟨Q,T⟩⟩,⟨U,⟨W,c.1⟩⟩⟩,⟨⟨c.2,⟨f,m⟩⟩,⟨⟨o,q⟩,⟨s,x⟩⟩⟩⟩⟩ (by decide +kernel)
def dCE:Kc:=⟨2501,2504,-4999,-482,-2499,6551,-9999,2500,7019⟩
theorem iJ8 {j l:ℕ} (lj:l+3<=j) (hl:l=5):dCE.afT 0 j l:=by
 refine⟨by decide,by decide,by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 let _E:List Int:=[r,w,e,k,i,v,g,2^l * D,2^l,(r-e)/2,0,0,a,0,0,0,0,0,0,g/256,0,0,0,0,0,0,0,0,0,(k-r + w)/32,0,0,0,0,0,0,(g-(2^l * D))/32,(k-r + w-32)/64]
 obtain⟨hp,lo,gg,dd,tt,stp,ng⟩:=Q8 ft lj
 have pd:32∣(2:ℤ)^l:=show (2:ℤ)^5∣2^l from pow_dvd_pow _ (by omega)
 have C1:2∣(2:ℤ)^l:=dvd_trans (by decide:(2:ℤ)∣32) pd
 have gd:256∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g->8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(2:ℤ)^l=32:=by rw[hl];decide
 have z7 (hn:(2:ℤ)^l*D<0):=(ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [Kc.value,dCE,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false,if_false]
  have H:0<=i:=ii
  have f:0<=v:=vn
  have c:i+v<=1:=iv
  have P:e<=1:=eu
  have V:0<=r:=rn
  have s:0<=k+i:=j1 ki
  have L:4*v-3*i<=2*k-w:=w6 so bn
  have y:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have G:32<=((2:ℤ)^l)/\((2:ℤ)^l)<=32:=w8 lh
  have M:r-e<=2*((r-e)/2)/\2*((r-e)/2)<=r-e:=w4 er
  have A:k-r+w <=-((2:ℤ)^l)\/((2:ℤ)^l)<=k-r+w\/k-r+w<=0/\0<=k-r+w:=J4 stp
  have O:0<=((2:ℤ)^l*D)\/k-r+w <=-3*((2:ℤ)^l)\/3*((2:ℤ)^l)<=k-r+w\/k-r+w<=((2:ℤ)^l)/\((2:ℤ)^l)<=k-r+w\/k-r+w <=-((2:ℤ)^l)/\-((2:ℤ)^l)<=k-r+w:=M3 mov
  have C:g<=0/\0<=g:=aqa g0
  have W:w<=r+i:=wi
  have Q:0<=w \/ -w<=k:=H9 zero
  have N:v<=0\/2<=r/\w<=0:=J9 ii iv vn z3
  have o:v<=0\/0<=w\/1-w<=k:=D1 ii iv vn z3
  have B:i+v<=0\/e<=0:=G8 ii iv vn en eu nd
  have U:r<=0\/2<=r\/w<=0\/2<=w\/k<=1:=N4 sh
  have F:r-k-w<=((2:ℤ)^l*D)\/k-r+w<=((2:ℤ)^l*D):=G1 zl
  have q:0<=((2:ℤ)^l*D)\/k-r+w-32<=2*32*((k-r+w-32)/64)/\2*32*((k-r+w-32)/64)<=k-r+w-32:=p7 z7 lh
  by_contra! hn
  have E:1+(2501)*k+(2504)*r+(-4999)*e+(-482)*w+(-2499)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)+(7019)*0<=0:=by clear*-hn g0;omega
  exact J5 _E 24 (y9 12 (y9 6 (y9 3 y0a (w0 3 (z4 y2D) Q1 (z4 _rX))) (y9 9 (w0 6 (z4 y04) p8 p5) (w0 9 L1 L2 G2))) (y9 18 (y9 15 (w0 12 U6 j6 D5) (w0 15 N8 j9 S8)) (y9 21 (w0 18 j0 L3 K2) (w0 21 G3 H4 H1)))) (E6 21 (H7 0x2f3953e3c9946e018830c2651b995774c66081406194161e28df80f2e01883012a004341e4879f28dcbff32aee98cc10280c528008642c0f5000182701009289c9471e7c85b250c79328dc0320600009289c9471e7c79328dd7900c71800) (H7 0x2f3e61e4c030c636481903c980620c002b280d9b2651e900c51821d365138f264838da453e002f865d3198207282390c02350c0d91e4c907da63583b0a755cdc18214180c7e3d98f2636914f800bc2974c660814a0c16d273d7d050318088609cd9406c9d72840b80628c004302eac965e6c99424bc7bf9c38ec1030c281b24a5fe8d60ec1dd4b37020650a00043026000c264ac698760eea59b8102282c3dc0cab1f9c031060254008683c90f3e5ff92b1a61d83ba966e0410a002190b176c79f216e400620c0011c674d8d1e483fb24c780630c1068010d07847218046a180bb6483ed31ac1d83baae6e0c0ca0c090f664a3e1a453e002f075d3198205283028ac9cf251d7d038418080649c09004b7ffd1ac1d83ba966e0410a002180b0000f500018270105e71e4f300618c1048580608006c8f27fa3583b07752cdc0819400014a4879f2ffc91ba63304752cdc08214004321601e8002edfe8d60ec1dd4b370204500007a8000c1380808041f5c8c3cc601f681984a0529f82052820fbe4618f3f98c03ccb1b8206182c36479f216e40f26018a3000ac9186f4981650031465648c324bcc0b283dfce1c76081860021813000f1187c07e700c4180950021a0f238c8c31e7f36e814a7e08540629400432162ed9186413c800c418003c461fb23f380620c1068010d07847218046a180124a39186483906e4af918f82270b006394180123d9928e461e1be6c0a53f042a0318a0c0a2b273c9472b3c8c31e6fd1058718080649c09230cb7f28607900f208660800c628008602c0003d4000609c04083eb91863cd8fce601f681984a0529f8206282090b00c100159230ca181e481df4561200c5280002948e3230c79f1e6c7e7dd0294fc10a80c628008642c03d00009251c8c328607900f208660800c6280003d4000609c0404038)) ⟨⟨⟨⟨A,⟨B,C.1⟩⟩,⟨E,⟨F,G.1⟩⟩⟩,⟨⟨G.2,⟨H,L⟩⟩,⟨M.1,⟨M.2,N⟩⟩⟩⟩,⟨⟨⟨(Or.imp id (Or.imp id (Or.imp id (Or.imp (fun p=>⟨(fun _=>trivial) p.1,p.2⟩) (fun p=>⟨(fun _=>trivial) p.1,p.2⟩))))) O,⟨P,Q⟩⟩,⟨U,⟨V,W⟩⟩⟩,⟨⟨c,⟨f,o⟩⟩,⟨(Or.imp id (fun _=>trivial)) q,⟨s,y⟩⟩⟩⟩⟩ (by decide +kernel)
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,HZ,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have B:0<=i:=ii
  have C:i+v<=1:=iv
  have M:0<=k+i:=j1 ki
  have E:4*v-3*i<=2*k-w:=w6 so bn
  have F:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have G:32<=((2:ℤ)^l)/\((2:ℤ)^l)<=32:=w8 lh
  have H:8*((2:ℤ)^l)<=g:=upp
  have K:v<=e:=p4 ii iv vn en ve
  have N:g<=r:=gr
  have A:5*g<=4*r\/2*g<=w+r:=fd
  by_contra! hn
  have L:1+(2501)*k+(2504)*r+(-4999)*e+(-482)*w+(-2499)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)+(7019)*e<=0:=by clear*-hn;omega
  exact J5 _E 11 (y9 5 y01 (y9 8 (y9 6 (P1 (z4 _rX)) Z8) (y9 9 (P1 (z4 y07)) Z9))) (H7 0x85) ⟨⟨⟨A,B⟩,⟨C,⟨E,F⟩⟩⟩,⟨⟨G.1,⟨H,K⟩⟩,⟨L,⟨M,N⟩⟩⟩⟩ (by decide +kernel)
 ·have K:0<=i:=ii
  have T:i+v<=1:=iv
  have U:e<=1:=eu
  have W:0<=r:=rn
  have E:4*v-3*i<=2*k-w:=w6 so bn
  have F:32<=((2:ℤ)^l)/\((2:ℤ)^l)<=32:=w8 lh
  have N:r-e<=2*((r-e)/2)/\2*((r-e)/2)<=r-e:=w4 er
  have G:8*((2:ℤ)^l)<=g:=upp
  have B:v<=e:=p4 ii iv vn en ve
  have C:k<=r-w/\r-w<=k:=aqa kn
  have L:g-((2:ℤ)^l*D)<=r+i:=lg
  have A:v<=0\/2<=r:=K0 ii iv vn vr
  have V:g-((2:ℤ)^l*D)<=32*((g-(2:ℤ)^l*D)/32)/\32*((g-(2:ℤ)^l*D)/32)<=g-((2:ℤ)^l*D):=by clear*-ds gd ii iv vn eu en;omega
  by_contra! hn
  have H:1+(2501)*k+(2504)*r+(-4999)*e+(-482)*w+(-2499)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)+(7019)*e<=0:=by clear*-hn;omega
  exact J5 _E 17 (y9 8 (_FH 0 K3 J2 E7 N5 p5 (z4 _rX) L8 (z4 y07)) y1C) (H7 0x35) ⟨⟨⟨⟨A,B⟩,⟨C.1,C.2⟩⟩,⟨⟨E,F.1⟩,⟨G,H⟩⟩⟩,⟨⟨⟨K,L⟩,⟨N.1,N.2⟩⟩,⟨⟨T,U⟩,⟨V.1,⟨V.2,W⟩⟩⟩⟩⟩ (by decide +kernel)
 ·have T:0<=i:=ii
  have o:0<=v:=vn
  have q:i+v<=1:=iv
  have x:0<=e:=en
  have s:e<=1:=eu
  have W:4*v-3*i<=2*k-w:=w6 so bn
  have L:0<=a:=an
  have O:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have E:32<=((2:ℤ)^l)/\((2:ℤ)^l)<=32:=w8 lh
  have F:r-e<=2*((r-e)/2)/\2*((r-e)/2)<=r-e:=w4 er
  have c:k-r+w<=32*((k-r+w)/32)/\32*((k-r+w)/32)<=k-r+w:=by clear*-td ii iv vn eu en;omega
  have G:g<=8*32*(g/256)/\8*32*(g/256)<=g:=by clear*-gd ii iv vn eu en;omega
  have f:8*((2:ℤ)^l)<=g:=upp
  have Q:v<=e:=p4 ii iv vn en ve
  have H:w<=2*g+a-r/\2*g+a-r<=w:=aqa wm
  have U:w<=2*r+i-4*v:=wv
  have P:5*w<=4*g+4*r-2*e+5*i+2:=wp
  have K:v<=0\/a<=1/\1<=a:=X3 ii iv vn va
  have m:0<=((2:ℤ)^l*D)\/k-r+w-32<=2*32*((k-r+w-32)/64)/\2*32*((k-r+w-32)/64)<=k-r+w-32:=p7 z7 lh
  by_contra! hn
  have M:1+(2501)*k+(2504)*r+(-4999)*e+(-482)*w+(-2499)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)+(7019)*e<=0:=by clear*-hn;omega
  exact J5 _E 25 (y9 12 (y9 6 y1D (y9 9 (w0 6 M4 G9 N7) (w0 9 Q0 (z4 y07) H1))) y1E) (H7 0x1) ⟨⟨⟨⟨E.1,⟨E.2,F.1⟩⟩,⟨F.2,⟨G.1,G.2⟩⟩⟩,⟨⟨H.1,⟨H.2,K⟩⟩,⟨L,⟨M,O⟩⟩⟩⟩,⟨⟨⟨P,⟨Q,T⟩⟩,⟨U,⟨W,c.1⟩⟩⟩,⟨⟨c.2,⟨f,m⟩⟩,⟨⟨o,q⟩,⟨s,x⟩⟩⟩⟩⟩ (by decide +kernel)
def dCG:Kc:=⟨2501,2505,-4999,-441,-2499,2943,-9999,2500,0⟩
theorem iKa {j l:ℕ} (lj:l+3<=j) (hl:4<=l):dCG.afT 0 j l:=by
 refine⟨by decide,by decide,by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 let _E:List Int:=[r,w,e,k,i,v,g,2^l * D,2^l,(r-e)/2,0,(g-(2^l * D))/16,a,0,0,0,0,0,0,0,0,0,0,0,0,0,(r-(2^l)-e)/2]
 obtain⟨hp,lo,gg,dd,tt,stp,ng⟩:=Q8 ft lj
 have pd:16∣(2:ℤ)^l:=show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)
 have C1:2∣(2:ℤ)^l:=dvd_trans (by decide:(2:ℤ)∣16) pd
 have gd:128∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g->8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(16:ℤ)<=2^l:=show (2:ℤ)^4<=2^l from pow_le_pow_right₀ (by decide) hl
 have z7 (hn:(2:ℤ)^l*D<0):=(ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [Kc.value,dCG,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false,if_false]
  have N:0<=i:=ii
  have S:0<=v:=vn
  have H:i+v<=1:=iv
  have P:e<=1:=eu
  have xb:0<=r:=rn
  have L:0<=k+i:=j1 ki
  have m:4*v-3*i<=2*k-w:=w6 so bn
  have xY:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have V:16<=((2:ℤ)^l):=lh
  have C:r-e<=2*((r-e)/2)/\2*((r-e)/2)<=r-e:=w4 er
  have M:k-r+w <=-((2:ℤ)^l)\/((2:ℤ)^l)<=k-r+w\/k-r+w<=0/\0<=k-r+w:=J4 stp
  have W:0<=((2:ℤ)^l*D)\/k-r+w <=-3*((2:ℤ)^l)\/3*((2:ℤ)^l)<=k-r+w\/k-r+w<=((2:ℤ)^l)/\((2:ℤ)^l)<=k-r+w\/k-r+w <=-((2:ℤ)^l)/\-((2:ℤ)^l)<=k-r+w:=M3 mov
  have B:g<=0/\0<=g:=aqa g0
  have xa:w<=r+i:=wi
  have K:0<=w \/ -w<=k:=H9 zero
  have O:v<=0\/2<=r/\w<=0:=J9 ii iv vn z3
  have q:v<=0\/0<=w\/1-w<=k:=D1 ii iv vn z3
  have A:i+v<=0\/e<=0:=G8 ii iv vn en eu nd
  have y:r<=0\/2<=r\/w<=0\/2<=w\/k<=1:=N4 sh
  have G:r-k-w<=((2:ℤ)^l*D)\/k-r+w<=((2:ℤ)^l*D):=G1 zl
  have E:g-((2:ℤ)^l*D)<=16*((g-(2:ℤ)^l*D)/16)/\16*((g-(2:ℤ)^l*D)/16)<=g-((2:ℤ)^l*D):=by clear*-ds gd ii iv vn eu en;omega
  have xZ:r-((2:ℤ)^l)-e<=2*((r-(2:ℤ)^l-e)/2)/\2*((r-(2:ℤ)^l-e)/2)<=r-((2:ℤ)^l)-e:=by clear*-er C1 ii iv vn eu en;omega
  by_contra! hn
  have F:1+(2501)*k+(2505)*r+(-4999)*e+(-441)*w+(-2499)*g+(2943)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)<=0:=by clear*-hn g0;omega
  exact J5 _E 27 (y9 13 (y9 6 (y9 3 (w0 0 C5 K1 (z4 _rK)) (w0 3 L1 L2 (z4 _rv))) (y9 9 (w0 6 (z4 _rT) (z4 _rw) Q1) (G0 9 j0 D5 H4 X4))) (y9 20 (y9 16 (w0 13 p8 G2 j6) (G0 16 L3 X7 U6 p5)) (y9 23 (w0 20 K2 H1 (z4 y1l)) (G0 23 (z4 y1m) S8 j9 N8)))) (E6 10 (E6 8 (H7 0x381eecad3208cd9bca34ec271cc0fc12294a221207cad3208d02301c618380314307044bc32369fbfcdc278699d8204283002a451b332cad3208ca77224f28d3b09aa0718a0021c0b0104302c8db112e4499086369fbfcdc278699d8206283004840006c9c00) (E6 0 (H7 0xe282320043a1e28d99978e94ee449e51a7613540e29400438160e48600e2882753932e48da00681582e30c751b6104843231c161460001b6b335db1a265cda321fc893ca34ec26a81c72800878bc008743c1f91201f5120b236c28591264219b3feff3709e1d8761218a120b236c44b921668ad3224f28d3b09aa071ca12051b23dca771f3c893210ccc3f821b84f0d33b040e50010e05905ed897f104843409c111860101b270c01210001b27) (E6 12 (_FK 9 27 8 (H7 0x82f2f481f322e19409c11186) (E6 18 (H7 0xe0897242cd15a66cde51a76138e607e0918a) (E6 18 (H7 0x1c0a170c9b3feff3709e1d8761210a) (E6 18 (H7 0x1f5) (E6 18 (H7 0x1f9) (E6 14 (H7 0xa0d24d653f8fee757fc10dc271cd8fc12314e082b864da72ccc7af01c6180050341e2f00546406c9c0050321e2f00546006c9c0050301e2f00545c06c9c00502e1e2f00545806c9c00502c1e2f00545406c9c00502a1e2f00545006c9c0050281e2f00544c06c9c0050261e2f00544806c9c0050241e2f00544406c9c0050221e2f00544006c9c0050201e2f00543c06c9c00501e1e2f00543806c9c00501c1e2f00543406c9c00501a1e2f00543006c9c0050181e2f00542c06c9c0050161e2f00542806c9c0050141e2f00542406c9c0050121e2f00542006c9c0050101e2f00541c06c9c00500e1e2f00541806c9c00500c1e2f00541406c9c00500a1e2f00541006c9c0050081e2f00540c06c9c0050061e2f00540806c9c0050041e2f704159a3aac843208c071860021d130021c07) (H7 0x1c7ca4219b565998f5e038c300120683a5e00c8c80d9380120643a5e00c8c00d9380120603a5e00c8b80d93801205c3a5e00c8b00d9380120583a5e00c8a80d9380120543a5e00c8a00d9380120503a5e00c8980d93801204c3a5e00c8900d9380120483a5e00c8880d9380120443a5e00c8800d9380120403a5e00c8780d93801203c3a5e00c8700d9380120383a5e00c8680d9380120343a5e00c8600d9380120303a5e00c8580d93801202c3a5e00c8500d9380120283a5e00c8480d9380120243a5e00c8400d9380120203a5e00c8380d93801201c3a5e00c8300d9380120183a5e00c8280d9380120143a5e00c8200d9380120103a5e00c8180d93801200c3a5e00c8100d9380120083a5ee0d19b64219046757ce1c76131860021c13))))))) (H7 0x703dde3a6cde51a76138e607e0910a5110903f8ea046038a3070e0d9722dc897407c6ab01c61830)))) (E6 8 (H7 0x108e031098f6661dbe9984fa966e0810a0e00c50c0dd225c603b7d3309f52cdc10194180152a8999653b98f6661dbe9984fa966e0814a0021c0b010430a444b8c076fa6613ea59b8203283004840006c9c00) (E6 0 (_FK 9 27 0 (H7 0x121) (H7 0x291a266d26f208c071460464008743d51332ca77207ccc3b7d3309f52cdc1029400438160e486149043d2499b208c07146a44cd903e6d396663d780e30c00681a0f17804a320384e0068190f17804a300384e0068180f17804a2e0384e0068170f17804a2c0384e0068160f17804a2a0384e0068150f17804a280384e0068140f17804a260384e0068130f17804a240384e0068120f17804a220384e0068110f17804a200384e0068100f17804a1e0384e00680f0f17804a1c0384e00680e0f17804a1a0384e00680d0f17804a180384e00680c0f17804a160384e00680b0f17804a140384e00680a0f17804a120384e0068090f17804a100384e0068080f17804a0e0384e0068070f17804a0c0384e0068060f17804a0a0384e0068050f17804a080384e0068040f17804a060384e0068030f17804a040384e0068020f178000d8388281d932e48d9ce681582e30c81b903640f918e0b0830000e3599ae40de924cb903e6d190fe449e51a7613540e4140043c5e0043a1e0fc8900fa8914850b207cd9fb7d3309f568dc242142452242f4940cedf4cc27948bc142142413beda912e40f81820c020384ea8912e5378c076fa6613ea59b8204280086c2c30)) (H7 0x10883821828334c99f225c8c7208c9f722dc07206508219d163e79d664119b379469d84e3981f824728dd412cb333accb2f1ebc0718600440d070bc0291921d2700440c870bc0291821d2700440c070bc0291721d2700440b870bc0291621d2700440b070bc0291521d2700440a870bc0291421d2700440a070bc0291321d27004409870bc0291221d27004409070bc0291121d27004408870bc0291021d27004408070bc0290f21d27004407870bc0290e21d27004407070bc0290d21d27004406870bc0290c21d27004406070bc0290b21d27004405870bc0290a21d27004405070bc0290921d27004404870bc0290821d27004404070bc0290721d27004403870bc0290621d27004403070bc0290521d27004402870bc0290421d27004402070bc0290321d27004401870bc0290221d27004401070bc0006c1c99349dcfff246c141060041e0f07e44807d44837450b246cd9f8eb4ec29d5a37090850906e92167458f9e819e522f0a5be9984c5284832dcbd225cc7b050418048749f01334c897275c8c7208d27301c718008705d4112e597933e46390464c99d5f3871d84c81850c04897252c603b7d3309f52cdc10214280010d8986180c4240f99876fa6613ea59b82042838)))) ⟨⟨⟨⟨A,⟨B.1,B.2⟩⟩,⟨C.1,⟨C.2,E.1⟩⟩⟩,⟨⟨E.2,⟨F,G⟩⟩,⟨⟨H,K⟩,⟨L,M⟩⟩⟩⟩,⟨⟨⟨N,⟨O,P⟩⟩,⟨⟨S,V⟩,⟨(Or.imp id (Or.imp id (Or.imp id (Or.imp (fun p=>⟨(fun _=>trivial) p.1,p.2⟩) (fun p=>⟨(fun _=>trivial) p.1,p.2⟩))))) W,m⟩⟩⟩,⟨⟨q,⟨xY,xZ.1⟩⟩,⟨⟨xZ.2,xa⟩,⟨xb,y⟩⟩⟩⟩⟩ (by decide +kernel)
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,HZ,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have O:0<=i:=ii
  have B:i+v<=1:=iv
  have C:e<=1:=eu
  have M:0<=k+i:=j1 ki
  have E:4*v-3*i<=2*k-w:=w6 so bn
  have F:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have G:16<=((2:ℤ)^l):=lh
  have H:8*((2:ℤ)^l)<=g:=upp
  have K:v<=e:=p4 ii iv vn en ve
  have N:g<=r:=gr
  have A:2*g<=w+r\/2*g-i<=r:=HZ
  by_contra! hn
  have L:1+(2501)*k+(2505)*r+(-4999)*e+(-441)*w+(-2499)*g+(2943)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)<=0:=by clear*-hn;omega
  exact J5 _E 11 (y9 5 (y9 2 (D4 0 T6 j0) (w0 2 j6 p5 H1)) (y9 8 (y9 6 (P1 X7) Z8) (y9 9 (P1 (z4 _rw)) Z9))) (H7 0xdb6445906e3c1b62040a30db6445906e401ef2082051800) ⟨⟨⟨A,B⟩,⟨C,⟨E,F⟩⟩⟩,⟨⟨G,⟨H,K⟩⟩,⟨L,⟨M,N⟩⟩⟩⟩ (by decide +kernel)
 ·have T:0<=i:=ii
  have c:0<=v:=vn
  have U:i+v<=1:=iv
  have B:e<=1:=eu
  have f:0<=r:=rn
  have H:4*v-3*i<=2*k-w:=w6 so bn
  have K:16<=((2:ℤ)^l):=lh
  have L:r-e<=2*((r-e)/2)/\2*((r-e)/2)<=r-e:=w4 er
  have M:8*((2:ℤ)^l)<=g:=upp
  have m:v<=e:=p4 ii iv vn en ve
  have A:k<=r-w/\r-w<=k:=aqa kn
  have V:g-((2:ℤ)^l*D)<=r+i:=lg
  have P:v<=0\/2<=r:=K0 ii iv vn vr
  have E:g-((2:ℤ)^l*D)<=16*((g-(2:ℤ)^l*D)/16)/\16*((g-(2:ℤ)^l*D)/16)<=g-((2:ℤ)^l*D):=by clear*-ds gd ii iv vn eu en;omega
  by_contra! hn
  have N:1+(2501)*k+(2505)*r+(-4999)*e+(-441)*w+(-2499)*g+(2943)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)<=0:=by clear*-hn;omega
  exact J5 _E 18 (y9 9 (y9 4 (y9 2 P4 (D4 2 j6 (z4 _rv))) (y9 6 (D4 4 (z4 _rT) p5) (w0 6 X7 L1 L2))) (y9 13 (G0 9 L8 (z4 _rw) K3 p8) (y9 15 (D4 13 j0 X6) (w0 15 L3 j9 J2)))) (H7 0x3f4aa31facc1f3adc7bb1e1c5055be99814728fd5750573adc7bb1e1c5055be99814628fd5750531eac9a71ebc78714156fa66051ca004122f307cb93284ccdf29acebb038618040509cfd29acc1f3adc7bb252c78714156fa66051ca002141700212133f47d72a8c7eb2b5c7ab1e1c5055be99814728667226c84f2b5cadb1ebd79268c7ab028918a6b253cadb2e3cc9258c11186006160f306ca13337c0b0c600215273f47d7226cad71eac94b1e1c5055be99814728008505c008484c6671f7c91f1ebcad75d4c0f268c7ab0289186671f7c89b247c7af2b5d75268c7ab028918ce3247cb73363cc9258c14186002150f0021613338d04f247cb73324963050618000543c863268c7072b5c7ab2b2cdaf1e1c5055be99814828008502c2c002132f274ca13337c100c60001227) ⟨⟨⟨⟨A.1,A.2⟩,⟨B,E.1⟩⟩,⟨⟨E.2,H⟩,⟨K,⟨L.1,L.2⟩⟩⟩⟩,⟨⟨⟨M,N⟩,⟨P,T⟩⟩,⟨⟨U,V⟩,⟨c,⟨f,m⟩⟩⟩⟩⟩ (by decide +kernel)
 ·have y0W:0<=(2:ℤ)^l*D\/k-r+w<=1*(2:ℤ)^l\/3*(2:ℤ)^l<=k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain⟨p,hp'⟩:=z7 ngt
    rcases lt_or_ge p 1 with pp|pp
    ·right;left;have mul:=mul_le_mul_of_nonneg_left (show p<=0 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have y0X:0<=(2:ℤ)^l*D\/k-r+w<=3*(2:ℤ)^l\/5*(2:ℤ)^l<=k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain⟨p,hp'⟩:=z7 ngt
    rcases lt_or_ge p 2 with pp|pp
    ·right;left;have mul:=mul_le_mul_of_nonneg_left (show p<=1 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have y0Y:0<=(2:ℤ)^l*D\/k-r+w<=5*(2:ℤ)^l\/7*(2:ℤ)^l<=k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain⟨p,hp'⟩:=z7 ngt
    rcases lt_or_ge p 3 with pp|pp
    ·right;left;have mul:=mul_le_mul_of_nonneg_left (show p<=2 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have y0Z:0<=(2:ℤ)^l*D\/k-r+w<=7*(2:ℤ)^l\/9*(2:ℤ)^l<=k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain⟨p,hp'⟩:=z7 ngt
    rcases lt_or_ge p 4 with pp|pp
    ·right;left;have mul:=mul_le_mul_of_nonneg_left (show p<=3 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have I7:0<=(2:ℤ)^l*D\/k-r+w<=9*(2:ℤ)^l\/11*(2:ℤ)^l<=k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain⟨p,hp'⟩:=z7 ngt
    rcases lt_or_ge p 5 with pp|pp
    ·right;left;have mul:=mul_le_mul_of_nonneg_left (show p<=4 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have y0y:0<=(2:ℤ)^l*D\/k-r+w<=11*(2:ℤ)^l\/13*(2:ℤ)^l<=k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain⟨p,hp'⟩:=z7 ngt
    rcases lt_or_ge p 6 with pp|pp
    ·right;left;have mul:=mul_le_mul_of_nonneg_left (show p<=5 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have y0z:0<=(2:ℤ)^l*D\/k-r+w<=13*(2:ℤ)^l\/15*(2:ℤ)^l<=k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain⟨p,hp'⟩:=z7 ngt
    rcases lt_or_ge p 7 with pp|pp
    ·right;left;have mul:=mul_le_mul_of_nonneg_left (show p<=6 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have y0A:0<=(2:ℤ)^l*D\/k-r+w<=15*(2:ℤ)^l\/17*(2:ℤ)^l<=k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain⟨p,hp'⟩:=z7 ngt
    rcases lt_or_ge p 8 with pp|pp
    ·right;left;have mul:=mul_le_mul_of_nonneg_left (show p<=7 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have T8:g<=8*(2:ℤ)^l\/16*(2:ℤ)^l<=g:=by
    rcases le_or_gt g (8*(2:ℤ)^l) with e0|e0
    ·exact Or.inl e0
    right
    have v75:=Int.le_of_dvd (sub_pos.mpr e0) (dvd_sub gg dvd_rfl)
    omega
  have C:0<=i:=ii
  have N:i+v<=1:=iv
  have E:e<=1:=eu
  have O:4*v-3*i<=2*k-w:=w6 so bn
  have P:0<=a:=an
  have K:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have F:16<=((2:ℤ)^l):=lh
  have Q:8*((2:ℤ)^l)<=g:=upp
  have L:w<=2*g+a-r/\2*g+a-r<=w:=aqa wm
  have M:w<=2*r+i-4*v:=wv
  have S:5*w<=4*g+4*r-2*e+5*i+2:=wp
  have G:v<=0\/a<=1/\1<=a:=X3 ii iv vn va
  have A:0<=((2:ℤ)^l*D)\/k-r+w<=9*((2:ℤ)^l)\/11*((2:ℤ)^l)<=k-r+w:=by clear*-I7 ii iv vn eu en;omega
  have B:g<=8*((2:ℤ)^l)\/16*((2:ℤ)^l)<=g:=by clear*-T8 ii iv vn eu en;omega
  by_contra! hn
  have H:1+(2501)*k+(2505)*r+(-4999)*e+(-441)*w+(-2499)*g+(2943)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)<=0:=by clear*-hn;omega
  exact J5 _E 16 (y9 8 (y9 4 (G0 0 y0h y0i p8 j6) (y9 6 y1F (D4 6 (z4 _rw) H1))) y0R) (H7 0x59) ⟨⟨⟨⟨A,B⟩,⟨C,E⟩⟩,⟨⟨F,(Or.imp id (fun p=>⟨p.1,(fun _=>trivial) p.2⟩)) G⟩,⟨H,K⟩⟩⟩,⟨⟨⟨L.1,L.2⟩,⟨M,N⟩⟩,⟨⟨O,P⟩,⟨Q,S⟩⟩⟩⟩ (by decide +kernel)
def dCH:Kc:=⟨2501,2505,-4999,-441,-2500,6551,-9999,2500,0⟩
theorem iKb {j l:ℕ} (lj:l+3<=j) (hl:4<=l):dCH.afT 0 j l:=by
 refine⟨by decide,by decide,by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 let _E:List Int:=[r,w,e,k,i,v,g,2^l * D,2^l,(r-e)/2,0,(g-(2^l * D))/16,a,0,0,0,0,0,0,0,0,0,0,0,0,0,(r-(2^l)-e)/2]
 obtain⟨hp,lo,gg,dd,tt,stp,ng⟩:=Q8 ft lj
 have pd:16∣(2:ℤ)^l:=show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)
 have C1:2∣(2:ℤ)^l:=dvd_trans (by decide:(2:ℤ)∣16) pd
 have gd:128∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g->8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(16:ℤ)<=2^l:=show (2:ℤ)^4<=2^l from pow_le_pow_right₀ (by decide) hl
 have z7 (hn:(2:ℤ)^l*D<0):=(ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [Kc.value,dCH,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false,if_false]
  have K:0<=i:=ii
  have y:0<=v:=vn
  have P:i+v<=1:=iv
  have L:e<=1:=eu
  have x:0<=r:=rn
  have xa:0<=k+i:=j1 ki
  have T:4*v-3*i<=2*k-w:=w6 so bn
  have xX:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have N:16<=((2:ℤ)^l):=lh
  have B:r-e<=2*((r-e)/2)/\2*((r-e)/2)<=r-e:=w4 er
  have H:k-r+w <=-((2:ℤ)^l)\/((2:ℤ)^l)<=k-r+w\/k-r+w<=0/\0<=k-r+w:=J4 stp
  have c:0<=((2:ℤ)^l*D)\/k-r+w <=-3*((2:ℤ)^l)\/3*((2:ℤ)^l)<=k-r+w\/k-r+w<=((2:ℤ)^l)/\((2:ℤ)^l)<=k-r+w\/k-r+w <=-((2:ℤ)^l)/\-((2:ℤ)^l)<=k-r+w:=M3 mov
  have E:g<=0/\0<=g:=aqa g0
  have s:w<=r+i:=wi
  have M:0<=w \/ -w<=k:=H9 zero
  have V:v<=0\/2<=r/\w<=0:=J9 ii iv vn z3
  have U:v<=0\/0<=w\/1-w<=k:=D1 ii iv vn z3
  have A:i+v<=0\/e<=0:=G8 ii iv vn en eu nd
  have q:r<=0\/2<=r\/w<=0\/2<=w\/k<=1:=N4 sh
  have F:r-k-w<=((2:ℤ)^l*D)\/k-r+w<=((2:ℤ)^l*D):=G1 zl
  have G:g-((2:ℤ)^l*D)<=16*((g-(2:ℤ)^l*D)/16)/\16*((g-(2:ℤ)^l*D)/16)<=g-((2:ℤ)^l*D):=by clear*-ds gd ii iv vn eu en;omega
  have xW:r-((2:ℤ)^l)-e<=2*((r-(2:ℤ)^l-e)/2)/\2*((r-(2:ℤ)^l-e)/2)<=r-((2:ℤ)^l)-e:=by clear*-er C1 ii iv vn eu en;omega
  by_contra! hn
  have C:1+(2501)*k+(2505)*r+(-4999)*e+(-441)*w+(-2500)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)<=0:=by clear*-hn g0;omega
  exact J5 _E 26 (y9 13 (y9 6 (y9 3 (w0 0 C5 L1 L2) (w0 3 (z4 _rJ) K1 Q1)) (y9 9 (w0 6 (z4 _rv) (z4 _rT) X4) (G0 9 p8 j6 D5 X7))) (y9 19 (y9 16 (w0 13 j0 p5 K2) (w0 16 G2 U6 N8)) (y9 22 (w0 19 S8 j9 (z4 y1l)) (G0 22 (z4 y1m) H1 H4 L3)))) (E6 11 (H7 0x1a7da6dbbeb0294fc1dda0660d10a683c5c8a6dbbeb99637070a308178fa1fac9fb19dc03146081a7a2adc7eb3b0cf500c619a7a262cec33d47bf9c38ec1c30c004342610039a08e8010e0790763c5972e6db90fe53791270294fc1ca80c7280086c2c1d10801cd87506b249cb9b39cd0670586190631f4c78b874ec31ebc151860001a6b1f4c78b414927305c893417e0529f83a22d9f81872800874bc008703c24111023d11083b1f4fd120e4499b664e1f952f0c61d876111ca11083b1f4fd15be8294fe449c0a53f072a031ca11083b1e2c8bf29bc967224cdb322afb9178630d33b029050010d858bffe8a7f2e0c8a3064518040689c200494000689c0069f694fefac0a53f0776819834429a0f172294fefae658dc1c28c2001921034f47a97063dfda2e760eeea33068a504005690763c5972e53f90fe53791270294fc1ca80c7280086c2c04508083b1f4fd11266d98f5e455f952f0c61a676051ca0801250001a2700014) (E6 5 (H7 0x10ade32292b6fa660eea59b814328400324208f47ebcd6df4cc1dd4b3702865040056a925cb94de4adbe9983ba966e0510a0021b0b0114205c487e6b6fa660eea59b814328200494000689c00) (E6 0 (_FK 9 26 0 (H7 0x125) (H7 0xb905287d06f21fc031460474008703d492e5ca6f1e2c8abb7d3307752cdc0a29400436160e8840b8dbb14fca1f21fc031465c50f8f166d5973e49b80630c00e81a0e97805a320364e00e8190e97805a300364e00e8180e97805a2e0364e00e8170e97805a2c0364e00e8160e97805a2a0364e00e8150e97805a280364e00e8140e97805a260364e00e8130e97805a240364e00e8120e97805a220364e00e8110e97805a200364e00e8100e97805a1e0364e00e80f0e97805a1c0364e00e80e0e97805a1a0364e00e80d0e97805a180364e00e80c0e97805a160364e00e80b0e97805a140364e00e80a0e97805a120364e00e8090e97805a100364e00e8080e97805a0e0364e00e8070e97805a0c0364e00e8060e97805a0a0364e00e8050e97805a080364e00e8040e97805a060364e00e8030e97805a040364e00e8020e978000d03c3a753924e5cd99de83382c30c7518fa637d82a18c00036d63e98a7e4938f1660b912682fc0a53f07445b3f030e50010e978010e07848222047a222e243c9071e2c9c3ead1b846df4cc1c294222e2b7c53f229edf4cc1d948bc1621422105e363921e3e381620c020364ea4921e6bbe6b6fa660eea59b814428008682c20)) (H7 0x10ac7a3f589a33b80620c1034243cebf210cf52adc7eb00c719a1b764f192ce4cdbeb0294fc1dda0660d18a141d0732e7c99b21ec93700c6180210341b2f00c4648709c0210321b2f00c4608709c0210301b2f00c45c8709c02102e1b2f00c4588709c02102c1b2f00c4548709c02102a1b2f00c4508709c0210281b2f00c44c8709c0210261b2f00c4488709c0210241b2f00c4448709c0210221b2f00c4408709c0210201b2f00c43c8709c02101e1b2f00c4388709c02101c1b2f00c4348709c02101a1b2f00c4308709c0210181b2f00c42c8709c0210161b2f00c4288709c0210141b2f00c4248709c0210121b2f00c4208709c0210101b2f00c41c8709c02100e1b2f00c4188709c02100c1b2f00c4148709c02100a1b2f00c4108709c0210081b2f00c40c8709c0210061b2f00c4088709c0210041b2f0001a07262cbfb265cb9b03c418010743c24111023d1123d1fac9072e6c9c3ead1b8463ad3b078a508828395be4f192ce453e522f07dbe9983852844277c7d243c7c703c418048709e3d3afcec73d4bf700c5180086c5da121e43d90867a93163dfce1c760e1c60f23d272f35b7d3307752cdc0a1941e0010d0984178c8a3c591576fa660eea59b81442840)))) ⟨⟨⟨⟨A,⟨B.1,B.2⟩⟩,⟨C,⟨E.1,F⟩⟩⟩,⟨⟨G.1,⟨G.2,H⟩⟩,⟨⟨K,L⟩,⟨M,N⟩⟩⟩⟩,⟨⟨⟨P,⟨T,U⟩⟩,⟨V,⟨(Or.imp id (Or.imp id (Or.imp id (Or.imp (fun p=>⟨(fun _=>trivial) p.1,p.2⟩) (fun p=>⟨(fun _=>trivial) p.1,p.2⟩))))) c,q⟩⟩⟩,⟨⟨s,⟨x,xW.1⟩⟩,⟨⟨xW.2,xX⟩,⟨xa,y⟩⟩⟩⟩⟩ (by decide +kernel)
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,HZ,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have B:0<=i:=ii
  have L:i+v<=1:=iv
  have C:e<=1:=eu
  have M:0<=k+i:=j1 ki
  have E:4*v-3*i<=2*k-w:=w6 so bn
  have F:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have G:16<=((2:ℤ)^l):=lh
  have H:8*((2:ℤ)^l)<=g:=upp
  have N:v<=e:=p4 ii iv vn en ve
  have O:g<=r:=gr
  have A:5*g<=4*r\/2*g<=w+r:=fd
  by_contra! hn
  have K:1+(2501)*k+(2505)*r+(-4999)*e+(-441)*w+(-2500)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)<=0:=by clear*-hn;omega
  exact J5 _E 12 (y9 6 (y9 3 (w0 0 N6 p8 j6) (w0 3 p5 H1 X7)) (y9 9 (w0 6 L8 (z4 _rJ) j0) (w0 9 H4 J2 X5))) (H7 0xcd) ⟨⟨⟨A,⟨B,C⟩⟩,⟨E,⟨F,G⟩⟩⟩,⟨⟨H,⟨K,L⟩⟩,⟨M,⟨N,O⟩⟩⟩⟩ (by decide +kernel)
 ·have N:0<=i:=ii
  have c:0<=v:=vn
  have T:i+v<=1:=iv
  have B:e<=1:=eu
  have f:0<=r:=rn
  have G:4*v-3*i<=2*k-w:=w6 so bn
  have E:r-e<=2*((r-e)/2)/\2*((r-e)/2)<=r-e:=w4 er
  have m:v<=e:=p4 ii iv vn en ve
  have C:k<=r-w/\r-w<=k:=aqa kn
  have O:g-((2:ℤ)^l*D)<=r+i:=lg
  have M:v<=0\/2<=r:=K0 ii iv vn vr
  have H:g-((2:ℤ)^l*D)<=16*((g-(2:ℤ)^l*D)/16)/\16*((g-(2:ℤ)^l*D)/16)<=g-((2:ℤ)^l*D):=by clear*-ds gd ii iv vn eu en;omega
  by_contra! hn
  have K:1+(2501)*k+(2505)*r+(-4999)*e+(-441)*w+(-2500)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)<=0:=by clear*-hn;omega
  exact J5 _E 16 (Z7 0 j6 E7 N5 L1 L2 p5 (z4 _rv) (z4 _rT) (z4 _rJ) K3 p8 X6 j0 L3 j9 J2) (H7 0x42f957e563a0af28c75a760b141029442f957e563967e3e7a0a63fd93562822df4cc0a414004245e67b97a04843001089390be441939676bca31d69d82c5040a510bf009da659f8f9e3fd93562822df4cc0a394008205e67b983e5e9b8e57181628c020224e42f9106427983f28c75a760b1410294004222e42fc0248f8f9e56b91d65239356041031b8e48f929e5b98ce650b82230c00c2a1e42f910648f8f9e56b92963fd93562822df4cc0a414004282e004265e4e997a048430010913801080990be45ba0f6433ca31d69d82c5040a510be45b9b7e3e7a0ee4e3948e433935604123001089790bf24a0f728c75a760b141021442fc926df8f9e83b938e52393560410300108979b866df98665218ce650b82230c004241e0042626121b867679b7e6198ce650b82230c000241e4418f7653193963fd9d97d4b3705dbe99814628008442d28b2f40e0860001027) ⟨⟨⟨⟨B,C.1⟩,⟨C.2,E.1⟩⟩,⟨⟨E.2,G⟩,⟨H.1,H.2⟩⟩⟩,⟨⟨⟨K,M⟩,⟨N,O⟩⟩,⟨⟨T,c⟩,⟨f,m⟩⟩⟩⟩ (by decide +kernel)
 ·have y0W:0<=(2:ℤ)^l*D\/k-r+w<=1*(2:ℤ)^l\/3*(2:ℤ)^l<=k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain⟨p,hp'⟩:=z7 ngt
    rcases lt_or_ge p 1 with pp|pp
    ·right;left;have mul:=mul_le_mul_of_nonneg_left (show p<=0 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have y0X:0<=(2:ℤ)^l*D\/k-r+w<=3*(2:ℤ)^l\/5*(2:ℤ)^l<=k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain⟨p,hp'⟩:=z7 ngt
    rcases lt_or_ge p 2 with pp|pp
    ·right;left;have mul:=mul_le_mul_of_nonneg_left (show p<=1 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have y0Y:0<=(2:ℤ)^l*D\/k-r+w<=5*(2:ℤ)^l\/7*(2:ℤ)^l<=k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain⟨p,hp'⟩:=z7 ngt
    rcases lt_or_ge p 3 with pp|pp
    ·right;left;have mul:=mul_le_mul_of_nonneg_left (show p<=2 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have y0Z:0<=(2:ℤ)^l*D\/k-r+w<=7*(2:ℤ)^l\/9*(2:ℤ)^l<=k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain⟨p,hp'⟩:=z7 ngt
    rcases lt_or_ge p 4 with pp|pp
    ·right;left;have mul:=mul_le_mul_of_nonneg_left (show p<=3 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have I7:0<=(2:ℤ)^l*D\/k-r+w<=9*(2:ℤ)^l\/11*(2:ℤ)^l<=k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain⟨p,hp'⟩:=z7 ngt
    rcases lt_or_ge p 5 with pp|pp
    ·right;left;have mul:=mul_le_mul_of_nonneg_left (show p<=4 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have y0y:0<=(2:ℤ)^l*D\/k-r+w<=11*(2:ℤ)^l\/13*(2:ℤ)^l<=k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain⟨p,hp'⟩:=z7 ngt
    rcases lt_or_ge p 6 with pp|pp
    ·right;left;have mul:=mul_le_mul_of_nonneg_left (show p<=5 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have y0z:0<=(2:ℤ)^l*D\/k-r+w<=13*(2:ℤ)^l\/15*(2:ℤ)^l<=k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain⟨p,hp'⟩:=z7 ngt
    rcases lt_or_ge p 7 with pp|pp
    ·right;left;have mul:=mul_le_mul_of_nonneg_left (show p<=6 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have y0A:0<=(2:ℤ)^l*D\/k-r+w<=15*(2:ℤ)^l\/17*(2:ℤ)^l<=k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain⟨p,hp'⟩:=z7 ngt
    rcases lt_or_ge p 8 with pp|pp
    ·right;left;have mul:=mul_le_mul_of_nonneg_left (show p<=7 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have T8:g<=8*(2:ℤ)^l\/16*(2:ℤ)^l<=g:=by
    rcases le_or_gt g (8*(2:ℤ)^l) with e0|e0
    ·exact Or.inl e0
    right
    have v75:=Int.le_of_dvd (sub_pos.mpr e0) (dvd_sub gg dvd_rfl)
    omega
  have C:0<=i:=ii
  have N:i+v<=1:=iv
  have E:e<=1:=eu
  have O:4*v-3*i<=2*k-w:=w6 so bn
  have P:0<=a:=an
  have K:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have F:16<=((2:ℤ)^l):=lh
  have Q:8*((2:ℤ)^l)<=g:=upp
  have L:w<=2*g+a-r/\2*g+a-r<=w:=aqa wm
  have M:w<=2*r+i-4*v:=wv
  have S:5*w<=4*g+4*r-2*e+5*i+2:=wp
  have G:v<=0\/a<=1/\1<=a:=X3 ii iv vn va
  have A:0<=((2:ℤ)^l*D)\/k-r+w<=9*((2:ℤ)^l)\/11*((2:ℤ)^l)<=k-r+w:=by clear*-I7 ii iv vn eu en;omega
  have B:g<=8*((2:ℤ)^l)\/16*((2:ℤ)^l)<=g:=by clear*-T8 ii iv vn eu en;omega
  by_contra! hn
  have H:1+(2501)*k+(2505)*r+(-4999)*e+(-441)*w+(-2500)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)<=0:=by clear*-hn;omega
  exact J5 _E 16 (y9 8 (y9 4 (G0 0 y0h y0i p8 j6) (y9 6 y1F (D4 6 (z4 _rJ) H1))) y0R) (H7 0x59) ⟨⟨⟨⟨A,B⟩,⟨C,E⟩⟩,⟨⟨F,(Or.imp id (fun p=>⟨p.1,(fun _=>trivial) p.2⟩)) G⟩,⟨H,K⟩⟩⟩,⟨⟨⟨L.1,L.2⟩,⟨M,N⟩⟩,⟨⟨O,P⟩,⟨Q,S⟩⟩⟩⟩ (by decide +kernel)
def dCB:Kc:=⟨2501,2505,1,-500,-2499,3002,-9999,2500,0⟩
theorem iJ5 {j l:ℕ} (lj:l+3<=j) (hl:l=3):dCB.afT 0 j l:=by
 refine⟨by decide,by decide,by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 let _E:List Int:=[r,w,e,k,i,v,g,2^l * D,2^l,(r-e)/2,0,0,a,0,0,0,g/64,0,0,0,(k-r + w)/8,0,0,0,(g-(2^l * D))/8,0,0,(k-r + w-8)/16]
 obtain⟨hp,lo,gg,dd,tt,stp,ng⟩:=Q8 ft lj
 have pd:8∣(2:ℤ)^l:=show (2:ℤ)^3∣2^l from pow_dvd_pow _ (by omega)
 have C1:2∣(2:ℤ)^l:=dvd_trans (by decide:(2:ℤ)∣8) pd
 have gd:64∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g->8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(2:ℤ)^l=8:=by rw[hl];decide
 have z7 (hn:(2:ℤ)^l*D<0):=(ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [Kc.value,dCB,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false,if_false]
  have N:0<=i:=ii
  have s:0<=v:=vn
  have L:i+v<=1:=iv
  have C:0<=e:=en
  have x:e<=1:=eu
  have U:0<=r:=rn
  have V:0<=k+i:=j1 ki
  have M:4*v-3*i<=2*k-w:=w6 so bn
  have m:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have H:8<=((2:ℤ)^l)/\((2:ℤ)^l)<=8:=w8 lh
  have T:r-e<=2*((r-e)/2)/\2*((r-e)/2)<=r-e:=w4 er
  have A:k-r+w <=-((2:ℤ)^l)\/((2:ℤ)^l)<=k-r+w\/k-r+w<=0/\0<=k-r+w:=J4 stp
  have O:0<=((2:ℤ)^l*D)\/k-r+w <=-3*((2:ℤ)^l)\/3*((2:ℤ)^l)<=k-r+w\/k-r+w<=((2:ℤ)^l)/\((2:ℤ)^l)<=k-r+w\/k-r+w <=-((2:ℤ)^l)/\-((2:ℤ)^l)<=k-r+w:=M3 mov
  have E:g<=0/\0<=g:=aqa g0
  have f:w<=r+i:=wi
  have K:0<=w \/ -w<=k:=H9 zero
  have B:v<=0\/2<=r/\w<=0:=J9 ii iv vn z3
  have Q:v<=0\/0<=w\/1-w<=k:=D1 ii iv vn z3
  have S:i+v<=0\/e<=0:=G8 ii iv vn en eu nd
  have G:r-k-w<=((2:ℤ)^l*D)\/k-r+w<=((2:ℤ)^l*D):=G1 zl
  have P:0<=((2:ℤ)^l*D)\/k-r+w-8<=2*8*((k-r+w-8)/16)/\2*8*((k-r+w-8)/16)<=k-r+w-8:=p7 z7 lh
  by_contra! hn
  have F:1+(2501)*k+(2505)*r+(1)*e+(-500)*w+(-2499)*g+(3002)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)<=0:=by clear*-hn g0;omega
  exact J5 _E 24 (y9 12 (y9 6 (y9 3 (w0 0 X4 G2 S9) (w0 3 K1 (z4 y0H) Q1)) (y9 9 (w0 6 Q6 U7 D5) (w0 9 j0 p5 p8))) (y9 18 (y9 15 (w0 12 U6 G3 K2) (w0 15 C5 L1 L2)) (y9 21 (w0 18 j9 H4 S8) (w0 21 H1 L3 j6)))) (H7 0xe8a9f27fc87f1443580830c0ec80076d93fe431967640b8322dc86b010819453b8c5146e47d904e773ddc2f865dc198287282750c02710c2311451b94b6947c66e760eead1b8305283051450f6647d904e773ddc2f075dc198286283028ac863206cdcf1e5c0e1461fdc9cb0602183c00a19273b6c9ff218c7f7364c8102e43580840c004302f18918659d9024bd0839c38ec1430c1c463d297463c199f7770660aea59b814528380021813001d153e4ff8a286c86b0106181d9002311450d97463c1ddc198285020a50001a0b8e3fb90de5d199f7770660aea59b81452804744ff8ae843580828c10c8080ea900e4ff90de43590c63fba0feb004206010008c4517463c199f7770660aea59b8145280074a28a372ccfb9c39b8145185c71fdca1b21bcee7bb833055dc2f040a50081a028467a1bd0c37cb20ec151910fc12214403a1a437f430deee4cc1428c0256228b975843580828c001db6a29dc651bf1a931924645b80840c86f1a4ab922643fa1073871d828618008644c5c73b8ca37e34ba333fc8670107180409d43009c430ac4a3721acccf372c8c7e1e5e1301062830517091ecf8d1e6cc37cb20ec151910fc1231418137f8490366e78f3633182c30c4dfe124599dbe4898f065d382e38c1e0040c13800467a1bd8c37cb20ec151910fc1221410c8080ea900e4ff90de435e12573ac01071804002b121ac80cc78f8bc14020850000a119e868f3650d986f9641d82a3221f824528807434a1b21bca9f30deee4cc1430c0256228a1b2e5c94321ac04186002b1286c86b1e0c663c7c5e0a010528000d020) ⟨⟨⟨⟨A,⟨B,C⟩⟩,⟨E.1,⟨F,G⟩⟩⟩,⟨⟨H.1,⟨H.2,K⟩⟩,⟨L,⟨M,N⟩⟩⟩⟩,⟨⟨⟨(Or.imp id (Or.imp id (Or.imp id (Or.imp (fun p=>⟨(fun _=>trivial) p.1,p.2⟩) (fun p=>⟨(fun _=>trivial) p.1,p.2⟩))))) O,⟨(Or.imp id (fun _=>trivial)) P,Q⟩⟩,⟨S,⟨T.1,T.2⟩⟩⟩,⟨⟨U,⟨V,f⟩⟩,⟨m,⟨s,x⟩⟩⟩⟩⟩ (by decide +kernel)
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,HZ,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have B:0<=i:=ii
  have C:i+v<=1:=iv
  have M:0<=k+i:=j1 ki
  have E:4*v-3*i<=2*k-w:=w6 so bn
  have F:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have G:8<=((2:ℤ)^l)/\((2:ℤ)^l)<=8:=w8 lh
  have H:8*((2:ℤ)^l)<=g:=upp
  have K:v<=e:=p4 ii iv vn en ve
  have N:g<=r:=gr
  have A:2*g<=w+r\/2*g-i<=r:=HZ
  by_contra! hn
  have L:1+(2501)*k+(2505)*r+(1)*e+(-500)*w+(-2499)*g+(3002)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)<=0:=by clear*-hn;omega
  exact J5 _E 11 (y9 5 (y9 2 (D4 0 T6 p8) (w0 2 j0 p5 H1)) (y9 8 (y9 6 (P1 Q6) Z8) (y9 9 (P1 (z4 y0H)) Z9))) (H7 0x7e53d1e0db1301c0814606f400) ⟨⟨⟨A,B⟩,⟨C,⟨E,F⟩⟩⟩,⟨⟨G.1,⟨H,K⟩⟩,⟨L,⟨M,N⟩⟩⟩⟩ (by decide +kernel)
 ·have P:0<=i:=ii
  have M:i+v<=1:=iv
  have c:e<=1:=eu
  have f:0<=r:=rn
  have B:4*v-3*i<=2*k-w:=w6 so bn
  have C:8<=((2:ℤ)^l)/\((2:ℤ)^l)<=8:=w8 lh
  have Q:r-e<=2*((r-e)/2)/\2*((r-e)/2)<=r-e:=w4 er
  have E:8*((2:ℤ)^l)<=g:=upp
  have F:v<=e:=p4 ii iv vn en ve
  have A:k<=r-w/\r-w<=k:=aqa kn
  have K:g-((2:ℤ)^l*D)<=r+i:=lg
  have N:v<=0\/2<=r:=K0 ii iv vn vr
  have G:g-((2:ℤ)^l*D)<=8*((g-(2:ℤ)^l*D)/8)/\8*((g-(2:ℤ)^l*D)/8)<=g-((2:ℤ)^l*D):=by clear*-ds gd ii iv vn eu en;omega
  by_contra! hn
  have H:1+(2501)*k+(2505)*r+(1)*e+(-500)*w+(-2499)*g+(3002)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)<=0:=by clear*-hn;omega
  exact J5 _E 17 (y9 8 (y9 4 (y9 2 P4 (D4 2 p5 Q6)) (G0 4 L8 J2 (z4 y0M) (z4 y0L))) (y9 12 (G0 8 (z4 y0H) X6 j0 K3) (y9 14 (D4 12 p8 L1) (w0 14 L2 j6 j9)))) (H7 0x124dd32e7caa31f2ccf32a0c7871411770660220a12454f2a0cdd32e7c7cb1e1c5045dc1980872849153ca833bac9db247c7bb1e1c5045dc19808828010458c96b153c81b2d0c9d330ec7973aec917020918028489cff329ad257269c792a0c0e18600a110f374cb93206cc3b29acae3024618020509c49374cb9f29ac7cb234ca831e1c5045dc198088280084c5c008484c491f5c54f2a0ceeb276c787141177066021ca1247df2a0c79f3bacc11e1c5045dc198087282c0021163) ⟨⟨⟨⟨A.1,A.2⟩,⟨B,C.1⟩⟩,⟨⟨E,F⟩,⟨G.1,G.2⟩⟩⟩,⟨⟨⟨H,K⟩,⟨M,N⟩⟩,⟨⟨P,Q.1⟩,⟨Q.2,⟨c,f⟩⟩⟩⟩⟩ (by decide +kernel)
 ·have m:0<=i:=ii
  have o:0<=v:=vn
  have L:i+v<=1:=iv
  have xb:0<=e:=en
  have s:e<=1:=eu
  have U:4*v-3*i<=2*k-w:=w6 so bn
  have Q:0<=a:=an
  have P:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have G:8<=((2:ℤ)^l)/\((2:ℤ)^l)<=8:=w8 lh
  have B:r-e<=2*((r-e)/2)/\2*((r-e)/2)<=r-e:=w4 er
  have c:k-r+w<=8*((k-r+w)/8)/\8*((k-r+w)/8)<=k-r+w:=by clear*-td ii iv vn eu en;omega
  have C:g<=8*8*(g/64)/\8*8*(g/64)<=g:=by clear*-gd ii iv vn eu en;omega
  have x:8*((2:ℤ)^l)<=g:=upp
  have S:v<=e:=p4 ii iv vn en ve
  have A:w<=2*g+a-r/\2*g+a-r<=w:=aqa wm
  have y:w<=2*r+i-4*v:=wv
  have W:5*w<=4*g+4*r-2*e+5*i+2:=wp
  have F:v<=0\/a<=1/\1<=a:=X3 ii iv vn va
  have f:0<=((2:ℤ)^l*D)\/k-r+w-8<=2*8*((k-r+w-8)/16)/\2*8*((k-r+w-8)/16)<=k-r+w-8:=p7 z7 lh
  by_contra! hn
  have N:1+(2501)*k+(2505)*r+(1)*e+(-500)*w+(-2499)*g+(3002)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)<=0:=by clear*-hn;omega
  exact J5 _E 25 (y9 12 (y9 6 (y9 3 (w0 0 M4 G9 L1) (w0 3 L2 (z4 y0C) (z4 y0F))) (y9 9 (w0 6 N7 Q6 U7) (w0 9 j0 (z4 y0H) H1))) (y9 18 (y9 15 (w0 12 Q0 J2 p5) (w0 15 Q5 (z4 y0O) (z4 y0E))) (y9 21 (w0 18 y0j p8 L3) (G0 21 j6 L8 S9 Q4)))) (H7 0x1d8c2bf293d61eeda19863a9c6e0e14a5508917e6f3fcbd49bc6050e30020ca195e6a8ed3c1c83f0f76d0cc31d4e37070c51bb6a8ed2eadcd3c0c83b1e5cb430289180106d0caf3550a99b684593d61eeda19863a9c6e0e1ca376d510cf08917e6f3a117d48f2e051230020ca18010e8b9277d893d70a99b61eeda19863a9c6e0e18a24ed513d6433c22e69bc66f381440c00832860c129e5d5987e66d973695f907e479919e0892312e65d5917e61f99b695dfe2078e30020ea182e0d878010e099e25d5987e5cd9dde41f91e646782240c7892e65d5917e61f9baff881e38c00838860b4361e4799e2543c2b4078703c61954226891de4cda56e45b9bc6051030020ca195e65758aaf40787377c0f18623cca8785680f0e6ef81e30c49daa219e113448ef378c99b028818010650c1823cca87a06efa56641f8f0e078e3175668932e6efa55ff881e30c0083e860b83a1e0043c264799e2543d03bdc83f1e1c0f1c63c4bab3449973bcff103c618010790c168743caeb253c557277c7f3333c8f31e1c1820602a1c272bac94f340c9f329bc7f3333c8f31e1c182460021b0b02c1a274aad2a71e7d120c6ec4ed341ceef20fc3ddb433097d18dc1c314579aa23ecd0740bc8b7ea4787362fe59784a1343b071251bb6a8ed23ec8ef421cdd720ec7972d0c0a2862bccaeb155ca2b1fcc787341cc333aad2a3038a180c8649caf323ecd073aad29fea478736cd29b2bbfa94cc2d47937091450010f0b8010e899277d893d647d91de8439bae41d8f0e5a1a52f772660e2c6060010710caeb1e8c8f33b4d034a4c3ddb433087d18dc1c39402436a657591e6788aae5158fe63c39a0e61981c48c060324e01434de02c32a657591e64859da68187bb686618ea71b83862848) ⟨⟨⟨⟨A.1,⟨A.2,B.1⟩⟩,⟨B.2,⟨C.1,C.2⟩⟩⟩,⟨⟨F,⟨G.1,G.2⟩⟩,⟨L,⟨N,P⟩⟩⟩⟩,⟨⟨⟨Q,⟨S,U⟩⟩,⟨W,⟨c.1,c.2⟩⟩⟩,⟨⟨f,⟨m,o⟩⟩,⟨⟨s,x⟩,⟨xb,y⟩⟩⟩⟩⟩ (by decide +kernel)
def dCC:Kc:=⟨2501,2505,-2654,-469,-2499,6551,-9999,2500,0⟩
theorem iJ6 {j l:ℕ} (lj:l+3<=j) (hl:l=3):dCC.afT 0 j l:=by
 refine⟨by decide,by decide,by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 let _E:List Int:=[r,w,e,k,i,v,g,2^l * D,2^l,(r-e)/2,0,0,a,0,0,0,g/64,0,0,0,(k-r + w)/8,0,0,0,(g-(2^l * D))/8,0,0,(k-r + w-8)/16]
 obtain⟨hp,lo,gg,dd,tt,stp,ng⟩:=Q8 ft lj
 have pd:8∣(2:ℤ)^l:=show (2:ℤ)^3∣2^l from pow_dvd_pow _ (by omega)
 have C1:2∣(2:ℤ)^l:=dvd_trans (by decide:(2:ℤ)∣8) pd
 have gd:64∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g->8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(2:ℤ)^l=8:=by rw[hl];decide
 have z7 (hn:(2:ℤ)^l*D<0):=(ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [Kc.value,dCC,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false,if_false]
  have G:0<=i:=ii
  have y:0<=v:=vn
  have T:i+v<=1:=iv
  have xc:0<=e:=en
  have Q:e<=1:=eu
  have V:0<=r:=rn
  have o:0<=k+i:=j1 ki
  have L:4*v-3*i<=2*k-w:=w6 so bn
  have q:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have F:8<=((2:ℤ)^l)/\((2:ℤ)^l)<=8:=w8 lh
  have P:r-e<=2*((r-e)/2)/\2*((r-e)/2)<=r-e:=w4 er
  have A:k-r+w <=-((2:ℤ)^l)\/((2:ℤ)^l)<=k-r+w\/k-r+w<=0/\0<=k-r+w:=J4 stp
  have N:0<=((2:ℤ)^l*D)\/k-r+w <=-3*((2:ℤ)^l)\/3*((2:ℤ)^l)<=k-r+w\/k-r+w<=((2:ℤ)^l)/\((2:ℤ)^l)<=k-r+w\/k-r+w <=-((2:ℤ)^l)/\-((2:ℤ)^l)<=k-r+w:=M3 mov
  have C:g<=0/\0<=g:=aqa g0
  have U:w<=r+i:=wi
  have M:0<=w \/ -w<=k:=H9 zero
  have K:v<=0\/2<=r/\w<=0:=J9 ii iv vn z3
  have f:v<=0\/0<=w\/1-w<=k:=D1 ii iv vn z3
  have B:i+v<=0\/e<=0:=G8 ii iv vn en eu nd
  have S:r<=0\/2<=r\/w<=0\/2<=w\/k<=1:=N4 sh
  have H:r-k-w<=((2:ℤ)^l*D)\/k-r+w<=((2:ℤ)^l*D):=G1 zl
  have O:0<=((2:ℤ)^l*D)\/k-r+w-8<=2*8*((k-r+w-8)/16)/\2*8*((k-r+w-8)/16)<=k-r+w-8:=p7 z7 lh
  by_contra! hn
  have E:1+(2501)*k+(2505)*r+(-2654)*e+(-469)*w+(-2499)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)<=0:=by clear*-hn g0;omega
  exact J5 _E 25 (y9 12 (y9 6 (y9 3 y0a (w0 3 (z4 _rY) Q6 U7)) (y9 9 (w0 6 p8 Q1 G2) (w0 9 p5 D5 U6))) (y9 18 (y9 15 (w0 12 G3 L1 L2) (w0 15 j6 N8 j0)) (y9 21 (w0 18 S8 j9 K2) (G0 21 H4 H1 S9 L3)))) (E6 10 (H7 0x20f5e40ffebda06611814a7e0910a084bd903e4fdfeb99637048a30403084f151e100620c000e207c923213c8eb04018c30e207c95723ac10f7f3871d824618008644c000c2ad8a6e2880620c02b621be100620c003e231791fe849917e3dd8fb70415c2c031ca09242c09142c7cd88ff20dcd0b270fca978570ec3b058c5058f881f1e8c81b22fc7bbf360529f8255018e50584f99446d8c3b1e6d91060618020689df103e5ff82646d173b049a0314a002190b0000f9000192701020f5e40f8f363c79807da06611814a7e0918a0874200344001c40f82326c7bfeea3308da2e760914a00030ab6085100c418061001f3604c8da2e760934062140001f2000324e02038a08f5e40f8f664279887388660918669455b1ecc9c39c89b848418200c2ad92ee3d98a2018a300a3d990379e947e4a180630c003e207c7b3206c783646d173b049a0318a0000f9000192701030) (H7 0x15a90a42780618c0f080038e67267c1124642780630cf8968e42791fe4b9e7a3edc10570b00c7282490b02450b06109e47f8fb63ebde8998500314a0b1411e8c84fcf47db820ac28018a5058515940e51198763cb82828c014324e30e67275c11a1e018a30010c8b8e2cbc99f044ab8f7f3871d82461850184a58fb60af44cc14018850a000432260056a54f8f6642780620c0f0800307b3213c7db1e0ef44cc14018a50001834a4fd8fb63c7de6198280310a080311f63ed8a6e4d7dcc9c14018a503ba003e231791fe47d8fb66f5935f73270500639412485812285802903647f8fb63ebde8998280314a0b030f4640de7a3edc10560a00c5282c76481b30ec797028418020649c000c3d991f63ed92ee4d7dcc9c14018c503ba0000a3d990363ed8f077a2660a00c528000c00f90001927012b5213c8500c31821d0800d10006109e3ed82bd133050062140056a4279a16455ce1cdc0e20cd28f664fd8fb704158280310a080300c4fd8a280fba560900c42806100005206c7db057a2660a00c428000c3d993f62890a7ee958240314a0c00f900019270101c)) ⟨⟨⟨⟨A,⟨B,C.1⟩⟩,⟨E,⟨F.1,F.2⟩⟩⟩,⟨⟨G,⟨H,K⟩⟩,⟨L,⟨M,(Or.imp id (Or.imp id (Or.imp id (Or.imp (fun p=>⟨(fun _=>trivial) p.1,p.2⟩) (fun p=>⟨(fun _=>trivial) p.1,p.2⟩))))) N⟩⟩⟩⟩,⟨⟨⟨(Or.imp id (fun _=>trivial)) O,⟨P.1,P.2⟩⟩,⟨Q,⟨S,T⟩⟩⟩,⟨⟨U,⟨V,f⟩⟩,⟨⟨o,q⟩,⟨xc,y⟩⟩⟩⟩⟩ (by decide +kernel)
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,HZ,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have B:0<=i:=ii
  have L:i+v<=1:=iv
  have C:e<=1:=eu
  have M:0<=k+i:=j1 ki
  have E:4*v-3*i<=2*k-w:=w6 so bn
  have F:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have G:8<=((2:ℤ)^l)/\((2:ℤ)^l)<=8:=w8 lh
  have H:8*((2:ℤ)^l)<=g:=upp
  have N:v<=e:=p4 ii iv vn en ve
  have O:g<=r:=gr
  have A:5*g<=4*r\/2*g<=w+r:=fd
  by_contra! hn
  have K:1+(2501)*k+(2505)*r+(-2654)*e+(-469)*w+(-2499)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)<=0:=by clear*-hn;omega
  exact J5 _E 12 (y9 6 (y9 3 (w0 0 N6 p8 j6) (w0 3 p5 H1 Q6)) (y9 9 (w0 6 L8 (z4 _rY) j0) (w0 9 H4 J2 X5))) (H7 0xcd) ⟨⟨⟨A,⟨B,C⟩⟩,⟨E,⟨F,G.1⟩⟩⟩,⟨⟨H,⟨K,L⟩⟩,⟨M,⟨N,O⟩⟩⟩⟩ (by decide +kernel)
 ·have P:0<=i:=ii
  have q:0<=v:=vn
  have V:i+v<=1:=iv
  have C:e<=1:=eu
  have s:0<=r:=rn
  have E:4*v-3*i<=2*k-w:=w6 so bn
  have F:8<=((2:ℤ)^l)/\((2:ℤ)^l)<=8:=w8 lh
  have B:r-e<=2*((r-e)/2)/\2*((r-e)/2)<=r-e:=w4 er
  have G:8*((2:ℤ)^l)<=g:=upp
  have c:v<=e:=p4 ii iv vn en ve
  have A:k<=r-w/\r-w<=k:=aqa kn
  have Q:g-((2:ℤ)^l*D)<=r+i:=lg
  have S:v<=0\/2<=r:=K0 ii iv vn vr
  have T:g-((2:ℤ)^l*D)<=8*((g-(2:ℤ)^l*D)/8)/\8*((g-(2:ℤ)^l*D)/8)<=g-((2:ℤ)^l*D):=by clear*-ds gd ii iv vn eu en;omega
  by_contra! hn
  have H:1+(2501)*k+(2505)*r+(-2654)*e+(-469)*w+(-2499)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)<=0:=by clear*-hn;omega
  exact J5 _E 18 (y9 9 (y9 4 (y9 2 P4 (D4 2 L1 L2)) (y9 6 (D4 4 j6 p5) (w0 6 Q6 L8 (z4 _rY)))) (y9 13 (G0 9 p8 X6 K3 (z4 y0M)) (y9 15 (D4 13 (z4 y0L) j0) (w0 15 J2 L3 j9)))) (H7 0x142e431b924339057c2811ee9581462939272dc9e1408f74ac0a2144e9a147e094864ad81a28c020244e9c9056e4a13ebaf3a040c30020a3184520142a1e4e9a5afe094864ad81a28c010244e9c9056e4aea969f3a040c30010b31845200c2a1e9c929696795c66af90063c3811ee9581472865f247cfcb23bc94b4b2f9d1e1c08f74ac0a4140042ac632f8fae4399297c2811ee958145280084c2c008505c0084c4c9d3f040b0860021227285c8631f7c9d7326ca3b1e0c70b020819391f7d09b2b8cd5f200c787023dd2b028e52723efb9284b93ae3cbf3a040e300109b19917cc991e64908e098a30010a078010a8999167e3f3264908e098a30000a078cbe3ef904e439f0a047ba560514a002130b0b09d3f04110860001227) ⟨⟨⟨⟨A.1,A.2⟩,⟨B.1,B.2⟩⟩,⟨⟨C,E⟩,⟨F.1,⟨G,H⟩⟩⟩⟩,⟨⟨⟨P,Q⟩,⟨S,T.1⟩⟩,⟨⟨T.2,V⟩,⟨c,⟨q,s⟩⟩⟩⟩⟩ (by decide +kernel)
 ·have O:0<=i:=ii
  have y:0<=v:=vn
  have V:i+v<=1:=iv
  have E:e<=1:=eu
  have P:4*v-3*i<=2*k-w:=w6 so bn
  have S:0<=a:=an
  have K:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have B:8<=((2:ℤ)^l)/\((2:ℤ)^l)<=8:=w8 lh
  have M:r-e<=2*((r-e)/2)/\2*((r-e)/2)<=r-e:=w4 er
  have q:k-r+w<=8*((k-r+w)/8)/\8*((k-r+w)/8)<=k-r+w:=by clear*-td ii iv vn eu en;omega
  have L:g<=8*8*(g/64)/\8*8*(g/64)<=g:=by clear*-gd ii iv vn eu en;omega
  have T:8*((2:ℤ)^l)<=g:=upp
  have s:v<=e:=p4 ii iv vn en ve
  have F:w<=2*g+a-r/\2*g+a-r<=w:=aqa wm
  have m:w<=2*r+i-4*v:=wv
  have U:5*w<=4*g+4*r-2*e+5*i+2:=wp
  have A:v<=0\/a<=1/\1<=a:=X3 ii iv vn va
  have Q:0<=((2:ℤ)^l*D)\/k-r+w-8<=2*8*((k-r+w-8)/16)/\2*8*((k-r+w-8)/16)<=k-r+w-8:=p7 z7 lh
  by_contra! hn
  have H:1+(2501)*k+(2505)*r+(-2654)*e+(-469)*w+(-2499)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)<=0:=by clear*-hn;omega
  exact J5 _E 24 (y9 12 (y9 6 (y9 3 (w0 0 N7 Q6 U7) (w0 3 j6 M4 G9)) (y9 9 (w0 6 (z4 _rY) H1 (z4 y0C)) (w0 9 (z4 y0F) L1 L2))) (y9 18 (y9 15 (w0 12 p8 p5 y0j) (w0 15 Q0 L8 Q5)) (y9 21 (w0 18 j0 Q4 (z4 y0O)) (w0 21 (z4 y0E) J2 L3)))) (H7 0x2ecc65b2d2c9231e4d2ef268fc47c2f09ce219834828bb3196cdef248c7934bacc474b9c8cbea71b85735c6e1324a0041a432ebec11e4ceff268fc47c2f09ce2198346292e32ecc78f226c7932fbcdef3becc4722fc7d7263c8eb018d18010650c8a3b04b4b3bfc9a3f11f0bc27388660d18a228cbb31e3c89b2fbcdef3becc4722fc7d742bc8eb018c18010650c002ebc52f2bde0d158c11146211cb4b42ac9a38345630446188a3b050a7311c9e31f5d0af232f0d83b0e9030020c2180042396970694e677b934657d82238c6f792ae68932e779988e3eb995e089030020f2182e0e878a5e5a595ee4ab93be2b182230c054384e46b95ee5db93e653794e65a595f643383248c0043616058344e004322696fa5b665382818c5d791ae32d95eef49a27e35d8cc1df2737068e5175f608f268559346689f8d7633077c9cdc1a3945d7d823c9a14e62391ee3eb95f6465ce219834918010610cbaf14bcaf724bcd133f9c82f158cf0b0349180c86c9cbaf235c6b72bdcd13328fc6bb1983be4e6e0d1ca0021a170021813228c8d71adcb4b2bdcd13f1aec660ef939b8347280000a196f016185314bded2d2caf724cfc47c2f09ce21983462838) ⟨⟨⟨⟨A,⟨B.1,B.2⟩⟩,⟨E,⟨F.1,F.2⟩⟩⟩,⟨⟨H,⟨K,L.1⟩⟩,⟨L.2,⟨M.1,M.2⟩⟩⟩⟩,⟨⟨⟨O,⟨P,Q⟩⟩,⟨S,⟨T,U⟩⟩⟩,⟨⟨V,⟨m,q.1⟩⟩,⟨q.2,⟨s,y⟩⟩⟩⟩⟩ (by decide +kernel)
def dCF:Kc:=⟨2501,2504,-4999,-472,-2499,6551,-9999,2500,7029⟩
theorem iJ9 {j l:ℕ} (lj:l+3<=j) (hl:l=6):dCF.afT 0 j l:=by
 refine⟨by decide,by decide,by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 let _E:List Int:=[r,w,e,k,i,v,g,2^l * D,2^l,(r-e)/2,0,0,a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,g/512,0,(k-r + w)/64,0,0,(k-r + w-64)/128,0,0,(g-(2^l * D))/64]
 obtain⟨hp,lo,gg,dd,tt,stp,ng⟩:=Q8 ft lj
 have pd:64∣(2:ℤ)^l:=show (2:ℤ)^6∣2^l from pow_dvd_pow _ (by omega)
 have C1:2∣(2:ℤ)^l:=dvd_trans (by decide:(2:ℤ)∣64) pd
 have gd:512∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g->8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(2:ℤ)^l=64:=by rw[hl];decide
 have z7 (hn:(2:ℤ)^l*D<0):=(ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [Kc.value,dCF,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false,if_false]
  have G:0<=i:=ii
  have m:0<=v:=vn
  have f:i+v<=1:=iv
  have O:e<=1:=eu
  have T:0<=r:=rn
  have y:0<=k+i:=j1 ki
  have L:4*v-3*i<=2*k-w:=w6 so bn
  have xa:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have F:64<=((2:ℤ)^l)/\((2:ℤ)^l)<=64:=w8 lh
  have M:r-e<=2*((r-e)/2)/\2*((r-e)/2)<=r-e:=w4 er
  have A:k-r+w <=-((2:ℤ)^l)\/((2:ℤ)^l)<=k-r+w\/k-r+w<=0/\0<=k-r+w:=J4 stp
  have S:0<=((2:ℤ)^l*D)\/k-r+w <=-3*((2:ℤ)^l)\/3*((2:ℤ)^l)<=k-r+w\/k-r+w<=((2:ℤ)^l)/\((2:ℤ)^l)<=k-r+w\/k-r+w <=-((2:ℤ)^l)/\-((2:ℤ)^l)<=k-r+w:=M3 mov
  have C:g<=0/\0<=g:=aqa g0
  have W:w<=r+i:=wi
  have N:0<=w \/ -w<=k:=H9 zero
  have Q:v<=0\/2<=r/\w<=0:=J9 ii iv vn z3
  have s:v<=0\/0<=w\/1-w<=k:=D1 ii iv vn z3
  have B:i+v<=0\/e<=0:=G8 ii iv vn en eu nd
  have V:r<=0\/2<=r\/w<=0\/2<=w\/k<=1:=N4 sh
  have H:r-k-w<=((2:ℤ)^l*D)\/k-r+w<=((2:ℤ)^l*D):=G1 zl
  have c:0<=((2:ℤ)^l*D)\/k-r+w-64<=2*64*((k-r+w-64)/128)/\2*64*((k-r+w-64)/128)<=k-r+w-64:=p7 z7 lh
  by_contra! hn
  have E:1+(2501)*k+(2504)*r+(-4999)*e+(-472)*w+(-2499)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)+(7029)*0<=0:=by clear*-hn g0;omega
  exact J5 _E 24 (y9 12 (y9 6 (y9 3 y0a (w0 3 (z4 y2C) M5 (z4 y0b))) (y9 9 (w0 6 p8 Q1 p5) (w0 9 L1 L2 D5))) (y9 18 (y9 15 (w0 12 j6 G2 U6) (w0 15 j9 N8 S8)) (y9 21 (w0 18 G3 j0 L3) (w0 21 K2 H1 H4)))) (E6 18 (H7 0x2ef953e2a980618c300d250c55300c41800182a9eab79c660b00c32800183c90b1f1e062b058061941a0162187a7242cbff1f1e062b0580629400432160f2801309217aade71982c030ca0000d90001827011411e2c80b154cc439c433040a32823c58fd64af8f4e455ce1cdc2430c1a01624718f16ce9217ba0529f8215018a50010c8583ca000bf64858f0656c82198200310a0000d900018270102c) (H7 0x5df2148d300c318601b088d300c418001c859908608b83234c03186086c3968e46991fe368f8f0315c38031ca0454380444381846991fe3e38f7779c661500c52838504877234c6d1f1e062b0a8062941c2da511afa0a8630210c138c42cc8eb0440b80628c004302e38caf210c1125e3dfce1c7608186150615663e382bce33058062142a0010c098003078f8e3c7de51982c030ca0d25de06558f1e018830132004341e1bd51f1c78fbca330580621400432160f4800f88c5e62591ffec9516018c30442004341e08a8700888713091fe3e38f7779c660b00c42838974877c347c7818ac1601885070ec9896be81618c080324e0296fe3e382bce330580621400430160001b2000304e02041e2c80bfd7b40cc270294fc102141078b1c0ff5ccb1b82041834183d390b7088d300c518001c3c59706469958608031861c3c5925e561821efe70e3b040c30010c0980018683e03c780620c04c8010d0791c63c58f4e42ee814a7e08540629400432160f480018683f6478f00c4182210021a0f04543804443817ec8ff20dc95f1eef044e1700c5283817ec877c37cd814a7e0854062141c3b2341959e3cd9605c518100649df0f165bf822b6410cc10018a50010c0580006c8000c13808160bbe46990a018630c1e42de5b38737038630682ef91a690030c6183c85b4801863068000c1e9c8d32b0d0100c5180002d437aa80fbc560800c328008642c049002611f1c15e71982c030ca0000d9000182702d48e31e2d9d1e3f740a53f042a0314a002190b01240017ec115b208660800c328000364000609c2c0101c)) ⟨⟨⟨⟨A,⟨B,C.1⟩⟩,⟨E,⟨F.1,F.2⟩⟩⟩,⟨⟨G,⟨H,L⟩⟩,⟨M.1,⟨M.2,N⟩⟩⟩⟩,⟨⟨⟨O,⟨Q,(Or.imp id (Or.imp id (Or.imp id (Or.imp (fun p=>⟨(fun _=>trivial) p.1,p.2⟩) (fun p=>⟨(fun _=>trivial) p.1,p.2⟩))))) S⟩⟩,⟨T,⟨V,W⟩⟩⟩,⟨⟨(Or.imp id (fun _=>trivial)) c,⟨f,m⟩⟩,⟨s,⟨xa,y⟩⟩⟩⟩⟩ (by decide +kernel)
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,HZ,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have B:0<=i:=ii
  have C:i+v<=1:=iv
  have M:0<=k+i:=j1 ki
  have E:4*v-3*i<=2*k-w:=w6 so bn
  have F:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have G:64<=((2:ℤ)^l)/\((2:ℤ)^l)<=64:=w8 lh
  have H:8*((2:ℤ)^l)<=g:=upp
  have K:v<=e:=p4 ii iv vn en ve
  have N:g<=r:=gr
  have A:5*g<=4*r\/2*g<=w+r:=fd
  by_contra! hn
  have L:1+(2501)*k+(2504)*r+(-4999)*e+(-472)*w+(-2499)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)+(7029)*e<=0:=by clear*-hn;omega
  exact J5 _E 11 (y9 5 y01 (y9 8 (y9 6 (P1 M5) Z8) (y9 9 (P1 (z4 y02)) Z9))) (H7 0x85) ⟨⟨⟨A,B⟩,⟨C,⟨E,F⟩⟩⟩,⟨⟨G.1,⟨H,K⟩⟩,⟨L,⟨M,N⟩⟩⟩⟩ (by decide +kernel)
 ·have K:0<=i:=ii
  have M:i+v<=1:=iv
  have W:e<=1:=eu
  have c:0<=r:=rn
  have E:4*v-3*i<=2*k-w:=w6 so bn
  have F:64<=((2:ℤ)^l)/\((2:ℤ)^l)<=64:=w8 lh
  have N:r-e<=2*((r-e)/2)/\2*((r-e)/2)<=r-e:=w4 er
  have G:8*((2:ℤ)^l)<=g:=upp
  have A:v<=e:=p4 ii iv vn en ve
  have B:k<=r-w/\r-w<=k:=aqa kn
  have L:g-((2:ℤ)^l*D)<=r+i:=lg
  have C:v<=0\/2<=r:=K0 ii iv vn vr
  have V:g-((2:ℤ)^l*D)<=64*((g-(2:ℤ)^l*D)/64)/\64*((g-(2:ℤ)^l*D)/64)<=g-((2:ℤ)^l*D):=by clear*-ds gd ii iv vn eu en;omega
  by_contra! hn
  have H:1+(2501)*k+(2504)*r+(-4999)*e+(-472)*w+(-2499)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)+(7029)*e<=0:=by clear*-hn;omega
  exact J5 _E 17 (y9 8 (_FH 0 J2 E7 N5 K3 p5 M5 L8 (z4 y02)) (y9 12 (G0 8 p8 X6 j0 L1) (y9 14 (D4 12 L2 (z4 (_l (_s S3 X1) (_m 64 y1q)))) y0S))) (H7 0x11de4e797162b3e9a3fd80fef158106282d159d2fb283cf0f1f2c7fb01fde2b020e505a2b3967e463a5ee50794363fd80fef158108280084a6c2d159ccf72efc9d7291f4d01c718010449ce83714e6b2eec98f1fcc0c186006140f2abc8ef4bcc0f0c6002132723bc2d1e4cbbbd347fb01fde2b020c5001090b80108899be65dd85a3cfe9a3fd80fef158106280c) ⟨⟨⟨⟨A,B.1⟩,⟨B.2,C⟩⟩,⟨⟨E,F.1⟩,⟨G,H⟩⟩⟩,⟨⟨⟨K,L⟩,⟨M,N.1⟩⟩,⟨⟨N.2,V.1⟩,⟨V.2,⟨W,c⟩⟩⟩⟩⟩ (by decide +kernel)
 ·have M:0<=i:=ii
  have V:i+v<=1:=iv
  have m:0<=e:=en
  have o:e<=1:=eu
  have P:4*v-3*i<=2*k-w:=w6 so bn
  have Q:0<=a:=an
  have G:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have A:64<=((2:ℤ)^l)/\((2:ℤ)^l)<=64:=w8 lh
  have W:r-e<=2*((r-e)/2)/\2*((r-e)/2)<=r-e:=w4 er
  have U:k-r+w<=64*((k-r+w)/64)/\64*((k-r+w)/64)<=k-r+w:=by clear*-td ii iv vn eu en;omega
  have N:g<=8*64*(g/512)/\8*64*(g/512)<=g:=by clear*-gd ii iv vn eu en;omega
  have c:8*((2:ℤ)^l)<=g:=upp
  have B:v<=e:=p4 ii iv vn en ve
  have H:w<=2*g+a-r/\2*g+a-r<=w:=aqa wm
  have S:w<=2*r+i-4*v:=wv
  have f:5*w<=4*g+4*r-2*e+5*i+2:=wp
  have K:v<=0\/a<=1/\1<=a:=X3 ii iv vn va
  have O:0<=((2:ℤ)^l*D)\/k-r+w-64<=2*64*((k-r+w-64)/128)/\2*64*((k-r+w-64)/128)<=k-r+w-64:=p7 z7 lh
  by_contra! hn
  have C:1+(2501)*k+(2504)*r+(-4999)*e+(-472)*w+(-2499)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)+(7029)*e<=0:=by clear*-hn;omega
  exact J5 _E 24 (y9 12 (y9 6 (y9 3 (w0 0 M5 (z4 y0b) J2) (w0 3 (z4 y02) H1 M4)) (y9 9 (w0 6 G9 N7 p8) (w0 9 (z4 y1i) (z4 y1j) y0k))) (y9 18 (y9 15 (w0 12 p5 Q0 Q4) (w0 15 y0l (z4 y1h) j0)) (y9 21 (w0 18 L1 L2 L8) (w0 21 Q5 S9 j6)))) (H7 0x284b37248c84f21ad31726ce59d7a33077538dc184145097de73d9e2e491a6265e1a61e621f585615ea74ec2049400834f650a616425909e435a1764d9cb3af4660eea71b830828a142fc84b2fbce7b3c5d0b72f0e4128ecbeb00cb1801065eca1222c86b212cb3742ec9b39675e8cc1dd4e370610514244590d64259e2e85b9787209e26621e1b07610286004197b0708132cdca03297e0d30bc7ff054718558689c008644d3074c0cdeb03c3188131f9c84b2cdc84f21aca034bfe59f949b8335e8cc16494014331e02c310640990963d1966e50194be73dcb3af4660eea71b8308282c) ⟨⟨⟨⟨A.1,⟨A.2,B⟩⟩,⟨C,⟨G,H.1⟩⟩⟩,⟨⟨H.2,⟨K,M⟩⟩,⟨N.1,⟨N.2,O⟩⟩⟩⟩,⟨⟨⟨P,⟨Q,S⟩⟩,⟨U.1,⟨U.2,V⟩⟩⟩,⟨⟨W.1,⟨W.2,c⟩⟩,⟨f,⟨m,o⟩⟩⟩⟩⟩ (by decide +kernel)
def dCM:Kc:=⟨2133,10004,-9999,2132,-9999,10002,-9999,10000,10001⟩
theorem iKg {j l:ℕ} (lj:l+3<=j) (hl:l=6):dCM.afT 1135 j l:=by
 refine⟨by decide,by decide,by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 let _E:List Int:=[r,w,e,k,i,v,g,2^l * D,2^l,(r-e)/2,cash,0,a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,g/512,0,(k-r + w)/64,0,0,(k-r + w-64)/128,0,0,(g-(2^l * D))/64]
 obtain⟨hp,lo,gg,dd,tt,stp,ng⟩:=Q8 ft lj
 have pd:64∣(2:ℤ)^l:=show (2:ℤ)^6∣2^l from pow_dvd_pow _ (by omega)
 have C1:2∣(2:ℤ)^l:=dvd_trans (by decide:(2:ℤ)∣64) pd
 have gd:512∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g->8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(2:ℤ)^l=64:=by rw[hl];decide
 have z7 (hn:(2:ℤ)^l*D<0):=(ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [Kc.value,dCM,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false,if_false]
  have N:0<=i:=ii
  have q:0<=v:=vn
  have S:i+v<=1:=iv
  have T:e<=1:=eu
  have K:0<=r:=rn
  have c:0<=k+i:=j1 ki
  have L:4*v-3*i<=2*k-w:=w6 so bn
  have V:8*k-4*w-34-31*i<=cash:=floor
  have F:0<=cash:=pos
  have s:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have M:64<=((2:ℤ)^l)/\((2:ℤ)^l)<=64:=w8 lh
  have O:r-e<=2*((r-e)/2)/\2*((r-e)/2)<=r-e:=w4 er
  have A:k-r+w <=-((2:ℤ)^l)\/((2:ℤ)^l)<=k-r+w\/k-r+w<=0/\0<=k-r+w:=J4 stp
  have C:g<=0/\0<=g:=aqa g0
  have W:w<=r+i:=wi
  have H:0<=w \/ -w<=k:=H9 zero
  have P:v<=0\/2<=r/\w<=0:=J9 ii iv vn z3
  have f:v<=0\/0<=w\/1-w<=k:=D1 ii iv vn z3
  have B:i+v<=0\/e<=0:=G8 ii iv vn en eu nd
  have G:r-k-w<=((2:ℤ)^l*D)\/k-r+w<=((2:ℤ)^l*D):=G1 zl
  have U:0<=((2:ℤ)^l*D)\/k-r+w-64<=2*64*((k-r+w-64)/128)/\2*64*((k-r+w-64)/128)<=k-r+w-64:=p7 z7 lh
  by_contra! hn
  have E:1+(2133)*k+(10004)*r+(-9999)*e+(2132)*w+(-9999)*g+(10002)*i+(-9999)*v+(10000)*((2:ℤ)^l*D)+(10001)*0+(1135)*cash<=0:=by clear*-hn g0;omega
  exact J5 _E 24 (y9 12 (y9 6 (y9 3 y0a (w0 3 (z4 y2F) j7 Q1)) (y9 9 (w0 6 D5 j9 p5) (w0 9 M5 (z4 y0b) p8))) (y9 18 (y9 15 (w0 12 L1 L2 G2) (w0 15 j0 j6 G3)) (y9 21 (w0 18 J6 S8 H4) (w0 21 K2 L3 H1)))) (H7 0x261fdcb9334fa00628cc0d4585acbad04f07883000c08fee4e5995e38811d4bcfc0a294c08fee6579bee407bf9c38ec1030c2a3023fb95663ff8e204752f3f028a50a80018e947ff22ac08ea5e7e0510a0e20682aec7ff3e4aabea587e0d02062814d0020127fa09072aec7ff24dcaabea587e0d0208289bf9949d018318100609c0003f4000609c04ce7a15ce3dfce1c7608106303dbc525af53549613d1f089e0f10a0031524fc9076b4cff2b9c7bf9c38ec1038cb68ffe3dbb3257393960b0c30200c138008ee8257cf99c018a3029a0023a49fe8257c90724de700638c4df8fff32b32573900e0b0c30200c1380007e8000c138080c261fdcb9334fb00628c63a5246fb00620c1c041f8c7b722ccedf246c56b00c71800303dbc4a5af53549614d1f089e0f10a0032689c48811d4bcfc0a214471cca459906ed692362b580638c006499625430c807ea6a92c2950d80c5280003f4000609c0405130fee5c95be78d8118fc37030a518e94adf3c6c08c7e1b81842838c9a0adf9c78d8118fc37030a501fa000304e026723cd8fee4819157387e8611146303db95be3f796bd4d52584f47c22783c52800c547b72b7c7832b9c7bf90d47e0ff5b9b82062800477412be56f93f65559907387686181c603f4000609c0406044) ⟨⟨⟨⟨A,⟨B,C.1⟩⟩,⟨E,⟨F,G⟩⟩⟩,⟨⟨H,⟨K,L⟩⟩,⟨M.1,⟨M.2,N⟩⟩⟩⟩,⟨⟨⟨O.1,⟨O.2,P⟩⟩,⟨S,⟨T,(Or.imp id (fun _=>trivial)) U⟩⟩⟩,⟨⟨V,⟨W,c⟩⟩,⟨f,⟨q,s⟩⟩⟩⟩⟩ (by decide +kernel)
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,HZ,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have S:0<=i:=ii
  have L:0<=v:=vn
  have B:i+v<=1:=iv
  have M:0<=e:=en
  have N:0<=k+i:=j1 ki
  have O:4*v-3*i<=2*k-w:=w6 so bn
  have C:8*k-4*w-34-31*i<=cash:=floor
  have E:0<=cash:=pos
  have F:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have G:64<=((2:ℤ)^l)/\((2:ℤ)^l)<=64:=w8 lh
  have H:8*((2:ℤ)^l)<=g:=upp
  have P:v<=e:=p4 ii iv vn en ve
  have Q:g<=r:=gr
  have A:5*g<=4*r\/2*g<=w+r:=fd
  by_contra! hn
  have K:1+(2133)*k+(10004)*r+(-9999)*e+(2132)*w+(-9999)*g+(10002)*i+(-9999)*v+(10000)*((2:ℤ)^l*D)+(10001)*e+(1135)*cash<=0:=by clear*-hn;omega
  exact J5 _E 14 (y9 7 (y9 3 (w0 0 N6 j0 J6) (G0 3 j7 H1 M5 L8)) (y9 10 (w0 7 (z4 y1e) L3 S9) (G0 10 H4 p5 J2 X5))) (H7 0x2f9094837433d31feb23066e684960b14afe50cb20dcdfb267d0c701c61800) ⟨⟨⟨A,⟨B,C⟩⟩,⟨⟨E,F⟩,⟨G.1,H⟩⟩⟩,⟨⟨K,⟨L,M⟩⟩,⟨⟨N,O⟩,⟨P,Q⟩⟩⟩⟩ (by decide +kernel)
 ·have L:0<=i:=ii
  have U:i+v<=1:=iv
  have W:e<=1:=eu
  have c:0<=r:=rn
  have E:4*v-3*i<=2*k-w:=w6 so bn
  have F:0<=cash:=pos
  have G:64<=((2:ℤ)^l)/\((2:ℤ)^l)<=64:=w8 lh
  have P:r-e<=2*((r-e)/2)/\2*((r-e)/2)<=r-e:=w4 er
  have H:8*((2:ℤ)^l)<=g:=upp
  have B:v<=e:=p4 ii iv vn en ve
  have C:k<=r-w/\r-w<=k:=aqa kn
  have M:g-((2:ℤ)^l*D)<=r+i:=lg
  have A:v<=0\/2<=r:=K0 ii iv vn vr
  have V:g-((2:ℤ)^l*D)<=64*((g-(2:ℤ)^l*D)/64)/\64*((g-(2:ℤ)^l*D)/64)<=g-((2:ℤ)^l*D):=by clear*-ds gd ii iv vn eu en;omega
  by_contra! hn
  have K:1+(2133)*k+(10004)*r+(-9999)*e+(2132)*w+(-9999)*g+(10002)*i+(-9999)*v+(10000)*((2:ℤ)^l*D)+(10001)*e+(1135)*cash<=0:=by clear*-hn;omega
  exact J5 _E 17 (y9 8 (_FH 0 K3 J2 N5 p5 j7 M5 L8 (z4 y1e)) (y9 12 (G0 8 p8 X6 L1 L2) (y9 14 (D4 12 j0 (z4 (_l (_s S3 X1) (_m 64 y1q)))) y0S))) (H7 0x3c1949718b8b245dfd1fec5038063945259d2fea64e7878f963fd8a0700c728a4b0b53233feca2f2fcc7d7283ca1b275c7fb01cb18008466ce83714e6b28bc7c31fcc0b186006140f2abc78339fc0f0c600213271e0ca4b3a49171e4ca2f1fec503806394004242e0042226451945e5259d23cf922e3fd8a0700c72800) ⟨⟨⟨⟨A,B⟩,⟨C.2,E⟩⟩,⟨⟨F,G.1⟩,⟨H,K⟩⟩⟩,⟨⟨⟨L,M⟩,⟨P.1,P.2⟩⟩,⟨⟨U,V.1⟩,⟨V.2,⟨W,c⟩⟩⟩⟩⟩ (by decide +kernel)
 ·have L:0<=i:=ii
  have U:0<=v:=vn
  have M:i+v<=1:=iv
  have V:0<=e:=en
  have q:e<=1:=eu
  have N:4*v-3*i<=2*k-w:=w6 so bn
  have W:8*k-4*w-34-31*i<=cash:=floor
  have O:0<=cash:=pos
  have F:0<=a:=an
  have G:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have C:64<=((2:ℤ)^l)/\((2:ℤ)^l)<=64:=w8 lh
  have c:r-e<=2*((r-e)/2)/\2*((r-e)/2)<=r-e:=w4 er
  have P:k-r+w<=64*((k-r+w)/64)/\64*((k-r+w)/64)<=k-r+w:=by clear*-td ii iv vn eu en;omega
  have f:g<=8*64*(g/512)/\8*64*(g/512)<=g:=by clear*-gd ii iv vn eu en;omega
  have m:8*((2:ℤ)^l)<=g:=upp
  have o:v<=e:=p4 ii iv vn en ve
  have H:w<=2*g+a-r/\2*g+a-r<=w:=aqa wm
  have Q:w<=2*r+i-4*v:=wv
  have S:5*w<=4*g+4*r-2*e+5*i+2:=wp
  have B:0<=((2:ℤ)^l*D)\/k-r+w-64<=2*64*((k-r+w-64)/128)/\2*64*((k-r+w-64)/128)<=k-r+w-64:=p7 z7 lh
  by_contra! hn
  have E:1+(2133)*k+(10004)*r+(-9999)*e+(2132)*w+(-9999)*g+(10002)*i+(-9999)*v+(10000)*((2:ℤ)^l*D)+(10001)*e+(1135)*cash<=0:=by clear*-hn;omega
  exact J5 _E 25 (y9 12 (y9 6 (y9 3 (w0 0 y0k M5 (z4 y0b)) (w0 3 (z4 y1e) Q0 H1)) (y9 9 (w0 6 G9 p8 j0) (w0 9 p5 j7 y0l))) (y9 18 (y9 15 (w0 12 (z4 y1h) Q4 Q5) (w0 15 L3 S9 J6)) (y9 21 (w0 18 L1 L2 (z4 y1i)) (G0 21 (z4 y1j) L8 J2 j6)))) (H7 0x2ecc96f21fca27345cba74d2cc4f236d0d3310f430cc1d8fe9d824b28bb321fcce3436cba7435e414d1d3434cfcb873c7ec546e113060041b7b2ecc96f21fcce3436cb7f435c9f330bcaff4cecb873c7e374cc2268c2ac344e99ba6664bb81618c46b92de43f944e4bd9a2e68192e699791b63cdded276093406594014351e02c330667391ae4b7944e68b9a0646da1a6685a657a31370be8719838a2800) ⟨⟨⟨⟨B,⟨C.1,C.2⟩⟩,⟨E,⟨F,G⟩⟩⟩,⟨⟨H.2,⟨L,M⟩⟩,⟨N,⟨O,P.1⟩⟩⟩⟩,⟨⟨⟨P.2,⟨Q,S⟩⟩,⟨U,⟨V,W⟩⟩⟩,⟨⟨c.1,⟨c.2,f.1⟩⟩,⟨⟨f.2,m⟩,⟨o,q⟩⟩⟩⟩⟩ (by decide +kernel)
def dCI:Kc:=⟨2135,10011,-9997,2132,-9997,10005,2,9999,10000⟩
theorem iKc {j l:ℕ} (lj:l+3<=j) (hl:l=6):dCI.afT 1136 j l:=by
 refine⟨by decide,by decide,by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 let _E:List Int:=[r,w,e,k,i,v,g,2^l * D,2^l,(r-e)/2,cash,0,a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,g/512,0,(k-r + w)/64,0,0,(k-r + w-64)/128]
 obtain⟨hp,lo,gg,dd,tt,stp,ng⟩:=Q8 ft lj
 have pd:64∣(2:ℤ)^l:=show (2:ℤ)^6∣2^l from pow_dvd_pow _ (by omega)
 have C1:2∣(2:ℤ)^l:=dvd_trans (by decide:(2:ℤ)∣64) pd
 have gd:512∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g->8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(2:ℤ)^l=64:=by rw[hl];decide
 have z7 (hn:(2:ℤ)^l*D<0):=(ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [Kc.value,dCI,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false,if_false]
  have S:0<=i:=ii
  have C:0<=v:=vn
  have o:i+v<=1:=iv
  have Q:e<=1:=eu
  have H:0<=r:=rn
  have N:0<=k+i:=j1 ki
  have U:8*k-4*w-34-31*i<=cash:=floor
  have L:0<=cash:=pos
  have f:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have O:64<=((2:ℤ)^l)/\((2:ℤ)^l)<=64:=w8 lh
  have M:r-e<=2*((r-e)/2)/\2*((r-e)/2)<=r-e:=w4 er
  have A:k-r+w <=-((2:ℤ)^l)\/((2:ℤ)^l)<=k-r+w\/k-r+w<=0/\0<=k-r+w:=J4 stp
  have E:g<=0/\0<=g:=aqa g0
  have T:w<=r+i:=wi
  have F:0<=w \/ -w<=k:=H9 zero
  have B:i+v<=0\/e<=0:=G8 ii iv vn en eu nd
  have K:r-k-w<=((2:ℤ)^l*D)\/k-r+w<=((2:ℤ)^l*D):=G1 zl
  have V:0<=((2:ℤ)^l*D)\/k-r+w-64<=2*64*((k-r+w-64)/128)/\2*64*((k-r+w-64)/128)<=k-r+w-64:=p7 z7 lh
  by_contra! hn
  have G:1+(2135)*k+(10011)*r+(-9997)*e+(2132)*w+(-9997)*g+(10005)*i+(2)*v+(9999)*((2:ℤ)^l*D)+(10000)*0+(1136)*cash<=0:=by clear*-hn g0;omega
  exact J5 _E 21 (y9 10 (y9 5 (y9 2 (D4 0 X4 C5) (w0 2 L3 K1 D5)) (y9 7 (D4 5 (z4 y2y) j9) (w0 7 Q1 j7 L1))) (y9 15 (y9 12 (D4 10 L2 H4) (w0 12 M5 (z4 y0b) j6)) (y9 18 (w0 15 p8 S8 J6) (w0 18 G3 H1 j0)))) (H7 0xb9e29a363c780a20d10b03144c8df14dc29014618151002216067918a2646f92563f1852029031836487935ebe80820c0802a4e0002020002a4e025c237c8db214b031fdc05186b829d8fde3c79bff3889d847aab08e1014a002e11be5819e4649595b64019c0e3fb80a48c60d940e5e591be567921e3cd8fee0a1030200a93801108df2c0c51314dc29014618151002211be5819e4628992563f18520290318365e5906e46f90864878f066fd81c40c0802a4e0002020002a4e0202173c51e6c78f01441ae11b64879a3e595c2380c051c6002e0a76809bff3889d847aab08e0b10a002278a3cd8f1e1480a28c5e5906e4ff921e4d795b6401965708e03014a18008829d935e809bff3889d847aab08e0b14a00010100015270101cb9e29a3648580a20d106cf210c8df242c290146181010001527012e11be373957e4219216028c344237c6cf210c90b0a4051860404000549c0404048) ⟨⟨⟨⟨A,B⟩,⟨C,⟨E.1,F⟩⟩⟩,⟨⟨G,H⟩,⟨K,⟨L,M.1⟩⟩⟩⟩,⟨⟨⟨M.2,N⟩,⟨O.1,⟨O.2,Q⟩⟩⟩,⟨⟨S,⟨T,U⟩⟩,⟨(Or.imp id (fun _=>trivial)) V,⟨f,o⟩⟩⟩⟩⟩ (by decide +kernel)
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,HZ,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have L:0<=i:=ii
  have B:0<=v:=vn
  have M:i+v<=1:=iv
  have C:0<=e:=en
  have N:0<=k+i:=j1 ki
  have O:4*v-3*i<=2*k-w:=w6 so bn
  have P:8*k-4*w-34-31*i<=cash:=floor
  have E:0<=cash:=pos
  have F:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have G:64<=((2:ℤ)^l)/\((2:ℤ)^l)<=64:=w8 lh
  have H:8*((2:ℤ)^l)<=g:=upp
  have Q:g<=r:=gr
  have A:5*g<=4*r\/2*g<=w+r:=fd
  by_contra! hn
  have K:1+(2135)*k+(10011)*r+(-9997)*e+(2132)*w+(-9997)*g+(10005)*i+(2)*v+(9999)*((2:ℤ)^l*D)+(10000)*e+(1136)*cash<=0:=by clear*-hn;omega
  exact J5 _E 14 (y9 7 (y9 3 (w0 0 N6 L3 S9) (G0 3 j7 H1 M5 L8)) (y9 10 (y9 8 (P1 (z4 y09)) Z3) (G0 10 H4 p5 J6 X5))) (H7 0x426f9212c254d4e158cc1628c84ff2667933e9a7c299983051800) ⟨⟨⟨A,⟨B,C⟩⟩,⟨⟨E,F⟩,⟨G.1,H⟩⟩⟩,⟨⟨K,⟨L,M⟩⟩,⟨⟨N,O⟩,⟨P,Q⟩⟩⟩⟩ (by decide +kernel)
 ·have A:0<=i:=ii
  have B:0<=v:=vn
  have C:0<=e:=en
  have E:0<=r:=rn
  have F:0<=k+i:=j1 ki
  have G:0<=cash:=pos
  have H:64<=((2:ℤ)^l)/\((2:ℤ)^l)<=64:=w8 lh
  have K:8*((2:ℤ)^l)<=g:=upp
  have L:k<=r-w/\r-w<=k:=aqa kn
  have M:g-((2:ℤ)^l*D)<=r+i:=lg
  by_contra! hn
  have N:1+(2135)*k+(10011)*r+(-9997)*e+(2132)*w+(-9997)*g+(10005)*i+(2)*v+(9999)*((2:ℤ)^l*D)+(10000)*e+(1136)*cash<=0:=by clear*-hn;omega
  exact H3 _E [y09,G4,P8,_rZ,_rr,_rO,_rV,_rP,_rn,_ro,_rh] 0xc872f2c49301c7af276cfc32becd1700091 (by decide +kernel) N A B H.1 K L.2 M C E F G
 ·have H:0<=i:=ii
  have C:0<=v:=vn
  have V:i+v<=1:=iv
  have E:0<=e:=en
  have K:4*v-3*i<=2*k-w:=w6 so bn
  have W:8*k-4*w-34-31*i<=cash:=floor
  have L:0<=cash:=pos
  have M:0<=a:=an
  have N:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have F:64<=((2:ℤ)^l)/\((2:ℤ)^l)<=64:=w8 lh
  have S:k-r+w<=64*((k-r+w)/64)/\64*((k-r+w)/64)<=k-r+w:=by clear*-td ii iv vn eu en;omega
  have T:g<=8*64*(g/512)/\8*64*(g/512)<=g:=by clear*-gd ii iv vn eu en;omega
  have U:8*((2:ℤ)^l)<=g:=upp
  have O:w<=2*g+a-r/\2*g+a-r<=w:=aqa wm
  have c:w<=2*r+i-4*v:=wv
  have P:5*w<=4*g+4*r-2*e+5*i+2:=wp
  have B:0<=((2:ℤ)^l*D)\/k-r+w-64<=2*64*((k-r+w-64)/128)/\2*64*((k-r+w-64)/128)<=k-r+w-64:=p7 z7 lh
  by_contra! hn
  have G:1+(2135)*k+(10011)*r+(-9997)*e+(2132)*w+(-9997)*g+(10005)*i+(2)*v+(9999)*((2:ℤ)^l*D)+(10000)*e+(1136)*cash<=0:=by clear*-hn;omega
  exact J5 _E 21 (y9 10 (y9 5 (y9 2 (D4 0 y0k L3) (w0 2 S9 M5 (z4 y0b))) (y9 7 (D4 5 (z4 y09) p8) (w0 7 p5 j7 Q0))) (y9 15 (y9 12 (D4 10 H1 G9) (w0 12 Q5 y0l (z4 y1h))) (y9 18 (w0 15 (z4 y1i) (z4 y1j) L8) (w0 18 j0 J6 Q4)))) (H7 0x212705968e5818d769bb95ee5459e4f1bc370651d6a182c92909382d2c729ad3734dbd36b4d9cd934d8e19c3b0a00a5140082cf69afa6b64bb81a18c8492d65a3960635d969e9ab95163c1c727a182cd029250050b4780b0ac199ce8492d65a396064f7969e5459e4f1bc370651d6a182c92800) ⟨⟨⟨⟨B,C⟩,⟨E,⟨F.1,F.2⟩⟩⟩,⟨⟨G,H⟩,⟨K,⟨L,M⟩⟩⟩⟩,⟨⟨⟨N,O.2⟩,⟨P,⟨S.1,S.2⟩⟩⟩,⟨⟨T.1,⟨T.2,U⟩⟩,⟨V,⟨W,c⟩⟩⟩⟩⟩ (by decide +kernel)
def dCL:Kc:=⟨955,4483,-4574,952,-4469,10005,-6748,4471,10000⟩
theorem iKf {j l:ℕ} (lj:l+3<=j) (hl:l=4):dCL.afT 909 j l:=by
 refine⟨by decide,by decide,by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 let _E:List Int:=[r,w,e,k,i,v,g,2^l * D,2^l,(r-e)/2,cash,0,a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,g/128,0,0,0,0,(k-r + w)/16,0,0,0,0,0,0,0,0,(k-r + w-16)/32]
 obtain⟨hp,lo,gg,dd,tt,stp,ng⟩:=Q8 ft lj
 have pd:16∣(2:ℤ)^l:=show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)
 have C1:2∣(2:ℤ)^l:=dvd_trans (by decide:(2:ℤ)∣16) pd
 have gd:128∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g->8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(2:ℤ)^l=16:=by rw[hl];decide
 have z7 (hn:(2:ℤ)^l*D<0):=(ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [Kc.value,dCL,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false,if_false]
  have H:0<=i:=ii
  have q:0<=v:=vn
  have W:i+v<=1:=iv
  have P:e<=1:=eu
  have Q:0<=r:=rn
  have m:0<=k+i:=j1 ki
  have K:4*v-3*i<=2*k-w:=w6 so bn
  have V:8*k-4*w-34-31*i<=cash:=floor
  have F:0<=cash:=pos
  have s:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have M:16<=((2:ℤ)^l)/\((2:ℤ)^l)<=16:=w8 lh
  have O:r-e<=2*((r-e)/2)/\2*((r-e)/2)<=r-e:=w4 er
  have A:k-r+w <=-((2:ℤ)^l)\/((2:ℤ)^l)<=k-r+w\/k-r+w<=0/\0<=k-r+w:=J4 stp
  have C:g<=0/\0<=g:=aqa g0
  have U:w<=r+i:=wi
  have N:0<=w \/ -w<=k:=H9 zero
  have S:v<=0\/2<=r/\w<=0:=J9 ii iv vn z3
  have c:v<=0\/0<=w\/1-w<=k:=D1 ii iv vn z3
  have B:i+v<=0\/e<=0:=G8 ii iv vn en eu nd
  have G:r-k-w<=((2:ℤ)^l*D)\/k-r+w<=((2:ℤ)^l*D):=G1 zl
  have L:0<=((2:ℤ)^l*D)\/k-r+w-16<=2*16*((k-r+w-16)/32)/\2*16*((k-r+w-16)/32)<=k-r+w-16:=p7 z7 lh
  by_contra! hn
  have E:1+(955)*k+(4483)*r+(-4574)*e+(952)*w+(-4469)*g+(10005)*i+(-6748)*v+(4471)*((2:ℤ)^l*D)+(10000)*0+(909)*cash<=0:=by clear*-hn g0;omega
  exact J5 _E 24 (y9 12 (y9 6 (y9 3 y0a (w0 3 (z4 y2E) j7 Q1)) (y9 9 (w0 6 p8 p5 G3) (w0 9 X7 (z4 y1N) D5))) (y9 18 (y9 15 (w0 12 L1 L2 j6) (w0 15 j9 G2 S8)) (y9 21 (w0 18 J6 j0 K2) (w0 21 H4 L3 H1)))) (H7 0xe09bd08d300c41981135616b9891a584c418003849f91a6483b5a59780e018c52da3db93a0a0630090c139c1edcebf275c8102e018c30010c0b9c1edcb2f23ac816a6018c30a0707b7252c78b200380629428000b28f3e4698f1603806214101c1e9cbe71e2c87f01c0314a100892aec78b3e494701c0314a02e40022493f26bc9076b478b01c0318a26fd152740b0c60101827003212aec78b25dc94701c0314a02e400c85151e2c78301c0310a000200414000609c043826f6234c03106383d397ce42df600c5184005f4004c88816bfba74709c17891c0e214002ca26a6f646980620cb28f4e5f395f60380621420040448f4f3a2501c0310a04e400808a906e5458e305a4fc253934d3c17019b13c0a29c006423d3ce2bec0700c428200414000609c04050e0f1641391d643f96a6018c31122bd9f3380310602e40022493f15ec9af241c9c3320e3059f8607189bf444d7b32c882c28c020304e00020a000304e021c1e2c827ec5a980628c0be80071111d640b5300c5180022457b21380310604e400805a3a226bc8eb205a980638c00020a000304e02028b28f16ce96a60188326208c7b71e9c7ef2e2c7bf8dae69e1382da7e121ca00165444758f065a980628c006422bd92ef380310680411a2a3d38fdfa8c16d3f0954360318a0020168e411a226bc8eb1e0cb5300c818000414000609c040802c) ⟨⟨⟨⟨A,⟨B,C.1⟩⟩,⟨E,⟨F,G⟩⟩⟩,⟨⟨H,⟨K,(Or.imp id (fun _=>trivial)) L⟩⟩,⟨M.1,⟨M.2,N⟩⟩⟩⟩,⟨⟨⟨O.1,⟨O.2,P⟩⟩,⟨Q,⟨S,U⟩⟩⟩,⟨⟨V,⟨W,c⟩⟩,⟨m,⟨q,s⟩⟩⟩⟩⟩ (by decide +kernel)
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,HZ,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have L:0<=i:=ii
  have M:i+v<=1:=iv
  have N:0<=e:=en
  have O:0<=k+i:=j1 ki
  have B:4*v-3*i<=2*k-w:=w6 so bn
  have P:8*k-4*w-34-31*i<=cash:=floor
  have C:0<=cash:=pos
  have E:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have F:16<=((2:ℤ)^l)/\((2:ℤ)^l)<=16:=w8 lh
  have G:8*((2:ℤ)^l)<=g:=upp
  have H:v<=e:=p4 ii iv vn en ve
  have Q:g<=r:=gr
  have A:5*g<=4*r\/2*g<=w+r:=fd
  by_contra! hn
  have K:1+(955)*k+(4483)*r+(-4574)*e+(952)*w+(-4469)*g+(10005)*i+(-6748)*v+(4471)*((2:ℤ)^l*D)+(10000)*e+(909)*cash<=0:=by clear*-hn;omega
  exact J5 _E 14 (y9 7 (y9 3 (w0 0 N6 p5 j7) (G0 3 H1 X7 L8 J2)) (y9 10 (y9 8 (P1 (z4 y03)) Z3) (G0 10 S9 H4 J6 X5))) (H7 0x79594463d5907e4259cfe49d84a9bf82072463caca231eac83f32ccc73864a47ec6f4306759181c82800) ⟨⟨⟨A,⟨B,C⟩⟩,⟨⟨E,F.1⟩,⟨G,H⟩⟩⟩,⟨⟨K,⟨L,M⟩⟩,⟨⟨N,O⟩,⟨P,Q⟩⟩⟩⟩ (by decide +kernel)
 ·have B:0<=i:=ii
  have N:e<=1:=eu
  have O:0<=r:=rn
  have C:4*v-3*i<=2*k-w:=w6 so bn
  have E:0<=cash:=pos
  have F:16<=((2:ℤ)^l)/\((2:ℤ)^l)<=16:=w8 lh
  have G:8*((2:ℤ)^l)<=g:=upp
  have H:v<=e:=p4 ii iv vn en ve
  have K:k<=r-w/\r-w<=k:=aqa kn
  have L:g-((2:ℤ)^l*D)<=r+i:=lg
  have A:v<=0\/2<=r:=K0 ii iv vn vr
  by_contra! hn
  have M:1+(955)*k+(4483)*r+(-4574)*e+(952)*w+(-4469)*g+(10005)*i+(-6748)*v+(4471)*((2:ℤ)^l*D)+(10000)*e+(909)*cash<=0:=by clear*-hn;omega
  exact J5 _E 12 (y9 6 (y9 3 (w0 0 K3 p8 p5) (w0 3 j7 X7 L8)) (y9 9 (w0 6 J2 N5 X6) (w0 9 (z4 y03) j6 j9))) (H7 0x783321cbc7288c83f208c7d324ec8530240224a228cc872f1ca2320fcc731f5c823214c0900892800) ⟨⟨⟨A,⟨B,C⟩⟩,⟨E,⟨F.1,G⟩⟩⟩,⟨⟨H,⟨K.2,L⟩⟩,⟨M,⟨N,O⟩⟩⟩⟩ (by decide +kernel)
 ·have c:0<=i:=ii
  have o:0<=v:=vn
  have A:0<=e:=en
  have x:e<=1:=eu
  have S:4*v-3*i<=2*k-w:=w6 so bn
  have s:8*k-4*w-34-31*i<=cash:=floor
  have G:0<=cash:=pos
  have H:0<=a:=an
  have F:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have B:16<=((2:ℤ)^l)/\((2:ℤ)^l)<=16:=w8 lh
  have f:r-e<=2*((r-e)/2)/\2*((r-e)/2)<=r-e:=w4 er
  have K:k-r+w<=16*((k-r+w)/16)/\16*((k-r+w)/16)<=k-r+w:=by clear*-td ii iv vn eu en;omega
  have L:g<=8*16*(g/128)/\8*16*(g/128)<=g:=by clear*-gd ii iv vn eu en;omega
  have m:8*((2:ℤ)^l)<=g:=upp
  have M:v<=e:=p4 ii iv vn en ve
  have N:w<=2*g+a-r/\2*g+a-r<=w:=aqa wm
  have W:w<=2*r+i-4*v:=wv
  have q:5*w<=4*g+4*r-2*e+5*i+2:=wp
  have U:0<=((2:ℤ)^l*D)\/k-r+w-16<=2*16*((k-r+w-16)/32)/\2*16*((k-r+w-16)/32)<=k-r+w-16:=p7 z7 lh
  by_contra! hn
  have C:1+(955)*k+(4483)*r+(-4574)*e+(952)*w+(-4469)*g+(10005)*i+(-6748)*v+(4471)*((2:ℤ)^l*D)+(10000)*e+(909)*cash<=0:=by clear*-hn;omega
  exact J5 _E 24 (y9 12 (y9 6 (y9 3 (w0 0 S9 X7 (z4 y1N)) (w0 3 (z4 y03) H1 j7)) (y9 9 (w0 6 Q0 (z4 y24) (z4 y25)) (w0 9 (z4 y1L) (z4 y1M) J2))) (y9 18 (y9 15 (w0 12 G9 p5 (D9 (z4 _rx) (P3 (z4 (_l (_s (_a (_s L5 L0) L6) (_k 16)) (_m 32 y2d))) (z4 (_l (_m 32 y2d) (_s (_a (_s L5 L0) L6) (_k 16))))))) (w0 15 Q4 p8 L1)) (y9 21 (w0 18 L2 L8 L3) (w0 21 Q5 J6 j6)))) (H7 0x61264ab73cdc9b3466fb46e0fb3033068c50c25858fbe70991f6437956e799978678998872a637041630020db98c24c957e9c993668cdf68dc1f660660d18a18494f384d38f2f0c98b4e2cb3b3c7ea98cc2d1cb370a9250020cb98c24c957e707a1c64d9a335403706df68dc0e394308fbe70791f643793166f39516797a1be5e180658c00838e6030310e308d4e4a7931661f95fe871936646380648c5dd9c2647d931661fa1be5e190de5d182a48c00838e616c361e004342646b8fce35392a64a794be70994566c1906659d94660198302b0c93977646b8fce4c92a670792468cd500dc1b7da37039051c1e9c38fc687063177646b8fce4c957e4a9a7068cdf68dc1d54037069050050cd58010c8980b0c43977646b93243b957e4a9a337da3707d981983472838) ⟨⟨⟨⟨A,⟨B.1,B.2⟩⟩,⟨C,⟨F,G⟩⟩⟩,⟨⟨H,⟨K.1,K.2⟩⟩,⟨L.1,⟨L.2,M⟩⟩⟩⟩,⟨⟨⟨N.2,⟨S,U⟩⟩,⟨W,⟨c,f.1⟩⟩⟩,⟨⟨f.2,⟨m,o⟩⟩,⟨q,⟨s,x⟩⟩⟩⟩⟩ (by decide +kernel)
def dCK:Kc:=⟨35516,160525,2700,35513,-160510,1000005,-176028,160513,0⟩
theorem iKe {j l:ℕ} (lj:l+3<=j) (hl:l=3):dCK.afT 33334 j l:=by
 refine⟨by decide,by decide,by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 let _E:List Int:=[r,w,e,k,i,v,g,2^l * D,2^l,(r-e)/2,cash,0,a,0,0,0,g/64,0,0,0,(k-r + w)/8,0,0,0,(g-(2^l * D))/8]
 obtain⟨hp,lo,gg,dd,tt,stp,ng⟩:=Q8 ft lj
 have pd:8∣(2:ℤ)^l:=show (2:ℤ)^3∣2^l from pow_dvd_pow _ (by omega)
 have C1:2∣(2:ℤ)^l:=dvd_trans (by decide:(2:ℤ)∣8) pd
 have gd:64∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g->8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(2:ℤ)^l=8:=by rw[hl];decide
 have z7 (hn:(2:ℤ)^l*D<0):=(ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [Kc.value,dCK,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false,if_false]
  have H:0<=i:=ii
  have Q:i+v<=1:=iv
  have E:0<=e:=en
  have P:0<=r:=rn
  have W:0<=k+i:=j1 ki
  have L:4*v-3*i<=2*k-w:=w6 so bn
  have S:8*k-4*w-34-31*i<=cash:=floor
  have K:0<=cash:=pos
  have c:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have N:8<=((2:ℤ)^l)/\((2:ℤ)^l)<=8:=w8 lh
  have A:k-r+w <=-((2:ℤ)^l)\/((2:ℤ)^l)<=k-r+w\/k-r+w<=0/\0<=k-r+w:=J4 stp
  have F:g<=0/\0<=g:=aqa g0
  have V:w<=r+i:=wi
  have O:0<=w \/ -w<=k:=H9 zero
  have B:v<=0\/2<=r/\w<=0:=J9 ii iv vn z3
  have T:v<=0\/0<=w\/1-w<=k:=D1 ii iv vn z3
  have C:r-k-w<=((2:ℤ)^l*D)\/k-r+w<=((2:ℤ)^l*D):=G1 zl
  have M:0<=((2:ℤ)^l*D)\/k-r+w-8<=2*8*((k-r+w-8)/16)/\2*8*((k-r+w-8)/16)<=k-r+w-8:=p7 z7 lh
  by_contra! hn
  have G:1+(35516)*k+(160525)*r+(2700)*e+(35513)*w+(-160510)*g+(1000005)*i+(-176028)*v+(160513)*((2:ℤ)^l*D)+(33334)*cash<=0:=by clear*-hn g0;omega
  exact J5 _E 20 (y9 10 (y9 5 (y9 2 (D4 0 X4 G2) (w0 2 Q1 S9 K1)) (y9 7 (D4 5 (z4 y0K) p8) (w0 7 j7 p5 G3))) (y9 15 (y9 12 (D4 10 Q6 U7) (w0 12 D5 j9 j0)) (y9 17 (D4 15 J6 K2) (w0 17 S8 H4 H1)))) (H7 0x7454f913e349056028a303020032a415911f348100288532a447970f349206028a3080ca97ce419cd20400a21420000467b1a41590660400a21412100e349016419913e0400a294023a1e6c89f1a482b0145188071a480b1e5c89f0200514a0100890019520ce69315eaf91f83eaf9a8e0810a001d31a5ab905602883100ec690163fd8100288500812010349066413938e44f9206028c30d241990163cd913e48180a30c044800ca90664e3cd248180a28c00010c690664058f3648180a28c32198a648b937612a72e62bebab74318479bf99af838728006349bb20cc9c71e0c9030146180009030) ⟨⟨⟨⟨A,B⟩,⟨C,⟨E,F.1⟩⟩⟩,⟨⟨G,H⟩,⟨K,⟨L,(Or.imp id (fun _=>trivial)) M⟩⟩⟩⟩,⟨⟨⟨N.1,N.2⟩,⟨O,⟨P,Q⟩⟩⟩,⟨⟨S,T⟩,⟨V,⟨W,c⟩⟩⟩⟩⟩ (by decide +kernel)
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,HZ,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have B:0<=i:=ii
  have C:i+v<=1:=iv
  have M:0<=k+i:=j1 ki
  have N:4*v-3*i<=2*k-w:=w6 so bn
  have O:8*k-4*w-34-31*i<=cash:=floor
  have E:0<=cash:=pos
  have F:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have G:8<=((2:ℤ)^l)/\((2:ℤ)^l)<=8:=w8 lh
  have H:8*((2:ℤ)^l)<=g:=upp
  have K:v<=e:=p4 ii iv vn en ve
  have P:g<=r:=gr
  have A:5*g<=4*r\/2*g<=w+r:=fd
  by_contra! hn
  have L:1+(35516)*k+(160525)*r+(2700)*e+(35513)*w+(-160510)*g+(1000005)*i+(-176028)*v+(160513)*((2:ℤ)^l*D)+(33334)*cash<=0:=by clear*-hn;omega
  exact J5 _E 13 (y9 6 (y9 3 (w0 0 N6 p8 j0) (w0 3 j7 H1 Q6)) (y9 9 (w0 6 L8 J2 (z4 y0K)) (G0 9 H4 p5 J6 X5))) (H7 0x3f37c980e4638fde6e581030cfcff26039f869cdc55c2182c51800) ⟨⟨⟨A,⟨B,C⟩⟩,⟨E,⟨F,G.1⟩⟩⟩,⟨⟨H,⟨K,L⟩⟩,⟨⟨M,N⟩,⟨O,P⟩⟩⟩⟩ (by decide +kernel)
 ·have E:0<=i:=ii
  have T:i+v<=1:=iv
  have V:e<=1:=eu
  have W:0<=r:=rn
  have F:4*v-3*i<=2*k-w:=w6 so bn
  have G:0<=cash:=pos
  have H:8<=((2:ℤ)^l)/\((2:ℤ)^l)<=8:=w8 lh
  have O:r-e<=2*((r-e)/2)/\2*((r-e)/2)<=r-e:=w4 er
  have K:8*((2:ℤ)^l)<=g:=upp
  have B:v<=e:=p4 ii iv vn en ve
  have C:k<=r-w/\r-w<=k:=aqa kn
  have P:g-((2:ℤ)^l*D)<=r+i:=lg
  have A:v<=0\/2<=r:=K0 ii iv vn vr
  have U:g-((2:ℤ)^l*D)<=8*((g-(2:ℤ)^l*D)/8)/\8*((g-(2:ℤ)^l*D)/8)<=g-((2:ℤ)^l*D):=by clear*-ds gd ii iv vn eu en;omega
  by_contra! hn
  have L:1+(35516)*k+(160525)*r+(2700)*e+(35513)*w+(-160510)*g+(1000005)*i+(-176028)*v+(160513)*((2:ℤ)^l*D)+(33334)*cash<=0:=by clear*-hn;omega
  exact J5 _E 17 (y9 8 (_FH 0 K3 J2 N5 p8 p5 j7 Q6 L8) (y9 12 (G0 8 (z4 y0K) L1 L2 X6) (y9 14 (D4 12 j0 (z4 y0M)) (w0 14 (z4 y0L) j6 j9)))) (H7 0x61f7f50a33c3c7d71fec0801062861f316ca2f247c803244c7fb427ca1b020918008518cc5b3b3c91f3ceca2f263c7f30287180184c3c9d31e0cdfb03c318008489c783187c7a3213ca2f1fec08010628008445c8a328bc61f1e7c7a31fec0801062800) ⟨⟨⟨⟨A,B⟩,⟨C.2,E⟩⟩,⟨⟨F,G⟩,⟨H.1,K⟩⟩⟩,⟨⟨⟨L,O.1⟩,⟨O.2,P⟩⟩,⟨⟨T,U.1⟩,⟨U.2,⟨V,W⟩⟩⟩⟩⟩ (by decide +kernel)
 ·have N:0<=i:=ii
  have s:0<=v:=vn
  have y:i+v<=1:=iv
  have U:0<=e:=en
  have m:e<=1:=eu
  have V:4*v-3*i<=2*k-w:=w6 so bn
  have C:0<=cash:=pos
  have E:0<=a:=an
  have K:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have A:8<=((2:ℤ)^l)/\((2:ℤ)^l)<=8:=w8 lh
  have L:r-e<=2*((r-e)/2)/\2*((r-e)/2)<=r-e:=w4 er
  have W:k-r+w<=8*((k-r+w)/8)/\8*((k-r+w)/8)<=k-r+w:=by clear*-td ii iv vn eu en;omega
  have c:g<=8*8*(g/64)/\8*8*(g/64)<=g:=by clear*-gd ii iv vn eu en;omega
  have M:8*((2:ℤ)^l)<=g:=upp
  have x:v<=e:=p4 ii iv vn en ve
  have B:w<=2*g+a-r/\2*g+a-r<=w:=aqa wm
  have O:w<=2*r+i-4*v:=wv
  have F:5*w<=4*g+4*r-2*e+5*i+2:=wp
  have P:v<=0\/a<=1/\1<=a:=X3 ii iv vn va
  have f:0<=((2:ℤ)^l*D)\/k-r+w-8<=2*8*((k-r+w-8)/16)/\2*8*((k-r+w-8)/16)<=k-r+w-8:=p7 z7 lh
  by_contra! hn
  have G:1+(35516)*k+(160525)*r+(2700)*e+(35513)*w+(-160510)*g+(1000005)*i+(-176028)*v+(160513)*((2:ℤ)^l*D)+(33334)*cash<=0:=by clear*-hn;omega
  exact J5 _E 25 (y9 12 (y9 6 (y9 3 (w0 0 Q6 U7 G9) (w0 3 j7 Q0 Q5)) (y9 9 (w0 6 (z4 y0K) H1 L1) (w0 9 L2 L8 p8))) (y9 18 (y9 15 (w0 12 Q4 (D9 (z4 _rp) (P3 _FS (z4 y1K))) S9) (w0 15 p5 (z4 y0O) (z4 y0E))) (y9 21 (w0 18 (z4 y0C) (z4 y0F) G3) (G0 21 j6 L3 J2 j0)))) (H7 0x15bc96f1e3c9b3349c8b3248c967232f40650c1fa2f547061250ade4b78f1e3fb9a4e77f92a64b39e7e465ce09a960fdeb47e0528a15bc78f1fdcd27239cefb439cb5b23dc7cb3d1c8cbad6ad2c2260c0083286409978e3c793669cf950e5ad905e6158ff68759e7e465d6b56961134625bca87255c82f30acef7254c7fb01481856f1e3c7f71facb5b140c7cb3bcd0e73d1c8cbad6ad2c2258c0083c861a10264b7936654392ae65b98563fd80a40c0543a4e4099366459905e53b98564b78ff644d83248c0043816058364e409978e4b78f1e4d98fee40b92e67a192ce465e8bd69610bf72d2c1e59402c34a60043226409978e4b793663fb9a4e50592ce79f91973826a583f7ad1f814a2850) ⟨⟨⟨⟨A.1,⟨A.2,B.2⟩⟩,⟨C,⟨E,F⟩⟩⟩,⟨⟨G,⟨K,L.1⟩⟩,⟨L.2,⟨M,N⟩⟩⟩⟩,⟨⟨⟨O,⟨(Or.imp id (fun p=>⟨(fun _=>trivial) p.1,p.2⟩)) P,U⟩⟩,⟨V,⟨W.1,W.2⟩⟩⟩,⟨⟨c.1,⟨c.2,(Or.imp id (fun _=>trivial)) f⟩⟩,⟨⟨m,s⟩,⟨x,y⟩⟩⟩⟩⟩ (by decide +kernel)
set_option maxHeartbeats 14000000
def dCJ:Kc:=⟨3404,4412,-2458,-381,-4397,10005,-9382,4400,0⟩
theorem iKd {j l:ℕ} (lj:l+3<=j) (hl:l=2):dCJ.bP9 1000 j l:=by
 refine⟨by decide,by decide,by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor bonus
 let _E:List Int:=[r,w,e,k,i,v,g,2^l * D,2^l,(r-e)/2,cash,0,a,0,0,0,0,g/32,0,0,0,0,(k-r + w-4)/8,(k-r + w)/4,0,(g-(2^l * D))/4]
 obtain⟨hp,lo,gg,dd,tt,stp,ng⟩:=Q8 ft lj
 have pd:4∣(2:ℤ)^l:=show (2:ℤ)^2∣2^l from pow_dvd_pow _ (by omega)
 have C1:2∣(2:ℤ)^l:=dvd_trans (by decide:(2:ℤ)∣4) pd
 have gd:32∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g->8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(2:ℤ)^l=4:=by rw[hl];decide
 have z7 (hn:(2:ℤ)^l*D<0):=(ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [Kc.value,dCJ,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false,if_false]
  have L:0<=i:=ii
  have f:0<=v:=vn
  have m:i+v<=1:=iv
  have W:e<=1:=eu
  have T:0<=r:=rn
  have o:0<=k+i:=j1 ki
  have S:4*v-3*i<=2*k-w:=w6 so bn
  have x:8*k-4*w-34-31*i<=cash:=floor
  have H:0<=cash:=pos
  have c:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have M:4<=((2:ℤ)^l)/\((2:ℤ)^l)<=4:=w8 lh
  have V:r-e<=2*((r-e)/2)/\2*((r-e)/2)<=r-e:=w4 er
  have B:k-r+w <=-((2:ℤ)^l)\/((2:ℤ)^l)<=k-r+w\/k-r+w<=0/\0<=k-r+w:=J4 stp
  have C:g<=0/\0<=g:=aqa g0
  have P:w<=r+i:=wi
  have N:0<=w \/ -w<=k:=H9 zero
  have Q:v<=0\/2<=r/\w<=0:=J9 ii iv vn z3
  have q:v<=0\/0<=w\/1-w<=k:=D1 ii iv vn z3
  have A:i+v<=0\/e<=0:=G8 ii iv vn en eu nd
  have K:r<=0\/2<=r\/w<=0\/2<=w\/k<=1:=N4 sh
  have F:r-k-w<=((2:ℤ)^l*D)\/k-r+w<=((2:ℤ)^l*D):=G1 zl
  have G:k<=2\/1<=r\/w <=-1\/1<=w\/1<=i\/1<=v\/4<=cash:=by clear*-bonus rn g0 ii iv vn eu en;omega
  have O:0<=((2:ℤ)^l*D)\/k-r+w-4<=2*4*((k-r+w-4)/8)/\2*4*((k-r+w-4)/8)<=k-r+w-4:=p7 z7 lh
  by_contra! hn
  have E:1+(3404)*k+(4412)*r+(-2458)*e+(-381)*w+(-4397)*g+(10005)*i+(-9382)*v+(4400)*((2:ℤ)^l*D)+(1000)*cash<=0:=by clear*-hn g0;omega
  exact J5 _E 26 (y9 13 (y9 6 (y9 3 (w0 0 C5 X4 K1) (w0 3 (z4 _r5) Q1 (D9 (z4 (_l L5 (_k 2))) (D9 (z4 y1f) (D9 (z4 y1c) (D9 (z4 y1b) (D9 (z4 _rC) (D9 (z4 y0c) (z4 y1H))))))))) (y9 9 (w0 6 j7 N8 p8) (G0 9 C6 (z4 _r8) D5 G3))) (y9 19 (y9 16 (w0 13 S8 G2 p5) (w0 16 j9 L1 L2)) (y9 22 (w0 19 j6 H1 L3) (G0 22 j0 H4 K2 J6)))) (H7 0x12aa21fe3f39266018a330b501924cc031060118524cce93cc7e053b0c671e760410a6153ab210c8cf1f9c7bf9291b83c618606148171e2f31ec83307e71e760410a18004943d98f76499914fd90660fa5133058a506128e11e2c8abec83307e71e760410a0e01522fc78b43ec7e72aaf99a6e12ec833078c5027a0202a49f941645f8f163e79557ccd37097641983c7289f31edc873360ca4702c518010689c0405543004a4000689c00170fed43fc7e7398c7bf9291b83c61a522202c1924cc031460105c34455b9266561919e3f380638c2e1a2262cac3233c7e71efe4a46e0f1c60021a1301250f163d98f3e5538f7f25237078c30616e8f16561a1f63f38aff3339d86861813d012dd24fc78b282cac31f3c57f999cec3438c4f9a221ccd8334ac51705c618010689c04b7478b1ecc80b2a9c57f999cec3430c180252000344e000592aa1a563f39266018a34a384aff34ac7e700c51838170c7b7a80ca1e63dfc70194f0b0c32d2585909649f9c257f8b2018e321ee0702302842f8d3e62f927e7095fe2c80638c0a2d257d98be425927e40590562c80640c0a2d251d98be3db9c20c980738a1d864718145a4937317c84b24fcaff20ac5900c818145a4cff317c7b71e7c7871f9cd9724cc0324605038011851e7c933291c8abec83307e71e760414a01250f6750d1b24cc03146943d99c2453f641983e944cc082141c0600a8f3e66948e455f641983f38f3b020a5009a47194763db8f3e0c8a2e9d399a019030280348281288280202a3db90e63c5e63d90660fce3cec082940202aa180252000344f6efda6958fce2bfccce761a1460134a3b02c1181401a414094414010637444399126877e63f209d85eaf79f8106280405478b1ecd0ef1e7ccd00c6183004a4000689c2c00010) ⟨⟨⟨⟨A,⟨B,C.1⟩⟩,⟨E,⟨F,G⟩⟩⟩,⟨⟨H,⟨K,L⟩⟩,⟨⟨M.1,M.2⟩,⟨N,(Or.imp id (fun _=>trivial)) O⟩⟩⟩⟩,⟨⟨⟨P,⟨Q,S⟩⟩,⟨T,⟨V.1,V.2⟩⟩⟩,⟨⟨W,⟨c,f⟩⟩,⟨⟨m,o⟩,⟨q,x⟩⟩⟩⟩⟩ (by decide +kernel)
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,HZ,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have L:0<=i:=ii
  have M:i+v<=1:=iv
  have B:e<=1:=eu
  have N:0<=k+i:=j1 ki
  have C:4*v-3*i<=2*k-w:=w6 so bn
  have O:8*k-4*w-34-31*i<=cash:=floor
  have E:0<=cash:=pos
  have F:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have G:4<=((2:ℤ)^l)/\((2:ℤ)^l)<=4:=w8 lh
  have H:8*((2:ℤ)^l)<=g:=upp
  have P:v<=e:=p4 ii iv vn en ve
  have Q:g<=r:=gr
  have A:2*g<=w+r\/2*g-i<=r:=HZ
  by_contra! hn
  have K:1+(3404)*k+(4412)*r+(-2458)*e+(-381)*w+(-4397)*g+(10005)*i+(-9382)*v+(4400)*((2:ℤ)^l*D)+(1000)*cash<=0:=by clear*-hn;omega
  exact J5 _E 14 (y9 7 y0T (y9 10 (y9 8 (P1 (z4 _r5)) Z3) (G0 10 H4 J6 J2 X5))) (H7 0x5d31e0c8b7267c80f9704ec17d0d81c5285d3212cac7094d2f01c51800) ⟨⟨⟨A,⟨B,C⟩⟩,⟨⟨E,F⟩,⟨G.1,H⟩⟩⟩,⟨⟨K,⟨L,M⟩⟩,⟨⟨N,O⟩,⟨P,Q⟩⟩⟩⟩ (by decide +kernel)
 ·have Q:0<=i:=ii
  have q:0<=v:=vn
  have S:i+v<=1:=iv
  have F:e<=1:=eu
  have o:0<=r:=rn
  have B:4*v-3*i<=2*k-w:=w6 so bn
  have G:0<=cash:=pos
  have H:4<=((2:ℤ)^l)/\((2:ℤ)^l)<=4:=w8 lh
  have C:r-e<=2*((r-e)/2)/\2*((r-e)/2)<=r-e:=w4 er
  have K:8*((2:ℤ)^l)<=g:=upp
  have V:v<=e:=p4 ii iv vn en ve
  have A:k<=r-w/\r-w<=k:=aqa kn
  have O:g-((2:ℤ)^l*D)<=r+i:=lg
  have L:v<=0\/2<=r:=K0 ii iv vn vr
  have T:g-((2:ℤ)^l*D)<=4*((g-(2:ℤ)^l*D)/4)/\4*((g-(2:ℤ)^l*D)/4)<=g-((2:ℤ)^l*D):=by clear*-ds gd ii iv vn eu en;omega
  by_contra! hn
  have M:1+(3404)*k+(4412)*r+(-2458)*e+(-381)*w+(-4397)*g+(10005)*i+(-9382)*v+(4400)*((2:ℤ)^l*D)+(1000)*cash<=0:=by clear*-hn;omega
  exact J5 _E 19 (y9 9 (y9 4 (y9 2 P4 (D4 2 p5 L1)) (y9 6 (D4 4 L2 j6) (w0 6 j7 C6 L8))) (y9 14 (y9 11 (D4 9 K3 (z4 _r5)) y0n) (y9 16 (D4 14 (z4 y1d) (z4 y1k)) (w0 16 J2 j9 L3)))) (H7 0x2a11f2c8671e8c7eb1e1c5057641980862aa15751073a1dbd1415d90660214a17bcba7440c877269c7cf1e1c505764198087280104d9cb93325ca4f25fca43359c0f186004142717bcba7269c7cf324c8775e40a1c60021567290c9a729ecb8f70410146006160fa8489b269c7cf1e8cab31e1c50576419808728008545cb93293c97f024318008509c0084c4ea122df45326c6ff1415d90660214aa84527302cb11e8c0a146714c8f2e3dc1050418008583c008544ee9149c8271e8cdaf1e1c50576419808628008502c242abca4f25fc110c60001327) ⟨⟨⟨⟨A.1,A.2⟩,⟨B,C.1⟩⟩,⟨⟨C.2,F⟩,⟨G,⟨H.1,K⟩⟩⟩⟩,⟨⟨⟨L,M⟩,⟨O,⟨Q,S⟩⟩⟩,⟨⟨T.1,T.2⟩,⟨V,⟨o,q⟩⟩⟩⟩⟩ (by decide +kernel)
 ·have M:0<=i:=ii
  have s:0<=v:=vn
  have xa:i+v<=1:=iv
  have xb:0<=e:=en
  have N:e<=1:=eu
  have H:4*v-3*i<=2*k-w:=w6 so bn
  have E:0<=cash:=pos
  have O:0<=a:=an
  have F:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have B:4<=((2:ℤ)^l)/\((2:ℤ)^l)<=4:=w8 lh
  have f:r-e<=2*((r-e)/2)/\2*((r-e)/2)<=r-e:=w4 er
  have V:k-r+w<=4*((k-r+w)/4)/\4*((k-r+w)/4)<=k-r+w:=by clear*-td ii iv vn eu en;omega
  have P:g<=8*4*(g/32)/\8*4*(g/32)<=g:=by clear*-gd ii iv vn eu en;omega
  have m:8*((2:ℤ)^l)<=g:=upp
  have x:v<=e:=p4 ii iv vn en ve
  have C:w<=2*g+a-r/\2*g+a-r<=w:=aqa wm
  have W:w<=2*r+i-4*v:=wv
  have o:5*w<=4*g+4*r-2*e+5*i+2:=wp
  have G:v<=0\/a<=1/\1<=a:=X3 ii iv vn va
  have S:0<=((2:ℤ)^l*D)\/k-r+w-4<=2*4*((k-r+w-4)/8)/\2*4*((k-r+w-4)/8)<=k-r+w-4:=p7 z7 lh
  by_contra! hn
  have A:1+(3404)*k+(4412)*r+(-2458)*e+(-381)*w+(-4397)*g+(10005)*i+(-9382)*v+(4400)*((2:ℤ)^l*D)+(1000)*cash<=0:=by clear*-hn;omega
  exact J5 _E 26 (y9 13 (y9 6 (y9 3 (w0 0 (z4 _r5) C6 (z4 _r8)) (w0 3 M4 G9 j7)) (y9 9 (w0 6 H1 N7 p5) (G0 9 p8 j6 Q0 (z4 y08)))) (y9 19 (y9 16 (w0 13 (z4 y05) y0g (z4 y1n)) (w0 16 (z4 y1g) Q4 L1)) (y9 22 (w0 19 L2 L8 Q5) (G0 22 L3 J2 j0 S9)))) (H7 0x304e245993ee2c7d8c123308cfc4dc10315827122ccc9f27dc58b1f3cbebf1a3308800414008388f805cf2fec58fb182466119f89b82052b00b9e64f97f62c58f9e5f5f8d19844001ca0041c47c02e7a425fbd8c12330af7aa760814ac085f90af3a97ee4b993c64fd8f864cd80050c008348e004362f805874eec7cf2fad3b7e79330ac7123f08ca682182063b25161d214ecec6094dc1f6a81d8205280b06d7f010ae58791669094df63048cc233f137040e50010d85e4a42b92e73a93c64fd9e26885c27b3f0e9030020d23838459ffa4cb8f8e88fa2265878f9e081032127fe93c64cba23688793f644782a40c0083c8e05c3a1e46bce2501f7261791be0a8c300b0e138010d899cee88b994e0786311ae329ce2501956e40b951f6304a6e0eb540ec1041446b8ca62e7940640b951f6304a6e0eb540ec10395928b0e90951f6304a6e0eb540ec102959290ae587cea28193f646f92be001030020d2383846bce250191664c5951e65b985e46f9e160414300c0e9391ae32990ae587940654794ee473d8c129b83ad503b041250010e058010d098050dad80b0d2f91ae5858b0e43b94063e7a75e885c8819857bd59f82082838) ⟨⟨⟨⟨A,⟨B.1,B.2⟩⟩,⟨C.1,⟨C.2,E⟩⟩⟩,⟨⟨F,⟨G,H⟩⟩,⟨⟨M,N⟩,⟨O,P.1⟩⟩⟩⟩,⟨⟨⟨P.2,⟨S,V.1⟩⟩,⟨V.2,⟨W,f.1⟩⟩⟩,⟨⟨f.2,⟨m,o⟩⟩,⟨⟨s,x⟩,⟨xa,xb⟩⟩⟩⟩⟩ (by decide +kernel)
set_option maxHeartbeats 3500000 in
theorem ihN {j l:ℕ} {i b v k r e w g a z u n D:ℤ}
 (ft:Frame j l i b v k r e w g a z u n D) (lj:l+3<=j) (hl:l=1)
 (node:g=0->(i=1\/v=1)->e=0)
 (sharp:g=0->r=1->w=1->k<=1) :
 0<=39*k+39*r-77*e-7*w-36*g+100*i-100*v+39*((2:ℤ)^l*D)+65*b:=by
 let _E:List Int:=[r,w,e,k,i,v,g,0,0,0,0,0,a,b,D]
 obtain⟨_,lo,gd,_,td,_,neg⟩:=Q8 ft lj
 have E9:(2:ℤ)^l=2:=by simp [hl]
 rw[E9] at lo gd td neg ⊢
 have cases:=ft.cases
 have an:=ft.an
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft
 let rh:=(r-e)/2
 let gh:=g/16
 let th:=(k-r+w)/2
 let zh:=(k-r+w-2)/4
 have dlo:-1<=D:=by clear*-lo;omega
 have re:r-e=2*rh:=by clear*-er;unfold rh;omega
 have gt:g=16*gh:=by clear*-gd;unfold gh;omega
 have t2:k-r+w=2*th:=by clear*-td;unfold th;omega
 have t4:0<=D\/k-r+w=4*zh+2:=by
  rcases le_or_gt 0 D with h|h
  ·exact .inl h
  ·have div:4∣k-r+w-2:=by have z:2*D<0:=by omega
                          exact(neg z).2
   right
   clear*-div
   unfold zh
   omega
 clear neg
 simp only[cond_true] at cases
 try rw[E9] at cases
 by_contra! h
 have A:39*k+39*r-77*e-7*w-36*g+100*i-100*v+78*D+65*b<=-1:=by clear*-h;omega
 rcases cases with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have sh:=sharp g0
  have nh:=node g0
  have nd:i+v=0\/e=0:=by clear*-nh ii iv vn;omega
  have zw:0<=w\/ -w<=k:=by clear*-zero;omega
  have zv:v=0\/2<=r/\w<=0:=by clear*-z3 vn iv ii;omega
  have zk:v=0\/0<=w\/1-w<=k:=by clear*-z3 vn iv ii;omega
  have zd:r-k-w<=2*D\/k-r+w<=2*D:=by clear*-zl;omega
  have sk:r=0\/2<=r\/w<=0\/2<=w\/k<=1:=by clear*-sh rn;omega
  obtain nd|nd:=nd
  ·obtain h1|h1:=lt_or_ge rh 0
   ·exact H3 [r,0,e,0,0,0,0,0,0,0,0,0,0,0,0,rh] [S2,_rn,j4,(_t X8 (_k 0))] 0xd43217c8cf00831 (by decide +kernel) eu rn re h1
   ·obtain zd|zd:=zd
    ·obtain t4|t4:=t4
     ·obtain h4|h4:=lt_or_ge e 1
      ·exact H3 _E [G4,J7,_rn,j3,D0,D6,S1,T7,V4,_r3] 0xa864db92767bd9eee3e1e05c0e281062 (by decide +kernel) ii bn rn so A g0 nd zd t4 h4
      ·obtain h5|h5:=lt_or_ge th 0
       ·exact H3 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh,0,0,th] [G4,J7,S2,P5,j4,S0,D0,D6,S1,M0,T7,y0d] 0xbdf1b0ce4728ed19701861 (by decide +kernel) ii bn eu ki re t2 A g0 nd h1 zd h5
       ·obtain h6|h6:=lt_or_ge D 1
        ·obtain h7|h7:=lt_or_ge k 1
         ·exact H3 [r,w,e,k,i,v,0,0,0,0,0,0,0,b,0,rh,0,0,th] [J7,P8,j3,j4,S0,S1,M0,I8,(_l (_k 0) D2),y0o] 0x28531aed501c31 (by decide +kernel) bn vn so re t2 nd h1 h4 h5 h7
         ·obtain h8|h8:=lt_or_ge th 1
          ·exact H3 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh,0,0,th] [G4,J7,S2,j4,S0,D0,D6,S1,M0,V4,_rR,(_t D2 (_k 1))] 0x26ac88b3e1cf832f8c99f391c98f01491 (by decide +kernel) ii bn eu re t2 A g0 nd h1 t4 h7 h8
          ·exact H3 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh,0,0,th] [G4,J7,S2,j4,S0,D0,D6,_ru,S1,M0,V4,(_l (_k 1) D2)] 0x26ac97b3dfcf832a2cb13467d13301491 (by decide +kernel) ii bn eu re t2 A g0 wi nd h1 t4 h8
        ·exact H3 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh,0,0,th] [G4,J7,S2,j3,j4,S0,D0,D6,S1,M0,(_l (_k 0) D2),(_l (_k 1) K4)] 0x1648a06c0bc1412 (by decide +kernel) ii bn eu so re t2 A g0 nd h1 h5 h6
     ·obtain h4|h4:=lt_or_ge e 1
      ·exact H3 _E [G4,J7,_rn,D0,D6,_ru,S1,T7,_r3] 0x150c83b28ec93b258cb6f00c61 (by decide +kernel) ii bn rn A g0 wi nd zd h4
      ·obtain h5|h5:=lt_or_ge th 0
       ·exact H3 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh,0,0,th] [G4,J7,S2,P5,j4,S0,D0,D6,S1,M0,T7,y0d] 0xbdf1b0ce4728ed19701861 (by decide +kernel) ii bn eu ki re t2 A g0 nd h1 zd h5
       ·obtain h6|h6:=lt_or_ge zh 0
        ·exact H3 [r,w,0,k,0,0,0,0,0,0,0,0,0,0,0,0,0,0,th,0,0,0,0,0,0,0,0,0,0,0,0,zh] [S0,E0,(_l (_k 0) D2),(_t I0 (_k 0))] 0x2cd00411 (by decide +kernel) t2 t4 h5 h6
        ·obtain sk|sk|sk|sk|sk:=sk
         ·exact H3 [r,0,e,0,0,0,0,0,0,0,0,0,0,0,0,rh] [j4,M0,I8,(_e L0 (_k 0))] 0x14b721ad1a300c31 (by decide +kernel) re h1 h4 sk
         ·obtain h8|h8:=lt_or_ge rh 1
          ·exact H3 [r,0,e,0,0,0,0,0,0,0,0,0,0,0,0,rh] [S2,j4,_rB,P7] 0x350c7d00821 (by decide +kernel) eu re sk h8
          ·exact H3 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh] [G4,J7,S2,j4,D0,D6,_ru,S1,T7,V3] 0xca4f7fdc4b3b01041 (by decide +kernel) ii bn eu re A g0 wi nd zd h8
         ·exact H3 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh] [G4,J7,j4,D0,D6,S1,M0,T7,I8,_rE] 0x2d98e4c6b1f6d4bf52ecb6f00c71 (by decide +kernel) ii bn re A g0 nd h1 zd h4 sk
         ·obtain h8|h8:=lt_or_ge rh 1
          ·exact H3 [r,w,e,0,i,v,0,0,0,0,0,0,0,0,0,rh] [P8,S2,j4,_ru,S1,y1P,P7] 0x531ca53281c7f3530c7c301461 (by decide +kernel) vn eu re wi nd sk h8
          ·exact H3 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh] [G4,J7,S2,j4,D0,D6,_ru,S1,T7,V3] 0xca4f7fdc4b3b01041 (by decide +kernel) ii bn eu re A g0 wi nd zd h8
         ·exact H3 [r,w,0,k,i,v,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,zh] [P8,_ru,S1,E0,(_l (_k 0) I0),y0N] 0x14cb294d1a733fc8cf40c51 (by decide +kernel) vn wi nd t4 h6 sk
    ·obtain zw|zw:=zw
     ·obtain t4|t4:=t4
      ·obtain h5|h5:=lt_or_ge e 1
       ·exact H3 _E [G4,J7,_rn,j3,D0,D6,V7,_rl,V4,_r3] 0x54326dc8533ded1ab3e2cf7701071 (by decide +kernel) ii bn rn so A g0 zd zw t4 h5
       ·obtain h6|h6:=lt_or_ge th 0
        ·exact H3 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,0,0,0,th] [J7,S2,P5,j3,S0,D0,D6,S1,_rl,V4,y0d] 0x5c49ab2e8cbe331bcb573e2c7cfa40e681482 (by decide +kernel) bn eu ki so t2 A g0 nd zw t4 h6
        ·obtain h7|h7:=lt_or_ge D 1
         ·obtain h8|h8:=lt_or_ge k 1
          ·exact H3 [r,w,e,k,i,v,0,0,0,0,0,0,0,b,0,rh,0,0,th] [J7,P8,j3,j4,S0,S1,M0,I8,(_l (_k 0) D2),y0o] 0x28531aed501c31 (by decide +kernel) bn vn so re t2 nd h1 h5 h6 h8
          ·exact H3 _E [G4,J7,S2,D0,D6,S1,V7,_rl,_rR] 0x8e48532cec8db00c51 (by decide +kernel) ii bn eu A g0 nd zd zw h8
         ·exact H3 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh,0,0,th] [G4,J7,S2,j3,j4,S0,D0,D6,S1,M0,(_l (_k 0) D2),(_l (_k 1) K4)] 0x1648a06c0bc1412 (by decide +kernel) ii bn eu so re t2 A g0 nd h1 h6 h7
      ·obtain h5|h5:=lt_or_ge e 1
       ·exact H3 _E [J7,P5,j3,D0,D6,S1,V7,_rl,_r3] 0x2d8c83b214c9632f3d153270f088c0d481472 (by decide +kernel) bn ki so A g0 nd zd zw h5
       ·obtain h6|h6:=lt_or_ge th 0
        ·obtain h7|h7:=lt_or_ge rh 1
         ·exact H3 [r,w,e,k,i,v,0,0,0,0,0,0,0,0,0,rh,0,0,th] [P8,S2,P5,j4,S0,S1,_rl,y0d,P7] 0x533cf8f294ca0725fcd472d5c98f01881 (by decide +kernel) vn eu ki re t2 nd zw h6 h7
         ·obtain h8|h8:=lt_or_ge th (-1:ℤ)
          ·exact H3 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,0,0,0,th] [J7,S2,P5,j3,M6,S0,D0,D6,S1,_rl,(_t D2 (_k (-1)))] 0x5c4f9352bcd3f31bcb573e2c937a410681882 (by decide +kernel) bn eu ki so dlo t2 A g0 nd zw h8
          ·obtain h9|h9:=lt_or_ge D 0
           ·obtain rR|rR:=lt_or_ge k 1
            ·exact H3 [r,w,e,k,i,v,0,0,0,0,0,0,0,b,0,rh,0,0,th] [J7,P8,j3,j4,S0,S1,I8,V3,(_l (_k (-1)) D2),y0o] 0x2853e5ed501831 (by decide +kernel) bn vn so re t2 nd h5 h7 h8 rR
            ·exact H3 _E [G4,J7,S2,D0,D6,S1,V7,_rl,_rR] 0x8e48532cec8db00c51 (by decide +kernel) ii bn eu A g0 nd zd zw rR
           ·exact H3 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh,0,0,th] [G4,J7,S2,j3,j4,S0,D0,D6,S1,V3,(_l (_k (-1)) D2),V4] 0x1648a06c0bc1412 (by decide +kernel) ii bn eu so re t2 A g0 nd h7 h8 h9
        ·obtain h7|h7:=lt_or_ge zh 0
         ·exact H3 [r,w,0,k,0,0,0,0,0,0,0,0,0,0,0,0,0,0,th,0,0,0,0,0,0,0,0,0,0,0,0,zh] [S0,E0,(_l (_k 0) D2),(_t I0 (_k 0))] 0x2cd00411 (by decide +kernel) t2 t4 h6 h7
         ·exact H3 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,zh] [G4,J7,S2,j4,D0,D6,_ru,S1,M0,V7,E0,(_l (_k 0) I0)] 0xca4f87dc4f9b46bce4b01061 (by decide +kernel) ii bn eu re A g0 wi nd h1 zd t4 h7
     ·obtain t4|t4:=t4
      ·obtain h5|h5:=lt_or_ge e 1
       ·exact H3 _E [G4,J7,j3,D0,D6,S1,V7,_rq,_r3] 0x16cc724b1901e4e1c69181fa0f81852 (by decide +kernel) ii bn so A g0 nd zd zw h5
       ·obtain h6|h6:=lt_or_ge th 0
        ·exact H3 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,0,0,0,th] [G4,J7,S2,j3,S0,D0,D6,S1,_rq,V4,y0d] 0x9ab222cbe331bc7c31f3e348c10281472 (by decide +kernel) ii bn eu so t2 A g0 nd zw t4 h6
        ·obtain h7|h7:=lt_or_ge D 1
         ·obtain h8|h8:=lt_or_ge k 1
          ·exact H3 [r,w,e,k,i,v,0,0,0,0,0,0,0,b,0,rh,0,0,th] [J7,P8,j3,j4,S0,S1,M0,I8,(_l (_k 0) D2),y0o] 0x28531aed501c31 (by decide +kernel) bn vn so re t2 nd h1 h5 h6 h8
          ·exact H3 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh] [G4,J7,S2,j4,D0,D6,S1,M0,V7,V4,_rR] 0x70f24ecf973e0cbe3267c7c701071 (by decide +kernel) ii bn eu re A g0 nd h1 zd t4 h8
         ·exact H3 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh,0,0,th] [G4,J7,S2,j3,j4,S0,D0,D6,S1,M0,(_l (_k 0) D2),(_l (_k 1) K4)] 0x1648a06c0bc1412 (by decide +kernel) ii bn eu so re t2 A g0 nd h1 h6 h7
      ·obtain h5|h5:=lt_or_ge e 1
       ·exact H3 _E [G4,J7,j3,D0,D6,S1,V7,_rq,_r3] 0x16cc724b1901e4e1c69181fa0f81852 (by decide +kernel) ii bn so A g0 nd zd zw h5
       ·obtain h6|h6:=lt_or_ge th 0
        ·obtain h7|h7:=lt_or_ge rh 1
         ·exact H3 [r,w,e,k,0,0,0,0,0,0,0,0,0,0,0,rh,0,0,th] [S2,j4,S0,_rq,y0d,P7] 0x535d4d31f480f00c41 (by decide +kernel) eu re t2 zw h6 h7
         ·obtain h8|h8:=lt_or_ge th (-1:ℤ)
          ·exact H3 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,0,0,0,th] [G4,J7,S2,j3,M6,S0,D0,D6,S1,_rq,(_t D2 (_k (-1)))] 0x16dc6ef31bc7c324de348c12281852 (by decide +kernel) ii bn eu so dlo t2 A g0 nd zw h8
          ·obtain h9|h9:=lt_or_ge D 0
           ·obtain rR|rR:=lt_or_ge k 1
            ·exact H3 [r,w,e,k,i,v,0,0,0,0,0,0,0,b,0,rh,0,0,th] [J7,P8,j3,j4,S0,S1,I8,V3,(_l (_k (-1)) D2),y0o] 0x2853e5ed501831 (by decide +kernel) bn vn so re t2 nd h5 h7 h8 rR
            ·exact H3 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh] [G4,J7,S2,M6,j4,D0,D6,S1,V7,V3,_rR] 0x393c9ab222c75267c7c701471 (by decide +kernel) ii bn eu dlo re A g0 nd zd h7 rR
           ·exact H3 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh,0,0,th] [G4,J7,S2,j3,j4,S0,D0,D6,S1,V3,(_l (_k (-1)) D2),V4] 0x1648a06c0bc1412 (by decide +kernel) ii bn eu so re t2 A g0 nd h7 h8 h9
        ·obtain h7|h7:=lt_or_ge zh 0
         ·exact H3 [r,w,0,k,0,0,0,0,0,0,0,0,0,0,0,0,0,0,th,0,0,0,0,0,0,0,0,0,0,0,0,zh] [S0,E0,(_l (_k 0) D2),(_t I0 (_k 0))] 0x2cd00411 (by decide +kernel) t2 t4 h6 h7
         ·exact H3 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,zh] [G4,J7,S2,j4,D0,D6,_ru,S1,M0,V7,E0,(_l (_k 0) I0)] 0xca4f87dc4f9b46bce4b01061 (by decide +kernel) ii bn eu re A g0 wi nd h1 zd t4 h7
  ·exact J5 _E 16 (Z7 0 (z4 D0) (z4 J7) (z4 M6) (z4 D6) p8 j0 (z4 P5) (z4 y2S) j9 (z4 j3) (D9 (z4 V4) _FS) S8 (D9 (z4 T7) (z4 V7)) (D9 (z4 I9) (D9 (z4 _rl) (z4 _r6))) (D9 (z4 I9) (P3 (z4 _rB) (z4 _rE))) D5) (H7 0x61b1f6d1238d2306f41f060651c367a58d36443a77e3dd95a658b80040c1a1c367a58d364438fd63dd9c2f81707da36091ca0d01fd0e0e1b3d2c9ff221c7bb21ecad32d1cb17000918e1b27fc88720ac87b37dc8c7a8b824001ca0e03c186cb131eece17c0b83ed1b0488503fa1c6323d7962643d95a658b80030c1e05030dd42e1c000c6c647af2f4c82b2e1c001460e061b2c4c7bb385f02e0cb46c122158c8f5e589905670be05c1968d824528380a030) ⟨⟨⟨⟨A,bn⟩,⟨dlo,g0⟩⟩,⟨⟨ii,iv⟩,⟨ki,nd⟩⟩⟩,⟨⟨⟨rn,so⟩,⟨(Or.imp id (fun _=>trivial)) t4,wi⟩⟩,⟨⟨zd,zk⟩,⟨zv,zw⟩⟩⟩⟩ (by decide +kernel)
 have gp:16<=g:=by clear*-ge gd;omega
 have ve:v<=e:=by clear*-ve iv ii en;omega
 rcases ht with ⟨gr,HZ,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·omega
 ·have rv:v=0\/2<=r:=by clear*-vr vn iv ii;omega
  obtain h0|h0:=lt_or_ge rh 0
  ·exact H3 [r,0,e,0,0,0,0,0,0,0,0,0,0,0,0,rh] [S2,_rn,j4,(_t X8 (_k 0))] 0xd43217c8cf00831 (by decide +kernel) eu rn re h0
  ·obtain h1|h1:=lt_or_ge e 1
   ·exact H3 _E [G4,J7,_rn,j3,D0,C8,_rz,K9,C9,_r3] 0xa8641fa3667bb92763e1e05e0e281062 (by decide +kernel) ii bn rn so A gp ve kn lg h1
   ·obtain h2|h2:=lt_or_ge D 8
    ·obtain h3|h3:=lt_or_ge k 0
     ·exact H3 [r,w,e,k,i,v,0,0,0,0,0,0,0,b,0,rh] [J7,P8,_rg,j3,j4,K9,M0,I8,(_t L5 (_k 0))] 0x2c1d1a731aca7f2d8c7c33e7d4db01c81 (by decide +kernel) bn vn iv so re kn h0 h1 h3
     ·obtain rv|rv:=rv
      ·obtain h5|h5:=lt_or_ge i 1
       ·obtain h6|h6:=lt_or_ge rh 1
        ·exact H3 [r,0,e,0,i,0,g,0,0,0,0,0,0,0,D,rh] [S2,j4,C8,C9,(_t K4 (_k 8)),_rS,P7] 0x537c62301421 (by decide +kernel) eu re gp lg h2 h5 h6
        ·obtain h7|h7:=lt_or_ge D 7
         ·exact H3 _E [G4,J7,S2,j3,D0,C8,K9,C9,I9,y0P] 0x41f92f67298fc63e1e05e0c281062 (by decide +kernel) ii bn eu so A gp kn lg rv h7
         ·obtain h8|h8:=lt_or_ge gh 2
          ·exact H3 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh,0,0,0,0,0,gh] [G4,J7,S2,j3,j4,K7,D0,K9,I9,V3,(_l (_k 7) K4),V8] 0x12f63a96267d1936e3e1e05e0e281872 (by decide +kernel) ii bn eu so re gt A kn rv h6 h7 h8
          ·exact H3 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,0,0,0,0,0,0,gh] [G4,J7,S2,j3,K7,D0,K9,C9,(_t K4 (_k 8)),I9,V9] 0x8df916e2dd8fc63e1e05e0c281462 (by decide +kernel) ii bn eu so gt A kn lg h2 rv h8
       ·exact H3 _E [J7,S2,j3,D0,C8,C9,y1O,I9,_rC] 0x1713aecdf7222c84b203c93700c71 (by decide +kernel) bn eu so A gp lg h3 rv h5
      ·obtain h5|h5:=lt_or_ge i 1
       ·obtain h6|h6:=lt_or_ge rh 1
        ·exact H3 [r,0,e,0,0,0,0,0,0,0,0,0,0,0,0,rh] [S2,j4,_rB,P7] 0x350c7d00821 (by decide +kernel) eu re rv h6
        ·obtain h7|h7:=lt_or_ge D 7
         ·obtain h8|h8:=lt_or_ge v 1
          ·exact H3 _E [G4,J7,S2,j3,D0,C8,K9,C9,y0P,y0p] 0x41fa37e3f1916e3e1e05e0c281062 (by decide +kernel) ii bn eu so A gp kn lg h7 h8
          ·obtain h9|h9:=lt_or_ge rh 2
           ·exact H3 [r,0,e,0,i,0,g,0,0,0,0,0,0,0,D,rh] [S2,j4,C8,C9,_rS,y0P,(_t X8 (_k 2))] 0x3e9c62301021 (by decide +kernel) eu re gp lg h5 h7 h9
           ·obtain rR|rR:=lt_or_ge D 6
            ·obtain lW|lW:=lt_or_ge rh 3
             ·exact H3 [r,0,e,0,i,0,g,0,0,0,0,0,0,0,D,rh] [S2,j4,C8,C9,_rS,(_t K4 (_k 6)),(_t X8 (_k 3))] 0x3e9c62301021 (by decide +kernel) eu re gp lg h5 rR lW
             ·obtain qG|qG:=lt_or_ge D 5
              ·obtain DW|DW:=lt_or_ge rh 4
               ·exact H3 [r,0,e,0,i,0,g,0,0,0,0,0,0,0,D,rh] [S2,j4,C8,C9,_rS,(_t K4 (_k 5)),(_t X8 (_k 4))] 0x3e9c62301021 (by decide +kernel) eu re gp lg h5 qG DW
               ·exact H3 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh] [G4,J7,_rg,S2,j3,j4,D0,C8,K9,C9,(_l (_k 4) X8)] 0xa66571a38e8e19c964c7e05e10281862 (by decide +kernel) ii bn iv eu so re A gp kn lg DW
              ·obtain DW|DW:=lt_or_ge gh 2
               ·exact H3 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh,0,0,0,0,0,gh] [G4,J7,S2,j3,j4,K7,D0,_rz,K9,(_l (_k 3) X8),(_l (_k 5) K4),V8] 0x11163a96267d1936e3e1e05e10281872 (by decide +kernel) ii bn eu so re gt A ve kn lW qG DW
               ·exact H3 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,0,0,0,0,0,0,gh] [G4,J7,S2,j3,K7,D0,_rz,K9,C9,(_t K4 (_k 6)),V9] 0x49d9ca62dd8f5e3e1e05e0e281462 (by decide +kernel) ii bn eu so gt A ve kn lg rR DW
            ·obtain lW|lW:=lt_or_ge gh 2
             ·exact H3 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh,0,0,0,0,0,gh] [G4,J7,S2,j3,j4,K7,D0,_rz,K9,(_l (_k 2) X8),(_l (_k 6) K4),V8] 0x11163a96267d1936e3e1e05e10281872 (by decide +kernel) ii bn eu so re gt A ve kn h9 rR lW
             ·exact H3 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,0,0,0,0,0,0,gh] [G4,J7,S2,j3,K7,D0,_rz,K9,C9,y0P,V9] 0x49d9ca62dd8f5e3e1e05e0e281462 (by decide +kernel) ii bn eu so gt A ve kn lg h7 lW
         ·obtain h8|h8:=lt_or_ge gh 2
          ·obtain h9|h9:=lt_or_ge v 1
           ·exact H3 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh,0,0,0,0,0,gh] [G4,J7,S2,j3,j4,K7,D0,K9,V3,(_l (_k 7) K4),V8,y0p] 0x2d997c62c98fbe3e1e05e0e281862 (by decide +kernel) ii bn eu so re gt A kn h6 h7 h8 h9
           ·obtain rR|rR:=lt_or_ge k 3
            ·exact H3 [r,w,e,k,i,v,0,0,0,0,0,0,0,b,0,rh] [J7,j3,j4,K9,I8,_rS,V3,y0c,y2W] 0x351cc6b472ca7f2d8ca47539d4e301081 (by decide +kernel) bn so re kn h1 h5 h6 h9 rR
            ·exact H3 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh,0,0,0,0,0,gh] [G4,J7,_rg,S2,j4,K7,D0,K9,V3,(_l (_k 7) K4),V8,y2N] 0x14cc5b32f8c593210ca8b01861 (by decide +kernel) ii bn iv eu re gt A kn h6 h7 h8 rR
          ·exact H3 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,0,0,0,0,0,0,gh] [G4,J7,S2,j3,K7,D0,_rz,K9,C9,(_t K4 (_k 8)),V9] 0x49d9ca62dd8f5e3e1e05e0e281462 (by decide +kernel) ii bn eu so gt A ve kn lg h2 h8
       ·exact H3 _E [J7,_rg,S2,j3,D0,C8,C9,y1O,_rC] 0xb63284c83f2dbc651f0c8db01071 (by decide +kernel) bn iv eu so A gp lg h3 h5
    ·obtain h3|h3:=lt_or_ge gh 2
     ·obtain rv|rv:=rv
      ·exact H3 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh,0,0,0,0,0,gh] [G4,J7,S2,j3,j4,K7,D0,K9,M0,(_l (_k 8) K4),V8,I9] 0x2d997c62c98fbe3e1e05e0e281862 (by decide +kernel) ii bn eu so re gt A kn h0 h2 h3 rv
      ·exact H3 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,0,0,0,0,0,0,gh] [G4,J7,_rg,S2,j3,K7,D0,K9,(_l (_k 8) K4),V8,_rB] 0xa667bda9d64db90064c7e05e0e281862 (by decide +kernel) ii bn iv eu so gt A kn h2 h3 rv
     ·obtain rv|rv:=rv
      ·exact H3 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh,0,0,0,0,0,gh] [G4,J7,S2,j3,j4,K7,D0,K9,C9,M0,V9,I9] 0xea8dd9cae8d98fbe3e1e05e0e281872 (by decide +kernel) ii bn eu so re gt A kn lg h0 h3 rv
      ·obtain h5|h5:=lt_or_ge i 1
       ·obtain h6|h6:=lt_or_ge v 1
        ·exact H3 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,0,0,0,0,0,0,gh] [G4,J7,S2,j3,K7,D0,K9,C9,V9,_rB,y0p] 0x23a68db8f968e799e63e1e05e0c281472 (by decide +kernel) ii bn eu so gt A kn lg h3 rv h6
        ·obtain h7|h7:=lt_or_ge rh 1
         ·exact H3 [r,0,e,0,0,0,0,0,0,0,0,0,0,0,0,rh] [S2,j4,_rB,P7] 0x350c7d00821 (by decide +kernel) eu re rv h7
         ·exact H3 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh,0,0,0,0,0,gh] [G4,J7,S2,j3,j4,K7,D0,_rz,K9,C9,V9,V3] 0x445a37672b9f568cd9c963e1e05e10281882 (by decide +kernel) ii bn eu so re gt A ve kn lg h3 h7
       ·exact H3 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,0,0,0,0,0,0,gh] [J7,_rg,S2,j3,K7,D0,K9,C9,V9,_rB,_rC] 0x2d8ca13474d1b71f2d0239e3e1e05e0c281482 (by decide +kernel) bn iv eu so gt A kn lg h3 rv h5
 ·have va:v=0\/a=1:=by clear*-va vn iv ii;omega
  obtain t4|t4:=t4
  ·exact H3 _E [G4,J7,S2,j3,_rG,D0,C8,M7,_rM,_rQ,V4] 0x573283cb13475c9033efe62e0988b81462 (by decide +kernel) ii bn eu so an A gp wm wv wp t4
  ·obtain h1|h1:=lt_or_ge rh 5
   ·exact H3 [r,w,e,0,i,v,g,0,0,0,0,0,a,0,0,rh] [P8,_rg,S2,_rG,j4,C8,M7,_rM,(_t X8 (_k 5))] 0x294ca1320fcf8f319c8373ebd4ef01c81 (by decide +kernel) vn iv eu an re gp wm wv h1
   ·obtain h2|h2:=lt_or_ge i 1
    ·obtain h3|h3:=lt_or_ge e 1
     ·exact H3 _E [G4,J7,P8,j3,_rG,M6,D0,C8,M7,_rM,_r3] 0x16c97964b79a965718fa63e1a3b7a0d827f8fc2082 (by decide +kernel) ii bn vn so an dlo A gp wm wv h3
     ·obtain h4|h4:=lt_or_ge th 11
      ·obtain h5|h5:=lt_or_ge rh 6
       ·exact H3 [r,w,e,k,i,v,g,0,0,0,0,0,a,b,0,rh,0,0,th] [J7,P8,S2,j3,_rG,j4,S0,C8,M7,_rS,(_t D2 (_k 11)),(_t X8 (_k 6))] 0xb07284c96f2b8cccf31bd4f753cd06f46acb6300cb1 (by decide +kernel) bn vn eu so an re t2 gp wm h2 h4 h5
       ·obtain va|va:=va
        ·obtain h7|h7:=lt_or_ge th 10
         ·exact H3 [r,w,e,k,i,v,g,0,0,0,0,0,a,b,D,rh,0,0,th] [G4,J7,S2,j3,_rG,M6,j4,S0,D0,M7,y0Q,I9,(_t D2 (_k 10))] 0x15ccd4b471d1e31f7d1df1f0cecbd46e13281c82 (by decide +kernel) ii bn eu so an dlo re t2 A wm h5 va h7
         ·obtain h8|h8:=lt_or_ge zh 5
          ·exact H3 [r,w,0,k,0,0,0,0,0,0,0,0,0,0,0,0,0,0,th,0,0,0,0,0,0,0,0,0,0,0,0,zh] [S0,E0,(_l (_k 10) D2),(_t I0 (_k 5))] 0x2cd00411 (by decide +kernel) t2 t4 h7 h8
          ·exact H3 [r,w,0,k,0,0,0,0,0,0,0,0,0,0,0,0,0,0,th,0,0,0,0,0,0,0,0,0,0,0,0,zh] [S0,E0,(_t D2 (_k 11)),(_l (_k 5) I0)] 0x14ff53ec78340431 (by decide +kernel) t2 t4 h4 h8
        ·exact H3 [r,w,e,k,i,v,g,0,0,0,0,0,a,b,D,rh,0,0,th] [G4,J7,_rg,S2,j3,M6,j4,S0,D0,M7,(_t D2 (_k 11)),y0Q,P6] 0x14ccd4b31bcfab478d15b263cecbd46e13281c82 (by decide +kernel) ii bn iv eu so dlo re t2 A wm h4 h5 va
      ·obtain va|va:=va
       ·obtain h6|h6:=lt_or_ge gh 2
        ·obtain h7|h7:=lt_or_ge D 0
         ·obtain h8|h8:=lt_or_ge k 12
          ·exact H3 [r,w,e,k,i,0,g,0,0,0,0,0,0,0,0,rh,0,0,th,0,0,gh] [j4,K7,S0,_rQ,(_l (_k 5) X8),_rS,I8,(_l (_k 11) D2),V8,(_t L5 (_k 12))] 0x150f351cc73542d5072c8cd3b468d50300c91 (by decide +kernel) re gt t2 wp h1 h2 h3 h4 h6 h8
          ·exact H3 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh,0,0,0,0,0,gh] [G4,J7,S2,M6,j4,K7,D0,_rQ,(_l (_k 5) X8),I9,V8,(_l (_k 12) L5)] 0x1c9e2d9916e2c9a2ae465e11182c71 (by decide +kernel) ii bn eu dlo re gt A wp h1 va h6 h8
         ·exact H3 [r,w,e,k,i,v,g,0,0,0,0,0,a,b,D,0,0,0,th] [G4,J7,S2,j3,_rG,S0,D0,M7,_rM,_rQ,(_l (_k 11) D2),V4] 0x5731bdcf9f479cd04dc5c11f8dc1c43 (by decide +kernel) ii bn eu so an t2 A wm wv wp h4 h7
        ·exact H3 [r,w,e,k,i,v,g,0,0,0,0,0,a,b,D,0,0,0,0,0,0,gh] [G4,J7,S2,j3,_rG,M6,K7,D0,M7,_rM,_rQ,V9] 0x15ccd4b3ecd517544cb173efe62e0a88b81c72 (by decide +kernel) ii bn eu so an dlo gt A wm wv wp h6
       ·obtain h6|h6:=lt_or_ge v 1
        ·obtain h7|h7:=lt_or_ge rh 6
         ·exact H3 [r,w,e,0,i,0,g,0,0,0,0,0,a,0,0,rh] [S2,j4,C8,M7,_rQ,_rS,P6,(_t X8 (_k 6))] 0x85f335cd472bcd51f356d51b01071 (by decide +kernel) eu re gp wm wp h2 va h7
         ·obtain h8|h8:=lt_or_ge th 13
          ·exact H3 [r,w,e,k,i,v,g,0,0,0,0,0,a,b,D,rh,0,0,th] [G4,J7,S2,j3,M6,j4,S0,D0,M7,P6,y0p,y0Q,(_t D2 (_k 13))] 0x16dcfb733ccfab470d1df1f0d523d46e11281882 (by decide +kernel) ii bn eu so dlo re t2 A wm va h6 h7 h8
          ·exact H3 [r,w,e,k,i,v,g,0,0,0,0,0,a,b,D,0,0,0,th] [G4,J7,S2,j3,M6,S0,D0,M7,_rQ,P6,y0p,(_l (_k 13) D2)] 0xb6e7db99e68cf8f867cfa3cf682278fc1c72 (by decide +kernel) ii bn eu so dlo t2 A wm wp va h6 h8
        ·obtain h7|h7:=lt_or_ge rh 6
         ·exact H3 [r,w,e,0,i,v,g,0,0,0,0,0,a,0,0,rh] [S2,j4,C8,M7,_rM,_rS,P6,y0c,(_t X8 (_k 6))] 0x217ccd7472cf8f356cd47263d52741881 (by decide +kernel) eu re gp wm wv h2 va h6 h7
         ·obtain h8|h8:=lt_or_ge gh 2
          ·exact H3 [r,w,e,k,i,v,g,0,0,0,0,0,a,b,D,rh,0,0,th,0,0,gh] [G4,J7,S2,M6,j4,K7,S0,D0,_rz,M7,(_l (_k 11) D2),P6,y0Q,V8] 0x393c97b52cd53754cd19b54bc9b71f6d52b01cb1 (by decide +kernel) ii bn eu dlo re gt t2 A ve wm h4 va h7 h8
          ·exact H3 [r,w,e,k,i,v,g,0,0,0,0,0,a,b,D,0,0,0,0,0,0,gh] [G4,J7,S2,j3,M6,K7,D0,M7,_rM,P6,y0c,V9] 0xb6e7dbaa767d99cae3e1a3b7a0d823f8fc1c72 (by decide +kernel) ii bn eu so dlo gt A wm wv va h6 h8
    ·obtain h3|h3:=lt_or_ge th 10
     ·exact H3 [r,w,e,k,i,v,g,0,0,0,0,0,a,b,D,0,0,0,th] [J7,_rg,S2,j3,_rG,M6,S0,D0,C8,M7,_rC,(_t D2 (_k 10))] 0x5b194264b79a96631a0391c7c3236e348e12681c92 (by decide +kernel) bn iv eu so an dlo t2 A gp wm h2 h3
     ·obtain h4|h4:=lt_or_ge e 1
      ·exact H3 _E [J7,P8,j3,_rG,M6,D0,C8,M7,_rM,_rC,_r3] 0x5b1960e7d79f26507aaa4079e4fa0d823f8fc1c82 (by decide +kernel) bn vn so an dlo A gp wm wv h2 h4
      ·obtain h5|h5:=lt_or_ge zh 5
       ·exact H3 [r,w,0,k,0,0,0,0,0,0,0,0,0,0,0,0,0,0,th,0,0,0,0,0,0,0,0,0,0,0,0,zh] [S0,E0,(_l (_k 10) D2),(_t I0 (_k 5))] 0x2cd00411 (by decide +kernel) t2 t4 h3 h5
       ·obtain h6|h6:=lt_or_ge gh 2
        ·exact H3 [r,w,e,k,i,v,g,0,0,0,0,0,0,b,D,rh,0,0,0,0,0,gh,0,0,0,0,0,0,0,0,0,zh] [J7,S2,j3,M6,j4,K7,D0,_rM,E0,(_l (_k 5) X8),_rC,(_l (_k 5) I0),V8] 0x171393c75220cf9b54fc9b72a2cd2f8c6e10081892 (by decide +kernel) bn eu so dlo re gt A wv t4 h1 h2 h5 h6
        ·exact H3 [r,w,e,k,i,v,g,0,0,0,0,0,a,b,D,0,0,0,0,0,0,gh] [J7,S2,j3,_rG,M6,K7,D0,M7,_rM,_rQ,_rC,V9] 0x5c4faf3e4c8833ecce57475c90334be62e0988b81892 (by decide +kernel) bn eu so an dlo gt A wm wv wp h2 h6
def dCN:Kc:=⟨4245,6441,-3179,-130,-6426,10005,2,6429,0⟩
theorem iKh {j l:ℕ} (lj:l+3<=j) (hl:l=1):dCN.bP9 1094 j l:=by
 refine⟨by decide,by decide,by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor bonus
 let _E:List Int:=[r,w,e,k,i,v,g,2^l * D,2^l,(r-e)/2,cash,0,a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,g/16,0,0,0,0,(g-(2^l * D))/2,(k-r + w-2)/4,(k-r + w)/2]
 obtain⟨hp,lo,gg,dd,tt,stp,ng⟩:=Q8 ft lj
 have pd:2∣(2:ℤ)^l:=show (2:ℤ)^1∣2^l from pow_dvd_pow _ (by omega)
 have C1:2∣(2:ℤ)^l:=dvd_trans (by decide:(2:ℤ)∣2) pd
 have gd:16∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g->8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(2:ℤ)^l=2:=by rw[hl];decide
 have z7 (hn:(2:ℤ)^l*D<0):=(ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [Kc.value,dCN,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false,if_false]
  have O:0<=i:=ii
  have B:0<=v:=vn
  have s:i+v<=1:=iv
  have U:e<=1:=eu
  have P:0<=r:=rn
  have V:0<=k+i:=j1 ki
  have K:0<=cash:=pos
  have Q:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have L:2<=((2:ℤ)^l)/\((2:ℤ)^l)<=2:=w8 lh
  have S:r-e<=2*((r-e)/2)/\2*((r-e)/2)<=r-e:=w4 er
  have F:k-r+w <=-((2:ℤ)^l)\/((2:ℤ)^l)<=k-r+w\/k-r+w<=0/\0<=k-r+w:=J4 stp
  have G:g<=0/\0<=g:=aqa g0
  have N:w<=r+i:=wi
  have T:0<=w \/ -w<=k:=H9 zero
  have f:v<=0\/2<=r/\w<=0:=J9 ii iv vn z3
  have E:i+v<=0\/e<=0:=G8 ii iv vn en eu nd
  have M:r<=0\/2<=r\/w<=0\/2<=w\/k<=1:=N4 sh
  have C:r-k-w<=((2:ℤ)^l*D)\/k-r+w<=((2:ℤ)^l*D):=G1 zl
  have A:k<=1\/1<=r\/w <=-1\/1<=w\/1<=i\/1<=v\/4<=cash:=by clear*-bonus rn g0 ii iv vn eu en;omega
  have W:0<=((2:ℤ)^l*D)\/k-r+w-2<=2*2*((k-r+w-2)/4)/\2*2*((k-r+w-2)/4)<=k-r+w-2:=p7 z7 lh
  by_contra! hn
  have H:1+(4245)*k+(6441)*r+(-3179)*e+(-130)*w+(-6426)*g+(10005)*i+(2)*v+(6429)*((2:ℤ)^l*D)+(1094)*cash<=0:=by clear*-hn g0;omega
  exact J5 _E 23 (y9 11 (y9 5 (y9 2 (D4 0 y0m L3) (w0 2 Q1 C5 X4)) (y9 8 (w0 5 K1 (z4 y0J) j7) (w0 8 (z4 y0D) (z4 y1I) N8))) (y9 17 (y9 14 (w0 11 S8 p8 j9) (w0 14 H1 L1 L2)) (y9 20 (w0 17 D5 j6 H4) (w0 20 G3 G2 j0)))) (H7 0x2ed226ce51f5c89f01851852b39512fa74061060504109e5ed394967bc030a3164e58d94ce609931e088a30010b938202959ca50592cf780614614010900017270301f101947979f469378030830000c88000c6800080b3e44d9ca3e7913e030a30200f68a0a6da2a9e9d018418f4f2c1c9b734ced3cbc030e304fa0004f20000fa000f2f3c8d26f2f00c28c0000da0004aa00020a6963644d94ce728f9e44f80c38c0829b68a0b2d5ef00c28c2802120002e4e060117690164f3a26644f90ce030c30b3f68d1b227c061060427d21dc9e731fc79f2c7c867018718b27b94b1b304c9e72a9c8670587180085c9c1007c40651e5c1104600019100018d00010167c80b279caa7227c8670186181002052b279c91344be9d018518141042797b49e7244c967bc030c3164e9296364f394ce609954e098e30010b938200848000b938a564f38fae553d3a030a31e9e583936e699bda4f38fae5abde01891827d00027900007d0007970441180001b4000954000412518ecb1b279ca67244c7cf227c0620604010900017270200c07b54db44899417780614604240005c9c0c14044) ⟨⟨⟨⟨A,B⟩,⟨C,⟨E,F⟩⟩⟩,⟨⟨G.1,⟨H,K⟩⟩,⟨L.1,⟨L.2,M⟩⟩⟩⟩,⟨⟨⟨N,⟨O,P⟩⟩,⟨Q,⟨S.1,S.2⟩⟩⟩,⟨⟨T,⟨U,V⟩⟩,⟨(Or.imp id (fun _=>trivial)) W,⟨f,s⟩⟩⟩⟩⟩ (by decide +kernel)
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,HZ,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have B:0<=i:=ii
  have C:0<=v:=vn
  have E:e<=1:=eu
  have N:0<=k+i:=j1 ki
  have F:4*v-3*i<=2*k-w:=w6 so bn
  have G:0<=cash:=pos
  have H:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have K:2<=((2:ℤ)^l)/\((2:ℤ)^l)<=2:=w8 lh
  have L:8*((2:ℤ)^l)<=g:=upp
  have O:g<=r:=gr
  have A:5*g<=4*r\/2*g<=w+r:=fd
  by_contra! hn
  have M:1+(4245)*k+(6441)*r+(-3179)*e+(-130)*w+(-6426)*g+(10005)*i+(2)*v+(6429)*((2:ℤ)^l*D)+(1094)*cash<=0:=by clear*-hn;omega
  exact J5 _E 12 (y9 6 (y9 3 (w0 0 N6 p8 L3) (w0 3 j6 p5 j7)) (y9 9 (w0 6 H1 (z4 y0D) L8) (w0 9 (z4 y0J) H4 X5))) (H7 0x321cbcb211cb0b2bac9db318c7d71fbd3cf041250c6439796423961657593b663199664cf931e4824a1800) ⟨⟨⟨A,⟨B,C⟩⟩,⟨E,⟨F,G⟩⟩⟩,⟨⟨H,⟨K.1,L⟩⟩,⟨M,⟨N,O⟩⟩⟩⟩ (by decide +kernel)
 ·have V:0<=i:=ii
  have B:0<=v:=vn
  have W:i+v<=1:=iv
  have G:e<=1:=eu
  have c:0<=r:=rn
  have f:0<=k+i:=j1 ki
  have C:4*v-3*i<=2*k-w:=w6 so bn
  have H:0<=cash:=pos
  have K:2<=((2:ℤ)^l)/\((2:ℤ)^l)<=2:=w8 lh
  have L:r-e<=2*((r-e)/2)/\2*((r-e)/2)<=r-e:=w4 er
  have M:8*((2:ℤ)^l)<=g:=upp
  have N:k<=r-w/\r-w<=k:=aqa kn
  have A:g-((2:ℤ)^l*D)<=r+i:=lg
  have O:g-((2:ℤ)^l*D)<=2*((g-(2:ℤ)^l*D)/2)/\2*((g-(2:ℤ)^l*D)/2)<=g-((2:ℤ)^l*D):=by clear*-ds gd ii iv vn eu en;omega
  by_contra! hn
  have P:1+(4245)*k+(6441)*r+(-3179)*e+(-130)*w+(-6426)*g+(10005)*i+(2)*v+(6429)*((2:ℤ)^l*D)+(1094)*cash<=0:=by clear*-hn;omega
  exact J5 _E 18 (y9 9 (y9 4 (G0 0 X6 L3 p5 j6) (y9 6 (D4 4 j7 (z4 y0D)) (w0 6 L1 L2 L8))) (y9 13 (G0 9 E7 N5 (z4 (_l (_s S3 X1) (_m 2 y2a))) (z4 y2Z)) (y9 15 (D4 13 (z4 y0J) p8) (w0 15 j0 j9 H4)))) (H7 0x2e5160c9c72b9c80f1f2cce703471ae5160c91f1f8cd1f339c80f141bf20660a1ca274cf53211ce1f347d137030618008489cb07160ca673d4d3d7347c783203c506fc819828828008482c008504cb073b7cc333d4c80f29cd137030718000483cb07160cacb2d0c80f247d3d31e8c783221c0d286002139f274c847387c100c60001227) ⟨⟨⟨⟨A,B⟩,⟨C,G⟩⟩,⟨⟨H,K.1⟩,⟨L.1,⟨L.2,M⟩⟩⟩⟩,⟨⟨⟨N.1,N.2⟩,⟨O.1,O.2⟩⟩,⟨⟨P,V⟩,⟨W,⟨c,f⟩⟩⟩⟩⟩ (by decide +kernel)
 ·have U:0<=i:=ii
  have E:0<=v:=vn
  have s:i+v<=1:=iv
  have x:0<=e:=en
  have K:e<=1:=eu
  have M:4*v-3*i<=2*k-w:=w6 so bn
  have N:0<=cash:=pos
  have F:0<=a:=an
  have S:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have G:2<=((2:ℤ)^l)/\((2:ℤ)^l)<=2:=w8 lh
  have L:r-e<=2*((r-e)/2)/\2*((r-e)/2)<=r-e:=w4 er
  have f:k-r+w<=2*((k-r+w)/2)/\2*((k-r+w)/2)<=k-r+w:=by clear*-td ii iv vn eu en;omega
  have O:g<=8*2*(g/16)/\8*2*(g/16)<=g:=by clear*-gd ii iv vn eu en;omega
  have W:8*((2:ℤ)^l)<=g:=upp
  have H:w<=2*g+a-r/\2*g+a-r<=w:=aqa wm
  have q:w<=2*r+i-4*v:=wv
  have V:5*w<=4*g+4*r-2*e+5*i+2:=wp
  have P:0<=((2:ℤ)^l*D)\/k-r+w-2<=2*2*((k-r+w-2)/4)/\2*2*((k-r+w-2)/4)<=k-r+w-2:=p7 z7 lh
  by_contra! hn
  have Q:1+(4245)*k+(6441)*r+(-3179)*e+(-130)*w+(-6426)*g+(10005)*i+(2)*v+(6429)*((2:ℤ)^l*D)+(1094)*cash<=0:=by clear*-hn;omega
  exact J5 _E 23 (y9 11 (y9 5 (y9 2 (D4 0 L3 Q0) (w0 2 (z4 y0D) (z4 y1I) G9)) (y9 8 (w0 5 j6 L1 L2) (w0 8 p5 j7 (z4 y26)))) (y9 17 (y9 14 (w0 11 (z4 y27) (D9 (z4 _rx) (P3 (z4 y20) (z4 (_l (_m 4 y2b) (_s (_a (_s L5 L0) L6) (_k 2)))))) (z4 y0J)) (w0 14 H1 p8 Q5)) (y9 20 (w0 17 L8 (z4 (_l (_a (_s L5 L0) L6) (_m 2 y2c))) (z4 y21)) (w0 20 Q4 j0 S9)))) (H7 0x6271abcb83502c987f862c03b0a220d18a189c6af3d6cb83501c95b1f3d403eb50ec298df1d84c828010662c6278253ff261fe18b00ec21117068a514a689dc125f79eb69fd92b647d8fc63e3fc81984c5069450020c459c46527a7ee4c3925e5158aee080e314a689dc129f992b667791ee3f1a7de50f81a50c0082f16529925e515924e9f5930e711949e2bb81048c7ad925e67791ee493a7ce4ad8fc69f182048c0083b16030381e7119526527969e497905e2bb82038c014364e52995265a794566bb9c3e71191be57383048c0043416018324e00430269efa7b674b82418c313c1263f8fc67ab91be4af8a0d98833060e50d0e549949e5a7991e5938aee7ab95a6041230060b938d0e549c125a794be7abfc268362c03b060e50010b858050c5180b0bd38d0e549949e52b8f66519969ff0c580761088b83482830) ⟨⟨⟨⟨E,F⟩,⟨G.1,⟨G.2,H.2⟩⟩⟩,⟨⟨K,⟨L.1,L.2⟩⟩,⟨M,⟨N,O.1⟩⟩⟩⟩,⟨⟨⟨O.2,⟨P,Q⟩⟩,⟨S,⟨U,V⟩⟩⟩,⟨⟨W,⟨f.1,f.2⟩⟩,⟨q,⟨s,x⟩⟩⟩⟩⟩ (by decide +kernel)
set_option maxHeartbeats 14000000
def dFz:Kc:=⟨21,104,-99,20,-99,102,-99,100,100⟩
theorem iUJ {j l:ℕ} (lj:l+3<=j) (hl:l=7):dFz.bP9 11 j l:=by
 refine⟨by decide,by decide,by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor _bonus
 let _E:List Int:=[r,w,e,k,i,v,g,2^l * D,2^l,(r-e)/2,cash,0,a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(k-r + w)/128,g/1024]
 obtain⟨hp,lo,gg,dd,tt,stp,ng⟩:=Q8 ft lj
 have pd:128∣(2:ℤ)^l:=show (2:ℤ)^7∣2^l from pow_dvd_pow _ (by omega)
 have C1:2∣(2:ℤ)^l:=dvd_trans (by decide:(2:ℤ)∣128) pd
 have gd:1024∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g->8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(2:ℤ)^l=128:=by rw[hl];decide
 have z7 (hn:(2:ℤ)^l*D<0):=(ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [Kc.value,dFz,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false,if_false]
  have N:0<=i:=ii
  have m:0<=v:=vn
  have Q:i+v<=1:=iv
  have S:e<=1:=eu
  have K:0<=r:=rn
  have f:0<=k+i:=j1 ki
  have L:4*v-3*i<=2*k-w:=w6 so bn
  have V:8*k-4*w-34-31*i<=cash:=floor
  have F:0<=cash:=pos
  have O:128<=((2:ℤ)^l)/\((2:ℤ)^l)<=128:=w8 lh
  have T:r-e<=2*((r-e)/2)/\2*((r-e)/2)<=r-e:=w4 er
  have A:k-r+w <=-((2:ℤ)^l)\/((2:ℤ)^l)<=k-r+w\/k-r+w<=0/\0<=k-r+w:=J4 stp
  have C:g<=0/\0<=g:=aqa g0
  have W:w<=r+i:=wi
  have H:0<=w \/ -w<=k:=H9 zero
  have M:v<=0\/2<=r/\w<=0:=J9 ii iv vn z3
  have B:i+v<=0\/e<=0:=G8 ii iv vn en eu nd
  have G:r-k-w<=((2:ℤ)^l*D)\/k-r+w<=((2:ℤ)^l*D):=G1 zl
  have U:0<=((2:ℤ)^l*D)\/k-r+w-128<=2*128*((k-r+w-128)/256)/\2*128*((k-r+w-128)/256)<=k-r+w-128:=p7 z7 lh
  by_contra! hn
  have E:1+(21)*k+(104)*r+(-99)*e+(20)*w+(-99)*g+(102)*i+(-99)*v+(100)*((2:ℤ)^l*D)+(100)*0+(11)*cash<=0:=by clear*-hn g0;omega
  exact J5 _E 21 (y9 10 (y9 5 (y9 2 (D4 0 X4 C5) (w0 2 K1 (z4 y2H) j7)) (y9 7 (D4 5 Q1 D5) (w0 7 j9 p5 G2))) (y9 15 (y9 12 (D4 10 p8 (z4 y0G)) (w0 12 j0 j6 L1)) (y9 18 (w0 15 L2 G3 J6) (w0 18 S8 H4 L3)))) (H7 0x261f2e0135ffa00628c9867f2bbd66db7f8660c14600131106577958e3ff8e2044ac9c0a31400189247ff22ac089593814428248080adb1ffcf92aae504e0f0206281590020206247ff1c4089593814528000434000549c04ce7a10ce3dfe21f04083182bbe29db6628cc250a037060850018a95de408671efef88c192c7c102940023a8095f3e4adb206c031860564004758920433900f2c7c10680c528000434000549c0406130f97009affd8031463124947fd80310609020fc6577929e767947eb0e0300c8180030577c4bb6cc51984e1406e0c10a0032202b6c81b2440895938145288e3624b15b63d3947eb0e0300c81800c8c4c4a89f900f3146613a86c0629400021a0002a4e02028987cb804b5f3d7c08f06c0c29462492d7cf5f023c1b0308504991016be56d90367af811e0d81862810d0001527013391e6c883240c8abc793840518c15de5af8fdfb6cc51984a1406e0c14a003152bbcb5f1e0c8671efef88c192c7c103140023a8095f444aab503f164e151860434000549c0406040) ⟨⟨⟨⟨A,B⟩,⟨C.1,⟨E,F⟩⟩⟩,⟨⟨G,H⟩,⟨K,⟨L,M⟩⟩⟩⟩,⟨⟨⟨N,O.1⟩,⟨Q,⟨S,T.1⟩⟩⟩,⟨⟨T.2,⟨(Or.imp id (fun _=>trivial)) U,V⟩⟩,⟨W,⟨f,m⟩⟩⟩⟩⟩ (by decide +kernel)
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,HZ,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have S:0<=i:=ii
  have L:0<=v:=vn
  have B:i+v<=1:=iv
  have M:0<=e:=en
  have N:0<=k+i:=j1 ki
  have O:4*v-3*i<=2*k-w:=w6 so bn
  have C:8*k-4*w-34-31*i<=cash:=floor
  have E:0<=cash:=pos
  have F:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have G:128<=((2:ℤ)^l)/\((2:ℤ)^l)<=128:=w8 lh
  have H:8*((2:ℤ)^l)<=g:=upp
  have P:v<=e:=p4 ii iv vn en ve
  have Q:g<=r:=gr
  have A:5*g<=4*r\/2*g<=w+r:=fd
  by_contra! hn
  have K:1+(21)*k+(104)*r+(-99)*e+(20)*w+(-99)*g+(102)*i+(-99)*v+(100)*((2:ℤ)^l*D)+(100)*e+(11)*cash<=0:=by clear*-hn;omega
  exact J5 _E 14 (y9 7 (y9 3 (w0 0 N6 j0 J6) (G0 3 j7 H1 (z4 y0G) L8)) (y9 10 (w0 7 (z4 y1a) L3 S9) (G0 10 H4 p5 J2 X5))) (H7 0x5f212906e867910fd47c19194660b14afe50cb20dc99f431c88702461800) ⟨⟨⟨A,⟨B,C⟩⟩,⟨⟨E,F⟩,⟨G.1,H⟩⟩⟩,⟨⟨K,⟨L,M⟩⟩,⟨⟨N,O⟩,⟨P,Q⟩⟩⟩⟩ (by decide +kernel)
 ·have O:0<=i:=ii
  have A:i+v<=1:=iv
  have B:0<=r:=rn
  have C:4*v-3*i<=2*k-w:=w6 so bn
  have E:8*k-4*w-34-31*i<=cash:=floor
  have F:0<=cash:=pos
  have G:128<=((2:ℤ)^l)/\((2:ℤ)^l)<=128:=w8 lh
  have H:8*((2:ℤ)^l)<=g:=upp
  have K:v<=e:=p4 ii iv vn en ve
  have L:k<=r-w/\r-w<=k:=aqa kn
  have M:g-((2:ℤ)^l*D)<=r+i:=lg
  by_contra! hn
  have N:1+(21)*k+(104)*r+(-99)*e+(20)*w+(-99)*g+(102)*i+(-99)*v+(100)*((2:ℤ)^l*D)+(100)*e+(11)*cash<=0:=by clear*-hn;omega
  exact H3 _E [y1a,y0G,_rr,_rg,_rz,_rO,_rV,_rn,_rc,_rW,_rh] 0x46b99ae3f19a2e893aa8e4edaa87242704cce2f047071981483 (by decide +kernel) N G.1 H A K L.2 M B C E F
 ·have E:0<=i:=ii
  have S:0<=v:=vn
  have W:i+v<=1:=iv
  have F:0<=e:=en
  have G:4*v-3*i<=2*k-w:=w6 so bn
  have c:8*k-4*w-34-31*i<=cash:=floor
  have H:0<=cash:=pos
  have K:0<=a:=an
  have L:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have A:128<=((2:ℤ)^l)/\((2:ℤ)^l)<=128:=w8 lh
  have T:k-r+w<=128*((k-r+w)/128)/\128*((k-r+w)/128)<=k-r+w:=by clear*-td ii iv vn eu en;omega
  have U:g<=8*128*(g/1024)/\8*128*(g/1024)<=g:=by clear*-gd ii iv vn eu en;omega
  have V:8*((2:ℤ)^l)<=g:=upp
  have f:v<=e:=p4 ii iv vn en ve
  have M:w<=2*g+a-r/\2*g+a-r<=w:=aqa wm
  have N:w<=2*r+i-4*v:=wv
  have O:5*w<=4*g+4*r-2*e+5*i+2:=wp
  have B:0<=((2:ℤ)^l*D)\/k-r+w-128<=2*128*((k-r+w-128)/256)/\2*128*((k-r+w-128)/256)<=k-r+w-128:=p7 z7 lh
  by_contra! hn
  have C:1+(21)*k+(104)*r+(-99)*e+(20)*w+(-99)*g+(102)*i+(-99)*v+(100)*((2:ℤ)^l*D)+(100)*e+(11)*cash<=0:=by clear*-hn;omega
  exact J5 _E 22 (y9 11 (y9 5 (y9 2 (D4 0 (z4 y0G) (z4 (_l U5 (_k 128)))) (w0 2 G3 (z4 y1a) p8)) (y9 8 (w0 5 S9 p5 j7) (w0 8 Q0 H1 G9))) (y9 16 (y9 13 (D4 11 Q4 Q5) (w0 13 L3 (z4 (_l (_a (_s L5 L0) L6) (_m 128 y2e))) (z4 (_l (_m 128 y2e) (_a (_s L5 L0) L6))))) (y9 19 (w0 16 (z4 (_l S3 (_m 1024 y2f))) (z4 (_l (_m 1024 y2f) S3)) L8) (w0 19 j0 J6 J2)))) (H7 0x260cd4f2a0cc533d8c91750bcb4f200d14350ae81b067d1f031651306541922e6e19486a13a846a0fa836763a82f047c29a0d830b280105ecc813353ca83314cf63245cdc32f5d4132dac9c39223075d09c1459402c2d5e409913e6a798a67b197ae401a28663b908f747c2b48d830a2808) ⟨⟨⟨⟨A.1,A.2⟩,⟨(Or.imp id (fun _=>trivial)) B,⟨C,E⟩⟩⟩,⟨⟨F,⟨G,H⟩⟩,⟨K,⟨L,M.2⟩⟩⟩⟩,⟨⟨⟨N,O⟩,⟨S,⟨T.1,T.2⟩⟩⟩,⟨⟨U.1,⟨U.2,V⟩⟩,⟨W,⟨c,f⟩⟩⟩⟩⟩ (by decide +kernel)
def dFA:Kc:=⟨762,3469,-4224,761,-3464,10002,-3459,3464,0⟩
theorem iUK {j l:ℕ} (lj:l+3<=j) (hl:4<=l):dFA.bP9 652 j l:=by
 refine⟨by decide,by decide,by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor _bonus
 let _E:List Int:=[r,w,e,k,i,v,g,2^l * D,2^l,(r-e)/2,cash,(g-(2^l * D))/16,a,0,0,0,0,0,0,0,0,0,0,0,0,0,(r-(2^l)-e)/2,0,g/128]
 obtain⟨hp,lo,gg,dd,tt,stp,ng⟩:=Q8 ft lj
 have pd:16∣(2:ℤ)^l:=show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)
 have C1:2∣(2:ℤ)^l:=dvd_trans (by decide:(2:ℤ)∣16) pd
 have gd:128∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g->8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(16:ℤ)<=2^l:=show (2:ℤ)^4<=2^l from pow_le_pow_right₀ (by decide) hl
 have z7 (hn:(2:ℤ)^l*D<0):=(ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [Kc.value,dFA,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false,if_false]
  have K:0<=i:=ii
  have o:0<=v:=vn
  have y:i+v<=1:=iv
  have N:e<=1:=eu
  have S:0<=r:=rn
  have s:0<=k+i:=j1 ki
  have L:4*v-3*i<=2*k-w:=w6 so bn
  have V:8*k-4*w-34-31*i<=cash:=floor
  have G:0<=cash:=pos
  have xb:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have M:16<=((2:ℤ)^l):=lh
  have P:r-e<=2*((r-e)/2)/\2*((r-e)/2)<=r-e:=w4 er
  have A:k-r+w <=-((2:ℤ)^l)\/((2:ℤ)^l)<=k-r+w\/k-r+w<=0/\0<=k-r+w:=J4 stp
  have O:0<=((2:ℤ)^l*D)\/k-r+w <=-3*((2:ℤ)^l)\/3*((2:ℤ)^l)<=k-r+w\/k-r+w<=((2:ℤ)^l)/\((2:ℤ)^l)<=k-r+w\/k-r+w <=-((2:ℤ)^l)/\-((2:ℤ)^l)<=k-r+w:=M3 mov
  have F:g<=0/\0<=g:=aqa g0
  have q:w<=r+i:=wi
  have H:0<=w \/ -w<=k:=H9 zero
  have T:v<=0\/2<=r/\w<=0:=J9 ii iv vn z3
  have x:v<=0\/0<=w\/1-w<=k:=D1 ii iv vn z3
  have B:i+v<=0\/e<=0:=G8 ii iv vn en eu nd
  have E:r-k-w<=((2:ℤ)^l*D)\/k-r+w<=((2:ℤ)^l*D):=G1 zl
  have xc:g-((2:ℤ)^l*D)<=16*((g-(2:ℤ)^l*D)/16)/\16*((g-(2:ℤ)^l*D)/16)<=g-((2:ℤ)^l*D):=by clear*-ds gd ii iv vn eu en;omega
  have xa:r-((2:ℤ)^l)-e<=2*((r-(2:ℤ)^l-e)/2)/\2*((r-(2:ℤ)^l-e)/2)<=r-((2:ℤ)^l)-e:=by clear*-er C1 ii iv vn eu en;omega
  by_contra! hn
  have C:1+(762)*k+(3469)*r+(-4224)*e+(761)*w+(-3464)*g+(10002)*i+(-3459)*v+(3464)*((2:ℤ)^l*D)+(652)*cash<=0:=by clear*-hn g0;omega
  exact J5 _E 26 (y9 13 (y9 6 (y9 3 (w0 0 X4 C5 (z4 y0I)) (w0 3 Q1 K1 j7)) (y9 9 (w0 6 D5 p8 p5) (G0 9 X7 j6 U6 L1))) (y9 19 (y9 16 (w0 13 L2 j9 G2) (w0 16 J6 L3 S8)) (y9 22 (w0 19 H4 K2 (z4 y1l)) (G0 22 (z4 y1m) H1 (z4 _rv) j0)))) (H7 0x1e48f4e6879ed654f8f56010c35ea3db8f4e7b592863d5a296713e8b711c3240c000bae687965e3c196ce04512e760314a175cb2f37de81d8233040830a02eb9297ae96ce04512e760310a14000f24b91ffcb670228973b0188507896917e3ff92ee3d59c578bf9d8340818a0574004b47d36a4a1f511c7ab0086192d33bda940ed443241d43f50ec0220640dc7d3d74150c60001c6b2c2c011f4da9411c7ff3d9e8973b0c010394004385e0003a0ef09d4e4938f8e6779bd60b0c31d463e9eba0a8630000db596165138fa6d4924e3ff920660b9ecfb0f9d86091800874bc008703c2850b02810b064f6e49071ffc90350de8843b08514de960b18a0b12d1f4c7a36a54330223accc0c29416105fbe93a030630080d93a5a3db9aefae96ce04512e760314a0021a0b00012d0001a27013c91e9cd0f3dac79b1eac02186f24b928fc79b1eac021460f01950005d71ffe81a210ec21444686080ca0012d1eec8bf251c7972d9c08a25cec063140a2800327b723ffd034421d842888d0c1021400025a000344e020197a8ffe5138f764898f56713ec1198207185500495f25dc7ab38acc8383fe7e1a1c6057400154011f4f75287c7ab008619e141ac9271f1ce7337ac16186418c7ff1f4de1244c78305461800069acb0b1ffca271f4f75249c903305cf67d87cec3048c0043a5e004381e1428581408582ab7248992063eb96cfb0f9d85c6182c155b91e8f751e6ce27d8233040c30582a8d164898d664819c5707fcfc3630c00436164f98fffbeb32f082628c020344e00025a000344e025ea3ff944e3dd8f363d59c4fb0466081c6065400bd47ff1a2c913a07608cc1028c000aa0092be3599c56641c1ff3f0d0c3028a000aadc922740ec1198204180004b4000689c0403018) ⟨⟨⟨⟨A,⟨B,C⟩⟩,⟨E,⟨F.1,G⟩⟩⟩,⟨⟨H,⟨K,L⟩⟩,⟨⟨M,N⟩,⟨(Or.imp id (Or.imp id (Or.imp id (Or.imp (fun p=>⟨(fun _=>trivial) p.1,p.2⟩) (fun p=>⟨(fun _=>trivial) p.1,p.2⟩))))) O,P.1⟩⟩⟩⟩,⟨⟨⟨P.2,⟨S,T⟩⟩,⟨V,⟨o,q⟩⟩⟩,⟨⟨s,⟨x,xa.1⟩⟩,⟨⟨xa.2,xb⟩,⟨xc.1,y⟩⟩⟩⟩⟩ (by decide +kernel)
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,HZ,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have M:0<=i:=ii
  have N:i+v<=1:=iv
  have B:e<=1:=eu
  have O:0<=k+i:=j1 ki
  have C:4*v-3*i<=2*k-w:=w6 so bn
  have E:8*k-4*w-34-31*i<=cash:=floor
  have F:0<=cash:=pos
  have G:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have H:16<=((2:ℤ)^l):=lh
  have K:8*((2:ℤ)^l)<=g:=upp
  have P:g<=r:=gr
  have A:5*g<=4*r\/2*g<=w+r:=fd
  by_contra! hn
  have L:1+(762)*k+(3469)*r+(-4224)*e+(761)*w+(-3464)*g+(10002)*i+(-3459)*v+(3464)*((2:ℤ)^l*D)+(652)*cash<=0:=by clear*-hn;omega
  exact J5 _E 13 (y9 6 (y9 3 (w0 0 N6 j6 p5) (w0 3 J6 j7 H1)) (y9 9 (w0 6 X7 L8 (z4 y0I)) (G0 9 p8 j0 H4 X5))) (H7 0xa07292c86321fcae3215c8c71fbd44b454f904143140e52590c643f95c6659a29e421901fd6460880efa380c92800) ⟨⟨⟨A,⟨B,C⟩⟩,⟨E,⟨F,G⟩⟩⟩,⟨⟨H,⟨K,L⟩⟩,⟨⟨M,N⟩,⟨O,P⟩⟩⟩⟩ (by decide +kernel)
 ·have K:0<=i:=ii
  have c:0<=v:=vn
  have U:i+v<=1:=iv
  have O:e<=1:=eu
  have V:0<=r:=rn
  have E:4*v-3*i<=2*k-w:=w6 so bn
  have F:0<=cash:=pos
  have M:r-e<=2*((r-e)/2)/\2*((r-e)/2)<=r-e:=w4 er
  have W:v<=e:=p4 ii iv vn en ve
  have A:k<=r-w/\r-w<=k:=aqa kn
  have P:g-((2:ℤ)^l*D)<=r+i:=lg
  have L:v<=0\/2<=r:=K0 ii iv vn vr
  have Q:g-((2:ℤ)^l*D)<=16*((g-(2:ℤ)^l*D)/16)/\16*((g-(2:ℤ)^l*D)/16)<=g-((2:ℤ)^l*D):=by clear*-ds gd ii iv vn eu en;omega
  by_contra! hn
  have G:1+(762)*k+(3469)*r+(-4224)*e+(761)*w+(-3464)*g+(10002)*i+(-3459)*v+(3464)*((2:ℤ)^l*D)+(652)*cash<=0:=by clear*-hn;omega
  exact J5 _E 16 (Z7 0 N5 p5 j7 (z4 y0I) p8 K3 L1 L2 j6 X6 (z4 _rv) (z4 _rT) j0 j9 J2 L3) (H7 0x79592c6405957e5638a9744b9d8240118ac44b1958e76b930e3e58fde280c011cac45639a4e769967e3f192263f792b60192300108179b8e59f9ff679d948e45d910e070e30030987e2258c793307c9871f2c7ef1406008e5622e9cb3f1f8c7932b5c54ba25cec14008e50010997e224dd31b1e4c54ba25cec12008a50010805801090b99ee49b98e6040630010893e2309c9633b5c9871f2c7ef1406008e562309ced32cfcfcf1f8c9131fbc95b00c91800840bcce3371cb3f3ceca4722ec8870487180084c3f1184e40594ce2a5d12e7609004528008482c1433dc963387c0d0c600011270021013) ⟨⟨⟨⟨A.2,E⟩,⟨F,G⟩⟩,⟨⟨K,L⟩,⟨M.1,M.2⟩⟩⟩,⟨⟨⟨O,P⟩,⟨Q.1,Q.2⟩⟩,⟨⟨U,V⟩,⟨W,c⟩⟩⟩⟩ (by decide +kernel)
 ·have y0W:0<=(2:ℤ)^l*D\/k-r+w<=1*(2:ℤ)^l\/3*(2:ℤ)^l<=k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain⟨p,hp'⟩:=z7 ngt
    rcases lt_or_ge p 1 with pp|pp
    ·right;left;have mul:=mul_le_mul_of_nonneg_left (show p<=0 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have y0X:0<=(2:ℤ)^l*D\/k-r+w<=3*(2:ℤ)^l\/5*(2:ℤ)^l<=k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain⟨p,hp'⟩:=z7 ngt
    rcases lt_or_ge p 2 with pp|pp
    ·right;left;have mul:=mul_le_mul_of_nonneg_left (show p<=1 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have y0Y:0<=(2:ℤ)^l*D\/k-r+w<=5*(2:ℤ)^l\/7*(2:ℤ)^l<=k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain⟨p,hp'⟩:=z7 ngt
    rcases lt_or_ge p 3 with pp|pp
    ·right;left;have mul:=mul_le_mul_of_nonneg_left (show p<=2 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have y0Z:0<=(2:ℤ)^l*D\/k-r+w<=7*(2:ℤ)^l\/9*(2:ℤ)^l<=k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain⟨p,hp'⟩:=z7 ngt
    rcases lt_or_ge p 4 with pp|pp
    ·right;left;have mul:=mul_le_mul_of_nonneg_left (show p<=3 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have I7:0<=(2:ℤ)^l*D\/k-r+w<=9*(2:ℤ)^l\/11*(2:ℤ)^l<=k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain⟨p,hp'⟩:=z7 ngt
    rcases lt_or_ge p 5 with pp|pp
    ·right;left;have mul:=mul_le_mul_of_nonneg_left (show p<=4 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have y0y:0<=(2:ℤ)^l*D\/k-r+w<=11*(2:ℤ)^l\/13*(2:ℤ)^l<=k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain⟨p,hp'⟩:=z7 ngt
    rcases lt_or_ge p 6 with pp|pp
    ·right;left;have mul:=mul_le_mul_of_nonneg_left (show p<=5 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have y0z:0<=(2:ℤ)^l*D\/k-r+w<=13*(2:ℤ)^l\/15*(2:ℤ)^l<=k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain⟨p,hp'⟩:=z7 ngt
    rcases lt_or_ge p 7 with pp|pp
    ·right;left;have mul:=mul_le_mul_of_nonneg_left (show p<=6 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have y0A:0<=(2:ℤ)^l*D\/k-r+w<=15*(2:ℤ)^l\/17*(2:ℤ)^l<=k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain⟨p,hp'⟩:=z7 ngt
    rcases lt_or_ge p 8 with pp|pp
    ·right;left;have mul:=mul_le_mul_of_nonneg_left (show p<=7 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have T8:g<=8*(2:ℤ)^l\/16*(2:ℤ)^l<=g:=by
    rcases le_or_gt g (8*(2:ℤ)^l) with e0|e0
    ·exact Or.inl e0
    right
    have v75:=Int.le_of_dvd (sub_pos.mpr e0) (dvd_sub gg dvd_rfl)
    omega
  have W:0<=i:=ii
  have o:0<=v:=vn
  have q:i+v<=1:=iv
  have x:0<=e:=en
  have E:e<=1:=eu
  have U:4*v-3*i<=2*k-w:=w6 so bn
  have Q:8*k-4*w-34-31*i<=cash:=floor
  have S:0<=cash:=pos
  have L:0<=a:=an
  have F:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have T:16<=((2:ℤ)^l):=lh
  have c:r-e<=2*((r-e)/2)/\2*((r-e)/2)<=r-e:=w4 er
  have O:g<=8*16*(g/128)/\8*16*(g/128)<=g:=by clear*-gd ii iv vn eu en;omega
  have f:8*((2:ℤ)^l)<=g:=upp
  have s:v<=e:=p4 ii iv vn en ve
  have G:w<=2*g+a-r/\2*g+a-r<=w:=aqa wm
  have M:w<=2*r+i-4*v:=wv
  have H:5*w<=4*g+4*r-2*e+5*i+2:=wp
  have P:v<=0\/a<=1/\1<=a:=X3 ii iv vn va
  have B:0<=((2:ℤ)^l*D)\/k-r+w<=9*((2:ℤ)^l)\/11*((2:ℤ)^l)<=k-r+w:=by clear*-I7 ii iv vn eu en;omega
  have A:g<=8*((2:ℤ)^l)\/16*((2:ℤ)^l)<=g:=by clear*-T8 ii iv vn eu en;omega
  by_contra! hn
  have C:1+(762)*k+(3469)*r+(-4224)*e+(761)*w+(-3464)*g+(10002)*i+(-3459)*v+(3464)*((2:ℤ)^l*D)+(652)*cash<=0:=by clear*-hn;omega
  exact J5 _E 25 (y9 12 (y9 6 (y9 3 (w0 0 y0i y0h (z4 y0I)) (w0 3 j6 H1 M4)) (y9 9 (w0 6 G9 Q5 Q0) (w0 9 Q4 (z4 y1L) (z4 y1M)))) (y9 18 (y9 15 (w0 12 N7 J6 j7) (w0 15 X7 p5 p8)) (y9 21 (w0 18 L1 L2 L8) (G0 21 L3 j0 J2 S9)))) (H7 0x168d15f1f9c923236cb173dbf5933b086d71981c72884729ecd8f518c98729545f2f3cd37f479b837e3e9f82492871329ec923516c95b2948db2f3e10f9f8269011050020d398002d1a2be3f3971646d962e7b7eb267610dae33038e5108e8ad92ae79b930e5291b65e7962e69bdbaf3f06f2ab2181ca2945732fc8e7255e413ccc95b294a3b2f3cd37a2f33069630020db98d7e4ab9e6e4c394a46d979e58b9a6f6ebcfc1bcaac860724a2b1c973255e413ccc95b2951572f3cd37a2f33069430020db9860000d7ea27940706985e3ff80e30c0ac344e00432262d18fce5c5940649991b6695c21cdc20680872804514c5a32e2ca03236cb173dbf5933b086d71981c72804) ⟨⟨⟨⟨A,⟨B,C⟩⟩,⟨E,⟨F,G.1⟩⟩⟩,⟨⟨G.2,⟨H,L⟩⟩,⟨M,⟨O.1,O.2⟩⟩⟩⟩,⟨⟨⟨P,⟨Q,S⟩⟩,⟨T,⟨U,W⟩⟩⟩,⟨⟨c.1,⟨c.2,f⟩⟩,⟨⟨o,q⟩,⟨s,x⟩⟩⟩⟩⟩ (by decide +kernel)
def dFw:Kc:=⟨363,520,-263,-26,-514,1002,-999,515,0⟩
theorem iUG {j l:ℕ} (lj:l+3<=j) (hl:l=2):dFw.bP9 22 j l:=by
 refine⟨by decide,by decide,by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor bonus
 let _E:List Int:=[r,w,e,k,i,v,g,2^l * D,2^l,(r-e)/2,cash,0,a,0,0,0,0,g/32,0,0,0,0,(k-r + w-4)/8,(k-r + w)/4,0,(g-(2^l * D))/4]
 obtain⟨hp,lo,gg,dd,tt,stp,ng⟩:=Q8 ft lj
 have pd:4∣(2:ℤ)^l:=show (2:ℤ)^2∣2^l from pow_dvd_pow _ (by omega)
 have C1:2∣(2:ℤ)^l:=dvd_trans (by decide:(2:ℤ)∣4) pd
 have gd:32∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g->8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(2:ℤ)^l=4:=by rw[hl];decide
 have z7 (hn:(2:ℤ)^l*D<0):=(ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [Kc.value,dFw,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false,if_false]
  have K:0<=i:=ii
  have c:0<=v:=vn
  have o:i+v<=1:=iv
  have U:e<=1:=eu
  have V:0<=r:=rn
  have s:0<=k+i:=j1 ki
  have W:4*v-3*i<=2*k-w:=w6 so bn
  have q:8*k-4*w-34-31*i<=cash:=floor
  have O:0<=cash:=pos
  have Q:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have E:4<=((2:ℤ)^l)/\((2:ℤ)^l)<=4:=w8 lh
  have m:r-e<=2*((r-e)/2)/\2*((r-e)/2)<=r-e:=w4 er
  have C:k-r+w <=-((2:ℤ)^l)\/((2:ℤ)^l)<=k-r+w\/k-r+w<=0/\0<=k-r+w:=J4 stp
  have F:g<=0/\0<=g:=aqa g0
  have M:w<=r+i:=wi
  have S:0<=w \/ -w<=k:=H9 zero
  have P:v<=0\/2<=r/\w<=0:=J9 ii iv vn z3
  have x:v<=0\/0<=w\/1-w<=k:=D1 ii iv vn z3
  have B:i+v<=0\/e<=0:=G8 ii iv vn en eu nd
  have A:r<=0\/2<=r\/w<=0\/2<=w\/k<=1:=N4 sh
  have H:r-k-w<=((2:ℤ)^l*D)\/k-r+w<=((2:ℤ)^l*D):=G1 zl
  have L:k<=1\/1<=r\/w <=-1\/1<=w\/1<=i\/1<=v\/4<=cash:=by clear*-bonus rn g0 ii iv vn eu en;omega
  have N:k<=1\/1<=r\/w <=-1\/1<=w\/1<=i\/1<=v\/20*k-43<=cash:=by clear*-bonus rn g0 ii iv vn eu en;omega
  have T:0<=((2:ℤ)^l*D)\/k-r+w-4<=2*4*((k-r+w-4)/8)/\2*4*((k-r+w-4)/8)<=k-r+w-4:=p7 z7 lh
  by_contra! hn
  have G:1+(363)*k+(520)*r+(-263)*e+(-26)*w+(-514)*g+(1002)*i+(-999)*v+(515)*((2:ℤ)^l*D)+(22)*cash<=0:=by clear*-hn g0;omega
  exact J5 _E 27 (y9 13 (y9 6 (y9 3 (w0 0 N8 C5 X4) (w0 3 C6 (z4 _r8) K1)) (y9 9 (w0 6 (z4 _r1) Q1 p8) (G0 9 y0m S8 y0f j7))) (y9 20 (y9 16 (w0 13 G2 H1 D5) (G0 16 G3 j6 j9 p5)) (y9 23 (w0 20 L3 L1 L2) (G0 23 j0 J6 H4 K2)))) (E6 7 (H7 0xf806963e3c791ce030a37c1fac8d2c7c78f01851834a240d984739c66030a35123f591b3116f01851946b0341182c166ca571fdc7eb21dc8d2dbc061c60b026506b4001e5c0b0460001a90008bb166ca571e2c8834d4061860002ca24bd31fac62b0184182c1e6c597295c7d71fec78f220c8e70188181ad000797281c6df295c7d71fad4671e3c062060001a90008bb02c118000b096b45ac94f355c7f30285182c45dc0d04609059b215cbdb1fac877234b6f0187182409941a50002310001a10008bb166cd3f220cbdb4d40618600024a247db1fac62b018418241e6c5971f2c7fb1e3c8832f6c8e70188181a5000797a247cb983f59c66030c30000d08001168001212d669d929e6ab8fe6050a30481a0109890de473901e717e109c27820bc0e294047c034b5f2dbc8e701851be0fd6889ee7842709cd89c0e2141a0802e90de94901e717e109c27820bc0e294028d2a5e98c569480c20c1600ea1604c216049a1205121201021252a3ed8c569480c20c1200e21204b2120104b58ba53190f62d3e109c27820bc0e2940402c2200262000364f7090f6437963e3c78c2f06e661b1860144bd303c1182c01d42c09842c0934240a24240204241f6c0f0460900710902590900825ac9b7143ca6320dd167169e208cc3341c66071ca0205d21ed11459c7178365e1b1461001310001b270f004) (H7 0x3e01a71d8f1e47380c28c9881b308e7018418084c48e7246c5a7e9c5e1ac105e0710a4c4dbb3b1c9671e3ccebf98ac2630c3426265190f62d3e109c27820bc0e21434011f080b2d7c8e73dcf084e139b1383c52840f83f590de43d9c5f842709e082f038a50682e91ee43d9c6e3c7a2c78a1585b084e1318a052408382c5d21dc8f721ec7e3458f142b0b6109c2639441792d6531a2f640781e28c008364e0402c2200262000364e02140e4db8a1e4379c763c79246675fcc56132064c487b200e611ce030a30102cb8a1e4fb91ce54b92ce3c780c38c2cb8a1e4c9952e4b38f1e675fcc56131c60021b13023e10f6889c0e675fcc5613146102e121eca9738dc78f185e0dccc3630c0a4810705dc243b90f654b8fc630bc1b9986c71882f25ac87b298cb22f658f83238c008364e045c243da227038c2f06e661b1461001310001b270103c)) ⟨⟨⟨⟨A,⟨B,C⟩⟩,⟨E.1,⟨E.2,F.1⟩⟩⟩,⟨⟨G,⟨H,K⟩⟩,⟨⟨L,M⟩,⟨N,O⟩⟩⟩⟩,⟨⟨⟨P,⟨Q,S⟩⟩,⟨⟨(Or.imp id (fun _=>trivial)) T,U⟩,⟨V,W⟩⟩⟩,⟨⟨c,⟨m.1,m.2⟩⟩,⟨⟨o,q⟩,⟨s,x⟩⟩⟩⟩⟩ (by decide +kernel)
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,HZ,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have L:0<=i:=ii
  have M:i+v<=1:=iv
  have B:e<=1:=eu
  have N:0<=k+i:=j1 ki
  have C:4*v-3*i<=2*k-w:=w6 so bn
  have O:8*k-4*w-34-31*i<=cash:=floor
  have E:0<=cash:=pos
  have F:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have G:4<=((2:ℤ)^l)/\((2:ℤ)^l)<=4:=w8 lh
  have H:8*((2:ℤ)^l)<=g:=upp
  have P:v<=e:=p4 ii iv vn en ve
  have Q:g<=r:=gr
  have A:2*g<=w+r\/2*g-i<=r:=HZ
  by_contra! hn
  have K:1+(363)*k+(520)*r+(-263)*e+(-26)*w+(-514)*g+(1002)*i+(-999)*v+(515)*((2:ℤ)^l*D)+(22)*cash<=0:=by clear*-hn;omega
  exact J5 _E 14 (y9 7 y0T (y9 10 (y9 8 (P1 (z4 _r1)) Z3) (G0 10 H4 J6 J2 X5))) (H7 0xba63c1916e4cf901fed9582fa1b038a50ba6425958e129a5e081c51800) ⟨⟨⟨A,⟨B,C⟩⟩,⟨⟨E,F⟩,⟨G.1,H⟩⟩⟩,⟨⟨K,⟨L,M⟩⟩,⟨⟨N,O⟩,⟨P,Q⟩⟩⟩⟩ (by decide +kernel)
 ·have S:0<=i:=ii
  have o:0<=v:=vn
  have T:i+v<=1:=iv
  have C:e<=1:=eu
  have q:0<=r:=rn
  have B:4*v-3*i<=2*k-w:=w6 so bn
  have H:0<=cash:=pos
  have K:4<=((2:ℤ)^l)/\((2:ℤ)^l)<=4:=w8 lh
  have E:r-e<=2*((r-e)/2)/\2*((r-e)/2)<=r-e:=w4 er
  have L:8*((2:ℤ)^l)<=g:=upp
  have W:v<=e:=p4 ii iv vn en ve
  have A:k<=r-w/\r-w<=k:=aqa kn
  have O:g-((2:ℤ)^l*D)<=r+i:=lg
  have M:v<=0\/2<=r:=K0 ii iv vn vr
  have U:g-((2:ℤ)^l*D)<=4*((g-(2:ℤ)^l*D)/4)/\4*((g-(2:ℤ)^l*D)/4)<=g-((2:ℤ)^l*D):=by clear*-ds gd ii iv vn eu en;omega
  by_contra! hn
  have N:1+(363)*k+(520)*r+(-263)*e+(-26)*w+(-514)*g+(1002)*i+(-999)*v+(515)*((2:ℤ)^l*D)+(22)*cash<=0:=by clear*-hn;omega
  exact J5 _E 19 (y9 9 (y9 4 (y9 2 P4 (D4 2 p5 j6)) (y9 6 (D4 4 L1 L2) (w0 6 j7 C6 L8))) (y9 14 (y9 11 (D4 9 K3 (z4 _r1)) y0n) (y9 16 (D4 14 (z4 y1d) (z4 y1k)) (w0 16 J2 L3 j9)))) (H7 0x423dd23e590ce3d18fd63c38a0ac21380872884717bd1073a1dbd14158427010a50bde5d3a20643b934e49b8f0e282b084e021ca00413672e4cc97211cc67290cd6703c618010509c847192c89b2f9c9a724dcc935e4c6321dc0a2860021567290c9a729ecb8f1e4a4f040618018583c847ba489b269c9371e8cab31e1c5056109c044140042a2e5c9908e63381218c004284e00426264238c9645b91d66079626318f4605103108e3258a4e4759626318f46050e318b65f996e66c78f252782830c0042a1e0042c2662da09e5f996e63c949e0a0c30000a87dd229390de3d19b5e3c38a0ac213808628008502c242abc847319c120c60001327) ⟨⟨⟨⟨A.1,A.2⟩,⟨B,C⟩⟩,⟨⟨E.1,E.2⟩,⟨H,⟨K.1,L⟩⟩⟩⟩,⟨⟨⟨M,N⟩,⟨O,⟨S,T⟩⟩⟩,⟨⟨U.1,U.2⟩,⟨W,⟨o,q⟩⟩⟩⟩⟩ (by decide +kernel)
 ·have N:0<=i:=ii
  have c:0<=v:=vn
  have y:i+v<=1:=iv
  have xa:0<=e:=en
  have K:e<=1:=eu
  have M:4*v-3*i<=2*k-w:=w6 so bn
  have E:0<=cash:=pos
  have O:0<=a:=an
  have L:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have B:4<=((2:ℤ)^l)/\((2:ℤ)^l)<=4:=w8 lh
  have V:r-e<=2*((r-e)/2)/\2*((r-e)/2)<=r-e:=w4 er
  have s:k-r+w<=4*((k-r+w)/4)/\4*((k-r+w)/4)<=k-r+w:=by clear*-td ii iv vn eu en;omega
  have P:g<=8*4*(g/32)/\8*4*(g/32)<=g:=by clear*-gd ii iv vn eu en;omega
  have f:8*((2:ℤ)^l)<=g:=upp
  have x:v<=e:=p4 ii iv vn en ve
  have A:w<=2*g+a-r/\2*g+a-r<=w:=aqa wm
  have m:w<=2*r+i-4*v:=wv
  have o:5*w<=4*g+4*r-2*e+5*i+2:=wp
  have F:v<=0\/a<=1/\1<=a:=X3 ii iv vn va
  have Q:0<=((2:ℤ)^l*D)\/k-r+w-4<=2*4*((k-r+w-4)/8)/\2*4*((k-r+w-4)/8)<=k-r+w-4:=p7 z7 lh
  by_contra! hn
  have G:1+(363)*k+(520)*r+(-263)*e+(-26)*w+(-514)*g+(1002)*i+(-999)*v+(515)*((2:ℤ)^l*D)+(22)*cash<=0:=by clear*-hn;omega
  exact J5 _E 26 (y9 13 (y9 6 (y9 3 (w0 0 M4 G9 C6) (w0 3 (z4 _r8) j7 N7)) (y9 9 (w0 6 (z4 _r1) j6 H1) (G0 9 p5 p8 Q0 (z4 y08)))) (y9 19 (y9 16 (w0 13 (z4 y05) y0g L1) (w0 16 L2 L3 L8)) (y9 22 (w0 19 Q4 Q5 (z4 y1n)) (G0 22 (z4 y1g) J2 S9 j0)))) (H7 0x5619ae6d27dc58f8d7c88c276a27048c55619ae6d327c9f7162c8cf302f4e4e13018828010711eb1c7f2697f62c7c6be44613b51382462ab1c7f26993e5fd8b164679817a7270980c414008388f58e3f935212fde35a03e14b51382462ab20b641191073a97ee4b9fd23cb9336031430020d238010d8bd6934b0f4848cf45cc8cb8c3e14b54ac1239558c27208c88325ce75fa4fd7232f8b17874918010691c14316ffd265c7db447d1132c3c8cf058818cbfff49e3265d11b443c79f45fc142060041e4702e1d0f2a4c8872c3cbd7ee4c131e1c141c60161c270021b1339dd117329c150c62a4ca4b19ae6d2f5cab72a3e35b60ac1d3dcbc124145259c7e4439106687951ff48f0e6859c5e58dc052f095912f0716556309e4d2c3ca8ffa4787232f288c1d4295824828142a4c8879b4bd7262ca8f277cc131e1cf0b024a18060709ca93292c823220e6d2f5ca8f29de35b60ac1d3dcbc124940043816004342601436b602c34be5499496443910658790ee5eb919e8b99197187c296a95824a2838) ⟨⟨⟨⟨A.1,⟨A.2,B.1⟩⟩,⟨B.2,⟨E,F⟩⟩⟩,⟨⟨G,⟨K,L⟩⟩,⟨⟨M,N⟩,⟨O,P.1⟩⟩⟩⟩,⟨⟨⟨P.2,⟨Q,V.1⟩⟩,⟨V.2,⟨c,f⟩⟩⟩,⟨⟨m,⟨o,s.1⟩⟩,⟨⟨s.2,x⟩,⟨xa,y⟩⟩⟩⟩⟩ (by decide +kernel)
def dFy:Kc:=⟨34946,42568,-23215,-4117,-42562,100002,-95795,42563,0⟩
theorem iUI {j l:ℕ} (lj:l+3<=j) (hl:l=3):dFy.bP9 521 j l:=by
 refine⟨by decide,by decide,by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor bonus
 let _E:List Int:=[r,w,e,k,i,v,g,2^l * D,2^l,(r-e)/2,cash,0,a,0,0,0,g/64,0,0,0,(k-r + w)/8,0,0,0,(g-(2^l * D))/8,0,0,(k-r + w-8)/16]
 obtain⟨hp,lo,gg,dd,tt,stp,ng⟩:=Q8 ft lj
 have pd:8∣(2:ℤ)^l:=show (2:ℤ)^3∣2^l from pow_dvd_pow _ (by omega)
 have C1:2∣(2:ℤ)^l:=dvd_trans (by decide:(2:ℤ)∣8) pd
 have gd:64∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g->8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(2:ℤ)^l=8:=by rw[hl];decide
 have z7 (hn:(2:ℤ)^l*D<0):=(ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [Kc.value,dFy,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false,if_false]
  have K:0<=i:=ii
  have o:0<=v:=vn
  have q:i+v<=1:=iv
  have c:e<=1:=eu
  have U:0<=r:=rn
  have s:0<=k+i:=j1 ki
  have V:4*v-3*i<=2*k-w:=w6 so bn
  have S:8*k-4*w-34-31*i<=cash:=floor
  have P:0<=cash:=pos
  have O:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have H:8<=((2:ℤ)^l)/\((2:ℤ)^l)<=8:=w8 lh
  have f:r-e<=2*((r-e)/2)/\2*((r-e)/2)<=r-e:=w4 er
  have C:k-r+w <=-((2:ℤ)^l)\/((2:ℤ)^l)<=k-r+w\/k-r+w<=0/\0<=k-r+w:=J4 stp
  have F:g<=0/\0<=g:=aqa g0
  have M:w<=r+i:=wi
  have T:0<=w \/ -w<=k:=H9 zero
  have N:v<=0\/2<=r/\w<=0:=J9 ii iv vn z3
  have x:v<=0\/0<=w\/1-w<=k:=D1 ii iv vn z3
  have B:i+v<=0\/e<=0:=G8 ii iv vn en eu nd
  have A:r<=0\/2<=r\/w<=0\/2<=w\/k<=1:=N4 sh
  have E:r-k-w<=((2:ℤ)^l*D)\/k-r+w<=((2:ℤ)^l*D):=G1 zl
  have m:k<=1\/1<=r\/w <=-1\/1<=w\/1<=i\/1<=v\/4<=cash:=by clear*-bonus rn g0 ii iv vn eu en;omega
  have L:k<=1\/1<=r\/w <=-1\/1<=w\/1<=i\/1<=v\/20*k-43<=cash:=by clear*-bonus rn g0 ii iv vn eu en;omega
  have Q:0<=((2:ℤ)^l*D)\/k-r+w-8<=2*8*((k-r+w-8)/16)/\2*8*((k-r+w-8)/16)<=k-r+w-8:=p7 z7 lh
  by_contra! hn
  have G:1+(34946)*k+(42568)*r+(-23215)*e+(-4117)*w+(-42562)*g+(100002)*i+(-95795)*v+(42563)*((2:ℤ)^l*D)+(521)*cash<=0:=by clear*-hn g0;omega
  exact J5 _E 27 (y9 13 (y9 6 (y9 3 (w0 0 N8 C5 X4) (w0 3 Q1 K1 (z4 _r7))) (y9 9 (w0 6 Q6 U7 p8) (G0 9 y0f S8 G2 H1))) (y9 20 (y9 16 (w0 13 j7 G3 J6) (G0 16 D5 j9 p5 j6)) (y9 23 (w0 20 L1 L2 y0m) (G0 23 L3 j0 H4 K2)))) (E6 3 (H7 0x6240963e3d5953640b80a30c188fbe54dac258f8f56028c30581a9022f1902e028830723efac31694ae028a322ee058230497e90aec1612f7cf2f01461824017423100008d0008bbbf4d3f220d817be79780a38c000481a8fb6c08270440514609005d1e5c351f2d8022028a30000468001168001210c669d976e4978fe6050a30483ef82c08c2c5fac391303ca5b2f7c0518616005d1e5c1604600008d0008bbbf5815368bf97be44180a38c000b01ab0209d4730440514616005d1e5c3560a37822028a300004680045d82c08c000b0431971e5db925e3f981428c2c05804073c8902e54b901e3d580a30c0406240f22f7c817014518311f7f9104e457e5b876120145282c0e28de4655203c7abcb70ec24028a500ab488fb63d9904e08caa028c304803c848134848040a46329536439911e22e5b8761201462808a379104f2a915f96e1d8480514a0e01350001b2720ec84b0848272c7c7ab461c5abb55dd2c3640c02a8fb60802304803c848134848040a461090e641ba30622c9bb69619340a3140451bc888f209d183954051860e01350001b2710004) (H7 0x31204e3b1eaca9b205c051860e4818b4d23205c05146020392a6c81728fc45c90f430d00a2941c95366dd97d62298af763247090c30d01c9536651911e22e5b8761201452868020311f5f9102e447e5b87612014528380c47dfe4488f1eaf2dc3b0900a2941651a54d91ee4479c6e3d5950f96e1d848051ca06d408a447b32a6c8f7223c8ef2a1f2dc3b0900a39441790c6439a31640782028c010364e0451bc88f7223c8ef2a1f2dc3b0900a3141c026a000364e020c6610904e71d8f5649198af763247090e30724479007169a4640b80a30c040d461093ee40b952e2280a30c3518424c9952e2298af763247090c30010d89810319f2223c82751dc923315eec648e121c60e083b212c212a5ce371ead18716aed5774b0d903036a040de64258f6610952e36b8b576abba586c71882f218c88f21cd18b2c7cbb720dc192060081b2702083b212f9111e54b8dae2d5daaee961b1c60e01350001b2701040)) ⟨⟨⟨⟨A,⟨B,C⟩⟩,⟨E,⟨F.1,G⟩⟩⟩,⟨⟨H.1,⟨H.2,K⟩⟩,⟨⟨L,M⟩,⟨N,O⟩⟩⟩⟩,⟨⟨⟨P,⟨(Or.imp id (fun _=>trivial)) Q,S⟩⟩,⟨⟨T,U⟩,⟨V,c⟩⟩⟩,⟨⟨f.1,⟨f.2,m⟩⟩,⟨⟨o,q⟩,⟨s,x⟩⟩⟩⟩⟩ (by decide +kernel)
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,HZ,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have M:0<=i:=ii
  have N:i+v<=1:=iv
  have B:e<=1:=eu
  have O:0<=k+i:=j1 ki
  have C:4*v-3*i<=2*k-w:=w6 so bn
  have E:8*k-4*w-34-31*i<=cash:=floor
  have F:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have G:8<=((2:ℤ)^l)/\((2:ℤ)^l)<=8:=w8 lh
  have H:8*((2:ℤ)^l)<=g:=upp
  have K:v<=e:=p4 ii iv vn en ve
  have P:g<=r:=gr
  have A:2*g<=w+r\/2*g-i<=r:=HZ
  by_contra! hn
  have L:1+(34946)*k+(42568)*r+(-23215)*e+(-4117)*w+(-42562)*g+(100002)*i+(-95795)*v+(42563)*((2:ℤ)^l*D)+(521)*cash<=0:=by clear*-hn;omega
  exact J5 _E 13 (y9 6 (y9 3 (w0 0 T6 j6 p5) (w0 3 J6 H1 Q6)) (y9 9 (w0 6 L8 J2 (z4 _r7)) (G0 9 p8 j0 H4 X5))) (H7 0xa074f488b453c783210c80f2f1c08206281d3d222c857231c7ef34bcbc702081800) ⟨⟨⟨A,⟨B,C⟩⟩,⟨E,⟨F,G.1⟩⟩⟩,⟨⟨H,⟨K,L⟩⟩,⟨⟨M,N⟩,⟨O,P⟩⟩⟩⟩ (by decide +kernel)
 ·have Q:0<=i:=ii
  have m:0<=v:=vn
  have T:i+v<=1:=iv
  have F:e<=1:=eu
  have W:0<=r:=rn
  have C:4*v-3*i<=2*k-w:=w6 so bn
  have G:0<=cash:=pos
  have H:8<=((2:ℤ)^l)/\((2:ℤ)^l)<=8:=w8 lh
  have K:r-e<=2*((r-e)/2)/\2*((r-e)/2)<=r-e:=w4 er
  have L:8*((2:ℤ)^l)<=g:=upp
  have c:v<=e:=p4 ii iv vn en ve
  have A:k<=r-w/\r-w<=k:=aqa kn
  have P:g-((2:ℤ)^l*D)<=r+i:=lg
  have E:v<=0\/2<=r:=K0 ii iv vn vr
  have f:g-((2:ℤ)^l*D)<=8*((g-(2:ℤ)^l*D)/8)/\8*((g-(2:ℤ)^l*D)/8)<=g-((2:ℤ)^l*D):=by clear*-ds gd ii iv vn eu en;omega
  by_contra! hn
  have M:1+(34946)*k+(42568)*r+(-23215)*e+(-4117)*w+(-42562)*g+(100002)*i+(-95795)*v+(42563)*((2:ℤ)^l*D)+(521)*cash<=0:=by clear*-hn;omega
  exact J5 _E 19 (y9 9 (y9 4 (y9 2 P4 (D4 2 p5 K3)) (y9 6 (D4 4 j6 j7) (w0 6 Q6 L1 L2))) (y9 14 (y9 11 (D4 9 L8 (z4 _r7)) y0n) (y9 16 (D4 14 j9 J2) (w0 16 (z4 y0M) (z4 y0L) L3)))) (H7 0x11df5490ce3f58c160565b8760214aaa55d426c9a351edbd02b2dc3b010c50d2eae9ac684b934e3d7af24d196be0512300109b194864d394f65c78f24b181e30c00c2c1f5491364d38f5e5598c160565b8760218a00215172e4c8ef285c070c60021427002131337cea92fcc7af326c60b02b2dc3b010c51be75491366059624d18f46050e338a647971e3c92c60a0a30010b078010a899be634b91363dd9b5e30581596e1d808628008502c0c2abca17337c0e0c60001327) ⟨⟨⟨⟨A.1,A.2⟩,⟨C,E⟩⟩,⟨⟨F,G⟩,⟨H.1,⟨K.1,K.2⟩⟩⟩⟩,⟨⟨⟨L,M⟩,⟨P,⟨Q,T⟩⟩⟩,⟨⟨W,c⟩,⟨f.1,⟨f.2,m⟩⟩⟩⟩⟩ (by decide +kernel)
 ·have S:0<=i:=ii
  have x:0<=v:=vn
  have xb:i+v<=1:=iv
  have F:e<=1:=eu
  have c:4*v-3*i<=2*k-w:=w6 so bn
  have y:8*k-4*w-34-31*i<=cash:=floor
  have L:0<=cash:=pos
  have N:0<=a:=an
  have O:-((2:ℤ)^l)<=((2:ℤ)^l*D):=lo
  have A:8<=((2:ℤ)^l)/\((2:ℤ)^l)<=8:=w8 lh
  have P:r-e<=2*((r-e)/2)/\2*((r-e)/2)<=r-e:=w4 er
  have T:k-r+w<=8*((k-r+w)/8)/\8*((k-r+w)/8)<=k-r+w:=by clear*-td ii iv vn eu en;omega
  have Q:g<=8*8*(g/64)/\8*8*(g/64)<=g:=by clear*-gd ii iv vn eu en;omega
  have f:8*((2:ℤ)^l)<=g:=upp
  have xa:v<=e:=p4 ii iv vn en ve
  have B:w<=2*g+a-r/\2*g+a-r<=w:=aqa wm
  have U:w<=2*r+i-4*v:=wv
  have G:5*w<=4*g+4*r-2*e+5*i+2:=wp
  have H:v<=0\/a<=1/\1<=a:=X3 ii iv vn va
  have V:0<=((2:ℤ)^l*D)\/k-r+w-8<=2*8*((k-r+w-8)/16)/\2*8*((k-r+w-8)/16)<=k-r+w-8:=p7 z7 lh
  by_contra! hn
  have M:1+(34946)*k+(42568)*r+(-23215)*e+(-4117)*w+(-42562)*g+(100002)*i+(-95795)*v+(42563)*((2:ℤ)^l*D)+(521)*cash<=0:=by clear*-hn;omega
  exact J5 _E 26 (y9 13 (y9 6 (y9 3 (w0 0 Q6 U7 M4) (w0 3 G9 j6 Q5)) (y9 9 (w0 6 N7 j7 (z4 _r7)) (G0 9 Q0 H1 L1 L2))) (y9 19 (y9 16 (w0 13 (z4 y0C) (z4 y0F) p8) (w0 16 (z4 y0O) (z4 y0E) Q4)) (y9 22 (w0 19 y0j p5 L8) (G0 22 L3 J2 j0 J6)))) (H7 0x316c527dceef308c5af99923530a4c7121814628c5157c8b32d6c9f7375ce4352acb439698430901049400838866295e62af946678398462d7ccc91a985263890c0a3944c19bb62af94665ad9e0672193c63f998965a1a3273006619e9dfdab85cc280106d0cc5b14a333c1cc2316be6648d4c2931c4860518a260c93b157ca3325ccb5b3c0ce43278c8c73d1d18faaa252c2260c00836860c72a579989fdc977e45780a30c62d8a5ad93be5df915e87596868c9d02d3f0ce365895c244946292776294667a193be5dfa94e595a9460414300c0d2983050b93dfdc977ea4f984645780a38c5ad9326a4da92ea49a91e721918e4f380a48c00840860b83e1fca93de6279326a45977e45780a38c0543c4e409989e45993bea43977e4f7915e55183648c0043a16058384e00436267a1a9063cfa2618dcad8a519989e40ba8fe477a31fc760470a721ba184c8280286dbc058694f95314c9ef28cc92b313c5af99923530a4c71218147284c) ⟨⟨⟨⟨A.1,⟨A.2,B.1⟩⟩,⟨B.2,⟨F,G⟩⟩⟩,⟨⟨H,⟨L,M⟩⟩,⟨⟨N,O⟩,⟨P.1,P.2⟩⟩⟩⟩,⟨⟨⟨Q.1,⟨Q.2,S⟩⟩,⟨T.1,⟨T.2,U⟩⟩⟩,⟨⟨V,⟨c,f⟩⟩,⟨⟨x,xa⟩,⟨xb,y⟩⟩⟩⟩⟩ (by decide +kernel)
set_option maxHeartbeats 12000000
def bW6:Kc:=⟨60,60,-29,-12,-58,72,-240,60,0⟩
namespace DT
abbrev R:=Int×List (Nat×Int)
inductive F where | le (r:R) | and (a b:F) | or (a b:F)
abbrev L:=F.le
abbrev A:=F.and
abbrev O:=F.or
def eL (e:Nat->Int):List (Nat×Int)->Int | []=>0 | (v,c)::xs=>c*e v+eL e xs
def eR (e:Nat->Int) (r:R):Prop:=r.1+eL e r.2<=0
def eF (e:Nat->Int):F->Prop | .le r=>eR e r | .and a b=>eF e a/\eF e b | .or a b=>eF e a\/eF e b
def B40:Nat:=1099511627776
def H40:Nat:=549755813888
def M40:Nat:=1099511627775
structure N3 where
 p:Nat
 n:Nat
 r:Nat
structure NC where
 neg:Bool
 mag:Nat
 rad:Nat
inductive EF where | le (v:NC) | an (a b:EF) | or (a b:EF)
def eTm (c:Int) (v:Nat):N3:=match c with
 | .ofNat m=>⟨Nat.mul m (Nat.shiftLeft 1 (Nat.mul 40 (Nat.add v 1))),0,m⟩
 | .negSucc m=>let m':=Nat.succ m;⟨0,Nat.mul m' (Nat.shiftLeft 1 (Nat.mul 40 (Nat.add v 1))),m'⟩
def eTs:List (Nat×Int)->N3
 | []=>⟨0,0,0⟩
 | (v,c)::xs=>let a:=eTm c v;let b:=eTs xs;⟨Nat.add a.p b.p,Nat.add a.n b.n,Nat.add a.r b.r⟩
def nN3 (p n r:Nat):NC:=@Bool.casesOn (fun _=>NC) (Nat.ble n p) ⟨true,Nat.sub n p,r⟩ ⟨false,Nat.sub p n,r⟩
def eRn (r:R):NC:=let b:=eTs r.2;match r.1 with
 | .ofNat m=>nN3 (Nat.add m b.p) b.n (Nat.add m b.r)
 | .negSucc m=>let m':=Nat.succ m;nN3 b.p (Nat.add m' b.n) (Nat.add m' b.r)
def eFn:F->EF | .le r=>.le (eRn r) | .and a b=>.an (eFn a) (eFn b) | .or a b=>.or (eFn a) (eFn b)
def bEG (p n r:Nat):Bool:=Nat.ble (Nat.add n 1) p&&Nat.ble (Nat.add r p) (Nat.add n M40)
def b7e (neg:Bool) (u v:Nat):Nat:=
 let sh:=Nat.mul 40 (Nat.add v 1)
 let br:=Nat.land (Nat.shiftRight u (Nat.sub sh 1)) 1
 let d:=Nat.add (Nat.land (Nat.shiftRight u sh) M40) br
 @Bool.casesOn (fun _=>Nat) (Nat.beq d B40)
  (@Bool.casesOn (fun _=>Nat) (Nat.blt d H40)
   (Nat.add (Nat.shiftLeft (Nat.sub B40 d) 1) (@Bool.casesOn (fun _=>Nat) neg 1 0))
   (Nat.add (Nat.shiftLeft d 1) (@Bool.casesOn (fun _=>Nat) neg 0 1))) 0
def b9E (p neg v:Nat) (rn:Bool) (rm:Nat):Nat:=
 let an:=Nat.blt p neg
 let au:=@Bool.casesOn (fun _=>Nat) an (Nat.sub p neg) (Nat.sub neg p)
 let ta:=b7e an au v
 let tr:=b7e rn rm v
 let rm2:=Nat.shiftRight tr 1
 @Bool.casesOn (fun _=>Nat) (Nat.beq rm2 0)
  (@Bool.casesOn (fun _=>Nat) (Nat.beq (Nat.land ta 1) (Nat.land tr 1))
   (Nat.div (Nat.shiftRight ta 1) rm2) 0) 0
def gAt {α:Type}:List α->Nat->Option α | [],_=>none | x::_,0=>some x | _::xs,n+1=>gAt xs n
def tAt {α:Type}:List α->Nat->Option (α×List α)
 | [],_=>none | x::xs,0=>some (x,xs)
 | x::xs,n+1=>match tAt xs n with | some (y,ys)=>some (y,x::ys) | none=>none
def adE:EF->List NC->List EF->List NC×List EF
 | .le c,rs,fs=>(c::rs,fs) | .an a b,rs,fs=>let p:=adE a rs fs;adE b p.1 p.2 | f@(.or _ _),rs,fs=>(rs,f::fs)
def bjA:List F->List NC->List EF->List NC×List EF | [],rs,fs=>(rs,fs) | f::xs,rs,fs=>let p:=adE (eFn f) rs fs;bjA xs p.1 p.2
def rV:Nat->Nat->Nat×Nat | 0,b=>(0,b) | k+1,b=>let d:=Nat.land b 31;let b':=Nat.shiftRight b 5;if d<16 then (d,b') else let p:=rV k b';((d-16)+16*p.1,p.2)
def rW (b:Nat):Nat×Nat:=if Nat.beq (Nat.land b 1) 0 then (1,Nat.shiftRight b 1) else let p:=rV 8 (Nat.shiftRight b 1);(Nat.add p.1 2,p.2)
def rZ (b:Nat):Int×Nat:=let p:=rV 8 b;(if Nat.beq (Nat.land p.1 1) 0 then Int.ofNat (Nat.shiftRight p.1 1) else Int.negSucc (Nat.shiftRight p.1 1),p.2)
def rS (rs:List NC):Nat->Nat->Nat->Nat->Nat->Option (Nat×Nat×Nat×Nat)
 | 0,p,n,r,b=>some (p,n,r,b)
 | k+1,p,n,r,b=>match gAt rs (Nat.land b 127) with
  | none=>none
  | some c=>let pw:=rW (Nat.shiftRight b 7);let w:=pw.1
   @Bool.casesOn (fun _=>Option (Nat×Nat×Nat×Nat)) c.neg
    (rS rs k (Nat.add p (Nat.mul w c.mag)) n (Nat.add r (Nat.mul w c.rad)) pw.2)
    (rS rs k p (Nat.add n (Nat.mul w c.mag)) (Nat.add r (Nat.mul w c.rad)) pw.2)
def rP (rs:List NC):Nat->Nat->Nat->Nat->Nat->Option (Nat×Nat×Nat×Nat)
 | 0,p,n,r,b=>some (p,n,r,b)
 | k+1,p,n,r,b=>match gAt rs (Nat.land b 127) with
  | none=>none
  | some c=>let v:=Nat.land (Nat.shiftRight b 7) 31;let q:=b9E p n v c.neg c.mag;let b':=Nat.shiftRight b 12
   @Bool.casesOn (fun _=>Option (Nat×Nat×Nat×Nat)) c.neg
    (rP rs k (Nat.add p (Nat.mul q c.mag)) n (Nat.add r (Nat.mul q c.rad)) b')
    (rP rs k p (Nat.add n (Nat.mul q c.mag)) (Nat.add r (Nat.mul q c.rad)) b')
def cL (rs:List NC) (b:Nat):Option Nat:=
 let nS:=Nat.add (Nat.land b 15) 1;let nP:=Nat.land (Nat.shiftRight b 4) 31
 match rS rs nS 0 0 0 (Nat.shiftRight b 9) with
 | none=>none
 | some (p1,n1,r1,b1)=>match rP rs nP p1 n1 r1 b1 with
  | none=>none | some (p2,n2,r2,b2)=>if bEG p2 n2 r2 then some b2 else none
def rT (rs:List NC) (fs:List EF):Nat->Nat->Option Nat
 | 0,_=>none
 | f+1,b=>let b1:=Nat.shiftRight b 2;match Nat.land b 3 with
  | 0=>cL rs b1
  | 1=>match tAt fs (Nat.land b1 63) with
   | some (.or x y,fs')=>let pA:=adE x rs fs';match rT pA.1 pA.2 f (Nat.shiftRight b1 6) with | some b3=>let pB:=adE y rs fs';rT pB.1 pB.2 f b3 | none=>none
   | _=>none
  | 2=>let v:=Nat.land b1 31;let pK:=rZ (Nat.shiftRight b1 5);let k:=pK.1
   match rT (eRn (1-k,[(v,1)])::rs) fs f pK.2 with | some b4=>rT (eRn (k,[(v,-1)])::rs) fs f b4 | none=>none
  | _=>none
inductive CT where | o (i:Nat) (l r:CT) | k (v:Nat) (z:Int) (l r:CT) | s (b:Nat)
def rC:CT->List NC->List EF->Bool
 | .s b,rs,fs=>(rT rs fs 48 b).isSome
 | .o i l r,rs,fs=>match tAt fs i with
  | some (.or x y,fs')=>let pA:=adE x rs fs';let pB:=adE y rs fs';rC l pA.1 pA.2&&rC r pB.1 pB.2
  | _=>false
 | .k v z l r,rs,fs=>rC l (eRn (1-z,[(v,1)])::rs) fs&&rC r (eRn (z,[(v,-1)])::rs) fs
def asB (e:Nat->Int):List F->Prop | []=>True | f::xs=>eF e f/\asB e xs
theorem cF1 {e:Nat->Int} {f:F} {xs:List F} (h1:eF e f) (h2:asB e xs):asB e (f::xs):=⟨h1,h2⟩
theorem cF0 {e:Nat->Int}:asB e []:=trivial
theorem a8W {e:Nat->Int} {a b:List F} (ha:asB e a) (hb:asB e b):asB e (a++b):=by
 induction a with | nil=>exact hb | cons _ _ ih=>exact⟨ha.1,ih ha.2⟩
def okC (xs:List F) (t:CT):Bool:=let p:=bjA xs [] [];rC t p.1 p.2
section S
private theorem nae (a b:Nat):Nat.add a b=a+b:=rfl
private theorem nme (a b:Nat):Nat.mul a b=a*b:=rfl
private def H2:List Int->List Int->List Int | [],ys=>ys | x::xs,[]=>x::xs | x::xs,y::ys=>(x+y)::H2 xs ys
private def T4 (c:Int):List Int->List Int | []=>[] | x::xs=>c*x::T4 c xs
private def uL:Nat->List Int | 0=>[1] | n+1=>0::uL n
private def dV (e:Nat->Int) (i:Nat):List Int->Int | []=>0 | c::cs=>c*e i+dV e (i+1) cs
private def dI (e:Nat->Int):List Int->Int | []=>0 | c::cs=>c+dV e 0 cs
private def N1 (B:Int):List Int->Int | []=>0 | c::cs=>c+B*N1 B cs
private def sA:List Int->Nat | []=>0 | c::cs=>c.natAbs+sA cs
private theorem y0t (e:Nat->Int):∀ i f g,dV e i (H2 f g)=dV e i f+dV e i g
 | _,[],_=>by simp[H2,dV] | _,_::_,[]=>by simp[H2,dV] | i,x::f,y::g=>by simp only[H2,dV,y0t e (i+1) f g];ring
private theorem T1 (e:Nat->Int):∀ f g,dI e (H2 f g)=dI e f+dI e g
 | [],_=>by simp[H2,dI] | _::_,[]=>by simp[H2,dI] | x::f,y::g=>by simp only[H2,dI,y0t];ring
private theorem y0u (e:Nat->Int) (c:Int):∀ i f,dV e i (T4 c f)=c*dV e i f
 | _,[]=>by simp[T4,dV] | i,x::f=>by simp only[T4,dV,y0u e c (i+1) f];ring
private theorem y2h (e:Nat->Int) (c:Int):∀ f,dI e (T4 c f)=c*dI e f
 | []=>by simp[T4,dI] | x::f=>by simp only[T4,dI,y0u];ring
private theorem U0 (B:Int):∀ f g,N1 B (H2 f g)=N1 B f+N1 B g
 | [],_=>by simp[H2,N1] | _::_,[]=>by simp[H2,N1] | x::f,y::g=>by simp only[N1,H2,U0 B f g];ring
private theorem Z2 (B c:Int):∀ f,N1 B (T4 c f)=c*N1 B f
 | []=>by simp[T4,N1] | x::f=>by simp only[T4,N1,Z2 B c f];ring
private theorem I6:∀ f g,sA (H2 f g)<=sA f+sA g
 | [],_=>by simp[H2,sA] | _::_,[]=>by simp[H2,sA] | x::f,y::g=>by have:=I6 f g;have:=Int.natAbs_add_le x y;simp only[H2,sA];omega
private theorem Z6 (c:Int):∀ f,sA (T4 c f)<=c.natAbs*sA f
 | []=>by simp[T4,sA] | x::f=>by have:=Z6 c f;simp only[T4,sA,Int.natAbs_mul,Nat.mul_add];omega
private theorem y2i (e:Nat->Int):∀ i j,dV e i (uL j)=e (i+j)
 | i,0=>by simp[uL,dV] | i,j+1=>by simp only[uL,dV,zero_mul,zero_add,y2i e (i+1) j];congr 1;omega
private theorem y0U (B:Int):∀ j,N1 B (uL j)=B^j
 | 0=>by simp[uL,N1] | j+1=>by simp only[uL,N1,zero_add,y0U B j,pow_succ']
private theorem y1v:∀ j,sA (uL j)=1 | 0=>by decide | j+1=>by simp[uL,sA,y1v j]
private theorem y2j (B:Int) (hB:0<B):∀ cs:List Int,(sA cs:Int)<B->N1 B cs=0->∀ e i,dV e i cs=0
 | [],_,_,_,_=>rfl
 | c::cs,hr,he,e,i=>by
  simp only[sA,Nat.cast_add] at hr;simp only[N1] at he
  have ht:N1 B cs=0:=by
   by_contra hn;have h1:1<=|N1 B cs|:=Int.one_le_abs hn;have hc:|c|=(c.natAbs:Int):=Int.abs_eq_natAbs c
   have hm:B<=|B*N1 B cs|:=by rw[abs_mul,abs_of_pos hB];exact le_mul_of_one_le_right (le_of_lt hB) h1
   have hb:B*N1 B cs=-c:=by omega
   rw[hb,abs_neg,hc] at hm;omega
  have hc0:c=0:=by rw[ht,mul_zero,add_zero] at he;exact he
  simp only[dV,hc0,zero_mul,zero_add,y2j B hB cs (by omega) ht e (i+1)]
private def lL:List (Nat×Int)->List Int | []=>[] | (v,c)::xs=>H2 (0::T4 c (uL v)) (lL xs)
private theorem y0s (e:Nat->Int):∀ xs,dI e (lL xs)=eL e xs
 | []=>rfl | (v,c)::xs=>by simp only[lL,T1,y0s e xs,eL];simp only[dI,y0u,y2i,zero_add]
private theorem y0w:∀ xs,N1 (B40:Int) (lL xs)=((eTs xs).p:Int)-(eTs xs).n/\sA (lL xs)<=(eTs xs).r
 | []=>⟨by simp[lL,N1,eTs],by simp[lL,sA,eTs]⟩
 | (v,c)::xs=>by
  obtain⟨h1,h2⟩:=y0w xs
  have hsh:(Nat.shiftLeft 1 (40*Nat.add v 1):Int)=(B40:Int)^(v+1):=by
   change ((1<<<(40*(v+1)):Nat):Int)=((1099511627776:Nat):Int)^(v+1)
   rw[Nat.shiftLeft_eq,one_mul];push_cast;have:((1099511627776:Int))=2^40:=by norm_num
   rw[this,<-pow_mul]
  have htm:N1 (B40:Int) (0::T4 c (uL v))=((eTm c v).p:Int)-(eTm c v).n/\sA (0::T4 c (uL v))<=(eTm c v).r:=by
   simp only[N1,zero_add,Z2,y0U,sA,Int.natAbs_zero,zero_add]
   cases c with
   | ofNat m=>
    refine⟨?_,?_⟩
    ·simp only[eTm,Int.ofNat_eq_natCast,Nat.cast_zero,sub_zero,nme,Nat.cast_mul];rw[hsh,pow_succ'];ring
    ·have:=Z6 (Int.ofNat m) (uL v);rw[y1v] at this;simp only[eTm,Int.ofNat_eq_natCast,Int.natAbs_natCast,mul_one] at this ⊢;exact this
   | negSucc m=>
    refine⟨?_,?_⟩
    ·simp only[eTm,Int.negSucc_eq,Nat.succ_eq_add_one,Nat.cast_zero,zero_sub,nme,Nat.cast_mul];rw[hsh,pow_succ'];push_cast;ring
    ·have:=Z6 (Int.negSucc m) (uL v);rw[y1v] at this;simp only[eTm,Nat.succ_eq_add_one,mul_one] at this ⊢;exact this
  refine⟨?_,?_⟩
  ·simp only[lL,U0,eTs,nae,Nat.cast_add,htm.1,h1];ring
  ·have:=I6 (0::T4 c (uL v)) (lL xs);simp only[lL,eTs,nae];omega
private def Gd (e:Nat->Int) (p n r:Nat):Prop:=∃ cs:List Int,dI e cs<=0/\N1 (B40:Int) cs=(p:Int)-n/\sA cs<=r
private def E5 (e:Nat->Int) (c:NC):Prop:=if c.neg then Gd e 0 c.mag c.rad else Gd e c.mag 0 c.rad
private def Z4 (e:Nat->Int):EF->Prop | .le c=>E5 e c | .an a b=>Z4 e a/\Z4 e b | .or a b=>Z4 e a\/Z4 e b
private theorem gd0 (e:Nat->Int):Gd e 0 0 0:=⟨[],by simp[dI,dV],by simp[N1],by simp[sA]⟩
private theorem y2m {e:Nat->Int} {p n r:Nat} (h:Gd e p n r):E5 e (nN3 p n r):=by
 obtain⟨cs,hd,he,hr⟩:=h;unfold nN3 E5;cases hb:Nat.ble n p with
 | false=>
  dsimp only;rw[if_pos rfl]
  have:¬(n<=p):=fun hle=>by rw[Nat.ble_eq.mpr hle] at hb;cases hb
  exact⟨cs,hd,by rw[he];change _=0-((n-p:Nat):Int);omega,hr⟩
 | true=>
  dsimp only;rw[if_neg Bool.false_ne_true]
  have:=Nat.ble_eq.mp hb
  exact⟨cs,hd,by rw[he];change _=((p-n:Nat):Int)-0;omega,hr⟩
private theorem y0V {e:Nat->Int} {p n r:Nat} {c:NC} (w:Nat) (h1:Gd e p n r) (h2:E5 e c):
  (c.neg=false->Gd e (Nat.add p (Nat.mul w c.mag)) n (Nat.add r (Nat.mul w c.rad)))/\
  (c.neg=true->Gd e p (Nat.add n (Nat.mul w c.mag)) (Nat.add r (Nat.mul w c.rad))):=by
 obtain⟨c1,hd1,he1,hr1⟩:=h1
 have st:∀ {p2 n2 r2:Nat},Gd e p2 n2 r2->Gd e (Nat.add p (Nat.mul w p2)) (Nat.add n (Nat.mul w n2)) (Nat.add r (Nat.mul w r2)):=by
  rintro p2 n2 r2 ⟨c2,hd2,he2,hr2⟩;refine⟨H2 c1 (T4 w c2),?_,?_,?_⟩
  ·rw[T1,y2h];have hw:(0:Int)<=w:=Int.natCast_nonneg w;nlinarith
  ·simp only[nae,nme];rw[U0,Z2,he1,he2];push_cast;ring
  ·have:=I6 c1 (T4 w c2);have hs:=Z6 (w:Int) c2;simp only[Int.natAbs_natCast] at hs
   have:=Nat.mul_le_mul_left w hr2;simp only[nae,nme];omega
 constructor
 ·intro hf;unfold E5 at h2;rw[hf,if_neg Bool.false_ne_true] at h2;simpa[nae,nme] using st h2
 ·intro ht;unfold E5 at h2;rw[ht,if_pos rfl] at h2;simpa[nae,nme] using st h2
private theorem I3 {e:Nat->Int} {r:R} (hr:eR e r):E5 e (eRn r):=by
 rcases r with ⟨c,xs⟩;obtain⟨h1,h2⟩:=y0w xs;unfold eRn;dsimp only
 cases c with
 | ofNat m=>
  apply y2m;refine⟨H2 [Int.ofNat m] (lL xs),?_,?_,?_⟩
  ·rw[T1,y0s];simpa[dI,dV,eR] using hr
  ·rw[U0,h1];simp only[N1,mul_zero,add_zero,nae,Int.ofNat_eq_natCast];push_cast;ring
  ·have:=I6 [Int.ofNat m] (lL xs);simp only[sA,Int.ofNat_eq_natCast,Int.natAbs_natCast,add_zero,nae] at this ⊢;omega
 | negSucc m=>
  apply y2m;refine⟨H2 [Int.negSucc m] (lL xs),?_,?_,?_⟩
  ·rw[T1,y0s];simpa[dI,dV,eR] using hr
  ·rw[U0,h1];simp only[N1,mul_zero,add_zero,nae,Nat.succ_eq_add_one,Int.negSucc_eq];push_cast;ring
  ·have:=I6 [Int.negSucc m] (lL xs);simp only[sA,add_zero,nae,Nat.succ_eq_add_one] at this ⊢
   have hna:(Int.negSucc m).natAbs=m+1:=rfl;rw[hna] at this;omega
private theorem I2 {e:Nat->Int}:∀ {f:F},eF e f->Z4 e (eFn f)
 | .le _,h=>I3 h | .and _ _,h=>⟨I2 h.1,I2 h.2⟩ | .or _ _,h=>h.imp I2 I2
private theorem y1u {e:Nat->Int} {p n r:Nat} (hg:Gd e p n r) (ho:bEG p n r=true):False:=by
 obtain⟨cs,hd,hev,hr⟩:=hg;simp only[bEG,Bool.and_eq_true,Nat.ble_eq,nae,M40] at ho
 cases cs with
 | nil=>simp only[N1] at hev;omega
 | cons c0 tl=>
  simp only[dI] at hd;simp only[N1] at hev;simp only[sA] at hr
  have hBp:(0:Int)<(B40:Int):=by decide
  have ht:N1 (B40:Int) tl=0:=by
   by_contra hn;have h1:1<=|N1 (B40:Int) tl|:=Int.one_le_abs hn
   have hm:(B40:Int)<=|(B40:Int)*N1 (B40:Int) tl|:=by rw[abs_mul,abs_of_pos hBp];exact le_mul_of_one_le_right (le_of_lt hBp) h1
   have hc0:|c0|=(c0.natAbs:Int):=Int.abs_eq_natAbs c0
   have hd2:(B40:Int)*N1 (B40:Int) tl=(p:Int)-n-c0:=by omega
   rw[hd2] at hm;have htr:|(p:Int)-n-c0|<=|(p:Int)-n|+|c0|:=abs_sub _ _
   have hpn:|(p:Int)-n|=(p:Int)-n:=abs_of_nonneg (by omega)
   rw[hpn,hc0] at htr;have hB:(B40:Int)=1099511627776:=rfl;omega
  have hd0:=y2j (B40:Int) hBp tl (by have hB:(B40:Int)=1099511627776:=rfl;omega) ht e 0
  rw[ht,mul_zero,add_zero] at hev;rw[hd0,add_zero] at hd;omega
private theorem y2l {α:Type} {xs:List α} {n:Nat} {x:α} (h:gAt xs n=some x):x∈xs:=by
 induction xs generalizing n with
 | nil=>simp[gAt] at h
 | cons y ys ih=>cases n with | zero=>simp[gAt] at h;subst h;exact List.mem_cons_self | succ k=>exact List.mem_cons_of_mem _ (ih h)
private theorem y2u {α:Type} {xs:List α} {n:Nat} {y:α} {ys:List α} (h:tAt xs n=some (y,ys)):y∈xs/\∀ z∈ys,z∈xs:=by
 induction xs generalizing n ys with
 | nil=>simp[tAt] at h
 | cons x xs ih=>
  cases n with
  | zero=>simp[tAt] at h;rcases h with ⟨rfl,rfl⟩;exact⟨List.mem_cons_self,fun _ hz=>List.mem_cons_of_mem _ hz⟩
  | succ k=>
   simp only[tAt] at h;cases ht:tAt xs k with
   | none=>rw[ht] at h;cases h
   | some p=>
    rw[ht] at h;rcases p with ⟨y',ys'⟩;simp only[Option.some.injEq,Prod.mk.injEq] at h;rcases h with ⟨rfl,rfl⟩
    obtain⟨hy,hys⟩:=ih ht
    exact⟨List.mem_cons_of_mem _ hy,fun z hz=>by rcases List.mem_cons.mp hz with rfl|hz';exact List.mem_cons_self;exact List.mem_cons_of_mem _ (hys z hz')⟩
private theorem y0r {e:Nat->Int} {f:EF} {rs:List NC} {fs:List EF}
  (hf:Z4 e f) (hR:∀ c∈rs,E5 e c) (hF:∀ g∈fs,Z4 e g):
  (∀ c∈(adE f rs fs).1,E5 e c)/\(∀ g∈(adE f rs fs).2,Z4 e g):=by
 induction f generalizing rs fs with
 | le c=>exact⟨fun _ hx=>by rcases List.mem_cons.mp hx with rfl|hx';exact hf;exact hR _ hx',hF⟩
 | an a b iha ihb=>obtain⟨hR1,hF1⟩:=iha hf.1 hR hF;exact ihb hf.2 hR1 hF1
 | or a b _ _=>exact⟨hR,fun _ hg=>by rcases List.mem_cons.mp hg with rfl|hg';exact hf;exact hF _ hg'⟩
private theorem y2g {e:Nat->Int} {xs:List F} {rs:List NC} {fs:List EF}
  (hX:asB e xs) (hR:∀ c∈rs,E5 e c) (hF:∀ g∈fs,Z4 e g):
  (∀ c∈(bjA xs rs fs).1,E5 e c)/\(∀ g∈(bjA xs rs fs).2,Z4 e g):=by
 induction xs generalizing rs fs with
 | nil=>exact⟨hR,hF⟩
 | cons f xs ih=>obtain⟨hR1,hF1⟩:=y0r (I2 hX.1) hR hF;exact ih hX.2 hR1 hF1
private theorem rSs {e:Nat->Int} {rs:List NC} {k p n r b p' n' r' b':Nat}
  (hR:∀ c∈rs,E5 e c) (hg:Gd e p n r) (h:rS rs k p n r b=some (p',n',r',b')):Gd e p' n' r':=by
 induction k generalizing p n r b with
 | zero=>simp[rS] at h;rcases h with ⟨rfl,rfl,rfl,_⟩;exact hg
 | succ k ih=>
  simp only[rS] at h;cases hm:gAt rs (Nat.land b 127) with
  | none=>rw[hm] at h;cases h
  | some c=>
   rw[hm] at h;dsimp only at h;have hc:=y0V (rW (Nat.shiftRight b 7)).1 hg (hR c (y2l hm))
   cases hn:c.neg<;>rw[hn] at h<;>dsimp only at h
   ·exact ih (hc.1 hn) h
   ·exact ih (hc.2 hn) h
private theorem rPs {e:Nat->Int} {rs:List NC} {k p n r b p' n' r' b':Nat}
  (hR:∀ c∈rs,E5 e c) (hg:Gd e p n r) (h:rP rs k p n r b=some (p',n',r',b')):Gd e p' n' r':=by
 induction k generalizing p n r b with
 | zero=>simp[rP] at h;rcases h with ⟨rfl,rfl,rfl,_⟩;exact hg
 | succ k ih=>
  simp only[rP] at h;cases hm:gAt rs (Nat.land b 127) with
  | none=>rw[hm] at h;cases h
  | some c=>
   rw[hm] at h;dsimp only at h;have hc:=y0V (b9E p n (Nat.land (Nat.shiftRight b 7) 31) c.neg c.mag) hg (hR c (y2l hm))
   cases hn:c.neg<;>rw[hn] at h<;>dsimp only at h
   ·have hc':=hc.1 hn;rw[hn] at hc';exact ih hc' h
   ·have hc':=hc.2 hn;rw[hn] at hc';exact ih hc' h
private theorem cLs {e:Nat->Int} {rs:List NC} {b b':Nat} (hR:∀ c∈rs,E5 e c) (h:cL rs b=some b'):False:=by
 dsimp only[cL] at h
 cases h1:rS rs (Nat.add (Nat.land b 15) 1) 0 0 0 (Nat.shiftRight b 9) with
 | none=>rw[h1] at h;cases h
 | some p1=>
  rw[h1] at h;rcases p1 with ⟨p1,n1,r1,b1⟩;dsimp only at h
  have hg1:=rSs hR (gd0 e) h1
  cases h2:rP rs (Nat.land (Nat.shiftRight b 4) 31) p1 n1 r1 b1 with
  | none=>rw[h2] at h;cases h
  | some p2=>
   rw[h2] at h;rcases p2 with ⟨p2,n2,r2,b2⟩;dsimp only at h
   have hg2:=rPs hR hg1 h2
   split at h
   ·rename_i ho;exact y1u hg2 ho
   ·cases h
private theorem rTs {e:Nat->Int} {f b b':Nat} {rs:List NC} {fs:List EF}
  (hR:∀ c∈rs,E5 e c) (hF:∀ g∈fs,Z4 e g) (h:rT rs fs f b=some b'):False:=by
 induction f generalizing rs fs b b' with
 | zero=>simp[rT] at h
 | succ f ih=>
  simp only[rT] at h;split at h
  ·exact cLs hR h
  ·cases ht:tAt fs (Nat.land (Nat.shiftRight b 2) 63) with
   | none=>rw[ht] at h;cases h
   | some pf=>
    rw[ht] at h;rcases pf with ⟨g,fs'⟩;obtain⟨hm,hsm⟩:=y2u ht
    have hfs':∀ z∈fs',Z4 e z:=fun z hz=>hF z (hsm z hz)
    cases g with
    | le _=>cases h | an _ _=>cases h
    | or x y=>
     dsimp only at h
     cases hA:rT (adE x rs fs').1 (adE x rs fs').2 f (Nat.shiftRight (Nat.shiftRight b 2) 6) with
     | none=>rw[hA] at h;cases h
     | some b3=>
      rw[hA] at h;rcases hF (.or x y) hm with hx|hy
      ·obtain⟨rA,fA⟩:=y0r hx hR hfs';exact ih rA fA hA
      ·obtain⟨rB,fB⟩:=y0r hy hR hfs';exact ih rB fB h
  ·cases hA:rT (eRn (1-(rZ (Nat.shiftRight (Nat.shiftRight b 2) 5)).1,[(Nat.land (Nat.shiftRight b 2) 31,1)])::rs) fs f (rZ (Nat.shiftRight (Nat.shiftRight b 2) 5)).2 with
   | none=>rw[hA] at h;cases h
   | some b4=>
    rw[hA] at h;set v:=Nat.land (Nat.shiftRight b 2) 31;set k:=(rZ (Nat.shiftRight (Nat.shiftRight b 2) 5)).1
    rcases lt_or_ge (e v) k with hlt|hge
    ·have hr:E5 e (eRn (1-k,[(v,1)])):=I3 (by simp[eR,eL];omega)
     exact ih (fun _ h'=>by rcases List.mem_cons.mp h' with rfl|h';exact hr;exact hR _ h') hF hA
    ·have hr:E5 e (eRn (k,[(v,-1)])):=I3 (by simp[eR,eL];omega)
     exact ih (fun _ h'=>by rcases List.mem_cons.mp h' with rfl|h';exact hr;exact hR _ h') hF h
  ·cases h
private theorem rCs {e:Nat->Int} {t:CT} {rs:List NC} {fs:List EF}
  (hR:∀ c∈rs,E5 e c) (hF:∀ g∈fs,Z4 e g) (h:rC t rs fs=true):False:=by
 induction t generalizing rs fs with
 | s b=>
  dsimp only[rC] at h;cases hr:rT rs fs 48 b with
  | none=>rw[hr] at h;cases h
  | some _=>exact rTs hR hF hr
 | o i l r ihl ihr=>
  dsimp only[rC] at h;cases ht:tAt fs i with
  | none=>rw[ht] at h;cases h
  | some pf=>
   rw[ht] at h;rcases pf with ⟨g,fs'⟩;obtain⟨hm,hsm⟩:=y2u ht
   have hfs':∀ z∈fs',Z4 e z:=fun z hz=>hF z (hsm z hz)
   cases g with
   | le _=>cases h | an _ _=>cases h
   | or x y=>
    simp only[Bool.and_eq_true] at h
    rcases hF (.or x y) hm with hx|hy
    ·obtain⟨rA,fA⟩:=y0r hx hR hfs';exact ihl rA fA h.1
    ·obtain⟨rB,fB⟩:=y0r hy hR hfs';exact ihr rB fB h.2
 | k v z l r ihl ihr=>
  simp only[rC,Bool.and_eq_true] at h
  rcases lt_or_ge (e v) z with hlt|hge
  ·have hr:E5 e (eRn (1-z,[(v,1)])):=I3 (by simp[eR,eL];omega)
   exact ihl (fun _ h'=>by rcases List.mem_cons.mp h' with rfl|h';exact hr;exact hR _ h') hF h.1
  ·have hr:E5 e (eRn (z,[(v,-1)])):=I3 (by simp[eR,eL];omega)
   exact ihr (fun _ h'=>by rcases List.mem_cons.mp h' with rfl|h';exact hr;exact hR _ h') hF h.2
end S
theorem goC {e:Nat->Int} {xs:List F} {t:CT} (hX:asB e xs) (h:okC xs t=true:=by decide +kernel):False:=by
 dsimp only[okC] at h
 obtain⟨hR,hF⟩:=y2g hX (fun _ hx=>False.elim (List.not_mem_nil hx)) (fun _ hx=>False.elim (List.not_mem_nil hx))
 exact rCs hR hF h
end DT
namespace DT
def E (i v k r e w g a D ca H d pe pg pt pd g4 gp h7:Int):Nat->Int|0=>i|1=>v|2=>k|3=>r|4=>e|5=>w|6=>g|7=>a|8=>D|9=>ca|10=>H|11=>d|12=>pe|13=>pg|14=>pt|15=>pd|16=>g4|17=>gp| _=>h7
def stF:List F:=[L (0,[(0,-1)]),L (0,[(1,-1)]),L (-1,[(0,1),(1,1)]),L (0,[(4,-1)]),L (-1,[(4,1)]),L (0,[(3,-1)]),L (0,[(0,-1),(2,-1)]),L (0,[(0,-3),(1,4),(2,-2),(5,1)]),L (0,[(7,-1)])]
def b0F:List F:=[A (L (0,[(6,1)])) (L (0,[(6,-1)])),L (0,[(0,-1),(3,-1),(5,1)]),O (L (0,[(5,-1)])) (L (0,[(2,-1),(5,-1)])),O (L (0,[(1,1)])) (A (L (2,[(3,-1)])) (L (0,[(5,1)]))),O (L (0,[(1,1)])) (O (L (0,[(5,-1)])) (L (1,[(2,-1),(5,-1)]))),O (L (0,[(0,1),(1,1)])) (A (L (0,[(4,1)])) (L (0,[(4,-1)]))),O (L (0,[(3,1)])) (O (L (2,[(3,-1)])) (O (L (0,[(5,1)])) (O (L (2,[(5,-1)])) (L (-1,[(2,1)]))))),A (L (0,[(3,1),(4,-1),(12,-2)])) (L (0,[(3,-1),(4,1),(12,2)]))]
def b3F:List F:=[A (L (0,[(3,1),(5,1),(6,-2),(7,-1)])) (L (0,[(3,-1),(5,-1),(6,2),(7,1)])),L (0,[(0,-1),(1,4),(3,-2),(5,1)]),L (-2,[(0,-5),(3,-4),(4,2),(5,5),(6,-4)]),O (L (0,[(1,1)])) (A (L (-1,[(4,1)])) (L (1,[(4,-1)]))),O (L (0,[(1,1)])) (A (L (-1,[(7,1)])) (L (1,[(7,-1)]))),A (L (0,[(3,1),(4,-1),(12,-2)])) (L (0,[(3,-1),(4,1),(12,2)]))]
def b9F:F:=L (0,[(9,-1)])
def gOl:F:=L (-34,[(0,-31),(2,8),(5,-4),(9,-1)])
def ga9:F:=O (L (-1,[(2,1)])) (O (L (1,[(3,-1)])) (O (L (1,[(5,1)])) (O (L (1,[(5,-1)])) (O (L (1,[(0,-1)])) (O (L (1,[(1,-1)])) (A (L (4,[(9,-1)])) (L (-43,[(2,20),(9,-1)]))))))))
def gyz:F:=O (L (-5,[(2,1)])) (O (L (1,[(3,-1)])) (O (L (0,[(5,1)])) (O (L (2,[(5,-1)])) (O (L (0,[(0,1)])) (L (-54,[(2,20),(9,-1)]))))))
def coS:F:=O (L (0,[(8,-1)])) (A (L (-1,[(14,1),(18,-2)])) (L (1,[(14,-1),(18,2)])))
def vrF:F:=O (L (0,[(1,1)])) (L (2,[(3,-1)]))
def veF:F:=O (L (0,[(1,1)])) (A (L (-1,[(4,1)])) (L (1,[(4,-1)])))
def knF:F:=A (L (0,[(2,1),(3,-1),(5,1)])) (L (0,[(2,-1),(3,1),(5,-1)]))
def lhF:F:=L (16,[(10,-1)])
def gOr:F:=O (A (L (0,[(2,1),(3,-1),(5,1)])) (L (0,[(2,-1),(3,1),(5,-1)]))) (O (L (0,[(2,1),(3,-1),(5,1),(10,1)])) (L (0,[(2,-1),(3,1),(5,-1),(10,1)])))
def gsF:F:=O (A (L (0,[(6,1),(10,-8)])) (L (0,[(6,-1),(10,8)]))) (L (0,[(6,-1),(10,16)]))
def tsF:F:=O (L (0,[(11,-1)])) (O (L (0,[(2,1),(3,-1),(5,1),(10,-9)])) (L (0,[(2,-1),(3,1),(5,-1),(10,11)])))
def gyG:F:=O (L (0,[(11,-1)])) (O (L (0,[(2,1),(3,-1),(5,1),(10,3)])) (O (L (0,[(2,-1),(3,1),(5,-1),(10,3)])) (O (A (L (0,[(2,1),(3,-1),(5,1),(10,-1)])) (L (0,[(2,-1),(3,1),(5,-1),(10,1)]))) (A (L (0,[(2,1),(3,-1),(5,1),(10,1)])) (L (0,[(2,-1),(3,1),(5,-1),(10,-1)]))))))
def gyF (c:Int):F:=O (L (0,[(8,-1)])) (O (L (3*c,[(2,1),(3,-1),(5,1)])) (O (L (3*c,[(2,-1),(3,1),(5,-1)])) (O (A (L (-c,[(2,1),(3,-1),(5,1)])) (L (c,[(2,-1),(3,1),(5,-1)]))) (A (L (c,[(2,1),(3,-1),(5,1)])) (L (-c,[(2,-1),(3,1),(5,-1)]))))))
def hW0 (c:Int):F:=O (L (0,[(2,-1),(3,1),(5,-1),(8,-c)])) (L (0,[(2,1),(3,-1),(5,1),(8,-c)]))
def hW1:F:=O (L (0,[(2,-1),(3,1),(5,-1),(11,-1)])) (L (0,[(2,1),(3,-1),(5,1),(11,-1)]))
section
variable {i v k r e w g a D ca H d pe pg pt pd g4 gp h7:Int}
theorem stH (ii:0<=i) (vn:0<=v) (iv:i+v<=1) (en:0<=e) (eu:e<=1) (rn:0<=r) (ki: -i<=k) (so:4*v-3*i<=2*k-w) (an:0<=a):asB (E i v k r e w g a D ca H d pe pg pt pd g4 gp h7) stF:=by simp only[asB,stF,eF,eR,eL,E];exact⟨(by clear*-ii;omega),⟨(by clear*-vn;omega),⟨(by clear*-iv;omega),⟨(by clear*-en;omega),⟨(by clear*-eu;omega),⟨(by clear*-rn;omega),⟨(by clear*-ki;omega),⟨(by clear*-so;omega),⟨(by clear*-an;omega),trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem b0H (g0:g=0) (wi:w<=r+i) (y2:0<=w\/ -w<=k) (y4:v<=0\/2<=r/\w<=0) (z6:v<=0\/0<=w\/1-w<=k) (y1:i+v<=0\/e=0) (y5:r<=0\/2<=r\/w<=0\/2<=w\/k<=1) (pee:r-e=2*pe):asB (E i v k r e w g a D ca H d pe pg pt pd g4 gp h7) b0F:=by simp only[asB,b0F,eF,eR,eL,E];exact⟨⟨(by clear*-g0;omega),(by clear*-g0;omega)⟩,⟨(by clear*-wi;omega),⟨(y2.imp (fun z=>(by clear*-z;omega)) (fun z=>(by clear*-z;omega))),⟨(y4.imp (fun z=>(by clear*-z;omega)) (fun z=>⟨(by clear*-z;omega),(by clear*-z;omega)⟩)),⟨(z6.imp (fun z=>(by clear*-z;omega)) (fun z=>(z.imp (fun z=>(by clear*-z;omega)) (fun z=>(by clear*-z;omega))))),⟨(y1.imp (fun z=>(by clear*-z;omega)) (fun z=>⟨(by clear*-z;omega),(by clear*-z;omega)⟩)),⟨(y5.imp (fun z=>(by clear*-z;omega)) (fun z=>(z.imp (fun z=>(by clear*-z;omega)) (fun z=>(z.imp (fun z=>(by clear*-z;omega)) (fun z=>(z.imp (fun z=>(by clear*-z;omega)) (fun z=>(by clear*-z;omega))))))))),⟨⟨(by clear*-pee;omega),(by clear*-pee;omega)⟩,trivial⟩⟩⟩⟩⟩⟩⟩⟩
theorem b3H (wm:w=2*g+a-r) (wv:w<=2*r+i-4*v) (wp:5*w<=4*g+4*r-2*e+5*i+2) (w3:v<=0\/e=1) (z8:v<=0\/a=1) (pee:r-e=2*pe):asB (E i v k r e w g a D ca H d pe pg pt pd g4 gp h7) b3F:=by simp only[asB,b3F,eF,eR,eL,E];exact⟨⟨(by clear*-wm;omega),(by clear*-wm;omega)⟩,⟨(by clear*-wv;omega),⟨(by clear*-wp;omega),⟨(w3.imp (fun z=>(by clear*-z;omega)) (fun z=>⟨(by clear*-z;omega),(by clear*-z;omega)⟩)),⟨(z8.imp (fun z=>(by clear*-z;omega)) (fun z=>⟨(by clear*-z;omega),(by clear*-z;omega)⟩)),⟨⟨(by clear*-pee;omega),(by clear*-pee;omega)⟩,trivial⟩⟩⟩⟩⟩⟩
theorem bWl (h:0<=ca):eF (E i v k r e w g a D ca H d pe pg pt pd g4 gp h7) b9F:=by simp only[b9F,eF,eR,eL,E];omega
theorem c5X (h:8*k-4*w-34-31*i<=ca):eF (E i v k r e w g a D ca H d pe pg pt pd g4 gp h7) gOl:=by simp only[gOl,eF,eR,eL,E];omega
theorem lhH (h:16<=H):eF (E i v k r e w g a D ca H d pe pg pt pd g4 gp h7) lhF:=by simp only[lhF,eF,eR,eL,E];omega
theorem knH (h:k=r-w):eF (E i v k r e w g a D ca H d pe pg pt pd g4 gp h7) knF:=by simp only[knF,eF,eR,eL,E];exact⟨by omega,by omega⟩
theorem veH (h:v<=0\/e=1):eF (E i v k r e w g a D ca H d pe pg pt pd g4 gp h7) veF:=by simp only[veF,eF,eR,eL,E];exact h.imp (fun z=>by omega) (fun z=>⟨by omega,by omega⟩)
theorem vrH (h:v<=0\/2<=r):eF (E i v k r e w g a D ca H d pe pg pt pd g4 gp h7) vrF:=by simp only[vrF,eF,eR,eL,E];exact h.imp (fun z=>by omega) (fun z=>by omega)
theorem mkL (r0:R) (h:eR (E i v k r e w g a D ca H d pe pg pt pd g4 gp h7) r0):eF (E i v k r e w g a D ca H d pe pg pt pd g4 gp h7) (L r0):=h
theorem mkE (r1 r2:R) (h:eR (E i v k r e w g a D ca H d pe pg pt pd g4 gp h7) r1/\eR (E i v k r e w g a D ca H d pe pg pt pd g4 gp h7) r2):eF (E i v k r e w g a D ca H d pe pg pt pd g4 gp h7) (A (L r1) (L r2)):=h
theorem cY7 {c:Int} (h:0<=D\/k-r+w<=-3*c\/3*c<=k-r+w\/k-r+w=c\/k-r+w=-c):eF (E i v k r e w g a D ca H d pe pg pt pd g4 gp h7) (gyF c):=by
 simp only[gyF,eF,eR,eL,E];rcases h with z|z|z|z|z
 ·exact .inl (by omega)
 ·exact .inr (.inl (by omega))
 ·exact .inr (.inr (.inl (by omega)))
 ·exact .inr (.inr (.inr (.inl ⟨by omega,by omega⟩)))
 ·exact .inr (.inr (.inr (.inr ⟨by omega,by omega⟩)))
theorem jRw (h:0<=d\/k-r+w<=-3*H\/3*H<=k-r+w\/k-r+w=H\/k-r+w=-H):eF (E i v k r e w g a D ca H d pe pg pt pd g4 gp h7) gyG:=by
 simp only[gyG,eF,eR,eL,E];rcases h with z|z|z|z|z
 ·exact .inl (by omega)
 ·exact .inr (.inl (by omega))
 ·exact .inr (.inr (.inl (by omega)))
 ·exact .inr (.inr (.inr (.inl ⟨by omega,by omega⟩)))
 ·exact .inr (.inr (.inr (.inr ⟨by omega,by omega⟩)))
theorem ejS {c:Int} (h:-(k-r+w)<=c*D\/k-r+w<=c*D):eF (E i v k r e w g a D ca H d pe pg pt pd g4 gp h7) (hW0 c):=by
 simp only[hW0,eF,eR,eL,E,neg_mul];exact h.imp (fun z=>by omega) (fun z=>by omega)
theorem m2o (h:-(k-r+w)<=d\/k-r+w<=d):eF (E i v k r e w g a D ca H d pe pg pt pd g4 gp h7) hW1:=by
 simp only[hW1,eF,eR,eL,E];exact h.imp (fun z=>by omega) (fun z=>by omega)
theorem dgz (h:0<=D\/pt=2*h7+1):eF (E i v k r e w g a D ca H d pe pg pt pd g4 gp h7) coS:=by
 simp only[coS,eF,eR,eL,E];exact h.imp (fun z=>by omega) (fun z=>⟨by omega,by omega⟩)
theorem jbx (h:k<=1\/1<=r\/w<=-1\/1<=w\/1<=i\/1<=v\/4<=ca/\20*k-43<=ca):eF (E i v k r e w g a D ca H d pe pg pt pd g4 gp h7) ga9:=by
 simp only[ga9,eF,eR,eL,E];rcases h with z|z|z|z|z|z|⟨z1,z2⟩
 ·exact .inl (by omega)
 ·exact .inr (.inl (by omega))
 ·exact .inr (.inr (.inl (by omega)))
 ·exact .inr (.inr (.inr (.inl (by omega))))
 ·exact .inr (.inr (.inr (.inr (.inl (by omega)))))
 ·exact .inr (.inr (.inr (.inr (.inr (.inl (by omega))))))
 ·exact .inr (.inr (.inr (.inr (.inr (.inr ⟨by omega,by omega⟩)))))
theorem jRr (h:k<=5\/1<=r\/w<=0\/2<=w\/i<=0\/20*k-54<=ca):eF (E i v k r e w g a D ca H d pe pg pt pd g4 gp h7) gyz:=by
 simp only[gyz,eF,eR,eL,E];rcases h with z|z|z|z|z|z
 ·exact .inl (by omega)
 ·exact .inr (.inl (by omega))
 ·exact .inr (.inr (.inl (by omega)))
 ·exact .inr (.inr (.inr (.inl (by omega))))
 ·exact .inr (.inr (.inr (.inr (.inl (by omega)))))
 ·exact .inr (.inr (.inr (.inr (.inr (by omega)))))
theorem kkJ (h:k-r+w=0\/k-r+w<=-H\/H<=k-r+w):eF (E i v k r e w g a D ca H d pe pg pt pd g4 gp h7) gOr:=by
 simp only[gOr,eF,eR,eL,E];rcases h with z|z|z
 ·exact .inl ⟨by omega,by omega⟩
 ·exact .inr (.inl (by omega))
 ·exact .inr (.inr (by omega))
theorem gsH (h:g=8*H\/16*H<=g):eF (E i v k r e w g a D ca H d pe pg pt pd g4 gp h7) gsF:=by
 simp only[gsF,eF,eR,eL,E];exact h.imp (fun z=>⟨by omega,by omega⟩) (fun z=>by omega)
theorem tsH (h:0<=d\/k-r+w<=9*H\/11*H<=k-r+w):eF (E i v k r e w g a D ca H d pe pg pt pd g4 gp h7) tsF:=by
 simp only[tsF,eF,eR,eL,E];rcases h with z|z|z
 ·exact .inl (by omega)
 ·exact .inr (.inl (by omega))
 ·exact .inr (.inr (by omega))
theorem goE (i v k r e w g a D ca H d pe pg pt pd g4 gp h7:Int) {xs:List F} (hX:asB (E i v k r e w g a D ca H d pe pg pt pd g4 gp h7) xs) (t:CT) (ok:okC xs t=true:=by decide +kernel):False:=goC hX ok
end
end DT
theorem fAa {j l:ℕ} (lj:l+3<=j) (hl:l=2):bW6.afT 0 j l:=by
 refine⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 have y8:(2:ℤ)^l=4:=by rw[hl];decide
 obtain⟨hp,lo,gg,dd,tt,stp,ng⟩:=Q8 ft lj
 have cs:=ft.cases
 have an:=ft.an
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so₀⟩:=ft.st
 have so:4*v-3*i<=2*k-w:=by clear*-so₀ bn;omega
 simp only[y8,cond_true] at lo gg tt ng cs
 have mov:0<=D\/k-r+w<=-3*4\/3*4<=k-r+w\/k-r+w=4\/k-r+w= -4:=by
  by_cases hd:0<=D
  ·exact Or.inl hd
  exact Or.inr (ng (by omega)).1
 obtain⟨pg,pge⟩:=gg
 obtain⟨pt,VP⟩:=tt
 obtain⟨pe,pee⟩:=Int.dvd_of_emod_eq_zero er
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have y2:0<=w \/ -w<=k:=by clear*-zero;omega
  have y4:v<=0\/2<=r/\w<=0:=by clear*-z3 ii iv;omega
  have z6:v<=0\/0<=w\/1-w<=k:=by clear*-z3 ii iv;omega
  have nd:=node g0
  have y1:i+v<=0\/e=0:=by clear*-nd ii vn iv;omega
  have sh:=sharp g0
  have y5:r<=0\/2<=r\/w<=0\/2<=w\/k<=1:=by clear*-sh;omega
  have gp:¬0<g:=by clear*-g0;omega
  suffices answer:0<=60*k+60*r-29*e-12*w-58*g+72*i-240*v+60*(4*D) by
   simp only[Kc.value,bW6,y8,if_neg gp]
   linarith only[answer]
  exact Int.not_lt.mp fun hn=>DT.goE i v k r e w g a D cash (4) (4*D) pe pg pt 0 0 0 0 (DT.cF1 (DT.mkL (1,[(0,72),(1,-240),(2,60),(3,60),(4,-29),(5,-12),(6,-58),(8,240)]) (by clear*-hn;simp only[DT.eR,DT.eL,DT.E];omega)) (DT.cF1 (DT.mkL (-4,[(8,-4)]) (by clear*-lo;simp only[DT.eR,DT.eL,DT.E];omega)) (DT.cF1 (DT.cY7 mov) (DT.cF1 (DT.ejS zl) (DT.a8W (DT.stH ii vn iv en eu rn ki so an) (DT.b0H g0 wi y2 y4 z6 y1 y5 pee)))))) (.k 4 1 (.k 12 2 (.k 2 2 (.s 0x205604187282012001240225102060040004244040a1c408008000848081140902184a098c006768b2ca1c40109310528e20730c18240374a00b2e710a0024c43881cc3060900d9a852cb9c40110f08028e20730c190403173801221a10051840a61431c8022a700345424804443481581061ca0804e0049008944081801000109101028710200200024086128261220205022163002880004a0c818050248434c2c60500859000868401461029850c72008a9c00d1511) (.s 0x2076061892840120040e61882c50430620002a1262e80004818c2d054a046084000502485900009033028c4141801000128120630b182104014092400164002240c20850661682a3020281042c80081863cc2d054a0002420858e0009028c718520a1400040408a9c00120510328230a414180013081154000231c02651040a6142068001022a800443481ca10c3105841460405424c5d0010398620b1410c188000a8498ba000120630b415281182100014092164000240c50661682a2083000281242c80004a04818c2c608410050249000590008903141985a0a8820c080a0410b20020618f30b415280009082163800240a31c6148285000101022a70004814a08c2905040c60004c2045500008868409461029850c72000a9c0110d11)) (.s 0xa8499471093028c418620b2a005d0200a8499471093028c418620b2a005d020080a049146908b020c3985a0aaa0059020094080a049103185a0a8c006d1a2c71004a08844c2c05043981461c24900059200894000984888610818520a3018c30aa400110d08028c21030a414604186154001221610051441c610824c04308268003400042c23ca28838c210498086104d201043030c51410090030d4172832136071891000160941848002c0c30641061882c50420002a1262e9000481d814624a0400800094110918600a887b030c4049a000ba401120730c28100410e40017300618504424c0c31080002a1262e8003404438200a34844c2d05581461c590004886040145907984a09b018c28a2000d102332)) (.s 0x81004200088858401451019842093008c209a400520401080420c083105040240081981461cc2d054050a2440020c592000902b020c318520a0099440800410aa400120f01310d28130a414180082154000202621a10451840a614c0830c8002a9004484024c00c439810620a0804e01033028c3985a0a80a1448800418b2400120560418630a414013288100082154800241e50261482802621a3001042a8000404c434208a30814c2981061900055200886829191058c5300018c0032))
 have gp:0<g:=by clear*-ge;omega
 have upp:32<=g:=by clear*-gp pge;omega
 have w3:v<=0\/e=1:=by clear*-ii iv ve;omega
 rcases ht with ⟨gr,HZ,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·suffices answer:0<=60*k+60*r-29*e-12*w-58*g+72*i-240*v+60*(4*D) by
   simp only[Kc.value,bW6,y8,if_pos gp]
   linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(60*k+60*r-29*e-12*w-58*g+72*i-240*v+60*(4*D)):=by clear*-hn;omega
  obtain HZ|HZ:=HZ
  ·linarith only[jR,eu,HZ,gr,ii,iv,lo,so,upp]
  ·linarith only[jR,eu,HZ,ii,iv,ki,lo,so,upp]
 ·have w9:v<=0\/2<=r:=by clear*-ii iv vr;omega
  have M2:0<=D:=by clear*-mov kn;omega
  let j8:=8*pg-D
  have j2:4*j8=g-4*D:=by unfold j8;clear*-pge;omega
  let p0:=pe-2*j8
  have J8:2*p0=r-g+4*D-e:=by unfold p0;clear*-pee j2;omega
  suffices answer:0<=60*k+60*r-29*e-12*w-58*g+72*i-240*v+60*(4*D) by
   simp only[Kc.value,bW6,y8,if_pos gp]
   linarith only[answer]
  exact Int.not_lt.mp fun hn=>DT.goE i v k r e w g a D cash (4) (4*D) pe pg pt 0 j8 p0 0 (DT.cF1 (DT.mkL (1,[(0,72),(1,-240),(2,60),(3,60),(4,-29),(5,-12),(6,-58),(8,240)]) (by clear*-hn;simp only[DT.eR,DT.eL,DT.E];omega)) (DT.cF1 (DT.mkE (0,[(3,-1),(4,1),(6,1),(8,-4),(17,2)]) (0,[(3,1),(4,-1),(6,-1),(8,4),(17,-2)]) (by clear*-J8;simp only[DT.eR,DT.eL,DT.E];exact⟨by omega,by omega⟩)) (DT.cF1 (DT.mkE (0,[(6,-1),(8,4),(16,4)]) (0,[(6,1),(8,-4),(16,-4)]) (by clear*-j2;simp only[DT.eR,DT.eL,DT.E];exact⟨by omega,by omega⟩)) (DT.cF1 (DT.knH kn) (DT.cF1 (DT.mkL (0,[(0,-1),(3,-1),(6,1),(8,-4)]) (by clear*-lg;simp only[DT.eR,DT.eL,DT.E];omega)) (DT.cF1 (DT.mkL (32,[(6,-1)]) (by clear*-upp;simp only[DT.eR,DT.eL,DT.E];omega)) (DT.cF1 (DT.veH w3) (DT.cF1 (DT.vrH w9) (DT.stH ii vn iv en eu rn ki so an))))))))) (.s 0x8441418c6c002061032a4011626720004220a0c614c2c81a00103d51a26810508038230a1c64480200a20d05952808f17410106001001403422ca18600c388260050495202c81020c0020008a1103801206c400910004618500108028330b20640c546899c4106102)
 ·have z8:v<=0\/a=1:=by clear*-ii iv va;omega
  let w2:=pt/2
  have z5:0<=D\/pt=2*w2+1:=by
   by_cases hd:0<=D
   ·exact Or.inl hd
   obtain⟨zz75,hz75⟩:=(ng (by omega)).2
   unfold w2;clear*-hz75 VP;omega
  suffices answer:0<=60*k+60*r-29*e-12*w-58*g+72*i-240*v+60*(4*D) by
   simp only[Kc.value,bW6,y8,if_pos gp]
   linarith only[answer]
  exact Int.not_lt.mp fun hn=>DT.goE i v k r e w g a D cash (4) (4*D) pe pg pt 0 0 0 w2 (DT.cF1 (DT.mkL (1,[(0,72),(1,-240),(2,60),(3,60),(4,-29),(5,-12),(6,-58),(8,240)]) (by clear*-hn;simp only[DT.eR,DT.eL,DT.E];omega)) (DT.cF1 (DT.mkL (-4,[(8,-4)]) (by clear*-lo;simp only[DT.eR,DT.eL,DT.E];omega)) (DT.cF1 (DT.dgz z5) (DT.cF1 (DT.mkE (0,[(6,1),(13,-32)]) (0,[(6,-1),(13,32)]) (by clear*-pge;simp only[DT.eR,DT.eL,DT.E];exact⟨by omega,by omega⟩)) (DT.cF1 (DT.mkE (0,[(2,1),(3,-1),(5,1),(14,-4)]) (0,[(2,-1),(3,1),(5,-1),(14,4)]) (by clear*-VP;simp only[DT.eR,DT.eL,DT.E];exact⟨by omega,by omega⟩)) (DT.cF1 (DT.mkL (32,[(6,-1)]) (by clear*-upp;simp only[DT.eR,DT.eL,DT.E];omega)) (DT.a8W (DT.stH ii vn iv en eu rn ki so an) (DT.b3H wm wv wp w3 z8 pee)))))))) (.k 12 13 (.k 8 0 (.k 14 10 (.s 0x1083028c38491c018a945086b81a0d3352e59b508100022e0451832cc0240a716612832e8f0cd2840138a20e6001853132887011150910100b5001c32) (.k 12 12 (.s 0xe3425004c84580c620a28c2d06dc0045c71601c704a80a1093020c4945b4018d0624060721518c08268331e41f90670029b00e205808100010024854208a39a0cc7907e419c0046c51a4091102000200488311b070e8e38849810624408254050a3da00c68314004b08214890ab018c5482b8034118ea0f3a53459f58880e00100248d884c258055808628a3040e411c00652020300040090d990b829c124080440202000400954a) (.k 2 25 (.s 0x42212602420251ae0032cc040c80181c848624e38405c08a64c310700002507560383481000804090008012e0720402201024002004b2508400284194a3810ce90030486a00082000800ac1442a318722208e0053861e83e03212e40b003674c12428316720206e0253661c83c0301003eb004183874204e0b20400201020002004b81c81008804080008012c9471e426c1031420412c02a520d006361aa0006425ca48801c2181c62da08c7907d53640a10854e40200059a04c75818628a384450787d600291b070e870141d3a) (.s 0x38d21160618800109328a30b41b1001c50042412a028c0e312516202e003080181c848624e3840dc00a64c310700082507560074e8741471a002422c0c310128514616836e0022e38b00e3c00c84d820628204a30c35075c0046479601c810a3048c5b4018e147082b808da4021560618a70110529b68031d41e0180961f58046c1c3a60721218938e10370129930c41c0160801d58020c1d3a102)))) (.s 0x1008e28538830620c1094002488ba04)) (.k 2 24 (.s 0x83c408048e0180c610240a2cc2106065401070808401c4b010c1807945183a0b8c28001) (.k 0 1 (.k 14 11 (.s 0x410050248a34840e01c0865cc290686d400098818401461c5907b808cb184a0c8d28001) (.k 1 1 (.s 0x20411451c6985b4010888720d9264712200a88284114710934018d20db030c38e28023621110038c60518600308128d30a41a1b5003a0a) (.k 14 17 (.k 12 17 (.k 14 16 (.k 12 16 (.s 0xe4001c85180462c214a34c39079c004687d6030190b0c69c908038114e98821000d04c10ac021810101b39360218d0992943114002250020801a11652ee04340400c0a20800228002002b8100f04e14b8d0b029081c018a2123a6834aa10228002000878e80887e1472401242cc0231a10e51e620840e0023842b01810864640e00409c0ca80c4d08c07426c9160044800400110400e08c2987031a1200602114001160010014865800640030228a48409c047d00078c840007426ca58e54865c04680c4d08c914038100f04e14b8d0b079081cb18a2003a6834aa11c16408004020100040099057030240a229d1a760421638031a42a75006ad620480004001403000801273243ac02328d0064a52e20802011c34a0044408427ca68879a00c9909d84864ca14011b078c992808878141d3a1e85078e83e641f3a) (.s 0x180c85062ce40401c08a6cc390780602587d6010b88100d1c03018c604c14998821010a800860008002490a)) (.s 0x1c70029093008c484194598620e38008c0eac0)) (.s 0x70301709529019a60220938030d41d7498679420418004001)) (.s 0x2c128516e0421e424700618838184c0a75220410004001)))) (.s 0x4240a1dc0042ce28838c21060309414ca4470100209128c19660020538b3094197478669421c60498091083008c394498520d38008b0dac060321218938e10070229930c41c0050941d58042620000a71cc0231012851e6188383aa007c1471c12a028424c02312516618838e002303ab00400018254a40e3c84dc04668c350747940382c810008070400909829319d60b20c39231040074b06854204b81c810088070400909829319d60b20c39231040074b06854204ba538080404b9490ce3001059c8987a0fba54340a11804858634e48401c08a74c41080024260856038208100584d14a8cf9ca30690718920011ac039510309c01b29670219f6803211348021a01813652c434d00644846c1c31e48a008d8089c0e408004030210c8c81ca886b8115018980604da00122c00960521a19139610e9027012a131442400d09c2560043420601872ac1c31e13652c62680048a00259283a743a0a0f19078e878141f3a0f990a0e85064293a))))
def duj:Kc:=⟨35,35,-14,-7,-34,42,-140,35,0⟩
theorem ibu {j l:ℕ} (lj:l+3<=j) (hl:l=2) :
    duj.afT 0 j l:=by
 refine⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 have E9:(2:ℤ)^l=4:=by rw[hl];decide
 obtain⟨_,lo,gg,_,_,_,ng⟩:=Q8 ft lj
 have cs:=ft.cases
 have an:=ft.an
 obtain⟨ii,_,bn,vn,iv,en,eu,er,rn,ki,so₀⟩:=ft.st
 have so:4*v-3*i<=2*k-w:=by clear*-so₀ bn;omega
 simp only[E9,cond_true] at lo gg ng cs
 obtain⟨pg,hg⟩:=gg
 obtain⟨pe,he⟩:=Int.dvd_of_emod_eq_zero er
 suffices ans:0<=35*k+35*r-14*e-7*w-34*g+42*i-140*v+35*(4*D) by
  simp only[Kc.value,duj,E9,zero_mul,add_zero]
  linarith only[ans]
 rcases cs with ⟨g0,_⟩|⟨ge,_,ve,ht⟩
 ·obtain⟨_,_,_,al9⟩:=fAa lj hl
  have q:=al9 ft node sharp cash pos floor
  simp only[Kc.value,bW6,E9,zero_mul,add_zero] at q
  linarith only[q,g0,en]
 have upp:32<=g:=by clear*-ge hg;omega
 by_contra! hn
 have jR:35*k+35*r-14*e-7*w-34*g+42*i-140*v+35*(4*D)<=-1:=by clear*-hn;omega
 rcases ht with ⟨gr,HZ,_⟩|⟨kn,lg,vr,_⟩|⟨wm,wv,wp,va⟩
 ·rcases HZ with f|f
  ·linarith only[jR,f,gr,lo,so,upp,eu,iv,ii]
  ·linarith only[jR,f,eu,iv,ii,so,upp,lo,ki]
 ·by_cases hv:v=1
  ·have hr:=vr hv
   have hy:=ve hv
   have h3:3<=r:=by clear*-hr hy he;omega
   have y2o:g-4*D+1<=r:=by clear*-lg he hy hg hv iv;omega
   by_cases h5:5<=r
   ·linarith only[jR,upp,eu,hv,h5,y2o,kn,so]
   have h0:g<=4*D:=by clear*-y2o hg h5;omega
   linarith only[jR,h0,upp,eu,kn,so,h3,hv]
  have v0:v<=0:=by clear*-hv ii iv;omega
  by_cases h3:3<=r
  ·linarith only[jR,v0,h3,eu,upp,so,kn,iv,lg]
  have h0:g<=4*D:=by clear*-hg h3 lg iv vn;omega
  linarith only[jR,so,upp,h0,kn,eu,rn,v0]
 ·by_cases EV:64<=g
  ·linarith only[jR,so,eu,wm,wv,EV,lo,iv,an,ii]
  have sm:g<=32:=by clear*-EV hg;omega
  by_cases dn:0<=D
  ·linarith only[jR,iv,dn,wm,upp,eu,wv,ii,an,so]
  obtain⟨t,ht'⟩:=(ng (by clear*-dn;omega)).2
  have gap:k-r+w<=36\/44<=k-r+w:=by clear*-ht';omega
  by_cases hv:v=1
  ·have ha:=va hv
   rcases gap with low|high
   ·have par:r-e<=24\/26<=r-e:=by clear*-he;omega
    rcases par with p|p
    ·linarith only[jR,eu,so,hv,ha,p,wm,iv,upp,low]
    ·linarith only[jR,iv,lo,low,eu,p,wm,so,hv,ha]
   linarith only[jR,wv,wm,lo,eu,hv,high,sm,ha,ii]
  have v0:v<=0:=by clear*-hv iv ii;omega
  rcases gap with low|high
  ·have par:r-e<=22\/24<=r-e:=by clear*-he;omega
   rcases par with p|p
   ·linarith only[jR,an,iv,wm,vn,eu,p,low,upp,so]
   ·linarith only[jR,eu,v0,so,iv,p,low,lo,an,wm]
  linarith only[jR,wv,eu,sm,wp,v0,high,lo]
def caT:Kc:=⟨12,12,-24,-2,-12,14,-40,12,33⟩
theorem ibe {j l:ℕ} (lj:l+3<=j) (hl:l=6):caT.afT 0 j l:=by
 refine⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 have y8:(2:ℤ)^l=64:=by rw[hl];decide
 obtain⟨hp,lo,gg,dd,tt,stp,ng⟩:=Q8 ft lj
 have cs:=ft.cases
 have an:=ft.an
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so₀⟩:=ft.st
 have so:4*v-3*i<=2*k-w:=by clear*-so₀ bn;omega
 simp only[y8,cond_true] at lo gg tt ng cs
 have mov:0<=D\/k-r+w<=-3*64\/3*64<=k-r+w\/k-r+w=64\/k-r+w= -64:=by
  by_cases hd:0<=D
  ·exact Or.inl hd
  exact Or.inr (ng (by omega)).1
 obtain⟨pg,pge⟩:=gg
 obtain⟨pt,VP⟩:=tt
 obtain⟨pe,pee⟩:=Int.dvd_of_emod_eq_zero er
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have y2:0<=w \/ -w<=k:=by clear*-zero;omega
  have y4:v<=0\/2<=r/\w<=0:=by clear*-z3 ii iv;omega
  have z6:v<=0\/0<=w\/1-w<=k:=by clear*-z3 ii iv;omega
  have nd:=node g0
  have y1:i+v<=0\/e=0:=by clear*-nd ii vn iv;omega
  have sh:=sharp g0
  have y5:r<=0\/2<=r\/w<=0\/2<=w\/k<=1:=by clear*-sh;omega
  have gp:¬0<g:=by clear*-g0;omega
  suffices answer:0<=12*k+12*r-24*e-2*w-12*g+14*i-40*v+12*(64*D)+33*0 by
   simp only[Kc.value,caT,y8,if_neg gp]
   linarith only[answer]
  exact Int.not_lt.mp fun hn=>DT.goE i v k r e w g a D cash (64) (64*D) pe pg pt 0 0 0 0 (DT.cF1 (DT.mkL (1,[(0,14),(1,-40),(2,12),(3,12),(4,-24),(5,-2),(6,-12),(8,768)]) (by clear*-hn;simp only[DT.eR,DT.eL,DT.E];omega)) (DT.cF1 (DT.mkL (-64,[(8,-64)]) (by clear*-lo;simp only[DT.eR,DT.eL,DT.E];omega)) (DT.cF1 (DT.cY7 mov) (DT.cF1 (DT.mkE (0,[(2,1),(3,-1),(5,1),(14,-64)]) (0,[(2,-1),(3,1),(5,-1),(14,64)]) (by clear*-VP;simp only[DT.eR,DT.eL,DT.E];exact⟨by omega,by omega⟩)) (DT.cF1 (DT.ejS zl) (DT.a8W (DT.stH ii vn iv en eu rn ki so an) (DT.b0H g0 wi y2 y4 z6 y1 y5 pee))))))) (.k 4 1 (.k 12 32 (.s 0x2066051882820120061682e50630820040c0281243080004c29058a0860c40081404c2445d000094080984898520b0c0102b23032e7100404c244a30c2860c815000d021973882212602421c40cc0a31050402700c2d05ca0c61040081805024861000098520b1410c18801028098488ba000130a41609201128110c180205174000250202612221861430640a8002e8004434a08c2905860403481420c5ce00c718520b1400041028418b9c00118d309415280007204082163800250261282a3000184081042c70004430208a2cc2463481100058e008849008886902b020c3941009c018e30a416280008205083173800231a61282a50000e4081042c7000424404043081180c618a0400e0008860411459848c69022000b1c0110d0d) (.s 0x90481459023010c2984a0a9a0032c810048240a2c811808614c25054d001964080202211e514406c023086108286800caa040120360118401110b28030841408f154800202221611e514610406c043088002a9006400042c23ca28c2105080d80861055201033020c41400110060520618728010200308d30b417184800240cc0a30e50210001a61682e1984001202612251840ac0830c61482c6800cba040101209028b204603185309415340065902009023018c2809086140184a0a8480b2400101210c09028b30920460318540016480322044932)) (.k 12 32 (.k 12 0 (.s 0x1060c5b00020c0) (.k 12 1 (.s 0x20f60318601328830a1010914001748041002100254004400a2dc085ca010904a8009400c5b02851800130d4192807021976062090160811a48002424300c0a1430004600821818246000829090c0b02850c021560818d28201200500e0a3620004a01c1068400090a3038c6140801000121460818b10670429a30f0180834001c5001a50061c20a80202e4261043670034849818624c34411c08a610000582046940088689d0910098868489461079853018c32000ba402080108012800020651ce0232c40ec0a1080014845810624a01c045ca010884a009887b020c49403808ba001103a12210a) (.s 0x20501080424c0e31450402400849814624c35064058a2c400210692000908b020c418620c00a9450800418ca40012116061892810020002422c0831002a51461821e106800329003484825401044181c628a0804e01093028c4986a0c80b1458800420d2400121160418830c41801528a100083194800250261883002a21e300422106328000405443c20ca38844c3181062100065200686907b010c31850099442000408ba001105))) (.s 0x2040108041ec0830c20650261482c0261042e90004c208a3083d810618c29058d001974080202410251641cc0630a61282a6800cb2040120e603185102280309415012081164800202421810251641c612c0630a8002c900541481004200490010819460c0102b02031c0092002288103002000212200250e204004000483980c614048430a00c25054204592000809086040945907184b018c2a000b240150510a)))
 have gp:0<g:=by clear*-ge;omega
 have upp:512<=g:=by clear*-gp pge;omega
 have w3:v<=0\/e=1:=by clear*-ii iv ve;omega
 rcases ht with ⟨gr,HZ,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·suffices answer:0<=12*k+12*r-24*e-2*w-12*g+14*i-40*v+12*(64*D)+33*e by
   simp only[Kc.value,caT,y8,if_pos gp]
   linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(12*k+12*r-24*e-2*w-12*g+14*i-40*v+12*(64*D)+33*e):=by clear*-hn;omega
  obtain HZ|HZ:=HZ
  ·linarith only[jR,en,HZ,gr,ii,iv,lo,so,upp]
  ·linarith only[jR,en,HZ,ii,iv,ki,lo,so,upp]
 ·have w9:v<=0\/2<=r:=by clear*-ii iv vr;omega
  have M2:0<=D:=by clear*-mov kn;omega
  let j8:=8*pg-D
  have j2:64*j8=g-64*D:=by unfold j8;clear*-pge;omega
  let p0:=pe-32*j8
  have J8:2*p0=r-g+64*D-e:=by unfold p0;clear*-pee j2;omega
  suffices answer:0<=12*k+12*r-24*e-2*w-12*g+14*i-40*v+12*(64*D)+33*e by
   simp only[Kc.value,caT,y8,if_pos gp]
   linarith only[answer]
  exact Int.not_lt.mp fun hn=>DT.goE i v k r e w g a D cash (64) (64*D) pe pg pt 0 j8 p0 0 (DT.cF1 (DT.mkL (1,[(0,14),(1,-40),(2,12),(3,12),(4,9),(5,-2),(6,-12),(8,768)]) (by clear*-hn;simp only[DT.eR,DT.eL,DT.E];omega)) (DT.cF1 (DT.mkE (0,[(3,-1),(4,1),(6,1),(8,-64),(17,2)]) (0,[(3,1),(4,-1),(6,-1),(8,64),(17,-2)]) (by clear*-J8;simp only[DT.eR,DT.eL,DT.E];exact⟨by omega,by omega⟩)) (DT.cF1 (DT.mkE (0,[(6,-1),(8,64),(16,64)]) (0,[(6,1),(8,-64),(16,-64)]) (by clear*-j2;simp only[DT.eR,DT.eL,DT.E];exact⟨by omega,by omega⟩)) (DT.cF1 (DT.knH kn) (DT.cF1 (DT.mkL (0,[(0,-1),(3,-1),(6,1),(8,-64)]) (by clear*-lg;simp only[DT.eR,DT.eL,DT.E];omega)) (DT.cF1 (DT.veH w3) (DT.stH ii vn iv en eu rn ki so an))))))) (.s 0x30a00211050640f10082268c0c91c400208928418d40c800208348064ce2103c002078c34408894014204618800d08b2862008824143478654e2041000400120700240c8801120008c30a00210050640e81668c0c9184106102)
 ·have z8:v<=0\/a=1:=by clear*-ii iv va;omega
  let w2:=pt/2
  have z5:0<=D\/pt=2*w2+1:=by
   by_cases hd:0<=D
   ·exact Or.inl hd
   obtain⟨zz75,hz75⟩:=(ng (by omega)).2
   unfold w2;clear*-hz75 VP;omega
  suffices answer:0<=12*k+12*r-24*e-2*w-12*g+14*i-40*v+12*(64*D)+33*e by
   simp only[Kc.value,caT,y8,if_pos gp]
   linarith only[answer]
  exact Int.not_lt.mp fun hn=>DT.goE i v k r e w g a D cash (64) (64*D) pe pg pt 0 0 0 w2 (DT.cF1 (DT.mkL (1,[(0,14),(1,-40),(2,12),(3,12),(4,9),(5,-2),(6,-12),(8,768)]) (by clear*-hn;simp only[DT.eR,DT.eL,DT.E];omega)) (DT.cF1 (DT.mkL (-64,[(8,-64)]) (by clear*-lo;simp only[DT.eR,DT.eL,DT.E];omega)) (DT.cF1 (DT.dgz z5) (DT.cF1 (DT.mkE (0,[(6,1),(13,-512)]) (0,[(6,-1),(13,512)]) (by clear*-pge;simp only[DT.eR,DT.eL,DT.E];exact⟨by omega,by omega⟩)) (DT.cF1 (DT.mkE (0,[(2,1),(3,-1),(5,1),(14,-64)]) (0,[(2,-1),(3,1),(5,-1),(14,64)]) (by clear*-VP;simp only[DT.eR,DT.eL,DT.E];exact⟨by omega,by omega⟩)) (DT.cF1 (DT.mkL (512,[(6,-1)]) (by clear*-upp;simp only[DT.eR,DT.eL,DT.E];omega)) (DT.a8W (DT.stH ii vn iv en eu rn ki so an) (DT.b3H wm wv wp w3 z8 pee)))))))) (.k 12 176 (.s 0x11e01c50a71060c21241a8002910cba0438a09101020e6031852876803160848012241e50e830e02228d0062e19904320423638920d60218431228770011409000f0a5001b3a022) (.s 0x478071429c4183084906a000a4432e810244040a1c42dc04e28c2080106012809948812802651421d204e0071a61642483609704e2844040008012e0920402201010002004b250893011000c400b04a147b829c718620e0a6433aa1180484861c20004ca39c10e34c2d06c53019c5080ac0442631271c202e0a5326188380001283ab0180880062c06425ca49c20e44c3d07c5381a0508c0242a314004100522e0e72061c83c29b0cfa840539021460118b68031c28e70711b00209711580720206e0e53661cd0042a83c03012c09d1f50846c1b7990811c808184b80b148b810cd34018e0724021560118a10670729b41e68031d0180961f58046c72020612e02c522e04334d006381c900855814628419c1ca6d079a00c740602587d6011b06dc6471c424c0431262e518208e003280036742e60506f064718420c0230ed00630514e0622e1260241ab00845814618409c0ca5d069a00c640502486d6011b06d46471820412602451ae0232cd0063014900845a00c64409c04a5824c048e28110189108d8c50244a30e2c625c00841065d2c39a149a080d9d0b90141c3a022))
def caU:Kc:=⟨45,45,-36,-9,-45,119,-125,45,0⟩
theorem ibf {j l:ℕ} (lj:l+3<=j) (hl:l=1):caU.afT 0 j l:=by
 refine⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 have y8:(2:ℤ)^l=2:=by rw[hl];decide
 obtain⟨hp,lo,gg,dd,tt,stp,ng⟩:=Q8 ft lj
 have cs:=ft.cases
 have an:=ft.an
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so₀⟩:=ft.st
 have so:4*v-3*i<=2*k-w:=by clear*-so₀ bn;omega
 simp only[y8,cond_true] at lo gg tt ng cs
 have mov:0<=D\/k-r+w<=-3*2\/3*2<=k-r+w\/k-r+w=2\/k-r+w= -2:=by
  by_cases hd:0<=D
  ·exact Or.inl hd
  exact Or.inr (ng (by omega)).1
 obtain⟨pg,pge⟩:=gg
 obtain⟨pt,VP⟩:=tt
 obtain⟨pe,pee⟩:=Int.dvd_of_emod_eq_zero er
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have y2:0<=w \/ -w<=k:=by clear*-zero;omega
  have y4:v<=0\/2<=r/\w<=0:=by clear*-z3 ii iv;omega
  have z6:v<=0\/0<=w\/1-w<=k:=by clear*-z3 ii iv;omega
  have nd:=node g0
  have y1:i+v<=0\/e=0:=by clear*-nd ii vn iv;omega
  have sh:=sharp g0
  have y5:r<=0\/2<=r\/w<=0\/2<=w\/k<=1:=by clear*-sh;omega
  have gp:¬0<g:=by clear*-g0;omega
  suffices answer:0<=45*k+45*r-36*e-9*w-45*g+119*i-125*v+45*(2*D) by
   simp only[Kc.value,caU,y8,if_neg gp]
   linarith only[answer]
  exact Int.not_lt.mp fun hn=>DT.goE i v k r e w g a D cash (2) (2*D) pe pg pt 0 0 0 0 (DT.cF1 (DT.mkL (1,[(0,119),(1,-125),(2,45),(3,45),(4,-36),(5,-9),(6,-45),(8,90)]) (by clear*-hn;simp only[DT.eR,DT.eL,DT.E];omega)) (DT.cF1 (DT.mkL (-2,[(8,-2)]) (by clear*-lo;simp only[DT.eR,DT.eL,DT.E];omega)) (DT.cF1 (DT.cY7 mov) (DT.cF1 (DT.ejS zl) (DT.a8W (DT.stH ii vn iv en eu rn ki so an) (DT.b0H g0 wi y2 y4 z6 y1 y5 pee)))))) (.k 4 1 (.s 0x4c244a00814c29004308c1530882830650020201a11840a6142954000250440a61402621a8283061002a80024810c24a0460900004824050e006808885941101984200040899c018c203308011286400081133801a1a8263045062000181164086122944004086125023048000241202870034044a0880cc2042d0002044ce00c6101984008943200040899c00d0d11) (.s 0x80c0420008085040144901183a08b008c1892400520e1816030618040c0210084981c628a080480303104986a0b80b1458800428c2000160520830c41601528a1000841740002422c0c312502004000405443c210a3881cc318146210005d200490904a8018883038c5141009c020808560618928001630d4040c23c610200b0290418620b00a9450800420ba000121109400210f606189281003800202a21e10851c40e618c0a3108002e900242415808814c24048a1d00020450e008869060c5b00020c0032132))
 have gp:0<g:=by clear*-ge;omega
 have upp:16<=g:=by clear*-gp pge;omega
 have w3:v<=0\/e=1:=by clear*-ii iv ve;omega
 rcases ht with ⟨gr,HZ,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·suffices answer:0<=45*k+45*r-36*e-9*w-45*g+119*i-125*v+45*(2*D) by
   simp only[Kc.value,caU,y8,if_pos gp]
   linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(45*k+45*r-36*e-9*w-45*g+119*i-125*v+45*(2*D)):=by clear*-hn;omega
  obtain HZ|HZ:=HZ
  ·linarith only[jR,eu,HZ,gr,ii,iv,lo,so,upp]
  ·linarith only[jR,eu,HZ,ii,iv,ki,lo,so,upp]
 ·have w9:v<=0\/2<=r:=by clear*-ii iv vr;omega
  have M2:0<=D:=by clear*-mov kn;omega
  let j8:=8*pg-D
  have j2:2*j8=g-2*D:=by unfold j8;clear*-pge;omega
  let p0:=pe-1*j8
  have J8:2*p0=r-g+2*D-e:=by unfold p0;clear*-pee j2;omega
  suffices answer:0<=45*k+45*r-36*e-9*w-45*g+119*i-125*v+45*(2*D) by
   simp only[Kc.value,caU,y8,if_pos gp]
   linarith only[answer]
  exact Int.not_lt.mp fun hn=>DT.goE i v k r e w g a D cash (2) (2*D) pe pg pt 0 j8 p0 0 (DT.cF1 (DT.mkL (1,[(0,119),(1,-125),(2,45),(3,45),(4,-36),(5,-9),(6,-45),(8,90)]) (by clear*-hn;simp only[DT.eR,DT.eL,DT.E];omega)) (DT.cF1 (DT.mkE (0,[(3,-1),(4,1),(6,1),(8,-2),(17,2)]) (0,[(3,1),(4,-1),(6,-1),(8,2),(17,-2)]) (by clear*-J8;simp only[DT.eR,DT.eL,DT.E];exact⟨by omega,by omega⟩)) (DT.cF1 (DT.mkE (0,[(6,-1),(8,2),(16,2)]) (0,[(6,1),(8,-2),(16,-2)]) (by clear*-j2;simp only[DT.eR,DT.eL,DT.E];exact⟨by omega,by omega⟩)) (DT.cF1 (DT.knH kn) (DT.cF1 (DT.mkL (0,[(0,-1),(3,-1),(6,1),(8,-2)]) (by clear*-lg;simp only[DT.eR,DT.eL,DT.E];omega)) (DT.cF1 (DT.veH w3) (DT.cF1 (DT.vrH w9) (DT.stH ii vn iv en eu rn ki so an)))))))) (.s 0xc30058449421044402091e344ce208100784694410044320b0b9c0084000800b00682810a01a20451032240110c2c900210002002985104c00a088c044109940083000800228428c30a10001450640f10282278c1238820c20040f10482201811250826700400228024a1063503200440e00051034002070c2c4088140142046)
 ·have z8:v<=0\/a=1:=by clear*-ii iv va;omega
  let w2:=pt/2
  have z5:0<=D\/pt=2*w2+1:=by
   by_cases hd:0<=D
   ·exact Or.inl hd
   obtain⟨zz75,hz75⟩:=(ng (by omega)).2
   unfold w2;clear*-hz75 VP;omega
  suffices answer:0<=45*k+45*r-36*e-9*w-45*g+119*i-125*v+45*(2*D) by
   simp only[Kc.value,caU,y8,if_pos gp]
   linarith only[answer]
  exact Int.not_lt.mp fun hn=>DT.goE i v k r e w g a D cash (2) (2*D) pe pg pt 0 0 0 w2 (DT.cF1 (DT.mkL (1,[(0,119),(1,-125),(2,45),(3,45),(4,-36),(5,-9),(6,-45),(8,90)]) (by clear*-hn;simp only[DT.eR,DT.eL,DT.E];omega)) (DT.cF1 (DT.mkL (-2,[(8,-2)]) (by clear*-lo;simp only[DT.eR,DT.eL,DT.E];omega)) (DT.cF1 (DT.dgz z5) (DT.cF1 (DT.mkE (0,[(6,1),(13,-16)]) (0,[(6,-1),(13,16)]) (by clear*-pge;simp only[DT.eR,DT.eL,DT.E];exact⟨by omega,by omega⟩)) (DT.cF1 (DT.mkE (0,[(2,1),(3,-1),(5,1),(14,-2)]) (0,[(2,-1),(3,1),(5,-1),(14,2)]) (by clear*-VP;simp only[DT.eR,DT.eL,DT.E];exact⟨by omega,by omega⟩)) (DT.cF1 (DT.mkL (16,[(6,-1)]) (by clear*-upp;simp only[DT.eR,DT.eL,DT.E];omega)) (DT.a8W (DT.stH ii vn iv en eu rn ki so an) (DT.b3H wm wv wp w3 z8 pee)))))))) (.k 12 7 (.k 14 10 (.s 0x3811073000c20008481459c518420c2a54132a10e28839800614c4ca21c084542440402d403191c01083028c398a94538208b80184106a800810008002c0c42231071ae0a20053061683602a10609c58012a42420271cc0631002c51e61880009d50000c20412c520e00332406c081280182485062ce41c04400a6cc3907806021813eb00e4085182462cc64a3840001c25c45200682832740441b0a70420060118608201428d38c30a41a54b826d420891c5907b000c318a144b8188b00104906280632106102) (.k 2 11 (.s 0x1073813000c208094a1c5184048805a0c1265601c5907b008c308104900894634018b84a8010000209529020141d60318968431c1e50012c02a200520e0e332402c0612800341471c12a028400c0831251662e18800448e3484580c620c58a2c41000025039200811c60498091083000c394498a85200532236632) (.s 0x38c0930122106051872896803180a48042220600412451a834c0230cd0063236a008d8248e2c83d800618004a20c25064408134a018c824840804ca30620e2cc2483d000534900e4001885182462c25ca35a00c7039201c8080b8114d34018e80c04690a20f0631c69f50846c010206132527204e003381e701018002004b82481008804060008012c941d0a38f21360818a68031b28d70111a0050961058010403451f20ce0023842c840d0663e793050a844060008012720e0420653661cd0242883c03010079d1f50820c46c1c3a21500610309729190470019a6020a4808080010024e3c01484d804628258a31a00c6c35201c8882482b8014d987b41301906003827811aa1101400200491b31907029c1a4080440201000400954a022102))) (.s 0x478081429c4183084906200124412e810244000a1ce28c21a0442c83906092c099488126028512718614d0021a42083449804da4421238068231b60318828c01609410f41c04eac021138d68131a60218728b08001510e41b04e2c00133638b00120f600186092288682317094801b3210220d38968031660218328701108f10a41704c2c0236022))
def caW:Kc:=⟨19,24,-43,-2,-24,50,-51,24,41⟩
theorem ibh {j l:ℕ} (lj:l+3<=j) (hl:l=4):caW.afT 1 j l:=by
 refine⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 have y8:(2:ℤ)^l=16:=by rw[hl];decide
 obtain⟨hp,lo,gg,dd,tt,stp,ng⟩:=Q8 ft lj
 have cs:=ft.cases
 have an:=ft.an
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so₀⟩:=ft.st
 have so:4*v-3*i<=2*k-w:=by clear*-so₀ bn;omega
 simp only[y8,cond_true] at lo gg tt ng cs
 have mov:0<=D\/k-r+w<=-3*16\/3*16<=k-r+w\/k-r+w=16\/k-r+w= -16:=by
  by_cases hd:0<=D
  ·exact Or.inl hd
  exact Or.inr (ng (by omega)).1
 obtain⟨pg,pge⟩:=gg
 obtain⟨pt,VP⟩:=tt
 obtain⟨pe,pee⟩:=Int.dvd_of_emod_eq_zero er
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have y2:0<=w \/ -w<=k:=by clear*-zero;omega
  have y4:v<=0\/2<=r/\w<=0:=by clear*-z3 ii iv;omega
  have z6:v<=0\/0<=w\/1-w<=k:=by clear*-z3 ii iv;omega
  have nd:=node g0
  have y1:i+v<=0\/e=0:=by clear*-nd ii vn iv;omega
  have sh:=sharp g0
  have y5:r<=0\/2<=r\/w<=0\/2<=w\/k<=1:=by clear*-sh;omega
  have gp:¬0<g:=by clear*-g0;omega
  suffices answer:0<=19*k+24*r-43*e-2*w-24*g+50*i-51*v+24*(16*D)+41*0+1*cash by
   simp only[Kc.value,caW,y8,if_neg gp]
   linarith only[answer]
  exact Int.not_lt.mp fun hn=>DT.goE i v k r e w g a D cash (16) (16*D) pe pg pt 0 0 0 0 (DT.cF1 (DT.mkL (1,[(0,50),(1,-51),(2,19),(3,24),(4,-43),(5,-2),(6,-24),(8,384),(9,1)]) (by clear*-hn;simp only[DT.eR,DT.eL,DT.E];omega)) (DT.cF1 (DT.c5X floor) (DT.cF1 (DT.mkL (-16,[(8,-16)]) (by clear*-lo;simp only[DT.eR,DT.eL,DT.E];omega)) (DT.cF1 (DT.cY7 mov) (DT.cF1 (DT.bWl pos) (DT.cF1 (DT.mkE (0,[(2,1),(3,-1),(5,1),(14,-16)]) (0,[(2,-1),(3,1),(5,-1),(14,16)]) (by clear*-VP;simp only[DT.eR,DT.eL,DT.E];exact⟨by omega,by omega⟩)) (DT.cF1 (DT.ejS zl) (DT.a8W (DT.stH ii vn iv en eu rn ki so an) (DT.b0H g0 wi y2 y4 z6 y1 y5 pee))))))))) (.k 12 0 (.s 0x1050c4b00010c0) (.k 14 0 (.s 0x24b941100b020c3b8288b00a046985a0c0a696024b04900014088618520bb820ca907826540029018084049828318030c4196052080150821b480930506300618832c0a41002a104369000525ca08600c2d06181081c0502046920009083020c380a08714024c985a0c0408d2800118f01410e70529649930b2100814001a5002a0a22c02412050092a61282ce0632840258b1848892a500402c0430ae0622802411661282c2985800292a02421810051640261282cc0430a30a0024448835804614a01c084ca0049008886900b018c39413820aa0020e09100010c602186281703144000a221832) (.k 4 1 (.s 0x24b1409850c138208a2001018098488ca8030a2811824002030130914991cc06590208940b820a08008201118e28810049830a4172031948002102020404c0830a50e20092e61282c30a0004a01c0c4c4000a4a809086040945901184b020c2a000c280150d) (.s 0x1018084018e09200110028c70214300500026310e0422893061482e41e10232a000480ca01814619c0845004d260c2905c2046560008c000994438108a24c18520b9078408ca800118020360506180020a40802100a05c1858401403820b880012807031610002500e0a2a2000525c24c004a08434c2dc0c658841000134a0054148100420140b830b0802807041710002500e062c20004a01c14544000a4b9413828ca985b0310380a040a000d280150511613a))))
 have gp:0<g:=by clear*-ge;omega
 have upp:128<=g:=by clear*-gp pge;omega
 have w3:v<=0\/e=1:=by clear*-ii iv ve;omega
 rcases ht with ⟨gr,HZ,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·suffices answer:0<=19*k+24*r-43*e-2*w-24*g+50*i-51*v+24*(16*D)+41*e+1*cash by
   simp only[Kc.value,caW,y8,if_pos gp]
   linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(19*k+24*r-43*e-2*w-24*g+50*i-51*v+24*(16*D)+41*e+1*cash):=by clear*-hn;omega
  obtain HZ|HZ:=HZ
  ·linarith only[jR,eu,HZ,gr,ii,iv,lo,pos,so,upp]
  ·linarith only[jR,eu,HZ,ii,iv,ki,lo,pos,so,upp]
 ·have w9:v<=0\/2<=r:=by clear*-ii iv vr;omega
  have M2:0<=D:=by clear*-mov kn;omega
  let j8:=8*pg-D
  have j2:16*j8=g-16*D:=by unfold j8;clear*-pge;omega
  let p0:=pe-8*j8
  have J8:2*p0=r-g+16*D-e:=by unfold p0;clear*-pee j2;omega
  suffices answer:0<=19*k+24*r-43*e-2*w-24*g+50*i-51*v+24*(16*D)+41*e+1*cash by
   simp only[Kc.value,caW,y8,if_pos gp]
   linarith only[answer]
  exact Int.not_lt.mp fun hn=>DT.goE i v k r e w g a D cash (16) (16*D) pe pg pt 0 j8 p0 0 (DT.cF1 (DT.mkL (1,[(0,50),(1,-51),(2,19),(3,24),(4,-2),(5,-2),(6,-24),(8,384),(9,1)]) (by clear*-hn;simp only[DT.eR,DT.eL,DT.E];omega)) (DT.cF1 (DT.mkE (0,[(3,-1),(4,1),(6,1),(8,-16),(17,2)]) (0,[(3,1),(4,-1),(6,-1),(8,16),(17,-2)]) (by clear*-J8;simp only[DT.eR,DT.eL,DT.E];exact⟨by omega,by omega⟩)) (DT.cF1 (DT.knH kn) (DT.cF1 (DT.mkL (0,[(0,-1),(3,-1),(6,1),(8,-16)]) (by clear*-lg;simp only[DT.eR,DT.eL,DT.E];omega)) (DT.cF1 (DT.mkE (0,[(3,1),(4,-1),(12,-2)]) (0,[(3,-1),(4,1),(12,2)]) (by clear*-pee;simp only[DT.eR,DT.eL,DT.E];exact⟨by omega,by omega⟩)) (DT.cF1 (DT.bWl pos) (DT.cF1 (DT.veH w3) (DT.cF1 (DT.vrH w9) (DT.stH ii vn iv en eu rn ki so an))))))))) (.s 0x180c80063c03422ca1923a2090547242c911808824638200030a152362050507222a9101580481c63620104803c224a112307202891011881c60180438600058401420c8301106a4620786205102008991028c2300060c0032)
 ·have z8:v<=0\/a=1:=by clear*-ii iv va;omega
  let w2:=pt/2
  have z5:0<=D\/pt=2*w2+1:=by
   by_cases hd:0<=D
   ·exact Or.inl hd
   obtain⟨zz75,hz75⟩:=(ng (by omega)).2
   unfold w2;clear*-hz75 VP;omega
  suffices answer:0<=19*k+24*r-43*e-2*w-24*g+50*i-51*v+24*(16*D)+41*e+1*cash by
   simp only[Kc.value,caW,y8,if_pos gp]
   linarith only[answer]
  exact Int.not_lt.mp fun hn=>DT.goE i v k r e w g a D cash (16) (16*D) pe pg pt 0 0 0 w2 (DT.cF1 (DT.mkL (1,[(0,50),(1,-51),(2,19),(3,24),(4,-2),(5,-2),(6,-24),(8,384),(9,1)]) (by clear*-hn;simp only[DT.eR,DT.eL,DT.E];omega)) (DT.cF1 (DT.c5X floor) (DT.cF1 (DT.mkL (-16,[(8,-16)]) (by clear*-lo;simp only[DT.eR,DT.eL,DT.E];omega)) (DT.cF1 (DT.dgz z5) (DT.cF1 (DT.mkE (0,[(6,1),(13,-128)]) (0,[(6,-1),(13,128)]) (by clear*-pge;simp only[DT.eR,DT.eL,DT.E];exact⟨by omega,by omega⟩)) (DT.cF1 (DT.bWl pos) (DT.cF1 (DT.mkE (0,[(2,1),(3,-1),(5,1),(14,-16)]) (0,[(2,-1),(3,1),(5,-1),(14,16)]) (by clear*-VP;simp only[DT.eR,DT.eL,DT.E];exact⟨by omega,by omega⟩)) (DT.cF1 (DT.mkL (128,[(6,-1)]) (by clear*-upp;simp only[DT.eR,DT.eL,DT.E];omega)) (DT.a8W (DT.stH ii vn iv en eu rn ki so an) (DT.b3H wm wv wp w3 z8 pee)))))))))) (.s 0x480089431c4983b4024a90688520c0a58134a1126884d808620059a14c70a2822e419c00461074329f68093250402a12621c424c0230ed0863680009e58012426c0a31293600412c51920ee0023283cd0c63a40d01268a0c00425043c84d810621a14c7100013eb0024e04a19a20c7c6418148300103500302105801942b4398f24e48438088d20f8400af180a160802c04412002506d0a63893412821e8001a45027d4204881170c8a1080181462641dc0846405d27d079a18c7425481a000b141909b020c448338088c24f20eb4298e0400fb400538c68331a21160218628a09301210d49c40004eb00090d7059260e30c5484180861ca2a411c0045906c24c02475a024b9c598a107b008c31448490040862000271600496cc88d9258838c4ce28a22409c0445404822d06473622b10240044a18e24c1d25483442900052409a48812a9492641662070e50ae0022401e11082c3980e5081a3a)
private theorem p6 (a b:ℤ):a<=b-1\/b<=a:=by omega
def caY:Kc:=⟨40,50,-25,-5,-50,90,-116,50,0⟩
theorem ibj {j l:ℕ} (lj:l+3<=j) (hl:l=1):caY.bP9 4 j l:=by
 refine⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor fee9
 have y8:(2:ℤ)^l=2:=by rw[hl];decide
 obtain⟨hp,lo,gg,dd,tt,stp,ng⟩:=Q8 ft lj
 have cs:=ft.cases
 have an:=ft.an
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so₀⟩:=ft.st
 have so:4*v-3*i<=2*k-w:=by clear*-so₀ bn;omega
 simp only[y8,cond_true] at lo gg tt ng cs
 have mov:0<=D\/k-r+w<=-3*2\/3*2<=k-r+w\/k-r+w=2\/k-r+w= -2:=by
  by_cases hd:0<=D
  ·exact Or.inl hd
  exact Or.inr (ng (by omega)).1
 obtain⟨pg,pge⟩:=gg
 obtain⟨pt,VP⟩:=tt
 obtain⟨pe,pee⟩:=Int.dvd_of_emod_eq_zero er
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have y2:0<=w \/ -w<=k:=by clear*-zero;omega
  have y4:v<=0\/2<=r/\w<=0:=by clear*-z3 ii iv;omega
  have z6:v<=0\/0<=w\/1-w<=k:=by clear*-z3 ii iv;omega
  have y3:k<=1\/1<=r\/w<=-1\/1<=w\/1<=i\/1<=v\/5<=cash/\20*k-43<=cash:=by
   clear*-ii vn rn g0 fee9
   by_cases ck:2<=k/\r=0/\w=0/\i=0/\v=0
   ·obtain⟨hc,hr,hw,hi,hv⟩:=ck
    have:=fee9 hc hr hw g0 hi hv
    omega
   omega
  have nd:=node g0
  have y1:i+v<=0\/e=0:=by clear*-nd ii vn iv;omega
  have sh:=sharp g0
  have y5:r<=0\/2<=r\/w<=0\/2<=w\/k<=1:=by clear*-sh;omega
  have gp:¬0<g:=by clear*-g0;omega
  suffices answer:0<=40*k+50*r-25*e-5*w-50*g+90*i-116*v+50*(2*D)+4*cash by
   simp only[Kc.value,caY,y8,if_neg gp]
   linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(40*k+50*r-25*e-5*w-50*g+90*i-116*v+50*(2*D)+4*cash):=by clear*-hn;omega
  obtain zz0|zz0:=p6 pe (0:ℤ)
  ·linarith only[eu,pee,rn,zz0]
  ·obtain zz1|zz1:=p6 pe (1:ℤ)
   ·obtain y4|y4:=y4
    ·obtain y2|y2:=y2
     ·obtain y1|y1:=y1
      ·obtain mov|mov|mov|mov|mov:=mov
       ·linarith only[jR,g0,ii,mov,y1,pee,pos,so,wi,y2,zz0]
       ·linarith only[jR,eu,g0,ki,lo,mov,y1,pee,pos,y2,zz1]
       ·linarith only[jR,en,g0,ii,lo,mov,y1,pee,pos,wi,zz0]
       ·obtain y3|y3|y3|y3|y3|y3|y3:=y3
        ·linarith only[mov,y1,y3,vn,wi]
        ·linarith only[jR,g0,ii,lo,mov,pee,pos,y3,y4,wi,zz0]
        ·linarith only[y3,y2]
        ·linarith only[jR,eu,g0,lo,mov,pos,y3,y4,wi]
        ·linarith only[y1,y3,vn]
        ·linarith only[y3,y4]
        ·linarith only[jR,en,g0,ii,lo,mov,pee,y3,y4,wi,zz0]
       ·linarith only[jR,eu,g0,ki,lo,mov,y1,pee,pos,y2,zz1]
      ·obtain mov|mov|mov|mov|mov:=mov
       ·linarith only[jR,g0,ii,ki,mov,y1,pos,rn,y4,wi]
       ·linarith only[jR,g0,ki,lo,mov,y1,pos,y4,y2]
       ·linarith only[jR,g0,ii,lo,mov,y1,pos,rn,y4,wi]
       ·obtain y3|y3|y3|y3|y3|y3|y3:=y3
        ·linarith only[jR,g0,lo,mov,y1,pos,y3,rn,y4,wi]
        ·linarith only[jR,g0,ii,lo,mov,y1,pos,y3,y4,wi]
        ·linarith only[y3,y2]
        ·linarith only[jR,g0,lo,mov,y1,pos,y3,y4,wi]
        ·linarith only[jR,g0,lo,mov,y1,pos,y3,rn,y4,wi]
        ·linarith only[y3,y4]
        ·linarith only[jR,g0,ii,lo,mov,y1,y3,rn,y4,wi]
       ·linarith only[jR,g0,ki,lo,mov,y1,pos,y4,y2]
     ·obtain mov|mov|mov|mov|mov:=mov
      ·linarith only[jR,en,g0,ii,ki,mov,pee,pos,so,y4,zz0]
      ·linarith only[eu,mov,pee,y2,zz1]
      ·linarith only[jR,en,g0,ii,lo,mov,pee,pos,y4,wi,zz0]
      ·obtain y3|y3|y3|y3|y3|y3|y3:=y3
       ·linarith only[jR,en,g0,lo,mov,pee,pos,y3,y4,wi,zz0]
       ·linarith only[jR,g0,ii,lo,mov,pee,pos,y3,y4,wi,zz0]
       ·linarith only[jR,eu,g0,ii,lo,mov,pos,y3,rn,y4]
       ·linarith only[jR,g0,ii,lo,mov,pee,pos,y3,y4,wi,zz0]
       ·linarith only[jR,eu,g0,lo,mov,pos,y3,rn,y4,wi]
       ·linarith only[y3,y4]
       ·linarith only[jR,g0,ii,lo,mov,pee,y3,rn,y4,wi,zz0]
      ·linarith only[eu,mov,pee,y2,zz1]
    ·linarith only[eu,pee,y4,zz1]
   ·obtain y4|y4:=y4
    ·linarith only[jR,en,g0,ii,ki,lo,pee,pos,so,y4,zz1]
    ·obtain y1|y1:=y1
     ·linarith only[jR,g0,ii,ki,lo,y1,pee,pos,y4,zz1]
     ·obtain z6|z6|z6:=z6
      ·linarith only[jR,g0,ii,ki,lo,y1,pos,z6,y4]
      ·obtain mov|mov|mov|mov|mov:=mov
       ·linarith only[jR,g0,ii,iv,mov,y1,pos,so,z6,y4]
       ·linarith only[jR,g0,iv,lo,mov,y1,pos,so,vn,z6]
       ·linarith only[jR,g0,ii,iv,lo,mov,y1,pos,y4]
       ·linarith only[jR,g0,ii,iv,lo,mov,y1,pos,y4]
       ·linarith only[jR,g0,ii,lo,mov,y1,pos,so,z6,y4]
      ·obtain mov|mov|mov|mov|mov:=mov
       ·linarith only[jR,g0,ii,iv,mov,y1,pos,z6,y4]
       ·linarith only[jR,g0,ii,iv,lo,mov,y1,pos,so,z6]
       ·linarith only[jR,g0,ii,iv,lo,mov,y1,pos,y4]
       ·linarith only[jR,g0,ii,iv,lo,mov,y1,pos,y4]
       ·linarith only[jR,g0,ii,iv,lo,mov,y1,pos,so,z6]
 have gp:0<g:=by clear*-ge;omega
 have upp:16<=g:=by clear*-gp pge;omega
 have w3:v<=0\/e=1:=by clear*-ii iv ve;omega
 rcases ht with ⟨gr,HZ,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·suffices answer:0<=40*k+50*r-25*e-5*w-50*g+90*i-116*v+50*(2*D)+4*cash by
   simp only[Kc.value,caY,y8,if_pos gp]
   linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(40*k+50*r-25*e-5*w-50*g+90*i-116*v+50*(2*D)+4*cash):=by clear*-hn;omega
  obtain HZ|HZ:=HZ
  ·linarith only[jR,eu,HZ,gr,ii,iv,lo,pos,so,upp]
  ·linarith only[jR,eu,HZ,ii,iv,ki,lo,pos,so,upp]
 ·have w9:v<=0\/2<=r:=by clear*-ii iv vr;omega
  have M2:0<=D:=by clear*-mov kn;omega
  let j8:=8*pg-D
  have j2:2*j8=g-2*D:=by unfold j8;clear*-pge;omega
  let p0:=pe-1*j8
  have J8:2*p0=r-g+2*D-e:=by unfold p0;clear*-pee j2;omega
  suffices answer:0<=40*k+50*r-25*e-5*w-50*g+90*i-116*v+50*(2*D)+4*cash by
   simp only[Kc.value,caY,y8,if_pos gp]
   linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(40*k+50*r-25*e-5*w-50*g+90*i-116*v+50*(2*D)+4*cash):=by clear*-hn;omega
  obtain zz0|zz0:=p6 pe (0:ℤ)
  ·linarith only[eu,pee,rn,zz0]
  ·obtain zz1|zz1:=p6 p0 (0:ℤ)
   ·obtain zz2|zz2:=p6 w (2:ℤ)
    ·linarith only[jR,J8,eu,iv,kn,lg,pee,pos,zz0,zz1,zz2]
    ·obtain zz3|zz3:=p6 pe (1:ℤ)
     ·linarith only[eu,iv,kn,pee,so,vn,zz2,zz3]
     ·linarith only[jR,J8,eu,iv,kn,lg,pee,pos,so,zz1,zz3]
   ·obtain zz2|zz2:=p6 w (1:ℤ)
    ·obtain zz3|zz3:=p6 pe (1:ℤ)
     ·obtain w9|w9:=w9
      ·linarith only[jR,en,J8,ii,ki,kn,pee,pos,w9,zz1,zz3]
      ·linarith only[eu,pee,w9,zz3]
     ·obtain w3|w3:=w3
      ·linarith only[jR,en,J8,ii,kn,pee,pos,w3,zz1,zz2,zz3]
      ·linarith only[jR,J8,ii,iv,kn,pee,pos,w3,zz1,zz2,zz3]
    ·obtain w3|w3:=w3
     ·linarith only[jR,en,J8,ii,ki,pos,so,w3,zz1]
     ·linarith only[jR,J8,ii,iv,pos,so,w3,zz1,zz2]
 ·have z8:v<=0\/a=1:=by clear*-ii iv va;omega
  let w2:=pt/2
  have z5:0<=D\/pt=2*w2+1:=by
   by_cases hd:0<=D
   ·exact Or.inl hd
   obtain⟨zz75,hz75⟩:=(ng (by omega)).2
   unfold w2;clear*-hz75 VP;omega
  suffices answer:0<=40*k+50*r-25*e-5*w-50*g+90*i-116*v+50*(2*D)+4*cash by
   simp only[Kc.value,caY,y8,if_pos gp]
   linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(40*k+50*r-25*e-5*w-50*g+90*i-116*v+50*(2*D)+4*cash):=by clear*-hn;omega
  obtain zz0|zz0:=p6 pt (10:ℤ)
  ·obtain zz1|zz1:=p6 pe (6:ℤ)
   ·linarith only[an,eu,iv,pee,VP,so,upp,vn,wm,zz0,zz1]
   ·obtain zz2|zz2:=p6 pg (2:ℤ)
    ·obtain z8|z8:=z8
     ·linarith only[an,jR,en,ii,lo,pee,pge,pos,so,z8,wm,zz1,zz2]
     ·linarith only[jR,eu,ii,iv,lo,pos,VP,so,upp,z8,wm,zz0]
    ·linarith only[an,jR,eu,ii,iv,lo,pge,pos,VP,so,wm,zz0,zz2]
  ·obtain zz1|zz1:=p6 pg (2:ℤ)
   ·obtain zz2|zz2:=p6 pt (11:ℤ)
    ·obtain zz3|zz3:=p6 pe (6:ℤ)
     ·obtain zz4|zz4:=p6 w2 (5:ℤ)
      ·obtain z5|z5:=z5
       ·linarith only[an,jR,eu,ii,iv,z5,pos,VP,so,upp,wm,zz2]
       ·linarith only[z5,zz0,zz4]
      ·obtain z5|z5:=z5
       ·linarith only[an,jR,eu,ii,iv,z5,pos,VP,so,upp,wm,zz2]
       ·linarith only[z5,zz2,zz4]
     ·obtain z8|z8:=z8
      ·linarith only[an,jR,en,ii,lo,pee,pge,pos,so,z8,wm,zz1,zz3]
      ·obtain w3|w3:=w3
       ·linarith only[an,jR,en,ii,lo,pee,pge,pos,so,w3,wm,zz1,zz3]
       ·linarith only[jR,ii,iv,lo,pee,pge,pos,VP,z8,w3,wm,zz0,zz1,zz3]
    ·obtain zz3|zz3:=p6 pe (6:ℤ)
     ·obtain zz4|zz4:=p6 i (1:ℤ)
      ·obtain zz5|zz5:=p6 w (22:ℤ)
       ·obtain z8|z8:=z8
        ·linarith only[an,jR,eu,ii,lo,pos,VP,upp,z8,wm,zz2,zz5]
        ·linarith only[eu,pee,upp,z8,wm,zz3,zz5]
       ·linarith only[eu,pee,pge,wp,zz1,zz3,zz4,zz5]
      ·linarith only[jR,eu,lo,pge,pos,VP,vn,wv,zz1,zz2,zz4]
     ·linarith only[jR,en,ii,lo,pee,pge,pos,VP,so,wv,zz1,zz2,zz3]
   ·obtain zz2|zz2:=p6 pt (22:ℤ)
    ·obtain zz3|zz3:=p6 pe (11:ℤ)
     ·linarith only[an,jR,eu,lo,pee,pge,pos,VP,so,vn,wm,zz1,zz2,zz3]
     ·obtain z8|z8:=z8
      ·linarith only[an,jR,eu,ii,lo,pee,pos,VP,so,z8,wm,zz2,zz3]
      ·linarith only[jR,eu,ii,lo,pge,pos,VP,so,z8,wm,wv,zz1,zz2]
    ·obtain zz3|zz3:=p6 pg (3:ℤ)
     ·linarith only[an,jR,eu,ii,lo,pge,pos,VP,wm,wp,wv,zz2,zz3]
     ·linarith only[an,jR,eu,ii,lo,pge,pos,so,wm,wp,wv,zz3]
def caX:Kc:=⟨35,45,-78,-3,-45,96,-94,45,0⟩
theorem ibi {j l:ℕ} (lj:l+3<=j) (hl:4<=l):caX.afT 2 j l:=by
 refine⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 have U3:(16:ℤ)∣(2:ℤ)^l:=pow_dvd_pow (2:ℤ) hl
 have lh:(16:ℤ)<=(2:ℤ)^l:=Int.le_of_dvd (by positivity) U3
 obtain⟨hp,lo,gg,dd,tt,stp,ng⟩:=Q8 ft lj
 have cs:=ft.cases
 have an:=ft.an
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so₀⟩:=ft.st
 have so:4*v-3*i<=2*k-w:=by clear*-so₀ bn;omega
 have mov:0<=(2:ℤ)^l*D\/k-r+w<=-3*(2:ℤ)^l\/3*(2:ℤ)^l<=k-r+w\/k-r+w=(2:ℤ)^l\/k-r+w= -(2:ℤ)^l:=by
  by_cases hd:0<=(2:ℤ)^l*D
  ·exact Or.inl hd
  exact Or.inr (ng (lt_of_not_ge hd)).1
 have hi9:k-r+w=0\/k-r+w<=-(2:ℤ)^l\/(2:ℤ)^l<=k-r+w:=by clear*-stp;omega
 simp only[cond_true] at cs
 obtain⟨pg,pge⟩:=(show (128:ℤ)∣g from (show (8:ℤ)*16∣8*(2:ℤ)^l from mul_dvd_mul_left _ U3).trans gg)
 obtain⟨pt,VP⟩:=U3.trans tt
 obtain⟨pd,pde⟩:=U3.trans dd
 obtain⟨pe,pee⟩:=Int.dvd_of_emod_eq_zero er
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have y2:0<=w \/ -w<=k:=by clear*-zero;omega
  have y4:v<=0\/2<=r/\w<=0:=by clear*-z3 ii iv;omega
  have z6:v<=0\/0<=w\/1-w<=k:=by clear*-z3 ii iv;omega
  have nd:=node g0
  have y1:i+v<=0\/e=0:=by clear*-nd ii vn iv;omega
  have sh:=sharp g0
  have y5:r<=0\/2<=r\/w<=0\/2<=w\/k<=1:=by clear*-sh;omega
  have gp:¬0<g:=by clear*-g0;omega
  let p0:=pe+8*pd
  have J8:2*p0=r+(2:ℤ)^l*D-e:=by unfold p0;clear*-pee pde;omega
  let w2:=pe+8*pt
  have w7:2*w2=k+w-e:=by unfold w2;clear*-pee VP;omega
  suffices answer:0<=35*k+45*r-78*e-3*w-45*g+96*i-94*v+45*((2:ℤ)^l*D)+2*cash by
   simp only[Kc.value,caX,if_neg gp]
   linarith only[answer]
  exact Int.not_lt.mp fun hn=>DT.goE i v k r e w g a D cash ((2:ℤ)^l) ((2:ℤ)^l*D) pe pg pt pd 0 p0 w2 (DT.cF1 (DT.mkL (1,[(0,96),(1,-94),(2,35),(3,45),(4,-78),(5,-3),(6,-45),(9,2),(11,45)]) (by clear*-hn;simp only[DT.eR,DT.eL,DT.E];omega)) (DT.cF1 (DT.mkE (0,[(3,-1),(4,1),(11,-1),(17,2)]) (0,[(3,1),(4,-1),(11,1),(17,-2)]) (by clear*-J8;simp only[DT.eR,DT.eL,DT.E];exact⟨by omega,by omega⟩)) (DT.cF1 (DT.c5X floor) (DT.cF1 (DT.kkJ hi9) (DT.cF1 (DT.lhH lh) (DT.cF1 (DT.mkL (0,[(10,-1),(11,-1)]) (by clear*-lo;simp only[DT.eR,DT.eL,DT.E];omega)) (DT.cF1 (DT.jRw mov) (DT.cF1 (DT.mkE (0,[(2,-1),(4,1),(5,-1),(18,2)]) (0,[(2,1),(4,-1),(5,1),(18,-2)]) (by clear*-w7;simp only[DT.eR,DT.eL,DT.E];exact⟨by omega,by omega⟩)) (DT.cF1 (DT.bWl pos) (DT.cF1 (DT.mkE (0,[(2,1),(3,-1),(5,1),(14,-16)]) (0,[(2,-1),(3,1),(5,-1),(14,16)]) (by clear*-VP;simp only[DT.eR,DT.eL,DT.E];exact⟨by omega,by omega⟩)) (DT.cF1 (DT.m2o zl) (DT.a8W (DT.stH ii vn iv en eu rn ki so an) (DT.b0H g0 wi y2 y4 z6 y1 y5 pee))))))))))))) (.k 4 1 (.k 0 1 (.s 0x1509328049830c59b1822071523834081126001843ca00238c3166c60881c1409000526005443ca14c3166c60881c200812004a8d9410c188000a24e185acd1030490fa800128118251a10001349b30a5992050911e5000202621a506936614a34b3230040a1223ca000525804c434244a30c29600608814792008a4b0098869419852cc8c09028410f24051a00418e28810049b30a5992050821e5000200631a50ea32200934612b304081023aa0005254048430a08c25465660600810204754000a4a8c6809143886184ac01020408ea40110d49700510e28408d30b59a18120604fa4051b28218310001449c30b59a2060921f50002502304a34200026936614b3240a1223ca0005258010248a0c430c2946966460081479400084914180208624d9852c00c110282792008a4b0099419852cc8868c09028410f24051a00418e28810049b30a5992050821e5000292a31a02450ea32200612b304081023aa0005254048a08c25465660430600810204754000a4a8c6809143886184ac01020408ea40110d11) (.s 0x125400c430a08c25660604810240752028c8c680194388024d184acc1020480ea800149418c00228651810030859720308f1c50002004216502932610a30b2e30040611e38a000525000842c23ca28c2160063080c71200aa4a941184acc0018860c09020480ea4051918d00328710049a3095982040901d5000292831800450ca30200610b2e40611e38a0005250a04c2146165c00842c60080c23c714000a4a0010858479451842c00c61018e2401511)) (.k 17 0 (.k 17 (-8) (.s 0x634048a1dc0444d268c2560083824075401030084018e01328870211449b30a58120f0801e5000a2a40a0210084566ca0860621478a01088c838214ba802cdc428f1c00118f70329621088459d51a003800250231e421108b3aa34006000484160063e21474800890884a001887acd9410c0c428f20021119070429750059b8851e3800231ee0652c421108b3aa34007000424c008438a0463c8422116754680120009082c00c7c428e900110d0523a) (.s 0x10700908648094ba4d184ac00480ea4090328021011901449c30b1815820921f50040e02100400846410a68208005274c3062960c814048214010888d041000a4e9860c52c1902800120728090411a01549d88559f30c081205000320810400230051442223493a618b0640a000481c600054a2a41046927621567cc3020481600082868a9028084021159b2821818861e280422a392085323200050004050a2546c40020925c842211678c2c31a3ea100484146d668a0460221474c0009082c00c7c428e9001121109400310f59b2821818861e400422a39208532320005000463c050a2546c401270c2d6688402087d4000a4b940985a8dacd00a0870c01080410fa800121058018f8851d200221a0a184a)) (.s 0x4080210125004442c200a2883620566cc207120029030084051b18f01408128d49721088559e30b0ee0033ea1125d66884040a214678a00c2c0502047d4000a4c909082443ad014018680b04190a401042822128875a049930d0160830c010a441119052060108012400020251840b2043060014428838a02404586024ac419072ce18494048088b0060480ea801104a146)))
 have gp:0<g:=by clear*-ge;omega
 have upp:8*(2:ℤ)^l<=g:=Int.le_of_dvd gp gg
 have w3:v<=0\/e=1:=by clear*-ii iv ve;omega
 rcases ht with ⟨gr,HZ,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·suffices answer:0<=35*k+45*r-78*e-3*w-45*g+96*i-94*v+45*((2:ℤ)^l*D)+2*cash by
   simp only[Kc.value,caX,if_pos gp]
   linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(35*k+45*r-78*e-3*w-45*g+96*i-94*v+45*((2:ℤ)^l*D)+2*cash):=by clear*-hn;omega
  obtain HZ|HZ:=HZ
  ·linarith only[jR,eu,HZ,gr,ii,iv,lh,lo,pos,so,upp]
  ·linarith only[jR,eu,HZ,ii,iv,ki,lh,lo,pos,so,upp]
 ·have w9:v<=0\/2<=r:=by clear*-ii iv vr;omega
  let j8:=8*pg-pd
  have j2:16*j8=g-(2:ℤ)^l*D:=by unfold j8;clear*-pge pde;omega
  let p0:=pe-8*j8
  have J8:2*p0=r-g+(2:ℤ)^l*D-e:=by unfold p0;clear*-pee j2;omega
  suffices answer:0<=35*k+45*r-78*e-3*w-45*g+96*i-94*v+45*((2:ℤ)^l*D)+2*cash by
   simp only[Kc.value,caX,if_pos gp]
   linarith only[answer]
  exact Int.not_lt.mp fun hn=>DT.goE i v k r e w g a D cash ((2:ℤ)^l) ((2:ℤ)^l*D) pe pg pt pd j8 p0 0 (DT.cF1 (DT.mkL (1,[(0,96),(1,-94),(2,35),(3,45),(4,-78),(5,-3),(6,-45),(9,2),(11,45)]) (by clear*-hn;simp only[DT.eR,DT.eL,DT.E];omega)) (DT.cF1 (DT.mkE (0,[(3,-1),(4,1),(6,1),(11,-1),(17,2)]) (0,[(3,1),(4,-1),(6,-1),(11,1),(17,-2)]) (by clear*-J8;simp only[DT.eR,DT.eL,DT.E];exact⟨by omega,by omega⟩)) (DT.cF1 (DT.mkE (0,[(6,-1),(11,1),(16,16)]) (0,[(6,1),(11,-1),(16,-16)]) (by clear*-j2;simp only[DT.eR,DT.eL,DT.E];exact⟨by omega,by omega⟩)) (DT.cF1 (DT.knH kn) (DT.cF1 (DT.mkL (0,[(0,-1),(3,-1),(6,1),(11,-1)]) (by clear*-lg;simp only[DT.eR,DT.eL,DT.E];omega)) (DT.cF1 (DT.mkE (0,[(3,1),(4,-1),(12,-2)]) (0,[(3,-1),(4,1),(12,2)]) (by clear*-pee;simp only[DT.eR,DT.eL,DT.E];exact⟨by omega,by omega⟩)) (DT.cF1 (DT.bWl pos) (DT.cF1 (DT.veH w3) (DT.cF1 (DT.vrH w9) (DT.stH ii vn iv en eu rn ki so an)))))))))) (.s 0x180081c63402c224a112322056543b900cb24400c08a28519159080048d2080ee5032e81003422ca1882580063d23a0056503b920cc24400008e28920c6071924918045970ee5433691083180c64ca0445800023c24e00811060c0301898c04912022816071921158045970800101b5000222c4040010020003ca2080581864524200d6583b940cd2440511213214243280059388120719400f08928448c0ee4032c91200164980883620450a00a10231028c2300060c0032)
 ·have z8:v<=0\/a=1:=by clear*-ii iv va;omega
  have y7:g=8*(2:ℤ)^l\/16*(2:ℤ)^l<=g:=by
   obtain⟨u9,h9⟩:=gg
   have z9:0<8*(2:ℤ)^l:=by positivity
   have z10:1<=u9:=(le_of_mul_le_mul_left (by rw[mul_one,<-h9];exact upp) z9)
   by_cases one:u9=1
   ·left;rw[h9,one,mul_one]
   right
   have mx:=mul_le_mul_of_nonneg_left (show 2<=u9 by omega) z9.le
   linarith only[h9,mx]
  have y6:0<=(2:ℤ)^l*D\/k-r+w<=9*(2:ℤ)^l\/11*(2:ℤ)^l<=k-r+w:=by
   by_cases hd:0<=(2:ℤ)^l*D
   ·exact Or.inl hd
   obtain⟨u9,h9⟩:=(ng (lt_of_not_ge hd)).2
   right
   have pp:0<=2*(2:ℤ)^l:=by positivity
   rcases(show u9<=4\/5<=u9 by omega) with rR|rR
   ·left;linarith only[h9,mul_le_mul_of_nonneg_left rR pp]
   right;linarith only[h9,mul_le_mul_of_nonneg_left rR pp]
  suffices answer:0<=35*k+45*r-78*e-3*w-45*g+96*i-94*v+45*((2:ℤ)^l*D)+2*cash by
   simp only[Kc.value,caX,if_pos gp]
   linarith only[answer]
  exact Int.not_lt.mp fun hn=>DT.goE i v k r e w g a D cash ((2:ℤ)^l) ((2:ℤ)^l*D) pe pg pt pd 0 0 0 (DT.cF1 (DT.mkL (1,[(0,96),(1,-94),(2,35),(3,45),(4,-78),(5,-3),(6,-45),(9,2),(11,45)]) (by clear*-hn;simp only[DT.eR,DT.eL,DT.E];omega)) (DT.cF1 (DT.c5X floor) (DT.cF1 (DT.gsH y7) (DT.cF1 (DT.lhH lh) (DT.cF1 (DT.mkL (0,[(10,-1),(11,-1)]) (by clear*-lo;simp only[DT.eR,DT.eL,DT.E];omega)) (DT.cF1 (DT.mkE (0,[(6,1),(13,-128)]) (0,[(6,-1),(13,128)]) (by clear*-pge;simp only[DT.eR,DT.eL,DT.E];exact⟨by omega,by omega⟩)) (DT.cF1 (DT.bWl pos) (DT.cF1 (DT.tsH y6) (DT.cF1 (DT.mkL (0,[(6,-1),(10,8)]) (by clear*-upp;simp only[DT.eR,DT.eL,DT.E];omega)) (DT.a8W (DT.stH ii vn iv en eu rn ki so an) (DT.b3H wm wv wp w3 z8 pee))))))))))) (.s 0x4800894328b9c4983a498852cb1068710049950812402251041e60ea04200934b30d0649b1cb28468331649550138b28910001308c59820f0ca6cd24b100424804ca20e2cc2546525443160083c388124da84090d09001128651738930749310a59620d0e200932a10054e05a14c64a3181881d410409270229668318964eb0421008001268431860518628850310149b59944e3000149551930138b28910001308c59820f1cd824942008490099441c5984a8ca4a8862c01078710249b508121a46c924710a2c622418c0230650c200b2a11e00a30c00e2083180460d458c44a1840023c0382540008478081429c418328b249084ac010607122498508125b32)
private theorem y0 (x y:ℤ):x<=y-1\/y<=x:=by omega
def cbO:Kc:=⟨64,83,-27,-6,-83,155,-210,83,0⟩
theorem idz {j l:ℕ} (lj:l+3<=j) (hl:l=3):cbO.bON 2 j l:=by
 refine⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor fee9 low
 have y8:(2:ℤ)^l=8:=by rw[hl];decide
 obtain⟨hp,lo,gg,dd,tt,stp,ng⟩:=Q8 ft lj
 have cs:=ft.cases
 have an:=ft.an
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so₀⟩:=ft.st
 have so:4*v-3*i<=2*k-w:=by clear*-so₀ bn;omega
 simp only[y8,cond_true] at lo gg tt ng cs
 have mov:0<=D\/k-r+w<=-3*8\/3*8<=k-r+w\/k-r+w=8\/k-r+w= -8:=by
  by_cases hd:0<=D
  ·exact Or.inl hd
  exact Or.inr (ng (by omega)).1
 obtain⟨pg,pge⟩:=gg
 obtain⟨pt,VP⟩:=tt
 obtain⟨pe,pee⟩:=Int.dvd_of_emod_eq_zero er
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have y2:0<=w \/ -w<=k:=by clear*-zero;omega
  have y4:v<=0\/2<=r/\w<=0:=by clear*-z3 ii iv;omega
  have z6:v<=0\/0<=w\/1-w<=k:=by clear*-z3 ii iv;omega
  have y3:k<=1\/1<=r\/w<=-1\/1<=w\/1<=i\/1<=v\/4<=cash/\20*k-43<=cash:=by
   clear*-ii vn rn g0 fee9
   by_cases ck:2<=k/\r=0/\w=0/\i=0/\v=0
   ·obtain⟨hc,hr,hw,hi,hv⟩:=ck
    have:=fee9 hc hr hw g0 hi hv
    omega
   omega
  have z0:k<=5\/1<=r\/w<=0\/2<=w\/i<=0\/20*k-54<=cash:=by
   clear*-ii vn rn g0 iv low
   by_cases ck:6<=k/\r=0/\w=1/\i=1
   ·obtain⟨hc,hr,hw,hi⟩:=ck
    have:=low hc hr hw g0 hi
    omega
   omega
  have nd:=node g0
  have y1:i+v<=0\/e=0:=by clear*-nd ii vn iv;omega
  have sh:=sharp g0
  have y5:r<=0\/2<=r\/w<=0\/2<=w\/k<=1:=by clear*-sh;omega
  have gp:¬0<g:=by clear*-g0;omega
  suffices answer:0<=64*k+83*r-27*e-6*w-83*g+155*i-210*v+83*(8*D)+2*cash by
   simp only[Kc.value,cbO,y8,if_neg gp]
   linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(64*k+83*r-27*e-6*w-83*g+155*i-210*v+83*(8*D)+2*cash):=by clear*-hn;omega
  obtain zz0|zz0:=y0 e (1:ℤ)
  ·obtain zz1|zz1:=y0 v (1:ℤ)
   ·obtain y2|y2:=y2
    ·obtain mov|mov|mov|mov|mov:=mov
     ·linarith only[jR,g0,ii,ki,mov,pos,rn,so,zz0,zz1]
     ·linarith only[jR,g0,ii,ki,lo,mov,pos,y2,zz0,zz1]
     ·linarith only[jR,g0,ii,lo,mov,pos,rn,wi,zz0,zz1]
     ·obtain y5|y5|y5|y5|y5:=y5
      ·obtain z0|z0|z0|z0|z0|z0:=z0
       ·linarith only[iv,z0,mov,vn,wi]
       ·linarith only[z0,y5]
       ·obtain y3|y3|y3|y3|y3|y3|y3:=y3
        ·linarith only[iv,mov,y3,vn,wi]
        ·linarith only[y3,y5]
        ·linarith only[y3,y2]
        ·linarith only[z0,y3]
        ·linarith only[jR,g0,lo,z0,mov,pos,y3,rn,zz0,zz1]
        ·linarith only[y3,zz1]
        ·linarith only[jR,g0,ii,lo,z0,mov,y3,rn,zz0,zz1]
       ·linarith only[iv,z0,y5,vn,wi]
       ·obtain y3|y3|y3|y3|y3|y3|y3:=y3
        ·linarith only[iv,mov,y3,vn,wi]
        ·linarith only[y3,y5]
        ·linarith only[y3,y2]
        ·linarith only[z0,y3,y5,wi]
        ·linarith only[z0,y3]
        ·linarith only[y3,zz1]
        ·linarith only[jR,g0,ii,lo,mov,y3,rn,wi,zz0,zz1]
       ·linarith only[jR,g0,ii,lo,z0,mov,rn,wi,zz0,zz1]
      ·linarith only[jR,g0,ii,lo,mov,pos,y5,wi,zz0,zz1]
      ·obtain y3|y3|y3|y3|y3|y3|y3:=y3
       ·linarith only[iv,mov,y3,vn,wi]
       ·linarith only[jR,floor,g0,ii,lo,mov,y3,y5,zz0,zz1]
       ·linarith only[y3,y2]
       ·linarith only[y3,y5]
       ·linarith only[jR,floor,g0,lo,mov,y3,rn,y5,zz0,zz1]
       ·linarith only[y3,zz1]
       ·linarith only[jR,g0,ii,lo,mov,y3,rn,y5,zz0,zz1]
      ·linarith only[jR,g0,ii,lo,mov,pos,y5,wi,zz0,zz1]
      ·linarith only[iv,mov,y5,vn,wi]
     ·linarith only[jR,g0,ii,ki,lo,mov,pos,y2,zz0,zz1]
    ·obtain mov|mov|mov|mov|mov:=mov
     ·linarith only[jR,g0,ii,ki,mov,pos,rn,so,zz0,zz1]
     ·linarith only[jR,floor,g0,iv,ki,lo,mov,y2,zz0,zz1]
     ·linarith only[jR,floor,g0,iv,lo,mov,rn,wi,zz0,zz1]
     ·obtain y5|y5|y5|y5|y5:=y5
      ·obtain z0|z0|z0|z0|z0|z0:=z0
       ·linarith only[iv,z0,mov,vn,wi]
       ·linarith only[z0,y5]
       ·obtain y3|y3|y3|y3|y3|y3|y3:=y3
        ·linarith only[iv,mov,y3,vn,wi]
        ·linarith only[y3,y5]
        ·linarith only[jR,floor,g0,ii,lo,mov,y3,rn,zz0,zz1]
        ·linarith only[z0,y3]
        ·linarith only[jR,floor,g0,lo,z0,mov,y3,rn,zz0,zz1]
        ·linarith only[y3,zz1]
        ·linarith only[jR,g0,ii,lo,z0,mov,y3,rn,zz0,zz1]
       ·linarith only[iv,z0,y5,vn,wi]
       ·obtain y3|y3|y3|y3|y3|y3|y3:=y3
        ·linarith only[iv,mov,y3,vn,wi]
        ·linarith only[y3,y5]
        ·linarith only[jR,floor,g0,ii,lo,mov,y3,rn,zz0,zz1]
        ·linarith only[z0,y3,y5,wi]
        ·linarith only[z0,y3]
        ·linarith only[y3,zz1]
        ·linarith only[jR,g0,ii,lo,mov,y3,rn,wi,zz0,zz1]
       ·linarith only[jR,g0,ii,lo,z0,mov,rn,wi,zz0,zz1]
      ·linarith only[jR,g0,ii,lo,mov,pos,y5,wi,zz0,zz1]
      ·obtain y3|y3|y3|y3|y3|y3|y3:=y3
       ·linarith only[iv,mov,y3,vn,wi]
       ·linarith only[jR,floor,g0,ii,lo,mov,y3,y5,zz0,zz1]
       ·linarith only[jR,floor,g0,ii,lo,mov,y3,rn,zz0,zz1]
       ·linarith only[y3,y5]
       ·linarith only[jR,floor,g0,lo,mov,y3,rn,y5,zz0,zz1]
       ·linarith only[y3,zz1]
       ·linarith only[jR,g0,ii,lo,mov,y3,rn,y5,zz0,zz1]
      ·linarith only[jR,g0,ii,lo,mov,pos,y5,wi,zz0,zz1]
      ·linarith only[iv,mov,y5,vn,wi]
     ·linarith only[jR,g0,ii,ki,lo,mov,pos,y2,zz0,zz1]
   ·obtain zz2|zz2:=y0 w (0:ℤ)
    ·obtain y4|y4:=y4
     ·linarith only[y4,zz1]
     ·obtain z6|z6|z6:=z6
      ·linarith only[z6,zz1]
      ·linarith only[z6,zz2]
      ·obtain mov|mov|mov|mov|mov:=mov
       ·linarith only[jR,g0,ii,iv,mov,pos,z6,y4,zz0]
       ·linarith only[jR,g0,ii,iv,lo,mov,pos,z6,zz0,zz2]
       ·linarith only[jR,floor,g0,ii,iv,lo,mov,y4,zz0]
       ·linarith only[jR,floor,g0,ii,iv,lo,mov,y4,zz0]
       ·linarith only[jR,g0,ii,iv,lo,mov,pos,z6,zz0,zz2]
    ·obtain y4|y4:=y4
     ·linarith only[y4,zz1]
     ·obtain mov|mov|mov|mov|mov:=mov
      ·linarith only[jR,floor,g0,ii,iv,mov,so,y4,zz0,zz2]
      ·linarith only[jR,g0,iv,lo,mov,pos,so,zz0,zz1,zz2]
      ·linarith only[jR,g0,ii,iv,lo,mov,pos,y4,zz0]
      ·linarith only[jR,floor,g0,ii,iv,lo,mov,y4,zz0]
      ·linarith only[jR,g0,iv,lo,mov,pos,so,zz0,zz1,zz2]
  ·obtain zz1|zz1:=y0 w (1:ℤ)
   ·obtain zz2|zz2:=y0 pe (4:ℤ)
    ·obtain zz3|zz3:=y0 w (0:ℤ)
     ·obtain zz4|zz4:=y0 pe (0:ℤ)
      ·linarith only[eu,pee,rn,zz4]
      ·obtain y1|y1:=y1
       ·obtain y2|y2:=y2
        ·linarith only[y2,zz3]
        ·obtain mov|mov|mov|mov|mov:=mov
         ·linarith only[jR,eu,g0,ii,mov,y1,pos,rn,y2,zz3]
         ·linarith only[jR,eu,g0,ii,lo,mov,y1,pos,y2,zz3]
         ·linarith only[jR,floor,g0,ii,lo,mov,y1,pee,zz0,zz3,zz4]
         ·linarith only[jR,floor,g0,ii,lo,mov,y1,pee,zz0,zz3,zz4]
         ·linarith only[eu,mov,pee,y2,zz2]
       ·linarith only[y1,zz0]
     ·obtain zz4|zz4:=y0 r (1:ℤ)
      ·obtain zz5|zz5:=y0 pe (0:ℤ)
       ·linarith only[eu,pee,rn,zz5]
       ·linarith only[pee,zz0,zz4,zz5]
      ·obtain y1|y1:=y1
       ·obtain mov|mov|mov|mov|mov:=mov
        ·linarith only[jR,eu,g0,ii,ki,mov,y1,pos,zz1,zz4]
        ·linarith only[eu,ki,mov,y1,pee,vn,zz2,zz3]
        ·linarith only[jR,eu,floor,g0,ii,lo,mov,y1,zz1,zz4]
        ·linarith only[jR,eu,floor,g0,ii,lo,mov,y1,zz1,zz4]
        ·linarith only[eu,ki,mov,y1,pee,vn,zz2,zz3]
       ·linarith only[y1,zz0]
    ·obtain y1|y1:=y1
     ·linarith only[jR,g0,ii,ki,lo,y1,pee,pos,so,zz0,zz2]
     ·linarith only[y1,zz0]
   ·obtain y1|y1:=y1
    ·obtain mov|mov|mov|mov|mov:=mov
     ·linarith only[jR,eu,floor,g0,mov,y1,so,vn,wi,zz1]
     ·linarith only[jR,eu,g0,lo,mov,y1,pos,so,vn,zz1]
     ·linarith only[jR,eu,g0,ii,lo,mov,y1,pos,wi,zz1]
     ·obtain y5|y5|y5|y5|y5:=y5
      ·linarith only[jR,eu,g0,lo,mov,y1,pos,y5,wi,zz1]
      ·linarith only[jR,eu,floor,g0,ii,lo,mov,y1,y5,wi]
      ·linarith only[y5,zz1]
      ·linarith only[jR,eu,floor,g0,ii,lo,mov,y1,y5,wi]
      ·linarith only[iv,mov,y5,vn,wi]
     ·linarith only[jR,eu,g0,lo,mov,y1,pos,so,vn,zz1]
    ·linarith only[y1,zz0]
 have gp:0<g:=by clear*-ge;omega
 have upp:64<=g:=by clear*-gp pge;omega
 have w3:v<=0\/e=1:=by clear*-ii iv ve;omega
 rcases ht with ⟨gr,HZ,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·suffices answer:0<=64*k+83*r-27*e-6*w-83*g+155*i-210*v+83*(8*D)+2*cash by
   simp only[Kc.value,cbO,y8,if_pos gp]
   linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(64*k+83*r-27*e-6*w-83*g+155*i-210*v+83*(8*D)+2*cash):=by clear*-hn;omega
  obtain HZ|HZ:=HZ
  ·linarith only[jR,eu,HZ,gr,ii,iv,lo,pos,so,upp]
  ·linarith only[jR,eu,HZ,ii,iv,ki,lo,pos,so,upp]
 ·have w9:v<=0\/2<=r:=by clear*-ii iv vr;omega
  have M2:0<=D:=by clear*-mov kn;omega
  let j8:=8*pg-D
  have j2:8*j8=g-8*D:=by unfold j8;clear*-pge;omega
  let p0:=pe-4*j8
  have J8:2*p0=r-g+8*D-e:=by unfold p0;clear*-pee j2;omega
  suffices answer:0<=64*k+83*r-27*e-6*w-83*g+155*i-210*v+83*(8*D)+2*cash by
   simp only[Kc.value,cbO,y8,if_pos gp]
   linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(64*k+83*r-27*e-6*w-83*g+155*i-210*v+83*(8*D)+2*cash):=by clear*-hn;omega
  obtain zz0|zz0:=y0 pe (0:ℤ)
  ·linarith only[eu,pee,rn,zz0]
  ·obtain zz1|zz1:=y0 p0 (0:ℤ)
   ·obtain zz2|zz2:=y0 j8 (1:ℤ)
    ·linarith only[J8,j2,pee,zz0,zz1,zz2]
    ·linarith only[jR,J8,eu,j2,iv,kn,lg,pos,so,zz1,zz2]
   ·obtain zz2|zz2:=y0 pe (2:ℤ)
    ·obtain zz3|zz3:=y0 j8 (1:ℤ)
     ·obtain w9|w9:=w9
      ·linarith only[jR,j2,ii,kn,pee,pos,rn,so,w9,zz0,zz3]
      ·linarith only[jR,j2,ii,iv,kn,pee,pos,so,w9,zz0,zz3]
     ·linarith only[eu,j2,iv,lg,pee,vn,zz2,zz3]
    ·obtain w3|w3:=w3
     ·linarith only[jR,eu,ii,kn,lg,pee,pos,so,w3,zz2]
     ·linarith only[jR,J8,ii,iv,kn,pee,pos,so,w3,zz1,zz2]
 ·have z8:v<=0\/a=1:=by clear*-ii iv va;omega
  let w2:=pt/2
  have z5:0<=D\/pt=2*w2+1:=by
   by_cases hd:0<=D
   ·exact Or.inl hd
   obtain⟨zz75,hz75⟩:=(ng (by omega)).2
   unfold w2;clear*-hz75 VP;omega
  suffices answer:0<=64*k+83*r-27*e-6*w-83*g+155*i-210*v+83*(8*D)+2*cash by
   simp only[Kc.value,cbO,y8,if_pos gp]
   linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(64*k+83*r-27*e-6*w-83*g+155*i-210*v+83*(8*D)+2*cash):=by clear*-hn;omega
  obtain zz0|zz0:=y0 w2 (5:ℤ)
  ·obtain z5|z5:=z5
   ·linarith only[an,jR,eu,ii,iv,z5,pos,so,upp,wm,wv]
   ·linarith only[an,jR,eu,ii,iv,lo,z5,pos,VP,so,upp,wm,zz0]
  ·obtain zz1|zz1:=y0 w (86:ℤ)
   ·obtain zz2|zz2:=y0 v (1:ℤ)
    ·obtain z5|z5:=z5
     ·linarith only[an,jR,eu,ii,z5,pos,so,upp,wm,zz1,zz2]
     ·linarith only[an,jR,eu,ii,lo,z5,pos,VP,upp,wm,zz0,zz1,zz2]
    ·obtain z8|z8:=z8
     ·linarith only[z8,zz2]
     ·obtain z5|z5:=z5
      ·linarith only[jR,eu,floor,z5,pos,so,upp,z8,wm,wv,zz2]
      ·linarith only[jR,eu,floor,ii,lo,z5,VP,z8,wm,wv,zz0,zz1,zz2]
   ·obtain zz2|zz2:=y0 pg (2:ℤ)
    ·obtain zz3|zz3:=y0 r (44:ℤ)
     ·obtain zz4|zz4:=y0 w (87:ℤ)
      ·obtain zz5|zz5:=y0 i (1:ℤ)
       ·obtain zz6|zz6:=y0 pe (22:ℤ)
        ·linarith only[pee,pge,wp,zz1,zz2,zz3,zz5,zz6]
        ·linarith only[en,pee,zz3,zz6]
       ·obtain z5|z5:=z5
        ·linarith only[an,jR,eu,z5,pos,so,vn,wm,wv,zz1,zz5]
        ·linarith only[an,jR,eu,lo,z5,pge,pos,VP,vn,wm,wv,zz0,zz2,zz5]
      ·obtain z5|z5:=z5
       ·linarith only[an,jR,eu,z5,pos,so,vn,wm,wv,zz3,zz4]
       ·linarith only[jR,eu,lo,z5,pge,pos,VP,vn,wv,zz0,zz2,zz3,zz4]
     ·obtain z8|z8:=z8
      ·obtain z5|z5:=z5
       ·linarith only[jR,eu,ii,iv,z5,pge,pos,so,zz1,zz2,zz3]
       ·linarith only[jR,en,ii,lo,z5,pge,pos,VP,z8,wp,zz0,zz2,zz3]
      ·linarith only[pge,z8,wm,zz1,zz2,zz3]
    ·linarith only[an,jR,eu,ii,iv,lo,pge,pos,so,wm,wv,zz2]
def cbQ:Kc:=⟨3,14,0,3,-14,68,-25,14,9⟩
theorem idB {j l:ℕ} (lj:l+3<=j) (hl:l=5):cbQ.afT 2 j l:=by
 refine⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 have y8:(2:ℤ)^l=32:=by rw[hl];decide
 obtain⟨hp,lo,gg,dd,tt,stp,ng⟩:=Q8 ft lj
 have cs:=ft.cases
 have an:=ft.an
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so₀⟩:=ft.st
 have so:4*v-3*i<=2*k-w:=by clear*-so₀ bn;omega
 simp only[y8,cond_true] at lo gg tt ng cs
 have mov:0<=D\/k-r+w<=-3*32\/3*32<=k-r+w\/k-r+w=32\/k-r+w= -32:=by
  by_cases hd:0<=D
  ·exact Or.inl hd
  exact Or.inr (ng (by omega)).1
 obtain⟨pg,pge⟩:=gg
 obtain⟨pt,VP⟩:=tt
 obtain⟨pe,pee⟩:=Int.dvd_of_emod_eq_zero er
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have y2:0<=w \/ -w<=k:=by clear*-zero;omega
  have y4:v<=0\/2<=r/\w<=0:=by clear*-z3 ii iv;omega
  have z6:v<=0\/0<=w\/1-w<=k:=by clear*-z3 ii iv;omega
  have nd:=node g0
  have y1:i+v<=0\/e=0:=by clear*-nd ii vn iv;omega
  have sh:=sharp g0
  have y5:r<=0\/2<=r\/w<=0\/2<=w\/k<=1:=by clear*-sh;omega
  have gp:¬0<g:=by clear*-g0;omega
  suffices answer:0<=3*k+14*r+3*w-14*g+68*i-25*v+14*(32*D)+2*cash by
   simp only[Kc.value,cbQ,y8,if_neg gp]
   linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(3*k+14*r+3*w-14*g+68*i-25*v+14*(32*D)+2*cash):=by clear*-hn;omega
  obtain zz0|zz0:=y0 v (1:ℤ)
  ·obtain y2|y2:=y2
   ·obtain mov|mov|mov|mov|mov:=mov
    ·linarith only[jR,g0,ii,ki,mov,pos,rn,y2,zz0]
    ·linarith only[jR,g0,ii,ki,lo,mov,pos,y2,zz0]
    ·linarith only[jR,floor,g0,iv,lo,mov,pos,wi,y2]
    ·linarith only[jR,floor,g0,iv,lo,mov,pos,wi,y2]
    ·linarith only[jR,g0,ii,ki,lo,mov,pos,y2,zz0]
   ·obtain mov|mov|mov|mov|mov:=mov
    ·linarith only[jR,g0,ii,mov,pos,rn,y2,zz0]
    ·linarith only[jR,g0,ii,lo,mov,pos,y2,zz0]
    ·linarith only[jR,floor,g0,iv,lo,mov,rn,wi,zz0]
    ·linarith only[jR,floor,g0,iv,lo,mov,rn,wi,zz0]
    ·linarith only[jR,g0,ii,lo,mov,pos,y2,zz0]
  ·obtain zz1|zz1:=y0 pe (17:ℤ)
   ·obtain y4|y4:=y4
    ·linarith only[y4,zz0]
    ·obtain y1|y1:=y1
     ·linarith only[ii,y1,zz0]
     ·obtain z6|z6|z6:=z6
      ·linarith only[z6,zz0]
      ·obtain mov|mov|mov|mov|mov:=mov
       ·linarith only[jR,g0,ii,iv,mov,pos,so,z6,y4]
       ·linarith only[jR,g0,ii,lo,mov,pos,so,z6,zz0]
       ·linarith only[jR,floor,g0,ii,iv,lo,mov,y4]
       ·linarith only[jR,floor,g0,ii,iv,lo,mov,y4]
       ·linarith only[jR,g0,ii,lo,mov,pos,so,z6,zz0]
      ·obtain mov|mov|mov|mov|mov:=mov
       ·linarith only[jR,g0,ii,iv,mov,pos,z6,y4]
       ·linarith only[mov,y1,pee,z6,zz1]
       ·linarith only[jR,floor,g0,ii,iv,lo,mov,y4]
       ·linarith only[jR,floor,g0,ii,iv,lo,mov,y4]
       ·linarith only[mov,y1,pee,z6,zz1]
   ·obtain z6|z6|z6:=z6
    ·linarith only[z6,zz0]
    ·linarith only[jR,en,g0,ii,iv,lo,pee,pos,so,z6,zz1]
    ·linarith only[jR,en,g0,ii,iv,lo,pee,pos,z6,zz1]
 have gp:0<g:=by clear*-ge;omega
 have upp:256<=g:=by clear*-gp pge;omega
 have w3:v<=0\/e=1:=by clear*-ii iv ve;omega
 rcases ht with ⟨gr,HZ,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·suffices answer:0<=3*k+14*r+3*w-14*g+68*i-25*v+14*(32*D)+9*e+2*cash by
   simp only[Kc.value,cbQ,y8,if_pos gp]
   linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(3*k+14*r+3*w-14*g+68*i-25*v+14*(32*D)+9*e+2*cash):=by clear*-hn;omega
  obtain HZ|HZ:=HZ
  ·linarith only[jR,en,HZ,floor,gr,ii,lo,pos,so,upp]
  ·linarith only[jR,en,HZ,floor,ii,iv,ki,lo,pos,upp]
 ·have w9:v<=0\/2<=r:=by clear*-ii iv vr;omega
  have M2:0<=D:=by clear*-mov kn;omega
  let j8:=8*pg-D
  have j2:32*j8=g-32*D:=by unfold j8;clear*-pge;omega
  let p0:=pe-16*j8
  have J8:2*p0=r-g+32*D-e:=by unfold p0;clear*-pee j2;omega
  suffices answer:0<=3*k+14*r+3*w-14*g+68*i-25*v+14*(32*D)+9*e+2*cash by
   simp only[Kc.value,cbQ,y8,if_pos gp]
   linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(3*k+14*r+3*w-14*g+68*i-25*v+14*(32*D)+9*e+2*cash):=by clear*-hn;omega
  obtain zz0|zz0:=y0 j8 (1:ℤ)
  ·obtain w9|w9:=w9
   ·linarith only[jR,en,j2,ii,kn,pos,rn,w9,zz0]
   ·linarith only[jR,en,j2,ii,iv,kn,pos,w9,zz0]
  ·linarith only[jR,en,j2,ii,iv,kn,lg,pos,zz0]
 ·have z8:v<=0\/a=1:=by clear*-ii iv va;omega
  let w2:=pt/2
  have z5:0<=D\/pt=2*w2+1:=by
   by_cases hd:0<=D
   ·exact Or.inl hd
   obtain⟨zz75,hz75⟩:=(ng (by omega)).2
   unfold w2;clear*-hz75 VP;omega
  suffices answer:0<=3*k+14*r+3*w-14*g+68*i-25*v+14*(32*D)+9*e+2*cash by
   simp only[Kc.value,cbQ,y8,if_pos gp]
   linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(3*k+14*r+3*w-14*g+68*i-25*v+14*(32*D)+9*e+2*cash):=by clear*-hn;omega
  obtain zz0|zz0:=y0 w2 (5:ℤ)
  ·obtain z5|z5:=z5
   ·linarith only[an,jR,en,ii,iv,z5,pos,so,upp,wm,wv]
   ·linarith only[an,jR,en,ii,iv,lo,z5,pos,VP,so,upp,wm,zz0]
  ·obtain zz1|zz1:=y0 pg (2:ℤ)
   ·obtain z5|z5:=z5
    ·linarith only[an,jR,en,ii,iv,z5,pos,so,upp,wm,wv]
    ·linarith only[jR,en,floor,iv,lo,z5,pge,VP,vn,wp,wv,zz0,zz1]
   ·linarith only[an,jR,en,floor,iv,lo,pge,so,vn,wm,wv,zz1]
def caV:Kc:=⟨16,22,-13,-1,-22,48,-40,22,0⟩
theorem ibg {j l:ℕ} (lj:l+3<=j) (hl:l=3):caV.bON 1 j l:=by
 refine⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor fee9 low
 have y8:(2:ℤ)^l=8:=by rw[hl];decide
 obtain⟨hp,lo,gg,dd,tt,stp,ng⟩:=Q8 ft lj
 have cs:=ft.cases
 have an:=ft.an
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so₀⟩:=ft.st
 have so:4*v-3*i<=2*k-w:=by clear*-so₀ bn;omega
 simp only[y8,cond_true] at lo gg tt ng cs
 have mov:0<=D\/k-r+w<=-3*8\/3*8<=k-r+w\/k-r+w=8\/k-r+w= -8:=by
  by_cases hd:0<=D
  ·exact Or.inl hd
  exact Or.inr (ng (by omega)).1
 obtain⟨pg,pge⟩:=gg
 obtain⟨pt,VP⟩:=tt
 obtain⟨pe,pee⟩:=Int.dvd_of_emod_eq_zero er
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have y2:0<=w \/ -w<=k:=by clear*-zero;omega
  have y4:v<=0\/2<=r/\w<=0:=by clear*-z3 ii iv;omega
  have z6:v<=0\/0<=w\/1-w<=k:=by clear*-z3 ii iv;omega
  have y3:k<=1\/1<=r\/w<=-1\/1<=w\/1<=i\/1<=v\/4<=cash/\20*k-43<=cash:=by
   clear*-ii vn rn g0 fee9
   by_cases ck:2<=k/\r=0/\w=0/\i=0/\v=0
   ·obtain⟨hc,hr,hw,hi,hv⟩:=ck
    have:=fee9 hc hr hw g0 hi hv
    omega
   omega
  have z0:k<=5\/1<=r\/w<=0\/2<=w\/i<=0\/20*k-54<=cash:=by
   clear*-ii vn rn g0 iv low
   by_cases ck:6<=k/\r=0/\w=1/\i=1
   ·obtain⟨hc,hr,hw,hi⟩:=ck
    have:=low hc hr hw g0 hi
    omega
   omega
  have nd:=node g0
  have y1:i+v<=0\/e=0:=by clear*-nd ii vn iv;omega
  have sh:=sharp g0
  have y5:r<=0\/2<=r\/w<=0\/2<=w\/k<=1:=by clear*-sh;omega
  have gp:¬0<g:=by clear*-g0;omega
  suffices answer:0<=16*k+22*r-13*e-1*w-22*g+48*i-40*v+22*(8*D)+1*cash by
   simp only[Kc.value,caV,y8,if_neg gp]
   linarith only[answer]
  exact Int.not_lt.mp fun hn=>DT.goE i v k r e w g a D cash (8) (8*D) pe pg pt 0 0 0 0 (DT.cF1 (DT.mkL (1,[(0,48),(1,-40),(2,16),(3,22),(4,-13),(5,-1),(6,-22),(8,176),(9,1)]) (by clear*-hn;simp only[DT.eR,DT.eL,DT.E];omega)) (DT.cF1 (DT.c5X floor) (DT.cF1 (DT.mkL (-8,[(8,-8)]) (by clear*-lo;simp only[DT.eR,DT.eL,DT.E];omega)) (DT.cF1 (DT.jRr z0) (DT.cF1 (DT.cY7 mov) (DT.cF1 (DT.bWl pos) (DT.cF1 (DT.jbx y3) (DT.a8W (DT.stH ii vn iv en eu rn ki so an) (DT.b0H g0 wi y2 y4 z6 y1 y5 pee))))))))) (.k 12 0 (.s 0x1050c4b00010c0) (.k 12 4 (.o 4 (.o 3 (.o 1 (.s 0x1080498010873028c4142009c009401310028a0120010850000631420293042261882e3290004a0864840d201824828c3906421805c6d40042800400100009504100025020010004a1800200080b1408c008124cb04104986a0c0428d2800109501410028b022000a0210800630051420293042261882e329000464805ca3040d201824828c390642186d400428004001000095041000212a0085003021640004a180020008c0800400109501410028b022000a020231c10400251020092cc0a40c61482a2ea000525004c83ca0cc290544346002085d2000a4a0098868411461081853028c32000ba800d) (.o 3 (.s 0x24a80a0870419469011858c7a000c240) (.o 0 (.s 0x24a80a101142185a0b0870c00418c240) (.o 0 (.s 0x80863ca00c2d05802420d2603d9754aa04) (.o 0 (.o 0 (.s 0x2e32451820490040a61c83210c36900064650a3841120081cc4106c2207520043800400100001080020025003041a30004a200020008c1000400109701610028d032000a0240a50030461c83210c0189361dcc2269020080c8ca14708224010398820d8440ea40087000800293240c50232620661e83410e0003890004a000420009440004001182000800212e02c20051a06400140460400200084b00a8801460110009) (.o 0 (.s 0x810600a04c3506002c2152683d9954ba04) (.o 0 (.s 0x3032651a20690040c61e83410e38900218002000a4c1029408c908118720c8430000da4001281000800250e001000405ca04600409268814c390642186d200084b00a8801460110005) (.o 0 (.s 0x810a00604c3506021402d2683b9744ca04) (.s 0x4a80a08014580900))))) (.s 0x24b00a90194298620b8878c08420ca40)))))) (.s 0x25405044080581c628a180ce010884a000087b030c4942811c00528218310001449721030b416092184800250230420002692c41e61482a1222e9000525024804483ca0c430c290546005d2000a4a1418098488861079850c12000ba4011)) (.o 3 (.o 4 (.s 0x249809086040945907984b020c2a000b280) (.o 0 (.s 0x4080808614124a907184a0a0c00b240) (.o 0 (.s 0x2498c6b02102809143880184a0a0408b280) (.o 0 (.o 1 (.s 0x4a0098801450110008428000118a10249821130c417194800232402e518208900c1241461c83210c36a0021400200080004a8108001281000800202c500322206932c1041261a83010a34a0004058a0460040d265820824c3506021469400084a80a08014581900050108400118028a10249821130c417194800232402e518208900c1241461c83210c36a0021400200080004a81080010950022801810b2000202c500322206932c1041261a83010a34a000460400200084a80a080145819000501) (.o 0 (.s 0x5c648a3041120080cc390642186d2000c8ca14708324010298820d8440ea4008700080020000210004004a0060834600080c1400c9882a4d902187a0d0438e24001182000800212e02c20051a0a4001404258054a006043080009410ca08324010298820d84400c8ea40087000800293240850232620a61e83410e0003890004a0004200080c1400c9882a4d902187a0d0438e24001182000800212e02c20051a0a400140460400200084b00a8801460210009) (.o 0 (.s 0x4280a0c0145881a4c901186a0c0d240) (.o 0 (.s 0x50432620a90040861e83410e03038900218002000a4c1019408c908218720c8430000da4001281000800202e50032420893440661c83210c369000405ca0460041126880cc390642186d200084b00a8801460210005) (.o 0 (.s 0x808a0060cc3506021402d2683b9744ca04) (.s 0x4a80a08014581900)))))) (.s 0x107b020c394180900))))) (.s 0x1083028c41420090028218310001449721030b416092184800250230420002692c41e61482a1222e9000404c244a0d25083cc29054601f181974080202612251892841e614304800c830cba0411))) (.s 0x2c12850092e40c61a830304f8f0cd20449711028008f20630d4181821a4000240a02c220c0e31250492e61a83010034a0014a08811818620400055260c3105c24c6540009408c108000a24bb02903985a0b0490c2800120360518701410e28049730b416092185000292a02821c12451a406616c0a30e80030a004524c048430200a2c804c2505180c614594004a48808085040144906983a093008c18a28005)))
 have gp:0<g:=by clear*-ge;omega
 have upp:64<=g:=by clear*-gp pge;omega
 have w3:v<=0\/e=1:=by clear*-ii iv ve;omega
 rcases ht with ⟨gr,HZ,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·suffices answer:0<=16*k+22*r-13*e-1*w-22*g+48*i-40*v+22*(8*D)+1*cash by
   simp only[Kc.value,caV,y8,if_pos gp]
   linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(16*k+22*r-13*e-1*w-22*g+48*i-40*v+22*(8*D)+1*cash):=by clear*-hn;omega
  obtain HZ|HZ:=HZ
  ·linarith only[jR,eu,HZ,gr,ii,iv,lo,pos,so,upp]
  ·linarith only[jR,eu,HZ,ii,iv,ki,lo,pos,so,upp]
 ·have w9:v<=0\/2<=r:=by clear*-ii iv vr;omega
  have M2:0<=D:=by clear*-mov kn;omega
  let j8:=8*pg-D
  have j2:8*j8=g-8*D:=by unfold j8;clear*-pge;omega
  let p0:=pe-4*j8
  have J8:2*p0=r-g+8*D-e:=by unfold p0;clear*-pee j2;omega
  suffices answer:0<=16*k+22*r-13*e-1*w-22*g+48*i-40*v+22*(8*D)+1*cash by
   simp only[Kc.value,caV,y8,if_pos gp]
   linarith only[answer]
  exact Int.not_lt.mp fun hn=>DT.goE i v k r e w g a D cash (8) (8*D) pe pg pt 0 j8 p0 0 (DT.cF1 (DT.mkL (1,[(0,48),(1,-40),(2,16),(3,22),(4,-13),(5,-1),(6,-22),(8,176),(9,1)]) (by clear*-hn;simp only[DT.eR,DT.eL,DT.E];omega)) (DT.cF1 (DT.mkE (0,[(3,-1),(4,1),(6,1),(8,-8),(17,2)]) (0,[(3,1),(4,-1),(6,-1),(8,8),(17,-2)]) (by clear*-J8;simp only[DT.eR,DT.eL,DT.E];exact⟨by omega,by omega⟩)) (DT.cF1 (DT.knH kn) (DT.cF1 (DT.mkL (0,[(0,-1),(3,-1),(6,1),(8,-8)]) (by clear*-lg;simp only[DT.eR,DT.eL,DT.E];omega)) (DT.cF1 (DT.mkE (0,[(3,1),(4,-1),(12,-2)]) (0,[(3,-1),(4,1),(12,2)]) (by clear*-pee;simp only[DT.eR,DT.eL,DT.E];exact⟨by omega,by omega⟩)) (DT.cF1 (DT.bWl pos) (DT.cF1 (DT.veH w3) (DT.cF1 (DT.vrH w9) (DT.stH ii vn iv en eu rn ki so an))))))))) (.s 0xc0640031e01a11650c91d10482ac920cb24460220918e08000c28548d88141464886552202b009038c6c402090078449422463240328910118030228a1460123580883e205051922195488c0641231c10001850a91b102828c910caa440160220718d88041200f08928448c6480651220230991028c2300060c0032)
 ·have z8:v<=0\/a=1:=by clear*-ii iv va;omega
  let w2:=pt/2
  have z5:0<=D\/pt=2*w2+1:=by
   by_cases hd:0<=D
   ·exact Or.inl hd
   obtain⟨zz75,hz75⟩:=(ng (by omega)).2
   unfold w2;clear*-hz75 VP;omega
  suffices answer:0<=16*k+22*r-13*e-1*w-22*g+48*i-40*v+22*(8*D)+1*cash by
   simp only[Kc.value,caV,y8,if_pos gp]
   linarith only[answer]
  exact Int.not_lt.mp fun hn=>DT.goE i v k r e w g a D cash (8) (8*D) pe pg pt 0 0 0 w2 (DT.cF1 (DT.mkL (1,[(0,48),(1,-40),(2,16),(3,22),(4,-13),(5,-1),(6,-22),(8,176),(9,1)]) (by clear*-hn;simp only[DT.eR,DT.eL,DT.E];omega)) (DT.cF1 (DT.mkL (-8,[(8,-8)]) (by clear*-lo;simp only[DT.eR,DT.eL,DT.E];omega)) (DT.cF1 (DT.dgz z5) (DT.cF1 (DT.mkE (0,[(6,1),(13,-64)]) (0,[(6,-1),(13,64)]) (by clear*-pge;simp only[DT.eR,DT.eL,DT.E];exact⟨by omega,by omega⟩)) (DT.cF1 (DT.bWl pos) (DT.cF1 (DT.mkE (0,[(2,1),(3,-1),(5,1),(14,-8)]) (0,[(2,-1),(3,1),(5,-1),(14,8)]) (by clear*-VP;simp only[DT.eR,DT.eL,DT.E];exact⟨by omega,by omega⟩)) (DT.cF1 (DT.mkL (64,[(6,-1)]) (by clear*-upp;simp only[DT.eR,DT.eL,DT.E];omega)) (DT.a8W (DT.stH ii vn iv en eu rn ki so an) (DT.b3H wm wv wp w3 z8 pee))))))))) (.s 0x240044a18e24c1da0125442883506012c32a1004c244a3080180c615c1125d069a08c6592a19b58810002451641ec04308e0692c832d02630c940cd2c40523638a09101020e6021852876803170848012802a515208e0022e932c0440e838d0663678e14eb0409301428938c30a49810d21040004a8e2440949b28321300209618c90670011941e68531d1f60012a02c51671c61893421e4248000971e48812422c04310d066365020001270040884980c624e00a08c5c30c024d9099c798c1418c6c8338008ca0f04100b8fb0009501628b38e30c49a10f21240004b8f2440501570b0b8c88d8c50e2ca26409c0445804c23125c83d06852436b10244048a1ce28c2125842c83900012634910255285e6462070e50ae0022401e11092641682c28e175081a3a)
def cbP:Kc:=⟨24,35,-35,-1,-35,71,-74,35,40⟩
theorem idA {j l:ℕ} (lj:l+3<=j) (hl:l=4):cbP.bON 2 j l:=by
 refine⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor fee9 low
 have y8:(2:ℤ)^l=16:=by rw[hl];decide
 obtain⟨hp,lo,gg,dd,tt,stp,ng⟩:=Q8 ft lj
 have cs:=ft.cases
 have an:=ft.an
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so₀⟩:=ft.st
 have so:4*v-3*i<=2*k-w:=by clear*-so₀ bn;omega
 simp only[y8,cond_true] at lo gg tt ng cs
 have mov:0<=D\/k-r+w<=-3*16\/3*16<=k-r+w\/k-r+w=16\/k-r+w= -16:=by
  by_cases hd:0<=D
  ·exact Or.inl hd
  exact Or.inr (ng (by omega)).1
 obtain⟨pg,pge⟩:=gg
 obtain⟨pt,VP⟩:=tt
 obtain⟨pe,pee⟩:=Int.dvd_of_emod_eq_zero er
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have y2:0<=w \/ -w<=k:=by clear*-zero;omega
  have y4:v<=0\/2<=r/\w<=0:=by clear*-z3 ii iv;omega
  have z6:v<=0\/0<=w\/1-w<=k:=by clear*-z3 ii iv;omega
  have y3:k<=1\/1<=r\/w<=-1\/1<=w\/1<=i\/1<=v\/4<=cash/\20*k-43<=cash:=by
   clear*-ii vn rn g0 fee9
   by_cases ck:2<=k/\r=0/\w=0/\i=0/\v=0
   ·obtain⟨hc,hr,hw,hi,hv⟩:=ck
    have:=fee9 hc hr hw g0 hi hv
    omega
   omega
  have z0:k<=5\/1<=r\/w<=0\/2<=w\/i<=0\/20*k-54<=cash:=by
   clear*-ii vn rn g0 iv low
   by_cases ck:6<=k/\r=0/\w=1/\i=1
   ·obtain⟨hc,hr,hw,hi⟩:=ck
    have:=low hc hr hw g0 hi
    omega
   omega
  have nd:=node g0
  have y1:i+v<=0\/e=0:=by clear*-nd ii vn iv;omega
  have sh:=sharp g0
  have y5:r<=0\/2<=r\/w<=0\/2<=w\/k<=1:=by clear*-sh;omega
  have gp:¬0<g:=by clear*-g0;omega
  suffices answer:0<=24*k+35*r-35*e-w-35*g+71*i-74*v+35*(16*D)+2*cash by
   simp only[Kc.value,cbP,y8,if_neg gp]
   linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(24*k+35*r-35*e-w-35*g+71*i-74*v+35*(16*D)+2*cash):=by clear*-hn;omega
  obtain zz0|zz0:=y0 pe (0:ℤ)
  ·linarith only[eu,pee,rn,zz0]
  ·obtain zz1|zz1:=y0 w (0:ℤ)
   ·obtain zz2|zz2:=y0 pe (8:ℤ)
    ·obtain y2|y2:=y2
     ·linarith only[y2,zz1]
     ·obtain y4|y4:=y4
      ·obtain mov|mov|mov|mov|mov:=mov
       ·linarith only[jR,g0,ii,mov,pee,pos,y4,y2,zz0,zz1]
       ·linarith only[eu,mov,pee,y2,zz2]
       ·linarith only[jR,eu,floor,g0,ii,lo,mov,rn,y4,zz1]
       ·linarith only[jR,eu,floor,g0,ii,lo,mov,rn,y4,zz1]
       ·linarith only[eu,mov,pee,y2,zz2]
      ·obtain mov|mov|mov|mov|mov:=mov
       ·obtain z6|z6|z6:=z6
        ·linarith only[jR,eu,g0,ii,ki,mov,pos,z6,y4]
        ·linarith only[z6,zz1]
        ·linarith only[jR,eu,g0,ii,iv,mov,pos,z6,y4,zz1]
       ·linarith only[eu,mov,pee,y2,zz2]
       ·linarith only[jR,eu,floor,g0,ii,iv,lo,mov,y4]
       ·linarith only[jR,eu,floor,g0,ii,iv,lo,mov,y4]
       ·linarith only[eu,mov,pee,y2,zz2]
    ·obtain y1|y1:=y1
     ·linarith only[jR,g0,ii,ki,lo,y1,pee,pos,zz1,zz2]
     ·obtain zl|zl:=zl
      ·linarith only[jR,en,floor,g0,ii,iv,pee,pos,zl,zz1,zz2]
      ·obtain z6|z6|z6:=z6
       ·linarith only[jR,g0,ii,ki,lo,pee,pos,z6,zz1,zz2]
       ·linarith only[z6,zz1]
       ·linarith only[jR,g0,ii,iv,y1,pos,z6,zl,zz1]
   ·obtain zz2|zz2:=y0 v (1:ℤ)
    ·obtain zz3|zz3:=y0 pe (8:ℤ)
     ·obtain zz4|zz4:=y0 pe (1:ℤ)
      ·obtain mov|mov|mov|mov|mov:=mov
       ·linarith only[jR,g0,ii,ki,mov,pee,pos,so,zz0,zz2]
       ·linarith only[eu,iv,ki,mov,pee,vn,zz1,zz4]
       ·linarith only[jR,eu,floor,g0,iv,lo,mov,pee,wi,zz0,zz2]
       ·obtain y1|y1:=y1
        ·linarith only[jR,eu,floor,g0,lo,mov,y1,pee,wi,zz0,zz2]
        ·obtain z0|z0|z0|z0|z0|z0:=z0
         ·linarith only[iv,z0,mov,vn,wi]
         ·linarith only[z0,y1,pee,zz4]
         ·linarith only[jR,floor,g0,ii,lo,z0,mov,y1,rn,zz2]
         ·linarith only[iv,z0,y1,pee,vn,wi,zz4]
         ·linarith only[jR,floor,g0,lo,z0,mov,y1,pee,wi,zz0,zz2]
         ·linarith only[jR,floor,g0,lo,z0,mov,y1,pee,wi,zz0,zz2]
       ·linarith only[eu,iv,ki,mov,pee,vn,zz1,zz4]
      ·obtain mov|mov|mov|mov|mov:=mov
       ·linarith only[jR,eu,g0,ii,ki,mov,pee,pos,wi,zz2,zz4]
       ·linarith only[jR,eu,g0,ii,ki,lo,mov,pos,zz1,zz2]
       ·linarith only[jR,eu,floor,g0,iv,lo,mov,pee,wi,zz2,zz4]
       ·linarith only[jR,eu,floor,g0,iv,lo,mov,pee,wi,zz2,zz4]
       ·obtain y1|y1:=y1
        ·linarith only[eu,ki,mov,y1,pee,vn,zz1,zz3]
        ·linarith only[iv,ki,mov,y1,pee,vn,zz1,zz3]
     ·linarith only[jR,g0,ii,ki,lo,pee,pos,so,zz2,zz3]
    ·obtain y1|y1:=y1
     ·linarith only[ii,y1,zz2]
     ·obtain zl|zl:=zl
      ·obtain y4|y4:=y4
       ·linarith only[y4,zz2]
       ·linarith only[jR,floor,g0,ii,iv,y1,so,y4,zl]
      ·linarith only[jR,g0,iv,y1,pos,so,zl,zz1,zz2]
 have gp:0<g:=by clear*-ge;omega
 have upp:128<=g:=by clear*-gp pge;omega
 have w3:v<=0\/e=1:=by clear*-ii iv ve;omega
 rcases ht with ⟨gr,HZ,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·suffices answer:0<=24*k+35*r-35*e-w-35*g+71*i-74*v+35*(16*D)+40*e+2*cash by
   simp only[Kc.value,cbP,y8,if_pos gp]
   linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(24*k+35*r-35*e-w-35*g+71*i-74*v+35*(16*D)+40*e+2*cash):=by clear*-hn;omega
  obtain HZ|HZ:=HZ
  ·linarith only[jR,en,HZ,gr,ii,iv,lo,pos,so,upp]
  ·linarith only[jR,en,HZ,ii,iv,ki,lo,pos,so,upp]
 ·have w9:v<=0\/2<=r:=by clear*-ii iv vr;omega
  have M2:0<=D:=by clear*-mov kn;omega
  let j8:=8*pg-D
  have j2:16*j8=g-16*D:=by unfold j8;clear*-pge;omega
  let p0:=pe-8*j8
  have J8:2*p0=r-g+16*D-e:=by unfold p0;clear*-pee j2;omega
  suffices answer:0<=24*k+35*r-35*e-w-35*g+71*i-74*v+35*(16*D)+40*e+2*cash by
   simp only[Kc.value,cbP,y8,if_pos gp]
   linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(24*k+35*r-35*e-w-35*g+71*i-74*v+35*(16*D)+40*e+2*cash):=by clear*-hn;omega
  obtain zz0|zz0:=y0 p0 (0:ℤ)
  ·linarith only[jR,J8,eu,iv,kn,lg,pos,rn,so,zz0]
  ·obtain w3|w3:=w3
   ·linarith only[jR,en,J8,ii,kn,pos,rn,so,w3,zz0]
   ·linarith only[jR,J8,ii,iv,kn,pos,rn,so,w3,zz0]
 ·have z8:v<=0\/a=1:=by clear*-ii iv va;omega
  let w2:=pt/2
  have z5:0<=D\/pt=2*w2+1:=by
   by_cases hd:0<=D
   ·exact Or.inl hd
   obtain⟨zz75,hz75⟩:=(ng (by omega)).2
   unfold w2;clear*-hz75 VP;omega
  suffices answer:0<=24*k+35*r-35*e-w-35*g+71*i-74*v+35*(16*D)+40*e+2*cash by
   simp only[Kc.value,cbP,y8,if_pos gp]
   linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(24*k+35*r-35*e-w-35*g+71*i-74*v+35*(16*D)+40*e+2*cash):=by clear*-hn;omega
  obtain zz0|zz0:=y0 pt (10:ℤ)
  ·linarith only[an,jR,en,ii,iv,lo,pos,VP,so,upp,wm,zz0]
  ·obtain zz1|zz1:=y0 pe (45:ℤ)
   ·obtain zz2|zz2:=y0 w2 (5:ℤ)
    ·obtain z5|z5:=z5
     ·linarith only[an,jR,en,ii,z5,pos,so,upp,vn,wm,wv]
     ·linarith only[an,jR,en,ii,iv,lo,z5,pos,VP,so,upp,wm,zz2]
    ·obtain zz3|zz3:=y0 pe (43:ℤ)
     ·obtain z5|z5:=z5
      ·linarith only[an,jR,en,ii,z5,pos,so,upp,vn,wm,wv]
      ·linarith only[an,jR,eu,lo,z5,pee,pos,VP,upp,vn,wm,wv,zz2,zz3]
     ·obtain zz4|zz4:=y0 pg (2:ℤ)
      ·obtain zz5|zz5:=y0 i (1:ℤ)
       ·obtain zz6|zz6:=y0 e (1:ℤ)
        ·obtain zz7|zz7:=y0 w (172:ℤ)
         ·obtain z5|z5:=z5
          ·linarith only[an,jR,en,ii,z5,pos,so,upp,vn,wm,wv]
          ·obtain w3|w3:=w3
           ·linarith only[jR,en,floor,ii,lo,z5,pee,pge,VP,w3,zz2,zz3,zz4,zz7]
           ·linarith only[jR,floor,lo,z5,pee,pge,pos,VP,w3,wv,zz2,zz3,zz4,zz7]
         ·obtain zz8|zz8:=y0 pe (44:ℤ)
          ·linarith only[pee,pge,wp,zz4,zz5,zz6,zz7,zz8]
          ·obtain z5|z5:=z5
           ·linarith only[an,jR,en,ii,z5,pos,so,upp,vn,wm,wv]
           ·obtain w3|w3:=w3
            ·linarith only[jR,en,ii,lo,z5,pee,pge,pos,VP,w3,wp,zz2,zz4,zz8]
            ·linarith only[w3,zz6]
        ·obtain z5|z5:=z5
         ·linarith only[an,jR,floor,z5,pee,pge,pos,so,wm,wv,zz3,zz4,zz6]
         ·obtain z8|z8:=z8
          ·linarith only[jR,floor,lo,z5,pee,pge,VP,z8,wp,zz2,zz3,zz4,zz5,zz6]
          ·linarith only[jR,floor,lo,z5,pee,pge,pos,VP,z8,wm,wv,zz2,zz3,zz4,zz6]
       ·obtain z5|z5:=z5
        ·linarith only[jR,en,z5,pee,pge,pos,VP,wp,wv,zz0,zz3,zz4,zz5]
        ·linarith only[jR,en,iv,lo,z5,pee,pge,pos,VP,wp,zz2,zz3,zz4,zz5]
      ·linarith only[an,jR,en,ii,lo,pge,pos,so,vn,wm,wv,zz4]
   ·obtain zz2|zz2:=y0 pg (2:ℤ)
    ·obtain zz3|zz3:=y0 w2 (5:ℤ)
     ·obtain z5|z5:=z5
      ·linarith only[an,jR,en,ii,z5,pee,pos,so,wm,wv,zz1]
      ·linarith only[z5,zz0,zz3]
     ·obtain z5|z5:=z5
      ·linarith only[an,jR,en,ii,iv,z5,pee,pge,pos,so,wm,zz1,zz2]
      ·linarith only[jR,en,ii,iv,lo,z5,pee,pge,pos,VP,so,zz1,zz2,zz3]
    ·linarith only[an,jR,en,ii,lo,pge,pos,so,vn,wm,wv,zz2]
def cbR:Kc:=⟨18,25,-29,-1,-25,55,-57,25,0⟩
theorem idC {j l:ℕ} (lj:l+3<=j) (hl:4<=l):cbR.bON 1 j l:=by
 refine⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor fee9 low
 have U3:(16:ℤ)∣(2:ℤ)^l:=pow_dvd_pow (2:ℤ) hl
 have lh:(16:ℤ)<=(2:ℤ)^l:=Int.le_of_dvd (by positivity) U3
 obtain⟨hp,lo,gg,dd,tt,stp,ng⟩:=Q8 ft lj
 have cs:=ft.cases
 have an:=ft.an
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so₀⟩:=ft.st
 have so:4*v-3*i<=2*k-w:=by clear*-so₀ bn;omega
 have mov:0<=(2:ℤ)^l*D\/k-r+w<=-3*(2:ℤ)^l\/3*(2:ℤ)^l<=k-r+w\/k-r+w=(2:ℤ)^l\/k-r+w= -(2:ℤ)^l:=by
  by_cases hd:0<=(2:ℤ)^l*D
  ·exact Or.inl hd
  exact Or.inr (ng (lt_of_not_ge hd)).1
 have hi9:k-r+w=0\/k-r+w<=-(2:ℤ)^l\/(2:ℤ)^l<=k-r+w:=by clear*-stp;omega
 simp only[cond_true] at cs
 obtain⟨pg,pge⟩:=(show (128:ℤ)∣g from (show (8:ℤ)*16∣8*(2:ℤ)^l from mul_dvd_mul_left _ U3).trans gg)
 obtain⟨pt,VP⟩:=U3.trans tt
 obtain⟨pd,pde⟩:=U3.trans dd
 obtain⟨pe,pee⟩:=Int.dvd_of_emod_eq_zero er
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have y2:0<=w \/ -w<=k:=by clear*-zero;omega
  have y4:v<=0\/2<=r/\w<=0:=by clear*-z3 ii iv;omega
  have z6:v<=0\/0<=w\/1-w<=k:=by clear*-z3 ii iv;omega
  have y3:k<=1\/1<=r\/w<=-1\/1<=w\/1<=i\/1<=v\/4<=cash/\20*k-43<=cash:=by
   clear*-ii vn rn g0 fee9
   by_cases ck:2<=k/\r=0/\w=0/\i=0/\v=0
   ·obtain⟨hc,hr,hw,hi,hv⟩:=ck
    have:=fee9 hc hr hw g0 hi hv
    omega
   omega
  have z0:k<=5\/1<=r\/w<=0\/2<=w\/i<=0\/20*k-54<=cash:=by
   clear*-ii vn rn g0 iv low
   by_cases ck:6<=k/\r=0/\w=1/\i=1
   ·obtain⟨hc,hr,hw,hi⟩:=ck
    have:=low hc hr hw g0 hi
    omega
   omega
  have nd:=node g0
  have y1:i+v<=0\/e=0:=by clear*-nd ii vn iv;omega
  have sh:=sharp g0
  have y5:r<=0\/2<=r\/w<=0\/2<=w\/k<=1:=by clear*-sh;omega
  have gp:¬0<g:=by clear*-g0;omega
  let p0:=pe+8*pd
  have J8:2*p0=r+(2:ℤ)^l*D-e:=by unfold p0;clear*-pee pde;omega
  let w2:=pe+8*pt
  have w7:2*w2=k+w-e:=by unfold w2;clear*-pee VP;omega
  suffices answer:0<=18*k+25*r-29*e-w-25*g+55*i-57*v+25*((2:ℤ)^l*D)+cash by
   simp only[Kc.value,cbR,if_neg gp]
   linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(18*k+25*r-29*e-w-25*g+55*i-57*v+25*((2:ℤ)^l*D)+cash):=by clear*-hn;omega
  obtain zz0|zz0:=y0 w2 (0:ℤ)
  ·obtain y2|y2:=y2
   ·obtain y1|y1:=y1
    ·linarith only[eu,ki,y1,w7,vn,y2,zz0]
    ·linarith only[iv,ki,y1,w7,vn,y2,zz0]
   ·linarith only[eu,w7,y2,zz0]
  ·obtain zz1|zz1:=y0 w2 (9:ℤ)
   ·obtain zz2|zz2:=y0 w2 (8:ℤ)
    ·obtain zz3|zz3:=y0 w2 (1:ℤ)
     ·obtain y1|y1:=y1
      ·obtain zl|zl:=zl
       ·obtain hi9|hi9|hi9:=hi9
        ·linarith only[jR,en,g0,hi9,ii,y1,w7,pos,so,zl,zz0]
        ·linarith only[jR,en,floor,g0,hi9,ii,lh,y1,w7,so,zl,zz0]
        ·linarith only[eu,hi9,lh,w7,rn,zz3]
       ·linarith only[jR,en,g0,ii,y1,w7,pos,so,zl,zz0]
      ·obtain zl|zl:=zl
       ·obtain z6|z6|z6:=z6
        ·linarith only[jR,g0,ii,y1,w7,pos,rn,so,z6,zl,zz3]
        ·linarith only[jR,g0,ii,y1,w7,pos,rn,so,z6,zl,zz3]
        ·linarith only[y1,w7,z6,zz3]
       ·obtain z6|z6|z6:=z6
        ·linarith only[jR,en,g0,ii,w7,pos,so,z6,zl,zz0]
        ·linarith only[jR,g0,ii,y1,w7,pos,so,z6,zl,zz0]
        ·linarith only[y1,w7,z6,zz3]
     ·obtain zl|zl:=zl
      ·obtain hi9|hi9|hi9:=hi9
       ·linarith only[jR,en,g0,hi9,ii,iv,w7,pos,so,zl,zz3]
       ·linarith only[jR,en,g0,hi9,ii,iv,lh,w7,pos,so,zl,zz3]
       ·linarith only[eu,hi9,lh,w7,rn,zz2]
      ·linarith only[jR,en,g0,ii,iv,w7,pos,so,zl,zz3]
    ·obtain zz3|zz3:=y0 pt (2:ℤ)
     ·obtain zl|zl:=zl
      ·obtain hi9|hi9|hi9:=hi9
       ·linarith only[jR,eu,floor,g0,hi9,ii,iv,w7,wi,zl,zz2]
       ·linarith only[jR,eu,floor,g0,hi9,ii,iv,lh,w7,wi,zl,zz2]
       ·obtain y4|y4:=y4
        ·obtain y1|y1:=y1
         ·obtain y5|y5|y5|y5|y5:=y5
          ·obtain y3|y3|y3|y3|y3|y3|y3:=y3
           ·linarith only[en,iv,w7,y3,y5,vn,wi,zz2]
           ·linarith only[y3,y5]
           ·linarith only[jR,floor,g0,ii,w7,VP,y3,rn,y4,zl,zz2,zz3]
           ·linarith only[y1,y3,y5,vn,wi]
           ·linarith only[y1,y3,vn]
           ·linarith only[y3,y4]
           ·linarith only[jR,g0,ii,w7,VP,y3,y5,y4,wi,zl,zz2,zz3]
          ·linarith only[eu,hi9,lh,w7,y5,zz1]
          ·obtain y3|y3|y3|y3|y3|y3|y3:=y3
           ·linarith only[en,w7,y3,y5,zz2]
           ·linarith only[jR,eu,floor,g0,ii,w7,y3,y5,y4,zl,zz2]
           ·linarith only[jR,en,floor,g0,ii,w7,VP,y3,y4,zl,zz2,zz3]
           ·linarith only[y3,y5]
           ·linarith only[jR,en,floor,g0,w7,VP,y3,y5,y4,zl,zz2,zz3]
           ·linarith only[y3,y4]
           ·linarith only[jR,en,g0,ii,w7,VP,y3,y5,y4,zl,zz2,zz3]
          ·linarith only[eu,hi9,lh,y1,w7,y5,vn,wi,zz1]
          ·linarith only[hi9,lh,y1,y5,vn,wi]
         ·obtain z0|z0|z0|z0|z0|z0:=z0
          ·linarith only[jR,g0,ii,z0,y1,w7,pos,y4,wi,zl,zz2]
          ·linarith only[hi9,lh,z0,y1,w7,zz1]
          ·obtain y3|y3|y3|y3|y3|y3|y3:=y3
           ·linarith only[en,z0,w7,y3,zz2]
           ·linarith only[jR,floor,g0,ii,z0,y1,w7,y3,y4,zl,zz2]
           ·linarith only[jR,floor,g0,ii,y1,w7,y3,rn,y4,zl,zz2]
           ·linarith only[z0,y3]
           ·linarith only[jR,floor,g0,z0,y1,w7,y3,rn,y4,zl,zz2]
           ·linarith only[y3,y4]
           ·linarith only[jR,g0,ii,z0,y1,w7,y3,rn,y4,zl,zz2]
          ·linarith only[hi9,iv,lh,z0,y1,w7,vn,wi,zz1]
          ·obtain y3|y3|y3|y3|y3|y3|y3:=y3
           ·linarith only[hi9,iv,lh,y3,vn,wi]
           ·linarith only[hi9,lh,y1,w7,y3,zz1]
           ·linarith only[jR,floor,g0,ii,y1,w7,y3,rn,y4,zl,zz2]
           ·linarith only[hi9,lh,z0,y1,w7,y3,wi,zz1]
           ·linarith only[z0,y3]
           ·linarith only[y3,y4]
           ·linarith only[jR,g0,hi9,ii,lh,y1,y3,rn,y4,wi,zl]
          ·linarith only[jR,g0,hi9,ii,lh,z0,y1,rn,y4,wi,zl]
        ·linarith only[eu,hi9,lh,w7,y4,zz1]
      ·linarith only[jR,eu,floor,g0,ii,iv,ki,w7,zl,zz2]
     ·linarith only[eu,w7,VP,rn,zz1,zz3]
   ·obtain zz2|zz2:=y0 pt (2:ℤ)
    ·obtain zl|zl:=zl
     ·obtain y4|y4:=y4
      ·linarith only[jR,eu,floor,g0,iv,w7,VP,y4,wi,zl,zz1,zz2]
      ·linarith only[jR,floor,g0,ii,iv,w7,VP,y4,zl,zz1,zz2]
     ·linarith only[jR,en,floor,g0,ii,iv,w7,so,zl,zz1]
    ·obtain hi9|hi9|hi9:=hi9
     ·linarith only[hi9,VP,zz2]
     ·linarith only[jR,eu,floor,g0,hi9,ii,iv,lo,VP,rn,wi,zz2]
     ·obtain y4|y4:=y4
      ·obtain y1|y1:=y1
       ·obtain y5|y5|y5|y5|y5:=y5
        ·obtain y3|y3|y3|y3|y3|y3|y3:=y3
         ·linarith only[en,iv,w7,y3,y5,vn,wi,zz1]
         ·linarith only[y3,y5]
         ·linarith only[jR,eu,floor,g0,hi9,ii,lo,VP,y3,rn,y4,zz2]
         ·linarith only[y1,y3,y5,vn,wi]
         ·linarith only[y1,y3,vn]
         ·linarith only[y3,y4]
         ·linarith only[jR,eu,g0,hi9,ii,lo,VP,y3,rn,y4,wi,zz2]
        ·linarith only[jR,eu,floor,g0,hi9,lo,y1,VP,y5,y4,wi,zz2]
        ·obtain y3|y3|y3|y3|y3|y3|y3:=y3
         ·linarith only[en,w7,y3,y5,zz1]
         ·linarith only[jR,eu,floor,g0,hi9,ii,lo,VP,y3,y5,y4,zz2]
         ·linarith only[jR,eu,floor,g0,hi9,ii,lo,y1,VP,y3,rn,zz2]
         ·linarith only[y3,y5]
         ·linarith only[y1,y3,vn]
         ·linarith only[y3,y4]
         ·linarith only[jR,eu,g0,hi9,ii,lo,y1,VP,y3,rn,wi,zz2]
        ·linarith only[jR,eu,floor,g0,hi9,ii,lo,y1,VP,y5,wi,zz2]
        ·linarith only[jR,eu,floor,g0,hi9,ii,lo,y1,w7,y5,wi,zz1]
       ·obtain z0|z0|z0|z0|z0|z0:=z0
        ·linarith only[jR,floor,g0,hi9,iv,lo,z0,y1,VP,rn,wi,zz2]
        ·linarith only[jR,floor,g0,hi9,iv,lo,z0,y1,VP,y4,wi,zz2]
        ·obtain y3|y3|y3|y3|y3|y3|y3:=y3
         ·linarith only[en,z0,w7,y3,zz1]
         ·linarith only[jR,floor,g0,hi9,ii,lo,z0,y1,VP,y3,y4,zz2]
         ·linarith only[jR,floor,g0,hi9,ii,lo,y1,VP,y3,rn,y4,zz2]
         ·linarith only[z0,y3]
         ·linarith only[jR,floor,g0,hi9,lo,z0,y1,VP,y3,rn,y4,zz2]
         ·linarith only[y3,y4]
         ·linarith only[jR,g0,hi9,ii,lo,z0,y1,VP,y3,rn,y4,zz2]
        ·linarith only[jR,floor,g0,hi9,iv,lo,z0,y1,VP,y4,wi,zz2]
        ·obtain y3|y3|y3|y3|y3|y3|y3:=y3
         ·linarith only[z0,VP,y3,wi,zz2]
         ·linarith only[jR,floor,g0,hi9,lo,z0,y1,VP,y3,y4,wi,zz2]
         ·linarith only[jR,floor,g0,hi9,ii,lo,y1,VP,y3,rn,y4,zz2]
         ·linarith only[jR,floor,g0,hi9,lo,z0,y1,VP,y3,y4,wi,zz2]
         ·linarith only[z0,y3]
         ·linarith only[y3,y4]
         ·linarith only[jR,g0,hi9,ii,lo,y1,VP,y3,rn,y4,wi,zz2]
        ·linarith only[jR,g0,hi9,ii,lo,z0,y1,VP,rn,y4,wi,zz2]
      ·linarith only[jR,eu,floor,g0,hi9,ii,iv,lo,VP,y4,zz2]
 have gp:0<g:=by clear*-ge;omega
 have upp:8*(2:ℤ)^l<=g:=Int.le_of_dvd gp gg
 have w3:v<=0\/e=1:=by clear*-ii iv ve;omega
 rcases ht with ⟨gr,HZ,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·suffices answer:0<=18*k+25*r-29*e-w-25*g+55*i-57*v+25*((2:ℤ)^l*D)+cash by
   simp only[Kc.value,cbR,if_pos gp]
   linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(18*k+25*r-29*e-w-25*g+55*i-57*v+25*((2:ℤ)^l*D)+cash):=by clear*-hn;omega
  obtain HZ|HZ:=HZ
  ·linarith only[jR,eu,HZ,gr,ii,iv,lh,lo,pos,so,upp]
  ·linarith only[jR,eu,HZ,ii,iv,ki,lh,lo,pos,so,upp]
 ·have w9:v<=0\/2<=r:=by clear*-ii iv vr;omega
  let j8:=8*pg-pd
  have j2:16*j8=g-(2:ℤ)^l*D:=by unfold j8;clear*-pge pde;omega
  let p0:=pe-8*j8
  have J8:2*p0=r-g+(2:ℤ)^l*D-e:=by unfold p0;clear*-pee j2;omega
  suffices answer:0<=18*k+25*r-29*e-w-25*g+55*i-57*v+25*((2:ℤ)^l*D)+cash by
   simp only[Kc.value,cbR,if_pos gp]
   linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(18*k+25*r-29*e-w-25*g+55*i-57*v+25*((2:ℤ)^l*D)+cash):=by clear*-hn;omega
  obtain zz0|zz0:=y0 pe (0:ℤ)
  ·linarith only[eu,pee,rn,zz0]
  ·obtain zz1|zz1:=y0 p0 (0:ℤ)
   ·obtain zz2|zz2:=y0 pe (2:ℤ)
    ·obtain zz3|zz3:=y0 j8 (1:ℤ)
     ·linarith only[J8,eu,j2,rn,zz1,zz3]
     ·linarith only[eu,j2,iv,lg,pee,vn,zz2,zz3]
    ·linarith only[jR,J8,eu,iv,kn,lg,pee,pos,so,zz1,zz2]
   ·obtain zz2|zz2:=y0 pe (3:ℤ)
    ·obtain zz3|zz3:=y0 j8 (1:ℤ)
     ·obtain w9|w9:=w9
      ·linarith only[jR,j2,ii,kn,pee,pos,rn,so,w9,zz0,zz3]
      ·linarith only[jR,eu,j2,ii,iv,kn,pos,so,w9,zz3]
     ·linarith only[J8,j2,pee,zz1,zz2,zz3]
    ·linarith only[jR,J8,ii,iv,kn,lg,pee,pos,so,zz1,zz2]
 ·have z8:v<=0\/a=1:=by clear*-ii iv va;omega
  have y7:g=8*(2:ℤ)^l\/16*(2:ℤ)^l<=g:=by
   obtain⟨u9,h9⟩:=gg
   have z9:0<8*(2:ℤ)^l:=by positivity
   have z10:1<=u9:=(le_of_mul_le_mul_left (by rw[mul_one,<-h9];exact upp) z9)
   by_cases one:u9=1
   ·left;rw[h9,one,mul_one]
   right
   have mx:=mul_le_mul_of_nonneg_left (show 2<=u9 by omega) z9.le
   linarith only[h9,mx]
  have y6:0<=(2:ℤ)^l*D\/k-r+w<=9*(2:ℤ)^l\/11*(2:ℤ)^l<=k-r+w:=by
   by_cases hd:0<=(2:ℤ)^l*D
   ·exact Or.inl hd
   obtain⟨u9,h9⟩:=(ng (lt_of_not_ge hd)).2
   right
   have pp:0<=2*(2:ℤ)^l:=by positivity
   rcases(show u9<=4\/5<=u9 by omega) with rR|rR
   ·left;linarith only[h9,mul_le_mul_of_nonneg_left rR pp]
   right;linarith only[h9,mul_le_mul_of_nonneg_left rR pp]
  suffices answer:0<=18*k+25*r-29*e-w-25*g+55*i-57*v+25*((2:ℤ)^l*D)+cash by
   simp only[Kc.value,cbR,if_pos gp]
   linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(18*k+25*r-29*e-w-25*g+55*i-57*v+25*((2:ℤ)^l*D)+cash):=by clear*-hn;omega
  obtain zz0|zz0:=y0 pe (43:ℤ)
  ·obtain y6|y6|y6:=y6
   ·linarith only[an,jR,eu,lh,pee,pos,so,y6,upp,vn,wm,wv,zz0]
   ·linarith only[an,eu,iv,lh,pee,so,y6,upp,vn,wm,zz0]
   ·linarith only[an,jR,eu,lh,lo,pee,pos,y6,upp,vn,wm,wv,zz0]
  ·obtain zz1|zz1:=y0 pg (2:ℤ)
   ·obtain y6|y6|y6:=y6
    ·linarith only[an,jR,eu,floor,iv,pee,pge,pos,so,y6,wm,zz0,zz1]
    ·linarith only[an,jR,eu,floor,iv,lh,lo,pos,so,y6,upp,wm]
    ·obtain z8|z8:=z8
     ·linarith only[jR,en,ii,lh,lo,pee,pge,pos,y6,z8,wp,zz0,zz1]
     ·linarith only[jR,en,floor,ii,lh,lo,pee,pge,y6,z8,wm,wv,zz0,zz1]
   ·obtain y7|y7:=y7
    ·obtain y6|y6|y6:=y6
     ·linarith only[an,jR,eu,floor,iv,pge,so,y6,vn,wm,wv,zz1]
     ·linarith only[an,jR,eu,floor,iv,lo,pge,so,y6,upp,vn,wm,zz1]
     ·linarith only[jR,eu,floor,y7,iv,lo,pge,y6,vn,wp,wv,zz1]
    ·linarith only[an,jR,eu,floor,y7,iv,lo,pge,so,vn,wm,wv,zz1]
theorem icc {j l:ℕ} {i b v k r e w g a z u n D:ℤ}
  (ft:Frame j l i b v k r e w g a z u n D) (lj:l+3<=j) (hl:l=1)
  (node:g=0->(i=1\/v=1)->e=0) (sharp:g=0->r=1->w=1->k<=1) :
  0<=60*k+60*r-46*e-14*w-57*g+149*i-74*b-120*v+60*((2:ℤ)^l*D):=by
 have y8:(2:ℤ)^l=2:=by rw[hl];decide
 obtain⟨hp0,lo,gg,dd,tt,stp,ng⟩:=Q8 ft lj
 have cs:=ft.cases
 have an:=ft.an
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so₀⟩:=ft.st
 have so:4*v-3*i+b<=2*k-w:=so₀
 simp only[y8,cond_true] at lo gg dd tt stp ng cs
 have mov:0<=D\/k-r+w<=-3*2\/3*2<=k-r+w\/k-r+w=2\/k-r+w= -2:=by
  by_cases hd:0<=D
  ·exact Or.inl hd
  exact Or.inr (ng (by omega)).1
 have⟨pg,pge⟩:=gg
 obtain⟨pt,VP⟩:=tt
 have⟨pd,pde⟩:=dd
 obtain⟨pe,pee⟩:=Int.dvd_of_emod_eq_zero er
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have y2:0<=w \/ -w<=k:=by clear*-zero;omega
  have y4:v<=0\/2<=r/\w<=0:=by clear*-z3 ii iv;omega
  have z6:v<=0\/0<=w\/1-w<=k:=by clear*-z3 ii iv;omega
  have nd:=node g0
  have y1:i+v<=0\/e=0:=by clear*-nd ii vn iv;omega
  have sh:=sharp g0
  have y5:r<=0\/2<=r\/w<=0\/2<=w\/k<=1:=by clear*-sh;omega
  have gp:¬0<g:=by clear*-g0;omega
  suffices answer:0<=60*k+60*r-46*e-14*w-57*g+149*i-74*b-120*v+60*(2*D) by
   simp only[y8];linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(60*k+60*r-46*e-14*w-57*g+149*i-74*b-120*v+60*(2*D)):=by clear*-hn;omega
  obtain y2|y2:=y2
  ·obtain y1|y1:=y1
   ·obtain mov|mov|mov|mov|mov:=mov
    ·obtain zz3|zz3:=y0 pe (0:ℤ)
     ·linarith only[eu,pee,rn,zz3]
     ·linarith only[jR,bi,g0,ii,mov,pee,so,wi,y2,zz3]
    ·linarith only[jR,bi,eu,g0,ki,lo,mov,y1,so,y2]
    ·linarith only[jR,bi,eu,g0,ii,lo,mov,y1,rn,wi]
    ·obtain zz3|zz3:=y0 pe (0:ℤ)
     ·linarith only[eu,pee,rn,zz3]
     ·linarith only[jR,bi,g0,ii,lo,mov,y1,pee,wi,zz3]
    ·obtain zz3|zz3:=y0 pe (1:ℤ)
     ·linarith only[eu,g0,ki,mov,y1,pee,vn,y2,zz3]
     ·linarith only[jR,bi,g0,ii,ki,lo,mov,pee,so,y2,zz3]
   ·obtain zl|zl:=zl
    ·obtain y4|y4:=y4
     ·linarith only[jR,bi,g0,ii,y1,rn,y4,wi,zl]
     ·linarith only[jR,bi,g0,ii,iv,y1,y4,zl]
    ·obtain y4|y4:=y4
     ·obtain mov|mov|mov|mov|mov:=mov
      ·linarith only[jR,bi,g0,mov,y1,rn,so,wi,y2]
      ·linarith only[jR,bi,g0,iv,ki,lo,mov,y1,so,y2]
      ·linarith only[jR,bi,g0,mov,y1,rn,y4,wi,y2,zl]
      ·linarith only[jR,bi,g0,ii,mov,y1,rn,y4,wi,zl]
      ·obtain zz5|zz5:=y0 b (1:ℤ)
       ·linarith only[jR,g0,ki,y1,so,y4,y2,zl,zz5]
       ·obtain zz6|zz6:=y0 pe (1:ℤ)
        ·linarith only[g0,iv,ki,mov,y1,pee,vn,y2,zz6]
        ·linarith only[jR,bi,en,g0,lo,mov,pee,so,y4,zz5,zz6]
     ·linarith only[jR,bi,g0,ki,lo,y1,so,y4,y2,zl]
  ·obtain y1|y1:=y1
   ·obtain zl|zl:=zl
    ·obtain zz3|zz3:=y0 e (1:ℤ)
     ·linarith only[jR,bi,g0,ii,y1,rn,wi,zl,zz3]
     ·obtain zz4|zz4:=y0 pe (0:ℤ)
      ·linarith only[eu,pee,rn,zz4]
      ·linarith only[jR,bi,g0,ii,y1,pee,wi,zl,zz4]
    ·obtain zz3|zz3:=y0 e (1:ℤ)
     ·linarith only[jR,bi,g0,ii,y1,so,y2,zl,zz3]
     ·obtain zz4|zz4:=y0 pe (1:ℤ)
      ·obtain mov|mov|mov|mov|mov:=mov
       ·obtain zz6|zz6:=y0 pe (0:ℤ)
        ·linarith only[eu,pee,rn,zz6]
        ·linarith only[jR,bi,g0,ii,mov,y1,pee,so,y2,zz3,zz6]
       ·linarith only[eu,g0,mov,pee,y2,zz4]
       ·linarith only[jR,bi,eu,g0,ii,mov,y1,rn,wi,zl]
       ·linarith only[jR,bi,eu,g0,ii,mov,y1,rn,wi,zl]
       ·linarith only[eu,g0,mov,pee,y2,zz4]
      ·linarith only[jR,bi,g0,ii,lo,y1,pee,so,y2,zz3,zz4]
   ·obtain y4|y4:=y4
    ·obtain zl|zl:=zl
     ·linarith only[jR,bi,g0,ii,y1,rn,y4,wi,zl]
     ·linarith only[jR,bi,g0,ii,y1,so,y4,y2,zl]
    ·obtain z6|z6|z6:=z6
     ·linarith only[jR,bi,g0,ii,lo,y1,so,z6,y4,y2]
     ·linarith only[jR,bi,g0,ii,lo,y1,so,z6,y4]
     ·obtain zl|zl:=zl
      ·linarith only[jR,bi,g0,ii,iv,y1,y4,zl]
      ·linarith only[jR,bi,g0,ii,iv,y1,so,z6,zl]
 have gp:0<g:=by omega
 have upp:8*2<=g:=Int.le_of_dvd gp gg
 rcases ht with ⟨gr,HZ,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·suffices answer:0<=60*k+60*r-46*e-14*w-57*g+149*i-74*b-120*v+60*(2*D) by
   simp only[y8];linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(60*k+60*r-46*e-14*w-57*g+149*i-74*b-120*v+60*(2*D)):=by clear*-hn;omega
  have w3:v<=e:=by clear*-ii iv vn en ve;by_cases hv:v=1;{rw[hv,ve hv]};{omega}
  obtain fd|fd:=fd
  ·linarith only[jR,bi,eu,fd,ii,ki,lo,so,upp,w3]
  ·linarith only[jR,bi,eu,fd,gr,ii,lo,so,upp]
 ·have w9:v<=0\/2<=r:=by clear*-ii iv vn vr;by_cases hv:v=1;{exact Or.inr (vr hv)};{exact Or.inl (by omega)}
  have w3:v<=e:=by clear*-ii iv vn en ve;by_cases hv:v=1;{rw[hv,ve hv]};{omega}
  obtain⟨gd,gde⟩:=(show 2∣g-2*D from dvd_sub (dvd_trans (dvd_mul_left _ _) gg) dd)
  have M2:0<=2*D:=by have hlo:=ft.lo;rw[un] at hlo;clear*-hlo;omega
  let j5:=pe-1*gd
  have w5:2*j5=r-e-(g-2*D):=by dsimp only[j5];clear*-pee gde;omega
  suffices answer:0<=60*k+60*r-46*e-14*w-57*g+149*i-74*b-120*v+60*(2*D) by
   simp only[y8];linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(60*k+60*r-46*e-14*w-57*g+149*i-74*b-120*v+60*(2*D)):=by clear*-hn;omega
  obtain zz0|zz0:=y0 gd (2:ℤ)
  ·obtain zz1|zz1:=y0 i (1:ℤ)
   ·obtain w9|w9:=w9
    ·linarith only[jR,bi,eu,kn,lg,rn,so,upp,w9,zz1]
    ·linarith only[jR,bi,eu,iv,kn,lg,so,upp,w9,zz1]
   ·obtain zz2|zz2:=y0 b (1:ℤ)
    ·linarith only[jR,eu,iv,kn,lg,rn,so,upp,zz1,zz2]
    ·obtain zz3|zz3:=y0 k (0:ℤ)
     ·linarith only[iv,kn,rn,so,vn,zz2,zz3]
     ·linarith only[jR,bi,eu,gde,iv,kn,lg,upp,zz0,zz1,zz3]
  ·linarith only[jR,bi,eu,gde,iv,kn,lg,so,upp,vn,zz0]
 ·have z8:v<=0\/a=1:=by clear*-ii iv vn va;by_cases hv:v=1;{exact Or.inr (va hv)};{exact Or.inl (by omega)}
  have w3:v<=e:=by clear*-ii iv vn en ve;by_cases hv:v=1;{rw[hv,ve hv]};{omega}
  have y7:g=8*2\/16*2<=g:=by
   clear*-pge upp;omega
  have y6:0<=2*D\/k-r+w<=9*2\/11*2<=k-r+w:=by
   by_cases hd:0<=2*D; ·exact Or.inl hd
   obtain⟨u9,h9⟩:=(ng (by omega)).2;clear*-h9;omega
  suffices answer:0<=60*k+60*r-46*e-14*w-57*g+149*i-74*b-120*v+60*(2*D) by
   simp only[y8];linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(60*k+60*r-46*e-14*w-57*g+149*i-74*b-120*v+60*(2*D)):=by clear*-hn;omega
  obtain zz0|zz0:=y0 pe (6:ℤ)
  ·obtain y6|y6|y6:=y6
   ·linarith only[an,jR,bi,eu,so,y6,upp,vn,wm,wp,wv]
   ·linarith only[an,bn,eu,iv,pee,so,y6,upp,vn,wm,zz0]
   ·obtain zz2|zz2:=y0 e (1:ℤ)
    ·linarith only[an,iv,pee,upp,vn,wm,wv,zz0,zz2]
    ·obtain zz3|zz3:=y0 pe (5:ℤ)
     ·linarith only[an,eu,iv,pee,upp,vn,wm,wv,zz3]
     ·obtain y7|y7:=y7
      ·obtain z8|z8:=z8
       ·obtain zz6|zz6:=y0 a (1:ℤ)
        ·linarith only[jR,bi,y7,ii,lo,pee,y6,upp,z8,wm,zz2,zz3,zz6]
        ·obtain zz7|zz7:=y0 i (1:ℤ)
         ·linarith only[eu,pee,upp,wm,wp,zz0,zz6,zz7]
         ·obtain zz8|zz8:=y0 a (2:ℤ)
          ·linarith only[jR,bi,y7,lo,pee,y6,upp,z8,wm,zz2,zz3,zz7,zz8]
          ·linarith only[eu,iv,pee,upp,vn,wm,wp,zz0,zz8]
       ·obtain zz6|zz6:=y0 i (1:ℤ)
        ·linarith only[eu,pee,upp,z8,wm,wp,zz0,zz6]
        ·linarith only[jR,bi,y7,iv,lo,pee,y6,upp,z8,wm,zz2,zz3,zz6]
      ·linarith only[an,eu,y7,iv,pee,upp,vn,wm,wp,zz0]
  ·obtain y7|y7:=y7
   ·linarith only[an,jR,bi,eu,y7,ii,lo,pee,so,upp,wm,zz0]
   ·obtain zz2|zz2:=y0 k (21:ℤ)
    ·linarith only[an,jR,eu,y7,iv,lo,so,upp,vn,wm,zz2]
    ·obtain zz3|zz3:=y0 i (1:ℤ)
     ·obtain zz4|zz4:=y0 pe (11:ℤ)
      ·linarith only[an,eu,y7,pee,upp,wm,wp,zz3,zz4]
      ·obtain zz5|zz5:=y0 e (1:ℤ)
       ·linarith only[an,jR,bi,ii,lo,pee,so,upp,vn,wm,wv,zz4,zz5]
       ·obtain zz6|zz6:=y0 k (23:ℤ)
        ·linarith only[an,jR,bi,eu,lo,pee,so,upp,vn,wm,zz3,zz4,zz6]
        ·obtain zz7|zz7:=y0 w (46:ℤ)
         ·obtain z8|z8:=z8
          ·linarith only[an,jR,bi,eu,ii,lo,pee,upp,z8,wm,zz4,zz6,zz7]
          ·linarith only[jR,bi,eu,lo,so,upp,z8,wm,wp,wv,zz6,zz7]
         ·obtain zz8|zz8:=y0 k (24:ℤ)
          ·obtain zz9|zz9:=y0 pg (3:ℤ)
           ·linarith only[jR,bi,eu,lo,pge,so,upp,wp,zz3,zz7,zz9]
           ·linarith only[an,jR,eu,lo,pge,so,upp,vn,wm,zz3,zz8,zz9]
          ·obtain zz9|zz9:=y0 pe (12:ℤ)
           ·linarith only[an,jR,bi,eu,ii,lo,pee,upp,wm,wp,wv,zz8,zz9]
           ·obtain zz10|zz10:=y0 k (25:ℤ)
            ·linarith only[an,jR,bi,eu,lo,pee,so,upp,vn,wm,zz10,zz3,zz9]
            ·obtain z8|z8:=z8
             ·obtain zz12|zz12:=y0 w (50:ℤ)
              ·linarith only[an,jR,bi,eu,ii,lo,pee,upp,z8,wm,zz10,zz12,zz9]
              ·obtain zz13|zz13:=y0 k (26:ℤ)
               ·obtain zz14|zz14:=y0 pg (3:ℤ)
                ·linarith only[jR,bi,eu,lo,pge,so,upp,wp,zz12,zz14,zz3]
                ·linarith only[an,jR,eu,lo,pge,so,upp,vn,wm,zz13,zz14,zz3]
               ·linarith only[an,jR,bi,eu,lo,so,upp,wm,wp,wv,zz13,zz3]
             ·linarith only[jR,bi,eu,lo,so,upp,z8,wm,wp,wv,zz10,zz3]
     ·obtain zz4|zz4:=y0 pe (11:ℤ)
      ·linarith only[an,jR,bi,eu,y7,lo,pee,vn,wm,wv,zz2,zz3,zz4]
      ·obtain zz5|zz5:=y0 e (1:ℤ)
       ·linarith only[an,jR,bi,lo,pee,so,upp,vn,wm,wv,zz3,zz4,zz5]
       ·obtain zz6|zz6:=y0 k (22:ℤ)
        ·linarith only[an,jR,bi,eu,iv,lo,pee,so,upp,vn,wm,zz4,zz6]
        ·obtain zz7|zz7:=y0 b (1:ℤ)
         ·linarith only[an,jR,eu,lo,pee,so,upp,vn,wm,wv,zz3,zz4,zz7]
         ·obtain zz8|zz8:=y0 w (46:ℤ)
          ·linarith only[an,jR,bi,eu,iv,lo,pee,upp,wm,zz3,zz4,zz6,zz8]
          ·obtain zz9|zz9:=y0 k (23:ℤ)
           ·obtain zz10|zz10:=y0 pg (3:ℤ)
            ·linarith only[jR,bi,lo,pee,pge,so,upp,zz10,zz3,zz4,zz5,zz8]
            ·linarith only[an,jR,eu,iv,lo,pge,so,upp,vn,wm,zz10,zz9]
           ·obtain zz10|zz10:=y0 pe (12:ℤ)
            ·linarith only[an,jR,bi,eu,lo,pee,upp,vn,wm,wv,zz10,zz3,zz9]
            ·obtain zz11|zz11:=y0 k (25:ℤ)
             ·linarith only[an,jR,bi,eu,iv,lo,pee,so,upp,vn,wm,zz10,zz11]
             ·linarith only[an,jR,bi,eu,lo,so,upp,vn,wm,wv,zz11,zz3]
theorem ib8 {j l:ℕ} {i b v k r e w g a z u n D:ℤ}
  (ft:Frame j l i b v k r e w g a z u n D) (lj:l+3<=j) (hl:l=2)
  (node:g=0->(i=1\/v=1)->e=0) (sharp:g=0->r=1->w=1->k<=1) :
  0<=125*k+125*r-71*e-22*w-125*g+262*i-115*b-250*v+125*((2:ℤ)^l*D):=by
 have y8:(2:ℤ)^l=4:=by rw[hl];decide
 obtain⟨hp0,lo,gg,dd,tt,stp,ng⟩:=Q8 ft lj
 have cs:=ft.cases
 have an:=ft.an
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so₀⟩:=ft.st
 have so:4*v-3*i+b<=2*k-w:=so₀
 simp only[y8,cond_true] at lo gg dd tt stp ng cs
 have mov:0<=D\/k-r+w<=-3*4\/3*4<=k-r+w\/k-r+w=4\/k-r+w= -4:=by
  by_cases hd:0<=D
  ·exact Or.inl hd
  exact Or.inr (ng (by omega)).1
 have⟨pg,pge⟩:=gg
 obtain⟨pt,VP⟩:=tt
 have⟨pd,pde⟩:=dd
 obtain⟨pe,pee⟩:=Int.dvd_of_emod_eq_zero er
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have y2:0<=w \/ -w<=k:=by clear*-zero;omega
  have y4:v<=0\/2<=r/\w<=0:=by clear*-z3 ii iv;omega
  have z6:v<=0\/0<=w\/1-w<=k:=by clear*-z3 ii iv;omega
  have nd:=node g0
  have y1:i+v<=0\/e=0:=by clear*-nd ii vn iv;omega
  have sh:=sharp g0
  have y5:r<=0\/2<=r\/w<=0\/2<=w\/k<=1:=by clear*-sh;omega
  have gp:¬0<g:=by clear*-g0;omega
  suffices answer:0<=125*k+125*r-71*e-22*w-125*g+262*i-115*b-250*v+125*(4*D) by
   simp only[y8];linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(125*k+125*r-71*e-22*w-125*g+262*i-115*b-250*v+125*(4*D)):=by clear*-hn;omega
  obtain y2|y2:=y2
  ·obtain y1|y1:=y1
   ·obtain mov|mov|mov|mov|mov:=mov
    ·obtain zz3|zz3:=y0 pe (0:ℤ)
     ·linarith only[eu,pee,rn,zz3]
     ·linarith only[jR,bi,g0,ii,mov,pee,rn,so,y2,zz3]
    ·linarith only[jR,bi,eu,g0,ki,lo,mov,y1,so,y2]
    ·linarith only[jR,bi,eu,g0,ii,lo,mov,y1,rn,wi]
    ·obtain zz3|zz3:=y0 pe (0:ℤ)
     ·linarith only[eu,pee,rn,zz3]
     ·linarith only[jR,bi,g0,ii,lo,mov,y1,pee,rn,wi,zz3]
    ·obtain zz3|zz3:=y0 pe (2:ℤ)
     ·linarith only[eu,g0,ki,mov,y1,pee,vn,y2,zz3]
     ·linarith only[jR,bi,g0,ki,lo,mov,y1,pee,so,y2,zz3]
   ·obtain zl|zl:=zl
    ·obtain y4|y4:=y4
     ·linarith only[jR,bi,g0,y1,rn,y4,wi,zl]
     ·linarith only[jR,bi,g0,ii,iv,y1,y4,zl]
    ·obtain y4|y4:=y4
     ·obtain zz4|zz4:=y0 b (1:ℤ)
      ·linarith only[jR,g0,ki,y1,so,y4,y2,zl,zz4]
      ·obtain zz5|zz5:=y0 pe (2:ℤ)
       ·obtain mov|mov|mov|mov|mov:=mov
        ·linarith only[jR,bi,g0,mov,y1,rn,so,y2,zz4]
        ·linarith only[jR,bi,g0,iv,ki,lo,mov,y1,pee,y2,zz5]
        ·linarith only[jR,bi,g0,mov,y1,rn,y4,wi,zl]
        ·linarith only[jR,bi,g0,mov,y1,rn,y4,wi,zl]
        ·linarith only[g0,iv,ki,mov,y1,pee,vn,y2,zz5]
       ·linarith only[jR,bi,en,g0,lo,pee,so,y2,zz4,zz5]
     ·obtain zz4|zz4:=y0 v (1:ℤ)
      ·obtain zz5|zz5:=y0 i (1:ℤ)
       ·linarith only[jR,bi,g0,ki,y1,so,y2,zl,zz5]
       ·obtain zz6|zz6:=y0 pe (2:ℤ)
        ·obtain mov|mov|mov|mov|mov:=mov
         ·linarith only[jR,bi,g0,mov,y1,so,y4,y2,zz5]
         ·linarith only[jR,bi,g0,iv,ki,lo,mov,y1,pee,y2,zz6]
         ·linarith only[jR,bi,g0,mov,y1,so,y4,zl,zz4,zz5]
         ·linarith only[jR,bi,g0,mov,y1,so,y4,zl,zz4,zz5]
         ·linarith only[g0,iv,ki,mov,y1,pee,vn,y2,zz6]
        ·linarith only[jR,bi,en,g0,lo,pee,so,y2,zz5,zz6]
      ·linarith only[jR,bn,g0,iv,y1,so,y2,zl,zz4]
  ·obtain y1|y1:=y1
   ·obtain zl|zl:=zl
    ·obtain zz3|zz3:=y0 e (1:ℤ)
     ·linarith only[jR,bi,g0,ii,y1,rn,wi,zl,zz3]
     ·obtain zz4|zz4:=y0 pe (0:ℤ)
      ·linarith only[eu,pee,rn,zz4]
      ·linarith only[jR,bi,g0,ii,y1,pee,wi,zl,zz3,zz4]
    ·obtain zz3|zz3:=y0 e (1:ℤ)
     ·linarith only[jR,bi,g0,ii,y1,so,y2,zl,zz3]
     ·obtain zz4|zz4:=y0 pe (2:ℤ)
      ·obtain mov|mov|mov|mov|mov:=mov
       ·obtain zz6|zz6:=y0 pe (0:ℤ)
        ·linarith only[eu,pee,rn,zz6]
        ·linarith only[jR,bi,g0,ii,mov,y1,pee,so,y2,zz3,zz6]
       ·linarith only[eu,g0,mov,pee,y2,zz4]
       ·linarith only[jR,bi,eu,g0,ii,mov,y1,rn,wi,zl]
       ·linarith only[jR,bi,eu,g0,ii,mov,y1,rn,wi,zl]
       ·linarith only[eu,g0,mov,pee,y2,zz4]
      ·linarith only[jR,bi,g0,ii,lo,y1,pee,so,y2,zz3,zz4]
   ·obtain zl|zl:=zl
    ·obtain y4|y4:=y4
     ·linarith only[jR,bi,g0,y1,rn,y4,wi,zl]
     ·linarith only[jR,bi,g0,ii,iv,y1,y4,zl]
    ·obtain z6|z6|z6:=z6
     ·linarith only[jR,bi,g0,ii,y1,so,z6,y2,zl]
     ·linarith only[jR,bi,g0,ki,y1,so,z6,y2,zl]
     ·linarith only[jR,bi,g0,ii,iv,y1,so,z6,zl]
 have gp:0<g:=by omega
 have upp:8*4<=g:=Int.le_of_dvd gp gg
 rcases ht with ⟨gr,HZ,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·suffices answer:0<=125*k+125*r-71*e-22*w-125*g+262*i-115*b-250*v+125*(4*D) by
   simp only[y8];linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(125*k+125*r-71*e-22*w-125*g+262*i-115*b-250*v+125*(4*D)):=by clear*-hn;omega
  have w3:v<=e:=by clear*-ii iv vn en ve;by_cases hv:v=1;{rw[hv,ve hv]};{omega}
  obtain fd|fd:=fd
  ·linarith only[jR,bi,eu,fd,ii,ki,lo,so,upp,w3]
  ·linarith only[jR,bi,eu,fd,gr,ii,lo,so,upp]
 ·have w9:v<=0\/2<=r:=by clear*-ii iv vn vr;by_cases hv:v=1;{exact Or.inr (vr hv)};{exact Or.inl (by omega)}
  have w3:v<=e:=by clear*-ii iv vn en ve;by_cases hv:v=1;{rw[hv,ve hv]};{omega}
  obtain⟨gd,gde⟩:=(show 4∣g-4*D from dvd_sub (dvd_trans (dvd_mul_left _ _) gg) dd)
  have M2:0<=4*D:=by have hlo:=ft.lo;rw[un] at hlo;clear*-hlo;omega
  let j5:=pe-2*gd
  have w5:2*j5=r-e-(g-4*D):=by dsimp only[j5];clear*-pee gde;omega
  suffices answer:0<=125*k+125*r-71*e-22*w-125*g+262*i-115*b-250*v+125*(4*D) by
   simp only[y8];linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(125*k+125*r-71*e-22*w-125*g+262*i-115*b-250*v+125*(4*D)):=by clear*-hn;omega
  obtain zz0|zz0:=y0 gd (2:ℤ)
  ·obtain zz1|zz1:=y0 j5 (0:ℤ)
   ·obtain zz2|zz2:=y0 gd (1:ℤ)
    ·linarith only[w5,eu,gde,rn,zz1,zz2]
    ·obtain zz3|zz3:=y0 b (1:ℤ)
     ·linarith only[jR,w5,eu,gde,iv,kn,lg,so,zz1,zz2,zz3]
     ·obtain zz4|zz4:=y0 k (1:ℤ)
      ·linarith only[gde,iv,kn,lg,so,vn,zz2,zz3,zz4]
      ·linarith only[jR,bi,eu,gde,iv,kn,lg,zz0,zz3,zz4]
   ·linarith only[jR,bi,w5,ii,kn,rn,so,w3,zz1]
  ·linarith only[jR,bi,eu,gde,iv,kn,lg,so,vn,zz0]
 ·have z8:v<=0\/a=1:=by clear*-ii iv vn va;by_cases hv:v=1;{exact Or.inr (va hv)};{exact Or.inl (by omega)}
  have w3:v<=e:=by clear*-ii iv vn en ve;by_cases hv:v=1;{rw[hv,ve hv]};{omega}
  have y7:g=8*4\/16*4<=g:=by
   clear*-pge upp;omega
  have y6:0<=4*D\/k-r+w<=9*4\/11*4<=k-r+w:=by
   by_cases hd:0<=4*D; ·exact Or.inl hd
   obtain⟨u9,h9⟩:=(ng (by omega)).2;clear*-h9;omega
  suffices answer:0<=125*k+125*r-71*e-22*w-125*g+262*i-115*b-250*v+125*(4*D) by
   simp only[y8];linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(125*k+125*r-71*e-22*w-125*g+262*i-115*b-250*v+125*(4*D)):=by clear*-hn;omega
  obtain y6|y6|y6:=y6
  ·linarith only[an,jR,bi,eu,iv,so,y6,upp,vn,wm,wp]
  ·linarith only[an,jR,bi,eu,iv,lo,so,y6,upp,vn,wm]
  ·obtain y7|y7:=y7
   ·obtain zz2|zz2:=y0 e (1:ℤ)
    ·linarith only[jR,bi,y7,lo,y6,upp,vn,wp,wv,zz2]
    ·obtain zz3|zz3:=y0 a (1:ℤ)
     ·obtain zz4|zz4:=y0 i (1:ℤ)
      ·obtain zz5|zz5:=y0 pe (11:ℤ)
       ·linarith only[an,eu,pee,upp,wm,wp,zz4,zz5]
       ·linarith only[jR,bi,y7,ii,lo,pee,y6,upp,wm,wv,zz2,zz3,zz5]
      ·linarith only[jR,bi,eu,y7,lo,y6,upp,vn,wm,wv,zz3,zz4]
     ·obtain zz4|zz4:=y0 pe (11:ℤ)
      ·linarith only[eu,iv,pee,upp,vn,wm,wp,zz3,zz4]
      ·linarith only[jR,bi,y7,lo,pee,y6,upp,wp,wv,zz2,zz4]
   ·linarith only[an,jR,bi,eu,y7,iv,lo,so,upp,vn,wm,wp]
def caR:Kc:=⟨40,40,-80,-7,-40,142,0,40,0⟩
theorem ia1 {j l:ℕ} (lj:l+3<=j) (hl:l=2):caR.Tt j l:=by
 refine⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have y8:(2:ℤ)^l=4:=by rw[hl];decide
 obtain⟨hp0,lo,gg,dd,tt,stp,ng⟩:=Q8 ft lj
 have cs:=ft.cases
 have an:=ft.an
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so₀⟩:=ft.st
 have so:4*v-3*i<=2*k-w:=by clear*-so₀ bn;omega
 simp only[y8,cond_true] at lo gg dd tt stp ng cs
 have mov:0<=D\/k-r+w<=-3*4\/3*4<=k-r+w\/k-r+w=4\/k-r+w= -4:=by
  by_cases hd:0<=D
  ·exact Or.inl hd
  exact Or.inr (ng (by omega)).1
 have⟨pg,pge⟩:=gg
 obtain⟨pt,VP⟩:=tt
 have⟨pd,pde⟩:=dd
 obtain⟨pe,pee⟩:=Int.dvd_of_emod_eq_zero er
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have y2:0<=w \/ -w<=k:=by clear*-zero;omega
  have y4:v<=0\/2<=r/\w<=0:=by clear*-z3 ii iv;omega
  have z6:v<=0\/0<=w\/1-w<=k:=by clear*-z3 ii iv;omega
  have nd:=node g0
  have y1:i+v<=0\/e=0:=by clear*-nd ii vn iv;omega
  have sh:=sharp g0
  have y5:r<=0\/2<=r\/w<=0\/2<=w\/k<=1:=by clear*-sh;omega
  have gp:¬0<g:=by clear*-g0;omega
  suffices answer:0<=40*k+40*r-80*e-7*w-40*g+142*i+40*(4*D) by
   simp only[Kc.value,caR,y8,if_neg gp];linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(40*k+40*r-80*e-7*w-40*g+142*i+40*(4*D)):=by clear*-hn;omega
  obtain y2|y2:=y2
  ·obtain mov|mov|mov|mov|mov:=mov
   ·obtain zz2|zz2:=y0 pe (0:ℤ)
    ·linarith only[eu,pee,rn,zz2]
    ·obtain zz3|zz3:=y0 pt (0:ℤ)
     ·linarith only[jR,eu,g0,ii,ki,mov,VP,y2,zz3]
     ·obtain zz4|zz4:=y0 w (1:ℤ)
      ·linarith only[jR,g0,ii,mov,pee,VP,zz2,zz3,zz4]
      ·obtain zz5|zz5:=y0 pt (1:ℤ)
       ·obtain zz6|zz6:=y0 e (1:ℤ)
        ·linarith only[jR,g0,ii,mov,so,vn,wi,zz4,zz6]
        ·obtain zz7|zz7:=y0 pe (1:ℤ)
         ·linarith only[jR,eu,g0,mov,pee,VP,so,vn,zz4,zz5,zz7]
         ·linarith only[jR,eu,g0,ii,mov,pee,VP,so,vn,zz3,zz7]
       ·linarith only[jR,eu,g0,ii,mov,VP,wi,zz4,zz5]
   ·linarith only[jR,eu,g0,ii,ki,lo,mov,y2]
   ·linarith only[jR,eu,g0,ii,lo,mov,rn,wi]
   ·obtain zz2|zz2:=y0 pe (0:ℤ)
    ·linarith only[eu,pee,rn,zz2]
    ·obtain y5|y5|y5|y5|y5:=y5
     ·linarith only[jR,g0,ii,lo,mov,pee,y5,wi,zz2]
     ·obtain zz4|zz4:=y0 pe (1:ℤ)
      ·linarith only[eu,pee,y5,zz4]
      ·linarith only[jR,eu,g0,ii,lo,mov,pee,wi,zz4]
     ·linarith only[jR,g0,ii,lo,mov,pee,y5,zz2]
     ·obtain zz4|zz4:=y0 pe (1:ℤ)
      ·linarith only[jR,eu,g0,lo,mov,pee,y5,wi,zz4]
      ·linarith only[jR,eu,g0,ii,lo,mov,pee,wi,zz4]
     ·linarith only[jR,eu,g0,lo,mov,pee,y5,wi,zz2]
   ·obtain zz2|zz2:=y0 pe (2:ℤ)
    ·obtain y1|y1:=y1
     ·linarith only[eu,g0,ki,mov,y1,pee,vn,y2,zz2]
     ·linarith only[jR,g0,ki,lo,mov,y1,pee,y2,zz2]
    ·obtain zz3|zz3:=y0 e (1:ℤ)
     ·linarith only[jR,g0,ii,ki,lo,mov,y2,zz3]
     ·obtain zz4|zz4:=y0 w (1:ℤ)
      ·linarith only[jR,g0,ii,lo,mov,pee,zz2,zz4]
      ·obtain zz5|zz5:=y0 pe (3:ℤ)
       ·linarith only[jR,eu,g0,lo,mov,pee,so,vn,zz4,zz5]
       ·linarith only[jR,eu,g0,ii,lo,mov,pee,so,vn,zz5]
  ·obtain mov|mov|mov|mov|mov:=mov
   ·obtain zz2|zz2:=y0 pe (0:ℤ)
    ·linarith only[eu,pee,rn,zz2]
    ·obtain zz3|zz3:=y0 pt (0:ℤ)
     ·linarith only[jR,eu,g0,ii,ki,mov,VP,y2,zz3]
     ·obtain zz4|zz4:=y0 w (1:ℤ)
      ·linarith only[jR,g0,ii,mov,pee,VP,zz2,zz3,zz4]
      ·obtain zz5|zz5:=y0 pt (1:ℤ)
       ·obtain zz6|zz6:=y0 e (1:ℤ)
        ·linarith only[jR,g0,ii,mov,so,vn,wi,zz4,zz6]
        ·obtain zz7|zz7:=y0 pe (1:ℤ)
         ·linarith only[jR,eu,g0,mov,pee,VP,so,vn,zz4,zz5,zz7]
         ·linarith only[jR,eu,g0,ii,mov,pee,VP,so,vn,zz3,zz7]
       ·linarith only[jR,eu,g0,ii,mov,VP,wi,zz4,zz5]
   ·linarith only[jR,eu,g0,ii,ki,lo,mov,y2]
   ·linarith only[jR,eu,g0,ii,lo,mov,rn,wi]
   ·obtain zz2|zz2:=y0 pe (0:ℤ)
    ·linarith only[eu,pee,rn,zz2]
    ·obtain y5|y5|y5|y5|y5:=y5
     ·linarith only[jR,g0,ii,lo,mov,pee,y5,wi,zz2]
     ·obtain zz4|zz4:=y0 pe (1:ℤ)
      ·linarith only[eu,pee,y5,zz4]
      ·linarith only[jR,eu,g0,ii,lo,mov,pee,wi,zz4]
     ·linarith only[jR,g0,ii,lo,mov,pee,y5,zz2]
     ·obtain zz4|zz4:=y0 pe (1:ℤ)
      ·linarith only[jR,eu,g0,lo,mov,pee,y5,wi,zz4]
      ·linarith only[jR,eu,g0,ii,lo,mov,pee,wi,zz4]
     ·linarith only[jR,eu,g0,lo,mov,pee,y5,wi,zz2]
   ·obtain zz2|zz2:=y0 pe (2:ℤ)
    ·linarith only[eu,g0,mov,pee,y2,zz2]
    ·obtain zz3|zz3:=y0 e (1:ℤ)
     ·linarith only[jR,g0,ii,ki,lo,mov,y2,zz3]
     ·obtain zz4|zz4:=y0 w (1:ℤ)
      ·linarith only[jR,g0,ii,lo,mov,pee,zz2,zz4]
      ·obtain zz5|zz5:=y0 pe (3:ℤ)
       ·linarith only[jR,eu,g0,lo,mov,pee,so,vn,zz4,zz5]
       ·linarith only[jR,eu,g0,ii,lo,mov,pee,so,vn,zz5]
 have gp:0<g:=by omega
 have upp:8*4<=g:=Int.le_of_dvd gp gg
 rcases ht with ⟨gr,HZ,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·suffices answer:0<=40*k+40*r-80*e-7*w-40*g+142*i+40*(4*D) by
   simp only[Kc.value,caR,y8,if_pos gp];linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(40*k+40*r-80*e-7*w-40*g+142*i+40*(4*D)):=by clear*-hn;omega
  have w3:v<=e:=by clear*-ii iv vn en ve;by_cases hv:v=1;{rw[hv,ve hv]};{omega}
  obtain fd|fd:=fd
  ·linarith only[jR,eu,fd,ii,ki,lo,so,upp,vn]
  ·linarith only[jR,eu,fd,gr,ii,lo,so,upp,vn]
 ·have w9:v<=0\/2<=r:=by clear*-ii iv vn vr;by_cases hv:v=1;{exact Or.inr (vr hv)};{exact Or.inl (by omega)}
  have w3:v<=e:=by clear*-ii iv vn en ve;by_cases hv:v=1;{rw[hv,ve hv]};{omega}
  obtain⟨gd,gde⟩:=(show 4∣g-4*D from dvd_sub (dvd_trans (dvd_mul_left _ _) gg) dd)
  have M2:0<=4*D:=by have hlo:=ft.lo;rw[un] at hlo;clear*-hlo;omega
  let j5:=pe-2*gd
  have w5:2*j5=r-e-(g-4*D):=by dsimp only[j5];clear*-pee gde;omega
  suffices answer:0<=40*k+40*r-80*e-7*w-40*g+142*i+40*(4*D) by
   simp only[Kc.value,caR,y8,if_pos gp];linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(40*k+40*r-80*e-7*w-40*g+142*i+40*(4*D)):=by clear*-hn;omega
  obtain zz0|zz0:=y0 j5 (0:ℤ)
  ·obtain zz1|zz1:=y0 gd (1:ℤ)
   ·linarith only[w5,eu,gde,rn,zz0,zz1]
   ·linarith only[jR,w5,eu,gde,kn,lg,so,vn,zz0,zz1]
  ·obtain zz1|zz1:=y0 gd (1:ℤ)
   ·obtain zz2|zz2:=y0 e (1:ℤ)
    ·linarith only[jR,ii,ki,lg,so,vn,zz2]
    ·obtain zz3|zz3:=y0 k (1:ℤ)
     ·obtain zz4|zz4:=y0 i (1:ℤ)
      ·obtain zz5|zz5:=y0 gd (0:ℤ)
       ·linarith only[jR,eu,gde,ii,ki,kn,rn,zz5]
       ·linarith only[w5,gde,kn,so,vn,zz0,zz2,zz3,zz4,zz5]
      ·linarith only[jR,w5,eu,ki,so,vn,zz0,zz4]
     ·linarith only[jR,w5,eu,gde,ii,kn,zz0,zz1,zz3]
   ·linarith only[jR,w5,eu,gde,ii,kn,so,vn,zz0,zz1]
 ·have z8:v<=0\/a=1:=by clear*-ii iv vn va;by_cases hv:v=1;{exact Or.inr (va hv)};{exact Or.inl (by omega)}
  have w3:v<=e:=by clear*-ii iv vn en ve;by_cases hv:v=1;{rw[hv,ve hv]};{omega}
  have y7:g=8*4\/16*4<=g:=by
   clear*-pge upp;omega
  have y6:0<=4*D\/k-r+w<=9*4\/11*4<=k-r+w:=by
   by_cases hd:0<=4*D; ·exact Or.inl hd
   obtain⟨u9,h9⟩:=(ng (by omega)).2;clear*-h9;omega
  suffices answer:0<=40*k+40*r-80*e-7*w-40*g+142*i+40*(4*D) by
   simp only[Kc.value,caR,y8,if_pos gp];linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(40*k+40*r-80*e-7*w-40*g+142*i+40*(4*D)):=by clear*-hn;omega
  obtain y6|y6|y6:=y6
  ·linarith only[an,jR,eu,ii,so,y6,upp,vn,wm,wp]
  ·obtain zz1|zz1:=y0 e (1:ℤ)
   ·linarith only[an,jR,ii,lo,so,y6,upp,vn,wm,zz1]
   ·obtain zz2|zz2:=y0 i (1:ℤ)
    ·obtain zz3|zz3:=y0 pe (13:ℤ)
     ·obtain zz4|zz4:=y0 pe (12:ℤ)
      ·linarith only[an,eu,pee,so,y6,upp,vn,wm,zz2,zz4]
      ·obtain y7|y7:=y7
       ·obtain zz6|zz6:=y0 k (20:ℤ)
        ·linarith only[an,eu,pee,so,upp,vn,wm,zz2,zz3,zz6]
        ·linarith only[jR,eu,y7,ii,lo,pee,so,upp,vn,zz4,zz6]
       ·linarith only[an,eu,y7,pee,so,y6,upp,vn,wm,zz2,zz3]
     ·linarith only[an,jR,eu,ii,lo,pee,so,y6,upp,vn,wm,zz3]
    ·linarith only[an,jR,eu,lo,so,y6,upp,vn,wm,zz2]
  ·obtain zz1|zz1:=y0 e (1:ℤ)
   ·obtain y7|y7:=y7
    ·linarith only[jR,y7,ii,lo,y6,upp,vn,wp,wv,zz1]
    ·linarith only[an,jR,y7,ii,lo,so,upp,vn,wm,wp,zz1]
   ·obtain zz2|zz2:=y0 pe (11:ℤ)
    ·linarith only[an,jR,eu,lo,pee,y6,upp,vn,wm,wv,zz2]
    ·obtain y7|y7:=y7
     ·linarith only[jR,eu,y7,ii,lo,pee,y6,upp,wp,zz2]
     ·linarith only[an,jR,eu,y7,ii,lo,so,upp,vn,wm,wp]
theorem ib9 {j l:ℕ} {i b v k r e w g a z u n D:ℤ}
  (ft:Frame j l i b v k r e w g a z u n D) (lj:l+3<=j) (hl:l=4)
  (node:g=0->(i=1\/v=1)->e=0) (sharp:g=0->r=1->w=1->k<=1) :
  0<=20*k+18*r-38*e-4*w-18*g+111*i-111*b+18*((2:ℤ)^l*D)+51*(if 0<g then e else 0):=by
 have y8:(2:ℤ)^l=16:=by rw[hl];decide
 obtain⟨hp0,lo,gg,dd,tt,stp,ng⟩:=Q8 ft lj
 have cs:=ft.cases
 have an:=ft.an
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so₀⟩:=ft.st
 have so:4*v-3*i+b<=2*k-w:=so₀
 simp only[y8,cond_true] at lo gg dd tt stp ng cs
 have mov:0<=D\/k-r+w<=-3*16\/3*16<=k-r+w\/k-r+w=16\/k-r+w= -16:=by
  by_cases hd:0<=D
  ·exact Or.inl hd
  exact Or.inr (ng (by omega)).1
 have⟨pg,pge⟩:=gg
 obtain⟨pt,VP⟩:=tt
 have⟨pd,pde⟩:=dd
 obtain⟨pe,pee⟩:=Int.dvd_of_emod_eq_zero er
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have y2:0<=w \/ -w<=k:=by clear*-zero;omega
  have y4:v<=0\/2<=r/\w<=0:=by clear*-z3 ii iv;omega
  have z6:v<=0\/0<=w\/1-w<=k:=by clear*-z3 ii iv;omega
  have nd:=node g0
  have y1:i+v<=0\/e=0:=by clear*-nd ii vn iv;omega
  have sh:=sharp g0
  have y5:r<=0\/2<=r\/w<=0\/2<=w\/k<=1:=by clear*-sh;omega
  have gp:¬0<g:=by clear*-g0;omega
  suffices answer:0<=20*k+18*r-38*e-4*w-18*g+111*i-111*b+18*(16*D) by
   simp only[y8,if_neg gp];linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(20*k+18*r-38*e-4*w-18*g+111*i-111*b+18*(16*D)):=by clear*-hn;omega
  obtain y2|y2:=y2
  ·obtain mov|mov|mov|mov|mov:=mov
   ·obtain zz2|zz2:=y0 pe (0:ℤ)
    ·linarith only[eu,pee,rn,zz2]
    ·obtain zz3|zz3:=y0 pt (0:ℤ)
     ·linarith only[jR,bi,eu,g0,iv,ki,mov,VP,vn,y2,zz3]
     ·obtain zz4|zz4:=y0 w (1:ℤ)
      ·linarith only[jR,bi,g0,mov,pee,VP,zz2,zz3,zz4]
      ·obtain zz5|zz5:=y0 pt (1:ℤ)
       ·obtain zz6|zz6:=y0 e (1:ℤ)
        ·obtain zz7|zz7:=y0 i (1:ℤ)
         ·linarith only[jR,bi,g0,mov,so,vn,wi,zz4,zz6,zz7]
         ·obtain zz8|zz8:=y0 b (1:ℤ)
          ·linarith only[jR,g0,ki,mov,rn,wi,zz6,zz7,zz8]
          ·obtain zz9|zz9:=y0 pe (1:ℤ)
           ·linarith only[iv,pee,VP,so,vn,zz4,zz5,zz6,zz8,zz9]
           ·linarith only[jR,bi,g0,iv,mov,pee,VP,so,vn,zz3,zz6,zz9]
        ·obtain zz7|zz7:=y0 pe (1:ℤ)
         ·obtain y1|y1:=y1
          ·linarith only[bn,eu,y1,pee,VP,so,vn,zz4,zz5,zz7]
          ·linarith only[y1,zz6]
         ·linarith only[jR,bi,eu,g0,iv,mov,pee,VP,so,vn,zz3,zz7]
       ·linarith only[jR,bi,eu,g0,iv,mov,pee,VP,vn,wi,zz2,zz5]
   ·linarith only[jR,bi,eu,g0,iv,ki,lo,mov,vn,y2]
   ·linarith only[jR,bi,eu,g0,iv,lo,mov,rn,vn,wi]
   ·obtain zz2|zz2:=y0 pe (0:ℤ)
    ·linarith only[eu,pee,rn,zz2]
    ·obtain y1|y1:=y1
     ·linarith only[jR,bi,eu,g0,lo,mov,y1,pee,vn,wi,zz2]
     ·linarith only[jR,bi,g0,iv,lo,mov,y1,rn,vn,wi]
   ·obtain zz2|zz2:=y0 pe (8:ℤ)
    ·obtain y1|y1:=y1
     ·linarith only[eu,g0,ki,mov,y1,pee,vn,y2,zz2]
     ·linarith only[g0,iv,ki,mov,y1,pee,vn,y2,zz2]
    ·obtain zz3|zz3:=y0 e (1:ℤ)
     ·obtain zz4|zz4:=y0 i (1:ℤ)
      ·linarith only[jR,bi,g0,ki,lo,mov,pee,zz2,zz3,zz4]
      ·obtain zz5|zz5:=y0 b (1:ℤ)
       ·linarith only[jR,g0,ki,lo,mov,pee,zz2,zz3,zz4,zz5]
       ·obtain zz6|zz6:=y0 w (1:ℤ)
        ·linarith only[jR,bi,g0,lo,mov,pee,zz2,zz6]
        ·obtain zz7|zz7:=y0 pe (9:ℤ)
         ·linarith only[g0,iv,mov,pee,so,vn,zz3,zz5,zz6,zz7]
         ·linarith only[jR,bi,g0,iv,lo,mov,pee,so,vn,zz3,zz7]
     ·obtain zz4|zz4:=y0 w (1:ℤ)
      ·linarith only[jR,bi,g0,lo,mov,pee,zz2,zz4]
      ·obtain zz5|zz5:=y0 pe (9:ℤ)
       ·obtain y1|y1:=y1
        ·linarith only[bn,eu,g0,mov,y1,pee,so,vn,zz4,zz5]
        ·linarith only[y1,zz3]
       ·linarith only[jR,bi,eu,g0,iv,lo,mov,pee,so,vn,zz5]
  ·obtain mov|mov|mov|mov|mov:=mov
   ·obtain zz2|zz2:=y0 pe (0:ℤ)
    ·linarith only[eu,pee,rn,zz2]
    ·obtain zz3|zz3:=y0 pt (0:ℤ)
     ·linarith only[jR,bi,eu,g0,iv,mov,VP,so,vn,y2,zz3]
     ·obtain zz4|zz4:=y0 w (1:ℤ)
      ·linarith only[jR,bi,g0,mov,pee,VP,zz2,zz3,zz4]
      ·obtain zz5|zz5:=y0 pt (1:ℤ)
       ·obtain zz6|zz6:=y0 e (1:ℤ)
        ·obtain zz7|zz7:=y0 i (1:ℤ)
         ·linarith only[jR,bi,g0,mov,so,vn,wi,zz4,zz6,zz7]
         ·obtain zz8|zz8:=y0 b (1:ℤ)
          ·linarith only[jR,g0,ki,mov,wi,y2,zz6,zz7,zz8]
          ·obtain zz9|zz9:=y0 pe (1:ℤ)
           ·linarith only[iv,pee,VP,so,vn,zz4,zz5,zz6,zz8,zz9]
           ·linarith only[jR,bi,g0,iv,mov,pee,VP,so,vn,zz3,zz6,zz9]
        ·obtain zz7|zz7:=y0 pe (1:ℤ)
         ·obtain y1|y1:=y1
          ·linarith only[bn,eu,y1,pee,VP,so,vn,zz4,zz5,zz7]
          ·linarith only[y1,zz6]
         ·linarith only[jR,bi,eu,g0,iv,mov,pee,VP,so,vn,zz3,zz7]
       ·linarith only[jR,bi,eu,g0,iv,mov,pee,VP,vn,wi,zz2,zz5]
   ·linarith only[jR,bi,eu,g0,iv,lo,mov,so,vn,y2]
   ·linarith only[jR,bi,eu,g0,iv,lo,mov,rn,vn,wi]
   ·obtain zz2|zz2:=y0 pe (0:ℤ)
    ·linarith only[eu,pee,rn,zz2]
    ·obtain y1|y1:=y1
     ·linarith only[jR,bi,eu,g0,lo,mov,y1,pee,vn,wi,zz2]
     ·linarith only[jR,bi,g0,iv,lo,mov,y1,rn,vn,wi]
   ·obtain zz2|zz2:=y0 pe (8:ℤ)
    ·linarith only[eu,g0,mov,pee,y2,zz2]
    ·obtain zz3|zz3:=y0 e (1:ℤ)
     ·obtain zz4|zz4:=y0 i (1:ℤ)
      ·linarith only[jR,bi,g0,ki,lo,mov,y2,zz3,zz4]
      ·obtain zz5|zz5:=y0 b (1:ℤ)
       ·linarith only[jR,g0,ki,lo,mov,y2,zz3,zz4,zz5]
       ·obtain zz6|zz6:=y0 w (1:ℤ)
        ·linarith only[jR,bi,g0,lo,mov,y2,zz3,zz6]
        ·obtain zz7|zz7:=y0 pe (9:ℤ)
         ·linarith only[g0,iv,mov,pee,so,vn,zz3,zz5,zz6,zz7]
         ·linarith only[jR,bi,g0,iv,lo,mov,pee,so,vn,zz3,zz7]
     ·obtain zz4|zz4:=y0 w (1:ℤ)
      ·linarith only[jR,bi,g0,lo,mov,pee,zz2,zz4]
      ·obtain zz5|zz5:=y0 pe (9:ℤ)
       ·obtain y1|y1:=y1
        ·linarith only[bn,eu,g0,mov,y1,pee,so,vn,zz4,zz5]
        ·linarith only[y1,zz3]
       ·linarith only[jR,bi,eu,g0,iv,lo,mov,pee,so,vn,zz5]
 have gp:0<g:=by omega
 have upp:8*16<=g:=Int.le_of_dvd gp gg
 rcases ht with ⟨gr,HZ,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·suffices answer:0<=20*k+18*r+13*e-4*w-18*g+111*i-111*b+18*(16*D) by
   simp only[y8,if_pos gp];linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(20*k+18*r+13*e-4*w-18*g+111*i-111*b+18*(16*D)):=by clear*-hn;omega
  have w3:v<=e:=by clear*-ii iv vn en ve;by_cases hv:v=1;{rw[hv,ve hv]};{omega}
  obtain fd|fd:=fd
  ·linarith only[jR,bi,en,fd,iv,ki,lo,so,upp,vn]
  ·linarith only[jR,bi,en,fd,gr,iv,lo,so,upp,vn]
 ·have w9:v<=0\/2<=r:=by clear*-ii iv vn vr;by_cases hv:v=1;{exact Or.inr (vr hv)};{exact Or.inl (by omega)}
  have w3:v<=e:=by clear*-ii iv vn en ve;by_cases hv:v=1;{rw[hv,ve hv]};{omega}
  obtain⟨gd,gde⟩:=(show 16∣g-16*D from dvd_sub (dvd_trans (dvd_mul_left _ _) gg) dd)
  have M2:0<=16*D:=by have hlo:=ft.lo;rw[un] at hlo;clear*-hlo;omega
  let j5:=pe-8*gd
  have w5:2*j5=r-e-(g-16*D):=by dsimp only[j5];clear*-pee gde;omega
  suffices answer:0<=20*k+18*r+13*e-4*w-18*g+111*i-111*b+18*(16*D) by
   simp only[y8,if_pos gp];linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(20*k+18*r+13*e-4*w-18*g+111*i-111*b+18*(16*D)):=by clear*-hn;omega
  obtain zz0|zz0:=y0 i (1:ℤ)
  ·linarith only[jR,bi,en,ki,lg,so,vn,zz0]
  ·obtain zz1|zz1:=y0 b (1:ℤ)
   ·linarith only[jR,en,ki,lg,so,vn,zz0,zz1]
   ·obtain zz2|zz2:=y0 j5 (0:ℤ)
    ·obtain zz3|zz3:=y0 gd (1:ℤ)
     ·linarith only[w5,eu,gde,rn,zz2,zz3]
     ·linarith only[jR,bi,w5,gde,iv,kn,lg,so,vn,zz2,zz3]
    ·obtain zz3|zz3:=y0 k (0:ℤ)
     ·linarith only[iv,kn,rn,so,vn,zz1,zz3]
     ·obtain zz4|zz4:=y0 gd (1:ℤ)
      ·linarith only[jR,bi,w5,en,gde,kn,zz2,zz3,zz4]
      ·linarith only[jR,bi,w5,en,gde,iv,kn,so,vn,zz2,zz4]
 ·have z8:v<=0\/a=1:=by clear*-ii iv vn va;by_cases hv:v=1;{exact Or.inr (va hv)};{exact Or.inl (by omega)}
  have w3:v<=e:=by clear*-ii iv vn en ve;by_cases hv:v=1;{rw[hv,ve hv]};{omega}
  have y7:g=8*16\/16*16<=g:=by
   clear*-pge upp;omega
  have y6:0<=16*D\/k-r+w<=9*16\/11*16<=k-r+w:=by
   by_cases hd:0<=16*D; ·exact Or.inl hd
   obtain⟨u9,h9⟩:=(ng (by omega)).2;clear*-h9;omega
  suffices answer:0<=20*k+18*r+13*e-4*w-18*g+111*i-111*b+18*(16*D) by
   simp only[y8,if_pos gp];linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(20*k+18*r+13*e-4*w-18*g+111*i-111*b+18*(16*D)):=by clear*-hn;omega
  obtain y6|y6|y6:=y6
  ·linarith only[an,jR,bi,en,iv,so,y6,upp,vn,wm,wv]
  ·linarith only[an,jR,bi,en,iv,lo,so,y6,upp,vn,wm]
  ·obtain y7|y7:=y7
   ·linarith only[jR,bi,en,y7,iv,lo,y6,upp,vn,wp,wv]
   ·linarith only[an,jR,bi,en,y7,iv,lo,so,upp,vn,wm,wv]
theorem ica {j l:ℕ} {i b v k r e w g a z u n D:ℤ}
  (ft:Frame j l i b v k r e w g a z u n D) (lj:l+3<=j) (hl:l=6)
  (node:g=0->(i=1\/v=1)->e=0) (sharp:g=0->r=1->w=1->k<=1) :
  0<=30*k+29*r-57*e-6*w-28*g+188*i-178*b-114*v+29*((2:ℤ)^l*D)+83*(if 0<g then e else 0):=by
 have y8:(2:ℤ)^l=64:=by rw[hl];decide
 obtain⟨hp0,lo,gg,dd,tt,stp,ng⟩:=Q8 ft lj
 have cs:=ft.cases
 have an:=ft.an
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so₀⟩:=ft.st
 have so:4*v-3*i+b<=2*k-w:=so₀
 simp only[y8,cond_true] at lo gg dd tt stp ng cs
 have mov:0<=D\/k-r+w<=-3*64\/3*64<=k-r+w\/k-r+w=64\/k-r+w= -64:=by
  by_cases hd:0<=D
  ·exact Or.inl hd
  exact Or.inr (ng (by omega)).1
 have⟨pg,pge⟩:=gg
 obtain⟨pt,VP⟩:=tt
 have⟨pd,pde⟩:=dd
 obtain⟨pe,pee⟩:=Int.dvd_of_emod_eq_zero er
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have y2:0<=w \/ -w<=k:=by clear*-zero;omega
  have y4:v<=0\/2<=r/\w<=0:=by clear*-z3 ii iv;omega
  have z6:v<=0\/0<=w\/1-w<=k:=by clear*-z3 ii iv;omega
  have nd:=node g0
  have y1:i+v<=0\/e=0:=by clear*-nd ii vn iv;omega
  have sh:=sharp g0
  have y5:r<=0\/2<=r\/w<=0\/2<=w\/k<=1:=by clear*-sh;omega
  have gp:¬0<g:=by clear*-g0;omega
  suffices answer:0<=30*k+29*r-57*e-6*w-28*g+188*i-178*b-114*v+29*(64*D) by
   simp only[y8,if_neg gp];linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(30*k+29*r-57*e-6*w-28*g+188*i-178*b-114*v+29*(64*D)):=by clear*-hn;omega
  obtain y2|y2:=y2
  ·obtain y1|y1:=y1
   ·obtain zl|zl:=zl
    ·obtain zz3|zz3:=y0 pe (0:ℤ)
     ·linarith only[eu,pee,rn,zz3]
     ·obtain y5|y5|y5|y5|y5:=y5
      ·linarith only[jR,bi,g0,ii,y1,pee,y5,so,wi,zl,zz3]
      ·obtain mov|mov|mov|mov|mov:=mov
       ·linarith only[jR,bi,eu,g0,ii,mov,y1,y5,so,zl]
       ·linarith only[jR,bi,eu,g0,ki,mov,y1,so,y2,zl]
       ·linarith only[jR,bi,eu,g0,ii,lo,mov,y1,y5,wi]
       ·linarith only[jR,bi,eu,g0,ii,mov,y1,y5,wi,zl]
       ·linarith only[jR,bi,eu,g0,ki,mov,y1,so,y2,zl]
      ·linarith only[jR,bi,g0,ii,y1,pee,y5,so,wi,zl,zz3]
      ·obtain mov|mov|mov|mov|mov:=mov
       ·linarith only[jR,bi,eu,g0,ii,mov,y1,y5,so,wi]
       ·linarith only[jR,bi,eu,g0,ki,mov,y1,y5,so,zl]
       ·linarith only[jR,bi,eu,g0,ii,lo,mov,y1,y5,wi]
       ·linarith only[jR,bi,eu,g0,ii,mov,y1,y5,wi,zl]
       ·linarith only[jR,bi,eu,g0,ki,mov,y1,y5,so,zl]
      ·obtain mov|mov|mov|mov|mov:=mov
       ·obtain zz6|zz6:=y0 e (1:ℤ)
        ·linarith only[jR,bi,g0,ii,mov,y1,rn,so,y2,zz6]
        ·obtain zz7|zz7:=y0 w (1:ℤ)
         ·linarith only[jR,bi,g0,ii,y1,pee,so,zl,zz3,zz6,zz7]
         ·obtain zz8|zz8:=y0 pe (1:ℤ)
          ·obtain zz9|zz9:=y0 pt (1:ℤ)
           ·linarith only[bn,eu,y1,pee,VP,so,vn,zz7,zz8,zz9]
           ·linarith only[y1,VP,y5,vn,wi,zz9]
          ·linarith only[jR,bi,eu,g0,mov,y1,pee,y5,so,zl,zz8]
       ·linarith only[jR,bi,eu,g0,ki,mov,y1,so,y2,zl]
       ·linarith only[g0,mov,y1,y5,vn,wi]
       ·linarith only[g0,mov,y1,y5,vn,wi]
       ·linarith only[jR,bi,eu,g0,ki,mov,y1,so,y2,zl]
    ·obtain zz3|zz3:=y0 e (1:ℤ)
     ·linarith only[jR,bi,g0,ki,y1,so,y2,zl,zz3]
     ·obtain zz4|zz4:=y0 pe (32:ℤ)
      ·obtain zz5|zz5:=y0 pe (0:ℤ)
       ·linarith only[eu,pee,rn,zz5]
       ·obtain zz6|zz6:=y0 pt (0:ℤ)
        ·linarith only[eu,ki,y1,pee,VP,vn,y2,zz4,zz6]
        ·obtain zz7|zz7:=y0 w (1:ℤ)
         ·linarith only[jR,bi,g0,ii,y1,pee,VP,zl,zz3,zz5,zz6,zz7]
         ·obtain zz8|zz8:=y0 pe (1:ℤ)
          ·obtain zz9|zz9:=y0 pt (1:ℤ)
           ·linarith only[bn,eu,y1,pee,VP,so,vn,zz7,zz8,zz9]
           ·linarith only[jR,bi,eu,g0,ii,y1,VP,wi,zl,zz7,zz9]
          ·linarith only[jR,bi,eu,g0,ii,y1,pee,VP,so,zl,zz6,zz8]
      ·obtain mov|mov|mov|mov|mov:=mov
       ·linarith only[jR,bi,eu,g0,ii,mov,y1,pee,so,y2,zz4]
       ·linarith only[jR,bi,eu,g0,ki,lo,mov,y1,so,y2]
       ·linarith only[jR,bi,eu,g0,ii,mov,y1,pee,wi,zl,zz4]
       ·linarith only[jR,bi,eu,g0,ii,mov,y1,pee,so,zl,zz4]
       ·obtain zz6|zz6:=y0 w (1:ℤ)
        ·linarith only[jR,bi,g0,ii,lo,mov,y1,pee,zz3,zz4,zz6]
        ·obtain zz7|zz7:=y0 pe (33:ℤ)
         ·linarith only[jR,eu,g0,mov,y1,pee,so,vn,zl,zz6,zz7]
         ·linarith only[jR,bi,eu,g0,ii,lo,mov,y1,pee,so,zz7]
   ·obtain zl|zl:=zl
    ·obtain y4|y4:=y4
     ·obtain mov|mov|mov|mov|mov:=mov
      ·obtain zz5|zz5:=y0 i (1:ℤ)
       ·linarith only[jR,bi,g0,mov,y1,rn,so,y4,y2,zz5]
       ·obtain zz6|zz6:=y0 b (1:ℤ)
        ·linarith only[jR,g0,mov,y1,rn,so,y4,zl,zz5,zz6]
        ·obtain zz7|zz7:=y0 w (1:ℤ)
         ·linarith only[jR,bi,g0,y1,rn,so,y4,zl,zz5,zz7]
         ·obtain zz8|zz8:=y0 pt (1:ℤ)
          ·linarith only[jR,bi,g0,iv,mov,y1,VP,so,vn,zz7,zz8]
          ·linarith only[jR,bi,g0,iv,mov,y1,VP,rn,y4,wi,zz8]
      ·linarith only[jR,bi,g0,iv,ki,mov,y1,so,y2,zl]
      ·linarith only[jR,bi,g0,iv,lo,mov,y1,rn,y4,wi]
      ·linarith only[jR,bi,g0,iv,mov,y1,rn,y4,wi,zl]
      ·linarith only[jR,bi,g0,iv,ki,mov,y1,so,y2,zl]
     ·linarith only[jR,bi,g0,ii,iv,y1,so,y4,zl]
    ·obtain mov|mov|mov|mov|mov:=mov
     ·obtain y4|y4:=y4
      ·obtain zz5|zz5:=y0 i (1:ℤ)
       ·linarith only[jR,bi,g0,mov,y1,rn,so,y2,zl,zz5]
       ·obtain zz6|zz6:=y0 b (1:ℤ)
        ·linarith only[jR,g0,mov,y1,rn,so,y4,y2,zz5,zz6]
        ·obtain zz7|zz7:=y0 pt (0:ℤ)
         ·linarith only[jR,bi,g0,iv,ki,mov,y1,VP,so,y2,zz7]
         ·obtain zz8|zz8:=y0 w (1:ℤ)
          ·linarith only[jR,bi,g0,mov,y1,VP,rn,y4,zz5,zz7,zz8]
          ·linarith only[jR,bi,g0,iv,y1,so,vn,zl,zz8]
      ·linarith only[jR,bi,g0,iv,mov,y1,so,y4,y2,zl]
     ·linarith only[jR,bi,g0,iv,ki,lo,mov,y1,so,y2]
     ·linarith only[jR,bi,g0,ii,iv,mov,y1,rn,wi,zl]
     ·linarith only[jR,bi,g0,ii,iv,mov,y1,rn,wi,zl]
     ·obtain zz4|zz4:=y0 v (1:ℤ)
      ·obtain zz5|zz5:=y0 i (1:ℤ)
       ·linarith only[jR,bi,g0,ki,y1,so,y2,zl,zz5]
       ·obtain zz6|zz6:=y0 b (1:ℤ)
        ·linarith only[jR,g0,ki,y1,so,y2,zl,zz5,zz6]
        ·obtain zz7|zz7:=y0 pe (32:ℤ)
         ·linarith only[g0,iv,ki,mov,y1,pee,vn,y2,zz7]
         ·obtain zz8|zz8:=y0 w (1:ℤ)
          ·linarith only[jR,bi,en,g0,lo,mov,pee,zz4,zz5,zz7,zz8]
          ·linarith only[jR,bi,g0,iv,y1,so,vn,zl,zz8]
      ·linarith only[jR,bi,g0,iv,y1,so,y2,zl,zz4]
  ·obtain y1|y1:=y1
   ·obtain zl|zl:=zl
    ·obtain mov|mov|mov|mov|mov:=mov
     ·obtain zz4|zz4:=y0 e (1:ℤ)
      ·linarith only[jR,bi,g0,ii,mov,y1,rn,so,y2,zz4]
      ·obtain zz5|zz5:=y0 pe (0:ℤ)
       ·linarith only[eu,pee,rn,zz5]
       ·obtain zz6|zz6:=y0 w (1:ℤ)
        ·linarith only[jR,bi,g0,ii,y1,pee,so,zl,zz4,zz5,zz6]
        ·obtain zz7|zz7:=y0 pe (1:ℤ)
         ·obtain zz8|zz8:=y0 pt (1:ℤ)
          ·linarith only[bn,eu,y1,pee,VP,so,vn,zz6,zz7,zz8]
          ·linarith only[jR,bi,eu,g0,ii,mov,y1,VP,wi,zz6,zz8]
         ·linarith only[jR,bi,eu,g0,ii,mov,y1,pee,so,zl,zz7]
     ·linarith only[jR,bi,eu,g0,ii,mov,y1,so,y2,zl]
     ·linarith only[jR,bi,eu,g0,ii,lo,mov,y1,rn,wi]
     ·linarith only[jR,bi,eu,g0,ii,mov,y1,rn,wi,zl]
     ·linarith only[jR,bi,eu,g0,ii,mov,y1,so,y2,zl]
    ·obtain zz3|zz3:=y0 e (1:ℤ)
     ·linarith only[jR,bi,g0,ii,y1,so,y2,zl,zz3]
     ·obtain zz4|zz4:=y0 pe (32:ℤ)
      ·obtain mov|mov|mov|mov|mov:=mov
       ·obtain zz6|zz6:=y0 pe (0:ℤ)
        ·linarith only[eu,pee,rn,zz6]
        ·obtain zz7|zz7:=y0 pe (1:ℤ)
         ·obtain zz8|zz8:=y0 w (1:ℤ)
          ·obtain zz9|zz9:=y0 pt (0:ℤ)
           ·linarith only[eu,pee,VP,y2,zz7,zz9]
           ·linarith only[jR,bi,g0,ii,mov,y1,pee,VP,zz3,zz6,zz8,zz9]
          ·obtain zz9|zz9:=y0 pt (1:ℤ)
           ·linarith only[bn,eu,y1,pee,VP,so,vn,zz7,zz8,zz9]
           ·linarith only[jR,bi,eu,g0,ii,y1,VP,wi,zl,zz8,zz9]
         ·linarith only[jR,bi,eu,g0,ii,mov,y1,pee,so,y2,zz7]
       ·linarith only[eu,g0,mov,pee,y2,zz4]
       ·linarith only[jR,bi,eu,g0,ii,mov,y1,rn,wi,zl]
       ·linarith only[jR,bi,eu,g0,ii,mov,y1,rn,wi,zl]
       ·linarith only[eu,g0,mov,pee,y2,zz4]
      ·obtain mov|mov|mov|mov|mov:=mov
       ·linarith only[jR,bi,eu,g0,ii,mov,y1,pee,so,y2,zz4]
       ·linarith only[jR,bi,eu,g0,ii,lo,mov,y1,so,y2]
       ·linarith only[jR,bi,eu,g0,ii,mov,y1,pee,wi,zl,zz4]
       ·linarith only[jR,bi,eu,g0,ii,mov,y1,pee,so,zl,zz4]
       ·obtain zz6|zz6:=y0 w (1:ℤ)
        ·linarith only[jR,bi,g0,ii,lo,mov,y1,pee,zz3,zz4,zz6]
        ·obtain zz7|zz7:=y0 pe (33:ℤ)
         ·linarith only[jR,eu,g0,mov,y1,pee,so,vn,zl,zz6,zz7]
         ·linarith only[jR,bi,eu,g0,ii,lo,mov,y1,pee,so,zz7]
   ·obtain zl|zl:=zl
    ·obtain mov|mov|mov|mov|mov:=mov
     ·obtain y4|y4:=y4
      ·obtain zz5|zz5:=y0 i (1:ℤ)
       ·linarith only[jR,bi,g0,mov,y1,rn,so,y4,y2,zz5]
       ·obtain zz6|zz6:=y0 b (1:ℤ)
        ·linarith only[jR,g0,mov,y1,rn,so,y4,zl,zz5,zz6]
        ·obtain zz7|zz7:=y0 w (1:ℤ)
         ·linarith only[jR,bi,g0,y1,rn,y4,y2,zl,zz5,zz7]
         ·obtain zz8|zz8:=y0 pt (1:ℤ)
          ·linarith only[jR,bi,g0,iv,mov,y1,VP,so,vn,zz7,zz8]
          ·linarith only[jR,bi,g0,iv,mov,y1,VP,rn,y4,wi,zz8]
      ·linarith only[jR,bi,g0,ii,iv,mov,y1,so,y4,zl]
     ·linarith only[jR,bi,g0,ii,iv,mov,y1,so,y2,zl]
     ·linarith only[jR,bi,g0,ii,iv,lo,mov,y1,rn,wi]
     ·obtain y4|y4:=y4
      ·linarith only[jR,bi,g0,iv,mov,y1,rn,y4,wi,zl]
      ·linarith only[jR,bi,g0,ii,iv,mov,y1,y4,zl]
     ·linarith only[jR,bi,g0,ii,iv,mov,y1,so,y2,zl]
    ·obtain zz3|zz3:=y0 v (1:ℤ)
     ·obtain zz4|zz4:=y0 i (1:ℤ)
      ·linarith only[jR,bi,g0,y1,so,y2,zl,zz3,zz4]
      ·obtain zz5|zz5:=y0 b (1:ℤ)
       ·linarith only[jR,g0,y1,so,y2,zl,zz3,zz4,zz5]
       ·obtain zz6|zz6:=y0 w (1:ℤ)
        ·linarith only[jR,bi,g0,y1,y2,zl,zz3,zz4,zz6]
        ·linarith only[jR,bi,g0,iv,y1,so,vn,zl,zz6]
     ·obtain z6|z6|z6:=z6
      ·linarith only[z6,zz3]
      ·linarith only[jR,bi,g0,iv,y1,so,z6,zl,zz3]
      ·obtain zz5|zz5:=y0 pe (33:ℤ)
       ·obtain mov|mov|mov|mov|mov:=mov
        ·obtain y4|y4:=y4
         ·linarith only[y4,zz3]
         ·obtain zz8|zz8:=y0 pt (0:ℤ)
          ·linarith only[jR,bi,g0,ii,iv,mov,y1,VP,so,z6,zz8]
          ·linarith only[jR,bi,g0,ii,iv,mov,y1,VP,so,y4,zz8]
        ·linarith only[g0,mov,y1,pee,z6,zz5]
        ·linarith only[jR,bi,g0,ii,iv,mov,y1,rn,wi,zl]
        ·linarith only[jR,bi,g0,ii,iv,mov,y1,rn,wi,zl]
        ·linarith only[g0,mov,y1,pee,z6,zz5]
       ·obtain mov|mov|mov|mov|mov:=mov
        ·linarith only[jR,bi,g0,ii,iv,mov,y1,pee,so,z6,zz5]
        ·linarith only[jR,bi,g0,ii,iv,lo,mov,y1,so,z6]
        ·linarith only[jR,bi,g0,ii,iv,mov,y1,pee,wi,zl,zz5]
        ·linarith only[jR,bi,g0,ii,iv,mov,y1,pee,so,zl,zz5]
        ·linarith only[jR,bi,g0,ii,iv,lo,mov,y1,pee,so,zz5]
 have gp:0<g:=by omega
 have upp:8*64<=g:=Int.le_of_dvd gp gg
 rcases ht with ⟨gr,HZ,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·suffices answer:0<=30*k+29*r+26*e-6*w-28*g+188*i-178*b-114*v+29*(64*D) by
   simp only[y8,if_pos gp];linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(30*k+29*r+26*e-6*w-28*g+188*i-178*b-114*v+29*(64*D)):=by clear*-hn;omega
  have w3:v<=e:=by clear*-ii iv vn en ve;by_cases hv:v=1;{rw[hv,ve hv]};{omega}
  obtain fd|fd:=fd
  ·linarith only[jR,bi,fd,ii,iv,ki,lo,so,upp,w3]
  ·linarith only[jR,bi,fd,gr,ii,iv,lo,so,upp,w3]
 ·have w9:v<=0\/2<=r:=by clear*-ii iv vn vr;by_cases hv:v=1;{exact Or.inr (vr hv)};{exact Or.inl (by omega)}
  have w3:v<=e:=by clear*-ii iv vn en ve;by_cases hv:v=1;{rw[hv,ve hv]};{omega}
  obtain⟨gd,gde⟩:=(show 64∣g-64*D from dvd_sub (dvd_trans (dvd_mul_left _ _) gg) dd)
  have M2:0<=64*D:=by have hlo:=ft.lo;rw[un] at hlo;clear*-hlo;omega
  let j5:=pe-32*gd
  have w5:2*j5=r-e-(g-64*D):=by dsimp only[j5];clear*-pee gde;omega
  suffices answer:0<=30*k+29*r+26*e-6*w-28*g+188*i-178*b-114*v+29*(64*D) by
   simp only[y8,if_pos gp];linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(30*k+29*r+26*e-6*w-28*g+188*i-178*b-114*v+29*(64*D)):=by clear*-hn;omega
  linarith only[jR,bi,en,iv,kn,lg,rn,so,upp,w3]
 ·have z8:v<=0\/a=1:=by clear*-ii iv vn va;by_cases hv:v=1;{exact Or.inr (va hv)};{exact Or.inl (by omega)}
  have w3:v<=e:=by clear*-ii iv vn en ve;by_cases hv:v=1;{rw[hv,ve hv]};{omega}
  have y7:g=8*64\/16*64<=g:=by
   clear*-pge upp;omega
  have y6:0<=64*D\/k-r+w<=9*64\/11*64<=k-r+w:=by
   by_cases hd:0<=64*D; ·exact Or.inl hd
   obtain⟨u9,h9⟩:=(ng (by omega)).2;clear*-h9;omega
  suffices answer:0<=30*k+29*r+26*e-6*w-28*g+188*i-178*b-114*v+29*(64*D) by
   simp only[y8,if_pos gp];linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(30*k+29*r+26*e-6*w-28*g+188*i-178*b-114*v+29*(64*D)):=by clear*-hn;omega
  obtain y6|y6|y6:=y6
  ·linarith only[an,jR,bi,en,iv,so,y6,upp,w3,wm,wv]
  ·linarith only[an,jR,bi,en,iv,lo,so,y6,upp,w3,wm]
  ·obtain y7|y7:=y7
   ·linarith only[an,jR,bi,en,y7,iv,lo,y6,upp,wm,wp,wv]
   ·linarith only[an,jR,bi,en,y7,iv,lo,so,upp,w3,wm,wv]
theorem icb {j l:ℕ} {i b v k r e w g a z u n D:ℤ}
  (ft:Frame j l i b v k r e w g a z u n D) (lj:l+3<=j) (hl:l=7)
  (node:g=0->(i=1\/v=1)->e=0) (sharp:g=0->r=1->w=1->k<=1) :
  0<=60*k+59*r-117*e-11*w-58*g+81*i-71*b-234*v+59*((2:ℤ)^l*D):=by
 have y8:(2:ℤ)^l=128:=by rw[hl];decide
 obtain⟨hp0,lo,gg,dd,tt,stp,ng⟩:=Q8 ft lj
 have cs:=ft.cases
 have an:=ft.an
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so₀⟩:=ft.st
 have so:4*v-3*i+b<=2*k-w:=so₀
 simp only[y8,cond_true] at lo gg dd tt stp ng cs
 have mov:0<=D\/k-r+w<=-3*128\/3*128<=k-r+w\/k-r+w=128\/k-r+w= -128:=by
  by_cases hd:0<=D
  ·exact Or.inl hd
  exact Or.inr (ng (by omega)).1
 have⟨pg,pge⟩:=gg
 obtain⟨pt,VP⟩:=tt
 have⟨pd,pde⟩:=dd
 obtain⟨pe,pee⟩:=Int.dvd_of_emod_eq_zero er
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have y2:0<=w \/ -w<=k:=by clear*-zero;omega
  have y4:v<=0\/2<=r/\w<=0:=by clear*-z3 ii iv;omega
  have z6:v<=0\/0<=w\/1-w<=k:=by clear*-z3 ii iv;omega
  have nd:=node g0
  have y1:i+v<=0\/e=0:=by clear*-nd ii vn iv;omega
  have sh:=sharp g0
  have y5:r<=0\/2<=r\/w<=0\/2<=w\/k<=1:=by clear*-sh;omega
  have gp:¬0<g:=by clear*-g0;omega
  suffices answer:0<=60*k+59*r-117*e-11*w-58*g+81*i-71*b-234*v+59*(128*D) by
   simp only[y8];linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(60*k+59*r-117*e-11*w-58*g+81*i-71*b-234*v+59*(128*D)):=by clear*-hn;omega
  obtain y2|y2:=y2
  ·obtain y1|y1:=y1
   ·obtain zl|zl:=zl
    ·obtain zz3|zz3:=y0 pe (0:ℤ)
     ·linarith only[eu,pee,rn,zz3]
     ·obtain y5|y5|y5|y5|y5:=y5
      ·linarith only[jR,bi,g0,ii,y1,pee,y5,so,wi,zl,zz3]
      ·obtain mov|mov|mov|mov|mov:=mov
       ·linarith only[jR,bi,eu,g0,ii,mov,y1,y5,so,zl]
       ·linarith only[jR,bi,eu,g0,ki,mov,y1,so,y2,zl]
       ·linarith only[jR,bi,eu,g0,ii,lo,mov,y1,y5,wi]
       ·linarith only[jR,bi,eu,g0,ii,mov,y1,y5,wi,zl]
       ·linarith only[jR,bi,eu,g0,ki,mov,y1,so,y2,zl]
      ·linarith only[jR,bi,g0,ii,y1,pee,y5,so,wi,zl,zz3]
      ·obtain mov|mov|mov|mov|mov:=mov
       ·linarith only[jR,bi,eu,g0,ii,mov,y1,y5,so,wi]
       ·linarith only[jR,bi,eu,g0,ki,mov,y1,y5,so,zl]
       ·linarith only[jR,bi,eu,g0,ii,lo,mov,y1,y5,wi]
       ·linarith only[jR,bi,eu,g0,ii,mov,y1,y5,wi,zl]
       ·linarith only[jR,bi,eu,g0,ki,mov,y1,y5,so,zl]
      ·obtain mov|mov|mov|mov|mov:=mov
       ·obtain zz6|zz6:=y0 e (1:ℤ)
        ·linarith only[jR,bi,g0,ii,mov,y1,rn,so,y2,zz6]
        ·obtain zz7|zz7:=y0 w (1:ℤ)
         ·linarith only[jR,bi,g0,ii,y1,pee,so,zl,zz3,zz6,zz7]
         ·obtain zz8|zz8:=y0 pe (1:ℤ)
          ·obtain zz9|zz9:=y0 pt (1:ℤ)
           ·linarith only[bn,eu,y1,pee,VP,so,vn,zz7,zz8,zz9]
           ·linarith only[y1,VP,y5,vn,wi,zz9]
          ·linarith only[jR,bi,eu,g0,mov,y1,pee,y5,so,zl,zz8]
       ·linarith only[jR,bi,eu,g0,ki,mov,y1,so,y2,zl]
       ·linarith only[g0,mov,y1,y5,vn,wi]
       ·linarith only[g0,mov,y1,y5,vn,wi]
       ·linarith only[jR,bi,eu,g0,ki,mov,y1,so,y2,zl]
    ·obtain zz3|zz3:=y0 e (1:ℤ)
     ·linarith only[jR,bi,g0,ki,y1,so,y2,zl,zz3]
     ·obtain zz4|zz4:=y0 pe (64:ℤ)
      ·obtain zz5|zz5:=y0 pe (0:ℤ)
       ·linarith only[eu,pee,rn,zz5]
       ·obtain zz6|zz6:=y0 pt (0:ℤ)
        ·linarith only[eu,ki,y1,pee,VP,vn,y2,zz4,zz6]
        ·obtain zz7|zz7:=y0 w (1:ℤ)
         ·linarith only[jR,bi,g0,ii,y1,pee,VP,zl,zz3,zz5,zz6,zz7]
         ·obtain zz8|zz8:=y0 pt (1:ℤ)
          ·obtain zz9|zz9:=y0 pe (1:ℤ)
           ·linarith only[bn,eu,y1,pee,VP,so,vn,zz7,zz8,zz9]
           ·linarith only[jR,bi,eu,g0,ii,y1,pee,VP,so,zl,zz6,zz9]
          ·linarith only[jR,bi,eu,g0,ii,y1,VP,wi,zl,zz7,zz8]
      ·obtain mov|mov|mov|mov|mov:=mov
       ·linarith only[jR,bi,eu,g0,ii,mov,y1,pee,so,y2,zz4]
       ·linarith only[jR,bi,eu,g0,ki,lo,mov,y1,so,y2]
       ·linarith only[jR,bi,eu,g0,ii,mov,y1,pee,wi,zl,zz4]
       ·linarith only[jR,bi,eu,g0,ii,mov,y1,pee,so,zl,zz4]
       ·obtain zz6|zz6:=y0 w (1:ℤ)
        ·linarith only[jR,bi,g0,ii,lo,mov,y1,pee,zz3,zz4,zz6]
        ·obtain zz7|zz7:=y0 pe (65:ℤ)
         ·linarith only[bn,eu,g0,mov,y1,pee,so,vn,zz6,zz7]
         ·linarith only[jR,bi,eu,g0,ii,lo,mov,y1,pee,so,zz7]
   ·obtain zl|zl:=zl
    ·obtain y4|y4:=y4
     ·obtain mov|mov|mov|mov|mov:=mov
      ·obtain zz5|zz5:=y0 i (1:ℤ)
       ·linarith only[jR,bi,g0,mov,y1,rn,so,y4,y2,zz5]
       ·obtain zz6|zz6:=y0 b (1:ℤ)
        ·linarith only[jR,g0,mov,y1,rn,so,y4,zl,zz5,zz6]
        ·obtain zz7|zz7:=y0 w (1:ℤ)
         ·linarith only[jR,bi,g0,y1,rn,so,y4,zl,zz5,zz7]
         ·obtain zz8|zz8:=y0 pe (1:ℤ)
          ·obtain zz9|zz9:=y0 pt (1:ℤ)
           ·linarith only[iv,y1,pee,VP,so,vn,zz6,zz7,zz8,zz9]
           ·linarith only[jR,bi,g0,iv,mov,y1,VP,rn,y4,wi,zz9]
          ·linarith only[jR,bi,g0,iv,mov,y1,pee,so,y4,zl,zz8]
      ·linarith only[jR,bi,g0,iv,ki,mov,y1,so,y2,zl]
      ·linarith only[jR,bi,g0,iv,lo,mov,y1,rn,y4,wi]
      ·linarith only[jR,bi,g0,iv,mov,y1,rn,y4,wi,zl]
      ·linarith only[jR,bi,g0,iv,ki,mov,y1,so,y2,zl]
     ·linarith only[jR,bi,g0,ii,iv,y1,so,y4,zl]
    ·obtain zz3|zz3:=y0 pe (64:ℤ)
     ·obtain mov|mov|mov|mov|mov:=mov
      ·obtain y4|y4:=y4
       ·obtain zz6|zz6:=y0 i (1:ℤ)
        ·linarith only[jR,bi,g0,mov,y1,rn,so,y2,zl,zz6]
        ·obtain zz7|zz7:=y0 b (1:ℤ)
         ·linarith only[jR,g0,ki,mov,y1,rn,so,y4,zz6,zz7]
         ·obtain zz8|zz8:=y0 pt (0:ℤ)
          ·linarith only[jR,bi,g0,iv,ki,mov,y1,VP,so,y2,zz8]
          ·obtain zz9|zz9:=y0 w (1:ℤ)
           ·linarith only[jR,bi,g0,mov,y1,VP,rn,y4,zz6,zz8,zz9]
           ·obtain zz10|zz10:=y0 pe (1:ℤ)
            ·obtain zz11|zz11:=y0 pt (1:ℤ)
             ·linarith only[iv,y1,pee,VP,so,vn,zz10,zz11,zz7,zz9]
             ·linarith only[jR,bi,g0,iv,y1,VP,rn,y4,wi,zl,zz11]
            ·linarith only[jR,bi,g0,iv,mov,y1,pee,so,y4,zz10,zz9]
       ·linarith only[jR,bi,g0,iv,mov,y1,so,y4,y2,zl]
      ·linarith only[jR,bi,g0,iv,ki,lo,mov,y1,pee,y2,zz3]
      ·linarith only[jR,bi,g0,ii,iv,mov,y1,rn,wi,zl]
      ·linarith only[jR,bi,g0,ii,iv,mov,y1,rn,wi,zl]
      ·linarith only[g0,iv,ki,mov,y1,pee,vn,y2,zz3]
     ·obtain zz4|zz4:=y0 v (1:ℤ)
      ·obtain mov|mov|mov|mov|mov:=mov
       ·linarith only[jR,bi,g0,iv,mov,y1,pee,so,y2,zz3,zz4]
       ·linarith only[jR,bi,g0,iv,ki,lo,mov,y1,so,y2]
       ·linarith only[jR,bi,g0,iv,mov,y1,pee,wi,zl,zz3,zz4]
       ·linarith only[jR,bi,g0,iv,mov,y1,pee,so,zl,zz3,zz4]
       ·obtain zz6|zz6:=y0 i (1:ℤ)
        ·linarith only[jR,bi,g0,lo,y1,pee,so,y2,zl,zz3,zz6]
        ·obtain zz7|zz7:=y0 b (1:ℤ)
         ·linarith only[jR,g0,lo,mov,y1,pee,so,zz3,zz4,zz6,zz7]
         ·obtain zz8|zz8:=y0 w (1:ℤ)
          ·linarith only[jR,bi,en,g0,lo,mov,pee,zz3,zz4,zz6,zz8]
          ·obtain zz9|zz9:=y0 pe (65:ℤ)
           ·linarith only[g0,iv,mov,y1,pee,so,vn,zz7,zz8,zz9]
           ·linarith only[jR,bi,g0,iv,lo,mov,y1,pee,so,zz4,zz9]
      ·linarith only[jR,bi,g0,iv,y1,so,y2,zl,zz4]
  ·obtain y1|y1:=y1
   ·obtain zl|zl:=zl
    ·obtain mov|mov|mov|mov|mov:=mov
     ·obtain zz4|zz4:=y0 e (1:ℤ)
      ·linarith only[jR,bi,g0,ii,mov,y1,rn,so,y2,zz4]
      ·obtain zz5|zz5:=y0 pe (0:ℤ)
       ·linarith only[eu,pee,rn,zz5]
       ·obtain zz6|zz6:=y0 w (1:ℤ)
        ·linarith only[jR,bi,g0,ii,y1,pee,so,zl,zz4,zz5,zz6]
        ·obtain zz7|zz7:=y0 pe (1:ℤ)
         ·obtain zz8|zz8:=y0 pt (1:ℤ)
          ·linarith only[bn,eu,y1,pee,VP,so,vn,zz6,zz7,zz8]
          ·linarith only[jR,bi,eu,g0,ii,mov,y1,VP,wi,zz6,zz8]
         ·linarith only[jR,bi,eu,g0,ii,mov,y1,pee,so,zl,zz7]
     ·linarith only[jR,bi,eu,g0,ii,mov,y1,so,y2,zl]
     ·linarith only[jR,bi,eu,g0,ii,lo,mov,y1,rn,wi]
     ·linarith only[jR,bi,eu,g0,ii,mov,y1,rn,wi,zl]
     ·linarith only[jR,bi,eu,g0,ii,mov,y1,so,y2,zl]
    ·obtain zz3|zz3:=y0 e (1:ℤ)
     ·linarith only[jR,bi,g0,ii,y1,so,y2,zl,zz3]
     ·obtain zz4|zz4:=y0 pe (64:ℤ)
      ·obtain mov|mov|mov|mov|mov:=mov
       ·obtain zz6|zz6:=y0 pe (0:ℤ)
        ·linarith only[eu,pee,rn,zz6]
        ·obtain zz7|zz7:=y0 pt (0:ℤ)
         ·linarith only[jR,bi,eu,g0,ii,mov,y1,VP,so,y2,zz7]
         ·obtain zz8|zz8:=y0 w (1:ℤ)
          ·linarith only[jR,bi,g0,ii,mov,y1,pee,VP,zz3,zz6,zz7,zz8]
          ·obtain zz9|zz9:=y0 pt (1:ℤ)
           ·obtain zz10|zz10:=y0 pe (1:ℤ)
            ·linarith only[bn,eu,y1,pee,VP,so,vn,zz10,zz8,zz9]
            ·linarith only[jR,bi,eu,g0,ii,mov,y1,pee,so,zz10,zz8]
           ·linarith only[jR,bi,eu,g0,ii,y1,VP,wi,zl,zz8,zz9]
       ·linarith only[eu,g0,mov,pee,y2,zz4]
       ·linarith only[jR,bi,eu,g0,ii,mov,y1,rn,wi,zl]
       ·linarith only[jR,bi,eu,g0,ii,mov,y1,rn,wi,zl]
       ·linarith only[eu,g0,mov,pee,y2,zz4]
      ·obtain mov|mov|mov|mov|mov:=mov
       ·linarith only[jR,bi,eu,g0,ii,mov,y1,pee,so,y2,zz4]
       ·linarith only[jR,bi,eu,g0,ii,lo,mov,y1,so,y2]
       ·linarith only[jR,bi,eu,g0,ii,mov,y1,pee,wi,zl,zz4]
       ·linarith only[jR,bi,eu,g0,ii,mov,y1,pee,so,zl,zz4]
       ·obtain zz6|zz6:=y0 w (1:ℤ)
        ·linarith only[jR,bi,g0,ii,lo,mov,y1,pee,zz3,zz4,zz6]
        ·obtain zz7|zz7:=y0 pe (65:ℤ)
         ·linarith only[bn,eu,g0,mov,y1,pee,so,vn,zz6,zz7]
         ·linarith only[jR,bi,eu,g0,ii,lo,mov,y1,pee,so,zz7]
   ·obtain zl|zl:=zl
    ·obtain y4|y4:=y4
     ·obtain mov|mov|mov|mov|mov:=mov
      ·obtain zz5|zz5:=y0 i (1:ℤ)
       ·linarith only[jR,bi,g0,mov,y1,rn,so,y4,y2,zz5]
       ·obtain zz6|zz6:=y0 b (1:ℤ)
        ·linarith only[jR,g0,mov,y1,rn,so,y4,zl,zz5,zz6]
        ·obtain zz7|zz7:=y0 w (1:ℤ)
         ·linarith only[jR,bi,g0,y1,rn,y4,y2,zl,zz5,zz7]
         ·obtain zz8|zz8:=y0 pe (1:ℤ)
          ·obtain zz9|zz9:=y0 pt (1:ℤ)
           ·linarith only[iv,y1,pee,VP,so,vn,zz6,zz7,zz8,zz9]
           ·linarith only[jR,bi,g0,iv,mov,y1,VP,rn,y4,wi,zz9]
          ·linarith only[jR,bi,g0,iv,mov,y1,pee,so,y4,zl,zz8]
      ·linarith only[jR,bi,g0,iv,mov,y1,so,y4,y2,zl]
      ·linarith only[jR,bi,g0,iv,lo,mov,y1,rn,y4,wi]
      ·linarith only[jR,bi,g0,iv,mov,y1,rn,y4,wi,zl]
      ·linarith only[jR,bi,g0,iv,mov,y1,so,y4,y2,zl]
     ·linarith only[jR,bi,g0,ii,iv,y1,so,y4,zl]
    ·obtain y4|y4:=y4
     ·obtain zz4|zz4:=y0 b (1:ℤ)
      ·linarith only[jR,bi,g0,y1,so,y4,y2,zl,zz4]
      ·obtain zz5|zz5:=y0 w (1:ℤ)
       ·linarith only[jR,bi,g0,y1,y4,y2,zl,zz4,zz5]
       ·obtain zz6|zz6:=y0 pe (65:ℤ)
        ·obtain zz7|zz7:=y0 pt (1:ℤ)
         ·obtain mov|mov|mov|mov|mov:=mov
          ·obtain zz9|zz9:=y0 pe (1:ℤ)
           ·linarith only[iv,y1,pee,VP,so,vn,zz4,zz5,zz7,zz9]
           ·linarith only[jR,bi,g0,iv,mov,y1,pee,so,y4,zz5,zz9]
          ·linarith only[g0,mov,y1,pee,y2,zz6]
          ·linarith only[jR,bi,g0,iv,mov,y1,rn,y4,wi,zl]
          ·linarith only[jR,bi,g0,iv,mov,y1,rn,y4,wi,zl]
          ·linarith only[g0,iv,mov,y1,pee,so,vn,zz4,zz5,zz6]
         ·linarith only[jR,bi,g0,iv,y1,VP,rn,y4,wi,zl,zz7]
        ·linarith only[jR,bi,g0,iv,lo,y1,pee,so,y4,zz5,zz6]
     ·obtain zz4|zz4:=y0 v (1:ℤ)
      ·linarith only[jR,bi,g0,y1,so,y4,y2,zl,zz4]
      ·obtain zz5|zz5:=y0 pe (65:ℤ)
       ·obtain mov|mov|mov|mov|mov:=mov
        ·obtain zz7|zz7:=y0 pt (0:ℤ)
         ·linarith only[jR,bi,g0,ii,iv,mov,y1,VP,so,y2,zz7]
         ·linarith only[jR,bi,g0,ii,iv,mov,y1,VP,so,y4,zz7]
        ·linarith only[g0,mov,y1,pee,y2,zz5]
        ·linarith only[jR,bi,g0,ii,iv,mov,y1,y4,wi,zl]
        ·linarith only[jR,bi,g0,ii,iv,mov,y1,y4,wi,zl]
        ·obtain z6|z6|z6:=z6
         ·linarith only[z6,zz4]
         ·linarith only[bn,g0,iv,mov,y1,pee,so,z6,zz4,zz5]
         ·linarith only[g0,mov,y1,pee,z6,zz5]
       ·obtain mov|mov|mov|mov|mov:=mov
        ·linarith only[jR,bi,g0,ii,iv,mov,y1,pee,so,y2,zz5]
        ·linarith only[jR,bi,g0,ii,iv,lo,mov,y1,so,y2]
        ·linarith only[jR,bi,g0,ii,iv,mov,pee,y4,wi,zl,zz5]
        ·linarith only[jR,bi,g0,ii,iv,mov,pee,so,y4,zl,zz5]
        ·linarith only[jR,bi,g0,ii,iv,lo,mov,y1,pee,so,zz5]
 have gp:0<g:=by omega
 have upp:8*128<=g:=Int.le_of_dvd gp gg
 rcases ht with ⟨gr,HZ,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·suffices answer:0<=60*k+59*r-117*e-11*w-58*g+81*i-71*b-234*v+59*(128*D) by
   simp only[y8];linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(60*k+59*r-117*e-11*w-58*g+81*i-71*b-234*v+59*(128*D)):=by clear*-hn;omega
  have w3:v<=e:=by clear*-ii iv vn en ve;by_cases hv:v=1;{rw[hv,ve hv]};{omega}
  obtain fd|fd:=fd
  ·linarith only[jR,bi,eu,fd,ii,iv,ki,lo,so,upp]
  ·linarith only[jR,bi,eu,fd,gr,ii,iv,lo,so,upp]
 ·have w9:v<=0\/2<=r:=by clear*-ii iv vn vr;by_cases hv:v=1;{exact Or.inr (vr hv)};{exact Or.inl (by omega)}
  have w3:v<=e:=by clear*-ii iv vn en ve;by_cases hv:v=1;{rw[hv,ve hv]};{omega}
  obtain⟨gd,gde⟩:=(show 128∣g-128*D from dvd_sub (dvd_trans (dvd_mul_left _ _) gg) dd)
  have M2:0<=128*D:=by have hlo:=ft.lo;rw[un] at hlo;clear*-hlo;omega
  let j5:=pe-64*gd
  have w5:2*j5=r-e-(g-128*D):=by dsimp only[j5];clear*-pee gde;omega
  suffices answer:0<=60*k+59*r-117*e-11*w-58*g+81*i-71*b-234*v+59*(128*D) by
   simp only[y8];linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(60*k+59*r-117*e-11*w-58*g+81*i-71*b-234*v+59*(128*D)):=by clear*-hn;omega
  linarith only[jR,bi,eu,iv,kn,lg,rn,so,upp,w3]
 ·have z8:v<=0\/a=1:=by clear*-ii iv vn va;by_cases hv:v=1;{exact Or.inr (va hv)};{exact Or.inl (by omega)}
  have w3:v<=e:=by clear*-ii iv vn en ve;by_cases hv:v=1;{rw[hv,ve hv]};{omega}
  have y7:g=8*128\/16*128<=g:=by
   clear*-pge upp;omega
  have y6:0<=128*D\/k-r+w<=9*128\/11*128<=k-r+w:=by
   by_cases hd:0<=128*D; ·exact Or.inl hd
   obtain⟨u9,h9⟩:=(ng (by omega)).2;clear*-h9;omega
  suffices answer:0<=60*k+59*r-117*e-11*w-58*g+81*i-71*b-234*v+59*(128*D) by
   simp only[y8];linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(60*k+59*r-117*e-11*w-58*g+81*i-71*b-234*v+59*(128*D)):=by clear*-hn;omega
  obtain y6|y6|y6:=y6
  ·linarith only[an,jR,bi,eu,iv,so,y6,upp,wm,wp,wv]
  ·linarith only[an,jR,bi,eu,ii,iv,lo,so,y6,upp,wm]
  ·obtain y7|y7:=y7
   ·linarith only[an,jR,bi,eu,y7,iv,lo,y6,upp,wm,wp,wv]
   ·linarith only[an,jR,bi,eu,y7,iv,lo,so,upp,wm,wp,wv]
def caN:Kc:=⟨17,80,-97,17,-80,291,0,80,155⟩
theorem iaX {j l:ℕ} (lj:l+3<=j) (hl:l=5):caN.afT 10 j l:=by
 refine⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 have y8:(2:ℤ)^l=32:=by rw[hl];decide
 obtain⟨hp0,lo,gg,dd,tt,stp,ng⟩:=Q8 ft lj
 have cs:=ft.cases
 have an:=ft.an
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so₀⟩:=ft.st
 have so:4*v-3*i<=2*k-w:=by clear*-so₀ bn;omega
 simp only[y8,cond_true] at lo gg dd tt stp ng cs
 have mov:0<=D\/k-r+w<=-3*32\/3*32<=k-r+w\/k-r+w=32\/k-r+w= -32:=by
  by_cases hd:0<=D
  ·exact Or.inl hd
  exact Or.inr (ng (by omega)).1
 have⟨pg,pge⟩:=gg
 obtain⟨pt,VP⟩:=tt
 have⟨pd,pde⟩:=dd
 obtain⟨pe,pee⟩:=Int.dvd_of_emod_eq_zero er
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have y2:0<=w \/ -w<=k:=by clear*-zero;omega
  have y4:v<=0\/2<=r/\w<=0:=by clear*-z3 ii iv;omega
  have z6:v<=0\/0<=w\/1-w<=k:=by clear*-z3 ii iv;omega
  have nd:=node g0
  have y1:i+v<=0\/e=0:=by clear*-nd ii vn iv;omega
  have sh:=sharp g0
  have y5:r<=0\/2<=r\/w<=0\/2<=w\/k<=1:=by clear*-sh;omega
  have gp:¬0<g:=by clear*-g0;omega
  suffices answer:0<=17*k+80*r-97*e+17*w-80*g+291*i+80*(32*D)+10*cash by
   simp only[Kc.value,caN,y8,if_neg gp];linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(17*k+80*r-97*e+17*w-80*g+291*i+80*(32*D)+10*cash):=by clear*-hn;omega
  obtain zl|zl:=zl
  ·obtain mov|mov|mov|mov|mov:=mov
   ·obtain zz2|zz2:=y0 e (1:ℤ)
    ·linarith only[jR,g0,ii,mov,pos,rn,zl,zz2]
    ·obtain y5|y5|y5|y5|y5:=y5
     ·obtain zz4|zz4:=y0 pe (0:ℤ)
      ·linarith only[eu,pee,rn,zz4]
      ·linarith only[pee,y5,zz2,zz4]
     ·linarith only[jR,eu,g0,ii,mov,pos,y5,zl]
     ·obtain zz4|zz4:=y0 pe (0:ℤ)
      ·linarith only[eu,pee,rn,zz4]
      ·linarith only[jR,g0,ii,mov,pee,pos,zl,zz4]
     ·linarith only[jR,eu,g0,ii,mov,pos,y5,so,vn,wi]
     ·obtain y1|y1:=y1
      ·obtain zz5|zz5:=y0 pe (0:ℤ)
       ·linarith only[eu,pee,rn,zz5]
       ·linarith only[jR,g0,ii,mov,pee,pos,zl,zz5]
      ·linarith only[y1,zz2]
   ·linarith only[jR,eu,floor,g0,ki,mov,pos,rn,zl]
   ·linarith only[jR,eu,floor,g0,lo,mov,pos,rn,wi]
   ·obtain y1|y1:=y1
    ·linarith only[jR,eu,floor,g0,mov,y1,rn,vn,wi,zl]
    ·linarith only[jR,floor,g0,iv,mov,y1,rn,vn,wi,zl]
   ·linarith only[jR,eu,floor,g0,ki,mov,pos,rn,zl]
  ·obtain y2|y2:=y2
   ·obtain zz2|zz2:=y0 e (1:ℤ)
    ·linarith only[jR,g0,ii,ki,pos,y2,zl,zz2]
    ·obtain y1|y1:=y1
     ·obtain mov|mov|mov|mov|mov:=mov
      ·obtain zz5|zz5:=y0 pe (1:ℤ)
       ·obtain zz6|zz6:=y0 pt (0:ℤ)
        ·linarith only[jR,eu,g0,ki,mov,pee,pos,VP,y2,zz5,zz6]
        ·obtain zz7|zz7:=y0 pe (0:ℤ)
         ·linarith only[eu,pee,rn,zz7]
         ·linarith only[jR,g0,ii,mov,pee,pos,VP,zz6,zz7]
       ·linarith only[jR,eu,g0,ii,ki,mov,pee,pos,y2,zz5]
      ·linarith only[jR,eu,floor,g0,ki,lo,mov,pos,y2]
      ·linarith only[jR,eu,floor,g0,mov,pos,rn,wi,zl]
      ·linarith only[jR,eu,floor,g0,mov,pos,rn,wi,zl]
      ·obtain zz5|zz5:=y0 pe (16:ℤ)
       ·linarith only[eu,g0,ki,mov,y1,pee,vn,y2,zz5]
       ·linarith only[jR,g0,ii,lo,mov,pee,pos,zz5]
     ·linarith only[y1,zz2]
   ·obtain zz2|zz2:=y0 e (1:ℤ)
    ·linarith only[jR,g0,ii,pos,y2,zl,zz2]
    ·obtain zz3|zz3:=y0 pe (0:ℤ)
     ·linarith only[eu,pee,rn,zz3]
     ·obtain mov|mov|mov|mov|mov:=mov
      ·obtain zz5|zz5:=y0 pt (0:ℤ)
       ·linarith only[jR,eu,g0,ii,mov,pos,VP,y2,zz5]
       ·linarith only[jR,g0,ii,mov,pee,pos,VP,zz3,zz5]
      ·linarith only[jR,eu,floor,g0,ki,lo,mov,pos,y2]
      ·linarith only[jR,eu,floor,g0,mov,pos,rn,wi,zl]
      ·linarith only[jR,eu,floor,g0,mov,pos,rn,wi,zl]
      ·obtain zz5|zz5:=y0 pe (16:ℤ)
       ·linarith only[eu,g0,mov,pee,y2,zz5]
       ·linarith only[jR,g0,ii,lo,mov,pee,pos,zz5]
 have gp:0<g:=by omega
 have upp:8*32<=g:=Int.le_of_dvd gp gg
 rcases ht with ⟨gr,HZ,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·suffices answer:0<=17*k+80*r+58*e+17*w-80*g+291*i+80*(32*D)+10*cash by
   simp only[Kc.value,caN,y8,if_pos gp];linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(17*k+80*r+58*e+17*w-80*g+291*i+80*(32*D)+10*cash):=by clear*-hn;omega
  have w3:v<=e:=by clear*-ii iv vn en ve;by_cases hv:v=1;{rw[hv,ve hv]};{omega}
  obtain fd|fd:=fd
  ·linarith only[jR,en,fd,floor,ki,lo,pos,so,upp,vn]
  ·linarith only[jR,en,fd,floor,gr,lo,pos,so,upp,vn]
 ·have w9:v<=0\/2<=r:=by clear*-ii iv vn vr;by_cases hv:v=1;{exact Or.inr (vr hv)};{exact Or.inl (by omega)}
  have w3:v<=e:=by clear*-ii iv vn en ve;by_cases hv:v=1;{rw[hv,ve hv]};{omega}
  obtain⟨gd,gde⟩:=(show 32∣g-32*D from dvd_sub (dvd_trans (dvd_mul_left _ _) gg) dd)
  have M2:0<=32*D:=by have hlo:=ft.lo;rw[un] at hlo;clear*-hlo;omega
  let j5:=pe-16*gd
  have w5:2*j5=r-e-(g-32*D):=by dsimp only[j5];clear*-pee gde;omega
  suffices answer:0<=17*k+80*r+58*e+17*w-80*g+291*i+80*(32*D)+10*cash by
   simp only[Kc.value,caN,y8,if_pos gp];linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(17*k+80*r+58*e+17*w-80*g+291*i+80*(32*D)+10*cash):=by clear*-hn;omega
  linarith only[jR,en,ii,kn,lg,pos,rn]
 ·have z8:v<=0\/a=1:=by clear*-ii iv vn va;by_cases hv:v=1;{exact Or.inr (va hv)};{exact Or.inl (by omega)}
  have w3:v<=e:=by clear*-ii iv vn en ve;by_cases hv:v=1;{rw[hv,ve hv]};{omega}
  have y7:g=8*32\/16*32<=g:=by
   clear*-pge upp;omega
  have y6:0<=32*D\/k-r+w<=9*32\/11*32<=k-r+w:=by
   by_cases hd:0<=32*D; ·exact Or.inl hd
   obtain⟨u9,h9⟩:=(ng (by omega)).2;clear*-h9;omega
  suffices answer:0<=17*k+80*r+58*e+17*w-80*g+291*i+80*(32*D)+10*cash by
   simp only[Kc.value,caN,y8,if_pos gp];linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(17*k+80*r+58*e+17*w-80*g+291*i+80*(32*D)+10*cash):=by clear*-hn;omega
  obtain zz0|zz0:=y0 pe (85:ℤ)
  ·linarith only[an,eu,iv,pee,upp,vn,wm,wv,zz0]
  ·obtain zz1|zz1:=y0 pe (86:ℤ)
   ·obtain y6|y6|y6:=y6
    ·linarith only[an,jR,en,floor,pee,pos,so,y6,vn,wm,wp,zz0]
    ·linarith only[an,jR,eu,lo,pee,pos,so,y6,upp,vn,wm,zz1]
    ·obtain zz3|zz3:=y0 e (1:ℤ)
     ·linarith only[an,iv,pee,upp,vn,wm,wv,zz1,zz3]
     ·obtain y7|y7:=y7
      ·obtain zz5|zz5:=y0 i (1:ℤ)
       ·linarith only[an,jR,floor,y7,lo,pee,y6,wm,wp,zz0,zz3,zz5]
       ·obtain zz6|zz6:=y0 a (2:ℤ)
        ·linarith only[jR,floor,y7,iv,lo,pee,y6,upp,vn,wm,zz0,zz3,zz6]
        ·linarith only[eu,iv,pee,upp,vn,wm,wp,zz1,zz6]
      ·linarith only[an,jR,eu,y7,lo,pee,pos,so,upp,vn,wm,wp,zz1]
   ·obtain y6|y6|y6:=y6
    ·linarith only[an,jR,en,floor,pee,pos,so,y6,vn,wm,wp,zz1]
    ·linarith only[an,jR,en,ii,lo,pos,so,y6,upp,vn,wm]
    ·obtain y7|y7:=y7
     ·obtain zz4|zz4:=y0 a (4:ℤ)
      ·linarith only[jR,en,floor,y7,iv,lo,pee,y6,upp,vn,wm,zz1,zz4]
      ·obtain zz5|zz5:=y0 e (1:ℤ)
       ·obtain zz6|zz6:=y0 pe (87:ℤ)
        ·linarith only[iv,pee,upp,vn,wm,wp,zz4,zz5,zz6]
        ·linarith only[jR,en,floor,y7,lo,pee,pos,y6,upp,wp,zz6]
       ·linarith only[jR,floor,y7,lo,pos,y6,upp,wm,wp,zz4,zz5]
     ·linarith only[an,jR,en,floor,y7,lo,pos,so,upp,vn,wm,wp]
def caM:Kc:=⟨220,300,-501,-16,-300,511,-957,300,635⟩
theorem iaW {j l:ℕ} (lj:l+3<=j) (hl:l=4):caM.bON 13 j l:=by
 refine⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor fee9 low
 have y8:(2:ℤ)^l=16:=by rw[hl];decide
 obtain⟨hp0,lo,gg,dd,tt,stp,ng⟩:=Q8 ft lj
 have cs:=ft.cases
 have an:=ft.an
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so₀⟩:=ft.st
 have so:4*v-3*i<=2*k-w:=by clear*-so₀ bn;omega
 simp only[y8,cond_true] at lo gg dd tt stp ng cs
 have mov:0<=D\/k-r+w<=-3*16\/3*16<=k-r+w\/k-r+w=16\/k-r+w= -16:=by
  by_cases hd:0<=D
  ·exact Or.inl hd
  exact Or.inr (ng (by omega)).1
 have⟨pg,pge⟩:=gg
 obtain⟨pt,VP⟩:=tt
 have⟨pd,pde⟩:=dd
 obtain⟨pe,pee⟩:=Int.dvd_of_emod_eq_zero er
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have y2:0<=w \/ -w<=k:=by clear*-zero;omega
  have y4:v<=0\/2<=r/\w<=0:=by clear*-z3 ii iv;omega
  have z6:v<=0\/0<=w\/1-w<=k:=by clear*-z3 ii iv;omega
  have y3:k<=1\/1<=r\/w<=-1\/1<=w\/1<=i\/1<=v\/7<=cash/\20*k-43<=cash:=by
   clear*-ii vn rn g0 fee9;by_cases ck:2<=k/\r=0/\w=0/\i=0/\v=0
   ·obtain⟨hc,hr,hw,hi,hv⟩:=ck;have:=fee9 hc hr hw g0 hi hv;omega
   omega
  have z0:k<=5\/1<=r\/w<=0\/2<=w\/i<=0\/20*k-54<=cash:=by
   clear*-ii vn rn g0 iv low;by_cases ck:6<=k/\r=0/\w=1/\i=1
   ·obtain⟨hc,hr,hw,hi⟩:=ck;have:=low hc hr hw g0 hi;omega
   omega
  have nd:=node g0
  have y1:i+v<=0\/e=0:=by clear*-nd ii vn iv;omega
  have sh:=sharp g0
  have y5:r<=0\/2<=r\/w<=0\/2<=w\/k<=1:=by clear*-sh;omega
  have gp:¬0<g:=by clear*-g0;omega
  suffices answer:0<=220*k+300*r-501*e-16*w-300*g+511*i-957*v+300*(16*D)+13*cash by
   simp only[Kc.value,caM,y8,if_neg gp];linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(220*k+300*r-501*e-16*w-300*g+511*i-957*v+300*(16*D)+13*cash):=by clear*-hn;omega
  obtain y1|y1:=y1
  ·obtain y2|y2:=y2
   ·obtain mov|mov|mov|mov|mov:=mov
    ·obtain y3|y3|y3|y3|y3|y3|y3:=y3
     ·obtain zz4|zz4:=y0 pe (1:ℤ)
      ·obtain zz5|zz5:=y0 pt (0:ℤ)
       ·linarith only[jR,eu,g0,ki,mov,y1,pee,pos,VP,y2,zz4,zz5]
       ·obtain zz6|zz6:=y0 e (1:ℤ)
        ·linarith only[jR,g0,ii,mov,y1,pos,rn,so,y2,zz6]
        ·obtain zz7|zz7:=y0 w (1:ℤ)
         ·obtain zz8|zz8:=y0 pe (0:ℤ)
          ·linarith only[eu,pee,rn,zz8]
          ·linarith only[jR,g0,ii,mov,y1,pee,pos,VP,zz5,zz6,zz7,zz8]
         ·obtain zz8|zz8:=y0 pt (1:ℤ)
          ·linarith only[eu,y1,pee,VP,so,vn,zz4,zz7,zz8]
          ·linarith only[jR,eu,g0,mov,y1,pos,VP,y3,rn,wi,zz8]
      ·linarith only[jR,eu,g0,ii,mov,y1,pee,pos,so,y2,zz4]
     ·obtain zz4|zz4:=y0 pt (0:ℤ)
      ·linarith only[jR,eu,g0,ki,mov,y1,pos,VP,so,y2,zz4]
      ·obtain zz5|zz5:=y0 w (1:ℤ)
       ·linarith only[jR,eu,g0,ii,mov,y1,pos,VP,y3,zz4,zz5]
       ·obtain zz6|zz6:=y0 pe (1:ℤ)
        ·obtain zz7|zz7:=y0 pt (1:ℤ)
         ·linarith only[eu,y1,pee,VP,so,vn,zz5,zz6,zz7]
         ·linarith only[jR,eu,floor,g0,ii,mov,y1,VP,y3,wi,zz7]
        ·linarith only[jR,eu,g0,ii,mov,y1,pee,pos,so,zz5,zz6]
     ·linarith only[y3,y2]
     ·obtain zz4|zz4:=y0 pt (1:ℤ)
      ·linarith only[jR,eu,g0,mov,y1,pos,VP,y3,so,vn,zz4]
      ·linarith only[jR,eu,floor,g0,ii,mov,y1,VP,y3,wi,zz4]
     ·linarith only[y1,y3,vn]
     ·linarith only[ii,y1,y3]
     ·obtain zz4|zz4:=y0 pe (0:ℤ)
      ·linarith only[eu,pee,rn,zz4]
      ·obtain zz5|zz5:=y0 pt (0:ℤ)
       ·linarith only[jR,eu,g0,ki,mov,y1,VP,y3,so,y2,zz5]
       ·obtain zz6|zz6:=y0 w (1:ℤ)
        ·linarith only[jR,g0,ii,mov,y1,pee,VP,y3,so,zz4,zz5,zz6]
        ·obtain zz7|zz7:=y0 pe (1:ℤ)
         ·obtain zz8|zz8:=y0 pt (1:ℤ)
          ·linarith only[eu,y1,pee,VP,so,vn,zz6,zz7,zz8]
          ·linarith only[jR,eu,g0,ii,mov,y1,VP,y3,wi,zz6,zz8]
         ·linarith only[jR,eu,g0,ii,mov,y1,pee,y3,so,zz6,zz7]
    ·linarith only[jR,eu,g0,ki,lo,mov,y1,pos,so,y2]
    ·linarith only[jR,eu,floor,g0,ii,lo,mov,y1,rn,wi]
    ·obtain y3|y3|y3|y3|y3|y3|y3:=y3
     ·linarith only[g0,mov,y1,y3,vn,wi]
     ·obtain y5|y5|y5|y5|y5:=y5
      ·linarith only[y3,y5]
      ·obtain zz5|zz5:=y0 e (1:ℤ)
       ·linarith only[jR,floor,g0,ii,lo,mov,y1,y5,wi,zz5]
       ·obtain zz6|zz6:=y0 pe (1:ℤ)
        ·linarith only[eu,pee,y5,zz6]
        ·linarith only[jR,eu,floor,g0,ii,lo,mov,y1,pee,wi,zz6]
      ·linarith only[jR,eu,floor,g0,ii,lo,mov,y1,y3,y5]
      ·obtain zz5|zz5:=y0 e (1:ℤ)
       ·linarith only[jR,floor,g0,ii,lo,mov,y1,y5,wi,zz5]
       ·obtain zz6|zz6:=y0 pe (1:ℤ)
        ·linarith only[eu,y1,pee,y5,vn,wi,zz6]
        ·linarith only[jR,eu,floor,g0,ii,lo,mov,y1,pee,wi,zz6]
      ·linarith only[g0,mov,y1,y5,vn,wi]
     ·linarith only[y3,y2]
     ·obtain y5|y5|y5|y5|y5:=y5
      ·linarith only[y1,y3,y5,vn,wi]
      ·obtain zz5|zz5:=y0 e (1:ℤ)
       ·linarith only[jR,floor,g0,ii,lo,mov,y1,y5,wi,zz5]
       ·obtain zz6|zz6:=y0 pe (1:ℤ)
        ·linarith only[eu,pee,y5,zz6]
        ·linarith only[jR,eu,floor,g0,ii,lo,mov,y1,pee,wi,zz6]
      ·linarith only[y3,y5]
      ·obtain zz5|zz5:=y0 e (1:ℤ)
       ·linarith only[jR,floor,g0,ii,lo,mov,y1,y5,wi,zz5]
       ·obtain zz6|zz6:=y0 pe (1:ℤ)
        ·linarith only[eu,y1,pee,y5,vn,wi,zz6]
        ·linarith only[jR,eu,floor,g0,ii,lo,mov,y1,pee,wi,zz6]
      ·linarith only[g0,mov,y1,y5,vn,wi]
     ·linarith only[y1,y3,vn]
     ·linarith only[ii,y1,y3]
     ·linarith only[jR,eu,g0,ii,lo,mov,y1,y3,rn,wi]
    ·obtain zz3|zz3:=y0 e (1:ℤ)
     ·linarith only[jR,g0,ki,lo,mov,y1,pos,so,y2,zz3]
     ·obtain zz4|zz4:=y0 pe (8:ℤ)
      ·linarith only[eu,g0,ki,mov,y1,pee,vn,y2,zz4]
      ·obtain zz5|zz5:=y0 w (1:ℤ)
       ·linarith only[jR,g0,ii,lo,mov,y1,pee,pos,zz3,zz4,zz5]
       ·linarith only[jR,eu,g0,lo,mov,y1,pos,so,vn,zz5]
   ·obtain zl|zl:=zl
    ·obtain mov|mov|mov|mov|mov:=mov
     ·obtain zz4|zz4:=y0 e (1:ℤ)
      ·linarith only[jR,g0,ii,mov,y1,pos,rn,so,y2,zz4]
      ·obtain zz5|zz5:=y0 pe (0:ℤ)
       ·linarith only[eu,pee,rn,zz5]
       ·obtain zz6|zz6:=y0 pt (0:ℤ)
        ·linarith only[jR,eu,floor,g0,ii,y1,VP,so,y2,zl,zz6]
        ·obtain zz7|zz7:=y0 w (1:ℤ)
         ·linarith only[jR,g0,ii,mov,y1,pee,pos,zl,zz4,zz5,zz7]
         ·obtain zz8|zz8:=y0 pt (1:ℤ)
          ·linarith only[jR,eu,g0,mov,y1,pos,VP,so,vn,zz7,zz8]
          ·linarith only[jR,eu,floor,g0,ii,mov,y1,VP,wi,zz7,zz8]
     ·linarith only[jR,eu,floor,g0,ii,mov,y1,so,y2,zl]
     ·linarith only[jR,eu,floor,g0,ii,lo,mov,y1,rn,wi]
     ·obtain y3|y3|y3|y3|y3|y3|y3:=y3
      ·linarith only[g0,mov,y1,y3,vn,wi]
      ·obtain y5|y5|y5|y5|y5:=y5
       ·linarith only[y3,y5]
       ·obtain zz6|zz6:=y0 e (1:ℤ)
        ·linarith only[jR,floor,g0,ii,mov,y1,y5,wi,zl,zz6]
        ·obtain zz7|zz7:=y0 pe (1:ℤ)
         ·linarith only[eu,pee,y5,zz7]
         ·linarith only[jR,eu,floor,g0,ii,mov,y1,pee,wi,zl,zz7]
       ·linarith only[jR,eu,floor,g0,ii,mov,y1,y3,y5,zl]
       ·obtain zz6|zz6:=y0 e (1:ℤ)
        ·linarith only[jR,floor,g0,ii,mov,y1,y5,wi,zl,zz6]
        ·obtain zz7|zz7:=y0 pe (1:ℤ)
         ·linarith only[eu,y1,pee,y5,vn,wi,zz7]
         ·linarith only[jR,eu,floor,g0,ii,mov,y1,pee,wi,zl,zz7]
       ·linarith only[g0,mov,y1,y5,vn,wi]
      ·obtain zz5|zz5:=y0 e (1:ℤ)
       ·linarith only[jR,floor,g0,ii,mov,y1,y3,rn,zl,zz5]
       ·obtain zz6|zz6:=y0 pe (0:ℤ)
        ·linarith only[eu,pee,rn,zz6]
        ·linarith only[jR,floor,g0,ii,mov,y1,pee,y3,zl,zz5,zz6]
      ·obtain y5|y5|y5|y5|y5:=y5
       ·linarith only[y1,y3,y5,vn,wi]
       ·obtain zz6|zz6:=y0 e (1:ℤ)
        ·linarith only[jR,floor,g0,ii,mov,y1,y5,wi,zl,zz6]
        ·obtain zz7|zz7:=y0 pe (1:ℤ)
         ·linarith only[eu,pee,y5,zz7]
         ·linarith only[jR,eu,floor,g0,ii,mov,y1,pee,wi,zl,zz7]
       ·linarith only[y3,y5]
       ·obtain zz6|zz6:=y0 e (1:ℤ)
        ·linarith only[jR,floor,g0,ii,mov,y1,y5,wi,zl,zz6]
        ·obtain zz7|zz7:=y0 pe (1:ℤ)
         ·linarith only[eu,y1,pee,y5,vn,wi,zz7]
         ·linarith only[jR,eu,floor,g0,ii,mov,y1,pee,wi,zl,zz7]
       ·linarith only[g0,mov,y1,y5,vn,wi]
      ·linarith only[y1,y3,vn]
      ·linarith only[ii,y1,y3]
      ·linarith only[jR,eu,g0,ii,mov,y1,y3,rn,wi,zl]
     ·linarith only[jR,eu,floor,g0,ii,mov,y1,so,y2,zl]
    ·obtain zz3|zz3:=y0 e (1:ℤ)
     ·linarith only[jR,g0,ii,y1,pos,so,y2,zl,zz3]
     ·obtain zz4|zz4:=y0 pe (0:ℤ)
      ·linarith only[eu,pee,rn,zz4]
      ·obtain zz5|zz5:=y0 pt (0:ℤ)
       ·obtain zz6|zz6:=y0 pe (9:ℤ)
        ·obtain zz7|zz7:=y0 pe (8:ℤ)
         ·linarith only[eu,pee,VP,y2,zz5,zz7]
         ·obtain zz8|zz8:=y0 w (1:ℤ)
          ·obtain mov|mov|mov|mov|mov:=mov
           ·linarith only[jR,eu,floor,g0,ii,mov,y1,pee,so,y2,zz7]
           ·linarith only[eu,g0,mov,pee,y2,zz6]
           ·linarith only[jR,eu,floor,g0,ii,mov,y1,pee,so,zl,zz7]
           ·linarith only[jR,eu,floor,g0,ii,mov,y1,pee,so,zl,zz7]
           ·linarith only[jR,g0,ii,lo,mov,y1,pee,pos,zz3,zz7,zz8]
          ·linarith only[eu,y1,pee,VP,so,vn,zz5,zz6,zz8]
        ·linarith only[jR,eu,g0,ii,lo,y1,pee,pos,so,y2,zz6]
       ·obtain zz6|zz6:=y0 w (1:ℤ)
        ·linarith only[jR,g0,ii,y1,pee,pos,VP,zl,zz3,zz4,zz5,zz6]
        ·linarith only[jR,eu,g0,y1,pos,so,vn,zl,zz6]
  ·obtain zl|zl:=zl
   ·obtain z0|z0|z0|z0|z0|z0:=z0
    ·obtain mov|mov|mov|mov|mov:=mov
     ·obtain y4|y4:=y4
      ·linarith only[jR,g0,ii,mov,y1,pos,rn,so,y4,zl]
      ·linarith only[jR,g0,ii,iv,mov,y1,pos,so,y4,zl]
     ·linarith only[jR,floor,g0,ii,iv,ki,mov,y1,rn,zl]
     ·linarith only[jR,g0,iv,lo,z0,mov,y1,pos,rn,wi]
     ·linarith only[g0,iv,z0,mov,vn,wi]
     ·linarith only[jR,floor,g0,ii,iv,mov,y1,rn,so,zl]
    ·obtain y5|y5|y5|y5|y5:=y5
     ·linarith only[z0,y5]
     ·obtain y4|y4:=y4
      ·obtain mov|mov|mov|mov|mov:=mov
       ·linarith only[jR,g0,ii,mov,y1,pos,y5,so,y4,zl]
       ·linarith only[jR,floor,g0,iv,ki,mov,y1,y5,y4,zl]
       ·linarith only[jR,floor,g0,iv,lo,mov,y1,y5,y4,wi]
       ·linarith only[jR,floor,g0,iv,mov,y1,y5,y4,wi,zl]
       ·linarith only[jR,floor,g0,ki,mov,y1,pos,y5,y4,zl]
      ·obtain mov|mov|mov|mov|mov:=mov
       ·linarith only[jR,g0,ii,iv,mov,y1,pos,y5,so,zl]
       ·linarith only[jR,floor,g0,ii,iv,mov,y1,y5,so,zl]
       ·linarith only[jR,floor,g0,ii,iv,lo,mov,y1,y5,wi]
       ·linarith only[jR,floor,g0,ii,iv,mov,y1,y5,y4,zl]
       ·linarith only[jR,floor,g0,ii,iv,mov,y1,y5,so,zl]
     ·obtain y4|y4:=y4
      ·linarith only[jR,floor,g0,ii,z0,y1,pos,y5,y4,zl]
      ·obtain mov|mov|mov|mov|mov:=mov
       ·linarith only[jR,g0,ii,iv,mov,y1,pos,so,y4,zl]
       ·linarith only[jR,floor,g0,ii,iv,mov,y1,so,y4,zl]
       ·linarith only[jR,floor,g0,ii,iv,lo,mov,y1,y4,wi]
       ·linarith only[jR,floor,g0,ii,iv,mov,y1,y5,y4,zl]
       ·linarith only[jR,floor,g0,ii,iv,mov,y1,so,y4,zl]
     ·obtain mov|mov|mov|mov|mov:=mov
      ·linarith only[jR,g0,ii,iv,mov,y1,pos,y5,so,wi]
      ·linarith only[jR,g0,iv,ki,mov,y1,pos,y5,so,zl]
      ·linarith only[jR,floor,g0,ii,iv,lo,mov,y1,y5,wi]
      ·obtain zz5|zz5:=y0 pe (1:ℤ)
       ·linarith only[z0,y1,pee,zz5]
       ·obtain y4|y4:=y4
        ·linarith only[jR,floor,g0,iv,mov,y1,pee,y4,wi,zl,zz5]
        ·linarith only[y5,y4]
      ·linarith only[jR,g0,iv,ki,mov,y1,pos,y5,so,zl]
     ·obtain y4|y4:=y4
      ·linarith only[jR,g0,ii,z0,y1,pos,y5,y4,wi,zl]
      ·linarith only[jR,g0,iv,y1,pos,y5,so,y4,zl]
    ·obtain y4|y4:=y4
     ·obtain y3|y3|y3|y3|y3|y3|y3:=y3
      ·obtain mov|mov|mov|mov|mov:=mov
       ·linarith only[jR,g0,ii,mov,y1,pos,rn,so,y4,zl]
       ·linarith only[jR,floor,g0,iv,ki,mov,y1,rn,y4,zl]
       ·linarith only[g0,z0,mov,y3,rn]
       ·linarith only[g0,z0,mov,y3,rn]
       ·linarith only[jR,floor,g0,ki,mov,y1,pos,rn,y4,zl]
      ·linarith only[jR,floor,g0,ii,z0,y1,pos,y3,y4,zl]
      ·linarith only[jR,floor,g0,ii,y1,pos,y3,rn,y4,zl]
      ·linarith only[z0,y3]
      ·obtain mov|mov|mov|mov|mov:=mov
       ·linarith only[jR,g0,z0,mov,y1,pos,y3,rn,y4,zl]
       ·linarith only[jR,floor,g0,iv,ki,mov,y1,rn,y4,zl]
       ·linarith only[jR,floor,g0,iv,lo,mov,y1,rn,y4,wi]
       ·linarith only[jR,floor,g0,z0,mov,y1,y3,rn,y4,zl]
       ·linarith only[jR,floor,g0,ki,mov,y1,pos,rn,y4,zl]
      ·linarith only[y3,y4]
      ·obtain mov|mov|mov|mov|mov:=mov
       ·linarith only[jR,g0,ii,mov,y1,y3,rn,so,y4,zl]
       ·linarith only[jR,floor,g0,iv,ki,mov,y1,rn,y4,zl]
       ·linarith only[jR,g0,ii,lo,mov,y1,y3,rn,y4,wi]
       ·linarith only[jR,g0,ii,mov,y1,y3,rn,y4,wi,zl]
       ·linarith only[jR,floor,g0,ki,mov,y1,y3,rn,y4,zl]
     ·obtain mov|mov|mov|mov|mov:=mov
      ·linarith only[jR,g0,ii,iv,mov,y1,pos,so,y4,zl]
      ·linarith only[jR,floor,g0,ii,iv,mov,y1,so,y4,zl]
      ·linarith only[jR,floor,g0,ii,iv,lo,mov,y1,y4,wi]
      ·linarith only[jR,floor,g0,ii,iv,z0,mov,y1,y4,zl]
      ·linarith only[jR,floor,g0,ii,iv,mov,y1,so,y4,zl]
    ·obtain mov|mov|mov|mov|mov:=mov
     ·linarith only[jR,g0,ii,iv,z0,mov,y1,pos,so,wi]
     ·linarith only[jR,g0,iv,ki,z0,mov,y1,pos,so,zl]
     ·linarith only[jR,floor,g0,ii,iv,lo,z0,mov,y1,wi]
     ·obtain zz4|zz4:=y0 pe (1:ℤ)
      ·linarith only[iv,z0,y1,pee,vn,wi,zz4]
      ·obtain y4|y4:=y4
       ·linarith only[jR,floor,g0,iv,mov,y1,pee,y4,wi,zl,zz4]
       ·linarith only[z0,y4]
     ·linarith only[jR,g0,iv,ki,z0,mov,y1,pos,so,zl]
    ·obtain y4|y4:=y4
     ·obtain mov|mov|mov|mov|mov:=mov
      ·linarith only[jR,g0,ii,mov,y1,pos,rn,so,y4,zl]
      ·linarith only[jR,floor,g0,iv,ki,mov,y1,rn,y4,zl]
      ·linarith only[jR,floor,g0,iv,lo,mov,y1,rn,y4,wi]
      ·obtain y3|y3|y3|y3|y3|y3|y3:=y3
       ·linarith only[g0,z0,mov,y3,wi]
       ·linarith only[jR,floor,g0,z0,mov,y1,y3,y4,wi,zl]
       ·linarith only[jR,floor,g0,ii,mov,y1,y3,rn,y4,zl]
       ·linarith only[jR,floor,g0,z0,mov,y1,y3,y4,wi,zl]
       ·linarith only[z0,y3]
       ·linarith only[y3,y4]
       ·linarith only[jR,g0,ii,mov,y1,y3,rn,y4,wi,zl]
      ·linarith only[jR,floor,g0,ki,mov,y1,pos,rn,y4,zl]
     ·obtain mov|mov|mov|mov|mov:=mov
      ·linarith only[jR,g0,ii,iv,mov,y1,pos,so,y4,zl]
      ·linarith only[jR,floor,g0,ii,iv,mov,y1,so,y4,zl]
      ·linarith only[jR,floor,g0,ii,iv,lo,mov,y1,y4,wi]
      ·linarith only[jR,floor,g0,ii,iv,mov,y1,y4,zl]
      ·linarith only[jR,floor,g0,ii,iv,mov,y1,so,y4,zl]
    ·obtain y4|y4:=y4
     ·obtain mov|mov|mov|mov|mov:=mov
      ·linarith only[jR,g0,ii,mov,y1,pos,rn,so,y4,zl]
      ·linarith only[jR,floor,g0,iv,ki,mov,y1,rn,y4,zl]
      ·linarith only[jR,g0,ii,lo,z0,mov,y1,rn,y4,wi]
      ·linarith only[jR,g0,ii,z0,mov,y1,rn,y4,wi,zl]
      ·linarith only[jR,floor,g0,ki,mov,y1,pos,rn,y4,zl]
     ·linarith only[jR,g0,ii,iv,z0,y1,pos,y4,zl]
   ·obtain y2|y2:=y2
    ·obtain y4|y4:=y4
     ·obtain mov|mov|mov|mov|mov:=mov
      ·linarith only[jR,g0,mov,y1,pos,rn,so,y4,y2,zl]
      ·linarith only[jR,g0,iv,ki,lo,mov,y1,pos,so,y2]
      ·linarith only[jR,floor,g0,iv,mov,y1,rn,y4,wi,zl]
      ·linarith only[jR,floor,g0,mov,y1,pos,rn,y4,wi,zl]
      ·obtain zz5|zz5:=y0 i (1:ℤ)
       ·linarith only[jR,g0,ki,y1,pos,so,y2,zl,zz5]
       ·obtain zz6|zz6:=y0 pe (8:ℤ)
        ·linarith only[g0,iv,ki,mov,y1,pee,vn,y2,zz6]
        ·linarith only[jR,g0,lo,mov,y1,pee,pos,so,y4,zz5,zz6]
     ·obtain zz4|zz4:=y0 v (1:ℤ)
      ·obtain zz5|zz5:=y0 i (1:ℤ)
       ·linarith only[jR,g0,ki,y1,pos,so,y2,zl,zz5]
       ·obtain zz6|zz6:=y0 pe (8:ℤ)
        ·obtain mov|mov|mov|mov|mov:=mov
         ·linarith only[jR,g0,mov,y1,pos,so,y4,y2,zz4,zz5]
         ·linarith only[jR,g0,iv,ki,lo,mov,y1,pos,so,y2]
         ·linarith only[jR,floor,g0,iv,mov,y1,y4,wi,zl,zz4]
         ·linarith only[jR,floor,g0,mov,y1,y4,wi,zl,zz4]
         ·linarith only[g0,iv,ki,mov,y1,pee,vn,y2,zz6]
        ·linarith only[jR,g0,ki,lo,y1,pee,pos,y4,zz4,zz5,zz6]
      ·linarith only[jR,g0,iv,y1,pos,so,y2,zl,zz4]
    ·obtain y4|y4:=y4
     ·linarith only[jR,g0,ii,y1,pos,so,y4,y2,zl]
     ·obtain z6|z6|z6:=z6
      ·linarith only[jR,g0,ii,y1,pos,so,z6,y2,zl]
      ·obtain zz5|zz5:=y0 v (1:ℤ)
       ·linarith only[jR,g0,y1,pos,so,z6,y2,zl,zz5]
       ·linarith only[jR,g0,iv,y1,pos,so,z6,zl,zz5]
      ·obtain zz5|zz5:=y0 v (1:ℤ)
       ·linarith only[jR,g0,ii,y1,pos,z6,y4,zl,zz5]
       ·obtain zz6|zz6:=y0 pe (9:ℤ)
        ·obtain mov|mov|mov|mov|mov:=mov
         ·linarith only[jR,g0,ii,iv,mov,y1,pos,so,z6,y4]
         ·linarith only[g0,mov,y1,pee,z6,zz6]
         ·linarith only[jR,floor,g0,ii,iv,mov,y1,y4,wi,zl]
         ·linarith only[jR,floor,g0,ii,iv,mov,y1,y4,wi,zl]
         ·linarith only[g0,mov,y1,pee,z6,zz6]
        ·linarith only[jR,g0,ii,iv,lo,y1,pee,pos,so,z6,zz6]
 have gp:0<g:=by omega
 have upp:8*16<=g:=Int.le_of_dvd gp gg
 rcases ht with ⟨gr,HZ,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·suffices answer:0<=220*k+300*r+134*e-16*w-300*g+511*i-957*v+300*(16*D)+13*cash by
   simp only[Kc.value,caM,y8,if_pos gp];linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(220*k+300*r+134*e-16*w-300*g+511*i-957*v+300*(16*D)+13*cash):=by clear*-hn;omega
  have w3:v<=e:=by clear*-ii iv vn en ve;by_cases hv:v=1;{rw[hv,ve hv]};{omega}
  obtain fd|fd:=fd
  ·linarith only[jR,fd,floor,ii,iv,ki,lo,so,upp,w3]
  ·linarith only[jR,fd,floor,gr,iv,lo,pos,so,upp,w3]
 ·have w9:v<=0\/2<=r:=by clear*-ii iv vn vr;by_cases hv:v=1;{exact Or.inr (vr hv)};{exact Or.inl (by omega)}
  have w3:v<=e:=by clear*-ii iv vn en ve;by_cases hv:v=1;{rw[hv,ve hv]};{omega}
  obtain⟨gd,gde⟩:=(show 16∣g-16*D from dvd_sub (dvd_trans (dvd_mul_left _ _) gg) dd)
  have M2:0<=16*D:=by have hlo:=ft.lo;rw[un] at hlo;clear*-hlo;omega
  let j5:=pe-8*gd
  have w5:2*j5=r-e-(g-16*D):=by dsimp only[j5];clear*-pee gde;omega
  suffices answer:0<=220*k+300*r+134*e-16*w-300*g+511*i-957*v+300*(16*D)+13*cash by
   simp only[Kc.value,caM,y8,if_pos gp];linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(220*k+300*r+134*e-16*w-300*g+511*i-957*v+300*(16*D)+13*cash):=by clear*-hn;omega
  obtain zz0|zz0:=y0 j5 (0:ℤ)
  ·linarith only[jR,w5,eu,iv,kn,lg,pos,rn,so,zz0]
  ·obtain w9|w9:=w9
   ·linarith only[jR,w5,kn,lg,pos,rn,so,w3,w9,zz0]
   ·obtain zz2|zz2:=y0 e (1:ℤ)
    ·linarith only[jR,w5,kn,lg,pos,so,w3,w9,zz0,zz2]
    ·obtain zz3|zz3:=y0 v (1:ℤ)
     ·linarith only[jR,w5,ii,kn,pos,so,w9,zz0,zz2,zz3]
     ·obtain zz4|zz4:=y0 j5 (1:ℤ)
      ·obtain zz5|zz5:=y0 gd (1:ℤ)
       ·linarith only[w5,eu,gde,w9,zz4,zz5]
       ·linarith only[jR,w5,floor,gde,iv,kn,pos,so,w3,zz0,zz5]
      ·linarith only[jR,w5,ii,iv,kn,pos,so,w3,w9,zz4]
 ·have z8:v<=0\/a=1:=by clear*-ii iv vn va;by_cases hv:v=1;{exact Or.inr (va hv)};{exact Or.inl (by omega)}
  have w3:v<=e:=by clear*-ii iv vn en ve;by_cases hv:v=1;{rw[hv,ve hv]};{omega}
  have y7:g=8*16\/16*16<=g:=by
   clear*-pge upp;omega
  have y6:0<=16*D\/k-r+w<=9*16\/11*16<=k-r+w:=by
   by_cases hd:0<=16*D; ·exact Or.inl hd
   obtain⟨u9,h9⟩:=(ng (by omega)).2;clear*-h9;omega
  suffices answer:0<=220*k+300*r+134*e-16*w-300*g+511*i-957*v+300*(16*D)+13*cash by
   simp only[Kc.value,caM,y8,if_pos gp];linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(220*k+300*r+134*e-16*w-300*g+511*i-957*v+300*(16*D)+13*cash):=by clear*-hn;omega
  obtain y6|y6|y6:=y6
  ·linarith only[an,jR,floor,iv,pos,so,y6,upp,w3,wm,wv]
  ·linarith only[an,jR,ii,iv,lo,pos,so,y6,upp,w3,wm]
  ·obtain z8|z8:=z8
   ·obtain y7|y7:=y7
    ·obtain zz3|zz3:=y0 i (1:ℤ)
     ·obtain zz4|zz4:=y0 pe (43:ℤ)
      ·linarith only[an,eu,pee,upp,wm,wp,zz3,zz4]
      ·obtain zz5|zz5:=y0 a (2:ℤ)
       ·linarith only[jR,en,floor,y7,ii,lo,pee,y6,upp,w3,wm,zz4,zz5]
       ·obtain zz6|zz6:=y0 pe (44:ℤ)
        ·obtain zz7|zz7:=y0 e (1:ℤ)
         ·linarith only[pee,upp,wm,wp,zz3,zz5,zz6,zz7]
         ·linarith only[jR,floor,y7,lo,pee,y6,upp,z8,wp,zz3,zz4,zz7]
        ·linarith only[jR,floor,y7,lo,pee,pos,y6,upp,z8,w3,wp,zz6]
     ·obtain zz4|zz4:=y0 pe (43:ℤ)
      ·linarith only[an,jR,y7,lo,pee,pos,y6,upp,vn,wm,wv,zz3,zz4]
      ·linarith only[jR,y7,lo,pee,pos,y6,upp,z8,w3,wp,zz3,zz4]
    ·linarith only[an,jR,floor,y7,lo,pos,so,upp,z8,w3,wm,wv]
   ·obtain y7|y7:=y7
    ·obtain zz3|zz3:=y0 i (1:ℤ)
     ·obtain zz4|zz4:=y0 v (1:ℤ)
      ·obtain zz5|zz5:=y0 pe (43:ℤ)
       ·linarith only[eu,pee,upp,z8,wm,wp,zz3,zz5]
       ·linarith only[jR,en,floor,y7,ii,lo,pee,y6,upp,z8,w3,wm,zz5]
      ·linarith only[jR,floor,y7,lo,y6,upp,z8,w3,wm,wv,zz3,zz4]
     ·obtain zz4|zz4:=y0 pe (43:ℤ)
      ·linarith only[jR,eu,lo,pee,pos,y6,upp,z8,wm,wp,wv,zz3,zz4]
      ·linarith only[jR,y7,iv,lo,pee,pos,y6,upp,z8,w3,wm,zz3,zz4]
    ·linarith only[jR,floor,y7,iv,lo,pos,so,upp,z8,w3,wm,wv]
def caO:Kc:=⟨845396,1154604,-1371439,-51886,-1154600,2279847,-3634330,1154602,0⟩
theorem iaY {j l:ℕ} (lj:l+3<=j) (hl:4<=l):caO.bON 42342 j l:=by
 refine⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor fee9 low
 have U3:(16:ℤ)∣(2:ℤ)^l:=pow_dvd_pow (2:ℤ) hl
 have⟨hp,hpe⟩:=U3
 have lh:(16:ℤ)<=(2:ℤ)^l:=Int.le_of_dvd (by positivity) ⟨hp,hpe⟩
 obtain⟨hp0,lo,gg,dd,tt,stp,ng⟩:=Q8 ft lj
 have cs:=ft.cases
 have an:=ft.an
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so₀⟩:=ft.st
 have so:4*v-3*i<=2*k-w:=by clear*-so₀ bn;omega
 simp only[cond_true] at cs
 have mov:0<=(2:ℤ)^l*D\/k-r+w<=-3*(2:ℤ)^l\/3*(2:ℤ)^l<=k-r+w\/k-r+w=(2:ℤ)^l\/k-r+w= -(2:ℤ)^l:=by
  by_cases hd:0<=(2:ℤ)^l*D
  ·exact Or.inl hd
  exact Or.inr (ng (lt_of_not_ge hd)).1
 have hi9:k-r+w=0\/k-r+w<=-(2:ℤ)^l\/(2:ℤ)^l<=k-r+w:=by clear*-stp;omega
 have⟨pg,pge⟩:=(show (128:ℤ)∣g from (show (8:ℤ)*16∣8*(2:ℤ)^l from mul_dvd_mul_left _ U3).trans gg)
 obtain⟨pt,VP⟩:=U3.trans tt
 have⟨pd,pde⟩:=U3.trans dd
 obtain⟨pe,pee⟩:=Int.dvd_of_emod_eq_zero er
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have y2:0<=w \/ -w<=k:=by clear*-zero;omega
  have y4:v<=0\/2<=r/\w<=0:=by clear*-z3 ii iv;omega
  have z6:v<=0\/0<=w\/1-w<=k:=by clear*-z3 ii iv;omega
  have y3:k<=1\/1<=r\/w<=-1\/1<=w\/1<=i\/1<=v\/7<=cash/\20*k-43<=cash:=by
   clear*-ii vn rn g0 fee9;by_cases ck:2<=k/\r=0/\w=0/\i=0/\v=0
   ·obtain⟨hc,hr,hw,hi,hv⟩:=ck;have:=fee9 hc hr hw g0 hi hv;omega
   omega
  have z0:k<=5\/1<=r\/w<=0\/2<=w\/i<=0\/20*k-54<=cash:=by
   clear*-ii vn rn g0 iv low;by_cases ck:6<=k/\r=0/\w=1/\i=1
   ·obtain⟨hc,hr,hw,hi⟩:=ck;have:=low hc hr hw g0 hi;omega
   omega
  have nd:=node g0
  have y1:i+v<=0\/e=0:=by clear*-nd ii vn iv;omega
  have sh:=sharp g0
  have y5:r<=0\/2<=r\/w<=0\/2<=w\/k<=1:=by clear*-sh;omega
  have gp:¬0<g:=by clear*-g0;omega
  suffices answer:0<=845396*k+1154604*r-1371439*e-51886*w-1154600*g+2279847*i-3634330*v+1154602*((2:ℤ)^l*D)+42342*cash by
   simp only[Kc.value,caO,if_neg gp];linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(845396*k+1154604*r-1371439*e-51886*w-1154600*g+2279847*i-3634330*v+1154602*((2:ℤ)^l*D)+42342*cash):=by clear*-hn;omega
  let w2:=pe+8*pt
  have w7:2*w2=k+w-e:=by unfold w2;clear*-pee VP;omega
  obtain zl|zl:=zl
  ·obtain hi9|hi9|hi9:=hi9
   ·obtain zz2|zz2:=y0 w2 (0:ℤ)
    ·linarith only[eu,hi9,w7,rn,zz2]
    ·obtain y2|y2:=y2
     ·obtain y4|y4:=y4
      ·linarith only[an,jR,bi,bn,en,eu,floor,g0,hi9,hpe,ii,iv,ki,lh,lo,w7,pee,pos,rn,so,vn,y4,wi,y2,zl,zz2]
      ·obtain y1|y1:=y1
       ·linarith only[jR,eu,g0,hi9,ii,y1,pos,y4,zl]
       ·linarith only[jR,g0,hi9,iv,y1,pos,so,y4,y2,zl]
     ·obtain y4|y4:=y4
      ·linarith only[an,jR,bi,bn,en,eu,floor,g0,hi9,hpe,ii,iv,ki,lh,lo,w7,pee,pos,rn,so,vn,y4,wi,y2,zl,zz2]
      ·obtain y1|y1:=y1
       ·linarith only[jR,eu,g0,hi9,ii,y1,pos,y4,zl]
       ·linarith only[jR,g0,hi9,ii,iv,y1,pos,so,y4,zl]
   ·linarith only[jR,eu,floor,g0,hi9,ii,iv,ki,lh,rn,zl]
   ·obtain y3|y3|y3|y3|y3|y3|y3:=y3
    ·linarith only[hi9,iv,lh,y3,vn,wi]
    ·obtain y5|y5|y5|y5|y5:=y5
     ·linarith only[y3,y5]
     ·obtain zz4|zz4:=y0 w2 (9:ℤ)
      ·linarith only[eu,hi9,lh,w7,y5,zz4]
      ·obtain y4|y4:=y4
       ·obtain zz6|zz6:=y0 e (1:ℤ)
        ·linarith only[jR,floor,g0,iv,w7,y5,y4,wi,zl,zz4,zz6]
        ·obtain mov|mov|mov|mov|mov:=mov
         ·linarith only[jR,eu,floor,g0,hi9,lh,mov,w7,pos,y4,wi,zz4]
         ·linarith only[hi9,lh,mov]
         ·linarith only[jR,eu,floor,g0,iv,lh,lo,mov,y5,y4,wi]
         ·obtain zz8|zz8:=y0 pe (1:ℤ)
          ·linarith only[eu,pee,y5,zz8]
          ·linarith only[jR,eu,floor,g0,iv,w7,pee,y4,wi,zl,zz4,zz8]
         ·linarith only[hi9,lh,mov]
       ·obtain y1|y1:=y1
        ·linarith only[jR,eu,floor,g0,ii,y1,w7,y5,y4,zl,zz4]
        ·linarith only[jR,floor,g0,ii,iv,y1,w7,y5,y4,zl,zz4]
     ·obtain y4|y4:=y4
      ·linarith only[jR,eu,floor,g0,hi9,ii,lh,y3,y5,y4,zl]
      ·obtain y1|y1:=y1
       ·linarith only[jR,eu,floor,g0,hi9,ii,lh,y1,y5,y4,zl]
       ·linarith only[jR,floor,g0,hi9,ii,iv,lh,y1,y5,y4,zl]
     ·obtain zz4|zz4:=y0 w2 (9:ℤ)
      ·obtain y1|y1:=y1
       ·linarith only[eu,hi9,lh,y1,w7,y5,vn,wi,zz4]
       ·linarith only[hi9,lh,y1,w7,y3,zz4]
      ·obtain y4|y4:=y4
       ·obtain zz6|zz6:=y0 e (1:ℤ)
        ·obtain zz7|zz7:=y0 i (1:ℤ)
         ·linarith only[jR,floor,g0,w7,y5,y4,wi,zl,zz4,zz6,zz7]
         ·obtain zz8|zz8:=y0 pe (1:ℤ)
          ·linarith only[pee,y3,zz6,zz8]
          ·linarith only[jR,floor,g0,iv,w7,pee,y4,wi,zl,zz4,zz6,zz8]
        ·obtain zz7|zz7:=y0 pe (1:ℤ)
         ·obtain y1|y1:=y1
          ·linarith only[eu,y1,pee,y5,vn,wi,zz7]
          ·linarith only[y1,zz6]
         ·linarith only[jR,eu,floor,g0,iv,w7,pee,y4,wi,zl,zz4,zz7]
       ·linarith only[y5,y4]
     ·linarith only[hi9,iv,lh,y5,vn,wi]
    ·obtain zz3|zz3:=y0 w2 (8:ℤ)
     ·linarith only[eu,hi9,lh,w7,rn,zz3]
     ·obtain y4|y4:=y4
      ·obtain mov|mov|mov|mov|mov:=mov
       ·linarith only[jR,eu,floor,g0,mov,w7,y3,rn,y4,wi,zz3]
       ·linarith only[hi9,lh,mov]
       ·linarith only[jR,eu,floor,g0,iv,lh,lo,mov,rn,y4,wi]
       ·obtain zz6|zz6:=y0 pe (0:ℤ)
        ·linarith only[eu,pee,rn,zz6]
        ·linarith only[jR,floor,g0,ii,w7,pee,y3,rn,y4,zl,zz3,zz6]
       ·linarith only[hi9,lh,mov]
      ·linarith only[jR,eu,floor,g0,hi9,ii,iv,lh,y3,y4,zl]
    ·obtain y5|y5|y5|y5|y5:=y5
     ·obtain y1|y1:=y1
      ·linarith only[y1,y3,y5,vn,wi]
      ·obtain z0|z0|z0|z0|z0|z0:=z0
       ·linarith only[hi9,iv,lh,z0,vn,wi]
       ·linarith only[z0,y5]
       ·linarith only[z0,y3]
       ·linarith only[iv,z0,y5,vn,wi]
       ·linarith only[z0,y3,y5,wi]
       ·linarith only[jR,g0,hi9,iv,lh,z0,y1,y3,y5,wi,zl]
     ·obtain zz4|zz4:=y0 w2 (9:ℤ)
      ·linarith only[eu,hi9,lh,w7,y5,zz4]
      ·obtain y4|y4:=y4
       ·obtain zz6|zz6:=y0 e (1:ℤ)
        ·linarith only[jR,floor,g0,iv,w7,y5,y4,wi,zl,zz4,zz6]
        ·obtain mov|mov|mov|mov|mov:=mov
         ·linarith only[jR,eu,floor,g0,hi9,lh,mov,w7,pos,y4,wi,zz4]
         ·linarith only[hi9,lh,mov]
         ·linarith only[jR,eu,floor,g0,iv,lh,lo,mov,y5,y4,wi]
         ·obtain zz8|zz8:=y0 pe (1:ℤ)
          ·linarith only[eu,pee,y5,zz8]
          ·linarith only[jR,eu,floor,g0,iv,w7,pee,y4,wi,zl,zz4,zz8]
         ·linarith only[hi9,lh,mov]
       ·linarith only[y3,y4]
     ·linarith only[y3,y5]
     ·obtain zz4|zz4:=y0 w2 (9:ℤ)
      ·obtain y1|y1:=y1
       ·linarith only[eu,hi9,lh,y1,w7,y5,vn,wi,zz4]
       ·linarith only[hi9,iv,lh,y1,w7,y5,vn,wi,zz4]
      ·obtain y4|y4:=y4
       ·obtain mov|mov|mov|mov|mov:=mov
        ·linarith only[jR,eu,floor,g0,hi9,lh,mov,w7,pos,y4,wi,zz4]
        ·linarith only[hi9,lh,mov]
        ·linarith only[jR,eu,floor,g0,iv,lh,lo,mov,rn,y4,wi]
        ·obtain zz7|zz7:=y0 pe (1:ℤ)
         ·obtain y1|y1:=y1
          ·linarith only[eu,y1,pee,y5,vn,wi,zz7]
          ·linarith only[iv,y1,pee,y5,vn,wi,zz7]
         ·linarith only[jR,eu,floor,g0,iv,w7,pee,y4,wi,zl,zz4,zz7]
        ·linarith only[hi9,lh,mov]
       ·linarith only[y5,y4]
     ·linarith only[hi9,iv,lh,y5,vn,wi]
    ·obtain y1|y1:=y1
     ·linarith only[y1,y3,vn]
     ·obtain z0|z0|z0|z0|z0|z0:=z0
      ·linarith only[hi9,iv,lh,z0,vn,wi]
      ·obtain y5|y5|y5|y5|y5:=y5
       ·linarith only[z0,y5]
       ·linarith only[jR,floor,g0,hi9,iv,lh,y1,y3,y5,wi,zl]
       ·linarith only[jR,floor,g0,hi9,iv,lh,z0,y1,y3,y5,zl]
       ·obtain zz6|zz6:=y0 w2 (9:ℤ)
        ·linarith only[hi9,lh,z0,y1,w7,zz6]
        ·obtain zz7|zz7:=y0 pe (1:ℤ)
         ·linarith only[z0,y1,pee,zz7]
         ·linarith only[jR,floor,g0,iv,y1,w7,pee,y3,wi,zl,zz6,zz7]
       ·linarith only[jR,g0,hi9,iv,lh,z0,y1,pos,y5,wi,zl]
      ·linarith only[jR,floor,g0,hi9,iv,lh,z0,y1,y3,rn,zl]
      ·obtain zz5|zz5:=y0 w2 (9:ℤ)
       ·linarith only[hi9,iv,lh,z0,y1,w7,vn,wi,zz5]
       ·obtain zz6|zz6:=y0 pe (1:ℤ)
        ·linarith only[iv,z0,y1,pee,vn,wi,zz6]
        ·linarith only[jR,floor,g0,iv,y1,w7,pee,y3,wi,zl,zz5,zz6]
      ·linarith only[z0,y3]
      ·linarith only[jR,g0,hi9,iv,lh,z0,y1,y3,rn,wi,zl]
    ·obtain y4|y4:=y4
     ·linarith only[y3,y4]
     ·obtain y1|y1:=y1
      ·linarith only[ii,y1,y3]
      ·linarith only[jR,floor,g0,hi9,ii,iv,lh,y1,y4,zl]
    ·linarith only[jR,eu,g0,hi9,ii,iv,lh,y3,rn,wi,zl]
  ·obtain y2|y2:=y2
   ·obtain hi9|hi9|hi9:=hi9
    ·obtain zz3|zz3:=y0 w2 (0:ℤ)
     ·linarith only[eu,hi9,w7,rn,zz3]
     ·obtain y4|y4:=y4
      ·linarith only[an,jR,bi,bn,en,eu,floor,g0,hi9,hpe,ii,iv,ki,lh,lo,w7,pee,pos,rn,so,vn,y4,wi,y2,zl,zz3]
      ·obtain y1|y1:=y1
       ·linarith only[jR,eu,g0,hi9,ii,y1,pos,y4,zl]
       ·linarith only[jR,g0,hi9,iv,y1,pos,so,y4,y2,zl]
    ·obtain zz3|zz3:=y0 w2 (0:ℤ)
     ·obtain y1|y1:=y1
      ·linarith only[eu,ki,y1,w7,vn,y2,zz3]
      ·linarith only[iv,ki,y1,w7,vn,y2,zz3]
     ·obtain y1|y1:=y1
      ·linarith only[jR,g0,hi9,ii,lh,y1,w7,pos,so,y2,zl,zz3]
      ·obtain zz5|zz5:=y0 v (1:ℤ)
       ·linarith only[jR,g0,hi9,lh,y1,w7,pos,so,y2,zl,zz3,zz5]
       ·linarith only[jR,g0,hi9,iv,lh,y1,pos,so,y2,zl,zz5]
    ·linarith only[jR,eu,floor,g0,hi9,ii,iv,lh,rn,wi,zl]
   ·obtain hi9|hi9|hi9:=hi9
    ·obtain zz3|zz3:=y0 w2 (0:ℤ)
     ·linarith only[eu,w7,y2,zz3]
     ·obtain y4|y4:=y4
      ·linarith only[an,jR,bi,bn,en,eu,floor,g0,hi9,hpe,ii,iv,ki,lh,lo,w7,pee,pos,rn,so,vn,y4,wi,y2,zl,zz3]
      ·obtain y1|y1:=y1
       ·linarith only[jR,eu,g0,hi9,ii,y1,pos,y4,zl]
       ·linarith only[jR,g0,hi9,ii,iv,y1,pos,so,y4,zl]
    ·obtain zz3|zz3:=y0 w2 (0:ℤ)
     ·linarith only[eu,w7,y2,zz3]
     ·obtain z6|z6|z6:=z6
      ·linarith only[jR,g0,hi9,ii,lh,w7,pos,so,z6,y2,zl,zz3]
      ·obtain y1|y1:=y1
       ·linarith only[jR,g0,hi9,ii,lh,y1,w7,pos,so,z6,zl,zz3]
       ·obtain zz6|zz6:=y0 v (1:ℤ)
        ·linarith only[jR,g0,hi9,lh,y1,pos,so,z6,y2,zl,zz6]
        ·linarith only[jR,g0,hi9,iv,lh,y1,pos,so,z6,zl,zz6]
      ·obtain y4|y4:=y4
       ·linarith only[jR,eu,g0,hi9,ii,lh,pos,so,z6,y4,zl]
       ·obtain y1|y1:=y1
        ·linarith only[jR,eu,g0,hi9,ii,lh,y1,pos,z6,y4,zl]
        ·obtain zz7|zz7:=y0 v (1:ℤ)
         ·linarith only[jR,g0,hi9,ii,lh,y1,pos,z6,y4,zl,zz7]
         ·obtain zz8|zz8:=y0 w2 (1:ℤ)
          ·linarith only[y1,w7,z6,zz8]
          ·linarith only[jR,en,g0,hi9,ii,iv,lh,w7,pos,so,zl,zz8]
    ·linarith only[jR,eu,floor,g0,hi9,ii,iv,lh,rn,wi,zl]
 have gp:0<g:=by omega
 have upp:8*(2:ℤ)^l<=g:=Int.le_of_dvd gp gg
 rcases ht with ⟨gr,HZ,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·suffices answer:0<=845396*k+1154604*r-1371439*e-51886*w-1154600*g+2279847*i-3634330*v+1154602*((2:ℤ)^l*D)+42342*cash by
   simp only[Kc.value,caO,if_pos gp];linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(845396*k+1154604*r-1371439*e-51886*w-1154600*g+2279847*i-3634330*v+1154602*((2:ℤ)^l*D)+42342*cash):=by clear*-hn;omega
  have w3:v<=e:=by clear*-ii iv vn en ve;by_cases hv:v=1;{rw[hv,ve hv]};{omega}
  obtain fd|fd:=fd
  ·linarith only[jR,eu,fd,floor,iv,ki,lh,lo,so,upp,w3]
  ·linarith only[jR,eu,fd,floor,gr,iv,lh,lo,so,upp,w3]
 ·have w9:v<=0\/2<=r:=by clear*-ii iv vn vr;by_cases hv:v=1;{exact Or.inr (vr hv)};{exact Or.inl (by omega)}
  have w3:v<=e:=by clear*-ii iv vn en ve;by_cases hv:v=1;{rw[hv,ve hv]};{omega}
  obtain⟨gd,gde⟩:=(show (2:ℤ)^l∣g-(2:ℤ)^l*D from dvd_sub (dvd_trans (dvd_mul_left _ _) gg) dd)
  have D8:g<=(2:ℤ)^l*D\/(2:ℤ)^l<=g-(2:ℤ)^l*D:=by
   have hp2:0<(2:ℤ)^l:=by positivity
   by_cases hgd:gd<=0
   ·left;nlinarith [gde,hp2,hgd]
   ·right;have h1:1<=gd:=(by omega);nlinarith [gde,hp2,h1]
  suffices answer:0<=845396*k+1154604*r-1371439*e-51886*w-1154600*g+2279847*i-3634330*v+1154602*((2:ℤ)^l*D)+42342*cash by
   simp only[Kc.value,caO,if_pos gp];linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(845396*k+1154604*r-1371439*e-51886*w-1154600*g+2279847*i-3634330*v+1154602*((2:ℤ)^l*D)+42342*cash):=by clear*-hn;omega
  obtain w9|w9:=w9
  ·obtain zz1|zz1:=y0 pe (0:ℤ)
   ·linarith only[eu,pee,rn,zz1]
   ·obtain D8|D8:=D8
    ·linarith only[jR,D8,ii,kn,lg,lh,pee,pos,so,upp,w9,zz1]
    ·linarith only[jR,eu,D8,iv,kn,lg,lh,pos,so,upp,w9]
  ·obtain D8|D8:=D8
   ·obtain zz2|zz2:=y0 v (1:ℤ)
    ·linarith only[jR,eu,D8,ii,kn,lh,pos,so,upp,w9,zz2]
    ·obtain zz3|zz3:=y0 pe (1:ℤ)
     ·linarith only[eu,pee,w9,zz3]
     ·linarith only[jR,D8,ii,iv,kn,lh,pee,pos,so,upp,w3,zz3]
   ·linarith only[jR,eu,D8,iv,kn,lg,lh,pos,so,upp,w3]
 ·have z8:v<=0\/a=1:=by clear*-ii iv vn va;by_cases hv:v=1;{exact Or.inr (va hv)};{exact Or.inl (by omega)}
  have w3:v<=e:=by clear*-ii iv vn en ve;by_cases hv:v=1;{rw[hv,ve hv]};{omega}
  have y7:g=8*(2:ℤ)^l\/16*(2:ℤ)^l<=g:=by
   obtain⟨u9,h9⟩:=gg;have z9:0<8*(2:ℤ)^l:=by positivity
   have z10:1<=u9:=(le_of_mul_le_mul_left (by rw[mul_one,<-h9];exact upp) z9)
   by_cases one:u9=1; ·left;rw[h9,one,mul_one]
   right;have mx:=mul_le_mul_of_nonneg_left (show 2<=u9 by omega) z9.le;linarith only[h9,mx]
  have y6:0<=(2:ℤ)^l*D\/k-r+w<=9*(2:ℤ)^l\/11*(2:ℤ)^l<=k-r+w:=by
   by_cases hd:0<=(2:ℤ)^l*D; ·exact Or.inl hd
   obtain⟨u9,h9⟩:=(ng (lt_of_not_ge hd)).2;right;have pp:0<=2*(2:ℤ)^l:=by positivity
   rcases(show u9<=4\/5<=u9 by omega) with rR|rR
   ·left;linarith only[h9,mul_le_mul_of_nonneg_left rR pp]
   right;linarith only[h9,mul_le_mul_of_nonneg_left rR pp]
  suffices answer:0<=845396*k+1154604*r-1371439*e-51886*w-1154600*g+2279847*i-3634330*v+1154602*((2:ℤ)^l*D)+42342*cash by
   simp only[Kc.value,caO,if_pos gp];linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(845396*k+1154604*r-1371439*e-51886*w-1154600*g+2279847*i-3634330*v+1154602*((2:ℤ)^l*D)+42342*cash):=by clear*-hn;omega
  obtain y6|y6|y6:=y6
  ·linarith only[an,jR,eu,floor,iv,lh,pos,so,y6,upp,wm,wv]
  ·linarith only[an,jR,eu,ii,iv,lh,lo,pos,so,y6,upp,wm]
  ·obtain y7|y7:=y7
   ·obtain z8|z8:=z8
    ·obtain zz3|zz3:=y0 e (1:ℤ)
     ·linarith only[jR,floor,y7,lh,lo,pos,y6,vn,wp,wv,zz3]
     ·obtain zz4|zz4:=y0 i (1:ℤ)
      ·obtain zz5|zz5:=y0 pe (43:ℤ)
       ·linarith only[an,eu,lh,pee,upp,wm,wp,zz4,zz5]
       ·obtain zz6|zz6:=y0 k (93:ℤ)
        ·obtain zz7|zz7:=y0 a (1:ℤ)
         ·linarith only[y7,pee,y6,wm,wp,zz3,zz4,zz5,zz6,zz7]
         ·obtain zz8|zz8:=y0 k (92:ℤ)
          ·linarith only[jR,floor,y7,lo,pee,y6,z8,wp,zz3,zz4,zz5,zz8]
          ·obtain zz9|zz9:=y0 pe (44:ℤ)
           ·obtain zz10|zz10:=y0 w (174:ℤ)
            ·linarith only[jR,floor,y7,ii,lo,pee,y6,z8,wm,zz10,zz5,zz7,zz8]
            ·linarith only[y7,pee,y6,wm,wp,zz10,zz4,zz6,zz7,zz9]
           ·linarith only[jR,y7,lo,pee,pos,y6,z8,wp,zz3,zz4,zz6,zz9]
        ·obtain zz7|zz7:=y0 w (174:ℤ)
         ·linarith only[an,jR,eu,floor,ii,lo,pee,upp,z8,wm,zz5,zz6,zz7]
         ·obtain zz8|zz8:=y0 hp (2:ℤ)
          ·linarith only[jR,eu,floor,y7,hpe,lo,z8,wp,zz4,zz6,zz7,zz8]
          ·linarith only[an,jR,eu,floor,y7,hpe,lo,y6,wm,wp,wv,zz4,zz8]
      ·linarith only[an,jR,eu,y7,lh,lo,pos,y6,vn,wm,wv,zz4]
    ·obtain zz3|zz3:=y0 e (1:ℤ)
     ·linarith only[jR,floor,y7,lh,lo,pos,y6,z8,wm,wp,wv,zz3]
     ·obtain zz4|zz4:=y0 i (1:ℤ)
      ·obtain zz5|zz5:=y0 pe (43:ℤ)
       ·linarith only[eu,lh,pee,upp,z8,wm,wp,zz4,zz5]
       ·obtain zz6|zz6:=y0 k (92:ℤ)
        ·linarith only[y7,pee,y6,z8,wm,wp,zz3,zz4,zz5,zz6]
        ·obtain zz7|zz7:=y0 k (93:ℤ)
         ·obtain zz8|zz8:=y0 w (174:ℤ)
          ·linarith only[y7,pee,y6,z8,wm,zz3,zz5,zz7,zz8]
          ·linarith only[y7,y6,z8,wm,wp,zz3,zz4,zz7,zz8]
         ·obtain zz8|zz8:=y0 pe (44:ℤ)
          ·linarith only[jR,eu,floor,y7,ii,lo,pee,y6,z8,wm,wv,zz7,zz8]
          ·obtain zz9|zz9:=y0 k (95:ℤ)
           ·linarith only[y7,pee,y6,z8,wm,wp,zz3,zz4,zz8,zz9]
           ·obtain zz10|zz10:=y0 pe (45:ℤ)
            ·linarith only[jR,eu,floor,y7,ii,lo,pee,y6,z8,wm,wv,zz10,zz9]
            ·obtain zz11|zz11:=y0 k (97:ℤ)
             ·linarith only[y7,pee,y6,z8,wm,wp,zz10,zz11,zz3,zz4]
             ·obtain zz12|zz12:=y0 pe (46:ℤ)
              ·linarith only[jR,eu,floor,y7,ii,lo,pee,y6,z8,wm,wv,zz11,zz12]
              ·obtain zz13|zz13:=y0 k (99:ℤ)
               ·linarith only[y7,pee,y6,z8,wm,wp,zz12,zz13,zz3,zz4]
               ·obtain zz14|zz14:=y0 pe (47:ℤ)
                ·obtain zz15|zz15:=y0 v (1:ℤ)
                 ·linarith only[jR,eu,floor,lo,pee,upp,z8,wm,wp,zz13,zz14,zz15,zz4]
                 ·linarith only[jR,eu,floor,y7,lo,pee,y6,z8,wm,wv,zz12,zz15,zz4]
                ·obtain zz15|zz15:=y0 k (101:ℤ)
                 ·linarith only[y7,pee,y6,z8,wm,wp,zz14,zz15,zz3,zz4]
                 ·obtain zz16|zz16:=y0 pe (48:ℤ)
                  ·obtain zz17|zz17:=y0 v (1:ℤ)
                   ·linarith only[jR,eu,floor,lo,pee,upp,z8,wm,wp,zz15,zz16,zz17,zz4]
                   ·linarith only[jR,eu,floor,y7,lo,pee,y6,z8,wm,wv,zz14,zz17,zz4]
                  ·obtain zz17|zz17:=y0 k (103:ℤ)
                   ·linarith only[y7,pee,y6,z8,wm,wp,zz16,zz17,zz3,zz4]
                   ·obtain zz18|zz18:=y0 pe (49:ℤ)
                    ·obtain zz19|zz19:=y0 v (1:ℤ)
                     ·linarith only[jR,eu,floor,lo,pee,upp,z8,wm,wp,zz17,zz18,zz19,zz4]
                     ·linarith only[jR,eu,floor,y7,lo,pee,y6,z8,wm,wv,zz16,zz19,zz4]
                    ·obtain zz19|zz19:=y0 v (1:ℤ)
                     ·linarith only[jR,eu,floor,y7,lo,pee,y6,z8,wm,wp,zz18,zz19,zz4]
                     ·linarith only[jR,eu,floor,y7,lo,pee,y6,z8,wm,wv,zz18,zz19,zz4]
      ·linarith only[jR,eu,y7,lh,lo,pos,y6,z8,wm,wp,wv,zz4]
   ·linarith only[an,jR,eu,floor,y7,iv,lh,lo,pos,so,wm,wv]
def caL:Kc:=⟨117,200,-176,7,-200,402,-217,200,0⟩
theorem iaV {j l:ℕ} (lj:l+3<=j) (hl:l=3):caL.eoS 14 j l:=by
 refine⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor fee9 low low0
 have y8:(2:ℤ)^l=8:=by rw[hl];decide
 obtain⟨hp0,lo,gg,dd,tt,stp,ng⟩:=Q8 ft lj
 have cs:=ft.cases
 have an:=ft.an
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so₀⟩:=ft.st
 have so:4*v-3*i<=2*k-w:=by clear*-so₀ bn;omega
 simp only[y8,cond_true] at lo gg dd tt stp ng cs
 have mov:0<=D\/k-r+w<=-3*8\/3*8<=k-r+w\/k-r+w=8\/k-r+w= -8:=by
  by_cases hd:0<=D
  ·exact Or.inl hd
  exact Or.inr (ng (by omega)).1
 have⟨pg,pge⟩:=gg
 obtain⟨pt,VP⟩:=tt
 have⟨pd,pde⟩:=dd
 obtain⟨pe,pee⟩:=Int.dvd_of_emod_eq_zero er
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have y2:0<=w \/ -w<=k:=by clear*-zero;omega
  have y4:v<=0\/2<=r/\w<=0:=by clear*-z3 ii iv;omega
  have z6:v<=0\/0<=w\/1-w<=k:=by clear*-z3 ii iv;omega
  have y3:k<=1\/1<=r\/w<=-1\/1<=w\/1<=i\/1<=v\/7<=cash/\20*k-43<=cash:=by
   clear*-ii vn rn g0 fee9;by_cases ck:2<=k/\r=0/\w=0/\i=0/\v=0
   ·obtain⟨hc,hr,hw,hi,hv⟩:=ck;have:=fee9 hc hr hw g0 hi hv;omega
   omega
  have z0:k<=5\/1<=r\/w<=0\/2<=w\/i<=0\/20*k-54<=cash:=by
   clear*-ii vn rn g0 iv low;by_cases ck:6<=k/\r=0/\w=1/\i=1
   ·obtain⟨hc,hr,hw,hi⟩:=ck;have:=low hc hr hw g0 hi;omega
   omega
  have G5:k<=3\/1<=r\/w<=-1\/1<=w\/i<=0\/20*k-64<=cash:=by
   clear*-ii vn rn g0 iv low0;by_cases ck:4<=k/\r=0/\w=0/\i=1
   ·obtain⟨hc,hr,hw,hi⟩:=ck;have:=low0 hc hr hw g0 hi;omega
   omega
  have nd:=node g0
  have y1:i+v<=0\/e=0:=by clear*-nd ii vn iv;omega
  have sh:=sharp g0
  have y5:r<=0\/2<=r\/w<=0\/2<=w\/k<=1:=by clear*-sh;omega
  have gp:¬0<g:=by clear*-g0;omega
  suffices answer:0<=117*k+200*r-176*e+7*w-200*g+402*i-217*v+200*(8*D)+14*cash by
   simp only[Kc.value,caL,y8,if_neg gp];linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(117*k+200*r-176*e+7*w-200*g+402*i-217*v+200*(8*D)+14*cash):=by clear*-hn;omega
  obtain y1|y1:=y1
  ·obtain mov|mov|mov|mov|mov:=mov
   ·obtain y2|y2:=y2
    ·obtain zz3|zz3:=y0 pe (0:ℤ)
     ·linarith only[eu,pee,rn,zz3]
     ·linarith only[jR,g0,ii,ki,mov,pee,pos,rn,so,y2,zz3]
    ·obtain zz3|zz3:=y0 e (1:ℤ)
     ·linarith only[jR,g0,ii,mov,y1,pos,rn,so,y2,zz3]
     ·obtain y3|y3|y3|y3|y3|y3|y3:=y3
      ·obtain zz5|zz5:=y0 pe (0:ℤ)
       ·linarith only[eu,pee,rn,zz5]
       ·linarith only[jR,g0,ii,mov,y1,pee,pos,so,y2,zz3,zz5]
      ·linarith only[jR,eu,g0,ii,mov,y1,pos,y3,so,y2]
      ·obtain zz5|zz5:=y0 pe (0:ℤ)
       ·linarith only[eu,pee,rn,zz5]
       ·linarith only[jR,g0,ii,mov,y1,pee,pos,y3,y2,zz3,zz5]
      ·linarith only[jR,eu,g0,ii,mov,pos,y3,so,vn,wi]
      ·linarith only[y1,y3,vn]
      ·linarith only[ii,y1,y3]
      ·obtain zz5|zz5:=y0 pe (0:ℤ)
       ·linarith only[eu,pee,rn,zz5]
       ·linarith only[jR,g0,ii,mov,y1,pee,y3,so,y2,zz3,zz5]
   ·obtain y2|y2:=y2
    ·linarith only[jR,eu,floor,g0,ki,lo,mov,pos,so,y2]
    ·linarith only[jR,eu,floor,g0,ki,lo,mov,pos,so,y2]
   ·linarith only[jR,eu,floor,g0,lo,mov,y1,pos,rn,wi]
   ·obtain y3|y3|y3|y3|y3|y3|y3:=y3
    ·linarith only[g0,mov,y1,y3,vn,wi]
    ·obtain y5|y5|y5|y5|y5:=y5
     ·linarith only[y3,y5]
     ·obtain zz4|zz4:=y0 e (1:ℤ)
      ·linarith only[jR,floor,g0,lo,mov,y1,y5,vn,wi,zz4]
      ·obtain zz5|zz5:=y0 pe (1:ℤ)
       ·linarith only[eu,pee,y5,zz5]
       ·linarith only[jR,eu,floor,g0,lo,mov,y1,pee,vn,wi,zz5]
     ·linarith only[jR,eu,floor,g0,ii,lo,mov,y1,y3,y5]
     ·obtain zz4|zz4:=y0 e (1:ℤ)
      ·linarith only[jR,floor,g0,lo,mov,y1,y5,vn,wi,zz4]
      ·obtain zz5|zz5:=y0 pe (1:ℤ)
       ·linarith only[eu,y1,pee,y5,vn,wi,zz5]
       ·linarith only[jR,eu,floor,g0,lo,mov,y1,pee,vn,wi,zz5]
     ·linarith only[g0,mov,y1,y5,vn,wi]
    ·obtain zz3|zz3:=y0 e (1:ℤ)
     ·linarith only[jR,floor,g0,ii,lo,mov,y1,y3,rn,zz3]
     ·obtain zz4|zz4:=y0 pe (0:ℤ)
      ·linarith only[eu,pee,rn,zz4]
      ·linarith only[jR,floor,g0,ii,lo,mov,y1,pee,y3,zz3,zz4]
    ·obtain y5|y5|y5|y5|y5:=y5
     ·linarith only[y1,y3,y5,vn,wi]
     ·obtain zz4|zz4:=y0 e (1:ℤ)
      ·linarith only[jR,floor,g0,lo,mov,y1,y5,vn,wi,zz4]
      ·obtain zz5|zz5:=y0 pe (1:ℤ)
       ·linarith only[eu,pee,y5,zz5]
       ·linarith only[jR,eu,floor,g0,lo,mov,y1,pee,vn,wi,zz5]
     ·linarith only[y3,y5]
     ·obtain zz4|zz4:=y0 e (1:ℤ)
      ·linarith only[jR,floor,g0,lo,mov,y1,y5,vn,wi,zz4]
      ·obtain zz5|zz5:=y0 pe (1:ℤ)
       ·linarith only[eu,y1,pee,y5,vn,wi,zz5]
       ·linarith only[jR,eu,floor,g0,lo,mov,y1,pee,vn,wi,zz5]
     ·linarith only[g0,mov,y1,y5,vn,wi]
    ·linarith only[y1,y3,vn]
    ·linarith only[ii,y1,y3]
    ·linarith only[jR,eu,g0,ii,lo,mov,y1,y3,rn,wi]
   ·obtain y2|y2:=y2
    ·obtain zz3|zz3:=y0 e (1:ℤ)
     ·linarith only[jR,g0,ii,ki,lo,mov,pos,so,y2,zz3]
     ·obtain zz4|zz4:=y0 pe (4:ℤ)
      ·linarith only[eu,g0,ki,mov,y1,pee,vn,y2,zz4]
      ·linarith only[jR,g0,ii,lo,mov,y1,pee,pos,so,zz3,zz4]
    ·obtain zz3|zz3:=y0 e (1:ℤ)
     ·linarith only[jR,g0,ii,lo,mov,y1,pos,so,y2,zz3]
     ·obtain zz4|zz4:=y0 pe (4:ℤ)
      ·linarith only[eu,g0,mov,pee,y2,zz4]
      ·linarith only[jR,g0,ii,lo,mov,y1,pee,pos,so,zz3,zz4]
  ·obtain mov|mov|mov|mov|mov:=mov
   ·obtain y2|y2:=y2
    ·linarith only[jR,g0,ii,ki,mov,y1,pos,rn,so,y2]
    ·obtain y4|y4:=y4
     ·linarith only[jR,g0,ii,mov,y1,pos,rn,so,y4,y2]
     ·linarith only[jR,floor,g0,ii,mov,y1,pos,so,y4,y2]
   ·obtain y2|y2:=y2
    ·linarith only[jR,floor,g0,ki,lo,mov,y1,pos,so,y2]
    ·linarith only[jR,floor,g0,ki,lo,mov,y1,pos,so,y2]
   ·linarith only[jR,floor,g0,iv,lo,mov,y1,pos,rn,wi]
   ·obtain z0|z0|z0|z0|z0|z0:=z0
    ·linarith only[g0,iv,z0,mov,vn,wi]
    ·obtain y5|y5|y5|y5|y5:=y5
     ·linarith only[z0,y5]
     ·obtain zz4|zz4:=y0 i (1:ℤ)
      ·obtain y4|y4:=y4
       ·linarith only[jR,floor,g0,lo,mov,y1,y5,y4,wi,zz4]
       ·linarith only[jR,floor,g0,ii,iv,lo,mov,y1,y5,y4]
      ·linarith only[jR,g0,iv,lo,mov,y1,pos,y5,wi,zz4]
     ·obtain y4|y4:=y4
      ·linarith only[jR,floor,g0,iv,lo,z0,mov,y1,y5,y4]
      ·linarith only[jR,floor,g0,ii,iv,lo,mov,y1,y5,y4]
     ·obtain zz4|zz4:=y0 i (1:ℤ)
      ·obtain y4|y4:=y4
       ·linarith only[jR,floor,g0,lo,mov,y1,y5,y4,wi,zz4]
       ·linarith only[y5,y4]
      ·obtain zz5|zz5:=y0 pe (1:ℤ)
       ·linarith only[z0,y1,pee,zz5]
       ·linarith only[jR,en,g0,iv,lo,mov,pee,pos,wi,zz4,zz5]
     ·linarith only[g0,iv,mov,y5,vn,wi]
    ·obtain y3|y3|y3|y3|y3|y3|y3:=y3
     ·linarith only[g0,z0,mov,y3,rn]
     ·obtain y4|y4:=y4
      ·linarith only[jR,floor,g0,iv,lo,z0,mov,y1,y3,y4]
      ·linarith only[jR,floor,g0,ii,iv,lo,z0,mov,y1,y4]
     ·obtain y4|y4:=y4
      ·linarith only[jR,floor,g0,iv,lo,mov,y1,y3,rn,y4]
      ·linarith only[jR,floor,g0,ii,iv,lo,mov,y1,y3,y4]
     ·linarith only[z0,y3]
     ·obtain G5|G5|G5|G5|G5|G5:=G5
      ·linarith only[g0,z0,G5,mov,rn]
      ·linarith only[jR,floor,g0,iv,lo,z0,G5,mov,y1,y3]
      ·linarith only[jR,floor,g0,iv,lo,G5,mov,y1,y3,rn]
      ·linarith only[z0,G5]
      ·linarith only[G5,y3]
      ·linarith only[jR,g0,iv,lo,z0,G5,mov,y1,y3,rn]
     ·obtain y4|y4:=y4
      ·linarith only[y3,y4]
      ·linarith only[jR,floor,g0,ii,iv,lo,z0,mov,y1,y4]
     ·linarith only[jR,g0,ii,iv,lo,mov,y1,y3,rn,wi]
    ·obtain zz3|zz3:=y0 i (1:ℤ)
     ·obtain y4|y4:=y4
      ·linarith only[jR,floor,g0,lo,z0,mov,y1,y4,wi,zz3]
      ·linarith only[z0,y4]
     ·obtain zz4|zz4:=y0 pe (1:ℤ)
      ·linarith only[iv,z0,y1,pee,vn,wi,zz4]
      ·linarith only[jR,en,g0,iv,lo,mov,pee,pos,wi,zz3,zz4]
    ·obtain y3|y3|y3|y3|y3|y3|y3:=y3
     ·linarith only[g0,z0,mov,y3,wi]
     ·obtain y5|y5|y5|y5|y5:=y5
      ·linarith only[y3,y5]
      ·obtain y4|y4:=y4
       ·linarith only[jR,floor,g0,lo,z0,mov,y1,y5,y4,wi]
       ·linarith only[jR,floor,g0,ii,iv,lo,mov,y1,y5,y4]
      ·obtain y4|y4:=y4
       ·linarith only[jR,floor,g0,lo,z0,mov,y1,y3,y5,y4]
       ·linarith only[jR,floor,g0,ii,iv,lo,mov,y1,y5,y4]
      ·obtain y4|y4:=y4
       ·linarith only[jR,floor,g0,lo,z0,mov,y1,y5,y4,wi]
       ·linarith only[y5,y4]
      ·linarith only[g0,z0,mov,y5,wi]
     ·obtain y4|y4:=y4
      ·linarith only[jR,floor,g0,lo,z0,mov,y1,y3,rn,y4]
      ·linarith only[jR,floor,g0,ii,iv,lo,mov,y1,y3,y4]
     ·obtain y5|y5|y5|y5|y5:=y5
      ·linarith only[z0,y3,y5,wi]
      ·obtain y4|y4:=y4
       ·linarith only[jR,floor,g0,lo,z0,mov,y1,y5,y4,wi]
       ·linarith only[y3,y4]
      ·linarith only[y3,y5]
      ·obtain y4|y4:=y4
       ·linarith only[jR,floor,g0,lo,z0,mov,y1,y5,y4,wi]
       ·linarith only[y5,y4]
      ·linarith only[g0,z0,mov,y5,wi]
     ·linarith only[z0,y3]
     ·obtain y4|y4:=y4
      ·linarith only[y3,y4]
      ·linarith only[jR,floor,g0,ii,iv,lo,mov,y1,y4]
     ·linarith only[jR,g0,ii,iv,lo,mov,y1,y3,rn,wi]
    ·linarith only[jR,g0,ii,iv,lo,z0,mov,y1,rn,wi]
   ·obtain y2|y2:=y2
    ·linarith only[jR,g0,ii,ki,lo,mov,y1,pos,so,y2]
    ·obtain z6|z6|z6:=z6
     ·linarith only[jR,g0,ii,lo,mov,y1,pos,so,z6,y2]
     ·linarith only[jR,g0,ii,lo,mov,y1,pos,so,z6,y2]
     ·linarith only[jR,g0,ii,iv,lo,mov,y1,pos,so,z6]
 have gp:0<g:=by omega
 have upp:8*8<=g:=Int.le_of_dvd gp gg
 rcases ht with ⟨gr,HZ,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·suffices answer:0<=117*k+200*r-176*e+7*w-200*g+402*i-217*v+200*(8*D)+14*cash by
   simp only[Kc.value,caL,y8,if_pos gp];linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(117*k+200*r-176*e+7*w-200*g+402*i-217*v+200*(8*D)+14*cash):=by clear*-hn;omega
  have w3:v<=e:=by clear*-ii iv vn en ve;by_cases hv:v=1;{rw[hv,ve hv]};{omega}
  obtain fd|fd:=fd
  ·linarith only[jR,eu,fd,floor,iv,ki,lo,pos,so,upp]
  ·linarith only[jR,eu,fd,floor,gr,lo,pos,so,upp,vn]
 ·have w9:v<=0\/2<=r:=by clear*-ii iv vn vr;by_cases hv:v=1;{exact Or.inr (vr hv)};{exact Or.inl (by omega)}
  have w3:v<=e:=by clear*-ii iv vn en ve;by_cases hv:v=1;{rw[hv,ve hv]};{omega}
  obtain⟨gd,gde⟩:=(show 8∣g-8*D from dvd_sub (dvd_trans (dvd_mul_left _ _) gg) dd)
  have M2:0<=8*D:=by have hlo:=ft.lo;rw[un] at hlo;clear*-hlo;omega
  let j5:=pe-4*gd
  have w5:2*j5=r-e-(g-8*D):=by dsimp only[j5];clear*-pee gde;omega
  suffices answer:0<=117*k+200*r-176*e+7*w-200*g+402*i-217*v+200*(8*D)+14*cash by
   simp only[Kc.value,caL,y8,if_pos gp];linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(117*k+200*r-176*e+7*w-200*g+402*i-217*v+200*(8*D)+14*cash):=by clear*-hn;omega
  obtain w9|w9:=w9
  ·obtain zz1|zz1:=y0 e (1:ℤ)
   ·linarith only[jR,ii,kn,lg,pos,rn,so,w9,zz1]
   ·obtain zz2|zz2:=y0 j5 (0:ℤ)
    ·obtain zz3|zz3:=y0 gd (1:ℤ)
     ·linarith only[w5,eu,gde,rn,zz2,zz3]
     ·linarith only[jR,w5,eu,gde,kn,lg,pos,so,w9,zz2,zz3]
    ·linarith only[jR,w5,ii,kn,pos,rn,so,w9,zz1,zz2]
  ·obtain zz1|zz1:=y0 e (1:ℤ)
   ·linarith only[jR,ii,kn,lg,pos,so,w3,w9,zz1]
   ·obtain zz2|zz2:=y0 j5 (0:ℤ)
    ·linarith only[jR,w5,eu,iv,kn,lg,pos,so,w9,zz2]
    ·linarith only[jR,w5,eu,ii,kn,pos,so,w3,w9,zz2]
 ·have z8:v<=0\/a=1:=by clear*-ii iv vn va;by_cases hv:v=1;{exact Or.inr (va hv)};{exact Or.inl (by omega)}
  have w3:v<=e:=by clear*-ii iv vn en ve;by_cases hv:v=1;{rw[hv,ve hv]};{omega}
  have y7:g=8*8\/16*8<=g:=by
   clear*-pge upp;omega
  have y6:0<=8*D\/k-r+w<=9*8\/11*8<=k-r+w:=by
   by_cases hd:0<=8*D; ·exact Or.inl hd
   obtain⟨u9,h9⟩:=(ng (by omega)).2;clear*-h9;omega
  suffices answer:0<=117*k+200*r-176*e+7*w-200*g+402*i-217*v+200*(8*D)+14*cash by
   simp only[Kc.value,caL,y8,if_pos gp];linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(117*k+200*r-176*e+7*w-200*g+402*i-217*v+200*(8*D)+14*cash):=by clear*-hn;omega
  obtain y6|y6|y6:=y6
  ·linarith only[an,jR,eu,ii,pos,so,y6,upp,vn,wm,wp]
  ·linarith only[an,jR,eu,ii,lo,pos,so,y6,upp,vn,wm]
  ·obtain z8|z8:=z8
   ·obtain y7|y7:=y7
    ·obtain zz3|zz3:=y0 e (1:ℤ)
     ·linarith only[an,jR,y7,ii,lo,pos,y6,upp,vn,wm,wv,zz3]
     ·obtain zz4|zz4:=y0 pe (21:ℤ)
      ·linarith only[an,jR,eu,lo,pee,pos,y6,upp,vn,wm,wv,zz4]
      ·obtain zz5|zz5:=y0 a (1:ℤ)
       ·linarith only[jR,y7,ii,lo,pee,pos,y6,upp,z8,wm,zz3,zz4,zz5]
       ·obtain zz6|zz6:=y0 pe (22:ℤ)
        ·linarith only[jR,eu,lo,pee,pos,y6,upp,z8,wm,wp,zz5,zz6]
        ·linarith only[jR,y7,ii,lo,pee,pos,y6,upp,z8,wp,zz3,zz6]
    ·linarith only[an,jR,eu,y7,ii,lo,pos,so,upp,vn,wm,wp]
   ·obtain y7|y7:=y7
    ·obtain zz3|zz3:=y0 v (1:ℤ)
     ·obtain zz4|zz4:=y0 i (1:ℤ)
      ·obtain zz5|zz5:=y0 pe (22:ℤ)
       ·linarith only[eu,pee,upp,z8,wm,wp,zz4,zz5]
       ·linarith only[jR,y7,ii,lo,pee,pos,y6,upp,w3,wp,wv,zz5]
      ·linarith only[jR,eu,y7,lo,pos,y6,upp,z8,wm,wp,wv,zz4]
     ·linarith only[jR,eu,floor,y7,lo,pos,y6,upp,z8,wm,wv,zz3]
    ·linarith only[jR,eu,y7,ii,lo,pos,so,upp,z8,vn,wm,wp]
def caP:Kc:=⟨112,150,-62,-11,-150,260,0,150,0⟩
theorem iaZ {j l:ℕ} (lj:l+3<=j) (hl:l=1):caP.bON 11 j l:=by
 refine⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor fee9 low
 have y8:(2:ℤ)^l=2:=by rw[hl];decide
 obtain⟨hp0,lo,gg,dd,tt,stp,ng⟩:=Q8 ft lj
 have cs:=ft.cases
 have an:=ft.an
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so₀⟩:=ft.st
 have so:4*v-3*i<=2*k-w:=by clear*-so₀ bn;omega
 simp only[y8,cond_true] at lo gg dd tt stp ng cs
 have mov:0<=D\/k-r+w<=-3*2\/3*2<=k-r+w\/k-r+w=2\/k-r+w= -2:=by
  by_cases hd:0<=D
  ·exact Or.inl hd
  exact Or.inr (ng (by omega)).1
 have⟨pg,pge⟩:=gg
 obtain⟨pt,VP⟩:=tt
 have⟨pd,pde⟩:=dd
 obtain⟨pe,pee⟩:=Int.dvd_of_emod_eq_zero er
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have y2:0<=w \/ -w<=k:=by clear*-zero;omega
  have y4:v<=0\/2<=r/\w<=0:=by clear*-z3 ii iv;omega
  have z6:v<=0\/0<=w\/1-w<=k:=by clear*-z3 ii iv;omega
  have y3:k<=1\/1<=r\/w<=-1\/1<=w\/1<=i\/1<=v\/7<=cash/\20*k-43<=cash:=by
   clear*-ii vn rn g0 fee9;by_cases ck:2<=k/\r=0/\w=0/\i=0/\v=0
   ·obtain⟨hc,hr,hw,hi,hv⟩:=ck;have:=fee9 hc hr hw g0 hi hv;omega
   omega
  have z0:k<=5\/1<=r\/w<=0\/2<=w\/i<=0\/20*k-54<=cash:=by
   clear*-ii vn rn g0 iv low;by_cases ck:6<=k/\r=0/\w=1/\i=1
   ·obtain⟨hc,hr,hw,hi⟩:=ck;have:=low hc hr hw g0 hi;omega
   omega
  have nd:=node g0
  have y1:i+v<=0\/e=0:=by clear*-nd ii vn iv;omega
  have sh:=sharp g0
  have y5:r<=0\/2<=r\/w<=0\/2<=w\/k<=1:=by clear*-sh;omega
  have gp:¬0<g:=by clear*-g0;omega
  suffices answer:0<=112*k+150*r-62*e-11*w-150*g+260*i+150*(2*D)+11*cash by
   simp only[Kc.value,caP,y8,if_neg gp];linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(112*k+150*r-62*e-11*w-150*g+260*i+150*(2*D)+11*cash):=by clear*-hn;omega
  obtain mov|mov|mov|mov|mov:=mov
  ·obtain zz1|zz1:=y0 pe (0:ℤ)
   ·linarith only[eu,pee,rn,zz1]
   ·linarith only[jR,g0,ii,ki,mov,pee,pos,rn,wi,zz1]
  ·obtain y2|y2:=y2
   ·linarith only[jR,eu,g0,iv,ki,lo,mov,pos,vn,y2]
   ·linarith only[jR,eu,g0,ii,ki,lo,mov,pos,y2]
  ·linarith only[jR,eu,floor,g0,lo,mov,pos,rn,wi]
  ·obtain y3|y3|y3|y3|y3|y3|y3:=y3
   ·obtain y1|y1:=y1
    ·linarith only[g0,mov,y1,y3,vn,wi]
    ·linarith only[jR,g0,lo,mov,y1,pos,y3,rn,wi]
   ·linarith only[jR,eu,g0,ii,lo,mov,pos,y3,wi]
   ·obtain zz2|zz2:=y0 pe (0:ℤ)
    ·linarith only[eu,pee,rn,zz2]
    ·linarith only[jR,g0,ii,lo,mov,pee,pos,y3,rn,zz2]
   ·obtain y1|y1:=y1
    ·linarith only[jR,eu,g0,lo,mov,y1,pos,y3,vn,wi]
    ·linarith only[jR,g0,lo,mov,y1,pos,y3,rn,wi]
   ·obtain y1|y1:=y1
    ·linarith only[y1,y3,vn]
    ·linarith only[jR,g0,lo,mov,y1,pos,y3,rn,wi]
   ·obtain y4|y4:=y4
    ·linarith only[y3,y4]
    ·linarith only[jR,eu,floor,g0,ii,lo,mov,pos,y4]
   ·obtain zz2|zz2:=y0 e (1:ℤ)
    ·linarith only[jR,g0,ii,lo,mov,y3,rn,wi,zz2]
    ·obtain y5|y5|y5|y5|y5:=y5
     ·obtain y1|y1:=y1
      ·obtain zz5|zz5:=y0 pe (0:ℤ)
       ·linarith only[eu,pee,rn,zz5]
       ·linarith only[pee,y5,zz2,zz5]
      ·linarith only[y1,zz2]
     ·linarith only[jR,eu,g0,ii,lo,mov,y3,y5,wi]
     ·obtain zz4|zz4:=y0 pe (0:ℤ)
      ·linarith only[eu,pee,rn,zz4]
      ·linarith only[jR,g0,ii,lo,mov,pee,y3,y5,zz2,zz4]
     ·linarith only[jR,eu,g0,iv,lo,mov,y3,y5,vn,wi]
     ·linarith only[jR,eu,g0,lo,mov,y3,rn,y5,wi]
  ·obtain y2|y2:=y2
   ·obtain zz2|zz2:=y0 pe (1:ℤ)
    ·obtain y1|y1:=y1
     ·linarith only[eu,g0,ki,mov,y1,pee,vn,y2,zz2]
     ·linarith only[g0,iv,ki,mov,y1,pee,vn,y2,zz2]
    ·linarith only[jR,g0,ii,ki,lo,mov,pee,pos,y2,zz2]
   ·obtain zz2|zz2:=y0 e (1:ℤ)
    ·linarith only[jR,g0,ii,ki,lo,mov,pos,y2,zz2]
    ·obtain zz3|zz3:=y0 pe (1:ℤ)
     ·linarith only[eu,g0,mov,pee,y2,zz3]
     ·linarith only[jR,g0,ii,lo,mov,pee,pos,so,vn,zz2,zz3]
 have gp:0<g:=by omega
 have upp:8*2<=g:=Int.le_of_dvd gp gg
 rcases ht with ⟨gr,HZ,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·suffices answer:0<=112*k+150*r-62*e-11*w-150*g+260*i+150*(2*D)+11*cash by
   simp only[Kc.value,caP,y8,if_pos gp];linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(112*k+150*r-62*e-11*w-150*g+260*i+150*(2*D)+11*cash):=by clear*-hn;omega
  have w3:v<=e:=by clear*-ii iv vn en ve;by_cases hv:v=1;{rw[hv,ve hv]};{omega}
  obtain fd|fd:=fd
  ·linarith only[jR,eu,fd,ii,ki,lo,pos,so,upp,vn]
  ·linarith only[jR,eu,fd,gr,ii,lo,pos,so,upp,vn]
 ·have w9:v<=0\/2<=r:=by clear*-ii iv vn vr;by_cases hv:v=1;{exact Or.inr (vr hv)};{exact Or.inl (by omega)}
  have w3:v<=e:=by clear*-ii iv vn en ve;by_cases hv:v=1;{rw[hv,ve hv]};{omega}
  obtain⟨gd,gde⟩:=(show 2∣g-2*D from dvd_sub (dvd_trans (dvd_mul_left _ _) gg) dd)
  have M2:0<=2*D:=by have hlo:=ft.lo;rw[un] at hlo;clear*-hlo;omega
  let j5:=pe-1*gd
  have w5:2*j5=r-e-(g-2*D):=by dsimp only[j5];clear*-pee gde;omega
  suffices answer:0<=112*k+150*r-62*e-11*w-150*g+260*i+150*(2*D)+11*cash by
   simp only[Kc.value,caP,y8,if_pos gp];linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(112*k+150*r-62*e-11*w-150*g+260*i+150*(2*D)+11*cash):=by clear*-hn;omega
  obtain zz0|zz0:=y0 j5 (0:ℤ)
  ·obtain zz1|zz1:=y0 gd (1:ℤ)
   ·linarith only[w5,eu,gde,rn,zz0,zz1]
   ·obtain zz2|zz2:=y0 k (0:ℤ)
    ·linarith only[gde,iv,kn,lg,so,vn,zz1,zz2]
    ·linarith only[jR,w5,eu,lg,pos,so,vn,zz0,zz2]
  ·linarith only[jR,w5,ii,ki,lg,pos,so,vn,zz0]
 ·have z8:v<=0\/a=1:=by clear*-ii iv vn va;by_cases hv:v=1;{exact Or.inr (va hv)};{exact Or.inl (by omega)}
  have w3:v<=e:=by clear*-ii iv vn en ve;by_cases hv:v=1;{rw[hv,ve hv]};{omega}
  have y7:g=8*2\/16*2<=g:=by
   clear*-pge upp;omega
  have y6:0<=2*D\/k-r+w<=9*2\/11*2<=k-r+w:=by
   by_cases hd:0<=2*D; ·exact Or.inl hd
   obtain⟨u9,h9⟩:=(ng (by omega)).2;clear*-h9;omega
  suffices answer:0<=112*k+150*r-62*e-11*w-150*g+260*i+150*(2*D)+11*cash by
   simp only[Kc.value,caP,y8,if_pos gp];linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(112*k+150*r-62*e-11*w-150*g+260*i+150*(2*D)+11*cash):=by clear*-hn;omega
  obtain zz0|zz0:=y0 pe (6:ℤ)
  ·obtain y6|y6|y6:=y6
   ·linarith only[an,jR,eu,ii,pos,so,y6,upp,vn,wm,wp]
   ·linarith only[an,eu,iv,pee,so,y6,upp,vn,wm,zz0]
   ·obtain zz2|zz2:=y0 e (1:ℤ)
    ·linarith only[an,jR,lo,pee,pos,y6,upp,vn,wm,wv,zz0,zz2]
    ·obtain y7|y7:=y7
     ·obtain zz4|zz4:=y0 pe (5:ℤ)
      ·linarith only[an,eu,iv,pee,upp,vn,wm,wv,zz4]
      ·obtain zz5|zz5:=y0 a (1:ℤ)
       ·linarith only[jR,y7,ii,lo,pee,pos,y6,upp,wm,zz2,zz4,zz5]
       ·obtain zz6|zz6:=y0 i (1:ℤ)
        ·linarith only[eu,pee,upp,wm,wp,zz0,zz5,zz6]
        ·linarith only[jR,y7,lo,pee,pos,y6,upp,wp,zz2,zz4,zz6]
     ·linarith only[an,eu,y7,iv,pee,upp,vn,wm,wp,zz0]
  ·obtain y7|y7:=y7
   ·linarith only[an,jR,en,y7,ii,lo,pee,pos,so,upp,vn,wm,zz0]
   ·obtain zz2|zz2:=y0 pe (11:ℤ)
    ·linarith only[an,jR,eu,y7,lo,pee,pos,so,upp,vn,wm,wv,zz2]
    ·obtain zz3|zz3:=y0 e (1:ℤ)
     ·linarith only[an,jR,ii,lo,pee,pos,so,upp,vn,wm,wv,zz2,zz3]
     ·obtain zz4|zz4:=y0 k (23:ℤ)
      ·linarith only[an,jR,ii,lo,pee,pos,so,upp,vn,wm,zz2,zz3,zz4]
      ·obtain zz5|zz5:=y0 w (46:ℤ)
       ·linarith only[an,jR,ii,lo,pee,pos,upp,wm,zz2,zz3,zz4,zz5]
       ·obtain zz6|zz6:=y0 i (1:ℤ)
        ·obtain zz7|zz7:=y0 pe (12:ℤ)
         ·obtain zz8|zz8:=y0 pg (3:ℤ)
          ·linarith only[jR,ii,lo,pee,pge,pos,upp,wp,zz4,zz5,zz7,zz8]
          ·linarith only[an,eu,pee,pge,wm,wp,zz6,zz7,zz8]
         ·linarith only[an,jR,eu,ii,lo,pee,pos,so,upp,vn,wm,wp,zz7]
        ·linarith only[an,jR,eu,lo,pos,so,upp,vn,wm,wv,zz4,zz6]
set_option maxHeartbeats 6000000
theorem rate81x86 {j l:ℕ} {i b v k r e w g a z u n D:ℤ}
  (ft:Frame j l i b v k r e w g a z u n D) (lj:l+3<=j) (hl:l=2)
  (node:g=0->(i=1\/v=1)->e=0) (sharp:g=0->r=1->w=1->k<=1) :
  0<=5*k+5*r-2*e-1*w-5*g+29*i-16*v+5*((2:ℤ)^l*D)-19*b:=by
 have y8:(2:ℤ)^l=4:=by rw[hl];decide
 obtain⟨hp0,lo,gg,dd,tt,stp,ng⟩:=Q8 ft lj
 have cs:=ft.cases
 have an:=ft.an
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so₀⟩:=ft.st
 have so:=so₀
 simp only[y8,cond_true] at lo gg dd tt stp ng cs
 have mov:0<=D\/k-r+w<=-3*4\/3*4<=k-r+w\/k-r+w=4\/k-r+w= -4:=by
  by_cases hd:0<=D
  ·exact Or.inl hd
  exact Or.inr (ng (by omega)).1
 have⟨pg,pge⟩:=gg
 obtain⟨pt,VP⟩:=tt
 have⟨pd,pde⟩:=dd
 obtain⟨pe,pee⟩:=Int.dvd_of_emod_eq_zero er
 have hi9:k-r+w=0\/k-r+w<=-4\/4<=k-r+w:=by clear*-stp;omega
 let w2:=pe+2*pt
 have w7:2*w2=k+w-e:=by unfold w2;clear*-pee VP;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have y2:0<=w \/ -w<=k:=by clear*-zero;omega
  have y4:v<=0\/2<=r/\w<=0:=by clear*-z3 ii iv;omega
  have z6:v<=0\/0<=w\/1-w<=k:=by clear*-z3 ii iv;omega
  have nd:=node g0
  have y1:i+v<=0\/e=0:=by clear*-nd ii vn iv;omega
  have sh:=sharp g0
  have y5:r<=0\/2<=r\/w<=0\/2<=w\/k<=1:=by clear*-sh;omega
  have gp:¬0<g:=by clear*-g0;omega
  suffices answer:0<=5*k+5*r-2*e-1*w-5*g+29*i-16*v+5*(4*D)-19*b by
   simpa only[y8] using answer
  by_contra! hn
  have jR:0<=-1-(5*k+5*r-2*e-1*w-5*g+29*i-16*v+5*(4*D)-19*b):=by clear*-hn;omega
  obtain zz0|zz0:=y0 pe (0:ℤ)
  ·linarith only[eu,pee,rn,zz0]
  ·obtain zz1|zz1|zz1|zz1|zz1:=mov
   ·obtain zz2|zz2:=y1
    ·linarith only[ii,bi,pee,rn,ki,so,g0,jR,zz0,zz1,zz2]
    ·obtain zz3|zz3:=y4
     ·linarith only[ii,bi,rn,ki,so,g0,jR,zz1,zz2,zz3]
     ·obtain zz4|zz4:=y2
      ·linarith only[ii,bi,iv,so,g0,jR,zz1,zz2,zz3.1,zz4]
      ·linarith only[ii,bi,iv,so,g0,jR,zz1,zz2,zz3.1,zz4]
   ·obtain zz2|zz2:=y2
    ·linarith only[bi,eu,ki,so,lo,g0,jR,zz1,zz2]
    ·linarith only[ii,bi,iv,eu,so,lo,g0,jR,zz1,zz2]
   ·linarith only[ii,bi,iv,pee,rn,lo,g0,wi,jR,zz0,zz1]
   ·obtain zz2|zz2:=y4
    ·linarith only[ii,bi,pee,rn,lo,g0,wi,jR,zz0,zz1,zz2]
    ·linarith only[ii,bi,iv,eu,lo,g0,jR,zz1,zz2.1,zz2.2]
   ·obtain zz2|zz2:=y1
    ·obtain zz3|zz3:=y0 k (3:ℤ)
     ·obtain zz4|zz4:=y2
      ·obtain zz5|zz5:=y0 pe (2:ℤ)
       ·linarith only[vn,eu,pee,ki,zz1,zz2,zz4,zz5]
       ·linarith only[ii,bi,pee,so,lo,g0,jR,zz1,zz4,zz5]
      ·obtain zz5|zz5:=y0 pe (2:ℤ)
       ·linarith only[eu,pee,zz1,zz4,zz5]
       ·linarith only[ii,bi,pee,so,lo,g0,jR,zz1,zz2,zz4,zz5]
     ·linarith only[ii,bi,pee,rn,lo,g0,jR,zz0,zz1,zz2,zz3]
    ·obtain zz3|zz3:=y2
     ·linarith only[bi,ki,so,lo,g0,jR,zz1,zz2,zz3]
     ·obtain zz4|zz4|zz4:=z6
      ·linarith only[ii,bi,so,lo,g0,jR,zz1,zz2,zz3,zz4]
      ·linarith only[ii,bi,so,lo,g0,jR,zz1,zz2,zz3,zz4]
      ·obtain zz5|zz5:=y0 k (2:ℤ)
       ·linarith only[ii,bi,so,lo,g0,jR,zz1,zz2,zz4,zz5]
       ·linarith only[ii,bi,iv,lo,g0,jR,zz1,zz2,zz4,zz5]
 have gp:0<g:=by clear*-ge;omega
 have upp:8*4<=g:=Int.le_of_dvd gp gg
 rcases ht with ⟨gr,HZ,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have w3:v<=e:=by clear*-ii iv vn en ve;by_cases hv:v=1;{rw[hv,ve hv]};{omega}
  suffices answer:0<=5*k+5*r-2*e-1*w-5*g+29*i-16*v+5*(4*D)-19*b by
   simpa only[y8] using answer
  by_contra! hn
  have jR:0<=-1-(5*k+5*r-2*e-1*w-5*g+29*i-16*v+5*(4*D)-19*b):=by clear*-hn;omega
  obtain zz0|zz0:=HZ
  ·linarith only[ii,bi,iv,eu,so,lo,upp,gr,jR,zz0]
  ·linarith only[bi,eu,ki,so,lo,w3,upp,jR,zz0]
 ·have w9:v<=0\/2<=r:=by clear*-ii iv vn vr;by_cases hv:v=1;{exact Or.inr (vr hv)};{exact Or.inl (by omega)}
  have w3:v<=e:=by clear*-ii iv vn en ve;by_cases hv:v=1;{rw[hv,ve hv]};{omega}
  obtain⟨gd,gde⟩:=(show (4:ℤ)∣g-(4:ℤ)*D from dvd_sub (dvd_trans (dvd_mul_left _ _) gg) dd)
  have D8:g<=(4:ℤ)*D\/(4:ℤ)<=g-(4:ℤ)*D:=by
   have hp2:0<(4:ℤ):=by positivity
   by_cases hgd:gd<=0
   ·left;nlinarith only [gde,hp2,hgd]
   ·right;have h1:1<=gd:=(by omega);nlinarith only [gde,hp2,h1]
  suffices answer:0<=5*k+5*r-2*e-1*w-5*g+29*i-16*v+5*(4*D)-19*b by
   simpa only[y8] using answer
  by_contra! hn
  have jR:0<=-1-(5*k+5*r-2*e-1*w-5*g+29*i-16*v+5*(4*D)-19*b):=by clear*-hn;omega
  obtain zz0|zz0:=y0 e (1:ℤ)
  ·linarith only[ii,bi,rn,so,w3,kn,lg,jR,zz0]
  ·obtain zz1|zz1:=D8
   ·obtain zz2|zz2:=y0 pe (0:ℤ)
    ·linarith only[eu,pee,rn,zz2]
    ·obtain zz3|zz3:=w9
     ·linarith only[ii,bi,pee,so,kn,jR,zz0,zz1,zz2,zz3]
     ·linarith only[ii,bi,iv,eu,so,kn,jR,zz1,zz3]
   ·obtain zz2|zz2:=y0 v (1:ℤ)
    ·linarith only[bi,eu,so,kn,lg,jR,zz1,zz2]
    ·obtain zz3|zz3:=y0 (8*pg-pd) (3:ℤ)
     ·obtain zz4|zz4:=y0 k (5:ℤ)
      ·obtain zz5|zz5:=y0 pe (2:ℤ)
       ·linarith only[iv,eu,pee,lg,zz1,zz2,zz5]
       ·obtain zz6|zz6:=y0 (8*pg-pd) (2:ℤ)
        ·linarith only[ii,bi,iv,pee,so,pge,pde,w3,kn,jR,zz5,zz6]
        ·obtain zz7|zz7:=y0 pe (4:ℤ)
         ·linarith only[iv,eu,pee,pge,pde,lg,zz2,zz6,zz7]
         ·linarith only[iv,pee,so,kn,lg,jR,zz0,zz2,zz4,zz7]
      ·linarith only[ii,bi,eu,pge,pde,w3,kn,lg,jR,zz3,zz4]
     ·linarith only[bi,eu,so,pge,pde,w3,kn,lg,jR,zz3]
 ·have z8:v<=0\/a=1:=by clear*-ii iv vn va;by_cases hv:v=1;{exact Or.inr (va hv)};{exact Or.inl (by omega)}
  have w3:v<=e:=by clear*-ii iv vn en ve;by_cases hv:v=1;{rw[hv,ve hv]};{omega}
  have y7:g=8*(4:ℤ)\/16*(4:ℤ)<=g:=by
   obtain⟨u9,h9⟩:=gg;have z9:0<8*(4:ℤ):=by positivity
   have z10:1<=u9:=(le_of_mul_le_mul_left (by rw[mul_one,<-h9];exact upp) z9)
   by_cases one:u9=1; ·left;rw[h9,one,mul_one]
   right;have mx:=mul_le_mul_of_nonneg_left (show 2<=u9 by omega) z9.le;linarith only[h9,mx]
  have y6:0<=(4:ℤ)*D\/k-r+w<=9*(4:ℤ)\/11*(4:ℤ)<=k-r+w:=by
   by_cases hd:0<=(4:ℤ)*D; ·exact Or.inl hd
   obtain⟨u9,h9⟩:=(ng (lt_of_not_ge hd)).2;right;have pp:0<=2*(4:ℤ):=by positivity
   rcases(show u9<=4\/5<=u9 by omega) with rR|rR
   ·left;linarith only[h9,mul_le_mul_of_nonneg_left rR pp]
   right;linarith only[h9,mul_le_mul_of_nonneg_left rR pp]
  suffices answer:0<=5*k+5*r-2*e-1*w-5*g+29*i-16*v+5*(4*D)-19*b by
   simpa only[y8] using answer
  by_contra! hn
  have jR:0<=-1-(5*k+5*r-2*e-1*w-5*g+29*i-16*v+5*(4*D)-19*b):=by clear*-hn;omega
  obtain zz0|zz0:=y0 pd (0:ℤ)
  ·obtain zz1|zz1:=y0 r (22:ℤ)
   ·obtain zz2|zz2|zz2:=y6
    ·linarith only[pde,zz0,zz2]
    ·linarith only[vn,iv,eu,so,an,lo,upp,wm,jR,zz1,zz2]
    ·linarith only[bi,vn,eu,an,lo,upp,wm,wv,jR,zz1,zz2]
   ·obtain zz2|zz2|zz2:=y6
    ·linarith only[pde,zz0,zz2]
    ·obtain zz3|zz3:=y0 pe (12:ℤ)
     ·linarith only[vn,iv,eu,pee,so,an,lo,upp,wm,jR,zz2,zz3]
     ·obtain zz4|zz4:=y7
      ·obtain zz5|zz5:=z8
       ·linarith only[ii,bi,pee,so,an,lo,wm,jR,zz2,zz3,zz4,zz5]
       ·obtain zz6|zz6:=y0 k (22:ℤ)
        ·linarith only[ii,bi,eu,so,lo,wm,jR,zz2,zz4,zz5,zz6]
        ·linarith only[ii,bi,iv,eu,lo,wm,jR,zz2,zz4,zz5,zz6]
      ·linarith only[ii,bi,iv,eu,so,an,lo,wm,jR,zz2,zz4]
    ·obtain zz3|zz3:=y7
     ·obtain zz4|zz4:=y0 pt (12:ℤ)
      ·obtain zz5|zz5:=y0 k (23:ℤ)
       ·obtain zz6|zz6:=z8
        ·linarith only[bi,lo,w3,wp,jR,zz1,zz2,zz3,zz5,zz6]
        ·linarith only[wm,zz1,zz2,zz3,zz5,zz6]
       ·obtain zz6|zz6:=y0 pe (11:ℤ)
        ·linarith only[eu,pee,zz1,zz6]
        ·obtain zz7|zz7:=z8
         ·linarith only[ii,bi,pee,lo,VP,jR,zz1,zz3,zz4,zz5,zz6,zz7]
         ·linarith only[ii,bi,pee,lo,w3,wm,wv,jR,zz2,zz3,zz6,zz7]
      ·linarith only[ii,bi,eu,lo,VP,wv,wp,jR,zz1,zz3,zz4]
     ·obtain zz4|zz4:=z8
      ·linarith only[ii,bi,eu,so,an,lo,wm,wv,jR,zz3,zz4]
      ·linarith only[ii,bi,iv,eu,so,lo,wm,wv,jR,zz3,zz4]
  ·linarith only[ii,bi,iv,eu,so,an,pde,upp,wm,wv,jR,zz0]
def rate81x495:Kc:=⟨11,15,-20,-1,-15,21,-35,15,34⟩
theorem rate81x495Good {j l:ℕ} (lj:l+3<=j) (hl:l=3):rate81x495.eoS 1 j l:=by
 refine⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor fee9 low low0
 have y8:(2:ℤ)^l=8:=by rw[hl];decide
 obtain⟨hp0,lo,gg,dd,tt,stp,ng⟩:=Q8 ft lj
 have cs:=ft.cases
 have an:=ft.an
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so₀⟩:=ft.st
 have so:=so₀
 simp only[y8,cond_true] at lo gg dd tt stp ng cs
 have mov:0<=D\/k-r+w<=-3*8\/3*8<=k-r+w\/k-r+w=8\/k-r+w= -8:=by
  by_cases hd:0<=D
  ·exact Or.inl hd
  exact Or.inr (ng (by omega)).1
 have⟨pg,pge⟩:=gg
 obtain⟨pt,VP⟩:=tt
 have⟨pd,pde⟩:=dd
 obtain⟨pe,pee⟩:=Int.dvd_of_emod_eq_zero er
 have hi9:k-r+w=0\/k-r+w<=-8\/8<=k-r+w:=by clear*-stp;omega
 let w2:=pe+4*pt
 have w7:2*w2=k+w-e:=by unfold w2;clear*-pee VP;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have y2:0<=w \/ -w<=k:=by clear*-zero;omega
  have y4:v<=0\/2<=r/\w<=0:=by clear*-z3 ii iv;omega
  have z6:v<=0\/0<=w\/1-w<=k:=by clear*-z3 ii iv;omega
  have y3:k<=1\/1<=r\/w<=-1\/1<=w\/1<=i\/1<=v\/7<=cash/\20*k-43<=cash:=by
   clear*-ii vn rn g0 fee9;by_cases ck:2<=k/\r=0/\w=0/\i=0/\v=0
   ·obtain⟨hc,hr,hw,hi,hv⟩:=ck;have:=fee9 hc hr hw g0 hi hv;omega
   omega
  have z0:k<=5\/1<=r\/w<=0\/2<=w\/i<=0\/20*k-54<=cash:=by
   clear*-ii vn rn g0 iv low;by_cases ck:6<=k/\r=0/\w=1/\i=1
   ·obtain⟨hc,hr,hw,hi⟩:=ck;have:=low hc hr hw g0 hi;omega
   omega
  have G5:k<=3\/1<=r\/w<=-1\/1<=w\/i<=0\/20*k-64<=cash:=by
   clear*-ii vn rn g0 iv low0;by_cases ck:4<=k/\r=0/\w=0/\i=1
   ·obtain⟨hc,hr,hw,hi⟩:=ck;have:=low0 hc hr hw g0 hi;omega
   omega
  have nd:=node g0
  have y1:i+v<=0\/e=0:=by clear*-nd ii vn iv;omega
  have sh:=sharp g0
  have y5:r<=0\/2<=r\/w<=0\/2<=w\/k<=1:=by clear*-sh;omega
  have gp:¬0<g:=by clear*-g0;omega
  suffices answer:0<=11*k+15*r-20*e-1*w-15*g+21*i-35*v+15*(8*D)+34*0+1*cash by
   simp only[Kc.value,rate81x495,y8,if_neg gp];linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(11*k+15*r-20*e-1*w-15*g+21*i-35*v+15*(8*D)+34*0+1*cash):=by clear*-hn;omega
  obtain zz0|zz0:=y0 pe (0:ℤ)
  ·linarith only[eu,pee,rn,zz0]
  ·obtain zz1|zz1|zz1|zz1|zz1:=mov
   ·obtain zz2|zz2:=y0 pd (1:ℤ)
    ·obtain zz3|zz3|zz3:=hi9
     ·obtain zz4|zz4:=y4
      ·obtain zz5|zz5:=y0 k (1:ℤ)
       ·linarith only[ii,bn,pee,so,pos,g0,jR,zz0,zz1,zz3,zz4,zz5]
       ·linarith only[ii,eu,pee,pos,g0,jR,zz0,zz1,zz3,zz4,zz5]
      ·obtain zz5|zz5:=y1
       ·linarith only[ii,eu,pos,g0,jR,zz1,zz3,zz4.1,zz4.2,zz5]
       ·linarith only[ii,bn,iv,so,pos,g0,jR,zz1,zz3,zz4.1,zz5]
     ·obtain zz4|zz4:=y2
      ·linarith only[bn,iv,eu,ki,so,pos,g0,jR,zz1,zz3,zz4]
      ·linarith only[ii,bn,iv,eu,so,pos,g0,jR,zz1,zz3,zz4]
     ·linarith only[ii,iv,eu,pee,floor,g0,wi,jR,zz0,zz1,zz3]
    ·linarith only[ii,bn,iv,eu,pee,ki,so,pde,pos,g0,jR,zz0,zz2]
   ·obtain zz2|zz2:=y2
    ·linarith only[bn,iv,eu,ki,so,lo,pos,g0,jR,zz1,zz2]
    ·linarith only[bn,iv,eu,so,lo,pos,floor,g0,jR,zz1,zz2]
   ·linarith only[ii,iv,eu,pee,lo,floor,g0,wi,jR,zz0,zz1]
   ·obtain zz2|zz2:=y4
    ·obtain zz3|zz3:=y0 r (2:ℤ)
     ·obtain zz4|zz4|zz4|zz4|zz4|zz4:=z0
      ·linarith only[vn,iv,wi,zz1,zz4]
      ·obtain zz5|zz5:=y0 pe (1:ℤ)
       ·obtain zz6|zz6:=y1
        ·obtain zz7|zz7|zz7|zz7|zz7:=y5
         ·linarith only[zz4,zz7]
         ·linarith only[zz3,zz7]
         ·linarith only[pee,lo,floor,g0,jR,zz0,zz1,zz2,zz4,zz6,zz7]
         ·linarith only[vn,wi,zz3,zz6,zz7]
         ·linarith only[vn,wi,zz1,zz6,zz7]
        ·linarith only[pee,zz4,zz5,zz6]
       ·linarith only[en,pee,zz3,zz5]
      ·obtain zz5|zz5|zz5|zz5|zz5|zz5|zz5:=y3
       ·linarith only[rn,zz1,zz4,zz5]
       ·linarith only[iv,pee,lo,floor,g0,jR,zz0,zz1,zz2,zz4,zz5]
       ·linarith only[iv,pee,rn,lo,floor,g0,jR,zz0,zz1,zz2,zz5]
       ·linarith only[zz4,zz5]
       ·obtain zz6|zz6|zz6|zz6|zz6|zz6:=G5
        ·linarith only[rn,zz1,zz4,zz6]
        ·linarith only[iv,pee,lo,floor,g0,jR,zz0,zz1,zz2,zz4,zz6]
        ·linarith only[iv,pee,rn,lo,floor,g0,jR,zz0,zz1,zz2,zz6]
        ·linarith only[zz4,zz6]
        ·linarith only[zz5,zz6]
        ·linarith only[pee,rn,lo,g0,jR,zz0,zz1,zz2,zz4,zz5,zz6]
       ·linarith only[zz2,zz5]
       ·linarith only[pee,rn,lo,g0,wi,jR,zz0,zz1,zz2,zz4,zz5.2]
      ·obtain zz5|zz5:=y0 pe (1:ℤ)
       ·obtain zz6|zz6:=y1
        ·linarith only[vn,wi,zz3,zz4,zz6]
        ·linarith only[vn,iv,pee,wi,zz4,zz5,zz6]
       ·linarith only[en,pee,zz3,zz5]
      ·obtain zz5|zz5|zz5|zz5|zz5|zz5|zz5:=y3
       ·linarith only[wi,zz1,zz4,zz5]
       ·obtain zz6|zz6|zz6|zz6|zz6:=y5
        ·linarith only[zz5,zz6]
        ·linarith only[zz3,zz6]
        ·linarith only[pee,lo,floor,g0,jR,zz0,zz1,zz2,zz4,zz5,zz6]
        ·linarith only[wi,zz3,zz4,zz6]
        ·linarith only[wi,zz1,zz4,zz6]
       ·linarith only[pee,rn,lo,floor,g0,jR,zz0,zz1,zz2,zz4,zz5]
       ·obtain zz6|zz6|zz6|zz6|zz6:=y5
        ·linarith only[wi,zz4,zz5,zz6]
        ·linarith only[zz3,zz6]
        ·linarith only[zz5,zz6]
        ·linarith only[wi,zz3,zz4,zz6]
        ·linarith only[wi,zz1,zz4,zz6]
       ·linarith only[zz4,zz5]
       ·linarith only[zz2,zz5]
       ·linarith only[eu,pee,lo,g0,wi,jR,zz0,zz1,zz2,zz4,zz5.2]
      ·linarith only[iv,eu,pee,lo,g0,wi,jR,zz0,zz1,zz2,zz4]
     ·obtain zz4|zz4:=y1
      ·obtain zz5|zz5:=y0 pe (1:ℤ)
       ·linarith only[eu,pee,zz3,zz5]
       ·linarith only[eu,pee,lo,floor,g0,wi,jR,zz1,zz2,zz4,zz5]
      ·linarith only[lo,pos,floor,g0,wi,jR,zz1,zz2,zz3,zz4]
    ·linarith only[ii,iv,eu,lo,floor,g0,jR,zz1,zz2.1,zz2.2]
   ·obtain zz2|zz2:=y1
    ·obtain zz3|zz3:=y2
     ·obtain zz4|zz4:=y0 pe (4:ℤ)
      ·linarith only[vn,eu,pee,ki,zz1,zz2,zz3,zz4]
      ·obtain zz5|zz5:=y0 k (1:ℤ)
       ·linarith only[bn,pee,so,lo,pos,g0,jR,zz1,zz2,zz3,zz4,zz5]
       ·linarith only[ii,eu,pee,lo,pos,g0,jR,zz1,zz2,zz4,zz5]
     ·obtain zz4|zz4:=y0 pe (4:ℤ)
      ·linarith only[eu,pee,zz1,zz3,zz4]
      ·obtain zz5|zz5:=y0 k (1:ℤ)
       ·linarith only[bn,pee,so,lo,pos,g0,jR,zz1,zz2,zz3,zz4,zz5]
       ·linarith only[ii,eu,pee,lo,pos,g0,jR,zz1,zz2,zz4,zz5]
    ·obtain zz3|zz3:=y2
     ·obtain zz4|zz4:=y0 w2 (0:ℤ)
      ·linarith only[vn,iv,ki,w7,zz2,zz3,zz4]
      ·obtain zz5|zz5:=y0 i (1:ℤ)
       ·linarith only[bn,so,lo,w7,pos,g0,jR,zz1,zz2,zz3,zz4,zz5]
       ·linarith only[bn,iv,so,lo,w7,pos,g0,jR,zz1,zz2,zz4,zz5]
     ·obtain zz4|zz4:=y0 v (1:ℤ)
      ·linarith only[ii,bn,so,lo,pos,g0,jR,zz1,zz2,zz3,zz4]
      ·obtain zz5|zz5|zz5:=z6
       ·linarith only[zz4,zz5]
       ·linarith only[bn,iv,so,lo,pos,g0,jR,zz1,zz2,zz4,zz5]
       ·obtain zz6|zz6:=y0 k (2:ℤ)
        ·linarith only[bn,iv,so,zz4,zz5,zz6]
        ·linarith only[ii,iv,lo,pos,g0,jR,zz1,zz2,zz5,zz6]
 have gp:0<g:=by clear*-ge;omega
 have upp:8*8<=g:=Int.le_of_dvd gp gg
 rcases ht with ⟨gr,HZ,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have w3:v<=e:=by clear*-ii iv vn en ve;by_cases hv:v=1;{rw[hv,ve hv]};{omega}
  suffices answer:0<=11*k+15*r-20*e-1*w-15*g+21*i-35*v+15*(8*D)+34*e+1*cash by
   simp only[Kc.value,rate81x495,y8,if_pos gp];linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(11*k+15*r-20*e-1*w-15*g+21*i-35*v+15*(8*D)+34*e+1*cash):=by clear*-hn;omega
  obtain zz0|zz0:=HZ
  ·linarith only[ii,bn,en,so,lo,pos,w3,upp,gr,jR,zz0]
  ·linarith only[bn,iv,ki,so,lo,pos,floor,w3,upp,jR,zz0]
 ·have w9:v<=0\/2<=r:=by clear*-ii iv vn vr;by_cases hv:v=1;{exact Or.inr (vr hv)};{exact Or.inl (by omega)}
  have w3:v<=e:=by clear*-ii iv vn en ve;by_cases hv:v=1;{rw[hv,ve hv]};{omega}
  obtain⟨gd,gde⟩:=(show (8:ℤ)∣g-(8:ℤ)*D from dvd_sub (dvd_trans (dvd_mul_left _ _) gg) dd)
  have D8:g<=(8:ℤ)*D\/(8:ℤ)<=g-(8:ℤ)*D:=by
   have hp2:0<(8:ℤ):=by positivity
   by_cases hgd:gd<=0
   ·left;nlinarith only [gde,hp2,hgd]
   ·right;have h1:1<=gd:=(by omega);nlinarith only [gde,hp2,h1]
  suffices answer:0<=11*k+15*r-20*e-1*w-15*g+21*i-35*v+15*(8*D)+34*e+1*cash by
   simp only[Kc.value,rate81x495,y8,if_pos gp];linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(11*k+15*r-20*e-1*w-15*g+21*i-35*v+15*(8*D)+34*e+1*cash):=by clear*-hn;omega
  obtain zz0|zz0:=w9
  ·obtain zz1|zz1:=D8
   ·linarith only[bn,rn,so,pos,w3,kn,lg,jR,zz0,zz1]
   ·linarith only[bn,iv,en,so,pos,w3,kn,lg,jR,zz1]
  ·linarith only[bn,iv,en,so,pos,w3,kn,lg,jR,zz0]
 ·have z8:v<=0\/a=1:=by clear*-ii iv vn va;by_cases hv:v=1;{exact Or.inr (va hv)};{exact Or.inl (by omega)}
  have w3:v<=e:=by clear*-ii iv vn en ve;by_cases hv:v=1;{rw[hv,ve hv]};{omega}
  have y7:g=8*(8:ℤ)\/16*(8:ℤ)<=g:=by
   obtain⟨u9,h9⟩:=gg;have z9:0<8*(8:ℤ):=by positivity
   have z10:1<=u9:=(le_of_mul_le_mul_left (by rw[mul_one,<-h9];exact upp) z9)
   by_cases one:u9=1; ·left;rw[h9,one,mul_one]
   right;have mx:=mul_le_mul_of_nonneg_left (show 2<=u9 by omega) z9.le;linarith only[h9,mx]
  have y6:0<=(8:ℤ)*D\/k-r+w<=9*(8:ℤ)\/11*(8:ℤ)<=k-r+w:=by
   by_cases hd:0<=(8:ℤ)*D; ·exact Or.inl hd
   obtain⟨u9,h9⟩:=(ng (lt_of_not_ge hd)).2;right;have pp:0<=2*(8:ℤ):=by positivity
   rcases(show u9<=4\/5<=u9 by omega) with rR|rR
   ·left;linarith only[h9,mul_le_mul_of_nonneg_left rR pp]
   right;linarith only[h9,mul_le_mul_of_nonneg_left rR pp]
  suffices answer:0<=11*k+15*r-20*e-1*w-15*g+21*i-35*v+15*(8*D)+34*e+1*cash by
   simp only[Kc.value,rate81x495,y8,if_pos gp];linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(11*k+15*r-20*e-1*w-15*g+21*i-35*v+15*(8*D)+34*e+1*cash):=by clear*-hn;omega
  obtain zz0|zz0:=y7
  ·obtain zz1|zz1:=y0 r (43:ℤ)
   ·linarith only[vn,iv,an,wm,wv,zz0,zz1]
   ·obtain zz2|zz2|zz2:=y6
    ·linarith only[ii,bn,en,so,an,pos,w3,wm,jR,zz0,zz1,zz2]
    ·obtain zz3|zz3:=y0 r (48:ℤ)
     ·linarith only[bn,vn,iv,so,an,wm,zz0,zz2,zz3]
     ·linarith only[ii,bn,en,so,an,lo,pos,w3,wm,jR,zz0,zz3]
    ·obtain zz3|zz3:=y0 pe (22:ℤ)
     ·obtain zz4|zz4:=y0 k (46:ℤ)
      ·obtain zz5|zz5:=y0 i (1:ℤ)
       ·linarith only[pee,wp,zz0,zz1,zz2,zz3,zz4,zz5]
       ·linarith only[iv,pee,lo,pos,wp,jR,zz0,zz1,zz2,zz3,zz5]
      ·obtain zz5|zz5:=z8
       ·linarith only[ii,pee,lo,pos,wp,jR,zz0,zz1,zz3,zz4,zz5]
       ·linarith only[eu,pee,lo,pos,wm,wv,wp,jR,zz0,zz3,zz4,zz5]
     ·obtain zz4|zz4:=y0 w (87:ℤ)
      ·linarith only[ii,en,pee,lo,pos,w3,jR,zz0,zz2,zz3,zz4]
      ·obtain zz5|zz5:=y0 i (1:ℤ)
       ·obtain zz6|zz6:=y0 pe (23:ℤ)
        ·obtain zz7|zz7:=z8
         ·linarith only[pee,lo,pos,wp,jR,zz0,zz2,zz4,zz5,zz6,zz7]
         ·linarith only[en,pee,wm,zz0,zz3,zz4,zz7]
        ·linarith only[ii,en,pee,lo,pos,w3,wp,jR,zz0,zz2,zz6]
       ·linarith only[en,pee,lo,pos,w3,wp,jR,zz0,zz2,zz3,zz5]
  ·linarith only[ii,bn,vn,en,so,an,lo,pos,wm,wv,jR,zz0]
def rate81x538:Kc:=⟨12,19,-21,0,-19,49,18,19,13⟩
theorem rate81x538Good {j l:ℕ} (lj:l+3<=j) (hl:l=4):rate81x538.eoS 1 j l:=by
 refine⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor fee9 low low0
 have y8:(2:ℤ)^l=16:=by rw[hl];decide
 obtain⟨hp0,lo,gg,dd,tt,stp,ng⟩:=Q8 ft lj
 have cs:=ft.cases
 have an:=ft.an
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so₀⟩:=ft.st
 have so:=so₀
 simp only[y8,cond_true] at lo gg dd tt stp ng cs
 have mov:0<=D\/k-r+w<=-3*16\/3*16<=k-r+w\/k-r+w=16\/k-r+w= -16:=by
  by_cases hd:0<=D
  ·exact Or.inl hd
  exact Or.inr (ng (by omega)).1
 have⟨pg,pge⟩:=gg
 obtain⟨pt,VP⟩:=tt
 have⟨pd,pde⟩:=dd
 obtain⟨pe,pee⟩:=Int.dvd_of_emod_eq_zero er
 have hi9:k-r+w=0\/k-r+w<=-16\/16<=k-r+w:=by clear*-stp;omega
 let w2:=pe+8*pt
 have w7:2*w2=k+w-e:=by unfold w2;clear*-pee VP;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have y2:0<=w \/ -w<=k:=by clear*-zero;omega
  have y4:v<=0\/2<=r/\w<=0:=by clear*-z3 ii iv;omega
  have z6:v<=0\/0<=w\/1-w<=k:=by clear*-z3 ii iv;omega
  have y3:k<=1\/1<=r\/w<=-1\/1<=w\/1<=i\/1<=v\/7<=cash/\20*k-43<=cash:=by
   clear*-ii vn rn g0 fee9;by_cases ck:2<=k/\r=0/\w=0/\i=0/\v=0
   ·obtain⟨hc,hr,hw,hi,hv⟩:=ck;have:=fee9 hc hr hw g0 hi hv;omega
   omega
  have z0:k<=5\/1<=r\/w<=0\/2<=w\/i<=0\/20*k-54<=cash:=by
   clear*-ii vn rn g0 iv low;by_cases ck:6<=k/\r=0/\w=1/\i=1
   ·obtain⟨hc,hr,hw,hi⟩:=ck;have:=low hc hr hw g0 hi;omega
   omega
  have G5:k<=3\/1<=r\/w<=-1\/1<=w\/i<=0\/20*k-64<=cash:=by
   clear*-ii vn rn g0 iv low0;by_cases ck:4<=k/\r=0/\w=0/\i=1
   ·obtain⟨hc,hr,hw,hi⟩:=ck;have:=low0 hc hr hw g0 hi;omega
   omega
  have nd:=node g0
  have y1:i+v<=0\/e=0:=by clear*-nd ii vn iv;omega
  have sh:=sharp g0
  have y5:r<=0\/2<=r\/w<=0\/2<=w\/k<=1:=by clear*-sh;omega
  have gp:¬0<g:=by clear*-g0;omega
  suffices answer:0<=12*k+19*r-21*e-19*g+49*i+18*v+19*(16*D)+13*0+1*cash by
   simp only[Kc.value,rate81x538,y8,if_neg gp];linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(12*k+19*r-21*e-19*g+49*i+18*v+19*(16*D)+13*0+1*cash):=by clear*-hn;omega
  obtain zz0|zz0:=y0 pe (0:ℤ)
  ·linarith only[eu,pee,rn,zz0]
  ·obtain zz1|zz1:=y1
   ·obtain zz2|zz2:=y0 pt (-5:ℤ)
    ·linarith only[vn,eu,pee,ki,lo,VP,floor,g0,jR,zz0,zz1,zz2]
    ·obtain zz3|zz3|zz3|zz3|zz3:=mov
     ·obtain zz4|zz4|zz4:=hi9
      ·linarith only[ii,bn,vn,pee,ki,so,pos,g0,jR,zz0,zz3,zz4]
      ·linarith only[vn,eu,pee,ki,floor,g0,jR,zz0,zz1,zz3,zz4]
      ·linarith only[vn,eu,pee,pos,floor,g0,wi,jR,zz0,zz3,zz4]
     ·obtain zz4|zz4:=y2
      ·linarith only[ii,vn,eu,ki,lo,pos,g0,jR,zz3,zz4]
      ·linarith only[ii,vn,eu,ki,lo,pos,g0,jR,zz3,zz4]
     ·linarith only[vn,eu,pee,lo,pos,floor,g0,wi,jR,zz0,zz3]
     ·obtain zz4|zz4|zz4|zz4|zz4|zz4|zz4:=y3
      ·linarith only[vn,wi,zz1,zz3,zz4]
      ·obtain zz5|zz5|zz5|zz5|zz5:=y5
       ·linarith only[zz4,zz5]
       ·obtain zz6|zz6:=y0 pe (1:ℤ)
        ·linarith only[eu,pee,zz5,zz6]
        ·linarith only[vn,eu,pee,lo,floor,g0,wi,jR,zz1,zz3,zz6]
       ·linarith only[ii,vn,pee,lo,floor,g0,jR,zz0,zz3,zz4,zz5]
       ·obtain zz6|zz6:=y0 pe (1:ℤ)
        ·linarith only[vn,eu,pee,wi,zz1,zz5,zz6]
        ·linarith only[vn,eu,pee,lo,floor,g0,wi,jR,zz1,zz3,zz6]
       ·linarith only[vn,wi,zz1,zz3,zz5]
      ·linarith only[ii,vn,pee,rn,lo,floor,g0,jR,zz0,zz3,zz4]
      ·obtain zz5|zz5|zz5|zz5|zz5:=y5
       ·linarith only[vn,wi,zz1,zz4,zz5]
       ·obtain zz6|zz6:=y0 pe (1:ℤ)
        ·linarith only[eu,pee,zz5,zz6]
        ·linarith only[vn,eu,pee,lo,floor,g0,wi,jR,zz1,zz3,zz6]
       ·linarith only[zz4,zz5]
       ·obtain zz6|zz6:=y0 pe (1:ℤ)
        ·linarith only[vn,eu,pee,wi,zz1,zz5,zz6]
        ·linarith only[vn,eu,pee,lo,floor,g0,wi,jR,zz1,zz3,zz6]
       ·linarith only[vn,wi,zz1,zz3,zz5]
      ·linarith only[vn,zz1,zz4]
      ·linarith only[ii,zz1,zz4]
      ·linarith only[ii,vn,eu,pee,lo,g0,wi,jR,zz0,zz3,zz4.2]
     ·obtain zz4|zz4:=y2
      ·obtain zz5|zz5:=y0 pe (8:ℤ)
       ·linarith only[vn,eu,pee,ki,zz1,zz3,zz4,zz5]
       ·linarith only[ii,bn,vn,pee,ki,so,lo,pos,g0,jR,zz3,zz5]
      ·obtain zz5|zz5:=y0 pe (8:ℤ)
       ·linarith only[eu,pee,zz3,zz4,zz5]
       ·linarith only[ii,bn,vn,pee,ki,so,lo,pos,g0,jR,zz3,zz5]
   ·obtain zz2|zz2:=y0 pt (-5:ℤ)
    ·linarith only[vn,iv,rn,ki,lo,VP,floor,g0,jR,zz1,zz2]
    ·obtain zz3|zz3|zz3|zz3|zz3:=mov
     ·linarith only[ii,vn,rn,ki,pos,g0,jR,zz1,zz3]
     ·obtain zz4|zz4:=y2
      ·linarith only[ii,vn,ki,lo,pos,g0,jR,zz1,zz3,zz4]
      ·linarith only[ii,vn,ki,lo,pos,g0,jR,zz1,zz3,zz4]
     ·linarith only[vn,rn,lo,pos,floor,g0,wi,jR,zz1,zz3]
     ·obtain zz4|zz4|zz4|zz4|zz4|zz4|zz4:=y3
      ·linarith only[vn,iv,wi,zz3,zz4]
      ·obtain zz5|zz5:=y0 pe (1:ℤ)
       ·linarith only[pee,zz1,zz4,zz5]
       ·linarith only[vn,iv,pee,lo,floor,g0,wi,jR,zz1,zz3,zz5]
      ·linarith only[ii,vn,rn,lo,floor,g0,jR,zz1,zz3,zz4]
      ·obtain zz5|zz5|zz5|zz5|zz5|zz5:=z0
       ·linarith only[vn,iv,wi,zz3,zz5]
       ·obtain zz6|zz6:=y0 pe (1:ℤ)
        ·linarith only[pee,zz1,zz5,zz6]
        ·linarith only[vn,iv,pee,lo,floor,g0,wi,jR,zz1,zz3,zz6]
       ·linarith only[zz4,zz5]
       ·obtain zz6|zz6:=y0 pe (1:ℤ)
        ·linarith only[vn,iv,pee,wi,zz1,zz5,zz6]
        ·linarith only[vn,iv,pee,lo,floor,g0,wi,jR,zz1,zz3,zz6]
       ·obtain zz6|zz6|zz6|zz6|zz6:=y5
        ·linarith only[wi,zz4,zz5,zz6]
        ·linarith only[vn,lo,floor,g0,wi,jR,zz1,zz3,zz5,zz6]
        ·linarith only[zz4,zz6]
        ·linarith only[vn,lo,floor,g0,wi,jR,zz1,zz3,zz5,zz6]
        ·linarith only[wi,zz3,zz5,zz6]
       ·linarith only[vn,rn,lo,g0,wi,jR,zz1,zz3,zz4,zz5]
      ·obtain zz5|zz5|zz5|zz5|zz5|zz5:=z0
       ·linarith only[vn,iv,wi,zz3,zz5]
       ·obtain zz6|zz6:=y0 pe (1:ℤ)
        ·linarith only[pee,zz1,zz5,zz6]
        ·linarith only[vn,iv,pee,lo,floor,g0,wi,jR,zz1,zz3,zz6]
       ·linarith only[vn,rn,lo,floor,g0,jR,zz1,zz3,zz4,zz5]
       ·obtain zz6|zz6:=y0 pe (1:ℤ)
        ·linarith only[vn,iv,pee,wi,zz1,zz5,zz6]
        ·linarith only[vn,iv,pee,lo,floor,g0,wi,jR,zz1,zz3,zz6]
       ·linarith only[zz4,zz5]
       ·linarith only[vn,rn,lo,g0,wi,jR,zz1,zz3,zz4,zz5]
      ·linarith only[iv,rn,lo,floor,g0,wi,jR,zz1,zz3,zz4]
      ·linarith only[ii,vn,rn,lo,g0,wi,jR,zz1,zz3,zz4.2]
     ·obtain zz4|zz4:=y2
      ·linarith only[ii,vn,ki,lo,pos,g0,jR,zz1,zz3,zz4]
      ·linarith only[ii,vn,ki,lo,pos,g0,jR,zz1,zz3,zz4]
 have gp:0<g:=by clear*-ge;omega
 have upp:8*16<=g:=Int.le_of_dvd gp gg
 rcases ht with ⟨gr,HZ,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have w3:v<=e:=by clear*-ii iv vn en ve;by_cases hv:v=1;{rw[hv,ve hv]};{omega}
  suffices answer:0<=12*k+19*r-21*e-19*g+49*i+18*v+19*(16*D)+13*e+1*cash by
   simp only[Kc.value,rate81x538,y8,if_pos gp];linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(12*k+19*r-21*e-19*g+49*i+18*v+19*(16*D)+13*e+1*cash):=by clear*-hn;omega
  obtain zz0|zz0:=HZ
  ·linarith only[ii,bn,vn,eu,so,lo,pos,upp,gr,jR,zz0]
  ·linarith only[ii,vn,eu,ki,lo,pos,upp,jR,zz0]
 ·have w9:v<=0\/2<=r:=by clear*-ii iv vn vr;by_cases hv:v=1;{exact Or.inr (vr hv)};{exact Or.inl (by omega)}
  have w3:v<=e:=by clear*-ii iv vn en ve;by_cases hv:v=1;{rw[hv,ve hv]};{omega}
  obtain⟨gd,gde⟩:=(show (16:ℤ)∣g-(16:ℤ)*D from dvd_sub (dvd_trans (dvd_mul_left _ _) gg) dd)
  have D8:g<=(16:ℤ)*D\/(16:ℤ)<=g-(16:ℤ)*D:=by
   have hp2:0<(16:ℤ):=by positivity
   by_cases hgd:gd<=0
   ·left;nlinarith only [gde,hp2,hgd]
   ·right;have h1:1<=gd:=(by omega);nlinarith only [gde,hp2,h1]
  suffices answer:0<=12*k+19*r-21*e-19*g+49*i+18*v+19*(16*D)+13*e+1*cash by
   simp only[Kc.value,rate81x538,y8,if_pos gp];linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(12*k+19*r-21*e-19*g+49*i+18*v+19*(16*D)+13*e+1*cash):=by clear*-hn;omega
  obtain zz0|zz0:=w9
  ·obtain zz1|zz1:=y0 pe (0:ℤ)
   ·linarith only[eu,pee,rn,zz1]
   ·obtain zz2|zz2:=D8
    ·linarith only[ii,vn,pee,ki,pos,lg,jR,zz1,zz2]
    ·linarith only[ii,bn,vn,eu,so,pos,kn,lg,jR,zz2]
  ·linarith only[ii,bn,vn,eu,so,pos,kn,lg,jR,zz0]
 ·have z8:v<=0\/a=1:=by clear*-ii iv vn va;by_cases hv:v=1;{exact Or.inr (va hv)};{exact Or.inl (by omega)}
  have w3:v<=e:=by clear*-ii iv vn en ve;by_cases hv:v=1;{rw[hv,ve hv]};{omega}
  have y7:g=8*(16:ℤ)\/16*(16:ℤ)<=g:=by
   obtain⟨u9,h9⟩:=gg;have z9:0<8*(16:ℤ):=by positivity
   have z10:1<=u9:=(le_of_mul_le_mul_left (by rw[mul_one,<-h9];exact upp) z9)
   by_cases one:u9=1; ·left;rw[h9,one,mul_one]
   right;have mx:=mul_le_mul_of_nonneg_left (show 2<=u9 by omega) z9.le;linarith only[h9,mx]
  have y6:0<=(16:ℤ)*D\/k-r+w<=9*(16:ℤ)\/11*(16:ℤ)<=k-r+w:=by
   by_cases hd:0<=(16:ℤ)*D; ·exact Or.inl hd
   obtain⟨u9,h9⟩:=(ng (lt_of_not_ge hd)).2;right;have pp:0<=2*(16:ℤ):=by positivity
   rcases(show u9<=4\/5<=u9 by omega) with rR|rR
   ·left;linarith only[h9,mul_le_mul_of_nonneg_left rR pp]
   right;linarith only[h9,mul_le_mul_of_nonneg_left rR pp]
  suffices answer:0<=12*k+19*r-21*e-19*g+49*i+18*v+19*(16*D)+13*e+1*cash by
   simp only[Kc.value,rate81x538,y8,if_pos gp];linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(12*k+19*r-21*e-19*g+49*i+18*v+19*(16*D)+13*e+1*cash):=by clear*-hn;omega
  obtain zz0|zz0|zz0:=y6
  ·linarith only[ii,bn,vn,eu,so,an,pos,upp,wm,wp,jR,zz0]
  ·linarith only[ii,bn,vn,eu,so,an,lo,pos,upp,wm,jR,zz0]
  ·obtain zz1|zz1:=y7
   ·obtain zz2|zz2:=y0 k (90:ℤ)
    ·linarith only[vn,en,lo,pos,wv,wp,jR,zz0,zz1,zz2]
    ·obtain zz3|zz3:=y0 i (1:ℤ)
     ·obtain zz4|zz4:=y0 r (86:ℤ)
      ·linarith only[vn,an,wm,wv,zz1,zz3,zz4]
      ·obtain zz5|zz5:=y0 k (91:ℤ)
       ·linarith only[en,wp,zz0,zz1,zz3,zz4,zz5]
       ·obtain zz6|zz6:=y0 pt (12:ℤ)
        ·obtain zz7|zz7:=y0 pe (43:ℤ)
         ·linarith only[eu,pee,zz4,zz7]
         ·linarith only[ii,vn,pee,lo,VP,floor,jR,zz1,zz4,zz5,zz6,zz7]
        ·linarith only[vn,en,lo,VP,pos,floor,wp,jR,zz1,zz4,zz6]
     ·linarith only[vn,eu,an,lo,pos,wm,wv,jR,zz1,zz2,zz3]
   ·linarith only[ii,bn,vn,eu,so,an,lo,pos,wm,wp,jR,zz1]
def rate81x582:Kc:=⟨3,8,-11,1,-8,31,-21,8,16⟩
theorem rate81x582Good {j l:ℕ} (lj:l+3<=j) (hl:l=5):rate81x582.eoS 1 j l:=by
 refine⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor fee9 low low0
 have y8:(2:ℤ)^l=32:=by rw[hl];decide
 obtain⟨hp0,lo,gg,dd,tt,stp,ng⟩:=Q8 ft lj
 have cs:=ft.cases
 have an:=ft.an
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so₀⟩:=ft.st
 have so:=so₀
 simp only[y8,cond_true] at lo gg dd tt stp ng cs
 have mov:0<=D\/k-r+w<=-3*32\/3*32<=k-r+w\/k-r+w=32\/k-r+w= -32:=by
  by_cases hd:0<=D
  ·exact Or.inl hd
  exact Or.inr (ng (by omega)).1
 have⟨pg,pge⟩:=gg
 obtain⟨pt,VP⟩:=tt
 have⟨pd,pde⟩:=dd
 obtain⟨pe,pee⟩:=Int.dvd_of_emod_eq_zero er
 have hi9:k-r+w=0\/k-r+w<=-32\/32<=k-r+w:=by clear*-stp;omega
 let w2:=pe+16*pt
 have w7:2*w2=k+w-e:=by unfold w2;clear*-pee VP;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have y2:0<=w \/ -w<=k:=by clear*-zero;omega
  have y4:v<=0\/2<=r/\w<=0:=by clear*-z3 ii iv;omega
  have z6:v<=0\/0<=w\/1-w<=k:=by clear*-z3 ii iv;omega
  have y3:k<=1\/1<=r\/w<=-1\/1<=w\/1<=i\/1<=v\/7<=cash/\20*k-43<=cash:=by
   clear*-ii vn rn g0 fee9;by_cases ck:2<=k/\r=0/\w=0/\i=0/\v=0
   ·obtain⟨hc,hr,hw,hi,hv⟩:=ck;have:=fee9 hc hr hw g0 hi hv;omega
   omega
  have z0:k<=5\/1<=r\/w<=0\/2<=w\/i<=0\/20*k-54<=cash:=by
   clear*-ii vn rn g0 iv low;by_cases ck:6<=k/\r=0/\w=1/\i=1
   ·obtain⟨hc,hr,hw,hi⟩:=ck;have:=low hc hr hw g0 hi;omega
   omega
  have G5:k<=3\/1<=r\/w<=-1\/1<=w\/i<=0\/20*k-64<=cash:=by
   clear*-ii vn rn g0 iv low0;by_cases ck:4<=k/\r=0/\w=0/\i=1
   ·obtain⟨hc,hr,hw,hi⟩:=ck;have:=low0 hc hr hw g0 hi;omega
   omega
  have nd:=node g0
  have y1:i+v<=0\/e=0:=by clear*-nd ii vn iv;omega
  have sh:=sharp g0
  have y5:r<=0\/2<=r\/w<=0\/2<=w\/k<=1:=by clear*-sh;omega
  have gp:¬0<g:=by clear*-g0;omega
  suffices answer:0<=3*k+8*r-11*e+1*w-8*g+31*i-21*v+8*(32*D)+16*0+1*cash by
   simp only[Kc.value,rate81x582,y8,if_neg gp];linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(3*k+8*r-11*e+1*w-8*g+31*i-21*v+8*(32*D)+16*0+1*cash):=by clear*-hn;omega
  obtain zz0|zz0:=y0 pe (0:ℤ)
  ·linarith only[eu,pee,rn,zz0]
  ·obtain zz1|zz1|zz1|zz1|zz1:=mov
   ·obtain zz2|zz2|zz2:=hi9
    ·obtain zz3|zz3:=y0 pd (1:ℤ)
     ·obtain zz4|zz4:=y0 k (1:ℤ)
      ·linarith only[ii,bn,pee,rn,so,pos,g0,jR,zz0,zz1,zz2,zz4]
      ·obtain zz5|zz5:=y4
       ·linarith only[ii,eu,pee,pos,g0,jR,zz0,zz1,zz2,zz4,zz5]
       ·obtain zz6|zz6:=y1
        ·linarith only[ii,eu,pos,g0,jR,zz1,zz2,zz5.1,zz5.2,zz6]
        ·linarith only[ii,bn,iv,so,pos,g0,jR,zz1,zz2,zz5.1,zz6]
     ·linarith only[ii,bn,iv,eu,pee,so,pde,pos,g0,jR,zz0,zz2,zz3]
    ·linarith only[ii,iv,eu,pee,ki,floor,g0,jR,zz0,zz1,zz2]
    ·linarith only[ii,iv,eu,pee,floor,g0,wi,jR,zz0,zz1,zz2]
   ·obtain zz2|zz2:=y2
    ·linarith only[ii,bn,eu,ki,so,lo,pos,g0,jR,zz1,zz2]
    ·linarith only[bn,iv,eu,so,lo,pos,floor,g0,jR,zz1,zz2]
   ·linarith only[ii,iv,eu,pee,lo,floor,g0,wi,jR,zz0,zz1]
   ·linarith only[ii,iv,eu,pee,lo,floor,g0,wi,jR,zz0,zz1]
   ·obtain zz2|zz2:=y0 pd (0:ℤ)
    ·obtain zz3|zz3:=y2
     ·obtain zz4|zz4:=y0 w2 (0:ℤ)
      ·linarith only[iv,eu,ki,lo,w7,pos,g0,jR,zz1,zz3,zz4]
      ·obtain zz5|zz5:=y1
       ·obtain zz6|zz6:=y0 k (1:ℤ)
        ·linarith only[ii,bn,so,lo,w7,pos,g0,jR,zz1,zz3,zz4,zz6]
        ·linarith only[ii,eu,lo,w7,pos,g0,jR,zz1,zz4,zz5,zz6]
       ·linarith only[ii,bn,ki,so,lo,pos,g0,jR,zz1,zz3,zz5]
     ·obtain zz4|zz4|zz4:=z6
      ·obtain zz5|zz5:=y0 pe (16:ℤ)
       ·linarith only[eu,pee,zz1,zz3,zz5]
       ·obtain zz6|zz6:=y0 k (1:ℤ)
        ·linarith only[ii,bn,pee,so,lo,pos,g0,jR,zz1,zz4,zz5,zz6]
        ·linarith only[ii,eu,pee,lo,pos,g0,jR,zz1,zz4,zz5,zz6]
      ·obtain zz5|zz5:=y0 pe (16:ℤ)
       ·linarith only[eu,pee,zz1,zz3,zz5]
       ·obtain zz6|zz6:=y1
        ·obtain zz7|zz7:=y0 k (1:ℤ)
         ·linarith only[ii,bn,pee,so,lo,pos,g0,jR,zz1,zz4,zz5,zz7]
         ·linarith only[ii,eu,pee,lo,pos,g0,jR,zz1,zz5,zz6,zz7]
        ·linarith only[ii,bn,so,lo,pos,g0,jR,zz1,zz3,zz4,zz6]
      ·obtain zz5|zz5:=y0 w2 (1:ℤ)
       ·obtain zz6|zz6:=y0 k (1:ℤ)
        ·linarith only[bn,vn,eu,so,lo,pos,g0,jR,zz1,zz4,zz6]
        ·obtain zz7|zz7:=y1
         ·linarith only[ii,eu,lo,pos,g0,jR,zz1,zz4,zz6,zz7]
         ·linarith only[w7,zz4,zz5,zz7]
       ·linarith only[ii,bn,iv,eu,so,lo,w7,pos,g0,jR,zz1,zz5]
    ·linarith only[ii,iv,eu,pee,ki,pde,floor,g0,jR,zz0,zz1,zz2]
 have gp:0<g:=by clear*-ge;omega
 have upp:8*32<=g:=Int.le_of_dvd gp gg
 rcases ht with ⟨gr,HZ,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have w3:v<=e:=by clear*-ii iv vn en ve;by_cases hv:v=1;{rw[hv,ve hv]};{omega}
  suffices answer:0<=3*k+8*r-11*e+1*w-8*g+31*i-21*v+8*(32*D)+16*e+1*cash by
   simp only[Kc.value,rate81x582,y8,if_pos gp];linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(3*k+8*r-11*e+1*w-8*g+31*i-21*v+8*(32*D)+16*e+1*cash):=by clear*-hn;omega
  obtain zz0|zz0:=HZ
  ·linarith only[bn,iv,so,lo,pos,floor,w3,upp,gr,jR,zz0]
  ·linarith only[bn,iv,ki,so,lo,pos,floor,w3,upp,jR,zz0]
 ·have w9:v<=0\/2<=r:=by clear*-ii iv vn vr;by_cases hv:v=1;{exact Or.inr (vr hv)};{exact Or.inl (by omega)}
  have w3:v<=e:=by clear*-ii iv vn en ve;by_cases hv:v=1;{rw[hv,ve hv]};{omega}
  obtain⟨gd,gde⟩:=(show (32:ℤ)∣g-(32:ℤ)*D from dvd_sub (dvd_trans (dvd_mul_left _ _) gg) dd)
  have D8:g<=(32:ℤ)*D\/(32:ℤ)<=g-(32:ℤ)*D:=by
   have hp2:0<(32:ℤ):=by positivity
   by_cases hgd:gd<=0
   ·left;nlinarith only [gde,hp2,hgd]
   ·right;have h1:1<=gd:=(by omega);nlinarith only [gde,hp2,h1]
  suffices answer:0<=3*k+8*r-11*e+1*w-8*g+31*i-21*v+8*(32*D)+16*e+1*cash by
   simp only[Kc.value,rate81x582,y8,if_pos gp];linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(3*k+8*r-11*e+1*w-8*g+31*i-21*v+8*(32*D)+16*e+1*cash):=by clear*-hn;omega
  obtain zz0|zz0:=y0 i (1:ℤ)
  ·obtain zz1|zz1:=w9
   ·linarith only[ii,bn,rn,so,pos,w3,kn,lg,jR,zz1]
   ·obtain zz2|zz2:=D8
    ·linarith only[ii,bn,iv,so,pos,w3,kn,jR,zz1,zz2]
    ·linarith only[ii,bn,iv,so,pos,w3,kn,lg,jR,zz2]
  ·linarith only[bn,iv,rn,so,pos,w3,kn,lg,jR,zz0]
 ·have z8:v<=0\/a=1:=by clear*-ii iv vn va;by_cases hv:v=1;{exact Or.inr (va hv)};{exact Or.inl (by omega)}
  have w3:v<=e:=by clear*-ii iv vn en ve;by_cases hv:v=1;{rw[hv,ve hv]};{omega}
  have y7:g=8*(32:ℤ)\/16*(32:ℤ)<=g:=by
   obtain⟨u9,h9⟩:=gg;have z9:0<8*(32:ℤ):=by positivity
   have z10:1<=u9:=(le_of_mul_le_mul_left (by rw[mul_one,<-h9];exact upp) z9)
   by_cases one:u9=1; ·left;rw[h9,one,mul_one]
   right;have mx:=mul_le_mul_of_nonneg_left (show 2<=u9 by omega) z9.le;linarith only[h9,mx]
  have y6:0<=(32:ℤ)*D\/k-r+w<=9*(32:ℤ)\/11*(32:ℤ)<=k-r+w:=by
   by_cases hd:0<=(32:ℤ)*D; ·exact Or.inl hd
   obtain⟨u9,h9⟩:=(ng (lt_of_not_ge hd)).2;right;have pp:0<=2*(32:ℤ):=by positivity
   rcases(show u9<=4\/5<=u9 by omega) with rR|rR
   ·left;linarith only[h9,mul_le_mul_of_nonneg_left rR pp]
   right;linarith only[h9,mul_le_mul_of_nonneg_left rR pp]
  suffices answer:0<=3*k+8*r-11*e+1*w-8*g+31*i-21*v+8*(32*D)+16*e+1*cash by
   simp only[Kc.value,rate81x582,y8,if_pos gp];linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(3*k+8*r-11*e+1*w-8*g+31*i-21*v+8*(32*D)+16*e+1*cash):=by clear*-hn;omega
  obtain zz0|zz0|zz0:=y6
  ·linarith only[ii,bn,so,an,pos,floor,w3,upp,wm,wv,jR,zz0]
  ·linarith only[ii,bn,iv,so,an,lo,pos,w3,upp,wm,jR,zz0]
  ·obtain zz1|zz1:=y7
   ·obtain zz2|zz2:=y0 r (171:ℤ)
    ·linarith only[vn,iv,an,wm,wv,zz1,zz2]
    ·obtain zz3|zz3:=y0 pe (86:ℤ)
     ·obtain zz4|zz4:=y0 v (1:ℤ)
      ·obtain zz5|zz5:=y0 w (343:ℤ)
       ·linarith only[pee,lo,floor,jR,zz0,zz1,zz2,zz3,zz4,zz5]
       ·linarith only[vn,iv,eu,pee,wp,zz1,zz3,zz5]
      ·linarith only[iv,eu,pee,lo,floor,wv,jR,zz0,zz1,zz3,zz4]
     ·obtain zz4|zz4:=y0 k (181:ℤ)
      ·linarith only[vn,iv,en,pee,wp,zz0,zz1,zz3,zz4]
      ·obtain zz5|zz5:=z8
       ·obtain zz6|zz6:=y0 pt (12:ℤ)
        ·linarith only[pee,lo,VP,floor,w3,jR,zz1,zz3,zz4,zz5,zz6]
        ·linarith only[iv,en,lo,VP,floor,w3,wp,jR,zz1,zz2,zz6]
       ·linarith only[en,pee,lo,floor,w3,wm,jR,zz0,zz1,zz3,zz5]
   ·linarith only[ii,bn,so,an,lo,pos,floor,w3,wm,wv,jR,zz1]
def rate81x664:Kc:=⟨1,5,-6,1,-5,12,-8,5,0⟩
theorem rate81x664Good {j l:ℕ} (lj:l+3<=j) (hl:l=7):rate81x664.eoS 1 j l:=by
 refine⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor fee9 low low0
 have y8:(2:ℤ)^l=128:=by rw[hl];decide
 obtain⟨hp0,lo,gg,dd,tt,stp,ng⟩:=Q8 ft lj
 have cs:=ft.cases
 have an:=ft.an
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so₀⟩:=ft.st
 have so:=so₀
 simp only[y8,cond_true] at lo gg dd tt stp ng cs
 have mov:0<=D\/k-r+w<=-3*128\/3*128<=k-r+w\/k-r+w=128\/k-r+w= -128:=by
  by_cases hd:0<=D
  ·exact Or.inl hd
  exact Or.inr (ng (by omega)).1
 have⟨pg,pge⟩:=gg
 obtain⟨pt,VP⟩:=tt
 have⟨pd,pde⟩:=dd
 obtain⟨pe,pee⟩:=Int.dvd_of_emod_eq_zero er
 have hi9:k-r+w=0\/k-r+w<=-128\/128<=k-r+w:=by clear*-stp;omega
 let w2:=pe+64*pt
 have w7:2*w2=k+w-e:=by unfold w2;clear*-pee VP;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have y2:0<=w \/ -w<=k:=by clear*-zero;omega
  have y4:v<=0\/2<=r/\w<=0:=by clear*-z3 ii iv;omega
  have z6:v<=0\/0<=w\/1-w<=k:=by clear*-z3 ii iv;omega
  have y3:k<=1\/1<=r\/w<=-1\/1<=w\/1<=i\/1<=v\/7<=cash/\20*k-43<=cash:=by
   clear*-ii vn rn g0 fee9;by_cases ck:2<=k/\r=0/\w=0/\i=0/\v=0
   ·obtain⟨hc,hr,hw,hi,hv⟩:=ck;have:=fee9 hc hr hw g0 hi hv;omega
   omega
  have z0:k<=5\/1<=r\/w<=0\/2<=w\/i<=0\/20*k-54<=cash:=by
   clear*-ii vn rn g0 iv low;by_cases ck:6<=k/\r=0/\w=1/\i=1
   ·obtain⟨hc,hr,hw,hi⟩:=ck;have:=low hc hr hw g0 hi;omega
   omega
  have G5:k<=3\/1<=r\/w<=-1\/1<=w\/i<=0\/20*k-64<=cash:=by
   clear*-ii vn rn g0 iv low0;by_cases ck:4<=k/\r=0/\w=0/\i=1
   ·obtain⟨hc,hr,hw,hi⟩:=ck;have:=low0 hc hr hw g0 hi;omega
   omega
  have nd:=node g0
  have y1:i+v<=0\/e=0:=by clear*-nd ii vn iv;omega
  have sh:=sharp g0
  have y5:r<=0\/2<=r\/w<=0\/2<=w\/k<=1:=by clear*-sh;omega
  have gp:¬0<g:=by clear*-g0;omega
  suffices answer:0<=1*k+5*r-6*e+1*w-5*g+12*i-8*v+5*(128*D)+1*cash by
   simp only[Kc.value,rate81x664,y8,if_neg gp];linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(1*k+5*r-6*e+1*w-5*g+12*i-8*v+5*(128*D)+1*cash):=by clear*-hn;omega
  obtain zz0|zz0|zz0|zz0|zz0:=mov
  ·obtain zz1|zz1|zz1:=hi9
   ·obtain zz2|zz2:=y0 pd (1:ℤ)
    ·obtain zz3|zz3:=y0 pe (0:ℤ)
     ·linarith only[eu,pee,rn,zz3]
     ·obtain zz4|zz4:=y4
      ·linarith only[ii,pee,pos,g0,jR,zz0,zz1,zz3,zz4]
      ·obtain zz5|zz5:=y1
       ·linarith only[ii,eu,pos,g0,jR,zz0,zz1,zz4.1,zz5]
       ·linarith only[ii,iv,pos,g0,jR,zz0,zz1,zz4.1,zz5]
    ·linarith only[bn,iv,eu,rn,so,pde,pos,floor,g0,jR,zz1,zz2]
   ·linarith only[vn,iv,eu,rn,ki,floor,g0,jR,zz0,zz1]
   ·linarith only[iv,eu,rn,pos,floor,g0,wi,jR,zz0,zz1]
  ·linarith only[vn,iv,eu,rn,ki,lo,floor,g0,jR,zz0]
  ·linarith only[vn,iv,eu,rn,lo,floor,g0,wi,jR,zz0]
  ·linarith only[vn,iv,eu,rn,lo,floor,g0,wi,jR,zz0]
  ·obtain zz1|zz1:=y0 pd (0:ℤ)
   ·obtain zz2|zz2:=y0 pe (0:ℤ)
    ·linarith only[eu,pee,rn,zz2]
    ·obtain zz3|zz3:=y2
     ·obtain zz4|zz4:=y0 e (1:ℤ)
      ·linarith only[ii,bn,ki,so,lo,pos,g0,jR,zz0,zz3,zz4]
      ·obtain zz5|zz5:=y0 w2 (0:ℤ)
       ·linarith only[iv,eu,ki,lo,w7,pos,g0,jR,zz0,zz3,zz5]
       ·obtain zz6|zz6:=y1
        ·linarith only[ii,lo,w7,pos,g0,jR,zz0,zz5,zz6]
        ·linarith only[zz4,zz6]
     ·obtain zz4|zz4:=y0 pe (64:ℤ)
      ·linarith only[eu,pee,zz0,zz3,zz4]
      ·obtain zz5|zz5:=y0 v (1:ℤ)
       ·linarith only[ii,pee,lo,pos,g0,jR,zz0,zz4,zz5]
       ·obtain zz6|zz6:=y0 pe (65:ℤ)
        ·obtain zz7|zz7|zz7:=z6
         ·linarith only[zz5,zz7]
         ·linarith only[bn,iv,eu,pee,so,zz0,zz5,zz6,zz7]
         ·obtain zz8|zz8:=y1
          ·linarith only[ii,zz5,zz8]
          ·linarith only[pee,zz0,zz6,zz7,zz8]
        ·linarith only[ii,iv,pee,lo,pos,g0,jR,zz0,zz6]
   ·linarith only[vn,iv,eu,rn,ki,pde,floor,g0,jR,zz0,zz1]
 have gp:0<g:=by clear*-ge;omega
 have upp:8*128<=g:=Int.le_of_dvd gp gg
 rcases ht with ⟨gr,HZ,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have w3:v<=e:=by clear*-ii iv vn en ve;by_cases hv:v=1;{rw[hv,ve hv]};{omega}
  suffices answer:0<=1*k+5*r-6*e+1*w-5*g+12*i-8*v+5*(128*D)+1*cash by
   simp only[Kc.value,rate81x664,y8,if_pos gp];linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(1*k+5*r-6*e+1*w-5*g+12*i-8*v+5*(128*D)+1*cash):=by clear*-hn;omega
  obtain zz0|zz0:=HZ
  ·linarith only[bn,iv,eu,so,lo,pos,floor,upp,gr,jR,zz0]
  ·linarith only[bn,iv,eu,ki,so,lo,pos,floor,upp,jR,zz0]
 ·have w9:v<=0\/2<=r:=by clear*-ii iv vn vr;by_cases hv:v=1;{exact Or.inr (vr hv)};{exact Or.inl (by omega)}
  have w3:v<=e:=by clear*-ii iv vn en ve;by_cases hv:v=1;{rw[hv,ve hv]};{omega}
  obtain⟨gd,gde⟩:=(show (128:ℤ)∣g-(128:ℤ)*D from dvd_sub (dvd_trans (dvd_mul_left _ _) gg) dd)
  have D8:g<=(128:ℤ)*D\/(128:ℤ)<=g-(128:ℤ)*D:=by
   have hp2:0<(128:ℤ):=by positivity
   by_cases hgd:gd<=0
   ·left;nlinarith only [gde,hp2,hgd]
   ·right;have h1:1<=gd:=(by omega);nlinarith only [gde,hp2,h1]
  suffices answer:0<=1*k+5*r-6*e+1*w-5*g+12*i-8*v+5*(128*D)+1*cash by
   simp only[Kc.value,rate81x664,y8,if_pos gp];linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(1*k+5*r-6*e+1*w-5*g+12*i-8*v+5*(128*D)+1*cash):=by clear*-hn;omega
  obtain zz0|zz0:=y0 i (1:ℤ)
  ·obtain zz1|zz1:=y0 pe (0:ℤ)
   ·linarith only[eu,pee,rn,zz1]
   ·obtain zz2|zz2:=D8
    ·obtain zz3|zz3:=w9
     ·linarith only[ii,pee,pos,kn,jR,zz1,zz2,zz3]
     ·obtain zz4|zz4:=y0 pe (1:ℤ)
      ·linarith only[eu,pee,zz3,zz4]
      ·linarith only[ii,iv,pee,pos,kn,jR,zz2,zz4]
    ·linarith only[bn,iv,eu,so,pos,floor,kn,lg,jR,zz2]
  ·linarith only[iv,eu,rn,pos,kn,lg,jR,zz0]
 ·have z8:v<=0\/a=1:=by clear*-ii iv vn va;by_cases hv:v=1;{exact Or.inr (va hv)};{exact Or.inl (by omega)}
  have w3:v<=e:=by clear*-ii iv vn en ve;by_cases hv:v=1;{rw[hv,ve hv]};{omega}
  have y7:g=8*(128:ℤ)\/16*(128:ℤ)<=g:=by
   obtain⟨u9,h9⟩:=gg;have z9:0<8*(128:ℤ):=by positivity
   have z10:1<=u9:=(le_of_mul_le_mul_left (by rw[mul_one,<-h9];exact upp) z9)
   by_cases one:u9=1; ·left;rw[h9,one,mul_one]
   right;have mx:=mul_le_mul_of_nonneg_left (show 2<=u9 by omega) z9.le;linarith only[h9,mx]
  have y6:0<=(128:ℤ)*D\/k-r+w<=9*(128:ℤ)\/11*(128:ℤ)<=k-r+w:=by
   by_cases hd:0<=(128:ℤ)*D; ·exact Or.inl hd
   obtain⟨u9,h9⟩:=(ng (lt_of_not_ge hd)).2;right;have pp:0<=2*(128:ℤ):=by positivity
   rcases(show u9<=4\/5<=u9 by omega) with rR|rR
   ·left;linarith only[h9,mul_le_mul_of_nonneg_left rR pp]
   right;linarith only[h9,mul_le_mul_of_nonneg_left rR pp]
  suffices answer:0<=1*k+5*r-6*e+1*w-5*g+12*i-8*v+5*(128*D)+1*cash by
   simp only[Kc.value,rate81x664,y8,if_pos gp];linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(1*k+5*r-6*e+1*w-5*g+12*i-8*v+5*(128*D)+1*cash):=by clear*-hn;omega
  obtain zz0|zz0:=y7
  ·obtain zz1|zz1|zz1:=y6
   ·linarith only[bn,eu,so,an,pos,floor,wm,wv,wp,jR,zz0,zz1]
   ·obtain zz2|zz2:=y0 pe (384:ℤ)
    ·linarith only[bn,vn,eu,pee,so,an,lo,pos,wm,jR,zz0,zz1,zz2]
    ·obtain zz3|zz3:=y0 pt (9:ℤ)
     ·linarith only[bn,iv,eu,so,an,lo,VP,pos,floor,wm,jR,zz0,zz3]
     ·obtain zz4|zz4:=z8
      ·linarith only[ii,pee,lo,VP,pos,jR,zz0,zz2,zz3,zz4]
      ·obtain zz5|zz5:=y0 r (769:ℤ)
       ·linarith only[bn,vn,pee,so,lo,pos,wm,jR,zz0,zz1,zz2,zz4,zz5]
       ·obtain zz6|zz6:=y0 v (1:ℤ)
        ·linarith only[ii,eu,lo,VP,pos,jR,zz0,zz3,zz5,zz6]
        ·obtain zz7|zz7:=y0 pe (385:ℤ)
         ·linarith only[bn,iv,eu,pee,so,wm,zz0,zz1,zz4,zz6,zz7]
         ·linarith only[ii,iv,pee,lo,VP,pos,jR,zz0,zz3,zz7]
   ·linarith only[vn,iv,eu,lo,floor,wv,wp,jR,zz0,zz1]
  ·linarith only[ii,bn,eu,so,an,lo,pos,floor,wm,wv,jR,zz0]
def rate81x712:Kc:=⟨110,156,-140,-5,-156,299,-327,156,0⟩
theorem rate81x712Good {j l:ℕ} (lj:l+3<=j) (hl:4<=l):rate81x712.eoS 6 j l:=by
 refine⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor fee9 low low0
 have U3:(16:ℤ)∣(2:ℤ)^l:=pow_dvd_pow (2:ℤ) hl
 have⟨hp,hpe⟩:=U3
 have lh:(16:ℤ)<=(2:ℤ)^l:=Int.le_of_dvd (by positivity) ⟨hp,hpe⟩
 obtain⟨hp0,lo,gg,dd,tt,stp,ng⟩:=Q8 ft lj
 have cs:=ft.cases
 have an:=ft.an
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so₀⟩:=ft.st
 have so:=so₀
 simp only[cond_true] at cs
 have mov:0<=(2:ℤ)^l*D\/k-r+w<=-3*(2:ℤ)^l\/3*(2:ℤ)^l<=k-r+w\/k-r+w=(2:ℤ)^l\/k-r+w= -(2:ℤ)^l:=by
  by_cases hd:0<=(2:ℤ)^l*D
  ·exact Or.inl hd
  exact Or.inr (ng (lt_of_not_ge hd)).1
 have hi9:k-r+w=0\/k-r+w<=-(2:ℤ)^l\/(2:ℤ)^l<=k-r+w:=by clear*-stp;omega
 have⟨pg,pge⟩:=(show (128:ℤ)∣g from (show (8:ℤ)*16∣8*(2:ℤ)^l from mul_dvd_mul_left _ U3).trans gg)
 obtain⟨pt,VP⟩:=U3.trans tt
 have⟨pd,pde⟩:=U3.trans dd
 obtain⟨pe,pee⟩:=Int.dvd_of_emod_eq_zero er
 let w2:=pe+8*pt
 have w7:2*w2=k+w-e:=by unfold w2;clear*-pee VP;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have y2:0<=w \/ -w<=k:=by clear*-zero;omega
  have y4:v<=0\/2<=r/\w<=0:=by clear*-z3 ii iv;omega
  have z6:v<=0\/0<=w\/1-w<=k:=by clear*-z3 ii iv;omega
  have y3:k<=1\/1<=r\/w<=-1\/1<=w\/1<=i\/1<=v\/7<=cash/\20*k-43<=cash:=by
   clear*-ii vn rn g0 fee9;by_cases ck:2<=k/\r=0/\w=0/\i=0/\v=0
   ·obtain⟨hc,hr,hw,hi,hv⟩:=ck;have:=fee9 hc hr hw g0 hi hv;omega
   omega
  have z0:k<=5\/1<=r\/w<=0\/2<=w\/i<=0\/20*k-54<=cash:=by
   clear*-ii vn rn g0 iv low;by_cases ck:6<=k/\r=0/\w=1/\i=1
   ·obtain⟨hc,hr,hw,hi⟩:=ck;have:=low hc hr hw g0 hi;omega
   omega
  have G5:k<=3\/1<=r\/w<=-1\/1<=w\/i<=0\/20*k-64<=cash:=by
   clear*-ii vn rn g0 iv low0;by_cases ck:4<=k/\r=0/\w=0/\i=1
   ·obtain⟨hc,hr,hw,hi⟩:=ck;have:=low0 hc hr hw g0 hi;omega
   omega
  have nd:=node g0
  have y1:i+v<=0\/e=0:=by clear*-nd ii vn iv;omega
  have sh:=sharp g0
  have y5:r<=0\/2<=r\/w<=0\/2<=w\/k<=1:=by clear*-sh;omega
  have gp:¬0<g:=by clear*-g0;omega
  suffices answer:0<=110*k+156*r-140*e-5*w-156*g+299*i-327*v+156*((2:ℤ)^l*D)+6*cash by
   simp only[Kc.value,rate81x712,if_neg gp];linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(110*k+156*r-140*e-5*w-156*g+299*i-327*v+156*((2:ℤ)^l*D)+6*cash):=by clear*-hn;omega
  obtain zz0|zz0|zz0|zz0|zz0:=mov
  ·obtain zz1|zz1:=y0 pd (1:ℤ)
   ·obtain zz2|zz2:=y0 pe (0:ℤ)
    ·linarith only[eu,pee,rn,zz2]
    ·obtain zz3|zz3:=y4
     ·linarith only[ii,bn,pee,rn,ki,so,pos,g0,jR,zz0,zz2,zz3]
     ·obtain zz4|zz4|zz4:=hi9
      ·linarith only[ii,bn,iv,eu,so,pos,g0,jR,zz0,zz3.1,zz4]
      ·linarith only[ii,iv,eu,ki,lh,floor,g0,jR,zz0,zz3.1,zz4]
      ·linarith only[ii,iv,eu,lh,floor,g0,wi,jR,zz0,zz3.1,zz4]
   ·linarith only[ii,bn,iv,eu,rn,ki,so,pde,pos,g0,jR,zz1]
  ·obtain zz1|zz1:=y2
   ·linarith only[bn,iv,eu,ki,so,lo,lh,pos,g0,jR,zz0,zz1]
   ·linarith only[ii,bn,iv,eu,so,lo,lh,floor,g0,jR,zz0,zz1]
  ·linarith only[ii,iv,eu,rn,lo,lh,floor,g0,wi,jR,zz0]
  ·obtain zz1|zz1:=y0 pe (0:ℤ)
   ·linarith only[eu,pee,rn,zz1]
   ·obtain zz2|zz2|zz2|zz2|zz2|zz2:=z0
    ·linarith only[vn,iv,lh,wi,zz0,zz2]
    ·obtain zz3|zz3|zz3|zz3|zz3:=y5
     ·linarith only[zz2,zz3]
     ·obtain zz4|zz4:=y0 pe (1:ℤ)
      ·linarith only[eu,pee,zz3,zz4]
      ·obtain zz5|zz5:=y4
       ·obtain zz6|zz6:=y1
        ·linarith only[eu,pee,lo,lh,floor,g0,wi,jR,zz0,zz4,zz5,zz6]
        ·linarith only[iv,lo,lh,floor,g0,wi,jR,zz0,zz3,zz5,zz6]
       ·linarith only[ii,iv,pee,lo,lh,floor,g0,jR,zz0,zz3,zz4,zz5.2]
     ·obtain zz4|zz4:=y1
      ·linarith only[ii,pee,lo,lh,floor,g0,jR,zz0,zz1,zz2,zz3,zz4]
      ·obtain zz5|zz5:=y4
       ·linarith only[ii,lo,lh,floor,g0,jR,zz0,zz2,zz3,zz4,zz5]
       ·linarith only[ii,iv,lo,lh,floor,g0,jR,zz0,zz3,zz4,zz5.1]
     ·obtain zz4|zz4:=y4
      ·obtain zz5|zz5:=y0 pe (2:ℤ)
       ·obtain zz6|zz6:=y0 k (16:ℤ)
        ·obtain zz7|zz7:=y0 cash (67:ℤ)
         ·obtain zz8|zz8:=y1
          ·linarith only[vn,lh,wi,zz0,zz6,zz8]
          ·obtain zz9|zz9:=y0 pe (1:ℤ)
           ·linarith only[pee,zz2,zz8,zz9]
           ·linarith only[iv,pee,lo,lh,floor,g0,wi,jR,zz0,zz4,zz8,zz9]
         ·obtain zz8|zz8:=y1
          ·linarith only[vn,lh,wi,zz0,zz6,zz8]
          ·linarith only[lo,g0,wi,jR,zz0,zz2,zz3,zz4,zz6,zz7,zz8]
        ·obtain zz7|zz7:=y0 r (2:ℤ)
         ·obtain zz8|zz8:=y0 pe (1:ℤ)
          ·obtain zz9|zz9:=y1
           ·linarith only[vn,wi,zz3,zz7,zz9]
           ·linarith only[pee,zz2,zz8,zz9]
          ·linarith only[en,pee,zz7,zz8]
         ·obtain zz8|zz8:=y0 pe (1:ℤ)
          ·linarith only[eu,pee,zz7,zz8]
          ·obtain zz9|zz9:=y1
           ·linarith only[eu,pee,lo,floor,g0,wi,jR,zz0,zz4,zz6,zz8,zz9]
           ·linarith only[iv,lo,floor,g0,wi,jR,zz0,zz4,zz6,zz7,zz9]
       ·linarith only[iv,eu,pee,lo,lh,floor,g0,wi,jR,zz0,zz4,zz5]
      ·linarith only[zz3,zz4.2]
     ·linarith only[vn,iv,lh,wi,zz0,zz3]
    ·obtain zz3|zz3:=y0 pe (1:ℤ)
     ·obtain zz4|zz4|zz4|zz4|zz4|zz4:=G5
      ·linarith only[rn,lh,zz0,zz2,zz4]
      ·obtain zz5|zz5:=y4
       ·linarith only[ii,pee,lo,lh,floor,g0,jR,zz0,zz1,zz2,zz4,zz5]
       ·linarith only[eu,pee,zz3,zz5.1]
      ·obtain zz5|zz5:=y4
       ·linarith only[ii,pee,rn,lo,lh,floor,g0,jR,zz0,zz1,zz4,zz5]
       ·linarith only[eu,pee,zz3,zz5.1]
      ·linarith only[zz2,zz4]
      ·obtain zz5|zz5:=y4
       ·obtain zz6|zz6|zz6|zz6|zz6|zz6|zz6:=y3
        ·linarith only[rn,lh,zz0,zz2,zz6]
        ·linarith only[ii,pee,lo,lh,floor,g0,jR,zz0,zz1,zz2,zz5,zz6]
        ·linarith only[ii,pee,rn,lo,lh,floor,g0,jR,zz0,zz1,zz5,zz6]
        ·linarith only[zz2,zz6]
        ·linarith only[zz4,zz6]
        ·linarith only[zz5,zz6]
        ·linarith only[ii,pee,rn,lo,lh,g0,wi,jR,zz0,zz1,zz5,zz6.2]
       ·linarith only[eu,pee,zz3,zz5.1]
      ·linarith only[ii,iv,pee,rn,lo,lh,g0,wi,jR,zz0,zz1,zz4]
     ·linarith only[ii,iv,en,pee,lo,lh,floor,g0,jR,zz0,zz2,zz3]
    ·obtain zz3|zz3:=y4
     ·obtain zz4|zz4:=y0 k (16:ℤ)
      ·obtain zz5|zz5:=y0 cash (67:ℤ)
       ·obtain zz6|zz6:=y1
        ·linarith only[vn,lh,wi,zz0,zz4,zz6]
        ·obtain zz7|zz7:=y0 pe (1:ℤ)
         ·linarith only[vn,iv,pee,wi,zz2,zz6,zz7]
         ·linarith only[iv,pee,lo,lh,floor,g0,wi,jR,zz0,zz3,zz6,zz7]
       ·obtain zz6|zz6:=y1
        ·linarith only[vn,lh,wi,zz0,zz4,zz6]
        ·linarith only[iv,lo,g0,wi,jR,zz0,zz2,zz3,zz4,zz5,zz6]
      ·obtain zz5|zz5:=y0 w2 (9:ℤ)
       ·linarith only[eu,w7,zz2,zz4,zz5]
       ·obtain zz6|zz6:=y0 pt (2:ℤ)
        ·linarith only[eu,lo,VP,w7,floor,g0,wi,jR,zz0,zz3,zz4,zz5,zz6]
        ·obtain zz7|zz7:=y0 pe (1:ℤ)
         ·obtain zz8|zz8:=y1
          ·linarith only[vn,eu,pee,wi,zz2,zz7,zz8]
          ·linarith only[vn,iv,pee,wi,zz2,zz7,zz8]
         ·linarith only[iv,eu,pee,lo,VP,floor,g0,wi,jR,zz0,zz3,zz6,zz7]
     ·linarith only[zz2,zz3.2]
    ·obtain zz3|zz3:=y4
     ·obtain zz4|zz4:=y0 pe (1:ℤ)
      ·obtain zz5|zz5|zz5|zz5|zz5|zz5|zz5:=y3
       ·linarith only[lh,wi,zz0,zz2,zz5]
       ·obtain zz6|zz6|zz6|zz6|zz6:=y5
        ·linarith only[zz5,zz6]
        ·linarith only[eu,pee,zz4,zz6]
        ·linarith only[ii,pee,lo,lh,floor,g0,jR,zz0,zz1,zz3,zz5,zz6]
        ·linarith only[eu,pee,wi,zz2,zz4,zz6]
        ·linarith only[lh,wi,zz0,zz2,zz6]
       ·linarith only[ii,pee,rn,lo,lh,floor,g0,jR,zz0,zz1,zz3,zz5]
       ·obtain zz6|zz6|zz6|zz6|zz6:=y5
        ·linarith only[wi,zz2,zz5,zz6]
        ·linarith only[eu,pee,zz4,zz6]
        ·linarith only[zz5,zz6]
        ·linarith only[eu,pee,wi,zz2,zz4,zz6]
        ·linarith only[lh,wi,zz0,zz2,zz6]
       ·linarith only[zz2,zz5]
       ·linarith only[zz3,zz5]
       ·linarith only[ii,pee,rn,lo,lh,g0,wi,jR,zz0,zz1,zz3,zz5.2]
      ·linarith only[eu,pee,lo,lh,floor,g0,wi,jR,zz0,zz2,zz3,zz4]
     ·obtain zz4|zz4:=y1
      ·linarith only[ii,eu,lo,lh,floor,g0,jR,zz0,zz3.1,zz3.2,zz4]
      ·linarith only[ii,iv,lo,lh,floor,g0,jR,zz0,zz3.1,zz3.2,zz4]
    ·linarith only[ii,iv,pee,rn,lo,lh,g0,wi,jR,zz0,zz1,zz2]
  ·obtain zz1|zz1:=y1
   ·obtain zz2|zz2:=y0 w2 (0:ℤ)
    ·obtain zz3|zz3:=y2
     ·linarith only[vn,eu,ki,w7,zz1,zz2,zz3]
     ·linarith only[eu,w7,zz2,zz3]
    ·linarith only[ii,bn,en,so,lo,w7,pos,g0,jR,zz0,zz1,zz2]
   ·obtain zz2|zz2:=y2
    ·obtain zz3|zz3:=y0 k (0:ℤ)
     ·linarith only[iv,ki,lo,pos,g0,jR,zz0,zz1,zz2,zz3]
     ·linarith only[bn,ki,so,lo,pos,g0,jR,zz0,zz1,zz2,zz3]
    ·obtain zz3|zz3|zz3:=z6
     ·linarith only[ii,bn,so,lo,pos,g0,jR,zz0,zz1,zz2,zz3]
     ·linarith only[bn,ki,so,lo,pos,g0,jR,zz0,zz1,zz2,zz3]
     ·linarith only[ii,bn,iv,so,lo,pos,g0,jR,zz0,zz1,zz3]
 have gp:0<g:=by clear*-ge;omega
 have upp:8*(2:ℤ)^l<=g:=Int.le_of_dvd gp gg
 rcases ht with ⟨gr,HZ,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have w3:v<=e:=by clear*-ii iv vn en ve;by_cases hv:v=1;{rw[hv,ve hv]};{omega}
  suffices answer:0<=110*k+156*r-140*e-5*w-156*g+299*i-327*v+156*((2:ℤ)^l*D)+6*cash by
   simp only[Kc.value,rate81x712,if_pos gp];linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(110*k+156*r-140*e-5*w-156*g+299*i-327*v+156*((2:ℤ)^l*D)+6*cash):=by clear*-hn;omega
  obtain zz0|zz0:=HZ
  ·linarith only[bn,iv,eu,so,lo,lh,pos,floor,upp,gr,jR,zz0]
  ·linarith only[bn,iv,eu,ki,so,lo,lh,pos,floor,upp,jR,zz0]
 ·have w9:v<=0\/2<=r:=by clear*-ii iv vn vr;by_cases hv:v=1;{exact Or.inr (vr hv)};{exact Or.inl (by omega)}
  have w3:v<=e:=by clear*-ii iv vn en ve;by_cases hv:v=1;{rw[hv,ve hv]};{omega}
  obtain⟨gd,gde⟩:=(show (2:ℤ)^l∣g-(2:ℤ)^l*D from dvd_sub (dvd_trans (dvd_mul_left _ _) gg) dd)
  have D8:g<=(2:ℤ)^l*D\/(2:ℤ)^l<=g-(2:ℤ)^l*D:=by
   have hp2:0<(2:ℤ)^l:=by positivity
   by_cases hgd:gd<=0
   ·left;nlinarith only [gde,hp2,hgd]
   ·right;have h1:1<=gd:=(by omega);nlinarith only [gde,hp2,h1]
  suffices answer:0<=110*k+156*r-140*e-5*w-156*g+299*i-327*v+156*((2:ℤ)^l*D)+6*cash by
   simp only[Kc.value,rate81x712,if_pos gp];linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(110*k+156*r-140*e-5*w-156*g+299*i-327*v+156*((2:ℤ)^l*D)+6*cash):=by clear*-hn;omega
  obtain zz0|zz0:=y0 e (1:ℤ)
  ·linarith only[ii,bn,rn,so,pos,w3,kn,lg,jR,zz0]
  ·obtain zz1|zz1:=y0 pe (0:ℤ)
   ·linarith only[eu,pee,rn,zz1]
   ·obtain zz2|zz2:=D8
    ·obtain zz3|zz3:=w9
     ·linarith only[ii,bn,pee,so,pos,kn,jR,zz0,zz1,zz2,zz3]
     ·linarith only[ii,bn,eu,so,pos,w3,kn,jR,zz2,zz3]
    ·linarith only[bn,iv,eu,so,lh,pos,w3,kn,lg,jR,zz2]
 ·have z8:v<=0\/a=1:=by clear*-ii iv vn va;by_cases hv:v=1;{exact Or.inr (va hv)};{exact Or.inl (by omega)}
  have w3:v<=e:=by clear*-ii iv vn en ve;by_cases hv:v=1;{rw[hv,ve hv]};{omega}
  have y7:g=8*(2:ℤ)^l\/16*(2:ℤ)^l<=g:=by
   obtain⟨u9,h9⟩:=gg;have z9:0<8*(2:ℤ)^l:=by positivity
   have z10:1<=u9:=(le_of_mul_le_mul_left (by rw[mul_one,<-h9];exact upp) z9)
   by_cases one:u9=1; ·left;rw[h9,one,mul_one]
   right;have mx:=mul_le_mul_of_nonneg_left (show 2<=u9 by omega) z9.le;linarith only[h9,mx]
  have y6:0<=(2:ℤ)^l*D\/k-r+w<=9*(2:ℤ)^l\/11*(2:ℤ)^l<=k-r+w:=by
   by_cases hd:0<=(2:ℤ)^l*D; ·exact Or.inl hd
   obtain⟨u9,h9⟩:=(ng (lt_of_not_ge hd)).2;right;have pp:0<=2*(2:ℤ)^l:=by positivity
   rcases(show u9<=4\/5<=u9 by omega) with rR|rR
   ·left;linarith only[h9,mul_le_mul_of_nonneg_left rR pp]
   right;linarith only[h9,mul_le_mul_of_nonneg_left rR pp]
  suffices answer:0<=110*k+156*r-140*e-5*w-156*g+299*i-327*v+156*((2:ℤ)^l*D)+6*cash by
   simp only[Kc.value,rate81x712,if_pos gp];linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(110*k+156*r-140*e-5*w-156*g+299*i-327*v+156*((2:ℤ)^l*D)+6*cash):=by clear*-hn;omega
  obtain zz0|zz0|zz0:=y6
  ·linarith only[ii,bn,eu,so,an,lh,pos,upp,wm,wv,wp,jR,zz0]
  ·linarith only[ii,bn,iv,eu,so,an,lo,lh,pos,upp,wm,jR,zz0]
  ·obtain zz1|zz1:=y7
   ·obtain zz2|zz2:=y0 w (171:ℤ)
    ·linarith only[ii,eu,an,lo,lh,floor,wm,wv,jR,zz0,zz1,zz2]
    ·obtain zz3|zz3:=y0 k (90:ℤ)
     ·linarith only[vn,iv,lo,lh,pos,wv,wp,jR,zz0,zz1,zz3]
     ·obtain zz4|zz4:=y0 r (86:ℤ)
      ·linarith only[vn,eu,an,lo,pos,wm,wv,jR,zz1,zz2,zz3,zz4]
      ·obtain zz5|zz5:=y0 pe (43:ℤ)
       ·linarith only[eu,pee,zz4,zz5]
       ·obtain zz6|zz6:=y0 k (91:ℤ)
        ·linarith only[pee,lo,lh,pos,w3,wv,wp,jR,zz0,zz1,zz5,zz6]
        ·obtain zz7|zz7:=y0 pg (2:ℤ)
         ·obtain zz8|zz8:=z8
          ·linarith only[ii,pee,lo,pge,floor,wv,wp,jR,zz1,zz5,zz6,zz7,zz8]
          ·linarith only[ii,pee,lo,pge,floor,wm,wv,jR,zz0,zz1,zz5,zz6,zz7,zz8]
         ·linarith only[vn,iv,eu,lo,pge,floor,wv,wp,jR,zz0,zz1,zz7]
   ·linarith only[ii,bn,eu,so,an,lo,lh,pos,wm,wv,wp,jR,zz1]
def rate81x758:Kc:=⟨24,30,-15,-3,-30,62,-75,30,0⟩
theorem rate81x758Good {j l:ℕ} (lj:l+3<=j) (hl:l=1):rate81x758.eoS 2 j l:=by
 refine⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor fee9 low low0
 have y8:(2:ℤ)^l=2:=by rw[hl];decide
 obtain⟨hp0,lo,gg,dd,tt,stp,ng⟩:=Q8 ft lj
 have cs:=ft.cases
 have an:=ft.an
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so₀⟩:=ft.st
 have so:=so₀
 simp only[y8,cond_true] at lo gg dd tt stp ng cs
 have mov:0<=D\/k-r+w<=-3*2\/3*2<=k-r+w\/k-r+w=2\/k-r+w= -2:=by
  by_cases hd:0<=D
  ·exact Or.inl hd
  exact Or.inr (ng (by omega)).1
 have⟨pg,pge⟩:=gg
 obtain⟨pt,VP⟩:=tt
 have⟨pd,pde⟩:=dd
 obtain⟨pe,pee⟩:=Int.dvd_of_emod_eq_zero er
 have hi9:k-r+w=0\/k-r+w<=-2\/2<=k-r+w:=by clear*-stp;omega
 let w2:=pe+1*pt
 have w7:2*w2=k+w-e:=by unfold w2;clear*-pee VP;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have y2:0<=w \/ -w<=k:=by clear*-zero;omega
  have y4:v<=0\/2<=r/\w<=0:=by clear*-z3 ii iv;omega
  have z6:v<=0\/0<=w\/1-w<=k:=by clear*-z3 ii iv;omega
  have y3:k<=1\/1<=r\/w<=-1\/1<=w\/1<=i\/1<=v\/7<=cash/\20*k-43<=cash:=by
   clear*-ii vn rn g0 fee9;by_cases ck:2<=k/\r=0/\w=0/\i=0/\v=0
   ·obtain⟨hc,hr,hw,hi,hv⟩:=ck;have:=fee9 hc hr hw g0 hi hv;omega
   omega
  have z0:k<=5\/1<=r\/w<=0\/2<=w\/i<=0\/20*k-54<=cash:=by
   clear*-ii vn rn g0 iv low;by_cases ck:6<=k/\r=0/\w=1/\i=1
   ·obtain⟨hc,hr,hw,hi⟩:=ck;have:=low hc hr hw g0 hi;omega
   omega
  have G5:k<=3\/1<=r\/w<=-1\/1<=w\/i<=0\/20*k-64<=cash:=by
   clear*-ii vn rn g0 iv low0;by_cases ck:4<=k/\r=0/\w=0/\i=1
   ·obtain⟨hc,hr,hw,hi⟩:=ck;have:=low0 hc hr hw g0 hi;omega
   omega
  have nd:=node g0
  have y1:i+v<=0\/e=0:=by clear*-nd ii vn iv;omega
  have sh:=sharp g0
  have y5:r<=0\/2<=r\/w<=0\/2<=w\/k<=1:=by clear*-sh;omega
  have gp:¬0<g:=by clear*-g0;omega
  suffices answer:0<=24*k+30*r-15*e-3*w-30*g+62*i-75*v+30*(2*D)+2*cash by
   simp only[Kc.value,rate81x758,y8,if_neg gp];linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(24*k+30*r-15*e-3*w-30*g+62*i-75*v+30*(2*D)+2*cash):=by clear*-hn;omega
  obtain zz0|zz0:=y0 pe (0:ℤ)
  ·linarith only[eu,pee,rn,zz0]
  ·obtain zz1|zz1|zz1|zz1|zz1:=mov
   ·obtain zz2|zz2:=y1
    ·linarith only[ii,bn,pee,rn,ki,so,pos,g0,jR,zz0,zz1,zz2]
    ·obtain zz3|zz3:=y4
     ·linarith only[ii,bn,rn,ki,so,pos,g0,jR,zz1,zz2,zz3]
     ·obtain zz4|zz4:=y2
      ·linarith only[ii,bn,iv,so,pos,g0,jR,zz1,zz2,zz3.1,zz4]
      ·linarith only[ii,bn,iv,so,pos,g0,jR,zz1,zz2,zz3.1,zz4]
   ·obtain zz2|zz2:=y2
    ·linarith only[bn,iv,eu,ki,so,lo,pos,g0,jR,zz1,zz2]
    ·linarith only[ii,bn,iv,eu,so,lo,pos,g0,jR,zz1,zz2]
   ·linarith only[ii,iv,pee,rn,lo,floor,g0,wi,jR,zz0,zz1]
   ·obtain zz2|zz2:=y4
    ·obtain zz3|zz3|zz3|zz3|zz3|zz3|zz3:=y3
     ·linarith only[pee,rn,lo,pos,g0,wi,jR,zz0,zz1,zz2,zz3]
     ·linarith only[ii,pee,lo,pos,g0,wi,jR,zz0,zz1,zz2,zz3]
     ·linarith only[ii,pee,rn,lo,pos,g0,jR,zz0,zz1,zz2,zz3]
     ·linarith only[ii,pee,lo,pos,g0,wi,jR,zz0,zz1,zz2,zz3]
     ·linarith only[pee,rn,lo,pos,g0,wi,jR,zz0,zz1,zz2,zz3]
     ·linarith only[zz2,zz3]
     ·linarith only[ii,pee,rn,lo,g0,wi,jR,zz0,zz1,zz2,zz3.1]
    ·linarith only[ii,iv,eu,lo,pos,g0,jR,zz1,zz2.1,zz2.2]
   ·obtain zz2|zz2:=y1
    ·obtain zz3|zz3:=y0 pe (1:ℤ)
     ·obtain zz4|zz4:=y2
      ·linarith only[vn,eu,pee,ki,zz1,zz2,zz3,zz4]
      ·linarith only[eu,pee,zz1,zz3,zz4]
     ·linarith only[ii,bn,en,pee,so,lo,pos,g0,jR,zz1,zz2,zz3]
    ·obtain zz3|zz3:=y2
     ·obtain zz4|zz4:=y4
      ·linarith only[bn,ki,so,lo,pos,g0,jR,zz1,zz2,zz3,zz4]
      ·linarith only[bn,ki,so,lo,pos,g0,jR,zz1,zz2,zz3,zz4.1]
     ·obtain zz4|zz4|zz4:=z6
      ·linarith only[ii,bn,so,lo,pos,g0,jR,zz1,zz2,zz3,zz4]
      ·linarith only[ii,bn,so,lo,pos,g0,jR,zz1,zz2,zz3,zz4]
      ·obtain zz5|zz5:=y0 k (2:ℤ)
       ·linarith only[ii,bn,so,lo,pos,g0,jR,zz1,zz2,zz4,zz5]
       ·linarith only[ii,iv,lo,pos,g0,jR,zz1,zz2,zz4,zz5]
 have gp:0<g:=by clear*-ge;omega
 have upp:8*2<=g:=Int.le_of_dvd gp gg
 rcases ht with ⟨gr,HZ,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have w3:v<=e:=by clear*-ii iv vn en ve;by_cases hv:v=1;{rw[hv,ve hv]};{omega}
  suffices answer:0<=24*k+30*r-15*e-3*w-30*g+62*i-75*v+30*(2*D)+2*cash by
   simp only[Kc.value,rate81x758,y8,if_pos gp];linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(24*k+30*r-15*e-3*w-30*g+62*i-75*v+30*(2*D)+2*cash):=by clear*-hn;omega
  obtain zz0|zz0:=HZ
  ·linarith only[ii,bn,eu,so,lo,pos,w3,upp,gr,jR,zz0]
  ·linarith only[bn,iv,eu,ki,so,lo,pos,floor,upp,jR,zz0]
 ·have w9:v<=0\/2<=r:=by clear*-ii iv vn vr;by_cases hv:v=1;{exact Or.inr (vr hv)};{exact Or.inl (by omega)}
  have w3:v<=e:=by clear*-ii iv vn en ve;by_cases hv:v=1;{rw[hv,ve hv]};{omega}
  obtain⟨gd,gde⟩:=(show (2:ℤ)∣g-(2:ℤ)*D from dvd_sub (dvd_trans (dvd_mul_left _ _) gg) dd)
  have D8:g<=(2:ℤ)*D\/(2:ℤ)<=g-(2:ℤ)*D:=by
   have hp2:0<(2:ℤ):=by positivity
   by_cases hgd:gd<=0
   ·left;nlinarith only [gde,hp2,hgd]
   ·right;have h1:1<=gd:=(by omega);nlinarith only [gde,hp2,h1]
  suffices answer:0<=24*k+30*r-15*e-3*w-30*g+62*i-75*v+30*(2*D)+2*cash by
   simp only[Kc.value,rate81x758,y8,if_pos gp];linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(24*k+30*r-15*e-3*w-30*g+62*i-75*v+30*(2*D)+2*cash):=by clear*-hn;omega
  obtain zz0|zz0:=y0 e (1:ℤ)
  ·linarith only[ii,bn,rn,so,pos,w3,kn,lg,jR,zz0]
  ·obtain zz1|zz1:=y0 pe (0:ℤ)
   ·linarith only[eu,pee,rn,zz1]
   ·obtain zz2|zz2:=D8
    ·obtain zz3|zz3:=w9
     ·linarith only[ii,bn,pee,so,pos,kn,jR,zz0,zz1,zz2,zz3]
     ·linarith only[ii,bn,iv,eu,so,pos,kn,jR,zz2,zz3]
    ·obtain zz3|zz3:=y0 k (0:ℤ)
     ·linarith only[bn,vn,iv,pee,so,kn,zz0,zz1,zz3]
     ·obtain zz4|zz4:=y0 i (1:ℤ)
      ·obtain zz5|zz5:=y0 pe (1:ℤ)
       ·linarith only[eu,pee,lg,zz2,zz4,zz5]
       ·obtain zz6|zz6:=y0 v (1:ℤ)
        ·linarith only[ii,bn,eu,pee,so,pos,kn,lg,jR,zz5,zz6]
        ·obtain zz7|zz7:=y0 k (5:ℤ)
         ·obtain zz8|zz8:=y0 pe (4:ℤ)
          ·obtain zz9|zz9:=y0 k (3:ℤ)
           ·linarith only[bn,pee,so,kn,zz0,zz4,zz5,zz6,zz9]
           ·obtain zz10|zz10:=y0 (8*pg-pd) (2:ℤ)
            ·linarith only[ii,iv,pee,pge,pde,pos,w3,kn,jR,zz5,zz9,zz10]
            ·obtain zz11|zz11:=y0 (8*pg-pd) (3:ℤ)
             ·obtain zz12|zz12:=y0 pe (2:ℤ)
              ·linarith only[eu,pee,pge,pde,lg,zz4,zz10,zz12]
              ·linarith only[ii,bn,iv,pee,so,pge,pde,pos,w3,kn,jR,zz11,zz12]
             ·obtain zz12|zz12:=y0 pe (3:ℤ)
              ·linarith only[eu,pee,pge,pde,lg,zz4,zz11,zz12]
              ·obtain zz13|zz13:=y0 (8*pg-pd) (4:ℤ)
               ·linarith only[ii,bn,iv,pee,so,pge,pde,pos,w3,kn,jR,zz12,zz13]
               ·linarith only[eu,pee,pge,pde,lg,zz4,zz8,zz13]
          ·linarith only[bn,pee,so,kn,zz0,zz4,zz6,zz7,zz8]
         ·linarith only[ii,bn,iv,eu,so,pos,lg,jR,zz7]
      ·linarith only[bn,iv,eu,so,pos,lg,jR,zz3,zz4]
 ·have z8:v<=0\/a=1:=by clear*-ii iv vn va;by_cases hv:v=1;{exact Or.inr (va hv)};{exact Or.inl (by omega)}
  have w3:v<=e:=by clear*-ii iv vn en ve;by_cases hv:v=1;{rw[hv,ve hv]};{omega}
  have y7:g=8*(2:ℤ)\/16*(2:ℤ)<=g:=by
   obtain⟨u9,h9⟩:=gg;have z9:0<8*(2:ℤ):=by positivity
   have z10:1<=u9:=(le_of_mul_le_mul_left (by rw[mul_one,<-h9];exact upp) z9)
   by_cases one:u9=1; ·left;rw[h9,one,mul_one]
   right;have mx:=mul_le_mul_of_nonneg_left (show 2<=u9 by omega) z9.le;linarith only[h9,mx]
  have y6:0<=(2:ℤ)*D\/k-r+w<=9*(2:ℤ)\/11*(2:ℤ)<=k-r+w:=by
   by_cases hd:0<=(2:ℤ)*D; ·exact Or.inl hd
   obtain⟨u9,h9⟩:=(ng (lt_of_not_ge hd)).2;right;have pp:0<=2*(2:ℤ):=by positivity
   rcases(show u9<=4\/5<=u9 by omega) with rR|rR
   ·left;linarith only[h9,mul_le_mul_of_nonneg_left rR pp]
   right;linarith only[h9,mul_le_mul_of_nonneg_left rR pp]
  suffices answer:0<=24*k+30*r-15*e-3*w-30*g+62*i-75*v+30*(2*D)+2*cash by
   simp only[Kc.value,rate81x758,y8,if_pos gp];linarith only[answer]
  by_contra! hn
  have jR:0<=-1-(24*k+30*r-15*e-3*w-30*g+62*i-75*v+30*(2*D)+2*cash):=by clear*-hn;omega
  obtain zz0|zz0:=y0 pd (0:ℤ)
  ·obtain zz1|zz1:=y0 k (9:ℤ)
   ·linarith only[bn,vn,iv,eu,so,an,lo,pos,upp,wm,jR,zz1]
   ·obtain zz2|zz2:=y0 k (10:ℤ)
    ·obtain zz3|zz3:=y0 w2 (15:ℤ)
     ·linarith only[bn,vn,eu,so,an,lo,w7,pos,upp,wm,jR,zz2,zz3]
     ·linarith only[bn,vn,iv,so,an,lo,w7,pos,upp,wm,jR,zz2,zz3]
    ·obtain zz3|zz3:=y0 w2 (15:ℤ)
     ·linarith only[ii,bn,eu,so,an,lo,w7,pos,upp,wm,jR,zz2,zz3]
     ·obtain zz4|zz4:=y0 r (11:ℤ)
      ·linarith only[vn,iv,an,upp,wm,wv,zz4]
      ·obtain zz5|zz5|zz5:=y6
       ·linarith only[pde,zz0,zz5]
       ·obtain zz6|zz6:=y7
        ·obtain zz7|zz7:=z8
         ·linarith only[ii,bn,so,an,lo,w7,pos,wm,jR,zz3,zz5,zz6,zz7]
         ·obtain zz8|zz8:=y0 k (12:ℤ)
          ·linarith only[ii,bn,eu,so,lo,pos,wm,jR,zz5,zz6,zz7,zz8]
          ·linarith only[ii,iv,eu,lo,pos,wm,jR,zz5,zz6,zz7,zz8]
        ·linarith only[ii,bn,eu,so,an,lo,pos,w3,wm,jR,zz5,zz6]
       ·obtain zz6|zz6:=y7
        ·obtain zz7|zz7:=y0 pe (6:ℤ)
         ·obtain zz8|zz8:=y0 k (12:ℤ)
          ·obtain zz9|zz9:=y0 i (1:ℤ)
           ·linarith only[pee,wp,zz4,zz5,zz6,zz7,zz8,zz9]
           ·linarith only[iv,eu,lo,pos,wp,jR,zz4,zz5,zz6,zz9]
          ·obtain zz9|zz9:=z8
           ·obtain zz10|zz10:=y0 w (22:ℤ)
            ·linarith only[ii,eu,lo,pos,jR,zz4,zz6,zz8,zz9,zz10]
            ·linarith only[eu,pee,lo,pos,wp,jR,zz6,zz7,zz8,zz9,zz10]
           ·linarith only[eu,pee,lo,pos,wm,wv,wp,jR,zz6,zz7,zz8,zz9]
         ·linarith only[ii,bn,pee,so,lo,pos,w3,wv,jR,zz5,zz6,zz7]
        ·obtain zz7|zz7:=y0 i (1:ℤ)
         ·obtain zz8|zz8:=y0 r (22:ℤ)
          ·linarith only[vn,an,wm,wv,zz6,zz7,zz8]
          ·obtain zz9|zz9:=z8
           ·obtain zz10|zz10:=y0 pg (3:ℤ)
            ·linarith only[ii,bn,eu,so,an,lo,pge,pos,wm,jR,zz8,zz9,zz10]
            ·linarith only[ii,bn,eu,so,an,lo,pge,pos,wm,wv,wp,jR,zz10]
           ·linarith only[ii,bn,eu,so,lo,pos,wm,wv,jR,zz6,zz8,zz9]
         ·linarith only[bn,vn,eu,so,an,lo,pos,wm,wv,jR,zz6,zz7]
  ·linarith only[ii,bn,eu,so,an,pde,pos,upp,wm,wv,wp,jR,zz0]
theorem rate81x87 {j l:ℕ} {i b v k r e w g a z u n D:ℤ}
  (ft:Frame j l i b v k r e w g a z u n D) (lj:l+3<=j) (hl:l=2)
  (node:g=0->(i=1\/v=1)->e=0) (sharp:g=0->r=1->w=1->k<=1) :
  0<=11*k+11*r-5*e-2*w-11*g+52*i-35*v+11*((2:ℤ)^l*D)-38*b:=by
 have y8:(2:ℤ)^l=4:=by rw[hl];decide
 obtain⟨hp0,lo,gg,dd,tt,stp,ng⟩:=Q8 ft lj
 have cs:=ft.cases
 have an:=ft.an
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so₀⟩:=ft.st
 have so:=so₀
 simp only[y8,cond_true] at lo gg dd tt stp ng cs
 have mov:0<=D\/k-r+w<=-3*4\/3*4<=k-r+w\/k-r+w=4\/k-r+w= -4:=by
  by_cases hd:0<=D
  ·exact Or.inl hd
  exact Or.inr (ng (by omega)).1
 have⟨pg,pge⟩:=gg
 obtain⟨pt,VP⟩:=tt
 have⟨pd,pde⟩:=dd
 obtain⟨pe,pee⟩:=Int.dvd_of_emod_eq_zero er
 have hi9:k-r+w=0\/k-r+w<=-4\/4<=k-r+w:=by clear*-stp;omega
 let w2:=pe+2*pt
 have w7:2*w2=k+w-e:=by unfold w2;clear*-pee VP;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have y2:0<=w \/ -w<=k:=by clear*-zero;omega
  have y4:v<=0\/2<=r/\w<=0:=by clear*-z3 ii iv;omega
  have z6:v<=0\/0<=w\/1-w<=k:=by clear*-z3 ii iv;omega
  have nd:=node g0
  have y1:i+v<=0\/e=0:=by clear*-nd ii vn iv;omega
  have sh:=sharp g0
  have y5:r<=0\/2<=r\/w<=0\/2<=w\/k<=1:=by clear*-sh;omega
  have gp:¬0<g:=by clear*-g0;omega
  suffices answer:0<=11*k+11*r-5*e-2*w-11*g+52*i-35*v+11*(4*D)-38*b by
   simpa only[y8] using answer
  by_contra! hn
  have jR:0<=-1-(11*k+11*r-5*e-2*w-11*g+52*i-35*v+11*(4*D)-38*b):=by clear*-hn;omega
  obtain zz0|zz0:=y0 pe (0:ℤ)
  ·linarith only[eu,pee,rn,zz0]
  ·obtain zz1|zz1|zz1|zz1|zz1:=mov
   ·obtain zz2|zz2:=y1
    ·linarith only[ii,bi,pee,rn,ki,so,g0,jR,zz0,zz1,zz2]
    ·obtain zz3|zz3:=y4
     ·linarith only[ii,bi,rn,ki,so,g0,jR,zz1,zz2,zz3]
     ·obtain zz4|zz4:=y2
      ·linarith only[ii,bi,iv,so,g0,jR,zz1,zz2,zz3.1,zz4]
      ·linarith only[ii,bi,iv,so,g0,jR,zz1,zz2,zz3.1,zz4]
   ·obtain zz2|zz2:=y2
    ·linarith only[bi,iv,eu,ki,so,lo,g0,jR,zz1,zz2]
    ·linarith only[ii,bi,iv,eu,so,lo,g0,jR,zz1,zz2]
   ·linarith only[ii,bi,iv,pee,rn,lo,g0,wi,jR,zz0,zz1]
   ·obtain zz2|zz2:=y4
    ·linarith only[ii,bi,pee,rn,lo,g0,wi,jR,zz0,zz1,zz2]
    ·linarith only[ii,bi,iv,eu,lo,g0,jR,zz1,zz2.1,zz2.2]
   ·obtain zz2|zz2:=y1
    ·obtain zz3|zz3:=y0 k (3:ℤ)
     ·obtain zz4|zz4:=y2
      ·obtain zz5|zz5:=y0 pe (2:ℤ)
       ·linarith only[vn,eu,pee,ki,zz1,zz2,zz4,zz5]
       ·linarith only[bi,pee,ki,so,lo,g0,jR,zz1,zz2,zz4,zz5]
      ·obtain zz5|zz5:=y0 pe (2:ℤ)
       ·linarith only[eu,pee,zz1,zz4,zz5]
       ·linarith only[ii,bi,pee,so,lo,g0,jR,zz1,zz2,zz4,zz5]
     ·linarith only[ii,bi,pee,rn,lo,g0,jR,zz0,zz1,zz2,zz3]
    ·obtain zz3|zz3:=y0 k (6:ℤ)
     ·obtain zz4|zz4:=y2
      ·obtain zz5|zz5:=y0 pe (2:ℤ)
       ·linarith only[vn,iv,pee,ki,zz1,zz2,zz4,zz5]
       ·obtain zz6|zz6:=y0 i (1:ℤ)
        ·linarith only[bi,pee,so,lo,g0,jR,zz1,zz2,zz4,zz5,zz6]
        ·linarith only[bi,iv,pee,so,lo,g0,jR,zz1,zz2,zz5,zz6]
      ·obtain zz5|zz5:=y0 v (1:ℤ)
       ·linarith only[ii,bi,so,lo,g0,jR,zz1,zz2,zz4,zz5]
       ·obtain zz6|zz6|zz6:=z6
        ·linarith only[zz5,zz6]
        ·linarith only[bi,iv,so,lo,g0,jR,zz1,zz2,zz5,zz6]
        ·obtain zz7|zz7:=y0 k (2:ℤ)
         ·linarith only[iv,so,lo,g0,jR,zz1,zz2,zz5,zz6,zz7]
         ·linarith only[ii,bi,iv,lo,g0,jR,zz1,zz2,zz6,zz7]
     ·linarith only[ii,bi,iv,rn,lo,g0,jR,zz1,zz2,zz3]
 have gp:0<g:=by clear*-ge;omega
 have upp:8*4<=g:=Int.le_of_dvd gp gg
 rcases ht with ⟨gr,HZ,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have w3:v<=e:=by clear*-ii iv vn en ve;by_cases hv:v=1;{rw[hv,ve hv]};{omega}
  suffices answer:0<=11*k+11*r-5*e-2*w-11*g+52*i-35*v+11*(4*D)-38*b by
   simpa only[y8] using answer
  by_contra! hn
  have jR:0<=-1-(11*k+11*r-5*e-2*w-11*g+52*i-35*v+11*(4*D)-38*b):=by clear*-hn;omega
  obtain zz0|zz0:=HZ
  ·linarith only[ii,bi,eu,so,lo,w3,upp,gr,jR,zz0]
  ·linarith only[bi,iv,eu,ki,so,lo,w3,upp,jR,zz0]
 ·have w9:v<=0\/2<=r:=by clear*-ii iv vn vr;by_cases hv:v=1;{exact Or.inr (vr hv)};{exact Or.inl (by omega)}
  have w3:v<=e:=by clear*-ii iv vn en ve;by_cases hv:v=1;{rw[hv,ve hv]};{omega}
  obtain⟨gd,gde⟩:=(show (4:ℤ)∣g-(4:ℤ)*D from dvd_sub (dvd_trans (dvd_mul_left _ _) gg) dd)
  have D8:g<=(4:ℤ)*D\/(4:ℤ)<=g-(4:ℤ)*D:=by
   have hp2:0<(4:ℤ):=by positivity
   by_cases hgd:gd<=0
   ·left;nlinarith only [gde,hp2,hgd]
   ·right;have h1:1<=gd:=(by omega);nlinarith only [gde,hp2,h1]
  suffices answer:0<=11*k+11*r-5*e-2*w-11*g+52*i-35*v+11*(4*D)-38*b by
   simpa only[y8] using answer
  by_contra! hn
  have jR:0<=-1-(11*k+11*r-5*e-2*w-11*g+52*i-35*v+11*(4*D)-38*b):=by clear*-hn;omega
  obtain zz0|zz0:=y0 pe (0:ℤ)
  ·linarith only[eu,pee,rn,zz0]
  ·obtain zz1|zz1:=y0 e (1:ℤ)
   ·obtain zz2|zz2:=D8
    ·linarith only[bi,rn,so,w3,kn,lg,jR,zz1,zz2]
    ·linarith only[bi,iv,so,w3,kn,lg,jR,zz1,zz2]
   ·obtain zz2|zz2:=y0 (8*pg-pd) (2:ℤ)
    ·obtain zz3|zz3:=D8
     ·obtain zz4|zz4:=w9
      ·linarith only[ii,bi,pee,so,kn,jR,zz0,zz1,zz3,zz4]
      ·linarith only[ii,bi,iv,eu,so,kn,jR,zz3,zz4]
     ·obtain zz4|zz4:=y0 k (1:ℤ)
      ·linarith only[vn,iv,eu,so,kn,lg,jR,zz3,zz4]
      ·obtain zz5|zz5:=y0 pe (2:ℤ)
       ·linarith only[bi,iv,eu,pee,kn,lg,jR,zz3,zz4,zz5]
       ·linarith only[ii,bi,iv,pee,so,pge,pde,w3,kn,jR,zz2,zz5]
    ·obtain zz3|zz3:=y0 v (1:ℤ)
     ·linarith only[bi,iv,eu,so,pge,pde,kn,lg,jR,zz2,zz3]
     ·obtain zz4|zz4:=y0 k (5:ℤ)
      ·obtain zz5|zz5:=y0 pe (4:ℤ)
       ·linarith only[iv,eu,pee,pge,pde,lg,zz2,zz3,zz5]
       ·linarith only[iv,pee,so,kn,lg,jR,zz1,zz3,zz4,zz5]
      ·linarith only[ii,bi,iv,eu,so,lg,jR,zz4]
 ·have z8:v<=0\/a=1:=by clear*-ii iv vn va;by_cases hv:v=1;{exact Or.inr (va hv)};{exact Or.inl (by omega)}
  have w3:v<=e:=by clear*-ii iv vn en ve;by_cases hv:v=1;{rw[hv,ve hv]};{omega}
  have y7:g=8*(4:ℤ)\/16*(4:ℤ)<=g:=by
   obtain⟨u9,h9⟩:=gg;have z9:0<8*(4:ℤ):=by positivity
   have z10:1<=u9:=(le_of_mul_le_mul_left (by rw[mul_one,<-h9];exact upp) z9)
   by_cases one:u9=1; ·left;rw[h9,one,mul_one]
   right;have mx:=mul_le_mul_of_nonneg_left (show 2<=u9 by omega) z9.le;linarith only[h9,mx]
  have y6:0<=(4:ℤ)*D\/k-r+w<=9*(4:ℤ)\/11*(4:ℤ)<=k-r+w:=by
   by_cases hd:0<=(4:ℤ)*D; ·exact Or.inl hd
   obtain⟨u9,h9⟩:=(ng (lt_of_not_ge hd)).2;right;have pp:0<=2*(4:ℤ):=by positivity
   rcases(show u9<=4\/5<=u9 by omega) with rR|rR
   ·left;linarith only[h9,mul_le_mul_of_nonneg_left rR pp]
   right;linarith only[h9,mul_le_mul_of_nonneg_left rR pp]
  suffices answer:0<=11*k+11*r-5*e-2*w-11*g+52*i-35*v+11*(4*D)-38*b by
   simpa only[y8] using answer
  by_contra! hn
  have jR:0<=-1-(11*k+11*r-5*e-2*w-11*g+52*i-35*v+11*(4*D)-38*b):=by clear*-hn;omega
  obtain zz0|zz0:=y7
  ·obtain zz1|zz1|zz1:=y6
   ·linarith only[ii,bi,eu,so,an,w3,wm,wv,jR,zz0,zz1]
   ·obtain zz2|zz2:=z8
    ·linarith only[bi,eu,so,an,lo,wm,jR,zz0,zz1,zz2]
    ·linarith only[ii,bi,iv,eu,so,lo,wm,jR,zz0,zz1,zz2]
   ·obtain zz2|zz2:=y0 pe (11:ℤ)
    ·linarith only[bi,vn,eu,pee,an,lo,wm,wv,jR,zz0,zz1,zz2]
    ·linarith only[ii,bi,eu,pee,so,lo,wv,jR,zz0,zz1,zz2]
  ·linarith only[ii,bi,iv,eu,so,an,lo,wm,wv,jR,zz0]
theorem rate81x90 {j l:ℕ} {i b v k r e w g a z u n D:ℤ}
  (ft:Frame j l i b v k r e w g a z u n D) (lj:l+3<=j) (hl:l=2)
  (node:g=0->(i=1\/v=1)->e=0) (sharp:g=0->r=1->w=1->k<=1) :
  0<=5*k+5*r-4*e-1*w-5*g+34*i-14*v+5*((2:ℤ)^l*D)-21*b:=by
 have y8:(2:ℤ)^l=4:=by rw[hl];decide
 obtain⟨hp0,lo,gg,dd,tt,stp,ng⟩:=Q8 ft lj
 have cs:=ft.cases
 have an:=ft.an
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so₀⟩:=ft.st
 have so:=so₀
 simp only[y8,cond_true] at lo gg dd tt stp ng cs
 have mov:0<=D\/k-r+w<=-3*4\/3*4<=k-r+w\/k-r+w=4\/k-r+w= -4:=by
  by_cases hd:0<=D
  ·exact Or.inl hd
  exact Or.inr (ng (by omega)).1
 have⟨pg,pge⟩:=gg
 obtain⟨pt,VP⟩:=tt
 have⟨pd,pde⟩:=dd
 obtain⟨pe,pee⟩:=Int.dvd_of_emod_eq_zero er
 have hi9:k-r+w=0\/k-r+w<=-4\/4<=k-r+w:=by clear*-stp;omega
 let w2:=pe+2*pt
 have w7:2*w2=k+w-e:=by unfold w2;clear*-pee VP;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have y2:0<=w \/ -w<=k:=by clear*-zero;omega
  have y4:v<=0\/2<=r/\w<=0:=by clear*-z3 ii iv;omega
  have z6:v<=0\/0<=w\/1-w<=k:=by clear*-z3 ii iv;omega
  have nd:=node g0
  have y1:i+v<=0\/e=0:=by clear*-nd ii vn iv;omega
  have sh:=sharp g0
  have y5:r<=0\/2<=r\/w<=0\/2<=w\/k<=1:=by clear*-sh;omega
  have gp:¬0<g:=by clear*-g0;omega
  suffices answer:0<=5*k+5*r-4*e-1*w-5*g+34*i-14*v+5*(4*D)-21*b by
   simpa only[y8] using answer
  by_contra! hn
  have jR:0<=-1-(5*k+5*r-4*e-1*w-5*g+34*i-14*v+5*(4*D)-21*b):=by clear*-hn;omega
  obtain zz0|zz0:=y0 pe (0:ℤ)
  ·linarith only[eu,pee,rn,zz0]
  ·obtain zz1|zz1|zz1|zz1|zz1:=mov
   ·obtain zz2|zz2:=y1
    ·linarith only[ii,bi,pee,rn,ki,so,g0,jR,zz0,zz1,zz2]
    ·obtain zz3|zz3:=y4
     ·linarith only[ii,bi,rn,ki,so,g0,jR,zz1,zz2,zz3]
     ·linarith only[ii,bi,iv,ki,so,g0,jR,zz1,zz2,zz3.1]
   ·obtain zz2|zz2:=y2
    ·linarith only[ii,bi,eu,ki,so,lo,g0,jR,zz1,zz2]
    ·linarith only[ii,bi,iv,eu,so,lo,g0,jR,zz1,zz2]
   ·linarith only[ii,bi,iv,pee,lo,g0,wi,jR,zz0,zz1]
   ·obtain zz2|zz2:=y4
    ·linarith only[ii,bi,pee,lo,g0,wi,jR,zz0,zz1,zz2]
    ·linarith only[ii,bi,iv,eu,lo,g0,jR,zz1,zz2.1,zz2.2]
   ·obtain zz2|zz2:=y1
    ·obtain zz3|zz3:=y0 k (3:ℤ)
     ·obtain zz4|zz4:=y2
      ·obtain zz5|zz5:=y0 pe (2:ℤ)
       ·linarith only[vn,eu,pee,ki,zz1,zz2,zz4,zz5]
       ·linarith only[ii,bi,pee,so,lo,g0,jR,zz1,zz2,zz4,zz5]
      ·obtain zz5|zz5:=y0 pe (2:ℤ)
       ·linarith only[eu,pee,zz1,zz4,zz5]
       ·linarith only[ii,bi,pee,so,lo,g0,jR,zz1,zz2,zz4,zz5]
     ·linarith only[ii,bi,pee,lo,g0,jR,zz0,zz1,zz2,zz3]
    ·obtain zz3|zz3|zz3:=z6
     ·obtain zz4|zz4:=y2
      ·linarith only[ii,bi,ki,so,lo,g0,jR,zz1,zz2,zz4]
      ·linarith only[ii,bi,so,lo,g0,jR,zz1,zz2,zz3,zz4]
     ·linarith only[ii,bi,ki,so,lo,g0,jR,zz1,zz2,zz3]
     ·linarith only[ii,bi,iv,so,lo,g0,jR,zz1,zz2,zz3]
 have gp:0<g:=by clear*-ge;omega
 have upp:8*4<=g:=Int.le_of_dvd gp gg
 rcases ht with ⟨gr,HZ,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have w3:v<=e:=by clear*-ii iv vn en ve;by_cases hv:v=1;{rw[hv,ve hv]};{omega}
  suffices answer:0<=5*k+5*r-4*e-1*w-5*g+34*i-14*v+5*(4*D)-21*b by
   simpa only[y8] using answer
  by_contra! hn
  have jR:0<=-1-(5*k+5*r-4*e-1*w-5*g+34*i-14*v+5*(4*D)-21*b):=by clear*-hn;omega
  obtain zz0|zz0:=HZ
  ·linarith only[ii,bi,iv,eu,so,lo,upp,gr,jR,zz0]
  ·linarith only[ii,bi,eu,ki,so,lo,w3,upp,jR,zz0]
 ·have w9:v<=0\/2<=r:=by clear*-ii iv vn vr;by_cases hv:v=1;{exact Or.inr (vr hv)};{exact Or.inl (by omega)}
  have w3:v<=e:=by clear*-ii iv vn en ve;by_cases hv:v=1;{rw[hv,ve hv]};{omega}
  obtain⟨gd,gde⟩:=(show (4:ℤ)∣g-(4:ℤ)*D from dvd_sub (dvd_trans (dvd_mul_left _ _) gg) dd)
  have D8:g<=(4:ℤ)*D\/(4:ℤ)<=g-(4:ℤ)*D:=by
   have hp2:0<(4:ℤ):=by positivity
   by_cases hgd:gd<=0
   ·left;nlinarith only [gde,hp2,hgd]
   ·right;have h1:1<=gd:=(by omega);nlinarith only [gde,hp2,h1]
  suffices answer:0<=5*k+5*r-4*e-1*w-5*g+34*i-14*v+5*(4*D)-21*b by
   simpa only[y8] using answer
  by_contra! hn
  have jR:0<=-1-(5*k+5*r-4*e-1*w-5*g+34*i-14*v+5*(4*D)-21*b):=by clear*-hn;omega
  obtain zz0|zz0:=y0 i (1:ℤ)
  ·obtain zz1|zz1:=D8
   ·obtain zz2|zz2:=y0 pe (0:ℤ)
    ·linarith only[eu,pee,rn,zz2]
    ·obtain zz3|zz3:=w9
     ·linarith only[ii,bi,pee,so,kn,lg,jR,zz1,zz2,zz3]
     ·linarith only[ii,bi,iv,eu,so,kn,jR,zz1,zz3]
   ·obtain zz2|zz2:=y0 pe (2:ℤ)
    ·linarith only[eu,pee,lg,zz0,zz1,zz2]
    ·obtain zz3|zz3:=y0 v (1:ℤ)
     ·linarith only[ii,bi,eu,pee,so,kn,lg,jR,zz2,zz3]
     ·obtain zz4|zz4:=y0 (8*pg-pd) (3:ℤ)
      ·obtain zz5|zz5:=y0 k (5:ℤ)
       ·obtain zz6|zz6:=y0 (8*pg-pd) (2:ℤ)
        ·linarith only[ii,bi,iv,pee,so,pge,pde,w3,kn,jR,zz2,zz6]
        ·obtain zz7|zz7:=y0 pe (4:ℤ)
         ·linarith only[eu,pee,pge,pde,lg,zz0,zz6,zz7]
         ·linarith only[pee,so,w3,kn,lg,jR,zz0,zz3,zz5,zz7]
       ·linarith only[ii,bi,iv,eu,pge,pde,kn,lg,jR,zz4,zz5]
      ·linarith only[ii,bi,iv,eu,so,pge,pde,kn,lg,jR,zz4]
  ·linarith only[bi,iv,eu,rn,so,kn,lg,jR,zz0]
 ·have z8:v<=0\/a=1:=by clear*-ii iv vn va;by_cases hv:v=1;{exact Or.inr (va hv)};{exact Or.inl (by omega)}
  have w3:v<=e:=by clear*-ii iv vn en ve;by_cases hv:v=1;{rw[hv,ve hv]};{omega}
  have y7:g=8*(4:ℤ)\/16*(4:ℤ)<=g:=by
   obtain⟨u9,h9⟩:=gg;have z9:0<8*(4:ℤ):=by positivity
   have z10:1<=u9:=(le_of_mul_le_mul_left (by rw[mul_one,<-h9];exact upp) z9)
   by_cases one:u9=1; ·left;rw[h9,one,mul_one]
   right;have mx:=mul_le_mul_of_nonneg_left (show 2<=u9 by omega) z9.le;linarith only[h9,mx]
  have y6:0<=(4:ℤ)*D\/k-r+w<=9*(4:ℤ)\/11*(4:ℤ)<=k-r+w:=by
   by_cases hd:0<=(4:ℤ)*D; ·exact Or.inl hd
   obtain⟨u9,h9⟩:=(ng (lt_of_not_ge hd)).2;right;have pp:0<=2*(4:ℤ):=by positivity
   rcases(show u9<=4\/5<=u9 by omega) with rR|rR
   ·left;linarith only[h9,mul_le_mul_of_nonneg_left rR pp]
   right;linarith only[h9,mul_le_mul_of_nonneg_left rR pp]
  suffices answer:0<=5*k+5*r-4*e-1*w-5*g+34*i-14*v+5*(4*D)-21*b by
   simpa only[y8] using answer
  by_contra! hn
  have jR:0<=-1-(5*k+5*r-4*e-1*w-5*g+34*i-14*v+5*(4*D)-21*b):=by clear*-hn;omega
  obtain zz0|zz0:=y0 pd (0:ℤ)
  ·obtain zz1|zz1:=y0 r (22:ℤ)
   ·obtain zz2|zz2|zz2:=y6
    ·linarith only[pde,zz0,zz2]
    ·linarith only[vn,iv,eu,so,an,lo,upp,wm,jR,zz1,zz2]
    ·linarith only[bi,vn,eu,an,lo,upp,wm,wv,jR,zz1,zz2]
   ·obtain zz2|zz2|zz2:=y6
    ·linarith only[pde,zz0,zz2]
    ·obtain zz3|zz3:=y0 pe (12:ℤ)
     ·linarith only[vn,iv,eu,pee,so,an,lo,upp,wm,jR,zz2,zz3]
     ·obtain zz4|zz4:=y7
      ·obtain zz5|zz5:=z8
       ·linarith only[ii,bi,eu,pee,so,an,lo,wm,jR,zz3,zz4,zz5]
       ·obtain zz6|zz6:=y0 v (1:ℤ)
        ·linarith only[ii,bi,eu,pee,so,lo,wm,jR,zz3,zz4,zz5,zz6]
        ·obtain zz7|zz7:=y0 k (22:ℤ)
         ·linarith only[ii,bi,eu,so,lo,wm,jR,zz4,zz5,zz6,zz7]
         ·linarith only[ii,bi,eu,lo,w3,wm,jR,zz2,zz4,zz5,zz7]
      ·linarith only[ii,bi,iv,eu,so,an,lo,wm,jR,zz2,zz4]
    ·obtain zz3|zz3:=y7
     ·obtain zz4|zz4:=y0 pt (12:ℤ)
      ·obtain zz5|zz5:=y0 k (23:ℤ)
       ·linarith only[bi,eu,lo,wv,wp,jR,zz1,zz2,zz3,zz5]
       ·obtain zz6|zz6:=y0 pe (11:ℤ)
        ·linarith only[eu,pee,zz1,zz6]
        ·obtain zz7|zz7:=z8
         ·linarith only[ii,bi,pee,lo,VP,jR,zz3,zz4,zz5,zz6,zz7]
         ·linarith only[ii,bi,pee,lo,w3,wm,wv,jR,zz2,zz3,zz6,zz7]
      ·linarith only[ii,bi,eu,lo,VP,wv,wp,jR,zz1,zz3,zz4]
     ·obtain zz4|zz4:=y0 r (43:ℤ)
      ·linarith only[bi,vn,eu,so,an,lo,wm,wv,jR,zz3,zz4]
      ·obtain zz5|zz5:=y0 pg (3:ℤ)
       ·obtain zz6|zz6:=y0 w2 (64:ℤ)
        ·linarith only[ii,bi,vn,eu,so,an,lo,w7,wm,jR,zz3,zz6]
        ·linarith only[ii,bi,eu,so,lo,pge,w7,wv,wp,jR,zz5,zz6]
       ·linarith only[ii,bi,eu,so,an,lo,pge,wm,wv,wp,jR,zz5]
  ·linarith only[ii,bi,eu,so,an,pde,upp,wm,wv,wp,jR,zz0]
theorem rate81x128 {j l:ℕ} {i b v k r e w g a z u n D:ℤ}
  (ft:Frame j l i b v k r e w g a z u n D) (lj:l+3<=j) (hl:l=3)
  (node:g=0->(i=1\/v=1)->e=0) (sharp:g=0->r=1->w=1->k<=1) :
  0<=6*k+3*r-9*e-2*w-3*g+38*i-13*v+3*((2:ℤ)^l*D)+10*(if 0<g then e else 0)-38*b:=by
 have y8:(2:ℤ)^l=8:=by rw[hl];decide
 obtain⟨hp0,lo,gg,dd,tt,stp,ng⟩:=Q8 ft lj
 have cs:=ft.cases
 have an:=ft.an
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so₀⟩:=ft.st
 have so:=so₀
 simp only[y8,cond_true] at lo gg dd tt stp ng cs
 have mov:0<=D\/k-r+w<=-3*8\/3*8<=k-r+w\/k-r+w=8\/k-r+w= -8:=by
  by_cases hd:0<=D
  ·exact Or.inl hd
  exact Or.inr (ng (by omega)).1
 have⟨pg,pge⟩:=gg
 obtain⟨pt,VP⟩:=tt
 have⟨pd,pde⟩:=dd
 obtain⟨pe,pee⟩:=Int.dvd_of_emod_eq_zero er
 have hi9:k-r+w=0\/k-r+w<=-8\/8<=k-r+w:=by clear*-stp;omega
 let w2:=pe+4*pt
 have w7:2*w2=k+w-e:=by unfold w2;clear*-pee VP;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have y2:0<=w \/ -w<=k:=by clear*-zero;omega
  have y4:v<=0\/2<=r/\w<=0:=by clear*-z3 ii iv;omega
  have z6:v<=0\/0<=w\/1-w<=k:=by clear*-z3 ii iv;omega
  have nd:=node g0
  have y1:i+v<=0\/e=0:=by clear*-nd ii vn iv;omega
  have sh:=sharp g0
  have y5:r<=0\/2<=r\/w<=0\/2<=w\/k<=1:=by clear*-sh;omega
  have gp:¬0<g:=by clear*-g0;omega
  suffices answer:0<=6*k+3*r-9*e-2*w-3*g+38*i-13*v+3*(8*D)+10*0-38*b by
   simpa only[y8,if_neg gp] using answer
  by_contra! hn
  have jR:0<=-1-(6*k+3*r-9*e-2*w-3*g+38*i-13*v+3*(8*D)+10*0-38*b):=by clear*-hn;omega
  obtain zz0|zz0|zz0|zz0|zz0:=mov
  ·obtain zz1|zz1:=y0 pd (1:ℤ)
   ·obtain zz2|zz2:=y0 pe (0:ℤ)
    ·linarith only[eu,pee,rn,zz2]
    ·obtain zz3|zz3|zz3:=hi9
     ·obtain zz4|zz4:=y0 w (-1:ℤ)
      ·linarith only[ii,bi,iv,pee,g0,jR,zz0,zz2,zz3,zz4]
      ·obtain zz5|zz5:=y4
       ·obtain zz6|zz6:=y0 k (0:ℤ)
        ·linarith only[vn,iv,pee,rn,so,g0,jR,zz0,zz2,zz3,zz6]
        ·obtain zz7|zz7:=y1
         ·obtain zz8|zz8:=y0 k (1:ℤ)
          ·linarith only[bi,vn,pee,so,g0,jR,zz0,zz2,zz3,zz7,zz8]
          ·linarith only[bi,eu,pee,g0,jR,zz0,zz2,zz3,zz5,zz8]
         ·linarith only[bi,rn,g0,jR,zz0,zz3,zz5,zz6,zz7]
       ·obtain zz6|zz6:=y1
        ·linarith only[ii,bi,eu,g0,jR,zz0,zz3,zz5.1,zz5.2,zz6]
        ·linarith only[bi,iv,so,g0,jR,zz0,zz3,zz5.1,zz5.2,zz6]
     ·obtain zz4|zz4:=y2
      ·linarith only[bi,iv,eu,ki,so,g0,jR,zz0,zz3,zz4]
      ·linarith only[bi,vn,iv,eu,so,g0,jR,zz0,zz3,zz4]
     ·linarith only[ii,bi,iv,eu,pee,g0,wi,jR,zz0,zz2,zz3]
   ·linarith only[bi,vn,iv,eu,rn,ki,so,pde,g0,jR,zz1]
  ·linarith only[ii,bi,iv,eu,rn,ki,lo,g0,jR,zz0]
  ·linarith only[ii,bi,iv,eu,rn,lo,g0,wi,jR,zz0]
  ·linarith only[ii,bi,iv,eu,rn,lo,g0,wi,jR,zz0]
  ·obtain zz1|zz1:=y0 w2 (-4:ℤ)
   ·linarith only[eu,rn,w7,zz0,zz1]
   ·obtain zz2|zz2:=y1
    ·obtain zz3|zz3:=y2
     ·obtain zz4|zz4:=y0 pe (4:ℤ)
      ·linarith only[vn,eu,pee,ki,zz0,zz2,zz3,zz4]
      ·obtain zz5|zz5:=y0 k (1:ℤ)
       ·linarith only[bi,vn,pee,so,lo,g0,jR,zz0,zz2,zz4,zz5]
       ·linarith only[ii,bi,eu,pee,lo,g0,jR,zz0,zz2,zz4,zz5]
     ·obtain zz4|zz4:=y0 r (11:ℤ)
      ·obtain zz5|zz5:=y0 w2 (0:ℤ)
       ·linarith only[eu,w7,zz3,zz5]
       ·obtain zz6|zz6:=y0 k (1:ℤ)
        ·linarith only[bi,vn,so,lo,w7,g0,jR,zz0,zz2,zz5,zz6]
        ·linarith only[ii,bi,eu,lo,w7,g0,jR,zz0,zz2,zz5,zz6]
      ·linarith only[bi,vn,eu,so,lo,g0,jR,zz0,zz2,zz4]
    ·obtain zz3|zz3:=y2
     ·obtain zz4|zz4:=y0 w2 (0:ℤ)
      ·linarith only[vn,iv,ki,w7,zz2,zz3,zz4]
      ·obtain zz5|zz5:=y0 v (1:ℤ)
       ·obtain zz6|zz6:=y0 k (0:ℤ)
        ·linarith only[vn,iv,so,lo,w7,g0,jR,zz0,zz2,zz4,zz6]
        ·linarith only[bi,lo,g0,jR,zz0,zz2,zz3,zz5,zz6]
       ·linarith only[bi,iv,so,lo,g0,jR,zz0,zz2,zz3,zz5]
     ·obtain zz4|zz4|zz4:=z6
      ·obtain zz5|zz5:=y0 k (0:ℤ)
       ·linarith only[vn,iv,so,lo,g0,jR,zz0,zz2,zz3,zz5]
       ·linarith only[bi,lo,g0,jR,zz0,zz2,zz3,zz4,zz5]
      ·obtain zz5|zz5:=y0 v (1:ℤ)
       ·obtain zz6|zz6:=y0 k (0:ℤ)
        ·linarith only[vn,iv,so,lo,g0,jR,zz0,zz2,zz3,zz6]
        ·linarith only[bi,lo,g0,jR,zz0,zz2,zz3,zz5,zz6]
       ·linarith only[bi,iv,so,lo,g0,jR,zz0,zz2,zz4,zz5]
      ·obtain zz5|zz5:=y0 pe (5:ℤ)
       ·linarith only[pee,zz0,zz2,zz4,zz5]
       ·linarith only[bi,vn,iv,pee,so,lo,g0,jR,zz0,zz2,zz5]
 have gp:0<g:=by clear*-ge;omega
 have upp:8*8<=g:=Int.le_of_dvd gp gg
 rcases ht with ⟨gr,HZ,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have w3:v<=e:=by clear*-ii iv vn en ve;by_cases hv:v=1;{rw[hv,ve hv]};{omega}
  suffices answer:0<=6*k+3*r-9*e-2*w-3*g+38*i-13*v+3*(8*D)+10*e-38*b by
   simpa only[y8,if_pos gp] using answer
  by_contra! hn
  have jR:0<=-1-(6*k+3*r-9*e-2*w-3*g+38*i-13*v+3*(8*D)+10*e-38*b):=by clear*-hn;omega
  obtain zz0|zz0:=HZ
  ·linarith only[bi,vn,iv,en,so,lo,upp,gr,jR,zz0]
  ·linarith only[bi,vn,iv,en,ki,so,lo,upp,jR,zz0]
 ·have w9:v<=0\/2<=r:=by clear*-ii iv vn vr;by_cases hv:v=1;{exact Or.inr (vr hv)};{exact Or.inl (by omega)}
  have w3:v<=e:=by clear*-ii iv vn en ve;by_cases hv:v=1;{rw[hv,ve hv]};{omega}
  obtain⟨gd,gde⟩:=(show (8:ℤ)∣g-(8:ℤ)*D from dvd_sub (dvd_trans (dvd_mul_left _ _) gg) dd)
  have D8:g<=(8:ℤ)*D\/(8:ℤ)<=g-(8:ℤ)*D:=by
   have hp2:0<(8:ℤ):=by positivity
   by_cases hgd:gd<=0
   ·left;nlinarith only [gde,hp2,hgd]
   ·right;have h1:1<=gd:=(by omega);nlinarith only [gde,hp2,h1]
  suffices answer:0<=6*k+3*r-9*e-2*w-3*g+38*i-13*v+3*(8*D)+10*e-38*b by
   simpa only[y8,if_pos gp] using answer
  by_contra! hn
  have jR:0<=-1-(6*k+3*r-9*e-2*w-3*g+38*i-13*v+3*(8*D)+10*e-38*b):=by clear*-hn;omega
  obtain zz0|zz0:=y0 k (0:ℤ)
  ·linarith only[vn,iv,en,rn,so,kn,lg,jR,zz0]
  ·obtain zz1|zz1:=y0 e (1:ℤ)
   ·obtain zz2|zz2:=y0 (8*pg-pd) (2:ℤ)
    ·obtain zz3|zz3:=D8
     ·linarith only[bi,rn,w3,kn,jR,zz0,zz1,zz3]
     ·obtain zz4|zz4:=y0 pe (4:ℤ)
      ·linarith only[vn,iv,pee,lg,zz1,zz3,zz4]
      ·linarith only[bi,vn,iv,en,pee,so,pge,pde,kn,jR,zz2,zz4]
    ·linarith only[bi,vn,iv,en,so,pge,pde,kn,lg,jR,zz2]
   ·obtain zz2|zz2:=y0 (8*pg-pd) (2:ℤ)
    ·obtain zz3|zz3:=y0 pe (0:ℤ)
     ·linarith only[eu,pee,rn,zz3]
     ·obtain zz4|zz4:=D8
      ·linarith only[bi,iv,pee,so,kn,jR,zz0,zz1,zz3,zz4]
      ·obtain zz5|zz5:=y0 b (1:ℤ)
       ·linarith only[bi,iv,so,w3,kn,lg,jR,zz4,zz5]
       ·obtain zz6|zz6:=y0 k (2:ℤ)
        ·linarith only[vn,iv,so,kn,lg,jR,zz1,zz4,zz6]
        ·linarith only[bi,iv,pge,pde,kn,lg,jR,zz1,zz2,zz5,zz6]
    ·linarith only[bi,vn,iv,so,pge,pde,kn,lg,jR,zz1,zz2]
 ·have z8:v<=0\/a=1:=by clear*-ii iv vn va;by_cases hv:v=1;{exact Or.inr (va hv)};{exact Or.inl (by omega)}
  have w3:v<=e:=by clear*-ii iv vn en ve;by_cases hv:v=1;{rw[hv,ve hv]};{omega}
  have y7:g=8*(8:ℤ)\/16*(8:ℤ)<=g:=by
   obtain⟨u9,h9⟩:=gg;have z9:0<8*(8:ℤ):=by positivity
   have z10:1<=u9:=(le_of_mul_le_mul_left (by rw[mul_one,<-h9];exact upp) z9)
   by_cases one:u9=1; ·left;rw[h9,one,mul_one]
   right;have mx:=mul_le_mul_of_nonneg_left (show 2<=u9 by omega) z9.le;linarith only[h9,mx]
  have y6:0<=(8:ℤ)*D\/k-r+w<=9*(8:ℤ)\/11*(8:ℤ)<=k-r+w:=by
   by_cases hd:0<=(8:ℤ)*D; ·exact Or.inl hd
   obtain⟨u9,h9⟩:=(ng (lt_of_not_ge hd)).2;right;have pp:0<=2*(8:ℤ):=by positivity
   rcases(show u9<=4\/5<=u9 by omega) with rR|rR
   ·left;linarith only[h9,mul_le_mul_of_nonneg_left rR pp]
   right;linarith only[h9,mul_le_mul_of_nonneg_left rR pp]
  suffices answer:0<=6*k+3*r-9*e-2*w-3*g+38*i-13*v+3*(8*D)+10*e-38*b by
   simpa only[y8,if_pos gp] using answer
  by_contra! hn
  have jR:0<=-1-(6*k+3*r-9*e-2*w-3*g+38*i-13*v+3*(8*D)+10*e-38*b):=by clear*-hn;omega
  obtain zz0|zz0|zz0:=y6
  ·linarith only[bi,vn,iv,en,so,an,upp,wm,wv,jR,zz0]
  ·linarith only[bi,vn,iv,en,so,an,lo,upp,wm,jR,zz0]
  ·obtain zz1|zz1:=y7
   ·linarith only[bi,vn,iv,en,lo,wv,wp,jR,zz0,zz1]
   ·linarith only[bi,vn,iv,en,so,an,lo,wm,wv,jR,zz1]
theorem rate81x166 {j l:ℕ} {i b v k r e w g a z u n D:ℤ}
  (ft:Frame j l i b v k r e w g a z u n D) (lj:l+3<=j) (hl:l=4)
  (node:g=0->(i=1\/v=1)->e=0) (sharp:g=0->r=1->w=1->k<=1) :
  0<=7*k+5*r-12*e-2*w-5*g+29*i-22*v+5*((2:ℤ)^l*D)+15*(if 0<g then e else 0)-24*b:=by
 have y8:(2:ℤ)^l=16:=by rw[hl];decide
 obtain⟨hp0,lo,gg,dd,tt,stp,ng⟩:=Q8 ft lj
 have cs:=ft.cases
 have an:=ft.an
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so₀⟩:=ft.st
 have so:=so₀
 simp only[y8,cond_true] at lo gg dd tt stp ng cs
 have mov:0<=D\/k-r+w<=-3*16\/3*16<=k-r+w\/k-r+w=16\/k-r+w= -16:=by
  by_cases hd:0<=D
  ·exact Or.inl hd
  exact Or.inr (ng (by omega)).1
 have⟨pg,pge⟩:=gg
 obtain⟨pt,VP⟩:=tt
 have⟨pd,pde⟩:=dd
 obtain⟨pe,pee⟩:=Int.dvd_of_emod_eq_zero er
 have hi9:k-r+w=0\/k-r+w<=-16\/16<=k-r+w:=by clear*-stp;omega
 let w2:=pe+8*pt
 have w7:2*w2=k+w-e:=by unfold w2;clear*-pee VP;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have y2:0<=w \/ -w<=k:=by clear*-zero;omega
  have y4:v<=0\/2<=r/\w<=0:=by clear*-z3 ii iv;omega
  have z6:v<=0\/0<=w\/1-w<=k:=by clear*-z3 ii iv;omega
  have nd:=node g0
  have y1:i+v<=0\/e=0:=by clear*-nd ii vn iv;omega
  have sh:=sharp g0
  have y5:r<=0\/2<=r\/w<=0\/2<=w\/k<=1:=by clear*-sh;omega
  have gp:¬0<g:=by clear*-g0;omega
  suffices answer:0<=7*k+5*r-12*e-2*w-5*g+29*i-22*v+5*(16*D)+15*0-24*b by
   simpa only[y8,if_neg gp] using answer
  by_contra! hn
  have jR:0<=-1-(7*k+5*r-12*e-2*w-5*g+29*i-22*v+5*(16*D)+15*0-24*b):=by clear*-hn;omega
  obtain zz0|zz0:=y0 pe (0:ℤ)
  ·linarith only[eu,pee,rn,zz0]
  ·obtain zz1|zz1|zz1|zz1|zz1:=mov
   ·obtain zz2|zz2|zz2:=hi9
    ·obtain zz3|zz3:=y0 pd (1:ℤ)
     ·obtain zz4|zz4:=y0 w (-2:ℤ)
      ·linarith only[ii,bi,iv,pee,g0,jR,zz0,zz1,zz2,zz4]
      ·obtain zz5|zz5:=y4
       ·obtain zz6|zz6:=y0 k (0:ℤ)
        ·linarith only[vn,iv,pee,rn,so,g0,jR,zz0,zz1,zz2,zz6]
        ·obtain zz7|zz7:=y1
         ·obtain zz8|zz8:=y0 k (1:ℤ)
          ·linarith only[bi,vn,pee,so,g0,jR,zz0,zz1,zz2,zz7,zz8]
          ·linarith only[ii,bi,eu,pee,g0,jR,zz0,zz1,zz2,zz5,zz8]
         ·linarith only[bi,rn,so,g0,jR,zz1,zz2,zz5,zz6,zz7]
       ·obtain zz6|zz6:=y1
        ·linarith only[ii,bi,eu,g0,jR,zz1,zz2,zz5.1,zz5.2,zz6]
        ·linarith only[ii,bi,iv,so,g0,jR,zz1,zz2,zz5.1,zz6]
     ·linarith only[ii,bi,iv,eu,pee,so,pde,g0,jR,zz0,zz2,zz3]
    ·linarith only[ii,bi,iv,eu,pee,ki,g0,jR,zz0,zz1,zz2]
    ·linarith only[ii,bi,iv,eu,pee,g0,wi,jR,zz0,zz1,zz2]
   ·obtain zz2|zz2:=y2
    ·linarith only[bi,iv,eu,ki,so,lo,g0,jR,zz1,zz2]
    ·linarith only[ii,bi,iv,eu,so,lo,g0,jR,zz1,zz2]
   ·linarith only[ii,bi,iv,eu,pee,lo,g0,wi,jR,zz0,zz1]
   ·linarith only[ii,bi,iv,eu,pee,lo,g0,wi,jR,zz0,zz1]
   ·obtain zz2|zz2:=y0 pd (0:ℤ)
    ·obtain zz3|zz3:=y0 w (-23:ℤ)
     ·linarith only[ii,bi,iv,pee,lo,g0,jR,zz0,zz1,zz3]
     ·obtain zz4|zz4:=y0 k (1:ℤ)
      ·obtain zz5|zz5:=y2
       ·obtain zz6|zz6:=y0 e (1:ℤ)
        ·obtain zz7|zz7:=y0 w2 (0:ℤ)
         ·linarith only[vn,iv,ki,w7,zz5,zz6,zz7]
         ·obtain zz8|zz8:=y0 v (1:ℤ)
          ·obtain zz9|zz9:=y0 k (0:ℤ)
           ·linarith only[vn,iv,en,so,lo,w7,g0,jR,zz1,zz7,zz9]
           ·linarith only[bi,so,lo,w7,g0,jR,zz1,zz6,zz7,zz8,zz9]
          ·linarith only[bn,iv,so,zz4,zz5,zz8]
        ·obtain zz7|zz7:=y0 pe (8:ℤ)
         ·obtain zz8|zz8:=y1
          ·linarith only[vn,eu,pee,ki,zz1,zz5,zz7,zz8]
          ·linarith only[zz6,zz8]
         ·obtain zz8|zz8:=y1
          ·linarith only[bn,vn,pee,so,zz1,zz4,zz6,zz7,zz8]
          ·linarith only[zz6,zz8]
       ·obtain zz6|zz6:=y0 pe (8:ℤ)
        ·linarith only[eu,pee,zz1,zz5,zz6]
        ·obtain zz7|zz7:=y0 v (1:ℤ)
         ·obtain zz8|zz8:=y1
          ·linarith only[bi,vn,pee,so,lo,g0,jR,zz1,zz4,zz6,zz8]
          ·obtain zz9|zz9:=y0 k (0:ℤ)
           ·linarith only[vn,iv,so,lo,g0,jR,zz1,zz5,zz8,zz9]
           ·linarith only[bi,so,lo,g0,jR,zz1,zz5,zz7,zz8,zz9]
         ·linarith only[bn,iv,so,zz4,zz5,zz7]
      ·obtain zz5|zz5:=y2
       ·obtain zz6|zz6:=y1
        ·linarith only[ii,bi,eu,lo,g0,jR,zz1,zz4,zz5,zz6]
        ·obtain zz7|zz7:=y0 i (1:ℤ)
         ·linarith only[bi,so,lo,g0,jR,zz1,zz4,zz5,zz6,zz7]
         ·linarith only[bi,iv,lo,g0,jR,zz1,zz4,zz5,zz6,zz7]
       ·obtain zz6|zz6:=y1
        ·obtain zz7|zz7:=y0 pe (8:ℤ)
         ·linarith only[eu,pee,zz1,zz5,zz7]
         ·linarith only[ii,bi,eu,pee,lo,g0,jR,zz1,zz4,zz6,zz7]
        ·obtain zz7|zz7:=y0 v (1:ℤ)
         ·linarith only[ii,bi,lo,g0,jR,zz1,zz4,zz5,zz6,zz7]
         ·obtain zz8|zz8:=y0 k (2:ℤ)
          ·linarith only[bn,iv,so,zz5,zz7,zz8]
          ·obtain zz9|zz9:=y0 w2 (1:ℤ)
           ·obtain zz10|zz10|zz10:=z6
            ·linarith only[zz7,zz10]
            ·linarith only[w7,zz6,zz8,zz9,zz10]
            ·linarith only[w7,zz6,zz9,zz10]
           ·linarith only[ii,bi,iv,so,lo,w7,g0,jR,zz1,zz6,zz9]
    ·linarith only[ii,bi,iv,eu,pee,ki,pde,g0,jR,zz0,zz1,zz2]
 have gp:0<g:=by clear*-ge;omega
 have upp:8*16<=g:=Int.le_of_dvd gp gg
 rcases ht with ⟨gr,HZ,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have w3:v<=e:=by clear*-ii iv vn en ve;by_cases hv:v=1;{rw[hv,ve hv]};{omega}
  suffices answer:0<=7*k+5*r-12*e-2*w-5*g+29*i-22*v+5*(16*D)+15*e-24*b by
   simpa only[y8,if_pos gp] using answer
  by_contra! hn
  have jR:0<=-1-(7*k+5*r-12*e-2*w-5*g+29*i-22*v+5*(16*D)+15*e-24*b):=by clear*-hn;omega
  obtain zz0|zz0:=HZ
  ·linarith only[ii,bi,iv,so,lo,w3,upp,gr,jR,zz0]
  ·linarith only[ii,bi,iv,ki,so,lo,w3,upp,jR,zz0]
 ·have w9:v<=0\/2<=r:=by clear*-ii iv vn vr;by_cases hv:v=1;{exact Or.inr (vr hv)};{exact Or.inl (by omega)}
  have w3:v<=e:=by clear*-ii iv vn en ve;by_cases hv:v=1;{rw[hv,ve hv]};{omega}
  obtain⟨gd,gde⟩:=(show (16:ℤ)∣g-(16:ℤ)*D from dvd_sub (dvd_trans (dvd_mul_left _ _) gg) dd)
  have D8:g<=(16:ℤ)*D\/(16:ℤ)<=g-(16:ℤ)*D:=by
   have hp2:0<(16:ℤ):=by positivity
   by_cases hgd:gd<=0
   ·left;nlinarith only [gde,hp2,hgd]
   ·right;have h1:1<=gd:=(by omega);nlinarith only [gde,hp2,h1]
  suffices answer:0<=7*k+5*r-12*e-2*w-5*g+29*i-22*v+5*(16*D)+15*e-24*b by
   simpa only[y8,if_pos gp] using answer
  by_contra! hn
  have jR:0<=-1-(7*k+5*r-12*e-2*w-5*g+29*i-22*v+5*(16*D)+15*e-24*b):=by clear*-hn;omega
  obtain zz0|zz0:=y0 (8*pg-pd) (1:ℤ)
  ·obtain zz1|zz1:=w9
   ·obtain zz2|zz2:=y0 k (0:ℤ)
    ·linarith only[vn,iv,en,rn,so,kn,lg,jR,zz2]
    ·linarith only[bi,so,pge,pde,w3,kn,lg,jR,zz0,zz1,zz2]
   ·linarith only[bi,iv,eu,so,pge,pde,w3,kn,jR,zz0,zz1]
  ·linarith only[bi,iv,so,pge,pde,w3,kn,lg,jR,zz0]
 ·have z8:v<=0\/a=1:=by clear*-ii iv vn va;by_cases hv:v=1;{exact Or.inr (va hv)};{exact Or.inl (by omega)}
  have w3:v<=e:=by clear*-ii iv vn en ve;by_cases hv:v=1;{rw[hv,ve hv]};{omega}
  have y7:g=8*(16:ℤ)\/16*(16:ℤ)<=g:=by
   obtain⟨u9,h9⟩:=gg;have z9:0<8*(16:ℤ):=by positivity
   have z10:1<=u9:=(le_of_mul_le_mul_left (by rw[mul_one,<-h9];exact upp) z9)
   by_cases one:u9=1; ·left;rw[h9,one,mul_one]
   right;have mx:=mul_le_mul_of_nonneg_left (show 2<=u9 by omega) z9.le;linarith only[h9,mx]
  have y6:0<=(16:ℤ)*D\/k-r+w<=9*(16:ℤ)\/11*(16:ℤ)<=k-r+w:=by
   by_cases hd:0<=(16:ℤ)*D; ·exact Or.inl hd
   obtain⟨u9,h9⟩:=(ng (lt_of_not_ge hd)).2;right;have pp:0<=2*(16:ℤ):=by positivity
   rcases(show u9<=4\/5<=u9 by omega) with rR|rR
   ·left;linarith only[h9,mul_le_mul_of_nonneg_left rR pp]
   right;linarith only[h9,mul_le_mul_of_nonneg_left rR pp]
  suffices answer:0<=7*k+5*r-12*e-2*w-5*g+29*i-22*v+5*(16*D)+15*e-24*b by
   simpa only[y8,if_pos gp] using answer
  by_contra! hn
  have jR:0<=-1-(7*k+5*r-12*e-2*w-5*g+29*i-22*v+5*(16*D)+15*e-24*b):=by clear*-hn;omega
  obtain zz0|zz0:=y7
  ·obtain zz1|zz1:=y0 pt (12:ℤ)
   ·obtain zz2|zz2|zz2:=y6
    ·linarith only[bi,iv,en,so,an,w3,wm,wv,jR,zz0,zz2]
    ·obtain zz3|zz3:=y0 pt (9:ℤ)
     ·linarith only[bi,iv,en,so,an,lo,VP,w3,wm,jR,zz0,zz3]
     ·obtain zz4|zz4:=y0 r (96:ℤ)
      ·linarith only[vn,iv,en,so,an,lo,wm,jR,zz0,zz2,zz4]
      ·obtain zz5|zz5:=z8
       ·obtain zz6|zz6:=y0 k (80:ℤ)
        ·linarith only[vn,iv,en,so,lo,VP,jR,zz0,zz3,zz4,zz6]
        ·linarith only[bi,so,an,lo,w3,wm,jR,zz0,zz4,zz5,zz6]
       ·linarith only[bi,iv,en,so,lo,w3,wm,jR,zz0,zz2,zz5]
    ·obtain zz3|zz3:=y0 pe (43:ℤ)
     ·linarith only[bi,vn,iv,eu,pee,lo,wv,jR,zz0,zz2,zz3]
     ·obtain zz4|zz4:=z8
      ·obtain zz5|zz5:=y0 k (91:ℤ)
       ·obtain zz6|zz6:=y0 i (1:ℤ)
        ·linarith only[en,pee,wp,zz0,zz2,zz3,zz5,zz6]
        ·obtain zz7|zz7:=y0 k (90:ℤ)
         ·linarith only[vn,iv,en,pee,wp,zz0,zz2,zz3,zz7]
         ·linarith only[bi,pee,lo,VP,w3,jR,zz0,zz1,zz3,zz4,zz6,zz7]
       ·linarith only[ii,bi,pee,lo,w3,wp,jR,zz0,zz3,zz4,zz5]
      ·linarith only[ii,bi,en,pee,lo,w3,wm,jR,zz0,zz2,zz3,zz4]
   ·linarith only[bi,iv,en,lo,VP,w3,wv,wp,jR,zz0,zz1]
  ·linarith only[bi,iv,en,so,an,lo,w3,wm,wv,jR,zz0]
theorem rate81x357 {j l:ℕ} {i b v k r e w g a z u n D:ℤ}
  (ft:Frame j l i b v k r e w g a z u n D) (lj:l+3<=j) (hl:l=1)
  (node:g=0->(i=1\/v=1)->e=0) (sharp:g=0->r=1->w=1->k<=1) :
  0<=2*k+3*r+2*e-1*w-2*g+151*i-7*v+2*((2:ℤ)^l*D)-148*b:=by
 have y8:(2:ℤ)^l=2:=by rw[hl];decide
 obtain⟨hp0,lo,gg,dd,tt,stp,ng⟩:=Q8 ft lj
 have cs:=ft.cases
 have an:=ft.an
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so₀⟩:=ft.st
 have so:=so₀
 simp only[y8,cond_true] at lo gg dd tt stp ng cs
 have mov:0<=D\/k-r+w<=-3*2\/3*2<=k-r+w\/k-r+w=2\/k-r+w= -2:=by
  by_cases hd:0<=D
  ·exact Or.inl hd
  exact Or.inr (ng (by omega)).1
 have⟨pg,pge⟩:=gg
 obtain⟨pt,VP⟩:=tt
 have⟨pd,pde⟩:=dd
 obtain⟨pe,pee⟩:=Int.dvd_of_emod_eq_zero er
 have hi9:k-r+w=0\/k-r+w<=-2\/2<=k-r+w:=by clear*-stp;omega
 let w2:=pe+1*pt
 have w7:2*w2=k+w-e:=by unfold w2;clear*-pee VP;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have y2:0<=w \/ -w<=k:=by clear*-zero;omega
  have y4:v<=0\/2<=r/\w<=0:=by clear*-z3 ii iv;omega
  have z6:v<=0\/0<=w\/1-w<=k:=by clear*-z3 ii iv;omega
  have nd:=node g0
  have y1:i+v<=0\/e=0:=by clear*-nd ii vn iv;omega
  have sh:=sharp g0
  have y5:r<=0\/2<=r\/w<=0\/2<=w\/k<=1:=by clear*-sh;omega
  have gp:¬0<g:=by clear*-g0;omega
  suffices answer:0<=2*k+3*r+2*e-1*w-2*g+151*i-7*v+2*(2*D)-148*b by
   simpa only[y8] using answer
  by_contra! hn
  have jR:0<=-1-(2*k+3*r+2*e-1*w-2*g+151*i-7*v+2*(2*D)-148*b):=by clear*-hn;omega
  obtain zz0|zz0|zz0|zz0|zz0:=mov
  ·obtain zz1|zz1:=y4
   ·linarith only[ii,bi,en,rn,so,g0,jR,zz0,zz1]
   ·linarith only[ii,bi,iv,en,so,g0,jR,zz0,zz1.1]
  ·obtain zz1|zz1:=y2
   ·linarith only[bi,iv,en,ki,so,lo,g0,jR,zz0,zz1]
   ·linarith only[ii,bi,iv,en,so,lo,g0,jR,zz0,zz1]
  ·linarith only[ii,bi,iv,en,rn,lo,g0,wi,jR,zz0]
  ·obtain zz1|zz1:=y4
   ·linarith only[bi,en,rn,lo,g0,wi,jR,zz0,zz1]
   ·linarith only[ii,bi,iv,en,lo,g0,jR,zz0,zz1.1,zz1.2]
  ·obtain zz1|zz1|zz1:=z6
   ·obtain zz2|zz2:=y2
    ·linarith only[bi,iv,en,ki,so,lo,g0,jR,zz0,zz2]
    ·linarith only[ii,bi,en,so,lo,g0,jR,zz0,zz1,zz2]
   ·linarith only[bi,iv,en,ki,so,lo,g0,jR,zz0,zz1]
   ·linarith only[ii,bi,iv,en,so,lo,g0,jR,zz0,zz1]
 have gp:0<g:=by clear*-ge;omega
 have upp:8*2<=g:=Int.le_of_dvd gp gg
 rcases ht with ⟨gr,HZ,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have w3:v<=e:=by clear*-ii iv vn en ve;by_cases hv:v=1;{rw[hv,ve hv]};{omega}
  suffices answer:0<=2*k+3*r+2*e-1*w-2*g+151*i-7*v+2*(2*D)-148*b by
   simpa only[y8] using answer
  by_contra! hn
  have jR:0<=-1-(2*k+3*r+2*e-1*w-2*g+151*i-7*v+2*(2*D)-148*b):=by clear*-hn;omega
  linarith only[ii,bi,eu,so,lo,w3,upp,gr,jR]
 ·have w9:v<=0\/2<=r:=by clear*-ii iv vn vr;by_cases hv:v=1;{exact Or.inr (vr hv)};{exact Or.inl (by omega)}
  have w3:v<=e:=by clear*-ii iv vn en ve;by_cases hv:v=1;{rw[hv,ve hv]};{omega}
  obtain⟨gd,gde⟩:=(show (2:ℤ)∣g-(2:ℤ)*D from dvd_sub (dvd_trans (dvd_mul_left _ _) gg) dd)
  have D8:g<=(2:ℤ)*D\/(2:ℤ)<=g-(2:ℤ)*D:=by
   have hp2:0<(2:ℤ):=by positivity
   by_cases hgd:gd<=0
   ·left;nlinarith only [gde,hp2,hgd]
   ·right;have h1:1<=gd:=(by omega);nlinarith only [gde,hp2,h1]
  suffices answer:0<=2*k+3*r+2*e-1*w-2*g+151*i-7*v+2*(2*D)-148*b by
   simpa only[y8] using answer
  by_contra! hn
  have jR:0<=-1-(2*k+3*r+2*e-1*w-2*g+151*i-7*v+2*(2*D)-148*b):=by clear*-hn;omega
  obtain zz0|zz0:=y0 w (-1:ℤ)
  ·linarith only[ii,bi,eu,rn,w3,kn,lg,jR,zz0]
  ·obtain zz1|zz1:=D8
   ·linarith only[bi,rn,so,w3,kn,lg,jR,zz0,zz1]
   ·linarith only[bi,iv,en,so,w3,lg,jR,zz1]
 ·have z8:v<=0\/a=1:=by clear*-ii iv vn va;by_cases hv:v=1;{exact Or.inr (va hv)};{exact Or.inl (by omega)}
  have w3:v<=e:=by clear*-ii iv vn en ve;by_cases hv:v=1;{rw[hv,ve hv]};{omega}
  have y7:g=8*(2:ℤ)\/16*(2:ℤ)<=g:=by
   obtain⟨u9,h9⟩:=gg;have z9:0<8*(2:ℤ):=by positivity
   have z10:1<=u9:=(le_of_mul_le_mul_left (by rw[mul_one,<-h9];exact upp) z9)
   by_cases one:u9=1; ·left;rw[h9,one,mul_one]
   right;have mx:=mul_le_mul_of_nonneg_left (show 2<=u9 by omega) z9.le;linarith only[h9,mx]
  have y6:0<=(2:ℤ)*D\/k-r+w<=9*(2:ℤ)\/11*(2:ℤ)<=k-r+w:=by
   by_cases hd:0<=(2:ℤ)*D; ·exact Or.inl hd
   obtain⟨u9,h9⟩:=(ng (lt_of_not_ge hd)).2;right;have pp:0<=2*(2:ℤ):=by positivity
   rcases(show u9<=4\/5<=u9 by omega) with rR|rR
   ·left;linarith only[h9,mul_le_mul_of_nonneg_left rR pp]
   right;linarith only[h9,mul_le_mul_of_nonneg_left rR pp]
  have od16:0<=D∨3*(k-r+w)-4*g<=(-10)∨(-6)<=3*(k-r+w)-4*g:=by
   by_cases hd:0<=D; ·exact Or.inl hd
   have od:=(ng (by clear*-hd;omega)).2
   clear*-od pge;omega
  have od18:0<=D∨3*(k-r+w)-4*g<=(-6)∨(-2)<=3*(k-r+w)-4*g:=by
   by_cases hd:0<=D; ·exact Or.inl hd
   have od:=(ng (by clear*-hd;omega)).2
   clear*-od pge;omega
  have od20:0<=D∨3*(k-r+w)-4*g<=(-2)∨(2)<=3*(k-r+w)-4*g:=by
   by_cases hd:0<=D; ·exact Or.inl hd
   have od:=(ng (by clear*-hd;omega)).2
   clear*-od pge;omega
  have od22:0<=D∨3*(k-r+w)-4*g<=(2)∨(6)<=3*(k-r+w)-4*g:=by
   by_cases hd:0<=D; ·exact Or.inl hd
   have od:=(ng (by clear*-hd;omega)).2
   clear*-od pge;omega
  suffices answer:0<=2*k+3*r+2*e-1*w-2*g+151*i-7*v+2*(2*D)-148*b by
   simpa only[y8] using answer
  by_contra! hn
  have jR:0<=-1-(2*k+3*r+2*e-1*w-2*g+151*i-7*v+2*(2*D)-148*b):=by clear*-hn;omega
  obtain zz0|zz0|zz0:=y6
  ·linarith only[bi,vn,en,so,an,wm,wv,jR,zz0]
  ·linarith only[bi,iv,en,so,an,lo,w3,upp,wm,jR,zz0]
  ·obtain zz1|zz1:=y0 pd (0:ℤ)
   ·obtain zz2|zz2|zz2:=od22
    ·linarith only[pde,zz1,zz2]
    ·obtain zz3|zz3|zz3:=od20
     ·linarith only[pde,zz1,zz3]
     ·obtain zz4|zz4:=y7
      ·linarith only[zz0,zz3,zz4]
      ·obtain zz5|zz5:=y0 (pt-r) (0:ℤ)
       ·obtain zz6|zz6|zz6:=od18
        ·linarith only[pde,zz1,zz6]
        ·obtain zz7|zz7:=y0 (pt-r) (-1:ℤ)
         ·obtain zz8|zz8|zz8:=od16
          ·linarith only[pde,zz1,zz8]
          ·linarith only[bi,iv,en,so,an,lo,w3,wm,jR,zz8]
          ·obtain zz9|zz9:=y0 a (1:ℤ)
           ·obtain zz10|zz10:=z8
            ·linarith only[ii,bi,lo,VP,w3,wm,jR,zz7,zz8,zz9,zz10]
            ·linarith only[zz9,zz10]
           ·linarith only[bi,en,so,lo,VP,w3,wm,jR,zz6,zz7,zz9]
         ·linarith only[vn,iv,en,so,an,lo,VP,wm,jR,zz6,zz7]
        ·obtain zz7|zz7:=y0 (k-r) (0:ℤ)
         ·obtain zz8|zz8:=y0 b (1:ℤ)
          ·linarith only[bi,vn,en,so,lo,jR,zz6,zz7,zz8]
          ·obtain zz9|zz9:=y0 (k-r) (-1:ℤ)
           ·linarith only[bi,vn,iv,en,so,lo,jR,zz6,zz9]
           ·linarith only[bi,iv,lo,VP,w3,jR,zz5,zz6,zz8,zz9]
         ·obtain zz8|zz8:=z8
          ·linarith only[ii,bi,an,lo,VP,w3,wm,jR,zz5,zz7,zz8]
          ·linarith only[ii,bi,so,lo,w3,wm,jR,zz3,zz7,zz8]
       ·linarith only[vn,iv,en,so,an,lo,VP,wm,jR,zz3,zz5]
     ·obtain zz4|zz4:=y0 (3*pe-g) (1:ℤ)
      ·obtain zz5|zz5:=y0 (pt-r) (1:ℤ)
       ·obtain zz6|zz6:=y0 e (1:ℤ)
        ·linarith only[pee,VP,zz3,zz4,zz5,zz6]
        ·linarith only[bi,lo,VP,wv,wp,jR,zz3,zz5,zz6]
       ·linarith only[vn,iv,an,VP,wm,wv,zz2,zz5]
      ·obtain zz5|zz5:=y0 (pt-r) (0:ℤ)
       ·linarith only[ii,bi,so,lo,VP,w3,wv,jR,zz3,zz5]
       ·linarith only[en,pee,VP,zz2,zz4,zz5]
    ·linarith only[bi,vn,en,lo,wv,wp,jR,zz2]
   ·linarith only[bi,vn,en,so,an,pde,wm,wv,jR,zz1]
end ProximityPrize.SubmissionBinaryLower.T60
