import ProximityPrize.SubmissionBinaryLower.TMoveShape69
import ProximityPrize.SubmissionBinaryLower.DropPrice720
import ProximityPrize.SubmissionBinaryLower.StationaryP128Bound64
import ProximityPrize.SubmissionBinaryLower.LongDueWide70
import ProximityPrize.SubmissionBinaryLower.StationaryE256Bound64
import ProximityPrize.SubmissionBinaryLower.BonusArithmeticI61
import ProximityPrize.SubmissionBinaryLower.CompanionHaX65
import ProximityPrize.SubmissionBinaryLower.PEMoveD48
import ProximityPrize.SubmissionBinaryLower.CompanionHb68
import ProximityPrize.SubmissionBinaryLower.Join70F32
import ProximityPrize.SubmissionBinaryLower.BranchA32Cert0x66
import ProximityPrize.SubmissionBinaryLower.PointP6463
import ProximityPrize.SubmissionBinaryLower.CompanionHaX64
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.ScoreGRange70
import ProximityPrize.SubmissionBinaryLower.JoinRow71x92h128
import ProximityPrize.SubmissionBinaryLower.JoinRow71x92h256
import ProximityPrize.SubmissionBinaryLower.JoinRow71x92h512
import ProximityPrize.SubmissionBinaryLower.JoinRow71x92h1024
import ProximityPrize.SubmissionBinaryLower.JoinRow71x887h128
import ProximityPrize.SubmissionBinaryLower.JoinRow71x896h128
import ProximityPrize.SubmissionBinaryLower.JoinRow71x898h128
import ProximityPrize.SubmissionBinaryLower.JoinRow71x887h512
import ProximityPrize.SubmissionBinaryLower.JoinRow71x887h256
import ProximityPrize.SubmissionBinaryLower.JoinRow71x898h256
import ProximityPrize.SubmissionBinaryLower.JoinRow71x935h512
import ProximityPrize.SubmissionBinaryLower.JoinRow71x941h512
import ProximityPrize.SubmissionBinaryLower.JoinRow71x757h32
import ProximityPrize.SubmissionBinaryLower.JoinRow71x781h32
import ProximityPrize.SubmissionBinaryLower.JoinRow71x1045h64
import ProximityPrize.SubmissionBinaryLower.StationaryG64Bound64
import ProximityPrize.SubmissionBinaryLower.ScoreGUpper70
import ProximityPrize.SubmissionBinaryLower.Join70E64
import ProximityPrize.SubmissionBinaryLower.JoinRanges70
import ProximityPrize.SubmissionBinaryLower.ScoreBands69
import ProximityPrize.SubmissionBinaryLower.CompanionHaXPlus67
import ProximityPrize.SubmissionBinaryLower.H16PassF167
import ProximityPrize.SubmissionBinaryLower.StableA6463
import ProximityPrize.SubmissionBinaryLower.BranchE128Cert0x66
import ProximityPrize.SubmissionBinaryLower.BranchE32Cert0x66
import ProximityPrize.SubmissionBinaryLower.BranchP64Cert0x66
import ProximityPrize.SubmissionBinaryLower.StationaryP64Fit65
import ProximityPrize.SubmissionBinaryLower.StationaryE64Fit65
import ProximityPrize.SubmissionBinaryLower.BranchG128Cert0x66
import ProximityPrize.SubmissionBinaryLower.StableF6463
import ProximityPrize.SubmissionBinaryLower.StableE12863
import ProximityPrize.SubmissionBinaryLower.StableE6463
import ProximityPrize.SubmissionBinaryLower.ScoreSiteP64x60
import ProximityPrize.SubmissionBinaryLower.ScoreSiteG128x60
import ProximityPrize.SubmissionBinaryLower.ScoreSiteG32x60
import ProximityPrize.SubmissionBinaryLower.ScoreSiteA32x60
import ProximityPrize.SubmissionBinaryLower.ScoreSiteE64x60
import ProximityPrize.SubmissionBinaryLower.ScoreEarly60
import ProximityPrize.SubmissionBinaryLower.ScoreCaseG64x60
import ProximityPrize.SubmissionBinaryLower.ScoreCaseF32x60
import ProximityPrize.SubmissionBinaryLower.ScoreCaseF128x60
import ProximityPrize.SubmissionBinaryLower.ScoreCaseP32x60
import ProximityPrize.SubmissionBinaryLower.CompanionHaXPlus66
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option linter.all false
-- certificate form after dadon's public ticket f742c3a6
set_option Elab.async false
section _FQCerts
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
open ProximityPrize.SubmissionBinaryLower
noncomputable section
namespace _FC_ScoreJoin60
open ProximityPrize.SubmissionBinaryLower.FQ.S hiding a s m u n v k L T G H E p
private noncomputable def a:=FQ.E.add
private noncomputable def s:=FQ.E.sub
private noncomputable def m:=FQ.E.mul
private noncomputable def u:=FQ.E.mulr
private noncomputable def n:=FQ.E.neg
private noncomputable def v:=FQ.E.v
private noncomputable def k:=FQ.E.k
private noncomputable def L:=FQ.R.le
private noncomputable def T:=FQ.R.lt
private noncomputable def G:=FQ.R.ge
private noncomputable def H:=FQ.R.gt
private noncomputable def E:=FQ.R.eq
private noncomputable def p:=FQ.C.mk
private noncomputable def I(x:Int):Int:=x
private noncomputable def N(x:Int):Int:=-x
private noncomputable def W(l:List Int):List Int:=l
def ll:=s v3 v4
def zb:=a ll v7
def ag:=m 4 zb
def g8:=s v0 v1
def fb:=s v4 v5
def hG:=s v7 v5
def zc:=a (a (a (a (a (a (m 0x1a2d9cce86681a0b5a015b0a00 g8) (m 0x1a2d9cce86681a0b5a015b0a00 v1)) (m (-0x2dee81c823272ea273b93c5600) v2)) (m 0xd0dcae3705edb1c9746f63214 v3)) (m 0x9e97600a134bc34a295a7f8ec fb)) (m (-0x16f740e41193975139dc9e2b00) v6)) (m (-0xd1fd1eb16093eeec2ba64d7ec) hG)
def dH:=m 2 zb
def zd:=a (a (a (a (a (a (m 136 g8) (m 136 v1)) (m (-248) v2)) (m 65 v3)) (m 59 fb)) (m (-124) v6)) (m (-71) hG)
def aU:=s v4 v6
def Fc:=a (a (a (a (a (a (m 0x2ef7a848aca794154e400ee73810 g8) (m 0x15450f6858d059194a4f50201000 v1)) (m (-0x2533de7737018465e7b7bc705800) v2)) (m 0xaa1de2b4111f36ccd289ff77ff8 v3)) (m 0x7f811105a6ecec626b33e40ac08 fb)) (m (-0x1299ef3b9b80c232f3dbde382c00) v6)) (m (-0xaa3313d17be65ac7d26b0289008) hG)
def Fd:=a (a (a (a (a (a (m 0x127954e58b74e44344ca3427200 g8) (m 0x127954e58b74e44344ca3427200 v1)) (m (-0x205cf5e457570d12ce76c7be000) v2)) (m 0x93493354ca49c5e5db17c61a08 v3)) (m 0x6f9e7bcdf06ea2b0989e77d5f8 fb)) (m (-0x102e7af22bab8689673b63df000) v6)) (m (-0x944c1b03ed047e4e718b7c57f8) hG)
def Fe:=a (a (a (a (a (a (a (m 0x12734975b9b1c800 g8) (m (-0x3d42f96142f15a00) v2)) (m 0xf75a4eb3c2fba10 v3)) (m 0xf2bd7c56548f2f0 fb)) (m (-0xc80571364a6b900) v6)) (m (-0x2fda48a7d820df0) hG)) (m 0x9746ac17f308b41 v8)) (m 0x617199d73e37280 v9)
def f3:=s v2 v3
def Ff:=a (a (a (a (a (a (a (m 0x5438d19c25980 g8) (m 0x5438d19c25980 v1)) (m (-0xd4ee84f2731c0) v2)) (m 0x3e2bee787c6ac v3)) (m 779232696062516 fb)) (m (-0x6a774279398e0) v6)) (m (-387913698939604) hG)) (m 0x801a82637cbe v8)
def Fg:=a (a (a (a (a (a (m 5204537013636096 g8) (m (-0x3db90dace8b400) v2)) (m 0xf80c0eaee180c v3)) (m 0xf5bc5eb8641f4 fb)) (m (-8686720982997504) v6)) (m (-840846299427828) hG)) (m 0x95d55f903e9dc v8)
def oj:=m 2 v4
def w9:=a (a (s oj v7) z1) v6
def i7:=m 2 v0
def ok:=s (a (m 3 v6) v2) i7
def Fh:=a (a (a (a (a (a (a (m 310092736 g8) (m 310092736 v1)) (m (-1042110480) v2)) (m 260527620 v3)) (m 260527620 fb)) (m (-521055240) v6)) (m (-49565116) hG)) (m 161061150 v8)
def ze:=a ll v5
def i8:=m 4 ze
def fQ:=k 1024
def gX:=a z0 z1
def Fi:=a (a (a (a (a (a (a (m 102912 g8) (m 102912 v1)) (m (-343808) v2)) (m 85952 v3)) (m 85952 fb)) (m (-171904) v6)) (m (-16960) hG)) (m 52475 v8)
def Fj:=a (a (a (a (a (a (a (m 51456 g8) (m 51456 v1)) (m (-172544) v2)) (m 43136 v3)) (m 43136 fb)) (m (-86272) v6)) (m (-8320) hG)) (m 26975 v8)
def hn:=m 2 (k 32)
def hH:=m 2 v5
def qi:=m 2 v9
def zf:=s v10 v11
def wa:=s (a zf qi) hH
def Fk:=a (a (a (a (a (a (m 603776 g8) (m (-1910496) v2)) (m 496492 v3)) (m 458756 fb)) (m (-955248) v6)) (m (-107284) hG)) (m 287475 v8)
def Fl:=a (a (a (a (a (a (m 50432 g8) (m (-165760) v2)) (m 42228 v3)) (m 40652 fb)) (m (-82880) v6)) (m (-8204) hG)) (m 25250 v8)
def i9:=m 3 (k 32)
def ia:=m 4 v10
def zg:=a ll v6
def jD:=m 4 zg
def iL:=m 2 v10
def j9:=m 2 (k 256)
def ja:=m 3 (k 256)
def Fm:=a (a (a (a (a (m 21760 g8) (m (-50688) v2)) (m 15400 v3)) (m 9944 fb)) (m (-25344) v6)) (m (-6360) hG)
def jE:=m 2 (k 512)
def jF:=m 3 (k 512)
def Fn:=a (a (a (a (a (m 320 g8) (m (-896) v2)) (m 244 v3)) (m 204 fb)) (m (-448) v6)) (m (-76) hG)
def ro:=m 2 v3
def wb:=s ro v7
def wc:=m 4 v2
def zh:=s (s (a wb (m 3 v0)) wc) v1
def sU:=s v11 v12
def wd:=s (a sU qi) hH
def jb:=m 2 v7
def rp:=m 2 v2
def we:=a (a (s rp v4) z1) v3
def lm:=m 2 (k 64)
def qj:=s v1 v2
def sV:=m 4 (a qj v4)
def ln:=a (k 2) z1
def rq:=m (-4) (k 32)
def ol:=m 2 (k 128)
def zi:=m 255501858021392816807757501315 v8
def rr:=a v2 (m 3 v5)
def rs:=m 4 (a f3 v5)
def wf:=m (-6) (k 32)
def lo:=m 0 ag
def rt:=a v4 v0
def wg:=s ia (m 2 rt)
def om:=n (k 32)
def ru:=m 3 (k 128)
def rv:=m 4 (k 256)
def rw:=s v14 v15
def qk:=n (k 256)
def ql:=n (k 512)
def zj:=a (s wc (m 3 v0)) v1
def rx:=m 3 (k 64)
def ry:=s v13 v14
def rz:=s v15 v16
def rA:=n (k 128)
def sW:=m 256 (k 2)
def wh:=m (-6) (k 128)
def wi:=m (-4) (k 128)
def wj:=m (-6) (k 256)
def wk:=m (-4) (k 256)
def wl:=m (-6) (k 512)
def wm:=m (-4) (k 512)
def Fo:=m (-3479568776602619827605372035910150) v9
def rB:=n (k 64)
def sX:=a (k 7) z1
def zk:=s (a (m 3 v3) v1) i7
def zl:=s (a (m 3 v4) v1) i7
def Fp:=m 5 (a (a (s (m 8 v3) (m 4 v7)) v12) v6)
def Fq:=m (-25161525221367743641658509197088) v9
def wn:=m (-6) (k 64)
def wo:=m (-4) (k 64)
def wp:=m 4 (a g8 v3)
def wq:=m (-2) (k 32)
def wr:=m 2 (a f3 v4)
def Fr:=m (-7903933418073126057217254515888) v9
def zm:=m 2 (s (m 3 v4) iL)
def Fs:=m 53754331154567493087433787457830 v8
def Ft:=m 2882909425395613552122563011125 v8
def zn:=m 2 (a (k 255) z1)
def rC:=a g8 v2
def zo:=m 2 (a (k 10) z1)
def zp:=m 2 (a (k 11) z1)
def Fu:=m (-56614021042290260517632000) v6
def ws:=m 4 (k 128)
def wt:=m 4 (k 512)
def rD:=m 2 z0
def wu:=m 4 (k 64)
def rE:=m 4 z0
def wv:=m 4 (k 32)
def ww:=m 5 (k 32)
def Fv:=m 4 (s (s (a v14 iL) v7) v4)
def sY:=m 2 v15
def sZ:=m 2 v14
def zq:=a (s oj v7) v6
def Fw:=m 4 (s (s (a v15 iL) v7) v4)
def zr:=m 18 v8
def Fx:=a (a zd (m 12 wa)) zr
def zs:=m 2 (a f3 v5)
def zt:=a (k 1023) z1
def t0:=m 2 gX
def t1:=m 2 v6
def zu:=a (k 178) z1
def zv:=m 1024 (k 2)
def t2:=m 3 fQ
def Fy:=s (a (s v12 v13) iL) hH
def zw:=a (k 21) z1
def zx:=m 15 (k 32)
def zy:=s ia (k 32)
def zz:=a (k 14) z1
def zA:=m 5 (k 256)
def zB:=m 5 (k 512)
def zC:=m 2 (k 179)
def wx:=a v3 v0
def Fz:=m 1741091984680704 v9
def wy:=a z1 z1
def zD:=m 5 (k 64)
def zE:=m 0 (k 32)
def zF:=m 7 (k 32)
def zG:=m 2 (k 10)
def zH:=m 2 (k 11)
def FA:=s (a (m 3 v5) v2) i7
def zI:=m 2 (k 14)
def FB:=m 195659498561456 v9
def zJ:=m (-18) v9
def FC:=m 2 (a (k 511) z1)
def FD:=m 2 (a (k 84) z1)
def zK:=s w9 v14
def zL:=m 112 v6
def zM:=s w9 v11
def FE:=m 6022437082 v9
def zN:=a v0 v2
def zO:=a v4 jb
def zP:=a v6 v1
def zQ:=a v0 v1
def zR:=s jb i7
def zS:=a wf lo
def FF:=s (a rw qi) hH
def FG:=a rq (m 2 v16)
def zT:=a ro v4
def zU:=m 32 gX
def FH:=m (-2) (k 128)
def FI:=m (-2) (k 256)
def FJ:=m (-2) (k 512)
def FK:=m 105481252 v9
def zV:=m 2 v11
def b:=L hH v9
def d:=L z0 v8
def f:=L z0 v11
def g:=L zj wb
def h:=L v1 v0
def i:=L z0 v0
def j:=L v6 z1
def l:=L zN z1
def o:=L zN v6
def q:=L v2 z0
def r:=L z0 v1
def t:=L z0 v2
def w:=L z0 v10
def x:=L z0 v9
def y:=L (a (a v6 v0) v2) z1
def B:=L z0 v12
def C:=L v5 z0
def D:=E zb z0
def F:=L z0 v6
def K:=E v3 (s v4 v7)
def O:=E v7 (s (a iL v14) v4)
def S:=E v7 (s (a iL v11) v4)
def V:=L z0 v5
def a0:=L (k 32) v10
def a1:=L z0 sU
def a2:=L om v12
def a3:=L rr v14
def a4:=L (s v10 (k 32)) v8
def a7:=L (a (a v6 rp) hH) v4
def a8:=L v11 (a z1 sU)
def aa:=L (a v6 rp) (a (s v4 v7) v0)
def ab:=L wq v13
def ad:=E v10 (k 32)
def ae:=L (k 2) v9
def af:=L om v11
def ai:=L (a v2 v5) z1
def al:=T (a (a (a (a (a (a (a (a (a Fm (m 10880 (s (a rz qi) hH))) (m 1698 v8)) (m 72448 v6)) (m (-20496) v9)) (m (-8944) v10)) (m 1019 v11)) (m 1132 v12)) (m 717 v13)) (m 151 v14)) z0
def an:=L v6 v4
def ar:=L (k 128) v10
def aB:=L v7 (s (a oj v0) wc)
def aF:=E ag om
def aI:=L (a (s v13 jb) z1) v3
def aJ:=L zO (m 2 v13)
def aK:=L (k 256) v10
def aL:=L (s v10 (k 256)) v8
def aM:=L z0 rw
def aN:=L wf v13
def aO:=T (a (a (a (a (a (a (a Fm (m 10880 FF)) (m 1698 v8)) (m (-20496) v9)) (m 1019 v10)) (m 1132 v11)) (m 717 v12)) (m 151 v13)) z0
def aQ:=E v7 (s (a iL v15) v4)
def aR:=L iL (m 3 v8)
def aS:=E v2 z1
def aT:=G zm (a (m 3 (s v14 v0)) v6)
def aV:=L z0 v14
def aW:=L rA v11
def aY:=L v14 (a z1 rw)
def aZ:=L v15 (a z1 rz)
def b1:=L v5 z1
def b3:=L (m 4 gX) (s v9 hH)
def b4:=T (a (a (a (a (a Fd (m 0x1191937b08467fa0e1cff1c69b4 wd)) Ft) (m (-0x1046b8ebfb2708012c79600) v6)) Fq) (m 0xde3b14584ce23f691adc0104 v10)) z0
def b8:=L (s v10 (k 128)) v8
def b9:=G zm (a (m 3 (s v11 v0)) v6)
def ba:=T (a (a (a (a (a (a (a Ff (m 0x7349fba6591c0 v6)) FB) (m (-686194123013740) v10)) (m 0x61ba0c52aa72 v11)) (m 58530224446663 v12)) (m 78625447542046 v13)) (m 0xd1bd139d6aa v14)) z0
def bb:=T (a (a (a (a (a Fc (m 0x5840e23fe26ff52422373b3a5656 wd)) Fs) (m (-0x517019649380f1fc60533c00) v6)) Fo) (m 0x3fbc81fbde56fb363d93328e1 v10)) z0
def bc:=L (k 512) v10
def bf:=L rr v15
def bg:=L wf v14
def bh:=L z0 zf
def bi:=L rr v11
def bj:=T (a (a (a (a (a zc (m 0x32af1538dd995d610499fb6a18 wd)) zi) Fu) Fr) (m 0x9e089e70c7d06b795193902 v10)) z0
def bm:=T (a (a (a (a Fk FE) (m 137988 v10)) (m 22697 v11)) (m 22998 v12)) z0
def bn:=L (a (n z1) z1) v3
def bo:=T (a (a (a (a (a (a (a (a Fn (m 160 FF)) (m 100 v8)) (m 1216 v6)) (m (-256) v9)) (m (-196) v10)) (m 48 v11)) (m 19 v12)) (m 8 v13)) z0
def bp:=T (a (a (a (a Fl (m 16224 v9)) (m 12120 v10)) (m 2083 v11)) (m 2020 v12)) z0
def bq:=L wi v12
def br:=E ag rA
def bs:=L wh v13
def bt:=T (a (a (a (a (a (a Fh (m 307358576 v6)) FK) (m (-247642728) v10)) (m 77309352 v11)) (m 13592337 v12)) (m 12884892 v13)) z0
def bv:=L z0 rz
def bw:=L rA v12
def bx:=T (a (a (a (a Fe (m (-0xe69dceb5cd2ae62) v10)) (m 0x489f4451fd85c5c v11)) (m 0xc45318996ca9d4 v12)) (m 0xc1a8b62ff964ba v13)) z0
def bA:=E v8 v10
def bB:=T (a (a (a (a Fg Fz) (m 0x48328abf34514 v10)) (m 0xd4d65d94b7c5 v11)) (m 0xc086c753362e v12)) z0
def bC:=T (a (a (a (a (a (a Fi (m 343808 v6)) (m 34496 v9)) (m (-81754) v10)) (m 25188 v11)) (m 4696 v12)) (m 4198 v13)) z0
def bK:=T (a (a (a (a (a (a Fj (m 121088 v6)) (m 17408 v9)) (m (-40978) v10)) (m 12948 v11)) (m 2152 v12)) (m 2158 v13)) z0
def bN:=L wg v14
def bV:=T (a (a (a (a (a (a Fn (m 160 (s (a ry qi) hH))) (m 100 v8)) (m (-256) v9)) (m 48 v10)) (m 19 v11)) (m 8 v12)) z0
def bW:=E v10 (k 256)
def bX:=T (a (a (a (a (a (a Fg (m (-23161715200) v6)) Fz) (m (-0xe920061a6d063) v10)) (m 0x48328abf34514 v11)) (m 0xd4d65d94b7c5 v12)) (m 0xc086c753362e v13)) z0
def bZ:=L v13 (a z1 ry)
def d0:=L wq v12
def d2:=L zQ z1
def d3:=L v7 rt
def d4:=T (a (a (a Fe (m 0x489f4451fd85c5c v10)) (m 0xc45318996ca9d4 v11)) (m 0xc1a8b62ff964ba v12)) z0
def d5:=T (a (a (a (a zd (m 12 wd)) zr) zL) zJ) z0
def da:=L v3 z1
def db:=T (a (a (a (a (a (a Fl (m 50432 v6)) (m 16224 v9)) (m (-38632) v10)) (m 12120 v11)) (m 2083 v12)) (m 2020 v13)) z0
def dn:=T (a (a (a (a (a (a Fk (m 1251776 v6)) FE) (m (-435758) v10)) (m 137988 v11)) (m 22697 v12)) (m 22998 v13)) z0
def dp:=L rq v13
def dq:=L qk v11
def dr:=L v10 (a z1 zf)
def dw:=L z0 v7
def dx:=L Fv v15
def dy:=T (a (a (a (a (a Ff FB) (m 0x61ba0c52aa72 v10)) (m 58530224446663 v11)) (m 78625447542046 v12)) (m 0xd1bd139d6aa v13)) z0
def dI:=L v5 wx
def dJ:=L (m 2 (a (k 3) z1)) aU
def dK:=E v10 (k 128)
def dO:=L ia v12
def dP:=L (s v10 (k 512)) v8
def dV:=L zj (s ro v6)
def dW:=L rp wx
def dX:=L zP (a (a zh v14) v0)
def dY:=L wj v13
def f4:=E v4 (s (a hH v6) v2)
def f5:=L qk v12
def fc:=L z0 v13
def fr:=L (k 64) v10
def fs:=E ag (m 6 (k 32))
def fz:=L v3 (n z1)
def fA:=L v3 (s v13 jb)
def fB:=L rp v4
def fC:=L wk v12
def fD:=E ag qk
def fE:=L (m 32 ln) dH
def fM:=L gX v4
def fR:=L z0 v4
def fS:=E v1 z1
def fT:=L v1 z0
def fU:=L wh v12
def g0:=L (n v0) v3
def g1:=L (s iL v0) v4
def g2:=L ia v14
def g3:=L zj (s ro v5)
def g4:=E ag ww
def g9:=L zQ v3
def ga:=E ag (m 6 (k 128))
def gb:=L fQ v10
def gk:=L rB v11
def gl:=E v5 (s (a t1 v7) v4)
def gm:=E v6 (s (a jb v8) v4)
def gn:=L (a (s v14 jb) z1) v3
def go:=L zO sZ
def gp:=T (a (a (a (a Fh FK) (m 77309352 v10)) (m 13592337 v11)) (m 12884892 v12)) z0
def gq:=T (a (a (a (a Fi (m 34496 v9)) (m 25188 v10)) (m 4696 v11)) (m 4198 v12)) z0
def gr:=T (a (a (a (a Fj (m 17408 v9)) (m 12948 v10)) (m 2152 v11)) (m 2158 v12)) z0
def gz:=L v6 z0
def gA:=L v7 (n z1)
def gB:=L v10 v4
def gC:=E v10 i9
def gD:=L (m 2 (a (k 15) z1)) aU
def gE:=L rq v14
def gK:=L v4 z0
def gL:=L z0 (a (a v3 v7) v0)
def gM:=G (m 2 (s (m 3 v2) oj)) (a (m 3 (s v5 v0)) v3)
def gN:=L z0 ry
def gO:=G zm (a (m 3 (s v15 v0)) v6)
def gP:=L ql v11
def gQ:=E v10 (k 512)
def gY:=L (a v4 z1) v5
def gZ:=L wq v14
def h0:=G (m 2 (s (m 3 v2) hH)) (a (m 3 (s v6 v0)) v3)
def h1:=L wj v12
def h2:=E v10 ja
def h3:=L zR v10
def h4:=L (k 4) wb
def ha:=L (k 2) v4
def hb:=L rr v13
def hc:=L wo v12
def hd:=E ag rB
def he:=L (a iL v14) (a v7 v4)
def hf:=L zO iL
def hg:=L (a (s v10 jb) z1) v3
def ho:=L v4 (s (a rp v0) (m 4 v1))
def hp:=L v9 z0
def hq:=L zE v14
def hr:=L (m 5 v7) (a (a (s (a ia (m 4 v4)) t1) (m 5 v0)) (k 2))
def hs:=L (k 2) zk
def ht:=E ag (m 6 (k 256))
def hu:=L ql v12
def hv:=E v10 jF
def hw:=T (a (a Fx zL) zJ) z0
def hx:=L (k 3) v11
def hy:=L (s v10 fQ) v8
def hI:=L gX v6
def hJ:=L wn v12
def hK:=L (s v10 (k 64)) v8
def hL:=L v0 z0
def hM:=L FH v13
def hN:=L wl v12
def hO:=L wm v12
def hP:=E ag ql
def ib:=L ry rD
def ic:=L gX v3
def ie:=L rB v12
def ig:=L (k 2) ok
def ih:=L wf v12
def ii:=L rq v12
def ij:=L z1 v5
def ik:=L z1 wx
def il:=L zp aU
def im:=E v2 (s zT v1)
def io:=L (a wi sZ) v13
def ip:=L zP (a (a zh v11) v0)
def iM:=L wn v13
def iN:=E v5 z1
def iO:=L zK z0
def iP:=L (a (k 8) z1) v4
def iQ:=L (k 32) v7
def iR:=L aU zH
def iS:=L zo aU
def iT:=L (a iL v15) (a v7 v4)
def iU:=L (s we v6) z0
def iV:=L t0 aU
def iW:=L (m 2 (a (k 31) z1)) aU
def iX:=L aU rD
def iY:=L ln v3
def iZ:=L zM z0
def j0:=E v10 fQ
def jc:=L (s v9 hH) rE
def jd:=L (s v16 (k 32)) v12
def je:=E ag i9
def jf:=E v10 hn
def jg:=L (s v17 hn) v13
def jh:=L (k 4) (s i7 v2)
def ji:=E v4 z1
def jj:=T (a Fx zJ) z0
def jk:=L ok zM
def jl:=T (a (a (a Fd (m 0x1191937b08467fa0e1cff1c69b4 wa)) Ft) Fq) z0
def jm:=T (a (a (a zc (m 0x32af1538dd995d610499fb6a18 wa)) zi) Fr) z0
def jn:=T (a (a (a Fc (m 0x5840e23fe26ff52422373b3a5656 wa)) Fs) Fo) z0
def jG:=E v13 z1
def jH:=L v3 z0
def jI:=L ag z0
def jJ:=L z0 ag
def jK:=L v7 v4
def jL:=L hH rt
def jM:=L (s v15 (k 128)) v12
def jN:=L FI v13
def jO:=L (m 15 (k 256)) v13
def jP:=L (a wk sZ) v13
def jQ:=L v4 wx
def jR:=L (a (k 3) z1) v3
def lp:=E v10 (k 64)
def lq:=L z0 (s zq v14)
def lr:=L v4 (k 8)
def ls:=E ag hn
def lu:=L wv v8
def lv:=E v14 z1
def lw:=L (k 3) v15
def lx:=L om v13
def ly:=L (s v14 (k 128)) v12
def lz:=L (m 0 (k 128)) v13
def lA:=L ol v10
def lB:=L wi v13
def lC:=L (m 1024 ln) dH
def on:=E v0 z1
def oo:=E v3 z0
def op:=L v0 (a v1 v4)
def oq:=L zN v5
def os:=L v2 z1
def ot:=E ag (k 32)
def ou:=L ag (k 32)
def ov:=L hn v10
def ow:=L t0 rw
def ox:=L v3 (s v14 jb)
def oy:=L (s v17 (k 32)) v12
def oz:=L (a v1 z1) v2
def oA:=L v6 (a z1 (s v6 v7))
def oB:=L (s v6 v7) rD
def oC:=L (m 15 (k 128)) v13
def oD:=E ag (m 5 (k 128))
def oE:=L (s v15 (k 256)) v12
def oF:=L rv v12
def oG:=L wl v13
def oH:=L aU (m 2 z1)
def qm:=L t0 ry
def qn:=L z0 (a (a v2 v5) v0)
def qo:=L (a rt v1) z1
def qp:=L (m 2 sX) aU
def qq:=L (a (a v5 v0) v2) z1
def qr:=L gX v5
def qs:=L wg v16
def qt:=E jD ww
def qu:=L (k 32) v4
def qv:=L aU zG
def qw:=L (s v15 hn) v13
def qx:=L gX v0
def qy:=L (a (k 32) z1) v4
def qz:=L ws v12
def qA:=E v10 ru
def qB:=E v6 z1
def qC:=L (m 256 ln) dH
def qD:=L (m 512 ln) dH
def rF:=L ry (a oj i7)
def rG:=E v3 (s (a oj v5) v1)
def rH:=L (k 4) (s i7 v3)
def rI:=L hn v12
def rJ:=L (a v4 z1) v7
def rK:=L (a (k 22) z1) v4
def rL:=L v3 (k 21)
def rM:=L (k 3) v8
def rN:=L z0 v15
def rO:=L wg v17
def rP:=L (a rq (m 2 v17)) v14
def rQ:=L wg v15
def rR:=L (a (k 26) z1) v3
def rS:=E ag (k 128)
def rT:=L (a wh lo) v13
def rU:=L (a (k 128) v6) v4
def rV:=E ag ol
def rW:=L ol v12
def rX:=L (m 7 (k 128)) v13
def rY:=L ws v8
def rZ:=L (s v14 (k 256)) v12
def s0:=L (m 0 (k 256)) v13
def s1:=L j9 v10
def s2:=L rv v8
def s3:=E ag zA
def s4:=L wk v13
def s5:=L (m 2 (a (k 63) z1)) aU
def s6:=L FJ v13
def s7:=L (m 15 (k 512)) v13
def s8:=L aU (m 2 (k 2))
def s9:=L z0 (s zq v11)
def sa:=L (a rE (k 4)) v11
def sb:=L dH (m 256 z0)
def sc:=L FC aU
def sd:=L dH (m 1024 z0)
def se:=E v10 t2
def t3:=E ag (m 6 (k 64))
def t4:=L (m 2 (a (k 4) z1)) aU
def t5:=L FG v13
def t6:=L rw rD
def t7:=L (k 32) v3
def t8:=L (a (k 28) z1) v4
def t9:=L t0 rz
def ta:=L (s v15 (k 32)) v12
def tb:=L (a rq sY) v14
def tc:=E jD i9
def td:=L v3 (k 26)
def te:=L v4 (k 32)
def tf:=L v14 (s ia (k 128))
def tg:=L v14 (s ia (k 256))
def th:=E v5 (s (a t1 v7) v3)
def ti:=G (m 2 (s (m 3 v3) t1)) (a (m 3 (s v7 v0)) v4)
def tj:=E v10 j9
def tk:=L wt v12
def tl:=L (a wm sZ) v13
def tm:=L wt v8
def tn:=L rw v14
def tp:=L (k 3) v5
def tq:=L (m 2 ze) sW
def tr:=L zn aU
def wz:=L (m (-2) (k 64)) v13
def wA:=L (a wo sZ) v13
def wB:=L ok z1
def wC:=L (s v1 i7) rE
def wD:=L (k 2) v1
def wE:=L f3 (m 2 (k 4))
def wF:=E sV om
def wG:=L zS v13
def wH:=L (a (k 32) v6) v4
def wI:=L Fv v16
def wJ:=L (k 32) v6
def wK:=L zw v3
def wL:=L zS v14
def wM:=L Fw v17
def wN:=L zF v14
def wO:=L (m 2 zz) aU
def wP:=L rz v15
def wQ:=L z0 (s zq v15)
def wR:=L (s w9 v15) z0
def wS:=L ag zx
def wT:=L Fw v16
def wU:=L (s v16 hn) v13
def wV:=E ag (k 256)
def wW:=L (a (k 64) z1) v4
def wX:=L (a wj lo) v13
def wY:=L (a (k 256) v6) v4
def wZ:=E ag j9
def x0:=L j9 v12
def x1:=L (m 7 (k 256)) v13
def x2:=E v6 (k 256)
def x3:=L (a (k 212) z1) v3
def x4:=L (s v15 (k 512)) v12
def x5:=E jD zB
def x6:=E v10 jE
def x7:=L (a (k 213) z1) v3
def x8:=L (a (k 89) z1) v4
def x9:=L v3 (k 106)
def xa:=L (a (k 106) z1) v3
def xb:=L v3 (s v10 jb)
def xc:=L dH (m 32 z0)
def xd:=L wy v3
def xe:=L v3 (k 2)
def xf:=L v2 (k 2)
def xg:=L v2 (k 3)
def xh:=L (a (k 4) z1) v3
def xi:=L (m 2 ln) aU
def xj:=E v5 (k 32)
def xk:=L (s we v6) zk
def xl:=L t0 sU
def xm:=L (m 5 v7) (a (a (a ia (m 4 v4)) (m 7 v0)) qi)
def xn:=E v11 z1
def xo:=L v11 z0
def xp:=L v4 z1
def xq:=L (m 256 sX) dH
def xr:=L dH (m 512 z0)
def xs:=L (m 512 sX) dH
def xt:=E v10 (m 2 fQ)
def xu:=E v5 t2
def xv:=L (m 2 rC) zv
def zW:=L (a (k 16) z1) v4
def zX:=L (s v15 (k 64)) v12
def zY:=L (s v14 (k 64)) v12
def zZ:=L (m 0 (k 64)) v13
def A0:=L lm v10
def A1:=L (s we v5) zk
def A2:=L wo v13
def A3:=L zR v13
def A4:=L hn ag
def A5:=L ll (m 2 (k 3))
def A6:=E rs om
def A7:=L ag wq
def A8:=L i9 ag
def A9:=L v16 hn
def Aa:=L zE v13
def Ab:=L wv v12
def Ac:=L i9 v13
def Ad:=E ag wv
def Ae:=L (s (a (a (s oj v6) z1) v5) v8) FA
def Af:=L fb zH
def Ag:=L (k 2) v0
def Ah:=L (k 3) v4
def Ai:=E (m 4 rC) ww
def Aj:=L (k 3) v14
def Ak:=L zF ag
def Al:=L (m 8 (k 32)) ag
def Am:=L wv v10
def An:=L zR v14
def Ao:=E jD om
def Ap:=L zP (a (a zh v15) v0)
def Aq:=L rz rD
def Ar:=L v15 z1
def As:=L fb zI
def At:=L f3 zG
def Au:=L ol ag
def Av:=L (m 2 (a (k 16) z1)) aU
def Aw:=L (a wh lo) v12
def Ax:=L ag FH
def Ay:=L ag (k 128)
def Az:=L ru ag
def AA:=L v15 (k 128)
def AB:=L v14 (k 128)
def AC:=L v15 ol
def AD:=L v14 ol
def AE:=L v15 ru
def AF:=L v14 ru
def AG:=L (a wi sY) v13
def AH:=E ag ru
def AI:=L ru v13
def AJ:=E ag ws
def AK:=L (m 7 (k 128)) ag
def AL:=L (m 8 (k 128)) ag
def AM:=E v10 ol
def AN:=L ws v10
def AO:=L v4 (k 64)
def AP:=L (m 2 (a (k 32) z1)) aU
def AQ:=L (k 256) v6
def AR:=L zu v4
def AS:=L (a (k 180) z1) v4
def AT:=L (k 256) v4
def AU:=L FD aU
def AV:=L zQ v4
def AW:=E rs (m 6 (k 256))
def AX:=L (a (k 128) z1) v4
def AY:=L (s v14 (k 512)) v12
def AZ:=L (m 0 (k 512)) v13
def B0:=L v14 (s ia (k 512))
def B1:=L jE v10
def B2:=L (k 512) v7
def B3:=E ag zB
def B4:=L (k 512) v4
def B5:=L wm v13
def B6:=L (k 2) zl
def B7:=L (k 2) (s (a (m 3 v2) v1) i7)
def B8:=L (s we v5) z0
def B9:=L (m 2 (a (k 42) z1)) aU
def Ba:=L z1 v4
def Bb:=L (k 2) v11
def Bc:=L v11 rE
def Bd:=L v6 rE
def Be:=L (a rE (k 4)) v0
def Bf:=L (m 2 wy) sU
def Bg:=L (k 3) v10
def Bh:=L (m 256 gX) wr
def Bi:=L (m 256 gX) dH
def Bj:=L dH sW
def Bk:=L (m 2 rC) sW
def Bl:=L (a v6 v5) rt
def Bm:=L dH (m 512 (k 2))
def Bn:=L zM ok
def Bo:=E v4 jF
def Bp:=L (a fQ z1) v4
def Bq:=L (m 1024 gX) wr
def Br:=L (m 1024 gX) dH
def Bs:=L dH zv
def Bt:=L (m 2 (a (k 341) z1)) aU
def Bu:=L v2 (k 2048)
def Bv:=L (m 4 fQ) v8
def FL:=E ag (k 64)
def FM:=L v4 (k 16)
def FN:=L (a wn lo) v13
def FO:=L (a (k 64) v6) v4
def FP:=E ag lm
def FQ:=L lm v12
def FR:=L (m 7 (k 64)) v13
def FS:=E v10 rx
def FT:=L wu v8
def FU:=L (k 64) v6
def FV:=L (k 64) v7
def FW:=E jD zD
def FX:=E ag zD
def FY:=L (k 64) v4
def FZ:=L ok zK
def G0:=L v16 (k 32)
def G1:=L v16 i9
def G2:=L zF v13
def G3:=L v14 z1
def G4:=L (k 2) v14
def G5:=L qj zH
def G6:=E wp ww
def G7:=L v1 (k 24)
def G8:=L zw v0
def G9:=L aU (m 2 (k 12))
def Ga:=L (a (k 24) z1) v4
def Gb:=L (m 2 (a (k 12) z1)) aU
def Gc:=L (m 2 (a (k 17) z1)) aU
def Gd:=L v17 hn
def Ge:=L (k 32) v13
def Gf:=L zx v14
def Gg:=L v17 zy
def Gh:=L ia v17
def Gi:=L v4 (k 28)
def Gj:=E i8 i9
def Gk:=L aU zI
def Gl:=L i9 v14
def Gm:=L (k 2) v15
def Gn:=L (s w9 v15) ok
def Go:=L ag (m 9 (k 32))
def Gp:=E ag (m 10 (k 32))
def Gq:=L (m 11 (k 32)) ag
def Gr:=L (m 2 (a (k 33) z1)) aU
def Gs:=L (m 32 zz) ag
def Gt:=E v6 z0
def Gu:=L v6 (s (a (s (s (a wb (m 4 v0)) wc) v1) v4) v7)
def Gv:=E (m 4 rC) hn
def Gw:=L v15 zy
def Gx:=L ia v15
def Gy:=E v15 z1
def Gz:=L (k 128) v6
def GA:=L j9 ag
def GB:=L f3 hn
def GC:=L (a wj lo) v12
def GD:=L ag FI
def GE:=L ag (k 256)
def GF:=L ja ag
def GG:=L v15 (k 256)
def GH:=L v14 (k 256)
def GI:=L v15 j9
def GJ:=L v14 j9
def GK:=L v15 ja
def GM:=L v14 ja
def GN:=L (a wk sY) v13
def GO:=E ag ja
def GP:=L ja v13
def GQ:=E ag rv
def GR:=E i8 zA
def GS:=L (k 256) v3
def GT:=L f3 (m 2 (k 84))
def GU:=L v2 (k 212)
def GV:=L (m 7 (k 256)) ag
def GW:=L (m 8 (k 256)) ag
def GX:=L rv v10
def GY:=E ag (k 512)
def GZ:=L (a wl lo) v13
def I0:=L (a (k 512) v6) v4
def I1:=E ag jE
def I2:=L jE v12
def I3:=L (m 7 (k 512)) v13
def I4:=L (k 512) v6
def I5:=L (m 2 zu) aU
def I6:=L fb zC
def I7:=L v8 z1
def I8:=L (s (s jb v4) (m 6 v0)) (m 4 v3)
def I9:=L (k 256) v5
def Ia:=L f3 (m 2 (k 85))
def Ib:=L (m 2 (a (k 85) z1)) aU
def Ic:=L v2 (k 213)
def Id:=L v4 (k 89)
def Ie:=L aU (m 2 (k 42))
def If:=L zU wr
def Ig:=L zU dH
def Ih:=L (m 2 wy) aU
def Ii:=L v3 (k 4)
def Ij:=L dH (m 32 (k 2))
def Ik:=L zo f3
def Il:=E v7 (s (a zV v12) v4)
def Im:=L v12 (a z1 (s v12 v13))
def In:=L g8 (m 2 z1)
def Io:=L v0 (a z1 g8)
def Ip:=L v6 (m 4 z1)
def Iq:=L zp f3
def Ir:=L (a (m 4 z1) (k 4)) v11
def Is:=L v2 (k 4)
def It:=L v3 (k 5)
def Iu:=L (a (k 5) z1) v3
def Iv:=L (k 256) v7
def Iw:=E v6 ja
def Ix:=L rv v6
def Iy:=L (m 2 (a (k 101) z1)) aU
def Iz:=L gX v11
def IA:=L (m 256 ln) zs
def IB:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v2) (m 4 v5)) v8) v4)) (m 15 v4)) (m 42 v0)) (k 31)) (m 15 v8)) (m 20 zl)) t1
def IC:=E v5 (s (a jb v8) v3)
def ID:=L (s (a (a (s ro v5) z1) v4) v8) zl
def IE:=E v5 (k 256)
def IF:=L (a (k 341) z1) v4
def IG:=L v2 (k 171)
def IH:=L (a (k 512) z1) v4
def II:=L (m 512 gX) wr
def IJ:=L (m 512 gX) dH
def IK:=L v4 fQ
def IL:=L (m 2 (a (k 512) z1)) aU
def IM:=L v2 (k 1025)
def IN:=L zt v3
def IO:=L (a (k 1025) z1) v4
def IP:=L (m 2 ze) zv
def IQ:=L fQ v4
def IR:=L (a (k 853) z1) v3
def IS:=L (m 1024 ln) zs
def IT:=E v5 fQ
def IU:=L (a (k 1365) z1) v4
def IV:=L v2 (k 683)
def IW:=L v4 (k 2048)
def IX:=L f3 (m 2 (k 1023))
def IY:=L fQ v3
def IZ:=L f3 (m 2 (k 341))
def NO:=L lm ag
def NP:=L ll (m 2 (k 7))
def NQ:=E rs rB
def NR:=E jD rB
def NS:=L f3 (m 2 (k 8))
def NT:=E sV rB
def NU:=L (m 2 (a (k 8) z1)) aU
def NV:=L (a wn lo) v12
def NW:=L ag (m (-2) (k 64))
def NX:=L ag (k 64)
def NY:=L rx ag
def NZ:=L v15 (k 64)
def O0:=L v14 (k 64)
def O1:=L v15 lm
def O2:=L v14 lm
def O3:=L v15 rx
def O4:=L v14 rx
def O5:=L wu v12
def O6:=L (m 15 (k 64)) v13
def O7:=L (a wo sY) v13
def O8:=L v14 (s ia (k 64))
def O9:=E v0 (k 64)
def Oa:=L lm v0
def Ob:=E i8 (m 0 (k 64))
def Oc:=E i8 (m 1 (k 64))
def Od:=E ag rx
def Oe:=L rx v13
def Of:=E ag wu
def Og:=L fb (m 2 (k 21))
def Oh:=L (m 2 zw) fb
def Oi:=L v4 (k 44)
def Oj:=L (a (k 44) z1) v4
def Ok:=L aU (m 2 (k 22))
def Ol:=L qj (m 2 (k 22))
def Om:=E wp zD
def On:=L (m 2 (a (k 22) z1)) aU
def Oo:=L f3 (m 2 (k 20))
def Op:=L (m 2 (a (k 20) z1)) aU
def Oq:=L (m 7 (k 64)) ag
def Or:=L (m 8 (k 64)) ag
def Os:=E v10 lm
def Ot:=L wu v10
def Ou:=L (k 3) v13
def Ov:=L zS v12
def Ow:=L zx v13
def Ox:=E v0 (k 32)
def Oy:=L hn v0
def Oz:=L v16 zy
def OA:=E i8 zE
def OB:=E i8 (m 1 (k 32))
def OC:=L fb zG
def OD:=L v4 (k 22)
def OE:=L zo fb
def OF:=L zK ok
def OG:=L aU (m 2 (k 17))
def OH:=L ag (m 32 z0)
def OI:=L zU ag
def OJ:=L v3 (k 14)
def OK:=L zz v3
def OL:=L v17 (k 32)
def OM:=L v17 i9
def ON:=L v4 (k 30)
def OO:=L (a (k 30) z1) v4
def OP:=L aU (m 2 (k 15))
def OQ:=L (m 4 gX) (s v1 i7)
def OR:=L aU (m 2 (k 33))
def OS:=L ag (m 32 (k 14))
def OT:=E ag (m 16 (k 32))
def OU:=L (m 17 (k 32)) ag
def OV:=L zT (a v2 v1)
def OW:=L v1 (k 33)
def OX:=L (a (k 33) z1) v4
def OY:=L v15 (k 32)
def OZ:=L v15 hn
def R0:=L v15 i9
def R1:=L FG v14
def R2:=L v4 (k 31)
def R3:=E i8 hn
def R4:=L (a (k 31) z1) v4
def R5:=L fb (m 2 (k 13))
def R6:=L (m 2 (a (k 13) z1)) fb
def R7:=L v3 (k 17)
def R8:=L (k 2) v8
def R9:=L (a (k 17) z1) v3
def Ra:=L qj zI
def Rb:=E wp i9
def Rc:=L v3 (k 20)
def Rd:=L (a (k 20) z1) v0
def Re:=L v1 (k 22)
def Rf:=L ll (m 2 (k 15))
def Rg:=E rs rA
def Rh:=E jD rA
def Ri:=L f3 (m 2 (k 16))
def Rj:=E sV rA
def Rk:=L v5 v4
def Rl:=E v3 aU
def Rm:=L v1 z1
def Rn:=L g8 rD
def Ro:=E v0 (k 128)
def Rp:=L ol v0
def Rq:=E i8 (m 0 (k 128))
def Rr:=E i8 (m 1 (k 128))
def Rs:=L ll (m 2 (k 31))
def Rt:=E rs qk
def Ru:=L v2 (a v3 v7)
def Rv:=E sV qk
def Rw:=E v0 (k 256)
def Rx:=L j9 v0
def Ry:=E i8 (m 0 (k 256))
def Rz:=E i8 (m 1 (k 256))
def RA:=L v4 (k 178)
def RB:=L v1 (k 180)
def RC:=E (m 4 rC) zA
def RD:=L (k 2) (s (a (m 3 v3) v2) i7)
def RE:=L gX v1
def RF:=L jE ag
def RG:=L ll (m 2 (k 63))
def RH:=E rs ql
def RI:=L v4 (k 128)
def RJ:=E jD ql
def RK:=L f3 lm
def RL:=E sV ql
def RM:=L (m 2 (a (k 64) z1)) aU
def RN:=L (a wl lo) v12
def RO:=L ag FJ
def RP:=L ag (k 512)
def RQ:=L jF ag
def RR:=L v15 (k 512)
def RS:=L v14 (k 512)
def RT:=L v15 jE
def RU:=L v14 jE
def RV:=L v15 jF
def RW:=L v14 jF
def RX:=L (a wm sY) v13
def RY:=E v0 (k 512)
def RZ:=L jE v0
def S0:=E i8 (m 0 (k 512))
def S1:=E i8 (m 1 (k 512))
def S2:=E ag jF
def S3:=L jF v13
def S4:=E ag wt
def S5:=L fb (m 2 (k 178))
def S6:=E v7 (k 512)
def S7:=L v3 (k 332)
def S8:=L (m 2 zu) fb
def S9:=L (a (k 332) z1) v3
def Sa:=L aU zC
def Sb:=L qj zC
def Sc:=E wp zB
def Sd:=L (m 2 (a (k 179) z1)) aU
def Se:=E ag (m 6 (k 512))
def Sf:=L (m 7 (k 512)) ag
def Sg:=L (m 8 (k 512)) ag
def Sh:=L wt v10
def Si:=E jD qk
def Sj:=L v3 (k 165)
def Sk:=L (a (k 165) z1) v3
def Sl:=L v0 (k 170)
def Sm:=E v2 (s zT v0)
def Sn:=L z0 (s (a (s i7 v2) v1) v4)
def So:=L FD g8
def Sp:=L (a (k 170) z1) v4
def Sq:=L v3 (k 83)
def Sr:=E jD (m 5 (k 128))
def Ss:=L (a (k 83) z1) v3
def St:=L (k 128) v4
def Su:=L f3 (m 2 (k 42))
def Sv:=L (k 32) dH
def Sw:=L dH om
def Sx:=L rr v10
def Sy:=L v11 (k 2)
def Sz:=T (a (a (a (a zd (m 12 Fy)) zr) zL) (m (-18) v10)) z0
def SA:=L (s (s (s (s (a Fp (m 15 v6)) (m 42 v0)) (k 21)) (m 15 v12)) (m 20 ok)) qi
def SB:=L v9 (k 53)
def SC:=E v11 (k 32)
def SD:=G (m 2 (s (m 3 v4) zV)) (a (m 3 (s v12 v0)) v6)
def SE:=L hH v10
def SF:=L (s v11 (k 32)) v8
def SG:=L v0 z1
def SH:=L v2 (k 22)
def SI:=L (m 5 v5) (a (a (s (a (m 4 v6) (m 4 v3)) oj) (m 5 v0)) (k 2))
def SJ:=L zp ll
def SK:=E v6 (k 32)
def SL:=L v2 (k 26)
def SM:=L (m 32 ln) zs
def SN:=E v4 i9
def SO:=L f3 (m 2 (k 31))
def SP:=E v5 i9
def SQ:=L (k 256) dH
def SR:=L dH qk
def SS:=L (m 2 zg) sW
def ST:=L fb (m 2 (k 101))
def SU:=L v4 (k 205)
def SV:=L (a (k 205) z1) v4
def SW:=E v6 j9
def SX:=L v3 (k 152)
def SY:=L (a (k 152) z1) v3
def SZ:=L v3 (k 213)
def U0:=L (a (k 213) z1) v2
def U1:=L v5 (k 341)
def U2:=L v6 (k 829)
def U3:=L v7 (k 341)
def U4:=L (a (k 171) z1) v4
def U5:=E v4 ja
def U6:=L f3 (m 2 (k 255))
def U7:=L dH (m 256 (k 7))
def U8:=L v4 (k 512)
def U9:=L (m 256 sX) (m 2 zg)
def Ua:=L zn fb
def Ub:=E v7 ja
def Uc:=L (k 2) FA
def Ud:=L v3 (k 512)
def Ue:=L zn f3
def Uf:=L v2 (k 512)
def Ug:=L v11 z1
def Uh:=L (m 2 (a g8 v3)) sW
def Ui:=L qj (m 2 (k 102))
def Uj:=L (m 2 (a (k 102) z1)) aU
def Uk:=E v3 j9
def Ul:=E v3 ja
def Um:=L rv v3
def Un:=E v5 ja
def Uo:=L f3 j9
def Up:=L (m 2 (a (k 256) z1)) aU
def Uq:=L (k 512) dH
def Ur:=L dH ql
def Us:=L f3 (m 2 (k 170))
def Ut:=L (m 2 (a (k 170) z1)) aU
def Uu:=L f3 (m 2 (k 511))
def Uv:=L dH (m 512 (k 7))
def Uw:=L v3 fQ
def Ux:=L FC f3
def Uy:=L v2 fQ
def Uz:=E v5 jF
def UA:=L f3 jE
def UB:=L v2 (k 342)
def UC:=L (a (k 342) z1) v4
def UD:=L v3 (k 1023)
def UE:=G (m 2 (s (m 3 v1) ro)) (a (m 3 (s v4 v0)) v2)
def UF:=L qj jE
def UG:=E v3 jF
def UH:=T (a (a (a (a (a zc (m 0x32af1538dd995d610499fb6a18 Fy)) zi) Fu) (m (-0x63c2fc7c80c87964f9219864b0) v10)) (m 0x9e089e70c7d06b795193902 v11)) z0
def UI:=L (s (a (a (s Fp ia) (m 10 v5)) (m 48 v0)) (k 28)) v9
def UJ:=L zV (m 3 v8)
def UK:=L rr v12
def UL:=L v9 (k 5)
def UM:=E v11 jF
def UN:=L fQ dH
def UO:=L dH (n fQ)
def UP:=L (k 2) rt
def UQ:=L aU (m 2 (k 409))
def UR:=L (m 2 (a (k 409) z1)) aU
def US:=E v6 t2
def UT:=L (m 4 fQ) v6
def UU:=L f3 (m 2 (k 340))
def UV:=L v3 (k 853)
def UW:=L (m 2 (a (k 340) z1)) aU
def UX:=L aU (m 2 (k 341))
def UY:=E v6 fQ
def UZ:=L v2 (k 853)
def V0:=L (a (k 853) z1) v2
def V1:=L v5 (k 1365)
def V2:=L v6 (k 3389)
def V3:=L fQ v7
def V4:=L v7 (k 1365)
def V5:=L (a (k 683) z1) v4
def V6:=E v4 t2
def V7:=L (m 2 zt) aU
def V8:=L (m 2 zt) f3
def V9:=L dH (m 1024 (k 7))
def Va:=L (m 1024 sX) dH
def Vb:=L (a (k 2048) z1) v4
def Vc:=L v1 (k 820)
def Vd:=L (m 2 rC) (m 1024 z1)
def Ve:=L (a (k 820) z1) v4
def Vf:=L (m 1024 wy) dH
def Vg:=E v3 (m 2 fQ)
def Vh:=E v3 t2
def Vi:=L (m 4 fQ) v3
def Vj:=L fQ v5
def Vk:=L f3 (m 2 fQ)
def Vl:=L (m 2 (a fQ z1)) aU
def M:=I 21760
def U:=I 320
def a5:=I 10880
def a6:=I 50432
def a9:=I 603776
def ac:=I 0x5438d19c25980
def ah:=I 5204537013636096
def aj:=I 160
def ak:=I 0x48328abf34514
def am:=I 0xd4d65d94b7c5
def ao:=I 0xc086c753362e
def ap:=I 0x62f839144a700
def aq:=I 0x95d55f903e9dc
def au:=I 1019
def av:=I 1264
def aw:=I 0x489f4451fd85c5c
def ax:=I 151
def ay:=I 717
def az:=I 1132
def aA:=I 0xc45318996ca9d4
def aC:=I 22816
def aD:=I 310092736
def aE:=I 0xc1a8b62ff964ba
def aG:=I 1698
def aH:=I 0x9746ac17f308b41
def aP:=I 0x617199d73e37280
def aX:=I 0x12734975b9b1c800
def b0:=I 0x801a82637cbe
def b2:=I 0xb1f386e89fb0
def b5:=I 0xd1bd139d6aa
def b6:=I 58530224446663
def b7:=I 0x61ba0c52aa72
def bd:=I 100864
def be:=I 78625447542046
def bk:=I 0x19b2df53a6a415d10125e6f80
def bl:=I 0x1191937b08467fa0e1cff1c69b4
def bu:=I 100
def bz:=I 2151
def bD:=I 453
def bE:=I 3057
def bF:=I 3396
def bG:=I 3792
def bH:=I 1207552
def bI:=I 0x24632ec8d0a4a08089f87a2235
def bJ:=I 0x2a6799c92625d90e979fbd84126
def bL:=I 12948
def bM:=I 0xf49d29889e06bb1534811d5448
def bO:=I 2152
def bP:=I 2158
def bQ:=I 17408
def bR:=I 26975
def bS:=I 32640
def bT:=I 0xc4cdba3d1213000
def bU:=I 0x244a7d19d02ca253f80ef9a8d8
def bY:=I 12120
def d1:=I 0xc53aa77f20800
def d6:=I 16224
def d7:=I 25250
def d8:=I 137988
def d9:=I 0x4f36f67b7ef73a8ac293500e2a6
def dc:=I 144
def dd:=I 2083
def de:=I 4198
def df:=I 4696
def dg:=I 5094
def dh:=I 17152
def di:=I 25188
def dj:=I 34496
def dk:=I 34816
def dl:=I 52475
def dm:=I 287475
def ds:=I 2020
def dt:=I 102912
def du:=I 175736
def dv:=I 942980248
def dz:=I 6060
def dA:=I 6249
def dB:=I 22697
def dC:=I 22998
def dD:=I 25344
def dE:=I 36360
def dF:=I 51456
def dG:=I 0x32af1538dd995d610499fb6a18
def dL:=I 480
def dM:=I 586978495684368
def dN:=I 0x339922ef50b39c06e3ca45383
def dQ:=I 54400
def dR:=I 68091
def dS:=I 68994
def dT:=I 413964
def dU:=I 0xc80571364a6b900
def dZ:=I 448
def f0:=I 77309352
def f1:=I 322355095666518
def f2:=I 0x15450f6858d059194a4f50201000
def f6:=I 192
def f7:=I 960
def f8:=I 48672
def f9:=I 50688
def fa:=I 40777011
def fd:=I 141312
def fe:=I 38654676
def ff:=I 105481252
def fg:=I 231928056
def fh:=I 316443756
def fi:=I 6022261346
def fj:=I 43239376520190
def fk:=I 0x9fb2e3b5d655
def fl:=I 0xd6873d9cf75a
def fm:=I 391318997122912
def fo:=I 0x629d53bf90400
def fp:=I 0x5840e23fe26ff52422373b3a5656
def fq:=I 0xa3efc58397b16c1095a89a8b0360
def ft:=I 300
def fu:=I 75750
def fv:=I 12884892
def fw:=I 13592337
def fx:=I 0x6266dd1e8909800
def fy:=I 0x49a499aa6524e2f2ed8be30d04
def fF:=I 34304
def fG:=I 47104
def fH:=I 527208
def fI:=I 862425
def fJ:=I 161061150
def fK:=I 0xc5f0722894e00
def fL:=I 0x1a2d9cce86681a0b5a015b0a00
def fN:=I 18066784038
def fO:=I 8686720982997504
def fP:=I 0x19b298e053d73afc03f0bec72810
def fV:=I 32512
def fW:=I 43520
def fX:=I 68992
def fY:=I 274816
def fZ:=I 0x5ef1729cd189b54dc8ea7d1630
def g5:=I 65280
def g6:=I 86912
def g7:=I 1885960496
def gc:=I 128
def gd:=I 640
def gf:=I 61696
def gg:=I 82880
def gh:=I 147776
def gi:=I 422554035189306
def gj:=I 5311210353078080
def gs:=I 768
def gu:=I 171904
def gv:=I 955248
def gw:=I 483183450
def gx:=I 0x96f42433617a0
def gy:=I 0x686e571b82f6d8e4ba37b190a
def gF:=I 68448
def gG:=I 94208
def gH:=I 137728
def gI:=I 155904
def gJ:=I 210962504
def gR:=I 52224
def gS:=I 69632
def gT:=I 76032
def gU:=I 103488
def gV:=I 831147976
def gW:=I 0xeda4e3727ce5afa047b9f02a7f2
def h5:=I 224
def h6:=I 3584
def h7:=I 465654859033248
def h8:=I 0x1254a10cd0577d00
def h9:=I 0x24a94219a0aefa00
def hh:=N 3850
def hi:=I 272
def hj:=I 32448
def hk:=I 46912
def hl:=I 66336
def hm:=I 309888
def hz:=I 120
def hA:=I 800
def hB:=I 86784
def hC:=I 97344
def hD:=I 0x3db90dace8b400
def hE:=I 0x3fbc81fbde56fb363d93328e1
def hF:=I 0x108c2a6bfa74fdf6c66a5b1af0302
def hQ:=N 25820
def hR:=I 4302
def hS:=I 86272
def hT:=I 165760
def hU:=I 295552
def hV:=I 351472
def hW:=I 641089992
def hX:=I 670923073492704
def hY:=I 6964367938722816
def hZ:=I 8686744144712704
def i0:=I 0x2511b8bd04a400
def i1:=I 0x3365bea74d482ba2024bcdf00
def i2:=I 0x4d189dfaf3ec41730371b4e80
def i3:=I 0x1394b055288e48aae2ea714b1e
def i4:=I 0x24ad9f35fc95db9dd8ed048200
def i5:=I 0x2ab202cbd4f96e6567371e7e400
def i6:=I 0x2533de7737018465e7b7bc705800
def iq:=N 0x328c9476b0e8a10
def ir:=I 1344
def it:=I 3585
def iu:=I 5095
def iv:=I 5660
def iw:=I 6320
def ix:=I 6456
def iy:=I 6474
def iz:=I 12594
def iA:=I 14088
def iB:=I 16544
def iC:=I 38844
def iD:=I 75564
def iE:=I 1658192
def iF:=I 1042110480
def iG:=I 0x6a774279398e0
def iH:=I 5217029640573440
def iI:=I 0xc2e333ae7c6e500
def iJ:=I 0x185c6675cf8dca00
def iK:=I 0x9e089e70c7d06b795193902
def j1:=I 1590
def j2:=I 43392
def j3:=I 51968
def j4:=I 103296
def j5:=I 125940
def j6:=I 133312
def j7:=I 0x8d2b92d1f8e0
def j8:=I 0xd4ee84f2731c0
def jo:=N 893999371784204
def jp:=I 20990
def jq:=I 23480
def jr:=I 29968
def js:=I 104448
def jt:=I 157425
def ju:=I 172480
def jv:=I 266624
def jw:=I 1910496
def jx:=I 96978424734901
def jy:=I 840846299427828
def jz:=I 0x63531e6904a00
def jA:=I 0x2dee81c823272ea273b93c5600
def jB:=I 0x20d84d02b0c3a187e6111345168
def jC:=I 0xff2cd40e19aed2333bceff33ff4
def jS:=N 0xf8afb9e1f1ab
def jT:=N 281924
def jU:=I 2304
def jV:=I 8992
def jW:=I 73888
def jX:=I 80925
def jY:=I 103936
def jZ:=I 114080
def l0:=I 118848
def l1:=I 126152
def l2:=I 141184
def l3:=I 194688
def l4:=I 206592
def l5:=I 262375
def l6:=I 343808
def l7:=I 450640
def l8:=I 1559024
def l9:=I 740824092585152
def la:=I 861176522137344
def lb:=I 0x1221259d3cd1f400
def lc:=I 0x3d42f96142f15a00
def ld:=I 0xde3b14584ce23f691adc0104
def lf:=I 0x11330ba51ae68957a1436c681
def lg:=I 0x102e8b38e49781b06f3c9058600
def lh:=I 0x11cd457d6749d1fe95abf774290
def li:=I 0x127954e58b74e44344ca3427200
def lj:=I 0x550ef15a088f9b666944ffbbffc
def lk:=I 0x1ebcf508ac7144431c0f9cfa10a20
def lD:=N 0x3dd693acf0bee84
def lE:=N 161397388
def lF:=I 1728
def lG:=I 2528
def lH:=I 10100
def lI:=I 10415
def lJ:=I 18176
def lK:=I 25216
def lL:=I 60600
def lM:=I 87040
def lN:=I 102392
def lO:=I 102688
def lP:=I 126250
def lQ:=I 301888
def lR:=I 889584
def lS:=I 1054416
def lT:=I 1811328
def lU:=I 421925008
def lV:=I 1774128224
def lW:=I 531121035307808
def lX:=I 0x534aa68a2e687
def lY:=I 0x89eb1983e5e00
def lZ:=I 0x93ebfd9f58600
def o0:=I 0x9446e2f412900
def o1:=I 0x24faff67d61800
def o2:=I 0x244fa228fec2e2e
def o3:=I 0x24cf949cc45fd7c
def o4:=I 0x8a25507a7761700
def o5:=I 0x92a5086682bbe80
def o6:=I 0xd9ddccf5f891514
def o7:=I 0x12454cd85baa5780
def o8:=I 0x16f740e41193975139dc9e2b00
def o9:=I 0x16f76fb88dce90294a572ee300
def oa:=I 0x1881786a57314355aa98a06018
def ob:=I 0x4aa7815987df9b5b83ff994af4
def oc:=I 0x980d3faa98cc18230dcdf23e48
def od:=I 0x3091a2f845c92730d3c00c4a928
def oe:=I 0x7f811105a6ecec626b33e40ac08
def og:=I 0x1299ef3b9b80c232f3dbde382c00
def oh:=I 0x129a40abb4e555b3e5d83e8b6800
def oi:=I 0x27defea3f4511b4c3e2b2e583c00
def oI:=N 65131905
def oJ:=I 1504
def oK:=I 2265
def oL:=I 10760
def oM:=I 10790
def oN:=I 11408
def oO:=I 14464
def oP:=I 15285
def oQ:=I 16980
def oR:=I 18960
def oS:=I 64740
def oT:=I 106918
def oU:=I 134875
def oV:=I 151296
def oW:=I 172544
def oX:=I 211006
def oY:=I 515712
def oZ:=I 702944
def q0:=I 64424460
def q1:=I 67961685
def q2:=I 386546760
def q3:=I 471490124
def q4:=I 527406260
def q5:=I 647746856
def q6:=I 805305750
def q7:=I 0x7abd4dc8f2b9d
def q8:=I 4845555494044832
def q9:=I 5556503198653440
def qa:=I 0x4f57229dda22321
def qb:=I 0x7954abd9d2fe79e
def qc:=I 0x13a1e8dc24776200
def qd:=I 0xe7c16a832e64a262fa426084c
def qe:=I 0x3124ddb297fbb15c93ddf93500
def qf:=I 0x1e184e12ba5442ed8ef5d823728
def qg:=I 0x2ddd77c99da14313f9d8357fcd8
def qh:=I 0x3a78eddf8fd1dd7f32070c906800
def qE:=N 79476772087873
def qF:=N 32512
def qG:=N 8832
def qH:=N 2680
def qI:=I 16256
def qJ:=I 16640
def qK:=I 17984
def qL:=I 25470
def qM:=I 33920
def qN:=I 34688
def qO:=I 41440
def qP:=I 58090
def qQ:=I 99168
def qR:=I 121088
def qS:=I 146656
def qT:=I 185088
def qU:=I 201632
def qV:=I 240896
def qW:=I 252304
def qX:=I 282624
def qY:=I 293632
def qZ:=I 423936
def r0:=I 477624
def r1:=I 549632
def r2:=I 2108832
def r3:=I 1068483320
def r4:=I 375902748963392
def r5:=I 0x44540b41c0200
def r6:=I 0x5cff587ae850a
def r7:=I 0x61e789161be00
def r8:=I 0xf6e436b3a2d00
def r9:=I 0x315a068a5f6600
def ra:=I 0x2f48e800aee0100
def rb:=I 0x2fda48a7d820df0
def rc:=I 0x607c568ff364d00
def rd:=I 0x1ea17cb0a178ad00
def re:=I 0x248a99b0b754af00
def rf:=I 0x24e692eb73639000
def rg:=I 0x34ee8363b2ee9f8feb7074900
def rh:=I 0x698ec795dd9d1607716e9bee2
def ri:=I 0x9acb68cdf21ad414ab5ecfa89
def rj:=I 0x7f36cd5b72718b2bc6df388c372
def rk:=I 0xbfa16e38cc4d8eb1b8ba2d575fa
def rl:=I 0xff6c67665a043e243b720867024
def rm:=I 0x42fbd2d7899f9c0ad7e7eb1a4656
def sf:=N 0x3e0303abb8603
def sg:=N 317907088351492
def sh:=N 124123
def si:=N 15400
def sj:=N 10784
def sk:=I 10784
def sl:=I 12672
def sm:=I 13871
def sn:=I 15648
def so:=I 27872
def sp:=I 29186
def sq:=I 33824
def sr:=I 54272
def ss:=I 64704
def st:=I 126720
def su:=I 128928
def sv:=I 203520
def sw:=I 619776
def sx:=I 829096
def sy:=I 213696664
def sz:=I 390791430
def sA:=I 521055240
def sB:=I 376047947601876
def sC:=I 879915462543360
def sD:=I 0x46f5880d6638f
def sE:=I 0x4fcf750595d10
def sF:=I 5618901546879648
def sG:=I 0x5223d87cdfd400
def sH:=I 0x92380fbbee96521
def sI:=I 0x939a4badcd8e400
def sJ:=I 0x9d42c56eb3256ac1d92cb7100
def sK:=I 0x9e97600a134bc34a295a7f8ec
def sL:=I 0xd1fd1eb16093eeec2ba64d7ec
def sM:=I 0x12253e8ce8165129fc077cd46c
def sN:=I 0x481c1e96a98f48adcdba976000
def sO:=I 0x106c26815861d0c3f30889a28b4
def sP:=I 0x170778b39687a415ad7d4cdf4410
def sQ:=I 0x2fd066621e98d8a4e83375840830
def sR:=I 0x3d24fd6019eac3d0d8154c62383c
def sS:=I 0x4d17caa0fb85b0f40bd23c557830
def ts:=N 28794
def tt:=N 21488
def tu:=N 10557
def tv:=I 107284
def tw:=I 155677
def tx:=I 162240
def ty:=I 297504
def tz:=I 768608
def tA:=I 949457
def tB:=I 1459856
def tC:=I 2426800
def tD:=I 3217216
def tE:=I 3316384
def tF:=I 12391279
def tG:=I 49565116
def tH:=I 65131905
def tI:=I 89914463
def tJ:=I 632887512
def tK:=I 298203121111293
def tL:=I 546867243115350
def tM:=I 0x48515dfdae86e
def tN:=I 0x4b7a1219b0bd0
def tO:=I 0x6408e91279000
def tP:=I 0x9dece1bacae00
def tQ:=I 0xb8e3f779333fc
def tR:=I 0xbeb014155f260
def tS:=I 5227582549756736
def tT:=I 75172494273800700
def tU:=I 0x2170768f0a3a100
def tV:=I 0x645163ad1eae300
def tW:=I 0x9d0f46e123bb100
def tX:=I 0x34862f21a7ee68c4b982b84d8
def tY:=I 0x30fd99476232153582d6f72c71
def tZ:=I 0x6f9e7bcdf06ea2b0989e77d5f8
def w0:=I 0xb84089d74efbe7cc25f783d4c7
def w1:=I 0x205cf5e457570d12ce76c7be000
def w2:=I 0x301f068a5940c36eea5234c391c
def w3:=I 0x34b4ba7118d37ee2a56fd553d1c
def w4:=I 0x551989e8bdf32d63e9358144804
def w5:=I 0x6a5299be8d21d5e1ea2cf36be0a
def w6:=I 0xaa3313d17be65ac7d26b0289008
def w7:=I 0x154560d87234ec9a3c4bb0734c00
def xw:=N 0x7ebbe70c60afe7aaadf0de1aab60
def xx:=N 0x7f36cd5b72718b2bc6df388c372
def xy:=N 0x34ee8363b2ee9f8feb7074900
def xz:=N 0xca3251dac3a284
def xA:=N 0xf80c0eaee180c
def xB:=N 391318997122912
def xC:=N 0xcb459cbf0403
def xD:=N 40349347
def xE:=N 496492
def xF:=N 309888
def xG:=N 155904
def xH:=N 147776
def xI:=I 1137594
def xJ:=I 1162352
def xK:=I 1243644
def xL:=I 1306720
def xM:=I 1437375
def xN:=I 1712160
def xO:=I 1757360
def xP:=I 1779168
def xQ:=I 2009110
def xR:=I 2069820
def xS:=I 2415104
def xT:=I 3412782
def xU:=I 4312125
def xV:=I 4379568
def xW:=I 4447920
def xX:=I 4677072
def xY:=I 4906224
def xZ:=I 6686736
def y0:=I 155046368
def y1:=I 235745062
def y2:=I 259744734
def y3:=I 396520928
def y4:=I 458005198
def y5:=I 1143032312
def y6:=I 1563165720
def y7:=I 18067311246
def y8:=I 90336556230
def y9:=I 0x78c350291ac8
def ya:=I 0xbf2fb23f3cfd
def yb:=I 0xe1a7ff676714
def yc:=I 456795619752448
def yd:=I 546537283467328
def ye:=I 782554446086016
def yf:=I 0x3e0303abb8603
def yg:=I 0x41fad0b831a00
def yh:=I 0x52a32ba96cd80
def yi:=I 0x6ff3d9397e400
def yj:=I 0x80b5b3564d840
def yk:=I 0xb16c4fbac0240
def yl:=I 0xc7716b61434ae
def ym:=I 6332879271220125
def yn:=I 6939382684848128
def yo:=I 0x3137f08a999400
def yp:=I 0xd807afdd2e7600
def yq:=I 0x1b2279c2261c300
def yr:=I 0x2bfe4f51f4052c0
def ys:=I 0x3228b1d68f57180
def yt:=I 0x3dd693acf0bee84
def yu:=I 0x40f6668f7ecf700
def yv:=I 0x5d449f96bb0c400
def yw:=I 0x5e91d0015dc0200
def yx:=I 0x6f02d6b85145400
def yy:=I 0xc59ba7fb6029240
def yz:=I 0x163f652e43dc4b9e
def yA:=I 0x1828eb063c084100
def yB:=I 0x1c5d40447d91a1c3
def yC:=I 0x218078d235a06ff0
def yD:=I 0x2581053a2df42b00
def yE:=I 0x3759dc612d155800
def yF:=I 0x34d46e53302e91dd1ef5057f6
def yG:=I 0x4f8ce4ae508603e413e1d570f
def yH:=I 0x68fe8f58b049f77615d326bf6
def yI:=I 0x841313cff8746ca8cd648dbe7
def yJ:=I 0xc210f98458c35802dfd7e0b67
def yK:=I 0xd0dcae3705edb1c9746f63214
def yL:=I 0xd31d8f2bbb3a2c0ee2dd37dc4
def yM:=I 0x10826279ff0e8d9519ac91b7ce
def yN:=I 0x13cac56c198d74216544bd3ca6
def yO:=I 0x13d2ec0142697869452b4ff1d8
def yP:=I 0x1a2dcba302a312e36a7bebc200
def yQ:=I 0x251c168af38289def39270fc00
def yR:=I 0x3b0e53b339306d913673a12dec
def yS:=I 0x6227ce87465e3807e90f39f530
def yT:=I 0x6cdf774d7085e6fbe82cecfa88
def yU:=I 0x6d298c5a71ede1819de96e669f
def yV:=I 0x6ee5cc4be39aef5bc011e67a00
def yW:=I 0x944c1b03ed047e4e718b7c57f8
def yX:=I 0xba45fd27784e3e0c1c9e1120ec
def yY:=I 0xf46b987a87d21e70441217e7b4
def yZ:=I 0x102e7af22bab8689673b63df000
def z2:=I 0x15590165ea7cb732b39b8f3f200
def z3:=I 0x1e8d730f50fa43ce088242fcf68
def z4:=I 0x2fd70fb44ebfea1264de6c98e808
def z5:=I 0x3fcf2e390a710b4bdeedf0603000
def z6:=I 0x20983ecf916b0fa25c9f10da65a04
def Bw:=N 0x2a679b0ee68b6b5c9b67af055f5
def Bx:=N 0x93493354ca49c5e5db17c61a08
def By:=N 0x9acb68cdf21ad414ab5ecfa89
def Bz:=N 0x33992465f49573cda44e19bdf
def BA:=N 0xaff93d47d014b00
def BB:=N 0xb1eea9f1afe00
def BC:=N 0xda8cb9a9a494
def BD:=N 942980248
def BE:=N 421925008
def BF:=I 150945128
def BG:=I 179828926
def BH:=I 212600718
def BI:=I 260527620
def BJ:=I 359657852
def BK:=I 431140777
def BL:=I 541959760
def BM:=I 1352203216
def BN:=I 6022310930
def BO:=I 30111604234
def BP:=I 62027915188677
def BQ:=I 0xb12d5002f48d
def BR:=I 0xd3c15c3af550
def BS:=I 0xf8afb9e1f1ab
def BT:=I 351966185017344
def BU:=I 355754742174114
def BV:=I 363443062682464
def BW:=I 467225491203466
def BX:=I 518661349026880
def BY:=I 574117681424896
def BZ:=I 635055306809994
def D0:=I 685193429628672
def D1:=I 702051474351951
def D2:=I 703932370034688
def D3:=I 782637994245824
def D4:=I 0x3c0558a4af000
def D5:=I 0x3d6f17ae1907d
def D6:=I 0x405ad9ab26c20
def D7:=I 0x422e54849a9fd
def D8:=I 0x43cdb4c6b43f4
def D9:=I 0x87928928224fd
def Da:=I 0x928ac79cd1b30
def Db:=I 0x948fac98eba87
def Dc:=I 0xb1eea9f1afe00
def Dd:=I 0xd897a03d9cf3c
def De:=I 5223275954042112
def Df:=I 6260458730403328
def Dg:=I 8112626463287808
def Dh:=I 0x337b6f93858900
def Di:=I 0xbf69229f60837c
def Dj:=I 85180705193433600
def Dk:=I 0x25d3eccd58b3400
def Dl:=I 0x28b3b6a3392a480
def Dm:=I 0x38bde334050ce00
def Dn:=I 0x3caf5f159523cbc
def Do:=I 0x3de020bbd30a200
def Dp:=I 0x4291fea07dba9ff
def Dq:=I 0x42c43f0e847a7f0
def Dr:=I 0x8e780e25ff91000
def Ds:=I 0xaff93d47d014b00
def Dt:=I 0x3170bf6117395600
def Du:=I 0x33992465f49573cda44e19bdf
def Dv:=I 0x67324467fd8560470710b5eaa
def Dw:=I 0x6a1130e86b5d5a856fd7c7414
def Dx:=I 0x6a7b0f65d6a50f8b50327cb02
def Dy:=I 0xc902cf70a7031577a75939550
def Dz:=I 0xd0df9b7ec99d3f4a7c186ea14
def DA:=I 0x1256cf9afe4aedceec76824100
def DB:=I 0x170947ebb73dfb2365500cd0d8
def DC:=I 0x1d63f8b8fb3c9cc57a2617e900
def DD:=I 0x37cf3de6f83751584c4f3beafc
def DE:=I 0x44e64f29a96bb07bdf058ca900
def DF:=I 0x4a260d81f6823f2738c5be2bfc
def DG:=I 0x6e08dda1f5c192d98ac70d8600
def DH:=I 0x763c5530d22becbed1e62bee00
def DI:=I 0x93493354ca49c5e5db17c61a08
def DJ:=I 0xce71b656fc885eb298ff831ec0
def DK:=I 0xdcedccff2f6ea8d8c8a3a9270c
def DL:=I 0xdf3cf79be0dd4561313cefabf0
def DM:=I 0x126776b95d31aa817bb2daddf90
def DN:=I 0x1279652c4460df6a4ccb60a0800
def DO:=I 0x1632c9254c3c8d3b6509784e3b4
def DP:=I 0x26ea73550c9c27108ca0b861f14
def DQ:=I 0x2a679b0ee68b6b5c9b67af055f5
def DR:=I 0x2ac733e93fc092606718218f410
def DS:=I 0x3fc08882d37676313599f205604
def DT:=I 0x54b9dd1c672c5a02041bc27b7f8
def DU:=I 0x54cf324c8be61fcf2b778986d7d
def DV:=I 0x552422777356bf61692602cd00c
def DW:=I 0xaa1de2b4111f36ccd289ff77ff8
def DX:=I 0xaa4844eee6ad7ec2d24c059a018
def DY:=I 0xd43aee220e1946646f4fa686400
def DZ:=I 0xd4a5337d1a43abc3d459e6d7c14
def F0:=I 0x1a875dc441c328cc8de9f4d0c800
def F1:=I 0x27dfa96bff806f31f7c0cb34b5f9
def F2:=I 0x27e0fefc15df16fd6aec04eda9eb
def F3:=I 0x3129986735dde3bd92e5ec6b79f6
def F4:=I 0x37cec2031eb0011bb188bba23800
def F5:=I 0xadd6a45307905361edfb048cc8ac
def F6:=I 0x10cbb5d1cfc25f3a47ed6feccccfc
def F7:=I 0x1d9b38696f8182180e1bd982251d4
def J0:=N 0x3102f0d4ae6286ab553140c030
def J1:=N 0x251c168af38289def39270fc00
def J2:=N 0x24632ec8d0a4a08089f87a2235
def J3:=N 0xd0dcae3705edb1c9746f63214
def J4:=N 0x21e8ee60f5e18210
def J5:=N 0xf75a4eb3c2fba10
def J6:=N 0x9746ac17f308b41
def J7:=N 0x8376689377c3060
def J8:=N 0x34286ff34d14e90
def J9:=N 0x306f4fc986272bc
def Ja:=N 9568227727844364
def Jb:=N 5224867236345612
def Jc:=N 0xc5fc6c3d4c28d
def Jd:=N 0x95d55f903e9dc
def Je:=N 0x84badc17e2608
def Jf:=N 0x3e2bee787c6ac
def Jg:=N 856905565672475
def Jh:=N 643845667850251
def Ji:=N 422554035189306
def Jj:=N 365713261471336
def Jk:=N 0xc37418a554e4
def Jl:=N 88227598411387
def Jm:=I 0x39a4fdd32c8e0
def Jn:=I 0x3dfa60bf11a20
def Jo:=I 0x42bb52973be20
def Jp:=I 0x543af73467b42
def Jq:=I 0x58b627dd60120
def Jr:=I 0x5d1dc8f110663
def Js:=I 0x5d41e5b4baa02
def Jt:=I 0x7c06075770c06
def Ju:=I 0x86f97d1ac713b
def Jv:=I 0x8f63c5af6dbdc
def Jw:=I 0x93d4d5a2483f4
def Jx:=I 0xa871a3384b300
def Jy:=I 0xc53afdc7dc200
def Jz:=I 0xf5d386b574400
def JA:=I 0xf80c0eaee180c
def JB:=I 0xfcaa74d470c80
def JC:=I 5242014894448128
def JD:=I 5357701117912578
def JE:=I 5544565684969312
def JF:=I 6045383313063924
def JG:=I 6504898787608570
def JH:=I 6945628998316800
def JI:=I 7863022341672192
def JJ:=I 8890774295339916
def JK:=I 9540059909362676
def JL:=I 0x25066176f91800
def JM:=I 0x25d6de58bbb630
def JN:=I 0x269c93aea426c0
def JO:=I 0x26c92b300ddd6a
def JP:=I 0x27ecb8ed759540
def JQ:=I 0x35a185a602c2b0
def JR:=I 0x37787f1bc12400
def JS:=I 0x418d59cf1b6504
def JT:=I 0x501477610dee00
def JU:=I 0x62b40d14becc00
def JV:=I 0x7553a2c86faa00
def JW:=I 0x7c941399645358
def JX:=I 0xce3676856a99ac
def JY:=I 0x183516c5ff2c974
def JZ:=I 0x1fb91dc85d3a8ec
def K0:=I 0x2811076e41dba98
def K1:=I 0x37a389e16e66148
def K2:=I 0x4c5849dc68edbf8
def K3:=I 0x57064ca46b76a74
def K4:=I 0x6198ef603af35c0
def K5:=I 0x7bad2759e17dd08
def K6:=I 0x82e210664871380
def K7:=I 0x8601e348d681bfc
def K8:=I 0x865fd6dcebf14ac
def K9:=I 0x8f8ed9f788629d0
def Ka:=I 0xa5b6c9b30054126
def Kb:=I 0xa694faa74031800
def Kc:=I 0xc3d876f5c740a80
def Kd:=I 0xcd27aebe1868d00
def Ke:=I 0xe63e30cc1c4d100
def Kf:=I 0xfa3275525234100
def Kg:=I 0x105c420cc90e2700
def Kh:=I 0x1201d3a94d8c609d
def Ki:=I 0x1247c230eb761ac0
def Kj:=I 0x12a6c4e54d375100
def Kk:=I 0x12efdd8953161b58
def Kl:=I 0x1419849d441b4a00
def Km:=I 0x1682afdeb19ebf00
def Kn:=I 0x17c1f42714fd2f00
def Ko:=I 0x1835c9e220e9a340
def Kp:=I 0x1a921647a98bb600
def Kq:=I 0x1cc7c6198389a200
def Kr:=I 0x20d72c827b769900
def Ks:=I 0x22b0e3199965a400
def Kt:=I 0x24424b3a79a3e800
def Ku:=I 0x292974c3fed61000
def Kv:=I 0x2c0ef433ec9e0200
def Kw:=I 0x30c2a24dde4aa100
def Kx:=I 0x3114c6265b2a7500
def Ky:=I 0x35242c8f53176c00
def Kz:=I 0x3be76a5cf19fa9d0
def KA:=I 0x442281eacf6cd800
def KB:=I 0x50346a69c9407cd0
def KC:=I 0x518ff96e1a922d00
def KD:=I 0x8e9f775fc9fdfe00
def KE:=I 0x5d1287b1da43a6c0f1f75100
def KF:=I 0x66cb7d4e9a90574404979be0
def KG:=I 0x29ab13d08e6a6be3b5094030c
def KH:=I 0x3362d15f89989e20faa2c2700
def KI:=I 0x3508987435aead42b7ebe3a0a
def KJ:=I 0x4f4bb00509a5e1a514ad3fc76
def KK:=I 0x6750d3e8ec0029430aa9d2b32
def KL:=I 0x7b571e596c9475179a4b87168
def KM:=I 0x9dc769c780f0493a525efa767
def KN:=I 0x9f19c95ca10c07c827c3aae1e
def KO:=I 0xb0196f4314a548f42704cb7c0
def KP:=I 0xe9be20a4385e86ca1ac53f40f
def KQ:=I 0x10677b0de3bb327be4db58490a
def KR:=I 0x108a890f27ea91dcf993246d00
def KS:=I 0x1327fa94cca9e8aba6df5427ae
def KT:=I 0x138cbd6a0696e53b594dcc63a2
def KU:=I 0x156d095dcbf5eb4cc9209bf5e8
def KV:=I 0x18433cbe3d5613974857c1b95e
def KW:=I 0x188d7ea00d96a8e924288ea22d
def KX:=I 0x1b696ee172561663ea7a40ab36
def KY:=I 0x20b3a76f009ecd690ac77352a0
def KZ:=I 0x2115121e4fd523b9f32648da00
def M0:=I 0x24632fcd3c336032fa788ce9cb
def M1:=I 0x24ac9aca6dd6292d58da3cec00
def M2:=I 0x24f6fa74688f0755149ede8b04
def M3:=I 0x2509ad521fb06cd419cc343d00
def M4:=I 0x254132a17e760c68d286036cfc
def M5:=I 0x25b086e51f5094066f60babff0
def M6:=I 0x27825670ae2f13b664df74c000
def M7:=I 0x2c28185ce74c7366b0b937f50e
def M8:=I 0x2f78e822e4ffd37ef4efcf4318
def M9:=I 0x3113e743a32f1c03f4879cfa98
def Ma:=I 0x3187276dfd2ba8bf4d05b5276a
def Mb:=I 0x367ff5b8e23408fd8e43d27e79
def Mc:=I 0x37ac4fa1c4dc097310f126760a
def Md:=I 0x3abe10ff79aada00a8bf53e15a
def Me:=I 0x3b1da862a1b61d2728e9b22c00
def Mf:=I 0x3ca51deca9e469b1522f43cd19
def Mg:=I 0x4894fa33a05944a7f01df351b0
def Mh:=I 0x48c65c8d35ba814ea370e17cd4
def Mi:=I 0x49edf4e8d11e0eaa293dbd1608
def Mj:=I 0x4a9a7243698073ab45cda1f834
def Mk:=I 0x5504b9fa1ffcf762ccc5673b30
def Ml:=I 0x584738eb1ad2731a4fd75cc530
def Mm:=I 0x5d22fe93bc271f060e4f089076
def Mn:=I 0x5ee0256478ac447ac6ee468412
def Mo:=I 0x62871a1d926f6c116ee1162600
def Mp:=I 0x6a0c709c15a2106a55e96e2e70
def Mq:=I 0x6ec0f9da3bf6b5460c856cfc00
def Mr:=I 0x6f0b335c8b72d4c6be8189ffbf
def Ms:=I 0x700d98d5e6cdb3f714ebdc72af
def Mt:=I 0x7ddf5c9d580b88d39b14be2048
def Mu:=I 0x93caa72c5ba7221a2651a13900
def Mv:=I 0x9427b9b40d8165c0e743988a00
def Mw:=I 0x94c4dcb87e4d3196c235c6b970
def Mx:=I 0x954f02b30fbf36b707ff3295e8
def My:=I 0x9d060df57dd478614f0c0f9557
def Mz:=I 0xabce24a4358b2cba2785d38a48
def MA:=I 0xb8c264f16f45ef439afe957484
def MB:=I 0xb98c70b6c18cb15ac1dc34ec00
def MC:=I 0xc9c5d26a62c4c02d21c454ff5e
def MD:=I 0xcf741bd057e33de2ef69d591b0
def ME:=I 0xddc9deba735a2bfe7bb9374218
def MF:=I 0xdff6840c979ed2128bfecbe0dc
def MG:=I 0xeff775dcf0e69f1a2ce9db6117
def MH:=I 0xf015c793fc1891846f82fd4eba
def MI:=I 0xfc210a601e9b65c1bdb6d0591c
def MJ:=I 0x103ea96d1dd7320ff0a29f42df0
def MK:=I 0x12b161228a3f3ac250d61b47ed8
def ML:=I 0x14477da7b9eecd8ec1900f7be2c
def MM:=I 0x1477ca50f55c9a484d9bc4b33dd
def MN:=I 0x14ece6453b2ecc0618ba9702f28
def MO:=I 0x17204b71919c9af12c11adaa700
def MP:=I 0x1750042016652f639c931befd90
def MQ:=I 0x19e6704e402190c2db39e81e9e8
def MR:=I 0x1b4e197810d69380c688d6980d8
def MS:=I 0x1e12ece25973a1d3f4cb16eb0c0
def MT:=I 0x1e90e863d89f8a789379e1b34dc
def MU:=I 0x223b4d2177fca1e4d4a3de76a1c
def MV:=I 0x22a7cfd7b7206accac059806200
def MW:=I 0x22ed1f77668eaba2455da3362c4
def MX:=I 0x251b717e1fc64db687f7275b528
def MY:=I 0x2796c69b9d26b2dcf9ba7d55af8
def MZ:=I 0x296c966fd8e4bfa8a59eafb7524
def N0:=I 0x2986f218253974963262cb3d9dc
def N1:=I 0x308ba1aaadc685114db5b109200
def N2:=I 0x3270129f7bd0b4bd65eee5b9444
def N3:=I 0x3351a1e83c3885cb2adb476c368
def N4:=I 0x3d37f9bda7781917227bee622a0
def N5:=I 0x3f8b65d54d6143818314d1dc9fa
def N6:=I 0x400b0431bf7625981ad2adbd600
def N7:=I 0x46d8977fb06e1e2b9a16ea71810
def N8:=I 0x5ed239db69025d132be3679f728
def N9:=I 0x7f6bdfe83c25c8676b52e0f9bf8
def Na:=I 0x8998675cd8e3c93bed88a07f688
def Nb:=I 0xaa22f9b5a7686edbf25004abbf8
def Nc:=I 0xff02220b4dd9d8c4d667c815810
def Nd:=I 0xff6c9744ba950f06120858fe800
def Ne:=I 0x129b424d722d3472a3d9ee693c10
def Nf:=I 0x129f407f7596f6493a2e720c3404
def Ng:=I 0x1461a9cab34e41459d5c6ecb6814
def Nh:=I 0x1544bdf83f6bc5985852efccd400
def Ni:=I 0x1fde926e0890111c10c5f99a4400
def Nj:=I 0x2d30e209e107cf857ab49f4daffc
def Nk:=I 0x34542a1df2acdedede816539fb60
def Nl:=I 0x392c4702c514af98bfe3ff446e42
def Nm:=I 0x56eb522983c829b0f6fd82466456
def Nn:=I 0x6f9b9b65a5048d31b72735510800
def No:=I 0x88a2c5dbd08ecefc0643481c70ac
def Np:=I 0x1061633811353d64660342f960ef2
def Nq:=I 0x118b175ce85810ab9040e1dff4b02
def Nr:=I 0x249531b3221220571a8defe068a04
def Ns:=I 0x29aa997cce10d87ad7615344ca906
def Nt:=I 0x30a453332861214df2d3c699db106
def rn:=W [4,4,4,4,1]
def sT:=W [-4,4,4,4,1]
def w8:=W [5,-1,2,6,14,2,1,1,2]
def z7:=W [14,1,6,1,2,5,2,-1,2]
def z8:=W [-2,-1,-5,-1,1,3,1,3]
def z9:=W [-2,2,2,1,2]
def za:=W [2,2,-2,1,2]
def F8:=W [-4,3,6,3,1,3,5]
def F9:=W [12,4,28,4,12,4,12,-1]
def Fa:=W [3,qg,N8,0x376bfeb0a25eacc9ce5e9c75600,bU,DK,yU,N8,0x376c2f84cd229e3ee66221e1800,DG,bU,N2,KG]
def Fb:=W [1,d9,i6,f2,F5,lj,bJ,fP,i6,w7,i5,fp,hE]
def Nu:=W [-6,-6,2,10,12,10,1]
def Nv:=W [8,2,3,19,3,6,12]
def Nw:=W [6,5,1,14,-1,2,2,2,-2]
def Nx:=W [-1,6,5,1,14,2,2,2,2]
def Ny:=W [2,3,3,4,7,6,6,3]
def Nz:=W [4,28,4,4,12,12,12,-1]
def NA:=W [2,3,3,4,7,6,6,6]
def NB:=W [3,6,7,6,4,3,6,2]
def NC:=W [-5,1,-1,3,3,-1,2,1]
def ND:=W [-1,-1,5,2,2,-2]
def NE:=W [-1,5,-1,2,2,-2]
def NF:=W [1,DF,i4,DN,qf,li,bI,od,bU,bM,bl,ld]
def NG:=W [3,DG,0x43500272eb91f85cc931a43df28,0x14edb7369d14be811c9db6781e8,N1,ME,yU,DG,bU,ME,bU,qg,N2,KG]
def NH:=W [1,bk,jA,fL,yS,gy,dN,jA,yP,i1,dG,iK]
def NI:=W [1,i1,KZ,sK,fZ,Dw,dN,i1,o9,Dw,bk,dG,iK]
def NJ:=W [1,i5,F0,oe,fq,DT,bJ,sP,oh,N9,d9,fp,hE]
def NK:=W [2,71,24,48,496,hi,36,gs,12,24]
def NL:=W [1,12,200,59,12,41,18,12,41,6,12]
def NM:=W [6,14,2,10,6,-6,2,12,10,1]
def NN:=W [2,42,9,-22,62,84,2,82,4,44]
@[reducible] def c0:List FQ.C:=[p [qn,NP,r,qo,NQ] rn,p [Ol,iN,rG,os,FY,rH,Om] [10,-6,-6,10,12,2,1],p [r,d2,da,Oo,FY,gM,V] [3,3,5,6,4,1,3],p [i,fS,A1,da,ho,iN] [1,-3,1,2,1,1],p [A5,r,qn,qo,A6] rn,p [rG,rH,iN,os,G5,qu,G6] [-6,2,-6,10,10,12,1],p [r,qn,qo,A5,A6] rn,p [qn,qo,A5,r,A6] rn,p [hL,t,g3,R7,t8,r,Gj] [12,16,4,12,4,4,-1],p [rG,iN,rH,Ra,qu,os,Rb] Nu,p [G5,iN,rG,rH,os,qu,G6] [10,-6,-6,2,10,12,1],p [qu,gM,fT,da,hs,V,At] Nv,p [qn,Rf,r,qo,Rg] rn,p [qn,Rs,r,qo,Rt] rn,p [r,d2,V,gM,AT,da,GT] [3,3,3,1,4,5,6],p [i,A1,ho,da,fS,iN] [1,1,1,2,-3,1],p [qn,RG,r,qo,RH] rn,p [iN,rG,rH,os,B4,Sb,Sc] Nu,p [t,l,Sj,r,AR,g3,GR] [28,12,12,4,4,4,-1],p [fS,B8,ho,g9,iN] [-5,1,1,1,1],p [B8,fS,ho,g9,iN] [1,-5,1,1,1],p [fS,ho,B8,g9,iN] [-5,1,1,1,1],p [St,gM,fT,da,hs,V,Su] Nv,p [gM,da,hs,fT,qu,V,At] [2,19,3,3,8,6,12],p [qu,gM,At,fT,hs,da,V] [8,2,12,3,3,19,6],p [r,tp,gM,g9,qu,d2,SH] [3,3,1,1,4,2,6],p [SN,V,SO,r,gM,d2,da] F8,p [r,d2,V,da,gM,AT,GT] [3,3,3,5,1,4,6],p [U5,V,U6,r,gM,d2,da] F8,p [rG,os,Uh,rH,iN,Ui,AT] [-3,5,1,1,-3,5,6],p [i,A1,da,ho,fS,iN] [1,1,2,1,-3,1],p [gM,hs,fT,da,B4,V,Us] [2,3,3,19,8,6,12]]
@[reducible] def c1:List FQ.C:=[p [gY,gl,r,l,t,g3,dw,Ob,FU] w8,p [t,dw,l,Oc,r,gY,g3,gl,FU] z7,p [gY,gl,r,l,t,g3,dw,OA,wJ] w8,p [t,gY,l,dw,g3,r,OB,gl,wJ] [14,5,6,1,2,2,1,-1,2],p [g3,gl,t,dw,Gi,r,l,wJ,Gj] [2,-6,14,6,10,2,6,12,1],p [g3,gl,t,dw,r,wJ,R2,l,R3] [2,-6,14,6,2,12,10,6,1],p [r,iU,f4,oA,g9,h0,oB] [3,2,2,1,3,1,1],p [r,oA,f4,g9,iU,h0,oB] [3,1,2,3,2,1,1],p [gY,gl,r,l,t,g3,dw,Rq,Gz] w8,p [t,dw,l,Rr,r,gY,g3,gl,Gz] z7,p [gY,gl,r,l,t,g3,dw,Ry,AQ] w8,p [t,dw,l,Rz,r,gY,g3,gl,AQ] z7,p [r,t,l,dw,gl,g3,AQ,RA,GR] [2,14,6,6,-6,2,12,10,1],p [r,f4,h0,g9,iU,oA,oB] [3,2,1,3,2,1,1],p [r,th,GU,ti,x2,d2,AV,AW] [12,12,12,4,8,8,4,-3],p [iU,oA,f4,r,h0,g9,oB] [2,1,2,3,1,3,1],p [ti,d2,GU,th,x2,r,AV,AW] [4,8,12,12,8,12,4,-3],p [gY,gl,r,l,t,g3,dw,S0,I4] w8,p [t,dw,l,S1,r,gY,g3,gl,I4] z7,p [fT,ti,x2,hL,B6,Ic,th,AW] [4,12,24,28,4,36,36,-9],p [r,f4,h0,iU,oB,oA,g9] [3,2,1,2,1,1,3],p [r,iU,oA,f4,h0,g9,oB] [3,2,1,2,1,3,1],p [r,h0,f4,oA,g9,iU,oB] [3,1,2,1,3,2,1],p [iU,r,oA,f4,g9,h0,oB] [2,3,1,2,3,1,1],p [tq,gl,r,t,gY,dw,hL,g3,SW] [2,-1,2,8,5,1,6,2,-2],p [hL,gY,r,t,gl,dw,tq,g3,Iw] [6,5,2,8,-1,1,2,2,-2],p [hL,gl,gY,r,t,dw,tq,g3,Ix] [6,-1,5,2,8,1,2,2,2],p [l,gY,dw,t,gl,r,tq,g3,Iw] Nw,p [gl,l,gY,dw,t,r,tq,g3,Ix] Nx,p [ti,fT,B6,x2,xp,Ic,th,IA] Ny,p [l,gY,dw,t,gl,r,IP,g3,US] Nw,p [gl,l,gY,dw,t,r,IP,g3,UT] Nx]
@[reducible] def c2:List FQ.C:=[p [d4,aJ,y,D,d,h,g,l,i,b,aI,f,h1,aK] [1,h8,dU,yC,aH,bT,fx,yA,iJ,aP,h9,aA,aE,aw],p [d4,y,q,g,aI,d,h,aJ,b,w,dq,fC,j,fD] [1,bT,iJ,fx,h9,aH,bT,h8,aP,aw,aA,aE,Dh,K7],p [d4,y,g,aI,d,h,aJ,q,b,w,dq,fC,j,fD] [1,bT,fx,h9,aH,bT,h8,iJ,aP,aw,aA,aE,Dh,K7],p [bx,g0,g1,j,i,g,d,h,l,b,f,f5,wX,aK] [1,0x97a5bd6412b9e30,0xf2bd7c56548f2f0,dU,0x12aaea86ab707540,rb,aH,0xf75a4eb3c2fba10,0x314c67374ce92240,aP,aw,aA,aE,0xfedd29f6dbf377e],p [bx,g,jJ,j,i,l,d,h,g1,b,f,f5,dY,aK] [1,fx,0xca3251dac3a284,dU,rc,h9,aH,bT,h8,aP,aw,aA,aE,yz],p [bx,g,o,j,wY,gB,h,aL,i,b,f,B,dY,wZ] [1,fx,h9,0x23ca6a4a12a05921,0xd5f2ee2f2b559df,qa,bT,aH,iJ,aP,aw,aA,aE,xz],p [bx,jK,o,j,wY,gB,h,aL,i,b,f,f5,dY,GF] [1,aX,lc,0x428a8f639d735121,0x738c1110a24c1df,qa,aX,aH,lc,aP,aw,aA,aE,yt],p [bx,an,q,j,K,bW,h,bn,b,f,aL,oF,jO] [1,iI,lc,sG,rb,qa,aX,aX,aP,aw,aH,aA,aE],p [bx,dI,K,j,ae,bW,h,ai,l,f,aL,oF,jL,ij,jO] [1,aX,rb,dU,aP,qa,aX,rd,rd,aw,aH,aA,iI,lc,aE],p [bx,iV,o,i,j,bW,h,g,b,f,aL,oF,K,jO] [1,h8,h9,iJ,0x1ed4f82034fe3600,qa,bT,fx,aP,aw,aH,aA,iq,aE],p [bx,j,l,AS,i,bW,h,aL,b,f,f5,jN,g,s3] [1,dU,h9,h8,iJ,qa,bT,aH,aP,aw,aA,aE,fx,xz],p [bB,D,fA,y,ha,l,d,h,i,b,w,f,B,jG] [1,Ja,ah,fO,r9,fO,aq,ah,hD,ap,ak,am,ao,ah],p [bB,g,aI,y,D,d,h,i,aJ,x,V,w,f,B,a7] [1,fo,yn,yn,JF,aq,d1,d1,d1,ap,0xb5caa974600,ak,am,ao,jz],p [bB,aJ,y,D,b,d,h,hb,i,x,g,w,f,B,aI] [7,JU,yp,JX,Jz,JS,JT,JC,JV,JI,r9,JJ,Jr,Jp,yp],p [bB,aJ,y,D,d,h,l,i,b,w,f,B,g,aI] [1,iH,fO,JK,aq,d1,jz,hY,ap,ak,am,ao,fo,i0],p [bB,aJ,y,D,d,h,i,F,aa,b,w,f,B,aI] [1,fK,hY,Jw,aq,ah,tO,fK,ah,ap,ak,am,ao,hY],p [bB,D,fA,y,ha,l,d,h,i,b,f,hN,jG,bc] [1,Ja,ah,fO,r9,fO,aq,ah,hD,ap,am,ao,ah,ak],p [bB,g,aI,y,D,d,h,i,aJ,x,V,a7,f,hN,bc] [1,fo,yn,yn,JF,aq,d1,d1,d1,ap,0xb5caa974600,jz,am,ao,ak],p [bB,aJ,y,D,b,d,h,hb,i,x,g,aI,f,hN,bc] [7,JU,yp,JX,Jz,JS,JT,JC,JV,JI,r9,yp,Jr,Jp,JJ],p [bB,aJ,y,D,d,h,l,i,b,aI,f,hN,g,bc] [1,iH,fO,JK,aq,d1,jz,hY,ap,i0,am,ao,fo,ak],p [bB,aJ,y,D,d,h,i,F,aa,b,aI,f,hN,bc] [1,fK,hY,Jw,aq,ah,tO,fK,ah,ap,hY,am,ao,ak],p [bB,y,q,g,aI,d,h,aJ,b,w,gP,hO,j,hP] [1,d1,hY,fo,i0,aq,d1,iH,ap,ak,am,ao,iH,D9],p [bB,y,g,aI,d,h,aJ,q,b,w,gP,hO,j,hP] [1,d1,fo,i0,aq,d1,iH,hY,ap,ak,am,ao,iH,D9],p [bB,j,q,g,aI,d,h,aJ,b,w,gP,hO,y,hP] [1,iH,hY,fo,i0,aq,d1,iH,ap,ak,am,ao,d1,D9],p [bX,g0,g1,j,i,g,d,h,l,b,f,hu,GZ,bc] [1,0x9874358f43024,0xf5bc5eb8641f4,hZ,5323335785286192,jy,aq,JA,0x31c61288f4e430,ap,ak,am,ao,4544880527651717],p [bX,g,jJ,j,i,l,d,h,g1,b,f,hu,oG,bc] [1,fo,0xcb459cbf0403,hZ,jz,i0,aq,d1,iH,ap,ak,am,ao,ym],p [bX,g,o,j,I0,gB,h,dP,i,b,f,B,oG,I1] [1,fo,i0,0x369a1302254c87,0xd5431f5df6b79,lX,d1,aq,hY,ap,ak,am,ao,xC],p [bX,jK,o,j,I0,gB,h,dP,i,b,f,hu,oG,RQ] [1,ah,hD,0x556b3d2e026087,0x72a5cb9e66779,lX,ah,aq,hD,ap,ak,am,ao,yf],p [bX,an,q,j,K,gQ,h,bn,b,f,dP,tk,s7] [1,fK,hD,5204560175351296,jy,lX,ah,ah,ap,ak,aq,am,ao],p [bX,dI,K,l,ae,gQ,h,ai,j,f,dP,tk,jL,ij,s7] [1,ah,jy,fO,ap,lX,ah,fO,hZ,ak,aq,am,fK,hD,ao],p [bX,iV,o,i,j,gQ,h,g,b,f,dP,tk,K,s7] [1,iH,i0,hY,0x31656899826600,lX,d1,fo,ap,ak,aq,am,jo,ao],p [bX,g,C,j,gQ,ae,q,dP,I5,l,f,hu,s6,h,B3] [1,fo,fK,Jy,lX,ap,hY,aq,iH,d1,ak,am,ao,d1,xC]]
@[reducible] def c3:List FQ.C:=[p [bm,D,fA,y,ha,l,d,h,i,x,b,w,f,B,jG] [1,-1100268,a9,gv,l8,gv,dm,a9,jw,fi,du,d8,dB,dC,a9],p [bm,g,aI,y,D,d,h,i,aJ,x,b,w,f,B,a7] [3,a9,xS,xS,2133180,fI,bH,bH,bH,18067234678,76568,dT,dR,dS,l7],p [bm,aJ,y,D,b,d,h,hb,i,x,g,w,f,B,aI] [7,3118048,xZ,6329340,554192,2012325,2667408,l7,3568688,42156505382,l8,965916,158879,160986,xZ],p [bm,aJ,y,D,d,h,aa,F,x,b,w,f,B,i,aI] [1,hV,oZ,206452,dm,a9,a9,hV,fi,du,d8,dB,dC,qQ,oZ],p [bm,aJ,y,D,d,h,i,F,aa,x,b,w,f,B,aI] [1,hV,oZ,206452,dm,a9,qQ,hV,a9,fi,du,d8,dB,dC,oZ],p [bm,D,fA,y,ha,l,d,h,i,x,b,f,hJ,jG,fr] [1,-1100268,a9,gv,l8,gv,dm,a9,jw,fi,du,dB,dC,a9,d8],p [bm,g,aI,y,D,d,h,i,aJ,x,b,a7,f,hJ,fr] [3,a9,xS,xS,2133180,fI,bH,bH,bH,18067234678,76568,l7,dR,dS,dT],p [bm,aJ,y,D,b,d,h,hb,i,x,g,aI,f,hJ,fr] [7,3118048,xZ,6329340,554192,2012325,2667408,l7,3568688,42156505382,l8,xZ,158879,160986,965916],p [bm,aJ,y,D,d,h,aa,F,x,b,aI,f,hJ,i,fr] [1,hV,oZ,206452,dm,a9,a9,hV,fi,du,oZ,dB,dC,qQ,d8],p [bm,aJ,y,D,d,h,i,F,aa,x,b,aI,f,hJ,fr] [1,hV,oZ,206452,dm,a9,qQ,hV,a9,fi,du,oZ,dB,dC,d8],p [bm,y,j,aI,d,h,aJ,g,x,b,w,gk,hc,q,hd] [3,bH,iE,tE,fI,bH,iE,a9,fN,fH,dT,dR,dS,r2,758615],p [bm,g,y,aI,d,h,aJ,j,x,b,w,gk,hc,q,hd] [3,a9,bH,tE,fI,bH,iE,iE,fN,fH,dT,dR,dS,r2,758615],p [bm,j,g,aI,d,aJ,q,h,x,b,w,gk,hc,y,hd] [3,iE,a9,tE,fI,iE,r2,bH,fN,fH,dT,dR,dS,bH,758615],p [bm,j,g,aJ,aI,d,h,q,x,b,w,gk,hc,y,hd] [3,iE,a9,iE,tE,fI,bH,r2,fN,fH,dT,dR,dS,bH,758615],p [dn,g0,g1,o,i,g,d,h,l,x,b,f,ie,FN,fr] [1,281924,458756,296528,526112,tv,dm,496492,1184832,fi,du,d8,dB,dC,481754],p [dn,g,jJ,o,i,l,d,h,g1,x,b,f,ie,iM,fr] [3,a9,70481,lR,l7,tC,fI,bH,iE,fN,fH,dT,dR,dS,xQ],p [dn,g,o,j,FO,gB,h,hK,i,x,b,f,B,iM,FP] [3,a9,tE,1213457,1213343,444849,bH,fI,r2,fN,fH,dT,dR,dS,-70481],p [dn,jK,o,j,FO,gB,h,hK,i,x,b,f,ie,iM,NY] [1,a9,jw,1410779,203189,148283,a9,dm,jw,fi,du,d8,dB,dC,124123],p [dn,h,K,an,i,o,lp,fB,g,x,b,f,hK,O5,O6] [3,bH,jT,lR,571616,xP,444849,tz,a9,fN,fH,dT,fI,dR,dS],p [dn,On,o,lp,hK,h,x,i,l,b,f,ie,wz,g,FX] [3,iE,2547776,444849,fI,bH,fN,r2,tz,fH,dT,dR,dS,a9,-70481],p [dy,D,aa,a7,d,x,V,w,f,B,fc] [1,Jf,ac,fm,b0,b2,fm,b7,b6,be,b5],p [bp,D,fA,y,ha,l,d,h,i,b,w,f,B,jG] [1,-92660,a6,gg,j6,gg,d7,a6,hT,d6,bY,dd,ds,a6],p [bp,g,aI,y,D,d,h,i,aJ,x,b,w,f,B,a7] [3,a6,201728,201728,175908,fu,bd,bd,bd,hk,1760,dE,dA,dz,hk],p [bp,aJ,y,D,b,d,h,hb,i,x,g,w,f,B,aI] [7,jv,580160,551188,43200,176750,219712,hk,313536,70368,j6,84840,14581,14140,580160],p [bp,aJ,y,D,d,h,l,i,b,w,f,B,g,aI] [3,gh,248640,269732,fu,bd,hk,l3,f8,dE,dA,dz,a6,hU],p [bp,aJ,y,D,d,h,i,F,aa,b,w,f,B,aI] [1,hj,64896,22668,d7,a6,oO,hj,a6,d6,bY,dd,ds,64896],p [bp,D,fA,y,ha,l,d,h,i,b,f,fU,jG,ar] [1,-92660,a6,gg,j6,gg,d7,a6,hT,d6,dd,ds,a6,bY],p [bp,g,aI,y,D,d,h,i,aJ,x,b,a7,f,fU,ar] [3,a6,201728,201728,175908,fu,bd,bd,bd,hk,1760,hk,dA,dz,dE],p [bp,aJ,y,D,b,d,h,hb,i,x,g,aI,f,fU,ar] [7,jv,580160,551188,43200,176750,219712,hk,313536,70368,j6,580160,14581,14140,84840],p [bp,aJ,y,D,d,h,l,i,b,aI,f,fU,g,ar] [3,gh,248640,269732,fu,bd,hk,l3,f8,hU,dA,dz,a6,dE],p [bp,aJ,y,D,d,h,i,F,aa,b,aI,f,fU,ar] [1,hj,64896,22668,d7,a6,oO,hj,a6,d6,64896,dd,ds,bY],p [bp,y,i,g,aI,d,h,aJ,q,b,w,aW,bq,br] [3,248640,gh,a6,hU,fu,bd,gh,hk,f8,dE,dA,dz,67433]]
@[reducible] def c4:List FQ.C:=[p [dV,t,zW,r,jH,qq,qr,NR] Nz,p [dV,iP,qr,r,qq,jH,t,Ao] [4,4,12,4,12,12,28,-1],p [qr,dV,t,iP,r,jH,qq,Ao] [12,4,28,4,4,12,12,-1],p [dV,t,iP,r,jH,qq,qr,Ao] Nz,p [jH,dV,t,qy,qr,r,qq,Rh] F9,p [l,Rk,t,oq,r,dV,Rl,fz] [2,1,7,1,1,1,-1,3],p [jH,dV,t,AX,qr,r,qq,RJ] F9,p [jH,dV,t,wW,qr,r,qq,Si] F9,p [fS,d2,qB,f4,I9,ho,Ia,da] [-5,1,-1,-1,2,1,3,3],p [C,r,oq,x8,t,Sq,dV,Sr] [12,4,12,4,28,12,4,-1],p [f4,Ik,hs,xj,i,fT,xk,j] [3,9,1,6,8,4,3,6],p [f4,Ik,xk,Bd,hs,xj,ho,i] [11,33,15,26,1,22,4,28],p [r,h0,f4,Bd,g9,iU] [3,1,2,1,3,2],p [r,Bd,f4,g9,iU,h0] [3,1,2,3,2,1],p [Ip,i,xj,g9,xk,Iq,f4] [2,3,2,1,1,3,1],p [Ip,f4,g9,xk,xj,i,Iq] [2,1,1,1,2,3,3],p [SI,d2,SJ,SK,SL,AV,r,SM] [2,4,2,8,10,6,10,5],p [SP,qB,fS,f4,ho,GB,d2,da] z8,p [h0,fT,hs,IE,da,IF,IG,f4] NA,p [hs,f4,da,IF,IE,fT,IG,h0] NB,p [fS,d2,qB,Ia,da,f4,I9,ho] NC,p [Un,qB,fS,f4,ho,Uo,d2,da] z8,p [Uz,qB,fS,f4,ho,UA,d2,da] z8,p [h0,fT,hs,IT,da,IU,IV,f4] NA,p [hs,f4,da,IU,IT,fT,IV,h0] NB,p [xu,hs,h0,da,f4,F,ho,IX] [-34,12,7,80,-3,24,3,51],p [xu,f4,iU,r,Bu,h0,d2,g9] [-2,3,3,6,3,2,1,5],p [xu,g9,h0,f4,d2,iU,r,Bu] [-2,5,2,3,1,3,6,3],p [fS,d2,qB,IZ,da,f4,Vj,ho] NC,p [xu,qB,fS,f4,ho,Vk,d2,da] z8]
@[reducible] def c5:List FQ.C:=[p [on,oo,op,NS,NT] sT,p [on,oo,op,wE,wF] sT,p [Ah,G7,im,G8,t7,Ai] [4,8,-4,4,8,1],p [oo,op,wE,on,wF] [4,4,4,-4,1],p [Ah,G7,G8,t7,im,Ai] [4,8,4,8,-4,1],p [on,op,wE,oo,wF] sT,p [op,wE,oo,on,wF] [4,4,4,-4,1],p [jh,OV,ji,Gv,t7,OW] [2,6,-6,1,12,10],p [jh,im,ji,t7,oz,Gv] [2,-1,-1,2,5,1],p [t7,im,Rd,fR,Re,Ai] [8,-4,4,4,8,1],p [on,oo,op,Ri,Rj] sT,p [on,oo,op,GB,Rv] sT,p [ji,im,RB,GS,jh,RC] [-6,-6,10,12,2,1],p [on,oo,op,RK,RL] sT,p [fR,Sl,Sm,Sn,GS,So] [2,4,-1,1,2,1],p [fS,d2,jQ,If,xf] z9,p [d2,jQ,If,xg,fS] [2,2,1,2,-2],p [fS,d2,jQ,Bh,xf] z9,p [d2,jQ,fS,Bh,xg] za,p [d2,fS,jQ,Bh,Is] [2,-2,2,1,2],p [im,ji,oz,Bk,jh,Uk] ND,p [ji,oz,im,Bk,jh,Ul] NE,p [im,ji,oz,Bk,jh,Um] [-1,-1,5,2,2,2],p [fS,d2,jQ,II,xf] z9,p [d2,jQ,fS,II,xg] za,p [hL,Ah,UE,UF,os,UG] [3,3,1,6,5,-4],p [fS,d2,jQ,Bq,xf] z9,p [d2,jQ,fS,Bq,xg] za,p [d2,jQ,fS,Bq,Is] za,p [im,xv,jh,ji,Vc,IY] [-3,1,1,-3,5,6],p [Vd,im,jh,ji,oz,IY] [2,-1,2,-1,5,2],p [im,ji,oz,xv,jh,Vg] ND]
@[reducible] def c6:List FQ.C:=[p [bp,y,g,aI,d,h,aJ,j,b,w,aW,bq,q,br] [3,bd,a6,hU,fu,bd,gh,gh,f8,dE,dA,dz,l3,67433],p [bp,j,q,g,aI,d,h,aJ,b,w,aW,bq,y,br] [3,gh,l3,a6,hU,fu,bd,gh,f8,dE,dA,dz,bd,67433],p [db,g0,g1,j,i,g,d,h,l,b,f,bw,rT,ar] [1,25820,40652,hj,50064,8204,d7,42228,132944,d6,bY,dd,ds,42672],p [db,g,jJ,j,i,l,d,h,g1,b,f,bw,bs,ar] [3,a6,6455,hC,hk,hU,fu,bd,gh,f8,dE,dA,dz,179656],p [db,g,o,j,rU,gB,h,b8,i,b,f,B,bs,rV] [3,a6,hU,285266,107630,40146,bd,fu,l3,f8,dE,dA,dz,-6455],p [db,jK,o,j,rU,gB,h,b8,i,b,f,bw,bs,Az] [1,a6,hT,179142,19066,13382,a6,d7,hT,d6,bY,dd,ds,10557],p [db,an,q,K,dK,h,bn,b,f,b8,qz,oC] [1,hj,hT,8204,13382,a6,a6,d6,bY,d7,dd,ds],p [db,dI,K,j,ae,dK,h,ai,l,f,b8,qz,jL,ij,oC] [1,a6,8204,hj,d6,13382,a6,gg,gg,bY,d7,dd,hj,hT,ds],p [db,iV,o,i,j,dK,h,g,b,f,b8,qz,K,oC] [3,gh,hU,l3,245120,40146,bd,a6,f8,dE,fu,dA,hQ,dz],p [gp,q,g,aI,d,r,aJ,b,w,dq,fC,j,fD] [3,g7,aD,g7,gw,aD,dv,fh,fg,fa,fe,y6,BK],p [gp,g,aI,d,r,aJ,q,b,w,dq,fC,j,fD] [3,aD,g7,gw,aD,dv,g7,fh,fg,fa,fe,y6,BK],p [gp,j,q,g,aI,d,r,aJ,b,w,dq,fC,fD] [3,y6,g7,aD,g7,gw,aD,dv,fh,fg,fa,fe,BK],p [bt,g0,g1,j,i,g,d,r,l,b,f,f5,wX,aK] [1,161397388,BI,sy,583322396,tG,fJ,tG,843850016,ff,f0,fw,fv,273412512],p [bt,g,jJ,j,i,l,d,r,g1,b,f,f5,dY,aK] [3,aD,40349347,hW,dv,g7,gw,aD,dv,fh,fg,fa,fe,y5],p [bt,g,o,j,wY,gB,r,aL,i,b,f,B,dY,wZ] [3,aD,g7,1843814974,683235514,y2,aD,gw,g7,fh,fg,fa,fe,xD],p [bt,jK,o,j,wY,gB,aL,i,b,f,f5,dY,GF] [1,aD,iF,1131426218,124380926,86581578,fJ,BM,ff,f0,fw,fv,tH],p [bt,an,q,K,bW,g0,I8,b,f,aL,oF,jO] [1,sy,iF,44096796,86581578,293687776,2734160,ff,f0,fJ,fw,fv],p [bt,iV,o,i,j,bW,r,g,b,f,aL,oF,K,jO] [3,dv,g7,g7,1584070240,y2,aD,aD,fh,fg,gw,fa,lE,fe],p [bt,aL,qx,Sk,j,bW,AR,q,b,f,f5,jN,s3] [1,fJ,aD,aD,sy,86581578,gJ,iF,ff,f0,fw,fv,tF],p [bt,j,AS,bW,r,q,aL,b,f,f5,jN,g,s3] [3,hW,dv,y2,aD,g7,gw,fh,fg,fa,fe,aD,xD],p [bt,i,l,j,bW,hr,aL,aB,b,f,f5,dY,GV] [3,y3,y3,BL,y4,tG,gw,682452628,fh,fg,fa,fe,195395715],p [bt,GW,l,b,i,bW,j,aL,aB,hr,f,f5,dY] [3,195395715,y3,fh,y3,y4,BL,gw,682452628,tG,fg,fa,fe],p [gq,y,i,g,aI,d,r,aJ,q,b,w,aW,bq,br] [1,gu,gu,fF,l4,dl,fF,j4,qN,dj,di,df,de,47312],p [gq,g,aI,d,r,aJ,j,b,w,aW,bq,q,br] [1,fF,l4,dl,fF,j4,gu,dj,di,df,de,l4,47312],p [gq,j,q,g,aI,d,r,aJ,b,w,aW,bq,br] [1,gu,l4,fF,l4,dl,fF,j4,dj,di,df,de,47312],p [bC,g0,g1,o,i,g,d,r,l,b,f,bw,rT,ar] [1,52032,85952,gu,190016,16960,dl,16960,104064,dj,di,df,de,90150],p [bC,g,jJ,o,i,l,d,r,g1,b,f,bw,bs,ar] [1,fF,4336,gu,j4,qN,dl,fF,j4,dj,di,df,de,124838],p [bC,g,o,rU,gB,r,b8,i,d,b,f,B,bs,rV] [1,fF,l4,qN,68608,fF,13146,l4,39329,dj,di,df,de,-4336],p [bC,jK,o,j,rU,gB,b8,i,b,f,bw,bs,Az] [1,dt,l6,132191,39713,29279,dl,446720,dj,di,df,de,21488],p [bC,g0,K,r,an,o,dK,i,g,b,f,b8,qz,oC] [5,205824,-18112,dt,447872,1307392,146395,1307392,dt,ju,j5,l5,jq,jp],p [bC,hI,q,dK,r,b8,x8,g,b,f,bw,hM,oD] [1,gu,l4,29279,fF,dl,j4,fF,dj,di,df,de,-4336],p [bC,F,i,x8,Ss,dK,q,b8,b,f,bw,hM,oD] [1,gu,dt,fX,dt,29279,l6,dl,dj,di,df,de,4240]]
@[reducible] def c7:List FQ.C:=[p [O9,Oa] [1,1],p [Ox,Oy] [1,1],p [Ag,hL] [1,1],p [hL,Ag] [1,1],p [Ro,Rp] [1,1],p [Rw,Rx] [1,1],p [RY,RZ] [1,1],p [Be,SG] [1,1]]
@[reducible] def c8:List FQ.C:=[p [bV,fA,D,j,q,d,h,bZ,y,hp,b,w,f,B,aa,fM] [1,aj,-404,gc,416,bu,U,aj,aj,aj,h5,48,19,8,aj,dZ],p [bV,D,fA,y,ha,l,d,h,bZ,i,ai,b,w,f,B,jG] [1,-564,U,dZ,gs,gc,bu,U,aj,576,U,64,48,19,8,aj],p [bV,g,aI,y,D,d,h,i,aJ,bZ,b,w,f,B,gN,a7] [1,72,392,288,292,bu,248,dc,248,104,64,48,19,8,56,aj],p [bV,aJ,y,D,b,d,h,hb,i,bZ,g,w,f,B,a7,aI] [5,1632,2112,2524,U,500,1184,dZ,1280,hA,416,240,95,40,gc,2912],p [bV,aJ,y,D,d,h,bZ,l,i,hp,b,w,f,B,g,aI] [3,oJ,ir,2116,ft,hA,dL,704,lF,dL,672,dc,57,24,aj,lG],p [bV,aJ,y,D,bZ,d,h,g,l,i,hp,b,w,f,B,aI] [3,oJ,ir,2116,dL,ft,hA,aj,704,lF,dL,672,dc,57,24,lG],p [bV,g,D,bZ,d,h,t,a7,jc,hb,ae,f,ih,y,a0] [3,U,-92,dL,ft,gd,1120,704,752,dL,944,57,24,gd,dc],p [bV,y,D,an,a7,d,h,g,t,b3,f,ih,gN,a0] [3,gd,-92,h5,dL,ft,gd,U,f6,f6,57,24,dL,dc],p [bV,l,an,d,g,t,D,dI,b,fz,f,ih,gN,a0] [1,f7,dZ,bu,U,ir,-244,U,64,f7,19,8,aj,48],p [bV,D,q,a7,d,h,gK,bn,x,an,f,ih,gN,a0] [1,76,dZ,h5,bu,U,U,U,64,h5,19,8,aj,48],p [bV,fA,D,j,q,d,h,bZ,y,hp,b,fM,f,ih,aa,a0] [1,aj,-404,gc,416,bu,U,aj,aj,aj,h5,dZ,19,8,aj,48],p [bV,D,fA,y,ha,l,d,h,bZ,i,ai,b,f,ih,jG,a0] [1,-564,U,dZ,gs,gc,bu,U,aj,576,U,64,19,8,aj,48],p [bV,g,aI,y,D,d,h,i,aJ,bZ,b,a7,f,ih,gN,a0] [1,72,392,288,292,bu,248,dc,248,104,64,aj,19,8,56,48],p [bV,aJ,y,D,b,d,h,hb,i,bZ,g,aI,f,ih,a7,a0] [5,1632,2112,2524,U,500,1184,dZ,1280,hA,416,2912,95,40,gc,240],p [bV,aJ,y,D,d,h,bZ,l,i,hp,b,aI,f,ih,g,a0] [3,oJ,ir,2116,ft,hA,dL,704,lF,dL,672,lG,57,24,aj,dc],p [bV,aJ,y,D,bZ,d,h,g,l,i,hp,b,aI,f,ih,a0] [3,oJ,ir,2116,dL,ft,hA,aj,704,lF,dL,672,lG,57,24,dc],p [bV,l,aa,t,d,h,a7,C,b,w,af,ii,gN,ot] [1,U,U,U,bu,U,gc,64,64,48,19,8,aj,-61],p [bV,A3,y,bZ,ae,d,h,t,F,ij,w,af,ii,a7,ot] [1,aj,U,aj,64,bu,U,U,U,dZ,48,19,8,dZ,-61],p [bV,a0,l,aa,t,d,h,bZ,a7,A3,b,af,ih,gN,ot] [1,48,U,288,U,bu,U,16,aj,16,64,19,8,dc,-61],p [bV,d3,y,A3,b,d,h,aa,l,bZ,a7,gN,w,af,ih,A4] [1,aj,aj,16,64,bu,U,gc,aj,16,aj,dc,48,19,8,61],p [bV,y,g,dJ,q,d,h,b3,C,w,af,ii,gN,aF] [3,gd,U,704,gs,ft,gd,f6,f7,dc,57,24,dL,-23],p [bV,fz,g,dJ,d,t,l,dI,b,w,af,ii,gN,aF] [1,f7,U,dZ,bu,ir,f7,U,64,48,19,8,aj,-61],p [bV,lr,dJ,q,d,h,bn,C,b,w,af,ii,gN,aF] [1,U,dZ,896,bu,U,U,U,64,48,19,8,aj,19],p [bV,bZ,j,iP,fA,d,h,q,C,b,w,af,ii,ib,aF] [1,U,dZ,gs,U,bu,U,896,U,64,48,19,8,aj,-141],p [bV,y,g,q,dJ,qm,d,h,C,b,w,af,ii,aF] [3,gd,U,gs,704,dL,ft,gd,f7,f6,dc,57,24,-23],p [bV,y,j,aI,bZ,d,h,aJ,g,C,b,w,af,ii,q,aF] [3,U,1024,lG,dL,ft,hA,oJ,aj,f7,f6,dc,57,24,lF,529],p [bV,g,y,aI,bZ,d,h,aJ,j,C,b,w,af,ii,q,aF] [3,aj,U,lG,dL,ft,hA,oJ,1024,f7,f6,dc,57,24,lF,529],p [bV,j,g,y,aI,bZ,d,h,aJ,C,b,w,af,ii,q,aF] [3,1024,aj,U,lG,dL,ft,hA,oJ,f7,f6,dc,57,24,lF,529],p [bV,ae,Ou,bZ,dJ,d,h,ik,q,y,w,af,ii,b1,aF] [1,64,aj,aj,gc,bu,U,U,576,U,48,19,8,dZ,19],p [bV,dw,g,y,d,h,ai,aS,b,w,af,ii,gN,aF] [1,352,h5,dZ,bu,96,U,-768,64,48,19,8,aj,51],p [bV,b,t4,d,h,gA,aS,ai,w,af,ii,gN,aF] [1,64,dZ,bu,U,U,576,U,48,19,8,aj,-61],p [bV,a0,bZ,dW,gL,y,d,h,hb,dI,b,af,ih,gN,aF] [1,48,64,f6,gc,dZ,bu,U,64,gc,64,19,8,96,51]]
@[reducible] def c9:List FQ.C:=[p [aO,d3,y,An,b,d,h,aa,l,aY,a7,aM,w,af,d0,aN,A4] [1,a5,a5,3912,av,aG,M,3056,a5,3912,oN,6968,au,az,ay,ax,3850],p [aO,g,dI,dJ,t,d,aF,b3,l,fz,w,af,a2,dp,aM] [1,M,aC,dD,lO,aG,hh,av,hl,hl,au,az,ay,ax,a5],p [aO,bn,lr,dJ,q,d,h,b3,C,w,af,a2,dp,aM,aF] [1,M,M,dD,f9,aG,M,av,aC,au,az,ay,ax,a5,j1],p [aO,C,gz,iP,bn,d,h,b3,q,aM,w,af,a2,dp,aF] [1,aC,dD,h6,M,aG,M,av,f9,a5,au,az,ay,ax,j1],p [aO,j,C,q,d,h,b3,dJ,ic,w,af,a2,dp,aM,aF] [1,M,aC,f9,aG,M,av,h6,M,au,az,ay,ax,a5,j1],p [aO,fz,g,dJ,d,t,l,dI,b,w,af,a2,dp,aM,aF] [1,hl,M,dD,aG,lO,hl,aC,av,au,az,ay,ax,a5,hh],p [aO,lr,dJ,q,d,h,bn,C,b,w,af,a2,dp,aM,aF] [1,M,dD,f9,aG,M,M,aC,av,au,az,ay,ax,a5,j1],p [aO,aY,j,iP,ox,d,h,q,C,b,w,af,a2,dp,t6,aF] [1,M,dD,fG,M,aG,M,f9,aC,av,au,az,ay,ax,a5,-9290],p [aO,y,g,q,dJ,ow,d,h,C,b,w,af,a2,dp,aF] [3,fW,M,21504,fV,bS,dg,fW,gF,bG,bE,bF,bz,bD,-670],p [aO,y,j,gn,aY,d,h,go,g,C,b,w,af,a2,dp,q,aF] [3,M,sr,l2,bS,dg,dQ,g6,a5,gF,bG,bE,bF,bz,bD,hB,sp],p [aO,g,y,gn,aY,d,h,go,j,C,b,w,af,a2,dp,q,aF] [3,a5,M,l2,bS,dg,dQ,g6,sr,gF,bG,bE,bF,bz,bD,hB,sp],p [aO,j,g,y,gn,aY,d,h,go,C,b,w,af,a2,dp,q,aF] [3,sr,a5,M,l2,bS,dg,dQ,g6,gF,bG,bE,bF,bz,bD,hB,sp],p [aO,ae,aY,dJ,d,h,ik,y,a3,q,w,af,a2,dp,ij,aF] [1,av,a5,h6,aG,M,M,M,a5,18048,au,az,ay,ax,7296,j1],p [aO,dw,g,y,d,h,ai,aS,b,w,af,a2,dp,aM,aF] [1,qI,sl,dD,aG,9088,aC,-48160,av,au,az,ay,ax,a5,2486],p [aO,b,t4,d,h,gA,aS,ai,w,af,a2,dp,aM,aF] [1,av,dD,aG,M,M,so,aC,au,az,ay,ax,a5,hh],p [aO,a0,g,dI,dJ,t,d,aF,b3,l,fz,af,d0,aN,aM] [1,au,M,aC,dD,lO,aG,hh,av,hl,hl,az,ay,ax,a5],p [aO,a0,lr,dJ,q,d,h,b3,C,bn,af,d0,aN,aM,aF] [1,au,M,dD,f9,aG,M,av,aC,M,az,ay,ax,a5,j1],p [aO,a0,gz,iP,bn,d,h,b3,q,aM,C,af,d0,aN,aF] [1,au,dD,h6,M,aG,M,av,f9,a5,aC,az,ay,ax,j1],p [aO,a0,j,C,q,d,h,b3,dJ,ic,af,d0,aN,aM,aF] [1,au,M,aC,f9,aG,M,av,h6,M,az,ay,ax,a5,j1],p [aO,a0,g,dJ,d,t,l,dI,b,fz,af,d0,aN,aM,aF] [1,au,M,dD,aG,lO,hl,aC,av,hl,az,ay,ax,a5,hh],p [aO,a0,lr,dJ,q,d,h,bn,C,b,af,d0,aN,aM,aF] [1,au,M,dD,f9,aG,M,M,aC,av,az,ay,ax,a5,j1],p [aO,a0,j,iP,ox,d,h,q,C,b,aY,af,d0,aN,t6,aF] [1,au,dD,fG,M,aG,M,f9,aC,av,M,az,ay,ax,a5,-9290],p [aO,a0,g,q,dJ,ow,d,h,C,b,y,af,d0,aN,aF] [3,bE,M,21504,fV,bS,dg,fW,gF,bG,fW,bF,bz,bD,-670],p [aO,a0,j,gn,aY,d,h,go,g,C,b,y,af,d0,aN,q,aF] [3,bE,sr,l2,bS,dg,dQ,g6,a5,gF,bG,M,bF,bz,bD,hB,sp],p [aO,a0,g,y,gn,aY,d,h,go,j,C,b,af,d0,aN,q,aF] [3,bE,a5,M,l2,bS,dg,dQ,g6,sr,gF,bG,bF,bz,bD,hB,sp],p [aO,a0,g,y,gn,aY,d,h,go,C,b,j,af,d0,aN,q,aF] [3,bE,a5,M,l2,bS,dg,dQ,g6,gF,bG,sr,bF,bz,bD,hB,sp],p [aO,a0,aY,dJ,d,h,ik,y,a3,q,ae,af,d0,aN,ij,aF] [1,au,a5,h6,aG,M,M,M,a5,18048,av,az,ay,ax,7296,j1],p [aO,a0,g,y,d,h,ai,aS,b,dw,af,d0,aN,aM,aF] [1,au,sl,dD,aG,9088,aC,-48160,av,qI,az,ay,ax,a5,2486],p [aO,a0,b,t4,d,h,gA,aS,ai,af,d0,aN,aM,aF] [1,au,av,dD,aG,M,M,so,aC,az,ay,ax,a5,hh],p [aO,a3,y,gL,aY,d,h,dW,dI,b,w,af,d0,wG,aM,A7] [7,27456,177408,25088,27456,11886,152320,74976,77344,8848,7133,7924,5019,1057,48704,17402],p [db,K,l,g,aV,dx,d,h,j,a3,x,t,f,AA,hM,jM,ar] [5,55484,jv,j6,93696,36944,lP,l0,tx,54080,81120,25152,lL,26529,lH,lI,lN],p [db,K,l,g,aV,dx,d,h,j,a3,x,t,f,ar,AC,lz,rW] [5,55484,jv,j6,93696,36944,lP,l0,tx,54080,81120,25152,lL,lN,36944,lH,lI]]
@[reducible] def c10:List FQ.C:=[p [dy,j,gn,d,r,go,g,b,w,af,a2,dp,q,aF] [3,sF,gj,gi,ac,gx,ac,dM,f1,fk,fl,fj,gj,sD],p [dy,gn,j,g,d,r,go,b,w,af,a2,dp,q,aF] [3,gj,sF,ac,gi,ac,gx,dM,f1,fk,fl,fj,gj,sD],p [dy,j,g,y,gn,d,r,go,b,w,af,a2,dp,i,aF] [3,307691193801568,ac,gj,gj,gi,ac,gx,dM,f1,fk,fl,fj,gj,sD],p [dy,a0,j,gn,d,r,go,g,b,af,d0,aN,q,aF] [3,f1,sF,gj,gi,ac,gx,ac,dM,fk,fl,fj,gj,sD],p [dy,a0,gn,j,g,d,r,go,b,af,d0,aN,q,aF] [3,f1,gj,sF,ac,gi,ac,gx,dM,fk,fl,fj,gj,sD],p [dy,a0,g,y,gn,d,r,go,b,j,af,d0,aN,i,aF] [3,f1,ac,gj,gj,gi,ac,gx,dM,307691193801568,fk,fl,fj,gj,sD],p [ba,g0,g1,o,i,g,d,r,l,b,f,a2,ab,wL,a0] [1,317907088351492,779232696062516,j7,0x506fa4631143c,387913698939604,b0,387913698939604,0x73e83f36aed90,b2,b7,b6,be,b5,872271269111292],p [ba,g,jJ,o,i,l,d,r,g1,b,f,a2,ab,bg,a0] [3,ac,79476772087873,h7,gx,q8,gi,ac,gx,dM,f1,fk,fl,fj,tQ],p [ba,g,g1,o,i,d,r,a0,l,b,f,B,ab,bg,ls] [3,ac,gx,h7,gx,gi,ac,tQ,q8,dM,f1,fk,fl,fj,qE],p [ba,jK,Gu,o,j,gB,r,a4,i,b,f,a2,ab,bg,A8] [1,865553061859400,0x8c1574be424e,0xb1e927c2e2888,0xa0551749ded5a,545342777950638,0x8c1574be424e,b0,0xe31c9c2f778d0,b2,b7,b6,be,b5,0xb2a4ff82d084],p [ba,i,g0,r,fB,o,ad,K,g,b,f,Ac,a4,Ab,Gf] [3,h7,BR,sE,Da,h7,r6,BC,sE,dM,f1,fl,gi,fk,fj],p [ba,r,g,b,a4,R4,ad,o,l,rJ,f,B,ab,bg,ls] [7,tS,tS,0x4dda8b05c5dd0,985959415441714,7966815529617120,0xd8fe791ec8bc2,0x3dc3103bdce20,0xf025382ae6120,gj,752161889888542,409711571126641,550378132794322,0x5bc2b894dea6,699755923974643],p [ba,b3,g,qx,r,a4,ad,l,t8,o,f,a2,ab,hq,je] [3,dM,ac,gj,ac,gi,r6,q8,gx,h7,f1,fk,fl,fj,qE],p [ba,wO,F,je,ad,r,q,b,f,a2,ab,hq,g,a4] [3,gx,yk,qE,r6,ac,gj,dM,f1,fk,fl,fj,ac,gi],p [ba,o,t,Rc,r,ad,g,a4,iS,b,f,a2,fc,gZ,g4] [1,Jq,0x6a5b9a379f2e0,Jq,Jm,545342777950638,Jm,b0,0x4fe36eb040840,b2,b7,b6,be,b5,-0x8e606abe0d83],p [ba,g4,g,rK,ad,r,q,a4,iR,b,f,a2,fc,gZ] [3,qE,ac,yk,r6,ac,gj,gi,h7,dM,f1,fk,fl,fj],p [ba,il,g,i,l,ad,r,o,a4,b,f,a2,fc,gZ,g4] [3,gx,ac,gj,0x7c7bf8ac02d00,r6,ac,yk,gi,dM,f1,fk,fl,fj,qE],p [ba,i,j,o,ad,a4,aB,b,f,a2,ab,bg,hr,Ak] [1,yh,935110901702976,yh,tM,b0,573040528464144,b2,b7,b6,be,b5,0xa5465752d9b0,BS],p [ba,Al,j,i,o,ad,a4,aB,b,f,a2,ab,bg,hr] [1,BS,935110901702976,yh,yh,tM,b0,573040528464144,b2,b7,b6,be,b5,0xa5465752d9b0],p [bx,jI,he,j,g,aV,d,h,l,a3,x,t,f,f5,wX,aK] [1,tT,Ds,dU,tW,yx,aH,o4,qc,yu,aP,yq,aw,aA,aE,qb],p [bx,g,GE,j,l,t,d,h,a3,he,x,V,f,f5,dY,aK] [1,tW,tT,dU,qc,o4,aH,o4,Ds,Ds,aP,0x14d088428f3cfc00,aw,aA,aE,qb],p [bx,g,K,l,i,bN,d,h,j,b,f,GH,jN,rZ,aK] [1,fx,iq,h9,rc,o5,aH,bT,dU,aP,aw,K8,aE,aA,yz],p [bx,g,K,l,i,bN,d,h,j,b,f,aK,GJ,s0,x0] [1,fx,iq,h9,rc,o5,aH,bT,dU,aP,aw,yz,o5,aE,aA],p [bx,g,K,l,i,GM,d,h,j,b,f,aK,bN,rZ,x1] [1,fx,iq,h9,rc,K8,aH,bT,dU,aP,aw,yz,o5,aA,aE],p [bx,g,K,j,q,bN,bW,h,l,b,f,aL,oF,tg,jO] [1,fx,iq,dU,rc,o5,qa,bT,rd,aP,aw,aH,aA,o5,aE],p [bx,g,K,l,bN,bW,h,i,j,b,f,aL,oF,tg,jO] [1,fx,iq,h9,o5,qa,bT,rc,dU,aP,aw,aH,aA,o5,aE],p [bx,g,K,l,i,bN,j,h,aL,b,f,jP,tg,rZ,s1] [1,fx,iq,h9,rc,o5,dU,bT,aH,aP,aw,aE,0x6e2ac016ecc4b38,aA,Dp],p [bx,dO,an,j,o,K,h,g,fB,b,f,g2,bA,jP,s1] [1,aA,fx,Kj,bT,iq,bT,fx,iI,aP,aw,JY,J6,aE,Dp],p [bx,dO,an,q,j,K,jP,h,bn,b,f,g2,aR,h2] [3,o3,re,0xb7c8ec23c8d40e00,0xf66b89769f7c00,K9,o2,yE,yE,o7,o6,aw,aH,J9],p [bx,dO,iV,o,i,j,jP,h,g,b,f,g2,K,aR,h2] [3,o3,0x36fde32671067700,0x6dfbc64ce20cee00,0x491533616ea95e00,0x5c7ee8609efaa200,o2,rf,aX,o7,o6,aw,-0x97a5bd6412b9e30,aH,J9],p [bx,dO,an,j,o,s2,K,h,g,fB,b,f,g2,jP,aL] [1,aA,fx,Kj,bT,Dp,iq,bT,fx,iI,aP,aw,JY,aE,0x54b4ad77754e142],p [bx,a3,g,x,dX,j,d,b,l,aK,O,f,B,dY,wZ] [1,Dk,Dj,Dm,o4,Do,aH,Dl,qc,qb,BA,aw,aA,aE,tT]]
@[reducible] def c11:List FQ.C:=[p [jl,D,h3,C,aa,d,dr,bh,ae] [1,Bx,DA,jB,yZ,bI,DA,sO,bM],p [jl,C,D,gK,aa,d,F,t,b,bh] [1,bU,Bx,i4,li,bI,i4,0x495b3e6bf92bb73bb1da090400,bM,bl],p [jl,xb,D,j,q,d,dr,i,C,b,aa,fM] [1,bl,-0x1ac626b054eb1bff3f816e283bc,yY,z3,bI,bl,bl,bU,bM,qd,jB],p [jl,dr,hf,j,D,d,q,i,C,b,aa,hg] [1,bl,jB,yY,DP,bI,z3,bl,bU,bM,qd,w2],p [jl,hf,j,D,q,d,dr,i,C,b,aa,hg] [1,jB,yY,DP,z3,bI,bl,bl,bU,bM,qd,w2],p [jl,hf,i,D,d,q,dr,j,C,b,aa,hg] [1,jB,bl,DP,bI,z3,bl,yY,bU,bM,qd,w2],p [jl,hf,i,D,dr,d,q,h3,j,C,b,hg] [1,jB,0x10a9d21085181afe7ed5af66168,0x27d234bf8fca8bb2ef9afac2760,bl,bI,w1,qd,yZ,bU,bM,0x3106c7f4dc6f28114d4c7724168],p [jl,dr,D,a7,ae,d,ai,h3,t,Bg] [1,bl,Bx,yZ,bM,bI,KL,Mu,KL,0x854e908428c0d7f3f6ad7b30b4],p [jl,D,l,y,ha,d,i,ai,b,bh,h4] [1,0x31c500e65a95123d02aa6631f8,0xde9d3208ea8bc6427ba7444728,yZ,0x3dd97ae795d9907395f411a400,bI,od,bU,bM,bl,Mo],p [jl,dr,h3,a7,d,aa,bh,b,SQ] [1,KX,KX,sM,bI,0xf0c27095d2a2176c77aec11b94,0xfdafc8cf1211e3aa3284dbbe7e,bM,fy],p [jl,j,y,g,d,r,i,dW,dI,b,bh,SR] [1,0xba52b4ef1a5f23ee83984a9e50,Mg,i4,bI,i4,Mg,0x9541f39cf1600f06c9cd3b4328,bU,bM,bl,DD],p [jm,C,D,aa,d,h3,dr,bh,ae] [1,yS,J3,o8,dN,bk,bk,M9,bk],p [jm,C,D,t,aa,d,F,gK,b,bh] [1,fZ,J3,0x66cb7d4e9a90574404979be00,fL,dN,i1,i1,bk,dG],p [jm,xb,D,j,C,d,q,i,dr,b,bh,fM] [1,fL,-0x273b67b1f6c6f527f148513c14,o8,fZ,dN,jA,fL,fL,bk,oa,qe],p [jm,dr,hf,j,D,d,q,i,C,b,bh,hg] [1,fL,qe,o8,yR,dN,jA,fL,fZ,bk,oa,sN],p [jm,hf,j,D,C,d,q,i,dr,b,bh,hg] [1,qe,o8,yR,fZ,dN,jA,fL,fL,bk,oa,sN],p [jm,hf,i,D,d,q,dr,j,C,b,bh,hg] [1,qe,fL,yR,dN,jA,fL,o8,fZ,bk,oa,sN],p [jm,hf,i,D,dr,d,q,bh,j,C,b,hg] [1,qe,fL,yR,fL,dN,jA,oa,o8,fZ,bk,sN],p [jm,D,aS,y,ha,d,i,ai,b,bh,h4] [1,0x465f2fb93e68b95a4b9f129ec,-0x47fa31b8bff61dfc8f0ddeeb30,o8,0x58383050d4e309efddbb6cf00,dN,qe,fZ,bk,dG,0x8b9deef8222b3591e0073ae00],p [jm,dr,h3,x,d,aa,C,bh,Uq] [1,bk,bk,bk,dN,o8,yS,M9,gy],p [jm,j,g,d,r,dW,C,b,bh,Ur] [1,o8,i1,dN,i1,KR,fZ,bk,dG,KJ],p [jm,dr,a7,h3,ae,d,ai,j,ik,b1,Bg] [1,dG,sK,yH,bk,dN,0x1a1b95c6e0bdb6392e8dec6428,yK,yK,0x34394cbf233709657555fd9f30,0x2c1f2c435294bde9a33cc8fe22],p [jn,D,C,h3,aa,h,d,dr,bh,ae] [1,-0xaa1de2b4111f36ccd289ff77ff8,F5,z2,og,fP,bJ,z2,Nm,d9],p [jn,D,C,gK,aa,h,d,t,g,i,b,bh] [3,-0x1a8f5a284896ac79ba92fc16b7e8,lk,0x55640597a9f2dccace6e3cfc800,0x37cdcdb2d2824698db939aa88400,0x4a6caa743e361a0db55eca6d9430,rj,0xaac80b2f53e5b9959cdc79f9000,i5,i5,gW,hF],p [jn,xb,D,j,C,d,h,q,i,dr,b,bh,fM] [1,f2,-0x1fe6ed9399e24c861777f0178ff8,og,fq,bJ,fP,i6,f2,f2,d9,rm,oi],p [jn,dr,hf,j,D,d,h,q,i,C,b,bh,hg] [1,f2,oi,og,z4,bJ,fP,i6,f2,fq,d9,rm,qh],p [jn,hf,j,D,C,d,h,q,i,dr,b,bh,hg] [1,oi,og,z4,fq,bJ,fP,i6,f2,f2,d9,rm,qh],p [jn,hf,i,D,d,h,q,dr,j,C,b,bh,hg] [1,oi,f2,z4,bJ,fP,i6,f2,og,fq,d9,rm,qh],p [jn,hf,i,D,dr,d,h,q,j,bh,C,b,hg] [1,oi,f2,z4,f2,bJ,fP,i6,og,rm,fq,d9,qh],p [jn,D,aS,y,ha,d,h,i,ai,b,bh,h4] [1,0x38c2c1a4f78f2a40f0c401de008,-0x9155d647fc30a9dda1ccbc52d760,og,0x46be4f60af5dc2217a6fe22cc00,bJ,fP,oi,fq,d9,fp,0x7170522c84573086e1a700ab000],p [jn,dr,h3,x,d,h,aa,C,bh,UN] [1,z2,z2,d9,bJ,fP,og,F5,Nm,lj],p [jn,j,g,d,h,i,dW,C,b,bh,UO] [1,og,i5,bJ,sP,i5,DY,fq,d9,fp,DS]]
@[reducible] def c12:List FQ.C:=[p [bo,t,O,F,bA,aV,aT,h,o,g,a3,b,f,a2,dp,aM,jf] [3,65,-138,1414,-300,55,79,594,969,366,U,f6,dc,57,24,dL,-304],p [bo,t,aR,F,aV,aT,O,h,o,g,a3,b,f,a2,dp,aM,gC] [3,65,bu,1414,55,79,-138,594,969,366,U,f6,dc,57,24,dL,-204],p [bo,t,O,F,aV,lu,aT,h,o,g,a3,b,f,a2,dp,aM,Am] [3,65,-138,1414,55,ft,79,594,969,366,U,f6,dc,57,24,dL,4],p [aO,l,an,dI,d,g,t,D,fz,w,f,B,fc,aM,b3] [1,hl,dD,aC,aG,M,lO,si,hl,au,az,ay,ax,a5,av],p [aO,D,q,a7,d,h,gK,bn,an,w,f,B,fc,aM,b3] [1,6360,so,oN,aG,M,M,M,13936,au,az,ay,ax,a5,av],p [aO,D,gz,q,d,h,bn,C,fM,w,f,B,fc,aM,b3] [1,6360,dD,f9,aG,M,M,aC,h6,au,az,ay,ax,a5,av],p [aO,hI,D,aa,y,d,h,C,t,a7,w,f,B,fc,aM,b3] [1,M,si,M,M,aG,M,sn,M,h6,au,az,ay,ax,a5,av],p [aO,l,an,d,g,t,D,dI,b,w,f,B,fc,aM,fz] [1,hl,dD,aG,M,lO,si,aC,av,au,az,ay,ax,a5,hl],p [aO,D,q,a7,d,h,gK,bn,x,an,w,f,B,fc,aM] [1,6360,dD,sl,aG,M,M,M,av,sl,au,az,ay,ax,a5],p [aO,ox,D,j,q,d,h,aY,y,C,b,w,f,B,fc,aa,fM] [1,a5,-26280,h6,18048,aG,M,a5,a5,aC,av,au,az,ay,ax,a5,dD],p [aO,D,ox,y,ha,l,d,h,aY,i,ai,b,w,f,B,fc,lv] [1,-37160,M,dD,fG,lG,aG,M,a5,so,aC,av,au,az,ay,ax,a5],p [aO,g,gn,y,D,d,h,i,go,aY,b,w,f,B,fc,aa,a7] [1,3056,23104,12224,13816,aG,18704,4400,16992,a5,av,au,az,ay,ax,1712,oN],p [aO,go,y,D,b,d,h,aa,i,aY,g,w,f,B,fc,a7,gn] [1,16992,12224,13816,av,aG,18704,1712,4400,a5,3056,au,az,ay,ax,oN,23104],p [aO,go,y,D,d,h,aY,l,i,C,b,w,f,B,fc,g,gn] [3,g6,gT,116744,dg,dQ,bS,fV,hB,gF,bG,bE,bF,bz,bD,a5,l2],p [aO,go,y,D,aY,d,h,g,l,i,C,b,w,f,B,fc,gn] [3,g6,gT,116744,bS,dg,dQ,a5,fV,hB,gF,bG,bE,bF,bz,bD,l2],p [aO,aY,D,a7,y,ae,d,h,ai,g,w,f,B,fc,t,Aj] [3,bS,qH,fV,fW,bG,dg,fW,11008,M,bE,bF,bz,bD,54528,bS],p [aO,l,an,dI,d,g,t,D,fz,b3,f,B,aN,aM,a0] [1,hl,dD,aC,aG,M,lO,si,hl,av,az,ay,ax,a5,au],p [aO,D,q,a7,d,h,gK,bn,an,b3,f,B,aN,aM,a0] [1,6360,so,oN,aG,M,M,M,13936,av,az,ay,ax,a5,au],p [aO,D,gz,q,d,h,bn,C,fM,b3,f,B,aN,aM,a0] [1,6360,dD,f9,aG,M,M,aC,h6,av,az,ay,ax,a5,au],p [aO,hI,D,aa,y,d,h,C,t,a7,b3,f,B,aN,aM,a0] [1,M,si,M,M,aG,M,sn,M,h6,av,az,ay,ax,a5,au],p [aO,l,an,d,g,t,D,dI,b,fz,f,B,aN,aM,a0] [1,hl,dD,aG,M,lO,si,aC,av,hl,az,ay,ax,a5,au],p [aO,D,q,a7,d,h,gK,bn,x,an,f,B,aN,aM,a0] [1,6360,dD,sl,aG,M,M,M,av,sl,az,ay,ax,a5,au],p [aO,ox,D,j,q,d,h,aY,y,C,b,fM,f,B,aN,aa,a0] [1,a5,-26280,h6,18048,aG,M,a5,a5,aC,av,dD,az,ay,ax,a5,au],p [aO,D,ox,y,ha,l,d,h,aY,i,ai,b,f,B,aN,lv,a0] [1,-37160,M,dD,fG,lG,aG,M,a5,so,aC,av,az,ay,ax,a5,au],p [aO,g,gn,y,D,d,h,i,go,aY,b,a7,f,B,aN,aa,a0] [1,3056,23104,12224,13816,aG,18704,4400,16992,a5,av,oN,az,ay,ax,1712,au],p [aO,go,y,D,b,d,h,aa,i,aY,g,gn,f,B,aN,a7,a0] [1,16992,12224,13816,av,aG,18704,1712,4400,a5,3056,23104,az,ay,ax,oN,au],p [aO,go,y,D,d,h,aY,l,i,C,b,gn,f,B,aN,g,a0] [3,g6,gT,116744,dg,dQ,bS,fV,hB,gF,bG,l2,bF,bz,bD,a5,bE],p [aO,go,y,D,aY,d,h,g,l,i,C,b,gn,f,B,aN,a0] [3,g6,gT,116744,bS,dg,dQ,a5,fV,hB,gF,bG,l2,bF,bz,bD,bE],p [aO,aY,D,a7,y,ae,d,h,ai,g,Aj,f,B,aN,t,a0] [3,bS,qH,fV,fW,bG,dg,fW,11008,M,bS,bF,bz,bD,54528,bE],p [aO,b,aa,t,d,h,a7,C,l,w,af,d0,dp,aM,ot] [1,av,M,M,aG,M,h6,sn,M,au,az,ay,ax,a5,hh],p [aO,An,y,aY,ae,d,h,t,F,ij,w,af,d0,dp,a7,ot] [1,a5,M,a5,av,aG,M,M,M,dD,au,az,ay,ax,dD,hh],p [aO,a0,b,aa,t,d,h,aY,a7,An,l,af,d0,aN,aM,ot] [1,au,av,13936,M,aG,M,3912,oN,3912,M,az,ay,ax,6968,hh]]
@[reducible] def c13:List FQ.C:=[p [dy,D,aa,a7,d,x,V,f,B,aN,a0] [1,Jf,ac,fm,b0,b2,fm,b6,be,b5,b7],p [dy,aa,d,a7,x,V,w,af,d0,dp,ot] [1,ac,b0,fm,b2,fm,b7,b6,be,b5,jS],p [dy,a0,aa,d,a7,x,V,af,d0,aN,ot] [1,b7,ac,b0,fm,b2,fm,b6,be,b5,jS],p [dy,x,d,aa,a7,V,w,af,d0,aN,A4] [1,b2,b0,ac,fm,fm,b7,b6,be,b5,BS],p [dy,jH,g,dJ,q,d,r,b3,y,w,af,a2,dp,aF] [1,l9,l9,D6,41813901660672,b0,l9,b2,l9,b7,b6,be,b5,Jl],p [dy,i,j,dJ,d,b3,q,ic,w,af,a2,dp,aF] [1,ac,ac,fm,b0,b2,j8,ac,b7,b6,be,b5,jx],p [dy,lr,dJ,q,d,g0,b,w,af,a2,dp,aF] [1,ac,iG,j8,b0,ac,b2,b7,b6,be,b5,jx],p [dy,dJ,lr,d,q,b,w,af,a2,dp,dW,aF] [1,iG,ac,b0,D3,b2,b7,b6,be,b5,ac,jx],p [dy,q,g,gz,iP,d,r,b,w,af,a2,dp,aF] [3,gj,ac,sF,gx,gi,ac,dM,f1,fk,fl,fj,qE],p [dy,i,dJ,d,ic,q,b,w,af,a2,dp,y,aF] [1,Jx,fm,b0,ac,yj,b2,b7,b6,be,b5,ac,jx],p [dy,ae,j,dJ,d,ik,q,w,af,a2,dp,b1,aF] [1,b2,ac,fm,b0,ac,j8,b7,b6,be,b5,fm,jx],p [dy,dw,dW,Gt,d,aS,l,b,w,af,a2,dp,aF] [1,fm,iG,iG,b0,xB,fm,b2,b7,b6,be,b5,BQ],p [dy,b,t4,i,d,gA,aS,w,af,a2,dp,aF] [1,b2,iG,ac,b0,ac,j8,b7,b6,be,b5,jS],p [dy,a0,g,dJ,q,d,r,b3,y,jH,af,d0,aN,aF] [1,b7,l9,D6,41813901660672,b0,l9,b2,l9,l9,b6,be,b5,Jl],p [dy,a0,j,dJ,d,b3,q,ic,i,af,d0,aN,aF] [1,b7,ac,fm,b0,b2,j8,ac,ac,b6,be,b5,jx],p [dy,a0,lr,dJ,q,d,g0,b,af,d0,aN,aF] [1,b7,ac,iG,j8,b0,ac,b2,b6,be,b5,jx],p [dy,a0,dJ,lr,d,q,b,af,d0,aN,dW,aF] [1,b7,iG,ac,b0,D3,b2,b6,be,b5,ac,jx],p [dy,a0,g,gz,iP,d,r,b,q,af,d0,aN,aF] [3,f1,ac,sF,gx,gi,ac,dM,gj,fk,fl,fj,qE],p [dy,a0,dJ,d,ic,q,b,i,af,d0,aN,y,aF] [1,b7,fm,b0,ac,yj,b2,Jx,b6,be,b5,ac,jx],p [dy,a0,j,dJ,d,ik,q,ae,af,d0,aN,b1,aF] [1,b7,ac,fm,b0,ac,j8,b2,b6,be,b5,fm,jx],p [dy,a0,dW,Gt,d,aS,l,b,dw,af,d0,aN,aF] [1,b7,iG,iG,b0,xB,fm,b2,fm,b6,be,b5,BQ],p [dy,a0,b,t4,i,d,gA,aS,af,d0,aN,aF] [1,b7,b2,iG,ac,b0,ac,j8,b6,be,b5,jS],p [dy,j,y,gL,d,i,dW,b,w,af,d0,wG,A7] [1,Jn,D3,fm,b0,fm,ac,b2,b7,b6,be,b5,BQ],p [d4,D,fA,y,ha,l,d,h,i,b,w,f,B,jG] [1,J4,aX,dU,Kx,Kw,aH,aX,lc,aP,aw,aA,aE,aX],p [d4,g,aI,y,D,d,h,hb,aJ,x,V,w,f,B,l] [3,Kp,Ky,yD,Kz,yB,Kq,iJ,Ke,o7,re,o6,o3,o2,Kf],p [d4,aJ,y,D,l,d,h,hb,i,x,g,w,f,B,aI] [3,Ks,yD,KB,Kv,yB,Kr,iI,re,o7,Km,o6,o3,o2,KC],p [d4,aJ,y,D,d,h,l,i,b,w,f,B,g,aI] [1,h8,dU,yC,aH,bT,yA,iJ,aP,aw,aA,aE,fx,h9],p [d4,aJ,y,D,d,h,g,l,i,b,w,f,B,aI] [1,h8,dU,yC,aH,bT,fx,yA,iJ,aP,aw,aA,aE,h9],p [d4,D,fA,y,ha,l,d,h,i,b,f,h1,jG,aK] [1,J4,aX,dU,Kx,Kw,aH,aX,lc,aP,aA,aE,aX,aw],p [d4,g,aI,y,D,d,h,hb,aJ,x,V,l,f,h1,aK] [3,Kp,Ky,yD,Kz,yB,Kq,iJ,Ke,o7,re,Kf,o3,o2,o6],p [d4,aJ,y,D,l,d,h,hb,i,x,g,aI,f,h1,aK] [3,Ks,yD,KB,Kv,yB,Kr,iI,re,o7,Km,KC,o3,o2,o6],p [d4,aJ,y,D,d,h,l,i,b,aI,f,h1,g,aK] [1,h8,dU,yC,aH,bT,yA,iJ,aP,h9,aA,aE,fx,aw]]
@[reducible] def c14:List FQ.C:=[p [bm,y,D,an,a7,d,h,g,V,w,f,B,ae] [3,bH,jT,a9,lS,fI,bH,a9,lS,dT,dR,dS,y7],p [bm,l,an,d,g,t,D,x,b,w,f,B,fz] [1,bH,gv,dm,a9,xN,xE,fi,du,d8,dB,dC,bH],p [bm,D,q,a7,d,h,gK,bn,x,an,w,f,B] [1,tv,l8,du,dm,a9,a9,a9,6022437082,779512,d8,dB,dC],p [bm,bn,gz,D,d,h,q,fM,x,b,w,f,B] [1,a9,gv,tv,dm,a9,jw,hV,fi,du,d8,dB,dC],p [bm,y,D,an,a7,d,h,g,V,ae,f,hJ,fr] [3,bH,jT,a9,lS,fI,bH,a9,lS,y7,dR,dS,dT],p [bm,l,an,d,g,t,D,x,b,fz,f,hJ,fr] [1,bH,gv,dm,a9,xN,xE,fi,du,bH,dB,dC,d8],p [bm,D,q,a7,d,h,gK,bn,x,an,f,hJ,fr] [1,tv,l8,du,dm,a9,a9,a9,6022437082,779512,dB,dC,d8],p [bm,bn,gz,D,d,h,q,fM,x,b,f,hJ,fr] [1,a9,gv,tv,dm,a9,jw,hV,fi,du,dB,dC,d8],p [bm,y,a7,d,h,aa,l,fR,x,b,w,gk,hc,FL] [1,lQ,49584,dm,a9,a9,lQ,lQ,BN,l1,d8,dB,dC,sh],p [bm,fr,y,a7,d,h,aa,l,fR,x,b,gk,hJ,FL] [1,d8,lQ,49584,dm,a9,a9,lQ,lQ,BN,l1,dB,dC,sh],p [bm,y,a7,d,h,aa,l,fR,x,b,w,gk,hJ,NO] [1,lQ,49584,dm,a9,a9,lQ,lQ,BN,l1,d8,dB,dC,124123],p [bm,ae,g,qp,q,d,h,y,w,gk,hc,dI,hd] [3,y7,qW,xL,3163248,fI,l8,l8,dT,dR,dS,lS,17387],p [bm,fz,g,qp,d,t,l,x,b,w,gk,hc,hd] [1,bH,a9,gv,dm,xN,bH,fi,du,d8,dB,dC,sh],p [bm,FM,qp,q,d,h,bn,x,b,w,gk,hc,hd] [1,a9,gv,jw,dm,a9,a9,fi,du,d8,dB,dC,26821],p [bm,g,qp,fz,d,t,l,x,b,w,gk,hc,hd] [1,a9,gv,bH,dm,xN,bH,fi,du,d8,dB,dC,sh],p [bm,qp,FM,d,h,bn,q,x,b,w,gk,hc,hd] [1,gv,a9,dm,a9,a9,jw,fi,du,d8,dB,dC,26821],p [bm,g,gz,l,d,h,zW,x,b,w,gk,hc,q,hd] [3,a9,2865744,bH,fI,bH,iE,fN,fH,dT,dR,dS,r2,-70481],p [bm,y,qp,i,d,h,ic,q,x,b,w,gk,hc,hd] [1,a9,hV,a9,dm,a9,a9,xL,fi,du,d8,dB,dC,26821],p [bm,dw,b,aS,d,h,g,x,y,w,gk,hc,hd] [1,sx,du,-955248,dm,l1,r0,fi,gv,d8,dB,dC,114689],p [bm,gA,qp,d,h,b,x,q,w,gk,hc,hd] [1,a9,gv,dm,a9,du,fi,jw,d8,dB,dC,sh],p [bm,b,NU,d,h,gA,aS,x,w,gk,hc,hd] [1,du,gv,dm,a9,a9,jw,fi,d8,dB,dC,sh],p [bm,fr,y,gL,d,h,t,dW,x,b,gk,hJ,hd] [1,d8,gv,hV,dm,a9,qW,a9,fi,du,dB,dC,114689],p [bm,y,gL,d,h,t,dW,x,b,w,gk,NV,NW] [1,gv,hV,dm,a9,qW,a9,fi,du,d8,dB,dC,114689],p [bp,D,g,d,h,t,a7,jc,w,f,B,y,ae] [3,hQ,a6,fu,bd,bd,gh,99104,dE,dA,dz,bd,gh],p [bp,y,D,an,a7,d,h,g,V,w,f,B,b3] [3,bd,hQ,a6,hC,fu,bd,a6,l3,dE,dA,dz,f8],p [bp,l,an,d,g,t,D,b,w,f,B,fz] [1,bd,gg,d7,a6,136832,-42228,d6,bY,dd,ds,bd],p [bp,D,q,a7,d,h,gK,bn,x,an,w,f,B] [1,8204,j6,d6,d7,a6,a6,a6,d6,66656,bY,dd,ds],p [bp,bn,gz,D,d,h,q,fM,b,w,f,B] [1,a6,gg,8204,d7,a6,hT,hj,d6,bY,dd,ds],p [bp,D,g,d,h,t,a7,jc,ae,f,fU,y,ar] [3,hQ,a6,fu,bd,bd,gh,99104,gh,dA,dz,bd,dE],p [bp,y,D,an,a7,d,h,g,V,b3,f,fU,ar] [3,bd,hQ,a6,hC,fu,bd,a6,l3,f8,dA,dz,dE],p [bp,l,an,d,g,t,D,b,fz,f,fU,ar] [1,bd,gg,d7,a6,136832,-42228,d6,bd,dd,ds,bY],p [bp,D,q,a7,d,h,gK,bn,x,an,f,fU,ar] [1,8204,j6,d6,d7,a6,a6,a6,d6,66656,dd,ds,bY]]
@[reducible] def c15:List FQ.C:=[p [bm,fA,D,ib,q,d,h,bZ,y,x,b,w,f,B,aa,fM] [1,l1,-622644,l1,r0,dm,a9,l1,r0,fi,du,d8,dB,dC,r0,a9],p [bm,D,aa,hI,d,h,y,t,x,b,w,f,B,rF,qm] [1,xE,a9,a9,dm,a9,gv,qW,fi,du,d8,dB,dC,du,du],p [bm,fA,D,ib,q,d,h,bZ,y,x,b,fM,f,hJ,aa,fr] [1,l1,-622644,l1,r0,dm,a9,l1,r0,fi,du,a9,dB,dC,r0,d8],p [bm,D,aa,hI,d,h,y,t,x,b,qm,f,hJ,rF,fr] [1,xE,a9,a9,dm,a9,gv,qW,fi,du,du,dB,dC,du,d8],p [bm,bZ,j,zW,fA,d,h,q,x,b,w,gk,hc,ib,hd] [1,a9,gv,l8,a9,dm,a9,jw,fi,du,d8,dB,dC,a9,-275067],p [dn,jI,he,o,g,aV,d,h,l,a3,x,t,f,ie,FN,fr] [15,476691,4974576,xW,xX,tD,xU,xV,xY,xO,y8,xJ,xR,340455,344970,xT],p [dn,g,NX,o,l,t,d,h,a3,he,x,V,f,ie,iM,fr] [5,l8,158897,1482640,1635408,tB,xM,tB,iE,iE,30112185410,tD,689940,113485,114990,xI],p [dn,g,K,l,i,bN,d,h,o,x,b,f,O0,wz,zY,fr] [3,a9,jT,tC,l7,sx,fI,bH,lR,fN,fH,dT,761005,dS,dR,xQ],p [dn,g,K,l,i,bN,d,h,o,x,b,f,fr,O2,zZ,FQ] [3,a9,jT,tC,l7,sx,fI,bH,lR,fN,fH,dT,xQ,sx,dS,dR],p [dn,g,K,l,i,O4,d,h,o,x,b,f,fr,bN,zY,FR] [3,a9,jT,tC,l7,761005,fI,bH,lR,fN,fH,dT,xQ,sx,dR,dS],p [dn,g,K,l,i,bN,o,h,hK,x,b,f,wA,O8,zY,A0] [3,a9,jT,tC,l7,sx,lR,bH,fI,fN,fH,dT,dS,623017,dR,379467],p [dn,dO,an,fB,o,K,h,g,i,x,b,f,g2,bA,wA,A0] [3,dR,lR,tz,xP,jT,bH,a9,571616,fN,fH,dT,d8,-862425,dS,379467],p [dn,dO,an,fB,o,K,wA,h,g,i,x,b,f,g2,aR,FS] [3,dR,lR,tz,xP,jT,dS,bH,a9,571616,fN,fH,dT,d8,dm,-91992],p [dn,dO,an,fB,o,FT,K,h,g,i,x,b,f,g2,wA,hK] [3,dR,lR,tz,xP,379467,jT,bH,a9,571616,fN,fH,dT,d8,dS,482958],p [dn,a3,b,x,dX,g,d,o,l,fr,O,f,B,iM,FP] [5,198336,581176,BO,tB,qQ,xM,2942496,175552,xI,-1658192,689940,113485,114990,158897],p [dn,o,O,g,l,dX,d,a3,fr,x,b,f,ie,zZ,Od] [5,2942496,-1658192,qQ,175552,tB,xM,198336,xI,BO,581176,689940,113485,114990,158897],p [dn,o,O,g,l,dX,d,a3,Oe,x,b,f,B,fr,Of] [5,2942496,-1658192,qQ,175552,tB,xM,198336,114990,BO,581176,689940,113485,xI,158897],p [dn,Oj,O,l,Ok,d,h,q,g,dX,x,b,f,ie,wz,FX] [2,1408012,-435758,1095540,1028814,574950,224024,534372,112012,435758,12044522692,hV,275976,45394,45996,25639],p [dn,j,aB,ae,aT,lp,h,o,hK,O,ai,f,B,iM,a3,t3] [9,2008320,2261968,54201933738,bH,2848371,5433984,5884624,2587275,3172016,lT,1241892,204273,206982,l7,-1117107],p [dn,O,FZ,o,Op,lp,h,lq,hK,x,b,f,B,iM,aB,t3] [11,1393520,580992,5016480,1405216,4418153,6641536,812528,3162225,66244874806,1933096,1517868,249667,252978,3854496,-1365353],p [dn,hK,aV,aT,lp,h,j,ig,q,x,b,f,B,iM,O,t3] [3,fI,fH,779512,tA,lT,1838708,1169268,6900756,fN,fH,dT,dR,dS,lT,-372369],p [dn,aT,j,O,iO,lp,h,hK,o,wB,x,b,f,B,iM,t3] [3,xL,65664,2865744,lS,tA,lT,fI,5127712,a9,fN,fH,dT,dR,dS,-372369],p [dn,hK,wB,iO,o,O,lp,h,j,aT,x,b,f,B,iM,t3] [3,fI,a9,lS,5127712,2865744,tA,lT,65664,xL,fN,fH,dT,dR,dS,-372369],p [dn,t,aT,o,O,lp,h,j,hK,aB,x,b,f,ie,iM,Oq] [3,ty,qW,lT,756912,tA,lT,669440,fI,lS,fN,fH,dT,dR,dS,372369],p [dn,Or,o,aT,t,O,lp,h,j,hK,aB,x,b,f,ie,iM] [3,372369,lT,qW,ty,756912,tA,lT,669440,fI,lS,fN,fH,dT,dR,dS],p [dn,h,O,l,bA,aB,aT,dX,o,t,x,b,f,ie,A2,Os] [3,321852,-732564,172948,-862425,309678,4058,744738,1638380,ty,fN,fH,dT,dR,dS,-1036511],p [dn,h,aR,l,aB,aT,O,dX,o,t,x,b,f,ie,A2,FS] [3,321852,dm,172948,309678,4058,-732564,744738,1638380,ty,fN,fH,dT,dR,dS,-749036],p [dn,h,O,l,aB,FT,aT,dX,o,t,x,b,f,ie,A2,Ot] [3,321852,-732564,172948,309678,fI,4058,744738,1638380,ty,fN,fH,dT,dR,dS,174086],p [bV,g,D,bZ,d,h,t,a7,jc,hb,w,f,B,y,ae] [3,U,-92,dL,ft,gd,1120,704,752,dL,dc,57,24,gd,944],p [bV,y,D,an,a7,d,h,g,t,w,f,B,gN,b3] [3,gd,-92,h5,dL,ft,gd,U,f6,dc,57,24,dL,f6],p [bV,l,an,d,g,t,D,dI,b,w,f,B,gN,fz] [1,f7,dZ,bu,U,ir,-244,U,64,48,19,8,aj,f7],p [bV,D,q,a7,d,h,gK,bn,x,an,w,f,B,gN] [1,76,dZ,h5,bu,U,U,U,64,h5,48,19,8,aj]]
@[reducible] def c16:List FQ.C:=[p [dn,K,l,g,aV,dx,d,h,o,a3,x,t,f,NZ,wz,zX,fr] [15,1906764,xY,xX,tD,xK,xU,xV,xW,xO,y8,xJ,xR,903189,344970,340455,xT],p [dn,K,l,g,aV,dx,d,h,o,a3,x,t,f,fr,O1,zZ,FQ] [15,1906764,xY,xX,tD,xK,xU,xV,xW,xO,y8,xJ,xR,xT,xK,344970,340455],p [dn,K,l,g,aV,O3,d,h,o,a3,x,t,f,fr,dx,zX,FR] [15,1906764,xY,xX,tD,903189,xU,xV,xW,xO,y8,xJ,xR,xT,xK,340455,344970],p [dn,K,l,g,aV,dx,a3,h,o,hK,x,V,f,O7,an,zX,A0] [3,267620,583180,878548,364116,206079,460200,932780,1173916,fI,y7,326184,dT,dS,284332,dR,1203783],p [bo,h,g1,o,F,g,d,i,a3,aY,dI,b,f,a2,wG,aM,a0] [1,244,204,516,252,76,bu,68,76,76,92,64,48,19,8,84,212],p [bo,jI,he,o,g,aV,d,h,F,t,a3,b,f,a2,wG,aM,a0] [15,237,2112,4608,jU,512,1500,2496,6912,1984,1600,f7,720,285,hz,2400,1284],p [bo,g,jJ,o,t,aY,d,h,a3,g1,F,b,f,a2,aN,aM,a0] [3,U,23,ir,256,U,ft,gd,U,704,f7,f6,dc,57,24,aj,820],p [bo,g,ou,o,F,t,d,h,a3,he,aV,b,f,a2,aN,aM,a0] [15,jU,237,4608,6912,1984,1500,2496,1600,2112,512,f7,720,285,hz,2400,1284],p [bo,g,o,aY,wH,gB,h,F,a4,i,a3,b,f,B,aN,aM,ls] [3,U,1088,U,416,288,gd,1632,ft,dZ,U,f6,dc,57,24,aj,-23],p [bo,jK,o,aY,wH,gB,h,F,a4,i,a3,b,f,a2,aN,aM,A8] [3,f7,2368,U,96,288,f7,32,ft,2368,U,f6,dc,57,24,aj,183],p [bo,i,fR,F,jL,o,ad,h,g,dI,b,f,a4,Ab,aM,Ow] [1,234,90,176,114,592,96,244,76,92,64,48,bu,19,aj,8],p [bo,rJ,O,b,t,aV,g,d,r,a3,a0,o,f,B,aN,aM,ls] [3,1568,-736,f6,4288,416,1088,ft,gc,U,884,jU,dc,57,24,dL,361],p [bo,o,O,g,F,t,d,h,a3,a0,x,b,f,a2,Aa,aM,je] [5,1536,-704,gs,jU,832,500,832,704,428,256,64,240,95,40,hA,79],p [bo,a3,O,h,g,F,t,d,o,Ac,x,b,f,B,a0,aM,Ad] [5,704,-704,832,gs,jU,832,500,1536,40,256,64,240,95,428,hA,79],p [bo,g,iR,h,C,a4,q,ad,rK,aY,ae,O,f,a2,ab,l,g4] [3,aj,jU,hA,ir,ft,lF,1248,3808,dL,f6,dL,dc,57,24,U,-103],p [bo,aY,O,a4,ad,h,q,iR,rK,C,b,f,a2,ab,G3,g4] [1,aj,U,bu,736,U,896,gs,1536,U,64,48,19,8,aj,-61],p [bo,aY,O,iR,G4,t,j,d,g,a0,C,b,f,a2,ab,l,g4] [1,aj,-640,832,hA,1024,64,bu,U,1084,U,64,48,19,8,gd,99],p [bo,aY,a4,O,C,o,ad,g,il,r,rL,b,f,a2,ab,t,g4] [1,aj,bu,aj,U,1984,416,gs,1216,dZ,2144,64,48,19,8,4160,-213],p [bo,o,F,O,C,ad,h,il,aY,a4,t6,b,f,a2,ab,i,g4] [1,896,gd,U,U,736,U,gs,U,bu,aj,64,48,19,8,896,-61],p [bo,ow,il,wK,i,ad,h,o,C,a4,b,f,a2,ab,g4] [1,aj,gc,U,896,96,U,896,U,bu,64,48,19,8,19],p [bo,il,aY,g,a4,t,ad,O,ai,l,hI,rL,f,a2,ab,ae,g4] [1,gs,aj,U,bu,1472,416,aj,dZ,gd,1536,hA,48,19,8,64,-101],p [bo,O,aY,b1,q,G9,ad,h,a4,b,Ga,f,a2,ab,wK,g4] [1,aj,aj,U,896,gs,416,U,bu,64,1216,48,19,8,aj,-21],p [bo,O,q,b1,Gb,ad,h,g,aY,b,F,o,f,a2,ab,a4,g4] [3,dL,lF,f7,oJ,1248,hA,aj,dL,f6,3488,U,dc,57,24,ft,-103],p [bo,i,a3,C,aT,ad,h,o,O,F,a4,b3,f,B,aN,aM,fs] [1,dZ,64,gc,gc,h5,U,832,U,64,bu,64,48,19,8,aj,-61],p [bo,a3,l,lq,qv,aT,d,h,a0,j,x,V,f,B,aN,aM,fs] [1,608,288,U,gs,96,bu,U,188,h5,64,1376,48,19,8,aj,-61],p [bo,O,i,F,aY,iS,ad,h,a4,o,C,b,f,B,aN,lq,fs] [1,240,896,U,aj,528,576,U,bu,896,U,64,48,19,8,80,-61],p [bo,i,a4,aB,aY,ad,h,aM,ig,OF,C,b,f,B,aN,O,fs] [11,2688,1100,3200,1088,2464,3520,672,2560,384,3520,704,528,209,88,704,-671],p [bo,t,iO,O,aY,o,ad,h,aT,a4,F,C,b,f,B,aN,fs] [1,aj,dZ,gs,aj,1056,h5,U,352,bu,512,U,64,48,19,8,-61],p [bo,t,a4,F,aY,O,ad,h,o,iO,aT,C,b,f,B,aN,fs] [1,aj,bu,512,aj,gs,h5,U,1056,dZ,352,U,64,48,19,8,-61],p [bo,aY,i,aT,Aj,ad,h,ai,a4,O,ae,F,f,B,aN,o,fs] [1,aj,64,gc,h5,h5,U,dZ,bu,U,64,dZ,48,19,8,dZ,-61],p [bo,i,aT,o,O,ad,h,aY,a4,F,a3,b,f,a2,aN,aM,Ak] [3,1216,384,2368,f7,672,f7,gc,ft,U,U,f6,dc,57,24,352,183],p [bo,Al,o,aT,i,O,ad,h,aY,a4,F,a3,b,f,a2,aN,aM] [3,183,2368,384,1216,f7,672,f7,gc,ft,U,U,f6,dc,57,24,352]]
@[reducible] def c17:List FQ.C:=[p [wC,hL,wD] [1,2,1],p [hL,wC,wD] [2,1,1],p [hL,wD,wC] [2,1,1],p [i,OQ,fT] [2,1,1],p [wD,hL,wC] [1,2,1],p [Ag,Rm,Rn] [1,1,1],p [In,Be,Io] [1,1,1],p [Be,In,Io] [1,1,1]]
@[reducible] def c18:List FQ.C:=[p [bV,hb,y,gL,d,h,bZ,dW,dI,b,w,af,Ov,gN,A7] [1,64,dZ,gc,bu,U,64,f6,gc,64,48,19,8,96,51],p [bp,fA,D,ib,q,d,h,bZ,y,b,w,f,B,aa,fM] [1,jV,-51220,jV,qO,d7,a6,jV,qO,d6,bY,dd,ds,qO,a6],p [bp,D,aa,hI,d,h,y,t,b,w,f,B,rF,qm] [1,-42228,a6,a6,d7,a6,gg,qK,d6,bY,dd,ds,d6,d6],p [bp,fA,D,ib,q,d,h,bZ,y,b,fM,f,fU,aa,ar] [1,jV,-51220,jV,qO,d7,a6,jV,qO,d6,a6,dd,ds,qO,bY],p [bp,D,aa,hI,d,h,y,t,b,qm,f,fU,rF,ar] [1,-42228,a6,a6,d7,a6,gg,qK,d6,d6,dd,ds,d6,bY],p [bp,q,j,qy,bZ,d,h,fA,b,w,aW,bq,ib,br] [1,hT,gg,j6,a6,d7,a6,a6,d6,bY,dd,ds,a6,-23165],p [db,jI,he,j,g,aV,d,h,l,a3,x,t,f,bw,rT,ar] [5,sm,gh,tx,j6,93696,lP,l0,jv,54080,81120,25152,lL,lI,lH,lN],p [db,g,Ay,j,l,t,d,h,a3,he,x,V,f,bw,bs,ar] [5,j6,sm,tx,jv,l0,lP,l0,gh,gh,81120,281088,lL,lI,lH,lN],p [db,g,K,l,i,bN,d,h,j,b,f,AB,hM,ly,ar] [3,a6,hQ,hU,hk,jW,fu,bd,hC,f8,dE,67639,dz,dA,179656],p [db,g,K,l,i,bN,d,h,j,b,f,ar,AD,lz,rW] [3,a6,hQ,hU,hk,jW,fu,bd,hC,f8,dE,179656,jW,dz,dA],p [db,g,K,l,i,AF,d,h,j,b,f,ar,bN,ly,rX] [3,a6,hQ,hU,hk,67639,fu,bd,hC,f8,dE,179656,jW,dA,dz],p [db,g,K,j,q,bN,dK,h,l,b,f,b8,qz,tf,oC] [3,a6,hQ,hC,hk,jW,40146,bd,248640,f8,dE,fu,dA,jW,dz],p [db,g,K,l,bN,dK,h,i,j,b,f,b8,qz,tf,oC] [3,a6,hQ,hU,jW,40146,bd,hk,hC,f8,dE,fu,dA,jW,dz],p [db,g,K,l,i,bN,j,h,b8,b,f,io,tf,ly,lA] [3,a6,hQ,hU,hk,jW,hC,bd,fu,f8,dE,dz,55519,dA,33330],p [db,dO,an,j,o,K,h,g,fB,b,f,g2,bA,io,lA] [3,dA,a6,gh,bd,hQ,bd,a6,hC,f8,dE,bY,-75750,dz,33330],p [db,dO,an,q,K,io,h,bn,b,f,g2,aR,qA] [3,dA,hC,497280,24612,dz,oV,oV,f8,dE,bY,d7,-8080],p [db,dO,iV,o,i,j,io,h,g,b,f,g2,K,aR,qA] [3,dA,gh,hU,l3,245120,dz,bd,a6,f8,dE,bY,hQ,d7,-8080],p [db,dO,an,j,o,rY,K,h,g,fB,b,f,g2,io,b8] [3,dA,a6,gh,bd,33330,hQ,bd,a6,hC,f8,dE,bY,dz,42420],p [db,a3,g,x,dX,j,d,b,l,ar,O,f,B,bs,rV] [5,28928,oO,j2,l0,j2,lP,37728,jv,lN,xH,lL,lI,lH,sm],p [db,j,O,g,l,dX,d,a3,ar,x,b,f,bw,lz,AH] [5,j2,xH,oO,jv,l0,lP,28928,lN,j2,37728,lL,lI,lH,sm],p [db,O,g,l,dX,d,j,AI,a3,x,b,f,B,ar,AJ] [5,xH,oO,jv,l0,lP,j2,lH,28928,j2,37728,lL,lI,lN,sm],p [db,g,dX,a3,l,O,d,ar,j,x,b,f,bw,hM,oD] [5,oO,l0,28928,jv,xH,lP,lN,j2,j2,37728,lL,lI,lH,sm],p [db,t,aT,l,O,dK,h,j,b8,aB,b,f,B,bs,ga] [3,j2,qK,oV,53952,76114,oV,79360,fu,hC,f8,dE,dA,dz,-31671],p [db,t,aT,l,O,dK,h,j,b8,aB,b,f,bw,bs,AK] [3,j2,qK,oV,53952,76114,oV,79360,fu,hC,f8,dE,dA,dz,31671],p [db,AL,j,aT,t,O,dK,h,b8,aB,l,b,f,bw,bs] [3,31671,79360,qK,j2,53952,76114,oV,fu,hC,oV,f8,dE,dA,dz],p [db,O,l,bA,aB,aV,dX,j,t,h,b,f,bw,lB,AM] [3,-66472,154426,-75750,27742,3130,63342,34002,21482,24612,f8,dE,dA,dz,-92798],p [db,aR,l,aB,aV,O,dX,j,t,h,b,f,bw,lB,qA] [3,d7,154426,27742,3130,-66472,63342,34002,21482,24612,f8,dE,dA,dz,-67548],p [db,O,l,aB,rY,aV,dX,j,t,h,b,f,bw,lB,AN] [3,-66472,154426,27742,fu,3130,63342,34002,21482,24612,f8,dE,dA,dz,17048],p [gp,q,j,wW,bZ,d,fA,i,b,w,dq,fC,ib,fD] [1,iF,sA,gV,aD,fJ,aD,aD,ff,f0,fw,fv,aD,-142655089],p [bt,jI,he,j,g,d,r,l,a3,x,V,f,f5,wX,aK] [5,tI,dv,r3,gV,q6,gV,dv,dv,q4,lV,q2,q1,q0,q5],p [bt,g,GE,j,l,d,r,a3,he,x,V,f,f5,dY,aK] [5,gV,tI,r3,dv,q6,gV,dv,dv,q4,lV,q2,q1,q0,q5],p [bt,g,K,l,i,bN,d,r,j,b,f,GH,jN,rZ,aK] [3,aD,lE,g7,dv,q3,gw,aD,hW,fh,fg,430713113,fe,fa,y5]]
@[reducible] def c19:List FQ.C:=[p [bo,K,F,g,aV,wI,d,h,o,t,a3,b,f,G0,ab,jd,aM,a0] [15,948,6912,jU,512,528,1500,2496,4608,1984,1600,f7,720,243,hz,285,2400,1284],p [bo,g,K,aY,t,qs,d,h,a3,o,F,b,f,G0,ab,jd,aM,a0] [3,U,-92,U,256,352,ft,gd,U,ir,f7,f6,dc,295,24,57,aj,820],p [bo,K,F,g,aV,wI,d,h,o,t,a3,b,f,a0,A9,Aa,aM,rI] [15,948,6912,jU,512,528,1500,2496,4608,1984,1600,f7,720,1284,528,hz,2400,285],p [bo,g,K,aY,t,qs,d,h,a3,o,F,b,f,a0,A9,Aa,aM,rI] [3,U,-92,U,256,352,ft,gd,U,ir,f7,f6,dc,820,352,24,aj,57],p [bo,K,F,g,aV,G1,d,h,o,t,a3,b,f,a0,wI,jd,aM,G2] [15,948,6912,jU,512,243,1500,2496,4608,1984,1600,f7,720,1284,528,285,2400,hz],p [bo,g,K,aY,t,G1,d,h,a3,o,F,b,f,a0,qs,jd,aM,G2] [3,U,-92,U,256,295,ft,gd,U,ir,f7,f6,dc,820,352,57,aj,24],p [bo,K,F,g,aV,wI,t,h,o,a4,a3,b,f,t5,fR,jd,aM,ov] [3,188,1384,460,bu,105,392,500,920,ft,U,f6,dc,24,4,57,dL,552],p [bo,g,fR,i,qs,o,h,F,bA,jL,b,f,t5,dI,jd,aM,ov] [1,76,20,164,35,592,244,176,-100,114,64,48,8,92,19,aj,44],p [bo,g,aR,aY,t,qs,K,h,a3,o,F,b,f,t5,Oz,jd,aM,gC] [3,U,bu,U,256,352,-92,gd,U,ir,f7,f6,dc,24,247,57,aj,-32],p [bo,dO,F,jL,o,qs,t5,h,g,i,dI,b,f,fR,aR,aM,gC] [3,57,528,342,1776,48,24,732,228,606,276,f6,dc,174,bu,dL,-32],p [bo,g,fR,i,lu,qs,h,F,o,jL,b,f,t5,dI,jd,aM,a4] [1,76,20,164,44,35,244,176,592,114,64,48,8,92,19,aj,56],p [al,h,g1,o,F,g,d,t,bf,aZ,dI,b,f,a2,ab,wL,bv,a0] [1,15400,9944,dD,M,6360,aG,6808,6712,6712,2680,av,au,az,ay,ax,4168,10944],p [al,jI,iT,o,g,aZ,d,h,F,t,bf,b,f,a2,ab,wL,bv,a0] [15,12906,97536,qX,fd,iB,qL,qT,qZ,qU,jZ,oR,oP,oQ,10755,oK,qS,60912],p [al,g,jJ,o,t,aZ,d,h,bf,g1,F,b,f,a2,ab,bg,bv,a0] [3,M,670,gT,sq,aC,dg,fW,aC,fV,g5,bG,bE,bF,bz,bD,9824,38192],p [al,g,bf,o,rN,ou,OG,d,h,iT,x,t,f,a2,ab,bg,bv,a0] [7,gG,59136,188416,71168,20154,fd,11886,58112,130304,8848,269568,7133,7924,5019,1057,76160,198000],p [al,g,a0,o,F,OH,d,h,bf,iT,C,b,f,a2,ab,bg,bv,t] [5,fG,20304,gG,fd,hR,8490,gf,fV,fV,iB,iw,iu,iv,it,755,dQ,gf],p [al,o,OI,OJ,a4,t,g,ad,r,bv,C,b,f,a2,ab,bg,Gc] [1,g6,7466,g6,aG,181120,36224,7246,oO,a5,aC,av,au,az,ay,ax,39808],p [al,a4,ou,i,o,Gc,ad,h,OK,C,b,f,a2,ab,bg,bv] [1,aG,j1,f9,f9,h6,7246,M,M,aC,av,au,az,ay,ax,a5],p [al,ou,F,bA,C,iT,g,h,o,t,bf,b,f,a2,ab,bg,bv,jf] [5,hR,fd,-8490,iB,fV,fG,gf,gG,gf,fV,iw,iu,iv,it,755,dQ,ts],p [al,aR,F,g,C,iT,ou,h,o,t,bf,b,f,a2,ab,bg,bv,gC] [5,2830,fd,fG,iB,fV,hR,gf,gG,gf,fV,iw,iu,iv,it,755,dQ,-25964],p [al,ou,F,g,C,lu,iT,h,o,t,bf,b,f,a2,ab,bg,bv,Am] [5,hR,fd,fG,iB,8490,fV,gf,gG,gf,fV,iw,iu,iv,it,755,dQ,20304],p [al,g,ou,F,ae,lw,d,h,ai,iT,aZ,o,f,a2,ab,bg,t,a0] [5,fG,hR,fd,iw,g6,8490,gf,st,fV,dQ,gG,iu,iv,it,755,gI,20304],p [al,g,o,C,wH,gB,h,d,F,i,b,f,B,ab,bg,bv,ls] [3,M,65024,gF,5680,26832,fW,dg,81968,21504,bG,bE,bF,bz,bD,bS,-670],p [al,g,g1,o,lw,aZ,d,h,ai,a0,F,ae,t,f,B,ab,bg,ls] [3,M,fV,gT,bS,bS,dg,fW,gT,38192,g5,bG,lM,bE,bF,bz,bD,-670],p [al,aZ,g,iT,F,lw,o,d,h,ls,a0,ae,t,f,B,ab,bg,ai] [5,dQ,fG,fV,fd,g6,gG,8490,gf,hR,20304,iw,gI,iu,iv,it,755,st],p [al,jK,g,o,aZ,gB,h,F,a4,i,bf,b,f,a2,ab,bg,bv,A8] [3,32322,10986,85304,aC,21738,54294,56008,dg,63332,aC,bG,bE,bF,bz,bD,9824,6057],p [al,h,K,F,jL,o,ad,i,g,dI,b,f,Ac,a4,Ab,bv,Gf] [1,sn,248,20864,9696,26240,7246,896,6112,3424,av,au,ay,aG,az,a5,ax],p [al,rJ,aQ,b,t,rN,g,d,r,bf,a0,o,f,B,ab,bg,bv,ls] [3,101504,-39808,bG,287520,16992,68864,dg,h6,aC,52784,fd,bE,bF,bz,bD,bS,22882],p [al,g,C,t,t8,d,h,je,Gk,l,aQ,b,f,a2,ab,hq,bv,Ap] [1,4272,aC,1776,54960,aG,8544,522,51576,17488,-4472,av,au,az,ay,ax,a5,4472],p [al,o,wO,F,i,aZ,a4,ad,h,je,C,b,f,a2,ab,hq,Aq,aQ] [1,f9,fG,fW,f9,M,aG,50766,M,hh,aC,av,au,az,ay,ax,a5,M],p [al,t9,wO,aQ,i,a4,ad,h,wP,C,F,b,f,a2,ab,hq,g,o] [1,12220,8604,-1340,4488,aG,4566,14060,1340,aC,35820,av,au,az,ay,ax,7700,19888],p [al,r,aQ,o,g,lw,d,ON,je,a0,t,ae,b1,f,a2,ab,hq,aZ] [3,h6,-141312,fd,68864,173952,dg,203008,22882,255792,264704,bG,gT,bE,bF,bz,bD,bS]]
@[reducible] def c20:List FQ.C:=[p [al,OO,OP,ij,a4,ai,ad,h,je,g,l,ae,aQ,f,a2,ab,hq,aZ] [3,228224,fd,10752,dg,hB,87018,dQ,-6110,a5,M,bG,bS,bE,bF,bz,bD,bS],p [al,o,gD,F,ij,g,a4,ad,h,je,ai,ae,aQ,f,a2,ab,hq,aZ] [3,M,g6,206464,10752,a5,dg,87018,dQ,-6110,hB,bG,bS,bE,bF,bz,bD,bS],p [al,bf,aQ,h,g,aZ,t,d,o,Gl,F,b,f,B,lx,a0,bv,Ad] [15,jZ,-97536,qT,fd,iB,qU,qL,qX,oK,qZ,oR,oP,oQ,10755,60912,qS,12906],p [al,aQ,aZ,C,q,ad,h,b3,a4,rK,iR,f,a2,fc,gZ,Aq,g4] [1,M,M,aC,f9,50766,M,av,aG,gG,fG,au,az,ay,ax,a5,hh],p [al,g,aQ,wP,iR,l,t,d,b3,a0,t9,C,f,a2,fc,gZ,j,g4] [1,M,-43520,fW,gf,fW,79872,aG,av,78096,dQ,aC,au,az,ay,ax,14592,7030],p [al,aZ,aQ,a4,ad,h,q,iR,rK,C,b,f,a2,fc,gZ,Ar,g4] [1,a5,M,aG,50766,M,f9,fG,gG,aC,av,au,az,ay,ax,a5,hh],p [al,aZ,aQ,iR,Gm,t,j,d,g,a0,C,b,f,a2,fc,gZ,l,g4] [1,a5,-43520,gf,dQ,79872,14592,aG,M,78096,aC,av,au,az,ay,ax,fW,7030],p [al,aZ,a4,aQ,C,o,ad,g,il,r,rL,b,f,a2,fc,gZ,t,g4] [1,a5,aG,a5,aC,119552,29006,fG,72448,dD,130432,av,au,az,ay,ax,257280,-12906],p [al,o,F,aQ,C,ad,h,il,aZ,a4,Aq,b,f,a2,fc,gZ,i,g4] [1,f9,fW,M,aC,50766,M,fG,M,aG,a5,av,au,az,ay,ax,f9,hh],p [al,t9,il,wK,i,ad,h,o,C,a4,b,f,a2,fc,gZ,g4] [1,a5,h6,M,f9,7246,M,f9,aC,aG,av,au,az,ay,ax,j1],p [al,il,aZ,g,a4,t,ad,aQ,ai,b,hI,rL,f,a2,fc,gZ,l,g4] [1,fG,a5,M,aG,lO,29006,a5,aC,av,gG,dQ,au,az,ay,ax,fW,-6570],p [al,aQ,aZ,b1,q,G9,ad,h,a4,b,Ga,f,a2,fc,gZ,wK,g4] [1,a5,a5,aC,f9,fG,29006,M,aG,av,72448,au,az,ay,ax,a5,-1130],p [al,aQ,q,b1,Gb,ad,h,g,aZ,b,F,o,f,a2,fc,gZ,a4,g4] [3,bS,hB,gF,g6,87018,dQ,a5,bS,bG,206464,M,bE,bF,bz,bD,dg,-6110],p [al,d,bf,aB,a0,l,gO,h,rN,b3,qv,t,f,B,ab,bg,bv,fs] [15,qL,jZ,326400,212976,586752,hB,326400,146272,oR,793344,1246112,oP,oQ,10755,oK,163200,-57750],p [al,iS,C,aZ,b3,o,aQ,ad,h,gO,i,a4,F,f,B,ab,bg,fs] [3,gT,gF,bS,bG,152064,g5,108778,g5,a5,119424,dg,76160,bE,bF,bz,bD,-11550],p [al,bf,l,wQ,qv,gO,d,h,a0,j,x,V,f,B,ab,bg,bv,fs] [3,108672,j2,g5,fd,oO,dg,g5,31024,50816,bG,249984,bE,bF,bz,bD,bS,-11550],p [al,aQ,i,F,aZ,iS,ad,h,a4,o,C,b,f,B,ab,bg,wQ,fs] [1,16320,f9,M,a5,30784,39886,M,aG,f9,aC,av,au,az,ay,ax,5440,hh],p [al,i,a4,aB,aZ,ad,h,bv,ig,Gn,C,b,f,B,ab,bg,aQ,fs] [33,507392,56034,550400,232192,638990,718080,126848,496640,32256,752928,41712,33627,37356,23661,4983,199936,-127050],p [al,t,wR,aQ,aZ,o,ad,h,gO,a4,F,C,b,f,B,ab,bg,fs] [3,bS,gT,fd,bS,184704,qP,g5,61568,dg,gG,gF,bG,bE,bF,bz,bD,-11550],p [al,t,a4,F,aZ,aQ,ad,h,o,wR,gO,C,b,f,B,ab,bg,fs] [3,bS,dg,gG,bS,fd,qP,g5,184704,gT,61568,gF,bG,bE,bF,bz,bD,-11550],p [al,aQ,iR,aZ,gO,ad,h,o,lw,b,a4,q,f,B,ab,bg,b1,fs] [1,M,23552,a5,11776,3662,M,35328,24448,av,aG,15360,au,az,ay,ax,aC,hh],p [al,aQ,a4,hr,il,ad,h,aZ,i,F,o,b,f,B,ab,bg,b1,fs] [1,a5,aG,2176,27520,37710,M,a5,39808,28288,f9,av,au,az,ay,ax,aC,hh],p [al,i,gO,o,aQ,ad,h,aZ,a4,F,bf,b,f,a2,ab,bg,bv,Ak] [3,58592,23552,129248,g5,qP,g5,17440,dg,35616,aC,bG,bE,bF,bz,bD,15200,11550],p [al,Al,o,gO,i,aQ,ad,h,aZ,a4,F,bf,b,f,a2,ab,bg,bv] [3,11550,129248,23552,58592,g5,qP,g5,17440,dg,35616,aC,bG,bE,bF,bz,bD,15200],p [al,t,aQ,F,bA,C,Go,h,o,g,bf,b,f,a2,ab,gE,bv,jf] [5,gf,qF,fd,-8490,iB,hR,gf,gG,fG,fV,iw,iu,iv,it,755,dQ,ts],p [al,g,t,bf,bA,aQ,F,h,jf,o,C,b,f,B,ab,gE,bv,Gp] [5,fG,gf,fV,-8490,qF,fd,gf,ts,gG,iB,iw,iu,iv,it,755,dQ,hR],p [al,Gq,i,gO,bA,F,o,h,C,jf,aB,aQ,b,f,a2,ab,gE,bv] [3,11550,43776,lJ,-5094,a6,109056,g5,gF,qP,10752,54528,bG,bE,bF,bz,bD,bS],p [al,t,aQ,F,bA,Go,aZ,lw,h,ae,g,o,f,a2,ab,gE,b1,jf] [5,29184,qF,fd,-8490,hR,dQ,g6,gf,iw,fG,gG,iu,iv,it,755,st,ts],p [al,ai,g,bA,aQ,lw,F,aZ,jf,o,ae,t,f,B,ab,gE,h,Gp] [5,st,fG,-8490,qF,g6,fd,dQ,ts,gG,iw,gI,iu,iv,it,755,gf,hR],p [al,Gq,i,gO,bA,lw,h,ai,jf,aQ,ae,F,f,a2,ab,gE,o,aZ] [3,11550,5376,23552,-5094,38016,g5,gT,qP,g5,bG,88832,bE,bF,bz,bD,gT,bS],p [al,t,aR,OR,wS,rN,aQ,Ap,o,g,bf,b,f,a2,ab,gE,bv,gC] [3,131680,aG,76128,10194,20576,-65184,21792,86976,21696,aC,bG,bE,bF,bz,bD,bS,-106932],p [al,F,aR,g,OS,rN,bv,aQ,h,o,C,b,f,a2,ab,gE,gC,t] [5,fd,2830,fG,hR,fV,dQ,qF,gf,gG,jZ,iw,iu,iv,it,755,-25964,29184]]
@[reducible] def c21:List FQ.C:=[p [dy,aY,j,iP,ox,d,q,i,b,w,af,a2,dp,t6,aF] [1,ac,iG,tR,ac,b0,j8,ac,b2,b7,b6,be,b5,ac,Jh],p [dy,a0,j,iP,ox,d,q,i,b,aY,af,d0,aN,t6,aF] [1,b7,iG,tR,ac,b0,j8,ac,b2,ac,b6,be,b5,ac,Jh],p [ba,jI,iT,o,g,d,r,l,bf,x,V,f,a2,ab,wL,a0] [1,BP,lW,j7,hX,b0,hX,r4,lW,b2,r5,b7,b6,be,b5,sB],p [ba,g,ou,o,l,d,r,bf,iT,x,V,f,a2,ab,bg,a0] [1,hX,BP,j7,r4,b0,hX,lW,lW,b2,r5,b7,b6,be,b5,sB],p [ba,iT,o,rN,Gu,g,r,q,a0,d,b,f,B,ab,bg,wH] [1,BW,BW,BW,308271947027720,0xd9004bde4e4e,tL,0x3e07a16a8bede,0xe1c9cdeacca8,b0,b2,b7,b6,be,b5,3735257831330],p [ba,a4,o,i,OX,g,r,bf,j,iT,x,V,f,B,ab,bg,ls] [6,845108070378612,6805021260501694,5168992926649780,0x92e95f99ea6da,yl,yl,r6,5873711542435198,r6,Jo,0x91876442412de,644710191333036,351181346679978,471752685252276,86478753040380,0x676cffbe7055],p [ba,g,K,l,i,rQ,d,r,o,b,f,OY,lx,gZ,ta,a0] [3,ac,sg,q8,gx,tN,gi,ac,h7,dM,f1,0x417ee3de5357b,fl,fj,fk,tQ],p [ba,g,K,l,i,rQ,d,r,o,b,f,a0,OZ,hq,qw,rI] [3,ac,sg,q8,gx,tN,gi,ac,h7,dM,f1,tQ,0x3e119e3fe1476,fj,fl,fk],p [ba,g,K,l,i,R0,d,r,o,b,f,a0,rQ,qw,ta,wN] [3,ac,sg,q8,gx,916335572303393,gi,ac,h7,dM,f1,tQ,tN,fl,fk,fj],p [ba,g,K,l,i,rQ,o,r,bA,b,f,qw,tb,Gw,ta,ov] [3,ac,sg,q8,gx,tN,h7,ac,Ji,dM,f1,fl,fj,829856819263013,fk,BU],p [ba,dO,K,fB,o,g0,r,g,i,b,f,Gx,bA,qw,tb,ov] [3,fk,BC,Da,h7,BR,sE,sE,h7,dM,f1,f1,Ji,fl,fj,BU],p [ba,g,aR,l,i,rQ,K,r,o,b,f,qw,tb,Gw,ta,gC] [3,ac,b0,q8,gx,tN,sg,ac,h7,dM,f1,fl,fj,829856819263013,fk,Jk],p [ba,dO,K,fB,o,g0,tb,r,g,i,b,f,Gx,qw,aR,gC] [3,fk,BC,Da,h7,BR,fj,sE,sE,h7,dM,f1,f1,fl,b0,Jk],p [ba,g,K,l,i,lu,rQ,r,o,b,f,qw,tb,fB,ta,a4] [3,ac,sg,0x56c016a416c0c,995891538013014,BU,497945769006507,ac,h7,dM,f1,fl,fj,0x5e58031da6c4a,fk,66799293015192],p [ba,l,qx,a4,t8,ad,o,aQ,b,f,a2,ab,hq,Ar,je] [1,0xcc1bcbc5538e0,tS,b0,tR,yl,j7,ac,b2,b7,b6,be,b5,ac,jS],p [ba,i,t8,Gk,d,r,q,R9,je,aQ,b,f,a2,ab,hq,Ap] [1,0x635f0fdc5ca8,yd,498315347851286,b0,686194123013740,0x86eba454134e8,795454062156564,jx,-343097061506870,b2,b7,b6,be,b5,343097061506870],p [ba,aS,o,aQ,i,wO,ad,je,b,f,a2,ab,hq,Gy,a4] [1,0xd6bb7aff4680,0xc782cd427eb40,ac,4991481838978240,tR,yl,jS,b2,b7,b6,be,b5,ac,b0],p [ba,bf,aQ,r,g,l,d,o,Gl,x,V,f,B,lx,a0,Ad] [1,lW,-531121035307808,hX,hX,r4,b0,j7,b5,b2,r5,b7,b6,be,sB,BP],p [ba,ae,F,aQ,ad,o,jc,gO,a4,bf,f,B,ab,bg,q,fs] [1,293489247842184,BX,ac,tM,b2,97829749280728,559102561243920,b0,b2,b7,b6,be,b5,tR,jS],p [ba,q,aB,gO,ad,aQ,F,a4,b3,f,B,ab,bg,fs] [1,0x7bf4c17e23440,fm,BV,tM,Jn,BX,b0,b2,b7,b6,be,b5,jS],p [ba,bf,l,wQ,qv,gO,d,a0,j,x,V,f,B,ab,bg,fs] [3,0x23c103c401d720,Jo,JB,0x338bab1148e3a0,iG,gi,5433286360131644,0x3b075b7e866ca0,dM,0x6717562291c740,f1,fk,fl,fj,-820300864673025],p [ba,aQ,F,q,iS,ad,a4,i,b,f,B,ab,bg,wQ,fs] [1,l9,yd,j8,D6,0x733899c51db2e,b0,ac,b2,b7,b6,be,b5,l9,jS],p [ba,aQ,a4,iS,q,ad,ig,gO,b,f,B,ab,bg,i,fs] [9,0x2f5ff5e7d52580,0x480ee957f62ae,0xc831f7c5b3a60,0x82dcefc40cc200,0x31052f3199a81e,yk,JB,0x6418fbe2d9d30,967065286999554,526772020019967,707629027878414,0x75fa5b088bfa,6242520071144576,-0x8be2d88f17f03],p [ba,rR,F,fs,i,d,q,wR,b,f,B,ab,bg,a0,aQ] [1,yj,yd,292637923296357,ac,b0,j8,fm,b2,b7,b6,be,b5,96443871232084,xB],p [ba,rR,o,fs,aQ,d,wR,q,b,f,B,ab,bg,i,a0] [1,yj,yd,292637923296357,xB,b0,fm,0xb5dd5ae83f980,b2,b7,b6,be,b5,0x7349fba6591c0,96443871232084],p [ba,aS,i,aQ,ad,o,a4,aB,b,f,B,ab,bg,Gy,fs] [1,-882104411709344,BX,BV,tM,j7,b0,0x3f9006b1ca620,b2,b7,b6,be,b5,BV,jS],p [ba,bf,aQ,l,bA,aB,r,o,g,x,V,f,a2,ab,gE,jf] [1,365713261471336,Jj,0xbf71ae382d88,-0x801a82637cbe,0xbc0bff80d5e6,tL,j7,tL,b2,705820787291096,b7,b6,be,b5,-0xa93dff84cb22],p [ba,bf,aR,l,aB,aQ,r,o,g,x,V,f,a2,ab,gE,gC] [3,0x3e5d7c31e7338,b0,631484925380760,620279151886770,-0x3e5d7c31e7338,Js,h7,Js,dM,0x785d21fe79b88,f1,fk,fl,fj,-417399889913000],p [ba,bf,aQ,l,aB,lu,r,o,g,x,V,f,a2,ab,gE,Am] [1,365713261471336,Jj,0xbf71ae382d88,0xbc0bff80d5e6,b0,tL,j7,tL,b2,705820787291096,b7,b6,be,b5,45232399928932],p [bx,K,l,g,aV,dx,d,h,j,a3,x,t,f,GG,jN,oE,aK] [1,Dq,qc,tW,yx,yr,aH,o4,dU,yu,aP,yq,aw,JZ,aE,aA,qb],p [bx,K,l,g,aV,dx,d,h,j,a3,x,t,f,aK,GI,s0,x0] [1,Dq,qc,tW,yx,yr,aH,o4,dU,yu,aP,yq,aw,qb,yr,aE,aA],p [bx,K,l,g,aV,GK,d,h,j,a3,x,t,f,aK,dx,oE,x1] [1,Dq,qc,tW,yx,JZ,aH,o4,dU,yu,aP,yq,aw,qb,yr,aA,aE]]
@[reducible] def c22:List FQ.C:=[p [bp,bn,gz,D,d,h,q,fM,b,f,fU,ar] [1,a6,gg,8204,d7,a6,hT,hj,d6,dd,ds,bY],p [bp,y,x,a7,d,h,aa,l,fR,b,w,aW,bq,rS] [1,lK,7232,7232,d7,a6,a6,lK,lK,jV,bY,dd,ds,tu],p [bp,ar,y,x,a7,d,h,aa,l,fR,b,aW,fU,rS] [1,bY,lK,7232,7232,d7,a6,a6,lK,lK,jV,dd,ds,tu],p [bp,y,x,a7,d,h,aa,l,fR,b,w,aW,fU,Au] [1,lK,7232,7232,d7,a6,a6,lK,lK,jV,bY,dd,ds,10557],p [bp,b3,g,gD,q,d,h,y,w,aW,bq,br] [3,f8,a6,gh,l3,fu,bd,bd,dE,dA,dz,-6455],p [bp,gD,ae,d,h,ik,q,y,w,aW,bq,b1,br] [1,hj,d6,d7,a6,a6,115328,a6,bY,dd,ds,hj,2051],p [bp,fz,g,gD,d,t,l,b,w,aW,bq,br] [1,bd,a6,gg,d7,136832,bd,d6,bY,dd,ds,tu],p [bp,te,gD,q,d,h,bn,b,w,aW,bq,br] [1,a6,gg,hT,d7,a6,a6,d6,bY,dd,ds,2051],p [bp,bn,gz,qy,q,d,h,b,w,aW,bq,br] [1,a6,gg,hj,hT,d7,a6,d6,bY,dd,ds,2051],p [bp,q,j,gD,d,h,ic,b,w,aW,bq,br] [1,hT,a6,hj,d7,a6,a6,d6,bY,dd,ds,2051],p [bp,dw,b,d,h,g,aS,y,w,aW,bq,br] [1,jW,d6,d7,jV,qO,-82880,gg,bY,dd,ds,10163],p [bp,gA,gD,d,h,b,q,w,aW,bq,br] [1,a6,gg,d7,a6,d6,hT,bY,dd,ds,tu],p [bp,b,Av,d,h,gA,aS,w,aW,bq,br] [1,d6,gg,d7,a6,a6,hT,bY,dd,ds,tu],p [bp,ar,y,gL,d,h,dW,b,t,aW,fU,br] [1,bY,gg,hj,d7,a6,a6,d6,qK,dd,ds,10163],p [bp,t,y,gL,d,h,dW,b,w,aW,Aw,Ax] [1,qK,gg,hj,d7,a6,a6,d6,bY,dd,ds,10163],p [gp,D,aa,a7,d,x,V,w,f,B] [1,-260527620,aD,gJ,fJ,ff,gJ,f0,fw,fv],p [gp,D,aa,a7,d,x,V,f,h1,aK] [1,-260527620,aD,gJ,fJ,ff,gJ,fw,fv,f0],p [gp,x,a7,d,aa,V,w,dq,fC,wV] [1,ff,gJ,fJ,aD,gJ,f0,fw,fv,oI],p [gp,aK,x,a7,d,aa,V,dq,h1,wV] [1,f0,ff,gJ,fJ,aD,gJ,fw,fv,oI],p [gp,x,a7,d,aa,V,w,dq,h1,GA] [1,ff,gJ,fJ,aD,gJ,f0,fw,fv,tH],p [gp,ae,g,iW,q,d,r,C,w,dq,fC,j,fD] [3,fh,aD,dv,g7,gw,aD,tJ,fg,fa,fe,620185472,xD],p [gp,AO,iW,q,d,g0,b,w,dq,fC,fD] [1,aD,sA,iF,fJ,aD,ff,f0,fw,fv,tF],p [gp,iW,AO,d,dW,q,b,w,dq,fC,fD] [1,sA,aD,fJ,aD,lU,ff,f0,fw,fv,tF],p [gp,g,gz,wW,q,d,r,b,w,dq,fC,fD] [3,aD,y6,dv,g7,gw,aD,fh,fg,fa,fe,xD],p [gp,q,y,iW,i,d,ic,b,w,dq,fC,fD] [1,732017744,aD,gJ,620185472,fJ,aD,ff,f0,fw,fv,tF],p [gp,j,iW,ae,d,ik,q,w,dq,fC,b1,fD] [1,aD,gJ,ff,fJ,aD,iF,f0,fw,fv,gJ,tF],p [gp,dw,b,i,d,r,g,aS,y,w,dq,fC,fD] [1,q3,ff,tG,fJ,BI,BI,-521055240,sA,f0,fw,fv,tH],p [gp,gA,iW,d,i,b,q,w,dq,fC,fD] [1,aD,sA,fJ,aD,ff,iF,f0,fw,fv,oI],p [gp,b,AP,i,d,gA,aS,w,dq,fC,fD] [1,ff,sA,aD,fJ,aD,iF,f0,fw,fv,oI],p [gp,aK,y,gL,d,i,dW,b,j,dq,h1,fD] [1,f0,lU,gJ,fJ,gJ,aD,ff,99130232,fw,fv,tH],p [gp,j,y,gL,d,i,dW,b,w,dq,GC,GD] [1,99130232,lU,gJ,fJ,gJ,aD,ff,f0,fw,fv,tH],p [gq,D,aa,a7,d,x,V,w,f,B] [1,-85952,dt,fX,dl,dj,fX,di,df,de]]
@[reducible] def c23:List FQ.C:=[p [d4,g,D,F,d,h,t,a7,jc,w,f,B,l,ae] [1,fx,iq,yv,aH,bT,bT,h8,Kc,aw,aA,aE,bT,h8],p [d4,D,t,F,l,a7,d,h,g,V,w,f,B,b3] [1,iq,bT,yv,bT,h8,aH,bT,fx,h9,aw,aA,aE,aP],p [d4,l,fR,an,d,g,t,D,b,w,f,B,fz] [1,rf,lb,dU,aH,aX,Dt,J5,aP,aw,aA,aE,rf],p [d4,q,gK,a7,d,h,D,bn,x,V,w,f,B] [1,Kt,sG,dU,aH,aX,rb,aX,aP,Kd,aw,aA,aE],p [d4,D,aa,q,d,h,y,b,w,f,B,g,fM] [1,J8,JN,Ko,aH,yy,yy,aP,aw,aA,aE,K4,Ki],p [d4,g,D,F,d,h,t,a7,jc,ae,f,h1,l,aK] [1,fx,iq,yv,aH,bT,bT,h8,Kc,h8,aA,aE,bT,aw],p [d4,D,t,F,l,a7,d,h,g,V,b3,f,h1,aK] [1,iq,bT,yv,bT,h8,aH,bT,fx,h9,aP,aA,aE,aw],p [d4,l,fR,an,d,g,t,D,b,fz,f,h1,aK] [1,rf,lb,dU,aH,aX,Dt,J5,aP,rf,aA,aE,aw],p [d4,q,gK,a7,d,h,D,bn,x,V,f,h1,aK] [1,Kt,sG,dU,aH,aX,rb,aX,aP,Kd,aA,aE,aw],p [d4,D,aa,q,d,h,y,b,fM,f,h1,g,aK] [1,J8,JN,Ko,aH,yy,yy,aP,Ki,aA,aE,K4,aw],p [d4,F,x,a7,d,h,aa,l,fR,b,w,dq,fC,wV] [1,Dr,ra,ra,aH,aX,aX,aX,sI,ys,aw,aA,aE,lD],p [d4,aK,F,x,a7,d,h,aa,l,fR,b,dq,h1,wV] [1,aw,Dr,ra,ra,aH,aX,aX,aX,sI,ys,aA,aE,lD],p [d4,fR,x,a7,d,h,aa,l,b,w,dq,h1,F,GA] [1,sI,ra,ra,aH,aX,aX,aX,ys,aw,aA,aE,Dr,yt],p [d4,b3,g,F,iW,q,d,h,y,w,dq,fC,fD] [1,aP,fx,lb,h8,iJ,aH,bT,bT,aw,aA,aE,xz],p [d4,y,iW,ae,d,h,ik,q,l,w,dq,fC,b1,fD] [1,sG,iI,aP,aH,aX,aX,0x2acfafeb893f9200,lb,aw,aA,aE,iI,Di],p [d4,fz,g,F,iW,d,t,l,b,w,dq,fC,fD] [1,rf,aX,lb,rd,aH,Dt,rf,aP,aw,aA,aE,lD],p [d4,AO,iW,q,d,h,bn,b,w,dq,fC,fD] [1,sG,dU,lc,aH,aX,aX,aP,aw,aA,aE,Di],p [d4,g,j,wW,d,h,y,b,w,dq,fC,q,fD] [1,fx,Dh,h8,aH,bT,bT,aP,aw,aA,aE,iJ,xz],p [d4,dw,b,F,d,h,g,aS,y,w,dq,fC,fD] [1,0x1b7ef19338833b80,aP,lb,aH,ys,0xf50be5850bc5680,-0x1ea17cb0a178ad00,rd,aw,aA,aE,Dn],p [d4,gA,Ru,iW,d,h,b,q,w,dq,fC,fD] [1,aX,lb,dU,aH,aX,aP,0x2b21d3c4061f6600,aw,aA,aE,0xaae02c80288e7c],p [d4,gA,l,b,AP,d,h,i,F,w,dq,fC,fD] [1,aX,lc,aP,rd,aH,aX,lc,lb,aw,aA,aE,lD],p [d4,aK,y,gL,l,d,h,dW,b,t,dq,h1,fD] [1,aw,dU,iI,lb,aH,aX,aX,aP,tV,aA,aE,Dn],p [d4,t,y,gL,l,d,h,dW,b,w,dq,GC,GD] [1,tV,dU,iI,lb,aH,aX,aX,aP,aw,aA,aE,Dn],p [bB,y,D,an,a7,d,h,g,V,w,f,B,ae] [1,d1,jo,fo,fK,aq,d1,fo,fK,ak,am,ao,ap],p [bB,l,an,d,g,t,D,b,w,f,B,fz] [1,o1,fO,aq,ah,yo,xA,ap,ak,am,ao,o1],p [bB,D,q,a7,d,h,gK,bn,x,an,w,f,B] [1,jy,r9,ap,aq,ah,ah,ah,ap,JH,ak,am,ao],p [bB,bn,gz,D,d,h,q,fM,b,w,f,B] [1,ah,fO,jy,aq,ah,hD,fK,ap,ak,am,ao],p [bB,y,D,an,a7,d,h,g,V,ae,f,hN,bc] [1,d1,jo,fo,fK,aq,d1,fo,fK,ap,am,ao,ak],p [bB,l,an,d,g,t,D,b,fz,f,hN,bc] [1,o1,fO,aq,ah,yo,xA,ap,o1,am,ao,ak],p [bB,D,q,a7,d,h,gK,bn,x,an,f,hN,bc] [1,jy,r9,ap,aq,ah,ah,ah,ap,JH,am,ao,ak],p [bB,bn,gz,D,d,h,q,fM,b,f,hN,bc] [1,ah,fO,jy,aq,ah,hD,fK,ap,am,ao,ak],p [bB,y,fR,x,a7,d,h,aa,l,b,w,gP,hO,GY] [1,lZ,lZ,sC,sC,aq,ah,ah,lZ,la,ak,am,ao,sf]]
@[reducible] def c24:List FQ.C:=[p [bx,j,O,a3,g,l,dX,d,aK,x,b,f,f5,s0,GO] [1,Do,BA,Dk,Dj,qc,o4,aH,qb,Dm,Dl,aw,aA,aE,tT],p [bx,O,g,l,dX,d,j,GP,a3,x,b,f,B,aK,GQ] [1,BA,Dj,qc,o4,aH,Do,aE,Dk,Dm,Dl,aw,aA,qb,tT],p [bx,j,O,l,d,AR,q,dX,aK,b,f,f5,jN,s3] [1,0x346b25887cdd500,-0x939a4badcd8e400,aX,aH,ra,yw,sI,0x4096c8a5cdf199e,aP,aw,aA,aE,Di],p [bx,l,aL,ae,O,bW,h,j,a3,ai,jc,f,B,dY,aT,ht] [1,0x188a63132d953a80,aH,0x187364c47e918240,aX,sH,aX,0x452360d001fa580,aP,rd,0x125c4b270aae0fc0,aw,aA,aE,K6,lD],p [bx,aL,o,b3,O,t,bW,h,aT,aB,j,f,B,dY,ht] [1,aH,aX,aP,tV,yw,sH,aX,tU,iI,0x1cdc99202db4e000,aw,aA,aE,lD],p [bx,j,q,AU,O,bW,h,lq,aL,b,f,B,dY,ht] [1,sG,lc,0x1567d7f5c49fc900,sI,0x1768bb9f9753eb21,aX,sI,aH,aP,aw,aA,aE,lD],p [bx,j,aB,aS,O,bW,h,l,aL,b,f,B,dY,lv,ht] [1,dU,Kg,-0x148a50deaa556900,tU,sH,aX,Kg,aH,aP,aw,aA,aE,tU,lD],p [bx,aL,aV,aT,bW,fT,j,ig,q,b,f,B,dY,O,ht] [1,aH,aP,K6,sH,aX,0xd74dc792df4d140,0x30b8cceb9f1b940,0x404e862ffce31340,aP,aw,aA,aE,aX,lD],p [bx,wB,aL,iO,o,d,h,O,x3,b,f,B,dY,aT,ht] [3,Ku,Ka,re,KD,Kh,yE,Kn,KA,o7,o6,o3,o2,Kl,K3],p [bx,O,o,aT,ht,d,h,iO,wB,b,f,B,dY,x3,aL] [3,Kn,KD,Kl,K3,Kh,yE,re,Ku,o7,o6,o3,o2,KA,Ka],p [bx,t,aT,l,O,bW,h,j,aL,aB,b,f,f5,dY,GV] [1,yw,tU,aX,tV,sH,aX,Kb,aH,iI,aP,aw,aA,aE,yt],p [bx,GW,aT,b,t,l,bW,h,j,aL,aB,O,f,f5,dY] [1,yt,tU,aP,yw,aX,sH,aX,Kb,aH,iI,tV,aw,aA,aE],p [bx,O,l,bA,aB,aV,dX,j,t,h,b,f,f5,s4,tj] [1,J7,Kk,J6,K1,JW,K5,K2,K0,rb,aP,aw,aA,aE,-0xb795ae891563d9f],p [bx,aR,l,aB,aV,O,dX,j,t,h,b,f,f5,s4,h2] [3,aH,0x38cf989bf9425208,0xa6ea9da44b323d8,0x175bc3acc2cfa08,-0x18a6339ba6749120,0x17307760da479718,0xe508dd953ac93e8,0x7833164ac592fc8,K9,o7,o6,o3,o2,-0x18f7a5f834d22d9c],p [bx,O,l,aB,s2,aV,dX,j,t,h,b,f,f5,s4,GX] [1,J7,Kk,K1,aH,JW,K5,K2,K0,rb,aP,aw,aA,aE,0x204f0271225b25e],p [bB,fA,D,ib,q,d,h,bZ,y,b,w,f,B,aa,fM] [1,la,Jb,la,r8,aq,ah,la,r8,ap,ak,am,ao,r8,ah],p [bB,D,aa,hI,d,h,y,t,b,w,f,B,rF,qm] [1,xA,ah,ah,aq,ah,fO,r7,ap,ak,am,ao,ap,ap],p [bB,fA,D,ib,q,d,h,bZ,y,b,fM,f,hN,aa,bc] [1,la,Jb,la,r8,aq,ah,la,r8,ap,ah,am,ao,r8,ak],p [bB,D,aa,hI,d,h,y,t,b,qm,f,hN,rF,bc] [1,xA,ah,ah,aq,ah,fO,r7,ap,ap,am,ao,ap,ak],p [bB,q,j,AX,bZ,d,h,fA,b,w,gP,hO,ib,hP] [1,hD,fO,r9,ah,aq,ah,ah,ap,ak,am,ao,ah,-0x87f9027b64903],p [bX,jI,he,j,g,aV,d,h,l,a3,x,t,f,hu,GZ,bc] [1,tK,Dc,hZ,tP,yi,aq,lY,q9,yg,ap,yc,ak,am,ao,q7],p [bX,g,RP,j,l,t,d,h,a3,he,x,V,f,hu,oG,bc] [1,tP,tK,hZ,q9,lY,aq,lY,Dc,Dc,ap,5908469383670784,ak,am,ao,q7],p [bX,g,K,l,i,bN,d,h,j,b,f,RS,s6,AY,bc] [1,fo,jo,i0,jz,o0,aq,d1,hZ,ap,ak,Ju,ao,am,ym],p [bX,g,K,l,i,bN,d,h,j,b,f,bc,RU,AZ,I2] [1,fo,jo,i0,jz,o0,aq,d1,hZ,ap,ak,ym,o0,ao,am],p [bX,g,K,l,i,RW,d,h,j,b,f,bc,bN,AY,I3] [1,fo,jo,i0,jz,Ju,aq,d1,hZ,ap,ak,ym,o0,am,ao],p [bX,g,K,l,q,bN,gQ,h,j,b,f,dP,tk,B0,s7] [1,fo,jo,fO,jz,o0,lX,d1,hZ,ap,ak,aq,am,o0,ao],p [bX,g,K,l,bN,gQ,h,i,j,b,f,dP,tk,B0,s7] [1,fo,jo,i0,o0,lX,d1,jz,hZ,ap,ak,aq,am,o0,ao],p [bX,g,K,l,i,bN,j,h,dP,b,f,tl,B0,AY,B1] [1,fo,jo,i0,jz,o0,hZ,d1,aq,ap,ak,ao,0x6ee8a430604df,am,D7],p [bX,dO,an,j,o,K,h,g,fB,b,f,g2,bA,tl,B1] [1,am,fo,JL,d1,jo,d1,fo,fK,ap,ak,423370204539996,Jd,ao,D7],p [bX,dO,an,q,j,K,tl,h,bn,b,f,g2,aR,hv] [3,D1,0x251d15679bea00,0xb92b2906ba1c00,0x37788f49645200,Jv,BZ,JR,JR,De,Dd,ak,aq,Jg],p [bX,dO,iV,o,i,j,tl,h,g,b,f,g2,K,aR,hv] [3,D1,0x379a951b86f600,0x6f352a370dec00,0x4a3a2acf37d400,0x943039cc873200,BZ,o1,ah,De,Dd,ak,-0x9874358f43024,aq,Jg],p [bX,dO,an,j,o,tm,K,h,g,fB,b,f,g2,tl,dP] [1,am,fo,JL,d1,D7,jo,d1,fo,fK,ap,ak,423370204539996,ao,0x53a70b0ba3fdf]]
@[reducible] def c25:List FQ.C:=[p [bB,bc,y,fR,x,a7,d,h,aa,l,b,gP,hN,GY] [1,ak,lZ,lZ,sC,sC,aq,ah,ah,lZ,la,am,ao,sf],p [bB,y,fR,x,a7,d,h,aa,l,b,w,gP,hN,RF] [1,lZ,lZ,sC,sC,aq,ah,ah,lZ,la,ak,am,ao,yf],p [bB,ae,g,s5,q,d,h,C,y,w,gP,hO,hP] [1,ap,fo,iH,hY,aq,d1,fK,d1,ak,am,ao,xC],p [bB,s5,ae,d,h,ik,q,y,w,gP,hO,b1,hP] [1,fK,ap,aq,ah,ah,0x2b3b8df8fda800,ah,ak,am,ao,fK,ya],p [bB,fz,g,s5,d,t,l,b,w,gP,hO,hP] [1,o1,ah,fO,aq,yo,o1,ap,ak,am,ao,sf],p [bB,RI,s5,q,d,h,bn,b,w,gP,hO,hP] [1,ah,fO,hD,aq,ah,ah,ap,ak,am,ao,ya],p [bB,bn,gz,AX,q,d,h,b,w,gP,hO,hP] [1,ah,fO,fK,hD,aq,ah,ap,ak,am,ao,ya],p [bB,q,j,s5,d,h,ic,b,w,gP,hO,hP] [1,hD,ah,fK,aq,ah,ah,ap,ak,am,ao,ya],p [bB,dw,b,d,h,g,aS,y,w,gP,hO,hP] [1,7825544460860160,ap,aq,la,r8,-8686720982997504,fO,ak,am,ao,D5],p [bB,gA,s5,d,h,b,q,w,gP,hO,hP] [1,ah,fO,aq,ah,ap,hD,ak,am,ao,sf],p [bB,b,RM,d,h,gA,aS,w,gP,hO,hP] [1,ap,fO,aq,ah,ah,hD,ak,am,ao,sf],p [bB,bc,y,gL,d,h,dW,b,t,gP,hN,hP] [1,ak,fO,fK,aq,ah,ah,ap,r7,am,ao,D5],p [bB,t,y,gL,d,h,dW,b,w,gP,RN,RO] [1,r7,fO,fK,aq,ah,ah,ap,ak,am,ao,D5],p [b4,j,an,d3,q,d,r,g,C,b,a1,aK] [1,0xddf1b919e0e913b1df2a26fafc,M2,ob,DL,bI,fy,fy,bU,bM,bl,ld],p [b4,a8,j,g,ae,hx,d,r,ai,dI,d3,b1,aK] [1,bl,lg,i4,bM,bl,bI,i4,0x17318e16d831962b583b869d800,Mi,tZ,0x507df9d4b802a71eb41b0d6360,ld],p [b4,o,da,j,Ba,h4,d,i,ai,b,a1,aK] [1,qf,Mx,0x2e46d94b9eebc49dfe32687bd28,tZ,yW,bI,od,bU,bM,bl,ld],p [b4,sb,xd,j,l,iX,d,i,ai,b,a1,aK] [1,DF,li,DN,qf,i4,bI,od,bU,bM,bl,ld],p [b4,j,xe,iV,o,h4,d,i,ai,b,a1,aK] [1,0x274cf18ebfe4da72f4a880fe730,Mx,tZ,qf,yW,bI,od,bU,bM,bl,ld],p [b4,sb,iX,j,l,iY,d,i,ai,b,a1,aK] NF,p [b4,b,l,d3,a8,Bi,d,i,j,iX,bi,a1,aK] Fa,p [b4,g,q,d3,j,iY,d,r,bi,i,a8,b,a1,aK] NG,p [b4,iY,sb,l,j,h4,d,i,ai,b,a1,aK] [1,MB,DD,qf,lg,i4,bI,od,bU,bM,bl,ld],p [b4,sb,oH,j,l,jR,d,i,ai,b,a1,aK] NF,p [b4,b,l,d3,a8,Bi,d,i,j,oH,bi,a1,aK] Fa,p [b4,g,q,d3,j,jR,d,r,bi,i,a8,b,a1,aK] NG,p [b4,g,j,sb,o,jR,d,r,i,ai,b,a1,aK] [1,i4,MX,DD,MN,MB,bI,i4,0x2085ad50a747971bc4d85a51b28,bU,bM,bl,ld],p [b4,s8,sb,j,l,xh,d,i,ai,b,a1,aK] [1,i4,DF,DN,qf,li,bI,od,bU,bM,bl,ld],p [b4,b,l,d3,a8,Bi,d,i,j,s8,bi,a1,aK] Fa,p [b4,g,It,a8,j,xi,d,r,bi,o,d3,b,a1,aK] [9,N4,MY,yT,0x90a35b6c5d1674828a64f498058,0x2896502f4963cd8e58769bd90a0,MM,N4,yT,MY,0x1632d5748dda6df4fd62878f518,Na,0x975037de73721e3831ccb12bccc,0x7d013b71ab3f43ab1f1bc0924],p [b4,Iu,d3,i,j,g,d,r,o,ai,b,a1,aK] [1,Mi,tZ,0x198bc593c840acf0bb4e72d4530,MX,i4,bI,i4,MN,bU,bM,bl,ld],p [b4,j,SU,S,a1,ip,r,d,aK,hL,bi,b,t,Bj] [3,0x13b34e698e15c999c6c5eb01294,0x284230be791268ef9e9e161571c,-0x1f1cfb12bcb3859cc670b5a2844,w3,0x1cd853411fb0bb7786efc607f6c,0x39b0a6823f6176ef0ddf8c0fed8,yU,0x3e63a13949f575a570967485394,0x3bf54e53dc6441144d607baa7b0,bU,qg,0x148f132915c090caefdbb080688,0xf0976712cb9d0e9fa658b75860],p [b4,q,S,a8,g,j,SV,bW,r,i,C,b,a1,aL] [1,DL,ob,ob,fy,lg,yX,Ms,fy,ob,bU,bM,DJ,bI]]
@[reducible] def c26:List FQ.C:=[p [bt,g,K,l,i,bN,d,r,j,b,f,aK,GJ,s0,x0] [3,aD,lE,g7,dv,q3,gw,aD,hW,fh,fg,y5,q3,fe,fa],p [bt,g,K,l,i,GM,d,r,j,b,f,aK,bN,rZ,x1] [3,aD,lE,g7,dv,430713113,gw,aD,hW,fh,fg,y5,q3,fa,fe],p [bt,g,K,l,i,bN,bW,r,j,b,f,aL,oF,tg,jO] [3,aD,lE,g7,dv,q3,y2,aD,hW,fh,fg,gw,fa,q3,fe],p [bt,g,K,l,i,bN,j,r,aL,b,f,jP,tg,rZ,s1] [3,aD,lE,g7,dv,q3,hW,aD,gw,fh,fg,fe,353403761,fa,BH],p [bt,dO,j,K,r,g,fB,b,f,g2,bA,jP,s1] [3,fa,hW,lE,aD,aD,dv,fh,fg,f0,-483183450,fe,BH],p [bt,dO,an,q,K,jP,g0,I8,b,f,g2,aR,h2] [1,fw,sy,iF,44096796,fv,293687776,2734160,ff,f0,25769784,53687050,-17179856],p [bt,dO,iV,o,i,j,jP,r,g,b,f,g2,K,aR,h2] [3,fa,dv,g7,g7,1584070240,fe,aD,aD,fh,fg,f0,lE,fJ,-51539568],p [bt,dO,j,s2,K,r,g,fB,b,f,g2,jP,aL] [3,fa,hW,BH,lE,aD,aD,dv,fh,fg,f0,fe,270582732],p [bt,a3,g,x,dX,j,d,r,l,aK,O,f,B,dY,wZ] [15,1054812520,719315704,1582218780,lV,1431321736,2415917250,4267572152,4603068968,1943240568,-2828940744,1159640280,203885055,193273380,269743389],p [bt,j,O,a3,g,l,d,r,aK,x,V,f,f5,s0,GO] [5,r3,BD,dv,gV,dv,q6,gV,q5,q4,lV,q2,q1,q0,tI],p [bt,r,O,g,l,d,j,GP,a3,x,V,f,B,aK,GQ] [5,gV,BD,gV,dv,q6,r3,q0,dv,q4,lV,q2,q1,q5,tI],p [bt,j,O,aV,hL,d,r,q,dX,aK,b,f,f5,jN,s3] [5,237335344,BD,111832272,lV,q6,1662295952,g7,gV,q5,q4,q2,q1,q0,tI],p [bt,j,O,i,AS,bW,aS,aL,b,f,f5,jN,lv,s3] [1,sy,aD,aD,gV,706767050,iF,fJ,ff,f0,fw,fv,aD,oI],p [bt,l,aL,ae,O,bW,j,a3,ai,jc,f,B,dY,aT,ht] [3,fh,gw,1721387598,930278208,y4,225516004,fh,2493443928,1404943842,fg,fa,fe,415573988,-195395715],p [bt,aL,O,b3,q,j,bW,aT,aB,f,B,dY,ht] [3,gw,297390696,fh,594781392,BL,y4,99130232,tJ,fg,fa,fe,-195395715],p [bt,gz,i,Sp,O,bW,lq,aL,o,b,f,B,dY,ht] [1,1410853512,BM,366008872,y0,396674314,y0,fJ,iF,ff,f0,fw,fv,oI],p [bt,hI,q,FZ,AU,O,bW,aL,b,f,B,dY,ht] [1,462404944,887064112,y0,366008872,y0,396674314,fJ,ff,f0,fw,fv,oI],p [bt,o,j,O,bW,i,aL,Ib,b,f,B,dY,lv,ht] [1,iF,424659168,aD,706767050,BM,fJ,gV,ff,f0,fw,fv,aD,oI],p [bt,i,O,aV,x7,d,q,j,b,f,B,dY,aL,ht] [1,aD,-105481252,ff,415573988,124380926,iF,sy,ff,f0,fw,fv,36680224,38761592],p [bt,O,o,aT,ht,d,iO,q,b,f,B,dY,x3,aL] [1,250075360,BF,153679288,2613065,27984854,gJ,891165352,ff,f0,fw,fv,270979880,133076296],p [bt,a3,O,l,bA,aB,r,j,g,x,V,f,f5,s4,tj] [3,lU,BE,lU,-483183450,BG,sz,hW,sz,fh,tJ,fg,fa,fe,-584105282],p [bt,a3,aR,l,aB,O,r,j,g,x,V,f,f5,s4,h2] [3,lU,fJ,lU,BG,BE,sz,hW,sz,fh,tJ,fg,fa,fe,-423044132],p [bt,a3,O,l,aB,s2,r,j,g,x,V,f,f5,s4,GX] [3,lU,BE,lU,BG,gw,sz,hW,sz,fh,tJ,fg,fa,fe,100921832],p [gq,q,j,qy,bZ,d,fA,i,b,w,aW,bq,ib,br] [1,l6,gu,fY,dt,dl,dt,dt,dj,di,df,de,dt,-47216],p [bC,jI,he,o,g,aV,d,r,F,i,b,f,bw,rT,ar] [5,jr,hm,sw,fY,hm,l5,fY,239744,hm,ju,j5,jq,jp,oX],p [bC,g,Ay,o,F,d,r,a3,he,x,V,f,bw,bs,ar] [5,fY,jr,hm,r1,l5,fY,hm,hm,ju,584704,j5,jq,jp,oX],p [bC,g,K,l,i,bN,d,r,o,b,f,AB,hM,ly,ar] [1,fF,-17344,qN,j4,51648,dl,fF,gu,dj,di,46952,de,df,124838],p [bC,g,K,l,i,bN,d,r,o,b,f,ar,AD,lz,rW] [1,fF,-17344,qN,j4,51648,dl,fF,gu,dj,di,124838,51648,de,df],p [bC,g,K,l,i,AF,d,r,o,b,f,ar,bN,ly,rX] [1,fF,-17344,qN,j4,46952,dl,fF,gu,dj,di,124838,51648,df,de],p [bC,g,K,l,i,bN,o,r,b8,b,f,io,tf,ly,lA] [1,fF,-17344,qN,j4,51648,gu,fF,dl,dj,di,de,38556,df,23089],p [bC,dO,r,an,o,bN,g0,g,K,b,f,i,bA,io,lA] [5,jq,119704,380704,1240224,41980,155448,119704,-34904,ju,j5,1156264,-262375,jp,115445],p [bC,dO,r,an,o,bN,io,g0,g,K,b,f,i,aR,qA] [15,70440,359112,1142112,3720672,j5,62970,466344,359112,-104712,517440,377820,3468792,l5,-83960]]
@[reducible] def c27:List FQ.C:=[p [gq,D,aa,a7,d,x,V,f,fU,ar] [1,-85952,dt,fX,dl,dj,fX,df,de,di],p [gq,x,a7,d,aa,V,w,aW,bq,rS] [1,dj,fX,dl,dt,fX,di,df,de,tt],p [gq,ar,x,a7,d,aa,V,aW,fU,rS] [1,di,dj,fX,dl,dt,fX,df,de,tt],p [gq,x,a7,d,aa,V,w,aW,fU,Au] [1,dj,fX,dl,dt,fX,di,df,de,21488],p [gq,ae,g,gD,q,d,r,C,w,aW,bq,j,br] [1,dj,fF,j4,l4,dl,fF,fX,di,df,de,68608,-4336],p [gq,te,gD,q,d,g0,b,w,aW,bq,br] [1,dt,gu,l6,dl,dt,dj,di,df,de,4240],p [gq,gD,te,d,dW,q,b,w,aW,bq,br] [1,gu,dt,dl,dt,137984,dj,di,df,de,4240],p [gq,g,gz,qy,q,d,r,b,w,aW,bq,br] [1,fF,gu,j4,l4,dl,fF,dj,di,df,de,-4336],p [gq,q,y,gD,i,d,ic,b,w,aW,bq,br] [1,qV,dt,fX,205824,dl,dt,dj,di,df,de,4240],p [gq,j,gD,ae,d,ik,q,w,aW,bq,b1,br] [1,dt,fX,dj,dl,dt,l6,di,df,de,fX,4240],p [gq,dw,b,i,d,r,g,aS,y,w,aW,bq,br] [1,154944,dj,16960,dl,85952,85952,-171904,gu,di,df,de,21488],p [gq,gA,gD,d,i,b,q,w,aW,bq,br] [1,dt,gu,dl,dt,dj,l6,di,df,de,tt],p [gq,b,Av,i,d,gA,aS,w,aW,bq,br] [1,dj,gu,dt,dl,dt,l6,di,df,de,tt],p [gq,ar,y,gL,d,i,dW,b,j,aW,fU,br] [1,di,137984,fX,dl,fX,dt,dj,qM,df,de,21488],p [gq,j,y,gL,d,i,dW,b,w,aW,Aw,Ax] [1,qM,137984,fX,dl,fX,dt,dj,di,df,de,21488],p [gr,D,aa,a7,d,x,V,w,f,B] [1,-43136,dF,dk,bR,bQ,dk,bL,bO,bP],p [gr,D,aa,a7,d,x,V,f,fU,ar] [1,-43136,dF,dk,bR,bQ,dk,bO,bP,bL],p [gr,x,a7,d,aa,V,w,aW,bq,rS] [1,bQ,dk,bR,dF,dk,bL,bO,bP,sj],p [gr,ar,x,a7,d,aa,V,aW,fU,rS] [1,bL,bQ,dk,bR,dF,dk,bO,bP,sj],p [gr,x,a7,d,aa,V,w,aW,fU,Au] [1,bQ,dk,bR,dF,dk,bL,bO,bP,sk],p [gr,ae,g,gD,q,d,r,C,w,aW,bq,j,br] [1,bQ,dh,j3,jY,bR,dh,dk,bL,bO,bP,fF,-2208],p [gr,te,gD,q,d,g0,b,w,aW,bq,br] [1,dF,hS,oW,bR,dF,bQ,bL,bO,bP,2080],p [gr,gD,te,d,dW,q,b,w,aW,bq,br] [1,hS,dF,bR,dF,gS,bQ,bL,bO,bP,2080],p [gr,g,gz,qy,q,d,r,b,w,aW,bq,br] [1,dh,hS,j3,jY,bR,dh,bQ,bL,bO,bP,-2208],p [gr,q,y,gD,i,d,ic,b,w,aW,bq,br] [1,qR,dF,dk,dt,bR,dF,bQ,bL,bO,bP,2080],p [gr,j,gD,ae,d,ik,q,w,aW,bq,b1,br] [1,dF,dk,bQ,bR,dF,oW,bL,bO,bP,dk,2080],p [gr,dw,b,i,d,r,g,aS,y,w,aW,bq,br] [1,77952,bQ,8320,bR,43136,43136,-86272,hS,bL,bO,bP,sk],p [gr,gA,gD,d,i,b,q,w,aW,bq,br] [1,dF,hS,bR,dF,bQ,oW,bL,bO,bP,sj],p [gr,b,Av,i,d,gA,aS,w,aW,bq,br] [1,bQ,hS,dF,bR,dF,oW,bL,bO,bP,sj],p [gr,ar,y,gL,d,i,dW,b,j,aW,fU,br] [1,bL,gS,dk,bR,dk,dF,bQ,qJ,bO,bP,sk],p [gr,j,y,gL,d,i,dW,b,w,aW,Aw,Ax] [1,qJ,gS,dk,bR,dk,dF,bQ,bL,bO,bP,sk],p [d5,bi,S,l,Ij,d,r,j,g,x,V,a1,a0] [2,40,-40,40,39,36,104,24,104,12,96,24,80]]
@[reducible] def c28:List FQ.C:=[p [bC,dO,r,an,o,rY,bN,g0,g,K,b,f,i,io,b8] [5,jq,119704,380704,1240224,115445,41980,155448,119704,-34904,ju,j5,1156264,jp,146930],p [bC,rJ,a3,V,x,o,g,d,r,t,ar,O,f,B,bs,rV] [3,fY,qV,oY,gU,oY,fY,jt,fY,824448,236530,-240896,iD,iA,iz,72944],p [bC,o,O,g,F,d,r,a3,ar,x,V,f,bw,lz,AH] [5,hm,xF,fY,r1,l5,fY,hm,oX,ju,584704,j5,jq,jp,jr],p [bC,r,O,g,F,d,o,AI,a3,x,V,f,B,ar,AJ] [5,fY,xF,fY,r1,l5,hm,jp,hm,ju,584704,j5,jq,oX,jr],p [bC,t,g,Id,aV,O,d,r,ar,o,b,f,bw,hM,oD] [3,583552,fY,r1,oY,-515712,jt,fY,786162,oY,gU,iD,iA,iz,72944],p [bC,o,O,i,g,lv,d,aS,r,ar,b,f,bw,hM,oD] [5,859520,xF,r1,fY,xF,l5,-239744,fY,oX,ju,j5,jq,jp,jr],p [bC,ai,F,O,dK,o,b8,aT,jc,a3,f,B,bs,ae,ga] [3,824448,r1,308736,tw,gU,jt,137408,463968,gU,iD,iA,iz,567456,-64464],p [bC,F,aB,aT,dK,o,b8,O,b3,i,f,B,bs,ga] [3,346112,206976,qM,tw,sv,jt,101760,gU,sv,iD,iA,iz,-64464],p [bC,a3,l,lq,aT,d,ar,j,x,V,f,B,bs,Ie,ga] [3,824448,206976,308736,gu,jt,442354,754304,gU,2266368,iD,iA,iz,1133184,-64464],p [bC,O,q,F,i,dK,lq,b8,b,f,B,bs,B9,ga] [1,dF,l6,qV,dt,132191,dF,dl,dj,di,df,de,120448,tt],p [bC,O,aB,aS,i,dK,o,b8,b,f,B,bs,lv,ga] [3,qM,fY,-583552,r1,tw,oY,jt,gU,iD,iA,iz,qM,-64464],p [bC,b8,aV,aT,dK,i,ig,q,b,f,B,bs,O,ga] [9,472275,310464,412224,467031,995776,653120,3747392,310464,226692,42264,37782,926208,-193392],p [bC,F,ar,iO,q,i,d,O,xa,b,f,B,bs,ga] [1,qV,56230,fX,l6,dt,dl,-68992,qV,dj,di,df,de,38736],p [bC,xa,O,o,iO,ga,d,q,b,f,B,bs,i,ar] [1,qV,-68992,qV,fX,38736,dl,dt,dj,di,df,de,l6,56230],p [bC,i,aT,O,o,dK,F,b8,aB,b,f,bw,bs,AK] [3,sv,qM,101760,sv,tw,346112,jt,206976,gU,iD,iA,iz,64464],p [bC,AL,O,aT,i,o,dK,F,b8,aB,b,f,bw,bs] [3,64464,101760,qM,sv,sv,tw,346112,jt,206976,gU,iD,iA,iz],p [bC,i,O,F,bA,aV,aT,r,o,g,b,f,bw,lB,AM] [3,347760,-78048,jr,-157425,167952,jr,su,oY,su,gU,iD,iA,iz,-188131],p [bC,i,aR,F,aV,aT,O,r,o,g,b,f,bw,lB,qA] [3,347760,dl,jr,167952,jr,-78048,su,oY,su,gU,iD,iA,iz,-135656],p [bC,i,O,F,aV,rY,aT,r,o,g,b,f,bw,lB,AN] [3,347760,-78048,jr,167952,jt,jr,su,oY,su,gU,iD,iA,iz,30706],p [gr,q,j,qy,bZ,d,fA,i,b,w,aW,bq,ib,br] [1,oW,hS,gH,dF,bR,dF,dF,bQ,bL,bO,bP,dF,-23648],p [bK,jI,he,o,g,d,r,F,a3,x,V,f,bw,rT,ar] [5,14944,gI,gI,gH,oU,gH,lJ,gI,lM,qY,oS,oL,oM,oT],p [bK,g,Ay,o,F,d,r,a3,he,x,V,f,bw,bs,ar] [5,gH,14944,gI,lJ,oU,gH,gI,gI,lM,qY,oS,oL,oM,oT],p [bK,g,K,l,i,bN,d,r,o,b,f,AB,hM,ly,ar] [1,dh,qG,69120,j3,25984,bR,dh,dk,bQ,bL,23832,bP,bO,62958],p [bK,g,K,l,i,bN,d,r,o,b,f,ar,AD,lz,rW] [1,dh,qG,69120,j3,25984,bR,dh,dk,bQ,bL,62958,25984,bP,bO],p [bK,g,K,l,i,AF,d,r,o,b,f,ar,bN,ly,rX] [1,dh,qG,69120,j3,23832,bR,dh,dk,bQ,bL,62958,25984,bO,bP],p [bK,g,K,l,i,bN,o,r,b8,b,f,io,tf,ly,lA] [1,dh,qG,69120,j3,25984,dk,dh,bR,bQ,bL,bP,19516,bO,11869],p [bK,dO,an,K,o,r,fB,g,i,b,f,g2,bA,io,lA] [1,bO,dk,qG,gS,dh,dh,dh,gS,bQ,bL,4316,-26975,bP,11869],p [bK,dO,an,K,o,r,io,fB,g,i,b,f,g2,aR,qA] [3,ix,js,-26496,208896,dF,iy,dF,dF,208896,gR,iC,bL,bR,-8632],p [bK,dO,an,K,o,rY,r,fB,g,i,b,f,g2,io,b8] [1,bO,dk,qG,gS,11869,dh,dh,dh,gS,bQ,bL,4316,bP,15106],p [bK,rJ,a3,V,x,o,g,d,r,t,ar,O,f,B,bs,rV] [3,9088,95360,181632,gR,js,hS,jX,hS,27264,67786,-95360,iC,ix,iy,sk],p [bK,o,O,g,F,d,r,a3,ar,x,V,f,bw,lz,AH] [5,gI,xG,gH,lJ,oU,gH,gI,oT,lM,qY,oS,oL,oM,14944],p [bK,r,O,g,F,d,o,AI,a3,x,V,f,B,ar,AJ] [5,gH,xG,gH,lJ,oU,gI,oM,gI,lM,qY,oS,oL,oT,14944]]
@[reducible] def c29:List FQ.C:=[p [d5,td,a8,b9,j,S,ad,o,a4,b3,a1,fE] [2,508,12,256,264,780,500,496,36,12,12,319],p [d5,a4,i,o,q,a8,S,ad,b3,a1,b9,rR] [3,54,242,29,715,18,213,112,18,18,65,195],p [d5,bi,b9,s9,qv,j,d,S,a0,x,V,a1,fE] [6,1488,hi,744,jU,2848,108,72,944,36,4392,72,195],p [d5,S,q,a8,i,ad,iS,a4,b,s9,fE] [2,148,496,24,hi,260,148,36,12,124,65],p [d5,Bb,a4,S,ig,ad,a8,jk,q,b,i,fE] [18,888,324,888,968,1452,216,1560,3872,108,av,585],p [d5,S,a4,iS,ig,ad,Sy,i,a8,b,q,fE] [6,816,108,1560,496,1524,744,1808,72,36,1984,195],p [d5,a4,S,iS,a8,ad,q,hr,i,b,hI,fE] [10,180,hz,368,hz,1052,2480,248,hz,60,744,325],p [d5,j,b9,S,a4,o,ad,td,xl,b,a8,fE] [2,264,256,780,36,496,500,508,12,12,12,319],p [d5,rR,a8,S,hp,iZ,ad,xm,xl,F,b,q,a4] [21,1365,79,-235,816,314,784,408,173,62,126,5208,378],p [d5,a8,td,j,a4,S,ad,xl,b9,b,o,fE] [2,12,508,264,36,780,500,12,256,12,496,319],p [d5,rR,xm,q,S,ad,xl,iZ,hp,a4,b,F,a8] [21,1365,408,5208,-235,784,173,314,816,378,126,62,79],p [d5,iS,b3,Bc,S,ad,o,i,a4,a1,fE] [2,520,12,hi,hi,508,496,gs,36,24,65],p [d5,bi,b9,s9,Bc,qv,ad,S,a4,x,V,a1,fE] [6,1488,hi,32,1424,168,372,784,108,36,4392,72,195],p [d5,S,F,bi,Bc,i,ad,iS,a4,x,V,a1,fE] [2,hi,496,496,gs,hi,508,520,36,12,1464,24,65],p [d5,b3,hr,Bf,q,ad,o,sa,F,a4,S,fE] [18,108,520,216,4312,1452,152,152,672,324,-152,585],p [d5,q,a4,sa,F,o,ad,S,a8,b,jk,fE] [6,744,108,296,744,h5,484,296,72,36,520,195],p [d5,q,a8,sa,S,s9,ad,jk,i,b,a4,fE] [18,3872,216,888,888,968,1452,592,av,108,324,585],p [d5,q,hr,a8,ig,ad,i,a4,sa,b,S,fE] [54,14216,1560,648,824,4356,1192,972,1104,324,-456,1755],p [d5,a4,sa,q,Bf,iR,ad,b9,hr,b,o,fE] [10,180,216,2264,hz,280,620,72,hi,60,216,325],p [d5,S,a4,il,q,ad,o,hr,a8,hp,b,xm,fE] [10,hz,180,368,2168,1052,312,32,hz,432,60,216,325],p [d5,a4,F,q,o,Ir,ad,S,hr,b,a8,fE] [18,324,672,4312,152,368,1452,-152,520,108,216,585],p [d5,a4,q,sa,hr,Bf,b9,ad,o,iR,b,fE] [10,180,2264,216,hi,hz,72,620,216,280,60,325],p [d5,S,hp,o,xm,il,ad,a4,hr,a8,q,b,fE] [10,hz,432,312,216,368,1052,180,32,hz,2168,60,325],p [d5,a4,Ir,a8,hr,o,F,ad,q,S,b,fE] [18,324,368,216,520,152,672,1452,4312,-152,108,585],p [d5,S,hx,a8,rK,ae,b9,ad,iR,a4,b1,q,fE] [6,816,72,72,gc,36,hi,436,200,108,72,1488,195],p [d5,S,a8,hr,a4,q,ad,b,rR,F,il,i] [5,60,60,59,90,1240,266,30,325,177,119,385],p [d5,S,aB,g,bA,b9,q,r,l,jf,j,x,a1,bi] [2,52,25,65,-36,20,hz,65,8,-12,4,12,24,8],p [d5,a4,g,aB,S,r,q,iW,aR,b,a1,b9] [2,18,65,32,45,65,108,9,6,12,24,15],p [d5,o,bi,q,r,lu,b9,g,l,S,x,f,a1,a4] [4,17,16,415,130,24,65,130,24,154,24,25,48,48],p [d5,Ij,S,bi,aS,l,xn,d,r,g,x,j,a1,a0] [2,39,-40,8,32,40,-32,36,104,104,12,24,24,80],p [d5,fE,j,a8,S,ad,i,a4,aB,b,xn,aS] [6,195,72,72,296,484,296,108,520,36,h5,-592],p [d5,S,aB,g,bA,a8,r,b,jf,i,aS,a1,j] [2,12,65,65,-36,12,65,12,-12,12,-24,12,24]]
@[reducible] def c30:List FQ.C:=[p [b4,g,Iy,S,l,r,d,aK,SX,j,bi,b,t,a1] [3,MS,0x12a90f650011f45bdd1cc6dd910,-0x244a7d19d02ca253f80ef9a8d8,0x22ccc7f669fc38b21002a84bc40,MS,yU,0x4b2fab70a93feb662b6e8754bc,0x20882024ccf96e8cd081b8b1368,0x1de29245adb490b57098ea2b8f0,bU,qg,0x3c4641a466c862eeb74b9c58818,w3],p [b4,a8,S,o,b,qx,bW,aL,Iy,C,q,a1,SY] [1,yW,yW,0x101e34393fb05f81660eea7f0,bM,0x12897319c4b494a2c63043119f0,0x10356cc2ab11779dcf003a28cb7,bI,MJ,bU,0x204cd7b01e175cb34d10b8d3810,0x84cd1cac97637bbfab73a011bc,DI],p [b4,j,S,l,bA,bi,r,Bj,g,x,b,a1,tj] [1,lg,J1,yQ,J2,yQ,yV,M4,yV,0x2584e343852d7da471542ca594,0xcf18464518d93d70c32cf0aeb4,bl,-0x6f7996f30ff6967dda38381b39],p [b4,g,S,ae,a8,r,d,aK,b1,j,hx,l,ai,Bj] [1,yV,J1,bM,bl,yV,bI,0x4b16682a3f51f5fd503fbdf904,0x1e868b9a018b78e9f6d7ec35568,lg,0x13e354e3b77ea83ed10918d65b4,yQ,yQ,M4],p [b4,bi,i,a8,b9,bW,j,aL,S,ae,q,a1,qC] [1,0xaf2c4563aebe082a205b117078,DA,0xc18314fead08f5f90cd193b178,0x5c6a2a3f3dabc777200eeabb00,w0,0xa67e894f0bcc538fd3ba1acb00,bI,li,bM,0x156a318e1c6b2c902c7116a6f88,0x579622b1d75f0415102d88b83c,fy],p [b4,b9,bi,xo,aL,bW,S,SZ,AU,x,V,a1,qC] [1,Mo,w1,0x26856fa98cf4016769656f5d100,bI,0x164dc0304af8bdff64883ca0ac7,0x18a1ceaac111d897dfb8dbc6300,0x62879c5359cf4549aeea79f100,0xa0619970b708aef584e7ef6000,bM,0x403e94aa554185b0855343f4e98,bl,0x7ae867d4120c8597c501200584],p [b4,S,i,bi,xo,x7,bW,aL,j,x,V,a1,jk] [1,0x3da89368a333734ec37d8048a8,0x7a4e3f2223ac2e34f0874a5360,0x1af2bd6aa2b9fc62d395e7fd0b0,0x19630e27785022e7c4ece040a08,DI,0x560fbcf41d7563dd93e7aa6e17,bI,0x55a1a457b5d6050797ad0d6760,bM,0x2fffeb3d376a53a094b0a4b20a8,bl,0x56a3879b49d10affae0dfc0f50],p [b4,Iz,jk,q,j,aL,bW,S,s9,hp,b,a1,qC] [1,0x4a135aa43f60d9a83398687a00,Mu,MO,KE,bI,w0,Mq,M3,sM,sO,bl,fy],p [b4,j,x7,U3,b,hp,d,f,i,S,aK,q,a1] [1,lg,DI,MJ,sO,sM,bI,tZ,li,-0x6f9e7bcdf06ea2b0989e77d5f8,0xe01b32b0392a27a09a57cbacf4,w1,bl],p [b4,q,aL,U4,a8,i,bW,j,x7,qC,hp,b,S] [1,w1,bI,jB,bl,li,0x20cf10583dfde715c46eae2b02f,lg,qd,0x42668e564bb1bddfd5b9d008de,sM,sO,bl],p [b4,t,j,S,a8,b9,bW,iZ,aL,hp,b,o,qC] [1,MI,Mv,N3,bl,DO,w0,jB,bI,sM,sO,w2,fy],p [b4,j,aL,iZ,a8,S,bW,t,b9,hp,b,o,qC] [1,Mv,bI,jB,bl,N3,w0,MI,DO,sM,sO,w2,fy],p [b4,ip,j,bA,q,b9,g,r,b,tj,l,S,a1,bi] [3,KS,N0,-0x6d298c5a71ede1819de96e669f,MW,Mm,MC,MH,qg,-0x24632fcd3c336032fa788ce9cb,Mj,MF,w3,bU],p [b4,h2,ip,U7,bi,j,S,r,g,l,aR,b,a1] [3,-0x12a0996105f3f22f904b02e2f76,0x4b09c6870a5afb48e2a8594b28,0x6fc397e47b62253a77920a46f4,bU,0x2bdb05423d20d55cbf8b2b746d8,-0x6f5443a0da879d9cdab752f400,0x197bb2b6ab52bc95c22de0cb928,0x101a79e5ca075d2ca5d8d5a22d8,0xba5e0a27e4e298e5bd5fac3f28,bI,qg,w3],p [b4,g,xq,ae,h2,q,aR,tr,r,i,S,a8,a1,C] [1,Me,0xe86f147c36ec5cbc4a230e104,bM,0xd358501cc0f28c3ddeb67fc42e,0x11958bcbaee985c9043c5b33000,yJ,lg,Me,DH,DH,DH,0xa2dce27fb23c0d4f4b18f07bb4,jB],p [b4,g,o,aL,bi,b,U8,S,r,tr,h2,b9,q,a1] [9,MZ,yT,MM,yT,Na,0x80fdce6aad1f7f1ce0cf46038c0,0x29fe38c25c6dc7637a3fc63a294,MZ,0x882ccc6279df365d3f6305926d4,-0x2089a51481f27dea53ec561ea9,0x10441012667cb7466840dc589b4,0x6ff65c5e006bba272eaca931660,0x9e1e2f534a7a7ca7f04f7ffb754],p [b4,xq,h2,i,IH,b,jk,S,aL,C,q,a1,a8] [1,fy,0x127007f45fc32eaa1b26a293ac7,M1,0xa61ff02603d2844052abf81900,bM,0x817459c724bc0d8379e482c300,0xa620f491929236b0d2bebfaf00,bI,bU,0x1845b047e50b4c3a96d87f91d00,0xf46c9ce61691d0e0c424df7db4,M1],p [b4,xq,aR,a8,q,IH,S,i,Ug,C,b,j,h2] [1,fy,yJ,bl,w1,MV,li,li,qd,bU,bM,lg,0x2360a426c8b373b28d430accc2e],p [b4,h2,aL,xq,q,ig,Bb,j,a8,C,b,jk,S] [1,w0,bI,fy,MO,M3,DO,KE,bl,bU,bM,0xb8d4547e7b578eee401dd57600,Mq],p [b4,g,b9,q,tr,h2,Bb,r,j,aL,C,b,S,a8] [1,fy,0x18e280732d4a891e81553318fc,DL,M2,0xc83970931a38f7d0f97100ebf,bl,fy,0xc50f38a6b39e8a935dd4f3e200,bI,bU,bM,ob,bl],p [b4,g,b9,tr,iZ,S,h2,a8,r,o,aL,C,b,t] [1,fy,MD,MA,MQ,MT,Mr,bl,fy,MU,bI,bU,bM,ML],p [b4,g,h2,aL,tr,S,o,b9,r,iZ,a8,C,b,t] [1,fy,Mr,bI,MA,MT,MU,MD,fy,MQ,bl,bU,bM,ML],p [b4,h2,g,a8,ae,q,r,S,hx,l,aR,b1,j,b9] [1,-0x56ce84ea90d02ab0ed32,fy,bl,bM,0xccc17a61ac95c1b6a6ed80666e,fy,ob,0x12b94b4eab8af7db8a74e8baf36,0x127b7d3a344783aa8a4f6f4582,yJ,jB,0xe3dd095d0ac06604ef0402ab2e,0x1f0baa313eb7b50204c502dad2],p [b4,ip,bi,q,r,s2,b9,j,l,S,g,b,a1,aL] [3,KS,bU,MW,MH,M0,Mm,N0,Mj,MF,MC,qg,w3,Mh],p [b4,j,S,Uj,a8,bW,l,h4,i,ai,b,a1,aL] [1,0x48a2b666d129dcfad72af46514,ob,yX,ob,Ms,qf,fy,od,bU,bM,DJ,bI],p [b4,S,j,o,aL,bW,a8,i,Ib,ai,b,xn,qC] [1,li,0xb9f0973e7cb59d1522cd075b28,qf,bI,0x229e932d445ab05a8a6332ec0c7,bl,od,MV,bU,bM,qd,fy],p [b4,g,aB,bA,a8,ai,r,b,tj,i,S,aS,a1,j] [1,fy,0x3e1754627d6f6a04098a05b5a4,J2,Dy,bU,fy,bM,-0xc210fef14112010fe282ef899,Dy,Dy,-0x3d6ad707e50d0502ecfa20d378,0x10c890ab979f7c8b6a28988d464,lg],p [b4,j,g,Up,x,h2,S,r,a8,i,aR,V,bi,o] [1,0x596df7abb57ec3a96f6860f244,fy,yX,bM,0x7c2ea86e2c59e97742e95a7e16,ob,fy,bl,0x5b72c29e6c34820a1c3d05d824,yJ,0x5dd052d9e95f039969ed550ad8,DJ,0x10cb4144e454e6ae983d6c8d30],p [b4,g,a1,j,a8,aB,s2,r,i,S,aS,b,bi,aL] [3,DK,0x30150a3129dbab7cfef8da0d454,N1,0x49fb03feef7d365a676fb468c8,yX,M0,DK,M5,M5,-0x6fab8ae40ecdca60d6d06f28b8,qg,bU,Mh],p [bj,an,C,d3,q,d,r,g,j,b,a1,bc] [1,KI,fZ,rh,yO,dN,gy,gy,0x13a6e6314a73a5551ed870a8f6,bk,dG,iK],p [bj,bi,da,j,a8,h4,d,Bl,i,ai,b,a1,bc] [1,KT,yL,Dz,KT,sL,dN,sK,0x104426cde5335dd6b76bb31114,0x1a61c45e1c9049671a6b6ff25e,bk,0x1f2257ced7027825ab4c2f0676,iK],p [bj,xr,xd,j,aS,iX,d,i,ai,b,a1,bc] [1,yH,fL,yP,J0,i1,dN,fL,fZ,bk,dG,iK]]
@[reducible] def c31:List FQ.C:=[p [bj,j,xe,iV,bi,h4,d,a8,i,ai,b,a1,bc] [1,Dz,yL,sK,oa,sL,dN,oa,fL,KU,bk,fL,iK],p [bj,xr,iX,j,Bl,iY,d,l,C,b,a1,bc] [1,yH,0x4b527a811e63cb67eddf543f00,yP,sN,fL,dN,jA,0x16d5540627fa6c9ffb2fe5b630,bk,dG,iK],p [bj,x,l,d3,C,IJ,d,i,j,iX,a1,bc] NH,p [bj,g,q,d3,C,iY,d,r,j,i,b,a1,bc] NI,p [bj,iY,xr,aS,j,h4,d,i,ai,b,a1,bc] [1,KR,KJ,J0,o9,i1,dN,fL,fZ,bk,dG,iK],p [bj,xr,oH,j,C,jR,d,l,i,b,a1,bc] [1,yH,i1,yP,fZ,fL,dN,jA,sN,bk,dG,iK],p [bj,x,l,d3,C,IJ,d,i,j,oH,a1,bc] NH,p [bj,g,q,d3,C,jR,d,r,j,i,b,a1,bc] NI,p [bj,Ih,j,l,aS,Ii,d,r,g,C,b,a1,bc] [1,sK,Dz,yL,-0x13c29ed6f0b16fd9855e2a8774,yL,dN,sL,sL,fZ,bk,dG,iK],p [bj,s8,xh,i,j,d3,d,o,C,b,a1,bc] [1,i1,yK,0x3afc4cab938609bf0b00328814,0x481c4d6b25ca4185de35281800,sL,dN,jA,fZ,bk,dG,iK],p [bj,g,d3,i,j,xi,d,r,o,C,b,a1,bc] [1,gy,rh,yO,0x2779d2328cdd1dbe6403c09ace,KI,dN,gy,yO,fZ,bk,dG,iK],p [bj,a8,j,g,ae,hx,d,r,ai,dI,d3,b1,bc] [1,dG,o9,i1,bk,dG,dN,i1,KZ,Dw,sK,0x3a71a95a6fd33ea59eeb74a71c,iK],p [bj,S,l,Bm,C,d,r,j,g,bi,b,a1,bc] [1,xy,rg,yF,Mk,dN,sJ,o9,sJ,rg,bk,dG,Dx],p [bj,a8,i,C,b9,gQ,j,dP,S,ae,q,a1,qD] [3,i2,i2,DM,0x18926ed94bfdd8ae49eefc9a80,tY,0x2c53e0505d6dd7cd9516900e80,ri,0x4e88d66b93384e220e04111e00,i2,0x89cb855869758be75b2bb50200,0x933bb5cae98d540bdd96d6efc8,i3],p [bj,q,jk,b9,j,gQ,S,dP,C,b,a1,qD] [3,0x802871990af803b8fabd7e6500,0x9a313bf5e7d882e606e369d00,0x13c0e4f99cbf149719b7e14c00,0x1ddf42b14fb18b8804713e2300,tY,0x44e5c2ac34bac5f3ad95da8100,ri,lh,i2,oc,i3],p [bj,S,dP,Ut,a8,i,gQ,ig,q,C,b,Bn,qD] [3,0x734b0b0b160233228de901ae24,ri,0x101b536f65050c3173b48bd4f6c,oc,0xe4e9940904579ddf4b74274260,0xdccbbdeb97bd41efaa5ccab6b9,0x266e2a2f35c5c2de1ed31a820c,0xd4fbe427220533c5f9e3c01430,lh,i2,0x24c2349f82c9e5007fe4f09024,i3],p [bj,t,j,S,a8,b9,gQ,iZ,dP,C,b,o,qD] [3,MK,M6,MP,oc,Mz,tY,DM,ri,lh,i2,MR,i3],p [bj,j,dP,iZ,a8,S,gQ,t,b9,C,b,o,qD] [3,M6,ri,DM,oc,MP,tY,MK,Mz,lh,i2,MR,i3],p [bj,ip,j,bA,q,b9,g,r,b,x6,l,S,a1,C] [3,yG,Mc,By,Ma,yI,KP,KW,i2,Bz,KN,yN,oc,lh],p [bj,hv,ip,Uv,g,j,S,r,C,l,aR,b,a1] [1,-0x8ce126b00c72223a92b955804,rg,yF,0x6854420b0036cb31edbc42800,0x13a88782529fa6304ba0279a00,xy,0xd23148d266140a51c49d2ba00,fZ,0x69dd06c765dd3f1fd6e0e9200,lf,bk,dG],p [bj,g,b9,b3,o,aR,sc,r,i,IK,bi,S,a1,C] [1,gy,0x2c065bd0c529523d09c132df0,bk,0x122aa7437b4b8a5e4a6e0026ea,lf,0x2661b13efcc78563c4291bdbfa,gy,0x10826285b42d9c534fb0b05bfc,0x2661b13347a876a58e24fd37cc,0x1a844bdc71dee0afabd4fcaee,rh,dG,0x59f8a4637c2feb2cd8b28db566],p [bj,xs,aR,sc,Bp,a1,q,b3,C,hv,S,i,a8] [1,gy,lf,o9,0x1a2d6dfa0a2d21334986ca5200,oa,jA,bk,fZ,0x322af79e8266e5e508452f4dfc,fL,fL,fL],p [bj,g,aR,o,bi,b,IK,S,r,sc,hv,b9,t,a1] [9,Md,ri,lh,lh,0xe749d9f0dbc4c4590a551eb80,0x3949ee73610d1064af7ab216580,0x3b6050444ca85c642fce37b5f2,Md,0x178cb0d4a85c907edc9a0e2eaba,-0x167e2918df0bfacb362ca36d598,0x72bc3808eb17296f2e2f3a52d6,0x1873e63a19385041f46f91f0488,0x1c827beffca6448692969d6bad8],p [bj,xs,hv,i,Bp,b,jk,S,dP,C,q,a1,a8] [1,gy,0x1a20572ba2e9ed2643d9c9a47b,KH,0xeb1b61dc345d91ea45b32e080,bk,0xb7bb7dc46e74814a52b977180,0xeb1e4f23f80d1f6b4d5c39880,dN,fZ,0x2272c9ebdc3fe68dce8da4e480,M8,KH],p [bj,r,S,a8,xs,sc,aR,t,hv,ig,b,g,C,Uw] [1,KY,dG,dG,0x2321755e641775eda65384f266,0x82db75f646fd0570f3d6ad47d0,lf,0x30e96f34a199dfe9d43a117d90,0x632de87330c96c905d76700e2c,0x23f6acbf3dba2717e32a7f76f0,bk,KY,fZ,0x7a9c6eb7590dab90caeefa57f8],p [bj,xs,aR,a8,q,j,Bp,S,i,Bn,C,b,hv] [1,gy,lf,dG,0x3a2f3dfd4ebfd04d49058c860c,M8,0x55e712521ac5965d13c2e9c524,0x266e5903b200bbb62f4dab3a0c,dG,0xc40bc352b98a1aad54c50300c,fZ,bk,0x4aac7008d998293ab2ddcfae14],p [bj,g,b9,sc,iZ,S,hv,a8,r,o,dP,C,b,t] [1,gy,M7,KQ,Ml,Mn,KM,dG,gy,Mt,dN,fZ,bk,Mp],p [bj,g,hv,dP,sc,S,o,b9,r,iZ,a8,C,b,t] [1,gy,KM,dN,KQ,Mn,Mt,M7,gy,Ml,dG,fZ,bk,Mp],p [bj,ip,g,q,r,tm,b9,j,l,S,C,b,a1,dP] [3,yG,KP,Ma,KW,Du,yI,Mc,KN,yN,lh,i2,oc,Dv],p [bj,S,bi,Bm,l,b,d,r,g,C,j,a1,bc] [1,xy,rg,yF,rg,bk,dN,sJ,sJ,Mk,o9,dG,Dx],p [bj,qD,j,a8,S,gQ,i,dP,aB,ai,b,a1,aS] [3,i3,DE,DC,DC,tY,DC,ri,qe,lh,i2,0x7aa946f19d8f7b5d93a7da5548,-0x1579c49486b1659744f0ba71490],p [bj,g,aB,bA,a8,ai,r,b,x6,i,S,aS,a1,j] [3,i3,yM,By,tX,lh,i3,i2,Bz,tX,tX,-0x123651dbaa99aed01f1efce4c40,Mw,DE]]
@[reducible] def c32:List FQ.C:=[p [bj,j,g,IL,C,hv,S,r,a8,i,aR,b,bi,a1] [1,KK,gy,yM,0x2378ae990a4d4c11f9688d40a8,KO,rh,gy,0x1a6bd87aa04349c9bc4239b0ba,rh,lf,bk,yO,KV],p [bj,g,aS,j,a8,aB,tm,r,i,S,x,V,bi,dP] [3,i3,-0x9b55a29cb34afeaf59661dc320,DE,oc,yM,Du,i3,tX,tX,i2,0x97d72a93a7ccecac8b73a64cc0,Mw,Dv],p [bj,g,S,j,Bm,ae,l,d,r,ai,hx,a8,b1,bc] [1,sJ,xy,o9,yF,bk,rg,dN,sJ,rg,0x35fdfd6f18c8475a035102b318,dG,0x5ed8e6510b2f4e0eea5832ac30,Dx],p [bj,qD,i,S,UC,gQ,b1,bi,dP,ae,ai,j,a8] [1,gy,fL,fL,qe,0x3117c6e430b87d4f8e30f8877b,i1,oa,dN,bk,KU,o9,dG],p [bj,ai,S,l,bA,ae,b9,hx,r,j,g,a8,b1,x6] [3,Mb,yN,yG,By,i2,yI,My,i3,Mf,i3,oc,MG,Bz],p [bj,t,aR,l,hx,ae,S,r,j,g,a8,UD,b1,hv] [1,0x5924d8db59229549f775c255e8,lf,0x2aee3af49f51d75ed5eecb6888,0x3c988b397ece1995a72fa36304,bk,-0x9e97600a134bc34a295a7f8ec,DB,o9,DB,dG,0x2104c4f3fe1d1b2a3359236f9c,yS,-0x16032dffccd2c69af0e8d6b7dc],p [bj,S,aR,IL,ae,bi,hv,r,a8,i,j,t,ij,g] [1,rh,lf,yM,bk,0x2c1628bf7fbf8c008d8311ab36,KO,gy,dG,rh,KK,KV,0x221aabb738e06bf9bf79fb0c72,gy],p [bj,aR,IN,S,bi,IO,j,a8,o,qx,ij,hv,b] [1,lf,yK,sL,0x258f434dc7901e7241df96922c,DB,0x1f56ae32e965a0597c30d4a6d4,dG,0x85f3e7a5b97103031d9a5c3d4,0x228cdb48e1ff2a3b8bdb00cdd4,0x11bc574c8526a608fcb446a054,0x180f61d7a1a92fabd9b742e9d4,bk],p [bj,ai,S,l,hx,ae,tm,b9,r,j,g,a8,b1,dP] [3,Mb,yN,yG,My,i2,Du,yI,i3,Mf,i3,oc,MG,Dv],p [bb,t,C,an,jH,h,d,j,g,l,b,a1,gb] [1,0x55a398efea4848bbce11462f830,fq,oe,DX,0xf0f67a33c18d54f86ca0e9e9808,bJ,Nb,w6,0x15311d6ac723faffe10311010,d9,fp,hE],p [bb,C,g,d3,q,ic,d,h,j,i,b,a1,gb] [1,fq,i5,oe,F0,DT,bJ,sP,oh,N9,d9,fp,hE],p [bb,j,da,aS,Ba,h4,d,h,i,ai,b,a1,gb] [1,oh,DX,xw,oe,w6,bJ,fP,f2,fq,d9,fp,hE],p [bb,sd,xd,j,aS,iX,d,h,i,ai,b,a1,gb] [1,w4,f2,w7,xw,i5,bJ,fP,f2,fq,d9,fp,hE],p [bb,aS,xe,iV,j,h4,d,h,i,ai,b,a1,gb] [1,xw,DX,oe,Nb,w6,bJ,fP,f2,fq,d9,fp,hE],p [bb,sd,iX,j,Bl,iY,d,h,l,C,b,a1,gb] [1,w4,0x3d240e0c4d217465887a7e784c00,w7,qh,f2,bJ,fP,i6,0x6976d7a407df8e9163a18dfa9b60,d9,fp,hE],p [bb,x,l,d3,C,Br,d,h,i,j,iX,a1,gb] Fb,p [bb,g,q,d3,C,iY,d,h,j,i,b,a1,gb] NJ,p [bb,iY,sd,aS,j,h4,d,h,i,ai,b,a1,gb] [1,DY,DS,xw,oh,i5,bJ,fP,f2,fq,d9,fp,hE],p [bb,sd,oH,j,C,jR,d,h,l,i,b,a1,gb] [1,w4,i5,w7,fq,f2,bJ,fP,i6,qh,d9,fp,hE],p [bb,x,l,d3,C,Br,d,h,i,j,oH,a1,gb] Fb,p [bb,g,q,d3,C,jR,d,h,j,i,b,a1,gb] NJ,p [bb,g,aS,sd,j,jR,d,h,i,ai,b,a1,gb] [1,i5,-0x896867bf55ee434407bea5ba3b60,DS,oh,DY,bJ,sP,0xfeecf0ede312b4c9d686c504800,fq,d9,fp,hE],p [bb,s8,sd,j,C,xh,d,h,l,i,b,a1,gb] [1,i5,w4,w7,fq,f2,bJ,fP,i6,qh,d9,fp,hE],p [bb,x,l,d3,C,Br,d,h,i,j,s8,a1,gb] Fb,p [bb,g,It,d3,C,xi,d,h,j,i,b,a1,gb] [1,0x94cf79dcdc0611979edef1c1600,oe,0x156399f49fe04930338c10c7a08,fq,0x6a1d7711070ca33237a7d343200,bJ,0x1065a1428616d9e28a02cfab1210,0xbf8693aa4748b80c25dc1573600,0x154e68d73519253533ab0db69f8,d9,fp,hE],p [bb,Iu,d3,i,C,g,d,h,j,o,b,a1,gb] [1,DT,oe,0x227e1bc2c5858553049f22e063f8,fq,i5,bJ,sP,0x2d219e6ff6a87e8073c2335c3000,F0,d9,fp,hE],p [bb,a8,j,g,ae,hx,d,h,ai,i,UP,d3,b1,gb] [1,fp,oh,lj,d9,fp,bJ,Ng,Nc,i5,0x2a5cee8e33962d01020de13dbfc,DV,0x9de6823252b2b5d5a094880b709c,hE],p [bb,t,S,ip,Bs,C,d,l,j,f,UQ,b,a1,gb] [1,0x129edcc16bb3d374d9cb2fc51030,-0x1146d5e824f27f60bb99ce0aac18,0xcd94c7029eb9d7e01f85f639408,0x7885d5a8962a3c79b640f67d40c,fq,bJ,N7,0x1e2073c86842b05faf8e8dc17c20,N7,0x185f7f8cdd48f829cbaeae99a828,d9,fp,0x2291a79869a2e4312a9775488111],p [bb,S,UR,h,C,q,j0,g,a8,j,i,b,a1,hy] [1,DV,DZ,Ng,fq,Nc,0x7fa0eea3c4a94eb9046eb4e3611,lj,DV,0x54fed73e3411af7a892a01debec,w6,d9,0x52eea0186b3a892e0ba4db0d864a,bJ],p [bb,j,S,ip,bA,C,t,l,Bs,g,rJ,b,a1,xt] [3,0x20c7494f88285d06040b6ec2f3f0,-0x170778b39687a415ad7d4cdf4410,sP,xx,lk,0x94f721f1ae7eb4b89fe8771400c0,0x2c5175a1bf8b0e70ddbbee8c3840,0x261d84ac83631fbb2a97ff82f42c,0x1f08d939ce7668c8b0d7a296f010,0x4b5a4edb8e0177398e9391232850,gW,hF,-0x360e51954370112d319418e0c635],p [bb,a8,i,C,b9,j0,h,j,hy,S,ae,q,a1,lC] [3,N6,N6,z6,0x13ef7f51fa288da61f15972c1e00,F2,sS,0x23df42b124877375927324761a00,rj,z5,gW,Nn,0x104c1f67c8b587d12e4f886d32d02,jC],p [bb,b9,bi,xo,hy,j0,h,S,UV,UW,t,b,a1,lC] [3,f2,fq,0xb9354f141698a26b4af27b27ed60,rj,0x4d15d1c3990e55e62898e257b5eb,sS,0x5514b7c9895841a69437d0fd1a00,0x154589907ee7365ab549e09cea00,0x2289b29ac5dfa80267396b822800,Nk,gW,hF,0x1a959209210e88508e61e041b4f4]]
@[reducible] def c33:List FQ.C:=[p [jj,C,D,h3,aa,dr,d,bh,ae] [1,12,-65,6,124,6,18,6,6],p [jj,D,b,aa,d,F,gK,t,bh] [1,-65,6,136,18,12,12,24,12],p [jj,xb,D,d,dr,i,b,aa,fM] [1,12,-77,18,12,12,6,124,12],p [jj,dr,hf,j,h3,d,q,y,b,aa,hg] [1,12,12,12,53,18,65,41,6,71,65],p [jj,hf,j,h3,q,d,dr,y,b,aa,hg] [1,12,12,53,65,18,12,41,6,71,65],p [jj,hf,y,D,d,q,dr,j,b,h3,hg] [1,12,112,71,18,136,12,12,6,124,136],p [jj,hf,y,D,dr,d,q,h3,j,b,hg] [1,12,112,71,12,18,136,124,12,6,136],p [jj,dr,g,a7,aa,ae,d,r,h3,ij,j] [2,24,65,89,29,12,36,65,24,154,130],p [jj,D,l,y,ha,d,i,b,bh,h4] [3,77,372,372,bu,54,1152,18,36,136],p [jj,h3,bh,d,aa,dr,b,Sv] [2,12,12,36,248,12,12,65],p [jj,j,g,d,r,dW,b,bh,Sw] [2,248,24,36,24,200,12,24,59],p [hw,q,an,d3,o,d,r,g,i,b,bh] [2,219,41,77,17,36,65,65,17,12,24],p [hw,o,da,j,Ba,h4,d,i,b,bh] [1,248,77,260,59,71,18,384,6,12],p [hw,xc,xd,j,l,iX,d,i,b,bh] [2,71,hi,48,496,24,36,gs,12,24],p [hw,j,xe,iV,o,h4,d,i,b,bh] [1,201,77,59,248,71,18,384,6,12],p [hw,xc,iX,j,l,iY,d,i,b,bh] NK,p [hw,iX,d3,i,Ig,d,x,j,l,ai,bh] [2,24,hi,472,65,36,12,48,472,24,24],p [hw,g,q,d3,j,iY,d,r,i,b,bh] NL,p [hw,iY,xc,l,j,h4,d,i,b,bh] [2,200,59,496,24,24,36,gs,12,24],p [hw,xc,oH,j,l,jR,d,i,b,bh] NK,p [hw,x,oH,d3,j,Ig,d,Sx,o,dr,i,V] [2,12,24,hi,520,65,36,24,472,24,472,48],p [hw,g,q,d3,j,jR,d,r,i,b,bh] NL,p [hw,Ih,j,g,o,Ii,d,r,aS,b,bh] [1,59,30,71,77,77,18,71,-113,6,12],p [hw,s8,xh,i,j,d3,d,o,b,bh] [1,12,65,313,hi,71,18,248,6,12],p [hw,g,d3,i,j,xi,d,r,o,b,bh] [2,65,77,236,219,41,36,65,236,12,24],p [hw,d,aB,t,b3,qv,j,bh,fE] [2,36,hi,592,12,296,U,24,65]]
@[reducible] def c34:List FQ.C:=[p [l,t,dV,Og,d,gm,r,FV,b1,FW] NM,p [oq,gm,r,d,dV,t,FV,Oh,Oi,FW] [6,-6,2,6,2,14,12,6,16,1],p [l,t,OC,d,gm,b1,r,iQ,dV,qt] [6,14,10,6,-6,10,2,12,2,1],p [oq,gm,t,OD,d,dV,r,iQ,OE,qt] [6,-6,14,16,6,2,2,12,6,1],p [b1,r,gm,Ae,t,Af,dV,iQ,qt] [7,2,-3,3,5,1,2,6,1],p [gm,C,rL,t,dV,r,iQ,rM,oq,qt] [-4,24,20,56,8,8,8,4,24,-1],p [dV,b1,Af,iQ,r,rM,l,gm,t,qt] [2,10,10,12,2,6,6,-6,14,1],p [gm,t,dV,rM,rL,r,iQ,oq,C,qt] [-4,56,8,4,20,8,8,24,24,-1],p [dV,iQ,rM,b1,r,t,Af,gm,l,qt] [2,12,6,10,2,14,10,-6,6,1],p [R5,gm,l,t,d,dV,r,b1,iQ,tc] [10,-6,6,14,6,2,2,10,12,1],p [t,gm,R6,d,oq,dV,iQ,Gi,r,tc] [14,-6,6,6,6,2,12,16,2,1],p [dV,t,l,r,b1,iQ,As,rM,gm,tc] [2,14,6,2,10,12,10,6,-6,1],p [t,gm,b1,R8,l,r,dV,iQ,As,tc] [14,-6,10,6,6,2,2,12,10,1],p [t,gm,dV,b1,r,Ae,iQ,As,tc] [5,-3,2,7,2,3,6,1,1],p [l,t,dV,b1,d,gm,r,B2,S5,x5] NM,p [t,dV,l,b1,r,B2,I6,rM,gm,x5] [14,2,6,10,2,12,10,6,-6,1],p [gm,t,dV,oq,S6,r,S7,S8,I7,x5] [2,14,2,6,4,2,8,6,2,-1],p [b1,gm,dV,Ae,r,B2,x5,t,I6] [7,-3,2,3,2,6,1,5,1],p [t,gm,l,SS,d,ST,r,b1,dV,Iv] [7,-3,3,1,3,5,1,5,1,6],p [IB,fT,IA,IC,U0,xp,ID,U1,U2,Iv] NN,p [r,gm,U9,Ua,t,Ub,Uc,dV,I7,Ud] [8,14,11,36,20,28,12,8,14,38],p [IB,fT,IS,IC,V0,xp,ID,V1,V2,V3] NN]
@[reducible] def c35:List FQ.C:=[p [bb,S,i,bi,xo,IR,j0,h,hy,j,t,b,a1,jk] [3,0xd4e5169d50dfc92d39a22107408,0x1a98a99e2616a266973a138db7e0,fq,0x9ea2d49ffa923430c568ce323b58,0x1fe59a81c335da466779dfe67fe8,0x129d42a593bb3023d09ac4fea9fb,sS,rj,0x12983d683a55983669d4decfbfe0,0x46ef6c6b64da1351825b53a33770,gW,hF,Ne],p [bb,a1,jk,q,Iz,hy,j0,h,S,s9,C,b,UX,lC] [1,fp,0xaa287b42c682c8ca527a8100800,0x1a9156c30a9957d9429014605000,0x5511b220981cc85d995a3de6600,bJ,0xd497ee19d2e4992d3dbd7363ff9,fP,0x7f9fa2327a74649b85cd620d500,0x2a88d9104c0e642eccad1ef3300,fq,d9,0x2412b9f2a1d2277ac3fa57500,lj],p [bb,i,F,q,a8,hy,j0,h,S,a1,C,b,Bt,lC] [1,f2,Nh,i6,f2,bJ,F1,fP,f2,rm,fq,d9,oi,lj],p [bb,j,IR,V4,b,C,d,h,f,i,S,gb,q,a1] [1,oh,DW,Ne,d9,fq,bJ,fP,oe,f2,-0x7f811105a6ecec626b33e40ac08,0xff41de8d49b82fc00ca55b480f1,i6,fp],p [bb,hy,V5,a8,j,j0,h,q,Bn,lC,C,b,S,i] [1,bJ,0x8c58bae742c0855c82070effa581,fp,0x559613833e84f1bebdc029a5ae56,0x6adb7c4389200b3ccfa8b64efc4f,fP,0x46b1c7e2fbd1526b53abb1fd7b2b,0x217de96bc4cfce056bf3f58d232b,lj,fq,d9,0x36c2f8d41da0271eb64345ad332b,fp],p [bb,t,j,S,a8,b9,j0,h,iZ,hy,C,b,o,lC] [3,Ns,Ni,Nr,hF,Nq,F2,sS,z6,rj,lk,gW,Nt,jC],p [bb,j,hy,iZ,a8,S,j0,h,t,b9,C,b,o,lC] [3,Ni,rj,z6,hF,Nr,F2,sS,Ns,Nq,lk,gW,Nt,jC],p [bb,ip,j,bA,q,b9,g,h,b,xt,i,S,a1,C] [3,N5,Nj,xx,sQ,w5,rk,Nl,gW,Bw,rk,rl,hF,lk],p [bb,se,aR,C,b9,q,ip,S,h,ae,j,a1,IW] [3,-0xff81e9917b77a5e5a4c02df5cc7,bJ,z6,w6,sQ,jC,rl,0x2d32301f384fd6ada4585c6ef848,gW,0x1d38c3852556ae4c00a51b866804,hF,0x17f42dc71989b1d6371745aaebf4],p [bb,bi,aR,se,t,g,S,h,V7,IW,b9,b,a1,o] [9,lk,rj,-0x27fdc3cd61f806ad09692b2fd2405,0x31855062c8d8d370b2e226edc3bd4,0x2fd867c2a4d0c7699b36cfd9bfdc,0x2fe4536330e0cba6cb256193506c,0xb76ef8204dc04b72883fe526a8b4,0x1af7ca2d78101d02860fd779c7ec0,0x56f46fdbd1225df3b51c9482bd724,0xb3e68bf9fd51aff2d95fbb117384,0x2c8eeaa5776b10ee0d72dd07f7d6,0x31a47f43ef5ef9e4533f1150d0906,0x1bbf6e8c822437cc825c2ffc74a44],p [bb,ip,b,g,q,S,C,i,h,se,aR,V9,a1,j] [3,0x7f568ee13ba8c3d5dc62fd83c00,gW,Nd,0xfead1dc2775187abb8c5fb07800,-0x7f568ee13ba8c3d5dc62fd83c00,lk,Nd,0x2d362f5088674788ef2557151830,-0x1543b86dab7383eba8abe2fa74ef,bJ,0x7f965217dc8f00a8b29c574e40c,hF,0x2fd959150af574de53c28bc9fc00],p [bb,aR,i,Va,a1,Vb,a8,h,q,se,C,b,S,j] [3,bJ,z5,jC,0xc8f378869cded42087b7c14ed302,0x779cfbebdcf351e4ba818b08b400,z5,sS,Nn,0x7a4575e090e3ab26d0bc5d766311,lk,gW,z5,F4],p [bb,ip,g,q,h,Bv,b9,j,i,S,C,b,a1,hy] [3,N5,rk,sQ,Nl,DQ,w5,Nj,rk,rl,lk,gW,hF,DU],p [bb,j,Ve,Vf,C,a8,j0,i,bi,hy,S,b,a1,h] [1,oh,oi,lj,Nk,qh,F1,f2,i6,bJ,f2,d9,0x1dc7f460529e17a4f0302ea9ee56,fP],p [bb,o,aS,a8,hy,j0,h,S,i,Bt,x,V,bi,lC] [1,Nh,-0x330cb2589209dd3d48831e76c256,fp,bJ,F1,fP,f2,0x2a89cd60983c1eb1a2a23fece400,oi,d9,0x1b1cd433954e80be99bcbcc20a56,rm,lj],p [bb,g,aS,bA,a8,ai,h,aB,xt,i,S,b,a1,j] [3,jC,-0x1f1283707ef0c567dcddcd3d2f240,xx,DR,lk,sR,DZ,Bw,Nf,DR,gW,Np,F4],p [bb,aS,g,Vl,x,se,S,h,a8,i,aR,V,bi,j] [3,-0xc8fb79e72316c2e53abb1ba48aae,jC,0x27def9a774ecb034b7d0db48743c,gW,0x1a94a65b47421c539a4ebdc2e359,rl,sR,hF,0x1fe993b7473b310577741079b018,bJ,0xe0dfb3e2ae5dd8789edaa5d35e96,0xf8cbe04941af9b8a22ee912892de,0xfefc85ba9c350e6f9b7e059c3c4],p [bb,g,aS,j,a8,aB,Bv,h,i,S,x,V,bi,hy] [3,jC,-0x10b6f19fe3b4be8926d1733c7f712,F4,hF,DZ,DQ,sR,Nf,DR,gW,0x108bead8a234a88ad56ab811bd2d2,Np,DU],p [bb,ai,S,g,i,ae,h,d,Bs,j,hx,a8,b1,gb] [1,0x54e45f40d270828e92eca902800,-0x2a722fa06938414749765481400,0x7f96620ca769f0f3fa23c780c00,0x5524326c3e31afacb0ad72ff800,d9,0x11b932bf89609becc44e824f1c10,bJ,0x2a8770b29eda558d90dec7c4c04,oh,0x5ae80539e903793896cea0826a56,fp,0xa8885e5efa694b3904cc39fca0ac,0x55241bc2ce4ed989c92a3c350e1],p [bb,lC,S,i,hx,Bt,j0,h,b9,hy,a8,ae,b1,ai] [1,lj,f2,0x8823706992948f11550c03ec400,0x4fbeab394946ac330ce67afb9256,0xe594de07502fafbd42e0e95a400,0x16dbde3efff70451b1180b5da5f9,fP,0x440f2cb3fe25ab811aa2ff5c400,bJ,fp,d9,No,i6],p [bb,ai,S,i,bA,ae,b9,hx,h,j,g,a8,b1,xt] [3,sQ,rl,rk,xx,gW,w5,F6,sR,F3,jC,hF,F7,Bw],p [bb,ai,aR,i,hx,ae,b9,S,h,j,g,a8,b1,se] [3,sQ,bJ,rk,F6,gW,w5,rl,sR,F3,jC,hF,F7,-0x145c065924e03c7f1814cf],p [bb,ai,S,i,hx,ae,Bv,b9,h,j,g,a8,b1,hy] [3,sQ,rl,rk,F6,gW,DQ,w5,sR,F3,jC,hF,F7,DU]]
@[reducible] def c36:List FQ.C:=[p [db,K,l,g,aV,AE,d,h,j,a3,x,t,f,ar,dx,jM,rX] [5,55484,jv,j6,93696,26529,lP,l0,tx,54080,81120,25152,lL,lN,36944,lI,lH],p [db,K,l,g,fB,dx,d,h,j,a3,x,b,f,an,b8,jM,oC] [1,-3052,39176,19588,19950,dd,3282,30844,17026,8332,12498,3726,bY,15422,21968,dd,ds],p [db,K,l,g,aV,dx,a3,h,j,b8,x,V,f,AG,an,jM,lA] [3,23164,149848,74924,25740,18369,47736,76372,72028,fu,f8,45864,dE,dz,25316,dA,106806],p [bt,K,l,g,dx,d,r,j,a3,x,V,f,GG,jN,oE,aK] [5,BJ,dv,gV,y1,q6,gV,r3,dv,q4,lV,q2,167783377,q0,q1,q5],p [bt,K,l,g,dx,d,r,j,a3,x,V,f,aK,GI,s0,x0] [5,BJ,dv,gV,y1,q6,gV,r3,dv,q4,lV,q2,q5,y1,q0,q1],p [bt,K,l,g,GK,d,r,j,a3,x,V,f,aK,dx,oE,x1] [5,BJ,dv,gV,167783377,q6,gV,r3,dv,q4,lV,q2,q5,y1,q1,q0],p [bt,K,l,g,fB,dx,d,r,j,a3,x,b,f,aL,oE,jO] [3,-52658692,163108044,364462084,671133508,fa,66471354,364462084,hW,163108044,244662066,71781690,fg,416712096,fa,fe],p [bt,K,l,g,fB,dx,a3,r,j,aL,x,V,f,GN,oE,s1] [3,153499580,472345452,467541220,155737828,118086363,472345452,467541220,hW,gw,fh,784148844,fg,fe,fa,684946170],p [bt,tn,aL,ow,iO,aT,d,O,x3,b,f,B,dY,q,ht] [3,BF,399228888,BF,330997256,aD,83954562,448335824,812939640,fh,fg,fa,fe,3126331440,7839195],p [bC,K,F,g,aV,dx,d,r,o,i,b,f,AA,hM,jM,ar] [5,119872,239744,fY,hm,77472,l5,fY,sw,hm,ju,j5,53992,jp,jq,oX],p [bC,K,F,g,aV,dx,d,r,o,i,b,f,ar,AC,lz,rW] [5,119872,239744,fY,hm,77472,l5,fY,sw,hm,ju,j5,oX,77472,jp,jq],p [bC,K,F,g,aV,AE,d,r,o,i,b,f,ar,dx,jM,rX] [5,119872,239744,fY,hm,53992,l5,fY,sw,hm,ju,j5,oX,77472,jq,jp],p [bC,K,F,g,aV,dx,i,r,o,b8,b,f,AG,fR,jM,lA] [1,17568,35136,51760,52368,13092,84400,51760,136768,dl,dj,di,de,16016,df,75457],p [bC,j,b8,tn,aT,x9,dK,ow,O,b,f,B,bs,o,ga] [3,fX,jt,gU,446720,927936,774301,gU,1236672,gU,iD,iA,iz,1031424,-296448],p [bC,j,x9,aT,O,dK,b8,tn,ow,b,f,B,bs,o,ga] [3,fX,927936,446720,1236672,774301,jt,gU,gU,gU,iD,iA,iz,1031424,-296448],p [bK,K,F,g,dx,d,r,o,a3,x,V,f,AA,hM,jM,ar] [5,59776,lJ,gH,38976,oU,gH,gI,gI,lM,qY,oS,28216,oM,oL,oT],p [bK,K,F,g,dx,d,r,o,a3,x,V,f,ar,AC,lz,rW] [5,59776,lJ,gH,38976,oU,gH,gI,gI,lM,qY,oS,oT,38976,oM,oL],p [bK,K,F,g,AE,d,r,o,a3,x,V,f,ar,dx,jM,rX] [5,59776,lJ,gH,28216,oU,gH,gI,gI,lM,qY,oS,oT,38976,oL,oM],p [bK,K,an,g,i,dx,a3,r,o,b8,x,V,f,AG,fR,jM,lA] [1,8416,8752,25776,17696,6468,25872,25776,43568,bR,bQ,42800,bL,bP,96,bO,37741],p [bK,j,b8,tn,aT,x9,dK,ow,O,b,f,B,bs,o,ga] [3,189184,jX,gR,224000,465408,385561,gR,sw,gR,iC,ix,iy,517632,-148704],p [bK,j,x9,aT,O,dK,b8,tn,ow,b,f,B,bs,o,ga] [3,189184,465408,224000,sw,385561,jX,gR,gR,gR,iC,ix,iy,517632,-148704]]
@[reducible] def c37:List FQ.C:=[p [bK,j,g,Id,aV,O,d,r,ar,o,b,f,bw,hM,oD] [1,9728,32000,22272,44544,-44544,bR,32000,48110,44544,bQ,bL,bO,bP,5216],p [bK,o,O,i,g,lv,d,aS,r,ar,b,f,bw,hM,oD] [5,174080,xG,lJ,gH,xG,oU,gH,gH,oT,lM,oS,oL,oM,14944],p [bK,ai,F,O,dK,o,b8,aT,jc,a3,f,B,bs,ae,ga] [3,413184,qR,154368,75289,gR,jX,68864,232704,gR,iC,ix,iy,284928,-32352],p [bK,F,aB,aT,dK,b8,O,b3,q,f,B,bs,ga] [3,qR,js,qJ,75289,jX,49920,gR,99840,iC,ix,iy,-32352],p [bK,a3,l,lq,aT,d,ar,j,x,V,f,B,bs,Ie,ga] [3,413184,js,154368,hS,jX,222154,531200,gR,1135104,iC,ix,iy,567552,-32352],p [bK,O,q,F,i,dK,lq,b8,b,f,B,bs,B9,ga] [1,25728,oW,gS,dF,65459,25728,bR,bQ,bL,bO,bP,60544,sj],p [bK,O,aB,aS,i,dK,o,b8,b,f,B,bs,lv,ga] [3,qJ,gH,-137728,qR,75289,js,jX,gR,iC,ix,iy,qJ,-32352],p [bK,O,B9,i,dK,b8,ig,q,b,f,B,bs,aT,ga] [1,dF,dk,57856,48307,bR,28928,201472,bQ,bL,bO,bP,dh,sj],p [bK,F,ar,iO,q,i,d,O,xa,b,f,B,bs,ga] [1,gS,28654,dk,oW,dF,bR,-34816,qR,bQ,bL,bO,bP,19488],p [bK,xa,O,o,iO,ga,d,q,b,f,B,bs,i,ar] [1,qR,-34816,gS,dk,19488,bR,dt,bQ,bL,bO,bP,qR,28654],p [bK,i,aT,O,o,dK,F,b8,aB,b,f,bw,bs,AK] [3,99840,qJ,49920,99840,75289,21248,jX,js,gR,iC,ix,iy,32352],p [bK,AL,O,aT,i,o,dK,F,b8,aB,b,f,bw,bs] [3,32352,49920,qJ,99840,99840,75289,21248,jX,js,gR,iC,ix,iy],p [bK,a3,O,F,bA,aB,r,o,g,x,V,f,bw,lB,AM] [3,gS,-69632,dk,-80925,29888,ss,gS,ss,gR,js,iC,ix,iy,-97255],p [bK,a3,aR,F,aB,O,r,o,g,x,V,f,bw,lB,qA] [3,gS,bR,dk,29888,-69632,ss,gS,ss,gR,js,iC,ix,iy,-70280],p [bK,a3,O,F,aB,rY,r,o,g,x,V,f,bw,lB,AN] [3,gS,-69632,dk,29888,jX,ss,gS,ss,gR,js,iC,ix,iy,16330]]
@[reducible] def c38:List FQ.C:=[p [al,K,F,g,aZ,wM,d,h,o,t,bf,b,f,jg,lx,gZ,oy,bv,a0] [15,51624,qZ,fd,iB,24384,qL,qT,qX,qU,jZ,oR,oP,7404,3351,oK,oQ,qS,60912],p [al,g,K,aZ,t,rO,d,h,bf,o,F,b,f,OL,lx,gZ,oy,bv,a0] [3,M,qH,aC,sq,qI,dg,fW,aC,gT,g5,bG,bE,12860,bz,bD,bF,9824,38192],p [al,K,F,g,aZ,wM,d,h,o,t,bf,b,f,a0,Gd,hq,jg,bv,rI] [15,51624,qZ,fd,iB,24384,qL,qT,qX,qU,jZ,oR,oP,60912,13629,oK,10755,qS,oQ],p [al,g,K,aZ,t,rO,d,h,bf,o,F,b,f,a0,Gd,hq,jg,bv,rI] [3,M,qH,aC,sq,qI,dg,fW,aC,gT,g5,bG,bE,38192,14105,bD,bz,9824,bF],p [al,K,F,g,aZ,Ge,d,h,o,t,bf,b,f,a0,wM,jg,oy,bv,wN] [15,51624,qZ,fd,iB,3351,qL,qT,qX,qU,jZ,oR,oP,60912,24384,7404,oQ,qS,oK],p [al,g,K,aZ,t,OM,d,h,bf,o,F,b,f,a0,rO,jg,oy,bv,wN] [3,M,qH,aC,sq,10709,dg,fW,aC,gT,g5,bG,bE,38192,qI,bz,bF,9824,bD],p [al,K,F,g,aZ,wM,t,h,o,a4,bf,b,f,jg,lx,rP,oy,bv,ov] [15,51624,qZ,fd,iB,24384,qU,qT,qX,qL,jZ,oR,oP,2874,7881,oK,oQ,qS,86382],p [al,g,K,aZ,t,rO,o,h,bf,bA,F,b,f,jg,rP,Gg,oy,bv,ov] [3,M,qH,aC,sq,qI,gT,fW,aC,-5094,g5,bG,bE,bz,bD,9803,bF,9824,4074],p [al,h,dO,K,jL,o,i,dI,g,F,b,f,Gh,bA,jg,rP,bv,ov] [1,sn,az,248,9696,26240,896,3424,6112,20864,av,au,au,-1698,ay,ax,a5,1358],p [al,g,aR,aZ,t,rO,K,h,bf,o,F,b,f,jg,rP,Gg,oy,bv,gC] [3,M,aG,aC,sq,qI,qH,fW,aC,gT,g5,bG,bE,bz,bD,9803,bF,9824,-2376],p [al,h,dO,K,jL,o,i,rP,dI,g,F,b,f,Gh,jg,aR,bv,gC] [1,sn,az,248,9696,26240,896,ax,3424,6112,20864,av,au,au,ay,566,a5,-792],p [al,g,K,aZ,i,lu,rO,h,bf,o,F,b,f,jg,rP,dI,oy,bv,a4] [1,718,5642,1070,21402,1358,bz,21042,1070,46746,358,av,au,ay,ax,19606,az,9810,340]]
@[reducible] def c39:List FQ.C:=[p [gr,y,i,g,aI,d,r,aJ,q,b,w,aW,bq,br] [1,hS,hS,dh,jY,bR,dh,j3,17664,bQ,bL,bO,bP,23776],p [gr,g,aI,d,r,aJ,j,b,w,aW,bq,q,br] [1,dh,jY,bR,dh,j3,hS,bQ,bL,bO,bP,jY,23776],p [gr,j,q,g,aI,d,r,aJ,b,w,aW,bq,br] [1,hS,jY,dh,jY,bR,dh,j3,bQ,bL,bO,bP,23776],p [bK,g0,g1,o,i,g,d,r,l,b,f,bw,rT,ar] [1,26496,43136,dk,96128,8320,bR,8320,js,bQ,bL,bO,bP,45294],p [bK,g,jJ,o,i,l,d,r,g1,b,f,bw,bs,ar] [1,dh,2208,dk,j3,69120,bR,dh,j3,bQ,bL,bO,bP,62958],p [bK,g,o,j,rU,gB,r,b8,i,b,f,B,bs,rV] [1,dh,jY,31155,37965,14003,dh,bR,jY,bQ,bL,bO,bP,-2208],p [bK,jK,o,j,rU,gB,b8,i,b,f,bw,bs,Az] [1,dF,oW,116915,20813,14003,bR,224000,bQ,bL,bO,bP,sk],p [bK,fB,K,r,an,o,dK,i,g,b,f,b8,qz,oC] [1,dh,qG,dh,dk,gS,14003,gS,dh,bQ,bL,bR,bO,bP],p [bK,F,x8,g,dK,r,q,b8,b,f,bw,hM,oD] [1,dk,j3,dh,14003,dh,jY,bR,bQ,bL,bO,bP,-2208],p [Sz,SA,Il,Im,SB,SC,q,iS,SD,hI,SE,SF,fE] [18,3,2628,216,6,1676,4524,96,814,574,108,324,645]]
@[reducible] def c40:List FQ.C:=[p [bX,a3,g,x,dX,j,d,b,l,bc,O,f,B,oG,I1] [1,D2,BT,D4,lY,Df,aq,D0,q9,q7,BB,ak,am,ao,tK],p [bX,j,O,a3,g,l,dX,d,bc,x,b,f,hu,AZ,S2] [1,Df,BB,D2,BT,q9,lY,aq,q7,D4,D0,ak,am,ao,tK],p [bX,O,g,l,dX,d,j,S3,a3,x,b,f,B,bc,S4] [1,BB,BT,q9,lY,aq,Df,ao,D2,D4,D0,ak,am,q7,tK],p [bX,dP,O,S9,q,gQ,I5,h,b,f,hu,s6,G3,j] [1,aq,jy,JA,hD,0xb2e27fa9cce6f,5163876568217064,ah,ap,ak,am,ao,jy,0xc8407867cde18],p [bX,b,O,g,l,d,t,Sa,bc,j,G4,f,hu,s6,B3] [1,ap,-0x24faff67d61800,ah,o1,aq,yo,0x2b1977f937d600,0x3b63fe6e055f9d,0x49f6043437ea00,o1,ak,am,ao,0x55e8f9f39fffd],p [bX,t,aT,j,O,gQ,h,dP,aB,l,b,f,B,oG,Se] [1,tO,BY,Dg,r7,Db,ah,aq,fK,ah,ap,ak,am,ao,sf],p [bX,t,aT,j,O,gQ,h,dP,aB,l,b,f,hu,oG,Sf] [1,tO,BY,Dg,r7,Db,ah,aq,fK,ah,ap,ak,am,ao,yf],p [bX,Sg,aT,b,t,l,gQ,h,j,dP,aB,O,f,hu,oG] [1,yf,BY,ap,tO,ah,Db,ah,Dg,aq,fK,r7,ak,am,ao],p [bX,O,l,bA,aB,aV,dX,j,t,h,b,f,hu,B5,x6] [1,Je,JD,Jd,994010403704310,0x8b4d4c071a02,Jt,JG,687682195151346,jy,ap,ak,am,ao,-0xb62b11a596589],p [bX,aR,l,aB,aV,O,dX,j,t,h,b,f,hu,B5,hv] [3,aq,0x391a66ffd67206,0xa98243f0c29e2,459492312829446,-7005028384141848,6545536071312402,0x455483509b17ee,0x7545476e18dd6,Jv,De,Dd,D1,BZ,-6978313982068415],p [bX,O,l,aB,tm,aV,dX,j,t,h,b,f,hu,B5,Sh] [1,Je,JD,994010403704310,aq,0x8b4d4c071a02,Jt,JG,687682195151346,jy,ap,ak,am,ao,568838912834477]]
@[reducible] def c41:List FQ.C:=[p [al,aZ,gC,aQ,h,C,Gr,F,g,b3,a4,i,f,a2,ab,gE,o,Gs] [3,bS,87018,bS,dQ,gF,g6,119680,a5,bG,dg,hB,bE,bF,bz,bD,108544,6110],p [al,o,gC,Gr,F,aZ,aQ,a4,h,i,C,b,f,a2,ab,gE,Ar,Gs] [1,f9,50766,fG,fW,a5,M,aG,M,f9,aC,av,au,az,ay,ax,a5,3850],p [al,C,aR,t,g,o,aQ,h,b,gC,aZ,Gm,f,a2,ab,gE,F,wS] [5,jZ,2830,29184,fG,gG,qF,gf,iw,-25964,dQ,g6,iu,iv,it,755,fd,hR],p [al,r,aR,g,aQ,t,Gn,aZ,gC,i,C,b,f,a2,ab,gE,j,wS] [1,39808,566,61568,-76032,108672,g6,a5,-144252,a5,aC,av,au,az,ay,ax,st,26934],p [al,t,aR,F,lw,ae,aZ,aQ,h,o,g,wS,f,a2,ab,gE,b1,gC] [5,29184,2830,fd,g6,iw,dQ,qF,gf,gG,fG,hR,iu,iv,it,755,st,-25964],p [al,aR,t,bf,aZ,aQ,g,h,o,gC,F,b,f,B,lx,gE,bv,OT] [15,8490,qU,jZ,iB,-97536,fd,qT,qX,-77892,qZ,oR,oP,oQ,10755,oK,qS,12906],p [al,OU,gC,i,gO,o,aQ,h,aZ,a4,F,bf,b,f,a2,ab,gE,bv] [3,11550,qP,58592,23552,129248,g5,g5,17440,dg,35616,aC,bG,bE,bF,bz,bD,15200],p [al,t,aQ,F,aZ,lu,gO,h,o,g,bf,b,f,a2,ab,gE,bv,a4] [3,22258,-4020,86508,5890,3510,hR,42180,59106,23100,aC,bG,bE,bF,bz,bD,26750,1584]]
@[reducible] def c42:List FQ.C:=[p [bx,K,l,g,fB,dx,d,h,j,a3,x,b,f,an,aL,oE,jO] [1,-80291861615134000,0xe5863e56a42f4e0,0x72c31f2b5217a70,0x79440a74f3aea08,aA,84766414845717375,0xb47178304904d90,0x6dccb51e25e9238,0x3114c6265b2a750,0x499f293988bfaf8,0x17d2709db577788,aw,0x5a38bc1824826c8,0x8474426916d5fc2,aA,aE],p [bx,K,l,g,aV,dx,a3,h,j,aL,x,V,f,GN,an,oE,s1] [1,0x2eb981b2deffeb0,0x12613d066a1fb8c0,0x9309e83350fdc60,0x2ff4fc5e0eb9d60,0x247a484f95f7348,0x61f424e04922fc0,0x942aaf284a1eba0,0x95ea97d12cb91e0,aH,aP,0x62f93af25efaa40,aw,aE,0x321ad9651db2720,aA,0xd47b1fded59771f],p [bX,K,l,g,aV,dx,d,h,j,a3,x,t,f,RR,s6,x4,bc] [1,D8,q9,tP,yi,ye,aq,lY,hZ,yg,ap,yc,ak,548537287968699,ao,am,q7],p [bX,K,l,g,aV,dx,d,h,j,a3,x,t,f,bc,RT,AZ,I2] [1,D8,q9,tP,yi,ye,aq,lY,hZ,yg,ap,yc,ak,q7,ye,ao,am],p [bX,K,l,g,aV,RV,d,h,j,a3,x,t,f,bc,dx,x4,I3] [1,D8,q9,tP,yi,548537287968699,aq,lY,hZ,yg,ap,yc,ak,q7,ye,am,ao],p [bX,K,l,g,fB,dx,d,h,j,a3,x,b,f,an,dP,x4,s7] [1,-0xf585796f7b54,0xe8b3b717e9cb8,0x7459db8bf4e5c,0x76200f10cff62,am,406855876794273,0xb37e1fb2bbda4,7107909912245550,936068632469268,0x4fd06317c4e9e,336989035976802,ak,0x59bf0fd95ded2,0x7eb4d7501123b,am,ao],p [bX,K,l,g,aV,dx,a3,h,j,dP,x,V,f,RX,an,x4,B1] [1,859033595301964,5222724309510232,0x94705219d342c,924280413164940,657387362657313,0x60eeee3397af8,0x9367a924dd7d4,7852296921854684,aq,ap,0x5cdc5872322e8,ak,ao,834447222858020,am,0xd7a74f9363a81]]
@[reducible] def c43:List FQ.C:=[p [Bo,V,Uu,r,gM,d2,da] F8,p [r,d2,tp,gM,g9,UB,B4] [3,2,3,1,1,6,4],p [Bo,d2,gM,tp,r,g9,IM] [-4,2,1,3,3,1,6],p [IM,d2,gM,r,tp,g9,Bo] [6,2,1,3,3,1,-4],p [r,d2,V,da,gM,IQ,UU] [3,3,3,5,1,4,6],p [V6,d2,gM,r,da,V,IX] [-4,3,1,3,5,3,6],p [r,d2,tp,gM,da,IZ,IQ] [3,3,3,1,5,6,4]]
@[reducible] def c44:List FQ.C:=[p [ba,K,l,g,wT,d,r,o,bf,x,V,f,wU,lx,gZ,jd,a0] [1,yb,r4,hX,y9,b0,hX,j7,lW,b2,r5,b7,74250034380289,4375413161757,b5,b6,sB],p [ba,K,l,g,wT,d,r,o,bf,x,V,f,a0,A9,hq,wU,rI] [1,yb,r4,hX,y9,b0,hX,j7,lW,b2,r5,b7,sB,54154811284906,b5,be,b6],p [ba,K,l,g,Ge,d,r,o,bf,x,V,f,a0,wT,wU,jd,wN] [1,yb,r4,hX,4375413161757,b0,hX,j7,lW,b2,r5,b7,sB,y9,74250034380289,b6,b5],p [ba,K,l,g,wT,bf,r,o,a4,x,V,f,wU,lx,R1,jd,ov] [1,yb,r4,hX,y9,lW,hX,j7,b0,b2,r5,b7,45423783366829,33201664175217,b5,b6,516899292664978],p [ba,j,t9,aQ,a4,o,ad,gO,wP,b,f,B,ab,bg,td,fs] [3,JE,dM,JQ,gi,JP,JO,tS,dM,dM,f1,fk,fl,fj,JM,Jc],p [ba,j,t9,td,a4,aQ,ad,o,gO,b,f,B,ab,bg,wP,fs] [3,JE,dM,JM,gi,JQ,JO,JP,tS,dM,f1,fk,fl,fj,dM,Jc]]
@[reducible] def c45:List FQ.C:=[p [h,q,da,RD,RE] [2,1,3,1,2],p [fT,Ue,hs,Uf,i] [1,3,1,3,2],p [fT,Ux,hs,Uy,i] [1,3,1,3,2],p [hs,fT,Bu,V8,i] [1,1,3,3,2]]
@[reducible] def c46:List FQ.C:=[p [qx,os,B7,fT] [2,3,1,1],p [B7,i,fT,q] [1,2,1,3],p [B7,fT,i,q] [1,1,2,3]]
@[reducible] def c47:List FQ.C:=[p [bX,g,l,j,gQ,Sd,dP,h,i,b,f,hu,s6,B3] [1,fo,i0,Jy,lX,iH,aq,d1,hY,ap,ak,am,ao,xC],p [UH,UI,UJ,IN,Il,UK,IO,j,Im,UL,qx,ij,UM,o] [1,KF,lf,0x1d1d9677b88568bf37fea68d14,0x1527b7b53a1c85c013163d056c,0x1f8956f62c81a955459ab4700c,0x1f112db5db5141f4b5abe4fe58,0x235aa117fb6f43c2245ec0bd94,dG,KF,0x3bd8ef1f3a08afb548fc5029f4,0x782940513067608feecf71b4,0x281f2d6be9cfbd4e7a6ef344d4,0xe652ad1f6a5854d2e1e87e5f4]]
@[reducible] def c48:List FQ.C:=[p [d5,j,g,AP,gC,S,r,a8,i,aR,b,xn,o] [2,65,65,195,130,77,65,24,313,12,12,53,236],p [d5,g,aS,j,a8,aB,lu,r,i,S,x,V,bi,a4] [2,65,-36,24,24,65,12,65,12,12,12,12,12,24]]
@[reducible] def c49:List FQ.C:=[p [ji,oz,im,xv,jh,Vh] NE,p [im,ji,oz,xv,jh,Vi] [-1,-1,5,2,2,2]]
@[reducible] def c50:List FQ.C:=[p [jn,dr,a7,h3,ae,d,h,ai,j,ik,b1,Bg] [1,fp,oe,w4,d9,bJ,fP,0x1543bc568223e6d99a513feefff0,DW,DW,No,0x52ef49a15690c24de3a3e3260e52]]
@[reducible] def c51:List FQ.C:=[p [ti,fT,B6,UY,xp,UZ,th,IS] Ny]
end _FC_ScoreJoin60
end
open _FC_ScoreJoin60 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 c29 c30 c31 c32 c33 c34 c35 c36 c37 c38 c39 c40 c41 c42 c43 c44 c45 c46 c47 c48 c49 c50 c51)
private theorem _K0:FQ.allOk 6 c0=true:=by decide +kernel
private theorem _K1:FQ.allOk 8 c1=true:=by decide +kernel
private theorem _K2:FQ.allOkB 2361183241434822606848 14 c2=true:=by decide +kernel
private theorem _K3:FQ.allOk 14 c3=true:=by decide +kernel
private theorem _K4:FQ.allOk 7 c4=true:=by decide +kernel
private theorem _K5:FQ.allOk 5 c5=true:=by decide +kernel
private theorem _K6:FQ.allOk 14 c6=true:=by decide +kernel
private theorem _K7:FQ.allOk 1 c7=true:=by decide +kernel
private theorem _K8:FQ.allOk 15 c8=true:=by decide +kernel
private theorem _K9:FQ.allOk 16 c9=true:=by decide +kernel
private theorem _K10:FQ.allOkB 2361183241434822606848 15 c10=true:=by decide +kernel
private theorem _K11:FQ.allOkB 332306998946228968225951765070086144 12 c11=true:=by decide +kernel
private theorem _K12:FQ.allOk 16 c12=true:=by decide +kernel
private theorem _K13:FQ.allOkB 2361183241434822606848 14 c13=true:=by decide +kernel
private theorem _K14:FQ.allOk 13 c14=true:=by decide +kernel
private theorem _K15:FQ.allOk 15 c15=true:=by decide +kernel
private theorem _K16:FQ.allOk 16 c16=true:=by decide +kernel
private theorem _K17:FQ.allOk 2 c17=true:=by decide +kernel
private theorem _K18:FQ.allOk 15 c18=true:=by decide +kernel
private theorem _K19:FQ.allOk 17 c19=true:=by decide +kernel
private theorem _K20:FQ.allOk 17 c20=true:=by decide +kernel
private theorem _K21:FQ.allOkB 1180591620717411303424 16 c21=true:=by decide +kernel
private theorem _K22:FQ.allOk 13 c22=true:=by decide +kernel
private theorem _K23:FQ.allOkB 1180591620717411303424 13 c23=true:=by decide +kernel
private theorem _K24:FQ.allOkB 4722366482869645213696 15 c24=true:=by decide +kernel
private theorem _K25:FQ.allOkB 166153499473114484112975882535043072 13 c25=true:=by decide +kernel
private theorem _K26:FQ.allOk 15 c26=true:=by decide +kernel
private theorem _K27:FQ.allOk 13 c27=true:=by decide +kernel
private theorem _K28:FQ.allOk 15 c28=true:=by decide +kernel
private theorem _K29:FQ.allOk 13 c29=true:=by decide +kernel
private theorem _K30:FQ.allOkB 664613997892457936451903530140172288 13 c30=true:=by decide +kernel
private theorem _K31:FQ.allOkB 332306998946228968225951765070086144 13 c31=true:=by decide +kernel
private theorem _K32:FQ.allOkB 10633823966279326983230456482242756608 13 c32=true:=by decide +kernel
private theorem _K33:FQ.allOk 12 c33=true:=by decide +kernel
private theorem _K34:FQ.allOk 9 c34=true:=by decide +kernel
private theorem _K35:FQ.allOkB 340282366920938463463374607431768211456 13 c35=true:=by decide +kernel
private theorem _K36:FQ.allOk 16 c36=true:=by decide +kernel
private theorem _K37:FQ.allOk 15 c37=true:=by decide +kernel
private theorem _K38:FQ.allOk 18 c38=true:=by decide +kernel
private theorem _K39:FQ.allOk 14 c39=true:=by decide +kernel
private theorem _K40:FQ.allOkB 36893488147419103232 15 c40=true:=by decide +kernel
private theorem _K41:FQ.allOk 17 c41=true:=by decide +kernel
private theorem _K42:FQ.allOkB 2361183241434822606848 16 c42=true:=by decide +kernel
private theorem _K43:FQ.allOk 6 c43=true:=by decide +kernel
private theorem _K44:FQ.allOkB 4611686018427387904 17 c44=true:=by decide +kernel
private theorem _K45:FQ.allOk 4 c45=true:=by decide +kernel
private theorem _K46:FQ.allOk 3 c46=true:=by decide +kernel
private theorem _K47:FQ.allOkB 20769187434139310514121985316880384 14 c47=true:=by decide +kernel
private theorem _K48:FQ.allOk 13 c48=true:=by decide +kernel
private theorem _K49:FQ.allOk 5 c49=true:=by decide +kernel
private theorem _K50:FQ.allOkB 166153499473114484112975882535043072 12 c50=true:=by decide +kernel
private theorem _K51:FQ.allOk 8 c51=true:=by decide +kernel
@[reducible] private noncomputable def _AE(P:Prop)(env:List Int)(rs:List FQ.R):Prop:=@List.rec FQ.R (fun _=>Prop) P (fun r _ ih=>FQ.rden env r→ih) rs
private theorem _ae{P:Prop}(env:List Int):∀rs:List FQ.R,FQ.ApplyRows env rs→_AE P env rs|[],h=>False.elim h|_::rs,h=>fun hr=>_ae env rs (h hr)
private abbrev _P:=@FQ.S.P
private theorem _0{P:Prop}{x0 x1 x2 x3 x4 x5:Int}(i:Nat):_AE P [x0,x1,x2,x3,x4,x5] (FQ.getC c0 i).rs:=_ae [x0,x1,x2,x3,x4,x5] _ (FQ.f6 _K0 i)
private theorem _1{P:Prop}{x0 x1 x2 x3 x4 x5 x6 x7:Int}(i:Nat):_AE P [x0,x1,x2,x3,x4,x5,x6,x7] (FQ.getC c1 i).rs:=_ae [x0,x1,x2,x3,x4,x5,x6,x7] _ (FQ.f8 _K1 i)
private theorem _2{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13] (FQ.getC c2 i).rs:=FQ.fB14 _K2 i
private theorem _3{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13] (FQ.getC c3 i).rs:=FQ.f14 _K3 i
private theorem _4{P:Prop}{x0 x1 x2 x3 x4 x5 x6:Int}(i:Nat):_AE P [x0,x1,x2,x3,x4,x5,x6] (FQ.getC c4 i).rs:=_ae [x0,x1,x2,x3,x4,x5,x6] _ (FQ.f7 _K4 i)
private theorem _5{P:Prop}{x0 x1 x2 x3 x4:Int}(i:Nat):_AE P [x0,x1,x2,x3,x4] (FQ.getC c5 i).rs:=_ae [x0,x1,x2,x3,x4] _ (FQ.f5 _K5 i)
private theorem _6{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13] (FQ.getC c6 i).rs:=FQ.f14 _K6 i
private theorem _7{P:Prop}{x0:Int}(i:Nat):_AE P [x0] (FQ.getC c7 i).rs:=_ae [x0] _ (FQ.f1 _K7 i)
private theorem _8{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14] (FQ.getC c8 i).rs:=FQ.f15 _K8 i
private theorem _9{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15] (FQ.getC c9 i).rs:=FQ.f16 _K9 i
private theorem _10{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14] (FQ.getC c10 i).rs:=FQ.fB15 _K10 i
private theorem _11{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11] (FQ.getC c11 i).rs:=FQ.fB12 _K11 i
private theorem _12{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15] (FQ.getC c12 i).rs:=FQ.f16 _K12 i
private theorem _13{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13] (FQ.getC c13 i).rs:=FQ.fB14 _K13 i
private theorem _14{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12] (FQ.getC c14 i).rs:=FQ.f13 _K14 i
private theorem _15{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14] (FQ.getC c15 i).rs:=FQ.f15 _K15 i
private theorem _16{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15] (FQ.getC c16 i).rs:=FQ.f16 _K16 i
private theorem _17{P:Prop}{x0 x1:Int}(i:Nat):_AE P [x0,x1] (FQ.getC c17 i).rs:=_ae [x0,x1] _ (FQ.f2 _K17 i)
private theorem _18{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14] (FQ.getC c18 i).rs:=FQ.f15 _K18 i
private theorem _19{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16] (FQ.getC c19 i).rs:=FQ.f17 _K19 i
private theorem _20{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16] (FQ.getC c20 i).rs:=FQ.f17 _K20 i
private theorem _21{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15] (FQ.getC c21 i).rs:=FQ.fB16 _K21 i
private theorem _22{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12] (FQ.getC c22 i).rs:=FQ.f13 _K22 i
private theorem _23{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12] (FQ.getC c23 i).rs:=FQ.fB13 _K23 i
private theorem _24{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14] (FQ.getC c24 i).rs:=FQ.fB15 _K24 i
private theorem _25{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12] (FQ.getC c25 i).rs:=FQ.fB13 _K25 i
private theorem _26{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14] (FQ.getC c26 i).rs:=FQ.f15 _K26 i
private theorem _27{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12] (FQ.getC c27 i).rs:=FQ.f13 _K27 i
private theorem _28{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14] (FQ.getC c28 i).rs:=FQ.f15 _K28 i
private theorem _29{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12] (FQ.getC c29 i).rs:=FQ.f13 _K29 i
private theorem _30{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12] (FQ.getC c30 i).rs:=FQ.fB13 _K30 i
private theorem _31{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12] (FQ.getC c31 i).rs:=FQ.fB13 _K31 i
private theorem _32{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12] (FQ.getC c32 i).rs:=FQ.fB13 _K32 i
private theorem _33{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11] (FQ.getC c33 i).rs:=FQ.f12 _K33 i
private theorem _34{P:Prop}{x0 x1 x2 x3 x4 x5 x6 x7 x8:Int}(i:Nat):_AE P [x0,x1,x2,x3,x4,x5,x6,x7,x8] (FQ.getC c34 i).rs:=_ae [x0,x1,x2,x3,x4,x5,x6,x7,x8] _ (FQ.f9 _K34 i)
private theorem _35{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12] (FQ.getC c35 i).rs:=FQ.fB13 _K35 i
private theorem _36{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15] (FQ.getC c36 i).rs:=FQ.f16 _K36 i
private theorem _37{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14] (FQ.getC c37 i).rs:=FQ.f15 _K37 i
private theorem _38{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17] (FQ.getC c38 i).rs:=FQ.f18 _K38 i
private theorem _39{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13] (FQ.getC c39 i).rs:=FQ.f14 _K39 i
private theorem _40{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14] (FQ.getC c40 i).rs:=FQ.fB15 _K40 i
private theorem _41{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16] (FQ.getC c41 i).rs:=FQ.f17 _K41 i
private theorem _42{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15] (FQ.getC c42 i).rs:=FQ.fB16 _K42 i
private theorem _43{P:Prop}{x0 x1 x2 x3 x4 x5:Int}(i:Nat):_AE P [x0,x1,x2,x3,x4,x5] (FQ.getC c43 i).rs:=_ae [x0,x1,x2,x3,x4,x5] _ (FQ.f6 _K43 i)
private theorem _44{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16] (FQ.getC c44 i).rs:=FQ.fB17 _K44 i
private theorem _45{P:Prop}{x0 x1 x2 x3:Int}(i:Nat):_AE P [x0,x1,x2,x3] (FQ.getC c45 i).rs:=_ae [x0,x1,x2,x3] _ (FQ.f4 _K45 i)
private theorem _46{P:Prop}{x0 x1 x2:Int}(i:Nat):_AE P [x0,x1,x2] (FQ.getC c46 i).rs:=_ae [x0,x1,x2] _ (FQ.f3 _K46 i)
private theorem _47{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13] (FQ.getC c47 i).rs:=FQ.fB14 _K47 i
private theorem _48{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12] (FQ.getC c48 i).rs:=FQ.f13 _K48 i
private theorem _49{P:Prop}{x0 x1 x2 x3 x4:Int}(i:Nat):_AE P [x0,x1,x2,x3,x4] (FQ.getC c49 i).rs:=_ae [x0,x1,x2,x3,x4] _ (FQ.f5 _K49 i)
private theorem _50{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11] (FQ.getC c50 i).rs:=FQ.fB12 _K50 i
private theorem _51{P:Prop}{x0 x1 x2 x3 x4 x5 x6 x7:Int}(i:Nat):_AE P [x0,x1,x2,x3,x4,x5,x6,x7] (FQ.getC c51 i).rs:=_ae [x0,x1,x2,x3,x4,x5,x6,x7] _ (FQ.f8 _K51 i)
end _FQCerts
private def qA0:Int:=403064899500
private def qA1:Int:=966679295000
private def qA2:Int:=519615707500
private def qA3:Int:=0x13b1869f0683570ecac89344a6728e5f8
private def qA4:Int:=8926784000
private def qA5:Int:=25024000
private def qA6:Int:=-573028183000
private def qA7:Int:=2055829316950
private def qA8:Int:=1488929490000
private def qA9:Int:=0x5908ed534e1a338
private def qB0:Int:=115025040750
private def qB1:Int:=196544988000
private def qB2:Int:=287075227500
private def qB3:Int:=21501120000
private def qB4:Int:=80195482640471000
private def qB5:Int:=51263145342600
private def qB6:Int:=111424000
private def qB7:Int:=45177795975
private def qB8:Int:=14116002500
private def qB9:Int:=-9827249400
private def qC0:Int:=4111658633900
private def qC1:Int:=0xfa0470a66c
private def qC2:Int:=0xedb9421fc9
private def qC3:Int:=1360330407000
private def qC4:Int:=2977858980000
private def qC5:Int:=2739488389
private def qC6:Int:=0xd1603ae826f7e89cb95b6ff56
private def qC7:Int:=0x1b8b78146e4cccac9069468cf8
private def qC8:Int:=0xf1f704f2d80
private def qC9:Int:=393089976000
private def qD0:Int:=574150455000
private def qD1:Int:=-19654498800
private def qD2:Int:=133603000
private def qD3:Int:=0x2fe03688e0e4a8f61497c5e4c
private def qD4:Int:=0xc963fe1a233f818e28112afa
private def qD5:Int:=805815200
private def qD6:Int:=109787600
private def qD7:Int:=90355591950
private def qD8:Int:=71628522875
private def qD9:Int:=11767365000
private def qE0:Int:=28232005000
private def qE1:Int:=0x1e19b4e6870e2b58
private def qE3:Int:=0x18f67b2fcc5b7508
private def qE4:Int:=256070913700
private def qE5:Int:=47867500
private def qE6:Int:=0x16d682f70317dee
private def qE7:Int:=0x605242e1b02d578
private def qE8:Int:=0x4fe18a328df1768
private def qE9:Int:=499048896000
private def qF0:Int:=0x681d6654d7759aa3451f17c6957ddd6670283e
private def qF1:Int:=-0x17891b997afc177e421ff5c24ae5a3a5469190
private def qF2:Int:=-0xbc48dccbd7e0bbf210ffae12572d1d2a348c8
private def qF3:Int:=5478976778
private def qF4:Int:=87676078879860500
private def qF5:Int:=0x3e4c2f9362fb04
private def qF6:Int:=0x4914d649a37f96
private def qF7:Int:=0x825331de881c59615d5ebbbfd1599da68c56a
private def qF8:Int:=0x17891b997afc177e421ff5c24ae5a3a5469190
private def qF9:Int:=0xdb22a51ff8d99c64a0d0936facd3f2d51e108
private def qG0:Int:=0x1e17c79454a81a62b440
private def qG1:Int:=0x1ae5d66643693f6bb94918de0c7428bce2ef8
private def qG2:Int:=0xc9be24895e84e7972cba4e5f81a05834e93a
private def qG3:Int:=0x9b8511507ef5d2998a5fee6d251f2bcd556c
private def qG4:Int:=0x3f9d1da88cd039f575ac813d03a85c663a3e9
private def qG5:Int:=39168000
private def qG6:Int:=57095000
private def qG7:Int:=-1958400
private def qG8:Int:=11431262500
private def qG9:Int:=0xfcfc7b7763e841b5a1f31fd24cab3b81a52
private def qH0:Int:=0x6a189ca32b30150b8b6d5c2113c73bf78c38
private def qH1:Int:=0x36350203ca75dab7ebeaefd78b65513bc77e
private def qH2:Int:=0x58550b1e047b533ef7d8bf7201ec394cf4a0
private def qH3:Int:=77752000
private def qH4:Int:=0x3e4fb71076d980ee400
private def qH5:Int:=0x60b815ed1e02968d734
private def qH6:Int:=0xb4aa0d5025eae094bcac1e0278caf159138
private def qH7:Int:=0xf93edc41db6603b900
private def qH8:Int:=0x3169a97977b99859f3dfc9aece3c1608a
private def qH9:Int:=0x4e7cb8b5fca529b52f8ce544e8899d57a
private def qI0:Int:=0xe874cfce62632d59e93410da792747d54
private def qI1:Int:=-34847674623800
private def qI2:Int:=0x970714a90800
private def qI3:Int:=5425500
private def qI4:Int:=186116186250
private def qI5:Int:=0x1035acf67d35b18900
private def qI6:Int:=0x5f4323c35da93ad00
private def qI7:Int:=0x12f7f4ab8b0dec8d4c3abb5e9c93eb06c
private def qI8:Int:=0xc5541ecbebfd28449e2274a700fdae50
private def qI9:Int:=0x2618e7ed71c5dc36cfdfc0808371bc748
private def qJ0:Int:=0x102b38021b46e7a3af98ab7c293f3e11a
private def qJ1:Int:=0x9abf780b21920b68cae6610e8e098da7
private def qJ2:Int:=0x1efd63e3a3818815367aee5a6fbafb844
private def qJ3:Int:=0x5ba0a6aa63e5631240ae4b483c92ac00
private def qJ4:Int:=0xe0183ed708a58c9808cefe96657a1cb0
private def qJ5:Int:=0x4ffd4ab3434496acb89c86605666f488
private def qJ6:Int:=0x7125bf2909bfb0ab4e18f9b908d4d598
private def qJ7:Int:=16648750
private def qJ8:Int:=0x1381bc89de63d40e23d684fc09ad0f40
private def qJ9:Int:=5883682500
private def qK0:Int:=0xfd6f066a32a7a09e9e4adf9e166f930
private def qK1:Int:=0x1b0a936ce6a348a8f4167bd1c5bbf79a
private def qK2:Int:=0xbb767428562bdaff129847fb55b56f4
private def qK3:Int:=0x16cae9a89dcd270d7293ac6e91e20930
private def qK4:Int:=3612329844
private def qK5:Int:=0xdac61c7b64e62af8da39faef18b3268
private def qK6:Int:=0xedebb51c1c5bb617cd24aac136eb480
private def qK7:Int:=0x3a7832349d6a4913ab31d7ef8a24caf0
private def qK8:Int:=0x20f8b5595403b0ca2f7b83c8b5b1e50
private def qK9:Int:=0x3bbf6c1372b098b47bf05530d4553f8
private def qL0:Int:=0xb211daa69c346700
private def qL1:Int:=0x2c8476a9a70d19c00
private def qL2:Int:=0x36125d1beb50ea82eb8945f57dc1468
private def qL3:Int:=0x410fd92c48071327da556850830ad9c
private def qL4:Int:=0xd37c2f2ec87ff7f8ffa9a7dbb4dbd8
private def qL5:Int:=0x1c03abf6fb72cf9e5e47c65ae8108ad
private def qL6:Int:=39337046876800
private def qL7:Int:=0x859149770f07c310e1f1387f1072fc
private def qL8:Int:=0x98ee2d3e5c434328088a815249d9d8
private def qL9:Int:=-0x77582828277a9f314d480e952c968
private def qM0:Int:=0x44001b8d42e62b9ce712d47fdd77ec
private def qM1:Int:=0x197ad5203a9f33d7b5cb690ad96c74
private def qM2:Int:=0x2bd0619239c88d39e0507e3f4439bc
private def qM3:Int:=0x913c1ca95476c58321b5772d771348
private def qM4:Int:=1591250
private def qM5:Int:=2458125
private def qM6:Int:=23534730000
private def qM7:Int:=56492890000
private def qM8:Int:=90348390400
private def qM9:Int:=12757235200
private def qN0:Int:=0x19f1e39bec434898
private def qN1:Int:=0xc8fbe8e60120dbd1f630f6ee4b3b2
private def qN2:Int:=0x2e247407f42bb53d4673892bb370c
private def qN3:Int:=0xf686fff96866c532b7a58b943c530
private def qN4:Int:=0x2e2eaa998061b040
private def qN5:Int:=0x84327515b1091dda03404e2d52604
private def qN6:Int:=0x5fea134cd8dc35cf8aa2aa7c21b16
private def qN7:Int:=0x1773c88f61bf899c
private def qN8:Int:=0x12b472d62e6eb15d715b14f16b5e4
private def qN9:Int:=0x19d458eff919e3a5117d5d2867ae3
private def qO0:Int:=0x5f8db3e377b4dd638add1db902cc
private def qO1:Int:=0x160036524507123d593cad7afafb2
private def qO2:Int:=0x97007876063b96393d3f47c9062f
private def qO3:Int:=2415677467775
private def qO4:Int:=-59769000
private def qO5:Int:=195200000
private def qO6:Int:=0x65f6e6f03bd4200
private def qO7:Int:=473036800
private def qO8:Int:=125094400
private def qO9:Int:=218316800
private def qP0:Int:=0x3881e3112419406
private def qP1:Int:=2212377536000
private def qP2:Int:=0x2c121679dbbcbccf576a46203744
private def qP3:Int:=0x2b981a5b3afa01eb650c55df530
private def qP4:Int:=0x922d0a5700338f4dec88808da4
private def qP5:Int:=7790000
private def qP6:Int:=6043689000
private def qP7:Int:=2589377750
private def qP8:Int:=4366336000
private def qP9:Int:=6346142500
private def qQ0:Int:=-218316800
private def qQ1:Int:=0x3edb87f01e36b0bb309d4f8f80
private def qQ2:Int:=0x2dc57c4d941354824547545f88
private def qQ3:Int:=0x65cf6ac706683634319195dfe0
private def qQ4:Int:=0xf3c3c753284c24fe74f5dc820
private def qQ5:Int:=0xe0e4c294bcc966ce17a5b09e8
private def qQ6:Int:=0x1036bea6a530547dbbcd310144
private def qQ7:Int:=0x2e1100fa357fec
private def qQ8:Int:=0xdb7804bed6ce394a79427f522
private def qQ9:Int:=0xe243d999a43dd2bd39aab4fe2
private def qR0:Int:=-0x5a6494ac30417c2db70426af8
private def qR1:Int:=0x49834513816a7909042fffbb00
private def qR2:Int:=0x336c3dc632f19d59335c26abe4
private def qR3:Int:=0x28a6a7237a83fabcee49a3b2cc
private def qR4:Int:=0x16e40d84dbced176bcd896b90c
private def qR5:Int:=0x1c15072f32d44426d4a4066044
private def qR6:Int:=0x1424680989c5a2de430cc38664
private def qR7:Int:=0x52103ce2e483de74e5e85173d0
private def qR8:Int:=0x12bc4cf94573964ca705f96a4e
private def qR9:Int:=0x39d9910f93bd560f7496861bfc
private def qS0:Int:=0x223953da19b84206ad0f4442b4
private def qS1:Int:=0x4113736afa87f1b9b32bfd4038
private def qS2:Int:=0x2ed904da78f1d6ad660561b9e4
private def qS3:Int:=0x29e798fbed72e5015a6d106680
private def qS4:Int:=207581456384
private def qS5:Int:=112985780000
private def qS6:Int:=418521696000
private def qS7:Int:=673419573000
private def qS8:Int:=0x5157036e8bcefb43d001aaa1a
private def qS9:Int:=0xa10ef142f40b7bcac1390dfe4
private def qT0:Int:=0x82c61405c02e354d96372ec18
private def qT1:Int:=0x70956a930bc6d7254c837053c
private def qT2:Int:=0x1c9ca37137913254497d2383c
private def qT3:Int:=0xaafcedbaf397154b15165dc90
private def qT4:Int:=0x5980e1b1965bc5721698e290a
private def qT5:Int:=0x2b975c01eaba11c48767ba408
private def qT6:Int:=0x782f33b80926edb38ad040bf4
private def qT7:Int:=0x4ba433074b0f8643b03d494c4
private def qT8:Int:=0x4b6653db284bbcc83aa316104
private def qT9:Int:=0x1c703a5833b9f34599b6b1090
private def qU0:Int:=0x7051bc5d17eac0a0b43907d86
private def qU1:Int:=0x262edde02f4add676e1cd8a42
private def qU2:Int:=0x640d34b48114417e1afdee06c
private def qU3:Int:=0x7d1f5af236210a7f00a767404
private def qU4:Int:=0x7fafcc52e94e1e57824051744
private def qU5:Int:=0x34af05fa8e622a2ec94075408
private def qU6:Int:=0x23b5c40ff03208332e0287eb8
private def qU7:Int:=0x6b6cd588341e0f4c104412ccc
private def qU8:Int:=0xa2f9d37321c6b6f1b70e7fcec
private def qU9:Int:=0x7a71c51b4c2558a91efedae64
private def qV0:Int:=0x55d09180cb8477c7a180c0b24
private def qV1:Int:=0x6f552e7c6c972966e03210698
private def qV2:Int:=0x3fff2a9195b67c18edbe96394
private def qV3:Int:=-0x57e58fb756ed52276fd74418
private def qV4:Int:=0x743ab18caf5418f9c645e3c58
private def qV5:Int:=0x4fb4347177c0dda1a912707f0
private def qV6:Int:=0x237f85c223067b0cae06212c8
private def qV7:Int:=0x9d8406b3300b7eb78fbb1b302
private def qV8:Int:=0x769c51f457d69559b1ae8cf44
private def qV9:Int:=0x580d13b049db206097cbd8c84
private def qW0:Int:=23750
private def qW1:Int:=0x12c3ac40a54ef69dee00c1e88
private def qW2:Int:=0x6ac97fab679007e0b1d2fc03
private def qW3:Int:=0x26350481f81cbc1650031cc9
private def qW4:Int:=0x50e8cab559322fd517ddb040
private def qW5:Int:=0xf8b65672675acbc0a3184b58
private def qW6:Int:=0x6adf2715236bd5ddfeef703b
private def qW7:Int:=0x5ec6ee31c1cf284c87200778
private def qW8:Int:=0x221d3ae71bf397c7e8a3981c
private def qW9:Int:=0xab2a1eba2abb41b1f6ef6bd4
private def qX0:Int:=0x255db5f0d9fb1d420af110e0
private def qX1:Int:=0x21f0bc2413d4ee9dd114d4c3
private def qX2:Int:=0x6f3814e2eaea64474ea3d59a
private def qX3:Int:=0x59b1bfcd4e0a32becf55519d
private def qX4:Int:=0x8f2ee27637e89a613d8459d8
private def qX5:Int:=0x6cb8277291286b3ec3d1fbaa
private def qX6:Int:=0x38e296a351386a5501362ad7
private def qX7:Int:=0x62cb2609ebfc11c38b135ca2
private def qX8:Int:=0x255970e0afbb51d22d988180
private def qX9:Int:=0x120be641875ae68ca46b63600
private def qY0:Int:=0x121498dd17a2cd3b597e86f12
private def qY1:Int:=0x8ebdede59772bad742fefeae
private def qY2:Int:=0xad2a751733b297113639e80
private def qY3:Int:=26110720
private def qY4:Int:=15766250
private def qY5:Int:=66801500
private def qY6:Int:=0x1fe870b48e0d8a9c2e0e5241
private def qY7:Int:=0x95176d9999fab622d3152fe
private def qY8:Int:=0x1cb88b5c55cf69a26663455b
private def qY9:Int:=0x5d2c5e1ea2cb4088699ef7f
private def qZ0:Int:=0x60a358d53eb050807917073
private def qZ1:Int:=0x68e61e2ee26bda8342e14ee
private def qZ2:Int:=0x41329557be2563f807ff598
open ProximityPrize.SubmissionBinaryLower.JCells73
namespace ProximityPrize.SubmissionBinaryLower
private def JG:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add ZS9 (.mul 656 WL)) (.mul 19584 WG)) ZVM) (.neg (.mul 45 WB))) (.mul 268 W0)) (.mul 207 Ws))
private def Yg:FQ.R:=.le WG Q1
private def Ye:FQ.R:=.le WL Qn
private def Yr:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add ZS9 (.mul 656 W0)) (.mul 19584 WB)) ZVM) (.neg (.mul 45 WG))) (.mul 268 Ws)) (.mul 207 WL))
private def Yw:FQ.R:=.le WB (.k 278)
private def YF:FQ.R:=.le (.add Qhd Qgh) Wx
private def Ys:FQ.R:=.le (.add Qgh Qe5) Wx
private def YN:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add ZS9 (.mul 656 WG)) (.mul 19584 W0)) ZVM) (.neg (.mul 45 WL))) (.mul 268 Ws)) (.mul 207 WB))
private def Jd:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 68800 Q5) (.mul 68800 QI)) (.neg (.mul 137600 QJ))) (.mul 34052 QQ)) (.mul 34748 QaT)) (.neg (.mul 68800 Wx))) (.neg (.mul 21820 Qa5))) (.mul 2492 WG)) (.neg (.mul 16824 W7))) (.neg (.mul 582 WL))) (.mul 1366 Ws)) (.mul 1733 WB))
private def BU:FQ.R:=.le (.add Qhd (.k 160)) Wx
private def Js:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add ZS9 (.mul 656 Ws)) (.mul 19584 W0)) ZVM) (.neg (.mul 45 WG))) (.mul 268 WB)) (.mul 207 WL))
private def BV:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 68800 Q5) (.mul 68800 QI)) (.neg (.mul 137600 QJ))) (.mul 34052 QQ)) (.mul 34748 QaT)) (.neg (.mul 68800 Wx))) (.neg (.mul 21820 Qa5))) (.mul 2492 Ws)) (.neg (.mul 16824 W7))) (.neg (.mul 582 WG))) (.mul 1366 WB)) (.mul 1733 WL))
private def BW:FQ.R:=.le (.add Qhd Q3) (.add Wx (.k 120))
private def JY:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add XJ1 (.mul 87518778 QI)) XLz) (.mul 33166443 QQ)) (.mul 34254254 QaT)) XLF) (.neg (.mul 21485530 Qa5))) (.mul 2522329 Ws)) QUL) (.neg (.mul 16368365 W7))) (.mul 4438472 Q3)) (.neg (.mul 564222 W0))) (.mul 1343151 WB)) (.mul 1680345 WL))
private def JZ:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add ZeW (.mul 652177 Ws)) QUL) ZgL) ZgF) (.neg (.mul 131375 W0))) (.mul 250773 WB)) (.mul 376351 WL))
private def J0:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add ZeW (.mul 652177 WB)) QXa) ZgL) ZgF) (.neg (.mul 131375 WG))) (.mul 250773 W0)) (.mul 376351 Ws))
private def J1:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add ZS9 (.mul 656 WB)) (.mul 19584 WL)) ZVM) (.neg (.mul 45 WG))) (.mul 268 W0)) (.mul 207 Ws))
private def J2:FQ.R:=.le WB Qn
private def Je:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add ZeW (.mul 652177 WG)) QCJ) ZgL) ZgF) (.neg (.mul 131375 W0))) (.mul 250773 Ws)) (.mul 376351 WL))
private def Jf:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add ZS9 (.mul 656 WG)) (.mul 19584 WB)) ZVM) (.neg (.mul 45 W0))) (.mul 268 Ws)) (.mul 207 WL))
private def Yx:FQ.R:=.le WG Qn
private def Jg:FQ.R:=.le (.add Qgh Qhd) Wx
private def J3:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add ZeW (.mul 652177 WL)) QUL) ZgL) ZgF) (.neg (.mul 131375 W0))) (.mul 250773 Ws)) (.mul 376351 WB))
private def Yi:FQ.R:=.le (.add Qe5 Qhd) Wx
private def Jh:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add ZS9 (.mul 656 WL)) (.mul 19584 WG)) ZVM) (.neg (.mul 45 W0))) (.mul 268 Ws)) (.mul 207 WB))
private def BX:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 68800 Q5) (.mul 68800 QI)) (.neg (.mul 137600 QJ))) (.mul 34052 QQ)) (.mul 34748 QaT)) (.neg (.mul 68800 Wx))) (.neg (.mul 21820 Qa5))) (.mul 2492 WL)) (.neg (.mul 16824 W7))) (.neg (.mul 582 W0))) (.mul 1366 Ws)) (.mul 1733 WB))
private def Jt:FQ.R:=.le (.add Qgh (.k 160)) Wx
private def BY:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add ZeW (.mul 652177 Ws)) QXa) ZgL) ZgF) (.neg (.mul 131375 W0))) (.mul 250773 WB)) (.mul 376351 WG))
private def BZ:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 68800 Q5) (.mul 68800 QI)) (.neg (.mul 137600 QJ))) (.mul 34052 QQ)) (.mul 34748 QaT)) (.neg (.mul 68800 Wx))) (.neg (.mul 21820 Qa5))) (.mul 2492 Ws)) (.neg (.mul 16824 W7))) (.neg (.mul 582 W0))) (.mul 1366 WB)) (.mul 1733 WG))
private def B0:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 2244672 Q5) (.mul 213056 QI)) (.neg (.mul 5381504 QJ))) (.mul 1341540 QQ)) (.mul 1349212 QaT)) (.neg (.mul 2690752 Wx))) (.neg (.mul 903132 Qa5))) (.mul 132188 Ws)) (.mul 2031616 WG)) (.neg (.mul 616184 W7))) (.neg (.mul 15446 W0))) (.mul 53734 WB)) (.mul 65533 WL))
private def B1:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 2244672 Q5) (.mul 213056 QI)) (.neg (.mul 5381504 QJ))) (.mul 1341540 QQ)) (.mul 1349212 QaT)) (.neg (.mul 2690752 Wx))) (.neg (.mul 903132 Qa5))) (.mul 132188 Ws)) (.mul 2031616 WL)) (.neg (.mul 616184 W7))) (.neg (.mul 15446 W0))) (.mul 53734 WB)) (.mul 65533 WG))
private def Ya:FQ.R:=.le (.add Qcm Zp) Xgh
private def Yb:FQ.R:=.eq (.mulr Zp 20) (.mul 17 QJ)
private def B2:FQ.R:=.le W0 (.k 161)
private def J4:FQ.R:=.le W0 (.k 210)
private def YO:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add XHA (.mul 6043689 QQ)) (.mul 6241874 QaT)) WrJ) (.neg (.mul 3962981 Qa5))) (.mul 594662 Ws)) (.mul 15672942 WG)) (.neg (.mul 3021694 W7))) (.mul 681746 Q3)) (.neg (.mul 123867 W0))) (.mul 247734 WB)) (.mul 297179 WL))
private def J5:FQ.R:=.le WG (.k 249)
private def B3:FQ.R:=.le WB (.k 316)
private def J6:FQ.R:=.le WG (.k 350)
private def J7:FQ.R:=.le Wx (.k 6144)
private def J8:FQ.R:=.le (.add Qhd (.k 1370)) Wx
private def J9:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add ZS9 (.mul 656 Ws)) (.mul 19584 WG)) ZVM) (.neg (.mul 45 W0))) (.mul 268 WB)) (.mul 207 WL))
private def Ba:FQ.R:=.le (.mul 512 WG) (.add (.k 28735) (.mul 176 Wx))
private def Bb:FQ.R:=.le (.k 8448) Wx
private def Bc:FQ.R:=.eq (.mulr W0 20) (.mul 17 QJ)
private def Bd:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 891392 Q5) (.mul 891392 QI)) (.neg (.mul 2183168 QJ))) (.mul 534412 QQ)) (.mul 557172 QaT)) (.neg (.mul 1091584 Wx))) (.neg (.mul 356980 Qa5))) (.mul 58188 WL)) (.mul 1291776 WG)) (.neg (.mul 265642 W7))) (.neg (.mul 10387 Ws))) (.mul 22338 W0)) (.mul 26180 WB))
private def Yc:FQ.R:=.le (.add QbQ QeX) Wx
private def Yf:FQ.R:=.eq WB QbP
private def Yh:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 891392 Q5) (.mul 891392 QI)) (.neg (.mul 2183168 QJ))) (.mul 534412 QQ)) (.mul 557172 QaT)) (.neg (.mul 1091584 Wx))) (.neg (.mul 356980 Qa5))) (.mul 58188 WG)) (.mul 1291776 W0)) (.neg (.mul 265642 W7))) (.neg (.mul 10387 WB))) (.mul 22338 Ws)) (.mul 26180 WL))
private def Ji:FQ.R:=.le W0 Qa1
private def Yd:FQ.R:=.le (.add Qgh QeX) Wx
private def Jj:FQ.R:=.le W0 Q3d
private def Y0:FQ.R:=.le W0 (.k 266)
private def YD:FQ.R:=.le (.add Qe5 Qgh) Wx
private def YU:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 891392 Q5) (.mul 891392 QI)) (.neg (.mul 2183168 QJ))) (.mul 534412 QQ)) (.mul 557172 QaT)) (.neg (.mul 1091584 Wx))) (.neg (.mul 356980 Qa5))) (.mul 58188 WL)) (.mul 1291776 W0)) (.neg (.mul 265642 W7))) (.neg (.mul 10387 WG))) (.mul 22338 Ws)) (.mul 26180 WB))
private def YG:FQ.R:=.le W0 (.k 698)
private def Yo:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add XHA (.mul 6043689 QQ)) (.mul 6241874 QaT)) WrJ) (.neg (.mul 3962981 Qa5))) (.mul 594662 WL)) (.mul 15672942 WG)) (.neg (.mul 3021694 W7))) (.mul 681746 Q3)) (.neg (.mul 123867 W0))) (.mul 247734 Ws)) (.mul 297179 WB))
private def Jp:FQ.R:=.eq W0 QbP
private def Bx:FQ.R:=.le (.mul 256 WG) W7
private def Y1:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 14803956828292252 Q5) (.mul 2199737959605672 QI)) (.neg (.mul 35195807353690752 QJ))) (.mul 8675854391027740 QQ)) (.mul 8922049285817636 QaT)) (.neg (.mul 17597903676845376 Wx))) (.neg (.mul 5714229980198796 Qa5))) (.mul 822823355635462 Ws)) (.mul 13190346467295608 WL)) (.neg (.mul 4251138356733406 W7))) (.neg (.mul 166465000477489 W0))) (.mul 324481758394654 WB)) (.mul 435305513273248 WG))
private def Yj:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add XHA (.mul 6043689 QQ)) (.mul 6241874 QaT)) WrJ) (.neg (.mul 3962981 Qa5))) (.mul 594662 WL)) (.mul 15672942 WG)) (.neg (.mul 3021694 W7))) (.mul 681746 Q3)) (.neg (.mul 123867 Ws))) (.mul 247734 W0)) (.mul 297179 WB))
private def By:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add XJ1 Xjq) XLz) (.mul 33166563 QQ)) (.mul 34254135 QaT)) XLF) (.neg (.mul 21748435 Qa5))) (.mul 3262315 WG)) (.mul 85906367 W0)) (.neg (.mul 16583131 W7))) (.mul 3742280 Q3)) (.neg (.mul 679639 WB))) (.mul 1359277 Ws)) (.mul 1631133 WL))
private def Jq:FQ.R:=.le (.mul 256 W0) W7
private def Y2:FQ.R:=.eq Ws Qdf
private def JC:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add XJ1 Xjq) XLz) (.mul 33166565 QQ)) (.mul 34254132 QaT)) XLF) (.neg (.mul 21748423 Qa5))) (.mul 150000050 WL)) (.mul 85907344 WG)) (.neg (.mul 16583148 W7))) (.mul 387933 Q3)) (.neg (.mul 679645 W0))) (.mul 1359275 Ws)) (.mul 1631132 WB))
private def Yp:FQ.R:=.eq W0 Qdf
private def JD:FQ.R:=.le WG QaG
private def JE:FQ.R:=.eq Wx (.k 3072)
private def Bz:FQ.R:=.le WG (.k 205)
private def YH:FQ.R:=.le (.mul 512 WG) W7
private def Yk:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add XHA (.mul 6043689 QQ)) (.mul 6241874 QaT)) WrJ) (.neg (.mul 3962981 Qa5))) (.mul 594662 WG)) (.mul 15672942 W0)) (.neg (.mul 3021694 W7))) (.mul 681746 Q3)) (.neg (.mul 123867 WB))) (.mul 247734 Ws)) (.mul 297179 WL))
private def YV:FQ.R:=.eq WB Qdf
private def JF:FQ.R:=.le W0 QaG
private def Yu:FQ.R:=.le (.add QbQ Qe5) Wx
private def JH:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add XHA (.mul 6043689 QQ)) (.mul 6241874 QaT)) WrJ) (.neg (.mul 3962981 Qa5))) (.mul 594662 Ws)) (.mul 15672942 W0)) (.neg (.mul 3021694 W7))) (.mul 681746 Q3)) (.neg (.mul 123867 WL))) (.mul 247734 WB)) (.mul 297179 WG))
private def Y3:FQ.R:=.eq WL Qdf
private def Jr:FQ.R:=.le W0 (.k 205)
private def Y4:FQ.R:=.eq Ws Qdv
private def JI:FQ.R:=.eq W0 Qdv
private def Y5:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add ZeW (.mul 652177 WG)) WrD) ZgL) ZgF) (.neg (.mul 131375 WB))) (.mul 250773 Ws)) (.mul 376351 WL))
private def YI:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 250123908 Q5) XJQ) (.neg (.mul 420346023 QJ))) (.mul 103865173 QQ)) (.mul 107965017 QaT)) (.neg (.mul 211830150 Wx))) (.neg (.mul 68976822 Qa5))) (.mul 9436059 WG)) (.mul 158556276 W0)) (.neg (.mul 50642028 W7))) (.mul 12338526 Q3)) (.neg (.mul 1932798 WB))) (.mul 3865596 Ws)) (.mul 5284064 WL))
private def YW:FQ.R:=.eq WB Qdv
private def Yq:FQ.R:=.le (.mul 512 W0) W7
private def Y6:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 14803956828292252 Q5) (.mul 2199737959605672 QI)) (.neg (.mul 35195807353690752 QJ))) (.mul 8675854391027740 QQ)) (.mul 8922049285817636 QaT)) (.neg (.mul 17597903676845376 Wx))) (.neg (.mul 5714229980198796 Qa5))) (.mul 822823355635462 WG)) (.mul 13190346467295608 W0)) (.neg (.mul 4251138356733406 W7))) (.neg (.mul 166465000477489 WB))) (.mul 324481758394654 Ws)) (.mul 435305513273248 WL))
private def YE:FQ.R:=.eq WB QGI
private def Yv:FQ.R:=.le (.mul 2048 W0) W7
private def BA:FQ.R:=.le QGI WB
private def JJ:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 250123908 Q5) XJQ) (.neg (.mul 420346023 QJ))) (.mul 103865173 QQ)) (.mul 107965017 QaT)) (.neg (.mul 211830150 Wx))) (.neg (.mul 68976822 Qa5))) (.mul 9436059 Ws)) (.mul 158556276 WG)) (.neg (.mul 50642028 W7))) (.mul 12338526 Q3)) (.neg (.mul 1932798 W0))) (.mul 3865596 WB)) (.mul 5284064 WL))
private def BB:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 227275727 Q5) Q3q) (.neg (.mul 214840750 QJ))) (.mul 88521965 QQ)) (.mul 89050853 QaT)) (.neg (.mul 44120268 Wx))) (.neg (.mul 57757872 Qa5))) (.mul 7442177 Ws)) Zgx) (.neg (.mul 42288581 W7))) Qhm) (.neg (.mul 1611854 W0))) (.mul 2800336 WB)) (.mul 4591072 WL))
private def Y7:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 218330517 Q5) XKa) (.neg (.mul 249520342 QJ))) (.mul 70963007 QQ)) (.mul 104459708 QaT)) (.neg (.mul 127306760 Wx))) (.neg (.mul 65514790 Qa5))) (.neg (.mul 19472449 Qcs))) (.mul 9446750 Ws)) (.neg (.mul 32424612 W7))) Qcq) (.neg (.mul 902953 WG))) (.mul 4204734 WB)) (.mul 2806299 WL))
private def JK:FQ.R:=.lt QP (.k 197800)
private def JL:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add WGd (.mul 6014660 QQ)) (.mul 6270902 QaT)) (.neg (.mul 3106489 Wx))) (.neg (.mul 3958896 Qa5))) (.mul 544855 WL)) QCJ) (.neg (.mul 2990960 W7))) (.mul 746944 Q3)) (.neg (.mul 110522 Ws))) (.mul 237265 WG)) (.mul 306188 W0))
private def YX:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add ZeW (.mul 652177 WL)) QCJ) ZgL) ZgF) (.neg (.mul 131375 Ws))) (.mul 250773 WG)) (.mul 376351 W0))
private def YJ:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 218330517 Q5) XKa) (.neg (.mul 249520342 QJ))) (.mul 70963007 QQ)) (.mul 104459708 QaT)) (.neg (.mul 127306760 Wx))) (.neg (.mul 65514790 Qa5))) (.neg (.mul 19472449 Qcs))) (.mul 9446750 WL)) (.neg (.mul 32424612 W7))) Qcq) (.neg (.mul 902953 Ws))) (.mul 4204734 WG)) (.mul 2806299 W0))
private def JM:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add WGd (.mul 6043969 QQ)) (.mul 6241593 QaT)) (.neg (.mul 9546152 Wx))) (.neg (.mul 3962559 Qa5))) (.mul 594366 WL)) (.mul 12925190 WB)) (.neg (.mul 3022041 W7))) (.mul 54700 Q3)) (.neg (.mul 123911 Ws))) (.mul 247615 WG)) (.mul 297267 W0))
private def JN:FQ.R:=.lt (.k 620832000) (.add (.mul 2388 QuT) (.mul 2796 QP))
private def Y8:FQ.R:=.lt (.add (.k 104400) QP) (.add QK QuT)
private def JO:FQ.R:=.lt (.sub (.sub (.add (.add ZUp (.mul 2221727 Q5)) (.mul 1110712 QI)) (.mul 1106960 QJ)) (.mul 110208 QP)) (.k 281316000000)
private def JP:FQ.R:=.le (.add QSp (.k 18000)) (.add ZL (.mul 4 QuT))
private def YK:FQ.R:=.le (.mul 128 W0) W7
private def Y9:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add WGd (.mul 6014660 QQ)) (.mul 6270902 QaT)) (.neg (.mul 3106489 Wx))) (.neg (.mul 3958896 Qa5))) (.mul 544855 WB)) WrD) (.neg (.mul 2990960 W7))) (.mul 746944 Q3)) (.neg (.mul 110522 Ws))) (.mul 237265 WL)) (.mul 306188 WG))
private def Ja:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add ZeW (.mul 652177 WB)) WrD) ZgL) ZgF) (.neg (.mul 131375 Ws))) (.mul 250773 WL)) (.mul 376351 WG))
private def YL:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 250123908 Q5) XJQ) (.neg (.mul 420346023 QJ))) (.mul 103865173 QQ)) (.mul 107965017 QaT)) (.neg (.mul 211830150 Wx))) (.neg (.mul 68976822 Qa5))) (.mul 9436059 WB)) (.mul 158556276 W0)) (.neg (.mul 50642028 W7))) (.mul 12338526 Q3)) (.neg (.mul 1932798 Ws))) (.mul 3865596 WL)) (.mul 5284064 WG))
private def Jb:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 218330517 Q5) XKa) (.neg (.mul 249520342 QJ))) (.mul 70963007 QQ)) (.mul 104459708 QaT)) (.neg (.mul 127306760 Wx))) (.neg (.mul 65514790 Qa5))) (.neg (.mul 19472449 Qcs))) (.mul 9446750 WB)) (.neg (.mul 32424612 W7))) Qcq) (.neg (.mul 902953 Ws))) (.mul 4204734 WL)) (.mul 2806299 WG))
private def JQ:FQ.R:=.lt (.add (.k 4348000) Q3t) XHm
private def JR:FQ.R:=.lt (.k 140000) (.add (.add (.add V5 QLU) VK) Vp)
private def BC:FQ.R:=.le (.add Qgh Q3) (.add Wx (.k 120))
private def BD:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add XJ1 Xjq) XLz) (.mul 33166563 QQ)) (.mul 34254135 QaT)) XLF) (.neg (.mul 21748435 Qa5))) (.mul 3262315 WL)) (.mul 85906367 WG)) (.neg (.mul 16583131 W7))) (.mul 3742280 Q3)) (.neg (.mul 679639 W0))) (.mul 1359277 Ws)) (.mul 1631133 WB))
private def BE:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add XJ1 (.mul 87518778 QI)) XLz) (.mul 33166443 QQ)) (.mul 34254254 QaT)) XLF) (.neg (.mul 21485530 Qa5))) (.mul 2522329 WG)) QCJ) (.neg (.mul 16368365 W7))) (.mul 4438472 Q3)) (.neg (.mul 564222 W0))) (.mul 1343151 Ws)) (.mul 1680345 WL))
private def BF:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 2244672 Q5) (.mul 213056 QI)) (.neg (.mul 5381504 QJ))) (.mul 1341540 QQ)) (.mul 1349212 QaT)) (.neg (.mul 2690752 Wx))) (.neg (.mul 903132 Qa5))) (.mul 132188 WG)) (.mul 2031616 WB)) (.neg (.mul 616184 W7))) (.neg (.mul 15446 W0))) (.mul 53734 Ws)) (.mul 65533 WL))
private def BG:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add ZeW (.mul 652177 WG)) QXa) ZgL) ZgF) (.neg (.mul 131375 W0))) (.mul 250773 Ws)) (.mul 376351 WB))
private def BH:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 68800 Q5) (.mul 68800 QI)) (.neg (.mul 137600 QJ))) (.mul 34052 QQ)) (.mul 34748 QaT)) (.neg (.mul 68800 Wx))) (.neg (.mul 21820 Qa5))) (.mul 2492 WG)) (.neg (.mul 16824 W7))) (.neg (.mul 582 W0))) (.mul 1366 Ws)) (.mul 1733 WB))
private def BI:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 2244672 Q5) (.mul 213056 QI)) (.neg (.mul 5381504 QJ))) (.mul 1341540 QQ)) (.mul 1349212 QaT)) (.neg (.mul 2690752 Wx))) (.neg (.mul 903132 Qa5))) (.mul 132188 W0)) (.mul 2031616 WB)) (.neg (.mul 616184 W7))) (.neg (.mul 15446 WG))) (.mul 53734 Ws)) (.mul 65533 WL))
private def BJ:FQ.R:=.le WG (.k 161)
private def BK:FQ.R:=.le W0 (.k 316)
private def BL:FQ.R:=.le W0 (.k 550)
private def BM:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add XJ1 (.mul 87518778 QI)) XLz) (.mul 33166443 QQ)) (.mul 34254254 QaT)) XLF) (.neg (.mul 21485530 Qa5))) (.mul 2522329 WL)) QUL) (.neg (.mul 16368365 W7))) (.mul 4438472 Q3)) (.neg (.mul 564222 W0))) (.mul 1343151 Ws)) (.mul 1680345 WB))
private def YM:FQ.R:=.le (.add Qhd Qe5) Wx
private def Jc:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 14803956828292252 Q5) (.mul 2199737959605672 QI)) (.neg (.mul 35195807353690752 QJ))) (.mul 8675854391027740 QQ)) (.mul 8922049285817636 QaT)) (.neg (.mul 17597903676845376 Wx))) (.neg (.mul 5714229980198796 Qa5))) (.mul 822823355635462 W0)) (.mul 13190346467295608 WB)) (.neg (.mul 4251138356733406 W7))) (.neg (.mul 166465000477489 WL))) (.mul 324481758394654 Ws)) (.mul 435305513273248 WG))
private def JS:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 891392 Q5) (.mul 891392 QI)) (.neg (.mul 2183168 QJ))) (.mul 534412 QQ)) (.mul 557172 QaT)) (.neg (.mul 1091584 Wx))) (.neg (.mul 356980 Qa5))) (.mul 58188 W0)) (.mul 1291776 WB)) (.neg (.mul 265642 W7))) (.neg (.mul 10387 WL))) (.mul 22338 Ws)) (.mul 26180 WG))
private def JT:FQ.R:=.le WB (.k 698)
private def JU:FQ.R:=.eq WG Qdf
private def JV:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 14803956828292252 Q5) (.mul 2199737959605672 QI)) (.neg (.mul 35195807353690752 QJ))) (.mul 8675854391027740 QQ)) (.mul 8922049285817636 QaT)) (.neg (.mul 17597903676845376 Wx))) (.neg (.mul 5714229980198796 Qa5))) (.mul 822823355635462 WL)) (.mul 13190346467295608 W0)) (.neg (.mul 4251138356733406 W7))) (.neg (.mul 166465000477489 WG))) (.mul 324481758394654 Ws)) (.mul 435305513273248 WB))
private def JW:FQ.R:=.le Q3 Qdf
private def JX:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add ZeW (.mul 652177 Ws)) QXa) ZgL) ZgF) (.neg (.mul 131375 WG))) (.mul 250773 WB)) (.mul 376351 W0))
private def BN:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 250123908 Q5) XJQ) (.neg (.mul 420346023 QJ))) (.mul 103865173 QQ)) (.mul 107965017 QaT)) (.neg (.mul 211830150 Wx))) (.neg (.mul 68976822 Qa5))) (.mul 9436059 Ws)) (.mul 158556276 WL)) (.neg (.mul 50642028 W7))) (.mul 12338526 Q3)) (.neg (.mul 1932798 WG))) (.mul 3865596 WB)) (.mul 5284064 W0))
private def BO:FQ.R:=.eq WG Qdv
private def BP:FQ.R:=.eq WG QGI
private def BQ:FQ.R:=.le (.add QbQ Qhd) Wx
private def BR:FQ.R:=.le QGI W0
private def BS:FQ.R:=.le (.mul 2048 WG) W7
private def BT:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 227275727 Q5) Q3q) (.neg (.mul 214840750 QJ))) (.mul 88521965 QQ)) (.mul 89050853 QaT)) (.neg (.mul 44120268 Wx))) (.neg (.mul 57757872 Qa5))) (.mul 7442177 WB)) ZVr) (.neg (.mul 42288581 W7))) Qhm) (.neg (.mul 1611854 W0))) (.mul 2800336 WL)) (.mul 4591072 WG))
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower
private def Ym:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add XG8 (.mul 9991474 WB)) (.mul 83547741 Ws)) QdQ) Qfo) XJv) XJN) XJ2) (.mul 3481622 WL)) (.mul 5351479 WG))
private def YR:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 80652459 Xv) XiF) XhH) (.mul 19304718 Qes)) (.mul 19813251 Qer)) (.mul (-39117368) Wx)) (.mul (-12163137) Qeq)) (.mul 2335810 WrS)) (.mul 1257436 WB)) QIv) QdQ) Qfo) (.mul (-9775631) W7)) Qcq) (.mul 420693 QfU)) (.mul 664315 WL)) (.mul 1019641 WG))
private def Bo:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add XH6 XJG) (.mul 3846751 Qes)) (.mul 3929849 Qer)) (.mul (-7776000) Wx)) (.mul (-2611683) Qeq)) Qhx) (.mul 297605 WB)) (.mul 5818668 Ws)) QdQ) Qfo) (.mul (-1723971) W7)) Qcq) (.mul 44687 QfU)) (.mul 76814 WL)) (.mul 220804 WG))
private def Uf:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 276216666 Xv) Xjr) Wq9) (.mul 32258905 Qes)) (.mul 35161792 Qer)) (.mul (-67420097) Wx)) (.mul (-23000984) Qeq)) Qhx) (.mul 3691220 WB)) (.mul 32970528 WL)) Qkm) Qfo) (.mul (-15196810) W7)) Qcq) (.mul 328127 QfU)) (.mul 1588746 W0)) (.mul 1519686 Ws))
private def Bp:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add XG8 (.mul 9991474 WB)) (.mul 83547741 WL)) Qkm) Qfo) XJv) XJN) XJ2) (.mul 3481622 W0)) (.mul 5351479 Ws))
private def Ug:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add ZeU (.mul 852111 WL)) QUL) QdQ) Qfo) ZfN) ZfY) Zgm) (.mul 89960 WB)) (.mul 425911 Ws))
private def Jz:FQ.R:=.le (.add Qe5 QaG) Wx
private def Uh:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add Zwp (.mul 749309 WL)) (.mul 9190608 WG)) QdQ) Qfo) Zxy) Qcq) ZyF) (.mul 290323 WB)) (.mul 277429 Ws))
private def JA:FQ.R:=.le QeX XIS
private def Ui:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add Zwp (.mul 749309 WL)) (.mul 9190608 WB)) Qkm) Qfo) Zxy) Qcq) ZyF) (.mul 290323 W0)) (.mul 277429 Ws))
private def Uj:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add ZeU (.mul 852111 WL)) QCJ) Qkm) Qfo) ZfN) ZfY) Zgm) (.mul 89960 W0)) (.mul 425911 Ws))
private def JB:FQ.R:=.le (.mul 256 WB) XHZ
private def Uk:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add ZeU (.mul 852111 WG)) QCJ) QdQ) Qfo) ZfN) ZfY) Zgm) (.mul 89960 Ws)) (.mul 425911 WL))
private def Ul:FQ.R:=.le (.add Qgh QaG) Wx
private def Um:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add Zwp (.mul 749309 WG)) (.mul 9190608 WB)) QdQ) Qfo) Zxy) Qcq) ZyF) (.mul 290323 Ws)) (.mul 277429 WL))
private def YA:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 318909531 Xv) (.mul 204880126 QI)) (.mul (-321993049) QJ)) (.mul 82544294 Qes)) (.mul 125419409 Qer)) (.mul (-153391497) Wx)) (.mul (-76910391) Qeq)) (.mul (-24254499) WHj)) (.mul 10101325 WB)) Qn0) QdQ) Qfo) (.mul (-38959972) W7)) Qcq) (.mul 1255291 QfU)) (.mul 4726359 WL)) (.mul 3293293 WG))
private def YB:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 86774549 Xv) (.mul 38383218 QI)) (.mul (-47500848) QJ)) (.mul 14066687 Qes)) (.mul 24316731 Qer)) (.mul (-27838845) Wx)) (.mul (-13772407) Qeq)) (.mul (-5271987) WHj)) (.mul 1649294 WB)) (.mul 16911715 Ws)) QdQ) Qfo) (.mul (-7722151) W7)) Qcq) (.mul 574557 QfU)) (.mul 460158 WL)) (.mul 673916 WG))
private def Un:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add ZeU (.mul 852111 WB)) QXa) Qkm) Qfo) ZfN) ZfY) Zgm) (.mul 89960 W0)) (.mul 425911 Ws))
private def Uo:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 80652459 Xv) XiF) XhH) (.mul 19304718 Qes)) (.mul 19813251 Qer)) (.mul (-39117368) Wx)) (.mul (-12163137) Qeq)) (.mul 2335810 WrS)) (.mul 1257436 Ws)) QCJ) Qqp) Qfo) (.mul (-9775631) W7)) Qcq) (.mul 420693 QfU)) (.mul 664315 WG)) (.mul 1019641 W0))
private def Up:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add XG8 (.mul 9991474 WL)) (.mul 83547741 WG)) QdQ) Qfo) XJv) XJN) XJ2) (.mul 3481622 Ws)) (.mul 5351479 WB))
private def Uq:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add ZeU (.mul 852111 WL)) QUL) QdQ) Qfo) ZfN) ZfY) Zgm) (.mul 89960 Ws)) (.mul 425911 WB))
private def YS:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add Zwp (.mul 749309 WB)) (.mul 9190608 Ws)) QdQ) Qfo) Zxy) Qcq) ZyF) (.mul 290323 WL)) (.mul 277429 WG))
private def Bq:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add ZeU (.mul 852111 WB)) QIv) QdQ) Qfo) ZfN) ZfY) Zgm) (.mul 89960 WL)) (.mul 425911 WG))
private def YT:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 276216666 Xv) Xjr) Wq9) (.mul 32258905 Qes)) (.mul 35161792 Qer)) (.mul (-67420097) Wx)) (.mul (-23000984) Qeq)) Qhx) (.mul 3691220 WB)) (.mul 32970528 Ws)) QdQ) Qfo) (.mul (-15196810) W7)) Qcq) (.mul 328127 QfU)) (.mul 1588746 WL)) (.mul 1519686 WG))
private def Br:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add ZeU (.mul 852111 Ws)) QUL) QdQ) Qfo) ZfN) ZfY) Zgm) (.mul 89960 WB)) (.mul 425911 WL))
private def Bs:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add XG8 (.mul 9991474 Ws)) (.mul 83547741 WG)) QdQ) Qfo) XJv) XJN) XJ2) (.mul 3481622 WB)) (.mul 5351479 WL))
private def Jm:FQ.R:=.le (.mul 256 WG) WfT
private def Bt:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 11569623253 Xv) (.mul 784813127 QI)) Xhn) (.mul 2498004044 Qes)) (.mul 2607481588 Qer)) XhJ) (.mul (-1797455892) Qeq)) Qhx) (.mul 316535647 Ws)) (.mul 7402002839 WG)) QdQ) XLl) (.mul (-1103804826) W7)) (.mul 101663167 Q3)) (.mul 18848923 QfU)) (.mul 73186942 WB)) (.mul 134808085 WL))
private def Bu:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 80652459 Xv) XiF) XhH) (.mul 19304718 Qes)) (.mul 19813251 Qer)) (.mul (-39117368) Wx)) (.mul (-12163137) Qeq)) (.mul 2335810 WrS)) (.mul 1257436 WL)) QCJ) Qzm) Qfo) (.mul (-9775631) W7)) Qcq) (.mul 420693 QfU)) (.mul 664315 WG)) (.mul 1019641 W0))
private def Jo:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add Zwp (.mul 749309 Ws)) (.mul 9190608 WB)) Qqp) Qfo) Zxy) Qcq) ZyF) (.mul 290323 WG)) (.mul 277429 W0))
private def YC:FQ.R:=.le (.add QeW QaG) Wx
private def Bv:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add Zwp (.mul 749309 Ws)) (.mul 9190608 WG)) QdQ) Qfo) Zxy) Qcq) ZyF) (.mul 290323 WB)) (.mul 277429 WL))
private def Bw:FQ.R:=.le (.k 2432) Wx
private def Ur:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 276216666 Xv) Xjr) Wq9) (.mul 32258905 Qes)) (.mul 35161792 Qer)) (.mul (-67420097) Wx)) (.mul (-23000984) Qeq)) Qhx) (.mul 3691220 WB)) (.mul 32970528 WG)) QdQ) Qfo) (.mul (-15196810) W7)) Qcq) (.mul 328127 QfU)) (.mul 1588746 Ws)) (.mul 1519686 WL))
private def Us:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add XG8 (.mul 9991474 WB)) (.mul 83547741 WG)) QdQ) Qfo) XJv) XJN) XJ2) (.mul 3481622 Ws)) (.mul 5351479 WL))
private def Ut:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add Zwp (.mul 749309 WB)) (.mul 9190608 WL)) Qkm) Qfo) Zxy) Qcq) ZyF) (.mul 290323 Ws)) (.mul 277429 W0))
private def B4:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add ZeU (.mul 852111 WB)) QXa) Qkm) Qfo) ZfN) ZfY) Zgm) (.mul 89960 Ws)) (.mul 425911 W0))
private def B5:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add Zwp (.mul 749309 Ws)) (.mul 9190608 WL)) Qkm) Qfo) Zxy) Qcq) ZyF) (.mul 290323 W0)) (.mul 277429 WB))
private def B6:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add ZeU (.mul 852111 Ws)) QXa) Qkm) Qfo) ZfN) ZfY) Zgm) (.mul 89960 W0)) (.mul 425911 WB))
private def B7:FQ.R:=.le Qe5 XIS
private def Ju:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add ZeU (.mul 852111 Ws)) QCJ) Qqp) Qfo) ZfN) ZfY) Zgm) (.mul 89960 WG)) (.mul 425911 W0))
private def Be:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add XG8 (.mul 9991474 Ws)) (.mul 83547741 WB)) Qqp) Qfo) XJv) XJN) XJ2) (.mul 3481622 WG)) (.mul 5351479 W0))
private def B8:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 80652459 Xv) XiF) XhH) (.mul 19304718 Qes)) (.mul 19813251 Qer)) (.mul (-39117368) Wx)) (.mul (-12163137) Qeq)) (.mul 2335810 WrS)) (.mul 1257436 WB)) QXa) Qkm) Qfo) (.mul (-9775631) W7)) Qcq) (.mul 420693 QfU)) (.mul 664315 Ws)) (.mul 1019641 W0))
private def B9:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add Zwp (.mul 749309 WB)) (.mul 9190608 WG)) QdQ) Qfo) Zxy) Qcq) ZyF) (.mul 290323 Ws)) (.mul 277429 WL))
private def Ua:FQ.R:=.le (.mul 256 WG) XHZ
private def YY:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 380730093 Xv) XhU) XhG) (.mul 91827719 Qes)) (.mul 115854784 Qer)) (.mul (-147998317) Wx)) (.mul (-38161470) Qeq)) Qhx) (.mul 34896208 WB)) Qn0) Qkm) Xi9) (.mul (-78643705) W7)) Zyk) (.mul 5118518 QfU)) QdQ) (.mul 1947018 WL))
private def YP:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 100000360 Xv) WGP) VpM) (.mul 35526298 Qes)) (.mul 42053771 Qer)) (.mul (-25297564) Wx)) (.mul (-15340958) Qeq)) Qhx) (.mul 12954346 WB)) QIv) Qkm) WGz) (.mul (-28028758) W7)) Xy) (.mul 1609579 QfU)) QdQ) (.mul 719683 WL))
private def Yy:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 22557412 Xv) (.mul 6278831 QI)) Zxw) (.mul 5656995 Qes)) (.mul 7001783 Qer)) (.mul (-4221496) Wx)) (.mul (-2346552) Qeq)) Qhx) (.mul 2155822 WB)) QIv) Qkm) Qfo) (.mul (-4830350) W7)) Qcq) (.mul 309362 QfU)) QdQ) (.mul 119765 WL))
private def YQ:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add ZTe (.mul 5595685 Qes)) (.mul 7011406 Qer)) (.mul 6939190 Wx)) (.mul (-2429754) Qeq)) ZUs) (.mul 2153049 WB)) QIv) Qkm) Qfo) (.mul (-4877768) W7)) Qcq) (.mul 322372 QfU)) QdQ) (.mul 119611 WL))
private def Yl:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 380730093 Xv) XhU) XhG) (.mul 91827719 Qes)) (.mul 115854784 Qer)) (.mul (-147998317) Wx)) (.mul (-38161470) Qeq)) Qhx) (.mul 34896208 WB)) Qn0) QdQ) Xi9) (.mul (-78643705) W7)) Zyk) (.mul 5118518 QfU)) Qqp) (.mul 1947018 WG))
private def Yt:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 921810308 Xv) (.mul 360905324 QI)) (.mul (-526093084) QJ)) (.mul 201980718 Qes)) (.mul 233167213 Qer)) (.mul (-435147331) Wx)) (.mul (-78871641) Qeq)) Qhx) (.mul 65472412 WB)) QIv) QdQ) WGz) (.mul (-165066338) W7)) Xy) (.mul 11187493 QfU)) (.mul 2920647 WL)) (.mul 3718483 WG))
private def Bf:FQ.R:=.le QD6 WQt
private def Jv:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add ZTd (.mul 54133908 Qes)) (.mul 68716764 Qer)) (.mul (-122850073) Wx)) (.mul (-22681936) Qeq)) Qhx) (.mul 20827349 Ws)) (.mul 81661753 WL)) Qkm) WGz) (.mul (-47191225) W7)) Xy) (.mul 3119778 QfU)) QdQ) (.mul 1157072 WB))
private def Bg:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 22557412 Xv) (.mul 6278831 QI)) Zxw) (.mul 5656995 Qes)) (.mul 7001783 Qer)) (.mul (-4221496) Wx)) (.mul (-2346552) Qeq)) Qhx) (.mul 2155822 Ws)) QXa) Qkm) Qfo) (.mul (-4830350) W7)) Qcq) (.mul 309362 QfU)) QdQ) (.mul 119765 WB))
private def Jw:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add ZTe (.mul 5595685 Qes)) (.mul 7011406 Qer)) (.mul 6939190 Wx)) (.mul (-2429754) Qeq)) ZUs) (.mul 2153049 Ws)) QXa) Qkm) Qfo) (.mul (-4877768) W7)) Qcq) (.mul 322372 QfU)) QdQ) (.mul 119611 WB))
private def YZ:FQ.R:=.le (.mul 256 WL) WfT
private def Jk:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1271269658 Xv) (.mul 1015172944 QI)) (.mul (-1211290587) QJ)) (.mul 302142515 Qes)) (.mul 706380473 Qer)) (.mul (-605645304) Wx)) (.mul (-292000284) Qeq)) (.mul (-119596666) WHj)) (.mul 100051681 WB)) (.mul 267091658 Ws)) Qkm) Qfo) (.mul (-268791915) W7)) (.mul 35337996 Q3)) (.mul 25509784 QfU)) QdQ) (.mul 5558427 WL))
private def Yz:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 67687430 Xv) (.mul 28840483 QI)) (.mul (-38132058) QJ)) (.mul 5780003 Qes)) (.mul 25033018 Qer)) (.mul (-10426111) Wx)) (.mul (-11559606) Qeq)) (.mul (-6204510) WHj)) (.mul 1371013 WB)) QIv) Qkm) Qfo) (.mul (-5265997) W7)) Qcq) (.mul 745277 QfU)) QdQ) (.mul 76165 WL))
private def Jl:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add ZTd (.mul 54133908 Qes)) (.mul 68716764 Qer)) (.mul (-122850073) Wx)) (.mul (-22681936) Qeq)) Qhx) (.mul 20827349 WB)) (.mul 81661753 Ws)) Qkm) WGz) (.mul (-47191225) W7)) Xy) (.mul 3119778 QfU)) QdQ) (.mul 1157072 WL))
private def Bh:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 11601606892 Xv) (.mul 799835369 QI)) (.mul (-10142051567) QJ)) (.mul 2363861577 Qes)) (.mul 2707166106 Qer)) (.mul (-5071027283) Wx)) (.mul (-1031705035) Qeq)) (.mul 785945816 WrS)) (.mul 876791291 WB)) (.mul 10914113949 Ws)) Qkm) XLl) (.mul (-1909364036) W7)) Qej) (.mul 112011354 QfU)) QdQ) (.mul 48710627 WL))
private def Bi:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 380730093 Xv) XhU) XhG) (.mul 91827719 Qes)) (.mul 115854784 Qer)) (.mul (-147998317) Wx)) (.mul (-38161470) Qeq)) Qhx) (.mul 34896208 Ws)) Qqp) Qkm) Xi9) (.mul (-78643705) W7)) Zyk) (.mul 5118518 QfU)) QdQ) (.mul 1947018 WB))
private def Bj:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 11601606892 Xv) (.mul 799835369 QI)) (.mul (-10142051567) QJ)) (.mul 2363861577 Qes)) (.mul 2707166106 Qer)) (.mul (-5071027283) Wx)) (.mul (-1031705035) Qeq)) (.mul 785945816 WrS)) (.mul 876791291 Ws)) (.mul 10914113949 WL)) Qkm) XLl) (.mul (-1909364036) W7)) Qej) (.mul 112011354 QfU)) QdQ) (.mul 48710627 WB))
private def Bk:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 11569623253 Xv) (.mul 784813127 QI)) Xhn) (.mul 2379629865 Qes)) (.mul 2725855767 Qer)) XhJ) (.mul (-986428309) Qeq)) Qhx) (.mul 884747110 Ws)) (.mul 6667260352 WL)) Qkm) XLl) (.mul (-1923385771) W7)) Qej) (.mul 112201864 QfU)) QdQ) (.mul 49152617 WB))
private def Bl:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add ZTe (.mul 5595685 Qes)) (.mul 7011406 Qer)) (.mul 6939190 Wx)) (.mul (-2429754) Qeq)) ZUs) (.mul 2153049 Ws)) QCJ) Qqp) Qfo) (.mul (-4877768) W7)) Qcq) (.mul 322372 QfU)) Qkm) (.mul 119611 W0))
private def Jx:FQ.R:=.le QNy WQt
private def Ub:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 921810308 Xv) (.mul 360905324 QI)) (.mul (-526093084) QJ)) (.mul 201980718 Qes)) (.mul 233167213 Qer)) (.mul (-435147331) Wx)) (.mul (-78871641) Qeq)) Qhx) (.mul 65472412 WB)) QXa) Qkm) WGz) (.mul (-165066338) W7)) Xy) (.mul 11187493 QfU)) (.mul 2920647 Ws)) (.mul 3718483 W0))
private def Uc:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add ZTd (.mul 54133908 Qes)) (.mul 68716764 Qer)) (.mul (-122850073) Wx)) (.mul (-22681936) Qeq)) Qhx) (.mul 20827349 WB)) (.mul 81661753 WL)) Qkm) WGz) (.mul (-47191225) W7)) Xy) (.mul 3119778 QfU)) Qn0) (.mul 1157072 W0))
private def Ud:FQ.R:=.le (.mul 256 WB) WfT
private def Ue:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add ZTd (.mul 54133908 Qes)) (.mul 68716764 Qer)) (.mul (-122850073) Wx)) (.mul (-22681936) Qeq)) Qhx) (.mul 20827349 Ws)) (.mul 81661753 WB)) Qqp) WGz) (.mul (-47191225) W7)) Xy) (.mul 3119778 QfU)) Qkm) (.mul 1157072 W0))
private def Bm:FQ.R:=.le Qn (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 67687430 Xv) (.mul 28840483 QI)) (.mul (-38132058) QJ)) (.mul 5780003 Qes)) (.mul 25033018 Qer)) (.mul (-10426111) Wx)) (.mul (-11559606) Qeq)) (.mul (-6204510) WHj)) (.mul 1371013 WB)) QIv) QdQ) Qfo) (.mul (-5265997) W7)) Qcq) (.mul 745277 QfU)) Qqp) (.mul 76165 WG))
private def Jy:FQ.R:=.le QD6 Zff
end ProximityPrize.SubmissionBinaryLower
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem AE73R1222H64:Rules53 .a 64 ⟨603776,0,-1910496,496492,458756,-955248,-107284,0,287475,1251776,0,6022437082,-435758,137988,22697,0,22998⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc;have B:=h.pay.pole.1;have C:=h.bi;have D:=h.cz;have F:=h.so;have J:=h.q.hL;have K:=h.q.hi;have V:=h.q.hv.2;have W:=h.q.hv.1;have l:=h.q.he.2;have o:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·exact _P fun z=>_14 0 z ez z0x0 re ezr A C F un D z0x1 z0x3 d0x0
   ·rcases step53 k (-1) with d1x0|d1x0
    ·exact _P fun z=>_14 1 z V re A F W z0x0 B ut D z0x1 z0x3 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 r (0) with d3x0|d3x0
      ·exact _P fun z=>_14 2 z z0x0 d2x0 ezr A C d3x0 d1x0 B re D z0x1 z0x3
      ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d4x0|d4x0
       ·exact _P fun z=>_15 0 z d0x1 z0x0 d4x0 d2x0 A C ay ez B ut D z0x1 z0x3 erz d3x0
       ·rcases step53 e (0) with d5x0|d5x0
        ·exact _P fun z=>_14 3 z d1x0 d5x0 z0x0 A C d2x0 d3x0 B ut D z0x1 z0x3
        ·exact _P fun z=>_15 1 z z0x0 erz d5x0 A C ez W B ut D z0x1 z0x3 h.oddLimit d4x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact _P fun z=>_3 0 z z0x0 d0x1 ez vr V A C K B ut D z0x1 z0x3 d2x1
   ·exact _P fun z=>_3 1 z F d0x1 ez z0x0 A C K d0x2 B ut D z0x1 z0x3 ezr
   ·exact _P fun z=>_3 2 z d0x2 ez z0x0 ut A C av K B F D z0x1 z0x3 d0x1
   ·exact _P fun z=>_3 2 z d0x2 ez z0x0 ut A C av K B F D z0x1 z0x3 d0x1
   ·exact _P fun z=>_3 3 z d0x2 ez z0x0 A C erz o B ut D z0x1 z0x3 K d0x1
   ·exact _P fun z=>_3 4 z d0x2 ez z0x0 A C K o erz B ut D z0x1 z0x3 d0x1
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·exact _P fun z=>_14 4 z ez z0x0 re ezr A C F un d0x0 z0x1 z0x4 z0x3
   ·rcases step53 k (-1) with d1x0|d1x0
    ·exact _P fun z=>_14 5 z V re A F W z0x0 B ut d1x0 z0x1 z0x4 z0x3
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 r (0) with d3x0|d3x0
      ·exact _P fun z=>_14 6 z z0x0 d2x0 ezr A C d3x0 d1x0 B re z0x1 z0x4 z0x3
      ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d4x0|d4x0
       ·exact _P fun z=>_15 2 z d0x1 z0x0 d4x0 d2x0 A C ay ez B ut d3x0 z0x1 z0x4 erz z0x3
       ·rcases step53 e (0) with d5x0|d5x0
        ·exact _P fun z=>_14 7 z d1x0 d5x0 z0x0 A C d2x0 d3x0 B ut z0x1 z0x4 z0x3
        ·exact _P fun z=>_15 3 z z0x0 erz d5x0 A C ez W B ut d4x0 z0x1 z0x4 h.oddLimit z0x3
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact _P fun z=>_3 5 z z0x0 d0x1 ez vr V A C K B ut z0x1 z0x4 d2x1 z0x3
   ·exact _P fun z=>_3 6 z F d0x1 ez z0x0 A C K d0x2 B ut ezr z0x1 z0x4 z0x3
   ·exact _P fun z=>_3 7 z d0x2 ez z0x0 ut A C av K B F d0x1 z0x1 z0x4 z0x3
   ·exact _P fun z=>_3 7 z d0x2 ez z0x0 ut A C av K B F d0x1 z0x1 z0x4 z0x3
   ·exact _P fun z=>_3 8 z d0x2 ez z0x0 A C erz o B ut d0x1 z0x1 z0x4 K z0x3
   ·exact _P fun z=>_3 9 z d0x2 ez z0x0 A C K o erz B ut d0x1 z0x1 z0x4 z0x3
  ·exact _P fun z=>_14 8 z ez ezr A C erz V h.q.hr B ut D J z0x1 z0x0
  ·exact _P fun z=>_14 9 z z0x1 ez ezr A C erz V h.q.hr B ut J z0x2 z0x0
  ·exact _P fun z=>_14 10 z ez ezr A C erz V h.q.hr B ut D J z0x1 z0x0
  ·rcases splitGap53 h.q.hp (by decide) (7) with d0x0|d0x0
   ·exact _0 0 kwz d0x0 W ez z0x0
   ·rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exact _P fun z=>_14 11 z d3x0 F d0x0 d2x0 A C ez D J z0x2 uk z0x0
      ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d4x0|d4x0
       ·rcases step53 k (-1) with d5x0|d5x0
        ·exact _P fun z=>_14 12 z d5x0 F d0x0 A W V B ut D J z0x2 z0x0
        ·rcases step53 r (16) with d6x0|d6x0
         ·exact _P fun z=>_14 13 z d6x0 d0x0 d2x0 A C d5x0 B ut D J z0x2 z0x0
         ·exact _P fun z=>_15 4 z ay l d6x0 d3x1 A C d2x0 B ut D J z0x2 d4x0 z0x0
       ·rcases step53 k (0) with d5x0|d5x0
        ·rcases step53 r (16) with d6x0|d6x0
         ·rcases step53 k (-1) with d7x0|d7x0
          ·exact _P fun z=>_14 14 z F d0x0 d7x0 A W V B ut D J z0x2 z0x0
          ·exact _P fun z=>_14 15 z d0x0 d6x0 A C d7x0 d2x0 B ut D J z0x2 z0x0
         ·rcases step53 e (0) with d7x0|d7x0
          ·exact _P fun z=>_14 16 z F d7x0 V A C d6x0 B ut D J z0x2 d2x0 z0x0
          ·exact _4 0 F W d6x0 h.b0 d5x0 ez d7x0 z0x0
        ·exact _P fun z=>_14 17 z ez d0x0 K A C d5x0 d2x0 B ut D J z0x2 z0x0
      ·exact _P fun z=>_3 10 z ez l d3x1 A C d3x2 F B ut D J z0x2 d2x0 z0x0
      ·exact _P fun z=>_3 11 z F ez d3x1 A C d3x2 l B ut D J z0x2 d2x0 z0x0
      ·exact _P fun z=>_3 10 z ez l d3x1 A C d3x2 F B ut D J z0x2 d2x0 z0x0
      ·exact _P fun z=>_3 12 z l F d3x1 A d3x2 d2x0 C B ut D J z0x2 ez z0x0
      ·exact _P fun z=>_3 13 z l F d3x2 d3x1 A C d2x0 B ut D J z0x2 ez z0x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact _P fun z=>_14 18 z d1x0 ut d2x0 A C F B ez D J z0x2 z0x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact _P fun z=>_14 19 z d1x0 d0x0 A C ut B d2x0 D J z0x2 z0x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases splitGap53 h.q.hp (by decide) (8) with d3x0|d3x0
      ·exact _5 0 d2x0 ve d1x1 d3x0 z0x0
      ·exact _P fun z=>_14 20 z ut d3x0 A C d1x0 d2x0 B D J z0x2 z0x0
  ·exact _P fun z=>_14 21 z z0x1 ez kwz A C W kz B ut J z0x2 z0x0
  ·exact _P fun z=>_14 22 z ez kwz A C W kz B ut D J z0x1 z0x0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.pay.pole.1;have B:=h.q.hL;have C:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact _P fun z=>_3 14 z h.q.hK d0x0 ie h.q.hi h.so h.q.hc h.bi C A ut h.cz B z0x1 hg
   ·exact _P fun z=>_15 5 z z0x0 d0x0 ie h.so h.q.ha h.q.hc h.bi C av A h.q.hv.1 h.cz B z0x1 hg
  ·rcases hf with d0x0|d0x0
   ·exact _P fun z=>_3 15 z h.so z0x0 ie h.q.hi C h.q.hc h.bi d0x0 A ut h.cz B z0x2 hg
   ·exact _P fun z=>_15 6 z h.so z0x1 ie C h.q.hv.1 h.q.hc h.bi av d0x0 A un h.cz B z0x2 hg
  ·exact _P fun z=>_3 16 z h.so ie h.q.he.2 her gr h.bi cm h.q.hi A ut h.cz z0x1 z0x2 z0x0
  ·exact _P fun z=>_3 17 z hw ie h.q.he.2 her gr h.bi cm h.q.hi A ut h.cz B z0x1 z0x0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.so;have B:=h.bi;have C:=h.pay.pole.1;have D:=h.cz;have F:=h.q.hv.2;have J:=h.q.hi;have K:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_16 0 z hk F A h.q.ha d0x0 K B ie av C h.q.hv.1 D wax0 wax1 lmu hg
    ·exact _P fun z=>_15 7 z A hk F J d0x0 K B ie C ut D wax0 wax1 lmu hg
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_16 1 z hk F A h.q.ha d0x0 K B ie av C h.q.hv.1 D hg wax0 wax3 wax1
    ·exact _P fun z=>_15 8 z A hk F J d0x0 K B ie C ut D hg wax0 wax3 wax1
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_16 2 z hk F A h.q.ha wax0 K B ie av C h.q.hv.1 D hg d0x0 lmu wax3
    ·exact _P fun z=>_15 9 z A hk F J wax0 K B ie C ut D hg d0x0 lmu wax3
   ·exact _P fun z=>_3 18 z B hk re J ie g0x0 rv A C ut D cm wax0 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact _P fun z=>_16 3 z hk F A h.q.ha d0x0 av B ie cm C un D y re lmu g0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact _P fun z=>_15 10 z A hk F J d0x0 ie B cm C ut D y d1x0 lmu g0x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact _7 0 d2x0 g0x0
     ·exact _P fun z=>_15 11 z d1x0 re rv ie hk B A J C ut D d1x1 d2x1 y g0x0
     ·exact _P fun z=>_15 12 z d1x0 re rv ie hk y B A J C ut D d1x1 d2x1 d2x0
     ·exact _P fun z=>_15 13 z d1x0 re rv ie d2x1 hk B A J C ut D d1x1 y cm
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq;have B:=h.cz;have C:=h.pay.pole.1;have D:=h.q.hv.2;have F:=h.bi;have J:=h.q.hv.1;have K:=h.q.he.2;have V:=h.so;have W:=h.q.hL;have l:=high.w2;have o:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact _1 0 hw A h.b0 D J V o wax0 hg
   ·exact _1 1 J o D wax0 h.b0 hw V A hg
   ·exact _P fun z=>_15 14 z av ut C la V h.q.hc ie D hg A B wax1 wax2 wax0
   ·exact _P fun z=>_15 15 z ie A V D la h.q.hc av hg C ut B W wax1 wax0
   ·exact _P fun z=>_15 16 z ie A V D la h.q.hc av wax3 C ut B wax1 hg wax0
   ·rcases splitGap53 h.q.hp (by decide) (22) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (21) with d2x0|d2x0
      ·exact _34 0 D J V d2x0 o A h.b0 hg K wax0
      ·rcases step53 r (44) with d3x0|d3x0
       ·exact _34 1 ie A h.b0 o V J hg d2x0 d3x0 wax0
       ·exact _P fun z=>_15 17 z d3x0 A D d0x0 h.q.hc F d1x0 V la C ut B W wax2 wax0
     ·exact _0 1 d0x0 d1x1 A K hg d1x3 wax0
    ·exact _P fun z=>_3 19 z d0x0 ie g0x0 cm F C h.q.hi D ut B W wax2 V wax0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact _P fun z=>_15 18 z K l d0x0 lm g0x0 F ie cm A uv B wax1 wax2 av wax0
    ·rcases splitGap53 h.q.hp (by decide) (20) with d1x0|d1x0
     ·exact _0 2 J D K d1x0 hg lm o
     ·exact _P fun z=>_15 19 z A d0x2 ie d1x0 g0x0 F d0x1 cm C ut B wax1 wax2 l wax0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact _P fun z=>_15 20 z cm o lm g0x0 F K d0x1 d1x0 C ut B wax1 wax2 A wax0
     ·exact _0 3 h.q.hi d1x0 d0x2 K l d1x1
    ·exact _P fun z=>_15 21 z lm K A d0x1 g0x0 F cm ie d0x2 C ut B wax1 wax2 wax0
    ·exact _P fun z=>_15 22 z cm d0x2 d0x1 ie A g0x0 F K lm C ut B wax1 wax2 wax0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact _P fun z=>_15 23 z J lm ie A g0x0 F K cm l C ut B W wax1 wax0
    ·exact _P fun z=>_15 24 z ge8 ie lm J A g0x0 F K cm l C ut B W wax1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>_15 25 z F A D g0x1 l lm la ie J C ut B W y g0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>_15 26 z F g0x1 D l lm A la ie J C ut B W y g0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>_15 27 z F A D l g0x1 lm la ie J C ut B W y g0x0
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem RangeA73Short:Rules53 .a 32 ⟨320,0,-896,244,204,-448,-76,160,100,1216,0,-256,-196,48,19,0,8⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc;have B:=h.bi;have C:=h.cz;have D:=h.so;have F:=h.q.hL;have J:=h.q.hv.2;have K:=h.q.hi;have V:=h.q.hv.1;have W:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·exact _P fun z=>_15 28 z D z0x0 ay A B V ezr d1x0 av C z0x1 z0x3 ez d0x0
    ·exact _P fun z=>_15 29 z ez z0x0 re ezr A B D V C z0x1 z0x3 yn d1x0
   ·rcases step53 k (-1) with d1x0|d1x0
    ·exact _P fun z=>_15 30 z J re A D V z0x0 uk ut C z0x1 z0x3 yn d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 r (0) with d3x0|d3x0
      ·exact _P fun z=>_15 31 z z0x0 d2x0 ezr A B d3x0 d1x0 h.pay.pole.1 re C z0x1 z0x3 yn
      ·exact _P fun z=>_8 0 z d0x1 z0x0 W d2x0 A B ay ez d0x0 ut C z0x1 z0x3 erz d3x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact _P fun z=>_8 1 z z0x0 d0x1 ez vr J A B ay K uv ut C z0x1 z0x3 d2x1
   ·exact _P fun z=>_8 2 z D d0x1 ez z0x0 A B K d0x2 ay ut C z0x1 z0x3 yn ezr
   ·exact _P fun z=>_8 3 z d0x2 ez z0x0 ut A B av K ay D C z0x1 z0x3 ezr d0x1
   ·exact _P fun z=>_8 3 z d0x2 ez z0x0 ut A B av K ay D C z0x1 z0x3 ezr d0x1
   ·exact _P fun z=>_8 4 z d0x2 ez z0x0 A B ay J K d0x0 ut C z0x1 z0x3 D d0x1
   ·exact _P fun z=>_8 5 z d0x2 ez z0x0 ay A B D J K d0x0 ut C z0x1 z0x3 d0x1
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·exact _P fun z=>_8 6 z D z0x0 ay A B V ezr d1x0 av d0x0 z0x1 z0x4 ez z0x3
    ·exact _P fun z=>_8 7 z ez z0x0 re ezr A B D V d1x0 z0x1 z0x4 yn z0x3
   ·rcases step53 k (-1) with d1x0|d1x0
    ·exact _P fun z=>_8 8 z J re A D V z0x0 uk ut d1x0 z0x1 z0x4 yn z0x3
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 r (0) with d3x0|d3x0
      ·exact _P fun z=>_8 9 z z0x0 d2x0 ezr A B d3x0 d1x0 h.pay.pole.1 re z0x1 z0x4 yn z0x3
      ·exact _P fun z=>_8 10 z d0x1 z0x0 W d2x0 A B ay ez d0x0 ut d3x0 z0x1 z0x4 erz z0x3
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact _P fun z=>_8 11 z z0x0 d0x1 ez vr J A B ay K uv ut z0x1 z0x4 d2x1 z0x3
   ·exact _P fun z=>_8 12 z D d0x1 ez z0x0 A B K d0x2 ay ut ezr z0x1 z0x4 yn z0x3
   ·exact _P fun z=>_8 13 z d0x2 ez z0x0 ut A B av K ay D d0x1 z0x1 z0x4 ezr z0x3
   ·exact _P fun z=>_8 13 z d0x2 ez z0x0 ut A B av K ay D d0x1 z0x1 z0x4 ezr z0x3
   ·exact _P fun z=>_8 14 z d0x2 ez z0x0 A B ay J K d0x0 ut d0x1 z0x1 z0x4 D z0x3
   ·exact _P fun z=>_8 15 z d0x2 ez z0x0 ay A B D J K d0x0 ut d0x1 z0x1 z0x4 z0x3
  ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·exact _P fun z=>_8 16 z J erz V A B ezr d0x0 ut C F z0x1 yn z0x0
   ·exact _P fun z=>_8 17 z az ez ay d0x1 A B V h.q.he.1 d0x0 C F z0x1 ezr z0x0
  ·exact _P fun z=>_8 18 z z0x1 J erz V A B ay ezr az ut F z0x2 yn z0x0
  ·exact _P fun z=>_8 19 z hz.hw ez az ut A B erz J ay ezr yn C F z0x1 z0x0
  ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases splitGap53 h.q.hp (by decide) (3) with d1x0|d1x0
    ·exact _0 4 d1x0 V kwz ez z0x0
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·exact _17 0 d4x0 d2x0 d3x0
       ·exact _P fun z=>_8 20 z ez D d1x0 d0x0 A B d4x0 d2x0 C F z0x2 yn z0x0
      ·rcases step53 k (-1) with d4x0|d4x0
       ·exact _P fun z=>_8 21 z d4x0 D d1x0 A V J uk ut C F z0x2 yn z0x0
       ·rcases step53 r (8) with d5x0|d5x0
        ·exact _P fun z=>_8 22 z d5x0 d1x0 d0x0 A B d4x0 d2x0 ut C F z0x2 yn z0x0
        ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d6x0|d6x0
         ·exact _P fun z=>_8 23 z ay W d5x0 d3x1 A B d0x0 d2x0 ut C F z0x2 d6x0 z0x0
         ·exact _P fun z=>_8 24 z ez D d0x0 d1x0 d6x0 A B d2x0 ut C F z0x2 z0x0
      ·exact _P fun z=>_8 25 z ez W d3x1 ay A B d3x2 D d2x0 ut C F z0x2 d0x0 z0x0
      ·exact _P fun z=>_8 26 z D ez d3x1 ay A B d3x2 W d2x0 ut C F z0x2 d0x0 z0x0
      ·exact _P fun z=>_8 25 z ez W d3x1 ay A B d3x2 D d2x0 ut C F z0x2 d0x0 z0x0
      ·exact _P fun z=>_8 27 z W D ez d3x1 ay A B d3x2 d2x0 ut C F z0x2 d0x0 z0x0
      ·exact _P fun z=>_8 27 z W D ez d3x1 ay A B d3x2 d2x0 ut C F z0x2 d0x0 z0x0
     ·exact _P fun z=>_8 28 z d2x1 d2x2 ay d1x0 A B d2x4 d0x0 ez C F z0x2 um z0x0
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0x0
    rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·exact _P fun z=>_8 29 z d1x0 D ez A B uv d0x0 ut C F z0x2 yn z0x0
    ·rcases splitGap53 h.q.hp (by decide) (4) with d2x0|d2x0
     ·exact _5 1 d0x0 ve d1x1 d2x0 z0x0
     ·exact _P fun z=>_8 30 z ut d2x0 A B d1x0 d0x0 uv C F z0x2 yn z0x0
  ·exact _P fun z=>_8 31 z z0x1 ay kz kwz ez A B av uk ut F z0x2 yn z0x0
  ·exact _P fun z=>_18 0 z av ez kwz A B ay kz uk ut C F z0x1 yn z0x0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.he.1;have B:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact _P fun z=>_16 4 z h.bi d0x0 ie A h.so h.q.hc h.q.hi av ay uk ut h.cz B z0x1 yn hg
   ·exact _P fun z=>_16 5 z z0x0 d0x0 ie h.so h.q.ha h.q.hc h.bi A h.q.hv.1 av ut h.cz B z0x1 yn hg
  ·rcases hf with d0x0|d0x0
   ·exact _P fun z=>_16 6 z h.so z0x0 ie h.q.hv.1 ay h.q.hc h.bi av d0x0 A ut h.cz B z0x2 yn hg
   ·exact _P fun z=>_16 7 z h.so z0x1 ie A h.q.hv.1 h.q.hc h.bi av d0x0 h.q.ha ut h.cz B z0x2 yn hg
  ·exact _P fun z=>_16 8 z h.so ie ay her gr h.bi A cm h.q.hi av ut h.cz z0x1 z0x2 yn z0x0
  ·exact _P fun z=>_16 9 z hw ie ay her gr h.bi A cm h.q.hi av ut h.cz B z0x1 yn z0x0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.he.1;have B:=h.so;have C:=h.bi;have D:=h.cz;have F:=h.q.hv.1;have J:=h.q.hc;have K:=h.q.hr
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_19 0 z hk A B h.q.ha d0x0 J C ie F av ut D wax0 wax1 lmu yn hg
    ·exact _P fun z=>_19 1 z B hk ay F d0x0 J C av ie A ut D wax0 wax1 lmu yn hg
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_19 2 z hk A B h.q.ha d0x0 J C ie F av ut D hg wax0 wax3 yn wax1
    ·exact _P fun z=>_19 3 z B hk ay F d0x0 J C av ie A ut D hg wax0 wax3 yn wax1
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_19 4 z hk A B h.q.ha wax0 J C ie F av ut D hg d0x0 lmu yn wax3
    ·exact _P fun z=>_19 5 z B hk ay F wax0 J C av ie A ut D hg d0x0 lmu yn wax3
   ·exact _P fun z=>_16 10 z h.q.hi K A ur ie g0x0 C B uk ut D cm wax0 yn wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact _P fun z=>_19 6 z hk A B h.q.ha d0x0 F C ie cm av ut D y K lmu yn g0x0
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·exact _7 1 d1x0 g0x0
    ·exact _P fun z=>_19 7 z B K h.q.hi d0x0 ie C A d1x1 ur ut D y uk lmu yn g0x0
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·exact _P fun z=>_19 8 z B d1x1 ay F d0x0 hk C av ie A ut D y d2x0 lmu yn d1x0
     ·exact _P fun z=>_19 9 z d2x0 A ur ie d0x0 y C B h.q.hi uk ut D K d1x1 yn d1x0
    ·exact _P fun z=>_19 10 z B K h.q.hi d1x1 d0x0 C A ie ur ut D y uk lmu yn cm
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq;have B:=h.cz;have C:=h.bi;have D:=h.q.hv.1;have F:=h.so;have J:=h.q.hL;have K:=h.q.he.1;have V:=h.b0;have W:=h.q.hv.2;have l:=h.q.ha;have o:=h.q.hi;have t:=h.q.he.2;have p3:=h.q.hc;have p4:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact _1 2 hw A V W D F l wax0 hg
   ·exact _1 3 D hw W l F V wax0 A hg
   ·exact _P fun z=>_16 11 z hw A ut D l F p3 V av hg ie B wax1 wax2 yn wax0
   ·exact _P fun z=>_16 12 z ie A F K D p3 C av hg p4 ut B J wax1 yn wax0
   ·exact _P fun z=>_16 13 z av A C F K D p3 ie wax3 p4 ut B wax1 hg yn wax0
   ·rcases step53 r (22) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
     ·exact _34 2 W D d1x0 l A t V hg F wax0
     ·exact _34 3 ie A D d0x0 l F V hg d1x0 wax0
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (11) with d2x0|d2x0
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases h.highCash64 high with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
        ·exact _P fun z=>_16 14 z F d2x0 C d1x0 cm d3x0 g0x0 d0x0 ay d4x0 A B J wax2 W wax0
        ·exact _P fun z=>_16 15 z ay A cm g0x0 C d3x0 d2x0 d0x0 d1x0 ut B J wax2 d4x0 wax0
        ·exact _P fun z=>_16 16 z ay A d2x0 d4x1 D t p3 F hg d1x0 ut B J wax2 W wax0
        ·exact _34 4 t V A d4x2 D d2x0 F hg wax0
       ·exact _0 5 A d3x3 d3x1 t d2x0 hg wax0
      ·rcases step53 k (21) with d3x0|d3x0
       ·exact _P fun z=>_16 17 z ay cm A d1x0 ie g0x0 F d2x0 V d3x0 ut B J wax2 D wax0
       ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d4x0|d4x0
        ·exact _P fun z=>_16 18 z ie K A d1x0 g0x0 C d2x0 ay cm d4x0 ut B J wax2 o wax0
        ·exact _P fun z=>_16 19 z d4x0 d2x0 d3x0 o g0x0 C ie d1x0 cm ut B J wax2 wax0
     ·rcases step53 k (21) with d2x0|d2x0
      ·rcases step53 e (0) with d3x0|d3x0
       ·exact _34 5 A d3x0 d2x0 D F V hg d1x2 ie wax0
       ·rcases h.cash67 with d4x0|⟨d4x0,d4x1⟩
        ·exact _7 2 d1x1 d4x0
        ·rcases splitGap53 h.q.hp (by decide) (11) with d5x0|d5x0
         ·exact _34 6 F t d5x0 hg V d1x2 W A D wax0
         ·exact _P fun z=>_16 20 z d5x0 ay F cm D g0x0 A uv W d3x0 d2x0 B J wax2 d1x1 wax0
      ·rcases h.fix with d3x0|⟨d3x0,d3x1,d3x2⟩
       ·exact _7 2 d1x1 d3x0
       ·rcases step53 r (24) with d4x0|d4x0
        ·exact _5 2 d1x2 d4x0 A d2x0 hg wax0
        ·rcases splitGap53 h.q.hp (by decide) (12) with d5x0|d5x0
         ·exact _P fun z=>_16 21 z A ay um d3x1 d5x0 g0x0 C cm ut d4x0 B J wax2 d2x0 wax0
         ·exact _P fun z=>_16 22 z A d3x1 um d5x0 g0x0 C F ay ut K ie B J wax2 cm wax0
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
      ·exact _17 1 d0x0 d2x0 d1x0
      ·exact _P fun z=>_16 23 z o av d0x0 lm g0x0 C ie A K cm d2x0 B wax1 wax2 yn wax0
     ·rcases splitGap53 h.q.hp (by decide) (10) with d2x0|d2x0
      ·exact _P fun z=>_16 24 z av W d1x1 d2x0 lm p3 C hg t p4 un B wax1 wax2 yn wax0
      ·exact _P fun z=>_16 25 z A o K ay d2x0 g0x0 C cm ie d0x0 ut B wax1 wax2 d1x1 wax0
     ·exact _P fun z=>_16 26 z o cm high.w2 ay g0x0 C yn d1x1 d1x2 d0x0 ut B wax1 wax2 A wax0
     ·exact _P fun z=>_16 27 z D d1x1 A ay ie g0x0 C lm cm K d0x0 ut B wax1 wax2 wax0
     ·exact _P fun z=>_16 28 z D cm K ay A g0x0 C ie d1x1 lm d0x0 ut B wax1 wax2 wax0
    ·exact _P fun z=>_16 29 z ay o lm d0x2 g0x0 C uv cm A d0x1 K B wax1 wax2 ie wax0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact _P fun z=>_16 30 z o lm ie A g0x0 C ay cm K av ut B J wax1 yn wax0
    ·exact _P fun z=>_16 31 z ge8 ie lm o A g0x0 C ay cm K av ut B J wax1 yn
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>_12 0 z D A K g0x1 l lm C ie F av ut B J y yn g0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>_12 1 z D g0x1 K l lm A C ie F av ut B J y yn g0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>_12 2 z D A K l g0x1 lm C ie F av ut B J y yn g0x0
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem RangeA73Long:Rules53 .a 32 ⟨21760,0,-50688,15400,9944,-25344,-6360,10880,1698,72448,0,-20496,-8944,1019,1132,717,151⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc;have B:=h.bi;have C:=h.q.hL;have D:=h.so;have F:=h.cz;have J:=h.q.hv.1;have K:=h.q.hX;have V:=h.q.hv.2;have W:=h.q.he.2;have l:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
     ·exact _17 1 d0x0 d2x0 d1x0
     ·rcases step53 k (-1) with d3x0|d3x0
      ·exact _P fun z=>_12 3 z V re uk A D J z0x0 d3x0 F z0x1 z0x2 z0x3 yn d2x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases step53 r (0) with d5x0|d5x0
        ·exact _P fun z=>_12 4 z z0x0 d4x0 ezr A B d5x0 d3x0 re F z0x1 z0x2 z0x3 yn d2x0
        ·rcases step53 e (0) with d6x0|d6x0
         ·exact _P fun z=>_12 5 z z0x0 d6x0 d4x0 A B d3x0 d0x0 d5x0 F z0x1 z0x2 z0x3 yn d2x0
         ·exact _P fun z=>_12 6 z d6x0 z0x0 erz ez A B d0x0 J ezr F z0x1 z0x2 z0x3 yn d2x0
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact _7 3 d4x4 d1x0
    ·rcases step53 k (-1) with d2x0|d2x0
     ·exact _P fun z=>_12 7 z V re A D J z0x0 uk ut F z0x1 z0x2 z0x3 yn d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 r (0) with d4x0|d4x0
       ·exact _P fun z=>_12 8 z z0x0 d3x0 ezr A B d4x0 d2x0 h.pay.pole.1 re F z0x1 z0x2 z0x3 yn
       ·exact _P fun z=>_12 9 z d1x1 z0x0 W d3x0 A B ay ez d0x0 ut F z0x1 z0x2 z0x3 erz d4x0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact _P fun z=>_12 10 z z0x0 d1x1 ez vr V A B ay l uv ut F z0x1 z0x2 z0x3 d3x1
    ·exact _P fun z=>_12 11 z D d1x1 ez z0x0 A B l d1x2 ay ut F z0x1 z0x2 z0x3 erz ezr
    ·exact _P fun z=>_12 12 z d1x2 ez z0x0 ut A B erz l ay D F z0x1 z0x2 z0x3 ezr d1x1
    ·exact _P fun z=>_12 12 z d1x2 ez z0x0 ut A B erz l ay D F z0x1 z0x2 z0x3 ezr d1x1
    ·exact _P fun z=>_12 13 z d1x2 ez z0x0 A B ay V l d0x0 ut F z0x1 z0x2 z0x3 D d1x1
    ·exact _P fun z=>_12 14 z d1x2 ez z0x0 ay A B D V l d0x0 ut F z0x1 z0x2 z0x3 d1x1
   ·exact _P fun z=>_12 15 z ay z0x0 ezr ez d0x1 A B uv D F z0x1 z0x2 z0x3 J d0x2
  ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
     ·exact _17 1 d0x0 d2x0 d1x0
     ·rcases step53 k (-1) with d3x0|d3x0
      ·exact _P fun z=>_12 16 z V re uk A D J z0x0 d3x0 d2x0 z0x1 z0x2 z0x4 yn z0x3
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases step53 r (0) with d5x0|d5x0
        ·exact _P fun z=>_12 17 z z0x0 d4x0 ezr A B d5x0 d3x0 re d2x0 z0x1 z0x2 z0x4 yn z0x3
        ·rcases step53 e (0) with d6x0|d6x0
         ·exact _P fun z=>_12 18 z z0x0 d6x0 d4x0 A B d3x0 d0x0 d5x0 d2x0 z0x1 z0x2 z0x4 yn z0x3
         ·exact _P fun z=>_12 19 z d6x0 z0x0 erz ez A B d0x0 J ezr d2x0 z0x1 z0x2 z0x4 yn z0x3
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact _7 3 d4x4 d1x0
    ·rcases step53 k (-1) with d2x0|d2x0
     ·exact _P fun z=>_12 20 z V re A D J z0x0 uk ut d2x0 z0x1 z0x2 z0x4 yn z0x3
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 r (0) with d4x0|d4x0
       ·exact _P fun z=>_12 21 z z0x0 d3x0 ezr A B d4x0 d2x0 h.pay.pole.1 re z0x1 z0x2 z0x4 yn z0x3
       ·exact _P fun z=>_12 22 z d1x1 z0x0 W d3x0 A B ay ez d0x0 ut d4x0 z0x1 z0x2 z0x4 erz z0x3
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact _P fun z=>_12 23 z z0x0 d1x1 ez vr V A B ay l uv ut z0x1 z0x2 z0x4 d3x1 z0x3
    ·exact _P fun z=>_12 24 z D d1x1 ez z0x0 A B l d1x2 ay ut ezr z0x1 z0x2 z0x4 erz z0x3
    ·exact _P fun z=>_12 25 z d1x2 ez z0x0 ut A B erz l ay D d1x1 z0x1 z0x2 z0x4 ezr z0x3
    ·exact _P fun z=>_12 25 z d1x2 ez z0x0 ut A B erz l ay D d1x1 z0x1 z0x2 z0x4 ezr z0x3
    ·exact _P fun z=>_12 26 z d1x2 ez z0x0 A B ay V l d0x0 ut d1x1 z0x1 z0x2 z0x4 D z0x3
    ·exact _P fun z=>_12 27 z d1x2 ez z0x0 ay A B D V l d0x0 ut d1x1 z0x1 z0x2 z0x4 z0x3
   ·exact _P fun z=>_12 28 z ay z0x0 ezr ez d0x1 A B uv D d0x2 z0x1 z0x2 z0x4 J z0x3
  ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·exact _P fun z=>_12 29 z ut erz J A B ezr d0x0 V F C K z0x1 yn z0x0
   ·exact _P fun z=>_12 30 z az ez ay d0x1 A B J h.q.he.1 d0x0 F C K z0x1 ezr z0x0
  ·exact _P fun z=>_12 31 z z0x1 ut erz J A B ay ezr az V C K z0x2 yn z0x0
  ·exact _P fun z=>_9 0 z hz.hw ez az ut A B erz V ay ezr yn F C K z0x1 z0x0
  ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases splitGap53 h.q.hp (by decide) (3) with d2x0|d2x0
     ·exact _0 4 d2x0 J kwz ez z0x0
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·exact _17 0 d4x0 d1x0 d3x0
       ·rcases step53 k (-1) with d5x0|d5x0
        ·exact _P fun z=>_9 1 z D uk d2x0 J A z0x0 d4x0 V d5x0 F C z0x1 z0x2 yn
        ·rcases step53 r (8) with d6x0|d6x0
         ·exact _P fun z=>_9 2 z d5x0 d6x0 d2x0 d0x0 A B d4x0 d1x0 F C z0x1 z0x2 yn z0x0
         ·rcases step53 k (0) with d7x0|d7x0
          ·rcases step53 e (0) with d8x0|d8x0
           ·exact _P fun z=>_9 3 z d1x0 d8x0 d6x0 d5x0 A B d4x0 d0x0 yn F C z0x1 z0x2 z0x0
           ·exact _4 1 D d6x0 d8x0 h.b0 ez d7x0 J z0x0
          ·exact _P fun z=>_9 4 z W d1x0 d0x0 A B d4x0 d2x0 d7x0 F C z0x1 z0x2 yn z0x0
      ·rcases step53 k (-1) with d4x0|d4x0
       ·exact _P fun z=>_9 5 z d4x0 D d2x0 A J V uk ut F C z0x1 z0x2 yn z0x0
       ·rcases step53 r (8) with d5x0|d5x0
        ·exact _P fun z=>_9 6 z d5x0 d2x0 d0x0 A B d4x0 d1x0 ut F C z0x1 z0x2 yn z0x0
        ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d6x0|d6x0
         ·exact _P fun z=>_9 7 z ay W d5x0 d3x1 A B d0x0 d1x0 ut F C z0x1 z0x2 d6x0 z0x0
         ·exact _P fun z=>_9 8 z ez D d0x0 d2x0 d6x0 A B d1x0 ut F C z0x1 z0x2 z0x0
      ·exact _P fun z=>_9 9 z ez W d3x1 ay A B d3x2 D d1x0 ut F C z0x1 z0x2 d0x0 z0x0
      ·exact _P fun z=>_9 10 z D ez d3x1 ay A B d3x2 W d1x0 ut F C z0x1 z0x2 d0x0 z0x0
      ·exact _P fun z=>_9 9 z ez W d3x1 ay A B d3x2 D d1x0 ut F C z0x1 z0x2 d0x0 z0x0
      ·exact _P fun z=>_9 11 z W D ez d3x1 ay A B d3x2 d1x0 ut F C z0x1 z0x2 d0x0 z0x0
      ·exact _P fun z=>_9 11 z W D ez d3x1 ay A B d3x2 d1x0 ut F C z0x1 z0x2 d0x0 z0x0
    ·rcases h.fix with d2x0|⟨d2x0,d2x1,d2x2⟩
     ·exact _7 2 d1x1 d2x0
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·exact _7 2 d1x1 d3x0
      ·rcases splitGap53 h.q.hp (by decide) (3) with d4x0|d4x0
       ·exact _0 6 J kwz ez d4x0 z0x0
       ·exact _P fun z=>_9 12 z d1x1 ay d4x0 A B d1x4 ez av d0x0 F C z0x1 z0x2 d1x0 z0x0
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0x0
    rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·exact _P fun z=>_9 13 z d1x0 D ez A B uv d0x0 ut F C z0x1 z0x2 yn z0x0
    ·rcases splitGap53 h.q.hp (by decide) (4) with d2x0|d2x0
     ·exact _5 1 d0x0 ve d1x1 d2x0 z0x0
     ·exact _P fun z=>_9 14 z ut d2x0 A B d1x0 d0x0 uv F C z0x1 z0x2 yn z0x0
  ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases splitGap53 h.q.hp (by decide) (3) with d2x0|d2x0
     ·exact _0 6 J kwz ez d2x0 z0x0
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·exact _17 2 d1x0 d3x0 d4x0
       ·rcases step53 k (-1) with d5x0|d5x0
        ·exact _P fun z=>_9 15 z z0x1 D uk d2x0 J A z0x0 d4x0 V d5x0 C K z0x2 yn
        ·rcases step53 r (8) with d6x0|d6x0
         ·exact _P fun z=>_9 16 z z0x1 d6x0 d2x0 d0x0 A B d4x0 d1x0 d5x0 C K z0x2 yn z0x0
         ·rcases step53 k (0) with d7x0|d7x0
          ·rcases step53 e (0) with d8x0|d8x0
           ·exact _P fun z=>_9 17 z z0x1 d8x0 d6x0 d5x0 A B d4x0 d0x0 yn d1x0 C K z0x2 z0x0
           ·exact _4 1 D d6x0 d8x0 h.b0 ez d7x0 J z0x0
          ·exact _P fun z=>_9 18 z z0x1 W d1x0 d0x0 A B d4x0 d2x0 d7x0 C K z0x2 yn z0x0
      ·rcases step53 k (-1) with d4x0|d4x0
       ·exact _P fun z=>_9 19 z z0x1 D d2x0 A J V uk ut d4x0 C K z0x2 yn z0x0
       ·rcases step53 r (8) with d5x0|d5x0
        ·exact _P fun z=>_9 20 z z0x1 d5x0 d2x0 d0x0 A B d4x0 d1x0 ut C K z0x2 yn z0x0
        ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d6x0|d6x0
         ·exact _P fun z=>_9 21 z z0x1 W d5x0 d3x1 A B d0x0 d1x0 ut ay C K z0x2 d6x0 z0x0
         ·exact _P fun z=>_9 22 z z0x1 D d0x0 d2x0 d6x0 A B d1x0 ut ez C K z0x2 z0x0
      ·exact _P fun z=>_9 23 z z0x1 W d3x1 ay A B d3x2 D d1x0 ut ez C K z0x2 d0x0 z0x0
      ·exact _P fun z=>_9 24 z z0x1 D ez d3x1 ay A B d3x2 W d1x0 ut C K z0x2 d0x0 z0x0
      ·exact _P fun z=>_9 23 z z0x1 W d3x1 ay A B d3x2 D d1x0 ut ez C K z0x2 d0x0 z0x0
      ·exact _P fun z=>_9 25 z z0x1 D ez d3x1 ay A B d3x2 d1x0 ut W C K z0x2 d0x0 z0x0
      ·exact _P fun z=>_9 25 z z0x1 D ez d3x1 ay A B d3x2 d1x0 ut W C K z0x2 d0x0 z0x0
    ·rcases h.fix with d2x0|⟨d2x0,d2x1,d2x2⟩
     ·exact _7 3 d2x0 d1x1
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·exact _7 2 d1x1 d3x0
      ·rcases splitGap53 h.q.hp (by decide) (3) with d4x0|d4x0
       ·exact _0 7 kwz ez d4x0 J z0x0
       ·exact _P fun z=>_9 26 z z0x1 ay d4x0 A B d1x4 ez av d0x0 d1x1 C K z0x2 d1x0 z0x0
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0x0
    rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·exact _P fun z=>_9 27 z z0x1 D ez A B uv d0x0 ut d1x0 C K z0x2 yn z0x0
    ·rcases splitGap53 h.q.hp (by decide) (4) with d2x0|d2x0
     ·exact _5 3 ve d1x1 d2x0 d0x0 z0x0
     ·exact _P fun z=>_9 28 z z0x1 ut d2x0 A B d1x0 d0x0 uv C K z0x2 yn z0x0
  ·exact _P fun z=>_9 29 z av ez kwz ay A B kz uk ut F C K z0x1 yn z0x0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.cz;have B:=h.q.hX;have C:=h.bi;have D:=h.so;have F:=h.q.he.1;have J:=h.q.hv.1;have K:=h.q.hL;have V:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact _P fun z=>_19 11 z C d0x0 ie F D V J av ay uk ut A K B z0x1 yn hg
   ·exact _P fun z=>_19 12 z z0x0 d0x0 ie D ay V C F J av ut A K B z0x1 yn hg
  ·rcases hf with d0x0|d0x0
   ·exact _P fun z=>_19 13 z D z0x0 ie J ay V C av d0x0 F ut A K B z0x2 yn hg
   ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases splitGap53 h.q.hp (by decide) (17) with d2x0|d2x0
     ·exact _P fun z=>_19 14 z D av ie h.q.ha z0x1 d2x0 V C d0x0 h.pay.pole.1 J A K B z0x2 yn hg
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
       ·exact _P fun z=>_19 15 z D hg ie F d4x0 V C av d0x0 d1x0 ut A K B z0x2 yn J
       ·rcases step53 k (14) with d5x0|d5x0
        ·exact _P fun z=>_19 16 z ie d4x0 d5x0 cm J D d3x0 h.b0 yn d1x0 ut A K B z0x2 d2x0
        ·exact _P fun z=>_19 17 z cm z0x1 h.q.hi ie d2x0 d3x0 C d5x0 d1x0 ut A K B z0x2 yn
      ·exact _P fun z=>_19 18 z z0x1 F d3x1 d1x0 d0x0 D C ie J av ut A K B z0x2 yn d3x0
      ·exact _P fun z=>_19 19 z d3x1 F D d1x0 d0x0 z0x1 C ie J av ut A K B z0x2 yn d3x0
      ·exact _P fun z=>_19 20 z z0x1 F D d1x0 d3x1 d0x0 C ie J av ut A K B z0x2 yn d3x0
    ·exact _P fun z=>_19 21 z D z0x1 F d1x1 d1x2 V C uv d0x0 ay ie A K B z0x2 J hg
  ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·exact _P fun z=>_19 22 z D ie d0x0 her gr C V F h.q.hi ut A z0x1 B z0x2 yn z0x0
   ·rcases hf with d1x0|d1x0
    ·exact _P fun z=>_19 23 z D d1x0 ie d0x2 ay V C uv hg F d0x1 J A z0x1 B z0x2 z0x0
    ·exact _P fun z=>_19 24 z ay D d1x0 F d0x2 ie V C z0x0 hg d0x1 J A z0x1 B z0x2 uv
  ·exact _P fun z=>_19 25 z hw D ie ay gr C F cm h.q.hi av ut A K B z0x1 yn z0x0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.he.1;have B:=h.so;have C:=h.bi;have D:=h.cz;have F:=h.q.hv.1;have J:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_38 0 z hk A B ay d0x0 J C ie F av ut D xmu hX wax1 lmu yn hg
    ·exact _P fun z=>_38 1 z B hk ay F d0x0 J C av ie A ut D wax0 hX wax1 lmu yn hg
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_38 2 z hk A B ay d0x0 J C ie F av ut D hg wax0 wax3 xmu yn wax1
    ·exact _P fun z=>_38 3 z B hk ay F d0x0 J C av ie A ut D hg wax0 wax3 xmu yn wax1
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_38 4 z hk A B ay wax2 J C ie F av ut D hg d0x0 xmu lmu yn wax3
    ·exact _P fun z=>_38 5 z B hk ay F wax0 J C av ie A ut D hg d0x0 xmu lmu yn wax3
   ·exact _P fun z=>_19 26 z C hk A ur ie g0x0 h.q.hi B uk ut D wax1 cm wax0 yn wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact _P fun z=>_38 6 z hk A B ay d0x0 F C ie cm av ut D xmu hX y lmu yn g0x0
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·exact _7 1 d1x0 g0x0
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·exact _P fun z=>_38 7 z B hk ay F d0x0 ie C av d1x1 A ut D xmu y d2x0 lmu yn g0x0
     ·exact _P fun z=>_38 8 z C d2x0 hk ur ie h.q.hi uk B A ut D d2x1 d1x1 xmu y yn g0x0
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·exact _P fun z=>_38 9 z B d1x1 ay F d0x0 hk C av ie A ut D xmu y d2x0 lmu yn d1x0
     ·exact _P fun z=>_38 10 z C d2x0 hk ur ie h.q.hi y uk B A ut D d2x1 xmu d1x1 yn d1x0
    ·exact _P fun z=>_38 11 z B hk ay h.q.hi d1x1 d0x0 C av ie A ut D xmu y uk lmu yn cm
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq;have B:=h.cz;have C:=h.bi;have D:=h.q.hX;have F:=h.so;have J:=h.q.hL;have K:=h.q.hv.1;have V:=h.q.he.1;have W:=h.q.hi;have l:=h.b0;have o:=h.q.hv.2;have t:=h.q.ha;have p3:=h.q.hc;have p4:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact _1 2 hw A l o K F t wax0 hg
   ·exact _1 3 K hw o t F l wax0 A hg
   ·exact _P fun z=>_19 27 z hw A ut K t F p3 l av hg ie B wax1 D wax2 yn wax0
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases splitGap53 h.q.hp (by decide) (14) with d1x0|d1x0
     ·rcases step53 r (28) with d2x0|d2x0
      ·exact _1 4 F A K t d2x0 l o hg wax0
      ·exact _P fun z=>_19 28 z F d0x0 K d2x0 p3 C wax0 d1x0 o A ut B J D wax1 yn la
     ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d2x0|d2x0
      ·exact _P fun z=>_19 29 z ie d1x0 V W ay cm g0x0 C wax0 d0x0 ut B J D wax1 d2x0 A
      ·exact _P fun z=>_19 30 z d2x0 d1x0 A W cm g0x0 C ya d0x0 V ut B J D wax1 F ie
    ·rcases step53 r (30) with d1x0|d1x0
     ·exact _P fun z=>_19 31 z l A ie F d0x2 p3 d1x0 wax0 hg K d0x1 um B J D wax1 ay
     ·rcases splitGap53 h.q.hp (by decide) (15) with d2x0|d2x0
      ·exact _P fun z=>_20 0 z d1x0 d2x0 d0x0 cm uv g0x0 C wax0 F o d0x1 A B J D wax1 ay
      ·exact _P fun z=>_20 1 z ie d2x0 V d0x0 F cm g0x0 C wax0 uv d0x1 A B J D wax1 ay
   ·exact _P fun z=>_20 2 z av A C F ay K p3 ie wax3 V ut B wax1 wax2 hg yn wax0
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases step53 r (22) with d1x0|d1x0
     ·rcases splitGap53 h.q.hp (by decide) (10) with d2x0|d2x0
      ·exact _34 2 o K d2x0 t A p4 l hg F wax0
      ·exact _34 3 ie A K d1x0 t F l hg d2x0 wax0
     ·rcases splitGap53 h.q.hp (by decide) (11) with d2x0|d2x0
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases h.highCash64 high with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
        ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
         ·exact _17 0 d5x0 d0x0 d4x0
         ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d6x0|d6x0
          ·exact _P fun z=>_20 3 z A ay d0x0 d3x0 g0x0 C d5x0 cm d1x0 d2x0 B J wax1 wax2 d6x0 wax0
          ·exact _P fun z=>_20 4 z F A ya d2x0 o K p3 d5x0 hg d6x0 d0x0 B J wax1 wax2 p4 wax0
        ·exact _P fun z=>_20 5 z ay A cm g0x0 C d3x0 d2x0 d1x0 d0x0 ut B J wax1 wax2 d4x0 wax0
        ·exact _P fun z=>_20 6 z ay A d2x0 d4x1 K p4 p3 F hg d0x0 ut B J wax1 wax2 o wax0
        ·exact _34 4 p4 l A d4x2 K d2x0 F hg wax0
       ·exact _0 5 A d3x3 d3x1 p4 d2x0 hg wax0
      ·rcases step53 k (21) with d3x0|d3x0
       ·exact _P fun z=>_20 7 z ay cm A d0x0 ie g0x0 F d2x0 l d3x0 ut B J wax1 wax2 K wax0
       ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d4x0|d4x0
        ·exact _P fun z=>_20 8 z ie V A d0x0 g0x0 C d2x0 ay cm d4x0 ut B J wax1 wax2 W wax0
        ·exact _P fun z=>_20 9 z d4x0 d2x0 d3x0 W g0x0 C ie d0x0 cm ut B J wax1 wax2 wax0
    ·rcases step53 k (21) with d1x0|d1x0
     ·rcases step53 e (0) with d2x0|d2x0
      ·exact _34 7 A K F d0x2 d1x0 l hg ie d2x0 wax0
      ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
       ·exact _7 2 d0x1 d3x0
       ·rcases splitGap53 h.q.hp (by decide) (11) with d4x0|d4x0
        ·exact _34 8 F hg d0x2 p4 l K d4x0 A o wax0
        ·exact _P fun z=>_20 10 z d4x0 ay F cm K g0x0 A uv ut d2x0 d1x0 B J wax1 wax2 o wax0
     ·rcases h.fix with d2x0|⟨d2x0,d2x1,d2x2⟩
      ·exact _7 2 d0x1 d2x0
      ·rcases step53 r (24) with d3x0|d3x0
       ·exact _5 4 d0x2 d3x0 d1x0 hg A wax0
       ·rcases splitGap53 h.q.hp (by decide) (12) with d4x0|d4x0
        ·exact _P fun z=>_20 11 z A ay um d2x1 d4x0 g0x0 C cm ut d3x0 B J wax1 wax2 d1x0 wax0
        ·exact _P fun z=>_20 12 z A d2x1 um d4x0 g0x0 C F ay ut V ie B J wax1 wax2 cm wax0
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
      ·exact _17 1 d0x0 d2x0 d1x0
      ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
       ·exact _17 3 un d2x0 d3x0
       ·rcases splitGap53 h.q.hp (by decide) (10) with d4x0|d4x0
        ·exact _P fun z=>_20 13 z p3 av high.w2 hg o lm C t d2x0 d4x0 K B wax1 D wax2 yn wax0
        ·exact _P fun z=>_20 14 z d4x0 d0x0 ay d2x0 ie A g0x0 C lm W cm V B wax1 D wax2 wax0
     ·rcases splitGap53 h.q.hp (by decide) (10) with d2x0|d2x0
      ·exact _P fun z=>_20 15 z av o d1x1 d2x0 lm p3 C hg p4 h.pay.pole.1 un B wax1 D wax2 yn wax0
      ·exact _P fun z=>_20 16 z A W V ay d2x0 g0x0 C cm ie d0x0 ut B wax1 D wax2 d1x1 wax0
     ·exact _P fun z=>_20 17 z W cm high.w2 ay g0x0 C yn d1x1 d1x2 d0x0 ut B wax1 D wax2 A wax0
     ·exact _P fun z=>_20 18 z K d1x1 A ay ie g0x0 C lm cm V d0x0 ut B wax1 D wax2 wax0
     ·exact _P fun z=>_20 19 z K cm V ay A g0x0 C ie d1x1 lm d0x0 ut B wax1 D wax2 wax0
    ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
     ·exact _7 2 d0x1 d1x0
     ·rcases splitGap53 h.q.hp (by decide) (11) with d2x0|d2x0
      ·exact _P fun z=>_20 20 z A d2x0 ay lm g0x0 C ie d0x2 ut cm d1x1 B wax1 D wax2 um wax0
      ·exact _P fun z=>_20 21 z A cm high.w5 d2x0 g0x0 C ay W V ie ut B wax1 D wax2 um wax0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact _P fun z=>_20 22 z W lm ie A g0x0 C ay cm V av ut B J D wax1 yn wax0
    ·exact _P fun z=>_20 23 z ge8 ie lm W A g0x0 C ay cm V av ut B J D wax1 yn
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·rcases hb2 g0x0 with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact _P fun z=>_20 24 z K A V g0x1 d0x0 d1x0 C ie F av ut B J D y yn g0x0
    ·exact _P fun z=>_20 25 z F K av g0x1 A V C g0x0 ie d0x0 ut B d1x1 D y yn d1x0
    ·exact _P fun z=>_20 26 z d1x0 W lm g0x1 V ie C d0x0 g0x0 high.w2 A ut B J D y yn
   ·rcases hb2 g0x0 with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact _P fun z=>_20 27 z K A V g0x1 d1x0 ay d0x2 C d0x1 F ie B J D y um g0x0
    ·exact _P fun z=>_20 28 z uv F g0x1 A d0x2 V ay g0x0 ie d0x1 K B d1x1 D y C d1x0
    ·exact _P fun z=>_20 29 z d1x0 W lm g0x1 d0x2 C uv g0x0 A d0x1 V B J D y ie ay
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases splitGap53 h.q.hp (by decide) (33) with d2x0|d2x0
     ·exact _P fun z=>_20 30 z K g0x1 d2x0 d0x0 t A la ie F av ut B J D y yn g0x0
     ·rcases splitMultiple53 hb0 (by decide) (14) with d3x0|d3x0
      ·exact _P fun z=>_20 31 z V g0x1 F d3x0 t yn A C ie d1x0 ut B J D y g0x0 K
      ·rcases h.highCash64 high with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
        ·exact _17 4 d4x0 d1x0 d5x0
        ·exact _P fun z=>_41 0 z ay g0x0 A C d1x0 d2x0 V F d5x0 cm W B J D y ie d3x0
       ·exact _P fun z=>_41 1 z ie g0x0 d2x0 V ay A cm C W d1x0 ut B J D y d4x0 d3x0
       ·exact _P fun z=>_41 2 z d1x0 g0x1 K F ie A C ut g0x0 ay d4x1 B J D y V d0x0
       ·exact _P fun z=>_41 3 z l g0x1 F A K d4x2 ay g0x0 W d1x0 ut B J D y p4 d0x0
    ·exact _P fun z=>_41 4 z K g0x1 V d1x2 d1x1 ay A C ie F d0x0 B J D y um g0x0
   ·exact _P fun z=>_41 5 z g0x1 K av ay A F C ie g0x0 V ut B d0x1 d0x2 y yn d0x0
   ·exact _P fun z=>_41 6 z d0x0 g0x0 W lm ie A C ay cm V av ut B J D y yn
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>_41 7 z K A V ay g0x1 lm C ie F av ut B J D y yn cm
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem AE73R807H32:Rules53 .a 32 ⟨1481648185170304,1481648185170304,-3745934364586432,1093734486230700,779232696062516,-1872967182293216,-387913698939604,0,140851345063102,2028185468637632,0,195659498561456,-686194123013740,107451698555506,58530224446663,78625447542046,14413125506730⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc;have B:=h.q.hL;have C:=h.cz;have D:=h.q.hX;have F:=h.q.he.2;have J:=h.so;have K:=h.b0;have V:=h.q.hi;have W:=h.pay.pole.1;have l:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact _P fun z=>_3 20 z z0x0 erz ezr A W un C z0x1 z0x2 z0x3
  ·exact _P fun z=>_13 0 z z0x0 erz ezr A W un z0x1 z0x2 z0x4 z0x3
  ·exact _P fun z=>_13 1 z erz A ezr W un C B D z0x1 z0x0
  ·exact _P fun z=>_13 2 z z0x1 erz A ezr W un B D z0x2 z0x0
  ·exact _P fun z=>_13 3 z W A erz ezr un C B D z0x1 z0x0
  ·rcases splitGap53 h.q.hp (by decide) (3) with d0x0|d0x0
   ·exact _0 4 d0x0 l kwz ez z0x0
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·exact _17 0 d4x0 d2x0 d3x0
       ·rcases step53 k (0) with d5x0|d5x0
        ·exact _P fun z=>_13 4 z d5x0 J d0x0 d1x0 A K d4x0 ez C B z0x1 z0x2 z0x0
        ·exact _P fun z=>_13 5 z V F d0x0 A d4x0 d1x0 d5x0 C B z0x1 z0x2 z0x0
      ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d4x0|d4x0
       ·rcases step53 r (8) with d5x0|d5x0
        ·exact _P fun z=>_13 6 z d5x0 d0x0 d1x0 A h.q.hK ut C B z0x1 z0x2 z0x0
        ·exact _P fun z=>_21 0 z ay F d5x0 d3x1 A d1x0 V ut C B z0x1 z0x2 d4x0 z0x0
       ·rcases step53 k (0) with d5x0|d5x0
        ·rcases step53 r (8) with d6x0|d6x0
         ·exact _P fun z=>_13 7 z d0x0 d6x0 A d1x0 ut C B z0x1 z0x2 kz z0x0
         ·rcases step53 e (0) with d7x0|d7x0
          ·exact _P fun z=>_13 8 z d1x0 J d7x0 d6x0 A K ut C B z0x1 z0x2 z0x0
          ·exact _4 2 d7x0 J l d6x0 K d5x0 ez z0x0
        ·exact _P fun z=>_13 9 z V d0x0 A d5x0 d1x0 ut C B z0x1 z0x2 ez z0x0
      ·exact _P fun z=>_10 0 z F d3x1 A K d3x2 J ut C B z0x1 z0x2 d1x0 z0x0
      ·exact _P fun z=>_10 1 z d3x1 F J A K d3x2 ut C B z0x1 z0x2 d1x0 z0x0
      ·exact _P fun z=>_10 0 z F d3x1 A K d3x2 J ut C B z0x1 z0x2 d1x0 z0x0
      ·exact _P fun z=>_10 2 z F J ez d3x1 A K d3x2 ut C B z0x1 z0x2 V z0x0
      ·exact _P fun z=>_10 2 z F J ez d3x1 A K d3x2 ut C B z0x1 z0x2 V z0x0
     ·exact _P fun z=>_13 10 z d2x1 F d0x0 A d2x4 d1x0 C B z0x1 z0x2 um z0x0
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·exact _P fun z=>_13 11 z d2x0 kz ve A d1x0 h.q.hv.2 ut C B z0x1 z0x2 z0x0
     ·rcases splitGap53 h.q.hp (by decide) (4) with d3x0|d3x0
      ·exact _5 5 d1x0 d2x1 d3x0 ve z0x0
      ·exact _P fun z=>_13 12 z ut d3x0 V A d2x0 d1x0 C B z0x1 z0x2 z0x0
  ·rcases splitGap53 h.q.hp (by decide) (3) with d0x0|d0x0
   ·exact _0 6 l kwz ez d0x0 z0x0
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·exact _17 2 d2x0 d3x0 d4x0
       ·rcases step53 k (0) with d5x0|d5x0
        ·exact _P fun z=>_13 13 z z0x1 J d0x0 d1x0 A K d4x0 ez d5x0 B D z0x2 z0x0
        ·exact _P fun z=>_13 14 z z0x1 F d0x0 A d4x0 d1x0 d5x0 V B D z0x2 z0x0
      ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d4x0|d4x0
       ·rcases step53 r (8) with d5x0|d5x0
        ·exact _P fun z=>_13 15 z z0x1 d5x0 d0x0 d1x0 A h.q.hK ut B D z0x2 z0x0
        ·exact _P fun z=>_21 1 z z0x1 F d5x0 d3x1 A d1x0 V ut ay B D z0x2 d4x0 z0x0
       ·rcases step53 k (0) with d5x0|d5x0
        ·rcases step53 r (8) with d6x0|d6x0
         ·exact _P fun z=>_13 16 z z0x1 d0x0 d6x0 A d1x0 ut B D z0x2 kz z0x0
         ·rcases step53 e (0) with d7x0|d7x0
          ·exact _P fun z=>_13 17 z z0x1 J d7x0 d6x0 A K ut d1x0 B D z0x2 z0x0
          ·exact _4 3 J l d6x0 K d5x0 ez d7x0 z0x0
        ·exact _P fun z=>_13 18 z z0x1 d0x0 A d5x0 d1x0 ut V B D z0x2 ez z0x0
      ·exact _P fun z=>_10 3 z z0x1 F d3x1 A K d3x2 J ut B D z0x2 d1x0 z0x0
      ·exact _P fun z=>_10 4 z z0x1 d3x1 F J A K d3x2 ut B D z0x2 d1x0 z0x0
      ·exact _P fun z=>_10 3 z z0x1 F d3x1 A K d3x2 J ut B D z0x2 d1x0 z0x0
      ·exact _P fun z=>_10 5 z z0x1 J ez d3x1 A K d3x2 ut F B D z0x2 V z0x0
      ·exact _P fun z=>_10 5 z z0x1 J ez d3x1 A K d3x2 ut F B D z0x2 V z0x0
     ·exact _P fun z=>_13 19 z z0x1 F d0x0 A d2x4 d1x0 d2x1 B D z0x2 um z0x0
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·exact _P fun z=>_13 20 z z0x1 kz ve A d1x0 h.q.hv.2 ut d2x0 B D z0x2 z0x0
     ·rcases splitGap53 h.q.hp (by decide) (4) with d3x0|d3x0
      ·exact _5 6 d2x1 d3x0 ve d1x0 z0x0
      ·exact _P fun z=>_13 21 z z0x1 ut d3x0 V A d2x0 d1x0 B D z0x2 z0x0
  ·exact _P fun z=>_13 22 z F ez kwz A V kz ut C B D z0x1 z0x0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.b0;have B:=h.cz;have C:=h.q.hX;have D:=h.q.hc;have F:=h.q.hi;have J:=h.q.hv.2;have K:=h.q.hL;have V:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact _P fun z=>_10 6 z h.q.hK d0x0 ie F h.so D A J ut B K C z0x1 hg
   ·exact _P fun z=>_21 2 z z0x0 d0x0 ie h.so D A J av V un B K C z0x1 hg
  ·rcases hf with d0x0|d0x0
   ·exact _P fun z=>_10 7 z h.so z0x0 ie F J D A d0x0 ut B K C z0x2 hg
   ·exact _P fun z=>_21 3 z h.so z0x1 ie J D A av d0x0 V un B K C z0x2 hg
  ·rcases hf with d0x0|d0x0
   ·exact _P fun z=>_10 8 z h.so d0x0 ie F D A hg J ut B z0x1 C z0x2 z0x0
   ·rcases step53 r (33) with d1x0|d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact _P fun z=>_21 4 z d0x0 ie h.q.ha ef h.so A d2x0 hg D ut B z0x1 C z0x2 her
     ·exact _5 7 d2x3 d0x0 d2x1 z0x0 hg d1x0
    ·exact _P fun z=>_21 5 z cm ie F d1x0 h.so A av h.q.he.2 d0x0 V un B z0x1 C z0x2 z0x0
  ·exact _P fun z=>_10 9 z hw ef ie h.q.he.2 gr A cm F ut B K C z0x1 z0x0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.so;have B:=h.b0;have C:=h.cz;have D:=h.q.hv.2;have F:=h.q.hi;have J:=h.q.hc;have K:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_44 0 z hk D A d0x0 J B ie av K un C xmu hX wax1 lmu hg
    ·exact _P fun z=>_21 6 z A hk D F d0x0 J B ie ut C wax0 hX wax1 lmu hg
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_44 1 z hk D A d0x0 J B ie av K un C hg wax0 wax3 xmu wax1
    ·exact _P fun z=>_21 7 z A hk D F d0x0 J B ie ut C hg wax0 wax3 xmu wax1
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_44 2 z hk D A wax2 J B ie av K un C hg d0x0 xmu lmu wax3
    ·exact _P fun z=>_21 8 z A hk D F wax0 J B ie ut C hg d0x0 xmu lmu wax3
   ·exact _P fun z=>_10 10 z F h.q.hK B rv ie g0x0 hk A ut C wax1 cm wax0 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact _P fun z=>_44 3 z hk D A d0x0 av B ie cm K un C xmu hX y lmu g0x0
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·exact _7 1 d1x0 g0x0
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·exact _P fun z=>_21 9 z A hk D F d0x0 ie B d1x1 ut C xmu y d2x0 lmu g0x0
     ·exact _P fun z=>_21 10 z d2x0 hk rv ie h.q.hK B A F ut C d2x1 d1x1 xmu y g0x0
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·exact _P fun z=>_21 11 z A d1x1 D F d0x0 hk B ie ut C xmu y d2x0 lmu d1x0
     ·exact _P fun z=>_21 12 z d2x0 hk rv ie h.q.hK y B A F ut C d2x1 xmu d1x1 d1x0
    ·exact _P fun z=>_21 13 z A hk D F d1x1 d0x0 B ie ut C xmu y rv lmu cm
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq;have B:=h.cz;have C:=h.b0;have D:=h.q.hX;have F:=h.so;have J:=h.q.hv.2;have K:=h.q.hv.1;have V:=h.q.he.2;have W:=h.q.hL;have l:=h.q.hi;have o:=h.q.ha;have t:=high.w2;have p3:=h.q.hc;have p4:=h.q.he.1;have p5:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact _1 2 hw A C J K F o wax0 hg
   ·exact _1 3 K hw J o F C wax0 A hg
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 r (31) with d1x0|d1x0
     ·exact _1 5 F A K o C hg d1x0 J wax0
     ·exact _P fun z=>_10 11 z C F ut cm d1x0 g0x0 ie J hw B wax1 D wax2 wax0
    ·exact _5 8 d0x3 A d0x1 hg hw wax0
   ·rcases splitGap53 h.q.hp (by decide) (14) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (13) with d2x0|d2x0
      ·exact _34 9 d2x0 A J K o F C V hg wax0
      ·rcases step53 r (28) with d3x0|d3x0
       ·exact _34 10 K A d2x0 o ie F hg d3x0 C wax0
       ·rcases step53 k (17) with d4x0|d4x0
        ·rcases step53 i (0) with d5x0|d5x0
         ·exact _0 8 d5x0 K F d4x0 d3x0 C wax0
         ·rcases h.highCash64 high with ⟨d6x0,d6x1⟩|d6x0|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩
          ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
           ·rcases splitGap53 h.modT (by decide) (0) with d8x0|d8x0
            ·exact _17 0 d8x0 d7x0 d6x0
            ·exact _P fun z=>_10 12 z d8x0 F d5x0 C cm g0x0 J d3x0 ie B W D wax1 wax0
           ·exact _34 11 F K J C V hg d0x0 d7x2 A wax0
          ·exact _P fun z=>_21 14 z J d5x0 cm d3x0 g0x0 ie A ut B W D wax1 d6x0 wax0
          ·exact _34 12 K A V d6x1 J C F hg d0x0 wax0
          ·exact _34 13 K A F V C d6x2 hg d0x0 wax0
        ·exact _P fun z=>_21 15 z l d3x0 d0x0 p3 C d1x0 d4x0 wax0 A ut B W D wax1 la
     ·exact _0 9 A d1x1 d1x3 d0x0 hg V wax0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact _P fun z=>_10 13 z d0x0 p4 wax0 g0x0 C d1x0 ut B W D wax1 F cm
     ·exact _P fun z=>_21 16 z d1x0 ie A l d0x0 g0x0 wax0 ut B W D wax1 d1x1 cm
   ·exact _P fun z=>_21 17 z av A C F J p3 ie wax3 p5 un B wax1 wax2 hg wax0
   ·rcases splitGap53 h.q.hp (by decide) (11) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (10) with d2x0|d2x0
      ·exact _34 2 J K d2x0 o A V C hg F wax0
      ·rcases step53 k (20) with d3x0|d3x0
       ·exact _P fun z=>_10 14 z ie K d3x0 C g0x0 F cm d2x0 ut B W wax1 wax2 wax0
       ·rcases step53 r (22) with d4x0|d4x0
        ·exact _5 9 hg A d3x0 o d4x0 wax0
        ·exact _P fun z=>_10 15 z wax0 F d4x0 g0x0 C d1x0 cm d0x0 ut B W wax1 wax2
     ·exact _0 10 d0x0 d1x1 A d1x3 V hg wax0
    ·exact _P fun z=>_10 16 z d0x0 F l J g0x0 C ie cm ut B W wax1 wax2 wax0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
      ·exact _P fun z=>_21 18 z d1x0 p4 A g0x0 ie d2x0 lm cm av B wax1 D wax2 d0x0 wax0
      ·exact _P fun z=>_21 19 z d0x0 t lm g0x0 A p4 cm d2x0 B wax1 D wax2 wax0
     ·rcases splitGap53 h.q.hp (by decide) (10) with d2x0|d2x0
      ·exact _P fun z=>_21 20 z av J d1x1 d2x0 lm p3 hg V p5 un B wax1 D wax2 wax0
      ·exact _P fun z=>_21 21 z A p4 d0x0 d2x0 g0x0 cm l ut B wax1 D wax2 d1x1 wax0
     ·rcases splitGap53 h.q.hp (by decide) (10) with d2x0|d2x0
      ·exact _0 11 hg lm d0x0 V d1x1 o d2x0
      ·exact _P fun z=>_21 22 z A cm d2x0 d0x0 g0x0 d1x1 lm ut B wax1 D wax2 l wax0
     ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d2x0|d2x0
      ·exact _1 6 K d1x1 A ay ie lm d2x0
      ·rcases step53 k (26) with d3x0|d3x0
       ·exact _P fun z=>_44 4 z V d2x0 A cm ie g0x0 lm ya ut B wax1 D wax2 d3x0 wax0
       ·exact _P fun z=>_21 23 z d3x0 p4 wax0 l p3 d0x0 d1x1 ut B wax1 D wax2 hg A
     ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d2x0|d2x0
      ·exact _1 7 K ay A ie d1x1 lm d2x0
      ·rcases step53 k (26) with d3x0|d3x0
       ·exact _P fun z=>_44 5 z V d2x0 d3x0 cm A g0x0 ie lm ut B wax1 D wax2 ya wax0
       ·exact _P fun z=>_21 24 z d3x0 ie wax0 A p3 d1x1 d0x0 ut B wax1 D wax2 l hg
    ·exact _P fun z=>_21 25 z d0x0 l A g0x0 ie cm t ut B wax1 D wax2 d0x1 wax0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact _P fun z=>_10 17 z l V ie g0x0 cm t ut B W D wax1 high.w5 wax0
    ·exact _P fun z=>_10 18 z ge8 V l ie g0x0 cm t ut B W D wax1 high.w5
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>_21 26 z av A J g0x1 t C ie F p5 un B W D y g0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>_21 27 z av g0x1 J t A C ie F p5 un B W D y g0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>_21 28 z av A J t g0x1 C ie F p5 un B W D y g0x0
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem AE73R730H128:Rules53 .a 128 ⟨50432,0,-165760,42228,40652,-82880,-8204,0,25250,50432,0,16224,-38632,12120,2083,0,2020⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc;have B:=h.bi;have C:=h.cz;have D:=h.so;have F:=h.q.hL;have J:=h.q.hi;have K:=h.q.hv.1;have V:=h.pay.pole.1;have W:=h.q.hv.2;have l:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·exact _P fun z=>_14 23 z z0x0 D A B K ezr d1x0 C z0x1 z0x3 ez d0x0
    ·exact _P fun z=>_14 24 z ez z0x0 re ezr A B D un C z0x1 z0x3 d1x0
   ·rcases step53 k (-1) with d1x0|d1x0
    ·exact _P fun z=>_14 25 z W re A D K z0x0 ut C z0x1 z0x3 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 r (0) with d3x0|d3x0
      ·exact _P fun z=>_14 26 z z0x0 d2x0 ezr A B d3x0 d1x0 V re C z0x1 z0x3
      ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d4x0|d4x0
       ·exact _P fun z=>_18 1 z d0x1 z0x0 d4x0 d2x0 A B ay ez ut C z0x1 z0x3 erz d3x0
       ·rcases step53 e (0) with d5x0|d5x0
        ·exact _P fun z=>_14 27 z d1x0 d5x0 z0x0 A B d2x0 d3x0 ut C z0x1 z0x3
        ·exact _P fun z=>_18 2 z z0x0 erz d5x0 A B ez K ut C z0x1 z0x3 h.oddLimit d4x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact _P fun z=>_3 21 z z0x0 d0x1 ez vr W A B J ut C z0x1 z0x3 d2x1
   ·exact _P fun z=>_3 22 z D d0x1 ez z0x0 A B J d0x2 V ut C z0x1 z0x3 ezr
   ·exact _P fun z=>_3 23 z d0x2 ez z0x0 ut A B av J V D C z0x1 z0x3 d0x1
   ·exact _P fun z=>_3 23 z d0x2 ez z0x0 ut A B av J V D C z0x1 z0x3 d0x1
   ·exact _P fun z=>_3 24 z d0x2 ez z0x0 A B W J ut C z0x1 z0x3 D d0x1
   ·exact _P fun z=>_3 25 z d0x2 ez z0x0 A B J h.q.he.1 erz ut C z0x1 z0x3 d0x1
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·exact _P fun z=>_14 28 z z0x0 D A B K ezr d1x0 d0x0 z0x1 z0x4 ez z0x3
    ·exact _P fun z=>_14 29 z ez z0x0 re ezr A B D un d1x0 z0x1 z0x4 z0x3
   ·rcases step53 k (-1) with d1x0|d1x0
    ·exact _P fun z=>_14 30 z W re A D K z0x0 ut d1x0 z0x1 z0x4 z0x3
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 r (0) with d3x0|d3x0
      ·exact _P fun z=>_14 31 z z0x0 d2x0 ezr A B d3x0 d1x0 V re z0x1 z0x4 z0x3
      ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d4x0|d4x0
       ·exact _P fun z=>_18 3 z d0x1 z0x0 d4x0 d2x0 A B ay ez ut d3x0 z0x1 z0x4 erz z0x3
       ·rcases step53 e (0) with d5x0|d5x0
        ·exact _P fun z=>_22 0 z d1x0 d5x0 z0x0 A B d2x0 d3x0 ut z0x1 z0x4 z0x3
        ·exact _P fun z=>_18 4 z z0x0 erz d5x0 A B ez K ut d4x0 z0x1 z0x4 h.oddLimit z0x3
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact _P fun z=>_3 26 z z0x0 d0x1 ez vr W A B J ut z0x1 z0x4 d2x1 z0x3
   ·exact _P fun z=>_3 27 z D d0x1 ez z0x0 A B J d0x2 V ut ezr z0x1 z0x4 z0x3
   ·exact _P fun z=>_3 28 z d0x2 ez z0x0 ut A B av J V D d0x1 z0x1 z0x4 z0x3
   ·exact _P fun z=>_3 28 z d0x2 ez z0x0 ut A B av J V D d0x1 z0x1 z0x4 z0x3
   ·exact _P fun z=>_3 29 z d0x2 ez z0x0 A B W J ut d0x1 z0x1 z0x4 D z0x3
   ·exact _P fun z=>_3 30 z d0x2 ez z0x0 A B J h.q.he.1 erz ut d0x1 z0x1 z0x4 z0x3
  ·exact _P fun z=>_22 1 z ez V ezr A B erz W h.q.hr ut C F z0x1 z0x0
  ·exact _P fun z=>_22 2 z z0x1 ez V ezr A B erz W h.q.hr ut F z0x2 z0x0
  ·exact _P fun z=>_22 3 z ez V ezr A B erz W h.q.hr ut C F z0x1 z0x0
  ·rcases splitGap53 h.q.hp (by decide) (15) with d0x0|d0x0
   ·exact _0 12 kwz d0x0 K ez z0x0
   ·rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
        ·exact _17 4 d3x0 d4x0 d5x0
        ·exact _P fun z=>_22 4 z d5x0 D d0x0 d2x0 A B ez C F z0x2 z0x0
       ·exact _P fun z=>_22 5 z d0x0 d3x0 A B d4x4 d2x0 ez C F z0x2 um z0x0
      ·rcases step53 k (-1) with d4x0|d4x0
       ·exact _P fun z=>_22 6 z d4x0 D d0x0 A K W ut C F z0x2 z0x0
       ·rcases step53 r (32) with d5x0|d5x0
        ·exact _P fun z=>_22 7 z d5x0 d0x0 d2x0 A B d4x0 ut C F z0x2 z0x0
        ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d6x0|d6x0
         ·exact _P fun z=>_18 5 z d2x0 l d5x0 ay A B d3x1 ut C F z0x2 d6x0 z0x0
         ·rcases step53 k (0) with d7x0|d7x0
          ·rcases step53 e (0) with d8x0|d8x0
           ·exact _P fun z=>_22 8 z d4x0 d8x0 d5x0 d2x0 A B ut C F z0x2 z0x0
           ·exact _4 4 d7x0 D K d5x0 d8x0 h.b0 ez z0x0
          ·exact _P fun z=>_22 9 z d2x0 l d0x0 A B d7x0 ut C F z0x2 z0x0
      ·exact _P fun z=>_3 31 z ez J D d3x1 A B d3x2 d2x0 ut C F z0x2 z0x0
      ·exact _P fun z=>_6 0 z ez D d3x1 A B d3x2 l ut C F z0x2 d2x0 z0x0
      ·exact _P fun z=>_3 31 z ez J D d3x1 A B d3x2 d2x0 ut C F z0x2 z0x0
      ·exact _P fun z=>_6 1 z l d2x0 D d3x1 A B d3x2 ut C F z0x2 ez z0x0
      ·exact _P fun z=>_6 1 z l d2x0 D d3x1 A B d3x2 ut C F z0x2 ez z0x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact _P fun z=>_22 10 z d1x0 ut A B D d2x0 ez C F z0x2 z0x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact _P fun z=>_22 11 z d1x0 d0x0 A B ut d2x0 C F z0x2 z0x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases splitGap53 h.q.hp (by decide) (16) with d3x0|d3x0
      ·exact _5 10 d2x0 ve d1x1 d3x0 z0x0
      ·exact _P fun z=>_22 12 z ut d3x0 A B d1x0 d2x0 C F z0x2 z0x0
  ·exact _P fun z=>_22 13 z z0x1 ez kwz A B kz ut K F z0x2 z0x0
  ·exact _P fun z=>_22 14 z K ez kwz A B kz ut C F z0x1 z0x0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.he.2;have B:=h.q.hL;have C:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact _P fun z=>_6 2 z h.q.hK d0x0 A h.q.hi h.so h.q.hc h.bi C ut h.cz B z0x1 hg
   ·exact _P fun z=>_18 6 z z0x0 d0x0 A h.so h.q.ha h.q.hc h.bi C av h.pay.pole.1 h.q.hv.1 h.cz B z0x1 hg
  ·rcases hf with d0x0|d0x0
   ·exact _P fun z=>_6 3 z h.so z0x0 A h.q.hi C h.q.hc h.bi d0x0 ut h.cz B z0x2 hg
   ·exact _P fun z=>_18 7 z h.so z0x1 A C h.q.hv.1 h.q.hc h.bi av d0x0 h.pay.pole.1 un h.cz B z0x2 hg
  ·exact _P fun z=>_6 4 z h.so ie A her gr h.bi cm h.q.hi ut h.cz z0x1 z0x2 z0x0
  ·exact _P fun z=>_6 5 z hw ie A her gr h.bi cm h.q.hi ut h.cz B z0x1 z0x0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.bi;have B:=h.q.he.2;have C:=h.cz;have D:=h.so;have F:=h.q.hv.2;have J:=h.q.hc;have K:=h.q.hi;have V:=h.pay.pole.1;have W:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_9 30 z hk F D h.q.ha d0x0 J A B av V W C wax0 wax1 lmu hg
    ·exact _P fun z=>_18 8 z D hk F K d0x0 J A B ut C wax0 wax1 lmu hg
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_9 31 z hk F D h.q.ha d0x0 J A B av V W C hg wax0 wax3 wax1
    ·exact _P fun z=>_18 9 z D hk F K d0x0 J A B ut C hg wax0 wax3 wax1
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_36 0 z hk F D h.q.ha wax0 J A B av V W C hg d0x0 lmu wax3
    ·exact _P fun z=>_18 10 z D hk F K wax0 J A B ut C hg d0x0 lmu wax3
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_36 1 z hk F D rv d0x0 J A B av V ut C re cm lmu wax2
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases nearDiv53 nuq with d3x0|⟨d3x0,d3x1⟩
       ·exact _P fun z=>_18 11 z D hk B d1x0 d0x0 g0x0 A F ut C cm wax0 d3x0 wax2
       ·rcases step53 k (-1) with d4x0|d4x0
        ·exact _4 5 F re W ie h.b0 D hk d4x0
        ·exact _P fun z=>_6 6 z re d1x0 hk g0x0 A d4x0 ut C cm wax0 wax2
      ·exact _P fun z=>_6 7 z uk hk B d2x1 g0x0 A uv F C cm wax0 ur d2x0 wax2
     ·have vr:=hv d1x0
      rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
      ·exact _P fun z=>_18 12 z D hk F d0x0 g0x0 A K B ut C cm wax0 d2x0 wax2
      ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
       ·exact _17 5 vr B d3x0
       ·exact _P fun z=>_6 8 z d3x0 ie K B g0x0 A D ut C cm wax0 hk wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact _P fun z=>_36 2 z hk F D h.q.ha d0x0 av A B cm V un C y re lmu g0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact _P fun z=>_18 13 z D hk F K d0x0 B A cm ut C y d1x0 lmu g0x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact _7 4 d2x0 g0x0
     ·exact _P fun z=>_18 14 z d1x0 re B ie hk A D rv ut C d1x1 d2x1 y g0x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 k (-1) with d4x0|d4x0
       ·exact _4 5 F re W ie h.b0 D hk d4x0
       ·exact _P fun z=>_18 15 z d1x0 re d3x0 hk y A d4x0 ut C d1x1 d2x1 d2x0
      ·have vr:=hv d3x0
       rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
       ·exact _17 5 vr B d4x0
       ·exact _P fun z=>_18 16 z d1x0 d4x0 ie K B y A D ut C d1x1 hk d2x1 d2x0
     ·exact _P fun z=>_18 17 z d1x0 re B ie d2x1 hk A D rv ut C d1x1 y cm
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq;have B:=h.q.hv.2;have C:=h.q.he.2;have D:=h.cz;have F:=h.q.hv.1;have J:=h.q.hL;have K:=high.w2;have V:=h.q.ha;have W:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact _1 8 hw A h.b0 B F h.so V wax0 hg
   ·exact _1 9 F V B wax0 h.b0 hw h.so A hg
   ·exact _P fun z=>_18 18 z av h.so W la C h.q.hc ut B hg A D wax1 wax2 wax0
   ·exact _P fun z=>_18 19 z C A h.so B la h.q.hc av hg W ut D J wax1 wax0
   ·exact _P fun z=>_18 20 z A h.so B la h.q.hc C wax3 av W ut D wax1 hg wax0
   ·exact _P fun z=>_18 21 z h.so la av B A h.q.hc hg C W ut D J wax2 wax0
   ·exact _P fun z=>_18 22 z F lm B A g0x0 h.bi C cm K ut D wax1 wax2 wax0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact _P fun z=>_18 23 z F lm B A g0x0 h.bi C cm K ut D J wax1 wax0
    ·exact _P fun z=>_18 24 z ge8 C lm F A g0x0 h.bi cm K B ut D J wax1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>_18 25 z A B g0x1 K V la C F h.bi ut D J y g0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>_18 26 z g0x1 B K V A la C F h.bi ut D J y g0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>_18 27 z A B K g0x1 V la C F h.bi ut D J y g0x0
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem AE73R730H256:Rules53 .a 256 ⟨1329487084979865600,0,-4414364780906764800,1113977813078096400,1093204577375286000,-900815666278742272,-215509271901769200,0,681286822934907713,0,0,438847652736758400,-1038604092518346338,327061025685265500,55260460553644500,0,54510170947544250⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc;have B:=h.bi;have C:=h.so;have D:=h.cz;have F:=h.q.hv.2;have J:=h.q.hL;have K:=h.q.he.1;have V:=h.pay.pole.1;have W:=h.q.hi;have l:=h.q.hv.1;have o:=h.q.he.2;have t:=h.q.hr
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·exact _P fun z=>_23 0 z C z0x0 K A B l ezr d1x0 D z0x1 z0x3 F d0x0
    ·exact _P fun z=>_23 1 z z0x0 l K F ezr A B C un D z0x1 z0x3 d1x0
   ·rcases step53 k (-1) with d1x0|d1x0
    ·exact _P fun z=>_23 2 z F t re A C l z0x0 ut D z0x1 z0x3 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 r (0) with d3x0|d3x0
      ·exact _P fun z=>_23 3 z d2x0 d3x0 ezr A B z0x0 d1x0 V un D z0x1 z0x3
      ·exact _P fun z=>_23 4 z z0x0 erz d2x0 A B ez ut D z0x1 z0x3 C d3x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact _P fun z=>_13 23 z z0x0 d0x1 ez vr F A B W ut D z0x1 z0x3 d2x1
   ·exact _P fun z=>_13 24 z C d0x1 ez z0x0 A B av d0x2 V un D z0x1 z0x3 F
   ·exact _P fun z=>_13 25 z d0x2 ez z0x0 F A B av W V C D z0x1 z0x3 d0x1
   ·exact _P fun z=>_13 25 z d0x2 ez z0x0 F A B av W V C D z0x1 z0x3 d0x1
   ·exact _P fun z=>_13 26 z d0x2 ez z0x0 A B F W ut D z0x1 z0x3 C d0x1
   ·exact _P fun z=>_13 27 z d0x2 ez z0x0 A B C F W ut D z0x1 z0x3 d0x1
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·exact _P fun z=>_23 5 z C z0x0 K A B l ezr d1x0 d0x0 z0x1 z0x4 F z0x3
    ·exact _P fun z=>_23 6 z z0x0 l K F ezr A B C un d1x0 z0x1 z0x4 z0x3
   ·rcases step53 k (-1) with d1x0|d1x0
    ·exact _P fun z=>_23 7 z F t re A C l z0x0 ut d1x0 z0x1 z0x4 z0x3
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 r (0) with d3x0|d3x0
      ·exact _P fun z=>_23 8 z d2x0 d3x0 ezr A B z0x0 d1x0 V un z0x1 z0x4 z0x3
      ·exact _P fun z=>_23 9 z z0x0 erz d2x0 A B ez ut d3x0 z0x1 z0x4 C z0x3
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact _P fun z=>_13 28 z z0x0 d0x1 ez vr F A B W ut z0x1 z0x4 d2x1 z0x3
   ·exact _P fun z=>_13 29 z C d0x1 ez z0x0 A B av d0x2 V un F z0x1 z0x4 z0x3
   ·exact _P fun z=>_13 30 z d0x2 ez z0x0 F A B av W V C d0x1 z0x1 z0x4 z0x3
   ·exact _P fun z=>_13 30 z d0x2 ez z0x0 F A B av W V C d0x1 z0x1 z0x4 z0x3
   ·exact _P fun z=>_13 31 z d0x2 ez z0x0 A B F W ut d0x1 z0x1 z0x4 C z0x3
   ·exact _P fun z=>_2 0 z d0x2 ez z0x0 A B C F W ut d0x1 z0x1 z0x4 z0x3
  ·exact _P fun z=>_23 10 z K V ezr A B erz F t ut D J z0x1 z0x0
  ·exact _P fun z=>_23 11 z z0x1 K V ezr A B erz F t ut J z0x2 z0x0
  ·exact _P fun z=>_23 12 z t V ezr A B erz F ut D J z0x1 K z0x0
  ·rcases splitGap53 h.q.hp (by decide) (31) with d0x0|d0x0
   ·exact _0 13 kwz d0x0 l ez z0x0
   ·rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
        ·exact _17 4 d3x0 d4x0 d5x0
        ·exact _P fun z=>_23 13 z d5x0 C K d0x0 d2x0 A B ez D J z0x2 z0x0
       ·exact _P fun z=>_23 14 z ez d0x0 d3x0 A B d4x4 d2x0 F D J z0x2 um z0x0
      ·rcases step53 k (-1) with d4x0|d4x0
       ·exact _P fun z=>_23 15 z d4x0 C K d0x0 A l F ut D J z0x2 z0x0
       ·rcases step53 r (64) with d5x0|d5x0
        ·exact _P fun z=>_23 16 z d5x0 d0x0 d2x0 A B d4x0 ut D J z0x2 z0x0
        ·exact _P fun z=>_23 17 z C o d5x0 A B ez ut D J z0x2 d2x0 z0x0
      ·exact _P fun z=>_2 1 z ez d2x0 C d3x1 A B d3x2 ut D J z0x2 o z0x0
      ·exact _P fun z=>_2 2 z ez C d3x1 A B d3x2 d2x0 ut D J z0x2 o z0x0
      ·exact _P fun z=>_2 1 z ez d2x0 C d3x1 A B d3x2 ut D J z0x2 o z0x0
      ·exact _P fun z=>_2 1 z ez d2x0 C d3x1 A B d3x2 ut D J z0x2 o z0x0
      ·exact _P fun z=>_2 1 z ez d2x0 C d3x1 A B d3x2 ut D J z0x2 o z0x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact _P fun z=>_23 18 z d1x0 ut K A B C d2x0 ez D J z0x2 z0x0
    ·rcases splitGap53 h.q.hp (by decide) (32) with d2x0|d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·exact _P fun z=>_23 19 z d1x0 d1x1 d0x0 A B ut d3x0 D J z0x2 z0x0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact _5 11 d3x0 ve d1x1 d2x0 z0x0
     ·exact _P fun z=>_23 20 z d1x0 F ut d2x0 A B W K D J z0x2 z0x0
  ·exact _P fun z=>_23 21 z z0x1 ez kwz F A B kz ut l J z0x2 z0x0
  ·exact _P fun z=>_23 22 z l ez kwz F A B kz ut D J z0x1 z0x0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.he.2;have B:=h.q.hL;have C:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact _P fun z=>_2 3 z h.q.hK d0x0 A h.q.hi h.so h.q.hc h.bi C ut h.cz B z0x1 hg
   ·exact _P fun z=>_10 19 z z0x0 d0x0 A h.so h.q.ha h.q.hc h.bi C av h.pay.pole.1 h.q.hv.1 h.cz B z0x1 hg
  ·rcases hf with d0x0|d0x0
   ·exact _P fun z=>_2 4 z h.so z0x0 A h.q.hi C h.q.hc h.bi d0x0 ut h.cz B z0x2 hg
   ·exact _P fun z=>_10 20 z h.so z0x1 A C h.q.hv.1 h.q.hc h.bi av d0x0 h.pay.pole.1 un h.cz B z0x2 hg
  ·exact _P fun z=>_2 5 z h.so ie A her gr h.bi cm h.q.hi ut h.cz z0x1 z0x2 z0x0
  ·exact _P fun z=>_2 6 z hw ie A her gr h.bi cm h.q.hi ut h.cz B z0x1 z0x0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.he.2;have B:=h.bi;have C:=h.cz;have D:=h.so;have F:=h.q.hv.2;have J:=h.q.hc;have K:=h.q.hi;have V:=h.pay.pole.1;have W:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_21 29 z hk F D h.q.ha d0x0 J B A av V W C wax0 wax1 lmu hg
    ·exact _P fun z=>_10 21 z D hk F K d0x0 J B A ut C wax0 wax1 lmu hg
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_21 30 z hk F D h.q.ha d0x0 J B A av V W C hg wax0 wax3 wax1
    ·exact _P fun z=>_10 22 z D hk F K d0x0 J B A ut C hg wax0 wax3 wax1
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_21 31 z hk F D h.q.ha wax0 J B A av V W C hg d0x0 lmu wax3
    ·exact _P fun z=>_10 23 z D hk F K wax0 J B A ut C hg d0x0 lmu wax3
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_42 0 z hk F D rv d0x0 J B A av V ut C re cm lmu wax2
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases nearDiv53 nuq with d3x0|⟨d3x0,d3x1⟩
       ·exact _P fun z=>_10 24 z D hk A d1x0 d0x0 g0x0 B F ut C cm wax0 d3x0 wax2
       ·rcases step53 k (-1) with d4x0|d4x0
        ·exact _4 5 F re W ie h.b0 D hk d4x0
        ·exact _P fun z=>_2 7 z re d1x0 A hk g0x0 B d4x0 ut C cm wax0 wax2
      ·exact _P fun z=>_2 8 z uk hk A d2x1 g0x0 B uv F C cm wax0 ur d2x0 wax2
     ·have vr:=hv d1x0
      rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
      ·exact _P fun z=>_10 25 z D hk F d0x0 g0x0 B K A ut C cm wax0 d2x0 wax2
      ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
       ·exact _17 5 vr A d3x0
       ·exact _P fun z=>_2 9 z d3x0 ie K A g0x0 B D ut C cm wax0 hk wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact _P fun z=>_42 1 z hk F D h.q.ha d0x0 av B A cm V un C y re lmu g0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact _P fun z=>_10 26 z D hk F K d0x0 A B cm ut C y d1x0 lmu g0x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact _7 5 d2x0 g0x0
     ·exact _P fun z=>_10 27 z d1x0 re A ie hk B D rv ut C d1x1 d2x1 y g0x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 k (-1) with d4x0|d4x0
       ·exact _4 5 F re W ie h.b0 D hk d4x0
       ·exact _P fun z=>_10 28 z d1x0 re d3x0 A hk y B d4x0 ut C d1x1 d2x1 d2x0
      ·have vr:=hv d3x0
       rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
       ·exact _17 5 vr A d4x0
       ·exact _P fun z=>_10 29 z d1x0 d4x0 ie K A y B D ut C d1x1 hk d2x1 d2x0
     ·exact _P fun z=>_10 30 z d1x0 re A ie d2x1 hk B D rv ut C d1x1 y cm
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq;have B:=h.q.hv.2;have C:=h.q.he.2;have D:=h.cz;have F:=h.q.hv.1;have J:=h.bi;have K:=h.q.ha;have V:=h.q.hL;have W:=high.w2;have l:=h.q.hc;have o:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact _1 10 hw A h.b0 B F h.so K wax0 hg
   ·exact _1 11 F K B wax0 h.b0 hw h.so A hg
   ·exact _P fun z=>_10 31 z av h.so o la C l ut B hg A D wax1 wax2 wax0
   ·exact _P fun z=>_24 0 z C A av h.so B la l hg o ut D V wax1 wax0
   ·exact _P fun z=>_24 1 z A h.so B la l C wax3 av o ut D wax1 hg wax0
   ·rcases step53 r (180) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 r (178) with d2x0|d2x0
      ·exact _1 12 h.b0 F B K A h.so hg d2x0 wax0
      ·exact _P fun z=>_24 2 z C A B l d2x0 d1x0 la hg ut D V wax2 wax0
     ·exact _5 12 d1x1 A d0x0 hg d1x3 wax0
    ·exact _P fun z=>_2 10 z C B d0x0 h.q.hi g0x0 J cm ut D V wax2 h.so wax0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
      ·exact _7 2 d0x0 d2x0
      ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
       ·exact _P fun z=>_24 3 z B cm d0x0 A g0x0 J C av uv d3x0 D wax1 wax2 lm wax0
       ·exact _P fun z=>_24 4 z cm ie d3x0 A F g0x0 J lm W C D wax1 wax2 wax0
     ·exact _7 2 d0x0 d1x4
    ·rcases splitGap53 h.q.hp (by decide) (84) with d1x0|d1x0
     ·exact _0 14 F B K lm hg C d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact _P fun z=>_24 5 z C d2x0 d1x0 A g0x0 J d0x1 cm ut D wax1 wax2 wax0
      ·exact _P fun z=>_24 6 z C W d2x0 A g0x0 J B cm ut D wax1 wax2 d2x1 wax0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 b (0) with d2x0|d2x0
      ·exact _P fun z=>_24 7 z cm K lm g0x0 d2x0 C d0x1 d1x0 ut D wax1 wax2 A wax0
      ·exact _45 0 J d1x0 C d0x1 d2x0
     ·exact _0 15 h.q.hi d0x2 W C d1x0 d1x1
    ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d1x0|d1x0
     ·exact _1 13 F A lm ie d0x1 ay d1x0
     ·rcases step53 k (212) with d2x0|d2x0
      ·exact _1 14 F A d2x0 lm g0x0 B ie wax0
      ·exact _P fun z=>_24 8 z d0x2 cm d0x1 ie l J A d2x0 ut D wax1 wax2 lm wax0
    ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d1x0|d1x0
     ·exact _1 15 d0x1 ay A F lm ie d1x0
     ·rcases step53 k (212) with d2x0|d2x0
      ·exact _1 16 lm B d2x0 A g0x0 F ie wax0
      ·exact _P fun z=>_24 9 z A ie lm wax0 l J d0x1 d0x2 ut D wax1 wax2 d2x0 cm
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact _P fun z=>_24 10 z F lm B A g0x0 J C cm W ut D V wax1 wax0
    ·exact _P fun z=>_24 11 z ge8 lm ut F B g0x0 J C cm W A D V wax1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>_24 12 z A B g0x1 W K la C F J ut D V y g0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>_24 13 z g0x1 B W K A la C F J ut D V y g0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>_24 14 z A B W g0x1 K la C F J ut D V y g0x0
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem AE73R730H512:Rules53 .a 512 ⟨5204537013636096,0,-17373441965995008,4363690714208268,4323030268789236,-8686720982997504,-840846299427828,0,2635898621782492,-23161715200,0,1741091984680704,-4101180009926755,1270110613619988,234017158117317,0,211685102269998⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc;have B:=h.bi;have C:=h.cz;have D:=h.so;have F:=h.q.hL;have J:=h.q.hi;have K:=h.pay.pole.1;have V:=h.q.hv.2;have W:=h.q.hv.1;have l:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·exact _P fun z=>_23 23 z ez z0x0 re ezr A B D un C z0x1 z0x3 d0x0
   ·rcases step53 k (-1) with d1x0|d1x0
    ·exact _P fun z=>_23 24 z V re A D W z0x0 ut C z0x1 z0x3 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 r (0) with d3x0|d3x0
      ·exact _P fun z=>_23 25 z z0x0 d2x0 ezr A B d3x0 d1x0 K re C z0x1 z0x3
      ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d4x0|d4x0
       ·exact _P fun z=>_24 15 z d0x1 z0x0 d4x0 d2x0 A B ay ez ut C z0x1 z0x3 erz d3x0
       ·rcases step53 e (0) with d5x0|d5x0
        ·exact _P fun z=>_23 26 z d1x0 d5x0 z0x0 A B d2x0 d3x0 ut C z0x1 z0x3
        ·exact _P fun z=>_24 16 z z0x0 erz d5x0 A B ez W ut C z0x1 z0x3 h.oddLimit d4x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact _P fun z=>_2 11 z z0x0 d0x1 ez vr V A B J ut C z0x1 z0x3 d2x1
   ·exact _P fun z=>_2 12 z D d0x1 ez z0x0 A B J d0x2 K un C z0x1 z0x3 ezr
   ·exact _P fun z=>_2 13 z d0x2 ez z0x0 ut A B av J K D C z0x1 z0x3 d0x1
   ·exact _P fun z=>_2 13 z d0x2 ez z0x0 ut A B av J K D C z0x1 z0x3 d0x1
   ·exact _P fun z=>_2 14 z d0x2 ez z0x0 A B V J ut C z0x1 z0x3 D d0x1
   ·exact _P fun z=>_2 15 z d0x2 ez z0x0 A B J h.q.he.1 erz ut C z0x1 z0x3 d0x1
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·exact _P fun z=>_23 27 z ez z0x0 re ezr A B D un d0x0 z0x1 z0x4 z0x3
   ·rcases step53 k (-1) with d1x0|d1x0
    ·exact _P fun z=>_23 28 z V re A D W z0x0 ut d1x0 z0x1 z0x4 z0x3
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 r (0) with d3x0|d3x0
      ·exact _P fun z=>_23 29 z z0x0 d2x0 ezr A B d3x0 d1x0 K re z0x1 z0x4 z0x3
      ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d4x0|d4x0
       ·exact _P fun z=>_24 17 z d0x1 z0x0 d4x0 d2x0 A B ay ez ut d3x0 z0x1 z0x4 erz z0x3
       ·rcases step53 e (0) with d5x0|d5x0
        ·exact _P fun z=>_23 30 z d1x0 d5x0 z0x0 A B d2x0 d3x0 ut z0x1 z0x4 z0x3
        ·exact _P fun z=>_24 18 z z0x0 erz d5x0 A B ez W ut d4x0 z0x1 z0x4 h.oddLimit z0x3
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact _P fun z=>_2 16 z z0x0 d0x1 ez vr V A B J ut z0x1 z0x4 d2x1 z0x3
   ·exact _P fun z=>_2 17 z D d0x1 ez z0x0 A B J d0x2 K un ezr z0x1 z0x4 z0x3
   ·exact _P fun z=>_2 18 z d0x2 ez z0x0 ut A B av J K D d0x1 z0x1 z0x4 z0x3
   ·exact _P fun z=>_2 18 z d0x2 ez z0x0 ut A B av J K D d0x1 z0x1 z0x4 z0x3
   ·exact _P fun z=>_2 19 z d0x2 ez z0x0 A B V J ut d0x1 z0x1 z0x4 D z0x3
   ·exact _P fun z=>_2 20 z d0x2 ez z0x0 A B J h.q.he.1 erz ut d0x1 z0x1 z0x4 z0x3
  ·exact _P fun z=>_23 31 z ez h.q.hr K ezr A B erz V ut C F z0x1 z0x0
  ·exact _P fun z=>_25 0 z z0x1 ez h.q.hr K ezr A B erz V ut F z0x2 z0x0
  ·exact _P fun z=>_25 1 z ez h.q.hr K ezr A B erz V ut C F z0x1 z0x0
  ·rcases splitGap53 h.q.hp (by decide) (63) with d0x0|d0x0
   ·exact _0 16 kwz d0x0 W ez z0x0
   ·rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·exact _P fun z=>_25 2 z d3x0 D d0x0 d2x0 A B d4x0 ez C F z0x2 z0x0
       ·exact _P fun z=>_25 3 z d0x0 d3x0 A B d4x4 d2x0 ez C F z0x2 um z0x0
      ·rcases step53 k (-1) with d4x0|d4x0
       ·exact _P fun z=>_25 4 z d4x0 D d0x0 A W V ut C F z0x2 z0x0
       ·rcases step53 r (128) with d5x0|d5x0
        ·exact _P fun z=>_25 5 z d5x0 d0x0 d2x0 A B d4x0 ut C F z0x2 z0x0
        ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d6x0|d6x0
         ·exact _P fun z=>_24 19 z d2x0 l d5x0 ay A B d3x1 ut C F z0x2 d6x0 z0x0
         ·rcases step53 k (0) with d7x0|d7x0
          ·rcases step53 e (0) with d8x0|d8x0
           ·exact _P fun z=>_25 6 z d4x0 d8x0 d5x0 d2x0 A B ut C F z0x2 z0x0
           ·exact _4 6 d7x0 D W d5x0 d8x0 h.b0 ez z0x0
          ·exact _P fun z=>_25 7 z d2x0 l d0x0 A B d7x0 ut C F z0x2 z0x0
      ·exact _P fun z=>_2 21 z ez d2x0 D d3x1 A B d3x2 ut C F z0x2 l z0x0
      ·exact _P fun z=>_2 22 z ez D d3x1 A B d3x2 d2x0 ut C F z0x2 l z0x0
      ·exact _P fun z=>_2 21 z ez d2x0 D d3x1 A B d3x2 ut C F z0x2 l z0x0
      ·exact _P fun z=>_2 23 z l d2x0 D d3x1 A B d3x2 ut C F z0x2 ez z0x0
      ·exact _P fun z=>_2 23 z l d2x0 D d3x1 A B d3x2 ut C F z0x2 ez z0x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact _P fun z=>_25 8 z d1x0 ut A B D d2x0 ez C F z0x2 z0x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact _P fun z=>_25 9 z d1x0 d0x0 A B ut d2x0 C F z0x2 z0x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases splitGap53 h.q.hp (by decide) (64) with d3x0|d3x0
      ·exact _5 13 d2x0 ve d1x1 d3x0 z0x0
      ·exact _P fun z=>_25 10 z ut d3x0 A B d1x0 d2x0 C F z0x2 z0x0
  ·exact _P fun z=>_25 11 z z0x1 ez kwz A B kz ut W F z0x2 z0x0
  ·exact _P fun z=>_25 12 z W ez kwz A B kz ut C F z0x1 z0x0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.he.2;have B:=h.q.hL;have C:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact _P fun z=>_2 24 z h.q.hK d0x0 A h.q.hi h.so h.q.hc h.bi C ut h.cz B z0x1 hg
   ·exact _P fun z=>_24 20 z z0x0 d0x0 A h.so h.q.ha h.q.hc h.bi C av h.pay.pole.1 h.q.hv.1 h.cz B z0x1 hg
  ·rcases hf with d0x0|d0x0
   ·exact _P fun z=>_2 25 z h.so z0x0 A h.q.hi C h.q.hc h.bi d0x0 ut h.cz B z0x2 hg
   ·exact _P fun z=>_24 21 z h.so z0x1 A C h.q.hv.1 h.q.hc h.bi av d0x0 h.pay.pole.1 un h.cz B z0x2 hg
  ·exact _P fun z=>_2 26 z h.so ie A her gr h.bi cm h.q.hi ut h.cz z0x1 z0x2 z0x0
  ·exact _P fun z=>_2 27 z hw ie A her gr h.bi cm h.q.hi ut h.cz B z0x1 z0x0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.he.2;have B:=h.bi;have C:=h.cz;have D:=h.so;have F:=h.q.hv.2;have J:=h.q.hc;have K:=h.q.hi;have V:=h.pay.pole.1;have W:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_42 2 z hk F D h.q.ha d0x0 J B A av V W C wax0 wax1 lmu hg
    ·exact _P fun z=>_24 22 z D hk F K d0x0 J B A ut C wax0 wax1 lmu hg
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_42 3 z hk F D h.q.ha d0x0 J B A av V W C hg wax0 wax3 wax1
    ·exact _P fun z=>_24 23 z D hk F K d0x0 J B A ut C hg wax0 wax3 wax1
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_42 4 z hk F D h.q.ha wax0 J B A av V W C hg d0x0 lmu wax3
    ·exact _P fun z=>_24 24 z D hk F K wax0 J B A ut C hg d0x0 lmu wax3
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_42 5 z hk F D rv d0x0 J B A av V ut C re cm lmu wax2
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases nearDiv53 nuq with d3x0|⟨d3x0,d3x1⟩
       ·exact _P fun z=>_24 25 z D hk F d1x0 d0x0 g0x0 B A ut C cm wax0 d3x0 wax2
       ·rcases step53 k (-1) with d4x0|d4x0
        ·exact _4 5 F re W ie h.b0 D hk d4x0
        ·exact _P fun z=>_2 28 z re d1x0 A hk g0x0 B d4x0 ut C cm wax0 wax2
      ·exact _P fun z=>_2 29 z uk hk F d2x1 g0x0 B uv A C cm wax0 ur d2x0 wax2
     ·have vr:=hv d1x0
      rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
      ·exact _P fun z=>_24 26 z D hk F d0x0 g0x0 B K A ut C cm wax0 d2x0 wax2
      ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
       ·exact _17 5 vr A d3x0
       ·exact _P fun z=>_2 30 z d3x0 ie K A g0x0 B D ut C cm wax0 hk wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact _P fun z=>_42 6 z hk F D h.q.ha d0x0 av B A cm V un C y re lmu g0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact _P fun z=>_24 27 z D hk F K d0x0 A B cm ut C y d1x0 lmu g0x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact _7 6 d2x0 g0x0
     ·exact _P fun z=>_24 28 z d1x0 re A ie hk B D rv ut C d1x1 d2x1 y g0x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 k (-1) with d4x0|d4x0
       ·exact _4 5 F re W ie h.b0 D hk d4x0
       ·exact _P fun z=>_24 29 z d1x0 re d3x0 A hk y B d4x0 ut C d1x1 d2x1 d2x0
      ·have vr:=hv d3x0
       rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
       ·exact _17 5 vr A d4x0
       ·exact _P fun z=>_24 30 z d1x0 d4x0 ie K A y B D ut C d1x1 hk d2x1 d2x0
     ·exact _P fun z=>_24 31 z d1x0 re A ie d2x1 hk B D rv ut C d1x1 y cm
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq;have B:=h.q.he.2;have C:=h.q.hv.2;have D:=h.q.hv.1;have F:=h.cz;have J:=h.so;have K:=h.q.hL;have V:=h.bi;have W:=h.q.ha;have l:=high.w2;have o:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact _1 17 hw A h.b0 C D J W wax0 hg
   ·exact _1 18 D W C wax0 h.b0 hw J A hg
   ·exact _P fun z=>_40 0 z av J o la B h.q.hc ut C hg A F wax1 wax2 wax0
   ·exact _P fun z=>_40 1 z B A av J C la h.q.hc hg o ut F K wax1 wax0
   ·exact _P fun z=>_40 2 z A J C la h.q.hc B wax3 av o ut F wax1 hg wax0
   ·rcases splitGap53 h.q.hp (by decide) (179) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (178) with d2x0|d2x0
      ·exact _34 14 C D J B W A h.b0 hg d2x0 wax0
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
        ·exact _P fun z=>_2 31 z J d4x0 B g0x0 d3x0 d1x0 cm d2x0 C F K wax2 V wax0
        ·exact _34 15 D J C B h.b0 hg d0x0 d4x2 A wax0
       ·rcases step53 k (332) with d4x0|d4x0
        ·exact _34 16 A D J ie g0x0 h.b0 d4x0 d2x0 d3x0 wax0
        ·exact _P fun z=>_40 3 z cm A d4x0 d1x0 g0x0 d2x0 V ut F K wax2 d3x0 B
       ·exact _P fun z=>_40 4 z ut A J C h.q.hc D d0x0 hg B d3x1 F K wax2 wax0
       ·exact _34 17 B A J d3x2 h.b0 hg wax0 D d0x0
     ·exact _0 17 d1x1 A d1x3 B hg d0x0 wax0
    ·exact _P fun z=>_47 0 z J C B g0x0 d0x0 cm V h.q.hi ut F K wax2 wax0
   ·exact _P fun z=>_40 5 z D lm B A g0x0 V cm l C ut F wax1 wax2 wax0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact _P fun z=>_40 6 z D lm B A g0x0 V cm l C ut F K wax1 wax0
    ·exact _P fun z=>_40 7 z ge8 lm ut D C g0x0 V B cm l A F K wax1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>_40 8 z A C g0x1 l W la B D V ut F K y g0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>_40 9 z g0x1 C l W A la B D V ut F K y g0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>_40 10 z A C l g0x1 W la B D V ut F K y g0x0
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem AE73R748H256:Rules53 .a 256 ⟨310092736,310092736,-1042110480,260527620,260527620,-521055240,-49565116,0,161061150,307358576,0,105481252,-247642728,77309352,13592337,0,12884892⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc;have B:=h.q.hL;have C:=h.cz;have D:=h.q.he.2;have F:=h.so;have J:=h.b0;have K:=h.q.hi;have V:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact _P fun z=>_22 15 z z0x0 erz ezr A V un C z0x1 z0x3
  ·exact _P fun z=>_22 16 z z0x0 erz ezr A V un z0x1 z0x4 z0x3
  ·exact _P fun z=>_22 17 z V ezr A erz un C B z0x1 z0x0
  ·exact _P fun z=>_22 18 z z0x1 V ezr A erz un B z0x2 z0x0
  ·exact _P fun z=>_22 19 z V ezr A erz un C B z0x1 z0x0
  ·rcases splitGap53 h.q.hp (by decide) (31) with d0x0|d0x0
   ·exact _0 13 kwz d0x0 h.q.hv.1 ez z0x0
   ·rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exact _P fun z=>_22 20 z d4x0 F d0x0 d2x0 A J d3x0 C B z0x2 D z0x0
       ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d5x0|d5x0
        ·rcases step53 r (64) with d6x0|d6x0
         ·exact _P fun z=>_22 21 z d6x0 d0x0 d2x0 A h.q.hK ut C B z0x2 z0x0
         ·exact _P fun z=>_18 28 z d2x0 D d6x0 ay A d4x1 K ut C B z0x2 d5x0 z0x0
        ·rcases step53 k (0) with d6x0|d6x0
         ·rcases step53 r (64) with d7x0|d7x0
          ·exact _P fun z=>_22 22 z d0x0 d7x0 A kz d2x0 ut C B z0x2 z0x0
          ·rcases step53 e (0) with d8x0|d8x0
           ·exact _P fun z=>_22 23 z F d8x0 d7x0 d2x0 A J ut C B z0x2 z0x0
           ·exact _4 7 d6x0 F h.q.hv.1 d7x0 d8x0 J ez z0x0
         ·exact _P fun z=>_22 24 z d2x0 ez d0x0 K A d6x0 ut C B z0x2 z0x0
       ·exact _P fun z=>_6 9 z d2x0 F d4x1 A J d4x2 ut C B z0x2 D z0x0
       ·exact _P fun z=>_6 10 z F d4x1 A J d4x2 d2x0 ut C B z0x2 D z0x0
       ·exact _P fun z=>_6 9 z d2x0 F d4x1 A J d4x2 ut C B z0x2 D z0x0
       ·exact _P fun z=>_6 11 z D d2x0 F d4x1 A J d4x2 ut C B z0x2 z0x0
       ·exact _P fun z=>_6 11 z D d2x0 F d4x1 A J d4x2 ut C B z0x2 z0x0
      ·exact _P fun z=>_22 25 z D d0x0 d3x1 A d3x4 d2x0 C B z0x2 um z0x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact _P fun z=>_22 26 z d1x0 ut K A J F d2x0 ez C B z0x2 z0x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact _P fun z=>_22 27 z d1x0 d0x0 A K ut d2x0 C B z0x2 z0x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases splitGap53 h.q.hp (by decide) (32) with d3x0|d3x0
      ·exact _5 11 d2x0 ve d1x1 d3x0 z0x0
      ·exact _P fun z=>_22 28 z ut d3x0 K A d1x0 d2x0 C B z0x2 z0x0
  ·exact _P fun z=>_22 29 z z0x1 ez kwz A K kz ut D B z0x2 z0x0
  ·exact _P fun z=>_22 30 z D ez kwz A K kz ut C B z0x1 z0x0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.he.2;have B:=h.q.hL;have C:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact _P fun z=>_6 12 z h.q.hK d0x0 A h.q.hi h.so h.q.hc h.b0 C ut h.cz B z0x1 hg
   ·exact _P fun z=>_18 29 z z0x0 d0x0 A h.so h.q.hc h.b0 C av h.pay.pole.1 un h.cz B z0x1 hg
  ·rcases hf with d0x0|d0x0
   ·exact _P fun z=>_6 13 z h.so z0x0 A h.q.hi C h.q.hc h.b0 d0x0 ut h.cz B z0x2 hg
   ·exact _P fun z=>_18 30 z h.so z0x1 A C h.q.hc h.b0 av d0x0 h.pay.pole.1 un h.cz B z0x2 hg
  ·exact _P fun z=>_6 14 z h.so ie A her gr h.b0 cm h.q.hi ut h.cz z0x1 z0x2 z0x0
  ·exact _P fun z=>_6 15 z hw ie A her gr cm h.q.hi ut h.cz B z0x1 z0x0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.he.2;have B:=h.cz;have C:=h.so;have D:=h.b0;have F:=h.q.hv.2;have J:=h.q.hc;have K:=h.q.hi;have V:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_36 3 z hk F C d0x0 J D A av V un B wax0 wax1 lmu hg
    ·exact _P fun z=>_18 31 z C hk F K d0x0 J D A ut B wax0 wax1 lmu hg
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_36 4 z hk F C d0x0 J D A av V un B hg wax0 wax3 wax1
    ·exact _P fun z=>_26 0 z C hk F K d0x0 J D A ut B hg wax0 wax3 wax1
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_36 5 z hk F C wax0 J D A av V un B hg d0x0 lmu wax3
    ·exact _P fun z=>_26 1 z C hk F K wax0 J D A ut B hg d0x0 lmu wax3
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_36 6 z hk F C rv d0x0 J D A av V ut B cm lmu wax2
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·exact _P fun z=>_26 2 z C hk F K d0x0 g0x0 D A ut B cm wax0 d1x0 wax2
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact _P fun z=>_6 16 z re d2x0 hk g0x0 h.q.hK h.q.hs ut B cm wax0 wax2
      ·have vr:=hv d2x0
       rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
       ·exact _17 5 vr A d3x0
       ·exact _P fun z=>_6 17 z d3x0 ie K A g0x0 D C ut B cm wax0 hk wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact _P fun z=>_36 7 z hk F C rv d0x0 av D A cm V un B y lmu g0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact _P fun z=>_26 3 z C hk F K d0x0 A D cm ut B y d1x0 lmu g0x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact _7 5 d2x0 g0x0
     ·exact _P fun z=>_26 4 z d1x0 A hk D C rv ut B d1x1 d2x1 y g0x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·exact _P fun z=>_26 5 z d1x0 re d3x0 hk y h.q.hK h.q.hs ut B d1x1 d2x1 d2x0
      ·have vr:=hv d3x0
       rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
       ·exact _17 5 vr A d4x0
       ·exact _P fun z=>_26 6 z d1x0 d4x0 ie K A y D C ut B d1x1 hk d2x1 d2x0
     ·exact _P fun z=>_26 7 z d1x0 A d2x1 hk D C rv ut B d1x1 y cm
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq;have B:=h.q.he.2;have C:=h.cz;have D:=h.q.hv.2;have F:=h.b0;have J:=h.so;have K:=h.q.hL;have V:=high.w2;have W:=h.q.hv.1;have l:=h.q.ha;have o:=h.q.hc;have t:=h.q.hi;have p3:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact _1 10 hw A F D W J l wax0 hg
   ·exact _1 11 W l D wax0 F hw J A hg
   ·exact _P fun z=>_26 8 z av J p3 la B o F D hg A C wax1 wax2 wax0
   ·exact _P fun z=>_26 9 z B A av J D o F hg p3 un C K wax1 wax0
   ·exact _P fun z=>_26 10 z F A J D o B wax3 av p3 un C wax1 hg wax0
   ·rcases step53 r (180) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 r (178) with d2x0|d2x0
      ·exact _1 12 F W D l A J hg d2x0 wax0
      ·rcases step53 k (165) with d3x0|d3x0
       ·exact _0 18 W D d3x0 F d2x0 J wax0
       ·rcases step53 i (0) with d4x0|d4x0
        ·exact _P fun z=>_26 11 z B A l d4x0 o F d1x0 la hg ut C K wax2 wax0
        ·exact _P fun z=>_6 18 z cm d4x0 d3x0 B g0x0 d2x0 d1x0 ut C K wax2 wax0
     ·exact _5 12 d1x1 A d0x0 hg d1x3 wax0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact _P fun z=>_6 19 z B d0x0 g0x0 F d1x0 cm ut C K wax2 J wax0
     ·exact _P fun z=>_26 12 z B A t d0x0 g0x0 d1x0 cm ut C K wax2 d1x1 wax0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
      ·exact _7 2 d0x0 d2x0
      ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
       ·exact _P fun z=>_26 13 z D cm d0x0 A g0x0 B av uv d3x0 C wax1 wax2 lm wax0
       ·exact _P fun z=>_26 14 z cm A d3x0 d1x0 B g0x0 lm V C wax1 wax2 wax0
     ·exact _7 2 d0x0 d1x4
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (84) with d2x0|d2x0
      ·exact _0 14 W D l lm hg B d2x0
      ·rcases step53 r (170) with d3x0|d3x0
       ·exact _5 14 l d3x0 A d0x1 hg d2x0
       ·rcases step53 e (0) with d4x0|d4x0
        ·exact _P fun z=>_26 15 z d4x0 t d3x0 A g0x0 d0x1 cm ie ut C wax1 wax2 wax0
        ·exact _P fun z=>_26 16 z d4x0 d1x0 d0x2 d2x0 A g0x0 cm ut C wax1 wax2 wax0
     ·rcases splitGap53 h.q.hp (by decide) (85) with d2x0|d2x0
      ·exact _4 8 d1x0 D d1x1 A hg V d2x0 B
      ·exact _P fun z=>_26 17 z ie B A g0x0 t cm d2x0 ut C wax1 wax2 d1x1 wax0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 i (0) with d2x0|d2x0
      ·rcases step53 k (213) with d3x0|d3x0
       ·exact _1 19 d1x0 lm g0x0 d2x0 d0x1 d3x0 A wax0
       ·exact _P fun z=>_26 18 z t A l d3x0 o d1x0 B ut C wax1 wax2 cm wax0
      ·exact _46 0 d2x0 B d0x1 d1x0
     ·exact _0 15 t d0x2 V B d1x0 d1x1
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d2x0|d2x0
      ·exact _1 13 W A lm ie d0x1 ay d2x0
      ·rcases step53 k (212) with d3x0|d3x0
       ·exact _1 14 W A d3x0 lm g0x0 D ie wax0
       ·exact _P fun z=>_36 8 z ya cm d2x0 d0x1 lm o A d3x0 ut C wax1 wax2 d1x0 wax0
     ·exact _0 19 d1x0 d0x1 V ie d1x1
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d2x0|d2x0
      ·exact _1 15 d0x1 ay A W lm ie d2x0
      ·rcases step53 k (212) with d3x0|d3x0
       ·exact _1 16 lm D d3x0 A g0x0 W ie wax0
       ·exact _P fun z=>_26 19 z A ie lm wax0 o d0x1 d1x0 ut C wax1 wax2 d3x0 cm
     ·exact _0 20 d0x1 d1x0 V ie d1x1
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact _P fun z=>_6 20 z t D B g0x0 high.w5 cm V ut C K wax1 wax0
    ·exact _P fun z=>_6 21 z ge8 D ut t g0x0 B cm V high.w5 C K wax1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>_26 20 z av A D g0x1 V F B J p3 un C K y g0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>_26 21 z av g0x1 D V A F B J p3 un C K y g0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>_26 22 z av A D V g0x1 F B J p3 un C K y g0x0
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem RangeA128Low73:Rules53 .a 128 ⟨102912,102912,-343808,85952,85952,-171904,-16960,0,52475,343808,0,34496,-81754,25188,4696,0,4198⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc;have B:=h.q.hL;have C:=h.cz;have D:=h.so;have F:=h.b0;have J:=h.q.hi;have K:=h.q.he.2;have V:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact _P fun z=>_22 31 z z0x0 erz ezr A V un C z0x1 z0x3
  ·exact _P fun z=>_27 0 z z0x0 erz ezr A V un z0x1 z0x4 z0x3
  ·exact _P fun z=>_27 1 z V ezr A erz un C B z0x1 z0x0
  ·exact _P fun z=>_27 2 z z0x1 V ezr A erz un B z0x2 z0x0
  ·exact _P fun z=>_27 3 z V ezr A erz un C B z0x1 z0x0
  ·rcases splitGap53 h.q.hp (by decide) (15) with d0x0|d0x0
   ·exact _0 12 kwz d0x0 h.q.hv.1 ez z0x0
   ·rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exact _P fun z=>_27 4 z d4x0 D d0x0 d2x0 A F d3x0 C B z0x2 K z0x0
       ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d5x0|d5x0
        ·rcases step53 r (32) with d6x0|d6x0
         ·exact _P fun z=>_27 5 z d6x0 d0x0 d2x0 A h.q.hK ut C B z0x2 z0x0
         ·exact _P fun z=>_26 23 z d2x0 K d6x0 ay A d4x1 J ut C B z0x2 d5x0 z0x0
        ·rcases step53 k (0) with d6x0|d6x0
         ·rcases step53 r (32) with d7x0|d7x0
          ·exact _P fun z=>_27 6 z d0x0 d7x0 A kz d2x0 ut C B z0x2 z0x0
          ·rcases step53 e (0) with d8x0|d8x0
           ·exact _P fun z=>_27 7 z D d8x0 d7x0 d2x0 A F ut C B z0x2 z0x0
           ·exact _4 4 d6x0 D h.q.hv.1 d7x0 d8x0 F ez z0x0
         ·exact _P fun z=>_27 8 z d2x0 ez d0x0 J A d6x0 ut C B z0x2 z0x0
       ·exact _P fun z=>_6 22 z ez J D d4x1 A F d4x2 d2x0 ut C B z0x2 z0x0
       ·exact _P fun z=>_6 23 z D d4x1 A F d4x2 K ut C B z0x2 d2x0 z0x0
       ·exact _P fun z=>_6 22 z ez J D d4x1 A F d4x2 d2x0 ut C B z0x2 z0x0
       ·exact _P fun z=>_6 24 z K d2x0 D d4x1 A F d4x2 ut C B z0x2 z0x0
       ·exact _P fun z=>_6 24 z K d2x0 D d4x1 A F d4x2 ut C B z0x2 z0x0
      ·exact _P fun z=>_27 9 z K d0x0 d3x1 A d3x4 d2x0 C B z0x2 um z0x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact _P fun z=>_27 10 z d1x0 ut J A F D d2x0 ez C B z0x2 z0x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact _P fun z=>_27 11 z d1x0 d0x0 A J ut d2x0 C B z0x2 z0x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases splitGap53 h.q.hp (by decide) (16) with d3x0|d3x0
      ·exact _5 10 d2x0 ve d1x1 d3x0 z0x0
      ·exact _P fun z=>_27 12 z ut d3x0 J A d1x0 d2x0 C B z0x2 z0x0
  ·exact _P fun z=>_27 13 z z0x1 ez kwz A J kz ut K B z0x2 z0x0
  ·exact _P fun z=>_27 14 z K ez kwz A J kz ut C B z0x1 z0x0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hi;have B:=h.q.hc;have C:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact _P fun z=>_6 25 z h.q.hK d0x0 ie A h.so B h.b0 h.q.hv.2 ut h.cz C z0x1 hg
   ·exact _P fun z=>_26 24 z z0x0 d0x0 ie h.so h.q.ha B h.b0 h.q.he.1 A ut h.cz C z0x1 hg
  ·rcases hf with d0x0|d0x0
   ·exact _P fun z=>_6 26 z h.so z0x0 ie A h.q.hv.2 B h.b0 d0x0 ut h.cz C z0x2 hg
   ·exact _P fun z=>_26 25 z h.so z0x1 ie h.q.he.1 B h.b0 av d0x0 h.pay.pole.1 un h.cz C z0x2 hg
  ·exact _P fun z=>_6 27 z h.so ie her gr h.b0 cm A B ut h.cz z0x1 z0x2 z0x0
  ·exact _P fun z=>_6 28 z hw ie h.q.he.2 her gr cm A ut h.cz C z0x1 z0x0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.so;have B:=h.b0;have C:=h.q.hi;have D:=h.cz;have F:=h.q.hc;have J:=h.q.he.1;have K:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_36 9 z hk J A h.q.ha d0x0 F B ie C ut D wax0 wax1 lmu hg
    ·exact _P fun z=>_26 26 z A hk K C d0x0 F B ie ut D wax0 wax1 lmu hg
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_36 10 z hk J A h.q.ha d0x0 F B ie C ut D hg wax0 wax3 wax1
    ·exact _P fun z=>_26 27 z A hk K C d0x0 F B ie ut D hg wax0 wax3 wax1
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_36 11 z hk J A h.q.ha wax0 F B ie C ut D hg d0x0 lmu wax3
    ·exact _P fun z=>_26 28 z A hk K C wax0 F B ie ut D hg d0x0 lmu wax3
   ·exact _P fun z=>_6 29 z h.q.hK hk B re ie g0x0 C A ut D cm wax0 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact _P fun z=>_36 12 z hk J A h.q.ha d0x0 C B ie cm ut D y h.q.hr lmu g0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact _P fun z=>_26 29 z A hk K C d0x0 ie B cm ut D y d1x0 lmu g0x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact _7 4 d2x0 g0x0
     ·exact _P fun z=>_26 30 z d1x0 B re ie d0x0 h.q.hK A hk ut D C d2x1 y g0x0
     ·exact _P fun z=>_26 31 z d1x0 B re ie d0x0 y h.q.hK A hk ut D C d2x1 d2x0
     ·exact _P fun z=>_28 0 z d1x0 B re ie d2x1 d0x0 h.q.hK A hk ut D C y cm
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq;have B:=h.cz;have C:=h.q.hi;have D:=h.b0;have F:=h.so;have J:=h.q.he.1;have K:=h.q.hL;have V:=h.q.hc;have W:=h.q.hv.1;have l:=h.q.ha;have o:=high.w2;have t:=h.pay.pole.1;have p3:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact _1 8 hw A D h.q.hv.2 W F l wax0 hg
   ·exact _1 9 W l h.q.hv.2 wax0 D hw F A hg
   ·exact _P fun z=>_28 1 z hw av un t ie F V D W hg A B wax1 wax2 wax0
   ·exact _P fun z=>_28 2 z ie A F J V D av hg t un B K wax1 wax0
   ·exact _P fun z=>_28 3 z D A F J V ie wax3 av t un B wax1 hg wax0
   ·rcases step53 r (89) with d0x0|d0x0
    ·exact _P fun z=>_28 4 z W F d0x0 l A V D hg ie ut B K wax2 wax0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 k (83) with d2x0|d2x0
      ·rcases step53 e (0) with d3x0|d3x0
       ·exact _4 9 d3x0 D ie d0x0 W d2x0 F wax0
       ·exact _P fun z=>_6 30 z d3x0 d1x0 g0x0 D cm d0x0 F ut B K wax2 wax0
      ·exact _P fun z=>_6 31 z J C d0x0 d2x0 g0x0 d1x0 cm ut B K wax2 wax0
     ·exact _P fun z=>_28 5 z ie A C F d1x1 V d1x0 D hg ut B K wax2 wax0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
      ·exact _P fun z=>_28 6 z uv J A g0x0 ie cm lm d2x0 av B wax1 wax2 d0x0 wax0
      ·exact _P fun z=>_28 7 z J o lm g0x0 ie cm A d2x0 C B wax1 wax2 wax0
     ·exact _7 2 d0x0 d1x4
    ·rcases splitGap53 h.q.hp (by decide) (42) with d1x0|d1x0
     ·exact _P fun z=>_28 8 z av h.q.hv.2 d0x1 lm V hg p3 t un B wax1 wax2 d1x0 wax0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact _P fun z=>_28 9 z A d2x0 J C g0x0 d0x1 cm ut B wax1 wax2 d1x0 wax0
      ·exact _P fun z=>_28 10 z A o d2x0 C g0x0 ie cm ut B wax1 wax2 d2x1 wax0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact _P fun z=>_28 11 z cm l lm g0x0 C d0x1 d1x0 ut B wax1 wax2 A wax0
     ·exact _0 15 C d0x2 o p3 d1x0 d1x1
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d2x0|d2x0
      ·exact _1 20 W A lm d0x1 d2x0 ay ie
      ·rcases step53 k (106) with d3x0|d3x0
       ·exact _P fun z=>_36 13 z p3 cm ya lm d3x0 g0x0 d2x0 A ut B wax1 wax2 ie wax0
       ·exact _P fun z=>_28 12 z J hg d0x1 d1x0 C V A d3x0 ut B wax1 wax2 wax0
     ·exact _0 21 d1x0 o d0x1 ie d1x1
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d2x0|d2x0
      ·exact _1 21 W d0x1 ay A lm ie d2x0
      ·rcases step53 k (106) with d3x0|d3x0
       ·exact _P fun z=>_36 14 z p3 d3x0 lm A g0x0 cm ya d2x0 ut B wax1 wax2 ie wax0
       ·exact _P fun z=>_28 13 z d3x0 A ie d0x1 wax0 V d1x0 ut B wax1 wax2 C hg
     ·exact _0 20 d0x1 d1x0 o ie d1x1
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact _P fun z=>_28 14 z C lm A ie g0x0 J cm o ut B K wax1 wax0
    ·exact _P fun z=>_28 15 z ge8 A lm C ie g0x0 J cm o ut B K wax1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>_28 16 z C A J g0x1 l lm D ie F ut B K y g0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>_28 17 z C g0x1 J l lm A D ie F ut B K y g0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>_28 18 z C A J l g0x1 lm D ie F ut B K y g0x0
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem RangeA128Quad73:Rules53 .a 128 ⟨51456,51456,-172544,43136,43136,-86272,-8320,0,26975,121088,0,17408,-40978,12948,2152,0,2158⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc;have B:=h.q.hL;have C:=h.cz;have D:=h.so;have F:=h.b0;have J:=h.q.hi;have K:=h.q.he.2;have V:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact _P fun z=>_27 15 z z0x0 erz ezr A V un C z0x1 z0x3
  ·exact _P fun z=>_27 16 z z0x0 erz ezr A V un z0x1 z0x4 z0x3
  ·exact _P fun z=>_27 17 z V ezr A erz un C B z0x1 z0x0
  ·exact _P fun z=>_27 18 z z0x1 V ezr A erz un B z0x2 z0x0
  ·exact _P fun z=>_27 19 z V ezr A erz un C B z0x1 z0x0
  ·rcases splitGap53 h.q.hp (by decide) (15) with d0x0|d0x0
   ·exact _0 12 kwz d0x0 h.q.hv.1 ez z0x0
   ·rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exact _P fun z=>_27 20 z d4x0 D d0x0 d2x0 A F d3x0 C B z0x2 K z0x0
       ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d5x0|d5x0
        ·rcases step53 r (32) with d6x0|d6x0
         ·exact _P fun z=>_27 21 z d6x0 d0x0 d2x0 A h.q.hK ut C B z0x2 z0x0
         ·exact _P fun z=>_28 19 z d2x0 K d6x0 ay A d4x1 J ut C B z0x2 d5x0 z0x0
        ·rcases step53 k (0) with d6x0|d6x0
         ·rcases step53 r (32) with d7x0|d7x0
          ·exact _P fun z=>_27 22 z d0x0 d7x0 A kz d2x0 ut C B z0x2 z0x0
          ·rcases step53 e (0) with d8x0|d8x0
           ·exact _P fun z=>_27 23 z D d8x0 d7x0 d2x0 A F ut C B z0x2 z0x0
           ·exact _4 4 d6x0 D h.q.hv.1 d7x0 d8x0 F ez z0x0
         ·exact _P fun z=>_27 24 z d2x0 ez d0x0 J A d6x0 ut C B z0x2 z0x0
       ·exact _P fun z=>_39 0 z ez J D d4x1 A F d4x2 d2x0 ut C B z0x2 z0x0
       ·exact _P fun z=>_39 1 z D d4x1 A F d4x2 K ut C B z0x2 d2x0 z0x0
       ·exact _P fun z=>_39 0 z ez J D d4x1 A F d4x2 d2x0 ut C B z0x2 z0x0
       ·exact _P fun z=>_39 2 z K d2x0 D d4x1 A F d4x2 ut C B z0x2 z0x0
       ·exact _P fun z=>_39 2 z K d2x0 D d4x1 A F d4x2 ut C B z0x2 z0x0
      ·exact _P fun z=>_27 25 z K d0x0 d3x1 A d3x4 d2x0 C B z0x2 um z0x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact _P fun z=>_27 26 z d1x0 ut J A F D d2x0 ez C B z0x2 z0x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact _P fun z=>_27 27 z d1x0 d0x0 A J ut d2x0 C B z0x2 z0x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases splitGap53 h.q.hp (by decide) (16) with d3x0|d3x0
      ·exact _5 10 d2x0 ve d1x1 d3x0 z0x0
      ·exact _P fun z=>_27 28 z ut d3x0 J A d1x0 d2x0 C B z0x2 z0x0
  ·exact _P fun z=>_27 29 z z0x1 ez kwz A J kz ut K B z0x2 z0x0
  ·exact _P fun z=>_27 30 z K ez kwz A J kz ut C B z0x1 z0x0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact _P fun z=>_39 3 z h.q.hK d0x0 ie h.q.hi h.so h.q.hc h.b0 h.q.hv.2 ut h.cz A z0x1 hg
   ·exact _P fun z=>_28 20 z z0x0 d0x0 ie h.so h.q.hc h.b0 h.q.he.1 av h.pay.pole.1 un h.cz A z0x1 hg
  ·rcases hf with d0x0|d0x0
   ·exact _P fun z=>_39 4 z h.so z0x0 ie h.q.hi h.q.hv.2 h.q.hc h.b0 d0x0 ut h.cz A z0x2 hg
   ·exact _P fun z=>_28 21 z h.so z0x1 ie h.q.he.1 h.q.hc h.b0 av d0x0 h.pay.pole.1 un h.cz A z0x2 hg
  ·exact _P fun z=>_39 5 z h.so ie h.q.he.2 her gr h.b0 cm h.q.hi ut h.cz z0x1 z0x2 z0x0
  ·exact _P fun z=>_39 6 z hw ie h.q.he.2 her gr cm h.q.hi ut h.cz A z0x1 z0x0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.so;have B:=h.b0;have C:=h.cz;have D:=h.q.hi;have F:=h.q.hc;have J:=h.pay.pole.1;have K:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_36 15 z hk h.q.he.1 A d0x0 F B ie av J un C wax0 wax1 lmu hg
    ·exact _P fun z=>_28 22 z A hk K D d0x0 F B ie ut C wax0 wax1 lmu hg
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_36 16 z hk h.q.he.1 A d0x0 F B ie av J un C hg wax0 wax3 wax1
    ·exact _P fun z=>_28 23 z A hk K D d0x0 F B ie ut C hg wax0 wax3 wax1
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_36 17 z hk h.q.he.1 A wax0 F B ie av J un C hg d0x0 lmu wax3
    ·exact _P fun z=>_28 24 z A hk K D wax0 F B ie ut C hg d0x0 lmu wax3
   ·exact _P fun z=>_39 7 z rv hk B re ie g0x0 D A ut C cm wax0 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact _P fun z=>_36 18 z hk re A D d0x0 av B ie cm J un C y h.q.hr lmu g0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact _P fun z=>_28 25 z A hk K D d0x0 ie B cm ut C y d1x0 lmu g0x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact _7 4 d2x0 g0x0
     ·exact _P fun z=>_28 26 z d1x0 re hk ie B rv A D ut C d1x1 d2x1 y g0x0
     ·exact _P fun z=>_28 27 z d1x0 re hk ie B y rv A D ut C d1x1 d2x1 d2x0
     ·exact _P fun z=>_28 28 z d1x0 re hk ie d2x1 B rv A D ut C d1x1 y cm
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq;have B:=h.cz;have C:=h.q.he.1;have D:=h.b0;have F:=h.so;have J:=high.w2;have K:=h.q.hL;have V:=h.q.hi;have W:=h.q.hc;have l:=h.pay.pole.1;have o:=h.q.he.2;have t:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact _1 8 hw A D h.q.hv.2 t F h.q.ha wax0 hg
   ·exact _1 9 t h.q.ha h.q.hv.2 wax0 D hw F A hg
   ·exact _P fun z=>_28 29 z hw av un l ie F W D t hg A B wax1 wax2 wax0
   ·exact _P fun z=>_28 30 z ie A F C W D av hg l un B K wax1 wax0
   ·exact _P fun z=>_28 31 z D A F C W ie wax3 av l un B wax1 hg wax0
   ·rcases step53 r (89) with d0x0|d0x0
    ·exact _P fun z=>_37 0 z o F d0x0 h.q.ha A W D hg ie ut B K wax2 wax0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact _P fun z=>_39 8 z C d0x0 F g0x0 D d1x0 cm ut B K wax2 wax0
     ·exact _P fun z=>_37 1 z ie A V F d1x1 W d1x0 D hg ut B K wax2 wax0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
      ·exact _P fun z=>_37 2 z uv C A g0x0 ie cm lm d2x0 av B wax1 wax2 d0x0 wax0
      ·exact _P fun z=>_37 3 z C J lm g0x0 cm A d2x0 d1x0 B wax1 wax2 wax0
     ·exact _7 2 d0x0 d1x4
    ·rcases splitGap53 h.q.hp (by decide) (42) with d1x0|d1x0
     ·exact _P fun z=>_37 4 z av h.q.hv.2 d0x1 lm W hg o l un B wax1 wax2 d1x0 wax0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact _P fun z=>_37 5 z A d2x0 C V g0x0 d0x1 cm ut B wax1 wax2 d1x0 wax0
      ·exact _P fun z=>_37 6 z A J d2x0 V g0x0 ie cm ut B wax1 wax2 d2x1 wax0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (42) with d2x0|d2x0
      ·exact _0 22 hg lm d1x0 o d0x1 h.q.ha d2x0
      ·exact _P fun z=>_37 7 z A d2x0 V g0x0 cm d0x1 d1x0 ut B wax1 wax2 lm wax0
     ·exact _0 15 V d0x2 J o d1x0 d1x1
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d2x0|d2x0
      ·exact _1 20 t A lm d0x1 d2x0 ay ie
      ·rcases step53 k (106) with d3x0|d3x0
       ·exact _P fun z=>_36 19 z o cm ya lm d3x0 g0x0 d2x0 A ut B wax1 wax2 ie wax0
       ·exact _P fun z=>_37 8 z C hg d0x1 d1x0 V W A d3x0 ut B wax1 wax2 wax0
     ·exact _0 21 d1x0 J d0x1 ie d1x1
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d2x0|d2x0
      ·exact _1 21 t d0x1 ay A lm ie d2x0
      ·rcases step53 k (106) with d3x0|d3x0
       ·exact _P fun z=>_36 20 z o d3x0 lm A g0x0 cm ya d2x0 ut B wax1 wax2 ie wax0
       ·exact _P fun z=>_37 9 z d3x0 A ie d0x1 wax0 W d1x0 ut B wax1 wax2 V hg
     ·exact _0 20 d0x1 d1x0 J ie d1x1
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact _P fun z=>_37 10 z V lm A ie g0x0 C cm J ut B K wax1 wax0
    ·exact _P fun z=>_37 11 z ge8 A lm V ie g0x0 C cm J ut B K wax1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>_37 12 z av A C g0x1 J D ie F l un B K y g0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>_37 13 z av g0x1 C J A D ie F l un B K y g0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>_37 14 z av A C J g0x1 D ie F l un B K y g0x0
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem AE73E970H32:EvenRules53 32 ⟨136,136,-248,65,59,-124,-71,12,18,112,0,-18,0,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc;have B:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
    ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
     ·exact _P fun z=>_33 0 z d2x0 d0x0 az erz ay A yn d3x0
     ·rcases step53 r (0) with d4x0|d4x0
      ·exact _P fun z=>_33 1 z d0x0 ut erz A h.q.he.1 d4x0 h.q.hv.1 yn
      ·exact _P fun z=>_33 2 z d3x1 d0x0 A ay h.q.hi ut erz d4x0
     ·exact _P fun z=>_33 3 z ay d3x2 B az A d1x0 ez ut erz d3x1
     ·exact _P fun z=>_33 4 z d3x2 B az d1x0 A ay ez ut erz d3x1
     ·exact _P fun z=>_33 4 z d3x2 B az d1x0 A ay ez ut erz d3x1
     ·exact _P fun z=>_33 5 z d3x2 ez d0x0 A d1x0 ay B ut az d3x1
     ·exact _P fun z=>_33 6 z d3x2 ez d0x0 ay A d1x0 az B ut d3x1
    ·exact _P fun z=>_33 7 z ay h.so ezr erz d2x1 A h.b0 az d2x0 B
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
    exact _P fun z=>_33 8 z d0x0 h.q.hv.2 ez vr A h.q.hi ut yn d1x3
  ·exact _P fun z=>_33 9 z az yn A erz ay ut d0x0
  ·exact _P fun z=>_33 10 z B h.so A h.b0 kz ut yn d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc;have B:=h.q.hi;have C:=h.q.he.2;have D:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with d0x0|d0x0
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·exact _P fun z=>_33 11 z d1x0 re hw ie A h.b0 h.so B ut yn
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·rcases step53 k (1) with d3x0|d3x0
     ·exact _P fun z=>_33 12 z ie d3x0 C d1x2 d1x3 A B ut yn
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exact _P fun z=>_33 13 z d2x0 d3x0 C D d4x0 A B ut yn
      ·exact _P fun z=>_33 14 z C d0x0 d4x0 ie d1x3 A B ut yn
    ·exact _5 15 d1x0 D hw d2x0 d0x0
  ·rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·exact _P fun z=>_33 15 z d2x0 d1x0 C D d0x0 A B ut yn
    ·exact _P fun z=>_33 16 z d1x0 hw B d2x0 A h.pay.pole.1 C D uv yn
   ·rcases step53 k (3) with d2x0|d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·exact _P fun z=>_33 17 z h.so d3x0 hw C d0x0 A h.b0 B ut yn
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·exact _P fun z=>_33 18 z d0x0 d4x0 D C d3x3 A B ut yn
      ·exact _5 16 D hw d4x0 d2x0 d3x0
    ·rcases splitGap53 h.q.hp (by decide) (1) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·exact _P fun z=>_33 19 z d4x0 d3x0 C D d2x0 A B ut yn
      ·exact _P fun z=>_33 20 z h.pay.pole.1 d3x0 hw C d4x0 A av ie ay B un
     ·rcases step53 k (4) with d4x0|d4x0
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·exact _P fun z=>_33 21 z h.so d5x0 hw C d2x0 A h.b0 B ut yn
       ·exact _P fun z=>_33 22 z d3x0 C h.so ie d4x0 A h.b0 d5x0 ut yn
      ·rcases splitGap53 h.q.hp (by decide) (2) with d5x0|d5x0
       ·exact _P fun z=>_33 23 z d5x0 d4x0 B C hw A ie ut yn
       ·exact _P fun z=>_33 24 z h.so hw B C d5x0 A h.b0 ie ut yn
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq;have B:=h.q.hi;have C:=h.q.he.2;have D:=high.w5;have F:=h.q.hv.2;have J:=h.b0;have K:=h.so;have V:=h.pay.pole.1;have W:=h.q.hv.1;have l:=h.q.he.1;have o:=high.w2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·exact _P fun z=>_27 31 z av A F d1x0 h.q.hc J C K V un yn hg
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d4x0|d4x0|d4x0
      ·rcases h.mains60 high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d6x0|d6x0
        ·exact _17 2 d3x0 d5x0 d6x0
        ·rcases h.cash67 with d7x0|⟨d7x0,d7x1⟩
         ·exact _17 3 un d6x0 d7x0
         ·rcases step53 k (26) with d8x0|d8x0
          ·exact _P fun z=>_29 0 z d8x0 ay lm C A d2x0 ie cm d6x0 yn d1x0
          ·exact _P fun z=>_29 1 z cm B ie d0x0 ay A d2x0 d6x0 yn lm d8x0
       ·rcases splitGap53 h.q.hp (by decide) (10) with d6x0|d6x0
        ·exact _P fun z=>_29 2 z av lm d5x1 d6x0 C h.q.hc A hg V un yn d1x0
        ·exact _P fun z=>_29 3 z A d0x0 ay B d2x0 d6x0 cm ut d5x1 d1x0
       ·rcases splitGap53 h.q.hp (by decide) (10) with d6x0|d6x0
        ·exact _0 23 lm C d5x1 d0x0 hg h.q.ha d6x0
        ·rcases h.highCash64 high.toHigh53 with ⟨d7x0,d7x1⟩|d7x0|⟨d7x0,d7x1,d7x2,d7x3⟩|⟨d7x0,d7x1,d7x2,d7x3⟩
         ·exact _7 3 d5x0 d7x0
         ·exact _4 10 A d6x0 d5x1 d2x0 B d0x0 d5x2 d7x0
         ·exact _P fun z=>_29 4 z d7x1 cm A d5x1 d2x0 ay d7x2 d0x0 ut B d1x0
         ·rcases step53 a (2) with d8x0|d8x0
          ·exact _P fun z=>_29 5 z A cm d6x0 d5x1 d2x0 d8x0 B ay ut d0x0 d1x0
          ·rcases step53 p (53) with d9x0|d9x0
           ·rcases step53 e (0) with d10x0|d10x0
            ·exact _46 1 d5x1 B d0x0 d10x0
            ·exact _P fun z=>_39 9 z d7x3 A ay d9x0 d2x0 d0x0 d6x0 lm d10x0 ut cm d1x0
           ·rcases step53 e (0) with d10x0|d10x0
            ·exact _46 2 d5x1 d0x0 B d10x0
            ·exact _P fun z=>_29 6 z cm A d6x0 ay d2x0 d0x0 D B ut d10x0 d1x0
       ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d6x0|d6x0
        ·exact _1 22 W lm A ay ie d5x1 d6x0
        ·rcases step53 k (26) with d7x0|d7x0
         ·exact _P fun z=>_29 7 z C lm A cm ie d2x0 d7x0 d6x0 ut ay d1x0
         ·exact _P fun z=>_29 8 z d7x0 ay A d5x0 d5x1 d2x0 d4x0 d6x0 l ut d0x0 cm
       ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d6x0|d6x0
        ·exact _1 23 d5x1 W ay A ie lm d6x0
        ·rcases step53 k (26) with d7x0|d7x0
         ·exact _P fun z=>_29 9 z ay d7x0 C cm A d2x0 d6x0 lm ut ie d1x0
         ·exact _P fun z=>_29 10 z d7x0 d4x0 d0x0 A d2x0 d6x0 d5x1 d5x0 cm ut l ay
      ·rcases h.mains60 high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d6x0|d6x0
        ·exact _17 0 d6x0 d3x0 d5x0
        ·rcases h.cash67 with d7x0|⟨d7x0,d7x1⟩
         ·exact _17 3 un d6x0 d7x0
         ·rcases splitGap53 h.q.hp (by decide) (10) with d8x0|d8x0
          ·exact _P fun z=>_33 25 z h.q.hc o W d6x0 d8x0 C yn d1x0
          ·exact _P fun z=>_29 11 z d8x0 d6x0 d4x0 A d2x0 ie B cm yn d1x0
       ·rcases splitGap53 h.q.hp (by decide) (10) with d6x0|d6x0
        ·exact _P fun z=>_29 12 z av lm d5x1 d4x0 d6x0 d2x0 A cm V un yn d1x0
        ·exact _P fun z=>_29 13 z A l av d4x0 B d2x0 d6x0 cm V un yn d1x0
       ·rcases splitGap53 h.q.hp (by decide) (10) with d6x0|d6x0
        ·exact _0 24 hg lm d6x0 d0x0 d5x1 C h.q.ha
        ·exact _4 11 A d6x0 d5x2 d4x0 d5x1 d2x0 o B
       ·exact _4 12 W lm A d4x0 ie d5x1
       ·exact _4 13 W d4x0 A ie d5x1 lm
      ·rcases h.highCash64 high.toHigh53 with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·rcases splitGap53 (remAeps73 a) (by decide) (1) with d6x0|d6x0
        ·exact _17 6 d6x0 d4x0 ay
        ·rcases splitGap53 h.modT (by decide) (0) with d7x0|d7x0
         ·exact _17 4 d5x0 d3x0 d7x0
         ·exact _P fun z=>_29 14 z d7x0 D d6x0 d0x0 d2x0 ie d4x0 l cm A d1x0
       ·exact _7 7 d4x0 d5x0
       ·exact _P fun z=>_29 15 z d0x0 cm d4x0 l ie d2x0 A ay ut d5x2 d1x0
       ·rcases h.mains60 high.toHigh53 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
        ·exact _7 2 d6x0 d5x0
        ·exact _P fun z=>_29 16 z d0x0 ay d4x0 A d6x1 d2x0 d6x2 B ut cm d1x0
        ·exact _P fun z=>_29 17 z d0x0 D ay d6x1 d2x0 B cm d4x0 ut A d1x0
        ·rcases splitGap53 (remAeps73 a) (by decide) (1) with d7x0|d7x0
         ·exact _17 7 d4x0 d7x0 ay
         ·rcases splitGap53 h.q.hp (by decide) (11) with d8x0|d8x0
          ·exact _P fun z=>_29 18 z cm d4x0 d0x0 d7x0 d8x0 d2x0 lm D ut ie d1x0
          ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with d9x0|d9x0|d9x0
           ·exact _P fun z=>_29 19 z A cm d8x0 d0x0 d2x0 ie D ay d5x0 ut d9x0 d1x0
           ·exact _4 14 d9x0 B d2x0 ie d5x2 d8x0 A
           ·exact _P fun z=>_29 20 z cm l d0x0 ie d9x0 d2x0 A D ut ay d1x0
        ·rcases splitGap53 (remAeps73 a) (by decide) (1) with d7x0|d7x0
         ·exact _17 7 d4x0 d7x0 ay
         ·rcases splitGap53 h.q.hp (by decide) (11) with d8x0|d8x0
          ·exact _P fun z=>_29 21 z cm d0x0 d4x0 D d7x0 lm d2x0 ie d8x0 ut d1x0
          ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with d9x0|d9x0|d9x0
           ·exact _P fun z=>_29 22 z A d5x0 ie d9x0 d8x0 d2x0 cm D ay d0x0 ut d1x0
           ·exact _4 15 d9x0 A ie d5x2 d2x0 B d8x0
           ·exact _P fun z=>_29 23 z cm d9x0 ay D ie l d2x0 d0x0 A ut d1x0
     ·rcases h.fix with d4x0|⟨d4x0,d4x1,d4x2⟩
      ·exact _7 2 d3x1 d4x0
      ·rcases splitGap53 h.q.hp (by decide) (11) with d5x0|d5x0
       ·rcases h.cash67 with d6x0|⟨d6x0,d6x1⟩
        ·exact _7 3 d6x0 d3x1
        ·rcases step53 r (22) with d7x0|d7x0
         ·exact _0 25 W d3x2 lm ie hg F d7x0
         ·exact _P fun z=>_29 24 z A d3x2 ay d7x0 d3x1 lm d2x0 d5x0 cm um d0x0 d1x0
       ·rcases step53 k (26) with d6x0|d6x0
        ·exact _4 16 D F d5x0 d2x0 d6x0 ie W d1x0
        ·exact _P fun z=>_29 25 z A ay D cm d0x0 d2x0 ut d6x0 l d5x0 B
    ·exact _P fun z=>_29 26 z A o K d2x1 lm d0x0 J F d2x0 C V yn av
    ·rcases splitGap53 h.q.hp (by decide) (31) with d3x0|d3x0
     ·exact _0 26 d2x0 h.q.ha d3x0 W lm F C
     ·exact _P fun z=>_29 27 z cm K o A J d0x0 d3x0 d2x1 ut yn lm
    ·exact _P fun z=>_29 28 z ie av d0x0 J d2x1 lm K F A V h.q.ha yn cm
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·exact _P fun z=>_29 29 z d1x0 A av d0x0 F d0x1 h.q.hc J K V C yn hg
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·exact _P fun z=>_29 30 z d1x0 C ay A d2x0 B cm o ut d0x1 d0x0
    ·exact _P fun z=>_29 31 z A o K d2x1 ay J ut d2x0 B d0x0 yn C
    ·rcases splitGap53 h.q.hp (by decide) (32) with d3x0|d3x0
     ·exact _4 17 d2x0 d0x1 d0x0 A o d3x0 F C
     ·exact _P fun z=>_48 0 z C K d3x0 d2x0 A J ay B d2x1 ut d0x1 ie
    ·exact _P fun z=>_48 1 z K d0x0 C ay o d2x1 J B A V un av cm
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem EPlus256x73:EvenRules53 256 ⟨23418515923334934294565847462400,23418515923334934294565847462400,-41025137383944410443035061248000,11669194350940958933959647304200,8843374341031246287557883319800,-20512568691972205221517530624000,-11749321572393975360606200158200,22270918116252854814343583001012,2882909425395613552122563011125,-314828639564355806689728000,0,-25161525221367743641658509197088,68777094879879064469827748100,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc;have B:=h.q.hi;have C:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
    ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
     ·exact _P fun z=>_11 0 z d0x0 az d2x0 erz A ay yn d3x0
     ·rcases step53 r (0) with d4x0|d4x0
      ·exact _P fun z=>_11 1 z d2x0 d0x0 d4x0 erz A h.q.he.1 h.q.hv.1 ut yn
      ·exact _P fun z=>_11 2 z d3x1 d0x0 C d1x0 A ay B d2x0 ut erz d4x0
     ·exact _P fun z=>_11 3 z ay d3x2 C d0x0 A d1x0 B d2x0 ut erz d3x1
     ·exact _P fun z=>_11 4 z d3x2 C d0x0 d1x0 A ay B d2x0 ut erz d3x1
     ·exact _P fun z=>_11 4 z d3x2 C d0x0 d1x0 A ay B d2x0 ut erz d3x1
     ·exact _P fun z=>_11 5 z d3x2 B d0x0 A d1x0 ay C d2x0 ut erz d3x1
     ·exact _P fun z=>_11 6 z d3x2 B d0x0 ay A d1x0 az C d2x0 ut d3x1
    ·exact _P fun z=>_11 7 z ay d0x0 ezr d2x1 A uv az h.q.hv.1 d2x2
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
    exact _P fun z=>_11 8 z d0x0 h.q.hv.2 ez vr A B uv ut yn d1x3
  ·exact _P fun z=>_11 9 z ay az ezr A erz yn ut d0x0
  ·exact _P fun z=>_11 10 z C ez h.so A h.b0 B kz uk ut yn d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.he.2;have B:=h.q.hc;have C:=h.q.hi;have D:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with d0x0|d0x0
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
    ·exact _P fun z=>_25 13 z A re hw d1x0 B h.b0 h.so d2x0 ut yn hg
    ·exact _P fun z=>_25 14 z ay A h.so d2x1 d2x2 B h.b0 uv uk hw um hg
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·rcases step53 k (1) with d3x0|d3x0
     ·exact _P fun z=>_25 15 z ie d3x0 A d1x2 d1x3 B C uv ut yn hg
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exact _P fun z=>_25 16 z d2x0 d3x0 A D d4x0 B C uv ut yn hg
      ·exact _P fun z=>_25 17 z A d0x0 d4x0 ie d1x3 B C uv ut yn hg
    ·exact _5 17 d1x0 D hw d2x0 d0x0
  ·rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·exact _P fun z=>_25 18 z d2x0 d1x0 A D d0x0 B C uv ut yn hg
    ·exact _P fun z=>_25 19 z ut D hw ay d2x0 B C A d1x0 av yn hg
   ·rcases step53 k (3) with d2x0|d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·exact _P fun z=>_25 20 z h.so d3x0 hw A d0x0 B h.b0 av C ay ut yn hg
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·exact _P fun z=>_25 21 z d0x0 d4x0 D A d3x3 B C uv ut yn hg
      ·exact _5 18 D hw d3x0 d4x0 d2x0
    ·rcases splitGap53 h.q.hp (by decide) (1) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·exact _P fun z=>_25 22 z d4x0 d3x0 A D d2x0 B C uv ut yn hg
      ·exact _P fun z=>_25 23 z ut D hw ay d4x0 B C A d3x0 av yn hg
     ·rcases step53 k (4) with d4x0|d4x0
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·exact _P fun z=>_25 24 z h.so d5x0 hw A d2x0 B h.b0 av C ay ut yn hg
       ·rcases splitMultiple53 hb0 (by decide) (0) with d6x0|d6x0
        ·exact _P fun z=>_25 25 z h.so A d6x0 ie d2x0 B h.b0 C uv ut yn hg
        ·exact _5 19 D d5x0 hw d6x0 d4x0
      ·rcases splitGap53 h.q.hp (by decide) (2) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (0) with d6x0|d6x0
        ·exact _P fun z=>_25 26 z d5x0 d6x0 A D d4x0 B C uv ut yn hg
        ·exact _P fun z=>_25 27 z ut D hw ay d6x0 B C A d5x0 av yn hg
       ·rcases step53 k (5) with d6x0|d6x0
        ·exact _P fun z=>_25 28 z h.so d6x0 ay A d5x0 B h.b0 av ie hw ut yn hg
        ·exact _P fun z=>_25 29 z d6x0 hw C A h.so B h.b0 ie uv ut yn hg
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq;have B:=h.q.he.2;have C:=h.b0;have D:=h.so;have F:=h.q.hv.1;have J:=h.q.hv.2;have K:=h.q.hi;have V:=h.q.ha;have W:=high.w2;have l:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·rcases splitGap53 h.q.hp (by decide) (101) with d2x0|d2x0
    ·exact _34 18 F A J d1x0 V d2x0 C B D hg
    ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·rcases step53 i (0) with d4x0|d4x0
      ·rcases step53 r (205) with d5x0|d5x0
       ·exact _P fun z=>_25 30 z B d5x0 A yn la C h.q.hc hg d4x0 av ut F d1x0
       ·rcases h.bucket hg with d6x0|⟨d6x0,d6x1⟩|⟨d6x0,d6x1⟩|⟨d6x0,d6x1⟩
        ·exact _P fun z=>_25 31 z d0x0 A ay D B d5x0 d6x0 C K d3x0 ut yn cm
        ·exact _1 24 d1x0 A C F hw V d4x0 D d6x0
        ·exact _1 25 d4x0 hw C F A V d1x0 D d6x0
        ·exact _1 26 d4x0 A hw C F V d1x0 D d6x0
      ·rcases h.bucket hg with d5x0|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩
       ·rcases step53 k (152) with d6x0|d6x0
        ·exact _P fun z=>_30 0 z D d2x0 A J C h.q.hc hg d6x0 B av ut F yn
        ·exact _P fun z=>_30 1 z ay A ie ut d4x0 d5x0 cm d2x0 d3x0 d0x0 yn d6x0
       ·exact _P fun z=>_30 2 z B A J d5x1 av C d1x0 D l ut yn d5x0
       ·exact _1 27 J hw V F A C d1x0 D d5x0
       ·exact _1 28 A J hw V F C d1x0 D d5x0
     ·exact _P fun z=>_30 3 z D A d3x1 ay C h.q.hc hg um B d3x2 J uv d1x0
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·exact _P fun z=>_30 4 z av K ay lm d2x0 B cm A d3x0 d0x0 yn d1x0
     ·rcases splitGap53 h.q.hp (by decide) (84) with d4x0|d4x0
      ·exact _0 27 F J V B lm hg d4x0
      ·rcases step53 a (0) with d5x0|d5x0
       ·rcases step53 k (213) with d6x0|d6x0
        ·exact _P fun z=>_30 5 z lm av d5x0 cm d2x0 A d6x0 d4x0 l un yn d1x0
        ·exact _P fun z=>_30 6 z A K av d5x0 d6x0 d2x0 cm B l un yn d3x2
       ·exact _P fun z=>_30 7 z d5x0 d3x2 d0x0 B cm d2x0 A d3x1 d3x0 ut yn d1x0
     ·rcases step53 k (213) with d4x0|d4x0
      ·exact _1 29 lm d0x0 d3x1 d2x0 B d4x0 A d1x0
      ·rcases step53 r (171) with d5x0|d5x0
       ·rcases step53 p (829) with d6x0|d6x0
        ·rcases step53 w (341) with d7x0|d7x0
         ·exact _34 19 d3x3 d0x0 d1x0 A d4x0 B d3x2 d7x0 d6x0 hg
         ·exact _4 18 lm d0x0 d3x1 d2x0 B d7x0 d5x0 A
        ·rcases step53 w (341) with d7x0|d7x0
         ·exact _P fun z=>_30 8 z B d4x0 d7x0 ut d3x0 h.q.hc V K A hg d0x0 yn
         ·exact _4 19 d3x1 A B d7x0 d2x0 d0x0 d5x0 lm
       ·exact _P fun z=>_30 9 z d0x0 cm d5x0 ay K d2x0 B d4x0 d1x0 d3x0 ut A
     ·exact _P fun z=>_30 10 z F B A ay lm d2x0 d3x1 cm d3x0 ut ie d1x0
     ·exact _P fun z=>_30 11 z B cm d3x1 ay A d2x0 F lm d3x0 ut ie d1x0
    ·exact _P fun z=>_30 12 z la B d2x1 d0x0 lm D C ut d2x0 J A yn av
    ·rcases splitGap53 h.q.hp (by decide) (255) with d3x0|d3x0
     ·exact _0 28 d2x0 V d3x0 F lm J B
     ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·rcases splitMultiple53 hb0 (by decide) (7) with d5x0|d5x0
       ·exact _P fun z=>_30 13 z d2x0 la d5x0 av B A C D J d2x1 ut yn
       ·rcases h.mains60 high.toHigh53 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
        ·exact _P fun z=>_30 14 z D d5x0 d6x0 d2x0 d0x0 d2x1 d3x0 C K A ay yn d4x0
        ·rcases step53 r (512) with d7x0|d7x0
         ·exact _P fun z=>_30 15 z D ie cm av ut d7x0 A C d3x0 d2x0 lm d0x0 yn
         ·exact _P fun z=>_30 16 z d5x0 d2x0 K d7x0 ut d6x2 A cm d4x0 d0x0 yn ay
        ·rcases h.highCash64 high.toHigh53 with ⟨d7x0,d7x1⟩|d7x0|⟨d7x0,d7x1,d7x2,d7x3⟩|⟨d7x0,d7x1,d7x2,d7x3⟩
         ·exact _7 3 d6x0 d7x0
         ·rcases step53 k (512) with d8x0|d8x0
          ·exact _34 20 C A d5x0 d3x0 F d2x0 d6x1 D d7x0 d8x0
          ·rcases step53 r (512) with d9x0|d9x0
           ·exact _45 1 d0x0 d3x0 d6x1 d9x0 K
           ·exact _P fun z=>_30 17 z d5x0 d2x1 ay d0x0 d9x0 A K d7x0 d4x0 ut B d2x0
         ·exact _P fun z=>_30 18 z d2x0 cm d5x0 d0x0 d6x1 d7x1 B ay d4x0 ut d7x2 A
         ·exact _P fun z=>_30 19 z D lm d0x0 d3x0 d2x0 d7x1 C B cm d4x0 ut A ay
        ·exact _P fun z=>_30 20 z D lm d3x0 d6x1 A d2x0 ay C ie cm d4x0 ut F
        ·exact _P fun z=>_30 21 z D d2x0 cm d3x0 A ie lm C d6x1 ay d4x0 ut F
      ·exact _P fun z=>_30 22 z d2x0 D ay d4x1 d0x0 C A d4x2 J d2x1 um B lm
    ·exact _P fun z=>_30 23 z la av d0x0 C d2x1 lm B J A D ut yn cm
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·rcases splitGap53 h.q.hp (by decide) (102) with d2x0|d2x0
    ·exact _0 29 A B d1x0 d0x3 d0x1 d2x0 hg
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·exact _P fun z=>_30 24 z B A d2x0 ay d3x0 J d0x3 K uv ut yn cm
     ·exact _5 20 A d0x1 hw d1x0 d0x3 d3x0
     ·exact _5 21 d0x1 hw A d1x0 d0x3 d3x0
     ·exact _5 22 A d0x1 hw d1x0 d0x3 d3x0
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·exact _7 2 d3x0 d0x4
     ·rcases splitGap53 h.q.hp (by decide) (85) with d4x0|d4x0
      ·exact _4 20 d0x0 J d0x1 d4x0 B A hg W
      ·exact _P fun z=>_30 25 z A B ie cm d2x0 ay K d4x0 uv ut d0x1 d1x0
     ·exact _0 30 K d3x2 B W d0x0 d0x1
     ·exact _0 19 d0x0 d3x1 W ie d0x1
     ·exact _0 20 d3x1 d0x0 W ie d0x1
    ·exact _P fun z=>_30 26 z D W d2x1 ay uv C ut d2x0 K A d0x0 yn B
    ·rcases splitGap53 h.q.hp (by decide) (256) with d3x0|d3x0
     ·exact _4 21 d2x0 d0x1 d0x0 A W d3x0 J B
     ·exact _P fun z=>_30 27 z B D d3x0 l d2x0 A C ay K d2x1 un av ie
    ·exact _P fun z=>_30 28 z D yn B ay W d2x1 C K A d0x0 ut av cm
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem EPlus512x73:EvenRules53 512 ⟨2074048618527553685310542645760,2074048618527553685310542645760,-3639081642031861594372710356480,1034234694878738065663238484500,785306126137192731523116693740,-1819540821015930797186355178240,-1039813923648815619647304161260,4015593658414468750639674124824,255501858021392816807757501315,-56614021042290260517632000,0,-7903933418073126057217254515888,3056815698291699608052119810,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc;have B:=h.q.he.2;have C:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
  ·rcases cost with d1x0|d1x0|d1x0
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
     ·exact _P fun z=>_11 11 z d0x0 d1x0 erz A az ay yn d3x0
     ·rcases step53 r (0) with d4x0|d4x0
      ·exact _P fun z=>_11 12 z d0x0 d1x0 h.q.hv.1 erz A h.q.he.1 d4x0 ut yn
      ·exact _P fun z=>_11 13 z d3x1 d1x0 B d0x0 A d2x0 C ay ut yn d4x0
     ·exact _P fun z=>_11 14 z ay d3x2 B d1x0 A d2x0 C d0x0 ut yn d3x1
     ·exact _P fun z=>_11 15 z d3x2 B d1x0 d0x0 A d2x0 C ay ut yn d3x1
     ·exact _P fun z=>_11 15 z d3x2 B d1x0 d0x0 A d2x0 C ay ut yn d3x1
     ·exact _P fun z=>_11 16 z d3x2 C d1x0 A d2x0 ay B d0x0 ut yn d3x1
     ·exact _P fun z=>_11 17 z d3x2 C d1x0 ay A d2x0 yn B d0x0 ut d3x1
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
     exact _P fun z=>_11 18 z d1x0 d2x0 ez vr A C uv ut yn d2x3
   ·exact _P fun z=>_11 19 z ay az h.pay.pole.1 A erz d0x0 yn d1x0
   ·exact _P fun z=>_11 20 z B h.so A h.b0 kz d0x0 ut yn d1x0
  ·exact _P fun z=>_11 21 z ay ezr az d0x1 A uv B d0x4 um d0x2
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc;have B:=h.q.he.2;have C:=h.q.hi;have D:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
  ·rcases step53 k (2) with d1x0|d1x0
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·exact _P fun z=>_30 29 z re d0x0 hw d2x0 A h.b0 h.so B ut yn hg
    ·rcases splitMultiple53 hb0 (by decide) (0) with d3x0|d3x0
     ·rcases step53 k (1) with d4x0|d4x0
      ·exact _P fun z=>_30 30 z av d4x0 B ay d2x3 A ue C uv ut yn hg
      ·rcases splitGap53 h.q.hp (by decide) (0) with d5x0|d5x0
       ·exact _P fun z=>_30 31 z d3x0 d4x0 B d2x0 d5x0 A C uv ut yn hg
       ·exact _P fun z=>_31 0 z B d1x0 d5x0 av d2x3 A ay C uv ut yn hg
     ·exact _5 23 d2x0 D hw d3x0 d1x0
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·rcases splitMultiple53 hb0 (by decide) (0) with d3x0|d3x0
     ·exact _P fun z=>_31 1 z d3x0 d2x0 B ue d1x0 A D d0x0 ut yn hg
     ·exact _P fun z=>_31 2 z h.pay.pole.1 D hw d0x0 d3x0 A C B d2x0 yn hg
    ·rcases step53 k (3) with d3x0|d3x0
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·exact _P fun z=>_31 3 z h.so d4x0 hw d0x0 d1x0 A h.b0 B C ut yn hg
      ·rcases splitMultiple53 hb0 (by decide) (0) with d5x0|d5x0
       ·exact _P fun z=>_31 4 z d1x0 d5x0 d4x0 B d4x3 A C uv ut yn hg
       ·exact _5 24 D hw d4x0 d5x0 d3x0
     ·rcases splitGap53 h.q.hp (by decide) (1) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (0) with d5x0|d5x0
       ·exact _P fun z=>_31 5 z d5x0 d4x0 B d0x0 d3x0 A D C ut yn hg
       ·exact _P fun z=>_31 6 z h.pay.pole.1 D hw d0x0 d5x0 A C B d4x0 yn hg
      ·rcases step53 k (4) with d5x0|d5x0
       ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
        ·exact _P fun z=>_31 7 z h.so d6x0 hw d0x0 d3x0 A h.b0 B C ut yn hg
        ·exact _P fun z=>_31 8 z d4x0 B D d6x0 d5x0 A h.b0 h.so d0x0 ut yn hg
       ·rcases splitGap53 h.q.hp (by decide) (2) with d6x0|d6x0
        ·exact _P fun z=>_31 9 z d6x0 d5x0 C B hw A ie d0x0 ut yn hg
        ·exact _P fun z=>_31 10 z h.so hw C B d6x0 A h.b0 ie d0x0 ut yn hg
  ·exact _P fun z=>_31 11 z ay B h.so d0x1 d0x2 A h.b0 uv uk hw um hg
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq;have B:=h.q.he.2;have C:=h.b0;have D:=h.so;have F:=h.q.hv.2;have J:=h.q.hi;have K:=h.q.hv.1;have V:=high.w2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·rcases splitMultiple53 hb0 (by decide) (2) with d2x0|d2x0
    ·exact _P fun z=>_31 12 z A F d2x0 d0x0 h.q.hc C B D av ut yn hg
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·exact _P fun z=>_31 13 z ay J d0x0 lm d3x0 B cm A d4x0 d1x0 yn d2x0
      ·exact _P fun z=>_31 14 z d1x0 d4x2 lm B d3x0 A cm d0x0 ut yn d2x0
      ·rcases splitGap53 h.q.hp (by decide) (170) with d5x0|d5x0
       ·exact _0 31 lm d4x1 d1x0 B hg h.q.ha d5x0
       ·exact _P fun z=>_31 15 z A cm d5x0 ay J d3x0 d4x1 d1x0 d0x0 ut d4x2 d2x0
      ·exact _P fun z=>_31 16 z K B A ay lm d3x0 d4x1 cm d0x0 ut ie d2x0
      ·exact _P fun z=>_31 17 z B cm d4x1 ay A d3x0 K lm d0x0 ut ie d2x0
     ·exact _P fun z=>_31 18 z la B d3x1 d1x0 lm D C ut d3x0 F A yn d0x0
     ·rcases splitGap53 h.q.hp (by decide) (511) with d4x0|d4x0
      ·exact _43 0 d3x0 h.q.ha d4x0 K lm F B
      ·rcases splitMultiple53 hb0 (by decide) (7) with d5x0|d5x0
       ·exact _P fun z=>_31 19 z d3x0 la d5x0 D B A C d0x0 F d3x1 ut yn
       ·rcases h.mains60 high.toHigh53 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
        ·rcases splitGap53 h.modT (by decide) (0) with d7x0|d7x0
         ·exact _17 4 d6x0 d0x0 d7x0
         ·rcases step53 r (1024) with d8x0|d8x0
          ·exact _P fun z=>_31 20 z D lm d7x0 ie d3x1 d4x0 C J d8x0 av A yn d0x0
          ·exact _P fun z=>_31 21 z d5x0 d3x1 d4x0 d8x0 yn d1x0 d7x0 d0x0 d3x0 A J ay
        ·rcases step53 r (1024) with d7x0|d7x0
         ·exact _P fun z=>_31 22 z D d3x1 ie av ut d7x0 A C d4x0 d3x0 lm K yn
         ·exact _P fun z=>_31 23 z d5x0 d3x0 J d7x0 ut d6x2 A cm d0x0 d1x0 yn ay
        ·rcases step53 k (1024) with d7x0|d7x0
         ·exact _P fun z=>_31 24 z C A ay d5x0 d4x0 d3x1 K d3x0 d6x1 ut D d0x0 d7x0
         ·rcases step53 r (1024) with d8x0|d8x0
          ·exact _45 2 d1x0 d4x0 d6x1 d8x0 J
          ·exact _P fun z=>_31 25 z d5x0 d3x1 ay d1x0 B d8x0 A J d6x2 d0x0 ut d3x0
        ·exact _P fun z=>_31 26 z D lm d4x0 d6x1 A d3x0 ay C ie cm d0x0 ut K
        ·exact _P fun z=>_31 27 z D d3x0 cm d4x0 A ie lm C d6x1 ay d0x0 ut K
     ·exact _P fun z=>_31 28 z la D d1x0 C d3x1 lm B F A d0x0 ut yn cm
   ·rcases splitMultiple53 hb0 (by decide) (2) with d2x0|d2x0
    ·exact _P fun z=>_31 29 z A av d2x0 F ut h.q.hc C D d0x0 B yn hg
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·exact _P fun z=>_31 30 z d2x0 B ay A d3x0 J cm V uv ut yn d1x0
     ·exact _P fun z=>_31 31 z D V d3x1 ay uv C ut d3x0 J A d1x0 yn B
     ·rcases splitGap53 h.q.hp (by decide) (512) with d4x0|d4x0
      ·exact _4 22 d3x0 d1x1 d1x0 A V d4x0 F B
      ·exact _P fun z=>_32 0 z B D d4x0 d0x0 d3x0 A C ay J d3x1 ut av yn
     ·exact _P fun z=>_32 1 z D d1x0 B ay V d3x1 C J A h.pay.pole.1 un av cm
  ·rcases step53 r (342) with d1x0|d1x0
   ·exact _43 1 K F d0x2 lm ie d1x0 hg
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases splitMultiple53 hb0 (by decide) (2) with d3x0|d3x0
     ·exact _P fun z=>_32 2 z D A B d3x0 d0x1 F h.q.hc C uv d0x2 ay um hg
     ·exact _P fun z=>_32 3 z d3x0 J A d1x0 d2x0 um av cm d0x1 uv B ay
    ·exact _P fun z=>_32 4 z uv A F d2x1 d0x1 lm d0x2 C B D ay um d2x0
    ·rcases step53 k (1023) with d3x0|d3x0
     ·exact _P fun z=>_32 5 z K d2x1 F d0x2 d0x1 A C B D ay d3x0 um d2x0
     ·rcases step53 i (0) with d4x0|d4x0
      ·rcases splitGap53 h.q.hp (by decide) (512) with d5x0|d5x0
       ·exact _5 25 d4x0 d0x2 lm d5x0 B d2x0
       ·exact _P fun z=>_32 6 z A d2x1 d5x0 d0x1 av d2x0 C ay J B K d0x0 D
      ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
       ·exact _7 2 d0x1 d5x0
       ·rcases step53 p (5) with d6x0|d6x0
        ·rcases step53 r (1025) with d7x0|d7x0
         ·exact _43 2 d2x0 F lm d0x2 K ie d7x0
         ·exact _P fun z=>_47 1 z d5x1 d2x1 d3x0 A av d7x0 B ay d6x0 d4x0 d0x0 d2x0 ie
        ·rcases step53 r (1025) with d7x0|d7x0
         ·exact _43 3 d7x0 F lm K d0x2 ie d2x0
         ·exact _P fun z=>_32 7 z d2x1 d3x0 A av d7x0 B ay ie d4x0 d0x0 d2x0 ut
    ·exact _P fun z=>_32 8 z uv A F d0x2 d0x1 d2x1 lm C B D ay um cm
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem EPlus1024x73:EvenRules53 1024 ⟨952612279248647440946842887993360,431402113313013471798620516782080,-754558641417450303237513907558400,215648588164588801282347571314680,161630732544136350336409382464520,-377279320708725151618756953779200,-215753525148424670516272945467400,1789992668366126252622495377675862,53754331154567493087433787457830,-25203805401791029333204352000,0,-3479568776602619827605372035910150,315607160068201779754127534305,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.bi;have B:=h.q.hc;have C:=h.q.hi;have D:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
  ·rcases cost with d1x0|d1x0|d1x0
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
     ·exact _P fun z=>_11 22 z d1x0 d0x0 az erz A B ay yn d3x0
     ·rcases step53 r (0) with d4x0|d4x0
      ·exact _P fun z=>_11 23 z d1x0 d0x0 d4x0 erz A B h.q.hv.1 h.so C ut yn
      ·exact _P fun z=>_11 24 z d3x1 d1x0 D d0x0 B A d2x0 C ay ut yn d4x0
     ·exact _P fun z=>_11 25 z ay d3x2 D d1x0 B A d2x0 C d0x0 ut yn d3x1
     ·exact _P fun z=>_11 26 z d3x2 D d1x0 d0x0 B A d2x0 C ay ut yn d3x1
     ·exact _P fun z=>_11 26 z d3x2 D d1x0 d0x0 B A d2x0 C ay ut yn d3x1
     ·exact _P fun z=>_11 27 z d3x2 C d1x0 B A d2x0 ay D d0x0 ut yn d3x1
     ·exact _P fun z=>_11 28 z d3x2 C d1x0 ay B A d2x0 D yn d0x0 ut d3x1
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
     exact _P fun z=>_11 29 z d1x0 d2x0 ez vr B A C uv ut yn d2x3
   ·exact _P fun z=>_11 30 z ay az h.pay.pole.1 B A erz d0x0 yn d1x0
   ·exact _P fun z=>_11 31 z D h.so B A C kz d0x0 ut yn d1x0
  ·exact _P fun z=>_50 0 z ay ezr az d0x1 B A uv D d0x4 um d0x2
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.bi;have B:=h.q.hc;have C:=h.q.he.2;have D:=h.q.hi;have F:=h.q.hv.2;have J:=h.so;have K:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
  ·rcases step53 k (2) with d1x0|d1x0
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases step53 k (0) with d3x0|d3x0
     ·exact _P fun z=>_32 9 z h.q.hv.1 d0x0 re d3x0 A B C J F ut yn hg
     ·exact _P fun z=>_32 10 z d0x0 J hw d2x0 d3x0 B A C D ut yn hg
    ·rcases splitMultiple53 hb0 (by decide) (0) with d3x0|d3x0
     ·rcases step53 k (1) with d4x0|d4x0
      ·exact _P fun z=>_32 11 z C d4x0 d2x0 d2x2 d2x3 B A D uv ut yn hg
      ·rcases splitGap53 h.q.hp (by decide) (0) with d5x0|d5x0
       ·exact _P fun z=>_32 12 z d3x0 d4x0 C d2x0 d5x0 B A D uv ut yn hg
       ·exact _P fun z=>_32 13 z d2x0 d1x0 d5x0 C d2x3 B A D uv ut yn hg
     ·exact _5 26 d2x0 F hw d3x0 d1x0
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·rcases splitMultiple53 hb0 (by decide) (0) with d3x0|d3x0
     ·exact _P fun z=>_32 14 z d3x0 d2x0 C ue d1x0 B A F d0x0 ut yn hg
     ·exact _P fun z=>_32 15 z K F hw d0x0 d3x0 B A D C d2x0 yn hg
    ·rcases step53 k (3) with d3x0|d3x0
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·exact _P fun z=>_32 16 z J d4x0 hw d0x0 d1x0 B A C D ut yn hg
      ·rcases splitMultiple53 hb0 (by decide) (0) with d5x0|d5x0
       ·exact _P fun z=>_32 17 z d1x0 d5x0 d4x0 C d4x3 B A D uv ut yn hg
       ·exact _5 27 F hw d4x0 d5x0 d3x0
     ·rcases splitGap53 h.q.hp (by decide) (1) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (0) with d5x0|d5x0
       ·exact _P fun z=>_32 18 z d5x0 d4x0 C d0x0 d3x0 B A F D ut yn hg
       ·exact _P fun z=>_32 19 z K F hw d0x0 d5x0 B A D C d4x0 yn hg
      ·rcases step53 k (4) with d5x0|d5x0
       ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
        ·exact _P fun z=>_32 20 z J d6x0 hw d0x0 d3x0 B A C D ut yn hg
        ·rcases splitMultiple53 hb0 (by decide) (0) with d7x0|d7x0
         ·exact _P fun z=>_32 21 z J d6x0 d7x0 C d3x0 B A D uv ut yn hg
         ·exact _5 28 F hw d6x0 d7x0 d5x0
       ·rcases splitGap53 h.q.hp (by decide) (2) with d6x0|d6x0
        ·rcases splitMultiple53 hb0 (by decide) (0) with d7x0|d7x0
         ·exact _P fun z=>_32 22 z d6x0 d7x0 C d0x0 d5x0 B A F D ut yn hg
         ·exact _P fun z=>_32 23 z K F hw d0x0 d7x0 B A D C d6x0 yn hg
        ·rcases step53 k (5) with d7x0|d7x0
         ·exact _P fun z=>_32 24 z J d7x0 hw d0x0 d6x0 B A C D ut yn hg
         ·exact _P fun z=>_32 25 z d7x0 hw D d0x0 J B A C ie ut yn hg
  ·exact _P fun z=>_32 26 z ay C J d0x1 d0x2 B A uv D d0x3 hw um hg
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq;have B:=h.q.he.2;have C:=h.bi;have D:=h.q.hi;have F:=h.so;have J:=h.q.hv.1;have K:=h.q.hv.2;have V:=high.w2;have W:=h.q.ha;have l:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·rcases splitMultiple53 hb0 (by decide) (2) with d2x0|d2x0
    ·rcases splitGap53 h.q.hp (by decide) (409) with d3x0|d3x0
     ·exact _P fun z=>_32 27 z J A la d2x0 d0x0 h.q.hc K B W d3x0 ut yn hg
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·exact _P fun z=>_32 28 z A d3x0 C d0x0 d1x0 d4x0 F ay B D ut yn cm
      ·exact _P fun z=>_32 29 z B A la d4x1 d0x0 J K d2x0 F hw ut yn d4x0
      ·exact _1 30 K hw W J A h.b0 d2x0 F d4x0
      ·exact _1 31 A K hw W J h.b0 d2x0 F d4x0
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·exact _P fun z=>_32 30 z ay D d0x0 lm d3x0 C B cm A d4x0 d1x0 yn d2x0
      ·rcases splitGap53 h.q.hp (by decide) (340) with d5x0|d5x0
       ·exact _43 4 J K W B lm hg d5x0
       ·rcases step53 a (0) with d6x0|d6x0
        ·rcases step53 k (853) with d7x0|d7x0
         ·exact _P fun z=>_32 31 z lm av d6x0 cm d3x0 C A d7x0 d5x0 J ut yn d2x0
         ·exact _P fun z=>_35 0 z A D av d6x0 d7x0 d3x0 C cm B J ut yn d4x2
        ·rcases splitGap53 h.q.hp (by decide) (341) with d7x0|d7x0
         ·exact _P fun z=>_35 1 z yn d4x2 d1x0 d6x0 cm d3x0 C A d4x1 d0x0 ut d7x0 d2x0
         ·exact _P fun z=>_35 2 z D h.q.he.1 d1x0 ay cm d3x0 C A yn d0x0 ut d7x0 d2x0
      ·rcases step53 k (853) with d5x0|d5x0
       ·exact _51 0 lm d1x0 d4x1 d3x0 B d5x0 A d2x0
       ·rcases step53 r (683) with d6x0|d6x0
        ·rcases step53 p (3389) with d7x0|d7x0
         ·rcases step53 w (1365) with d8x0|d8x0
          ·exact _34 21 d4x3 d1x0 d2x0 A d5x0 B d4x2 d8x0 d7x0 hg
          ·exact _4 23 lm d1x0 d4x1 d3x0 B d8x0 d6x0 A
         ·rcases step53 w (1365) with d8x0|d8x0
          ·exact _P fun z=>_35 3 z B d5x0 d8x0 ut d0x0 h.q.hc C W D A hg d1x0 yn
          ·exact _4 24 d4x1 A B d8x0 d3x0 d1x0 d6x0 lm
        ·exact _P fun z=>_35 4 z cm d6x0 ay B d3x0 C d1x0 d4x2 d2x0 d0x0 ut A D
      ·exact _P fun z=>_35 5 z J B A ay lm d3x0 C d4x1 cm d0x0 ut ie d2x0
      ·exact _P fun z=>_35 6 z B cm d4x1 ay A d3x0 C J lm d0x0 ut ie d2x0
     ·exact _P fun z=>_35 7 z la B d3x1 d1x0 lm F C ut d3x0 D A yn d0x0
     ·rcases step53 r (2048) with d4x0|d4x0
      ·rcases h.mains60 high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·exact _P fun z=>_35 8 z d3x0 d3x1 d0x0 lm d1x0 la A C d5x0 B yn d4x0
       ·rcases splitGap53 h.q.hp (by decide) (1023) with d6x0|d6x0
        ·exact _43 5 d3x0 K lm J B W d6x0
        ·exact _P fun z=>_35 9 z av d3x1 d3x0 J F A C d6x0 d4x0 lm ut yn ie
       ·rcases splitGap53 h.q.hp (by decide) (1023) with d6x0|d6x0
        ·exact _4 25 d3x0 d5x1 lm B A W V d6x0
        ·exact _45 3 d5x1 d1x0 d4x0 d6x0 D
       ·exact _4 26 d3x0 A d5x1 J d4x0 lm K ie
       ·exact _4 27 d3x0 ie lm A K d5x1 J d4x0
      ·rcases splitMultiple53 hb0 (by decide) (7) with d5x0|d5x0
       ·exact _P fun z=>_35 10 z la ut F d1x0 A d0x0 D C d3x0 d3x1 d5x0 yn B
       ·exact _P fun z=>_35 11 z d3x1 D d5x0 yn d4x0 ay C d1x0 d3x0 d0x0 ut A B
     ·exact _P fun z=>_35 12 z la F d1x0 C d3x1 lm B D A d0x0 ut yn cm
   ·rcases splitMultiple53 hb0 (by decide) (2) with d2x0|d2x0
    ·rcases step53 r (820) with d3x0|d3x0
     ·exact _5 29 A d2x0 d1x3 d1x1 d3x0 hg
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·rcases splitMultiple53 hb0 (by decide) (1) with d5x0|d5x0
       ·exact _5 30 d5x0 A d1x3 d1x1 hw hg
       ·exact _P fun z=>_35 13 z B d3x0 d5x0 d0x0 ay d4x0 D av cm A ut yn C
      ·exact _5 31 A d1x1 hw d2x0 d1x3 d4x0
      ·exact _49 0 d1x1 hw A d2x0 d1x3 d4x0
      ·exact _49 1 A d1x1 hw d2x0 d1x3 d4x0
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·exact _7 2 d4x0 d1x4
      ·rcases splitGap53 h.q.hp (by decide) (341) with d5x0|d5x0
       ·exact _4 28 d1x0 K d1x1 d5x0 B A hg V
       ·exact _P fun z=>_35 14 z ie d1x0 ay cm d3x0 C A D d5x0 l un av d2x0
      ·exact _0 30 D d4x2 B V d1x0 d1x1
      ·exact _0 19 d1x0 d4x1 V ie d1x1
      ·exact _0 20 d4x1 d1x0 V ie d1x1
     ·exact _P fun z=>_35 15 z F d1x0 d3x1 ay uv C V d3x0 D A ut yn B
     ·rcases splitGap53 h.q.hp (by decide) (1024) with d4x0|d4x0
      ·exact _4 29 d3x0 d1x1 d1x0 A V d4x0 K B
      ·exact _P fun z=>_35 16 z d1x0 F d4x0 l d3x0 A C ay D d3x1 un av B
     ·exact _P fun z=>_35 17 z F d1x0 B ay V d3x1 C D A l un av cm
  ·rcases splitGap53 h.q.hp (by decide) (341) with d1x0|d1x0
   ·exact _43 6 J K d0x2 lm B d1x0 hg
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases splitMultiple53 hb0 (by decide) (2) with d3x0|d3x0
     ·exact _P fun z=>_35 18 z uv A F D d0x1 C h.q.hc d3x0 B d0x2 ay um hg
     ·exact _P fun z=>_35 19 z d3x0 A D d0x2 d1x0 d2x0 C lm cm ay d0x1 um uv
    ·exact _P fun z=>_35 20 z uv A D d2x1 d0x1 lm d0x2 C B F ay um d2x0
    ·exact _P fun z=>_35 21 z uv d2x1 D d0x2 d0x1 lm A C B F ay um d2x0
    ·exact _P fun z=>_35 22 z uv A D d0x2 d0x1 d2x1 lm C B F ay um cm
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 1950000
set_option maxRecDepth 6600
private theorem fits_of_close_left {x:ℕ→ℚ} {z:ℚ}
    (lo : x 4+x 5≤19000)
    (hi : x 6≤20400)
    (den : 195350≤z)
    (area : x 4+x 5+x 6≤23300)
    (size : 4*x 1+5*(x 4+x 5)≤1048577+z)
    (gap : x 1+(x 4+x 5)≤106850+z)
    (width : 2*x 1+4*(x 4+x 5)<3*z+32500)
    (range : x 1+3*(x 4+x 5)≤343800)
    (volume : 2*x 14+3*(x 15-2*x 19)+2*x 4+2*x 5≤145000)
    (variation : 2*x 10+4*(x 17+x 15-x 19)+x 14-5*(524288+(x 18-x 19)/2)+4*((x 18-x 19)/2)+10*(x 4+x 5)<4*x 6+x 6)
    (close : 4*(x 8-z)+6*(x 15-2*x 19)+8*x 14+8*(x 4+x 5)+12*(x 1+x 4+x 5)≤4194303+8*x 6) :
    Fits60 x z:=
  ⟨lo,hi,den,area,size,gap,width,range,
    close.trans (add_le_add (by norm_num : (4194303:ℚ) ≤ 4380000) le_rfl),
    volume,variation,Or.inl close⟩
variable {x:ℕ→ℚ} {z back:ℚ}
section
private structure StrongP128Shift73 (x:ℕ→ℚ) (z:ℚ):Prop where
 low:x 4+x 5≤19000
 high:x 6≤20400
 den:197800≤z
 area:x 4+x 5+x 6≤23300
 size:4*x 1+5*(x 4+x 5)≤1048577+z
 gap:x 1+(x 4+x 5)≤104400+z
 width:2*x 1+4*(x 4+x 5)<3*z+18000
 range:x 1+3*(x 4+x 5)≤343800
 spread:4*(x 8-z)+6*(x 15-2*x 19)+8*x 14+8*(x 4+x 5)+12*(x 1+x 4+x 5)≤4348000+8*x 6
 volume:2*x 14+3*(x 15-2*x 19)+2*x 4+2*x 5≤140000
 variation:2*x 10+4*(x 17+x 15-x 19)+x 14-5*(524288+(x 18-x 19)/2)+4*((x 18-x 19)/2)+10*(x 4+x 5)<4*x 6+17*x 6/20
 close67:4*(x 8-z)+6*(x 15-2*x 19)+8*x 14+8*(x 4+x 5)+12*(x 1+x 4+x 5)≤4194303+8*x 6∨
  8*(x 1+x 4+x 5)+6*(x 8-z)+6*(x 4+x 5)+6*x 14+8*(x 15-2*x 19)≤3145727+6*x 6
set_option maxHeartbeats 8400000 in
private theorem strictP128Shift73 {P:ℤ} (hp:128≤P) (level:Levels53 P) (gate:StableGuard63 x z) (b:Plain53 x z) (ri:wall1RowI x) (le:lossE x)
  (w:Witness53 .p P 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):StrongP128Shift73 x z:=by
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have Join70P128u76big:=prices ⟨31204381,15602316,-24569925,6043689,6241874,-12284962,-3962981,0,594662,15672942,0,5000000000,-3021694,681746,123867,247734,297179⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact certJoin70P128u76big hp⟩
  norm_num[Line53.total,Line53.offset] at Join70P128u76big
  have Join70P128u89big:=prices ⟨150000450,87223937,-134840195,33166563,34254135,-67420097,-21748435,0,3262315,85906367,0,5000000000,-16583131,3742280,679639,1359277,1631133⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact certJoin70P128u89big hp⟩
  norm_num[Line53.total,Line53.offset] at Join70P128u89big
  have Join70P128u89tiny:=prices ⟨150000450,87223937,-134840195,33166565,34254132,-67420097,-21748423,0,150000050,85907344,0,5000000000,-16583148,387933,679645,1359275,1631132⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact certJoin70P128u89tiny hp⟩
  norm_num[Line53.total,Line53.offset] at Join70P128u89tiny
  have fine64:=band.fine hp
  have prP128tall84:=prices ⟨150000450,87518778,-134840195,33166443,34254254,-67420097,-21485530,0,2522329,50,0,5000000000,-16368365,4438472,564222,1343151,1680345⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact certP128tall84 hp⟩
  norm_num[Line53.total,Line53.offset] at prP128tall84
  have mark0:=prices ⟨31351801,15676026,-24569925,6014660,6270902,-3106489,-3958896,0,544855,50,0,5000000000,-2990960,746944,110522,237265,306188⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stP128high0x64 hp⟩
  norm_num[Line53.total,Line53.offset] at mark0
  have mark1:=prices ⟨33638215,1819232,-29684566,7372929,7469954,-3691073,-4841122,0,652177,50,0,5000000000,-3535871,876866,131375,250773,376351⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stP128range0x64 hp⟩
  norm_num[Line53.total,Line53.offset] at mark1
  have pp:128≤(P:ℚ):=by exact_mod_cast hp
  have mn:4*((x 18-x 19)/2)+2*128≤x 15-2*x 19:=by linarith only[pp,band.mn]
  have p0:=prices ⟨250123908,115228183,-420346023,103865173,107965017,-211830150,-68976822,0,9436059,158556276,0,5000000000,-50642028,12338526,1932798,3865596,5284064⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteP128x0x60 hp⟩
  norm_num[Line53.total,Line53.offset] at p0
  have p1:=prices ⟨218330517,174215740,-249520342,70963007,104459708,-127306760,-65514790,-19472449,9446750,0,0,5000000000,-32424612,20,902953,4204734,2806299⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteP128x1x60 hp⟩
  norm_num[Line53.total,Line53.offset] at p1
  have P128high0Price:=prices ⟨31351801,15676026,-24569925,6043969,6241593,-9546152,-3962559,0,594366,12925190,0,5000000000,-3022041,54700,123911,247615,297267⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact upperP1280x66 hp⟩
  norm_num[Line53.total,Line53.offset] at P128high0Price
  have cc73:=band.cutAll73 (by omega)
  simp only[Fee53] at fee
  rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  · rw[max_eq_left cut] at fee
    have out73:x 6≤20400∧
      x 4+x 5+x 6≤23300∧
      x 1+3*(x 4+x 5)≤343800∧
      2*x 10+4*(x 17+x 15-x 19)+x 14-5*(524288+(x 18-x 19)/2)+4*((x 18-x 19)/2)+10*(x 4+x 5)<4*x 6+17*x 6/20:=by
      have split73:P=128∨P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at level;omega
      rcases split73 with ep73|ep73|ep73|ep73|ep73
      · have p73:(P:ℚ)=128:=by exact_mod_cast ep73
        have fine73:=band.fine (by omega)
        have dp131:=prices ⟨8192,8192,-19584,4808,4984,-9792,-3384,0,656,19584,0,0,-2226,0,45,268,207⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide),ep73];exact BillPJoin73h128p131⟩
        norm_num[Line53.total,Line53.offset] at dp131
        have dp148:=prices ⟨2244672,213056,-5381504,1341540,1349212,-2690752,-903132,0,132188,2031616,0,223040,-616184,0,15446,53734,65533⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide),ep73];exact BillPJoin73h128p148⟩
        norm_num[Line53.total,Line53.offset] at dp148
        have dp160d:=prices ⟨68800,68800,-137600,34052,34748,-68800,-21820,0,2492,0,0,0,-16824,0,582,1366,1733⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide),ep73];exact BillPJoin73h128p160d⟩
        norm_num[Line53.total,Line53.offset] at dp160d
        refine ⟨?_,?_,?_,?_⟩
        · rcases band.p128 ep73 with ⟨jh1v0,jh1v1,jh1v2,jh1v3,jh1v4⟩|⟨jh1v0,jh1v1,jh1v2,jh1v3⟩|⟨jh1v0,jh1v1⟩|⟨jh1v0,jh1v1,jh1v2⟩|⟨jh1v0,jh1v1,jh1v2,jh1v3⟩|jh1v0
          · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,0,0,sr,(P:ℚ),cr,joint,xr] 24 9457918439889 [XF,Qa,Qk,QB,Wd,Wl,Xx,WR,ZO,Xj,W1e,QDK,Qbi,JG,Yg,Ye,QUx,Qeo,WE,Wa] [12879144000,7344,12583200,3219600,1134000,1078750,1757000,11967000,-1246000,11500,155750,77625,33750,5721375,750,14688000,492000,201000,5875200,-13213000,1803000] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p11,b.p14,b.p16,b.p17,b.r0,fee,pp,mn,dp131,jh1v1,jh1v3,jh1v4,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
          · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,0,0,xr,joint,sr,(P:ℚ),cr] 24 9435987453639 [XF,Qa,Qk,QB,Wd,Wl,WR,ZO,Xj,Qi,Qgs,Qge,Qso,QER,Yr,Yw,QUx,Qeo,WE,Wa] [8922468750,7344,12583200,3219600,1134000,1078750,1757000,-1246000,11500,155750,646500,50250,5671125,77625,33750,750,9016875,492000,5875200,-1246000,1803000] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p11,b.p16,b.p17,b.r0,band.zn,band.xx,band.cap,fee,pp,dp131,jh1v1,jh1v3,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
          · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,0,0,xr,joint,sr,(P:ℚ),cr] 24 9436222755639 [XF,Qa,Qk,QB,Wd,Wl,Xx,WR,ZO,Xj,Qgs,Qge,Qso,QER,YF,Yr,Yw,Qeo,WE,Wa] [8917056750,7344,12583200,3219600,1134000,1078750,1757000,323250,-1246000,11500,155750,50250,5425125,77625,525750,246000,750,9262875,5875200,-1569250,1803000] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p11,b.p14,b.p16,b.p17,b.r0,band.xx,band.cap,fee,pp,cc73,dp131,jh1v1,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
          · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,xr,sr,(P:ℚ),cr,joint] 24 851763433517889925 [XF,Qa,Qk,QB,Wd,Wt,Wl,Xx,Wo,WR,Xj,Qgs,QLq,QkZ,Ys,YN,Jd,BU,Qeo,WE,Wa] [99100152784000,675034912,1127841713600,267172200800,109001641500,100109161625,237320500,166071265000,31123621000,237320500,-114139247000,14267405875,4288114750,7491403750,43588490000,19903099000,50961000,2558500,499010112000,540027929600,-145262868000,166071265000] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,band.xx,fee,pp,cc73,dp131,dp160d,jh1v2,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
          · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,cr,xr,sr,(P:ℚ),joint] 24 844779488077683157 [XF,Qa,Qk,QB,Wd,Wt,Wl,Xx,Wo,WR,Xj,QcN,QfR,Qso,QER,Js,BV,BW,Qeo,WE,Wa] [11915401840000,669852128,1120805198400,266743735200,108074631500,99271794125,43186500,164776693000,263457179000,43186500,-113404123000,14175515375,9951549500,4273849750,7413778250,3714879000,51584000,2394500,505110528000,535881702400,-376861302000,164776693000] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,band.cc,band.xx,fee,pp,dp131,dp160d,jh1v2,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
          · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,cr,xr,sr,joint,(P:ℚ)] 24 38030934744713912228905225 [XF,Qa,QB,Wd,Wt,Wl,Wo,WR,Xj,QcN,QfR,Qso,QLm,JY,JZ,QvX,Qbi,Wka,Qeo,WE,Wa] [8375439788439748282880,30115253573434112,9767667667545916800,5008380536775167360,4648396100017770080,447734872299011200,7408758381185886720,447734872299011200,-4800755688821438720,600094461102679840,282632003299065280,149540769102021120,375413402034850560,186628331500,437899361920,39869166720,252310265559066240,14180697844475,22112632937303563205,24091629974412283520,-4800755688821438720,7408758381185886720] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,band.cc,band.xx,fee,fine64,prP128tall84,mark1,pp,mn,jh1v0,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
        · rcases band.p128 ep73 with ⟨jh1v0,jh1v1,jh1v2,jh1v3,jh1v4⟩|⟨jh1v0,jh1v1,jh1v2,jh1v3⟩|⟨jh1v0,jh1v1⟩|⟨jh1v0,jh1v1,jh1v2⟩|⟨jh1v0,jh1v1,jh1v2,jh1v3⟩|jh1v0
          · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,sr,cr,joint,(P:ℚ),xr] 24 264522564213158507869 [XF,Qa,QB,Wd,Wt,Wl,Xx,Wo,WR,Xj,W1e,J0,QER,Qbi,J1,Vo1,J2,QUx,Qh6,WE,Wa] [354569788378620800,qS4,qL6,33839308030700,30747786209525,qE4,qB5,174252809764200,qE4,qI1,4355959327975,qO3,7081600,1401255568250,81426665811625,10464674850,204940546342400,11483283344800,4580406936600,qI2,-209100484388000,qB5] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,fee,mark1,pp,mn,dp131,jh1v1,jh1v3,jh1v4,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
          · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,xr,joint,sr,cr,(P:ℚ)] 24 264214465067455705719 [XF,Qa,QB,Wd,Wt,Wl,Wo,WR,Xj,Qi,Qgs,Qge,Qso,Je,QvX,Jf,Yw,Yx,Qh6,WE,Wa] [299274305407538050,qS4,qL6,33839308030700,30747786209525,qE4,qB5,qE4,qI1,4355959327975,13638142408700,1145101734150,80281564077475,qO3,7081600,1401255568250,10464674850,124658982264925,11483283344800,qI2,qI1,qB5] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,band.zn,band.xx,band.cap,fee,mark1,pp,dp131,jh1v1,jh1v3,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
          · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,xr,joint,sr,cr,(P:ℚ)] 24 264219951213047430919 [XF,Qa,QB,Wd,Wt,Wl,Xx,Wo,WR,Xj,Qgs,Qge,Qso,Je,QvX,Jg,Jf,Yw,Qh6,WE,Wa] [299147989290745250,qS4,qL6,33839308030700,30747786209525,qE4,qB5,6819071204350,qE4,qI1,4355959327975,1145101734150,74539922405075,qO3,7081600,12884538913050,5741641672400,10464674850,130400623937325,qI2,-41666745828150,qB5] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,band.xx,band.cap,fee,mark1,pp,cc73,dp131,jh1v1,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
          · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,xr,sr,cr,joint,(P:ℚ)] 24 76665564442938431110435093 [XF,Qa,QB,Wd,Wt,Wl,Xx,Wo,WR,Xj,Qgs,QLq,J3,QvX,Yi,Jh,BX,Jt,Qh6,WE,Wa] [47874064898896436070400,60511993396618496,7696857211570099200,9947800296403260300,9022133139901517725,244083936120263300,14963828412849691400,2010684225968191400,244083936120263300,-10032056232892862200,1254007029111607775,314762667273039350,723462779786556350,2182845830400,3516071021772917200,1535204532224912600,2085971772683400,111721403064500,20425890169261612800,48406975302298316800,-12042740458861053600,14963828412849691400] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,band.xx,fee,mark1,pp,cc73,dp131,dp160d,jh1v2,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
          · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,cr,xr,joint,sr,(P:ℚ)] 24 3141771716370090825837 [V2,XF,QB,Wd,Wt,Wl,Xx,Wo,WR,Xj,QcN,QfR,QE6,QtF,BY,QvX,BZ,Q2x,Qh6,WE,Wa] [99229629148171776,540938899200,1950839312128,417063278535924,376786704105731,25200719532796,617969555434744,34223977842696,25200719532796,-401812553797640,50226569224705,25424547865412,11271289722826,4994880000,31506231573526,99897600,21659566338408,14665840444,756493893005696,1987893302950400,-436036531640336,617969555434744] rfl (by decide +kernel) ⟨gate.short41b,gate.wr72,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,band.cc,band.xx,band.cap,fee,mark1,pp,dp160d,jh1v0,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
          · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,0,0,cr,xr,sr,joint,(P:ℚ)] 24 2598269098354269 [Qks,Qa,Qk,QB,Wd,Wl,Xx,WR,ZO,Xj,QcN,QfR,Qso,QLm,QvX,B0,Wka,Qh6,WE,Wa] [2643173716800,2018064,1783529952,752372928,331683000,294454375,500334500,36946500,-337303000,685750,42162875,24785250,10075125,24574875,11904000,11584500,750,1523712000,1642704096,-374249500,503077500] rfl (by decide +kernel) ⟨gate.short63,b.n0,b.n1,b.p8,b.p9,b.p11,b.p14,b.p16,b.p17,b.r0,band.cc,band.xx,fee,fine64,pp,dp148,jh1v0,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
        · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,0,0,cr,xr,joint,sr,(P:ℚ)] 24 9930614907244013 [Qks,Qa,Qj,QB,Wd,Wl,Xx,WR,ZO,Xj,QcN,QfR,QE6,QtF,QvX,B1,Qhw,WE,Wa] [84435891264,7859200,6426925056,10516736,766851096,680778515,1156773364,99181332,-779844536,1585454,97480567,57303498,23293689,3522822144,56817111,26783364,1734,3193436032,-879025868,1163115180] rfl (by decide +kernel) ⟨gate.short63,b.n0,b.n3,b.p8,b.p9,b.p11,b.p14,b.p16,b.p17,b.r0,band.cc,band.xx,band.cap,fee,pp,dp148,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
        · rcases band.wedge73 ep73 with jh2v0|jh2v0|jh2v0
          · rcases band.price128 ep73 with jh1v0|⟨jh1v0,jh1v1,jh1v2⟩|⟨jh1v0,jh1v1,jh1v2⟩|⟨jh1v0,jh1v1,jh1v2⟩|⟨jh1v0,jh1v1,jh1v2⟩|⟨jh1v0,jh1v1,jh1v2⟩|⟨jh1v0,jh1v1,jh1v2,jh1v3⟩|⟨jh1v0,jh1v1,_⟩|jh1v0
            · apply lt_of_not_ge;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,xr,joint,sr,(P:ℚ),cr,(17*x 6 / 20)] 25 691426503846109 [XF,Qa,Qk,QB,Wd,Wt,Wl,Xx,Wo,WR,Xj,Qgs,Qge,Qso,QER,YF,Yr,Xfh,Ya,WE,Wa,Yb] [313261448000,545904,qD5,qD6,105546500,100165375,qE5,135431000,10236250,qE5,qO4,7471125,qM4,465120000,qM5,qJ7,qP5,qW0,361868375,qG5,-70005250,qG6,qG7] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,band.xx,band.cap,fee,pp,cc73,dp131,jh1v0,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17*x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
            · apply lt_of_not_ge;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,xr,sr,(P:ℚ),cr,joint,(17*x 6 / 20)] 25 692520951317109 [XF,Qa,Qk,QB,Wd,Wt,Wl,Wo,WR,Xj,Qgs,QLq,QkZ,Qbi,Ys,YN,Q5P,B2,Ya,WE,Wa,Yb] [505571464000,545904,qD5,qD6,105546500,100165375,qE5,135431000,qE5,qO4,7471125,qM4,qM5,qJ7,103251625,qP5,qW0,-433479000,465120000,qG5,qO4,qG6,qG7] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,band.xx,fee,pp,mn,cc73,dp131,jh1v1,jh1v2,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17*x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
            · apply lt_of_not_ge;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,xr,sr,(P:ℚ),cr,joint,(17*x 6 / 20)] 25 942675829497609 [XF,Qa,Qk,QB,Wd,Wt,Wl,Xx,Wo,ZO,Qgs,QLq,QkZ,Qbi,Ys,YN,J4,Ya,WE,Wa,Yb] [427295272000,545904,qD5,qD6,15893000,107636500,137521000,15893000,216739500,137521000,29884500,qM4,qM5,qJ7,103251625,qP5,qW0,465120000,qG5,-216739500,qG6,qG7] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p17,band.xx,fee,pp,mn,cc73,dp131,jh1v2,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17*x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
            · apply lt_of_not_ge;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,cr,xr,sr,joint,(P:ℚ),(17*x 6 / 20)] 25 6911664068355880157 [XF,Qa,Qk,QB,Wd,Wt,Wl,Wo,WR,Xj,QcN,QfR,Qso,YO,QvX,Qbi,WjV,J5,Ya,WE,Wa,Yb] [227288095327000,qF3,qC0,qD7,qC1,qC2,qA2,qC3,qA2,qA6,qD8,28246445000,qD9,qE0,190000,qM6,1060325054500,-4252909598000,qC4,qC9,qA6,qD0,qD1] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,band.cc,band.xx,fee,Join70P128u76big,pp,mn,jh1v1,jh1v2,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17*x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
            · apply lt_of_not_ge;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,xr,joint,sr,(P:ℚ),cr,(17*x 6 / 20)] 25 691705142494859 [XF,Qa,Qk,QB,Wd,Wt,Wl,Xx,Wo,WR,Xj,Qgs,Qge,Qso,QER,YF,Yr,B3,Ya,WE,Wa,Yb] [384187649500,545904,qD5,qD6,105546500,100165375,qE5,135431000,10236250,qE5,qO4,7471125,qM4,103251625,qM5,qJ7,qP5,qW0,361868375,qG5,-70005250,qG6,qG7] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,band.xx,band.cap,fee,pp,cc73,dp131,jh1v2,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17*x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
            · apply lt_of_not_ge;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,cr,xr,sr,joint,(P:ℚ),(17*x 6 / 20)] 25 6914815992756312157 [XF,Qa,Qk,QB,Wd,Wt,Wl,Wo,WR,Xj,QcN,QfR,Qso,YO,QvX,Qbi,Xdz,J6,Ya,WE,Wa,Yb] [470896766891000,qF3,qC0,qD7,qC1,qC2,qA2,qC3,qA2,qA6,qD8,28246445000,qD9,qE0,190000,qM6,1060325054500,-4252909598000,qC4,qC9,qA6,qD0,qD1] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,band.cc,band.xx,fee,Join70P128u76big,pp,mn,jh1v1,jh1v2,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17*x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
            · apply lt_of_not_ge;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,xr,joint,sr,(P:ℚ),cr,(17*x 6 / 20)] 25 691366433695859 [XF,Qa,Qk,QB,Wd,Wt,Wl,Xx,Wo,WR,Xj,Qgs,Qge,Qso,QER,YF,Yr,Vur,Ya,WE,Wa,Yb] [299510449750,545904,qD5,qD6,105546500,100165375,qE5,135431000,10236250,qE5,qO4,7471125,qM4,103251625,qM5,qJ7,qP5,qW0,361868375,qG5,-70005250,qG6,qG7] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,band.xx,band.cap,fee,pp,cc73,dp131,jh1v2,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17*x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
            · apply lt_of_not_ge;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,cr,xr,sr,(P:ℚ),joint,(17*x 6 / 20)] 25 691614384614109 [XF,Qa,Qk,QB,Wd,Wt,Wl,Xx,Wo,WR,Xj,QcN,QfR,Qso,QER,Js,J7,J8,Ya,WE,Wa,Yb] [44611240000,545904,qD5,qD6,105546500,100165375,qE5,135431000,2446250,qE5,qO4,7471125,3895000,qM4,qM5,1068750,qW0,125413375,232560000,qG5,-62215250,qG6,qG7] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,band.cc,band.xx,fee,pp,dp131,jh2v0,jh1v1,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17*x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
            · linarith only[jh2v0,jh1v0]
          · apply lt_of_not_ge;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,cr,xr,sr,joint,(P:ℚ),(17*x 6 / 20)] 25 8091102035946931071754507 [XF,Qa,Qk,QB,Wd,Wt,Wl,Xx,Wo,WR,Xj,QcN,QfR,Qso,JY,QvX,J9,Ba,Ya,WE,Wa,Yb] [163546895173869534375,6416713636895328,8208145284942414400,870401951132999200,1247165573237512000,1184608066603082000,580598927686472000,1592313652618432000,19178543168692000,580598927686472000,-690296158761840000,86287019845230000,39051483912328000,17009359654668000,30615632406666000,13501024000,15996897945948000,186207181836000,7122426023686375,460390558007936000,-709474701930532000,671532536602560000,-23019527900396800] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,band.cc,band.xx,fee,prP128tall84,pp,dp131,jh2v0,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17*x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
          · apply lt_of_not_ge;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,xr,sr,(P:ℚ),cr,(17*x 6 / 20)] 24 386835958570397 [XF,Qa,Qk,QB,Wd,Wt,Wl,Xx,Wo,WR,Xj,Qgs,QLq,QkZ,Ys,Jd,Bb,QwC,WE,Wa,Bc] [2581481600,306848,431582400,40351200,60512900,57206975,29437100,76381400,6802000,29437100,-31737000,3967125,648850,1646350,5840600,2367400,1900,58297900,22016000,-38539000,32349400,-1100800] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,band.xx,fee,pp,cc73,dp160d,jh2v0,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17*x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
      · have p73:(P:ℚ)=256:=by exact_mod_cast ep73
        have fine73:=band.fine256 (by omega)
        have dz148:=prices ⟨14803956828292252,2199737959605672,-35195807353690752,8675854391027740,8922049285817636,-17597903676845376,-5714229980198796,0,822823355635462,13190346467295608,0,1103909624972048,-4251138356733406,0,166465000477489,324481758394654,435305513273248⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide),ep73];exact (BillPJoin73h256z148 (by omega))⟩
        norm_num[Line53.total,Line53.offset] at dz148
        have dp132:=prices ⟨891392,891392,-2183168,534412,557172,-1091584,-356980,0,58188,1291776,0,0,-265642,0,10387,22338,26180⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide),ep73];exact BillPJoin73h256p132⟩
        norm_num[Line53.total,Line53.offset] at dp132
        refine ⟨?_,?_,?_,?_⟩
        · rcases band.p256 ep73 with ⟨jh1v0,jh1v1,jh1v2,jh1v3,jh1v4⟩|⟨jh1v0,jh1v1,jh1v2,jh1v3⟩|⟨jh1v0,jh1v1⟩|⟨jh1v0,jh1v1,jh1v2⟩|⟨jh1v0,jh1v1,jh1v2⟩|⟨jh1v0,jh1v1,jh1v2⟩|jh1v0
          · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,(P:ℚ),sr,cr,joint,xr] 24 690781830135685 [XF,Qa,Qk,QB,Wd,Wt,Wl,Xx,Wo,WR,Xj,QGj,QLq,Zul,Bd,Yg,Ye,QUx,Qeo,WE,Wa] [339223168000,545792,946073600,250188800,88980500,83514875,qI3,qD2,877023500,qI3,-89245000,11155625,418396500,6545000,-841986500,500,645888000,29094000,11169000,436633600,-966268500,qD2] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,band.mn,fee,p73,dp132,jh1v1,jh1v3,jh1v4,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
          · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,xr,(P:ℚ),sr,cr,joint] 24 1409120523563277 [XF,Qa,Qk,Wd,Wt,Wl,Xx,Wo,WR,ZO,Xj,Qgs,Yc,Qso,Yf,Yh,Ji,Yx,Qeo,WE,Wa] [445653888000,818688,1419110400,375283200,136394875,141609000,22443500,1290405000,141609000,-44887000,44490250,5610875,4188375,623406375,9817500,-1254603000,750,968832000,43641000,654950400,-1335292000,200404500] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.r0,band.xx,band.mn,fee,p73,dp132,jh1v1,jh1v3,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
          · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,xr,(P:ℚ),sr,cr,joint] 24 690327664056685 [XF,Qa,Qk,QB,Wd,Wt,Wl,Xx,Wo,WR,Xj,Qgs,Yc,Qso,Yd,Yf,Yh,Jj,Qeo,WE,Wa] [227346688000,545792,946073600,250188800,88980500,83514875,qI3,qD2,831176000,qI3,-89245000,11155625,2792250,401057250,6545000,14547000,-836402000,500,645888000,436633600,-920421000,qD2] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,band.xx,band.mn,fee,cc73,p73,dp132,jh1v1,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
          · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,xr,(P:ℚ),sr,cr,joint] 24 690084810168685 [XF,Qa,Qk,QB,Wd,Wt,Wl,Xx,Wo,WR,Xj,Qgs,Yc,Qso,Yd,Yf,Yh,Y0,Qeo,WE,Wa] [166633216000,545792,946073600,250188800,88980500,83514875,qI3,qD2,831176000,qI3,-89245000,11155625,2792250,401057250,6545000,14547000,-836402000,500,645888000,436633600,-920421000,qD2] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,band.xx,band.mn,fee,cc73,p73,dp132,jh1v2,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
          · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,xr,sr,cr,(P:ℚ),joint] 24 697161513207685 [XF,Qa,Qk,QB,Wd,Wt,Wl,Xx,Wo,WR,Xj,Qgs,QLq,YD,QRu,YU,XFl,YG,Qeo,WE,Wa] [914316160000,545792,946073600,250188800,88980500,83514875,qI3,qD2,29061500,qI3,-89245000,11155625,2792250,6545000,14547000,-34287500,500,401057250,645888000,436633600,-118306500,qD2] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,band.xx,fee,cc73,p73,dp132,jh1v0,jh1v2,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
          · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,xr,sr,cr,(P:ℚ),joint] 24 700446974199685 [XF,Qa,Qk,QB,Wd,Wt,Wl,Xx,Wo,WR,Xj,Qgs,QLq,YD,QRu,YU,Q2x,YG,Qeo,WE,Wa] [1324998784000,545792,946073600,250188800,88980500,83514875,qI3,qD2,29061500,qI3,-89245000,11155625,2792250,6545000,14547000,-34287500,500,401057250,645888000,436633600,-118306500,qD2] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,band.xx,fee,cc73,p73,dp132,jh1v0,jh1v2,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
          · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,xr,sr,cr,joint,(P:ℚ)] 24 2048373625428357497 [XF,Qa,Qk,Wd,Wt,Wl,Xx,Wo,WR,ZO,Xj,Qgs,QLq,Yo,Yi,Jp,Bx,QNa,Qeo,WE,Wa] [503821613040000,1179414048,11885246400,5930575200,196969316000,209260848000,30116368000,28537995375,209260848000,-60232736000,64995176000,7529092000,5945616000,14264592000,96000,28543776000,-68978784000,5877353250,869045592000,943415942400,-88770731375,290097072000] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.r0,band.xx,fee,Join70P128u76big,cc73,p73,fine73,jh1v0,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
        · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,cr,xr,joint,sr,(P:ℚ)] 24 11132884272919509770801757 [Qks,Qa,Qk,QB,Wd,Wt,Wl,Xx,Wo,WR,Xj,QcN,QfR,QE6,QtF,Jp,Y1,Qh6,WE,Wa] [3788525511791322845600,8798951838422688,7714620844264051984,2877257251164218976,1454684850232085500,1337663887048347125,qF4,qE1,259532357803911000,qF4,-1428557495049699000,178569686881212375,qE6,40560219799331750,6595173233647804000,108826378318312000,-83232500238744500,500,7162346796476068032,-1688089852853610000,qE1] rfl (by decide +kernel) ⟨gate.short63,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,band.cc,band.xx,band.cap,fee,p73,dz148,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
        · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,cr,xr,joint,sr,(P:ℚ)] 24 3709534877574863038461293 [XF,Qa,QB,Wd,Wt,Wl,Xx,Wo,WR,Xj,QcN,QfR,QE6,QtF,Jp,Y1,Qhw,WE,Wa] [1524035147805957876000,2932983946140896,2479132644460984400,290936970046417100,267532777409669425,qF5,qE7,51906471560782200,qF5,-285711499009939800,35713937376242475,qF6,8112043959866350,1319034646729560800,21765275663662400,-16646500047748900,100,1173193578456358400,-337617970570722000,qE7] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,band.cc,band.xx,band.cap,fee,p73,dz148,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
        · rcases band.p256 ep73 with ⟨jh1v0,jh1v1,jh1v2,jh1v3,jh1v4⟩|⟨jh1v0,jh1v1,jh1v2,jh1v3⟩|⟨jh1v0,jh1v1⟩|⟨jh1v0,jh1v1,jh1v2⟩|⟨jh1v0,jh1v1,jh1v2⟩|⟨jh1v0,jh1v1,jh1v2⟩|jh1v0
          · apply lt_of_not_ge;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,(P:ℚ),sr,cr,joint,xr,(17*x 6 / 20)] 25 6908301066564078157 [XF,Qa,Qk,QB,Wd,Wt,Wl,Xx,Wo,WR,Xj,QGj,QLq,Yj,Zul,Yg,Ye,QUx,Ya,WE,Wa,Yb] [171994995391000,qF3,qC0,qD7,qC1,qC2,qA2,qC3,2310044769000,qA2,qA6,qD8,1100338864500,qE0,190000,-2224212459000,qC4,qS5,47069460000,qC9,-2883072952000,qD0,qD1] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,band.mn,fee,Join70P128u76big,p73,jh1v1,jh1v3,jh1v4,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17*x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
          · apply lt_of_not_ge;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,xr,(P:ℚ),sr,cr,joint,(17*x 6 / 20)] 25 37910193071307013077 [XF,Qa,Qk,QB,Wd,Wt,Wl,Xx,Wo,WR,Xj,Qgs,Yc,Qso,By,Yf,Ji,Yx,Ya,WE,Wa,Yb] [11247046766000,30069246988,26602351359400,191598919700,5893247840500,5603466121375,2851758707500,7465652077000,12289582509000,2851758707500,-3144808473000,393101059125,64565657500,5973897417000,154957635000,190000,-12076926244000,16322209730000,619839850000,2157414296000,-15434390982000,3150823485000,-107870714800] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,band.xx,band.mn,fee,Join70P128u89big,p73,jh1v1,jh1v3,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17*x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
          · apply lt_of_not_ge;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,xr,(P:ℚ),sr,cr,joint,(17*x 6 / 20)] 25 153824864801926933 [XF,Qa,Qk,QB,Wd,Wt,Wl,Xx,Wo,WR,Xj,Qgs,Yc,Qso,Yd,Yf,Yh,Jj,Ya,WE,Wa,Yb] [43787654912000,121711616,180696780800,25514470400,23735323500,22670297125,qG8,30157629000,48397368000,qG8,-12844611000,1605576375,265263750,22818262750,621775000,1381965000,-48893838000,47500,61359360000,8732672000,-61241979000,12692285000,-436633600] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,band.xx,band.mn,fee,cc73,p73,dp132,jh1v1,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17*x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
          · apply lt_of_not_ge;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,xr,(P:ℚ),sr,cr,joint,(17*x 6 / 20)] 25 153801793682566933 [XF,Qa,Qk,QB,Wd,Wt,Wl,Xx,Wo,WR,Xj,Qgs,Yc,Qso,Yd,Yf,Yh,Y0,Ya,WE,Wa,Yb] [38019875072000,121711616,180696780800,25514470400,23735323500,22670297125,qG8,30157629000,48397368000,qG8,-12844611000,1605576375,265263750,22818262750,621775000,1381965000,-48893838000,47500,61359360000,8732672000,-61241979000,12692285000,-436633600] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,band.xx,band.mn,fee,cc73,p73,dp132,jh1v2,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17*x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
          · apply lt_of_not_ge;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,xr,sr,cr,(P:ℚ),joint,(17*x 6 / 20)] 25 153786586801602381 [Qks,Qa,Qk,QB,Wd,Wt,Wl,Xx,Wo,WR,Xj,Qgs,QLq,Qbi,YD,QRu,YU,YG,Ya,WE,Wa,Yb] [5465588103680,121711616,177976113152,23889207296,23803445260,22741110525,11610136580,30164001800,46000657600,11610136580,-12721113080,1590139135,259009110,607114200,21652456430,1349379720,-3180508500,46380,59912570880,8885493760,-58721770680,12393014280,-444274688] rfl (by decide +kernel) ⟨gate.short63,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,band.xx,fee,mn,cc73,p73,dp132,jh1v2,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17*x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
          · apply lt_of_not_ge;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,xr,sr,cr,(P:ℚ),joint,(17*x 6 / 20)] 25 153786586801602381 [Qks,Qa,Qk,QB,Wd,Wt,Wl,Xx,Wo,WR,Xj,Qgs,QLq,Qbi,YD,QRu,YU,YG,Ya,WE,Wa,Yb] [5465588103680,121711616,177976113152,23889207296,23803445260,22741110525,11610136580,30164001800,46000657600,11610136580,-12721113080,1590139135,259009110,607114200,21652456430,1349379720,-3180508500,46380,59912570880,8885493760,-58721770680,12393014280,-444274688] rfl (by decide +kernel) ⟨gate.short63,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,band.xx,fee,mn,cc73,p73,dp132,jh1v2,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17*x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
          · apply lt_of_not_ge;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,xr,sr,cr,(P:ℚ),joint,(17*x 6 / 20)] 25 154204286375379933 [XF,Qa,Qk,QB,Wd,Wt,Wl,Xx,Wo,WR,Xj,Qgs,QLq,YD,QRu,Jq,YU,QNa,Ya,WE,Wa,Yb] [33824050304000,121711616,180696780800,25514470400,23735323500,22670297125,qG8,30157629000,2641000000,qG8,-12844611000,1605576375,265263750,621775000,1381965000,-3257312500,239685000,47500,22818262750,8732672000,-15485611000,12692285000,-436633600] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,band.xx,fee,cc73,p73,fine73,dp132,jh1v0,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17*x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
      · have p73:(P:ℚ)=512:=by exact_mod_cast ep73
        have fine73:=band.fine512 (by omega)
        have dz148:=prices ⟨14803956828292252,2199737959605672,-35195807353690752,8675854391027740,8922049285817636,-17597903676845376,-5714229980198796,0,822823355635462,13190346467295608,0,1103909624972048,-4251138356733406,0,166465000477489,324481758394654,435305513273248⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide),ep73];exact (BillPJoin73h256z148 (by omega))⟩
        norm_num[Line53.total,Line53.offset] at dz148
        refine ⟨?_,?_,?_,?_⟩
        · rcases band.p512 ep73 with ⟨jh1v0,jh1v1,jh1v2,jh1v3,jh1v4⟩|⟨jh1v0,jh1v1,jh1v2,jh1v3⟩|⟨jh1v0,jh1v1⟩|⟨jh1v0,jh1v1,jh1v2⟩|jh1v0
          · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,(P:ℚ),sr,cr,joint,xr] 24 30984166704446053 [XF,Qa,Qk,QB,Wd,Wt,Wl,Xx,Wo,WR,Xj,QGj,QLq,Yj,Y2,Yg,Ye,QUx,Qeo,WE,Wa] [997477625000,24571126,247609300,123553650,4062198500,3765010875,297402500,qP6,38798523000,297402500,-3962981000,495372625,18823645500,297179000,2000,-37895025000,31345884000,1189324000,495468000,19654498800,-42761504000,qP6] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,band.mn,fee,Join70P128u76big,p73,jh1v1,jh1v3,jh1v4,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
          · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,xr,sr,cr,joint,(P:ℚ)] 24 9007271098586815775130561 [WfP,Qau,Qi3,Qa,Wd,Wt,Wl,Xx,Wo,WR,ZO,Xj,Qgs,QLq,JC,Yp,QT4,JD,Ye,Qeo,WE,Wa] [140581080071413987012,2145388815984,3547635271384,472575582801986536,1894143399022847272,1344411813432427981,926223235102494756,133313909026572612,269155280352471372,926223235102494756,-266627818053145224,287686345268555382,33328477256643153,26312488066698450,63150048791024592,77430948312,-52625556865509240,-3973174606088120256,6651887112885203328,11614646118347415600,4115605231072544504,-535783098405616596,1284059290100794140] rfl (by decide +kernel) ⟨gate.cross13,gate.cross15,b.hz,b.n0,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.r0,band.xx,fee,Join70P128u89tiny,p73,jh1v0,jh1v1,jh1v3,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
          · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,xr,sr,cr,joint,(P:ℚ)] 24 31253226964552053 [XF,Qa,Qk,QB,Wd,Wt,Wl,Xx,Wo,WR,Xj,Qgs,QLq,Yo,Yi,Yp,JE,Bz,Qeo,WE,Wa] [31555356073000,24571126,247609300,123553650,4062198500,3765010875,297402500,qP6,655764000,297402500,-3962981000,495372625,123867000,297179000,2000,594662000,-1437058000,-18105116500,31345884000,19654498800,-4618745000,qP6] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,band.xx,fee,Join70P128u76big,cc73,p73,jh1v0,jh1v1,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
          · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,xr,sr,cr,joint,(P:ℚ)] 24 1001561344840906665 [XF,Qa,Qk,QB,Wd,Wt,Wl,Xx,Wo,WR,Xj,Qgs,QLq,Yo,Yi,Yp,YH,WEO,Qeo,WE,Wa] [781526923936000,786276032,7923497600,3953716800,129990352000,120480348000,9516880000,193398048000,20004889125,9516880000,-126815392000,15851924000,3963744000,9509728000,64000,19029184000,-45985856000,1959117750,-579363728000,628943961600,-146820281125,193398048000] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,band.xx,fee,Join70P128u76big,cc73,p73,fine73,jh1v0,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
          · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,xr,sr,cr,joint,(P:ℚ)] 24 4109355514588335993 [XF,Qa,Qk,Wd,Wt,Wl,Xx,Wo,WR,ZO,Xj,Qgs,QLq,Yo,Yi,Yp,YH,QNa,Qeo,WE,Wa] [4124386144224000,2358828096,23770492800,11861150400,393938632000,qS6,60232736000,60014667375,qS6,-120465472000,129990352000,15058184000,11891232000,28529184000,192000,57087552000,-137957568000,5877353250,1738091184000,1886831884800,-180480139375,580194144000] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.r0,band.xx,fee,Join70P128u76big,cc73,p73,fine73,jh1v0,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
        · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,cr,xr,joint,sr,(P:ℚ)] 24 11133054733079998719537757 [Qks,Qa,Qk,QB,Wd,Wt,Wl,Xx,Wo,WR,Xj,QcN,QfR,QE6,QtF,Yp,Y1,Qh6,WE,Wa] [3809833031852441437600,8798951838422688,7714620844264051984,2877257251164218976,1454684850232085500,1337663887048347125,qF4,qE1,259532357803911000,qF4,-1428557495049699000,178569686881212375,qE6,40560219799331750,6595173233647804000,108826378318312000,-83232500238744500,500,7162346796476068032,-1688089852853610000,qE1] rfl (by decide +kernel) ⟨gate.short63,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,band.cc,band.xx,band.cap,fee,p73,dz148,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
        · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,cr,xr,joint,sr,(P:ℚ)] 24 3709568969606960828208493 [XF,Qa,QB,Wd,Wt,Wl,Xx,Wo,WR,Xj,QcN,QfR,QE6,QtF,Yp,Y1,Qhw,WE,Wa] [1528296651818181594400,2932983946140896,2479132644460984400,290936970046417100,267532777409669425,qF5,qE7,51906471560782200,qF5,-285711499009939800,35713937376242475,qF6,8112043959866350,1319034646729560800,21765275663662400,-16646500047748900,100,1173193578456358400,-337617970570722000,qE7] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,band.cc,band.xx,band.cap,fee,p73,dz148,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
        · rcases band.p512 ep73 with ⟨jh1v0,jh1v1,jh1v2,jh1v3,jh1v4⟩|⟨jh1v0,jh1v1,jh1v2,jh1v3⟩|⟨jh1v0,jh1v1⟩|⟨jh1v0,jh1v1,jh1v2⟩|jh1v0
          · apply lt_of_not_ge;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,(P:ℚ),sr,cr,joint,xr,(17*x 6 / 20)] 25 6912856253680110157 [XF,Qa,Qk,QB,Wd,Wt,Wl,Xx,Wo,WR,Xj,QGj,QLq,Yj,Y2,Yg,Ye,QUx,Ya,WE,Wa,Yb] [741393384895000,qF3,qC0,qD7,qC1,qC2,qA2,qC3,2310044769000,qA2,qA6,qD8,1100338864500,qE0,190000,-2224212459000,qC4,qS5,47069460000,qC9,-2883072952000,qD0,qD1] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,band.mn,fee,Join70P128u76big,p73,jh1v1,jh1v3,jh1v4,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17*x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
          · apply lt_of_not_ge;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,xr,(P:ℚ),sr,cr,joint,(17*x 6 / 20)] 25 6911245832188770157 [XF,Qa,Qk,QB,Wd,Wt,Wl,Xx,Wo,WR,Xj,Qgs,Yc,Qso,Yk,YV,JF,Yx,Ya,WE,Wa,Yb] [351155512675000,qF3,qC0,qD7,qC1,qC2,qA2,qC3,2239440579000,qA2,qA6,qD8,qD9,1088571499500,qE0,190000,-2200677729000,qC4,qS5,qC9,-2812468762000,qD0,qD1] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,band.xx,band.mn,fee,Join70P128u76big,p73,jh1v1,jh1v3,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17*x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
          · apply lt_of_not_ge;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,cr,xr,(P:ℚ),sr,joint,(17*x 6 / 20)] 25 6910094884044110157 [XF,Qa,Qk,QB,Wd,Wt,Wl,Xx,Wo,WR,Xj,QcN,QfR,Yu,QtF,JH,Y3,Jr,Ya,WE,Wa,Yb] [92936011535000,qF3,qC0,qD7,qC1,qC2,qA2,qC3,2126454799000,qA2,qA6,qD8,28246445000,qD9,1060325054500,qE0,190000,-2144184839000,qC4,qC9,-2699482982000,qD0,qD1] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,band.cc,band.xx,band.mn,fee,Join70P128u76big,p73,jh1v1,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17*x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
          · apply lt_of_not_ge;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,xr,sr,cr,joint,(P:ℚ),(17*x 6 / 20)] 25 221628013336133915993 [XF,Qa,Qk,QB,Wd,Wt,Wl,Xx,Wo,WR,Xj,Qgs,QLq,Yo,Yi,Yp,YH,WEO,Ya,WE,Wa,Yb] [27313259359328000,175327256896,131573076284800,2891378942400,34362122096000,32672491764000,qC8,43530573024000,1900464466875,qC8,-18336901856000,2292112732000,376555680000,903424160000,6080000,1807772480000,-4368656320000,qI4,-33026515504000,12578879232000,-20237366322875,18372814560000,-628943961600] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,band.xx,fee,Join70P128u76big,cc73,p73,fine73,jh1v0,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17*x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
          · apply lt_of_not_ge;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,xr,sr,cr,joint,(P:ℚ),(17*x 6 / 20)] 25 221898566551142683993 [XF,Qa,Qk,QB,Wd,Wt,Wl,Xx,Wo,WR,Xj,Qgs,QLq,Yo,Yi,Yp,YH,QNa,Ya,WE,Wa,Yb] [61132411235424000,175327256896,131573076284800,2891378942400,34362122096000,32672491764000,qC8,43530573024000,1900464466875,qC8,-18336901856000,2292112732000,376555680000,903424160000,6080000,1807772480000,-4368656320000,qI4,33026515504000,12578879232000,-20237366322875,18372814560000,-628943961600] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,band.xx,fee,Join70P128u76big,cc73,p73,fine73,jh1v0,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17*x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
      · have p73:(P:ℚ)=1024:=by exact_mod_cast ep73
        have fine73:=band.fine512 (by omega)
        have dz148:=prices ⟨14803956828292252,2199737959605672,-35195807353690752,8675854391027740,8922049285817636,-17597903676845376,-5714229980198796,0,822823355635462,13190346467295608,0,1103909624972048,-4251138356733406,0,166465000477489,324481758394654,435305513273248⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide),ep73];exact (BillPJoin73h256z148 (by omega))⟩
        norm_num[Line53.total,Line53.offset] at dz148
        refine ⟨?_,?_,?_,?_⟩
        · rcases band.p1024 ep73 with ⟨jh1v0,jh1v1,jh1v2,jh1v3,jh1v4⟩|jh1v0
          · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,(P:ℚ),sr,cr,joint,xr] 24 227531613458661824165 [Qau,Qi3,Qa,Qk,QB,Wd,Wt,Wl,Xx,Wo,WR,Xj,QGj,QLq,Yj,Y4,Yg,Ye,QUx,Qeo,WE,Wa] [104111681435761160,196569008,16810384995152,5457915556640,2706383470128,29718426771828,44354632274999,2175751484820,44214710083272,283844096892504,2175751484820,-28992566622888,3624070827861,137710929283884,2174116392792,14631696,-277234242856200,229321722769632,8700913606752,3624768576864,142573978874320,-312836663515392,44214710083272] rfl (by decide +kernel) ⟨gate.cross15,b.hz,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,band.mn,fee,Join70P128u76big,p73,jh1v1,jh1v3,jh1v4,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
          · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,xr,sr,cr,joint,(P:ℚ)] 24 4095682145807535993 [XF,Qa,Qk,Wd,Wt,Wl,Xx,Wo,WR,ZO,Xj,Qgs,QLq,Yo,Yi,JI,YH,Q2x,Qeo,WE,Wa] [2415215046624000,2358828096,23770492800,11861150400,393938632000,qS6,60232736000,60014667375,qS6,-120465472000,129990352000,15058184000,11891232000,28529184000,192000,57087552000,-137957568000,5877353250,1738091184000,1886831884800,-180480139375,580194144000] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.r0,band.xx,fee,Join70P128u76big,cc73,p73,fine73,jh1v0,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
        · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,xr,(P:ℚ),sr,cr,joint] 24 17166589139978541207297163779407193 [XF,QB,Wd,Wt,Wl,Xx,Wo,WR,Xj,Qgs,Yc,Qso,Yk,Y5,YI,Yd,YW,Yq,Qh6,WE,Wa] [359820855334552445369478041600,13591149857530393208509696,2243793687357099627609988800,2063909057405978321509058000,128897358737663811958990400,qY2,12839138585750090966776873075,128897358737663811958990400,-2211441941335216582342934400,276430242666902072792866800,61154614350601599335668800,6268673501609858118361811200,169876879344457041909484800,143798642007092243200,337784796459466796800,32152179860723040000,304598464699080776380896000,-13270875985572678505069388800,14358778455262084334887450,10765778039712866256182233600,-15050580527085307549119807475,qY2] rfl (by decide +kernel) ⟨gate.wr72,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,band.xx,band.mn,fee,Join70P128u76big,mark1,p0,cc73,p73,fine73,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
        · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,xr,(P:ℚ),sr,cr,joint] 24 119240031266271159426854345 [XF,Qa,QB,Wd,Wt,Wl,Xx,Wo,WR,Xj,Qgs,Yc,Qso,Yd,YW,Yq,Y6,Qhw,WE,Wa] [93748470204871518233600,93855486276508672,79332244622751500800,9309983041485347200,8561048877109421600,561126904831107200,13881367025644384000,86038004647926622825,561126904831107200,-9142767968318073600,1142845996039759200,259585406715723200,41550850010837576000,696488821237196800,1316517369016739200,-86267422761236595200,82439665420597550,3200,37542194510603468800,-95180772616244696425,13881367025644384000] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,band.xx,band.mn,fee,cc73,p73,fine73,dz148,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
        · rcases band.p1024 ep73 with ⟨jh1v0,jh1v1,jh1v2,jh1v3,jh1v4⟩|jh1v0
          · apply lt_of_not_ge;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,(P:ℚ),sr,cr,joint,xr,(17*x 6 / 20)] 25 6921966627912174157 [XF,Qa,Qk,QB,Wd,Wt,Wl,Xx,Wo,WR,Xj,QGj,QLq,Yj,Y4,Yg,Ye,QUx,Ya,WE,Wa,Yb] [1880190163903000,qF3,qC0,qD7,qC1,qC2,qA2,qC3,2310044769000,qA2,qA6,qD8,1100338864500,qE0,190000,-2224212459000,qC4,qS5,47069460000,qC9,-2883072952000,qD0,qD1] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,band.mn,fee,Join70P128u76big,p73,jh1v1,jh1v3,jh1v4,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17*x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
          · apply lt_of_not_ge;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,xr,sr,cr,joint,(P:ℚ),(17*x 6 / 20)] 25 221645907352420635993 [XF,Qa,Qk,QB,Wd,Wt,Wl,Xx,Wo,WR,Xj,Qgs,QLq,Yo,Yi,JI,YH,Q2x,Ya,WE,Wa,Yb] [29550011395168000,175327256896,131573076284800,2891378942400,34362122096000,32672491764000,qC8,43530573024000,1900464466875,qC8,-18336901856000,2292112732000,376555680000,903424160000,6080000,1807772480000,-4368656320000,qI4,33026515504000,12578879232000,-20237366322875,18372814560000,-628943961600] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,band.xx,fee,Join70P128u76big,cc73,p73,fine73,jh1v0,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17*x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
      · have p73:(P:ℚ)=2048:=by exact_mod_cast ep73
        have fine73:=band.fine2048 (by omega)
        have dz148:=prices ⟨14803956828292252,2199737959605672,-35195807353690752,8675854391027740,8922049285817636,-17597903676845376,-5714229980198796,0,822823355635462,13190346467295608,0,1103909624972048,-4251138356733406,0,166465000477489,324481758394654,435305513273248⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide),ep73];exact (BillPJoin73h256z148 (by omega))⟩
        norm_num[Line53.total,Line53.offset] at dz148
        refine ⟨?_,?_,?_,?_⟩
        · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,xr,(P:ℚ),sr,cr,joint] 24 4020951910445519657 [XF,Qa,Qk,QB,Wd,Wt,Wl,Xx,Wo,WR,Xj,Qgs,Yc,Qso,Yk,Yd,YE,Yv,Qeo,WE,Wa] [6490070575744000,3145104128,31693990400,15814867200,519961408000,481921392000,38067520000,773592192000,4717868057125,38067520000,-507261568000,63407696000,15854976000,2317454912000,38038912000,256000,76116736000,-4818853248000,1959117750,2515775846400,-5225129625125,773592192000] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,band.xx,band.mn,fee,Join70P128u76big,cc73,p73,fine73,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
        · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,xr,(P:ℚ),sr,cr,joint] 24 104172163474355994952439785 [XF,Qa,QB,Wd,Wt,Wl,Xx,Wo,WR,Xj,Qgs,Yc,Qso,Y5,YI,Yd,YE,Yv,Qh6,WE,Wa] [145841457878231204187200,81664624730513792,35949660501773060800,13405986497365563200,12465158204449038200,828694466216142400,20055394347784360800,106177997530051224225,828694466216142400,-13298815700837595200,1662351962604699400,368935275131440800,52187684264886627200,1020758298553390400,722847088000,334869595200,1815636751461946400,-108748841352746516800,25925640675241150,64220954980967147200,-119476813230888819425,20055394347784360800] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,band.xx,band.mn,fee,mark1,p0,cc73,p73,fine73,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
        · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,xr,(P:ℚ),sr,cr,joint] 24 480305602491049234485634377 [XF,Qa,QB,Wd,Wt,Wl,Xx,Wo,WR,Xj,Qgs,Yc,Qso,Yd,YE,Yv,Y6,Qhw,WE,Wa] [858011626361613911756800,375421945106034688,317328978491006003200,37239932165941388800,34244195508437686400,2244507619324428800,55525468102577536000,344275678089837387625,2244507619324428800,-36571071873272294400,4571383984159036800,1038341626862892800,166203400043350304000,2785955284948787200,5266069476066956800,-345069691044946380800,82439665420597550,12800,150168778042413875200,-380846749963109682025,55525468102577536000] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,band.xx,band.mn,fee,cc73,p73,fine73,dz148,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
        · apply lt_of_not_ge;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,xr,(P:ℚ),sr,cr,joint,(17*x 6 / 20)] 25 887904595085275050969 [XF,Qa,Qk,QB,Wd,Wt,Wl,Xx,Wo,WR,Xj,Qgs,Yc,Qso,Yk,Yd,YE,Yv,Ya,WE,Wa,Yb] [428829511037312000,701309027584,526292305139200,11565515769600,137448488384000,130689967056000,66510810560000,174122292096000,272093156178875,66510810560000,-73347607424000,9168450928000,1506222720000,132106062016000,3613696640000,24320000,7231089920000,-281686749312000,qI4,50315516928000,-345440763602875,73491258240000,-2515775846400] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,band.xx,band.mn,fee,Join70P128u76big,cc73,p73,fine73,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17*x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
    obtain ⟨high73,area73,range73,var73⟩:=out73
    constructor
    · by_cases high71:2048≤P
      · have px71:2048≤(P:ℚ):=by exact_mod_cast high71
        have fi71:=band.fine2048 high71
        apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,xr,(P:ℚ),sr,cr,joint] 24 1529275812078003307933860409 [V2,Qj,QB,Wd,Wt,Wl,Xx,Wo,WR,Xj,Qgs,Yc,Qso,Y5,YI,Yd,Yv,BA,QBq,WE,Wa] [14564246548478018740736,1212922816287128320,947264579090068036608,200207716126019913216,183935857952862875456,11021987013666253312,qI5,1043009399898898695143,11021987013666253312,-197615852501938996736,24701981562742374592,5358902931474326784,508140181258895965696,15234082690691133952,34770754001920,3289543302656,26858505359813526272,254677477708777522,1080923403760708135424,1107811193205659113472,-1240625252400837691879,qI5] rfl (by decide +kernel) ⟨gate.short41b,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,band.xx,band.mn,fee,mark1,p0,cc73,fi71,px71,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      · have row_P128_92:=prices ⟨227275727,3000,-214840750,88521965,89050853,-44120268,-57757872,0,7442177,5000,0,15648490,-42288581,100,1611854,2800336,4591072⟩ ⟨by decide,by decide,by decide,by
          rw[ite_eq_right (by decide)]
          have hl71:P=128∨P=256∨P=512∨P=1024:=by unfold Levels53 at level;omega
          rcases hl71 with rfl|rfl|rfl|rfl
          · exact joined71x92h128
          · exact joined71x92h256
          · exact joined71x92h512
          · exact joined71x92h1024⟩
        norm_num[Line53.total,Line53.offset] at row_P128_92
        apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,cr,xr,sr,joint,(P:ℚ)] 24 31032499831429716302330615201113 [V2,Qau,Qi3,Qj,QB,Wd,Wt,Wl,Xx,Wo,WR,Xj,QcN,QfR,Qso,QLm,QvX,JJ,BB,QBq,WE,Wa] [110186346486853999084992363520,17772985935798664620480,6722586423621424896,574908868361680635681024,17457646496094787407680,4017224519581473824914144,4141480550006389577561432,162599591631247640187680,5962351428160594568738560,732880907247549492256599,162599591631247640187680,-3890253817158241487648832,486281727144780185956104,250632600137583898326496,94308088074253353516608,309229118943676841664512,9470128880478008210,217131335687669097530368,3397226418880,134704985398951232,30613013606516525294293568,-4623134724405790979905431,5962351428160594568738560] rfl (by decide +kernel) ⟨gate.short41b,gate.cross15,b.hz,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,band.cc,band.xx,fee,fine64,pp,p0,row_P128_92,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · exact high73
    · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,cr,xr,sr,(P:ℚ)] 23 103207062319064883491 [Qa,Qk,Qj,QB,Wd,Wt,Wl,Xx,Wo,WR,Xj,QaC,QcN,QfR,Qso,QER,Qbi,Y7,JK,WE,Wa] [115338579106884600,65871136754676,402764039437,38844674256344,9551403000000,6142016562500,1546880750000,17740751750000,81862779500000,1546880750000,-16378697500000,2047337187500,77975133,1180843750000,525591750000,701574750000,451476500000,40513492500000,500000,18287835311243,-98241477000000,17740751750000] rfl (by decide +kernel) ⟨b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,gate.cross3,band.cc,band.xx,fee,pp,mn,p1,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · exact area73
    · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,(P:ℚ),joint,cr,xr,sr] 24 9824836600836695481348304814726021849521197 [Qa,Wd,Wt,Wl,Xx,Wo,WR,ZO,Xj,Qkh,Qge,Qfz,Qlk,Wa6,QaC,JL,YX,YJ,JM,Qzh,WE,Wa] [843624489771825507335860884058327099080,2315003033965571608769922032332122204,650545337704053432809898249142970515,qL7,105882520004294037723125418699389396,4031100447804755271314566147867488,qL7,-211765040008588075446250837398778792,215091985869418241049180831785902132,26470630001073509430781354674847349,35109517472705968943497085044253112,109523400237220594454739472489434720,44146952252915323070062429658983284,18733587466182688194236443594660008,48901478168377149550639012064381508,7116096043394248519225112145852,233597127927588003439570567392,58085038467671262921450358944,676819773129446182672696680,8472511129732006376031719568,793608707689545340542276043941504012,-215796140456392830717565403546646280,966250463481967001919848745842997924] rfl (by decide +kernel) ⟨b.n0,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.r0,pp,band.cap,band.cc,band.xx,fee,gate.cross3,mark0,mark1,p1,P128high0Price,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · rcases gate.crossCubic with cubicRoom|cubicPaid
      · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,(P:ℚ),joint,cr,xr,sr] 24 514929808637832513086711 [Qj,Qa,Wd,Wt,Wl,Xx,Wo,WR,ZO,Xj,Qkh,Qbi,Qfz,Qlk,Wa6,QaC,YJ,JN,Y8,WE,Wa] [671895180790318526316,39893625797729424,334184273945652612,24757241071288269,39602796280500540,17861652511413564,292116786029554872,39602796280500540,-35723305022827128,11360983845872016,4465413127853391,1611035747300424,144567180496631880,4213688848093500,1875506472067068,2503479143772396,367839178116,1784185608,5189987193689,89594957955028272,-327840091052382000,63305587894901628] rfl (by decide +kernel) ⟨b.n3,b.n0,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.r0,pp,mn,band.cc,band.xx,fee,gate.cross3,p1,cubicRoom,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,cr,xr,sr,(P:ℚ)] 23 246428075952641970245 [Qa,Qk,Qj,Wd,Wt,Wl,Xx,Wo,WR,ZO,Xj,QcN,QfR,Qso,QER,Qbi,Y7,JO,Y8,WE,Wa] [186384680143789984,158813219031013,3168926981672,27835275552464,12346694732056,19750328188960,8907792687136,145681692593728,19750328188960,-17815585374272,5665841318784,2226948171784,2101410644000,935334668832,1248511199904,803440355776,72097163037120,889792,175422715,36659415915328,-163497277968000,31571157962272] rfl (by decide +kernel) ⟨b.n0,b.n1,b.n3,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.r0,band.cc,band.xx,fee,pp,mn,p1,cubicPaid,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · apply lt_of_not_ge;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,(P:ℚ),joint,cr,xr,sr] 24 276455856328321302815857333757 [Qa,Qj,Wd,Wt,Wl,Xx,Wo,WR,ZO,Xj,Qkh,Qbi,Qge,Qfz,Qlk,Wa6,QaC,YX,YJ,JP,WE,Wa] [115437949426231057101146964,127312733086329289947528,62795458268191067347536,16400977562379001924451,24295895710434181884420,9799585003718355109636,150904305529703203852488,24295895710434181884420,-19599170007436710219272,7096506233966397267824,2449896250929588777409,1027626797256695115576,74681849362310104230840,74359006534464000,2419234978465926547140,1062108177943766828292,1573128673490945660244,191801321232759744,1487180130689280,921696375766392,12994242790504632672744,-170503475537139914071760,38185609939583944180932] rfl (by decide +kernel) ⟨b.n0,b.n3,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.r0,pp,mn,band.cap,band.cc,band.xx,fee,gate.cross3,mark1,p1,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · exact range73
    · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,0,x 11,x 16,0,x 13,(P:ℚ),cr,xr,sr,joint] 24 3274892874585804073185948914353604472956245539156375 [Qa,Wd,QbO,WR,ZO,QMZ,Qkh,Qbi,V4,Qc1,QtF,QaC,Qau,YK,Y9,Ja,YL,Jb,JQ,WE,Wa] [19102338965255115631219041451479178410606464031024,qF0,qF7,qF8,qF1,qG9,qG1,qH0,qH1,qG2,qH2,qG3,qH8,qH9,qH6,qJ8,qK8,qL8,qK9,qG4,qF2,qF9] rfl (by decide +kernel) ⟨b.n0,b.p9,b.p13,b.p16,b.p17,b.r3,pp,mn,band.cc,band.xx,fee,gate.cross3,gate.cross15,fine64,mark0,mark1,p0,p1,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,0,x 13,(P:ℚ),cr,xr,sr,joint] 24 61951881578173218119490543 [Qi3,Qa,Qk,Qj,Wl,QbO,WR,ZO,WwO,QMZ,Qkh,Qbi,V4,Qc1,QtF,V2,Qau,YK,YL,JR,WE,Wa] [529580751217240763746000,2460835090478107000,36988372739063935132,10035341938636314066,32405305265015956130,389237118802196000,14181980603632128000,-14181980603632128000,546048466759859000,389237118802196000,957393311859124000,380830353781248000,754836535519241000,464810301861696000,190415176890624000,520574825336832000,15423658504355547,28775302453000,244072335010392000,197035776000,10393413336478158000,-7090990301816064000,10232577480714624000] rfl (by decide +kernel) ⟨b.hz,b.n0,b.n1,b.n3,b.p11,b.p13,b.p16,b.p17,b.r2,b.r3,pp,mn,band.cc,band.xx,fee,gate.short41b,gate.cross15,fine64,p0,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · exact var73
    · left
      apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,0,x 11,x 16,0,x 13,(P:ℚ),cr,xr,sr,joint] 24 3165873005102183389869502443817116867840256155604815 [Qa,Wd,QbO,WR,ZO,QMZ,Qkh,Qbi,V4,Qc1,QtF,QaC,Qau,YK,Y9,Ja,YL,Jb,QGH,WE,Wa] [5474855279802530216663232634418227771107791087079,qF0,qF7,qF8,qF1,qG9,qG1,qH0,qH1,qG2,qH2,qG3,qH8,qH9,qH6,qJ8,qK8,qL8,qK9,qG4,qF2,qF9] rfl (by decide +kernel) ⟨b.n0,b.p9,b.p13,b.p16,b.p17,b.r3,pp,mn,band.cc,band.xx,fee,gate.cross3,gate.cross15,fine64,mark0,mark1,p0,p1,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
  · rw[max_eq_right cut] at fee
    have out73:x 6≤20400∧
      x 4+x 5+x 6≤23300∧
      x 1+3*(x 4+x 5)≤343800∧
      2*x 10+4*(x 17+x 15-x 19)+x 14-5*(524288+(x 18-x 19)/2)+4*((x 18-x 19)/2)+10*(x 4+x 5)<4*x 6+17*x 6/20:=by
      have split73:P=128∨P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at level;omega
      rcases split73 with ep73|ep73|ep73|ep73|ep73
      · have p73:(P:ℚ)=128:=by exact_mod_cast ep73
        have fine73:=band.fine (by omega)
        have dp131:=prices ⟨8192,8192,-19584,4808,4984,-9792,-3384,0,656,19584,0,0,-2226,0,45,268,207⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide),ep73];exact BillPJoin73h128p131⟩
        norm_num[Line53.total,Line53.offset] at dp131
        have dp148:=prices ⟨2244672,213056,-5381504,1341540,1349212,-2690752,-903132,0,132188,2031616,0,223040,-616184,0,15446,53734,65533⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide),ep73];exact BillPJoin73h128p148⟩
        norm_num[Line53.total,Line53.offset] at dp148
        have dp160d:=prices ⟨68800,68800,-137600,34052,34748,-68800,-21820,0,2492,0,0,0,-16824,0,582,1366,1733⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide),ep73];exact BillPJoin73h128p160d⟩
        norm_num[Line53.total,Line53.offset] at dp160d
        refine ⟨?_,?_,?_,?_⟩
        · rcases band.p128 ep73 with ⟨jh1v0,jh1v1,jh1v2,jh1v3,jh1v4⟩|⟨jh1v0,jh1v1,jh1v2,jh1v3⟩|⟨jh1v0,jh1v1⟩|⟨jh1v0,jh1v1,jh1v2⟩|⟨jh1v0,jh1v1,jh1v2,jh1v3⟩|jh1v0
          · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,sr,(P:ℚ),cr,joint,xr] 24 3120920788797 [XF,Qa,Qk,QB,Wd,Wt,Wl,Xx,Wo,VnH,QDK,Qbi,Xu,JG,Yg,Ye,QUx,Qeo,WE,Wa] [4347192000,2448,4194400,1073200,1024000,200000,200000,1024000,3989000,200000,25875,11250,2118625,159750,250,4896000,164000,67000,1958400,-3989000,601000] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,fee,pp,mn,cut,dp131,jh1v1,jh1v3,jh1v4,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
          · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,xr,joint,sr,(P:ℚ),cr] 24 3113412041047 [XF,Qa,Qk,QB,Wd,Wt,Wl,Wo,Qgs,Qge,QqK,QER,Xu,Yr,Yw,WwH,QUx,Qeo,Wa] [3032953250,2448,4194400,1073200,1024000,200000,200000,1024000,200000,16750,2101875,25875,11250,159750,250,2794125,630500,164000,1958400,601000] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.xx,band.cap,fee,pp,cut,dp131,jh1v1,jh1v2,jh1v3,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
          · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,xr,joint,sr,(P:ℚ),cr] 24 3113636204297 [XF,Qa,Qk,QB,Wd,Wt,Wl,Wo,Qgs,Qge,QqK,QER,Qbi,Xu,YF,Yr,Yw,Qeo,Wa] [3027681500,2448,4194400,1073200,1024000,200000,200000,1024000,200000,16750,1862250,25875,175250,157625,159750,82000,250,3033750,1958400,601000] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.xx,band.cap,fee,pp,mn,cut,cc73,dp131,jh1v1,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
          · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,xr,sr,cr,joint,(P:ℚ)] 24 53367772166288638617 [XF,Qa,Qk,QB,Wd,Wt,Wl,Wo,Qgs,Q2F,Yo,QvX,Qbi,Xu,Yi,Jh,Jt,Qeo,Wa] [5655505928945500,42298310733,23443636262150,6068928372575,17375409617000,3773745749500,3773745749500,17375409617000,3773745749500,237572083250,490978122375,2343000,2650913250250,2807310169375,2506863775500,1149295799000,1380028250,31874088177000,33835834643400,10397769576500] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.xx,fee,Join70P128u76big,pp,mn,cut,cc73,dp131,jh1v2,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
          · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,cr,xr,sr,joint,(P:ℚ)] 24 106431791386783154037 [XF,Qa,Qk,QB,Wd,Wt,Wl,Xx,Wo,QcN,QfR,QqK,YO,QvX,Xu,J9,BC,Qeo,WE,Wa] [34940195505758500,84178461443,79422629490650,20414686455825,34791568111000,7297662610500,7297662610500,34791568111000,21671979484000,7297662610500,1233020397500,507444781500,947769767500,3097000,595610919000,5158301120250,4710996000,70399623519000,67339049657400,-21671979484000,20683886800500] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,band.cc,band.xx,fee,Join70P128u76big,pp,cut,dp131,jh1v2,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
          · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,xr,sr,(P:ℚ),cr] 23 870579976317 [XF,Qa,Qk,QB,Wd,Wt,Wl,Wo,Qgs,Q2F,QkZ,Qbi,Xu,Ys,Jd,Wka,Qeo,Wa] [408666560,688,1066400,189200,279360,64640,64640,279360,64640,3415,8665,30740,36650,37220,12460,10,527510,550400,170260] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.xx,fee,pp,mn,cut,cc73,dp160d,jh1v0,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
        · rcases band.p128 ep73 with ⟨jh1v0,jh1v1,jh1v2,jh1v3,jh1v4⟩|⟨jh1v0,jh1v1,jh1v2,jh1v3⟩|⟨jh1v0,jh1v1⟩|⟨jh1v0,jh1v1,jh1v2⟩|⟨jh1v0,jh1v1,jh1v2,jh1v3⟩|jh1v0
          · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,sr,cr,joint,(P:ℚ),xr] 24 33048490711006341621 [V2,Qa,QB,Wd,Wt,Wl,Xx,Wo,VnH,J0,QER,Qbi,Xu,J1,Vo1,J2,QUx,Qh6,WE,Wa] [43375602520162432,25947682048,6007581220736,10767090974784,2206750049216,2206750049216,10767090974784,22518599944792,2206750049216,300963961129,853376,173146839670,12719425182579,1578346281906,1356323726,26562286518784,1446300563808,577498418216,20497644766720,-22518599944792,6406542566456] rfl (by decide +kernel) ⟨gate.short41b,b.n0,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,fee,mark1,pp,mn,cut,dp131,jh1v1,jh1v3,jh1v4,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
          · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,xr,joint,sr,cr,(P:ℚ)] 24 66075103592279219339 [Qks,Qa,QB,Wd,Wt,Wl,Wo,Qgs,Qge,QqK,Je,QvX,Xu,Jf,Yw,WwH,Yx,Qh6,Wa] [70737018449303870,51895364096,5784131404672,21516245758272,4431436289728,4431436289728,21516245758272,4431436289728,281898753682,23145868147325,607442692157,1883008,357426576110,3132954801498,2445475558,24746419330947,14055536030812,2832286474464,42240566764544,12820565386648] rfl (by decide +kernel) ⟨gate.short63,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,band.xx,band.cap,fee,mark1,pp,cut,dp131,jh1v1,jh1v2,jh1v3,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
          · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,xr,joint,sr,cr,(P:ℚ)] 24 264252656943916953769 [XF,Qa,QB,Wd,Wt,Wl,Wo,Qgs,Qge,QqK,Je,QvX,Qbi,Xu,Jg,Jf,Yw,Qh6,Wa] [303683501425839500,qS4,qL6,86110819966400,17679908225600,17679908225600,86110819966400,17679908225600,1145101734150,77949458007250,qO3,7081600,12884538913050,14014301709725,12592482376350,5741641672400,10464674850,126991088335150,qI2,qB5] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,band.xx,band.cap,fee,mark1,pp,mn,cut,cc73,dp131,jh1v1,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
          · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,xr,sr,cr,joint,(P:ℚ)] 24 2084934967329442062484287877917 [XF,QB,Wd,Wt,Wl,Wo,Qgs,Q2F,BD,QLm,J3,QvX,Qbi,Xu,Yi,Jh,Jt,Qh6,Wa] [1039845940626249602181426560,1644013884801959804928,679897291588604151614400,qG0,qG0,679897291588604151614400,qG0,8598581323400209911150,19520825340816517588275,2006189390716800,1973643284390820977960,61918262087625600,98641241220558199060050,112412760021406974850115,97753865976073382922150,43216591069038963262800,60223618875579646650,549570274820427454980160,1315134396493604442345600,406306258273191315417000] rfl (by decide +kernel) ⟨gate.wr72,b.p8,b.p9,b.p10,b.p11,b.p15,band.xx,fee,Join70P128u89big,fine64,mark1,pp,mn,cut,cc73,dp131,jh1v2,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
          · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,xr,joint,sr,cr,(P:ℚ)] 24 64469866403800459927813 [Qks,Qa,QB,Wd,Wt,Wl,Wo,ZO,Qgs,Qge,QqK,BE,QvX,Qbi,Jg,BF,Q2x,Qh6,Wa] [1295437409243763968,36853952784896,16895489089718272,2395130983919352,5328575177479148,7469229223689048,2395130983919352,7469229223689048,2140654046209900,183857164319717,19315063826998016,451990679364619,167193984,1919644233895868,212473580135986,839230461059012,9507237326,8714698861690626,29998917101318528,9149784451300476] rfl (by decide +kernel) ⟨gate.short63,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,band.xx,band.cap,fee,prP128tall84,pp,mn,cc73,dp148,jh1v0,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
          · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,xr,sr,joint,cr,(P:ℚ)] 24 283646287434228135605 [V2,Qa,QB,Wd,Wt,Wl,Wo,Qgs,Q2F,QUi,BG,QvX,Qbi,Xu,Jg,BH,Wka,Qh6,Wa] [164281244665438656,224027437200,6096372850400,91671168972736,20342549627264,20342549627264,91671168972736,20342549627264,1015286389229,2832403231779,3440000,8806400,11069611466524,14193577222990,12392153656972,4561645128996,1356323726,71545063088626,176971107708000,55557248731676] rfl (by decide +kernel) ⟨gate.short41b,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,band.xx,fee,fine64,mark1,pp,mn,cut,cc73,dp160d,jh1v0,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
        · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,xr,joint,sr,(P:ℚ),cr] 24 108458939516029106361 [V2,Qks,Qa,QB,Wd,Wt,Wl,Wo,Qgs,Qge,QqK,QER,Qbi,Xu,YF,Yr,BI,Qhw,Wa] [4686991607157632,10563236448,75376463648,70680374364032,21310183324352,4234317172800,4234317172800,21310183324352,4234317172800,255863974899,39114919936768,621435393332,2810374506602,3117922733861,3045125403398,1258800209316,44366582,18825430,34850699101696,12734190944228] rfl (by decide +kernel) ⟨gate.short41b,gate.short63,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,band.xx,band.cap,fee,pp,mn,cut,cc73,dp131,dp148,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
        · rcases band.wedge73 ep73 with jh2v0|jh2v0|jh2v0
          · rcases band.price128 ep73 with jh1v0|⟨jh1v0,jh1v1,jh1v2⟩|⟨jh1v0,jh1v1,jh1v2⟩|⟨jh1v0,jh1v1,jh1v2⟩|⟨jh1v0,jh1v1,jh1v2⟩|⟨jh1v0,jh1v1,jh1v2⟩|⟨jh1v0,jh1v1,jh1v2,jh1v3⟩|⟨jh1v0,jh1v1,_⟩|jh1v0
            · apply lt_of_not_ge;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,xr,joint,sr,(P:ℚ),cr,(17*x 6 / 20)] 25 691488038429109 [XF,Qa,Qk,QB,Wd,Wt,Wl,Wo,Qgs,Qge,QqK,QER,Qbi,Xu,YF,Yr,Xfh,Ya,Wa,Yb] [322222120000,545904,qD5,qD6,qO5,qH3,qH3,qO5,qH3,qM4,465120000,qM5,qJ7,24766375,24968250,qP5,qW0,356750250,qG5,qG6,qG7] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.xx,band.cap,fee,pp,mn,cut,cc73,dp131,jh1v0,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17*x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
            · apply lt_of_not_ge;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,cr,xr,sr,joint,(P:ℚ),(17*x 6 / 20)] 25 3454474990007890829 [XF,Qa,Qk,QB,Wd,Wt,Wl,Wo,QcN,QfR,QqK,YO,QvX,Qbi,Xu,Q5P,BJ,Ya,Wa,Yb] [9157432223500,qC5,qA7,qB7,qA1,qA0,qA0,qA1,qA0,14123222500,qJ9,qB8,95000,qD9,qS7,qB0,-2126454799000,qA8,qB1,qB2,qB9] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.cc,band.xx,fee,Join70P128u76big,pp,mn,cut,jh1v1,jh1v2,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17*x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
            · apply lt_of_not_ge;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,xr,sr,(P:ℚ),cr,joint,(17*x 6 / 20)] 25 692049460415109 [XF,Qa,Qk,QB,Wd,Wt,Wl,Xx,Wo,Qgs,Q2F,QkZ,Qbi,Xu,Ys,YN,J4,Ya,WE,Wa,Yb] [434945704000,545904,qD5,qD6,qO5,qH3,qH3,qO5,216739500,qH3,qM4,qM5,qJ7,133136125,24968250,qP5,qW0,465120000,qG5,-216739500,qG6,qG7] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,band.xx,fee,pp,mn,cut,cc73,dp131,jh1v2,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17*x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
            · apply lt_of_not_ge;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,cr,xr,sr,joint,(P:ℚ),(17*x 6 / 20)] 25 3456128376541586829 [XF,Qa,Qk,QB,Wd,Wt,Wl,Wo,QcN,QfR,QqK,YO,QvX,Qbi,Xu,WjV,J5,Ya,Wa,Yb] [150317851375500,qC5,qA7,qB7,qA1,qA0,qA0,qA1,qA0,14123222500,qJ9,qB8,95000,qD9,qS7,qB0,-2126454799000,qA8,qB1,qB2,qB9] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.cc,band.xx,fee,Join70P128u76big,pp,mn,cut,jh1v1,jh1v2,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17*x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
            · apply lt_of_not_ge;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,cr,xr,sr,(P:ℚ),joint,(17*x 6 / 20)] 25 230799905855981 [Qks,Qa,Qk,QB,Wd,Wt,Wl,Xx,Wo,QcN,QfR,QqK,QER,Qbi,Xu,Js,BK,Ya,WE,Wa,Yb] [125119012800,181968,264574016,34202528,64873280,qY3,qY3,64873280,68665860,qY3,1267720,517910,800055,347850,43795535,8260590,7730,151384320,13284480,-68665860,18582920,-664224] rfl (by decide +kernel) ⟨gate.short63,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,band.cc,band.xx,fee,pp,mn,cut,dp131,jh1v2,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17*x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
            · apply lt_of_not_ge;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,cr,xr,sr,joint,(P:ℚ),(17*x 6 / 20)] 25 3457704338741802829 [XF,Qa,Qk,QB,Wd,Wt,Wl,Wo,QcN,QfR,QqK,YO,QvX,Qbi,Xu,Xdz,J6,Ya,Wa,Yb] [272122187157500,qC5,qA7,qB7,qA1,qA0,qA0,qA1,qA0,14123222500,qJ9,qB8,95000,qD9,qS7,qB0,-2126454799000,qA8,qB1,qB2,qB9] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.cc,band.xx,fee,Join70P128u76big,pp,mn,cut,jh1v1,jh1v2,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17*x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
            · apply lt_of_not_ge;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,xr,sr,(P:ℚ),cr,joint,(17*x 6 / 20)] 25 230660816564781 [Qks,Qa,Qk,QB,Wd,Wt,Wl,Xx,Wo,Qgs,Q2F,QkZ,Qbi,Xu,Ys,YN,BL,Ya,WE,Wa,Yb] [90019618240,181968,264574016,34202528,64873280,qY3,qY3,64873280,68665860,qY3,517910,800055,5418730,42527815,8260590,2535440,7730,151384320,13284480,-68665860,18582920,-664224] rfl (by decide +kernel) ⟨gate.short63,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,band.xx,fee,pp,mn,cut,cc73,dp131,jh1v2,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17*x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
            · apply lt_of_not_ge;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,xr,sr,(P:ℚ),cr,joint,(17*x 6 / 20)] 25 691711699997109 [XF,Qa,Qk,QB,Wd,Wt,Wl,Wo,Qgs,Q2F,QkZ,Qbi,Xu,Ys,YN,J7,J8,Ya,Wa,Yb] [60460552000,545904,qD5,qD6,qO5,qH3,qH3,qO5,qH3,qM4,qM5,qJ7,24766375,24968250,qP5,qW0,124190250,232560000,qG5,qG6,qG7] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.xx,fee,pp,mn,cut,cc73,dp131,jh2v0,jh1v1,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17*x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
            · linarith only[jh2v0,jh1v0]
          · apply lt_of_not_ge;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,xr,sr,cr,joint,(P:ℚ),(17*x 6 / 20)] 25 4015025528054127676547535 [XF,Qa,Qk,QB,Wd,Wt,Wl,Wo,Qgs,Q2F,BM,QvX,Qbi,Xu,Yi,Jh,Ba,Ya,Wa,Yb] [170242072420870430125,3183577697436192,4082149262180753600,435088843997352800,1132581738619856000,qO6,qO6,1132581738619856000,qO6,8452102888634000,15176269514853000,6593952000,85618123507390000,147066916763767000,140936016817818000,38854006583168000,93103501238000,3561209566294125,228417421686144000,333169783552520000,-11420871084307200] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.xx,fee,prP128tall84,pp,mn,cut,cc73,dp131,jh2v0,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17*x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
          · apply lt_of_not_ge;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,xr,sr,(P:ℚ),cr,(17*x 6 / 20)] 24 193545767903749 [XF,Qa,Qk,QB,Wd,Wt,Wl,Wo,Qgs,Q2F,QkZ,Qbi,Xu,Ys,Jd,Bb,QwC,Wa,Bc] [17252404800,153424,215791200,20175600,54059200,22652800,22652800,54059200,22652800,324425,823175,2920300,6233750,6287900,1183700,950,30849450,11008000,16174700,-550400] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.xx,fee,pp,mn,cut,cc73,dp160d,jh2v0,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17*x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
      · have p73:(P:ℚ)=256:=by exact_mod_cast ep73
        have fine73:=band.fine256 (by omega)
        have dz148:=prices ⟨14803956828292252,2199737959605672,-35195807353690752,8675854391027740,8922049285817636,-17597903676845376,-5714229980198796,0,822823355635462,13190346467295608,0,1103909624972048,-4251138356733406,0,166465000477489,324481758394654,435305513273248⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide),ep73];exact (BillPJoin73h256z148 (by omega))⟩
        norm_num[Line53.total,Line53.offset] at dz148
        have dp132:=prices ⟨891392,891392,-2183168,534412,557172,-1091584,-356980,0,58188,1291776,0,0,-265642,0,10387,22338,26180⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide),ep73];exact BillPJoin73h256p132⟩
        norm_num[Line53.total,Line53.offset] at dp132
        refine ⟨?_,?_,?_,?_⟩
        · rcases band.p256 ep73 with ⟨jh1v0,jh1v1,jh1v2,jh1v3,jh1v4⟩|⟨jh1v0,jh1v1,jh1v2,jh1v3⟩|⟨jh1v0,jh1v1⟩|⟨jh1v0,jh1v1,jh1v2⟩|⟨jh1v0,jh1v1,jh1v2⟩|⟨jh1v0,jh1v1,jh1v2⟩|jh1v0
          · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,(P:ℚ),sr,cr,joint,xr] 24 172741512564547 [XF,Qa,Qk,QB,Wd,Wt,Wl,Xx,Wo,QGj,Q2F,Xu,Zul,Bd,Yg,Ye,QUx,Qeo,WE,Wa] [90517472000,136448,236518400,62547200,55712000,12512000,12512000,55712000,219255875,12512000,115754750,1636250,7883125,-232807875,125,161472000,7273500,2792250,109158400,-219255875,33400750] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,band.mn,fee,cut,p73,dp132,jh1v1,jh1v3,jh1v4,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
          · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,xr,(P:ℚ),sr,cr,joint] 24 345395773931593 [XF,Qa,Qk,QB,Wd,Wt,Wl,Xx,Wo,Qgs,Yc,QqK,Xu,Yf,Yh,Ji,Yx,Qeo,WE,Wa] [159974656000,272896,qO7,qO8,qB6,qA5,qA5,qB6,430135000,qA5,1396125,230113375,3272500,qY4,-462823500,250,322944000,14547000,qO9,-430135000,qY5] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,band.xx,band.mn,fee,cut,p73,dp132,jh1v1,jh1v3,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
          · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,xr,(P:ℚ),sr,cr,joint] 24 345255942089593 [XF,Qa,Qk,QB,Wd,Wt,Wl,Xx,Wo,Qgs,Yc,QqK,Xu,Yd,Yf,Yh,Jj,Qeo,WE,Wa] [125096704000,272896,qO7,qO8,qB6,qA5,qA5,qB6,415588000,qA5,1396125,222839875,3272500,qY4,7273500,-462823500,250,322944000,qO9,-415588000,qY5] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,band.xx,band.mn,fee,cut,cc73,p73,dp132,jh1v1,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
          · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,xr,(P:ℚ),sr,cr,joint] 24 345134515145593 [XF,Qa,Qk,QB,Wd,Wt,Wl,Xx,Wo,Qgs,Yc,QqK,Xu,Yd,Yf,Yh,Y0,Qeo,WE,Wa] [94739968000,272896,qO7,qO8,qB6,qA5,qA5,qB6,415588000,qA5,1396125,222839875,3272500,qY4,7273500,-462823500,250,322944000,qO9,-415588000,qY5] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,band.xx,band.mn,fee,cut,cc73,p73,dp132,jh1v2,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
          · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,xr,(P:ℚ),sr,cr,joint] 24 348821283745593 [XF,Qa,Qk,QB,Wd,Wt,Wl,Wo,Qgs,Yc,QqK,Xu,Yd,Yf,Yh,XFl,YG,Qeo,Wa] [487180800000,272896,qO7,qO8,qB6,qA5,qA5,qB6,qA5,1396125,15045875,3272500,qY4,7273500,-47235500,250,207794000,322944000,qO9,qY5] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.xx,band.mn,fee,cut,cc73,p73,dp132,jh1v0,jh1v2,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
          · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,xr,(P:ℚ),sr,cr,joint] 24 350523532193593 [XF,Qa,Qk,QB,Wd,Wt,Wl,Wo,Qgs,Yc,QqK,Xu,Yd,Yf,Yh,Q2x,YG,Qeo,Wa] [699961856000,272896,qO7,qO8,qB6,qA5,qA5,qB6,qA5,1396125,15045875,3272500,qY4,7273500,-47235500,250,207794000,322944000,qO9,qY5] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.xx,band.mn,fee,cut,cc73,p73,dp132,jh1v0,jh1v2,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
          · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,xr,(P:ℚ),sr,cr,joint] 24 350469622523093 [XF,Qa,Qk,QB,Wd,Wt,Wl,Wo,Qgs,Yc,QqK,Xu,Yd,Yf,Jq,Yh,QNa,Qeo,Wa] [475315264000,272896,qO7,qO8,qB6,qA5,qA5,qB6,qA5,1396125,15361250,3272500,qY4,7273500,-47866250,1261500,250,207478625,qO9,qY5] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.xx,band.mn,fee,cut,cc73,p73,fine73,dp132,jh1v0,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
        · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,xr,joint,(P:ℚ),sr,cr] 24 5568126984354467069976129 [Qks,Qa,Qk,QB,Wd,Wt,Wl,Xx,Wo,Qgs,Qge,Yu,QsQ,Xu,YM,XEp,Jc,Qh6,WE,Wa] [2103448462642357678800,4399475919211344,3857310422132025992,1438628625582109488,qE3,qA9,qA9,qE3,129766178901955500,qA9,20280109899665875,3297586616823902000,305712914035208375,54413189159156000,248312995444112750,qE6,-858747917098654500,250,3581173398238034016,-129766178901955500,1084481798878467500] rfl (by decide +kernel) ⟨gate.short63,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,band.xx,band.cap,band.mn,fee,cut,cc73,p73,dz148,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
        · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,xr,joint,(P:ℚ),sr,cr] 24 1855104408366373956145697 [XF,Qa,QB,Wd,Wt,Wl,Xx,Wo,Qgs,Qge,Yu,QsQ,Xu,YM,XEp,Jc,Qhw,WE,Wa] [803854715252318189200,1466491973070448,1239566322230492200,qE8,qB4,qB4,qE8,25953235780391100,qB4,4056021979933175,659517323364780400,61142582807041675,10882637831831200,49662599088822550,qF6,-171749583419730900,50,586596789228179200,-25953235780391100,216896359775693500] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,band.xx,band.cap,band.mn,fee,cut,cc73,p73,dz148,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
        · rcases band.p256 ep73 with ⟨jh1v0,jh1v1,jh1v2,jh1v3,jh1v4⟩|⟨jh1v0,jh1v1,jh1v2,jh1v3⟩|⟨jh1v0,jh1v1⟩|⟨jh1v0,jh1v1,jh1v2⟩|⟨jh1v0,jh1v1,jh1v2⟩|⟨jh1v0,jh1v1,jh1v2⟩|jh1v0
          · apply lt_of_not_ge;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,(P:ℚ),sr,cr,joint,xr,(17*x 6 / 20)] 25 3454741985159930829 [XF,Qa,Qk,QB,Wd,Wt,Wl,Xx,Wo,QGj,Q2F,Yj,Xu,Zul,Yg,Ye,QUx,Ya,WE,Wa,Yb] [159345105119500,qC5,qA7,qB7,qA1,qA0,qA0,qA1,1155022384500,qA0,693426478000,qB8,95000,qB0,-1398620321000,qA8,qM7,qM6,qB1,-1155022384500,qB2,qB9] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,band.mn,fee,Join70P128u76big,cut,p73,jh1v1,jh1v3,jh1v4,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17*x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
          · apply lt_of_not_ge;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,xr,(P:ℚ),sr,cr,joint,(17*x 6 / 20)] 25 3454342039927220829 [XF,Qa,Qk,QB,Wd,Wt,Wl,Xx,Wo,Qgs,Yc,QqK,Yk,Xu,Yf,Ji,Yx,Ya,WE,Wa,Yb] [62530101809500,qC5,qA7,qB7,qA1,qA0,qA0,qA1,1119720289500,qA0,qJ9,687542795500,qB8,95000,qB0,-1386852956000,qA8,qM7,qB1,-1119720289500,qB2,qB9] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,band.xx,band.mn,fee,Join70P128u76big,cut,p73,jh1v1,jh1v3,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17*x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
          · apply lt_of_not_ge;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,xr,(P:ℚ),sr,cr,joint,(17*x 6 / 20)] 25 76925690007118217 [XF,Qa,Qk,QB,Wd,Wt,Wl,Xx,Wo,Qgs,Yc,QqK,Xu,Yd,Yf,Yh,Jj,Ya,WE,Wa,Yb] [23537937664000,60855808,qM8,qM9,qB3,qA4,qA4,qB3,24198684000,qA4,132631875,14620284125,310887500,qP7,690982500,-30869224500,qW0,30679680000,qP8,-24198684000,qP9,qQ0] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,band.xx,band.mn,fee,cut,cc73,p73,dp132,jh1v1,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17*x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
          · apply lt_of_not_ge;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,xr,(P:ℚ),sr,cr,joint,(17*x 6 / 20)] 25 76914154447438217 [XF,Qa,Qk,QB,Wd,Wt,Wl,Xx,Wo,Qgs,Yc,QqK,Xu,Yd,Yf,Yh,Y0,Ya,WE,Wa,Yb] [20654047744000,60855808,qM8,qM9,qB3,qA4,qA4,qB3,24198684000,qA4,132631875,14620284125,310887500,qP7,690982500,-30869224500,qW0,30679680000,qP8,-24198684000,qP9,qQ0] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,band.xx,band.mn,fee,cut,cc73,p73,dp132,jh1v2,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17*x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
          · apply lt_of_not_ge;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,xr,joint,(P:ℚ),sr,cr,(17*x 6 / 20)] 25 76844709053962217 [XF,Qa,Qk,QB,Wd,Wt,Wl,Wo,Qgs,Qge,Yu,QsQ,Xu,YM,XEp,JS,JT,Ya,Wa,Yb] [9650903596000,60855808,qM8,qM9,qB3,qA4,qA4,qB3,qA4,132631875,12099342000,2520942125,310887500,qP7,690982500,-6670540500,qW0,18580338000,qP8,qP9,qQ0] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.xx,band.cap,band.mn,fee,cut,cc73,p73,dp132,jh1v2,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17*x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
          · apply lt_of_not_ge;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,xr,joint,(P:ℚ),sr,cr,(17*x 6 / 20)] 25 76844709053962217 [XF,Qa,Qk,QB,Wd,Wt,Wl,Wo,Qgs,Qge,Yu,QsQ,Xu,YM,XEp,JS,JT,Ya,Wa,Yb] [9650903596000,60855808,qM8,qM9,qB3,qA4,qA4,qB3,qA4,132631875,12099342000,2520942125,310887500,qP7,690982500,-6670540500,qW0,18580338000,qP8,qP9,qQ0] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.xx,band.cap,band.mn,fee,cut,cc73,p73,dp132,jh1v2,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17*x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
          · apply lt_of_not_ge;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,xr,(P:ℚ),sr,cr,joint,(17*x 6 / 20)] 25 77139705916844717 [XF,Qa,Qk,QB,Wd,Wt,Wl,Wo,Qgs,Yc,QqK,Xu,Yd,Yf,Jq,Yh,QNa,Ya,Wa,Yb] [21598567360000,60855808,qM8,qM9,qB3,qA4,qA4,qB3,qA4,132631875,2550902750,310887500,qP7,690982500,-6730461750,119842500,qW0,12069381375,qP8,qP9,qQ0] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.xx,band.mn,fee,cut,cc73,p73,fine73,dp132,jh1v0,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17*x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
      · have p73:(P:ℚ)=512:=by exact_mod_cast ep73
        have fine73:=band.fine512 (by omega)
        have dz148:=prices ⟨14803956828292252,2199737959605672,-35195807353690752,8675854391027740,8922049285817636,-17597903676845376,-5714229980198796,0,822823355635462,13190346467295608,0,1103909624972048,-4251138356733406,0,166465000477489,324481758394654,435305513273248⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide),ep73];exact (BillPJoin73h256z148 (by omega))⟩
        norm_num[Line53.total,Line53.offset] at dz148
        refine ⟨?_,?_,?_,?_⟩
        · rcases band.p512 ep73 with ⟨jh1v0,jh1v1,jh1v2,jh1v3,jh1v4⟩|⟨jh1v0,jh1v1,jh1v2,jh1v3⟩|⟨jh1v0,jh1v1⟩|⟨jh1v0,jh1v1,jh1v2⟩|jh1v0
          · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,(P:ℚ),sr,cr,joint,xr] 24 30989054110280053 [XF,Qa,Qk,QB,Wd,Wt,Wl,Xx,Wo,WR,Xj,QGj,Q2F,Yj,Y2,Yg,Ye,QUx,Qeo,WE,Wa] [1606100217000,24571126,247609300,123553650,5845272500,3319242375,891760500,7232405000,38798523000,891760500,-2774265000,346783125,19418003500,297179000,2000,-39083741000,31345884000,1189324000,495468000,19654498800,-41572788000,qP6] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,band.mn,fee,Join70P128u76big,p73,jh1v1,jh1v3,jh1v4,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
          · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,xr,sr,cr,joint,(P:ℚ)] 24 4499436156560853342516239 [WfP,Qau,Qi3,Qa,QB,Wd,Wt,Wl,Wo,ZO,Qgs,Q2F,JC,Xu,Yp,QT4,JD,Ye,Qeo,Wa] [208098043576172335970,1072694407992,1773817635692,236287791400993268,947071699511423636,203762056988848140,621581325256417724,528504840914870610,203762056988848140,528504840914870610,143211307059446154,13156244033349225,31575024395512296,38715474156,4138771297093251,-26312778432754620,-2053876123132177971,3325943556442601664,5807323059173707800,2057802615536272252,642029645050397070] rfl (by decide +kernel) ⟨gate.cross13,gate.cross15,b.hz,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,band.xx,fee,Join70P128u89tiny,cut,p73,jh1v0,jh1v1,jh1v3,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
          · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,xr,(P:ℚ),sr,cr,joint] 24 15637439252011277 [XF,Qa,Qk,QB,Wd,Wt,Wl,Wo,Qgs,Yc,QqK,Yk,Xu,Yd,YV,JE,Jr,Qeo,Wa] [17127952340500,12285563,123804650,61776825,5003335000,1139446500,1139446500,5003335000,1139446500,61933500,826804250,148589500,1000,693566250,297331000,-2372137500,-9216499250,15672942000,9827249400,3021844500] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.xx,band.mn,fee,Join70P128u76big,cut,cc73,p73,jh1v0,jh1v1,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
          · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,xr,sr,cr,(P:ℚ),joint] 24 178624899217461380646843417 [XF,Qa,Qk,QB,Wd,Wt,Wl,Wo,Qgs,Q2F,Xu,YD,JU,Yq,JV,WEO,JW,Qeo,Wa] [81665895667320322176000,140783229414763008,240565580381307654400,161900713826977459200,57560337484906144000,qL0,qL0,57560337484906144000,qL0,648963516789308000,1741222053092992000,7946015854211608000,3291293422541848000,-7914306848903608000,206099163551493875,8000,-115305584987491532000,31032316710333013875,112626583531810406400,34703417564110960000] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.xx,fee,cut,cc73,p73,fine73,dz148,jh1v0,jh1v2,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
          · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,xr,(P:ℚ),sr,cr,joint] 24 2014312445475354829 [XF,Qa,Qk,QB,Wd,Wt,Wl,Wo,Qgs,Yc,QqK,Yk,Xu,Yd,YV,Yq,QNa,Qeo,Wa] [2961389750080000,1572552064,15846995200,7907433600,640426880000,145849152000,145849152000,640426880000,145849152000,7927488000,106810502875,19019456000,128000,88776480000,38058368000,-305592717750,3918235500,1178732345125,1257887923200,386796096000] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.xx,band.mn,fee,Join70P128u76big,cut,cc73,p73,fine73,jh1v0,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
        · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,xr,joint,(P:ℚ),sr,cr] 24 5569885700088685114392129 [Qks,Qa,Qk,QB,Wd,Wt,Wl,Xx,Wo,Qgs,Qge,Yu,QsQ,Xu,YM,Y3,Jc,Qh6,WE,Wa] [2323287929419613230800,4399475919211344,3857310422132025992,1438628625582109488,qE3,qA9,qA9,qE3,129766178901955500,qA9,20280109899665875,3297586616823902000,305712914035208375,54413189159156000,248312995444112750,qE6,-858747917098654500,250,3581173398238034016,-129766178901955500,1084481798878467500] rfl (by decide +kernel) ⟨gate.short63,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,band.xx,band.cap,band.mn,fee,cut,cc73,p73,dz148,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
        · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,xr,joint,(P:ℚ),sr,cr] 24 1855456151513217565028897 [XF,Qa,QB,Wd,Wt,Wl,Xx,Wo,Qgs,Qge,Yu,QsQ,Xu,YM,Y3,Jc,Qhw,WE,Wa] [847822608607769299600,1466491973070448,1239566322230492200,qE8,qB4,qB4,qE8,25953235780391100,qB4,4056021979933175,659517323364780400,61142582807041675,10882637831831200,49662599088822550,qF6,-171749583419730900,50,586596789228179200,-25953235780391100,216896359775693500] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,band.xx,band.cap,band.mn,fee,cut,cc73,p73,dz148,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
        · rcases band.p512 ep73 with ⟨jh1v0,jh1v1,jh1v2,jh1v3,jh1v4⟩|⟨jh1v0,jh1v1,jh1v2,jh1v3⟩|⟨jh1v0,jh1v1⟩|⟨jh1v0,jh1v1,jh1v2⟩|jh1v0
          · apply lt_of_not_ge;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,(P:ℚ),sr,cr,joint,xr,(17*x 6 / 20)] 25 3457606359577338829 [XF,Qa,Qk,QB,Wd,Wt,Wl,Xx,Wo,QGj,Q2F,Yj,Xu,Y2,Yg,Ye,QUx,Ya,WE,Wa,Yb] [517391907295500,qC5,qA7,qB7,qA1,qA0,qA0,qA1,1155022384500,qA0,693426478000,qB8,95000,qB0,-1398620321000,qA8,qM7,qM6,qB1,-1155022384500,qB2,qB9] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,band.mn,fee,Join70P128u76big,cut,p73,jh1v1,jh1v3,jh1v4,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17*x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
          · apply lt_of_not_ge;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,xr,(P:ℚ),sr,cr,joint,(17*x 6 / 20)] 25 3456801148831668829 [XF,Qa,Qk,QB,Wd,Wt,Wl,Xx,Wo,Qgs,Yc,QqK,Yk,Xu,YV,JF,Yx,Ya,WE,Wa,Yb] [322272971185500,qC5,qA7,qB7,qA1,qA0,qA0,qA1,1119720289500,qA0,qJ9,687542795500,qB8,95000,qB0,-1386852956000,qA8,qM7,qB1,-1119720289500,qB2,qB9] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,band.xx,band.mn,fee,Join70P128u76big,cut,p73,jh1v1,jh1v3,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17*x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
          · apply lt_of_not_ge;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,cr,xr,(P:ℚ),sr,joint,(17*x 6 / 20)] 25 3456225674759338829 [XF,Qa,Qk,QB,Wd,Wt,Wl,Xx,Wo,QcN,QfR,Yu,QsQ,JH,Xu,Y3,Jr,Ya,WE,Wa,Yb] [193163220615500,qC5,qA7,qB7,qA1,qA0,qA0,qA1,1063227399500,qA0,14123222500,qJ9,qS7,qB8,95000,qB0,-1358606511000,qA8,qB1,-1063227399500,qB2,qB9] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,band.cc,band.xx,band.mn,fee,Join70P128u76big,cut,p73,jh1v1,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17*x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
          · apply lt_of_not_ge;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,xr,sr,cr,(P:ℚ),joint,(17*x 6 / 20)] 25 39632258017630363282875995369 [XF,Qa,Qk,QB,Wd,Wt,Wl,Wo,Qgs,Q2F,Xu,YD,JU,Yq,JV,WEO,JW,Ya,Wa,Yb] [507360640617476642688000,31394660159492150784,46280059510840791699200,15831074147690100249600,11099561237656604000000,qH7,qH7,11099561237656604000000,qH7,61651534094984260000,165416095043834240000,1318004423809154792000,312672875141475560000,-751859150645842760000,19579420537391918125,760000,-7575233067857383348000,5200601758117844446125,2252531670636208128000,3296824668590541200000,-112626583531810406400] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.xx,fee,cut,cc73,p73,fine73,dz148,jh1v0,jh1v2,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17*x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
          · apply lt_of_not_ge;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,xr,(P:ℚ),sr,cr,joint,(17*x 6 / 20)] 25 158649468121288532195321061973 [XF,Qa,Qk,QB,Wd,Wt,Wl,Wo,Qgs,Yc,QqK,Xu,Yd,YV,Yq,Y6,QNa,Ya,Wa,Yb] [22406764807788403338496000,125578640637968603136,185120238043363166796800,63324296590760400998400,44398244950626416000000,qH4,qH4,44398244950626416000000,qH4,246606136379937040000,5200601758117844446125,661664380175336960000,5272017695236619168000,1250691500565902240000,-13408640118819059932250,78317682149567672500,3040000,25100330513311688945875,9010126682544832512000,13187298674362164800000,-450506334127241625600] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.xx,band.mn,fee,cut,cc73,p73,fine73,dz148,jh1v0,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17*x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
      · have p73:(P:ℚ)=1024:=by exact_mod_cast ep73
        have fine73:=band.fine512 (by omega)
        have dz148:=prices ⟨14803956828292252,2199737959605672,-35195807353690752,8675854391027740,8922049285817636,-17597903676845376,-5714229980198796,0,822823355635462,13190346467295608,0,1103909624972048,-4251138356733406,0,166465000477489,324481758394654,435305513273248⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide),ep73];exact (BillPJoin73h256z148 (by omega))⟩
        norm_num[Line53.total,Line53.offset] at dz148
        refine ⟨?_,?_,?_,?_⟩
        · rcases band.p1024 ep73 with ⟨jh1v0,jh1v1,jh1v2,jh1v3,jh1v4⟩|jh1v0
          · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,(P:ℚ),sr,cr,joint,xr] 24 227602989699837185525 [Qau,Qi3,Qa,Qk,QB,Wd,Wt,Wl,Xx,Wo,WR,Xj,QGj,Q2F,Yj,Y4,Yg,Ye,QUx,Qeo,WE,Wa] [113016862180637192,196569008,16810384995152,5457915556640,2706383470128,42763125128580,41093457685811,6523984270404,52911175654440,283844096892504,6523984270404,-20296101051720,2537012631465,142059162069468,2174116392792,14631696,-285930708427368,229321722769632,8700913606752,3624768576864,142573978874320,-304140197944224,44214710083272] rfl (by decide +kernel) ⟨gate.cross15,b.hz,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,band.mn,fee,Join70P128u76big,p73,jh1v1,jh1v3,jh1v4,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
          · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,xr,(P:ℚ),sr,cr,joint] 24 714375172264033752583237165 [XF,Qa,Qk,QB,Wd,Wt,Wl,Wo,Qgs,Yc,QqK,Xu,Yd,YW,Yq,Y6,Q2x,Qeo,Wa] [342872083095835877888000,563132917659052032,962262321525230617600,647602855307909836800,230241349939624576000,qL1,qL1,230241349939624576000,qL1,2595854067157232000,31032316710333013875,6964888212371968000,31784063416846432000,13165173690167392000,-93721860816280459750,824396654205975500,32000,430190023239633114125,450506334127241625600,138813670256443840000] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.xx,band.mn,fee,cut,cc73,p73,fine73,dz148,jh1v0,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
        · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,xr,(P:ℚ),sr,cr,joint] 24 25806835468238412146485897 [XF,Qa,QB,Wd,Wt,Wl,Xx,Wo,Qgs,Yc,QqK,Y5,YI,Xu,Yd,YW,Yq,Qh6,WE,Wa] [1830781178913493078800,20416156182628448,8987415125443265200,8338552512155489000,qN0,qN0,8338552512155489000,26534777267259590625,qN0,92233818782860200,14709273028826356200,255189574638347600,180711772000,83717398800,1151972813328004200,453909187865486600,-30511914263396028000,25925640675241150,16055238745241786800,-26534777267259590625,5013848586946090200] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,band.xx,band.mn,fee,mark1,p0,cut,cc73,p73,fine73,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
        · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,cr,xr,joint,(P:ℚ),sr] 24 6032601242763236318627617 [V2,XF,QB,Wd,Wt,Wl,Wo,ZvH,QcN,QfR,QE6,QWm,QUl,JX,BN,Xu,BO,Qhw,Wa] [18125756576234831410,479637741024530,4305885844668308,1182576257700730720,qP0,qP0,1182576257700730720,qP0,243758865751760,31571773167683430,12150568675369695,28589336171310600,234376534180914375,36423643259340530,191031333660,180250100,161523420981244060,-494198196854191050,1911397920181473700,713591083835128720] rfl (by decide +kernel) ⟨gate.short41b,gate.wr72,b.p8,b.p9,b.p10,b.p11,b.p15,b.s,band.cc,band.xx,band.cap,band.mn,fee,mark1,p0,cut,p73,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
        · rcases band.p1024 ep73 with ⟨jh1v0,jh1v1,jh1v2,jh1v3,jh1v4⟩|jh1v0
          · apply lt_of_not_ge;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,(P:ℚ),sr,cr,joint,xr,(17*x 6 / 20)] 25 3463335108412154829 [XF,Qa,Qk,QB,Wd,Wt,Wl,Xx,Wo,QGj,Q2F,Yj,Xu,Y4,Yg,Ye,QUx,Ya,WE,Wa,Yb] [1233485511647500,qC5,qA7,qB7,qA1,qA0,qA0,qA1,1155022384500,qA0,693426478000,qB8,95000,qB0,-1398620321000,qA8,qM7,qM6,qB1,-1155022384500,qB2,qB9] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,band.mn,fee,Join70P128u76big,cut,p73,jh1v1,jh1v3,jh1v4,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17*x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
          · apply lt_of_not_ge;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,xr,(P:ℚ),sr,cr,joint,(17*x 6 / 20)] 25 443623882780890946485 [XF,Qa,Qk,QB,Wd,Wt,Wl,Wo,Qgs,Yc,QqK,Yk,Xu,Yd,YW,Yq,Q2x,Ya,Wa,Yb] [100546149019584000,350654513792,263146152569600,5782757884800,123734949760000,51592307136000,51592307136000,123734949760000,51592307136000,753111360000,16436437389125,1806848320000,12160000,14723205216000,3615544960000,-41610187418250,372232372500,67953495474875,25157758464000,36745629120000,-1257887923200] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.xx,band.mn,fee,Join70P128u76big,cut,cc73,p73,fine73,jh1v0,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17*x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
      · have p73:(P:ℚ)=2048:=by exact_mod_cast ep73
        have fine73:=band.fine2048 (by omega)
        refine ⟨?_,?_,?_,?_⟩
        · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,xr,(P:ℚ),sr,cr,joint] 24 6849105410667895129 [XF,Qa,Qk,QB,Wd,Wt,Wl,Xx,Wo,Qgs,Yc,QqK,YI,Xu,Yd,YE,Yv,Qeo,WE,Wa] [1065400486502400,5422852864,7425102758400,3964295916800,qP1,qE9,qE9,qP1,8117090149675,qE9,24739814400,4440101478400,67636019200,25600,306179622400,120781555200,-9171245696000,1981953450,4253434752000,-8117090149675,1329474214400] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,band.xx,band.mn,fee,p0,cut,cc73,p73,fine73,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
        · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,xr,(P:ℚ),sr,cr,joint] 24 6893873760849347929 [XF,Qa,Qj,QB,Wd,Wt,Wl,Xx,Wo,Qgs,Yc,QqK,YI,Xu,Yd,YE,Yv,Qh6,WE,Wa] [6663426407142400,5422852864,3460806841600,289138835200,qP1,qE9,qE9,qP1,8117090149675,qE9,24739814400,4440101478400,67636019200,25600,306179622400,120781555200,-9171245696000,1981953450,3964295916800,-8117090149675,1329474214400] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,band.xx,band.mn,fee,p0,cut,cc73,p73,fine73,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
        · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,cr,xr,joint,(P:ℚ),sr] 24 7793604040959947257 [XF,Qau,Qi3,Qk,QB,Wd,Wt,Wl,Wo,ZvH,QcN,QfR,QE6,QWm,QUl,JX,Xu,BP,Qhw,Wa] [58991693377738,3554409115,2872371,245642295549,60788178603,1529849501106,574649092533,329006796984,1529849501106,329006796984,319546128,40830845439,15700145211,12521400,303175649640,47124414114,250428,208919183358,-639251277780,2463425223271,923193931806] rfl (by decide +kernel) ⟨gate.wr72,gate.cross15,b.hz,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.s,band.cc,band.xx,band.cap,band.mn,fee,mark1,cut,p73,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
        · apply lt_of_not_ge;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,xr,(P:ℚ),sr,cr,joint,(17*x 6 / 20)] 25 889107518066045802969 [XF,Qa,Qk,QB,Wd,Wt,Wl,Xx,Wo,Qgs,Yc,QqK,Yk,Xu,Yd,YE,Yv,Ya,WE,Wa,Yb] [579045411041664000,701309027584,526292305139200,11565515769600,247469899520000,103184614272000,103184614272000,247469899520000,272093156178875,103184614272000,1506222720000,168779865728000,3613696640000,24320000,29446410432000,7231089920000,-355034356736000,qI4,50315516928000,-272093156178875,73491258240000,-2515775846400] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,band.xx,band.mn,fee,Join70P128u76big,cut,cc73,p73,fine73,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17*x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
    obtain ⟨high73,area73,range73,var73⟩:=out73
    constructor
    · by_cases high71:2048≤P
      · have px71:2048≤(P:ℚ):=by exact_mod_cast high71
        have fi71:=band.fine2048 high71
        apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,cr,xr,sr,joint,(P:ℚ)] 24 1532076753895826130497905465 [Qj,QB,Wd,Wt,Wl,Xx,Wo,V2,QcN,QfR,QqK,JZ,JJ,Xu,BQ,BR,BS,QBq,WE,Wa] [364275293495550982251008,947264579090068036608,496631494878928408320,qI6,qI6,496631494878928408320,1043009399898898695143,qI6,1212922816287128320,13429252679906763136,5358902931474326784,15234082690691133952,34770754001920,3289543302656,68339760869587230464,620377360189772227200,1251680750902833605888,254677477708777522,1107811193205659113472,-1043009399898898695143,qI5] rfl (by decide +kernel) ⟨b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,gate.short41b,band.cc,band.xx,fee,mark1,p0,cut,band.mn,px71,fi71,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      · have row_P128_92:=prices ⟨227275727,3000,-214840750,88521965,89050853,-44120268,-57757872,0,7442177,5000,0,15648490,-42288581,100,1611854,2800336,4591072⟩ ⟨by decide,by decide,by decide,by
          rw[ite_eq_right (by decide)]
          have hl71:P=128∨P=256∨P=512∨P=1024:=by unfold Levels53 at level;omega
          rcases hl71 with rfl|rfl|rfl|rfl
          · exact joined71x92h128
          · exact joined71x92h256
          · exact joined71x92h512
          · exact joined71x92h1024⟩
        norm_num[Line53.total,Line53.offset] at row_P128_92
        apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,joint,cr,xr,sr,(P:ℚ)] 24 3058425060830429765697 [V2,Qau,Qi3,Qj,QB,Wd,Wt,Wl,Xx,Wo,Qcx,V4,Qc1,QsQ,QvX,Qbi,Xu,BT,QBq,WE,Wa] [10907812947024065952,1745111079410,669331192,57240534208648,1685749353380,970900529083034,264940873726290,207700339517642,970900529083034,71983639701418,207700339517642,66372820000,24697913721457,9293309863376,30472239546304,21396659081656,191558187609157,130733162999344,13274564,3016765307442516,-71983639701418,587545244899130] rfl (by decide +kernel) ⟨gate.short41b,gate.cross15,b.hz,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,band.cap,band.cc,band.xx,fee,pp,mn,cut,row_P128_92,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · exact high73
    · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,cr,xr,sr,(P:ℚ)] 23 103224003275329633491 [Qa,Qk,Qj,QB,Wd,Wt,Wl,Xx,Wo,QaC,QcN,QfR,QqK,QER,Qbi,Y7,Xu,JK,WE,Wa] [117435052386884600,65871136754676,402764039437,38844674256344,34119449250000,5000000,9736229500000,34119449250000,81862779500000,9736229500000,77975133,1180843750000,525591750000,701574750000,451476500000,48702841250000,500000,6786199250000,18287835311243,-81862779500000,17740751750000] rfl (by decide +kernel) ⟨b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,gate.cross3,band.cc,band.xx,fee,pp,mn,p1,cut,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · exact area73
    · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,(P:ℚ),joint,cr,xr,sr] 24 325312413813112213564078903664878653594519 [Qa,QB,Wd,Wt,Wl,Wo,Qkh,Qbi,Qge,Qfz,Qlk,QUl,Xu,QaC,JL,YX,YJ,JM,Qzh,Wa] [37762140566400182266418546668928507028,93888259375560117642693916447894110,qN1,14439556523012277353740968437770552,qN2,qN1,qN2,1424090691447194976634742407882392,12933610841955815516681555300718415,4609840688310166258263572712277920,1790603644700680255966095494147407,759801060462199179821272849976670,1983211430480817612247788805264636,9051169240323446027005031151603049,288603453758381754204461996430,9460870629566403963885895972,2355721818709810923137226960,27449394008453051479103700,356609833873834926025785428,32185936302045992979178772974435830,39187860087061197480220655622112496] rfl (by decide +kernel) ⟨b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,pp,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,mark0,mark1,p1,P128high0Price,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · rcases gate.crossCubic with cubicRoom|cubicPaid
      · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,(P:ℚ),joint,cr,xr,sr] 24 4047652726685071008507969587127 [Qa,QB,Wd,Wt,Wl,Xx,Wo,Qkh,Qbi,Qge,Qfz,Qlk,QUl,Xu,QaC,YX,YJ,JN,Y8,WE,Wa] [12474001217325124428808617720,2722038034174911910119708,1016212572439622845991952,26218541091755199105552,281440972347286250297016,1016212572439622845991952,2145913306485870376704168,281440972347286250297016,14455380360622972005408,1300816969025295073217124,997340644943235600,34206492480558088959006,15028232991683635290150,22144368854328237490488,194525601253553357559600,3505559563920429972,19946812898864712,13106848103981736,188052307371922140187,1165474905602142830613528,-2145913306485870376704168,538583894515203180910800] rfl (by decide +kernel) ⟨b.n0,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,pp,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,mark1,p1,cubicRoom,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,cr,xr,sr,(P:ℚ)] 23 198929922961684839013 [Qa,Qk,Qj,QB,Wd,Wt,Wl,Xx,Wo,QcN,QfR,QqK,QER,Qbi,Y7,Xu,JO,Y8,WE,Wa] [190115530449305504,158813219031013,3168926981672,27835275552464,60718425974112,8897920,17326438238528,60718425974112,145681692593728,17326438238528,2101410644000,935334668832,1248511199904,803440355776,86670797043040,889792,12076611606112,175422715,36659415915328,-145681692593728,31571157962272] rfl (by decide +kernel) ⟨b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,band.cc,band.xx,fee,pp,mn,p1,cut,cubicPaid,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · apply lt_of_not_ge;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,(P:ℚ),joint,cr,xr,sr] 24 18080106320501675953515879473 [Qa,Qj,QB,Wd,Wt,Wl,Xx,Wo,Qkh,Qbi,Qge,Qfz,Qlk,QUl,Xu,QaC,YX,YJ,JP,WE,Wa] [9980279065256529475814727,10609394423860774162294,5232954855682588945628,5998149367912787411321,162898547968653193700,1658539020518311871534,5998149367912787411321,12575358794141933654374,1658539020518311871534,85635566438057926298,7631495049999571384025,6196583877872000,201602914872160545595,88509014828647235691,131094056124245471687,1145819490891905088081,15983443436063312,123931677557440,76808031313866,1082853565875386056062,-12575358794141933654374,3182134161631995348411] rfl (by decide +kernel) ⟨b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,pp,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,mark1,p1,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · exact range73
    · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,0,0,(P:ℚ),cr,xr,sr,joint] 24 9430974123219891731118909296981981366818083247 [Qa,QB,Wd,Wl,ZO,Qkh,Qbi,V4,Qc1,QsQ,Xu,QaC,YK,Y9,Ja,YL,Jb,JQ,Wa] [48178088288418033249313119529247950053278712,qI0,qA3,qI7,qA3,qI8,qK0,qI9,qK1,qK2,qK3,qJ0,qN8,qL2,qP3,qQ1,qQ2,qQ3,qJ1,qJ2] rfl (by decide +kernel) ⟨b.n0,b.p8,b.p9,b.p11,b.p17,pp,mn,band.cc,band.xx,fee,cut,gate.cross3,fine64,mark0,mark1,p0,p1,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,0,x 13,(P:ℚ),cr,xr,sr,joint] 24 1083993091272227097757870303 [Qi3,Qa,Qk,Qj,Wl,QbO,WR,ZO,VaA,Qkh,Qbi,V4,Qc1,QsQ,Xu,V2,Qau,YK,YL,JR,WE,Wa] [7290837993047858495522000,20187620368033027000,503454137079068964092,136139446171097836546,442406870190770880530,77643055171467240000,67290647815271608000,-82819258849565056000,35716231402326475000,5176203678097816000,5204681501677056000,104422647064937341000,6352407458776512000,2602340750838528000,7114522612936704000,26102332379629898000,354548612749024707,236060061133000,3335655245142024000,2692822272000,142043315598534826000,-67290647815271608000,139845225569766528000] rfl (by decide +kernel) ⟨b.hz,b.n0,b.n1,b.n3,b.p11,b.p13,b.p16,b.p17,b.r1,pp,mn,band.cc,band.xx,fee,cut,gate.short41b,gate.cross15,fine64,p0,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · exact var73
    · left
      apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,0,0,(P:ℚ),cr,xr,sr,joint] 24 9178056149985468169305031852549940112895373175 [Qa,QB,Wd,Wl,ZO,Qkh,Qbi,V4,Qc1,QsQ,Xu,QaC,YK,Y9,Ja,YL,Jb,QGH,Wa] [16563341634115088022578438975242793312939953,qI0,qA3,qI7,qA3,qI8,qK0,qI9,qK1,qK2,qK3,qJ0,qN8,qL2,qP3,qQ1,qQ2,qQ3,qJ1,qJ2] rfl (by decide +kernel) ⟨b.n0,b.p8,b.p9,b.p11,b.p17,pp,mn,band.cc,band.xx,fee,cut,gate.cross3,fine64,mark0,mark1,p0,p1,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
theorem caseP128x60 {P:ℤ} (hp:128≤P) (level:Levels53 P) (gate:StableGuard63 x z) (b:Plain53 x z) (ri:wall1RowI x) (le:lossE x)
  (w:Witness53 .p P 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
 have proof73:=strictP128Shift73 hp level gate b ri le w
 refine ⟨proof73.low,proof73.high,?_,proof73.area,proof73.size,?_,?_,proof73.range,?_,?_,?_,proof73.close67⟩
 ·linarith only [proof73.den]
 ·linarith only [proof73.gap]
 ·linarith only [proof73.width]
 ·linarith only [proof73.spread]
 ·linarith only [proof73.volume]
 ·linarith only [proof73.variation,b.n3]
end
section
set_option maxHeartbeats 5900000 in
theorem caseG32x60 (gate:StableGuard63 x z) (b:Plain53 x z) (ri:wall1RowI x) (le:lossE x)
  (w:MixWitness62 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨sel,joint,cr,xr,sr,w2,band,fee,prices,mfee,gain,jetsB,jets,duo⟩:=w
  obtain ⟨cc73,xx73⟩:=band.cut32x73 rfl
  have mark0:=prices ⟨35266273,2633261,-30632811,7130991,8186014,-15316406,-4349901,0,216028,10562446,0,5000000000,-4226529,20,478639,0,256891⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stG32range0x64⟩
  norm_num[Line53.total,Line53.offset] at mark0
  have mark1:=prices ⟨31351801,15676026,-24569925,5465953,6819610,-12284962,-3221285,0,138180,7981269,0,5000000000,-3741856,20,383907,2944,244161⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stG32high0x64⟩
  norm_num[Line53.total,Line53.offset] at mark1
  have mn:=band.mn
  norm_num at mn
  have p0:=prices ⟨245977845,109817879,-415363707,93948152,113733752,-70781547,-55979498,0,2561144,0,0,5000000000,-61012905,20,6278476,0,3988781⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG32x0x60⟩
  norm_num[Line53.total,Line53.offset] at p0
  have p1:=prices ⟨1032950539,792508551,-954105272,245203487,549186489,-273167331,-266524267,-137093273,17001943,0,0,5000000000,-175254952,20,21889642,652568,9526523⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG32x1x60⟩
  norm_num[Line53.total,Line53.offset] at p1
  have p2:=prices ⟨264685501,165684469,-365024249,83831344,106451163,-190281867,-48510876,0,446166,0,0,5000002400,-56204987,320,5703514,169236,3728944⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG32x2x60⟩
  norm_num[Line53.total,Line53.offset] at p2
  simp only[Fee53] at fee
  rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  · rw[max_eq_left cut] at fee
    have G32rangei0b068:=prices ⟨34805262,2399847,-30426064,7331990,7881642,-15213032,-4595526,2357837,1054845,35141889,0,5000000000,-4480678,20,586583,0,237155⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact priceG32rangei0b0x68⟩
    norm_num[Line53.total,Line53.offset] at G32rangei0b068
    constructor
    · rcases band.layer32 rfl with short|tall|step
      ·linarith only[gate.short41b,fee,b.n3,b.p9,p0,b.p11,b.r0,b.p8,b.p15,band.cap,short,b.p16,G32rangei0b068,mn,b.p10,gate.cross15,cc73]
      ·linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,mn,band.cc,band.xx,fee,gate.short41b,p2,tall]
      ·linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,mn,band.cc,band.xx,fee,gate.short41b,gate.cross13,p0,p2,G32rangei0b068,step]
    · rcases band.layer32 rfl with short|tall|step
      ·linarith only[b.n3,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,mn,band.cap,band.cc,band.xx,fee,gate.cross15,mark1,G32rangei0b068,short]
      ·linarith only[b.n3,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,mn,band.cc,band.xx,fee,gate.short41b,p2,tall]
      ·linarith only[b.n3,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,mn,band.cc,band.xx,fee,gate.short41b,gate.cross15,mark1,G32rangei0b068,step]
    · linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,mn,band.cap,band.cc,band.xx,fee,gate.cross3,mark0,p1,p2]
    · rcases rangeJoin32x70 band with u70a|⟨u70a,u70b,u70c⟩|u70a|⟨u70a,u70b⟩
      ·linarith only[b.n3,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,gate.short41b,gate.cross15,band.cap,band.cc,fee,mn,p0,G32rangei0b068,u70a]
      ·linarith only[b.n3,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,gate.short41b,gate.cross15,band.cc,fee,mn,p0,G32rangei0b068,u70b,u70c]
      ·linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,gate.short41b,band.cc,band.xx,fee,mn,p2,u70a]
      ·linarith only[b.n3,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,gate.short41b,gate.cross15,band.cc,band.xx,fee,mn,p0,p2,G32rangei0b068,u70b]
    · linarith only[b.n3,b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,mn,band.cap,band.cc,band.xx,fee,gate.cross3,mark1,p0,p1,p2]
    · linarith only[b.n3,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,mn,band.cap,band.cc,band.xx,fee,gate.cross3,mark0,p0,p1,p2]
    · linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,mn,band.cap,band.cc,band.xx,fee,gate.cross3,mark0,p1,p2]
    · rcases band.layer32 rfl with next69|next69|next69
      ·linarith only[b.n3,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,gate.cross15,gate.crossFour68,band.cap,band.cc,fee,mn,G32rangei0b068,next69]
      ·linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,gate.short41b,band.cc,band.xx,fee,mn,p2,next69]
      ·linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,gate.short41b,gate.cross15,band.cc,band.xx,fee,mark0,mn,p2,G32rangei0b068,next69]
    · linarith only[b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.r0,b.r3,mn,band.cap,band.cc,band.xx,fee,gate.cross3,mark1,p0,p1,p2]
    · linarith only[b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,band.xx,fee,gate.short41b,mark0,p2]
    · rcases band.layer32 rfl with short|tall|step
      · linarith only[b.n3,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,mn,band.cap,band.cc,fee,gate.short63,gate.cross15,G32rangei0b068,short]
      · linarith only[b.n3,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,mn,band.cc,band.xx,fee,gate.short41b,p2,tall]
      · have boostFee:=gain.1.1
        rw[max_eq_left cut] at boostFee
        norm_num at boostFee
        rcases band.price32x73 rfl with tiny|capH|⟨_,capL|cap32⟩
        · have capL:(x 15-2*x 19)≤15744:=by linarith only[tiny]
          linarith only[cc73,gate.wr72,gate.cross15,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,mn,G32rangei0b068,step,boostFee,capL]
        · linarith only[capH,xx73,mn,b.r0,gate.wr72,b.p16,b.p15,b.p11,b.p9,b.p10,b.p8,b.n0,p2,b.n1,boostFee,cc73]
        · linarith only[cc73,gate.wr72,gate.cross15,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,mn,G32rangei0b068,step,boostFee,capL]
        cases sel with
        | psi =>
          have bound73:=gain.1
          simp only[Boost72,max_eq_left cut] at bound73
          have mboost:=bound73.2
          norm_num at mboost
          obtain ⟨mode73,J73,⟨jbound,viaTrial⟩,tab73⟩:=jets
          cases mode73 with
          | e =>
            simp only[JFee72] at jbound
            have price73:=tab73 ⟨2289481344,2289481344,-6292660160,1451261700,1695068380,-3146330080,-838219644,0,56720072,2527961344,0,6443684003840,-952910768,0,98322815,0,30634288⟩ 39368898 11924382 ⟨by decide,by decide,by decide,trialCases73jpsie⟩
            norm_num[Line53.total,Line53.offset] at price73
            linarith only[b.n3,b.p9,b.p8,b.p15,b.n0,b.n1,b.r0,b.p16,boostFee,b.p11,b.p10,band.cc,gate.wr72,cap32,mboost,jbound,price73]
          | d =>
            simp only[JFee72] at jbound
            have price73:=tab73 ⟨1322042689929920,1322042689929920,-3530971889092288,862501468938392,902984475607752,-1765485944546144,-459541220991528,0,33260487484900,1476605098510944,0,3615715214430502912,-547689866076844,0,55171435767067,0,16981771367392⟩ 27213778234695 5442755646939 ⟨by decide,by decide,by decide,trialCases73jpsid⟩
            norm_num[Line53.total,Line53.offset] at price73
            linarith only[b.p16,b.p8,xx73,b.n1,b.p11,gate.wr72,b.p10,b.r0,b.n0,b.p14,b.p9,cc73,b.p15,p2,boostFee,cap32,mboost,jbound,price73]
          | z =>
            simp only[JFee72] at jbound
            have price73:=tab73 ⟨103841877612888,103841877612888,-400429363393032,94641501663204,105573180033312,-200214681696516,-9200375949684,0,38643844461618,160162067312056,0,410039668114464768,-109624970709021,0,15037100272925,0,2155818785719⟩ 0 0 ⟨by decide,by decide,by decide,trialCases73jpsiz⟩
            norm_num[Line53.total,Line53.offset] at price73
            linarith only[gate.wr72,b.n0,b.p8,b.n1,cap32,b.p14,b.p16,b.r0,b.p10,b.p15,b.p11,boostFee,p2,b.p9,xx73,cc73,price73]
        | aux =>
          have bound73:=gain.1
          simp only[Boost72,max_eq_left cut] at bound73
          have mboost:=bound73.2
          norm_num at mboost
          have price73:=duo ⟨2495732048,2495732048,-6722017600,1800908220,1560100580,-3361008800,-694823828,0,157869042,2947171680,0,0,-1228346944,134703474,105031525,68781715,29457446⟩ 22450579 ⟨by decide,by decide,by decide,trialCases73aux⟩
          norm_num[Line53.total,Line53.offset] at price73
          linarith only[b.p9,b.p14,cc73,b.n1,b.n0,gate.wr72,b.p8,xx73,b.p11,b.p15,b.p16,b.r0,b.p10,p2,boostFee,cap32,mboost,price73]
        | skip =>
          obtain ⟨mode73,J73,⟨jbound,viaTrial⟩,tab73⟩:=jets
          cases mode73 with
          | e =>
            obtain ⟨amount73,rb73,trial73⟩:=viaTrial rfl rfl
            have price73:=trial73 ⟨10471424,10471424,-26581760,6355916,6934964,-13290880,-4115508,0,2941961,10465536,0,27219722240,-3681406,1069804,519175,0,0⟩ 0 534902 ⟨by decide,by decide,by decide,payTrial32x73⟩
            norm_num[Line53.total,Line53.offset] at price73
            linarith only[b.n0,b.r0,b.p8,gate.short63,step,b.p9,p2,b.p15,cc73,b.p10,b.p11,xx73,boostFee,b.p14,b.p16,b.n1,rb73,price73]
          | d =>
            simp only[JFee72] at jbound
            have price73:=tab73 ⟨256862656,256862656,-610997440,164655944,140842776,-305498720,-92206712,0,12922858,280886656,0,625661378560,-81962416,0,5533356,10827372,2674198⟩ 0 1639547 ⟨by decide,by decide,by decide,trialCases73jskipd⟩
            norm_num[Line53.total,Line53.offset] at price73
            linarith only[b.p11,b.p16,gate.wr72,b.p15,jbound,b.p8,b.n1,b.p14,xx73,b.p9,cc73,p2,b.p10,b.n0,boostFee,cap32,b.r0,price73]
          | z =>
            simp only[JFee72] at jbound
            have price73:=tab73 ⟨103841877612888,103841877612888,-400429363393032,94641501663204,105573180033312,-200214681696516,-9200375949684,0,38643844461618,160162067312056,0,410039668114464768,-109624970709021,0,15037100272925,0,2155818785719⟩ 0 0 ⟨by decide,by decide,by decide,trialCases73jskipz⟩
            norm_num[Line53.total,Line53.offset] at price73
            linarith only[b.p16,b.r0,b.p15,b.n1,b.n0,b.p11,b.p14,b.p10,cc73,xx73,boostFee,b.p9,gate.wr72,b.p8,cap32,p2,price73]
    · left
      linarith only[b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.r0,b.r3,mn,band.cap,band.cc,band.xx,fee,gate.cross3,mark1,p0,p1,p2]
  · rw[max_eq_right cut] at fee
    have G32rangei0b068:=prices ⟨34805262,2399847,-30426064,7331990,7881642,-15213032,-4595526,2357837,1054845,35141889,0,5000000000,-4480678,20,586583,0,237155⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact priceG32rangei0b0x68⟩
    norm_num[Line53.total,Line53.offset] at G32rangei0b068
    constructor
    · rcases band.layer32 rfl with short|tall|step
      ·linarith only[G32rangei0b068,b.p10,cc73,gate.short41b,b.p8,b.p11,short,b.p9,b.n3,gate.cross15,band.cap,mn,p0,cut,fee,b.p15]
      ·linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,mn,band.cc,band.xx,fee,cut,gate.short41b,p2,tall]
      ·linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,mn,band.cc,band.xx,fee,cut,gate.short41b,gate.cross13,p0,p2,G32rangei0b068,step]
    · rcases band.layer32 rfl with short|tall|step
      ·linarith only[b.n3,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross15,mark1,G32rangei0b068,short]
      ·linarith only[b.n3,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,mn,band.cc,band.xx,fee,cut,gate.short41b,p2,tall]
      ·linarith only[b.n3,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,mn,band.cc,band.xx,fee,cut,gate.short41b,gate.cross15,mark1,G32rangei0b068,step]
    · linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,mark0,p1,p2]
    · rcases rangeJoin32x70 band with u70a|⟨u70a,u70b,u70c⟩|u70a|⟨u70a,u70b⟩
      ·linarith only[b.n3,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,gate.cross15,band.cap,band.cc,fee,mn,p0,cut,G32rangei0b068,u70a]
      ·linarith only[b.n3,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,gate.cross15,band.cc,fee,mn,p0,cut,G32rangei0b068,u70b,u70c]
      ·linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,band.cc,band.xx,fee,mn,p2,cut,u70a]
      ·linarith only[b.n3,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,gate.cross15,band.cc,band.xx,fee,mn,p0,p2,cut,G32rangei0b068,u70b]
    · linarith only[b.n3,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,mark1,p0,p1,p2]
    · linarith only[b.n3,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,mark0,p0,p1,p2]
    · linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,mark0,p1,p2]
    · rcases band.layer32 rfl with next69|next69|next69
      ·linarith only[b.n3,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,gate.cross15,gate.crossFour68,band.cap,band.cc,fee,mn,cut,G32rangei0b068,next69]
      ·linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,band.cc,band.xx,fee,mn,p2,cut,next69]
      ·linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,gate.cross15,band.cc,band.xx,fee,mark0,mn,p2,cut,G32rangei0b068,next69]
    · linarith only[b.n3,b.n0,b.p8,b.p9,b.p11,b.p17,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,mark1,p0,p1,p2]
    · linarith only[b.n0,b.n3,b.p8,b.p10,b.p11,b.p15,b.p17,mn,band.cap,band.cc,band.xx,fee,cut,gate.short41b,mark0,p2]
    · rcases band.layer32 rfl with short|tall|step
      · linarith only[b.n3,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,mn,band.cap,band.cc,fee,cut,gate.short63,gate.cross15,G32rangei0b068,short]
      · linarith only[b.n3,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,mn,band.cc,band.xx,fee,cut,gate.short41b,p2,tall]
      · have boostFee:=gain.1.1
        rw[max_eq_right cut] at boostFee
        norm_num at boostFee
        rcases band.price32x73 rfl with tiny|capH|⟨_,capL|cap32⟩
        · have capL:(x 15-2*x 19)≤15744:=by linarith only[tiny]
          linarith only[gate.short41b,boostFee,b.p10,cut,step,b.p15,mn,gate.cross15,b.p9,b.p8,b.n0,G32rangei0b068,b.n1,b.p11,capL,cc73]
        · linarith only[capH,mn,b.n1,boostFee,gate.wr72,b.p8,b.p9,b.n0,b.p11,p2,b.p15,cut,b.p10,xx73,cc73]
        · linarith only[gate.short41b,boostFee,b.p10,cut,step,b.p15,mn,gate.cross15,b.p9,b.p8,b.n0,G32rangei0b068,b.n1,b.p11,capL,cc73]
        cases sel with
        | psi =>
          have bound73:=gain.1
          simp only[Boost72,max_eq_right cut] at bound73
          have mboost:=bound73.2
          norm_num at mboost
          obtain ⟨mode73,J73,⟨jbound,viaTrial⟩,tab73⟩:=jets
          cases mode73 with
          | e =>
            simp only[JFee72] at jbound
            have price73:=tab73 ⟨2289481344,2289481344,-6292660160,1451261700,1695068380,-3146330080,-838219644,0,56720072,2527961344,0,6443684003840,-952910768,0,98322815,0,30634288⟩ 39368898 11924382 ⟨by decide,by decide,by decide,trialCases73jpsie⟩
            norm_num[Line53.total,Line53.offset] at price73
            linarith only[b.n3,gate.wr72,b.p10,cut,cc73,b.n0,b.p15,price73,cap32,mn,b.p8,b.n1,b.p11,mboost,boostFee,b.p9,jbound]
          | d =>
            simp only[JFee72] at jbound
            have price73:=tab73 ⟨1322042689929920,1322042689929920,-3530971889092288,862501468938392,902984475607752,-1765485944546144,-459541220991528,0,33260487484900,1476605098510944,0,3615715214430502912,-547689866076844,0,55171435767067,0,16981771367392⟩ 27213778234695 5442755646939 ⟨by decide,by decide,by decide,trialCases73jpsid⟩
            norm_num[Line53.total,Line53.offset] at price73
            linarith only[xx73,b.p10,b.p15,b.p11,boostFee,mn,gate.wr72,cut,cc73,b.n1,cap32,jbound,b.p8,p2,b.p9,mboost,b.n0,price73]
          | z =>
            simp only[JFee72] at jbound
            have price73:=tab73 ⟨103841877612888,103841877612888,-400429363393032,94641501663204,105573180033312,-200214681696516,-9200375949684,0,38643844461618,160162067312056,0,410039668114464768,-109624970709021,0,15037100272925,0,2155818785719⟩ 0 0 ⟨by decide,by decide,by decide,trialCases73jpsiz⟩
            norm_num[Line53.total,Line53.offset] at price73
            linarith only[b.n3,cap32,b.n1,b.p11,b.n0,xx73,gate.highPeak72,cut,b.p9,b.p14,b.p10,p2,b.p8,cc73,b.p15,price73,boostFee]
        | aux =>
          have bound73:=gain.1
          simp only[Boost72,max_eq_right cut] at bound73
          have mboost:=bound73.2
          norm_num at mboost
          have price73:=duo ⟨2495732048,2495732048,-6722017600,1800908220,1560100580,-3361008800,-694823828,0,157869042,2947171680,0,0,-1228346944,134703474,105031525,68781715,29457446⟩ 22450579 ⟨by decide,by decide,by decide,trialCases73aux⟩
          norm_num[Line53.total,Line53.offset] at price73
          linarith only[b.n3,b.p8,b.n1,mboost,gate.wr72,xx73,cap32,cc73,b.p15,b.p10,mn,boostFee,b.p11,b.n0,cut,b.p9,price73]
        | skip =>
          obtain ⟨mode73,J73,⟨jbound,viaTrial⟩,tab73⟩:=jets
          cases mode73 with
          | e =>
            obtain ⟨amount73,rb73,trial73⟩:=viaTrial rfl rfl
            have price73:=trial73 ⟨10471424,10471424,-26581760,6355916,6934964,-13290880,-4115508,0,2941961,10465536,0,27219722240,-3681406,1069804,519175,0,0⟩ 0 534902 ⟨by decide,by decide,by decide,payTrial32x73⟩
            norm_num[Line53.total,Line53.offset] at price73
            linarith only[b.n3,b.p15,b.p9,b.n0,b.n1,price73,cut,cap32,cc73,gate.wr72,rb73,b.p8,b.p10,b.p11,mn]
          | d =>
            simp only[JFee72] at jbound
            have price73:=tab73 ⟨256862656,256862656,-610997440,164655944,140842776,-305498720,-92206712,0,12922858,280886656,0,625661378560,-81962416,0,5533356,10827372,2674198⟩ 0 1639547 ⟨by decide,by decide,by decide,trialCases73jskipd⟩
            norm_num[Line53.total,Line53.offset] at price73
            linarith only[b.n3,cc73,b.p8,xx73,cap32,b.p9,b.n1,b.p10,b.p15,gate.wr72,b.n0,cut,boostFee,b.p11,price73,jbound,mn]
          | z =>
            simp only[JFee72] at jbound
            have price73:=tab73 ⟨103841877612888,103841877612888,-400429363393032,94641501663204,105573180033312,-200214681696516,-9200375949684,0,38643844461618,160162067312056,0,410039668114464768,-109624970709021,0,15037100272925,0,2155818785719⟩ 0 0 ⟨by decide,by decide,by decide,trialCases73jskipz⟩
            norm_num[Line53.total,Line53.offset] at price73
            linarith only[b.n3,b.p15,price73,boostFee,b.p8,b.p14,gate.highPeak72,cap32,cut,b.p9,cc73,b.n0,p2,b.p11,b.n1,b.p10,xx73]
    · left
      linarith only[b.n3,b.n0,b.p8,b.p9,b.p11,b.p17,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,mark1,p0,p1,p2]
end
section
theorem caseP64x60 (gate:StableGuard63 x z) (b:Plain53 x z) (ri:wall1RowI x) (le:lossE x)
  (w:Witness53 .p 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have sharedQuote7:=prices ⟨86774549,38383218,-47500848,14066687,24316731,-27838845,-13772407,-5271987,1649294,16911715,0,5000000000,-7722151,20,574557,460158,673916⟩
  have sharedQuote8:=prices ⟨10000450,350,-9408920,3846751,3929849,-7776000,-2611683,0,297605,5818668,0,5000000000,-1723971,20,44687,76814,220804⟩
  have sharedQuote9:=prices ⟨11569623253,784813127,-10210967464,2498004044,2607481588,-5105485232,-1797455892,0,316535647,7402002839,0,50000000200,-1103804826,101663167,18848923,73186942,134808085⟩
  have cut73:=band.cutAll73 (by decide)
  norm_num at cut73
  have Join70P64u298low:=prices ⟨34805262,2399847,-30426064,7450674,7762958,17529310,-4931132,2357837,852111,50,0,5000000000,-3821275,1085719,248994,89960,425911⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact certJoin70P64u298low⟩
  have mn:=band.mn
  norm_num at mn
  have p0:=prices ⟨298262753,109817879,-415363707,102202596,105479308,-135875186,-68636716,0,9991474,83547741,0,5000000000,-48871723,10511091,1579502,3481622,5351479⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteP64x0x60⟩
  have p1:=prices ⟨318909531,204880126,-321993049,82544294,125419409,-153391497,-76910391,-24254499,10101325,0,0,5000000000,-38959972,20,1255291,4726359,3293293⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteP64x1x60⟩
  have capvariation:=prices ⟨276216666,88108458,-134840195,32258905,35161792,-67420097,-23000984,0,3691220,32970528,0,5000000000,-15196810,20,328127,1588746,1519686⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact capP64variationx65⟩
  have P64high0Price:=prices ⟨31351801,15676026,-24569925,5890677,6394885,-12284962,-4225125,0,749309,9190608,0,5000000000,-2774238,20,59686,290323,277429⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact upperP640x66⟩
  have P64volumePrice:=prices ⟨80652459,30323473,-47251074,19304718,19813251,-39117368,-12163137,2335810,1257436,50,0,5000000000,-9775631,20,420693,664315,1019641⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact capP64volumex65⟩
  simp only[Fee53] at fee
  rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  · rw[max_eq_left cut] at fee
    have P64gapi0b068:=sharedQuote7 ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact priceP64gapi0b0x68⟩
    have P64lowi0b068:=sharedQuote8 ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact priceP64lowi0b0x68⟩
    refine fits_of_close_left ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,joint,cr,xr,sr,back] 24 477770886705089471934974979244071285 [Qj,QB,Wd,Wt,Wl,Xx,Wo,WR,Xj,V2,WfP,Qcx,V4,Qc1,QtF,Ym,YR,Bo,QBq,WE,Wa] [532731049717202154423945988459296,6174351861985050727583172144,61381755447879952840820037812,55526588833903664207742747119,339621393248162873367628732,qW1,9212645338842502779438436768,339621393248162873367628732,-63069581940959052561773956008,7883697742619881570221744501,375708428417595554381686064,13736270813217636608,278391685489533376761989380400,3613957667926879033592602164,941371271319427023557856432,5323654303744297060559018440,37854553723298680752,463754464759694848,47301035738110665478576,475984196964583267480191197744,-72282227279801555341212392776,qW1] rfl (by decide +kernel) ⟨b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,gate.short41b,gate.cross13,band.cap,band.cc,band.xx,fee,p0,P64volumePrice,P64lowi0b068,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · rcases band.low6471 rfl with s0j0|s0j0|⟨s0j0,s0j1⟩
      · rcases band.price64 rfl with s1j0|s1j0|⟨s1j0,_,s1j1,s1j2⟩
        · linarith only[s1j0,s0j0]
        · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,sr,cr,joint,back,xr] 24 94859212632092863361356093 [Wo,QgJ,Wt,W1e,Wl,WR,V4,Wd,QB,Uf,Bp,Xj,Qk,QtL,QE6,XF,Xx,Qeo,WE,Wa] [115845545274444534956600,416010506222839300,8096280251609569050,416010506222839300,909669593886722550,18121432921855026400,-12479117991290238200,947962605884027050,11335238748601797725,11881873926209907300,462652204400,208587777300,1559889748911279775,31332867449888556750,365315158377615750,32680925053058002500,74512240830026446,520329458178157500,59609216876662573900,-12999447449468395700,18121432921855026400] rfl (by decide +kernel) ⟨b.p15,s1j0,b.p10,fee,b.p11,b.p16,band.cc,b.p9,b.p8,capvariation,p0,b.r0,b.n1,band.xx,band.cap,gate.wr72,b.p14,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
        · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,sr,xr,cr,joint,back] 24 705725007906445889803349642765 [Qk,XF,W1e,QB,Xj,Wt,QfR,Qau,Wo,Ug,Wl,Jz,WR,Q6r,Uh,Qa,Xx,Wd,Qeo,WE,Wa] [192582193665227088687310000,116046288497651104831800,388275262514681141832,6584428950883035889000,86916744377080577879500,11878330816114587132875,2297676543416387752500,2844651011668227772500,186182288578964000,2297676543416387752500,6752851506268000,134430067641538926411000,16776944689119838489000,-95026646528916697063000,17048807177034576958000,37100462330470000,29518028609010418813600,22982467080091089088000,101368115393202919998625,445624627635360801863600,-118009113609007786151000,134430067641538926411000] rfl (by decide +kernel) ⟨b.n1,gate.wr72,fee,b.p8,b.r0,b.p10,band.xx,gate.cross15,b.p15,Join70P64u298low,b.p11,cut73,b.p16,s1j0,P64high0Price,b.n0,b.p14,b.p9,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,sr,joint,cr,back,xr] 24 46155909166581770411441829389 [Wl,W1e,JA,Ui,Xx,Uj,Xj,Qa,Wt,Wd,QtL,QaC,XF,Qk,QB,Jz,WR,Wo,Qeo,WE,Wa] [196115394538921850388000,8807514267854447262000,432931420376954347500,10931838140720536311000,2378912484534000,1495123902631794276000,483395660319000,777180651279804241125,1606614479606867317450,156558170691285202500,6736590903189484893375,183534820712415430500,10392612208693000,27327636472653336719,8054281281205709516725,5698791662735230297500,1097223647191885207500,-6217445210238433929000,156558170691285202500,28913452162439564727200,-7712569112870228205000,8807514267854447262000] rfl (by decide +kernel) ⟨b.p11,fee,s0j0,P64high0Price,b.p14,Join70P64u298low,b.r0,b.n0,b.p10,b.p9,band.xx,gate.cross3,gate.wr72,b.n1,b.p8,cut73,b.p16,b.p15,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,xr,joint,sr,cr,back] 24 9213358869532816336273387938717 [Qa,Qgs,Qk,JB,XF,Qso,Wd,Wl,Wt,Xx,Xj,Wo,Uk,WR,QB,Ul,Qau,Um,Qeo,WE,Wa] [2653119063051324909845470000,419574693224974606305400,36620112003828352394500,1645380273656479242779700,17048807177034576958000,4877183237566928486908,86255731891999238779000,1341086346449428611647125,1755255224617805179059000,31108691078217133062500,298126436250461978992000,154900971802010846122375,31108691078217133062500,95710964225744000,-1239207774416086768979000,1135651337409761794569500,218696309916681072819000,2638838769830512000,474885867373806000,5815281270054083769156400,-1537334210666548747971000,1755255224617805179059000] rfl (by decide +kernel) ⟨b.n0,band.xx,b.n1,s0j1,gate.wr72,fee,b.p9,b.p11,b.p10,b.p14,b.r0,b.p15,Join70P64u298low,b.p16,b.p8,cut73,gate.cross15,P64high0Price,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,joint,cr,xr,sr,back] 24 4289619936339345244345321238040288635 [Qj,Wd,Wt,Wl,Xx,Wo,WR,ZO,Xj,QdD,Qcx,V4,Qc1,QtF,QaC,Ym,YA,YB,QSc,WE,Wa] [10872390654653526016840824688288102,qQ4,230122195550375432129297378911,qS8,167017377742223083744757259824,qQ5,qS8,-334034755484446167489514519648,97617472886365799451437881795,41754344435555770936189314956,520753302773708243454864686149,qS9,qW2,qW3,qW4,2555313719186977671909588,392682634468512476548,5315610153885833577844,45218043637200004411472,qT0,-1447653894199210129908144686664,qT1] rfl (by decide +kernel) ⟨b.n3,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.r0,mn,band.cap,band.cc,band.xx,fee,gate.cross3,p0,p1,P64gapi0b068,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · rcases band.price64 rfl with s0j0|s0j0|⟨s0j0,_,s0j1,s0j2⟩
      · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,sr,cr,joint,back,xr] 24 545428322923090028942588015693 [Xj,QB,Qau,Wt,XF,W1e,Xx,Bp,Un,Qv4,Wd,QE6,Wo,WE3,QtL,Qa,WR,Wl,Qh6,WE,Wa] [127844939024367820703066000,8883162726503647558475,70492581985264800185500,105337533689612800,2966781609559383505300,334850761291754286296,5619993666742932442350,10601298345692125244000,1796279165296900,3820603605593600,87361032656317465177400,74157281238686913457825,150075257496101868982900,2966781609559383505300,10601527467885823360100,1649416640099630956950,88434712480914559396000,-71065301812029180467800,106025232891279390419400,344287900498393526075500,-81666600157721305711800,106025232891279390419400] rfl (by decide +kernel) ⟨b.r0,b.p8,gate.cross15,b.p10,gate.wr72,fee,b.p14,p0,Join70P64u298low,s0j0,b.p9,band.cap,b.p15,cut73,band.xx,b.n0,b.p16,b.p11,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,cr,joint,back,xr,sr] 24 5887740938742946606653 [Uo,Wt,Xx,Qa,QcN,Wl,ZO,QgJ,Qlk,Wo,Xj,WR,XF,Qj,Qk,Qge,Wa6,Wd,Qau,Wa,WE] [11068874349643563500,85519000,632485482352500,133023992069500,1676603142216550,26883667321000,71573074594000,188471753681750,2499030787543500,14202888621250,632485482352500,17893268648500,-143146149188000,1209275726301,12027242244800,1693480876276775,4275950000,43599339339500,769022744600250,2335810000,825460089321000,-276170141257500] rfl (by decide +kernel) ⟨P64volumePrice,b.p10,b.p14,b.n0,band.cc,b.p11,b.p17,s0j0,band.xx,b.p15,b.r0,b.p16,gate.wr72,b.n3,b.n1,band.cap,fee,b.p9,gate.cross15,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,xr,sr,cr,joint,back] 24 10896919928924004461742924286887 [Qgs,Wo,Wl,QLq,QB,Xj,Xx,Up,Qj,Qau,Qa,Jz,Wd,Wt,Q6r,V2,WR,Uq,Qh6,WE,Wa] [4279893439829287402302098600,33642565390952926975000,57818778235275057420000,2119521087370299194967000,112055309962058744375500,1408901225535002504424000,177654965458824172635750,210917492870439271476000,37100462330470000,6773325948633575119768,1655136188822153000,2088546666656309590148042,210921101872906722300500,1442949128178925968277250,57818778235275057420000,154983140968234379941000,7104808305132657350439,-1421239723670593381086000,60031966472611000,6806588551243670651563042,-1632157216541032652562000,2119521087370299194967000] rfl (by decide +kernel) ⟨band.xx,b.p15,b.p11,fee,b.p8,b.r0,b.p14,p0,b.n3,gate.cross15,b.n0,cut73,b.p9,b.p10,s0j0,gate.short41b,b.p16,Join70P64u298low,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,joint,cr,xr,sr,back] 24 83449713445042610368154192529420238072023437 [Qa,Wd,Wt,Wl,Xx,Wo,WR,ZO,Xj,Qcx,V4,Qc1,QtF,QaC,Ym,YA,YS,YB,Qzh,WE,Wa] [58062820730339469190161187205834600706960,29286732047203425534384929457067596924,5497412724104149024451398918127080055,qL3,1114636533214803879959484383725095172,318107841068281463914665571106328000,qL3,-2229273066429607759918968767450190344,1749270193933789279119364000797658916,278659133303700969989871095931273793,21029664666353167663856684259670611888,473794717477213252705499653017732924,177290539027621729886403640666199004,396954968565846193758963178951599840,60658712589009941137623312681684,55031598843245748545848863120,5200972200479024509604856,1749878458893215337603232631256,20663305646418251342220831648,6761564494069288418442696287160657684,-2547380907497889223833634338556518344,8111717308949960996436940386915730836] rfl (by decide +kernel) ⟨b.n0,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.r0,band.cap,band.cc,band.xx,fee,gate.cross3,p0,p1,P64high0Price,P64gapi0b068,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,joint,cr,xr,sr,back] 24 1573752956416790137159418657651731749 [Qa,Qk,Wd,Wt,Wl,Xx,Wo,WR,ZO,Xj,Qcx,V4,Qc1,QtF,QaC,YA,YS,YB,QSa,WE,Wa] [5251279972864598275623308418931740,31500367182439464094940640,4943034637736377809313656,75339016021518660787287689263,qT2,58726840755449632424695816868,32114654549934258458825187408,qT2,-117453681510899264849391633736,31287517079968552489011457012,14681710188862408106173954217,442128979764849163228751141712,10779652394368405188866869440,3007625614653972264829994088,8809265430027247070000648688,1127081211406027758875640,76522238554474488,1653126776917674984,26142457256680839845616,261432674349946018421734594944,-149568336060833523308216821144,183876909075323842380741644916] rfl (by decide +kernel) ⟨b.n0,b.n1,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.r0,band.cap,band.cc,band.xx,fee,gate.cross3,p1,P64high0Price,P64gapi0b068,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · apply lt_of_not_ge;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,joint,cr,xr,sr,back] 24 4515886689381556267305202265282816603 [Qj,Wd,Wt,Wl,Xx,Wo,WR,ZO,Xj,QdD,Qcx,V4,Qc1,QtF,QaC,Ym,YA,YB,QRG,WE,Wa] [10038592500854302920851341239200662,qT3,291907694950728056444843541793,qT4,151815898088535227283237557240,qW5,qT4,-303631796177070454566475114480,110827085188403423113144618495,37953974522133806820809389310,2856302716633062740742639145,qQ6,qW6,qY6,qW7,3113107218550752557317476,3648415796442252757108,29324725605937437460,57934773356982082250336,qT5,-380604511345827734274435576648,qT6] rfl (by decide +kernel) ⟨b.n3,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.r0,mn,band.cap,band.cc,band.xx,fee,gate.cross3,p0,p1,P64gapi0b068,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · rcases band.price64 rfl with u70a|u70a|⟨_,_,u70a,u70b⟩
      · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,joint,cr,xr,sr,back] 24 234420831386933435136540636009 [Qa,Wd,Wt,Wl,Wo,WR,ZO,Xj,Qks,Qau,Qcx,V4,Qc1,QtF,QdD,YS,Bq,Qv4,Qhw,WE,Wa] [171385284034569686240854680,4953268388955503640,29343555034450487806129,16003996130210552466528,2404144249380331237124,16003996130210552466528,-4808288498760662474248,4969568617165302795646,601036062345082809281,11680388254582260,164897567616432120,5690995127087628624,1274197431567194738448,134551952247700652886,1273736794818040428576,128862290357617536,586680718728,5980852402006440,128458977695808257513568,59809677726910866594504,-4808288498760662474248,22282418718041542419708] rfl (by decide +kernel) ⟨b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,gate.short63,gate.cross15,band.cap,band.cc,band.xx,fee,mn,P64high0Price,Join70P64u298low,u70a,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,joint,cr,xr,sr,back] 24 7516904027088523362932828362973 [QgJ,Qk,QB,Wd,Wt,Wl,Xx,Wo,WR,Xj,V2,Qau,Qcx,V4,Qc1,QtF,YT,YR,Qhw,WE,Wa] [23538922201386973148540795096,3271168666211106136622040,760663989828362787461184,844757538780260196723972,1031962634446464865659353,85519261571741470789924,1249196520807138997638160,177273466304723023234296,85519261571741470789924,-808877964053757601828376,101109745506719700228547,3261258157862830060720,2790902072377898400,537424249247522139656544,47163192150851225840080,23444209505552091755652,64479344693922458089944,16299985860184448,102180894134234160,717419618994009225109104,-986151430358480625062672,1249196520807138997638160] rfl (by decide +kernel) ⟨u70a,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,gate.short41b,gate.cross15,band.cap,band.cc,band.xx,fee,capvariation,P64volumePrice,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      · have fin72x0:=sharedQuote9 ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact jpayP64x534⟩
        apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,cr,xr,sr,joint,back] 24 1370395303234839080859671768454482022072715 [V2,XF,Qau,Wd,Wt,Wl,Wo,WR,ZO,Xj,QcN,QfR,Qso,Br,QdD,Bs,Jm,Bt,Qhw,WE,Wa] [867690735754011608414868510893474253410,qP2,qW8,23769413425633845784620,85657468669498144823638115082923535,qN3,19364729992637311577515817966331060,qN3,qL9,28233507753846061412585911209427440,4841182498159327894378954491582765,qN9,qO0,qO1,862119165466815923940,5613973352034654566292560235,1021907802864152991960,qO2,105923531944067556536647680,qM0,qL9,qM1] rfl (by decide +kernel) ⟨gate.short41b,gate.wr72,gate.cross15,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,band.cc,band.xx,fee,Join70P64u298low,mn,p0,u70b,fin72x0,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,0,x 13,((1000000*x 1+2387812*x 4+1193814*x 5 - 1107063*x 6 - 79247*z) / 1000000),joint,cr,xr,sr,back] 25 1007284465406502947457354321 [Qk,Qj,Wd,Wl,QbO,WR,ZO,QCC,WwO,QMZ,QdD,Qge,Qfz,Qlk,Wa6,V2,Qau,Bu,QWT,WE,QCc,Wa] [10575608181865487897128000,1049418166862982,1013342294866106442,6696895311108625,5323326648106673500,226324183594985154000,-226324183594985154000,9204707097486100375,238527532300296000000,5323326648106673500,15405537878483700500,357905873551699375,856715224050000,5386322822342679000,2845643870323878750,8735419677655660500,224792780707635699,246961358266152,17134304481000,171341227145866307250,-113162091797492577000,-238527532300296,165386458065920679000] rfl (by decide +kernel) ⟨b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.r2,b.r3,mn,band.cap,band.cc,band.xx,fee,gate.short41b,gate.cross15,P64volumePrice,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (1000000*x 1+2387812*x 4+1193814*x 5 - 1107063*x 6 - 79247*z) (by decide : (1000000:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · rcases band.price64 rfl with u70a|u70a|⟨_,_,u70a,u70b⟩
      · rcases band.low6471 rfl with s0j0|s0j0|⟨s0j0,s0j1⟩
        · linarith only[s0j0,u70a]
        · apply lt_of_not_ge;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,cr,joint,back,xr,sr] 24 62170104907122773 [Wo,Wl,QB,Qa,Jo,Wa6,Qlk,Xj,JA,QuI,WR,Qk,Xx,Qks,YC,Wt,Wd,QmY,Wa,WE] [20868165894544,4591786100,12078973136,9446099548,36892297568,1632,226382064,118451784,658218397,7499536128,830190332,-5265747176,265492208,2544807160,49138760,611436144,4591786100,9199314879,3636090352,4806792432,-7810554336] rfl (by decide +kernel) ⟨b.p15,b.p11,b.p8,b.n0,P64high0Price,fee,band.xx,b.r0,s0j0,band.mn,b.p16,b.n1,b.p14,gate.short63,cut73,b.p10,b.p9,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),trivial⟩
        · apply lt_of_not_ge;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,cr,joint,back,xr,sr] 24 62167904516596901 [Jo,Qa,Qlk,Wa6,Qks,QuI,Wt,Wd,Wl,Wo,Xj,WR,QcN,QB,JB,Qk,Xx,QmY,Wa,WE] [20367812509456,1632,36892297568,118451784,226382064,49138760,1077318278,4591786100,9199314879,12078973136,4591786100,658218397,-5265747176,305718072,9446099548,58590126,265492208,2427626908,3636090352,4806792432,-7693374084] rfl (by decide +kernel) ⟨P64high0Price,b.n0,band.xx,fee,gate.short63,band.mn,b.p10,b.p9,b.p11,b.p15,b.r0,b.p16,band.cc,b.p8,s0j1,b.n1,b.p14,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      · apply lt_of_not_ge;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,joint,cr,xr,sr,back] 24 1254472736419288248420626725753 [QgJ,Qa,Qk,Wd,Wt,Wl,Xx,Wo,WR,ZO,Xj,V2,Qau,Qcx,V4,Qc1,QtF,YT,YR,WE,Wa] [2381182765318856587880555800,532409616789503103942120,358709809497004612554552,361559346293056881970896,163839098306454342793425,134750427214241706548480,15248857765653809537700,28340338778482168737420,134750427214241706548480,-30497715531307619075400,40153797261799927188830,3812214441413452384425,257647339556750503652,497631722355481200,9551227054502453520,5727662156562544649120,3025952904484712625210,9288803218627661157660,262060072840,18219361704983880,-58838054309789787812820,175864046812853518293020] rfl (by decide +kernel) ⟨u70a,b.n0,b.n1,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.r0,gate.short41b,gate.cross15,band.cap,band.cc,band.xx,fee,capvariation,P64volumePrice,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      · apply lt_of_not_ge;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,cr,xr,sr,joint,back] 24 42135112669459683 [Qa,Qk,QB,Wd,Wt,Wl,Xx,Wo,ZO,Qks,QcN,QfR,Qso,Bv,Bw,Jm,QmY,WE,Wa] [11196885550466,18446148784,132746104,773739392,4928766638,6245203432,773739392,136495176,6245203432,1316436794,24569380,152859036,59225892,113191032,816,450773950,29295063,1818045176,-136495176,2403396216] rfl (by decide +kernel) ⟨b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p17,gate.short63,band.cc,band.xx,fee,P64high0Price,u70a,u70b,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,0,x 11,x 16,0,x 13,joint,cr,xr,sr,back] 24 41691990787529759368071392250015066760698987153745 [Qa,Qj,Wd,QbO,Xx,WR,QMZ,Qcx,V4,Qc1,QtF,QaC,Qau,Ym,YA,YT,YR,QGH,WE,Wa] [75106150806456424120445865360577418890426923201,21249769394564121557617819750567350848161429,762649085598324122660725235983560400411140,2477366444729027919814505464869070778390276,6977460892882631050718804329469042615521040,54397292172933680159625192443052679758740,-6977460892882631050718804329469042615521040,498390063777330789337057452104931615394360,2888356654297051957990027902967789080022028,225177801517123173159279204789317394323444,100168713980708881502844951317229110244752,176872110613173709009165669864416138307558,16321973332184260287029755335754716151,19692693260792449497185187755368731325,12629787810612348728901151731619100,53079062963532704092402451426262008,55600113424015153403937802941660576,26339227738145145772426925452301296,1175007305077648423354599749513503641435807,-3543127738614249205519027357177573987519260,3987120510218646314696459616839452923154880] rfl (by decide +kernel) ⟨b.n0,b.n3,b.p9,b.p13,b.p14,b.p16,b.r3,band.cap,band.cc,band.xx,fee,gate.cross3,gate.cross15,p0,p1,capvariation,P64volumePrice,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
  rw[max_eq_right cut] at fee
  have P64gapi0b068:=sharedQuote7 ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact priceP64gapi0b0x68⟩
  have P64lowi0b068:=sharedQuote8 ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact priceP64lowi0b0x68⟩
  refine fits_of_close_left ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,joint,cr,xr,sr,back] 24 194373258758068534789803 [Qj,QB,Wd,Wt,Wl,Xx,Wo,V2,Qcx,V4,Qc1,QsQ,QdD,Ym,Xu,Bo,QBq,WE,Wa] [218454091381234090264,2512129525079860,63455880306077476,qQ7,qQ7,63455880306077476,3736596285696184,qQ7,152844850260500,113256243946852404,1470184823269535,382941203949148,2165692094072206,12823012296065159,15401300,8497141293448419,19243149828,193637645430636500,-3736596285696184,37798829342891814] rfl (by decide +kernel) ⟨b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,gate.short41b,band.cap,band.cc,band.xx,fee,mn,p0,cut,P64lowi0b068,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
  · rcases band.low6471 rfl with s0j0|s0j0|⟨s0j0,s0j1⟩
    · rcases band.price64 rfl with s1j0|s1j0|⟨s1j0,_,s1j1,s1j2⟩
      · linarith only[s1j0,s0j0]
      · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,xr,cr,sr,joint,back] 24 47467304343171122371620897 [XF,Qk,QuI,Wl,Xu,Qgs,WE3,QqK,Wo,Wt,Wd,QZ0,QB,Ur,Us,QgJ,Qeo,Wa] [62628662398453898031900,37256120415013223,15666433724944278375,2515715830336006650,15300275456572632300,2210109903935837000,182657579188807875,947962605884027050,454834796943361275,qN4,qN4,qN4,16340462526529001250,15300275456572632300,231326102200,104293888650,4178222490349323900,29804608438331286950,9060716460927513200] rfl (by decide +kernel) ⟨gate.wr72,b.n1,band.mn,b.p11,cut,band.xx,cut73,fee,b.p15,b.p10,b.p9,band.cap,b.p8,capvariation,p0,s1j0,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,xr,cr,joint,back,sr] 24 25326896770296730205758423239 [Qk,Qgs,XF,Wd,Wl,QuI,Qau,WE3,Qa,WPf,QB,Wt,Ut,Wo,Xu,QUl,B4,Qeo,Wa] [7664531078898541976522500,4430190570346622381850,101022582886403069375,13541617250778221894,2395958669570934550000,8231545196654457685500,1293164769201534510625,7105716695583000,601353973510646666750,1129021626294595946200,602907069843704566500,8231545196654457685500,1788284883481371973000,1312005528972500,1788284883481371973000,1229809628384304125125,236878169337999916750,257725104021000,15985912538277813653700,4824413262533849768250] rfl (by decide +kernel) ⟨b.n1,band.xx,gate.wr72,b.p9,b.p11,band.mn,gate.cross15,cut73,b.n0,s1j0,b.p8,b.p10,P64high0Price,b.p15,cut,fee,Join70P64u298low,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,cr,sr,joint,back,xr] 24 1724905866615541510421364313 [XF,QB,Qau,YC,Qk,Wt,QuI,Wl,Q2F,Xu,B5,B6,Qa,Wo,QtL,Wd,B7,Qeo,Wa] [576107055710401304250000,884061787134006131,560355042499332685000,525309578741000,40887564718293946500,327627672584557937025,121868665505994591000,88119362460555994000,560355042499332685000,16190393153747286500,83497249394624263000,87467025084000,19053034567000,83691015407057253050,121868665505994591000,6776925028277363000,166792615370346170000,401938046562469711000,1088182312140527670800,328598971095095013000] rfl (by decide +kernel) ⟨gate.wr72,b.p8,gate.cross15,cut73,b.n1,b.p10,band.mn,b.p11,fee,cut,P64high0Price,Join70P64u298low,b.n0,b.p15,band.xx,b.p9,s0j0,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,cr,joint,back,xr,sr] 24 330616224295521265857949028463 [XF,YC,Wt,Ju,Qlk,QB,Qau,Wl,Wo,QUl,JB,Wd,Xu,QuI,Jo,Qa,Qk,Qeo,Wa] [104918335025182428300476500,170020553573497307081,7838452928648675197250,23359038678042414580000,3630112222380000,1300538312891496320375,107414387719036342930500,100085512132740000,107414387719036342930500,23359038678042414580000,3102577757551269627250,602907069843704566500,31918251590122206640000,16008822771232798676125,16890291924719945448625,16793668968840500,15942331353343729736050,62420288617813377235275,208594181787151211385300,62986431146365667069250] rfl (by decide +kernel) ⟨gate.wr72,cut73,b.p10,Join70P64u298low,band.xx,b.p8,gate.cross15,b.p11,b.p15,fee,s0j1,b.p9,cut,band.mn,P64high0Price,b.n0,b.n1,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
  · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,joint,cr,xr,sr,back] 24 3471025472684428095087037694262520863 [Qj,QB,Wd,Wt,Wl,Xx,Wo,QdD,Qcx,V4,Qc1,QsQ,Xu,QaC,Ym,YA,YB,QSc,WE,Wa] [10906263915533985393889937666415334,qQ4,qQ8,7241689357342319869291552248,qT7,qQ8,qQ5,qT7,785388153402297126651059827768,qS9,qW2,qW3,qW4,214554392950237545822670362483,2555313719186977671909588,392682634468512476548,5315610153885833577844,45218043637200004411472,qT0,-1113619138714763962418630167016,qT1] rfl (by decide +kernel) ⟨b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,p0,p1,P64gapi0b068,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
  · rcases band.price64 rfl with s0j0|s0j0|⟨s0j0,_,s0j1,s0j2⟩
    · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,cr,joint,back,xr,sr] 24 272754279072491211391572631897 [XF,YC,Qge,QB,Be,Qa,Qv4,Xu,QuI,Ju,Wt,Wo,Qlk,QUl,Wd,Qau,Wl,Qh6,Wa] [71963665470225360259238600,167425380645877143148,5300763733942911680050,75037628748050934491450,88545267351654285443600,898139582648450,44217356240457279698000,41030191741735701277700,12146331786264362674600,15116000866584263805950,1910301802796800,19249716257786986869600,19249716257786986869600,824708320049815478475,2809996833371466221175,23753896529587985391200,52668766844806400,88545267351654285443600,172143950249196763037750,53012616445639695209700] rfl (by decide +kernel) ⟨gate.wr72,cut73,band.cap,b.p8,p0,b.n0,s0j0,cut,band.mn,Join70P64u298low,b.p10,b.p15,band.xx,fee,b.p9,gate.cross15,b.p11,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,xr,cr,joint,back,sr] 24 16597877041659520803005 [Wl,Qgs,B8,WE3,ZuL,QE6,QB,QuI,QUl,Qk,QgJ,Wd,QaC,XF,Qa,Xu,Wo,Wt,Wa] [41290263462767462500,5176666688557500,54642067773750,329013000,206856395334000,4415854331680,16450650000,5176666688557500,641141052840000,167737572166500,6188027675924125,9870285291612750,2027005334271000,7007430000,2215547858447,5795340944599250,664982404112250,1258493478741000,1258493478741000,3175751591667000] rfl (by decide +kernel) ⟨b.p11,band.xx,P64volumePrice,cut73,gate.highPeak72,band.cap,b.p8,band.mn,fee,b.n1,s0j0,b.p9,gate.cross3,gate.wr72,b.n0,cut,b.p15,b.p10,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,cr,joint,back,xr,sr] 24 10887936435449803028489905356015 [QuI,Qau,Wd,YC,Be,Xu,Wt,Qlk,QUl,Wl,Qk,QB,Qa,Wo,VbM,V2,Ju,Qh6,Wa] [4824550164600675202981253000,604176720554851715565000,1772927500652473000,919395820374816415330000,210921355710655658540500,36736154811230000,485654810061565794272000,767776833446517576843000,33421554227551776755000,111990328464252778515500,3536091204437541260133000,18190970255443458096232,3536091204437541260133000,2024098476470601585520274,767776833446517576843000,153461298135902252699000,6986427562043943512439,64304269942451000,6805282053367453718542810,2116820270457398557527000] rfl (by decide +kernel) ⟨band.mn,gate.cross15,b.p9,cut73,p0,cut,b.p10,band.xx,fee,b.p11,b.n1,b.p8,b.n0,b.p15,s0j0,gate.short41b,Join70P64u298low,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
  · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,joint,cr,xr,sr,back] 24 263260897757265153104910739103163955 [Qa,QB,Wd,Wt,Wl,Xx,Wo,QdD,Qcx,V4,Qc1,QsQ,Xu,QaC,Ym,YS,YB,Qzh,WE,Wa] [223647142915977226411404384329854,112096100351764662466901904174,qW9,11146851122935319420206535184,qX0,qW9,1213750034043113583506618376,qX0,10960066891979043675603946564,80496270268147969391185126276,1813518888626197457187716131,678597873572114168521950661,1519411817236584695821272720,7923193622081053918152502945,232179972152304821051526,210643267427473479684,6697989905322227752564,79170061105569119728,25880793258853188056349367482,-1213750034043113583506618376,31048822155933385359863903314] rfl (by decide +kernel) ⟨b.n0,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,p0,P64high0Price,P64gapi0b068,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
  · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,joint,cr,xr,sr,back] 24 1673166244788850080305165899 [Qa,Qk,QB,Wd,Wt,Wl,Xx,Wo,QdD,Qcx,V4,Qc1,QsQ,Xu,QaC,YS,YB,QSa,WE,Wa] [6714660700159112522620748,23730396885389256,4437592100285772,464297303350691342844,8856186919642380,175854746939232751848,464297303350691342844,40955279646371051148,175854746939232751848,114837226123175627276,564111866568902273948,13753475014683753110,3837317544208786310,11239541142135188184,92367709118724560219,1438012353388296,2782891136,33354765622964,333554143560760920084,-40955279646371051148,234603720544701469670] rfl (by decide +kernel) ⟨b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,P64high0Price,P64gapi0b068,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
  · apply lt_of_not_ge;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,joint,cr,xr,sr,back] 24 3586480382798948247298294434636567447 [Qj,QB,Wd,Wt,Wl,Xx,Wo,QdD,Qcx,V4,Qc1,QsQ,Xu,QaC,Ym,YA,YB,QRG,WE,Wa] [10072210802713751068102078157694742,qT3,qQ9,67218686195923212869270755368,qT8,qQ9,qW5,qT8,265499285993571713137124814880,qQ6,qW6,qY6,qW7,203978817123800768590984221447,3113107218550752557317476,3648415796442252757108,29324725605937437460,57934773356982082250336,qT5,-76972715168757279707960462168,qT6] rfl (by decide +kernel) ⟨b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,p0,p1,P64gapi0b068,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
  · rcases band.price64 rfl with u70a|u70a|⟨_,_,u70a,u70b⟩
    · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,joint,cr,xr,sr,back] 24 32123493762767678190795632631 [Qa,QB,Wd,Wt,Wl,Wo,Qks,Qau,Qcx,V4,Qc1,QsQ,QdD,YS,Xu,Bq,Qv4,Qhw,Wa] [28721519880247921232841540,825544731492583940,6171640741855468414208,3761813038374989430440,1411500524210046352060,6171640741855468414208,1411500524210046352060,1946731375763710,27482927936072020,948499187847938104,212366238594532456408,22425325374616775481,212289465803006738096,1228973621472665275051,97780119788,804373212818258862603,996808733667740,21409829615968042918928,9968279621151811099084,3713736453006923736618] rfl (by decide +kernel) ⟨b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short63,gate.cross15,band.cap,band.cc,band.xx,fee,mn,P64high0Price,cut,Join70P64u298low,u70a,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,joint,cr,xr,sr,back] 24 1885116921549695304760739082375 [QgJ,Qk,QB,Wd,Wt,Wl,Wo,V2,Qau,Qcx,V4,Qc1,QsQ,QdD,YT,YR,Xu,Qhw,Wa] [6620948340294873343560380470,839951349840866912059797,190165997457090696865296,514518621215224149866634,182158349481576441243428,122489560899655067926028,514518621215224149866634,122489560899655067926028,815314539465707515180,697725518094474600,134356062311880534914136,11790798037712806460020,5861052376388022938913,16119836173480614522486,78950562218629322324260,4074996465046112,25545223533558540,68870073159758471183575,179354904748502306277276,312299130201784749409540] rfl (by decide +kernel) ⟨u70a,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,gate.cross15,band.cap,band.cc,band.xx,fee,mn,capvariation,P64volumePrice,cut,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · have fin72x0:=sharedQuote9 ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact jpayP64x534⟩
      apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,cr,xr,sr,joint,back] 24 1133606286929402787006217531900650553149895 [V2,XF,Qau,QB,Wd,Wt,Wl,Wo,QcN,QfR,QqK,Br,QdD,Bs,Xu,Jm,Bt,Qhw,Wa] [873783310185561480157601532227971341410,qP2,qW8,23769413425633845784620,qM2,42900413421174099727915340398747800,qN5,qM2,qN5,qN9,qO0,qO1,862119165466815923940,47598243360456725024756295468318735,1021907802864152991960,33318883412763115735975396872947520,qO2,105923531944067556536647680,qM0,qM1] rfl (by decide +kernel) ⟨gate.short41b,gate.wr72,gate.cross15,b.p8,b.p9,b.p10,b.p11,b.p15,band.cc,band.xx,fee,Join70P64u298low,mn,p0,cut,u70b,fin72x0,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
  · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,((1000000*x 1+2387812*x 4+1193814*x 5 - 1107063*x 6 - 79247*z) / 1000000),joint,cr,xr,sr,back] 25 494003507132222157597299941 [Qk,Qj,QB,Wt,Wl,Wo,ZO,QCC,QdD,Qge,Qfz,Qlk,QUl,Xu,V2,Qau,Bu,QWT,QCc,Wa] [3531321872643760455409000,349806055620994,337780764955368814,15418931669105917750,8585525450385556750,15418931669105917750,8585525450385556750,21926352033640426750,79509177433432000000,48112590107774262000,285571741350000,1795440940780893000,948547956774626250,2911806559218553500,18174147105743258875,74930926902545233,82320452755384,5711434827000,57113742381955435750,-79509177433432,55128819355306893000] rfl (by decide +kernel) ⟨b.n1,b.n3,b.p8,b.p10,b.p11,b.p15,b.p17,b.op1,mn,band.cap,band.cc,band.xx,fee,cut,gate.short41b,gate.cross15,P64volumePrice,qNeg,(div_mul_cancel₀ (1000000*x 1+2387812*x 4+1193814*x 5 - 1107063*x 6 - 79247*z) (by decide : (1000000:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
  · rcases band.price64 rfl with u70a|u70a|⟨_,_,u70a,u70b⟩
    · rcases band.low6471 rfl with s0j0|s0j0|⟨s0j0,s0j1⟩
      · linarith only[s0j0,u70a]
      · apply lt_of_not_ge;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,cr,joint,back,xr,sr] 24 15543213838623495 [Qk,Jo,YC,JA,Wl,Qa,Qks,Wd,Wo,Xu,QB,Wt,Xx,QUl,QuI,Qlk,QmY,Wa,WE] [5301293428452,66373052,408,152859036,1874884032,4336180078,9223074392,12284690,1806164922,1806164922,545027365,4336180078,1806164922,636201790,56595516,865765980,29612946,909022588,1201698108,-636201790] rfl (by decide +kernel) ⟨b.n1,P64high0Price,cut73,s0j0,b.p11,b.n0,gate.short63,b.p9,b.p15,cut,b.p8,b.p10,b.p14,fee,band.mn,band.xx,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      · apply lt_of_not_ge;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,xr,cr,sr,joint,back] 24 31085481563892341 [Wl,Qgs,Qa,Wd,WE3,Qks,Wo,QqK,QuI,Xx,Xu,QB,Qk,B9,Ua,Wt,QmY,WE,Wa] [10371976120968,8672360156,59225892,18446148784,qK4,305718072,24569380,qK4,113191032,1702236897,1213813454,1090054730,8672360156,132746104,816,29295063,qK4,1818045176,-1213813454,2403396216] rfl (by decide +kernel) ⟨b.p11,band.xx,b.n0,b.p9,cut73,gate.short63,b.p15,fee,band.mn,b.p14,cut,b.p8,b.n1,P64high0Price,s0j1,b.p10,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · apply lt_of_not_ge;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,joint,cr,xr,sr,back] 24 460698621960051185976683820747 [QgJ,Qa,Qk,QB,Wd,Wt,Wl,Wo,V2,Qau,Qcx,V4,Qc1,QsQ,QdD,YT,YR,Xu,Wa] [1425394317013599829988123020,273289893089372094155415,179354904748502306277276,180779673146528440985448,143334678433880495873040,56124328860207029225660,34845845228147830854260,143334678433880495873040,34845845228147830854260,128823669778375251826,248815861177740600,4775613527251226760,2863831078281272324560,1512976452242356312605,4644401609313830578830,20616242819106326178910,131030036420,9109680852491940,18412524295099207205605,87932023406426759146510] rfl (by decide +kernel) ⟨u70a,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,gate.cross15,band.cap,band.cc,band.xx,fee,mn,capvariation,P64volumePrice,cut,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · apply lt_of_not_ge;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,cr,xr,sr,joint,back] 24 31094722222175995 [Qa,Qk,QB,Wd,Wt,Wl,Wo,Qks,QcN,QfR,QqK,QdD,Bv,Xu,Bw,Jm,QmY,Wa] [11522631902850,18446148784,132746104,8672360156,qK4,qK4,8672360156,qK4,24569380,152859036,59225892,113191032,1248189206,816,1090054730,519021538,29295063,1818045176,2403396216] rfl (by decide +kernel) ⟨b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short63,band.cc,band.xx,fee,mn,P64high0Price,cut,u70a,u70b,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
  · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,0,0,joint,cr,xr,sr,back] 24 499456948225329305912944728735477591851551 [Qa,QB,Wd,Wl,ZO,QdD,Qcx,V4,Qc1,QsQ,Xu,QaC,Qau,Ym,YA,YT,QGH,Wa] [875147662378045333822879749176079153940,246257374041061048382971717869995290,qN6,16561009274838950146318780257037034,qN6,13193242491881466758128048997236834,45800486754362417771889061772834090,16800910696771572261188084372259732,2064914466224413934226139349515723,929706056055269672734146537981129,1484775431479939810754201267539712,21498575148514546040322212595855769,55142771651732067830432127394,277209612564498056495229217026,89380939662713697229756068,625828365540544075646174068,283081153553092656808044048,11233351308223794411665720635101450,34962706352463235916951703510383980] rfl (by decide +kernel) ⟨b.n0,b.p8,b.p9,b.p11,b.p17,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,gate.cross15,p0,p1,capvariation,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
end
section
theorem caseF64x60 (gate:StableGuard63 x z) (b:Plain53 x z) (ri:wall1RowI x) (le:lossE x)
  (w:Witness53 .f 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have sharedQuote9:=prices ⟨22557412,6278831,-25316356,5656995,7001783,-4221496,-2346552,0,2155822,50,0,5000000000,-4830350,20,309362,0,119765⟩
  have sharedQuote10:=prices ⟨11601606892,799835369,-10142051567,2363861577,2707166106,-5071027283,-1031705035,785945816,876791291,10914113949,0,50000000200,-1909364036,10,112011354,0,48710627⟩
  have sharedQuote11:=prices ⟨11569623253,784813127,-10210967464,2379629865,2725855767,-5105485232,-986428309,0,884747110,6667260352,0,50000000200,-1923385771,10,112201864,0,49152617⟩
  have cut73:=band.cutAll73 (by decide)
  norm_num at cut73
  have Join70F64u354w0:=prices ⟨32402856,16200099,-25212982,5595685,7011406,6939190,-2429754,1178919,2153049,50,0,5000000000,-4877768,20,322372,0,119611⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact certJoin70F64u354w0⟩
  have mn:=band.mn
  norm_num at mn
  have p0:=prices ⟨380730093,109819379,-415363107,91827719,115854784,-147998317,-38161470,0,34896208,0,0,5000002400,-78643705,320,5118518,0,1947018⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteF64x0x60⟩
  have p1:=prices ⟨1271269658,1015172944,-1211290587,302142515,706380473,-605645304,-292000284,-119596666,100051681,267091658,0,5000000000,-268791915,35337996,25509784,0,5558427⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteF64x1x60⟩
  have c0:=prices ⟨100000360,350,-93793538,35526298,42053771,-25297564,-15340958,0,12954346,50,0,150000500,-28028758,0,1609579,0,719683⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stableF64_0_63⟩
  have c1:=prices ⟨313513874,156757107,-245700146,54133908,68716764,-122850073,-22681936,0,20827349,81661753,0,150000500,-47191225,0,3119778,0,1157072⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stableF64_1_63⟩
  have c2:=prices ⟨921810308,360905324,-526093084,201980718,233167213,-435147331,-78871641,0,65472412,50,0,150000500,-165066338,0,11187493,2920647,3718483⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stableF64_2_63⟩
  have F64gapPrice:=prices ⟨67687430,28840483,-38132058,5780003,25033018,-10426111,-11559606,-6204510,1371013,50,0,5000000000,-5265997,20,745277,0,76165⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact planF64gapx66⟩
  simp only[Fee53] at fee
  rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  · rw[max_eq_left cut] at fee
    have F64areai0b068:=sharedQuote9 ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact priceF64areai0b0x68⟩
    refine fits_of_close_left ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,joint,cr,sr,back,xr] 24 5791868869847011479933527701928783555 [Qi3,QB,Wd,Wt,Wl,Wo,WR,Xj,QdD,Qcx,V4,QJE,V2,WfP,YY,YP,Yy,QBq,WE,Wa] [9776958981589135893356574449378476,qT9,812977269357330292018184047066,1088651663408389468992121973679,qU0,qC6,qU0,qR0,55950491104878322822656052575,31995960126051548942035670128,3003627501930877927984600,qU1,qX1,qY7,1785697284522701083359244,238615538957655376,58043083255987506431016,2029466782630052128676,qR1,qR0,qC6] rfl (by decide +kernel) ⟨b.hz,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,mn,band.cap,band.cc,fee,gate.short41b,gate.cross13,p0,c0,F64areai0b068,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · rcases band.price64 rfl with u70a|u70a|⟨_,_,u70a,u70b⟩
      · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,joint,cr,sr,back,xr] 24 26118018216220305913 [Qa,Qk,QB,Wd,Wt,Wl,Wo,ZO,V2,Qau,Qcx,V4,QJE,QdD,YQ,Qv4,Qeo,Wa] [43021619618097950,1167789552,430734726,449693720450,4981095081950,4282917355100,449693720450,4282917355100,742107615450,668417,16841700,61085000,657594990825,36532189675,44581360125,1221700,13597428150800,12216064872830,3418124182250] rfl (by decide +kernel) ⟨b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,gate.short41b,gate.cross15,band.cap,band.cc,fee,mn,Join70F64u354w0,u70a,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,joint,cr,xr,sr,back] 24 149850968921171948417307 [QgJ,Qa,Qk,QB,Wd,Wt,Wl,Wo,ZO,V2,Qcx,V4,Qc1,Wbb,Yl,Yt,Qeo,Wa] [386003341040468320900,49926160523896400,49781981378089676,51343335879878838,4035894919286800,20278414809010950,24350495496793500,4035894919286800,24350495496793500,4072080687782550,89349426334421,5962510000,3525383533573800,87071934719850,198649280788850,180361600,119250200,29539454180458590,20324217670417000] rfl (by decide +kernel) ⟨u70a,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,gate.short41b,band.cap,band.cc,band.xx,fee,p0,c2,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,cr,sr,joint,back,xr] 24 24196451222987315334695384593604335427 [QB,Wd,Wt,Wl,Wo,ZO,V2,Qks,Qau,QcN,Bf,QdD,Jv,Bg,Jw,YZ,Qeo,Wa] [10911755539152637983117862662614350,qU2,3757415770881313005524081541500,qR2,qU2,qR2,681317903946661374011506767000,qY8,qY9,4263360482424729250530000,qU3,qX2,41870723184264147937262545500,87021175275052174974000,10713270371327967000,309264949582185392530000,qX3,qP4,qR3] rfl (by decide +kernel) ⟨b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,gate.short41b,gate.short63,gate.cross15,band.cc,fee,mn,c1,F64areai0b068,Join70F64u354w0,u70b,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,joint,cr,sr,back,xr] 24 2387285985286721105096214996264188723 [Qj,QB,Wd,Wt,Wl,Xx,Wo,WR,Xj,QdD,Qcx,V4,QJE,QaC,Jk,YP,Yz,QSc,WE,Wa] [6954943269844665924971017735294808,qU4,61938772224396837022448625104,221998006071305638525331300433,qU5,qD3,qX4,qU5,-350261731645587999061862805752,43782716455698499882732850719,391661402829453878714872946,qU6,qX5,qZ0,1701320434119293741421156,662039721488295421964,735807161063272557644,42901089348836105018196,qU7,-394574768073312185678205864656,qD3] rfl (by decide +kernel) ⟨b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,mn,band.cap,band.cc,fee,gate.cross3,p1,c0,F64gapPrice,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,joint,cr,sr,back,xr] 24 161462424048522001503474232027 [Qi3,Qk,QB,Wd,Wt,Wl,Wo,WR,Xj,V2,WfP,Qcx,V4,QJE,QdD,YY,Yy,Qh6,WE,Wa] [42877653928905690243688960,2485656463291107092040,138857178815520850558,22625826931330885987940,30417470638640176757480,17570749703308984569140,qH5,17570749703308984569140,-11841216539474382967200,1480152067434297870900,98723812039452566075,31519863851015814,504588903309350000,5439373882926349039140,302180234176605919190,504245800822358371400,40645032320,10091778066187000,100638102148108265491424,-11841216539474382967200,qH5] rfl (by decide +kernel) ⟨b.hz,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,gate.short41b,gate.cross13,band.cap,band.cc,fee,mn,p0,F64areai0b068,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,joint,cr,sr,back,xr] 24 6765348391525856258305075994515671 [Qj,Qa,QB,Wd,Wt,Wl,Wo,ZO,QdD,Qcx,V4,QJE,QaC,Jl,Yz,Yy,Qzh,Wa] [3450204498472253893530367576730,100935017236021201171765120,qZ1,102071591013238185221758010,653745913501489776796264362,784182311325180806208830434,102071591013238185221758010,784182311325180806208830434,130104582885808794701562232,9009508484298469200185204,qZ2,119363517742038394385462370,6631242965607892676302939,5013824499171509532254,15442984782980605408,53479636245607584,72243587835544515868,550202961586520856622832274,622489922556473364028006938] rfl (by decide +kernel) ⟨b.n3,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,mn,band.cap,band.cc,fee,gate.cross3,c1,F64gapPrice,F64areai0b068,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,joint,cr,sr,back,xr] 24 8422824418292274952501755211821816873 [Qa,Qk,QB,Wd,Wt,Wl,Xx,Wo,WR,Xj,Qcx,V4,QJE,QaC,YY,Jl,Yz,QSa,WE,Wa] [30793538894955448984114643883887052,263763568271669762053015240,146971502622717310861686288,58566933411777978151252400,566377522059198482231054909143,qU8,qU9,216807797375724954490986061072,qU8,-1212513606151309435910693714280,151564200768913679488836714285,47694476751109606763746088,71912227443310657517252095604,3995000056368410926453768798,7260469471057324550544024,765406299520212640,455603962607866296,209781169816095868855384,2097852313295992820054632237944,-1429321403527034390401679775352,qU9] rfl (by decide +kernel) ⟨b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,band.cap,band.cc,fee,gate.cross3,p0,c1,F64gapPrice,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · apply lt_of_not_ge;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,joint,cr,sr,back,xr] 24 20871321819234909921948844850741577607 [Qj,QB,Wd,Wt,Wl,Xx,Wo,WR,Xj,QdD,Qcx,V4,QJE,QaC,Jk,YP,Yz,QRG,WE,Wa] [57133544281430385093922255117103124,qR4,695560802608308892690738262872,2027270818149522331438994104604,qR5,qC7,qV0,qR5,-2973526338444708871335971304256,371690792305588608916996413032,20951729574689802163227191188,qV1,qV2,qX6,18127219619914776770810868,2063975131340194635252,38367758915256697320292,411413085731128297604068,qR6,-3398460250833227419003824291428,qC7] rfl (by decide +kernel) ⟨b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,mn,band.cap,band.cc,fee,gate.cross3,p1,c0,F64gapPrice,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · have fin72x0:=sharedQuote10 ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact jpayF64x612b0⟩
      have fin72x1:=sharedQuote11 ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact jpayF64x612b2⟩
      rcases band.price64 rfl with step710|step710|⟨_,_,step710,step711⟩
      ·apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,joint,cr,sr,back,xr] 24 571500795665889706857487396242086559 [Qau,Qk,QB,Wd,Wt,Wl,Wo,WR,Xj,Qcx,V4,QJE,YQ,QdD,Yy,Bh,Qv4,Qhw,WE,Wa] [1120305048875631551441433292811300,484637068636396379089096,100118019549166356281404,48726011319687223123600836846,95823178738668122342783486959,qX7,qD4,qX7,qV3,3400339818446717486781622403,qV4,qX8,642170708061948254602850235,234100328256904,1799297981840186756248617094,6161096045774276,52733504464295865728,qV5,qV6,qV3,qD4] rfl (by decide +kernel) ⟨gate.cross15,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,band.cap,band.cc,fee,Join70F64u354w0,mn,F64areai0b068,fin72x0,step710,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      ·by_contra! denied72
       exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,joint,cr,xr,sr,back] 24 386995638845034385770496541 [V2,Qa,QB,Wd,Wt,Wl,Wo,ZO,Qcx,V4,Qc1,Wbb,Yl,Yt,QuI,QgJ,Qhw,Wa] [1197440238155872386022556,244641326915220526,78532283873549336380,7843345320191113862,41190541874866601703,49428694493502369330,7843345320191113862,49428694493502369330,8238152618635767627,9424923295400,7219852062466060092,137634369739700619,405914054420242969,473918513684,188498465908,140731203948796275,93733040515803876031,64192026338747418600,40795955794734184370] rfl (by decide +kernel) ⟨gate.short41b,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,band.cap,band.cc,band.xx,fee,p0,c2,band.mn,step710,denied72,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      ·apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,cr,sr,joint,back,xr] 24 1144402711914874866569126136205970718948622603 [V2,XF,Qau,QB,Wd,Wt,Wl,Wo,ZO,QcN,Bf,QdD,Bi,Bj,Bk,YZ,Qhw,Wa] [1135988681522081780768178280299646844123750,qM3,qR7,378212144427261722958899200,qK5,99756638924875703943268663580325057400,qJ3,qK5,qJ3,22037288912939753624754564930557374600,qK6,qL4,3150547384512964602491086133738936900,1394238160032469483487600,41153376887847692652800,qX9,qL5,qJ4,qJ5] rfl (by decide +kernel) ⟨gate.short41b,gate.wr72,gate.cross15,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,band.cc,fee,mn,p0,fin72x0,fin72x1,step711,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,0,x 13,joint,cr,xr,sr,back] 24 1099896969410433513174096322103955 [Qi3,Qk,Wd,Wl,QbO,WR,ZO,Xj,QMZ,QdD,Qcx,V4,Qc1,Wbb,V2,WfP,Yl,Yt,QWT,WE,Wa] [8340568441955690477362363187856,19518354269984604269698200,935025072466419389208834,53523178855361745127347188,37483920545653176076951264,102381862476100060067807264,-177349703567406412221709792,16966056015787337267328972,9370980136413294019237816,7312990176864290004843376,46237160842250252312878056,80721989952131599200,26579074412897846264590416,1178802188938616494043412,1509395566072734619488612,478192408809106458833145,247506394496380982370,17624550480527232,1614439799042631984,161904748452395297223396096,-126158772329356382187806160,163852066023716845185014160] rfl (by decide +kernel) ⟨b.hz,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,band.xx,fee,gate.short41b,gate.cross13,p0,c2,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · rcases band.layer64 rfl with next69|next69|next69
      · apply lt_of_not_ge;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,joint,cr,sr,back,xr] 24 208739467448360930555 [Qa,Qk,QB,Wd,Wt,Wl,Wo,ZO,V2,Qau,Qcx,V4,QJE,YQ,QdD,Qv4,QmY,Wa] [169471329661694920,98183777728024,2106472592332,11015870372720,34376645008445,34212448436560,11015870372720,34212448436560,5020830660395,75178190134,60630120,219906000,2367341966970,131515882830,4398120,160492896450,65395444056305,9396972979100,12305247056100] rfl (by decide +kernel) ⟨b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,gate.short41b,gate.cross15,band.cap,band.cc,fee,Join70F64u354w0,mn,next69,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      · apply lt_of_not_ge;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,joint,cr,xr,sr,back] 24 15738318779953148704326861 [Qa,Qk,QB,Wd,Wt,Wl,Xx,Wo,ZO,V2,Qcx,V4,Qc1,Wbb,Yl,Yt,QgJ,WE,Wa] [12934270189718584294912,4174453962592395140,4279468422583161240,484311630247862974,2121811154727178881,2553707506114468710,484311630247862974,49232423634097650,2553707506114468710,431896351387289829,9531209083822982,1093781855800,358569737959269684,15972753478983513,20364337165950263,58121668,21875637116,6542628182067075962,-49232423634097650,2211897035797022290] rfl (by decide +kernel) ⟨b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p17,gate.short41b,band.cap,band.cc,band.xx,fee,p0,c2,next69,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      · rcases band.price64 rfl with s0j0|s0j0|⟨s0j0,_,s0j1,s0j2⟩
        · apply lt_of_not_ge;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,cr,joint,back,xr,sr] 24 1075607554739492903743 [Qv4,XF,Wd,Qau,Bl,Xx,Xj,Jx,Wt,QB,WR,YC,VbM,Qa,Wl,Qk,Wo,QmY,Wa,WE] [1111319395866711050,433730154868500,488658235871,213371171858200,387359100,28099100,28198627012200,8084641150400,840240362525,123652120932500,168439007160150,-64677129203200,30249369577950,70247750,635262487882150,200777571761750,12225932334925,123652120932500,61080357785000,78616856191750,-92875756215400] rfl (by decide +kernel) ⟨s0j0,gate.wr72,b.p9,gate.cross15,Join70F64u354w0,b.p14,b.r0,fee,b.p10,b.p8,b.p16,cut73,next69,b.n0,b.p11,b.n1,b.p15,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),trivial⟩
        · apply lt_of_not_ge;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,xr,cr,joint,back,sr] 24 107499436238098270720012525 [Qgs,Wd,Qa,Wt,Ub,WPf,Qk,Xx,QgJ,Jx,WR,Wo,V4,Uc,QB,Wl,V2,Xj,WE,Wa] [114842973415655648017696,141725611949236680,17868748100710321430,36962783217445101976,11162358035059017920,194101665760,3560223226287403,37891525039229118388,436993259015226680,58043983112715549152,180693127179945880,-7664445789315775440,11162358035059017920,3181615508620871275,871825020,15793771660654909200,19625994555312796920,84570042548690956,958055723664471930,-8101439048331002120,19625994555312796920] rfl (by decide +kernel) ⟨band.xx,b.p9,b.n0,b.p10,c2,next69,b.n1,b.p14,s0j0,fee,b.p16,b.p15,band.cc,c1,b.p8,b.p11,gate.short41b,b.r0,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
        · apply lt_of_not_ge;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,cr,joint,back,xr,sr] 24 10108557257349632030411067737397 [QcN,YC,Bl,Wt,Qa,Qau,Wo,Wd,Xj,WR,Wl,Jx,QB,Ud,XF,Ue,Qk,QmY,WE,Wa] [1898164628887190503417761800,132351983546776106373050,19162286942348745903850,3894709993642500,1200249966338917957940000,6048879417427777553340250,53690380044142500,1200249966338917957940000,1730223071348699106556775,75054508199826589451325,-600436065598612715610600,1902325859662569214651850,7885151195193641083675,1602107826863262856846550,8566947304344879605675,7957361016365665014473,26856370756292600,113162348241185891763875,582254461324832241802600,-600436065598612715610600,737816937012904731046650] rfl (by decide +kernel) ⟨band.cc,cut73,Join70F64u354w0,b.p10,b.n0,gate.cross15,b.p15,b.p9,b.r0,b.p16,b.p11,fee,b.p8,s0j2,gate.wr72,c1,b.n1,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,0,x 13,joint,cr,xr,sr,back] 24 555412417830690113148175140199474171563 [Qa,Qk,Wd,Wl,QbO,WR,ZO,Xj,QMZ,QdD,Qcx,V4,Qc1,Wbb,QaC,Yl,Yt,Bm,QGH,WE,Wa] [565267441046577632505948951956819565,291629999746952456820358635105084,66468992700800722234014816546096,60071693581851931428424641602189,9821410927942674462097101905452,57329742204365691171805422790880,-76972564060251040095999626601784,1416871202581841849326506228876,2455352731985668615524275476363,4094981586026120797986101627920,11960600300238968930686987999296,79593864622760611510945200,8503137808130857488853672608336,93844084180302675281054851794,476411894659542780329008856526,478622961699869013367740084,676045674938230896439800,128525061988391853286008,1463352230466820376932896,15392610595010006565484336328331,-48307692958068194510096915206344,48248748426479008243291939844316] rfl (by decide +kernel) ⟨b.n0,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,band.xx,fee,gate.cross3,p0,c2,F64gapPrice,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
  · rw[max_eq_right cut] at fee
    have F64areai0b068:=sharedQuote9 ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact priceF64areai0b0x68⟩
    refine fits_of_close_left ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,joint,cr,sr,back,xr] 24 5792102574835254011763026243273995711 [Qi3,QB,Wd,Wt,Wl,Wo,QdD,Qcx,V4,QLu,Xu,V2,WfP,YY,YP,Yy,QBq,Wa] [9805605633034833594641774348296876,qT9,qR8,920800190093754500524153815954,qV7,qR8,qV7,255797924545564840232659880428,3003627501930877927984600,qU1,qX1,139769676489733341210146934628,qY7,1785697284522701083359244,238615538957655376,58043083255987506431016,2029466782630052128676,qR1,qC6] rfl (by decide +kernel) ⟨b.hz,b.p8,b.p9,b.p10,b.p11,b.p15,mn,band.cap,band.cc,fee,cut,gate.short41b,gate.cross13,p0,c0,F64areai0b068,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · rcases band.price64 rfl with u70a|u70a|⟨_,_,u70a,u70b⟩
      · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,joint,cr,sr,back,xr] 24 19893572196535625313 [Qa,Qk,QB,Wd,Wt,Wl,Wo,V2,Qau,Qcx,V4,QLu,QdD,Xu,YQ,Qv4,Qeo,Wa] [43116609392875550,1167789552,430734726,4902339413150,4238987466500,2798702124200,4902339413150,2798702124200,668417,16841700,61085000,657594990825,36532189675,786688975575,449850098050,1221700,13597428150800,12216064872830,3418124182250] rfl (by decide +kernel) ⟨b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,gate.cross15,band.cap,band.cc,fee,mn,cut,Join70F64u354w0,u70a,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,joint,cr,xr,sr,back] 24 275569107337081759 [QgJ,Qa,Qk,QB,Wd,Wt,Wl,Wo,V2,V4,Q2N,QdD,Yl,Xu,Qeo,Wa] [1729208505093500,78459818750,150106384668,155598859834,64994594500,38846657000,38846657000,64994594500,38846657000,207682503,8724052000,486754500,10285681250,1000,5646331500,164067278370,45913859500] rfl (by decide +kernel) ⟨u70a,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,band.cc,fee,mn,p0,cut,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,cr,sr,joint,back,xr] 24 18481880401274845231677018183670575427 [QB,Wd,Wt,Wl,Wo,V2,Qks,Qau,QcN,Jy,QdD,Jv,Xu,Bg,Jw,YZ,Qeo,Wa] [10998964230857810638991335528790350,qR9,3076097866934651631512574774500,qS0,qR9,qS0,qY8,qY9,4263360482424729250530000,qU3,qX2,723188627130925521948769312500,87021175275052174974000,405952827392349435448727341000,10713270371327967000,309264949582185392530000,qX3,qP4,qR3] rfl (by decide +kernel) ⟨b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,gate.short63,gate.cross15,band.cc,fee,mn,c1,cut,F64areai0b068,Join70F64u354w0,u70b,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,joint,cr,sr,back,xr] 24 2387468967133470571455234498640610863 [Qj,QB,Wd,Wt,Wl,Xx,Wo,QdD,Qcx,V4,QLu,Xu,QaC,Jk,YP,Yz,QSc,WE,Wa] [6977360020669983556910976954862936,qU4,qV8,90649856704210138877132748276,qV9,qV8,qX4,qV9,175522527225623453409646275822,qU6,qX5,qZ0,160176848146108754370461611236,1701320434119293741421156,662039721488295421964,735807161063272557644,42901089348836105018196,qU7,-44313036427724186616343058904,qD3] rfl (by decide +kernel) ⟨b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,mn,band.cap,band.cc,fee,cut,gate.cross3,p1,c0,F64gapPrice,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,joint,cr,sr,back,xr] 24 161468606249280130042879886987 [Qi3,Qk,QB,Wd,Wt,Wl,Wo,V2,WfP,Qcx,V4,QLu,QdD,YY,Xu,Yy,Qh6,Wa] [43635491787432050753589760,2485656463291107092040,138857178815520850558,40387651740542460438740,25977014436337283144780,23491357973046176052740,40387651740542460438740,23491357973046176052740,98723812039452566075,31519863851015814,504588903309350000,5439373882926349039140,302180234176605919190,6424854070559549855000,40645032320,3503166396324344130080,10091778066187000,100638102148108265491424,qH5] rfl (by decide +kernel) ⟨b.hz,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,gate.cross13,band.cap,band.cc,fee,mn,p0,cut,F64areai0b068,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,joint,cr,sr,back,xr] 24 5674092973961258283608367115275079 [Qj,Qa,QB,Wd,Wt,Wl,Wo,QdD,Qcx,V4,QLu,Xu,QaC,Jl,Yz,Yy,Qzh,Wa] [3466857885081637419252167542426,100935017236021201171765120,qZ1,882699088328090953431131402,523641330615680982094702130,523973145553563216805705970,882699088328090953431131402,523973145553563216805705970,139114091370107263901747436,qZ2,119363517742038394385462370,6631242965607892676302939,77054639160945653291138720,5013824499171509532254,15442984782980605408,53479636245607584,72243587835544515868,550202961586520856622832274,622489922556473364028006938] rfl (by decide +kernel) ⟨b.n3,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,mn,band.cap,band.cc,fee,cut,gate.cross3,c1,F64gapPrice,F64areai0b068,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,joint,cr,sr,back,xr] 24 1339413162158797311760985339 [Qa,Qk,QB,Wd,Wt,Wl,Xx,Wo,QdD,Qcx,V4,QLu,Xu,QaC,Jl,Yz,QSa,WE,Wa] [4908897128094856973076674,23773298462849612,4483045509898960,289211655107006109506,17759006578700371096,224724493715123872816,289211655107006109506,34455469862350140972,224724493715123872816,96391221418065873004,24385751055856468,11434759664337519920,635244503891539553,91318832965677559238,1154485923343236,278194956,33357265462772,333579112835399537076,-34455469862350140972,96410077113386358182] rfl (by decide +kernel) ⟨b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,mn,band.cap,band.cc,fee,cut,gate.cross3,c1,F64gapPrice,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · apply lt_of_not_ge;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,joint,cr,sr,back,xr] 24 20872875205065320836374291774094390327 [Qj,QB,Wd,Wt,Wl,Xx,Wo,QdD,Qcx,V4,QLu,Xu,QaC,Jk,YP,Yz,QRG,WE,Wa] [57323849967090846461687757280575508,qR4,qS1,912198441232756504688004865508,qS2,qS1,qV0,qS2,1507714898797044237831212843316,qV1,qV2,qX6,1345922455999374522607158821608,18127219619914776770810868,2063975131340194635252,38367758915256697320292,411413085731128297604068,qR6,-424933912388518547667852987172,qC7] rfl (by decide +kernel) ⟨b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,mn,band.cap,band.cc,fee,cut,gate.cross3,p1,c0,F64gapPrice,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · have fin72x0:=sharedQuote10 ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact jpayF64x612b0⟩
      have fin72x1:=sharedQuote11 ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact jpayF64x612b2⟩
      rcases band.price64 rfl with step710|step710|⟨_,_,step710,step711⟩
      ·apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,joint,cr,sr,back,xr] 24 571514998811599485145410069778127339 [Qau,Qk,QB,Wd,Wt,Wl,Wo,Qcx,V4,QLu,YQ,QdD,Xu,Yy,Bh,Qv4,Qhw,Wa] [1122046022862676270794665483481636,484637068636396379089096,100118019549166356281404,qY0,85622159283327969882438619750,qY1,qY0,qY1,qV4,qX8,642170708061948254602850235,234100328256904,15400657255627056703375106706,8463993609291283910303687732,6161096045774276,52733504464295865728,qV5,qV6,qD4] rfl (by decide +kernel) ⟨gate.cross15,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.cap,band.cc,fee,Join70F64u354w0,mn,cut,F64areai0b068,fin72x0,step710,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      ·by_contra! denied72
       exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,joint,cr,xr,sr,back] 24 359758721363312763140058989 [V2,Qa,QB,Wd,Wt,Wl,Wo,ZO,Qcx,V4,Qc1,Q2N,Yl,Yt,QuI,QgJ,Qhw,Wa] [1197855894147598714822812,244641326915220526,78532283873549336380,27327219932362776374,37943229439504657951,42934069622778481826,27327219932362776374,42934069622778481826,4990840183273823875,9424923295400,7219852062466060092,137634369739700619,405914054420242969,473918513684,188498465908,3388043639310740027,93733040515803876031,64192026338747418600,40795955794734184370] rfl (by decide +kernel) ⟨gate.short41b,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,band.cap,band.cc,band.xx,fee,p0,c2,band.mn,step710,denied72,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      ·apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,cr,sr,joint,back,xr] 24 959564404693164466182777625340935085295485803 [V2,XF,Qau,QB,Wd,Wt,Wl,Wo,QcN,Jy,QdD,Bi,Xu,Bj,Bk,YZ,Qhw,Wa] [1138809454502938069232146864610758188072550,qM3,qR7,378212144427261722958899200,qJ6,77719350011935950318514098649767682800,qK7,qJ6,qK7,qK6,qL4,25187836297452718227245651064296311500,1394238160032469483487600,13252541759787437323054351270148051400,41153376887847692652800,qX9,qL5,qJ4,qJ5] rfl (by decide +kernel) ⟨gate.short41b,gate.wr72,gate.cross15,b.p8,b.p9,b.p10,b.p11,b.p15,band.cc,fee,mn,p0,cut,fin72x0,fin72x1,step711,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,joint,cr,xr,sr,back] 24 60913453967473214748183676274123 [Qj,Qi3,Qk,QB,Wl,ZO,QdD,Qcx,V4,Qc1,Q2N,Xu,V2,WfP,Yl,Yt,QWT,Wa] [457767559879147613074685332280,87669299307189446483376,999991298439682453770360,77779713347287202942970,15368092532671582779427880,15368092532671582779427880,999991298439682453770360,9527455892185342501774660,4416258344457452000,1458384719871906852232720,64491658424823119057220,82815785182296171400180,4528168786641297019521740,27055517118537405616789,12680589632762902026,1452225495460800,88325166889149040,8870487776166541522111760,8986667590230979813062960] rfl (by decide +kernel) ⟨b.n3,b.hz,b.n1,b.p8,b.p11,b.p17,mn,band.cap,band.cc,band.xx,fee,cut,gate.short41b,gate.cross13,p0,c2,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · rcases band.price64 rfl with u70a|u70a|⟨_,_,u70a,u70b⟩
      · apply lt_of_not_ge;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,joint,cr,sr,back,xr] 24 166627127680107893295 [Qa,Qk,QB,Wd,Wt,Wl,Wo,V2,Qau,Qcx,V4,QLu,YQ,QdD,Xu,Qv4,QmY,Wa] [170113995986225480,98183777728024,2106472592332,41140854335090,29355814348050,24170787115770,41140854335090,24170787115770,75178190134,60630120,219906000,2367341966970,131515882830,4398120,5181323556845,3968703597755,65395444056305,9396972979100,12305247056100] rfl (by decide +kernel) ⟨b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,gate.cross15,band.cap,band.cc,fee,Join70F64u354w0,mn,cut,u70a,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      · apply lt_of_not_ge;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,joint,cr,xr,sr,back] 24 12122204241931622420660257 [QgJ,Qa,Qk,QB,Wd,Wt,Wl,Wo,V2,Qcx,V4,Qc1,Q2N,QdD,Yl,Yt,Xu,Wa] [13793026076404631041024,6567244393884124787,4174453962592395140,4279468422583161240,3075689738571601948,qN7,qN7,3075689738571601948,qN7,9531209083822982,1093781855800,358569737959269684,15972753478983513,20364337165950263,407280139570241004,58121668,21875637116,268981654059687725,2211897035797022290] rfl (by decide +kernel) ⟨u70a,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,band.cap,band.cc,band.xx,fee,mn,p0,c2,cut,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      · apply lt_of_not_ge;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,cr,sr,joint,back,xr] 24 80565452639909374429281289622707 [Qa,Qk,QB,Wd,Wt,Wl,Wo,Qks,Qau,QcN,Jy,Jw,QdD,Jv,Xu,YZ,QmY,Wa] [14162876476600622970395252222,47868753560008407324906592,344812178734095167025776,19928661389591468194331128,11959808394220346786091832,11950508104851848621029912,19928661389591468194331128,11950508104851848621029912,63658888130925320115784,108751147329811680,1102640874073675270677064,61257665465129001058472,7888828128563680,2454900181274317860739244,210952361857542464,1890409034398301955858836,67291953371947891837357,4717905550075026455841424,5731909573202747353995056] rfl (by decide +kernel) ⟨b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short63,gate.cross15,band.cc,fee,Join70F64u354w0,mn,c1,cut,u70b,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · apply le_of_not_gt;intro qNeg;exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,0,0,joint,cr,xr,sr,back] 24 22545945987866833716656632698661487867 [Qa,Qk,QB,Wd,Wl,ZO,QdD,Qcx,V4,Qc1,Q2N,Xu,QaC,Yl,Yt,Bm,QGH,Wa] [21194268946183929896850641218406847,10801111101738979882235505003892,2461814544474100823482030242448,qS3,1656433101200148064900506962942,qS3,287680188895642104175545731590,2467362487255839200155449323322,2947920911954096722627600,314931029930772499587173059568,3475706821492691677076105622,17644884987390473345518846538,1200721280047214949627430205650,17726776359254407902508892,25038728701415959127400,4760187481051550121704,54198230758030384330848,570096688704074317240160604753,1786990682462185490492294068308] rfl (by decide +kernel) ⟨b.n0,b.n1,b.p8,b.p9,b.p11,b.p17,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,p0,c2,F64gapPrice,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
end
section
private theorem slopeA73 {P:ℤ} {z y j c x:ℚ} (band:Band53 P z y j c x)
 (eq:P=128) (hl:y≤4608):5*j≤2*y+400:=by
 rcases band.envelope128 eq with ⟨_,_,hy|hy|hy⟩
 · rcases band.price128 eq with k|⟨a,_,b⟩|⟨a,_,b⟩|⟨a,_,b⟩|⟨a,_,b⟩|⟨a,_,b⟩|⟨a,_,b,_⟩|⟨_,b,_⟩|a
   · rcases band.p128 eq with ⟨a,b,_⟩|⟨a,b,_⟩|⟨a,_⟩|⟨a,_⟩|⟨a,_⟩|a
     · linarith only[a,b]
     · linarith only[a,b]
     all_goals linarith only[a,k]
   · linarith only[a,b]
   · linarith only[a,b]
   · linarith only[a,b]
   · linarith only[a,b]
   · linarith only[a,b]
   · linarith only[a,b]
   · linarith only[b,hy]
   · linarith only[a,hy]
 · exact hy
 · linarith only[hy,hl]
theorem caseA128x60 {P:ℤ} (hp:128≤P) (level:Levels53 P) (gate:StableGuard63 x z) (b:Plain53 x z) (ri:wall1RowI x) (le:lossE x)
  (w:Witness53 .a P 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have fine64:=band.fine hp
  have mark0:=prices ⟨32703153,1351701,-29139949,7402007,7168567,-5893670,-1424432,0,4457824,50,0,5000000000,-6811545,2139752,365567,0,356622⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stA128range0x64 hp⟩
  norm_num[Line53.total,Line53.offset] at mark0
  have pp:128≤(P:ℚ):=by exact_mod_cast hp
  have mn:4*((x 18-x 19)/2)+2*128≤x 15-2*x 19:=by linarith only[pp,band.mn]
  have p0:=prices ⟨164695710,109817879,-415363707,101417763,106264140,-95367759,-21948038,0,62073600,10399821,0,5000000000,-95311540,30113978,5172620,0,5018993⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteA128x0x60 hp⟩
  norm_num[Line53.total,Line53.offset] at p0
  have p1:=prices ⟨1393951072,1141820178,-1371387520,455341077,686478942,-439285811,-207018888,-108705092,261636317,0,0,5000000000,-434410131,125585452,30111643,0,20930906⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteA128x1x60 hp⟩
  norm_num[Line53.total,Line53.offset] at p1
  have p2:=prices ⟨181754480,141255196,-445024176,112044175,110468863,-222512398,-29209640,0,53641486,0,0,5000002400,-95128449,27094384,5683843,2132207,4515678⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteA128x2x60 hp⟩
  norm_num[Line53.total,Line53.offset] at p2
  have A128high0Price:=prices ⟨31351801,15676026,-24569925,6142706,6142856,-12284962,-1161566,0,3806295,14467114,0,5000000000,-5837957,1827018,317628,0,304500⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact upperA1280x66 hp⟩
  norm_num[Line53.total,Line53.offset] at A128high0Price
  have A128high1Price:=prices ⟨31351801,15676026,-24569925,6142706,6142856,-12284962,-1081815,0,3846279,50,0,5000000000,-5834758,1846210,304833,0,307698⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact upperA1281x66 hp⟩
  norm_num[Line53.total,Line53.offset] at A128high1Price
  simp only[Fee53] at fee
  have caphigh:=prices ⟨31351801,15676026,-24569925,6142706,6142856,-5098531,-1124719,0,3844184,50,0,5000000000,-5834925,1845204,305504,0,307531⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact capA128highx65 hp⟩
  norm_num[Line53.total,Line53.offset] at caphigh
  have cut73:=band.cutAll73 (by omega)
  have combined73:
   x 4+x 5≤19000∧x 6≤20400∧x 4+x 5+x 6≤23300∧
   2*x 10+4*(x 17+x 15-x 19)+x 14-5*(524288+(x 18-x 19)/2)+4*((x 18-x 19)/2)+10*(x 4+x 5)<4*x 6+17*x 6/20:=by
   have split73:P=128∨P=256∨P=512∨1024≤P:=by unfold Levels53 at level;omega
   rcases split73 with p73|p73|p73|p73
   · have pval:(P:ℚ)=128:=by exact_mod_cast p73
     have exAE73R730H128:=prices ⟨50432,0,-165760,42228,40652,-82880,-8204,0,25250,50432,0,16224,-38632,12120,2083,0,2020⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide),p73];exact AE73R730H128⟩
     norm_num[Line53.total,Line53.offset] at exAE73R730H128
     have exRangeA128Low73:=prices ⟨102912,102912,-343808,85952,85952,-171904,-16960,0,52475,343808,0,34496,-81754,25188,4696,0,4198⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide),p73];exact RangeA128Low73⟩
     norm_num[Line53.total,Line53.offset] at exRangeA128Low73
     have exRangeA128Quad73:=prices ⟨51456,51456,-172544,43136,43136,-86272,-8320,0,26975,121088,0,17408,-40978,12948,2152,0,2158⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide),p73];exact RangeA128Quad73⟩
     norm_num[Line53.total,Line53.offset] at exRangeA128Quad73
     have both:x 6≤20400∧2*x 10+4*(x 17+x 15-x 19)+x 14-5*(524288+(x 18-x 19)/2)+4*((x 18-x 19)/2)+10*(x 4+x 5)<4*x 6+17*x 6/20:=by
      rcases band.shape73 p73 with h0|h0|h0|⟨h0,h1⟩
      · have h1:=slopeA73 band p73 h0
        exact ⟨by linarith only[A128high0Price,b.n0,b.n1,b.p10,b.p11,b.p14,b.p15,b.p16,b.p8,b.p9,b.r0,cut73,exRangeA128Low73,fee,gate.wr72,h1,pp,pval],by linarith only[b.n0,b.n1,b.p10,b.p11,b.p14,b.p15,b.p16,b.p8,b.p9,b.r0,cut73,exRangeA128Low73,fee,gate.wr72,h0,h1,pval]⟩
      · exact ⟨by linarith only[A128high1Price,b.n0,b.p10,b.p11,b.p14,b.p15,b.p16,b.p8,b.p9,b.r0,cut73,fee,fine64,gate.short41b,gate.wr72,h0,pp,pval],by linarith only[A128high1Price,b.n0,b.n1,b.p10,b.p11,b.p14,b.p15,b.p16,b.p8,b.p9,b.r0,cut73,fee,fine64,gate.wr72,h0,pp,pval]⟩
      · exact ⟨by linarith only[b.n0,b.n1,b.p10,b.p11,b.p14,b.p15,b.p16,b.p8,b.p9,b.r0,band.mn,cut73,exRangeA128Low73,fee,gate.wr72,h0,pval],by linarith only[b.n0,b.n1,b.p10,b.p11,b.p14,b.p15,b.p16,b.p8,b.p9,b.r0,band.cc,exRangeA128Quad73,fee,fine64,gate.wr72,h0,pval]⟩
      · exact ⟨by linarith only[A128high1Price,b.n0,b.n1,b.p10,b.p11,b.p15,b.p16,b.p8,b.p9,b.r0,band.cc,fee,fine64,gate.short41b,h0,h1,pp,pval],by linarith only[A128high1Price,b.n0,b.n1,b.p10,b.p11,b.p15,b.p16,b.p8,b.p9,b.r0,band.cc,fee,fine64,gate.wr72,h0,h1,pp,pval]⟩
     exact ⟨by linarith only[b.cor,b.n0,b.n3,b.p10,b.p11,b.p14,b.p15,b.p16,b.p8,b.p9,b.r0,band.cap,cut73,exAE73R730H128,fee,gate.short41b,pval],both.1,by linarith only[A128high0Price,A128high1Price,b.p10,b.p11,b.p15,b.p16,b.p8,b.p9,b.r0,band.cap,band.cc,band.mn,exAE73R730H128,fee,gate.short63,mark0,pp,pval],both.2⟩
   · have pval:(P:ℚ)=256:=by exact_mod_cast p73
     have fineNew:=band.fine256 (by omega)
     have exAE73R730H256:=prices ⟨1329487084979865600,0,-4414364780906764800,1113977813078096400,1093204577375286000,-900815666278742272,-215509271901769200,0,681286822934907713,0,0,438847652736758400,-1038604092518346338,327061025685265500,55260460553644500,0,54510170947544250⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide),p73];exact AE73R730H256⟩
     norm_num[Line53.total,Line53.offset] at exAE73R730H256
     have exAE73R748H256:=prices ⟨310092736,310092736,-1042110480,260527620,260527620,-521055240,-49565116,0,161061150,307358576,0,105481252,-247642728,77309352,13592337,0,12884892⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide),p73];exact AE73R748H256⟩
     norm_num[Line53.total,Line53.offset] at exAE73R748H256
     exact ⟨by linarith only[b.cor,b.n0,b.n3,b.p10,b.p11,b.p14,b.p15,b.p16,b.p8,b.p9,b.r0,cut73,exAE73R730H256,fee,gate.short41b,pval],by linarith only[b.cor,b.n0,b.n1,b.p10,b.p11,b.p15,b.p16,b.p8,b.p9,b.r0,band.cap,band.cc,cut73,exAE73R748H256,fee,gate.wr72,pval],by linarith only[A128high0Price,b.n0,b.n1,b.p10,b.p11,b.p14,b.p15,b.p16,b.p8,b.p9,b.r0,cut73,exAE73R730H256,fee,fineNew,gate.short63,pval],by linarith only[b.n0,b.n1,b.p10,b.p11,b.p14,b.p15,b.p16,b.p8,b.p9,b.r0,band.cap,cut73,exAE73R748H256,fee,fineNew,gate.wr72,pval]⟩
   · have pval:(P:ℚ)=512:=by exact_mod_cast p73
     have fineNew:=band.fine512 (by omega)
     have exAE73R730H512:=prices ⟨5204537013636096,0,-17373441965995008,4363690714208268,4323030268789236,-8686720982997504,-840846299427828,0,2635898621782492,-23161715200,0,1741091984680704,-4101180009926755,1270110613619988,234017158117317,0,211685102269998⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide),p73];exact AE73R730H512⟩
     norm_num[Line53.total,Line53.offset] at exAE73R730H512
     exact ⟨by linarith only[b.n3,b.p10,b.p11,b.p14,b.p15,b.p16,b.p8,b.p9,b.r0,band.mn,cut73,exAE73R730H512,fee,gate.short41b,mark0,pval],by linarith only[b.n0,b.n1,b.p10,b.p11,b.p14,b.p15,b.p16,b.p8,b.p9,b.r0,band.mn,cut73,exAE73R730H512,fee,gate.wr72,p0,pval],by linarith only[A128high0Price,b.p10,b.p11,b.p14,b.p15,b.p16,b.p8,b.p9,b.r0,band.mn,cut73,fee,fineNew,gate.wr72,mark0,p0,pval],by linarith only[b.n0,b.n1,b.p10,b.p11,b.p14,b.p15,b.p16,b.p8,b.p9,b.r0,band.mn,cut73,exAE73R730H512,fee,gate.wr72,p0,pval]⟩
   · have pval:1024≤(P:ℚ):=by exact_mod_cast p73
     have fineNew:=band.fine512 (by omega)
     exact ⟨by linarith only[b.n3,b.p10,b.p11,b.p14,b.p15,b.p16,b.p8,b.p9,b.r0,band.cc,cut73,fee,fine64,gate.short41b,mark0,p0,pval],by linarith only[A128high0Price,b.n0,b.n1,b.p10,b.p11,b.p14,b.p15,b.p16,b.p8,b.p9,b.r0,band.mn,cut73,fee,fineNew,gate.short41b,pval],by linarith only[A128high1Price,b.n1,b.p10,b.p11,b.p14,b.p15,b.p16,b.p8,b.p9,b.r0,band.cap,cut73,fee,gate.short63,mark0,p0,pval],by linarith only[A128high0Price,b.n0,b.n1,b.p10,b.p11,b.p14,b.p15,b.p16,b.p8,b.p9,b.r0,band.mn,cut73,fee,fineNew,gate.wr72,pval]⟩
  constructor
  · exact combined73.1
  · exact combined73.2.1
  · linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,pp,mn,band.cc,fee,fine64,gate.cross3,p1,A128high1Price]
  · exact combined73.2.2.1
  · linarith only[b.n3,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,pp,mn,band.cap,band.cc,fee,gate.cross3,mark0,p1,caphigh,A128high1Price]
  · rcases gate.crossCubic with cubicRoom|cubicPaid
    ·linarith only[b.n3,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,pp,mn,band.cap,band.cc,fee,gate.cross3,mark0,caphigh,A128high1Price,cubicRoom]
    ·linarith only[b.n3,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,band.cap,band.cc,fee,pp,mn,p1,A128high1Price,caphigh,cubicPaid]
  · linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,pp,mn,band.cc,band.xx,fee,fine64,gate.cross3,mark0,p1,p2]
  · linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,pp,mn,band.cap,band.cc,fee,fine64,gate.short41b,gate.short63,mark0,p0]
  · linarith only[b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,pp,mn,band.cc,band.xx,fee,fine64,gate.cross3,p1,p2,A128high1Price]
  · linarith only[b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,pp,mn,band.cc,band.xx,fee,fine64,gate.short41b,p2,A128high1Price]
  · linarith only[combined73.2.2.2,b.n3]
  · left
    linarith only[b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,pp,mn,band.cc,band.xx,fee,fine64,gate.cross3,p1,p2,A128high1Price]
end
section
theorem caseA32x60 (gate:StableGuard63 x z) (b:Plain53 x z) (ri:wall1RowI x) (le:lossE x)
  (w:Witness53 .a 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have exAE73R807H32:=prices ⟨1481648185170304,1481648185170304,-3745934364586432,1093734486230700,779232696062516,-1872967182293216,-387913698939604,0,140851345063102,2028185468637632,0,195659498561456,-686194123013740,107451698555506,58530224446663,78625447542046,14413125506730⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact AE73R807H32⟩
  norm_num[Line53.total,Line53.offset] at exAE73R807H32
  have Join70A32u457w1:=prices ⟨8002633,16322330,-25704523,6426356,6426506,-12852262,-1576027,1375455,3240322,28455583,0,5000000000,-6166884,1555351,569652,0,259222⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact certJoin70A32u457w1⟩
  norm_num[Line53.total,Line53.offset] at Join70A32u457w1
  have Join70A32u457w2:=prices ⟨7844588,16200099,-25212982,6303470,6303620,-12606491,-1540868,1178919,3195229,27570969,0,5000000000,-6047606,1533706,553360,0,255614⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact certJoin70A32u457w2⟩
  norm_num[Line53.total,Line53.offset] at Join70A32u457w2
  have Join70A32u467:=prices ⟨150000450,94397333,-142556882,35639446,35639596,-50427410,-8932888,14147025,17324501,150000050,0,5000000000,-34253239,8315757,3365987,0,1385956⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact certJoin70A32u467⟩
  norm_num[Line53.total,Line53.offset] at Join70A32u467
  have mn:=band.mn
  norm_num at mn
  have p0:=prices ⟨225650370,109817879,-415363707,94031393,113650510,-125853294,-28711451,0,52380759,46929066,0,5000000000,-88225250,25142785,6342090,0,4190461⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteA32x0x60⟩
  norm_num[Line53.total,Line53.offset] at p0
  have p1:=prices ⟨1635884991,1106800508,-1243534802,400281737,635087849,-403432423,-199862855,-117403056,235924632,0,0,5000000000,-381407727,113243844,24574548,0,18873971⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteA32x1x60⟩
  norm_num[Line53.total,Line53.offset] at p1
  have p2:=prices ⟨143378272,109703944,-269915584,74603930,64694292,-139298182,-26419073,0,13356907,0,0,5000000000,-49593833,7907488,4217432,4598336,1309219⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteA32x2x60⟩
  norm_num[Line53.total,Line53.offset] at p2
  have c0:=prices ⟨100000360,350,-93793538,42022439,35557630,-77579469,-9697440,0,20177992,50917874,0,150000500,-33915932,9697440,2424360,0,1616240⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stableA32_0_63⟩
  norm_num[Line53.total,Line53.offset] at c0
  have c1:=prices ⟨313513874,156757107,-245700146,61425261,61425411,-48528507,-11275821,0,35991297,50,0,20000000500,-58545712,17275831,3839066,0,2879300⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stableA32_1_63⟩
  norm_num[Line53.total,Line53.offset] at c1
  have A32rangePrice:=prices ⟨35266273,2633261,-30632811,8111044,7205962,-5494010,-1763919,0,4133687,50,0,5000000000,-6874871,1984166,478639,0,330691⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact planA32rangex66⟩
  norm_num[Line53.total,Line53.offset] at A32rangePrice
  simp only[Fee53] at fee
  have A32variationi0b068:=prices ⟨275626986,87813618,-134840195,33710274,33710424,-67420097,-5769009,0,19752046,23182935,0,5000000000,-32129864,9480978,2106880,0,1580160⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact priceA32variationi0b0x68⟩
  norm_num[Line53.total,Line53.offset] at A32variationi0b068
  have cut73:=(band.cut32x73 rfl).1
  have exRangeA73Short:=prices ⟨320,0,-896,244,204,-448,-76,160,100,1216,0,-256,-196,48,19,0,8⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact RangeA73Short⟩
  norm_num[Line53.total,Line53.offset] at exRangeA73Short
  have exRangeA73Long:=prices ⟨21760,0,-50688,15400,9944,-25344,-6360,10880,1698,72448,0,-20496,-8944,1019,1132,717,151⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact RangeA73Long⟩
  norm_num[Line53.total,Line53.offset] at exRangeA73Long
  constructor
  · linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,mn,band.cap,band.cc,band.xx,fee,gate.short41b,p0,p2,c0]
  · rcases rangeJoin32x70 band with u70a|⟨u70a,u70b,u70c⟩|u70a|⟨u70a,u70b⟩
    ·linarith only[b.n3,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,gate.crossFour68,band.cap,band.cc,fee,mn,Join70A32u457w1,Join70A32u457w2,Join70A32u467,u70a]
    ·linarith only[b.n3,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,gate.cross15,band.cc,fee,mn,Join70A32u457w1,Join70A32u457w2,u70b,u70c]
    ·linarith only[b.n3,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p17,gate.short41b,band.cc,band.xx,fee,p2,u70a]
    ·linarith only[gate.wr72,gate.cross15,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,band.cc,band.xx,fee,Join70A32u457w1,mn,p2,A32variationi0b068,u70b]
  · linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,mn,band.cap,band.cc,band.xx,fee,gate.cross3,p1,p2,c0]
  · have fin72x0:=prices ⟨11333980897,7062372641,-23117747681,5498093153,6060786048,-4496522920,-1303742090,122730103,3166587237,0,0,588293430,-5244761934,1519963994,361214843,0,253326979⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rA32y60p2⟩
    norm_num[Line53.total,Line53.offset] at fin72x0
    linarith only[gate.wr72,gate.cross15,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,band.cap,band.cc,band.xx,fee,mn,p2,A32rangePrice,fin72x0]
  · linarith only[b.n3,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,mn,band.cap,band.cc,fee,gate.cross3,p1,c1,A32rangePrice,A32variationi0b068]
  · linarith only[b.n3,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,mn,band.cap,band.cc,fee,gate.cross3,p1,c1,A32rangePrice,A32variationi0b068]
  · linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,mn,band.cap,band.cc,band.xx,fee,gate.cross3,p1,p2,c0]
  · rcases band.layer32 rfl with aux0|aux0|aux0
    ·linarith only[gate.cross15,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,band.cc,band.cap,cut73,fee,Join70A32u457w1,A32rangePrice,aux0,exRangeA73Short]
    ·linarith only[gate.short41b,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,band.cc,band.xx,band.cap,fee,p2,c0,aux0]
    ·linarith only[gate.short41b,gate.cross15,b.n0,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p17,band.cc,band.xx,fee,c0,exAE73R807H32,aux0,exRangeA73Long]
  · linarith only[b.n3,b.n0,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,band.xx,fee,gate.cross3,p1,p2,A32rangePrice,A32variationi0b068]
  · linarith only[b.hz,b.n0,b.n3,b.p11,b.p13,b.p16,b.p17,b.r1,b.r2,mn,band.cap,band.cc,band.xx,fee,gate.short41b,gate.cross15,p2,c0]
  · rcases band.layer32 rfl with next69|next69|next69
    ·linarith only[b.n3,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,gate.cross15,band.cap,band.cc,fee,mn,next69,Join70A32u457w2,Join70A32u467]
    ·linarith only[b.n3,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p17,gate.short41b,band.cc,band.xx,fee,p2,next69]
    ·linarith only[b.p16,A32variationi0b068,b.p15,band.xx,next69,band.cc,b.p10,b.p9,exAE73R807H32,gate.wr72,b.n0,b.p11,b.p8,b.r0,b.n1,fee,b.n3]
  · left
    linarith only[b.n3,b.n0,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,band.xx,fee,gate.cross3,p1,p2,A32rangePrice,A32variationi0b068]
end
section
theorem caseE32x60 (gate:StableGuard63 x z) (b:Plain53 x z) (ri:wall1RowIII x) (le:lossEven72 x)
  (w:Witness53 .even 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
  simp only[wall1RowIII,lossEven72,qDegree,uDegree,yDegree] at ri le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have cut73:=(band.cut32x73 rfl).1
  have exAE73E970H32:=prices ⟨136,136,-248,65,59,-124,-71,12,18,112,0,-18,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨by decide,by decide,AE73E970H32⟩⟩
  norm_num[Line53.total,Line53.offset] at exAE73E970H32
  have Join70E32u553cv:=prices ⟨150000450,11728999,29228822,18326214,10995958,-17592923,-16859933,0,4398293,35185996,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,certJoin70E32u553cv⟩⟩
  norm_num[Line53.total,Line53.offset] at Join70E32u553cv
  have mark0:=prices ⟨194682818,92332689,-100466933,50738830,30443528,-48709034,-46679539,0,12177321,37558602,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,stE32gap0x64⟩⟩
  norm_num[Line53.total,Line53.offset] at mark0
  have mn:=band.mn
  norm_num at mn
  have p0:=prices ⟨3043779282,1552694167,-4572197481,1390858616,1034454662,-992803314,-1374491190,170018314,323669303,657364105,0,50000000000,100,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,siteE32x0x60⟩⟩
  norm_num[Line53.total,Line53.offset] at p0
  have c0:=prices ⟨157439337,28708200,-185136344,60427665,39249377,-99676442,-56097491,9602809,12518540,87817156,0,150000500,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,stableE32_0_63⟩⟩
  norm_num[Line53.total,Line53.offset] at c0
  have c1:=prices ⟨319817940,159896971,-247709093,65171688,58683459,-20439507,-70872284,10614011,17503286,50,0,150000500,257874,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,stableE32_1_63⟩⟩
  norm_num[Line53.total,Line53.offset] at c1
  have capspread:=prices ⟨500000450,116756135,-187178156,56383545,48054641,-104437587,-59505004,11884430,13734331,53410724,0,5000000000,558776,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,capE32spreadx65⟩⟩
  norm_num[Line53.total,Line53.offset] at capspread
  have E32den0Price:=prices ⟨242476704,121227999,-119017821,63818651,42353644,-74781788,-61741178,1846465,17310661,91115891,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,peakE32den0x66⟩⟩
  norm_num[Line53.total,Line53.offset] at E32den0Price
  have E32den1Price:=prices ⟨184007914,121227999,-153895556,63818651,42353644,-74781788,-61741178,1846465,17310661,91115891,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,peakE32den1x66⟩⟩
  norm_num[Line53.total,Line53.offset] at E32den1Price
  have E32den2Price:=prices ⟨242476704,121227999,-153895556,63818651,42353644,-74781788,-61741178,1846465,17310661,91115891,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,peakE32den2x66⟩⟩
  norm_num[Line53.total,Line53.offset] at E32den2Price
  have E32gap0Price:=prices ⟨224498208,107239096,-115101627,56126839,36880999,-64544320,-54025440,1456666,15043643,75076288,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,peakE32gap0x66⟩⟩
  norm_num[Line53.total,Line53.offset] at E32gap0Price
  have E32gap1Price:=prices ⟨164165031,107239096,-132001973,56126839,36880999,-64544320,-54025440,1456666,15043643,75076288,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,peakE32gap1x66⟩⟩
  norm_num[Line53.total,Line53.offset] at E32gap1Price
  have E32gap2Price:=prices ⟨228331811,109155732,-136448701,56819618,37708716,-66580389,-54969961,1643961,15412189,80554161,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,peakE32gap2x66⟩⟩
  norm_num[Line53.total,Line53.offset] at E32gap2Price
  have E32spread0Price:=prices ⟨500000450,338353210,-413396877,170975940,117119327,-243099613,-166231801,13307648,44368934,220602186,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,planE32spread0x66⟩⟩
  norm_num[Line53.total,Line53.offset] at E32spread0Price
  have E32spread2Price:=prices ⟨500000450,391308685,-499999900,193693297,154320520,-348013218,-195069341,20374585,36911204,50,0,5000000000,3476224,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,planE32spread2x66⟩⟩
  norm_num[Line53.total,Line53.offset] at E32spread2Price
  have E32volume0Price:=prices ⟨285267800,132620323,-143324356,72449621,46318817,-117511566,-69160102,11106749,19552365,116883530,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,planE32volume0x66⟩⟩
  norm_num[Line53.total,Line53.offset] at E32volume0Price
  have E32rangei0b068:=prices ⟨34845242,2420213,-30452804,9584708,5642294,-15226402,-8904755,2052879,2583109,30452954,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,priceE32rangei0b0x68⟩⟩
  norm_num[Line53.total,Line53.offset] at E32rangei0b068
  have r757:=prices ⟨233979526530,30036126392,-400472138467,121300362699,78935728534,-23435075389,-112679138830,18725364100,23849893854,10,0,-35597070228,848207729,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,joined71x757h32⟩⟩
  norm_num[Line53.total,Line53.offset] at r757
  have r781:=prices ⟨33329659264,10980515155,-21632463749,6114180757,4702073118,-6131975375,-6149775033,-298143942,1483303212,6102309341,0,676682936,8000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,joined71x781h32⟩⟩
  norm_num[Line53.total,Line53.offset] at r781
  constructor
  · rcases band.price32 rfl with step710|step710|⟨step710,step711|step711⟩
    ·linarith only[gate.cross15,gate.crossFour68,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,band.cap,band.cc,mn,E32rangei0b068,r757,step710]
    ·by_contra! denied72
     linarith only[gate.short41b,gate.cross15,b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,band.cap,band.cc,mn,E32spread2Price,step710,denied72]
    ·linarith only[gate.cross15,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r2,band.cc,mn,p0,c0,E32den1Price,E32rangei0b068,step710]
    ·linarith only[gate.cross15,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r2,band.cc,mn,p0,E32den1Price,E32rangei0b068,step710,step711]
  · linarith only[E32spread2Price,b.n0,b.p11,b.p13,b.p16,b.p17,b.p9,b.r0,b.r2,band.cap,band.cc,c1,cut73,exAE73E970H32,gate.crossPlus73,gate.wr72]
  · rcases band.medium68 rfl with sm|above|⟨ml,mh,md⟩
    ·rcases gate.crossCubic with u70a|u70a
     ·linarith only[b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,gate.cross3,band.cap,band.cc,mn,E32den1Price,E32rangei0b068,sm,u70a]
     ·rcases band.joint32x71 rfl with lo71|hi71|⟨e71,z71⟩|mid71
      ·linarith only[E32den1Price,Join70E32u553cv,b.n0,b.n3,b.p11,b.p13,b.p14,b.p16,b.p17,b.p9,b.r0,b.r2,band.cap,cut73,gate.crossEven73,lo71]
      ·linarith only[sm,hi71]
      ·rcases band.extra32x71 rfl e71 z71 with j71|c71
       ·linarith only[E32den1Price,Join70E32u553cv,b.n0,b.n3,b.p11,b.p13,b.p16,b.p17,b.p8,b.p9,b.r2,band.cc,band.zn,e71,gate.crossEven73,j71]
       ·linarith only[E32den1Price,Join70E32u553cv,b.n0,b.n3,b.p11,b.p13,b.p16,b.p17,b.p9,b.r0,b.r2,band.cap,band.zn,c71,e71,gate.crossEven73]
      ·linarith only[E32den1Price,Join70E32u553cv,b.n0,b.n3,b.p11,b.p13,b.p16,b.p17,b.p9,b.r0,b.r2,band.cap,band.cc,cut73,mid71,u70a]
    ·rcases band.layer32 rfl with short|tall|step
     ·linarith only[above,short]
     ·linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,gate.short41b,gate.cross15,E32spread2Price,tall]
     ·linarith only[b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cc,gate.cross3,E32gap2Price,E32den1Price,step,above]
    ·rcases band.joint32x71 rfl with lo71|hi71|⟨e71,_⟩|mid71
     ·linarith only[ml,lo71]
     ·linarith only[mh,hi71]
     ·linarith only[ml,e71]
     ·linarith only[E32den0Price,b.n0,b.n1,b.p11,b.p13,b.p14,b.p16,b.p17,b.p9,b.r0,b.r2,cut73,gate.cross18,gate.cross3,mid71,ml]
  · rcases band.medium68 rfl with sm|above|⟨ml,mh,md⟩
    ·linarith only[b.n3,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,gate.short41b,gate.cross15,E32den1Price,E32rangei0b068,sm]
    ·rcases band.layer32 rfl with short|tall|step
     ·linarith only[above,short]
     ·linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,gate.short41b,gate.cross15,E32spread2Price,tall]
     ·linarith only[b.n3,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cc,gate.short41b,gate.cross15,E32den1Price,E32spread0Price,E32rangei0b068,step]
    ·linarith only[b.n3,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cc,gate.cross15,p0,E32den1Price,E32rangei0b068,mh,md]
  · rcases band.medium68 rfl with sm|above|⟨ml,mh,md⟩
    ·linarith only[gate.cross3,gate.crossFour68,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,band.cap,band.cc,mn,E32den1Price,E32rangei0b068,r781,sm]
    ·rcases band.layer32 rfl with short|tall|step
     ·linarith only[above,short]
     ·linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,gate.short41b,gate.cross15,E32spread2Price,tall]
     ·linarith only[gate.cross3,gate.crossFour68,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r2,band.cc,mn,E32den1Price,E32rangei0b068,r781,above,step]
    ·linarith only[b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r2,gate.cross3,gate.crossFour68,band.cc,mn,E32den1Price,E32rangei0b068,mh,md,r781]
  · rcases band.medium68 rfl with sm|above|⟨ml,mh,md⟩
    ·rcases gate.crossCubic with cubicRoom|cubicPaid
     ·linarith only[b.n3,b.n0,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,gate.cross3,E32den1Price,E32rangei0b068,sm,cubicRoom]
     ·rcases band.joint32x71 rfl with lo71|hi71|⟨e71,z71⟩|mid71
      ·linarith only[E32den1Price,Join70E32u553cv,b.n0,b.n3,b.p11,b.p13,b.p16,b.p17,b.p8,b.p9,b.r0,b.r2,band.cap,band.cc,gate.crossEven73,lo71]
      ·linarith only[sm,hi71]
      ·rcases band.extra32x71 rfl e71 z71 with j71|c71
       ·linarith only[E32den0Price,E32den1Price,Join70E32u553cv,b.n0,b.p11,b.p13,b.p16,b.p17,b.p9,b.r0,b.r2,band.cc,e71,gate.crossEven73,j71,z71]
       ·linarith only[E32den1Price,Join70E32u553cv,b.n0,b.n3,b.p11,b.p13,b.p16,b.p17,b.p9,b.r0,b.r2,band.cap,band.zn,c71,e71,gate.crossEven73]
      ·linarith only[E32den0Price,E32gap2Price,Join70E32u553cv,b.n0,b.p11,b.p13,b.p16,b.p17,b.p8,b.p9,b.r0,b.r2,band.cap,band.cc,cubicPaid,mid71]
    ·rcases band.layer32 rfl with short|tall|step
     ·linarith only[above,short]
     ·linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,gate.short41b,gate.cross15,E32spread2Price,tall]
     ·linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cc,gate.cross3,E32gap2Price,step,above]
    ·rcases gate.crossCubic with u70a|u70a
     ·linarith only[b.n3,b.n0,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,gate.cross3,band.cc,mn,E32den1Price,E32rangei0b068,mh,md,u70a]
     ·rcases band.joint32x71 rfl with lo71|hi71|⟨e71,_⟩|mid71
      ·linarith only[ml,lo71]
      ·linarith only[mh,hi71]
      ·linarith only[ml,e71]
      ·linarith only[b.n0,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r2,band.cc,mn,E32den0Price,E32den2Price,E32gap2Price,ml,u70a,mid71]
  · rcases band.medium68 rfl with sm|above|⟨ml,mh,md⟩
    ·rcases gate.crossCubic with u70a|u70a
     ·linarith only[b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r2,gate.cross3,band.cap,band.cc,mn,E32den1Price,E32rangei0b068,sm,u70a]
     ·rcases band.joint32x71 rfl with lo71|hi71|⟨e71,z71⟩|mid71
      ·linarith only[E32den1Price,Join70E32u553cv,b.n0,b.p11,b.p13,b.p14,b.p16,b.p17,b.p9,b.r0,b.r2,band.cap,cut73,gate.cross3,gate.crossEven73,lo71]
      ·linarith only[sm,hi71]
      ·rcases band.extra32x71 rfl e71 z71 with j71|c71
       ·linarith only[E32den0Price,E32den1Price,Join70E32u553cv,b.n0,b.p11,b.p13,b.p16,b.p17,b.p9,b.r0,b.r2,band.cc,e71,j71,u70a,z71]
       ·linarith only[E32den1Price,E32rangei0b068,Join70E32u553cv,b.p11,b.p13,b.p16,b.p17,b.p9,b.r0,b.r2,band.cap,band.zn,c71,e71,gate.crossEven73,r781]
      ·linarith only[E32den0Price,E32den1Price,Join70E32u553cv,b.n0,b.p11,b.p13,b.p14,b.p16,b.p17,b.p8,b.p9,b.r2,band.cc,band.mn,gate.cross3,mid71]
    ·rcases band.layer32 rfl with short|tall|step
     ·linarith only[above,short]
     ·linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,gate.short41b,gate.cross15,E32spread2Price,tall]
     ·linarith only[b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cc,gate.cross3,E32den1Price,E32rangei0b068,step,above]
    ·rcases band.joint32x71 rfl with lo71|hi71|⟨e71,_⟩|mid71
     ·linarith only[ml,lo71]
     ·linarith only[mh,hi71]
     ·linarith only[ml,e71]
     ·linarith only[E32den0Price,E32den1Price,Join70E32u553cv,b.n0,b.p11,b.p13,b.p16,b.p17,b.p8,b.p9,b.r0,b.r2,band.cc,gate.cross3,mid71,ml]
  · rcases band.medium68 rfl with sm|above|⟨ml,mh,md⟩
    ·linarith only[b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,gate.short41b,gate.cross13,gate.cross15,band.cap,band.cc,mn,p0,E32rangei0b068,sm]
    ·rcases band.layer32 rfl with short|tall|step
     ·linarith only[above,short]
     ·linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,gate.short41b,gate.cross15,E32spread2Price,tall]
     ·linarith only[b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cc,gate.short41b,gate.cross15,c0,capspread,E32volume0Price,E32rangei0b068,step]
    ·linarith only[b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,gate.short41b,gate.cross15,band.cc,mn,p0,E32rangei0b068,mh,md]
  · rcases band.medium68 rfl with sm|above|⟨ml,mh,md⟩
    ·linarith only[b.n0,b.n1,b.n3,b.p9,b.p13,b.p14,b.p16,b.p17,b.r3,band.cap,band.cc,gate.cross15,E32gap2Price,E32volume0Price,sm]
    ·rcases band.layer32 rfl with short|tall|step
     ·linarith only[above,short]
     ·linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,gate.short41b,gate.cross15,E32spread2Price,tall]
     ·linarith only[b.n0,b.n1,b.n3,b.p9,b.p13,b.p14,b.p16,b.p17,b.r3,band.cc,gate.cross15,E32gap2Price,E32volume0Price,step,above]
    ·linarith only[b.n0,b.n1,b.n3,b.p9,b.p13,b.p14,b.p16,b.p17,b.r3,band.cc,gate.cross15,E32gap2Price,E32volume0Price,mh,md]
  · rcases band.medium68 rfl with sm|above|⟨ml,mh,md⟩
    ·linarith only[b.n3,b.n0,b.p9,b.p13,b.p14,b.p16,b.p17,b.r3,band.cap,band.cc,gate.short41b,gate.cross15,E32den1Price,E32volume0Price,E32rangei0b068,sm]
    ·rcases band.layer32 rfl with short|tall|step
     ·linarith only[above,short]
     ·linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,gate.short41b,gate.cross15,E32spread2Price,tall]
     ·linarith only[b.n3,b.n0,b.n1,b.p9,b.p13,b.p14,b.p16,b.p17,b.r3,band.cc,gate.short41b,gate.cross15,E32volume0Price,E32rangei0b068,step,above]
    ·linarith only[b.n3,b.n0,b.n1,b.p9,b.p13,b.p14,b.p16,b.p17,b.r3,band.cc,gate.short41b,gate.cross15,E32volume0Price,E32rangei0b068,mh,md]
  · rcases band.medium68 rfl with sm|above|⟨ml,mh,md⟩
    ·linarith only[b.n3,b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,mn,band.cap,band.cc,gate.short41b,gate.cross15,E32rangei0b068,sm]
    ·rcases band.layer32 rfl with short|tall|step
     ·linarith only[above,short]
     ·linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,gate.short41b,gate.cross15,E32spread2Price,tall]
     ·linarith only[b.n0,b.n1,b.n3,b.p11,b.p14,b.p16,b.p8,b.p9,b.r0,band.mn,cut73,exAE73E970H32,gate.crossPlus73,gate.wr72,step]
    ·linarith only[b.n3,b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,mn,band.cc,gate.short41b,gate.cross15,E32rangei0b068,mh,md]
  · rcases band.medium68 rfl with sm|above|⟨ml,mh,md⟩
    · right
      linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r2,b.r3,gate.cross3,band.cap,band.cc,mn,E32gap2Price,sm]
    · rcases band.layer32 rfl with short|tall|step
      · linarith only[above,short]
      · left;linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,gate.short41b,gate.cross15,E32spread2Price,tall]
      · by_contra! blocked72
        obtain ⟨denied72,alt72⟩:=blocked72
        linarith only[gate.cross3,b.n0,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.r0,b.r3,band.cc,mark0,E32gap1Price,E32spread0Price,step,alt72,denied72]
    · right
      linarith only[b.n3,b.n0,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,gate.cross3,band.cc,mn,E32gap0Price,E32gap1Price,mh,md]
end
section
theorem caseE128x60 {P:ℤ} (hp:128≤P) (level:Levels53 P) (gate:StableGuard63 x z) (b:Plain53 x z) (ri:wall1RowIII x) (le:lossEven72 x)
  (w:Witness53 .even P 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
  simp only[wall1RowIII,lossEven72,qDegree,uDegree,yDegree] at ri le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have pp:128≤(P:ℚ):=by exact_mod_cast hp
  have mn:4*((x 18-x 19)/2)+2*128≤x 15-2*x 19:=by linarith only[pp,band.mn]
  have p0:=prices ⟨3807284291,1098177978,-4153636319,1191136440,885681969,-1718092431,-1189244869,144473643,279588895,0,0,50000000000,20342087,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,siteE128x0x60 hp⟩⟩
  norm_num[Line53.total,Line53.offset] at p0
  have p1:=prices ⟨23297190208,18028088836,-19363625779,9355582271,6766611652,-2330668691,-9193523801,-712727192,2248605700,118732911,0,50000000000,10832220,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,siteE128x1x60 hp⟩⟩
  norm_num[Line53.total,Line53.offset] at p1
  have ranges:P=128∨256≤P:=by unfold Levels53 at level;omega
  rcases ranges with rfl|h256
  · norm_num at p0 p1
    have c0:=prices ⟨120618320,10299356,-104591076,50107067,35313432,-11408862,-48691922,8229337,11794156,50,0,20000000500,113243,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,stableE128_0_63⟩⟩
    norm_num[Line53.total,Line53.offset] at c0
    have c1:=prices ⟨324969157,162472158,-250649348,71175335,54149939,-125324674,-71690598,10785068,18049058,107146881,0,20000000500,5026,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,stableE128_1_63⟩⟩
    norm_num[Line53.total,Line53.offset] at c1
    have c2:=prices ⟨2278871317,1039323764,-1175189937,543944485,415837544,-959781429,-547214650,92465117,134647870,515896669,0,20000000500,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,stableE128_2_63⟩⟩
    norm_num[Line53.total,Line53.offset] at c2
    have fine64:=band.fine (by decide)
    have E128rangePrice:=prices ⟨17638632,2515766,-30528739,8939157,6325813,-2047446,-8699225,1186881,2111747,50,0,5000000000,14939,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,planE128rangex66⟩⟩
    norm_num[Line53.total,Line53.offset] at E128rangePrice
    have E128spread1Price:=prices ⟨420393783,429013406,-499999900,210455547,159160025,-291614635,-209937986,5889071,49984950,50,0,5000000000,184083,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,planE128spread1x66⟩⟩
    norm_num[Line53.total,Line53.offset] at E128spread1Price
    have E128den67:=prices ⟨83707998,72780253,-135474716,39326998,28410960,-9290281,-38604974,-2887888,9472589,50,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,priceE128denx67⟩⟩
    norm_num[Line53.total,Line53.offset] at E128den67
    have E128spread67:=prices ⟨430872275,443132935,-499999900,215316931,160710009,-277103578,-215555093,2692026,55083846,340104832,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,priceE128spreadx67⟩⟩
    norm_num[Line53.total,Line53.offset] at E128spread67
    have row_E128_887:=prices ⟨9170945234,4130241303,-6155168893,2475753207,1788544950,-584855471,-2430304100,-181801621,596326042,5000,0,1800000006000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,joined71x887h128⟩⟩
    norm_num[Line53.total,Line53.offset] at row_E128_887
    have row_E128_896:=prices ⟨3860824311,826056153,-932453802,538075988,360058634,-898118622,-517763914,160536862,137409205,2117315968,0,300000006000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,joined71x896h128⟩⟩
    norm_num[Line53.total,Line53.offset] at row_E128_896
    have row_E128_898:=prices ⟨2155148617,980705678,-1146334582,535847528,407549030,-943380558,-540253556,85017323,137126554,906063438,0,300000006000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,joined71x898h128⟩⟩
    norm_num[Line53.total,Line53.offset] at row_E128_898
    have cut73:=band.cutAll73 (by decide)
    norm_num at cut73
    constructor
    · linarith only[b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r2,mn,band.cc,gate.cross15,fine64,p0,c0,E128rangePrice]
    · linarith only[b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r2,mn,band.cap,band.cc,gate.short63,gate.cross15,fine64,c1,E128rangePrice,E128den67]
    · linarith only[gate.cross3,b.n1,b.n3,b.p11,b.p13,b.p16,b.p17,b.r0,b.r1,b.r2,mn,p1,band.cc,fine64,E128den67,row_E128_887]
    · linarith only[b.n3,b.n0,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r2,mn,band.cap,band.cc,gate.short63,gate.cross15,fine64,c1,E128rangePrice]
    · linarith only[b.n3,b.n0,b.p11,b.p13,b.p16,b.p17,b.r0,b.r1,b.r2,mn,band.cc,gate.cross3,gate.cross15,fine64,p0,E128rangePrice,E128den67]
    · rcases gate.crossCubic with cubicRoom|cubicPaid
      ·linarith only[b.n3,b.n0,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cc,gate.cross3,fine64,p0,E128rangePrice,E128den67,cubicRoom]
      ·linarith only[b.n0,b.n1,b.n3,b.p11,b.p13,b.p16,b.p17,b.r0,b.r1,b.r2,mn,p1,band.cc,fine64,row_E128_887,cubicPaid]
    · rcases gate.crossCubic with cubicRoom|cubicPaid
      ·linarith only[b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,gate.cross3,band.cc,mn,p0,fine64,E128rangePrice,cubicRoom]
      ·linarith only[b.n0,b.n3,b.p11,b.p13,b.p16,b.p17,b.r0,b.r1,b.r2,band.cc,mn,p1,fine64,E128spread1Price,cubicPaid,row_E128_887]
    · linarith only[b.n3,b.n0,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r2,mn,band.cc,gate.short41b,gate.cross15,fine64,p0,c0,E128rangePrice]
    · rcases band.over128 level (by decide) with step|tall
      ·linarith only[E128spread67,b.n0,b.p13,b.p14,b.p16,b.p17,b.p9,b.r3,band.cc,c1,cut73,gate.cross15,gate.short41b,p0,step]
      ·linarith only[b.n3,b.n0,b.n1,b.p9,b.p13,b.p14,b.p16,b.p17,b.r3,band.cc,gate.cross15,fine64,c1,E128spread1Price,E128den67,tall]
    · rcases band.over128 level (by decide) with step|tall
      · rcases band.p128 rfl with ⟨f0,f1,f2,f3,f4⟩|⟨f0,f1,f2,f3⟩|⟨f0,f1⟩|⟨f0,f1,f2⟩|⟨f0,f1,f2,f3⟩|f0
        · linarith only[E128spread67,b.hz,b.n0,b.p13,b.p14,b.p16,b.p17,b.r3,band.mn,f1,f3,gate.cross13,gate.crossFour68,gate.short41b,row_E128_896]
        · have jCut:=(band.envelope128 rfl).1 f0
          linarith only[E128spread67,b.n1,b.p13,b.p16,b.p17,b.r3,band.zn,f0,f3,gate.cross13,gate.crossFour68,gate.short41b,gate.wr72,jCut,row_E128_896]
        · linarith only[b.n0,b.n1,b.p13,b.p14,b.p16,b.p17,b.p9,b.r3,cut73,f0,f1,gate.cross15,gate.crossFour68,gate.wr72,row_E128_898]
        · linarith only[E128spread67,b.n0,b.n1,b.p13,b.p14,b.p16,b.p17,b.p9,b.r3,band.cc,f0,f2,gate.crossFour68,gate.short41b,row_E128_898]
        · linarith only[b.n0,b.n3,b.p13,b.p14,b.p16,b.p17,b.p9,b.r3,band.cc,c1,f0,f2,gate.crossFour68,gate.short41b,row_E128_898]
        · linarith only[b.n3,b.p13,b.p14,b.p16,b.p17,b.p9,b.r3,band.cc,c2,f0,gate.cross15,gate.crossFour68,le,p0,step]
      · rcases band.middle128 rfl with jCut|jCut|⟨_,jCut⟩
        ·linarith only[jCut,tall]
        ·linarith only[b.n0,b.n3,b.p13,b.p14,b.p16,b.p17,b.p9,b.r3,band.cc,c2,fine64,gate.cross13,gate.cross3,gate.crossFour68,jCut]
        ·linarith only[b.n0,b.n3,b.p13,b.p14,b.p16,b.p17,b.p9,b.r3,band.cc,c2,gate.cross13,gate.cross3,gate.crossFour68,jCut,tall]
    · linarith only[b.n3,b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,mn,band.cap,band.cc,gate.short63,gate.cross15,fine64,c1]
    · right
      linarith only[E128spread1Price,b.n0,b.n3,b.p11,b.p13,b.p14,b.p16,b.p17,b.p9,b.r2,b.r3,cut73,fine64,gate.crossEven73,p1,row_E128_887]
  · have pp:256≤(P:ℚ):=by exact_mod_cast h256
    have mn:4*((x 18-x 19)/2)+2*256≤x 15-2*x 19:=by linarith only[pp,band.mn]
    have fine64:=band.fine hp
    have mark0:=prices ⟨35057084,2527347,-30538998,8709879,6560220,-2169476,-8699656,1069893,2125578,50,0,5000000000,7012,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,stE256range0x64 h256⟩⟩
    norm_num[Line53.total,Line53.offset] at mark0
    have mark1:=prices ⟨32402856,16200099,-25212982,7168036,5439055,-1815003,-7198772,1178919,1790730,50,0,5000000000,265,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,stE256high0x64 h256⟩⟩
    norm_num[Line53.total,Line53.offset] at mark1
    have E256spread0Price:=prices ⟨209198476,134746785,-249929761,83484739,62609566,-135876713,-83455838,7869063,20817971,106042699,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,planE256spread0x66 h256⟩⟩
    norm_num[Line53.total,Line53.offset] at E256spread0Price
    have E256spread1Price:=prices ⟨500000450,405834477,-499999900,209798571,158458578,-293101492,-209813294,6888769,51471560,50,0,5000000000,107687,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,planE256spread1x66 h256⟩⟩
    norm_num[Line53.total,Line53.offset] at E256spread1Price
    have prE256fresh644:=prices ⟨11101732,549685,-16613490,4737872,3569474,-1179304,-4732785,888994,1152523,50,0,5000000000,7057,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,certE256fresh644 h256⟩⟩
    norm_num[Line53.total,Line53.offset] at prE256fresh644
    have E256gap67:=prices ⟨139334795,64661070,-100789928,33977441,25252598,-22847613,-33781746,-2704093,8341254,50,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,priceE256gapx67 h256⟩⟩
    norm_num[Line53.total,Line53.offset] at E256gap67
    have cut73:=band.cutAll73 (by omega)
    have fineNew:=band.fine256 h256
    constructor
    · linarith only[b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,gate.cross15,gate.crossFour68,band.cc,p0,mn,fine64,prE256fresh644]
    · linarith only[b.n3,b.n0,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cc,gate.short63,gate.cross15,fine64,p0,mark1]
    · linarith only[gate.cross3,b.n3,b.p11,b.p13,b.p14,b.p16,b.p17,b.r0,b.r1,b.r2,band.cap,band.cc,p1,mn,mark0,E256gap67]
    · linarith only[b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,gate.cross15,gate.crossFour68,band.cc,p0,mn,fine64,mark0,mark1,prE256fresh644]
    · linarith only[E256gap67,b.n0,b.n1,b.n3,b.p10,b.p11,b.p13,b.p14,b.p15,b.p16,b.p8,b.r2,band.cap,cut73,gate.crossFour73,pp,mark0,mn]
    · linarith only[b.n0,b.n1,b.n3,b.p11,b.p13,b.p14,b.p16,b.p17,b.r0,b.r1,b.r2,mn,band.cap,band.cc,gate.cross3,E256gap67]
    · by_cases h512x:512≤P
      · by_cases h1024x:1024≤P
        · have px71:1024≤(P:ℚ):=by exact_mod_cast (show 1024≤P by omega)
          have fine71:=band.fine512 (by omega)
          linarith only[E256gap67,b.n3,b.p11,b.p13,b.p14,b.p16,b.p17,b.p9,b.r0,b.r2,band.mn,cut73,fine71,gate.cross3,(show (1024:ℚ)≤P by exact_mod_cast h1024x),mark0,p1]
        · have px71:512≤(P:ℚ):=by exact_mod_cast (show 512≤P by omega)
          have fine71:=band.fine512 (by omega)
          have eq71:P=512:=by unfold Levels53 at level;omega
          have r887:=prices ⟨9170945234,4130241303,-6155168893,2475753207,1788544950,-584855471,-2430304100,-181801621,596326042,5000,0,1800000006000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,(by rw[eq71];exact joined71x887h512)⟩⟩
          norm_num[Line53.total,Line53.offset] at r887
          linarith only[b.n0,b.n3,b.p11,b.p13,b.p14,b.p16,b.p17,b.r0,b.r1,b.r2,gate.cross3,band.cc,E256gap67,band.mn,px71,fine71,r887]
      · have eq71:P=256:=by unfold Levels53 at level;omega
        have r887:=prices ⟨9170945234,4130241303,-6155168893,2475753207,1788544950,-584855471,-2430304100,-181801621,596326042,5000,0,1800000006000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,(by rw[eq71];exact joined71x887h256)⟩⟩
        norm_num[Line53.total,Line53.offset] at r887
        linarith only[b.n0,b.n3,b.p11,b.p13,b.p14,b.p16,b.p17,b.r0,b.r1,b.r2,gate.cross3,band.cap,band.cc,mn,E256gap67,r887]
    · linarith only[gate.wr72,gate.cross15,b.n0,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,band.cc,p0,mn,fine64,mark0,prE256fresh644]
    · rcases band.over256 level h256 with step|tall
      · rcases range256next69 band level h256 with ⟨f0,f1,f2,f3,f4⟩|⟨f0,f1⟩|f0
        · by_cases h512x:512≤P
          · have px71:512≤(P:ℚ):=by exact_mod_cast (show 512≤P by omega)
            linarith only[b.p14,f0,band.mn,px71]
          · have eq71:P=256:=by unfold Levels53 at level;omega
            have r898:=prices ⟨2155148617,980705678,-1146334582,535847528,407549030,-943380558,-540253556,85017323,137126554,906063438,0,300000006000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,(by rw[eq71];exact joined71x898h256)⟩⟩
            norm_num[Line53.total,Line53.offset] at r898
            linarith only[E256gap67,b.n0,b.n1,b.n3,b.p13,b.p14,b.p16,b.p17,b.p9,b.r3,f1,f3,gate.crossFour68,mn,r898]
        · by_cases h512x:512≤P
          · by_cases h1024x:1024≤P
            · have px71:1024≤(P:ℚ):=by exact_mod_cast (show 1024≤P by omega)
              linarith only[E256spread0Price,b.n0,b.n1,b.n3,b.p13,b.p14,b.p16,b.p17,b.p9,b.r3,band.mn,cut73,f1,gate.crossFour73,(show (1024:ℚ)≤P by exact_mod_cast h1024x),ri]
            · have px71:512≤(P:ℚ):=by exact_mod_cast (show 512≤P by omega)
              have fine71:=band.fine512 (by omega)
              have eq71:P=512:=by unfold Levels53 at level;omega
              have r935:=prices ⟨25321343927,10386111458,-12548558846,5189775515,3840401881,-7776271685,-5165731875,349191324,1800000000020,10040791473,0,1800000000020,8000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,(by rw[eq71];exact joined71x935h512)⟩⟩
              norm_num[Line53.total,Line53.offset] at r935
              rcases band.p512 eq71 with ⟨ka0,ka1,ka2,ka3,ka4⟩|⟨ka0,ka1,ka2,ka3⟩|⟨ka0,ka1⟩|⟨ka0,ka1,ka2⟩|ka0
              · linarith only[E256spread0Price,b.n0,b.n1,b.n3,b.p13,b.p14,b.p16,b.p17,b.p9,b.r3,band.mn,gate.crossFour68,(show (512:ℚ)≤P by exact_mod_cast h512x),ka1,ka3,ri]
              · linarith only[b.n0,b.n1,b.p9,b.p13,b.p14,b.p16,b.p17,b.r3,gate.crossFour68,E256spread0Price,E256gap67,r935,ka0,ka1,ka3]
              · linarith only[b.n0,b.n1,b.n3,b.p9,b.p13,b.p14,b.p16,b.p17,b.r3,gate.crossFour68,band.cc,E256spread0Price,E256gap67,ka0,ka1]
              · linarith only[b.n0,b.n1,b.n3,b.p9,b.p13,b.p14,b.p16,b.p17,b.r3,gate.crossFour68,band.cc,E256spread0Price,E256spread1Price,fine71,ka0]
              · linarith only[b.n0,b.n1,b.n3,b.p9,b.p13,b.p14,b.p16,b.p17,b.r3,gate.crossFour68,band.cc,E256spread0Price,E256spread1Price,fine71,ka0]
          · have eq71:P=256:=by unfold Levels53 at level;omega
            have r898:=prices ⟨2155148617,980705678,-1146334582,535847528,407549030,-943380558,-540253556,85017323,137126554,906063438,0,300000006000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,(by rw[eq71];exact joined71x898h256)⟩⟩
            norm_num[Line53.total,Line53.offset] at r898
            linarith only[E256spread0Price,b.n0,b.n1,b.p13,b.p14,b.p16,b.p17,b.p9,b.r3,cut73,f0,f1,gate.crossFour68,pp,r898,ri]
        · linarith only[gate.short41b,gate.crossFour68,b.n0,b.n1,b.p9,b.p13,b.p14,b.p16,b.p17,b.r3,band.cc,E256spread0Price,E256spread1Price,step,f0]
      · linarith only[E256spread1Price,b.n0,b.n1,b.p11,b.p13,b.p14,b.p16,b.p17,b.p8,b.p9,b.r3,band.cap,band.cc,gate.cross22,gate.crossFour73,tall]
    · rcases band.over256 level h256 with step|tall
      · rcases range256next69 band level h256 with ⟨f0,f1,f2,f3,f4⟩|⟨f0,f1⟩|f0
        · by_cases h512x:512≤P
          · have px71:512≤(P:ℚ):=by exact_mod_cast (show 512≤P by omega)
            linarith only[b.p14,f0,band.mn,px71]
          · have eq71:P=256:=by unfold Levels53 at level;omega
            have r898:=prices ⟨2155148617,980705678,-1146334582,535847528,407549030,-943380558,-540253556,85017323,137126554,906063438,0,300000006000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,(by rw[eq71];exact joined71x898h256)⟩⟩
            norm_num[Line53.total,Line53.offset] at r898
            linarith only[b.n0,b.n1,b.p13,b.p14,b.p16,b.p17,b.p9,b.r3,f1,f3,gate.crossFour68,gate.highPeak72,gate.wr72,mn,r898]
        · by_cases h512x:512≤P
          · by_cases h1024x:1024≤P
            · by_cases h2048x:2048≤P
              · have px71:2048≤(P:ℚ):=by exact_mod_cast (show 2048≤P by omega)
                have fine71:=band.fine2048 (by omega)
                linarith only[b.hz,b.n0,b.n1,b.n3,b.p13,b.p14,b.p16,b.p17,b.r3,gate.short41b,gate.crossFour68,band.cc,E256spread0Price,band.mn,px71,fine71]
              · have px71:1024≤(P:ℚ):=by exact_mod_cast (show 1024≤P by omega)
                have fine71:=band.fine512 (by omega)
                have eq71:P=1024:=by unfold Levels53 at level;omega
                rcases band.p1024 eq71 with ⟨ka0,ka1,ka2,ka3,ka4⟩|ka0
                · linarith only[E256spread0Price,b.hz,b.n0,b.n1,b.n3,b.p13,b.p14,b.p16,b.p17,b.r3,band.mn,gate.crossFour68,gate.short41b,(show (1024:ℚ)≤P by exact_mod_cast h1024x),ka1,ka3]
                · linarith only[E256spread0Price,b.hz,b.n0,b.n1,b.n3,b.p13,b.p14,b.p16,b.p17,b.r3,cut73,fine71,gate.cross15,gate.short41b,(show (1024:ℚ)≤P by exact_mod_cast h1024x),ka0]
            · have px71:512≤(P:ℚ):=by exact_mod_cast (show 512≤P by omega)
              have fine71:=band.fine512 (by omega)
              have eq71:P=512:=by unfold Levels53 at level;omega
              have r941:=prices ⟨5301686828,2423341544,-2753706240,1299326419,961183006,-2260502405,-1293607833,166213414,1800000000020,2753736250,0,1800000000020,8000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,(by rw[eq71];exact joined71x941h512)⟩⟩
              norm_num[Line53.total,Line53.offset] at r941
              rcases band.p512 eq71 with ⟨ka0,ka1,ka2,ka3,ka4⟩|⟨ka0,ka1,ka2,ka3⟩|⟨ka0,ka1⟩|⟨ka0,ka1,ka2⟩|ka0
              · linarith only[E256spread0Price,b.n0,b.n1,b.n3,b.p13,b.p14,b.p16,b.p17,b.r3,band.mn,gate.crossFour68,gate.short41b,(show (512:ℚ)≤P by exact_mod_cast h512x),ka1,ka3,r941]
              · linarith only[gate.short41b,gate.crossFour68,b.n0,b.n3,b.p9,b.p13,b.p14,b.p16,b.p17,b.r3,E256spread0Price,r941,ka0,ka1,ka3]
              · linarith only[E256spread0Price,b.hz,b.n0,b.n1,b.n3,b.p13,b.p14,b.p16,b.p17,b.r3,cut73,gate.crossFour68,gate.short41b,(show (512:ℚ)≤P by exact_mod_cast h512x),ka0,ka1]
              · linarith only[E256spread0Price,b.hz,b.n0,b.n1,b.n3,b.p13,b.p14,b.p16,b.p17,b.r3,band.cc,gate.crossFour68,gate.short41b,ka0,ka1]
              · linarith only[b.hz,b.n0,b.n1,b.n3,b.p13,b.p14,b.p16,b.p17,b.r3,gate.short41b,gate.crossFour68,band.cc,E256spread0Price,fine71,ka0]
          · have eq71:P=256:=by unfold Levels53 at level;omega
            have r898:=prices ⟨2155148617,980705678,-1146334582,535847528,407549030,-943380558,-540253556,85017323,137126554,906063438,0,300000006000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,(by rw[eq71];exact joined71x898h256)⟩⟩
            norm_num[Line53.total,Line53.offset] at r898
            linarith only[b.n0,b.n1,b.p13,b.p14,b.p16,b.p17,b.p9,b.r3,cut73,f0,f1,gate.crossFour68,gate.highPeak72,gate.wr72,pp,r898]
        · by_cases h512x:512≤P
          · have fine71:=band.fine512 (by omega)
            linarith only[E256spread0Price,b.hz,b.n0,b.n1,b.n3,b.p13,b.p14,b.p16,b.p17,b.r3,cut73,f0,fine71,gate.crossFour68,gate.short41b,(show (512:ℚ)≤P by exact_mod_cast h512x)]
          · have fine71:=band.fine256 (by omega)
            have eq71:P=256:=by unfold Levels53 at level;omega
            have r898:=prices ⟨2155148617,980705678,-1146334582,535847528,407549030,-943380558,-540253556,85017323,137126554,906063438,0,300000006000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,(by rw[eq71];exact joined71x898h256)⟩⟩
            norm_num[Line53.total,Line53.offset] at r898
            linarith only[b.n0,b.n1,b.p13,b.p14,b.p16,b.p17,b.p9,b.r3,cut73,f0,gate.cross15,gate.crossFour68,gate.wr72,pp,r898,step]
      · by_cases h512x:512≤P
        · have fine71:=band.fine512 (by omega)
          linarith only[E256spread0Price,b.hz,b.n0,b.n1,b.n3,b.p13,b.p14,b.p16,b.p17,b.r3,cut73,fine71,gate.crossFour68,gate.short41b,(show (512:ℚ)≤P by exact_mod_cast h512x),tall]
        · have fine71:=band.fine256 (by omega)
          have eq71:P=256:=by unfold Levels53 at level;omega
          have r898:=prices ⟨2155148617,980705678,-1146334582,535847528,407549030,-943380558,-540253556,85017323,137126554,906063438,0,300000006000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,(by rw[eq71];exact joined71x898h256)⟩⟩
          norm_num[Line53.total,Line53.offset] at r898
          linarith only[E256spread0Price,b.n0,b.n1,b.p13,b.p14,b.p16,b.p17,b.p9,b.r3,cut73,fine71,gate.crossFour68,gate.short41b,pp,r898,tall]
    · have div73:P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at level;omega
      rcases div73 with ep|ep|ep|ep
      · have pval:(P:ℚ)=256:=by exact_mod_cast ep
        have exEPlus256x73:=prices ⟨23418515923334934294565847462400,0x127954e58b74e44344ca3427200,-0x205cf5e457570d12ce76c7be000,0x93493354ca49c5e5db17c61a08,0x6f9e7bcdf06ea2b0989e77d5f8,-0x102e7af22bab8689673b63df000,-0x944c1b03ed047e4e718b7c57f8,0x1191937b08467fa0e1cff1c69b4,0x24632ec8d0a4a08089f87a2235,-0x1046b8ebfb2708012c79600,0,-0x13d9545d86ac93907057d1b7f20,0xde3b14584ce23f691adc0104,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl,ep];exact ⟨by decide,by decide,EPlus256x73⟩⟩
        norm_num[Line53.total,Line53.offset] at exEPlus256x73
        linarith only[b.n0,b.n1,b.p10,b.p11,b.p13,b.p14,b.p15,b.p16,b.p17,b.p9,b.r2,cut73,exEPlus256x73,gate.crossPlus73,gate.wr72,mark1,p0,pval]
      · have pval:(P:ℚ)=512:=by exact_mod_cast ep
        have exEPlus512x73:=prices ⟨2074048618527553685310542645760,0x1a2d9cce86681a0b5a015b0a00,-0x2dee81c823272ea273b93c5600,0xd0dcae3705edb1c9746f63214,0x9e97600a134bc34a295a7f8ec,-0x16f740e41193975139dc9e2b00,-0xd1fd1eb16093eeec2ba64d7ec,0x32af1538dd995d610499fb6a18,0x339922ef50b39c06e3ca45383,-0x2ed47c3af8d8107a90b800,0,-0x63c2fc7c80c87964f9219864b0,0x9e089e70c7d06b795193902,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl,ep];exact ⟨by decide,by decide,EPlus512x73⟩⟩
        norm_num[Line53.total,Line53.offset] at exEPlus512x73
        linarith only[b.n0,b.n1,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.p9,b.r0,b.r2,cut73,exEPlus512x73,gate.crossPlus73,mark1,p0,pval]
      · have pval:(P:ℚ)=1024:=by exact_mod_cast ep
        have exEPlus1024x73:=prices ⟨952612279248647440946842887993360,0x15450f6858d059194a4f50201000,-0x2533de7737018465e7b7bc705800,0xaa1de2b4111f36ccd289ff77ff8,0x7f811105a6ecec626b33e40ac08,-0x1299ef3b9b80c232f3dbde382c00,-0xaa3313d17be65ac7d26b0289008,0x5840e23fe26ff52422373b3a5656,0x2a6799c92625d90e979fbd84126,-0x517019649380f1fc60533c00,0,-0xab8e55180cf0769f98454173ca06,0x3fbc81fbde56fb363d93328e1,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl,ep];exact ⟨by decide,by decide,EPlus1024x73⟩⟩
        norm_num[Line53.total,Line53.offset] at exEPlus1024x73
        linarith only[b.n0,b.n1,b.p10,b.p11,b.p15,b.p16,b.p8,b.p9,b.r0,band.mn,cut73,exEPlus1024x73,gate.crossPlus73,mark1,p0,pval]
      · have pval:(P:ℚ)=2048:=by exact_mod_cast ep
        linarith only[b.n0,b.n1,b.p10,b.p11,b.p15,b.p16,b.p17,b.p9,b.r0,band.mn,cut73,fine64,gate.crossPlus73,gate.wr72,mark1,p0,pval]
    · right
      linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.r0,b.r3,band.cc,gate.cross3,fine64,E256spread1Price,E256gap67]
end
section
theorem caseA64x60 (gate:StableGuard63 x z) (b:Plain53 x z) (ri:wall1RowI x) (le:lossE x)
  (w:Witness53 .a 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have cut73:=(band.cut64x73 rfl).1
  have triple73:=band.triple64x73 rfl
  have exAE73R1222H64:=prices ⟨603776,0,-1910496,496492,458756,-955248,-107284,0,287475,1251776,0,6022437082,-435758,137988,22697,0,22998⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact AE73R1222H64⟩
  norm_num[Line53.total,Line53.offset] at exAE73R1222H64
  have Join70A64u735w1:=prices ⟨43193467,94397333,-142556882,35639446,35639596,-71278441,-7553772,14147025,20905573,127658064,0,5000000000,-33966754,10034671,2220044,0,1672442⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact certJoin70A64u735w1⟩
  norm_num[Line53.total,Line53.offset] at Join70A64u735w1
  have Join70A64u735w2:=prices ⟨51536180,94734527,-143797368,39756202,32143083,-71898684,-11779729,0,11495864,70042072,0,5000000000,-29243568,5974807,2149175,1903317,995798⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact certJoin70A64u735w2⟩
  norm_num[Line53.total,Line53.offset] at Join70A64u735w2
  have mn:=band.mn
  norm_num at mn
  have p0:=prices ⟨206833299,109817879,-415363707,98924652,108757251,-163301451,-23695308,0,60918365,0,0,5000000000,-93111690,29205283,5060949,0,4867544⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteA64x0x60⟩
  norm_num[Line53.total,Line53.offset] at p0
  have p1:=prices ⟨1464960135,1261061203,-1478220514,513947569,716821815,-483655891,-203898931,-101437123,304706594,0,0,5000000000,-489571002,146259185,30980778,0,24376528⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteA64x1x60⟩
  norm_num[Line53.total,Line53.offset] at p1
  have c0:=prices ⟨775119238,287542544,-459250669,218250967,159723995,-377974362,-69291427,14229108,36960874,50,0,150000500,-141549677,21716055,11130582,14631780,3542137⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stableA64_0_63⟩
  norm_num[Line53.total,Line53.offset] at c0
  have c1:=prices ⟨100000360,350,-93793538,40303022,37277047,-30923129,-8115182,0,23612206,50,0,20000000500,-35357946,11347079,1754476,0,1891175⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stableA64_1_63⟩
  norm_num[Line53.total,Line53.offset] at c1
  have c2:=prices ⟨313513874,156757107,-245700146,61425261,61425411,-49899751,-11504097,0,37419610,50,0,20000000500,-58431447,17961421,3382006,0,2993565⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stableA64_2_63⟩
  norm_num[Line53.total,Line53.offset] at c2
  simp only[Fee53] at fee
  have caprange:=prices ⟨35266273,2633261,-30632811,7871164,7445842,-6243104,-1569501,0,4774206,50,0,5000000000,-7063509,2291615,333643,0,381933⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact capA64rangex65⟩
  norm_num[Line53.total,Line53.offset] at caprange
  have A64gapi0b068:=prices ⟨69400428,29696908,-38972872,7330552,24161883,-11020369,-10233386,-6120820,3328937,50,0,5000000000,-7057190,1597886,765644,0,266311⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact priceA64gapi0b0x68⟩
  norm_num[Line53.total,Line53.offset] at A64gapi0b068
  constructor
  · linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p17,mn,band.cap,band.cc,fee,gate.short41b,p0,c1]
  · linarith only[band.cap,b.p9,triple73,band.cc,b.p11,Join70A64u735w1,b.n0,fee,cut73,b.p15,gate.crossFour68,b.p10,b.p16,b.n1,b.p8,p0,b.r0]
  · linarith only[b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,mn,band.cap,band.cc,fee,gate.cross3,p0,p1,c1,A64gapi0b068]
  · linarith only[b.p8,Join70A64u735w1,b.p16,gate.short41b,c1,b.r0,cut73,gate.cross15,triple73,b.p9,b.p11,b.p10,band.cc,b.p15,b.p14,fee,caprange]
  · linarith only[b.n3,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,mn,band.cap,band.cc,fee,gate.cross3,p0,c2,caprange,A64gapi0b068]
  · linarith only[b.n3,b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,mn,band.cap,band.cc,fee,gate.cross3,p0,c2,A64gapi0b068]
  · linarith only[b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,mn,band.cap,band.cc,fee,gate.cross3,p0,p1,c1,A64gapi0b068]
  · linarith only[band.cap,fee,Join70A64u735w1,b.p10,triple73,b.p11,b.p9,gate.cross15,b.r0,b.p15,gate.wr72,b.p16,b.n0,cut73,exAE73R1222H64,b.p8,b.p14]
  · linarith only[b.n3,b.n0,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,band.xx,fee,gate.cross3,p0,c0,A64gapi0b068]
  · linarith only[b.n3,b.p11,b.p13,b.p16,b.p17,b.r0,b.r2,b.r3,mn,band.cap,band.cc,band.xx,fee,gate.short41b,gate.cross15,p0,c0,c1]
  · rcases band.price64 rfl with u70a|u70a|⟨_,_,u70a,u70b⟩
    ·linarith only[b.n3,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,gate.cross15,band.cap,band.cc,band.xx,fee,mn,Join70A64u735w1,Join70A64u735w2,u70a]
    ·linarith only[u70a,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p17,gate.short41b,gate.cross15,band.cap,band.cc,band.xx,fee,c0]
    ·linarith only[Join70A64u735w2,b.p9,gate.cross15,cut73,gate.cross13,b.p11,fee,b.p15,b.n0,b.p10,triple73,Join70A64u735w1,gate.short41b,b.p8,band.cc,band.xx,b.p17,b.n3]
  · left
    linarith only[b.n3,b.n0,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,band.xx,fee,gate.cross3,p0,c0,A64gapi0b068]
end
section
theorem caseE64x60 (gate:StableGuard63 x z) (b:Plain53 x z) (ri:wall1RowIII x) (le:lossEven72 x)
  (w:Witness53 .even 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
  simp only[wall1RowIII,lossEven72,qDegree,uDegree,yDegree] at ri le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have Join70E64u773:=prices ⟨22415780,6206914,-25238053,7206393,5413234,-12619027,-7198870,892993,1778479,10823149,0,5000000000,206,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,certJoin70E64u773⟩⟩
  norm_num[Line53.total,Line53.offset] at Join70E64u773
  have Join70E64u774:=prices ⟨146106668,48041644,-94501058,28304688,18946441,-21592948,-26906982,-1622633,6563435,15565055,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,certJoin70E64u774⟩⟩
  norm_num[Line53.total,Line53.offset] at Join70E64u774
  have Join70E64u776cv:=prices ⟨150000450,73684039,-115214938,51971588,34700569,-11021748,-49342681,-3122418,12013805,50,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,certJoin70E64u776cv⟩⟩
  norm_num[Line53.total,Line53.offset] at Join70E64u776cv
  have Join70E64u784hi:=prices ⟨150000450,150000350,-149999900,74650387,57439716,-132089502,-75349813,8955224,17770572,50,0,5000000000,559751,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,certJoin70E64u784hi⟩⟩
  norm_num[Line53.total,Line53.offset] at Join70E64u784hi
  have mark0:=prices ⟨32402856,16200099,-25212982,7176745,5430346,-1874773,-7284340,1178919,1961709,50,0,5000000000,370,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,stE64high0x64⟩⟩
  norm_num[Line53.total,Line53.offset] at mark0
  have mn:=band.mn
  norm_num at mn
  have p0:=prices ⟨483223508,166051726,-462289094,139969942,103175996,-108719589,-138795598,19867225,33361410,0,0,5000000000,767165,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,siteE64x0x60⟩⟩
  norm_num[Line53.total,Line53.offset] at p0
  have p1:=prices ⟨1005517523,676406247,-717060416,356120739,240905212,-95763555,-339661358,-22444583,82296805,0,0,5000000000,20,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,siteE64x1x60⟩⟩
  norm_num[Line53.total,Line53.offset] at p1
  have c0:=prices ⟨113790800,6885905,-101354266,47186337,35590650,-82776387,-47007739,7974662,10863401,71238824,0,150000500,251137,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,stableE64_0_63⟩⟩
  norm_num[Line53.total,Line53.offset] at c0
  have c1:=prices ⟨2353081449,1076425475,-1210371682,564016062,424499012,-988514474,-567149259,95233252,145784044,540642560,0,150000500,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,stableE64_1_63⟩⟩
  norm_num[Line53.total,Line53.offset] at c1
  have capspread:=prices ⟨500000450,425886913,-499999900,209661696,157816877,-115074121,-210776955,7301185,54075937,50,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,capE64spreadx65⟩⟩
  norm_num[Line53.total,Line53.offset] at capspread
  have E64denPrice:=prices ⟨167421866,83703824,-82177633,44207726,32196067,-10743134,-43795930,-1820428,11188665,50,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,peakE64denx66⟩⟩
  norm_num[Line53.total,Line53.offset] at E64denPrice
  have E64gapPrice:=prices ⟨162612507,76298920,-84725426,39501868,28960655,-9697482,-39264488,-1566833,10067052,50,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,peakE64gapx66⟩⟩
  norm_num[Line53.total,Line53.offset] at E64gapPrice
  have E64rangePrice:=prices ⟨35060363,2529007,-30540468,8704920,6565914,-15270234,-8671810,1053123,2033175,13132240,0,5000000000,26858,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,planE64rangex66⟩⟩
  norm_num[Line53.total,Line53.offset] at E64rangePrice
  have E64areai0b068:=prices ⟨1008817,350,-1793259,484840,412390,3466807,-523727,370137,150826,50,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,priceE64areai0b0x68⟩⟩
  norm_num[Line53.total,Line53.offset] at E64areai0b068
  have r1045:=prices ⟨61962718944,19614952401,-29606339524,8499291166,6303900596,-6118975281,-8562011526,2258112930,2230349347,10,0,-3387169375,60333975,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,joined71x1045h64⟩⟩
  norm_num[Line53.total,Line53.offset] at r1045
  have cut73:=(band.cut64x73 rfl).1
  have triple73:=band.triple64x73 rfl
  constructor
  · linarith only[b.n3,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,gate.cross3,gate.cross15,c0,capspread]
  · linarith only[b.n3,b.n0,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,gate.short41b,gate.cross15,mark0,p0]
  · linarith only[E64denPrice,Join70E64u776cv,b.n3,b.p11,b.p13,b.p14,b.p16,b.p17,b.p9,b.r0,b.r2,band.cc,cut73,gate.crossEven73,p1,triple73]
  · linarith only[b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,gate.short41b,gate.cross15,band.cap,band.cc,Join70E64u773,Join70E64u784hi,mn,c0,E64areai0b068]
  · linarith only[b.n3,b.n0,b.n1,b.p11,b.p13,b.p16,b.p17,b.r0,b.r1,b.r2,gate.cross3,gate.crossFour68,band.cap,band.cc,mn,Join70E64u774,Join70E64u784hi]
  · linarith only[E64gapPrice,Join70E64u776cv,b.n0,b.n3,b.p11,b.p13,b.p16,b.p17,b.p9,b.r0,b.r2,b.s,band.cc,cut73,gate.crossEven73,triple73]
  · linarith only[E64denPrice,Join70E64u776cv,b.n0,b.n3,b.p11,b.p13,b.p16,b.p17,b.r0,b.r1,b.r2,band.cap,band.cc,cut73,gate.crossEven73,triple73]
  · linarith only[b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.r0,b.r3,mn,band.cap,band.cc,gate.short41b,gate.cross15,p0,c0,E64rangePrice]
  · linarith only[gate.crossFour68,b.n0,b.n3,b.p9,b.p13,b.p14,b.p16,b.p17,b.r3,band.cap,band.cc,Join70E64u773,mark0,c1,capspread]
  · rcases band.price64 rfl with h0|h0|⟨h0,_⟩
    ·linarith only[Join70E64u773,b.n1,b.n3,b.p13,b.p14,b.p16,b.p17,b.p9,b.r3,band.cc,gate.crossFour68,gate.short41b,h0,mark0,triple73]
    ·linarith only[Join70E64u773,b.n0,b.n3,b.p13,b.p14,b.p16,b.p17,b.r3,band.cc,c1,capspread,gate.crossFour68,gate.short41b,h0,triple73]
    ·linarith only[Join70E64u773,b.n1,b.n3,b.p13,b.p14,b.p16,b.p17,b.p9,b.r3,band.cc,c1,gate.cross15,gate.short41b,h0,mark0]
  · linarith only[gate.wr72,gate.cross15,b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,band.cap,band.cc,Join70E64u784hi,mn,r1045]
  · apply or_iff_not_imp_left.mpr
    intro leftFail69
    push Not at leftFail69
    have fin72x0:=prices ⟨43166142909,15793429186,-21165737236,7905994172,5950377656,-9982261912,-7887432214,0,1918493000,1498204654,0,50000000200,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,jpayE64x1215⟩⟩
    norm_num[Line53.total,Line53.offset] at fin72x0
    linarith only[gate.cross3,b.n1,b.p9,b.p13,b.p14,b.p16,b.p17,b.r3,band.cap,band.cc,Join70E64u774,capspread,E64gapPrice,leftFail69,fin72x0]
end
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 1950000
set_option maxRecDepth 6400
private theorem levels60 {P:ℤ} (lp:Levels53 P):P=32∨P=64∨128≤P:=by
 unfold Levels53 at lp
 omega
theorem stationaryCases60 {x:ℕ→ℚ} {z back:ℚ} (base:Core48 x z) (gate:StableGuard63 x z)
 (pr:StrongSp73 x z 0 0 back 0):Fits60 x z:=by
 have b:=base.plain53
 rcases or_comm.mp pr with ⟨ri,le,w|w⟩|pr
 ·obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  by_cases hy:31000≤x 15-2*x 19
  ·exact Tight71.relax (passF267 gate b ri le band fee prices hy band.cap) b.n3
  have cap:320*joint≤2097152+133*(x 15-2*x 19):=((band.joint16 rfl).resolve_left hy).1
  rcases le_total (x 15-2*x 19) 11200 with h|h
  ·exact Tight71.relax (passF067 gate b ri le band fee prices h band.cap) b.n3
  exact Tight71.relax (passF167 gate b ri le band fee prices h (le_of_not_ge hy) cap) b.n3
 ·obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  by_cases hy:31000≤x 15-2*x 19
  ·exact Tight71.relax (passP267 gate b ri le band fee prices hy band.cap) b.n3
  have cap:320*joint≤2097152+133*(x 15-2*x 19):=((band.joint16 rfl).resolve_left hy).1
  rcases le_total (x 15-2*x 19) 11200 with h|h
  ·exact Tight71.relax (passP067 gate b ri le band fee prices h band.cap) b.n3
  exact Tight71.relax (passP167 gate b ri le band fee prices h (lt_of_not_ge hy) cap) b.n3
 rcases pr with ⟨ri,le,early|⟨m,P,ne,lev,safe73,pair65,w,wb73⟩⟩|⟨ri,le,P,lev,_,w⟩
 ·exact early60 gate b ri le early
 ·cases m with
  | g =>
   rcases levels60 lev with rfl|rfl|hp
   ·exact caseG32x60 gate b ri le (pair65 rfl).2
   ·exact caseG64x60 gate b ri le w
   exact caseG128x60 hp lev gate b ri le (pair65 rfl).2
  | f =>
   rcases levels60 lev with rfl|rfl|hp
   ·exact caseF32x60 gate b ri le w
   ·exact caseF64x60 gate b ri le w
   exact caseF128x60 hp lev gate b ri le (safe73 rfl) (wb73 (by decide))
  | p =>
   rcases levels60 lev with rfl|rfl|hp
   ·exact caseP32x60 gate b ri le w
   ·exact caseP64x60 gate b ri le w
   exact caseP128x60 hp lev gate b ri le w
  | a =>
   rcases levels60 lev with rfl|rfl|hp
   ·exact caseA32x60 gate b ri le w
   ·exact caseA64x60 gate b ri le w
   exact caseA128x60 hp lev gate b ri le w
  | even => exact (ne rfl).elim
 rcases levels60 lev with rfl|rfl|hp
 ·exact caseE32x60 gate b ri le w
 ·exact caseE64x60 gate b ri le w
 exact caseE128x60 hp lev gate b ri le w
