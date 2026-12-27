import ProximityPrize.SubmissionBinaryLower.JoinRanges70
import ProximityPrize.SubmissionBinaryLower.LiftJetPrice73
import ProximityPrize.SubmissionBinaryLower.SharedBill73
import ProximityPrize.SubmissionBinaryLower.DBillShift73
import ProximityPrize.SubmissionBinaryLower.MBillShift73
import ProximityPrize.SubmissionBinaryLower.PackG73Lower
import ProximityPrize.SubmissionBinaryLower.PackG73Upper
import ProximityPrize.SubmissionBinaryLower.PackG73Aux
import ProximityPrize.SubmissionBinaryLower.JoinPayG128x72
import ProximityPrize.SubmissionBinaryLower.BranchG128Cert0x66
import ProximityPrize.SubmissionBinaryLower.ScoreSiteG128x60
import ProximityPrize.SubmissionBinaryLower.StationaryG64Bound64
import ProximityPrize.SubmissionBinaryLower.SpRateF73
import ProximityPrize.SubmissionBinaryLower.CapsBilling65
import ProximityPrize.SubmissionBinaryLower.RationalRows
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
private abbrev _a:=@ProximityPrize.SubmissionBinaryLower.RationalRows.reject
section
open ProximityPrize.SubmissionBinaryLower.FQ.S
private def d:=a (k 524288) v5
private def e:=s v3 (m 2 v4)
private def f:=a (a (a (a (a (a (m 27444720445 v0) (m 8722361722 v1)) (n (m 13484026484 v2))) (m 2997079796 v8)) (m 3744950946 (s (a v7 v3) v4))) (n (m 6742014742 e))) (n (m 1794504737 (s d v6)))
private def g:=s (a v7 v3) v4
private def i:=a (a (a (a (a (a (m 251506889 v0) (m 109817879 v1)) (n (m 415363707 v2))) (m 91490545 v8)) (m 116191358 g)) (n (m 188305586 e))) (n (m 57079708 (s d v6)))
private def l:=a (m 21 (a (m 8 v5) (s e (m 4 v5)))) (m 12 (s (s (a (m 8 v5) (m 2 v10)) (m 4 g)) (m 4 v6)))
private def o:=a (a (a (a (a (a (m 31204381 v0) (m 15602316 v1)) (n (m 24569925 v2))) (m 5404605 v8)) (m 6880958 g)) (n (m 12284962 e))) (n (m 3327712 (s d v6)))
private def q:=a (a (a (a (a (a (m 21875003000 v0) (m 5937503000 v1)) (n (m 24999997000 v2))) (m 5541254825 v8)) (m 6958745575 g)) (n (m 12500000000 e))) (n (m 3429088624 (s d v6)))
private def r:=a (a (a (a (a (a (m 32703153 v0) (m 1351701 v1)) (n (m 29139949 v2))) (m 6547841 v8)) (m 8022734 g)) (n (m 5139069 e))) (n (m 3999576 (s d v6)))
private def t:=a (a (a (a (a (a (m 31351801 v0) (m 15676026 v1)) (n (m 24569925 v2))) (m 5365409 v8)) (m 6920154 g)) (n (m 12284962 e))) (n (m 3297484 (s d v6)))
private def A:=a (a (a (a (a (a (a (m 73296875 v0) (m 31644963 v1)) (n (m 40885418 v2))) (m 9973636 v8)) (m 23064221 g)) (n (m 11448876 e))) (n (m 11202962 (s d v6)))) (n (m 5930454 (s v11 v12)))
private def B:=a (m 21 (a (m 8 v5) (s e (m 4 v5)))) (m 12 z0)
private def D:=a (a (a (a (a (a (m 31351801 v0) (m 15676026 v1)) (n (m 24569925 v2))) (m 5369850 v8)) (m 6915713 g)) (n (m 4480624 e))) (n (m 3340829 (s d v6)))
private def I:=a (a (a (a (a (a (m 230101321856 v0) (m 34793383680 v1)) (n (m 916998956544 v2))) (m 224381111684 v8)) (m 234118366588 g)) (n (m 458499478272 e))) (n (m 5720210172 (s d v6)))
private def J:=a (a (a (a (a (a (m 264894705536 v0) (m 34793383680 v1)) (n (m 916998956544 v2))) (m 224381111684 v8)) (m 234118366588 g)) (n (m 458499478272 e))) (n (m 5720210172 (s d v6)))
private def M:=a (a (a (a (a (a (m 27444720445 v0) (m 8722361722 v1)) (n (m 13484026484 v2))) (m 2981182562 v8)) (m 3760848180 g)) (n (m 6742014742 e))) (n (m 1831803643 (s d v6)))
private def N:=a (a (a (a (a (a (m 29184 v0) (m 29184 v1)) (n (m 78720 v2))) (m 18816 v8)) (m 20544 g)) (n (m 39360 e))) (n (m 10368 (s d v6)))
private def U:=a (a (a (a (a (a (m 7424 v0) (m 7424 v1)) (n (m 20480 v2))) (m 4676 v8)) (m 5564 g)) (n (m 10240 e))) (n (m 2748 (s d v6)))
private def V:=s (s (a (m 8 v5) (m 2 v10)) (m 4 g)) (m 4 v6)
private def W:=a (a (a (a (a (m 96128 v0) (n (m 261760 v2))) (m 59208 v8)) (m 71672 g)) (n (m 130880 e))) (n (m 36920 (s d v6)))
private def b0:=a (a (a (a (a (a (m 773120 v0) (m 773120 v1)) (n (m 2154496 v2))) (m 479792 v8)) (m 597456 g)) (n (m 1077248 e))) (n (m 293328 (s d v6)))
private def b1:=a (a (a (a (a (a (m 31203934204 v0) (m 15601968602 v1)) (n (m 24570021570 v2))) (m 5381490481 v8)) (m 6903537804 g)) (n (m 12285012285 e))) (n (m 3338924790 (s d v6)))
private def b2:=a (a (a (a (a (a (m 1042786304 v0) (m 1042786304 v1)) (n (m 2930854912 v2))) (m 645485036 v8)) (m 819942420 g)) (n (m 1465427456 e))) (n (m 397301268 (s d v6)))
private def b3:=a (a (a (a (a (a (m 118392192 v0) (m 18188928 v1)) (n (m 291022848 v2))) (m 65975904 v8)) (m 79535520 g)) (n (m 145511424 e))) (n (m 52416288 (s d v6)))
private def b4:=a (a (a (a (a (a (m 31351801 v0) (m 15676026 v1)) (n (m 24569925 v2))) (m 5401753 v8)) (m 6883809 g)) (n (m 12284962 e))) (n (m 3330223 (s d v6)))
private def b5:=s e (m 4 v5)
private def b6:=m 20 v5
private def b7:=n (m 1987180700 d)
private def b8:=a (a (a (a (a (a (m 27444720445 v0) (m 8722361722 v1)) (n (m 13484026484 v2))) (m 3006147007 v8)) (m 3735883735 g)) (n (m 6742014742 e))) (n (m 1820156420 (s d v6)))
private def b9:=s (a (k 899376) (m 194 e)) (m 68 v5)
private def ba:=m 100 v5
private def bb:=a (a (s (a (a (m 2 v10) (m 4 g)) v6) (m 5 d)) (m 4 v5)) (m 10 (a v0 v1))
private def bc:=a (a (a (a (a (a (a (a (a (a (m 30080 v0) (m 30080 v1)) (n (m 73216 v2))) (m 17248 v8)) (m 19360 g)) (n (m 36608 e))) (n (m 12832 (s d v6)))) (m 2537 v23)) (m 43136 v22)) (n (m 8055 d))) (m 958 v21)
private def bd:=a (a (a (a (a (m 1871996560201537536 v0) (n (m 5251474460037371904 v2))) (m 1157787829683142320 v8)) (m 1467949400335543632 g)) (n (m 2625737230018685952 e))) (n (m 714208730518395216 (s d v6)))
private def be:=a (a (a (a (a (a (a (m 196263349 v0) (m 158633468 v1)) (n (m 217422020 v2))) (m 64174731 v8)) (m 95256771 g)) (n (m 124383815 e))) (n (m 48171377 (s d v6)))) (n (m 17523824 (s v11 v12)))
private def bf:=a (a (a (a (a (m 107527772848230400 v0) (n (m 301280646565324800 v2))) (m 66558962283745800 v8)) (m 84081360998916600 g)) (n (m 150640323282662400 e))) (n (m 40968810564484600 (s d v6)))
private def bg:=n (m 262367291019 d)
private def bh:=n (m 59936693 d)
private def bi:=a (a (a (a (a (a (a (m 177263177 v0) (m 177263177 v1)) (n (m 432076910 v2))) (m 102297408 v8)) (m 113741047 g)) (n (m 216038455 e))) (n (m 74965769 (s d v6)))) (m 13854308 v19)
private def bj:=a (a (a (a (a (a (m 149575262208 v0) (m 149575262208 v1)) (n (m 419873515520 v2))) (m 92387985840 v8)) (m 117548771920 g)) (n (m 209936757760 e))) (n (m 57187276368 (s d v6)))
private def bk:=a (a (a (a (a (a (m 21293781504 v0) (m 3481619456 v1)) (n (m 55705911296 v2))) (m 14748901168 v8)) (m 13104054480 g)) (n (m 25078588928 e))) (n (m 3770513616 (s d v6)))
private def bl:=m 21 (a (m 8 v5) (s b5 v20))
private def bm:=n (m 3652927 d)
private def bn:=a (a (a (a (a (a (m 7770415360 v0) (m 7770415360 v1)) (n (m 23798785920 v2))) (m 6210230580 v8)) (m 5689162380 g)) (n (m 11899392960 e))) (n (m 1560184780 (s d v6)))
private def bo:=n (m 3669129847 d)
private def bp:=a (a (a (a (a (a (m 1731899392 v0) (m 300099584 v1)) (n (m 4801593344 v2))) (m 1074685472 v8)) (m 1326111200 g)) (n (m 2400796672 e))) (n (m 657213920 (s d v6)))
private def bq:=a (a (a (a (a (a (m 1003615034 v0) (m 401807687 v1)) (n (m 564456898 v2))) (m 206027533 v8)) (m 260852255 g)) (n (m 466879188 e))) (n (m 124362507 (s d v6)))
private def br:=a (a (a (a (a (a (m 577280 v0) (m 577280 v1)) (n (m 1786880 v2))) (m 461260 v8)) (m 432180 g)) (n (m 893440 e))) (n (m 116020 (s d v6)))
private def bs:=a (a (a (a (a (a (m 618240 v0) (m 618240 v1)) (n (m 1851520 v2))) (m 490580 v8)) (m 435180 g)) (n (m 925760 e))) (n (m 127660 (s d v6)))
private def bt:=a (a (a (a (a (a (m 463296 v0) (m 463296 v1)) (n (m 1131904 v2))) (m 270176 v8)) (m 295776 g)) (n (m 565952 e))) (n (m 193120 (s d v6)))
private def bu:=a (a (a (a (a (a (m 192256 v0) (m 192256 v1)) (n (m 538624 v2))) (m 119084 v8)) (m 150228 g)) (n (m 269312 e))) (n (m 73172 (s d v6)))
private def bv:=n (m 4204193 d)
private def bw:=m 2 v21
private def bx:=m 4 v22
private def bz:=n (m 3590669 d)
private def bA:=a (a (a (a (a b8 (m 99685925 v19)) (m 5143361072 v20)) (n (m 1993128635 d))) ba) (n (m 180754846 v21))
private def bB:=a (a (a (a f (m 77465158 v21)) (m 5000 v22)) b7) ba
private def bC:=a (a (a (a f (m 77465158 v20)) (m 5000 v21)) b7) ba
private def bD:=a (m 36 v5) (m 5 b5)
private def bE:=m 4 v21
private def bF:=m 2 v20
private def bG:=m 2 v19
private def bH:=m 4 v23
private def bI:=m 137584622 v23
private def bJ:=a (a (a (a (m 4 (s v11 v12)) (m 6 e)) (m 8 v6)) (m 8 (a v0 v1))) (m 12 (a (a v13 v0) v1))
private def bK:=a (a (a (a (a A (m 705127 v21)) (m 50 v20)) (n (m 7159767 d))) b6) (n (m 899566 v19))
private def bL:=a (a (a (a (a D (m 188332 v21)) (m 50 v20)) (n (m 3594473 d))) b6) (n (m 328055 v19))
private def bM:=a (m 4 v5) e
private def bN:=a f (m 77465158 v22)
private def bO:=m 2 v22
private def bP:=a (a (a (a (a r (m 225362 v20)) (m 50 v21)) bv) (m 21 v5)) (n (m 392457 v19))
private def bQ:=a i (m 3264103 v20)
private def bR:=n (m 180212364 v21)
private def bS:=n (m 180212364 v19)
private def bT:=n (m 2025762747 d)
private def bU:=a (a (a (a (a t (m 150898 v21)) (m 50 v20)) bz) b6) (n (m 327308 v19))
private def bV:=n (m 37822 d)
private def bW:=n (m 12162 d)
private def bX:=m 42 v19
private def bY:=n (m 350285 v19)
private def bZ:=m 4336621127 v22
private def ca:=a (a (m 28 v5) (m 5 b5)) (m 2 V)
private def cb:=m 4 v20
private def cd:=m 10 v5
private def ce:=m 12 z0
private def cf:=n (m 37222950146 v19)
private def cg:=n (m 37222950146 v21)
private def ch:=a (m 8 v5) e
private def ci:=n (m 3112 d)
private def cj:=a i (m 3264103 v19)
private def ck:=n (m 345992010 v19)
private def cl:=n (m 180212364 v22)
private def cm:=n (m 180212364 v23)
private def cn:=m 42 v20
private def co:=n (m 321098 d)
private def cp:=m 50 v23
private def cq:=m 21 (a (m 8 v5) (s b5 v22))
private def cs:=m 2 v23
private def ct:=m 21 (a (m 8 v5) (s b5 v21))
private def cu:=n (m 3639736110 d)
private def cv:=a (a (a (a r (m 225362 v20)) (m 50 v19)) bv) (m 21 v5)
private def cw:=a (a (a (a o (m 225234 v22)) (m 16163223 v21)) bm) b6
private def cx:=a (a (a (a o (m 225234 v21)) (m 16163223 v22)) bm) b6
private def cy:=m 9358548 v19
private def cz:=n (m 436678088 d)
private def cA:=a (a (a (a f (m 77465158 v24)) (m 5000 v23)) b7) ba
private def cB:=a (a (a (a f (m 77465158 v20)) (m 5000 v19)) b7) ba
private def cC:=m 4 v19
private def cD:=m 2 v24
private def cE:=m 42 v21
private def cF:=n (m 350285 v21)
private def cG:=m 250204 v22
private def cH:=m 291833 v22
private def cI:=n (m 29729969 d)
private def cJ:=m 113197927 v22
private def cK:=n (m 3648014 d)
private def cL:=n (m 7159767 d)
private def cM:=n (m 3594473 d)
private def cN:=m 136486545 v22
private def cO:=m 137584622 v24
private def _I:=L z0 v2
private def _d:=L v11 v13
private def _e:=L (a v17 (k 2)) v13
private def _c:=L (a (a v10 v14) (k 5)) (m 2 v13)
private def _f:=L (a (a (m 2 v7) v3) z1) (a v11 v17)
private def _m:=E v15 (a (s (a (a (m 2 v3) (m 2 v16)) v7) v9) (m 2 v6))
private def _F:=L (a (a (a v11 e) (m 4 (s (a v10 v6) d))) (k 2097176)) (m 9 v13)
private def _n:=L (a (a (k 52) (m 8 v15)) (m 16 v7)) (a (a (a (m 17 v13) (m 7 v11)) (m 4 v14)) (m 16 v16))
private def _G:=L (a (m 1000 v13) (m 1278 (a (m 2 v0) v1))) (a (k 315050000) (m 1210 v2))
private def q1:=L v19 e
private def _E:=L cb bM
private def qB:=L bE B
private def q3:=L (m 128 v19) d
private def _6:=L (k 128) v22
private def _l:=L (a (m 4 v5) (m 2 (k 128))) e
private def jZ:=L z0 (a (a (a (a (a bQ (m 113197927 v19)) bh) b6) (n (m 5566440 v22))) (m 4250860 v21))
private def f2:=L z0 (a (a (a (a (a (a (a (a (a (a (a (a (m 10000450 v0) (m 350 v1)) (n (m 9438278 v2))) (m 3510745 v8)) (m 4290117 g)) (n (m 2742769 e))) (n (m 2150216 (s d v6)))) (m 121076 v20)) (m 50 v19)) (n (m 2239049 d))) b6) (n (m 210649 v22))) (m 155691 v21))
private def f5:=T (k 19000) (a v0 v1)
private def _k:=E (u v5 2) (s v9 v4)
private def _b:=E (u v8 2) v10
private def _h:=L z0 v0
private def _g:=L z0 v14
private def _z:=L (a (m 1000 v13) (m 1266 (a (m 2 v0) v1))) (a (k 315435000) (m 1186 v2))
private def _N:=L (k 128) v23
private def fo:=L z0 (a (a (a (a (a bQ cJ) bh) b6) (n (m 5566440 v23))) (m 4250860 v21))
private def fv:=L z0 (a (a (a (a (a (a (a (a (a (a (a (a (m 31203934204 v0) (m 15601968602 v1)) (n (m 24570021570 v2))) (m 5432177391 v8)) (m 6852850894 g)) (n (m 4430800756 e))) (n (m 3337834626 (s d v6)))) (m 300611302 v20)) (m 16715818041 v22)) (n (m 3691263584 d))) ba) (n (m 363242458 v23))) (m 248699972 v21))
private def qM:=L v22 (k 550)
private def _C:=T (k 20400) v2
private def _r:=L (k 128) v19
private def _j:=L (a (m 1000 v13) (m 1275 (a (m 2 v0) v1))) (a (k 315140000) (m 1200 v2))
private def _M:=L (a bF bG) e
private def _i:=L z0 v1
private def qa:=L e (k 6144)
private def qb:=L (a bw (k 1370)) e
private def qP:=L (a bx bX) B
private def o0:=L z0 (a (a (a (a (a bu (m 6590 v20)) (m 538624 v21)) (n (m 80920 d))) (n (m 7963 v19))) (m 5452 v22))
private def _H:=L cC bM
private def qn:=L cb B
private def _t:=L (k 128) v21
private def g4:=L z0 (a (a (a (a (a cj cJ) bh) b6) (n (m 5566440 v21))) (m 4250860 v20))
private def gb:=L z0 (a (a (a (a (a (a b4 (m 223327 v19)) (m 15692015 v22)) cK) b6) (n (m 348395 v21))) (m 250498 v20))
private def q6:=L (k 6400) e
private def gk:=L (a bO (k 2000)) e
private def _D:=L (m 128 v21) d
private def qS:=L z0 (a (a (a (a (a cj (m 113197927 v21)) bh) b6) (n (m 5566440 v22))) (m 4250860 v20))
private def gn:=L z0 (a (a (a (a (a (a t (m 150898 v19)) (m 50 v21)) bz) b6) (n (m 327308 v22))) (m 253499 v20))
private def _O:=L (k 8192) e
private def _J:=L (a bG bF) e
private def t5:=L v21 z1
private def _s:=L v4 v9
private def _P:=L (a (m 4 v5) bF) e
private def qy:=L (k 256) v20
private def jv:=L v22 z0
private def jw:=L (a bH cn) B
private def t6:=L z0 (a (a (a (a (a (a b0 (m 24290 v19)) (m 2154496 v21)) co) (n (m 30422 v20))) (m 1349 v22)) (m 21707 v23))
private def go:=L (a bG (k 510)) e
private def _0:=L cb ch
private def t7:=L (k 256) v21
private def qT:=L (a d (m 2 e)) (a (a (a (a v8 g) v6) (m 2 v2)) (m 2 (a v0 v1)))
private def _1:=L (a (m 4 v5) bw) e
private def qc:=L (a bO bw) e
private def t8:=L (a bH cE) B
private def t9:=L z0 (a (a (a (a (a (a (a (a (a (a (a (a (m 1546240 v0) (m 1546240 v1)) (n (m 4328448 v2))) (m 953496 v8)) (m 1210728 g)) (n (m 2164224 e))) (n (m 592744 (s d v6)))) (m 49390 v22)) (m 2782208 v19)) (n (m 641274 d))) (n (m 60996 v21))) (m 1207 v20)) (m 43741 v23))
private def gp:=E v22 (k 256)
private def jx:=L (m 256 v21) d
private def gq:=L z0 (a (a (a (a (a (a b1 (m 230528927 v19)) (m 8084015582 v21)) cu) (m 16012 v5)) (n (m 350090408 v22))) (m 248820053 v20))
private def qU:=L (k 5120) e
private def jy:=L (a (m 4 v5) bO) e
private def ta:=L z0 (a (a (a (a (a b2 (m 28936558 v19)) (m 1872544768 v20)) cz) (n (m 42053003 v21))) (m 29829564 v22))
private def jz:=L (a bF (k 1016)) e
private def _3:=L (a bx cE) B
private def _K:=L (a bG bw) e
private def tb:=L (k 512) v21
private def gr:=L (a bG (k 1016)) e
private def qo:=L (a cb cE) B
private def jA:=E v21 (k 1024)
private def tc:=L z0 (a (a (a (a (a (a o (m 225234 v22)) (m 16163223 v19)) bm) b6) cF) (m 250204 v20))
private def td:=L (m 512 v19) d
private def qz:=L (a cC cn) B
private def qp:=L (a bw (k 1016)) e
private def gs:=E v20 (k 2048)
private def te:=L z0 (a (a cw (n (m 350285 v20))) (m 250204 v19))
private def qg:=L (a bO bF) e
private def _U:=L v20 e
private def _4:=L bE bM
private def _A:=L bx ch
private def qV:=L bH B
private def _Q:=T (s (s (a (a (m 1000000 v13) (m 2244772 v0)) (m 1122289 v1)) (m 1101832 v2)) (m 109671 v12)) (k 281528000000)
private def qW:=L z0 (a (a (a (a (a (a i (m 3264103 v21)) (m 113197927 v20)) bh) b6) (n (m 5566440 v19))) (m 4250860 v23))
private def qq:=L z0 (a (a (a (a (a (a be (m 5972812 v21)) (n (m 40575716 d))) b6) (n (m 4482362 v19))) (m 1854358 v22)) (m 1963151 v23))
private def qr:=L z0 (a bK (m 395728 v23))
private def gt:=T v12 (k 197800)
private def gu:=L cC B
private def _w:=L (k 128) v20
private def qX:=L z0 (a (a cx (n (m 350285 v20))) (m 250204 v19))
private def jB:=L z0 (a (a (a (a (a (a q (m 50000000000 v21)) (m 16411862820 v22)) bo) cd) (n (m 345992010 v20))) (m 253906890 v19))
private def gv:=L v22 z1
private def qY:=E v5 z0
private def qZ:=L v21 z0
private def gw:=E e (k 256)
private def _R:=T (k 23300) (a (a v0 v1) v2)
private def jC:=L v22 (k 128)
private def jD:=E e (k 512)
private def jE:=L z0 (a (a (a (a (a (a o (m 225234 v19)) (m 16163223 v22)) bm) b6) cF) (m 250204 v20))
private def jF:=L z0 (a (a (a (a (a (a q (m 242732653 v19)) (m 16411862820 v22)) bo) cd) (n (m 345992010 v21))) (m 253906890 v20))
private def jG:=L e (k 2048)
private def jH:=L (a bO (k 400)) e
private def qA:=L (a bF (k 1370)) e
private def gx:=L z0 (a (a (a (a (a (a q (m 242732653 v22)) (m 16411862820 v20)) bo) cd) ck) (m 253906890 v21))
private def _V:=L (a bO bG) e
private def q2:=L (m 128 v22) d
private def jI:=L z0 (a (a (a (a (a (a (a r (m 225362 v19)) (m 50 v22)) bv) (m 21 v5)) (n (m 392457 v23))) (m 2639 v20)) (m 291833 v21))
private def jJ:=L z0 (a (a (a (a (a cj cJ) bh) b6) (n (m 5566440 v23))) (m 4250860 v21))
private def jK:=L (k 7936) e
private def _S:=L (a (m 4 v5) bG) e
private def jL:=L (a bw (k 896)) e
private def qh:=L (k 256) v19
private def jM:=L z0 (a (a (a (a (a (a q (m 242732653 v22)) (m 16411862820 v21)) bo) cd) ck) (m 253906890 v20))
private def jN:=L (k 4096) e
private def jO:=L z0 (a (a (a (a (a (a t (m 150898 v19)) (m 50 v20)) bz) b6) (n (m 327308 v21))) (m 253499 v22))
private def j0:=L z0 (a (a (a (a (a (a A (m 705127 v19)) (m 50 v20)) cL) b6) (n (m 899566 v21))) (m 395728 v22))
private def _L:=L bH ch
private def qs:=T (s (s (a (a (m 1000000 v13) (m 2277384 v0)) (m 1138549 v1)) (m 1095446 v2)) (m 99008 v12)) (k 284048318548)
private def gy:=L z0 (a (a (a (a (a (a q (m 242732653 v19)) (m 16411862820 v20)) bo) cd) (n (m 345992010 v21))) (m 253906890 v22))
private def gz:=L z0 (a (a bA (m 9426358 v23)) (m 137981797 v22))
private def _5:=T (a (k 1048577) v12) (a (m 4 v13) (m 5 (a v0 v1)))
private def j1:=L z0 (a (a (a (a (a (a be (m 5972812 v19)) (n (m 40575716 d))) b6) (n (m 4482362 v20))) (m 1854358 v21)) (m 1963151 v22))
private def jP:=L (m 256 v23) d
private def qi:=L (a bx cn) B
private def _T:=L bE ch
private def qt:=L v23 e
private def j2:=E v20 (k 256)
private def gA:=L z0 (a (a (a (a (a (a o (m 225234 v19)) (m 16163223 v23)) bm) b6) (n (m 350285 v20))) cG)
private def j3:=L z0 (a (a (a (a (a (a (a r (m 225362 v19)) cp) bv) (m 21 v5)) (n (m 392457 v20))) (m 2639 v21)) cH)
private def jQ:=L z0 (a (a (a (a (a (a (a r (m 225362 v19)) (m 50 v20)) bv) (m 21 v5)) (n (m 392457 v21))) (m 2639 v23)) cH)
private def qC:=E v21 (k 512)
private def jR:=L z0 (a (a (a (a (a (a D (m 188332 v19)) (m 50 v20)) cM) b6) (n (m 328055 v21))) (m 253589 v22))
private def jS:=L z0 (a (a (a (a (a (a t (m 150898 v20)) (m 50 v19)) bz) b6) (n (m 327308 v21))) (m 253499 v22))
private def gB:=L z0 (a (a (a cv (n (m 392457 v21))) (m 2639 v23)) cH)
private def gC:=L z0 (a (a (a (a (a (a D (m 188332 v20)) (m 50 v19)) cM) b6) (n (m 328055 v21))) (m 253589 v22))
private def jT:=L z0 (a (a (a (a (a (a A (m 705127 v20)) (m 50 v19)) cL) b6) (n (m 899566 v21))) (m 395728 v22))
private def j4:=L (a bF bw) e
private def jU:=E v21 (k 2048)
private def gD:=L z0 (a (a (a (a (a bQ (m 113197927 v19)) bh) b6) (n (m 5566440 v21))) (m 4250860 v22))
private def qD:=L bx B
private def jV:=L z0 (a bL (m 253589 v22))
private def jW:=L z0 (a bU (m 253499 v22))
private def jX:=L z0 (a bK (m 395728 v22))
private def jY:=T (a (k 104400) v12) (a v13 (a v0 v1))
private def qE:=L z0 (a (a (a (a (a (a (a r (m 225362 v21)) (m 50 v20)) bv) (m 21 v5)) (n (m 392457 v19))) (m 2639 v22)) (m 291833 v23))
private def f0:=L (a (m 3 v12) (k 18000)) (a (m 2 v13) (m 4 (a v0 v1)))
private def qF:=L (a cb bX) B
private def _7:=L (a bw bG) e
private def f1:=L z0 (a (a (a (a (a W (m 3632 v21)) (m 261760 v22)) bV) (n (m 3547 v19))) (m 2626 v20))
private def _B:=T (k 343800) (a v13 (m 3 (a v0 v1)))
private def q7:=L (a bG (k 1370)) e
private def gE:=L z0 (a (a (a (a (a (a o (m 225234 v20)) (m 16163223 v19)) bm) b6) cF) cG)
private def gF:=L z0 (a (a (a (a (a W (m 3632 v20)) (m 261760 v19)) bV) (n (m 3547 v21))) (m 2626 v22))
private def gG:=L z0 (a (a cx bY) (m 250204 v20))
private def gH:=L (m 512 v22) (a (k 28735) (m 176 e))
private def j5:=L (k 8448) e
private def gI:=L z0 (a (a (a (a (a W (m 3632 v19)) (m 261760 v20)) bV) (n (m 3547 v21))) (m 2626 v22))
private def q4:=L (m 128 v20) d
private def f3:=L z0 (a (a (a (a (a cj (m 113197927 v20)) bh) b6) (n (m 5566440 v21))) (m 4250860 v22))
private def f4:=L (a bF (m 10 v21)) bD
private def q8:=L bx bM
private def gJ:=L (a (m 4 v24) cE) B
private def gK:=L z0 (a (a (a (a (a (a (a (a bk (m 5534756257 v22)) (m 15037795328 v19)) (n (m 12010397648 d))) (m 2915577000 v5)) (n (m 724568288 v21))) (m 136729678 v23)) (m 156999218 v24)) (m 485929500 v20))
private def gL:=L z0 (a (a (a (a (a (a (a (a (a (a (m 192256 v0) (n (m 520704 v2))) (m 116764 v8)) (m 143588 g)) (n (m 260352 e))) (n (m 75492 (s d v6)))) (m 8688 v19)) (m 520704 v20)) (n (m 73362 d))) (n (m 6321 v21))) (m 5342 v22))
private def gM:=L v20 (k 550)
private def _8:=L (a bw bF) e
private def gN:=L z0 (a (a (a (a (a b3 (m 8885753 v21)) (m 97389952 v19)) cI) (m 3732075 v23)) (m 2061747 v22))
private def _2:=L cC ch
private def gO:=L z0 (a (a (a (a (a b3 (m 8885753 v22)) (m 97389952 v23)) cI) (m 3732075 v19)) (m 2061747 v20))
private def gP:=L (m 512 v23) (a (k 28735) (m 176 e))
private def gQ:=L z0 (a (a (a (a (a b3 (m 8885753 v20)) (m 97389952 v21)) cI) (m 3732075 v22)) (m 2061747 v23))
private def qG:=L (a bH bX) B
private def qH:=L v21 e
private def gR:=L z0 (a (a (a (a (a (a bp (m 44119437 v19)) (m 1548093440 v21)) (n (m 701898516 d))) (n (m 65159508 v20))) (m 2704682 v22)) (m 48127382 v23))
private def gS:=L z0 (a (a (a (a (a bf (m 2699205161424491 v19)) (m 74777351141520384 v20)) (n (m 44477084255235782 d))) (n (m 4328095883456650 v21))) (m 3025407376533900 v22))
private def f6:=L z0 (a (a (a (a (a (a o (m 225234 v19)) (m 16163223 v20)) bm) b6) cF) cG)
private def j6:=E v19 (k 1024)
private def j7:=L (a bE bX) B
private def f7:=L (m 512 v22) d
private def gT:=L z0 (a (a (a (a (a (a o (m 225234 v20)) (m 16163223 v22)) bm) b6) bY) (m 250204 v21))
private def gU:=L z0 (a (a (a (a (a bd (m 47620012528588093 v20)) (m 1223886272522319872 v22)) (n (m 775581318963117776 d))) (n (m 73755347806292022 v19))) (m 53465871993417936 v21))
private def qI:=E v19 (k 2048)
private def gV:=L z0 (a (a (a (a (a (a q (m 50000000000 v20)) (m 16411862820 v21)) bo) cd) ck) (m 253906890 v22))
private def gW:=L z0 (a (a (a (a (a bQ (m 113197927 v21)) bh) b6) (n (m 5566440 v19))) (m 4250860 v22))
private def gX:=L (m 2048 v21) d
private def gY:=L z0 (a (a bP (m 2639 v23)) cH)
private def j8:=E v18 (a v3 (m 2 v16))
private def j9:=L (a (a (a (a (a (a (k 108) (m 2 v11)) (m 8 v10)) (m 14 v15)) (m 4 v6)) (m 7 v7)) (m 7 v9)) (a (m 39 v13) (m 14 v18))
private def f8:=L z0 (a bU (m 253499 v23))
private def f9:=T (a (k 4348000) (m 8 v2)) bJ
private def _9:=L (m 128 v23) d
private def qJ:=L z0 (a (a (a (a (a bQ (m 113197927 v23)) bh) b6) (n (m 5566440 v19))) (m 4250860 v22))
private def fa:=L z0 (a (a (a (a (a (a bq (m 7269733 v20)) cp) (n (m 139195225 d))) (n (m 13512666 v19))) (m 228177 v21)) (m 9384453 v22))
private def fb:=T (k 140000) (a (a (a (m 2 v6) (m 3 e)) (m 2 v0)) (m 2 v1))
private def fc:=L z0 (a (a (a cv (n (m 392457 v23))) (m 2639 v21)) cH)
private def fd:=L z0 (a (a (a (a (a (a M (m 164975483 v20)) (m 13484034484 v19)) bT) ba) (n (m 199347461 v23))) cN)
private def fe:=L v19 (k 550)
private def _x:=L (a (m 4 v2) v24) bb
private def _y:=E (u v24 20) (m 17 v2)
private def ff:=L z0 (a (a (a (a (a (a M (m 164975483 v19)) (m 13484034484 v21)) bT) ba) (n (m 199347461 v20))) cN)
private def qj:=L e (k 4608)
private def _u:=L (a (m 4 v2) v23) bb
private def _v:=E (u v23 20) (m 17 v2)
private def fg:=L cb (a cq ce)
private def ja:=L (a cs bw) e
private def jb:=L bH bM
private def fh:=L v24 (a (m 16 v5) (m 2 (s b5 v22)))
private def fi:=L (m 1000 v19) (a b9 (m 52 v22))
private def fj:=L z0 (a (a (a (a (a (a U (m 274 v23)) (m 20480 v19)) ci) (n (m 305 v21))) (m 164 v20)) (m 104 v24))
private def _p:=L (a (m 4 v2) v25) bb
private def _q:=E (u v25 20) (m 17 v2)
private def fk:=L z0 (a (a (a (a (a (a M (m 164975483 v20)) (m 13484034484 v21)) bT) ba) (n (m 199347461 v19))) cN)
private def jc:=L cC (a bl ce)
private def gZ:=L bw (a (a (m 28 v5) (m 5 (s b5 v20))) (m 2 z0))
private def y0:=L (a cs (k 1370)) e
private def jd:=L (m 1000 v23) (a b9 (m 52 v20))
private def y1:=L z0 (a (a (a (a (a (a N (m 856 v22)) (m 78720 v23)) bW) (n (m 1185 v24))) (m 384 v19)) (m 661 v21))
private def y2:=E v24 (k 128)
private def qk:=L (a (m 1000 v13) (m 1240 (a (m 2 v0) v1))) (a (k 316060000) (m 1170 v2))
private def y3:=L z0 (a (a (a (a (a I (m 98658987057 v22)) (m 295438339840 v21)) bg) cf) (m 4336621127 v20))
private def qu:=E v19 (k 128)
private def qv:=L (a cD bw) e
private def y4:=L z0 (a (a (a (a (a (a (a (a br (m 187225 v24)) (m 1786880 v19)) (n (m 398276 d))) (m 97812 v5)) (n (m 25235 v21))) (m 2104 v23)) (m 5166 v22)) (m 16302 v20))
private def je:=L (a bO (k 1370)) e
private def y5:=L (a cs bG) e
private def fl:=L v24 bM
private def y6:=L z0 (a (a bc (m 557 v20)) (m 84 v24))
private def y7:=L (a bE (m 42 v22)) B
private def jf:=L (a bF bO) e
private def y8:=L z0 (a (a (a (a (a J (m 98658987057 v20)) (m 295438339840 v19)) bg) (n (m 37222950146 v22))) (m 4336621127 v21))
private def y9:=E v22 (k 128)
private def _W:=L (k 12032) e
private def fm:=L z0 (a (a (a bB (n (m 180212364 v20))) (m 9358548 v23)) (m 137584622 v19))
private def qK:=L v22 (a (m 16 v5) (m 2 (s b5 v23)))
private def fn:=L bE (a (m 21 (a (m 8 v5) (s b5 v23))) ce)
private def qL:=L (m 1000 v24) (a b9 (m 52 v23))
private def fp:=L z0 (a (a (a (a (a (a U (m 274 v20)) (m 20480 v24)) ci) (n (m 305 v19))) (m 164 v21)) (m 104 v22))
private def fq:=L z0 (a (a (a (a (a (a (a f (m 77465158 v21)) (m 5000 v20)) b7) ba) cl) cy) bI)
private def fr:=L bH (a (m 21 (a (m 8 v5) (s b5 v24))) ce)
private def _X:=L (k 10752) e
private def fs:=L (k 4096) v24
private def ft:=L (a bw bO) e
private def fu:=L z0 (a (a (a bB cm) (m 9358548 v24)) (m 137584622 v19))
private def _Y:=L (k 10240) e
private def _Z:=L (a (m 4 v5) (k 8192)) e
private def ql:=L (m 4 v24) ch
private def q9:=L (k 4096) v20
private def ya:=L z0 (a (a (a (a (a (a (a f (m 77465158 v23)) (m 5000 v22)) b7) ba) bR) cy) (m 137584622 v20))
private def jg:=L (m 1000 v20) (a b9 (m 52 v21))
private def yb:=L bO (a (a (m 28 v5) (m 5 (s b5 v21))) (m 2 z0))
private def yc:=L z0 (a (a (a (a (a (a N (m 856 v19)) (m 78720 v20)) bW) (n (m 1185 v23))) (m 384 v24)) (m 661 v22))
private def jh:=L (a bF (k 2000)) e
private def fw:=L (m 4 v24) (a ct ce)
private def fx:=E v23 (k 128)
private def fy:=L (k 4096) v19
private def yd:=L z0 (a (a (a bC cl) (m 9358548 v23)) cO)
private def ji:=L (m 4 v24) (a (m 21 (a (m 8 v5) (s b5 v19))) ce)
private def ye:=L bx (a bl ce)
private def yf:=L z0 (a (a (a (a (a (a (a f (m 77465158 v23)) (m 5000 v24)) b7) ba) bR) cy) (m 137584622 v22))
private def yg:=L (m 128 v24) d
private def yh:=L (a bG (k 2000)) e
private def yi:=L z0 (a (a (a (a (a I (m 98658987057 v20)) (m 295438339840 v19)) bg) cg) bZ)
private def qw:=E v21 (k 128)
private def jj:=L (a bw (k 2000)) e
private def yj:=L z0 (a (a (a (a (a (a (a (a bn (m 2368665290 v19)) (m 7965868160 v21)) (n (m 5202438649 d))) (m 1256452218 v5)) (n (m 307340755 v20))) (m 56743061 v23)) (m 73523989 v22)) (m 209408703 v24))
private def yk:=L (a cD (m 10 v20)) bD
private def qN:=L (a bE cn) B
private def jk:=L v23 bM
private def yl:=L (a cD (k 2000)) e
private def ym:=L z0 (a (a (a (a (a bi (m 158082542 v24)) (n (m 47745035 d))) (m 5566088 v22)) (m 3320919 v21)) (m 579250 v23))
private def fz:=L z0 (a (a (a (a (a J (m 98658987057 v22)) (m 295438339840 v21)) bg) (n (m 37222950146 v20))) (m 4336621127 v19))
private def jl:=E v20 (k 128)
private def jm:=L z0 (a (a (a (a (a (a bN (m 5000 v21)) b7) ba) bS) (m 9358548 v20)) bI)
private def fA:=L (a bx (m 42 v23)) B
private def fB:=L z0 (a (a (a (a (a (a U (m 274 v19)) (m 20480 v20)) ci) (n (m 305 v23))) (m 164 v22)) (m 104 v24))
private def jn:=L (a bG cs) e
private def fC:=L bx (a ct ce)
private def fD:=L v24 (a (m 16 v5) (m 2 (s b5 v21)))
private def fE:=L bE (a cq ce)
private def jo:=L (k 4096) v22
private def fF:=L z0 (a (a (a cA bS) (m 9358548 v20)) (m 137584622 v21))
private def jp:=L (a cD bG) e
private def fG:=L z0 (a (a (a (a (a (a bN (m 5000 v21)) b7) ba) cm) cy) cO)
private def fH:=L (m 4 v24) (a bl ce)
private def fI:=L (a (m 4 v5) v19) e
private def yn:=L bF (a (a (m 28 v5) (m 5 (s b5 v19))) (m 2 z0))
private def yo:=L z0 (a (a (a (a (a (a N (m 856 v21)) (m 78720 v22)) bW) (n (m 1185 v23))) (m 384 v24)) (m 661 v20))
private def yp:=L (m 1000 v22) (a b9 (m 52 v19))
private def yq:=L z0 (a (a (a bB cm) (m 9358548 v20)) cO)
private def yr:=L (a bw cs) e
private def jq:=L (k 4096) v21
private def ys:=L z0 (a (a (a cB cl) (m 9358548 v23)) cO)
private def yt:=L z0 (a (a (a (a (a I (m 98658987057 v19)) (m 295438339840 v22)) bg) cg) (m 4336621127 v20))
private def fJ:=L (a cs (m 10 v20)) bD
private def yu:=L z0 (a (a (a (a (a (a (a bs (m 160995 v19)) (n (m 394472 d))) (m 87924 v5)) (n (m 24125 v20))) (m 7748 v22)) (m 6102 v21)) (m 14654 v23))
private def yv:=L z0 (a (a (a (a (a bt (m 31497 v19)) (n (m 125975 d))) (m 14206 v20)) (m 8845 v21)) (m 1876 v22))
private def yw:=L v22 bM
private def yx:=L (a bE (m 42 v23)) B
private def yy:=L z0 (a (a (a (a (a (a b0 (m 24290 v19)) (m 2154496 v23)) co) (n (m 30422 v20))) (m 1349 v22)) (m 21707 v21))
private def yz:=L v23 z1
private def yA:=L z0 (a (a (a (a (a (a bj (m 4073727925 v21)) (m 144985747456 v19)) (n (m 62133052084 d))) (n (m 5909514496 v20))) (m 117893546 v22)) (m 4237923718 v23))
private def fK:=L (m 256 v20) d
private def yB:=L z0 (a (a (a (a (a (a b1 (m 230528927 v21)) (m 8084015582 v20)) cu) (m 16012 v5)) (n (m 350090408 v19))) (m 248820053 v22))
private def yC:=L z0 (a (a (a (a (a b2 (m 28936558 v19)) (m 1872544768 v21)) cz) (n (m 42053003 v20))) (m 29829564 v22))
private def jr:=L (k 512) v20
private def fL:=L (m 512 v21) d
private def fM:=L z0 (a (a (a (a (a (a (a (a (a (a (a (m 2094931868703832064 v0) (m 2094931868703832064 v1)) (n (m 5898343508365637632 v2))) (m 1294326688974542644 v8)) (m 1654845065208276172 g)) (n (m 2949171754182818816 e))) (n (m 800605179729289420 (s d v6)))) (m 54420533233798232 v20)) (m 1353196581775112192 v21)) (n (m 874603765263881276 d))) (n (m 83740001551829165 v19))) (m 59960417672951624 v22))
private def fN:=L z0 (a (a (a (a (a (a o (m 225234 v20)) (m 16163223 v21)) bm) b6) bY) cG)
private def yD:=L (m 2048 v19) d
private def yE:=L z0 (a (a (a (a (a (a b4 (m 223327 v22)) (m 15692015 v19)) cK) b6) (n (m 348395 v20))) (m 250498 v21))
private def yF:=L z0 (a bL (m 253589 v23))
private def fO:=T (a (k 4194303) (m 8 v2)) bJ
private def qO:=L bE l
private def _o:=L z0 V
private def yG:=L z0 (a (a (a (a (a bu (m 6590 v19)) (m 538624 v21)) (n (m 80920 d))) (n (m 7963 v20))) (m 5452 v22))
private def qd:=L (a bx cn) l
private def qx:=L cb l
private def yH:=L v20 z1
private def yI:=L z0 (a (a (a (a (a (a b0 (m 24290 v21)) (m 2154496 v20)) co) (n (m 30422 v19))) (m 1349 v22)) (m 21707 v23))
private def qe:=L (a bH bX) l
private def fP:=L (a bw (k 510)) e
private def qf:=L (a bx bX) l
private def yJ:=L z0 (a (a (a (a (a (a b1 (m 230528927 v20)) (m 8084015582 v21)) cu) (m 16012 v5)) (n (m 350090408 v19))) (m 248820053 v22))
private def yK:=L z0 (a (a (a (a (a (a b0 (m 24290 v20)) (m 2154496 v21)) co) (n (m 30422 v19))) (m 1349 v23)) (m 21707 v22))
private def yL:=L z0 (a (a (a (a (a b2 (m 28936558 v21)) (m 1872544768 v19)) cz) (n (m 42053003 v20))) (m 29829564 v22))
private def q0:=L (a bx cE) l
private def yM:=L z0 (a (a (a (a (a (a b4 (m 223327 v19)) (m 15692015 v20)) cK) b6) (n (m 348395 v21))) (m 250498 v22))
private def yN:=L (a cb bX) l
private def yO:=L z0 (a (a cw bY) (m 250204 v20))
private def fQ:=L bH l
private def js:=L cC l
private def yP:=L z0 (a (a (a (a (a (a q (m 242732653 v21)) (m 16411862820 v22)) bo) cd) (n (m 345992010 v20))) (m 253906890 v19))
private def yQ:=L z0 (a (a (a (a (a (a q (m 242732653 v22)) (m 16411862820 v19)) bo) cd) (n (m 345992010 v20))) (m 253906890 v21))
private def yR:=L z0 (a (a (a (a (a (a q (m 242732653 v20)) (m 16411862820 v21)) bo) cd) (n (m 345992010 v22))) (m 253906890 v19))
private def yS:=L (k 256) v22
private def yT:=L z0 (a (a (a (a (a (a q (m 242732653 v21)) (m 16411862820 v20)) bo) cd) ck) (m 253906890 v22))
private def qm:=L bx l
private def yU:=L z0 (a (a (a (a (a (a t (m 150898 v21)) (m 50 v22)) bz) b6) (n (m 327308 v20))) (m 253499 v23))
private def yV:=L z0 (a (a (a (a (a (a (a b8 (m 99685925 v21)) (m 5143361072 v22)) (n (m 1993128635 d))) ba) (n (m 180754846 v20))) (m 9426358 v19)) (m 137981797 v23))
private def fR:=L v22 e
private def fS:=L (a bH cn) l
private def yW:=L z0 (a (a (a (a (a (a i (m 3264103 v21)) cJ) bh) b6) (n (m 5566440 v20))) (m 4250860 v23))
private def yX:=L z0 (a (a (a (a (a (a A (m 705127 v21)) (m 50 v22)) cL) b6) (n (m 899566 v20))) (m 395728 v23))
private def yY:=L z0 (a (a (a (a (a (a b4 (m 223327 v19)) (m 15692015 v23)) cK) b6) (n (m 348395 v20))) (m 250498 v22))
private def yZ:=L z0 (a (a (a (a (a (a D (m 188332 v19)) cp) cM) b6) (n (m 328055 v20))) (m 253589 v22))
private def fT:=E v20 (k 1024)
private def qQ:=L (a cb cE) l
private def o1:=L z0 (a (a (a (a (a (a bq (m 7269733 v22)) cp) (n (m 139195225 d))) (n (m 13512666 v21))) (m 228177 v19)) (m 9384453 v20))
private def o2:=L z0 (a (a (a (a (a (a (a r (m 225362 v22)) cp) bv) (m 21 v5)) (n (m 392457 v21))) (m 2639 v19)) (m 291833 v20))
private def o3:=L z0 (a (a (a (a (a (a D (m 188332 v22)) cp) cM) b6) (n (m 328055 v21))) (m 253589 v20))
private def jt:=L (a bE cn) l
private def o4:=L z0 (a (a (a (a (a W (m 3632 v19)) (m 261760 v22)) bV) (n (m 3547 v20))) (m 2626 v21))
private def q5:=L (a cC cn) l
private def fU:=L z0 (a (a (a (a (a W (m 3632 v22)) (m 261760 v21)) bV) (n (m 3547 v20))) (m 2626 v19))
private def o5:=L (m 512 v19) (a (k 28735) (m 176 e))
private def o6:=L z0 (a (a (a (a (a W (m 3632 v21)) (m 261760 v19)) bV) (n (m 3547 v20))) (m 2626 v22))
private def o7:=L z0 (a (a (a (a (a (a i (m 3264103 v22)) (m 113197927 v21)) bh) b6) (n (m 5566440 v20))) (m 4250860 v19))
private def fV:=L (a cD bF) e
private def o8:=L z0 (a (a (a (a (a (a (a (a bk (m 5534756257 v24)) (m 15037795328 v19)) (n (m 12010397648 d))) (m 2915577000 v5)) (n (m 724568288 v20))) (m 136729678 v21)) (m 156999218 v22)) (m 485929500 v23))
private def o9:=L z0 (a (a (a (a (a b3 (m 8885753 v21)) (m 97389952 v23)) cI) (m 3732075 v22)) (m 2061747 v19))
private def oa:=E v19 (k 256)
private def ob:=L z0 (a (a (a (a (a (a bp (m 44119437 v22)) (m 1548093440 v21)) (n (m 701898516 d))) (n (m 65159508 v19))) (m 2704682 v20)) (m 48127382 v23))
private def oc:=L z0 (a (a (a (a (a bf (m 2699205161424491 v22)) (m 74777351141520384 v19)) (n (m 44477084255235782 d))) (n (m 4328095883456650 v21))) (m 3025407376533900 v20))
private def od:=L z0 (a (a (a (a (a bd (m 47620012528588093 v21)) (m 1223886272522319872 v22)) (n (m 775581318963117776 d))) (n (m 73755347806292022 v20))) (m 53465871993417936 v19))
private def oe:=L z0 (a (a bP (m 2639 v22)) (m 291833 v23))
private def of:=L (s (s (m 4 v2) (m 2 v1)) (m 3 v0)) (s (a v10 v6) d)
private def fW:=L z0 (a (a (a (a (a (a t (m 150898 v20)) cp) bz) b6) (n (m 327308 v19))) (m 253499 v22))
private def fX:=L z0 (a (a (a (a (a (a A (m 705127 v20)) cp) cL) b6) (n (m 899566 v19))) (m 395728 v22))
private def fY:=L z0 (a (a (a (a (a (a M (m 164975483 v19)) (m 13484034484 v20)) bT) ba) (n (m 199347461 v21))) cN)
private def fZ:=L v19 (a (m 16 v5) (m 2 (s b5 v20)))
private def g0:=L bx (a bl (m 12 V))
private def g1:=L z0 (a (a (a (a (a (a U (m 274 v24)) (m 20480 v23)) ci) (n (m 305 v21))) (m 164 v22)) (m 104 v19))
private def og:=L z0 (a (a (a (a (a (a M (m 164975483 v22)) (m 13484034484 v19)) bT) ba) (n (m 199347461 v21))) (m 136486545 v20))
private def oh:=L bE (a (m 21 (a (m 8 v5) (s b5 v19))) (m 12 V))
private def oi:=L (m 1000 v23) (a b9 (m 52 v19))
private def oj:=L (a cD (m 10 v20)) ca
private def ok:=L z0 (a (a (a (a (a (a N (m 856 v22)) (m 78720 v23)) bW) (n (m 1185 v20))) (m 384 v21)) (m 661 v24))
private def ol:=L z0 (a (a (a (a (a I (m 98658987057 v21)) (m 295438339840 v20)) bg) cf) bZ)
private def om:=L (a bF (m 10 v19)) bD
private def on:=L z0 (a (a (a (a (a (a (a (a br (m 187225 v21)) (m 1786880 v22)) (n (m 398276 d))) (m 97812 v5)) (n (m 25235 v19))) (m 2104 v23)) (m 5166 v24)) (m 16302 v20))
private def oo:=L (a (m 4 v24) bX) l
private def op:=L z0 (a (a bc (m 557 v19)) (m 84 v24))
private def g2:=L (a cs bF) e
private def oq:=L z0 (a (a (a (a (a J (m 98658987057 v20)) (m 295438339840 v21)) bg) cf) bZ)
private def g3:=L z0 (a (a (a (a (a (a (a f (m 77465158 v19)) (m 5000 v20)) b7) ba) bR) (m 9358548 v22)) bI)
private def qR:=L (a bH cE) l
private def g5:=L z0 (a (a (a (a (a (a U (m 274 v19)) (m 20480 v24)) ci) (n (m 305 v20))) (m 164 v21)) (m 104 v22))
private def g6:=L bE (a (m 21 (a (m 8 v5) (s b5 v23))) (m 12 V))
private def g7:=L cb (a ct (m 12 V))
private def g8:=L z0 (a (a (a (a (a (a bN (m 5000 v23)) b7) ba) bS) (m 9358548 v24)) (m 137584622 v20))
private def g9:=L z0 (a (a (a bC cl) cy) bI)
private def ga:=L (a bH (m 42 v22)) l
private def ju:=L z0 (a (a (a bC bS) (m 9358548 v22)) bI)
private def or:=L (a (m 4 v5) v20) e
private def os:=L (a bw (m 10 v19)) ca
private def ot:=L (m 1000 v22) (a b9 (m 52 v20))
private def ou:=L bH (a bl (m 12 V))
private def ov:=L z0 (a (a (a (a (a (a N (m 856 v24)) (m 78720 v22)) bW) (n (m 1185 v19))) (m 384 v23)) (m 661 v21))
private def ow:=L bE (a bl (m 12 V))
private def ox:=L z0 (a (a (a (a (a (a bN (m 5000 v19)) b7) ba) cm) (m 9358548 v24)) (m 137584622 v21))
private def oy:=L (a bO cs) e
private def gc:=L z0 (a (a (a (a (a (a t (m 150898 v22)) (m 50 v21)) bz) b6) (n (m 327308 v20))) (m 253499 v19))
private def gd:=L z0 (a (a (a (a (a I (m 98658987057 v19)) (m 295438339840 v20)) bg) cg) bZ)
private def oz:=L z0 (a (a (a (a (a (a (a (a bn (m 2368665290 v20)) (m 7965868160 v21)) (n (m 5202438649 d))) (m 1256452218 v5)) (n (m 307340755 v19))) (m 56743061 v22)) (m 73523989 v23)) (m 209408703 v24))
private def oA:=L (a cD (m 10 v19)) bD
private def oB:=L z0 (a (a (a (a (a bi (m 158082542 v20)) (n (m 47745035 d))) (m 5566088 v21)) (m 3320919 v22)) (m 579250 v23))
private def oC:=L (a bG cD) e
private def oD:=L (a bx (m 42 v24)) l
private def oE:=L (k 128) v24
private def oF:=L z0 (a (a (a (a (a J (m 98658987057 v22)) (m 295438339840 v19)) bg) cg) (m 4336621127 v20))
private def gf:=L z0 (a (a (a (a (a (a U (m 274 v19)) (m 20480 v20)) ci) (n (m 305 v21))) (m 164 v22)) (m 104 v23))
private def gg:=L v23 (a (m 16 v5) (m 2 (s b5 v24)))
private def gh:=L (m 1000 v20) (a b9 (m 52 v24))
private def gi:=L bx (a (m 21 (a (m 8 v5) (s b5 v24))) (m 12 V))
private def gj:=L cC (a bl (m 12 V))
private def gl:=L z0 (a (a (a cA bR) (m 9358548 v22)) (m 137584622 v19))
private def gm:=L z0 (a (a (a cB bR) (m 9358548 v22)) bI)
private def oG:=L (a bE bX) l
private def oH:=L z0 (a (a (a (a (a (a bN (m 5000 v20)) b7) ba) bS) (m 9358548 v23)) (m 137584622 v21))
private def oI:=L z0 (a (a (a (a (a (a N (m 856 v19)) (m 78720 v20)) bW) (n (m 1185 v21))) (m 384 v22)) (m 661 v23))
private def oJ:=L z0 (a (a bA (m 9426358 v24)) (m 137981797 v22))
private def oK:=L (a cs (m 10 v21)) ca
private def oL:=L (m 1000 v20) (a b9 (m 52 v25))
private def oM:=L bx (a (m 21 (a (m 8 v5) (s b5 v25))) (m 12 V))
private def oN:=L (a (m 4 v2) (v 26)) bb
private def oO:=E (u (v 26) 20) (m 17 v2)
private def oP:=L bH (a cq (m 12 V))
private def oQ:=L z0 (a (a (a (a (a (a (a f (m 77465158 v24)) (m 5000 v19)) b7) ba) (n (m 180212364 v20))) (m 9358548 v21)) bI)
private def oR:=L (a bO (m 10 v20)) bD
private def oS:=L z0 (a (a (a (a (a (a (a bs (m 160995 v23)) (n (m 394472 d))) (m 87924 v5)) (n (m 24125 v20))) (m 7748 v21)) (m 6102 v19)) (m 14654 v22))
private def oT:=L z0 (a (a (a (a (a bt (m 31497 v21)) (n (m 125975 d))) (m 14206 v20)) (m 8845 v22)) (m 1876 v23))
private def oU:=L z0 (a (a (a (a (a J (m 98658987057 v21)) (m 295438339840 v20)) bg) cf) bZ)
private def oV:=L v19 z1
private def oW:=L v23 z0
private def oX:=L z0 (a (a (a (a (a (a b0 (m 24290 v21)) (m 2154496 v19)) co) (n (m 30422 v20))) (m 1349 v23)) (m 21707 v22))
private def oY:=L z0 (a (a (a (a (a (a bj (m 4073727925 v19)) (m 144985747456 v21)) (n (m 62133052084 d))) (n (m 5909514496 v20))) (m 117893546 v22)) (m 4237923718 v23))
private def oZ:=E v21 (k 256)
private def t0:=L (m 256 v22) d
private def t1:=L z0 (a (a (a (a (a (a b1 (m 230528927 v19)) (m 8084015582 v22)) cu) (m 16012 v5)) (n (m 350090408 v21))) (m 248820053 v20))
private def t2:=L z0 (a (a (a (a (a b2 (m 28936558 v22)) (m 1872544768 v21)) cz) (n (m 42053003 v20))) (m 29829564 v19))
private def t3:=L z0 (a (a (a (a (a (a o (m 225234 v21)) (m 16163223 v20)) bm) b6) bY) cG)
private def t4:=L (m 2048 v20) d
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 1950000
set_option maxRecDepth 6600
variable {x:ℕ→ℚ} {z back:ℚ}
section
private theorem scoreMiddle128x70 {P:ℤ} {z y j c x:ℚ} (band:Band53 P z y j c x) (h:P=128):
 (y≤6144 ∧ j≤550) ∨ (y≤6144 ∧ 2*j+1370≤y) ∨ (6400≤y ∧ 2*j+2000≤y) ∨ 8192≤y:=by
 rcases band.middle128 h with low|top|mid
 ·rcases band.price128 h with a|⟨_,_,a⟩|⟨_,_,a⟩|⟨_,_,a⟩|⟨_,_,a⟩|⟨_,_,a⟩|⟨_,_,a,_⟩|⟨_,a,_⟩|a
  ·exact .inl ⟨low,by linarith only[a,band.cap]⟩
  ·exact .inl ⟨low,by linarith only[a]⟩
  ·exact .inl ⟨low,by linarith only[a]⟩
  ·exact .inl ⟨low,by linarith only[a]⟩
  ·exact .inl ⟨low,by linarith only[a]⟩
  ·exact .inl ⟨low,by linarith only[a]⟩
  ·exact .inl ⟨low,a⟩
  ·exact .inr (.inl ⟨low,a⟩)
  ·linarith only[low,a]
 ·exact .inr (.inr (.inr top))
 ·exact .inr (.inr (.inl mid))
private theorem scoreMiddle256x70 {P:ℤ} {z y j c x:ℚ} (band:Band53 P z y j c x) (h:P=256):
 (y=512 ∧ j≤1 ∧ z=0 ∧ c≤0 ∧ x≤0) ∨ (1024≤y ∧ 2*j+510≤y) ∨ 5120≤y:=by
 rcases band.p256 h with a|⟨u,v,_⟩|⟨u,v⟩|⟨u,_,v⟩|⟨u,_,v⟩|⟨u,_,v⟩|u
 ·exact .inl a
 ·exact .inr (.inl ⟨by linarith only[u],by linarith only[u,v]⟩)
 ·exact .inr (.inl ⟨by linarith only[u],by linarith only[u,v]⟩)
 ·exact .inr (.inl ⟨by linarith only[u],by linarith only[u,v]⟩)
 ·exact .inr (.inl ⟨by linarith only[u],by linarith only[u,v]⟩)
 ·exact .inr (.inl ⟨by linarith only[u],by linarith only[u,v]⟩)
 ·exact .inr (.inr u)
private theorem scoreMiddle512x70 {P:ℤ} {z y j c x:ℚ} (band:Band53 P z y j c x) (lev:Levels53 P) (h:512≤P):
 2*j+1016≤y:=by
 have ge:512≤(P:ℚ):=by exact_mod_cast h
 have finish (lo:4096≤y):2*j+1016≤y:=by linarith only[lo,band.fine512 h,band.mn,ge]
 have parts:P=512∨P=1024∨2048≤P:=by unfold Levels53 at lev;omega
 rcases parts with eq|eq|high
 ·rcases band.p512 eq with ⟨a,c,_⟩|⟨a,c,_⟩|⟨a,c⟩|⟨a,c,_⟩|a
  ·linarith only[a,c]
  ·linarith only[a,c]
  ·linarith only[a,c]
  ·linarith only[a,c,band.zn]
  ·exact finish (by linarith only[a])
 ·rcases band.p1024 eq with ⟨a,c,_⟩|a
  ·linarith only[a,c]
  ·exact finish a
 ·have big:2048≤(P:ℚ):=by exact_mod_cast high
  exact finish (by linarith only[big,band.zn,band.mn])
private structure StrongG128Shift73 (x:ℕ→ℚ) (z:ℚ):Prop where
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
 close67:4*(x 8-z)+6*(x 15-2*x 19)+8*x 14+8*(x 4+x 5)+12*(x 1+x 4+x 5)≤4194303+8*x 6 ∨
  8*(x 1+x 4+x 5)+6*(x 8-z)+6*(x 4+x 5)+6*x 14+8*(x 15-2*x 19)≤3145727+6*x 6
set_option maxHeartbeats 23000000 in
private theorem strictG128Shift73 {P:ℤ} (hp:128≤P) (level:Levels53 P) (gate:StableGuard63 x z) (b:Plain53 x z) (ri:wall1RowI x) (le:lossE x)
  (w:MixWitness62 P 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):StrongG128Shift73 x z:=by
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨sel,joint,cr,xr,sr,w2,band,fee,prices,mfee,gain,jB72,j72,duo⟩:=w
  have fine64:=band.fine hp
  have cc73:=band.cutAll73 (by omega)
  have boostFee:=gain.1.1
  have mark0:=prices ⟨32703153,1351701,-29139949,6547841,8022734,-5139069,-3999576,0,225362,50,0,5000000000,-4204193,21,392457,2639,291833⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stG128range0x64 hp⟩
  norm_num[Line53.total,Line53.offset] at mark0
  have mark1:=prices ⟨31351801,15676026,-24569925,5369850,6915713,-4480624,-3340829,0,188332,50,0,5000000000,-3594473,20,328055,0,253589⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stG128high0x64 hp⟩
  norm_num[Line53.total,Line53.offset] at mark1
  have pp:128≤(P:ℚ):=by exact_mod_cast hp
  have mn:4*((x 18-x 19)/2)+2*128≤x 15-2*x 19:=by linarith only[pp,band.mn]
  have p0:=prices ⟨251506889,109817879,-415363707,91490545,116191358,-188305586,-57079708,0,3264103,113197927,0,5000000000,-59936693,20,5566440,0,4250860⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG128x0x60 hp⟩
  norm_num[Line53.total,Line53.offset] at p0
  have p1:=prices ⟨196263349,158633468,-217422020,64174731,95256771,-124383815,-48171377,-17523824,5972812,0,0,5000000000,-40575716,20,4482362,1854358,1963151⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG128x1x60 hp⟩
  norm_num[Line53.total,Line53.offset] at p1
  have c0:=prices ⟨1003615034,401807687,-564456898,206027533,260852255,-466879188,-124362507,0,7269733,50,0,150000500,-139195225,0,13512666,228177,9384453⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stableG128_0_63 hp⟩
  norm_num[Line53.total,Line53.offset] at c0
  have G128high0Price:=prices ⟨31351801,15676026,-24569925,5401753,6883809,-12284962,-3330223,0,223327,15692015,0,5000000000,-3648014,20,348395,0,250498⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact upperG1280x66 hp⟩
  norm_num[Line53.total,Line53.offset] at G128high0Price
  have G128high1Price:=prices ⟨31351801,15676026,-24569925,5365409,6920154,-12284962,-3297484,0,150898,50,0,5000000000,-3590669,20,327308,0,253499⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact upperG1281x66 hp⟩
  norm_num[Line53.total,Line53.offset] at G128high1Price
  have G128gapPrice:=prices ⟨73296875,31644963,-40885418,9973636,23064221,-11448876,-11202962,-5930454,705127,50,0,5000000000,-7159767,20,899566,0,395728⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact planG128gapx66 hp⟩
  norm_num[Line53.total,Line53.offset] at G128gapPrice
  simp only[Fee53] at fee
  have l_Join70G128u145:=prices ⟨10000450,350,-9438278,3510745,4290117,-2742769,-2150216,0,121076,50,0,5000000000,-2239049,20,210649,0,155691⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact Join70G128u145 hp⟩
  norm_num[Line53.total,Line53.offset] at l_Join70G128u145
  have l_Join70G128u147big:=prices ⟨31204381,15602316,-24569925,5404605,6880958,-12284962,-3327712,0,225234,16163223,0,5000000000,-3652927,20,350285,0,250204⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact Join70G128u147big hp⟩
  norm_num[Line53.total,Line53.offset] at l_Join70G128u147big
  have levels70:P=128∨P=256∨512≤P:=by unfold Levels53 at level;omega
  rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  · rw[max_eq_left cut] at fee boostFee
    constructor
    · exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,joint,cr,sr,(P:ℚ)] 23 0x214e01e286ff41ab4c2609dd [_I,_d,_e,_c,_f,_m,_F,_n,_G,q1,_E,qB,q3,_6,_l,jZ,f2,f5,_k,_b] [0x149aabf587e6920fd6d718,0x1a328dc07870a6a80,0x4132d0f71ecac511a5,0x4875fb351df2e8e580,0x5739f59c567c669bc,0x4875fb351df2e8e580,-0xae73eb38acf8cd378,0x10cd811b189dbf0ce4,0x15ce7d67159f19a6f,0x52ad4e5a697d7000,0x123e2b8d9fe8391a0,0x140d4a989c08cc9fc,0x19c96e414e66939be,0x6c9ed73c7aeb8,0x8b8714bbc6bc5bf68,0xbec72a8dd422143c2,187629168048,758702929192488,0x19b9b89f26bbd075280,-0xae73eb38acf8cd378,0x48a9a3c627dec29d4c] rfl (by decide +kernel) ⟨b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,gate.short41b,band.cap,band.cc,fee,fine64,pp,mn,p0,l_Join70G128u145,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · rcases levels70 with heq|heq|large
      · have hh:(P:ℚ)=128:=by exact_mod_cast heq
        have l_quota70g147h128small:=prices ⟨31203934204,15601968602,-24570021570,5432177391,6852850894,-4430800756,-3337834626,0,300611302,16715818041,0,100000006000,-3691263584,100,363242458,0,248699972⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact quota70g147h128small⟩
        norm_num[Line53.total,Line53.offset] at l_quota70g147h128small
        rcases scoreMiddle128x70 band heq with ⟨geom0,geom1⟩|⟨geom0,geom1⟩|⟨geom0,geom1⟩|geom0
        ·exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,xr,cr,sr,joint,(P:ℚ)] 24 0x88ac5354960958f4b3cc80ad [_h,_g,_d,_e,_c,_f,_m,_n,_G,_z,_E,qB,_N,_l,fo,fv,qM,_C,_k,_b] [0xa971ee291d65ce98e1240,0xdf41d12e643e0,0x1151e2dece5d326ab80,0x15f025cfb0e3b76a1b6,0x87f148aa715ffb7b78,0x190035e1af650919cc8,0x87f148aa715ffb7b78,-0xf5ca605c20fad5e290,0x1eb94c0b841f5abc52,0x9a506b77c72b1103,0x134dcbf2ff3cb1afb,0xb117312c2a5c35f00,0x9282749d4c23744f0,0x357f26f9a33c935b20,0x4374325661304e9748,132492000,2716750098000,0x99dd406d56ebaa66ff0,0x5b248c1bda52a2d6b3c,-0xf5ca605c20fad5e290,0x190035e1af650919cc8] rfl (by decide +kernel) ⟨b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,gate.short41b,gate.short63,band.cc,fee,pp,mn,p0,l_quota70g147h128small,geom1,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
        ·have hereP:(P:ℚ)=128:=by exact_mod_cast heq
         have fineP:=band.fine (by omega)
         have payJoinG73p128x302:=prices ⟨192256,192256,-538624,119084,150228,-269312,-73172,0,6590,538624,0,0,-80920,0,7963,0,5452⟩  ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact JoinG73p128x302⟩
         norm_num[Line53.total,Line53.offset] at payJoinG73p128x302
         exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,(P:ℚ),cr,joint,sr] 23 0x9bd3d229aa15 [_m,_l,_r,_n,_e,_f,_j,_g,_c,_M,_d,_i,_h,qa,qb,qP,o0,_C,_k,_b] [48444096000,-18293000,4196500,35899500,2286625,10117500,10117500,134656,20624500,29771000,1647500,26123875,75558400,247244800,48566000,134656000,681500,500,107724800,-18293000,29771000] rfl (by decide +kernel) ⟨b.p16,mn,pp,b.r0,b.p10,b.p15,gate.wr72,b.p8,b.p11,cc73,b.p9,b.n1,b.n0,geom0,geom1,boostFee,payJoinG73p128x302,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
        ·exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,cr,sr,(P:ℚ),joint] 23 0xe4e2b84699a2b52175b95 [_i,_g,_d,_e,_c,_f,_m,_n,_z,_H,qn,_t,_l,g4,gb,q6,gk,_C,_k,_b] [0xb076f18d284a87f5d0,0x36f02954dbdb08,0x1ce16c238277341c,0x251d8613cc348399,0xe966d16c469cf44,0x29c0e821d00f9b28,0xe966d16c469cf44,-0x19bef7fc9b30ce18,0x337deff936619c3,0x309e9c435290b4,0xdc81da12e2a0cc,0xf7d90ef84ec368,0x561a2660096a4f0,0x7199fc0dc5d968c,979032064,0xff80a1f2d0,0xc3bd683179074c,0x7841c41b0558cc18,0x9a93a81c08e65828,-0x19bef7fc9b30ce18,0x29c0e821d00f9b28] rfl (by decide +kernel) ⟨b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,gate.short63,band.cc,fee,pp,mn,p0,G128high0Price,geom0,geom1,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
        ·exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,cr,sr,joint,(P:ℚ)] 23 0x1ca0f6d6b08d607d4581a89 [_i,_g,_d,_e,_c,_f,_m,_n,_z,_H,qn,_D,_6,_l,qS,gn,_O,_C,_k,_b] [0x1dd3ea3d2ad11bc44b00,0x6de00781e2c1e00,0x3974f8047706a5400,0x4b1883e2ab3081000,0x1e7a0151dc3831400,0x52f41e0e11ddae400,0x1e7a0151dc3831400,-0x32fe4c1335ae12000,0x65fc98266b5c2400,0x613d380eb79b200,0x12bd3920ed6e6d80,0x1f58bae62c71e980,0x627ac42676ee6c,0xa1ed8a888c73e800,0xe923b31558543a9b,31328701952,35115992242688,0xf0f0d7e9209c6ac65,0x135274abcba2285800,-0x32fe4c1335ae12000,0x52f41e0e11ddae400] rfl (by decide +kernel) ⟨b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,gate.short63,band.cc,fee,fine64,pp,mn,p0,G128high1Price,geom0,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      · have hh:(P:ℚ)=256:=by exact_mod_cast heq
        have fine256:=band.fine256 (by omega)
        have ge:256≤(P:ℚ):=by exact_mod_cast (show 256≤P by omega)
        have l_quota70g147h256three:=prices ⟨31203934204,15601968602,-24570021570,5381490481,6903537804,-12285012285,-3338924790,0,230528927,8084015582,0,100000006000,-3639736110,16012,350090408,0,248820053⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact quota70g147h256three⟩
        norm_num[Line53.total,Line53.offset] at l_quota70g147h256three
        rcases scoreMiddle256x70 band heq with ⟨geom0,geom1,geom2,geom3,geom4⟩|⟨geom0,geom1⟩|geom0
        ·have cast72:(P:ℚ)=256:=by exact_mod_cast heq
         have hereP:(P:ℚ)=256:=by exact_mod_cast heq
         have fineP:=band.fine256 (by omega)
         have payJoinG73p256x314:=prices ⟨773120,773120,-2154496,479792,597456,-1077248,-293328,0,24290,2154496,0,0,-321098,0,30422,1349,21707⟩  ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact JoinG73p256x314⟩
         norm_num[Line53.total,Line53.offset] at payJoinG73p256x314
         exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,cr,(P:ℚ),joint,xr,sr] 24 0x9bda3f822c8b9 [_i,_n,_m,_J,_c,_d,_e,t5,_s,_P,_G,_h,_F,qy,_f,jv,jw,t6,_C,_k,_b] [831443712000,905404416,6679000,-53432000,18217500,26716000,331415000,367944000,3231744000,2076174000,1088617875,1615872,2970488832,83282000,2601189000,367944000,2023500,8140125,1500,1276538880,-2129606000,359844000] rfl (by decide +kernel) ⟨b.n1,b.r0,b.p16,cc73,b.p11,b.p9,b.p10,geom1,b.p14,band.mn,gate.short41b,b.n0,b.p17,ge,b.p15,geom4,boostFee,payJoinG73p256x314,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
        ·have cast72:(P:ℚ)=256:=by exact_mod_cast heq
         have hereP:(P:ℚ)=256:=by exact_mod_cast heq
         have fineP:=band.fine256 (by omega)
         have payJoinG73p256x316:=prices ⟨1546240,1546240,-4328448,953496,1210728,-2164224,-592744,0,49390,2782208,0,0,-641274,0,60996,1207,43741⟩  ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact JoinG73p256x316⟩
         norm_num[Line53.total,Line53.offset] at payJoinG73p256x316
         exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,joint,xr,(P:ℚ),cr,sr] 24 0x36add3bb98d769 [_d,_F,go,_j,_0,_i,_h,_f,t7,qT,_e,_1,_m,_n,qc,_c,t8,t9,_C,_k,_b] [836151598200,1883859125,461710850,5842636800,9131118,1267350,5106590250,16748765700,2055345600,2979971400,20688600,2055345600,293686050,-331685000,41460625,103719000,165842500,45928050,4200,7180762800,-331685000,2012685900] rfl (by decide +kernel) ⟨b.p9,b.p17,geom1,gate.wr72,band.xx,b.n1,b.n0,b.p15,ge,b.cor,b.p10,band.mn,b.p16,b.r0,cc73,b.p11,boostFee,payJoinG73p256x316,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
        ·exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,cr,sr,joint,(P:ℚ)] 23 0x526a192e8abb007ecde195ad [_d,_e,_c,_f,_m,_F,_n,_G,_z,_H,qn,qS,gp,jx,gq,qU,jy,_C,_k,_b] [0xb5bf3e22b00e9d2143a00,0xaa0b5854a089b822c0,0xba0138078d658f9100,0xe55a46a7e7e695900,0xba0138078d658f9100,-0x1cab48d4fcfcd2b200,0x290bbf6d4a390fca00,0x395691a9f9f9a5640,0x458193ea36d3a4a0,0x8b25bba685b963a0,0x3d2d8ea61f7814780,0x420837116d23d5e80,115200000,-0x54844e3323010fcf66,0x21855ef4ad6e392cc,1223851430400,0x20849c029e7bb77694d,0x1ea51e83743d0cbfb3,0x290ef40f239aafa6c80,-0x1cab48d4fcfcd2b200,0xb284a21fa762a88100] rfl (by decide +kernel) ⟨b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,gate.short41b,gate.short63,band.cc,fee,p0,hh,fine256,l_quota70g147h256three,geom0,band.mn,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      · have ge:512≤(P:ℚ):=by exact_mod_cast large
        have fine256:=band.fine256 (by omega)
        have geom0:=scoreMiddle512x70 band level large
        have levels73:P=512∨P=1024∨P=2048:=by unfold Levels53 at level;omega
        rcases levels73 with heq|heq|heq
        ·have hereP:(P:ℚ)=512:=by exact_mod_cast heq
         have fineP:=band.fine512 (by omega)
         have payJoinG73p512x321:=prices ⟨1042786304,1042786304,-2930854912,645485036,819942420,-1465427456,-397301268,0,28936558,1872544768,0,0,-436678088,0,42053003,0,29829564⟩  ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact JoinG73p512x321⟩
         norm_num[Line53.total,Line53.offset] at payJoinG73p512x321
         exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,cr,joint,(P:ℚ),sr] 23 0xcd957d8e4e77e05 [ta,_d,jz,_m,_i,_e,_n,_c,_1,_j,_3,_K,_f,_g,tb,_h,_C,_b,_k] [0xf85815803c00,500,142907281875,468136192000,-99325317000,412816851200,55997629500,12415664625,161371259000,23717844500,732713728,3728695500,7234139500,55997629500,111708600500,239535680500,1347026854400,586170982400,161371259000,-99325317000] rfl (by decide +kernel) ⟨payJoinG73p512x321,b.p9,geom0,b.p16,b.n1,b.p10,b.r0,b.p11,band.mn,gate.wr72,boostFee,cc73,b.p15,b.p8,ge,b.n0,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),trivial⟩
        ·have hereP:(P:ℚ)=1024:=by exact_mod_cast heq
         have fineP:=band.fine512 (by omega)
         exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,joint,sr,(P:ℚ),cr] 23 0x25d6ad3e40c04f1 [gr,_h,qo,_n,jA,_c,_1,_e,_f,tc,_i,_g,_m,_j,_d,td,qc,_C,_k,_b] [3256797636500,86346174500,1361851150,688061000,2287802000,-44041828000,29725327500,4406278500,10391645000,10391645000,11000,679545075,20574119500,-18302416000,135141193,26406259000,9967000,1238787000,108099743400,-18302416000,29725327500] rfl (by decide +kernel) ⟨geom0,b.n0,boostFee,b.r0,hereP,b.p11,band.mn,b.p10,b.p15,l_Join70G128u147big,b.n1,b.p8,b.p16,gate.wr72,b.p9,fineP,cc73,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
        ·have hereP:(P:ℚ)=2048:=by exact_mod_cast heq
         have fineP:=band.fine2048 (by omega)
         exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,sr,(P:ℚ),joint,cr] 23 0x3a947fe49afa9d1 [_h,qz,_P,_j,_d,qp,_D,_g,_e,_f,_i,_n,gs,te,_m,_c,qg,_C,_k,_b] [50444456514300,2104679050,1063367000,6821301100,208854571,40809673000,133432489900,61795400,31796366500,16059815000,16059815000,1050206025,3535694000,-68087839200,17000,-28285552000,45939142500,1914489000,167063239800,-28285552000,45939142500] rfl (by decide +kernel) ⟨b.n0,boostFee,band.mn,gate.wr72,b.p9,geom0,fine64,b.p8,b.p10,b.p15,b.n1,b.r0,hereP,l_Join70G128u147big,b.p16,b.p11,cc73,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,(P:ℚ),joint,cr,xr,sr] 24 0x12b1b05b5fae086b65de4d19ffab7155 [_I,_d,_e,_c,_s,_f,_m,_F,_n,_r,_l,_U,_4,_A,qV,_Q,qW,qq,qr,gt,_k,_b] [0xf7d201a90f912930a53841701bf10,0x5163253e7f8f9dfb852c47deb8,0x129ce42d61aa9335077ee829cb,0x26370792206aba9b44818871f8,0xb9a9da049c8dc771555093b44,0x38f9b12ebab7bb33e3785b10a0,0x26370792206aba9b44818871f8,-0x17353b409391b8ee2aaa127688,0x6525fef4b40b0d39637e5f834,0x2e6a7681272371dc555424ed1,0x6095211d2b83ebc9b4cb91910,0x1fee8c95b7f315469fa76eb998,0x4dbe5681fefbe97bd828da1d8,0x16870e8306c3b01df870456f0,0x2db83a4939838d31c8cfd588,0xaeafd6664bda82215173c63c,0xc34bba69b1fdc4b182720,0xb859d5f761f2a42478,0x67695c722b8b48f1f30,0x4beb89dce930ad96b608,0x36036a400000a6823ab7abb590,-0x502eec6f4e4974220e226d8728,0x24e41d5d76cb9fc56e34a11c14] rfl (by decide +kernel) ⟨b.n3,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.r0,pp,mn,band.cap,band.cc,band.xx,fee,gate.cross3,p0,p1,G128gapPrice,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · have fin72x0:=prices ⟨21875003000,5937503000,-24999997000,5541254825,6958745575,-12500000000,-3429088624,0,50000000000,16411862820,0,50000000200,-3669129847,10,345992010,0,253906890⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact jpaygen71G128x308b0 (by omega)⟩
      norm_num[Line53.total,Line53.offset] at fin72x0
      have fin72x1:=prices ⟨21875003000,5937503000,-24999997000,5541254825,6958745575,-12500000000,-3429088624,0,242732653,16411862820,0,200,-3669129847,10,345992010,0,253906890⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact jpaygen71G128x308b1 (by omega)⟩
      norm_num[Line53.total,Line53.offset] at fin72x1
      rcases rangeJoin70 band level hp with ⟨step710,step711,step712,step713,step714⟩|⟨step710,step711,step712,step713⟩|⟨step710,step711⟩|⟨step710,step711⟩|step710|⟨step710,step711,step712⟩|⟨step710,step711,step712⟩
      ·exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,sr,(P:ℚ),cr,joint] 23 0x36cb3c7281b25b247bb37 [_j,_h,_g,_d,_e,_c,_f,_m,_n,gu,_w,qX,jB,gv,qY,qZ,gw,_R,_k,_b] [0xf719522fda0f1a1802,0xb908c8581a2a0,134447961600,0x6ea2e87f6c4fedd,0x8b39ca2240f5bfd,0x347a52f30e34243,0xa034e375d2756b5,0x347a52f30e34243,-0x6323f5eccc4afb0,0xc647ebd99895f6,0x3aba132a2dbc11,90100688842834020,26400,260412602,0x3b4fc9af93b33408,0x6027b3f50d8cc02,0xb4b2921858adc040,-0x1ee17cb0cd5064e8,0x2423b63acc60bdf0,-0x6323f5eccc4afb0,0xa034e375d2756b5] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,fee,pp,l_Join70G128u147big,fin72x0,step711,step712,step713,step710,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      ·exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,sr,(P:ℚ),cr,joint] 23 0x36d3520b969271dd3bb57 [_j,_h,_g,_d,_e,_c,_f,_m,_n,gu,_w,qX,jB,jC,qY,qZ,jD,_R,_k,_b] [0xf88e39d28d1998300a,0xb908c8581a2a0,134447961600,0x6ea2e87f6c4fedd,0x8b39ca2240f5bfd,0x347a52f30e34243,0xa034e375d2756b5,0x347a52f30e34243,-0x6323f5eccc4afb0,0xc647ebd99895f6,0x3aba132a2dbc11,90100688842834020,26400,260412602,0x3b4fc9af93b33408,0x6027b3f50d8cc02,0xb4b2921858adc040,-0x1ee17cb0cd5064e8,0x2423b63acc60bdf0,-0x6323f5eccc4afb0,0xa034e375d2756b5] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,fee,pp,l_Join70G128u147big,fin72x0,step711,step712,step713,step710,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      ·exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,cr,sr,(P:ℚ),joint] 23 0x1250a7c989bf799d04edc5 [_j,_h,_d,_e,_c,_f,_m,_F,_n,_H,qn,_t,_l,jE,jF,jG,jH,_R,_k,_b] [0x40b1efd8ffb3d6ced28,0x2e423216068a80,537791846400,0x251c820b37d46f93,0x28c74edc9ea10480,0x32c40b2fb2d60e4,0x28c74edc9ea10480,-0x6588165f65ac1c8,0x9383e0a9e5bfe7c,0xcb102cbecb5839,0xe091bfca6f7772,0xeae84ca8b6f044,0x500686581fb0190,0x6e30cff1b484374,105600,1041650408,0x2dd3f5ad7dc8f56,0x769f935f27666810,0x908ed8eb3182f7c0,-0x6588165f65ac1c8,0x280d38dd749d5ad4] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,band.cc,fee,pp,mn,l_Join70G128u147big,fin72x1,step710,step711,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      ·exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,(P:ℚ),joint,sr,cr] 23 0x271144f0a1dcbb625 [_n,qT,_f,_r,_c,_m,qA,qB,gx,_i,_g,_e,_h,_d,_z,_l,_V,_R,_k,_b] [9804768705944800,619904334575,317021206000,2461902393100,1648429056400,7916267358000,-4959234676600,22976607948000,177734823000,2800,749674740464,5436650019700,2461902393100,1237373851976,6801232735125,35634043532,1164040397100,339825714200,27103973559048,-4959234676600,7916267358000] rfl (by decide +kernel) ⟨b.r0,b.cor,b.p15,pp,b.p11,b.p16,step711,fee,fin72x1,b.n1,b.p8,b.p10,b.n0,b.p9,gate.short63,mn,cc73,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      ·exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,cr,xr,sr,joint,(P:ℚ)] 24 0x71fbc8ecc378e307e33f49 [_j,_h,_d,_e,_c,_f,_m,_F,_n,_H,_0,qB,q2,jI,_N,_l,jJ,jK,_R,_k,_b] [0xc65c46a5b7f881b0e00,81078300046663680,0x1cf11255a5628ec00,0xe7c6bec4b033dc00,0xfd6492af78d34800,0x143fa56fdd3d9800,0xfd6492af78d34800,-0x287f4adfba7b3000,0x390d356e8bcb3600,0x50fe95bf74f6600,0x46994e2e5dbe180,452730838455168,0x5be0cee6d130a80,0x433510228c4568c,686215746048,0x1e2d2a3c21379200,0x2ce2abb79266b923,342252940800,0x2189ae4923adfb95d,0x384235715bbecc400,-0x287f4adfba7b3000,0xf8747b2a0c6a7000] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,band.cc,band.xx,fee,fine64,mark0,pp,mn,p0,step710,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      ·exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,(P:ℚ),sr,joint,cr] 23 0x705fba933782140b [_i,_S,qn,_D,_I,_f,_e,_m,_n,_d,_g,_z,jL,qh,_c,jM,_V,_R,_k,_b] [6256195825737470,57374741736,212417920265,32373128475,1585106030,203999241528,462853722945,462853722945,-874417599120,109302199890,1227969122175,975811180815,6375000204,4083578233180,725085418660,1413019980375,510,61896826515,4985248986528,-874417599120,1413019980375] rfl (by decide +kernel) ⟨b.n1,band.mn,fee,fine64,b.n3,b.p15,b.p10,b.p16,b.r0,b.p9,b.p8,gate.short63,step712,step710,b.p11,fin72x1,cc73,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      ·exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,(P:ℚ),sr,joint,cr] 23 0x11b65c360538fc355 [_e,_z,_f,_S,qh,qn,_I,_c,_n,_g,jx,_d,_i,jM,_m,jN,_V,_R,_k,_b] [7491666431512320,1161672088960,16000000512,1161672088960,552647581485,1858862731610,81250204800,511998096384,3546403088000,274327089920,2449094728320,82059314100,3081961718400,143999351808,1280,-2194616719360,0x94dbb5aa453,155348897920,0xb612d29f000,-2194616719360,3546403088000] rfl (by decide +kernel) ⟨b.p10,gate.short63,b.p15,band.mn,step710,fee,b.n3,b.p11,b.r0,b.p8,step712,b.p9,b.n1,fin72x1,b.p16,step711,cc73,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · have levels73:P=128∨P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at level;omega
      rcases levels73 with heq|heq|heq|heq|heq
      ·have hereP:(P:ℚ)=128:=by exact_mod_cast heq
       have fineP:=band.fine (by omega)
       have payjpaygen71G128x308b1:=prices ⟨21875003000,5937503000,-24999997000,5541254825,6958745575,-12500000000,-3429088624,0,242732653,16411862820,0,200,-3669129847,10,345992010,0,253906890⟩  ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact jpaygen71G128x308b1 hp⟩
       norm_num[Line53.total,Line53.offset] at payjpaygen71G128x308b1
       have payquota70g158h128strong:=prices ⟨27444720445,8722361722,-13484026484,3006147007,3735883735,-6742014742,-1820156420,0,99685925,5143361072,0,100000006000,-1993128635,100,180754846,9426358,137981797⟩  ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact quota70g158h128strong⟩
       norm_num[Line53.total,Line53.offset] at payquota70g158h128strong
       exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,cr,joint,(P:ℚ),sr,xr] 24 0x7e3c773e930d632dfdb155e146552dd9e8b1b6cd [_d,_h,_n,jO,j0,_e,_L,_f,_m,_g,_c,_t,_l,_U,_3,_K,qs,gy,gz,_5,_b,_k] [0x1cf2cb0ce6274f64886fb6f51b4d55d21270,0xc031f8222b8e735ee47a30781a9a9bb1e4,0x139e7246092fb7d9dc5848ac2bd03a56a24,0x127e8f08161ac173aed519e929ae4fb390,0x1edcb8e5d20bff92acb65b4038d20,0x39df4220b1f51a732519b3112e78,0x5330fe8cfaa18df26606e29bec40ab3944,0x1afcc6df6a6b16520bc7a2997b32697e,0x5330fe8cfaa18df26606e29bec40ab3944,-0x93f47840b0d60b9d76a8cf494d727d9c80,0x9914f779cbc2ef120e5f2ce26337fa3944,0xe30f339a242df4e0c9b3948709f1390784,0x1086cc95713ec2e89e5abb46090ec7a678e,0x219ef4276a9e2feec0f3a42ccc6c7e294f,0x25f2dcdf22dd8d3880a139e2ce1e80d2e60,0x53549b0b26726b816b0e80ffff79dc59f,0x874816ef661eec9d519a64dcb8796575c,0x7a27133b1db5a75f0a49cb48b24720,0x62af69d17f42e4a091043f145c,0xc02180ef1cc053d0f11d5363b4,0xccff77f0f8f093581e2b636008bf310850,0xe30f339a242df4e0c9b3948709f1390784,-0x93f47840b0d60b9d76a8cf494d727d9c80] rfl (by decide +kernel) ⟨b.p9,b.n0,b.r0,G128high1Price,G128gapPrice,b.p10,band.xx,b.p15,b.p16,b.p8,b.p11,pp,mn,band.cap,boostFee,cc73,gate.crossFour73,payjpaygen71G128x308b1,payquota70g158h128strong,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      ·have hereP:(P:ℚ)=256:=by exact_mod_cast heq
       have fineP:=band.fine256 (by omega)
       exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,cr,(P:ℚ),xr,sr,joint] 24 0x3269aab4bda6438099d582333202c42d [j1,jP,_d,_f,qi,_T,_g,qt,_m,_P,_c,_e,j2,_n,gA,_h,_Q,_J,j3,_5,_b,_k] [0x4092d5618b4f114d1bef2aa7cf58,0x14346487669aef03670,0xd1a30629c939024d12b2e6b0,0x4fb2a3249667f5d25faf06599d,0x1f55d4b79d4cd903b4d593c2f4,0x2170ee259697af5b36c489ce8,0x9f0da21b2f43d5619c41794,0x3f73d24b10f52b55533f63dc8c,0xd05ed0a3e62d3af8e79448faf0,-0x38c76411a42f318b2b6c227678,0xd8501fe3e07e5a856d93b7768,0x5bd78453e30cc41ae8f57517c8,0x1f55d4b79d4cd903b4d593c2f4,-0x862e300e97607784b0145684c0,0x718ec823485e631656d844ecf,0x1b1e2bf2fb6ee7e902930,0xf7bb652112cc59844ad1f2f948,0x311cc67457a2f1c3dffa38,0x3cf4e57c4de01041f26622620,0x642313a32cdd11529050,0x53818780d1e1dd4ddb6a9edd88,0x5bd78453e30cc41ae8f57517c8,-0x38c76411a42f318b2b6c227678] rfl (by decide +kernel) ⟨p1,fineP,b.p9,b.p15,boostFee,band.xx,b.p8,band.cap,b.p16,band.mn,b.p11,b.p10,hereP,b.r0,l_Join70G128u147big,b.n0,gate.cross3,cc73,mark0,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      ·have hereP:(P:ℚ)=512:=by exact_mod_cast heq
       have fineP:=band.fine512 (by omega)
       exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,cr,joint,(P:ℚ),sr,xr] 24 0xdfcc57b1ffd6baa79dc1736729231b2af85 [_n,_c,_h,jO,jQ,_m,_e,qs,qC,jR,_g,_L,_3,_1,_d,j0,_f,_U,_K,_5,_b,_k] [0x10cf00c3538e43463f32a91d61031e40,0x20f8078d2d44d4369dafaf13bbabb,0x190c2881940345ad2dadb001bac970,0x427985c4516e5cbb2b5ab1de81f420,0x17f438b51cd1a30fc9d48,0x1839dd2419863ceb52640478,-0x107c03c696a26a1b4ed7d789ddd5d8,0x9300a26860d83eff4f99a71f3449c,0xd888b2771b8065b3fd32eccd8,-0x24debb5f9de00ee3183d6dab43332c,0x730fc039e8e3c30d54169970,0x10ce269e48b2109f8641c43ccbde84,0x3e6f1fa9c8c7b37f7595428442,0x93f55cb17f0ca497e75484ec7d60,0x3c63cf9a7fbb844b4c2145ac6a38a,0x15587edc86482bc51a978287cd5f99,0x668fa3e114d277769739c30,0x9300a26860d83eff4f99a71f3449c,0x1c752c77ad0fbfc300adde10c0,0xf178c67ae84a1e316ae8df9d3f88,0x16b616d19aa0389d1a0b3f76bf5220,0x190c2881940345ad2dadb001bac970,-0x107c03c696a26a1b4ed7d789ddd5d8] rfl (by decide +kernel) ⟨b.r0,b.p11,b.n0,G128high1Price,mark0,b.p16,b.p10,gate.crossFour73,hereP,mark1,b.p8,band.xx,boostFee,band.mn,b.p9,G128gapPrice,b.p15,band.cap,cc73,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      ·have hereP:(P:ℚ)=1024:=by exact_mod_cast heq
       have fineP:=band.fine512 (by omega)
       exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,joint,cr,(P:ℚ),sr,xr] 24 0xdff1366d5f749ab680d9b0d4d4664e56f85 [_n,_c,q1,jS,_d,_3,_f,gB,_L,_e,_h,_1,_m,_g,jA,qs,gC,jT,j4,_5,_b,_k] [0x5a8c77828f4e610c6fad8473e7697640,0x20f8078d2d44d4369dafaf13bbabb,0x190c2881940345ad2dadb001bac970,0x1c752c77ad0fbfc300adde10c0,0x17f438b51cd1a30fc9d48,0x15587edc86482bc51a978287cd5f99,0x93f55cb17f0ca497e75484ec7d60,0x9300a26860d83eff4f99a71f3449c,0x1839dd2419863ceb52640478,0x3e6f1fa9c8c7b37f7595428442,0x9300a26860d83eff4f99a71f3449c,0x427985c4516e5cbb2b5ab1de81f420,0x3c63cf9a7fbb844b4c2145ac6a38a,-0x107c03c696a26a1b4ed7d789ddd5d8,0x10ce269e48b2109f8641c43ccbde84,-0x24debb5f9de00ee3183d6dab43332c,0xd888b2771b8065b3fd32eccd8,0x730fc039e8e3c30d54169970,0x668fa3e114d277769739c30,0xf178c67ae84a1e316ae8df9d3f88,0x16b616d19aa0389d1a0b3f76bf5220,0x190c2881940345ad2dadb001bac970,-0x107c03c696a26a1b4ed7d789ddd5d8] rfl (by decide +kernel) ⟨b.r0,b.p11,band.cap,G128high1Price,b.p9,boostFee,b.p15,mark0,band.xx,b.p10,b.n0,band.mn,b.p16,b.p8,hereP,gate.crossFour73,mark1,G128gapPrice,cc73,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      ·have hereP:(P:ℚ)=2048:=by exact_mod_cast heq
       have fineP:=band.fine2048 (by omega)
       exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,joint,cr,(P:ℚ),sr] 23 0xb63cf07a1cd41c4978e1cf4f43bc31 [q1,_m,jS,_s,_d,_F,_h,_f,jU,_n,_Q,_3,gD,_e,_1,jT,_c,j4,_5,_b,_k] [0xbf21fac67526cdeac0815b5c0f6,0xe723a3b8c5119c963f792214,-0x2d384a97276eecb9b22958f8,0x4414bd0be3d83b04b44,0x3f61e8ef0b7432fabe08a2844,0x1011ccba63464ec9b8f8ea529,0x3e336bd8baefb53ded8f8ddc,0x49e134bfd1cd4883be2a92c7e,0x11c4c13ff2172ad96ca09992c,-0x58a374b842d48aea759367778,0x5a70952e4eddd9736452b1f,0x93323061fef912cfc6d6,0x65c4fdcf61835cdb088bc87,0x2241c87ac6832f4354,0x11c4c13ff2172ad96ca09992c,0x226614d6c3849097e74ba0d77,0xce01b3e0cf188de00,0x169c254b93b7765cd914ac7c,0x8806f56c7ccda39c39ffc8a,0xfae03fd9c2551c89bad65c1a,0x10f69d4ae7f764b548f52e3ec,-0x42356d987deb21c6592b3813c] rfl (by decide +kernel) ⟨band.cap,b.p16,G128high1Price,b.p14,b.p9,b.p17,b.n0,b.p15,hereP,b.r0,gate.cross3,boostFee,p0,b.p10,band.mn,G128gapPrice,b.p11,cc73,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,(P:ℚ),joint,cr,sr] 23 0x3bd896e77826d74d9874c713dd8ea9 [_h,_i,_d,_e,_c,_f,_m,_F,_n,_r,_l,_U,_4,qD,_Q,jV,jW,jX,jY,_k,_b] [0x4550cba07688f65d397ea1974d0c,0x3ace202dff9690e6e7d40,0xb0d2c69e68a34477a8b8,0x2e1f3e36fa88ebf8cffc36e5,0x6b64f5606d02ec9158ba7cbc,0x29dbc61df9ea2a45a181ead4,0x6b64f5606d02ec9158ba7cbc,-0x53b78c3bf3d4548b4303d5a8,0xeb8bad937481c980bfd307a,0xa76f1877e7a8a9168607ab5,0x122c48c39ae5795bbf173a28,0x95f5ef82602d57a969eb6d8,0x42338501cb7a6013a310,0x38faab01798b6a1285f4e2e,0x1ffa88465697f841f7f33f0,0x3120eef5c0ec28ed7a28,0x3bb51e975072288,0x37f38f021e49dc8,0x152ec124b23bcebae78,0xca046ac7b3f7216bd72b7668,-0x53b78c3bf3d4548b4303d5a8,0x64beb182d70a9ca5d176acbc] rfl (by decide +kernel) ⟨b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,pp,mn,band.cap,band.cc,fee,gate.cross3,mark1,G128high1Price,G128gapPrice,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,(P:ℚ),joint,cr,xr,sr] 24 0x567909d7bc3d2c01f1453c32dc842f89b0d8d5 [_I,_d,_e,_c,_f,_m,_F,_n,_r,_l,_U,_4,_A,qV,_Q,qE,qW,qq,qr,f0,_k,_b] [0x37364b432a279e667ad07518e283b9c51e40,0x1307d79715e92866a6ddea9c276daa0b8,0x6a085ce02c72b3525b3afdd9cf0f8487,0xb35b6e15ad3701fdc2c9515cb7243328,0x33614b7a7d7504c124a6586a0117e374,0xb35b6e15ad3701fdc2c9515cb7243328,-0x66c296f4faea0982494cb0d4022fc6e8,0x1dda7219396a335bcf22093b230e6b3c,0xcd852de9f5d41304929961a8045f8dd,0x1b5a7d08176c705d588d4b397c7511d0,0x14c67c68044075dfb92baa3c4c020650,0x7e4da111b5e6126ff290b9946e472418,0x5018d7a938e6868c3212dfff518d4e8,0x676e054d294a4b925c2ee9091608,0x3947be478d306facb36a7b48148c044,0x442b2886bc47ce6333b7c03d8900,0x26e2e9fe86d07b82e5f1613dc0,0x12b829cef5a51646155c093ef8,0x744e6d119e9473a66310d0,0x17957fb38e048a411da2e4d13a8,0x527cd2c5bbf6e5dbd450231cd594bad0,-0x66c296f4faea0982494cb0d4022fc6e8,0xaacb13df631dd230612e7d568d519064] rfl (by decide +kernel) ⟨b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,pp,mn,band.cap,band.cc,band.xx,fee,gate.cross3,mark0,p0,p1,G128gapPrice,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · have levels73:P=128∨P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at level;omega
      rcases levels73 with heq|heq|heq|heq|heq
      ·have hereP:(P:ℚ)=128:=by exact_mod_cast heq
       have fineP:=band.fine (by omega)
       cases sel with
       | psi =>
        have mboost:=gain.1.2
        simp only at mboost
        rw[max_eq_left cut] at mboost
        rcases band.wedge73 heq with low73|wedge73|top73
        ·rcases scoreMiddle128x70 band heq with ⟨_,low74⟩|⟨_,low74⟩|⟨lo,_⟩|lo
         ·have payJoinG73p128x338psismall:=duo ⟨96128,0,-261760,59208,71672,-130880,-36920,0,3632,261760,0,0,-37822,0,3547,0,2626⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact JoinG73p128x338psismall⟩
          norm_num[Line53.total,Line53.offset] at payJoinG73p128x338psismall
          exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,(P:ℚ),sr,cr,joint] 23 334139878131633 [_s,_d,_r,qF,_m,_n,_f,_c,_e,_g,_i,_h,_l,_z,_7,qM,f1,_B,_k,_b] [395711492544,200055666,28818021,41215872,778609,-21893560,2736695,9661156,35110344,9661156,24163564,11779200,229159552,105164399,261760,2153776,310447360,1186,106536320,-221949226,35110344] rfl (by decide +kernel) ⟨b.p14,b.p9,pp,boostFee,b.p16,b.r0,b.p15,b.p11,b.p10,b.p8,b.n1,b.n0,mn,gate.short63,cc73,low74,payJoinG73p128x338psismall,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
         ·have payJoinG73p128x338psismall:=duo ⟨96128,0,-261760,59208,71672,-130880,-36920,0,3632,261760,0,0,-37822,0,3547,0,2626⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact JoinG73p128x338psismall⟩
          norm_num[Line53.total,Line53.offset] at payJoinG73p128x338psismall
          exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,joint,cr,(P:ℚ),sr] 23 0xfa02f7b5e7034136d61 [q7,_c,_m,j4,_l,_h,_n,_z,_3,_d,gE,_t,_e,gF,_g,_f,q3,_B,_k,_b] [0x2d1cc1ce937879520,0x4e56ec5c7297a0,7746883419241080,-4827142295236200,466348216186320,0x43095553b37d5,0xa6c8070d592300,603392786904525,57850867903200,0x9ca530ae33ab,6388985082853095,166872000,9099110624159040,0x7b14531463e4c,246451317270,5333312271622980,0x7b14531463e4c,0xa42f779aeacc,0x53a63cc6c3fe40,-4827142295236200,7746883419241080] rfl (by decide +kernel) ⟨low74,b.p11,b.p16,cc73,mn,b.n0,b.r0,gate.short63,boostFee,b.p9,l_Join70G128u147big,pp,b.p10,payJoinG73p128x338psismall,b.p8,b.p15,fine64,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
         ·linarith only[lo,low73]
         ·linarith only[lo,low73]
        ·have payJoinG73p128x338psismall:=duo ⟨96128,0,-261760,59208,71672,-130880,-36920,0,3632,261760,0,0,-37822,0,3547,0,2626⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact JoinG73p128x338psismall⟩
         norm_num[Line53.total,Line53.offset] at payJoinG73p128x338psismall
         exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,(P:ℚ),sr,cr,joint] 23 0x2ebdcc6d776bda62b5bb [_f,_r,_m,_h,qF,gG,_I,_l,_c,_G,_g,f1,_e,_7,gH,_d,_n,_B,_k,_b] [0x817cdaece8465830f,7057034016780608,0x66161cfd35c200,-0x3601e8665b7180,0x1d4adfa2ac72400,546225210390608,1657381376,6439187604387840,0xcbacfb5968b60,0x56cfa38de41380,0x9e66a3583500,0x3bceaf5ab65ac0,674111725728,7057034016780608,0x50325e745e100,396961152544719,0x4854011f4cf490,0x6c03d0ccb6e30,0xe8f742363aaa00,-0x3601e8665b7180,0x56cfa38de41380] rfl (by decide +kernel) ⟨b.p15,pp,b.p16,b.n0,boostFee,l_Join70G128u147big,b.n3,mn,b.p11,gate.short41b,b.p8,payJoinG73p128x338psismall,b.p10,cc73,wedge73,b.p9,b.r0,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
        ·have payJoinG73p128x338psismall:=duo ⟨96128,0,-261760,59208,71672,-130880,-36920,0,3632,261760,0,0,-37822,0,3547,0,2626⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact JoinG73p128x338psismall⟩
         norm_num[Line53.total,Line53.offset] at payJoinG73p128x338psismall
         exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,cr,joint,(P:ℚ),sr] 23 0x31ea2f35dc8f06ec8a9 [_h,_c,_l,_j,_m,j5,_e,gI,_g,_n,_3,q4,_f,_t,_K,_d,f3,_B,_k,_b] [0x56e90fbc269da1c0,9678442251461760,0x5827a56155858,0xe7380941fa40,0xa752b677e80,-967162290969000,0xf23c32e242d5d,447926628771180,40251599430,0x3caa9d3afcb84,0x6df420996335,34770463377795,89259213655800,447926628771180,0x67612262d2580,85913078584080,0x4990fefc99bdf,7852800,4599341872995200,-967162290969000,0x5827a56155858] rfl (by decide +kernel) ⟨b.n0,b.p11,mn,gate.wr72,b.p16,top73,b.p10,payJoinG73p128x338psismall,b.p8,b.r0,boostFee,fine64,b.p15,pp,cc73,b.p9,p0,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
       | aux =>
        have mboost:=gain.1.2
        simp only at mboost
        have payJoinG73p128x338aux:=duo ⟨21293781504,3481619456,-55705911296,14748901168,13104054480,-25078588928,-3770513616,0,5534756257,15037795328,0,3279587072,-12010397648,2915577000,724568288,136729678,156999218⟩ 485929500 ⟨by decide,by decide,by decide,by rw[heq];exact JoinG73p128x338aux⟩
        norm_num[Line53.total,Line53.offset] at payJoinG73p128x338aux
        exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,joint,w2,(P:ℚ),cr,xr,sr] 25 0x3d14f3e5e1c4ae24d [q1,_h,_i,f4,_m,_f,_d,_n,_G,_c,_g,q8,_e,_t,_L,gJ,qc,gK,_B,_k,_b] [0x616a444f2af800,18195732346880,50607328766976,967890208768,293987347500,-2281160737680,4506211853880,6502227499350,285145092210,55705911296,8923085206640,7782504837800,495174868485,4506211853880,0x99327c06ed0,41360727595,47492263445,2358177798515,1210,22003834961920,-2281160737680,8923085206640] rfl (by decide +kernel) ⟨band.cap,b.n0,b.n1,mboost,b.p16,b.p15,b.p9,b.r0,gate.short41b,b.p11,b.p8,band.cc,b.p10,pp,band.xx,boostFee,cc73,payJoinG73p128x338aux,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
       | skip =>
        have mboost:=gain.1.2
        rcases band.wedge73 heq with low73|wedge73|top73
        ·rcases scoreMiddle128x70 band heq with ⟨_,low74⟩|⟨_,low74⟩|⟨lo,_⟩|lo
         ·have payJoinG73p128x338skipfirst:=duo ⟨192256,0,-520704,116764,143588,-260352,-75492,0,8688,520704,0,0,-73362,0,6321,0,5342⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact JoinG73p128x338skipfirst⟩
          norm_num[Line53.total,Line53.offset] at payJoinG73p128x338skipfirst
          exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,cr,joint,(P:ℚ),sr] 23 0x4baaaf4984949 [_i,_e,_n,_c,gL,_z,_f,_3,_h,_m,_l,gM,_U,_t,_d,_g,_K,_B,_b,_k] [1905890418252,46863360,35995100,11191689,138482104,2372,1041408,35995100,3167806,909254656,-89533512,23020260,842931710,392178178,168649200,114336923,93715348,10303968,423853056,138482104,-89533512] rfl (by decide +kernel) ⟨b.n1,b.p10,b.r0,b.p11,payJoinG73p128x338skipfirst,gate.short63,b.p15,boostFee,b.n0,b.p16,mn,low74,band.cap,pp,b.p9,b.p8,cc73,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),trivial⟩
         ·have payJoinG73p128x412skip:=duo ⟨118392192,18188928,-291022848,65975904,79535520,-145511424,-52416288,0,8885753,97389952,0,13559616,-29729969,0,0,3732075,2061747⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact JoinG73p128x412skip⟩
          norm_num[Line53.total,Line53.offset] at payJoinG73p128x412skip
          exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,joint,(P:ℚ),cr,sr,xr] 24 0x6cd54dcf35468d [_m,_n,_e,q7,_h,_j,_f,_l,_w,_s,_g,_c,_8,qi,gN,_L,_d,_B,_k,_b] [7683393542400,-2620814400,327601800,45554400,4869497600,20900851200,24251904,45554400,5395269300,3053409650,9738995200,1988388000,3298795200,444287650,51543675,100,93301875,2338767000,9700761600,-12359809600,3298795200] rfl (by decide +kernel) ⟨b.p16,b.r0,b.p10,low74,b.n0,gate.wr72,b.p15,mn,pp,b.p14,b.p8,b.p11,cc73,boostFee,payJoinG73p128x412skip,band.xx,b.p9,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
         ·linarith only[lo,low73]
         ·linarith only[lo,low73]
        ·have payJoinG73p128x412skip:=duo ⟨118392192,18188928,-291022848,65975904,79535520,-145511424,-52416288,0,8885753,97389952,0,13559616,-29729969,0,0,3732075,2061747⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact JoinG73p128x412skip⟩
         norm_num[Line53.total,Line53.offset] at payJoinG73p128x412skip
         exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,xr,sr,(P:ℚ),cr,joint] 24 0x6ca5a8e614c0bf [_2,_c,_d,_g,qo,gO,_e,_f,_j,qc,_l,_m,_n,_s,gP,_h,_t,_B,_k,_b] [855159554275,93301875,3298795200,2338767000,1988388000,51543675,100,45554400,45554400,24251904,444287650,6916987300,-2620814400,327601800,12782431200,19021475,20900851200,3053409650,9700761600,-15403245600,3298795200] rfl (by decide +kernel) ⟨band.xx,b.p11,b.p9,b.p8,boostFee,payJoinG73p128x412skip,b.p10,b.p15,gate.wr72,cc73,mn,b.p16,b.r0,b.p14,wedge73,b.n0,pp,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
        ·have payJoinG73p128x412skip:=duo ⟨118392192,18188928,-291022848,65975904,79535520,-145511424,-52416288,0,8885753,97389952,0,13559616,-29729969,0,0,3732075,2061747⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact JoinG73p128x412skip⟩
         norm_num[Line53.total,Line53.offset] at payJoinG73p128x412skip
         exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,(P:ℚ),cr,joint,xr,sr] 24 0x6e5fe421f43dd5 [_r,_l,_M,_e,gQ,_g,_j,_n,_f,qG,j5,_m,_D,_h,_d,_A,_c,_B,_k,_b] [41993873632000,3053409650,544793175,444287650,45554400,100,1988388000,24251904,327601800,45554400,51543675,9719973725,-2620814400,76085900,20900851200,2338767000,93301875,3298795200,9700761600,-2620814400,3298795200] rfl (by decide +kernel) ⟨pp,mn,cc73,b.p10,payJoinG73p128x412skip,b.p8,gate.wr72,b.r0,b.p15,boostFee,top73,b.p16,fine64,b.n0,b.p9,band.xx,b.p11,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      ·have hereP:(P:ℚ)=256:=by exact_mod_cast heq
       have fineP:=band.fine256 (by omega)
       have payJoinG73p256x338:=prices ⟨1731899392,300099584,-4801593344,1074685472,1326111200,-2400796672,-657213920,0,44119437,1548093440,0,276301824,-701898516,0,65159508,2704682,48127382⟩  ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact JoinG73p256x338⟩
       norm_num[Line53.total,Line53.offset] at payJoinG73p256x338
       exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,cr,(P:ℚ),joint,xr,sr] 24 0xa88cbb3e8f90cc9 [_e,_c,_J,_d,_h,_j,qH,_g,_A,_n,_m,_P,_f,j2,jw,gR,_B,_k,_b] [308008511449600,25521774000,80601410400,3308957775,68651437500,550483968000,600199168,232214016000,55955888400,101425575,6161380500,-49291044000,11781970125,25521774000,-115756408650,1804776825,150,240079667200,-49291044000,80601410400] rfl (by decide +kernel) ⟨b.p10,b.p11,cc73,b.p9,b.n0,gate.wr72,band.cap,b.p8,band.xx,b.r0,b.p16,band.mn,b.p15,hereP,boostFee,payJoinG73p256x338,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      ·have hereP:(P:ℚ)=512:=by exact_mod_cast heq
       have fineP:=band.fine512 (by omega)
       have payJoinG73p512x338:=prices ⟨107527772848230400,0,-301280646565324800,66558962283745800,84081360998916600,-150640323282662400,-40968810564484600,0,2699205161424491,74777351141520384,0,21556275217216000,-44477084255235782,0,4328095883456650,0,3025407376533900⟩  ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact JoinG73p512x338⟩
       norm_num[Line53.total,Line53.offset] at payJoinG73p512x338
       exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,cr,joint,(P:ℚ),sr] 23 0x29ce49427d73f0fcaf6a7e2ef51 [gS,_c,_d,_m,f6,_n,_g,_f,_1,qC,_h,_s,_j,_3,_K,_U,_e,_B,_b,_k] [0x848a3a2e1bf624cf0b9c1c00,150025538,0x4943235404ec49e46bf08,0x406f748edae26faa4eb5d,-0x2d18a347284224c3fe8f8,0x2c9936f3d7bf000,0x5a31468e50844987fd1f,0x32b6d1b070cb37826ca8c,0x18f9e5b097a88f7ecff84,0x203dacc0ae57356b4493b,-0x9606187cf71090326949c,0x1c2050d303c39960cd4800,0x2b6f3431a0e112b97d300,0x8d8d78db01ef6c28800,0x1ab068a5b9bcc3fffc86,0x2faa6457baab0b72674b,0xbf712dd392394fedd7800,0x18f9e5b097a88f7ecff84,0xdd2ca438cd9f1d6bc0800,0x4943235404ec49e46bf08,-0x5887d778c923377d7bbf8] rfl (by decide +kernel) ⟨payJoinG73p512x338,b.p11,b.p9,b.p16,l_Join70G128u147big,b.r0,b.p8,b.p15,band.mn,hereP,b.n0,b.p14,gate.wr72,boostFee,cc73,band.cap,b.p10,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      ·have hereP:(P:ℚ)=1024:=by exact_mod_cast heq
       have fineP:=band.fine512 (by omega)
       have payJoinG73p1024x338:=prices ⟨1871996560201537536,0,-5251474460037371904,1157787829683142320,1467949400335543632,-2625737230018685952,-714208730518395216,0,47620012528588093,1223886272522319872,0,376870334908574208,-775581318963117776,0,73755347806292022,0,53465871993417936⟩  ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact JoinG73p1024x338⟩
       norm_num[Line53.total,Line53.offset] at payJoinG73p1024x338
       exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,(P:ℚ),cr,sr,joint] 23 0xffd23399b239aae9a74055 [j6,_s,_c,_j,_M,j7,f7,_m,_S,_n,gT,_d,_g,_e,gU,_f,_h,_B,_k,_b] [0x4eff19598d29a7921c00,-0xcab5c3b8da77819bc,0xa1739ecd948aedefe,0x1bd720bed404f0730,0x35e3fbb77def800,0x12585644357ee2f5,0xa49a75e0ed9d228,0x22b7b918cc51ef0,-0x112bba537997178d0,0x54ede3e169ca1b75b,0x225774a6f32e2f1a,1166795673600,0x1894c9b20202fb14e,0x13414395173964ac8,0x98e86a8f79ec6798,50,0x98e86a8f79ec6798,0xab6ceedb69d18e800,0x5434117abfe2d7800,-0xb29f59210e22057ce,0x1bd720bed404f0730] rfl (by decide +kernel) ⟨hereP,b.p14,b.p11,gate.wr72,cc73,boostFee,fineP,b.p16,band.mn,b.r0,l_Join70G128u147big,b.p9,b.p8,b.p10,payJoinG73p1024x338,b.p15,b.n0,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      ·have hereP:(P:ℚ)=2048:=by exact_mod_cast heq
       have fineP:=band.fine2048 (by omega)
       have payjpaygen71G128x308b0:=prices ⟨21875003000,5937503000,-24999997000,5541254825,6958745575,-12500000000,-3429088624,0,50000000000,16411862820,0,50000000200,-3669129847,10,345992010,0,253906890⟩  ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact jpaygen71G128x308b0 hp⟩
       norm_num[Line53.total,Line53.offset] at payjpaygen71G128x308b0
       exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,(P:ℚ),cr,joint,sr,xr] 24 0x11ad487c0da9ad949bac3438a38a723195 [_d,_j,_f,qI,gV,gW,_h,_M,_c,_F,_m,_S,gX,_L,_e,_n,gY,qP,_B,_b,_k] [0x15c62fd7ff088e6ba5c39d655635c8,0x17b587f2de07d15a4c82c7a6302f,0x31e0679a378133c54611c3b800,0x1a5c335fda646bf1695cd78ac800,-0x2fa6da841c7c776e34d270f19688,0xe358475416df3c8408,0x84768afd58e82ef10660,0x88c3afbc61695cd8f794a5e0ac0,0x60dd95f7bcb59aef85741c85d70,0x1f40f7758ae1b4f7e893f6056b4,0x611c67dd78d4a623a4a3ecd2f8c,-0x3e81eeeb15c369efd127ec0ad68,0x3e2be249318e01cf13181537170,0xdc521b5500b2efd3280dd098,0x14039b729b8cd3ca2c5b28a78,0x1a5c335fda646bf1695cd78ac800,0x7d03ddd62b86d3dfa24fd815ad,0x7c417748be7196e5d12020,0x96142e3931557e6c683364697c,0x4ded7e49322cacca005fc404fe00,0x1a3b296eb6e344d867b23a9514e4,-0x3e81eeeb15c369efd127ec0ad68] rfl (by decide +kernel) ⟨b.p9,gate.wr72,b.p15,hereP,payjpaygen71G128x308b0,p0,b.n0,cc73,b.p11,b.p17,b.p16,band.mn,fineP,band.xx,b.p10,b.r0,mark0,boostFee,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,0,x 13,(P:ℚ),joint,cr,xr,sr] 24 0x5fd660b460bf6083b656c5c01fe33c180901 [_I,_h,_d,_c,j8,_m,_n,j9,_r,_l,_U,_4,_A,qV,_Q,qE,qq,f8,qr,f9,_k,_b] [0x9a0cf71d8fa532b317c090fd08cf233838,0x622206fa42400ed932cb7b81b9e68,0x33b14d750f21f2aa94bcf2120098d58,0x7e20a2ff54104ab353b41161d3dd91,0x600b4661046cc8f4a20575ceb327c,0xe7acc55b2aa560f5d7d7d8ddc8ef60,-0xf3ae2e274b32fa146c1887979f5458,0x1802d198411b323d28815d73acc9f,0x108c573d5e7986ecfd21b40fd77ed0,0x12042ec48118d4cae4a404284c7708,0x237bf69f678ed9d79a75801c168fee,0x62854ac195a408eb78abc6a340,0x3c69347e2adaf49a5da81271f03ce,0xbad2816c953c3cde8ad518e9b012,0x2cb237273d67e8c3c65df65ed75de,0x58deb38b7e7295d04fcf695f68,0x9340d03748a5349a0c4bbed8,0x1a336a5dee660daa6d8c6770,0x1537a2da1440594352bff7bf0,0x11b206069a741d2e12d257d8,0x2d95d18662fd7743b2e3d4a64d8a9a,-0x7fd7cb79b5e04999802c9b28badca8,0x8a636e51041303f7332df7dba728fc] rfl (by decide +kernel) ⟨b.n3,b.n0,b.p9,b.p11,b.p13,b.p16,b.r0,b.r3,pp,mn,band.cap,band.cc,band.xx,fee,gate.cross3,mark0,p1,G128high1Price,G128gapPrice,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,0,x 13,(P:ℚ),cr,xr,sr,joint] 24 0xeeb1f084da9acc0c4f4d43a8f [_h,_I,_d,_c,j8,_m,_F,_n,j9,_r,_l,_E,_T,qD,_G,_9,qJ,fa,fb,_k,_b] [0x1bb222a21a03d59afe824b28,0xfacec93b1f6ae6a644,0x388debee4d1ad41d30c,0x53c3add32f43d5d6619,0x7492dc444f2cbff4970,0x21e81db020d345fa5950,-0x307a7938aab8ddf8ec30,0x2abd0fc8a28c234723b,0x1d24b71113cb2ffd25c,0x26c021eddc5f2b67418,0x4e39427377e587d09d0,0xd1f5069fa75218cb6db,0xa8b966396ea547b556,0x525df973069bdf2f2,0xd9dbd9e92cc7a183ca,0x2b550f7c09d938d422,0x51adc52583abd8cb0,0x60d85937ba90,0x5ea0e2a9a0d48,0x2419d92d3a9fbcf043ea,-0x1f866a609a4f3afbbf88,0x255882ad5bc56a84b31c] rfl (by decide +kernel) ⟨b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,pp,mn,band.cc,band.xx,fee,gate.short41b,fine64,p0,c0,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · rcases levels70 with heq|heq|large
      · have hh:(P:ℚ)=128:=by exact_mod_cast heq
        have l_quota70g158h128mid:=prices ⟨27444720445,8722361722,-13484026484,2981182562,3760848180,-6742014742,-1831803643,0,164975483,13484034484,0,100000006000,-2025762747,100,199347461,0,136486545⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact quota70g158h128mid⟩
        norm_num[Line53.total,Line53.offset] at l_quota70g158h128mid
        have l_quota70g158h128top:=prices ⟨27444720445,8722361722,-13484026484,2997079796,3744950946,-6742014742,-1794504737,0,77465158,5000,0,100000006000,-1987180700,100,180212364,9358548,137584622⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact quota70g158h128top⟩
        norm_num[Line53.total,Line53.offset] at l_quota70g158h128top
        rcases scoreMiddle128x70 band heq with ⟨geom0,geom1⟩|⟨geom0,geom1⟩|⟨geom0,geom1⟩|geom0
        ·apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,joint,cr,xr,sr,(P:ℚ),(17 * x 6 / 20)] 25 0x11eff0a6752efa85fb0e60865 [_h,_g,_d,_e,_c,_f,_m,_n,_z,q1,_E,_T,qD,fc,_N,_l,fd,fe,_x,_k,_b,_y] [0x13d315412bbffcac70eb50,0x1aa079bc414dd98e4b0,0x2d835faa39958fc48ac,0x3076a566d56f0e59107,0x1d1e2f3fa78c873ca04,0x38915a09c184b867140,0x1d1e2f3fa78c873ca04,-0x161bf4bf0fde5145128,0x2c37e97e1fbca28a25,0x3cd9d73f7d5f9a640,0x2091927cb06cda12840,0x9a980fa553ba0da04,5792310681767064,0x8019322a0ae0d8544,8779553894304,0x2ec2081e3696109dd0,0x3afa61ce7290be2424,4309490996080,0xa4503bc44e296a23fc0,0x115a61057a984727480,-0x161bf4bf0fde5145128,0x15dc97fecc542a18840,-0xde1e73795469f52a0] rfl (by decide +kernel) ⟨b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,gate.short63,band.cap,band.cc,band.xx,fee,mark0,pp,mn,l_quota70g158h128mid,geom1,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
        ·have hereP:(P:ℚ)=128:=by exact_mod_cast heq
         have fineP:=band.fine (by omega)
         cases sel with
         | psi =>
          have mboost:=gain.1.2
          simp only at mboost
          rw[max_eq_left cut] at mboost
          obtain ⟨modeShift,JShift,⟨jbound,shapeShift⟩,tabShift⟩:=jB72
          cases modeShift
          ·obtain ⟨DShift,hmin,md,sd73,je73,we73,region73⟩:=shapeShift heq
           rw[max_eq_left cut] at sd73
           have jd73:=je73 rfl
           rcases region73 with sa|sa|sa|⟨sa,sb⟩|⟨sa,sb,sc⟩
           ·apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,cr,(P:ℚ),joint,sr,(17 * x 6 / 20)] 24 0xce66a1915bf0a30845 [_i,_d,_c,_J,_l,_w,_h,_g,_j,_e,_m,_n,_f,ff,qb,qi,qj,_u,_k,_b,_v] [0x25e17e4685181e0,19156936818300,612584533364875,714699510878000,0xe4113fb1488,39921602905000,341512016635000,295750280886600,573752941899500,3006934510932,365928037652500,-281893137957000,35236642244625,365928037652500,190000,0x48d0c2920c4e0,6483110887500,839561253037000,0xc437b7abf000,-281893137957000,283212343390000,-0x9cf95fbcc00] rfl (by decide +kernel) ⟨b.n1,b.p9,b.p11,cc73,mn,pp,b.n0,b.p8,gate.wr72,b.p10,b.p16,b.r0,b.p15,l_quota70g158h128mid,geom1,boostFee,sa,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
           ·linarith only[sa,geom0]
           ·have paycommonBillShift73:=tabShift ⟨7424,7424,-20480,4676,5564,-10240,-2748,0,274,20480,0,772707852288,-3112,0,305,0,164⟩ 0 104 ⟨by decide,by decide,by decide,by rw[heq];exact commonBillShift73 .psi⟩
            norm_num[Line53.total,Line53.offset] at paycommonBillShift73
            apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,joint,sr,(P:ℚ),DShift,cr,JShift,(17 * x 6 / 20)] 26 0x1b29d363c4e905dd [q7,_j,_d,_m,_i,qo,_n,_e,_g,fg,ja,_c,jb,fh,_h,_f,_t,fi,fj,_p,_k,_b,_q] [800632224000,492240000,1548911616,311467729125,-144104835000,385144166400,14834500,18013104375,185375998500,300870139500,2627144000,1494937500,372922557000,3666568500,6701604000,2360006476800,185375998500,23266666500,1318716000,64438500,111132672000,-144104835000,150657213000,-5556633600] rfl (by decide +kernel) ⟨geom1,gate.wr72,b.p9,b.p16,b.n1,boostFee,b.r0,b.p10,b.p8,sd73,cc73,b.p11,band.cc,jd73,b.n0,b.p15,pp,sa,paycommonBillShift73,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
           ·linarith only[sb,geom0]
           ·linarith only[geom0,sb]
          ·obtain ⟨DShift,hmin,md,sd73,je73,we73,region73⟩:=shapeShift heq
           rw[max_eq_left cut] at sd73
           have wd73:=we73 rfl
           rw[max_eq_left cut] at wd73
           rcases region73 with sa|sa|sa|⟨sa,sb⟩|⟨sa,sb,sc⟩
           ·apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,(P:ℚ),cr,joint,sr,(17 * x 6 / 20)] 24 0xce66a1915bf0a30845 [_i,_j,_f,_r,_m,_g,_d,_h,_c,_l,fk,_e,_n,_M,qb,qP,qj,_u,_k,_b,_v] [0x25e17e4685181e0,19156936818300,3006934510932,365928037652500,341512016635000,-281893137957000,573752941899500,612584533364875,295750280886600,714699510878000,39921602905000,190000,365928037652500,35236642244625,0xe4113fb1488,0x48d0c2920c4e0,6483110887500,839561253037000,0xc437b7abf000,-281893137957000,283212343390000,-0x9cf95fbcc00] rfl (by decide +kernel) ⟨b.n1,gate.wr72,b.p15,pp,b.p16,b.p8,b.p9,b.n0,b.p11,mn,l_quota70g158h128mid,b.p10,b.r0,cc73,geom1,boostFee,sa,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
           ·linarith only[sa,geom0]
           ·have payJoinG73p128x425bpsidnewD3:=tabShift ⟨29184,29184,-78720,18816,20544,-39360,-10368,0,856,78720,0,80609280,-12162,0,1185,0,384⟩ 661 0 ⟨by decide,by decide,by decide,by rw[heq];exact JoinG73p128x425bpsidnewD3⟩
            norm_num[Line53.total,Line53.offset] at payJoinG73p128x425bpsidnewD3
            apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,sr,DShift,w2,cr,joint,(P:ℚ),(17 * x 6 / 20)] 26 0x66816d6ffeb8cb [qa,_m,_s,jc,_n,_d,_f,gZ,_g,_c,q8,_e,_h,y0,_j,_i,jd,y1,y2,_p,_k,_b,_q] [1517875211000,389180750,-2099136000,666315750,23712000,262392000,4499976000,2663232000,81633500,4548960000,5598528000,52858000,2663232000,34611158400,1009232500,22820928,5514475200,17425375,247000,-292695000,1637376000,-2765451750,2323776000,-81868800] rfl (by decide +kernel) ⟨geom0,b.p16,b.p14,sd73,b.r0,b.p9,b.p15,wd73,b.p8,b.p11,band.cc,b.p10,b.n0,geom1,gate.wr72,b.n1,sa,payJoinG73p128x425bpsidnewD3,hereP,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
           ·linarith only[sb,geom0]
           ·linarith only[sb,geom0]
          ·simp only[JFee72] at jbound
           have payJoinG73p128x338jpsiz:=tabShift ⟨230101321856,34793383680,-916998956544,224381111684,234118366588,-458499478272,-5720210172,0,98658987057,295438339840,0,114199078208,-262367291019,0,37222950146,0,4336621127⟩ 0 0 (liftJetPrice73 ⟨by decide,by decide,by decide,by rw[heq];exact JoinG73p128x338jpsiz⟩)
           norm_num[Line53.total,Line53.offset] at payJoinG73p128x338jpsiz
           apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,(P:ℚ),sr,joint,cr,(17 * x 6 / 20)] 24 0x3e2509ae9831139397d [_i,_I,_g,_m,qF,_s,qk,_f,_e,qb,_n,_h,_c,_d,_V,y3,qu,_u,_k,_b,_v] [0x1d3795cb04a777630,7393688740462240,887960350061180,0xba125eae21e24,-532259163827000,0xdcdf1aa92b4,0x442905e49d740,0xd003126a6f0,0x9fb0d97d5182c,0x9fb0d97d5182c,0x758e5b1182800,66532395478375,0x4f869bf64d1120,0xc93310a13d3c0,0xba2a10e6c15fd,690612909399000,14000,-0x905f65a5ca698,984435385246000,-0x626a69cad4278,0x5948397319160,-49221769262300] rfl (by decide +kernel) ⟨b.n1,b.n3,b.p8,b.p16,boostFee,b.p14,gate.highPeak72,b.p15,b.p10,geom1,b.r0,b.n0,b.p11,b.p9,cc73,payJoinG73p128x338jpsiz,hereP,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
         | aux =>
          have mboost:=gain.1.2
          simp only at mboost
          have payJoinG73p128x351aux:=duo ⟨577280,577280,-1786880,461260,432180,-893440,-116020,0,187225,1786880,0,158080,-398276,97812,25235,2104,5166⟩ 16302 ⟨by decide,by decide,by decide,by rw[heq];exact JoinG73p128x351aux⟩
          norm_num[Line53.total,Line53.offset] at payJoinG73p128x351aux
          apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,joint,w2,(P:ℚ),sr,xr,cr,(17 * x 6 / 20)] 26 0x59ec8789e63a7d [_g,_n,qa,q7,_s,_f,_d,_c,f4,_i,_m,_t,_e,_j,_3,_h,_L,qv,y4,_p,_k,_b,_q] [6520737984000,4417069500,158230875,5818082000,8487680000,272431500,3013092500,4120708625,5049993000,77434500,5623532800,-1265847000,3308023500,3013092500,19923712,12269250,31026265600,4997000,889318750,9500,1429504000,-1538278500,2190985000,-71475200] rfl (by decide +kernel) ⟨b.p8,b.r0,geom0,geom1,b.p14,b.p15,b.p9,b.p11,mboost,b.n1,b.p16,pp,b.p10,gate.wr72,boostFee,b.n0,band.xx,cc73,payJoinG73p128x351aux,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
         | skip =>
          have mboost:=gain.1.2
          obtain ⟨modeShift,JShift,⟨jbound,shapeShift⟩,tabShift⟩:=jB72
          cases modeShift
          ·obtain ⟨DShift,hmin,md,sd73,je73,we73,region73⟩:=shapeShift heq
           rw[max_eq_left cut] at sd73
           have jd73:=je73 rfl
           rcases region73 with sa|sa|sa|⟨sa,sb⟩|⟨sa,sb,sc⟩
           ·apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,cr,(P:ℚ),joint,sr,(17 * x 6 / 20)] 24 0xce66a1915bf0a30845 [_i,_d,_c,_J,_l,_w,_h,_g,_j,_e,_m,_n,_f,ff,qb,qi,qj,_u,_k,_b,_v] [0x25e17e4685181e0,19156936818300,612584533364875,714699510878000,0xe4113fb1488,39921602905000,341512016635000,295750280886600,573752941899500,3006934510932,365928037652500,-281893137957000,35236642244625,365928037652500,190000,0x48d0c2920c4e0,6483110887500,839561253037000,0xc437b7abf000,-281893137957000,283212343390000,-0x9cf95fbcc00] rfl (by decide +kernel) ⟨b.n1,b.p9,b.p11,cc73,mn,pp,b.n0,b.p8,gate.wr72,b.p10,b.p16,b.r0,b.p15,l_quota70g158h128mid,geom1,boostFee,sa,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
           ·linarith only[sa,geom0]
           ·have paycommonBillShift73:=tabShift ⟨7424,7424,-20480,4676,5564,-10240,-2748,0,274,20480,0,772707852288,-3112,0,305,0,164⟩ 0 104 ⟨by decide,by decide,by decide,by rw[heq];exact commonBillShift73 .skip⟩
            norm_num[Line53.total,Line53.offset] at paycommonBillShift73
            apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,joint,sr,(P:ℚ),DShift,cr,JShift,(17 * x 6 / 20)] 26 0x1b29d363c4e905dd [q7,_j,_d,_m,_i,qo,_n,_e,_g,fg,ja,_c,jb,fh,_h,_f,_t,fi,fj,_p,_k,_b,_q] [800632224000,492240000,1548911616,311467729125,-144104835000,385144166400,14834500,18013104375,185375998500,300870139500,2627144000,1494937500,372922557000,3666568500,6701604000,2360006476800,185375998500,23266666500,1318716000,64438500,111132672000,-144104835000,150657213000,-5556633600] rfl (by decide +kernel) ⟨geom1,gate.wr72,b.p9,b.p16,b.n1,boostFee,b.r0,b.p10,b.p8,sd73,cc73,b.p11,band.cc,jd73,b.n0,b.p15,pp,sa,paycommonBillShift73,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
           ·linarith only[sb,geom0]
           ·linarith only[geom0,sb]
          ·simp only[JFee72] at jbound
           have payJoinG73p128x351jskipd:=tabShift ⟨30080,30080,-73216,17248,19360,-36608,-12832,0,2537,43136,0,0,-8055,0,0,958,557⟩ 0 84 (liftJetPrice73 ⟨by decide,by decide,by decide,by rw[heq];exact JoinG73p128x351jskipd⟩)
           norm_num[Line53.total,Line53.offset] at payJoinG73p128x351jskipd
           apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,(P:ℚ),sr,xr,joint,cr,JShift,(17 * x 6 / 20)] 26 5160249016631485 [_e,_d,_r,_h,qF,_j,_T,_f,je,_g,_m,_l,_i,qa,_n,_c,y5,fl,y6,_p,_k,_b,_q] [637655200000,368740000,763533000,398311250,6051129600,6614375,4081792,11376250,368740000,1024480000,769772000,-451192000,69991250,846844800,390045125,56399000,995368000,60253750,3990000,47500,292864000,-451192000,409640000,-14643200] rfl (by decide +kernel) ⟨b.p10,b.p9,pp,b.n0,boostFee,gate.wr72,band.xx,b.p15,geom1,b.p8,b.p16,mn,b.n1,geom0,b.r0,b.p11,cc73,jbound,payJoinG73p128x351jskipd,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
          ·simp only[JFee72] at jbound
           have payJoinG73p128x338jskipz:=tabShift ⟨264894705536,34793383680,-916998956544,224381111684,234118366588,-458499478272,-5720210172,0,98658987057,295438339840,0,96802386368,-262367291019,0,37222950146,0,4336621127⟩ 0 0 (liftJetPrice73 ⟨by decide,by decide,by decide,by rw[heq];exact JoinG73p128x338jskipz⟩)
           norm_num[Line53.total,Line53.offset] at payJoinG73p128x338jskipz
           apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,joint,cr,sr,(P:ℚ),(17 * x 6 / 20)] 24 0x1451be17eb631d3a129 [_c,_d,q7,_e,_n,_f,_i,_s,_h,qk,_E,_m,y7,_g,jf,y8,y9,_u,_k,_b,_v] [0xd295dd8f64f9f300,0x417a54f3f5308,0x3c0ceb348c17d,605648596672000,894801376778500,23088222434175,894801376778500,0x7ad20ede3e000,0x87d5c702570e,6980187983229440,4647517438848,0x5bc5adf58731,-0xa7fd2a5f9bf8,4445036655175,0x3c3a6ba0f850c,441752998400,4100,-340189141112750,345958697241600,-334058016076550,459981278952200,-0xfbb7d434700] rfl (by decide +kernel) ⟨b.p11,b.p9,geom1,b.p10,b.r0,b.p15,b.n1,b.p14,b.n0,gate.highPeak72,band.cc,b.p16,boostFee,b.p8,cc73,payJoinG73p128x338jskipz,hereP,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
        ·have hereP:(P:ℚ)=128:=by exact_mod_cast heq
         have fineP:=band.fine (by omega)
         cases sel with
         | psi =>
          have mboost:=gain.1.2
          simp only at mboost
          rw[max_eq_left cut] at mboost
          obtain ⟨modeShift,JShift,⟨jbound,shapeShift⟩,tabShift⟩:=jB72
          cases modeShift
          ·obtain ⟨DShift,hmin,md,sd73,je73,we73,region73⟩:=shapeShift heq
           rw[max_eq_left cut] at sd73
           have jd73:=je73 rfl
           rcases region73 with sa|sa|sa|⟨sa,sb⟩|⟨sa,sb,sc⟩
           ·linarith only[geom0,sa]
           ·apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,sr,(P:ℚ),cr,joint,xr,(17 * x 6 / 20)] 25 0x3361081d4201b8317b9 [_e,_W,_d,_g,_c,_l,_h,_f,qz,_j,_w,fm,_L,q2,_m,_i,_8,_n,_x,_k,_b,_y] [0x3c2fecfb7478c80,0x54114975c4030,0x64fb050cf86fd,0x8b721d091f184,0x8333d9b816f50,0xa2d8e4e7b8b80,0x9f1ec9cc41d3,0x433eee9bce520,0x54114975c4030,26141078180000,0xaf06d0db550,0x498ab052987c0,760000,1778124120000,29687500,-0x3f4a165f43860,76627747273200,29436760040000,0x7e942cbe870c,862974334976000,-0x3f4a165f43860,0x40bd0911c0b80,-43148716748800] rfl (by decide +kernel) ⟨b.p10,sa,b.p9,b.p8,b.p11,mn,b.n0,b.p15,boostFee,gate.wr72,pp,l_quota70g158h128top,band.xx,fine64,b.p16,b.n1,cc73,b.r0,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
           ·have paycommonBillShift73:=tabShift ⟨7424,7424,-20480,4676,5564,-10240,-2748,0,274,20480,0,772707852288,-3112,0,305,0,164⟩ 0 104 ⟨by decide,by decide,by decide,by rw[heq];exact commonBillShift73 .psi⟩
            norm_num[Line53.total,Line53.offset] at paycommonBillShift73
            apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,(P:ℚ),cr,sr,JShift,DShift,joint,(17 * x 6 / 20)] 26 6059861017106485 [_c,_r,_j,_m,_E,_i,_g,j7,_e,_h,qK,fn,_M,_f,_n,q6,_d,qL,fp,_p,_k,_b,_q] [3883246080,1154559000,71508780,4795392,-446145000,11403420,1192396800,931486500,38380,573919500,7306521600,20748000,8141120,4524660,573919500,55768125,984480,964296375,4085760,199500,344064000,-446145000,466431000,-17203200] rfl (by decide +kernel) ⟨b.p11,pp,gate.wr72,b.p16,band.cc,b.n1,b.p8,boostFee,b.p10,b.n0,jd73,sd73,cc73,b.p15,b.r0,geom0,b.p9,sa,paycommonBillShift73,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
           ·apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,xr,joint,cr,(P:ℚ),sr,DShift,(17 * x 6 / 20)] 26 0x335fe0c02dab885e0f9 [_d,_2,_f,_h,q4,_i,fq,_n,_g,_j,_l,_m,fr,_X,fs,_c,_e,_6,ft,_p,_k,_b,_q] [0x175bb1c89597b80,0x8b721d091f184,1778124120000,0x54114975c4030,0x433eee9bce520,29687500,76627747273200,760000,0x7e942cbe870c,0x8333d9b816f50,0xaf06d0db550,0x9f1ec9cc41d3,-0x3f4a165f43860,26141078180000,0x64fb050cf86fd,548962641780000,0xa2d8e4e7b8b80,0x54114975c4030,0xb21c5ea54d80,29436760040000,862974334976000,-0x3f4a165f43860,0x40bd0911c0b80,-43148716748800] rfl (by decide +kernel) ⟨b.p9,band.xx,b.p15,b.n0,fine64,b.n1,l_quota70g158h128top,b.r0,b.p8,gate.wr72,mn,b.p16,sd73,sb,sa,b.p11,b.p10,pp,cc73,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
           ·apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,sr,DShift,cr,joint,(P:ℚ),xr,(17 * x 6 / 20)] 26 0x3363fc31bc79167eff9 [jc,fu,_m,_Y,_g,_j,_d,_Z,_c,_e,_i,_h,_f,_4,ql,_N,q9,_n,q2,_p,_k,_b,_q] [0x9acab9d0845ce80,26141078180000,760000,-0x3f4a165f43860,0x64fb050cf86fd,0x8333d9b816f50,0xaf06d0db550,0x8b721d091f184,0xac81ad9c52f3,0xa2d8e4e7b8b80,0x54114975c4030,76627747273200,0x433eee9bce520,0x54114975c4030,0xd62e3d01120,1778124120000,0x7c90cf650900,548962641780000,0x7e942cbe870c,29687500,862974334976000,-0x3f4a165f43860,0x40bd0911c0b80,-43148716748800] rfl (by decide +kernel) ⟨sd73,l_quota70g158h128top,b.p16,sb,b.p8,gate.wr72,b.p9,sc,b.p11,b.p10,b.n1,b.n0,b.p15,band.cc,band.xx,pp,sa,b.r0,fine64,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
          ·obtain ⟨DShift,hmin,md,sd73,je73,we73,region73⟩:=shapeShift heq
           rw[max_eq_left cut] at sd73
           have wd73:=we73 rfl
           rw[max_eq_left cut] at wd73
           rcases region73 with sa|sa|sa|⟨sa,sb⟩|⟨sa,sb,sc⟩
           ·linarith only[geom0,sa]
           ·apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,xr,sr,(P:ℚ),joint,cr,(17 * x 6 / 20)] 25 0x3361081d4201b8317b9 [_2,_i,qo,_t,q2,_c,_f,_j,_d,_h,ya,_l,_W,_m,ja,_g,_n,_e,_x,_k,_b,_y] [0x3c2fecfb7478c80,1778124120000,76627747273200,26141078180000,0x498ab052987c0,29687500,0xa2d8e4e7b8b80,0x54114975c4030,0xaf06d0db550,0x8b721d091f184,0x433eee9bce520,760000,0x9f1ec9cc41d3,0x64fb050cf86fd,-0x3f4a165f43860,29436760040000,0x8333d9b816f50,0x7e942cbe870c,0x54114975c4030,862974334976000,-0x3f4a165f43860,0x40bd0911c0b80,-43148716748800] rfl (by decide +kernel) ⟨band.xx,b.n1,boostFee,pp,fine64,b.p11,b.p15,gate.wr72,b.p9,b.n0,l_quota70g158h128top,mn,sa,b.p16,cc73,b.p8,b.r0,b.p10,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
           ·have payJoinG73p128x425bpsidnewD3:=tabShift ⟨29184,29184,-78720,18816,20544,-39360,-10368,0,856,78720,0,80609280,-12162,0,1185,0,384⟩ 661 0 ⟨by decide,by decide,by decide,by rw[heq];exact JoinG73p128x425bpsidnewD3⟩
            norm_num[Line53.total,Line53.offset] at payJoinG73p128x425bpsidnewD3
            apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,cr,joint,DShift,w2,(P:ℚ),sr,(17 * x 6 / 20)] 26 0x199f5f0abdcf7549 [_e,_c,_d,_m,_s,_H,_i,_g,_n,jg,q4,yb,_h,yc,jh,_j,_f,fw,fx,_p,_k,_b,_q] [37010432640000,170446848000,358305792000,287998464000,-134344704000,42449617625,3382912000,352926412800,291133440000,16793088000,1115224000,389180750,5224544000,2215114137600,15808000,39683312000,1460539392,170446848000,1517568000,-18732480000,104792064000,-176794321625,148721664000,-5239603200] rfl (by decide +kernel) ⟨b.p10,b.p11,b.p9,b.p16,b.p14,band.cc,b.n1,b.p8,b.r0,sa,fine64,wd73,b.n0,payJoinG73p128x425bpsidnewD3,geom1,gate.wr72,b.p15,sd73,hereP,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
           ·apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,DShift,cr,joint,(P:ℚ),xr,sr,(17 * x 6 / 20)] 26 0x335fe0c02dab885e0f9 [_g,fy,_m,_X,_j,_i,_n,yd,_f,_L,_6,_d,_c,_D,_e,_l,_h,ji,jf,_p,_b,_k,_q] [0x175bb1c89597b80,0x8333d9b816f50,548962641780000,-0x3f4a165f43860,0x64fb050cf86fd,0xaf06d0db550,76627747273200,0x7e942cbe870c,760000,0x54114975c4030,1778124120000,0xb21c5ea54d80,0x8b721d091f184,0xa2d8e4e7b8b80,29687500,0x54114975c4030,0x9f1ec9cc41d3,0x433eee9bce520,26141078180000,29436760040000,862974334976000,0x40bd0911c0b80,-0x3f4a165f43860,-43148716748800] rfl (by decide +kernel) ⟨b.p8,sa,b.p16,sb,gate.wr72,b.n1,b.r0,l_quota70g158h128top,b.p15,band.xx,pp,b.p9,b.p11,fine64,b.p10,mn,b.n0,sd73,cc73,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
           ·apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,xr,DShift,(P:ℚ),sr,cr,joint,(17 * x 6 / 20)] 26 0x3363fc31bc79167eff9 [_j,_f,_n,_2,q9,_Y,_t,ye,_c,_i,_Z,_m,_g,_h,_d,jb,yf,yg,_e,_p,_k,_b,_q] [0x9acab9d0845ce80,0xaf06d0db550,0x54114975c4030,0x7e942cbe870c,1778124120000,548962641780000,0x64fb050cf86fd,0x7c90cf650900,26141078180000,0xa2d8e4e7b8b80,76627747273200,0xac81ad9c52f3,-0x3f4a165f43860,0x8333d9b816f50,0x433eee9bce520,0x8b721d091f184,0xd62e3d01120,760000,29687500,0x54114975c4030,862974334976000,-0x3f4a165f43860,0x40bd0911c0b80,-43148716748800] rfl (by decide +kernel) ⟨gate.wr72,b.p15,b.r0,band.xx,sa,sb,pp,sd73,b.p11,b.n1,sc,b.p16,b.p8,b.n0,b.p9,band.cc,l_quota70g158h128top,fine64,b.p10,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
          ·simp only[JFee72] at jbound
           have payJoinG73p128x338jpsiz:=tabShift ⟨230101321856,34793383680,-916998956544,224381111684,234118366588,-458499478272,-5720210172,0,98658987057,295438339840,0,114199078208,-262367291019,0,37222950146,0,4336621127⟩ 0 0 (liftJetPrice73 ⟨by decide,by decide,by decide,by rw[heq];exact JoinG73p128x338jpsiz⟩)
           norm_num[Line53.total,Line53.offset] at payJoinG73p128x338jpsiz
           apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,joint,cr,(P:ℚ),sr,(17 * x 6 / 20)] 24 0xbc6d597b9cf624d6a9 [_e,_j,_i,_n,_c,yh,_m,_s,yi,_f,_h,_d,_E,_3,_g,q6,qw,_u,_b,_k,_v] [0x91afc6f934e92b00,523238079042500,2690667990912,0x505339c789680,0xbc961e2c44f,666581213413000,369297924800000,-0x5e4b0f162278,90799075368750,2500,523238079042500,0xf793ca0c86300,613954989126125,61661866910625,2710388204375,614742979079500,31456203968000,-0xbc2b304cb3ce,0xaf94846f4000,0xff177f91fe88,-0xb0dfddb841a6,-9652620595200] rfl (by decide +kernel) ⟨b.p10,gate.wr72,b.n1,b.r0,b.p11,geom1,b.p16,b.p14,payJoinG73p128x338jpsiz,b.p15,b.n0,b.p9,band.cc,boostFee,b.p8,geom0,hereP,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
         | aux =>
          have mboost:=gain.1.2
          simp only at mboost
          have payJoinG73p128x352aux:=duo ⟨7770415360,7770415360,-23798785920,6210230580,5689162380,-11899392960,-1560184780,0,2368665290,7965868160,0,2064488800,-5202438649,1256452218,307340755,56743061,73523989⟩ 209408703 ⟨by decide,by decide,by decide,by rw[heq];exact JoinG73p128x352aux⟩
          norm_num[Line53.total,Line53.offset] at payJoinG73p128x352aux
          apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,cr,(P:ℚ),joint,sr,xr,w2,(17 * x 6 / 20)] 26 0xf49de8ab288d5799 [_J,_e,_d,jj,qi,_m,_L,_i,yj,_g,_h,_n,_c,yk,_w,_H,_j,_f,_p,_k,_b,_q] [0x92b7df1850180,438859593500,2089788982500,2869478091125,1991467040000,9190498625,-891073267000,7092882625,3901066160800,500,3111129299500,21707881441600,111384158375,3556665933000,52352175750,1940912264250,76653364500,13966129632,2089788982500,0xe94f14d000,-891073267000,1552557645000,-50102707200] rfl (by decide +kernel) ⟨cc73,b.p10,b.p9,geom1,boostFee,b.p16,band.xx,b.n1,payJoinG73p128x352aux,b.p8,b.n0,b.r0,b.p11,mboost,pp,band.cc,gate.wr72,b.p15,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
         | skip =>
          have mboost:=gain.1.2
          obtain ⟨modeShift,JShift,⟨jbound,shapeShift⟩,tabShift⟩:=jB72
          cases modeShift
          ·obtain ⟨DShift,hmin,md,sd73,je73,we73,region73⟩:=shapeShift heq
           rw[max_eq_left cut] at sd73
           have jd73:=je73 rfl
           rcases region73 with sa|sa|sa|⟨sa,sb⟩|⟨sa,sb,sc⟩
           ·linarith only[geom0,sa]
           ·apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,sr,(P:ℚ),cr,joint,xr,(17 * x 6 / 20)] 25 0x3361081d4201b8317b9 [_e,_W,_d,_g,_c,_l,_h,_f,qz,_j,_w,fm,_L,q2,_m,_i,_8,_n,_x,_k,_b,_y] [0x3c2fecfb7478c80,0x54114975c4030,0x64fb050cf86fd,0x8b721d091f184,0x8333d9b816f50,0xa2d8e4e7b8b80,0x9f1ec9cc41d3,0x433eee9bce520,0x54114975c4030,26141078180000,0xaf06d0db550,0x498ab052987c0,760000,1778124120000,29687500,-0x3f4a165f43860,76627747273200,29436760040000,0x7e942cbe870c,862974334976000,-0x3f4a165f43860,0x40bd0911c0b80,-43148716748800] rfl (by decide +kernel) ⟨b.p10,sa,b.p9,b.p8,b.p11,mn,b.n0,b.p15,boostFee,gate.wr72,pp,l_quota70g158h128top,band.xx,fine64,b.p16,b.n1,cc73,b.r0,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
           ·have paycommonBillShift73:=tabShift ⟨7424,7424,-20480,4676,5564,-10240,-2748,0,274,20480,0,772707852288,-3112,0,305,0,164⟩ 0 104 ⟨by decide,by decide,by decide,by rw[heq];exact commonBillShift73 .skip⟩
            norm_num[Line53.total,Line53.offset] at paycommonBillShift73
            apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,(P:ℚ),cr,sr,JShift,DShift,joint,(17 * x 6 / 20)] 26 6059861017106485 [_c,_r,_j,_m,_E,_i,_g,j7,_e,_h,qK,fn,_M,_f,_n,q6,_d,qL,fp,_p,_k,_b,_q] [3883246080,1154559000,71508780,4795392,-446145000,11403420,1192396800,931486500,38380,573919500,7306521600,20748000,8141120,4524660,573919500,55768125,984480,964296375,4085760,199500,344064000,-446145000,466431000,-17203200] rfl (by decide +kernel) ⟨b.p11,pp,gate.wr72,b.p16,band.cc,b.n1,b.p8,boostFee,b.p10,b.n0,jd73,sd73,cc73,b.p15,b.r0,geom0,b.p9,sa,paycommonBillShift73,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
           ·apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,xr,joint,cr,(P:ℚ),sr,DShift,(17 * x 6 / 20)] 26 0x335fe0c02dab885e0f9 [_d,_2,_f,_h,q4,_i,fq,_n,_g,_j,_l,_m,fr,_X,fs,_c,_e,_6,ft,_p,_k,_b,_q] [0x175bb1c89597b80,0x8b721d091f184,1778124120000,0x54114975c4030,0x433eee9bce520,29687500,76627747273200,760000,0x7e942cbe870c,0x8333d9b816f50,0xaf06d0db550,0x9f1ec9cc41d3,-0x3f4a165f43860,26141078180000,0x64fb050cf86fd,548962641780000,0xa2d8e4e7b8b80,0x54114975c4030,0xb21c5ea54d80,29436760040000,862974334976000,-0x3f4a165f43860,0x40bd0911c0b80,-43148716748800] rfl (by decide +kernel) ⟨b.p9,band.xx,b.p15,b.n0,fine64,b.n1,l_quota70g158h128top,b.r0,b.p8,gate.wr72,mn,b.p16,sd73,sb,sa,b.p11,b.p10,pp,cc73,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
           ·apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,sr,DShift,cr,joint,(P:ℚ),xr,(17 * x 6 / 20)] 26 0x3363fc31bc79167eff9 [jc,fu,_m,_Y,_g,_j,_d,_Z,_c,_e,_i,_h,_f,_4,ql,_N,q9,_n,q2,_p,_k,_b,_q] [0x9acab9d0845ce80,26141078180000,760000,-0x3f4a165f43860,0x64fb050cf86fd,0x8333d9b816f50,0xaf06d0db550,0x8b721d091f184,0xac81ad9c52f3,0xa2d8e4e7b8b80,0x54114975c4030,76627747273200,0x433eee9bce520,0x54114975c4030,0xd62e3d01120,1778124120000,0x7c90cf650900,548962641780000,0x7e942cbe870c,29687500,862974334976000,-0x3f4a165f43860,0x40bd0911c0b80,-43148716748800] rfl (by decide +kernel) ⟨sd73,l_quota70g158h128top,b.p16,sb,b.p8,gate.wr72,b.p9,sc,b.p11,b.p10,b.n1,b.n0,b.p15,band.cc,band.xx,pp,sa,b.r0,fine64,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
          ·simp only[JFee72] at jbound
           have payJoinG73p128x352jskipd:=tabShift ⟨177263177,177263177,-432076910,102297408,113741047,-216038455,-74965769,0,13854308,158082542,0,0,-47745035,0,0,5566088,3320919⟩ 0 579250 (liftJetPrice73 ⟨by decide,by decide,by decide,by rw[heq];exact JoinG73p128x352jskipd⟩)
           norm_num[Line53.total,Line53.offset] at payJoinG73p128x352jskipd
           apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,cr,(P:ℚ),sr,xr,JShift,joint,(17 * x 6 / 20)] 26 0x11c26fedbfb0bc05 [_e,_f,_c,_n,_J,qN,_m,_A,_h,_w,_d,_i,_j,_l,jk,_g,yl,ym,_p,_k,_b,_q] [0x81c2a50b9818,92255953500,92255953500,247839104000,13918899125,13854308000,1660459500,-111351193000,2783044000,1504086585700,97447915000,189688247375,210925875850,1014243694,17721720000,1158500000,192163507500,158082542000,2000,72770848000,-111351193000,102297408000,-3638542400] rfl (by decide +kernel) ⟨b.p10,b.p15,b.p11,b.r0,cc73,boostFee,b.p16,band.xx,b.n0,pp,b.p9,b.n1,gate.wr72,mn,jbound,b.p8,geom1,payJoinG73p128x352jskipd,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
          ·simp only[JFee72] at jbound
           have payJoinG73p128x338jskipz:=tabShift ⟨264894705536,34793383680,-916998956544,224381111684,234118366588,-458499478272,-5720210172,0,98658987057,295438339840,0,96802386368,-262367291019,0,37222950146,0,4336621127⟩ 0 0 (liftJetPrice73 ⟨by decide,by decide,by decide,by rw[heq];exact JoinG73p128x338jskipz⟩)
           norm_num[Line53.total,Line53.offset] at payJoinG73p128x338jskipz
           apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,sr,(P:ℚ),joint,cr,(17 * x 6 / 20)] 24 0xbc6d58dd6421c51ea9 [_j,_f,qz,_i,_s,jj,_e,_m,q8,_c,_n,fz,_d,_h,_g,q6,jl,_u,_k,_b,_v] [0x91afc6f934e92b00,2690667990912,523238079042500,2710388204375,0x505339c789680,90799075368750,369297924800000,523238079042500,-0x5e4b0f162278,61661866910625,666581213413000,0xbc961e2c44f,2500,613954989126125,0xf2a2036988700,614742979079500,31456203968000,-0xbc2b304cb3ce,0xaf94846f4000,-0xb0dfddb841a6,0xff177f91fe88,-9652620595200] rfl (by decide +kernel) ⟨gate.wr72,b.p15,boostFee,b.n1,b.p14,geom1,b.p10,b.p16,band.cc,b.p11,b.r0,payJoinG73p128x338jskipz,b.p9,b.n0,b.p8,geom0,hereP,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
        ·have hereP:(P:ℚ)=128:=by exact_mod_cast heq
         have fineP:=band.fine (by omega)
         cases sel with
         | psi =>
          have mboost:=gain.1.2
          simp only at mboost
          rw[max_eq_left cut] at mboost
          obtain ⟨modeShift,JShift,⟨jbound,shapeShift⟩,tabShift⟩:=jB72
          cases modeShift
          ·obtain ⟨DShift,hmin,md,sd73,je73,we73,region73⟩:=shapeShift heq
           rw[max_eq_left cut] at sd73
           have jd73:=je73 rfl
           rcases region73 with sa|sa|sa|⟨sa,sb⟩|⟨sa,sb,sc⟩
           ·linarith only[sa,geom0]
           ·apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,(P:ℚ),xr,joint,cr,sr,(17 * x 6 / 20)] 25 0x3361081d4201b8317b9 [_r,_0,_i,_W,_f,_d,_m,_D,_n,jm,_c,_l,_V,_h,_e,qG,_j,_g,_x,_k,_b,_y] [0x3c2fecfb7478c80,0x498ab052987c0,1778124120000,76627747273200,0x64fb050cf86fd,0x54114975c4030,0x8b721d091f184,-0x3f4a165f43860,29687500,0x7e942cbe870c,760000,0xa2d8e4e7b8b80,0x9f1ec9cc41d3,29436760040000,0x433eee9bce520,0x54114975c4030,26141078180000,0xaf06d0db550,0x8333d9b816f50,862974334976000,-0x3f4a165f43860,0x40bd0911c0b80,-43148716748800] rfl (by decide +kernel) ⟨pp,band.xx,b.n1,sa,b.p15,b.p9,b.p16,fine64,b.r0,l_quota70g158h128top,b.p11,mn,cc73,b.n0,b.p10,boostFee,gate.wr72,b.p8,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
           ·have paycommonBillShift73:=tabShift ⟨7424,7424,-20480,4676,5564,-10240,-2748,0,274,20480,0,772707852288,-3112,0,305,0,164⟩ 0 104 ⟨by decide,by decide,by decide,by rw[heq];exact commonBillShift73 .psi⟩
            norm_num[Line53.total,Line53.offset] at paycommonBillShift73
            apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,cr,joint,DShift,sr,(P:ℚ),JShift,(17 * x 6 / 20)] 26 6059875130611765 [_n,_c,_O,_H,_d,_g,jg,_i,fA,_m,_N,_f,_e,_j,_h,fB,jn,fC,fD,_p,_k,_b,_q] [5647434240,55768125,1154559000,984480,11403420,964296375,931486500,4085760,1192396800,38380,-446145000,71508780,573919500,573919500,4795392,7306521600,199500,4524660,8141120,20748000,344064000,-446145000,466431000,-17203200] rfl (by decide +kernel) ⟨b.r0,b.p11,geom0,band.cc,b.p9,b.p8,sa,b.n1,boostFee,b.p16,pp,b.p15,b.p10,gate.wr72,b.n0,paycommonBillShift73,cc73,sd73,jd73,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
           ·apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,(P:ℚ),xr,sr,DShift,joint,cr,(17 * x 6 / 20)] 26 0x335fe0c02dab885e0f9 [_h,_r,_e,_d,_0,_n,_X,_c,fE,_9,_i,_m,jo,_j,fF,_l,_f,_g,jp,_p,_k,_b,_q] [0x175bb1c89597b80,0x433eee9bce520,0xb21c5ea54d80,0x54114975c4030,0x8b721d091f184,1778124120000,0x7e942cbe870c,0x64fb050cf86fd,0xa2d8e4e7b8b80,26141078180000,29687500,76627747273200,-0x3f4a165f43860,548962641780000,0xaf06d0db550,760000,0x9f1ec9cc41d3,0x54114975c4030,0x8333d9b816f50,29436760040000,862974334976000,-0x3f4a165f43860,0x40bd0911c0b80,-43148716748800] rfl (by decide +kernel) ⟨b.n0,pp,b.p10,b.p9,band.xx,b.r0,sb,b.p11,sd73,fine64,b.n1,b.p16,sa,gate.wr72,l_quota70g158h128top,mn,b.p15,b.p8,cc73,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
           ·apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,xr,DShift,joint,cr,(P:ℚ),sr,(17 * x 6 / 20)] 26 0x3363fc31bc79167eff9 [_Y,_f,_2,_j,_e,q9,_D,_g,_Z,_m,_d,fG,_n,_c,_i,_h,fH,q8,_N,_p,_k,_b,_q] [0x9acab9d0845ce80,0x64fb050cf86fd,0x54114975c4030,1778124120000,0xaf06d0db550,0x54114975c4030,548962641780000,29687500,0x8333d9b816f50,0xac81ad9c52f3,-0x3f4a165f43860,0x8b721d091f184,760000,0x7e942cbe870c,0xa2d8e4e7b8b80,76627747273200,0x433eee9bce520,26141078180000,0xd62e3d01120,0x7c90cf650900,862974334976000,-0x3f4a165f43860,0x40bd0911c0b80,-43148716748800] rfl (by decide +kernel) ⟨sb,b.p15,band.xx,gate.wr72,b.p10,sa,fine64,b.p8,sc,b.p16,b.p9,l_quota70g158h128top,b.r0,b.p11,b.n1,b.n0,sd73,band.cc,pp,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
          ·obtain ⟨DShift,hmin,md,sd73,je73,we73,region73⟩:=shapeShift heq
           rw[max_eq_left cut] at sd73
           have wd73:=we73 rfl
           rw[max_eq_left cut] at wd73
           rcases region73 with sa|sa|sa|⟨sa,sb⟩|⟨sa,sb,sc⟩
           ·linarith only[geom0,sa]
           ·apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,(P:ℚ),xr,joint,cr,sr,(17 * x 6 / 20)] 25 0x3361081d4201b8317b9 [_f,_g,_W,_r,_h,_0,_n,_e,_c,_D,_j,jm,_V,_l,_m,_d,qG,_i,_x,_k,_b,_y] [0x3c2fecfb7478c80,0x54114975c4030,0x8333d9b816f50,0x64fb050cf86fd,0x498ab052987c0,0x433eee9bce520,1778124120000,0x7e942cbe870c,0x54114975c4030,0xa2d8e4e7b8b80,29687500,0xaf06d0db550,760000,29436760040000,0x9f1ec9cc41d3,-0x3f4a165f43860,0x8b721d091f184,26141078180000,76627747273200,862974334976000,-0x3f4a165f43860,0x40bd0911c0b80,-43148716748800] rfl (by decide +kernel) ⟨b.p15,b.p8,sa,pp,b.n0,band.xx,b.r0,b.p10,b.p11,fine64,gate.wr72,l_quota70g158h128top,cc73,mn,b.p16,b.p9,boostFee,b.n1,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
           ·have payJoinG73p128x425bpsidnewD3:=tabShift ⟨29184,29184,-78720,18816,20544,-39360,-10368,0,856,78720,0,80609280,-12162,0,1185,0,384⟩ 661 0 ⟨by decide,by decide,by decide,by rw[heq];exact JoinG73p128x425bpsidnewD3⟩
            norm_num[Line53.total,Line53.offset] at payJoinG73p128x425bpsidnewD3
            apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,DShift,w2,cr,joint,(P:ℚ),sr,(17 * x 6 / 20)] 26 554847881366769 [fI,_s,_f,_j,_g,yn,_c,_m,_i,yo,_e,_O,_h,yp,_4,_d,ji,_n,fx,_p,_k,_b,_q] [33130440640,2018465,18170460,51216000,438864,87480000,1569875,107664000,-40368000,106047600,4750,51216000,2375180,665599200,373920,1016500,86538000,456000,5046000,-5628750,31488000,-58538460,44688000,-1574400] rfl (by decide +kernel) ⟨md,b.p14,b.p15,gate.wr72,b.p8,wd73,b.p11,b.p16,b.n1,payJoinG73p128x425bpsidnewD3,b.p10,geom0,b.n0,sa,band.cc,b.p9,sd73,b.r0,hereP,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
           ·apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,DShift,xr,cr,joint,(P:ℚ),sr,(17 * x 6 / 20)] 26 0x335fe0c02dab885e0f9 [_e,_g,_c,fy,_0,_X,yq,ji,_m,_N,_f,_n,_i,_j,_h,yr,q2,_l,_d,_p,_k,_b,_q] [0x175bb1c89597b80,0x54114975c4030,0x8333d9b816f50,0xa2d8e4e7b8b80,548962641780000,1778124120000,0x64fb050cf86fd,760000,26141078180000,-0x3f4a165f43860,0xb21c5ea54d80,0x54114975c4030,0x7e942cbe870c,76627747273200,0xaf06d0db550,0x433eee9bce520,29436760040000,29687500,0x9f1ec9cc41d3,0x8b721d091f184,862974334976000,-0x3f4a165f43860,0x40bd0911c0b80,-43148716748800] rfl (by decide +kernel) ⟨b.p10,b.p8,b.p11,sa,band.xx,sb,l_quota70g158h128top,sd73,b.p16,pp,b.p15,b.r0,b.n1,gate.wr72,b.n0,cc73,fine64,mn,b.p9,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
           ·apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,joint,cr,DShift,(P:ℚ),xr,sr,(17 * x 6 / 20)] 26 0x3363fc31bc79167eff9 [q3,_E,_i,_d,_h,jq,_j,_n,_6,_f,_L,_e,ys,_Y,_g,_m,fw,_c,_Z,_p,_k,_b,_q] [0x9acab9d0845ce80,29687500,0xd62e3d01120,76627747273200,0x8b721d091f184,0x433eee9bce520,548962641780000,0xaf06d0db550,0x7e942cbe870c,0x7c90cf650900,0x54114975c4030,1778124120000,0x54114975c4030,760000,0x64fb050cf86fd,0x8333d9b816f50,-0x3f4a165f43860,26141078180000,0xa2d8e4e7b8b80,0xac81ad9c52f3,862974334976000,-0x3f4a165f43860,0x40bd0911c0b80,-43148716748800] rfl (by decide +kernel) ⟨fine64,band.cc,b.n1,b.p9,b.n0,sa,gate.wr72,b.r0,pp,b.p15,band.xx,b.p10,l_quota70g158h128top,sb,b.p8,b.p16,sd73,b.p11,sc,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
          ·simp only[JFee72] at jbound
           have payJoinG73p128x338jpsiz:=tabShift ⟨230101321856,34793383680,-916998956544,224381111684,234118366588,-458499478272,-5720210172,0,98658987057,295438339840,0,114199078208,-262367291019,0,37222950146,0,4336621127⟩ 0 0 (liftJetPrice73 ⟨by decide,by decide,by decide,by rw[heq];exact JoinG73p128x338jpsiz⟩)
           norm_num[Line53.total,Line53.offset] at payJoinG73p128x338jpsiz
           apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,cr,sr,(P:ℚ),joint,(17 * x 6 / 20)] 24 0xbcc98b4c8eb257dac9 [_i,_f,_e,_g,_H,_m,_d,qo,_n,_j,yt,_O,_c,q2,_s,_h,qw,_u,_k,_b,_v] [0x883805bd304ecb00,0x505339c789680,523238079042500,523238079042500,614742979079500,61661866910625,-0x5e4b0f162278,613954989126125,2710388204375,0xbc961e2c44f,2690667990912,2500,400754128768000,666581213413000,5770280075000,87913935331250,0xf793ca0c86300,-0xbc2b304cb3ce,0xaf94846f4000,-0xae401df9022a,0xff177f91fe88,-9652620595200] rfl (by decide +kernel) ⟨b.n1,b.p15,b.p10,b.p8,band.cc,b.p16,b.p9,boostFee,b.r0,gate.wr72,payJoinG73p128x338jpsiz,geom0,b.p11,fine64,b.p14,b.n0,hereP,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
         | aux =>
          have mboost:=gain.1.2
          simp only at mboost
          have payJoinG73p128x353aux:=duo ⟨618240,618240,-1851520,490580,435180,-925760,-127660,0,160995,0,0,153760,-394472,87924,24125,7748,6102⟩ 14654 ⟨by decide,by decide,by decide,by rw[heq];exact JoinG73p128x353aux⟩
          norm_num[Line53.total,Line53.offset] at payJoinG73p128x353aux
          apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,cr,(P:ℚ),sr,xr,w2,(17 * x 6 / 20)] 25 0x5c8eb1727be0a5 [_H,_j,_J,qN,_O,_n,_w,_d,_h,_A,_e,_g,fJ,yu,_i,_f,_m,_c,_x,_k,_b,_y] [3500769744000,108485250,20644448,547755750,14492250,3111667250,168374125,2629438500,4187666375,31957902400,18401500,3009047500,4619190500,69606500,9500,5636231200,3009047500,-1346993000,5292687000,1481216000,-1346993000,2330255000,-74060800] rfl (by decide +kernel) ⟨band.cc,gate.wr72,cc73,boostFee,geom0,b.r0,pp,b.p9,b.n0,band.xx,b.p10,b.p8,mboost,payJoinG73p128x353aux,b.n1,b.p15,b.p16,b.p11,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
         | skip =>
          have mboost:=gain.1.2
          obtain ⟨modeShift,JShift,⟨jbound,shapeShift⟩,tabShift⟩:=jB72
          cases modeShift
          ·obtain ⟨DShift,hmin,md,sd73,je73,we73,region73⟩:=shapeShift heq
           rw[max_eq_left cut] at sd73
           have jd73:=je73 rfl
           rcases region73 with sa|sa|sa|⟨sa,sb⟩|⟨sa,sb,sc⟩
           ·linarith only[sa,geom0]
           ·apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,(P:ℚ),xr,joint,cr,sr,(17 * x 6 / 20)] 25 0x3361081d4201b8317b9 [_r,_0,_i,_W,_f,_d,_m,_D,_n,jm,_c,_l,_V,_h,_e,qG,_j,_g,_x,_k,_b,_y] [0x3c2fecfb7478c80,0x498ab052987c0,1778124120000,76627747273200,0x64fb050cf86fd,0x54114975c4030,0x8b721d091f184,-0x3f4a165f43860,29687500,0x7e942cbe870c,760000,0xa2d8e4e7b8b80,0x9f1ec9cc41d3,29436760040000,0x433eee9bce520,0x54114975c4030,26141078180000,0xaf06d0db550,0x8333d9b816f50,862974334976000,-0x3f4a165f43860,0x40bd0911c0b80,-43148716748800] rfl (by decide +kernel) ⟨pp,band.xx,b.n1,sa,b.p15,b.p9,b.p16,fine64,b.r0,l_quota70g158h128top,b.p11,mn,cc73,b.n0,b.p10,boostFee,gate.wr72,b.p8,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
           ·have paycommonBillShift73:=tabShift ⟨7424,7424,-20480,4676,5564,-10240,-2748,0,274,20480,0,772707852288,-3112,0,305,0,164⟩ 0 104 ⟨by decide,by decide,by decide,by rw[heq];exact commonBillShift73 .skip⟩
            norm_num[Line53.total,Line53.offset] at paycommonBillShift73
            apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,cr,joint,DShift,sr,(P:ℚ),JShift,(17 * x 6 / 20)] 26 6059875130611765 [_n,_c,_O,_H,_d,_g,jg,_i,fA,_m,_N,_f,_e,_j,_h,fB,jn,fC,fD,_p,_k,_b,_q] [5647434240,55768125,1154559000,984480,11403420,964296375,931486500,4085760,1192396800,38380,-446145000,71508780,573919500,573919500,4795392,7306521600,199500,4524660,8141120,20748000,344064000,-446145000,466431000,-17203200] rfl (by decide +kernel) ⟨b.r0,b.p11,geom0,band.cc,b.p9,b.p8,sa,b.n1,boostFee,b.p16,pp,b.p15,b.p10,gate.wr72,b.n0,paycommonBillShift73,cc73,sd73,jd73,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
           ·apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,(P:ℚ),xr,sr,DShift,joint,cr,(17 * x 6 / 20)] 26 0x335fe0c02dab885e0f9 [_h,_r,_e,_d,_0,_n,_X,_c,fE,_9,_i,_m,jo,_j,fF,_l,_f,_g,jp,_p,_k,_b,_q] [0x175bb1c89597b80,0x433eee9bce520,0xb21c5ea54d80,0x54114975c4030,0x8b721d091f184,1778124120000,0x7e942cbe870c,0x64fb050cf86fd,0xa2d8e4e7b8b80,26141078180000,29687500,76627747273200,-0x3f4a165f43860,548962641780000,0xaf06d0db550,760000,0x9f1ec9cc41d3,0x54114975c4030,0x8333d9b816f50,29436760040000,862974334976000,-0x3f4a165f43860,0x40bd0911c0b80,-43148716748800] rfl (by decide +kernel) ⟨b.n0,pp,b.p10,b.p9,band.xx,b.r0,sb,b.p11,sd73,fine64,b.n1,b.p16,sa,gate.wr72,l_quota70g158h128top,mn,b.p15,b.p8,cc73,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
           ·apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,xr,DShift,joint,cr,(P:ℚ),sr,(17 * x 6 / 20)] 26 0x3363fc31bc79167eff9 [_Y,_f,_2,_j,_e,q9,_D,_g,_Z,_m,_d,fG,_n,_c,_i,_h,fH,q8,_N,_p,_k,_b,_q] [0x9acab9d0845ce80,0x64fb050cf86fd,0x54114975c4030,1778124120000,0xaf06d0db550,0x54114975c4030,548962641780000,29687500,0x8333d9b816f50,0xac81ad9c52f3,-0x3f4a165f43860,0x8b721d091f184,760000,0x7e942cbe870c,0xa2d8e4e7b8b80,76627747273200,0x433eee9bce520,26141078180000,0xd62e3d01120,0x7c90cf650900,862974334976000,-0x3f4a165f43860,0x40bd0911c0b80,-43148716748800] rfl (by decide +kernel) ⟨sb,b.p15,band.xx,gate.wr72,b.p10,sa,fine64,b.p8,sc,b.p16,b.p9,l_quota70g158h128top,b.r0,b.p11,b.n1,b.n0,sd73,band.cc,pp,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
          ·simp only[JFee72] at jbound
           have payJoinG73p128x353jskipd:=tabShift ⟨463296,463296,-1131904,270176,295776,-565952,-193120,0,31497,0,0,51328,-125975,0,0,14206,8845⟩ 0 1876 (liftJetPrice73 ⟨by decide,by decide,by decide,by rw[heq];exact JoinG73p128x353jskipd⟩)
           norm_num[Line53.total,Line53.offset] at payJoinG73p128x353jskipd
           apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,cr,xr,sr,JShift,(P:ℚ),(17 * x 6 / 20)] 25 79638317648884397 [_i,_j,_f,yv,_N,_0,_O,_c,yw,yx,_d,_e,_g,_l,_h,_n,_m,jn,_x,_b,_k,_y] [0xa251867fd80,13174431200,63103648,5804300000,47500,5907551250,168696250,9880158875,15471912000,89110000,105034375,11798407000,5804300000,12046708000,1136271250,93631582400,856301000,-6850408000,748053750,4527616000,6416680000,-6850408000,-226380800] rfl (by decide +kernel) ⟨b.n1,gate.wr72,b.p15,payJoinG73p128x353jskipd,pp,band.xx,geom0,b.p11,jbound,boostFee,b.p9,b.p10,b.p8,mn,b.n0,b.r0,b.p16,cc73,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
          ·simp only[JFee72] at jbound
           have payJoinG73p128x338jskipz:=tabShift ⟨264894705536,34793383680,-916998956544,224381111684,234118366588,-458499478272,-5720210172,0,98658987057,295438339840,0,96802386368,-262367291019,0,37222950146,0,4336621127⟩ 0 0 (liftJetPrice73 ⟨by decide,by decide,by decide,by rw[heq];exact JoinG73p128x338jskipz⟩)
           norm_num[Line53.total,Line53.offset] at payJoinG73p128x338jskipz
           apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,sr,(P:ℚ),joint,cr,(17 * x 6 / 20)] 24 0xbcc98aae55ddf822c9 [qz,_d,_n,_D,fz,_O,_g,_h,_f,_m,_j,_e,_s,q8,_i,_c,jl,_u,_k,_b,_v] [0x883805bd304ecb00,2710388204375,613954989126125,0xbc961e2c44f,5770280075000,2500,400754128768000,614742979079500,0xf2a2036988700,523238079042500,-0x5e4b0f162278,2690667990912,523238079042500,87913935331250,61661866910625,0x505339c789680,666581213413000,-0xbc2b304cb3ce,0xaf94846f4000,-0xae401df9022a,0xff177f91fe88,-9652620595200] rfl (by decide +kernel) ⟨boostFee,b.p9,b.r0,fine64,payJoinG73p128x338jskipz,geom0,b.p8,b.n0,b.p15,b.p16,gate.wr72,b.p10,b.p14,band.cc,b.n1,b.p11,hereP,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
      · have hh:(P:ℚ)=256:=by exact_mod_cast heq
        have fine256:=band.fine256 (by omega)
        have ge:256≤(P:ℚ):=by exact_mod_cast (show 256≤P by omega)
        have l_quota70g147h256three:=prices ⟨31203934204,15601968602,-24570021570,5381490481,6903537804,-12285012285,-3338924790,0,230528927,8084015582,0,100000006000,-3639736110,16012,350090408,0,248820053⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact quota70g147h256three⟩
        norm_num[Line53.total,Line53.offset] at l_quota70g147h256three
        rcases scoreMiddle256x70 band heq with ⟨geom0,geom1,geom2,geom3,geom4⟩|⟨geom0,geom1⟩|geom0
        ·have hereP:(P:ℚ)=256:=by exact_mod_cast heq
         have fineP:=band.fine256 (by omega)
         have payJoinG73p256x314:=prices ⟨773120,773120,-2154496,479792,597456,-1077248,-293328,0,24290,2154496,0,0,-321098,0,30422,1349,21707⟩  ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact JoinG73p256x314⟩
         norm_num[Line53.total,Line53.offset] at payJoinG73p256x314
         apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,cr,(P:ℚ),sr,xr,joint,(17 * x 6 / 20)] 25 0x21af21905b222c9 [_m,_e,_i,_s,_G,_J,qN,_h,jv,_g,yy,yz,qy,_f,_P,_d,_n,_c,_x,_k,_b,_y] [40635699763200,-11339000800,14440579600,31060320256,37066895600,120113152,586603500,262112025,184564928512,65156700,22937994800,48300,104062156800,53972378600,14440579600,20160541975,24362205300,1417375100,28607495200,8510259200,-48405896400,11586976800,-425512960] rfl (by decide +kernel) ⟨b.p16,b.p10,b.n1,b.p14,gate.short41b,cc73,boostFee,b.n0,geom4,b.p8,payJoinG73p256x314,geom1,ge,b.p15,band.mn,b.p9,b.r0,b.p11,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
        ·have hereP:(P:ℚ)=256:=by exact_mod_cast heq
         have fineP:=band.fine256 (by omega)
         have payJoinG73p256x361:=prices ⟨149575262208,149575262208,-419873515520,92387985840,117548771920,-209936757760,-57187276368,0,4073727925,144985747456,0,0,-62133052084,0,5909514496,117893546,4237923718⟩  ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact JoinG73p256x361⟩
         norm_num[Line53.total,Line53.offset] at payJoinG73p256x361
         apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,joint,(P:ℚ),cr,xr,sr,(17 * x 6 / 20)] 25 0xb0cb41ea354940389 [go,_i,_c,_h,_j,qy,yA,_P,_d,_A,_f,_F,_g,jw,_e,_8,_x,_b,_y] [322712050752000,18123218432000,31291414470400,6091121570000,0xab528ea47e00,123199728896,0xf77ed0434ee,250,1693695817875,26588415973000,7368346625,32372481354000,5784065381000,6091121570000,264870232375,32372481354000,509215990625,8839442432000,0xa80d8227af0,-441972121600] rfl (by decide +kernel) ⟨geom1,b.n1,b.p11,b.n0,gate.wr72,ge,payJoinG73p256x361,band.mn,b.p9,band.xx,b.p15,b.p17,b.p8,boostFee,b.p10,cc73,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
        ·apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,(P:ℚ),joint,cr,sr,(17 * x 6 / 20)] 24 0x960e930bebb4f891545 [_S,_m,_g,_j,fK,_d,_f,_n,qh,yB,_e,qD,_c,_h,qU,_7,_i,_u,_k,_b,_v] [0x62ec8a0127f4900,491592077063625,-0xbae767e182a00,6659851533632000,35066313056704,38399074014500,7174250219928000,0xf44499d8e5500,411006086088000,0x600558b0ecd92,1216000,0xf44499d8e5500,75641296112000,8303875877984000,0x5d7dc6e187a680,5133097749512375,0x7f79e9a41900,577906999585600,0x8f041b61fe000,-0xbae767e182a00,0xb9fd157b79700,-0x7269af819800] rfl (by decide +kernel) ⟨band.mn,b.p16,b.p8,gate.wr72,fine256,b.p9,b.p15,b.r0,ge,l_quota70g147h256three,b.p10,fee,b.p11,b.n0,geom0,cc73,b.n1,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
      · have ge:512≤(P:ℚ):=by exact_mod_cast large
        have fine256:=band.fine256 (by omega)
        have geom0:=scoreMiddle512x70 band level large
        have levels73:P=512∨P=1024∨P=2048:=by unfold Levels53 at level;omega
        rcases levels73 with heq|heq|heq
        ·have hereP:(P:ℚ)=512:=by exact_mod_cast heq
         have fineP:=band.fine512 (by omega)
         have payJoinG73p512x321:=prices ⟨1042786304,1042786304,-2930854912,645485036,819942420,-1465427456,-397301268,0,28936558,1872544768,0,0,-436678088,0,42053003,0,29829564⟩  ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact JoinG73p512x321⟩
         norm_num[Line53.total,Line53.offset] at payJoinG73p512x321
         apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,cr,(P:ℚ),joint,sr,(17 * x 6 / 20)] 24 0x2ca9b6e274f1718c4c85 [_c,_m,_j,_J,_e,_n,yC,qp,jr,_i,fL,_h,_g,_P,qi,_d,_f,_u,_b,_k,_v] [0x2f4db0433cbc3c00,0x8ceebab4e4f378,-0x379919dd265c88,0x98066617b300,703049847307500,0x48981de5ab1dbc,0x6f3233ba4cb91,48592500,0x56ff343c306800,0x52d9b21b726074,0x970e17e9436100,82063937536000,0x38c35f6614be200,0x71222dc651c534,0x8430fbdd51e94,362373272167500,0x793e14872caeb3,0x48981de5ab1dbc,0x2a9b9f7bbc8000,0x37b77bbd6bf378,-0x379919dd265c88,-599652914995200] rfl (by decide +kernel) ⟨b.p11,b.p16,gate.wr72,cc73,b.p10,b.r0,payJoinG73p512x321,geom0,ge,b.n1,fineP,b.n0,b.p8,band.mn,boostFee,b.p9,b.p15,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
        ·have hereP:(P:ℚ)=1024:=by exact_mod_cast heq
         have fineP:=band.fine512 (by omega)
         have payJoinG73p1024x366B:=prices ⟨2094931868703832064,2094931868703832064,-5898343508365637632,1294326688974542644,1654845065208276172,-2949171754182818816,-800605179729289420,0,54420533233798232,1353196581775112192,0,0,-874603765263881276,0,83740001551829165,0,59960417672951624⟩  ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact JoinG73p1024x366B⟩
         norm_num[Line53.total,Line53.offset] at payJoinG73p1024x366B
         apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,(P:ℚ),cr,joint,sr,(17 * x 6 / 20)] 24 0x2305378387bec5a1bd4411b6ba1ee25 [_n,_S,fM,_e,_c,_d,_h,j6,qP,qp,_j,_m,fN,_i,_g,_f,_M,_u,_k,_b,_v] [0xd6eb701c5f726735167812425a0,0x573ea42c7e1258bd8a4da04d,0x677a2fc02b75d9d422c07c84,243978893500,0x3908f7ef1e7b22b362bca898c,0x6e657fa433d4241f34ffcd178,0x5f345fc295a329864f3e9eba7,0x2675efc43a31d1a81eae225170,-0x409acafe9bde6fb6e1355b8a4,0x1024974e422f90109ab66478,0x44443e24e427014e323c62f20,0x773a15dd89a8777d4f98ec8,-0x2b9f52163f092c5ec526d0268,0x48836b9c3485c2cfbc0,0x58ffd93514aa6123a35ea8b18,0x5895d699144f8defd26c65044,0x3908f7ef1e7b22b362bca898c,0x1d3d23bcf6322abc8c0a0a10,0x216a46e681ee83b6890ef8700,-0x2b9f52163f092c5ec526d0268,0x2b90f1d72ff71cb222e1dc378,-0x1abb6beb9b25362ba0d8c6c0] rfl (by decide +kernel) ⟨b.r0,band.mn,payJoinG73p1024x366B,b.p10,b.p11,b.p9,b.n0,hereP,boostFee,geom0,gate.wr72,b.p16,l_Join70G128u147big,b.n1,b.p8,b.p15,cc73,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
        ·have hereP:(P:ℚ)=2048:=by exact_mod_cast heq
         have fineP:=band.fine2048 (by omega)
         apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,x 11,x 16,x 9,0,joint,(P:ℚ),sr,cr,(17 * x 6 / 20)] 24 0x603bb7f2e3fdef8099 [_g,yD,_j,_e,_d,_h,gs,_i,_m,_c,qN,_s,_P,_f,yE,_n,qg,_u,_k,_b,_v] [0xad4beaf278c9000,0xf2d0ff669400,372685356250,1402618104832,0x9c2cdd6ecc00,286609735648000,0x3b6cc7062d800,-605980928256000,19545717580800,-0x776c300e8800,332632725248000,3046055680000,410836564457875,0xccbe9af82c00,0x9c2cdd6ecc00,48640000,0xeed8601d100,5431312640000,0x5b85fdc24000,-542143110889875,0x777b1be95800,-5031552307200] rfl (by decide +kernel) ⟨b.p8,fineP,gate.wr72,b.p10,b.p9,b.n0,hereP,b.n1,b.p16,b.p11,boostFee,b.p14,band.mn,b.p15,G128high0Price,b.r0,cc73,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
    · left
      exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,0,x 13,(P:ℚ),joint,cr,xr,sr] 24 0x44c35ce8cef9bb09e2ba91ca6703dd1bf6cc96218b [_h,_d,_c,j8,_m,_n,j9,_r,_l,_U,_4,_A,qV,_Q,qE,yF,qq,f8,qr,fO,_k,_b] [0x23992afd1c26424f0a6b31e815fb0855c55aed35,0x277727c6b0c2f4e00cce17340d85fa6333814,0x5d11a6a495f4c01a208e8315b4078cae1c52,0x422594e00bdc99cd5af711512fd1784bb68,0xace1baa44dbd2dbb440100f5df028270cc40,-0xb5266d404f38c0f4ef5fe32004fcb17a4310,0x1089653802f7267356bdc4544bf45e12eda,0xc5944304eb2158d604936ecfda4c02ca0e0,0xd62cfeac66166069dfafe7427284690b208,0x1a1d4c6e40f350b133adb89a90fd2a94187a,0x467aff92a159658172ca9e531d76b660,0x2e0ea7420ac8a5b119448c0e42400ce14fa,0x957431e24a278f8d8f42fa290243a41294,0x20ef75f5b1ddf402a532c5b5e66bcf0f59e,0x420cdbd9dcf22e05ec23d54ef13da784,0x6c181a0c742f6dc7fae49594834630,0x46184e207876e608db23a15ca95b8,0x14f9539febbb29deabb4a4ca5d8a40,0xeeeed4e1bffef62828bd18cf79f850,0x973b2f58dc1f7f429c3bd06cf0678,0x21f1ea756a532e2b7cef4822a57a5d3d249b,-0x5eb58fee285a2a174d5f62a5157b7041dcf0,0x66ec7ad0764e7607d7f9287d002318e9c268] rfl (by decide +kernel) ⟨b.n0,b.p9,b.p11,b.p13,b.p16,b.r0,b.r3,pp,mn,band.cap,band.cc,band.xx,fee,gate.cross3,mark0,mark1,p1,G128high1Price,G128gapPrice,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
  · rw[max_eq_right cut] at fee boostFee
    constructor
    · exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,joint,cr,sr,(P:ℚ)] 23 0x426a94453c11be2fc01e2fd [_I,_g,_d,_e,_c,_f,_G,q1,_E,qO,q3,_6,_l,jZ,f2,_o,f5,_b] [0x372d22e54cb6e98e23e84,0x45dc24abebd711c0,0x138750c7fb51a241c2,0x7626eb9730532de3e,0x7626eb9730532de3e,0x138750c7fb51a241c2,0x7626eb9730532de3e,0xdc78d0f1194e800,0x30a5c979aa6b42f0,0x3578c6ec4ac221aa,0x44c3d0ae2666def5,318478591193716,0x17412e1f4bca0f53c,0x5b2432f9f369bc9bb,31271528008,0x73018c6e465c,0x7c57a0a5dec3caf4,0x4499ec5311f4d68dc0,0xc1c45f65bfa75c4e2] rfl (by decide +kernel) ⟨b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,band.cap,band.cc,fee,fine64,pp,mn,p0,l_Join70G128u145,cut,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · rcases levels70 with heq|heq|large
      · have hh:(P:ℚ)=128:=by exact_mod_cast heq
        have l_quota70g147h128small:=prices ⟨31203934204,15601968602,-24570021570,5432177391,6852850894,-4430800756,-3337834626,0,300611302,16715818041,0,100000006000,-3691263584,100,363242458,0,248699972⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact quota70g147h128small⟩
        norm_num[Line53.total,Line53.offset] at l_quota70g147h128small
        rcases scoreMiddle128x70 band heq with ⟨geom0,geom1⟩|⟨geom0,geom1⟩|⟨geom0,geom1⟩|geom0
        ·exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,xr,cr,sr,joint,(P:ℚ)] 24 0x88b033b720beb8481fee1515 [_h,_g,_d,_e,_c,_f,_G,_z,_E,qO,_N,_l,fo,_o,fv,qM,_C,_b] [0xb120412bfe6da547f5a40,0xdf41d12e643e0,0x285cdbe77174b677f58,0x102d678d881dd666cc0,0x102d678d881dd666cc0,0x285cdbe77174b677f58,0x102d678d881dd666cc0,0x9a506b77c72b1103,0x134dcbf2ff3cb1afb,0xb117312c2a5c35f00,0x9282749d4c23744f0,0x357f26f9a33c935b20,0xbe59628471adb98890,132492000,0xd0358b81762d3b608,2716750098000,0x99dd406d56ebaa66ff0,0x5b248c1bda52a2d6b3c,0x190035e1af650919cc8] rfl (by decide +kernel) ⟨b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,gate.short63,band.cc,fee,pp,mn,p0,cut,l_quota70g147h128small,geom1,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
        ·have hereP:(P:ℚ)=128:=by exact_mod_cast heq
         have fineP:=band.fine (by omega)
         have payJoinG73p128x302:=prices ⟨192256,192256,-538624,119084,150228,-269312,-73172,0,6590,538624,0,0,-80920,0,7963,0,5452⟩  ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact JoinG73p128x302⟩
         norm_num[Line53.total,Line53.offset] at payJoinG73p128x302
         exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,cr,(P:ℚ),joint,sr] 23 42838243525779 [_e,_f,_g,_J,_o,yG,_d,_j,_w,qd,_i,qb,_h,qa,_l,_c,_C,_b] [12696400000,4816000,4816000,12016000,411875,242125,125,4816000,33664,8974875,170375,18889600,33664000,61811200,12141500,3335750,12016000,26931200,7442750] rfl (by decide +kernel) ⟨b.p10,b.p15,b.p8,cc73,cut,payJoinG73p128x302,b.p9,gate.wr72,pp,boostFee,b.n1,geom1,b.n0,geom0,mn,b.p11,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
        ·exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,cr,sr,(P:ℚ),joint] 23 0x393a4ddd897c34adb7775 [_i,_g,_d,_e,_c,_f,_z,_H,qx,_t,_l,g4,gb,_o,q6,gk,_C,_b] [0x2f559b62dd78bbc074,0xdbc0a5536f6c2,0x10dff8079ad01a50,0x6dd7a4544808d94,0x6dd7a4544808d94,0x10dff8079ad01a50,0x6dd7a4544808d94,0xc27a710d4a42d,0x37207684b8a833,0x3df643be13b0da,96942400477702460,0x4fe46efca7d7f66,244758016,274343689396,0x5053d2aa79cf8b,0x30ef5a0c5e41d3,0x1e107106c1563306,0x26a4ea070239960a,0xa703a087403e6ca] rfl (by decide +kernel) ⟨b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short63,band.cc,fee,pp,mn,p0,G128high0Price,cut,geom0,geom1,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
        ·exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,cr,sr,joint,(P:ℚ)] 23 0x1ca1c4b849e0a7a68660689 [_i,_g,_d,_e,_c,_f,_z,_H,qx,_D,_6,_l,qS,gn,_o,_O,_C,_b] [0x1f6bdc9dc47e8c544b00,0x6de00781e2c1e00,0x85f26a21478bc0400,0x37f9275b770f3a400,0x37f9275b770f3a400,0x85f26a21478bc0400,0x37f9275b770f3a400,0x613d380eb79b200,0x12bd3920ed6e6d80,0x1f58bae62c71e980,0x627ac42676ee6c,0xa1ed8a888c73e800,0x2811613af05c4ca9b,31328701952,35115992242688,0x1fc99dcf98199e00,0xf0f0d7e9209c6ac65,0x135274abcba2285800,0x52f41e0e11ddae400] rfl (by decide +kernel) ⟨b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short63,band.cc,fee,fine64,pp,mn,p0,G128high1Price,cut,geom0,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      · have hh:(P:ℚ)=256:=by exact_mod_cast heq
        have fine256:=band.fine256 (by omega)
        have ge:256≤(P:ℚ):=by exact_mod_cast (show 256≤P by omega)
        have l_quota70g147h256three:=prices ⟨31203934204,15601968602,-24570021570,5381490481,6903537804,-12285012285,-3338924790,0,230528927,8084015582,0,100000006000,-3639736110,16012,350090408,0,248820053⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact quota70g147h256three⟩
        norm_num[Line53.total,Line53.offset] at l_quota70g147h256three
        rcases scoreMiddle256x70 band heq with ⟨geom0,geom1,geom2,geom3,geom4⟩|⟨geom0,geom1⟩|geom0
        ·have cast72:(P:ℚ)=256:=by exact_mod_cast heq
         have hereP:(P:ℚ)=256:=by exact_mod_cast heq
         have fineP:=band.fine256 (by omega)
         have payJoinG73p256x314:=prices ⟨773120,773120,-2154496,479792,597456,-1077248,-293328,0,24290,2154496,0,0,-321098,0,30422,1349,21707⟩  ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact JoinG73p256x314⟩
         norm_num[Line53.total,Line53.offset] at payJoinG73p256x314
         exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,(P:ℚ),joint,cr,xr,sr] 24 681893082636449 [_f,qh,_o,_s,yH,_i,_S,yI,_e,_g,_d,_h,_j,_7,_c,jv,qe,_C,_k,_b] [357324032000,76032000,940395000,4105500,692058000,1077248000,300185600,399538625,500,76032000,193280000,76032000,986931200,538624,6072500,193280000,674500,2713375,430899200,-692058000,119948000] rfl (by decide +kernel) ⟨b.p15,ge,cut,b.p14,geom1,b.n1,band.mn,payJoinG73p256x314,b.p10,b.p8,b.p9,b.n0,gate.wr72,cc73,b.p11,geom4,boostFee,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
        ·have cast72:(P:ℚ)=256:=by exact_mod_cast heq
         have hereP:(P:ℚ)=256:=by exact_mod_cast heq
         have fineP:=band.fine256 (by omega)
         have payJoinG73p256x314:=prices ⟨773120,773120,-2154496,479792,597456,-1077248,-293328,0,24290,2154496,0,0,-321098,0,30422,1349,21707⟩  ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact JoinG73p256x314⟩
         norm_num[Line53.total,Line53.offset] at payJoinG73p256x314
         exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,(P:ℚ),cr,joint,sr,xr] 24 0x22bba526d5e06ca5d13e9 [_S,_f,_M,qh,_i,_h,_o,_g,fP,_d,_c,qf,_e,yJ,yK,_L,_j,_C,_b] [0x1b4a1a87f572f12ec,0x2e443cc15dd22ee,0x4237481267b1748,0x4bdf54fb749854,0xd532085a8d80c30,0x78af7a95bac5849,0x18b2f845a67ff3d2,0x36a28d1993347c,0xa4e2917b2e74e74,0x127e10cf423b55a8,0x4237481267b1748,0xa4e2917b2e74e74,0x255b5ca426bade,0x4237481267b1748,90871000,896005128000,302177729418000,0x7652ddfaab15b,0x171c2c7671bc8120,0x660534e1c1f60ac] rfl (by decide +kernel) ⟨band.mn,b.p15,cc73,ge,b.n1,b.n0,cut,b.p8,geom1,b.p9,b.p11,boostFee,b.p10,l_quota70g147h256three,payJoinG73p256x314,band.xx,gate.wr72,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
        ·exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,cr,sr,joint,(P:ℚ)] 23 0x3de7bc8f6ed0e11c025602ad [_g,_d,_e,_c,_f,_G,_z,_H,qx,qS,_o,gp,jx,gq,qU,jy,_C,_b] [0xbcab6a9da9258c45a3a00,0x1214769cf38d19ac700,0x763f5d977771d95600,0x763f5d977771d95600,0x1214769cf38d19ac700,0x763f5d977771d95600,0x458193ea36d3a4a0,0x8b25bba685b963a0,0x3d2d8ea61f7814780,0x420837116d23d5e80,115200000,0x5db3a8ab6dc98b500,-0xc34715e2b470021566,0x21855ef4ad6e392cc,1223851430400,0x20849c029e7bb77694d,0x5606825b3cf485e2b3,0x290ef40f239aafa6c80,0xb284a21fa762a88100] rfl (by decide +kernel) ⟨b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,gate.short63,band.cc,fee,p0,cut,hh,fine256,l_quota70g147h256three,geom0,band.mn,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      · have ge:512≤(P:ℚ):=by exact_mod_cast large
        have fine256:=band.fine256 (by omega)
        have geom0:=scoreMiddle512x70 band level large
        have levels73:P=512∨P=1024∨P=2048:=by unfold Levels53 at level;omega
        rcases levels73 with heq|heq|heq
        ·have hereP:(P:ℚ)=512:=by exact_mod_cast heq
         have fineP:=band.fine512 (by omega)
         have payJoinG73p512x321:=prices ⟨1042786304,1042786304,-2930854912,645485036,819942420,-1465427456,-397301268,0,28936558,1872544768,0,0,-436678088,0,42053003,0,29829564⟩  ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact JoinG73p512x321⟩
         norm_num[Line53.total,Line53.offset] at payJoinG73p512x321
         exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,joint,(P:ℚ),cr,sr] 23 0x336b2d16903facb [gr,_c,jr,_g,_f,yL,_P,_i,qd,_o,_j,_e,_h,_8,_d,_C,_b] [80977940960000,117034048000,65174144000,84715249375,65174144000,26415072000,125,18345125750,103204212800,932173875,1229578125,183178432,26415072000,336756713600,1808534875,26415072000,146542745600,40342814750] rfl (by decide +kernel) ⟨geom0,b.p11,ge,b.p8,b.p15,payJoinG73p512x321,band.mn,b.n1,boostFee,cut,gate.wr72,b.p10,b.n0,cc73,b.p9,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
        ·have hereP:(P:ℚ)=1024:=by exact_mod_cast heq
         have fineP:=band.fine512 (by omega)
         exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,cr,joint,(P:ℚ),sr] 23 0x16d8c129ff53ed9f79093 [f3,_d,q0,_g,_e,_j,jz,yM,_1,_c,_f,_o,_i,jA,_K,_s,_C,_b,_k] [0x71e0964173b9fe860,9447160,0x2bf245451115e8c,6975937211679170,0x6bfd630d50ee49c,0x2bf245451115e8c,0x4dca939eea812,0xc1e78972bf1152a,111232785460,0x1ead244ee08642e,0x6bfd630d50ee49c,0x2bf245451115e8c,9031058866646675,0x7c396f4e7896,-0x8c8c74d002863c0,0x2c2e87f200aa8a,0x3924a62926b92,0xf311788a33f8ecc,0x42cdceb82365d46,-0x3924a62926b92] rfl (by decide +kernel) ⟨p0,b.p9,boostFee,b.p8,b.p10,gate.wr72,geom0,G128high0Price,band.mn,b.p11,b.p15,cut,b.n1,hereP,cc73,b.p14,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),trivial⟩
        ·have hereP:(P:ℚ)=2048:=by exact_mod_cast heq
         have fineP:=band.fine2048 (by omega)
         exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,(P:ℚ),sr,joint,cr] 23 0x3aaede1d4150451 [_e,_f,_S,qI,yN,_d,_o,_g,_c,qp,_h,_i,_D,_j,yO,_V,_C,_b] [0x62909e1552fc,30202591000,30202591000,20964077100,-96373391200,1063367000,30202591000,1382372000,74224694500,74224694500,133432489900,2104679050,1050206025,61795400,208854571,17000,1914489000,167063239800,45939142500] rfl (by decide +kernel) ⟨b.p10,b.p15,band.mn,hereP,boostFee,b.p9,cut,b.p8,b.p11,geom0,b.n0,b.n1,fine64,gate.wr72,l_Join70G128u147big,cc73,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,(P:ℚ),joint,cr,xr,sr] 24 0x14b6c2e304a0a334bad929ce6ac630b [_I,_g,_d,_e,_c,_s,_f,_r,_l,_U,_4,_A,fQ,_o,_Q,qW,qq,qr,gt,_k,_b] [0x14bebc202b682580715416b2f19ec,0x6c8431a8aa14d2a4b1905fd3a,0x60fd75fb8128f879071354aeb,0x4c8bd5d296efc0ad709a45c3,0x319131c51a42f1e43c8907a67,0x60fd75fb8128f879071354aeb,0x4bf796e8f8f4f99a84a0796b8,0x319131c51a42f1e43c8907a67,0x80c6d6d18f5a8fb79bba176c,0x427a0d871150d8c1b99b27e6c,0x67a87357fea5374fcae122d2,0x1e0968aeb3af957d4b405c94,0x3cf5a30c4caf66ed0bbfc76,0xe8ea73330fce02d71745085,0xcfbaa03b74f14417a4f57e0e,0x10464f88ced525b975898,0xf5cd1d49d7ee3030a,0x89e1d0983a0f0bed44,0x653a0d268c40e7739d6,0x48048daaaaab88ada39f8f9cc,-0x4bf796e8f8f4f99a84a0796b8,0x31302727490f7fb1e8462c257] rfl (by decide +kernel) ⟨b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,pp,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,p0,p1,G128gapPrice,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · have fin72x0:=prices ⟨21875003000,5937503000,-24999997000,5541254825,6958745575,-12500000000,-3429088624,0,50000000000,16411862820,0,50000000200,-3669129847,10,345992010,0,253906890⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact jpaygen71G128x308b0 (by omega)⟩
      norm_num[Line53.total,Line53.offset] at fin72x0
      have fin72x1:=prices ⟨21875003000,5937503000,-24999997000,5541254825,6958745575,-12500000000,-3429088624,0,242732653,16411862820,0,200,-3669129847,10,345992010,0,253906890⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact jpaygen71G128x308b1 (by omega)⟩
      norm_num[Line53.total,Line53.offset] at fin72x1
      rcases rangeJoin70 band level hp with ⟨step710,step711,step712,step713,step714⟩|⟨step710,step711,step712,step713⟩|⟨step710,step711⟩|⟨step710,step711⟩|step710|⟨step710,step711,step712⟩|⟨step710,step711,step712⟩
      ·exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,sr,(P:ℚ),cr,joint] 23 0x36ccce47cbb6b69e0cd17 [_j,_h,_g,_d,_e,_c,_f,js,_w,qX,_o,jB,gv,qY,qZ,gw,_R,_b] [0xfa3271df407171f002,0xb908c8581a2a0,134447961600,0x10358d9629ec0665,0x660c4de97459a1b,0x660c4de97459a1b,0x10358d9629ec0665,0x660c4de97459a1b,0x3aba132a2dbc11,90100688842834020,26400,0x5866c96c3d870c,260412602,0x3b4fc9af93b33408,0x1266f9fcea622b62,0xb4b2921858adc040,-0x21fa9c6033b2bcc0,0x2423b63acc60bdf0,0xa034e375d2756b5] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,fee,pp,l_Join70G128u147big,cut,fin72x0,step711,step712,step713,step710,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      ·exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,sr,(P:ℚ),cr,joint] 23 0x36d62d01f828c92b5d863 [_j,_h,_g,_d,_e,_c,_f,js,_w,qX,_o,yP,jC,qY,qZ,jD,_R,_b] [0xfec0793159de47e00a,0xb908c8581a2a0,134447961600,0x10358d9629ec0665,0x660c4de97459a1b,0x660c4de97459a1b,0x10358d9629ec0665,0x660c4de97459a1b,0x3aba132a2dbc11,90100688842834020,26400,0x5866c96c3d870c,260412602,0x3b4fc9af93b33408,0x1266f9fcea622b62,0xe091bfca6f7772,-0x21fa9c6033b2bcc0,0x2423b63acc60bdf0,0xa034e375d2756b5] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,fee,pp,l_Join70G128u147big,cut,fin72x1,step711,step712,step713,step710,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      ·exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,cr,sr,(P:ℚ),joint] 23 0x6da771efd48214890ff95 [_j,_h,_g,_d,_e,_c,_f,_H,qx,_t,_l,jE,_o,jF,jG,jH,_R,_b] [0x20bc1be26ca63662694,6510315907007808,268895923200,0x206b1b2c53d80cca,0xcc189bd2e8b3436,0xcc189bd2e8b3436,0x206b1b2c53d80cca,0xcc189bd2e8b3436,0x7048dfe537bbb9,0x757426545b7822,0x2803432c0fd80c8,0x9a3c5de5a68d16a,52800,0xb0cd92d87b0e18,520825204,0x16e9fad6bee47ab,0x3b4fc9af93b33408,0x48476c7598c17be0,0x14069c6eba4ead6a] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,band.cc,fee,pp,mn,l_Join70G128u147big,cut,fin72x1,step710,step711,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      ·exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,joint,(P:ℚ),sr,cr] 23 0x9c49a14aa5187115 [q7,_c,_i,_w,_g,_d,qO,_l,_e,yQ,_h,_o,_z,qT,_f,qg,_R,_b] [0x945add46f9638,5744151987000,3218875508650,187418685116,412107264100,3218875508650,1235379932850,44433705750,910914433850,1235379932850,700,309343462994,86699865575,8908510883,79255301500,1235379932850,84956428550,6775993389762,1979066839500] rfl (by decide +kernel) ⟨step711,b.p11,b.n1,pp,b.p8,b.p9,fee,mn,b.p10,fin72x1,b.n0,cut,gate.short63,b.cor,b.p15,cc73,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      ·exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,cr,xr,sr,joint,(P:ℚ)] 24 0x1c7d37b39c22c3ff682119 [_j,_h,_g,_d,_e,_c,_f,_H,_0,qO,q2,jI,_N,_l,jJ,_o,jK,_R,_b] [0x43bb06c68a2daf85a00,0x60041843176000,0x9a5b0c73720da400,0x865a104cf4d40400,0x352def1614d37c00,0x352def1614d37c00,0x865a104cf4d40400,0x352def1614d37c00,0x17886f64c9ea080,0x8940899a0680,0x1ea044f79b10380,0x16670560d96c784,228738582016,0xa0f0e140b128600,0x28ba8231fe7a8261,114084313600,0x2cc153b19617000,0xb2de4c30be4a931f,0x12c0bc7b1e94eec00,0x52d17e635978d000] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,band.cc,band.xx,fee,fine64,mark0,pp,mn,p0,cut,step710,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      ·exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,sr,cr,joint,(P:ℚ)] 23 0x9c04694b68b28a4d [_i,_e,_c,qT,js,yR,jL,_f,_z,_g,jy,yS,_h,_d,_o,jf,_R,_b] [0x9d6fcaca0c88,187418685116,1235379932850,3218875508650,79255301500,44433705750,700,5744151987000,1235379932850,8908510883,3218875508650,910914433850,2233936131800,309343462994,1235379932850,86699865575,84956428550,6775993389762,1979066839500] rfl (by decide +kernel) ⟨b.n1,b.p10,b.p11,b.cor,fee,fin72x1,step712,b.p15,gate.short63,b.p8,band.mn,step710,b.n0,b.p9,cut,cc73,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      ·exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,(P:ℚ),joint,cr,sr] 23 0x11c77a6c0ebe28f55 [_g,_i,_S,jN,fK,_o,yT,qh,_h,_d,qm,_e,_j,_c,_f,_7,_R,_b] [0x453873ecfd1f00,5741019807360,1267200,1649955941165,0x94dbb5aa453,82059314100,122305902080,1280,4053479450970,1920000,2258980448640,81250204800,2258980448640,16000000512,5741019807360,2258980448640,155348897920,0xba43b300800,3546403088000] rfl (by decide +kernel) ⟨b.p8,b.n1,band.mn,step711,step712,cut,fin72x1,step710,b.n0,b.p9,fee,b.p10,gate.wr72,b.p11,b.p15,cc73,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · have levels73:P=128∨P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at level;omega
      rcases levels73 with heq|heq|heq|heq|heq
      ·have hereP:(P:ℚ)=128:=by exact_mod_cast heq
       have fineP:=band.fine (by omega)
       have payquota70g158h128strong:=prices ⟨27444720445,8722361722,-13484026484,3006147007,3735883735,-6742014742,-1820156420,0,99685925,5143361072,0,100000006000,-1993128635,100,180754846,9426358,137981797⟩  ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact quota70g158h128strong⟩
       norm_num[Line53.total,Line53.offset] at payquota70g158h128strong
       exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,xr,(P:ℚ),cr,joint,sr] 24 0x1ec05202ffcbd084208ba00f753dd4c99ae3875 [_2,_w,_o,_d,_l,yU,_h,_g,yV,qs,fR,fS,_f,yW,_e,_8,yX,_c,_5,_b] [0x1691d4906a97558f1fadc5c1cbd0a9b0b0,0xba6a5055e2765b754e384bbd59b708,0x4045ae3f40fdc0ff44201cfbae2e88d7a,0x2d6578b01347e052e9518e8a79ef0644,0x210b8aa625c7f0c00954cdae5845d8f18,0x1a56b07005702a57d221eaaf60b8cf27f,0x22174735a041a4493c555c24f24,0x24936e50bac4091e31d824236343e8ea0,0x5b9cfed42dde698206a88607b9efb7078,0x52f246c589bebc65fdc5abf30,0x1dc1d4aa1bfde1f09f5b2c44560ec,0x8cf238ee8ea4ae1354b6fa89de012a92c,0x144cff110c85de5688c58b8cca7e0743,0x260770488e6a18bdc4a7ab56789b82578,0x62af69d17f42e4a091043f145c,0x260770488e6a18bdc4a7ab56789b82578,0x2031ed6d16d59608747f42560c187cf6,0xe19811f676d3c49e5f4149f590,0x5b9cfed42dde698206a88607b9efb7078,0x31f079aa666bf5140011dac85d5871f60,0x377cd12498ac9ff5dc5602e33af4cb5a8] rfl (by decide +kernel) ⟨band.xx,pp,cut,b.p9,mn,G128high1Price,b.n0,b.p8,payquota70g158h128strong,gate.crossFour73,band.cap,boostFee,b.p15,p0,b.p10,cc73,G128gapPrice,b.p11,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      ·have hereP:(P:ℚ)=256:=by exact_mod_cast heq
       have fineP:=band.fine256 (by omega)
       exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,cr,(P:ℚ),xr,sr,joint] 24 0x4bff932da4570810b2cfd6d648110917 [_e,j1,_f,_Q,_d,jP,yY,_T,_c,qt,_g,qd,j2,j3,_h,_P,_o,_J,_5,_b] [0x7cedcab39cffb9a31a3662478a14,0x5a08cba75ee40f7bc9df56a0dc,0x1e762be2426e8b92d3c,0x5a08cba75ee40f7bc9df56a0dc,0x4a0b48e2cadfeac3945e6c,0x580bb87341b62bbeb98b13669c,0x12846e9a4dd9e74c7d5c74c54,0x28ad41ec79265bdd83dc8,0xf03f57ca6fc6408fd36f580,0xe0139f32c28abbb7237c09265c,0x13874598959fc4dc29cd81e7088,0xe0139f32c28abbb7237c09265c,0x3275afb06f4f45e867557569f,-0x1201580dc5e908685e588dfefc8,0x99c498fcf659b8d5f3a8,0x1707dacf9f94a26e4cb3ae71890,0x3f4cc8266c63f3eaacc71b51e1,0x4fba416cfc85a316dc5e27ac9,0x5b40e349af7e6fedc16232d6c,0x7de5bb999b9be0538112d1c7b4,0x8a6bcf7c7c031e77acf01411e2] rfl (by decide +kernel) ⟨b.p10,p1,b.p15,gate.cross3,b.p9,fineP,G128high0Price,band.xx,b.p11,band.cap,b.p8,boostFee,hereP,mark0,b.n0,band.mn,cut,cc73,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      ·have hereP:(P:ℚ)=512:=by exact_mod_cast heq
       have fineP:=band.fine512 (by omega)
       exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,cr,joint,(P:ℚ),sr,xr] 24 0x3806f7073117f641e8bf1bf979d6f8511e47b [qs,jR,_o,f6,_c,qC,_1,_e,jQ,_L,_h,q4,j0,_g,_f,_d,q0,_K,_5,_b] [0xc73ddff7b6434a0b05a5a71e6b8dc3018,0x363166235e911787e648cce6024,0x1ccc16e222c2644c3b25a47354,0x53b7ff70effa5de92e32387c71a2b5,0x509012e7d668b51c7c6e60,0xa64f6d0741da25f7a906c20bafe34e8,-0xd5a7097a9daa08ec84652896acbc1c2,0x301e8102ef5d841c36fdf54d3b94a93,0x45cbc8dc07cb6898b3c8cc48b08ca90,0x6102affd39e8f0e03b7482ad4,0xfa02ad0cd9fe12c5e13983c5fdb,0x10a30e931d24115c0d27e7aa785e2630,0xa9790fd57d7027f1f15238d094,0x19ab1f06ea3807238ad433d08,0xa64f6d0741da25f7a906c20bafe34e8,0x45cbc8dc07cb6898b3c8cc48b08ca90,0x3cb901f0672390efe2a7b266b36dde0,0x2507bd5e531a6096027ca5ba97f146,0x3c6f5e155a17a4088ddd1271cef4a8,0x5af1e7f98fc589f56047956e7904fb0,0x644cd10ba73349597f8582643dc50ee] rfl (by decide +kernel) ⟨gate.crossFour73,mark1,cut,l_Join70G128u147big,b.p11,hereP,band.mn,b.p10,mark0,band.xx,b.n0,fine64,G128gapPrice,b.p8,b.p15,b.p9,boostFee,cc73,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      ·have hereP:(P:ℚ)=1024:=by exact_mod_cast heq
       have fineP:=band.fine512 (by omega)
       exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,cr,(P:ℚ),xr,sr,joint] 24 0x97d44008827c9e515177c48e05781 [_o,_e,j1,_h,yZ,_f,fT,j3,qd,_g,_c,_P,_s,_Q,_T,_d,qt,_J,_5,_k,_b] [0x26f4694c4950569da3436d7d2,0x97621a9ee4e6f2265e6f8c,0xb5125b92d0348f8252b7c38,0x3cfb88ceff10eeb4,0x2e1b3be3bab9ca869866a45e,0x516edf90d68258511c,0xb5125b92d0348f8252b7c38,-0x26458f22cd89fa4070951f66,0x133d61f2f5217d9f04,0x65fa6efa351a40a34736af,0x1bfc3aa74533c9c4c0ef408c,0x1bfc3aa74533c9c4c0ef408c,0x916b908c7276e149f66539c,0x218a4efabb98a8bd1181dac,0x943b9f2690632eda022,0x1e0f689f4903470e134ed,0xb1173748da28c1cfac8bd78,0x13a9a4cbbdc5ffc8e640,0xa0f1836dc69dabca5b05c4,0xfc0a765b77f5b7eefb7046e,-0x218a4efabb98a8bd1181dac,0x113dfc0a926f85d12585410c] rfl (by decide +kernel) ⟨cut,b.p10,p1,b.n0,mark1,b.p15,hereP,mark0,boostFee,b.p8,b.p11,band.mn,b.p14,gate.cross3,band.xx,b.p9,band.cap,cc73,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      ·have hereP:(P:ℚ)=2048:=by exact_mod_cast heq
       have fineP:=band.fine2048 (by omega)
       exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,xr,sr,(P:ℚ),cr,joint] 24 0x10fa1ab51ece54d2d62286886c34af [_o,_s,_e,_2,qQ,_c,_f,o1,o2,_1,_Q,_d,jU,qt,o3,_g,_h,qc,_5,_k,_b] [0x735836d3cd2702e17d4675afb2,0xee3a896826a6de1f79823d,0x88331eaceda954fa2da174e,0x146f12aeb71943c3ed9ce938,0x885b6b145d1c86018695,0xba0f7a07dbe50b30f20c8b,0x327dc38ae394a9c53d0815ac,0x146f12aeb71943c3ed9ce938,0x3cfb88ceff10eeb4,0x205037723f2bb27aa0,0x12d1a7a03975a8a8e6304db2,0x108fc61cff63ffe26222,0x146f12aeb71943c3ed9ce938,-0x4a270dae3c7d0cfe48836716,0x22f05843efa9921967b8,0x9255d89e37c8cc74e8,0x327dc38ae394a9c53d0815ac,0x4e019147e16f3676d9755452,0x11708c24e0f3541a8dc5e12,0x1bb7091130a5f10a702653ae,-0x88331eaceda954fa2da174e,0x1f2fdb0756a9e2fc6763e42a] rfl (by decide +kernel) ⟨cut,b.p14,b.p10,band.xx,boostFee,b.p11,b.p15,c0,mark0,band.mn,gate.cross3,b.p9,hereP,band.cap,mark1,b.p8,b.n0,cc73,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,(P:ℚ),joint,cr,sr] 23 0x8bfab78353f369680446d7c772007 [_h,_i,_g,_d,_e,_c,_f,_r,_l,_U,_4,qm,_o,_Q,jV,jW,jX,jY,_b] [0xb96e55ae79f06c603dcb01dc482,0x9cd055cffee6d7bd14e0,0x1d78766fbc1b3613f174,0x23a69de8343d31badcbe25e4,0x47cbe14d87f21724ee62,0x13f7e0f7540f7a467b0b011a,0x23a69de8343d31badcbe25e4,0x13f7e0f7540f7a467b0b011a,0x3076175ef263ee49fd9345c,0xafdfaa7e3de2f640b5a4db1,0xb08962af73f100345d8,0x97f1c803eec91adc0fe25d,0x5546c0bb919540afea88a8,0x56ec475bd600cc75dec1cad,0x83027d3a0275c27945c,0x9f38519381306c,0x95342805a61a4c,0x387cadb7309f7c9d14,0x21ab672148a9303ca3dc93bc,0x10ca72eb23d71a1ba2e91cca] rfl (by decide +kernel) ⟨b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,pp,mn,band.cap,band.cc,fee,cut,gate.cross3,mark1,G128high1Price,G128gapPrice,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,(P:ℚ),joint,cr,xr,sr] 24 0x5f688761bdf46fa1ff2ce9cbca74fc678ed17 [_I,_g,_d,_e,_c,_f,_r,_l,_U,_4,_A,fQ,_o,_Q,qE,qW,qq,qr,f0,_b] [0x4a0a0956527dfcd37505a74e0a352ac5130,0x195fca1ec7e18b338927e37adf3ce2ba,0x1bc58beb3c125ade30ba9ab811cd2e7b,0x323142e41beba5dceb7aedbee43ee8f,0xe40a71d24a74d55f0c3a1f15ed7f003,0x1bc58beb3c125ade30ba9ab811cd2e7b,0xe40a71d24a74d55f0c3a1f15ed7f003,0x2478a6b5749095d1cb670ef7509c17c,0x8802f7fa4ed4e7fb9145652c958b1c0,0xa867816cf2881895436ba21b3db4302,0x6acbca36f688b36598192aa9c211be,0x89e807118c630f6dd03e8c0c1d6,0x4c5fa85f66eb3f90ef38a4601b655b,0x3307e928114e85cf3c4b5c3ec651ba0,0x5ae43608fb0a688444f500520c0,0x33d937fe0915fa03dd41d6fd0,0x18f58d13f23173081c7ab6fea,0x9b133c177e1b44ddd96bc,0x1f71ff9a12b0b856d22e866c4e,0x6dfbc3b24ff3dd251b158426721ba3c,0xe3b96fd48427c2eb2c3dfc7367176b3] rfl (by decide +kernel) ⟨b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,pp,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,mark0,p0,p1,G128gapPrice,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · have levels73:P=128∨P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at level;omega
      rcases levels73 with heq|heq|heq|heq|heq
      ·have hereP:(P:ℚ)=128:=by exact_mod_cast heq
       have fineP:=band.fine (by omega)
       cases sel with
       | psi =>
        have mboost:=gain.1.2
        simp only at mboost
        rw[max_eq_right cut] at mboost
        rcases band.wedge73 heq with low73|wedge73|top73
        ·rcases scoreMiddle128x70 band heq with ⟨_,low74⟩|⟨_,low74⟩|⟨lo,_⟩|lo
         ·have payJoinG73p128x338psismall:=duo ⟨96128,0,-261760,59208,71672,-130880,-36920,0,3632,261760,0,0,-37822,0,3547,0,2626⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact JoinG73p128x338psismall⟩
          norm_num[Line53.total,Line53.offset] at payJoinG73p128x338psismall
          exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,cr,(P:ℚ),sr,joint] 23 334173511394467 [_c,_J,_z,jt,_g,_h,o4,_e,_i,_f,_o,qM,fR,_l,_w,_d,_B,_b] [427922051126,57003904,2153776,261760,778609,57003904,229159552,1186,20607936,11779200,20607936,1603472,210419527,100027833,16083346,41215872,20607936,106536320,35110344] rfl (by decide +kernel) ⟨b.p11,cc73,gate.short63,boostFee,b.p8,b.n0,payJoinG73p128x338psismall,b.p10,b.n1,b.p15,cut,low74,band.cap,mn,pp,b.p9,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
         ·have payJoinG73p128x338psismall:=duo ⟨96128,0,-261760,59208,71672,-130880,-36920,0,3632,261760,0,0,-37822,0,3547,0,2626⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact JoinG73p128x338psismall⟩
          norm_num[Line53.total,Line53.offset] at payJoinG73p128x338psismall
          exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,sr,(P:ℚ),joint,cr] 23 66855604337037 [_d,_l,q5,qb,_G,_c,fU,_e,_i,_h,qa,_g,qg,_f,_w,_o,_B,_b] [75231280576,4204992,3281762,158873,31672960,52352,11631488,242,4204992,4868736,48511616,11262559,11631488,439472,4204992,8409984,327184,20679040,7164168] rfl (by decide +kernel) ⟨b.p9,mn,boostFee,low74,gate.short41b,b.p11,payJoinG73p128x338psismall,b.p10,b.n1,b.n0,low73,b.p8,cc73,b.p15,pp,cut,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
         ·linarith only[lo,low73]
         ·linarith only[lo,low73]
        ·have payJoinG73p128x338psismall:=duo ⟨96128,0,-261760,59208,71672,-130880,-36920,0,3632,261760,0,0,-37822,0,3547,0,2626⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact JoinG73p128x338psismall⟩
         norm_num[Line53.total,Line53.offset] at payJoinG73p128x338psismall
         exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,joint,(P:ℚ),cr,sr] 23 0x1b05829975177d7 [q3,_z,_w,_g,o5,_e,_l,_d,o6,_i,_f,qd,_c,_8,_h,_F,_B,_b] [0x8e37fbb331a5,53507576,91616000,14425555200,16584075200,198842981,8335208000,5081332794,7773992800,415100,4122720000,8335208000,272513150,16584075200,753821600,80205843200,561215200,37287712000,12288620400] rfl (by decide +kernel) ⟨fine64,gate.short63,pp,b.p8,wedge73,b.p10,mn,b.p9,payJoinG73p128x338psismall,b.n1,b.p15,boostFee,b.p11,cc73,b.n0,b.p17,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
        ·have payJoinG73p128x338psismall:=duo ⟨96128,0,-261760,59208,71672,-130880,-36920,0,3632,261760,0,0,-37822,0,3547,0,2626⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact JoinG73p128x338psismall⟩
         norm_num[Line53.total,Line53.offset] at payJoinG73p128x338psismall
         exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,sr,(P:ℚ),joint,cr] 23 0x33cd95cb07bd0df5085 [q5,_j,_d,_w,_h,_e,_l,_F,_g,j5,_f,_D,fU,o7,_c,qg,_B,_b] [0x58648b49920fc5c0,34770463377795,0xa752b677e80,997843359206640,0x67612262d2580,9678442251461760,0x3c7dd77f1a7a0,671473420037220,66335584950960,0x7881d9d03d1e0,0xf23c32e242d5d,0x3c7dd77f1a7a0,89259213655800,40251599430,7852800,0x7881d9d03d1e0,85913078584080,4599341872995200,0x5827a56155858] rfl (by decide +kernel) ⟨boostFee,gate.wr72,b.p9,pp,b.n0,b.p10,mn,b.p17,b.p8,top73,b.p15,fine64,payJoinG73p128x338psismall,p0,b.p11,cc73,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
       | aux =>
        have mboost:=gain.1.2
        simp only at mboost
        have payJoinG73p128x338aux:=duo ⟨21293781504,3481619456,-55705911296,14748901168,13104054480,-25078588928,-3770513616,0,5534756257,15037795328,0,3279587072,-12010397648,2915577000,724568288,136729678,156999218⟩ 485929500 ⟨by decide,by decide,by decide,by rw[heq];exact JoinG73p128x338aux⟩
        norm_num[Line53.total,Line53.offset] at payJoinG73p128x338aux
        exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,joint,(P:ℚ),xr,sr,w2,cr] 25 0x828c8586b4fd098d [_g,_l,_e,_j,q1,_w,_T,qd,_F,_d,fJ,fV,_h,o8,_c,_f,_B,_b] [0xfd909d9098f00,964488433800,9264333825,841504789800,6963238912,2255669299200,1550619575100,5127362925,5887470675,70744612500,770760177300,36444712500,415106719275,6206305305600,150,964488433800,841504789800,2785295564800,1106167587600] rfl (by decide +kernel) ⟨b.p8,mn,b.p10,gate.wr72,band.cap,pp,band.xx,boostFee,b.p17,b.p9,mboost,cc73,b.n0,payJoinG73p128x338aux,b.p11,b.p15,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
       | skip =>
        have mboost:=gain.1.2
        have payJoinG73p128x412skip:=duo ⟨118392192,18188928,-291022848,65975904,79535520,-145511424,-52416288,0,8885753,97389952,0,13559616,-29729969,0,0,3732075,2061747⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact JoinG73p128x412skip⟩
        norm_num[Line53.total,Line53.offset] at payJoinG73p128x412skip
        exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,sr,(P:ℚ),cr,xr,joint] 24 0x6c9dfb5f0247a5 [_g,q5,_8,_l,_A,_w,qt,_o,_e,_h,_f,_j,o9,_c,_d,_B,_b] [101054688000,5919609600,51543675,444287650,1836178900,93301875,3053409650,9738995200,691883100,1355961600,20900851200,1355961600,24251904,100,5919609600,1355961600,9700761600,3298795200] rfl (by decide +kernel) ⟨b.p8,boostFee,cc73,mn,band.xx,pp,band.cap,cut,b.p10,b.n0,b.p15,gate.wr72,payJoinG73p128x412skip,b.p11,b.p9,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      ·have hereP:(P:ℚ)=256:=by exact_mod_cast heq
       have fineP:=band.fine256 (by omega)
       have payJoinG73p256x338:=prices ⟨1731899392,300099584,-4801593344,1074685472,1326111200,-2400796672,-657213920,0,44119437,1548093440,0,276301824,-701898516,0,65159508,2704682,48127382⟩  ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact JoinG73p256x338⟩
       norm_num[Line53.total,Line53.offset] at payJoinG73p256x338
       exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,(P:ℚ),xr,joint,cr,sr] 24 0xa892836fcf425c1 [_h,_S,_f,_0,_j,oa,qH,_e,_d,_g,_o,_V,_c,ob,qe,_B,_b] [320627018713600,550483968000,36427492125,50167296000,101425575,600199168,-165047452650,232214016000,50167296000,50167296000,129892454400,2988200100,3308957775,129892454400,150,1804776825,240079667200,80601410400] rfl (by decide +kernel) ⟨b.n0,band.mn,b.p15,band.xx,gate.wr72,hereP,band.cap,b.p10,b.p9,b.p8,cut,cc73,b.p11,payJoinG73p256x338,boostFee,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      ·have hereP:(P:ℚ)=512:=by exact_mod_cast heq
       have fineP:=band.fine512 (by omega)
       have payJoinG73p512x338:=prices ⟨107527772848230400,0,-301280646565324800,66558962283745800,84081360998916600,-150640323282662400,-40968810564484600,0,2699205161424491,74777351141520384,0,21556275217216000,-44477084255235782,0,4328095883456650,0,3025407376533900⟩  ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact JoinG73p512x338⟩
       norm_num[Line53.total,Line53.offset] at payJoinG73p512x338
       exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,joint,sr,(P:ℚ),cr] 23 0x13c96f96356709f6d3383fd [_d,_z,_e,_g,q1,qQ,qC,_i,_h,qc,_o,_1,_f,oc,_s,_c,_B,_k,_b] [0x4446c17eef752e2be400,0x162cbc3444138a400,0x42e5d26dc39e800,0x162cbc3444138a400,0x374e7203dcfd89000,0x4cec3bf25417a6800,0xc72e7059fd15ea6,-0x742e90c36bff71754,0xbc265fd4b62dc800,0xe7fa0c9862cd9f800,0x1636934953ce6ddb,0x1330e15fae1db5f4,0x26232bddb2f742a87,0x162cbc3444138a400,1186,0x2d66aab4bb8045b00,0x374e7203dcfd89000,0x6a5b618c8200fd800,-0x2d66aab4bb8045b00,0x223bfb4f777fc4488] rfl (by decide +kernel) ⟨b.p9,gate.short63,b.p10,b.p8,band.cap,boostFee,hereP,b.n1,b.n0,cc73,cut,band.mn,b.p15,payJoinG73p512x338,b.p14,b.p11,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      ·have hereP:(P:ℚ)=1024:=by exact_mod_cast heq
       have fineP:=band.fine512 (by omega)
       have payJoinG73p1024x338:=prices ⟨1871996560201537536,0,-5251474460037371904,1157787829683142320,1467949400335543632,-2625737230018685952,-714208730518395216,0,47620012528588093,1223886272522319872,0,376870334908574208,-775581318963117776,0,73755347806292022,0,53465871993417936⟩  ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact JoinG73p1024x338⟩
       norm_num[Line53.total,Line53.offset] at payJoinG73p1024x338
       exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,sr,(P:ℚ),cr,joint] 23 0x15a80b5d6e08c031c23cd3fd [_i,_s,_g,_d,_c,q5,_h,od,f7,_e,_P,_8,_z,fT,_o,_f,_B,_k,_b] [0x73dcbae3eb9c8a196a400,0xccf8c54e7ce5f7800,0xd7d21d7aea45ad3c4a,0x3c2da5ff4586845800,0x183aee1967dd299400,0x3c2da5ff4586845800,0xdbffdbf20f0b88e8,0xfcdcdf88e74d29f800,1186,0x275801adb22bb0f8,0x183aee1967dd299400,0x7d025926ae275396ab,0x187e3e66986ec724d,0x48e0fc32a9905800,-0x125ea65b43193c9922c,0x12ace99ddbbd6e648,0x183aee1967dd299400,0x73ddb0f48b947be800,-0xd7d21d7aea45ad3c4a,0x25380c2cd8a5c1b5b0] rfl (by decide +kernel) ⟨b.n1,b.p14,b.p8,b.p9,b.p11,boostFee,b.n0,payJoinG73p1024x338,fineP,b.p10,band.mn,cc73,gate.short63,hereP,cut,b.p15,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      ·have hereP:(P:ℚ)=2048:=by exact_mod_cast heq
       have fineP:=band.fine2048 (by omega)
       exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,(P:ℚ),cr,joint,xr,sr] 24 0x2b861fa25c9601 [_g,_h,_S,oe,qI,_A,_j,_e,_c,_f,_o,of,_d,qH,qe,_M,_i,_B,_b] [517193129400,2110246000,33199050,593044600,400,-2658915400,263900,9715011,804377400,2110246000,804377400,49885100,508400,804377400,20000,29183300,45072400,187649225,3885764200,1309568200] rfl (by decide +kernel) ⟨b.p8,b.n0,band.mn,mark0,hereP,band.xx,gate.wr72,b.p10,b.p11,b.p15,cut,b.s,b.p9,band.cap,boostFee,cc73,b.n1,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,0,0,(P:ℚ),cr,xr,sr,joint] 24 0xac48f3d77e40fb56a8be697727ed8a77 [_I,_h,_g,_d,_c,_F,_r,_l,_E,qm,_o,_Q,_9,qJ,fW,fX,f9,_b] [0xe47206586c3117178d49b671882af0,0x3cfdfc6964826ef52f1d247b90,0x4c302b23d79283511baee326f74,0xf673aa568807aff2b2ae07f3b0,0xa026f728b0b81ee77574ce89b8,0xf673aa568807aff2b2ae07f3b0,0x3c32b3195249c37a8ca0f78684,0x1a2f1b78035006ffd435591450,0x13955eacb04c00687bc04b4a16a,0x3ee2e23a2721518742b3fc83a,0x4658c91a3f606fd20bc2176b6,0x5dbcd109ee3f75468f51338066,0x83acac21f273a3cd388864,0x174592f0603a49e137e3572b8,0x1b97c51665babec46ea0,0x1db8f41c076c819191108,0x9090d4b4a4595ae3ac48,0x43dce9269cb3235687f321cf1b,0xc23fa700959f2b94b4ec5bebe4] rfl (by decide +kernel) ⟨b.n3,b.n0,b.p8,b.p9,b.p11,b.p17,pp,mn,band.cc,fee,cut,gate.cross3,fine64,p0,G128high1Price,G128gapPrice,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,(P:ℚ),cr,xr,sr,joint] 24 0xb6c11314cbe279ad76d5be0f [_h,_I,_g,_e,_c,_f,_F,_r,_l,_E,_T,qm,_o,_G,_9,qJ,fa,fb,_b] [0x107aa2917477298a13e9cf4,0x94a0773f7aea03f0c,0x21838254539e1ee1e4,0x10718ff03b08f0c9f82,0x6bdecf5ac8467e693e,0x10718ff03b08f0c9f82,0x6bdecf5ac8467e693e,0x6bdecf5ac8467e693e,0x2e5ad20b896b92da70,0x18dff2d8e9d777e5ef8,0x63fc16a6c64efb162,0x30cf646a16e11bf6,0x8119fc6440764cbfe,0x496aba28269b0000cb,0x19adaa5c779d2b286,0x3066f9917d6f5110,3943789852848,61656349953112,0x1564a69f8b095384e5e,0x16217cd8823c1932314] rfl (by decide +kernel) ⟨b.n0,b.n3,b.p8,b.p10,b.p11,b.p15,b.p17,pp,mn,band.cc,band.xx,fee,cut,gate.short41b,fine64,p0,c0,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · rcases levels70 with heq|heq|large
      · have hh:(P:ℚ)=128:=by exact_mod_cast heq
        have l_quota70g158h128mid:=prices ⟨27444720445,8722361722,-13484026484,2981182562,3760848180,-6742014742,-1831803643,0,164975483,13484034484,0,100000006000,-2025762747,100,199347461,0,136486545⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact quota70g158h128mid⟩
        norm_num[Line53.total,Line53.offset] at l_quota70g158h128mid
        have l_quota70g158h128strong:=prices ⟨27444720445,8722361722,-13484026484,3006147007,3735883735,-6742014742,-1820156420,0,99685925,5143361072,0,100000006000,-1993128635,100,180754846,9426358,137981797⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact quota70g158h128strong⟩
        norm_num[Line53.total,Line53.offset] at l_quota70g158h128strong
        have l_quota70g158h128top:=prices ⟨27444720445,8722361722,-13484026484,2997079796,3744950946,-6742014742,-1794504737,0,77465158,5000,0,100000006000,-1987180700,100,180212364,9358548,137584622⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact quota70g158h128top⟩
        norm_num[Line53.total,Line53.offset] at l_quota70g158h128top
        rcases scoreMiddle128x70 band heq with ⟨geom0,geom1⟩|⟨geom0,geom1⟩|⟨geom0,geom1⟩|geom0
        ·apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,joint,cr,xr,sr,(P:ℚ),(17 * x 6 / 20)] 25 0x47c127c9ad6170d3658edf8b [_h,_g,_d,_e,_c,_f,_z,q1,_E,_T,qm,fc,_N,_l,_o,fd,fe,_x,_b,_y] [0x520fd39c90fbbcda65fd4,0x6a81e6f1053766392c,0x13ab53b23458c26b09a,0xa0b0a67cbdeebf7ca6,0xa0b0a67cbdeebf7ca6,0x13ab53b23458c26b09a,0xa0b0a67cbdeebf7ca6,0xf3675cfdf57e6990,0x824649f2c1b3684a10,0x26a603e954ee83681,0x52504db276326,0x20064c8a82b836151,2194888473576,0xbb082078da5842774,0x3af681f1bc60d2132e,0x143330163db279fa59,0xfad86b84dc,0x29140ef1138a5a88ff0,0x45698415ea611c9d20,0x57725ffb3150a86210,-0x37879cde551a7d4a8] rfl (by decide +kernel) ⟨b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short63,band.cap,band.cc,band.xx,fee,mark0,pp,mn,cut,l_quota70g158h128mid,geom1,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
        ·have hereP:(P:ℚ)=128:=by exact_mod_cast heq
         have fineP:=band.fine (by omega)
         cases sel with
         | psi =>
          have mboost:=gain.1.2
          simp only at mboost
          rw[max_eq_right cut] at mboost
          obtain ⟨modeShift,JShift,⟨jbound,shapeShift⟩,tabShift⟩:=jB72
          cases modeShift
          ·obtain ⟨DShift,hmin,md,sd73,je73,we73,region73⟩:=shapeShift heq
           rw[max_eq_right cut] at sd73
           have jd73:=je73 rfl
           rcases region73 with sa|sa|sa|⟨sa,sb⟩|⟨sa,sb,sc⟩
           ·apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,cr,joint,(P:ℚ),sr,(17 * x 6 / 20)] 24 0x339aab43521bb531af [_i,_c,fY,_f,_g,q0,_o,_t,_l,qj,_e,_h,qA,_j,_d,_K,_u,_b,_v] [0xb79224a55c7178,4789234204575,0xe29953b473ee,47500,0x733ffc37ee16,0xe29953b473ee,1620777721875,0xe5bc4fac72d,85378004158750,45217042970875,0xbee4e59048f2,0x733ffc37ee16,73937570221650,320245818995000,751733627733,0x733ffc37ee16,3918167721250,53935895936000,70803085847500,-2696794796800] rfl (by decide +kernel) ⟨b.n1,b.p11,l_quota70g158h128mid,b.p15,b.p8,boostFee,cut,pp,mn,sa,b.p10,b.n0,geom1,gate.wr72,b.p9,cc73,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
           ·linarith only[geom0,sa]
           ·have paycommonBillShift73:=tabShift ⟨7424,7424,-20480,4676,5564,-10240,-2748,0,274,20480,0,772707852288,-3112,0,305,0,164⟩ 0 104 ⟨by decide,by decide,by decide,by rw[heq];exact commonBillShift73 .psi⟩
            norm_num[Line53.total,Line53.offset] at paycommonBillShift73
            apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,JShift,DShift,(P:ℚ),sr,joint,cr,(17 * x 6 / 20)] 26 0x716d4242cb283 [_j,fZ,_i,_t,g0,_g,_c,_h,_o,_d,_e,jd,_f,q0,_l,qk,qv,g1,_p,_b,_q] [10573604000,1549612,6825000,391247300,38527125,2678000,527010000,527010000,2403334600,41137875,262446000,262446000,1344000,262446000,12625,69674250,29300,8990625,65625,113364000,153431250,-5668200] rfl (by decide +kernel) ⟨gate.wr72,jd73,b.n1,pp,sd73,b.p8,b.p11,b.n0,cut,b.p9,b.p10,sa,b.p15,boostFee,mn,gate.highPeak72,cc73,paycommonBillShift73,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
           ·linarith only[sb,geom0]
           ·linarith only[sb,geom0]
          ·obtain ⟨DShift,hmin,md,sd73,je73,we73,region73⟩:=shapeShift heq
           rw[max_eq_right cut] at sd73
           have wd73:=we73 rfl
           rw[max_eq_right cut] at wd73
           rcases region73 with sa|sa|sa|⟨sa,sb⟩|⟨sa,sb,sc⟩
           ·apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,joint,sr,(P:ℚ),cr,(17 * x 6 / 20)] 24 0x339aab43521bb531af [q7,qQ,_h,og,_g,_j,qc,_o,qj,_c,_t,_f,_i,_l,_d,_e,_u,_b,_v] [0xb79224a55c7178,320245818995000,1620777721875,73937570221650,47500,0xe29953b473ee,751733627733,3918167721250,0xe5bc4fac72d,0xbee4e59048f2,0xe29953b473ee,85378004158750,0x733ffc37ee16,4789234204575,45217042970875,0x733ffc37ee16,0x733ffc37ee16,53935895936000,70803085847500,-2696794796800] rfl (by decide +kernel) ⟨geom1,boostFee,b.n0,l_quota70g158h128mid,b.p8,gate.wr72,cc73,cut,sa,b.p11,pp,b.p15,b.n1,mn,b.p9,b.p10,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
           ·linarith only[geom0,sa]
           ·have payJoinG73p128x425bpsidnewD3:=tabShift ⟨29184,29184,-78720,18816,20544,-39360,-10368,0,856,78720,0,80609280,-12162,0,1185,0,384⟩ 661 0 ⟨by decide,by decide,by decide,by rw[heq];exact JoinG73p128x425bpsidnewD3⟩
            norm_num[Line53.total,Line53.offset] at payJoinG73p128x425bpsidnewD3
            apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,DShift,(P:ℚ),sr,cr,joint,w2,(17 * x 6 / 20)] 26 4626848299553641 [_d,fI,_s,oh,_c,_h,_o,_g,qg,_f,_l,_i,_e,oi,oj,_z,ok,jl,_p,_k,_b,_q] [158894612544,597139200,80293056,148776188,3710400,1231460800,5462148800,96856350,1231460800,16542200,597139200,95251587,832133600,597139200,3042528,12773825,3657200,38650,-206622900,266992000,-148776188,363619200,-13349600] rfl (by decide +kernel) ⟨b.p9,md,b.p14,sd73,b.p11,b.n0,cut,b.p8,cc73,b.p15,mn,b.n1,b.p10,sa,mboost,gate.short63,payJoinG73p128x425bpsidnewD3,hereP,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
           ·linarith only[sb,geom0]
           ·linarith only[sb,geom0]
          ·simp only[JFee72] at jbound
           have payJoinG73p128x338jpsiz:=tabShift ⟨230101321856,34793383680,-916998956544,224381111684,234118366588,-458499478272,-5720210172,0,98658987057,295438339840,0,114199078208,-262367291019,0,37222950146,0,4336621127⟩ 0 0 (liftJetPrice73 ⟨by decide,by decide,by decide,by rw[heq];exact JoinG73p128x338jpsiz⟩)
           norm_num[Line53.total,Line53.offset] at payJoinG73p128x338jpsiz
           apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,(P:ℚ),joint,cr,sr,(17 * x 6 / 20)] 24 0xeb7216407c9b371daf [_e,_I,qA,_g,_h,_7,_i,qk,_c,_f,_s,qf,_d,ol,_o,qu,_u,_k,_b,_v] [0x953a977c20ad05bc,716050661720250,18813730094555,443157509760000,967574361277750,5170786634527080,0x869840d0ef1c,0x59e33d83e1048,3367250045996,967574361277750,716050661720250,0x70aba92dd352,3252465845250,716050661720250,3000,27502805335375,-544249377109500,0xe26f99e87c7c,-0x70aba92dd352,336571667526000,-0xb52614b9fd3] rfl (by decide +kernel) ⟨b.p10,b.n3,geom1,b.p8,b.n0,cc73,b.n1,gate.highPeak72,b.p11,b.p15,b.p14,boostFee,b.p9,payJoinG73p128x338jpsiz,cut,hereP,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
         | aux =>
          have mboost:=gain.1.2
          simp only at mboost
          have payJoinG73p128x351aux:=duo ⟨577280,577280,-1786880,461260,432180,-893440,-116020,0,187225,1786880,0,158080,-398276,97812,25235,2104,5166⟩ 16302 ⟨by decide,by decide,by decide,by rw[heq];exact JoinG73p128x351aux⟩
          norm_num[Line53.total,Line53.offset] at payJoinG73p128x351aux
          apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,(P:ℚ),w2,cr,joint,xr,sr,(17 * x 6 / 20)] 26 0x2cf84088fbe76d [_r,_o,om,qa,on,_j,_e,oo,_7,_h,_d,_c,_f,_l,_i,_g,je,_L,_p,_b,_q] [3742402368000,1654011750,242846250,38717250,2840933125,4750,9961856,1823008000,6134625,444659375,15513132800,1823008000,3157920000,1823008000,248353875,2811766400,3157920000,4243840000,2498500,714752000,1095492500,-35737600] rfl (by decide +kernel) ⟨pp,cut,mboost,geom0,payJoinG73p128x351aux,gate.wr72,b.p10,boostFee,cc73,b.n0,b.p9,b.p11,b.p15,mn,b.n1,b.p8,geom1,band.xx,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
         | skip =>
          have mboost:=gain.1.2
          obtain ⟨modeShift,JShift,⟨jbound,shapeShift⟩,tabShift⟩:=jB72
          cases modeShift
          ·obtain ⟨DShift,hmin,md,sd73,je73,we73,region73⟩:=shapeShift heq
           rw[max_eq_right cut] at sd73
           have jd73:=je73 rfl
           rcases region73 with sa|sa|sa|⟨sa,sb⟩|⟨sa,sb,sc⟩
           ·apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,cr,joint,(P:ℚ),sr,(17 * x 6 / 20)] 24 0x339aab43521bb531af [_i,_c,fY,_f,_g,q0,_o,_t,_l,qj,_e,_h,qA,_j,_d,_K,_u,_b,_v] [0xb79224a55c7178,4789234204575,0xe29953b473ee,47500,0x733ffc37ee16,0xe29953b473ee,1620777721875,0xe5bc4fac72d,85378004158750,45217042970875,0xbee4e59048f2,0x733ffc37ee16,73937570221650,320245818995000,751733627733,0x733ffc37ee16,3918167721250,53935895936000,70803085847500,-2696794796800] rfl (by decide +kernel) ⟨b.n1,b.p11,l_quota70g158h128mid,b.p15,b.p8,boostFee,cut,pp,mn,sa,b.p10,b.n0,geom1,gate.wr72,b.p9,cc73,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
           ·linarith only[geom0,sa]
           ·have paycommonBillShift73:=tabShift ⟨7424,7424,-20480,4676,5564,-10240,-2748,0,274,20480,0,772707852288,-3112,0,305,0,164⟩ 0 104 ⟨by decide,by decide,by decide,by rw[heq];exact commonBillShift73 .skip⟩
            norm_num[Line53.total,Line53.offset] at paycommonBillShift73
            apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,JShift,DShift,(P:ℚ),sr,joint,cr,(17 * x 6 / 20)] 26 0x716d4242cb283 [_j,fZ,_i,_t,g0,_g,_c,_h,_o,_d,_e,jd,_f,q0,_l,qk,qv,g1,_p,_b,_q] [10573604000,1549612,6825000,391247300,38527125,2678000,527010000,527010000,2403334600,41137875,262446000,262446000,1344000,262446000,12625,69674250,29300,8990625,65625,113364000,153431250,-5668200] rfl (by decide +kernel) ⟨gate.wr72,jd73,b.n1,pp,sd73,b.p8,b.p11,b.n0,cut,b.p9,b.p10,sa,b.p15,boostFee,mn,gate.highPeak72,cc73,paycommonBillShift73,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
           ·linarith only[sb,geom0]
           ·linarith only[sb,geom0]
          ·simp only[JFee72] at jbound
           have payJoinG73p128x351jskipd:=tabShift ⟨30080,30080,-73216,17248,19360,-36608,-12832,0,2537,43136,0,0,-8055,0,0,958,557⟩ 0 84 (liftJetPrice73 ⟨by decide,by decide,by decide,by rw[heq];exact JoinG73p128x351jskipd⟩)
           norm_num[Line53.total,Line53.offset] at payJoinG73p128x351jskipd
           apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,sr,(P:ℚ),xr,joint,cr,JShift,(17 * x 6 / 20)] 26 5160715616010485 [q5,_i,qa,_f,_g,_T,_w,_d,je,_e,_j,_l,op,_o,fl,_c,g2,_h,_p,_b,_q] [695407776000,6614375,846844800,390045125,594336000,1446560000,11376250,398311250,594336000,1024480000,594336000,4081792,295587250,47500,146223500,3990000,1446560000,60253750,6051129600,292864000,409640000,-14643200] rfl (by decide +kernel) ⟨boostFee,b.n1,geom0,b.p15,b.p8,band.xx,pp,b.p9,geom1,b.p10,gate.wr72,mn,payJoinG73p128x351jskipd,cut,jbound,b.p11,cc73,b.n0,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
          ·simp only[JFee72] at jbound
           have payJoinG73p128x338jskipz:=tabShift ⟨264894705536,34793383680,-916998956544,224381111684,234118366588,-458499478272,-5720210172,0,98658987057,295438339840,0,96802386368,-262367291019,0,37222950146,0,4336621127⟩ 0 0 (liftJetPrice73 ⟨by decide,by decide,by decide,by rw[heq];exact JoinG73p128x338jskipz⟩)
           norm_num[Line53.total,Line53.offset] at payJoinG73p128x338jskipz
           apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,(P:ℚ),cr,joint,sr,(17 * x 6 / 20)] 24 0x9593267dc3693dd095b42f4badf [_j,_o,_f,_d,_g,oq,_c,_M,_i,_h,_e,_s,qf,fk,qb,qu,_u,_k,_b,_v] [0x6cd75884a09c59b62156a1c08,0x1f2054d39d8415f4a0fb,0xeea8170d0cfd1aaff65b,0x19cadafdadd6b3bffaf14a,0x19cadafdadd6b3bffaf14a,0x23004aafa1cf4721cf78f2,0x77d0c96c732c,0x23004aafa1cf4721cf78f2,0x565e01f2f124024612fb4,0x3d9f4e6fe26f3c42c99751,0xba7aa17e155c97767640ce,0x19cadafdadd6b3bffaf14a,0x44bdf19c28acc75d0cfbe,0x209ec9661537ea293eea,328815085141300,0x11ee53267cd9d8f5313848,-0x144214c7eda6fded034a28,0x8b946c91c5a4a814e8400,-0x44bdf19c28acc75d0cfbe,0xca18a0dbd0379f5f49e4c,-0x6fa9f0749e1d5343ed00] rfl (by decide +kernel) ⟨gate.wr72,cut,b.p15,b.p9,b.p8,payJoinG73p128x338jskipz,b.p11,cc73,b.n1,b.n0,b.p10,b.p14,boostFee,l_quota70g158h128mid,geom1,hereP,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
        ·have hereP:(P:ℚ)=128:=by exact_mod_cast heq
         have fineP:=band.fine (by omega)
         cases sel with
         | psi =>
          have mboost:=gain.1.2
          simp only at mboost
          rw[max_eq_right cut] at mboost
          obtain ⟨modeShift,JShift,⟨jbound,shapeShift⟩,tabShift⟩:=jB72
          cases modeShift
          ·obtain ⟨DShift,hmin,md,sd73,je73,we73,region73⟩:=shapeShift heq
           rw[max_eq_right cut] at sd73
           have jd73:=je73 rfl
           rcases region73 with sa|sa|sa|⟨sa,sb⟩|⟨sa,sb,sc⟩
           ·linarith only[sa,geom0]
           ·apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,cr,joint,(P:ℚ),xr,sr,(17 * x 6 / 20)] 25 0x336207ba7bbf29d58a9 [g3,_W,_i,_o,_f,qR,_A,_h,_d,_t,_e,_l,_c,q4,_K,_j,_g,_x,_b,_y] [0x5bd4f82b163bc80,760000,0x64fb050cf86fd,76627747273200,0xdd035ed454b0,0x73b654a565c60,26141078180000,1778124120000,0x433eee9bce520,0x73b654a565c60,0x498ab052987c0,0x73b654a565c60,731654067215875,0xe222fb46fc3e0,29687500,29436760040000,0xaf06d0db550,0xe222fb46fc3e0,862974334976000,0x40bd0911c0b80,-43148716748800] rfl (by decide +kernel) ⟨l_quota70g158h128top,sa,b.n1,cut,b.p15,boostFee,band.xx,b.n0,b.p9,pp,b.p10,mn,b.p11,fine64,cc73,gate.wr72,b.p8,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
           ·have paycommonBillShift73:=tabShift ⟨7424,7424,-20480,4676,5564,-10240,-2748,0,274,20480,0,772707852288,-3112,0,305,0,164⟩ 0 104 ⟨by decide,by decide,by decide,by rw[heq];exact commonBillShift73 .psi⟩
            norm_num[Line53.total,Line53.offset] at paycommonBillShift73
            apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,cr,(P:ℚ),sr,JShift,DShift,joint,(17 * x 6 / 20)] 26 0x561f68db4553f [_J,q6,_l,_w,_e,jt,_d,_i,_g,qK,_f,g5,_j,g6,_h,qL,_c,_o,_p,_b,_q] [15977270400,6832875,246120,52917270,29280615,199248000,9595,199248000,298099200,400176000,5187000,199248000,49875,1198848,2035280,1826630400,1021440,400176000,31229625,86016000,116607750,-4300800] rfl (by decide +kernel) ⟨cc73,geom0,mn,pp,b.p10,boostFee,b.p9,b.n1,b.p8,jd73,b.p15,paycommonBillShift73,gate.wr72,sd73,b.n0,sa,b.p11,cut,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
           ·apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,(P:ℚ),sr,DShift,cr,joint,xr,(17 * x 6 / 20)] 26 0x3360e05d6768fa021e9 [_o,_r,_d,_f,_c,g7,_i,g8,_e,_9,_h,_l,_X,ql,_j,_g,jq,_V,_p,_b,_q] [0x3700bcf8375ab80,0xdd035ed454b0,0xb21c5ea54d80,0x73b654a565c60,0x73b654a565c60,0xe222fb46fc3e0,26141078180000,76627747273200,760000,0x73b654a565c60,29687500,0x433eee9bce520,731654067215875,0x64fb050cf86fd,1778124120000,0xaf06d0db550,0xe222fb46fc3e0,548962641780000,29436760040000,862974334976000,0x40bd0911c0b80,-43148716748800] rfl (by decide +kernel) ⟨cut,pp,b.p9,b.p15,b.p11,sd73,b.n1,l_quota70g158h128top,b.p10,fine64,b.n0,mn,sb,band.xx,gate.wr72,b.p8,sa,cc73,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
           ·apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,xr,cr,joint,(P:ℚ),sr,(17 * x 6 / 20)] 25 0xbec20a7222725a3a9 [_g,_2,_E,_d,_f,_e,_c,_D,_Y,g9,_h,_o,_G,_Z,_6,ga,_i,_x,_b,_y] [0x6e83213d0bae00,57709217072800,26203934400,216902442400,29448304983200,29448304983200,29448304983200,57709217072800,437500,26821749830225,11200,0xd55ff719200,3489404333200,174315044112,0x9eb95614d8f,18198330024000,385236941600,1578800336736,0xb3b95662480,0xf43bf4f1980,-617526873760] rfl (by decide +kernel) ⟨b.p8,band.xx,band.cc,b.p9,b.p15,b.p10,b.p11,fine64,sb,l_quota70g158h128top,b.n0,cut,gate.short41b,sc,pp,boostFee,b.n1,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
          ·obtain ⟨DShift,hmin,md,sd73,je73,we73,region73⟩:=shapeShift heq
           rw[max_eq_right cut] at sd73
           have wd73:=we73 rfl
           rw[max_eq_right cut] at wd73
           rcases region73 with sa|sa|sa|⟨sa,sb⟩|⟨sa,sb,sc⟩
           ·linarith only[geom0,sa]
           ·apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,(P:ℚ),cr,joint,xr,sr,(17 * x 6 / 20)] 25 0x336207ba7bbf29d58a9 [_e,_r,_i,_h,ju,_d,_c,_f,_l,_D,_o,_W,_M,qe,_A,_j,_g,_x,_b,_y] [0x5bd4f82b163bc80,0x73b654a565c60,0x498ab052987c0,76627747273200,0x433eee9bce520,760000,0x73b654a565c60,0xe222fb46fc3e0,0x73b654a565c60,731654067215875,29687500,0xdd035ed454b0,0x64fb050cf86fd,29436760040000,26141078180000,1778124120000,0xaf06d0db550,0xe222fb46fc3e0,862974334976000,0x40bd0911c0b80,-43148716748800] rfl (by decide +kernel) ⟨b.p10,pp,b.n1,b.n0,l_quota70g158h128top,b.p9,b.p11,b.p15,mn,fine64,cut,sa,cc73,boostFee,band.xx,gate.wr72,b.p8,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
           ·have payJoinG73p128x425bpsidnewD3:=tabShift ⟨29184,29184,-78720,18816,20544,-39360,-10368,0,856,78720,0,80609280,-12162,0,1185,0,384⟩ 661 0 ⟨by decide,by decide,by decide,by rw[heq];exact JoinG73p128x425bpsidnewD3⟩
            norm_num[Line53.total,Line53.offset] at payJoinG73p128x425bpsidnewD3
            apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,(P:ℚ),DShift,w2,joint,sr,cr,(17 * x 6 / 20)] 26 924729259001817 [_h,_f,_d,_c,or,os,_g,q6,ot,_G,_e,ou,_o,_l,jp,_i,ov,qu,_p,_b,_q] [81202874560,1116389440,118694400,118694400,247025600,16723392,2660525,247025600,22117158,633696,731440,118694400,772800,19226950,3399201,3445400,181609120,8050,-43035300,51824000,75734400,-2591200] rfl (by decide +kernel) ⟨b.n0,b.p15,b.p9,b.p11,md,mboost,b.p8,geom0,sa,gate.short41b,b.p10,sd73,cut,mn,cc73,b.n1,payJoinG73p128x425bpsidnewD3,hereP,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
           ·apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,joint,DShift,sr,cr,(P:ℚ),xr,(17 * x 6 / 20)] 26 0x3360e05d6768fa021e9 [_c,q3,_h,_f,q9,ow,_e,_i,_g,_j,_l,_d,ox,_X,_o,ql,_N,oy,_p,_b,_q] [0x3700bcf8375ab80,0xe222fb46fc3e0,29687500,0x433eee9bce520,0x73b654a565c60,548962641780000,26141078180000,0x73b654a565c60,76627747273200,0xe222fb46fc3e0,0xaf06d0db550,731654067215875,0x73b654a565c60,760000,0x64fb050cf86fd,0xdd035ed454b0,1778124120000,0xb21c5ea54d80,29436760040000,862974334976000,0x40bd0911c0b80,-43148716748800] rfl (by decide +kernel) ⟨b.p11,fine64,b.n0,b.p15,sa,sd73,b.p10,b.n1,b.p8,gate.wr72,mn,b.p9,l_quota70g158h128top,sb,cut,band.xx,pp,cc73,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
           ·apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,sr,(P:ℚ),joint,cr,(17 * x 6 / 20)] 24 0x5ff7736bb3a72ab09 [q5,_D,_g,_Z,_c,_o,_w,_j,_Y,_f,gc,q8,_d,_i,_h,_e,_u,_b,_v] [0x3aced89852d080,192659240000,1187500,28891196400000,5510081320875,28891196400000,1766536864000,9086704400000,87663628448,0xb951ca82895,0xd96a237d700,3040000,114682480000,0xd96a237d700,1221611071200,65338381342400,0xd96a237d700,6289439616000,8155421680000,-314471980800] rfl (by decide +kernel) ⟨boostFee,fine64,b.p8,sc,b.p11,cut,pp,gate.wr72,sb,b.p15,G128high1Price,band.cc,b.p9,b.n1,b.n0,b.p10,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
          ·simp only[JFee72] at jbound
           have payJoinG73p128x338jpsiz:=tabShift ⟨230101321856,34793383680,-916998956544,224381111684,234118366588,-458499478272,-5720210172,0,98658987057,295438339840,0,114199078208,-262367291019,0,37222950146,0,4336621127⟩ 0 0 (liftJetPrice73 ⟨by decide,by decide,by decide,by rw[heq];exact JoinG73p128x338jpsiz⟩)
           norm_num[Line53.total,Line53.offset] at payJoinG73p128x338jpsiz
           apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,cr,joint,(P:ℚ),sr,(17 * x 6 / 20)] 24 0xeb9115497fb91fddaf [gd,_i,_s,_K,_c,_f,q0,_e,_I,_o,jh,_d,_g,_h,qk,qw,_u,_b,_k,_v] [0x991a789c846a1dbc,3000,0x59e33d83e1048,0x70aba92dd352,0x869840d0ef1c,967574361277750,716050661720250,3252465845250,716050661720250,18813730094555,27502805335375,443157509760000,716050661720250,967574361277750,5170786634527080,3367250045996,-544249377109500,0xe26f99e87c7c,336571667526000,-0x70aba92dd352,-0xb52614b9fd3] rfl (by decide +kernel) ⟨payJoinG73p128x338jpsiz,b.n1,b.p14,cc73,b.p11,b.p15,boostFee,b.p10,b.n3,cut,geom1,b.p9,b.p8,b.n0,gate.highPeak72,hereP,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
         | aux =>
          have mboost:=gain.1.2
          simp only at mboost
          have payJoinG73p128x352aux:=duo ⟨7770415360,7770415360,-23798785920,6210230580,5689162380,-11899392960,-1560184780,0,2368665290,7965868160,0,2064488800,-5202438649,1256452218,307340755,56743061,73523989⟩ 209408703 ⟨by decide,by decide,by decide,by rw[heq];exact JoinG73p128x352aux⟩
          norm_num[Line53.total,Line53.offset] at payJoinG73p128x352aux
          apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,(P:ℚ),cr,joint,xr,sr,w2,(17 * x 6 / 20)] 26 0xf4a1be3099f598ed [_g,_r,_i,oz,jj,_j,_e,_d,_o,_h,_c,_l,_M,_f,qe,_A,oA,_p,_b,_q] [0x9a512e48cb180,4447739200000,2247525722250,3901066160800,500,1991467040000,13966129632,2535325616000,2535325616000,335250650000,21707881441600,4447739200000,368883269000,592166322500,2535325616000,9190498625,7092882625,52352175750,0xe94f14d000,1552557645000,-50102707200] rfl (by decide +kernel) ⟨b.p8,pp,b.n1,payJoinG73p128x352aux,geom1,gate.wr72,b.p10,b.p9,cut,b.n0,b.p11,mn,cc73,b.p15,boostFee,band.xx,mboost,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
         | skip =>
          have mboost:=gain.1.2
          obtain ⟨modeShift,JShift,⟨jbound,shapeShift⟩,tabShift⟩:=jB72
          cases modeShift
          ·obtain ⟨DShift,hmin,md,sd73,je73,we73,region73⟩:=shapeShift heq
           rw[max_eq_right cut] at sd73
           have jd73:=je73 rfl
           rcases region73 with sa|sa|sa|⟨sa,sb⟩|⟨sa,sb,sc⟩
           ·linarith only[sa,geom0]
           ·apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,cr,joint,(P:ℚ),xr,sr,(17 * x 6 / 20)] 25 0x336207ba7bbf29d58a9 [g3,_W,_i,_o,_f,qR,_A,_h,_d,_t,_e,_l,_c,q4,_K,_j,_g,_x,_b,_y] [0x5bd4f82b163bc80,760000,0x64fb050cf86fd,76627747273200,0xdd035ed454b0,0x73b654a565c60,26141078180000,1778124120000,0x433eee9bce520,0x73b654a565c60,0x498ab052987c0,0x73b654a565c60,731654067215875,0xe222fb46fc3e0,29687500,29436760040000,0xaf06d0db550,0xe222fb46fc3e0,862974334976000,0x40bd0911c0b80,-43148716748800] rfl (by decide +kernel) ⟨l_quota70g158h128top,sa,b.n1,cut,b.p15,boostFee,band.xx,b.n0,b.p9,pp,b.p10,mn,b.p11,fine64,cc73,gate.wr72,b.p8,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
           ·have paycommonBillShift73:=tabShift ⟨7424,7424,-20480,4676,5564,-10240,-2748,0,274,20480,0,772707852288,-3112,0,305,0,164⟩ 0 104 ⟨by decide,by decide,by decide,by rw[heq];exact commonBillShift73 .skip⟩
            norm_num[Line53.total,Line53.offset] at paycommonBillShift73
            apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,cr,(P:ℚ),sr,JShift,DShift,joint,(17 * x 6 / 20)] 26 0x561f68db4553f [_J,q6,_l,_w,_e,jt,_d,_i,_g,qK,_f,g5,_j,g6,_h,qL,_c,_o,_p,_b,_q] [15977270400,6832875,246120,52917270,29280615,199248000,9595,199248000,298099200,400176000,5187000,199248000,49875,1198848,2035280,1826630400,1021440,400176000,31229625,86016000,116607750,-4300800] rfl (by decide +kernel) ⟨cc73,geom0,mn,pp,b.p10,boostFee,b.p9,b.n1,b.p8,jd73,b.p15,paycommonBillShift73,gate.wr72,sd73,b.n0,sa,b.p11,cut,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
           ·apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,(P:ℚ),sr,DShift,cr,joint,xr,(17 * x 6 / 20)] 26 0x3360e05d6768fa021e9 [_o,_r,_d,_f,_c,g7,_i,g8,_e,_9,_h,_l,_X,ql,_j,_g,jq,_V,_p,_b,_q] [0x3700bcf8375ab80,0xdd035ed454b0,0xb21c5ea54d80,0x73b654a565c60,0x73b654a565c60,0xe222fb46fc3e0,26141078180000,76627747273200,760000,0x73b654a565c60,29687500,0x433eee9bce520,731654067215875,0x64fb050cf86fd,1778124120000,0xaf06d0db550,0xe222fb46fc3e0,548962641780000,29436760040000,862974334976000,0x40bd0911c0b80,-43148716748800] rfl (by decide +kernel) ⟨cut,pp,b.p9,b.p15,b.p11,sd73,b.n1,l_quota70g158h128top,b.p10,fine64,b.n0,mn,sb,band.xx,gate.wr72,b.p8,sa,cc73,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
           ·apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,xr,cr,joint,(P:ℚ),sr,(17 * x 6 / 20)] 25 0xbec20a7222725a3a9 [_g,_2,_E,_d,_f,_e,_c,_D,_Y,g9,_h,_o,_G,_Z,_6,ga,_i,_x,_b,_y] [0x6e83213d0bae00,57709217072800,26203934400,216902442400,29448304983200,29448304983200,29448304983200,57709217072800,437500,26821749830225,11200,0xd55ff719200,3489404333200,174315044112,0x9eb95614d8f,18198330024000,385236941600,1578800336736,0xb3b95662480,0xf43bf4f1980,-617526873760] rfl (by decide +kernel) ⟨b.p8,band.xx,band.cc,b.p9,b.p15,b.p10,b.p11,fine64,sb,l_quota70g158h128top,b.n0,cut,gate.short41b,sc,pp,boostFee,b.n1,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
          ·simp only[JFee72] at jbound
           have payJoinG73p128x352jskipd:=tabShift ⟨177263177,177263177,-432076910,102297408,113741047,-216038455,-74965769,0,13854308,158082542,0,0,-47745035,0,0,5566088,3320919⟩ 0 579250 (liftJetPrice73 ⟨by decide,by decide,by decide,by rw[heq];exact JoinG73p128x352jskipd⟩)
           norm_num[Line53.total,Line53.offset] at payJoinG73p128x352jskipd
           apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,cr,joint,xr,sr,JShift,(P:ℚ),(17 * x 6 / 20)] 26 0x8e16c54716d62a5 [_c,oB,oC,_g,_T,jh,_e,_i,oD,_d,_f,_h,_j,_o,jk,_l,oE,_p,_b,_q] [78462972671500,179595148500,1000,6927154000,179595148500,1391522000,79041271000,73965775000,105462937925,830229750,73965775000,73965775000,752043292850,507121847,17875041250,579250000,36698658250,48723957500,36385424000,51148704000,-1819271200] rfl (by decide +kernel) ⟨b.p11,payJoinG73p128x352jskipd,cc73,b.p8,band.xx,geom1,b.p10,b.n1,boostFee,b.p9,b.p15,b.n0,gate.wr72,cut,jbound,mn,pp,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
          ·simp only[JFee72] at jbound
           have payJoinG73p128x338jskipz:=tabShift ⟨264894705536,34793383680,-916998956544,224381111684,234118366588,-458499478272,-5720210172,0,98658987057,295438339840,0,96802386368,-262367291019,0,37222950146,0,4336621127⟩ 0 0 (liftJetPrice73 ⟨by decide,by decide,by decide,by rw[heq];exact JoinG73p128x338jskipz⟩)
           norm_num[Line53.total,Line53.offset] at payJoinG73p128x338jskipz
           apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,joint,sr,(P:ℚ),cr,(17 * x 6 / 20)] 24 0x4a38f599350bd75d5b5 [q3,_d,_c,_s,qQ,qc,_g,_f,_h,_o,_e,_i,_l,_z,oF,qw,_u,_k,_b,_v] [0x23bd5a2633e13e000,35683411983800,0xce6ee3d4e1f00,4888838012225280,5324396531951490,0xf3e7bdfd5ef,762633969950610,4888838012225280,0xce6ee3d4e1f00,0x5e8b2a0f9be800,0x780bb0a98268,0xce6ee3d4e1f00,8595251062326016,0x8523239c460d3,0xf7fa4a0f780,15460,-0x9f6dbbf36c522,0x46b77bcaf0c00,-5324396531951490,0x6297cd5681bc8,-62203095885568] rfl (by decide +kernel) ⟨fine64,b.p9,b.p11,b.p14,boostFee,cc73,b.p8,b.p15,b.n0,cut,b.p10,b.n1,mn,gate.short63,payJoinG73p128x338jskipz,hereP,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
        ·have hereP:(P:ℚ)=128:=by exact_mod_cast heq
         have fineP:=band.fine (by omega)
         cases sel with
         | psi =>
          have mboost:=gain.1.2
          simp only at mboost
          rw[max_eq_right cut] at mboost
          obtain ⟨modeShift,JShift,⟨jbound,shapeShift⟩,tabShift⟩:=jB72
          cases modeShift
          ·obtain ⟨DShift,hmin,md,sd73,je73,we73,region73⟩:=shapeShift heq
           rw[max_eq_right cut] at sd73
           have jd73:=je73 rfl
           rcases region73 with sa|sa|sa|⟨sa,sb⟩|⟨sa,sb,sc⟩
           ·linarith only[sa,geom0]
           ·apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,(P:ℚ),cr,joint,xr,sr,(17 * x 6 / 20)] 25 0x336207ba7bbf29d58a9 [_l,_r,_d,ju,_g,_W,_f,_M,_h,_j,_e,_A,_c,_o,_D,qe,_i,_x,_b,_y] [0x5bd4f82b163bc80,731654067215875,0x498ab052987c0,0x73b654a565c60,760000,0xe222fb46fc3e0,0x64fb050cf86fd,0x73b654a565c60,29436760040000,0x433eee9bce520,0xaf06d0db550,0x73b654a565c60,1778124120000,0xe222fb46fc3e0,0xdd035ed454b0,29687500,26141078180000,76627747273200,862974334976000,0x40bd0911c0b80,-43148716748800] rfl (by decide +kernel) ⟨mn,pp,b.p9,l_quota70g158h128top,b.p8,sa,b.p15,cc73,b.n0,gate.wr72,b.p10,band.xx,b.p11,cut,fine64,boostFee,b.n1,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
           ·have paycommonBillShift73:=tabShift ⟨7424,7424,-20480,4676,5564,-10240,-2748,0,274,20480,0,772707852288,-3112,0,305,0,164⟩ 0 104 ⟨by decide,by decide,by decide,by rw[heq];exact commonBillShift73 .psi⟩
            norm_num[Line53.total,Line53.offset] at paycommonBillShift73
            apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,cr,joint,(P:ℚ),sr,JShift,DShift,(17 * x 6 / 20)] 26 0x561f76003153f [_c,_h,_l,_j,_e,gf,_i,_t,gg,_g,_f,_o,gh,gi,_d,_O,q0,_K,_p,_b,_q] [16418317440,400176000,1826630400,52917270,1198848,199248000,49875,298099200,29280615,5187000,400176000,199248000,31229625,1021440,2035280,199248000,246120,9595,6832875,86016000,116607750,-4300800] rfl (by decide +kernel) ⟨b.p11,b.n0,mn,gate.wr72,b.p10,paycommonBillShift73,b.n1,pp,jd73,b.p8,b.p15,cut,sa,sd73,b.p9,geom0,boostFee,cc73,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
           ·apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,sr,DShift,(P:ℚ),xr,joint,cr,(17 * x 6 / 20)] 26 0x3360e05d6768fa021e9 [_c,gj,_o,_X,_j,_d,_t,_l,_A,_9,_g,gl,_f,_e,_h,_i,q9,qv,_p,_b,_q] [0x3700bcf8375ab80,0xe222fb46fc3e0,26141078180000,0xdd035ed454b0,0x64fb050cf86fd,0xaf06d0db550,0x73b654a565c60,0xb21c5ea54d80,731654067215875,1778124120000,29687500,0xe222fb46fc3e0,760000,0x73b654a565c60,0x73b654a565c60,0x433eee9bce520,76627747273200,548962641780000,29436760040000,862974334976000,0x40bd0911c0b80,-43148716748800] rfl (by decide +kernel) ⟨b.p11,sd73,cut,sb,gate.wr72,b.p9,pp,mn,band.xx,fine64,b.p8,l_quota70g158h128top,b.p15,b.p10,b.n0,b.n1,sa,cc73,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
           ·apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,joint,cr,(P:ℚ),xr,sr,(17 * x 6 / 20)] 25 0xbec20a7222725a3a9 [q3,_c,_f,_E,_t,_d,_Z,_g,_e,_G,_Y,_i,_A,qR,gm,_o,_h,_x,_b,_y] [0x6e83213d0bae00,437500,57709217072800,29448304983200,216902442400,18198330024000,29448304983200,0x9eb95614d8f,57709217072800,29448304983200,174315044112,26821749830225,1578800336736,26203934400,385236941600,11200,3489404333200,0xd55ff719200,0xb3b95662480,0xf43bf4f1980,-617526873760] rfl (by decide +kernel) ⟨fine64,b.p11,b.p15,band.cc,pp,b.p9,sc,b.p8,b.p10,gate.short41b,sb,b.n1,band.xx,boostFee,l_quota70g158h128top,cut,b.n0,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
          ·obtain ⟨DShift,hmin,md,sd73,je73,we73,region73⟩:=shapeShift heq
           rw[max_eq_right cut] at sd73
           have wd73:=we73 rfl
           rw[max_eq_right cut] at wd73
           rcases region73 with sa|sa|sa|⟨sa,sb⟩|⟨sa,sb,sc⟩
           ·linarith only[sa,geom0]
           ·apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,(P:ℚ),joint,sr,cr,xr,(17 * x 6 / 20)] 25 0x336207a94536f40aff [_r,_U,_h,_o,oG,_j,_f,_i,_c,_V,_d,oH,_e,_g,_L,_W,_l,_x,_b,_y] [0x5bd34299d7be68,80860012517500,237500000,73937570221650,0xdd035ed454b,1633817386250,751733627733,0x73b654a565c6,4789234204575,0xe222fb46fc3e,1839797502500,0x73b654a565c6,47500,0x73b654a565c6,0xe222fb46fc3e,111132757500,0x64faf6ec160b,45728378737125,53935895936000,71180645155000,-2696794796800] rfl (by decide +kernel) ⟨pp,band.cap,b.n0,cut,boostFee,gate.wr72,b.p15,b.n1,b.p11,cc73,b.p9,l_quota70g158h128top,b.p10,b.p8,band.xx,sa,mn,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
           ·have payJoinG73p128x425bpsidnewD3:=tabShift ⟨29184,29184,-78720,18816,20544,-39360,-10368,0,856,78720,0,80609280,-12162,0,1185,0,384⟩ 661 0 ⟨by decide,by decide,by decide,by rw[heq];exact JoinG73p128x425bpsidnewD3⟩
            norm_num[Line53.total,Line53.offset] at payJoinG73p128x425bpsidnewD3
            apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,cr,joint,(P:ℚ),sr,w2,xr,DShift,(17 * x 6 / 20)] 27 0xba57dab5ee0f8ee62a0869 [oI,ql,_j,_o,_K,_h,oJ,_c,oK,oL,_t,_d,_e,_g,_i,oM,_f,_O,_l,oN,_b,oO] [0x11d62778a4f5c95d0c0,0x3db08b8ede546,0x294ee6102b1380,0x279a385394d0050,0x3af18a929ba0dc02,0x9dbe29a06e2bd88,0x8a903a07cd33b2fe0,4933920000,0x33cf9a54d0a7fc980,0x4fa46c2bf207edf,0x189ab81e42e1520,0x63b7d6ccc6b58ecc,0x19899bae6dfe4d2c0,0x19899bae6dfe4d2c0,0x33cf9a54d0a7fc980,0x15726cb9361f05070,0x3cecd41a2bb4080,0x19899bae6dfe4d2c0,0x85dac08f0df47c62,0x62c815cfdc44113b,0xb196d0a6d55d5800,0xf49c95a7ea735a00,-0x8e124085777de00] rfl (by decide +kernel) ⟨payJoinG73p128x425bpsidnewD3,band.xx,gate.wr72,cut,cc73,b.n0,l_quota70g158h128strong,b.p11,mboost,sa,pp,b.p9,b.p10,b.p8,b.n1,sd73,b.p15,geom0,mn,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
           ·apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,joint,(P:ℚ),xr,DShift,sr,cr,(17 * x 6 / 20)] 26 0x3360e04e660423f813 [_f,_o,_i,_d,q1,_g,_l,_w,_h,_e,_T,_j,_c,_X,jo,oP,oQ,fV,_p,_b,_q] [0x36ff4e0b64d568,0x73b654a565c6,0xdd035ed454b,4789234204575,0x73b654a565c6,237500000,0xe222fb46fc3e,45728378737125,0xb21c5ea54d8,73937570221650,0x73b654a565c6,111132757500,751733627733,0xe222fb46fc3e,0x64faf6ec160b,34310165111250,1633817386250,47500,1839797502500,53935895936000,71180645155000,-2696794796800] rfl (by decide +kernel) ⟨b.p15,cut,b.n1,b.p9,band.cap,b.p8,mn,pp,b.n0,b.p10,band.xx,gate.wr72,b.p11,sb,sa,sd73,l_quota70g158h128top,cc73,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
           ·apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,sr,(P:ℚ),joint,cr,(17 * x 6 / 20)] 24 0x2ffbb96d682f8599 [q5,_i,_Z,_f,_Y,_c,_o,qH,_d,q8,_h,_g,gc,_e,_j,_w,_u,_b,_v] [517251407282500,6020601250,38175345975,172190032000,466894307000,397965847250,902849887500,55204277000,4750000,466894307000,3583827500,2041824416950,902849887500,95000,466894307000,2739488389,283959512500,196544988000,254856927500,-9827249400] rfl (by decide +kernel) ⟨boostFee,b.n1,sc,b.p15,sb,b.p11,cut,band.cap,b.p9,band.cc,b.n0,b.p8,G128high1Price,b.p10,gate.wr72,pp,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
          ·simp only[JFee72] at jbound
           have payJoinG73p128x338jpsiz:=tabShift ⟨230101321856,34793383680,-916998956544,224381111684,234118366588,-458499478272,-5720210172,0,98658987057,295438339840,0,114199078208,-262367291019,0,37222950146,0,4336621127⟩ 0 0 (liftJetPrice73 ⟨by decide,by decide,by decide,by rw[heq];exact JoinG73p128x338jpsiz⟩)
           norm_num[Line53.total,Line53.offset] at payJoinG73p128x338jpsiz
           apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,cr,joint,(P:ℚ),sr,(17 * x 6 / 20)] 24 0x4ac2fb317469c54b99d [_h,gd,_H,_g,_c,_i,_O,_e,q4,q0,_o,_f,_G,_d,_K,qw,_u,_b,_v] [0x378320ba88b63cd00,0x62b004d78f7800,16100,355315958866350,4870770539564800,4870770539564800,9144273646697728,0xa65d68020e961,0xcf75ce6985700,37160603683000,0xfe0091dc24f,0x68f71bf6cf68,0xcf75ce6985700,0xf7fa4a0f780,0xcf75ce6985700,83572928076150,-0x553d321df05aa,0x44a1b84cd1c00,0x66aca877900c8,-60369097972480] rfl (by decide +kernel) ⟨b.n0,payJoinG73p128x338jpsiz,band.cc,b.p8,b.p11,b.n1,geom0,b.p10,fine64,boostFee,cut,b.p15,gate.short41b,b.p9,cc73,hereP,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
         | aux =>
          have mboost:=gain.1.2
          simp only at mboost
          have payJoinG73p128x353aux:=duo ⟨618240,618240,-1851520,490580,435180,-925760,-127660,0,160995,0,0,153760,-394472,87924,24125,7748,6102⟩ 14654 ⟨by decide,by decide,by decide,by rw[heq];exact JoinG73p128x353aux⟩
          norm_num[Line53.total,Line53.offset] at payJoinG73p128x353aux
          apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,sr,(P:ℚ),xr,w2,cr,(17 * x 6 / 20)] 25 0x2e4814dea05e05 [_j,q5,_w,_l,_T,oR,_h,_o,_c,oS,_g,g2,_O,_e,_f,_d,_i,_x,_b,_y] [1850478536000,10322224,7246125,1531689750,282505625,9200750,34803250,15978951200,249794750,3319840000,4750,3319840000,382363125,1555833625,1841272000,1841272000,1841272000,2818115600,740608000,1165127500,-37030400] rfl (by decide +kernel) ⟨gate.wr72,boostFee,pp,mn,band.xx,mboost,b.n0,cut,b.p11,payJoinG73p128x353aux,b.p8,cc73,geom0,b.p10,b.p15,b.p9,b.n1,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
         | skip =>
          have mboost:=gain.1.2
          obtain ⟨modeShift,JShift,⟨jbound,shapeShift⟩,tabShift⟩:=jB72
          cases modeShift
          ·obtain ⟨DShift,hmin,md,sd73,je73,we73,region73⟩:=shapeShift heq
           rw[max_eq_right cut] at sd73
           have jd73:=je73 rfl
           rcases region73 with sa|sa|sa|⟨sa,sb⟩|⟨sa,sb,sc⟩
           ·linarith only[sa,geom0]
           ·apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,(P:ℚ),cr,joint,xr,sr,(17 * x 6 / 20)] 25 0x336207ba7bbf29d58a9 [_l,_r,_d,ju,_g,_W,_f,_M,_h,_j,_e,_A,_c,_o,_D,qe,_i,_x,_b,_y] [0x5bd4f82b163bc80,731654067215875,0x498ab052987c0,0x73b654a565c60,760000,0xe222fb46fc3e0,0x64fb050cf86fd,0x73b654a565c60,29436760040000,0x433eee9bce520,0xaf06d0db550,0x73b654a565c60,1778124120000,0xe222fb46fc3e0,0xdd035ed454b0,29687500,26141078180000,76627747273200,862974334976000,0x40bd0911c0b80,-43148716748800] rfl (by decide +kernel) ⟨mn,pp,b.p9,l_quota70g158h128top,b.p8,sa,b.p15,cc73,b.n0,gate.wr72,b.p10,band.xx,b.p11,cut,fine64,boostFee,b.n1,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
           ·have paycommonBillShift73:=tabShift ⟨7424,7424,-20480,4676,5564,-10240,-2748,0,274,20480,0,772707852288,-3112,0,305,0,164⟩ 0 104 ⟨by decide,by decide,by decide,by rw[heq];exact commonBillShift73 .skip⟩
            norm_num[Line53.total,Line53.offset] at paycommonBillShift73
            apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,cr,joint,(P:ℚ),sr,JShift,DShift,(17 * x 6 / 20)] 26 0x561f76003153f [_c,_h,_l,_j,_e,gf,_i,_t,gg,_g,_f,_o,gh,gi,_d,_O,q0,_K,_p,_b,_q] [16418317440,400176000,1826630400,52917270,1198848,199248000,49875,298099200,29280615,5187000,400176000,199248000,31229625,1021440,2035280,199248000,246120,9595,6832875,86016000,116607750,-4300800] rfl (by decide +kernel) ⟨b.p11,b.n0,mn,gate.wr72,b.p10,paycommonBillShift73,b.n1,pp,jd73,b.p8,b.p15,cut,sa,sd73,b.p9,geom0,boostFee,cc73,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
           ·apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,sr,DShift,(P:ℚ),xr,joint,cr,(17 * x 6 / 20)] 26 0x3360e05d6768fa021e9 [_c,gj,_o,_X,_j,_d,_t,_l,_A,_9,_g,gl,_f,_e,_h,_i,q9,qv,_p,_b,_q] [0x3700bcf8375ab80,0xe222fb46fc3e0,26141078180000,0xdd035ed454b0,0x64fb050cf86fd,0xaf06d0db550,0x73b654a565c60,0xb21c5ea54d80,731654067215875,1778124120000,29687500,0xe222fb46fc3e0,760000,0x73b654a565c60,0x73b654a565c60,0x433eee9bce520,76627747273200,548962641780000,29436760040000,862974334976000,0x40bd0911c0b80,-43148716748800] rfl (by decide +kernel) ⟨b.p11,sd73,cut,sb,gate.wr72,b.p9,pp,mn,band.xx,fine64,b.p8,l_quota70g158h128top,b.p15,b.p10,b.n0,b.n1,sa,cc73,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
           ·apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,joint,cr,(P:ℚ),xr,sr,(17 * x 6 / 20)] 25 0xbec20a7222725a3a9 [q3,_c,_f,_E,_t,_d,_Z,_g,_e,_G,_Y,_i,_A,qR,gm,_o,_h,_x,_b,_y] [0x6e83213d0bae00,437500,57709217072800,29448304983200,216902442400,18198330024000,29448304983200,0x9eb95614d8f,57709217072800,29448304983200,174315044112,26821749830225,1578800336736,26203934400,385236941600,11200,3489404333200,0xd55ff719200,0xb3b95662480,0xf43bf4f1980,-617526873760] rfl (by decide +kernel) ⟨fine64,b.p11,b.p15,band.cc,pp,b.p9,sc,b.p8,b.p10,gate.short41b,sb,b.n1,band.xx,boostFee,l_quota70g158h128top,cut,b.n0,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
          ·simp only[JFee72] at jbound
           have payJoinG73p128x353jskipd:=tabShift ⟨463296,463296,-1131904,270176,295776,-565952,-193120,0,31497,0,0,51328,-125975,0,0,14206,8845⟩ 0 1876 (liftJetPrice73 ⟨by decide,by decide,by decide,by rw[heq];exact JoinG73p128x353jskipd⟩)
           norm_num[Line53.total,Line53.offset] at payJoinG73p128x353jskipd
           apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,(P:ℚ),xr,cr,sr,JShift,(17 * x 6 / 20)] 25 79645401875135397 [_c,_r,_h,_O,_e,_l,_0,_o,_j,_i,_7,oT,jk,_d,qf,_f,_g,_x,_b,_y] [0xaf140df1d80,22322320000,5907551250,93631582400,9880158875,9229504000,4561475250,168696250,2164791500,63103648,13174431200,748053750,47500,89110000,9229504000,105034375,9229504000,22322320000,4527616000,6416680000,-226380800] rfl (by decide +kernel) ⟨b.p11,pp,b.n0,geom0,b.p10,mn,band.xx,cut,gate.wr72,b.n1,cc73,payJoinG73p128x353jskipd,jbound,b.p9,boostFee,b.p15,b.p8,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
          ·simp only[JFee72] at jbound
           have payJoinG73p128x338jskipz:=tabShift ⟨264894705536,34793383680,-916998956544,224381111684,234118366588,-458499478272,-5720210172,0,98658987057,295438339840,0,96802386368,-262367291019,0,37222950146,0,4336621127⟩ 0 0 (liftJetPrice73 ⟨by decide,by decide,by decide,by rw[heq];exact JoinG73p128x338jskipz⟩)
           norm_num[Line53.total,Line53.offset] at payJoinG73p128x338jskipz
           apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,(P:ℚ),joint,cr,sr,(17 * x 6 / 20)] 24 0x4a38f599350bd75d5b5 [_h,q4,_7,oU,_g,_f,_s,_e,qf,_l,_d,_o,_i,_c,_z,qu,_u,_k,_b,_v] [0x23bd5a2633e13e000,0x5e8b2a0f9be800,35683411983800,762633969950610,15460,4888838012225280,0xce6ee3d4e1f00,5324396531951490,0xce6ee3d4e1f00,0xf3e7bdfd5ef,0x8523239c460d3,0xce6ee3d4e1f00,0x780bb0a98268,8595251062326016,4888838012225280,0xf7fa4a0f780,-0x9f6dbbf36c522,0x46b77bcaf0c00,-5324396531951490,0x6297cd5681bc8,-62203095885568] rfl (by decide +kernel) ⟨b.n0,fine64,cc73,payJoinG73p128x338jskipz,b.p8,b.p15,b.p14,b.p10,boostFee,mn,b.p9,cut,b.n1,b.p11,gate.short63,hereP,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
      · have hh:(P:ℚ)=256:=by exact_mod_cast heq
        have fine256:=band.fine256 (by omega)
        have ge:256≤(P:ℚ):=by exact_mod_cast (show 256≤P by omega)
        have l_quota70g147h256three:=prices ⟨31203934204,15601968602,-24570021570,5381490481,6903537804,-12285012285,-3338924790,0,230528927,8084015582,0,100000006000,-3639736110,16012,350090408,0,248820053⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact quota70g147h256three⟩
        norm_num[Line53.total,Line53.offset] at l_quota70g147h256three
        rcases scoreMiddle256x70 band heq with ⟨geom0,geom1,geom2,geom3,geom4⟩|⟨geom0,geom1⟩|geom0
        ·have hereP:(P:ℚ)=256:=by exact_mod_cast heq
         have fineP:=band.fine256 (by omega)
         have payJoinG73p256x314:=prices ⟨773120,773120,-2154496,479792,597456,-1077248,-293328,0,24290,2154496,0,0,-321098,0,30422,1349,21707⟩  ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact JoinG73p256x314⟩
         norm_num[Line53.total,Line53.offset] at payJoinG73p256x314
         apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,joint,(P:ℚ),cr,sr,xr,(17 * x 6 / 20)] 25 0x21b9030e4431b61 [_i,oV,_j,_d,_c,qy,_8,_g,_s,_o,_f,_e,qd,oW,oX,_P,_h,_x,_k,_b,_y] [56947182336000,30241228800,102338560000,120113152,20150016000,39906560000,63483573000,576887500,39906560000,35582566000,2544518500,20150016000,20150016000,257770625,64077500,47500,25029193375,183385497600,8617984000,-35582566000,11395060000,-430899200] rfl (by decide +kernel) ⟨b.n1,geom1,gate.wr72,b.p9,b.p11,ge,cc73,b.p8,b.p14,cut,b.p15,b.p10,boostFee,geom4,payJoinG73p256x314,band.mn,b.n0,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
        ·have hereP:(P:ℚ)=256:=by exact_mod_cast heq
         have fineP:=band.fine256 (by omega)
         have payJoinG73p256x361:=prices ⟨149575262208,149575262208,-419873515520,92387985840,117548771920,-209936757760,-57187276368,0,4073727925,144985747456,0,0,-62133052084,0,5909514496,117893546,4237923718⟩  ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact JoinG73p256x361⟩
         norm_num[Line53.total,Line53.offset] at payJoinG73p256x361
         apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,cr,(P:ℚ),joint,xr,sr,(17 * x 6 / 20)] 25 0x86baf2a2789859ca1 [_o,_J,_e,oY,_A,_P,_g,_d,_f,qy,fP,_h,fS,_i,_c,_j,_x,_b,_y] [0xbaaeb944b6a00,2605622592500,509215990625,20804350592000,250,7368346625,7477761198875,40795513856000,20804350592000,20804350592000,28575882762750,18123218432000,0xab528ea47e00,264870232375,31291414470400,40795513856000,123199728896,8839442432000,0xa80d8227af0,-441972121600] rfl (by decide +kernel) ⟨cut,cc73,b.p10,payJoinG73p256x361,band.xx,band.mn,b.p8,b.p9,b.p15,ge,geom1,b.n0,boostFee,b.n1,b.p11,gate.wr72,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
        ·apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,cr,sr,(P:ℚ),joint,(17 * x 6 / 20)] 24 0x963014b12b701ad34a5 [_h,_i,_g,_d,_e,_c,_f,_z,_H,qx,_o,oZ,t0,t1,qU,_1,_u,_b,_v] [0x4a4ec9796575d00,0x5cdcf821642b00,0xf4f9f60d3f80,0x2921344c45d000,5956173981555456,5956173981555456,0x2921344c45d000,5956173981555456,35066313056704,68428362459264,73857753972096,744805269135488,-4774727209173250,37493664269316,1187328,4831196356284031,0x7be44cc5c0881,0x9184d234c3600,0xb59a6ae24df00,-0x746a41c3cf80] rfl (by decide +kernel) ⟨b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short63,band.cc,fee,cut,hh,fine256,l_quota70g147h256three,geom0,band.mn,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
      · have ge:512≤(P:ℚ):=by exact_mod_cast large
        have fine256:=band.fine256 (by omega)
        have geom0:=scoreMiddle512x70 band level large
        have levels73:P=512∨P=1024∨P=2048:=by unfold Levels53 at level;omega
        rcases levels73 with heq|heq|heq
        ·have hereP:(P:ℚ)=512:=by exact_mod_cast heq
         have fineP:=band.fine512 (by omega)
         have payJoinG73p512x321:=prices ⟨1042786304,1042786304,-2930854912,645485036,819942420,-1465427456,-397301268,0,28936558,1872544768,0,0,-436678088,0,42053003,0,29829564⟩  ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact JoinG73p512x321⟩
         norm_num[Line53.total,Line53.offset] at payJoinG73p512x321
         apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,sr,(P:ℚ),joint,cr,(17 * x 6 / 20)] 24 0xb2b4cfaa2c60918170b [_g,q5,_h,qp,_o,_i,_f,_d,_j,jr,_P,qg,_c,t2,_e,fL,_u,_b,_v] [0x279ff8ff625d5300,0x3121f52482d400,90593318041875,0xe30d7d9852f880,6121861952576000,869062693822125,0x25c385fa50d840,7064545634784000,7064545634784000,41788312513728,9742441790189375,0x903e72b1a1336,0x9fdae31a1f3b,0x3121f52482d400,12148125,7064545634784000,20515984384000,0xaa6e7deef2000,0xdeddeef5afcde,-0x885864bf2800] rfl (by decide +kernel) ⟨b.p8,boostFee,b.n0,geom0,cut,b.n1,b.p15,b.p9,gate.wr72,ge,band.mn,cc73,b.p11,payJoinG73p512x321,b.p10,fineP,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
        ·have hereP:(P:ℚ)=1024:=by exact_mod_cast heq
         have fineP:=band.fine512 (by omega)
         have payJoinG73p1024x366B:=prices ⟨2094931868703832064,2094931868703832064,-5898343508365637632,1294326688974542644,1654845065208276172,-2949171754182818816,-800605179729289420,0,54420533233798232,1353196581775112192,0,0,-874603765263881276,0,83740001551829165,0,59960417672951624⟩  ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact JoinG73p1024x366B⟩
         norm_num[Line53.total,Line53.offset] at payJoinG73p1024x366B
         apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,(P:ℚ),cr,joint,sr,(17 * x 6 / 20)] 24 0x8c2ab89561b881d06482e576b70aa7 [_g,j6,_i,fN,_j,_d,_M,_S,_f,_c,fM,_h,qp,qf,_e,_o,_u,_b,_v] [0x615a2e1d56e5c62c0ac4d4b7168,0x2681346e9cb7541f7e89a74f8,-0x1b0e874536b9e70569970aec3,0x163ff64d452a9848e8d7aa2c6,0x1220dae70d2170b3ef0,0x1dce8577626a1ddf53e63b2,0x13b6283e8f7fee38b154042b0,0x74f48ef3d8c8aaf23028284,0x711d301c88efcf3292fdbf6e,0x13b6283e8f7fee38b154042b0,0x2681346e9cb7541f7e89a74f8,60994723375,0x99d7bf10e8c746a07ab88945c,0x11110f893909c0538c8f18bc8,0x40925d3908be40426ad991e,0x13b6283e8f7fee38b154042b0,0x26d0de41b783a88bba2a72e5,0x85a91b9a07ba0eda243be1c0,0xae43c75cbfdc72c88b8770de,-0x6aedafae6c94d8ae83631b0] rfl (by decide +kernel) ⟨b.p8,hereP,b.n1,l_Join70G128u147big,gate.wr72,b.p9,cc73,band.mn,b.p15,b.p11,payJoinG73p1024x366B,b.n0,geom0,boostFee,b.p10,cut,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
        ·have hereP:(P:ℚ)=2048:=by exact_mod_cast heq
         have fineP:=band.fine2048 (by omega)
         apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,0,x 1,x 12,0,0,x 9,0,(P:ℚ),joint,cr,sr,(17 * x 6 / 20)] 24 0x3340c7c56a7a8a2aa1 [_c,_S,jz,_f,_o,qI,_g,t3,_j,qf,_d,_i,t4,_h,_7,_e,_u,_b,_v] [0x444a9eaec844d64,0xe0fd3e34fc0c,45397574124100,0x63bcde978ad4,0x731b7c803ff8,0xe1e42678fb8,-0x9e1f0abc3c80,0xe0fd3e34fc0c,25935000,747880330197,1622260185000,0x731b7c803ff8,0xb37a02b54f7,97591557400,561241403527350,2920721895000,0x731b7c803ff8,53656781724000,70084215337500,-2682839086200] rfl (by decide +kernel) ⟨b.p11,band.mn,geom0,b.p15,cut,hereP,b.p8,l_Join70G128u147big,gate.wr72,boostFee,b.p9,b.n1,fineP,b.n0,cc73,b.p10,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (17 * x 6) (by decide : (20:ℚ) ≠ 0)),trivial⟩
    · left
      exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,0,0,(P:ℚ),cr,xr,sr,joint] 24 0xa74fb80e4789d1810f2b0ea43e37809f [_I,_h,_g,_d,_c,_F,_r,_l,_E,qm,_o,_Q,_9,qJ,fW,fX,fO,_b] [0x454a8d31954bdc645ade5c145169b5,0x3cfdfc6964826ef52f1d247b90,0x4c302b23d79283511baee326f74,0xf673aa568807aff2b2ae07f3b0,0xa026f728b0b81ee77574ce89b8,0xf673aa568807aff2b2ae07f3b0,0x3c32b3195249c37a8ca0f78684,0x1a2f1b78035006ffd435591450,0x13955eacb04c00687bc04b4a16a,0x3ee2e23a2721518742b3fc83a,0x4658c91a3f606fd20bc2176b6,0x5dbcd109ee3f75468f51338066,0x83acac21f273a3cd388864,0x174592f0603a49e137e3572b8,0x1b97c51665babec46ea0,0x1db8f41c076c819191108,0x9090d4b4a4595ae3ac48,0x43dce9269cb3235687f321cf1b,0xc23fa700959f2b94b4ec5bebe4] rfl (by decide +kernel) ⟨b.n3,b.n0,b.p8,b.p9,b.p11,b.p17,pp,mn,band.cc,fee,cut,gate.cross3,fine64,p0,G128high1Price,G128gapPrice,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
theorem caseG128x60 {P:ℤ} (hp:128≤P) (level:Levels53 P) (gate:StableGuard63 x z) (b:Plain53 x z) (ri:wall1RowI x) (le:lossE x)
  (w:MixWitness62 P 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
 have proof73:=strictG128Shift73 hp level gate b ri le w
 refine ⟨proof73.low,proof73.high,?_,proof73.area,proof73.size,?_,?_,proof73.range,?_,?_,?_,proof73.close67⟩
 ·linarith only [proof73.den]
 ·linarith only [proof73.gap]
 ·linarith only [proof73.width]
 ·linarith only [proof73.spread]
 ·linarith only [proof73.volume]
 ·linarith only [proof73.variation,b.n3]
end
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
