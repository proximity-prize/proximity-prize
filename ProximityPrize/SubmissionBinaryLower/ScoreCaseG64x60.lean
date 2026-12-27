import ProximityPrize.SubmissionBinaryLower.SB73G64x902n0tr
import ProximityPrize.SubmissionBinaryLower.BranchA32Cert0x66
import ProximityPrize.SubmissionBinaryLower.ScoreBands69
import ProximityPrize.SubmissionBinaryLower.StationaryG64Bound64
import ProximityPrize.SubmissionBinaryLower.Strong53
import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.RationalRows
set_option Elab.async false
set_option linter.all false
private abbrev _P:=@ProximityPrize.SubmissionBinaryLower.FQ.S.P
namespace ProximityPrize.SubmissionBinaryLower
private abbrev _a:=@ProximityPrize.SubmissionBinaryLower.RationalRows.reject
section
open ProximityPrize.SubmissionBinaryLower.FQ.S
private def h7:=a (a (a (a (a (a (a (m 11400971 (s (a v0 v1) v1)) (m 2506679 v1)) (m (-30632811) v2)) (m 6922424 (s (s v8 (m 2 z0)) z0))) (m 8394582 (s (s (s (s (a v7 v3) v4) z0) z0) z0))) (m (-15316406) (s v3 (m 2 v4)))) (m (-4478297) (s (a (s (a (k 524288) v5) v6) z0) z0))) (m 0 (s (s v11 v12) (m 0 z0)))
private def h8:=a (a (a (a (a (a (a (m 8757433 (s (a v0 v1) v1)) (m 15626886 v1)) (m (-24569925) v2)) (m 5229199 (s (s v8 (m 2 z0)) z0))) (m 7056364 (s (s (s (s (a v7 v3) v4) z0) z0) z0))) (m (-12284962) (s v3 (m 2 v4)))) (m (-3527985) (s (a (s (a (k 524288) v5) v6) z0) z0))) (m 0 (s (s v11 v12) (m 0 z0)))
private def h9:=s v3 (m 2 v4)
private def hb:=a (k 524288) v5
private def hd:=a (m 21 (a (m 8 v5) (s h9 (m 4 v5)))) (m 12 (s (s (a (m 8 v5) (m 2 v10)) (m 4 (s (a v7 v3) v4))) (m 4 v6)))
private def hh:=m 5000000000 (m 2 z0)
private def hj:=a (a (a (a (a (a (a (m 313270656 (s (a v0 v1) v1)) (m 195836407 v1)) (m (-445689955) v2)) (m 94608616 (s (s v8 (m 2 z0)) z0))) (m 128457651 (s (s (s (s (a v7 v3) v4) z0) z0) z0))) (m (-223066227) h9)) (m (-62026632) (s (a (s hb v6) z0) z0))) (m 0 (s (s v11 v12) (m 0 z0)))
private def hl:=s (s (s (s (a v7 v3) v4) z0) z0) z0
private def hm:=a (m 21 (a (m 8 v5) (s h9 (m 4 v5)))) (m 12 z0)
private def hn:=m 0 (s (s v11 v12) (m 0 z0))
private def ho:=s (a (s hb v6) z0) z0
private def hq:=s (s v8 (m 2 z0)) z0
private def ht:=m 0 v23
private def hu:=k (-64)
private def hx:=a v0 v1
private def hy:=m 20 v5
private def hA:=a (a (a (a (m 4 (s v11 v12)) (m 6 h9)) (m 8 v6)) (m 8 hx)) (m 12 (a (a v13 v0) v1))
private def hB:=m (-4189957) hb
private def hC:=a (a h7 (m 391555 v20)) (m 17865810 v19)
private def hD:=s hx v1
private def hE:=m 0 v22
private def _l:=L z0 v2
private def _d:=L v11 v13
private def _g:=L (a v17 (k 2)) v13
private def _e:=L (a (a v10 v14) (k 5)) (m 2 v13)
private def _h:=L (a (a (m 2 v7) v3) z1) (a v11 v17)
private def _o:=E v15 (a (s (a (a (m 2 v3) (m 2 v16)) v7) v9) (m 2 v6))
private def _s:=L (a (a (a v11 h9) (m 4 (s (a v10 v6) hb))) (k 2097176)) (m 9 v13)
private def _p:=L (a (a (k 52) (m 8 v15)) (m 16 v7)) (a (a (a (m 17 v13) (m 7 v11)) (m 4 v14)) (m 16 v16))
private def _n:=L (a (m 1000 v13) (m 1278 (a (m 2 v0) v1))) (a (k 315050000) (m 1210 v2))
private def _k:=L v19 h9
private def _j:=L (m 4 v20) (a (m 4 v5) h9)
private def _q:=L (m 4 v21) (a (m 8 v5) h9)
private def _B:=L (m 4 v22) hm
private def _b:=L (a (m 4 v5) (k 128)) h9
private def _r:=L z0 (a (a (a (a (a (a (a (a (a hj (m 3773191 v20)) (m 0 v19)) ht) hh) (m (-62549610) hb)) hy) (m 5932836 hu)) (m 234907 v21)) (m 4312376 v22))
private def _v:=L z0 (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 10000450 hD) (m 350 v1)) (m (-9408920) v2)) (m 3667621 hq)) (m 4108979 hl)) (m (-2694100) h9)) (m (-2220490) ho)) hn) (m 128771 v20)) (m 50 v19)) ht) hh) (m (-2114282) hb)) hy) (m 167500 hu)) (m 14751 v21)) (m 156964 v22))
private def _X:=L z0 (a (a (a (a (a (a (a hC ht) hh) hB) hy) (m 347967 hu)) (m 0 v21)) (m 310904 v22))
private def _Y:=T (k 19000) hx
private def _m:=E (u v5 2) (s v9 v4)
private def _c:=E (u v8 2) v10
private def _f:=L z0 v0
private def _i:=L z0 v14
private def _y:=L (a (m 1000 v13) (m 1266 (a (m 2 v0) v1))) (a (k 315435000) (m 1186 v2))
private def _D:=L (m 4 v21) hm
private def _Q:=L z0 (a (a (a (a (a (a (a hC hE) hh) hB) hy) (m 347967 hu)) ht) (m 310904 v21))
private def _I:=L z0 (a (a (a (a (a (a (a (a (a h8 (m 412951 v20)) (m 14078670 v19)) hE) hh) (m (-3516629) hb)) hy) (m 328781 hu)) ht) (m 244617 v21))
private def _J:=L h9 (k 2304)
private def _K:=T (k 20400) v2
private def _E:=L z0 v1
private def _u:=L (m 4 v19) (a (m 4 v5) h9)
private def _z:=L (m 4 v20) (a (m 8 v5) h9)
private def _A:=L z0 (a (a (a (a (a (a (a (a (a hj (m 3773191 v19)) hE) ht) hh) (m (-62549610) hb)) hy) (m 5932836 hu)) (m 234907 v20)) (m 4312376 v21))
private def _F:=L (k 32768) h9
private def _Z:=L z0 (a (a (a (a (a (a (a (a (a h8 (m 412951 v19)) (m 14078670 v22)) ht) hh) (m (-3516629) hb)) hy) (m 328781 hu)) (m 0 v20)) (m 244617 v21))
private def _R:=L (m 20 v22) (m 11 h9)
private def _w:=T (s (s (a (a (m 1000000 v13) (m 2244772 v0)) (m 1122289 v1)) (m 1101832 v2)) (m 109671 v12)) (k 281528000000)
private def _x:=L z0 (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 1032020498 hD) (m 780518103 v1)) (m (-943063343) v2)) (m 240108907 hq)) (m 545087536 hl)) (m (-271794316) h9)) (m (-264720081) ho)) (m (-137844468) (s (s v11 v12) (m 1 z0)))) (m 17637834 v20)) (m 0 v19)) ht) hh) (m (-171887762) hb)) hy) (m 21392695 hu)) (m 407122 v21)) (m 9455071 v22))
private def _0:=T v12 (k 195350)
private def _L:=T (k 23300) (a hx v2)
private def _T:=L (m 4 v20) hm
private def _M:=L z0 (a (a (a (a (a (a (a (a (a h7 (m 391555 v19)) (m 17865810 v21)) hE) hh) hB) hy) (m 347967 hu)) ht) (m 310904 v20))
private def _1:=L z0 (a (a (a (a (a (a (a (a (a h8 (m 412951 v19)) (m 14078670 v21)) hE) hh) (m (-3516629) hb)) hy) (m 328781 hu)) ht) (m 244617 v20))
private def _2:=L (k 2432) h9
private def _3:=L (m 256 v21) (a (k 9258) (m 132 h9))
private def _S:=L z0 (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 31351801 hD) (m 15676026 v1)) (m (-24569925) v2)) (m 5207325 hq)) (m 7078238 hl)) (m (-4487915) h9)) (m (-3465380) ho)) hn) (m 266636 v20)) (m 50 v19)) ht) hh) (m (-3502015) hb)) hy) (m 327461 hu)) (m 0 v21)) (m 243580 v22))
private def _N:=L z0 (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 246214661 hD) (m 109817879 v1)) (m (-415363707) v2)) (m 89907591 hq)) (m 117774312 hl)) (m (-74978513) h9)) (m (-58835977) ho)) hn) (m 4202724 v20)) (m 0 v19)) ht) hh) (m (-58425858) hb)) hy) (m 5303352 hu)) (m 39673 v21)) (m 4121495 v22))
private def _4:=T (a (k 1048577) v12) (a (m 4 v13) (m 5 hx))
private def _5:=L z0 (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 35266273 hD) (m 2633261 v1)) (m (-30632811) v2)) (m 6883357 hq)) (m 8433648 hl)) (m (-5457365) h9)) (m (-4396366) ho)) hn) (m 270375 v20)) (m 50 v19)) ht) hh) (m (-4176762) hb)) hy) (m 348011 hu)) (m 0 v21)) (m 309419 v22))
private def _6:=T (a (k 106850) v12) (a v13 hx)
private def _7:=L (a (m 3 v12) (k 32500)) (a (m 2 v13) (m 4 hx))
private def _8:=L v4 v9
private def _9:=L (m 2 v21) (a h9 (k 8))
private def _G:=T (k 343800) (a v13 (m 3 hx))
private def q0:=L (k 768) h9
private def q1:=L (m 256 v21) (a (k 8768) (m 129 h9))
private def q2:=L z0 (a (a (a (a (a (a (a (a (a h7 (m 391555 v19)) (m 17865810 v22)) ht) hh) hB) hy) (m 347967 hu)) (m 0 v20)) (m 310904 v21))
private def _U:=E v18 (a v3 (m 2 v16))
private def _V:=L (a (a (a (a (a (a (k 108) (m 2 v11)) (m 8 v10)) (m 14 v15)) (m 4 v6)) (m 7 v7)) (m 7 v9)) (a (m 39 v13) (m 14 v18))
private def q3:=T (a (k 4380000) (m 8 v2)) hA
private def q4:=T (k 145000) (a (a (a (m 2 v6) (m 3 h9)) (m 2 v0)) (m 2 v1))
private def _O:=L (a (m 4 v2) v2) (a (a (s (a (a (m 2 v10) (m 4 (s (a v7 v3) v4))) v6) (m 5 hb)) (m 4 v5)) (m 10 hx))
private def qa:=L (m 4 v19) hm
private def q5:=L (a (m 1000 v13) (m 1275 (a (m 2 v0) v1))) (a (k 315140000) (m 1200 v2))
private def q6:=L (a (m 2 v20) (k 128)) h9
private def q7:=L z0 (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 394091392 hD) (m 394091392 v1)) (m (-1108566400) v2)) (m 235663364 hq)) (m 318619836 hl)) (m (-554283200) h9)) (m (-158428028) ho)) hn) (m 16848554 v20)) (m 559966848 v21)) hE) (m 0 (m 2 z0))) (m (-158492760) hb)) (m 0 v5)) (m 14818353 hu)) ht) (m 11024372 v19))
private def q8:=L (m 3 v21) (a (k 4550) h9)
private def q9:=T (a (k 4194303) (m 8 v2)) hA
private def _C:=L (m 4 v22) hd
private def _t:=L z0 (s (s (a (m 8 v5) (m 2 v10)) (m 4 (s (a v7 v3) v4))) (m 4 v6))
private def _H:=L (m 4 v21) hd
private def _W:=L (m 4 v20) hd
private def qb:=L (m 4 v19) hd
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower
namespace _F861_0
open ProximityPrize.SubmissionBinaryLower.FQ.S
def gO:=a (a (a (a (a (a (a (a (m 313270656 (s v0 v1)) (m 195836407 v1)) (m (-445689955) v2)) (m 94608616 v3)) (m 128457651 (s v4 v5))) (m (-223066227) v6)) (m (-62026632) (s v7 v5))) (m 3773191 v8)) (m 5000000000 v9)
def gP:=a (a (a (a (a (a (a (a (m 246214661 (s v0 v1)) (m 109817879 v1)) (m (-415363707) v2)) (m 89907591 v3)) (m 117774312 (s v4 v5))) (m (-74978513) v6)) (m (-58835977) (s v7 v5))) (m 4202724 v8)) (m 5000000000 v9)
def gQ:=m 4 (a (s v3 v4) v7)
def gR:=a (a (a (a (a (a (m 1032020498 (s v0 v1)) (m 780518103 v1)) (m (-943063343) v2)) (m 240108907 v3)) (m 545087536 (s v4 v5))) (m (-271794316) v6)) (m (-264720081) (s v7 v5))
def gS:=a (a (a gR (m (-137844468) (s (a (s v15 v16) (m 2 v9)) (m 2 v5)))) (m 17637834 v8)) (m 5000000000 v9)
def gT:=m 2 v14
def gU:=m 20 v10
def gV:=s v15 v16
def gW:=a z0 z1
def gX:=m 3 v14
def gY:=s v4 v6
def gZ:=m 5303352 v11
def h0:=m 4121495 v13
def h1:=s (m 2 v3) v7
def h2:=m 5932836 v11
def h3:=m 4312376 v13
def h4:=m 234907 v12
def h5:=m 2 v17
def h6:=s v0 v1
def dZ:=T (a (a (a (a gP gU) gZ) (m 39673 v12)) h0) z0
def e:=L v1 v0
def cJ:=L z0 v4
def df:=L z0 v6
def i:=L (a (s (m 4 v2) (m 3 v0)) v1) h1
def b:=L z0 v9
def y:=L z0 v5
def o:=L z0 v8
def c:=L z0 v10
def bX:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def bJ:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def e0:=L (m 2 v2) (a v3 v0)
def w:=L z0 v11
def bb:=L z0 v12
def fm:=L z0 v13
def d:=E v14 (k 64)
def q:=L (a v0 v2) z1
def l:=L (n v14) v11
def g:=L (m (-2) v14) v12
def bK:=E gQ v14
def J:=L (m (-4) v14) v13
def eL:=L z0 gV
def cK:=E gQ gT
def bh:=L (m (-8) v14) v13
def N:=L gV (a (m 2 v4) (m 2 v0))
def dz:=L gX gQ
def b7:=L (m (-12) v14) v13
def e8:=L (a (a v6 v0) v2) z1
def de:=L z0 (a (a v3 v7) v0)
def fC:=L gQ (n v14)
def fD:=L (m 3 gQ) v13
def bE:=T (a (a (a (a (a gP (m (-58425858) v15)) gU) gZ) (m 39673 v12)) h0) z0
def eM:=L (n v0) v3
def f:=L v6 z1
def j:=L (a v2 v5) z1
def dg:=L v14 v15
def cL:=L (a (m (-12) v14) (m 3 gQ)) v13
def fE:=L (s (m 2 v15) v0) v4
def b0:=T (a (a (a (a (a gP (m (-58425858) v16)) gU) gZ) (m 39673 v12)) h0) z0
def bo:=L z0 v15
def bp:=L (a v6 v5) (a v4 v0)
def be:=L v14 v16
def eN:=L (a (m 2 v16) v15) (a v7 v4)
def e9:=T (a (a (a (a (a gP (m (-58425858) v17)) gU) gZ) (m 39673 v12)) h0) z0
def I:=L (s v17 v14) v8
def b9:=L (a v14 v6) v4
def cg:=L (s h5 v0) v4
def h:=L z0 v0
def b5:=L (s v15 v14) v8
def ch:=L v15 v4
def eO:=L gT v15
def gH:=T v3 (m (-9) v4)
def gI:=E (m 4 (a h6 v2)) (m 2 v4)
def gJ:=L (s (m 3 (m 4 (a h6 v2))) (m 15 v4)) v3
def bq:=L v6 (s (a (s (s (a h1 (m 4 v0)) (m 4 v2)) v1) v4) v7)
def dh:=L (m (-9) v14) v13
def eP:=L (s (m 3 gQ) (m 15 v14)) v13
def fF:=L (m 7 v14) gQ
def U:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def bc:=L (m 2 v2) v4
def eQ:=L (s v17 v14) v11
def eR:=L (s v17 gT) v12
def g0:=L v17 v14
def dA:=L (m (-5) v14) v13
def cM:=L (m 4 (s (s (a v15 (m 2 v16)) v7) v4)) v17
def dB:=L (s v16 v14) v11
def dC:=L (s v16 gT) v12
def g1:=L v16 v14
def cN:=L (s (m 4 v15) (m 2 (a v4 v0))) v16
def bU:=L v6 v4
def g2:=L v17 gT
def ea:=L gT v11
def dD:=L gT v13
def g3:=L v16 gT
def ba:=L (s v16 v14) v8
def g4:=L v14 v12
def br:=L (m 9 v14) v13
def bi:=E v16 v14
def g5:=L v16 gX
def bw:=E v15 v14
def t:=L (m 2 v5) v9
def bV:=L (m 4 v14) v11
def bW:=L gX v12
def B:=L v2 z0
def gK:=L v1 z1
def gL:=L (k 2) v0
def gM:=L h6 (m 2 z0)
def eS:=L (m 2 gW) gY
def g6:=L (a (m (-3) v14) (m 3 v17)) v13
def gN:=L v15 (a (a (m 2 v4) v0) z1)
def bF:=L (n v14) v12
def g7:=L (a (m (-3) v14) (m 3 v16)) v13
def A:=E v7 (s (a (m 2 v16) v15) v4)
def dE:=L (a v4 z1) v7
def x:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def D:=L (a v6 v1) (a (a (s (s (a h1 (m 3 v0)) (m 4 v2)) v1) v15) v0)
def fG:=E gQ (m 0 v14)
def bH:=L z0 v1
def fH:=E gQ (m 1 v14)
def fI:=L (m (-6) v14) v13
def fi:=E gQ gX
def b2:=L (m (-3) v14) v13
def fj:=E gQ (m 4 v14)
def bg:=G (m 2 (s (m 3 v4) (m 2 v16))) (a (m 3 (s v15 v0)) v6)
def co:=L (m 0 v14) v13
def cp:=E gQ (m 5 v14)
def g8:=E v4 (k 64)
def g9:=L v2 z1
def ga:=L v4 v6
def gb:=E v3 (s (a (m 2 v6) v5) v1)
def gc:=E (m 4 (a h6 v3)) (m 5 v4)
def gd:=L (s v1 v2) (m 2 (k 22))
def gf:=E v5 z1
def gg:=L (k 4) (s (m 2 v0) v3)
def da:=L (a v0 v2) v6
def e1:=L (m 2 (a (k 22) z1)) gY
def bD:=E v15 z1
def du:=L (m 5 v7) (a (a (s (a (m 4 v16) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def b3:=E gQ (m 6 v14)
def dv:=L gY (m 2 (k 20))
def e2:=L v6 z0
def cq:=L (m 2 (a (k 20) z1)) gY
def e3:=L gW v6
def eC:=L v15 z0
def fk:=L v0 z0
def eD:=L gW v15
def fl:=L v15 (a z1 gV)
def b6:=E v7 (s (a h5 v15) v4)
def b4:=E v17 v14
def cr:=L gV (m 2 z0)
def e4:=L gW v0
def z:=L gV v15
def bG:=L (m 5 v7) (a (a (s (a (m 4 v17) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def b1:=G (m 2 (s (m 3 v4) h5)) (a (m 3 (s v15 v0)) v6)
def db:=L (m 2 gW) gV
def e5:=L gY (m 2 (k 21))
def dw:=L (m 5 v7) (a (a (s (a (m 4 v15) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def cF:=L (m 2 (a (k 21) z1)) gY
def gh:=E v5 (k 64)
def gi:=L (a v0 v1) z1
def fO:=L v3 z1
def gj:=E v4 (s (a (m 2 v7) v6) v2)
def gk:=L v4 (s (a (m 2 v2) v0) (m 4 v1))
def gl:=E v7 v5
def gm:=E v1 z1
def gn:=E v6 z1
def go:=L (s v2 v3) (m 2 (k 21))
def bA:=E gQ (m 7 v14)
def fo:=L (m 8 v14) gQ
def cG:=E v16 gT
def cH:=E v8 v16
def fp:=L gQ (m 9 v14)
def fq:=E gQ (m 10 v14)
def dx:=L (m 11 v14) gQ
def cI:=E v2 z1
def dc:=E v16 gX
def eE:=L (m 2 v16) (m 3 v8)
def fr:=L gQ (m 15 v14)
def fs:=E gQ (m 16 v14)
def ft:=L (m 17 v14) gQ
def fP:=L (m 4 v14) v16
def fu:=L (m 4 v14) v8
def gp:=T (a (a (a (a (a (a (a gR (m (-137844468) (s (a (s v14 v15) (m 2 v9)) (m 2 v5)))) (m 17637834 v8)) (m 5000000000 v9)) gU) (m 21392695 v11)) (m 407122 v12)) (m 9455071 v13)) z0
def fQ:=E (a (s v3 v4) v7) z0
def gq:=L (s v14 v15) (a (m 2 v4) (m 2 v0))
def eF:=T (a (a (a (a gS gU) (m 21392695 v11)) (m 407122 v12)) (m 9455071 v13)) z0
def fv:=L z0 v2
def fw:=L (s (m 2 v7) (m 2 v0)) v15
def fx:=L v15 (a (a (m 2 v4) z1) v0)
def fR:=L (m 2 v5) (a v4 v0)
def r:=T (a (a (a (a (a gS (m (-171887762) v17)) gU) (m 21392695 v11)) (m 407122 v12)) (m 9455071 v13)) z0
def gr:=L gQ (u v14 (-9))
def gs:=L v5 (a v3 v0)
def bd:=L v14 v17
def gu:=L (u v14 (-8)) gQ
def dd:=L (a h5 v15) (a v7 v4)
def fS:=L gT v17
def fT:=L gQ (m 6 v14)
def fU:=L v7 v4
def dy:=L (s v18 v14) v11
def e6:=L (s v18 gT) v12
def fV:=L v18 v14
def eG:=L (m 4 (s (s (a v15 h5) v7) v4)) v18
def eH:=L (s (m 4 v17) (m 2 (a v4 v0))) v18
def fW:=L v18 gT
def gv:=L v18 gX
def fy:=E v3 (s v4 v7)
def fz:=L v7 z0
def gw:=L (m 3 v4) (s (a (m 2 v2) (m 3 v0)) (m 4 v1))
def gx:=L gW v4
def gy:=L (s v2 v3) (m 2 z0)
def fX:=L gW v7
def gz:=L (k 2) v4
def fY:=L (a (m (-3) v14) (m 3 v18)) v13
def gA:=L (a (k 4) z1) v15
def gB:=L (m 2 (a (k 2) z1)) gV
def eI:=E v17 gT
def eJ:=E v8 v17
def eK:=L (a v2 (m 3 v5)) v15
def fA:=E v17 gX
def fZ:=L h5 (m 3 v8)
def e7:=T (a (a (a (a gO gU) h2) h4) h3) z0
def b8:=T (a (a (a (a (a gO (m (-62549610) v15)) gU) h2) h4) h3) z0
def W:=T (a (a (a (a (a gO (m (-62549610) v16)) gU) h2) h4) h3) z0
def gC:=L (k 4) h1
def gD:=L h6 v0
def gE:=E v0 z1
def gF:=L (m 2 gW) h6
def gG:=L gY (m 2 (k 22))
def fB:=T (a (a (a (a (a gO (m (-62549610) v17)) gU) h2) h4) h3) z0
def M:Int:=120
def V:Int:=240
def bf:Int:=63640224
def bj:Int:=1628488
def bk:Int:=37820284
def bl:Int:=476076
def bm:Int:=49457940
def bn:Int:=85570780
def bs:Int:=1409442
def bt:Int:=25874256
def bu:Int:=30000000000
def bv:Int:=35597016
def bx:Int:=50432688
def bz:Int:=70551336
def bB:Int:=22639146
def bC:Int:=551377872
def bI:Int:=128356170
def bL:Int:=2019315952
def bM:Int:=2442732
def bN:Int:=28345866384
def bO:Int:=353630010
def bP:Int:=56730426
def bQ:Int:=60000000000
def bR:Int:=720326721
def bS:Int:=7546382
def bT:Int:=9357038
def bY:Int:=10000000000
def bZ:Int:=105827004
def ca:Int:=11865672
def cb:Int:=469814
def cc:Int:=594974272
def cd:Int:=788687649
def ce:Int:=827066808
def cf:Int:=8624752
def ci:Int:=1006009580
def cj:Int:=17798508
def ck:Int:=18897244256
def cl:Int:=20000000000
def cm:Int:=28071114
def cn:Int:=398586114
def cs:Int:=113460852
def ct:Int:=12937128
def cu:Int:=15000000000
def cv:Int:=158692
def cw:Int:=1636761384
def cx:Int:=16485980
def cy:Int:=199293057
def cz:Int:=21213408
def cA:Int:=256712340
def cB:Int:=313270496
def cC:Int:=4885464
def cD:Int:=5000000000
def cE:Int:=704721
def cO:Int:=11319573
def cP:Int:=1654133616
def cQ:Int:=18714076
def cR:Int:=18887887218
def cS:Int:=18910142
def cT:Int:=189101420
def cU:Int:=211654008
def cV:Int:=234907
def cW:Int:=289331255
def cX:Int:=35275668
def cY:Int:=352756680
def cZ:Int:=3773191
def d0:Int:=42785390
def d1:Int:=427853900
def d2:Int:=4312376
def d3:Int:=56691732768
def d4:Int:=5932836
def d5:Int:=66431019
def d6:Int:=704605494
def d7:Int:=814244
def d8:Int:=8142440
def d9:Int:=9448622128
def di:=-240108907
def dj:Int:=1215563800
def dk:Int:=1232774082
def dl:Int:=1369119472
def dm:Int:=46785190
def dn:Int:=513424680
def dp:Int:=59646369990
def dq:Int:=707260020
def dr:Int:=713475430
def ds:Int:=899742156
def dt:Int:=94439436090
def dF:=-1200544535
def dG:=-141912924
def dH:=-269722773
def dI:Int:=1097315838
def dJ:Int:=141912924
def dK:Int:=16810896
def dL:Int:=1784922816
def dM:Int:=226921704
def dN:Int:=234868498
def dO:Int:=235753340
def dP:Int:=269722773
def dQ:Int:=275688936
def dR:Int:=27764363
def dS:Int:=3308267232
def dT:Int:=359220932
def dU:Int:=5030047900
def dV:Int:=539445546
def dW:Int:=56142228
def dX:Int:=58776419
def dY:Int:=9770928
def eb:=-2309482956
def ec:=-47304308
def ed:Int:=10606704
def ee:Int:=1078914452
def ef:Int:=112284456
def eg:Int:=113383465536
def eh:Int:=132862038
def ei:Int:=1425701884
def ej:Int:=1630765896
def ek:Int:=1638522618
def el:Int:=2756889360
def em:Int:=2759012244
def en:Int:=29444648
def eo:Int:=343775524
def ep:Int:=40025094
def er:Int:=4005438668
def es:Int:=545587128
def et:Int:=6067283772
def eu:Int:=669198681
def ev:Int:=71194032
def ew:Int:=758113989
def ey:Int:=8242990
def ez:Int:=8405448
def eA:Int:=879102298
def eB:Int:=9933568981
def eT:=-89907591
def eU:Int:=1044131608
def eV:Int:=117876670
def eW:Int:=120609457
def eX:Int:=1338397362
def eY:Int:=141102672
def eZ:Int:=142371322
def f0:Int:=154249928
def f1:Int:=156635248
def f2:Int:=180408458
def f3:Int:=210389823
def f4:Int:=22586281080
def f5:Int:=240108907
def f6:Int:=247289700
def f7:Int:=252163440
def f8:Int:=283825848
def f9:Int:=29800706943
def fa:Int:=313270456
def fb:Int:=318201120
def fc:Int:=3772253372
def fd:Int:=420779646
def fe:Int:=467108268
def ff:Int:=488790343
def fg:Int:=925499568
def fh:Int:=998712788
def fJ:=-1348613865
def fK:=-1823127580
def fL:=-19721962136
def fM:Int:=140000000000
def fN:Int:=298231849950
@[reducible] def c0:List FQ.C:=[p [gK,gL,gM] [1,1,1],p [gD,gE,gF] [1,1,1]]
@[reducible] def c1:List FQ.C:=[p [gH,gI,gJ] [1,-3,1],p [bH,fO,gw,gx,fk,gy] [4,2,1,3,3,2]]
@[reducible] def c2:List FQ.C:=[p [g8,g9,ga,gb,gc,gd,gf,gg] [-7,10,12,-6,1,10,-6,2]]
@[reducible] def c3:List FQ.C:=[p [gh,gi,fO,gj,gk,gl,gm,gn,go] [-2,1,3,-1,1,-2,-5,-1,3]]
@[reducible] def c4:List FQ.C:=[p [dZ,e,cJ,df,i,b,y,o,c,bX,bJ,e0,w,bb,fm] [2,194942186,99,85591499,77851378,bY,273579228,ez,40,195727949,39820576,24112426,ed,79346,ey],p [e7,h,e,b,y,bp,o,c,bX,bJ,de,fQ,w,bb,fm] [2,77959739,dN,bY,132419379,442499,bS,40,132419459,cB,80,-189217152,ca,cb,cf]]
@[reducible] def c5:List FQ.C:=[p [dZ,d,e,q,cJ,df,b,y,o,c,l,g,bX,bJ,bK,J] [4,-2432879,es,155702756,77851576,452961984,cl,80050188,dK,80,cz,cv,157901764,cc,eT,cx],p [dZ,d,e,q,cJ,b,o,c,l,g,e8,bX,e0,de,fC,fD] [2,-3929896,272793564,26857781,18913241,bY,ez,40,ed,79346,91018691,58938335,297487136,ep,14695292,ey],p [e7,d,h,e,b,y,o,c,l,g,e8,bX,bJ,de,cK,bh] [4,-24725522,156804476,469736996,cl,262183764,15092764,80,23731344,939628,1769996,263953920,626540992,1770156,-94166077,17249504],p [e7,d,h,e,b,y,o,c,l,g,e8,bX,bJ,de,dz,b7] [4,-49893583,156804476,469736996,cl,262183764,15092764,80,23731344,939628,1769996,263953920,626540992,1770156,94166077,17249504],p [e7,d,h,e,f,b,o,c,l,g,e8,bX,e0,de,fC,fD] [8,-35766059,575792716,939473992,990898220,40000000000,30185528,160,47462688,1879256,527907520,265724076,1253081984,265724076,86987259,34499008]]
@[reducible] def c6:List FQ.C:=[p [bE,d,e,q,eM,f,i,b,y,j,o,c,l,g,dg,cL,fE] [1,-23366248,127018745,97864024,eW,74978513,9378037,cD,221049200,279987535,4202724,20,5303352,39673,78206886,4121495,68316372],p [bE,d,h,e,f,i,b,y,j,b5,c,l,g,ch,bK,b7,eO] [12,-566828661,127866004,1041787112,ds,cc,bQ,1897207376,2604467396,bx,V,bf,bl,1302234292,dR,bm,651556684],p [bE,d,h,e,f,i,b,y,j,b5,c,g,bq,ch,b9,dh,w] [2,-16586943,12056213,182885973,22854670,62143228,bY,353220380,471097050,ez,40,79346,dR,108446268,99337993,ey,ed],p [bE,d,h,e,f,i,b,y,j,b5,c,l,g,ch,b9,dz,eP] [12,-156490891,127866004,1041787112,248185472,cc,bQ,1897207376,2604467396,bx,V,bf,bl,650677608,651556684,eW,bm],p [bE,d,e,f,i,b,y,j,bp,b5,c,l,g,bq,ch,b9,J] [2,-35138976,182885973,22854670,62143228,bY,365276593,471097050,12056213,ez,40,ed,79346,dR,108446268,87281780,ey],p [bE,d,h,e,q,i,b,j,b5,c,l,g,bq,ch,b9,fF,b7] [4,-19639213,799117196,388626616,797859440,32867776,cl,dO,dK,80,cz,cv,124092736,216892536,175821316,11427335,cx],p [bE,d,e,bU,i,b,t,bp,b5,c,U,bc,bV,bW,br,bw,B] [12,-288,dI,827404878,dV,59682538629,317461371,72337278,bx,V,55528726,402492136,bf,bl,bm,650677608,1799483124],p [bE,d,h,e,i,b,y,j,b5,c,U,bc,bV,bW,br,bw,eS] [6,-144,36168639,548657919,dP,bu,546111552,899741562,25216344,M,dR,201246068,31820112,238038,24728970,325338804,449871078],p [bE,d,e,b,t,b5,c,g,da,x,dw,bw,J,b3,w,B,cF] [8,335876120,1091174256,39764246660,dO,33621792,160,317384,311405512,171401369,203709435,1248622812,32971960,-179815182,42426816,2325898668,503814746],p [bE,d,e,q,f,b,y,j,b5,c,l,g,x,dw,bw,b7,fo] [12,-80142368,cw,fe,540521224,bQ,262514252,969774272,bx,V,bf,bl,886870486,179610466,dl,bm,dP],p [gp,e,bU,i,b,o,c,bX,bJ,e0,de,fQ,w,bb,fm,gq] [2,431731638,4678161,71273152,d9,cX,40,4678519,534231952,261606568,71273510,-4791432,d0,d7,cS,dQ],p [b8,d,e,q,eM,f,i,b,y,j,o,c,l,g,dg,cL,fE] [1,-32717506,107156129,27229860,125800888,223066227,10278120,cD,310916596,377347615,cZ,20,d4,cV,90868668,d2,76709139],p [b8,d,h,e,f,i,b,y,j,b5,c,l,bq,b9,b7,bb,fE] [2,-45785157,114234515,140259882,247993571,65163968,bY,380083408,512945446,bS,40,ca,en,168694235,cf,cb,dX],p [b8,d,h,e,f,i,b,y,j,b5,c,l,g,ch,bK,b7,eO] [3,-166063875,274238725,195667499,eu,f1,cu,511235816,710528873,cO,60,cj,cE,355928305,7361162,ct,179599048],p [b8,d,h,e,f,i,b,y,j,b5,c,g,bq,ch,b9,dh,w] [1,-11904519,86505467,70129941,153384995,32581984,cD,190041704,256472723,cZ,20,cV,14722324,dX,54958908,d2,d4],p [b8,d,h,e,f,i,b,y,j,b5,c,l,g,ch,b9,dz,eP] [3,-49365271,274238725,195667499,489599633,f1,cu,511235816,710528873,cO,60,cj,cE,176329257,179599048,31450222,ct],p [b8,d,h,e,f,i,b,y,j,b5,c,l,g,bq,ch,b9,J] [1,-27533563,86505467,70129941,153384995,32581984,cD,190041704,256472723,cZ,20,d4,cV,14722324,dX,54958908,d2],p [b8,d,h,e,q,f,b,j,b5,c,l,g,bq,ch,b9,fF,b7] [1,-13398295,300983659,78275437,222623688,137094003,cD,d5,cZ,20,d4,cV,39158812,dX,46813412,4072748,d2],p [b8,d,e,bU,i,b,y,bp,b5,c,fy,bV,bW,br,bw,B,fz] [1,-697839,117434229,27229860,20,cD,129405348,195836367,cZ,20,-94608576,d4,cV,d2,dX,445689875,156635188],p [b8,d,h,e,f,i,b,bp,b5,c,U,bV,bW,br,bw,B,eS] [3,-2093517,60223344,f3,313270376,dJ,cu,cy,cO,60,14722324,cj,cE,ct,176329257,710528873,f1],p [b8,d,e,f,bU,i,b,t,b5,c,U,bV,bW,br,bw,B,e4] [6,-4187034,fd,626540752,711856610,f8,f9,cy,bB,M,en,bv,bs,bt,352658514,1421057746,519032802],p [b8,d,h,e,q,i,b,j,b5,c,fy,bV,bW,br,bw,eS,fz] [1,-697839,575095223,117434229,379258856,20,cD,d5,cZ,20,-94608576,d4,cV,d2,dX,223066227,156635188],p [b8,d,e,q,f,i,b,t,b5,c,U,bV,bW,br,bw,gC,fX] [12,-8374068,1025361821,729899168,2676794724,383849167,59601413886,cn,45278292,V,770745906,ev,2818884,51748512,705317028,183802529,2135569830],p [b8,d,h,e,b,j,b5,c,g,x,dw,bw,J,b3,w,B,e2] [6,-9047060,235206954,d6,bu,cn,bB,M,bs,ff,90204229,dr,bt,dG,bv,320392244,1157988904],p [b8,d,h,e,f,b,t,b5,c,g,dw,bw,J,b3,w,B,cF] [10,636642024,392011590,1174342490,626540592,49667844905,332155095,37731910,200,2349070,cB,1840846174,43123760,-236521540,59328360,4456899550,977580686],p [b8,d,h,e,f,b,t,b5,c,g,x,bw,J,b3,w,cI,e5] [2,-123287992,78402318,dN,626540912,eB,d5,bS,40,cb,cB,117552838,cf,ec,ca,-361702074,f2],p [b8,d,h,e,b,j,b5,c,l,g,x,dw,bw,bh,bA,B,e2] [6,-11865944,235206954,d6,bu,cn,bB,M,bv,bs,ff,90204229,dr,bt,dG,320392244,1157988904],p [b8,d,h,e,f,b,t,b5,c,l,g,x,bw,bh,bA,cI,e5] [2,-124227620,78402318,dN,626540912,eB,d5,bS,40,ca,cb,cB,117552838,cf,ec,-361702074,f2],p [b8,d,h,e,f,b,y,j,b5,c,l,g,x,dw,bw,b7,fo] [6,-50281844,235206954,d6,1157988904,bu,320392244,718978358,bB,M,bv,bs,ff,90204229,dr,bt,dJ]]
@[reducible] def c7:List FQ.C:=[p [dZ,d,e,q,cJ,df,b,eL,o,c,l,g,bX,bJ,cK,bh,N] [4,-26396550,es,235752944,37826482,412936890,cl,ep,dK,80,cz,cv,eV,cc,eT,cx,ep],p [dZ,d,e,q,cJ,df,b,eL,o,c,l,g,bX,bJ,dz,b7,N] [4,-50360221,es,235752944,37826482,412936890,cl,ep,dK,80,cz,cv,eV,cc,89907591,cx,ep],p [b0,d,e,q,bo,f,i,b,y,j,bp,o,c,l,g,be,cL,eN] [2,-14685922,133428033,75118591,eW,133933739,139365531,bY,96293316,198146699,16023287,ez,40,ed,79346,124367198,ey,eW],p [b0,d,h,e,q,bo,f,i,b,j,o,c,l,be,bK,b7,bb,eN] [20,-77412597,770653716,1302233756,1425699904,1302234292,1499570260,ei,100000000000,1178766700,84054480,400,106067040,1435951424,263312987,82429900,793460,1302234292],p [bE,d,e,q,f,i,b,y,j,o,c,dg,U,dB,dC,g1,dA,cN] [6,-502237683,548657919,614948507,449871078,dP,bu,333655181,687285191,25216344,M,951679144,dR,31820112,238038,293500423,24728970,325558573],p [bE,d,e,q,f,i,b,j,o,c,dg,U,bc,dC,g3,ea,dD,cN] [12,-160009962,dI,562586652,ds,dV,bQ,dq,bx,V,568737564,55528726,667310362,bl,316985889,bf,bm,317461965],p [bE,d,e,q,f,i,b,j,b5,c,U,bc,dB,dC,g5,br,bw,cN] [12,-189229653,dI,562586652,ds,dV,bQ,dq,bx,V,55528726,667310362,bf,bl,253345665,bm,-619170252,317461965],p [bE,d,e,q,f,bU,i,b,j,o,c,U,bc,bF,dB,eO,g7,cN] [12,-81401640,dI,351690810,794294235,105447921,dV,bQ,dq,bx,V,55528726,772758283,bl,bf,146945880,bm,212014044],p [b0,d,q,f,i,b,j,o,c,be,A,dE,x,D,b7,fG,w,bF] [84,-1564932644,3521846848,982942988,826825480,420000000000,4950820140,353028816,1680,5722732136,-5315252104,ee,462393516,5315252104,346205580,1182979381,445481568,3332532],p [b0,d,bH,q,f,i,b,j,o,c,l,be,A,dE,D,b7,fH,bb] [60,-386368427,462393516,3044054624,437877268,524533412,300000000000,3536300100,f7,1200,fb,4616115544,-4060833512,770653180,4060833512,f6,944069597,2380380],p [b0,d,q,f,i,b,j,o,c,g,be,A,dE,x,D,dh,cK,w] [84,-234258090,3521846848,982942988,826825480,420000000000,4950820140,353028816,1680,3332532,5722732136,-5315252104,ee,462393516,5315252104,346205580,1182979381,445481568],p [b0,d,h,q,f,i,b,j,o,c,l,g,be,A,x,D,fI,fi] [28,-61290369,ee,1995979008,276270784,172854736,fM,1650273380,117676272,560,148493856,1110844,2010331136,fK,536,1823127580,115401860,368638021],p [b0,d,q,f,i,b,y,j,o,c,be,A,x,D,b2,fj,w,bF] [28,-188462628,917064556,276270784,172854736,fM,ee,2729187832,117676272,560,2010331136,fK,536,1823127580,115401860,368638021,148493856,1110844],p [b0,d,q,f,i,b,t,o,c,l,be,A,bg,D,co,cp,bb,B] [36,-23974901,1179083460,355204528,222241344,178939109970,1060890030,151298064,720,190920672,2584710848,-2344019796,536,2344021404,148373820,473963055,1428228,3508959000],p [b0,d,e,i,b,j,o,c,l,da,A,x,D,co,cp,bb,e1,B] [20,771859485,978284172,581134308,100000000000,1178766700,84054480,400,106067040,197379472,-584258580,62951276,584258580,82429900,133158489,793460,1112691152,2017751312],p [b0,d,h,e,b,y,j,ba,c,l,da,A,bi,co,cp,bb,e1,bD] [4,995327429,1565059348,es,cl,299913656,535666996,dK,80,cz,1125787832,cc,1406841080,cx,eT,cv,ei,cc],p [b0,d,e,q,bo,f,b,t,ba,c,g,du,bg,bi,J,b3,w,dv] [60,-26567562326,8183806920,24921822420,f4,33251444032,fN,1768150050,f7,1200,2380380,dL,7528760360,fL,f6,fJ,fb,39851339244],p [b0,d,e,b,t,ba,c,g,da,A,x,bg,bi,J,b3,w,B,e2] [12,-566,cw,dp,bO,bx,V,bl,fe,1077662796,dq,dT,dl,bm,dH,bf,1688216136,1007629492],p [b0,d,e,b,t,ba,c,g,A,bg,bi,J,b3,w,B,cq,e3,eC] [12,1094317138,cw,dp,bO,bx,V,bl,dL,439271516,2463437176,bm,dH,bf,4984364484,1641476556,1181005916,fe],p [b0,d,e,f,b,t,ba,c,g,A,bg,bi,J,b3,w,B,fk,eD] [12,-566,cw,186891214,dp,bO,bx,V,bl,dL,712850942,dl,bm,dH,bf,4984364484,820738278,bO],p [b0,d,h,e,b,t,j,ba,c,g,A,x,bi,J,b3,w,bD,cF] [12,599827538,192026716,cw,59886976568,113023432,481213156,bx,V,bl,659134984,1125787832,1968947576,bm,dH,bf,659134984,ds],p [b0,d,e,q,bo,f,b,t,ba,c,l,g,du,bg,bi,bh,bA,dv] [60,-26608816271,8183806920,24921822420,f4,33251444032,fN,1768150050,f7,1200,fb,2380380,dL,7528760360,fL,f6,fJ,39851339244],p [b0,d,e,f,b,t,ba,c,l,g,A,x,du,bi,bh,bA,bD,cF] [20,441503431,2727935640,768871108,99410616650,589383350,84054480,400,106067040,793460,778513780,2076818535,23907809,2737121476,82429900,-449537955,778513780,682883534],p [b0,d,e,q,f,i,b,j,c,l,g,A,x,D,cG,cH,b2,fp] [4,-8003559,154130636,108990560,127541904,46712196,cl,dO,80,cz,cv,-172372148,110093388,172372148,-127851760,-16810896,cx,19634581],p [b0,d,e,q,f,i,b,j,c,g,A,x,D,cG,cH,b2,fq,w] [4,-9582386,154130636,108990560,127541904,46712196,cl,dO,80,cv,-172372148,110093388,172372148,-127851760,-16810896,cx,19634581,cz],p [b0,d,e,q,f,b,t,c,l,g,A,x,bg,cG,cH,b2,dx,B] [12,-15745363,cw,fe,540521224,dp,bO,V,bf,bl,1077662796,dq,dT,dl,-50432688,bm,dP,1688216136],p [b0,d,e,q,f,b,t,c,l,g,A,x,cG,cH,b2,dx,cI,bD] [12,-15745363,cw,107887336,ds,dp,bO,V,bf,bl,dT,ei,dl,-50432688,bm,dP,-826330388,dT],p [b0,d,h,q,f,i,b,j,c,l,g,A,x,D,dc,eE,b2,fr] [28,-239854513,ee,1995979008,276270784,172854736,fM,1650273380,560,148493856,1110844,fK,536,1823127580,-2088781984,39225424,115401860,368638021],p [b0,d,e,q,f,b,t,c,A,bg,D,dc,eE,b2,fs,w,bF,B] [4,-2974456,74080448,155702756,23004848,19882123330,eV,80,-112285748,41155864,dO,-166698784,5603632,cx,27969079,cz,cv,562738712],p [b0,d,e,q,f,b,t,ba,c,A,x,dc,b2,fs,w,bF,cI,bD] [12,-8923368,cw,107887336,ds,dp,bO,bx,V,dT,ei,dl,bm,dH,bf,bl,-826330388,dT],p [b0,d,e,q,f,i,b,t,ba,c,l,g,x,bg,D,dc,b2,ft] [14,-76651177,1496389754,263590290,961835290,281369356,69587431655,412568345,58838136,280,74246928,555422,1040608127,21965973,65897919,671259984,57700930,141042931],p [b0,d,e,q,f,i,b,j,c,l,g,A,x,bg,D,fP,fu,b2] [6,-32320870,349003440,163485840,230582018,70068294,bu,bO,M,31820112,238038,-140750736,224043825,19634581,199654479,9484648,25216344,24728970]]
@[reducible] def c8:List FQ.C:=[p [eF,d,e,fv,cJ,df,b,t,o,c,l,g,bJ,fw,fx,bK,J,N] [4,-15,ci,266375668,cQ,932137256,cR,bT,bz,80,bn,bj,2019314520,716,716,di,bk,bC],p [eF,d,e,cJ,df,i,b,fR,o,c,l,g,bJ,fw,fx,cK,bh,N] [2,-19096908,477687805,29995504,348840741,25316985,d9,4678519,cX,40,d0,d7,892429373,20638824,20638824,-107395961,cS,dQ],p [eF,d,e,cJ,df,i,b,fR,o,c,l,g,bJ,fw,fx,dz,b7,N] [2,-50852301,477687805,29995504,348840741,25316985,d9,4678519,cX,40,d0,d7,892429373,20638824,20638824,107395961,cS,dQ],p [eF,d,e,f,i,b,bp,o,c,l,g,e8,e0,de,fC,fD,N] [4,-62431473,863463634,1049749828,142545946,ck,cQ,bz,80,bn,bj,18713360,1591678114,142545946,151259229,bk,bC],p [e7,h,e,b,y,bp,eL,o,c,l,g,bX,bJ,bK,J,N] [2,77959739,dN,bY,132419379,442499,40,bS,40,ca,cb,132419459,cB,ec,cf,40],p [W,d,h,e,bo,f,i,b,y,j,o,c,l,g,be,b9,cL,eN] [1,-18908811,49479279,44255685,62900444,209257532,73178564,cD,86544680,152975699,cZ,20,d4,cV,63251278,13808695,d2,62900444],p [W,d,h,e,q,bo,f,i,b,j,o,c,l,be,bK,b7,bb,eN] [2,-15644733,238907050,82987892,150995448,eZ,446132454,151880606,bY,eh,bS,40,ca,159643424,28635995,cf,cb,eZ],p [b8,d,e,f,i,b,y,j,o,c,dg,U,bc,dB,dC,g1,dA,cN] [6,-272470821,fd,eX,f8,bu,636824016,1035410130,bB,M,662767944,en,192823808,bv,bs,222509943,bt,259516401],p [b8,d,h,e,q,f,i,b,j,o,c,dg,U,dC,g3,ea,dD,cN] [6,-459501494,829647824,fd,1022471632,eX,f8,bu,cn,bB,M,1048415560,en,bs,354518863,bv,bt,355928305],p [b8,d,h,e,f,i,b,j,o,c,dg,U,bc,dB,dC,g5,br,cN] [6,-30484515,318412008,fd,eX,f8,bu,cn,bB,M,25943928,en,511235816,bv,bs,63303939,bt,100310397],p [b8,d,h,e,f,i,b,y,j,b5,c,U,bc,bF,dB,eO,g7,cN] [3,-31586436,146296617,f3,eu,dJ,cu,25818774,225111831,cO,60,14722324,242708521,cE,cj,50110311,ct,56609892],p [W,d,bH,f,i,b,j,o,c,be,A,dE,x,D,b7,fG,w,bF] [12,-146181308,281668958,1916505896,170302290,bQ,797172228,45278292,V,769982336,-760288828,359047240,207185690,760288828,51748512,181469711,ev,2818884],p [W,d,bH,q,f,i,b,j,o,c,l,be,A,dE,D,b7,fH,bb] [6,-82838923,285864462,165748552,875378672,64432576,bu,cn,bB,M,bv,550739720,-463018690,179523620,463018690,bt,121812709,bs],p [W,d,bH,q,f,i,b,j,o,c,g,be,A,dE,D,dh,cK,w] [6,-71427114,285864462,165748552,875378672,64432576,bu,cn,bB,M,bs,550739720,-463018690,179523620,463018690,bt,121812709,bv],p [W,d,h,bH,q,f,i,b,j,o,c,l,g,be,A,D,fI,fi] [2,-9181627,179523620,59383430,150995448,303761132,9509284,bY,eh,bS,40,ca,cb,159643424,-142371322,eZ,cf,28635995],p [W,d,h,bH,f,i,b,y,j,o,c,be,A,D,b2,fj,w,bF] [2,-18755374,28528172,59383430,303761132,9509284,bY,150995448,283857486,bS,40,159643424,-142371322,eZ,cf,28635995,ca,cb],p [W,d,h,bH,f,b,t,o,c,l,be,A,D,co,cp,bb,gG,B] [2,-21239024,320,78401998,313270416,eB,d5,bS,40,ca,188171276,-156635248,f1,cf,31013316,cb,23773210,264838918],p [W,d,h,e,f,i,b,j,o,c,l,A,D,co,cp,bb,e1,B] [6,265582661,423378230,141136558,751639972,188171276,bu,cn,bB,M,bv,-187648830,187648830,bt,45997129,bs,399108560,772273192],p [W,d,h,e,b,y,j,ba,c,l,A,D,bi,co,cp,bb,e1,bD] [1,126436295,117518763,39116605,cD,222623648,289054667,cZ,20,d4,39158782,39158822,137093983,d2,-4072743,cV,183907405,78317604],p [W,d,h,e,f,b,eK,ba,c,g,x,du,bg,bi,J,b3,w,dv] [6,-303419708,102344916,d6,1613872162,bu,eh,bB,M,bs,635319423,60898413,44287346,419102782,bt,dG,bv,441558972],p [W,d,h,e,b,t,ba,c,g,A,bi,J,b3,w,B,cq,e3,eC] [2,503253000,391672814,dN,eB,d5,bS,40,cb,cB,744093830,cf,ec,ca,891379910,759403030,313270576,cB],p [W,d,e,f,b,t,ba,c,g,A,bg,J,b3,w,B,fk,eD,e5] [4,-481681660,469736996,1233693423,19867137962,eh,15092764,80,939628,626540992,372046915,17249504,-94608616,23731344,1782759820,332795117,489599753,dr],p [W,d,h,e,b,y,j,ba,c,g,A,x,bi,J,b3,w,bD,cF] [3,441608924,430873933,352302747,cu,511235656,710528713,cO,60,cE,fa,156635288,802870169,ct,-70956462,cj,fa,eu],p [W,d,h,e,f,b,eK,ba,c,l,g,x,du,bg,bi,bh,bA,dv] [6,-306238592,102344916,d6,1613872162,bu,eh,bB,M,bv,bs,635319423,60898413,44287346,419102782,bt,dG,441558972],p [W,d,h,e,b,t,ba,c,l,g,A,bi,bh,bA,B,cq,eC,e3] [2,502313372,391672814,dN,eB,d5,bS,40,ca,cb,cB,744093830,cf,ec,891379910,759403030,cB,313270576],p [W,d,h,e,f,b,t,ba,c,l,g,A,bg,bi,bh,bA,B,eD] [6,-11865944,35913897,d6,958695847,f9,cy,bB,M,bv,bs,939811488,379701515,dr,bt,dG,2674139730,cy],p [W,d,h,e,q,b,j,ba,c,l,g,A,x,bi,bh,bA,bD,cF] [3,440199482,942109589,352302747,511235656,cu,cy,cO,60,cj,cE,fa,156635288,802870169,ct,-70956462,fa,eu],p [W,d,h,q,f,i,b,j,c,l,g,A,x,D,cG,cH,b2,fp] [7,-58687066,628332670,290950348,1181930822,62974209,35000000000,465017133,140,41529852,1644349,-379532767,148458575,379532767,-347630601,-26412337,30186632,55688410],p [W,d,h,q,f,i,b,j,c,g,A,x,D,cG,cH,b2,fq,w] [7,-44528508,628332670,290950348,1181930822,62974209,35000000000,465017133,140,1644349,-379532767,148458575,379532767,-347630601,-26412337,30186632,55688410,41529852],p [W,d,e,bo,f,b,eK,c,l,g,A,du,bg,cG,cH,b2,dx,B] [3,-9026318,352302747,51172458,461390975,cu,d5,60,cj,cE,290336259,35913897,135979912,356737715,-11319573,ct,70956462,1270638846],p [W,d,h,e,f,b,t,c,l,g,A,x,cG,cH,b2,dx,cI,bD] [6,-18052636,415615412,d6,eX,f9,cy,M,bv,bs,f2,759403030,dr,-22639146,bt,dJ,-363472390,f2],p [W,d,h,q,f,i,b,j,c,l,g,A,x,D,dc,eE,b2,fr] [21,-137324610,1884998010,872851044,3545792466,188922627,105000000000,1395051399,420,124589556,4933047,-1138598301,445375725,1138598301,-1016479466,26412337,90559896,167065230]]
@[reducible] def c9:List FQ.C:=[p [W,d,h,e,f,i,b,j,c,A,x,bg,D,dc,eE,b2,w,bF] [6,-28509138,320358099,222104943,1139073962,85151145,bu,cn,M,-196728612,285062556,648697,198674703,-35847116,bS,bt,bv,bs],p [W,d,h,e,f,i,b,j,ba,c,l,g,A,x,bg,dc,b2,ft] [12,-181680063,640716198,1238908698,2543047528,170302290,bQ,797172228,45278292,V,ev,2818884,401241588,967474518,133747196,972811420,51748512,198674703],p [W,d,h,e,f,i,b,j,c,l,g,A,x,bg,D,fP,fu,b2] [6,-57535324,320358099,222104943,1139073962,85151145,bu,cn,M,bv,bs,-196728612,285062556,648697,198674703,20754352,bB,bt]]
@[reducible] def c10:List FQ.C:=[p [e9,d,e,q,i,b,y,j,eL,I,c,l,b9,bK,b7,bb,N,cg] [12,-164409601,1041787112,274626132,cc,bQ,1622581244,2329841264,38576666,bx,V,bf,ds,dR,bm,bl,38576666,325338804],p [b0,d,e,q,bo,f,i,b,j,o,c,be,U,bc,eQ,eR,g0,dA,cM] [24,-324481611,2194631676,1125173304,1269847860,1799484312,1078891092,120000000000,1414520040,100865376,480,1137475128,534340072,488055484,127280448,952152,189229365,98915880,317461965],p [b0,d,e,q,bo,f,bU,i,b,j,o,c,U,bc,eR,g2,ea,dD,cM] [12,-50918754,dI,278217870,350555148,757557765,142184391,dV,bQ,dq,bx,V,172380442,575791321,bl,87162711,bf,bm,87638787],p [b0,d,e,q,bo,f,bU,i,b,j,ba,c,U,bc,eQ,g4,br,bi,cM] [12,-189968808,dI,182223618,254560896,709560639,190181517,dV,bQ,dq,bx,V,140382358,687784615,bf,bl,bm,141555816,bf],p [b0,d,e,q,bo,f,i,b,j,o,c,l,g,be,U,bc,g6,gN,cM] [6,-136457034,548657919,267483776,303652415,449871078,dP,bu,bO,25216344,M,31820112,238038,242940132,126680243,142728196,24728970,6904775,74186910],p [e9,d,e,b,t,fl,I,c,g,da,b6,b4,J,b3,w,B,cq,cr,e4] [4,950467734,es,19882123330,eV,cc,dK,80,cv,1125787832,cc,1406841080,cx,eT,cz,535666996,ei,cc,1565059348],p [e9,d,e,q,f,b,t,z,I,c,g,bG,b1,b4,J,b3,w,db,e5] [60,-26567562326,8183806920,24921822420,33251444032,fN,1768150050,f4,f7,1200,2380380,dL,7528760360,fL,f6,fJ,fb,f4,39851339244],p [e9,d,e,b,t,fl,I,c,l,g,da,b6,b1,b4,bh,bA,B,cq,cr] [8,330375594,1091174256,39764246660,dO,16154033,33621792,160,42426816,317384,295251479,1189948544,391264837,1248622812,32971960,-179815182,3027658177,503814746,16154033],p [e9,d,e,q,f,b,t,z,I,c,l,g,b6,b1,b4,bh,bA,B,db] [12,-8251355,cw,820738278,186891214,dp,bO,bO,bx,V,bf,bl,dL,712850942,dl,bm,dH,4163626206,bO],p [r,d,e,q,eM,f,i,b,y,j,o,c,l,g,cL,N,cg,gr] [4,-87273639,680948132,18713360,eU,1087177264,325061448,ck,2434580144,2453294220,bz,80,bn,bj,bk,bC,eo,69993867],p [r,d,e,q,eM,f,i,b,gs,o,c,l,g,bd,cL,N,cg,B] [1,-4319943,100243166,4678340,46372782,271794316,151259229,4724311064,4678519,17637834,20,21392695,407122,139987734,9455071,137844468,155937748,333348087],p [r,d,h,e,q,i,b,j,z,I,c,l,g,b9,cL,N,cg,gu,bD] [12,-1013453884,6388745792,fh,3183354080,bL,d3,dW,1055786590,cU,V,cA,cC,3261531792,cs,598347026,fg,51051301,1055786590],p [r,d,h,e,f,i,b,y,j,z,I,c,l,g,bq,b9,cL,N,dd] [2,-56315547,507820045,149435031,77463208,250371132,d9,462490612,471847650,f0,cX,40,d0,d7,103198627,362926797,cS,121439008,f0],p [r,d,e,f,i,b,y,j,o,c,l,bd,b9,bK,b7,bb,N,cg] [12,-124549317,fh,3205391712,bL,d3,3183354080,3239496308,cU,V,cA,1975983056,56140080,cW,cs,cC,cP,2019318100],p [r,d,h,e,q,i,b,j,z,o,c,l,bq,b9,bK,b7,bb,N,dd] [4,-43065867,2155373104,358695436,1164282720,226165100,ck,cQ,eo,bz,80,bn,421149044,666028220,83548165,bk,bj,207602348,eo],p [r,d,e,f,b,y,j,o,c,l,g,bq,b9,bK,b7,fS,N,cg] [4,-107953329,501180592,563634916,ck,1734223344,1752937420,bz,80,bn,bj,504828988,18713360,12305587,bk,322108360,bC,504829704],p [r,d,h,e,q,i,b,j,z,o,c,l,g,bq,b9,bK,b7,N,dd] [4,-39808891,2155373104,358695436,1164282720,226165100,ck,cQ,eo,bz,80,bn,bj,421149044,666028220,83548165,bk,207602348,eo],p [r,d,e,q,f,i,b,y,j,o,c,g,bd,cK,dh,w,N,cg] [12,-478682110,fh,56140080,3261531792,bL,d3,3127214000,3183356228,cU,V,cC,2088263216,cW,cs,cA,cP,2075458180],p [r,d,h,e,q,i,b,j,z,I,c,g,bq,b9,cK,dh,w,N,dd] [2,-42370511,1086505469,188166635,617417028,95444716,d9,bT,f0,cX,40,d7,219393439,324195193,37364624,cS,d0,121439008,f0],p [r,d,e,f,i,b,y,j,o,c,l,g,bd,b9,dz,eP,N,cg] [12,-216880991,fh,3205391712,bL,d3,3183354080,3239496308,cU,V,cA,cC,1975983056,56140080,51051301,cs,cP,2019318100],p [r,d,h,e,q,f,i,b,j,z,o,c,l,g,bq,b9,eP,N,dd] [2,-34860789,987948491,149435031,462490612,59825374,232733298,d9,bT,171887762,cX,40,d0,d7,120836461,362926797,cS,103801174,171887762],p [r,d,e,q,f,b,y,j,o,c,l,g,bd,bq,fT,J,N,cg] [4,-45592666,501180592,18713360,582348276,ck,1715509984,1734224060,bz,80,bn,bj,359535080,504828988,12305587,bk,bC,523543064],p [r,d,h,e,q,b,j,z,o,c,l,g,da,bq,b9,fT,J,N,dd] [8,-75425776,4649993858,830473422,2554730540,37794488512,37428152,687551048,eY,160,171141560,3256976,226165100,1181545738,1218973890,110555055,75640568,415204696,687551048],p [r,d,h,e,f,b,y,j,I,c,l,g,fU,bq,fF,b7,N,cg] [4,-53289619,841459472,716223800,797391484,ck,2594396176,2613110252,bz,80,bn,bj,860172832,289785780,95216017,bk,bC,308499856],p [r,d,h,e,f,b,y,j,z,o,c,l,g,bd,fU,bq,b9,b7,dd] [2,-185732711,840709485,262895883,54013780,d9,916334020,925691058,dQ,cX,40,d0,d7,207602348,324911284,f5,249465945,cS,dQ],p [r,d,e,bU,i,b,y,bp,I,c,fy,bV,bW,br,b4,N,B,fz] [2,-46,265291599,9356680,237713191,d9,524874914,534231952,cX,40,-4791432,d0,d7,cS,308499856,dQ,935273922,296518403],p [r,d,e,f,i,b,bp,I,c,U,bV,bW,br,b4,N,B,fX,eS] [6,-138,cd,1054541260,bR,bN,cm,bZ,M,520083482,bI,bM,bP,fg,ce,696739246,692256681,548153522],p [r,d,e,f,bU,i,b,bp,I,c,U,bV,bW,br,b4,N,B,e4] [6,-138,cd,593036806,1009657976,bR,bN,cm,bZ,M,cW,bI,bM,bP,fg,ce,1619748154,692256681],p [r,d,h,e,f,i,b,bp,z,I,c,U,bc,bV,bW,br,b4,bD,gz] [6,-138,2346390297,cd,1602694782,bR,bN,cm,ce,bZ,M,cW,809874077,bI,bM,bP,fg,ce,1853917515],p [r,d,h,f,i,b,j,z,o,c,bd,b6,x,b1,D,b7,fG,w,bF] [24,-1277237440,et,er,em,eg,ef,dS,423308016,480,4010068816,eb,dk,eA,ek,dM,ew,dn,dY],p [r,d,h,bH,f,i,b,j,z,o,c,l,bd,b6,b1,D,b7,fH,bb] [12,-1343240105,1800867804,dk,1591794640,1379506122,d3,dW,cP,cU,V,cA,3648733184,-2387515560,234088802,1435648350,cs,687250515,cC],p [r,d,h,f,i,b,j,z,o,c,g,bd,b6,x,b1,D,dh,cK,w] [24,-432003646,et,er,em,eg,ef,dS,423308016,480,dY,4010068816,eb,dk,eA,ek,dM,ew,dn]]
@[reducible] def c11:List FQ.C:=[p [r,d,h,bH,f,i,b,j,z,o,c,l,g,bd,b6,b1,D,fI,fi] [12,-639733259,1800867804,dk,1591794640,1379506122,d3,dW,cP,cU,V,cA,cC,3648733184,-2387515560,234088802,1435648350,cs,687250515],p [r,d,h,f,i,b,j,z,o,c,bd,b6,x,b1,D,b2,fj,w,bF] [24,-287076820,et,er,em,eg,ef,dS,423308016,480,4010068816,eb,dk,eA,ek,dM,ew,dn,dY],p [r,d,h,bH,fv,f,b,t,z,o,c,l,bd,b6,D,co,cp,bb,cr] [20,-4310049,3064,5290155548,1779140036,275784596,dt,dm,223623688,cY,400,d1,7329695584,-5383725412,5160101724,cT,1379506327,d8,2533265672],p [r,d,h,bH,fv,f,i,b,t,z,o,c,l,bd,b6,co,cp,bb,db] [20,-4310049,5160104788,130053824,1779140036,5435886320,5160101724,dt,dm,5383725412,cY,400,d1,7329695584,-5383725412,cT,1379506327,d8,2626836052],p [r,d,h,e,q,f,i,b,j,z,o,c,l,bd,b6,co,cp,bb,e1] [12,1836199207,5202672180,447334916,977842592,634695740,2570693824,d3,dW,cP,cU,V,cA,1245614088,-1654133616,cs,565020191,cC,2626836052],p [r,d,h,e,f,b,t,z,I,c,g,x,bG,b1,b4,J,b3,w,dv] [20,-2363663454,2756892940,dU,5909911708,dt,dm,el,cY,400,d8,4715316715,1076252609,918963120,3714156516,cT,dF,d1,3545493726],p [r,d,h,e,b,t,z,I,c,g,b6,x,b1,b4,J,b3,w,cr,e2] [8,-388,2027106443,2012019160,37775774436,cQ,178406477,eY,160,3256976,2152505218,1886126686,776970565,2431127600,75640568,-480217814,171141560,924349267,1397383963],p [r,d,h,e,b,t,I,c,g,b6,b4,J,b3,w,B,cq,cr,e3,eC] [4,3440067622,3122072412,ci,cR,bT,bz,80,bj,bL,4655631616,bk,di,bn,fc,5160101724,bC,4072924460,bL],p [r,d,h,e,f,b,t,I,c,g,b6,b1,b4,J,b3,w,B,cr,eD] [4,-194,542021550,ci,227160310,cR,bT,bz,80,bj,bL,860016954,dj,bk,di,bn,fc,bC,560734910],p [r,d,e,f,b,t,I,c,g,x,bG,b4,J,b3,w,cq,cr,e4] [20,1312189026,dU,1315096108,dt,dm,cY,400,d8,4715316715,1076252609,7390008996,cT,dF,d1,1968284994,el,5513782300],p [r,d,e,f,b,t,z,I,c,g,bG,b1,b4,J,b3,w,B,db,e5] [60,-6801802006,15090143700,8880679592,283318308270,140355570,16541346900,1058270040,1200,24427320,6057947856,5513782300,11431657904,567304260,-3601633605,1283561700,56583800580,8270678820,10202698644],p [r,d,h,e,b,t,z,I,c,g,b6,b1,b4,J,b3,w,B,cF,e2] [12,37427570,1654135764,3018028740,56663661654,cm,cP,cU,V,cC,6057947856,2570693824,3684119552,cs,-720326721,cA,11316760116,dW,634695740],p [r,d,h,e,b,t,z,I,c,g,bG,b1,b4,J,b3,w,B,cF,e3] [20,1408589918,2756892940,dU,dt,dm,el,cY,400,d8,bL,918963120,7486409888,cT,dF,d1,18861266860,2112886332,1634595036],p [r,d,h,e,f,b,j,z,I,c,g,bG,b1,b4,J,b3,w,B,gA] [20,-970,1700449774,dU,126143574,94486221280,93570380,el,cY,400,d8,bL,1271110842,6077819000,cT,dF,d1,18767696480,1056443166],p [r,d,h,e,f,b,t,z,I,c,g,bG,b1,b4,J,b3,w,B,gB] [20,-970,1700449774,dU,126143574,dt,dm,3813332526,cY,400,d8,bL,1271110842,6077819000,cT,dF,d1,18861266860,1056443166],p [r,d,h,e,f,b,t,z,I,c,g,b6,x,b4,J,b3,w,cI,bD] [4,-194,1402038504,ci,1087177264,cR,bT,bC,bz,80,bj,299282044,1720033908,dj,bk,di,bn,-3107882260,850659916],p [r,d,h,e,f,b,t,z,I,c,l,g,x,bG,b1,b4,bh,bA,dv] [20,-2379948409,2756892940,dU,5909911708,dt,dm,el,cY,400,d1,d8,4715316715,1076252609,918963120,3714156516,cT,dF,3545493726],p [r,d,h,e,b,t,z,I,c,l,g,b6,b1,b4,bh,bA,B,cq,cr] [4,178471063,678317736,ci,cR,bT,424438724,bz,80,bn,bj,bL,814584892,1397292048,bk,di,fc,272592372,126939148],p [r,d,h,e,f,b,t,z,I,c,l,g,b6,b1,b4,bh,bA,B,db] [4,-3257185,542021550,ci,227160310,cR,bT,560734910,bz,80,bn,bj,bL,860016954,dj,bk,di,fc,bT],p [r,d,h,e,f,b,t,z,I,c,l,g,b6,x,b4,bh,bA,cI,bD] [4,-3257185,1402038504,ci,1087177264,cR,bT,bC,bz,80,bn,bj,299282044,1720033908,dj,bk,di,-3107882260,850659916],p [r,d,h,e,f,b,y,j,z,I,c,l,g,x,bG,b1,b4,b7,fo] [4,-92084956,551378588,ci,236517348,ck,2344948408,2363662484,bC,bz,80,bn,bj,352147722,333433646,183792624,dj,bk,f5],p [r,d,h,f,i,b,j,z,c,l,g,b6,x,b1,D,eI,eJ,b2,fp] [24,-829996115,et,er,em,eg,ef,dS,480,dn,dY,eb,dk,eA,ek,-4433376832,-423308016,dM,ew],p [r,d,h,e,f,i,b,j,z,c,g,x,b1,D,eI,eJ,b2,fq,w] [4,-33398830,1011213962,384913826,795877720,459835374,ck,cQ,bC,80,bj,397919260,210669354,80630190,-225677704,-70551336,bk,30123875,bn],p [r,d,h,e,bo,f,b,eK,z,c,l,g,b6,b1,eI,eJ,b2,dx,B] [12,-23345307,1626064650,3018028740,bT,681480930,d3,cQ,cP,V,cA,cC,6057947856,2580050862,3646691400,-211654008,cs,bR,11298046040],p [r,d,h,e,f,b,t,z,c,l,g,x,bG,eI,eJ,b2,dx,cI,bD] [4,-7781769,1102756460,ci,787895220,cR,bT,bC,80,bn,bj,1271110842,149641022,dj,-70551336,bk,f5,-1312189996,bC],p [r,d,h,f,i,b,j,z,c,l,g,b6,x,b1,D,fA,fZ,b2,fr] [24,-291380997,et,er,em,eg,ef,dS,480,dn,dY,eb,dk,eA,ek,-4292274160,eY,dM,ew],p [r,d,h,bH,f,i,b,t,z,c,b6,b1,D,fA,fZ,b2,fs,w,bF] [24,-56462616,3573664494,2507654835,3192946318,2773047801,113327323308,dW,dS,480,-4859244462,444785009,2885332257,-7654528016,eY,dM,1388536587,dn,dY],p [r,d,h,e,q,f,b,j,z,I,c,l,g,b6,x,bG,fA,b2,ft] [4,-162320075,2528741748,ci,1977363160,236517348,ck,cQ,bC,bz,80,bn,bj,-551377872,444044034,425329958,dj,bk,f5],p [r,d,h,e,f,i,b,j,z,I,c,l,g,x,bG,b1,D,fu,b2] [6,-78367864,1498746618,740039664,1217915680,671678736,bN,cm,ce,8301448,M,bI,bM,687250515,36148650,291904931,48647985,97525556,bP],p [W,d,h,e,bo,f,i,b,y,j,o,c,be,U,eQ,eR,g0,dA,cM] [4,-160914039,61279224,280519764,284742644,892264908,189217232,cl,301990896,567714972,15092764,80,319286848,114543980,23731344,939628,46514689,17249504,71185661],p [W,d,h,e,bo,f,i,b,j,bp,o,c,U,bc,eR,g2,ea,dD,cM] [12,-58236258,645471992,841559292,375297660,2659498772,567651696,bQ,779876276,17295952,45278292,V,183988516,780921168,2818884,91005531,ev,51748512,93824415],p [W,d,h,e,bo,f,i,b,j,bp,ba,c,U,bc,eQ,g4,br,bi,cM] [3,-54079599,168911459,f3,ev,649787771,dJ,cu,179882147,19410910,cO,60,38453668,217860675,cj,cE,ct,33941193,cj]]
@[reducible] def c12:List FQ.C:=[p [W,d,h,e,bo,f,i,b,y,j,o,c,l,g,be,U,bc,g6,cM] [3,-64822908,104270865,f3,155245536,eu,dJ,cu,109870278,309163335,cO,60,cj,cE,122842242,66470836,97185745,ct,38811384],p [fB,d,e,b,t,fl,I,c,g,b6,b1,b4,J,b3,w,B,cq,cr,e4] [10,1263182696,1174342490,49667844905,332155095,626540752,37731910,200,2349070,1566352480,313270576,2467386846,43123760,-236521540,59328360,4456899550,1917391694,626540752,1018552342],p [fB,d,h,e,f,b,t,z,I,c,g,b6,b1,b4,J,b3,w,B,db] [6,-9047060,35913897,d6,958695847,f9,cy,cy,bB,M,bs,939811488,379701515,dr,bt,dG,bv,2674139730,cy],p [fB,d,e,q,f,b,t,z,I,c,l,g,bG,b1,b4,bh,bA,B,db] [30,-59329720,3523027470,290336259,4323573491,149003534715,996465285,1466371029,113195730,600,177985080,7047210,939811488,ff,3567377150,129371280,-709564620,13080362391,1466371029]]
@[reducible] def c13:List FQ.C:=[p [r,d,h,e,f,i,b,y,bp,z,o,c,bd,U,bc,dy,e6,fV,dA,eG] [6,-129945480,492472782,cd,575844075,bR,bN,1026850707,1054921821,ce,bZ,M,622807044,565020191,258496205,bI,bM,75967800,bP,206766702],p [r,d,e,q,f,i,b,y,j,o,c,bd,U,dy,e6,fV,dA,N,eH] [6,-239172201,cd,317401295,ej,bR,bN,1274275745,1302346859,bZ,M,eU,cW,bI,bM,388065643,bP,ce,518864545],p [r,d,h,e,f,bU,i,b,bp,z,o,c,bd,U,bc,dy,e6,fW,dD,eG] [6,-451090662,1519323489,cd,575844075,1026850707,bR,bN,cm,ce,bZ,M,622807044,565020191,258496205,bI,bM,75967800,bP,206766702],p [r,d,h,e,q,f,i,b,j,o,c,bd,U,e6,fW,ea,dD,N,eH] [6,-376575710,1274275745,cd,1591677040,ej,bR,bN,cm,bZ,M,eU,cW,bM,516421813,bI,bP,ce,518864545],p [r,d,h,e,f,bU,i,b,bp,z,I,c,U,bc,bF,dy,br,b4,N,eG] [6,-375297720,1205681361,cd,889486203,713208579,bR,bN,cm,dn,bZ,M,460472815,467590957,bM,bI,bP,-101349792,313642128,bI],p [r,d,h,e,q,f,i,b,j,o,c,bd,U,dy,e6,gv,br,N,eH] [6,-257266879,1274275745,cd,1591677040,ej,bR,bN,cm,bZ,M,eU,cW,bI,bM,388065643,bP,ce,518864545],p [r,d,h,e,bo,f,i,b,j,z,o,c,l,g,bd,U,bc,fY,N,eG] [6,-26770740,478437225,cd,461327841,ej,bR,bN,cm,219437271,bZ,M,bI,bM,330203652,516252959,341995112,bP,607629537,170191278],p [r,d,h,e,f,i,b,y,j,I,c,U,bc,bF,dy,fS,fY,N,eH] [6,-130563264,123232899,cd,ej,bR,bN,710408652,738479766,bZ,M,cW,440634194,bM,bI,268690224,bP,ce,298547448]]
end _F861_0
private theorem _k0:FQ.allOk 2 _F861_0.c0=true:=by decide +kernel
private theorem _k1:FQ.allOk 5 _F861_0.c1=true:=by decide +kernel
private theorem _k2:FQ.allOk 7 _F861_0.c2=true:=by decide +kernel
private theorem _k3:FQ.allOk 8 _F861_0.c3=true:=by decide +kernel
private theorem _k4:FQ.allOk 14 _F861_0.c4=true:=by decide +kernel
private theorem _k5:FQ.allOk 15 _F861_0.c5=true:=by decide +kernel
private theorem _k6:FQ.allOk 16 _F861_0.c6=true:=by decide +kernel
private theorem _k7:FQ.allOk 17 _F861_0.c7=true:=by decide +kernel
private theorem _k8:FQ.allOk 17 _F861_0.c8=true:=by decide +kernel
private theorem _k9:FQ.allOk 17 _F861_0.c9=true:=by decide +kernel
private theorem _k10:FQ.allOk 18 _F861_0.c10=true:=by decide +kernel
private theorem _k11:FQ.allOk 18 _F861_0.c11=true:=by decide +kernel
private theorem _k12:FQ.allOk 18 _F861_0.c12=true:=by decide +kernel
private theorem _k13:FQ.allOk 19 _F861_0.c13=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem siteG64x0x60:Rules53 .g 64 ⟨246214661,109817879,-415363707,89907591,117774312,-74978513,-58835977,0,4202724,0,0,5000000000,-58425858,20,5303352,39673,4121495⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.q.he.1
  have D:=h.q.hv.2
  have F:=h.oddLimit
  have I:=h.q.hr
  have J:=h.q.hc
  have K:=h.q.hL
  have M:=h.q.hX
  have N:=h.bi
  have Q:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩
  ·exact FQ.g14 _k4 0 N I B h.so A un J Q ezr erz kz l x y
  ·exact FQ.g15 _k5 0 lev N D I B A un J Q K M ezr erz t y
  ·exact FQ.g17 _k7 0 lev N D I B A yn J Q K M ezr erz t y F
  ·exact FQ.g17 _k7 1 lev N D I B A yn J Q K M ezr erz t y F
  ·exact FQ.g15 _k5 1 lev N D I A J Q K M ez ezr kz kwz t y
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hL
  have F:=h.q.hv.2
  have I:=h.q.hX
  have J:=h.bi
  have K:=h.so
  have M:=h.cz
  have N:=h.q.hi
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change Far45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩|⟨t,j,y⟩|⟨t,j,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·exact FQ.g16 _k6 0 lev J F h.q.hK B K A un uv h.q.hc M D I hg y s0
   ·exact FQ.g17 _k7 2 lev J F h.q.ha B K A un uv ue h.q.hc M D I hg y s0
  ·rcases h.far1 hg fx t with x|x
   ·rcases hf with s0|s0
    ·exact FQ.g18 _k10 0 lev J F K A un uv yn cm M D her t y x h.oddLimit s0
    ·exact FQ.g17 _k7 3 lev N J F h.q.ha B K A uv h.q.hc M D hg t y x s0
   ·exact FQ.g16 _k6 1 lev N J B K A un uv cm M D I gr t y x
  ·rcases (show (4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
   ·have y2: -9*H≤yT:=by exact FQ.g5 _k1 0 z2 y
    exact FQ.g16 _k6 2 lev N J B K A un uv cm M I ef gr her y2 l
   ·exact FQ.g16 _k6 3 lev N J B K A un uv cm M D I gr her z3 y
  ·exact FQ.g16 _k6 4 lev J B K A un uv ue cm M D I ef gr her y
  ·exact FQ.g16 _k6 5 lev N J F K A uv cm M D I ef gr her t y
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hv.2
  have F:=h.bi
  have I:=h.so
  have J:=h.cz
  have K:=h.q.hc
  have N:=h.q.hi
  have Q:=h.q.ha
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=N;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0
    ·exact FQ.g18 _k10 1 lev F D Q B I A uv K J hg hs rv lmu xmu t y s0
    ·exact FQ.g17 _k7 4 lev F D B I A un uv K J hg hs lmu xmu t y s0
   ·rcases nu with s0|s0
    ·exact FQ.g18 _k10 2 lev F D Q B re I A uv K J hs rv xmu t l y s0
    ·exact FQ.g17 _k7 5 lev F D B I A uv K J hg hs rv xmu t l y s0
   ·rcases nu with s0|s0
    ·exact FQ.g18 _k10 3 lev F D Q B re I A uv cm J hs rv lmu x y g s0
    ·exact FQ.g17 _k7 6 lev F D B I A uv cm J hs rv lmu xmu t y g s0
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·exact FQ.g16 _k6 6 lev F re I A ut ue cm J hs rv l x y g s0
    ·have s06:1≤e:=by have:=N;omega
     have s07:=hv s0
     rcases splitGap53 h.q.hp (by decide) (0) with s1|s1
     ·exact _P fun z=>FQ.f2 _k0 0 B s07 s1
     ·exact FQ.g16 _k6 7 lev N F I A un uv cm J hs rv l x y g s1
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·exact FQ.g18 _k10 4 lev F D Q B I A uv K J h.q.hL h.q.hX hg hs rv y h.limit s0
   ·exact FQ.g17 _k7 7 lev F D B re I A uv K J hs rv hX lmu g y s0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.hv.2
  have D:=h.q.he.2
  have F:=h.q.hX
  have I:=h.cz
  have J:=h.bi
  have K:=h.q.hL
  have M:=h.q.hi
  have N:=h.vCases
  have Q:=h.q.hc
  have R:=h.so
  have S:=h.q.hp
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high
  have hw:r+1≤w:=high.hw
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g|⟨g,cg⟩|⟨g,cg⟩|⟨g,cg⟩
  ·specialize one g
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y⟩|⟨t,y⟩|⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y,_⟩|⟨t,y⟩
   ·exact FQ.g17 _k7 8 lev B D R A uv Q I hg high.eq hw high.w2 la y t l x
   ·exact FQ.g17 _k7 9 lev h.b0 B D R A uv Q I K hg high.eq hw la y t x
   ·exact FQ.g17 _k7 10 lev B D R A uv Q I F hg high.eq hw high.w2 la y t l
   ·exact FQ.g17 _k7 11 lev M B D R A uv Q I K F hg high.eq high.w2 la y t
   ·exact FQ.g17 _k7 12 lev B D R A un uv Q I hg high.eq high.w2 la y t l x
   ·rcases splitGap53 S (by decide) (22) with s0|s0
    ·rcases N with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·exact FQ.g17 _k7 13 lev B D R A ut Q I K hg high.eq lm la y t x s1
     ·have s16:1≤e:=by have:=M;omega
      exact _P fun z=>FQ.f7 _k2 0 lev D hg high.eq t s0 s11 s13
    ·rcases N with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·exact FQ.g17 _k7 14 lev J R A uv Q I K ie high.eq high.w2 la y t x s0 s1
     ·have s16:1≤e:=by have:=M;omega
      exact FQ.g17 _k7 15 lev M J A un uv cm I K ie high.eq g y t x s0 s11
   ·rcases N with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases splitGap53 S (by decide) (20) with s1|s1
     ·exact FQ.g17 _k7 16 lev J B h.q.ha D A ut cm I F high.w5 lm g y t l s1
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
      ·rcases step53 e 0 with s3|s3
       ·exact FQ.g17 _k7 17 lev J A ut cm I F ie high.eq high.w2 lm g y t l s0 s3
       ·rcases step53 i 0 with s4|s4
        ·rcases step53 a (0) with s5|s5
         ·exact FQ.g17 _k7 18 lev J A ut cm I F high.eq lm g y t l s0 s1 s3 s5
         ·exact FQ.g17 _k7 19 lev J D A ut cm I F high.eq lm g y t l s0 s4 s5
        ·exact FQ.g18 _k10 5 lev J A ut ay cm I F ie high.eq g y t l s0 s1 s2 s4
      ·rcases splitGap53 S (by decide) (21) with s3|s3
       ·exact FQ.g18 _k10 6 lev J B D A ut ya cm I F high.w5 lm g y t l s2 s3
       ·exact FQ.g16 _k6 8 lev J A ut cm I F ie high.w2 high.w5 g y t l s0 s3
    ·have s06:1≤e:=by have:=M;omega
     rcases splitGap53 S (by decide) (21) with s1|s1
     ·exact _P fun z=>FQ.f8 _k3 0 lev B D high.eq high.w2 g s0 s01 s1
     ·exact FQ.g17 _k7 20 lev M J A ut uv cm I F high.eq high.w2 g y t l s01 s1
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases N with s0|⟨s0,s01,s02,s03,s04,s05⟩
     ·rcases splitGap53 S (by decide) (20) with s1|s1
      ·exact FQ.g17 _k7 21 lev J B h.q.ha D A ut cm I K F high.w5 lm g y7 eq7 s1
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
       ·exact FQ.g18 _k10 7 lev J A ut ay cm I K F ie high.eq lm g y7 eq7 s0 s1 s2
       ·exact FQ.g18 _k10 8 lev J B D A ut ya cm I K F high.eq lm g y7 eq7 s0 s2
     ·have s06:1≤e:=by have:=M;omega
      rcases splitGap53 S (by decide) (21) with s1|s1
      ·exact _P fun z=>FQ.f8 _k3 0 lev B D high.eq high.w2 g s0 s01 s1
      ·exact FQ.g17 _k7 22 lev J D A ut cm I K F high.eq high.w2 high.w5 g y7 eq7 s01 s1
    ·exact FQ.g16 _k6 9 lev J B D A un uv cm I K F high.w2 high.w5 g y ge8
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·exact FQ.g17 _k7 23 lev J B D R A uv I K F high.eq high.w2 la g cg y s0
   ·exact FQ.g17 _k7 24 lev J B D R A uv I F high.eq high.w2 la g cg y s0 s02
   ·rcases N with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·exact FQ.g17 _k7 25 lev J B D A ut I K F high.eq high.w2 lm g cg y s0 s1
    ·have s16:1≤e:=by have:=M;omega
     exact FQ.g17 _k7 26 lev J B D A ut I K F high.eq high.w2 g cg y s0 s1 s11
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·exact FQ.g17 _k7 27 lev M B D R A uv I K F high.eq high.w2 la g cg y s0
   ·rcases N with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·exact FQ.g17 _k7 28 lev J B D A ut I high.eq lm la g cg y s0 s02 s03 s1
    ·have s16:1≤e:=by have:=M;omega
     exact FQ.g17 _k7 29 lev J B D A ut cm I high.eq high.w2 g y s0 s02 s03 s1 s11
   ·exact FQ.g17 _k7 30 lev J B D R A ut cm I K F high.w2 lm la g y s0
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g17 _k7 31 lev J B D R A uv I K F high.eq high.w2 lm la g cg y
theorem siteG64x1x60:Rules53 .g 64 ⟨1032020498,780518103,-943063343,240108907,545087536,-271794316,-264720081,-137844468,17637834,0,0,5000000000,-171887762,20,21392695,407122,9455071⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.hc
  have F:=h.q.he.1
  have I:=h.q.hL
  have J:=h.q.hX
  have K:=h.bi
  have M:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩
  ·exact FQ.g16 _k6 10 K re h.so A D M ezr erz kz kwz t l x y B
  ·exact FQ.g17 _k8 0 lev K h.q.hv.1 h.q.hr F A ut D M I J erz az ar t y B
  ·exact FQ.g17 _k8 1 lev K h.q.hr F h.so A ur D M I J erz az ar t y B
  ·exact FQ.g17 _k8 2 lev K h.q.hr F h.so A ur D M I J erz az ar t y B
  ·exact FQ.g17 _k8 3 lev K h.q.he.2 h.so A ue D M I J ez kz kwz t y B
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.he.2
  have F:=h.q.hv.2
  have I:=h.q.hL
  have J:=h.q.hX
  have K:=h.q.hc
  have M:=h.q.hi
  have N:=h.bi
  have Q:=h.cz
  have R:=h.so
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change Far45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩|⟨t,j,y⟩|⟨t,j,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (-9) with s1|s1
    ·exact FQ.g18 _k10 9 lev N F h.q.hK D R A un uv K Q I J y B s0 s1
    ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·exact FQ.g18 _k10 10 lev N F h.q.hK D R A uk K Q I J hg y B s0 s2
     ·have s26:1≤e:=by have:=M;omega
      exact FQ.g18 _k10 11 lev M N F R A uv ya cm Q I J her y B s0 s1 s21
   ·exact FQ.g18 _k10 12 lev M N D R A un uv ya cm Q I J ef her y B s0
  ·rcases h.far1 hg fx t with x|x
   ·rcases hf with s0|s0
    ·exact FQ.g18 _k10 13 lev N D R A un uv K Q I hg her t y x B s0
    ·exact FQ.g18 _k10 14 lev M N F R A uv ya K Q I ef her t y x B s0
   ·rcases hf with s0|s0
    ·exact FQ.g18 _k10 15 lev N D A un uv K Q I J ef her t y x B s0
    ·exact FQ.g18 _k10 16 lev M N F R A uv ya K Q I J ef her t y B s0
  ·rcases (show (4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
   ·have y2: -9*H≤yT:=by exact FQ.g5 _k1 0 z2 y
    rcases hf with s0|s0
    ·exact FQ.g18 _k10 17 lev N F D R A un uv K Q J hg z2 y2 l B s0
    ·exact FQ.g18 _k10 18 lev M N F R A uv ya cm Q J ef her z2 y2 l B s0
   ·rcases hf with s0|s0
    ·exact FQ.g18 _k10 19 lev N D R A un uv K Q I J hg her z3 y B s0
    ·exact FQ.g18 _k10 20 lev M N F D R A uv ya K Q I J ef her y B s0
  ·rcases hf with s0|s0
   ·exact FQ.g18 _k10 21 lev N F D A un uv K Q I J hg ef j y B s0
   ·exact FQ.g18 _k10 22 lev M N F A uv ya K Q I J ie ef her j y B s0
  ·rcases hf with s0|s0
   ·exact FQ.g18 _k10 23 lev M N D A un uv cm Q I J hw ef t y B s0
   ·exact FQ.g18 _k10 24 lev M N D A un uv ya K Q I J hg hw ef her y s0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.he.2
  have F:=h.q.hi
  have I:=h.bi
  have J:=h.so
  have K:=h.cz
  have N:=h.q.hc
  have Q:=h.q.hv.2
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=F;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0
    ·exact FQ.g19 _k13 0 lev F I D J A un ue ya N K hg hs rv lmu xmu t y s0
    ·exact FQ.g19 _k13 1 lev I Q D J A un uv N K hg hs lmu xmu t y B s0
   ·rcases nu with s0|s0
    ·exact FQ.g19 _k13 2 lev F I D re J A ue ya N K hg hs rv lmu xmu t y s0
    ·exact FQ.g19 _k13 3 lev F I Q D J A uv N K hg hs xmu t l y B s0
   ·rcases nu with s0|s0
    ·exact FQ.g19 _k13 4 lev F I D re J A ue ya cm K hs rv hX lmu y g B s0
    ·exact FQ.g19 _k13 5 lev F I Q D J A uv N K hg hs lmu xmu t y B s0
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases step53 w (0) with s1|s1
     ·exact FQ.g18 _k10 25 lev I re J A un ue cm K hk l x y g B s0 s1
     ·rcases step53 i 0 with s2|s2
      ·rcases splitGap53 h.q.hp (by decide) (0) with s3|s3
       ·exact _P fun z=>FQ.f5 _k1 1 h.q.hv.1 D hs s1 s2 s3
       ·exact FQ.g18 _k10 26 lev I D J A ue cm K hs l x y g B s0 s1 s3
      ·exact FQ.g18 _k10 27 lev I D re J A ue cm K hs l x y g B s0 s2
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     exact FQ.g18 _k10 28 lev F I D J A ue ya cm K hs rv l x y g s01 s07
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·exact FQ.g19 _k13 6 lev F I h.q.ha D J A uv ya N K h.q.hL h.q.hX hg hs rv y B s0
   ·exact FQ.g19 _k13 7 lev F I D J A un uv cm K hs rv hX lmu g y B s0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.q.hX
  have I:=h.cz
  have J:=h.q.hL
  have K:=h.bi
  have M:=h.q.hc
  have N:=h.so
  have Q:=h.vCases
  have R:=h.q.hp
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high
  have hw:r+1≤w:=high.hw
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g|⟨g,cg⟩|⟨g,cg⟩|⟨g,cg⟩
  ·specialize one g
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y⟩|⟨t,y⟩|⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y,_⟩|⟨t,y⟩
   ·exact FQ.g18 _k10 29 lev D B N A uv ya M I hg high.eq high.w2 lm la y t l x
   ·exact FQ.g18 _k10 30 lev D h.b0 B N A uv ya M I J hg high.eq lm la y t x
   ·exact FQ.g18 _k10 31 lev D B N A uv ya M I F hg high.eq high.w2 lm la y t l
   ·exact FQ.g18 _k11 0 lev D h.b0 B N A uv ya M I J F hg high.eq lm la y t
   ·exact FQ.g18 _k11 1 lev D B N A uv ya M I hg high.eq high.w2 lm la y t l x
   ·rcases splitGap53 R (by decide) (22) with s0|s0
    ·rcases Q with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
      ·exact FQ.g18 _k11 2 lev D h.b0 h.q.hv.1 B A ut ya M I J hg high.eq la y t x s2
      ·exact FQ.g18 _k11 3 lev D h.b0 h.q.hv.1 B N A ut ya M I J hg high.eq y t x s2
     ·have s16:1≤e:=by have:=D;omega
      exact _P fun z=>FQ.f7 _k2 0 lev B hg high.eq t s0 s11 s13
    ·exact FQ.g18 _k11 4 lev D K h.q.hv.2 B N A uv ya M I J hg high.eq y t x s0
   ·rcases Q with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases splitGap53 R (by decide) (20) with s1|s1
     ·exact FQ.g18 _k11 5 lev D K B A ut ya cm I F high.w2 high.w5 lm g y t l s1
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
      ·rcases step53 e 0 with s3|s3
       ·exact FQ.g18 _k11 6 lev D K A ut ya cm I F high.eq high.w2 lm g y t l s2 s3
       ·rcases step53 i 0 with s4|s4
        ·rcases step53 a (0) with s5|s5
         ·exact FQ.g18 _k11 7 lev D K A ut cm I F high.eq g y t l s0 s1 s2 s3 s5
         ·exact FQ.g18 _k11 8 lev D K B A ut cm I F high.eq lm g y t l s0 s2 s5
        ·exact FQ.g18 _k11 9 lev K B A ut cm I F high.w2 high.w5 g y t l s1 s2 s4
      ·rcases splitGap53 R (by decide) (21) with s3|s3
       ·exact FQ.g18 _k11 10 lev K B A ut ya cm I F high.w5 lm g y t l s0 s2 s3
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with s4|s4
        ·rcases step53 a (4) with s5|s5
         ·rcases step53 e 0 with s6|s6
          ·exact FQ.g18 _k11 11 lev D K A ut ya cm I F high.eq lm g y t l s0 s3 s6
          ·exact FQ.g18 _k11 12 lev D K A ut ya cm I F high.w5 lm g y t l s0 s3 s6
         ·exact FQ.g18 _k11 13 lev D K B A uv ya cm I F high.w5 lm g y t l s0 s5
        ·exact FQ.g18 _k11 14 lev D K B A ut ya cm I F high.w5 lm g y t l s0 s4
    ·have s06:1≤e:=by have:=D;omega
     exact FQ.g18 _k11 15 lev D K B A ut ya cm I F high.eq high.w2 g y t l s0 s01
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases Q with s0|⟨s0,s01,s02,s03,s04,s05⟩
     ·rcases splitGap53 R (by decide) (20) with s1|s1
      ·exact FQ.g18 _k11 16 lev D K B A ut ya cm I J F high.w2 high.w5 lm g y7 eq7 s1
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
       ·exact FQ.g18 _k11 17 lev D K A ut ya cm I J F high.eq lm g y7 eq7 s0 s1 s2
       ·exact FQ.g18 _k11 18 lev D K B A ut ya cm I J F high.eq lm g y7 eq7 s0 s2
     ·have s06:1≤e:=by have:=D;omega
      exact FQ.g18 _k11 19 lev D K B A ut ya cm I J F high.eq high.w2 g y7 eq7 s0 s01
    ·exact FQ.g18 _k11 20 lev D K B A un uv ya cm I J F high.w2 high.w5 lm g y ge8
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·exact FQ.g18 _k11 21 lev D B N A uv ya I J F high.eq high.w2 lm la g cg y s0
   ·exact FQ.g18 _k11 22 lev D K B N A uv ya I F high.w2 lm la g cg y s0 s02
   ·rcases Q with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·exact FQ.g18 _k11 23 lev D K h.q.ha B A av ya I J F high.eq lm g cg y s0 s1
    ·have s16:1≤e:=by have:=D;omega
     exact FQ.g18 _k11 24 lev D K B A ut ya I J F high.w2 high.w5 g cg y s0 s1 s11
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·exact FQ.g18 _k11 25 lev D B N A uv ya I J F high.eq high.w2 lm la g cg y s0
   ·exact FQ.g18 _k11 26 lev D h.b0 B N A ut ya I high.eq lm la g cg y s0 s02 s03
   ·exact FQ.g18 _k11 27 lev D K h.q.hv.2 B A uv ya cm I J F high.eq high.w2 high.w5 g y s0
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g18 _k11 28 lev D K B N A uv ya cm I J F high.w2 high.w5 lm la cg y
theorem siteG64x2x60:Rules53 .g 64 ⟨313270656,195836407,-445689955,94608616,128457651,-223066227,-62026632,0,3773191,0,0,5000000000,-62549610,20,5932836,234907,4312376⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.q.hi
  have D:=h.q.hc
  have F:=h.q.hL
  have I:=h.q.hX
  have J:=h.bi
  have K:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩
  ·exact FQ.g14 _k4 1 B J A un ue D K ezr erz kwz t l x y
  ·exact FQ.g17 _k8 4 B J A un ue yn D K F I ezr erz t y h.oddLimit
  ·exact FQ.g15 _k5 2 lev B J A un D K F I ez ezr erz kwz t y
  ·exact FQ.g15 _k5 3 lev B J A un D K F I ez ezr erz kwz t y
  ·exact FQ.g15 _k5 4 lev B J h.q.he.2 A D K F I ez ezr kz kwz t y
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hL
  have F:=h.q.hi
  have I:=h.q.hX
  have J:=h.bi
  have K:=h.so
  have M:=h.cz
  have N:=h.q.hv.2
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change Far45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩|⟨t,j,y⟩|⟨t,j,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·exact FQ.g16 _k6 11 lev J N h.q.hK B K A un uv h.q.hc M D I hg y s0
   ·exact FQ.g17 _k8 5 lev F J h.q.ha B K A un uv h.q.hc M D I hg her y s0
  ·rcases h.far1 hg fx t with x|x
   ·rcases hf with s0|s0
    ·exact FQ.g16 _k6 12 lev F J B K A un uv cm M D ef her y x s0
    ·exact FQ.g17 _k8 6 lev F J N h.q.ha B K A uv h.q.hc M D hg t y x s0
   ·exact FQ.g16 _k6 13 lev F J B K A un uv cm M D I gr t y x
  ·rcases (show (4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
   ·have y2: -9*H≤yT:=by exact FQ.g5 _k1 0 z2 y
    exact FQ.g16 _k6 14 lev F J B K A un uv cm M I ef gr her y2 l
   ·exact FQ.g16 _k6 15 lev F J B K A un uv cm M D I gr her z3 y
  ·exact FQ.g16 _k6 16 lev F J B K A un uv cm M D I ef gr her y
  ·exact FQ.g16 _k6 17 lev F J N B A uv cm M D I ef gr her t y
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.bi
  have I:=h.so
  have J:=h.cz
  have K:=h.q.hc
  have N:=h.q.hv.2
  have Q:=h.q.ha
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=D;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0
    ·exact FQ.g18 _k11 29 lev D F Q B I A un uv K J hg hs lmu xmu t y s0
    ·exact FQ.g17 _k8 7 lev F B I A un uv K J hg hs rv lmu xmu t y s0
   ·rcases nu with s0|s0
    ·exact FQ.g18 _k11 30 lev D F Q B I A uv ue K J hs rv xmu t l y s0
    ·exact FQ.g17 _k8 8 lev D F N B I A uv K J hg hs xmu t l y s0
   ·rcases nu with s0|s0
    ·exact FQ.g18 _k11 31 lev D F Q B I A uv ue cm J hs rv lmu x y g s0
    ·exact FQ.g17 _k8 9 lev D F B I A uv K J hg hs rv lmu xmu t y s0
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases step53 w (0) with s1|s1
     ·exact FQ.g16 _k6 18 lev F re I A un ue cm J hk l x y g s0 s1
     ·rcases step53 i 0 with s2|s2
      ·rcases splitGap53 h.q.hp (by decide) (0) with s3|s3
       ·exact _P fun z=>FQ.f5 _k1 1 h.q.hv.1 B hs s1 s2 s3
       ·exact FQ.g16 _k6 19 lev D F B I A ue cm J hs l x y g s0 s3
      ·exact FQ.g16 _k6 20 lev F B re I A ut cm J hs l x y g s0 s2
    ·have s06:1≤e:=by have:=D;omega
     have s07:=hv s0
     rcases splitGap53 h.q.hp (by decide) (0) with s1|s1
     ·exact _P fun z=>FQ.f2 _k0 0 B s07 s1
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
      ·rcases step53 w (0) with s3|s3
       ·exact FQ.g16 _k6 21 lev D F N I A uv cm J hk l x y g s1 s3
       ·exact FQ.g16 _k6 22 lev F N B I A ut cm J hs l x y g s03 s3
      ·exact _P fun z=>FQ.f2 _k0 1 ya s01 s2
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·exact FQ.g18 _k12 0 lev D F Q B I A un uv K J h.q.hL h.q.hX hg hs rv y s0
   ·exact FQ.g17 _k8 10 lev D F B I A un uv cm J hs rv hX lmu g y s0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.q.hX
  have I:=h.cz
  have J:=h.q.hL
  have K:=h.bi
  have M:=h.q.hv.2
  have N:=h.so
  have Q:=h.q.hc
  have R:=h.vCases
  have S:=h.q.hp
  have U:=h.b0
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high
  have hw:r+1≤w:=high.hw
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g|⟨g,cg⟩|⟨g,cg⟩|⟨g,cg⟩
  ·specialize one g
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y⟩|⟨t,y⟩|⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y,_⟩|⟨t,y⟩
   ·exact FQ.g17 _k8 11 lev U B N A uv Q I hg high.eq hw high.w2 la y t l x
   ·exact FQ.g17 _k8 12 lev U M B N A uv Q I J hg high.eq hw la y t x
   ·exact FQ.g17 _k8 13 lev U M B N A uv Q I F hg high.eq hw la y t l
   ·exact FQ.g17 _k8 14 lev D U M B N A uv Q I J F hg high.eq la y t
   ·exact FQ.g17 _k8 15 lev D U B N A un uv Q I hg high.eq la y t l x
   ·rcases splitGap53 S (by decide) (22) with s0|s0
    ·rcases R with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·exact FQ.g17 _k8 16 lev D U B A ut Q I J hg high.eq la y t x s0 s1
     ·have s16:1≤e:=by have:=D;omega
      exact _P fun z=>FQ.f7 _k2 0 lev B hg high.eq t s0 s11 s13
    ·rcases R with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·exact FQ.g17 _k8 17 lev D K B N A uv Q I J high.eq la y t x s0 s1
     ·have s16:1≤e:=by have:=D;omega
      exact FQ.g17 _k8 18 lev D K A un uv cm I J high.eq la g y t x s0 s11
   ·rcases R with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases splitGap53 S (by decide) (20) with s1|s1
     ·exact FQ.g17 _k8 19 lev D K B A av cm I F high.w2 high.w5 lm g y t l s1
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
      ·rcases step53 e 0 with s3|s3
       ·exact FQ.g16 _k6 23 lev D K A uv cm I F high.w2 high.w5 g y t l s0 s3
       ·rcases step53 i 0 with s4|s4
        ·rcases step53 a (0) with s5|s5
         ·exact FQ.g17 _k8 20 lev D K A ut cm I F high.eq g y t l s0 s1 s3 s5
         ·rcases splitGap53 S (by decide) (21) with s6|s6
          ·exact FQ.g17 _k8 21 lev K B A ut cm I F high.eq lm y t l s0 s4 s5 s6
          ·exact FQ.g16 _k6 24 lev D K B A ut cm I F high.w5 g y t l s0 s6
        ·exact FQ.g18 _k12 1 lev K A ut ay cm I F high.eq lm g y t l s0 s1 s2 s4
      ·exact FQ.g18 _k12 2 lev D K B A ut ya cm I F high.eq lm g y t l s0 s2
    ·have s06:1≤e:=by have:=D;omega
     rcases splitGap53 S (by decide) (21) with s1|s1
     ·exact FQ.g16 _k6 25 lev D K B A ut cm I F high.w2 g y t l s0 s1
     ·exact FQ.g17 _k8 22 lev D K A un uv cm I F high.eq high.w2 g y t l s01 s1
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases R with s0|⟨s0,s01,s02,s03,s04,s05⟩
     ·rcases splitGap53 S (by decide) (20) with s1|s1
      ·exact FQ.g17 _k8 23 lev D K B A av cm I J F high.w2 high.w5 lm g y7 eq7 s1
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
       ·rcases step53 a (0) with s3|s3
        ·rcases step53 e 0 with s4|s4
         ·exact FQ.g16 _k6 26 lev D K A uv cm I J F high.w2 high.w5 g y7 eq7 s0 s4
         ·exact FQ.g17 _k8 24 lev D K A ut cm I J F high.eq g y7 eq7 s0 s1 s3 s4
        ·exact FQ.g17 _k8 25 lev D K B A ut cm I J F high.eq lm g y7 eq7 s0 s3
       ·exact FQ.g18 _k12 3 lev K M B A ut ya cm I J F high.w5 lm g y7 eq7 s0 s2
     ·have s06:1≤e:=by have:=D;omega
      rcases splitGap53 S (by decide) (21) with s1|s1
      ·exact FQ.g16 _k6 27 lev D K B A ut cm I J F high.w2 g y7 eq7 s0 s1
      ·exact FQ.g17 _k8 26 lev D K M A uv cm I J F high.eq high.w2 g y7 eq7 s01 s1
    ·exact FQ.g16 _k6 28 lev D K B A un uv cm I J F high.w2 high.w5 g y ge8
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·exact FQ.g17 _k8 27 lev D M B N A uv I J F high.eq high.w2 la g cg y s0
   ·exact FQ.g17 _k8 28 lev D M B N A uv I F high.eq high.w2 la g cg y s0 s02
   ·rcases R with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·exact FQ.g17 _k8 29 lev K h.q.ha B A av I J F high.eq high.w5 lm g cg y s0 s1
    ·have s16:1≤e:=by have:=D;omega
     exact FQ.g17 _k8 30 lev D K B A ut I J F high.eq high.w2 g cg y s0 s1 s11
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·exact FQ.g17 _k8 31 lev D M B N A uv I J F high.eq high.w2 la g cg y s0
   ·exact FQ.g17 _k9 0 lev D K B N A uv I high.eq high.w2 lm la g cg y s02 s03
   ·exact FQ.g17 _k9 1 lev D K B N A uv cm I J F high.eq high.w2 lm g y s0
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g17 _k9 2 lev D K B N A uv I J F high.eq high.w2 lm la g cg y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 36000000
set_option maxRecDepth 6600
variable {x:ℕ→ℚ} {z back:ℚ}
theorem caseG64x60 (gate:StableGuard63 x z) (b:Plain53 x z) (ri:wall1RowI x) (le:lossE x)
  (w:Witness53 .g 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have sharedQuote7 := prices ⟨10000450,350,-9408920,3667621,4108979,-2694100,-2220490,0,128771,50,0,5000000000,-2114282,20,167500,14751,156964⟩
  have sharedQuote8 := prices ⟨394091392,394091392,-1108566400,235663364,318619836,-554283200,-158428028,0,16848554,559966848,0,0,-158492760,0,14818353,0,11024372⟩
  have prG64new8792:=prices ⟨11400971,2506679,-30632811,6922424,8394582,-15316406,-4478297,0,391555,17865810,0,5000000000,-4189957,20,347967,0,310904⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact certG64new8792⟩
  have prG64new8732:=prices ⟨8757433,15626886,-24569925,5229199,7056364,-12284962,-3527985,0,412951,14078670,0,5000000000,-3516629,20,328781,0,244617⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact certG64new8732⟩
  have mark0:=prices ⟨31351801,15676026,-24569925,5207325,7078238,-4487915,-3465380,0,266636,50,0,5000000000,-3502015,20,327461,0,243580⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stG64high0x64⟩
  have mark1:=prices ⟨35266273,2633261,-30632811,6883357,8433648,-5457365,-4396366,0,270375,50,0,5000000000,-4176762,20,348011,0,309419⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stG64range0x64⟩
  have mn:=band.mn
  norm_num at mn
  have p0:=prices ⟨246214661,109817879,-415363707,89907591,117774312,-74978513,-58835977,0,4202724,0,0,5000000000,-58425858,20,5303352,39673,4121495⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG64x0x60⟩
  have p1:=prices ⟨1032020498,780518103,-943063343,240108907,545087536,-271794316,-264720081,-137844468,17637834,0,0,5000000000,-171887762,20,21392695,407122,9455071⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG64x1x60⟩
  have p2:=prices ⟨313270656,195836407,-445689955,94608616,128457651,-223066227,-62026632,0,3773191,0,0,5000000000,-62549610,20,5932836,234907,4312376⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG64x2x60⟩
  simp only[Fee53] at fee
  rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  · rw[max_eq_left cut] at fee
    have G64lowi0b068:=sharedQuote7 ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact priceG64lowi0b0x68⟩
    constructor
    · exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,joint,cr,xr,sr,back] 24 0x2e3bf8217a2331200ebfb594b6af [_l,_d,_g,_e,_h,_o,_s,_p,_n,_k,_j,_q,_B,_b,_r,_v,_X,_Y,_m,_c] [0x9aa4b2ba02fda68ce93c9054c,0x3cb62e6c4e586da5eda6c,0x549ee4fce38c368e058851,0x601c93b386f5014d00f6ec,0x774648a72f55cc7d19888,0x601c93b386f5014d00f6ec,-0xee8c914e5eab98fa33110,0x18895ea8ec962d1caa3989,0x1dd19229cbd5731f46622,0x72ba2d5064ef2f8cc4bc,0x319b05aa419d2a04b1ad8,0x1dc843f1d2da492c17b63,0x35f699da915cea32591c,0x242d1154a7b32ebc13380,0x134c3d746b83a19a809c16,0x2a8679a50d5e58,0x3bc59cb04977831d8,0x2e8a494fb3e3734,0x23a58adbcdd6910ca9b1c24,-0xee8c914e5eab98fa33110,0x6999df2e254e113a7a7eac] rfl (by decide +kernel) ⟨b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,gate.short41b,band.cap,band.cc,band.xx,fee,mn,p2,G64lowi0b068,prG64new8792,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · rcases band.layer64 rfl with next69|next69|next69
      · exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,joint,cr,sr,back,xr] 24 0x1c1313586b5800f51a0bd [_f,_i,_d,_g,_e,_h,_o,_p,_y,_k,_j,_D,_Q,_I,_b,_J,_K,_m,_c] [0x361bc47da8eb921e30,0x2a1e76a7ba049d50,0x34457b73efb2eb4,0x491e5e8f1d30f55,0x1a91ad312dc14bc,0x4edf05607885030,0x1a91ad312dc14bc,-0x353313d911a42f8,0x6a6627b223485f,0x5ed7b6724e338,0x1a8979591a0c3f60,0x31bf3752606ef4,8306163000465000,586905936,135077204768,0xf55d1a90dd25a0,0xbf1347b0fefe910,0x12d88a3243ba22a0,-0x353313d911a42f8,0x4edf05607885030] rfl (by decide +kernel) ⟨b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,gate.short63,band.cap,band.cc,fee,prG64new8792,prG64new8732,mn,next69,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      · exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,cr,xr,sr,joint,back] 24 0x108126c6c25a448b [_f,_E,_d,_g,_e,_h,_o,_s,_p,_n,_u,_z,_D,_b,_A,_F,_K,_m,_c] [9895793243875500,770660167356,267726846678,142485921500,148519504500,14722324000,148519504500,-29444648000,31797650000,3680581000,669198801,2829893250,176180250,3234282000,24189983250,3000,427916199750,527339315790,-29444648000,141912924000] rfl (by decide +kernel) ⟨b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,gate.short41b,band.cc,band.xx,fee,mn,p2,next69,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      · exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,cr,xr,sr,joint,back] 24 0xec97919e0aab433cb1699 [_f,_i,_d,_g,_e,_h,_o,_p,_n,_y,_u,_z,_D,_Z,_b,_A,_R,_K,_m,_c] [0x536249993edbe3b90f0,0x16441a3316c6aa030,0x1b704d8073e93834,0x266a32899a5b288b,0xdf8977b4aff72d4,0x296813d1c5d47b78,0xdf8977b4aff72d4,-0x1bef8ca2a3d68688,0x37df194547ad0d1,6959326435205819,7060375365318723,0x1a28999bfbde6fc,138125316000,0xf7ee3a5dfd2aa4,1141109866000,0x80cd5a3fbbdb7ec,2352000,0xb25c5ae826180d8,0x9c0970c09d97e68c,-0x1bef8ca2a3d68688,0x296813d1c5d47b78] rfl (by decide +kernel) ⟨b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,gate.short41b,gate.short63,band.cc,band.xx,fee,prG64new8732,mn,p2,next69,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,joint,cr,xr,sr,back] 24 0x3b8a3bbfb298034d9caf336ea4961b1d [_f,_l,_i,_d,_g,_e,_h,_o,_p,_b,_k,_j,_q,_B,_w,_x,_r,_v,_0,_m,_c] [0x52241e281519c0e8f3d4a43b4c7740,0x1d5e38218e67e141ad0e090d560,0xec4e90065c228d093b30c07200,0x3e21e41446d0088d614bd624bc,0x3cbb3be16fc17a0382fd1bb445,0x4cd6c06ea63db4050ca4462eb4,0x8422ff1e47a646f078c282bc58,0x4cd6c06ea63db4050ca4462eb4,-0x8c02361401ac7cc62eed592f38,0x118046c280358f98c5ddab25e7,0xd6da0c7a37a0cf3c9d6688ff8,0x14639d511bec9f9bf05c40,0x4a26a3b0cd4dea292f9cb510c,0x20136dc81daa8c79b9da8f1c,0x29f04a8364d89837a8fa28f94,0x2dd5590313031d3fcad780,0x10defa2489f3d32d5bb0,0xf754b0b33389290,0x68646d2466033132e320,0xd7509586abf902565e81bf3840,-0x8c02361401ac7cc62eed592f38,0x8422ff1e47a646f078c282bc58] rfl (by decide +kernel) ⟨b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,mn,band.cap,band.cc,band.xx,fee,gate.cross3,p1,p2,G64lowi0b068,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · rcases band.price64 rfl with step710|step710|⟨step710,_,step711,step712⟩
      ·exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,joint,cr,sr,back,xr] 24 0xbc1bc7407b707924527 [_y,_f,_d,_g,_e,_h,_o,_s,_p,_k,_j,_D,_Q,_I,_b,_J,_L,_m,_c] [0x1c9827f94f307a3c,32930132066052,0x72e12e049f49c0,6552788836002881,6881786397141324,751571762848264,6881786397141324,-0x55719dfe54410,0x5d76f5aac1899,0xaae33bfca882,0x87d621579e1ae8,0xcf16cc4e4df3,0x9739c9688cca,1590412188,697548744,0x51dec9cf3999c,0x3d20f77e876e54,0x5f389f4ecf7694,-0x55719dfe54410,7328564347339884] rfl (by decide +kernel) ⟨gate.short63,b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,band.cap,band.cc,fee,prG64new8792,prG64new8732,mn,step710,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      ·exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,joint,cr,xr,sr,back] 24 0xc721cbf4e2845b17ba969 [_n,_f,_d,_g,_e,_h,_o,_s,_p,_k,_j,_q,_B,_b,_r,_v,_F,_L,_m,_c] [0xe4c5f29f19e0fc623f0,8670009517902330,0x4525cecb1b233cbc,0x18f061b120b7dfb5,0x1a7e82231e4b4018,0x27eba8a4a35e26c,0x1a7e82231e4b4018,-0x4fd7514946bc4d8,0x5ebe6e3ff71aca0,0x9faea2928d789b,0xbce49733570,0x819dba663ababe,0x99f4c7e1b36b6,0x96655c34997e58,0x48b3094b8782ea6,29816732400,259612469112,0x3b0577ec1b1b461e,0x48bbb323d2db0a6c,-0x4fd7514946bc4d8,0x1a2e561a47fc94ec] rfl (by decide +kernel) ⟨gate.short41b,b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,band.cap,band.cc,band.xx,fee,mn,p2,G64lowi0b068,step710,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      ·exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,cr,sr,joint,back,xr] 24 0x1796cd52b6ec30041168b [_y,_f,_d,_g,_e,_h,_o,_s,_p,_u,_T,_M,_1,_b,_2,_3,_L,_m,_c] [0x4b7cd37aadccacd83e,0x3be649a5fe080,0xe5c25c093e93800,0x2e8f7415b758820,0x30e5e5833e52980,0x55719dfe544100,0x30e5e5833e52980,-0xaae33bfca88200,0xbaedeb55831320,6012574102786112,7286298365247072,5320782336072000,50893190016,22321559808,0xa3bd939e733380,0x955814fd24d68c,4779320068522845,0xbe713e9d9eed280,-0xaae33bfca88200,0x341294b54608d80] rfl (by decide +kernel) ⟨gate.short63,b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,band.cc,fee,prG64new8792,prG64new8732,mn,step711,step712,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,joint,cr,xr,sr,back] 24 0x11f0176bc914c2940b41d75c9e96feca99e5199 [_f,_d,_g,_e,_h,_o,_s,_p,_b,_k,_j,_q,_B,_w,_S,_N,_x,_r,_4,_m,_c] [0x141af0a0f40d58a77b6f3506d7ddc94c8068,0x78e22c985d6799a32eb1cf818de91a3d8,0x19b237dfc201f85a1a746e479574792e3,0x1ad1e2a9436412394dc5b01c7960ec0d8,0x2f245ca974973133e2d852651099cefc,0x1ad1e2a9436412394dc5b01c7960ec0d8,-0x5e48b952e92e6267c5b0a4ca21339df8,0x5d737ec0e655bf672e123a1b07042ece,0xbc9172a5d25cc4cf8b61499442673bf,0x4b692228aea757c1e065622f3cd90370,0x151f6e2c1563a2ae72ef0a596d8e0,0xa84dbd597de0397ea764fca3d972ff2,0x997fcd9db76fb8b52135898b5c306,0x9c110c04c290f4274b3b68f578fa056,0xe9fb87dd5d263f3c85bfc668c3c8,0x6c260b1f25d52c72f04d01c9df0,0x3697aafffb9caf0ec6b0541df0,0xdaef859c80db23b719107d38,0xfd1b296264198b1bc79ca8,0x18e957b597da0e0c374f2e34410494ed8,-0x5e48b952e92e6267c5b0a4ca21339df8,0x1a4f257ad0dee2ed09b213ad12caa8a34] rfl (by decide +kernel) ⟨b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,mn,band.cap,band.cc,band.xx,fee,gate.cross3,mark0,p0,p1,p2,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,joint,cr,xr,sr,back] 24 0xaafffb6d000d63e2acd6ac63ceb9de5fc740a5 [_f,_i,_d,_g,_e,_h,_o,_p,_b,_k,_j,_q,_B,_w,_5,_N,_x,_r,_6,_m,_c] [0xda7e3111028065d560dae290ee3996092ea0,0x7c3baa1750a96970cbb93b6c5ea49ee40,0x9d33d262e7f4d037d8caace8d7068d14,0x9cc8c3949941d19fdaacf0cd80d3ac93,0xcab9cd32a3025bee18d3219c60e62f7c,0x1536a1a2d9150752bc747e5437cd03fd8,0xcab9cd32a3025bee18d3219c60e62f7c,-0x16c6c8f9552b749e7dcfa70b54b936588,0x2d8d91f2aa56e93cfb9f4e16a9726cb1,0x21cb56cf4e69c31ca5cb3ac703703ec0,0x3df030c2246cf06b7c3ec759700,0xc2957c6f5891459a1b37ccc3d23e10c,0x45f404d587d39f6623d53448d2a2d4,0x6c04437acf674d60aee4cc7ccdc525c,0xa049739c8eea741f6e8cf871c140,0x13d1fb1f67d0f0c63c3d0c9780,0x69341a632940415e5e1d890e0,0x2c66db296497266260e1cff1b0,0x2ebaf7617f782460e7e30,0x2790b5217f50e657264fa7d83a70f3c80,-0x16c6c8f9552b749e7dcfa70b54b936588,0x1536a1a2d9150752bc747e5437cd03fd8] rfl (by decide +kernel) ⟨b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,mn,band.cap,band.cc,band.xx,fee,gate.cross3,mark1,p0,p1,p2,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,joint,cr,xr,sr,back] 24 0xc04af25450a1b3eb9498170343acac5 [_f,_l,_i,_d,_g,_e,_h,_o,_p,_b,_k,_j,_q,_B,_w,_x,_r,_v,_7,_m,_c] [0xd644d2399a2620a9826fb0d284580,0x6e49e4512154d0c87d70e95fa0,0xbe61ef91fbfa555ddbb96ce80,0xe7fd7819442cd8917442708e4,0xe7e03286a6462dec6ec250d43,0xe7d2c657e48716713c5c60f6c,0x1c475fbc6896cfb3d989a466a8,0xe7d2c657e48716713c5c60f6c,-0x1b8f1075a8a80455848afabb88,0x371e20eb515008ab0915f5771,0x34d9c4778573d1a6b2a75f208,0xd01e1bc6756564f5890c0,0xe6294c09f8dfea97d52ecc54,0x84e1b99fd4548d4ed278bc4,0x91b9140328623e1682c8e9cc,0xb53453d840dfededd1300,0x2ef3e43157ef45630d0,0x9dc58c2c0843c70,0x4298fea5e820723a1760,0xe5ab4a293ff88b06cb35103c0,-0x1b8f1075a8a80455848afabb88,0x1c475fbc6896cfb3d989a466a8] rfl (by decide +kernel) ⟨b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,mn,band.cap,band.cc,band.xx,fee,gate.cross3,p1,p2,G64lowi0b068,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · rcases band.layer64 rfl with next69|next69|next69
      · rcases band.low6471 rfl with ff72|step710|⟨step710,step711⟩
        ·exact False.elim ((not_lt.mpr next69) ff72)
        ·exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,cr,sr,joint,back,xr] 24 0x1d58e7e97b5f667 [_n,_f,_l,_d,_g,_e,_8,_h,_o,_s,_p,_u,_T,_M,_b,_9,_G,_m,_c] [0xd24423f3d78,86888678,80411788836,364100704,10307753092,10952629464,1167613580,6150977112,10952629464,-2335227160,2688200137,291903395,337128855,267688344,3444,5426536878,30764924820,34136909336,-8486204272,11920414128] rfl (by decide +kernel) ⟨gate.short41b,b.n0,b.n3,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.r0,band.cc,fee,prG64new8792,mn,step710,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
        ·exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,cr,sr,joint,back,xr] 24 0x3ab29113bdd456c1 [_n,_f,_l,_d,_g,_e,_h,_o,_s,_p,_u,_T,_M,_b,q0,q1,_G,_m,_c] [459898451194048,2780437696,2573177242752,11651222528,329848098944,350484142848,37363634560,350484142848,-74727269120,86022404384,9340908640,10788123360,8566027008,110208,75233546304,90724402587,7691231205,0xfe56fcc300,-74727269120,381453252096] rfl (by decide +kernel) ⟨gate.short41b,b.n0,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,band.cc,fee,prG64new8792,mn,step710,step711,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      · exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,cr,xr,sr,joint,back] 24 0x15446be58495cd11 [_f,_l,_d,_g,_e,_h,_o,_s,_p,_n,_u,_z,_D,_b,_A,_F,_G,_m,_c] [0xeb711d9a301ba,805470725508,389419211540,163573837882,170500391166,16901227952,170500391166,-33802455904,36503702200,4225306988,946724788,3248717451,202254927,3712955736,27770100771,3444,491247797313,178484564452,-33802455904,162916036752] rfl (by decide +kernel) ⟨b.n0,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,gate.short41b,band.cc,band.xx,fee,mn,p2,next69,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      · exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,cr,xr,sr,joint,back] 24 0x44fab70e26709186c63eed [_f,_l,_i,_d,_g,_e,_h,_o,_p,_n,_u,_z,_D,q2,_b,_A,_R,_G,_m,_c] [0x24ccc1a7d1783070830,0x350f4ac7da5d5bb90,0x3da33dda5fac6a0,0x5524ba7f94165ab4,0x65bb2e8c4046e271,0x1e7dc9889b95e21c,0x7dda18cacda011c0,0x1e7dc9889b95e21c,-0x516abc9673136e18,0xa2d5792ce626dc3,0xead6a6ed1a5748,0x38f2c4ff50b047c,314438993176,0x2d37fd945544460,2619988252336,0x18d24f8bc2797070,5354272,0x207acf0e1eaa2038,0x1686681a4033ebf40,-0x516abc9673136e18,0x7dda18cacda011c0] rfl (by decide +kernel) ⟨b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,gate.short41b,band.cc,band.xx,fee,prG64new8792,mn,p2,next69,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,0,x 13,joint,cr,xr,sr,back] 24 0x120e69f35d7c92a5cc27a4af59519b60ecab5833 [_f,_l,_d,_e,_U,_o,_p,_V,_b,_k,_j,_q,_B,_w,_S,_N,_x,_r,q3,_m,_c] [0x1c480848f39a40fa67db22eb52683b23a9d150,0xd0edb81d71a58178aae182ad8e85fb8f34,0x147e1bfa4577858f6f73d1a39f1fcb5718,0x1b6cf702a1ae5843315db17e76abc1557e,0x2e9b096a225b7e1ebb0acf539e08837f8,0x281aa8d2b976d7a6a6332e8dc0e9035e60,-0x2dee09fffdc2476a7d94887834aa13ce50,0xba6c25a8896df87aec2b3d4e78220dfe,0x2dd55339f887d1e30715ec0fb7e5bab50,0x7a95476af54d3bf1cf495034e44dd26a6,0x56276c7eed76011b3b0764c545470,0x9cd94194191ecd4fbffb03c7084da844,0x626e353800c7f22c206b3fc94a8aaee,0x941750fbf79e3e686fbf93944d2d429e,0x10c424c3dfcf1ceefe9605f5c348f4,0x1b91bc5193aae1a250544934e2f8,0x65df62d3ca7ae796933b5f9c68,0x94a007708e078200ead0bd9580,0x5cab3f2003119a195f100f407b0,0x834f35eb368bdd7c40a1c36a788bd720b,-0x19e0b596a106db972a7af1315435921f20,0x19d45a339e69a0d36f3ba2fd15d3659278] rfl (by decide +kernel) ⟨b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.r0,b.r3,mn,band.cap,band.cc,band.xx,fee,gate.cross3,mark0,p0,p1,p2,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,0,x 13,joint,cr,xr,sr,back] 24 0x36483cf8862f0b2ef98925f [_f,_l,_d,_e,_U,_o,_s,_p,_V,_b,_k,_j,_q,_B,_n,_r,_v,q4,_m,_c] [0x4dfadb8c272f2da3f6b68,0x1d41e29d8e15637fdc,0x1eaf07329bac650e4c,0x1776f6cadc764d69f,0x1c9fb8b6f3e22d4e8,0x8130a77acbac22810,-0xba7018e8b3707d1e0,0x82be23f313ceaa87,0x727ee2dbcf88b53a,0x93a551b0e8c4b9b8,0x2ff13e99f09f2a139,94773347038800,0x2afff65e05f46c32,0x2b8a8783d471bba,0x3135791cec79cbc8,0xa2c35d56986238a,3220028521200,1895466940776,0x84cb0acf32bd43096,-0x79d7c52b4d9a6bdd8,0x8721ea8c2d3834cc4] rfl (by decide +kernel) ⟨b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,band.xx,fee,gate.short41b,p2,G64lowi0b068,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · rcases band.layer64 rfl with next69|next69|next69
      · apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,joint,cr,sr,back,xr] 24 0x642c811b1e52bbb [_f,_E,_i,_d,_g,_e,_h,_s,_y,_k,_j,_D,_b,_I,_J,_O,_c] [0x6998a8b0bdbc,405714682192,1901298844,11799946316,58749528779,71665950760,11799946316,71665950760,12916421981,270263170,126370141920,926662044,548920548,4562722956,8976,91866568295,19998494564,23468645112] rfl (by decide +kernel) ⟨b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,gate.short63,band.cap,band.cc,fee,mn,prG64new8732,next69,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      · apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,cr,xr,sr,joint,back] 24 0x83c06336c11d43f [_f,_E,_l,_d,_g,_h,_s,_n,_u,_z,_D,_b,_A,_F,_O,_c] [356247349598500,410705563604,92540082802,106879295610,74486234500,93673473500,93673473500,19187239000,340844859,943297750,58726750,1078094000,8063327750,1000,116874666250,14722324000,47304308000] rfl (by decide +kernel) ⟨b.n0,b.n1,b.n3,b.p9,b.p10,b.p15,b.p17,gate.short41b,band.cc,band.xx,fee,mn,p2,next69,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      · have paySB73G64x902n0tr:=sharedQuote8 ⟨by decide,by decide,by decide,SB73G64x902n0tr⟩
        have triple73:=band.triple64x73 rfl
        have cc73:=band.cutAll73 (by decide)
        norm_num at cc73
        apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,sr,cr,joint,back,xr] 24 0x247ee641bb2f745 [qa,_b,q5,_f,_E,_i,_d,_g,_e,_h,_o,_p,q6,q7,q8,_l,_O,_m,_c] [402015356800,275609300,1825476300,130110688,199020155200,33129028000,24159235500,26733427925,15718009700,30453760200,15718009700,-12589049400,1573631175,842427700,100,18665561600,1400294400,9335296000,-12589049400,11783168200] rfl (by decide +kernel) ⟨fee,mn,gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,cc73,paySB73G64x902n0tr,triple73,b.n3,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · left
      exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,0,x 13,joint,cr,xr,sr,back] 24 0x115461690234c5c32c4015617d883d864ea06edb [_f,_l,_d,_e,_U,_o,_p,_V,_b,_k,_j,_q,_B,_w,_S,_N,_x,_r,q9,_m,_c] [0x506f6fd8aa0a4a66ae9392fd93c7fcfe87425,0xd0edb81d71a58178aae182ad8e85fb8f34,0x147e1bfa4577858f6f73d1a39f1fcb5718,0x1b6cf702a1ae5843315db17e76abc1557e,0x2e9b096a225b7e1ebb0acf539e08837f8,0x281aa8d2b976d7a6a6332e8dc0e9035e60,-0x2dee09fffdc2476a7d94887834aa13ce50,0xba6c25a8896df87aec2b3d4e78220dfe,0x2dd55339f887d1e30715ec0fb7e5bab50,0x7a95476af54d3bf1cf495034e44dd26a6,0x56276c7eed76011b3b0764c545470,0x9cd94194191ecd4fbffb03c7084da844,0x626e353800c7f22c206b3fc94a8aaee,0x941750fbf79e3e686fbf93944d2d429e,0x10c424c3dfcf1ceefe9605f5c348f4,0x1b91bc5193aae1a250544934e2f8,0x65df62d3ca7ae796933b5f9c68,0x94a007708e078200ead0bd9580,0x5cab3f2003119a195f100f407b0,0x834f35eb368bdd7c40a1c36a788bd720b,-0x19e0b596a106db972a7af1315435921f20,0x19d45a339e69a0d36f3ba2fd15d3659278] rfl (by decide +kernel) ⟨b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.r0,b.r3,mn,band.cap,band.cc,band.xx,fee,gate.cross3,mark0,p0,p1,p2,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
  rw[max_eq_right cut] at fee
  have G64lowi0b068:=sharedQuote7 ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact priceG64lowi0b0x68⟩
  constructor
  · exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,joint,cr,xr,sr,back] 24 0xb529a4e2e7e2ee1e289f61d0ca7 [_l,_i,_d,_g,_e,_h,_n,_k,_j,_q,_C,_b,_r,_t,_v,_X,_Y,_c] [0x33e18af134a8ab9eaf090af44,0x143cba241a1d79e1f9e24,0x388721dc4c21b701260b9a,0x122a13a40aea01492a0976,0x122a13a40aea01492a0976,0x388721dc4c21b701260b9a,0x122a13a40aea01492a0976,0x263e0f1acc4fba844194,0x108901e36b346356e5e48,0x9ed6bfb4648c30eb2921,0x11fcddf385c9a3661db4,0xc0f05c6e2910f9406680,0x1118aae299050e7fa97a0d,0xe2cd3370474c8,0x19ea766a0970cf279cd5b,0x13ec8990187d2bb48,0xf836dc53bf67bc,0xbe1d8f3ef4785aee33b40c,0x23334a64b71a05be28d4e4] rfl (by decide +kernel) ⟨b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,band.cap,band.cc,band.xx,fee,mn,p2,cut,G64lowi0b068,prG64new8792,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
  · rcases band.layer64 rfl with next69|next69|next69
    · exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,joint,cr,sr,back,xr] 24 0x704dff039ef28351cd8b [_f,_i,_d,_g,_e,_h,_y,_k,_j,_H,_Q,_I,_b,_t,_J,_K,_c] [0xdbc2433434c88b70c,0xa879da9ee812754,0x2104864e628a4ca,0xd4acdc76da4d8e,0xd4acdc76da4d8e,0x2104864e628a4ca,0xd4acdc76da4d8e,417122287696078,0x6a25e5646830fd8,0xc6fcdd4981bbd,0x7609a51c5b59a,146726484,33769301192,0xa7bd6e565a91c7,5030179208348967,0x2fc4d1ec3fbfa44,0x4b6228c90ee88a8,88801049479091212] rfl (by decide +kernel) ⟨b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short63,band.cap,band.cc,fee,prG64new8792,prG64new8732,mn,cut,next69,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,cr,xr,sr,joint,back] 24 0x4448fbe50e764cf [_f,_E,_i,_d,_g,_e,_h,_n,_u,_z,_H,_b,_A,_t,_F,_K,_c] [0xbb9dcc56f8ae4,256886722452,89242282226,78317624000,33215509500,33215509500,78317624000,33215509500,223066267,943297750,58726750,1078094000,23569985750,1000,2569530000,142638733250,175779771930,47304308000] rfl (by decide +kernel) ⟨b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,band.cc,band.xx,fee,mn,p2,cut,next69,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,cr,xr,sr,joint,back] 24 0xec9b2070edf2ec968abcd [_f,_i,_d,_g,_e,_h,_n,_y,_u,_z,_H,_Z,_b,_A,_t,_R,_K,_c] [0x53d207cbc96b3dd32f0,0x16441a3316c6aa030,0x4557a07469ab0200,0x1bf05dcc9ceab618,0x1bf05dcc9ceab618,0x4557a07469ab0200,0x1bf05dcc9ceab618,6959326435205819,7060375365318723,0x1a28999bfbde6fc,138125316000,0xf7ee3a5dfd2aa4,1141109866000,0x16049bf54da8fb30,2352000,0x2589b94ea0d4394,0xb25c5ae826180d8,0x9c0970c09d97e68c,0x296813d1c5d47b78] rfl (by decide +kernel) ⟨b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,gate.short63,band.cc,band.xx,fee,prG64new8732,mn,p2,cut,next69,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
  · exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,joint,cr,xr,sr,back] 24 0xee2d650d36204e8391d57ae26f7e143 [_f,_l,_i,_d,_g,_e,_h,_b,_k,_j,_q,_C,_t,_w,_x,_r,_v,_0,_c] [0x1491c7ad66868b02095817e4661150,0x7578e086399f8506b438243558,0x3b13a4019708a3424ecc301c80,0x44094d4c9254b0eda9ebf6fae4,0x20e99e67bc832ce4c590690a4,0x24b5f6de29c4fc9a0906bcb194,0x44094d4c9254b0eda9ebf6fae4,0x24b5f6de29c4fc9a0906bcb194,0x14dbaef4691412d5b8534549e5,0x518e75446fb27e6fc1710,0x1289a8ec33537a8a4be72d443,0x804db72076aa31e6e76a3c7,0xa7c12a0d936260dea3e8a3e5,0x9a338c9dd4cf30e562ec3772b,0xb755640c4c0c74ff2b5e0,0x437be89227cf4cb56ec,0x3dd52c2ccce24a4,0x1a191b491980cc4cb8c8,0x35d42561aafe409597a06fce10,0x2108bfc791e991bc1e30a0af16] rfl (by decide +kernel) ⟨b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,p1,p2,G64lowi0b068,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
  · rcases band.price64 rfl with step710|step710|⟨step710,_,step711,step712⟩
    ·exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,joint,cr,sr,back,xr] 24 0x32ec1eb220b5015690b [_y,_f,_i,_d,_g,_e,_h,_s,_k,_j,_H,_Q,_I,_b,_J,_L,_c] [0xab680e5eb7f1214,0x9fbb6f0ffac,0x264b0f56dfc340,0xb81ddf1da90e8,0x59ea29ca5e919,0x6180f8fe3497c,0xb81ddf1da90e8,0x6180f8fe3497c,0x796cf33d6063,0x2d4760728a08f8,75898941304657,55424816000750,530137396,232516248,0x4118b59f3665c,5735406977055260,8934126553562332,0x8adc3738bac24] rfl (by decide +kernel) ⟨gate.short63,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,band.cap,band.cc,fee,prG64new8792,prG64new8732,mn,step710,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    ·exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,joint,cr,xr,sr,back] 24 0x1b1de8ba259f48db65c5f [_n,_f,_i,_d,_g,_e,_h,_s,_k,_j,_q,_C,_b,_r,_v,_F,_L,_c] [0x262a641af2446ca08a8,0x52238a64096ff,0xb864d21d9db34ca,0x5cd630d5216faea,0x315e2aadf589208,0x35032da2d16d7da,0x5cd630d5216faea,0x35032da2d16d7da,0x3a502f4dbe45d2,2163437242600,6080615983379573,451404278739913,7055448866744932,0x1eea82687f1af21,4969455400,43268744852,0x9d63ea759d9e105,0xc1f4885f879d712,0x45d0e59b6aa18d2] rfl (by decide +kernel) ⟨gate.short41b,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,band.cap,band.cc,band.xx,fee,mn,p2,G64lowi0b068,step710,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    ·exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,cr,sr,joint,back,xr] 24 0x663f54f269600755472f [_y,_f,_i,_d,_g,_e,_h,_s,_u,_W,_M,_1,_b,_2,_3,_L,_c] [0x194f6a45e9676c1d6a,351254742037888,0x4c961eadbf86800,0x1703bbe3b521d00,0xb3d45394bd2320,0xc301f1fc692f80,0x1703bbe3b521d00,0xc301f1fc692f80,0xf2d9e67ac0c60,0x8a0f32dedea20,0x64d130f05ddc0,16964396672,7440519936,0x82316b3e6ccb80,0x31c806ff0c4784,0x5a8ec0e51411f,0x3f7b14df34f9b80,78171353038292096] rfl (by decide +kernel) ⟨gate.short63,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,band.cc,fee,prG64new8792,prG64new8732,mn,step711,step712,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
  · exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,joint,cr,xr,sr,back] 24 0x280c55c3bfebf71c40fea2fa4b32e5ebc93b6b [_f,_i,_d,_g,_e,_h,_b,_k,_j,_q,_C,_t,_w,_S,_N,_x,_r,_4,_c] [0x3658a17c6df22854c29470cd9519961e63c,0x1425b21964e6999b3272f7eaecfc2f0a4,0x7505ad15a0a158011f7e634d8f51164c,0x2f0e1ef4b064103897d8676dc0a2ac24,0x3039ec49fa5cce5465d7cffe6ec55db4,0x7505ad15a0a158011f7e634d8f51164c,0x3039ec49fa5cce5465d7cffe6ec55db4,0x24002a432c436164d2e2a7c7e3692adf,0x3853d0758e5f072687d2c643ced0,0x1c0cf4e43fa55eea713b7f70a43dd53,0x19954cef9e929ec8dade41973a081,0x1a02d756206d7e068c89e6d39429ab9,0x3ec831121800994eebfaa4bff7b144b,0x26ff414f8f865fdf6b9ff666cb4c,0x1206572fdba387687d622af6fa8,0x919472aa9ef72827672b8afa8,0x247d40ef6acf309e842d6a34,0x2a2f3190660441d9f69a1c,0x426e3f3994f02575e8d325e0ad618d24,0x462863f22cfd07cd6f303478321c6c5e] rfl (by decide +kernel) ⟨b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,mark0,p0,p1,p2,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
  · exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,joint,cr,xr,sr,back] 24 0x2ac0b8a5a32d9c3faa8e95f8a7a44a7add9087 [_f,_i,_d,_g,_e,_h,_b,_k,_j,_q,_C,_t,_w,_5,_N,_x,_r,_6,_c] [0x36b6530d39f544e9f6b4884b46e31eb8a428,0x1f0eea85d42a5a5c32ee4edb17a927b90,0xaff5aa70b901efc4e910957e3218e958,0x508036f268f457a39f3c1a2611f19a0,0x603c053f5317803881d4167dc1abf890,0xaff5aa70b901efc4e910957e3218e958,0x603c053f5317803881d4167dc1abf890,0x360067a67df15a0425121cc86a4e7c61,0xf7c0c30891b3c1adf0fb1d65c0,0x30a55f1bd624516686cdf330f48f843,0x117d013561f4e7d988f54d1234a8b5,0x1b0110deb3d9d3582bb9331f3371497,0x194cc54ba3738abadad467bf42dd759d,0x28125ce723ba9d07dba33e1c7050,0x4f47ec7d9f43c318f0f4325e0,0x1a4d0698ca501057978762438,0xb19b6ca5925c998983873fc6c,0xbaebdd85fde091839f8c,0x9e42d485fd43995c993e9f60e9c3cf20,0x54da868b64541d4af1d1f950df340ff6] rfl (by decide +kernel) ⟨b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,mark1,p0,p1,p2,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
  · apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,joint,cr,xr,sr,back] 24 0x30139d5c6b217eb773b0e966689282f [_f,_l,_i,_d,_g,_e,_h,_b,_k,_j,_q,_C,_t,_w,_x,_r,_v,_7,_c] [0x35acc39edc32302eb620772f5c9e0,0x1b927914485534321f5c3a57e8,0x2f987be47efe955776ee5b3a0,0xdf59c0c844fb502578527c88c,0x10a173f12c9584fad4e01c1bc,0x7112d2814a71ce47582d0db4c,0xdf59c0c844fb502578527c88c,0x7112d2814a71ce47582d0db4c,0x4454920932acfd14b5bfcd3f3,0x340786f19d59593d62430,0x398a53027e37faa5f54bb315,0x21386e67f5152353b49e2f1,0x246e4500ca188f85a0b23a73,0x1bcb6d2ab9bd9d06d09049a0d,0x2d4d14f61037fb7b744c0,0xbbcf90c55fbd158c34,0x2771630b0210f1c,0x10a63fa97a081c8e85d8,0x396ad28a4ffe22c1b2cd440f0,0x711d7ef1a25b3ecf6626919aa] rfl (by decide +kernel) ⟨b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,p1,p2,G64lowi0b068,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
  · rcases band.layer64 rfl with next69|next69|next69
    · rcases band.low6471 rfl with ff72|step710|⟨step710,step711⟩
      ·exact False.elim ((not_lt.mpr next69) ff72)
      ·exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,cr,sr,joint,back,xr] 24 0x18574e8c3b960bf [_n,_f,_l,_i,_d,_g,_e,_8,_h,_u,_W,_M,_b,_t,_9,_G,_m,_c] [0xd972bc567f8,86888678,80411788836,364100704,19632041562,6743842770,6743842770,19632041562,6150977112,6743842770,337128855,267688344,3444,9282350595,643553589,30764924820,34136909336,-6150977112,11920414128] rfl (by decide +kernel) ⟨gate.short41b,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,band.cc,fee,prG64new8792,mn,cut,step710,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      ·exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,cr,sr,joint,back,xr] 24 0x30af5e593e41a1c1 [_n,_f,_l,_i,_d,_g,_e,_h,_u,_W,_M,_b,_t,q0,q1,_G,_c] [475691864178880,2780437696,2573177242752,11651222528,628225329984,215802968640,215802968640,628225329984,215802968640,10788123360,8566027008,110208,198619585248,20593714848,90724402587,7691231205,0xfe56fcc300,381453252096] rfl (by decide +kernel) ⟨gate.short41b,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,band.cc,fee,prG64new8792,mn,cut,step710,step711,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,cr,xr,sr,joint,back] 24 0x1104bab8ba0da761 [_f,_l,_i,_d,_g,_e,_h,_n,_u,_z,_H,_b,_A,_t,_F,_G,_c] [0xebd4970eb35ba,805470725508,389419211540,269725897056,114394214718,114394214718,269725897056,114394214718,946724788,3248717451,202254927,3712955736,81175030923,3444,8849461320,491247797313,178484564452,162916036752] rfl (by decide +kernel) ⟨b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,band.cc,band.xx,fee,mn,p2,cut,next69,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,cr,xr,sr,joint,back] 24 0x113ed73dab17513982027b [_f,_l,_i,_d,_g,_e,_h,_n,_u,_z,_H,q2,_b,_A,_t,_R,_G,_c] [0x9849b268ad11f8a38c,0xd43d2b1f69756ee4,0xf68cf7697eb1a8,0x33d13558502cdff6,0x11ccc9f4f547e64a,0x11ccc9f4f547e64a,0x33d13558502cdff6,0x11ccc9f4f547e64a,0x3ab5a9bb4695d2,0xe3cb13fd42c11f,78609748294,0xb4dff651551118,654997063084,0x1061eb75bf00c9df,1338568,0x1b2d806fe65a0a3,0x81eb3c387aa880e,0x5a19a06900cfafd0,0x1f768632b3680470] rfl (by decide +kernel) ⟨b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,band.cc,band.xx,fee,prG64new8792,mn,p2,cut,next69,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
  · exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,0,0,joint,cr,xr,sr,back] 24 0x10feef1dc9324c40f1defe5abec31dfb [_f,_l,_i,_d,_e,_s,_b,_k,_j,_q,_C,_t,_w,_x,_r,_v,q3,_c] [0x19f7a0cbcef0ac4dca290655345680,0xb0ef69f8ab04e5a295d5cd1380,0xc9e107b4d1c2a681bcb62b30,0x170f246c7f0fc48e19081df410,0xf8a1a00ab9a1e157c6648278e,0x170f246c7f0fc48e19081df410,0x60041dc45c6356e1c3ea04dea,0x1ea5d2d91d3e5a40be191ef0c5,0x29015c55e670ca8fbd50,0x70c21a607cec113f5e38fab1,0x5512bdf60fb62d55f0b3dbd,0x6632685551ec7272ae562903,0x9a96960a730d8788515d8fc8f,0xcdf35dd7862a032ecf3c8,0xa7709877008c605a34,0x4bf9e9ab1c9a0491bdc,0xd1f27c9916bc5f08e8,0x6ba84ac355fc812b2f40df9c2,0x12289f544818be9abf7ed95a52] rfl (by decide +kernel) ⟨b.n0,b.n3,b.p8,b.p9,b.p11,b.p17,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,p1,p2,G64lowi0b068,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
  · exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,joint,cr,xr,sr,back] 24 0x29263a233c9bd0a937ab07 [_f,_l,_i,_g,_e,_h,_s,_b,_k,_j,_q,_C,_t,_n,_r,_v,q4,_c] [0x2e576d0437dc35e1eb44,0x11567353e26b7d554,0x122ed4db9e9f0c7a4,0x4a644425df2a54f2,0x16cc5ebb6778766e,0x4a644425df2a54f2,0x16cc5ebb6778766e,0x16cc5ebb6778766e,0x5fc56932fe36ea3e,3510123964400,0x197b3ca97ec9bb6,7262659932156622,0x1d292b5382a6fd8,0x14e1f26fccc40bef,0x6073c588a6273e,119260315600,70202479288,0x4eb135d01e115722,0x501419369f899a8c] rfl (by decide +kernel) ⟨b.n0,b.n3,b.p8,b.p10,b.p11,b.p15,b.p17,mn,band.cap,band.cc,band.xx,fee,cut,gate.short41b,p2,G64lowi0b068,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
  · rcases band.layer64 rfl with next69|next69|next69
    · apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,joint,cr,sr,back,xr] 24 0x4c1e44fe6b76c27 [_f,_E,_i,_d,_g,_e,_h,_y,_k,_j,_H,_b,_t,_I,_J,_O,_c] [0x6b19992b6c3c,405714682192,1901298844,89298478202,45833106798,45833106798,89298478202,45833106798,270263170,126370141920,926662044,548920548,17479144937,6329375405,8976,91866568295,19998494564,23468645112] rfl (by decide +kernel) ⟨b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short63,band.cap,band.cc,fee,mn,cut,prG64new8732,next69,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,cr,xr,sr,joint,back] 24 0x1ef97f8aac1050f [_f,_E,_i,_d,_g,_e,_h,_n,_u,_z,_H,_b,_A,_t,_F,_O,_c] [282407391388044,135056751920,20312379988,35821151562,18627477438,18627477438,35821151562,18627477438,108897258,196205932,12215164,224243552,6855665613,208,2487570817,15997096477,7812434308,9839296064] rfl (by decide +kernel) ⟨b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,band.cc,band.xx,fee,mn,p2,cut,next69,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · have paySB73G64x902n0tr:=sharedQuote8 ⟨by decide,by decide,by decide,SB73G64x902n0tr⟩
      have triple73:=band.triple64x73 rfl
      have cc73:=band.cutAll73 (by decide)
      norm_num at cc73
      apply lt_of_not_ge; intro qNeg; exact _a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,sr,cr,joint,back,xr] 24 0x91fd1784e4e52d [qb,_b,_t,q5,_f,_E,_i,_d,_g,_e,_h,q6,q7,q8,_l,_O,_c] [301928629600,68902325,2030000250,746803275,32527672,49755038800,8282257000,10760702400,5503133600,5503133600,10760702400,5503133600,210606925,25,4666390400,350073600,2333824000,2945792050] rfl (by decide +kernel) ⟨fee,mn,cut,gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,cc73,paySB73G64x902n0tr,triple73,b.n3,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
  · left
    exact le_of_not_gt fun qNeg=>_a [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,0,0,joint,cr,xr,sr,back] 24 0x106668ea896f0869b3bfe68a51d2b9eb [_f,_l,_i,_d,_e,_s,_b,_k,_j,_q,_C,_t,_w,_x,_r,_v,q9,_c] [0x6e6da63d688316606460c479649fe,0xb0ef69f8ab04e5a295d5cd1380,0xc9e107b4d1c2a681bcb62b30,0x170f246c7f0fc48e19081df410,0xf8a1a00ab9a1e157c6648278e,0x170f246c7f0fc48e19081df410,0x60041dc45c6356e1c3ea04dea,0x1ea5d2d91d3e5a40be191ef0c5,0x29015c55e670ca8fbd50,0x70c21a607cec113f5e38fab1,0x5512bdf60fb62d55f0b3dbd,0x6632685551ec7272ae562903,0x9a96960a730d8788515d8fc8f,0xcdf35dd7862a032ecf3c8,0xa7709877008c605a34,0x4bf9e9ab1c9a0491bdc,0xd1f27c9916bc5f08e8,0x6ba84ac355fc812b2f40df9c2,0x12289f544818be9abf7ed95a52] rfl (by decide +kernel) ⟨b.n0,b.n3,b.p8,b.p9,b.p11,b.p17,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,p1,p2,G64lowi0b068,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
