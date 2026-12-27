import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option Elab.async false
set_option linter.all false
private abbrev _P:=@ProximityPrize.SubmissionBinaryLower.FQ.S.P
namespace ProximityPrize.SubmissionBinaryLower
namespace _F769_0
open ProximityPrize.SubmissionBinaryLower.FQ.S
def oD:=m 4 (a (s v3 v4) v7)
def oE:=s (m 8 v3) (m 4 v7)
def oF:=a (a (a (a (a (a (a (m 17624901 (s v0 v1)) (m 17822898 v1)) (m (-16741340) v2)) (m 3764717 v3)) (m 10067647 (s v4 v5))) (m (-5465819) v6)) (m (-2839902) (s v7 v5))) (m 150000050 v8)
def oG:=a (a (a (a (a (a (a (m 17442149 (s v0 v1)) (m 17883847 v1)) (m (-16799001) v2)) (m 4145622 v3)) (m 9734191 (s v4 v5))) (m (-5063070) v6)) (m (-2903155) (s v7 v5))) (m 150000050 v8)
def oH:=a (a (a (a (a (a (a (m 17990050 (s v0 v1)) (m 17701117 v1)) (m (-16626131) v2)) (m 4262410 v3)) (m 9475149 (s v4 v5))) (m (-13736960) v6)) (m (-2879602) (s v7 v5))) (m 385246 v8)
def oI:=a (a (a (a (a (a (a (m 17687608 (s v0 v1)) (m 17801984 v1)) (m (-16721555) v2)) (m 3835024 v3)) (m 9981059 (s v4 v5))) (m (-13815484) v6)) (m (-2942921) (s v7 v5))) (m 480438 v8)
def oJ:=a (a (a (a (a (a (a (m 18001552 (s v0 v1)) (m 17697281 v1)) (m (-16622502) v2)) (m 4173165 v3)) (m 9561409 (s v4 v5))) (m (-13733973) v6)) (m (-2982692) (s v7 v5))) (m 444628 v8)
def oK:=s (s (s (m 5 (a (a oE v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)
def oL:=s (s (s (m 5 (a (a oE v14) v6)) (m 42 v0)) (k 16)) (m 15 v14)
def oM:=m 2 (k 128)
def oN:=m 3 (k 128)
def oO:=a (a (s (m 2 v4) v7) z1) v6
def oP:=m 5 (a (a oE v15) v6)
def oQ:=m 5 (a (a oE v14) v6)
def oR:=a (s (m 4 v2) (m 3 v0)) v1
def oS:=s (a (m 3 v6) v2) (m 2 v0)
def oT:=m 150000000 v11
def oU:=s (s oE (k 34)) (m 31 v0)
def oV:=a z0 z1
def oW:=s v4 v6
def oX:=m (-3) (k 128)
def oY:=a (a (a oI (m 16721705 v6)) (m 251356 v9)) (m 2006372 v10)
def oZ:=a (a (a oJ (m 16622652 v6)) (m 249874 v9)) (m 2053796 v10)
def q0:=a (a (a oF (m 8375545 v6)) (m 251652 v9)) (m 2045821 v10)
def q1:=a (a (a oG (m 8549311 v6)) (m 252514 v9)) (m 1686142 v10)
def q2:=m 4 (k 128)
def q3:=s (s (s (a oP (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v15)
def q4:=s (s (s (a oQ (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v14)
def q5:=a (a (a oH (m 50 v6)) (m 249928 v9)) (m 2052059 v10)
def q6:=s (a (m 3 v4) v1) (m 2 v0)
def q7:=m 2 v15
def q8:=m (-12) (k 128)
def q9:=s v3 v4
def qa:=s v0 v1
def qb:=s v10 (m 2 v5)
def qc:=m 5 (a (a (s (m 8 v2) (m 4 v5)) v7) v4)
def qd:=a v4 v0
def qe:=m 2 v16
def bs:=T (a (a (a (a (a (a oF (m 251652 v9)) (m 2045821 v10)) oT) (m 508031 v12)) (m 100735 v13)) (m 335964 v14)) z0
def c:=L z0 v8
def j:=L z0 v6
def d:=L z0 v0
def b:=L z0 v1
def r:=L oR (s (m 2 v3) v7)
def f:=L z0 v11
def i:=L z0 v9
def e:=L z0 v10
def d9:=L (m 2 v5) qd
def b0:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def b5:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def dU:=L z0 (a (a v3 v7) v0)
def U:=L z0 v12
def bJ:=L z0 v13
def b9:=L z0 v14
def J:=L z0 v5
def o:=L z0 v2
def ba:=L (a v0 v2) z1
def jw:=L oR (s (m 2 v3) v6)
def lo:=L (s (m 2 v6) (m 2 v0)) v7
def lq:=L v6 qd
def lB:=E (m 4 (a q9 v6)) (k 128)
def lJ:=L (a (a (s (m 8 v3) (m 4 v6)) v7) v5) (s (a (k 34) (m 31 v0)) z1)
def t:=L (n (k 128)) v12
def w:=L (m (-2) (k 128)) v13
def bv:=L z0 v4
def bE:=L (a (a oU v15) v6) v9
def hO:=L (s (m 2 v7) (m 2 v0)) v15
def D:=E oD (k 128)
def W:=L (m (-4) (k 128)) v14
def cA:=L (a (s oP (m 18 v10)) (m 10 v5)) v9
def bf:=L (a v2 (m 3 v5)) v15
def fu:=L v7 qd
def eV:=L (s (a (s oP (m 40 v4)) (m 10 v15)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def bC:=L v15 (a (a (m 2 v4) v0) z1)
def M:=L (a v2 v5) z1
def bi:=L (a (a v6 v0) v2) z1
def j2:=L v3 (s v15 (m 2 v7))
def h:=L (m 2 v5) v10
def j8:=L (s oK (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def j9:=L (s oK (m 20 (s (a v15 (k 3)) (m 4 v7)))) (m 2 v9)
def bP:=L z0 v15
def z:=L v10 z0
def ja:=L (a v4 (m 2 v7)) q7
def jb:=L (s oK (m 20 (a (s (m 3 v4) q7) (k 3)))) (m 2 v9)
def ds:=L v6 v4
def bZ:=L (s oK (m 10 (a (s (s (m 7 v15) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def I:=L v2 z0
def d0:=L v3 (k 35)
def dt:=L v9 (k 479)
def gC:=L v4 z0
def A:=L v6 z1
def em:=L v0 z0
def fv:=L oV v4
def e0:=L oV v0
def cK:=L (a v6 v5) qd
def l1:=L v15 (a z1 (s v15 v16))
def l2:=L (s v15 v16) (m 2 z0)
def l3:=L (s v15 v16) (a (m 2 v4) (m 2 v0))
def eW:=L (a (k 479) z1) v9
def l4:=L v15 (k 2)
def l5:=L (m 2 oV) (s v15 v16)
def hT:=L (a (k 2) z1) v15
def gD:=L v3 (k 34)
def gE:=L (a (k 34) z1) v3
def gF:=L (a (k 35) z1) v3
def cj:=E v2 z1
def eX:=E v15 z1
def bb:=L v5 z0
def jc:=E v6 z0
def jd:=L (k 2) v4
def hU:=L (s oK (m 20 (a (s (s (m 3 v15) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def ck:=E oD oM
def cl:=L (m (-8) (k 128)) v14
def cC:=L (s (m 5 oU) (m 40 v4)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def bD:=L v5 z1
def eY:=L oN oD
def cL:=L q8 v14
def cr:=L v5 (a v3 v0)
def hV:=L (m 2 v2) (a v3 v0)
def gG:=L oD (n (k 128))
def l6:=L (m 3 oD) v14
def bh:=T (a (a (a (a (a q0 (m (-5357954) v16)) oT) (m 508031 v12)) (m 100735 v13)) (m 335964 v14)) z0
def fw:=L (n v0) v3
def cD:=L (s v16 (k 128)) v8
def bl:=L (k 128) v16
def q:=L (a v0 v2) v6
def eZ:=L (a (s (m 5 oU) (m 40 v4)) (k 66)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def fx:=L (a q8 (m 3 oD)) v14
def l7:=L (s qe v0) v4
def l8:=L oW (m 2 (k 127))
def du:=T (a (a (a (a (a q0 (m (-5357954) v15)) oT) (m 508031 v12)) (m 100735 v13)) (m 335964 v14)) z0
def bw:=L (s v15 (k 128)) v8
def b3:=L (k 128) v15
def hW:=L (m 2 (a (k 127) z1)) oW
def l9:=L oD (m 128 (n (k 49)))
def la:=L (m 128 (a (n (k 49)) z1)) oD
def gH:=L oD z0
def hX:=L (a qe v15) (a v7 v4)
def eb:=L (s q7 v0) v4
def lb:=L oM (m 4 (a qa v2))
def lc:=L (m 4 (a qa v2)) (k 128)
def jf:=L v6 (s (a (s (s (a (s (m 2 v3) v7) (m 4 v0)) (m 4 v2)) v1) v4) v7)
def dT:=L v15 v4
def bX:=L (a (k 128) v6) v4
def gj:=L oM oD
def iw:=L (s (m 3 oD) (m 15 (k 128))) v14
def cP:=L v7 v4
def gk:=L (m 5 (k 128)) oD
def bt:=L (m 7 (k 128)) oD
def b8:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def eJ:=L (n (k 128)) v13
def jg:=L v17 (k 128)
def hB:=L (m (-5) (k 128)) v14
def ec:=L (m 4 (s (s (a v15 qe) v7) v4)) v17
def gl:=L v16 (k 128)
def ed:=L (s (m 4 v15) (m 2 qd)) v16
def jh:=L v17 oM
def ee:=L oM v12
def eK:=L oM v14
def gm:=L v16 oM
def ji:=L v17 oN
def hC:=L (k 128) v13
def fj:=L (m 9 (k 128)) v14
def gn:=L v16 oN
def ef:=L (m 2 v2) v4
def b2:=E v15 (k 128)
def jj:=L q2 v12
def jk:=L oN v13
def jl:=L (s v17 (k 128)) v12
def jm:=L oM v16
def jn:=L (a oX (m 3 v17)) v14
def jo:=L (s v16 (k 128)) v12
def jp:=L (s v16 oM) v13
def go:=L oM v15
def jq:=L (a oX (m 3 v16)) v14
def eg:=L oR (s (m 2 v3) v5)
def eL:=L (k 128) v7
def jr:=L (a v4 z1) v5
def eM:=E v5 (s (a (m 2 v7) v6) v4)
def ld:=E (m 4 (a q9 v5)) (m 0 (k 128))
def lf:=E (m 4 (a q9 v5)) (m 1 (k 128))
def gp:=L (a v4 z1) v7
def V:=E v7 (s (a qe v15) v4)
def js:=L (m (-9) (k 128)) v14
def fk:=E (m 4 (a q9 v5)) oN
def lg:=L v3 (k 69)
def lh:=L z0 v7
def jt:=L (k 128) v8
def li:=L (a v5 v1) (a (a (s (s (a (s (m 2 v3) v6) (m 3 v0)) (m 4 v2)) v1) v7) v0)
def lj:=E v6 (s (a (m 2 v8) v7) v4)
def lk:=E (m 4 (a q9 v6)) oN
def ll:=L (s v4 v5) (m 2 (k 57))
def bN:=E oD oN
def eh:=L (m (-6) (k 128)) v14
def hD:=L (a (k 69) z1) v3
def eN:=L (m 2 (a (k 57) z1)) oW
def hE:=L v7 (k 141)
def hF:=L (a (k 141) z1) v7
def dm:=L (k 2) v10
def fl:=L (k 3) v15
def gq:=E oD q2
def ei:=L oX v14
def bB:=E oD (m 5 (k 128))
def cQ:=L (m 0 (k 128)) v14
def hG:=L v4 (k 89)
def bj:=E v16 (k 128)
def dV:=L (a (k 89) z1) v4
def ju:=L v15 z0
def ix:=L oV v15
def gr:=L v3 (k 83)
def hH:=L (a (k 83) z1) v3
def bu:=G (m 2 (s (m 3 v4) qe)) (a (m 3 (s v15 v0)) v6)
def b1:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def be:=E oD (m 6 (k 128))
def dW:=L (s q3 (m 20 (s oO v15))) (m 2 v9)
def fm:=L oW (m 2 (k 42))
def eO:=L z0 (s (a (s (m 2 v4) v7) v6) v15)
def bK:=L (m 2 (a (k 42) z1)) oW
def hI:=L v9 (k 399)
def hJ:=L (a (k 399) z1) v9
def eP:=L v3 z1
def jv:=L (k 128) v5
def hK:=G (m 2 (s (m 3 v2) (m 2 v5))) (a (m 3 (s v4 v0)) v3)
def hL:=L (k 2) (s (a (m 3 v3) v1) (m 2 v0))
def dX:=L v1 z0
def lm:=L (s v2 v3) (m 2 (k 42))
def hM:=L (k 2) oS
def gs:=L (s q3 (m 20 oS)) (m 2 v9)
def iy:=L v4 (s (a (m 2 v2) v0) (m 4 v1))
def ln:=L (s (a (a (s (m 2 v2) v4) z1) v3) v5) (s (a (m 3 v3) v1) (m 2 v0))
def iz:=E v1 z1
def jx:=E v5 z1
def gu:=L (s oO v15) z0
def gv:=L (s (s (a oP (m 35 v6)) (k 25)) (m 21 v0)) v9
def gw:=L (m 5 v7) (a (a (s (a (m 4 v16) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def d6:=L (m 8 (k 128)) oD
def jy:=E v16 oM
def jz:=E v8 v16
def jA:=E v16 oN
def jB:=L qe (m 3 v8)
def jC:=L q2 v16
def fo:=L q2 v8
def bO:=T (a (a (a (a (a (a oG (m 252514 v9)) (m 1686142 v10)) oT) (m 522945 v12)) (m 335806 v13)) (m 241930 v14)) z0
def iA:=L (k 2) v0
def jD:=L v7 z0
def bg:=T (a (a (a (a (a q1 (m (-5276515) v16)) oT) (m 522945 v12)) (m 335806 v13)) (m 241930 v14)) z0
def dn:=T (a (a (a (a (a q1 (m (-5276515) v15)) oT) (m 522945 v12)) (m 335806 v13)) (m 241930 v14)) z0
def lp:=L (s v17 oM) v13
def lr:=L (a v0 v2) v5
def ls:=E (m 4 (a q9 v6)) (m 5 (k 128))
def fp:=L oV v6
def lu:=L v10 (k 40)
def lv:=L (a (k 40) z1) v10
def lw:=L z0 v3
def lx:=E v4 (s (a (m 2 v8) v7) v1)
def ly:=E v8 (k 128)
def lz:=E (m 4 (a qa v4)) (m 6 (k 128))
def lA:=L (a (s (m 5 (a (a (s (m 8 v0) (m 4 v4)) v7) v3)) (m 18 v6)) (m 10 v2)) v5
def lC:=L (m 2 (a (k 42) z1)) (s v1 v3)
def lD:=L v6 (k 39)
def lE:=L v5 (k 144)
def lF:=L v7 z1
def jE:=L v10 (k 39)
def lG:=L (a z1 z1) v15
def lH:=L (a (k 144) z1) v9
def jF:=L v3 (k 106)
def jG:=L (a (k 106) z1) v3
def lI:=L (a (k 39) z1) v10
def lK:=L qb (m 4 (k 9))
def lL:=L (m 4 (a (k 9) z1)) qb
def cg:=T (a (a (a (a (a oH (m 249928 v9)) (m 2052059 v10)) (m 486639 v11)) (m 333924 v12)) (m 239967 v13)) z0
def y:=L v1 v0
def iB:=E (a q9 v7) z0
def l:=L (n (k 128)) v11
def g:=L (m (-2) (k 128)) v12
def bk:=L (a (a oU v14) v6) v9
def N:=L (m (-4) (k 128)) v13
def bY:=L (a (s oQ (m 18 v10)) (m 10 v5)) v9
def B:=L (a v2 (m 3 v5)) v14
def eQ:=L (s (a (s oQ (m 40 v4)) (m 10 v14)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def bL:=L v14 (a (a (m 2 v4) v0) z1)
def iC:=L v3 (s v14 (m 2 v7))
def iD:=L (s oL (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def iE:=L (s oL (m 20 (s (a v14 (k 3)) (m 4 v7)))) (m 2 v9)
def iF:=L (a v4 (m 2 v7)) (m 2 v14)
def iG:=L (s oL (m 20 (a (s (m 3 v4) (m 2 v14)) (k 3)))) (m 2 v9)
def cR:=L (s oL (m 10 (a (s (s (m 7 v14) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def gx:=L (a v0 v1) z1
def lM:=E (m 4 (a (s v2 v3) v5)) (k 128)
def lN:=L (s (s (s (s qc (m 42 v0)) (k 16)) (m 15 v7)) (m 10 (a (s (s (m 7 v7) (m 12 v5)) (m 4 v3)) (k 3)))) (m 2 v6)
def lO:=L v2 (k 35)
def lP:=L v6 (k 479)
def lQ:=E v7 z1
def lR:=L (k 2) v3
def iH:=L (s oL (m 20 (a (s (s (m 3 v14) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def ch:=L (m (-8) (k 128)) v13
def bV:=L q8 v13
def iI:=L (m 3 oD) v13
def bc:=T (a (a (a (a q5 (m (-5107979) v15)) (m 486639 v11)) (m 333924 v12)) (m 239967 v13)) z0
def d7:=L (a q8 (m 3 oD)) v13
def fq:=L (a q7 v14) (a v7 v4)
def cH:=T (a (a (a (a q5 (m (-5107979) v14)) (m 486639 v11)) (m 333924 v12)) (m 239967 v13)) z0
def dY:=L (s v14 (k 128)) v8
def cz:=L (k 128) v14
def iJ:=L (s (m 2 v14) v0) v4
def iK:=L v14 v4
def hN:=L (s (m 3 oD) (m 15 (k 128))) v13
def fr:=L (m (-5) (k 128)) v13
def cS:=L (m 4 (s (s (a v14 q7) v7) v4)) v16
def iL:=L v15 (k 128)
def cT:=L (s (m 4 v14) (m 2 qd)) v15
def cU:=L oM v11
def fs:=L oM v13
def iM:=L v15 oM
def ft:=L (k 128) v12
def cI:=L (m 9 (k 128)) v13
def iN:=L v15 oN
def iO:=E v3 (s v4 v7)
def cJ:=E v14 (k 128)
def eR:=L q2 v11
def eS:=L oN v12
def lS:=L oR (s (m 2 v3) v4)
def lT:=L v3 z0
def lU:=L oV v7
def lV:=L oV v3
def lW:=L z1 v5
def iP:=L v1 z1
def lX:=L qa (m 2 z0)
def lY:=L (m 2 oV) oW
def iQ:=L (s v16 (k 128)) v11
def jH:=L (s v16 oM) v12
def iR:=L (a oX (m 3 v16)) v13
def iS:=L (s v15 (k 128)) v11
def iT:=L (s v15 oM) v12
def iU:=L (a oX (m 3 v15)) v13
def cV:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v14) v0)
def x:=E v7 (s (a q7 v14) v4)
def iV:=L (m (-9) (k 128)) v13
def hP:=L v4 (k 115)
def lZ:=L v4 (k 114)
def cW:=L (m (-6) (k 128)) v13
def o0:=L (a (k 114) z1) v4
def iW:=L v14 z0
def o1:=L (s v6 v7) v6
def o2:=E v5 (s (a (m 2 v8) v6) v4)
def o3:=L (m 2 oV) (s v6 v7)
def o4:=L (k 3) v6
def o5:=L (a (k 115) z1) v0
def o6:=L qa (m 2 (k 57))
def eT:=L (k 3) v14
def o7:=L (k 128) v4
def o8:=E v2 (s (a (m 2 v4) v3) v1)
def o9:=E (m 4 (a qa v2)) oN
def oa:=E v3 z1
def ob:=L (k 4) (s (m 2 v0) v2)
def oc:=L v1 (k 116)
def ej:=E v14 z1
def od:=L (a (k 116) z1) v4
def b6:=L oX v13
def cB:=L (m 0 (k 128)) v13
def oe:=L oW (m 2 (k 44))
def og:=L (m 2 (a (k 44) z1)) oW
def bd:=G (m 2 (s (m 3 v4) q7)) (a (m 3 (s v14 v0)) v6)
def cX:=L z0 (s (a (s (m 2 v4) v7) v6) v14)
def eU:=L oS (s oO v14)
def bM:=L (s q4 (m 20 (s oO v14))) (m 2 v9)
def oh:=L v9 (k 373)
def jI:=L (a (k 373) z1) v9
def jJ:=L oV v1
def oi:=L v2 (k 85)
def oj:=L (a (k 85) z1) v0
def ol:=L qa (m 2 (k 42))
def ek:=L (m 5 v7) (a (a (s (a (m 4 v15) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def dp:=L (s q4 (m 20 oS)) (m 2 v9)
def cY:=L (s oO v14) z0
def cZ:=L (s (s (a oQ (m 35 v6)) (k 25)) (m 21 v0)) v9
def bm:=E v15 oM
def bn:=E v8 v15
def iX:=L oD (m 9 (k 128))
def iY:=E oD (m 10 (k 128))
def bQ:=L (m 11 (k 128)) oD
def jK:=E v5 oM
def om:=L (s v2 v3) (m 2 (k 84))
def hQ:=G (m 2 (s (m 3 v2) (m 2 v6))) (a (m 3 (s v5 v0)) v3)
def gy:=E v4 (s (a (m 2 v6) v5) v2)
def gz:=E v6 oM
def oo:=L (m 11 (k 128)) (m 4 (a (s v1 v2) v4))
def jL:=L z0 (s (a (s (m 2 v2) v4) v3) v5)
def op:=L v1 (k 181)
def jM:=L (m 2 (a (k 84) z1)) oW
def el:=L (a (k 181) z1) v3
def jN:=L v9 (k 194)
def hR:=L (a (k 194) z1) v9
def iZ:=L v4 z1
def oq:=G (m 2 (s (m 3 v3) (m 2 v7))) (a (m 3 (s v6 v0)) v4)
def os:=E v5 (s (a (m 2 v7) v6) v3)
def ot:=E v7 oM
def j0:=L (m 11 (k 128)) (m 4 (a (s v2 v3) v5))
def ou:=L (k 2) q6
def ov:=L v2 (k 181)
def jO:=E v5 (s (a (m 2 v8) v7) v3)
def jP:=E v8 oM
def jQ:=L (s (a (a (s (m 2 v3) v5) z1) v4) v7) q6
def jR:=L (s (s (s (s (a qc (m 15 v4)) (m 42 v0)) (k 31)) (m 15 v7)) (m 20 q6)) (m 2 v6)
def jS:=L (a (k 181) z1) v2
def ow:=L v6 (k 192)
def jT:=L v5 (k 341)
def ox:=L (a (k 341) z1) v4
def jU:=L (s v2 v3) (m 2 (k 85))
def gA:=L (m 2 (a (k 85) z1)) oW
def j1:=L v2 (k 170)
def oy:=L v6 (k 194)
def jV:=E v14 oM
def jW:=E v8 v14
def gB:=L (a (k 170) z1) v4
def jX:=L v7 (k 341)
def jY:=L (a (k 192) z1) v9
def jZ:=L (a (k 341) z1) v7
def dq:=E v15 oN
def dr:=L q7 (m 3 v8)
def j3:=L oD (m 15 (k 128))
def j4:=E oD (m 16 (k 128))
def j5:=L (m 17 (k 128)) oD
def hS:=L q2 v15
def cq:=T (a (a (a (a (a oI (m 251356 v9)) (m 2006372 v10)) (m 479744 v11)) (m 78497 v12)) (m 342609 v13)) z0
def l0:=L (s (m 2 v7) (m 2 v0)) v14
def b4:=T (a (a (a (a oY (m (-5237895) v15)) (m 479744 v11)) (m 78497 v12)) (m 342609 v13)) z0
def dZ:=T (a (a (a (a oY (m (-5237895) v14)) (m 479744 v11)) (m 78497 v12)) (m 342609 v13)) z0
def j6:=L oV v14
def ci:=T (a (a (a (a (a oJ (m 249874 v9)) (m 2053796 v10)) (m 488341 v11)) (m 304742 v12)) (m 248558 v13)) z0
def b7:=T (a (a (a (a oZ (m (-5104558) v15)) (m 488341 v11)) (m 304742 v12)) (m 248558 v13)) z0
def d8:=T (a (a (a (a oZ (m (-5104558) v14)) (m 488341 v11)) (m 304742 v12)) (m 248558 v13)) z0
def oz:=L (a v0 v1) v3
def j7:=L oW (m 2 (k 85))
def oA:=L qb (m 4 (k 4))
def oB:=L (m 4 (a (k 4) z1)) qb
def oC:=L (k 2) (s (a (m 3 v2) v1) (m 2 v0))
def bo:Int:=300000000
def bp:Int:=300000100
def bq:Int:=600000000
def br:Int:=600000200
def bx:Int:=1045890
def bz:Int:=483860
def bA:Int:=671612
def bF:Int:=1439802
def bG:Int:=2003544
def bH:Int:=2919834
def bI:Int:=505028
def bR:Int:=1343856
def bS:Int:=2032124
def bT:Int:=402940
def bU:Int:=791988
def bW:Int:=2311476
def ca:Int:=1800000000
def cb:Int:=1800000600
def cc:Int:=3372284
def cd:Int:=479934
def ce:Int:=667848
def cf:Int:=973278
def cm:Int:=1218968
def cn:Int:=1953364
def co:Int:=883396
def cp:Int:=994232
def cs:Int:=1217084
def ct:Int:=1499568
def cu:Int:=1733598
def cv:Int:=2982696
def cw:Int:=3656904
def cx:Int:=577866
def cy:Int:=5860092
def cE:Int:=1778512
def cF:Int:=499856
def cG:Int:=770492
def cM:Int:=503304
def cN:Int:=900000000
def cO:Int:=900000300
def d1:Int:=1343224
def d2:Int:=13662072
def d3:Int:=3651252
def d4:Int:=967720
def d5:Int:=999496
def da:Int:=1208820
def db:Int:=1256780
def dc:Int:=2091780
def dd:Int:=249928
def de:Int:=26314868
def df:Int:=27892359
def dg:Int:=4031568
def dh:Int:=502712
def di:Int:=5335536
def dj:Int:=6096372
def dk:Int:=8183284
def dl:Int:=960876
def dv:Int:=10031860
def dw:Int:=1006608
def dx:Int:=1010056
def dy:Int:=1027827
def dz:Int:=114376
def dA:Int:=12312354
def dB:Int:=1439232
def dC:Int:=1509912
def dD:Int:=156994
def dE:Int:=1713045
def dF:Int:=235491
def dG:Int:=2398720
def dH:Int:=2998488
def dI:Int:=342609
def dJ:Int:=392485
def dK:Int:=4104118
def dL:Int:=479744
def dM:Int:=480438
def dN:Int:=499748
def dO:Int:=6595547
def dP:Int:=685218
def dQ:Int:=78497
def dR:Int:=8215184
def dS:Int:=959488
def e1:=-8797757
def e2:Int:=131574340
def e3:Int:=14284024
def e4:Int:=19786641
def e5:Int:=252514
def e6:Int:=26928653
def e7:Int:=62745111
def e8:Int:=6744568
def e9:Int:=6972482
def ea:Int:=80785959
def en:=-27892359
def eo:Int:=10557207
def ep:Int:=1441314
def er:Int:=1451580
def es:Int:=1499244
def et:Int:=1508136
def eu:Int:=1515084
def ev:Int:=1521959
def ew:Int:=18816618
def ey:Int:=2006372
def ez:Int:=2014836
def eA:Int:=2375964
def eB:Int:=251356
def eC:Int:=3137670
def eD:Int:=343128
def eE:Int:=43366470
def eF:Int:=4538091
def eG:Int:=5503234
def eH:Int:=7038138
def eI:Int:=749784
def f0:=-4597951
def f1:Int:=12322776
def f2:Int:=13191094
def f3:Int:=1491348
def f4:Int:=14992440
def f5:Int:=1766792
def f6:Int:=1828452
def f7:Int:=20594028
def f8:Int:=2402190
def f9:Int:=250685172
def fa:Int:=27541885
def fb:Int:=2930046
def fc:Int:=33252262
def fd:Int:=40338012
def fe:Int:=42431781
def ff:Int:=5508377
def fg:Int:=5812442
def fh:Int:=6831036
def fi:Int:=7474287
def fy:=-9170645
def fz:Int:=1016062
def fA:Int:=10498567
def fB:Int:=11730230
def fC:Int:=123227760
def fD:Int:=136964908
def fE:Int:=144554900
def fF:Int:=14913480
def fG:Int:=16162129
def fH:Int:=173320740
def fI:Int:=1792219
def fJ:Int:=18284520
def fK:Int:=1889882
def fL:Int:=191129756
def fM:Int:=1915087
def fN:Int:=201470
def fO:Int:=2055654
def fP:Int:=232428912
def fQ:Int:=24577602
def fR:Int:=2491429
def fS:Int:=2667768
def fT:Int:=26892008
def fU:Int:=28287854
def fV:Int:=2878464
def fW:Int:=28910980
def fX:Int:=2903160
def fY:Int:=29300460
def fZ:Int:=3019824
def g0:Int:=328037604
def g1:Int:=39472302
def g2:Int:=4029672
def g3:Int:=4111308
def g4:Int:=470982
def g5:Int:=5033040
def g6:Int:=5300376
def g7:Int:=5756928
def g8:Int:=6275340
def g9:Int:=66151143
def ga:Int:=671928
def gb:Int:=754068
def gc:Int:=757542
def gd:Int:=7843240
def gf:Int:=8371436
def gg:Int:=9254832
def gh:Int:=9297453
def gi:Int:=941964
def gI:=-11016754
def gJ:=-2215536
def gK:Int:=10693869
def gL:Int:=11016754
def gM:Int:=11294151
def gN:Int:=12274926
def gO:Int:=12482133
def gP:Int:=12519495
def gQ:Int:=13157434
def gR:Int:=1372512
def gS:Int:=13944964
def gT:Int:=14531105
def gU:Int:=14826750
def gV:Int:=14948574
def gW:Int:=15099120
def gX:Int:=157403754
def gY:Int:=16200000000
def gZ:Int:=16200005400
def h0:Int:=17332074
def h1:Int:=17458356
def h2:Int:=2015784
def h3:Int:=2052059
def h4:Int:=2112907
def h5:Int:=21165908
def h6:Int:=24645552
def h7:Int:=26844264
def h8:Int:=27672116
def h9:Int:=2882628
def ha:Int:=3000000000
def hb:Int:=3000001000
def hc:Int:=3048186
def hd:Int:=32861268
def he:Int:=32912136
def hf:Int:=3458752
def hg:Int:=3835024
def hh:Int:=39467708
def hi:Int:=4063776
def hj:Int:=41759142
def hk:Int:=450000000
def hl:Int:=45000000000
def hm:Int:=450000150
def hn:Int:=45000015000
def ho:Int:=4942250
def hp:Int:=52740828
def hq:Int:=5765256
def hr:Int:=58161172
def hs:Int:=6777945
def ht:Int:=7048777
def hu:Int:=7549560
def hv:Int:=81747932
def hw:Int:=83561724
def hx:Int:=8611792
def hy:Int:=9000000000
def hz:Int:=9000003000
def hA:Int:=9769990
def hY:=-107568032
def hZ:=-113151416
def i0:=-322704096
def i1:=-4630485
def i2:=-5335536
def i3:=-770492
def i4:Int:=106623824
def i5:Int:=110093576
def i6:Int:=110536320
def i7:Int:=112810694
def i8:Int:=122682552
def i9:Int:=123123540
def ia:Int:=127872300
def ib:Int:=131910940
def ic:Int:=132229068
def ie:Int:=132543969
def ig:Int:=136562488
def ih:Int:=139839080
def ii:Int:=160881336
def ij:Int:=164018802
def ik:Int:=191232896
def il:Int:=215141507
def im:Int:=245243796
def io:Int:=327738444
def ip:Int:=363145369
def iq:Int:=4500000000
def ir:Int:=4500001500
def it:Int:=5400000000
def iu:Int:=5400001800
def iv:Int:=824214600
def je:=-650382365
@[reducible] def c0:List FQ.C:=[p [em,iA] [1,1],p [iA,em] [1,1]]
@[reducible] def c1:List FQ.C:=[p [iP,iA,lX] [1,1,1],p [iP,o5,o6] [1,1,1],p [iP,oj,ol] [1,1,1]]
@[reducible] def c2:List FQ.C:=[p [lb,lc] [1,1],p [d,oC,dX,I] [2,1,1,3]]
@[reducible] def c3:List FQ.C:=[p [o,b,lS,fv,em,lT] [4,1,1,1,3,2],p [o7,o8,o9,oa,ob,oc] [12,-6,1,-6,2,10]]
@[reducible] def c4:List FQ.C:=[p [eP,bv,jv,hK,hL,dX,lm] [19,6,8,2,3,3,12],p [eP,d,iy,ln,iz,jx] [2,1,1,1,-3,1],p [eP,bv,jv,hK,hL,dX,oi] [7,6,8,2,3,3,12],p [eP,b,gx,bv,hK,jK,om] [5,3,3,3,1,-4,6],p [b,gx,bv,oz,hK,jK,j1] [3,2,3,1,1,-4,6]]
@[reducible] def c5:List FQ.C:=[p [o,b,jw,lr,ls,dV,gr,bb] [28,4,4,12,-1,4,12,12],p [J,hQ,gy,gz,oo,jL,op,em] [4,8,28,24,9,8,36,24],p [eP,hQ,gy,gz,hL,dX,ox,jU] [13,2,6,4,3,3,6,6],p [eP,J,hQ,gy,iy,gz,hL,j1] [29,24,7,-3,3,-34,12,51],p [b,gx,J,hQ,gy,gz,jL,j1] [3,3,5,1,-1,-6,1,9],p [eP,gx,gy,iy,gz,jU,iz,jx] [3,1,-1,1,-2,3,-5,-1]]
@[reducible] def c6:List FQ.C:=[p [J,o,ba,b,jw,lo,lq,lB,lJ] [1,51,43,2,2,1,4,-1,1],p [o,ba,j,b,eg,eL,jr,eM,ld] [14,6,1,2,2,2,5,-1,1],p [o,ba,j,b,eg,eL,jr,eM,lf] [14,6,1,2,2,2,5,-1,1],p [o,ba,j,b,eg,eL,eM,fk,lg] [56,24,4,8,8,8,-4,-1,20],p [bv,gx,lM,lN,lO,lP,iz,lQ,lR] [5,42,-25,1,60,2,-42,80,140],p [o,j,b,eg,eL,eM,fk,hP,em] [8,6,2,2,12,-6,1,10,6],p [o,ba,j,b,eg,eL,eM,fk,lZ] [14,6,6,2,2,12,-6,1,10],p [o,ba,b,eg,eL,eM,fk,hP,fp] [14,6,2,2,12,-6,1,10,6],p [o,ba,b,eg,eL,eM,fk,hP,o4] [14,6,2,2,12,-6,1,10,6],p [iZ,oq,os,ot,j0,ou,dX,ov] [14,4,12,8,3,6,6,12]]
@[reducible] def c7:List FQ.C:=[p [bD,o,lh,b,jt,li,lj,lk,ll,em] [8,8,4,4,12,2,-6,1,10,8],p [lw,o,lx,ly,lz,lA,lC,lD,lE,lF] [105,10,60,120,-10,1,100,18,1,55],p [o,ba,b,eg,o1,jt,o2,fk,hP,o3] [14,6,2,2,6,12,-6,1,10,6],p [iZ,jO,jP,j0,jQ,jR,dX,jS,ow,jT] [168,-44,-88,9,4,4,84,124,8,164],p [iZ,jO,jP,j0,jQ,jR,dX,jS,jT,oy] [168,-44,-88,9,4,4,84,124,164,8]]
@[reducible] def c8:List FQ.C:=[p [cg,c,d,y,i,e,J,cK,b0,b5,dU,iB,f,U,bJ] [2,cG,10269223,cx,cF,dK,2340909,10847789,2342107,e3,1198,-8523622,cf,ce,cd],p [cg,c,l,g,A,d,y,e,J,bi,b0,D,N,eW,gE] [2,cG,cf,ce,7412752,42272308,cx,dK,f2,6870074,f2,1439801,cd,cF,e3],p [cg,c,l,g,j,o,y,bD,h,cC,bi,b0,b5,ck,ch] [6,bW,bH,bG,44118004,109208332,cu,25776090,315810,cF,44114410,9581922,72843432,-11392175,bF],p [cg,c,l,g,j,o,y,bD,h,cC,bi,b0,b5,eY,bV] [6,bW,bH,bG,44118004,109208332,cu,25776090,315810,cF,44114410,9581922,72843432,11392175,bF],p [cg,c,l,g,A,d,y,i,h,cr,bi,hV,dU,gG,iI] [4,1540984,1946556,1335696,25647980,45154092,1155732,999712,8208236,9965716,29299860,18602332,26382188,6595545,959868],p [cq,c,d,b,r,i,e,J,cK,b0,b5,iB,f,U,bJ] [2,dl,10908715,229351,599,dh,4012744,3166863,10910611,3166264,13554093,-7668850,dS,dD,dP],p [cq,c,l,g,A,d,b,e,J,bi,b0,D,N,eW,gE] [4,1921752,1918976,313988,16528268,81331548,457504,8025488,28152552,10581116,28152552,2942921,1370436,1005424,27111780],p [cq,c,l,g,A,d,b,r,i,h,cr,bi,dU,gG,iI] [12,hq,g7,gi,25167964,172065940,16382716,15010204,3016272,24076464,36304728,140617844,99467860,17609253,g3],p [ci,c,d,y,i,e,J,cK,b0,b5,dU,iB,f,U,bJ] [1,444628,5118101,304271,249874,2053796,1154793,5422722,1155394,7155857,601,-4172564,488341,304742,248558],p [ci,c,l,g,A,d,y,e,J,bi,b0,D,N,eW,gE] [1,444628,488341,304742,3690188,21162349,304271,2053796,6578717,3465068,6578717,745673,248558,249874,7155857],p [ci,c,l,g,j,o,y,bD,h,cC,bi,b0,b5,ck,ch] [12,di,cy,cw,88401764,218554304,d3,51673572,657648,d5,88394552,18974844,145840044,-22514455,cv],p [ci,c,l,g,j,o,y,bD,h,cC,bi,b0,b5,eY,bV] [12,di,cy,cw,88401764,218554304,d3,51673572,657648,d5,88394552,18974844,145840044,22514455,cv],p [ci,c,l,g,A,d,y,i,h,cr,bi,hV,dU,gG,iI] [4,cE,cn,cm,25923740,44862980,cs,d5,dR,9884500,29012152,18738928,de,6578713,cp]]
@[reducible] def c9:List FQ.C:=[p [bs,c,j,d,b,r,f,i,e,d9,b0,b5,dU,U,bJ,b9] [2,bp,5608576,11117176,496557,100563,bo,cM,4091642,3595080,3632665,12907549,7328308,fz,fN,ga],p [bs,c,t,w,j,o,ba,b,f,bD,h,cC,b0,b5,eY,cL] [4,br,bS,bT,33466180,71752664,28059112,bU,bq,15118932,130420,335536,8778820,46550636,7120077,bR],p [bs,c,t,w,d,b,f,i,h,M,cr,bi,hV,dU,gG,l6] [4,br,bS,bT,37033424,bU,bq,dw,dk,5784652,6759760,21863276,19658716,fW,6036079,bR],p [bO,c,j,d,b,r,f,i,e,d9,b0,b5,dU,U,bJ,b9] [2,bp,5699389,9826119,1370132,486736,bo,bI,cc,3642853,3188183,12637346,7317772,bx,bA,bz],p [bO,c,t,w,d,b,f,i,h,M,cr,bi,hV,dU,gG,l6] [4,br,dc,d1,34501624,f5,bq,dx,e8,6074508,7760500,20252280,20434608,27324144,6831031,d4],p [cg,c,l,g,j,o,bv,b9,y,bk,bi,b0,b5,D,N,bY] [18,6934428,8759502,6010632,133846169,399273275,18792458,12706940,5200794,2446645,38265385,49099628,281039496,-44594725,4319406,h3],p [cg,c,l,g,j,o,ba,b9,y,B,b0,b5,D,N,eQ,bY] [54,20803284,26278506,18031896,289293536,1292562817,173515635,26772836,15602382,40707724,86237298,901837968,-143570755,12958218,2446645,6156177],p [cg,c,l,g,A,d,y,bL,e,J,bi,b0,D,N,eQ,iC] [6,bW,bH,bG,4743296,44976084,cu,65345592,dA,9581922,50601582,fQ,-29603033,bF,cF,72843432],p [cg,c,l,g,j,d,o,bv,y,bL,h,b5,D,N,z,iD] [2,cG,cf,ce,3055424,3123394,20308586,3193974,cx,2499280,dO,29279704,i1,cd,fR,dd],p [cg,c,l,g,A,d,o,y,bL,e,J,b0,b5,D,N,iE] [2,cG,cf,ce,3747722,8121954,11700854,cx,7497840,dK,f2,f2,9285464,i1,cd,dd],p [cg,c,l,g,o,b9,y,e,h,cK,b0,b5,D,N,iF,iG] [2,cG,cf,ce,12954302,2396,cx,388092,3716026,3120998,1319022,21784260,i1,cd,3747722,dd],p [cg,c,l,g,y,bL,ds,h,D,N,z,cR,d0,dt,I,gC] [122,47000012,59369958,40738728,35249826,1416089360,1587403535,402328367,-354700064,29275974,151977169,17701117,190741556,4911018,2028387982,1136769141],p [cg,c,l,g,y,bL,h,bi,D,N,z,cR,d0,dt,I,fv] [254,97852484,123606306,84816696,73388982,5030092320,837634469,3174807070,-1389049123,60951618,316411483,62876154,1958498192,62270596,1048230204,417745858],p [cg,c,l,g,A,d,y,bL,e,J,bi,b0,D,N,cR,gD] [2,cG,cf,ce,1164552,21778212,cx,19994240,dK,3193974,16867194,8192534,-4808399,cd,dd,711656],p [cg,c,l,g,A,d,y,e,J,bi,b0,D,N,eQ,cR,gF] [54,20803284,26278506,18031896,41440024,1007890764,15602382,110811186,86237298,455414238,221198418,40124267,12958218,3998848,eI,580612488],p [cg,c,l,g,A,d,y,bL,e,J,bi,b0,b5,D,N,iH] [2,cG,cf,ce,5451456,11416780,cx,17494960,dK,3193974,8293386,8192534,4286904,i1,cd,dd],p [cH,l,g,A,d,b,r,i,h,M,dY,cz,q,D,bV,iJ] [6,bH,bG,i5,38903038,12550426,e3,ct,dA,gV,bW,79378214,h8,748397,bF,53857306],p [cH,l,g,A,d,ba,b,r,i,h,M,dY,iK,bX,gj,hN] [6,bH,bG,56900552,92760344,h8,12550426,e3,ct,dA,gV,bW,28336398,25520908,3571009,bF],p [cH,c,d,y,i,e,J,cr,cK,iO,cJ,eR,eS,cI,I,jD] [1,385246,3963558,288933,dd,h3,7142012,649,13736910,-4261761,5107979,486639,333924,239967,16626131,7141363],p [cH,c,A,d,y,i,e,iO,cJ,eR,eS,cI,I,lU,bb,lV] [1,385246,13736910,17701117,288933,dd,h3,9475149,5107979,486639,333924,239967,16626131,dO,dO,13737559],p [cH,c,A,b,r,i,e,ds,b8,cJ,eR,eS,cI,I,bb,e0] [3,1155738,14282077,5526816,6393615,eI,6156177,e6,748397,15323937,1459917,1001772,719901,21310345,e4,32544114],p [cH,c,A,d,y,i,cr,d9,iO,cJ,eR,eS,cI,I,lW,dm] [1,385246,13736910,3963558,288933,dd,7142012,dO,2879602,5107979,486639,333924,239967,16626131,13737559,h3],p [cH,c,A,d,b,r,i,e,b8,cJ,eR,eS,cI,cj,bb,lY] [3,1155738,14282077,32544114,5526816,6393615,eI,6156177,748397,15323937,1459917,1001772,719901,21310345,e4,e6],p [cH,c,l,g,A,d,b,r,i,e,cJ,bN,cW,I,bb,eN] [6,bW,bH,bG,28564154,65088228,12550426,e3,ct,dA,30647874,748397,bF,42620690,39573282,53857306],p [cH,l,g,A,d,y,h,jV,jW,b6,z,I,el,gB,jX,hR] [2,cf,ce,27473820,35402234,cx,dO,9445466,i3,cd,fR,fc,8524820,18950298,5759204,cF],p [cq,c,l,g,d,b,bL,h,M,cC,bi,b0,D,N,z,iC] [12,hq,g7,gi,56403388,gR,141660780,18758838,10740636,1005424,141653592,24132216,-56974507,g3,18812550,141660780],p [cq,c,l,g,j,d,o,bv,b,bL,h,b5,D,N,z,iD] [1,dM,dL,dQ,1131531,1860847,9402135,2011018,dz,db,3519069,14318625,gJ,dI,1512697,125678],p [cq,c,l,g,A,d,o,b,bL,e,J,b0,b5,D,N,iE] [1,dM,dL,dQ,1884571,4374407,5883491,dz,3770340,ey,eH,eH,4264385,gJ,dI,125678],p [cq,c,l,g,d,o,b9,b,ds,h,b5,D,N,z,iF,iG] [1,dM,dL,dQ,1859649,4377411,1198,dz,2637611,3519069,10549483,gJ,dI,1512697,1884571,125678],p [cq,c,l,g,b,bL,ds,h,D,N,z,cR,d0,dt,I,gC] [244,117226872,117057536,19153268,27907744,2830017280,3194102016,858652836,-704862219,83596596,369098068,35375216,468694380,9419568,4080059420,2184300664],p [cq,c,l,g,b,bL,h,bi,D,N,z,cR,d0,dt,I,fv] [508,244062504,243709952,39876476,58103008,10080989440,1787687052,6388204032,-2776558233,174045372,768450076,126012368,4117546020,124335888,2106345908,1055126744],p [cq,c,l,g,A,d,b,bL,e,J,bi,b0,D,N,cR,gD] [4,1921752,1918976,313988,3960468,40109164,457504,40216960,8025488,8044072,30689596,18098312,-9624879,1370436,dh,3050940]]
@[reducible] def c10:List FQ.C:=[p [cq,c,l,g,A,d,b,e,J,bi,b0,D,N,cR,eQ,gF] [108,51887304,51812352,8477676,127041116,1927503588,12352608,216688176,217189944,828619092,488654424,81972427,37001772,et,8043392,1124133420],p [cq,c,l,g,A,d,b,bL,e,J,bi,b0,b5,D,N,iH] [1,dM,dL,dQ,2740942,6031596,dz,8797460,ey,2011018,4170749,4524578,1750825,gJ,dI,125678],p [cq,c,l,g,j,o,ba,bv,b9,b,bk,b0,b5,D,N,bY] [9,4323942,4317696,706473,44892164,191561116,16141967,11587759,6274948,1029384,1259018,26655691,136300881,-21178700,3083481,1003186],p [cq,c,l,g,o,b,bk,bD,cC,bi,b0,b5,l0,fu,ck,ch] [6,h9,fV,g4,22920896,686256,3357,23994876,501593,42528868,12126534,28234145,3357,42562675,-10775180,fO],p [cq,c,l,g,j,o,ba,b,bk,bD,cC,b0,b5,l0,eY,bV] [6,h9,fV,g4,33807,108046246,42528868,686256,3357,23994876,501593,12126534,70796820,3357,10775180,fO],p [dZ,l,g,d,b,r,i,e,h,M,dY,cz,q,D,bV,iJ] [2,dS,dD,9036862,4747382,4518630,dh,1752680,2260064,9556148,dl,27674898,fg,341803,dP,18594906],p [dZ,g,d,b,r,i,h,M,dY,cz,q,iK,bX,gj,hN,f] [2,dD,31137128,4747382,4518630,dh,4012744,6050788,dl,5574632,9317802,15089546,3505360,1713851,dP,dS],p [dZ,c,j,d,b,r,i,e,J,d9,b8,ef,cJ,eR,eS,cI] [2,dl,fg,10908715,hi,hg,dh,4012744,7744946,10910611,683606,7684295,10475790,dS,dD,dP],p [dZ,c,l,g,j,d,b,i,e,q,cJ,bN,cW,eN,bb,hE] [1,dM,dL,dQ,749,34409163,dz,eB,ey,16721555,5237895,-958756,dI,13816083,eH,hs],p [dZ,c,l,g,o,b,r,i,e,q,cJ,bN,cW,eN,bb,hF] [5,f8,dG,dJ,68823569,34981792,34409912,db,dv,14791696,26189475,12411176,dE,260591,35190690,69340011],p [ci,c,l,g,j,o,bv,b9,y,bk,bi,b0,b5,D,N,bY] [36,16006608,17580276,10970712,268745338,799932244,37251538,25425832,10953756,4887872,77142752,97878946,562720836,-88410149,8948088,4107592],p [ci,c,l,g,j,o,ba,b9,y,B,b0,b5,D,N,eQ,bY] [108,48019824,hp,he,579029188,2587905860,348737184,53023132,hd,81908828,170773596,1805471436,-284781935,h7,4887872,f1],p [ci,c,l,g,A,d,y,bL,e,J,bi,b0,D,N,eQ,iC] [6,fS,fb,f6,4649948,45058608,1825626,65423802,f1,9487422,50775288,24479862,-29487233,f3,dN,72920022],p [ci,c,l,g,j,d,o,bv,y,bL,h,b5,D,N,z,iD] [4,cE,cn,cm,6171156,6183840,40731648,6324948,cs,4997480,gQ,58608308,fy,cp,ho,dN],p [ci,c,l,g,A,d,o,y,bL,e,J,b0,b5,D,N,iE] [4,cE,cn,cm,7493816,16178800,23396664,cs,f4,dR,de,de,18628468,fy,cp,dN],p [ci,c,l,g,o,b9,y,e,h,cK,b0,b5,D,N,iF,iG] [4,cE,cn,cm,26026232,4808,cs,784710,7430474,6179032,2637444,43620676,fy,cp,7493816,dN],p [ci,c,l,g,y,bL,ds,h,D,N,z,cR,d0,dt,I,gC] [122,54244616,59577602,37178524,37121062,1415782480,1587058301,401301737,-351459919,30324076,150738625,17697281,188822306,4909934,2027945244,1138400447],p [ci,c,l,g,y,bL,h,bi,D,N,z,cR,d0,dt,I,fv] [254,112935512,124038614,77404468,77284834,5029000640,835497059,3174116602,-1382161758,63133732,313832875,62862508,1954162802,62257020,1047998906,413743958],p [ci,c,l,g,A,d,y,bL,e,J,bi,b0,D,N,cR,gD] [1,444628,488341,304742,566763,10917515,304271,9994960,2053796,1581237,8462548,4079977,-2377752,248558,124937,340363],p [ci,c,l,g,A,d,y,e,J,bi,b0,D,N,eQ,cR,gF] [27,12004956,13185207,8228034,20300081,504667065,8215317,55452492,42693399,228488796,110159379,20757856,6711066,1998992,374811,290658999],p [ci,c,l,g,A,d,y,bL,e,J,bi,b0,b5,D,N,iH] [4,cE,cn,cm,10900560,22767016,cs,34982360,dR,6324948,16583176,16319908,8633508,fy,cp,dN],p [d8,l,g,d,b,r,i,e,h,M,dY,cz,q,D,bV,iJ] [12,cy,cw,57244456,24972176,28623428,dH,10329332,14316220,50312164,di,159216904,34664148,fI,cv,107568032],p [d8,l,g,d,b,i,h,M,dY,cz,q,jf,iK,bX,gj,hN] [8,3906728,2437936,142729720,11877546,1998992,16430368,19769000,3557024,11118996,55964160,14311714,48398436,18543014,7155865,1988464],p [d8,c,j,d,b,r,i,e,J,d9,b8,ef,cJ,eR,eS,cI] [6,fS,h0,32534232,gK,gP,es,f1,25607574,32539938,fI,21244078,30627348,fb,f6,f3],p [d8,c,l,g,j,d,y,i,e,q,cJ,bN,cW,eN,bb,hE] [4,cE,cn,cm,3004,137279132,cs,d5,dR,66490008,20418232,-4173165,cp,54938296,de,28623428],p [d8,c,l,g,j,o,b,r,i,e,q,cJ,bN,cW,bb,hF] [4,cE,cn,cm,1153480,53787820,26252064,27469148,d5,dR,10401236,20418232,9561409,cp,de,53784016],p [d8,c,l,o,b,r,i,e,cJ,bB,U,cB,dV,bb,gr,fp] [3,1333884,1465023,22138702,17088739,18001552,749622,6161388,15313674,-2263369,914226,745674,37737703,19736151,32537085,8666037],p [d8,l,g,d,y,h,jV,jW,b6,z,I,el,fp,gB,jX,hR] [2,976682,609484,35394562,608542,6578717,9319860,-889256,497116,2471125,33245004,8346330,5777358,19122818,5965384,dN]]
@[reducible] def c11:List FQ.C:=[p [bs,c,t,w,j,o,ba,bv,b,f,bE,b0,b5,hO,D,W,cA] [36,iu,18289116,3626460,430324440,663032586,62385058,99705540,7127892,it,4967830,109641200,492026684,25426040,-84734533,12094704,4091642],p [bs,c,t,w,j,ba,bv,b,f,bf,b0,b5,fu,D,W,eV,cA] [108,gZ,54867348,10879380,178800101,306383094,111942660,21383676,gY,135892080,125085480,557809293,1190054919,-274074919,36284112,4967830,gN],p [bs,c,t,w,ba,b,f,bC,e,J,M,bi,b0,D,W,eV,j2] [1,150000050,508031,100735,220536,197997,150000000,10379399,2045821,8957885,6763180,335174,4711225,-4689434,335964,83884,11637659],p [bs,c,t,w,j,d,b,f,bC,e,h,b0,b5,fu,D,W,j8] [4,br,bS,bT,19168964,gd,bU,bq,g5,2506614,5676670,8778820,29736900,26879816,e1,bR,cM],p [bs,c,t,w,j,d,bv,b,f,bC,e,J,b0,b5,D,W,j9] [4,br,bS,bT,14135924,17909320,11780696,bU,bq,gW,dk,5349588,17130284,16352396,e1,bR,cM],p [bs,c,t,w,j,d,o,bP,b,f,h,b5,D,W,z,ja,jb] [12,cb,dj,da,89103200,939040,93390856,22590680,eA,ca,eE,147143468,-26393271,dg,ew,11353340,dC],p [bs,c,t,w,b,f,bC,ds,h,D,W,z,bZ,I,d0,dt,gC] [122,18300006100,61979782,12289670,24155634,18300000000,1409992080,578705413,440892445,-354005514,40987608,191302283,17624901,2042443480,251730542,4548258,49418543],p [bs,c,t,w,A,b,f,bC,h,D,W,z,bZ,I,d0,dt,em] [4,br,bS,bT,14635531,bU,bq,115643920,14455490,-33298823,bR,6272206,1445549,66965360,60314464,1884490,105857374],p [bs,c,t,w,b,f,bC,h,bi,D,W,eV,z,bZ,I,fv,e0] [300,hn,152409300,30220500,59399100,hl,2764689930,1084161750,1455731405,je,100789200,fK,470415450,34912977,3566670595,1413367500,2336407715],p [bs,c,t,w,A,b,f,bC,h,bi,D,W,z,bZ,I,hT,gD] [2,bp,fz,fN,9510411,395994,bo,24843385,7227745,162967,-4871349,ga,3136103,251652,33319713,4711225,fK],p [bs,c,t,w,A,d,b,f,bC,h,D,W,z,I,eW,hT,gE] [2,bp,fz,fN,10931638,28022057,395994,bo,7227745,7227745,1419951,ga,3136103,33482680,cM,7227745,13209238],p [bs,c,t,w,A,d,b,f,e,h,cK,D,W,eV,bZ,I,gF] [18,2700000900,9144558,1813230,5613712,97057392,3563946,2700000000,14176098,22648680,84802050,13198979,6047352,1342144,251652,301344120,184312662],p [bs,c,t,w,d,b,f,e,D,W,eV,bZ,cj,eX,bb,jc,jd] [300,hn,152409300,30220500,3645366240,59399100,hl,613746300,je,100789200,fK,34912977,5022402000,2764689930,2168323500,1455731405,6942747360],p [bs,c,t,w,j,d,b,f,bC,e,J,M,b0,b5,D,W,hU] [4,br,bS,bT,5784460,gd,bU,bq,35231280,dk,25481748,16702928,18844900,6286316,e1,bR,cM],p [bs,c,t,w,j,o,ba,bv,b,f,bE,b0,b5,hO,ck,cl,cA] [36,iu,18289116,3626460,430324440,663032586,62385058,99705540,7127892,it,4967830,109641200,492026684,25426040,-84734533,12094704,4091642],p [bs,c,t,w,ba,b,f,bC,e,J,M,cC,bi,b0,ck,cl,j2] [1,150000050,508031,100735,3743664,197997,150000000,11637659,32605,1492209,5337152,83884,3271114,2194705,-4689434,335964,11637659],p [bs,c,t,w,j,d,b,f,bC,e,h,b0,b5,fu,ck,cl,j8] [4,br,bS,bT,19168964,gd,bU,bq,g5,2506614,5676670,8778820,29736900,26879816,e1,bR,cM],p [bs,c,t,w,j,d,bv,b,f,bC,e,J,b0,b5,ck,cl,j9] [4,br,bS,bT,14135924,17909320,11780696,bU,bq,gW,dk,5349588,17130284,16352396,e1,bR,cM],p [bs,c,t,w,j,d,o,bv,b,f,h,b5,ck,cl,z,ja,jb] [4,br,bS,bT,22170840,gd,16069832,11295340,bU,bq,14455490,41517596,e1,bR,6272206,hu,cM],p [bs,c,t,w,d,b,f,bC,e,J,M,cC,bi,b0,ck,cl,bZ] [300,hn,152409300,30220500,843665171,59399100,hl,2793038160,568389132,2722890141,2200550145,fK,108509775,1356671040,je,100789200,34912977],p [bs,c,t,w,j,d,b,f,bC,e,J,M,b0,b5,ck,cl,hU] [4,br,bS,bT,5784460,gd,bU,bq,35231280,dk,25481748,16702928,18844900,6286316,e1,bR,cM],p [du,t,w,A,b,f,e,J,M,cr,bw,b3,q,eZ,fx,hW,l9] [2,fz,fN,3820694,395994,bo,65210,26259736,19453124,23275318,bp,289284192,14029556,167768,ga,4389410,243007],p [du,t,w,d,b,r,f,i,e,h,M,bw,b3,q,D,cL,eb] [12,dj,da,54008680,28794440,26418476,ca,fZ,11336114,13213738,60305464,cb,1962007984,34916712,fM,dg,113151416],p [du,w,d,b,f,i,h,M,bw,b3,q,jf,dT,bX,gj,iw,U] [8,805880,144167200,14793214,1200000000,2013216,16366568,25088824,1200000400,1208650068,56004944,13209238,51513300,19517898,8987951,2687712,4064248],p [du,c,d,bv,b,r,f,i,e,d9,q,b8,ef,b2,jj,jk,fj] [6,cO,61896813,19816107,gO,gM,cN,dC,gN,21683235,h1,fM,15076366,32147724,hc,604410,h2],p [du,c,t,w,j,d,b,f,i,e,q,b2,bN,eh,eN,bb,hE] [4,br,bS,bT,3000,137464964,bU,bq,dw,dk,66965360,21431816,-3764717,bR,55329456,fW,26418476],p [du,c,t,w,o,b,r,f,i,e,q,b2,bN,eh,eN,bb,hF] [20,hb,10160620,2014700,274950928,141427904,137467964,ha,g5,40916420,59905872,107159080,49910397,6719280,1711352,fE,280311512],p [bO,c,t,w,ba,b,f,bC,J,M,cC,bi,b0,D,W,z,j2] [12,cb,g8,g2,53053808,g6,ca,145188684,15053332,66408292,dx,39387768,21369072,-58834597,fX,4007640,145188684],p [bO,c,t,w,j,d,b,f,bC,e,h,b0,b5,fu,D,W,j8] [2,bp,bx,bA,10460571,2605736,co,bo,2525140,102760,3269524,3561512,15762629,13485765,f0,bz,e5],p [bO,c,t,w,j,d,bv,b,f,bC,e,J,b0,b5,D,W,j9] [2,bp,bx,bA,7935431,7656016,5910345,co,bo,7575420,cc,1841382,7751727,9047274,f0,bz,e5],p [bO,c,t,w,j,d,o,bv,b,f,h,b5,D,W,z,ja,jb] [2,bp,bx,bA,12809404,2605736,9747946,4824082,co,bo,fh,21672974,f0,bz,hf,3787710,e5],p [bO,c,t,w,b,f,bC,ds,h,D,W,z,bZ,I,d0,dt,gC] [244,36600012200,127598580,81936664,107774312,36600000000,2790743840,1060967590,833386392,-695014995,59030920,421967744,34884298,4098956244,373156292,8155180,91880766]]
@[reducible] def c12:List FQ.C:=[p [bO,c,t,w,A,b,f,bC,h,D,W,z,bZ,I,d0,dt,em] [20,hb,10458900,6716120,67106220,8833960,ha,546482880,68310360,-156260125,4838600,34587520,fh,335980020,268886620,hx,484543412],p [bO,c,t,w,b,f,bC,h,bi,D,W,z,bZ,I,eV,fv,e0] [300,hn,156883500,100741800,132509400,hl,2887974390,1024655400,1332168715,-684426220,72579000,518812800,36297171,3707531585,1053286,1291768800,2054402245],p [bO,c,t,w,A,b,f,bC,h,bi,D,W,z,bZ,I,hT,gD] [4,br,dc,d1,17270528,f5,bq,49014032,d2,456612,-9722545,d4,6917504,bI,66739392,hx,2106572],p [bO,c,t,w,A,d,b,f,bC,h,D,W,z,I,eW,hT,gE] [4,br,dc,d1,20252280,56106524,f5,bq,d2,d2,2903155,d4,6917504,67196004,dx,d2,28195108],p [bO,c,t,w,A,d,b,f,e,h,cK,D,W,bZ,I,eV,gF] [108,gZ,56478060,36267048,33797132,603600132,47703384,gY,45745776,136357560,465036768,80910325,26128440,eu,1814292108,8080448,1155189756],p [bO,c,t,w,d,b,f,e,cC,D,W,bZ,cj,eX,bb,jc,jd] [300,hn,156883500,100741800,3544904188,132509400,hl,480563736,1053286,-684426220,72579000,36297171,5039700300,2903773680,2061950232,1337435145,7067717580],p [bO,c,t,w,bv,b,f,bC,ds,h,cK,b5,D,W,z,hU,I] [2,bp,bx,bA,3745216,co,bo,17675980,2260840,5528168,2605736,3996994,f0,bz,2155884,e5,25604014],p [bO,c,t,w,d,b,f,e,D,W,hU,cj,eX,bb,jc,jd,jD] [2,bp,bx,bA,24278710,co,bo,cc,f0,bz,e5,33598002,17675980,d2,8863570,47960746,3996994],p [bO,c,t,w,j,o,ba,bv,b,f,bE,bf,b0,b5,D,W,cA] [18,2700000900,9413010,6044508,218624270,342876776,37029554,41685484,7950564,2700000000,2859110,11289820,36113884,262355826,-41234939,4354740,1686142],p [bO,c,t,w,j,o,ba,b,f,bE,bD,cC,b0,b5,hO,ck,cl] [12,cb,g8,g2,110309511,217623646,78080866,g6,ca,500955,31316760,843071,30386262,140179134,500955,-21869486,fX],p [bO,c,t,w,j,ba,b,f,bE,bD,cC,b0,b5,hO,fu,eY,cL] [12,cb,g8,g2,1497688,78080866,g6,ca,500955,31316760,843071,30386262,31367311,500955,108811823,21869486,fX],p [dn,t,w,d,b,r,f,i,e,h,M,bw,b3,q,D,cL,eb] [3,1568835,1007418,14096954,8373871,ht,hk,gc,683458,4374968,11743172,hm,489254375,10458723,415172,725790,fa],p [dn,t,w,d,b,r,f,i,h,M,bw,b3,q,dT,bX,gj,iw] [3,1568835,1007418,43005755,8373871,ht,hk,gc,5058426,10376256,hm,460345574,11825639,26174969,1366916,1762198,725790],p [dn,c,d,b,r,f,i,e,J,d9,cK,q,b8,b2,jj,jk,fj] [3,hm,25840126,7543527,6218433,hk,gc,5058426,22847490,15798713,11743172,22201895,830344,15829545,1568835,1007418,725790],p [dn,c,t,w,j,d,b,f,i,e,q,b2,bN,eh,eN,bb,hE] [2,bp,bx,bA,1134106,68482300,co,bo,bI,cc,33598002,10553030,-2072811,bz,27759626,d2,14097554],p [dn,c,t,w,j,o,b,r,f,i,e,q,b2,bN,eh,bb,hF] [4,br,dc,d1,434682,57352782,29526418,27759626,bq,dx,e8,13510282,21106060,9734191,d4,27324144,55083770],p [dn,c,t,o,b,r,f,i,e,b2,bB,bJ,cQ,dV,bb,gr,fp] [3,hm,1568835,19371593,18767243,17442149,hk,gc,5058426,15829545,-2183171,1007418,725790,37935257,20493108,31180116,10458723],p [bc,l,g,A,d,ba,y,i,e,bk,J,B,cr,bw,b3,d7,eb] [2,cf,ce,27473819,41179338,33252261,cx,499855,dK,1,1092945,1,14284036,cG,16936714,cd,13191090],p [bc,l,g,A,d,o,b9,b,r,i,e,B,bw,b3,gH,d7,fq] [15,7299585,5008860,206053650,81934611,34140622,47808224,58304718,62638713,3748920,30780885,32977735,5778690,90730923,4536804,3599505,ea],p [bc,l,g,A,d,o,b9,b,r,i,e,B,bw,b3,D,bV,fq] [15,7299585,5008860,206053650,81934611,34140622,47808224,58304718,62638713,3748920,30780885,32977735,5778690,90730923,15335319,3599505,ea],p [bc,l,g,A,d,ba,y,bk,h,M,B,bw,dT,bX,cP,gk,N] [2,cf,ce,25227760,49175814,29269116,cx,cF,dK,3483290,cF,cG,9445466,1746204,20282296,3130917,cd],p [bc,l,g,A,d,y,bk,h,M,B,bw,q,dT,bX,cP,bt,bV] [2,cf,ce,54496876,49175814,cx,cF,dK,3483290,cF,cG,29269116,9445466,1746204,20282296,3130917,cd],p [cH,c,A,d,b,r,i,h,M,cz,q,b8,f,t,iL,fr,cT] [6,bW,i5,38903038,11053632,12787230,ct,dA,gV,77066738,h8,1496794,bH,bG,e6,bF,e6],p [cH,c,A,d,b,r,i,h,M,cz,q,b8,iM,cU,U,fs,cT] [6,bW,i5,38903038,11053632,12787230,ct,dA,gV,77066738,h8,1496794,e6,bH,bG,bF,e6],p [cH,c,A,d,b,r,i,h,M,cz,q,b8,iN,cU,ft,cI,cT] [6,bW,i5,38903038,11053632,12787230,ct,dA,gV,77066738,h8,1496794,e6,bH,bG,bF,e6],p [cH,A,d,b,r,i,h,M,cK,dY,b8,ef,iS,iT,eK,iU,cT] [3,34032170,16122770,5526816,6393615,eI,6156177,295727,7178560,1155738,748397,10507309,1459917,1001772,4317369,719901,4621392],p [bc,c,g,A,o,b,i,e,h,B,b3,cV,gp,x,ck,f,iV] [8,3081968,2671392,73915180,19303490,69648736,1999424,2622491,13793981,8392138,47880644,35980100,6431966,-44372238,9465230,3893112,1919736],p [bc,c,l,g,A,y,i,e,J,B,x,b2,bN,cW,e0,o0,iW] [2,cG,cf,ce,27473820,cx,cF,dK,86565692,fc,e3,38784006,-2131205,cd,35402234,hj,47536286],p [bc,c,l,g,A,d,o,b,r,i,bD,b3,x,bN,cW,dm,eT] [5,1926230,2433195,1669620,68684550,27311537,387629,19434906,20879571,1249640,32977735,28317411,-26928653,5111773,1199835,10260295,e6],p [bc,c,l,g,A,d,y,i,e,x,b2,bN,cW,cj,ej,bb,od] [2,cG,cf,ce,27473820,35402234,cx,cF,dK,e3,38784006,-2131205,cd,fc,e3,f2,hj],p [bc,c,A,d,o,b,i,e,h,B,b3,cV,x,gq,f,t,b6] [10,3852460,95609958,12863932,12873422,80628954,2499280,5690101,14830489,12098164,56634822,hj,-53857306,10223546,4866390,3339240,2399670],p [bc,c,l,A,o,b9,b,r,i,e,B,b3,x,bB,U,cB,oe] [6,bW,bH,137044534,57354708,51897134,34246502,35980100,ct,dA,f2,99528582,-65088228,11596435,bG,bF,54623074]]
@[reducible] def c13:List FQ.C:=[p [bc,c,l,A,d,b,r,i,e,J,B,b3,x,bB,U,cB,og] [1,385246,486639,9834584,7803703,3106516,3395449,dd,h3,2537458,3044335,980691,-3044335,632122,333924,239967,3902326],p [bc,c,g,A,ba,y,bk,M,B,bd,x,b1,b2,be,f,N,bY] [162,62409852,54095688,1388225983,427737212,46807146,22019805,290659683,197711207,722790977,2085024184,444331280,2106377058,-401352525,78835518,38874654,18468531],p [bc,c,g,o,ba,y,h,x,b2,be,f,N,z,cX,eU,bM,oh] [30,11557380,10017720,2966381166,2987089346,8667990,98933205,1632113130,3417465630,-641961255,14599170,7199010,37371435,544044200,478075750,60999318,114500796],p [bc,c,g,b9,h,bd,x,b2,be,f,N,z,eU,bM,jI,I,dX] [538,207262348,179651112,3159181052,1774202143,363284504,1816073358,4927101402,-945108505,261811782,129102246,670194401,3513586538,37181436,60098392,5431271940,155445954],p [bc,c,g,A,b9,y,h,bd,x,b2,be,f,N,z,jI,I,jJ] [2,cG,ce,20513963,dO,15100529,dO,6959857,e3,10944578,-2131205,cf,cd,fR,cF,fc,14522663],p [bc,c,g,A,d,y,e,x,b1,b2,be,f,N,bM,cj,ej,bb] [6,bW,bG,82421460,22959512,cu,dA,21087170,51756262,72822214,-13891455,bH,bF,eI,-107268262,13589330,39573282],p [bc,c,g,A,d,y,h,bd,ek,b2,be,f,N,z,dp,I,bK] [30,11557380,10017720,238140754,46850910,8667990,98933205,12496400,87839112,454610218,-69457275,14599170,7199010,37371435,3748920,573762330,135748722],p [bc,c,g,A,o,y,h,q,bd,x,b2,be,f,N,z,cY,cZ] [6,bW,bG,hh,10956,cu,e4,99767742,hr,gX,i7,-21389295,bH,bF,fi,fQ,ct],p [bc,c,g,o,ba,y,h,q,bd,x,b2,be,f,N,z,cY,cZ] [6,bW,bG,10956,hh,cu,e4,60300034,hr,gX,i7,-21389295,bH,bF,fi,fQ,ct],p [bc,c,l,g,A,ba,y,bk,M,B,bd,x,b1,b2,bt,ch,bY] [162,62409852,78835518,54095688,1388225983,427737212,46807146,22019805,290659683,197711207,722790977,2085024184,444331280,2106377058,401352525,38874654,18468531],p [bc,c,l,g,A,o,b9,y,h,x,b1,b2,bt,ch,z,eU,bM] [6,bW,bH,bG,36502436,38389726,9370182,cu,e4,21087170,28796750,72822214,13891455,bF,fi,22959512,eI],p [bc,c,l,g,A,d,y,e,h,M,x,b1,ek,b2,bt,ch,dp] [6,bW,bH,bG,83827810,9370182,cu,2153092,10159262,19254758,-7497840,23874427,14292505,72822214,13891455,bF,eI],p [bc,c,l,g,A,o,y,h,q,bd,x,b2,bt,ch,z,cY,cZ] [6,bW,bH,bG,hh,10956,cu,e4,99767742,hr,gX,i7,21389295,bF,fi,fQ,ct],p [bc,c,l,g,o,ba,y,h,q,bd,x,b2,bt,ch,z,cY,cZ] [6,bW,bH,bG,10956,hh,cu,e4,60300034,hr,gX,i7,21389295,bF,fi,fQ,ct],p [bc,c,l,g,A,y,e,bk,h,B,q,bd,x,b1,b2,bV,d6] [6,bW,bH,bG,72958060,cu,4067469,ct,8244885,7694504,7321730,15285562,39661750,21185138,48829126,bF,9392751],p [bc,l,g,A,d,o,b,i,e,h,B,cV,x,bm,bn,b6,iX] [10,4866390,3339240,95609958,12863932,12873422,80628954,2499280,5690101,14830489,12098164,hj,-53857306,-60487282,-3852460,2399670,10223546],p [bc,g,A,d,o,b,i,e,h,B,cV,x,bm,bn,b6,iY,f] [10,3339240,95609958,12863932,12873422,80628954,2499280,5690101,14830489,12098164,hj,-53857306,-60487282,-3852460,2399670,10223546,4866390],p [bc,l,g,A,ba,y,bk,M,B,bd,x,b1,bm,bn,b6,bQ,bY] [162,78835518,54095688,1388225983,427737212,46807146,22019805,290659683,197711207,722790977,2085024184,444331280,2043967206,-62409852,38874654,401352525,18468531],p [bc,l,g,A,h,x,bm,bn,b6,bQ,z,cX,bM,jM,I,dX,e0] [2,cf,ce,19281286,dO,13390212,36225890,i3,cd,4630485,fR,10890932,dd,19083466,fc,cx,25483124],p [bc,l,g,A,y,h,x,bm,bn,b6,bQ,z,cX,bM,jM,I,jJ] [2,cf,ce,19281286,25483124,dO,13390212,36225890,i3,cd,4630485,fR,10890932,dd,19083466,fc,24905258],p [bc,l,g,A,y,h,x,bm,bn,b6,bQ,z,eU,bM,I,el,jN] [164,79808796,54763536,1944815776,47385012,540834854,771862952,2318254116,-63180344,39354588,113406739,204297178,154018732,61784422,2572666752,2716785164,82580652],p [bc,l,g,A,d,b9,y,h,x,bm,bn,b6,z,eU,I,el,hR] [6,bH,bG,33002456,56787698,32141392,cu,e4,-7431890,13472618,-2311476,bF,fi,24709502,75047284,25574460,ct],p [bc,l,g,A,d,y,e,x,b1,bm,bn,b6,bQ,bM,cj,ej,bb] [6,bH,bG,82421460,22959512,cu,dA,21087170,51756262,70510738,-2311476,bF,13891455,eI,-107268262,13589330,39573282],p [bc,l,g,A,d,y,h,x,ek,bm,bn,b6,z,dp,I,el,gA] [10,4866390,3339240,131613698,108226670,2889330,32977735,-12496400,13257044,75262706,-3852460,2399670,12457145,1249640,191254110,92609700,29226914],p [bc,l,g,A,d,y,h,bd,x,bm,bn,b6,z,I,el,jY,jZ] [2,cf,ce,21157054,16451936,cx,dO,6316766,18950298,22078998,i3,cd,fR,fc,8524820,cF,f2],p [bc,l,g,A,o,y,h,q,bd,x,bm,bn,b6,bQ,z,cY,cZ] [6,bH,bG,hh,10956,cu,e4,99767742,hr,gX,110499218,-2311476,bF,21389295,fi,fQ,ct],p [bc,l,g,A,d,o,b,i,e,h,B,cV,x,dq,dr,b6,j3] [30,14599170,10017720,286829874,38591796,38620266,241886862,7497840,17070303,44491467,36294492,125277426,-161571918,-177609386,3852460,7199010,30670638],p [bc,A,d,o,b,i,e,h,B,cV,x,dq,dr,b6,j4,f,t] [30,286829874,38591796,38620266,241886862,7497840,17070303,44491467,36294492,125277426,-161571918,-177609386,3852460,7199010,30670638,14599170,10017720],p [bc,l,g,A,y,e,bk,h,B,q,bd,x,b1,dq,dr,b6,j5] [6,bH,bG,72958060,cu,4067469,ct,8244885,7694504,7321730,15285562,39661750,21185138,47288142,cG,bF,9392751],p [bc,l,g,A,d,b,i,e,h,B,bd,cV,x,b1,hS,fo,b6] [21,10219419,7012404,225544814,109030017,83443017,5248488,17742252,25350987,29268171,18174991,44755305,-19498503,35214840,4429411,8090166,5039307],p [b4,l,g,A,ba,b9,b,e,bk,J,cr,bw,b3,eZ,d7,eb,l8] [8,3837952,627976,55357247,133772440,ev,915008,12139864,ev,24004188,82264848,3843504,203077268,162963,2740872,120568462,80128974],p [b4,c,l,g,ba,b,bk,J,M,B,cr,q,eZ,d7,hW,b2,l9] [12,hq,g7,gi,25936730,gR,6714,160725532,115594210,6714,141607068,59121006,1003186,g3,24239640,62854740,1517483]]
@[reducible] def c14:List FQ.C:=[p [b4,c,l,g,d,fw,b,e,bk,J,M,B,q,d7,hW,b2,la] [4,1921752,1918976,313988,37166584,39176868,457504,8025488,1005424,3983352,29119632,1005424,36761164,1370436,24130856,20951580,162963],p [b4,l,g,ba,fw,b,e,bk,J,M,B,q,eZ,d7,eb,bm,bn] [8,3837952,627976,28871739,82264848,915008,12139864,ev,24912232,78607015,ev,24771727,162963,2740872,40439488,-42819320,-3843504],p [b4,l,g,ba,b,e,bk,J,M,B,cr,q,eZ,d7,eb,dq,dr] [8,3837952,627976,28871739,915008,12139864,ev,107177080,78607015,ev,82264848,24771727,162963,2740872,40439488,-41538152,1281168],p [b4,l,g,d,ba,fw,b,e,bk,M,B,q,eZ,d7,eb,hS,fo] [8,3837952,627976,24912232,53783971,82264848,915008,12139864,ev,53694783,ev,24771727,162963,2740872,40439488,38975816,3843504],p [b4,l,g,j,d,o,b9,b,r,i,e,B,bw,b3,gH,d7,fq] [5,dG,dJ,gT,26655956,fA,fG,h5,f7,db,dv,fB,f8,31997433,364099,dE,df],p [b4,l,g,j,d,o,b9,b,r,i,e,B,bw,b3,D,bV,fq] [5,dG,dJ,gT,26655956,fA,fG,h5,f7,db,dv,fB,f8,31997433,eG,dE,df],p [b4,l,g,d,ba,b,bk,h,M,B,bw,q,dT,bX,cP,hN,eY] [1,dL,dQ,24094445,9766039,dz,eB,ey,2271326,eB,dM,4432834,4757457,1275257,9794217,dI,2489295],p [b4,l,g,d,b,e,bk,J,M,B,bw,q,dT,bX,cP,gk,N] [1,dL,dQ,14328406,dz,ey,eB,5753295,12037365,eB,dM,4432834,4757457,1275257,9794217,1461468,dI],p [b4,l,g,d,b,e,bk,J,M,B,bw,q,dT,bX,cP,bt,bV] [1,dL,dQ,14328406,dz,ey,eB,5753295,12037365,eB,dM,4432834,4757457,1275257,9794217,1461468,dI],p [dZ,c,d,b,r,i,e,h,M,cz,q,b8,f,t,iL,fr,cT] [2,dl,9036862,hi,hg,dh,1752680,2260064,9556148,26714022,fg,683606,dS,dD,gh,dP,gh],p [dZ,c,d,b,r,i,e,h,M,cz,q,b8,iM,cU,U,fs,cT] [2,dl,9036862,hi,hg,dh,1752680,2260064,9556148,26714022,fg,683606,gh,dS,dD,dP,gh],p [dZ,c,d,b,r,i,e,h,M,cz,q,b8,iN,cU,ft,cI,cT] [2,dl,9036862,hi,hg,dh,1752680,2260064,9556148,26714022,fg,683606,gh,dS,dD,dP,gh],p [dZ,j,d,b,r,i,e,h,d9,dY,b8,ef,iS,iT,eK,iU,cT] [2,fg,10908715,hi,hg,dh,1540945,2471799,4566339,dl,683606,7684295,dS,dD,3173630,dP,3172136],p [b4,c,g,o,b,r,i,e,B,b3,q,cV,gp,x,ck,f,iV] [6,h9,g4,123566871,69505881,13555691,et,12038232,14076276,51989116,45069293,27631967,41187061,-41708243,14841293,fV,fO],p [b4,c,l,g,ba,b9,b,i,h,B,b3,q,x,bN,cW,hD,e0] [6,h9,fV,g4,76841216,15063626,686256,et,12038232,6050788,10801458,17437326,-21114414,9692985,fO,61782084,200404190],p [b4,c,l,g,j,d,b,r,i,bD,M,b3,x,bN,cW,dm,eT] [5,f8,dG,dJ,gT,26655956,h5,f7,db,33959027,1231663,29595243,en,eG,dE,dv,df],p [b4,c,j,d,o,b,r,i,e,B,b3,cV,x,gq,f,t,b6] [5,f8,30693234,10493827,fA,37328037,4431899,db,dv,fB,29595243,fG,en,eG,dG,dJ,dE],p [b4,c,l,o,b,r,i,e,J,B,b3,q,x,bB,U,cB,hG] [6,h9,fV,164753932,41873914,41187658,et,12038232,206457084,82895304,134363238,17437326,-82895304,14841293,g4,fO,82374122],p [b4,c,l,j,d,b,i,e,x,b2,bB,U,cB,dV,I,bb,iW] [1,dM,dL,2906221,17687608,dz,eB,ey,hs,18793785,-958756,dQ,dI,f7,16721555,eH,hs],p [b4,c,l,o,b,r,i,e,b3,q,x,U,cB,dV,bb,j6,gr] [3,ep,dB,40929314,20936957,20593829,gb,6019116,7816447,8718663,-11765066,dF,dy,18178111,21114414,11765066,29682586],p [b4,c,l,j,d,b,i,e,b3,x,bB,U,cB,I,bb,j6,hH] [2,dl,dS,fg,35375216,228752,dh,4012744,3600486,-7038138,3230995,dD,dP,33443110,14076276,eH,f7],p [b4,c,l,j,d,b,r,i,bD,b3,x,bB,U,cB,I,dm,eT] [5,f8,dG,gT,26655956,h5,f7,db,35190690,29595243,en,eG,dJ,dE,1231663,dv,df],p [b4,c,l,d,b,r,i,e,b3,q,x,bB,U,cB,cj,ej,bb] [5,f8,dG,41187061,h5,f7,db,dv,29595243,gT,en,eG,dJ,dE,-13299442,en,35190690],p [b4,c,g,j,d,b,bk,B,q,bd,x,b1,b2,be,f,N,bY] [27,12971826,2119419,14695273,ic,3088152,3777054,53311382,il,ie,ip,45757274,337538027,-63536100,12953088,9250443,3009558],p [b4,c,g,A,o,b9,b,h,bd,b1,b2,be,f,N,z,bM,fm] [3,ep,dF,23683813,91496115,5582541,eD,eo,604067,35415195,13297417,-6646608,dB,dy,eF,377034,33006543],p [b4,c,g,b,h,q,x,b2,be,f,N,z,cX,bM,bK,I,hI] [62,29787156,4866814,7091312,218182278,63910918,900915470,2126580430,-335762542,29744128,21241758,93787214,624595800,27631967,508321016,972825492,39679862],p [b4,c,g,j,d,b,h,x,b2,be,f,N,z,cX,bK,I,hJ] [2,dl,dD,19888718,35375216,228752,eH,hs,24031680,-1917512,dS,dP,3025394,hs,20854221,33443110,dh],p [b4,c,g,d,b,e,q,x,b2,be,f,N,bM,bK,cj,ej,bb] [1,dM,dQ,40936501,dz,ey,28527369,11805065,28848025,gJ,dL,dI,125678,25621148,-11805814,10548285,eH],p [b4,c,g,d,b,h,bd,x,b2,be,f,N,z,hM,dp,I,bK] [9,4323942,706473,47239147,1029384,31671621,46726215,128867625,117971445,-19939824,4317696,3083481,13614273,15245762,1131102,188361797,18099162],p [b4,c,g,j,o,b,h,q,bd,x,b2,be,f,N,z,cY,cZ] [3,ep,dF,30379151,1562982,eD,eo,51727647,29651681,79151649,55410259,-10416948,dB,dy,eF,13573734,gb],p [b4,c,l,g,j,d,b,bk,B,q,bd,x,b1,b2,bt,ch,bY] [27,12971826,12953088,2119419,14695273,ic,3088152,3777054,53311382,il,ie,ip,45757274,337538027,63536100,9250443,3009558],p [b4,c,l,g,j,d,o,b,h,x,b1,b2,bt,ch,z,cX,bM] [3,ep,dB,dF,2694956,17629955,28225099,eD,eo,9794047,19597441,35301779,6646608,dy,eF,6023707,377034]]
@[reducible] def c15:List FQ.C:=[p [b4,c,l,g,d,b,h,q,bd,x,b1,ek,b2,bt,ch,z,dp] [12,hq,g7,gi,51136924,gR,42228828,28806760,1514670,-10537350,50503655,26371439,141207116,26586432,g3,18152364,et],p [b4,c,l,g,j,o,b,h,q,bd,x,b2,bt,ch,z,cY,cZ] [3,ep,dB,dF,30379151,1562982,eD,eo,51727647,29651681,79151649,55410259,10416948,dy,eF,13573734,gb],p [b4,c,l,g,j,d,b,bk,B,q,bd,x,b1,b2,bV,d6,bY] [27,12971826,12953088,2119419,14695273,ic,3088152,3777054,53311382,il,ie,ip,45757274,337538027,9250443,63536100,3009558],p [b4,c,l,g,j,d,o,b,h,x,b1,b2,bV,d6,z,cX,bM] [3,ep,dB,dF,2694956,17629955,28225099,eD,eo,9794047,19597441,35301779,dy,6646608,eF,6023707,377034],p [b4,c,l,g,d,b,h,q,bd,x,b1,ek,b2,bV,d6,z,dp] [12,hq,g7,gi,51136924,gR,42228828,28806760,1514670,-10537350,50503655,26371439,141207116,g3,26586432,18152364,et],p [b4,c,l,g,j,o,b,h,q,bd,x,b2,bV,d6,z,cY,cZ] [3,ep,dB,dF,30379151,1562982,eD,eo,51727647,29651681,79151649,55410259,dy,10416948,eF,13573734,gb],p [b4,l,g,j,d,o,b,r,i,e,B,cV,x,bm,bn,b6,iX] [5,dG,dJ,30693234,10493827,fA,37328037,4431899,db,dv,fB,fG,en,-31997433,-2402190,dE,eG],p [b4,g,j,d,o,b,r,i,e,B,cV,x,bm,bn,b6,iY,f] [5,dJ,30693234,10493827,fA,37328037,4431899,db,dv,fB,fG,en,-31997433,-2402190,dE,eG,dG],p [b4,l,g,j,d,b,bk,B,q,bd,x,b1,bm,bn,b6,bQ,bY] [27,12953088,2119419,14695273,ic,3088152,3777054,53311382,il,ie,ip,45757274,324566201,-12971826,9250443,63536100,3009558],p [b4,l,g,j,d,o,b,h,x,b1,bm,bn,b6,bQ,z,cX,bM] [3,dB,dF,2694956,17629955,28225099,eD,eo,9794047,19597441,33860465,-1441314,dy,6646608,eF,6023707,377034],p [b4,l,g,d,b,h,q,bd,x,b1,ek,bm,bn,b6,bQ,z,dp] [12,g7,gi,51136924,gR,42228828,28806760,1514670,-10537350,50503655,26371439,135441860,-5765256,g3,26586432,18152364,et],p [b4,l,g,j,o,b,h,q,bd,x,bm,bn,b6,bQ,z,cY,cZ] [3,dB,dF,30379151,1562982,eD,eo,51727647,29651681,79151649,53968945,-1441314,dy,10416948,eF,13573734,gb],p [b4,l,g,j,d,o,b,r,i,e,B,cV,x,dq,dr,b6,j3] [5,dG,dJ,30693234,10493827,fA,37328037,4431899,db,dv,fB,fG,en,-31196703,800730,dE,eG],p [b4,j,d,b,r,i,e,J,B,bd,b1,dq,dr,b6,j4,f,t] [72,296532800,523641072,134478930,126243858,18097632,144458784,278818056,261854664,87284888,109280466,4927864,11530512,24667848,-5908503,34541568,5651784],p [b4,l,g,j,b,e,bk,h,B,q,bd,x,b1,dq,dr,b6,j5] [6,fV,g4,27076598,686256,4524975,et,7513257,9067438,6951172,15082308,37687622,21077680,44551630,dl,fO,8768808],p [b4,l,g,j,d,o,b9,b,r,i,e,B,x,b1,hS,fo,b6] [3,dB,dF,8718663,24798748,23909489,892103,6095664,5752536,gb,6019116,eH,-7930241,11006468,146797,ep,dy],p [b7,l,g,d,ba,y,i,e,bk,J,B,cr,bw,b3,q,d7,eb] [1,488341,304742,20585169,13733821,304271,249873,2053796,1,577155,1,7155869,444628,8497496,2888680,248558,6578713],p [b7,l,g,j,d,o,b9,b,r,i,e,B,bw,b3,gH,d7,fq] [60,fY,fJ,fH,g0,fD,fL,fP,f9,f4,fC,e2,26677680,365812392,18004671,fF,322704096],p [b7,l,g,j,d,o,b9,b,r,i,e,B,bw,b3,D,bV,fq] [60,fY,fJ,fH,g0,fD,fL,fP,f9,f4,fC,e2,26677680,365812392,e7,fF,322704096],p [b7,l,g,d,ba,y,bk,h,M,B,bw,q,dT,bX,cP,gk,N] [4,cn,cm,98409248,42373124,cs,d5,dR,6886012,d5,cE,16231376,18639720,3677164,40617380,6172157,cp],p [b7,l,g,d,ba,y,bk,h,M,B,bw,q,dT,bX,cP,bt,bV] [4,cn,cm,98409248,42373124,cs,d5,dR,6886012,d5,cE,16231376,18639720,3677164,40617380,6172157,cp],p [d8,c,d,b,r,i,e,h,M,cz,q,b8,f,t,iL,fr,cT] [6,fS,28622228,gK,gP,es,5164666,7158110,25156082,76940684,h0,fI,fb,f6,fT,f3,fT],p [d8,c,d,b,r,i,e,h,M,cz,q,b8,iM,cU,U,fs,cT] [6,fS,28622228,gK,gP,es,5164666,7158110,25156082,76940684,h0,fI,fT,fb,f6,f3,fT],p [d8,c,d,b,r,i,e,h,M,cz,q,b8,iN,cU,ft,cI,cT] [6,fS,28622228,gK,gP,es,5164666,7158110,25156082,76940684,h0,fI,fT,fb,f6,f3,fT],p [d8,j,d,b,r,i,e,h,d9,dY,b8,ef,iS,iT,eK,iU,cT] [6,h0,32534232,gK,gP,es,6661479,5661297,14074854,fS,fI,21244078,fb,f6,8970588,f3,9232542],p [b7,c,g,o,b9,b,r,i,e,B,b3,q,gp,x,ck,f,iV] [12,di,cw,195752688,54937896,79909672,83560924,dH,h6,de,101250832,34664148,83559724,-81252764,29260967,cy,cv],p [b7,c,l,g,ba,b9,y,i,h,B,b3,q,x,bN,cW,hD,e0] [24,10671072,11720184,7313808,309842752,59175604,7302504,5996976,49291104,19769000,35379816,69328296,-78944604,37632303,5965392,f9,803905792],p [b7,c,l,g,j,d,o,b,r,i,bD,b3,x,bN,cW,dm,eT] [20,8892560,9766820,6094840,57773580,109345868,1796856,77476304,hw,4997480,e2,113044904,hY,20915037,4971160,41075920,107568032],p [b7,c,j,d,o,b9,b,r,i,e,B,b3,x,gq,f,t,b6] [60,26677680,fH,g0,fD,fL,fP,f9,f4,fC,e2,339134712,i0,e7,fY,fJ,fF],p [b7,c,l,o,b9,b,r,i,e,B,b3,q,x,bB,U,cB,hG] [12,di,cy,195752688,138497620,79909672,83560924,dH,h6,de,268370280,34664148,-164812488,29260967,cw,cv,167119448],p [b7,c,l,j,d,y,i,e,x,b2,bB,U,cB,dV,I,bb,iW] [4,cE,cn,11554716,70789124,cs,d5,dR,28623428,77665088,-4173165,cm,cp,hw,66490008,de,28623428],p [b7,c,l,j,d,y,i,e,b3,x,bB,U,cB,I,bb,j6,hH] [8,3557024,3906728,23109432,141578248,2434168,1998992,16430368,11793272,-26314868,12544101,2437936,1988464,132980016,52629736,de,hw]]
@[reducible] def c16:List FQ.C:=[p [b7,c,l,j,d,o,b,r,i,bD,b3,x,bB,U,cB,dm,eT] [20,8892560,9766820,57773580,109345868,1796856,77476304,hw,4997480,e2,113044904,hY,20915037,6094840,4971160,41075920,107568032],p [b7,c,l,d,b,r,i,e,b3,q,x,bB,U,cB,cj,ej,bb] [20,8892560,9766820,167119448,77476304,hw,4997480,41075920,113044904,57773580,hY,20915037,6094840,4971160,-59570436,hY,e2],p [b7,c,g,j,d,y,bk,B,q,bd,x,b1,b2,be,f,N,bY] [108,48019824,he,1575892,582841032,hd,14663616,195757892,933749684,547070748,1521731848,166430660,1406472968,-265230447,hp,h7,f1],p [b7,c,g,A,o,b9,y,h,x,b1,b2,be,f,N,z,bM,fm] [4,cE,cm,34292764,132708824,6183840,cs,gQ,-1186360,49799708,18045512,fy,cn,cp,ho,dN,45847480],p [b7,c,g,y,h,q,x,b2,be,f,N,z,cX,bM,bK,I,hI] [124,55133872,37788008,37729604,407880454,87370024,1801896984,4236759160,-672661655,60554284,30821192,153209750,1258603444,54329354,987777272,1973820224,77674332],p [b7,c,g,j,d,y,h,x,b2,be,f,N,z,cX,bK,I,hJ] [4,cE,cm,37869584,70789124,cs,gQ,14311714,49041660,-4173165,cn,cp,ho,14311714,40626582,66490008,d5],p [b7,c,g,d,y,e,q,x,b2,be,f,N,bM,bK,cj,ej,bb] [4,cE,cm,164906068,cs,dR,115106360,48613348,117644928,fy,cn,cp,dN,103551644,-48616352,43615868,de],p [b7,c,g,d,y,h,bd,x,b2,be,f,N,z,hM,dp,I,bK] [36,16006608,10970712,170204600,10953756,118416906,190817364,527474772,475444176,-82535805,17580276,8948088,44480250,57275020,4497732,745639732,56924532],p [b7,c,g,j,d,y,h,q,bd,x,b2,be,f,N,z,cY,cZ] [12,di,cw,120328892,162576,d3,g1,199470024,116235524,314739288,225791176,-42504375,cy,cv,gU,48959724,dH],p [b7,c,l,g,j,d,y,bk,B,q,bd,x,b1,b2,bt,ch,bY] [108,48019824,hp,he,1575892,582841032,hd,14663616,195757892,933749684,547070748,1521731848,166430660,1406472968,265230447,h7,f1],p [b7,c,l,g,j,d,o,y,h,x,b1,b2,bt,ch,z,cX,bM] [12,di,cy,cw,7368188,73143440,105552712,d3,g1,42288400,76255684,145831496,27511935,cv,gU,27295960,es],p [b7,c,l,g,d,y,h,M,q,x,b1,ek,b2,bt,ch,z,dp] [12,di,cy,cw,50526748,d3,35962992,7018620,31975228,-14992440,47615264,28640420,145831496,27511935,cv,11317440,es],p [b7,c,l,g,j,d,y,h,q,bd,x,b2,bt,ch,z,cY,cZ] [12,di,cy,cw,120328892,162576,d3,g1,199470024,116235524,314739288,225791176,42504375,cv,gU,48959724,dH],p [b7,c,l,g,j,o,y,bk,h,B,q,bd,x,b1,b2,bV,d6] [12,di,cy,cw,53525236,32452896,d3,dH,h6,9884500,9323908,25186508,68673512,53178628,97855688,cv,18516471],p [b7,l,g,j,d,o,b9,b,r,i,e,B,x,bm,bn,b6,iX] [60,fY,fJ,fH,g0,fD,fL,fP,f9,f4,fC,e2,i0,-365812392,-26677680,fF,e7],p [b7,g,j,d,o,b9,b,r,i,e,B,x,bm,bn,b6,iY,f] [60,fJ,fH,g0,fD,fL,fP,f9,f4,fC,e2,i0,-365812392,-26677680,fF,e7,fY],p [b7,l,g,ba,y,bk,B,bd,x,b1,bm,bn,b6,bQ,bY,j7,gB] [108,hp,he,350908652,hd,14663616,195757892,498500662,1376021590,312140918,1261312972,-48019824,h7,265230447,f1,886755490,741045232],p [b7,l,g,j,y,bk,q,bd,x,bm,bn,b6,bQ,bY,gA,I,bb] [108,hp,he,1328345516,hd,14663616,155150760,537295004,1688162508,1730417440,-48019824,h7,265230447,f1,557946444,1640079456,587273676],p [b7,l,g,j,y,bD,q,bd,x,bm,bn,b6,bQ,bY,I,eT,oA] [12,cy,cw,78512636,d3,107614188,62899614,91755662,265779564,220455640,i2,cv,42504375,dH,136570410,24479862,29327232],p [b7,l,g,j,y,bk,bD,q,bd,x,bm,bn,b6,bQ,I,eT,oB] [12,cy,cw,53525236,d3,dH,29653500,35913222,51775822,121852140,92520152,i2,cv,18516471,163556802,36473814,h6],p [b7,l,g,y,h,x,bm,bn,b6,bQ,z,eU,bM,j7,gB,I,jN] [12,cy,cw,d3,g1,86857742,229634644,i2,cv,30088535,gU,69288702,1756904,173241552,286336778,130181322,515320],p [b7,l,g,b9,y,h,x,bm,bn,b6,bQ,z,eU,j7,gB,I,hR] [4,cn,cm,42165696,cs,gQ,-6771134,5097452,-1778512,cp,4173165,ho,35394562,82343840,59721878,31095446,d5],p [b7,l,g,j,d,y,h,x,bm,bn,b6,bQ,z,cX,bM,gA,I] [4,cn,cm,27874624,49799708,cs,gQ,26805414,72250548,-1778512,cp,9170645,ho,21807934,dN,38127842,66490008],p [b7,l,g,d,y,e,q,x,bm,bn,b6,bQ,bM,gA,cj,ej,bb] [4,cn,cm,164906068,cs,dR,115106360,48613348,115866416,-1778512,cp,9170645,dN,103551644,-48616352,43615868,de],p [b7,l,g,d,y,h,x,ek,bm,bn,b6,z,dp,I,el,fp,gA] [10,4883410,3047420,107166050,3042710,32893585,-12493700,13461604,75458316,-4446280,2485580,12355625,1249370,191212420,91706450,35109172,29273974],p [b7,l,g,d,y,h,bd,x,bm,bn,b6,z,I,el,fp,jY,jZ] [6,fb,f6,48815232,1825626,19736151,19122818,57368454,66205216,-2667768,f3,7413375,99735012,25038990,36454892,es,g1],p [b7,l,g,j,d,y,h,q,bd,x,bm,bn,b6,bQ,z,cY,cZ] [12,cy,cw,120328892,162576,d3,g1,199470024,116235524,314739288,220455640,i2,cv,42504375,gU,48959724,dH],p [b7,l,g,j,d,o,b9,b,r,i,e,B,x,dq,dr,b6,j3] [60,fY,fJ,fH,g0,fD,fL,fP,f9,f4,fC,e2,i0,-356919832,8892560,fF,e7],p [b7,j,d,b,r,i,e,J,B,bd,b1,dq,dr,b6,j4,f,t] [36,147379028,260285268,59320380,70274136,8995464,73936656,153645444,130159752,43386584,46788444,-453320,di,8948088,-2421417,17580276,10970712],p [b7,l,g,j,o,y,bk,h,B,q,bd,x,b1,dq,dr,b6,j5] [12,cy,cw,53525236,32452896,d3,dH,h6,9884500,9323908,25186508,68673512,53178628,94298664,cE,cv,18516471],p [b7,l,g,j,d,b,r,i,e,J,B,bd,x,b1,hS,fo,b6] [14,6836774,4266388,56955338,99069678,24952361,29212155,3498236,28753144,66208118,52770052,16513832,-3228556,15774089,1048628,6224792,3479812]]
@[reducible] def c17:List FQ.C:=[p [bs,c,t,w,d,bv,b,f,e,h,cK,l1,D,W,bZ,I,d0,l2] [2,bp,fz,fN,15007040,40013392,395994,bo,1700586,2391056,9673378,20132160,-4871349,ga,251652,33482680,fK,20132160],p [bs,c,t,w,bv,b,f,l3,ds,h,D,W,z,bZ,I,eW,l4,l5] [60,hz,30481860,6044100,283285253,11879820,hy,390050031,294926045,216832350,-122516945,20157840,94083090,6604619,1004480400,fK,528369520,390050031],p [bh,t,w,A,fw,b,f,e,bE,bf,cr,cD,bl,q,eZ,fx,l7,l8] [4,bS,bT,92501087,12884203,bU,bq,5962588,729021,729021,27834265,br,696720042,66236339,92529,bR,59075829,38632673],p [bh,t,w,d,fw,b,f,e,bE,J,M,bf,cD,bl,q,fx,hW,la] [2,fz,fN,19163522,19248886,395994,bo,4091642,cM,1268768,14214346,cM,bp,289284192,18765030,ga,12442274,92529],p [bh,t,w,j,d,o,bP,b,r,f,i,e,bf,cD,bl,gH,fx,hX] [60,30481860,6044100,174583560,321762672,121049684,194899348,257123616,im,hy,gW,122749260,fE,hz,9357434256,5677623,20157840,339454248],p [bh,t,w,j,d,o,bP,b,r,f,i,e,bf,cD,bl,D,cL,hX] [60,30481860,6044100,174583560,321762672,121049684,194899348,257123616,im,hy,gW,122749260,fE,hz,9357434256,g9,20157840,339454248],p [bh,t,w,d,b,f,e,bE,J,M,bf,cD,bl,q,bX,cP,iw,eY] [4,bS,bT,76824816,bU,bq,dk,dw,2537536,28428692,dw,br,578568384,37530060,24884548,38497772,bR,9809501],p [bh,t,w,d,b,f,e,bE,J,M,bf,cD,bl,q,bX,cP,gk,W] [4,bS,bT,76824816,bU,bq,dk,dw,2537536,28428692,dw,br,578568384,37530060,24884548,38497772,5777933,bR],p [bh,t,w,d,b,f,e,bE,J,M,bf,cD,bl,q,bX,cP,bt,cL] [4,bS,bT,76824816,bU,bq,dk,dw,2537536,28428692,dw,br,578568384,37530060,24884548,38497772,5777933,bR],p [du,c,d,b,r,f,i,e,h,M,b3,q,b8,U,eJ,gl,hB,ed] [6,cO,27004340,gO,gM,cN,dC,5668057,6606869,30152732,81003692,h1,fM,hc,604410,fU,h2,fU],p [du,c,d,b,r,f,i,e,h,M,b3,q,b8,gm,ee,bJ,eK,ed] [6,cO,27004340,gO,gM,cN,dC,5668057,6606869,30152732,81003692,h1,fM,fU,hc,604410,h2,fU],p [du,c,d,b,r,f,i,e,h,M,b3,q,b8,gn,ee,hC,fj,ed] [6,cO,27004340,gO,gM,cN,dC,5668057,6606869,30152732,81003692,h1,fM,fU,hc,604410,h2,fU],p [du,j,d,b,r,f,i,e,h,d9,bw,b8,ef,jo,jp,go,jq,ed] [6,h1,33351528,gO,gM,cN,dC,3961959,8312967,13370268,cO,fM,23805544,hc,604410,906652368,h2,9699948],p [bh,c,w,o,bP,b,r,f,i,e,bf,bl,q,gp,V,ck,U,js] [12,cb,da,191485644,55524744,84514472,82138508,ca,fZ,24549852,fW,104576000,34916712,82724372,-84435724,29775103,dj,dg],p [bh,c,t,w,ba,bP,b,f,i,h,bf,bl,q,V,bN,eh,hD,e0] [24,3600001200,12192744,2417640,306869912,61644116,4751928,3600000000,6039648,49099704,25088824,44874984,69833424,-86732940,38722647,8063136,im,799700960],p [bh,c,t,w,j,d,b,r,f,i,bD,M,bl,V,bN,eh,dm,fl] [20,hb,10160620,2014700,58194520,107254224,85707872,hv,ha,g5,136719828,7835072,119143752,hZ,22050381,6719280,40916420,113151416],p [bh,c,j,d,o,bP,b,r,f,i,e,bf,bl,V,gq,U,eJ,ei] [60,hz,174583560,321762672,121049684,194899348,257123616,im,hy,gW,122749260,fE,357431256,-339454248,g9,30481860,6044100,20157840],p [bh,c,t,o,b,r,f,i,e,J,bf,bl,q,V,bB,bJ,cQ,hG] [12,cb,dj,329734760,84514472,82138508,ca,fZ,24549852,414747348,167160096,270024744,34916712,-167160096,29775103,da,dg,165448744],p [bh,c,t,j,d,b,f,i,e,V,bj,bB,bJ,cQ,dV,I,bb,ju] [4,br,bS,11638904,70499604,bU,bq,dw,dk,26418476,74268768,-3764717,bT,bR,hv,66965360,fW,26418476],p [bh,c,t,o,b,r,f,i,e,bl,q,V,bJ,cQ,dV,bb,ix,gr] [3,hm,1524093,40643666,21128618,20534627,hk,754956,6137463,7955980,8729178,-12014921,302205,1007892,18188020,21683235,12014921,29775103],p [bh,c,t,j,d,b,f,i,e,bl,V,bB,bJ,cQ,I,bb,ix,hH] [8,1200000400,4064248,23277808,140999208,1583976,1200000000,2013216,16366568,14958328,-28910980,12907549,805880,2687712,133930720,57821960,fW,hv],p [bh,c,t,j,d,b,r,f,i,bD,bl,V,bB,bJ,cQ,I,dm,fl] [20,hb,10160620,58194520,107254224,85707872,hv,ha,g5,fE,119143752,hZ,22050381,2014700,6719280,7835072,40916420,113151416],p [bh,c,t,d,b,r,f,i,e,bl,q,V,bB,bJ,cQ,cj,eX,bb] [20,hb,10160620,165448744,85707872,hv,ha,g5,40916420,119143752,58194520,hZ,22050381,2014700,6719280,-50359448,hZ,fE],p [bh,c,w,j,d,b,f,bE,bf,q,bu,V,b1,bj,be,U,W,cA] [108,gZ,10879380,87036272,500721186,21383676,gY,14903490,219282400,830880640,527388384,1439160872,189475420,1347427240,-254203599,54867348,36284112,gN],p [bh,c,w,A,o,bP,b,f,h,V,b1,bj,be,U,W,z,dW,fm] [4,br,bT,34563512,130477984,gd,bU,bq,14455490,-2810200,49360836,15811416,e1,bS,bR,6272206,cM,46202416],p [bh,c,w,b,f,h,q,V,bj,be,U,W,z,eO,dW,bK,I,hI] [124,18600006200,12491140,24551628,18600000000,448120190,146551524,1797604978,4259596252,-671953667,62995844,41659536,194438386,1242357538,55524744,1028103038,1929374636,79844640],p [bh,c,w,j,d,b,f,h,V,bj,be,U,W,z,eO,bK,I,hJ] [4,br,bT,40549884,70499604,bU,bq,14455490,13209238,47850292,-3764717,bS,bR,6272206,13209238,42120218,66965360,dw],p [bh,c,w,d,b,f,e,q,V,bj,be,U,W,dW,bK,cj,eX,bb] [4,br,bT,162879832,bU,bq,dk,113518996,46550636,114533088,e1,bS,bR,cM,101880092,-46553636,41517596,fW],p [bh,c,w,d,b,f,h,bu,V,bj,be,U,W,z,hM,gs,I,bK] [36,iu,3626460,195602056,7127892,it,130099410,184949268,509550444,472190160,-79179813,18289116,12094704,56449854,62506448,4529736,755789408,79009380],p [bh,c,w,j,o,b,f,h,q,bu,V,bj,be,U,W,z,gu,gv] [12,cb,da,121383448,9436560,eA,ca,eE,210332640,119471716,316979568,220367720,-41492391,dj,dg,ew,56534700,fZ],p [bh,c,t,w,j,d,b,f,bE,bf,q,bu,V,b1,bj,bt,cl,cA] [108,gZ,54867348,10879380,87036272,500721186,21383676,gY,14903490,219282400,830880640,527388384,1439160872,189475420,1347427240,254203599,36284112,gN],p [bh,c,t,w,j,d,o,b,f,h,V,b1,bj,bt,cl,z,eO,dW] [12,cb,dj,da,12244016,68875112,115933504,eA,ca,eE,37771816,79207396,ih,26393271,dg,ew,22672696,dC]]
@[reducible] def c18:List FQ.C:=[p [bh,c,t,w,d,b,f,h,q,bu,V,b1,gw,bj,bt,cl,z,gs] [12,cb,dj,da,50920888,eA,ca,eE,27391168,3692280,-4022280,50925788,24589328,ih,26393271,dg,ew,dC],p [bh,c,t,w,j,o,b,f,h,q,bu,V,bj,bt,cl,z,gu,gv] [12,cb,dj,da,121383448,9436560,eA,ca,eE,210332640,119471716,316979568,220367720,41492391,dg,ew,56534700,fZ],p [bh,c,t,w,j,d,b,f,bE,bf,q,bu,V,b1,bj,cL,d6,cA] [108,gZ,54867348,10879380,87036272,500721186,21383676,gY,14903490,219282400,830880640,527388384,1439160872,189475420,1347427240,36284112,254203599,gN],p [bh,c,t,w,j,d,o,b,f,h,V,b1,bj,cL,d6,z,eO,dW] [12,cb,dj,da,12244016,68875112,115933504,eA,ca,eE,37771816,79207396,ih,dg,26393271,ew,22672696,dC],p [bh,c,t,w,d,b,f,h,q,bu,V,b1,gw,bj,cL,d6,z,gs] [12,cb,dj,da,50920888,eA,ca,eE,27391168,3692280,-4022280,50925788,24589328,ih,dg,26393271,ew,dC],p [bh,c,t,w,j,o,b,f,h,q,bu,V,bj,cL,d6,z,gu,gv] [12,cb,dj,da,121383448,9436560,eA,ca,eE,210332640,119471716,316979568,220367720,dg,41492391,ew,56534700,fZ],p [bh,t,w,j,d,b,r,f,i,e,J,bf,bu,V,b1,jy,jz,ei] [14,7112434,1410290,57147900,99826932,29124977,26353019,2100000000,3523128,28641494,62182618,54457016,16411736,-5221808,18627417,-2101079904,-2100000700,4703496],p [bh,t,w,j,d,b,r,f,i,e,J,bf,bu,V,b1,jA,jB,ei] [42,21337302,4230870,171443700,299480796,87374931,79059057,6300000000,10569384,85924482,186547854,163371048,49235208,-15665424,55882251,-4203239012,2100000700,14110488],p [bh,t,w,j,d,b,r,f,i,e,J,bf,bu,V,b1,jC,fo,ei] [14,7112434,1410290,57147900,99826932,29124977,26353019,2100000000,3523128,28641494,62182618,54457016,16411736,-5221808,18627417,1079204,2100000700,4703496],p [bO,c,t,w,d,bv,b,f,e,h,cK,l1,D,W,bZ,I,d0,l2] [4,br,dc,d1,30830280,80300924,f5,bq,1946066,4798502,17727140,40402240,-9722545,d4,bI,67196004,2106572,40402240],p [bO,c,t,w,bv,b,f,l3,ds,h,D,W,z,bZ,I,eW,l4,l5] [60,hz,31376700,20148360,377670319,26501880,hy,375240153,268540315,204931080,-132672100,14515800,103762560,ht,1007940060,1053286,563902160,375240153],p [bg,t,w,d,ba,fw,b,f,i,bE,h,M,bf,cD,bl,q,fx,l7] [4,dc,d1,67610155,39416037,28195168,f5,bq,1010051,5,e8,13834993,5,br,633542388,13944969,d4,27324124],p [bg,t,w,j,d,o,b,r,f,i,e,J,bf,cD,bl,gH,fx,hX] [2,bx,bA,e9,hA,10904496,gg,gf,bo,bI,cc,19388190,gL,bp,311480578,661327,bz,gL],p [bg,t,w,j,d,o,bP,b,r,f,i,e,bf,cD,bl,D,cL,hX] [2,bx,bA,e9,hA,4441766,6462730,gg,gf,bo,bI,cc,4554024,bp,311480578,h4,bz,gL],p [bg,t,w,A,d,b,f,e,bE,M,bf,cD,bl,q,bX,cP,gk,W] [2,bx,bA,1826516,40174416,co,bo,cc,bI,12146988,bI,bp,289447070,20945986,11641960,20157890,3082867,bz],p [bg,t,w,A,d,b,f,e,bE,M,bf,cD,bl,q,bX,cP,bt,cL] [2,bx,bA,1826516,40174416,co,bo,cc,bI,12146988,bI,bp,289447070,20945986,11641960,20157890,3082867,bz],p [dn,c,d,b,r,f,i,e,h,M,b3,q,b8,U,eJ,gl,hB,ed] [6,cO,28193908,15087054,12436866,cN,eu,1366916,8749936,23486344,78508450,20917446,1660688,eC,ez,fa,er,fa],p [dn,c,d,b,r,f,i,e,h,M,b3,q,b8,gm,ee,bJ,eK,ed] [6,cO,28193908,15087054,12436866,cN,eu,1366916,8749936,23486344,78508450,20917446,1660688,fa,eC,ez,er,fa],p [dn,c,d,b,r,f,i,e,h,M,b3,q,b8,gn,ee,hC,fj,ed] [6,cO,28193908,15087054,12436866,cN,eu,1366916,8749936,23486344,78508450,20917446,1660688,fa,eC,ez,er,fa],p [dn,j,d,b,r,f,i,h,cr,d9,bw,b8,ef,jo,jp,go,jq,ed] [6,20917446,36460611,11595927,8945739,cN,eu,10116852,6982254,6885129,cO,2824397,26856731,eC,ez,906370194,er,9507246],p [bg,c,w,o,bP,b,r,f,i,e,bf,bl,q,gp,V,ck,U,js] [2,bp,bA,33737544,9253142,14835656,13952260,bo,bI,cc,4554024,17061302,e9,13952060,-13807166,4903319,bx,bz],p [bg,c,t,w,ba,bP,b,f,i,h,bf,bl,q,V,bN,eh,hD,e0] [12,cb,g8,g2,145918112,27151208,g6,ca,3030168,20233704,13835008,18654252,41834892,-40986216,18956019,fX,125571540,397058792],p [bg,c,t,w,j,d,b,r,f,i,bD,M,bl,V,bN,eh,dm,fl] [2,bp,bx,bA,e9,hA,gg,gf,bo,bI,13549814,112258,11480478,gI,h4,bz,cc,gL],p [bg,c,j,d,o,bP,b,r,f,i,e,bf,bl,V,gq,U,eJ,ei] [2,bp,e9,hA,4441766,6462730,gg,gf,bo,bI,cc,4554024,11480478,gI,h4,bx,bA,bz],p [bg,c,t,o,b,r,f,i,e,J,bf,bl,q,V,bB,bJ,cQ,hG] [2,bp,bx,56942746,14835656,13952260,bo,bI,cc,69615606,27759226,44965422,e9,-27759226,4903319,bA,bz,27904120],p [bg,c,t,j,d,b,f,i,e,V,bj,bB,bJ,cQ,dV,I,bb,ju] [2,bp,bx,e9,34884298,co,bo,bI,cc,14097554,38748138,-2072811,bA,bz,41857180,33598002,d2,14097554],p [bg,c,t,j,d,b,f,i,e,bl,V,bB,bJ,cQ,I,bb,ix,hH] [4,br,dc,gS,69768596,f5,bq,dx,e8,6218084,-13662072,6318673,d1,d4,67196004,27324144,d2,41857180],p [bg,c,t,j,d,b,r,f,i,bD,bl,V,bB,bJ,cQ,I,dm,fl] [2,bp,bx,e9,hA,gg,gf,bo,bI,d2,11480478,gI,h4,bA,bz,112258,cc,gL],p [bg,c,t,d,b,r,f,i,e,bl,q,V,bB,bJ,cQ,cj,eX,bb] [2,bp,bx,16742472,gg,gf,bo,bI,cc,11480478,e9,gI,h4,bA,bz,-6860224,gI,d2],p [bg,c,w,A,o,b,f,bf,q,bu,b1,bj,be,U,W,cA,fm,lu] [18,2700000900,6044508,375986300,1410569322,7950564,2700000000,25835376,88743540,1036372,399593106,90831782,-64107819,9413010,4354740,4545252,373757730,51463980],p [bg,c,w,A,o,b,f,bE,bf,q,bu,b1,bj,be,U,W,fm,lv] [6,cO,ez,38295608,169698114,2650188,cN,eu,d2,14935368,4048996,60473670,15463106,-9248601,eC,er,49841766,10116852],p [bg,c,w,j,b,f,q,bu,V,bj,be,U,W,cA,I,bb,jE,lG] [2,bp,bA,13595260,co,bo,11295692,15393330,44399234,37778178,-7123091,bx,bz,bI,22302310,hx,5718220,4305896]]
@[reducible] def c19:List FQ.C:=[p [bg,c,w,o,b,f,q,V,gw,bj,be,U,W,cA,bK,bb,lH,jF] [72,10800003600,24178032,2447026780,31802256,10800000000,3656554852,33722840,982477916,4377266424,-1150548475,37652040,17418960,e8,1406866828,424388912,11436440,4033926396],p [bg,c,w,j,d,b,f,V,bj,be,U,W,cA,bK,I,bb,jE,jG] [4,br,d1,36218828,69768596,f5,bq,5050280,31206620,6690865,dc,d4,dx,17223584,67196004,17223584,11436440,83748188],p [bg,c,w,o,b,f,bE,q,V,gw,bj,be,U,W,bK,bb,lI,jF] [1,150000050,335806,22784229,441698,150000000,e5,39583230,e5,9839489,45139499,-11384187,522945,241930,16165497,fh,1686142,39371014],p [bg,c,w,j,d,b,f,bE,V,bj,be,U,W,cA,bK,I,bb,jG] [36,iu,12089016,348842332,450652544,15901128,it,5718220,22579640,235113820,43063125,18826020,8709480,cc,200758016,604764036,212194456,502132012],p [bg,c,w,j,b,f,bD,q,bu,V,bj,be,U,W,cA,I,fl,lK] [2,bp,bA,13595260,co,bo,20048232,11295692,15393330,44399234,37778178,-7123091,bx,bz,bI,22302310,4305896,5718220],p [bg,c,w,j,b,f,bE,bD,q,bu,V,bj,be,U,W,I,fl,lL] [6,cO,ez,28160080,2650188,cN,eu,20752512,20251320,25978870,60473670,48690950,-9248601,eC,er,80542686,18978024,10116852],p [bg,c,w,A,o,bP,b,f,h,V,b1,bj,be,U,W,z,dW,fm] [2,bp,bA,13905908,63516838,2605736,co,bo,fh,-80596,24278710,10391838,f0,bx,bz,hf,e5,20878390],p [bg,c,w,b,f,h,q,V,bj,be,U,W,z,eO,dW,bK,I,hI] [62,9300003100,20819972,27385276,9300000000,211762116,84482654,912497737,2152139404,-341851401,32422590,14999660,107221312,634903477,27759426,503239189,957055408,39862984],p [bg,c,w,j,d,b,f,h,V,bj,be,U,W,z,eO,bK,I,hJ] [2,bp,bA,20634554,34884298,co,bo,fh,ht,24650584,-2072811,bx,bz,hf,ht,20710849,33598002,bI],p [bg,c,w,d,b,f,e,q,V,bj,be,U,W,dW,bK,cj,eX,bb] [2,bp,bA,83208932,co,bo,cc,58930222,24198114,58949258,f0,bx,bz,e5,51957740,-25332220,21672974,d2],p [bg,c,w,d,b,f,h,bu,V,bj,be,U,W,z,hM,gs,I,bK] [6,cO,ez,29866432,2650188,cN,20493108,31773534,87745182,80055318,-13793853,eC,er,10376256,11024612,gc,126969458,10684536],p [bg,c,w,j,o,b,f,h,q,bu,V,bj,be,U,W,z,gu,gv] [2,bp,bA,20665652,1220966,co,bo,fh,34818968,19699226,53011026,37778178,-7123091,bx,bz,hf,hx,bI],p [bg,c,t,w,j,d,b,f,bE,bf,q,bu,V,b1,bj,bt,cl,cA] [54,8100002700,28239030,18133524,33632146,261962124,23851692,8100000000,8577330,106097228,445278554,256784226,698124910,88942568,654044726,123704817,13064220,5058426],p [bg,c,t,w,j,d,o,b,f,h,V,b1,bj,bt,cl,z,eO,dW] [6,cO,eC,ez,7856264,33939572,54792226,2650188,cN,20493108,20636602,38896558,72932294,13793853,er,10376256,13061182,gc],p [bg,c,t,w,d,b,f,h,q,bu,V,b1,gw,bj,bt,cl,z,gs] [12,cb,g8,g2,53289992,g6,ca,40986216,37655576,2045130,-9015450,48558529,27189457,145864588,27587706,fX,20752512,eu],p [bg,c,t,w,j,o,b,f,h,q,bu,V,bj,bt,cl,z,gu,gv] [2,bp,bx,bA,20665652,1220966,co,bo,fh,34818968,19699226,53011026,37778178,7123091,bz,hf,hx,bI],p [bg,c,t,w,j,b,f,e,bE,h,bf,q,bu,V,b1,bj,cL,d6] [12,cb,g8,g2,56320160,g6,ca,5399229,3030168,14834475,17434494,19981086,31436186,79904232,41043108,97381900,fX,18497202],p [bg,t,w,j,d,b,r,f,i,e,J,bf,bu,V,b1,jy,jz,ei] [21,10981845,7051926,98019433,136937919,52804689,43529031,3150000000,5302794,35408982,100516923,81322893,24808372,-6897777,24335001,-3152223277,-3150001050,5080530],p [bg,t,w,j,d,b,r,f,i,e,J,bf,bu,V,b1,jA,jB,ei] [21,10981845,7051926,98019433,136937919,52804689,43529031,3150000000,5302794,35408982,100516923,81322893,24808372,-6897777,24335001,-2102222927,1050000350,5080530],p [bg,t,w,j,d,b,r,f,i,e,J,bf,bu,V,b1,jC,fo,ei] [21,10981845,7051926,98019433,136937919,52804689,43529031,3150000000,5302794,35408982,100516923,81322893,24808372,-6897777,24335001,2222227,3150001050,5080530],p [bc,c,A,d,o,b9,b,r,i,e,B,b3,b8,f,t,gl,fr,cS] [60,23114760,iv,io,ig,ik,i6,ia,14995680,i9,ib,339808932,i8,29198340,20035440,ea,14398020,ea],p [bc,c,A,d,o,b9,b,r,i,e,B,b3,b8,gm,cU,U,fs,cS] [60,23114760,iv,io,ig,ik,i6,ia,14995680,i9,ib,339808932,i8,ea,29198340,20035440,14398020,ea],p [bc,c,A,d,o,b9,b,r,i,e,B,b3,b8,gn,cU,ft,cI,cS] [60,23114760,iv,io,ig,ik,i6,ia,14995680,i9,ib,339808932,i8,ea,29198340,20035440,14398020,ea],p [bc,A,d,o,b9,b,r,i,e,B,bw,b8,t,iQ,jH,go,iR,cS] [60,iv,io,ig,ik,i6,ia,14995680,i9,ib,23114760,i8,11641881,29198340,8393559,362923692,14398020,ea],p [b4,c,j,d,o,b9,b,r,i,e,B,b3,b8,f,t,gl,fr,cS] [20,9608760,58124420,i4,41994268,64648516,40637760,38350240,5027120,40127440,46920920,118380972,44025872,9594880,1569940,df,6852180,df],p [b4,c,j,d,o,b9,b,r,i,e,B,b3,b8,gm,cU,U,fs,cS] [20,9608760,58124420,i4,41994268,64648516,40637760,38350240,5027120,40127440,46920920,118380972,44025872,df,9594880,1569940,6852180,df],p [b4,c,j,d,o,b9,b,r,i,e,B,b3,b8,gn,cU,ft,cI,cS] [20,9608760,58124420,i4,41994268,64648516,40637760,38350240,5027120,40127440,46920920,118380972,44025872,df,9594880,1569940,6852180,df],p [b4,j,d,o,b9,b,r,i,e,B,bw,b8,f,t,iQ,go,iR,cS] [20,58124420,i4,41994268,64648516,40637760,38350240,5027120,40127440,46920920,9608760,44025872,2259061,1569940,7335819,127989732,6852180,df],p [b7,c,j,d,o,b9,b,r,i,e,B,b3,b8,f,t,gl,fr,cS] [30,13338840,86660370,ij,68482454,95564878,53469345,62597475,7496220,61613880,65787170,169567356,e7,14650230,9142260,fd,7456740,fd],p [b7,c,j,d,o,b9,b,r,i,e,B,b3,b8,gm,cU,U,fs,cS] [30,13338840,86660370,ij,68482454,95564878,53469345,62597475,7496220,61613880,65787170,169567356,e7,fd,14650230,9142260,7456740,fd],p [b7,c,j,d,o,b9,b,r,i,e,B,b3,b8,gn,cU,ft,cI,cS] [30,13338840,86660370,ij,68482454,95564878,53469345,62597475,7496220,61613880,65787170,169567356,e7,fd,14650230,9142260,7456740,fd],p [b7,j,d,o,b9,b,r,i,e,B,bw,b8,t,iQ,jH,go,iR,cS] [30,86660370,ij,68482454,95564878,53469345,62597475,7496220,61613880,65787170,13338840,e7,5824698,14650230,3317562,182906196,7456740,fd]]
@[reducible] def c20:List FQ.C:=[p [bh,c,j,d,o,bP,b,r,f,i,e,bf,bl,b8,U,eJ,jg,hB,ec] [30,ir,87291780,ii,60524842,97449674,62410665,56470755,iq,hu,61374630,72277450,178715628,g9,15240930,3022050,fe,10078920,fe],p [bh,c,j,d,o,bP,b,r,f,i,e,bf,bl,b8,jh,ee,bJ,eK,ec] [30,ir,87291780,ii,60524842,97449674,62410665,56470755,iq,hu,61374630,72277450,178715628,g9,fe,15240930,3022050,10078920,fe],p [bh,c,j,d,o,bP,b,r,f,i,e,bf,bl,b8,ji,ee,hC,fj,ec] [30,ir,87291780,ii,60524842,97449674,62410665,56470755,iq,hu,61374630,72277450,178715628,g9,fe,15240930,3022050,10078920,fe],p [bh,j,d,o,bP,b,r,f,i,e,bf,cD,b8,U,eJ,jl,jm,jn,ec] [30,87291780,ii,60524842,97449674,62410665,56470755,iq,hu,61374630,72277450,ir,g9,3045909,3022050,12195021,4678717128,10078920,fe],p [bg,c,j,d,o,bP,b,r,f,i,e,bf,bl,b8,U,eJ,jg,hB,ec] [4,br,gS,19539980,8883532,12925460,10058036,8291244,bq,dx,e8,9108048,22960956,8451628,dc,d1,ff,d4,ff],p [bg,c,j,d,o,bP,b,r,f,i,e,bf,bl,b8,jh,ee,bJ,eK,ec] [4,br,gS,19539980,8883532,12925460,10058036,8291244,bq,dx,e8,9108048,22960956,8451628,ff,dc,d1,d4,ff],p [bg,c,j,d,o,bP,b,r,f,i,e,bf,bl,b8,ji,ee,hC,fj,ec] [4,br,gS,19539980,8883532,12925460,10058036,8291244,bq,dx,e8,9108048,22960956,8451628,ff,dc,d1,d4,ff],p [bg,j,d,o,bP,b,r,f,i,e,bf,cD,b8,U,jl,lp,jm,jn,ec] [4,gS,19539980,8883532,12925460,10058036,8291244,bq,dx,e8,9108048,br,8451628,829787,1261993,d1,622961156,d4,ff]]
end _F769_0
private theorem _k0:FQ.allOk 1 _F769_0.c0=true:=by decide +kernel
private theorem _k1:FQ.allOk 2 _F769_0.c1=true:=by decide +kernel
private theorem _k2:FQ.allOk 3 _F769_0.c2=true:=by decide +kernel
private theorem _k3:FQ.allOk 5 _F769_0.c3=true:=by decide +kernel
private theorem _k4:FQ.allOk 6 _F769_0.c4=true:=by decide +kernel
private theorem _k5:FQ.allOk 7 _F769_0.c5=true:=by decide +kernel
private theorem _k6:FQ.allOk 8 _F769_0.c6=true:=by decide +kernel
private theorem _k7:FQ.allOk 9 _F769_0.c7=true:=by decide +kernel
private theorem _k8:FQ.allOk 14 _F769_0.c8=true:=by decide +kernel
private theorem _k9:FQ.allOk 15 _F769_0.c9=true:=by decide +kernel
private theorem _k10:FQ.allOk 15 _F769_0.c10=true:=by decide +kernel
private theorem _k11:FQ.allOk 16 _F769_0.c11=true:=by decide +kernel
private theorem _k12:FQ.allOk 16 _F769_0.c12=true:=by decide +kernel
private theorem _k13:FQ.allOk 16 _F769_0.c13=true:=by decide +kernel
private theorem _k14:FQ.allOk 16 _F769_0.c14=true:=by decide +kernel
private theorem _k15:FQ.allOk 16 _F769_0.c15=true:=by decide +kernel
private theorem _k16:FQ.allOk 16 _F769_0.c16=true:=by decide +kernel
private theorem _k17:FQ.allOk 17 _F769_0.c17=true:=by decide +kernel
private theorem _k18:FQ.allOk 17 _F769_0.c18=true:=by decide +kernel
private theorem _k19:FQ.allOk 17 _F769_0.c19=true:=by decide +kernel
private theorem _k20:FQ.allOk 18 _F769_0.c20=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pointG128_0_63:Rules53 .g 128 ⟨17624901,17822898,-16741340,3764717,10067647,-5465819,-2839902,0,150000050,8375545,251652,2045821,-5357954,150000000,508031,100735,335964⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m0:=h.pay.pole.1;have m4:=h.q.he.1;have m5:=h.q.he.2;have m6:=h.q.hv.1;have m7:=h.q.hv.2;have m8:=h.q.hc;have m9:=h.q.hL;have x0:=h.q.hi;have x1:=h.q.hr;have x3:=h.q.hX;have x5:=h.limit;have x6:=h.cz;have x8:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨y2,y3,t7,w9⟩|⟨y2,y3⟩|⟨y2,y3⟩|⟨y2,y3⟩|⟨y2,y3⟩
  ·exact FQ.g15 _k9 0 m8 m4 x0 x8 h.so x6 h.pay.pos m0 ur ezr erz kwz y3 t7 w9
  ·rcases h.noGPay with y0|⟨y0,y4⟩|y0
   ·exact _P fun z=>FQ.f8 _k6 0 m4 m6 m7 x8 h.so az hz.hw y2 y0
   ·exact FQ.g16 _k11 0 m8 m9 x3 m4 m6 m7 x1 x8 x6 h.pay.floor ezr erz az y2 y3 y4
   ·rcases h.zeros60 with ⟨y1,t1⟩|⟨y1,t1⟩|⟨y1,t1,t4,y9⟩|⟨y1,t1,t4,y9⟩|⟨y1,t1,t4,y9⟩|⟨y1,t1,t4,y9⟩|⟨y1,t1,t4,y9⟩
    ·exact FQ.g16 _k11 1 m8 m9 x3 m4 m7 x1 x8 x6 av ezr erz hz.hw y2 y3 y0 t1
    ·exact FQ.g16 _k11 2 m8 m9 x3 m7 x8 x6 x5 m0 un uv ez ezr y2 y3 y0 t1
    ·exact FQ.g16 _k11 3 m8 m9 x3 m4 x0 x8 x6 x5 m0 ut ezr erz hz.hw y2 y3 y9
    ·exact FQ.g16 _k11 4 m8 m9 x3 m4 x0 x1 x8 x6 x5 m0 un ezr erz y2 y3 y9
    ·exact FQ.g16 _k11 5 m8 m9 x3 m4 x0 m6 h.q.ha x8 x6 ut erz y2 y3 y1 t4 y9
    ·rcases h.vCases with y5|⟨y5,t8,w1,w4,w6,w3⟩
     ·rcases step53 k (35) with t2|t2
      ·rcases step53 p (479) with t5|t5
       ·rcases step53 r (0) with t6|t6
        ·exact FQ.g16 _k11 6 m8 m9 x3 x8 x6 x5 re ut y2 y3 y1 y9 y5 t2 t5 t6
        ·rcases step53 i (0) with t3|t3
         ·exact FQ.g16 _k11 7 m8 m9 x3 m5 x8 x6 x5 ut y2 y3 y1 y9 y5 t2 t5 t3
         ·exact FQ.g16 _k11 8 m8 m9 x3 x8 x6 x5 ut ez y2 y3 y0 y1 y9 y5 t6 t3
       ·rcases step53 a (2) with t6|t6
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with t3|t3
         ·exact FQ.g17 _k17 0 m8 m9 x3 x0 x1 x8 x6 m0 ut ue ay y2 y3 y9 y5 t2 t3
         ·exact FQ.g17 _k17 1 m8 m9 x3 x1 x8 x6 h.oddLimit re ut y2 y3 y1 y9 y5 t5 t6 t3
        ·rcases step53 k (34) with t3|t3
         ·exact FQ.g16 _k11 9 m8 m9 x3 m5 x8 x6 x5 ut ez y2 y3 y1 y9 y5 t6 t3
         ·exact FQ.g16 _k11 10 m8 m9 x3 m5 x0 x8 x6 x5 ut y2 y3 y1 y5 t5 t6 t3
      ·exact FQ.g16 _k11 11 m8 m9 x3 m5 x0 x8 x6 m0 ut ue y2 y3 y0 y9 y5 t2
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y5
      exact FQ.g16 _k11 12 m8 m9 x3 x0 x8 x6 m0 y2 y3 y0 y9 y5 t8 w3 ve vr
    ·exact FQ.g16 _k11 13 m8 m9 x3 m4 x0 x8 x6 x5 m0 un uv ezr erz y2 y3 y9
  ·rcases h.zeros60 with ⟨y0,y4⟩|⟨y0,y4⟩|⟨y0,y4,t0,y6⟩|⟨y0,y4,t0,y6⟩|⟨y0,y4,t0,y6⟩|⟨y0,y4,t0,y6⟩|⟨y0,y4,t0,y6⟩
   ·exact FQ.g16 _k11 14 m8 m9 x3 m4 m6 m7 x1 x8 x6 h.pay.floor ezr erz az y2 y3 y4
   ·exact FQ.g16 _k11 15 m8 m9 x3 m7 x8 x6 x5 m0 un uv rb ez ezr y2 y3 y4
   ·exact FQ.g16 _k11 16 m8 m9 x3 m4 x0 x8 x6 x5 m0 ut ezr erz hz.hw y2 y3 y6
   ·exact FQ.g16 _k11 17 m8 m9 x3 m4 x0 x1 x8 x6 x5 m0 un ezr erz y2 y3 y6
   ·exact FQ.g16 _k11 18 m8 m9 x3 m4 x0 m6 x1 x8 x6 ut erz y2 y3 y0 t0 y6
   ·exact FQ.g16 _k11 19 m8 m9 x3 x0 x8 x6 x5 m0 un uv rb ez ezr y2 y3 y6
   ·exact FQ.g16 _k11 20 m8 m9 x3 m4 x0 x8 x6 x5 m0 un uv ezr erz y2 y3 y6
  ·exact FQ.g15 _k9 1 m8 m9 x3 m4 m6 m7 x8 x6 um ut rb ezr erz y2 y3
  ·exact FQ.g15 _k9 2 m8 m9 x3 x0 x8 x6 h.pay.pos ut uv uk ez kz kwz y2 y3
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m0:=h.pay.pole.1;have m2:=h.pay.floor;have m3:=h.pay.pos;have m9:=h.q.hL;have x0:=h.q.hi;have x3:=h.q.hX;have x6:=h.cz;have x8:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨y2,y3⟩|⟨y2,y3⟩|⟨y2,y3,t7⟩|⟨y2,y3,t7⟩|⟨y2,y3⟩
  ·rcases hf with y0|y0
   ·rcases splitGap53 h.q.hp (by decide) (127) with y1|y1
    ·exact FQ.g17 _k17 2 m9 x3 h.q.he.2 h.q.hK x8 x6 m0 m2 av uk cm hg ie lf y3 y0 y1
    ·rcases splitMultiple53 hb0 (by decide) (-49) with y5|y5
     ·exact FQ.g16 _k11 21 m9 x3 h.q.he.2 x8 x6 m0 un uv uk cm hg ie lf y3 y1 y5
     ·exact FQ.g17 _k17 3 m9 x3 x0 h.q.hK x8 x6 m0 m2 un uv av cm hg ie y3 y1 y5
   ·exact FQ.g17 _k17 4 m9 x3 h.q.he.1 x0 h.q.hv.1 h.q.ha x8 h.so x6 m3 m0 av cm hg y2 y3 y0
  ·rcases hf with y0|y0
   ·exact FQ.g16 _k11 22 m9 x3 x0 x8 h.so x6 m3 m0 ut uv cm hg ie y2 y3 y0
   ·exact FQ.g17 _k17 5 m9 x3 h.q.he.1 x0 h.q.hv.1 h.q.ha x8 h.so x6 m3 m0 av cm hg y2 y3 y0
  ·rcases hp with y0|⟨y0,y4⟩|y0
   ·exact _P fun z=>FQ.f3 _k2 0 y2 y0
   ·exact FQ.g16 _k11 23 x3 x0 x8 x6 m3 ut uv cm hg ie ef gr her y2 t7 y4
   ·exact FQ.g17 _k17 6 m9 x3 x0 x8 x6 m0 m2 un uv av cm hg ie her hw t7 y0
  ·exact FQ.g17 _k17 7 m9 x3 x0 x8 x6 m0 m2 un uv av cm hg ie her hw y2 t7
  ·exact FQ.g17 _k17 8 m9 x3 x0 x8 x6 m0 m2 un uv av cm hg ie her hw y2 y3
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m0:=h.pay.pole.1;have m3:=h.pay.pos;have m4:=h.q.he.1;have m6:=h.q.hv.1;have m8:=h.q.hc;have x0:=h.q.hi;have x6:=h.cz;have x8:=h.b0;have x9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with y8|y8
  ·specialize eqn y8
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with y0|y0
    ·exact FQ.g18 _k20 0 m8 m4 x0 m6 h.q.ha x8 x9 x6 m3 m0 av hg hs hL hX wax0 wax1 y0
    ·exact FQ.g17 _k17 9 m8 x0 x8 x9 x6 m3 m0 ut uv hg ie hs hL hX wax0 wax1 y0
   ·rcases nu with y0|y0
    ·exact FQ.g18 _k20 1 m8 m4 x0 m6 h.q.ha x8 x9 x6 m3 m0 av hg hs wax0 wax1 wax2 wax3 y0
    ·exact FQ.g17 _k17 10 m8 x0 x8 x9 x6 m3 m0 ut uv hg ie hs wax0 wax1 wax2 wax3 y0
   ·rcases nu with y0|y0
    ·exact FQ.g18 _k20 2 m8 m4 x0 m6 h.q.ha x8 x9 x6 m3 m0 av hg hs wax0 wax1 wax2 wax3 y0
    ·exact FQ.g17 _k17 11 m8 x0 x8 x9 x6 m3 m0 ut uv hg ie hs wax0 wax1 wax2 wax3 y0
   ·exact FQ.g16 _k11 24 m8 x0 h.q.hr x8 x9 x6 m3 m0 ur ie hs rv y8 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with y0|y0
   ·exact FQ.g18 _k20 3 m4 x0 m6 h.q.ha x8 x9 x6 m3 m0 av cm hs hL hX lmu y8 y y0
   ·exact FQ.g17 _k17 12 m4 x0 x8 x9 x6 m3 m0 ut ur cm hs rv lmu xmu y8 y y0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m0:=h.pay.pole.1;have m2:=h.pay.floor;have m3:=h.pay.pos;have m4:=h.q.he.1;have m5:=h.q.he.2;have m6:=h.q.hv.1;have m7:=h.q.hv.2;have m8:=h.q.hc;have m9:=h.q.hL;have x0:=h.q.hi;have x2:=h.q.ha;have x3:=h.q.hX;have x6:=h.cz;have x8:=h.b0;have x9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with y8|⟨y8,t9⟩|⟨y8,t9⟩|⟨y8,t9⟩
  ·specialize one y8
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact _P fun z=>FQ.f8 _k6 1 m6 m7 x2 x8 x9 hg hw high.eq wax0
   ·exact _P fun z=>FQ.f8 _k6 2 m6 m7 x2 x8 x9 hg hw high.eq wax0
   ·exact FQ.g17 _k17 13 m8 x3 m6 x2 x8 x9 x6 m3 m0 av hg ie hw high.eq wax0 wax1 wax2
   ·rcases splitGap53 h.q.hp (by decide) (57) with y0|y0
    ·rcases step53 k (69) with y1|y1
     ·exact _P fun z=>FQ.f8 _k6 3 m6 m7 x2 x8 x9 hg high.eq wax0 y1
     ·rcases step53 i (0) with y5|y5
      ·exact _P fun z=>FQ.f9 _k7 0 m5 m6 x2 x8 hg la high.eq wax0 y0 y5
      ·exact FQ.g17 _k17 14 m8 m9 x3 m7 x2 x8 x6 m3 ut av hg ie high.eq wax0 wax1 y1 y5
    ·rcases h.uCases with y1|⟨y1,t1,t4,y9,w7⟩
     ·rcases step53 w (141) with y5|y5
      ·exact FQ.g16 _k11 25 m8 m9 x3 m4 x0 x8 x6 m3 m0 ie y8 wax0 wax1 y0 y1 y5
      ·exact FQ.g16 _k11 26 m8 m9 x3 m6 x8 x9 x6 m3 m0 ie y8 wax0 wax1 y0 y1 y5
     ·exact FQ.g17 _k17 15 m8 m9 x3 m4 x0 x8 x9 x6 m3 um uv hg high.eq wax0 wax1 t1 t4
   ·exact FQ.g17 _k17 16 m8 m4 x0 m6 x2 x8 x9 x6 m3 m0 av hg high.eq wax0 wax1 wax2 wax3
   ·rcases step53 r (89) with y0|y0
    ·exact FQ.g17 _k17 17 m8 m9 m6 x8 x9 x6 m3 m0 un av hg ie high.eq wax0 wax1 wax2 y0
    ·rcases h.vCases with y1|⟨y1,t1,t4,y9,w7,w8⟩
     ·rcases h.uCases with y5|⟨y5,t8,w1,w4,w6⟩
      ·rcases step53 a (0) with t2|t2
       ·exact FQ.g17 _k17 18 m8 m9 m4 x0 x8 x6 m3 m0 high.eq y8 wax0 wax1 wax2 y0 y1 y5 t2
       ·rcases step53 k (83) with t5|t5
        ·exact FQ.g17 _k17 19 m8 m9 m6 x8 x9 x6 m3 m0 hg ie high.eq wax1 wax2 y0 y5 t2 t5
        ·exact FQ.g17 _k17 20 m8 m9 m4 x0 x8 x6 m3 m0 hg high.eq wax0 wax1 wax2 y1 y5 t2 t5
      ·exact FQ.g17 _k17 21 m8 m9 m4 x0 x8 x9 x6 m3 um hg high.eq wax0 wax1 wax2 y1 t8 w1
     ·exact FQ.g17 _k17 22 m8 m9 x0 x8 x9 x6 m3 m0 hg ie high.eq wax0 wax1 wax2 y1 t1 w8
   ·rcases h.mains60 high with ⟨y0,y4⟩|⟨y0,y4,t0,y6⟩|⟨y0,y4,t0,y6⟩|⟨y0,y4,t0,y6,w0⟩|⟨y0,y4,t0,y6,w0⟩
    ·exact FQ.g17 _k17 23 m8 x3 m4 x0 x8 x6 m2 av ie lm high.eq high.w2 y8 wax0 wax1 wax2 y4
    ·rcases splitGap53 h.q.hp (by decide) (42) with y1|y1
     ·exact FQ.g17 _k17 24 m8 x3 m5 m6 x2 x8 x6 ut high.eq high.w2 y8 wax0 wax1 wax2 y0 y6 y1
     ·rcases h.vCases with y5|⟨y5,t8,w1,w4,w6,w3⟩
      ·rcases step53 p (399) with t2|t2
       ·exact FQ.g17 _k17 25 m8 x3 x8 x6 ut ie high.eq y8 wax0 wax1 wax2 y0 y4 y6 y1 y5 t2
       ·exact FQ.g17 _k17 26 m8 x3 m4 x0 x8 x6 ut high.eq y8 wax0 wax1 wax2 y0 y4 y1 y5 t2
      ·exact FQ.g17 _k17 27 m8 x3 x0 x8 x6 m0 ie high.eq y8 wax0 wax1 wax2 y6 y1 y5 t8 w3
    ·rcases h.vCases with y1|⟨y1,t1,t4,y9,w7,w8⟩
     ·rcases splitGap53 h.q.hp (by decide) (42) with y5|y5
      ·exact _P fun z=>FQ.f6 _k4 0 m5 x2 hg lm y4 y1 y5
      ·exact FQ.g17 _k17 28 m8 x3 x0 x8 x6 ut lm high.eq y8 wax0 wax1 wax2 y0 y4 y6 y1 y5
     ·exact _P fun z=>FQ.f6 _k4 1 m5 x0 high.w2 t0 y1 t1
    ·exact FQ.g17 _k17 29 m8 x3 m4 m6 x8 x6 ut ie lm high.eq y8 wax0 wax1 wax2 y0 y4 y6
    ·exact FQ.g17 _k17 29 m8 x3 m4 m6 x8 x6 ut ie lm high.eq y8 wax0 wax1 wax2 y0 y4 y6
   ·rcases se y8 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨y0,y4⟩|⟨y0,y4,t0,y6⟩|⟨y0,y4,t0,y6⟩|⟨y0,y4,t0,y6,w0⟩|⟨y0,y4,t0,y6,w0⟩
     ·exact FQ.g17 _k17 30 m8 m9 x3 m4 x0 x8 x6 m2 av ie lm high.eq high.w2 y8 wax0 y7 y4
     ·exact FQ.g17 _k17 31 m8 m9 x3 m4 x0 m6 x8 x6 ut high.eq high.w2 y8 wax0 y7 y0 y4 y6
     ·exact FQ.g17 _k18 0 m8 m9 x3 x0 x8 x6 ut ie lm high.eq high.w2 high.w5 y8 wax0 y7 y0 y6
     ·exact FQ.g17 _k18 1 m8 m9 x3 m4 m6 x8 x6 ut ie lm high.eq y8 wax0 y7 y0 y4 y6
     ·exact FQ.g17 _k18 1 m8 m9 x3 m4 m6 x8 x6 ut ie lm high.eq y8 wax0 y7 y0 y4 y6
    ·rcases h.mains60 high with ⟨y0,y4⟩|⟨y0,y4,t0,y6⟩|⟨y0,y4,t0,y6⟩|⟨y0,y4,t0,y6,w0⟩|⟨y0,y4,t0,y6,w0⟩
     ·exact FQ.g17 _k18 2 m8 m9 x3 m4 x0 x8 x6 m2 av ie lm high.eq high.w2 y8 wax1 ge8 y4
     ·exact FQ.g17 _k18 3 m8 m9 x3 m4 x0 m6 x8 x6 ut high.eq high.w2 y8 wax1 ge8 y0 y4 y6
     ·exact FQ.g17 _k18 4 m8 m9 x3 x0 x8 x6 ut ie lm high.eq high.w2 high.w5 y8 wax1 ge8 y0 y6
     ·exact FQ.g17 _k18 5 m8 m9 x3 m4 m6 x8 x6 ut ie lm high.eq y8 wax1 ge8 y0 y4 y6
     ·exact FQ.g17 _k18 5 m8 m9 x3 m4 m6 x8 x6 ut ie lm high.eq y8 wax1 ge8 y0 y4 y6
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g17 _k18 6 m9 x3 m4 x0 x8 x9 x6 m3 m0 un av lm high.eq high.w2 y8 t9 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g17 _k18 7 m9 x3 m4 x0 x8 x9 x6 m3 m0 un av lm high.eq high.w2 y8 t9 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g17 _k18 8 m9 x3 m4 x0 x8 x9 x6 m3 m0 un av lm high.eq high.w2 y8 t9 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
