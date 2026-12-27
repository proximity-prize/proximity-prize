import ProximityPrize.SubmissionBinaryLower.WidePrice73
import ProximityPrize.SubmissionBinaryLower.BandChoice73
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F415_0
open ProximityPrize.SubmissionBinaryLower.FQ.S
def l1:=m 4 (a (s v3 v4) v7)
def l2:=a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15)
def l3:=s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)
def l4:=m 4 (a (s v0 v1) v2)
def l5:=a (a (a (a (a (a (a (m 3732513382400 (s v0 v1)) (m 3638550874112 v1)) (m (-3604389324800) v2)) (m 935352436832 v3)) (m 1991260043168 (s v4 v5))) (m (-2926612480000) v6)) (m (-548325310368) (s v7 v5))) (m 79346872462 v8)
def l6:=m (-2) (k 128)
def l7:=s (m 8 v3) (m 4 v7)
def l8:=m 2 (k 128)
def l9:=m 3 (k 128)
def la:=m (-3) (k 128)
def lb:=s (m 4 v11) (m 2 (a v4 v0))
def lc:=s (s (s (a (m 5 (a (a l7 v16) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v16)
def ld:=m 2 v11
def lf:=s (a (a (s (m 2 v4) v7) z1) v6) v16
def lg:=s v10 (m 2 v5)
def lh:=m 4 (s (s (a v16 ld) v7) v4)
def li:=m 4 (s (s (a v17 ld) v7) v4)
def lj:=m 4 (k 128)
def lk:=s v0 (m 2 v1)
def ll:=s (a (m 3 v6) v2) (m 2 v0)
def lm:=m (-6) (k 128)
def ln:=s v4 v6
def fH:=L (k 2) v0
def e9:=L v0 z0
def ij:=L v1 z0
def j0:=L lk (m 4 z0)
def ji:=L v0 (k 128)
def jr:=L (m 4 v1) v0
def jy:=L (k 128) v1
def hA:=L (m 4 v0) v1
def jL:=L v1 l8
def g3:=L (k 128) v0
def hI:=L v1 l9
def hR:=L v0 (k 174)
def i2:=L (m 4 (a (k 43) z1)) lk
def V:=L z0 v1
def i4:=L (s v1 (m 2 v0)) (m 4 (k 43))
def i5:=L (a (k 174) z1) v1
def ia:=L (m 4 (a (k 44) z1)) lk
def ic:=L z1 v1
def ig:=L v0 (k 180)
def ih:=L (a lk z1) v2
def ik:=L v2 lk
def io:=L v0 (s v1 (m 2 v2))
def it:=L (a (s v1 (m 2 v2)) z1) v0
def fM:=E l4 (n (k 128))
def he:=L l4 l6
def iC:=L l4 (m 128 (n (k 3)))
def iK:=L l4 la
def iN:=L z0 l4
def dv:=L l4 z0
def eh:=E l4 l8
def eY:=L l9 l4
def fT:=E l4 (k 128)
def f2:=L l4 (k 128)
def hv:=L l8 l4
def fY:=L (m 5 (k 128)) l4
def fZ:=L (m 7 (k 128)) l4
def jf:=L z0 (a (a v0 v1) v2)
def jg:=L (s v3 v4) (m 2 (k 31))
def bm:=L z0 v5
def jh:=L (a (a v4 v2) v5) z1
def jj:=L (m 4 (a (s v0 v3) v1)) l6
def b:=L z0 v0
def jk:=L (a v1 v0) v2
def jl:=G (m 2 (s (m 3 v3) (m 2 v4))) (a (m 3 (s v5 v1)) v2)
def jm:=L (k 3) v5
def jn:=L (k 128) v4
def jo:=L (m 2 (a (k 42) z1)) (s v3 v2)
def jp:=L v3 (k 86)
def jq:=G (m 2 (s (m 3 v1) (m 2 v0))) (a (m 3 (s v2 v3)) v4)
def bF:=L v5 z0
def hx:=L v4 z1
def js:=L (k 2) (s (a (m 3 v4) v5) (m 2 v3))
def f:=L z0 v2
def jt:=L (s v1 v4) (m 2 (k 42))
def ju:=L (s (a (a (s (m 2 v1) v2) z1) v3) v4) (s (a (m 3 v3) v5) (m 2 v0))
def jv:=L v2 (s (a (m 2 v1) v0) (m 4 v5))
def hy:=L v3 z1
def hz:=E v5 z1
def jw:=E v4 z1
def jx:=L v0 (s (a (m 2 v1) v2) (m 4 v3))
def jz:=L (s (a (a (s (m 2 v1) v0) z1) v4) v5) (s (a (m 3 v4) v3) (m 2 v2))
def jA:=E v3 z1
def jB:=L (a v2 v3) v0
def g0:=L (a (k 89) z1) v4
def ep:=L z0 v3
def jC:=L v5 (k 83)
def jD:=L (a (s (m 4 v3) (m 3 v2)) v1) (s (m 2 v5) v6)
def jE:=E (m 4 (a (s v5 v4) v6)) (m 5 (k 128))
def jF:=L v0 (a v1 v2)
def jG:=L (s (m 2 v0) (m 2 v2)) v4
def jH:=L (a (a (s (m 8 v5) (m 4 v0)) v4) v3) (s (a (k 34) (m 31 v2)) z1)
def t:=L z0 v6
def g1:=L z0 v7
def jI:=L (a v2 v7) z1
def jJ:=L (a (s (m 4 v7) (m 3 v2)) v6) (s (m 2 v5) v0)
def jK:=E (m 4 (a (s v5 v1) v0)) (k 128)
def hB:=L (a (s (m 4 v0) (m 3 v1)) v2) (s (m 2 v3) v4)
def hC:=L v4 (a v5 v1)
def hD:=L (s (m 2 v4) (m 2 v1)) v7
def hE:=L (a (a (s (m 8 v3) (m 4 v4)) v7) v6) (s (a (k 34) (m 31 v1)) z1)
def hF:=L (a v1 v0) z1
def jM:=E (m 4 (a (s v3 v5) v4)) l8
def jN:=L l9 (m 4 (a (s v3 v5) v4))
def jO:=L (a v0 z1) v1
def jP:=E v1 (s (a (m 2 v2) v3) v0)
def b3:=L z0 v4
def hG:=L (a v5 v6) z1
def jQ:=L (a (s (m 4 v6) (m 3 v5)) v4) (s (m 2 v7) v1)
def jR:=E (m 4 (a (s v7 v0) v1)) (m 0 (k 128))
def g2:=L (k 128) v2
def jS:=L (a v2 v0) z1
def jT:=E (m 4 (a (s v3 v4) v5)) (m 1 (k 128))
def jU:=L (a v4 z1) v5
def jV:=L (a (s (m 4 v0) (m 3 v2)) v6) (s (m 2 v3) v5)
def jW:=E v5 (s (a (m 2 v7) v1) v4)
def jX:=L (k 128) v7
def jY:=L v0 (k 69)
def hH:=E v1 (s (a (m 2 v2) v3) v4)
def jZ:=L (a (s (m 4 v6) (m 3 v5)) v7) (s (m 2 v0) v1)
def l0:=E (m 4 (a (s v0 v4) v1)) l9
def hJ:=L (a v5 v6) (a (a (s (s (a (s (m 2 v7) v1) (m 3 v0)) (m 4 v8)) v6) v3) v0)
def d:=L z0 v8
def eN:=L v5 z1
def hK:=L (s v4 v5) (m 2 (k 57))
def hL:=E (m 4 (a (s v7 v4) v1)) l9
def hM:=L (a v0 v1) z1
def hN:=E v2 (s (a (m 2 v3) v4) v5)
def hO:=L (a (s (m 4 v1) (m 3 v0)) v6) (s (m 2 v7) v2)
def hP:=L v8 z1
def hQ:=L (a v5 z1) v2
def hS:=L (s (a (a (s (m 2 v5) v2) z1) v8) v4) (s (a (m 3 v8) v1) (m 2 v0))
def hT:=L (k 128) v3
def hU:=E (m 4 (a (s v7 v5) v2)) l9
def hV:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v0) (m 4 v1)) v2) v3)) (m 15 v3)) (m 42 v4)) (k 31)) (m 15 v2)) (m 20 (s (a (a (s (m 2 v5) v1) z1) v3) v2))) (m 2 v6)
def hW:=L (a v4 v7) z1
def hX:=L z0 (s (a (s (m 2 v5) v1) v3) v2)
def hY:=L v6 (k 373)
def hZ:=E v1 (s (a (m 2 v8) v2) v5)
def i0:=E v8 (k 128)
def i1:=L (s v5 v3) (m 2 (k 42))
def i3:=E (m 4 (a (s v0 v5) v1)) (m 6 (k 128))
def g:=T (a (a (a (a (a (a l5 (m 53450586112 v9)) (m 79264789632 v10)) (m 115838297344 v11)) (m 13727947002 v12)) (m 95897486586 v13)) (m 12346219193 v14)) z0
def eO:=E (a (s v3 v4) v7) z0
def bE:=L v6 v4
def A:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def bo:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def c:=L v1 v0
def I:=L z0 v9
def bd:=L z0 v10
def eP:=L z0 v11
def bp:=L z0 v12
def h7:=L z0 v13
def h8:=L z0 v14
def bf:=L (m 0 (k 128)) v14
def bt:=L (m 0 (k 128)) v13
def bq:=L (a (a v6 v0) v2) z1
def cE:=L z0 (a (a v3 v7) v0)
def cF:=L v5 (a v3 v0)
def bI:=L (a v2 v5) z1
def e:=L (m 2 v5) v10
def j:=L (n (k 128)) v11
def bL:=L (m 3 l1) v12
def h9:=L l6 v13
def ea:=L (m 2 v2) (a v3 v0)
def D:=L l6 v14
def eQ:=L l1 (n (k 128))
def eR:=L (n v0) v3
def bi:=L v6 z1
def bz:=L v2 z0
def bS:=L (a lm (m 1 l1)) v13
def bY:=L (a l6 (m 0 l1)) v14
def i6:=L l1 (m 128 (n (k 3)))
def fI:=L (m 4 (a z0 z1)) lg
def eb:=L (m 2 (a (k 31) z1)) ln
def b1:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def fJ:=L (m 128 (a (n (k 3)) z1)) l1
def i7:=L v3 z0
def i8:=L (a z0 z1) v3
def i9:=L l1 la
def cY:=L l1 l6
def ib:=L lj v14
def fK:=E v2 z1
def bZ:=L (s (a (s (m 5 (a (a l7 v15) v6)) (m 40 v4)) (m 10 v15)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def b6:=L v15 (a (a (m 2 v4) v0) z1)
def cZ:=L v3 (s v15 (m 2 v7))
def U:=L (m (-4) (k 128)) v12
def W:=L la v13
def N:=E l1 (k 128)
def dh:=L (s l3 (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def bB:=L v7 (a v4 v0)
def J:=L v10 z0
def di:=L z0 (a l2 (m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))))
def dj:=L z0 (a l2 (m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))))
def cG:=L (s l3 (m 20 (s (a v15 (k 3)) (m 4 v7)))) (m 2 v9)
def dk:=L z0 (a l2 (m 20 (a (s (a (s (m 3 v4) (m 2 v15)) (m 2 (s z1 v6))) v6) z1)))
def ie:=L z0 v15
def dl:=L z0 (a (m 6 l2) (m 20 (a (a (s (a (a (s (n v15) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))))
def dm:=L z0 (a (m 12 l2) (m 20 (a (s (a (a (s (m (-4) v15) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))))
def eS:=L v15 (m 2 v4)
def cg:=L (a v4 (m 2 v7)) (m 2 v15)
def dn:=L (s l3 (m 20 (a (s (m 3 v4) (m 2 v15)) (k 3)))) (m 2 v9)
def d0:=L (s l3 (m 10 (a (s (s (m 7 v15) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def bT:=L (s l3 (m 20 (a (s (s (m 3 v15) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def dp:=L (k 2) v4
def bP:=L (a v2 (m 3 v5)) v15
def dq:=E v15 z1
def cn:=L (m 2 v5) (a v4 v0)
def ct:=L (s (a (a (s (m 5 (a (a l7 v15) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def cu:=L (m (-8) (k 128)) v12
def bv:=L lm v13
def ch:=E l1 l8
def cv:=L (m (-12) (k 128)) v12
def ci:=L l9 l1
def eT:=L (a (s v15 (m 2 v7)) z1) v3
def d1:=L (a (a (s (s l7 (k 34)) (m 31 v0)) v15) v6) v9
def ii:=L z1 (a v3 v0)
def r:=T (a (a (a (a (a (a (a (a l5 (m 3604389324800 v6)) (m 53450586112 v9)) (m 79264789632 v10)) (m (-1186982070296) v11)) (m 115838297344 v12)) (m 13727947002 v13)) (m 95897486586 v14)) (m 12346219193 v15)) z0
def d2:=L (s ld v0) v4
def b4:=L (a v0 v2) v6
def ba:=L (n (k 128)) v12
def eU:=L (a (m (-12) (k 128)) (m 3 l1)) v13
def ha:=L (a lm (m 1 l1)) v14
def b0:=L l6 v15
def br:=L (k 128) v11
def il:=L z0 l1
def bA:=L lm v14
def cw:=L (m (-12) (k 128)) v13
def eV:=L (s (m 3 l1) (m 15 (k 128))) v13
def im:=L l8 l1
def bJ:=E v3 (s v4 v7)
def bk:=E v11 (k 128)
def ip:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def cx:=L l8 v15
def hb:=L (m 6 (k 128)) v14
def iq:=L lj v12
def hc:=L (m 2 v2) v4
def b5:=L (s v11 (k 128)) v8
def eW:=L (m 9 (k 128)) v13
def ir:=L v3 (k 70)
def fL:=L (m 2 (a (k 57) z1)) ln
def cH:=L (m (-4) (k 128)) v14
def dr:=E l1 l9
def ds:=L lj v15
def iu:=L (a (k 70) z1) v3
def iv:=L (a z0 z1) v6
def iw:=L v3 (k 83)
def ec:=L (m 0 (k 128)) v15
def ed:=E l1 (m 5 (k 128))
def ix:=L (a (k 83) z1) v3
def dt:=L (s v15 v16) (a (m 2 v4) (m 2 v0))
def du:=L z0 (s v15 v16)
def iy:=L v15 (a z1 (s v15 v16))
def iz:=L (s v15 v16) (m 2 z0)
def hd:=L l1 z0
def d3:=L (a ld v16) (a v7 v4)
def bU:=L z0 v16
def bl:=L (a v2 (m 3 v5)) v16
def bQ:=L (a (a (s (s l7 (k 34)) (m 31 v0)) v16) v6) v9
def ee:=L v7 v4
def fN:=L (a (k 128) v6) v4
def ef:=L (a v0 v2) z1
def bK:=L (m (-4) (k 128)) v13
def hf:=L (m 5 (k 128)) l1
def d4:=L (m 7 (k 128)) l1
def bV:=L lb v16
def iA:=L v16 (k 128)
def hg:=L (m (-5) (k 128)) v13
def d5:=L (s v16 (k 128)) v12
def hh:=L l8 v13
def iB:=L v16 l8
def hi:=L l8 v12
def iD:=L v16 l9
def iE:=L (a v4 z1) v7
def b7:=E v7 (s (a ld v16) v4)
def iF:=L (m (-9) (k 128)) v13
def fO:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v16) v0)
def iG:=L (a z0 z1) v0
def iH:=L (a (k 69) z1) v3
def iI:=L v16 z1
def iJ:=L (k 2) v16
def fP:=L (k 3) v16
def hj:=L (k 2) v10
def iL:=E l1 lj
def iM:=L v4 (k 89)
def hk:=E v16 z1
def cj:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def bw:=G (m 2 (s (m 3 v4) ld)) (a (m 3 (s v16 v0)) v6)
def ck:=L (s (a (a (s (m 5 (a (a l7 v16) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def hl:=L ln (m 2 (k 42))
def bM:=L la v14
def bN:=E l1 (m 6 (k 128))
def hm:=L v3 (k 106)
def cI:=L (m 2 (a (k 42) z1)) ln
def hn:=L lg (m 4 (k 42))
def fQ:=L (a (k 106) z1) v3
def iO:=L lg (m 4 (k 43))
def iP:=L (m 4 (a (k 43) z1)) lg
def ho:=L ln (m 2 (k 43))
def iQ:=L lg (m 4 (k 44))
def iR:=L (a (k 86) z1) v4
def iS:=L (a (k 180) z1) v10
def hp:=L (m 5 v7) (a (a (s (a (m 4 v11) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def iT:=L (m 2 (a (k 43) z1)) ln
def iU:=L ll lf
def iV:=L (a (k 373) z1) v9
def eg:=L (s lc (m 20 lf)) (m 2 v9)
def iW:=L v9 (k 399)
def hq:=L z0 (s (a (s (m 2 v4) v7) v6) v16)
def iX:=L (a (k 399) z1) v9
def eX:=L (s lc (m 20 ll)) (m 2 v9)
def fR:=L (k 2) ll
def cJ:=L (s (s (a (m 5 (a (a l7 v16) v6)) (m 35 v6)) (k 25)) (m 21 v0)) v9
def cK:=L lf z0
def ei:=L (m (-8) (k 128)) v13
def ej:=L (m 8 (k 128)) l1
def d6:=E v8 v11
def iY:=L l1 (m 9 (k 128))
def d7:=E v11 l8
def iZ:=E l1 (m 10 (k 128))
def ek:=L (m 11 (k 128)) l1
def hr:=L ld (m 3 v8)
def j1:=L l1 (m 15 (k 128))
def fS:=E v11 l9
def j2:=L (m 17 (k 128)) l1
def j3:=L lj v8
def j4:=L lj v11
def el:=L lh v17
def j5:=L v17 (k 128)
def eZ:=L (s v17 (k 128)) v12
def j6:=L v17 l8
def j7:=L v17 l9
def j8:=L (a l6 (m 2 v17)) v14
def hs:=L v16 (s (m 4 v11) (k 128))
def f0:=L (a la (m 3 v18)) v13
def j9:=L lb v18
def f1:=L (a l6 (m 0 v16)) v15
def ht:=L lb v17
def ca:=L l8 v11
def fU:=L (m 4 v11) v12
def em:=L (a l6 (m 2 v16)) v14
def ja:=L (a la (m 3 v17)) v13
def f3:=L (a l6 (m 0 v18)) v15
def f4:=L (a l6 (m 2 v18)) v14
def en:=L (a la (m 3 v19)) v13
def jb:=L lh v19
def jc:=L (a l6 (m 0 v17)) v15
def jd:=L lh v18
def cy:=L li v18
def eo:=L z0 v17
def hu:=L (a la (m 3 v16)) v13
def cL:=L (s v18 (k 128)) v12
def hw:=L (a l6 (m 2 v19)) v14
def cz:=L (a v2 (m 3 v5)) v17
def fV:=L li v19
def fW:=L lb v19
def je:=L li v16
def fX:=L (a l6 (m 0 v19)) v15
def h:Int:=115838297344
def i:Int:=79346872462
def l:Int:=12346219193
def o:Int:=13727947002
def q:Int:=95897486586
def w:Int:=93962508288
def x:Int:=41183841006
def y:Int:=287692459758
def z:Int:=37038657579
def B:Int:=347514892032
def M:Int:=238040617386
def b2:Int:=53450586112
def b8:Int:=79264789632
def b9:Int:=281887524864
def bb:Int:=237794368896
def bc:Int:=26725293056
def be:Int:=160351758336
def bg:=-501091039768
def bh:Int:=721467366400
def bj:Int:=642202576768
def bn:Int:=1284405153536
def bs:Int:=230652026880
def bu:Int:=267252930560
def bx:Int:=1926607730304
def bC:Int:=2164402099200
def bD:Int:=2725286615040
def bG:Int:=1442934732800
def bH:Int:=1483677747200
def bO:Int:=6240317726720
def bR:Int:=3853215460608
def bW:=-1503273119304
def bX:Int:=691956080640
def cb:Int:=0xfceedd6800
def cc:Int:=1162496389120
def cd:Int:=2033330534400
def ce:Int:=23743364000
def cf:Int:=373923010560
def cl:Int:=400879395840
def cm:Int:=801758791680
def co:Int:=0xf5da8df700
def cp:Int:=1201790222336
def cq:Int:=33634388704
def cr:Int:=3604389324800
def cs:Int:=414666024960
def cA:Int:=677776844800
def cB:Int:=788095537152
def cC:Int:=882058045440
def cD:Int:=908428871680
def cM:Int:=0xa2958119000
def cN:Int:=0xadfd610a69e
def cO:Int:=0xeab6c98d00
def cP:Int:=0xeeb5282b00
def cQ:Int:=0xf46f4925000
def cR:Int:=1138010707944
def cS:Int:=13362646528
def cT:Int:=1959266484992
def cU:Int:=19816197408
def cV:Int:=2203084013824
def cW:Int:=294209315840
def cX:Int:=359519508480
def d8:=-1162496389120
def d9:Int:=123551523018
def da:Int:=2018183608320
def db:Int:=207190913512
def dc:Int:=2285436538880
def dd:Int:=2792986014720
def de:Int:=2926612480000
def df:Int:=80175879168
def dg:Int:=8064017680312
def dw:=-238040617386
def dx:Int:=1121769031680
def dy:Int:=1188971844480
def dz:Int:=1190203086930
def dA:Int:=126361438720
def dB:Int:=132715375744
def dC:Int:=1438462298790
def dD:Int:=1447076843520
def dE:Int:=1496847503360
def dF:Int:=185193287895
def dG:Int:=2035495475200
def dH:Int:=205919205030
def dI:Int:=2116120259456
def dJ:Int:=2267507799040
def dK:Int:=2305031910984
def dL:Int:=2364286611456
def dM:Int:=2378319989760
def dN:Int:=2646174136320
def dO:Int:=2793897104256
def dP:Int:=282365151872
def dQ:Int:=3087195330560
def dR:Int:=3259017738240
def dS:Int:=396737285120
def dT:Int:=423313315744
def dU:Int:=424703150080
def dV:Int:=441273186080
def dW:Int:=4451033241600
def dX:Int:=4479742530560
def dY:Int:=4649969899520
def dZ:Int:=47096649088
def e0:Int:=507549475840
def e1:Int:=534505861120
def e2:Int:=5362594744320
def e3:Int:=59448592224
def e4:Int:=6054550824960
def e5:Int:=6681323264
def e6:Int:=6856309616640
def e7:Int:=7658068408320
def e8:Int:=966483752960
def er:=-3150537290824
def es:=-499268860696
def et:Int:=1177503981312
def eu:Int:=1179823912960
def ev:Int:=1244772758720
def ew:Int:=1295933675520
def ey:Int:=1401448294400
def ez:Int:=161298183904
def eA:Int:=1716383045376
def eB:Int:=1737574460160
def eC:Int:=2044554434560
def eD:Int:=2486290962144
def eE:Int:=2672529305600
def eF:Int:=481748551680
def eG:Int:=501091039768
def eH:Int:=52757309440
def eI:Int:=5812481945600
def eJ:Int:=6107308134400
def eK:Int:=765157888000
def eL:Int:=7680438511262
def eM:Int:=949171886080
def f5:=-935352436832
def f6:Int:=0x9ed7f98d800
def f7:Int:=0xc64a6b3f800
def f8:Int:=100903166112
def f9:Int:=11983983616
def fa:Int:=134537554816
def fb:Int:=1369893509358
def fc:Int:=1377007667200
def fd:Int:=1409437624320
def fe:Int:=1469891118080
def ff:Int:=1485343383040
def fg:Int:=1503273119304
def fh:Int:=1870770513920
def fi:Int:=191794973172
def fj:Int:=199272593664
def fk:Int:=2154873126912
def fl:Int:=266226294912
def fm:Int:=26812973721600
def fo:Int:=2775057274880
def fp:Int:=279231657472
def fq:Int:=2906240972800
def fr:Int:=30452513879040
def fs:Int:=33742268820480
def ft:Int:=340739281432
def fu:Int:=3414032123832
def fv:Int:=3573983803136
def fw:Int:=360733683200
def fx:Int:=382903420416
def fy:Int:=4328804198400
def fz:Int:=4410290227200
def fA:Int:=535532496768
def fB:Int:=5608845158400
def fC:Int:=593471098880
def fD:Int:=805900902400
def fE:Int:=871872291840
def fF:Int:=877049438464
def fG:Int:=8779837440000
def g4:=-7456445678440
def g5:Int:=0x92fb7490800
def g6:Int:=0xb1c79ec7438
def g7:Int:=0xcf1f39c0800
def g8:Int:=0xe6ac25ba968
def g9:Int:=0xe8f03a712f0
def ga:Int:=0xf2bc814d00
def gb:Int:=0xf2d5a4b380
def gc:Int:=1107635197834
def gd:Int:=111115972737
def gf:Int:=1122462308352
def gg:Int:=121497190518
def gh:Int:=1497806582088
def gi:Int:=1551674478090
def gj:Int:=160612370600
def gk:Int:=1664560582272
def gl:Int:=1666284321702
def gm:Int:=172935849306
def gn:Int:=1745790427260
def go:Int:=17824902783336
def gp:Int:=2013847218306
def gq:Int:=21416491825872
def gr:Int:=2144396518341
def gs:Int:=240527637504
def gu:Int:=259270603053
def gv:Int:=2678902379461
def gw:Int:=27784757975040
def gx:Int:=28357773872142
def gy:Int:=288286887042
def gz:Int:=2997121139771
def gA:Int:=3010815657792
def gB:Int:=3410338201600
def gC:Int:=3638550874112
def gD:Int:=378869822287
def gE:Int:=396734362310
def gF:Int:=441330927400
def gG:Int:=469812541440
def gH:Int:=472491763568
def gI:Int:=479487432930
def gJ:Int:=4932781793280
def gK:Int:=4978703844411
def gL:Int:=497904957440
def gM:Int:=517164474200
def gN:Int:=5396529509696
def gO:Int:=553817598917
def gP:Int:=5707978442144
def gQ:Int:=575384919516
def gR:Int:=5779823190912
def gS:Int:=579191486720
def gT:Int:=5962303009440
def gU:Int:=607268185029
def gV:Int:=609959591912
def gW:Int:=628088553400
def gX:Int:=6493206297600
def gY:Int:=703922100200
def gZ:Int:=711938394112
def h0:Int:=714121852158
def h1:Int:=7651283646110
def h2:Int:=8185820341888
def h3:Int:=845662574592
def h4:Int:=863077379274
def h5:Int:=880929766134
def h6:Int:=915721801654
@[reducible] def c0:List FQ.C:=[p [fH,e9] [1,1],p [e9,fH] [1,1]]
@[reducible] def c1:List FQ.C:=[p [fH,ij,j0] [1,2,1],p [ji,jr,jy] [1,1,4],p [hA,jL,g3] [1,1,4],p [hA,hI,g3] [1,1,4],p [hR,i2,V] [1,1,2],p [e9,i4,i5] [2,1,1],p [ia,ic,ig] [1,2,1]]
@[reducible] def c2:List FQ.C:=[p [ih,ik] [1,1],p [io,it] [1,1],p [fM,he] [-1,1],p [fM,iC] [-1,1],p [fM,iK] [-1,1],p [iN,he] [1,1],p [dv,eh] [1,-1],p [dv,eY] [1,1],p [fT,dv] [-1,1],p [fT,eh] [1,-1],p [fT,eY] [1,1],p [f2,hv] [1,1],p [dv,hv] [1,1],p [eh,eY] [1,1],p [f2,eY] [1,1],p [dv,fY] [1,1],p [f2,fY] [1,1],p [eh,fY] [1,1],p [dv,fZ] [1,1],p [f2,fZ] [1,1],p [eh,fZ] [1,1]]
@[reducible] def c3:List FQ.C:=[p [jf,jg,bm,jh,jj] [4,4,4,4,1],p [b,jk,jl,jm,jn,jo,jp] [3,3,1,3,4,2,8],p [g3,jq,bF,hx,js,f,jt] [8,2,3,19,3,6,12],p [b,ju,jv,hy,hz,jw] [1,1,1,2,-3,1],p [jx,jz,f,hx,jA,hz] [1,1,1,2,-3,1]]
@[reducible] def c4:List FQ.C:=[p [e9,V,jB,g0,ep,jC,jD,jE] [12,4,12,4,28,12,4,-1]]
@[reducible] def c5:List FQ.C:=[p [jF,ep,jG,jH,t,g1,jI,jJ,jK] [4,1,1,1,2,51,43,2,-1],p [hB,hC,t,hD,hE,f,b,hF,jM] [2,4,1,1,1,2,51,43,-1],p [hB,hC,t,hD,hE,f,b,hF,jN] [2,4,1,1,1,2,51,43,1],p [jO,jP,b3,hG,t,jQ,ep,jR,g2] [5,-1,2,6,14,2,1,1,2],p [b,V,jS,jT,t,jU,jV,jW,jX] [14,1,6,1,2,5,2,-1,2],p [jY,hH,hG,t,ep,jZ,g1,g2,l0] [20,-4,24,56,4,8,8,8,-1]]
@[reducible] def c6:List FQ.C:=[p [e9,hH,hJ,d,ep,t,eN,g2,hK,hL] [8,-6,2,8,4,4,8,12,10,1],p [hM,hN,hO,hP,hQ,t,hS,hT,V,hU] [2,-2,2,4,2,2,2,4,8,1],p [hV,g1,hW,hX,hY,hZ,i0,hy,i1,i3] [1,42,42,15,2,25,50,20,5,-10]]
@[reducible] def c7:List FQ.C:=[p [g,eO,bE,A,bo,d,c,b,I,bd,f,eP,bp,h7,h8] [1,f5,bh,bH,bh,i,w,fk,b2,b8,fD,h,o,q,l],p [g,eO,bE,A,bo,d,c,b,I,bd,f,eP,bp,h7,bf] [1,f5,bh,bH,bh,i,w,fk,b2,b8,fD,h,o,q,l],p [g,eO,bE,A,bo,d,c,b,I,bd,f,eP,bp,bt,h8] [1,f5,bh,bH,bh,i,w,fk,b2,b8,fD,h,o,q,l],p [g,eO,bE,A,bo,d,c,b,I,bd,f,eP,bp,bt,bf] [1,f5,bh,bH,bh,i,w,fk,b2,b8,fD,h,o,q,l],p [g,bq,cE,d,c,b,cF,I,bI,e,j,bL,h9,ea,D,eQ] [3,fG,fy,M,b9,f6,fv,be,fp,bb,B,x,y,fF,z,fb],p [g,bq,cE,d,c,b,cF,I,bI,e,j,bL,h9,ea,bf,eQ] [3,fG,fy,M,b9,f6,fv,be,fp,bb,B,x,y,fF,z,fb],p [g,bq,cE,d,c,b,cF,I,bI,e,j,bL,bt,ea,D,eQ] [3,fG,fy,M,b9,f6,fv,be,fp,bb,B,x,y,fF,z,fb],p [g,bq,cE,d,c,b,cF,I,bI,e,j,bL,bt,ea,bf,eQ] [3,fG,fy,M,b9,f6,fv,be,fp,bb,B,x,y,fF,z,fb],p [g,eR,bi,cE,e,d,c,cF,I,bz,b,j,bL,bS,bY,i6] [1,fj,de,bG,b8,i,w,bn,b2,cr,gZ,h,o,q,l,fw],p [g,fI,bF,eb,bz,d,V,b1,b,I,j,bL,bS,bi,bY,fJ] [3,bb,bR,eI,4878456985600,M,cp,bH,6746506905600,be,B,x,y,2967355494400,z,370919436800],p [g,b1,i7,d,V,eb,bq,I,bF,e,f,j,bL,bS,bY,fJ] [1,1304047782400,2428465600000,i,1210085274112,2746982515200,179629964800,b2,bn,b8,1791431769600,h,o,q,l,326011945600],p [g,bz,bq,eb,d,c,i8,I,bF,e,b,j,bL,bS,bY] [1,2120711577600,bH,bG,i,w,bH,b2,bn,b8,5122228621312,h,o,q,l],p [g,eR,bi,cE,e,d,c,b,cF,I,bz,j,bL,bS,bY,i9] [1,fj,de,bG,b8,i,w,gZ,bn,b2,cr,h,o,q,l,fw],p [g,eR,bi,cE,e,d,c,b,cF,I,bz,j,bL,bS,cY,ib] [1,fj,de,bG,b8,i,w,gZ,bn,b2,cr,h,o,q,fw,l],p [g,e,bq,cE,b,d,c,ea,I,bI,j,bL,bS,fK,bY,cY] [1,b8,de,bG,gC,i,w,bH,b2,bn,h,o,q,-3573983803136,l,fw]]
@[reducible] def c8:List FQ.C:=[p [g,bZ,b6,bq,bo,bi,d,c,cZ,bd,bm,j,U,W,b,D,N] [3,b2,e6,e2,bD,dU,M,b9,e7,bb,dx,B,x,y,dW,z,er],p [g,b6,bq,bo,bi,d,c,cZ,bd,bm,bZ,j,U,W,b,bf,N] [3,e6,e2,bD,dU,M,b9,e7,bb,dx,b2,B,x,y,dW,z,er],p [g,b6,bq,bo,bi,d,c,cZ,bd,bm,bZ,j,U,bt,b,D,N] [3,e6,e2,bD,dU,M,b9,e7,bb,dx,b2,B,x,y,dW,z,er],p [g,b6,bq,bo,bi,d,c,cZ,bd,bm,bZ,j,U,bt,b,bf,N] [3,e6,e2,bD,dU,M,b9,e7,bb,dx,b2,B,x,y,dW,z,er],p [g,dh,A,f,b3,d,c,bB,b,J,e,j,U,W,b6,D,N] [1,bc,dd,dD,cf,i,w,cW,bs,bj,bh,h,o,q,bu,l,bg],p [g,A,f,b3,d,c,bB,b,J,e,dh,j,U,W,b6,bf,N] [1,dd,dD,cf,i,w,cW,bs,bj,bh,bc,h,o,q,bu,l,bg],p [g,A,f,b3,d,c,bB,b,J,e,dh,j,U,bt,b6,D,N] [1,dd,dD,cf,i,w,cW,bs,bj,bh,bc,h,o,q,bu,l,bg],p [g,A,f,b3,d,c,bB,b,J,e,dh,j,U,bt,b6,bf,N] [1,dd,dD,cf,i,w,cW,bs,bj,bh,bc,h,o,q,bu,l,bg],p [g,b3,b6,J,t,d,c,b,di,A,f,e,j,U,W,D,N] [1,cf,bu,bj,dE,i,w,bs,bc,dQ,dG,bh,h,o,q,l,bg],p [g,b6,dj,b3,A,d,c,J,bE,b,f,e,j,U,W,D,N] [1,bu,bc,cm,da,i,w,bj,106670080000,bs,431977891840,bh,h,o,q,l,bg],p [g,cG,dk,ie,b,d,c,J,A,f,e,j,U,W,b3,D,N] [25,299369500672,368762825728,2081799751680,9671890933760,1983671811550,2349062707200,0xe9a1c695b80,53230323210240,0xedefe610800,18036684160000,2895957433600,343198675050,2397437164650,24534512302080,308655479825,-0xb64bbd5ec58],p [g,dl,A,J,bE,b,d,c,b6,f,e,j,U,W,b3,D,N] [3,cS,e4,bx,eH,bX,M,b9,e1,ew,bC,B,x,y,eE,z,bW],p [g,dm,A,b,b6,t,d,c,J,f,e,j,U,W,b3,D,N] [3,e5,6589056686080,bX,bu,eF,M,b9,bx,2364945397760,bC,B,x,y,bD,z,bW],p [g,b3,A,f,b,d,c,eS,di,J,e,j,U,W,t,D,N] [1,cf,dQ,dG,gL,i,w,bu,bc,bj,bh,h,o,q,dE,l,bg],p [g,b,dj,eS,J,f,d,c,bE,b3,e,j,U,W,A,D,N] [1,gL,bc,bu,bj,431977891840,i,w,106670080000,cm,bh,h,o,q,da,l,bg],p [g,cG,dk,b3,b,d,c,t,f,bo,e,j,U,W,A,D,N] [1,cS,cS,533479225472,gL,i,w,468719264128,eA,bj,b8,h,o,q,da,l,bg],p [g,dl,b,bo,f,d,c,eS,t,b3,e,j,U,W,A,D,N] [3,cS,1226461941760,bx,5149149136128,M,b9,e1,1873850420864,798678884736,bb,B,x,y,e4,z,bW],p [g,dm,eS,b,f,b3,d,c,J,cg,e,j,U,W,A,D,N] [3,e5,749001482240,1440957562880,ey,2484412339200,M,b9,bx,240874275840,bC,B,x,y,eJ,z,bW],p [g,bo,f,A,d,c,b,bi,bd,bm,cG,j,U,W,b6,bf,N] [1,bG,eu,eM,i,w,eK,cl,b8,bG,bc,h,o,q,cm,l,bg],p [g,bo,f,A,d,c,b,bi,bd,bm,cG,j,U,bt,b6,D,N] [1,bG,eu,eM,i,w,eK,cl,b8,bG,bc,h,o,q,cm,l,bg],p [g,bo,f,A,d,c,b,bi,bd,bm,cG,j,U,bt,b6,bf,N] [1,bG,eu,eM,i,w,eK,cl,b8,bG,bc,h,o,q,cm,l,bg],p [g,dn,J,b,bE,A,d,c,cg,f,e,j,U,W,D,N] [1,bc,bj,bs,e0,dc,i,w,cl,e8,bh,h,o,q,l,bg],p [g,J,b,bE,A,d,c,cg,f,e,dn,j,U,W,bf,N] [1,bj,bs,e0,dc,i,w,cl,e8,bh,bc,h,o,q,l,bg],p [g,J,b,bE,A,d,c,cg,f,e,dn,j,U,bt,D,N] [1,bj,bs,e0,dc,i,w,cl,e8,bh,bc,h,o,q,l,bg],p [g,J,b,bE,A,d,c,cg,f,e,dn,j,U,bt,bf,N] [1,bj,bs,e0,dc,i,w,cl,e8,bh,bc,h,o,q,l,bg],p [g,b6,b,b3,f,d,c,di,A,J,e,j,U,W,t,D,N] [1,bu,bs,cf,dG,i,w,bc,dQ,bj,bh,h,o,q,dE,l,bg],p [g,b,b3,f,d,c,di,A,J,e,b6,j,U,W,t,bf,N] [1,bs,cf,dG,i,w,bc,dQ,bj,bh,bu,h,o,q,dE,l,bg],p [g,b6,dj,A,b,t,d,c,e,bo,b3,f,j,U,W,D,N] [1,bu,bc,da,bs,fA,i,w,b8,bj,fl,eA,h,o,q,l,bg],p [g,dj,A,b,t,d,c,e,bo,b3,f,b6,j,U,W,bf,N] [1,bc,da,bs,fA,i,w,b8,bj,fl,eA,bu,h,o,q,l,bg],p [g,d0,dk,f,bB,b3,d,c,A,b,J,e,j,U,W,D,N] [1,7288716288,19436576768,232290795520,cW,cD,i,w,1918340060160,303539189760,bj,bh,h,o,q,l,bg],p [g,dk,f,bB,b3,d,c,A,b,J,e,d0,j,U,W,bf,N] [1,19436576768,232290795520,cW,cD,i,w,1918340060160,303539189760,bj,bh,7288716288,h,o,q,l,bg],p [g,dl,bE,b,b3,d,c,A,b6,J,e,j,U,W,f,D,N] [3,cS,eH,bX,eE,M,b9,e4,e1,bx,bC,B,x,y,ew,z,bW]]
@[reducible] def c9:List FQ.C:=[p [g,bE,b,b3,d,c,A,b6,J,e,dl,j,U,W,f,bf,N] [3,eH,bX,eE,M,b9,e4,e1,bx,bC,cS,B,x,y,ew,z,bW],p [g,dm,bB,b,b3,d,c,A,b6,J,e,j,U,W,f,D,N] [3,e5,eF,bX,bD,M,b9,eJ,bu,bx,bC,B,x,y,ey,z,bW],p [g,bB,b,b3,d,c,A,b6,J,e,dm,j,U,W,f,bf,N] [3,eF,bX,bD,M,b9,eJ,bu,bx,bC,e5,B,x,y,ey,z,bW],p [g,bZ,bq,b,d,c,bo,bi,bd,bm,d0,j,U,bt,b6,D,N] [15,f9,fm,fs,dz,fd,f7,ff,dy,fB,fx,eB,dH,dC,fr,dF,g4],p [g,bZ,bq,b,d,c,bo,bi,bd,bm,d0,j,U,bt,b6,bf,N] [15,f9,fm,fs,dz,fd,f7,ff,dy,fB,fx,eB,dH,dC,fr,dF,g4],p [g,b6,f,b3,b,d,c,di,t,J,e,j,U,W,A,D,N] [1,bu,dG,cf,bs,i,w,bc,dE,bj,bh,h,o,q,dQ,l,bg],p [g,f,b3,b,d,c,di,t,J,e,b6,j,U,W,A,bf,N] [1,dG,cf,bs,i,w,bc,dE,bj,bh,bu,h,o,q,dQ,l,bg],p [g,b6,dj,e,t,d,c,bo,A,b,b3,f,j,U,W,D,N] [1,bu,bc,b8,fA,i,w,bj,da,bs,fl,eA,h,o,q,l,bg],p [g,dj,e,t,d,c,bo,A,b,b3,f,b6,j,U,W,bf,N] [1,bc,b8,fA,i,w,bj,da,bs,fl,eA,bu,h,o,q,l,bg],p [g,bT,dk,f,bB,b3,d,c,A,b,J,e,j,U,W,D,N] [5,40087939584,93538525696,1489446210560,1671486277120,4542144358400,gE,gG,9755696417280,1153260134400,3211012883840,3607336832000,gS,68639735010,gI,61731095965,-2505455198840],p [g,dk,f,bB,b3,d,c,A,b,J,e,bT,j,U,W,bf,N] [5,93538525696,1489446210560,1671486277120,4542144358400,gE,gG,9755696417280,1153260134400,3211012883840,3607336832000,40087939584,gS,68639735010,gI,61731095965,-2505455198840],p [g,dl,b,f,bE,b3,d,c,A,b6,J,e,j,U,W,D,N] [3,cS,bX,ew,eH,eE,M,b9,e4,e1,bx,bC,B,x,y,z,bW],p [g,b,f,bE,b3,d,c,A,b6,J,e,dl,j,U,W,bf,N] [3,bX,ew,eH,eE,M,b9,e4,e1,bx,bC,cS,B,x,y,z,bW],p [g,dm,b,bB,b3,d,c,A,b6,J,e,j,U,W,f,D,N] [3,e5,bX,eF,bD,M,b9,eJ,bu,bx,bC,B,x,y,ey,z,bW],p [g,b,bB,b3,d,c,A,b6,J,e,dm,j,U,W,f,bf,N] [3,bX,eF,bD,M,b9,eJ,bu,bx,bC,e5,B,x,y,ey,z,bW],p [g,A,b,bz,d,c,bE,bi,J,e,bT,j,U,bt,b6,D,N] [1,cs,bs,fo,i,w,cD,fe,bj,bh,bc,h,o,q,fh,l,bg],p [g,A,b,bz,d,c,bE,bi,J,e,bT,j,U,bt,b6,bf,N] [1,cs,bs,fo,i,w,cD,fe,bj,bh,bc,h,o,q,fh,l,bg],p [g,bT,A,bq,b,d,c,dp,bP,J,e,j,U,W,dq,D,N] [1,bc,cs,dM,dX,i,w,dY,dS,dZ,dA,h,o,q,dJ,l,bg],p [g,A,bq,b,d,c,dp,bP,J,e,bT,j,U,W,dq,bf,N] [1,cs,dM,dX,i,w,dY,dS,dZ,dA,bc,h,o,q,dJ,l,bg],p [g,A,bq,b,d,c,dp,bP,J,e,bT,j,U,bt,dq,D,N] [1,cs,dM,dX,i,w,dY,dS,dZ,dA,bc,h,o,q,dJ,l,bg],p [g,A,bq,b,d,c,dp,bP,J,e,bT,j,U,bt,dq,bf,N] [1,cs,dM,dX,i,w,dY,dS,dZ,dA,bc,h,o,q,dJ,l,bg],p [g,bZ,bB,cn,bP,d,c,ct,A,bo,b3,j,cu,bv,f,D,ch] [3,cq,1780935710144,605174802336,cm,M,b9,e3,8255076387136,59346148224,457248081120,B,x,y,6617435888000,z,-1632344136904],p [g,bZ,b6,bq,bo,bi,d,c,cZ,bd,bm,j,cu,bv,b,D,ch] [3,b2,e6,e2,bD,dU,M,b9,e7,bb,dx,B,x,y,dW,z,er],p [g,dh,A,f,b3,d,c,bB,b,J,e,j,cu,bv,b6,D,ch] [1,bc,dd,dD,cf,i,w,cW,bs,bj,bh,h,o,q,bu,l,bg],p [g,cG,bo,f,A,d,c,b,bi,bd,bm,j,cu,bv,b6,D,ch] [1,bc,bG,eu,eM,i,w,eK,cl,b8,bG,h,o,q,cm,l,bg],p [g,dn,J,b,bE,A,d,c,cg,f,e,j,cu,bv,D,ch] [1,bc,bj,bs,e0,dc,i,w,cl,e8,bh,h,o,q,l,bg],p [g,d0,bZ,bq,b,d,c,bo,bi,bd,bm,j,cu,bv,b6,D,ch] [15,fx,f9,fm,fs,dz,fd,f7,ff,dy,fB,eB,dH,dC,fr,dF,g4],p [g,bT,A,b,bz,d,c,bE,bi,J,e,j,cu,bv,b6,D,ch] [1,bc,cs,bs,fo,i,w,cD,fe,bj,bh,h,o,q,fh,l,bg],p [g,bT,A,bq,b,d,c,dp,bP,J,e,j,cu,bv,dq,D,ch] [1,bc,cs,dM,dX,i,w,dY,dS,dZ,dA,h,o,q,dJ,l,bg],p [g,bZ,bB,bo,cn,f,d,c,ct,A,b3,bP,j,cv,bv,D,ci] [3,cq,1780935710144,59346148224,605174802336,6617435888000,M,b9,e3,8255076387136,457248081120,cm,B,x,y,z,1632344136904],p [g,bZ,b6,bq,bo,bi,d,c,cZ,bd,bm,j,cv,bv,b,D,ci] [3,b2,e6,e2,bD,dU,M,b9,e7,bb,dx,B,x,y,dW,z,3150537290824],p [g,dh,A,f,b3,d,c,bB,b,J,e,j,cv,bv,b6,D,ci] [1,bc,dd,dD,cf,i,w,cW,bs,bj,bh,h,o,q,bu,l,eG]]
@[reducible] def c10:List FQ.C:=[p [g,cG,bo,f,A,d,c,b,bi,bd,bm,j,cv,bv,b6,D,ci] [1,bc,bG,eu,eM,i,w,eK,cl,b8,bG,h,o,q,cm,l,eG],p [g,dn,J,b,bE,A,d,c,cg,f,e,j,cv,bv,D,ci] [1,bc,bj,bs,e0,dc,i,w,cl,e8,bh,h,o,q,l,eG],p [g,d0,bZ,bq,b,d,c,bo,bi,bd,bm,j,cv,bv,b6,D,ci] [15,fx,f9,fm,fs,dz,fd,f7,ff,dy,fB,eB,dH,dC,fr,dF,7456445678440],p [g,bT,A,b,bz,d,c,bE,bi,J,e,j,cv,bv,b6,D,ci] [1,bc,cs,bs,fo,i,w,cD,fe,bj,bh,h,o,q,fh,l,eG],p [g,bT,A,bq,b,d,c,dp,bP,J,e,j,cv,bv,dq,D,ci] [1,bc,cs,dM,dX,i,w,dY,dS,dZ,dA,h,o,q,dJ,l,eG],p [g,bq,b,b1,eT,d,V,cg,d1,bF,e,bi,j,bL,bS,bY,cY] [3,2526631196672,2538364252160,2071634194432,0xae9c32a6800,M,1789746669568,6079734876160,be,bR,bb,6092854484992,B,x,y,z,2602134768640],p [g,cG,bq,b1,eT,d,V,cg,bF,e,b,j,bL,bS,bi,bY,cY] [3,df,3809445263360,1750930677760,0xd3f1e84e800,M,1469043152896,6079734876160,bR,bb,6386806452224,B,x,y,4569512780800,z,2602134768640],p [g,b,bz,b1,eT,d,V,d0,cg,bF,e,j,bL,bS,bi,bY,cY] [1,591867465728,913477847040,672727869440,5300336926720,i,578765361152,bc,1581156741120,bn,b8,h,o,q,dd,l,0xee3ffd9200],p [g,bi,bq,b1,eT,d,V,bT,cg,bF,e,j,bL,bS,b,bY,cY] [3,6707536225280,1671421818880,dc,0xe3804954800,M,2003549014016,df,5010723153920,bR,bb,B,x,y,2645265424384,z,3136640629760],p [g,bi,ct,eb,b,d,c,ii,I,bP,bz,eN,j,bL,bS,bY,cY] [1,1780920708320,cU,0xf3aedd3180,1917078758016,i,w,2672649591680,cq,99080987040,3505308337760,947529797600,h,o,q,l,99080987040],p [r,b,d2,b4,bi,d,c,cF,I,e,ba,eU,ha,eR,b0,br] [1,4316327718912,bG,cr,de,i,w,bn,b2,b8,h,o,q,fj,l,1698887395304],p [r,b1,il,b4,b,d,V,d2,I,bI,e,ba,eU,bA,t,b0,br] [3,bH,83226977042,cP,cT,M,cp,eI,be,bR,bb,B,x,y,cO,z,dg],p [r,b1,N,b,d,V,b4,d2,I,bI,e,ba,cw,bA,t,b0,br] [3,bH,40324545976,cT,M,cp,cP,eI,be,bR,bb,B,x,y,cO,z,dg],p [r,I,b1,d2,b4,b,d,V,br,bI,e,bp,eV,bA,t,b0,im] [3,be,bH,eI,cP,cT,M,cp,dg,bR,bb,B,x,y,cO,z,83226977042],p [r,I,b1,d2,b4,b,d,V,br,bI,e,ba,eV,bA,t,b0,ci] [3,be,bH,eI,cP,cT,M,cp,dg,bR,bb,B,x,y,cO,z,83226977042],p [r,b1,bJ,b,bk,V,t,ip,I,cn,e,cx,hb,iq,hc,b5,eW] [15,4525097291008,806490919520,24099495876480,0xf1c5f09a116,3115659666688,0x93f1bb89800,1446645722496,cm,9633038651520,dy,dF,dC,eB,17982725353984,dz,dH],p [r,bF,fI,ir,fL,bk,b5,b1,f,I,V,ba,bv,cH,b4,dr,ds] [1,bn,b8,7296159692800,4369547212800,gc,i,de,0xbf59466b800,b2,2832649971712,h,o,q,5047324057600,-594571792408,l],p [r,iu,fL,b1,V,b,bF,bk,fI,I,b5,ba,bv,cH,b4,dr,ds] [1,fC,1739670282240,296735549440,202773041152,5259753861120,bn,gc,b8,b2,i,h,o,q,2417447127040,62897440232,l],p [r,iv,I,f,iw,bk,V,b5,g0,b1,bF,e,ba,bt,bf,ec,ed] [3,cd,be,4116885555200,6746506905600,3322905593502,3450625857536,M,8061317580800,3732513382400,bR,bb,B,x,y,z,-521884362824],p [r,t,b,g0,bF,bk,c,bz,b5,I,ix,e,ba,bt,bf,ec,ed] [1,cA,gC,bG,bn,gc,w,cr,i,b2,bH,b8,h,o,q,l,137081327592]]
@[reducible] def c11:List FQ.C:=[p [g,d1,bB,b3,cn,dt,d,c,A,ct,f,bP,j,U,W,du,D,N] [1,cq,dP,dV,dT,ce,i,w,dO,cU,dI,dB,h,o,q,ce,l,es],p [g,bB,b3,cn,dt,d,c,A,ct,f,bP,d1,j,U,W,du,bf,N] [1,dP,dV,dT,ce,i,w,dO,cU,dI,dB,cq,h,o,q,ce,l,es],p [g,bB,b3,cn,dt,d,c,A,ct,f,bP,d1,j,U,bt,du,D,N] [1,dP,dV,dT,ce,i,w,dO,cU,dI,dB,cq,h,o,q,ce,l,es],p [g,bB,b3,cn,dt,d,c,A,ct,f,bP,d1,j,U,bt,du,bf,N] [1,dP,dV,dT,ce,i,w,dO,cU,dI,dB,cq,h,o,q,ce,l,es],p [g,d1,bB,b3,cn,dt,d,c,A,ct,f,bP,j,cu,bv,du,D,ch] [1,cq,dP,dV,dT,ce,i,w,dO,cU,dI,dB,h,o,q,ce,l,es],p [g,d1,bB,b3,cn,dt,d,c,A,ct,f,bP,j,cv,bv,du,D,ci] [1,cq,dP,dV,dT,ce,i,w,dO,cU,dI,dB,h,o,q,ce,l,499268860696],p [g,bF,iy,eb,bz,d,V,b1,b,I,cZ,e,j,bL,bS,iz,bY,fJ] [1,bn,fC,de,2417447127040,i,202773041152,296735549440,2842306734080,b2,fC,b8,h,o,q,fC,l,370919436800],p [r,hd,d3,t,b1,bU,d,V,b,bl,I,f,e,ba,eU,ha,b0,br] [3,210328757760,3487489167360,cd,dN,cV,M,dL,dR,bn,be,co,bb,B,x,y,z,fu],p [r,b1,hd,f,t,b,d,V,bl,d3,I,bd,bm,ba,eU,bA,b0,br] [1,cC,166007072506,cb,cA,cb,i,cB,cc,cc,b2,b8,eC,h,o,q,l,cR],p [r,b1,N,f,t,b,d,V,bl,d3,I,bd,bm,ba,cw,bA,b0,br] [1,cC,db,cb,cA,cb,i,cB,cc,cc,b2,b8,eC,h,o,q,l,cR],p [r,I,b1,d3,bl,f,b,d,V,t,br,bd,bm,bp,eV,bA,b0,ch] [1,b2,cC,cc,cc,cb,cb,i,cB,cA,cR,b8,eC,h,o,q,l,166007072506],p [r,bQ,d3,bl,b4,b,ee,c,fN,b5,bi,bd,bm,ba,eV,bA,b0,ci] [1,b2,gO,gU,gz,gK,gv,w,gg,i,gr,b8,gD,h,o,q,l,381923122438],p [r,ee,bQ,b4,bl,b,d,c,d2,br,ef,bI,e,ba,bK,bA,b0,hf] [1,2125084780544,b2,731227430912,b2,3179335659776,i,w,1229132388352,1271282706408,1695657912576,1124053395200,b8,h,o,q,l,ft],p [r,bQ,d3,bl,b4,fN,bi,c,ee,b5,b,bd,bm,ba,bK,bA,b0,hf] [1,b2,gO,gU,gz,gg,gr,w,gv,i,gK,b8,gD,h,o,q,l,ft],p [r,ee,bQ,b4,bl,b,d,c,d2,br,ef,bI,e,ba,cw,bA,b0,d4] [1,2125084780544,b2,731227430912,b2,3179335659776,i,w,1229132388352,1271282706408,1695657912576,1124053395200,b8,h,o,q,l,ft],p [r,d4,bQ,b4,bd,ee,fN,bi,c,bl,b5,d3,b,bm,ba,cw,bA,b0] [1,ft,b2,gz,b8,gv,gg,gr,w,gU,i,gO,gK,gD,h,o,q,l],p [r,b1,bJ,b,bV,d,V,b4,I,bI,e,iA,hg,cH,d5,t,br,cx] [3,bH,ez,cT,fq,M,cp,cP,be,bR,bb,2558726080768,x,y,B,cO,dg,z],p [r,b1,bJ,b,d,V,b4,I,bI,e,hh,iB,cx,bf,bV,t,br,hi] [3,bH,ez,cT,M,cp,cP,be,bR,bb,x,fq,z,y,fq,cO,dg,B],p [r,b1,bJ,b,iD,d,V,b4,I,bI,e,cx,bV,bf,d5,t,br,eW] [3,bH,ez,cT,2558726080768,M,cp,cP,be,bR,bb,z,fq,y,B,cO,dg,x],p [r,iE,f,e,bl,b4,b1,d,V,bU,br,b7,I,bp,iF,bA,b0,ch] [3,fz,0x93a3c8cef00,bb,bn,cd,fz,M,4128402702336,3085142059264,5178148214712,-4369547212800,be,B,x,y,z,1503630785976],p [r,b4,b7,fO,bU,iG,d,iH,ef,br,I,bl,e,ba,bv,cH,dr,ds] [3,2174274296832,-2234873980416,140943762432,809525064448,19598752868608,M,6263075934720,6790713474304,908801749944,be,bn,bb,B,x,y,934726537272,z],p [r,fL,b7,b,iI,bk,c,dr,I,b4,t,e,ba,bv,cH,bF,b5,ds] [1,fz,bH,7242940198912,bH,4074990692234,w,-233838109208,b2,cr,bH,b8,h,o,q,bn,i,l],p [r,dr,iJ,b1,b4,d,V,b7,br,I,b,e,ba,bv,cH,t,bF,ds] [1,db,cc,cC,76157143040,i,cB,d8,cR,b2,cc,b8,h,o,q,601619701760,bn,l],p [r,br,b1,b7,fP,bI,d,V,dr,t,b,hj,f,ba,bv,cH,I,ds] [1,cR,cC,d8,cc,bG,i,cB,db,cA,cb,b8,1366777589760,h,o,q,b2,l],p [r,V,b7,b1,t,b,d,f,I,cx,bl,bd,bm,bp,W,D,br,iL] [1,cB,d8,cC,cA,cb,i,cb,b2,l,cc,b8,eC,h,o,q,cR,db],p [r,f,b1,iM,bU,b7,d,V,I,br,b4,bl,e,ba,bt,bf,ec,ed] [3,0x93a3c8cef00,fz,8820580454400,7495432286464,-8779837440000,M,4128402702336,be,0xcbb553fe7b8,cd,bn,bb,B,x,y,z,1503630785976],p [r,b4,b7,b,b1,hk,I,d,fK,V,br,bF,e,ba,bt,bf,ec,ed] [1,cA,d8,1764116090880,cC,d8,b2,i,-601619701760,cB,cR,bn,b8,h,o,q,l,db],p [r,b,b7,b1,fP,bI,d,t,br,V,hj,f,ba,bt,bf,I,ec,ed] [1,cb,d8,cC,cc,bG,i,cA,cR,cB,b8,1366777589760,h,o,q,b2,l,db],p [r,f,bU,bi,cj,bw,d,c,bQ,ck,ef,hl,bl,bp,bK,bM,b0,bN] [3,28605061384790,1824083026678,8512273180890,9228786768384,890236552722,M,b9,f8,e3,1258309526934,0xac3508e2c6c,ev,B,x,y,z,-1497806582088],p [r,f,b5,b7,hm,b4,cI,bk,c,bw,ck,hn,bF,bp,bK,bM,b0,bN] [1,2277888149504,i,0xb3c52761000,7662996498432,5882277474304,cD,9699778713482,w,4028818827264,b2,fa,et,h,o,q,l,-2684093094936],p [r,hn,b,t,bN,b5,b7,bk,c,bz,ck,fQ,bF,bp,bK,bM,cI,b0] [1,fa,6204179007488,1853458647040,337521025512,i,bu,1642141058954,w,cr,b2,4423459983360,et,h,o,q,cD,l],p [r,f,cI,hm,b5,bw,bk,c,b4,ck,bF,bQ,bp,bK,bM,b7,b0,bN] [1,1151136127920,et,5359040872208,i,2767529250864,6908124451050,w,4755525452720,cU,ev,cq,h,o,q,8435303128336,l,-1839029078748]]
@[reducible] def c12:List FQ.C:=[p [r,fQ,iO,b5,t,cI,bz,bk,c,b7,ck,bF,bp,bK,bM,b,b0,bN] [1,4423459983360,fa,i,1853458647040,cD,cr,1642141058954,w,bu,b2,et,h,o,q,6204179007488,l,337521025512],p [r,fQ,bF,b5,cI,t,b,bk,c,bz,bQ,iP,bp,bK,bM,b7,b0,bN] [1,2071634194432,bn,i,1336033560576,2067260991488,1981582704640,1214536370058,w,cr,b2,b8,h,o,q,b2,l,177169267176],p [r,b7,b5,fP,b4,ho,bk,c,iQ,ck,bw,eN,bp,bK,bM,bz,b0,bN] [1,4690712913920,i,1915749124608,135030100480,2923069377536,2036782215050,w,fa,b2,2113069702656,et,h,o,q,3469359224320,l,-768343970328],p [r,iR,b7,b5,ho,iS,bw,bk,c,ck,bz,bQ,bp,bK,bM,bI,b0,bN] [105,292451248584704,0xd6bb9f19a800,8331421608510,0x8c5c82de3000,7242185033856,76469462355968,282626479323034,9866063370240,270154469376,0xd0de8d97d000,5342157072384,0xb0fec8f2d00,1441434435210,0x9286d3d8a8a,0x8756bcaad800,1296353015265,-37938860305368],p [r,bQ,b5,b7,hp,b,bk,c,b4,ck,t,eN,bp,bK,bM,iT,b0,bN] [5,168171943520,gE,663576878720,2943546880384,21039523721440,18639517268146,gG,18021946624000,99080987040,748675026432,6223863793600,gS,68639735010,gI,8831066786944,61731095965,-2496344303480],p [r,bl,iU,hl,bU,b7,d,c,br,iV,ef,bd,f,bp,bK,bM,b0,bN] [3,bG,0xde1f94a9000,32561732966400,24634434457600,-0x9d5a3093800,M,b9,18065389737912,be,19612749809664,bb,25506717784064,B,x,y,z,-701514327624],p [r,eg,b7,bz,iW,b4,bk,c,hq,b5,J,e,bp,bK,bM,cI,b0,bN] [31,2879631225856,94987785728000,0x5e3624904800,4102294282240,8149434388480,0xcc02c4baf9b6,2912837756928,66191473469440,2459753046322,19908279879808,22365488358400,3590987217664,425566357062,2972822084166,53329825669120,382732794983,-36045293644008],p [r,b7,t,bz,cI,bk,c,b5,iX,b,J,e,bp,bK,bM,hq,b0,bN] [1,741838873600,2120711577600,cr,2184773606400,2591312945034,w,i,b2,gC,bj,bh,h,o,q,741838873600,l,-233838109208],p [r,eg,b7,cj,fK,b,bk,c,b4,b5,bI,e,bp,bK,bM,hk,b0,bN] [3,df,2178766458880,5479301949440,-0xf73edd50d00,4102294282240,eL,b9,cd,M,bR,bb,B,x,y,fc,z,bW],p [r,eX,b7,cI,b,bk,c,b5,fR,bz,J,e,bp,bK,bM,bw,b0,bN] [9,gs,gw,3365307095040,8680893562880,25284853597146,h3,h0,3302512660480,40552569333760,gR,gX,ga,d9,h4,0x9270e175000,gd,-4509819357912],p [r,cJ,f,b5,b7,bw,cK,bk,c,t,J,e,bp,bK,bM,b4,b0,bN] [3,be,cX,M,cQ,bO,bD,cN,b9,bO,bx,bC,B,x,y,cM,z,-2305031910984],p [r,cJ,t,f,cK,b7,bk,c,b5,bw,J,e,bp,bK,bM,b4,b0,bN] [3,be,bO,cX,bD,cQ,cN,b9,M,bO,bx,bC,B,x,y,cM,z,-2305031910984],p [r,bQ,b5,b7,b4,b,bk,c,bw,ck,cj,t,bl,ba,ei,bA,b0,d4] [3,f8,M,h2,gN,gT,h1,b9,gA,e3,gb,45762809728,ev,B,x,y,z,gh],p [r,eg,b7,b,f,bw,t,bk,c,b5,J,e,ba,ei,bA,cj,b0,d4] [3,df,gJ,bX,87978485760,fc,gB,eL,b9,M,bx,bC,B,x,y,bD,z,fg],p [r,eX,b5,bU,bw,bk,c,b,fR,bz,J,e,ba,ei,bA,b7,b0,d4] [9,gs,h0,1682653547520,0x9a9a569d400,23041315533786,h3,5128624962560,2367705134080,39617761807360,gR,gX,ga,d9,h4,gw,gd,4509819357912],p [r,cJ,f,t,b7,bw,bk,c,cK,b5,J,e,ba,ei,bA,b4,b0,d4] [3,be,cX,bO,cQ,bO,cN,b9,bD,M,bx,bC,B,x,y,cM,z,dK],p [r,cJ,f,b5,cK,t,bk,c,b7,bw,J,e,ba,ei,bA,b4,b0,d4] [3,be,cX,M,bD,bO,cN,b9,cQ,bO,bx,bC,B,x,y,cM,z,dK],p [r,bQ,b5,t,b4,b7,bk,c,b,ck,cj,bw,bl,ba,cw,bA,b0,ej] [3,f8,M,45762809728,gN,h2,h1,b9,gT,e3,gb,gA,ev,B,x,y,z,gh],p [r,eg,b7,f,bw,t,bk,c,b5,b,cj,J,e,ba,cw,bA,b0,ej] [3,df,gJ,87978485760,fc,gB,eL,b9,M,bX,bD,bx,bC,B,x,y,z,fg],p [r,eX,b,b5,bU,bk,c,bw,fR,bz,J,e,ba,cw,bA,b7,b0,ej] [9,gs,5128624962560,h0,1682653547520,23041315533786,h3,0x9a9a569d400,2367705134080,39617761807360,gR,gX,ga,d9,h4,gw,gd,4509819357912],p [r,cJ,bw,t,b7,cK,bk,c,f,b5,J,e,ba,cw,bA,b4,b0,ej] [3,be,bO,bO,cQ,bD,cN,b9,cX,M,bx,bC,B,x,y,cM,z,dK],p [r,cJ,f,b5,cK,t,bk,c,b7,bw,J,e,ba,cw,bA,b4,b0,ej] [3,be,cX,M,bD,bO,cN,b9,cQ,bO,bx,bC,B,x,y,cM,z,dK],p [r,bl,b7,fO,d6,b,iY,V,t,b1,I,f,e,ba,W,D,b0,d7] [3,bn,-3487489167360,cV,dw,co,621572740536,4567370625280,4236414548224,443090122496,be,co,bb,B,x,y,z,-3652072741218],p [r,b1,b,bl,d6,b7,t,V,I,d7,f,bd,bm,bp,W,D,b0,iZ] [1,cC,cb,cc,-79346872462,d8,cA,cB,b2,-1217357580406,cb,b8,eC,h,o,q,l,db],p [r,bQ,d6,cj,b4,b7,d7,c,bw,ck,b,t,bl,ba,W,D,b0,ek] [3,f8,dw,gb,gN,h2,h1,b9,gA,e3,gT,45762809728,ev,B,x,y,z,gh],p [r,eg,t,b,d6,bw,b7,f,c,d7,J,e,ba,W,D,cj,b0,ek] [3,df,gB,bX,dw,fc,gJ,87978485760,b9,eL,bx,bC,B,x,y,bD,z,fg],p [r,eX,d6,d7,hp,cj,b,c,b4,J,bI,e,ba,W,D,b7,b0,ek] [3,df,dw,eL,1490262625280,2612031656960,2498776698880,b9,1806820618240,1845738574464,161738311680,2083532943360,B,x,y,-801758791680,z,fg],p [r,cJ,bw,f,b7,cK,d7,c,d6,b4,t,J,e,ba,W,D,b0,ek] [3,be,bO,cX,cQ,bD,cN,b9,dw,cM,bO,bx,bC,B,x,y,z,dK],p [r,cJ,d6,t,cK,b4,b7,d7,c,f,bw,J,e,ba,W,D,b0,ek] [3,be,dw,bO,bD,cM,cQ,cN,b9,cX,bO,bx,bC,B,x,y,z,dK],p [r,bl,hr,fO,j1,b,b7,V,t,b1,I,f,e,ba,W,D,b0,fS] [3,bn,i,cV,621572740536,co,-3487489167360,4567370625280,4236414548224,443090122496,be,co,bb,B,x,y,z,-3572725868756],p [r,I,hr,b,bl,t,b7,cj,V,f,bU,bd,b1,bp,W,D,b0,fS] [3,be,i,4916545046336,bG,cd,-1829961859264,2071909135120,1121141130384,4529517919872,387027126464,bb,1403028655248,B,x,y,z,-257671252564],p [r,j2,fS,b,bw,b7,b4,bQ,c,t,b5,cj,bl,e,ba,W,D,b0] [3,0xee00ee7648,5114810377886,2217041699328,2020005787392,4935963966976,3771601322240,be,b9,442086757888,M,1439290374656,bn,bb,B,x,y,z]]
@[reducible] def c13:List FQ.C:=[p [r,bl,b7,t,b,j3,bw,V,b4,b1,I,bd,bm,ba,W,D,b0,j4] [3,2865916426824,241947275856,734148175376,6215727405360,M,0xf133b43988,1121141130384,2335136926584,1403028655248,be,bb,4268945082072,B,x,y,z,98977507640]]
@[reducible] def c14:List FQ.C:=[p [r,bJ,t,b1,bU,el,d,V,f,b,I,bl,e,j5,hg,cH,eZ,br,cx] [3,eD,cd,dN,cV,fE,M,dL,co,dR,be,bn,bb,524357399808,x,y,B,fu,z],p [r,bJ,t,b1,bU,d,V,f,b,I,bl,e,hh,j6,cx,bf,el,br,hi] [3,eD,cd,dN,cV,M,dL,co,dR,be,bn,bb,x,fE,z,y,fE,fu,B],p [r,bJ,t,b1,bU,j7,d,V,f,b,I,bl,e,cx,el,bf,eZ,br,eW] [3,eD,cd,dN,cV,524357399808,M,dL,co,dR,be,bn,bb,z,fE,y,B,fu,x],p [r,bJ,t,b1,b4,el,bk,V,bd,b,I,bl,e,b3,cx,hb,eZ,b5,eW] [1,362668187552,132781958144,649010312192,544994886656,h,180928819082,555047803904,52827207296,2330477332480,b2,463353189376,26437582336,1165238666240,l,q,h,i,o]]
@[reducible] def c15:List FQ.C:=[p [r,b1,bJ,b,bV,b4,V,b5,I,bI,e,j8,hs,f0,d5,j9,t,f1,ht,ca] [3,bH,ez,cT,2207304530266,cP,cp,M,be,bR,bb,y,1859789638234,x,B,d9,cO,z,gQ,862899744762],p [r,b1,fU,b,f,V,t,b5,I,e,bJ,em,hc,ja,ht,cn,f3,bV,ca] [3,bH,B,3422026290228,97545674856,cp,cd,M,be,bb,ez,y,2488001330228,x,d9,bx,z,gQ,862899744762]]
@[reducible] def c16:List FQ.C:=[p [r,bJ,t,b1,bU,el,b,V,f,b5,I,bl,e,f4,en,bp,eZ,jb,jc,jd,ca] [3,eD,cd,dN,cV,gm,dR,dL,co,M,be,bn,bb,y,x,174579042726,gm,d9,z,gQ,3652072741218],p [r,b5,bJ,bV,t,cy,b1,V,bd,f,b,eo,hu,I,cL,d5,hw,cz,f3,fV,ca] [21,gl,g9,gn,g7,gi,go,g8,gk,gP,gq,g6,gy,gf,gi,h5,gp,g5,gu,4027694436612,gx],p [r,b5,bJ,bV,t,cy,b1,V,bd,bm,b,b4,em,I,cL,b3,en,cz,f3,fV,ca] [1,i,gH,fi,gM,h,gY,gV,b8,gF,1397769506056,gj,q,b2,h,507089779856,o,gW,l,x,h6],p [r,b5,bJ,bV,t,cy,b1,V,bd,e,b,b4,em,I,b3,en,fW,cz,f3,cL,ca] [1,i,362668187552,fi,132781958144,h,649010312192,555047803904,52827207296,26437582336,1864519704124,544994886656,q,b2,699281037884,o,x,463353189376,l,h,750986437630],p [r,b5,bJ,bV,t,cy,b1,V,b,f,bd,eo,I,cL,en,f4,fV,cz,f1,d5,ca] [21,gl,g9,gn,g7,4714508253576,go,g8,gq,gP,gk,g6,gf,686813816964,gy,gp,864860661126,g5,gu,gn,gx],p [r,b5,bJ,bV,t,cy,b1,V,bd,f,b,eo,en,I,cL,d5,f4,cz,f1,fW,ca] [21,gl,g9,h5,g7,5579368914702,go,g8,gk,gP,gq,g6,gy,gf,gi,h5,gp,g5,gu,864860661126,gx],p [r,b5,bJ,bV,t,cy,b1,V,bd,bm,b,b4,hw,I,cL,hs,f0,cz,f1,fW,ca] [1,i,gH,253544889928,gM,157022138350,gY,gV,b8,gF,890679726200,gj,q,b2,h,253544889928,o,gW,l,fi,h6],p [r,fU,t,d5,eo,je,b,V,f,b5,I,cz,e,b1,f0,em,cy,fX,bJ,ca] [3,174579042726,cd,gm,cV,748320768822,dR,dL,co,M,be,bn,bb,dN,x,y,d9,z,eD,4350388912122],p [r,b5,fU,bV,t,cy,b1,V,bd,cL,b,eo,f,I,hu,f4,cz,fX,bJ,ca] [15,dz,440464883067,617757615090,0x93f1bb89800,4174034174673,0xbcf04db966c,0xa86dbd42e6c,dy,1297109577093,0xe5eedfe94d8,9481463034692,5083904334256,cm,dH,dC,7214673664000,dF,0xadb5b782f38,21010635422502],p [r,b5,b3,bV,t,cy,b1,V,bd,cL,b,b4,bm,I,f0,em,cz,fX,bJ,ca] [1,i,507089779856,fi,gM,157022138350,gY,gV,b8,h,1397769506056,gj,gF,b2,o,q,gW,l,gH,h6]]
end _F415_0
private theorem _k0:W.ok 1 _F415_0.c0=true:=by decide +kernel
private theorem _k1:W.ok 2 _F415_0.c1=true:=by decide +kernel
private theorem _k2:W.ok 3 _F415_0.c2=true:=by decide +kernel
private theorem _k3:W.ok 6 _F415_0.c3=true:=by decide +kernel
private theorem _k4:W.ok 7 _F415_0.c4=true:=by decide +kernel
private theorem _k5:W.ok 8 _F415_0.c5=true:=by decide +kernel
private theorem _k6:W.ok 9 _F415_0.c6=true:=by decide +kernel
private theorem _k7:W.ok 15 _F415_0.c7=true:=by decide +kernel
private theorem _k8:W.ok 16 _F415_0.c8=true:=by decide +kernel
private theorem _k9:W.ok 16 _F415_0.c9=true:=by decide +kernel
private theorem _k10:W.ok 16 _F415_0.c10=true:=by decide +kernel
private theorem _k11:W.ok 17 _F415_0.c11=true:=by decide +kernel
private theorem _k12:W.ok 17 _F415_0.c12=true:=by decide +kernel
private theorem _k13:W.ok 17 _F415_0.c13=true:=by decide +kernel
private theorem _k14:W.ok 18 _F415_0.c14=true:=by decide +kernel
private theorem _k15:W.ok 19 _F415_0.c15=true:=by decide +kernel
private theorem _k16:W.ok 20 _F415_0.c16=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem G128Jet73psidx165a0n0P1:JRules72 .d .psi 128 ⟨3732513382400,3638550874112,-3604389324800,935352436832,1991260043168,-2926612480000,-548325310368,0,79346872462,3604389324800,53450586112,79264789632,-1186982070296,0,115838297344,0,13727947002⟩ 95897486586 12346219193:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x1:=h.pay.pole.1;have x3:=h.pay.floor;have x4:=h.pay.pos;have x5:=h.q.he.1;have x6:=h.q.he.2;have x7:=h.q.hv.1;have x9:=h.q.hc;have u0:=h.q.hL;have u1:=h.q.hi;have u2:=h.q.hr;have u5:=h.oddLimit;have u6:=h.limit;have u8:=h.bi;have u9:=h.b0;have k0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have cashZ : 0<z ∨ 4*(k-r+w)≤ -3*128 ∨ (4*(k-r+w)= -2*128 ∧ 4*128≤yJ) ∨ (4*(k-r+w)= -128 ∧ 2*128≤yJ) ∨ 0≤4*(k-r+w):=by
    by_cases hz72:z=0
    ·have hh:=jzero rfl hz72
     clear * - hh hb0
     omega
    have:=h.cz
    omega
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q1,q5,t9,w9⟩|⟨q1,q5⟩|⟨q1,q5⟩|⟨q1,q5⟩|⟨q1,q5⟩
  ·have mixZ:=pickZero73_0 (by decide) q1 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q0,y6,o5,o7⟩|⟨q0,y6,o5,o7,w0⟩
   ·have jetCostZ:=pickZero73_0 (by decide) q1 jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨q2,q4,y4,o4⟩|⟨q2,q4,y4,o4,t7⟩
    ·exact W.g15 _k7 0 q1 re erz ezr x9 u8 u1 x4 x1 x7 q5 w9 o7 o4
    ·exact W.g15 _k7 1 q1 re erz ezr x9 u8 u1 x4 x1 x7 q5 w9 o7 t7
   ·have jetCostZ:=pickZero73_0 (by decide) q1 jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨q2,q4,y4,o4⟩|⟨q2,q4,y4,o4,t7⟩
    ·exact W.g15 _k7 2 q1 re erz ezr x9 u8 u1 x4 x1 x7 q5 w9 w0 o4
    ·exact W.g15 _k7 3 q1 re erz ezr x9 u8 u1 x4 x1 x7 q5 w9 w0 t7
  ·rcases h.fix with q0|⟨q0,y6,o5⟩
   ·rcases h.noGPay with q2|⟨q2,q4⟩|q2
    ·exact False.elim (W.f8 _k5 0 hz.hw x5 az q2 u9 x7 h.q.hv.2 k0 q1)
    ·exact False.elim (W.f1 _k0 0 q2 q0)
    ·rcases h.zeros60 with ⟨q3,q8⟩|⟨q3,q8⟩|⟨q3,q8,o2,o8⟩|⟨q3,q8,o2,o8⟩|⟨q3,q8,o2,o8⟩|⟨q3,q8,o2,o8⟩|⟨q3,q8,o2,o8⟩
     ·exact False.elim (W.f1 _k0 0 q3 q0)
     ·have mixZ:=pickZero73_1 (by decide) q1 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,q7⟩|⟨q6,q7,o3⟩
      ·have jetCostZ:=pickZero73_1 (by decide) q1 jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨q9,y0⟩|⟨q9,y0,y9⟩
       ·exact W.g16 _k8 0 q2 u6 ez ezr x6 x9 u8 q8 x1 un u0 q5 q7 u1 y0 q1
       ·exact W.g16 _k8 1 u6 ez ezr x6 x9 u8 q8 x1 un q2 u0 q5 q7 u1 y9 q1
      ·have jetCostZ:=pickZero73_1 (by decide) q1 jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨q9,y0⟩|⟨q9,y0,y9⟩
       ·exact W.g16 _k8 2 u6 ez ezr x6 x9 u8 q8 x1 un q2 u0 q5 o3 u1 y0 q1
       ·exact W.g16 _k8 3 u6 ez ezr x6 x9 u8 q8 x1 un q2 u0 q5 o3 u1 y9 q1
     ·have mixZ:=pickZero73_1 (by decide) q1 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,q7⟩|⟨q6,q7,o3⟩
      ·have jetCostZ:=pickZero73_1 (by decide) q1 jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨q9,y0⟩|⟨q9,y0,y9⟩
       ·exact W.g16 _k8 4 o8 erz x7 u2 x9 u8 hz.hw u1 q0 ut u0 q5 q7 u6 y0 q1
       ·exact W.g16 _k8 5 erz x7 u2 x9 u8 hz.hw u1 q0 ut o8 u0 q5 q7 u6 y9 q1
      ·have jetCostZ:=pickZero73_1 (by decide) q1 jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨q9,y0⟩|⟨q9,y0,y9⟩
       ·exact W.g16 _k8 6 erz x7 u2 x9 u8 hz.hw u1 q0 ut o8 u0 q5 o3 u6 y0 q1
       ·exact W.g16 _k8 7 erz x7 u2 x9 u8 hz.hw u1 q0 ut o8 u0 q5 o3 u6 y9 q1
     ·have mixZ:=pickZero73_1 (by decide) q1 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,q7⟩|⟨q6,q7,o3⟩
      ·have jetCostZ:=pickZero73_1 (by decide) q1 jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨q9,y0⟩|⟨q9,y0,y9⟩
       ·rcases h.zero66 with y1|y1|y1|y1
        ·exact False.elim (W.f1 _k0 0 y1 q0)
        ·exact False.elim (W.f3 _k2 0 q8 y1)
        ·rcases h.zero67 with y8|y8|y8|⟨y8,o6⟩|y8|y8|y8
         ·exact False.elim (W.f1 _k0 0 y8 q0)
         ·exact False.elim (W.f3 _k2 0 q8 y8)
         ·exact W.g16 _k8 8 u2 u6 q0 x5 x9 u8 u1 y8 erz x7 ut u0 q5 q7 y0 q1
         ·exact W.g16 _k8 9 u6 o6 u2 erz x9 u8 q0 re u1 x7 ut u0 q5 q7 y0 q1
         ·exact W.g16 _k8 10 o8 y8 h.q.ha u1 x9 u8 q0 erz x7 ut u0 q5 q7 u2 y0 q1
         ·exact W.g16 _k8 11 y8 erz q0 re u1 x9 u8 u6 x7 ut u0 q5 q7 u2 y0 q1
         ·exact W.g16 _k8 12 y8 erz u1 u6 x5 x9 u8 q0 x7 ut u0 q5 q7 u2 y0 q1
        ·rcases h.zero67 with y8|y8|y8|⟨y8,o6⟩|y8|y8|y8
         ·exact False.elim (W.f1 _k0 0 y8 q0)
         ·exact False.elim (W.f3 _k2 0 q8 y8)
         ·exact W.g16 _k8 13 u2 erz x7 u1 x9 u8 y1 y8 q0 ut u0 q5 q7 x5 y0 q1
         ·exact W.g16 _k8 14 u1 o6 y1 q0 x7 x9 u8 re u2 ut u0 q5 q7 erz y0 q1
         ·exact W.g16 _k8 15 o8 y8 u2 u1 x9 u8 x5 x7 ezr ut u0 q5 q7 erz y0 q1
         ·exact W.g16 _k8 16 y8 u1 ezr x7 x9 u8 y1 x5 u2 ut u0 q5 q7 erz y0 q1
         ·exact W.g16 _k8 17 y8 y1 u1 x7 u2 x9 u8 q0 o2 ut u0 q5 q7 erz y0 q1
       ·exact W.g16 _k8 18 ezr x7 erz x9 u8 u1 x6 x1 un o8 u0 q5 q7 u6 y9 q1
      ·have jetCostZ:=pickZero73_1 (by decide) q1 jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨q9,y0⟩|⟨q9,y0,y9⟩
       ·exact W.g16 _k8 19 ezr x7 erz x9 u8 u1 x6 x1 un o8 u0 q5 o3 u6 y0 q1
       ·exact W.g16 _k8 20 ezr x7 erz x9 u8 u1 x6 x1 un o8 u0 q5 o3 u6 y9 q1
     ·have mixZ:=pickZero73_1 (by decide) q1 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,q7⟩|⟨q6,q7,o3⟩
      ·have jetCostZ:=pickZero73_1 (by decide) q1 jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨q9,y0⟩|⟨q9,y0,y9⟩
       ·exact W.g16 _k8 21 o8 q0 u1 re erz x9 u8 o2 x7 ut u0 q5 q7 y0 q1
       ·exact W.g16 _k8 22 q0 u1 re erz x9 u8 o2 x7 ut o8 u0 q5 q7 y9 q1
      ·have jetCostZ:=pickZero73_1 (by decide) q1 jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨q9,y0⟩|⟨q9,y0,y9⟩
       ·exact W.g16 _k8 23 q0 u1 re erz x9 u8 o2 x7 ut o8 u0 q5 o3 y0 q1
       ·exact W.g16 _k8 24 q0 u1 re erz x9 u8 o2 x7 ut o8 u0 q5 o3 y9 q1
     ·have mixZ:=pickZero73_1 (by decide) q1 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,q7⟩|⟨q6,q7,o3⟩
      ·rcases h.zero67 with q9|q9|q9|⟨q9,y0⟩|q9|q9|q9
       ·exact False.elim (W.f1 _k0 0 q9 q0)
       ·exact False.elim (W.f3 _k2 1 q9 q8)
       ·have jetCostZ:=pickZero73_1 (by decide) q1 jetCost
        try simp only[JSpec72,dSpec] at jetCostZ
        rcases jetCostZ with ⟨y1,o0⟩|⟨y1,o0,t0⟩
        ·exact W.g16 _k8 25 u6 u1 u2 x7 x9 u8 q9 erz q0 ut u0 q5 q7 x5 o0 q1
        ·exact W.g16 _k8 26 u1 u2 x7 x9 u8 q9 erz q0 ut u6 u0 q5 q7 x5 t0 q1
       ·have jetCostZ:=pickZero73_1 (by decide) q1 jetCost
        try simp only[JSpec72,dSpec] at jetCostZ
        rcases jetCostZ with ⟨y1,o0⟩|⟨y1,o0,t0⟩
        ·exact W.g16 _k8 27 u6 y0 erz u1 x5 x9 u8 ut ezr u2 x7 u0 q5 q7 o0 q1
        ·exact W.g16 _k8 28 y0 erz u1 x5 x9 u8 ut ezr u2 x7 u6 u0 q5 q7 t0 q1
       ·have jetCostZ:=pickZero73_1 (by decide) q1 jetCost
        try simp only[JSpec72,dSpec] at jetCostZ
        rcases jetCostZ with ⟨y1,o0⟩|⟨y1,o0,t0⟩
        ·exact W.g16 _k8 29 o8 q9 x7 hz.hw u2 x9 u8 erz u1 q0 ut u0 q5 q7 o0 q1
        ·exact W.g16 _k8 30 q9 x7 hz.hw u2 x9 u8 erz u1 q0 ut o8 u0 q5 q7 t0 q1
       ·have jetCostZ:=pickZero73_1 (by decide) q1 jetCost
        try simp only[JSpec72,dSpec] at jetCostZ
        rcases jetCostZ with ⟨y1,o0⟩|⟨y1,o0,t0⟩
        ·exact W.g16 _k8 31 q9 re u1 u2 x9 u8 erz u6 q0 ut u0 q5 q7 x7 o0 q1
        ·exact W.g16 _k9 0 re u1 u2 x9 u8 erz u6 q0 ut q9 u0 q5 q7 x7 t0 q1
       ·have jetCostZ:=pickZero73_1 (by decide) q1 jetCost
        try simp only[JSpec72,dSpec] at jetCostZ
        rcases jetCostZ with ⟨y1,o0⟩|⟨y1,o0,t0⟩
        ·exact W.g16 _k9 1 q9 hz.hw u1 u2 x9 u8 erz u6 q0 ut u0 q5 q7 x7 o0 q1
        ·exact W.g16 _k9 2 hz.hw u1 u2 x9 u8 erz u6 q0 ut q9 u0 q5 q7 x7 t0 q1
      ·have jetCostZ:=pickZero73_1 (by decide) q1 jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨q9,y0⟩|⟨q9,y0,y9⟩
       ·exact W.g16 _k9 3 q2 ez u1 x9 u8 ezr x6 x1 un o8 u0 q5 o3 u6 y0 q1
       ·exact W.g16 _k9 4 q2 ez u1 x9 u8 ezr x6 x1 un o8 u0 q5 o3 u6 y9 q1
     ·rcases h.vCases with q6|⟨q6,q7,o3,w3,m0,m4⟩
      ·have mixZ:=pickZero73_1 (by decide) q1 mix
       try simp only[TSpec62,psiSpec] at mixZ
       rcases mixZ with ⟨q9,y0⟩|⟨q9,y0,y9⟩
       ·rcases h.zero67 with y1|y1|y1|⟨y1,o0⟩|y1|y1|y1
        ·exact False.elim (W.f1 _k0 0 y1 q0)
        ·exact False.elim (W.f3 _k2 1 y1 q8)
        ·have jetCostZ:=pickZero73_1 (by decide) q1 jetCost
         try simp only[JSpec72,dSpec] at jetCostZ
         rcases jetCostZ with ⟨y8,o6⟩|⟨y8,o6,t1⟩
         ·exact W.g16 _k9 5 u6 x7 u2 u1 x9 u8 y1 x5 q0 ut u0 q5 y0 erz o6 q1
         ·exact W.g16 _k9 6 x7 u2 u1 x9 u8 y1 x5 q0 ut u6 u0 q5 y0 erz t1 q1
        ·have jetCostZ:=pickZero73_1 (by decide) q1 jetCost
         try simp only[JSpec72,dSpec] at jetCostZ
         rcases jetCostZ with ⟨y8,o6⟩|⟨y8,o6,t1⟩
         ·exact W.g16 _k9 7 u6 o0 ut x5 x9 u8 ezr erz u1 u2 x7 u0 q5 y0 o6 q1
         ·exact W.g16 _k9 8 o0 ut x5 x9 u8 ezr erz u1 u2 x7 u6 u0 q5 y0 t1 q1
        ·have jetCostZ:=pickZero73_1 (by decide) q1 jetCost
         try simp only[JSpec72,dSpec] at jetCostZ
         rcases jetCostZ with ⟨y8,o6⟩|⟨y8,o6,t1⟩
         ·exact W.g16 _k9 9 o8 y1 x7 hz.hw u2 x9 u8 erz u1 q0 ut u0 q5 y0 o6 q1
         ·exact W.g16 _k9 10 y1 x7 hz.hw u2 x9 u8 erz u1 q0 ut o8 u0 q5 y0 t1 q1
        ·have jetCostZ:=pickZero73_1 (by decide) q1 jetCost
         try simp only[JSpec72,dSpec] at jetCostZ
         rcases jetCostZ with ⟨y8,o6⟩|⟨y8,o6,t1⟩
         ·exact W.g16 _k9 11 y1 u1 x7 re u2 x9 u8 erz u6 q0 ut u0 q5 y0 o6 q1
         ·exact W.g16 _k9 12 u1 x7 re u2 x9 u8 erz u6 q0 ut y1 u0 q5 y0 t1 q1
        ·have jetCostZ:=pickZero73_1 (by decide) q1 jetCost
         try simp only[JSpec72,dSpec] at jetCostZ
         rcases jetCostZ with ⟨y8,o6⟩|⟨y8,o6,t1⟩
         ·exact W.g16 _k9 13 y1 u1 hz.hw u2 x9 u8 erz u6 q0 ut u0 q5 y0 x7 o6 q1
         ·exact W.g16 _k9 14 u1 hz.hw u2 x9 u8 erz u6 q0 ut y1 u0 q5 y0 x7 t1 q1
       ·have jetCostZ:=pickZero73_1 (by decide) q1 jetCost
        try simp only[JSpec72,dSpec] at jetCostZ
        rcases jetCostZ with ⟨y1,o0⟩|⟨y1,o0,t0⟩
        ·exact W.g16 _k9 15 erz u1 q6 x9 u8 re x6 q0 ut o8 u0 q5 y9 u6 o0 q1
        ·exact W.g16 _k9 16 erz u1 q6 x9 u8 re x6 q0 ut o8 u0 q5 y9 u6 t0 q1
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
       have mixZ:=pickZero73_1 (by decide) q1 mix
       try simp only[TSpec62,psiSpec] at mixZ
       rcases mixZ with ⟨q9,y0⟩|⟨q9,y0,y9⟩
       ·have jetCostZ:=pickZero73_1 (by decide) q1 jetCost
        try simp only[JSpec72,dSpec] at jetCostZ
        rcases jetCostZ with ⟨y1,o0⟩|⟨y1,o0,t0⟩
        ·exact W.g16 _k9 17 o8 erz ez u1 x9 u8 vr av q0 ut u0 q5 y0 q7 o0 q1
        ·exact W.g16 _k9 18 erz ez u1 x9 u8 vr av q0 ut o8 u0 q5 y0 q7 t0 q1
       ·have jetCostZ:=pickZero73_1 (by decide) q1 jetCost
        try simp only[JSpec72,dSpec] at jetCostZ
        rcases jetCostZ with ⟨y1,o0⟩|⟨y1,o0,t0⟩
        ·exact W.g16 _k9 19 erz ez u1 x9 u8 vr av q0 ut o8 u0 q5 y9 q7 o0 q1
        ·exact W.g16 _k9 20 erz ez u1 x9 u8 vr av q0 ut o8 u0 q5 y9 q7 t0 q1
   ·rcases h.cash67 with q2|⟨q2,q4⟩
    ·exact False.elim (W.f1 _k0 0 q0 q2)
    ·have mixZ:=pickZero73_1 (by decide) q1 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q3,q8⟩|⟨q3,q8,o2⟩
     ·have jetCostZ:=pickZero73_1 (by decide) q1 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,q7⟩|⟨q6,q7,o3⟩
      ·exact W.g17 _k11 0 x3 hz.hw u2 ur u5 x9 u8 erz q4 x7 av u0 q5 q8 yn q7 q1
      ·exact W.g17 _k11 1 hz.hw u2 ur u5 x9 u8 erz q4 x7 av x3 u0 q5 q8 yn o3 q1
     ·have jetCostZ:=pickZero73_1 (by decide) q1 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,q7⟩|⟨q6,q7,o3⟩
      ·exact W.g17 _k11 2 hz.hw u2 ur u5 x9 u8 erz q4 x7 av x3 u0 q5 o2 yn q7 q1
      ·exact W.g17 _k11 3 hz.hw u2 ur u5 x9 u8 erz q4 x7 av x3 u0 q5 o2 yn o3 q1
  ·rcases h.noGPay with q0|⟨q0,y6⟩|q0
   ·exact False.elim (W.f8 _k5 1 k0 hz.hw x5 az q0 u9 x7 h.q.hv.2 q1)
   ·rcases h.cash67 with q2|⟨q2,q4⟩
    ·exact False.elim (W.f1 _k0 0 q0 q2)
    ·have mixZ:=pickZero73_2 (by decide) q1 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q3,q8⟩
     ·have jetCostZ:=pickZero73_2 (by decide) q1 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,q7⟩
      ·exact W.g17 _k11 4 x3 hz.hw u2 ur u5 x9 u8 erz q4 x7 av u0 q5 q8 yn q7 q1
   ·rcases h.zeros60 with ⟨q2,q4⟩|⟨q2,q4⟩|⟨q2,q4,y4,o4⟩|⟨q2,q4,y4,o4⟩|⟨q2,q4,y4,o4⟩|⟨q2,q4,y4,o4⟩|⟨q2,q4,y4,o4⟩
    ·rcases h.cash67 with q3|⟨q3,q8⟩
     ·exact False.elim (W.f1 _k0 0 q2 q3)
     ·have mixZ:=pickZero73_2 (by decide) q1 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,q7⟩
      ·have jetCostZ:=pickZero73_2 (by decide) q1 jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨q9,y0⟩
       ·exact W.g16 _k9 21 q0 hz.hw ur av x9 u8 q8 erz ezr u2 u0 q5 q7 x7 y0 q1
    ·have mixZ:=pickZero73_2 (by decide) q1 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q3,q8⟩
     ·have jetCostZ:=pickZero73_2 (by decide) q1 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,q7⟩
      ·exact W.g16 _k9 22 q0 u6 ez ezr x6 x9 u8 q4 x1 un u0 q5 q8 u1 q7 q1
    ·have mixZ:=pickZero73_2 (by decide) q1 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q3,q8⟩
     ·have jetCostZ:=pickZero73_2 (by decide) q1 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,q7⟩
      ·exact W.g16 _k9 23 o4 erz x7 u2 x9 u8 hz.hw u1 q2 ut u0 q5 q8 u6 q7 q1
    ·have mixZ:=pickZero73_2 (by decide) q1 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q3,q8⟩
     ·have jetCostZ:=pickZero73_2 (by decide) q1 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,q7⟩
      ·exact W.g16 _k9 24 o4 ezr x7 erz x9 u8 u1 x6 x1 un u0 q5 q8 u6 q7 q1
    ·have mixZ:=pickZero73_2 (by decide) q1 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q3,q8⟩
     ·have jetCostZ:=pickZero73_2 (by decide) q1 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,q7⟩
      ·exact W.g16 _k9 25 o4 q2 u1 re erz x9 u8 y4 x7 ut u0 q5 q8 q7 q1
    ·have mixZ:=pickZero73_2 (by decide) q1 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q3,q8⟩
     ·have jetCostZ:=pickZero73_2 (by decide) q1 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,q7⟩
      ·exact W.g16 _k9 26 o4 q0 ez u1 x9 u8 ezr x6 x1 un u0 q5 q8 u6 q7 q1
    ·rcases h.vCases with q3|⟨q3,q8,o2,o8,m5,m6⟩
     ·have mixZ:=pickZero73_2 (by decide) q1 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,q7⟩
      ·have jetCostZ:=pickZero73_2 (by decide) q1 jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨q9,y0⟩
       ·exact W.g16 _k9 27 o4 erz u1 q3 x9 u8 re x6 q2 ut u0 q5 q7 u6 y0 q1
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
      have mixZ:=pickZero73_2 (by decide) q1 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,q7⟩
      ·have jetCostZ:=pickZero73_2 (by decide) q1 jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨q9,y0⟩
       ·exact W.g16 _k9 28 o4 erz ez u1 x9 u8 vr av q2 ut u0 q5 q7 q8 y0 q1
  ·rcases h.noGPay with q0|⟨q0,y6⟩|q0
   ·exact False.elim (W.f8 _k5 2 k0 hz.hw x5 az q0 u9 x7 h.q.hv.2 q1)
   ·rcases h.cash67 with q2|⟨q2,q4⟩
    ·exact False.elim (W.f1 _k0 0 q0 q2)
    ·have mixZ:=pickZero73_3 (by decide) q1 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q3,q8⟩
     ·have jetCostZ:=pickZero73_3 (by decide) q1 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,q7⟩
      ·exact W.g17 _k11 5 x3 hz.hw u2 ur u5 x9 u8 erz q4 x7 av u0 q5 q8 yn q7 q1
   ·rcases h.zeros60 with ⟨q2,q4⟩|⟨q2,q4⟩|⟨q2,q4,y4,o4⟩|⟨q2,q4,y4,o4⟩|⟨q2,q4,y4,o4⟩|⟨q2,q4,y4,o4⟩|⟨q2,q4,y4,o4⟩
    ·rcases h.cash67 with q3|⟨q3,q8⟩
     ·exact False.elim (W.f1 _k0 0 q2 q3)
     ·have mixZ:=pickZero73_3 (by decide) q1 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,q7⟩
      ·have jetCostZ:=pickZero73_3 (by decide) q1 jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨q9,y0⟩
       ·exact W.g16 _k9 29 q0 hz.hw ezr ur x7 x9 u8 q8 erz u2 av u0 q5 q7 y0 q1
    ·have mixZ:=pickZero73_3 (by decide) q1 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q3,q8⟩
     ·have jetCostZ:=pickZero73_3 (by decide) q1 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,q7⟩
      ·exact W.g16 _k9 30 q0 u6 ez ezr x6 x9 u8 q4 x1 un u0 q5 q8 u1 q7 q1
    ·have mixZ:=pickZero73_3 (by decide) q1 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q3,q8⟩
     ·have jetCostZ:=pickZero73_3 (by decide) q1 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,q7⟩
      ·exact W.g16 _k9 31 o4 erz x7 u2 x9 u8 hz.hw u1 q2 ut u0 q5 q8 u6 q7 q1
    ·have mixZ:=pickZero73_3 (by decide) q1 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q3,q8⟩
     ·have jetCostZ:=pickZero73_3 (by decide) q1 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,q7⟩
      ·exact W.g16 _k10 0 o4 ezr x7 erz x9 u8 u1 x6 x1 un u0 q5 q8 u6 q7 q1
    ·have mixZ:=pickZero73_3 (by decide) q1 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q3,q8⟩
     ·have jetCostZ:=pickZero73_3 (by decide) q1 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,q7⟩
      ·exact W.g16 _k10 1 o4 q2 u1 re erz x9 u8 y4 x7 ut u0 q5 q8 q7 q1
    ·have mixZ:=pickZero73_3 (by decide) q1 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q3,q8⟩
     ·have jetCostZ:=pickZero73_3 (by decide) q1 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,q7⟩
      ·exact W.g16 _k10 2 o4 q0 ez u1 x9 u8 ezr x6 x1 un u0 q5 q8 u6 q7 q1
    ·rcases h.vCases with q3|⟨q3,q8,o2,o8,m5,m6⟩
     ·have mixZ:=pickZero73_3 (by decide) q1 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,q7⟩
      ·have jetCostZ:=pickZero73_3 (by decide) q1 jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨q9,y0⟩
       ·exact W.g16 _k10 3 o4 erz u1 q3 x9 u8 re x6 q2 ut u0 q5 q7 u6 y0 q1
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
      have mixZ:=pickZero73_3 (by decide) q1 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,q7⟩
      ·have jetCostZ:=pickZero73_3 (by decide) q1 jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨q9,y0⟩
       ·exact W.g16 _k10 4 o4 erz ez u1 x9 u8 vr av q2 ut u0 q5 q7 q8 y0 q1
  ·have mixZ:=pickZero73_4 (by decide) q1 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q0,y6,o5⟩|⟨q0,y6,o5⟩|⟨q0,y6⟩
   ·have jetCostZ:=pickZero73_4 (by decide) q1 jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨q2,q4,y4⟩|⟨q2,q4,y4⟩|⟨q2,q4⟩
    ·exact W.g15 _k7 4 ez kwz x9 u8 u1 uk x4 uv ut u0 q5 o5 kz y4 q1
    ·exact W.g15 _k7 5 ez kwz x9 u8 u1 uk x4 uv ut u0 q5 o5 kz y4 q1
    ·exact False.elim (W.f3 _k2 2 q0 q2)
   ·have jetCostZ:=pickZero73_4 (by decide) q1 jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨q2,q4,y4⟩|⟨q2,q4,y4⟩|⟨q2,q4⟩
    ·exact W.g15 _k7 6 ez kwz x9 u8 u1 uk x4 uv ut u0 q5 o5 kz y4 q1
    ·exact W.g15 _k7 7 ez kwz x9 u8 u1 uk x4 uv ut u0 q5 o5 kz y4 q1
    ·exact False.elim (W.f3 _k2 2 q0 q2)
   ·rcases h.vCases with q2|⟨q2,q4,y4,o4,t7,m1⟩
    ·rcases cashZ with q3|q3|⟨q3,q8⟩|⟨q3,q8⟩|q3
     ·rcases splitGap53 h.q.hp (by decide) (31) with q6|q6
      ·exact False.elim (W.f6 _k3 0 kwz q6 x7 ez q0)
      ·rcases splitMultiple53 hb0 (by decide) (-3) with q9|q9
       ·have jetCostZ:=pickZero73_4 (by decide) q1 jetCost
        try simp only[JSpec72,dSpec] at jetCostZ
        rcases jetCostZ with ⟨y1,o0,t0⟩|⟨y1,o0,t0⟩|⟨y1,o0⟩
        ·exact False.elim (W.f3 _k2 3 y1 q9)
        ·exact False.elim (W.f3 _k2 3 y1 q9)
        ·exact W.g15 _k7 8 h.q.hK x6 kwz ut x9 u8 uk x4 q2 u1 u0 q5 y6 o0 q9
       ·rcases h.uCases with y1|⟨y1,o0,t0,w4,m2⟩
        ·rcases h.zeros60 with ⟨y8,o6⟩|⟨y8,o6⟩|⟨y8,o6,t1,w1⟩|⟨y8,o6,t1,w1⟩|⟨y8,o6,t1,w1⟩|⟨y8,o6,t1,w1⟩|⟨y8,o6,t1,w1⟩
         ·rcases splitGap53 h.modT (by decide) (0) with o1|o1
          ·exact False.elim (W.f2 _k1 0 y8 y1 o1)
          ·have jetCostZ:=pickZero73_4 (by decide) q1 jetCost
           try simp only[JSpec72,dSpec] at jetCostZ
           rcases jetCostZ with ⟨o9,t6,w8⟩|⟨o9,t6,w8⟩|⟨o9,t6⟩
           ·exact False.elim (W.f3 _k2 2 o9 q0)
           ·exact False.elim (W.f3 _k2 2 o9 q0)
           ·exact W.g15 _k7 9 o1 y1 q6 q2 x9 u9 k0 u1 x4 u0 q5 y6 x6 t6 q9
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with o1|o1
          ·have jetCostZ:=pickZero73_4 (by decide) q1 jetCost
           try simp only[JSpec72,dSpec] at jetCostZ
           rcases jetCostZ with ⟨o9,t6,w8⟩|⟨o9,t6,w8⟩|⟨o9,t6⟩
           ·exact False.elim (W.f3 _k2 2 o9 q0)
           ·exact False.elim (W.f3 _k2 2 o9 q0)
           ·exact W.g17 _k11 6 y1 ay q6 q2 x9 u9 k0 u1 x4 o6 ut u0 q5 y6 o1 t6 q9
          ·rcases step53 k (0) with o9|o9
           ·have jetCostZ:=pickZero73_4 (by decide) q1 jetCost
            try simp only[JSpec72,dSpec] at jetCostZ
            rcases jetCostZ with ⟨t2,w6,m3⟩|⟨t2,w6,m3⟩|⟨t2,w6⟩
            ·exact False.elim (W.f3 _k2 2 t2 q0)
            ·exact False.elim (W.f3 _k2 2 t2 q0)
            ·exact W.g15 _k7 10 k0 o9 x9 u9 q6 ez x4 y1 ut x7 u0 q5 y6 w6 q9
           ·have jetCostZ:=pickZero73_4 (by decide) q1 jetCost
            try simp only[JSpec72,dSpec] at jetCostZ
            rcases jetCostZ with ⟨t2,w6,m3⟩|⟨t2,w6,m3⟩|⟨t2,w6⟩
            ·exact False.elim (W.f3 _k2 2 t2 q0)
            ·exact False.elim (W.f3 _k2 2 t2 q0)
            ·exact W.g15 _k7 11 q2 ez q6 x9 u8 o9 x4 y1 ut u1 u0 q5 y6 w6
         ·have jetCostZ:=pickZero73_4 (by decide) q1 jetCost
          try simp only[JSpec72,dSpec] at jetCostZ
          rcases jetCostZ with ⟨o1,t3,t8⟩|⟨o1,t3,t8⟩|⟨o1,t3⟩
          ·exact False.elim (W.f3 _k2 2 o1 q0)
          ·exact False.elim (W.f3 _k2 2 o1 q0)
          ·exact W.g16 _k10 5 ez u1 k0 o6 x9 u9 t1 x3 y1 ut x6 u0 q5 y6 t3 q0
         ·have jetCostZ:=pickZero73_4 (by decide) q1 jetCost
          try simp only[JSpec72,dSpec] at jetCostZ
          rcases jetCostZ with ⟨o1,t3,t8⟩|⟨o1,t3,t8⟩|⟨o1,t3⟩
          ·exact False.elim (W.f3 _k2 2 o1 q0)
          ·exact False.elim (W.f3 _k2 2 o1 q0)
          ·exact W.g16 _k10 6 w1 ez k0 o6 x9 u9 t1 y1 ut u1 u0 q5 y6 x6 t3 q0
         ·have jetCostZ:=pickZero73_4 (by decide) q1 jetCost
          try simp only[JSpec72,dSpec] at jetCostZ
          rcases jetCostZ with ⟨o1,t3,t8⟩|⟨o1,t3,t8⟩|⟨o1,t3⟩
          ·exact False.elim (W.f3 _k2 2 o1 q0)
          ·exact False.elim (W.f3 _k2 2 o1 q0)
          ·exact W.g16 _k10 5 ez u1 k0 o6 x9 u9 t1 x3 y1 ut x6 u0 q5 y6 t3 q0
         ·have jetCostZ:=pickZero73_4 (by decide) q1 jetCost
          try simp only[JSpec72,dSpec] at jetCostZ
          rcases jetCostZ with ⟨o1,t3,t8⟩|⟨o1,t3,t8⟩|⟨o1,t3⟩
          ·exact False.elim (W.f3 _k2 2 o1 q0)
          ·exact False.elim (W.f3 _k2 2 o1 q0)
          ·exact W.g16 _k10 7 u1 q2 k0 o6 x9 u9 w1 t1 y1 ut u0 q5 y6 x6 t3 q0
         ·have jetCostZ:=pickZero73_4 (by decide) q1 jetCost
          try simp only[JSpec72,dSpec] at jetCostZ
          rcases jetCostZ with ⟨o1,t3,t8⟩|⟨o1,t3,t8⟩|⟨o1,t3⟩
          ·exact False.elim (W.f3 _k2 2 o1 q0)
          ·exact False.elim (W.f3 _k2 2 o1 q0)
          ·exact W.g16 _k10 8 x6 ez k0 o6 x9 u9 w1 t1 y1 ut u0 q5 y6 u1 t3 q0
        ·rcases h.fix with y8|⟨y8,o6,t1⟩
         ·exact False.elim (W.f1 _k0 0 o0 y8)
         ·rcases h.cash67 with o1|⟨o1,t3⟩
          ·exact False.elim (W.f1 _k0 0 o0 o1)
          ·have jetCostZ:=pickZero73_4 (by decide) q1 jetCost
           try simp only[JSpec72,dSpec] at jetCostZ
           rcases jetCostZ with ⟨o9,t6,w8⟩|⟨o9,t6,w8⟩|⟨o9,t6⟩
           ·exact False.elim (W.f3 _k2 2 o9 q0)
           ·exact False.elim (W.f3 _k2 2 o9 q0)
           ·exact W.g16 _k10 9 x6 t3 q6 u1 x9 u8 m2 x4 av q2 um u0 q5 y6 t6 q0
     ·have jetCostZ:=pickZero73_4 (by decide) q1 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,q7,o3⟩|⟨q6,q7,o3⟩|⟨q6,q7⟩
      ·exact False.elim (W.f3 _k2 4 q6 q3)
      ·exact False.elim (W.f3 _k2 4 q6 q3)
      ·exact W.g15 _k7 12 h.q.hK x6 kwz ut x9 u8 u1 uk x4 q2 u0 q5 y6 q7 q3
     ·exact W.g15 _k7 13 h.q.hK x6 kwz ut x9 u8 u1 uk x4 q2 u0 q5 y6 q0 q8
     ·exact False.elim (W.f3 _k2 2 q3 q0)
     ·exact False.elim (W.f3 _k2 5 q3 q0)
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
     have jetCostZ:=pickZero73_4 (by decide) q1 jetCost
     try simp only[JSpec72,dSpec] at jetCostZ
     rcases jetCostZ with ⟨q3,q8,o2⟩|⟨q3,q8,o2⟩|⟨q3,q8⟩
     ·exact False.elim (W.f3 _k2 2 q3 q0)
     ·exact False.elim (W.f3 _k2 2 q3 q0)
     ·exact W.g15 _k7 14 ut ez kwz u1 x9 u8 kz x4 uv u0 q5 y6 q2 q8 q0
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x1:=h.pay.pole.1;have x3:=h.pay.floor;have x4:=h.pay.pos;have x5:=h.q.he.1;have x6:=h.q.he.2;have x7:=h.q.hv.1;have x9:=h.q.hc;have u0:=h.q.hL;have u1:=h.q.hi;have u9:=h.b0;have k0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[JSpec72,dSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q1,q5⟩|⟨q1,q5⟩|⟨q1,q5,t9⟩|⟨q1,q5,t9⟩|⟨q1,q5⟩
  ·rcases hf with q0|q0
   ·rcases costs53 mix hp with ⟨q2,q4⟩|⟨q2,q4,y4⟩|⟨q2,q4,y4⟩|⟨q2,q4⟩
    ·exact W.g16 _k10 10 u1 q0 ie x6 x9 h.bi uk x4 ut u0 q5 q4 h.q.hK jetCost hg
    ·exact W.g16 _k10 11 k0 q2 ie u1 x9 u9 q0 x4 uv ut u0 q5 y4 x5 jetCost hg
    ·exact False.elim (W.f3 _k2 6 q1 q2)
    ·exact False.elim (W.f3 _k2 7 q1 q2)
   ·rcases costs53 mix hp with ⟨q2,q4⟩|⟨q2,q4,y4⟩|⟨q2,q4,y4⟩|⟨q2,q4⟩
    ·exact W.g17 _k11 7 q1 q0 x5 k0 h.q.ha x9 u9 u1 av x4 x7 ut u0 q5 q4 jetCost hg
    ·exact W.g17 _k11 8 k0 q1 x7 x5 u1 x9 u9 av q0 x4 x1 un u0 q5 y4 jetCost hg
    ·exact False.elim (W.f3 _k2 6 q1 q2)
    ·exact False.elim (W.f3 _k2 7 q1 q2)
  ·rcases hf with q0|q0
   ·rcases costs53 mix hp with ⟨q2,q4⟩|⟨q2,q4,y4⟩|⟨q2,q4,y4⟩|⟨q2,q4⟩
    ·exact False.elim (W.f3 _k2 8 q1 q2)
    ·exact W.g16 _k10 12 k0 q1 u1 x9 u9 ie q0 x4 uv ut u0 q5 y4 x5 jetCost hg
    ·exact False.elim (W.f3 _k2 9 q1 q2)
    ·exact False.elim (W.f3 _k2 10 q1 q2)
   ·rcases costs53 mix hp with ⟨q2,q4⟩|⟨q2,q4,y4⟩|⟨q2,q4,y4⟩|⟨q2,q4⟩
    ·exact False.elim (W.f3 _k2 8 q1 q2)
    ·exact W.g17 _k11 9 k0 q1 x7 x5 u1 x9 u9 av q0 x4 x1 un u0 q5 y4 jetCost hg
    ·exact False.elim (W.f3 _k2 9 q1 q2)
    ·exact False.elim (W.f3 _k2 10 q1 q2)
  ·rcases hf with q0|q0
   ·rcases id hp with q2|⟨q2,q4⟩|q2
    ·exact False.elim (W.f3 _k2 11 q2 q1)
    ·rcases costs53 mix hp with ⟨q3,q8⟩|⟨q3,q8,o2⟩|⟨q3,q8,o2⟩|⟨q3,q8⟩
     ·exact False.elim (W.f3 _k2 12 q3 q1)
     ·exact False.elim (W.f3 _k2 11 q8 q1)
     ·exact W.g16 _k10 13 x4 k0 q0 ie u1 x9 u9 hg uv ut q4 t9 o2 x5 jetCost q1
     ·exact False.elim (W.f3 _k2 13 q2 q3)
    ·rcases costs53 mix hp with ⟨q3,q8⟩|⟨q3,q8,o2⟩|⟨q3,q8,o2⟩|⟨q3,q8⟩
     ·exact False.elim (W.f3 _k2 7 q3 q2)
     ·exact False.elim (W.f3 _k2 14 q8 q2)
     ·exact False.elim (W.f3 _k2 13 q3 q2)
     ·exact W.g16 _k10 14 x4 k0 q0 ie u1 x9 u9 hg uv ut u0 t9 q8 x5 jetCost q2
   ·rcases id hp with q2|⟨q2,q4⟩|q2
    ·exact False.elim (W.f3 _k2 11 q2 q1)
    ·rcases costs53 mix hp with ⟨q3,q8⟩|⟨q3,q8,o2⟩|⟨q3,q8,o2⟩|⟨q3,q8⟩
     ·exact False.elim (W.f3 _k2 12 q3 q1)
     ·exact False.elim (W.f3 _k2 11 q8 q1)
     ·exact W.g17 _k11 10 x4 k0 q0 av x7 u1 x9 u9 x5 hg x1 un q4 t9 o2 jetCost q2
     ·exact False.elim (W.f3 _k2 13 q2 q3)
    ·rcases costs53 mix hp with ⟨q3,q8⟩|⟨q3,q8,o2⟩|⟨q3,q8,o2⟩|⟨q3,q8⟩
     ·exact False.elim (W.f3 _k2 7 q3 q2)
     ·exact False.elim (W.f3 _k2 14 q8 q2)
     ·exact False.elim (W.f3 _k2 13 q3 q2)
     ·exact W.g17 _k11 11 x3 q0 av ie u1 hw h.bi her cm x6 x1 un u0 t9 q8 jetCost q2
  ·rcases hf with q0|q0
   ·rcases costs53 mix hp with ⟨q2,q4⟩|⟨q2,q4,y4⟩|⟨q2,q4,y4⟩|⟨q2,q4⟩
    ·exact False.elim (W.f3 _k2 15 q2 q1)
    ·exact False.elim (W.f3 _k2 16 q4 q1)
    ·exact False.elim (W.f3 _k2 17 q2 q1)
    ·exact W.g17 _k11 12 hw x3 ie av u1 x9 h.bi q0 hg h.q.hv.2 uv ut u0 t9 q4 jetCost q1
   ·rcases costs53 mix hp with ⟨q2,q4⟩|⟨q2,q4,y4⟩|⟨q2,q4,y4⟩|⟨q2,q4⟩
    ·exact False.elim (W.f3 _k2 15 q2 q1)
    ·exact False.elim (W.f3 _k2 16 q4 q1)
    ·exact False.elim (W.f3 _k2 17 q2 q1)
    ·exact W.g17 _k11 13 x3 q0 av ie her x6 h.bi hw cm u1 x1 un u0 t9 q4 jetCost q1
  ·rcases hf with q0|q0
   ·rcases costs53 mix hp with ⟨q2,q4⟩|⟨q2,q4,y4⟩|⟨q2,q4,y4⟩|⟨q2,q4⟩
    ·exact False.elim (W.f3 _k2 18 q2 q1)
    ·exact False.elim (W.f3 _k2 19 q4 q1)
    ·exact False.elim (W.f3 _k2 20 q2 q1)
    ·exact W.g17 _k11 14 hw x3 ie av u1 x9 h.bi q0 hg h.q.hv.2 uv ut u0 q5 q4 jetCost q1
   ·rcases costs53 mix hp with ⟨q2,q4⟩|⟨q2,q4,y4⟩|⟨q2,q4,y4⟩|⟨q2,q4⟩
    ·exact False.elim (W.f3 _k2 18 q2 q1)
    ·exact False.elim (W.f3 _k2 19 q4 q1)
    ·exact False.elim (W.f3 _k2 20 q2 q1)
    ·exact W.g17 _k11 15 q1 x3 ie x1 hw her x6 h.bi av cm q0 u1 un u0 q5 q4 jetCost
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x1:=h.pay.pole.1;have x4:=h.pay.pos;have x5:=h.q.he.1;have x7:=h.q.hv.1;have x9:=h.q.hc;have u1:=h.q.hi;have u2:=h.q.hr;have u3:=h.q.ha;have u9:=h.b0;have k0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=u2;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with y5|y5
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) y5 cost mix jetCost (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,JSpec72,dSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·rcases nu with q0|q0
    ·have q2:=q0
     have q3:=q0
     obtain ⟨q6,q7⟩:=mixCell
     obtain ⟨q9,y0⟩:=jetCell
     exact W.g18 _k14 0 hk x5 k0 u3 q0 x9 u9 x7 u1 x4 av ut wax0 wax1 q7 lmu hg y0
    ·rcases nearDiv53 nuq with q2|⟨q2,q4⟩
     ·have q3:=q0
      have q6:=q0
      obtain ⟨q9,y0⟩:=mixCell
      obtain ⟨y1,o0⟩:=jetCell
      exact W.g17 _k11 16 k0 hk u1 q0 x9 u9 ie x4 uv ut wax0 wax1 y0 lmu x5 hg o0
     ·have q3:=q0
      have q6:=q0
      obtain ⟨q9,y0⟩:=mixCell
      obtain ⟨y1,o0⟩:=jetCell
      exact False.elim (W.f2 _k1 1 y1 q4 hg)
   ·rcases nu with q0|q0
    ·have q2:=q0
     have q3:=q0
     obtain ⟨q6,q7,o3,w3⟩:=mixCell
     obtain ⟨q9,y0,y9,t4⟩:=jetCell
     exact W.g18 _k14 1 hk x5 k0 u3 x9 u9 x7 u1 x4 av ut wax3 wax0 t4 w3 q3 hg wax1
    ·rcases nearDiv53 nuq with q2|⟨q2,q4⟩
     ·have q3:=q0
      have q6:=q0
      obtain ⟨q9,y0,y9,t4⟩:=mixCell
      obtain ⟨y1,o0,t0,w4⟩:=jetCell
      exact W.g17 _k11 17 k0 hk u1 x9 u9 ie x4 uv ut wax3 wax0 w4 t4 q6 x5 hg wax1
     ·have q3:=q0
      have q6:=q0
      obtain ⟨q9,y0,y9,t4⟩:=mixCell
      obtain ⟨y1,o0,t0,w4⟩:=jetCell
      exact False.elim (W.f2 _k1 2 q4 y1 hg)
   ·rcases nu with q0|q0
    ·have q2:=q0
     have q3:=q0
     obtain ⟨q6,q7,o3,w3⟩:=mixCell
     obtain ⟨q9,y0,y9,t4⟩:=jetCell
     exact W.g18 _k14 2 hk x5 k0 u3 wax0 x9 u9 x7 u1 x4 av ut t4 q0 w3 lmu hg wax3
    ·rcases nearDiv53 nuq with q2|⟨q2,q4⟩
     ·have q3:=q0
      have q6:=q0
      obtain ⟨q9,y0,y9,t4⟩:=mixCell
      obtain ⟨y1,o0,t0,w4⟩:=jetCell
      exact W.g17 _k11 18 k0 hk u1 wax0 x9 u9 ie x4 uv ut w4 q0 t4 lmu x5 hg wax3
     ·have q3:=q0
      have q6:=q0
      obtain ⟨q9,y0,y9,t4⟩:=mixCell
      obtain ⟨y1,o0,t0,w4⟩:=jetCell
      exact False.elim (W.f2 _k1 3 q4 y1 hg)
   ·rcases nu with q0|q0
    ·have q2:=q0
     have q3:=q0
     obtain ⟨q6,q7,o3⟩:=mixCell
     obtain ⟨q9,y0,y9⟩:=jetCell
     exact W.g18 _k14 3 hk x5 k0 ie q0 y5 u9 x1 u1 x4 av ut u2 y9 o3 lmu cm wax2
    ·have q2:=q0
     have q3:=q0
     obtain ⟨q6,q7,o3⟩:=mixCell
     obtain ⟨q9,y0,y9⟩:=jetCell
     exact W.g16 _k10 15 k0 hk u1 y5 u9 x5 h.q.hs x4 ur ut y9 o3 wax0 rv cm wax2
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,dSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with q0|q0
   ·rcases nu2 with q2|q2
    ·rcases nu with q3|q3
     ·exact W.g20 _k16 0 hk x5 k0 u3 q0 u1 u9 x7 cm x4 av ut y2 y hL lmu3 q3 y3 q2 y5
     ·exact W.g20 _k16 1 cm hk q3 x5 q0 k0 u9 x1 x7 u1 u3 y x4 lmu3 lmu y2 av y3 q2 y5
    ·rcases nu with q3|q3
     ·exact W.g20 _k16 2 cm hk q2 x5 q0 k0 u9 x1 un u1 ie y2 x4 lmu3 u2 y av y3 q3 y5
     ·exact W.g20 _k16 3 cm hk q2 x5 q0 k0 u9 x1 ut u1 ie y2 x4 u2 y q3 av y3 lmu3 y5
   ·rcases nearDiv53 nuq3 with q2|⟨q2,q4⟩
    ·rcases nu2 with q3|q3
     ·rcases nu with q6|q6
      ·exact W.g20 _k16 4 cm hk q0 x5 q3 k0 u9 u1 x7 x1 u3 x4 lmu2 y y2 q6 av y3 lmu3 y5
      ·exact W.g20 _k16 5 cm hk q0 x5 q3 k0 u9 x1 x7 u1 u3 y x4 lmu2 lmu3 y2 av y3 q6 y5
     ·rcases nu with q6|q6
      ·exact W.g20 _k16 6 cm hk q0 x5 q6 k0 u9 x1 un u1 ie y2 x4 lmu q2 y av y3 q3 y5
      ·exact W.g19 _k15 0 k0 hk u1 q0 ie u9 cm x4 uv ut y2 q2 y lmu3 q6 x5 y3 q3 y5
    ·rcases nu2 with q3|q3
     ·rcases nu with q6|q6
      ·exact W.g20 _k16 7 q2 x5 lmu2 u3 q3 u1 u9 x7 cm x4 av ut k0 y y2 q6 y3 hk y5
      ·exact W.g20 _k16 8 cm q2 q6 x5 q3 k0 u9 x1 lmu2 u1 u3 x7 x4 y y2 av y3 hk y5
     ·rcases nu with q6|q6
      ·exact W.g20 _k16 9 cm u2 q3 x5 q6 k0 u9 x1 lmu u1 ie un x4 y y2 av y3 hk y5
      ·exact W.g19 _k15 1 k0 q2 u1 x7 u9 x5 cm x4 ut hk y2 rv y q6 ur y3 q3 y5
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x1:=h.pay.pole.1;have x3:=h.pay.floor;have x4:=h.pay.pos;have x5:=h.q.he.1;have x6:=h.q.he.2;have x7:=h.q.hv.1;have x8:=h.q.hv.2;have x9:=h.q.hc;have u0:=h.q.hL;have u1:=h.q.hi;have u3:=h.q.ha;have u8:=h.bi;have u9:=h.b0;have k0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with y5|⟨y5,t5⟩|⟨y5,t5⟩|⟨y5,t5⟩
  ·have oneAll:=mainBands73 (by decide) (one y5) (mainY y5) (mainJ y5)
   simp only[JSpec72,dSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exact False.elim (W.f8 _k5 3 hw high.eq u9 x8 x7 k0 u3 wax0 hg)
   ·exact False.elim (W.f8 _k5 4 x7 u3 x8 wax0 u9 hw k0 high.eq hg)
   ·obtain ⟨q0,y6,o5⟩:=mixCell
    obtain ⟨q2,q4,y4⟩:=jetCell
    exact W.g17 _k11 19 hw x7 ut av ie k0 x9 u9 u3 hg high.eq x4 wax1 wax2 o5 y4 wax0
   ·obtain ⟨q0,y6⟩:=jetCell
    obtain ⟨q2,q4⟩:=mixCell
    rcases splitGap53 h.q.hp (by decide) (57) with q3|q3
    ·rcases step53 k (69) with q6|q6
     ·exact False.elim (W.f8 _k5 5 q6 high.eq x8 x7 u3 k0 u9 hg wax0)
     ·rcases step53 i (0) with q9|q9
      ·exact False.elim (W.f9 _k6 0 q9 high.eq la x7 u3 u9 x6 hg q3 wax0)
      ·exact W.g17 _k11 20 ie high.eq la u3 q9 x9 q6 x8 hg x4 av ut u0 wax1 q4 wax0 y6
    ·rcases h.uCases with q6|⟨q6,q7,o3,w3,m0⟩
     ·rcases h.highCash64 high with ⟨q9,y0⟩|q9|⟨q9,y0,y9,t4⟩|⟨q9,y0,y9,t4⟩
      ·rcases splitGap53 h.modT (by decide) (0) with y1|y1
       ·exact False.elim (W.f2 _k1 0 q9 q6 y1)
       ·rcases step53 k (70) with y8|y8
        ·exact W.g16 _k10 16 q6 y1 y8 q3 y5 cm k0 x7 x4 u9 u0 wax1 q4 ie wax0 y6
        ·exact W.g16 _k10 17 y8 q3 k0 u9 u1 q6 y5 y1 x4 cm u0 wax1 q4 ie wax0 y6
      ·exact W.g17 _k11 21 q3 high.eq u1 q9 y5 u8 wax0 x4 ie x5 ut u0 wax1 q4 q6 cm y6
      ·exact W.g17 _k11 22 wax0 y0 k0 ie x9 u9 high.eq hg x4 u1 ut u0 wax1 q4 x5 q6 y6
      ·exact False.elim (W.f9 _k6 1 x8 high.eq k0 x6 hw u9 y9 hg x7 wax0)
     ·exact W.g17 _k11 23 hg k0 high.eq o3 uv x9 u9 wax0 x5 u1 q7 x7 u0 wax1 q4 x4 y6
   ·obtain ⟨q0,y6,o5,o7⟩:=jetCell
    obtain ⟨q2,q4,y4,o4⟩:=mixCell
    exact W.g17 _k11 24 u9 high.eq k0 x5 u1 x9 x7 x4 o7 av x1 un wax1 wax3 o4 hg wax0
   ·obtain ⟨q0,y6,o5⟩:=mixCell
    obtain ⟨q2,q4,y4⟩:=jetCell
    rcases step53 r (89) with q3|q3
    ·exact W.g17 _k11 25 x7 k0 q3 u3 high.eq x9 u9 x4 hg ie av ut u0 wax2 o5 y4 wax0
    ·rcases h.uCases with q6|⟨q6,q7,o3,w3,m0⟩
     ·rcases h.vCases with q9|⟨q9,y0,y9,t4,m7,m8⟩
      ·rcases step53 k (83) with y1|y1
       ·rcases step53 e (0) with y8|y8
        ·exact False.elim (W.f7 _k4 0 y8 u9 ie q3 x7 y1 k0 wax0)
        ·exact W.g16 _k10 18 y8 x4 x7 y1 y5 u9 cm q3 k0 q6 ut u0 wax2 o5 y4 wax0
       ·exact W.g16 _k10 19 x5 u1 q3 q6 y5 u8 q9 cm x4 y1 ut u0 wax2 o5 y4 wax0
      ·exact W.g17 _k11 26 ie high.eq u1 k0 y0 x4 x9 q9 u9 hg q6 ut u0 wax2 o5 y4 wax0
     ·exact W.g17 _k11 27 u1 high.eq k0 o3 uv x9 x5 hg u9 q7 x7 u0 wax2 o5 x4 y4 wax0
   ·rcases h.mains60 high with ⟨q0,y6⟩|⟨q0,y6,o5,o7⟩|⟨q0,y6,o5,o7⟩|⟨q0,y6,o5,o7,w0⟩|⟨q0,y6,o5,o7,w0⟩
    ·rcases h.cash67 with q2|⟨q2,q4⟩
     ·exact False.elim (W.f1 _k0 0 q0 q2)
     ·obtain ⟨q3,q8,o2,_⟩:=mixCell
      obtain ⟨q6,q7,o3,_⟩:=jetCell
      rcases splitGap53 h.q.hp (by decide) (42) with q9|q9
      ·exact W.g17 _k11 28 x7 u3 x6 high.w2 lm x9 u8 x3 q4 x8 q9 av wax1 wax2 o2 o3 wax0
      ·rcases h.vCases with y1|⟨y1,o0,t0,w4,m2,m9⟩
       ·rcases h.uCases with y8|⟨y8,o6,t1,w1,x0⟩
        ·rcases splitGap53 h.modT (by decide) (42) with o1|o1
         ·rcases step53 k (106) with o9|o9
          ·exact W.g17 _k11 29 x7 cm high.eq o9 ie q9 y5 u8 lm q4 o1 y8 wax1 wax2 o2 o3 wax0
          ·exact W.g17 _k11 30 o1 u1 x5 wax0 cm high.eq y5 u8 y1 q4 o9 y8 wax1 wax2 o2 q9 o3
         ·rcases step53 k (106) with o9|o9
          ·exact W.g17 _k11 31 x7 q9 o9 cm lm y5 u8 ie q4 y8 x3 wax1 wax2 o2 high.eq o3 wax0
          ·rcases step53 T (174) with t2|t2
           ·rcases splitGap53 h.modT (by decide) (43) with w7|w7
            ·exact W.g17 _k12 0 o9 w7 cm x5 q9 y1 y5 u8 high.eq q4 y8 wax1 wax2 o2 u1 o3 wax0
            ·exact False.elim (W.f2 _k1 4 t2 w7 un)
           ·rcases splitGap53 h.modT (by decide) (43) with w7|w7
            ·exact False.elim (W.f2 _k1 5 y8 w7 t2)
            ·exact W.g17 _k12 1 o9 y8 cm q9 x5 u1 y5 u8 y1 x3 w7 wax1 wax2 o2 high.eq o3 wax0
        ·rcases splitGap53 h.q.hp (by decide) (43) with o1|o1
         ·rcases step53 T (180) with o9|o9
          ·rcases splitGap53 h.modT (by decide) (44) with t2|t2
           ·exact W.g17 _k12 2 high.eq cm t1 ie o1 y5 u8 t2 q4 lm um wax1 wax2 o2 y1 o3 wax0
           ·exact False.elim (W.f2 _k1 6 t2 y8 o9)
          ·rcases step53 r (86) with t2|t2
           ·exact False.elim (W.f6 _k3 1 x7 ie lm t1 hg q9 t2)
           ·exact W.g17 _k12 3 t2 high.eq cm o1 o9 lm y5 u8 q4 y1 x3 wax1 wax2 o2 uv o3 wax0
         ·exact W.g17 _k12 4 x3 cm high.eq high.w5 u1 y5 u8 ie q4 x5 um wax1 wax2 o2 o1 o3 wax0
       ·exact False.elim (W.f1 _k0 1 m2 q0)
    ·obtain ⟨q2,q4,y4,_⟩:=mixCell
     rcases splitGap53 h.q.hp (by decide) (42) with q3|q3
     ·rcases step53 p (373) with q6|q6
      ·exact False.elim (W.f9 _k6 2 o7 x7 x8 y6 q6 high.eq y5 x6 q3 wax0)
      ·obtain ⟨q9,y0,y9,_⟩:=jetCell
       exact W.g17 _k12 5 av o5 q3 u3 high.eq x9 u8 hg q6 x8 x1 x7 wax1 wax2 y4 y9 wax0
     ·rcases h.vCases with q6|⟨q6,q7,o3,w3,m0,m4⟩
      ·rcases step53 p (399) with q9|q9
       ·obtain ⟨y1,o0,t0,_⟩:=jetCell
        exact W.g17 _k12 6 o7 high.eq q6 q9 ie y5 u8 y6 cm q0 ut wax1 wax2 y4 q3 t0 wax0
       ·obtain ⟨y1,o0,t0,_⟩:=jetCell
        exact W.g17 _k12 7 high.eq x5 q6 q3 y5 u8 cm q9 u1 q0 ut wax1 wax2 y4 y6 t0 wax0
      ·obtain ⟨q9,y0,y9,_⟩:=jetCell
       exact W.g17 _k12 8 o7 high.eq high.w2 q6 u1 y5 u8 ie cm uv ut wax1 wax2 y4 q7 y9 wax0
    ·rcases h.vCases with q2|⟨q2,q4,y4,o4,t7,m1⟩
     ·obtain ⟨q3,q8,o2,_⟩:=mixCell
      rcases splitGap53 h.q.hp (by decide) (42) with q6|q6
      ·exact False.elim (W.f6 _k3 2 hg lm q2 x6 y6 u3 q6)
      ·obtain ⟨q9,y0,y9,_⟩:=jetCell
       exact W.g17 _k12 9 o7 high.eq q6 u1 y5 u8 cm y6 q2 q0 ut wax1 wax2 o2 lm y9 wax0
     ·exact False.elim (W.f6 _k3 3 u1 o5 high.w2 x6 q2 q4)
    ·obtain ⟨q2,q4,y4,_⟩:=mixCell
     obtain ⟨q3,q8,o2,_⟩:=jetCell
     exact W.g17 _k12 10 o7 x7 cm high.eq lm y6 y5 u8 x5 q0 ut wax1 wax2 y4 ie o2 wax0
    ·obtain ⟨q2,q4,y4,_⟩:=mixCell
     obtain ⟨q3,q8,o2,_⟩:=jetCell
     exact W.g17 _k12 11 o7 x5 x7 y6 high.eq y5 u8 cm lm q0 ut wax1 wax2 y4 ie o2 wax0
   ·rcases se y5 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,y6⟩|⟨q0,y6,o5,o7⟩|⟨q0,y6,o5,o7⟩|⟨q0,y6,o5,o7,w0⟩|⟨q0,y6,o5,o7,w0⟩
     ·rcases h.cash67 with q2|⟨q2,q4⟩
      ·exact False.elim (W.f1 _k0 0 q0 q2)
      ·obtain ⟨q3,q8⟩:=mixCell
       obtain ⟨q6,q7⟩:=jetCell
       exact W.g17 _k12 12 x3 cm high.eq ie u1 y5 u8 lm q4 high.w2 x5 av u0 y7 q8 q7 wax0
     ·obtain ⟨q2,q4⟩:=mixCell
      obtain ⟨q3,q8⟩:=jetCell
      exact W.g17 _k12 13 o7 high.eq u1 x7 lm x5 y5 u8 cm q0 ut u0 y7 q4 high.w2 q8 wax0
     ·rcases h.vCases with q2|⟨q2,q4,y4,o4,t7,m1⟩
      ·obtain ⟨q3,q8⟩:=mixCell
       obtain ⟨q6,q7⟩:=jetCell
       exact W.g17 _k12 14 o7 cm u3 lm y5 u8 u1 y6 q2 q0 ut u0 y7 q8 high.eq q7 wax0
      ·exact False.elim (W.f6 _k3 3 u1 o5 high.w2 x6 q2 q4)
     ·obtain ⟨q2,q4⟩:=mixCell
      obtain ⟨q3,q8⟩:=jetCell
      exact W.g17 _k12 15 o7 x7 x5 high.eq lm y5 u8 y6 cm q0 ut u0 y7 q4 ie q8 wax0
     ·obtain ⟨q2,q4⟩:=mixCell
      obtain ⟨q3,q8⟩:=jetCell
      exact W.g17 _k12 16 o7 x7 cm y6 x5 y5 u8 high.eq lm q0 ut u0 y7 q4 ie q8 wax0
    ·rcases h.mains60 high with ⟨q0,y6⟩|⟨q0,y6,o5,o7⟩|⟨q0,y6,o5,o7⟩|⟨q0,y6,o5,o7,w0⟩|⟨q0,y6,o5,o7,w0⟩
     ·rcases h.cash67 with q2|⟨q2,q4⟩
      ·exact False.elim (W.f1 _k0 0 q0 q2)
      ·obtain ⟨q3,q8⟩:=mixCell
       obtain ⟨q6,q7⟩:=jetCell
       exact W.g17 _k12 17 x3 cm x5 ie high.eq y5 u8 u1 q4 high.w2 lm av u0 wax1 q8 q7 ge8
     ·obtain ⟨q2,q4⟩:=mixCell
      obtain ⟨q3,q8⟩:=jetCell
      exact W.g17 _k12 18 o7 high.eq x7 lm x5 y5 u8 cm u1 high.w2 q0 ut u0 wax1 q4 q8 ge8
     ·rcases h.vCases with q2|⟨q2,q4,y4,o4,t7,m1⟩
      ·obtain ⟨q3,q8⟩:=mixCell
       obtain ⟨q6,q7⟩:=jetCell
       exact W.g17 _k12 19 o7 u1 cm u3 y5 u8 lm y6 q2 q0 ut u0 wax1 q8 high.eq q7 ge8
      ·exact False.elim (W.f6 _k3 4 high.w2 o5 u1 x6 q2 q4)
     ·obtain ⟨q2,q4⟩:=mixCell
      obtain ⟨q3,q8⟩:=jetCell
      exact W.g17 _k12 20 o7 lm x5 high.eq y6 y5 u8 x7 cm q0 ut u0 wax1 q4 ie q8 ge8
     ·obtain ⟨q2,q4⟩:=mixCell
      obtain ⟨q3,q8⟩:=jetCell
      exact W.g17 _k12 21 o7 x7 cm y6 x5 y5 u8 high.eq lm q0 ut u0 wax1 q4 ie q8 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 y5 with q0|⟨q0,y6⟩|q0
   ·exact W.g17 _k12 22 av high.eq la t5 u1 q0 u9 x5 k0 x4 x7 ut u0 y y2 y3 y5
   ·exact W.g17 _k12 23 k0 u1 av t5 high.eq x5 u9 x4 y5 x7 x1 un y6 y y2 y3 q0
   ·rcases h.mains60 high with ⟨q2,q4⟩|⟨q2,q4,y4,o4⟩|⟨q2,q4,y4,o4⟩|⟨q2,q4,y4,o4,t7⟩|⟨q2,q4,y4,o4,t7⟩
    ·rcases h.cash67 with q3|⟨q3,q8⟩
     ·exact False.elim (W.f1 _k0 0 q2 q3)
     ·exact W.g17 _k12 24 x3 t5 high.w2 ie high.eq y5 u8 lm q8 u1 x5 av u0 y y2 y3 q0
    ·exact W.g17 _k12 25 o4 x5 u1 t5 lm high.eq x7 u8 y5 q2 ut u0 y y2 high.w2 y3 q0
    ·exact W.g17 _k12 26 o4 t5 y5 high.w5 high.w2 u1 u8 ie q2 uv ut u0 y y2 high.eq y3 q0
    ·exact W.g17 _k12 27 o4 lm x7 high.eq q4 y5 u8 t5 ie x5 q2 ut u0 y y2 y3 q0
    ·exact W.g17 _k12 28 o4 t5 x5 q4 ie high.eq y5 u8 x7 lm q2 ut u0 y y2 y3 q0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 y5 with q0|⟨q0,y6,o5⟩|q0
   ·exact W.g17 _k12 29 av t5 la q0 u1 high.eq u9 x5 k0 x4 x7 ut u0 y y2 y3 y5
   ·exact W.g17 _k12 30 x4 t5 u1 av x5 high.eq high.w2 u9 x7 u3 x1 k0 y6 y y2 y3 y5
   ·exact W.g17 _k12 31 q0 y5 u1 lm high.eq ie x3 u8 x5 cm high.w2 av ut u0 y y2 y3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact W.g17 _k13 0 av high.eq x5 u1 t5 lm u9 ie k0 x4 x1 un u0 y y2 y3 y5
