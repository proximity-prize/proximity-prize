import Mathlib.Tactic
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
namespace _F401_0
open ProximityPrize.SubmissionBinaryLower.FQ.S
def gz:=a (a (s (a (m 2 v2) (m 2 v3)) (m 3 v4)) (m 2 v0)) (m 2 v5)
def gA:=a (s (a (a (k 2) (m 2 v2)) (m 4 v3)) (m 2 v4)) (m 2 v0)
def gB:=n (k 2)
def gC:=s (a (a (s (s (m 17 v8) v9) (m 20 v10)) (m 5 v2)) (m 10 v3)) (m 3 v4)
def gD:=m 2 v13
def gE:=a v2 (m 3 v0)
def gF:=m 2 v10
def gG:=m 56 v0
def gH:=a (s (m 4 v0) v1) (m 4 v5)
def gI:=m 4 v13
def gJ:=m 2 v14
def gK:=m 2 v11
def gL:=m 69 v0
def gM:=m 4 v12
def gN:=n (k 4)
def gO:=s (a (a (s (s (m 17 v7) v9) (m 20 v10)) (m 5 v2)) (m 10 v3)) (m 3 v4)
def gP:=s (a (a (s (s (m 17 v7) v8) (m 20 v9)) (m 5 v1)) (m 10 v2)) (m 3 v3)
def gQ:=s (a (m 2 v2) (m 2 v3)) (m 2 v4)
def gR:=n (k 8)
def gS:=m 2 v12
def gT:=a (a (a (s (m 15 v8) (m 20 v10)) (m 3 v2)) (m 6 v3)) (m 2 v4)
def gU:=a (a (a (s (m 15 v7) (m 20 v9)) (m 3 v1)) (m 6 v2)) (m 2 v3)
def gV:=a (m 2 v1) (m 2 v0)
def gW:=a (m 2 v2) (m 2 v0)
def gX:=m 8 v11
def gY:=m 8 v10
def gZ:=a (s (s (m 7 v7) (m 2 v8)) (m 5 v9)) (m 2 v1)
def h0:=m 31 v0
def h1:=m 3 v15
def h2:=a (s v2 v4) v0
def h3:=m 10 v10
def h4:=a (s (s (m 7 v8) gF) (m 5 v11)) (m 2 v2)
def h5:=a v1 (m 3 v0)
def h6:=s (a (n v2) v4) v0
def h7:=m 14 v3
def h8:=m 12 v4
def h9:=m 4 v11
def ha:=m 24 v0
def hb:=s (s (m 22 v6) (m 9 v8)) (m 10 v9)
def hc:=s (s (m 22 v6) (m 9 v7)) (m 10 v8)
def hd:=s (s (m 22 v7) (m 9 v8)) (m 10 v9)
def b:=L z0 (a (n v0) v1)
def o:=L z0 v2
def bl:=L z0 (a (a (s (n v2) (m 2 v3)) (m 3 v4)) v0)
def cz:=L z0 (a (a z1 (m 2 v3)) v0)
def cY:=L z0 (n v1)
def cc:=L z0 (s (n z1) v4)
def b1:=L z0 v1
def gs:=L z0 (s (a (m 2 v0) (m 4 v2)) v1)
def dl:=L z0 (n v2)
def ee:=L z0 (s (n z1) v0)
def d:=L z0 (s z1 v1)
def i:=L z0 v6
def g:=L z0 (s (a z1 (m 2 v3)) v4)
def J:=L z0 v5
def br:=L z0 (s (a v7 (m 2 v0)) v5)
def ca:=L z0 (a (s (a (n v7) (m 2 v2)) (m 4 v6)) (m 2 v8))
def bg:=L z0 (s gB v8)
def bz:=L (a (a (a (s (a (s (a (a hb (m 9 v1)) (m 14 v2)) (m 12 v3)) gL) (m 30 v10)) v11) gM) (m 4 v5)) (n z1)
def N:=L z0 (s v0 v10)
def bA:=L z0 (s (s z1 v0) v5)
def cr:=L z0 (a (a (s (n v1) (m 2 v2)) (m 3 v3)) v0)
def bP:=L z0 (s (a v6 (m 2 v0)) v4)
def B:=L z0 v11
def b5:=L z0 (s (a (n v8) (m 2 v9)) v3)
def bh:=L z0 (a (a gV gM) v4)
def ct:=L z0 (a (a z1 (m 2 v2)) v0)
def bS:=L z0 (s (a (s v6 (m 2 v1)) (m 4 v5)) (m 2 v7))
def c:=L z0 v7
def co:=L z0 (s (n z1) v3)
def cy:=L z0 (n v9)
def b6:=L z0 (n v0)
def e:=L z0 (a (n z1) v0)
def cp:=L z0 (n v10)
def bd:=L z0 (s (s (n v9) v11) v12)
def cA:=L z0 (a (n z1) v9)
def ba:=L (a (a (a (s (a (s (a (a (s (s (m 22 v7) (m 9 v9)) h3) (m 9 v1)) (m 14 v2)) (m 12 v3)) gL) (m 30 v11)) v12) gI) (m 4 v6)) (n z1)
def b0:=L z0 (s (s z1 v0) v6)
def b3:=L z0 (s (a z1 (m 2 v2)) v3)
def bi:=L z0 (s (a v7 (m 2 v0)) v4)
def f:=L z0 v12
def bu:=L z0 (s (a (n v9) gF) v3)
def bH:=L z0 (a (a gV gI) v4)
def bV:=L z0 (s (a (s v7 (m 2 v1)) (m 4 v6)) (m 2 v8))
def bo:=L z0 (a (n z1) v5)
def bb:=L z0 (n v11)
def bv:=L z0 (s (s (n v10) v14) v5)
def dh:=L z0 (a (n v13) v14)
def be:=L z0 v8
def cq:=L z0 (a (n z1) v10)
def bW:=L z0 (a (a z1 gI) v14)
def di:=L z0 (s h5 v14)
def ea:=L z0 (a (n z1) v4)
def gm:=L z0 (s (s (n v9) v13) v4)
def cB:=L z0 (s (a gR v12) v13)
def l:=L (a (a (a (s (a (s (a (a (s (s (m 22 v8) (m 9 v9)) h3) (m 9 v2)) h7) h8) gL) (m 30 v11)) v12) gI) (m 4 v7)) (n z1)
def b7:=L z0 (s (a (m 2 v4) (m 4 v6)) v5)
def bp:=L z0 (a (a v8 (m 3 v0)) v14)
def w:=L z0 (a (a z1 (m 4 v14)) v15)
def j:=L z0 (s (a (n v9) gF) v4)
def b8:=L z0 (a (a gW gI) v5)
def b4:=L z0 (s gH v15)
def z:=L z0 (s (s (n v10) v14) v6)
def bj:=L z0 (s (a gR v13) v14)
def gn:=L z0 (s v12 v6)
def bf:=L z0 (s (a v8 (m 2 v0)) v5)
def go:=L z0 (a (a (s (s gR (m 6 v12)) gD) gJ) (m 6 v6))
def gp:=L z0 (a (s gN v1) v0)
def gq:=L z0 (n v12)
def gr:=L z0 (s (s (a (m 6 v12) gD) gJ) (m 6 v6))
def dj:=L z0 v16
def cZ:=L z0 (s (a (m 2 v3) (m 4 v5)) v4)
def eb:=L z0 (a (a v7 (m 3 v0)) v14)
def gu:=L z0 (a (a (s (s (a (a (s (s (m 9 v7) v9) h3) (m 2 v1)) (m 4 v2)) v3) (m 3 v16)) h0) (m 3 v6))
def gv:=L z0 (a (a (a (s (a (s (s (a (a (s (s (m 17 v7) v9) (m 20 v10)) (m 5 v1)) (m 10 v2)) (m 3 v3)) (m 3 v16)) gG) gX) v12) gD) (m 4 v6))
def dk:=L z0 (s (a (a (s (a (m 2 v1) (m 2 v2)) (m 3 v3)) (m 2 v0)) (m 2 v4)) v15)
def bX:=L z0 v4
def cC:=L z0 (s (s z1 v0) v4)
def gw:=L z0 (a (n z1) v1)
def ec:=L z0 (s (a (a (n z1) v6) (m 2 v0)) v4)
def h:=L z0 (s v0 v11)
def ed:=L z0 (a (a (a v1 v0) gD) v4)
def gx:=L z0 (s h5 v15)
def bI:=L z0 (s (s z1 v0) v7)
def x:=L z0 (s (a (a (n z1) v8) (m 2 v0)) v5)
def r:=L (a (a (a (s (a (s (a (a (s (s (m 22 v8) (m 9 v10)) (m 10 v11)) (m 9 v2)) h7) h8) gL) (m 30 v12)) v13) (m 4 v14)) (m 4 v7)) (n z1)
def y:=L z0 (s v0 v12)
def t:=L z0 v13
def V:=L z0 (a (a z1 (m 4 v15)) v16)
def D:=L z0 (s (a (n v10) gK) v4)
def bc:=L z0 (a (a gW (m 4 v14)) v5)
def cd:=L z0 (s (a (s v8 (m 2 v2)) (m 4 v7)) (m 2 v9))
def b2:=L z0 (s gH v16)
def I:=L z0 (a (n z1) v6)
def bJ:=L z0 (a (s (n z1) (m 2 v3)) v4)
def U:=L z0 (s (s (n v11) v15) v6)
def cD:=L z0 (s v2 v5)
def d0:=L z0 v9
def gy:=L z0 (a (n z1) v11)
def bY:=L z0 (s v2 v16)
def bq:=L z0 (s (a v8 v16) v5)
def ce:=L z0 (a (s (n z1) (m 2 v2)) v3)
def cE:=L z0 (s (a (a (n z1) v7) (m 2 v0)) v4)
def cF:=L (a (a (a (s (a (s (a (a hc (m 9 v1)) (m 14 v2)) (m 12 v3)) gL) (m 30 v9)) v10) h9) (m 4 v5)) (n z1)
def bw:=L z0 (s v0 v9)
def cf:=L z0 (s (a (n v7) (m 2 v8)) v3)
def d1:=L z0 (a (a gV h9) v4)
def ef:=L z0 (a (a (a v1 v0) gK) v4)
def d2:=L z0 (s (a (s (a (a (a (s (m 15 v6) (m 20 v8)) (m 3 v1)) (m 6 v2)) (m 2 v3)) v12) (m 50 v0)) (m 2 v9))
def dm:=L z0 (a (a (a (s (a (s (s (a (a (s (s (m 17 v6) v7) (m 20 v8)) (m 5 v1)) (m 10 v2)) (m 3 v3)) (m 3 v12)) gG) (m 8 v9)) v10) gK) (m 4 v5))
def d3:=L z0 (n v8)
def dn:=L z0 (s (n z1) v11)
def cg:=L z0 v10
def dp:=L z0 (s (s (n v8) v10) v11)
def bK:=L (a (a (a (s (a (s (a (a hd (m 9 v1)) (m 14 v2)) (m 12 v3)) gL) (m 30 v10)) v11) gM) (m 4 v6)) (n z1)
def bL:=L z0 v14
def cG:=L z0 (a (a v7 (m 3 v0)) v13)
def dq:=L z0 (s (a (s gU v14) (m 50 v0)) gF)
def d4:=L z0 (a (a (a (s (a (s gP (m 3 v14)) gG) gY) v11) gS) (m 4 v6))
def bZ:=L z0 (s (s (n v9) v13) v5)
def eg:=L z0 (a (n v12) v13)
def dr:=L z0 (s (n z1) v12)
def eh:=L z0 (s (a z1 (m 2 v0)) v1)
def ds:=L z0 (a (n v8) (m 2 v0))
def d5:=L z0 (a (s (a (s (n v8) v3) (m 2 v0)) (m 2 v5)) (m 2 v4))
def ei:=L z0 (s (a gV gM) v4)
def dt:=L z0 (a (a (s (a (m 2 v1) (m 2 v2)) (m 2 v3)) gS) (m 2 v5))
def bM:=L z0 v15
def ej:=L z0 (s (a (s gT v15) (m 50 v0)) gK)
def d6:=L z0 (a (a (a (s (a (s gC h1) gG) gX) v12) gD) (m 4 v7))
def bx:=L z0 (a (s (a (s (n v9) v4) (m 2 v0)) (m 2 v6)) (m 2 v5))
def bN:=L z0 (s (a gW gI) v5)
def ch:=L z0 (s (s (a (a gA gI) (m 8 v6)) (m 2 v1)) v5)
def ek:=L z0 (s (n z1) v13)
def el:=L z0 (s (a (s gU v13) (m 50 v0)) gF)
def em:=L z0 (a (s (a (s gZ gD) ha) gY) v12)
def en:=L z0 (a (a (a (s (a (s gP (m 3 v13)) gG) gY) v11) gS) (m 4 v6))
def eo:=L z0 (s (a (s gT v14) (m 50 v0)) gK)
def du:=L z0 (a (a (a (s (a (s gC (m 3 v14)) gG) gX) v12) gD) (m 4 v7))
def d7:=L z0 (a (s (a h2 gD) (m 2 v6)) v5)
def q:=L z0 v3
def ep:=L z0 (a v6 (m 2 v0))
def er:=L z0 (a (a (s (s (a (a (s (s (m 9 v6) v7) (m 10 v8)) (m 2 v1)) (m 4 v2)) v3) (m 3 v12)) h0) (m 3 v5))
def es:=L z0 (s (a (m (-4) v3) v10) v4)
def cH:=L (a (a (a (s (a (s (a (a (s (s (m 22 v5) (m 9 v7)) (m 10 v8)) (m 9 v1)) (m 14 v2)) (m 12 v3)) gL) (m 30 v9)) v10) h9) (m 4 v4)) (n z1)
def dv:=L z0 (a v5 (m 2 v0))
def et:=L z0 (a (s (a (n v5) (m 2 v1)) (m 4 v4)) (m 2 v6))
def cI:=L z0 (a (a (a (s (a (s (s (a (a (s (s (m 17 v5) v7) (m 20 v8)) (m 5 v1)) (m 10 v2)) (m 3 v3)) (m 3 v12)) gG) (m 8 v9)) v10) gK) (m 4 v4))
def dw:=L z0 (s (s (s (n v7) v3) gF) gK)
def ci:=L z0 (n v6)
def d8:=L z0 (s (a (s v5 (m 2 v1)) (m 4 v4)) (m 2 v6))
def eu:=L z0 (a gB v6)
def ev:=L z0 (a (a v6 (m 3 v0)) v13)
def ew:=L z0 (a (s (a (n v6) (m 2 v1)) (m 4 v5)) (m 2 v7))
def ey:=L z0 (a (a (a (s (a (s (s (a (a (s (s (m 17 v6) v8) (m 20 v9)) (m 5 v1)) (m 10 v2)) (m 3 v3)) (m 3 v14)) gG) gY) v11) gS) (m 4 v5))
def ez:=L z0 (s (s (s (n v8) v3) gD) (m 2 v4))
def eA:=L z0 (s gS v7)
def eB:=L z0 (a (s (a gN (m 4 v3)) v11) v4)
def dx:=L z0 (a (a (s (s (a (a (s (s (m 9 v5) v7) (m 10 v8)) (m 2 v1)) (m 4 v2)) v3) (m 3 v12)) h0) (m 3 v4))
def eC:=L z0 (a (s gN gK) v6)
def dy:=L z0 (s (a v3 (m 2 v0)) v2)
def eD:=L z0 (s (s gN v3) (m 2 v4))
def bk:=L (a (a (a (s (a (s (a (a (s (s (m 22 v7) (m 9 v9)) h3) (m 9 v2)) h7) h8) gL) (m 30 v11)) v12) gI) (m 4 v6)) (n z1)
def dz:=L z0 (a (a (s (s (a (a (s (s (m 9 v7) v9) h3) (m 2 v2)) (m 4 v3)) v4) (m 3 v14)) h0) (m 3 v6))
def dA:=L z0 (a (a (a (s (a (s gO (m 3 v14)) gG) gX) v12) gD) (m 4 v6))
def M:=L z0 (s (m 2 v3) v4)
def dB:=L z0 (a v7 gJ)
def eE:=L z0 (a v7 (m 2 v0))
def cJ:=L (a (a (a (s (a (s (a (a hb (m 9 v2)) h7) h8) gL) (m 30 v10)) v11) gM) (m 4 v5)) (n z1)
def cj:=L z0 (a (m (-2) v3) v4)
def b9:=L z0 (s (a (n v8) (m 2 v9)) v4)
def ck:=L z0 (a (s (a (n v6) (m 2 v2)) (m 4 v5)) (m 2 v7))
def eF:=L z0 (a (s (a (s (a (s (s (m 7 v6) (m 2 v8)) (m 5 v9)) (m 2 v2)) gD) ha) gY) v12)
def dC:=L z0 (s gB v7)
def eG:=L z0 (a v6 gD)
def eH:=L z0 (s v3 v4)
def eI:=L z0 (s v0 v4)
def dD:=L z0 (a (s (a (n v2) (m 2 v0)) (m 4 v1)) (m 2 v3))
def cK:=L z0 (s gB v3)
def eJ:=L z0 (a v2 (m 2 v4))
def eK:=L z0 (s (a v5 (m 2 v0)) v3)
def eL:=L z0 (a (s (a z1 (m 4 v8)) v1) v9)
def dE:=L z0 (a (s (a (n v5) (m 2 v2)) (m 4 v4)) (m 2 v6))
def eM:=L z0 (s (a gE (m 2 v3)) v9)
def eN:=L z0 (a (s (s v5 (m 2 v2)) (m 4 v8)) (m 4 v4))
def eO:=L z0 (a (n z1) v7)
def eP:=L z0 (s (s gB (m 2 v7)) v6)
def eQ:=L z0 (s (n v5) (m 2 v7))
def eR:=L z0 (a (s (a z1 (m 4 v14)) v1) v15)
def A:=L z0 (a (s (a (n v8) (m 2 v2)) (m 4 v7)) (m 2 v9))
def eS:=L z0 (a (s (a (s h4 (m 2 v16)) ha) (m 8 v12)) v14)
def dF:=L z0 (s (a gE (m 2 v5)) v15)
def eT:=L z0 (s (a (s (a v8 v10) v4) (m 4 v7)) (m 2 v6))
def dG:=L z0 (a v8 (m 2 v16))
def eU:=L z0 (a (n z1) v12)
def eV:=L z0 (s (s gB gS) v9)
def eW:=L z0 (s (n v8) gS)
def dH:=L z0 (a (s (a z1 (m 4 v7)) v1) v8)
def eX:=L z0 (s (a (s (m 4 v0) v1) (m 4 v2)) v8)
def eY:=L z0 (s (s (n v4) v6) v7)
def eZ:=L z0 (s (n v3) (m 2 v5))
def f0:=L z0 (s v0 v8)
def dI:=L z0 (s (s gB (m 2 v4)) v7)
def f1:=L z0 (a (a gB v6) (m 2 v8))
def bO:=L z0 (a (s (a z1 gM) v1) v13)
def cL:=L z0 (s gE v13)
def bs:=L z0 (a (s (n z1) v3) v4)
def dJ:=L z0 (s (s gB gF) v7)
def f2:=L z0 (a (a gB v6) gF)
def cl:=L z0 (a (s (a z1 gI) v1) v14)
def cs:=L z0 (s (a (s v7 (m 2 v2)) (m 4 v6)) (m 2 v8))
def cM:=L z0 (s gH v14)
def cb:=L z0 (s (s (n v10) v12) v13)
def cN:=L z0 (a (m 2 v4) v8)
def dK:=L z0 (a (a gB v7) gK)
def cO:=L z0 (a (s (a h2 gJ) (m 2 v6)) v5)
def d9:=L z0 (s (s (n v11) v13) v14)
def f3:=L z0 (a (m 2 v4) v9)
def f4:=L z0 (a (a gB v8) gS)
def cP:=L z0 (s gz v14)
def dL:=L z0 (s (s gB gK) v8)
def bB:=L z0 (s (m 2 v2) v3)
def dM:=L z0 (a gB v1)
def bQ:=L z0 (a (s (n z1) v2) v3)
def dN:=L z0 (a gF v7)
def f5:=L z0 (a z1 v0)
def f6:=L z0 (s gB v0)
def f7:=L z0 (a (m 2 v4) v7)
def f8:=L z0 (a (s (a (a (s v1 v3) v0) gD) (m 2 v5)) v4)
def f9:=L z0 (a (m 2 v3) v8)
def fa:=L z0 (s (s (n v0) v1) v2)
def fb:=L z0 (s (a (m (-8) v10) v13) v14)
def fc:=L z0 (a (s (a gR gY) v13) v14)
def fd:=L z0 (a (s gR v13) v14)
def fe:=L z0 (s (s z1 v0) v2)
def ff:=L z0 (a (a v3 (m 3 v0)) v5)
def fg:=L z0 (a (s (s v3 (m 2 v1)) (m 4 v4)) (m 4 v2))
def fh:=L z0 (s v4 v5)
def fi:=L z0 (s (a h5 (m 2 v4)) v14)
def da:=L z0 (n v4)
def cm:=L z0 (a (s (a (n v7) (m 2 v1)) (m 4 v6)) (m 2 v8))
def dO:=L z0 (s (a h5 (m 2 v4)) v15)
def fj:=L z0 (s gD v8)
def fk:=L z0 (a (s (s v2 (m 2 v0)) (m 4 v4)) (m 4 v1))
def fl:=L z0 (a (s gN gD) v8)
def fm:=L z0 (s (a (s (m 4 v0) v1) (m 4 v3)) v8)
def db:=L z0 (n v3)
def fo:=L z0 (a (s (s v5 (m 2 v2)) (m 4 v7)) (m 4 v4))
def fp:=L z0 (s gB v6)
def bm:=L z0 (s (a (m 2 v4) (m 4 v6)) (m 3 v5))
def cQ:=L z0 (a (a gQ gJ) (m 2 v6))
def W:=L z0 (s gB v9)
def bC:=L z0 (s (s (a (a gA (m 4 v14)) (m 8 v6)) (m 2 v1)) v5)
def bR:=L z0 (s (a (s h6 gD) (m 2 v6)) v5)
def cR:=L z0 (a (a gQ gD) (m 2 v6))
def bD:=L z0 (s (a (s h6 gJ) (m 2 v6)) v5)
def cS:=L z0 (a (s v9 gF) v3)
def cu:=L z0 (a (n v9) (m 2 v0))
def cv:=L z0 (s (a (s (a v7 v9) v3) (m 4 v6)) (m 2 v5))
def dP:=L z0 (a (s (a (s (n v9) v3) (m 2 v0)) (m 2 v5)) (m 2 v4))
def dQ:=L z0 (s (a (s (a v8 v9) v4) (m 4 v7)) (m 2 v6))
def dR:=L z0 (a (s v9 gF) v4)
def fq:=L z0 (a (s (a (s gZ (m 2 v15)) ha) gY) v12)
def fr:=L z0 (s (a v7 v15) v4)
def dS:=L z0 (s (a (s (a v7 v8) v3) (m 4 v6)) (m 2 v5))
def dc:=L z0 (a (s (a (s h4 (m 2 v17)) ha) (m 8 v12)) v14)
def cT:=L z0 (a (s v10 gK) v4)
def bT:=L z0 (a (s (a (s (n v10) v4) (m 2 v0)) (m 2 v6)) (m 2 v5))
def bn:=L z0 (s (a v8 v17) v5)
def bE:=L z0 (s (a gR v14) v15)
def fs:=L z0 (s z1 v15)
def ft:=L z0 (a (a (a (s (a (s (a (a (s (m 17 v8) (m 22 v10)) (m 5 v2)) (m 6 v3)) (m 5 v15)) (m 58 v0)) gX) v12) gD) (m 5 v7))
def fu:=L z0 (s (a v8 v15) v5)
def bF:=L z0 (s z1 v16)
def fv:=L z0 (a (a v8 (m 3 v0)) v15)
def fw:=L z0 (a (s (a (s (a (s (s (m 7 v8) (m 2 v9)) (m 5 v10)) (m 2 v2)) (m 2 v16)) ha) gX) v13)
def cU:=L z0 (s gz v15)
def bt:=L (a (a (a (s (a (s (a (a hd (m 9 v2)) h7) h8) gL) (m 30 v10)) v11) gM) (m 4 v6)) (n z1)
def cV:=L z0 (a (a gW gM) v5)
def cn:=L z0 (a gB v2)
def fx:=L z0 (a (s (a z1 (m 4 v6)) v1) v7)
def fy:=L z0 (s (a gE (m 2 v3)) v7)
def fz:=L z0 (a (s (s v5 (m 2 v2)) (m 4 v6)) (m 4 v4))
def fA:=L z0 (s gB v5)
def fB:=L z0 (s (a gE (m 2 v5)) v13)
def cW:=L z0 (n v5)
def cw:=L z0 (a (s (a z1 gI) v1) v15)
def fC:=L z0 (s (a (a (n z1) v3) (m 2 v0)) v2)
def cx:=L z0 (s (a (a (n z1) v7) (m 2 v0)) v5)
def dd:=L z0 (a (n v8) v4)
def dT:=L z0 (s gH v13)
def fD:=L z0 (s gz v13)
def fE:=L z0 (a (s (s v7 (m 2 v2)) gM) (m 4 v6))
def dU:=L z0 (a (s (a z1 gM) v1) v14)
def dV:=L z0 (s gE v14)
def fF:=L z0 (a (n v10) v4)
def fG:=L z0 (a (n v9) v4)
def fH:=L z0 (a (n v4) (m 2 v0))
def fI:=L z0 (s (a gB v4) v3)
def dW:=L z0 (s gE v15)
def bU:=L z0 (s z1 v17)
def cX:=L z0 (s (a (s (a (k 2) v2) v0) v1) v5)
def dX:=L z0 (a (n v14) v15)
def bG:=L z0 (a (s (a (s gN v2) v0) v1) v5)
def dY:=L (a (a (a (s (a (s (a (a hc (m 9 v2)) h7) h8) gL) (m 30 v9)) v10) h9) (m 4 v5)) (n z1)
def dZ:=L z0 (a (s (a z1 h9) v1) v12)
def e0:=L z0 (s (a (n v7) (m 2 v8)) v4)
def e1:=L z0 (s gE v12)
def fJ:=L z0 (a (a (a (s (a (s gO h1) gG) gX) v12) gD) (m 4 v6))
def fK:=L z0 (a (s (s v7 (m 2 v2)) gI) (m 4 v6))
def e2:=L z0 (a (a (a (s (a (s (s (a (a (s (s (m 17 v8) v10) (m 20 v11)) (m 5 v2)) (m 10 v3)) (m 3 v4)) h1) gG) (m 8 v12)) v13) gJ) (m 4 v7))
def fL:=L z0 (s gE v16)
def fM:=L z0 (s gz v16)
def fN:=L z0 (s (a (n z1) v0) v11)
def fO:=L z0 (a (a (s (s (a (a (s (s (m 9 v8) v10) (m 10 v11)) (m 2 v2)) (m 4 v3)) v4) h1) h0) (m 3 v7))
def fP:=L z0 (a v8 (m 2 v15))
def fQ:=L z0 (s (a (n z1) v0) v12)
def fR:=L z0 (s (a (s v2 v0) v1) v5)
def e3:=L z0 (a (a (s (s (a (a (s (s (m 9 v7) v8) (m 10 v9)) (m 2 v2)) (m 4 v3)) v4) h1) h0) (m 3 v6))
def e4:=L z0 (a (a (a (s (a (s (s (a (a (s (s (m 17 v7) v8) (m 20 v9)) (m 5 v2)) (m 10 v3)) (m 3 v4)) h1) gG) gY) v11) gS) (m 4 v6))
def fS:=L z0 (s (a (s (a (k 6) v2) v0) v1) v5)
def e5:=L z0 (a (a (s (s (a (a (s (s (m 9 v8) v9) h3) (m 2 v2)) (m 4 v3)) v4) h1) h0) (m 3 v7))
def de:=L z0 (a (s (a (s gR v2) v0) v1) v5)
def e6:=L z0 (a (m (-9) v13) v14)
def fT:=L z0 (s (m 2 v1) (m 2 v0))
def e7:=L z0 (a (a (a (s (a (s gC (m 3 v16)) gG) gX) v12) gD) (m 4 v7))
def fU:=L z0 (s (a (s gR (m 8 v0)) v13) v14)
def e8:=L z0 (a (s gR gS) (m 2 v6))
def fV:=L z0 (a (s (a h2 (m 2 v8)) (m 2 v6)) v5)
def fW:=L z0 (s (s (a (a gA (m 4 v8)) (m 8 v6)) (m 2 v1)) v5)
def fX:=L z0 (s (s (s gN v7) (m 2 v9)) (m 4 v8))
def fY:=L z0 (a (a v8 (m 2 v16)) gI)
def fZ:=L z0 (a (s (a h2 gF) (m 2 v6)) v5)
def g0:=L z0 (s (s (a (a gA (m 4 v10)) (m 8 v6)) (m 2 v1)) v5)
def g1:=L z0 (a (n z1) v3)
def g2:=L z0 (s (m (-2) v10) v9)
def g3:=L z0 (a (n z1) v2)
def g4:=L z0 (a (s (m 8 v0) v13) v14)
def g5:=L z0 (a (a gN gK) v6)
def g6:=L z0 (s (a gR (m 9 v12)) v13)
def g7:=L z0 (a (s (a (s gB v2) v0) v1) v3)
def g8:=L z0 (s v2 v3)
def df:=L z0 (s v2 v17)
def g9:=L z0 (s (a (s h6 (m 2 v7)) (m 2 v6)) v5)
def ga:=L z0 (a (a gQ (m 2 v7)) (m 2 v6))
def gb:=L z0 (s (a (s (a (k 4) v2) v0) v1) v5)
def dg:=L z0 (a (s (a (s (n (k 6)) v2) v0) v1) v5)
def gc:=L z0 (s (s (a (m (-4) v11) gJ) (m 4 v15)) v9)
def gd:=L z0 (a (a (s (a gN h9) gJ) (m 4 v15)) v9)
def e9:=L z0 (a (n v2) v17)
def gf:=L z0 (s (s (m (-4) v12) gJ) v9)
def gg:=L z0 (a (n v3) v12)
def gh:=L z0 (a (a (a gN gM) gJ) v9)
def gi:=L z0 (s (m (-2) v14) v9)
def gj:=L z0 (s (a (n z1) v3) v12)
def gk:=L z0 (s (a gB v2) v16)
def gl:=L z0 (a (a gN gJ) v9)
@[reducible] def c0:List FQ.C:=[p [b6,e] [1,1],p [f5,f6] [1,1],p [e,b6] [1,1]]
@[reducible] def c1:List FQ.C:=[p [b1,b6,gp] [1,1,1],p [eh,ee,b1] [1,2,1],p [b,cY,e] [1,1,1],p [cY,e,b] [1,1,1],p [e,cY,fT] [2,2,1]]
@[reducible] def c2:List FQ.C:=[p [b1,gs,dl,ee] [1,1,4,2],p [b1,o,fa,e] [1,1,1,1]]
@[reducible] def c3:List FQ.C:=[p [b,d,o,fC,cK] [2,2,1,1,1],p [b,g7,g8] [1,1,1]]
@[reducible] def c4:List FQ.C:=[p [b,o,bl,cz,cY,cc] [2,1,1,1,2,3],p [bX,cC,b3,cr,gw,co] [1,1,1,1,1,2],p [b,d,bX,o,dy,eD] [2,2,2,1,1,1],p [b1,eI,dD,b6,cK,eJ] [4,2,1,4,2,1],p [dD,bX,fk,cK] [1,4,1,2],p [b,d,fH,ce,fI,o] [2,2,1,1,1,2]]
@[reducible] def c5:List FQ.C:=[p [o,fe,ff,dM,fg,cK,fh] [8,12,4,2,1,5,4]]
@[reducible] def c6:List FQ.C:=[p [b,d,J,bl,ck,M,i,dI] [2,2,4,2,1,2,1,2],p [b,cC,fx,fy,db,cn,fz,fA,e] [1,4,1,1,2,1,1,1,2],p [b,cj,g9,ci,ga,e,bG] [1,1,1,4,1,1,1]]
@[reducible] def c7:List FQ.C:=[p [b,d,i,g,bl,J,br,ca,bg,cc] [4,4,4,2,2,1,1,1,2,4],p [b,d,dy,i,dH,eX,eY,bo,ea,eZ] [12,10,4,4,1,1,4,8,4,4],p [f0,b,d,J,bl,ck,M,dI,f1] [2,4,4,4,2,1,2,2,1],p [b,d,dH,dE,fm,db,fo,fp] [4,2,1,1,1,4,1,2]]
@[reducible] def c8:List FQ.C:=[p [b,d,cC,eK,eL,dE,eM,eN,eO,eP,eQ] [10,8,4,4,2,1,2,2,14,2,5],p [b,d,d0,br,fV,bJ,fW,q,dl,fX] [12,10,6,3,4,6,1,8,6,3]]
@[reducible] def c9:List FQ.C:=[p [b,d,c,bf,A,fZ,bJ,g0,dl,g1,g2] [12,10,12,3,3,4,6,1,12,8,6]]
@[reducible] def c10:List FQ.C:=[p [cF,bw,J,b3,b1,cg,cf,d1,ec,d3,i,e,o] [1,30,4,3,7,1,9,1,1,28,21,35,8]]
@[reducible] def c11:List FQ.C:=[p [bz,N,bA,b1,cr,bP,B,b5,bh,ct,bS,c,co,cy] [1,30,80,103,54,1,1,9,1,61,21,42,165,28],p [bz,bA,cr,bP,B,b5,bh,ct,bS,cp,bd,c,co,cA] [4,84,40,63,240,36,63,68,25,120,236,50,132,124],p [bz,N,bA,b3,cr,B,b5,bh,bS,ec,bd,c,co,cA] [3,90,76,38,17,167,27,44,22,44,164,44,22,80],p [cF,bw,b3,f,bP,cf,d1,ef,d2,dm,d3,b6,dn] [5,108,7,16,10,40,7,3,1,5,10,130,24],p [cF,bw,bA,b3,f,bP,cg,cf,d1,d2,dm,dp,b6,dn] [64,1362,12,80,212,104,95,509,104,11,67,98,1652,196],p [cF,bw,b3,bX,b1,f,cf,ep,d2,er,b6,o,B,es] [15,432,3,15,68,69,115,15,9,20,497,70,60,15],p [cH,bw,bX,b3,f,be,cg,dv,et,cI,dw,b6,B,ci] [6,116,20,2,24,100,90,3,7,8,46,156,100,14],p [cH,bw,b3,b1,f,cg,dv,d8,cI,dw,b6,o,B,eu] [2,52,4,15,3,35,26,1,1,17,22,10,40,2],p [cH,bw,cC,b3,b1,f,cf,d8,dx,cI,b6,B,eC] [2,44,7,2,8,9,15,1,1,2,42,8,2],p [bz,N,bA,bP,B,b5,bh,bS,bB,dM,bd,e,bQ,dN] [1,86,52,8,29,9,8,14,11,21,28,3,8,28],p [bz,N,bA,bP,B,b5,bh,bS,bB,bd,i,e,bQ,dN] [2,88,20,16,58,18,16,7,22,56,21,6,16,14],p [bt,N,b,d,i,g,J,br,B,b9,cV,cn,q,cy] [1,30,7,7,4,3,21,22,1,9,1,7,8,28],p [dY,bw,b,J,g,o,cg,dZ,e0,e1,d3,i,e,q] [1,30,1,4,3,8,1,1,9,1,28,22,37,8],p [dY,bw,b,J,g,o,cg,dZ,e0,e1,dp,i,e,q] [1,30,8,4,3,1,29,8,9,8,28,22,23,8],p [bK,N,b0,b1,cZ,B,b5,bh,cy,bo,ce,dS,e,o] [1,30,84,7,1,1,31,1,72,40,39,22,121,92],p [bz,N,bA,b3,b1,bP,B,b5,bh,bS,cy,c,e,o] [1,30,80,3,49,1,1,9,1,21,28,42,115,8],p [bz,N,bA,b3,b1,bP,B,b5,bh,bS,bd,c,e,o] [1,30,52,3,21,8,29,9,8,14,28,28,59,8],p [cH,cC,b3,b1,f,cf,d8,dx,cI,cy,e,g5] [2,7,2,8,9,15,1,1,2,44,2,2]]
@[reducible] def c12:List FQ.C:=[p [bK,N,b1,t,bi,b5,el,em,en,d5,dt,b6,o] [22,432,32,80,38,145,2,6,22,19,19,504,38],p [bk,h,b,d,i,br,f,j,b8,eE,ca,M,bg,bX,cp] [2,60,28,28,36,2,2,18,2,49,7,14,14,8,56],p [cJ,b,d,J,cj,bl,B,b9,ck,eF,dC,eG,cq,cA,eH] [1,46,46,44,16,19,1,1,10,4,20,4,2,8,84],p [cJ,N,b,d,J,B,bO,b9,ck,cL,M,bd,bs,dJ,f2] [2,146,56,40,12,58,16,18,1,16,22,56,16,2,45],p [cJ,N,b,J,B,bO,b9,ck,cL,M,bd,i,e,f7,dJ] [2,48,16,12,58,16,18,1,16,14,56,45,58,4,6],p [ba,h,b0,J,bi,f,bu,bV,f8,bB,cb,c,e,f9,dL] [2,48,20,64,32,58,18,7,32,14,56,5,14,20,6],p [ba,h,b0,J,bi,f,bH,cm,cS,cu,bB,cv,bg,e,bQ] [2,60,160,98,2,2,2,7,10,77,43,49,14,76,58],p [ba,h,b0,J,f,bH,cm,cS,dP,bB,da,cv,bg,e,bQ] [2,60,168,260,2,2,7,10,79,124,160,51,14,84,220],p [bt,N,b,i,g,B,bO,b9,fB,cW,bd,c,e,q,cA] [1,30,9,4,3,33,9,9,9,18,32,22,21,8,4],p [bt,N,b,i,g,B,bO,b9,cV,cL,cx,bd,c,dd,e] [1,30,5,4,7,25,5,7,2,5,2,24,20,2,21],p [bt,N,b,d,i,g,B,bO,b9,cV,dT,cx,bd,c,dd] [2,60,18,8,8,14,50,5,14,9,5,29,48,15,4],p [bt,N,b,i,g,B,bO,b9,fD,cx,bd,fE,c,dd,e] [2,60,10,4,4,30,10,4,10,20,28,1,23,14,28],p [cJ,N,b,J,g,B,bO,b9,ck,cL,bd,dC,i,e,q] [2,60,16,12,6,58,16,18,1,16,56,2,45,46,16],p [bt,N,b,d,i,g,B,bO,b9,cV,dT,ds,cx,bd,c] [2,60,10,4,8,14,42,3,10,9,3,8,21,40,23],p [ba,h,b0,bi,f,bH,cm,cS,cu,bo,ce,cv,bg,e,o] [2,60,160,2,2,2,7,10,77,98,15,49,14,76,58],p [ba,h,b0,f,bH,cm,cS,dP,bo,ce,da,cv,bg,e,o] [2,60,168,2,2,7,10,79,260,96,160,51,14,84,220],p [ba,h,b0,bX,f,bu,ed,cm,bo,ce,cE,cp,cv,bg,o] [6,180,20,109,6,86,12,21,64,46,121,232,32,42,176],p [l,h,b,d,c,g,f,b8,dR,bx,I,x,cD,q] [1,30,35,35,4,3,1,1,5,14,28,22,7,8]]
@[reducible] def c13:List FQ.C:=[p [ba,b0,b3,cr,bi,f,bu,bH,bV,bo,bb,bv,dh,be,co,cq] [6,92,136,94,103,6,54,103,29,388,180,388,388,58,164,220],p [bz,bA,b1,B,bW,b5,ct,bS,di,ea,cp,gm,cB,c,co,cA] [3,252,13,3,146,27,21,66,146,572,90,572,12,132,9,488],p [l,b,d,c,g,o,b7,bf,f,bp,j,b8,bb,z,go] [3,5,5,12,21,11,6,2,63,64,27,8,90,84,10],p [bK,N,b3,J,bL,bi,cG,b5,bh,dq,d4,bZ,eg,b6,dr] [10,216,14,20,32,17,3,80,17,2,10,20,17,263,31],p [bK,N,b3,J,b1,bL,bi,cG,b5,bh,d4,ds,bZ,cB,b6] [3,66,6,12,10,9,1,14,21,1,3,3,12,2,79],p [bK,N,bL,bi,cG,b5,dq,d4,d5,ei,dt,cB,b6,o,dr] [44,948,142,23,47,320,10,44,32,41,32,47,1209,52,187],p [l,h,b,g,o,bL,bf,j,eo,du,d7,ch,b6,q] [30,642,10,18,63,99,15,240,9,30,20,5,752,10],p [bz,N,J,b3,bX,b1,bL,ev,b5,ew,ey,ez,b6,f,eA,eB] [7,146,4,9,19,19,24,20,45,2,8,10,171,4,4,1],p [bk,b,d,i,bL,br,j,b8,ca,dz,dA,M,bg,dB,bb] [2,9,9,5,5,1,15,1,2,1,2,2,4,2,44],p [bk,h,b,d,br,f,cl,j,cs,cM,bN,M,cb,cN,dK] [2,126,48,38,9,58,5,18,2,5,11,14,56,4,33],p [r,y,b,d,bI,i,bf,t,D,cd,cO,M,d9,f3,bs,f4] [2,70,8,8,20,64,32,58,18,7,32,26,56,14,24,5],p [bk,h,b,b0,cj,br,f,cl,j,cs,cP,cb,e,cN,dL,dK] [2,58,16,20,2,32,58,16,18,7,16,56,20,20,6,5],p [bk,h,b,br,f,cl,j,cs,cM,bN,M,cb,c,e,cN] [2,60,10,9,58,5,18,2,5,11,14,56,33,28,4],p [bk,h,b,b0,br,f,cl,j,cs,cP,bN,M,cb,c,e,cN] [2,60,10,20,14,58,10,18,7,10,6,4,56,23,48,14],p [bk,h,b,d,i,J,f,eb,j,ca,M,bv,bg,cq,fb,bs] [2,60,81,81,44,45,2,53,18,9,22,45,18,53,8,16],p [l,h,b,d,c,i,bl,bf,f,bp,j,b8,M,z,fc,fd] [16,480,552,552,64,552,32,88,16,264,144,88,144,552,13,275],p [bK,N,i,J,B,bW,b5,bh,fi,bB,da,bZ,c,e,bQ] [1,30,4,28,1,7,9,1,7,11,15,28,22,16,8],p [l,h,b,d,bI,i,f,j,b8,bx,M,x,z,dQ,dh,bs] [6,180,164,164,4,196,6,12,27,49,80,125,84,7,84,76],p [l,h,b,d,c,i,b7,f,bp,dR,bx,M,x,cD,bj,bs] [1,30,37,37,4,24,1,1,4,5,14,9,18,9,4,4],p [bt,N,b,i,g,B,dU,bW,b9,dV,bo,cn,bZ,c,e,q] [1,30,1,4,3,1,1,7,9,8,28,1,28,22,16,8],p [l,h,b,d,c,g,bL,f,b8,du,bx,I,x,cn,cb,q] [19,562,571,571,72,55,3,188,61,1,170,340,401,44,170,146],p [bt,N,b,i,g,o,B,dU,bW,b9,dV,bo,bZ,c,e,q] [1,30,1,4,3,1,1,1,7,9,8,28,28,22,16,8],p [bk,h,b,i,f,cl,j,ca,cP,cu,cx,cb,bg,c,e,q] [10,300,38,68,122,38,6,7,38,84,76,112,14,151,32,64],p [r,y,b,d,c,g,t,bc,A,bT,I,x,d9,W,be,q] [2,60,58,58,16,6,22,7,2,18,36,43,20,4,3,16],p [bK,N,i,b3,B,bW,b5,bh,di,bo,cE,bZ,c,e,o] [1,30,4,3,1,7,9,1,7,28,1,28,21,14,8],p [r,y,b,d,c,g,t,bc,A,cT,bT,I,x,d9,W,q] [4,120,140,140,44,12,32,11,7,6,42,84,95,28,14,32],p [r,y,b,d,c,g,b7,t,bc,A,cT,bT,I,x,W,cX] [1,30,36,39,12,7,2,1,1,2,5,14,20,24,4,3],p [bk,b,d,i,g,bL,J,j,ca,dz,dA,bN,bg,dB,fN] [2,51,51,5,2,3,1,15,2,1,2,1,4,3,44],p [ba,h,b0,b3,J,b1,bi,f,bu,bH,bV,bv,dh,be,e,o] [1,30,52,3,28,21,8,1,9,8,14,28,28,28,59,8],p [l,b,d,c,g,o,bf,f,bp,j,b8,z,bb,q,g4,e8] [3,225,225,12,9,7,10,87,56,27,10,84,90,24,28,42]]
@[reducible] def c14:List FQ.C:=[p [l,b,d,c,o,b7,bp,w,j,b8,cz,b4,bb,z,bj,gn,cc] [12,146,127,48,86,87,264,19,108,11,84,19,360,336,4,12,210],p [l,b,c,g,o,b7,bf,bp,w,j,b4,bb,z,gq,cc,gr] [1,7,4,7,9,10,18,4,7,9,7,30,28,11,16,2],p [ba,h,b0,b3,b1,cZ,f,w,bu,ed,bV,gx,bo,bv,be,cq] [3,90,252,21,32,6,3,121,27,6,66,121,460,484,132,400],p [l,b,c,bI,o,b7,f,w,j,b8,cz,b4,x,z,bb,cc] [1,7,9,5,7,7,1,7,9,1,7,7,22,28,30,17],p [ba,h,i,b0,f,w,bu,bH,ct,bV,dk,bo,ce,cE,bv,be,cq] [6,180,118,206,6,49,54,6,122,28,49,196,129,104,196,56,28],p [l,h,b,g,bM,bf,bp,j,ej,d6,bx,bN,ch,bj,b6,ek] [20,432,10,18,64,6,34,140,4,20,20,29,5,34,584,130],p [ba,h,i,b0,J,f,w,bu,cm,dO,bB,cE,bv,c,fj,bQ] [1,30,18,10,28,1,7,9,1,7,11,14,28,9,2,8],p [ba,h,i,b0,J,bi,f,w,bu,bH,bV,dO,bB,bv,fl,bQ] [2,60,36,56,56,37,2,14,18,9,7,14,22,56,14,16],p [l,h,b,d,c,b7,f,w,j,b4,bR,M,x,z,cR,bs] [1,30,28,21,4,1,1,7,9,7,5,4,22,28,7,8],p [bK,N,b0,J,B,bW,b5,fq,di,d5,bB,bZ,fr,dS,cB,e,bQ] [11,170,204,376,11,59,101,20,59,20,205,212,40,62,24,96,256],p [l,h,b,d,c,cj,fs,f,bp,j,ft,bx,bR,ci,cR,fu,bj] [2,52,31,31,3,7,6,1,16,1,1,17,23,48,18,11,16],p [l,h,b,c,g,f,cw,w,j,dF,I,cW,z,be,e,q,cq] [1,30,1,4,3,1,1,8,9,9,32,18,32,22,13,8,4],p [l,h,b,c,g,f,cw,w,j,cU,cu,I,x,z,be,fG,e] [2,60,2,8,5,2,2,7,4,9,2,28,18,28,26,12,22],p [l,h,b,d,c,g,J,f,w,b8,dW,bx,I,x,cn,z,q] [2,60,65,65,8,6,6,2,5,2,5,18,56,44,9,20,16],p [l,h,b,d,c,g,f,w,b8,b4,bx,I,x,z,cD,q] [2,60,70,65,8,6,2,5,2,5,18,56,44,20,14,16],p [r,y,b,d,c,g,i,b7,t,D,bc,A,x,U,dX,W,bG] [1,30,64,39,40,7,20,2,1,9,8,9,31,28,28,18,25],p [l,h,b,d,c,bl,f,cw,w,j,cU,bx,I,bJ,x,z,q] [1,30,28,27,4,1,1,1,4,3,5,6,28,9,22,16,24],p [bk,h,b,b0,bM,f,cl,ca,fJ,cP,cu,bJ,cW,fK,bg,e,q] [4,104,67,208,6,2,67,10,2,67,34,159,134,64,20,133,220],p [r,y,b,d,c,g,bM,t,bc,A,e2,bT,I,cW,W,be,q] [4,104,14,14,48,8,6,2,3,10,2,34,68,71,20,64,20],p [l,h,b,d,c,g,f,w,j,b8,b4,I,x,z,cD,q] [1,30,35,28,4,3,1,7,9,1,7,28,22,28,7,8],p [r,y,b,d,c,g,b7,t,D,bc,A,I,x,U,dX,W,bG] [1,30,64,39,40,7,2,1,9,8,9,20,31,28,28,18,25],p [l,h,b,d,c,bl,f,cw,w,j,cU,I,x,z,be,q] [1,30,16,15,4,7,1,1,7,9,8,28,16,28,6,12],p [r,b,d,c,bM,bf,D,A,fO,e2,cO,I,W,fP,q,fQ] [2,55,55,5,7,2,15,2,1,2,2,4,4,1,4,44],p [bk,h,b,b0,g,J,o,f,cw,w,j,cs,dW,bv,be,e,q] [1,30,1,84,3,28,45,1,1,7,9,22,8,28,44,100,8],p [bt,d,i,b0,g,o,bM,cG,bW,b9,e3,e4,cM,cp,cB,fS] [8,9,20,32,8,12,36,4,3,60,4,8,3,176,16,12],p [l,b,d,bI,cj,bM,b7,bf,j,e5,d6,ci,cR,bb,bj,de,e6] [6,22,12,9,8,27,7,3,45,3,6,56,14,132,2,10,2],p [l,b,d,bI,cj,bM,bf,j,e5,d6,ci,ch,bb,bj,de,e6] [2,26,4,3,12,9,1,15,1,2,56,7,44,3,8,3],p [l,b,c,g,f,bp,w,j,b4,bR,z,ch,bb,e,q,g3] [6,41,24,6,6,132,9,54,9,20,168,16,180,11,8,42],p [bt,b,d,b0,g,o,bM,br,bW,b9,e3,e4,cM,cp,de,g6] [18,45,39,27,18,59,81,9,1,135,9,18,1,396,5,4],p [ba,h,b0,b1,cZ,bi,f,w,bu,bH,bV,dk,bv,be,e,q] [1,30,52,21,7,8,1,7,9,1,14,7,28,28,59,4]]
@[reducible] def c15:List FQ.C:=[p [ba,b0,b1,dj,cZ,bi,eb,w,bu,ct,bV,gu,gv,dk,bb,bv,bj,be] [78,208,214,270,81,79,160,80,612,52,43,12,78,80,1716,324,156,86],p [r,y,b,bI,t,V,D,bc,cz,cd,b2,I,bJ,U,cD,d0,cc,gy] [2,60,25,168,2,25,18,2,167,44,25,100,153,100,102,88,159,44],p [l,h,b,c,g,bl,bY,b7,f,w,j,b8,cz,b4,z,bq,cc] [1,30,7,4,21,15,22,7,1,7,9,1,1,7,28,22,41],p [r,b,d,i,bl,bf,t,eR,D,A,eS,dF,M,eT,dG,eU,eV,eW] [29,532,529,124,16,6,29,3,115,33,104,3,219,62,104,552,66,229],p [r,y,b,d,c,i,t,V,D,A,b2,bm,M,x,U,cQ,W,bs] [6,180,228,186,84,116,6,42,54,15,42,7,52,147,168,12,30,44],p [r,y,b,d,c,i,t,V,D,A,b2,bm,M,x,U,bC,W,bs] [2,60,84,66,36,36,2,14,18,7,14,1,16,51,56,2,14,12],p [r,y,b,d,c,i,t,V,D,A,b2,bD,M,x,U,bC,W,bs] [2,60,84,64,36,28,2,14,18,7,14,2,14,51,56,3,14,12],p [r,y,b,c,i,bF,t,fv,A,cT,bT,bD,M,bC,bq,bE,W,e] [8,240,30,180,40,177,8,36,37,40,112,32,26,15,177,36,74,12],p [l,h,b,d,c,i,f,w,j,fw,cU,M,z,bq,dQ,bj,dG,bs] [20,208,86,86,52,147,20,41,89,49,41,177,133,82,7,31,8,156],p [r,y,b,d,c,g,t,V,D,bc,A,b2,I,x,cn,U,W,fF] [1,30,37,31,16,7,1,6,7,1,3,6,24,25,1,24,6,2],p [r,y,b,d,c,g,t,V,bc,A,b2,bT,bm,I,x,U,W,bG] [2,60,104,89,56,14,2,5,2,12,5,18,4,40,56,20,24,10],p [r,y,b,d,c,g,t,V,D,A,b2,bD,I,x,U,bC,bE,W] [8,240,372,277,180,26,8,65,72,37,65,32,40,213,224,15,36,74],p [r,y,b,d,c,g,t,V,D,A,b2,bm,I,x,U,bE,W,bG] [1,30,48,39,24,7,1,8,9,5,8,2,20,27,28,4,10,1],p [r,y,b,d,c,g,t,V,D,A,b2,bD,x,U,bC,bE,W,bG] [2,60,108,73,60,4,2,15,18,13,15,8,57,56,5,4,26,10],p [r,y,b,d,c,g,i,t,V,D,A,fL,x,U,bE,W,q,bG] [1,30,120,75,96,3,28,1,8,9,23,8,45,28,4,46,8,45],p [r,y,b,d,c,g,t,V,D,bc,A,b2,bm,I,x,U,W,bG] [1,30,52,40,28,7,1,7,9,1,6,7,2,20,28,28,12,5],p [r,y,b,d,c,g,bl,b7,t,V,D,A,fM,x,U,bE,W,bG] [1,30,64,42,40,2,3,7,1,8,9,9,8,31,28,4,18,22],p [r,y,d,bI,g,i,o,t,V,D,bc,cd,b2,fR,U,d0,e,q] [1,30,22,84,3,28,22,1,7,9,1,22,7,29,28,44,122,8],p [l,b,d,bI,g,o,dj,bp,w,j,b8,e7,b4,bm,z,bb,fU,e8] [204,96,89,192,168,452,756,204,7,1584,62,252,7,30,168,4104,64,24],p [l,b,c,dj,f,bp,w,j,e7,b4,bR,bJ,z,cR,bb,e,q] [8,7,16,12,4,108,7,68,4,7,28,36,136,40,208,11,64],p [l,b,c,g,o,bY,bf,f,w,j,b4,bR,z,bb,e,db,fY] [1,7,4,17,7,16,14,1,7,9,7,14,28,30,34,20,8],p [l,h,b,c,i,bF,bY,f,w,j,b4,bN,bm,M,z,bq,bj,e] [5,150,36,20,100,73,37,5,36,45,36,4,10,35,140,110,4,79],p [l,h,b,c,i,bF,bY,f,w,j,b4,d7,bm,M,z,bq,bj,e] [5,150,36,20,100,73,37,5,36,45,36,8,14,35,140,110,4,79],p [l,h,b,c,bF,bY,f,w,j,b4,bR,ci,M,z,ch,bq,bj,e] [5,150,64,20,73,37,5,36,45,36,20,12,7,140,14,110,4,107],p [l,h,d,c,g,bF,b7,f,w,j,b4,I,z,bq,bj,e,q,gb] [1,30,1,4,5,22,1,1,8,9,8,24,28,22,4,16,4,9],p [l,h,b,c,g,bF,bY,f,w,j,b4,bN,bm,I,z,bq,e,dg] [1,30,8,4,7,14,8,1,7,9,7,1,2,20,28,22,16,1],p [l,h,b,c,g,bF,bY,f,w,j,b4,bN,bR,I,z,bq,e,dg] [1,30,8,4,7,14,8,1,7,9,7,3,4,20,28,22,16,1],p [l,h,b,c,g,bF,bY,f,w,j,b4,d7,bm,I,z,bq,e,dg] [1,30,8,4,7,14,8,1,7,9,7,2,3,20,28,22,16,1],p [l,h,b,c,g,bF,f,w,j,b4,bR,z,ch,bq,e,q,gk] [3,90,37,12,3,45,3,21,27,21,10,84,8,66,64,4,21]]
@[reducible] def c16:List FQ.C:=[p [r,y,b,d,c,i,t,V,A,dc,cT,b2,bT,bm,M,x,bn,bE,W] [8,208,312,305,160,140,8,7,32,4,30,7,94,12,56,172,8,28,64],p [r,y,c,g,bU,b7,t,V,D,bc,A,b2,bT,I,U,bn,W,e,cX] [1,30,12,7,24,2,1,3,1,1,2,3,8,20,12,24,4,12,3],p [r,y,b,d,c,g,t,V,D,A,dc,b2,bD,x,U,cQ,bn,bE,W] [19,250,216,166,160,88,19,50,91,21,40,50,41,79,172,45,80,28,42],p [r,y,b,c,g,bU,b7,t,V,D,bc,A,b2,I,U,bn,W,e,cX] [1,30,4,12,7,24,2,1,7,9,1,2,7,20,28,24,4,16,3],p [r,y,d,i,bU,df,t,V,D,cd,dc,b2,M,U,bn,bE,d0,cX] [1,14,2,10,1,2,1,3,5,1,2,3,7,10,7,2,2,5],p [r,y,b,c,bU,t,V,D,A,b2,bD,bJ,U,cQ,bn,e,q,gc] [3,90,21,16,67,3,21,27,1,21,17,16,76,21,67,71,32,2],p [r,y,b,bU,t,V,D,bc,cd,b2,bD,U,cQ,bn,e,gd] [1,30,7,21,1,7,9,4,1,7,11,36,7,21,21,2],p [r,b,c,bU,t,V,D,A,b2,cO,bJ,U,bC,bn,e,q,e9,gf] [12,178,228,405,12,84,108,45,84,20,78,336,47,309,556,136,96,90],p [r,y,b,bI,g,df,t,V,D,cd,b2,bD,U,bC,bn,e,gg,gh] [3,182,31,24,21,57,3,21,27,9,21,22,84,5,57,8,20,18],p [r,b,c,bU,t,V,D,A,b2,cO,bJ,U,bC,bn,e,e9,gi,gj] [4,78,188,275,4,28,36,43,28,44,82,112,25,131,148,144,86,120],p [r,y,b,c,g,bU,df,t,V,D,cd,b2,bD,U,bC,bn,e,gl] [2,60,24,4,4,25,18,2,14,18,1,14,8,56,5,43,44,2]]
end _F401_0
private theorem _k0:FQ.allOk 1 _F401_0.c0=true:=by decide +kernel
private theorem _k1:FQ.allOk 2 _F401_0.c1=true:=by decide +kernel
private theorem _k2:FQ.allOk 3 _F401_0.c2=true:=by decide +kernel
private theorem _k3:FQ.allOk 4 _F401_0.c3=true:=by decide +kernel
private theorem _k4:FQ.allOk 5 _F401_0.c4=true:=by decide +kernel
private theorem _k5:FQ.allOk 6 _F401_0.c5=true:=by decide +kernel
private theorem _k6:FQ.allOk 8 _F401_0.c6=true:=by decide +kernel
private theorem _k7:FQ.allOk 9 _F401_0.c7=true:=by decide +kernel
private theorem _k8:FQ.allOk 10 _F401_0.c8=true:=by decide +kernel
private theorem _k9:FQ.allOk 11 _F401_0.c9=true:=by decide +kernel
private theorem _k10:FQ.allOk 12 _F401_0.c10=true:=by decide +kernel
private theorem _k11:FQ.allOk 13 _F401_0.c11=true:=by decide +kernel
private theorem _k12:FQ.allOk 14 _F401_0.c12=true:=by decide +kernel
private theorem _k13:FQ.allOk 15 _F401_0.c13=true:=by decide +kernel
private theorem _k14:FQ.allOk 16 _F401_0.c14=true:=by decide +kernel
private theorem _k15:FQ.allOk 17 _F401_0.c15=true:=by decide +kernel
private theorem _k16:FQ.allOk 18 _F401_0.c16=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
set_option maxRecDepth 9000
set_option maxHeartbeats 9393000 in
theorem companionFrame53_1 {k l s a d o Z i b t R H T g e m C W:ℤ}
  (n:0 ≤ i-b)
  (p:0 ≤ -i+e)
  (x:0≤1-e)
  (r:0≤H)
  (L:0≤1-i-H)
  (d2:0 ≤ -2*d+o)
  (w:0≤1+2*d-o)
  (P:0≤g)
  (Q:0≤a)
  (b1:0 ≤ -a-2*d+3*o+i)
  (a0:0≤Z)
  (a9:0≤1-Z)
  (b5:0≤a-Z)
  (c8:0 ≤ m)
  (a7:0≤2*o+4*g-m)
  (M:0≤k+2*i-m)
  (f3:0 ≤ s)
  (h:0≤t)
  (a8:0≤k+3*i+T)
  (V:0≤1+4*R-e+C)
  (A:0≤1+4*T+C)
  (j:0 ≤ -l+2*s-o)
  (F:0≤2*a+2*i+4*R+m)
  (f1:0≤k+2*i)
  (c3:0≤1+2*d+i)
  (f2:0≤a+i+2*R+m)
  (c9:0≤15*k-20*s+3*a+6*d+2*o-Z+50*i-2*b)
  (D:0 ≤ -k+2*a-4*H+2*W)
  (U:0≤k-2*a+4*H-2*W)
  (c0:0≤9*k-l-10*s+2*a+4*d-o-3*Z+31*i+3*H)
  (f4:0≤17*k-22*s+5*a+6*d-5*Z+58*i-8*b+t+2*R+5*H)
  (c4:0≤7*k-2*l-5*s+2*a-2*Z+24*i-8*b+R)
  (a2:0≤17*k-l-20*s+5*a+10*d-3*o-3*Z+56*i-8*b+t+2*R+4*H)
  (b0:0 ≤ -s∨0≤l-2*s+o)
  (f:0≤a+3*i-C∨0≤4*i-e+4*m-C∨0≤2*a+2*d-3*o+2*i+2*m-C)
  (a3:0≤a+3*i+2*m-C∨0≤4*i-e+4*m-C)
  (K:0 ≤ -l+2*i∨0 ≤ -l-o+2*i-2*g+2*m)
  (O:0≤2*a+2*i+4*R-m∨0≤a-o+i+2*R-2*g+m)
  (E:0≤2*o+4*g-3*m∨0≤a-o+i+2*R-2*g+m∧0 ≤ -a+o-i-2*R+2*g-m)
  (q:0 ≤ -e∨0 ≤ -g∧0≤2*d-o∨0 ≤ -1+g∧0 ≤ -1-2*d+o)
  (b2:0 ≤ -b∨0 ≤ -1+a∨0 ≤ -1+k+2*i-m)
  (u:0 ≤ -b∨0 ≤ -m∨0 ≤ -1+k+2*i-m)
  (N:0 ≤ -b∨0 ≤ -a∨0 ≤ -2+a∨0≤1+k∨0≤R)
  (d8:0≤a-i+e-m∨0 ≤ -2-a+i-e+m)
  (c:0 ≤ -s∨0 ≤ -s-t-R∨0 ≤ -s-T-g)
  (B:0≤2*a+2*d-2*o+2*R+2*g∨0≤2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
  (y:0 ≤ -b∨0≤a-m∨0≤k+Z-m)
  (a1:0≤k-2*a-4*R+4*H∨0≤k+l-o+4*H-2*g)
  (d3:0 ≤ -l-o-2*t-2*R∨0 ≤ -l-o-2*T-2*g)
  (c5:0 ≤ -g∨0 ≤ -t)
  (I:0 ≤ -R+T∨0 ≤ -8+R-T)
  (d9:0≤t-g∨0 ≤ -4-t+g)
  (z:0 ≤ -2-W∨0≤W)
  (b7:0 ≤ -4-k-2*Z∨0≤k+2*Z)
  (J:0 ≤ -2-k∨0≤k)
  (c7:0 ≤ -l+o∨0 ≤ -2+l-o)
  (v:0 ≤ -i∨0 ≤ -1+i)
  (b3:0 ≤ -b∨0 ≤ -1+b)
  (G:0 ≤ -1-d∨0≤d)
  (a6:0 ≤ -1-o∨0≤o)
  (b8:0 ≤ -1-R∨0≤R)
  (c1:0≤2*R-W∨0 ≤ -4-2*R+W)
  (S:0 ≤ -s∨0 ≤ -1+s)
  (e0:0 ≤ -8*s+R-T∨0 ≤ -8+8*s-R+T)
  (d0:0≤4+a-i+e-m∨0 ≤ -6-a+i-e+m)
  (e1:0 ≤ -8-6*t-2*R+2*T+6*g∨0≤6*t+2*R-2*T-6*g)
  (b4:0 ≤ -2-2*o-W∨0≤2*o+W)
  (e2:0 ≤ -W∨0 ≤ -2+W)
  (a5:0≤d-o∨0 ≤ -1-d+o)
  (d4:0 ≤ -a+Z∨0 ≤ -2+a-Z)
  (d5:0 ≤ -a∨0 ≤ -1+a)
  (e3:0 ≤ -4*o+t-g∨0 ≤ -4+4*o-t+g)
  (a4:0≤2+a-i+e-m∨0 ≤ -4-a+i-e+m)
  (e4:0 ≤ -d∨0 ≤ -1+d)
  (e5:0 ≤ -8-8*i+R-T∨0≤8*i-R+T)
  (d1:0≤6+a-i+e-m∨0 ≤ -8-a+i-e+m)
  (c6:0 ≤ -2*R-W∨0 ≤ -4+2*R+W)
  (b9:0 ≤ -i+b∨0 ≤ -1+i-b)
  (b6:0 ≤ -2-2*b-W∨0≤2*b+W)
  (e6:0 ≤ -d+b∨0 ≤ -1+d-b)
  (c2:0 ≤ -k-2*b∨0 ≤ -2+k+2*b)
  (e7:0 ≤ -8-R+T∨0≤R-T)
  (e8:0 ≤ -4*s+2*R-4*T-W∨0 ≤ -4+4*s-2*R+4*T+W)
  (e9:0 ≤ -4-k-2*Z-4*R∨0≤k+2*Z+4*R)
  (d6:0≤2*t-2*g∨0 ≤ -8-2*t+2*g)
  (d7:0 ≤ -9*R+T∨0 ≤ -8+9*R-T)
  (f0:0 ≤ -4*b-2*R-W∨0 ≤ -4+4*b+2*R+W) :
    0≤22*k-9*l-10*s+9*a+14*d-12*o+69*i-30*b+t+4*R+4*H:=by
 by_contra! hneg
 have hc:22*k-9*l-10*s+9*a+14*d-12*o+69*i-30*b+t+4*R+4*H ≤ -1:=by clear * - hneg; omega
 rcases a6 with a6|a6
 ·rcases q with q|q|q
  ·exact FQ.f5 _k4 0 p Q b1 c3 q a6
  ·exact FQ.f3 _k2 0 c8 a7 q.1 a6
  {rcases z with z|z;{exact FQ.f9 _k7 0 p x r w b1 c8 M D z a6};{rcases S with S|S;{exact FQ.f13 _k11 0 hc n L Q b1 M h j F c3 U z a6 S};{rcases b2 with b2|b2|b2;{rcases c with c|c|c;{exact FQ.f1 _k0 0 c S};{exact FQ.f13 _k11 1 hc L b1 M h j F c3 U b2 c z a6 S};{rcases I with I|I;{exact FQ.f15 _k13 0 hc L w b1 M h j F U q.1 b2 c I z a6 S};{rcases f with f|f|f;{exact FQ.f15 _k13 1 hc L Q h A j c3 U f q.1 b2 c I z a6 S};{rcases d9 with d9|d9;{exact FQ.f16 _k14 0 hc p x r Q a7 a8 A j F c3 f b2 c I d9 a6};{rcases e1 with e1|e1;{exact FQ.f15 _k13 2 hc p x r w Q a7 M h a8 j F b2 c e1};{rcases c5 with c5|c5;{exact FQ.f2 _k1 0 h c5 d9};{exact FQ.f16 _k14 1 hc p r w Q a7 M a8 A j f b2 c c5 a6 e1}}}};{exact FQ.f17 _k15 0 hc L Q a0 a7 M a8 A j c3 U c0 a2 f b2 c I z}}}};{exact FQ.f5 _k4 1 r L w b1 b2 a6};{rcases c with c|c|c;{exact FQ.f1 _k0 0 c S};{exact FQ.f13 _k11 2 hc n L w b1 h j F U b2 c z a6 S};{rcases f with f|f|f;{exact FQ.f16 _k14 2 hc n L w Q a7 h A j f2 U f q.1 c z S};{rcases y with y|y|y;{exact FQ.f16 _k14 3 hc p r L Q a7 h A j F c3 f b2 c y a6};{exact FQ.f17 _k15 1 hc n p L h A j F c3 U f q.1 q.2 c y z a6 S};{exact FQ.f17 _k15 2 hc n p r w b1 b5 a7 h A j F c3 f c y a6}};{exact FQ.f16 _k14 4 hc n r L h A j F c3 U f q.1 q.2 b2 c z S}}}}}}
 ·rcases v with v|v
  {rcases b8 with b8|b8;{rcases c with c|c|c;{exact FQ.f13 _k11 3 hc n w a0 M j F f2 c9 a2 c v b8};{exact FQ.f13 _k11 4 hc n L w a0 M h j F c9 a2 c v b8};{rcases I with I|I;{exact FQ.f15 _k13 3 hc n w P a0 M a8 j F c9 a2 c I v b8};{rcases G with G|G;{exact FQ.f2 _k1 1 w G a6};{rcases K with K|K;{exact FQ.f15 _k13 4 hc n w P Q a0 M a8 j F a2 K c I v};{rcases O with O|O;{rcases B with B|B;{exact FQ.f15 _k13 5 hc n a0 M a8 j c9 a2 K O B I v G b8};{exact FQ.f16 _k14 5 hc n p w a0 M a8 j c9 a2 K O B I v b8}};{rcases B with B|B;{exact FQ.f14 _k12 0 hc n Q a0 M j c9 c4 a2 K B v G};{exact FQ.f15 _k13 6 hc n p w Q a0 M j c9 a2 O B v G}}}}}}};{rcases G with G|G;{exact FQ.f2 _k1 1 w G a6};{rcases e3 with e3|e3;{exact FQ.f13 _k11 5 hc n w P Q a0 j f1 c9 c0 v G b8 e3};{rcases d3 with d3|d3;{rcases e2 with e2|e2;{exact FQ.f13 _k11 6 hc n r w a0 f3 h f1 D a2 d3 v b8 e2};{exact FQ.f13 _k11 7 hc n w Q a0 h f1 U a2 d3 v G b8 e2}};{rcases c1 with c1|c1;{exact FQ.f15 _k13 7 hc n r w P Q a0 a8 j D a2 d3 v b8 c1 e3};{exact FQ.f13 _k11 8 hc n L w Q a0 j U c0 a2 v b8 c1}}}}}}
  ·rcases G with G|G
   ·exact FQ.f2 _k1 1 w G a6
   ·rcases z with z|z
    ·rcases b7 with b7|b7
     ·exact FQ.f5 _k4 2 p x a0 c8 M b7
     ·rcases q with q|q|q
      ·exact FQ.f2 _k1 2 p q v
      ·rcases b3 with b3|b3
       ·exact FQ.f15 _k13 8 hc p x r a0 M j F D c0 a2 q.2 z b7 b3
       ·rcases S with S|S
        ·exact FQ.f14 _k12 1 hc n p x r M h j F f1 D q.2 z a6 S
        ·rcases a5 with a5|a5
         ·exact FQ.f14 _k12 2 hc p x r d2 b1 h j D c4 z b7 b3 S a5
         ·rcases c with c|c|c
          ·exact FQ.f1 _k0 0 c S
          {rcases N with N|N|N|N|N;{exact FQ.f1 _k0 0 N b3};{exact FQ.f5 _k4 3 r b5 D N z b7};{rcases b6 with b6|b6;{rcases c2 with c2|c2;{rcases a3 with a3|a3;{rcases a1 with a1|a1;{exact FQ.f10 _k8 0 p x L M V D a3 a1 b3 b6 c2};{exact FQ.f17 _k15 3 hc p x P b1 M h V j D c4 a3 q.2 a1 b7 b3 b6 c2}};{exact FQ.f9 _k7 1 p x M h V a3 c b3 S c2}};{rcases b4 with b4|b4;{exact FQ.f9 _k7 2 n p x r b1 D q.2 b4 c2};{rcases f with f|f|f;{exact FQ.f14 _k12 3 hc n p x r h V j D f q.2 c a5 b6 c2};{rcases O with O|O;{exact FQ.f15 _k13 9 hc n p x M h V j U f O q.2 c b4 c2};{exact FQ.f15 _k13 10 hc n p x L P M h j U O q.2 c b4 a5 c2}};{exact FQ.f15 _k13 11 hc n p L d2 M h V j U f c v b4 b6 c2}}}};{exact FQ.f13 _k11 9 hc n L M h j F U q.2 N c v a5 b6}};{rcases J with J|J;{exact FQ.f1 _k0 1 N J};{rcases b6 with b6|b6;{rcases b4 with b4|b4;{exact FQ.f8 _k6 0 p x r b1 D q.2 J b4};{rcases O with O|O;{rcases f with f|f|f;{exact FQ.f14 _k12 4 hc n p r h V j D f q.2 c J v b4 b6};{exact FQ.f15 _k13 12 hc n p M h V j U f O q.2 c J v b4};{exact FQ.f15 _k13 13 hc n p L M h V j U f O q.2 c J v b4}};{exact FQ.f14 _k12 5 hc n L P M h j U O q.2 c J v b4 b6}}};{exact FQ.f13 _k11 10 hc n L M h j F U q.2 c J v a5 b6}}};{exact FQ.f3 _k2 1 h N c S}}
          ·rcases e0 with e0|e0
           ·exact FQ.f15 _k13 14 hc n p x r P h a8 j D q.2 c z S e0 a5
           ·rcases a1 with a1|a1
            {rcases e7 with e7|e7;{exact FQ.f15 _k13 15 hc n p x r P b1 M h a8 j F q.2 c e0 e7};{rcases a3 with a3|a3;{rcases c1 with c1|c1;{rcases N with N|N|N|N|N;{exact FQ.f1 _k0 0 N b3};{exact FQ.f5 _k4 3 r b5 D N z b7};{rcases J with J|J;{exact FQ.f6 _k5 0 r L a8 N a1 J e7};{rcases u with u|u|u;{exact FQ.f1 _k0 0 u b3};{exact FQ.f15 _k13 16 hc n r P h A j F a3 q.2 u c J v a5};{exact FQ.f16 _k14 6 hc n r L P h A j D a3 q.2 u c J c1 a5}}};{rcases J with J|J;{exact FQ.f1 _k0 1 N J};{rcases u with u|u|u;{exact FQ.f1 _k0 0 u b3};{exact FQ.f15 _k13 16 hc n r P h A j F a3 q.2 u c J v a5};{exact FQ.f16 _k14 6 hc n r L P h A j D a3 q.2 u c J c1 a5}}};{exact FQ.f5 _k4 4 D N a1 z}};{exact FQ.f16 _k14 7 hc n r L P M h A j F U a3 q.2 c c1 a5}};{rcases u with u|u|u;{exact FQ.f1 _k0 0 u b3};{exact FQ.f9 _k7 3 p x V D a3 u a1 z};{rcases E with E|E;{rcases B with B|B;{exact FQ.f17 _k15 4 hc n p x r P h A j D a3 E q.2 u c B z a5};{exact FQ.f17 _k15 5 hc n p x r P h A j D a3 E q.2 u c B z a5}};{rcases B with B|B;{exact FQ.f16 _k14 8 hc n p x r a7 h A j a3 E.2 q.2 u c B a5};{exact FQ.f17 _k15 6 hc n p x r P h A j D a3 E.2 q.2 u c B z a5}}}}}}
            {rcases b0 with b0|b0;{exact FQ.f1 _k0 0 b0 S};{rcases K with K|K;{exact FQ.f14 _k12 6 hc n L P M h F D b0 K q.2 a1 z v a5};{rcases u with u|u|u;{exact FQ.f1 _k0 0 u b3};{exact FQ.f14 _k12 7 hc n L P h F D b0 K q.2 u a1 z v a5};{rcases I with I|I;{exact FQ.f15 _k13 17 hc n p x L P h j F K q.2 u c a1 I a5};{rcases y with y|y|y;{exact FQ.f1 _k0 0 y b3};{exact FQ.f15 _k13 18 hc n p x r P a7 h a8 b0 K q.2 u y I a5};{rcases f with f|f|f;{exact FQ.f16 _k14 9 hc n L P h A j c4 f K q.2 c y a1 I v a5};{rcases E with E|E;{exact FQ.f18 _k16 0 hc n p x r P h A D c4 b0 f K E q.2 u y I z};{rcases B with B|B;{exact FQ.f16 _k14 10 hc n p x r d2 a9 h a8 j f4 K E.2 q.1 B y I};{exact FQ.f17 _k15 7 hc n p r P a9 h a8 D b0 K E.2 q.2 B y I z v}}};{exact FQ.f17 _k15 8 hc n p x r P h A j c4 f q.2 c y a1 I b7 a5}}}}}}}
      ·rcases b9 with b9|b9
       ·rcases a1 with a1|a1
        ·rcases N with N|N|N|N|N
         ·exact FQ.f2 _k1 3 N v b9
         ·exact FQ.f5 _k4 3 r b5 D N z b7
         ·rcases S with S|S
          ·exact FQ.f13 _k11 11 hc n p x r w c8 M h j F N G S
          ·rcases u with u|u|u
           ·exact FQ.f2 _k1 3 u v b9
           {rcases a3 with a3|a3;{rcases J with J|J;{exact FQ.f8 _k6 1 p L V a3 u N a1 J v};{rcases c with c|c|c;{exact FQ.f1 _k0 0 c S};{exact FQ.f14 _k12 8 hc n p r w h V j a3 u c J v G S};{exact FQ.f16 _k14 11 hc n p r w h V A j a3 q.1 u c J v G S}}};{exact FQ.f9 _k7 3 p x V D a3 u a1 z}}
           {rcases K with K|K;{rcases J with J|J;{exact FQ.f4 _k3 0 p x c8 u J};{rcases c7 with c7|c7;{rcases c with c|c|c;{exact FQ.f1 _k0 0 c S};{rcases f with f|f|f;{exact FQ.f14 _k12 9 hc n p r w h V j F f u c J c7 v};{exact FQ.f14 _k12 10 hc n p x r w h V j F f u c J c7};{exact FQ.f14 _k12 11 hc n p r w h V j f u c a1 J c7 v}};{rcases f with f|f|f;{exact FQ.f15 _k13 19 hc n p r w h V A j f q.1 N c J v G};{exact FQ.f17 _k15 9 hc n p x r w h A j F D f q.1 u N c z c7};{exact FQ.f16 _k14 12 hc n p r w h V A j f K q.1 u c J c7 v}}};{exact FQ.f5 _k4 5 p x K q.2 c7 G}}};{rcases c with c|c|c;{exact FQ.f1 _k0 0 c S};{exact FQ.f15 _k13 20 hc n p x r w a0 h F a2 K q.1 u N c G};{rcases f with f|f|f;{exact FQ.f16 _k14 13 hc n p x r w c8 h A F f K q.1 u N c G};{rcases y with y|y|y;{exact FQ.f2 _k1 3 y v b9};{exact FQ.f16 _k14 14 hc n p x r w h A F f K q.1 u c y G};{rcases a4 with a4|a4;{exact FQ.f18 _k16 1 hc n r w a9 a7 h A j F D f K q.1 c y z v a4};{rcases I with I|I;{exact FQ.f16 _k14 15 hc n p x r w P a7 h j F D u c I z a4};{rcases E with E|E;{exact FQ.f17 _k15 10 hc n p x r w h A F D f K E q.1 u c z a4};{rcases B with B|B;{exact FQ.f18 _k16 2 hc n p x r w h A j D c4 f E.2 u c B y I z};{exact FQ.f17 _k15 11 hc n p x r w h A j D f E.2 q.1 u c B I z}}}}}};{exact FQ.f16 _k14 16 hc n p x r b1 h V A j f K q.1 q.2 u c G}}}}
         {rcases J with J|J;{exact FQ.f1 _k0 1 N J};{rcases u with u|u|u;{exact FQ.f2 _k1 3 u v b9};{rcases K with K|K;{rcases f with f|f|f;{rcases c with c|c|c;{exact FQ.f13 _k11 12 hc n p r w Q h V j f c J v G};{exact FQ.f13 _k11 13 hc n p r w Q h V j f c J v G};{exact FQ.f15 _k13 21 hc n p r w Q h V A j f q.1 c J v G}};{exact FQ.f9 _k7 3 p x V D f u a1 z};{exact FQ.f16 _k14 17 hc n p L a0 h V D a2 f K q.2 u a1 z v G}};{exact FQ.f16 _k14 18 hc n p x r w a0 h F D a2 K q.1 u z J G}};{rcases c with c|c|c;{exact FQ.f12 _k10 0 hc n r w Q h j F u c J v G};{rcases K with K|K;{rcases f with f|f|f;{exact FQ.f14 _k12 12 hc n p r w h V j D f c z J v G};{exact FQ.f14 _k12 13 hc n p x r w h V j F f K u c J};{exact FQ.f15 _k13 22 hc n p r h V j D f K u c z J v G}};{exact FQ.f15 _k13 23 hc n p x r w h F D K q.1 u c z J G}};{rcases f with f|f|f;{exact FQ.f15 _k13 24 hc n r w h A j F f q.1 u c J v G};{rcases y with y|y|y;{exact FQ.f2 _k1 3 y v b9};{exact FQ.f16 _k14 19 hc n p x r w h A j F f q.1 u c y G};{rcases a4 with a4|a4;{exact FQ.f18 _k16 3 hc n p r w a9 a7 h A j F D f q.1 c y z v a4};{rcases I with I|I;{exact FQ.f16 _k14 20 hc n p x r w a7 h j F D q.1 u c I z a4};{rcases E with E|E;{exact FQ.f17 _k15 12 hc n p x r w h A j D f E q.1 u c I z a4};{rcases B with B|B;{exact FQ.f18 _k16 2 hc n p x r w h A j D c4 f E.2 u c B y I z};{exact FQ.f17 _k15 13 hc n p x r w h A j D f E.2 u c B I z a4}}}}}};{exact FQ.f16 _k14 21 hc n p x r b1 h V A j f q.1 u c J G}}}}}
         ·exact FQ.f5 _k4 4 D N a1 z
        {rcases b0 with b0|b0;{exact FQ.f13 _k11 14 hc n L Q a7 h j F b0 q.1 q.2 a1 v G};{rcases K with K|K;{exact FQ.f14 _k12 14 hc n L M h F D b0 K q.1 q.2 a1 z v G};{rcases u with u|u|u;{exact FQ.f2 _k1 3 u v b9};{exact FQ.f14 _k12 15 hc n L h F D b0 K q.1 q.2 u a1 z v G};{rcases c with c|c|c;{exact FQ.f14 _k12 16 hc n L c8 h j f2 D q.1 q.2 u c a1 z G};{exact FQ.f15 _k13 25 hc n p x r w h F D b0 K q.1 u c z G};{rcases y with y|y|y;{exact FQ.f2 _k1 3 y v b9};{exact FQ.f14 _k12 17 hc n p x r w h F b0 K q.1 u y G};{rcases a4 with a4|a4;{exact FQ.f15 _k13 26 hc n p x r w a7 h F D b0 K q.1 u z a4};{rcases I with I|I;{exact FQ.f16 _k14 15 hc n p x r w P a7 h j F D u c I z a4};{rcases f with f|f|f;{exact FQ.f17 _k15 14 hc n p x r w P h A j D f u c I z G a4};{rcases E with E|E;{exact FQ.f17 _k15 15 hc n p x r w h A j F D f E q.1 u c z a4};{rcases B with B|B;{exact FQ.f18 _k16 2 hc n p x r w h A j D c4 f E.2 u c B y I z};{exact FQ.f17 _k15 11 hc n p x r w h A j D f E.2 q.1 u c B I z}}};{exact FQ.f17 _k15 16 hc n p x r w b1 a7 h A j D f u c I z a4}}}}}}}}}
       {rcases O with O|O;{exact FQ.f15 _k13 27 hc p x r w a0 c8 j D c0 a2 O z b7 b9};{exact FQ.f16 _k14 22 hc p x r a0 M j D c0 a2 O q.1 z b7 G b9}}
    ·rcases c with c|c|c
     ·exact FQ.f13 _k11 15 hc n L w Q M h j F U c z v G
     ·exact FQ.f13 _k11 16 hc n L w Q M h j F U c z v G
     ·rcases f with f|f|f
      ·exact FQ.f16 _k14 23 hc n p L w P Q h V A j U f c z v G
      ·rcases d8 with d8|d8
       ·exact FQ.f17 _k15 17 hc n x L w P Q h A j F U f d8 c z v G
       ·rcases I with I|I
        ·exact FQ.f15 _k13 28 hc n L w P Q M h j F U c I z v G
        ·rcases y with y|y|y
         {rcases d1 with d1|d1;{exact FQ.f16 _k14 24 hc x r L w Q a0 a8 A j c0 a2 f y I d1};{rcases d7 with d7|d7;{rcases q with q|q|q;{exact FQ.f2 _k1 2 p q v};{rcases B with B|B;{exact FQ.f16 _k14 25 hc p x L d2 a0 a7 M j c0 a2 q.1 B y I d1 d7};{exact FQ.f16 _k14 26 hc p x L d2 a0 M j c0 a2 q.1 B y I d1 d7}};{rcases c6 with c6|c6;{rcases d6 with d6|d6;{rcases c5 with c5|c5;{exact FQ.f1 _k0 2 q.1 c5};{exact FQ.f2 _k1 4 q.1 c5 d6}};{rcases e5 with e5|e5;{rcases E with E|E;{exact FQ.f17 _k15 18 hc p x L w Q a0 a8 A j F a2 f E c y e5 d6};{rcases B with B|B;{exact FQ.f17 _k15 19 hc p r a0 h a8 A j a2 f E.2 q.2 c B y v G};{rcases d5 with d5|d5;{rcases e4 with e4|e4;{rcases e9 with e9|e9;{exact FQ.f10 _k8 1 p x a0 M E.1 q.2 B G d5 e9};{exact FQ.f17 _k15 20 hc p r w Q b5 M h A j f E.2 c y v e4 e9}};{exact FQ.f11 _k9 0 p x r M D E.1 q.2 B d5 e4 c6}};{exact FQ.f16 _k14 27 hc p r w h a8 A j f E.2 c B y v G d5}}}};{exact FQ.f15 _k13 29 hc p x r w Q M h a8 j F c y G e5 d6}}};{exact FQ.f13 _k11 17 hc L w Q a0 j U c0 a2 y v c6}}};{exact FQ.f16 _k14 28 hc p x L w Q a0 M A j c0 a2 f y d1 d7}}}
         ·exact FQ.f4 _k3 1 p d8 y
         {rcases q with q|q|q;{exact FQ.f2 _k1 2 p q v};{rcases a4 with a4|a4;{exact FQ.f18 _k16 4 hc n x P a9 b5 h A j U c4 f q.2 c y I z a4};{rcases E with E|E;{rcases O with O|O;{exact FQ.f17 _k15 21 hc n p r P a9 b5 h A j f O E q.2 c y I v};{exact FQ.f17 _k15 22 hc n p r P a9 b5 h A j f O E q.2 c y I v}};{rcases B with B|B;{exact FQ.f8 _k6 2 p d2 E.2 q.1 B v a4};{exact FQ.f17 _k15 23 hc n p r a9 b5 h A j f E.2 q.1 q.2 c B y I v}}}};{rcases d0 with d0|d0;{exact FQ.f17 _k15 24 hc n x r w a9 a7 h A j f q.1 c y I v G d0};{rcases O with O|O;{rcases E with E|E;{exact FQ.f17 _k15 25 hc n p r w a9 b5 h A j f O E q.1 c y v d0};{exact FQ.f17 _k15 26 hc n p r w a9 b5 h A j f O E.2 q.1 c y v d0}};{rcases E with E|E;{exact FQ.f17 _k15 27 hc n p r w a9 b5 h A j f O E q.1 c y v d0};{rcases B with B|B;{rcases e8 with e8|e8;{exact FQ.f18 _k16 5 hc n p r a9 h A j D f E.2 q.2 c B y v G e8};{exact FQ.f18 _k16 6 hc n p a9 h A j F U f E.2 c B y v e8}};{rcases c6 with c6|c6;{rcases d4 with d4|d4;{rcases e6 with e6|e6;{rcases f0 with f0|f0;{exact FQ.f18 _k16 7 hc p r a9 h A j D f O q.2 c B y v G d4 f0};{exact FQ.f18 _k16 8 hc n p L w b5 h A j U f E.2 c B y v e6 f0}};{exact FQ.f18 _k16 9 hc p r a9 h A j D f O q.2 c B y v d4 c6 e6}};{exact FQ.f17 _k15 28 hc n p r w a9 h A j f E.2 c B y v G d4}};{exact FQ.f18 _k16 10 hc n p r w a9 b5 h A j U f E.2 c B y v c6}}}}}}}
      ·exact FQ.f16 _k14 29 hc n L Q a7 M h A j F U f c z v a6
