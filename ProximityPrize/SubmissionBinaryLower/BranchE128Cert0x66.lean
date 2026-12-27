import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option Elab.async false
set_option linter.all false
private abbrev _P:=@ProximityPrize.SubmissionBinaryLower.FQ.S.P
section ProofsBranchE128Cert0x66
namespace ProximityPrize.SubmissionBinaryLower
namespace _F108_0
open ProximityPrize.SubmissionBinaryLower.FQ.S
def gT:=a (a (a (a (a (a (a (a (m 416319886 (s v0 v1)) (m 418543060 v1)) (m (-499999900) v2)) (m 208928175 v3)) (m 153282740 (s v4 v5))) (m (-288571289) v6)) (m (-207391461) (s v7 v5))) (m 8644779 (s (a (s v8 v9) (m 2 v10)) (m 2 v5)))) (m 52572607 v11)
def gU:=a (a (a (a (a (a (a (a (m 420393783 (s v0 v1)) (m 429013406 v1)) (m (-499999900) v2)) (m 210455547 v3)) (m 159160025 (s v4 v5))) (m (-291614635) v6)) (m (-209937986) (s v7 v5))) (m 5889071 (s (a (s v8 v9) (m 2 v10)) (m 2 v5)))) (m 49984950 v11)
def gV:=a (a (a (a (a (a (a (a (m 17638632 (s v0 v1)) (m 2515766 v1)) (m (-30528739) v2)) (m 8939157 v3)) (m 6325813 (s v4 v5))) (m (-2047446) v6)) (m (-8699225) (s v7 v5))) (m 1186881 (s (a (s v8 v9) (m 2 v10)) (m 2 v5)))) (m 2111747 v11)
def gW:=m 2 (a (s v3 v4) v7)
def gX:=s v4 v6
def gY:=m 5000000000 v10
def gZ:=m 2 (a (s v3 v4) v6)
def h0:=a (s (m 4 v2) (m 3 v0)) v1
def h1:=s (a (m 3 v6) v2) (m 2 v0)
def h2:=a z0 z1
def h3:=s (a (a (s (m 2 v4) v7) z1) v6) v8
def h4:=m 3 (k 128)
def h5:=s v0 v1
def h6:=s v4 v5
def h7:=s v2 v3
def h8:=s v8 v9
def h9:=s v3 v4
def ha:=a (k 2) z1
def hb:=m 128 (a (n z1) z1)
def hc:=a z1 z1
def hd:=s (a (a (s (m 2 v2) v4) z1) v3) v5
def he:=m 2 (a (k 42) z1)
def hf:=s (a (a (s (m 2 v4) v6) z1) v5) v7
def hg:=m 2 (a (k 43) z1)
def hh:=m 2 (a (k 44) z1)
def bE:=T (a gV gY) z0
def c:=L z0 v11
def l:=L z0 v2
def w:=L (a v0 v2) z1
def cW:=L z0 v4
def x:=L v1 v0
def h:=L h0 (s (m 2 v3) v7)
def e:=L z0 h8
def bu:=L (a (a v6 v0) v2) z1
def ed:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def bc:=E (a h9 v7) z0
def bL:=L (k 2) v10
def f:=L z0 v10
def g:=L (m 2 v5) v10
def er:=L v3 (n z1)
def j:=L z0 v0
def dS:=L v6 v4
def cw:=L (a (n z1) z1) v3
def q:=L v2 z0
def fv:=L v4 z0
def z:=L v8 (a z1 h8)
def bz:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def cf:=L v3 (s v8 (m 2 v7))
def fS:=L h2 v4
def eL:=L h8 (m 2 z0)
def bs:=L (m 2 h2) h8
def b2:=E v2 z1
def bP:=E v8 z1
def bt:=L v5 z0
def gE:=E v6 z0
def gF:=L (k 2) v4
def gG:=L (a (s v8 (m 2 v7)) z1) v3
def gH:=L (a v4 (m 2 v7)) (m 2 v8)
def bm:=L z0 v6
def d:=L z0 v5
def cg:=L (s (m 2 v7) (m 2 v0)) v8
def e7:=L (k 128) gW
def cV:=L z0 (a (a v3 v7) v0)
def e8:=L gW (n (k 128))
def t:=T (a (a (a gV (m 50 v6)) gY) (m 14939 v12)) z0
def i:=L v6 z1
def e9:=L (n v0) v3
def r:=L (k 128) v12
def ea:=L gW (m 128 (n z1))
def b:=L z0 v1
def gI:=L (s (s (m 2 v5) v3) (m 6 v0)) (m 4 v2)
def gJ:=L v4 v3
def du:=L (a v0 v1) v4
def ch:=L v5 z1
def gK:=L v2 (n z1)
def gL:=L hb (m 2 (a h7 v5))
def b6:=L v7 (a v4 v0)
def bG:=L v1 z0
def A:=L (a v0 v2) v6
def eQ:=L v7 z1
def eR:=L h2 v1
def bi:=L h0 (s (m 2 v3) v6)
def gM:=L gZ (m 128 z0)
def gN:=L hc v6
def gO:=L h6 (m 2 z0)
def bH:=L gW (m 128 z0)
def bn:=L (m 2 h2) gX
def b9:=L (a v0 v1) z1
def dv:=L v4 (a v3 v0)
def eS:=L v2 (k 2)
def dw:=L (m 128 h2) (m 2 (a h7 v4))
def dx:=L z1 v4
def cy:=L (k 4) (s (m 2 v3) v7)
def bo:=L v3 z1
def eT:=L v7 (n z1)
def eb:=L hc v3
def dy:=L v2 z1
def eU:=L (k 4) (s (m 2 v0) v3)
def gP:=L (m 2 (a h5 v3)) (m 128 z0)
def eV:=L (s v1 v2) (m 2 z0)
def ec:=L v3 (k 2)
def cz:=E v1 z1
def bg:=L (a v2 v5) z1
def cA:=L ha v3
def bQ:=L gX (m 2 z0)
def dz:=L (m 128 h2) gW
def gQ:=L v2 (k 3)
def dA:=L (a (k 3) z1) v3
def cX:=L gX (m 2 z1)
def dB:=L (m 2 hc) gX
def eW:=L v3 (k 4)
def eX:=L (a (k 4) z1) v3
def eY:=L gX (m 2 (k 2))
def eZ:=L (m 2 ha) gX
def gR:=L (a v2 (m 3 v5)) v8
def bv:=L (s v12 (k 128)) v11
def J:=G (m 2 (s (m 3 v4) (m 2 v12))) (a (m 3 (s v8 v0)) v6)
def bp:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v8) v0)
def o:=E v7 (s (a (m 2 v12) v8) v4)
def f0:=L z0 v7
def cY:=L (k 128) v8
def bR:=E v6 (s (a (m 2 v8) v7) v4)
def cB:=L gZ (m 128 (k 2))
def gS:=L h6 (m 2 (k 50))
def ci:=L (a v0 v2) v5
def f1:=L v4 (k 102)
def f2:=L (m 2 (a (k 50) z1)) h6
def cs:=L v0 z0
def ee:=L (k 2) v0
def ef:=L (a v4 z1) v7
def f3:=L gW (m 128 z1)
def eg:=L (a (k 102) z1) v4
def U:=E v12 (k 128)
def di:=L v8 z1
def f4:=L (m 128 hc) gW
def f5:=L v0 (a z1 h5)
def f6:=L h5 (m 2 z0)
def dL:=L (k 2) v8
def f7:=L v3 (k 76)
def bF:=L gW (m 128 (k 2))
def f8:=L (a (k 76) z1) v3
def eh:=L h3 h1
def cb:=E v12 (m 2 (k 128))
def cc:=E v11 v12
def ei:=L h0 (s (m 2 v3) v5)
def ej:=L (a v4 z1) v5
def ek:=E v5 (s (a (m 2 v7) v6) v4)
def el:=L (m 2 (a h9 v5)) (m 128 (k 2))
def em:=E v7 h4
def f9:=L (m 4 (k 128)) v7
def b8:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def ct:=L z0 (s (a (s (m 2 v4) v7) v6) v8)
def b1:=L (m 128 ha) gW
def cP:=L h1 h3
def en:=G (m 2 (s (m 3 v2) (m 2 v5))) (a (m 3 (s v4 v0)) v3)
def fa:=E v5 h4
def fb:=L h7 (m 2 (k 127))
def D:=E v12 h4
def I:=L (m 2 v12) (m 3 v11)
def cd:=L (m 2 (a (k 127) z1)) gX
def eo:=L v4 (k 256)
def dM:=L gW (m 128 (k 7))
def ep:=L (a (k 256) z1) v4
def cu:=L (m 128 (a (k 7) z1)) gW
def cQ:=L h8 v8
def dN:=L v3 (k 255)
def es:=L (a (k 255) z1) v3
def cv:=L (m 4 (k 128)) v11
def dj:=L (k 128) v5
def et:=L (k 2) (s (a (m 3 v3) v1) (m 2 v0))
def eu:=L v2 (k 85)
def dk:=L v1 z1
def dl:=L (a (k 85) z1) v0
def fc:=L h5 (m 2 (k 42))
def dO:=L v5 (a z1 (s v5 v6))
def dP:=E v4 (s (a (m 2 v7) v5) v2)
def ev:=L hd (s (a (m 3 v3) v1) (m 2 v0))
def fd:=E v7 (k 128)
def fe:=L he h7
def ew:=L (s v5 v6) (m 2 z0)
def dQ:=L hf (s (a (m 3 v5) v2) (m 2 v0))
def ff:=L v7 (k 2)
def bM:=L (k 2) h1
def dR:=L he gX
def fg:=L v8 (k 2)
def fh:=L ha v8
def fi:=L v8 z0
def fj:=L h2 v8
def fk:=L (k 2) (s (a (m 3 v3) v2) (m 2 v0))
def ey:=L (k 128) v6
def ce:=L (a v0 v1) v3
def dT:=G (m 2 (s (m 3 v2) (m 2 v6))) (a (m 3 (s v5 v0)) v3)
def cR:=E v4 (s (a (m 2 v6) v5) v2)
def dm:=L hd z0
def fl:=L h7 (m 2 (k 42))
def ez:=L v7 (a z1 (s v7 v8))
def fm:=L (k 128) v9
def dU:=E v6 (s (a (m 2 v9) v7) v4)
def dn:=L hf z0
def fo:=L (s v7 v8) (m 2 z1)
def dV:=L (m 5 v5) (a (a (s (a (m 4 v6) (m 4 v3)) (m 2 v4)) (m 5 v0)) (k 2))
def fp:=L he h9
def dW:=E v6 (k 128)
def dX:=L (m 128 ha) (m 2 (a h7 v5))
def fq:=L v4 (a z1 h6)
def fr:=E v3 (s (a (m 2 v6) v4) v1)
def dY:=L (s (a (a (s (m 2 v1) v3) z1) v2) v4) z0
def fs:=L h6 (m 2 z1)
def dp:=L (m 2 (a h5 v3)) (m 128 (k 2))
def dq:=L h8 (m 2 z1)
def ft:=L v3 (k 85)
def dZ:=E v3 (s (a (m 2 v5) v4) v1)
def fu:=L v3 (k 173)
def bf:=L (m 5 v7) (a (a (s (a (m 4 v12) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def cS:=L (m 2 hc) h8
def eA:=L (m 5 v4) (a (a (s (a (m 4 v5) (m 4 v2)) (m 2 v3)) (m 5 v0)) (k 2))
def e0:=E v5 (k 128)
def fw:=L (a (k 173) z1) v4
def fx:=L h7 (m 2 (k 43))
def fy:=L v3 (k 174)
def eB:=L hg gX
def fz:=L v7 (k 174)
def fA:=L (a (k 174) z1) v4
def fB:=L v2 (k 89)
def fC:=L (a (k 89) z1) v0
def fD:=L h5 (m 2 (k 44))
def fE:=E v9 (k 128)
def fF:=L (a (k 174) z1) v6
def eC:=L v3 (k 86)
def fG:=L hh h6
def fH:=L (s v7 v8) (m 2 (k 4))
def fI:=L v2 (k 86)
def fJ:=L hh h9
def cT:=L h3 z0
def eD:=L hh gX
def eE:=G (m 2 (s (m 3 v2) (m 2 v7))) (a (m 3 (s v5 v0)) v3)
def fK:=L (s v7 v8) v7
def fL:=E v9 h4
def fM:=L (m 2 h2) (s v7 v8)
def eF:=L v7 (k 513)
def dr:=E v6 h4
def e1:=L (a (k 513) z1) v4
def fN:=L v2 (k 257)
def fO:=L (a (k 257) z1) v0
def fP:=L h5 (m 2 (k 128))
def cU:=L (m 2 (a (k 128) z1)) gX
def fQ:=E v4 z1
def fR:=L (s v1 v2) (m 2 (k 51))
def eG:=L (m 2 (a (k 51) z1)) gX
def ds:=L v4 (s (a (m 2 v2) v0) (m 4 v1))
def dt:=E v5 z1
def e2:=L h7 (m 2 (k 128))
def bN:=T (a gT gY) z0
def eH:=L v7 z0
def eI:=L (m 2 v2) (a v3 v0)
def eJ:=L h2 v7
def fT:=E (a h5 v3) z0
def fU:=L (a (s v4 (m 2 v3)) z1) v0
def fV:=L (a v1 (m 2 v3)) (m 2 v4)
def b5:=T (a (a (a gT (m 351316157 v6)) gY) (m 50 v12)) z0
def eK:=L (a v6 v5) (a v4 v0)
def fW:=L gX (m 2 (k 51))
def e3:=L z0 v8
def fX:=L gX (m 2 (k 42))
def fY:=L v3 (k 106)
def eM:=L gX (m 2 (k 43))
def e4:=L (a (k 106) z1) v3
def fZ:=L v3 (a z1 h9)
def g0:=E v2 (s (a (m 2 v5) v3) v0)
def g1:=L (s (a (a (s (m 2 v0) v2) z1) v1) v3) z0
def g2:=L h9 (m 2 z1)
def g3:=L hg h5
def g4:=L hg h9
def g5:=L v2 (k 106)
def g6:=L v7 (k 173)
def g7:=L (a (k 173) z1) v7
def g8:=L gX (m 2 (k 44))
def bO:=T (a gU gY) z0
def y:=T (a (a (a gU (m 50 v6)) gY) (m 184083 v12)) z0
def eN:=L v3 z0
def g9:=L hb gW
def cx:=L h2 v0
def ga:=L v5 v4
def gb:=L hb gZ
def e5:=L h2 v3
def gc:=L v7 (k 3)
def gd:=L (a (k 3) z1) v7
def gf:=L v4 (k 3)
def gg:=L (a (k 3) z1) v0
def gh:=L h5 (m 2 z1)
def gi:=L (m 2 (a (k 50) z1)) gX
def gj:=L h1 z1
def e6:=E v8 h4
def gk:=L (m 2 (a (k 127) z1)) h6
def gl:=L (m 128 (a (k 7) z1)) gZ
def gm:=L (k 2) (s (a (m 3 v5) v2) (m 2 v0))
def eO:=L v3 (k 256)
def eP:=L (a (k 256) z1) v3
def gn:=L (k 2) v7
def go:=G (m 2 (s (m 3 v1) (m 2 v4))) (a (m 3 (s v3 v0)) v2)
def gp:=E v4 h4
def gq:=L (k 2) v3
def gr:=L (s v1 v2) (m 2 (k 128))
def gs:=L v7 (k 514)
def gu:=L (a (k 514) z1) v7
def gv:=L v6 (k 513)
def gw:=L gZ (m 128 (k 7))
def gx:=L h0 (s (m 2 v3) v4)
def gy:=L (s v5 v6) (m 2 z1)
def gz:=L h6 v4
def gA:=G (m 2 (s (m 3 v2) (m 2 v6))) (a (m 3 (s v4 v0)) v3)
def gB:=L (m 2 hc) h6
def gC:=L v7 (k 515)
def gD:=L (a (k 515) z1) v7
def B:Int:=5889071
def M:Int:=4223494
def N:Int:=5011778142
def V:Int:=49984950
def W:Int:=11778142
def b0:Int:=2373762
def b3:Int:=10023556284
def b4:Int:=184083
def b7:Int:=210455547
def ba:Int:=10004747174
def bb:Int:=2111747
def bd:Int:=8619623
def be:Int:=8939157
def bh:Int:=499999900
def bj:Int:=1186881
def bk:Int:=159160025
def bl:Int:=77999638
def bq:Int:=10004747524
def br:Int:=209420425
def bw:Int:=420393783
def bx:Int:=6325813
def bA:Int:=10062556103
def bB:Int:=209937986
def bC:Int:=33323300
def bD:Int:=5002373762
def bI:Int:=14939
def bJ:Int:=30245732
def bK:Int:=8699225
def bS:Int:=15122866
def bT:Int:=35334426
def bU:Int:=38999819
def bV:Int:=50777961
def bW:Int:=583229170
def bX:Int:=7121286
def bY:Int:=840787066
def bZ:Int:=8644779
def ca:Int:=99969900
def cj:Int:=17289558
def ck:Int:=30014241522
def cl:Int:=30070668852
def cm:Int:=30103737348
def cn:Int:=342392546
def co:Int:=368166
def cp:Int:=5017289558
def cq:Int:=51868674
def cr:Int:=52572607
def cC:Int:=105145214
def cD:Int:=132454560
def cE:Int:=17239246
def cF:Int:=20009494348
def cG:Int:=2047396
def cH:Int:=26817471
def cI:Int:=291614585
def cJ:Int:=299909700
def cK:Int:=35276764
def cL:Int:=4094792
def cM:Int:=420393533
def cN:Int:=4746824
def cO:Int:=8459293
def cZ:Int:=10034579116
def d0:Int:=101555922
def d1:Int:=105830292
def d2:Int:=1422320
def d3:Int:=2047446
def d4:Int:=209420175
def d5:Int:=21306575
def d6:Int:=227694793
def d7:Int:=2373412
def d8:Int:=2515766
def d9:Int:=36819163
def da:Int:=4192333
def db:Int:=5002373587
def dc:Int:=536119300
def dd:Int:=626784525
def de:Int:=631366641
def df:Int:=7036973
def dg:Int:=8841616
def dh:Int:=999999800
def dC:Int:=104968993
def dD:Int:=158177612
def dE:Int:=208928175
def dF:Int:=210455797
def dG:Int:=218557609
def dH:Int:=233998914
def dI:Int:=315435642
def dJ:Int:=60375336618
def dK:Int:=60428389674
@[reducible] def c0:List FQ.C:=[p [cs,ee] [1,1]]
@[reducible] def c1:List FQ.C:=[p [f5,ee,f6] [1,1,1],p [dk,dl,fc] [1,1,1],p [dk,fC,fD] [1,1,1],p [dk,fO,fP] [1,1,1],p [dk,gg,gh] [1,1,1]]
@[reducible] def c2:List FQ.C:=[p [dy,eU,gP,cw,eV] [2,1,1,3,2],p [bo,x,q,fk,eR] [3,2,1,1,2]]
@[reducible] def c3:List FQ.C:=[p [b,b9,dv,eS,dw] [2,2,2,2,1],p [b9,dv,eS,cz,dw] [2,2,2,-2,1],p [b9,dv,gQ,cz,dw] [2,2,2,-2,1],p [dy,fT,fU,fV,eV] [1,2,2,1,1],p [b,b9,dv,q,dw] [2,2,2,2,1],p [dy,go,gp,gq,cs,gr] [5,1,-4,3,3,6],p [l,w,b,gx,e1,dN] [7,3,1,1,1,2]]
@[reducible] def c4:List FQ.C:=[p [b,gI,gJ,du,ch,gK,gL] [12,2,12,12,10,22,7],p [bo,b,b9,cW,en,fa,fb] [5,3,3,3,1,-4,6],p [bo,cW,dj,en,bG,et,eu] [7,6,8,2,3,3,12],p [l,dj,dZ,dY,dl,fu,dp] [2,4,-2,2,2,2,1],p [bo,b,b9,eA,e0,fw,fx] [2,5,5,1,4,5,4],p [l,dj,dZ,dY,dl,fy,dp] [2,4,-2,2,2,2,1],p [b,b9,ce,eA,e0,fA,fB] [5,3,2,1,4,5,4],p [dy,dj,dZ,fQ,eU,dp,fR] [5,6,-3,-3,1,1,5],p [bo,j,ds,ev,cz,dt] [2,1,1,1,-3,1],p [b,fZ,g0,e0,g1,g2,g3] [4,2,1,2,1,2,3],p [ce,ds,dm,cz,dt] [1,1,1,-5,1]]
@[reducible] def c5:List FQ.C:=[p [ch,l,w,b,bi,gM,gN,gO] [2,7,3,1,1,1,3,2],p [b,b9,ey,ce,dT,cR,dm,fl] [6,4,2,2,2,3,3,3],p [b,b9,du,dV,fp,dW,eu,dX] [10,4,6,2,2,8,10,5],p [l,fq,ey,fr,dY,fs,dl,dp] [4,2,4,-2,4,2,6,3],p [b,b9,du,dV,dW,fI,fJ,dX] [10,4,6,2,8,10,2,5],p [b,b9,ce,dT,cR,dr,e1,fN] [3,2,1,1,3,2,3,3],p [bo,b9,cR,ds,cz,dt,dr,e2] [3,1,-1,1,-5,-1,-2,3],p [b,b9,du,dV,dX,dW,g4,g5] [10,4,6,2,5,8,2,10],p [l,w,b,bi,ga,ci,er,gb] [14,4,2,2,2,2,6,1],p [b,ce,dT,cR,ch,dm] [3,3,1,2,1,2],p [bo,b,b9,gz,gA,dr,gB,e2] [5,3,3,3,1,-4,3,6],p [bo,b9,cR,ds,dr,cz,dt,e2] [3,1,-1,1,-2,-5,-1,3]]
@[reducible] def c6:List FQ.C:=[p [l,w,bm,b,ei,ej,ek,el,em] [14,6,1,2,2,5,-1,2,-2],p [l,w,bm,b,ei,ej,ek,el,f9] [14,6,1,2,2,5,-1,2,2],p [j,dO,dP,bG,et,ev,fd,fe,ew] [8,6,3,4,1,3,6,9,6],p [b,dO,ce,eE,dP,dm,ew] [3,1,3,1,2,2,1],p [b,b9,dO,ce,eE,dP,em,e1,gy] [3,2,3,1,1,6,8,6,3]]
@[reducible] def c7:List FQ.C:=[p [ch,l,w,f0,b,bi,cY,bR,cB,gS] [5,7,3,3,1,1,6,-3,1,5],p [l,f0,b,bi,cY,ci,bR,cB,f1,f2] [7,3,1,1,6,3,-3,1,8,3],p [ch,j,l,b,bi,cY,bR,dQ,ff,cB] [10,1,7,3,3,8,-4,5,1,3],p [l,w,b,bi,cY,ci,bR,dn,ft,cB] [14,4,2,2,4,2,-2,2,2,1],p [l,w,b,bi,cY,ci,bR,dn,eC,cB] [14,4,2,2,4,2,-2,2,2,1],p [l,b,bi,bR,e6,gk,eQ,gl,gm,eO] [20,8,8,14,28,36,14,11,12,38],p [ch,l,b,bi,bR,e6,gn,dQ,cs,eO] [2,11,3,3,-2,-4,1,1,7,6],p [ch,l,b,bi,bR,e6,dQ,cx,gv,gw] [4,2,1,1,-2,-4,2,1,1,1]]
@[reducible] def c8:List FQ.C:=[p [l,w,b,bi,ez,fm,ci,dU,dn,fo,cB] [21,4,3,3,1,8,5,-4,5,1,3],p [l,b,bi,ez,ci,dU,fE,fF,eC,fG,fH] [7,1,1,3,3,3,6,4,2,3,3],p [l,w,b,bi,fK,ci,dU,dn,fL,fM,dN] [21,8,3,3,1,1,-2,1,-4,1,6]]
@[reducible] def c9:List FQ.C:=[p [bE,c,l,w,cW,x,h,e,bu,ed,bc,bL] [3,6335241,6697827,21587653,10517621,27730216,17638382,3560643,6141813,525,cO,15007121286],p [bE,c,l,w,cW,h,f,g,e,bu,bc,er] [1,bb,57692691,25682520,12749454,bS,db,175,bj,d3,-6423641,27730216],p [bE,c,j,x,f,dS,g,e,bc,cw,q,fv] [1,bb,d8,bS,db,d3,175,bj,bK,17638382,30528739,4420858],p [bE,c,j,x,f,g,z,bz,bc,cf,q,fS,eL] [1,bb,468320,bS,db,175,15590936,d3,-24530093,15590936,26433847,28808460,14404055],p [bE,c,x,h,f,g,z,bu,bc,cf,cw,q,bs] [1,bb,12841260,2281606,db,175,45903,d3,bx,45903,10747661,19354869,1140978],p [bE,c,j,x,f,e,bc,cf,b2,bP,bt,gE,gF] [1,bb,d8,bS,bD,bj,-26577539,17638382,30528739,17638382,350,d3,32903352],p [bE,c,w,x,h,f,g,e,z,bu,bc,gG,gH] [2,M,12903246,19230897,11014835,ba,350,141503,2232259,4094892,23384155,19232799,10732529],p [bE,c,bm,l,w,x,d,g,e,z,bz,cg,e7] [2,M,26435048,30247634,30245232,bJ,cF,bq,350,d7,30529940,d7,be],p [bE,c,l,w,x,h,d,g,e,bu,cV,e8] [6,12670482,34429846,64210548,55460432,cK,60028483044,30014242572,bX,12284676,21036292,18977439],p [bN,c,j,l,b,h,d,e,z,bz,cg,bc,bL] [1,cr,250,224421930,39042987,36819813,d9,325,8644454,288571289,8644454,-135288549,cp],p [bN,c,j,l,b,f,d,e,ed,cV,bc,eH] [1,cr,342680260,77142678,2223174,cp,613961741,bZ,288571289,73639626,-135288549,416319636],p [bN,c,l,b,f,d,z,bu,bz,eI,cf,eJ,bQ] [1,cr,738505519,2223174,cp,d9,bZ,135288549,334035481,217572954,bZ,143933578,180752741],p [bN,c,i,j,l,b,h,f,d,z,bz,cf,bn] [1,cr,135288549,8645029,97776860,111009651,108786477,cp,d9,bZ,81315426,bZ,71967314],p [bN,c,j,b,h,f,d,z,bu,cg,bc,bn,dq] [6,dI,705442796,586978570,573639526,cm,220914978,388499619,705441296,388499619,-106289998,1025986438,336630945],p [bN,c,i,j,l,b,h,f,d,bc,bn,cS] [1,cr,203906798,250,55092948,140996386,138773212,cp,d9,68618249,84664491,bZ],p [bN,c,bm,j,l,b,h,d,g,z,bz,cg,e7] [2,cC,2600,500,448843860,78084674,73638326,20142796558,cZ,cj,577145178,cj,135289849],p [bN,c,i,l,b,h,d,g,e,bu,cV,e8] [1,cr,203907048,139757189,140996386,138773212,10071398279,cp,bZ,84664241,84664491,76641370],p [bO,c,j,l,b,h,d,e,z,bz,cg,bc,bL] [4,199939800,1000,956924976,190480366,156001874,155999276,1299,23554985,1166458540,23554985,-529818440,20047112568],p [bO,c,j,l,b,f,d,e,ed,cV,bc,eH] [1,V,342392846,83229370,bd,N,622229089,B,291614635,78000937,-132454610,cM],p [bO,c,l,b,f,d,z,bu,bz,eI,cf,eJ,bQ] [1,V,738151496,bd,N,bU,B,132454610,336503775,216344618,B,138343931,177343750],p [bO,c,i,j,l,b,h,f,d,z,bz,cf,bn] [1,V,132454610,5889321,112664406,116791932,108172309,N,bU,B,89987535,B,69172490],p [bO,c,j,b,h,f,d,z,bu,cg,bc,bn,dq] [12,599819400,1375995104,1259437150,1156001674,60141337704,467997828,788358687,1375992104,788358687,-213463216,2123383516,717689835],p [bO,c,i,j,l,b,h,f,d,bc,bn,cS] [3,149954850,606784255,750,181574432,446252402,cM,15035334426,116999457,br,268059650,17667213],p [bO,c,bm,j,l,b,h,d,g,z,bz,cg,e7] [2,ca,2598,500,478462488,95238884,bl,20125112206,b3,W,583231868,W,132455909],p [bO,c,i,l,b,h,d,g,e,bu,cV,e8] [6,cJ,1213570010,899266664,892504804,bY,dJ,cl,bT,536117800,dc,477480075]]
@[reducible] def c10:List FQ.C:=[p [t,c,i,w,e9,x,h,d,g,e,r,q,ea] [2,M,cL,25498408,21036292,25498908,cN,cF,bq,b0,29878,16571774,bx],p [t,c,j,h,dS,d,g,e,r,b6,q,cw,bG] [1,bb,97791,4420808,cG,ba,bD,bj,bI,4278417,12845507,97541,10702058],p [t,c,x,dS,d,g,e,r,A,q,eQ,cw,eR] [1,bb,21917049,bx,ba,bD,bj,bI,4278417,26250322,bK,be,6794183],p [t,c,l,w,x,h,d,g,e,r,A,bH,bn] [6,12670482,13393554,46707016,55460432,cK,60028483044,30014242572,bX,89634,8751916,cO,21036292],p [t,c,i,j,x,f,e,r,b2,dx,cy,bt,bo] [1,bb,cG,d8,bS,bD,bj,bI,30528739,bx,bK,350,cO],p [t,c,i,j,x,f,e,r,b2,dx,bt,eT,eb] [1,bb,cG,d8,bS,bD,bj,bI,30528739,bx,350,bK,be],p [t,c,w,x,h,f,e,r,A,ec,b2,bt,bn] [1,bb,10604267,6423641,bK,bD,bj,bI,4278417,cO,-19150845,350,bx],p [t,c,i,j,x,d,g,bg,e,r,cA,bQ,bH] [2,M,dg,5031532,bJ,20070551826,bq,61057478,b0,29878,cK,cN,bK],p [t,c,i,w,x,d,g,bg,e,r,b6,bQ,dz] [2,M,dg,30245232,bJ,20040306594,bq,30812246,b0,29878,cK,cN,be],p [t,c,i,w,x,h,d,g,e,r,b6,cA,q] [1,bb,cG,8556871,12749454,d7,ba,bD,bj,bI,bx,da,12478220],p [t,c,i,j,x,f,e,r,cA,b2,cy,bt,bH] [2,M,cL,5031532,bJ,bq,b0,29878,21036292,61057478,cN,700,bx],p [t,c,i,j,x,d,g,bg,e,r,dA,cX,bH] [2,M,dg,5031532,bJ,20070551826,bq,61057478,b0,29878,cK,cN,bK],p [t,c,i,w,x,d,g,bg,e,r,b6,cX,dz] [2,M,dg,30245232,bJ,20040306594,bq,30812246,b0,29878,cK,cN,be],p [t,c,i,w,x,h,d,g,e,r,b6,dA,q] [1,bb,cG,8556871,12749454,d7,ba,bD,bj,bI,bx,da,12478220],p [t,c,j,x,f,e,r,A,dB,eW,b2,cy,bt] [1,bb,6794183,bS,bD,bj,bI,4278417,bx,cO,26250322,bK,350],p [t,c,i,w,x,d,g,bg,e,r,b6,eX,eY] [1,bb,4420808,6183459,bS,10029092454,bD,24345280,bj,bI,bK,be,d7],p [t,c,w,x,h,d,g,bg,e,r,A,b6,eZ] [2,M,21208534,d5,be,20013489123,bq,3994775,b0,29878,97541,cO,da],p [t,w,x,h,gR,e,bv,r,A,J,bp,o,q,bL] [12,131295683,115263851,41059343,1400,14242572,25340964,8452392,9117766,21110919,12575599,50755758,11390251,60028485144],p [t,c,l,w,h,f,g,e,r,A,bp,ef,o,f3] [2,M,64387566,34055816,13246460,ba,350,b0,17029150,4404844,8499636,21461888,-8499636,12806939],p [t,c,i,x,h,f,g,e,o,q,eg,U,di,f4] [2,M,cL,27729966,d8,ba,350,b0,27729466,50994414,53227874,55429054,27729466,6423391],p [t,c,i,l,w,x,h,f,g,r,o,dL,bs,f7] [1,bb,cG,57105723,27534310,97828,15025038,db,175,12666565,-6325813,bx,bj,21110919],p [t,c,i,x,h,f,g,z,o,q,bF,U,bs,f8] [4,8446988,8189584,55459932,5031532,cF,700,2231058,2231058,101988828,13767155,4402360,2516466,53227874],p [t,c,i,j,l,b,h,f,g,z,r,o,bF,eh] [2,M,69904996,2374262,37655028,2658670,32904402,ba,350,b0,61092558,-30531340,23965245,32905102],p [t,l,w,h,f,g,e,A,bp,ef,o,bF,cb,cc] [2,64387566,34055816,13246460,ba,350,b0,4404844,8499636,21461888,-8499636,12806939,-21252644,-4223494],p [t,c,i,w,x,f,g,e,o,b8,q,ct,b1,U] [2,M,17435988,3562840,bJ,ba,350,b0,13341196,8594372,23117150,13341196,be,26652514],p [t,w,x,h,f,g,e,bp,o,q,ct,cP,cb,cc] [6,49574570,47075766,9973512,ck,1050,bX,16843959,4266960,20810868,15593807,5517112,-4226196,-12670482],p [t,l,x,f,g,e,A,J,bp,b8,D,I,cd,eo] [6,116344662,37102254,ck,1050,bX,90735696,be,cH,25377879,-44293250,M,67263444,133699266],p [t,l,w,x,h,f,g,e,A,bp,o,D,I,dM] [30,193185522,317680248,193156992,134311236,150071207610,5250,35606430,1686996,63108876,-63108876,-168900862,21117470,63332757],p [t,i,j,x,f,g,z,o,q,D,I,eL,ep,cu] [6,12284376,15094596,90737196,ck,1050,d1,d1,183172434,203123962,M,98709006,197420112,cH],p [t,i,l,w,x,h,f,g,cQ,o,D,I,bs,dN] [3,6142188,171317169,82602930,293484,45075114,15007120761,525,18977439,-18977439,-42223189,bb,22538082,63332757],p [t,w,x,f,g,o,q,ct,cP,D,I,cd,bs,es] [6,2588636,90737196,ck,1050,26097675,171742182,17256059,dg,43658728,M,11857203,bX,53634942],p [t,i,w,x,h,f,g,e,bv,bp,o,q,ct,cv] [2,5517112,12846782,15691922,3324504,ba,350,b0,2814762,5614653,d2,12454068,df,1408732]]
@[reducible] def c11:List FQ.C:=[p [t,c,j,f,g,o,q,bM,bG,U,dR,fg,bs,b1] [6,12670482,229255616,ck,1050,d1,244884346,61711912,90737196,211570950,197420112,d1,bX,cH],p [t,c,i,j,l,b,h,f,g,z,r,o,eh,bF] [2,M,69904996,2374262,37655028,2658670,32904402,ba,350,b0,61092558,-30531340,32905102,23965245],p [t,c,j,f,g,z,J,o,q,bM,bG,U,fh,b1] [6,12670482,20867720,ck,1050,bX,32903352,d1,190045426,6872992,90737196,79957542,1050,cH],p [t,i,h,f,g,e,J,bp,o,q,bM,bG,cb,cc] [4,9535777,13685981,cF,700,4747524,df,da,16918586,54793533,4191833,38420817,-2817464,-8446988],p [t,i,f,g,e,J,bp,o,q,bM,bG,D,I,fi] [24,98272605,120056966088,4200,28485144,42221838,107269884,101511516,369819141,66208941,148409016,-10808,16893976,82115886],p [t,i,h,f,g,e,J,o,q,bM,bG,D,I,fj] [24,44637663,107269884,120056966088,4200,28485144,42221838,101511516,316184199,12573999,255678900,-10808,16893976,25153998],p [t,i,h,f,g,e,bv,J,bp,o,q,bM,bG,cv] [4,9535777,13685981,cF,700,4747524,5629524,df,da,16918586,54793533,4191833,38420817,2817464],p [t,c,x,f,g,z,A,J,o,q,dR,U,dq,b1] [4,8446988,60491464,cF,700,20495945,39994519,16685861,70553528,82120437,31498242,74303856,15748421,17878314],p [t,c,w,x,f,g,cQ,A,o,bf,q,U,cS,b1] [2,M,20998828,bJ,ba,350,1282516,10528920,-1282516,7311856,29529730,26652514,3656278,be],p [t,c,x,f,g,z,A,o,bf,q,U,eB,fz,b1] [14,29564458,211720124,70033230218,2450,16616334,133981486,16616334,33840442,293420860,168385290,94964146,61118804,62574099],p [t,c,l,w,b,h,f,g,z,r,A,o,cT,bF] [2,M,133996072,34625632,2658670,32904402,ba,350,b0,61092558,28810310,-30531340,32905102,23965245],p [t,c,w,x,f,g,z,A,o,bf,q,U,eD,b1] [10,21117470,61118804,151228660,50023735870,1750,11868810,78238546,11868810,32903002,165930040,155200238,32906502,44695785],p [t,l,w,x,h,f,g,z,A,J,o,cT,cb,cc] [2,11511177,23978547,d5,be,ba,350,b0,12833480,7988415,17399150,8939857,-1408732,-4223494],p [t,x,h,f,g,cQ,A,o,q,cT,D,I,bs,eF] [6,63919725,cH,ck,1050,88779600,38540346,-139604322,37362204,50824722,-287745266,M,95900886,215806923],p [t,w,x,h,f,g,z,A,o,bf,q,D,I,cU] [30,156538941,319598625,134087355,150071207610,5250,35606430,127445754,35606430,18256593,95528055,101556122,21117470,152354448],p [t,l,w,x,h,f,g,z,bv,A,J,o,cT,cv] [2,11511177,23978547,d5,be,ba,350,b0,2814762,12833480,7988415,17399150,8939857,1408732],p [t,w,x,h,f,e,bv,A,o,b2,bP,bt,bF,eG] [2,10606738,19195706,11050026,bq,b0,M,6461782,2126686,-211146,2126686,700,2110869,10556574],p [t,c,i,w,x,f,e,o,b8,b2,bP,bt,b1,U] [2,M,cL,16904036,bJ,bq,b0,13341196,21935568,-43588830,13341196,700,be,26652514],p [t,i,w,x,h,f,e,o,b8,b2,bP,bt,cb,cc] [2,cL,19883755,d5,be,bq,b0,d2,df,-22730797,d2,700,-1408732,-4223494],p [t,j,x,h,f,e,A,o,b2,bP,bt,D,I,cU] [6,12508035,63919725,cH,30014242572,bX,51048381,25377879,24854169,25377879,2100,42219136,M,63332757],p [t,i,w,x,h,f,e,bv,o,b8,b2,bP,bt,cv] [2,cL,19883755,d5,be,bq,b0,2814762,d2,df,-22730797,d2,700,1408732],p [b5,c,j,cW,b,h,d,g,eK,e,r,A,b6] [2,cC,125490236,61913369,213374523,dE,20181593922,cZ,38797364,cj,100,164287100,205854747],p [b5,l,b,h,d,g,z,bv,r,bp,o,bF,eg,fW] [6,295979572,863268874,798059656,dK,cm,cq,dI,263568768,25935087,25933587,197210218,953613886,402404295],p [b5,bm,j,l,b,h,d,g,z,bv,r,o,bF,eG] [2,323634648,17290058,87133152,276229586,271783238,20142796558,cZ,cj,cC,70566198,cj,62855063,198144912],p [b5,c,j,b,d,bg,z,A,o,b8,bf,b1,U,bL] [6,dI,1317327422,13339044,1061140962,840225984,cq,1265457248,cq,223579042,444494020,dd,1881713128,cm],p [b5,c,i,l,e3,b,f,d,e,r,b8,b1,cP,fX] [2,cC,815365978,2330555788,500,4446348,cZ,73638326,cj,100,832638772,dE,500,940856714],p [b5,c,bm,j,b,f,d,e,o,b1,U,ct,q,dR] [2,cC,17272294,832639772,4446348,cZ,73638326,cj,416319636,dE,832639172,416319636,dh,308102194],p [b5,c,j,b,f,d,e,A,o,b8,b1,U,b2,bP] [6,dI,1317327422,13339044,cm,220914978,cq,376469208,940856714,1557061102,dd,1881713128,-3604714216,940856714],p [b5,c,j,b,f,d,z,J,o,bf,b1,U,bM,q] [18,946306926,2686525018,40017132,90311212044,662744934,155606022,1341474252,4180028778,662744934,1880353575,5645139384,1265457248,10265455448],p [b5,c,b,f,d,z,A,J,o,b1,U,q,dq,fY] [4,210290428,8892696,20069158232,147276652,108217442,1209108980,958129508,2982605966,1076520061,2132693700,790890620,73638326,1317327422],p [b5,c,b,f,d,cQ,r,J,o,cT,q,eM,bs,e4] [12,630871284,26678088,60207474696,441829956,884456654,61039266,1665279544,3300039755,811342223,5999998800,3229560183,988194002,2507138100],p [b5,c,b,f,d,cQ,A,J,bf,b1,U,q,cS,eM] [40,2102904280,88926960,200691582320,1472766520,3876422679,3876412679,1292140893,3330557088,4178563500,8153662780,16123583321,4222213839,6586637110]]
@[reducible] def c12:List FQ.C:=[p [b5,c,bm,j,b,f,d,r,q,cS,eB,e4,g6] [1,cr,216027608,416319886,2223174,cp,d9,50,bh,bZ,153282740,dE,207391461],p [b5,c,b,f,d,z,A,o,bf,U,q,e4,g7,g8] [7,368008249,15562218,35121026906,257734141,60513453,290722163,60513453,640992273,2684995648,3209277137,1462497225,1813734591,1430476459],p [b5,c,bm,j,b,f,d,z,o,bf,b1,U,q,eD] [10,525726070,2705306192,86450290,22231740,50172895580,368191630,86447790,86447790,815349714,1044640875,3434293936,4999999000,447158084],p [b5,bm,j,l,b,h,d,g,e,J,o,b8,cb,cc] [6,481613222,1500,715667496,640123569,dd,dK,cm,cq,105144014,315432042,302132199,-105147914,-315435642],p [b5,bm,j,l,b,h,d,g,e,J,o,b8,D,I] [6,481613222,1500,715667496,640123569,dd,dK,cm,cq,105144014,315432042,302132199,-2700,cC],p [b5,bm,j,l,b,h,d,g,e,bv,J,o,b8,cv] [6,481613222,1500,715667496,640123569,dd,dK,cm,cq,210287728,105144014,315432042,302132199,105147914],p [y,c,i,j,e9,b,h,f,d,e,r,q,ea] [2,ca,bW,500,dc,118795168,d0,b3,bl,W,co,593776112,bk],p [y,c,l,b,h,f,d,eK,e,r,eN,cs,g9] [1,V,869570284,351012169,cn,N,330614404,cI,B,b4,606784105,898398440,66227280],p [y,c,i,e9,b,h,f,d,e,r,q,cx,ea] [2,ca,bW,dc,118795168,d0,b3,bl,W,co,593776112,500,bk],p [y,c,i,b,d,g,e,r,q,cx,cw,bQ,bH] [1,V,cn,bd,bA,N,B,b4,bh,bw,cM,bV,dC],p [y,c,i,l,w,b,h,d,g,e,r,eN,bn] [1,V,cD,549172219,d4,dG,bB,bA,N,B,b4,br,bk],p [y,c,i,j,b,d,g,e,r,q,e5,bQ,bH] [1,V,cn,bw,bd,bA,N,B,b4,bh,cM,bV,dC],p [y,c,i,l,b,h,d,g,e,r,bn,bo,cs] [1,V,cD,339752044,dG,bB,bA,N,B,b4,bk,br,d4],p [y,c,i,b,d,g,e,r,q,e5,bn,gc,cx] [1,V,cD,bd,bA,N,B,b4,bh,b7,bk,bB,bw],p [y,c,i,b,d,g,e,r,b6,q,e5,gd,gf] [1,V,cI,bd,bA,N,B,b4,bw,bh,b7,dF,261233758],p [y,c,i,l,w,b,h,d,g,e,r,bo,dB] [1,V,cD,549172219,d4,dG,bB,bA,N,B,b4,br,bk],p [y,c,i,j,b,d,g,e,r,b6,q,eb,cX] [1,V,cn,dF,bd,bA,N,B,b4,bB,bh,b7,bV],p [y,c,i,b,h,d,g,e,r,b6,ec,q,dB] [2,ca,474329295,227695043,dF,20125112206,b3,W,co,d4,500,158176612,108899875],p [y,c,i,j,b,f,d,e,r,b2,dx,cy,bo] [1,V,cI,bw,bd,N,bU,B,b4,bh,bk,bB,br],p [y,c,i,j,b,f,d,e,r,b2,dx,eT,eb] [1,V,cI,bw,bd,N,bU,B,b4,bh,bk,bB,b7],p [y,c,i,w,b,h,f,d,e,r,ec,b2,bn] [1,V,cD,d4,dG,bB,N,bU,B,b4,br,-549172219,bk],p [y,c,i,j,b,d,g,bg,e,r,cA,bQ,bH] [1,V,cn,bw,bd,10562556003,N,bh,B,b4,cM,bV,dC],p [y,c,i,j,b,d,g,bg,e,r,b6,bQ,dz] [2,ca,684785092,500,cE,21125112006,b3,dh,W,co,bY,d0,b7],p [y,c,i,j,b,h,d,g,e,r,b6,cA,q] [1,V,cI,108899875,59397584,bV,bA,N,B,b4,bk,108899625,296888056],p [y,c,i,j,b,f,d,e,r,cA,b2,cy,bH] [2,ca,bW,840787566,cE,b3,bl,W,co,dc,dh,d0,bk],p [y,c,i,j,b,d,g,bg,e,r,dA,cX,bH] [1,V,cn,bw,bd,10562556003,N,bh,B,b4,cM,bV,dC],p [y,c,i,j,b,d,g,bg,e,r,b6,cX,dz] [2,ca,684785092,500,cE,21125112006,b3,dh,W,co,bY,d0,b7],p [y,c,i,j,b,h,d,g,e,r,b6,dA,q] [1,V,cI,108899875,59397584,bV,bA,N,B,b4,bk,108899625,296888056],p [y,c,i,j,b,f,d,e,r,dB,eW,b2,cy] [1,V,cD,bw,bd,N,bU,B,b4,bk,br,bh,bB],p [y,c,i,j,b,d,g,bg,e,r,b6,eX,eY] [1,V,cn,dF,bd,10562556003,N,bh,B,b4,bB,b7,bV],p [y,c,i,j,b,h,d,g,bg,e,r,b6,eZ] [2,ca,474329545,500,d6,b7,20283289818,b3,dD,W,co,br,108899625],p [y,i,j,l,b,h,d,g,e,bv,r,bF,gi] [6,1213568210,1500,363148864,892504804,bY,dJ,cl,bT,cJ,301014198,br,dc]]
@[reducible] def c13:List FQ.C:=[p [y,c,i,j,b,d,bg,z,o,b8,bf,b1,U,bL] [6,cJ,842678948,35335926,51717738,2355976846,2121977932,bT,bT,219505367,453504281,de,1883581478,cl],p [y,c,j,b,f,d,e,J,o,b8,b1,U,ct,cP] [42,2099367900,181958354,362024166,210494681964,1637992398,247340982,672067481,7940535878,3791659073,4419566487,13185070346,90973927,5833359508],p [y,c,i,j,b,f,d,z,J,o,bf,b1,U,q] [6,cJ,842678948,35335926,51717738,cl,dH,bT,439010734,1352366628,dH,de,1883581478,2999999400],p [y,c,i,b,f,d,z,J,o,bf,b1,U,gj,q] [6,cJ,789675059,51717738,cl,dH,bT,439010734,1352366628,dH,de,1883581478,17667963,2982331437],p [y,i,l,e3,b,h,d,g,e,J,o,b8,cb,cc] [6,1649165210,832250664,1500,683084379,de,dJ,cl,bT,100522300,301565400,326695875,-99972598,-299909700],p [y,i,j,b,h,d,z,J,o,D,I,cd,q,bL] [2,384892500,11778642,d6,b7,bl,W,65880761,br,88303040,bC,132455909,dD,b3],p [y,i,l,w,e3,b,h,d,g,e,o,D,I,dM] [2,bW,371238128,107223360,107223860,333242888,316003642,20125112206,b3,W,-107223860,-281462486,bC,105548095],p [y,j,b,h,d,e,o,D,I,cd,q,di,cu,bL] [2,242714142,216597054,199357808,bl,W,242713642,418412518,bC,bW,202568568,242713642,11097739,b3],p [y,j,l,b,f,d,e,b8,D,I,cd,cu,eo] [2,500,2363148464,cE,b3,bl,W,bY,-67014766,bC,bW,b7,1525572158],p [y,i,j,b,f,d,e,o,D,I,q,di,cu,ep] [2,bW,840787566,cE,b3,bl,W,bY,1614559366,bC,dh,bY,b7,1580018210],p [y,j,b,f,d,e,o,D,I,cd,q,di,bM,eP] [3,1416148201,25858869,15035334426,116999457,17667213,629813958,1159105767,V,1107294033,1577483126,629813958,77483426,de],p [y,i,l,w,b,h,f,d,o,D,I,dL,bs,dM] [2,bW,371238128,107223360,333242888,316003642,b3,bl,-107223860,-281462486,bC,107223860,W,105548095],p [y,b,h,f,d,A,o,D,I,q,dL,cP,bs,cu] [18,927828402,772675188,90212006556,701996742,1655462770,1796795380,2990457866,cJ,801572028,1655467270,3452262650,106003278,1121424735],p [y,i,j,b,f,d,z,o,D,I,q,eP,cU,gs] [1,126565489,bw,bd,N,bU,B,B,-21729241,16661650,bh,b7,165049096,204048915],p [y,i,b,h,f,d,z,o,bf,D,I,q,cs,gu] [2,418180074,d6,b7,b3,bl,W,W,82524548,286639710,bC,dD,203201815,214980457],p [y,b,f,d,A,D,I,cd,q,bs,cx,eF,cu] [2,cE,b3,bl,156001974,-67014766,bC,739231144,843997826,W,996789540,bY,b7],p [y,i,b,f,d,z,o,D,I,q,cx,es,cU,gC] [1,126565489,bd,N,bU,B,B,-21729241,16661650,bh,bw,b7,165049096,204048915],p [y,i,l,w,b,h,f,d,z,o,bf,D,I,gD] [2,418180074,45024203,203201815,d6,b7,b3,bl,W,W,82524548,286639710,bC,214980457],p [y,i,j,b,h,f,d,e,o,D,I,b2,bP,cU] [2,55488695,209420925,d6,b7,b3,bl,W,br,351826084,bC,dD,br,527740475],p [y,i,l,b,h,d,g,e,bv,J,bp,o,b8,cv] [6,1649165210,832256664,683085129,631365891,dJ,cl,bT,199937102,100521550,750,301563900,326697375,99972598]]
end _F108_0
private theorem _k0:FQ.allOk 1 _F108_0.c0=true:=by decide +kernel
private theorem _k1:FQ.allOk 2 _F108_0.c1=true:=by decide +kernel
private theorem _k2:FQ.allOk 4 _F108_0.c2=true:=by decide +kernel
private theorem _k3:FQ.allOk 5 _F108_0.c3=true:=by decide +kernel
private theorem _k4:FQ.allOk 6 _F108_0.c4=true:=by decide +kernel
private theorem _k5:FQ.allOk 7 _F108_0.c5=true:=by decide +kernel
private theorem _k6:FQ.allOk 8 _F108_0.c6=true:=by decide +kernel
private theorem _k7:FQ.allOk 9 _F108_0.c7=true:=by decide +kernel
private theorem _k8:FQ.allOk 10 _F108_0.c8=true:=by decide +kernel
private theorem _k9:FQ.allOk 12 _F108_0.c9=true:=by decide +kernel
private theorem _k10:FQ.allOk 13 _F108_0.c10=true:=by decide +kernel
private theorem _k11:FQ.allOk 13 _F108_0.c11=true:=by decide +kernel
private theorem _k12:FQ.allOk 13 _F108_0.c12=true:=by decide +kernel
private theorem _k13:FQ.allOk 13 _F108_0.c13=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem planE128rangex66:EvenRules53 128 ⟨17638632,2515766,-30528739,8939157,6325813,-2047446,-8699225,1186881,2111747,50,0,5000000000,14939,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m8:=h.pay.pole.1;have x4:=h.q.hv.1;have x5:=h.q.hv.2;have x6:=h.q.hc;have u5:=h.bi;have u7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with q2|q2|q2
  ·rcases h.zeros60 with ⟨q4,q7⟩|⟨q4,q7⟩|⟨q4,q7,j2,j9⟩|⟨q4,q7,j2,j9⟩|⟨q4,q7,j2,j9⟩|⟨q4,q7,j2,j9⟩|⟨q4,q7,j2,j9⟩
   ·exact FQ.g12 _k9 0 x6 x4 x5 h.q.hr u5 u7 yn ez ezr q2 q4
   ·rcases step53 k (-1) with q0|q0
    ·exact FQ.g12 _k9 1 x6 x4 x5 h.q.hr u7 m8 ut yn ez q2 q0
    ·rcases h.vCases with q1|⟨q1,q9,j8,y1,o9,t3⟩
     ·rcases step53 r (0) with q3|q3
      ·exact FQ.g12 _k9 2 x6 h.q.hi u5 m8 re ut yn q2 q0 q1 q3
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
       ·exact FQ.g12 _k9 3 x6 h.q.hi u5 m8 ut ay erz q2 q7 q1 q3 q5
       ·exact FQ.g12 _k9 4 x6 u5 u7 m8 ut ay ez q2 q7 q0 q1 q5
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
      exact FQ.g12 _k9 5 x6 h.q.hi u5 m8 yn q2 q7 q1 q9 t3 ve vr
   ·exact FQ.g12 _k9 6 x6 x5 u5 u7 m8 ut yn ay ez q2 q7 j2
   ·exact FQ.g12 _k9 6 x6 x5 u5 u7 m8 ut yn ay ez q2 q7 j2
   ·exact FQ.g12 _k9 6 x6 x5 u5 u7 m8 ut yn ay ez q2 q7 j2
   ·exact FQ.g12 _k9 6 x6 x5 u5 u7 m8 ut yn ay ez q2 q7 j2
   ·exact FQ.g12 _k9 6 x6 x5 u5 u7 m8 ut yn ay ez q2 q7 j2
  ·exact FQ.g12 _k9 7 x6 h.q.he.1 x4 x5 u5 un ut yn ay erz az q2
  ·exact FQ.g12 _k9 8 x6 x4 x5 u5 u7 un ut yn ez kwz q2
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m8:=h.pay.pole.1;have x3:=h.q.he.2;have x4:=h.q.hv.1;have x5:=h.q.hv.2;have x6:=h.q.hc;have x8:=h.q.hi;have u5:=h.bi;have u7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with q2|q2
  ·rcases h.vCases with q4|⟨q4,q7,j2,j9,w8,w4⟩
   ·rcases splitMultiple53 hb0 (by decide) (0) with q0|q0
    ·rcases step53 w (1) with q1|q1
     ·rcases step53 k (-1) with q3|q3
      ·rcases splitMultiple53 hb0 (by decide) (-1) with q5|q5
       ·exact FQ.g13 _k10 0 x6 x3 x5 h.q.hK u5 u7 un ut yn hg q4 q5
       ·exact _P fun z=>FQ.f6 _k4 0 x4 h.q.hs re ie q1 q3 q5
      ·rcases step53 b (0) with q5|q5
       ·exact FQ.g13 _k10 1 x6 x8 u7 re un ut yn hg hw q4 q3 q5
       ·exact FQ.g13 _k10 2 x6 u5 re un ut yn hg ie q4 q1 q3 q5
     ·rcases splitGap53 h.q.hp (by decide) (0) with q3|q3
      ·exact _P fun z=>FQ.f7 _k5 0 x3 x4 x5 h.b0 u7 q0 q1 q3
      ·exact FQ.g13 _k10 3 x6 x4 x5 u5 u7 un ut yn hg ie q0 q3
    ·exact _P fun z=>FQ.f5 _k3 0 x4 x5 hw q2 q0
   ·rcases splitMultiple53 hb0 (by decide) (0) with q0|q0
    ·rcases step53 w (-1) with q1|q1
     ·rcases step53 k (1) with q3|q3
      ·exact FQ.g13 _k10 4 x6 x3 x8 u5 m8 yn hg q4 j2 j9 w4 q3
      ·exact FQ.g13 _k10 5 x6 x3 x8 u5 m8 yn hg q4 j2 w4 q1 q3
     ·rcases splitGap53 h.q.hp (by decide) (0) with q3|q3
      ·exact _P fun z=>FQ.f4 _k2 0 x3 j9 q0 q1 q3
      ·exact FQ.g13 _k10 6 x6 x5 u5 u7 m8 yn hg ie q2 q4 w4 q3
    ·exact _P fun z=>FQ.f5 _k3 1 x5 hw q2 q4 q0
  ·rcases splitGap53 h.q.hp (by decide) (0) with q4|q4
   ·rcases splitMultiple53 hb0 (by decide) (0) with q0|q0
    ·exact FQ.g13 _k10 7 x6 x3 x8 u5 un ut uv yn hg q2 q4 q0
    ·exact FQ.g13 _k10 8 x6 x3 x5 u5 un ut uv yn hg hw q4 q0
   ·rcases step53 k (3) with q0|q0
    ·rcases h.vCases with q1|⟨q1,q9,j8,y1,o9,t3⟩
     ·exact FQ.g13 _k10 9 x6 x3 x5 u5 u7 un ut yn hg hw q2 q1
     ·rcases splitMultiple53 hb0 (by decide) (0) with q3|q3
      ·exact FQ.g13 _k10 10 x6 x3 x8 u5 m8 yn hg q2 q1 y1 t3 q3
      ·exact _P fun z=>FQ.f5 _k3 2 x5 hw q0 q1 q3
    ·rcases splitGap53 h.q.hp (by decide) (1) with q1|q1
     ·rcases splitMultiple53 hb0 (by decide) (0) with q3|q3
      ·exact FQ.g13 _k10 11 x6 x3 x8 u5 un ut uv yn hg q0 q1 q3
      ·exact FQ.g13 _k10 12 x6 x3 x5 u5 un ut uv yn hg hw q1 q3
     ·rcases step53 k (4) with q3|q3
      ·rcases h.vCases with q5|⟨q5,t9,w6,w3,m4,m1⟩
       ·exact FQ.g13 _k10 13 x6 x3 x5 u5 u7 un ut yn hg hw q0 q5
       ·exact FQ.g13 _k10 14 x6 x8 u5 m8 yn hg ie q1 q3 q5 w3 m1
      ·rcases splitGap53 h.q.hp (by decide) (2) with q5|q5
       ·exact FQ.g13 _k10 15 x6 x3 x5 u5 un ut uv yn hg hw q3 q5
       ·exact FQ.g13 _k10 16 x6 x5 u5 u7 un ut uv yn hg ie hw q5
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m8:=h.pay.pole.1;have x2:=h.q.he.1;have x3:=h.q.he.2;have x4:=h.q.hv.1;have x5:=h.q.hv.2;have x6:=h.q.hc;have x8:=h.q.hi;have u0:=h.q.ha;have u5:=h.bi;have u6:=h.b0;have u7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with q2|⟨q2,y4,m2,w7,m3,t5⟩
  ·rcases h.mains60 high.toHigh53 with ⟨q4,q7⟩|⟨q4,q7,j2,j9⟩|⟨q4,q7,j2,j9⟩|⟨q4,q7,j2,j9,w8⟩|⟨q4,q7,j2,j9,w8⟩
   ·exact FQ.g13 _k10 17 x5 u5 u7 av yn cm hg ie lm la high.eq q2 q4
   ·rcases splitMultiple53 hb0 (by decide) (2) with q0|q0
    ·rcases step53 r (102) with q1|q1
     ·rcases splitGap53 h.q.hp (by decide) (50) with q3|q3
      ·exact _P fun z=>FQ.f9 _k7 0 x3 x4 x5 u0 u6 u7 hg high.eq q0 q3
      ·exact _P fun z=>FQ.f9 _k7 1 x4 u0 u6 u7 hg ie high.eq q0 q1 q3
     ·rcases h.bucket hg with q3|⟨q3,j6⟩|⟨q3,j6⟩|⟨q3,j6⟩
      ·rcases h.highCash64 high.toHigh53 with ⟨q5,t9⟩|q5|⟨q5,t9,w6,w3⟩|⟨q5,t9,w6,w3⟩
       ·exact _P fun z=>FQ.f1 _k0 0 q4 q5
       ·rcases splitMultiple53 hb0 (by decide) (1) with q6|q6
        ·exact FQ.g13 _k10 18 x6 x4 x5 u7 m8 ut yn hg ie la hw high.eq q6
        ·exact FQ.g13 _k10 19 x6 x3 u5 u7 m8 ut yn high.eq q2 q1 q3 q5 q6
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q6|q6
        ·exact _P fun z=>FQ.f2 _k1 0 ay t9 q6
        ·rcases step53 k (76) with q8|q8
         ·exact FQ.g13 _k10 20 x6 x3 x4 x5 u5 u7 m8 ut hg high.eq t9 q6 q8
         ·exact FQ.g13 _k10 21 x6 x3 u5 u7 m8 ut ay high.eq q2 q0 q3 q6 q8
       ·exact FQ.g13 _k10 22 x6 x3 x8 x4 u6 u7 m8 ut ay hg high.eq q0 w6
      ·exact FQ.g13 _k10 23 x4 x5 u7 m8 ut yn ie la hw high.eq q0 q3 j6
      ·exact _P fun z=>FQ.f8 _k6 0 x4 x5 u0 u6 u7 hw high.eq q0 q3
      ·exact _P fun z=>FQ.f8 _k6 1 x4 x5 u0 u6 u7 hw high.eq q0 q3
    ·rcases h.bucket hg with q1|⟨q1,q9⟩|⟨q1,q9⟩|⟨q1,q9⟩
     ·exact FQ.g13 _k10 24 x6 x3 x5 u5 m8 ut yn high.eq high.w2 q2 q7 q0 q1
     ·exact FQ.g13 _k10 25 x5 u5 u7 m8 ut yn la high.eq q2 q7 j2 q1 q9
     ·rcases splitGap53 h.q.hp (by decide) (127) with q3|q3
      ·exact _P fun z=>FQ.f6 _k4 1 x3 x4 x5 u0 lm q1 q3
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
       ·rcases step53 r (256) with q6|q6
        ·exact FQ.g13 _k10 26 x4 u5 m8 ut yn ie lm la high.w2 q1 q9 q3 q6
        ·rcases splitMultiple53 hb0 (by decide) (7) with q8|q8
         ·exact FQ.g13 _k10 27 x4 x5 u5 u7 m8 ut yn ie la high.eq q1 q9 q8
         ·exact FQ.g13 _k10 28 x3 x8 u5 m8 ut ay high.eq q2 q1 q9 q5 q6 q8
       ·rcases step53 k (255) with q6|q6
        ·exact FQ.g13 _k10 29 x3 x4 x5 u5 u7 m8 ut ya high.eq q1 q9 q5 q6
        ·exact FQ.g13 _k10 30 x5 u5 m8 ut high.eq q2 q7 j2 q1 q9 q3 q5 q6
     ·exact FQ.g13 _k10 31 x3 x5 u5 u7 m8 ut yn cm la high.eq q2 q7 q9
   ·rcases step53 b (0) with q0|q0
    ·rcases step53 r (85) with q1|q1
     ·exact _P fun z=>FQ.f6 _k4 2 x3 u0 hg lm q2 q7 q1
     ·rcases h.bucket hg with q3|⟨q3,j6⟩|⟨q3,j6⟩|⟨q3,j6⟩
      ·rcases splitGap53 h.q.hp (by decide) (42) with q5|q5
       ·exact _P fun z=>FQ.f2 _k1 1 x3 q1 q5
       ·rcases step53 a (2) with q6|q6
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q8|q8
         ·exact _P fun z=>FQ.f8 _k6 2 x8 ay high.eq q2 q7 j2 q3 q5 q8
         ·rcases splitMultiple53 hb0 (by decide) (2) with j0|j0
          ·exact _P fun z=>FQ.f9 _k7 2 x3 x8 x4 u6 u7 hg high.eq j2 q6 j0
          ·exact FQ.g13 _k11 0 x6 x8 m8 ut high.eq q2 q7 q0 q3 q5 q6 q8 j0
        ·rcases splitMultiple53 hb0 (by decide) (2) with q8|q8
         ·exact FQ.g13 _k11 1 x6 x3 x8 x4 u6 u7 m8 ut ay hg high.eq j2 q8
         ·exact FQ.g13 _k11 2 x6 x8 m8 ut ay lm high.eq q2 q7 q0 q3 q6 q8
      ·exact FQ.g13 _k11 3 x3 u7 m8 ut yn lm la high.eq q2 q7 q0 q3 j6
      ·rcases step53 a (0) with q5|q5
       ·exact FQ.g13 _k11 4 x3 m8 ut yn lm la high.eq q2 q7 q0 q3 j6 q5
       ·exact FQ.g13 _k11 5 x3 u7 m8 ut yn lm high.eq q2 q7 q0 q3 j6 q5
      ·exact FQ.g13 _k11 6 x3 u7 m8 ut yn cm lm la high.eq q2 q7 q0 j6
    ·exact _P fun z=>FQ.f4 _k2 1 x3 u5 q2 q7 q0
   ·rcases splitGap53 h.q.hp (by decide) (42) with q0|q0
    ·exact _P fun z=>FQ.f7 _k5 1 x4 x5 hg ie lm high.eq q7 q0
    ·rcases h.bucket hg with q1|⟨q1,q9⟩|⟨q1,q9⟩|⟨q1,q9⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q3|q3
      ·rcases step53 k (85) with q5|q5
       ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
        ·exact _P fun z=>FQ.f10 _k8 0 x4 x5 u6 u7 ay hg ie high.eq q7 q3 q6
        ·exact _P fun z=>FQ.f7 _k5 2 x4 x5 ie high.w5 q0 q1 q5 q6
       ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
        ·exact _P fun z=>FQ.f7 _k5 3 x2 ay hg high.eq q7 q3 q5 q6
        ·exact FQ.g13 _k11 7 x6 u5 m8 ut ay ie lm high.eq q2 q0 q1 q3 q6
      ·rcases step53 k (85) with q5|q5
       ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
        ·exact _P fun z=>FQ.f9 _k7 3 x4 x5 u6 u7 hg ie high.eq q7 q5 q6
        ·exact _P fun z=>FQ.f7 _k5 2 x4 x5 ie high.w5 q0 q1 q5 q6
       ·rcases step53 w (173) with q6|q6
        ·rcases splitMultiple53 hb0 (by decide) (2) with q8|q8
         ·exact _P fun z=>FQ.f6 _k4 3 x2 hg high.eq q7 q5 q6 q8
         ·exact FQ.g13 _k11 8 x6 x5 u5 m8 ut ya ie high.eq high.w5 q2 q1 q3 q8
        ·rcases splitGap53 h.q.hp (by decide) (43) with q8|q8
         ·exact _P fun z=>FQ.f6 _k4 4 x3 x4 x5 high.w5 q1 q6 q8
         ·rcases step53 w (174) with j0|j0
          ·rcases splitMultiple53 hb0 (by decide) (2) with j3|j3
           ·exact _P fun z=>FQ.f6 _k4 5 x2 hg high.eq q7 q5 j0 j3
           ·exact FQ.g13 _k11 9 x6 u5 m8 ut ay ie high.eq high.w5 q2 q1 q8 j0 j3
          ·rcases step53 k (86) with j3|j3
           ·rcases step53 r (89) with j4|j4
            ·exact _P fun z=>FQ.f6 _k4 6 x4 x5 ie high.w5 q1 j0 j4
            ·rcases splitGap53 h.q.hp (by decide) (44) with j1|j1
             ·exact _P fun z=>FQ.f2 _k1 2 x3 j4 j1
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with j7|j7
              ·exact _P fun z=>FQ.f10 _k8 1 x4 u6 u7 ay ie high.eq q1 j0 j3 j1 j7
              ·rcases splitMultiple53 hb0 (by decide) (2) with y0|y0
               ·exact _P fun z=>FQ.f9 _k7 4 x4 x5 u6 u7 hg ie high.eq q7 j3 y0
               ·exact _P fun z=>FQ.f7 _k5 4 x4 x5 ie high.w5 q1 j3 j1 y0
           ·rcases step53 r (89) with j4|j4
            ·exact _P fun z=>FQ.f6 _k4 6 x4 x5 ie high.w5 q1 j0 j4
            ·rcases splitGap53 h.q.hp (by decide) (44) with j1|j1
             ·exact _P fun z=>FQ.f2 _k1 2 x3 j4 j1
             ·rcases splitMultiple53 hb0 (by decide) (2) with j7|j7
              ·exact FQ.g13 _k11 10 x6 x4 x5 u6 u7 m8 ut ay hg ie high.eq q7 j7
              ·exact FQ.g13 _k11 11 x6 x5 u5 m8 ut ay ie high.eq high.w5 q2 q1 j1 j7
     ·exact FQ.g13 _k11 12 x4 x5 u5 u7 m8 ut ay ie lm high.eq q7 q1 q9
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q3|q3
      ·exact _P fun z=>FQ.f8 _k6 3 x4 ay ie lm high.eq q7 q3
      ·rcases step53 k (255) with q5|q5
       ·exact _P fun z=>FQ.f10 _k8 2 x4 x5 u6 u7 ya ie high.eq q7 q1 q3 q5
       ·rcases step53 w (513) with q6|q6
        ·exact FQ.g13 _k11 13 u5 u7 m8 ut ya ie high.eq q2 q7 q1 q9 q3 q6
        ·rcases step53 r (257) with q8|q8
         ·exact _P fun z=>FQ.f7 _k5 5 x4 x5 ie lm high.eq q1 q6 q8
         ·rcases splitGap53 h.q.hp (by decide) (128) with j0|j0
          ·exact _P fun z=>FQ.f2 _k1 3 x3 q8 j0
          ·exact FQ.g13 _k11 14 x5 u5 u7 m8 ut ay ie high.eq high.w5 q2 q1 q9 j0
     ·exact FQ.g13 _k11 15 x4 x5 u5 u7 m8 ut ay cm ie lm high.eq q7 q9
   ·rcases splitGap53 h.q.hp (by decide) (42) with q0|q0
    ·exact _P fun z=>FQ.f7 _k5 1 x4 x5 hg ie lm high.eq q7 q0
    ·rcases h.bucket hg with q1|⟨q1,q9⟩|⟨q1,q9⟩|⟨q1,q9⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q3|q3
      ·rcases step53 k (85) with q5|q5
       ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
        ·exact _P fun z=>FQ.f10 _k8 0 x4 x5 u6 u7 ay hg ie high.eq q7 q3 q6
        ·exact _P fun z=>FQ.f7 _k5 2 x4 x5 ie high.w5 q0 q1 q5 q6
       ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
        ·exact _P fun z=>FQ.f7 _k5 3 x2 ay hg high.eq q7 q3 q5 q6
        ·exact FQ.g13 _k11 7 x6 u5 m8 ut ay ie lm high.eq q2 q0 q1 q3 q6
      ·rcases step53 k (85) with q5|q5
       ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
        ·exact _P fun z=>FQ.f9 _k7 3 x4 x5 u6 u7 hg ie high.eq q7 q5 q6
        ·exact _P fun z=>FQ.f7 _k5 2 x4 x5 ie high.w5 q0 q1 q5 q6
       ·rcases step53 w (173) with q6|q6
        ·rcases splitMultiple53 hb0 (by decide) (2) with q8|q8
         ·exact _P fun z=>FQ.f6 _k4 3 x2 hg high.eq q7 q5 q6 q8
         ·exact FQ.g13 _k11 8 x6 x5 u5 m8 ut ya ie high.eq high.w5 q2 q1 q3 q8
        ·rcases splitGap53 h.q.hp (by decide) (43) with q8|q8
         ·exact _P fun z=>FQ.f6 _k4 4 x3 x4 x5 high.w5 q1 q6 q8
         ·rcases step53 w (174) with j0|j0
          ·rcases splitMultiple53 hb0 (by decide) (2) with j3|j3
           ·exact _P fun z=>FQ.f6 _k4 5 x2 hg high.eq q7 q5 j0 j3
           ·exact FQ.g13 _k11 9 x6 u5 m8 ut ay ie high.eq high.w5 q2 q1 q8 j0 j3
          ·rcases step53 k (86) with j3|j3
           ·rcases step53 r (89) with j4|j4
            ·exact _P fun z=>FQ.f6 _k4 6 x4 x5 ie high.w5 q1 j0 j4
            ·rcases splitGap53 h.q.hp (by decide) (44) with j1|j1
             ·exact _P fun z=>FQ.f2 _k1 2 x3 j4 j1
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with j7|j7
              ·exact _P fun z=>FQ.f10 _k8 1 x4 u6 u7 ay ie high.eq q1 j0 j3 j1 j7
              ·rcases splitMultiple53 hb0 (by decide) (2) with y0|y0
               ·exact _P fun z=>FQ.f9 _k7 4 x4 x5 u6 u7 hg ie high.eq q7 j3 y0
               ·exact _P fun z=>FQ.f7 _k5 4 x4 x5 ie high.w5 q1 j3 j1 y0
           ·rcases step53 r (89) with j4|j4
            ·exact _P fun z=>FQ.f6 _k4 6 x4 x5 ie high.w5 q1 j0 j4
            ·rcases splitGap53 h.q.hp (by decide) (44) with j1|j1
             ·exact _P fun z=>FQ.f2 _k1 2 x3 j4 j1
             ·rcases splitMultiple53 hb0 (by decide) (2) with j7|j7
              ·exact FQ.g13 _k11 10 x6 x4 x5 u6 u7 m8 ut ay hg ie high.eq q7 j7
              ·exact FQ.g13 _k11 11 x6 x5 u5 m8 ut ay ie high.eq high.w5 q2 q1 j1 j7
     ·exact FQ.g13 _k11 12 x4 x5 u5 u7 m8 ut ay ie lm high.eq q7 q1 q9
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q3|q3
      ·exact _P fun z=>FQ.f8 _k6 3 x4 ay ie lm high.eq q7 q3
      ·rcases step53 k (255) with q5|q5
       ·exact _P fun z=>FQ.f10 _k8 2 x4 x5 u6 u7 ya ie high.eq q7 q1 q3 q5
       ·rcases step53 w (513) with q6|q6
        ·exact FQ.g13 _k11 13 u5 u7 m8 ut ya ie high.eq q2 q7 q1 q9 q3 q6
        ·rcases step53 r (257) with q8|q8
         ·exact _P fun z=>FQ.f7 _k5 5 x4 x5 ie lm high.eq q1 q6 q8
         ·rcases splitGap53 h.q.hp (by decide) (128) with j0|j0
          ·exact _P fun z=>FQ.f2 _k1 3 x3 q8 j0
          ·exact FQ.g13 _k11 14 x5 u5 u7 m8 ut ay ie high.eq high.w5 q2 q1 q9 j0
     ·exact FQ.g13 _k11 15 x4 x5 u5 u7 m8 ut ay cm ie lm high.eq q7 q9
  ·rcases splitMultiple53 hb0 (by decide) (2) with q4|q4
   ·rcases splitGap53 h.q.hp (by decide) (51) with q0|q0
    ·exact _P fun z=>FQ.f6 _k4 7 x3 hg high.eq y4 w7 q4 q0
    ·exact FQ.g13 _k11 16 x5 u5 u7 m8 yn cm ie high.eq q2 y4 t5 q4 q0
   ·rcases h.bucket hg with q0|⟨q0,j5⟩|⟨q0,j5⟩|⟨q0,j5⟩
    ·exact FQ.g13 _k11 17 x6 x3 x5 u5 m8 yn high.eq high.w2 q2 y4 t5 q4 q0
    ·exact FQ.g13 _k11 18 x3 x5 u5 u7 m8 yn high.eq high.w2 q2 y4 t5 q0 j5
    ·rcases splitGap53 h.q.hp (by decide) (128) with q1|q1
     ·exact _P fun z=>FQ.f7 _k5 6 x3 x5 high.eq high.w2 q2 y4 q0 q1
     ·exact FQ.g13 _k11 19 x8 u5 u7 m8 yn ie high.eq q2 y4 t5 q0 j5 q1
    ·exact FQ.g13 _k11 20 x3 x5 u5 u7 m8 yn cm high.eq high.w2 q2 y4 t5 j5
theorem planE128spread1x66:EvenRules53 128 ⟨420393783,429013406,-499999900,210455547,159160025,-291614635,-209937986,5889071,49984950,50,0,5000000000,184083,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m8:=h.pay.pole.1;have x3:=h.q.he.2;have x4:=h.q.hv.1;have x6:=h.q.hc;have x8:=h.q.hi;have u6:=h.b0;have u7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with q2|q2|q2
  ·rcases h.zeros60 with ⟨q4,q7⟩|⟨q4,q7⟩|⟨q4,q7,j2,j9⟩|⟨q4,q7,j2,j9⟩|⟨q4,q7,j2,j9⟩|⟨q4,q7,j2,j9⟩|⟨q4,q7,j2,j9⟩
   ·exact FQ.g12 _k9 17 x6 x8 x4 u6 u7 un yn ay erz az q2 q4
   ·rcases step53 w (0) with q0|q0
    ·exact FQ.g12 _k9 18 x6 x8 x4 u6 m8 un yn ezr kwz q2 q0
    ·rcases splitGap53 h.q.hp (by decide) (0) with q1|q1
     ·exact FQ.g12 _k9 19 x6 x4 u6 m8 un ay ez erz kz q7 q0 q1
     ·exact FQ.g12 _k9 20 x6 x3 x8 x4 u6 u7 m8 un ay erz q7 q1
   ·rcases splitGap53 h.q.hp (by decide) (0) with q0|q0
    ·exact _P fun z=>FQ.f5 _k3 3 x3 q2 q7 j2 q0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q1|q1
     ·exact FQ.g12 _k9 21 x6 x8 u6 u7 m8 un ay ez az q2 q0 q1
     ·exact FQ.g12 _k9 22 x6 x3 x8 x4 u6 u7 m8 un q2 q0 q1
   ·rcases splitGap53 h.q.hp (by decide) (0) with q0|q0
    ·exact _P fun z=>FQ.f5 _k3 3 x3 q2 q7 j2 q0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q1|q1
     ·exact FQ.g12 _k9 21 x6 x8 u6 u7 m8 un ay ez az q2 q0 q1
     ·exact FQ.g12 _k9 22 x6 x3 x8 x4 u6 u7 m8 un q2 q0 q1
   ·rcases splitGap53 h.q.hp (by decide) (0) with q0|q0
    ·exact _P fun z=>FQ.f5 _k3 3 x3 q2 q7 j2 q0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q1|q1
     ·exact FQ.g12 _k9 21 x6 x8 u6 u7 m8 un ay ez az q2 q0 q1
     ·exact FQ.g12 _k9 22 x6 x3 x8 x4 u6 u7 m8 un q2 q0 q1
   ·rcases splitGap53 h.q.hp (by decide) (0) with q0|q0
    ·exact _P fun z=>FQ.f5 _k3 3 x3 q2 q7 j2 q0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q1|q1
     ·exact FQ.g12 _k9 21 x6 x8 u6 u7 m8 un ay ez az q2 q0 q1
     ·exact FQ.g12 _k9 22 x6 x3 x8 x4 u6 u7 m8 un q2 q0 q1
   ·rcases splitGap53 h.q.hp (by decide) (0) with q0|q0
    ·exact _P fun z=>FQ.f5 _k3 3 x3 q2 q7 j2 q0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q1|q1
     ·exact FQ.g12 _k9 21 x6 x8 u6 u7 m8 un ay ez az q2 q0 q1
     ·exact FQ.g12 _k9 22 x6 x3 x8 x4 u6 u7 m8 un q2 q0 q1
  ·exact FQ.g12 _k9 23 x6 h.q.he.1 x8 x4 u6 u7 un ut ay erz az q2
  ·exact FQ.g12 _k9 24 x6 x3 x4 u6 u7 un ut yn ez kwz q2
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m8:=h.pay.pole.1;have x3:=h.q.he.2;have x4:=h.q.hv.1;have x5:=h.q.hv.2;have x6:=h.q.hc;have x8:=h.q.hi;have u6:=h.b0;have u7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with q2|q2
  ·rcases h.vCases with q4|⟨q4,q7,j2,j9,w8,w4⟩
   ·rcases step53 k (0) with q0|q0
    ·rcases step53 i (0) with q1|q1
     ·rcases splitMultiple53 hb0 (by decide) (-1) with q3|q3
      ·exact FQ.g13 _k12 6 x6 x3 x8 h.q.hK u6 u7 m8 un yn hg q4 q3
      ·exact FQ.g13 _k12 7 x6 x4 u6 u7 m8 un ue yn hg q0 q1 q3
     ·rcases step53 k (-1) with q3|q3
      ·rcases splitMultiple53 hb0 (by decide) (-1) with q5|q5
       ·exact FQ.g13 _k12 8 x6 x3 h.q.hK u6 u7 m8 un yn hg q4 q1 q5
       ·exact _P fun z=>FQ.f7 _k5 8 x4 x5 u6 u7 re ie q3 q5
      ·rcases splitGap53 h.q.hp (by decide) (0) with q5|q5
       ·rcases splitMultiple53 hb0 (by decide) (0) with q6|q6
        ·exact FQ.g13 _k12 9 x6 x3 u6 un ut yn hg q4 q1 q3 q5 q6
        ·exact _P fun z=>FQ.f5 _k3 4 x4 x5 hw q0 q6
       ·exact FQ.g13 _k12 10 x6 x3 x4 x5 u6 u7 un ut yn hg q0 q5
    ·rcases splitGap53 h.q.hp (by decide) (0) with q1|q1
     ·rcases splitMultiple53 hb0 (by decide) (0) with q3|q3
      ·exact FQ.g13 _k12 11 x6 x3 x8 u6 un ut yn hg q4 q0 q1 q3
      ·exact _P fun z=>FQ.f5 _k3 0 x4 x5 hw q2 q3
     ·rcases step53 k (1) with q3|q3
      ·rcases step53 w (3) with q5|q5
       ·rcases step53 i (0) with q6|q6
        ·exact FQ.g13 _k12 12 x6 x3 x4 u6 u7 un ut yn hg q1 q3 q6
        ·exact FQ.g13 _k12 13 x6 x3 u6 un ut yn hg q4 q0 q1 q5 q6
       ·rcases step53 r (3) with q6|q6
        ·exact FQ.g13 _k12 14 x6 x3 u6 un ut yn hg hw q4 q0 q5 q6
        ·rcases splitGap53 h.q.hp (by decide) (1) with q8|q8
         ·exact _P fun z=>FQ.f2 _k1 4 x3 q6 q8
         ·exact FQ.g13 _k12 15 x6 x3 x4 x5 u6 u7 un ut yn hg q3 q8
      ·rcases splitGap53 h.q.hp (by decide) (1) with q5|q5
       ·exact FQ.g13 _k12 16 x6 x3 x8 u6 un ut yn hg hw q4 q3 q5
       ·exact FQ.g13 _k12 17 x6 x3 u6 u7 un ut yn hg hw q2 q4 q5
   ·rcases splitMultiple53 hb0 (by decide) (0) with q0|q0
    ·rcases step53 w (-1) with q1|q1
     ·rcases step53 k (1) with q3|q3
      ·exact FQ.g13 _k12 18 x6 x3 x8 u6 m8 un yn hg q4 j2 j9 q3
      ·exact FQ.g13 _k12 19 x6 x3 x8 u6 m8 un yn hg q4 j2 q1 q3
     ·rcases splitGap53 h.q.hp (by decide) (0) with q3|q3
      ·exact _P fun z=>FQ.f4 _k2 0 x3 j9 q0 q1 q3
      ·exact FQ.g13 _k12 20 x6 x3 x5 u6 u7 m8 un yn hg q2 q4 q3
    ·exact _P fun z=>FQ.f5 _k3 1 x5 hw q2 q4 q0
  ·rcases splitGap53 h.q.hp (by decide) (0) with q4|q4
   ·rcases splitMultiple53 hb0 (by decide) (0) with q0|q0
    ·exact FQ.g13 _k12 21 x6 x3 x8 u6 un ut uv yn hg q2 q4 q0
    ·exact FQ.g13 _k12 22 x6 x3 x8 u6 un ut uv yn hg hw q4 q0
   ·rcases step53 k (3) with q0|q0
    ·rcases h.vCases with q1|⟨q1,q9,j8,y1,o9,t3⟩
     ·exact FQ.g13 _k12 23 x6 x3 x8 u6 u7 un ut yn hg hw q2 q1
     ·rcases splitMultiple53 hb0 (by decide) (0) with q3|q3
      ·exact FQ.g13 _k12 24 x6 x3 x8 u6 m8 un yn hg q2 q1 y1 q3
      ·exact _P fun z=>FQ.f5 _k3 2 x5 hw q0 q1 q3
    ·rcases splitGap53 h.q.hp (by decide) (1) with q1|q1
     ·rcases splitMultiple53 hb0 (by decide) (0) with q3|q3
      ·exact FQ.g13 _k12 25 x6 x3 x8 u6 un ut uv yn hg q0 q1 q3
      ·exact FQ.g13 _k12 26 x6 x3 x8 u6 un ut uv yn hg hw q1 q3
     ·rcases step53 k (4) with q3|q3
      ·rcases h.vCases with q5|⟨q5,t9,w6,w3,m4,m1⟩
       ·exact FQ.g13 _k12 27 x6 x3 x8 u6 u7 un ut yn hg hw q0 q5
       ·exact FQ.g13 _k12 28 x6 x3 x8 u6 m8 un yn hg q1 q3 q5 w3
      ·rcases splitGap53 h.q.hp (by decide) (2) with q5|q5
       ·exact FQ.g13 _k12 29 x6 x3 x8 u6 un ut uv yn hg hw q3 q5
       ·exact FQ.g13 _k12 30 x6 x3 x8 u6 u7 un ut uv yn hg hw q5
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m8:=h.pay.pole.1;have x3:=h.q.he.2;have x4:=h.q.hv.1;have x5:=h.q.hv.2;have x6:=h.q.hc;have x8:=h.q.hi;have u6:=h.b0;have u7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitMultiple53 hb0 (by decide) (2) with q2|q2
  ·rcases splitGap53 h.q.hp (by decide) (50) with q4|q4
   ·exact _P fun z=>FQ.f9 _k7 0 x3 x4 x5 h.q.ha u6 u7 hg high.eq q2 q4
   ·exact FQ.g13 _k12 31 x3 x8 x4 u6 u7 un ut yn cm hg q2 q4
  ·rcases h.bucket hg with q4|⟨q4,q7⟩|⟨q4,q7⟩|⟨q4,q7⟩
   ·rcases h.mains60 high.toHigh53 with ⟨q0,j5⟩|⟨q0,j5,t2,w0⟩|⟨q0,j5,t2,w0⟩|⟨q0,j5,t2,w0,w9⟩|⟨q0,j5,t2,w0,w9⟩
    ·exact FQ.g13 _k13 0 x6 x3 x8 u6 un uv ay high.eq high.w2 high.w5 q2 q4 q0
    ·exact FQ.g13 _k13 1 x6 x8 u6 m8 un yn lm high.eq high.w2 q2 q4 j5 t2
    ·rcases h.vCases with q1|⟨q1,q9,j8,y1,o9,t3⟩
     ·exact FQ.g13 _k13 2 x6 x3 x8 u6 m8 un ay lm high.eq high.w5 q2 q4 q1
     ·exact _P fun z=>FQ.f6 _k4 8 x3 x8 high.w2 t2 q1 q9
    ·rcases h.vCases with q1|⟨q1,q9,j8,y1,o9,t3⟩
     ·exact FQ.g13 _k13 3 x6 x3 u6 m8 un ay lm high.eq high.w5 q2 q4 t2 q1
     ·exact _P fun z=>FQ.f6 _k4 10 ie high.w2 j5 q1 q9
    ·rcases h.vCases with q1|⟨q1,q9,j8,y1,o9,t3⟩
     ·exact FQ.g13 _k13 3 x6 x3 u6 m8 un ay lm high.eq high.w5 q2 q4 t2 q1
     ·exact _P fun z=>FQ.f6 _k4 10 ie high.w2 j5 q1 q9
   ·exact FQ.g13 _k13 4 x3 x4 h.q.ha u6 u7 un ut yn lm high.eq high.w2 q4 q7
   ·rcases splitGap53 h.q.hp (by decide) (127) with q0|q0
    ·exact _P fun z=>FQ.f6 _k4 1 x3 x4 x5 h.q.ha lm q4 q0
    ·rcases h.vCases with q1|⟨q1,q9,j8,y1,o9,t3⟩
     ·rcases h.highCash64 high.toHigh53 with ⟨q3,j6⟩|q3|⟨q3,j6,t0,w1⟩|⟨q3,j6,t0,w1⟩
      ·exact FQ.g13 _k13 5 x3 x8 u6 u7 un ay lm high.eq q4 q7 q0 q1 q3
      ·rcases splitMultiple53 hb0 (by decide) (7) with q5|q5
       ·exact FQ.g13 _k13 6 x3 x4 x5 h.q.ha u6 u7 un ut yn high.eq q4 q7 q5
       ·rcases h.mains60 high.toHigh53 with ⟨q6,y2⟩|⟨q6,y2,t4,t6⟩|⟨q6,y2,t4,t6⟩|⟨q6,y2,t4,t6,m0⟩|⟨q6,y2,t4,t6,m0⟩
        ·exact FQ.g13 _k13 7 x8 u6 u7 un yn high.eq q4 q7 q0 q1 q3 q5 q6
        ·rcases step53 r (256) with q8|q8
         ·exact FQ.g13 _k13 8 x8 x4 u6 m8 un yn high.w2 q4 q7 q0 q5 q8
         ·exact FQ.g13 _k13 9 x3 x8 u6 m8 un yn high.eq q4 q7 q1 q3 q5 q8
        ·rcases step53 k (256) with q8|q8
         ·exact _P fun z=>FQ.f9 _k7 5 x4 u6 u7 high.eq q4 q0 q3 q5 y2 q8
         ·exact FQ.g13 _k13 10 x8 u6 m8 un yn high.eq q4 q7 q0 q1 q3 y2 q8
        ·exact _P fun z=>FQ.f7 _k5 9 x4 ie lm high.eq q3 y2
        ·exact _P fun z=>FQ.f7 _k5 9 x4 ie lm high.eq q3 y2
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
       ·exact _P fun z=>FQ.f2 _k1 0 ay j6 q5
       ·rcases splitMultiple53 hb0 (by decide) (7) with q6|q6
        ·exact FQ.g13 _k13 11 x3 x4 x5 u6 u7 m8 un high.eq q4 q7 j6 q5 q6
        ·exact FQ.g13 _k13 12 u6 u7 m8 un ie high.eq q4 q7 q1 j6 t0 q5 q6
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
       ·exact _P fun z=>FQ.f2 _k1 0 ay j6 q5
       ·rcases step53 i (0) with q6|q6
        ·rcases step53 k (256) with q8|q8
         ·exact _P fun z=>FQ.f9 _k7 6 x3 x4 u6 u7 high.eq q4 j6 t0 q6 q8
         ·rcases splitGap53 h.q.hp (by decide) (128) with j0|j0
          ·exact _P fun z=>FQ.f5 _k3 5 x3 lm q4 j6 q6 j0
          ·rcases step53 w (514) with j3|j3
           ·exact FQ.g13 _k13 13 x3 x8 u6 m8 un ay high.eq q4 q7 q1 q8 j0 j3
           ·exact FQ.g13 _k13 14 x3 u6 u7 m8 un ay high.eq high.w5 q4 q7 q1 q6 j3
        ·rcases step53 w (513) with q8|q8
         ·rcases splitMultiple53 hb0 (by decide) (7) with j0|j0
          ·exact _P fun z=>FQ.f9 _k7 7 x3 x4 u6 u7 high.eq q4 t0 q6 q8 j0
          ·exact FQ.g13 _k13 15 u6 m8 un ie q4 q7 q0 q1 q5 q6 q8 j0
         ·rcases step53 k (255) with j0|j0
          ·exact _P fun z=>FQ.f5 _k3 6 x4 x5 u6 u7 q8 j0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with j3|j3
           ·exact _P fun z=>FQ.f8 _k6 4 x4 x5 ay ie lm high.eq q4 q8 j3
           ·rcases splitGap53 h.q.hp (by decide) (128) with j4|j4
            ·exact _P fun z=>FQ.f7 _k5 10 x3 x4 x5 ya lm q4 j3 j4
            ·rcases step53 w (515) with j1|j1
             ·exact FQ.g13 _k13 16 x3 u6 m8 un ay high.eq q4 q7 q1 q6 j0 j4 j1
             ·exact FQ.g13 _k13 17 x3 x4 x5 u6 u7 m8 un ay high.eq high.w5 q4 q7 j1
     ·rcases splitGap53 h.q.hp (by decide) (128) with q3|q3
      ·exact _P fun z=>FQ.f7 _k5 11 x3 x5 high.eq high.w2 q4 q1 q9 q3
      ·exact FQ.g13 _k13 18 x3 x8 u6 u7 m8 un yn high.eq q4 q7 q1 q9 q3
   ·exact FQ.g13 _k13 19 x3 x4 u6 u7 un ut yn cm lm la high.eq high.w2 q7
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsBranchE128Cert0x66
section ProofsBranchE256Cert0x66
namespace ProximityPrize.SubmissionBinaryLower
namespace _F108_1
open ProximityPrize.SubmissionBinaryLower.FQ.S
def hJ:=a (a v3 v8) (m 2 v6)
def hK:=a (a (a (a (a (a (a (a (m 500000450 (s v0 v1)) (m 405834477 v1)) (m (-499999900) v2)) (m 209798571 v3)) (m 158458578 (s v4 v5))) (m (-293101492) v6)) (m (-209813294) (s v7 v5))) (m 6888769 (s (a (s v8 v9) (m 2 v10)) (m 2 v5)))) (m 51471560 v11)
def hL:=a (a (a (a (a (a (a (a (m 209198476 (s v0 v1)) (m 134746785 v1)) (m (-249929761) v2)) (m 83484739 v3)) (m 62609566 (s v4 v5))) (m (-135876713) v6)) (m (-83455838) (s v7 v5))) (m 7869063 (s (a (s v8 v9) (m 2 v10)) (m 2 v5)))) (m 20817971 v11)
def hM:=m 2 (a (s v3 v4) v7)
def hN:=a (a v2 v6) (m 2 v4)
def hO:=s (s (m 3 v4) (m 2 v13)) v6
def hP:=a (s (s v7 v4) v8) (m 2 v6)
def hQ:=a (a v3 v7) (m 2 v5)
def hR:=a (s (s v4 v2) v5) (m 2 v3)
def hS:=s (a (m 3 v6) v2) (m 2 v0)
def hT:=a z0 z1
def hU:=s (a (a (s (m 2 v4) v7) z1) v6) v8
def hV:=s (s v2 v7) v3
def hW:=s (s v0 v3) v1
def hX:=m 16 (a (k 16) z1)
def hY:=m 16 (a (k 17) z1)
def hZ:=a (s (s v2 v0) v3) (m 2 v1)
def i0:=a (s (s v5 v3) v6) (m 2 v4)
def i1:=a (s (m 4 v2) (m 3 v0)) v1
def i2:=m 2 (a z1 z1)
def i3:=s (s (m 3 v0) (m 2 v5)) v1
def i4:=m 4 (a (k 42) z1)
def i5:=m 5000000000 v10
def i6:=m 2 (a (s v3 v4) v6)
def i7:=a (a v0 v4) (m 2 v2)
def i8:=a (m 3 (s v5 v0)) v3
def i9:=s (m 3 v2) (m 2 v7)
def ia:=s (m 3 v3) (m 2 v8)
def ib:=m 16 (a (k 18) z1)
def ic:=m 16 (a (k 23) z1)
def ie:=m 16 (a (k 20) z1)
def ig:=m 16 (a (k 19) z1)
def ih:=s v8 v9
def ii:=m 4 (a (k 27) z1)
def bH:=T (a hL i5) z0
def f:=L z0 v11
def z:=L z0 v2
def c:=L v1 v0
def l:=L i1 (s (m 2 v3) v7)
def b:=L z0 v5
def o:=L z0 ih
def w:=L v8 (a z1 ih)
def cl:=L (a (a v6 v0) v2) z1
def bA:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def cc:=L (s (m 2 v7) (m 2 v0)) v8
def bl:=E (a (s v3 v4) v7) z0
def bT:=L (k 2) v10
def dG:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def e:=L z0 v1
def g:=L z0 v10
def fm:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def br:=L v6 z0
def ed:=L v3 (s v8 (m 2 v7))
def bJ:=L hT v6
def fN:=L (a v2 (m 3 v5)) v8
def dd:=L (a (s v8 (m 2 v7)) z1) v3
def el:=L (a v4 (m 2 v7)) (m 2 v8)
def cf:=L v2 z1
def en:=E (a (s v0 v1) v3) z0
def gn:=L (a (s v4 (m 2 v3)) z1) v0
def gr:=L (a v1 (m 2 v3)) (m 2 v4)
def gA:=L (s (a v0 v3) v2) (m 2 z0)
def gF:=L hT v2
def gO:=L v1 (k 2)
def gX:=L (m 2 hT) (s (a v0 v3) v2)
def q:=L z0 v0
def dj:=L ih (m 2 z1)
def hl:=L (a (k 2) z1) v4
def h:=L v6 z1
def ch:=L i2 ih
def bL:=L z0 v6
def N:=L (a v0 v2) z1
def A:=L (m 2 v5) v10
def i:=L (k 256) v12
def eB:=L v12 hM
def eC:=L z0 (a (a v3 v7) v0)
def eD:=L hM (n v12)
def t:=T (a (a (a hL (m 106042699 v6)) i5) (m 50 v13)) z0
def eE:=L (n v0) v3
def dk:=L (a v2 v5) z1
def B:=L v12 v13
def dl:=L hM (u v12 (-1))
def hu:=L (a v6 v5) (a v4 v0)
def b5:=L (a v0 v2) v6
def eF:=L v7 (n z1)
def dS:=L (u v12 0) hM
def eG:=L v6 v4
def ci:=L hM (u v12 0)
def j:=L v2 z0
def hv:=L (a (n z1) z1) v7
def b2:=E v2 z1
def eH:=L v7 (a v4 v0)
def eI:=L (u v12 1) hM
def cj:=L z0 v8
def b6:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v8) v0)
def d:=E v7 (s (a (m 2 v13) v8) v4)
def bn:=L hM (u v12 2)
def hw:=L hO (m 2 (k 51))
def bo:=L v0 z0
def bM:=L z0 v7
def dm:=L i1 (s (m 2 v3) v6)
def eJ:=L (k 256) v8
def dT:=L v8 v9
def dU:=L (a v0 v2) v5
def dV:=E v6 (s (a (m 2 v9) v7) v4)
def eK:=L (s (s (m 3 v4) (m 2 v9)) v5) (m 2 (k 51))
def ck:=L hT v0
def hx:=L hQ (m 4 (k 38))
def D:=L (s v13 v12) v11
def eL:=L (m 4 (a (k 38) z1)) hJ
def cH:=L v12 (m 16 (k 16))
def eM:=L v5 z1
def hy:=L i6 (u v8 2)
def eN:=L hX v8
def hz:=L (m 2 (a (k 51) z1)) hO
def hA:=L hJ (m 4 (k 39))
def hB:=L (m 4 (a (k 39) z1)) hJ
def cm:=L hX v12
def hC:=L hP (m 4 (k 27))
def hD:=L ii hP
def dn:=L v12 (m 16 (k 17))
def hE:=L ii (a (s (s v6 v4) v7) (m 2 v5))
def hF:=L hQ (m 4 (k 42))
def eO:=L hY v8
def dW:=L (m 2 (a (s v0 v1) v3)) (u v5 2)
def hG:=L ii (a (s (s v3 v1) v4) (m 2 v2))
def hH:=L i4 i7
def hI:=L v5 (m 16 (k 17))
def eP:=L hY v12
def x:=G (m 2 (s (m 3 v4) (m 2 v13))) (a (m 3 (s v8 v0)) v6)
def bc:=L (m 5 v7) (a (a (s (a (m 4 v13) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def J:=L (u v12 3) hM
def y:=E v13 v12
def dp:=L z0 (s (a (s (m 2 v4) v7) v6) v8)
def cd:=L hS hU
def dE:=L (k 2) hS
def eQ:=L z0 v3
def eR:=L (k 256) v6
def e1:=L v6 v7
def bb:=L (a v0 v1) v3
def bh:=G (m 2 i9) i8
def bk:=L (s (a (a (s (m 2 v2) v4) z1) v3) v5) z0
def eS:=L v4 (k 342)
def bw:=E v4 (s (a (m 2 v7) v5) v2)
def bq:=E v7 v6
def eT:=L (s i9 v3) (m 2 (k 2))
def bS:=L v3 z0
def eU:=L (a (k 342) z1) v4
def e2:=L v6 (m 16 (k 16))
def dF:=L z0 v4
def U:=L (a v0 v1) v4
def V:=G (m 2 ia) (a (m 3 (s v6 v0)) v4)
def W:=E v5 (s (a (m 2 v8) v6) v3)
def b0:=L (u v7 3) (m 2 (a (s v2 v3) v5))
def M:=E v8 v7
def bx:=L (s (a (a (s (m 2 v3) v5) z1) v4) v6) z0
def eV:=L hX v7
def eW:=L hN (m 4 (k 57))
def ce:=L hO (m 2 (k 2))
def eX:=L (m 4 (a (k 57) z1)) hJ
def bI:=L v4 z0
def eY:=L (s (s v3 v8) v4) (m 2 (n (k 48)))
def eZ:=L hN (m 4 (k 61))
def f0:=L hV (m 2 (n (k 48)))
def f1:=L v6 (m 16 (k 18))
def d7:=L (s (s (a (m 5 (a (a (s (m 8 v2) (m 4 v5)) v6) v4)) (m 35 v4)) (k 25)) (m 21 v0)) v9
def e3:=L (s ia v4) (m 2 (k 2))
def e4:=L ib v7
def f2:=L v9 (k 1988)
def f3:=L v2 (k 253)
def f4:=L (a (k 253) z1) v3
def e5:=L v12 (m 16 (k 19))
def f5:=L hV (m 2 (n (k 53)))
def e6:=L v6 (m 16 (k 20))
def f6:=L (s (s v3 v8) v4) (m 2 (n (k 56)))
def f7:=L hN (m 4 (k 71))
def f8:=L hV (m 2 (n (k 56)))
def f9:=L v6 (m 16 (k 21))
def e7:=L (m 16 (a (k 21) z1)) v7
def fa:=L v2 (k 293)
def fb:=L (a (k 293) z1) v3
def e8:=L v12 (m 16 (k 22))
def fc:=L (m 16 (a (k 22) z1)) v7
def fd:=L hN (m 4 (k 77))
def fe:=L (m 4 (a (k 77) z1)) hJ
def ff:=L v12 (m 16 (k 23))
def fg:=L (s (s v3 v8) v4) (m 2 (n (k 64)))
def fh:=L hN (m 4 (k 81))
def fi:=L hV (m 2 (n (k 64)))
def e9:=L v6 (m 16 (k 24))
def ea:=L (m 16 (a (k 24) z1)) v7
def fj:=L v9 (k 2628)
def fk:=L v2 (k 333)
def fl:=L (a (k 333) z1) v3
def fo:=L v12 (m 16 (k 25))
def fp:=L (m 16 (a (k 25) z1)) v12
def cA:=L v2 v3
def d8:=L (s (s (m 3 v0) (m 2 v3)) v1) (m 2 (k 2))
def fq:=L ic v2
def fr:=L (m 2 (a (n (k 64)) z1)) hW
def fs:=L ie v2
def ft:=L (m 2 (a (n (k 56)) z1)) hW
def fu:=L ig v2
def fv:=L (m 2 (a (n (k 53)) z1)) hW
def fw:=L hY v2
def fx:=L (m 2 (a (n (k 48)) z1)) hW
def fy:=L (k 256) v7
def dH:=L hT v4
def fz:=L hN (m 4 (k 54))
def d9:=L hS z1
def eb:=L (m 4 (a (k 54) z1)) hJ
def dI:=L v3 (a z1 (s v3 v4))
def ec:=L v5 v6
def fA:=E v2 (s (a (m 2 v6) v3) v0)
def dJ:=L (s (a (a (s (m 2 v0) v2) z1) v1) v3) z0
def dK:=L (s v3 v4) (m 2 z1)
def bU:=L hT v1
def fB:=L hX v5
def fC:=L hZ (m 4 (k 45))
def b4:=L (a v0 v1) z1
def ee:=G (m 2 (s (m 3 v2) (m 2 v6))) i8
def ef:=E v4 (s (a (m 2 v6) v5) v2)
def fD:=L v4 (k 364)
def fE:=L (m 4 (a (k 45) z1)) hR
def fF:=L v5 (a z1 (s v5 v6))
def fG:=E v4 (s (a (m 2 v8) v5) v2)
def da:=L (m 5 v4) (a (a (s (a (m 4 v8) (m 4 v2)) (m 2 v3)) (m 5 v0)) (k 2))
def fH:=L (s v5 v6) (m 2 z1)
def fI:=L (a (k 364) z1) v4
def fJ:=L v7 (m 16 (k 17))
def fK:=L hY v7
def fL:=L v2 (k 239)
def db:=L hO (m 2 z1)
def fM:=L (a (k 239) z1) v3
def eg:=L v12 (m 16 (k 18))
def fO:=L hV (m 2 (n (k 51)))
def fP:=L v6 (m 16 (k 19))
def eh:=L v4 v5
def dc:=E v2 (s (a (m 2 v5) v3) v0)
def ei:=L i3 (m 2 z1)
def fQ:=L ig v4
def fR:=L hZ (m 4 (k 53))
def fS:=L (m 4 (a (k 53) z1)) i0
def fT:=L hN (m 4 (k 68))
def fU:=L (m 4 (a (k 53) z1)) hR
def ej:=L (s ia v4) (m 2 z1)
def ek:=L ie v7
def fV:=L v9 (k 2187)
def fW:=L v2 (k 279)
def fX:=L (a (k 279) z1) v3
def fY:=L v12 (m 16 (k 21))
def fZ:=L hN (m 4 (k 74))
def g0:=L (m 4 (a (k 74) z1)) hJ
def g1:=L (m 16 (a (k 22) z1)) v4
def g2:=L hZ (m 4 (k 61))
def g3:=L (m 4 (a (k 61) z1)) i0
def g4:=L hN (m 4 (k 78))
def g5:=L (m 4 (a (k 61) z1)) hR
def g6:=L v6 (m 16 (k 23))
def g7:=L ic v7
def g8:=L v9 (k 2507)
def em:=L hT v3
def g9:=L ic v6
def ga:=L v4 (k 513)
def gb:=L (s i9 v3) (m 2 z1)
def gc:=L (a (k 513) z1) v4
def gd:=L (m 16 (a (k 24) z1)) v12
def gf:=L (s (s (m 3 v0) (m 2 v3)) v1) (m 2 z1)
def gg:=L ib v2
def gh:=L (m 2 (a (n (k 51)) z1)) hW
def gi:=L i2 i3
def gj:=L (m 2 (a (k 2) z1)) i3
def gk:=L hP (m 4 (k 41))
def dL:=L (s v5 v6) v5
def dM:=G (m 2 (s (m 3 v2) (m 2 v8))) i8
def dN:=L i2 (s v5 v6)
def gl:=L (m 4 (a (k 41) z1)) hR
def dO:=L v7 (m 16 (k 16))
def dP:=L hP (m 4 (k 42))
def de:=L v3 z1
def dQ:=L i4 hR
def df:=L ih v8
def eo:=L (s (s v4 v13) v6) (m 2 (n (k 45)))
def gm:=L hJ (m 4 (k 58))
def go:=L (m 4 (a (k 58) z1)) hJ
def gp:=L (m 2 (a (n (k 45)) z1)) (s (s v4 v13) v6)
def dg:=E v13 (m 2 v12)
def dh:=E v11 v13
def I:=E v13 (m 3 v12)
def bm:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def gq:=L hU hS
def ep:=L hM (u v12 7)
def bV:=L (u v12 8) hM
def er:=L hU z0
def di:=L (m 4 v12) v11
def bz:=E v8 z1
def gs:=L hP (m 4 (k 25))
def gu:=E v3 (s (a (m 2 v6) v4) v1)
def gv:=E v4 z1
def gw:=L (k 4) (s (m 2 v0) v3)
def es:=L (m 4 (a (k 25) z1)) (a (s (s v3 v1) v4) (m 2 v2))
def gx:=L i7 (m 4 (k 40))
def gy:=L (m 4 (a (k 40) z1)) i7
def gz:=L v5 (m 16 (k 16))
def bK:=T (a hK i5) z0
def et:=L (m 2 v2) (a v3 v0)
def cg:=L v1 z0
def r:=T (a (a (a hK (m 50 v6)) i5) (m 107687 v13)) z0
def eu:=L v7 z0
def ev:=L v5 (a v3 v0)
def gB:=L z1 v4
def gC:=L v1 z1
def gD:=L (k 4) (s (m 2 v0) v2)
def gE:=L (a (n z1) z1) v2
def gG:=L (s (a v0 v2) v1) (m 2 z0)
def gH:=L (m 2 hT) (s (a v3 v7) v6)
def gI:=L i1 (s (m 2 v3) v4)
def ew:=L hT v7
def gJ:=L v5 v4
def gK:=L v3 (n z1)
def gL:=L (u v7 0) i6
def gM:=L (a (n z1) z1) v3
def gN:=L hJ (m 4 (k 38))
def ey:=L (k 2) v0
def ez:=L v8 z1
def dR:=L (k 2) v8
def gP:=L i4 hP
def gQ:=L hJ (m 4 (k 55))
def gR:=L (m 5 v4) (a (a (s (a (m 4 v7) (m 4 v2)) (m 2 v3)) (m 5 v0)) (k 2))
def gS:=L (k 2) (s (a (m 3 v3) v1) (m 2 v0))
def gT:=L (k 2) v5
def gU:=L (k 2) (s (a (m 3 v3) v2) (m 2 v0))
def gV:=L hJ (m 4 (k 54))
def gW:=L (s v6 v7) v6
def gY:=G (m 2 (s (m 3 v3) (m 2 v9))) (a (m 3 (s v6 v0)) v4)
def gZ:=L (m 5 v5) (a (a (s (a (m 4 v9) (m 4 v3)) (m 2 v4)) (m 5 v0)) (k 2))
def h0:=L (u v8 3) (m 2 (a (s v2 v3) v5))
def h1:=E v9 v8
def h2:=L i2 (s v6 v7)
def h3:=L i4 i0
def h4:=L hN (m 4 (k 55))
def bW:=L hO (m 2 z0)
def cB:=G (m 2 (s (m 3 v4) (m 2 v9))) (a (m 3 (s v7 v0)) v5)
def cC:=L (a v5 v1) (a (a (s (s (a (s (m 2 v3) v6) (m 3 v0)) (m 4 v2)) v1) v7) v0)
def cD:=E v9 (m 3 v8)
def cE:=L (u v8 8) i6
def cF:=L (k 2) (s (a (m 3 v5) v2) (m 2 v0))
def h5:=L hQ (m 4 (k 128))
def cG:=L (m 2 v13) (m 3 v11)
def h6:=L (m 4 (a (k 128) z1)) hJ
def h7:=L hQ (m 4 (k 136))
def h8:=L (m 4 (a (k 136) z1)) hJ
def h9:=L hQ (m 4 (k 144))
def ha:=L (m 4 (a (k 144) z1)) hJ
def hb:=L ib v8
def hc:=L hQ (m 4 (k 152))
def hd:=L (m 4 (a (k 152) z1)) hJ
def he:=L ig v8
def hf:=L hQ (m 4 (k 160))
def hg:=L (m 4 (a (k 160) z1)) hJ
def hh:=L v12 (m 16 (k 20))
def hi:=L ie v12
def hj:=L (k 2) (s (a (m 3 v2) v1) (m 2 v0))
def hk:=L (m 2 hT) hO
def hm:=L v0 (a z1 (s v0 v1))
def hn:=L (s v0 v1) (m 2 z0)
def ho:=G (m 2 (s (m 3 v1) (m 2 v4))) (a (m 3 (s v3 v0)) v2)
def hp:=L (k 2) v3
def hq:=L (s (s (m 3 v1) (m 2 v4)) v2) (m 2 z1)
def eA:=L (m 2 hT) ih
def hr:=L hM (u v12 8)
def hs:=L i2 hO
def ht:=L (u v12 9) hM
def b1:Int:=225463068
def b3:Int:=629395713
def b7:Int:=250454217
def b8:Int:=30082665228
def b9:Int:=41332614
def ba:Int:=51471560
def bd:Int:=10031476252
def be:Int:=30648876
def bf:Int:=308829360
def bg:Int:=41635942
def bi:Int:=15738126
def bj:Int:=5108146
def bp:Int:=30094428756
def bs:Int:=208604070
def bt:Int:=208646069
def bu:Int:=5013777538
def bv:Int:=6888769
def bB:Int:=10216292
def bC:Int:=107687
def bD:Int:=124907826
def bE:Int:=41634742
def bF:Int:=47214378
def bG:Int:=526745173
def bN:Int:=20817971
def bO:Int:=5015738126
def bP:Int:=564995838
def bQ:Int:=7869063
def bR:Int:=79229289
def bX:Int:=13777538
def bY:Int:=215374
def bZ:Int:=265547717
def ca:Int:=3163818
def cb:Int:=78690630
def cn:Int:=10027555076
def co:Int:=102943120
def cp:Int:=112731534
def cq:Int:=15041332614
def cr:Int:=20073168796
def cs:Int:=20666307
def ct:Int:=208179710
def cu:Int:=41332164
def cv:Int:=419611865
def cw:Int:=50137775380
def cx:Int:=50157381260
def cy:Int:=514715600
def cz:Int:=69534690
def cI:=-41638642
def cJ:Int:=10065132254
def cK:Int:=1257209517
def cL:Int:=1499999700
def cM:Int:=15047214378
def cN:Int:=15324438
def cO:Int:=1883220202
def cP:Int:=196255929
def cQ:Int:=2189435745
def cR:Int:=223355073
def cS:Int:=23607189
def cT:Int:=250367514
def cU:Int:=282497919
def cV:Int:=293101442
def cW:Int:=318143028
def cX:Int:=419069839
def cY:Int:=42811257
def cZ:Int:=446710146
def d0:Int:=470951858
def d1:Int:=4966937
def d2:Int:=62453913
def d3:Int:=629439882
def d4:Int:=68887690
def d5:Int:=751147096
def d6:Int:=75586775
def dq:=-531095434
def dr:Int:=102738878
def ds:Int:=148903382
def dt:Int:=1575738028
def du:Int:=1758608652
def dv:Int:=179004084
def dw:Int:=2517671190
def dx:Int:=267061568
def dy:Int:=294581036
def dz:Int:=375771780
def dA:Int:=417423695
def dB:Int:=449674412
def dC:Int:=586202884
def dD:Int:=60188857512
def dX:=-103997726
def dY:=-1624564144
def dZ:=-208803522
def e0:=-336822578
@[reducible] def c0:List FQ.C:=[p [bo,ey] [1,1]]
@[reducible] def c1:List FQ.C:=[p [hm,ey,hn] [1,1,1]]
@[reducible] def c2:List FQ.C:=[p [gC,gD,gE,gG] [2,1,3,2],p [cf,cg,hj,ck] [3,1,1,2]]
@[reducible] def c3:List FQ.C:=[p [en,gF,gO,gX] [1,1,1,1],p [e,cA,d8,fq,fr] [2,1,1,1,3],p [e,cA,d8,fs,ft] [2,1,1,1,3],p [e,cA,d8,fu,fv] [2,1,1,1,3],p [e,cA,d8,fw,fx] [2,1,1,1,3],p [cA,bU,gf,gg,gh] [1,2,1,1,3],p [de,c,j,gU,bU] [3,2,1,1,2]]
@[reducible] def c4:List FQ.C:=[p [cf,en,gn,gr,gA] [1,1,2,1,1],p [z,e,gI,dH,bo,bS] [4,1,1,1,3,2],p [cf,ho,hp,hq,bo] [1,1,3,2,3]]
@[reducible] def c5:List FQ.C:=[p [cf,dW,hG,hH,hI] [8,1,2,2,2],p [eh,dc,bU,ei,fQ,fR] [2,-3,4,2,2,3],p [eh,dc,bU,ei,g1,g2] [2,-3,4,2,2,3],p [dI,dc,dJ,dK,bU,gi] [2,1,1,2,2,1],p [e,dI,dc,dJ,dK,gj] [2,2,1,1,2,1],p [cf,dW,es,gy,gz] [8,1,2,2,2]]
@[reducible] def c6:List FQ.C:=[p [dI,ec,fA,dJ,dK,bU,fB,fC] [4,2,-1,2,4,8,2,3],p [e,b4,bb,ee,ef,bk,fD,fE] [9,5,4,3,6,5,1,2],p [cf,ec,gu,gv,gw,dW,es,gx] [2,2,-1,-6,2,1,3,2],p [e,bb,ee,ef,eM,bk] [3,3,1,2,1,2]]
@[reducible] def c7:List FQ.C:=[p [eQ,e,eR,e1,bb,bh,bk,eS] [1,3,4,4,3,1,3,3],p [e,bb,bh,bw,bq,eT,bS,eU,e2] [3,3,1,3,4,1,3,3,4],p [e,bb,bh,bw,bq,bk,bS,f0,f1] [6,6,2,3,1,3,4,3,1],p [e,bb,bh,bw,bq,bk,bS,f5,e6] [6,6,2,3,1,3,4,3,1],p [e,bb,bh,bw,bq,bk,bS,f8,f9] [6,6,2,3,1,3,4,3,1],p [e,bb,bh,bw,bq,bk,bS,fi,e9] [6,6,2,3,1,3,4,3,1],p [e,b4,bb,bh,bw,bq,bk,fO,fP] [6,4,2,2,3,1,3,3,1],p [e,b4,bb,bh,bw,bq,bk,fU,e6] [12,8,4,4,9,2,6,3,2],p [e,b4,bb,bh,bw,bq,bk,g5,g6] [12,8,4,4,9,2,6,3,2],p [e,e1,bb,bh,bk,em,g9,ga] [3,4,3,1,3,1,4,3],p [e,b4,bh,bw,bq,gb,gc,e9] [3,3,1,3,4,1,3,4],p [z,N,e,dm,gJ,dU,gK,gL] [14,4,2,2,2,2,6,1],p [de,bh,gR,cg,bq,gS,gT,dQ,e2] [193,2,12,33,40,33,66,60,40]]
@[reducible] def c8:List FQ.C:=[p [dF,e,U,V,W,b0,M,bx,eV,eW] [8,24,24,8,18,3,4,12,5,6],p [e,U,V,W,b0,M,bx,bI,eY,eZ] [18,18,6,11,1,3,9,4,5,2],p [e,U,V,W,b0,M,bI,e4,f3] [6,6,2,6,3,4,4,5,6],p [e,U,V,W,b0,M,bx,bI,f6,f7] [18,18,6,11,1,3,9,4,5,2],p [e,U,V,W,b0,M,bI,e7,fa] [6,6,2,6,3,4,4,5,6],p [dF,e,U,V,W,b0,M,bx,fc,fd] [8,24,24,8,18,3,4,12,5,6],p [e,U,V,W,b0,M,bx,bI,fg,fh] [18,18,6,11,1,3,9,4,5,2],p [e,U,V,W,b0,M,bI,ea,fk] [6,6,2,6,3,4,4,5,6],p [e,fy,U,V,W,b0,M,bx,dH,fz] [24,5,24,8,18,3,4,12,8,6],p [e,b4,fF,bb,fG,da,M,fH,fI,fJ] [5,3,4,2,4,1,12,4,9,12],p [e,b4,U,V,W,b0,M,fK,fL] [6,4,2,2,6,3,4,5,6],p [e,b4,U,V,W,b0,M,bx,fS,fT] [36,8,28,12,27,2,6,18,5,4],p [e,b4,U,V,W,b0,M,ek,fW] [6,4,2,2,6,3,4,5,6],p [e,U,V,W,b0,M,bx,dH,e7,fZ] [24,24,8,18,3,4,12,8,5,6],p [e,b4,U,V,W,b0,M,bx,g3,g4] [36,8,28,12,27,2,6,18,5,4],p [e,dL,bb,dM,da,M,dN,gl,dO,bS] [33,33,33,1,6,20,33,30,20,80],p [de,e,b4,dL,dM,da,M,dN,dO,dQ] [47,33,33,33,1,6,20,33,20,30],p [de,e,b4,dL,dM,da,M,dN,dQ,dO] [47,33,33,33,1,6,20,33,30,20]]
@[reducible] def c9:List FQ.C:=[p [z,bM,e,dm,eJ,dT,dU,dV,eK,ck,hx] [23,9,3,3,4,4,11,-3,1,2,6],p [eM,z,N,bM,e,dm,dT,dV,hy,eK,eN] [5,21,9,9,3,3,8,-9,3,5,2],p [z,bM,e,dm,dT,dU,dV,hE,hF,eO] [14,6,2,2,2,6,-1,1,4,2],p [e,U,V,W,b0,M,d7,e3,bI,e4,f2] [228,228,55,180,60,160,3,10,63,20,3],p [e,U,V,W,b0,M,d7,e3,bI,ea,fj] [228,228,55,180,60,160,3,10,63,20,3],p [e,b4,U,V,W,b0,M,d7,ej,ek,fV] [228,63,165,55,180,60,160,3,10,20,3],p [e,b4,U,V,W,b0,M,d7,ej,g7,g8] [228,63,165,55,180,60,160,3,10,20,3],p [e,b4,gW,U,gY,gZ,h0,h1,h2,h3,h4] [99,80,99,19,3,18,20,60,99,50,40],p [q,z,bM,e,eJ,cB,cC,cD,cE,cF,h5] [5,29,45,36,108,3,18,-12,9,43,54],p [q,z,bM,e,cB,cC,cD,cE,cF,eN,h7] [5,29,45,36,3,18,-12,9,43,108,54],p [q,z,bM,e,cB,cC,cD,cE,cF,eO,h9] [5,29,45,36,3,18,-12,9,43,108,54],p [q,z,bM,e,cB,cC,cD,cE,cF,hb,hc] [5,29,45,36,3,18,-12,9,43,108,54],p [q,z,bM,e,cB,cC,cD,cE,cF,he,hf] [5,29,45,36,3,18,-12,9,43,108,54]]
@[reducible] def c10:List FQ.C:=[p [bH,f,z,c,l,b,o,w,cl,bA,cc,bl,bT] [1,bN,60315513,60314563,14137128,bj,4514491,3354572,18056664,117820049,3354572,-55210483,bO],p [bH,f,dG,e,c,l,g,b,o,fm,bl,br] [10,ct,42258849,150012972,422578990,471950892,cx,662575502,cb,305747021,278089790,1053020109],p [bH,f,z,c,l,g,b,w,cl,bA,bl,ed,bJ] [1,bN,77213558,69343545,bj,bO,bj,bQ,19216583,143747076,-81137510,bQ,27086946],p [bH,f,e,c,l,g,b,fN,o,bl,dd,el,br] [7,145725797,109486819,213778318,416870338,35110166882,281837947,82026975,55083441,545159446,295811943,106892484,951136991],p [bH,f,q,c,g,b,w,cl,cc,bl,bJ,dj,hl] [2,bg,435471938,ds,bd,bB,166940577,499859522,166940577,-166969478,228106096,151202451,292188610],p [bH,f,h,z,c,l,g,b,cl,bA,bl,ch] [1,bN,20127432,53606369,53605419,20846272,bO,bj,11347520,104401761,-41792195,bQ],p [bK,f,z,e,c,l,b,o,w,bA,cc,bl,bT] [4,205886240,946057592,95201762,321554340,150311314,150308712,1301,27553775,1172405968,27553775,-538571656,20055110152],p [bK,f,dG,e,c,l,g,b,o,bA,et,br] [5,257357800,118257199,69629441,401942925,138516381,25068887690,187885890,34443845,674035691,298931297,791471769],p [bK,f,q,z,c,l,g,b,w,bA,bl,ed,bJ] [1,ba,30688559,250291936,56588795,37577178,bu,37577178,bv,299991562,-141532984,bv,6890070],p [bK,f,q,z,g,b,w,bA,cc,bl,dd,dj,cg] [1,ba,5232928,86203084,bu,37577178,25677358,293101492,100833015,-134642914,75155657,18788589,94165973],p [bK,f,z,c,l,g,b,w,cl,bl,dd,el,bU] [3,154414680,1030197160,1141136538,412723096,cq,cp,cs,879304476,775367296,579316817,299991562,1271361715],p [bK,f,h,z,e,c,l,g,b,df,bl,dd,ch] [5,257357800,1465507460,651476556,453434357,136395208,787869014,25068887690,187885890,bZ,792292890,bZ,299991562]]
@[reducible] def c11:List FQ.C:=[p [bH,f,bL,z,N,c,l,b,A,w,i,bA,cc,eB] [2,bg,2600,138688990,54171292,138687090,bB,cr,bd,bi,73268447,271756026,bi,73268447],p [bH,f,h,q,c,l,b,A,o,i,cl,eC,eD] [1,bN,108534388,15994805,18804832,55646859,10036584398,bO,bQ,31304783,27342325,34800587,31304783],p [bK,f,bL,q,z,c,l,b,A,w,i,bA,cc,eB] [2,co,2602,47599580,473028796,113177590,75154356,20130264508,cn,bX,134644215,586205586,bX,134644215],p [bK,f,h,z,e,l,b,A,o,i,et,eC,eD] [1,ba,293101492,75737228,37577328,131743301,cJ,bu,bv,bR,24381962,80388585,bR]]
@[reducible] def c12:List FQ.C:=[p [t,f,h,N,eE,c,l,b,A,dk,o,i,B,dl] [1,bN,29834014,11347520,104401761,53605419,20846272,10191781551,bO,155197153,bQ,31304833,50,31304783],p [t,f,q,c,b,A,dk,hu,o,i,B,b5,eF,dS] [2,bg,209825542,ds,20632696346,bd,267338940,292188610,bi,100,100,232520582,333881154,83484739],p [t,f,q,dG,c,l,eG,b,A,o,i,B,ci,j] [2,bg,27039842,9933146,57475956,91427426,59668028,cr,bd,bi,100,100,27808979,134149818],p [t,f,h,N,c,l,g,b,o,i,B,ci,hv,b2] [2,bg,59668028,22695040,2809077,146094305,bd,bB,bi,100,100,62609566,104401761,-107212738],p [t,f,h,N,c,l,b,A,dk,o,i,B,eH,eI] [2,bg,59668028,22695040,107210838,41692544,20383563102,bd,310394306,bi,41792295,100,208803522,41792195],p [t,f,z,cj,e,b,A,o,i,B,b6,d,bn,hw,bo] [2,bg,394271838,113184526,298162298,cr,bd,bi,65609006,345705208,223532840,-336717366,140048101,163864812,475734408],p [t,h,c,l,b,A,o,D,B,d,j,bn,ck,eL,cH] [4,258538404,75219328,222587436,40146337592,20062952504,31476252,83271884,222474432,-69601174,109369300,90418545,93812268,69601174,41634542],p [t,f,q,cj,c,l,b,A,o,B,b6,j,bn,hz,hA] [5,104089855,89614109,37869963,76591671,288453032,50182921990,25078690630,39345315,125219282,3606876,81409173,62609641,62609516,41476839],p [t,h,q,c,l,b,A,w,D,B,d,j,bn,hB,cH] [2,155499412,57398218,42855706,106047676,cr,bd,bi,bg,105991174,-32177566,75668818,46520783,47915692,28686334],p [t,f,bL,q,c,l,b,A,o,B,d,j,bn,cm,hC] [2,bg,9933146,46906134,37609664,111293718,cr,bd,bi,69601274,-34800587,54684650,27808979,13983316,34800587],p [t,h,z,N,cj,l,b,A,o,D,B,d,bn,hD,dn] [2,178115174,124067200,28313194,112828992,ds,cr,bd,bi,bg,148846880,-53605419,65418643,59223573,23626348],p [t,f,h,q,z,e,l,b,A,o,B,b6,d,bn,eP] [10,ct,89536618,4971946,4981446,90356376,417266242,100365843980,cx,cb,417607544,208803522,dZ,bt,315406],p [t,f,bL,c,b,w,i,b5,x,d,bc,j,J,y,bT] [6,bD,3406862,cZ,be,bF,215555,145948374,dx,848399082,be,1353630192,b7,d5,bp],p [t,f,q,c,g,b,o,i,x,d,j,J,y,dp,cd] [18,374723478,63806236,1340130438,90283286268,91946628,141643134,646665,751488198,2629697490,4445150048,751362651,2253441288,321647246,53585650],p [t,f,h,c,g,b,w,i,x,d,bc,j,J,y,dE] [6,bD,69567325,cZ,bp,be,bF,215555,dx,848399082,be,1572552753,b7,d5,72974187],p [t,f,c,g,b,w,b5,x,d,j,y,ce,br,eX,dn] [1,bN,74451691,bO,bj,bQ,24324729,53023838,83455838,225605032,cz,57359208,225463591,83484739,cz],p [t,f,q,c,g,b,w,x,d,j,y,ce,br,f4,e5] [3,d2,177480030,cR,cM,cN,cS,d6,cT,749789283,bs,bj,19023413,b7,bs],p [t,f,q,c,g,b,w,x,d,j,y,ce,br,fb,e8] [3,d2,177480030,cR,cM,cN,cS,d6,cT,749789283,bs,bj,19023413,b7,bs],p [t,f,c,g,b,w,b5,x,d,j,y,ce,br,fe,ff] [1,bN,74451691,bO,bj,bQ,24324729,53023838,83455838,225605032,cz,57359208,225463591,83484739,cz],p [t,f,q,c,g,b,w,x,d,j,y,ce,br,fl,fo] [3,d2,177480030,cR,cM,cN,cS,d6,cT,749789283,bs,bj,19023413,b7,bs],p [t,f,c,g,b,w,b5,x,d,j,J,y,ce,br,fp] [6,bD,cZ,bp,be,bF,145948374,cW,1001643462,1353630192,b7,d5,bB,17025722,215555],p [t,f,h,c,g,b,w,x,d,j,y,d9,dj,eb,cH] [2,bg,159776267,ds,bd,bB,187815750,48688468,166911676,438145439,139069380,61714083,172077624,166969478,139069380],p [t,f,c,g,b,w,x,d,j,y,d9,bJ,db,fM,eg] [3,d2,cR,cM,cN,cS,d6,cT,661049268,bs,88740015,247196632,bj,b7,bs],p [t,f,c,g,b,w,x,d,j,y,d9,bJ,db,fX,fY] [3,d2,cR,cM,cN,cS,d6,cT,661049268,bs,88740015,247196632,bj,b7,bs],p [t,f,h,N,c,g,b,w,x,d,j,y,db,g0,e8] [1,bN,201138862,24324729,74451691,bO,bj,bQ,53023838,83455838,225605032,cz,57359208,83484739,cz],p [t,f,N,c,g,b,w,x,d,j,J,y,bJ,db,gd] [6,bD,145948374,cZ,bp,be,bF,cW,1001643462,1353630192,b7,d5,128922652,bB,215555],p [t,f,bL,c,g,b,w,i,b5,d,bc,j,J,y,gk] [10,ct,361760194,744516910,cx,51081460,cb,89379781,243247290,-54840154,cW,2256050320,dA,1162891304,133530784],p [t,f,N,c,g,b,w,i,d,bc,j,J,y,bJ,dP] [10,ct,243247290,744516910,cx,51081460,cb,89379781,-54840154,cW,2256050320,dA,1162891304,605007484,133530784],p [t,f,c,g,b,df,b5,d,bc,j,J,y,ch,eo,gm] [12,249815652,893420292,dD,61297752,90692411,477017915,-88147769,418795867,2522139217,502180755,1506542265,185121167,7654935,2544642],p [t,f,h,N,c,g,b,d,bc,j,y,ch,eo,go,dn] [5,104089855,1422274479,160968960,372258455,25078690630,25540730,-417423695,166940577,1088679845,605052841,39345315,772138173,dA,605052841],p [t,f,bL,c,g,b,df,b5,d,bc,j,J,y,ch,eP] [18,374723478,10220586,1340130438,90283286268,91946628,125418434,704906690,-125418434,626069764,3793829008,751362651,2253441288,dx,646665],p [t,f,bL,c,g,b,w,b5,d,bc,j,J,y,cm,gp] [10,ct,361760194,744516910,cx,51081460,cb,243247290,cb,cW,2256050320,dA,1162891304,89379781,dx]]
@[reducible] def c13:List FQ.C:=[p [t,h,N,c,l,b,A,o,i,x,b6,d,j,dg,dh] [12,23985514,10793655,267135273,375531849,120439012776,dD,94428756,166554568,bt,125376585,500561622,984729741,-83277284,-249815652],p [t,h,N,c,l,b,o,D,i,x,b6,d,j,I,bT] [12,23985514,10793655,267135273,375531849,61297752,94428756,249815652,16200,bt,125376585,500561622,984729741,-83277284,dD],p [t,q,z,c,l,g,b,o,D,i,d,bm,I,dp,br] [6,140560949,170283610,cP,b7,bp,be,bF,bD,8100,bE,167011327,cI,bE,220638826],p [t,N,c,l,g,b,o,D,i,b6,d,j,I,cd,bJ] [6,109719862,29244602,83442890,bp,be,bF,bD,8100,167011327,bE,179395767,cI,bt,405299381],p [t,h,q,z,e,l,g,b,w,D,i,d,I,gq,ep] [2,634656332,100253924,403488102,148807062,297710444,bd,bB,bi,bg,214228405,-271756026,-585148094,287494152,214225705],p [t,h,c,l,g,b,w,D,i,x,d,j,I,dE,bV] [2,21486393,138687090,bB,bd,bB,bi,bg,2700,95831384,303232278,478210937,181502978,19216583,73268447],p [t,N,c,l,g,b,w,D,i,b5,x,d,j,I,er] [6,80077877,cP,b7,bp,be,bF,bD,8100,255026962,214225705,470086152,162656859,cI,219805341],p [t,h,N,c,l,b,A,o,D,i,x,b6,d,j,di] [12,23985514,10793655,267135273,375531849,120439012776,dD,94428756,166538368,166570768,bt,125376585,500561622,984729741,83277284],p [t,f,q,c,l,g,b,o,i,B,b5,d,b2,bz,gs] [4,83271884,503004266,130837286,166969478,20062952504,20432584,31476252,83584590,83584590,297956082,-41792195,33885050,166853874,bt],p [t,f,h,q,c,l,g,b,o,B,d,b2,bz,bn,cm] [10,ct,298340140,95328322,118447146,626069764,cx,51081460,cb,417607544,dZ,-4981446,dZ,bt,315406],p [t,f,h,q,c,g,b,w,i,d,bm,b2,bz,J,y] [6,bD,dv,182410946,cZ,bp,be,bF,215555,375573698,626069764,-1004700490,328359320,b7,d5],p [t,h,q,c,l,g,b,o,w,i,d,bm,b2,dg,dh] [6,dv,98926207,cP,b7,bp,be,5579636,bE,83277284,bE,bt,e0,cI,-124907826],p [t,h,q,c,l,g,b,o,w,D,i,d,bm,b2,I] [6,dv,98926207,cP,b7,bp,be,5579636,bE,bD,8100,bE,bt,e0,cI],p [t,h,q,c,l,g,b,o,D,i,d,bm,b2,bz,di] [6,dv,98926207,cP,b7,bp,be,bF,83269184,83285384,bE,bt,e0,bE,41638642],p [r,f,h,q,eE,c,l,b,A,o,i,B,j,dl] [1,ba,cV,37577328,bZ,cY,51354716,cJ,bu,bv,79336976,bC,dy,bR],p [r,f,q,dF,c,eG,b,A,o,i,B,eu,j,dS] [2,co,811668954,150311414,188331946,dC,20130264508,cn,bX,bY,bY,839223730,999999800,209798571],p [r,f,h,q,c,l,g,b,ev,o,i,B,b2,dl] [1,ba,cV,37577328,cY,51354716,bu,303124895,bZ,bv,79336976,bC,dy,bR],p [r,f,h,q,c,g,b,o,i,B,b2,gB,eF,dS] [2,co,dC,811668954,188331946,cn,75154356,bX,bY,bY,999999800,736514298,839223730,209798571],p [r,f,q,c,g,b,o,i,B,b5,ci,eu,b2,gH] [1,ba,480990184,94165973,bu,37577178,bv,bC,bC,75155707,bR,cv,424844193,368257149],p [r,f,h,q,c,l,b,A,o,i,B,ci,em,j] [1,ba,cV,303125045,cY,51354716,cJ,bu,bv,bC,bC,bR,bZ,dy],p [r,f,h,e,l,g,b,o,i,B,ci,ew,bo,b2] [2,co,dC,179925203,368257149,cn,75154356,bX,bY,bY,158458578,bZ,104770547,-473028796],p [r,f,h,N,l,b,A,ev,o,i,B,ew,ck,dl] [1,ba,cV,123336008,94165973,10245057457,bu,179925203,bv,79336976,bC,cY,160913336,bR],p [r,f,h,N,c,l,b,A,o,i,B,ci,ck,gM] [1,ba,cV,dy,cY,51354716,cJ,bu,bv,bC,bC,bR,597706081,bZ],p [r,f,h,e,c,l,b,A,dk,o,i,B,eH,eI] [2,co,dC,75154656,160777170,102709432,20719426580,cn,589162072,bX,107304513,bY,531095434,107089139],p [r,f,bL,z,cj,e,l,b,A,o,i,B,b5,d,gN] [1,ba,155573738,1577902754,685203751,274105899,368271872,cJ,bu,bv,317024843,317024843,604815166,-158458578,bG],p [r,h,z,e,l,b,A,o,D,B,b6,d,bn,eL,cH] [24,6586381624,2713799440,2383128928,2713786240,241563174096,120330660912,165330456,1235317440,3683838004,964663020,-1222968038,1290018917,258305018,131517270],p [r,f,h,z,cj,e,l,b,A,o,B,b6,d,bn,cm] [10,cy,2658224004,1302953112,258305018,906868714,1302947612,100651322540,cw,d4,1063267738,272790416,dq,bG,9777392],p [r,f,h,N,c,b,w,i,x,d,bc,j,J,y,bT] [6,bf,858008104,41331714,bP,b1,b9,d1,dB,1390355850,b1,2958667686,b3,cO,b8],p [r,f,z,c,g,b,o,i,x,d,bm,J,y,dp,cd] [6,bf,429515162,bP,b8,b1,b9,d1,1261180,944455522,632543686,b3,cO,cu,899339818],p [r,f,h,q,c,g,b,o,i,x,d,j,J,y,ez] [6,bf,970739638,71399820,bP,b8,b1,b9,d1,787869014,dw,2999999400,b3,cO,154064148],p [r,f,q,c,g,b,w,i,d,j,J,y,dE,dR,cd] [18,926488080,636327226,1694987514,90247995684,676389204,123997842,14900811,2825799486,5665651520,1888187139,5649660606,1392867404,2025412440,4727214084],p [r,f,h,q,g,b,w,i,d,bc,j,J,y,cg,dP] [10,cy,830447624,872773540,cw,dz,d4,158169699,-155949516,825446192,4999999000,1048992855,2988808866,941659730,224837206]]
@[reducible] def c14:List FQ.C:=[p [r,f,h,q,g,b,w,x,d,j,J,y,cg,gP,gQ] [9,463244040,1457188616,785496186,45123997842,338194602,61998921,1238169288,3945604086,4499999100,979187279,2937561837,847493757,98909882,70187419],p [r,f,h,q,g,b,w,x,d,bc,j,J,y,cg,cm] [6,bf,858008104,523664124,b8,b1,b9,dB,1390355850,b1,2999999400,b3,cO,bP,d1],p [r,f,c,g,b,w,i,b5,x,d,j,J,y,er,gV] [8,411772480,753327784,40110220304,300617424,55110152,756072431,3051233376,2099303064,5754296950,948765824,1288864193,3110520148,1498062212,899339818],p [r,f,h,c,g,b,w,x,d,j,J,y,d9,dj,eb] [10,cy,1447678075,941659730,cw,dz,266707454,1309803732,4186184776,4935532213,1044025918,3132077754,64466787,197819764,9933874],p [r,f,h,N,c,g,b,w,i,d,bc,j,J,y,dP] [10,cy,830447624,68886190,941659730,cw,dz,d4,158169699,-155949516,825446192,4931112810,1048992855,2988808866,224837206],p [r,f,h,N,c,g,b,df,d,bc,j,J,y,ch,cm] [18,926488080,2124349900,573669554,1694987514,90247995684,676389204,325676570,-325676570,dt,8426328646,1888187139,5649660606,dB,14900811],p [r,h,q,e,l,b,A,o,i,x,b6,d,j,dg,dh] [12,2669204714,322128186,450067167,937524009,120781587048,60165330456,82665228,415990904,bG,321267417,1258968102,964833096,-207995452,-617658720],p [r,h,z,cj,e,l,b,A,o,D,i,b6,d,I,ep] [10,2658224004,1302953112,258305018,906868714,1302947612,100651322540,cw,d4,cy,532018203,272790416,dq,-1577983338,bG],p [r,h,q,c,l,b,w,D,i,x,d,j,I,bV,bT] [6,1158625528,184131354,339532770,b1,b1,b9,bf,ca,599983124,1841281986,2098147128,973155994,403932645,b8],p [r,h,l,b,o,D,i,x,b6,d,j,I,bV,bW,bT] [6,1077203906,82664328,b1,b9,bf,ca,595782232,241165755,1546180941,1704679068,710843954,305565630,155543241,b8],p [r,g,b,o,D,i,x,b6,d,bm,j,I,bV,dp,cd] [2,cn,75154356,bX,co,1054606,31809051,94165973,252041192,53904607,170714856,273687686,115632598,13777388,237002624],p [r,h,c,g,b,o,x,d,j,I,cG,bW,bo,h6,cH] [3,cQ,cU,cq,cp,cs,cv,d3,cL,cX,ba,d0,cu,b3,cK],p [r,h,c,g,b,o,x,d,j,I,cG,bW,bo,h8,dn] [3,cQ,cU,cq,cp,cs,cv,d3,cL,cX,ba,d0,cu,b3,cK],p [r,h,c,g,b,o,x,d,j,I,cG,bW,bo,ha,eg] [3,cQ,cU,cq,cp,cs,cv,d3,cL,cX,ba,d0,cu,b3,cK],p [r,h,c,g,b,o,x,d,j,I,cG,bW,bo,hd,e5] [3,cQ,cU,cq,cp,cs,cv,d3,cL,cX,ba,d0,cu,b3,cK],p [r,h,c,g,b,o,x,d,j,I,cG,bW,bo,hg,hh] [3,cQ,cU,cq,cp,cs,cv,d3,cL,cX,ba,d0,cu,b3,cK],p [r,h,e,g,b,o,D,x,b6,d,j,I,bW,bo,hi] [6,1022094354,693795588,b8,b1,b9,bf,419626588,b3,629484051,482416548,dX,312508003,776459916,ca],p [r,h,q,c,b,A,o,D,i,d,j,I,bV,ez,hk] [6,182870624,2435006862,bP,60390793524,b8,b9,bf,ca,dw,2999999400,1574390842,b3,dw,dt],p [r,c,l,g,b,w,D,i,b5,d,j,I,bV,dR,cd] [6,226796733,338199105,b8,b1,b9,bf,ca,265537054,491001022,369593073,672526562,291196608,562404445,1012072853],p [r,h,l,g,b,D,i,x,d,j,I,bV,dR,eA,ck] [6,1441569503,bP,b8,b1,bf,ca,317039149,822683676,740016048,67735274,64399875,128433771,b9,353897739],p [r,h,q,z,e,l,g,b,D,i,I,hr,eA,hs] [18,4744730522,1446994530,1070686560,822683676,dw,90247995684,676389204,926488080,9491454,-1990617314,629484051,123997842,531095434],p [r,h,N,c,g,b,w,D,i,x,d,bc,j,I,ht] [6,858008104,41331714,bP,b8,b1,b9,bf,632559531,dB,1390355850,b1,2958667686,1574390842,b3],p [r,h,q,e,l,b,A,w,D,i,x,b6,d,j,di] [12,2586539486,239462958,532732395,854858781,120781587048,60165330456,82665228,409663268,422318540,bG,403932645,1258968102,964833096,207995452],p [r,f,h,q,e,l,g,b,o,i,B,d,b2,bz,bn] [10,cy,2931014420,272790416,634078298,dt,cw,dz,d4,9777392,1063267738,dq,-1302953112,dq,bG],p [r,f,h,q,c,g,b,o,i,d,bm,b2,bz,J,y] [6,bf,du,859268834,bP,b8,b1,b9,d1,941933162,dt,-3302952712,941933162,b3,cO],p [r,h,q,e,l,g,b,w,i,d,bm,b2,bz,dg,dh] [6,du,585070388,64399875,b3,b8,b1,b9,207995452,dr,bG,dY,61406264,dX,-308829360],p [r,h,q,e,l,g,b,w,D,i,d,bm,b2,bz,I] [6,du,585070388,64399875,b3,b8,b1,b9,bf,ca,dr,bG,dY,61406264,dX],p [r,h,q,e,l,g,b,o,D,i,d,bm,b2,bz,di] [6,du,585070388,64399875,b3,b8,b1,b9,204831634,211159270,dr,bG,dY,dr,103997726]]
end _F108_1
private theorem _k14:FQ.allOk 1 _F108_1.c0=true:=by decide +kernel
private theorem _k15:FQ.allOk 2 _F108_1.c1=true:=by decide +kernel
private theorem _k16:FQ.allOk 3 _F108_1.c2=true:=by decide +kernel
private theorem _k17:FQ.allOk 4 _F108_1.c3=true:=by decide +kernel
private theorem _k18:FQ.allOk 5 _F108_1.c4=true:=by decide +kernel
private theorem _k19:FQ.allOk 6 _F108_1.c5=true:=by decide +kernel
private theorem _k20:FQ.allOk 7 _F108_1.c6=true:=by decide +kernel
private theorem _k21:FQ.allOk 8 _F108_1.c7=true:=by decide +kernel
private theorem _k22:FQ.allOk 9 _F108_1.c8=true:=by decide +kernel
private theorem _k23:FQ.allOk 10 _F108_1.c9=true:=by decide +kernel
private theorem _k24:FQ.allOk 12 _F108_1.c10=true:=by decide +kernel
private theorem _k25:FQ.allOk 13 _F108_1.c11=true:=by decide +kernel
private theorem _k26:FQ.allOk 14 _F108_1.c12=true:=by decide +kernel
private theorem _k27:FQ.allOk 14 _F108_1.c13=true:=by decide +kernel
private theorem _k28:FQ.allOk 14 _F108_1.c14=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem planE256spread0x66 {P:ℤ} (hp0:256≤P):EvenRules53 P ⟨209198476,134746785,-249929761,83484739,62609566,-135876713,-83455838,7869063,20817971,106042699,0,5000000000,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m8:=h.pay.pole.1;have x3:=h.q.he.2;have x4:=h.q.hv.1;have x6:=h.q.hc;have x8:=h.q.hi;have u5:=h.bi;have u7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with q2|q2|q2
  ·rcases h.zeros60 with ⟨q4,q7⟩|⟨q4,q7⟩|⟨q4,q7,j2,j9⟩|⟨q4,q7,j2,j9⟩|⟨q4,q7,j2,j9⟩|⟨q4,q7,j2,j9⟩|⟨q4,q7,j2,j9⟩
   ·exact FQ.g12 _k24 0 x6 x4 u5 u7 un yn ay ez erz az q2 q4
   ·rcases step53 e (0) with q0|q0
    ·exact FQ.g12 _k24 1 x6 h.q.hs h.b0 u5 u7 m8 un yn ezr q2 q0
    ·exact FQ.g12 _k24 2 x6 x4 u5 u7 m8 un ay ez erz q2 q7 q0
   ·rcases step53 e (0) with q0|q0
    ·exact FQ.g12 _k24 3 x6 h.b0 u5 u7 m8 un av yn q2 q7 j2 q0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q1|q1
     ·rcases step53 r (2) with q3|q3
      ·rcases splitMultiple53 hwke (by decide) (0) with q5|q5
       ·exact _P fun z=>FQ.f5 _k18 0 x3 q2 q7 j2 q5
       ·exact _P fun z=>FQ.f4 _k17 0 q2 q0 q3 q5
      ·exact FQ.g12 _k24 4 x6 x8 u5 m8 un ay ez az q2 q0 q1 q3
     ·exact FQ.g12 _k24 5 x6 x3 x4 u5 u7 m8 un ez erz q2 q1
   ·rcases step53 e (0) with q0|q0
    ·exact FQ.g12 _k24 3 x6 h.b0 u5 u7 m8 un av yn q2 q7 j2 q0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q1|q1
     ·rcases step53 r (2) with q3|q3
      ·rcases splitMultiple53 hwke (by decide) (0) with q5|q5
       ·exact _P fun z=>FQ.f5 _k18 0 x3 q2 q7 j2 q5
       ·exact _P fun z=>FQ.f4 _k17 0 q2 q0 q3 q5
      ·exact FQ.g12 _k24 4 x6 x8 u5 m8 un ay ez az q2 q0 q1 q3
     ·exact FQ.g12 _k24 5 x6 x3 x4 u5 u7 m8 un ez erz q2 q1
   ·rcases step53 e (0) with q0|q0
    ·exact FQ.g12 _k24 3 x6 h.b0 u5 u7 m8 un av yn q2 q7 j2 q0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q1|q1
     ·rcases step53 r (2) with q3|q3
      ·rcases splitMultiple53 hwke (by decide) (0) with q5|q5
       ·exact _P fun z=>FQ.f5 _k18 0 x3 q2 q7 j2 q5
       ·exact _P fun z=>FQ.f4 _k17 0 q2 q0 q3 q5
      ·exact FQ.g12 _k24 4 x6 x8 u5 m8 un ay ez az q2 q0 q1 q3
     ·exact FQ.g12 _k24 5 x6 x3 x4 u5 u7 m8 un ez erz q2 q1
   ·rcases step53 e (0) with q0|q0
    ·exact FQ.g12 _k24 3 x6 h.b0 u5 u7 m8 un av yn q2 q7 j2 q0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q1|q1
     ·rcases step53 r (2) with q3|q3
      ·rcases splitMultiple53 hwke (by decide) (0) with q5|q5
       ·exact _P fun z=>FQ.f5 _k18 0 x3 q2 q7 j2 q5
       ·exact _P fun z=>FQ.f4 _k17 0 q2 q0 q3 q5
      ·exact FQ.g12 _k24 4 x6 x8 u5 m8 un ay ez az q2 q0 q1 q3
     ·exact FQ.g12 _k24 5 x6 x3 x4 u5 u7 m8 un ez erz q2 q1
   ·rcases step53 e (0) with q0|q0
    ·exact FQ.g12 _k24 3 x6 h.b0 u5 u7 m8 un av yn q2 q7 j2 q0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q1|q1
     ·rcases step53 r (2) with q3|q3
      ·rcases splitMultiple53 hwke (by decide) (0) with q5|q5
       ·exact _P fun z=>FQ.f5 _k18 0 x3 q2 q7 j2 q5
       ·exact _P fun z=>FQ.f4 _k17 0 q2 q0 q3 q5
      ·exact FQ.g12 _k24 4 x6 x8 u5 m8 un ay ez az q2 q0 q1 q3
     ·exact FQ.g12 _k24 5 x6 x3 x4 u5 u7 m8 un ez erz q2 q1
  ·exact FQ.g13 _k25 0 x6 h.q.he.1 x4 h.q.hv.2 u5 u7 un ut ay hmin erz az q2
  ·exact FQ.g13 _k25 1 x6 x3 x8 u5 u7 un ut yn hmin ez kwz q2
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  rcases splitMultiple53 hb0 (by omega) (0) with q2|q2
  ·rcases step53 w (-1) with q4|q4
   ·rcases splitMultiple53 hb0 (by omega) (-1) with q0|q0
    ·exact FQ.g14 _k26 0 h.q.hc h.q.he.2 h.q.hv.2 h.q.hK h.bi h.so un ut uv yn hmin hg q0
    ·exact FQ.g14 _k26 1 h.q.hc h.q.hi h.bi un ut uv ue yn hmin hg ie q4 q0
   ·rcases h.vCases with q0|⟨q0,j5,t2,w0,w9,m5⟩
    ·exact FQ.g14 _k26 2 h.q.hc h.q.hi h.q.hs h.bi h.so re un ut yn hmin hg q2 q0
    ·exact FQ.g14 _k26 3 h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.pay.pole.1 un yn hmin hg q2 q4 q0
  ·exact FQ.g14 _k26 4 h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so un ut uv yn hmin hg hw q2
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m8:=h.pay.pole.1;have x2:=h.q.he.1;have x3:=h.q.he.2;have x4:=h.q.hv.1;have x5:=h.q.hv.2;have x6:=h.q.hc;have x8:=h.q.hi;have u0:=h.q.ha;have u5:=h.bi;have u7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=high.eq;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  rcases h.vCases with q2|⟨q2,y4,m2,w7,m3,t5⟩
  ·rcases splitMultiple53 hb0 (by omega) (2) with q4|q4
   ·rcases splitMultiple53 htri (by decide) (51) with q0|q0
    ·rcases step53 i (0) with q1|q1
     ·exact FQ.g14 _k26 5 x6 x4 u0 h.b0 un ut yn hmin hg la high.eq q4 q0 q1
     ·rcases splitMultiple53 hkpe (by decide) (38) with q3|q3
      ·exact _P fun z=>FQ.f10 _k23 0 x4 u0 h.b0 u7 hmin hg ie high.eq q0 q1 q3
      ·rcases splitMultiple53 h.hd (by decide) (16) with q5|q5
       ·exact FQ.g14 _k26 6 x3 u5 u7 un ut yn cm hg high.eq q2 q4 q1 q3 q5
       ·exact _P fun z=>FQ.f10 _k23 1 x3 x4 x5 u0 h.b0 u7 hg high.eq q4 q0 q5
    ·rcases splitMultiple53 hkpe (by decide) (39) with q1|q1
     ·exact FQ.g14 _k26 7 x6 x8 u0 u5 u7 un ut yn hg la q2 q4 q0 q1
     ·rcases splitMultiple53 h.hd (by decide) (16) with q3|q3
      ·exact FQ.g14 _k26 8 x3 x8 u5 u7 un ut ay cm hg high.eq q2 q4 q1 q3
      ·rcases splitMultiple53 hgap (by decide) (27) with q5|q5
       ·exact FQ.g14 _k26 9 x6 x2 x8 u5 u7 un ut yn hg high.eq q2 q4 q3 q5
       ·rcases splitMultiple53 hkpe (by decide) (42) with q6|q6
        ·rcases splitMultiple53 h.hd (by decide) (17) with q8|q8
         ·exact FQ.g14 _k26 10 x3 x4 x5 u0 u7 un ut yn cm hg high.eq q4 q5 q8
         ·exact _P fun z=>FQ.f10 _k23 2 x4 u0 h.b0 u7 hg ie high.eq q5 q6 q8
        ·rcases splitMultiple53 h.hd (by decide) (17) with q8|q8
         ·exact _P fun z=>FQ.f6 _k19 0 x3 q4 q5 q6 q8
         ·exact FQ.g14 _k26 11 x6 x3 x8 x4 h.b0 u7 un ut yn hg la high.eq q4 q8
   ·rcases h.bucket hg with q0|⟨q0,j5⟩|⟨q0,j5⟩|⟨q0,j5⟩
    ·rcases h.mains60 high.toHigh53 with ⟨q1,q9⟩|⟨q1,q9,j8,y1⟩|⟨q1,q9,j8,y1⟩|⟨q1,q9,j8,y1,o9⟩|⟨q1,q9,j8,y1,o9⟩
     ·exact FQ.g14 _k26 12 x6 x2 u5 un ay hmin ie lm high.eq high.w5 q2 q4 q0 q1
     ·exact FQ.g14 _k26 13 x6 x8 u5 m8 un yn hmin lm high.eq q2 q4 q0 q9 j8
     ·exact FQ.g14 _k26 14 x6 x3 u5 m8 un ay hmin lm high.eq high.w5 q2 q4 q0 q9
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q3|q3
      ·rcases splitMultiple53 htri (by decide) (2) with q5|q5
       ·rcases step53 e (0) with q6|q6
        ·rcases step53 w (342) with q8|q8
         ·exact _P fun z=>FQ.f8 _k21 0 x2 x4 hmin hg ie lm q9 q8
         ·rcases splitMultiple53 h.hd (by decide) (16) with j0|j0
          ·exact _P fun z=>FQ.f8 _k21 1 x4 ie lm high.eq q0 q5 q6 q8 j0
          ·rcases splitMultiple53 hkpe (by decide) (57) with j3|j3
           ·exact _P fun z=>FQ.f9 _k22 0 x2 x4 ie lm high.eq q4 q0 q9 j0 j3
           ·rcases splitMultiple53 h.hd (by decide) (17) with j4|j4
            ·exact FQ.g14 _k26 15 x6 u5 m8 un ay ie lm high.eq q2 q0 q5 q6 j3 j4
            ·rcases splitMultiple53 hrp (by decide) (-48) with j1|j1
             ·rcases splitMultiple53 hkpe (by decide) (61) with j7|j7
              ·exact _P fun z=>FQ.f9 _k22 1 x4 ie lm high.eq q4 q0 q9 q6 j1 j7
              ·rcases splitMultiple53 h.hd (by decide) (18) with y0|y0
               ·exact _P fun z=>FQ.f8 _k21 2 x4 ie lm high.eq q0 q9 q6 j1 y0
               ·rcases step53 p (1988) with y7|y7
                ·exact _P fun z=>FQ.f10 _k23 3 x4 ie lm high.eq q4 q0 y1 q5 q6 y0 y7
                ·rcases step53 k (253) with y5|y5
                 ·exact _P fun z=>FQ.f9 _k22 2 x4 ie lm high.eq q4 q0 q6 y0 y5
                 ·rcases splitMultiple53 h.hd (by decide) (19) with y3|y3
                  ·exact FQ.g14 _k26 16 x6 x8 u5 m8 un ay lm high.eq q2 q0 q5 q6 y5 y3
                  ·rcases splitMultiple53 hrp (by decide) (-53) with y8|y8
                   ·rcases splitMultiple53 h.hd (by decide) (20) with y9|y9
                    ·exact _P fun z=>FQ.f8 _k21 3 x4 ie lm high.eq q0 q9 q6 y8 y9
                    ·rcases splitMultiple53 hrp (by decide) (-56) with o2|o2
                     ·rcases splitMultiple53 hkpe (by decide) (71) with o6|o6
                      ·exact _P fun z=>FQ.f9 _k22 3 x4 ie lm high.eq q4 q0 q9 q6 o2 o6
                      ·rcases splitMultiple53 h.hd (by decide) (21) with o3|o3
                       ·exact _P fun z=>FQ.f8 _k21 4 x4 ie lm high.eq q0 q9 q6 o2 o3
                       ·rcases step53 k (293) with o4|o4
                        ·exact _P fun z=>FQ.f9 _k22 4 x4 ie lm high.eq q4 q0 q6 o3 o4
                        ·rcases splitMultiple53 h.hd (by decide) (22) with o5|o5
                         ·exact FQ.g14 _k26 17 x6 x8 u5 m8 un ay lm high.eq q2 q0 q5 q6 o4 o5
                         ·rcases splitMultiple53 hkpe (by decide) (77) with o0|o0
                          ·exact _P fun z=>FQ.f9 _k22 5 x2 x4 ie lm high.eq q4 q0 q9 o5 o0
                          ·rcases splitMultiple53 h.hd (by decide) (23) with o7|o7
                           ·exact FQ.g14 _k26 18 x6 u5 m8 un ay ie lm high.eq q2 q0 q5 q6 o0 o7
                           ·rcases splitMultiple53 hrp (by decide) (-64) with y6|y6
                            ·rcases splitMultiple53 hkpe (by decide) (81) with t1|t1
                             ·exact _P fun z=>FQ.f9 _k22 6 x4 ie lm high.eq q4 q0 q9 q6 y6 t1
                             ·rcases splitMultiple53 h.hd (by decide) (24) with o1|o1
                              ·exact _P fun z=>FQ.f8 _k21 5 x4 ie lm high.eq q0 q9 q6 y6 o1
                              ·rcases step53 p (2628) with o8|o8
                               ·exact _P fun z=>FQ.f10 _k23 4 x4 ie lm high.eq q4 q0 y1 q5 q6 o1 o8
                               ·rcases step53 k (333) with t7|t7
                                ·exact _P fun z=>FQ.f9 _k22 7 x4 ie lm high.eq q4 q0 q6 o1 t7
                                ·rcases splitMultiple53 h.hd (by decide) (25) with t8|t8
                                 ·exact FQ.g14 _k26 19 x6 x8 u5 m8 un ay lm high.eq q2 q0 q5 q6 t7 t8
                                 ·exact FQ.g14 _k26 20 x6 u5 m8 un ay ie lm high.eq q2 q4 q0 q5 q6 t8
                            ·exact _P fun z=>FQ.f4 _k17 1 x2 hg q5 o7 y6
                     ·exact _P fun z=>FQ.f4 _k17 2 x2 hg q5 y9 o2
                   ·exact _P fun z=>FQ.f4 _k17 3 x2 hg q5 y3 y8
             ·exact _P fun z=>FQ.f4 _k17 4 x2 hg q5 j4 j1
        ·rcases splitMultiple53 hkpe (by decide) (54) with q8|q8
         ·exact _P fun z=>FQ.f9 _k22 8 x4 hmin ie lm high.eq q4 q0 q9 q6 q8
         ·rcases splitMultiple53 h.hd (by decide) (16) with j0|j0
          ·exact FQ.g14 _k26 21 x6 x3 u5 m8 un ay lm high.eq q2 q0 j8 q3 q8 j0
          ·rcases step53 w (364) with j3|j3
           ·rcases splitMultiple53 hgap (by decide) (45) with j4|j4
            ·exact _P fun z=>FQ.f7 _k20 0 ay hg high.eq q9 q3 q6 j0 j4
            ·exact _P fun z=>FQ.f7 _k20 1 x4 x5 ie lm high.eq q9 j3 j4
           ·rcases splitMultiple53 h.hd (by decide) (17) with j4|j4
            ·exact _P fun z=>FQ.f9 _k22 9 x4 x5 ay ie high.eq high.w5 q0 q3 j3 j4
            ·rcases splitMultiple53 htri (by decide) (1) with j1|j1
             ·rcases step53 k (239) with j7|j7
              ·exact _P fun z=>FQ.f9 _k22 10 x4 x5 ie lm high.eq q4 q0 j4 j7
              ·rcases splitMultiple53 h.hd (by decide) (18) with y0|y0
               ·exact FQ.g14 _k26 22 x6 u5 m8 un ay lm high.eq q2 q0 j8 q6 j1 j7 y0
               ·rcases splitMultiple53 hrp (by decide) (-51) with y7|y7
                ·rcases splitMultiple53 h.hd (by decide) (19) with y5|y5
                 ·exact _P fun z=>FQ.f8 _k21 6 x4 x5 ie lm high.eq q0 q9 y7 y5
                 ·rcases splitMultiple53 hgap (by decide) (53) with y3|y3
                  ·exact _P fun z=>FQ.f6 _k19 1 hg high.eq q6 j1 y5 y3
                  ·rcases splitMultiple53 hkpe (by decide) (68) with y8|y8
                   ·exact _P fun z=>FQ.f9 _k22 11 x4 x5 ie lm high.eq q4 q0 q9 y3 y8
                   ·rcases splitMultiple53 h.hd (by decide) (20) with y9|y9
                    ·exact _P fun z=>FQ.f8 _k21 7 x4 x5 ie lm high.eq q0 q9 y3 y9
                    ·rcases step53 p (2187) with o2|o2
                     ·exact _P fun z=>FQ.f10 _k23 5 x4 x5 ie lm high.eq q4 q0 y1 j1 y9 o2
                     ·rcases step53 k (279) with o6|o6
                      ·exact _P fun z=>FQ.f9 _k22 12 x4 x5 ie lm high.eq q4 q0 y9 o6
                      ·rcases splitMultiple53 h.hd (by decide) (21) with o3|o3
                       ·exact FQ.g14 _k26 23 x6 u5 m8 un ay lm high.eq q2 q0 j8 q6 j1 o6 o3
                       ·rcases splitMultiple53 hkpe (by decide) (74) with o4|o4
                        ·exact _P fun z=>FQ.f9 _k22 13 x4 ie lm high.eq q4 q0 q9 q6 o3 o4
                        ·rcases splitMultiple53 h.hd (by decide) (22) with o5|o5
                         ·exact FQ.g14 _k26 24 x6 x3 x5 u5 m8 un ay lm high.eq q2 q0 j1 o4 o5
                         ·rcases splitMultiple53 hgap (by decide) (61) with o0|o0
                          ·exact _P fun z=>FQ.f6 _k19 2 hg high.eq q6 j1 o5 o0
                          ·rcases splitMultiple53 hkpe (by decide) (78) with o7|o7
                           ·exact _P fun z=>FQ.f9 _k22 14 x4 x5 ie lm high.eq q4 q0 q9 o0 o7
                           ·rcases splitMultiple53 h.hd (by decide) (23) with y6|y6
                            ·exact _P fun z=>FQ.f8 _k21 8 x4 x5 ie lm high.eq q0 q9 o0 y6
                            ·rcases step53 p (2507) with t1|t1
                             ·exact _P fun z=>FQ.f10 _k23 6 x4 x5 ie lm high.eq q4 q0 y1 j1 y6 t1
                             ·rcases step53 w (513) with o1|o1
                              ·exact _P fun z=>FQ.f8 _k21 9 x4 hg ie lm q9 q6 y6 o1
                              ·rcases splitMultiple53 h.hd (by decide) (24) with o8|o8
                               ·exact _P fun z=>FQ.f8 _k21 10 x4 x5 lm high.eq q0 j1 o1 o8
                               ·exact FQ.g14 _k26 25 x6 x5 u5 m8 un ay lm high.eq q2 q4 q0 q6 j1 o8
                ·exact _P fun z=>FQ.f4 _k17 5 hg q6 j1 y0 y7
             ·exact _P fun z=>FQ.f6 _k19 3 ay high.eq q9 q3 q6 j1
       ·exact _P fun z=>FQ.f6 _k19 4 x2 ay high.eq q9 q3 q5
      ·rcases splitMultiple53 hgap (by decide) (41) with q5|q5
       ·exact FQ.g14 _k26 26 x6 x2 u5 m8 un ay hmin ie high.eq high.w5 q2 q4 q0 q5
       ·rcases splitMultiple53 h.hd (by decide) (16) with q6|q6
        ·rcases step53 e (0) with q8|q8
         ·exact _P fun z=>FQ.f9 _k22 15 x4 ya ie lm high.w5 q0 q3 q5 q6 q8
         ·rcases splitMultiple53 hgap (by decide) (42) with j0|j0
          ·exact FQ.g14 _k26 27 x6 x5 u5 m8 un ay hmin high.eq high.w5 q2 q4 q0 q8 j0
          ·exact _P fun z=>FQ.f9 _k22 16 x3 x4 x5 ya lm high.w5 q0 q3 q6 j0
        ·rcases splitMultiple53 hrp (by decide) (-45) with q8|q8
         ·rcases splitMultiple53 hkpe (by decide) (58) with j0|j0
          ·exact FQ.g14 _k26 28 x6 u5 m8 un ya ie high.eq high.w5 q2 q4 q0 q3 q8 j0
          ·rcases splitMultiple53 h.hd (by decide) (17) with j3|j3
           ·exact FQ.g14 _k26 29 x6 x3 x5 u5 m8 un high.eq high.w5 q2 q0 q3 q8 j0 j3
           ·exact FQ.g14 _k26 30 x6 x2 u5 m8 un ya ie high.eq high.w5 q2 q4 q0 q3 j3
         ·exact FQ.g14 _k26 31 x6 x2 u5 m8 un ay ie high.eq high.w5 q2 q4 q0 q6 q8
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q3|q3
      ·rcases splitMultiple53 htri (by decide) (2) with q5|q5
       ·rcases step53 e (0) with q6|q6
        ·rcases step53 w (342) with q8|q8
         ·exact _P fun z=>FQ.f8 _k21 0 x2 x4 hmin hg ie lm q9 q8
         ·rcases splitMultiple53 h.hd (by decide) (16) with j0|j0
          ·exact _P fun z=>FQ.f8 _k21 1 x4 ie lm high.eq q0 q5 q6 q8 j0
          ·rcases splitMultiple53 hkpe (by decide) (57) with j3|j3
           ·exact _P fun z=>FQ.f9 _k22 0 x2 x4 ie lm high.eq q4 q0 q9 j0 j3
           ·rcases splitMultiple53 h.hd (by decide) (17) with j4|j4
            ·exact FQ.g14 _k26 15 x6 u5 m8 un ay ie lm high.eq q2 q0 q5 q6 j3 j4
            ·rcases splitMultiple53 hrp (by decide) (-48) with j1|j1
             ·rcases splitMultiple53 hkpe (by decide) (61) with j7|j7
              ·exact _P fun z=>FQ.f9 _k22 1 x4 ie lm high.eq q4 q0 q9 q6 j1 j7
              ·rcases splitMultiple53 h.hd (by decide) (18) with y0|y0
               ·exact _P fun z=>FQ.f8 _k21 2 x4 ie lm high.eq q0 q9 q6 j1 y0
               ·rcases step53 p (1988) with y7|y7
                ·exact _P fun z=>FQ.f10 _k23 3 x4 ie lm high.eq q4 q0 y1 q5 q6 y0 y7
                ·rcases step53 k (253) with y5|y5
                 ·exact _P fun z=>FQ.f9 _k22 2 x4 ie lm high.eq q4 q0 q6 y0 y5
                 ·rcases splitMultiple53 h.hd (by decide) (19) with y3|y3
                  ·exact FQ.g14 _k26 16 x6 x8 u5 m8 un ay lm high.eq q2 q0 q5 q6 y5 y3
                  ·rcases splitMultiple53 hrp (by decide) (-53) with y8|y8
                   ·rcases splitMultiple53 h.hd (by decide) (20) with y9|y9
                    ·exact _P fun z=>FQ.f8 _k21 3 x4 ie lm high.eq q0 q9 q6 y8 y9
                    ·rcases splitMultiple53 hrp (by decide) (-56) with o2|o2
                     ·rcases splitMultiple53 hkpe (by decide) (71) with o6|o6
                      ·exact _P fun z=>FQ.f9 _k22 3 x4 ie lm high.eq q4 q0 q9 q6 o2 o6
                      ·rcases splitMultiple53 h.hd (by decide) (21) with o3|o3
                       ·exact _P fun z=>FQ.f8 _k21 4 x4 ie lm high.eq q0 q9 q6 o2 o3
                       ·rcases step53 k (293) with o4|o4
                        ·exact _P fun z=>FQ.f9 _k22 4 x4 ie lm high.eq q4 q0 q6 o3 o4
                        ·rcases splitMultiple53 h.hd (by decide) (22) with o5|o5
                         ·exact FQ.g14 _k26 17 x6 x8 u5 m8 un ay lm high.eq q2 q0 q5 q6 o4 o5
                         ·rcases splitMultiple53 hkpe (by decide) (77) with o0|o0
                          ·exact _P fun z=>FQ.f9 _k22 5 x2 x4 ie lm high.eq q4 q0 q9 o5 o0
                          ·rcases splitMultiple53 h.hd (by decide) (23) with o7|o7
                           ·exact FQ.g14 _k26 18 x6 u5 m8 un ay ie lm high.eq q2 q0 q5 q6 o0 o7
                           ·rcases splitMultiple53 hrp (by decide) (-64) with y6|y6
                            ·rcases splitMultiple53 hkpe (by decide) (81) with t1|t1
                             ·exact _P fun z=>FQ.f9 _k22 6 x4 ie lm high.eq q4 q0 q9 q6 y6 t1
                             ·rcases splitMultiple53 h.hd (by decide) (24) with o1|o1
                              ·exact _P fun z=>FQ.f8 _k21 5 x4 ie lm high.eq q0 q9 q6 y6 o1
                              ·rcases step53 p (2628) with o8|o8
                               ·exact _P fun z=>FQ.f10 _k23 4 x4 ie lm high.eq q4 q0 y1 q5 q6 o1 o8
                               ·rcases step53 k (333) with t7|t7
                                ·exact _P fun z=>FQ.f9 _k22 7 x4 ie lm high.eq q4 q0 q6 o1 t7
                                ·rcases splitMultiple53 h.hd (by decide) (25) with t8|t8
                                 ·exact FQ.g14 _k26 19 x6 x8 u5 m8 un ay lm high.eq q2 q0 q5 q6 t7 t8
                                 ·exact FQ.g14 _k26 20 x6 u5 m8 un ay ie lm high.eq q2 q4 q0 q5 q6 t8
                            ·exact _P fun z=>FQ.f4 _k17 1 x2 hg q5 o7 y6
                     ·exact _P fun z=>FQ.f4 _k17 2 x2 hg q5 y9 o2
                   ·exact _P fun z=>FQ.f4 _k17 3 x2 hg q5 y3 y8
             ·exact _P fun z=>FQ.f4 _k17 4 x2 hg q5 j4 j1
        ·rcases splitMultiple53 hkpe (by decide) (54) with q8|q8
         ·exact _P fun z=>FQ.f9 _k22 8 x4 hmin ie lm high.eq q4 q0 q9 q6 q8
         ·rcases splitMultiple53 h.hd (by decide) (16) with j0|j0
          ·exact FQ.g14 _k26 21 x6 x3 u5 m8 un ay lm high.eq q2 q0 j8 q3 q8 j0
          ·rcases step53 w (364) with j3|j3
           ·rcases splitMultiple53 hgap (by decide) (45) with j4|j4
            ·exact _P fun z=>FQ.f7 _k20 0 ay hg high.eq q9 q3 q6 j0 j4
            ·exact _P fun z=>FQ.f7 _k20 1 x4 x5 ie lm high.eq q9 j3 j4
           ·rcases splitMultiple53 h.hd (by decide) (17) with j4|j4
            ·exact _P fun z=>FQ.f9 _k22 9 x4 x5 ay ie high.eq high.w5 q0 q3 j3 j4
            ·rcases splitMultiple53 htri (by decide) (1) with j1|j1
             ·rcases step53 k (239) with j7|j7
              ·exact _P fun z=>FQ.f9 _k22 10 x4 x5 ie lm high.eq q4 q0 j4 j7
              ·rcases splitMultiple53 h.hd (by decide) (18) with y0|y0
               ·exact FQ.g14 _k26 22 x6 u5 m8 un ay lm high.eq q2 q0 j8 q6 j1 j7 y0
               ·rcases splitMultiple53 hrp (by decide) (-51) with y7|y7
                ·rcases splitMultiple53 h.hd (by decide) (19) with y5|y5
                 ·exact _P fun z=>FQ.f8 _k21 6 x4 x5 ie lm high.eq q0 q9 y7 y5
                 ·rcases splitMultiple53 hgap (by decide) (53) with y3|y3
                  ·exact _P fun z=>FQ.f6 _k19 1 hg high.eq q6 j1 y5 y3
                  ·rcases splitMultiple53 hkpe (by decide) (68) with y8|y8
                   ·exact _P fun z=>FQ.f9 _k22 11 x4 x5 ie lm high.eq q4 q0 q9 y3 y8
                   ·rcases splitMultiple53 h.hd (by decide) (20) with y9|y9
                    ·exact _P fun z=>FQ.f8 _k21 7 x4 x5 ie lm high.eq q0 q9 y3 y9
                    ·rcases step53 p (2187) with o2|o2
                     ·exact _P fun z=>FQ.f10 _k23 5 x4 x5 ie lm high.eq q4 q0 y1 j1 y9 o2
                     ·rcases step53 k (279) with o6|o6
                      ·exact _P fun z=>FQ.f9 _k22 12 x4 x5 ie lm high.eq q4 q0 y9 o6
                      ·rcases splitMultiple53 h.hd (by decide) (21) with o3|o3
                       ·exact FQ.g14 _k26 23 x6 u5 m8 un ay lm high.eq q2 q0 j8 q6 j1 o6 o3
                       ·rcases splitMultiple53 hkpe (by decide) (74) with o4|o4
                        ·exact _P fun z=>FQ.f9 _k22 13 x4 ie lm high.eq q4 q0 q9 q6 o3 o4
                        ·rcases splitMultiple53 h.hd (by decide) (22) with o5|o5
                         ·exact FQ.g14 _k26 24 x6 x3 x5 u5 m8 un ay lm high.eq q2 q0 j1 o4 o5
                         ·rcases splitMultiple53 hgap (by decide) (61) with o0|o0
                          ·exact _P fun z=>FQ.f6 _k19 2 hg high.eq q6 j1 o5 o0
                          ·rcases splitMultiple53 hkpe (by decide) (78) with o7|o7
                           ·exact _P fun z=>FQ.f9 _k22 14 x4 x5 ie lm high.eq q4 q0 q9 o0 o7
                           ·rcases splitMultiple53 h.hd (by decide) (23) with y6|y6
                            ·exact _P fun z=>FQ.f8 _k21 8 x4 x5 ie lm high.eq q0 q9 o0 y6
                            ·rcases step53 p (2507) with t1|t1
                             ·exact _P fun z=>FQ.f10 _k23 6 x4 x5 ie lm high.eq q4 q0 y1 j1 y6 t1
                             ·rcases step53 w (513) with o1|o1
                              ·exact _P fun z=>FQ.f8 _k21 9 x4 hg ie lm q9 q6 y6 o1
                              ·rcases splitMultiple53 h.hd (by decide) (24) with o8|o8
                               ·exact _P fun z=>FQ.f8 _k21 10 x4 x5 lm high.eq q0 j1 o1 o8
                               ·exact FQ.g14 _k26 25 x6 x5 u5 m8 un ay lm high.eq q2 q4 q0 q6 j1 o8
                ·exact _P fun z=>FQ.f4 _k17 5 hg q6 j1 y0 y7
             ·exact _P fun z=>FQ.f6 _k19 3 ay high.eq q9 q3 q6 j1
       ·exact _P fun z=>FQ.f6 _k19 4 x2 ay high.eq q9 q3 q5
      ·rcases splitMultiple53 hgap (by decide) (41) with q5|q5
       ·exact FQ.g14 _k26 26 x6 x2 u5 m8 un ay hmin ie high.eq high.w5 q2 q4 q0 q5
       ·rcases splitMultiple53 h.hd (by decide) (16) with q6|q6
        ·rcases step53 e (0) with q8|q8
         ·exact _P fun z=>FQ.f9 _k22 15 x4 ya ie lm high.w5 q0 q3 q5 q6 q8
         ·rcases splitMultiple53 hgap (by decide) (42) with j0|j0
          ·exact FQ.g14 _k26 27 x6 x5 u5 m8 un ay hmin high.eq high.w5 q2 q4 q0 q8 j0
          ·exact _P fun z=>FQ.f9 _k22 16 x3 x4 x5 ya lm high.w5 q0 q3 q6 j0
        ·rcases splitMultiple53 hrp (by decide) (-45) with q8|q8
         ·rcases splitMultiple53 hkpe (by decide) (58) with j0|j0
          ·exact FQ.g14 _k26 28 x6 u5 m8 un ya ie high.eq high.w5 q2 q4 q0 q3 q8 j0
          ·rcases splitMultiple53 h.hd (by decide) (17) with j3|j3
           ·exact FQ.g14 _k26 29 x6 x3 x5 u5 m8 un high.eq high.w5 q2 q0 q3 q8 j0 j3
           ·exact FQ.g14 _k26 30 x6 x2 u5 m8 un ya ie high.eq high.w5 q2 q4 q0 q3 j3
         ·exact FQ.g14 _k26 31 x6 x2 u5 m8 un ay ie high.eq high.w5 q2 q4 q0 q6 q8
    ·exact FQ.g14 _k27 0 x3 x5 u5 u7 un ut yn hmin lm la high.eq q2 q0 j5
    ·rcases h.mains60 high.toHigh53 with ⟨q1,q9⟩|⟨q1,q9,j8,y1⟩|⟨q1,q9,j8,y1⟩|⟨q1,q9,j8,y1,o9⟩|⟨q1,q9,j8,y1,o9⟩
     ·exact FQ.g14 _k27 1 x3 x5 u5 u7 un yn cm hmin lm la high.eq q2 q0 q1
     ·rcases step53 e (0) with q3|q3
      ·exact FQ.g14 _k27 2 x8 x4 u5 u7 m8 un yn cm hmin high.eq high.w2 q0 q9 q3
      ·exact FQ.g14 _k27 3 x5 u5 u7 m8 un yn cm hmin la high.eq q2 q0 j8 q3
     ·rcases splitMultiple53 hb0 (by omega) (7) with q3|q3
      ·exact FQ.g14 _k27 4 x3 x8 x4 h.b0 u7 m8 un ay cm hmin high.eq q0 j8 q3
      ·exact FQ.g14 _k27 5 x3 u5 u7 m8 un ay cm hmin lm high.eq q2 q0 q9 q3
     ·exact FQ.g14 _k27 6 x5 u5 u7 m8 un ay cm hmin ie lm high.eq q2 q0 q9
     ·exact FQ.g14 _k27 6 x5 u5 u7 m8 un ay cm hmin ie lm high.eq q2 q0 q9
    ·exact FQ.g14 _k27 7 x3 x5 u5 u7 un ut yn cm hmin lm la high.eq q2 j5
  ·rcases splitMultiple53 hb0 (by omega) (2) with q4|q4
   ·rcases splitMultiple53 hgap (by decide) (25) with q0|q0
    ·exact FQ.g14 _k27 8 x6 x8 u5 u7 m8 un yn hmin hg ie high.eq q2 y4 q0
    ·rcases splitMultiple53 hkpe (by decide) (40) with q1|q1
     ·exact _P fun z=>FQ.f7 _k20 2 x3 hg high.eq y4 w7 q4 q0 q1
     ·rcases splitMultiple53 h.hd (by decide) (16) with q3|q3
      ·exact _P fun z=>FQ.f6 _k19 5 x3 q4 q0 q1 q3
      ·exact FQ.g14 _k27 9 x6 x3 x8 u5 u7 m8 un yn hg high.eq q2 y4 q4 q3
   ·rcases h.bucket hg with q0|⟨q0,j5⟩|⟨q0,j5⟩|⟨q0,j5⟩
    ·exact FQ.g14 _k27 10 x6 x3 x8 u5 m8 un ay hmin high.eq high.w2 q2 y4 q4 q0
    ·exact FQ.g14 _k27 11 x3 x8 u5 u7 m8 un yn ay hmin high.eq high.w2 q2 q0 j5
    ·exact FQ.g14 _k27 12 x3 x8 u5 u7 m8 un yn ay cm hmin high.eq high.w2 q2 q0
    ·exact FQ.g14 _k27 13 x3 x8 u5 u7 m8 un yn cm hmin high.eq high.w2 q2 y4 j5
theorem planE256spread1x66 {P:ℤ} (hp0:256≤P):EvenRules53 P ⟨500000450,405834477,-499999900,209798571,158458578,-293101492,-209813294,6888769,51471560,50,0,5000000000,107687,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m8:=h.pay.pole.1;have x3:=h.q.he.2;have x4:=h.q.hv.1;have x6:=h.q.hc;have x8:=h.q.hi;have u5:=h.bi;have u6:=h.b0;have u7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with q2|q2|q2
  ·rcases h.zeros60 with ⟨q4,q7⟩|⟨q4,q7⟩|⟨q4,q7,j2,j9⟩|⟨q4,q7,j2,j9⟩|⟨q4,q7,j2,j9⟩|⟨q4,q7,j2,j9⟩|⟨q4,q7,j2,j9⟩
   ·exact FQ.g12 _k24 6 x6 x4 u6 u5 u7 un yn ay erz az q2 q4
   ·rcases step53 e (0) with q0|q0
    ·exact FQ.g12 _k24 7 x6 h.q.hs u6 u5 u7 m8 un yn erz kz q0
    ·exact FQ.g12 _k24 8 x6 x8 x4 u5 u7 m8 un ay erz q2 q7 q0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q0|q0
    ·rcases step53 b (0) with q1|q1
     ·exact FQ.g12 _k24 9 x6 x8 x4 m8 un ay erz az q2 q7 q0 q1
     ·exact FQ.g12 _k24 10 x6 x4 u5 u7 m8 un ay ez q2 q7 j2 q1
    ·exact FQ.g12 _k24 11 x6 x3 x4 u6 u5 u7 m8 un ya q2 q7 q0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q0|q0
    ·rcases step53 b (0) with q1|q1
     ·exact FQ.g12 _k24 9 x6 x8 x4 m8 un ay erz az q2 q7 q0 q1
     ·exact FQ.g12 _k24 10 x6 x4 u5 u7 m8 un ay ez q2 q7 j2 q1
    ·exact FQ.g12 _k24 11 x6 x3 x4 u6 u5 u7 m8 un ya q2 q7 q0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q0|q0
    ·rcases step53 b (0) with q1|q1
     ·exact FQ.g12 _k24 9 x6 x8 x4 m8 un ay erz az q2 q7 q0 q1
     ·exact FQ.g12 _k24 10 x6 x4 u5 u7 m8 un ay ez q2 q7 j2 q1
    ·exact FQ.g12 _k24 11 x6 x3 x4 u6 u5 u7 m8 un ya q2 q7 q0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q0|q0
    ·rcases step53 b (0) with q1|q1
     ·exact FQ.g12 _k24 9 x6 x8 x4 m8 un ay erz az q2 q7 q0 q1
     ·exact FQ.g12 _k24 10 x6 x4 u5 u7 m8 un ay ez q2 q7 j2 q1
    ·exact FQ.g12 _k24 11 x6 x3 x4 u6 u5 u7 m8 un ya q2 q7 q0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q0|q0
    ·rcases step53 b (0) with q1|q1
     ·exact FQ.g12 _k24 9 x6 x8 x4 m8 un ay erz az q2 q7 q0 q1
     ·exact FQ.g12 _k24 10 x6 x4 u5 u7 m8 un ay ez q2 q7 j2 q1
    ·exact FQ.g12 _k24 11 x6 x3 x4 u6 u5 u7 m8 un ya q2 q7 q0
  ·exact FQ.g13 _k25 2 x6 h.q.he.1 x8 x4 u5 u7 un ut ay hmin erz az q2
  ·exact FQ.g13 _k25 3 x6 x3 x4 u6 u7 un ut yn hmin kz kwz q2
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m8:=h.pay.pole.1;have x3:=h.q.he.2;have x6:=h.q.hc;have x8:=h.q.hi;have u5:=h.bi;have u7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  rcases splitMultiple53 hb0 (by omega) (0) with q2|q2
  ·rcases step53 w (0) with q4|q4
   ·rcases h.vCases with q0|⟨q0,j5,t2,w0,w9,m5⟩
    ·rcases splitMultiple53 hb0 (by omega) (-1) with q1|q1
     ·exact FQ.g14 _k27 14 x6 x3 x8 h.q.hK u5 u7 un ut yn hmin hg q0 q1
     ·exact FQ.g14 _k27 15 x6 x8 h.q.hr u5 re un ut yn hmin hg q4 q0 q1
    ·rcases step53 w (-1) with q1|q1
     ·rcases splitMultiple53 hb0 (by omega) (-1) with q3|q3
      ·exact FQ.g14 _k27 16 x6 x3 x8 u5 u7 m8 un uk yn hmin hg q0 q3
      ·exact FQ.g14 _k27 17 x6 x3 x8 u5 m8 un yn hmin hg q0 t2 q1 q3
     ·rcases splitMultiple53 hwke (by decide) (0) with q3|q3
      ·exact _P fun z=>FQ.f3 _k16 0 x3 w0 q1 q3
      ·exact FQ.g14 _k27 18 x6 x8 u5 m8 un yn hmin hg ie q2 q4 q0 q3
   ·rcases step53 i (0) with q0|q0
    ·rcases step53 k (0) with q1|q1
     ·exact _P fun z=>FQ.f5 _k18 1 h.q.hv.1 h.b0 u7 q4 q0 q1
     ·rcases h.vCases with q3|⟨q3,j6,t0,w1,m6,m7⟩
      ·exact FQ.g14 _k27 19 x6 x3 x8 u5 u7 un ut yn hmin hg q2 q1 q3
      ·exact FQ.g14 _k27 20 x6 x3 h.b0 u7 m8 un yn hmin hg q2 q4 q0 q3
    ·rcases step53 k (-1) with q1|q1
     ·rcases splitMultiple53 hb0 (by omega) (-1) with q3|q3
      ·exact FQ.g14 _k27 21 x6 x3 h.q.hv.2 u7 un ut uk yn hmin hg q4 q0 q3
      ·exact _P fun z=>FQ.f8 _k21 11 h.q.hv.1 h.q.hv.2 h.b0 u7 re ie q1 q3
     ·exact FQ.g14 _k27 22 x6 x3 h.q.hv.2 u5 u7 un ut yn hmin hg q2 q0 q1
  ·exact FQ.g14 _k27 23 x6 x3 h.b0 u5 u7 un ut uv yn hmin hg hw q2
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m8:=h.pay.pole.1;have x3:=h.q.he.2;have x4:=h.q.hv.1;have x5:=h.q.hv.2;have x6:=h.q.hc;have x8:=h.q.hi;have u0:=h.q.ha;have u5:=h.bi;have u6:=h.b0;have u7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=high.eq;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  rcases h.vCases with q2|⟨q2,y4,m2,w7,m3,t5⟩
  ·rcases splitMultiple53 hb0 (by omega) (2) with q4|q4
   ·rcases splitMultiple53 hkpe (by decide) (38) with q0|q0
    ·exact FQ.g14 _k27 24 x6 h.q.he.1 x4 u0 u6 u7 un ut yn hmin hg ie high.eq q0
    ·rcases splitMultiple53 h.hd (by decide) (16) with q1|q1
     ·exact FQ.g14 _k27 25 x3 x4 u6 u7 un ut yn cm hg la high.eq q4 q0 q1
     ·exact FQ.g14 _k27 26 x6 x3 x4 u0 u6 u7 un ut yn hg la high.eq q4 q1
   ·rcases h.bucket hg with q0|⟨q0,j5⟩|⟨q0,j5⟩|⟨q0,j5⟩
    ·rcases h.mains60 high.toHigh53 with ⟨q1,q9⟩|⟨q1,q9,j8,y1⟩|⟨q1,q9,j8,y1⟩|⟨q1,q9,j8,y1,o9⟩|⟨q1,q9,j8,y1,o9⟩
     ·exact FQ.g14 _k27 27 x6 x3 x5 u5 un ay hmin lm high.eq high.w5 q2 q4 q0 q1
     ·exact FQ.g14 _k27 28 x6 x4 u5 m8 un yn hmin lm high.eq high.w2 q4 q0 q9 j8
     ·rcases h.highCash64 high.toHigh53 with ⟨q3,j6⟩|q3|⟨q3,j6,t0,w1⟩|⟨q3,j6,t0,w1⟩
      ·exact _P fun z=>FQ.f1 _k14 0 q1 q3
      ·exact FQ.g14 _k27 29 x6 x3 x8 u5 m8 un yn hmin lm high.eq q2 q4 q0 q3
      ·exact FQ.g14 _k27 30 x6 x8 u5 m8 un ay hmin high.eq q2 q4 q0 q9 j6 t0
      ·rcases step53 b (0) with q5|q5
       ·rcases splitMultiple53 hgap (by decide) (42) with q6|q6
        ·exact FQ.g14 _k27 31 x6 x3 x8 m8 un ay hmin high.eq high.w5 q2 q4 q0 q5 q6
        ·rcases splitMultiple53 hkpe (by decide) (55) with q8|q8
         ·exact FQ.g14 _k28 0 x6 x3 x8 m8 un ay lm high.eq q2 q4 q0 q5 q6 q8
         ·rcases splitMultiple53 h.hd (by decide) (16) with j0|j0
          ·exact _P fun z=>FQ.f8 _k21 12 x3 lm high.w5 q2 q0 q9 j6 q6 j0
          ·exact FQ.g14 _k28 1 x6 x3 x8 m8 un ay lm high.eq high.w5 q2 q4 q0 q5 j0
       ·exact _P fun z=>FQ.f4 _k17 6 x3 u5 q2 q9 q5
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q3|q3
      ·rcases splitMultiple53 hkpe (by decide) (54) with q5|q5
       ·exact FQ.g14 _k28 2 x6 u5 m8 un ay hmin ie lm high.eq q2 q4 q0 q9 q5
       ·exact FQ.g14 _k28 3 x6 x3 u5 m8 un ay lm high.eq q2 q4 q0 j8 q3 q5
      ·rcases splitMultiple53 hgap (by decide) (42) with q5|q5
       ·exact FQ.g14 _k28 4 x6 x3 x5 u5 m8 un ay hmin high.eq high.w5 q2 q4 q0 q5
       ·rcases splitMultiple53 hkpe (by decide) (55) with q6|q6
        ·exact _P fun z=>FQ.f10 _k23 7 x4 x5 ya ie lm high.w5 q4 q0 q3 q5 q6
        ·rcases splitMultiple53 h.hd (by decide) (16) with q8|q8
         ·exact _P fun z=>FQ.f9 _k22 17 x3 x4 x5 ya lm high.w5 q0 q3 q5 q8
         ·exact FQ.g14 _k28 5 x6 x3 x5 u5 m8 un ya high.eq high.w5 q2 q4 q0 q3 q8
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q3|q3
      ·rcases splitMultiple53 hkpe (by decide) (54) with q5|q5
       ·exact FQ.g14 _k28 2 x6 u5 m8 un ay hmin ie lm high.eq q2 q4 q0 q9 q5
       ·exact FQ.g14 _k28 3 x6 x3 u5 m8 un ay lm high.eq q2 q4 q0 j8 q3 q5
      ·rcases splitMultiple53 hgap (by decide) (42) with q5|q5
       ·exact FQ.g14 _k28 4 x6 x3 x5 u5 m8 un ay hmin high.eq high.w5 q2 q4 q0 q5
       ·rcases splitMultiple53 hkpe (by decide) (55) with q6|q6
        ·exact _P fun z=>FQ.f10 _k23 7 x4 x5 ya ie lm high.w5 q4 q0 q3 q5 q6
        ·rcases splitMultiple53 h.hd (by decide) (16) with q8|q8
         ·exact _P fun z=>FQ.f9 _k22 17 x3 x4 x5 ya lm high.w5 q0 q3 q5 q8
         ·exact FQ.g14 _k28 5 x6 x3 x5 u5 m8 un ya high.eq high.w5 q2 q4 q0 q3 q8
    ·exact FQ.g14 _k28 6 x3 x8 u6 u7 un ut yn hmin lm la high.eq q2 q0 j5
    ·rcases splitMultiple53 hb0 (by omega) (7) with q1|q1
     ·exact FQ.g14 _k28 7 x3 x4 u0 u6 u7 un ut yn cm hmin la high.eq q0 q1
     ·rcases h.highCash64 high.toHigh53 with ⟨q3,j6⟩|q3|⟨q3,j6,t0,w1⟩|⟨q3,j6,t0,w1⟩
      ·exact FQ.g14 _k28 8 x3 x8 u5 u7 un ay cm hmin lm high.eq q2 q0 q1 q3
      ·rcases splitMultiple53 htri (by decide) (0) with q5|q5
       ·rcases h.mains60 high.toHigh53 with ⟨q6,y2⟩|⟨q6,y2,t4,t6⟩|⟨q6,y2,t4,t6⟩|⟨q6,y2,t4,t6,m0⟩|⟨q6,y2,t4,t6,m0⟩
        ·exact FQ.g14 _k28 9 x3 u7 un yn cm hmin lm la high.eq q2 q0 q1 q5 q6
        ·exact FQ.g14 _k28 10 m8 un yn cm hmin lm la high.eq high.w2 q2 q0 q1 y2 t4
        ·rcases step53 i (0) with q8|q8
         ·rcases splitMultiple53 hkpe (by decide) (128) with j0|j0
          ·exact _P fun z=>FQ.f10 _k23 8 x8 x4 u0 u6 hmin lm la q0 q1 y2 j0
          ·rcases splitMultiple53 h.hd (by decide) (16) with j3|j3
           ·exact FQ.g14 _k28 11 x3 u5 m8 un yn lm high.eq q2 q0 j5 q5 q8 j0 j3
           ·rcases splitMultiple53 hkpe (by decide) (136) with j4|j4
            ·exact _P fun z=>FQ.f10 _k23 9 x8 x4 u0 u6 lm la q0 q1 y2 j3 j4
            ·rcases splitMultiple53 h.hd (by decide) (17) with j1|j1
             ·exact FQ.g14 _k28 12 x3 u5 m8 un yn lm high.eq q2 q0 j5 q5 q8 j4 j1
             ·rcases splitMultiple53 hkpe (by decide) (144) with j7|j7
              ·exact _P fun z=>FQ.f10 _k23 10 x8 x4 u0 u6 lm la q0 q1 y2 j1 j7
              ·rcases splitMultiple53 h.hd (by decide) (18) with y0|y0
               ·exact FQ.g14 _k28 13 x3 u5 m8 un yn lm high.eq q2 q0 j5 q5 q8 j7 y0
               ·rcases splitMultiple53 hkpe (by decide) (152) with y7|y7
                ·exact _P fun z=>FQ.f10 _k23 11 x8 x4 u0 u6 lm la q0 q1 y2 y0 y7
                ·rcases splitMultiple53 h.hd (by decide) (19) with y5|y5
                 ·exact FQ.g14 _k28 14 x3 u5 m8 un yn lm high.eq q2 q0 j5 q5 q8 y7 y5
                 ·rcases splitMultiple53 hkpe (by decide) (160) with y3|y3
                  ·exact _P fun z=>FQ.f10 _k23 12 x8 x4 u0 u6 lm la q0 q1 y2 y5 y3
                  ·rcases splitMultiple53 h.hd (by decide) (20) with y8|y8
                   ·exact FQ.g14 _k28 15 x3 u5 m8 un yn lm high.eq q2 q0 j5 q5 q8 y3 y8
                   ·exact FQ.g14 _k28 16 x3 u6 m8 un yn cm lm la high.eq q2 q0 q5 q8 y8
         ·exact _P fun z=>FQ.f3 _k16 1 x3 q2 y2 q8
        ·exact _P fun z=>FQ.f7 _k20 3 x4 ie lm high.eq q3 y2
        ·exact _P fun z=>FQ.f7 _k20 3 x4 ie lm high.eq q3 y2
       ·exact FQ.g14 _k28 17 x3 x8 u5 un ut yn cm hmin high.eq q2 q0 q1 q3 q5
      ·exact FQ.g14 _k28 18 u5 u7 m8 un ay cm hmin ie high.eq q2 q0 q1 j6 t0
      ·rcases splitMultiple53 hb0 (by omega) (8) with q5|q5
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q6|q6
        ·exact _P fun z=>FQ.f2 _k15 0 ay j6 q6
        ·rcases splitMultiple53 htri (by decide) (1) with q8|q8
         ·rcases step53 i (0) with j0|j0
          ·exact _P fun z=>FQ.f5 _k18 2 x3 lm j6 q8 j0
          ·exact FQ.g14 _k28 19 x3 u7 m8 un cm hmin lm high.eq q2 q0 q1 j6 q6 j0
         ·exact FQ.g14 _k28 20 x3 x8 x4 u6 u7 m8 un cm hmin q0 q5 q6 q8
       ·exact FQ.g14 _k28 21 x3 x5 u5 m8 un ay cm hmin lm high.eq high.w5 q2 q0 q5
    ·exact FQ.g14 _k28 22 x3 x8 u6 u7 un ut ay cm hmin lm la high.eq q2 j5
  ·rcases splitMultiple53 hb0 (by omega) (2) with q4|q4
   ·exact FQ.g14 _k28 23 x6 x3 x8 u6 u7 m8 un yn hmin hg high.eq q2 y4 q4
   ·rcases h.bucket hg with q0|⟨q0,j5⟩|⟨q0,j5⟩|⟨q0,j5⟩
    ·exact FQ.g14 _k28 24 x6 x3 x8 u5 m8 un yn hmin high.eq high.w2 q2 y4 q4 q0
    ·exact FQ.g14 _k28 25 x3 x8 u6 u7 m8 un ay hmin high.eq high.w2 q2 y4 q0 j5
    ·exact FQ.g14 _k28 26 x3 x8 u6 u7 m8 un ay cm hmin high.eq high.w2 q2 y4 q0
    ·exact FQ.g14 _k28 27 x3 x8 u6 u7 m8 un yn cm hmin high.eq high.w2 q2 y4 j5
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsBranchE256Cert0x66
