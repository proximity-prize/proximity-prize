import ProximityPrize.SubmissionBinaryLower.PriceBlock85x10
import ProximityPrize.SubmissionBinaryLower.TMoveAt69
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.W75.VCExtraLong74
open FQ
noncomputable section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
local infixr:62 " ~ " => ζ
private abbrev M:=E.mul
private abbrev A:=E.add
private abbrev S:=E.sub
private abbrev L:=R.le
private abbrev T:=R.lt
private abbrev J:=R.eq
private abbrev G:=R.ge
private abbrev K:=E.k
def W:E:=.v 0
def a:E:=K 0
def O:E:=.v 1
def h:E:=.v 2
def BU:E:=S O h
def AP:E:=M 2 W
def t:E:=K 1
def Q:R:=L h t
def P:R:=L a O
def Az:R:=L t W
def Ag:R:=L a W
def n:E:=.v 4
def Au:R:=L t O
def d:E:=.v 5
def c:E:=.v 3
def Bc:E:=M 4 c
def u:E:=.v 6
def BF:E:=M 2 h
def Bd:R:=T h t
def e:R:=L a c
def AJ:R:=T W t
def AA:E:=K 2
def Ac:R:=L AA O
def A0:R:=L O (A (S h c) n)
def A1:R:=L n (A c d)
def Bp:R:=L (A d W) a
def AU:E:=K 4
def BV:R:=L AU O
def A2:R:=L (S h c) AP
def Af:R:=L c t
def V:R:=L h a
def AQ:E:=K 8
def BW:R:=L AQ O
def BX:E:=S d u
def Co:E:=S (M 2 c) u
def BY:R:=T c t
def BG:R:=L a n
def A3:E:=K 16
def BH:R:=L A3 W
def BZ:E:=A BU c
def Be:R:=L BZ (.neg W)
def B0:R:=L W BZ
def B2:E:=M 3 W
def B1:R:=L B2 BZ
def Cq:R:=L (.neg n) (A (S h d) u)
def x:E:=.v 7
def Cs:R:=L (S Bc (M 3 x)) (S BF u)
def Ct:R:=L (A x c) a
def Cw:R:=L (S n u) c
def Bv:E:=M 2 O
def B3:R:=L t h
def BI:E:=M 4 O
def DE:R:=L (S BI B2) Co
def AM:E:=K 32
def A4:E:=K (-1)
def B4:E:=M 10005 d
def Bw:E:=M 2 u
def z:E:=.v 8
def Ae:R:=L (A (A (A (A (A (A (A (A (A t (M 4245 W)) (M 6441 O)) (M (-3179) h)) (M (-130) c)) (M (-6426) n)) B4) Bw) (M 6429 x)) (M 1094 z)) a
def j:R:=L a u
def H:R:=L a z
def I:R:=L (S (S O W) c) x
def Ai:E:=.v 9
def Cy:E:=.neg Ai
def f:R:=L Cy x
def A5:R:=L Ai AA
def N:R:=L c (A O d)
def D:R:=L a d
def B:R:=L n a
def At:R:=L (A (A (A (A (A (A (A (A (A t (M 3404 W)) (M 4412 O)) (M (-2458) h)) (M (-381) c)) (M (-4397) n)) B4) (M (-9382) u)) (M 4400 x)) (M 1000 z)) a
def Ax:R:=L Ai AU
def U:R:=L (A d u) a
def A6:R:=L AA c
def Ah:R:=L (A (A (A (A (A (A (A (A (A t (M 363 W)) (M 520 O)) (M (-263) h)) (M (-26) c)) (M (-514) n)) (M 1002 d)) (M (-999) u)) (M 515 x)) (M 22 z)) a
def AB:R:=L AU z
def Aj:R:=L (A (A (A (A (A (A (A (A (A t (M 34946 W)) (M 42568 O)) (M (-23215) h)) (M (-4117) c)) (M (-42562) n)) (M 100002 d)) (M (-95795) u)) (M 42563 x)) (M 521 z)) a
def s:R:=L (S (S (S (M 8 W) Bc) (K 34)) (M 31 d)) z
def AG:R:=L Ai AQ
def Aa:R:=L u a
def DN:E:=A t (M 2501 W)
def DM:E:=A (A DN (M 2504 O)) (M (-4999) h)
def BJ:E:=M (-2499) n
def DL:E:=A (A DM (M (-482) c)) BJ
def A7:E:=M (-9999) u
def Bq:E:=M 2500 x
def DK:E:=A (A (A DL (M 6332 d)) A7) Bq
def AC:R:=L (A DK (M 7019 a)) a
def Bf:R:=L AM Ai
def AR:E:=A (S W O) c
def m:R:=L Ai AR
def Br:E:=M 2 z
def Ab:R:=L Br BU
def BK:R:=L t z
def B5:E:=M 6551 d
def DR:E:=A (A (A DL B5) A7) Bq
def AD:R:=L (A DR (M 7019 a)) a
def Cz:E:=A DN (M 2505 O)
def DS:E:=A (A Cz (M (-4999) h)) (M (-441) c)
def A8:R:=L (A (A (A (A DS BJ) (M 2943 d)) A7) Bq) a
def Av:R:=L A3 Ai
def Bs:R:=L (A (A (A (A DS (M (-2500) n)) B5) A7) Bq) a
def Bg:R:=L (A (A (A (A (A (A DM (M (-472) c)) BJ) B5) A7) Bq) (M 7029 a)) a
def AV:E:=K 64
def AS:R:=L AV Ai
def AE:R:=L AU Ai
def g:R:=L c a
def B6:R:=L A3 O
def BL:E:=S c n
def Bh:R:=L BL AP
def CA:E:=A (S d c) u
def Bx:R:=L CA (.neg h)
def By:R:=L a (A d x)
def BM:R:=L (A x O) a
def Bi:R:=L n t
def BN:R:=L AQ W
def Bj:R:=L (A (S n h) d) (.neg O)
def BO:R:=L (.neg d) n
def B7:R:=L AM O
def B8:R:=L d t
def B9:E:=M 2 x
def DY:R:=L (S (A B9 n) u) z
def Ca:E:=S u h
def D2:R:=L (A (S BI (M 3 h)) W) (S (M 2 c) n)
def D4:R:=J (A (S c d) n) Br
def BP:R:=L t u
def l:R:=L a x
def Cb:E:=M 2 d
def CF:R:=L (M 5 x) (A (A (S (A (M 4 u) (M 4 n)) Cb) (M 5 W)) AA)
def CH:R:=L (S (A Bw h) n) x
def w:R:=L a h
def CI:R:=L (M 8 c) u
def CJ:R:=L (S n d) Bv
def Ef:R:=J (A (S n u) d) Br
def Bz:E:=M 100 W
def Aw:E:=.v 10
def BA:E:=M 65 O
def Eg:R:=L (A (A (S (A (S (S (S (A (M 39 n) (M 39 u)) (M 77 h)) (M 7 d)) (M 36 Ai)) Bz) (M 100 c)) (M 78 Aw)) BA) A4
def Cc:E:=M 2 n
def Ek:R:=L (A (S Bc B2) O) (S Cc d)
def Eo:E:=A (A (A (A (A (A (A (A t (M 955 W)) (M 4483 O)) (M (-4574) h)) (M 952 c)) (M (-4469) n)) B4) (M (-6748) u)) (M 4471 x)
def AN:R:=L (A (A Eo (M 10000 a)) (M 909 z)) a
def b:R:=L AR x
def CN:R:=L (S t d) n
def Ev:R:=J (A (S W O) h) (M 2 c)
def Ex:R:=J (A (S W O) h) (A (M 4 n) AA)
def BQ:R:=L W t
def AO:R:=L Aw AR
def Cd:E:=M 2 Ai
def i:R:=L Cd BU
def v:R:=L a Ai
def Ce:R:=L A3 Aw
def AH:R:=L (.neg Aw) x
def CO:R:=L Aw AU
def BR:R:=L AU Aw
def AT:R:=L (A (A (A (A (A (A (A (A (A t (M 762 W)) (M 3469 O)) (M (-4224) h)) (M 761 c)) (M (-3464) n)) (M 10002 d)) (M (-3459) u)) (M 3464 x)) (M 652 z)) a
def Cf:R:=L (S (M 20 W) (K 43)) z
def AW:R:=L AA Ai
def Bk:R:=L t d
def Bl:R:=L c A4
def BB:R:=L (A (A (A (A (A (A (A (A t (M 3399 W)) (M 3403 O)) (M (-2230) h)) (M (-680) c)) (M (-3397) n)) (M 8746 d)) A7) (M 3398 x)) a
def CP:R:=L (K 3) W
def Ap:R:=L (M 16 W) (S d Ai)
def Ak:R:=L (A (S z c) x) Ai
def Al:R:=L a (A z u)
def Am:R:=L (A u h) t
def An:R:=L BL Bv
def Ao:R:=L d a
def CR:R:=L (K 5) W
def CS:R:=L (K 6) W
def CT:R:=L (K 7) W
def CU:R:=L (K 9) W
def CV:R:=L (K 10) W
def CW:R:=L (K 11) W
def CX:R:=L (K 12) W
def CY:R:=L (K 13) W
def CZ:R:=L (K 14) W
def C0:R:=L (K 15) W
def C2:R:=L (K 17) W
def C4:R:=L (K 18) W
def C5:R:=L (K 19) W
def C6:R:=L (K 20) W
def C7:R:=L (K 21) W
def C8:R:=L (K 22) W
def C9:R:=L (K 23) W
def Da:R:=L (K 24) W
def Db:R:=L (K 25) W
def r:R:=L (A d u) t
def Bm:R:=L (A (A (A (A (A (A (A (A (A t (M 35516 W)) (M 160525 O)) (M 2700 h)) (M 35513 c)) (M (-160510) n)) (M 1000005 d)) (M (-176028) u)) (M 160513 x)) (M 33334 z)) a
def As:R:=L AQ Ai
def Bt:R:=L t c
def Ad:R:=L z AR
def Ay:R:=L AM z
def AF:R:=L AR a
def A9:R:=L A3 z
def Ch:R:=L (A (A (A (A (A (A Cz (M 1 h)) (M (-500) c)) BJ) (M 3002 d)) A7) Bq) a
def Bn:R:=L AQ z
def AX:R:=L (A (A (A (A (A (A Cz (M (-2654) h)) (M (-469) c)) BJ) B5) A7) Bq) a
def y:R:=L a (A W d)
def AY:R:=L O a
def E9:E:=S (A (M 4 d) Bc) Cc
def Fa:R:=L (S (A Cb u) c) x
def Fd:E:=A (M 39 c) (M 39 n)
def Fc:E:=S Fd (M 77 h)
def Fg:R:=L (A (A (S (A (S (S (S (A (M 39 d) (M 39 c)) (M 77 h)) (M 7 u)) (M 36 x)) Bz) (M 100 z)) (M 78 Ai)) BA) A4
def BS:R:=J x a
def k:R:=L (S (M 4 u) (M 3 d)) (S AP c)
def Dg:R:=T W (K 86)
def Ci:R:=T O t
def Fn:E:=A (A (A (A (A (A (A (A t (M 21 W)) (M 104 O)) (M (-99) h)) (M 20 c)) (M (-99) n)) (M 102 d)) (M (-99) u)) (M 100 x)
def BC:R:=L (A (A Fn (M 100 a)) (M 11 z)) a
def Cj:R:=L (K 128) Ai
def Bo:R:=L (.neg c) W
def Fq:E:=A (A (A (A (A (A (A (A t (M 2135 W)) (M 10011 O)) (M (-9997) h)) (M 2132 c)) (M (-9997) n)) B4) Bw) (M 9999 x)
def BT:R:=L (A (A Fq (M 10000 a)) (M 1136 z)) a
def Di:E:=M 100 h
def Fv:R:=L (A (A (S (A (S (S (S (A (M 39 c) (M 39 d)) (M 77 u)) (M 7 n)) (M 36 x)) Bz) Di) (M 78 z)) BA) A4
def Fw:R:=L (A (S c d) n) Br
def Fx:R:=L (A (S (M 4 h) B2) O) (S (M 2 c) n)
def Fz:E:=A (A (A (A (A (A (A (A t (M 2133 W)) (M 10004 O)) (M (-9999) h)) (M 2132 c)) (M (-9999) n)) (M 10002 d)) A7) (M 10000 x)
def BD:R:=L (A (A Fz (M 10001 a)) (M 1135 z)) a
def Aq:R:=L (.neg d) u
def o:R:=L (A Ca d) x
def p:R:=L (M 16 W) (S n x)
def q:R:=L (S h c) Bv
def Ar:R:=L (S t d) u
def BE:R:=L Aw AA
def AK:R:=L AR Cy
def Ba:R:=L Cc (A c O)
def Bb:R:=L n O
def AI:R:=L (M 8 Ai) n
def AZ:R:=L u h
def AL:R:=L a AR
def Bu:R:=L (M 5 n) BI
def FG:R:=L (A (A Fq (M 10000 h)) (M 1136 z)) a
def FI:R:=L (S n x) (M 16 Aw)
def Dm:R:=L (M 8 z) n
def Dn:R:=L (.neg z) x
abbrev δa_c:List C:=[0xc11~[Ag,(L W A4)],0xc11~[(L W a),Az]]
def δa:=@ξT1 δa_c (by decide +kernel)
abbrev δb_c:List C:=[0x20c11~[Ag,(L (A W O) a),Au],0x20c11~[Ag,(L (A O W) a),Au]]
def δb:=@ξT2 δb_c (by decide +kernel)
abbrev δc_c:List C:=[0x620c11~[BQ,(J (S O W) BF),P,(T h a)],0x620c11~[BQ,(J (S O W) BF),Ac,Bd],0x861819~[(T W a),(L BU AP),Q,P],0xc41819~[AJ,(L BU AP),Ac,Q]]
def δc:=@ξT3 δc_c (by decide +kernel)
abbrev δd_c:List C:=[0x8640c11~[Ag,(L (A c W) a),(L O (A h c)),V,Au],0x305022~[BN,Be,B1],0x18281a~[BN,Be,B0],0x305022~[BH,Be,B1],0x18281a~[BH,Be,B0],0x305022~[(L AM W),Be,B1],0x18281a~[(L AM W),Be,B0],0x305022~[(L AV W),Be,B1],0x18281a~[(L AV W),Be,B0],0xc4182c1a~[(T W AA),(L (S t c) W),(L (S (M 4 h) (M 3 O)) (S AP c)),Ci,B3]]
def δd:=@ξT4 δd_c (by decide +kernel)
abbrev δe_c:List C:=[0xa40e11~[Ev,Ex,e,(T n a)],0xa40e11~[Ev,Ex,(L (K 10) c),(T n (K 5))]]
def δe:=@ξT5 δe_c (by decide +kernel)
abbrev δf_c:List C:=[0xc41241412~[Ag,A0,A1,Bp,Ac,Q],0xc41241412~[Ag,A0,A1,Bp,BV,Q],0xc41241412~[Ag,A0,A1,Bp,BV,(L h AA)],0xc41241412~[Ag,A0,A1,Bp,BW,Q],0xc41241412~[Ag,A0,A1,Bp,B6,Q],0xc41241412~[Ag,A0,A1,Bp,B7,Q],0xc41241412~[Ag,A0,A1,Bp,(L AV O),Q],0xc41241412~[Ag,A0,A1,(L (A d W) t),BV,Q],0xc41241412~[Ag,A0,A1,(L (A d W) t),BW,Q],0x30861819~[(T W a),(L (S (S h n) d) AP),(L BZ (.neg n)),(L (.neg c) O),B8],0x8511861819~[AJ,A2,(L n (A h d)),(L (A d O) a),P,(L AA n),Af],0x411461819~[(T W AA),A2,Bj,BO,BV,Af],0x411461819~[(T W AU),A2,Bj,BO,BW,Af],0x411461819~[(T W (K 5)),A2,Bj,CN,BW,g],0x411461819~[(T W AQ),A2,Bj,BO,B6,Af],0x411461819~[(T W (K 9)),A2,Bj,CN,B6,g],0x411461819~[(T W A3),A2,Bj,BO,B7,Af],0x411461819~[(T W (K 17)),A2,Bj,CN,B7,g],0x411461819~[(T W AM),A2,Bj,BO,(L AV O),Af]]
def δf:=@ξT6 δf_c (by decide +kernel)
abbrev δg_c:List C:=[0x10e331441819~[Ag,(L AP (S n O)),Au,(L a (A (S h n) d)),(L (S Bc (M 3 u)) (S BF d)),Bd,(L (A u c) a),e],0x10c339441819~[Ag,(L AP (S n O)),Au,(L (S n u) h),(L (S Bc (M 3 d)) (S BF u)),(T h a),(L (A d c) t),e],0x148339841819~[Ag,(L AP (S d O)),Au,(L BX c),(L (S (M 4 n) (M 3 h)) Co),Bd,BY,BG],0x883314e1c19~[AJ,DE,Cw,(L BF (S n d)),(L O d),B3,(T c (K 3)),Au],0x883314e1c19~[AJ,DE,Cw,(L BF (S n d)),(L O d),(L AU h),(T c (K 5)),Au],0xc82314e1c19~[AJ,(L (S (M 4 h) B2) Co),Cw,(L Bv (S n d)),(L h d),Au,(T c (K 3)),B3],0x2194860c11~[AJ,(L BX (A c W)),(L BI BX),(L BL BF),Bi,(T h AA),Au]]
def δg:=@ξT7 δg_c (by decide +kernel)
abbrev δh_c:List C:=[0x1c65308818281a~[AC,k,I,N,P,D,B,V,Aa],0x1c65308818281a~[AD,k,I,N,P,D,B,V,Aa],0x1c65308818281a~[AX,k,I,N,P,D,B,V,Aa],0x1ca22047050381b~[Ch,D,k,w,I,N,P,B,Aa],0x1103388a1819~[Ag,(L AP (S (S d n) O)),Cq,Au,Cs,Bd,Ct,e],0x110311ca60c11~[Az,(L Bv (S d W)),Cq,(L n AM),Cs,B6,Bd,Ct,e],0x110311ca60c11~[Az,(L Bv (S d W)),Cq,(L n AV),Cs,B7,Bd,Ct,e],0x2214613414032~[(L AA W),Aq,o,p,q,B,Af,(T O A3)],0x2214613414032~[(L AA W),Ar,o,p,q,B,g,(T O (K 17))],0x2214613414032~[CP,Aq,o,p,q,B,Af,(T O (K 24))],0x2214613414032~[CP,Ar,o,p,q,B,g,(T O (K 25))],0x2214613414032~[(L AU W),Aq,o,p,q,B,Af,(T O AM)],0x2214613414032~[(L AU W),Ar,o,p,q,B,g,(T O (K 33))],0x2214613414032~[CR,Aq,o,p,q,B,Af,(T O (K 40))],0x2214613414032~[CR,Ar,o,p,q,B,g,(T O (K 41))],0x2214613414032~[CS,Aq,o,p,q,B,Af,(T O (K 48))],0x2214613414032~[CS,Ar,o,p,q,B,g,(T O (K 49))],0x2214613414032~[CT,Aq,o,p,q,B,Af,(T O (K 56))],0x2214613414032~[CT,Ar,o,p,q,B,g,(T O (K 57))],0x2214613414032~[BN,Aq,o,p,q,B,Af,(T O AV)],0x2214613414032~[BN,Ar,o,p,q,B,g,(T O (K 65))],0x2214613414032~[CU,Aq,o,p,q,B,Af,(T O (K 72))],0x2214613414032~[CU,Ar,o,p,q,B,g,(T O (K 73))],0x2214613414032~[CV,Aq,o,p,q,B,Af,(T O (K 80))],0x2214613414032~[CV,Ar,o,p,q,B,g,(T O (K 81))],0x2214613414032~[CW,Aq,o,p,q,B,Af,(T O (K 88))],0x2214613414032~[CW,Ar,o,p,q,B,g,(T O (K 89))],0x2214613414032~[CX,Aq,o,p,q,B,Af,(T O (K 96))],0x2214613414032~[CX,Ar,o,p,q,B,g,(T O (K 97))],0x2214613414032~[CY,Aq,o,p,q,B,Af,(T O (K 104))]]
def δh:=@ξT8 δh_c (by decide +kernel)
abbrev δi_c:List C:=[0x2214613414032~[CY,Ar,o,p,q,B,g,(T O (K 105))],0x2214613414032~[CZ,Aq,o,p,q,B,Af,(T O (K 112))],0x2214613414032~[CZ,Ar,o,p,q,B,g,(T O (K 113))],0x2214613414032~[C0,Aq,o,p,q,B,Af,(T O (K 120))],0x2214613414032~[C0,Ar,o,p,q,B,g,(T O (K 121))],0x2214613414032~[BH,Aq,o,p,q,B,Af,(T O (K 128))],0x2214613414032~[BH,Ar,o,p,q,B,g,(T O (K 129))],0x2214613414032~[C2,Aq,o,p,q,B,Af,(T O (K 136))],0x2214613414032~[C2,Ar,o,p,q,B,g,(T O (K 137))],0x2214613414032~[C4,Aq,o,p,q,B,Af,(T O (K 144))],0x2214613414032~[C4,Ar,o,p,q,B,g,(T O (K 145))],0x2214613414032~[C5,Aq,o,p,q,B,Af,(T O (K 152))],0x2214613414032~[C5,Ar,o,p,q,B,g,(T O (K 153))],0x2214613414032~[C6,Aq,o,p,q,B,Af,(T O (K 160))],0x2214613414032~[C6,Ar,o,p,q,B,g,(T O (K 161))],0x2214613414032~[C7,Aq,o,p,q,B,Af,(T O (K 168))],0x2214613414032~[C7,Ar,o,p,q,B,g,(T O (K 169))],0x2214613414032~[C8,Aq,o,p,q,B,Af,(T O (K 176))],0x2214613414032~[C8,Ar,o,p,q,B,g,(T O (K 177))],0x2214613414032~[C9,Aq,o,p,q,B,Af,(T O (K 184))],0x2214613414032~[C9,Ar,o,p,q,B,g,(T O (K 185))],0x2214613414032~[Da,Aq,o,p,q,B,Af,(T O (K 192))],0x2214613414032~[Da,Ar,o,p,q,B,g,(T O (K 193))],0x2214613414032~[Db,Aq,o,p,q,B,Af,(T O (K 200))],0x2214613414032~[Db,Ar,o,p,q,B,g,(T O (K 201))],0x20a238c81819~[(T W a),(L (S (S c d) x) AP),(L (A (S h c) n) (.neg d)),(L a (A h u)),(L (A u O) a),P,BG,(L x t)],0x3114873203421~[AJ,(L (M 5 x) (A (A E9 (M 5 W)) AA)),Fa,(L (M 8 h) d),BP,An,Bi,(T O (K 22)),(L AQ h)],0x4118a71a03421~[AJ,CF,CH,w,CI,CJ,B8,(T O (K 11)),(L AU c)],0x4118a71a03421~[AJ,CF,CH,w,CI,CJ,B8,(T O (K 21)),(L AQ c)],0x4118a71a03421~[AJ,CF,CH,w,CI,CJ,B8,(T O (K 85)),(L AM c)]]
def δi:=@ξT8 δi_c (by decide +kernel)
abbrev δj_c:List C:=[0x29c6241881819~[(T W AA),Bh,Bx,By,BM,P,(L AU h),j,Bi],0x29c6241881819~[(T W AU),Bh,Bx,By,BM,P,(L AQ h),j,Bi],0x29c6241881819~[(T W AQ),Bh,Bx,By,BM,P,(L A3 h),j,Bi],0x29c6241881819~[(T W A3),Bh,Bx,By,BM,P,(L AM h),j,Bi],0x29c6241881819~[(T W AM),Bh,Bx,By,BM,P,(L AV h),j,Bi],0x29c6241881819~[(T W AM),Bh,Bx,By,(L (A x O) t),P,(L AV h),j,B],0x65398414414832~[Dg,(L (M 5 x) (A (A E9 (M 5 O)) AA)),Fa,Bh,Ci,(L (M 8 h) d),BP,Bi,(L AM h)]]
def δj:=@ξT8 δj_c (by decide +kernel)
abbrev δk_c:List C:=[0x31c68285222411~[AC,AF,Ab,H,Az,B,l,Q,U,D],0x31c650a4444411~[AC,b,AL,Ab,H,Az,B,Q,U,D],0x31c69288814411~[AC,b,Ad,N,P,B,Ay,V,r,D],0x31c69288814411~[AC,b,Ad,N,P,B,Ay,Q,U,D],0x31c69290414411~[AC,b,Ad,N,e,B,Ay,Q,U,D],0x1c65308814c1412~[AC,Ay,Ad,I,N,P,D,B,V,Aa],0x18e3110a14c1412~[AC,Ay,Ad,I,B,g,Ac,V,r,D],0x31c650a4444411~[AC,I,AF,Ab,H,Az,B,Q,U,D],0x31c62490282c11~[AC,B,b,Ad,g,Ay,Ac,V,r,D],0x31c62410a90c11~[AC,Ad,Ay,B,g,l,Ac,V,r,D],0x31c682a4440c11~[AC,Ad,N,P,Ay,B,l,Q,U,D],0x31d2808ca22411~[(L (A DK (M 7019 h)) a),k,Bu,Dm,AZ,y,Dn,Ay,r,D],0x31c68285222411~[AD,AF,Ab,H,Az,B,l,Q,U,D],0x31c61414492411~[AD,(L AR (.neg z)),Ay,P,B,l,y,Q,r,D],0x31c650a4444411~[AD,b,AL,Ab,H,Az,B,Q,U,D],0x31c69288814411~[AD,b,Ad,N,P,B,Ay,V,r,D],0x31c69288814411~[AD,b,Ad,N,P,B,Ay,Q,U,D],0x31c69290414411~[AD,b,Ad,N,e,B,Ay,Q,U,D],0x1c65308814c1412~[AD,Ay,Ad,I,N,P,D,B,V,Aa],0x18e3110a14c1412~[AD,Ay,Ad,I,B,g,Ac,V,r,D],0x31c650a4444411~[AD,I,AF,Ab,H,Az,B,Q,U,D],0x31c62490282c11~[AD,B,b,Ad,g,Ay,Ac,V,r,D],0x31c682a4440c11~[AD,Ad,N,P,Ay,B,l,Q,r,D],0x31d2808ca22411~[(L (A DR (M 7019 h)) a),k,Bu,Dm,AZ,y,Dn,Ay,r,D],0x31c68285222411~[Bg,AF,Ab,H,Az,B,l,Q,U,D],0x31c69288814411~[Bg,b,Ad,N,P,B,(L AV z),Q,U,D],0x31c650a4444411~[Bg,I,AF,Ab,H,Az,B,Q,U,D],0x31c682a4440c11~[Bg,Ad,N,P,(L AV z),B,l,Q,U,D],0x114c4185093c11~[Ae,j,H,I,AF,V,N,D,B,P],0x120a608d243c11~[Ae,j,N,H,V,y,D,B,l,P]]
def δk:=@ξT9 δk_c (by decide +kernel)
abbrev δl_c:List C:=[0x1c62298814c1412~[Bs,A9,Ad,I,N,D,B,P,V,Aa],0x18e3110a14c1412~[Bs,A9,Ad,I,B,g,Ac,V,r,D],0x31d23288244411~[Bs,I,AF,Az,Ab,B,Q,H,U,D],0x31c69110282c11~[Bs,B,b,Ad,N,P,A9,Q,U,D],0x31d23288244411~[A8,b,AL,Az,Ab,B,Q,H,U,D],0xe3114814c141413~[A8,D,A9,Ad,I,N,B,P,V,Aa],0x18e3110a14c1412~[A8,A9,Ad,I,B,g,Ac,V,r,D],0x31d23288244411~[A8,I,AF,Az,Ab,B,Q,H,U,D],0x31c69110282c11~[A8,B,b,Ad,N,P,A9,Q,U,D],0x1a4c7208282c11~[A8,B,b,Ad,N,e,r,D,A9,V],0x31d23288814411~[AX,b,Ad,N,P,B,Q,Bn,U,D],0x1c65308814c1412~[AX,Bn,Ad,I,N,P,D,B,V,Aa],0x18e3288814c1412~[AX,Bn,Ad,I,N,Ac,B,Q,U,D],0x18e3290414c1412~[AX,Bn,Ad,I,N,A6,B,Q,U,D],0x18e2190a14c1412~[AX,Bn,Ad,I,B,g,V,Ac,r,D],0x31c49190282c11~[AX,B,b,Ad,g,V,Bn,Ac,r,D],0x31c49205051c11~[Ch,w,B,b,Ad,g,Bn,Ac,r,D],0x18e2214234c1412~[Ch,Bn,Ad,w,I,B,g,Ac,r,D],0x349d0628881819~[BB,k,Ba,Bb,Dm,D,Dn,AZ,AB,Q],0x31d25110618281a~[BB,k,I,Ab,N,P,B,H,U,D],0x31d22190282c11~[BB,B,b,Ad,N,V,P,AB,r,D],0x31c49190282c11~[BB,B,b,Ad,g,V,AB,Ac,r,D],0x4188c70960b204a~[Ag,(L (A (A (S (A (S (S Fc (M 7 d)) (M 36 u)) Bz) (M 100 x)) (M 78 z)) BA) A4),(L (A BL d) Br),(J (A W x) a),(J u a),D,P,Q,Bt],0x5308e80920b204a~[Ag,(L (A (A (S (A (S (S (S Fd (M 77 d)) (M 7 u)) (M 36 x)) Bz) Di) (M 78 z)) BA) A4),(L (S (S n c) u) Br),(L (A W h) t),BS,Aa,P,(J d a),(L AA n)],0xe21a081360e884a~[Ag,Fv,Fw,Fx,(L (.neg n) c),BS,(J h a),P,(J u a)],0x1112819cc50c11~[Ag,D2,D4,(J BX B9),BP,(J (A h O) a),l,H,BY,P],0x1112819cc50c11~[Ag,D2,D4,(J BX B9),BP,(J (A h O) a),(L t x),(L A4 z),BY,P],0x1c48218383b83c5853~[Ag,Fx,Fv,(J (A W h) a),Fw,(L (.neg n) c),BS,P,(T u t)],0x3104819ca90c11~[AJ,(L z (S (A Bw W) Bc)),DY,BG,(L Ca Bv),Bd,(L (M 8 d) x),(T O (K 22)),e,(L AQ d)],0x519c480a4905822~[Dg,e,(L (S (A Bw c) d) z),(L z (S (A Cb x) (M 4 h))),(L (S d O) AP),(L (A x h) t),Ci,(L (M 8 n) u),w,(L AM n)]]
def δl:=@ξT9 δl_c (by decide +kernel)
abbrev δm_c:List C:=[0x6220612a4505822~[Dg,Ci,(L z (S (A Bw O) Bc)),DY,BG,(L Ca AP),Bd,(L (M 8 d) x),e,(L AM d)]]
def δm:=@ξT9 δm_c (by decide +kernel)
abbrev δn_c:List C:=[0x250c81415263fc31~[BC,r,s,H,B,b,m,g,V,Cj,Ac],0xa298e4484481c11~[BC,i,b,AL,k,H,e,U,D,B,v],0x148298e448443819~[BC,i,N,k,H,e,U,D,B,l,v],0x10caa4988146409ac3a~[BC,s,b,m,N,U,H,Cj,B,Q,P],0x7308832a8284c11~[BC,s,I,m,Cj,B,V,N,P,r,j],0xa41447305241c11~[(L (A (A Fn Di) (M 11 z)) a),w,s,H,y,r,j,Bu,AI,f,Cj],0x250c81415263fc31~[AN,r,s,H,B,b,m,g,V,Av,Ac],0x3410aa304474c11~[AN,H,k,AK,y,D,Av,B,e,l,Q],0x8190aa304474c11~[AN,H,k,AK,y,D,Av,B,e,V,l],0xa190a6089074c11~[AN,H,k,I,AK,y,D,B,e,V,Av],0xa190a6089074c11~[AN,H,k,I,AK,y,D,B,e,Q,Av],0x651ca4484481c11~[AN,i,b,AL,k,H,e,B,U,v,D],0x6520e5224221c11~[AN,i,AL,k,H,e,B,U,l,v,D],0x651ca4484481c11~[AN,i,I,AF,k,H,e,B,U,v,D],0x28432a4c40a20b710ac3a~[AN,s,b,m,N,U,H,B,Q,P,Av],0x730caa110284c11~[AN,s,I,m,N,P,Av,B,V,r,j],0xca4144448ce1819~[(L (A (A Eo (M 10000 h)) (M 909 z)) a),k,AZ,w,H,Ba,Bb,AI,f,Av,D],0x250ca40a1263fc31~[BD,r,s,H,b,m,g,B,V,AS,Ac],0xa298e4484481c11~[BD,i,b,AL,k,H,e,U,D,B,v],0x28432a42831e71010ac3a~[BD,s,U,N,b,m,H,B,Q,P,AS],0x730ca2228284c11~[BD,s,I,m,AS,N,P,B,V,r,j],0xa41447305241c11~[(L (A (A Fz (M 10001 h)) (M 1135 z)) a),w,s,H,y,r,j,Bu,AI,f,AS],0xa29824120693c11~[BT,j,H,i,b,AL,e,y,D,B,v],0x14219521418f3890fac3a~[BT,s,j,N,b,m,H,B,Q,P,AS],0x730ca2228284c11~[BT,s,I,m,AS,N,P,B,V,r,j],0x148398a222423819~[FG,w,k,H,Ba,Bb,AI,D,j,f,AS],0x2907304a24907021~[FG,w,s,H,Bu,AI,y,r,j,f,AS],0x639543208284c11~[Ah,H,b,m,N,e,V,AE,B,r,D],0x15482184309d3021~[Ah,H,k,b,i,P,D,e,l,v,B],0x1053284719029819~[Ah,H,k,e,i,U,P,v,D,B,l]]
def δn:=@ξT10 δn_c (by decide +kernel)
abbrev δo_c:List C:=[0x6a41cc511029819~[Ah,H,k,Ba,Bb,AI,D,AZ,f,AE,Q],0x15443044819d3021~[Ah,H,k,i,b,AL,y,D,e,v,B],0x15443082819d3021~[Ah,H,k,i,I,AF,P,D,e,v,B],0x639462229014c11~[Ah,H,I,f,Ax,N,Ac,Q,B,U,D],0x639464129014c11~[Ah,H,I,f,Ax,N,A6,Q,B,U,D],0x639443229014c11~[Ah,H,I,f,Ax,N,V,P,B,Aa,Bk],0x729843229014c11~[Ah,H,I,f,Ax,N,V,Ac,D,B,Aa],0x72906a418414c11~[Ah,H,I,N,D,f,Ax,V,A6,B,Aa],0x43946a408c14c11~[Ah,H,I,N,AY,f,Ax,V,B,Aa,Bt],0x151444320e34c11~[Ah,H,V,r,I,N,m,Au,B,AE,BQ],0x639462229014c11~[Ah,AB,I,f,Ax,N,Ac,Q,B,U,D],0x639464129014c11~[Ah,AB,I,f,Ax,N,A6,Q,B,U,D],0x639443229014c11~[Ah,AB,I,f,Ax,N,V,P,B,Aa,Bk],0x729843229014c11~[Ah,AB,I,f,Ax,N,V,Ac,D,B,Aa],0x72906a418414c11~[Ah,AB,I,N,D,f,Ax,V,A6,B,Aa],0x43946a408c14c11~[Ah,AB,I,N,AY,f,Ax,V,B,Aa,Bt],0x151444320e34c11~[Ah,AB,V,r,I,N,m,Au,B,AE,BQ],0x110e5198295603412~[Ah,AE,m,s,I,D,V,B,Aa,Bl,P],0x1188728c295603412~[Ah,AE,m,s,I,Q,B,U,g,D,Au],0x641caa10d219b8ac1a~[Ah,Bo,k,H,i,P,v,B,U,l,D],0x72886a310284c11~[Ah,Cf,I,m,N,D,AE,V,P,B,Aa],0xc3204e5489542412~[AT,i,As,b,H,B,U,Az,e,Q,D],0xc8a304a2424f021~[AT,k,H,f,(L AR (M (-3) Ai)),B,y,D,Av,e,Q],0xc8a304482a4f021~[AT,k,H,B,I,AK,y,D,Av,e,V],0xc8a304482a4f021~[AT,k,H,B,I,AK,y,D,Av,e,Q],0x3520c5111213c031~[AT,k,s,H,Ba,Bb,AI,D,f,Av,Q],0x14328921418fa4a0fac3a~[AT,s,U,N,b,m,H,P,B,Q,Av],0x730caa110284c11~[AT,s,I,m,N,P,Av,B,V,r,j],0x638ca1489482411~[AC,b,f,(L Ai AM),Ab,A9,Az,B,Q,U,D],0x63a48510558241413~[AC,Bf,N,m,I,Ab,B,g,H,U,D]]
def δo:=@ξT10 δo_c (by decide +kernel)
abbrev δp_c:List C:=[0x31c6548881541412~[AC,Bf,m,I,N,Ab,BK,B,Q,U,D],0x31d22190a1541412~[AC,Bf,m,I,B,N,Ab,AY,H,U,D],0x638ca1489482411~[AD,b,f,(L Ai AM),Ab,A9,Az,B,Q,U,D],0x63a48510558241413~[AD,Bf,N,m,I,Ab,B,g,H,U,D],0x31c6548881541412~[AD,Bf,m,I,N,Ab,BK,B,Q,U,D],0x31d22190a1541412~[AD,Bf,m,I,B,N,Ab,AY,H,U,D],0x638ca1489482411~[Bg,b,f,(L Ai AV),Ab,Ay,Az,B,Q,U,D],0x63a48510558241413~[Bg,AS,N,m,I,Ab,B,g,H,U,D],0x31c6548881541412~[Bg,AS,m,I,N,Ab,BK,B,Q,U,D],0x31d22190a1541412~[Bg,AS,m,I,B,N,Ab,AY,H,U,D],0x22146a0a1263fc31~[At,U,s,H,I,m,AE,Q,B,g,Au],0x639543208284c11~[At,H,b,m,N,e,V,AE,B,r,D],0x6388aa190284c11~[At,H,b,m,g,V,AE,B,Ac,r,D],0x82994710c814c11~[At,H,k,e,i,P,U,v,D,B,l],0x3520c7288814c11~[At,H,k,Ba,Bb,AI,AZ,D,f,AE,Q],0x15144431d034c11~[At,H,V,I,r,N,m,P,B,AE,(L W AA)],0xaa2192138903819~[At,i,b,AL,k,y,H,D,e,v,B],0xaa219220a0e3819~[At,i,k,I,AF,P,H,D,e,v,B],0x320e5508690d290dc1a~[At,Bo,k,H,i,P,v,B,U,l,D],0xaa410c910c27819~[At,k,b,i,N,H,D,e,l,v,B],0x2390a35050937c31~[At,s,H,I,m,AE,V,B,Bl,Aa,P],0x729066125480c11~[At,I,f,Ax,H,N,D,V,Bt,B,Aa],0x639462225480c11~[At,I,f,Ax,H,N,Ac,Q,B,U,D],0x639464125480c11~[At,I,f,Ax,H,N,A6,Q,B,U,D],0x731443225480c11~[At,I,f,Ax,H,N,V,P,B,Bk,Aa],0x729843225480c11~[At,I,f,Ax,H,N,V,Au,D,B,Aa],0x729843225480c11~[At,I,f,Ax,AB,N,V,P,D,B,Aa],0x5510c1120693c11~[Ae,j,H,i,b,AL,y,D,e,v,B],0x530544120693c11~[Ae,j,H,i,b,AL,Bo,v,y,D,B],0x530548208693c11~[Ae,j,H,i,b,Bo,l,v,y,D,B]]
def δp:=@ξT10 δp_c (by decide +kernel)
abbrev δq_c:List C:=[0x5328440a0693c11~[Ae,j,H,i,I,AF,N,P,v,D,B],0x5510c20a0693c11~[Ae,j,H,i,I,AF,N,D,e,v,B],0x532844404693c11~[Ae,j,H,i,I,l,N,P,v,D,B],0x229883520293c11~[Ae,j,H,I,f,A5,V,N,D,B,Au],0x2310a3520293c11~[Ae,j,H,I,f,A5,V,B,N,Bk,P],0x2310a3520293c11~[Ae,j,H,I,f,A5,V,B,Bl,D,P],0x229883520293c11~[Ae,j,H,I,f,A5,Q,N,D,B,Ac],0x2310a3520293c11~[Ae,j,H,I,f,A5,Q,B,g,D,Au],0x20946a219093c11~[Ae,j,H,I,N,m,AW,V,B,BQ,P],0xa114c40a0693c11~[Ae,j,H,V,b,m,N,D,B,P,AW],0xa29824120693c11~[Ae,j,H,V,I,AK,Bo,y,D,B,AW],0xa29824120693c11~[Ae,j,H,Q,I,AK,Bo,y,D,B,AW],0x229883520293c11~[Ae,j,AB,I,f,A5,V,N,D,B,P],0xa21469104c83c11~[Ae,j,I,y,AK,P,H,V,B,e,AW],0x428d48488c13c11~[Ae,j,I,N,P,H,f,A5,V,B,Bt],0x82982a10d243c11~[Ae,j,N,H,i,P,v,y,D,B,l],0x2310a3520293c11~[Ae,BP,H,I,f,A5,V,B,g,D,Ac],0x290608d2511c9021~[Ae,k,j,Bu,AI,H,Q,y,D,f,AW],0x14740cc928881819~[Ae,k,Ba,Bb,AI,H,D,Q,f,j,AW],0xa21469398224411~[Ae,I,AK,y,U,j,H,Q,B,e,AW],0x428d4849cc20c11~[Ae,I,N,U,j,H,f,A5,Q,B,A6],0x10aa304e240d3021~[Aj,H,i,b,AL,k,y,D,v,B,e],0x10aa4182710d3021~[Aj,H,i,b,k,y,D,l,v,B,e],0x10aa3082838d3021~[Aj,H,i,k,I,AF,P,D,v,B,e],0x64154238c814c11~[Aj,H,k,e,i,U,P,v,B,l,D],0x7214461a9014c11~[Aj,H,I,f,AG,V,N,AY,B,Bt,Aa],0x7118851a9014c11~[Aj,H,I,f,AG,V,B,N,Bk,P,Aa],0x638445511034c11~[Aj,H,V,I,AK,As,B,P,y,r,D],0x7214461a9014c11~[Aj,AB,I,f,AG,V,N,AY,B,Bt,Aa],0x7118851a9014c11~[Aj,AB,I,f,AG,V,B,N,Bk,P,Aa]]
def δq:=@ξT10 δq_c (by decide +kernel)
abbrev δr_c:List C:=[0x7114c41a8284c11~[Aj,Cf,I,m,As,V,N,D,B,P,Aa],0xa19ca8308244c11~[Aj,s,k,y,(L (S Cc d) O),r,f,AI,AZ,Q,As],0x3520e6288814c11~[Aj,s,k,Ba,Bb,AI,D,AZ,f,As,Q],0x7114c41a9014c11~[Aj,s,I,f,AG,V,N,D,B,Ac,Aa],0x2398851a9014c11~[Aj,s,I,f,AG,V,B,Bl,D,Aa,P],0x611c851a9014c11~[Aj,s,I,f,AG,V,B,g,r,Ac,D],0x2398851a9014c11~[Aj,s,I,f,AG,V,B,g,D,Aa,Au],0x6388851a9014c11~[Aj,s,I,f,AG,Q,B,N,Ac,U,D],0x6390451a9014c11~[Aj,s,I,f,AG,Q,B,N,A6,U,D],0x611c851a9014c11~[Aj,s,I,f,AG,Q,B,g,U,Au,D],0x72146a418414c11~[Aj,s,I,N,D,f,AG,V,B,A6,Aa],0xa31c820a0a34c11~[Aj,s,V,B,b,m,N,e,r,D,As],0x611d440a0a34c11~[Aj,s,V,B,b,m,g,As,r,Ac,D],0x63a8440a0a34c11~[Aj,s,Q,B,b,m,N,P,As,U,D],0x6410aa089271c11~[Bm,w,k,H,AK,y,As,B,e,l,D],0x6510a1121271c11~[Bm,w,k,H,I,AK,y,B,e,As,D],0x411541418e91c11~[Bm,w,s,r,D,I,m,As,B,Ac,g],0x412828298e91c11~[Bm,w,s,r,D,B,b,m,As,Ac,g],0x639542205091c11~[Bm,w,s,I,m,N,P,As,B,Aa,(T d t)],0x611caa42461c1c12~[Bm,N,I,w,H,f,AG,B,Aa,P,Bk],0x6520e9288811c11~[Bm,AZ,k,Ba,Bb,AI,H,r,f,As,D],0x18ea404a24907021~[Bm,AZ,s,H,Bu,AI,y,f,As,r,D],0x63a4851055c241413~[Bs,Av,N,m,I,Ab,B,g,H,U,D],0x31d2328881541412~[Bs,Av,m,I,N,Ab,B,Q,BK,U,D],0x31d22190a1541412~[Bs,Av,m,I,B,N,Ab,AY,H,U,D],0x63a4851055c241413~[A8,Av,N,m,I,Ab,B,g,H,U,D],0x31d2328881541412~[A8,Av,m,I,N,Ab,B,Q,BK,U,D],0x31d22190a1541412~[A8,Av,m,I,B,N,Ab,AY,H,U,D],0x31d2511061541412~[AX,As,m,I,Ab,N,AY,B,H,U,D],0x31d2520861541412~[AX,As,m,I,Ab,N,g,B,H,U,D]]
def δr:=@ξT10 δr_c (by decide +kernel)
abbrev δs_c:List C:=[0x63a0aa48c440c11~[AX,m,N,Ab,Q,H,As,B,l,U,D],0x63a462510a14411~[Ch,f,(L Cy AR),B,g,AG,Ab,w,AB,r,Bk],0x63a925110281c11~[BB,Ab,b,m,N,P,B,H,AE,U,D],0xc93954818881819~[BB,k,e,Ab,B3,f,Ax,B,U,(L AA z),D],0xa240c8139a0a684a~[Ag,Fg,(L (S (S c d) u) Cd),(L u (A c W)),(J (A W z) a),(J (S c h) Cc),Q,BS,P,(L t n)],0x22a0c419d2a0c031~[(L AA W),Ap,Ak,Al,Am,w,An,Ao,l,B,(T O A3)],0x22a0c419d2a0c031~[CP,Ap,Ak,Al,Am,w,An,Ao,l,B,(T O (K 24))],0x22a0c419d2a0c031~[(L AU W),Ap,Ak,Al,Am,w,An,Ao,l,B,(T O AM)],0x22a0c419d2a0c031~[CR,Ap,Ak,Al,Am,w,An,Ao,l,B,(T O (K 40))],0x22a0c419d2a0c031~[CS,Ap,Ak,Al,Am,w,An,Ao,l,B,(T O (K 48))],0x22a0c419d2a0c031~[CT,Ap,Ak,Al,Am,w,An,Ao,l,B,(T O (K 56))],0x22a0c419d2a0c031~[BN,Ap,Ak,Al,Am,w,An,Ao,l,B,(T O AV)],0x22a0c419d2a0c031~[CU,Ap,Ak,Al,Am,w,An,Ao,l,B,(T O (K 72))],0x22a0c419d2a0c031~[CV,Ap,Ak,Al,Am,w,An,Ao,l,B,(T O (K 80))],0x22a0c419d2a0c031~[CW,Ap,Ak,Al,Am,w,An,Ao,l,B,(T O (K 88))],0x22a0c419d2a0c031~[CX,Ap,Ak,Al,Am,w,An,Ao,l,B,(T O (K 96))],0x22a0c419d2a0c031~[CY,Ap,Ak,Al,Am,w,An,Ao,l,B,(T O (K 104))],0x22a0c419d2a0c031~[CZ,Ap,Ak,Al,Am,w,An,Ao,l,B,(T O (K 112))],0x22a0c419d2a0c031~[C0,Ap,Ak,Al,Am,w,An,Ao,l,B,(T O (K 120))],0x22a0c419d2a0c031~[BH,Ap,Ak,Al,Am,w,An,Ao,l,B,(T O (K 128))],0x22a0c419d2a0c031~[C2,Ap,Ak,Al,Am,w,An,Ao,l,B,(T O (K 136))],0x22a0c419d2a0c031~[C4,Ap,Ak,Al,Am,w,An,Ao,l,B,(T O (K 144))],0x22a0c419d2a0c031~[C5,Ap,Ak,Al,Am,w,An,Ao,l,B,(T O (K 152))],0x22a0c419d2a0c031~[C6,Ap,Ak,Al,Am,w,An,Ao,l,B,(T O (K 160))],0x22a0c419d2a0c031~[C7,Ap,Ak,Al,Am,w,An,Ao,l,B,(T O (K 168))],0x22a0c419d2a0c031~[C8,Ap,Ak,Al,Am,w,An,Ao,l,B,(T O (K 176))],0x22a0c419d2a0c031~[C9,Ap,Ak,Al,Am,w,An,Ao,l,B,(T O (K 184))],0x22a0c419d2a0c031~[Da,Ap,Ak,Al,Am,w,An,Ao,l,B,(T O (K 192))],0x22a0c419d2a0c031~[Db,Ap,Ak,Al,Am,w,An,Ao,l,B,(T O (K 200))],0x45419433a481819~[(T W A3),Bh,Ak,Al,Am,w,(L (M 16 O) (S d Ai)),Ao,l,B,Ac]]
def δs:=@ξT10 δs_c (by decide +kernel)
abbrev δt_c:List C:=[0xe65146222c284c11~[BC,s,I,AO,(L (K 128) Aw),N,i,Q,B,v,U,j],0x19472ad0448462819~[AN,i,Q,k,H,e,AH,(L Aw A3),B,U,As,D],0xe628d6a110284c11~[AN,s,I,AO,N,i,v,Ce,Q,B,U,j],0x2154312d0131d3021~[BD,H,k,y,b,AH,(L Aw AV),i,V,Bf,B,e],0xe62a86222c284c11~[BD,s,I,AO,(L AV Aw),N,i,Q,v,B,U,j],0x851a84b404c93c11~[BT,j,H,y,b,AH,(L Aw AV),i,Bf,V,B,e],0xe62a86222c284c11~[BT,s,I,AO,(L AV Aw),N,i,Q,v,B,U,j],0xc72ad42205034c11~[Ah,H,i,b,AO,N,P,v,BR,B,U,D],0x2a88b4182219d3021~[Ah,H,k,i,b,y,D,AH,CO,e,AW,B],0x6110e550c295e03412~[Ah,BR,AO,s,I,i,v,B,U,Bl,P,D],0xc72a962205034c11~[Ah,Cf,i,I,AO,N,P,BR,v,B,U,D],0x3288540c49584f021~[AT,k,(L AR (.neg Aw)),Ce,H,i,Q,l,B,e,As,D],0xe61956a110284c11~[AT,s,I,AO,N,i,v,Ce,B,Q,U,j],0x2cca09127188b021~[AT,FI,i,Q,k,H,Bo,AJ,As,D,(T Aw t)],0x2cca2246209cb021~[AT,FI,k,AJ,i,Q,H,e,As,D,(T Aw t)],0xc72ad42205034c11~[At,H,i,b,AO,N,P,v,BR,B,U,D],0x15445a0c909c43819~[At,i,b,k,y,H,D,AH,CO,e,AW,B],0x44398ab0a1434c11~[At,s,i,v,I,AO,BR,B,U,j,Bl,P],0xc72a8441a5680c11~[At,I,AH,CO,AB,i,N,P,v,B,U,D],0x851a5425a0263c11~[Ae,j,y,b,AH,BE,i,(L t Ai),H,V,B,e],0xaa22d06088693c11~[Ae,j,H,i,b,y,D,AH,BE,e,(L t Ai),B],0xa60a88b408693c11~[Ae,j,H,i,b,AH,BE,Bo,(L t Ai),y,D,B],0x165328440a0693c11~[Ae,j,H,i,b,AO,N,P,v,D,B,(L AA Aw)],0xc2215435a0293c11~[Ae,j,H,I,AH,BE,i,v,B,Bl,P,D],0xaa22d06104693c11~[Ae,j,AB,i,I,N,D,AH,BE,e,v,B],0xa6508835a0293c11~[Ae,j,AB,I,AH,BE,i,N,P,v,D,B],0x2154b4182710d3021~[Aj,H,i,b,k,y,D,AH,(L Aw AQ),AE,B,e],0xc72a8441ac284c11~[Aj,Cf,I,AO,(L AQ Aw),i,N,P,v,B,U,D],0xc7110aa1ad014c11~[Aj,s,I,AH,(L Aw AQ),i,v,B,Bl,P,U,D],0x8589433a425c1e6345853~[Ag,Ef,Eg,Ek,(J (A W c) a),(L A4 z),(J Ca B9),Q,(J Ai a),P,(L a Aw),(L t x)]]
def δt:=@ξT11 δt_c (by decide +kernel)
abbrev δu_c:List C:=[0x8589433a425c1e6345853~[Ag,Ef,Eg,Ek,(J (A W c) a),H,(J Ca B9),Q,(J Ai a),P,(L t Aw),l],0x41849194243ae0a684a~[Ag,(L (A (A (S (A (S (S Fc (M 7 u)) (M 36 z)) Bz) (M 100 Ai)) (M 78 Aw)) BA) A4),(L (S (S n c) u) (M 2 Aw)),(J (A BL u) B9),(L (.neg W) c),(J (A W Ai) a),(J (S n h) Cb),Q,(J z a),P,D,(T x a)],0x59448190ca0a60a684a~[Ag,Fg,(J (A W z) a),(L u (A c W)),(L CA Cd),(J CA (A (M 4 Aw) AA)),(J (S c h) Cc),Q,BS,P,BG,(L a Aw)],0x12a58d0221cc50c11~[Ag,(L (A (S BI (M 3 c)) W) (S Cc d)),(J (A (S n x) d) Cd),(J d (S (A (M 2 Aw) u) x)),j,BY,P,(J (S x h) Br),Q,Ce,(T Ai (K 11)),(T z (K 6))]]
def δu:=@ξT11 δu_c (by decide +kernel)
end
end ProximityPrize.SubmissionBinaryLower.W75.VCExtraLong74
open ProximityPrize.SubmissionBinaryLower.W75.VCExtraLong74
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 6400
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
private theorem u4V {j l:ℕ} {i b v k r e w g a z u n D:ℤ}
 (ft:Frame j l i b v k r e w g a z u n D) (lj:l+3<=j):
 let h:ℤ:=2^l
 let d:=h*D
 let t:=k-r+w
 0<h∧-h<=d/\8*h∣g/\h∣d/\h∣t/\
 (t<= -h\/h<=t\/t=0)/\(d<0-> (t<= -3*h\/3*h<=t\/t=h\/t= -h)/\2*h∣t-h):=by
 let h:ℤ:=2^l
 have hp:0<h:=by unfold h;positivity
 have hd:8*h∣(2:ℤ)^j:=by
   change (2:ℤ)^3*2^l∣_
   rw [mul_comm,<-pow_add];exact pow_dvd_pow _ lj
 have zz:h∣z:=(show h∣8*h from dvd_mul_left _ _).trans (hd.trans ft.zd)
 obtain ⟨v₀,hz⟩:=zz
 have hc:h*(u-v₀)=k-r+w:=by rw[mul_sub,<-hz];have ho:=ft.ord;change h*u=_ at ho;omega
 have lo: -h <= h*D:=by
  have h₁:D>= -1:=by have:=ft.lo;omega
  simpa only[mul_neg_one] using mul_le_mul_of_nonneg_left h₁ hp.le
 refine ⟨hp,lo,hd.trans ft.gd,dvd_mul_right _ _,⟨u-v₀,hc.symm⟩,?_,?_⟩
 ·rw [<-hc]
  rcases lt_trichotomy (u-v₀) 0 with h0|h0|h0
  ·left;simpa only[mul_neg_one] using mul_le_mul_of_nonneg_left (show u-v₀<= -1 by omega) hp.le
  ·right;right;rw[h0,mul_zero]
  ·right;left;simpa only[mul_one] using mul_le_mul_of_nonneg_left (show 1<=u-v₀ by omega) hp.le
 ·intro neg
  have nd:D<0:=lt_of_not_ge (fun dn=>not_lt.mpr (mul_nonneg hp.le dn) neg)
  have hmod:u%2=1:=by have:=ft.lo;omega
  obtain ⟨b₀,hb⟩:=hd.trans ft.zd
  have ev:v₀=8*b₀:=by apply mul_left_cancel₀ hp.ne';rw [<-hz,hb,mul_assoc,mul_left_comm]
  rw [<-hc]
  constructor
  ·rcases (show u-v₀<= -3\/3<=u-v₀\/u-v₀=1\/u-v₀= -1 by omega) with h0|h0|h0|h0
   ·left;simpa only[mul_comm h (-3)] using mul_le_mul_of_nonneg_left h0 hp.le
   ·right;left;simpa only[mul_comm h 3] using mul_le_mul_of_nonneg_left h0 hp.le
   ·right;right;left;rw[h0,mul_one]
   ·right;right;right;rw[h0,mul_neg_one]
  ·have he:2∣u-v₀-1:=by omega
   rw[mul_comm 2]
   simpa only[mul_sub,mul_one] using mul_dvd_mul_left h he
def VNN:ueU:=⟨3,10,0,2,-10,14,0,10,0⟩
theorem uCVQ {j l:ℕ} (lj:l+3<=j) (hl:l=6):VNN.Good72 1 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:64∣(2:ℤ)^l:=show (2:ℤ)^6∣2^l from pow_dvd_pow _ (by omega)
 have gd:512∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g-> 8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(2:ℤ)^l=64:=by rw[hl];decide
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd gg pd
 simp only [ueU.value,VNN,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false,if_false]
  omega
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·omega
 ·omega
 ·omega
def FaN:ueU:=⟨13,13,15,-2,-13,28,-50,13,0⟩
theorem uA8S {j l:ℕ} (lj:l+3<=j) (hl:l=2\/l=3):FaN.Good72 0 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:4∣(2:ℤ)^l:=show (2:ℤ)^2∣2^l from pow_dvd_pow _ (by omega)
 have gd:32∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g-> 8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(2:ℤ)^l=4\/(2:ℤ)^l=8:=by rcases hl with rfl|rfl<;>decide
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd gg pd
 simp only [ueU.value,FaN,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false,if_false]
  omega
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·omega
 ·have hb74:i=0/\v=0\/i=0/\v=1\/i=1/\v=0:=by clear*-ii iv vn;omega
  have he74:e=0\/e=1:=by clear*-en eu;omega
  rcases hb74 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>rcases he74 with rfl|rfl<;>first | omega | grind -ring (liaSteps:=2400)
 ·omega
def jMe:ueU:=⟨14,14,-15,-3,-13,17,-56,14,0⟩
theorem uA8T {j l:ℕ} (lj:l+3<=j) (hl:l=2\/l=3):jMe.Good72 0 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:4∣(2:ℤ)^l:=show (2:ℤ)^2∣2^l from pow_dvd_pow _ (by omega)
 have gd:32∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g-> 8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(2:ℤ)^l=4\/(2:ℤ)^l=8:=by rcases hl with rfl|rfl<;>decide
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd gg pd
 simp only [ueU.value,jMe,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false,if_false]
  have hb74:i=0/\v=0\/i=0/\v=1\/i=1/\v=0:=by clear*-ii iv vn;omega
  have he74:e=0\/e=1:=by clear*-en eu;omega
  rcases hb74 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>rcases he74 with rfl|rfl<;>first | omega | (have hw:w<=0\/1<=w:=(by omega);rcases hw with hw|hw<;>by_cases ht:r<=3<;>omega)
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·omega
 ·have hb74:i=0/\v=0\/i=0/\v=1\/i=1/\v=0:=by clear*-ii iv vn;omega
  have he74:e=0\/e=1:=by clear*-en eu;omega
  rcases hb74 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>rcases he74 with rfl|rfl<;>first | omega | grind -ring (liaSteps:=2400)
 ·have hb74:i=0/\v=0\/i=0/\v=1\/i=1/\v=0:=by clear*-ii iv vn;omega
  have he74:e=0\/e=1:=by clear*-en eu;omega
  have hgg:g=32\/g=64\/g>=96:=(by clear*-gd ge;omega)
  have pp:(2:ℤ)^l=8-> 8∣k-r+w:=by intro h8;rw[<-h8];exact tt
  clear*-hb74 he74 hgg an so wm wv wp va ve bn bi er td lo lh upp floor pos pp
  rcases hb74 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>rcases he74 with rfl|rfl<;>rcases hgg with gg|gg|gg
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
def VKc:ueU:=⟨5,5,-6,-1,-5,14,-2,5,0⟩
theorem uCVR {j l:ℕ} (lj:l+3<=j) (hl:l=2):VKc.Good72 1 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:4∣(2:ℤ)^l:=show (2:ℤ)^2∣2^l from pow_dvd_pow _ (by omega)
 have gd:32∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g-> 8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have parity (hn:(2:ℤ)^l*D<0):=(ng hn).2
 have lh:(2:ℤ)^l=4:=by rw[hl];decide
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd gg pd
 simp only [ueU.value,VKc,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false,if_false]
  omega
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·omega
 ·have hb74:i=0/\v=0\/i=0/\v=1\/i=1/\v=0:=by clear*-ii iv vn;omega
  have he74:e=0\/e=1:=by clear*-en eu;omega
  rcases hb74 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>rcases he74 with rfl|rfl<;>first | omega | grind -ring (liaSteps:=2400)
 ·have hb74:i=0/\v=0\/i=0/\v=1\/i=1/\v=0:=by clear*-ii iv vn;omega
  have he74:e=0\/e=1:=by clear*-en eu;omega
  have hgg:g=32\/g=64\/g>=96:=(by clear*-gd ge;omega)
  have pp:(2:ℤ)^l*D<0-> 8∣k-r+w-4:=by intro hn;specialize parity hn;rw[lh] at parity;exact parity
  clear*-hb74 he74 hgg an so wm wv wp va ve bn bi er td lo lh upp floor pos pp
  rcases hb74 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>rcases he74 with rfl|rfl<;>rcases hgg with gg|gg|gg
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
def VSC:ueU:=⟨3,13,0,3,-13,58,0,13,0⟩
theorem uCVS {j l:ℕ} (lj:l+3<=j) (hl:l=4):VSC.Good72 2 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:16∣(2:ℤ)^l:=show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)
 have gd:128∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g-> 8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(2:ℤ)^l=16:=by rw[hl];decide
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng tt dd gg pd
 simp only [ueU.value,VSC,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false,if_false]
  omega
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·omega
 ·omega
 ·omega
def Xck:ueU:=⟨3,13,0,3,-13,13,-14,13,5⟩
theorem uCVT {j l:ℕ} (lj:l+3<=j) (hl:l=6):Xck.Good72 4 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:64∣(2:ℤ)^l:=show (2:ℤ)^6∣2^l from pow_dvd_pow _ (by omega)
 have gd:512∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g-> 8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(2:ℤ)^l=64:=by rw[hl];decide
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng tt dd gg pd
 simp only [ueU.value,Xck,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false,if_false]
  have hb74:i=0/\v=0\/i=0/\v=1\/i=1/\v=0:=by clear*-ii iv vn;omega
  have he74:e=0\/e=1:=by clear*-en eu;omega
  rcases hb74 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>rcases he74 with rfl|rfl<;>first | omega | grind -ring (liaSteps:=2400)
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·omega
 ·omega
 ·omega
def VYN:ueU:=⟨7,7,-7,-1,-7,8,-28,7,0⟩
theorem uCVU {j l:ℕ} (lj:l+3<=j) (hl:4<=l):VYN.Good72 0 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:16∣(2:ℤ)^l:=show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)
 have gd:128∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g-> 8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(16:ℤ)<=2^l:=show (2:ℤ)^4<=2^l from pow_le_pow_right₀ (by decide) hl
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng tt dd gg pd
 simp only [ueU.value,VYN,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false,if_false]
  have hb74:i=0/\v=0\/i=0/\v=1\/i=1/\v=0:=by clear*-ii iv vn;omega
  have he74:e=0\/e=1:=by clear*-en eu;omega
  rcases hb74 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>rcases he74 with rfl|rfl<;>first | omega | (have hw:w<=0\/1<=w:=(by omega);rcases hw with hw|hw<;>by_cases ht:r<=3<;>omega)
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·omega
 ·omega
 ·omega
def Xd7:ueU:=⟨7,7,-6,-1,-7,8,-28,7,0⟩
theorem uCVV {j l:ℕ} (lj:l+3<=j) (hl:4<=l):Xd7.Good72 0 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:16∣(2:ℤ)^l:=show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)
 have gd:128∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g-> 8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(16:ℤ)<=2^l:=show (2:ℤ)^4<=2^l from pow_le_pow_right₀ (by decide) hl
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng tt dd gg pd
 simp only [ueU.value,Xd7,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false,if_false]
  have hb74:i=0/\v=0\/i=0/\v=1\/i=1/\v=0:=by clear*-ii iv vn;omega
  have he74:e=0\/e=1:=by clear*-en eu;omega
  rcases hb74 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>rcases he74 with rfl|rfl<;>first | omega | (have hw:w<=0\/1<=w:=(by omega);rcases hw with hw|hw<;>by_cases ht:r<=3<;>omega)
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·omega
 ·omega
 ·omega
set_option maxHeartbeats 12000000
def qBv:ueU:=⟨3399,3403,-2230,-680,-3397,8746,-9999,3398,0⟩
theorem jow {j l:ℕ} (lj:l+3 <= j) (hl:l=2):qBv.Good72 0 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:4∣(2:ℤ)^l:=show (2:ℤ)^2∣2^l from pow_dvd_pow _ (by omega)
 have hh75:2∣(2:ℤ)^l:=dvd_trans (by decide:(2:ℤ)∣4) pd
 have gd:32∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g-> 8*(2:ℤ)^l <= g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(2:ℤ)^l=4:=by rw[hl];decide
 have parity (hn:(2:ℤ)^l*D<0):=(ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [ueU.value,qBv,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false,if_false]
  have G:0 <= i:=by clear*-ii ii iv vn eu en;omega
  have s:0 <= v:=by clear*-vn ii iv vn eu en;omega
  have S:i+v <= 1:=by clear*-iv ii iv vn eu en;omega
  have x:0 <= e:=by clear*-en ii iv vn eu en;omega
  have V:e <= 1:=by clear*-eu ii iv vn eu en;omega
  have Q:0 <= r:=by clear*-rn ii iv vn eu en;omega
  have W:0 <= k+i:=by clear*-ki ii iv vn eu en;omega
  have H:4*v-3*i <= 2*k-w:=by clear*-so bn ii iv vn eu en;omega
  have m:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=by clear*-lo ii iv vn eu en;omega
  have N:4 <= ((2:ℤ)^l)/\((2:ℤ)^l) <= 4:=by clear*-lh ii iv vn eu en;omega
  have P:r-e <= 2*((r-e)/2)/\2*((r-e)/2) <= r-e:=by clear*-er ii iv vn eu en;omega
  have A:k-r+w <= -((2:ℤ)^l)\/((2:ℤ)^l) <= k-r+w\/k-r+w <= 0/\0 <= k-r+w:=by clear*-stp ii iv vn eu en;omega
  have C:g <= 0/\0 <= g:=by clear*-g0 ii iv vn eu en;omega
  have c:w <= r+i:=by clear*-wi ii iv vn eu en;omega
  have K:0 <= w∨-w <= k:=by clear*-zero ii iv vn eu en;omega
  have L:v <= 0\/2 <= r/\w <= 0:=by clear*-z3 ii iv vn eu en;omega
  have T:v <= 0\/0 <= w\/1-w <= k:=by clear*-z3 ii iv vn eu en;omega
  have B:i+v <= 0\/e <= 0:=by clear*-nd ii iv vn eu en;omega
  have F:r-k-w <= ((2:ℤ)^l*D)\/k-r+w <= ((2:ℤ)^l*D):=by clear*-zl ii iv vn eu en;omega
  have M:0 <= ((2:ℤ)^l*D)\/k-r+w-4 <= 2*4*((k-r+w-4)/8)/\2*4*((k-r+w-4)/8) <= k-r+w-4:=by clear*-parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have E:1+(3399)*k+(3403)*r+(-2230)*e+(-680)*w+(-3397)*g+(8746)*i+(-9999)*v+(3398)*((2:ℤ)^l*D) <= 0:=by clear*-hn g0;omega
  obtain F|F:=F
  ·obtain B|B:=B
   ·obtain K|K:=K
    ·obtain O|O:=lt_or_ge ((r-e)/2) 0
     ·exact δc 2 O P.1 V Q
     ·exact δl 19 E H F P.2 c Q C.1 O B G
    ·obtain O|O:=lt_or_ge ((r-e)/2) 0
     ·exact δc 2 O P.1 V Q
     ·exact δl 19 E H F P.2 c Q C.1 O B G
   ·obtain M|M:=M
    ·obtain L|L:=L
     ·linarith only[E,G,C,L,B,F,M,Q,H]
     ·linarith only[E,G,C,S,L,B,F,M,H]
    ·obtain A|A|A:=A
     ·linarith only[E,G,N,A,C,S,B,F,Q,H]
     ·obtain L|L:=L
      ·linarith only[E,G,N,A,C,c,L,B,F,Q]
      ·linarith only[E,G,N,A,C,S,L,B,F]
     ·obtain L|L:=L
      ·linarith only[E,G,A,C,L,B,F,Q,H]
      ·linarith only[E,G,A,C,S,L,B,F,H]
  ·obtain K|K:=K
   ·obtain B|B:=B
    ·obtain O|O:=lt_or_ge ((r-e)/2) 0
     ·exact δc 2 O P.1 V Q
     ·obtain M|M:=M
      ·linarith only[E,O,G,P,C,K,B,F,M,H]
      ·obtain A|A|A:=A
       ·obtain U|U:=lt_or_ge e 1
        ·linarith only[E,U,N,A,C,K,B,F,W,H]
        ·obtain f|f:=lt_or_ge ((r-e)/2) 2
         ·exact δj 0 f P.1 A W B s N.1 K V
         ·exact δs 3 E H K P.2 U m N.2 C.1 B f G
       ·exact δs 2 E P.2 F A c Q C.1 O N.1 B G
       ·linarith only[E,O,G,P,A,C,K,B,F,H]
    ·obtain M|M:=M
     ·linarith only[E,G,C,K,B,F,M,Q,H]
     ·obtain A|A|A:=A
      ·obtain o|o:=lt_or_ge i 1
       ·linarith only[E,o,N,A,C,K,B,F,W,H]
       ·linarith only[E,o,N,A,C,S,K,B,F,W]
      ·exact δl 20 E C.1 F A c B Q N.1 S G
      ·linarith only[E,A,C,K,B,F,Q,W,H]
   ·obtain B|B:=B
    ·obtain O|O:=lt_or_ge ((r-e)/2) 0
     ·exact δc 2 O P.1 V Q
     ·obtain M|M:=M
      ·linarith only[E,O,G,P,C,K,B,M,Q,H]
      ·obtain A|A|A:=A
       ·obtain U|U:=lt_or_ge ((r-e)/2) 2
        ·exact δf 11 U P.1 A K N.1 V
        ·linarith only[E,U,G,m,N,P,C,K,B,F,H]
       ·exact δs 2 E P.2 F A c Q C.1 O N.1 B G
       ·linarith only[E,O,G,P,A,C,K,B,F,H]
    ·obtain L|L:=L
     ·linarith only[E,G,C,K,L,B,F,Q,H]
     ·obtain M|M:=M
      ·linarith only[E,G,C,S,K,L,B,M,H]
      ·obtain A|A|A:=A
       ·obtain T|T|T:=T
        ·linarith only[E,G,N,A,C,K,T,B,F,H]
        ·linarith only[E,N,A,C,K,T,B,F,W,H]
        ·obtain f|f:=lt_or_ge v 1
         ·linarith only[E,f,G,N,A,C,L,T,B,F]
         ·obtain q|q:=lt_or_ge ((r-e)/2) 3
          ·linarith only[q,N,P,A,T,B]
          ·linarith only[E,q,G,m,N,P,C,S,T,x,H]
       ·exact δl 21 E C.1 F A L.2 B N.1 L.1 S G
       ·linarith only[E,G,A,C,S,L,B,F,H]
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have B:0 <= i:=by clear*-ii ii iv vn eu en;omega
  have C:e <= 1:=by clear*-eu ii iv vn eu en;omega
  have M:0 <= k+i:=by clear*-ki ii iv vn eu en;omega
  have E:4*v-3*i <= 2*k-w:=by clear*-so bn ii iv vn eu en;omega
  have F:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=by clear*-lo ii iv vn eu en;omega
  have G:4 <= ((2:ℤ)^l)/\((2:ℤ)^l) <= 4:=by clear*-lh ii iv vn eu en;omega
  have H:8*((2:ℤ)^l) <= g:=by clear*-upp ii iv vn eu en;omega
  have K:v <= e:=by clear*-ve ii iv vn eu en;omega
  have N:g <= r:=by clear*-gr ii iv vn eu en;omega
  have A:2*g <= w+r\/2*g-i <= r:=by clear*-far ii iv vn eu en;omega
  by_contra! hn
  have L:1+(3399)*k+(3403)*r+(-2230)*e+(-680)*w+(-3397)*g+(8746)*i+(-9999)*v+(3398)*((2:ℤ)^l*D) <= 0:=by clear*-hn;omega
  obtain A|A:=A
  ·exact δl 18 L E A N H B F K G.1 C
  ·linarith only[L,B,F,G,H,K,A,C,M,E]
 ·have N:0 <= i:=by clear*-ii ii iv vn eu en;omega
  have q:0 <= v:=by clear*-vn ii iv vn eu en;omega
  have V:i+v <= 1:=by clear*-iv ii iv vn eu en;omega
  have O:e <= 1:=by clear*-eu ii iv vn eu en;omega
  have s:0 <= r:=by clear*-rn ii iv vn eu en;omega
  have B:4*v-3*i <= 2*k-w:=by clear*-so bn ii iv vn eu en;omega
  have E:4 <= ((2:ℤ)^l)/\((2:ℤ)^l) <= 4:=by clear*-lh ii iv vn eu en;omega
  have C:r-e <= 2*((r-e)/2)/\2*((r-e)/2) <= r-e:=by clear*-er ii iv vn eu en;omega
  have F:8*((2:ℤ)^l) <= g:=by clear*-upp ii iv vn eu en;omega
  have W:v <= e:=by clear*-ve ii iv vn eu en;omega
  have A:k <= r-w/\r-w <= k:=by clear*-kn ii iv vn eu en;omega
  have P:g-((2:ℤ)^l*D) <= r+i:=by clear*-lg ii iv vn eu en;omega
  have L:v <= 0\/2 <= r:=by clear*-vr ii iv vn eu en;omega
  have T:g-((2:ℤ)^l*D) <= 4*((g-(2:ℤ)^l*D)/4)/\4*((g-(2:ℤ)^l*D)/4) <= g-((2:ℤ)^l*D):=by clear*-ds gd ii iv vn eu en;omega
  by_contra! hn
  have G:1+(3399)*k+(3403)*r+(-2230)*e+(-680)*w+(-3397)*g+(8746)*i+(-9999)*v+(3398)*((2:ℤ)^l*D) <= 0:=by clear*-hn;omega
  obtain c|c:=lt_or_ge ((r-e)/2) 0
  ·exact δc 2 c C.1 O s
  ·obtain L|L:=L
   ·obtain H|H:=lt_or_ge e 1
    ·linarith only[G,H,N,E,F,A,P,L,s,B]
    ·obtain S|S:=lt_or_ge k 0
     ·exact δg 1 c C.2 H A.2 B S V q
     ·obtain Q|Q:=lt_or_ge i 1
      ·obtain K|K:=lt_or_ge k 1
       ·exact δg 2 c C.2 H A.2 B Q K q
       ·obtain M|M:=lt_or_ge ((r-e)/2) 1
        ·linarith only[G,K,M,N,E,C,F,A,P,L,O]
        ·obtain U|U:=lt_or_ge ((g-(2:ℤ)^l*D)/4) 1
         ·linarith only[G,H,K,M,U,N,E,C,F,L,T,B]
         ·linarith only[G,U,N,E,F,A,P,L,T,O,B]
      ·linarith only[G,S,Q,E,F,A,P,L,O,B]
   ·obtain H|H:=lt_or_ge i 1
    ·obtain S|S:=lt_or_ge ((r-e)/2) 1
     ·exact δc 3 S C.1 L O
     ·obtain Q|Q:=lt_or_ge v 1
      ·obtain K|K:=lt_or_ge e 1
       ·linarith only[G,Q,K,N,E,F,A,P,L,B]
       ·obtain M|M:=lt_or_ge ((g-(2:ℤ)^l*D)/4) 1
        ·linarith only[G,S,Q,K,M,N,E,C,F,A,T,B]
        ·linarith only[G,Q,M,N,E,F,A,P,T,O,B]
      ·obtain K|K:=lt_or_ge k 3
       ·exact δg 5 H B A.2 C.2 W S K Q
       ·obtain M|M:=lt_or_ge ((g-(2:ℤ)^l*D)/4) 1
        ·linarith only[G,S,K,M,N,E,C,F,V,W,A,T]
        ·obtain U|U:=lt_or_ge ((r-e)/2) 2
         ·exact δg 6 H P T.2 C.1 O U M
         ·obtain f|f:=lt_or_ge ((g-(2:ℤ)^l*D)/4) 2
          ·linarith only[G,U,f,N,E,C,F,V,W,A,T,B]
          ·obtain m|m:=lt_or_ge ((r-e)/2) 4
           ·linarith only[H,f,m,C,P,T,O]
           ·obtain o|o:=lt_or_ge k 5
            ·linarith only[o,H,Q,m,C,W,A,B]
            ·linarith only[G,o,N,E,F,V,A,P,O,B]
    ·linarith only[G,H,E,F,V,A,P,L,O,B]
 ·have M:0 <= i:=by clear*-ii ii iv vn eu en;omega
  have x:0 <= v:=by clear*-vn ii iv vn eu en;omega
  have y:i+v <= 1:=by clear*-iv ii iv vn eu en;omega
  have xb:0 <= e:=by clear*-en ii iv vn eu en;omega
  have H:e <= 1:=by clear*-eu ii iv vn eu en;omega
  have K:4*v-3*i <= 2*k-w:=by clear*-so bn ii iv vn eu en;omega
  have P:0 <= a:=by clear*-an ii iv vn eu en;omega
  have G:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=by clear*-lo ii iv vn eu en;omega
  have A:4 <= ((2:ℤ)^l)/\((2:ℤ)^l) <= 4:=by clear*-lh ii iv vn eu en;omega
  have S:r-e <= 2*((r-e)/2)/\2*((r-e)/2) <= r-e:=by clear*-er ii iv vn eu en;omega
  have c:k-r+w <= 4*((k-r+w)/4)/\4*((k-r+w)/4) <= k-r+w:=by clear*-td ii iv vn eu en;omega
  have N:g <= 8*4*(g/32)/\8*4*(g/32) <= g:=by clear*-gd ii iv vn eu en;omega
  have m:8*((2:ℤ)^l) <= g:=by clear*-upp ii iv vn eu en;omega
  have s:v <= e:=by clear*-ve ii iv vn eu en;omega
  have B:w <= 2*g+a-r/\2*g+a-r <= w:=by clear*-wm ii iv vn eu en;omega
  have V:w <= 2*r+i-4*v:=by clear*-wv ii iv vn eu en;omega
  have o:5*w <= 4*g+4*r-2*e+5*i+2:=by clear*-wp ii iv vn eu en;omega
  have C:v <= 0\/a <= 1/\1 <= a:=by clear*-va ii iv vn eu en;omega
  have Q:0 <= ((2:ℤ)^l*D)\/k-r+w-4 <= 2*4*((k-r+w-4)/8)/\2*4*((k-r+w-4)/8) <= k-r+w-4:=by clear*-parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have E:1+(3399)*k+(3403)*r+(-2230)*e+(-680)*w+(-3397)*g+(8746)*i+(-9999)*v+(3398)*((2:ℤ)^l*D) <= 0:=by clear*-hn;omega
  obtain Q|Q:=Q
  ·linarith only[E,M,P,A,m,s,B,V,Q,H,K]
  ·obtain q|q:=lt_or_ge ((k-r+w)/4) 11
   ·obtain L|L:=lt_or_ge ((k-r+w-4)/8) 5
    ·obtain O|O:=lt_or_ge i 1
     ·obtain T|T:=lt_or_ge e 1
      ·linarith only[E,L,T,M,P,G,A,m,s,B,Q,K]
      ·obtain W|W:=lt_or_ge ((r-e)/2) 12
       ·linarith only[L,O,W,x,P,A,S,m,B,Q,H,K]
       ·obtain C|C:=C
        ·obtain F|F:=lt_or_ge (g/32) 2
         ·linarith only[E,T,W,F,M,P,G,A,S,N,B,C,K]
         ·linarith only[E,L,F,M,P,G,A,N,B,C,Q,H,K]
        ·obtain F|F:=lt_or_ge v 1
         ·linarith only[E,L,W,F,M,G,A,S,B,C,Q,H,K]
         ·obtain f|f:=lt_or_ge ((r-e)/2) 13
          ·linarith only[L,O,F,f,A,S,m,B,C,Q,H,K]
          ·linarith only[E,L,f,M,G,A,S,s,B,C,Q,H,K]
     ·linarith only[E,L,O,P,G,A,m,y,B,Q,H,K]
    ·linarith only[q,L,c,Q]
   ·obtain L|L:=lt_or_ge i 1
    ·obtain O|O:=lt_or_ge ((r-e)/2) 11
     ·exact δi 27 L o B.2 P m S.1 H O A.1
     ·obtain T|T:=lt_or_ge k 23
      ·obtain W|W:=lt_or_ge (g/32) 2
       ·linarith only[q,L,O,T,W,S,c,N,o,xb]
       ·linarith only[q,L,T,W,x,P,c,N,B,K]
      ·obtain C|C:=C
       ·obtain U|U:=lt_or_ge (g/32) 2
        ·linarith only[E,O,T,U,M,G,A,S,N,s,o,C]
        ·obtain F|F:=lt_or_ge e 1
         ·linarith only[E,U,F,M,P,G,A,N,B,V,C,K]
         ·obtain f|f:=lt_or_ge ((k-r+w)/4) 22
          ·linarith only[E,U,f,M,P,G,A,c,N,B,C,H,K]
          ·obtain xa|xa:=lt_or_ge (g/32) 3
           ·linarith only[E,f,xa,M,P,G,A,c,N,B,V,o,H]
           ·linarith only[E,xa,M,P,G,A,N,B,V,C,H,K]
       ·obtain U|U:=lt_or_ge v 1
        ·obtain F|F:=lt_or_ge (g/32) 2
         ·linarith only[E,O,T,U,F,M,G,A,S,N,s,B,C]
         ·linarith only[E,U,F,M,G,A,N,B,o,C,H,K]
        ·obtain F|F:=lt_or_ge (g/32) 2
         ·linarith only[E,q,U,F,M,G,A,c,N,B,V,C,H]
         ·linarith only[E,F,M,G,A,N,y,B,V,C,H,K]
    ·obtain O|O:=lt_or_ge (g/32) 2
     ·linarith only[E,q,L,O,x,G,A,c,N,V,o,H]
     ·linarith only[E,L,O,P,G,A,N,y,B,V,H,K]
def qaP:ueU:=⟨2501,2504,-4999,-482,-2499,6332,-9999,2500,7019⟩
theorem xBB {j l:ℕ} (lj:l+3 <= j) (hl:l=5):qaP.Good72 0 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:32∣(2:ℤ)^l:=show (2:ℤ)^5∣2^l from pow_dvd_pow _ (by omega)
 have hh75:2∣(2:ℤ)^l:=dvd_trans (by decide:(2:ℤ)∣32) pd
 have gd:256∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g-> 8*(2:ℤ)^l <= g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(2:ℤ)^l=32:=by rw[hl];decide
 have parity (hn:(2:ℤ)^l*D<0):=(ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [ueU.value,qaP,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false,if_false]
  have H:0 <= i:=by clear*-ii ii iv vn eu en;omega
  have m:0 <= v:=by clear*-vn ii iv vn eu en;omega
  have c:i+v <= 1:=by clear*-iv ii iv vn eu en;omega
  have P:e <= 1:=by clear*-eu ii iv vn eu en;omega
  have T:0 <= r:=by clear*-rn ii iv vn eu en;omega
  have y:0 <= k+i:=by clear*-ki ii iv vn eu en;omega
  have K:4*v-3*i <= 2*k-w:=by clear*-so bn ii iv vn eu en;omega
  have xa:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=by clear*-lo ii iv vn eu en;omega
  have F:32 <= ((2:ℤ)^l)/\((2:ℤ)^l) <= 32:=by clear*-lh ii iv vn eu en;omega
  have N:r-e <= 2*((r-e)/2)/\2*((r-e)/2) <= r-e:=by clear*-er ii iv vn eu en;omega
  have A:k-r+w <= -((2:ℤ)^l)\/((2:ℤ)^l) <= k-r+w\/k-r+w <= 0/\0 <= k-r+w:=by clear*-stp ii iv vn eu en;omega
  have S:0 <= ((2:ℤ)^l*D)\/k-r+w <= -3*((2:ℤ)^l)\/3*((2:ℤ)^l) <= k-r+w\/k-r+w <= ((2:ℤ)^l)/\((2:ℤ)^l) <= k-r+w\/k-r+w <= -((2:ℤ)^l)∧-((2:ℤ)^l) <= k-r+w:=by clear*-mov ii iv vn eu en;omega
  have C:g <= 0/\0 <= g:=by clear*-g0 ii iv vn eu en;omega
  have U:w <= r+i:=by clear*-wi ii iv vn eu en;omega
  have O:0 <= w∨-w <= k:=by clear*-zero ii iv vn eu en;omega
  have L:v <= 0\/2 <= r/\w <= 0:=by clear*-z3 ii iv vn eu en;omega
  have s:v <= 0\/0 <= w\/1-w <= k:=by clear*-z3 ii iv vn eu en;omega
  have B:i+v <= 0\/e <= 0:=by clear*-nd ii iv vn eu en;omega
  have W:r <= 0\/2 <= r\/w <= 0\/2 <= w\/k <= 1:=by clear*-sh ii iv vn eu en;omega
  have G:r-k-w <= ((2:ℤ)^l*D)\/k-r+w <= ((2:ℤ)^l*D):=by clear*-zl ii iv vn eu en;omega
  have f:0 <= ((2:ℤ)^l*D)\/k-r+w-32 <= 2*32*((k-r+w-32)/64)/\2*32*((k-r+w-32)/64) <= k-r+w-32:=by clear*-parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have E:1+(2501)*k+(2504)*r+(-4999)*e+(-482)*w+(-2499)*g+(6332)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)+(7019)*0 <= 0:=by clear*-hn g0;omega
  obtain f|f:=f
  ·obtain O|O:=O
   ·obtain B|B:=B
    ·obtain x|x:=lt_or_ge ((r-e)/2) 0
     ·exact δc 2 x N.1 P T
     ·obtain A|A|A:=A
      ·linarith only[E,F,A,C,O,B,f,P,y,K]
      ·exact δk 10 E A U T F.1 C.1 f P B H
      ·obtain q|q:=lt_or_ge e 1
       ·linarith only[E,q,A,C,O,B,f,T,K]
       ·obtain Q|Q:=lt_or_ge k 1
        ·exact δg 0 x N.2 q A.2 K Q B m
        ·exact δk 0 E A.1 N.2 x Q C.1 f P B H
    ·obtain L|L:=L
     ·linarith only[E,H,C,O,L,B,f,T,K]
     ·linarith only[E,H,C,c,O,L,B,f,K]
   ·obtain B|B:=B
    ·obtain x|x:=lt_or_ge ((r-e)/2) 0
     ·exact δc 2 x N.1 P T
     ·obtain A|A|A:=A
      ·linarith only[E,H,F,A,C,O,B,f,P,K]
      ·exact δk 10 E A U T F.1 C.1 f P B H
      ·obtain q|q:=lt_or_ge e 1
       ·linarith only[E,q,H,C,O,B,f,T,K]
       ·obtain Q|Q:=lt_or_ge k 1
        ·exact δg 0 x N.2 q A.2 K Q B m
        ·exact δk 0 E A.1 N.2 x Q C.1 f P B H
    ·obtain L|L:=L
     ·linarith only[E,H,C,O,L,B,f,T,K]
     ·obtain A|A|A:=A
      ·linarith only[E,H,F,A,C,c,O,B,f,K]
      ·exact δk 9 E A F.1 C.1 L.2 f L.1 B c H
      ·linarith only[E,H,A,C,c,L,B,f,K]
  ·obtain O|O:=O
   ·obtain G|G:=G
    ·obtain B|B:=B
     ·obtain V|V:=lt_or_ge ((r-e)/2) 0
      ·exact δc 2 V N.1 P T
      ·obtain A|A|A:=A
       ·linarith only[E,F,A,C,O,B,G,P,y,K]
       ·obtain W|W|W|W|W:=W
        ·exact δp 1 E F.1 A G C.1 U N.2 W V B H
        ·obtain M|M:=lt_or_ge ((r-e)/2) 1
         ·exact δc 3 M N.1 W P
         ·exact δp 0 E F.1 A G U N.2 M C.1 P B H
        ·exact δo 29 E F.1 U A G N.2 C.1 W V B H
        ·obtain M|M:=lt_or_ge ((r-e)/2) 1
         ·exact δf 10 M N.1 U B m W P
         ·exact δp 0 E F.1 A G U N.2 M C.1 P B H
        ·exact δf 5 m A U B F.1 W
       ·obtain Q|Q:=lt_or_ge e 1
        ·linarith only[E,Q,A,C,O,B,G,T,K]
        ·obtain M|M:=lt_or_ge k 1
         ·exact δg 0 V N.2 Q A.2 K M B m
         ·exact δk 7 E G A.1 N.2 V M C.1 P B H
     ·obtain A|A|A:=A
      ·linarith only[E,F,A,C,c,O,B,G,y,K]
      ·obtain L|L:=L
       ·exact δk 5 E F.1 A G U T H C.1 B L
       ·exact δk 6 E F.1 A G C.1 L.2 L.1 B c H
      ·obtain L|L:=L
       ·exact δh 0 E K G U T H C.1 B L
       ·linarith only[E,A,C,c,O,L,B,G,K]
    ·obtain B|B:=B
     ·obtain V|V:=lt_or_ge ((r-e)/2) 0
      ·exact δc 2 V N.1 P T
      ·obtain A|A|A:=A
       ·obtain Q|Q:=lt_or_ge e 1
        ·linarith only[E,Q,F,A,C,O,B,G,y,K]
        ·obtain M|M:=lt_or_ge ((r-e)/2) 16
         ·exact δj 3 M N.1 A y B m F.1 O P
         ·obtain S|S|S|S|S:=S
          ·linarith only[E,M,F,N,A,S,C,O,B,P,K]
          ·linarith only[E,xa,F,S,C,O,B,P,y,K]
          ·exact δd 5 F.1 A S
          ·exact δd 6 F.1 A S.2
          ·obtain o|o:=lt_or_ge k 1
           ·exact δh 5 Q N.2 S.2 F.2 K M o B m
           ·linarith only[E,M,o,H,N,C,O,B,G,P]
       ·exact δk 4 E G A U O C.1 F.1 P B H
       ·obtain Q|Q:=lt_or_ge e 1
        ·linarith only[E,Q,A,C,O,B,G,T,K]
        ·obtain M|M:=lt_or_ge k 1
         ·exact δg 0 V N.2 Q A.2 K M B m
         ·linarith only[E,V,M,H,N,C,O,B,G,P]
     ·obtain A|A|A:=A
      ·obtain q|q:=lt_or_ge i 1
       ·linarith only[E,q,F,A,C,O,B,G,y,K]
       ·linarith only[E,q,F,A,C,c,O,B,G,y]
      ·exact δk 2 E G A U T C.1 F.1 B c H
      ·obtain L|L:=L
       ·linarith only[E,A,C,O,L,B,G,T,K]
       ·linarith only[E,A,C,c,O,L,B,G,K]
   ·obtain G|G:=G
    ·obtain B|B:=B
     ·obtain V|V:=lt_or_ge ((r-e)/2) 0
      ·exact δc 2 V N.1 P T
      ·obtain A|A|A:=A
       ·linarith only[E,H,F,A,C,O,B,G,P,K]
       ·obtain W|W|W|W|W:=W
        ·exact δp 1 E F.1 A G C.1 U N.2 W V B H
        ·obtain M|M:=lt_or_ge ((r-e)/2) 1
         ·exact δc 3 M N.1 W P
         ·exact δp 0 E F.1 A G U N.2 M C.1 P B H
        ·exact δo 29 E F.1 U A G N.2 C.1 W V B H
        ·obtain M|M:=lt_or_ge ((r-e)/2) 1
         ·exact δf 10 M N.1 U B m W P
         ·exact δp 0 E F.1 A G U N.2 M C.1 P B H
        ·exact δf 5 m A U B F.1 W
       ·obtain Q|Q:=lt_or_ge e 1
        ·linarith only[E,Q,H,A,C,B,G,T,K]
        ·obtain M|M:=lt_or_ge k 1
         ·exact δg 0 V N.2 Q A.2 K M B m
         ·exact δk 7 E G A.1 N.2 V M C.1 P B H
     ·obtain A|A|A:=A
      ·linarith only[E,H,F,A,C,c,O,B,G,K]
      ·obtain L|L:=L
       ·exact δk 5 E F.1 A G U T H C.1 B L
       ·exact δk 6 E F.1 A G C.1 L.2 L.1 B c H
      ·obtain L|L:=L
       ·exact δh 0 E K G U T H C.1 B L
       ·linarith only[E,H,A,C,c,L,B,G,K]
    ·obtain B|B:=B
     ·obtain V|V:=lt_or_ge ((r-e)/2) 0
      ·exact δc 2 V N.1 P T
      ·obtain A|A|A:=A
       ·obtain Q|Q:=lt_or_ge e 1
        ·linarith only[E,Q,H,F,A,C,O,B,G,K]
        ·obtain M|M:=lt_or_ge ((r-e)/2) 16
         ·exact δf 16 M N.1 A O F.1 P
         ·obtain S|S|S|S|S:=S
          ·linarith only[E,M,H,N,S,C,O,B,P,K]
          ·linarith only[E,H,xa,F,S,C,O,B,P,K]
          ·exact δd 5 F.1 A S
          ·exact δd 6 F.1 A S.2
          ·obtain o|o:=lt_or_ge k 1
           ·exact δh 5 Q N.2 S.2 F.2 K M o B m
           ·exact δo 28 E G xa F.2 N.2 M o C.1 P B H
       ·exact δk 3 E G A U T C.1 F.1 P B H
       ·obtain Q|Q:=lt_or_ge e 1
        ·linarith only[E,Q,H,C,O,B,G,T,K]
        ·obtain M|M:=lt_or_ge k 1
         ·exact δg 0 V N.2 Q A.2 K M B m
         ·exact δk 1 E G A.2 N.2 V M C.1 P B H
     ·obtain L|L:=L
      ·linarith only[E,H,C,O,L,B,G,T,K]
      ·obtain A|A|A:=A
       ·obtain Q|Q:=lt_or_ge i 1
        ·obtain s|s|s:=s
         ·linarith only[E,H,F,A,C,O,s,B,G,K]
         ·linarith only[E,Q,F,A,C,O,s,B,G,K]
         ·obtain xb|xb:=lt_or_ge v 1
          ·linarith only[E,xb,H,F,A,C,L,s,B,G]
          ·obtain o|o:=lt_or_ge ((r-e)/2) 17
           ·exact δf 17 o N.1 A s F.1 B
           ·obtain S|S|S|S|S:=S
            ·linarith only[E,o,H,N,S,C,c,s,B,K]
            ·linarith only[E,H,xa,F,S,C,c,s,B,K]
            ·exact δd 5 F.1 A S
            ·exact δd 6 F.1 A S.2
            ·linarith only[E,o,H,xa,F,N,S,C,c,B,K]
        ·linarith only[E,Q,F,A,C,c,O,L,B,G]
       ·exact δk 8 E C.1 G A L.2 F.1 L.1 B c H
       ·linarith only[E,H,A,C,c,L,B,G,K]
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have B:0 <= i:=by clear*-ii ii iv vn eu en;omega
  have C:i+v <= 1:=by clear*-iv ii iv vn eu en;omega
  have M:0 <= k+i:=by clear*-ki ii iv vn eu en;omega
  have E:4*v-3*i <= 2*k-w:=by clear*-so bn ii iv vn eu en;omega
  have F:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=by clear*-lo ii iv vn eu en;omega
  have G:32 <= ((2:ℤ)^l)/\((2:ℤ)^l) <= 32:=by clear*-lh ii iv vn eu en;omega
  have H:8*((2:ℤ)^l) <= g:=by clear*-upp ii iv vn eu en;omega
  have K:v <= e:=by clear*-ve ii iv vn eu en;omega
  have N:g <= r:=by clear*-gr ii iv vn eu en;omega
  have A:5*g <= 4*r\/2*g <= w+r:=by clear*-fd ii iv vn eu en;omega
  by_contra! hn
  have L:1+(2501)*k+(2504)*r+(-4999)*e+(-482)*w+(-2499)*g+(6332)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)+(7019)*e <= 0:=by clear*-hn;omega
  obtain A|A:=A
  ·exact δk 11 L E A H K M F G.1 C B
  ·linarith only[L,B,F,G,H,C,K,N,A,E]
 ·have K:0 <= i:=by clear*-ii ii iv vn eu en;omega
  have T:i+v <= 1:=by clear*-iv ii iv vn eu en;omega
  have U:e <= 1:=by clear*-eu ii iv vn eu en;omega
  have W:0 <= r:=by clear*-rn ii iv vn eu en;omega
  have E:4*v-3*i <= 2*k-w:=by clear*-so bn ii iv vn eu en;omega
  have F:32 <= ((2:ℤ)^l)/\((2:ℤ)^l) <= 32:=by clear*-lh ii iv vn eu en;omega
  have N:r-e <= 2*((r-e)/2)/\2*((r-e)/2) <= r-e:=by clear*-er ii iv vn eu en;omega
  have G:8*((2:ℤ)^l) <= g:=by clear*-upp ii iv vn eu en;omega
  have B:v <= e:=by clear*-ve ii iv vn eu en;omega
  have C:k <= r-w/\r-w <= k:=by clear*-kn ii iv vn eu en;omega
  have L:g-((2:ℤ)^l*D) <= r+i:=by clear*-lg ii iv vn eu en;omega
  have A:v <= 0\/2 <= r:=by clear*-vr ii iv vn eu en;omega
  have V:g-((2:ℤ)^l*D) <= 32*((g-(2:ℤ)^l*D)/32)/\32*((g-(2:ℤ)^l*D)/32) <= g-((2:ℤ)^l*D):=by clear*-ds gd ii iv vn eu en;omega
  by_contra! hn
  have H:1+(2501)*k+(2504)*r+(-4999)*e+(-482)*w+(-2499)*g+(6332)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)+(7019)*e <= 0:=by clear*-hn;omega
  obtain A|A:=A
  ·linarith only[H,K,F,G,B,C,L,A,W,E]
  ·obtain O|O:=lt_or_ge i 1
   ·obtain P|P:=lt_or_ge v 1
    ·linarith only[H,P,K,F,G,B,C,L,A,E]
    ·obtain M|M:=lt_or_ge ((r-e)/2) 1
     ·exact δc 3 M N.1 A U
     ·obtain Q|Q:=lt_or_ge k 3
      ·exact δg 3 O E C.2 N.2 B M Q P
      ·obtain S|S:=lt_or_ge ((g-(2:ℤ)^l*D)/32) 1
       ·linarith only[H,M,Q,S,K,F,N,G,T,B,C,V]
       ·linarith only[H,S,K,F,G,B,C,L,V,U,E]
   ·linarith only[H,O,F,G,T,B,C,L,A,E]
 ·have T:0 <= i:=by clear*-ii ii iv vn eu en;omega
  have o:0 <= v:=by clear*-vn ii iv vn eu en;omega
  have q:i+v <= 1:=by clear*-iv ii iv vn eu en;omega
  have x:0 <= e:=by clear*-en ii iv vn eu en;omega
  have s:e <= 1:=by clear*-eu ii iv vn eu en;omega
  have W:4*v-3*i <= 2*k-w:=by clear*-so bn ii iv vn eu en;omega
  have L:0 <= a:=by clear*-an ii iv vn eu en;omega
  have O:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=by clear*-lo ii iv vn eu en;omega
  have E:32 <= ((2:ℤ)^l)/\((2:ℤ)^l) <= 32:=by clear*-lh ii iv vn eu en;omega
  have F:r-e <= 2*((r-e)/2)/\2*((r-e)/2) <= r-e:=by clear*-er ii iv vn eu en;omega
  have c:k-r+w <= 32*((k-r+w)/32)/\32*((k-r+w)/32) <= k-r+w:=by clear*-td ii iv vn eu en;omega
  have G:g <= 8*32*(g/256)/\8*32*(g/256) <= g:=by clear*-gd ii iv vn eu en;omega
  have f:8*((2:ℤ)^l) <= g:=by clear*-upp ii iv vn eu en;omega
  have Q:v <= e:=by clear*-ve ii iv vn eu en;omega
  have H:w <= 2*g+a-r/\2*g+a-r <= w:=by clear*-wm ii iv vn eu en;omega
  have U:w <= 2*r+i-4*v:=by clear*-wv ii iv vn eu en;omega
  have P:5*w <= 4*g+4*r-2*e+5*i+2:=by clear*-wp ii iv vn eu en;omega
  have K:v <= 0\/a <= 1/\1 <= a:=by clear*-va ii iv vn eu en;omega
  have m:0 <= ((2:ℤ)^l*D)\/k-r+w-32 <= 2*32*((k-r+w-32)/64)/\2*32*((k-r+w-32)/64) <= k-r+w-32:=by clear*-parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have M:1+(2501)*k+(2504)*r+(-4999)*e+(-482)*w+(-2499)*g+(6332)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)+(7019)*e <= 0:=by clear*-hn;omega
  obtain m|m:=m
  ·linarith only[M,T,L,E,f,q,Q,H,U,m,W]
  ·obtain V|V:=lt_or_ge ((k-r+w)/32) 11
   ·obtain C|C:=lt_or_ge ((k-r+w-32)/64) 5
    ·linarith only[M,C,T,L,O,E,f,q,Q,H,m,W]
    ·linarith only[V,C,c,m]
   ·obtain C|C:=lt_or_ge ((r-e)/2) 86
    ·obtain S|S:=lt_or_ge i 1
     ·obtain A|A:=lt_or_ge e 1
      ·exact δm 0 C S U H.2 L F.1 A f o E.1
      ·obtain B|B:=lt_or_ge ((r-e)/2) 85
       ·exact δi 29 S P H.2 L f F.1 s B E.1
       ·obtain N|N:=lt_or_ge k 182
        ·obtain y|y:=lt_or_ge (g/256) 2
         ·linarith only[V,S,A,B,N,y,F,c,G,P]
         ·linarith only[C,S,y,L,F,G,H,P,s]
        ·obtain K|K:=K
         ·obtain xa|xa:=lt_or_ge (g/256) 2
          ·linarith only[M,A,B,N,xa,T,O,E,F,G,P,K]
          ·linarith only[C,S,xa,L,F,G,H,P,s]
         ·exact δj 6 C P H.2 F.1 S f K.2 s E.1
     ·obtain A|A:=lt_or_ge e 1
      ·exact δl 29 C L H.2 U F.1 q A f o E.1
      ·obtain B|B:=lt_or_ge (g/256) 2
       ·linarith only[M,V,C,S,A,B,o,O,E,F,c,G,U]
       ·linarith only[C,B,o,L,F,G,q,H,P,s]
    ·obtain K|K:=K
     ·obtain A|A:=lt_or_ge i 1
      ·obtain B|B:=lt_or_ge k 182
       ·obtain N|N:=lt_or_ge (g/256) 2
        ·linarith only[V,C,A,B,N,F,c,G,P,x]
        ·linarith only[M,A,B,N,o,L,O,E,G,H,x,W]
       ·obtain N|N:=lt_or_ge (g/256) 2
        ·linarith only[M,C,B,N,T,O,E,F,G,Q,P,K]
        ·linarith only[M,N,T,L,O,E,G,Q,H,U,K,W]
      ·obtain B|B:=lt_or_ge (g/256) 2
       ·linarith only[M,V,C,A,B,O,E,F,c,G,Q,P,K]
       ·linarith only[M,A,B,L,O,E,G,Q,H,U,K,W]
     ·obtain A|A:=lt_or_ge (g/256) 2
      ·linarith only[M,V,C,A,T,O,E,F,c,G,Q,H,K,x]
      ·linarith only[M,A,T,O,E,G,q,Q,H,U,K,W]
def zZn:ueU:=⟨2501,2504,-4999,-482,-2499,6551,-9999,2500,7019⟩
theorem xFj {j l:ℕ} (lj:l+3 <= j) (hl:l=5):zZn.Good72 0 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:32∣(2:ℤ)^l:=show (2:ℤ)^5∣2^l from pow_dvd_pow _ (by omega)
 have hh75:2∣(2:ℤ)^l:=dvd_trans (by decide:(2:ℤ)∣32) pd
 have gd:256∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g-> 8*(2:ℤ)^l <= g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(2:ℤ)^l=32:=by rw[hl];decide
 have parity (hn:(2:ℤ)^l*D<0):=(ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [ueU.value,zZn,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false,if_false]
  have H:0 <= i:=by clear*-ii ii iv vn eu en;omega
  have f:0 <= v:=by clear*-vn ii iv vn eu en;omega
  have c:i+v <= 1:=by clear*-iv ii iv vn eu en;omega
  have P:e <= 1:=by clear*-eu ii iv vn eu en;omega
  have V:0 <= r:=by clear*-rn ii iv vn eu en;omega
  have s:0 <= k+i:=by clear*-ki ii iv vn eu en;omega
  have L:4*v-3*i <= 2*k-w:=by clear*-so bn ii iv vn eu en;omega
  have y:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=by clear*-lo ii iv vn eu en;omega
  have G:32 <= ((2:ℤ)^l)/\((2:ℤ)^l) <= 32:=by clear*-lh ii iv vn eu en;omega
  have M:r-e <= 2*((r-e)/2)/\2*((r-e)/2) <= r-e:=by clear*-er ii iv vn eu en;omega
  have A:k-r+w <= -((2:ℤ)^l)\/((2:ℤ)^l) <= k-r+w\/k-r+w <= 0/\0 <= k-r+w:=by clear*-stp ii iv vn eu en;omega
  have O:0 <= ((2:ℤ)^l*D)\/k-r+w <= -3*((2:ℤ)^l)\/3*((2:ℤ)^l) <= k-r+w\/k-r+w <= ((2:ℤ)^l)/\((2:ℤ)^l) <= k-r+w\/k-r+w <= -((2:ℤ)^l)∧-((2:ℤ)^l) <= k-r+w:=by clear*-mov ii iv vn eu en;omega
  have C:g <= 0/\0 <= g:=by clear*-g0 ii iv vn eu en;omega
  have W:w <= r+i:=by clear*-wi ii iv vn eu en;omega
  have Q:0 <= w∨-w <= k:=by clear*-zero ii iv vn eu en;omega
  have N:v <= 0\/2 <= r/\w <= 0:=by clear*-z3 ii iv vn eu en;omega
  have o:v <= 0\/0 <= w\/1-w <= k:=by clear*-z3 ii iv vn eu en;omega
  have B:i+v <= 0\/e <= 0:=by clear*-nd ii iv vn eu en;omega
  have U:r <= 0\/2 <= r\/w <= 0\/2 <= w\/k <= 1:=by clear*-sh ii iv vn eu en;omega
  have F:r-k-w <= ((2:ℤ)^l*D)\/k-r+w <= ((2:ℤ)^l*D):=by clear*-zl ii iv vn eu en;omega
  have q:0 <= ((2:ℤ)^l*D)\/k-r+w-32 <= 2*32*((k-r+w-32)/64)/\2*32*((k-r+w-32)/64) <= k-r+w-32:=by clear*-parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have E:1+(2501)*k+(2504)*r+(-4999)*e+(-482)*w+(-2499)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)+(7019)*0 <= 0:=by clear*-hn g0;omega
  obtain q|q:=q
  ·obtain A|A|A:=A
   ·exact δk 13 E A G.1 V C.1 q s P c H
   ·exact δk 22 E A W V G.1 C.1 q P c H
   ·obtain B|B:=B
    ·obtain xa|xa:=lt_or_ge ((r-e)/2) 0
     ·exact δc 2 xa M.1 P V
     ·obtain S|S:=lt_or_ge e 1
      ·linarith only[E,S,H,A,C,B,q,V,L]
      ·obtain x|x:=lt_or_ge k 1
       ·exact δg 0 xa M.2 S A.2 L x B f
       ·exact δk 12 E A.1 M.2 xa x C.1 q P B H
    ·obtain N|N:=N
     ·linarith only[E,H,A,C,N,B,q,V,L]
     ·linarith only[E,H,A,C,c,N,B,q,L]
  ·obtain Q|Q:=Q
   ·obtain F|F:=F
    ·obtain B|B:=B
     ·obtain S|S:=lt_or_ge ((r-e)/2) 0
      ·exact δc 2 S M.1 P V
      ·obtain A|A|A:=A
       ·linarith only[E,G,A,C,Q,B,F,P,s,L]
       ·obtain U|U|U|U|U:=U
        ·exact δp 5 E G.1 A F C.1 W M.2 U S B H
        ·obtain K|K:=lt_or_ge ((r-e)/2) 1
         ·exact δc 3 K M.1 U P
         ·exact δp 4 E G.1 A F W M.2 K C.1 P B H
        ·exact δp 3 E G.1 W A F M.2 C.1 U S B H
        ·obtain K|K:=lt_or_ge ((r-e)/2) 1
         ·exact δf 10 K M.1 W B f U P
         ·exact δp 4 E G.1 A F W M.2 K C.1 P B H
        ·exact δf 5 f A W B G.1 U
       ·obtain T|T:=lt_or_ge e 1
        ·linarith only[E,T,A,C,Q,B,F,V,L]
        ·obtain K|K:=lt_or_ge k 1
         ·exact δg 0 S M.2 T A.2 L K B f
         ·exact δk 20 E F A.1 M.2 S K C.1 P B H
     ·obtain A|A|A:=A
      ·linarith only[E,G,A,C,c,Q,B,F,s,L]
      ·obtain N|N:=N
       ·exact δk 18 E G.1 A F W V H C.1 B N
       ·exact δk 19 E G.1 A F C.1 N.2 N.1 B c H
      ·obtain N|N:=N
       ·exact δh 1 E L F W V H C.1 B N
       ·linarith only[E,A,C,c,Q,N,B,F,L]
    ·obtain B|B:=B
     ·obtain S|S:=lt_or_ge ((r-e)/2) 0
      ·exact δc 2 S M.1 P V
      ·obtain A|A|A:=A
       ·obtain T|T:=lt_or_ge e 1
        ·linarith only[E,T,G,A,C,Q,B,F,s,L]
        ·obtain K|K:=lt_or_ge ((r-e)/2) 16
         ·exact δj 3 K M.1 A s B f G.1 Q P
         ·obtain O|O|O|O|O:=O
          ·linarith only[E,K,G,M,A,O,C,Q,B,P,L]
          ·linarith only[E,y,G,O,C,Q,B,P,s,L]
          ·exact δd 5 G.1 A O
          ·exact δd 6 G.1 A O.2
          ·obtain m|m:=lt_or_ge k 1
           ·exact δh 5 T M.2 O.2 G.2 L K m B f
           ·linarith only[E,K,m,H,M,C,Q,B,F,P]
       ·exact δk 17 E F A W Q C.1 G.1 P B H
       ·obtain T|T:=lt_or_ge e 1
        ·linarith only[E,T,A,C,Q,B,F,V,L]
        ·obtain K|K:=lt_or_ge k 1
         ·exact δg 0 S M.2 T A.2 L K B f
         ·linarith only[E,S,K,H,M,C,Q,B,F,P]
     ·obtain A|A|A:=A
      ·obtain x|x:=lt_or_ge i 1
       ·linarith only[E,x,G,A,C,Q,B,F,s,L]
       ·linarith only[E,x,G,A,C,c,Q,B,F,s]
      ·exact δk 15 E F A W V C.1 G.1 B c H
      ·obtain N|N:=N
       ·linarith only[E,A,C,Q,N,B,F,V,L]
       ·linarith only[E,A,C,c,Q,N,B,F,L]
   ·obtain F|F:=F
    ·obtain B|B:=B
     ·obtain S|S:=lt_or_ge ((r-e)/2) 0
      ·exact δc 2 S M.1 P V
      ·obtain A|A|A:=A
       ·linarith only[E,H,G,A,C,Q,B,F,P,L]
       ·obtain U|U|U|U|U:=U
        ·exact δp 5 E G.1 A F C.1 W M.2 U S B H
        ·obtain K|K:=lt_or_ge ((r-e)/2) 1
         ·exact δc 3 K M.1 U P
         ·exact δp 4 E G.1 A F W M.2 K C.1 P B H
        ·exact δp 3 E G.1 W A F M.2 C.1 U S B H
        ·obtain K|K:=lt_or_ge ((r-e)/2) 1
         ·exact δf 10 K M.1 W B f U P
         ·exact δp 4 E G.1 A F W M.2 K C.1 P B H
        ·exact δf 5 f A W B G.1 U
       ·obtain T|T:=lt_or_ge e 1
        ·linarith only[E,T,H,A,C,B,F,V,L]
        ·obtain K|K:=lt_or_ge k 1
         ·exact δg 0 S M.2 T A.2 L K B f
         ·exact δk 20 E F A.1 M.2 S K C.1 P B H
     ·obtain A|A|A:=A
      ·linarith only[E,H,G,A,C,c,Q,B,F,L]
      ·obtain N|N:=N
       ·exact δk 18 E G.1 A F W V H C.1 B N
       ·exact δk 19 E G.1 A F C.1 N.2 N.1 B c H
      ·obtain N|N:=N
       ·exact δh 1 E L F W V H C.1 B N
       ·linarith only[E,H,A,C,c,N,B,F,L]
    ·obtain B|B:=B
     ·obtain S|S:=lt_or_ge ((r-e)/2) 0
      ·exact δc 2 S M.1 P V
      ·obtain A|A|A:=A
       ·obtain T|T:=lt_or_ge e 1
        ·linarith only[E,T,H,G,A,C,Q,B,F,L]
        ·obtain K|K:=lt_or_ge ((r-e)/2) 16
         ·exact δf 16 K M.1 A Q G.1 P
         ·obtain O|O|O|O|O:=O
          ·linarith only[E,K,H,M,O,C,Q,B,P,L]
          ·linarith only[E,H,y,G,O,C,Q,B,P,L]
          ·exact δd 5 G.1 A O
          ·exact δd 6 G.1 A O.2
          ·obtain m|m:=lt_or_ge k 1
           ·exact δh 5 T M.2 O.2 G.2 L K m B f
           ·exact δp 2 E F y G.2 M.2 K m C.1 P B H
       ·exact δk 16 E F A W V C.1 G.1 P B H
       ·obtain T|T:=lt_or_ge e 1
        ·linarith only[E,T,H,C,Q,B,F,V,L]
        ·obtain K|K:=lt_or_ge k 1
         ·exact δg 0 S M.2 T A.2 L K B f
         ·exact δk 14 E F A.2 M.2 S K C.1 P B H
     ·obtain N|N:=N
      ·linarith only[E,H,C,Q,N,B,F,V,L]
      ·obtain A|A|A:=A
       ·obtain T|T:=lt_or_ge i 1
        ·obtain o|o|o:=o
         ·linarith only[E,H,G,A,C,Q,o,B,F,L]
         ·linarith only[E,T,G,A,C,Q,o,B,F,L]
         ·obtain xb|xb:=lt_or_ge v 1
          ·linarith only[E,xb,H,G,A,C,N,o,B,F]
          ·obtain m|m:=lt_or_ge ((r-e)/2) 17
           ·exact δf 17 m M.1 A o G.1 B
           ·obtain O|O|O|O|O:=O
            ·linarith only[E,m,H,M,O,C,c,o,B,L]
            ·linarith only[E,H,y,G,O,C,c,o,B,L]
            ·exact δd 5 G.1 A O
            ·exact δd 6 G.1 A O.2
            ·linarith only[E,m,H,y,G,M,O,C,c,B,L]
        ·linarith only[E,T,G,A,C,c,Q,N,B,F]
       ·exact δk 21 E C.1 F A N.2 G.1 N.1 B c H
       ·linarith only[E,H,A,C,c,N,B,F,L]
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have B:0 <= i:=by clear*-ii ii iv vn eu en;omega
  have C:i+v <= 1:=by clear*-iv ii iv vn eu en;omega
  have M:0 <= k+i:=by clear*-ki ii iv vn eu en;omega
  have E:4*v-3*i <= 2*k-w:=by clear*-so bn ii iv vn eu en;omega
  have F:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=by clear*-lo ii iv vn eu en;omega
  have G:32 <= ((2:ℤ)^l)/\((2:ℤ)^l) <= 32:=by clear*-lh ii iv vn eu en;omega
  have H:8*((2:ℤ)^l) <= g:=by clear*-upp ii iv vn eu en;omega
  have K:v <= e:=by clear*-ve ii iv vn eu en;omega
  have N:g <= r:=by clear*-gr ii iv vn eu en;omega
  have A:5*g <= 4*r\/2*g <= w+r:=by clear*-fd ii iv vn eu en;omega
  by_contra! hn
  have L:1+(2501)*k+(2504)*r+(-4999)*e+(-482)*w+(-2499)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)+(7019)*e <= 0:=by clear*-hn;omega
  obtain A|A:=A
  ·exact δk 23 L E A H K M F G.1 C B
  ·linarith only[L,B,F,G,H,C,K,N,A,E]
 ·have K:0 <= i:=by clear*-ii ii iv vn eu en;omega
  have T:i+v <= 1:=by clear*-iv ii iv vn eu en;omega
  have U:e <= 1:=by clear*-eu ii iv vn eu en;omega
  have W:0 <= r:=by clear*-rn ii iv vn eu en;omega
  have E:4*v-3*i <= 2*k-w:=by clear*-so bn ii iv vn eu en;omega
  have F:32 <= ((2:ℤ)^l)/\((2:ℤ)^l) <= 32:=by clear*-lh ii iv vn eu en;omega
  have N:r-e <= 2*((r-e)/2)/\2*((r-e)/2) <= r-e:=by clear*-er ii iv vn eu en;omega
  have G:8*((2:ℤ)^l) <= g:=by clear*-upp ii iv vn eu en;omega
  have B:v <= e:=by clear*-ve ii iv vn eu en;omega
  have C:k <= r-w/\r-w <= k:=by clear*-kn ii iv vn eu en;omega
  have L:g-((2:ℤ)^l*D) <= r+i:=by clear*-lg ii iv vn eu en;omega
  have A:v <= 0\/2 <= r:=by clear*-vr ii iv vn eu en;omega
  have V:g-((2:ℤ)^l*D) <= 32*((g-(2:ℤ)^l*D)/32)/\32*((g-(2:ℤ)^l*D)/32) <= g-((2:ℤ)^l*D):=by clear*-ds gd ii iv vn eu en;omega
  by_contra! hn
  have H:1+(2501)*k+(2504)*r+(-4999)*e+(-482)*w+(-2499)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)+(7019)*e <= 0:=by clear*-hn;omega
  obtain A|A:=A
  ·linarith only[H,K,F,G,B,C,L,A,W,E]
  ·obtain O|O:=lt_or_ge i 1
   ·obtain P|P:=lt_or_ge v 1
    ·linarith only[H,P,K,F,G,B,C,L,A,E]
    ·obtain M|M:=lt_or_ge ((r-e)/2) 1
     ·exact δc 3 M N.1 A U
     ·obtain Q|Q:=lt_or_ge k 3
      ·exact δg 3 O E C.2 N.2 B M Q P
      ·obtain S|S:=lt_or_ge ((g-(2:ℤ)^l*D)/32) 1
       ·linarith only[H,M,Q,S,K,F,N,G,T,B,C,V]
       ·linarith only[H,S,K,F,G,B,C,L,V,U,E]
   ·linarith only[H,O,F,G,T,B,C,L,A,E]
 ·have T:0 <= i:=by clear*-ii ii iv vn eu en;omega
  have o:0 <= v:=by clear*-vn ii iv vn eu en;omega
  have q:i+v <= 1:=by clear*-iv ii iv vn eu en;omega
  have x:0 <= e:=by clear*-en ii iv vn eu en;omega
  have s:e <= 1:=by clear*-eu ii iv vn eu en;omega
  have W:4*v-3*i <= 2*k-w:=by clear*-so bn ii iv vn eu en;omega
  have L:0 <= a:=by clear*-an ii iv vn eu en;omega
  have O:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=by clear*-lo ii iv vn eu en;omega
  have E:32 <= ((2:ℤ)^l)/\((2:ℤ)^l) <= 32:=by clear*-lh ii iv vn eu en;omega
  have F:r-e <= 2*((r-e)/2)/\2*((r-e)/2) <= r-e:=by clear*-er ii iv vn eu en;omega
  have c:k-r+w <= 32*((k-r+w)/32)/\32*((k-r+w)/32) <= k-r+w:=by clear*-td ii iv vn eu en;omega
  have G:g <= 8*32*(g/256)/\8*32*(g/256) <= g:=by clear*-gd ii iv vn eu en;omega
  have f:8*((2:ℤ)^l) <= g:=by clear*-upp ii iv vn eu en;omega
  have Q:v <= e:=by clear*-ve ii iv vn eu en;omega
  have H:w <= 2*g+a-r/\2*g+a-r <= w:=by clear*-wm ii iv vn eu en;omega
  have U:w <= 2*r+i-4*v:=by clear*-wv ii iv vn eu en;omega
  have P:5*w <= 4*g+4*r-2*e+5*i+2:=by clear*-wp ii iv vn eu en;omega
  have K:v <= 0\/a <= 1/\1 <= a:=by clear*-va ii iv vn eu en;omega
  have m:0 <= ((2:ℤ)^l*D)\/k-r+w-32 <= 2*32*((k-r+w-32)/64)/\2*32*((k-r+w-32)/64) <= k-r+w-32:=by clear*-parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have M:1+(2501)*k+(2504)*r+(-4999)*e+(-482)*w+(-2499)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)+(7019)*e <= 0:=by clear*-hn;omega
  obtain m|m:=m
  ·linarith only[M,T,L,E,f,q,Q,H,U,m,W]
  ·obtain V|V:=lt_or_ge ((k-r+w)/32) 11
   ·obtain C|C:=lt_or_ge ((k-r+w-32)/64) 5
    ·linarith only[M,C,T,L,O,E,f,q,Q,H,m,W]
    ·linarith only[V,C,c,m]
   ·obtain C|C:=lt_or_ge ((r-e)/2) 86
    ·obtain S|S:=lt_or_ge i 1
     ·obtain A|A:=lt_or_ge e 1
      ·exact δm 0 C S U H.2 L F.1 A f o E.1
      ·obtain B|B:=lt_or_ge ((r-e)/2) 85
       ·exact δi 29 S P H.2 L f F.1 s B E.1
       ·obtain N|N:=lt_or_ge k 182
        ·obtain y|y:=lt_or_ge (g/256) 2
         ·linarith only[V,S,A,B,N,y,F,c,G,P]
         ·linarith only[C,S,y,L,F,G,H,P,s]
        ·obtain K|K:=K
         ·obtain xa|xa:=lt_or_ge (g/256) 2
          ·linarith only[M,A,B,N,xa,T,O,E,F,G,P,K]
          ·linarith only[C,S,xa,L,F,G,H,P,s]
         ·exact δj 6 C P H.2 F.1 S f K.2 s E.1
     ·obtain A|A:=lt_or_ge e 1
      ·exact δl 29 C L H.2 U F.1 q A f o E.1
      ·obtain B|B:=lt_or_ge (g/256) 2
       ·linarith only[M,V,C,S,A,B,o,O,E,F,c,G,U]
       ·linarith only[C,B,o,L,F,G,q,H,P,s]
    ·obtain K|K:=K
     ·obtain A|A:=lt_or_ge i 1
      ·obtain B|B:=lt_or_ge k 182
       ·obtain N|N:=lt_or_ge (g/256) 2
        ·linarith only[V,C,A,B,N,F,c,G,P,x]
        ·linarith only[M,A,B,N,o,L,O,E,G,H,x,W]
       ·obtain N|N:=lt_or_ge (g/256) 2
        ·linarith only[M,C,B,N,T,O,E,F,G,Q,P,K]
        ·linarith only[M,N,T,L,O,E,G,Q,H,U,K,W]
      ·obtain B|B:=lt_or_ge (g/256) 2
       ·linarith only[M,V,C,A,B,O,E,F,c,G,Q,P,K]
       ·linarith only[M,A,B,L,O,E,G,Q,H,U,K,W]
     ·obtain A|A:=lt_or_ge (g/256) 2
      ·linarith only[M,V,C,A,T,O,E,F,c,G,Q,H,K,x]
      ·linarith only[M,A,T,O,E,G,q,Q,H,U,K,W]
def qb6:ueU:=⟨2501,2505,-4999,-441,-2499,2943,-9999,2500,0⟩
theorem xBQ {j l:ℕ} (lj:l+3 <= j) (hl:4 <= l):qb6.Good72 0 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:16∣(2:ℤ)^l:=show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)
 have hh75:2∣(2:ℤ)^l:=dvd_trans (by decide:(2:ℤ)∣16) pd
 have gd:128∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g-> 8*(2:ℤ)^l <= g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(16:ℤ) <= 2^l:=show (2:ℤ)^4 <= 2^l from pow_le_pow_right₀ (by decide) hl
 have parity (hn:(2:ℤ)^l*D<0):=(ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [ueU.value,qb6,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false,if_false]
  have N:0 <= i:=by clear*-ii ii iv vn eu en;omega
  have S:0 <= v:=by clear*-vn ii iv vn eu en;omega
  have H:i+v <= 1:=by clear*-iv ii iv vn eu en;omega
  have P:e <= 1:=by clear*-eu ii iv vn eu en;omega
  have xb:0 <= r:=by clear*-rn ii iv vn eu en;omega
  have L:0 <= k+i:=by clear*-ki ii iv vn eu en;omega
  have m:4*v-3*i <= 2*k-w:=by clear*-so bn ii iv vn eu en;omega
  have xY:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=by clear*-lo ii iv vn eu en;omega
  have V:16 <= ((2:ℤ)^l):=by clear*-lh ii iv vn eu en;omega
  have C:r-e <= 2*((r-e)/2)/\2*((r-e)/2) <= r-e:=by clear*-er ii iv vn eu en;omega
  have M:k-r+w <= -((2:ℤ)^l)\/((2:ℤ)^l) <= k-r+w\/k-r+w <= 0/\0 <= k-r+w:=by clear*-stp ii iv vn eu en;omega
  have W:0 <= ((2:ℤ)^l*D)\/k-r+w <= -3*((2:ℤ)^l)\/3*((2:ℤ)^l) <= k-r+w\/k-r+w <= ((2:ℤ)^l)/\((2:ℤ)^l) <= k-r+w\/k-r+w <= -((2:ℤ)^l)∧-((2:ℤ)^l) <= k-r+w:=by clear*-mov ii iv vn eu en;omega
  have B:g <= 0/\0 <= g:=by clear*-g0 ii iv vn eu en;omega
  have xa:w <= r+i:=by clear*-wi ii iv vn eu en;omega
  have K:0 <= w∨-w <= k:=by clear*-zero ii iv vn eu en;omega
  have O:v <= 0\/2 <= r/\w <= 0:=by clear*-z3 ii iv vn eu en;omega
  have q:v <= 0\/0 <= w\/1-w <= k:=by clear*-z3 ii iv vn eu en;omega
  have A:i+v <= 0\/e <= 0:=by clear*-nd ii iv vn eu en;omega
  have y:r <= 0\/2 <= r\/w <= 0\/2 <= w\/k <= 1:=by clear*-sh ii iv vn eu en;omega
  have G:r-k-w <= ((2:ℤ)^l*D)\/k-r+w <= ((2:ℤ)^l*D):=by clear*-zl ii iv vn eu en;omega
  have E:g-((2:ℤ)^l*D) <= 16*((g-(2:ℤ)^l*D)/16)/\16*((g-(2:ℤ)^l*D)/16) <= g-((2:ℤ)^l*D):=by clear*-ds gd ii iv vn eu en;omega
  have xZ:r-((2:ℤ)^l)-e <= 2*((r-(2:ℤ)^l-e)/2)/\2*((r-(2:ℤ)^l-e)/2) <= r-((2:ℤ)^l)-e:=by clear*-er hh75 ii iv vn eu en;omega
  by_contra! hn
  have F:1+(2501)*k+(2505)*r+(-4999)*e+(-441)*w+(-2499)*g+(2943)*i+(-9999)*v+(2500)*((2:ℤ)^l*D) <= 0:=by clear*-hn g0;omega
  obtain K|K:=K
  ·obtain G|G:=G
   ·obtain A|A:=A
    ·obtain x|x:=lt_or_ge ((r-e)/2) 0
     ·exact δc 2 x C.1 P xb
     ·obtain M|M|M:=M
      ·linarith only[F,V,M,B,K,A,G,P,L,m]
      ·obtain y|y|y|y|y:=y
       ·exact δr 27 F V M G B.1 xa C.2 y x A N
       ·obtain c|c:=lt_or_ge ((r-e)/2) 1
        ·exact δc 3 c C.1 y P
        ·exact δr 26 F V M G xa C.2 B.1 P c A N
       ·exact δr 25 F V xa M G C.2 B.1 y x A N
       ·obtain c|c:=lt_or_ge ((r-e)/2) 1
        ·exact δf 10 c C.1 xa A S y P
        ·exact δr 26 F V M G xa C.2 B.1 P c A N
       ·exact δf 4 S M xa A V y
      ·obtain s|s:=lt_or_ge e 1
       ·linarith only[F,s,M,B,K,A,G,xb,m]
       ·obtain c|c:=lt_or_ge k 1
        ·exact δg 0 x C.2 s M.2 m c A S
        ·exact δl 7 F G M.1 c C.2 B.1 P x A N
    ·obtain M|M|M:=M
     ·linarith only[F,V,M,B,H,K,A,G,L,m]
     ·obtain O|O:=O
      ·exact δl 5 F N V M G xa B.1 xb A O
      ·exact δl 6 F V M G B.1 O.2 O.1 A H N
     ·obtain O|O:=O
      ·linarith only[F,M,B,K,O,A,G,xb,m]
      ·linarith only[F,M,B,H,K,O,A,G,m]
   ·obtain A|A:=A
    ·obtain x|x:=lt_or_ge ((r-e)/2) 0
     ·exact δc 2 x C.1 P xb
     ·obtain M|M|M:=M
      ·obtain s|s:=lt_or_ge ((r-e)/2) 8
       ·exact δj 2 s C.1 M L A S V K P
       ·obtain c|c:=lt_or_ge e 1
        ·linarith only[F,s,c,C,B,K,A,G,L,m]
        ·obtain W|W|W|W|W:=W
         ·linarith only[F,s,V,C,M,W,B,K,A,P,m]
         ·linarith only[F,xY,V,W,B,K,A,P,L,m]
         ·exact δd 3 V M W
         ·exact δd 4 V M W.2
         ·obtain Q|Q:=lt_or_ge k 1
          ·obtain f|f:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 1
           ·linarith only[F,s,Q,f,C,B,K,A,E,P,m]
           ·obtain U|U:=lt_or_ge ((r-(2:ℤ)^l-e)/2) 0
            ·exact δi 25 U xZ.1 M L A S K P
            ·exact δh 4 U xZ.2 W.2 c m Q A S
          ·linarith only[F,s,Q,N,C,B,K,A,G,P]
      ·exact δl 8 F B.1 G M xa xb V P A N
      ·obtain s|s:=lt_or_ge e 1
       ·linarith only[F,s,M,B,K,A,G,xb,m]
       ·obtain c|c:=lt_or_ge k 1
        ·exact δg 0 x C.2 s M.2 m c A S
        ·linarith only[F,x,c,N,C,B,K,A,G,P]
    ·obtain M|M|M:=M
     ·obtain xW|xW:=lt_or_ge ((r-e)/2) 8
      ·linarith only[xW,S,V,C,M,H,K,A,L]
      ·obtain W|W|W|W|W:=W
       ·linarith only[F,xW,V,C,M,W,B,H,K,A,m]
       ·linarith only[F,xY,V,W,B,H,K,A,L,m]
       ·exact δd 3 V M W
       ·exact δd 4 V M W.2
       ·obtain O|O:=O
        ·obtain T|T:=lt_or_ge w 1
         ·obtain Q|Q:=lt_or_ge i 1
          ·linarith only[F,xW,Q,C,B,K,O,A,G,L]
          ·obtain f|f:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 2
           ·linarith only[F,xW,T,Q,f,C,B,O,A,E,L]
           ·obtain U|U:=lt_or_ge ((r-e)/2) 16
            ·exact δs 29 U C.1 G L H S E.2 B.1 K A f
            ·obtain o|o:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 3
             ·linarith only[F,U,o,T,Q,C,B,O,A,E,L]
             ·obtain xc|xc:=lt_or_ge ((r-e)/2) 24
              ·exact δs 6 o E.2 G L H S C.1 B.1 K A xc
              ·obtain xd|xd:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 4
               ·linarith only[F,xc,xd,T,Q,C,B,O,A,E,L]
               ·obtain xe|xe:=lt_or_ge ((r-e)/2) 32
                ·exact δs 7 xd E.2 G L H S C.1 B.1 K A xe
                ·obtain xf|xf:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 5
                 ·linarith only[F,xe,xf,T,Q,C,B,O,A,E,L]
                 ·obtain xg|xg:=lt_or_ge ((r-e)/2) 40
                  ·exact δs 8 xf E.2 G L H S C.1 B.1 K A xg
                  ·obtain xh|xh:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 6
                   ·linarith only[F,xg,xh,T,Q,C,B,O,A,E,L]
                   ·obtain xi|xi:=lt_or_ge ((r-e)/2) 48
                    ·exact δs 9 xh E.2 G L H S C.1 B.1 K A xi
                    ·obtain xj|xj:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 7
                     ·linarith only[F,xi,xj,T,Q,C,B,O,A,E,L]
                     ·obtain xk|xk:=lt_or_ge ((r-e)/2) 56
                      ·exact δs 10 xj E.2 G L H S C.1 B.1 K A xk
                      ·obtain xl|xl:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 8
                       ·linarith only[F,xk,xl,T,Q,C,B,O,A,E,L]
                       ·obtain xm|xm:=lt_or_ge ((r-e)/2) 64
                        ·exact δs 11 xl E.2 G L H S C.1 B.1 K A xm
                        ·obtain xn|xn:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 9
                         ·linarith only[F,xm,xn,T,Q,C,B,O,A,E,L]
                         ·obtain xo|xo:=lt_or_ge ((r-e)/2) 72
                          ·exact δs 12 xn E.2 G L H S C.1 B.1 K A xo
                          ·obtain xp|xp:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 10
                           ·linarith only[F,xo,xp,T,Q,C,B,O,A,E,L]
                           ·obtain xq|xq:=lt_or_ge ((r-e)/2) 80
                            ·exact δs 13 xp E.2 G L H S C.1 B.1 K A xq
                            ·obtain xr|xr:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 11
                             ·linarith only[F,xq,xr,T,Q,C,B,O,A,E,L]
                             ·obtain xs|xs:=lt_or_ge ((r-e)/2) 88
                              ·exact δs 14 xr E.2 G L H S C.1 B.1 K A xs
                              ·obtain xt|xt:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 12
                               ·linarith only[F,xs,xt,T,Q,C,B,O,A,E,L]
                               ·obtain xu|xu:=lt_or_ge ((r-e)/2) 96
                                ·exact δs 15 xt E.2 G L H S C.1 B.1 K A xu
                                ·obtain xv|xv:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 13
                                 ·linarith only[F,xu,xv,T,Q,C,B,O,A,E,L]
                                 ·obtain xw|xw:=lt_or_ge ((r-e)/2) 104
                                  ·exact δs 16 xv E.2 G L H S C.1 B.1 K A xw
                                  ·obtain xx|xx:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 14
                                   ·linarith only[F,xw,xx,T,Q,C,B,O,A,E,L]
                                   ·obtain xy|xy:=lt_or_ge ((r-e)/2) 112
                                    ·exact δs 17 xx E.2 G L H S C.1 B.1 K A xy
                                    ·obtain xz|xz:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 15
                                     ·linarith only[F,xy,xz,T,Q,C,B,O,A,E,L]
                                     ·obtain xA|xA:=lt_or_ge ((r-e)/2) 120
                                      ·exact δs 18 xz E.2 G L H S C.1 B.1 K A xA
                                      ·obtain xB|xB:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 16
                                       ·linarith only[F,xA,xB,T,Q,C,B,O,A,E,L]
                                       ·obtain xC|xC:=lt_or_ge ((r-e)/2) 128
                                        ·exact δs 19 xB E.2 G L H S C.1 B.1 K A xC
                                        ·obtain xD|xD:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 17
                                         ·linarith only[F,xC,xD,T,Q,C,B,O,A,E,L]
                                         ·obtain xE|xE:=lt_or_ge ((r-e)/2) 136
                                          ·exact δs 20 xD E.2 G L H S C.1 B.1 K A xE
                                          ·obtain xF|xF:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 18
                                           ·linarith only[F,xE,xF,T,Q,C,B,O,A,E,L]
                                           ·obtain xG|xG:=lt_or_ge ((r-e)/2) 144
                                            ·exact δs 21 xF E.2 G L H S C.1 B.1 K A xG
                                            ·obtain xH|xH:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 19
                                             ·linarith only[F,xG,xH,T,Q,C,B,O,A,E,L]
                                             ·obtain xI|xI:=lt_or_ge ((r-e)/2) 152
                                              ·exact δs 22 xH E.2 G L H S C.1 B.1 K A xI
                                              ·obtain xJ|xJ:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 20
                                               ·linarith only[F,xI,xJ,T,Q,C,B,O,A,E,L]
                                               ·obtain xK|xK:=lt_or_ge ((r-e)/2) 160
                                                ·exact δs 23 xJ E.2 G L H S C.1 B.1 K A xK
                                                ·obtain xL|xL:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 21
                                                 ·linarith only[F,xK,xL,T,Q,C,B,O,A,E,L]
                                                 ·obtain xM|xM:=lt_or_ge ((r-e)/2) 168
                                                  ·exact δs 24 xL E.2 G L H S C.1 B.1 K A xM
                                                  ·obtain xN|xN:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 22
                                                   ·linarith only[F,xM,xN,T,Q,C,B,O,A,E,L]
                                                   ·obtain xO|xO:=lt_or_ge ((r-e)/2) 176
                                                    ·exact δs 25 xN E.2 G L H S C.1 B.1 K A xO
                                                    ·obtain xP|xP:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 23
                                                     ·linarith only[F,xO,xP,T,Q,C,B,O,A,E,L]
                                                     ·obtain xQ|xQ:=lt_or_ge ((r-e)/2) 184
                                                      ·exact δs 26 xP E.2 G L H S C.1 B.1 K A xQ
                                                      ·obtain xR|xR:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 24
                                                       ·linarith only[F,xQ,xR,T,Q,C,B,O,A,E,L]
                                                       ·obtain xS|xS:=lt_or_ge ((r-e)/2) 192
                                                        ·exact δs 27 xR E.2 G L H S C.1 B.1 K A xS
                                                        ·obtain xT|xT:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 25
                                                         ·linarith only[F,xS,xT,T,Q,C,B,O,A,E,L]
                                                         ·obtain xU|xU:=lt_or_ge ((r-e)/2) 200
                                                          ·exact δs 28 xT E.2 G L H S C.1 B.1 K A xU
                                                          ·obtain xV|xV:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 26
                                                           ·linarith only[F,xU,xV,T,Q,C,B,O,A,E,L]
                                                           ·linarith only[F,xV,B,H,K,O,A,G,E,L]
         ·linarith only[F,xW,T,C,B,H,A,G,L,m]
        ·obtain T|T:=lt_or_ge i 1
         ·linarith only[F,xW,T,C,B,K,A,G,L,m]
         ·obtain Q|Q:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 2
          ·linarith only[F,xW,T,Q,C,B,H,O,A,E,L]
          ·obtain f|f:=lt_or_ge ((r-e)/2) 16
           ·exact δs 5 Q E.2 G L H S C.1 B.1 K A f
           ·obtain U|U:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 3
            ·linarith only[F,U,T,f,C,B,H,O,A,E,L]
            ·obtain o|o:=lt_or_ge ((r-e)/2) 24
             ·exact δs 6 U E.2 G L H S C.1 B.1 K A o
             ·obtain xc|xc:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 4
              ·linarith only[F,o,xc,T,C,B,H,O,A,E,L]
              ·obtain xd|xd:=lt_or_ge ((r-e)/2) 32
               ·exact δs 7 xc E.2 G L H S C.1 B.1 K A xd
               ·obtain xe|xe:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 5
                ·linarith only[F,xd,xe,T,C,B,H,O,A,E,L]
                ·obtain xf|xf:=lt_or_ge ((r-e)/2) 40
                 ·exact δs 8 xe E.2 G L H S C.1 B.1 K A xf
                 ·obtain xg|xg:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 6
                  ·linarith only[F,xf,xg,T,C,B,H,O,A,E,L]
                  ·obtain xh|xh:=lt_or_ge ((r-e)/2) 48
                   ·exact δs 9 xg E.2 G L H S C.1 B.1 K A xh
                   ·obtain xi|xi:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 7
                    ·linarith only[F,xh,xi,T,C,B,H,O,A,E,L]
                    ·obtain xj|xj:=lt_or_ge ((r-e)/2) 56
                     ·exact δs 10 xi E.2 G L H S C.1 B.1 K A xj
                     ·obtain xk|xk:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 8
                      ·linarith only[F,xj,xk,T,C,B,H,O,A,E,L]
                      ·obtain xl|xl:=lt_or_ge ((r-e)/2) 64
                       ·exact δs 11 xk E.2 G L H S C.1 B.1 K A xl
                       ·obtain xm|xm:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 9
                        ·linarith only[F,xl,xm,T,C,B,H,O,A,E,L]
                        ·obtain xn|xn:=lt_or_ge ((r-e)/2) 72
                         ·exact δs 12 xm E.2 G L H S C.1 B.1 K A xn
                         ·obtain xo|xo:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 10
                          ·linarith only[F,xn,xo,T,C,B,H,O,A,E,L]
                          ·obtain xp|xp:=lt_or_ge ((r-e)/2) 80
                           ·exact δs 13 xo E.2 G L H S C.1 B.1 K A xp
                           ·obtain xq|xq:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 11
                            ·linarith only[F,xp,xq,T,C,B,H,O,A,E,L]
                            ·obtain xr|xr:=lt_or_ge ((r-e)/2) 88
                             ·exact δs 14 xq E.2 G L H S C.1 B.1 K A xr
                             ·obtain xs|xs:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 12
                              ·linarith only[F,xr,xs,T,C,B,H,O,A,E,L]
                              ·obtain xt|xt:=lt_or_ge ((r-e)/2) 96
                               ·exact δs 15 xs E.2 G L H S C.1 B.1 K A xt
                               ·obtain xu|xu:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 13
                                ·linarith only[F,xt,xu,T,C,B,H,O,A,E,L]
                                ·obtain xv|xv:=lt_or_ge ((r-e)/2) 104
                                 ·exact δs 16 xu E.2 G L H S C.1 B.1 K A xv
                                 ·obtain xw|xw:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 14
                                  ·linarith only[F,xv,xw,T,C,B,H,O,A,E,L]
                                  ·obtain xx|xx:=lt_or_ge ((r-e)/2) 112
                                   ·exact δs 17 xw E.2 G L H S C.1 B.1 K A xx
                                   ·obtain xy|xy:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 15
                                    ·linarith only[F,xx,xy,T,C,B,H,O,A,E,L]
                                    ·obtain xz|xz:=lt_or_ge ((r-e)/2) 120
                                     ·exact δs 18 xy E.2 G L H S C.1 B.1 K A xz
                                     ·obtain xA|xA:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 16
                                      ·linarith only[F,xz,xA,T,C,B,H,O,A,E,L]
                                      ·obtain xB|xB:=lt_or_ge ((r-e)/2) 128
                                       ·exact δs 19 xA E.2 G L H S C.1 B.1 K A xB
                                       ·obtain xC|xC:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 17
                                        ·linarith only[F,xB,xC,T,C,B,H,O,A,E,L]
                                        ·obtain xD|xD:=lt_or_ge ((r-e)/2) 136
                                         ·exact δs 20 xC E.2 G L H S C.1 B.1 K A xD
                                         ·obtain xE|xE:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 18
                                          ·linarith only[F,xD,xE,T,C,B,H,O,A,E,L]
                                          ·obtain xF|xF:=lt_or_ge ((r-e)/2) 144
                                           ·exact δs 21 xE E.2 G L H S C.1 B.1 K A xF
                                           ·obtain xG|xG:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 19
                                            ·linarith only[F,xF,xG,T,C,B,H,O,A,E,L]
                                            ·obtain xH|xH:=lt_or_ge ((r-e)/2) 152
                                             ·exact δs 22 xG E.2 G L H S C.1 B.1 K A xH
                                             ·obtain xI|xI:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 20
                                              ·linarith only[F,xH,xI,T,C,B,H,O,A,E,L]
                                              ·obtain xJ|xJ:=lt_or_ge ((r-e)/2) 160
                                               ·exact δs 23 xI E.2 G L H S C.1 B.1 K A xJ
                                               ·obtain xK|xK:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 21
                                                ·linarith only[F,xJ,xK,T,C,B,H,O,A,E,L]
                                                ·obtain xL|xL:=lt_or_ge ((r-e)/2) 168
                                                 ·exact δs 24 xK E.2 G L H S C.1 B.1 K A xL
                                                 ·obtain xM|xM:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 22
                                                  ·linarith only[F,xL,xM,T,C,B,H,O,A,E,L]
                                                  ·obtain xN|xN:=lt_or_ge ((r-e)/2) 176
                                                   ·exact δs 25 xM E.2 G L H S C.1 B.1 K A xN
                                                   ·obtain xO|xO:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 23
                                                    ·linarith only[F,xN,xO,T,C,B,H,O,A,E,L]
                                                    ·obtain xP|xP:=lt_or_ge ((r-e)/2) 184
                                                     ·exact δs 26 xO E.2 G L H S C.1 B.1 K A xP
                                                     ·obtain xQ|xQ:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 24
                                                      ·linarith only[F,xP,xQ,T,C,B,H,O,A,E,L]
                                                      ·obtain xR|xR:=lt_or_ge ((r-e)/2) 192
                                                       ·exact δs 27 xQ E.2 G L H S C.1 B.1 K A xR
                                                       ·obtain xS|xS:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 25
                                                        ·linarith only[F,xR,xS,T,C,B,H,O,A,E,L]
                                                        ·obtain xT|xT:=lt_or_ge ((r-e)/2) 200
                                                         ·exact δs 28 xS E.2 G L H S C.1 B.1 K A xT
                                                         ·obtain xU|xU:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 26
                                                          ·linarith only[F,xT,xU,T,C,B,H,O,A,E,L]
                                                          ·linarith only[F,xU,T,B,H,K,A,G,E,L]
     ·exact δl 9 F B.1 G M xa K H N V A
     ·obtain O|O:=O
      ·linarith only[F,M,B,K,O,A,G,xb,m]
      ·linarith only[F,M,B,H,K,O,A,G,m]
  ·obtain G|G:=G
   ·obtain A|A:=A
    ·obtain x|x:=lt_or_ge ((r-e)/2) 0
     ·exact δc 2 x C.1 P xb
     ·obtain M|M|M:=M
      ·linarith only[F,N,V,M,B,K,A,G,P,m]
      ·obtain y|y|y|y|y:=y
       ·exact δr 27 F V M G B.1 xa C.2 y x A N
       ·obtain c|c:=lt_or_ge ((r-e)/2) 1
        ·exact δc 3 c C.1 y P
        ·exact δr 26 F V M G xa C.2 B.1 P c A N
       ·exact δr 25 F V xa M G C.2 B.1 y x A N
       ·obtain c|c:=lt_or_ge ((r-e)/2) 1
        ·exact δf 10 c C.1 xa A S y P
        ·exact δr 26 F V M G xa C.2 B.1 P c A N
       ·exact δf 4 S M xa A V y
      ·obtain s|s:=lt_or_ge e 1
       ·linarith only[F,s,N,M,B,A,G,xb,m]
       ·obtain c|c:=lt_or_ge k 1
        ·exact δg 0 x C.2 s M.2 m c A S
        ·exact δl 7 F G M.1 c C.2 B.1 P x A N
    ·obtain M|M|M:=M
     ·linarith only[F,N,V,M,B,H,K,A,G,m]
     ·obtain O|O:=O
      ·exact δl 5 F N V M G xa B.1 xb A O
      ·exact δl 6 F V M G B.1 O.2 O.1 A H N
     ·obtain O|O:=O
      ·linarith only[F,N,M,B,O,A,G,xb,m]
      ·linarith only[F,N,M,B,H,O,A,G,m]
   ·obtain A|A:=A
    ·obtain x|x:=lt_or_ge ((r-e)/2) 0
     ·exact δc 2 x C.1 P xb
     ·obtain M|M|M:=M
      ·obtain s|s:=lt_or_ge e 1
       ·linarith only[F,s,N,V,M,B,K,A,G,m]
       ·obtain c|c:=lt_or_ge ((r-e)/2) 8
        ·exact δf 14 c C.1 M K V P
        ·obtain W|W|W|W|W:=W
         ·linarith only[F,c,N,C,W,B,K,A,P,m]
         ·linarith only[F,N,xY,V,W,B,K,A,P,m]
         ·exact δd 3 V M W
         ·exact δd 4 V M W.2
         ·obtain Q|Q:=lt_or_ge k 1
          ·obtain f|f:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 1
           ·linarith only[F,c,Q,f,C,B,K,A,E,P,m]
           ·obtain U|U:=lt_or_ge ((r-(2:ℤ)^l-e)/2) 0
            ·exact δf 9 U xZ.1 M K P
            ·exact δh 4 U xZ.2 W.2 s m Q A S
          ·obtain f|f:=lt_or_ge w 0
           ·obtain U|U:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 2
            ·linarith only[F,U,c,Q,f,N,C,B,A,E,P]
            ·obtain o|o:=lt_or_ge ((r-e)/2) 16
             ·exact δh 7 U K G E.2 C.1 B.1 P o
             ·obtain xc|xc:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 3
              ·linarith only[F,o,xc,Q,f,N,C,B,A,E,P]
              ·obtain xd|xd:=lt_or_ge ((r-e)/2) 24
               ·exact δh 9 xc K G E.2 C.1 B.1 P xd
               ·obtain xe|xe:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 4
                ·linarith only[F,xd,xe,Q,f,N,C,B,A,E,P]
                ·obtain xf|xf:=lt_or_ge ((r-e)/2) 32
                 ·exact δh 11 xe K G E.2 C.1 B.1 P xf
                 ·obtain xg|xg:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 5
                  ·linarith only[F,xf,xg,Q,f,N,C,B,A,E,P]
                  ·obtain xh|xh:=lt_or_ge ((r-e)/2) 40
                   ·exact δh 13 xg K G E.2 C.1 B.1 P xh
                   ·obtain xi|xi:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 6
                    ·linarith only[F,xh,xi,Q,f,N,C,B,A,E,P]
                    ·obtain xj|xj:=lt_or_ge ((r-e)/2) 48
                     ·exact δh 15 xi K G E.2 C.1 B.1 P xj
                     ·obtain xk|xk:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 7
                      ·linarith only[F,xj,xk,Q,f,N,C,B,A,E,P]
                      ·obtain xl|xl:=lt_or_ge ((r-e)/2) 56
                       ·exact δh 17 xk K G E.2 C.1 B.1 P xl
                       ·obtain xm|xm:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 8
                        ·linarith only[F,xl,xm,Q,f,N,C,B,A,E,P]
                        ·obtain xn|xn:=lt_or_ge ((r-e)/2) 64
                         ·exact δh 19 xm K G E.2 C.1 B.1 P xn
                         ·obtain xo|xo:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 9
                          ·linarith only[F,xn,xo,Q,f,N,C,B,A,E,P]
                          ·obtain xp|xp:=lt_or_ge ((r-e)/2) 72
                           ·exact δh 21 xo K G E.2 C.1 B.1 P xp
                           ·obtain xq|xq:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 10
                            ·linarith only[F,xp,xq,Q,f,N,C,B,A,E,P]
                            ·obtain xr|xr:=lt_or_ge ((r-e)/2) 80
                             ·exact δh 23 xq K G E.2 C.1 B.1 P xr
                             ·obtain xs|xs:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 11
                              ·linarith only[F,xr,xs,Q,f,N,C,B,A,E,P]
                              ·obtain xt|xt:=lt_or_ge ((r-e)/2) 88
                               ·exact δh 25 xs K G E.2 C.1 B.1 P xt
                               ·obtain xu|xu:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 12
                                ·linarith only[F,xt,xu,Q,f,N,C,B,A,E,P]
                                ·obtain xv|xv:=lt_or_ge ((r-e)/2) 96
                                 ·exact δh 27 xu K G E.2 C.1 B.1 P xv
                                 ·obtain xw|xw:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 13
                                  ·linarith only[F,xv,xw,Q,f,N,C,B,A,E,P]
                                  ·obtain xx|xx:=lt_or_ge ((r-e)/2) 104
                                   ·exact δh 29 xw K G E.2 C.1 B.1 P xx
                                   ·obtain xy|xy:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 14
                                    ·linarith only[F,xx,xy,Q,f,N,C,B,A,E,P]
                                    ·obtain xz|xz:=lt_or_ge ((r-e)/2) 112
                                     ·exact δi 1 xy K G E.2 C.1 B.1 P xz
                                     ·obtain xA|xA:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 15
                                      ·linarith only[F,xz,xA,Q,f,N,C,B,A,E,P]
                                      ·obtain xB|xB:=lt_or_ge ((r-e)/2) 120
                                       ·exact δi 3 xA K G E.2 C.1 B.1 P xB
                                       ·obtain xC|xC:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 16
                                        ·linarith only[F,xB,xC,Q,f,N,C,B,A,E,P]
                                        ·obtain xD|xD:=lt_or_ge ((r-e)/2) 128
                                         ·exact δi 5 xC K G E.2 C.1 B.1 P xD
                                         ·obtain xE|xE:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 17
                                          ·linarith only[F,xD,xE,Q,f,N,C,B,A,E,P]
                                          ·obtain xF|xF:=lt_or_ge ((r-e)/2) 136
                                           ·exact δi 7 xE K G E.2 C.1 B.1 P xF
                                           ·obtain xG|xG:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 18
                                            ·linarith only[F,xF,xG,Q,f,N,C,B,A,E,P]
                                            ·obtain xH|xH:=lt_or_ge ((r-e)/2) 144
                                             ·exact δi 9 xG K G E.2 C.1 B.1 P xH
                                             ·obtain xI|xI:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 19
                                              ·linarith only[F,xH,xI,Q,f,N,C,B,A,E,P]
                                              ·obtain xJ|xJ:=lt_or_ge ((r-e)/2) 152
                                               ·exact δi 11 xI K G E.2 C.1 B.1 P xJ
                                               ·obtain xK|xK:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 20
                                                ·linarith only[F,xJ,xK,Q,f,N,C,B,A,E,P]
                                                ·obtain xL|xL:=lt_or_ge ((r-e)/2) 160
                                                 ·exact δi 13 xK K G E.2 C.1 B.1 P xL
                                                 ·obtain xM|xM:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 21
                                                  ·linarith only[F,xL,xM,Q,f,N,C,B,A,E,P]
                                                  ·obtain xN|xN:=lt_or_ge ((r-e)/2) 168
                                                   ·exact δi 15 xM K G E.2 C.1 B.1 P xN
                                                   ·obtain xO|xO:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 22
                                                    ·linarith only[F,xN,xO,Q,f,N,C,B,A,E,P]
                                                    ·obtain xP|xP:=lt_or_ge ((r-e)/2) 176
                                                     ·exact δi 17 xO K G E.2 C.1 B.1 P xP
                                                     ·obtain xQ|xQ:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 23
                                                      ·linarith only[F,xP,xQ,Q,f,N,C,B,A,E,P]
                                                      ·obtain xR|xR:=lt_or_ge ((r-e)/2) 184
                                                       ·exact δi 19 xQ K G E.2 C.1 B.1 P xR
                                                       ·obtain xS|xS:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 24
                                                        ·linarith only[F,xR,xS,Q,f,N,C,B,A,E,P]
                                                        ·obtain xT|xT:=lt_or_ge ((r-e)/2) 192
                                                         ·exact δi 21 xS K G E.2 C.1 B.1 P xT
                                                         ·obtain xU|xU:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 25
                                                          ·linarith only[F,xT,xU,Q,f,N,C,B,A,E,P]
                                                          ·obtain xV|xV:=lt_or_ge ((r-e)/2) 200
                                                           ·exact δi 23 xU K G E.2 C.1 B.1 P xV
                                                           ·obtain xX|xX:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 26
                                                            ·linarith only[F,xV,xX,Q,f,N,C,B,A,E,P]
                                                            ·linarith only[F,xX,Q,N,B,K,A,G,E,P]
           ·linarith only[F,c,Q,f,N,C,B,A,G,P]
      ·exact δl 8 F B.1 G M xa xb V P A N
      ·obtain s|s:=lt_or_ge e 1
       ·linarith only[F,s,N,B,K,A,G,xb,m]
       ·obtain c|c:=lt_or_ge k 1
        ·exact δg 0 x C.2 s M.2 m c A S
        ·exact δl 4 F G M.2 c C.2 B.1 P x A N
    ·obtain O|O:=O
     ·linarith only[F,N,B,K,O,A,G,xb,m]
     ·obtain M|M|M:=M
      ·obtain s|s:=lt_or_ge i 1
       ·obtain q|q|q:=q
        ·linarith only[F,N,V,M,B,K,q,A,G,m]
        ·linarith only[F,s,V,M,B,K,q,A,G,m]
        ·obtain T|T:=lt_or_ge v 1
         ·linarith only[F,T,N,V,M,B,O,q,A,G]
         ·obtain Q|Q:=lt_or_ge ((r-e)/2) 9
          ·exact δf 15 Q C.1 M q V A
          ·obtain W|W|W|W|W:=W
           ·linarith only[F,Q,N,C,W,B,H,q,A,m]
           ·linarith only[F,N,xY,V,W,B,H,q,A,m]
           ·exact δd 3 V M W
           ·exact δd 4 V M W.2
           ·obtain U|U:=lt_or_ge k 2
            ·exact δd 9 U q m s T
            ·obtain o|o:=lt_or_ge w 0
             ·obtain xc|xc:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 2
              ·linarith only[F,U,o,xc,Q,N,C,B,H,A,E]
              ·obtain xd|xd:=lt_or_ge ((r-e)/2) 17
               ·exact δh 8 xc q G E.2 C.1 B.1 A xd
               ·obtain xe|xe:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 3
                ·linarith only[F,U,o,xd,xe,N,C,B,H,A,E]
                ·obtain xf|xf:=lt_or_ge ((r-e)/2) 25
                 ·exact δh 10 xe q G E.2 C.1 B.1 A xf
                 ·obtain xg|xg:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 4
                  ·linarith only[F,U,o,xf,xg,N,C,B,H,A,E]
                  ·obtain xh|xh:=lt_or_ge ((r-e)/2) 33
                   ·exact δh 12 xg q G E.2 C.1 B.1 A xh
                   ·obtain xi|xi:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 5
                    ·linarith only[F,U,o,xh,xi,N,C,B,H,A,E]
                    ·obtain xj|xj:=lt_or_ge ((r-e)/2) 41
                     ·exact δh 14 xi q G E.2 C.1 B.1 A xj
                     ·obtain xk|xk:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 6
                      ·linarith only[F,U,o,xj,xk,N,C,B,H,A,E]
                      ·obtain xl|xl:=lt_or_ge ((r-e)/2) 49
                       ·exact δh 16 xk q G E.2 C.1 B.1 A xl
                       ·obtain xm|xm:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 7
                        ·linarith only[F,U,o,xl,xm,N,C,B,H,A,E]
                        ·obtain xn|xn:=lt_or_ge ((r-e)/2) 57
                         ·exact δh 18 xm q G E.2 C.1 B.1 A xn
                         ·obtain xo|xo:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 8
                          ·linarith only[F,U,o,xn,xo,N,C,B,H,A,E]
                          ·obtain xp|xp:=lt_or_ge ((r-e)/2) 65
                           ·exact δh 20 xo q G E.2 C.1 B.1 A xp
                           ·obtain xq|xq:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 9
                            ·linarith only[F,U,o,xp,xq,N,C,B,H,A,E]
                            ·obtain xr|xr:=lt_or_ge ((r-e)/2) 73
                             ·exact δh 22 xq q G E.2 C.1 B.1 A xr
                             ·obtain xs|xs:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 10
                              ·linarith only[F,U,o,xr,xs,N,C,B,H,A,E]
                              ·obtain xt|xt:=lt_or_ge ((r-e)/2) 81
                               ·exact δh 24 xs q G E.2 C.1 B.1 A xt
                               ·obtain xu|xu:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 11
                                ·linarith only[F,U,o,xt,xu,N,C,B,H,A,E]
                                ·obtain xv|xv:=lt_or_ge ((r-e)/2) 89
                                 ·exact δh 26 xu q G E.2 C.1 B.1 A xv
                                 ·obtain xw|xw:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 12
                                  ·linarith only[F,U,o,xv,xw,N,C,B,H,A,E]
                                  ·obtain xx|xx:=lt_or_ge ((r-e)/2) 97
                                   ·exact δh 28 xw q G E.2 C.1 B.1 A xx
                                   ·obtain xy|xy:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 13
                                    ·linarith only[F,U,o,xx,xy,N,C,B,H,A,E]
                                    ·obtain xz|xz:=lt_or_ge ((r-e)/2) 105
                                     ·exact δi 0 xy q G E.2 C.1 B.1 A xz
                                     ·obtain xA|xA:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 14
                                      ·linarith only[F,U,o,xz,xA,N,C,B,H,A,E]
                                      ·obtain xB|xB:=lt_or_ge ((r-e)/2) 113
                                       ·exact δi 2 xA q G E.2 C.1 B.1 A xB
                                       ·obtain xC|xC:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 15
                                        ·linarith only[F,U,o,xB,xC,N,C,B,H,A,E]
                                        ·obtain xD|xD:=lt_or_ge ((r-e)/2) 121
                                         ·exact δi 4 xC q G E.2 C.1 B.1 A xD
                                         ·obtain xE|xE:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 16
                                          ·linarith only[F,U,o,xD,xE,N,C,B,H,A,E]
                                          ·obtain xF|xF:=lt_or_ge ((r-e)/2) 129
                                           ·exact δi 6 xE q G E.2 C.1 B.1 A xF
                                           ·obtain xG|xG:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 17
                                            ·linarith only[F,U,o,xF,xG,N,C,B,H,A,E]
                                            ·obtain xH|xH:=lt_or_ge ((r-e)/2) 137
                                             ·exact δi 8 xG q G E.2 C.1 B.1 A xH
                                             ·obtain xI|xI:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 18
                                              ·linarith only[F,U,o,xH,xI,N,C,B,H,A,E]
                                              ·obtain xJ|xJ:=lt_or_ge ((r-e)/2) 145
                                               ·exact δi 10 xI q G E.2 C.1 B.1 A xJ
                                               ·obtain xK|xK:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 19
                                                ·linarith only[F,U,o,xJ,xK,N,C,B,H,A,E]
                                                ·obtain xL|xL:=lt_or_ge ((r-e)/2) 153
                                                 ·exact δi 12 xK q G E.2 C.1 B.1 A xL
                                                 ·obtain xM|xM:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 20
                                                  ·linarith only[F,U,o,xL,xM,N,C,B,H,A,E]
                                                  ·obtain xN|xN:=lt_or_ge ((r-e)/2) 161
                                                   ·exact δi 14 xM q G E.2 C.1 B.1 A xN
                                                   ·obtain xO|xO:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 21
                                                    ·linarith only[F,U,o,xN,xO,N,C,B,H,A,E]
                                                    ·obtain xP|xP:=lt_or_ge ((r-e)/2) 169
                                                     ·exact δi 16 xO q G E.2 C.1 B.1 A xP
                                                     ·obtain xQ|xQ:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 22
                                                      ·linarith only[F,U,o,xP,xQ,N,C,B,H,A,E]
                                                      ·obtain xR|xR:=lt_or_ge ((r-e)/2) 177
                                                       ·exact δi 18 xQ q G E.2 C.1 B.1 A xR
                                                       ·obtain xS|xS:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 23
                                                        ·linarith only[F,U,o,xR,xS,N,C,B,H,A,E]
                                                        ·obtain xT|xT:=lt_or_ge ((r-e)/2) 185
                                                         ·exact δi 20 xS q G E.2 C.1 B.1 A xT
                                                         ·obtain xU|xU:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 24
                                                          ·linarith only[F,U,o,xT,xU,N,C,B,H,A,E]
                                                          ·obtain xV|xV:=lt_or_ge ((r-e)/2) 193
                                                           ·exact δi 22 xU q G E.2 C.1 B.1 A xV
                                                           ·obtain xX|xX:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 25
                                                            ·linarith only[F,U,o,xV,xX,N,C,B,H,A,E]
                                                            ·obtain ya|ya:=lt_or_ge ((r-e)/2) 201
                                                             ·exact δi 24 xX q G E.2 C.1 B.1 A ya
                                                             ·obtain yb|yb:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 26
                                                              ·linarith only[F,U,o,ya,yb,N,C,B,H,A,E]
                                                              ·linarith only[F,U,yb,N,B,H,q,A,G,E]
             ·linarith only[F,U,o,Q,C,B,H,A,G,m]
       ·linarith only[F,s,V,M,B,H,K,O,A,G]
      ·linarith only[F,N,V,M,B,H,xa,O,A,G]
      ·linarith only[F,N,M,B,H,O,A,G,m]
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have O:0 <= i:=by clear*-ii ii iv vn eu en;omega
  have B:i+v <= 1:=by clear*-iv ii iv vn eu en;omega
  have C:e <= 1:=by clear*-eu ii iv vn eu en;omega
  have M:0 <= k+i:=by clear*-ki ii iv vn eu en;omega
  have E:4*v-3*i <= 2*k-w:=by clear*-so bn ii iv vn eu en;omega
  have F:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=by clear*-lo ii iv vn eu en;omega
  have G:16 <= ((2:ℤ)^l):=by clear*-lh ii iv vn eu en;omega
  have H:8*((2:ℤ)^l) <= g:=by clear*-upp ii iv vn eu en;omega
  have K:v <= e:=by clear*-ve ii iv vn eu en;omega
  have N:g <= r:=by clear*-gr ii iv vn eu en;omega
  have A:2*g <= w+r\/2*g-i <= r:=by clear*-far ii iv vn eu en;omega
  by_contra! hn
  have L:1+(2501)*k+(2505)*r+(-4999)*e+(-441)*w+(-2499)*g+(2943)*i+(-9999)*v+(2500)*((2:ℤ)^l*D) <= 0:=by clear*-hn;omega
  obtain A|A:=A
  ·linarith only[L,F,G,H,B,K,N,A,C,E]
  ·linarith only[L,F,G,H,B,K,A,C,M,E]
 ·have T:0 <= i:=by clear*-ii ii iv vn eu en;omega
  have c:0 <= v:=by clear*-vn ii iv vn eu en;omega
  have U:i+v <= 1:=by clear*-iv ii iv vn eu en;omega
  have B:e <= 1:=by clear*-eu ii iv vn eu en;omega
  have f:0 <= r:=by clear*-rn ii iv vn eu en;omega
  have H:4*v-3*i <= 2*k-w:=by clear*-so bn ii iv vn eu en;omega
  have K:16 <= ((2:ℤ)^l):=by clear*-lh ii iv vn eu en;omega
  have L:r-e <= 2*((r-e)/2)/\2*((r-e)/2) <= r-e:=by clear*-er ii iv vn eu en;omega
  have M:8*((2:ℤ)^l) <= g:=by clear*-upp ii iv vn eu en;omega
  have m:v <= e:=by clear*-ve ii iv vn eu en;omega
  have A:k <= r-w/\r-w <= k:=by clear*-kn ii iv vn eu en;omega
  have V:g-((2:ℤ)^l*D) <= r+i:=by clear*-lg ii iv vn eu en;omega
  have P:v <= 0\/2 <= r:=by clear*-vr ii iv vn eu en;omega
  have E:g-((2:ℤ)^l*D) <= 16*((g-(2:ℤ)^l*D)/16)/\16*((g-(2:ℤ)^l*D)/16) <= g-((2:ℤ)^l*D):=by clear*-ds gd ii iv vn eu en;omega
  by_contra! hn
  have N:1+(2501)*k+(2505)*r+(-4999)*e+(-441)*w+(-2499)*g+(2943)*i+(-9999)*v+(2500)*((2:ℤ)^l*D) <= 0:=by clear*-hn;omega
  obtain S|S:=lt_or_ge ((r-e)/2) 0
  ·exact δc 2 S L.1 B f
  ·obtain O|O:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 1
   ·obtain P|P:=P
    ·obtain F|F:=lt_or_ge e 1
     ·linarith only[N,O,F,K,M,A,V,P,E,f,H]
     ·obtain G|G:=lt_or_ge k 0
      ·exact δg 1 S L.2 F A.2 H G U c
      ·obtain C|C:=lt_or_ge i 1
       ·obtain Q|Q:=lt_or_ge k 1
        ·exact δg 2 S L.2 F A.2 H C Q c
        ·linarith only[N,S,O,Q,T,K,L,M,A,P,E,B]
       ·linarith only[N,S,O,G,C,K,L,M,A,P,E,B]
    ·obtain F|F:=lt_or_ge i 1
     ·obtain G|G:=lt_or_ge v 1
      ·linarith only[N,O,G,T,K,M,A,P,E,B,H]
      ·obtain C|C:=lt_or_ge ((r-e)/2) 1
       ·exact δc 3 C L.1 P B
       ·obtain Q|Q:=lt_or_ge k 3
        ·exact δg 3 F H A.2 L.2 m C Q G
        ·linarith only[N,O,C,Q,T,K,L,M,m,A,E,B]
     ·linarith only[N,O,F,K,M,U,A,P,E,B,H]
   ·obtain W|W:=lt_or_ge i 1
    ·obtain F|F:=lt_or_ge v 1
     ·linarith only[N,O,W,F,K,M,A,V,E,B,H]
     ·obtain G|G:=lt_or_ge ((r-e)/2) 8
      ·linarith only[O,W,G,L,V,E,B]
      ·obtain C|C:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 2
       ·linarith only[N,G,C,T,K,L,M,U,A,E,B,H]
       ·linarith only[N,C,T,K,M,U,A,V,E,B,H]
    ·linarith only[N,O,W,K,M,U,A,V,E,B,H]
 ·have step2:0 <= (2:ℤ)^l*D\/k-r+w <= 1*(2:ℤ)^l\/3*(2:ℤ)^l <= k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain ⟨p,hp'⟩:=parity ngt
    rcases lt_or_ge p 1 with pp|pp
    ·right;left;have mul:=mul_le_mul_of_nonneg_left (show p <= 0 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have step4:0 <= (2:ℤ)^l*D\/k-r+w <= 3*(2:ℤ)^l\/5*(2:ℤ)^l <= k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain ⟨p,hp'⟩:=parity ngt
    rcases lt_or_ge p 2 with pp|pp
    ·right;left;have mul:=mul_le_mul_of_nonneg_left (show p <= 1 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have step6:0 <= (2:ℤ)^l*D\/k-r+w <= 5*(2:ℤ)^l\/7*(2:ℤ)^l <= k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain ⟨p,hp'⟩:=parity ngt
    rcases lt_or_ge p 3 with pp|pp
    ·right;left;have mul:=mul_le_mul_of_nonneg_left (show p <= 2 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have step8:0 <= (2:ℤ)^l*D\/k-r+w <= 7*(2:ℤ)^l\/9*(2:ℤ)^l <= k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain ⟨p,hp'⟩:=parity ngt
    rcases lt_or_ge p 4 with pp|pp
    ·right;left;have mul:=mul_le_mul_of_nonneg_left (show p <= 3 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have step10:0 <= (2:ℤ)^l*D\/k-r+w <= 9*(2:ℤ)^l\/11*(2:ℤ)^l <= k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain ⟨p,hp'⟩:=parity ngt
    rcases lt_or_ge p 5 with pp|pp
    ·right;left;have mul:=mul_le_mul_of_nonneg_left (show p <= 4 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have step12:0 <= (2:ℤ)^l*D\/k-r+w <= 11*(2:ℤ)^l\/13*(2:ℤ)^l <= k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain ⟨p,hp'⟩:=parity ngt
    rcases lt_or_ge p 6 with pp|pp
    ·right;left;have mul:=mul_le_mul_of_nonneg_left (show p <= 5 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have step14:0 <= (2:ℤ)^l*D\/k-r+w <= 13*(2:ℤ)^l\/15*(2:ℤ)^l <= k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain ⟨p,hp'⟩:=parity ngt
    rcases lt_or_ge p 7 with pp|pp
    ·right;left;have mul:=mul_le_mul_of_nonneg_left (show p <= 6 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have step16:0 <= (2:ℤ)^l*D\/k-r+w <= 15*(2:ℤ)^l\/17*(2:ℤ)^l <= k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain ⟨p,hp'⟩:=parity ngt
    rcases lt_or_ge p 8 with pp|pp
    ·right;left;have mul:=mul_le_mul_of_nonneg_left (show p <= 7 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have gap75:g <= 8*(2:ℤ)^l\/16*(2:ℤ)^l <= g:=by
    rcases le_or_gt g (8*(2:ℤ)^l) with e0|e0
    ·exact Or.inl e0
    right
    have v75:=Int.le_of_dvd (sub_pos.mpr e0) (dvd_sub gg dvd_rfl)
    omega
  have C:0 <= i:=by clear*-ii ii iv vn eu en;omega
  have N:i+v <= 1:=by clear*-iv ii iv vn eu en;omega
  have E:e <= 1:=by clear*-eu ii iv vn eu en;omega
  have O:4*v-3*i <= 2*k-w:=by clear*-so bn ii iv vn eu en;omega
  have P:0 <= a:=by clear*-an ii iv vn eu en;omega
  have K:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=by clear*-lo ii iv vn eu en;omega
  have F:16 <= ((2:ℤ)^l):=by clear*-lh ii iv vn eu en;omega
  have Q:8*((2:ℤ)^l) <= g:=by clear*-upp ii iv vn eu en;omega
  have L:w <= 2*g+a-r/\2*g+a-r <= w:=by clear*-wm ii iv vn eu en;omega
  have M:w <= 2*r+i-4*v:=by clear*-wv ii iv vn eu en;omega
  have S:5*w <= 4*g+4*r-2*e+5*i+2:=by clear*-wp ii iv vn eu en;omega
  have G:v <= 0\/a <= 1/\1 <= a:=by clear*-va ii iv vn eu en;omega
  have A:0 <= ((2:ℤ)^l*D)\/k-r+w <= 9*((2:ℤ)^l)\/11*((2:ℤ)^l) <= k-r+w:=by clear*-step10 ii iv vn eu en;omega
  have B:g <= 8*((2:ℤ)^l)\/16*((2:ℤ)^l) <= g:=by clear*-gap75 ii iv vn eu en;omega
  by_contra! hn
  have H:1+(2501)*k+(2505)*r+(-4999)*e+(-441)*w+(-2499)*g+(2943)*i+(-9999)*v+(2500)*((2:ℤ)^l*D) <= 0:=by clear*-hn;omega
  obtain A|A|A:=A
  ·linarith only[H,C,P,F,Q,N,L,M,A,E,O]
  ·linarith only[H,C,P,K,F,Q,N,L,A,E,O]
  ·obtain B|B:=B
   ·obtain G|G:=G
    ·linarith only[H,C,K,F,M,S,G,A,B,E]
    ·linarith only[H,C,K,F,L,M,S,G,A,B,E]
   ·linarith only[H,C,P,K,F,N,L,M,B,E,O]
def zWN:ueU:=⟨2501,2505,-4999,-441,-2500,6551,-9999,2500,0⟩
theorem xLY {j l:ℕ} (lj:l+3 <= j) (hl:4 <= l):zWN.Good72 0 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:16∣(2:ℤ)^l:=show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)
 have hh75:2∣(2:ℤ)^l:=dvd_trans (by decide:(2:ℤ)∣16) pd
 have gd:128∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g-> 8*(2:ℤ)^l <= g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(16:ℤ) <= 2^l:=show (2:ℤ)^4 <= 2^l from pow_le_pow_right₀ (by decide) hl
 have parity (hn:(2:ℤ)^l*D<0):=(ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [ueU.value,zWN,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false,if_false]
  have K:0 <= i:=by clear*-ii ii iv vn eu en;omega
  have y:0 <= v:=by clear*-vn ii iv vn eu en;omega
  have P:i+v <= 1:=by clear*-iv ii iv vn eu en;omega
  have L:e <= 1:=by clear*-eu ii iv vn eu en;omega
  have x:0 <= r:=by clear*-rn ii iv vn eu en;omega
  have xa:0 <= k+i:=by clear*-ki ii iv vn eu en;omega
  have T:4*v-3*i <= 2*k-w:=by clear*-so bn ii iv vn eu en;omega
  have xX:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=by clear*-lo ii iv vn eu en;omega
  have N:16 <= ((2:ℤ)^l):=by clear*-lh ii iv vn eu en;omega
  have B:r-e <= 2*((r-e)/2)/\2*((r-e)/2) <= r-e:=by clear*-er ii iv vn eu en;omega
  have H:k-r+w <= -((2:ℤ)^l)\/((2:ℤ)^l) <= k-r+w\/k-r+w <= 0/\0 <= k-r+w:=by clear*-stp ii iv vn eu en;omega
  have c:0 <= ((2:ℤ)^l*D)\/k-r+w <= -3*((2:ℤ)^l)\/3*((2:ℤ)^l) <= k-r+w\/k-r+w <= ((2:ℤ)^l)/\((2:ℤ)^l) <= k-r+w\/k-r+w <= -((2:ℤ)^l)∧-((2:ℤ)^l) <= k-r+w:=by clear*-mov ii iv vn eu en;omega
  have E:g <= 0/\0 <= g:=by clear*-g0 ii iv vn eu en;omega
  have s:w <= r+i:=by clear*-wi ii iv vn eu en;omega
  have M:0 <= w∨-w <= k:=by clear*-zero ii iv vn eu en;omega
  have V:v <= 0\/2 <= r/\w <= 0:=by clear*-z3 ii iv vn eu en;omega
  have U:v <= 0\/0 <= w\/1-w <= k:=by clear*-z3 ii iv vn eu en;omega
  have A:i+v <= 0\/e <= 0:=by clear*-nd ii iv vn eu en;omega
  have q:r <= 0\/2 <= r\/w <= 0\/2 <= w\/k <= 1:=by clear*-sh ii iv vn eu en;omega
  have F:r-k-w <= ((2:ℤ)^l*D)\/k-r+w <= ((2:ℤ)^l*D):=by clear*-zl ii iv vn eu en;omega
  have G:g-((2:ℤ)^l*D) <= 16*((g-(2:ℤ)^l*D)/16)/\16*((g-(2:ℤ)^l*D)/16) <= g-((2:ℤ)^l*D):=by clear*-ds gd ii iv vn eu en;omega
  have xW:r-((2:ℤ)^l)-e <= 2*((r-(2:ℤ)^l-e)/2)/\2*((r-(2:ℤ)^l-e)/2) <= r-((2:ℤ)^l)-e:=by clear*-er hh75 ii iv vn eu en;omega
  by_contra! hn
  have C:1+(2501)*k+(2505)*r+(-4999)*e+(-441)*w+(-2500)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D) <= 0:=by clear*-hn g0;omega
  obtain M|M:=M
  ·obtain F|F:=F
   ·obtain A|A:=A
    ·obtain o|o:=lt_or_ge ((r-e)/2) 0
     ·exact δc 2 o B.1 L x
     ·obtain H|H|H:=H
      ·linarith only[C,N,H,E,M,A,F,L,xa,T]
      ·obtain q|q|q|q|q:=q
       ·exact δr 24 C N H F E.1 s B.2 q o A K
       ·obtain O|O:=lt_or_ge ((r-e)/2) 1
        ·exact δc 3 O B.1 q L
        ·exact δr 23 C N H F s B.2 E.1 L O A K
       ·exact δr 22 C N s H F B.2 E.1 q o A K
       ·obtain O|O:=lt_or_ge ((r-e)/2) 1
        ·exact δf 10 O B.1 s A y q L
        ·exact δr 23 C N H F s B.2 E.1 L O A K
       ·exact δf 4 y H s A N q
      ·obtain f|f:=lt_or_ge e 1
       ·linarith only[C,f,H,E,M,A,F,x,T]
       ·obtain O|O:=lt_or_ge k 1
        ·exact δg 0 o B.2 f H.2 T O A y
        ·exact δl 2 C F H.1 O B.2 E.1 L o A K
    ·obtain H|H|H:=H
     ·linarith only[C,N,H,E,P,M,A,F,xa,T]
     ·obtain V|V:=V
      ·exact δl 0 C N H F s K E.1 x A V
      ·exact δl 1 C N H F E.1 V.2 V.1 A P K
     ·obtain V|V:=V
      ·linarith only[C,H,E,M,V,A,F,x,T]
      ·linarith only[C,H,E,P,M,V,A,F,T]
   ·obtain A|A:=A
    ·obtain o|o:=lt_or_ge ((r-e)/2) 0
     ·exact δc 2 o B.1 L x
     ·obtain H|H|H:=H
      ·obtain f|f:=lt_or_ge ((r-e)/2) 8
       ·exact δj 2 f B.1 H xa A y N M L
       ·obtain O|O:=lt_or_ge e 1
        ·linarith only[C,f,O,B,E,M,A,F,xa,T]
        ·obtain c|c|c|c|c:=c
         ·linarith only[C,f,N,B,H,c,E,M,A,L,T]
         ·linarith only[C,xX,N,c,E,M,A,L,xa,T]
         ·exact δd 3 N H c
         ·exact δd 4 N H c.2
         ·obtain Q|Q:=lt_or_ge k 1
          ·obtain W|W:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 1
           ·linarith only[C,f,Q,W,B,M,A,G,L,T]
           ·obtain S|S:=lt_or_ge ((r-(2:ℤ)^l-e)/2) 0
            ·exact δi 25 S xW.1 H xa A y M L
            ·exact δh 4 S xW.2 c.2 O T Q A y
          ·linarith only[C,f,Q,K,B,E,M,A,F,L]
      ·exact δl 3 C E.1 F H s x N L A K
      ·obtain f|f:=lt_or_ge e 1
       ·linarith only[C,f,H,E,M,A,F,x,T]
       ·obtain O|O:=lt_or_ge k 1
        ·exact δg 0 o B.2 f H.2 T O A y
        ·linarith only[C,o,O,K,B,E,M,A,F,L]
    ·obtain H|H|H:=H
     ·obtain xY|xY:=lt_or_ge i 1
      ·linarith only[C,xY,N,H,E,M,A,F,xa,T]
      ·linarith only[C,xY,N,H,E,P,M,A,F,xa]
     ·linarith only[C,K,N,H,E,P,s,M,A,F]
     ·obtain V|V:=V
      ·linarith only[C,H,E,M,V,A,F,x,T]
      ·linarith only[C,H,E,P,M,V,A,F,T]
  ·obtain F|F:=F
   ·obtain A|A:=A
    ·obtain o|o:=lt_or_ge ((r-e)/2) 0
     ·exact δc 2 o B.1 L x
     ·obtain H|H|H:=H
      ·linarith only[C,K,N,H,E,M,A,F,L,T]
      ·obtain q|q|q|q|q:=q
       ·exact δr 24 C N H F E.1 s B.2 q o A K
       ·obtain O|O:=lt_or_ge ((r-e)/2) 1
        ·exact δc 3 O B.1 q L
        ·exact δr 23 C N H F s B.2 E.1 L O A K
       ·exact δr 22 C N s H F B.2 E.1 q o A K
       ·obtain O|O:=lt_or_ge ((r-e)/2) 1
        ·exact δf 10 O B.1 s A y q L
        ·exact δr 23 C N H F s B.2 E.1 L O A K
       ·exact δf 4 y H s A N q
      ·obtain f|f:=lt_or_ge e 1
       ·linarith only[C,f,K,H,E,A,F,x,T]
       ·obtain O|O:=lt_or_ge k 1
        ·exact δg 0 o B.2 f H.2 T O A y
        ·exact δl 2 C F H.1 O B.2 E.1 L o A K
    ·obtain H|H|H:=H
     ·linarith only[C,K,N,H,E,P,M,A,F,T]
     ·obtain V|V:=V
      ·exact δl 0 C N H F s K E.1 x A V
      ·exact δl 1 C N H F E.1 V.2 V.1 A P K
     ·obtain V|V:=V
      ·linarith only[C,K,H,E,V,A,F,x,T]
      ·linarith only[C,K,H,E,P,V,A,F,T]
   ·obtain A|A:=A
    ·obtain o|o:=lt_or_ge ((r-e)/2) 0
     ·exact δc 2 o B.1 L x
     ·obtain H|H|H:=H
      ·obtain f|f:=lt_or_ge e 1
       ·linarith only[C,f,K,N,H,E,M,A,F,T]
       ·obtain O|O:=lt_or_ge ((r-e)/2) 8
        ·exact δf 14 O B.1 H M N L
        ·obtain c|c|c|c|c:=c
         ·linarith only[C,O,K,B,c,E,M,A,L,T]
         ·linarith only[C,K,xX,N,c,E,M,A,L,T]
         ·exact δd 3 N H c
         ·exact δd 4 N H c.2
         ·obtain Q|Q:=lt_or_ge k 1
          ·obtain W|W:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 1
           ·linarith only[C,O,Q,W,B,M,A,G,L,T]
           ·obtain S|S:=lt_or_ge ((r-(2:ℤ)^l-e)/2) 0
            ·exact δf 9 S xW.1 H M L
            ·exact δh 4 S xW.2 c.2 f T Q A y
          ·obtain W|W:=lt_or_ge w 0
           ·obtain S|S:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 2
            ·linarith only[C,S,O,Q,W,K,B,A,G,L]
            ·obtain m|m:=lt_or_ge ((r-e)/2) 16
             ·exact δh 7 S M F G.2 B.1 E.1 L m
             ·obtain xb|xb:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 3
              ·linarith only[C,m,xb,Q,W,K,B,A,G,L]
              ·obtain xc|xc:=lt_or_ge ((r-e)/2) 24
               ·exact δh 9 xb M F G.2 B.1 E.1 L xc
               ·obtain xd|xd:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 4
                ·linarith only[C,xc,xd,Q,W,K,B,A,G,L]
                ·obtain xe|xe:=lt_or_ge ((r-e)/2) 32
                 ·exact δh 11 xd M F G.2 B.1 E.1 L xe
                 ·obtain xf|xf:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 5
                  ·linarith only[C,xe,xf,Q,W,K,B,A,G,L]
                  ·obtain xg|xg:=lt_or_ge ((r-e)/2) 40
                   ·exact δh 13 xf M F G.2 B.1 E.1 L xg
                   ·obtain xh|xh:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 6
                    ·linarith only[C,xg,xh,Q,W,K,B,A,G,L]
                    ·obtain xi|xi:=lt_or_ge ((r-e)/2) 48
                     ·exact δh 15 xh M F G.2 B.1 E.1 L xi
                     ·obtain xj|xj:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 7
                      ·linarith only[C,xi,xj,Q,W,K,B,A,G,L]
                      ·obtain xk|xk:=lt_or_ge ((r-e)/2) 56
                       ·exact δh 17 xj M F G.2 B.1 E.1 L xk
                       ·obtain xl|xl:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 8
                        ·linarith only[C,xk,xl,Q,W,K,B,A,G,L]
                        ·obtain xm|xm:=lt_or_ge ((r-e)/2) 64
                         ·exact δh 19 xl M F G.2 B.1 E.1 L xm
                         ·obtain xn|xn:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 9
                          ·linarith only[C,xm,xn,Q,W,K,B,A,G,L]
                          ·obtain xo|xo:=lt_or_ge ((r-e)/2) 72
                           ·exact δh 21 xn M F G.2 B.1 E.1 L xo
                           ·obtain xp|xp:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 10
                            ·linarith only[C,xo,xp,Q,W,K,B,A,G,L]
                            ·obtain xq|xq:=lt_or_ge ((r-e)/2) 80
                             ·exact δh 23 xp M F G.2 B.1 E.1 L xq
                             ·obtain xr|xr:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 11
                              ·linarith only[C,xq,xr,Q,W,K,B,A,G,L]
                              ·obtain xs|xs:=lt_or_ge ((r-e)/2) 88
                               ·exact δh 25 xr M F G.2 B.1 E.1 L xs
                               ·obtain xt|xt:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 12
                                ·linarith only[C,xs,xt,Q,W,K,B,A,G,L]
                                ·obtain xu|xu:=lt_or_ge ((r-e)/2) 96
                                 ·exact δh 27 xt M F G.2 B.1 E.1 L xu
                                 ·obtain xv|xv:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 13
                                  ·linarith only[C,xu,xv,Q,W,K,B,A,G,L]
                                  ·obtain xw|xw:=lt_or_ge ((r-e)/2) 104
                                   ·exact δh 29 xv M F G.2 B.1 E.1 L xw
                                   ·obtain xx|xx:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 14
                                    ·linarith only[C,xw,xx,Q,W,K,B,A,G,L]
                                    ·obtain xy|xy:=lt_or_ge ((r-e)/2) 112
                                     ·exact δi 1 xx M F G.2 B.1 E.1 L xy
                                     ·obtain xz|xz:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 15
                                      ·linarith only[C,xy,xz,Q,W,K,B,A,G,L]
                                      ·obtain xA|xA:=lt_or_ge ((r-e)/2) 120
                                       ·exact δi 3 xz M F G.2 B.1 E.1 L xA
                                       ·obtain xB|xB:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 16
                                        ·linarith only[C,xA,xB,Q,W,K,B,A,G,L]
                                        ·obtain xC|xC:=lt_or_ge ((r-e)/2) 128
                                         ·exact δi 5 xB M F G.2 B.1 E.1 L xC
                                         ·obtain xD|xD:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 17
                                          ·linarith only[C,xC,xD,Q,W,K,B,A,G,L]
                                          ·obtain xE|xE:=lt_or_ge ((r-e)/2) 136
                                           ·exact δi 7 xD M F G.2 B.1 E.1 L xE
                                           ·obtain xF|xF:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 18
                                            ·linarith only[C,xE,xF,Q,W,K,B,A,G,L]
                                            ·obtain xG|xG:=lt_or_ge ((r-e)/2) 144
                                             ·exact δi 9 xF M F G.2 B.1 E.1 L xG
                                             ·obtain xH|xH:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 19
                                              ·linarith only[C,xG,xH,Q,W,K,B,A,G,L]
                                              ·obtain xI|xI:=lt_or_ge ((r-e)/2) 152
                                               ·exact δi 11 xH M F G.2 B.1 E.1 L xI
                                               ·obtain xJ|xJ:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 20
                                                ·linarith only[C,xI,xJ,Q,W,K,B,A,G,L]
                                                ·obtain xK|xK:=lt_or_ge ((r-e)/2) 160
                                                 ·exact δi 13 xJ M F G.2 B.1 E.1 L xK
                                                 ·obtain xL|xL:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 21
                                                  ·linarith only[C,xK,xL,Q,W,K,B,A,G,L]
                                                  ·obtain xM|xM:=lt_or_ge ((r-e)/2) 168
                                                   ·exact δi 15 xL M F G.2 B.1 E.1 L xM
                                                   ·obtain xN|xN:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 22
                                                    ·linarith only[C,xM,xN,Q,W,K,B,A,G,L]
                                                    ·obtain xO|xO:=lt_or_ge ((r-e)/2) 176
                                                     ·exact δi 17 xN M F G.2 B.1 E.1 L xO
                                                     ·obtain xP|xP:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 23
                                                      ·linarith only[C,xO,xP,Q,W,K,B,A,G,L]
                                                      ·obtain xQ|xQ:=lt_or_ge ((r-e)/2) 184
                                                       ·exact δi 19 xP M F G.2 B.1 E.1 L xQ
                                                       ·obtain xR|xR:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 24
                                                        ·linarith only[C,xQ,xR,Q,W,K,B,A,G,L]
                                                        ·obtain xS|xS:=lt_or_ge ((r-e)/2) 192
                                                         ·exact δi 21 xR M F G.2 B.1 E.1 L xS
                                                         ·obtain xT|xT:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 25
                                                          ·linarith only[C,xS,xT,Q,W,K,B,A,G,L]
                                                          ·obtain xU|xU:=lt_or_ge ((r-e)/2) 200
                                                           ·exact δi 23 xT M F G.2 B.1 E.1 L xU
                                                           ·obtain xV|xV:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 26
                                                            ·linarith only[C,xU,xV,Q,W,K,B,A,G,L]
                                                            ·linarith only[C,xV,Q,K,E,M,A,F,G,L]
           ·linarith only[C,O,Q,W,K,B,E,A,F,L]
      ·exact δl 3 C E.1 F H s x N L A K
      ·obtain f|f:=lt_or_ge e 1
       ·linarith only[C,f,K,E,M,A,F,x,T]
       ·obtain O|O:=lt_or_ge k 1
        ·exact δg 0 o B.2 f H.2 T O A y
        ·linarith only[C,o,O,K,B,H,E,A,F,L]
    ·obtain V|V:=V
     ·linarith only[C,K,E,M,V,A,F,x,T]
     ·obtain H|H|H:=H
      ·obtain f|f:=lt_or_ge i 1
       ·obtain U|U|U:=U
        ·linarith only[C,K,N,H,E,M,U,A,F,T]
        ·linarith only[C,f,N,H,E,M,U,A,F,T]
        ·obtain xZ|xZ:=lt_or_ge v 1
         ·linarith only[C,xZ,K,N,H,E,V,U,A,F]
         ·obtain Q|Q:=lt_or_ge ((r-e)/2) 9
          ·exact δf 15 Q B.1 H U N A
          ·obtain c|c|c|c|c:=c
           ·linarith only[C,Q,K,B,c,E,P,U,A,T]
           ·linarith only[C,K,xX,N,c,E,P,U,A,T]
           ·exact δd 3 N H c
           ·exact δd 4 N H c.2
           ·obtain S|S:=lt_or_ge k 2
            ·exact δd 9 S U T f xZ
            ·obtain m|m:=lt_or_ge w 0
             ·obtain xb|xb:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 2
              ·linarith only[C,S,m,xb,Q,K,B,P,A,G]
              ·obtain xc|xc:=lt_or_ge ((r-e)/2) 17
               ·exact δh 8 xb U F G.2 B.1 E.1 A xc
               ·obtain xd|xd:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 3
                ·linarith only[C,S,m,xc,xd,K,B,P,A,G]
                ·obtain xe|xe:=lt_or_ge ((r-e)/2) 25
                 ·exact δh 10 xd U F G.2 B.1 E.1 A xe
                 ·obtain xf|xf:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 4
                  ·linarith only[C,S,m,xe,xf,K,B,P,A,G]
                  ·obtain xg|xg:=lt_or_ge ((r-e)/2) 33
                   ·exact δh 12 xf U F G.2 B.1 E.1 A xg
                   ·obtain xh|xh:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 5
                    ·linarith only[C,S,m,xg,xh,K,B,P,A,G]
                    ·obtain xi|xi:=lt_or_ge ((r-e)/2) 41
                     ·exact δh 14 xh U F G.2 B.1 E.1 A xi
                     ·obtain xj|xj:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 6
                      ·linarith only[C,S,m,xi,xj,K,B,P,A,G]
                      ·obtain xk|xk:=lt_or_ge ((r-e)/2) 49
                       ·exact δh 16 xj U F G.2 B.1 E.1 A xk
                       ·obtain xl|xl:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 7
                        ·linarith only[C,S,m,xk,xl,K,B,P,A,G]
                        ·obtain xm|xm:=lt_or_ge ((r-e)/2) 57
                         ·exact δh 18 xl U F G.2 B.1 E.1 A xm
                         ·obtain xn|xn:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 8
                          ·linarith only[C,S,m,xm,xn,K,B,P,A,G]
                          ·obtain xo|xo:=lt_or_ge ((r-e)/2) 65
                           ·exact δh 20 xn U F G.2 B.1 E.1 A xo
                           ·obtain xp|xp:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 9
                            ·linarith only[C,S,m,xo,xp,K,B,P,A,G]
                            ·obtain xq|xq:=lt_or_ge ((r-e)/2) 73
                             ·exact δh 22 xp U F G.2 B.1 E.1 A xq
                             ·obtain xr|xr:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 10
                              ·linarith only[C,S,m,xq,xr,K,B,P,A,G]
                              ·obtain xs|xs:=lt_or_ge ((r-e)/2) 81
                               ·exact δh 24 xr U F G.2 B.1 E.1 A xs
                               ·obtain xt|xt:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 11
                                ·linarith only[C,S,m,xs,xt,K,B,P,A,G]
                                ·obtain xu|xu:=lt_or_ge ((r-e)/2) 89
                                 ·exact δh 26 xt U F G.2 B.1 E.1 A xu
                                 ·obtain xv|xv:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 12
                                  ·linarith only[C,S,m,xu,xv,K,B,P,A,G]
                                  ·obtain xw|xw:=lt_or_ge ((r-e)/2) 97
                                   ·exact δh 28 xv U F G.2 B.1 E.1 A xw
                                   ·obtain xx|xx:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 13
                                    ·linarith only[C,S,m,xw,xx,K,B,P,A,G]
                                    ·obtain xy|xy:=lt_or_ge ((r-e)/2) 105
                                     ·exact δi 0 xx U F G.2 B.1 E.1 A xy
                                     ·obtain xz|xz:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 14
                                      ·linarith only[C,S,m,xy,xz,K,B,P,A,G]
                                      ·obtain xA|xA:=lt_or_ge ((r-e)/2) 113
                                       ·exact δi 2 xz U F G.2 B.1 E.1 A xA
                                       ·obtain xB|xB:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 15
                                        ·linarith only[C,S,m,xA,xB,K,B,P,A,G]
                                        ·obtain xC|xC:=lt_or_ge ((r-e)/2) 121
                                         ·exact δi 4 xB U F G.2 B.1 E.1 A xC
                                         ·obtain xD|xD:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 16
                                          ·linarith only[C,S,m,xC,xD,K,B,P,A,G]
                                          ·obtain xE|xE:=lt_or_ge ((r-e)/2) 129
                                           ·exact δi 6 xD U F G.2 B.1 E.1 A xE
                                           ·obtain xF|xF:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 17
                                            ·linarith only[C,S,m,xE,xF,K,B,P,A,G]
                                            ·obtain xG|xG:=lt_or_ge ((r-e)/2) 137
                                             ·exact δi 8 xF U F G.2 B.1 E.1 A xG
                                             ·obtain xH|xH:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 18
                                              ·linarith only[C,S,m,xG,xH,K,B,P,A,G]
                                              ·obtain xI|xI:=lt_or_ge ((r-e)/2) 145
                                               ·exact δi 10 xH U F G.2 B.1 E.1 A xI
                                               ·obtain xJ|xJ:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 19
                                                ·linarith only[C,S,m,xI,xJ,K,B,P,A,G]
                                                ·obtain xK|xK:=lt_or_ge ((r-e)/2) 153
                                                 ·exact δi 12 xJ U F G.2 B.1 E.1 A xK
                                                 ·obtain xL|xL:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 20
                                                  ·linarith only[C,S,m,xK,xL,K,B,P,A,G]
                                                  ·obtain xM|xM:=lt_or_ge ((r-e)/2) 161
                                                   ·exact δi 14 xL U F G.2 B.1 E.1 A xM
                                                   ·obtain xN|xN:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 21
                                                    ·linarith only[C,S,m,xM,xN,K,B,P,A,G]
                                                    ·obtain xO|xO:=lt_or_ge ((r-e)/2) 169
                                                     ·exact δi 16 xN U F G.2 B.1 E.1 A xO
                                                     ·obtain xP|xP:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 22
                                                      ·linarith only[C,S,m,xO,xP,K,B,P,A,G]
                                                      ·obtain xQ|xQ:=lt_or_ge ((r-e)/2) 177
                                                       ·exact δi 18 xP U F G.2 B.1 E.1 A xQ
                                                       ·obtain xR|xR:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 23
                                                        ·linarith only[C,S,m,xQ,xR,K,B,P,A,G]
                                                        ·obtain xS|xS:=lt_or_ge ((r-e)/2) 185
                                                         ·exact δi 20 xR U F G.2 B.1 E.1 A xS
                                                         ·obtain xT|xT:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 24
                                                          ·linarith only[C,S,m,xS,xT,K,B,P,A,G]
                                                          ·obtain xU|xU:=lt_or_ge ((r-e)/2) 193
                                                           ·exact δi 22 xT U F G.2 B.1 E.1 A xU
                                                           ·obtain xV|xV:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 25
                                                            ·linarith only[C,S,m,xU,xV,K,B,P,A,G]
                                                            ·obtain ya|ya:=lt_or_ge ((r-e)/2) 201
                                                             ·exact δi 24 xV U F G.2 B.1 E.1 A ya
                                                             ·obtain yb|yb:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 26
                                                              ·linarith only[C,S,m,ya,yb,K,B,P,A,G]
                                                              ·linarith only[C,S,yb,K,E,P,U,A,F,G]
             ·linarith only[C,S,m,Q,B,E,P,A,F,T]
       ·linarith only[C,f,N,H,E,P,M,V,A,F]
      ·linarith only[C,K,N,H,E,P,s,V,A,F]
      ·linarith only[C,K,H,E,P,V,A,F,T]
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have B:0 <= i:=by clear*-ii ii iv vn eu en;omega
  have L:i+v <= 1:=by clear*-iv ii iv vn eu en;omega
  have C:e <= 1:=by clear*-eu ii iv vn eu en;omega
  have M:0 <= k+i:=by clear*-ki ii iv vn eu en;omega
  have E:4*v-3*i <= 2*k-w:=by clear*-so bn ii iv vn eu en;omega
  have F:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=by clear*-lo ii iv vn eu en;omega
  have G:16 <= ((2:ℤ)^l):=by clear*-lh ii iv vn eu en;omega
  have H:8*((2:ℤ)^l) <= g:=by clear*-upp ii iv vn eu en;omega
  have N:v <= e:=by clear*-ve ii iv vn eu en;omega
  have O:g <= r:=by clear*-gr ii iv vn eu en;omega
  have A:5*g <= 4*r\/2*g <= w+r:=by clear*-fd ii iv vn eu en;omega
  by_contra! hn
  have K:1+(2501)*k+(2505)*r+(-4999)*e+(-441)*w+(-2500)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D) <= 0:=by clear*-hn;omega
  obtain A|A:=A
  ·linarith only[K,B,F,G,H,L,A,C,M,E]
  ·linarith only[K,B,F,G,H,N,O,A,C,E]
 ·have N:0 <= i:=by clear*-ii ii iv vn eu en;omega
  have c:0 <= v:=by clear*-vn ii iv vn eu en;omega
  have T:i+v <= 1:=by clear*-iv ii iv vn eu en;omega
  have B:e <= 1:=by clear*-eu ii iv vn eu en;omega
  have f:0 <= r:=by clear*-rn ii iv vn eu en;omega
  have G:4*v-3*i <= 2*k-w:=by clear*-so bn ii iv vn eu en;omega
  have E:r-e <= 2*((r-e)/2)/\2*((r-e)/2) <= r-e:=by clear*-er ii iv vn eu en;omega
  have m:v <= e:=by clear*-ve ii iv vn eu en;omega
  have C:k <= r-w/\r-w <= k:=by clear*-kn ii iv vn eu en;omega
  have O:g-((2:ℤ)^l*D) <= r+i:=by clear*-lg ii iv vn eu en;omega
  have M:v <= 0\/2 <= r:=by clear*-vr ii iv vn eu en;omega
  have H:g-((2:ℤ)^l*D) <= 16*((g-(2:ℤ)^l*D)/16)/\16*((g-(2:ℤ)^l*D)/16) <= g-((2:ℤ)^l*D):=by clear*-ds gd ii iv vn eu en;omega
  by_contra! hn
  have K:1+(2501)*k+(2505)*r+(-4999)*e+(-441)*w+(-2500)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D) <= 0:=by clear*-hn;omega
  obtain Q|Q:=lt_or_ge ((r-e)/2) 0
  ·exact δc 2 Q E.1 B f
  ·obtain U|U:=lt_or_ge e 1
   ·linarith only[K,U,N,m,C,O,f,G]
   ·obtain V|V:=lt_or_ge k 0
    ·exact δg 1 Q E.2 U C.2 G V T c
    ·obtain M|M:=M
     ·obtain L|L:=lt_or_ge i 1
      ·obtain A|A:=lt_or_ge k 1
       ·exact δg 2 Q E.2 U C.2 G L A c
       ·obtain F|F:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 1
        ·linarith only[K,Q,A,F,N,E,C,M,H,B]
        ·linarith only[K,F,N,C,O,M,H,B,G]
      ·obtain A|A:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 1
       ·linarith only[K,Q,V,L,A,E,C,M,H,B]
       ·linarith only[K,L,A,C,O,M,H,B,G]
     ·obtain L|L:=lt_or_ge i 1
      ·obtain A|A:=lt_or_ge ((r-e)/2) 1
       ·exact δc 3 A E.1 M B
       ·obtain F|F:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 1
        ·obtain S|S:=lt_or_ge v 1
         ·linarith only[K,A,F,S,N,E,C,H,B,G]
         ·obtain P|P:=lt_or_ge k 3
          ·linarith only[U,L,A,S,P,E,C,G]
          ·linarith only[K,A,F,P,N,E,T,C,H,B]
        ·obtain S|S:=lt_or_ge v 1
         ·linarith only[K,F,S,N,C,O,H,B,G]
         ·obtain P|P:=lt_or_ge ((r-e)/2) 8
          ·linarith only[L,F,P,E,O,H,B]
          ·obtain W|W:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 2
           ·linarith only[K,P,W,N,E,T,C,H,B,G]
           ·linarith only[K,W,N,m,C,O,H,B,G]
      ·obtain A|A:=lt_or_ge ((r-e)/2) 1
       ·exact δc 3 A E.1 M B
       ·obtain F|F:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 1
        ·linarith only[K,L,A,F,E,T,C,H,B,G]
        ·linarith only[K,L,F,T,C,O,H,B,G]
 ·have step2:0 <= (2:ℤ)^l*D\/k-r+w <= 1*(2:ℤ)^l\/3*(2:ℤ)^l <= k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain ⟨p,hp'⟩:=parity ngt
    rcases lt_or_ge p 1 with pp|pp
    ·right;left;have mul:=mul_le_mul_of_nonneg_left (show p <= 0 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have step4:0 <= (2:ℤ)^l*D\/k-r+w <= 3*(2:ℤ)^l\/5*(2:ℤ)^l <= k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain ⟨p,hp'⟩:=parity ngt
    rcases lt_or_ge p 2 with pp|pp
    ·right;left;have mul:=mul_le_mul_of_nonneg_left (show p <= 1 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have step6:0 <= (2:ℤ)^l*D\/k-r+w <= 5*(2:ℤ)^l\/7*(2:ℤ)^l <= k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain ⟨p,hp'⟩:=parity ngt
    rcases lt_or_ge p 3 with pp|pp
    ·right;left;have mul:=mul_le_mul_of_nonneg_left (show p <= 2 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have step8:0 <= (2:ℤ)^l*D\/k-r+w <= 7*(2:ℤ)^l\/9*(2:ℤ)^l <= k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain ⟨p,hp'⟩:=parity ngt
    rcases lt_or_ge p 4 with pp|pp
    ·right;left;have mul:=mul_le_mul_of_nonneg_left (show p <= 3 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have step10:0 <= (2:ℤ)^l*D\/k-r+w <= 9*(2:ℤ)^l\/11*(2:ℤ)^l <= k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain ⟨p,hp'⟩:=parity ngt
    rcases lt_or_ge p 5 with pp|pp
    ·right;left;have mul:=mul_le_mul_of_nonneg_left (show p <= 4 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have step12:0 <= (2:ℤ)^l*D\/k-r+w <= 11*(2:ℤ)^l\/13*(2:ℤ)^l <= k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain ⟨p,hp'⟩:=parity ngt
    rcases lt_or_ge p 6 with pp|pp
    ·right;left;have mul:=mul_le_mul_of_nonneg_left (show p <= 5 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have step14:0 <= (2:ℤ)^l*D\/k-r+w <= 13*(2:ℤ)^l\/15*(2:ℤ)^l <= k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain ⟨p,hp'⟩:=parity ngt
    rcases lt_or_ge p 7 with pp|pp
    ·right;left;have mul:=mul_le_mul_of_nonneg_left (show p <= 6 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have step16:0 <= (2:ℤ)^l*D\/k-r+w <= 15*(2:ℤ)^l\/17*(2:ℤ)^l <= k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain ⟨p,hp'⟩:=parity ngt
    rcases lt_or_ge p 8 with pp|pp
    ·right;left;have mul:=mul_le_mul_of_nonneg_left (show p <= 7 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have gap75:g <= 8*(2:ℤ)^l\/16*(2:ℤ)^l <= g:=by
    rcases le_or_gt g (8*(2:ℤ)^l) with e0|e0
    ·exact Or.inl e0
    right
    have v75:=Int.le_of_dvd (sub_pos.mpr e0) (dvd_sub gg dvd_rfl)
    omega
  have C:0 <= i:=by clear*-ii ii iv vn eu en;omega
  have N:i+v <= 1:=by clear*-iv ii iv vn eu en;omega
  have E:e <= 1:=by clear*-eu ii iv vn eu en;omega
  have O:4*v-3*i <= 2*k-w:=by clear*-so bn ii iv vn eu en;omega
  have P:0 <= a:=by clear*-an ii iv vn eu en;omega
  have K:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=by clear*-lo ii iv vn eu en;omega
  have F:16 <= ((2:ℤ)^l):=by clear*-lh ii iv vn eu en;omega
  have Q:8*((2:ℤ)^l) <= g:=by clear*-upp ii iv vn eu en;omega
  have L:w <= 2*g+a-r/\2*g+a-r <= w:=by clear*-wm ii iv vn eu en;omega
  have M:w <= 2*r+i-4*v:=by clear*-wv ii iv vn eu en;omega
  have S:5*w <= 4*g+4*r-2*e+5*i+2:=by clear*-wp ii iv vn eu en;omega
  have G:v <= 0\/a <= 1/\1 <= a:=by clear*-va ii iv vn eu en;omega
  have A:0 <= ((2:ℤ)^l*D)\/k-r+w <= 9*((2:ℤ)^l)\/11*((2:ℤ)^l) <= k-r+w:=by clear*-step10 ii iv vn eu en;omega
  have B:g <= 8*((2:ℤ)^l)\/16*((2:ℤ)^l) <= g:=by clear*-gap75 ii iv vn eu en;omega
  by_contra! hn
  have H:1+(2501)*k+(2505)*r+(-4999)*e+(-441)*w+(-2500)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D) <= 0:=by clear*-hn;omega
  obtain A|A|A:=A
  ·linarith only[H,C,P,F,Q,N,L,M,A,E,O]
  ·linarith only[H,C,P,K,F,Q,N,L,A,E,O]
  ·obtain B|B:=B
   ·obtain G|G:=G
    ·linarith only[H,C,K,F,M,S,G,A,B,E]
    ·linarith only[H,C,K,F,L,M,S,G,A,B,E]
   ·linarith only[H,C,P,K,F,N,L,M,B,E,O]
def qcD:ueU:=⟨2501,2505,1,-500,-2499,3002,-9999,2500,0⟩
theorem xuy {j l:ℕ} (lj:l+3 <= j) (hl:l=3):qcD.Good72 0 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:8∣(2:ℤ)^l:=show (2:ℤ)^3∣2^l from pow_dvd_pow _ (by omega)
 have hh75:2∣(2:ℤ)^l:=dvd_trans (by decide:(2:ℤ)∣8) pd
 have gd:64∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g-> 8*(2:ℤ)^l <= g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(2:ℤ)^l=8:=by rw[hl];decide
 have parity (hn:(2:ℤ)^l*D<0):=(ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [ueU.value,qcD,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false,if_false]
  have N:0 <= i:=by clear*-ii ii iv vn eu en;omega
  have s:0 <= v:=by clear*-vn ii iv vn eu en;omega
  have L:i+v <= 1:=by clear*-iv ii iv vn eu en;omega
  have C:0 <= e:=by clear*-en ii iv vn eu en;omega
  have x:e <= 1:=by clear*-eu ii iv vn eu en;omega
  have U:0 <= r:=by clear*-rn ii iv vn eu en;omega
  have V:0 <= k+i:=by clear*-ki ii iv vn eu en;omega
  have M:4*v-3*i <= 2*k-w:=by clear*-so bn ii iv vn eu en;omega
  have m:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=by clear*-lo ii iv vn eu en;omega
  have H:8 <= ((2:ℤ)^l)/\((2:ℤ)^l) <= 8:=by clear*-lh ii iv vn eu en;omega
  have T:r-e <= 2*((r-e)/2)/\2*((r-e)/2) <= r-e:=by clear*-er ii iv vn eu en;omega
  have A:k-r+w <= -((2:ℤ)^l)\/((2:ℤ)^l) <= k-r+w\/k-r+w <= 0/\0 <= k-r+w:=by clear*-stp ii iv vn eu en;omega
  have O:0 <= ((2:ℤ)^l*D)\/k-r+w <= -3*((2:ℤ)^l)\/3*((2:ℤ)^l) <= k-r+w\/k-r+w <= ((2:ℤ)^l)/\((2:ℤ)^l) <= k-r+w\/k-r+w <= -((2:ℤ)^l)∧-((2:ℤ)^l) <= k-r+w:=by clear*-mov ii iv vn eu en;omega
  have E:g <= 0/\0 <= g:=by clear*-g0 ii iv vn eu en;omega
  have f:w <= r+i:=by clear*-wi ii iv vn eu en;omega
  have K:0 <= w∨-w <= k:=by clear*-zero ii iv vn eu en;omega
  have B:v <= 0\/2 <= r/\w <= 0:=by clear*-z3 ii iv vn eu en;omega
  have Q:v <= 0\/0 <= w\/1-w <= k:=by clear*-z3 ii iv vn eu en;omega
  have S:i+v <= 0\/e <= 0:=by clear*-nd ii iv vn eu en;omega
  have G:r-k-w <= ((2:ℤ)^l*D)\/k-r+w <= ((2:ℤ)^l*D):=by clear*-zl ii iv vn eu en;omega
  have P:0 <= ((2:ℤ)^l*D)\/k-r+w-8 <= 2*8*((k-r+w-8)/16)/\2*8*((k-r+w-8)/16) <= k-r+w-8:=by clear*-parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have F:1+(2501)*k+(2505)*r+(1)*e+(-500)*w+(-2499)*g+(3002)*i+(-9999)*v+(2500)*((2:ℤ)^l*D) <= 0:=by clear*-hn g0;omega
  obtain K|K:=K
  ·obtain P|P:=P
   ·obtain A|A|A:=A
    ·linarith only[F,H,A,E,L,K,C,P,V,M]
    ·linarith only[F,N,H,A,E,L,f,K,C,P]
    ·obtain B|B:=B
     ·linarith only[F,A,E,K,B,C,P,U,M]
     ·linarith only[F,A,E,L,K,B,C,P,M]
   ·obtain G|G:=G
    ·obtain A|A|A:=A
     ·linarith only[F,H,A,E,L,K,G,C,V,M]
     ·obtain B|B:=B
      ·linarith only[F,H,A,E,f,K,B,G,C,U]
      ·exact δl 17 F H.1 A C G E.1 B.2 B.1 L N
     ·obtain B|B:=B
      ·exact δh 3 F N M C G f U E.1 B
      ·linarith only[F,A,E,L,K,B,G,C,M]
    ·obtain A|A|A:=A
     ·obtain W|W:=lt_or_ge ((r-e)/2) 4
      ·obtain S|S:=S
       ·exact δj 1 W T.1 A V S s H.1 K x
       ·linarith only[W,s,H,T,A,L,K,S,V]
      ·obtain O|O|O|O|O:=O
       ·linarith only[F,W,H,T,A,O,E,L,K,C,M]
       ·linarith only[F,m,H,O,E,L,K,C,V,M]
       ·exact δd 1 H.1 A O
       ·exact δd 2 H.1 A O.2
       ·obtain B|B:=B
        ·linarith only[F,W,m,H,T,E,K,B,G,C,V]
        ·obtain c|c:=lt_or_ge i 1
         ·linarith only[F,W,c,T,E,K,G,C,V,M]
         ·exact δs 1 F m O.2 E.1 B.2 H.2 T.2 C W L c
     ·linarith only[F,N,H,A,E,L,f,K,G,C]
     ·obtain B|B:=B
      ·linarith only[F,A,E,K,B,G,C,U,M]
      ·linarith only[F,A,E,L,K,B,G,C,M]
  ·obtain G|G:=G
   ·obtain P|P:=P
    ·obtain B|B:=B
     ·linarith only[F,N,E,K,B,C,P,U,M]
     ·linarith only[F,N,E,L,B,G,C,P,M]
    ·obtain A|A|A:=A
     ·linarith only[F,N,H,A,E,L,K,G,C,M]
     ·obtain B|B:=B
      ·linarith only[F,N,H,A,E,f,B,G,C,U]
      ·exact δl 17 F H.1 A C G E.1 B.2 B.1 L N
     ·obtain B|B:=B
      ·exact δh 3 F N M C G f U E.1 B
      ·linarith only[F,N,A,E,L,B,G,C,M]
   ·obtain B|B:=B
    ·linarith only[F,N,E,K,B,G,C,U,M]
    ·obtain P|P:=P
     ·obtain A|A|A:=A
      ·linarith only[F,N,H,A,E,L,K,C,P,M]
      ·exact δl 16 F C E.1 G A B.2 H.1 B.1 L N
      ·linarith only[F,N,A,E,L,B,C,P,M]
     ·obtain A|A|A:=A
      ·obtain q|q:=lt_or_ge i 1
       ·obtain Q|Q|Q:=Q
        ·linarith only[F,N,H,A,E,K,Q,G,C,M]
        ·linarith only[F,q,H,A,E,K,Q,G,C,M]
        ·obtain c|c:=lt_or_ge v 1
         ·linarith only[F,c,N,H,A,E,B,Q,G,C]
         ·obtain o|o:=lt_or_ge ((r-e)/2) 5
          ·obtain S|S:=S
           ·linarith only[c,N,S]
           ·exact δf 13 o T.1 A Q H.1 S
          ·obtain O|O|O|O|O:=O
           ·linarith only[F,o,N,T,O,E,L,Q,C,M]
           ·linarith only[F,N,m,H,O,E,L,Q,C,M]
           ·exact δd 1 H.1 A O
           ·exact δd 2 H.1 A O.2
           ·linarith only[F,o,N,m,H,T,O,E,L,C,M]
       ·linarith only[F,q,H,A,E,L,K,B,G,C]
      ·exact δl 16 F C E.1 G A B.2 H.1 B.1 L N
      ·linarith only[F,N,A,E,L,B,G,C,M]
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have B:0 <= i:=by clear*-ii ii iv vn eu en;omega
  have C:i+v <= 1:=by clear*-iv ii iv vn eu en;omega
  have M:0 <= k+i:=by clear*-ki ii iv vn eu en;omega
  have E:4*v-3*i <= 2*k-w:=by clear*-so bn ii iv vn eu en;omega
  have F:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=by clear*-lo ii iv vn eu en;omega
  have G:8 <= ((2:ℤ)^l)/\((2:ℤ)^l) <= 8:=by clear*-lh ii iv vn eu en;omega
  have H:8*((2:ℤ)^l) <= g:=by clear*-upp ii iv vn eu en;omega
  have K:v <= e:=by clear*-ve ii iv vn eu en;omega
  have N:g <= r:=by clear*-gr ii iv vn eu en;omega
  have A:2*g <= w+r\/2*g-i <= r:=by clear*-far ii iv vn eu en;omega
  by_contra! hn
  have L:1+(2501)*k+(2505)*r+(1)*e+(-500)*w+(-2499)*g+(3002)*i+(-9999)*v+(2500)*((2:ℤ)^l*D) <= 0:=by clear*-hn;omega
  obtain A|A:=A
  ·linarith only[L,B,F,G,H,C,K,N,A,E]
  ·linarith only[L,B,F,G,H,C,K,A,M,E]
 ·have P:0 <= i:=by clear*-ii ii iv vn eu en;omega
  have M:i+v <= 1:=by clear*-iv ii iv vn eu en;omega
  have c:e <= 1:=by clear*-eu ii iv vn eu en;omega
  have f:0 <= r:=by clear*-rn ii iv vn eu en;omega
  have B:4*v-3*i <= 2*k-w:=by clear*-so bn ii iv vn eu en;omega
  have C:8 <= ((2:ℤ)^l)/\((2:ℤ)^l) <= 8:=by clear*-lh ii iv vn eu en;omega
  have Q:r-e <= 2*((r-e)/2)/\2*((r-e)/2) <= r-e:=by clear*-er ii iv vn eu en;omega
  have E:8*((2:ℤ)^l) <= g:=by clear*-upp ii iv vn eu en;omega
  have F:v <= e:=by clear*-ve ii iv vn eu en;omega
  have A:k <= r-w/\r-w <= k:=by clear*-kn ii iv vn eu en;omega
  have K:g-((2:ℤ)^l*D) <= r+i:=by clear*-lg ii iv vn eu en;omega
  have N:v <= 0\/2 <= r:=by clear*-vr ii iv vn eu en;omega
  have G:g-((2:ℤ)^l*D) <= 8*((g-(2:ℤ)^l*D)/8)/\8*((g-(2:ℤ)^l*D)/8) <= g-((2:ℤ)^l*D):=by clear*-ds gd ii iv vn eu en;omega
  by_contra! hn
  have H:1+(2501)*k+(2505)*r+(1)*e+(-500)*w+(-2499)*g+(3002)*i+(-9999)*v+(2500)*((2:ℤ)^l*D) <= 0:=by clear*-hn;omega
  obtain L|L:=lt_or_ge ((g-(2:ℤ)^l*D)/8) 1
  ·obtain N|N:=N
   ·linarith only[H,L,C,E,F,A,K,N,G,f,B]
   ·linarith only[H,L,P,C,E,M,F,A,N,G,B]
  ·obtain O|O:=lt_or_ge i 1
   ·obtain S|S:=lt_or_ge v 1
    ·linarith only[H,L,O,S,C,E,F,A,K,G,B]
    ·obtain T|T:=lt_or_ge ((r-e)/2) 4
     ·linarith only[L,O,T,Q,K,G,c]
     ·obtain U|U:=lt_or_ge k 5
      ·exact δg 4 O B A.2 Q.2 F T U S
      ·obtain V|V:=lt_or_ge ((r-e)/2) 5
       ·linarith only[H,U,V,P,C,Q,E,M,A,K,c]
       ·obtain W|W:=lt_or_ge ((g-(2:ℤ)^l*D)/8) 2
        ·linarith only[H,V,W,P,C,Q,E,M,F,A,G,B]
        ·linarith only[H,W,P,C,E,M,F,A,K,G,B]
   ·linarith only[H,L,O,C,E,M,F,A,K,G,B]
 ·have m:0 <= i:=by clear*-ii ii iv vn eu en;omega
  have o:0 <= v:=by clear*-vn ii iv vn eu en;omega
  have L:i+v <= 1:=by clear*-iv ii iv vn eu en;omega
  have xb:0 <= e:=by clear*-en ii iv vn eu en;omega
  have s:e <= 1:=by clear*-eu ii iv vn eu en;omega
  have U:4*v-3*i <= 2*k-w:=by clear*-so bn ii iv vn eu en;omega
  have Q:0 <= a:=by clear*-an ii iv vn eu en;omega
  have P:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=by clear*-lo ii iv vn eu en;omega
  have G:8 <= ((2:ℤ)^l)/\((2:ℤ)^l) <= 8:=by clear*-lh ii iv vn eu en;omega
  have B:r-e <= 2*((r-e)/2)/\2*((r-e)/2) <= r-e:=by clear*-er ii iv vn eu en;omega
  have c:k-r+w <= 8*((k-r+w)/8)/\8*((k-r+w)/8) <= k-r+w:=by clear*-td ii iv vn eu en;omega
  have C:g <= 8*8*(g/64)/\8*8*(g/64) <= g:=by clear*-gd ii iv vn eu en;omega
  have x:8*((2:ℤ)^l) <= g:=by clear*-upp ii iv vn eu en;omega
  have S:v <= e:=by clear*-ve ii iv vn eu en;omega
  have A:w <= 2*g+a-r/\2*g+a-r <= w:=by clear*-wm ii iv vn eu en;omega
  have y:w <= 2*r+i-4*v:=by clear*-wv ii iv vn eu en;omega
  have W:5*w <= 4*g+4*r-2*e+5*i+2:=by clear*-wp ii iv vn eu en;omega
  have F:v <= 0\/a <= 1/\1 <= a:=by clear*-va ii iv vn eu en;omega
  have f:0 <= ((2:ℤ)^l*D)\/k-r+w-8 <= 2*8*((k-r+w-8)/16)/\2*8*((k-r+w-8)/16) <= k-r+w-8:=by clear*-parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have N:1+(2501)*k+(2505)*r+(1)*e+(-500)*w+(-2499)*g+(3002)*i+(-9999)*v+(2500)*((2:ℤ)^l*D) <= 0:=by clear*-hn;omega
  obtain f|f:=f
  ·linarith only[N,m,Q,G,x,L,S,A,y,f,U]
  ·obtain q|q:=lt_or_ge ((k-r+w)/8) 11
   ·obtain H|H:=lt_or_ge ((k-r+w-8)/16) 5
    ·obtain O|O:=lt_or_ge ((r-e)/2) 24
     ·linarith only[H,O,o,Q,G,B,x,L,A,f,s,U]
     ·obtain E|E:=lt_or_ge ((k-r+w)/8) 9
      ·linarith only[N,E,m,Q,P,G,c,x,L,S,A,U]
      ·obtain M|M:=lt_or_ge (g/64) 2
       ·obtain F|F:=F
        ·linarith only[N,O,E,M,Q,P,G,B,c,C,S,A,F,U]
        ·obtain K|K:=lt_or_ge i 1
         ·obtain T|T:=lt_or_ge v 1
          ·linarith only[N,H,O,K,T,P,B,x,S,A,F,f,U]
          ·obtain xa|xa:=lt_or_ge ((r-e)/2) 25
           ·linarith only[H,K,T,xa,G,B,x,A,F,f,s,U]
           ·linarith only[N,E,M,xa,m,P,G,B,c,C,L,S,A,F]
         ·linarith only[N,H,O,K,P,G,B,L,S,A,F,f,U]
       ·linarith only[N,H,M,m,Q,P,G,C,L,S,A,f,U]
    ·linarith only[q,H,c,f]
   ·obtain H|H:=lt_or_ge ((r-e)/2) 22
    ·obtain O|O:=lt_or_ge e 1
     ·linarith only[H,O,o,Q,G,B,x,L,A,y]
     ·obtain E|E:=lt_or_ge ((r-e)/2) 21
      ·linarith only[E,o,Q,G,B,x,L,A,y,s]
      ·obtain M|M:=lt_or_ge k 45
       ·obtain V|V:=lt_or_ge (g/64) 2
        ·linarith only[q,O,E,M,V,o,B,c,C,L,W]
        ·linarith only[H,V,o,Q,B,C,L,A,W,s]
       ·obtain V|V:=lt_or_ge i 1
        ·obtain K|K:=lt_or_ge k 46
         ·obtain T|T:=lt_or_ge (g/64) 2
          ·linarith only[q,O,E,V,K,T,B,c,C,W]
          ·linarith only[H,V,T,Q,B,C,A,W,s]
         ·obtain F|F:=F
          ·obtain xa|xa:=lt_or_ge (g/64) 2
           ·linarith only[N,O,E,K,xa,m,P,G,B,C,W,F]
           ·linarith only[H,V,xa,Q,B,C,A,W,s]
          ·linarith only[H,V,G,B,x,A,W,F,s]
        ·obtain K|K:=lt_or_ge (g/64) 2
         ·linarith only[N,O,E,M,V,K,P,G,B,C,L,W]
         ·linarith only[H,K,o,Q,B,C,L,A,W,s]
    ·obtain O|O:=lt_or_ge k 45
     ·obtain E|E:=lt_or_ge (g/64) 2
      ·linarith only[q,H,O,E,o,B,c,C,L,W,xb]
      ·linarith only[q,O,E,o,Q,c,C,L,A,U]
     ·obtain E|E:=lt_or_ge i 1
      ·obtain M|M:=lt_or_ge k 46
       ·obtain V|V:=lt_or_ge (g/64) 2
        ·linarith only[q,H,E,M,V,B,c,C,W,xb]
        ·linarith only[q,E,M,V,o,Q,c,C,A,U]
       ·obtain F|F:=F
        ·obtain K|K:=lt_or_ge (g/64) 2
         ·linarith only[N,H,M,K,m,P,G,B,C,S,W,F]
         ·linarith only[N,E,K,Q,P,G,C,S,A,y,F,U]
        ·obtain K|K:=lt_or_ge v 1
         ·obtain T|T:=lt_or_ge (g/64) 2
          ·linarith only[N,H,M,K,T,m,P,G,B,C,S,A,F]
          ·linarith only[N,E,K,T,P,G,C,S,A,y,F,U]
         ·obtain T|T:=lt_or_ge (g/64) 2
          ·linarith only[N,q,H,T,m,P,G,B,c,C,L,S,A,F]
          ·linarith only[N,T,m,P,G,C,L,S,A,y,F,U]
      ·obtain M|M:=lt_or_ge (g/64) 2
       ·linarith only[N,H,O,E,M,P,G,B,C,L,S,W]
       ·linarith only[N,E,M,Q,P,G,C,L,S,A,y,U]
def zZ4:ueU:=⟨2501,2505,-2654,-469,-2499,6551,-9999,2500,0⟩
theorem xwP {j l:ℕ} (lj:l+3 <= j) (hl:l=3):zZ4.Good72 0 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:8∣(2:ℤ)^l:=show (2:ℤ)^3∣2^l from pow_dvd_pow _ (by omega)
 have hh75:2∣(2:ℤ)^l:=dvd_trans (by decide:(2:ℤ)∣8) pd
 have gd:64∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g-> 8*(2:ℤ)^l <= g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(2:ℤ)^l=8:=by rw[hl];decide
 have parity (hn:(2:ℤ)^l*D<0):=(ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [ueU.value,zZ4,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false,if_false]
  have G:0 <= i:=by clear*-ii ii iv vn eu en;omega
  have y:0 <= v:=by clear*-vn ii iv vn eu en;omega
  have T:i+v <= 1:=by clear*-iv ii iv vn eu en;omega
  have xc:0 <= e:=by clear*-en ii iv vn eu en;omega
  have Q:e <= 1:=by clear*-eu ii iv vn eu en;omega
  have V:0 <= r:=by clear*-rn ii iv vn eu en;omega
  have o:0 <= k+i:=by clear*-ki ii iv vn eu en;omega
  have L:4*v-3*i <= 2*k-w:=by clear*-so bn ii iv vn eu en;omega
  have q:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=by clear*-lo ii iv vn eu en;omega
  have F:8 <= ((2:ℤ)^l)/\((2:ℤ)^l) <= 8:=by clear*-lh ii iv vn eu en;omega
  have P:r-e <= 2*((r-e)/2)/\2*((r-e)/2) <= r-e:=by clear*-er ii iv vn eu en;omega
  have A:k-r+w <= -((2:ℤ)^l)\/((2:ℤ)^l) <= k-r+w\/k-r+w <= 0/\0 <= k-r+w:=by clear*-stp ii iv vn eu en;omega
  have N:0 <= ((2:ℤ)^l*D)\/k-r+w <= -3*((2:ℤ)^l)\/3*((2:ℤ)^l) <= k-r+w\/k-r+w <= ((2:ℤ)^l)/\((2:ℤ)^l) <= k-r+w\/k-r+w <= -((2:ℤ)^l)∧-((2:ℤ)^l) <= k-r+w:=by clear*-mov ii iv vn eu en;omega
  have C:g <= 0/\0 <= g:=by clear*-g0 ii iv vn eu en;omega
  have U:w <= r+i:=by clear*-wi ii iv vn eu en;omega
  have M:0 <= w∨-w <= k:=by clear*-zero ii iv vn eu en;omega
  have K:v <= 0\/2 <= r/\w <= 0:=by clear*-z3 ii iv vn eu en;omega
  have f:v <= 0\/0 <= w\/1-w <= k:=by clear*-z3 ii iv vn eu en;omega
  have B:i+v <= 0\/e <= 0:=by clear*-nd ii iv vn eu en;omega
  have S:r <= 0\/2 <= r\/w <= 0\/2 <= w\/k <= 1:=by clear*-sh ii iv vn eu en;omega
  have H:r-k-w <= ((2:ℤ)^l*D)\/k-r+w <= ((2:ℤ)^l*D):=by clear*-zl ii iv vn eu en;omega
  have O:0 <= ((2:ℤ)^l*D)\/k-r+w-8 <= 2*8*((k-r+w-8)/16)/\2*8*((k-r+w-8)/16) <= k-r+w-8:=by clear*-parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have E:1+(2501)*k+(2505)*r+(-2654)*e+(-469)*w+(-2499)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D) <= 0:=by clear*-hn g0;omega
  obtain M|M:=M
  ·obtain O|O:=O
   ·obtain B|B:=B
    ·obtain W|W:=lt_or_ge ((r-e)/2) 0
     ·exact δc 2 W P.1 Q V
     ·obtain A|A|A:=A
      ·linarith only[E,F,A,C,M,B,O,Q,o,L]
      ·exact δs 0 E A U P.2 Q W F.1 C.1 O B G
      ·linarith only[E,W,G,P,A,C,M,B,O,L]
    ·obtain K|K:=K
     ·linarith only[E,G,C,U,M,K,B,O,L]
     ·linarith only[E,G,C,T,M,K,B,O,L]
   ·obtain H|H:=H
    ·obtain B|B:=B
     ·obtain m|m:=lt_or_ge ((r-e)/2) 0
      ·exact δc 2 m P.1 Q V
      ·obtain A|A|A:=A
       ·linarith only[E,F,A,C,M,B,H,Q,o,L]
       ·obtain S|S|S|S|S:=S
        ·exact δr 28 E F.1 A H P.2 U S C.1 m B G
        ·exact δl 12 E F.1 A H U S C.1 Q B G
        ·exact δr 29 E F.1 A H P.2 U S C.1 m B G
        ·exact δl 13 E F.1 A H U S C.1 Q B G
        ·exact δf 3 y A U B F.1 S
       ·linarith only[E,m,G,P,A,C,M,B,H,L]
     ·obtain A|A|A:=A
      ·linarith only[E,F,A,C,T,M,B,H,o,L]
      ·obtain K|K:=K
       ·exact δl 11 E F.1 A H U V G C.1 B K
       ·exact δl 14 E F.1 A H C.1 K.2 B K.1 T G
      ·obtain K|K:=K
       ·exact δh 2 E L H U V G C.1 B K
       ·linarith only[E,A,C,T,M,K,B,H,L]
    ·obtain B|B:=B
     ·obtain m|m:=lt_or_ge ((r-e)/2) 0
      ·exact δc 2 m P.1 Q V
      ·obtain A|A|A:=A
       ·obtain c|c:=lt_or_ge e 1
        ·linarith only[E,c,F,A,C,M,B,H,o,L]
        ·obtain s|s:=lt_or_ge ((r-e)/2) 4
         ·exact δj 1 s P.1 A o B y F.1 M Q
         ·obtain N|N|N|N|N:=N
          ·linarith only[E,s,F,P,A,N,C,M,B,Q,L]
          ·linarith only[E,q,F,N,C,M,B,Q,o,L]
          ·exact δd 1 F.1 A N
          ·exact δd 2 F.1 A N.2
          ·linarith only[E,c,s,G,q,F,P,N,C,B,L]
       ·linarith only[E,G,F,A,C,U,M,B,H,Q]
       ·linarith only[E,m,G,P,A,C,M,B,H,L]
     ·obtain A|A|A:=A
      ·obtain xa|xa:=lt_or_ge i 1
       ·linarith only[E,xa,F,A,C,M,B,H,o,L]
       ·linarith only[E,xa,F,A,C,T,M,B,H,o]
      ·linarith only[E,G,F,A,C,T,U,B,H,V]
      ·obtain K|K:=K
       ·linarith only[E,A,C,M,K,B,H,V,L]
       ·linarith only[E,A,C,T,M,K,B,H,L]
  ·obtain H|H:=H
   ·obtain B|B:=B
    ·obtain W|W:=lt_or_ge ((r-e)/2) 0
     ·exact δc 2 W P.1 Q V
     ·obtain O|O:=O
      ·linarith only[E,W,G,P,C,B,H,O,V,L]
      ·obtain A|A|A:=A
       ·linarith only[E,G,F,A,C,M,B,H,Q,L]
       ·obtain S|S|S|S|S:=S
        ·exact δr 28 E F.1 A H P.2 U S C.1 W B G
        ·exact δl 12 E F.1 A H U S C.1 Q B G
        ·exact δr 29 E F.1 A H P.2 U S C.1 W B G
        ·exact δl 13 E F.1 A H U S C.1 Q B G
        ·exact δf 3 y A U B F.1 S
       ·linarith only[E,W,G,P,A,C,B,H,V,L]
    ·obtain O|O:=O
     ·obtain K|K:=K
      ·linarith only[E,G,C,M,K,B,O,V,L]
      ·linarith only[E,G,C,T,K,B,H,O,L]
     ·obtain A|A|A:=A
      ·linarith only[E,G,F,A,C,T,M,B,H,L]
      ·obtain K|K:=K
       ·exact δl 11 E F.1 A H U V G C.1 B K
       ·exact δl 14 E F.1 A H C.1 K.2 B K.1 T G
      ·obtain K|K:=K
       ·exact δh 2 E L H U V G C.1 B K
       ·linarith only[E,G,A,C,T,K,B,H,L]
   ·obtain B|B:=B
    ·obtain W|W:=lt_or_ge ((r-e)/2) 0
     ·exact δc 2 W P.1 Q V
     ·obtain O|O:=O
      ·obtain A|A|A:=A
       ·linarith only[E,G,F,A,C,M,B,O,Q,L]
       ·exact δl 10 E H A U V C.1 Q F.1 B G
       ·linarith only[E,W,G,P,A,C,M,B,O,L]
      ·obtain A|A|A:=A
       ·obtain c|c:=lt_or_ge ((r-e)/2) 4
        ·exact δf 12 c P.1 A M F.1 Q
        ·obtain N|N|N|N|N:=N
         ·linarith only[E,c,G,P,N,C,M,B,Q,L]
         ·linarith only[E,G,q,F,N,C,M,B,Q,L]
         ·exact δd 1 F.1 A N
         ·exact δd 2 F.1 A N.2
         ·linarith only[E,c,G,q,F,P,N,C,M,B,L]
       ·exact δl 10 E H A U V C.1 Q F.1 B G
       ·linarith only[E,W,G,P,A,C,M,B,H,L]
    ·obtain K|K:=K
     ·linarith only[E,G,C,M,K,B,H,V,L]
     ·obtain O|O:=O
      ·obtain A|A|A:=A
       ·linarith only[E,G,F,A,C,T,M,B,O,L]
       ·exact δl 15 E C.1 H A K.2 B F.1 K.1 T G
       ·linarith only[E,G,A,C,T,K,B,O,L]
      ·obtain A|A|A:=A
       ·obtain c|c:=lt_or_ge i 1
        ·obtain f|f|f:=f
         ·linarith only[E,G,F,A,C,M,f,B,H,L]
         ·linarith only[E,c,F,A,C,M,f,B,H,L]
         ·obtain xb|xb:=lt_or_ge v 1
          ·linarith only[E,xb,G,F,A,C,K,f,B,H]
          ·obtain x|x:=lt_or_ge ((r-e)/2) 5
           ·exact δf 13 x P.1 A f F.1 B
           ·obtain N|N|N|N|N:=N
            ·linarith only[E,x,G,P,N,C,T,f,B,L]
            ·linarith only[E,G,q,F,N,C,T,f,B,L]
            ·exact δd 1 F.1 A N
            ·exact δd 2 F.1 A N.2
            ·linarith only[E,x,G,q,F,P,N,C,T,xc,L]
        ·linarith only[E,c,F,A,C,T,M,K,B,H]
       ·exact δl 15 E C.1 H A K.2 B F.1 K.1 T G
       ·linarith only[E,G,A,C,T,K,B,H,L]
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have B:0 <= i:=by clear*-ii ii iv vn eu en;omega
  have L:i+v <= 1:=by clear*-iv ii iv vn eu en;omega
  have C:e <= 1:=by clear*-eu ii iv vn eu en;omega
  have M:0 <= k+i:=by clear*-ki ii iv vn eu en;omega
  have E:4*v-3*i <= 2*k-w:=by clear*-so bn ii iv vn eu en;omega
  have F:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=by clear*-lo ii iv vn eu en;omega
  have G:8 <= ((2:ℤ)^l)/\((2:ℤ)^l) <= 8:=by clear*-lh ii iv vn eu en;omega
  have H:8*((2:ℤ)^l) <= g:=by clear*-upp ii iv vn eu en;omega
  have N:v <= e:=by clear*-ve ii iv vn eu en;omega
  have O:g <= r:=by clear*-gr ii iv vn eu en;omega
  have A:5*g <= 4*r\/2*g <= w+r:=by clear*-fd ii iv vn eu en;omega
  by_contra! hn
  have K:1+(2501)*k+(2505)*r+(-2654)*e+(-469)*w+(-2499)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D) <= 0:=by clear*-hn;omega
  obtain A|A:=A
  ·linarith only[K,B,F,G,H,L,A,C,M,E]
  ·linarith only[K,B,F,G,H,N,O,A,C,E]
 ·have P:0 <= i:=by clear*-ii ii iv vn eu en;omega
  have q:0 <= v:=by clear*-vn ii iv vn eu en;omega
  have V:i+v <= 1:=by clear*-iv ii iv vn eu en;omega
  have C:e <= 1:=by clear*-eu ii iv vn eu en;omega
  have s:0 <= r:=by clear*-rn ii iv vn eu en;omega
  have E:4*v-3*i <= 2*k-w:=by clear*-so bn ii iv vn eu en;omega
  have F:8 <= ((2:ℤ)^l)/\((2:ℤ)^l) <= 8:=by clear*-lh ii iv vn eu en;omega
  have B:r-e <= 2*((r-e)/2)/\2*((r-e)/2) <= r-e:=by clear*-er ii iv vn eu en;omega
  have G:8*((2:ℤ)^l) <= g:=by clear*-upp ii iv vn eu en;omega
  have c:v <= e:=by clear*-ve ii iv vn eu en;omega
  have A:k <= r-w/\r-w <= k:=by clear*-kn ii iv vn eu en;omega
  have Q:g-((2:ℤ)^l*D) <= r+i:=by clear*-lg ii iv vn eu en;omega
  have S:v <= 0\/2 <= r:=by clear*-vr ii iv vn eu en;omega
  have T:g-((2:ℤ)^l*D) <= 8*((g-(2:ℤ)^l*D)/8)/\8*((g-(2:ℤ)^l*D)/8) <= g-((2:ℤ)^l*D):=by clear*-ds gd ii iv vn eu en;omega
  by_contra! hn
  have H:1+(2501)*k+(2505)*r+(-2654)*e+(-469)*w+(-2499)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D) <= 0:=by clear*-hn;omega
  obtain U|U:=lt_or_ge ((r-e)/2) 0
  ·exact δc 2 U B.1 C s
  ·obtain S|S:=S
   ·obtain K|K:=lt_or_ge e 1
    ·linarith only[H,K,P,F,G,A,Q,S,s,E]
    ·obtain N|N:=lt_or_ge k 0
     ·exact δg 1 U B.2 K A.2 E N V q
     ·obtain O|O:=lt_or_ge i 1
      ·obtain L|L:=lt_or_ge k 1
       ·exact δg 2 U B.2 K A.2 E O L q
       ·obtain M|M:=lt_or_ge ((g-(2:ℤ)^l*D)/8) 1
        ·linarith only[H,U,L,M,P,F,B,G,A,S,T,C]
        ·linarith only[H,M,P,F,G,A,Q,S,T,C,E]
      ·linarith only[H,N,O,F,G,A,Q,S,C,E]
   ·obtain K|K:=lt_or_ge ((r-e)/2) 1
    ·exact δc 3 K B.1 S C
    ·obtain N|N:=lt_or_ge i 1
     ·obtain O|O:=lt_or_ge v 1
      ·obtain L|L:=lt_or_ge e 1
       ·linarith only[H,O,L,P,F,G,A,Q,S,E]
       ·obtain M|M:=lt_or_ge ((g-(2:ℤ)^l*D)/8) 1
        ·linarith only[H,K,O,L,M,P,F,B,G,A,T,E]
        ·linarith only[H,O,M,P,F,G,A,Q,T,C,E]
      ·obtain L|L:=lt_or_ge k 3
       ·linarith only[K,N,O,L,B,c,A,E]
       ·obtain M|M:=lt_or_ge ((g-(2:ℤ)^l*D)/8) 1
        ·linarith only[H,K,L,M,P,F,B,G,V,A,T,C]
        ·obtain W|W:=lt_or_ge ((r-e)/2) 4
         ·linarith only[N,M,W,B,Q,T,C]
         ·obtain f|f:=lt_or_ge k 5
          ·exact δg 4 N E A.2 B.2 c W f O
          ·obtain m|m:=lt_or_ge ((g-(2:ℤ)^l*D)/8) 2
           ·linarith only[H,W,f,m,P,F,B,G,V,A,T,C]
           ·obtain o|o:=lt_or_ge ((r-e)/2) 8
            ·linarith only[o,N,m,B,Q,T,C]
            ·linarith only[H,o,P,F,B,G,c,A,Q,C,E]
     ·linarith only[H,K,N,F,B,G,V,A,Q,C,E]
 ·have O:0 <= i:=by clear*-ii ii iv vn eu en;omega
  have y:0 <= v:=by clear*-vn ii iv vn eu en;omega
  have V:i+v <= 1:=by clear*-iv ii iv vn eu en;omega
  have E:e <= 1:=by clear*-eu ii iv vn eu en;omega
  have P:4*v-3*i <= 2*k-w:=by clear*-so bn ii iv vn eu en;omega
  have S:0 <= a:=by clear*-an ii iv vn eu en;omega
  have K:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=by clear*-lo ii iv vn eu en;omega
  have B:8 <= ((2:ℤ)^l)/\((2:ℤ)^l) <= 8:=by clear*-lh ii iv vn eu en;omega
  have M:r-e <= 2*((r-e)/2)/\2*((r-e)/2) <= r-e:=by clear*-er ii iv vn eu en;omega
  have q:k-r+w <= 8*((k-r+w)/8)/\8*((k-r+w)/8) <= k-r+w:=by clear*-td ii iv vn eu en;omega
  have L:g <= 8*8*(g/64)/\8*8*(g/64) <= g:=by clear*-gd ii iv vn eu en;omega
  have T:8*((2:ℤ)^l) <= g:=by clear*-upp ii iv vn eu en;omega
  have s:v <= e:=by clear*-ve ii iv vn eu en;omega
  have F:w <= 2*g+a-r/\2*g+a-r <= w:=by clear*-wm ii iv vn eu en;omega
  have m:w <= 2*r+i-4*v:=by clear*-wv ii iv vn eu en;omega
  have U:5*w <= 4*g+4*r-2*e+5*i+2:=by clear*-wp ii iv vn eu en;omega
  have A:v <= 0\/a <= 1/\1 <= a:=by clear*-va ii iv vn eu en;omega
  have Q:0 <= ((2:ℤ)^l*D)\/k-r+w-8 <= 2*8*((k-r+w-8)/16)/\2*8*((k-r+w-8)/16) <= k-r+w-8:=by clear*-parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have H:1+(2501)*k+(2505)*r+(-2654)*e+(-469)*w+(-2499)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D) <= 0:=by clear*-hn;omega
  obtain Q|Q:=Q
  ·linarith only[H,O,S,B,T,s,F,m,Q,E,P]
  ·obtain o|o:=lt_or_ge ((k-r+w)/8) 11
   ·obtain C|C:=lt_or_ge ((k-r+w-8)/16) 5
    ·obtain A|A:=A
     ·linarith only[H,C,O,S,K,B,T,F,A,Q,E,P]
     ·obtain W|W:=lt_or_ge i 1
      ·obtain G|G:=lt_or_ge v 1
       ·linarith only[H,C,G,O,K,B,T,F,A,Q,E,P]
       ·obtain c|c:=lt_or_ge ((r-e)/2) 25
        ·linarith only[C,W,G,c,B,M,T,F,A,Q,E,P]
        ·obtain f|f:=lt_or_ge (g/64) 2
         ·linarith only[H,c,f,O,K,B,M,L,V,F,A,E,P]
         ·linarith only[H,C,f,O,K,B,L,V,F,A,Q,E,P]
      ·linarith only[H,C,W,K,B,T,V,F,A,Q,E,P]
    ·linarith only[o,C,q,Q]
   ·obtain C|C:=lt_or_ge i 1
    ·obtain N|N:=lt_or_ge ((r-e)/2) 22
     ·obtain W|W:=lt_or_ge e 1
      ·exact δl 28 C m F.2 S M.1 W T N y B.1
      ·obtain G|G:=lt_or_ge ((r-e)/2) 21
       ·exact δi 28 C U F.2 S T M.1 E G B.1
       ·obtain c|c:=lt_or_ge k 46
        ·obtain f|f:=lt_or_ge (g/64) 2
         ·linarith only[o,C,W,G,c,f,M,q,L,U]
         ·linarith only[C,N,f,S,M,L,F,U,E]
        ·obtain A|A:=A
         ·obtain x|x:=lt_or_ge (g/64) 2
          ·linarith only[H,G,c,x,O,K,B,M,L,U,A,E]
          ·linarith only[C,N,x,S,M,L,F,U,E]
         ·exact δi 26 C U F.2 T A.2 M.1 E N B.1
     ·obtain A|A:=A
      ·obtain G|G:=lt_or_ge (g/64) 2
       ·linarith only[H,o,N,G,O,K,B,M,q,L,s,U,A]
       ·linarith only[H,G,O,S,K,B,L,F,m,A,E,P]
      ·obtain G|G:=lt_or_ge (g/64) 2
       ·linarith only[H,o,N,G,O,K,B,M,q,L,V,s,F,A]
       ·linarith only[H,G,O,K,B,L,V,F,m,A,E,P]
    ·obtain N|N:=lt_or_ge (g/64) 2
     ·linarith only[H,o,C,N,K,B,q,L,V,m,U,E]
     ·linarith only[H,C,N,S,K,B,L,V,F,m,E,P]
def zVO:ueU:=⟨2501,2504,-4999,-472,-2499,6551,-9999,2500,7029⟩
theorem xvy {j l:ℕ} (lj:l+3 <= j) (hl:l=6):zVO.Good72 0 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:64∣(2:ℤ)^l:=show (2:ℤ)^6∣2^l from pow_dvd_pow _ (by omega)
 have hh75:2∣(2:ℤ)^l:=dvd_trans (by decide:(2:ℤ)∣64) pd
 have gd:512∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g-> 8*(2:ℤ)^l <= g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(2:ℤ)^l=64:=by rw[hl];decide
 have parity (hn:(2:ℤ)^l*D<0):=(ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [ueU.value,zVO,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false,if_false]
  have G:0 <= i:=by clear*-ii ii iv vn eu en;omega
  have m:0 <= v:=by clear*-vn ii iv vn eu en;omega
  have f:i+v <= 1:=by clear*-iv ii iv vn eu en;omega
  have O:e <= 1:=by clear*-eu ii iv vn eu en;omega
  have T:0 <= r:=by clear*-rn ii iv vn eu en;omega
  have y:0 <= k+i:=by clear*-ki ii iv vn eu en;omega
  have L:4*v-3*i <= 2*k-w:=by clear*-so bn ii iv vn eu en;omega
  have xa:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=by clear*-lo ii iv vn eu en;omega
  have F:64 <= ((2:ℤ)^l)/\((2:ℤ)^l) <= 64:=by clear*-lh ii iv vn eu en;omega
  have M:r-e <= 2*((r-e)/2)/\2*((r-e)/2) <= r-e:=by clear*-er ii iv vn eu en;omega
  have A:k-r+w <= -((2:ℤ)^l)\/((2:ℤ)^l) <= k-r+w\/k-r+w <= 0/\0 <= k-r+w:=by clear*-stp ii iv vn eu en;omega
  have S:0 <= ((2:ℤ)^l*D)\/k-r+w <= -3*((2:ℤ)^l)\/3*((2:ℤ)^l) <= k-r+w\/k-r+w <= ((2:ℤ)^l)/\((2:ℤ)^l) <= k-r+w\/k-r+w <= -((2:ℤ)^l)∧-((2:ℤ)^l) <= k-r+w:=by clear*-mov ii iv vn eu en;omega
  have C:g <= 0/\0 <= g:=by clear*-g0 ii iv vn eu en;omega
  have W:w <= r+i:=by clear*-wi ii iv vn eu en;omega
  have N:0 <= w∨-w <= k:=by clear*-zero ii iv vn eu en;omega
  have Q:v <= 0\/2 <= r/\w <= 0:=by clear*-z3 ii iv vn eu en;omega
  have s:v <= 0\/0 <= w\/1-w <= k:=by clear*-z3 ii iv vn eu en;omega
  have B:i+v <= 0\/e <= 0:=by clear*-nd ii iv vn eu en;omega
  have V:r <= 0\/2 <= r\/w <= 0\/2 <= w\/k <= 1:=by clear*-sh ii iv vn eu en;omega
  have H:r-k-w <= ((2:ℤ)^l*D)\/k-r+w <= ((2:ℤ)^l*D):=by clear*-zl ii iv vn eu en;omega
  have c:0 <= ((2:ℤ)^l*D)\/k-r+w-64 <= 2*64*((k-r+w-64)/128)/\2*64*((k-r+w-64)/128) <= k-r+w-64:=by clear*-parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have E:1+(2501)*k+(2504)*r+(-4999)*e+(-472)*w+(-2499)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)+(7029)*0 <= 0:=by clear*-hn g0;omega
  obtain c|c:=c
  ·obtain N|N:=N
   ·obtain B|B:=B
    ·obtain x|x:=lt_or_ge ((r-e)/2) 0
     ·exact δc 2 x M.1 O T
     ·obtain A|A|A:=A
      ·linarith only[E,F,A,C,N,B,c,O,y,L]
      ·exact δk 27 E A W T F.1 C.1 c O B G
      ·obtain q|q:=lt_or_ge e 1
       ·linarith only[E,q,A,C,N,B,c,T,L]
       ·obtain P|P:=lt_or_ge k 1
        ·exact δg 0 x M.2 q A.2 L P B m
        ·exact δk 24 E A.1 M.2 x P C.1 c O B G
    ·obtain Q|Q:=Q
     ·linarith only[E,G,C,N,Q,B,c,T,L]
     ·linarith only[E,G,C,f,N,Q,B,c,L]
   ·obtain B|B:=B
    ·obtain x|x:=lt_or_ge ((r-e)/2) 0
     ·exact δc 2 x M.1 O T
     ·obtain A|A|A:=A
      ·linarith only[E,G,F,A,C,N,B,c,O,L]
      ·exact δk 27 E A W T F.1 C.1 c O B G
      ·obtain q|q:=lt_or_ge e 1
       ·linarith only[E,q,G,C,N,B,c,T,L]
       ·obtain P|P:=lt_or_ge k 1
        ·exact δg 0 x M.2 q A.2 L P B m
        ·exact δk 24 E A.1 M.2 x P C.1 c O B G
    ·obtain Q|Q:=Q
     ·linarith only[E,G,C,N,Q,B,c,T,L]
     ·obtain A|A|A:=A
      ·linarith only[E,G,F,A,C,f,N,B,c,L]
      ·linarith only[E,G,F,A,C,f,W,Q,B,c]
      ·linarith only[E,G,A,C,f,Q,B,c,L]
  ·obtain H|H:=H
   ·obtain B|B:=B
    ·obtain N|N:=N
     ·obtain U|U:=lt_or_ge ((r-e)/2) 0
      ·exact δc 2 U M.1 O T
      ·obtain A|A|A:=A
       ·linarith only[E,F,A,C,N,B,H,O,y,L]
       ·obtain V|V|V|V|V:=V
        ·exact δp 9 E F.1 A H C.1 W M.2 V U B G
        ·obtain K|K:=lt_or_ge ((r-e)/2) 1
         ·exact δc 3 K M.1 V O
         ·exact δp 8 E F.1 A H W M.2 K C.1 O B G
        ·exact δp 7 E F.1 W A H M.2 C.1 V U B G
        ·obtain K|K:=lt_or_ge ((r-e)/2) 1
         ·exact δf 10 K M.1 W B m V O
         ·exact δp 8 E F.1 A H W M.2 K C.1 O B G
        ·exact δf 6 m A W B F.1 V
       ·obtain P|P:=lt_or_ge e 1
        ·linarith only[E,P,A,C,N,B,H,T,L]
        ·obtain K|K:=lt_or_ge k 1
         ·exact δg 0 U M.2 P A.2 L K B m
         ·exact δk 26 E H A.1 M.2 U K C.1 O B G
     ·obtain U|U:=lt_or_ge ((r-e)/2) 0
      ·exact δc 2 U M.1 O T
      ·obtain A|A|A:=A
       ·linarith only[E,G,F,A,C,N,B,H,O,L]
       ·obtain V|V|V|V|V:=V
        ·exact δp 9 E F.1 A H C.1 W M.2 V U B G
        ·obtain K|K:=lt_or_ge ((r-e)/2) 1
         ·exact δc 3 K M.1 V O
         ·exact δp 8 E F.1 A H W M.2 K C.1 O B G
        ·exact δp 7 E F.1 W A H M.2 C.1 V U B G
        ·obtain K|K:=lt_or_ge ((r-e)/2) 1
         ·exact δf 10 K M.1 W B m V O
         ·exact δp 8 E F.1 A H W M.2 K C.1 O B G
        ·exact δf 6 m A W B F.1 V
       ·obtain P|P:=lt_or_ge e 1
        ·linarith only[E,P,G,A,C,B,H,T,L]
        ·obtain K|K:=lt_or_ge k 1
         ·exact δg 0 U M.2 P A.2 L K B m
         ·exact δk 26 E H A.1 M.2 U K C.1 O B G
    ·obtain A|A|A:=A
     ·linarith only[E,G,F,A,C,f,B,H,T,y]
     ·obtain Q|Q:=Q
      ·linarith only[E,G,F,A,C,W,Q,B,H,T]
      ·linarith only[E,G,F,A,C,f,Q,B,H]
     ·obtain Q|Q:=Q
      ·linarith only[E,G,C,W,Q,B,H,T,L]
      ·linarith only[E,G,A,C,f,Q,B,H,L]
   ·obtain N|N:=N
    ·obtain B|B:=B
     ·obtain U|U:=lt_or_ge ((r-e)/2) 0
      ·exact δc 2 U M.1 O T
      ·obtain A|A|A:=A
       ·obtain P|P:=lt_or_ge e 1
        ·linarith only[E,P,F,A,C,N,B,H,y,L]
        ·obtain K|K:=lt_or_ge ((r-e)/2) 32
         ·exact δj 4 K M.1 A y B m F.1 N O
         ·obtain S|S|S|S|S:=S
          ·linarith only[E,K,F,M,A,S,C,N,B,O,L]
          ·linarith only[E,xa,F,S,C,N,B,O,y,L]
          ·exact δd 7 F.1 A S
          ·exact δd 8 F.1 A S.2
          ·obtain o|o:=lt_or_ge k 1
           ·exact δh 6 P M.2 S.2 F.2 L K o B m
           ·linarith only[E,K,o,G,M,C,N,B,H,O]
       ·exact δk 25 E H A W T C.1 F.1 O B G
       ·obtain P|P:=lt_or_ge e 1
        ·linarith only[E,P,A,C,N,B,H,T,L]
        ·obtain K|K:=lt_or_ge k 1
         ·exact δg 0 U M.2 P A.2 L K B m
         ·linarith only[E,U,K,G,M,C,N,B,H,O]
     ·obtain A|A|A:=A
      ·obtain q|q:=lt_or_ge i 1
       ·linarith only[E,q,F,A,C,N,B,H,y,L]
       ·linarith only[E,q,F,A,C,f,N,B,H,y]
      ·linarith only[E,G,F,A,C,f,W,B,H,T]
      ·obtain Q|Q:=Q
       ·linarith only[E,A,C,N,Q,B,H,T,L]
       ·linarith only[E,A,C,f,N,Q,B,H,L]
    ·obtain B|B:=B
     ·obtain U|U:=lt_or_ge ((r-e)/2) 0
      ·exact δc 2 U M.1 O T
      ·obtain A|A|A:=A
       ·obtain P|P:=lt_or_ge e 1
        ·linarith only[E,P,G,F,A,C,N,B,H,L]
        ·obtain K|K:=lt_or_ge ((r-e)/2) 32
         ·exact δf 18 K M.1 A N F.1 O
         ·obtain S|S|S|S|S:=S
          ·linarith only[E,K,G,M,S,C,N,B,O,L]
          ·linarith only[E,G,xa,F,S,C,N,B,O,L]
          ·exact δd 7 F.1 A S
          ·exact δd 8 F.1 A S.2
          ·obtain o|o:=lt_or_ge k 1
           ·exact δh 6 P M.2 S.2 F.2 L K o B m
           ·exact δp 6 E H xa F.2 M.2 K o C.1 O B G
       ·exact δk 25 E H A W T C.1 F.1 O B G
       ·obtain P|P:=lt_or_ge e 1
        ·linarith only[E,P,G,C,N,B,H,T,L]
        ·obtain K|K:=lt_or_ge k 1
         ·exact δg 0 U M.2 P A.2 L K B m
         ·linarith only[E,U,K,G,M,A,C,B,H,O]
     ·obtain Q|Q:=Q
      ·linarith only[E,G,C,N,Q,B,H,T,L]
      ·obtain A|A|A:=A
       ·obtain P|P:=lt_or_ge i 1
        ·obtain s|s|s:=s
         ·linarith only[E,G,F,A,C,N,s,B,H,L]
         ·linarith only[E,P,F,A,C,N,s,B,H,L]
         ·obtain xb|xb:=lt_or_ge v 1
          ·linarith only[E,xb,G,F,A,C,Q,s,B,H]
          ·obtain o|o:=lt_or_ge ((r-e)/2) 33
           ·linarith only[o,F,M,A,s,B]
           ·obtain S|S|S|S|S:=S
            ·linarith only[E,o,G,M,S,C,f,s,B,L]
            ·linarith only[E,G,xa,F,S,C,f,s,B,L]
            ·exact δd 7 F.1 A S
            ·exact δd 8 F.1 A S.2
            ·linarith only[E,o,G,xa,F,M,S,C,f,B,L]
        ·linarith only[E,P,F,A,C,f,N,Q,B,H]
       ·linarith only[E,G,F,A,C,f,W,Q,B,H]
       ·linarith only[E,G,A,C,f,Q,B,H,L]
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have B:0 <= i:=by clear*-ii ii iv vn eu en;omega
  have C:i+v <= 1:=by clear*-iv ii iv vn eu en;omega
  have M:0 <= k+i:=by clear*-ki ii iv vn eu en;omega
  have E:4*v-3*i <= 2*k-w:=by clear*-so bn ii iv vn eu en;omega
  have F:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=by clear*-lo ii iv vn eu en;omega
  have G:64 <= ((2:ℤ)^l)/\((2:ℤ)^l) <= 64:=by clear*-lh ii iv vn eu en;omega
  have H:8*((2:ℤ)^l) <= g:=by clear*-upp ii iv vn eu en;omega
  have K:v <= e:=by clear*-ve ii iv vn eu en;omega
  have N:g <= r:=by clear*-gr ii iv vn eu en;omega
  have A:5*g <= 4*r\/2*g <= w+r:=by clear*-fd ii iv vn eu en;omega
  by_contra! hn
  have L:1+(2501)*k+(2504)*r+(-4999)*e+(-472)*w+(-2499)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)+(7029)*e <= 0:=by clear*-hn;omega
  obtain A|A:=A
  ·linarith only[L,B,F,G,H,C,K,A,M,E]
  ·linarith only[L,B,F,G,H,C,K,N,A,E]
 ·have K:0 <= i:=by clear*-ii ii iv vn eu en;omega
  have M:i+v <= 1:=by clear*-iv ii iv vn eu en;omega
  have W:e <= 1:=by clear*-eu ii iv vn eu en;omega
  have c:0 <= r:=by clear*-rn ii iv vn eu en;omega
  have E:4*v-3*i <= 2*k-w:=by clear*-so bn ii iv vn eu en;omega
  have F:64 <= ((2:ℤ)^l)/\((2:ℤ)^l) <= 64:=by clear*-lh ii iv vn eu en;omega
  have N:r-e <= 2*((r-e)/2)/\2*((r-e)/2) <= r-e:=by clear*-er ii iv vn eu en;omega
  have G:8*((2:ℤ)^l) <= g:=by clear*-upp ii iv vn eu en;omega
  have A:v <= e:=by clear*-ve ii iv vn eu en;omega
  have B:k <= r-w/\r-w <= k:=by clear*-kn ii iv vn eu en;omega
  have L:g-((2:ℤ)^l*D) <= r+i:=by clear*-lg ii iv vn eu en;omega
  have C:v <= 0\/2 <= r:=by clear*-vr ii iv vn eu en;omega
  have V:g-((2:ℤ)^l*D) <= 64*((g-(2:ℤ)^l*D)/64)/\64*((g-(2:ℤ)^l*D)/64) <= g-((2:ℤ)^l*D):=by clear*-ds gd ii iv vn eu en;omega
  by_contra! hn
  have H:1+(2501)*k+(2504)*r+(-4999)*e+(-472)*w+(-2499)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)+(7029)*e <= 0:=by clear*-hn;omega
  obtain C|C:=C
  ·linarith only[H,K,F,G,A,B,L,C,c,E]
  ·obtain O|O:=lt_or_ge i 1
   ·obtain P|P:=lt_or_ge v 1
    ·linarith only[H,P,K,F,G,A,B,L,C,E]
    ·obtain Q|Q:=lt_or_ge ((r-e)/2) 1
     ·exact δc 3 Q N.1 C W
     ·obtain S|S:=lt_or_ge k 3
      ·exact δg 3 O E B.2 N.2 A Q S P
      ·obtain T|T:=lt_or_ge ((r-e)/2) 2
       ·linarith only[H,S,T,K,F,N,G,M,A,B,L]
       ·obtain U|U:=lt_or_ge ((g-(2:ℤ)^l*D)/64) 1
        ·linarith only[H,T,U,K,F,N,G,M,A,B,V,E]
        ·linarith only[H,U,K,F,G,M,A,B,L,V,E]
   ·linarith only[H,O,F,G,M,A,B,L,C,E]
 ·have M:0 <= i:=by clear*-ii ii iv vn eu en;omega
  have V:i+v <= 1:=by clear*-iv ii iv vn eu en;omega
  have m:0 <= e:=by clear*-en ii iv vn eu en;omega
  have o:e <= 1:=by clear*-eu ii iv vn eu en;omega
  have P:4*v-3*i <= 2*k-w:=by clear*-so bn ii iv vn eu en;omega
  have Q:0 <= a:=by clear*-an ii iv vn eu en;omega
  have G:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=by clear*-lo ii iv vn eu en;omega
  have A:64 <= ((2:ℤ)^l)/\((2:ℤ)^l) <= 64:=by clear*-lh ii iv vn eu en;omega
  have W:r-e <= 2*((r-e)/2)/\2*((r-e)/2) <= r-e:=by clear*-er ii iv vn eu en;omega
  have U:k-r+w <= 64*((k-r+w)/64)/\64*((k-r+w)/64) <= k-r+w:=by clear*-td ii iv vn eu en;omega
  have N:g <= 8*64*(g/512)/\8*64*(g/512) <= g:=by clear*-gd ii iv vn eu en;omega
  have c:8*((2:ℤ)^l) <= g:=by clear*-upp ii iv vn eu en;omega
  have B:v <= e:=by clear*-ve ii iv vn eu en;omega
  have H:w <= 2*g+a-r/\2*g+a-r <= w:=by clear*-wm ii iv vn eu en;omega
  have S:w <= 2*r+i-4*v:=by clear*-wv ii iv vn eu en;omega
  have f:5*w <= 4*g+4*r-2*e+5*i+2:=by clear*-wp ii iv vn eu en;omega
  have K:v <= 0\/a <= 1/\1 <= a:=by clear*-va ii iv vn eu en;omega
  have O:0 <= ((2:ℤ)^l*D)\/k-r+w-64 <= 2*64*((k-r+w-64)/128)/\2*64*((k-r+w-64)/128) <= k-r+w-64:=by clear*-parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have C:1+(2501)*k+(2504)*r+(-4999)*e+(-472)*w+(-2499)*g+(6551)*i+(-9999)*v+(2500)*((2:ℤ)^l*D)+(7029)*e <= 0:=by clear*-hn;omega
  obtain O|O:=O
  ·linarith only[C,M,Q,A,c,B,H,S,O,o,P]
  ·obtain T|T:=lt_or_ge ((k-r+w)/64) 11
   ·obtain E|E:=lt_or_ge ((k-r+w-64)/128) 5
    ·linarith only[C,E,M,Q,G,A,c,V,B,H,O,P]
    ·linarith only[T,E,U,O]
   ·obtain E|E:=lt_or_ge i 1
    ·obtain F|F:=lt_or_ge ((r-e)/2) 171
     ·linarith only[E,F,Q,A,W,c,H,f,o]
     ·obtain K|K:=K
      ·obtain L|L:=lt_or_ge (g/512) 2
       ·linarith only[C,T,F,L,M,G,A,W,U,N,B,f,K]
       ·linarith only[C,L,M,Q,G,A,N,B,H,S,K,P]
      ·obtain L|L:=lt_or_ge (g/512) 2
       ·linarith only[C,T,F,L,M,G,A,W,U,N,B,H,K,m]
       ·linarith only[C,L,M,G,A,N,V,B,H,S,K,P]
    ·obtain F|F:=lt_or_ge (g/512) 2
     ·linarith only[C,T,E,F,G,A,U,N,B,S,f,m]
     ·linarith only[C,E,F,Q,G,A,N,V,B,H,S,P]
def zYM:ueU:=⟨2133,10004,-9999,2132,-9999,10002,-9999,10000,10001⟩
theorem xC4 {j l:ℕ} (lj:l+3 <= j) (hl:l=6):zYM.Good72 1135 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:64∣(2:ℤ)^l:=show (2:ℤ)^6∣2^l from pow_dvd_pow _ (by omega)
 have hh75:2∣(2:ℤ)^l:=dvd_trans (by decide:(2:ℤ)∣64) pd
 have gd:512∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g-> 8*(2:ℤ)^l <= g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(2:ℤ)^l=64:=by rw[hl];decide
 have parity (hn:(2:ℤ)^l*D<0):=(ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [ueU.value,zYM,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false,if_false]
  have N:0 <= i:=by clear*-ii ii iv vn eu en;omega
  have q:0 <= v:=by clear*-vn ii iv vn eu en;omega
  have S:i+v <= 1:=by clear*-iv ii iv vn eu en;omega
  have T:e <= 1:=by clear*-eu ii iv vn eu en;omega
  have K:0 <= r:=by clear*-rn ii iv vn eu en;omega
  have c:0 <= k+i:=by clear*-ki ii iv vn eu en;omega
  have L:4*v-3*i <= 2*k-w:=by clear*-so bn ii iv vn eu en;omega
  have V:8*k-4*w-34-31*i <= cash:=by clear*-floor ii iv vn eu en;omega
  have F:0 <= cash:=by clear*-pos ii iv vn eu en;omega
  have s:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=by clear*-lo ii iv vn eu en;omega
  have M:64 <= ((2:ℤ)^l)/\((2:ℤ)^l) <= 64:=by clear*-lh ii iv vn eu en;omega
  have O:r-e <= 2*((r-e)/2)/\2*((r-e)/2) <= r-e:=by clear*-er ii iv vn eu en;omega
  have A:k-r+w <= -((2:ℤ)^l)\/((2:ℤ)^l) <= k-r+w\/k-r+w <= 0/\0 <= k-r+w:=by clear*-stp ii iv vn eu en;omega
  have C:g <= 0/\0 <= g:=by clear*-g0 ii iv vn eu en;omega
  have W:w <= r+i:=by clear*-wi ii iv vn eu en;omega
  have H:0 <= w∨-w <= k:=by clear*-zero ii iv vn eu en;omega
  have P:v <= 0\/2 <= r/\w <= 0:=by clear*-z3 ii iv vn eu en;omega
  have f:v <= 0\/0 <= w\/1-w <= k:=by clear*-z3 ii iv vn eu en;omega
  have B:i+v <= 0\/e <= 0:=by clear*-nd ii iv vn eu en;omega
  have G:r-k-w <= ((2:ℤ)^l*D)\/k-r+w <= ((2:ℤ)^l*D):=by clear*-zl ii iv vn eu en;omega
  have U:0 <= ((2:ℤ)^l*D)\/k-r+w-64 <= 2*64*((k-r+w-64)/128)/\2*64*((k-r+w-64)/128) <= k-r+w-64:=by clear*-parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have E:1+(2133)*k+(10004)*r+(-9999)*e+(2132)*w+(-9999)*g+(10002)*i+(-9999)*v+(10000)*((2:ℤ)^l*D)+(10001)*0+(1135)*cash <= 0:=by clear*-hn g0;omega
  obtain U|U:=U
  ·obtain H|H:=H
   ·obtain B|B:=B
    ·obtain Q|Q:=lt_or_ge ((r-e)/2) 0
     ·exact δc 2 Q O.1 T K
     ·linarith only[E,Q,N,O,C,W,H,B,U,L,F]
    ·obtain A|A|A:=A
     ·linarith only[E,M,A,C,S,H,B,U,c,L,F]
     ·linarith only[E,M,A,C,S,W,B,U,K,V,F]
     ·linarith only[E,N,A,C,H,B,U,K,L,F]
   ·obtain B|B:=B
    ·obtain Q|Q:=lt_or_ge ((r-e)/2) 0
     ·exact δc 2 Q O.1 T K
     ·linarith only[E,Q,N,O,C,H,B,U,K,L,F]
    ·obtain P|P:=P
     ·linarith only[E,N,C,H,P,B,U,K,L,F]
     ·linarith only[E,N,C,S,H,P,B,U,L,F]
  ·obtain G|G:=G
   ·obtain B|B:=B
    ·obtain Q|Q:=lt_or_ge ((r-e)/2) 0
     ·exact δc 2 Q O.1 T K
     ·obtain A|A|A:=A
      ·linarith only[E,M,A,C,B,G,T,K,c,V,F]
      ·exact δt 4 E V G A M.1 W O.2 T Q C.1 B q
      ·linarith only[E,Q,N,O,A,C,B,G,K,L,F]
    ·obtain A|A|A:=A
     ·linarith only[E,M,A,C,S,B,G,K,c,V,F]
     ·exact δn 20 E V G A M.1 W K C.1 B S q
     ·obtain P|P:=P
      ·linarith only[E,N,A,C,W,P,B,G,K,F]
      ·linarith only[E,N,A,C,S,P,B,G,L,F]
   ·obtain H|H:=H
    ·obtain B|B:=B
     ·obtain m|m:=lt_or_ge ((r-e)/2) 0
      ·exact δc 2 m O.1 T K
      ·obtain A|A|A:=A
       ·obtain o|o:=lt_or_ge ((r-e)/2) 32
        ·exact δj 4 o O.1 A c B q M.1 H T
        ·linarith only[E,o,N,s,M,O,C,H,B,G,L,F]
       ·exact δn 19 E V B W G A F C.1 T K M.1
       ·exact δn 18 E O.2 G A.2 L F H B N C.1 m
     ·obtain A|A|A:=A
      ·obtain x|x:=lt_or_ge ((r-e)/2) 32
       ·exact δj 5 x O.1 A c S q M.1 H B
       ·exact δt 3 E F L c G s M.2 O.2 B x C.1 H
      ·linarith only[E,M,A,C,S,W,B,G,K,V,F]
      ·linarith only[E,A,C,H,B,G,K,c,L,F]
    ·obtain B|B:=B
     ·obtain m|m:=lt_or_ge ((r-e)/2) 0
      ·exact δc 2 m O.1 T K
      ·obtain A|A|A:=A
       ·obtain o|o:=lt_or_ge ((r-e)/2) 32
        ·exact δf 18 o O.1 A H M.1 T
        ·linarith only[E,o,N,s,M,O,C,H,B,G,L,F]
       ·exact δn 19 E V B W G A F C.1 T K M.1
       ·linarith only[E,m,N,O,A,C,H,B,G,L,F]
     ·obtain P|P:=P
      ·linarith only[E,N,C,H,P,B,G,K,L,F]
      ·obtain A|A|A:=A
       ·obtain f|f|f:=f
        ·linarith only[E,N,M,A,C,H,f,B,G,L,F]
        ·linarith only[E,N,M,A,C,H,f,B,G,L,F]
        ·linarith only[E,N,M,A,C,S,f,B,G,L,F]
       ·exact δn 17 E S V F G A P.2 C.1 B M.1 P.1
       ·linarith only[E,N,A,C,S,P,B,G,L,F]
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have S:0 <= i:=by clear*-ii ii iv vn eu en;omega
  have L:0 <= v:=by clear*-vn ii iv vn eu en;omega
  have B:i+v <= 1:=by clear*-iv ii iv vn eu en;omega
  have M:0 <= e:=by clear*-en ii iv vn eu en;omega
  have N:0 <= k+i:=by clear*-ki ii iv vn eu en;omega
  have O:4*v-3*i <= 2*k-w:=by clear*-so bn ii iv vn eu en;omega
  have C:8*k-4*w-34-31*i <= cash:=by clear*-floor ii iv vn eu en;omega
  have E:0 <= cash:=by clear*-pos ii iv vn eu en;omega
  have F:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=by clear*-lo ii iv vn eu en;omega
  have G:64 <= ((2:ℤ)^l)/\((2:ℤ)^l) <= 64:=by clear*-lh ii iv vn eu en;omega
  have H:8*((2:ℤ)^l) <= g:=by clear*-upp ii iv vn eu en;omega
  have P:v <= e:=by clear*-ve ii iv vn eu en;omega
  have Q:g <= r:=by clear*-gr ii iv vn eu en;omega
  have A:5*g <= 4*r\/2*g <= w+r:=by clear*-fd ii iv vn eu en;omega
  by_contra! hn
  have K:1+(2133)*k+(10004)*r+(-9999)*e+(2132)*w+(-9999)*g+(10002)*i+(-9999)*v+(10000)*((2:ℤ)^l*D)+(10001)*e+(1135)*cash <= 0:=by clear*-hn;omega
  obtain A|A:=A
  ·exact δn 21 K M C E N B L A H F G.1
  ·linarith only[K,F,G,H,B,P,Q,A,O,C,E]
 ·have L:0 <= i:=by clear*-ii ii iv vn eu en;omega
  have U:i+v <= 1:=by clear*-iv ii iv vn eu en;omega
  have W:e <= 1:=by clear*-eu ii iv vn eu en;omega
  have c:0 <= r:=by clear*-rn ii iv vn eu en;omega
  have E:4*v-3*i <= 2*k-w:=by clear*-so bn ii iv vn eu en;omega
  have F:0 <= cash:=by clear*-pos ii iv vn eu en;omega
  have G:64 <= ((2:ℤ)^l)/\((2:ℤ)^l) <= 64:=by clear*-lh ii iv vn eu en;omega
  have P:r-e <= 2*((r-e)/2)/\2*((r-e)/2) <= r-e:=by clear*-er ii iv vn eu en;omega
  have H:8*((2:ℤ)^l) <= g:=by clear*-upp ii iv vn eu en;omega
  have B:v <= e:=by clear*-ve ii iv vn eu en;omega
  have C:k <= r-w/\r-w <= k:=by clear*-kn ii iv vn eu en;omega
  have M:g-((2:ℤ)^l*D) <= r+i:=by clear*-lg ii iv vn eu en;omega
  have A:v <= 0\/2 <= r:=by clear*-vr ii iv vn eu en;omega
  have V:g-((2:ℤ)^l*D) <= 64*((g-(2:ℤ)^l*D)/64)/\64*((g-(2:ℤ)^l*D)/64) <= g-((2:ℤ)^l*D):=by clear*-ds gd ii iv vn eu en;omega
  by_contra! hn
  have K:1+(2133)*k+(10004)*r+(-9999)*e+(2132)*w+(-9999)*g+(10002)*i+(-9999)*v+(10000)*((2:ℤ)^l*D)+(10001)*e+(1135)*cash <= 0:=by clear*-hn;omega
  obtain A|A:=A
  ·linarith only[K,L,G,H,B,C,M,A,c,E,F]
  ·obtain Q|Q:=lt_or_ge i 1
   ·obtain N|N:=lt_or_ge v 1
    ·linarith only[K,N,L,G,H,B,C,M,A,E,F]
    ·obtain O|O:=lt_or_ge ((r-e)/2) 1
     ·exact δc 3 O P.1 A W
     ·obtain S|S:=lt_or_ge k 3
      ·exact δg 3 Q E C.2 P.2 B O S N
      ·obtain T|T:=lt_or_ge ((g-(2:ℤ)^l*D)/64) 1
       ·linarith only[K,N,O,S,T,L,G,P,H,B,C,V,F]
       ·linarith only[K,T,L,G,H,U,B,C,M,V,E,F]
   ·linarith only[K,Q,G,H,U,B,C,M,A,E,F]
 ·have L:0 <= i:=by clear*-ii ii iv vn eu en;omega
  have U:0 <= v:=by clear*-vn ii iv vn eu en;omega
  have M:i+v <= 1:=by clear*-iv ii iv vn eu en;omega
  have V:0 <= e:=by clear*-en ii iv vn eu en;omega
  have q:e <= 1:=by clear*-eu ii iv vn eu en;omega
  have N:4*v-3*i <= 2*k-w:=by clear*-so bn ii iv vn eu en;omega
  have W:8*k-4*w-34-31*i <= cash:=by clear*-floor ii iv vn eu en;omega
  have O:0 <= cash:=by clear*-pos ii iv vn eu en;omega
  have F:0 <= a:=by clear*-an ii iv vn eu en;omega
  have G:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=by clear*-lo ii iv vn eu en;omega
  have C:64 <= ((2:ℤ)^l)/\((2:ℤ)^l) <= 64:=by clear*-lh ii iv vn eu en;omega
  have c:r-e <= 2*((r-e)/2)/\2*((r-e)/2) <= r-e:=by clear*-er ii iv vn eu en;omega
  have P:k-r+w <= 64*((k-r+w)/64)/\64*((k-r+w)/64) <= k-r+w:=by clear*-td ii iv vn eu en;omega
  have f:g <= 8*64*(g/512)/\8*64*(g/512) <= g:=by clear*-gd ii iv vn eu en;omega
  have m:8*((2:ℤ)^l) <= g:=by clear*-upp ii iv vn eu en;omega
  have o:v <= e:=by clear*-ve ii iv vn eu en;omega
  have H:w <= 2*g+a-r/\2*g+a-r <= w:=by clear*-wm ii iv vn eu en;omega
  have Q:w <= 2*r+i-4*v:=by clear*-wv ii iv vn eu en;omega
  have S:5*w <= 4*g+4*r-2*e+5*i+2:=by clear*-wp ii iv vn eu en;omega
  have B:0 <= ((2:ℤ)^l*D)\/k-r+w-64 <= 2*64*((k-r+w-64)/128)/\2*64*((k-r+w-64)/128) <= k-r+w-64:=by clear*-parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have E:1+(2133)*k+(10004)*r+(-9999)*e+(2132)*w+(-9999)*g+(10002)*i+(-9999)*v+(10000)*((2:ℤ)^l*D)+(10001)*e+(1135)*cash <= 0:=by clear*-hn;omega
  obtain B|B:=B
  ·linarith only[E,L,F,C,m,o,H,Q,S,B,N,O]
  ·obtain K|K:=lt_or_ge ((k-r+w)/64) 11
   ·obtain A|A:=lt_or_ge ((k-r+w-64)/128) 5
    ·linarith only[E,A,L,F,G,C,m,M,o,H,B,N,O]
    ·linarith only[K,A,P,B]
   ·obtain A|A:=lt_or_ge ((r-e)/2) 171
    ·linarith only[E,K,A,U,F,G,C,c,P,M,H,Q,q,W]
    ·obtain T|T:=lt_or_ge (g/512) 2
     ·linarith only[E,K,A,T,U,G,C,c,P,f,M,S,V,W]
     ·linarith only[E,T,L,F,G,C,f,H,Q,S,V,N,O]
def qcA:ueU:=⟨2135,10011,-9997,2132,-9997,10005,2,9999,10000⟩
theorem xvQ {j l:ℕ} (lj:l+3 <= j) (hl:l=6):qcA.Good72 1136 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:64∣(2:ℤ)^l:=show (2:ℤ)^6∣2^l from pow_dvd_pow _ (by omega)
 have hh75:2∣(2:ℤ)^l:=dvd_trans (by decide:(2:ℤ)∣64) pd
 have gd:512∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g-> 8*(2:ℤ)^l <= g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(2:ℤ)^l=64:=by rw[hl];decide
 have parity (hn:(2:ℤ)^l*D<0):=(ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [ueU.value,qcA,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false,if_false]
  have S:0 <= i:=by clear*-ii ii iv vn eu en;omega
  have C:0 <= v:=by clear*-vn ii iv vn eu en;omega
  have o:i+v <= 1:=by clear*-iv ii iv vn eu en;omega
  have Q:e <= 1:=by clear*-eu ii iv vn eu en;omega
  have H:0 <= r:=by clear*-rn ii iv vn eu en;omega
  have N:0 <= k+i:=by clear*-ki ii iv vn eu en;omega
  have U:8*k-4*w-34-31*i <= cash:=by clear*-floor ii iv vn eu en;omega
  have L:0 <= cash:=by clear*-pos ii iv vn eu en;omega
  have f:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=by clear*-lo ii iv vn eu en;omega
  have O:64 <= ((2:ℤ)^l)/\((2:ℤ)^l) <= 64:=by clear*-lh ii iv vn eu en;omega
  have M:r-e <= 2*((r-e)/2)/\2*((r-e)/2) <= r-e:=by clear*-er ii iv vn eu en;omega
  have A:k-r+w <= -((2:ℤ)^l)\/((2:ℤ)^l) <= k-r+w\/k-r+w <= 0/\0 <= k-r+w:=by clear*-stp ii iv vn eu en;omega
  have E:g <= 0/\0 <= g:=by clear*-g0 ii iv vn eu en;omega
  have T:w <= r+i:=by clear*-wi ii iv vn eu en;omega
  have F:0 <= w∨-w <= k:=by clear*-zero ii iv vn eu en;omega
  have B:i+v <= 0\/e <= 0:=by clear*-nd ii iv vn eu en;omega
  have K:r-k-w <= ((2:ℤ)^l*D)\/k-r+w <= ((2:ℤ)^l*D):=by clear*-zl ii iv vn eu en;omega
  have V:0 <= ((2:ℤ)^l*D)\/k-r+w-64 <= 2*64*((k-r+w-64)/128)/\2*64*((k-r+w-64)/128) <= k-r+w-64:=by clear*-parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have G:1+(2135)*k+(10011)*r+(-9997)*e+(2132)*w+(-9997)*g+(10005)*i+(2)*v+(9999)*((2:ℤ)^l*D)+(10000)*0+(1136)*cash <= 0:=by clear*-hn g0;omega
  obtain V|V:=V
  ·obtain F|F:=F
   ·obtain B|B:=B
    ·obtain P|P:=lt_or_ge ((r-e)/2) 0
     ·exact δc 2 P M.1 Q H
     ·linarith only[G,P,S,C,M,E,F,V,H,N,L]
    ·linarith only[G,C,E,T,F,B,V,H,N,L]
   ·obtain B|B:=B
    ·obtain P|P:=lt_or_ge ((r-e)/2) 0
     ·exact δc 2 P M.1 Q H
     ·linarith only[G,P,S,C,M,E,F,V,H,N,L]
    ·linarith only[G,S,C,E,T,F,B,V,H,L]
  ·obtain K|K:=K
   ·obtain B|B:=B
    ·obtain P|P:=lt_or_ge ((r-e)/2) 0
     ·exact δc 2 P M.1 Q H
     ·obtain A|A|A:=A
      ·linarith only[G,C,O,A,E,K,Q,H,N,U,L]
      ·exact δt 6 G U K A O.1 T M.2 Q P E.1 B C
      ·linarith only[G,P,S,C,M,A,E,T,K,H,L]
    ·obtain A|A|A:=A
     ·linarith only[G,C,O,A,E,B,K,H,N,U,L]
     ·exact δn 24 G U K A O.1 T H E.1 B o C
     ·linarith only[G,S,C,A,E,T,B,K,H,L]
   ·obtain F|F:=F
    ·obtain B|B:=B
     ·obtain W|W:=lt_or_ge ((r-e)/2) 0
      ·exact δc 2 W M.1 Q H
      ·obtain A|A|A:=A
       ·obtain c|c:=lt_or_ge ((r-e)/2) 32
        ·exact δj 4 c M.1 A N B C O.1 F Q
        ·linarith only[G,c,S,C,f,O,M,E,F,K,N,L]
       ·exact δn 23 G U C T K A L E.1 Q H O.1
       ·exact δn 22 G C L M.2 K A.2 F N S E.1 W
     ·obtain A|A|A:=A
      ·obtain m|m:=lt_or_ge ((r-e)/2) 32
       ·exact δj 5 m M.1 A N o C O.1 F B
       ·exact δt 5 G C L N K f O.2 M.2 m B E.1 F
      ·linarith only[G,C,O,A,E,T,B,K,H,U,L]
      ·linarith only[G,C,A,E,F,B,K,H,N,L]
    ·obtain B|B:=B
     ·obtain W|W:=lt_or_ge ((r-e)/2) 0
      ·exact δc 2 W M.1 Q H
      ·obtain A|A|A:=A
       ·obtain c|c:=lt_or_ge ((r-e)/2) 32
        ·exact δf 18 c M.1 A F O.1 Q
        ·linarith only[G,c,S,C,f,O,M,E,F,K,N,L]
       ·exact δn 23 G U C T K A L E.1 Q H O.1
       ·linarith only[G,W,S,C,M,A,E,F,K,N,L]
     ·linarith only[G,S,C,E,T,F,B,K,H,L]
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have L:0 <= i:=by clear*-ii ii iv vn eu en;omega
  have B:0 <= v:=by clear*-vn ii iv vn eu en;omega
  have M:i+v <= 1:=by clear*-iv ii iv vn eu en;omega
  have C:0 <= e:=by clear*-en ii iv vn eu en;omega
  have N:0 <= k+i:=by clear*-ki ii iv vn eu en;omega
  have O:4*v-3*i <= 2*k-w:=by clear*-so bn ii iv vn eu en;omega
  have P:8*k-4*w-34-31*i <= cash:=by clear*-floor ii iv vn eu en;omega
  have E:0 <= cash:=by clear*-pos ii iv vn eu en;omega
  have F:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=by clear*-lo ii iv vn eu en;omega
  have G:64 <= ((2:ℤ)^l)/\((2:ℤ)^l) <= 64:=by clear*-lh ii iv vn eu en;omega
  have H:8*((2:ℤ)^l) <= g:=by clear*-upp ii iv vn eu en;omega
  have Q:g <= r:=by clear*-gr ii iv vn eu en;omega
  have A:5*g <= 4*r\/2*g <= w+r:=by clear*-fd ii iv vn eu en;omega
  by_contra! hn
  have K:1+(2135)*k+(10011)*r+(-9997)*e+(2132)*w+(-9997)*g+(10005)*i+(2)*v+(9999)*((2:ℤ)^l*D)+(10000)*e+(1136)*cash <= 0:=by clear*-hn;omega
  obtain A|A:=A
  ·exact δn 26 K C P E A H N M B F G.1
  ·exact δn 25 K C O E A Q H L B F G.1
 ·have A:0 <= i:=by clear*-ii ii iv vn eu en;omega
  have B:0 <= v:=by clear*-vn ii iv vn eu en;omega
  have C:0 <= e:=by clear*-en ii iv vn eu en;omega
  have E:0 <= r:=by clear*-rn ii iv vn eu en;omega
  have F:0 <= k+i:=by clear*-ki ii iv vn eu en;omega
  have G:0 <= cash:=by clear*-pos ii iv vn eu en;omega
  have H:64 <= ((2:ℤ)^l)/\((2:ℤ)^l) <= 64:=by clear*-lh ii iv vn eu en;omega
  have K:8*((2:ℤ)^l) <= g:=by clear*-upp ii iv vn eu en;omega
  have L:k <= r-w/\r-w <= k:=by clear*-kn ii iv vn eu en;omega
  have M:g-((2:ℤ)^l*D) <= r+i:=by clear*-lg ii iv vn eu en;omega
  by_contra! hn
  have N:1+(2135)*k+(10011)*r+(-9997)*e+(2132)*w+(-9997)*g+(10005)*i+(2)*v+(9999)*((2:ℤ)^l*D)+(10000)*e+(1136)*cash <= 0:=by clear*-hn;omega
  linarith only[N,A,B,H,K,L,M,C,E,F,G]
 ·have H:0 <= i:=by clear*-ii ii iv vn eu en;omega
  have C:0 <= v:=by clear*-vn ii iv vn eu en;omega
  have V:i+v <= 1:=by clear*-iv ii iv vn eu en;omega
  have E:0 <= e:=by clear*-en ii iv vn eu en;omega
  have K:4*v-3*i <= 2*k-w:=by clear*-so bn ii iv vn eu en;omega
  have W:8*k-4*w-34-31*i <= cash:=by clear*-floor ii iv vn eu en;omega
  have L:0 <= cash:=by clear*-pos ii iv vn eu en;omega
  have M:0 <= a:=by clear*-an ii iv vn eu en;omega
  have N:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=by clear*-lo ii iv vn eu en;omega
  have F:64 <= ((2:ℤ)^l)/\((2:ℤ)^l) <= 64:=by clear*-lh ii iv vn eu en;omega
  have S:k-r+w <= 64*((k-r+w)/64)/\64*((k-r+w)/64) <= k-r+w:=by clear*-td ii iv vn eu en;omega
  have T:g <= 8*64*(g/512)/\8*64*(g/512) <= g:=by clear*-gd ii iv vn eu en;omega
  have U:8*((2:ℤ)^l) <= g:=by clear*-upp ii iv vn eu en;omega
  have O:w <= 2*g+a-r/\2*g+a-r <= w:=by clear*-wm ii iv vn eu en;omega
  have c:w <= 2*r+i-4*v:=by clear*-wv ii iv vn eu en;omega
  have P:5*w <= 4*g+4*r-2*e+5*i+2:=by clear*-wp ii iv vn eu en;omega
  have B:0 <= ((2:ℤ)^l*D)\/k-r+w-64 <= 2*64*((k-r+w-64)/128)/\2*64*((k-r+w-64)/128) <= k-r+w-64:=by clear*-parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have G:1+(2135)*k+(10011)*r+(-9997)*e+(2132)*w+(-9997)*g+(10005)*i+(2)*v+(9999)*((2:ℤ)^l*D)+(10000)*e+(1136)*cash <= 0:=by clear*-hn;omega
  obtain B|B:=B
  ·linarith only[G,H,C,M,F,U,O,P,B,E,K,L]
  ·obtain Q|Q:=lt_or_ge ((k-r+w)/64) 11
   ·obtain A|A:=lt_or_ge ((k-r+w-64)/128) 5
    ·linarith only[G,A,H,C,M,N,F,U,O,B,E,K,L]
    ·linarith only[Q,A,S,B]
   ·obtain A|A:=lt_or_ge (g/512) 2
    ·linarith only[G,Q,A,C,N,F,S,T,V,c,P,E,W]
    ·linarith only[G,A,H,C,M,N,F,T,O,P,E,K,L]
def zZc:ueU:=⟨955,4483,-4574,952,-4469,10005,-6748,4471,10000⟩
theorem xL8 {j l:ℕ} (lj:l+3 <= j) (hl:l=4):zZc.Good72 909 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:16∣(2:ℤ)^l:=show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)
 have hh75:2∣(2:ℤ)^l:=dvd_trans (by decide:(2:ℤ)∣16) pd
 have gd:128∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g-> 8*(2:ℤ)^l <= g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(2:ℤ)^l=16:=by rw[hl];decide
 have parity (hn:(2:ℤ)^l*D<0):=(ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [ueU.value,zZc,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false,if_false]
  have H:0 <= i:=by clear*-ii ii iv vn eu en;omega
  have q:0 <= v:=by clear*-vn ii iv vn eu en;omega
  have W:i+v <= 1:=by clear*-iv ii iv vn eu en;omega
  have P:e <= 1:=by clear*-eu ii iv vn eu en;omega
  have Q:0 <= r:=by clear*-rn ii iv vn eu en;omega
  have m:0 <= k+i:=by clear*-ki ii iv vn eu en;omega
  have K:4*v-3*i <= 2*k-w:=by clear*-so bn ii iv vn eu en;omega
  have V:8*k-4*w-34-31*i <= cash:=by clear*-floor ii iv vn eu en;omega
  have F:0 <= cash:=by clear*-pos ii iv vn eu en;omega
  have s:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=by clear*-lo ii iv vn eu en;omega
  have M:16 <= ((2:ℤ)^l)/\((2:ℤ)^l) <= 16:=by clear*-lh ii iv vn eu en;omega
  have O:r-e <= 2*((r-e)/2)/\2*((r-e)/2) <= r-e:=by clear*-er ii iv vn eu en;omega
  have A:k-r+w <= -((2:ℤ)^l)\/((2:ℤ)^l) <= k-r+w\/k-r+w <= 0/\0 <= k-r+w:=by clear*-stp ii iv vn eu en;omega
  have C:g <= 0/\0 <= g:=by clear*-g0 ii iv vn eu en;omega
  have U:w <= r+i:=by clear*-wi ii iv vn eu en;omega
  have N:0 <= w∨-w <= k:=by clear*-zero ii iv vn eu en;omega
  have S:v <= 0\/2 <= r/\w <= 0:=by clear*-z3 ii iv vn eu en;omega
  have c:v <= 0\/0 <= w\/1-w <= k:=by clear*-z3 ii iv vn eu en;omega
  have B:i+v <= 0\/e <= 0:=by clear*-nd ii iv vn eu en;omega
  have G:r-k-w <= ((2:ℤ)^l*D)\/k-r+w <= ((2:ℤ)^l*D):=by clear*-zl ii iv vn eu en;omega
  have L:0 <= ((2:ℤ)^l*D)\/k-r+w-16 <= 2*16*((k-r+w-16)/32)/\2*16*((k-r+w-16)/32) <= k-r+w-16:=by clear*-parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have E:1+(955)*k+(4483)*r+(-4574)*e+(952)*w+(-4469)*g+(10005)*i+(-6748)*v+(4471)*((2:ℤ)^l*D)+(10000)*0+(909)*cash <= 0:=by clear*-hn g0;omega
  obtain N|N:=N
  ·obtain L|L:=L
   ·obtain B|B:=B
    ·obtain T|T:=lt_or_ge ((r-e)/2) 0
     ·exact δc 2 T O.1 P Q
     ·obtain A|A|A:=A
      ·exact δn 7 E F K A m H M.1 C.1 N L P
      ·linarith only[E,M,A,C,U,B,L,P,Q,V,F]
      ·exact δn 12 E O.2 A.2 K F N C.1 B L T H
    ·obtain A|A|A:=A
     ·exact δn 8 E F K A m H M.1 C.1 N B L
     ·linarith only[E,M,A,C,W,U,B,L,Q,V,F]
     ·linarith only[E,H,A,C,N,B,L,Q,K,F]
   ·obtain G|G:=G
    ·obtain B|B:=B
     ·obtain f|f:=lt_or_ge ((r-e)/2) 0
      ·exact δc 2 f O.1 P Q
      ·obtain A|A|A:=A
       ·exact δn 10 E F K G A m H C.1 N P M.1
       ·exact δt 2 E V G A U O.2 f M.1 P C.1 B q
       ·exact δn 13 E O.2 G A.1 K F N C.1 B f H
     ·obtain A|A|A:=A
      ·exact δn 9 E F K G A m H C.1 N B M.1
      ·exact δn 15 E V G A U Q M.1 C.1 B W q
      ·linarith only[E,H,A,C,U,N,B,G,K,F]
    ·obtain B|B:=B
     ·obtain f|f:=lt_or_ge ((r-e)/2) 0
      ·exact δc 2 f O.1 P Q
      ·obtain A|A|A:=A
       ·obtain o|o:=lt_or_ge ((r-e)/2) 8
        ·exact δj 2 o O.1 A m B q M.1 N P
        ·exact δt 1 E O.2 P K F N s M.2 C.1 B o H
       ·exact δn 14 E V G A U B F C.1 P Q M.1
       ·exact δn 11 E O.2 G A.2 K F N C.1 B f H
     ·linarith only[E,H,C,U,N,B,G,m,K,F]
  ·obtain G|G:=G
   ·obtain B|B:=B
    ·obtain T|T:=lt_or_ge ((r-e)/2) 0
     ·exact δc 2 T O.1 P Q
     ·obtain L|L:=L
      ·linarith only[E,T,H,O,C,B,G,L,Q,K,F]
      ·obtain A|A|A:=A
       ·linarith only[E,M,A,C,N,B,G,P,K,V,F]
       ·exact δt 2 E V G A U O.2 T M.1 P C.1 B q
       ·linarith only[E,T,H,O,A,C,B,G,Q,K,F]
    ·obtain L|L:=L
     ·obtain S|S:=S
      ·linarith only[E,H,C,S,B,G,L,Q,K,F]
      ·linarith only[E,H,C,W,S,B,G,L,K,F]
     ·obtain A|A|A:=A
      ·linarith only[E,M,A,C,W,N,B,G,K,V,F]
      ·exact δn 15 E V G A U Q M.1 C.1 B W q
      ·obtain S|S:=S
       ·linarith only[E,H,A,C,U,S,B,G,Q,F]
       ·linarith only[E,H,A,C,W,S,B,G,K,F]
   ·obtain B|B:=B
    ·obtain T|T:=lt_or_ge ((r-e)/2) 0
     ·exact δc 2 T O.1 P Q
     ·obtain L|L:=L
      ·obtain A|A|A:=A
       ·linarith only[E,H,M,A,C,N,B,L,P,K,F]
       ·exact δn 14 E V G A U B F C.1 P Q M.1
       ·linarith only[E,T,H,O,A,C,N,B,L,K,F]
      ·obtain A|A|A:=A
       ·obtain o|o:=lt_or_ge ((r-e)/2) 8
        ·exact δf 14 o O.1 A N M.1 P
        ·linarith only[E,o,H,s,M,O,C,N,B,P,K,F]
       ·exact δn 14 E V G A U B F C.1 P Q M.1
       ·linarith only[E,T,H,O,A,C,N,B,G,K,F]
    ·obtain S|S:=S
     ·linarith only[E,H,C,N,S,B,G,Q,K,F]
     ·obtain L|L:=L
      ·linarith only[E,H,C,W,N,S,B,L,K,F]
      ·obtain A|A|A:=A
       ·obtain c|c|c:=c
        ·linarith only[E,H,M,A,C,N,c,B,G,K,F]
        ·linarith only[E,H,M,A,C,c,B,G,m,K,F]
        ·obtain y|y:=lt_or_ge v 1
         ·linarith only[E,y,H,M,A,C,S,c,B,G,F]
         ·obtain x|x:=lt_or_ge ((r-e)/2) 9
          ·exact δf 15 x O.1 A c M.1 B
          ·linarith only[E,x,H,s,M,O,C,W,c,B,K,F]
       ·exact δn 6 E W V F C.1 G A S.2 B M.1 S.1
       ·linarith only[E,H,A,C,W,S,B,G,K,F]
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have L:0 <= i:=by clear*-ii ii iv vn eu en;omega
  have M:i+v <= 1:=by clear*-iv ii iv vn eu en;omega
  have N:0 <= e:=by clear*-en ii iv vn eu en;omega
  have O:0 <= k+i:=by clear*-ki ii iv vn eu en;omega
  have B:4*v-3*i <= 2*k-w:=by clear*-so bn ii iv vn eu en;omega
  have P:8*k-4*w-34-31*i <= cash:=by clear*-floor ii iv vn eu en;omega
  have C:0 <= cash:=by clear*-pos ii iv vn eu en;omega
  have E:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=by clear*-lo ii iv vn eu en;omega
  have F:16 <= ((2:ℤ)^l)/\((2:ℤ)^l) <= 16:=by clear*-lh ii iv vn eu en;omega
  have G:8*((2:ℤ)^l) <= g:=by clear*-upp ii iv vn eu en;omega
  have H:v <= e:=by clear*-ve ii iv vn eu en;omega
  have Q:g <= r:=by clear*-gr ii iv vn eu en;omega
  have A:5*g <= 4*r\/2*g <= w+r:=by clear*-fd ii iv vn eu en;omega
  by_contra! hn
  have K:1+(955)*k+(4483)*r+(-4574)*e+(952)*w+(-4469)*g+(10005)*i+(-6748)*v+(4471)*((2:ℤ)^l*D)+(10000)*e+(909)*cash <= 0:=by clear*-hn;omega
  obtain A|A:=A
  ·linarith only[K,E,F,G,M,H,A,O,B,P,C]
  ·exact δn 16 K B H N C A Q G E F.1 L
 ·have B:0 <= i:=by clear*-ii ii iv vn eu en;omega
  have N:e <= 1:=by clear*-eu ii iv vn eu en;omega
  have O:0 <= r:=by clear*-rn ii iv vn eu en;omega
  have C:4*v-3*i <= 2*k-w:=by clear*-so bn ii iv vn eu en;omega
  have E:0 <= cash:=by clear*-pos ii iv vn eu en;omega
  have F:16 <= ((2:ℤ)^l)/\((2:ℤ)^l) <= 16:=by clear*-lh ii iv vn eu en;omega
  have G:8*((2:ℤ)^l) <= g:=by clear*-upp ii iv vn eu en;omega
  have H:v <= e:=by clear*-ve ii iv vn eu en;omega
  have K:k <= r-w/\r-w <= k:=by clear*-kn ii iv vn eu en;omega
  have L:g-((2:ℤ)^l*D) <= r+i:=by clear*-lg ii iv vn eu en;omega
  have A:v <= 0\/2 <= r:=by clear*-vr ii iv vn eu en;omega
  by_contra! hn
  have M:1+(955)*k+(4483)*r+(-4574)*e+(952)*w+(-4469)*g+(10005)*i+(-6748)*v+(4471)*((2:ℤ)^l*D)+(10000)*e+(909)*cash <= 0:=by clear*-hn;omega
  obtain A|A:=A
  ·linarith only[M,B,F,G,H,K,L,A,O,C,E]
  ·linarith only[M,B,F,G,H,K,L,A,N,C,E]
 ·have c:0 <= i:=by clear*-ii ii iv vn eu en;omega
  have o:0 <= v:=by clear*-vn ii iv vn eu en;omega
  have A:0 <= e:=by clear*-en ii iv vn eu en;omega
  have x:e <= 1:=by clear*-eu ii iv vn eu en;omega
  have S:4*v-3*i <= 2*k-w:=by clear*-so bn ii iv vn eu en;omega
  have s:8*k-4*w-34-31*i <= cash:=by clear*-floor ii iv vn eu en;omega
  have G:0 <= cash:=by clear*-pos ii iv vn eu en;omega
  have H:0 <= a:=by clear*-an ii iv vn eu en;omega
  have F:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=by clear*-lo ii iv vn eu en;omega
  have B:16 <= ((2:ℤ)^l)/\((2:ℤ)^l) <= 16:=by clear*-lh ii iv vn eu en;omega
  have f:r-e <= 2*((r-e)/2)/\2*((r-e)/2) <= r-e:=by clear*-er ii iv vn eu en;omega
  have K:k-r+w <= 16*((k-r+w)/16)/\16*((k-r+w)/16) <= k-r+w:=by clear*-td ii iv vn eu en;omega
  have L:g <= 8*16*(g/128)/\8*16*(g/128) <= g:=by clear*-gd ii iv vn eu en;omega
  have m:8*((2:ℤ)^l) <= g:=by clear*-upp ii iv vn eu en;omega
  have M:v <= e:=by clear*-ve ii iv vn eu en;omega
  have N:w <= 2*g+a-r/\2*g+a-r <= w:=by clear*-wm ii iv vn eu en;omega
  have W:w <= 2*r+i-4*v:=by clear*-wv ii iv vn eu en;omega
  have q:5*w <= 4*g+4*r-2*e+5*i+2:=by clear*-wp ii iv vn eu en;omega
  have U:0 <= ((2:ℤ)^l*D)\/k-r+w-16 <= 2*16*((k-r+w-16)/32)/\2*16*((k-r+w-16)/32) <= k-r+w-16:=by clear*-parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have C:1+(955)*k+(4483)*r+(-4574)*e+(952)*w+(-4469)*g+(10005)*i+(-6748)*v+(4471)*((2:ℤ)^l*D)+(10000)*e+(909)*cash <= 0:=by clear*-hn;omega
  obtain U|U:=U
  ·linarith only[C,c,H,B,m,M,N,W,U,A,S,G]
  ·obtain V|V:=lt_or_ge ((k-r+w)/16) 11
   ·obtain O|O:=lt_or_ge i 1
    ·obtain E|E:=lt_or_ge ((k-r+w-16)/32) 5
     ·linarith only[C,E,c,H,F,B,m,M,N,U,A,S,G]
     ·linarith only[V,E,K,U]
    ·linarith only[C,V,O,H,F,B,K,m,M,N,A,S,G]
   ·obtain O|O:=lt_or_ge ((r-e)/2) 43
    ·linarith only[C,V,O,o,H,F,B,f,K,m,N,W,x,G]
    ·obtain E|E:=lt_or_ge i 1
     ·obtain P|P:=lt_or_ge k 91
      ·obtain Q|Q:=lt_or_ge (g/128) 2
       ·linarith only[V,O,E,P,Q,f,K,L,q,A]
       ·linarith only[C,E,P,Q,o,H,F,B,L,N,A,S,G]
      ·obtain Q|Q:=lt_or_ge ((k-r+w)/16) 12
       ·obtain T|T:=lt_or_ge (g/128) 2
        ·linarith only[C,O,E,P,Q,T,F,B,f,K,L,M,A,s]
        ·linarith only[C,Q,T,c,H,F,B,K,L,M,N,A,S,G]
       ·obtain T|T:=lt_or_ge (g/128) 2
        ·linarith only[C,E,Q,T,o,F,B,K,L,W,q,A,s]
        ·linarith only[C,T,c,H,F,B,L,M,N,W,A,S,G]
     ·obtain P|P:=lt_or_ge (g/128) 2
      ·linarith only[C,V,O,E,P,F,B,f,K,L,M,q,A,G]
      ·linarith only[C,E,P,H,F,B,L,M,N,W,A,S,G]
def qbj:ueU:=⟨35516,160525,2700,35513,-160510,1000005,-176028,160513,0⟩
theorem xJp {j l:ℕ} (lj:l+3 <= j) (hl:l=3):qbj.Good72 33334 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:8∣(2:ℤ)^l:=show (2:ℤ)^3∣2^l from pow_dvd_pow _ (by omega)
 have hh75:2∣(2:ℤ)^l:=dvd_trans (by decide:(2:ℤ)∣8) pd
 have gd:64∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g-> 8*(2:ℤ)^l <= g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(2:ℤ)^l=8:=by rw[hl];decide
 have parity (hn:(2:ℤ)^l*D<0):=(ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [ueU.value,qbj,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false,if_false]
  have H:0 <= i:=by clear*-ii ii iv vn eu en;omega
  have Q:i+v <= 1:=by clear*-iv ii iv vn eu en;omega
  have E:0 <= e:=by clear*-en ii iv vn eu en;omega
  have P:0 <= r:=by clear*-rn ii iv vn eu en;omega
  have W:0 <= k+i:=by clear*-ki ii iv vn eu en;omega
  have L:4*v-3*i <= 2*k-w:=by clear*-so bn ii iv vn eu en;omega
  have S:8*k-4*w-34-31*i <= cash:=by clear*-floor ii iv vn eu en;omega
  have K:0 <= cash:=by clear*-pos ii iv vn eu en;omega
  have c:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=by clear*-lo ii iv vn eu en;omega
  have N:8 <= ((2:ℤ)^l)/\((2:ℤ)^l) <= 8:=by clear*-lh ii iv vn eu en;omega
  have A:k-r+w <= -((2:ℤ)^l)\/((2:ℤ)^l) <= k-r+w\/k-r+w <= 0/\0 <= k-r+w:=by clear*-stp ii iv vn eu en;omega
  have F:g <= 0/\0 <= g:=by clear*-g0 ii iv vn eu en;omega
  have V:w <= r+i:=by clear*-wi ii iv vn eu en;omega
  have O:0 <= w∨-w <= k:=by clear*-zero ii iv vn eu en;omega
  have B:v <= 0\/2 <= r/\w <= 0:=by clear*-z3 ii iv vn eu en;omega
  have T:v <= 0\/0 <= w\/1-w <= k:=by clear*-z3 ii iv vn eu en;omega
  have C:r-k-w <= ((2:ℤ)^l*D)\/k-r+w <= ((2:ℤ)^l*D):=by clear*-zl ii iv vn eu en;omega
  have M:0 <= ((2:ℤ)^l*D)\/k-r+w-8 <= 2*8*((k-r+w-8)/16)/\2*8*((k-r+w-8)/16) <= k-r+w-8:=by clear*-parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have G:1+(35516)*k+(160525)*r+(2700)*e+(35513)*w+(-160510)*g+(1000005)*i+(-176028)*v+(160513)*((2:ℤ)^l*D)+(33334)*cash <= 0:=by clear*-hn g0;omega
  obtain O|O:=O
  ·obtain M|M:=M
   ·obtain A|A|A:=A
    ·exact δr 14 G E L K A W N.1 F.1 O M H
    ·linarith only[G,N,A,F,Q,V,E,M,P,S,K]
    ·linarith only[G,H,A,F,O,E,M,P,L,K]
   ·obtain C|C:=C
    ·obtain A|A|A:=A
     ·exact δr 15 G E L K C A W F.1 O N.1 H
     ·obtain B|B:=B
      ·obtain U|U:=lt_or_ge i 1
       ·exact δr 18 G E S C A V P N.1 F.1 B U
       ·exact δr 19 G V C E K c N.2 F.1 B P U
      ·exact δr 16 G E S Q H C A N.1 F.1 B.1 B.2
     ·linarith only[G,H,A,F,O,C,E,P,L,K]
    ·linarith only[G,H,F,V,O,C,E,W,L,K]
  ·obtain C|C:=C
   ·obtain M|M:=M
    ·obtain B|B:=B
     ·linarith only[G,H,F,B,C,E,M,P,L,K]
     ·linarith only[G,H,F,Q,B,C,E,M,L,K]
    ·obtain A|A|A:=A
     ·linarith only[G,H,N,A,F,O,C,E,L,S,K]
     ·obtain B|B:=B
      ·obtain U|U:=lt_or_ge i 1
       ·exact δr 18 G E S C A V P N.1 F.1 B U
       ·exact δr 19 G V C E K c N.2 F.1 B P U
      ·exact δr 16 G E S Q H C A N.1 F.1 B.1 B.2
     ·obtain B|B:=B
      ·linarith only[G,H,A,F,B,C,E,P,L,K]
      ·linarith only[G,H,A,F,Q,B,C,E,L,K]
   ·obtain B|B:=B
    ·linarith only[G,H,F,O,B,C,E,P,L,K]
    ·obtain M|M:=M
     ·linarith only[G,H,F,Q,O,B,E,M,L,K]
     ·obtain A|A|A:=A
      ·obtain T|T|T:=T
       ·linarith only[G,H,N,A,F,O,T,C,E,L,K]
       ·linarith only[G,H,N,A,F,O,T,C,E,L,K]
       ·linarith only[G,H,N,A,F,Q,T,C,E,L,K]
      ·exact δr 17 G E S Q H F.1 C A N.1 B.1 B.2
      ·linarith only[G,H,A,F,Q,B,C,E,L,K]
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have B:0 <= i:=by clear*-ii ii iv vn eu en;omega
  have C:i+v <= 1:=by clear*-iv ii iv vn eu en;omega
  have M:0 <= k+i:=by clear*-ki ii iv vn eu en;omega
  have N:4*v-3*i <= 2*k-w:=by clear*-so bn ii iv vn eu en;omega
  have O:8*k-4*w-34-31*i <= cash:=by clear*-floor ii iv vn eu en;omega
  have E:0 <= cash:=by clear*-pos ii iv vn eu en;omega
  have F:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=by clear*-lo ii iv vn eu en;omega
  have G:8 <= ((2:ℤ)^l)/\((2:ℤ)^l) <= 8:=by clear*-lh ii iv vn eu en;omega
  have H:8*((2:ℤ)^l) <= g:=by clear*-upp ii iv vn eu en;omega
  have K:v <= e:=by clear*-ve ii iv vn eu en;omega
  have P:g <= r:=by clear*-gr ii iv vn eu en;omega
  have A:5*g <= 4*r\/2*g <= w+r:=by clear*-fd ii iv vn eu en;omega
  by_contra! hn
  have L:1+(35516)*k+(160525)*r+(2700)*e+(35513)*w+(-160510)*g+(1000005)*i+(-176028)*v+(160513)*((2:ℤ)^l*D)+(33334)*cash <= 0:=by clear*-hn;omega
  obtain A|A:=A
  ·exact δr 21 L K O E A H M F G.1 C B
  ·exact δr 20 L K N A P H E C F G.1 B
 ·have E:0 <= i:=by clear*-ii ii iv vn eu en;omega
  have T:i+v <= 1:=by clear*-iv ii iv vn eu en;omega
  have V:e <= 1:=by clear*-eu ii iv vn eu en;omega
  have W:0 <= r:=by clear*-rn ii iv vn eu en;omega
  have F:4*v-3*i <= 2*k-w:=by clear*-so bn ii iv vn eu en;omega
  have G:0 <= cash:=by clear*-pos ii iv vn eu en;omega
  have H:8 <= ((2:ℤ)^l)/\((2:ℤ)^l) <= 8:=by clear*-lh ii iv vn eu en;omega
  have O:r-e <= 2*((r-e)/2)/\2*((r-e)/2) <= r-e:=by clear*-er ii iv vn eu en;omega
  have K:8*((2:ℤ)^l) <= g:=by clear*-upp ii iv vn eu en;omega
  have B:v <= e:=by clear*-ve ii iv vn eu en;omega
  have C:k <= r-w/\r-w <= k:=by clear*-kn ii iv vn eu en;omega
  have P:g-((2:ℤ)^l*D) <= r+i:=by clear*-lg ii iv vn eu en;omega
  have A:v <= 0\/2 <= r:=by clear*-vr ii iv vn eu en;omega
  have U:g-((2:ℤ)^l*D) <= 8*((g-(2:ℤ)^l*D)/8)/\8*((g-(2:ℤ)^l*D)/8) <= g-((2:ℤ)^l*D):=by clear*-ds gd ii iv vn eu en;omega
  by_contra! hn
  have L:1+(35516)*k+(160525)*r+(2700)*e+(35513)*w+(-160510)*g+(1000005)*i+(-176028)*v+(160513)*((2:ℤ)^l*D)+(33334)*cash <= 0:=by clear*-hn;omega
  obtain A|A:=A
  ·linarith only[L,E,H,K,B,C,P,A,W,F,G]
  ·obtain M|M:=lt_or_ge v 1
   ·linarith only[L,M,E,H,K,B,C,P,A,F,G]
   ·obtain N|N:=lt_or_ge ((r-e)/2) 1
    ·exact δc 3 N O.1 A V
    ·obtain Q|Q:=lt_or_ge k 3
     ·linarith only[M,N,Q,O,T,B,C,F]
     ·obtain S|S:=lt_or_ge ((g-(2:ℤ)^l*D)/8) 1
      ·linarith only[L,M,N,Q,S,E,H,O,K,B,C,U,G]
      ·linarith only[L,S,E,H,K,T,B,C,P,U,F,G]
 ·have N:0 <= i:=by clear*-ii ii iv vn eu en;omega
  have s:0 <= v:=by clear*-vn ii iv vn eu en;omega
  have y:i+v <= 1:=by clear*-iv ii iv vn eu en;omega
  have U:0 <= e:=by clear*-en ii iv vn eu en;omega
  have m:e <= 1:=by clear*-eu ii iv vn eu en;omega
  have V:4*v-3*i <= 2*k-w:=by clear*-so bn ii iv vn eu en;omega
  have C:0 <= cash:=by clear*-pos ii iv vn eu en;omega
  have E:0 <= a:=by clear*-an ii iv vn eu en;omega
  have K:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=by clear*-lo ii iv vn eu en;omega
  have A:8 <= ((2:ℤ)^l)/\((2:ℤ)^l) <= 8:=by clear*-lh ii iv vn eu en;omega
  have L:r-e <= 2*((r-e)/2)/\2*((r-e)/2) <= r-e:=by clear*-er ii iv vn eu en;omega
  have W:k-r+w <= 8*((k-r+w)/8)/\8*((k-r+w)/8) <= k-r+w:=by clear*-td ii iv vn eu en;omega
  have c:g <= 8*8*(g/64)/\8*8*(g/64) <= g:=by clear*-gd ii iv vn eu en;omega
  have M:8*((2:ℤ)^l) <= g:=by clear*-upp ii iv vn eu en;omega
  have x:v <= e:=by clear*-ve ii iv vn eu en;omega
  have B:w <= 2*g+a-r/\2*g+a-r <= w:=by clear*-wm ii iv vn eu en;omega
  have O:w <= 2*r+i-4*v:=by clear*-wv ii iv vn eu en;omega
  have F:5*w <= 4*g+4*r-2*e+5*i+2:=by clear*-wp ii iv vn eu en;omega
  have P:v <= 0\/a <= 1/\1 <= a:=by clear*-va ii iv vn eu en;omega
  have f:0 <= ((2:ℤ)^l*D)\/k-r+w-8 <= 2*8*((k-r+w-8)/16)/\2*8*((k-r+w-8)/16) <= k-r+w-8:=by clear*-parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have G:1+(35516)*k+(160525)*r+(2700)*e+(35513)*w+(-160510)*g+(1000005)*i+(-176028)*v+(160513)*((2:ℤ)^l*D)+(33334)*cash <= 0:=by clear*-hn;omega
  obtain f|f:=f
  ·linarith only[G,N,E,A,M,B,O,F,f,U,V,C]
  ·obtain Q|Q:=lt_or_ge i 1
   ·obtain S|S:=lt_or_ge ((k-r+w)/8) 11
    ·linarith only[G,S,N,E,K,A,W,M,y,x,B,V,C]
    ·obtain T|T:=lt_or_ge ((r-e)/2) 22
     ·obtain H|H:=lt_or_ge e 1
      ·exact δl 28 Q O B.2 E L.1 H M T s A.1
      ·obtain o|o:=lt_or_ge ((r-e)/2) 21
       ·exact δi 28 Q F B.2 E M L.1 m o A.1
       ·obtain P|P:=P
        ·obtain q|q:=lt_or_ge (g/64) 2
         ·linarith only[G,S,H,o,q,N,K,A,L,W,c,F,P,C]
         ·linarith only[Q,T,q,E,L,c,B,F,m]
        ·linarith only[G,S,T,K,A,L,W,M,B,O,F,P,m,C]
     ·obtain H|H:=lt_or_ge (g/64) 2
      ·linarith only[G,S,T,H,N,K,A,L,W,c,x,F,U,C]
      ·linarith only[G,H,N,E,K,A,c,B,O,F,U,V,C]
   ·linarith only[G,Q,s,E,K,A,M,B,O,U,V,C]
set_option maxHeartbeats 14000000
def qby:ueU:=⟨3404,4412,-2458,-381,-4397,10005,-9382,4400,0⟩
theorem xJZ {j l:ℕ} (lj:l+3 <= j) (hl:l=2):qby.zDW 1000 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor bonus
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:4∣(2:ℤ)^l:=show (2:ℤ)^2∣2^l from pow_dvd_pow _ (by omega)
 have hh75:2∣(2:ℤ)^l:=dvd_trans (by decide:(2:ℤ)∣4) pd
 have gd:32∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g-> 8*(2:ℤ)^l <= g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(2:ℤ)^l=4:=by rw[hl];decide
 have parity (hn:(2:ℤ)^l*D<0):=(ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [ueU.value,qby,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false,if_false]
  have L:0 <= i:=by clear*-ii ii iv vn eu en;omega
  have f:0 <= v:=by clear*-vn ii iv vn eu en;omega
  have m:i+v <= 1:=by clear*-iv ii iv vn eu en;omega
  have W:e <= 1:=by clear*-eu ii iv vn eu en;omega
  have T:0 <= r:=by clear*-rn ii iv vn eu en;omega
  have o:0 <= k+i:=by clear*-ki ii iv vn eu en;omega
  have S:4*v-3*i <= 2*k-w:=by clear*-so bn ii iv vn eu en;omega
  have x:8*k-4*w-34-31*i <= cash:=by clear*-floor ii iv vn eu en;omega
  have H:0 <= cash:=by clear*-pos ii iv vn eu en;omega
  have c:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=by clear*-lo ii iv vn eu en;omega
  have M:4 <= ((2:ℤ)^l)/\((2:ℤ)^l) <= 4:=by clear*-lh ii iv vn eu en;omega
  have V:r-e <= 2*((r-e)/2)/\2*((r-e)/2) <= r-e:=by clear*-er ii iv vn eu en;omega
  have B:k-r+w <= -((2:ℤ)^l)\/((2:ℤ)^l) <= k-r+w\/k-r+w <= 0/\0 <= k-r+w:=by clear*-stp ii iv vn eu en;omega
  have C:g <= 0/\0 <= g:=by clear*-g0 ii iv vn eu en;omega
  have P:w <= r+i:=by clear*-wi ii iv vn eu en;omega
  have N:0 <= w∨-w <= k:=by clear*-zero ii iv vn eu en;omega
  have Q:v <= 0\/2 <= r/\w <= 0:=by clear*-z3 ii iv vn eu en;omega
  have q:v <= 0\/0 <= w\/1-w <= k:=by clear*-z3 ii iv vn eu en;omega
  have A:i+v <= 0\/e <= 0:=by clear*-nd ii iv vn eu en;omega
  have K:r <= 0\/2 <= r\/w <= 0\/2 <= w\/k <= 1:=by clear*-sh ii iv vn eu en;omega
  have F:r-k-w <= ((2:ℤ)^l*D)\/k-r+w <= ((2:ℤ)^l*D):=by clear*-zl ii iv vn eu en;omega
  have G:k <= 2\/1 <= r\/w <= -1\/1 <= w\/1 <= i\/1 <= v\/4 <= cash:=by clear*-bonus rn g0 ii iv vn eu en;omega
  have O:0 <= ((2:ℤ)^l*D)\/k-r+w-4 <= 2*4*((k-r+w-4)/8)/\2*4*((k-r+w-4)/8) <= k-r+w-4:=by clear*-parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have E:1+(3404)*k+(4412)*r+(-2458)*e+(-381)*w+(-4397)*g+(10005)*i+(-9382)*v+(4400)*((2:ℤ)^l*D)+(1000)*cash <= 0:=by clear*-hn g0;omega
  obtain F|F:=F
  ·obtain A|A:=A
   ·obtain N|N:=N
    ·obtain U|U:=lt_or_ge ((r-e)/2) 0
     ·exact δc 2 U V.1 W T
     ·obtain O|O:=O
      ·exact δp 13 E H S N V.2 T A U L C.1 O
      ·obtain B|B|B:=B
       ·linarith only[E,M,B,C,N,A,F,W,o,S,H]
       ·obtain G|G|G|G|G|G|G:=G
        ·exact δf 2 f B P A M.1 G
        ·obtain K|K|K|K|K:=K
         ·exact δa 1 K G
         ·exact δp 22 E F c M.2 H P K W C.1 A L
         ·exact δp 10 E A x H F B M.1 W C.1 K G
         ·exact δp 23 E F c M.2 H P K W C.1 A L
         ·exact δf 1 f B P A M.1 K
        ·exact δa 0 N G
        ·obtain K|K|K|K|K:=K
         ·exact δd 0 f A P K G
         ·exact δp 22 E F c M.2 H P K W C.1 A L
         ·exact δa 1 K G
         ·exact δp 23 E F c M.2 H P K W C.1 A L
         ·exact δf 1 f B P A M.1 K
        ·exact δb 1 f A G
        ·exact δb 0 L A G
        ·exact δt 18 E F c M.2 G V.2 P T U C.1 A L
       ·exact δp 17 E V.2 S F B.1 T H L N U C.1
    ·obtain U|U:=lt_or_ge ((r-e)/2) 0
     ·exact δc 2 U V.1 W T
     ·obtain O|O:=O
      ·exact δp 18 E N S H V.2 T U C.1 A O L
      ·obtain B|B|B:=B
       ·linarith only[E,L,M,B,C,N,A,F,W,S,H]
       ·obtain G|G|G|G|G|G|G:=G
        ·exact δf 2 f B P A M.1 G
        ·obtain K|K|K|K|K:=K
         ·exact δa 1 K G
         ·exact δp 22 E F c M.2 H P K W C.1 A L
         ·exact δp 10 E A x H F B M.1 W C.1 K G
         ·exact δp 23 E F c M.2 H P K W C.1 A L
         ·exact δf 1 f B P A M.1 K
        ·exact δt 17 E x V.2 U F B M.1 C.1 A f G T
        ·obtain K|K|K|K|K:=K
         ·exact δd 0 f A P K G
         ·exact δp 22 E F c M.2 H P K W C.1 A L
         ·exact δa 1 K G
         ·exact δp 23 E F c M.2 H P K W C.1 A L
         ·exact δf 1 f B P A M.1 K
        ·exact δb 1 f A G
        ·exact δb 0 L A G
        ·exact δt 18 E F c M.2 G V.2 P T U C.1 A L
       ·linarith only[E,U,L,V,B,C,A,F,T,S,H]
   ·obtain O|O:=O
    ·obtain Q|Q:=Q
     ·linarith only[E,L,C,Q,A,F,O,T,S,H]
     ·linarith only[E,L,C,m,Q,A,F,O,S,H]
    ·obtain B|B|B:=B
     ·linarith only[E,L,M,B,C,m,A,F,T,S,H]
     ·obtain Q|Q:=Q
      ·obtain G|G|G|G|G|G|G:=G
       ·exact δp 15 E H A F m P B T C.1 M.1 G
       ·exact δp 25 E F c M.2 H P A G L C.1 Q
       ·exact δp 20 E x H F B M.1 A C.1 G Q T
       ·exact δp 21 E F c M.2 H P L A G C.1 Q
       ·exact δp 24 E F c M.2 H P A T C.1 G Q
       ·exact δa 1 Q G
       ·exact δp 26 E F c M.2 G P A T L C.1 Q
      ·linarith only[E,M,B,C,m,Q,A,F,x,H]
     ·obtain Q|Q:=Q
      ·linarith only[E,L,B,C,P,Q,A,F,T,H]
      ·linarith only[E,L,B,C,m,Q,A,F,S,H]
  ·obtain N|N:=N
   ·obtain A|A:=A
    ·obtain U|U:=lt_or_ge ((r-e)/2) 0
     ·exact δc 2 U V.1 W T
     ·obtain O|O:=O
      ·exact δp 19 E S F V.2 P H L N O U C.1
      ·obtain B|B|B:=B
       ·obtain s|s:=lt_or_ge ((r-e)/2) 2
        ·exact δj 0 s V.1 B o A f M.1 N W
        ·exact δt 16 E V.2 F S o H L c M.2 N s C.1
       ·exact δt 15 E H V.2 F B P T U M.1 C.1 A L
       ·exact δp 16 E V.2 F B.2 S o H L N U C.1
    ·obtain O|O:=O
     ·linarith only[E,L,C,N,A,F,O,T,S,H]
     ·obtain B|B|B:=B
      ·obtain y|y:=lt_or_ge i 1
       ·linarith only[E,y,M,B,C,N,A,F,o,S,H]
       ·linarith only[E,y,M,B,C,m,N,A,F,o,H]
      ·exact δp 11 E H F B P N A M.1 C.1 m L
      ·linarith only[E,B,C,N,A,F,T,o,S,H]
   ·obtain A|A:=A
    ·obtain U|U:=lt_or_ge ((r-e)/2) 0
     ·exact δc 2 U V.1 W T
     ·obtain O|O:=O
      ·exact δp 18 E N S H V.2 T U C.1 A O L
      ·obtain B|B|B:=B
       ·obtain s|s:=lt_or_ge ((r-e)/2) 2
        ·exact δf 11 s V.1 B N M.1 W
        ·linarith only[E,s,L,c,M,V,C,N,A,F,S,H]
       ·exact δt 15 E H V.2 F B P T U M.1 C.1 A L
       ·linarith only[E,U,L,V,B,C,N,A,F,S,H]
    ·obtain Q|Q:=Q
     ·linarith only[E,L,C,N,Q,A,F,T,S,H]
     ·obtain O|O:=O
      ·linarith only[E,L,C,m,N,Q,A,O,S,H]
      ·obtain B|B|B:=B
       ·obtain q|q|q:=q
        ·linarith only[E,L,M,B,C,N,q,A,F,S,H]
        ·linarith only[E,L,M,B,C,N,q,A,F,S,H]
        ·linarith only[E,L,M,B,C,m,q,A,F,S,H]
       ·exact δp 12 E H F B Q.2 A M.1 C.1 Q.1 m L
       ·linarith only[E,L,B,C,m,Q,A,F,S,H]
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have L:0 <= i:=by clear*-ii ii iv vn eu en;omega
  have M:i+v <= 1:=by clear*-iv ii iv vn eu en;omega
  have B:e <= 1:=by clear*-eu ii iv vn eu en;omega
  have N:0 <= k+i:=by clear*-ki ii iv vn eu en;omega
  have C:4*v-3*i <= 2*k-w:=by clear*-so bn ii iv vn eu en;omega
  have O:8*k-4*w-34-31*i <= cash:=by clear*-floor ii iv vn eu en;omega
  have E:0 <= cash:=by clear*-pos ii iv vn eu en;omega
  have F:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=by clear*-lo ii iv vn eu en;omega
  have G:4 <= ((2:ℤ)^l)/\((2:ℤ)^l) <= 4:=by clear*-lh ii iv vn eu en;omega
  have H:8*((2:ℤ)^l) <= g:=by clear*-upp ii iv vn eu en;omega
  have P:v <= e:=by clear*-ve ii iv vn eu en;omega
  have Q:g <= r:=by clear*-gr ii iv vn eu en;omega
  have A:2*g <= w+r\/2*g-i <= r:=by clear*-far ii iv vn eu en;omega
  by_contra! hn
  have K:1+(3404)*k+(4412)*r+(-2458)*e+(-381)*w+(-4397)*g+(10005)*i+(-9382)*v+(4400)*((2:ℤ)^l*D)+(1000)*cash <= 0:=by clear*-hn;omega
  obtain A|A:=A
  ·exact δp 14 K E C A Q H P L F G.1 B
  ·linarith only[K,F,G,H,M,A,B,N,C,O,E]
 ·have Q:0 <= i:=by clear*-ii ii iv vn eu en;omega
  have q:0 <= v:=by clear*-vn ii iv vn eu en;omega
  have S:i+v <= 1:=by clear*-iv ii iv vn eu en;omega
  have F:e <= 1:=by clear*-eu ii iv vn eu en;omega
  have o:0 <= r:=by clear*-rn ii iv vn eu en;omega
  have B:4*v-3*i <= 2*k-w:=by clear*-so bn ii iv vn eu en;omega
  have G:0 <= cash:=by clear*-pos ii iv vn eu en;omega
  have H:4 <= ((2:ℤ)^l)/\((2:ℤ)^l) <= 4:=by clear*-lh ii iv vn eu en;omega
  have C:r-e <= 2*((r-e)/2)/\2*((r-e)/2) <= r-e:=by clear*-er ii iv vn eu en;omega
  have K:8*((2:ℤ)^l) <= g:=by clear*-upp ii iv vn eu en;omega
  have V:v <= e:=by clear*-ve ii iv vn eu en;omega
  have A:k <= r-w/\r-w <= k:=by clear*-kn ii iv vn eu en;omega
  have O:g-((2:ℤ)^l*D) <= r+i:=by clear*-lg ii iv vn eu en;omega
  have L:v <= 0\/2 <= r:=by clear*-vr ii iv vn eu en;omega
  have T:g-((2:ℤ)^l*D) <= 4*((g-(2:ℤ)^l*D)/4)/\4*((g-(2:ℤ)^l*D)/4) <= g-((2:ℤ)^l*D):=by clear*-ds gd ii iv vn eu en;omega
  by_contra! hn
  have M:1+(3404)*k+(4412)*r+(-2458)*e+(-381)*w+(-4397)*g+(10005)*i+(-9382)*v+(4400)*((2:ℤ)^l*D)+(1000)*cash <= 0:=by clear*-hn;omega
  obtain U|U:=lt_or_ge ((r-e)/2) 0
  ·exact δc 2 U C.1 F o
  ·obtain L|L:=L
   ·obtain N|N:=lt_or_ge e 1
    ·linarith only[M,N,Q,H,K,A,O,L,o,B,G]
    ·obtain E|E:=lt_or_ge i 1
     ·obtain P|P:=lt_or_ge k 1
      ·exact δg 2 U C.2 N A.2 B E P q
      ·linarith only[M,P,Q,H,K,A,O,L,F,B,G]
     ·linarith only[M,U,E,H,C,K,A,O,L,F,B,G]
   ·obtain N|N:=lt_or_ge i 1
    ·obtain E|E:=lt_or_ge ((r-e)/2) 1
     ·exact δc 3 E C.1 L F
     ·obtain P|P:=lt_or_ge v 1
      ·linarith only[M,E,P,Q,H,C,K,A,O,F,B,G]
      ·obtain W|W:=lt_or_ge k 3
       ·exact δg 5 N B A.2 C.2 V E W P
       ·obtain c|c:=lt_or_ge ((g-(2:ℤ)^l*D)/4) 1
        ·linarith only[M,E,W,c,Q,H,C,K,S,V,A,T,G]
        ·obtain f|f:=lt_or_ge ((r-e)/2) 2
         ·exact δg 6 N O T.2 C.1 F f c
         ·obtain m|m:=lt_or_ge ((g-(2:ℤ)^l*D)/4) 2
          ·linarith only[M,f,m,Q,H,C,K,S,V,A,T,B,G]
          ·linarith only[M,m,Q,H,K,S,A,O,T,F,B,G]
    ·linarith only[M,N,H,K,S,A,O,L,F,B,G]
 ·have M:0 <= i:=by clear*-ii ii iv vn eu en;omega
  have s:0 <= v:=by clear*-vn ii iv vn eu en;omega
  have xa:i+v <= 1:=by clear*-iv ii iv vn eu en;omega
  have xb:0 <= e:=by clear*-en ii iv vn eu en;omega
  have N:e <= 1:=by clear*-eu ii iv vn eu en;omega
  have H:4*v-3*i <= 2*k-w:=by clear*-so bn ii iv vn eu en;omega
  have E:0 <= cash:=by clear*-pos ii iv vn eu en;omega
  have O:0 <= a:=by clear*-an ii iv vn eu en;omega
  have F:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=by clear*-lo ii iv vn eu en;omega
  have B:4 <= ((2:ℤ)^l)/\((2:ℤ)^l) <= 4:=by clear*-lh ii iv vn eu en;omega
  have f:r-e <= 2*((r-e)/2)/\2*((r-e)/2) <= r-e:=by clear*-er ii iv vn eu en;omega
  have V:k-r+w <= 4*((k-r+w)/4)/\4*((k-r+w)/4) <= k-r+w:=by clear*-td ii iv vn eu en;omega
  have P:g <= 8*4*(g/32)/\8*4*(g/32) <= g:=by clear*-gd ii iv vn eu en;omega
  have m:8*((2:ℤ)^l) <= g:=by clear*-upp ii iv vn eu en;omega
  have x:v <= e:=by clear*-ve ii iv vn eu en;omega
  have C:w <= 2*g+a-r/\2*g+a-r <= w:=by clear*-wm ii iv vn eu en;omega
  have W:w <= 2*r+i-4*v:=by clear*-wv ii iv vn eu en;omega
  have o:5*w <= 4*g+4*r-2*e+5*i+2:=by clear*-wp ii iv vn eu en;omega
  have G:v <= 0\/a <= 1/\1 <= a:=by clear*-va ii iv vn eu en;omega
  have S:0 <= ((2:ℤ)^l*D)\/k-r+w-4 <= 2*4*((k-r+w-4)/8)/\2*4*((k-r+w-4)/8) <= k-r+w-4:=by clear*-parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have A:1+(3404)*k+(4412)*r+(-2458)*e+(-381)*w+(-4397)*g+(10005)*i+(-9382)*v+(4400)*((2:ℤ)^l*D)+(1000)*cash <= 0:=by clear*-hn;omega
  obtain S|S:=S
  ·linarith only[A,M,O,B,m,C,W,o,S,N,H,E]
  ·obtain q|q:=lt_or_ge ((k-r+w)/4) 11
   ·obtain K|K:=lt_or_ge ((k-r+w-4)/8) 5
    ·obtain Q|Q:=lt_or_ge i 1
     ·obtain U|U:=lt_or_ge e 1
      ·linarith only[A,K,U,M,O,F,B,m,x,C,S,H,E]
      ·obtain c|c:=lt_or_ge ((r-e)/2) 12
       ·linarith only[K,Q,c,s,O,B,f,m,C,S,N,H]
       ·obtain G|G:=G
        ·obtain L|L:=lt_or_ge (g/32) 2
         ·linarith only[A,U,c,L,M,O,F,B,f,P,C,G,H,E]
         ·linarith only[A,K,L,M,O,F,B,P,C,G,S,N,H,E]
        ·linarith only[A,K,M,F,B,m,xa,C,G,S,N,H,E]
     ·linarith only[A,K,Q,O,F,B,m,xa,C,S,N,H,E]
    ·linarith only[q,K,V,S]
   ·obtain K|K:=lt_or_ge i 1
    ·obtain Q|Q:=lt_or_ge ((r-e)/2) 11
     ·exact δi 27 K o C.2 O m f.1 N Q B.1
     ·obtain U|U:=lt_or_ge k 23
      ·obtain c|c:=lt_or_ge (g/32) 2
       ·linarith only[q,K,Q,U,c,f,V,P,o,xb]
       ·linarith only[q,K,U,c,s,O,V,P,C,H]
      ·obtain G|G:=G
       ·obtain T|T:=lt_or_ge (g/32) 2
        ·linarith only[A,Q,U,T,M,F,B,f,P,x,o,G,E]
        ·obtain L|L:=lt_or_ge e 1
         ·linarith only[A,T,L,M,s,O,F,B,P,C,W,H,E]
         ·obtain y|y:=lt_or_ge ((k-r+w)/4) 22
          ·linarith only[A,T,y,M,O,F,B,V,P,C,G,N,H,E]
          ·linarith only[A,y,M,O,F,B,V,C,W,o,N,H,E]
       ·obtain T|T:=lt_or_ge v 1
        ·obtain L|L:=lt_or_ge (g/32) 2
         ·linarith only[A,Q,U,T,L,M,F,B,f,P,x,C,G,E]
         ·linarith only[A,T,L,M,F,B,P,C,o,G,N,H,E]
        ·obtain L|L:=lt_or_ge (g/32) 2
         ·linarith only[A,q,T,L,M,F,B,V,P,C,W,G,N,E]
         ·linarith only[A,T,L,M,F,B,P,C,W,G,N,H,E]
    ·obtain Q|Q:=lt_or_ge (g/32) 2
     ·linarith only[A,q,K,Q,s,O,F,B,V,P,C,W,N,E]
     ·linarith only[A,K,Q,s,O,F,B,P,C,W,N,H,E]
set_option maxHeartbeats 3500000 in
theorem zRv {j l:ℕ} {i b v k r e w g a z u n D:ℤ}
 (ft:Frame j l i b v k r e w g a z u n D) (lj:l+3<=j) (hl:l=1)
 (node:g=0-> (i=1\/v=1)-> e=0)
 (sharp:g=0-> r=1-> w=1-> k<=1):
 0<=39*k+39*r-77*e-7*w-36*g+100*i-100*v+39*((2:ℤ)^l*D)+65*b:=by
 obtain ⟨_,lo,gd,_,td,_,neg⟩:=u4V ft lj
 have power:(2:ℤ)^l=2:=by simp [hl]
 rw[power] at lo gd td neg ⊢
 have cases:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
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
                          exact (neg z).2
   right
   clear*-div
   unfold zh
   omega
 clear neg
 simp only[cond_true] at cases
 try rw[power] at cases
 by_contra! h
 have A:39*k+39*r-77*e-7*w-36*g+100*i-100*v+78*D+65*b<=-1:=by clear*-h;omega
 rcases cases with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have sh:=sharp g0
  have nh:=node g0
  have nd:i+v=0\/e=0:=by clear*-nh ii iv vn;omega
  have zw:0<=w∨-w<=k:=by clear*-zero;omega
  have zv:v=0\/2<=r/\w<=0:=by clear*-z3 vn iv ii;omega
  have zk:v=0\/0<=w\/1-w<=k:=by clear*-z3 vn iv ii;omega
  have zd:r-k-w<=2*D\/k-r+w<=2*D:=by clear*-zl;omega
  have sk:r=0\/2<=r\/w<=0\/2<=w\/k<=1:=by clear*-sh rn;omega
  obtain nd|nd:=nd
  ·obtain h1|h1:=lt_or_ge rh 0
   ·exact δc 0 eu re rn h1
   ·obtain zd|zd:=zd
    ·obtain t4|t4:=t4
     ·obtain h4|h4:=lt_or_ge e 1
      ·linarith only[ii,bn,rn,so,A,g0,nd,zd,t4,h4]
      ·obtain h5|h5:=lt_or_ge th 0
       ·exact δu 1 ii A zd t2 ki nd re eu g0 bn h1 h5
       ·obtain h6|h6:=lt_or_ge D 1
        ·obtain h7|h7:=lt_or_ge k 1
         ·exact δl 25 bn so t2 re h4 nd h1 h5 h7 vn
         ·obtain h8|h8:=lt_or_ge th 1
          ·linarith only[ii,bn,eu,re,t2,A,g0,nd,h1,t4,h7,h8]
          ·linarith only[ii,bn,eu,re,t2,A,g0,wi,nd,h1,t4,h8]
        ·exact δu 0 ii t2 A so nd h5 re eu g0 bn h6 h1
     ·obtain h4|h4:=lt_or_ge e 1
      ·linarith only[ii,bn,rn,A,g0,wi,nd,zd,h4]
      ·obtain h5|h5:=lt_or_ge th 0
       ·exact δu 1 ii A zd t2 ki nd re eu g0 bn h1 h5
       ·obtain h6|h6:=lt_or_ge zh 0
        ·exact δe 0 t2 t4 h5 h6
        ·obtain sk|sk|sk|sk|sk:=sk
         ·linarith only[re,h1,h4,sk]
         ·obtain h8|h8:=lt_or_ge rh 1
          ·exact δc 1 eu re sk h8
          ·exact δs 4 ii A zd wi nd re eu g0 bn h8
         ·linarith only[ii,bn,re,A,g0,nd,h1,zd,h4,sk]
         ·obtain h8|h8:=lt_or_ge rh 1
          ·linarith only[vn,eu,re,wi,nd,sk,h8]
          ·exact δs 4 ii A zd wi nd re eu g0 bn h8
         ·linarith only[vn,wi,nd,t4,h6,sk]
    ·obtain zw|zw:=zw
     ·obtain t4|t4:=t4
      ·obtain h5|h5:=lt_or_ge e 1
       ·linarith only[ii,bn,rn,so,A,g0,zd,zw,t4,h5]
       ·obtain h6|h6:=lt_or_ge th 0
        ·linarith only[bn,eu,ki,so,t2,A,g0,nd,zw,t4,h6]
        ·obtain h7|h7:=lt_or_ge D 1
         ·obtain h8|h8:=lt_or_ge k 1
          ·exact δl 25 bn so t2 re h5 nd h1 h6 h8 vn
          ·exact δl 22 ii A zd nd g0 zw bn eu h8
         ·exact δu 0 ii t2 A so nd h6 re eu g0 bn h7 h1
      ·obtain h5|h5:=lt_or_ge e 1
       ·linarith only[bn,ki,so,A,g0,nd,zd,zw,h5]
       ·obtain h6|h6:=lt_or_ge th 0
        ·obtain h7|h7:=lt_or_ge rh 1
         ·linarith only[vn,eu,ki,re,t2,nd,zw,h6,h7]
         ·obtain h8|h8:=lt_or_ge th (-1:ℤ)
          ·linarith only[bn,eu,ki,so,dlo,t2,A,g0,nd,zw,h8]
          ·obtain h9|h9:=lt_or_ge D 0
           ·obtain h10|h10:=lt_or_ge k 1
            ·exact δl 26 bn so t2 re h5 nd h7 h8 h10 vn
            ·exact δl 22 ii A zd nd g0 zw bn eu h10
           ·exact δt 29 ii t2 A so nd h8 re eu g0 bn h9 h7
        ·obtain h7|h7:=lt_or_ge zh 0
         ·exact δe 0 t2 t4 h6 h7
         ·exact δu 2 ii A nd wi zd t4 re eu g0 bn h1 h7
     ·obtain t4|t4:=t4
      ·obtain h5|h5:=lt_or_ge e 1
       ·exact δl 27 ii so A nd zd zw g0 bn h5
       ·obtain h6|h6:=lt_or_ge th 0
        ·linarith only[ii,bn,eu,so,t2,A,g0,nd,zw,t4,h6]
        ·obtain h7|h7:=lt_or_ge D 1
         ·obtain h8|h8:=lt_or_ge k 1
          ·exact δl 25 bn so t2 re h5 nd h1 h6 h8 vn
          ·linarith only[ii,bn,eu,re,A,g0,nd,h1,zd,t4,h8]
         ·exact δu 0 ii t2 A so nd h6 re eu g0 bn h7 h1
      ·obtain h5|h5:=lt_or_ge e 1
       ·exact δl 27 ii so A nd zd zw g0 bn h5
       ·obtain h6|h6:=lt_or_ge th 0
        ·obtain h7|h7:=lt_or_ge rh 1
         ·linarith only[eu,re,t2,zw,h6,h7]
         ·obtain h8|h8:=lt_or_ge th (-1:ℤ)
          ·linarith only[ii,bn,eu,so,dlo,t2,A,g0,nd,zw,h8]
          ·obtain h9|h9:=lt_or_ge D 0
           ·obtain h10|h10:=lt_or_ge k 1
            ·exact δl 26 bn so t2 re h5 nd h7 h8 h10 vn
            ·linarith only[ii,bn,eu,dlo,re,A,g0,nd,zd,h7,h10]
           ·exact δt 29 ii t2 A so nd h8 re eu g0 bn h9 h7
        ·obtain h7|h7:=lt_or_ge zh 0
         ·exact δe 0 t2 t4 h6 h7
         ·exact δu 2 ii A nd wi zd t4 re eu g0 bn h1 h7
  ·obtain zd|zd:=zd
   ·obtain t4|t4:=t4
    ·obtain zv|zv:=zv
     ·linarith only[ii,bn,rn,so,A,g0,nd,zd,t4,zv]
     ·exact δl 23 ii A zd iv g0 zv.2 bn nd zv.1
    ·obtain zv|zv:=zv
     ·linarith only[ii,bn,rn,A,g0,wi,nd,zd,zv]
     ·exact δl 23 ii A zd iv g0 zv.2 bn nd zv.1
   ·obtain t4|t4:=t4
    ·obtain zw|zw:=zw
     ·linarith only[ii,bn,rn,so,A,g0,nd,zd,t4,zw]
     ·obtain zv|zv:=zv
      ·exact δl 24 ii A zd so zw g0 zv bn nd
      ·linarith only[ii,bn,iv,so,A,g0,nd,t4,zw,zv]
    ·obtain zw|zw:=zw
     ·obtain zv|zv:=zv
      ·linarith only[bn,ki,so,A,g0,nd,zd,zw,zv]
      ·linarith only[bn,ki,so,dlo,A,g0,nd,zd,zw,zv]
     ·obtain zv|zv:=zv
      ·exact δl 24 ii A zd so zw g0 zv bn nd
      ·obtain zk|zk|zk:=zk
       ·linarith only[ii,bn,so,dlo,A,g0,nd,zw,zv,zk]
       ·linarith only[ii,bn,so,dlo,A,g0,nd,zd,zv,zk]
       ·linarith only[ii,bn,iv,so,A,g0,nd,zd,zk]
 have gp:16<=g:=by clear*-ge gd;omega
 have ve:v<=e:=by clear*-ve iv ii en;omega
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·omega
 ·have rv:v=0\/2<=r:=by clear*-vr vn iv ii;omega
  obtain h0|h0:=lt_or_ge rh 0
  ·exact δc 0 eu re rn h0
  ·obtain h1|h1:=lt_or_ge e 1
   ·linarith only[ii,bn,rn,so,A,gp,ve,kn,lg,h1]
   ·obtain h2|h2:=lt_or_ge D 8
    ·obtain h3|h3:=lt_or_ge k 0
     ·linarith only[bn,vn,iv,so,re,kn,h0,h1,h3]
     ·obtain rv|rv:=rv
      ·obtain h5|h5:=lt_or_ge i 1
       ·obtain h6|h6:=lt_or_ge rh 1
        ·linarith only[eu,re,gp,lg,h2,h5,h6]
        ·obtain h7|h7:=lt_or_ge D 7
         ·linarith only[ii,bn,eu,so,A,gp,kn,lg,rv,h7]
         ·obtain h8|h8:=lt_or_ge gh 2
          ·linarith only[ii,bn,eu,so,re,gt,A,kn,rv,h6,h7,h8]
          ·linarith only[ii,bn,eu,so,gt,A,kn,lg,h2,rv,h8]
       ·linarith only[bn,eu,so,A,gp,lg,h3,rv,h5]
      ·obtain h5|h5:=lt_or_ge i 1
       ·obtain h6|h6:=lt_or_ge rh 1
        ·exact δc 1 eu re rv h6
        ·obtain h7|h7:=lt_or_ge D 7
         ·obtain h8|h8:=lt_or_ge v 1
          ·linarith only[ii,bn,eu,so,A,gp,kn,lg,h7,h8]
          ·obtain h9|h9:=lt_or_ge rh 2
           ·linarith only[eu,re,gp,lg,h5,h7,h9]
           ·obtain h10|h10:=lt_or_ge D 6
            ·obtain h11|h11:=lt_or_ge rh 3
             ·linarith only[eu,re,gp,lg,h5,h10,h11]
             ·obtain h12|h12:=lt_or_ge D 5
              ·obtain h13|h13:=lt_or_ge rh 4
               ·linarith only[eu,re,gp,lg,h5,h12,h13]
               ·linarith only[ii,bn,iv,eu,so,re,A,gp,kn,lg,h13]
              ·obtain h13|h13:=lt_or_ge gh 2
               ·linarith only[ii,bn,eu,so,re,gt,A,ve,kn,h11,h12,h13]
               ·linarith only[ii,bn,eu,so,gt,A,ve,kn,lg,h10,h13]
            ·obtain h11|h11:=lt_or_ge gh 2
             ·linarith only[ii,bn,eu,so,re,gt,A,ve,kn,h9,h10,h11]
             ·linarith only[ii,bn,eu,so,gt,A,ve,kn,lg,h7,h11]
         ·obtain h8|h8:=lt_or_ge gh 2
          ·obtain h9|h9:=lt_or_ge v 1
           ·linarith only[ii,bn,eu,so,re,gt,A,kn,h6,h7,h8,h9]
           ·obtain h10|h10:=lt_or_ge k 3
            ·linarith only[bn,so,re,kn,h1,h5,h6,h9,h10]
            ·linarith only[ii,bn,iv,eu,re,gt,A,kn,h6,h7,h8,h10]
          ·linarith only[ii,bn,eu,so,gt,A,ve,kn,lg,h2,h8]
       ·linarith only[bn,iv,eu,so,A,gp,lg,h3,h5]
    ·obtain h3|h3:=lt_or_ge gh 2
     ·obtain rv|rv:=rv
      ·linarith only[ii,bn,eu,so,re,gt,A,kn,h0,h2,h3,rv]
      ·linarith only[ii,bn,iv,eu,so,gt,A,kn,h2,h3,rv]
     ·obtain rv|rv:=rv
      ·linarith only[ii,bn,eu,so,re,gt,A,kn,lg,h0,h3,rv]
      ·obtain h5|h5:=lt_or_ge i 1
       ·obtain h6|h6:=lt_or_ge v 1
        ·linarith only[ii,bn,eu,so,gt,A,kn,lg,h3,rv,h6]
        ·obtain h7|h7:=lt_or_ge rh 1
         ·exact δc 1 eu re rv h7
         ·linarith only[ii,bn,eu,so,re,gt,A,ve,kn,lg,h3,h7]
       ·linarith only[bn,iv,eu,so,gt,A,kn,lg,h3,rv,h5]
 ·have va:v=0\/a=1:=by clear*-va vn iv ii;omega
  obtain t4|t4:=t4
  ·linarith only[ii,bn,eu,so,an,A,gp,wm,wv,wp,t4]
  ·obtain h1|h1:=lt_or_ge rh 5
   ·linarith only[vn,iv,eu,an,re,gp,wm,wv,h1]
   ·obtain h2|h2:=lt_or_ge i 1
    ·obtain h3|h3:=lt_or_ge e 1
     ·linarith only[ii,bn,vn,so,an,dlo,A,gp,wm,wv,h3]
     ·obtain h4|h4:=lt_or_ge th 11
      ·obtain h5|h5:=lt_or_ge rh 6
       ·exact δu 3 bn so t2 wm an h2 vn re eu gp h4 h5
       ·obtain va|va:=va
        ·obtain h7|h7:=lt_or_ge th 10
         ·linarith only[ii,bn,eu,so,an,dlo,re,t2,A,wm,h5,va,h7]
         ·obtain h8|h8:=lt_or_ge zh 5
          ·exact δe 1 t2 t4 h7 h8
          ·linarith only[t2,t4,h4,h8]
        ·linarith only[ii,bn,iv,eu,so,dlo,re,t2,A,wm,h4,h5,va]
      ·obtain va|va:=va
       ·obtain h6|h6:=lt_or_ge gh 2
        ·obtain h7|h7:=lt_or_ge D 0
         ·obtain h8|h8:=lt_or_ge k 12
          ·linarith only[re,gt,t2,wp,h1,h2,h3,h4,h6,h8]
          ·linarith only[ii,bn,eu,dlo,re,gt,A,wp,h1,va,h6,h8]
         ·linarith only[ii,bn,eu,so,an,t2,A,wm,wv,wp,h4,h7]
        ·linarith only[ii,bn,eu,so,an,dlo,gt,A,wm,wv,wp,h6]
       ·obtain h6|h6:=lt_or_ge v 1
        ·obtain h7|h7:=lt_or_ge rh 6
         ·linarith only[eu,re,gp,wm,wp,h2,va,h7]
         ·obtain h8|h8:=lt_or_ge th 13
          ·linarith only[ii,bn,eu,so,dlo,re,t2,A,wm,va,h6,h7,h8]
          ·linarith only[ii,bn,eu,so,dlo,t2,A,wm,wp,va,h6,h8]
        ·obtain h7|h7:=lt_or_ge rh 6
         ·linarith only[eu,re,gp,wm,wv,h2,va,h6,h7]
         ·obtain h8|h8:=lt_or_ge gh 2
          ·linarith only[ii,bn,eu,dlo,re,gt,t2,A,ve,wm,h4,va,h7,h8]
          ·linarith only[ii,bn,eu,so,dlo,gt,A,wm,wv,va,h6,h8]
    ·obtain h3|h3:=lt_or_ge th 10
     ·linarith only[bn,iv,eu,so,an,dlo,t2,A,gp,wm,h2,h3]
     ·obtain h4|h4:=lt_or_ge e 1
      ·linarith only[bn,vn,so,an,dlo,A,gp,wm,wv,h2,h4]
      ·obtain h5|h5:=lt_or_ge zh 5
       ·exact δe 1 t2 t4 h3 h5
       ·obtain h6|h6:=lt_or_ge gh 2
        ·linarith only[bn,eu,so,dlo,re,gt,A,wv,t4,h1,h2,h5,h6]
        ·linarith only[bn,eu,so,an,dlo,gt,A,wm,wv,wp,h2,h6]
def qa7:ueU:=⟨4245,6441,-3179,-130,-6426,10005,2,6429,0⟩
theorem xwE {j l:ℕ} (lj:l+3 <= j) (hl:l=1):qa7.zDW 1094 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor bonus
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:2∣(2:ℤ)^l:=show (2:ℤ)^1∣2^l from pow_dvd_pow _ (by omega)
 have hh75:2∣(2:ℤ)^l:=dvd_trans (by decide:(2:ℤ)∣2) pd
 have gd:16∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g-> 8*(2:ℤ)^l <= g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(2:ℤ)^l=2:=by rw[hl];decide
 have parity (hn:(2:ℤ)^l*D<0):=(ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [ueU.value,qa7,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false,if_false]
  have O:0 <= i:=by clear*-ii ii iv vn eu en;omega
  have B:0 <= v:=by clear*-vn ii iv vn eu en;omega
  have s:i+v <= 1:=by clear*-iv ii iv vn eu en;omega
  have U:e <= 1:=by clear*-eu ii iv vn eu en;omega
  have P:0 <= r:=by clear*-rn ii iv vn eu en;omega
  have V:0 <= k+i:=by clear*-ki ii iv vn eu en;omega
  have K:0 <= cash:=by clear*-pos ii iv vn eu en;omega
  have Q:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=by clear*-lo ii iv vn eu en;omega
  have L:2 <= ((2:ℤ)^l)/\((2:ℤ)^l) <= 2:=by clear*-lh ii iv vn eu en;omega
  have S:r-e <= 2*((r-e)/2)/\2*((r-e)/2) <= r-e:=by clear*-er ii iv vn eu en;omega
  have F:k-r+w <= -((2:ℤ)^l)\/((2:ℤ)^l) <= k-r+w\/k-r+w <= 0/\0 <= k-r+w:=by clear*-stp ii iv vn eu en;omega
  have G:g <= 0/\0 <= g:=by clear*-g0 ii iv vn eu en;omega
  have N:w <= r+i:=by clear*-wi ii iv vn eu en;omega
  have T:0 <= w∨-w <= k:=by clear*-zero ii iv vn eu en;omega
  have f:v <= 0\/2 <= r/\w <= 0:=by clear*-z3 ii iv vn eu en;omega
  have E:i+v <= 0\/e <= 0:=by clear*-nd ii iv vn eu en;omega
  have M:r <= 0\/2 <= r\/w <= 0\/2 <= w\/k <= 1:=by clear*-sh ii iv vn eu en;omega
  have C:r-k-w <= ((2:ℤ)^l*D)\/k-r+w <= ((2:ℤ)^l*D):=by clear*-zl ii iv vn eu en;omega
  have A:k <= 1\/1 <= r\/w <= -1\/1 <= w\/1 <= i\/1 <= v\/4 <= cash:=by clear*-bonus rn g0 ii iv vn eu en;omega
  have W:0 <= ((2:ℤ)^l*D)\/k-r+w-2 <= 2*2*((k-r+w-2)/4)/\2*2*((k-r+w-2)/4) <= k-r+w-2:=by clear*-parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have H:1+(4245)*k+(6441)*r+(-3179)*e+(-130)*w+(-6426)*g+(10005)*i+(2)*v+(6429)*((2:ℤ)^l*D)+(1094)*cash <= 0:=by clear*-hn g0;omega
  obtain T|T:=T
  ·obtain W|W:=W
   ·obtain E|E:=E
    ·obtain c|c:=lt_or_ge ((r-e)/2) 0
     ·exact δc 2 c S.1 U P
     ·exact δq 15 H B N K S.2 P c V O G.1 W
    ·exact δk 29 H B N K E V O G.1 W P
   ·obtain E|E:=E
    ·obtain C|C:=C
     ·obtain m|m:=lt_or_ge ((r-e)/2) 0
      ·exact δc 2 m S.1 U P
      ·obtain F|F|F:=F
       ·exact δq 19 H C F V E B K U G.1 T L.1
       ·obtain A|A|A|A|A|A|A:=A
        ·exact δf 0 B F N E L.1 A
        ·obtain M|M|M|M|M:=M
         ·exact δa 1 M A
         ·exact δq 6 H B K C Q L.2 U N O G.1 M
         ·exact δq 7 H B K C Q L.2 U G.1 M O A
         ·exact δq 20 H C N E B K Q L.2 U G.1 M
         ·exact δf 0 B F N E L.1 M
        ·exact δa 0 T A
        ·obtain M|M|M|M|M:=M
         ·exact δd 0 B E N M A
         ·exact δq 6 H B K C Q L.2 U N O G.1 M
         ·exact δa 1 M A
         ·exact δq 20 H C N E B K Q L.2 U G.1 M
         ·exact δf 0 B F N E L.1 M
        ·exact δb 1 B E A
        ·exact δb 0 O E A
        ·exact δt 24 H B A S.2 C N O Q L.2 T m G.1
       ·exact δq 1 H B K S.2 C F.1 N O T m G.1
     ·obtain m|m:=lt_or_ge ((r-e)/2) 0
      ·exact δc 2 m S.1 U P
      ·obtain F|F|F:=F
       ·obtain o|o:=lt_or_ge ((r-e)/2) 1
        ·linarith only[o,B,L,S,F,T,E,U,V]
        ·exact δt 20 H B K S.2 C V O Q L.2 T o G.1
       ·exact δt 22 H B K S.2 C F N P m O G.1 L.1
       ·exact δp 27 H B K S.2 C F.2 V O T m G.1
    ·obtain C|C:=C
     ·obtain F|F|F:=F
      ·exact δq 13 H B C V F P K E G.1 T L.1
      ·obtain A|A|A|A|A|A|A:=A
       ·exact δq 8 H B K C N F L.1 E G.1 A P
       ·exact δq 3 H B K C Q L.2 E N O G.1 A
       ·exact δa 0 T A
       ·exact δq 14 H B C N P K Q L.2 E G.1 A
       ·exact δq 4 H B K C Q L.2 E G.1 N A P
       ·obtain f|f:=f
        ·exact δa 1 f A
        ·exact δq 16 H A K C Q L.2 E G.1 f.2 O f.1
       ·exact δq 12 H B A C Q L.2 E N O G.1 P
      ·exact δk 28 H B K C F.1 E N O G.1 P
     ·obtain F|F|F:=F
      ·obtain q|q:=lt_or_ge ((r-e)/2) 1
       ·linarith only[q,B,L,S,F,s,T,E,V]
       ·exact δt 19 H B V C Q L.2 S.2 q K E G.1 T
      ·exact δq 9 H B K E C F N O G.1 P L.1
      ·linarith only[H,B,F,G,T,E,C,P,V,K]
  ·obtain C|C:=C
   ·obtain E|E:=E
    ·obtain c|c:=lt_or_ge ((r-e)/2) 0
     ·exact δc 2 c S.1 U P
     ·obtain W|W:=W
      ·exact δq 2 H B K S.2 C W N P c O G.1
      ·obtain F|F|F:=F
       ·exact δq 11 H B K U C F T V O G.1 L.1
       ·obtain A|A|A|A|A|A|A:=A
        ·exact δf 0 B F N E L.1 A
        ·obtain M|M|M|M|M:=M
         ·exact δa 1 M A
         ·exact δq 6 H B K C Q L.2 U N O G.1 M
         ·exact δq 7 H B K C Q L.2 U G.1 M O A
         ·exact δq 20 H C N E B K Q L.2 U G.1 M
         ·exact δf 0 B F N E L.1 M
        ·exact δt 23 H B K C Q L.2 S.2 c G.1 A P O
        ·obtain M|M|M|M|M:=M
         ·exact δd 0 B E N M A
         ·exact δq 6 H B K C Q L.2 U N O G.1 M
         ·exact δa 1 M A
         ·exact δq 20 H C N E B K Q L.2 U G.1 M
         ·exact δf 0 B F N E L.1 M
        ·exact δb 1 B E A
        ·exact δb 0 O E A
        ·exact δt 25 H B A C Q L.2 S.2 N P c O G.1
       ·exact δq 0 H B K S.2 C F.1 N P c O G.1
    ·obtain W|W:=W
     ·exact δk 29 H B N K E V O G.1 W P
     ·obtain F|F|F:=F
      ·exact δq 10 H B K E C F T V O G.1 L.1
      ·obtain A|A|A|A|A|A|A:=A
       ·exact δq 8 H B K C N F L.1 E G.1 A P
       ·exact δq 3 H B K C Q L.2 E N O G.1 A
       ·exact δq 5 H B K C Q L.2 E G.1 A O P
       ·exact δq 14 H B C N P K Q L.2 E G.1 A
       ·exact δq 4 H B K C Q L.2 E G.1 N A P
       ·obtain f|f:=f
        ·exact δa 1 f A
        ·exact δq 16 H A K C Q L.2 E G.1 f.2 O f.1
       ·exact δq 12 H B A C Q L.2 E N O G.1 P
      ·exact δk 28 H B K C F.1 E N O G.1 P
   ·obtain E|E:=E
    ·obtain c|c:=lt_or_ge ((r-e)/2) 0
     ·exact δc 2 c S.1 U P
     ·obtain W|W:=W
      ·exact δp 29 H B K S.2 C T W c V O G.1
      ·obtain F|F|F:=F
       ·obtain o|o:=lt_or_ge ((r-e)/2) 1
        ·linarith only[o,L,S,F,T,U]
        ·exact δt 21 H B K S.2 C Q L.2 T o V O G.1
       ·exact δt 22 H B K S.2 C F N P c O G.1 L.1
       ·exact δp 28 H B K S.2 C F.2 T c V O G.1
    ·linarith only[H,O,B,G,N,T,E,C,V,K]
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have B:0 <= i:=by clear*-ii ii iv vn eu en;omega
  have C:0 <= v:=by clear*-vn ii iv vn eu en;omega
  have E:e <= 1:=by clear*-eu ii iv vn eu en;omega
  have N:0 <= k+i:=by clear*-ki ii iv vn eu en;omega
  have F:4*v-3*i <= 2*k-w:=by clear*-so bn ii iv vn eu en;omega
  have G:0 <= cash:=by clear*-pos ii iv vn eu en;omega
  have H:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=by clear*-lo ii iv vn eu en;omega
  have K:2 <= ((2:ℤ)^l)/\((2:ℤ)^l) <= 2:=by clear*-lh ii iv vn eu en;omega
  have L:8*((2:ℤ)^l) <= g:=by clear*-upp ii iv vn eu en;omega
  have O:g <= r:=by clear*-gr ii iv vn eu en;omega
  have A:5*g <= 4*r\/2*g <= w+r:=by clear*-fd ii iv vn eu en;omega
  by_contra! hn
  have M:1+(4245)*k+(6441)*r+(-3179)*e+(-130)*w+(-6426)*g+(10005)*i+(2)*v+(6429)*((2:ℤ)^l*D)+(1094)*cash <= 0:=by clear*-hn;omega
  obtain A|A:=A
  ·exact δq 17 M F C A L G E N B H K.1
  ·exact δq 18 M F A O L G B E H C K.1
 ·have V:0 <= i:=by clear*-ii ii iv vn eu en;omega
  have B:0 <= v:=by clear*-vn ii iv vn eu en;omega
  have W:i+v <= 1:=by clear*-iv ii iv vn eu en;omega
  have G:e <= 1:=by clear*-eu ii iv vn eu en;omega
  have c:0 <= r:=by clear*-rn ii iv vn eu en;omega
  have f:0 <= k+i:=by clear*-ki ii iv vn eu en;omega
  have C:4*v-3*i <= 2*k-w:=by clear*-so bn ii iv vn eu en;omega
  have H:0 <= cash:=by clear*-pos ii iv vn eu en;omega
  have K:2 <= ((2:ℤ)^l)/\((2:ℤ)^l) <= 2:=by clear*-lh ii iv vn eu en;omega
  have L:r-e <= 2*((r-e)/2)/\2*((r-e)/2) <= r-e:=by clear*-er ii iv vn eu en;omega
  have M:8*((2:ℤ)^l) <= g:=by clear*-upp ii iv vn eu en;omega
  have N:k <= r-w/\r-w <= k:=by clear*-kn ii iv vn eu en;omega
  have A:g-((2:ℤ)^l*D) <= r+i:=by clear*-lg ii iv vn eu en;omega
  have O:g-((2:ℤ)^l*D) <= 2*((g-(2:ℤ)^l*D)/2)/\2*((g-(2:ℤ)^l*D)/2) <= g-((2:ℤ)^l*D):=by clear*-ds gd ii iv vn eu en;omega
  by_contra! hn
  have P:1+(4245)*k+(6441)*r+(-3179)*e+(-130)*w+(-6426)*g+(10005)*i+(2)*v+(6429)*((2:ℤ)^l*D)+(1094)*cash <= 0:=by clear*-hn;omega
  obtain Q|Q:=lt_or_ge ((r-e)/2) 0
  ·exact δc 2 Q L.1 G c
  ·obtain E|E:=lt_or_ge ((g-(2:ℤ)^l*D)/2) 1
   ·linarith only[P,Q,E,V,B,K,L,M,A,O,f,C,H]
   ·obtain S|S:=lt_or_ge k 0
    ·linarith only[E,S,B,W,N,A,O,C]
    ·obtain F|F:=lt_or_ge i 1
     ·obtain U|U:=lt_or_ge e 1
      ·linarith only[P,E,F,U,B,K,M,N,A,O,C,H]
      ·obtain T|T:=lt_or_ge ((r-e)/2) 1
       ·linarith only[E,F,T,L,A,O,G]
       ·linarith only[P,F,T,B,K,L,M,N,A,G,C,H]
     ·linarith only[P,S,F,B,K,M,N,A,G,C,H]
 ·have U:0 <= i:=by clear*-ii ii iv vn eu en;omega
  have E:0 <= v:=by clear*-vn ii iv vn eu en;omega
  have s:i+v <= 1:=by clear*-iv ii iv vn eu en;omega
  have x:0 <= e:=by clear*-en ii iv vn eu en;omega
  have K:e <= 1:=by clear*-eu ii iv vn eu en;omega
  have M:4*v-3*i <= 2*k-w:=by clear*-so bn ii iv vn eu en;omega
  have N:0 <= cash:=by clear*-pos ii iv vn eu en;omega
  have F:0 <= a:=by clear*-an ii iv vn eu en;omega
  have S:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=by clear*-lo ii iv vn eu en;omega
  have G:2 <= ((2:ℤ)^l)/\((2:ℤ)^l) <= 2:=by clear*-lh ii iv vn eu en;omega
  have L:r-e <= 2*((r-e)/2)/\2*((r-e)/2) <= r-e:=by clear*-er ii iv vn eu en;omega
  have f:k-r+w <= 2*((k-r+w)/2)/\2*((k-r+w)/2) <= k-r+w:=by clear*-td ii iv vn eu en;omega
  have O:g <= 8*2*(g/16)/\8*2*(g/16) <= g:=by clear*-gd ii iv vn eu en;omega
  have W:8*((2:ℤ)^l) <= g:=by clear*-upp ii iv vn eu en;omega
  have H:w <= 2*g+a-r/\2*g+a-r <= w:=by clear*-wm ii iv vn eu en;omega
  have q:w <= 2*r+i-4*v:=by clear*-wv ii iv vn eu en;omega
  have V:5*w <= 4*g+4*r-2*e+5*i+2:=by clear*-wp ii iv vn eu en;omega
  have P:0 <= ((2:ℤ)^l*D)\/k-r+w-2 <= 2*2*((k-r+w-2)/4)/\2*2*((k-r+w-2)/4) <= k-r+w-2:=by clear*-parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have Q:1+(4245)*k+(6441)*r+(-3179)*e+(-130)*w+(-6426)*g+(10005)*i+(2)*v+(6429)*((2:ℤ)^l*D)+(1094)*cash <= 0:=by clear*-hn;omega
  obtain P|P:=P
  ·linarith only[Q,U,E,F,G,W,H,V,P,K,M,N]
  ·obtain c|c:=lt_or_ge ((k-r+w)/2) 11
   ·obtain A|A:=lt_or_ge ((k-r+w-2)/4) 5
    ·obtain B|B:=lt_or_ge e 1
     ·linarith only[Q,A,B,U,E,F,S,G,W,H,P,M,N]
     ·obtain C|C:=lt_or_ge ((r-e)/2) 6
      ·linarith only[A,C,E,F,G,L,W,s,H,P,K,M]
      ·linarith only[Q,A,C,U,E,F,S,G,L,H,P,K,M,N]
    ·linarith only[c,A,f,P]
   ·obtain A|A:=lt_or_ge i 1
    ·obtain B|B:=lt_or_ge ((r-e)/2) 6
     ·obtain C|C:=lt_or_ge e 1
      ·linarith only[A,B,C,E,F,G,L,W,H,q]
      ·obtain m|m:=lt_or_ge ((r-e)/2) 5
       ·linarith only[A,m,F,G,L,W,H,V,K]
       ·obtain o|o:=lt_or_ge k 12
        ·obtain T|T:=lt_or_ge (g/16) 2
         ·linarith only[c,A,C,m,o,T,L,f,O,V]
         ·linarith only[A,B,o,T,E,F,L,O,H,K,M]
        ·obtain T|T:=lt_or_ge (g/16) 2
         ·linarith only[Q,C,m,o,T,U,E,S,G,L,O,V,N]
         ·linarith only[A,B,T,F,L,O,H,V,K]
     ·obtain C|C:=lt_or_ge (g/16) 2
      ·linarith only[Q,c,B,C,U,E,S,G,L,f,O,x,M,N]
      ·linarith only[Q,C,U,E,F,S,G,O,H,V,K,M,N]
    ·obtain B|B:=lt_or_ge (g/16) 2
     ·linarith only[Q,c,A,B,E,F,S,G,f,O,H,q,K,N]
     ·linarith only[Q,A,B,E,F,S,G,O,H,q,K,M,N]
set_option maxHeartbeats 14000000
def qyW:ueU:=⟨21,104,-99,20,-99,102,-99,100,100⟩
theorem jn0 {j l:ℕ} (lj:l+3 <= j) (hl:l=7):qyW.zDW 11 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor _bonus
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:128∣(2:ℤ)^l:=show (2:ℤ)^7∣2^l from pow_dvd_pow _ (by omega)
 have hh75:2∣(2:ℤ)^l:=dvd_trans (by decide:(2:ℤ)∣128) pd
 have gd:1024∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g-> 8*(2:ℤ)^l <= g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(2:ℤ)^l=128:=by rw[hl];decide
 have parity (hn:(2:ℤ)^l*D<0):=(ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [ueU.value,qyW,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false,if_false]
  have N:0 <= i:=by clear*-ii ii iv vn eu en;omega
  have m:0 <= v:=by clear*-vn ii iv vn eu en;omega
  have Q:i+v <= 1:=by clear*-iv ii iv vn eu en;omega
  have S:e <= 1:=by clear*-eu ii iv vn eu en;omega
  have K:0 <= r:=by clear*-rn ii iv vn eu en;omega
  have f:0 <= k+i:=by clear*-ki ii iv vn eu en;omega
  have L:4*v-3*i <= 2*k-w:=by clear*-so bn ii iv vn eu en;omega
  have V:8*k-4*w-34-31*i <= cash:=by clear*-floor ii iv vn eu en;omega
  have F:0 <= cash:=by clear*-pos ii iv vn eu en;omega
  have O:128 <= ((2:ℤ)^l)/\((2:ℤ)^l) <= 128:=by clear*-lh ii iv vn eu en;omega
  have T:r-e <= 2*((r-e)/2)/\2*((r-e)/2) <= r-e:=by clear*-er ii iv vn eu en;omega
  have A:k-r+w <= -((2:ℤ)^l)\/((2:ℤ)^l) <= k-r+w\/k-r+w <= 0/\0 <= k-r+w:=by clear*-stp ii iv vn eu en;omega
  have C:g <= 0/\0 <= g:=by clear*-g0 ii iv vn eu en;omega
  have W:w <= r+i:=by clear*-wi ii iv vn eu en;omega
  have H:0 <= w∨-w <= k:=by clear*-zero ii iv vn eu en;omega
  have M:v <= 0\/2 <= r/\w <= 0:=by clear*-z3 ii iv vn eu en;omega
  have B:i+v <= 0\/e <= 0:=by clear*-nd ii iv vn eu en;omega
  have G:r-k-w <= ((2:ℤ)^l*D)\/k-r+w <= ((2:ℤ)^l*D):=by clear*-zl ii iv vn eu en;omega
  have U:0 <= ((2:ℤ)^l*D)\/k-r+w-128 <= 2*128*((k-r+w-128)/256)/\2*128*((k-r+w-128)/256) <= k-r+w-128:=by clear*-parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have E:1+(21)*k+(104)*r+(-99)*e+(20)*w+(-99)*g+(102)*i+(-99)*v+(100)*((2:ℤ)^l*D)+(100)*0+(11)*cash <= 0:=by clear*-hn g0;omega
  obtain U|U:=U
  ·obtain H|H:=H
   ·obtain B|B:=B
    ·obtain P|P:=lt_or_ge ((r-e)/2) 0
     ·exact δc 2 P T.1 S K
     ·exact δn 2 E T.2 W L F H B N C.1 U P
    ·obtain A|A|A:=A
     ·linarith only[E,O,A,C,Q,H,B,U,f,L,F]
     ·linarith only[E,O,A,C,Q,W,B,U,K,V,F]
     ·linarith only[E,N,A,C,H,B,U,K,L,F]
   ·obtain B|B:=B
    ·obtain P|P:=lt_or_ge ((r-e)/2) 0
     ·exact δc 2 P T.1 S K
     ·linarith only[E,P,N,T,C,H,B,U,K,L,F]
    ·obtain M|M:=M
     ·linarith only[E,N,C,H,M,B,U,K,L,F]
     ·linarith only[E,N,C,Q,H,M,B,U,L,F]
  ·obtain G|G:=G
   ·obtain B|B:=B
    ·obtain P|P:=lt_or_ge ((r-e)/2) 0
     ·exact δc 2 P T.1 S K
     ·obtain A|A|A:=A
      ·linarith only[E,O,A,C,B,G,S,K,f,V,F]
      ·exact δt 0 E V G A O.1 W T.2 S C.1 P B m
      ·linarith only[E,P,N,T,A,C,B,G,K,L,F]
    ·obtain A|A|A:=A
     ·linarith only[E,O,A,C,Q,B,G,K,f,V,F]
     ·exact δn 4 E V G A O.1 C.1 B W K Q m
     ·obtain M|M:=M
      ·linarith only[E,N,A,C,W,M,B,G,K,F]
      ·linarith only[E,N,A,C,Q,M,B,G,L,F]
   ·obtain H|H:=H
    ·obtain B|B:=B
     ·obtain c|c:=lt_or_ge ((r-e)/2) 0
      ·exact δc 2 c T.1 S K
      ·obtain A|A|A:=A
       ·linarith only[E,O,A,C,H,B,G,S,f,L,F]
       ·exact δn 3 E V G A W B F O.1 C.1 S K
       ·exact δn 1 E T.2 G A.2 L F H B N C.1 c
     ·obtain A|A|A:=A
      ·linarith only[E,O,A,C,Q,H,B,G,f,L,F]
      ·linarith only[E,O,A,C,Q,W,B,G,K,V,F]
      ·linarith only[E,A,C,H,B,G,K,f,L,F]
    ·obtain B|B:=B
     ·obtain c|c:=lt_or_ge ((r-e)/2) 0
      ·exact δc 2 c T.1 S K
      ·obtain A|A|A:=A
       ·linarith only[E,N,O,A,C,H,B,G,S,L,F]
       ·exact δn 3 E V G A W B F O.1 C.1 S K
       ·linarith only[E,c,N,T,A,C,H,B,G,L,F]
     ·obtain M|M:=M
      ·linarith only[E,N,C,H,M,B,G,K,L,F]
      ·obtain A|A|A:=A
       ·linarith only[E,N,O,A,C,Q,H,B,G,L,F]
       ·exact δn 0 E Q V F C.1 G A M.2 B O.1 M.1
       ·linarith only[E,N,A,C,Q,M,B,G,L,F]
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have S:0 <= i:=by clear*-ii ii iv vn eu en;omega
  have L:0 <= v:=by clear*-vn ii iv vn eu en;omega
  have B:i+v <= 1:=by clear*-iv ii iv vn eu en;omega
  have M:0 <= e:=by clear*-en ii iv vn eu en;omega
  have N:0 <= k+i:=by clear*-ki ii iv vn eu en;omega
  have O:4*v-3*i <= 2*k-w:=by clear*-so bn ii iv vn eu en;omega
  have C:8*k-4*w-34-31*i <= cash:=by clear*-floor ii iv vn eu en;omega
  have E:0 <= cash:=by clear*-pos ii iv vn eu en;omega
  have F:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=by clear*-lo ii iv vn eu en;omega
  have G:128 <= ((2:ℤ)^l)/\((2:ℤ)^l) <= 128:=by clear*-lh ii iv vn eu en;omega
  have H:8*((2:ℤ)^l) <= g:=by clear*-upp ii iv vn eu en;omega
  have P:v <= e:=by clear*-ve ii iv vn eu en;omega
  have Q:g <= r:=by clear*-gr ii iv vn eu en;omega
  have A:5*g <= 4*r\/2*g <= w+r:=by clear*-fd ii iv vn eu en;omega
  by_contra! hn
  have K:1+(21)*k+(104)*r+(-99)*e+(20)*w+(-99)*g+(102)*i+(-99)*v+(100)*((2:ℤ)^l*D)+(100)*e+(11)*cash <= 0:=by clear*-hn;omega
  obtain A|A:=A
  ·exact δn 5 K M C E N B L A H F G.1
  ·linarith only[K,F,G,H,B,P,Q,A,O,C,E]
 ·have O:0 <= i:=by clear*-ii ii iv vn eu en;omega
  have A:i+v <= 1:=by clear*-iv ii iv vn eu en;omega
  have B:0 <= r:=by clear*-rn ii iv vn eu en;omega
  have C:4*v-3*i <= 2*k-w:=by clear*-so bn ii iv vn eu en;omega
  have E:8*k-4*w-34-31*i <= cash:=by clear*-floor ii iv vn eu en;omega
  have F:0 <= cash:=by clear*-pos ii iv vn eu en;omega
  have G:128 <= ((2:ℤ)^l)/\((2:ℤ)^l) <= 128:=by clear*-lh ii iv vn eu en;omega
  have H:8*((2:ℤ)^l) <= g:=by clear*-upp ii iv vn eu en;omega
  have K:v <= e:=by clear*-ve ii iv vn eu en;omega
  have L:k <= r-w/\r-w <= k:=by clear*-kn ii iv vn eu en;omega
  have M:g-((2:ℤ)^l*D) <= r+i:=by clear*-lg ii iv vn eu en;omega
  by_contra! hn
  have N:1+(21)*k+(104)*r+(-99)*e+(20)*w+(-99)*g+(102)*i+(-99)*v+(100)*((2:ℤ)^l*D)+(100)*e+(11)*cash <= 0:=by clear*-hn;omega
  linarith only[N,G,H,A,K,L,M,B,C,E,F]
 ·have E:0 <= i:=by clear*-ii ii iv vn eu en;omega
  have S:0 <= v:=by clear*-vn ii iv vn eu en;omega
  have W:i+v <= 1:=by clear*-iv ii iv vn eu en;omega
  have F:0 <= e:=by clear*-en ii iv vn eu en;omega
  have G:4*v-3*i <= 2*k-w:=by clear*-so bn ii iv vn eu en;omega
  have c:8*k-4*w-34-31*i <= cash:=by clear*-floor ii iv vn eu en;omega
  have H:0 <= cash:=by clear*-pos ii iv vn eu en;omega
  have K:0 <= a:=by clear*-an ii iv vn eu en;omega
  have L:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=by clear*-lo ii iv vn eu en;omega
  have A:128 <= ((2:ℤ)^l)/\((2:ℤ)^l) <= 128:=by clear*-lh ii iv vn eu en;omega
  have T:k-r+w <= 128*((k-r+w)/128)/\128*((k-r+w)/128) <= k-r+w:=by clear*-td ii iv vn eu en;omega
  have U:g <= 8*128*(g/1024)/\8*128*(g/1024) <= g:=by clear*-gd ii iv vn eu en;omega
  have V:8*((2:ℤ)^l) <= g:=by clear*-upp ii iv vn eu en;omega
  have f:v <= e:=by clear*-ve ii iv vn eu en;omega
  have M:w <= 2*g+a-r/\2*g+a-r <= w:=by clear*-wm ii iv vn eu en;omega
  have N:w <= 2*r+i-4*v:=by clear*-wv ii iv vn eu en;omega
  have O:5*w <= 4*g+4*r-2*e+5*i+2:=by clear*-wp ii iv vn eu en;omega
  have B:0 <= ((2:ℤ)^l*D)\/k-r+w-128 <= 2*128*((k-r+w-128)/256)/\2*128*((k-r+w-128)/256) <= k-r+w-128:=by clear*-parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have C:1+(21)*k+(104)*r+(-99)*e+(20)*w+(-99)*g+(102)*i+(-99)*v+(100)*((2:ℤ)^l*D)+(100)*e+(11)*cash <= 0:=by clear*-hn;omega
  obtain B|B:=B
  ·linarith only[C,E,K,A,V,f,M,N,O,B,G,H]
  ·obtain P|P:=lt_or_ge ((k-r+w)/128) 11
   ·linarith only[C,P,E,S,K,L,A,T,V,M,F,G,H]
   ·obtain Q|Q:=lt_or_ge (g/1024) 2
    ·linarith only[C,P,Q,S,L,A,T,U,W,N,O,F,c]
    ·linarith only[C,Q,E,K,L,A,U,M,N,O,F,G,H]
def qAF:ueU:=⟨762,3469,-4224,761,-3464,10002,-3459,3464,0⟩
theorem joI {j l:ℕ} (lj:l+3 <= j) (hl:4 <= l):qAF.zDW 652 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor _bonus
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:16∣(2:ℤ)^l:=show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)
 have hh75:2∣(2:ℤ)^l:=dvd_trans (by decide:(2:ℤ)∣16) pd
 have gd:128∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g-> 8*(2:ℤ)^l <= g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(16:ℤ) <= 2^l:=show (2:ℤ)^4 <= 2^l from pow_le_pow_right₀ (by decide) hl
 have parity (hn:(2:ℤ)^l*D<0):=(ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [ueU.value,qAF,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false,if_false]
  have K:0 <= i:=by clear*-ii ii iv vn eu en;omega
  have o:0 <= v:=by clear*-vn ii iv vn eu en;omega
  have y:i+v <= 1:=by clear*-iv ii iv vn eu en;omega
  have N:e <= 1:=by clear*-eu ii iv vn eu en;omega
  have S:0 <= r:=by clear*-rn ii iv vn eu en;omega
  have s:0 <= k+i:=by clear*-ki ii iv vn eu en;omega
  have L:4*v-3*i <= 2*k-w:=by clear*-so bn ii iv vn eu en;omega
  have V:8*k-4*w-34-31*i <= cash:=by clear*-floor ii iv vn eu en;omega
  have G:0 <= cash:=by clear*-pos ii iv vn eu en;omega
  have xb:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=by clear*-lo ii iv vn eu en;omega
  have M:16 <= ((2:ℤ)^l):=by clear*-lh ii iv vn eu en;omega
  have P:r-e <= 2*((r-e)/2)/\2*((r-e)/2) <= r-e:=by clear*-er ii iv vn eu en;omega
  have A:k-r+w <= -((2:ℤ)^l)\/((2:ℤ)^l) <= k-r+w\/k-r+w <= 0/\0 <= k-r+w:=by clear*-stp ii iv vn eu en;omega
  have O:0 <= ((2:ℤ)^l*D)\/k-r+w <= -3*((2:ℤ)^l)\/3*((2:ℤ)^l) <= k-r+w\/k-r+w <= ((2:ℤ)^l)/\((2:ℤ)^l) <= k-r+w\/k-r+w <= -((2:ℤ)^l)∧-((2:ℤ)^l) <= k-r+w:=by clear*-mov ii iv vn eu en;omega
  have F:g <= 0/\0 <= g:=by clear*-g0 ii iv vn eu en;omega
  have q:w <= r+i:=by clear*-wi ii iv vn eu en;omega
  have H:0 <= w∨-w <= k:=by clear*-zero ii iv vn eu en;omega
  have T:v <= 0\/2 <= r/\w <= 0:=by clear*-z3 ii iv vn eu en;omega
  have x:v <= 0\/0 <= w\/1-w <= k:=by clear*-z3 ii iv vn eu en;omega
  have B:i+v <= 0\/e <= 0:=by clear*-nd ii iv vn eu en;omega
  have E:r-k-w <= ((2:ℤ)^l*D)\/k-r+w <= ((2:ℤ)^l*D):=by clear*-zl ii iv vn eu en;omega
  have xc:g-((2:ℤ)^l*D) <= 16*((g-(2:ℤ)^l*D)/16)/\16*((g-(2:ℤ)^l*D)/16) <= g-((2:ℤ)^l*D):=by clear*-ds gd ii iv vn eu en;omega
  have xa:r-((2:ℤ)^l)-e <= 2*((r-(2:ℤ)^l-e)/2)/\2*((r-(2:ℤ)^l-e)/2) <= r-((2:ℤ)^l)-e:=by clear*-er hh75 ii iv vn eu en;omega
  by_contra! hn
  have C:1+(762)*k+(3469)*r+(-4224)*e+(761)*w+(-3464)*g+(10002)*i+(-3459)*v+(3464)*((2:ℤ)^l*D)+(652)*cash <= 0:=by clear*-hn g0;omega
  obtain H|H:=H
  ·obtain E|E:=E
   ·obtain B|B:=B
    ·obtain Q|Q:=lt_or_ge ((r-e)/2) 0
     ·exact δc 2 Q P.1 N S
     ·obtain A|A|A:=A
      ·exact δo 24 C L G F.1 E A s K M H N
      ·exact δt 12 C V E A q P.2 Q M F.1 N B o
      ·linarith only[C,Q,K,P,A,F,H,B,E,L,G]
    ·obtain A|A|A:=A
     ·exact δo 23 C L G F.1 E A s K M H B
     ·exact δo 27 C V E A q S M F.1 B y o
     ·linarith only[C,K,A,F,H,B,E,S,L,G]
   ·obtain B|B:=B
    ·obtain Q|Q:=lt_or_ge ((r-e)/2) 0
     ·exact δc 2 Q P.1 N S
     ·obtain A|A|A:=A
      ·obtain W|W:=lt_or_ge ((r-e)/2) 8
       ·exact δj 2 W P.1 A s B o M H N
       ·obtain U|U:=lt_or_ge e 1
        ·linarith only[C,U,K,M,A,F,H,E,s,L,G]
        ·obtain O|O|O|O|O:=O
         ·exact δt 11 C L A M G P.2 N O F.1 H W K
         ·exact δo 22 C L G xb O F.1 s K M H N
         ·exact δd 3 M A O
         ·exact δd 4 M A O.2
         ·obtain f|f:=lt_or_ge k 1
          ·obtain m|m:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 1
           ·exact δt 14 C xc.1 L f P.2 N G H W K m
           ·obtain c|c:=lt_or_ge ((r-(2:ℤ)^l-e)/2) 0
            ·exact δi 25 c xa.1 A s B o H N
            ·exact δh 4 c xa.2 O.2 U L f B o
          ·exact δo 21 C P.2 W E G F.1 B f H N K
      ·exact δo 26 C V B q E A G S F.1 N M
      ·linarith only[C,Q,K,P,A,F,H,B,E,L,G]
    ·linarith only[C,K,F,H,B,E,S,s,L,G]
  ·obtain E|E:=E
   ·obtain B|B:=B
    ·obtain Q|Q:=lt_or_ge ((r-e)/2) 0
     ·exact δc 2 Q P.1 N S
     ·obtain A|A|A:=A
      ·linarith only[C,K,M,A,F,H,E,N,L,V,G]
      ·exact δt 12 C V E A q P.2 Q M F.1 N B o
      ·linarith only[C,Q,K,P,A,F,B,E,S,L,G]
    ·obtain A|A|A:=A
     ·linarith only[C,K,M,A,F,H,B,E,L,V,G]
     ·exact δo 27 C V E A q S M F.1 B y o
     ·obtain T|T:=T
      ·linarith only[C,K,A,F,q,T,B,E,S,G]
      ·linarith only[C,K,A,F,y,T,B,E,L,G]
   ·obtain B|B:=B
    ·obtain Q|Q:=lt_or_ge ((r-e)/2) 0
     ·exact δc 2 Q P.1 N S
     ·obtain A|A|A:=A
      ·obtain W|W:=lt_or_ge e 1
       ·linarith only[C,W,K,M,A,F,H,B,E,L,G]
       ·obtain U|U:=lt_or_ge ((r-e)/2) 8
        ·exact δf 14 U P.1 A H M N
        ·obtain O|O|O|O|O:=O
         ·linarith only[C,U,K,P,O,F,H,B,N,L,G]
         ·linarith only[C,K,xb,M,O,F,H,N,L,V,G]
         ·exact δd 3 M A O
         ·exact δd 4 M A O.2
         ·obtain f|f:=lt_or_ge k 1
          ·obtain m|m:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 1
           ·exact δt 13 C xc.1 P.2 N L G H f U K m
           ·obtain c|c:=lt_or_ge ((r-(2:ℤ)^l-e)/2) 0
            ·exact δf 9 c xa.1 A H N
            ·exact δh 4 c xa.2 O.2 W L f B o
          ·obtain m|m:=lt_or_ge w 0
           ·obtain c|c:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 1
            ·linarith only[C,c,U,K,P,H,B,xc,N,L,G]
            ·obtain xd|xd:=lt_or_ge ((r-(2:ℤ)^l-e)/2) 0
             ·exact δf 9 xd xa.1 A H N
             ·linarith only[C,xd,W,U,m,K,xb,P,O,F,B,xa,G]
           ·exact δo 21 C P.2 U E G F.1 B f m N K
      ·exact δo 26 C V B q E A G S F.1 N M
      ·linarith only[C,Q,K,P,A,F,H,B,E,L,G]
    ·obtain T|T:=T
     ·linarith only[C,K,F,H,T,B,E,S,L,G]
     ·obtain A|A|A:=A
      ·obtain x|x|x:=x
       ·linarith only[C,K,M,A,F,H,x,B,E,L,G]
       ·linarith only[C,K,M,A,F,H,x,B,E,L,G]
       ·linarith only[C,K,M,A,F,y,x,B,E,L,G]
      ·linarith only[C,M,A,F,y,q,T,B,E,V,G]
      ·linarith only[C,K,A,F,y,T,B,E,L,G]
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have M:0 <= i:=by clear*-ii ii iv vn eu en;omega
  have N:i+v <= 1:=by clear*-iv ii iv vn eu en;omega
  have B:e <= 1:=by clear*-eu ii iv vn eu en;omega
  have O:0 <= k+i:=by clear*-ki ii iv vn eu en;omega
  have C:4*v-3*i <= 2*k-w:=by clear*-so bn ii iv vn eu en;omega
  have E:8*k-4*w-34-31*i <= cash:=by clear*-floor ii iv vn eu en;omega
  have F:0 <= cash:=by clear*-pos ii iv vn eu en;omega
  have G:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=by clear*-lo ii iv vn eu en;omega
  have H:16 <= ((2:ℤ)^l):=by clear*-lh ii iv vn eu en;omega
  have K:8*((2:ℤ)^l) <= g:=by clear*-upp ii iv vn eu en;omega
  have P:g <= r:=by clear*-gr ii iv vn eu en;omega
  have A:5*g <= 4*r\/2*g <= w+r:=by clear*-fd ii iv vn eu en;omega
  by_contra! hn
  have L:1+(762)*k+(3469)*r+(-4224)*e+(761)*w+(-3464)*g+(10002)*i+(-3459)*v+(3464)*((2:ℤ)^l*D)+(652)*cash <= 0:=by clear*-hn;omega
  obtain A|A:=A
  ·linarith only[L,G,H,K,N,A,B,O,C,E,F]
  ·exact δo 25 L C E F A P K M G H B
 ·have K:0 <= i:=by clear*-ii ii iv vn eu en;omega
  have c:0 <= v:=by clear*-vn ii iv vn eu en;omega
  have U:i+v <= 1:=by clear*-iv ii iv vn eu en;omega
  have O:e <= 1:=by clear*-eu ii iv vn eu en;omega
  have V:0 <= r:=by clear*-rn ii iv vn eu en;omega
  have E:4*v-3*i <= 2*k-w:=by clear*-so bn ii iv vn eu en;omega
  have F:0 <= cash:=by clear*-pos ii iv vn eu en;omega
  have M:r-e <= 2*((r-e)/2)/\2*((r-e)/2) <= r-e:=by clear*-er ii iv vn eu en;omega
  have W:v <= e:=by clear*-ve ii iv vn eu en;omega
  have A:k <= r-w/\r-w <= k:=by clear*-kn ii iv vn eu en;omega
  have P:g-((2:ℤ)^l*D) <= r+i:=by clear*-lg ii iv vn eu en;omega
  have L:v <= 0\/2 <= r:=by clear*-vr ii iv vn eu en;omega
  have Q:g-((2:ℤ)^l*D) <= 16*((g-(2:ℤ)^l*D)/16)/\16*((g-(2:ℤ)^l*D)/16) <= g-((2:ℤ)^l*D):=by clear*-ds gd ii iv vn eu en;omega
  by_contra! hn
  have G:1+(762)*k+(3469)*r+(-4224)*e+(761)*w+(-3464)*g+(10002)*i+(-3459)*v+(3464)*((2:ℤ)^l*D)+(652)*cash <= 0:=by clear*-hn;omega
  obtain S|S:=lt_or_ge i 1
  ·obtain T|T:=lt_or_ge ((r-e)/2) 0
   ·exact δc 2 T M.1 O V
   ·obtain L|L:=L
    ·obtain C|C:=lt_or_ge e 1
     ·linarith only[G,C,K,A,P,L,V,E,F]
     ·obtain H|H:=lt_or_ge k 1
      ·linarith only[S,T,C,H,c,M,A,E]
      ·obtain B|B:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 1
       ·linarith only[G,T,C,H,B,K,M,A,L,Q,F]
       ·linarith only[G,B,K,A,P,L,Q,O,E,F]
    ·obtain C|C:=lt_or_ge ((r-e)/2) 1
     ·exact δc 3 C M.1 L O
     ·obtain H|H:=lt_or_ge v 1
      ·obtain B|B:=lt_or_ge e 1
       ·linarith only[G,H,B,K,A,P,L,E,F]
       ·obtain N|N:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 1
        ·linarith only[G,C,H,B,N,K,M,A,Q,E,F]
        ·linarith only[G,H,N,K,A,P,Q,O,E,F]
      ·obtain B|B:=lt_or_ge k 3
       ·exact δg 5 S E A.2 M.2 W C B H
       ·obtain N|N:=lt_or_ge ((g-(2:ℤ)^l*D)/16) 1
        ·linarith only[G,C,B,N,K,M,U,W,A,Q,F]
        ·linarith only[G,N,K,U,A,P,Q,O,E,F]
  ·linarith only[G,S,U,A,P,O,V,E,F]
 ·have step2:0 <= (2:ℤ)^l*D\/k-r+w <= 1*(2:ℤ)^l\/3*(2:ℤ)^l <= k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain ⟨p,hp'⟩:=parity ngt
    rcases lt_or_ge p 1 with pp|pp
    ·right;left;have mul:=mul_le_mul_of_nonneg_left (show p <= 0 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have step4:0 <= (2:ℤ)^l*D\/k-r+w <= 3*(2:ℤ)^l\/5*(2:ℤ)^l <= k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain ⟨p,hp'⟩:=parity ngt
    rcases lt_or_ge p 2 with pp|pp
    ·right;left;have mul:=mul_le_mul_of_nonneg_left (show p <= 1 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have step6:0 <= (2:ℤ)^l*D\/k-r+w <= 5*(2:ℤ)^l\/7*(2:ℤ)^l <= k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain ⟨p,hp'⟩:=parity ngt
    rcases lt_or_ge p 3 with pp|pp
    ·right;left;have mul:=mul_le_mul_of_nonneg_left (show p <= 2 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have step8:0 <= (2:ℤ)^l*D\/k-r+w <= 7*(2:ℤ)^l\/9*(2:ℤ)^l <= k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain ⟨p,hp'⟩:=parity ngt
    rcases lt_or_ge p 4 with pp|pp
    ·right;left;have mul:=mul_le_mul_of_nonneg_left (show p <= 3 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have step10:0 <= (2:ℤ)^l*D\/k-r+w <= 9*(2:ℤ)^l\/11*(2:ℤ)^l <= k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain ⟨p,hp'⟩:=parity ngt
    rcases lt_or_ge p 5 with pp|pp
    ·right;left;have mul:=mul_le_mul_of_nonneg_left (show p <= 4 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have step12:0 <= (2:ℤ)^l*D\/k-r+w <= 11*(2:ℤ)^l\/13*(2:ℤ)^l <= k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain ⟨p,hp'⟩:=parity ngt
    rcases lt_or_ge p 6 with pp|pp
    ·right;left;have mul:=mul_le_mul_of_nonneg_left (show p <= 5 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have step14:0 <= (2:ℤ)^l*D\/k-r+w <= 13*(2:ℤ)^l\/15*(2:ℤ)^l <= k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain ⟨p,hp'⟩:=parity ngt
    rcases lt_or_ge p 7 with pp|pp
    ·right;left;have mul:=mul_le_mul_of_nonneg_left (show p <= 6 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have step16:0 <= (2:ℤ)^l*D\/k-r+w <= 15*(2:ℤ)^l\/17*(2:ℤ)^l <= k-r+w:=by
    rcases le_or_gt 0 ((2:ℤ)^l*D) with ok|ngt
    ·exact Or.inl ok
    obtain ⟨p,hp'⟩:=parity ngt
    rcases lt_or_ge p 8 with pp|pp
    ·right;left;have mul:=mul_le_mul_of_nonneg_left (show p <= 7 by omega) hp.le
     linarith only[hp',mul]
    ·right;right;have mul:=mul_le_mul_of_nonneg_left pp hp.le
     linarith only[hp',mul]
  have gap75:g <= 8*(2:ℤ)^l\/16*(2:ℤ)^l <= g:=by
    rcases le_or_gt g (8*(2:ℤ)^l) with e0|e0
    ·exact Or.inl e0
    right
    have v75:=Int.le_of_dvd (sub_pos.mpr e0) (dvd_sub gg dvd_rfl)
    omega
  have W:0 <= i:=by clear*-ii ii iv vn eu en;omega
  have o:0 <= v:=by clear*-vn ii iv vn eu en;omega
  have q:i+v <= 1:=by clear*-iv ii iv vn eu en;omega
  have x:0 <= e:=by clear*-en ii iv vn eu en;omega
  have E:e <= 1:=by clear*-eu ii iv vn eu en;omega
  have U:4*v-3*i <= 2*k-w:=by clear*-so bn ii iv vn eu en;omega
  have Q:8*k-4*w-34-31*i <= cash:=by clear*-floor ii iv vn eu en;omega
  have S:0 <= cash:=by clear*-pos ii iv vn eu en;omega
  have L:0 <= a:=by clear*-an ii iv vn eu en;omega
  have F:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=by clear*-lo ii iv vn eu en;omega
  have T:16 <= ((2:ℤ)^l):=by clear*-lh ii iv vn eu en;omega
  have c:r-e <= 2*((r-e)/2)/\2*((r-e)/2) <= r-e:=by clear*-er ii iv vn eu en;omega
  have O:g <= 8*16*(g/128)/\8*16*(g/128) <= g:=by clear*-gd ii iv vn eu en;omega
  have f:8*((2:ℤ)^l) <= g:=by clear*-upp ii iv vn eu en;omega
  have s:v <= e:=by clear*-ve ii iv vn eu en;omega
  have G:w <= 2*g+a-r/\2*g+a-r <= w:=by clear*-wm ii iv vn eu en;omega
  have M:w <= 2*r+i-4*v:=by clear*-wv ii iv vn eu en;omega
  have H:5*w <= 4*g+4*r-2*e+5*i+2:=by clear*-wp ii iv vn eu en;omega
  have P:v <= 0\/a <= 1/\1 <= a:=by clear*-va ii iv vn eu en;omega
  have B:0 <= ((2:ℤ)^l*D)\/k-r+w <= 9*((2:ℤ)^l)\/11*((2:ℤ)^l) <= k-r+w:=by clear*-step10 ii iv vn eu en;omega
  have A:g <= 8*((2:ℤ)^l)\/16*((2:ℤ)^l) <= g:=by clear*-gap75 ii iv vn eu en;omega
  by_contra! hn
  have C:1+(762)*k+(3469)*r+(-4224)*e+(761)*w+(-3464)*g+(10002)*i+(-3459)*v+(3464)*((2:ℤ)^l*D)+(652)*cash <= 0:=by clear*-hn;omega
  obtain B|B|B:=B
  ·linarith only[C,W,L,T,f,G,M,H,B,E,U,S]
  ·linarith only[C,W,L,F,T,f,q,G,B,E,U,S]
  ·obtain K|K:=lt_or_ge i 1
   ·obtain V|V:=lt_or_ge ((r-e)/2) 43
    ·linarith only[K,V,L,T,c,f,G,H,E]
    ·obtain A|A:=A
     ·obtain P|P:=P
      ·obtain N|N:=lt_or_ge (g/128) 2
       ·linarith only[C,K,V,N,F,c,O,s,H,P,B,A,Q]
       ·linarith only[C,K,N,L,F,O,G,M,H,B,A,E,Q]
      ·obtain N|N:=lt_or_ge (g/128) 2
       ·linarith only[C,K,V,N,F,c,O,s,G,P,x,B,A,Q]
       ·linarith only[C,K,N,F,O,G,M,H,P,B,A,E,Q]
     ·linarith only[C,W,L,F,T,G,M,H,A,E,U,S]
   ·obtain A|A:=A
    ·obtain m|m:=lt_or_ge (g/128) 2
     ·linarith only[C,K,m,o,L,F,O,G,M,B,A,E,S]
     ·linarith only[C,m,o,F,O,q,M,H,B,A,E,Q]
    ·linarith only[C,K,L,F,T,G,M,H,A,E,U,S]
def qCT:ueU:=⟨363,520,-263,-26,-514,1002,-999,515,0⟩
theorem jEI {j l:ℕ} (lj:l+3 <= j) (hl:l=2):qCT.zDW 22 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor bonus
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:4∣(2:ℤ)^l:=show (2:ℤ)^2∣2^l from pow_dvd_pow _ (by omega)
 have hh75:2∣(2:ℤ)^l:=dvd_trans (by decide:(2:ℤ)∣4) pd
 have gd:32∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g-> 8*(2:ℤ)^l <= g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(2:ℤ)^l=4:=by rw[hl];decide
 have parity (hn:(2:ℤ)^l*D<0):=(ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [ueU.value,qCT,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false,if_false]
  have K:0 <= i:=by clear*-ii ii iv vn eu en;omega
  have c:0 <= v:=by clear*-vn ii iv vn eu en;omega
  have o:i+v <= 1:=by clear*-iv ii iv vn eu en;omega
  have U:e <= 1:=by clear*-eu ii iv vn eu en;omega
  have V:0 <= r:=by clear*-rn ii iv vn eu en;omega
  have s:0 <= k+i:=by clear*-ki ii iv vn eu en;omega
  have W:4*v-3*i <= 2*k-w:=by clear*-so bn ii iv vn eu en;omega
  have q:8*k-4*w-34-31*i <= cash:=by clear*-floor ii iv vn eu en;omega
  have O:0 <= cash:=by clear*-pos ii iv vn eu en;omega
  have Q:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=by clear*-lo ii iv vn eu en;omega
  have E:4 <= ((2:ℤ)^l)/\((2:ℤ)^l) <= 4:=by clear*-lh ii iv vn eu en;omega
  have m:r-e <= 2*((r-e)/2)/\2*((r-e)/2) <= r-e:=by clear*-er ii iv vn eu en;omega
  have C:k-r+w <= -((2:ℤ)^l)\/((2:ℤ)^l) <= k-r+w\/k-r+w <= 0/\0 <= k-r+w:=by clear*-stp ii iv vn eu en;omega
  have F:g <= 0/\0 <= g:=by clear*-g0 ii iv vn eu en;omega
  have M:w <= r+i:=by clear*-wi ii iv vn eu en;omega
  have S:0 <= w∨-w <= k:=by clear*-zero ii iv vn eu en;omega
  have P:v <= 0\/2 <= r/\w <= 0:=by clear*-z3 ii iv vn eu en;omega
  have x:v <= 0\/0 <= w\/1-w <= k:=by clear*-z3 ii iv vn eu en;omega
  have B:i+v <= 0\/e <= 0:=by clear*-nd ii iv vn eu en;omega
  have A:r <= 0\/2 <= r\/w <= 0\/2 <= w\/k <= 1:=by clear*-sh ii iv vn eu en;omega
  have H:r-k-w <= ((2:ℤ)^l*D)\/k-r+w <= ((2:ℤ)^l*D):=by clear*-zl ii iv vn eu en;omega
  have L:k <= 1\/1 <= r\/w <= -1\/1 <= w\/1 <= i\/1 <= v\/4 <= cash:=by clear*-bonus rn g0 ii iv vn eu en;omega
  have N:k <= 1\/1 <= r\/w <= -1\/1 <= w\/1 <= i\/1 <= v\/20*k-43 <= cash:=by clear*-bonus rn g0 ii iv vn eu en;omega
  have T:0 <= ((2:ℤ)^l*D)\/k-r+w-4 <= 2*4*((k-r+w-4)/8)/\2*4*((k-r+w-4)/8) <= k-r+w-4:=by clear*-parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have G:1+(363)*k+(520)*r+(-263)*e+(-26)*w+(-514)*g+(1002)*i+(-999)*v+(515)*((2:ℤ)^l*D)+(22)*cash <= 0:=by clear*-hn g0;omega
  obtain H|H:=H
  ·obtain B|B:=B
   ·obtain S|S:=S
    ·obtain f|f:=lt_or_ge ((r-e)/2) 0
     ·exact δc 2 f m.1 U V
     ·obtain T|T:=T
      ·exact δn 29 G O W S m.2 B V f K F.1 T
      ·obtain C|C|C:=C
       ·linarith only[G,E,C,F,S,B,H,U,s,W,O]
       ·obtain L|L|L|L|L|L|L:=L
        ·exact δf 1 c C M B E.1 L
        ·obtain A|A|A|A|A:=A
         ·exact δa 1 A L
         ·exact δo 3 G O H Q E.2 M A U F.1 B K
         ·exact δo 18 G E.1 C q H U F.1 B A K L
         ·exact δo 4 G O H Q E.2 M A U F.1 B K
         ·exact δf 1 c C M B E.1 A
        ·exact δa 0 S L
        ·obtain A|A|A|A|A:=A
         ·exact δd 0 c B M A L
         ·exact δo 3 G O H Q E.2 M A U F.1 B K
         ·exact δa 1 A L
         ·exact δo 4 G O H Q E.2 M A U F.1 B K
         ·exact δf 1 c C M B E.1 A
        ·exact δb 1 c B L
        ·exact δb 0 K B L
        ·obtain N|N|N|N|N|N|N:=N
         ·exact δf 1 c C M B E.1 N
         ·obtain A|A|A|A|A:=A
          ·exact δa 1 A N
          ·exact δo 10 G L H Q E.2 M A U F.1 B K
          ·exact δo 18 G E.1 C q H U F.1 B A K N
          ·exact δo 11 G L H Q E.2 M A U F.1 B K
          ·exact δf 1 c C M B E.1 A
         ·exact δa 0 S N
         ·obtain A|A|A|A|A:=A
          ·exact δd 0 c B M A N
          ·exact δo 10 G L H Q E.2 M A U F.1 B K
          ·exact δa 1 A N
          ·exact δo 11 G L H Q E.2 M A U F.1 B K
          ·exact δf 1 c C M B E.1 A
         ·exact δb 1 c B N
         ·exact δb 0 K B N
         ·exact δt 10 G N m.2 H C M V E.1 f F.1 B K
       ·exact δo 2 G O W m.2 H C.1 V K S f F.1
    ·obtain f|f:=lt_or_ge ((r-e)/2) 0
     ·exact δc 2 f m.1 U V
     ·obtain T|T:=T
      ·exact δo 19 G S W O m.2 V f F.1 B T K
      ·obtain C|C|C:=C
       ·linarith only[G,K,E,C,F,S,B,H,U,W,O]
       ·obtain L|L|L|L|L|L|L:=L
        ·exact δf 1 c C M B E.1 L
        ·obtain A|A|A|A|A:=A
         ·exact δa 1 A L
         ·exact δo 3 G O H Q E.2 M A U F.1 B K
         ·exact δo 18 G E.1 C q H U F.1 B A K L
         ·exact δo 4 G O H Q E.2 M A U F.1 B K
         ·exact δf 1 c C M B E.1 A
        ·exact δt 9 G E.1 C q H m.2 f F.1 B L V K
        ·obtain A|A|A|A|A:=A
         ·exact δd 0 c B M A L
         ·exact δo 3 G O H Q E.2 M A U F.1 B K
         ·exact δa 1 A L
         ·exact δo 4 G O H Q E.2 M A U F.1 B K
         ·exact δf 1 c C M B E.1 A
        ·exact δb 1 c B L
        ·exact δb 0 K B L
        ·obtain N|N|N|N|N|N|N:=N
         ·exact δf 1 c C M B E.1 N
         ·obtain A|A|A|A|A:=A
          ·exact δa 1 A N
          ·exact δo 10 G L H Q E.2 M A U F.1 B K
          ·exact δo 18 G E.1 C q H U F.1 B A K N
          ·exact δo 11 G L H Q E.2 M A U F.1 B K
          ·exact δf 1 c C M B E.1 A
         ·exact δt 9 G E.1 C q H m.2 f F.1 B N V K
         ·obtain A|A|A|A|A:=A
          ·exact δd 0 c B M A N
          ·exact δo 10 G L H Q E.2 M A U F.1 B K
          ·exact δa 1 A N
          ·exact δo 11 G L H Q E.2 M A U F.1 B K
          ·exact δf 1 c C M B E.1 A
         ·exact δb 1 c B N
         ·exact δb 0 K B N
         ·exact δt 10 G N m.2 H C M V E.1 f F.1 B K
       ·linarith only[G,f,K,m,C,F,B,H,V,W,O]
   ·obtain T|T:=T
    ·obtain P|P:=P
     ·linarith only[G,K,F,P,B,H,T,V,W,O]
     ·linarith only[G,K,F,o,P,B,H,T,W,O]
    ·obtain C|C|C:=C
     ·linarith only[G,K,E,C,F,o,B,H,V,W,O]
     ·obtain P|P:=P
      ·obtain L|L|L|L|L|L|L:=L
       ·exact δf 7 c C M o E.1 L
       ·obtain A|A|A|A|A:=A
        ·exact δa 1 A L
        ·exact δo 6 G O H Q E.2 M B A K F.1 P
        ·linarith only[G,K,E,C,F,P,B,A,H,L,q]
        ·exact δo 7 G O H M K Q E.2 B A F.1 P
        ·exact δo 9 G O B o H M C L F.1 E.1 A
       ·exact δo 17 G E.1 C q H K B F.1 P L V
       ·obtain A|A|A|A|A:=A
        ·exact δo 8 G O H M A Q E.2 B F.1 P L
        ·exact δo 6 G O H Q E.2 M B A K F.1 P
        ·exact δa 1 A L
        ·exact δo 7 G O H M K Q E.2 B A F.1 P
        ·exact δf 7 c C M o E.1 A
       ·exact δo 5 G O H Q E.2 M B V F.1 P L
       ·exact δa 1 P L
       ·obtain N|N|N|N|N|N|N:=N
        ·exact δf 7 c C M o E.1 N
        ·obtain A|A|A|A|A:=A
         ·exact δa 1 A N
         ·exact δo 13 G L H Q E.2 M B A K F.1 P
         ·linarith only[G,K,F,P,B,A,H,L,N,q]
         ·exact δo 14 G L H M K Q E.2 B A F.1 P
         ·exact δo 16 G L B o H M C N F.1 E.1 A
        ·exact δo 17 G E.1 C q H K B F.1 P N V
        ·obtain A|A|A|A|A:=A
         ·exact δo 15 G L H M A Q E.2 B F.1 P N
         ·exact δo 13 G L H Q E.2 M B A K F.1 P
         ·exact δa 1 A N
         ·exact δo 14 G L H M K Q E.2 B A F.1 P
         ·exact δf 7 c C M o E.1 A
        ·exact δo 12 G L H Q E.2 M B V F.1 P N
        ·exact δa 1 P N
        ·exact δo 20 G N H C M K E.1 B V F.1 P
      ·linarith only[G,K,E,C,F,o,P,B,H,q]
     ·obtain P|P:=P
      ·linarith only[G,K,C,F,M,P,B,H,V,O]
      ·linarith only[G,K,C,F,o,P,B,H,W,O]
  ·obtain S|S:=S
   ·obtain B|B:=B
    ·obtain f|f:=lt_or_ge ((r-e)/2) 0
     ·exact δc 2 f m.1 U V
     ·obtain T|T:=T
      ·exact δn 28 G O W H m.2 V K S T f F.1
      ·obtain C|C|C:=C
       ·obtain y|y:=lt_or_ge ((r-e)/2) 2
        ·exact δj 0 y m.1 C s B c E.1 S U
        ·exact δt 8 G O W m.2 H s K Q E.2 S y F.1
       ·exact δt 7 G O m.2 H C M V f E.1 F.1 B K
       ·exact δo 1 G O W m.2 H C.2 s K S f F.1
    ·obtain T|T:=T
     ·linarith only[G,K,F,S,B,H,T,V,W,O]
     ·obtain C|C|C:=C
      ·obtain xa|xa:=lt_or_ge i 1
       ·linarith only[G,xa,E,C,F,S,B,H,s,W,O]
       ·linarith only[G,xa,E,C,F,o,S,B,H,s,O]
      ·exact δn 27 G O H C M S B E.1 F.1 o K
      ·linarith only[G,C,F,S,B,H,V,s,W,O]
   ·obtain B|B:=B
    ·obtain f|f:=lt_or_ge ((r-e)/2) 0
     ·exact δc 2 f m.1 U V
     ·obtain T|T:=T
      ·exact δo 19 G S W O m.2 V f F.1 B T K
      ·obtain C|C|C:=C
       ·obtain y|y:=lt_or_ge ((r-e)/2) 2
        ·exact δf 11 y m.1 C S E.1 U
        ·linarith only[G,y,K,Q,E,m,F,S,B,H,W,O]
       ·exact δt 7 G O m.2 H C M V f E.1 F.1 B K
       ·linarith only[G,f,K,m,C,F,S,B,H,W,O]
    ·obtain P|P:=P
     ·linarith only[G,K,F,S,P,B,H,V,W,O]
     ·obtain T|T:=T
      ·linarith only[G,K,F,o,S,P,B,T,W,O]
      ·obtain C|C|C:=C
       ·obtain x|x|x:=x
        ·linarith only[G,K,E,C,F,S,x,B,H,W,O]
        ·linarith only[G,K,E,C,F,S,x,B,H,W,O]
        ·linarith only[G,K,E,C,F,o,x,B,H,W,O]
       ·linarith only[G,K,E,C,F,o,P,B,H,W,O]
       ·linarith only[G,K,C,F,o,P,B,H,W,O]
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have L:0 <= i:=by clear*-ii ii iv vn eu en;omega
  have M:i+v <= 1:=by clear*-iv ii iv vn eu en;omega
  have B:e <= 1:=by clear*-eu ii iv vn eu en;omega
  have N:0 <= k+i:=by clear*-ki ii iv vn eu en;omega
  have C:4*v-3*i <= 2*k-w:=by clear*-so bn ii iv vn eu en;omega
  have O:8*k-4*w-34-31*i <= cash:=by clear*-floor ii iv vn eu en;omega
  have E:0 <= cash:=by clear*-pos ii iv vn eu en;omega
  have F:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=by clear*-lo ii iv vn eu en;omega
  have G:4 <= ((2:ℤ)^l)/\((2:ℤ)^l) <= 4:=by clear*-lh ii iv vn eu en;omega
  have H:8*((2:ℤ)^l) <= g:=by clear*-upp ii iv vn eu en;omega
  have P:v <= e:=by clear*-ve ii iv vn eu en;omega
  have Q:g <= r:=by clear*-gr ii iv vn eu en;omega
  have A:2*g <= w+r\/2*g-i <= r:=by clear*-far ii iv vn eu en;omega
  by_contra! hn
  have K:1+(363)*k+(520)*r+(-263)*e+(-26)*w+(-514)*g+(1002)*i+(-999)*v+(515)*((2:ℤ)^l*D)+(22)*cash <= 0:=by clear*-hn;omega
  obtain A|A:=A
  ·exact δo 0 K E C A Q H L P F G.1 B
  ·linarith only[K,F,G,H,M,A,B,N,C,O,E]
 ·have S:0 <= i:=by clear*-ii ii iv vn eu en;omega
  have o:0 <= v:=by clear*-vn ii iv vn eu en;omega
  have T:i+v <= 1:=by clear*-iv ii iv vn eu en;omega
  have C:e <= 1:=by clear*-eu ii iv vn eu en;omega
  have q:0 <= r:=by clear*-rn ii iv vn eu en;omega
  have B:4*v-3*i <= 2*k-w:=by clear*-so bn ii iv vn eu en;omega
  have H:0 <= cash:=by clear*-pos ii iv vn eu en;omega
  have K:4 <= ((2:ℤ)^l)/\((2:ℤ)^l) <= 4:=by clear*-lh ii iv vn eu en;omega
  have E:r-e <= 2*((r-e)/2)/\2*((r-e)/2) <= r-e:=by clear*-er ii iv vn eu en;omega
  have L:8*((2:ℤ)^l) <= g:=by clear*-upp ii iv vn eu en;omega
  have W:v <= e:=by clear*-ve ii iv vn eu en;omega
  have A:k <= r-w/\r-w <= k:=by clear*-kn ii iv vn eu en;omega
  have O:g-((2:ℤ)^l*D) <= r+i:=by clear*-lg ii iv vn eu en;omega
  have M:v <= 0\/2 <= r:=by clear*-vr ii iv vn eu en;omega
  have U:g-((2:ℤ)^l*D) <= 4*((g-(2:ℤ)^l*D)/4)/\4*((g-(2:ℤ)^l*D)/4) <= g-((2:ℤ)^l*D):=by clear*-ds gd ii iv vn eu en;omega
  by_contra! hn
  have N:1+(363)*k+(520)*r+(-263)*e+(-26)*w+(-514)*g+(1002)*i+(-999)*v+(515)*((2:ℤ)^l*D)+(22)*cash <= 0:=by clear*-hn;omega
  obtain V|V:=lt_or_ge ((r-e)/2) 0
  ·exact δc 2 V E.1 C q
  ·obtain M|M:=M
   ·obtain F|F:=lt_or_ge e 1
    ·linarith only[N,F,S,K,L,A,O,M,q,B,H]
    ·obtain G|G:=lt_or_ge k 0
     ·exact δg 1 V E.2 F A.2 B G T o
     ·obtain P|P:=lt_or_ge i 1
      ·obtain Q|Q:=lt_or_ge k 1
       ·exact δg 2 V E.2 F A.2 B P Q o
       ·linarith only[N,Q,S,K,L,A,O,M,C,B,H]
      ·linarith only[N,G,P,K,L,A,O,M,C,B,H]
   ·obtain F|F:=lt_or_ge i 1
    ·obtain G|G:=lt_or_ge ((r-e)/2) 1
     ·exact δc 3 G E.1 M C
     ·obtain P|P:=lt_or_ge v 1
      ·linarith only[N,G,P,S,K,E,L,A,O,C,B,H]
      ·obtain Q|Q:=lt_or_ge k 3
       ·exact δg 5 F B A.2 E.2 W G Q P
       ·obtain c|c:=lt_or_ge ((g-(2:ℤ)^l*D)/4) 1
        ·linarith only[N,G,Q,c,S,K,E,L,W,A,U,C,H]
        ·obtain f|f:=lt_or_ge ((r-e)/2) 2
         ·exact δg 6 F O U.2 E.1 C f c
         ·obtain m|m:=lt_or_ge ((g-(2:ℤ)^l*D)/4) 2
          ·linarith only[N,f,m,S,K,E,L,T,W,A,U,B,H]
          ·linarith only[N,m,S,K,L,T,A,O,U,C,B,H]
    ·linarith only[N,F,K,L,T,A,O,M,C,B,H]
 ·have N:0 <= i:=by clear*-ii ii iv vn eu en;omega
  have c:0 <= v:=by clear*-vn ii iv vn eu en;omega
  have y:i+v <= 1:=by clear*-iv ii iv vn eu en;omega
  have xa:0 <= e:=by clear*-en ii iv vn eu en;omega
  have K:e <= 1:=by clear*-eu ii iv vn eu en;omega
  have M:4*v-3*i <= 2*k-w:=by clear*-so bn ii iv vn eu en;omega
  have E:0 <= cash:=by clear*-pos ii iv vn eu en;omega
  have O:0 <= a:=by clear*-an ii iv vn eu en;omega
  have L:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=by clear*-lo ii iv vn eu en;omega
  have B:4 <= ((2:ℤ)^l)/\((2:ℤ)^l) <= 4:=by clear*-lh ii iv vn eu en;omega
  have V:r-e <= 2*((r-e)/2)/\2*((r-e)/2) <= r-e:=by clear*-er ii iv vn eu en;omega
  have s:k-r+w <= 4*((k-r+w)/4)/\4*((k-r+w)/4) <= k-r+w:=by clear*-td ii iv vn eu en;omega
  have P:g <= 8*4*(g/32)/\8*4*(g/32) <= g:=by clear*-gd ii iv vn eu en;omega
  have f:8*((2:ℤ)^l) <= g:=by clear*-upp ii iv vn eu en;omega
  have x:v <= e:=by clear*-ve ii iv vn eu en;omega
  have A:w <= 2*g+a-r/\2*g+a-r <= w:=by clear*-wm ii iv vn eu en;omega
  have m:w <= 2*r+i-4*v:=by clear*-wv ii iv vn eu en;omega
  have o:5*w <= 4*g+4*r-2*e+5*i+2:=by clear*-wp ii iv vn eu en;omega
  have F:v <= 0\/a <= 1/\1 <= a:=by clear*-va ii iv vn eu en;omega
  have Q:0 <= ((2:ℤ)^l*D)\/k-r+w-4 <= 2*4*((k-r+w-4)/8)/\2*4*((k-r+w-4)/8) <= k-r+w-4:=by clear*-parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have G:1+(363)*k+(520)*r+(-263)*e+(-26)*w+(-514)*g+(1002)*i+(-999)*v+(515)*((2:ℤ)^l*D)+(22)*cash <= 0:=by clear*-hn;omega
  obtain Q|Q:=Q
  ·linarith only[G,N,O,B,f,A,m,o,Q,K,M,E]
  ·obtain q|q:=lt_or_ge ((k-r+w)/4) 11
   ·obtain C|C:=lt_or_ge ((k-r+w-4)/8) 5
    ·obtain H|H:=lt_or_ge i 1
     ·obtain T|T:=lt_or_ge e 1
      ·linarith only[G,C,T,N,c,O,L,B,f,A,Q,M,E]
      ·obtain U|U:=lt_or_ge ((r-e)/2) 12
       ·linarith only[C,H,U,c,O,B,V,f,A,Q,K,M]
       ·obtain F|F:=F
        ·linarith only[G,C,U,N,O,L,B,V,A,F,Q,K,M,E]
        ·linarith only[G,C,U,N,L,V,f,y,A,F,Q,K,M,E]
     ·linarith only[G,C,H,c,O,L,B,f,A,Q,K,M,E]
    ·linarith only[q,C,s,Q]
   ·obtain C|C:=lt_or_ge i 1
    ·obtain H|H:=lt_or_ge ((r-e)/2) 11
     ·exact δi 27 C o A.2 O f V.1 K H B.1
     ·obtain T|T:=lt_or_ge k 23
      ·obtain U|U:=lt_or_ge (g/32) 2
       ·linarith only[q,C,H,T,U,V,s,P,o,xa]
       ·linarith only[q,C,T,U,c,O,s,P,A,M]
      ·obtain F|F:=F
       ·obtain S|S:=lt_or_ge (g/32) 2
        ·linarith only[G,H,T,S,N,L,B,V,P,x,o,F,E]
        ·linarith only[G,S,N,O,L,B,P,A,m,o,K,M,E]
       ·obtain S|S:=lt_or_ge v 1
        ·obtain W|W:=lt_or_ge (g/32) 2
         ·linarith only[G,H,T,S,W,N,L,B,V,P,x,A,F,E]
         ·linarith only[G,S,W,N,L,B,P,A,o,F,K,M,E]
        ·obtain W|W:=lt_or_ge (g/32) 2
         ·linarith only[G,q,S,W,N,L,B,s,P,A,m,F,K,E]
         ·linarith only[G,S,W,N,L,B,P,A,m,F,K,M,E]
    ·obtain H|H:=lt_or_ge (g/32) 2
     ·linarith only[G,q,C,H,c,O,L,B,s,P,A,m,K,E]
     ·linarith only[G,C,H,c,O,L,B,P,A,m,K,M,E]
def qCz:ueU:=⟨34946,42568,-23215,-4117,-42562,100002,-95795,42563,0⟩
theorem jIo {j l:ℕ} (lj:l+3 <= j) (hl:l=3):qCz.zDW 521 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor bonus
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:8∣(2:ℤ)^l:=show (2:ℤ)^3∣2^l from pow_dvd_pow _ (by omega)
 have hh75:2∣(2:ℤ)^l:=dvd_trans (by decide:(2:ℤ)∣8) pd
 have gd:64∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g-> 8*(2:ℤ)^l <= g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(2:ℤ)^l=8:=by rw[hl];decide
 have parity (hn:(2:ℤ)^l*D<0):=(ng hn).2
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd pd
 simp only [ueU.value,qCz,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false,if_false]
  have K:0 <= i:=by clear*-ii ii iv vn eu en;omega
  have o:0 <= v:=by clear*-vn ii iv vn eu en;omega
  have q:i+v <= 1:=by clear*-iv ii iv vn eu en;omega
  have c:e <= 1:=by clear*-eu ii iv vn eu en;omega
  have U:0 <= r:=by clear*-rn ii iv vn eu en;omega
  have s:0 <= k+i:=by clear*-ki ii iv vn eu en;omega
  have V:4*v-3*i <= 2*k-w:=by clear*-so bn ii iv vn eu en;omega
  have S:8*k-4*w-34-31*i <= cash:=by clear*-floor ii iv vn eu en;omega
  have P:0 <= cash:=by clear*-pos ii iv vn eu en;omega
  have O:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=by clear*-lo ii iv vn eu en;omega
  have H:8 <= ((2:ℤ)^l)/\((2:ℤ)^l) <= 8:=by clear*-lh ii iv vn eu en;omega
  have f:r-e <= 2*((r-e)/2)/\2*((r-e)/2) <= r-e:=by clear*-er ii iv vn eu en;omega
  have C:k-r+w <= -((2:ℤ)^l)\/((2:ℤ)^l) <= k-r+w\/k-r+w <= 0/\0 <= k-r+w:=by clear*-stp ii iv vn eu en;omega
  have F:g <= 0/\0 <= g:=by clear*-g0 ii iv vn eu en;omega
  have M:w <= r+i:=by clear*-wi ii iv vn eu en;omega
  have T:0 <= w∨-w <= k:=by clear*-zero ii iv vn eu en;omega
  have N:v <= 0\/2 <= r/\w <= 0:=by clear*-z3 ii iv vn eu en;omega
  have x:v <= 0\/0 <= w\/1-w <= k:=by clear*-z3 ii iv vn eu en;omega
  have B:i+v <= 0\/e <= 0:=by clear*-nd ii iv vn eu en;omega
  have A:r <= 0\/2 <= r\/w <= 0\/2 <= w\/k <= 1:=by clear*-sh ii iv vn eu en;omega
  have E:r-k-w <= ((2:ℤ)^l*D)\/k-r+w <= ((2:ℤ)^l*D):=by clear*-zl ii iv vn eu en;omega
  have m:k <= 1\/1 <= r\/w <= -1\/1 <= w\/1 <= i\/1 <= v\/4 <= cash:=by clear*-bonus rn g0 ii iv vn eu en;omega
  have L:k <= 1\/1 <= r\/w <= -1\/1 <= w\/1 <= i\/1 <= v\/20*k-43 <= cash:=by clear*-bonus rn g0 ii iv vn eu en;omega
  have Q:0 <= ((2:ℤ)^l*D)\/k-r+w-8 <= 2*8*((k-r+w-8)/16)/\2*8*((k-r+w-8)/16) <= k-r+w-8:=by clear*-parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have G:1+(34946)*k+(42568)*r+(-23215)*e+(-4117)*w+(-42562)*g+(100002)*i+(-95795)*v+(42563)*((2:ℤ)^l*D)+(521)*cash <= 0:=by clear*-hn g0;omega
  obtain E|E:=E
  ·obtain B|B:=B
   ·obtain T|T:=T
    ·obtain W|W:=lt_or_ge ((r-e)/2) 0
     ·exact δc 2 W f.1 c U
     ·obtain Q|Q:=Q
      ·exact δq 24 G P V T f.2 B U W F.1 Q K
      ·obtain C|C|C:=C
       ·linarith only[G,H,C,F,T,B,E,c,s,V,P]
       ·obtain L|L|L|L|L|L|L:=L
        ·exact δf 3 o C M B H.1 L
        ·obtain A|A|A|A|A:=A
         ·exact δa 1 A L
         ·exact δr 7 G S E O H.2 c F.1 M A B K
         ·exact δr 9 G S E O H.2 c F.1 A B L K
         ·exact δr 8 G S E O H.2 c F.1 M A B K
         ·exact δf 3 o C M B H.1 A
        ·exact δa 0 T L
        ·obtain A|A|A|A|A:=A
         ·exact δd 0 o B M A L
         ·exact δr 7 G S E O H.2 c F.1 M A B K
         ·exact δa 1 A L
         ·exact δr 8 G S E O H.2 c F.1 M A B K
         ·exact δf 3 o C M B H.1 A
        ·exact δb 1 o B L
        ·exact δb 0 K B L
        ·exact δt 27 G L E C H.1 f.2 M U W F.1 B K
       ·exact δq 23 G P f.2 V E C.1 U K W F.1 T
    ·obtain W|W:=lt_or_ge ((r-e)/2) 0
     ·exact δc 2 W f.1 c U
     ·obtain Q|Q:=Q
      ·linarith only[G,W,K,f,F,B,E,Q,U,V,P]
      ·obtain C|C|C:=C
       ·linarith only[G,K,H,C,F,T,B,E,c,V,P]
       ·obtain L|L|L|L|L|L|L:=L
        ·exact δf 3 o C M B H.1 L
        ·obtain A|A|A|A|A:=A
         ·exact δa 1 A L
         ·exact δr 7 G S E O H.2 c F.1 M A B K
         ·exact δr 9 G S E O H.2 c F.1 A B L K
         ·exact δr 8 G S E O H.2 c F.1 M A B K
         ·exact δf 3 o C M B H.1 A
        ·exact δt 28 G S E O H.2 f.2 W F.1 L U B K
        ·obtain A|A|A|A|A:=A
         ·exact δd 0 o B M A L
         ·exact δr 7 G S E O H.2 c F.1 M A B K
         ·exact δa 1 A L
         ·exact δr 8 G S E O H.2 c F.1 M A B K
         ·exact δf 3 o C M B H.1 A
        ·exact δb 1 o B L
        ·exact δb 0 K B L
        ·exact δt 27 G L E C H.1 f.2 M U W F.1 B K
       ·linarith only[G,W,K,f,C,F,B,E,U,V,P]
   ·obtain Q|Q:=Q
    ·obtain N|N:=N
     ·linarith only[G,K,F,N,B,E,Q,U,V,P]
     ·linarith only[G,K,F,q,N,B,E,Q,V,P]
    ·obtain C|C|C:=C
     ·exact δq 27 G P B E C H.1 F.1 U s q K
     ·obtain N|N:=N
      ·obtain m|m|m|m|m|m|m:=m
       ·exact δf 8 o C M q H.1 m
       ·obtain A|A|A|A|A:=A
        ·exact δa 1 A m
        ·exact δr 3 G S E O H.2 B M K F.1 A N
        ·exact δr 6 G S E O H.2 B F.1 A K N m
        ·exact δr 10 G S E M K O H.2 B F.1 A N
        ·exact δf 8 o C M q H.1 A
       ·exact δr 4 G S E O H.2 B F.1 m K N U
       ·obtain A|A|A|A|A:=A
        ·exact δq 25 G P E O H.2 B M A F.1 m N
        ·exact δr 3 G S E O H.2 B M K F.1 A N
        ·exact δa 1 A m
        ·exact δr 10 G S E M K O H.2 B F.1 A N
        ·exact δf 8 o C M q H.1 A
       ·exact δq 26 G P E O H.2 B F.1 M m U N
       ·exact δa 1 N m
       ·obtain L|L|L|L|L|L|L:=L
        ·exact δf 8 o C M q H.1 L
        ·obtain A|A|A|A|A:=A
         ·exact δa 1 A L
         ·exact δr 3 G S E O H.2 B M K F.1 A N
         ·exact δr 6 G S E O H.2 B F.1 A K N L
         ·exact δr 10 G S E M K O H.2 B F.1 A N
         ·exact δf 8 o C M q H.1 A
        ·exact δr 4 G S E O H.2 B F.1 L K N U
        ·obtain A|A|A|A|A:=A
         ·exact δq 28 G m E O H.2 B M A F.1 L N
         ·exact δr 3 G S E O H.2 B M K F.1 A N
         ·exact δa 1 A L
         ·exact δr 10 G S E M K O H.2 B F.1 A N
         ·exact δf 8 o C M q H.1 A
        ·exact δq 29 G m E O H.2 B F.1 M L U N
        ·exact δa 1 N L
        ·exact δr 0 G L E C H.1 B M K F.1 U N
      ·exact δr 5 G S E O H.2 B F.1 N.2 q N.1 K
     ·obtain N|N:=N
      ·linarith only[G,K,C,F,M,N,B,E,U,P]
      ·linarith only[G,K,C,F,q,N,B,E,V,P]
  ·obtain T|T:=T
   ·obtain B|B:=B
    ·obtain W|W:=lt_or_ge ((r-e)/2) 0
     ·exact δc 2 W f.1 c U
     ·obtain Q|Q:=Q
      ·exact δq 22 G P f.2 E V s K Q W F.1 T
      ·obtain C|C|C:=C
       ·obtain y|y:=lt_or_ge ((r-e)/2) 4
        ·exact δj 1 y f.1 C s B o H.1 T c
        ·exact δt 26 G P f.2 E V s K O H.2 y F.1 T
       ·exact δr 13 G S c F.1 E C M U H.1 B K
       ·exact δq 21 G P f.2 E C.2 V s K W F.1 T
    ·obtain Q|Q:=Q
     ·linarith only[G,F,T,B,E,Q,U,s,V,P]
     ·obtain C|C|C:=C
      ·obtain xa|xa:=lt_or_ge i 1
       ·linarith only[G,xa,H,C,F,T,B,E,s,V,P]
       ·linarith only[G,xa,H,C,F,q,T,B,E,s,P]
      ·exact δr 11 G S B F.1 E C M T q K H.1
      ·linarith only[G,C,F,T,B,E,U,s,V,P]
   ·obtain B|B:=B
    ·obtain W|W:=lt_or_ge ((r-e)/2) 0
     ·exact δc 2 W f.1 c U
     ·obtain Q|Q:=Q
      ·linarith only[G,W,K,f,F,T,B,E,Q,V,P]
      ·obtain C|C|C:=C
       ·obtain y|y:=lt_or_ge ((r-e)/2) 4
        ·exact δf 12 y f.1 C T H.1 c
        ·linarith only[G,y,K,O,H,f,F,T,B,E,V,P]
       ·exact δr 13 G S c F.1 E C M U H.1 B K
       ·linarith only[G,W,K,f,C,F,T,B,E,V,P]
    ·obtain N|N:=N
     ·linarith only[G,K,F,T,N,B,E,U,V,P]
     ·obtain Q|Q:=Q
      ·linarith only[G,K,F,q,T,N,B,Q,V,P]
      ·obtain C|C|C:=C
       ·obtain x|x|x:=x
        ·linarith only[G,K,H,C,F,T,x,B,E,V,P]
        ·linarith only[G,K,H,C,F,T,x,B,E,V,P]
        ·linarith only[G,K,H,C,F,q,x,B,E,V,P]
       ·exact δr 12 G S B F.1 E C N.2 H.1 q N.1 K
       ·linarith only[G,K,C,F,q,N,B,E,V,P]
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have M:0 <= i:=by clear*-ii ii iv vn eu en;omega
  have N:i+v <= 1:=by clear*-iv ii iv vn eu en;omega
  have B:e <= 1:=by clear*-eu ii iv vn eu en;omega
  have O:0 <= k+i:=by clear*-ki ii iv vn eu en;omega
  have C:4*v-3*i <= 2*k-w:=by clear*-so bn ii iv vn eu en;omega
  have E:8*k-4*w-34-31*i <= cash:=by clear*-floor ii iv vn eu en;omega
  have F:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=by clear*-lo ii iv vn eu en;omega
  have G:8 <= ((2:ℤ)^l)/\((2:ℤ)^l) <= 8:=by clear*-lh ii iv vn eu en;omega
  have H:8*((2:ℤ)^l) <= g:=by clear*-upp ii iv vn eu en;omega
  have K:v <= e:=by clear*-ve ii iv vn eu en;omega
  have P:g <= r:=by clear*-gr ii iv vn eu en;omega
  have A:2*g <= w+r\/2*g-i <= r:=by clear*-far ii iv vn eu en;omega
  by_contra! hn
  have L:1+(34946)*k+(42568)*r+(-23215)*e+(-4117)*w+(-42562)*g+(100002)*i+(-95795)*v+(42563)*((2:ℤ)^l*D)+(521)*cash <= 0:=by clear*-hn;omega
  obtain A|A:=A
  ·exact δr 2 L E C A P H M K F G.1 B
  ·exact δr 1 L E C O A N F H K B G.1
 ·have Q:0 <= i:=by clear*-ii ii iv vn eu en;omega
  have m:0 <= v:=by clear*-vn ii iv vn eu en;omega
  have T:i+v <= 1:=by clear*-iv ii iv vn eu en;omega
  have F:e <= 1:=by clear*-eu ii iv vn eu en;omega
  have W:0 <= r:=by clear*-rn ii iv vn eu en;omega
  have C:4*v-3*i <= 2*k-w:=by clear*-so bn ii iv vn eu en;omega
  have G:0 <= cash:=by clear*-pos ii iv vn eu en;omega
  have H:8 <= ((2:ℤ)^l)/\((2:ℤ)^l) <= 8:=by clear*-lh ii iv vn eu en;omega
  have K:r-e <= 2*((r-e)/2)/\2*((r-e)/2) <= r-e:=by clear*-er ii iv vn eu en;omega
  have L:8*((2:ℤ)^l) <= g:=by clear*-upp ii iv vn eu en;omega
  have c:v <= e:=by clear*-ve ii iv vn eu en;omega
  have A:k <= r-w/\r-w <= k:=by clear*-kn ii iv vn eu en;omega
  have P:g-((2:ℤ)^l*D) <= r+i:=by clear*-lg ii iv vn eu en;omega
  have E:v <= 0\/2 <= r:=by clear*-vr ii iv vn eu en;omega
  have f:g-((2:ℤ)^l*D) <= 8*((g-(2:ℤ)^l*D)/8)/\8*((g-(2:ℤ)^l*D)/8) <= g-((2:ℤ)^l*D):=by clear*-ds gd ii iv vn eu en;omega
  by_contra! hn
  have M:1+(34946)*k+(42568)*r+(-23215)*e+(-4117)*w+(-42562)*g+(100002)*i+(-95795)*v+(42563)*((2:ℤ)^l*D)+(521)*cash <= 0:=by clear*-hn;omega
  obtain S|S:=lt_or_ge ((r-e)/2) 0
  ·exact δc 2 S K.1 F W
  ·obtain E|E:=E
   ·obtain N|N:=lt_or_ge e 1
    ·linarith only[M,N,Q,H,L,A,P,E,W,C,G]
    ·obtain B|B:=lt_or_ge i 1
     ·obtain O|O:=lt_or_ge k 1
      ·exact δg 2 S K.2 N A.2 C B O m
      ·linarith only[M,O,Q,H,L,A,P,E,F,C,G]
     ·linarith only[M,S,B,H,K,L,A,P,E,F,C,G]
   ·obtain N|N:=lt_or_ge i 1
    ·obtain B|B:=lt_or_ge ((r-e)/2) 1
     ·exact δc 3 B K.1 E F
     ·obtain O|O:=lt_or_ge v 1
      ·linarith only[M,B,O,Q,H,K,L,A,P,F,C,G]
      ·obtain U|U:=lt_or_ge k 3
       ·exact δg 5 N C A.2 K.2 c B U O
       ·obtain V|V:=lt_or_ge ((g-(2:ℤ)^l*D)/8) 1
        ·linarith only[M,B,U,V,Q,H,K,L,T,c,A,f,G]
        ·linarith only[M,V,Q,H,L,T,A,P,f,F,C,G]
    ·linarith only[M,N,H,L,T,A,P,E,F,C,G]
 ·have S:0 <= i:=by clear*-ii ii iv vn eu en;omega
  have x:0 <= v:=by clear*-vn ii iv vn eu en;omega
  have xb:i+v <= 1:=by clear*-iv ii iv vn eu en;omega
  have F:e <= 1:=by clear*-eu ii iv vn eu en;omega
  have c:4*v-3*i <= 2*k-w:=by clear*-so bn ii iv vn eu en;omega
  have y:8*k-4*w-34-31*i <= cash:=by clear*-floor ii iv vn eu en;omega
  have L:0 <= cash:=by clear*-pos ii iv vn eu en;omega
  have N:0 <= a:=by clear*-an ii iv vn eu en;omega
  have O:-((2:ℤ)^l) <= ((2:ℤ)^l*D):=by clear*-lo ii iv vn eu en;omega
  have A:8 <= ((2:ℤ)^l)/\((2:ℤ)^l) <= 8:=by clear*-lh ii iv vn eu en;omega
  have P:r-e <= 2*((r-e)/2)/\2*((r-e)/2) <= r-e:=by clear*-er ii iv vn eu en;omega
  have T:k-r+w <= 8*((k-r+w)/8)/\8*((k-r+w)/8) <= k-r+w:=by clear*-td ii iv vn eu en;omega
  have Q:g <= 8*8*(g/64)/\8*8*(g/64) <= g:=by clear*-gd ii iv vn eu en;omega
  have f:8*((2:ℤ)^l) <= g:=by clear*-upp ii iv vn eu en;omega
  have xa:v <= e:=by clear*-ve ii iv vn eu en;omega
  have B:w <= 2*g+a-r/\2*g+a-r <= w:=by clear*-wm ii iv vn eu en;omega
  have U:w <= 2*r+i-4*v:=by clear*-wv ii iv vn eu en;omega
  have G:5*w <= 4*g+4*r-2*e+5*i+2:=by clear*-wp ii iv vn eu en;omega
  have H:v <= 0\/a <= 1/\1 <= a:=by clear*-va ii iv vn eu en;omega
  have V:0 <= ((2:ℤ)^l*D)\/k-r+w-8 <= 2*8*((k-r+w-8)/16)/\2*8*((k-r+w-8)/16) <= k-r+w-8:=by clear*-parity lh;rw [lh] at parity ⊢;omega
  by_contra! hn
  have M:1+(34946)*k+(42568)*r+(-23215)*e+(-4117)*w+(-42562)*g+(100002)*i+(-95795)*v+(42563)*((2:ℤ)^l*D)+(521)*cash <= 0:=by clear*-hn;omega
  obtain V|V:=V
  ·linarith only[M,S,N,A,f,B,U,G,V,F,c,L]
  ·obtain W|W:=lt_or_ge ((k-r+w)/8) 11
   ·obtain C|C:=lt_or_ge ((k-r+w-8)/16) 5
    ·linarith only[M,C,S,N,O,A,f,xb,B,V,F,c,L]
    ·linarith only[W,C,T,V]
   ·obtain C|C:=lt_or_ge i 1
    ·obtain E|E:=lt_or_ge ((r-e)/2) 22
     ·obtain m|m:=lt_or_ge e 1
      ·exact δl 28 C U B.2 N P.1 m f E x A.1
      ·obtain K|K:=lt_or_ge ((r-e)/2) 21
       ·exact δi 28 C G B.2 N f P.1 F K A.1
       ·obtain o|o:=lt_or_ge k 46
        ·obtain q|q:=lt_or_ge (g/64) 2
         ·linarith only[W,C,m,K,o,q,P,T,Q,G]
         ·linarith only[C,E,q,N,P,Q,B,G,F]
        ·obtain H|H:=H
         ·obtain s|s:=lt_or_ge ((k-r+w)/8) 12
          ·linarith only[M,E,o,s,S,N,O,A,P,T,B,H,F,L]
          ·linarith only[M,E,s,N,O,A,P,T,B,U,G,F,y,L]
         ·exact δi 26 C G B.2 f H.2 P.1 F E A.1
     ·obtain H|H:=H
      ·obtain K|K:=lt_or_ge (g/64) 2
       ·linarith only[M,W,E,K,S,O,A,P,T,Q,xa,G,H,L]
       ·linarith only[M,K,S,N,O,A,Q,B,U,G,F,c,L]
      ·obtain K|K:=lt_or_ge (g/64) 2
       ·linarith only[M,W,E,K,S,O,A,P,T,Q,xa,B,H,y,L]
       ·linarith only[M,K,S,O,A,Q,B,U,G,H,F,c,L]
    ·obtain E|E:=lt_or_ge (g/64) 2
     ·linarith only[M,W,C,E,x,O,A,T,Q,U,G,F,L]
     ·linarith only[M,C,E,N,O,A,Q,B,U,G,F,c,L]
end ProximityPrize.SubmissionBinaryLower.T60
