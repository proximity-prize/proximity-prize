import ProximityPrize.SubmissionBinaryLower.PriceBlock85x10
import ProximityPrize.SubmissionBinaryLower.TerminalCompanion6407
import ProximityPrize.SubmissionBinaryLower.BetaReceiptEarlyOther76
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.W75.VCBetaReceiptEarlyZero76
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
def B:E:=K 0
def l:E:=.v 0
def U:E:=K 1
def Ab:R:=L B (S l U)
def Cy:E:=.neg l
def Am:R:=L B Cy
def q:E:=.v 1
def B7:E:=M 2 q
def Bv:R:=L B (.neg (S l B7))
def AP:E:=K 3
def Ag:E:=K 2
def Bl:R:=L B (A l U)
def i:E:=.v 2
def Be:E:=M 2 i
def j:E:=.v 3
def BU:R:=L B (S (S (S Be j) l) q)
def AQ:R:=L B (S q U)
def N:R:=L B j
def CL:E:=.neg i
def DJ:R:=L B (S CL U)
def Bw:E:=K (-2)
def W:R:=L B l
def t:R:=L B q
def DK:R:=L B (S AP l)
def s:R:=L B (S l B7)
def BF:E:=K 5
def B8:R:=T q AP
def B9:R:=L U l
def Ak:R:=T q U
def k:E:=.v 4
def AI:E:=M 2 k
def z:R:=L B i
def Bf:R:=L U j
def Ar:E:=K (-1)
def Bi:E:=M 2 j
def BG:E:=S (A (A l q) i) Bi
def Ca:R:=L B BG
def BV:E:=M 8 l
def A0:E:=S (A BV (M 20 q)) (M 8 i)
def EI:E:=A (M 319600 A0) (M 1443200 j)
def r:E:=.v 5
def DN:E:=M 1445824 r
def Ac:E:=.v 6
def Cb:E:=M 413600 Ac
def Ao:E:=.v 7
def AA:E:=.v 8
def AR:E:=.v 9
def CM:E:=S (A (A (A (A (S (A EI (M 138872 k)) (M 1444824 i)) DN) Cb) (M 56791 Ao)) (M 224671 AA)) (M 1003588 AR)
def c:R:=L B (S Ar (A CM B))
def H:R:=L B Ao
def D:R:=L B AA
def m:R:=L B k
def d:R:=L B Ac
def O:R:=L B (S U AR)
def I:R:=L B r
def y:R:=L B CL
def Q:R:=L U q
def DO:E:=M 1450624 r
def CN:E:=S (A (A (A (A (S (A EI (M 138272 k)) (M 1449624 i)) DO) Cb) (M 56791 Ao)) (M 224671 AA)) (M 989188 AR)
def e:R:=L B (S Ar (A CN B))
def Cz:R:=L B (A (S U BG) AI)
def Bj:R:=T k B
def EL:R:=L B (S (S (S AI r) i) j)
def Bg:E:=M 4 l
def EM:R:=L B (S (.neg (S (A k Bg) j)) U)
def CO:E:=S U j
def Cc:R:=L B CO
def Cd:E:=M 4 q
def CP:E:=S (A l Cd) i
def DQ:R:=L B (S (.neg CP) U)
def EO:R:=L B (A (S l q) Be)
def DR:R:=L B (S U l)
def A1:R:=T i U
def DT:E:=A (M 8 i) (M 20 j)
def CQ:E:=S DT BV
def Bx:R:=L B CQ
def CR:E:=M 6 l
def Ce:R:=L B (S (S (S U i) j) CR)
def AN:E:=M 2 Ac
def AB:E:=M 2 r
def EQ:E:=S (A (A j q) k) AB
def ES:E:=A (M 8 q) (M 20 i)
def CA:E:=S ES (M 8 j)
def EU:R:=L B (S (S (S AN q) l) k)
def Bh:E:=M 4 j
def EW:E:=S (A Ac Bh) k
def DY:E:=S (A (A q k) i) Bi
def EY:R:=L B (A (S U DY) AB)
def BH:R:=T r B
def Aj:R:=L B A0
def Cf:E:=S (A (A l j) q) Be
def CS:R:=L B (A (S U Cf) AI)
def BW:R:=L B (S (.neg (A (A (A Bg (M 3 j)) Cd) U)) U)
def E1:E:=A (M 8 j) (M 20 k)
def CT:E:=S E1 BV
def A2:E:=M 2 l
def Ba:E:=M 4 i
def CU:E:=M 3 k
def D0:R:=L B (S (.neg (A (A (A Ba CU) Bh) U)) U)
def AU:R:=L B (S j U)
def BX:E:=K 8
def AV:R:=L B (A A0 BX)
def g:R:=L B (S i U)
def A3:R:=L B (S (S (S U l) q) (M 6 i))
def A4:E:=K 7
def CV:R:=L B (A CQ A4)
def CB:E:=M 3 l
def CW:R:=L B (S (.neg (A (A (A Cd CB) Ba) U)) U)
def BI:R:=L U i
def By:E:=K (-4)
def BY:R:=T k By
def A5:E:=S (A (A l k) q) Be
def AG:E:=.v 10
def u:R:=L B (S (A (A AN A5) Ag) AG)
def Bz:E:=M 2 AG
def E9:E:=S (S (S Bz l) j) k
def p:R:=L B E9
def P:R:=L B (S l AR)
def a:R:=L B (A (S r i) Ag)
def BZ:R:=L AP q
def AC:R:=L Ag Ac
def BA:R:=L B (A i U)
def Cg:E:=M 2 Ao
def Fc:R:=L B (S (S (S Cg r) i) j)
def Fd:E:=S (A Ao Bg) j
def Ff:R:=L B (.neg (A (S k r) AN))
def Az:R:=L U Ac
def Fh:R:=L B (.neg (A (S q i) Bi))
def h:R:=L B (S U k)
def AH:R:=T Ac B
def BB:R:=T r U
def Fk:R:=L B (S (.neg (A (S (A r Ba) j) Cf)) U)
def Fl:R:=L B (S (S (S AB l) k) j)
def D3:R:=L B (S (S k l) U)
def Fm:R:=L B (A (S k i) AB)
def BC:R:=T j U
def Fo:R:=L B (.neg (A (S i j) AI))
def CC:E:=.neg r
def Bm:R:=L U k
def CD:R:=L B (S U i)
def Af:R:=T k U
def CX:E:=M 8 k
def D5:E:=S (A CX (M 20 r)) BV
def B0:R:=L B (S (S (S AN k) i) j)
def Fs:E:=S (A Ac Bg) j
def Fr:R:=L B (S (.neg Fs) U)
def Ft:E:=S (A (A k j) r) A2
def CY:R:=L B (S (.neg (A Fs Ft)) U)
def D6:R:=L B (S AI Cf)
def BJ:R:=T i AP
def Fw:R:=L B (S (S (S AB j) l) i)
def Fx:R:=L B (S (.neg (A (S (A r Cd) i) (S (A (A j i) k) B7))) U)
def Bn:E:=M 4 k
def CZ:R:=L B (S (.neg (A (A (A Bh (M 3 i)) Bn) U)) U)
def BK:R:=T i Ag
def D7:R:=L B (S CQ i)
def FA:E:=S (A (A j i) k) A2
def C0:E:=S (A (A q i) j) AI
def BD:E:=S (A AG Ba) k
def FC:R:=L B (S (.neg (A BD A5)) U)
def Ad:R:=L B A5
def C1:R:=L U BD
def Aa:R:=L B (.neg E9)
def C2:E:=.neg k
def V:R:=L B C2
def w:R:=L B (S Ar (A CM (K 3014490)))
def D9:E:=A Ac A5
def Ch:R:=L B D9
def Ae:R:=L B (S i Bz)
def b:R:=L B (A j U)
def n:R:=L U AG
def BL:E:=K 4
def FE:E:=A (A (M 4 Ac) (M 4 A5)) BL
def Ci:R:=L B (A (S FE (A CB U)) U)
def C3:R:=L B (A (S FE (A (A (A Bg CU) Cd) U)) U)
def Ap:R:=L B (S (S (A A0 (M 5 k)) CB) (M 32 i))
def C4:R:=T BD A4
def Ax:R:=L B (S A5 Bz)
def A6:R:=L Ar AG
def x:R:=L B (S Ar (A CN (K 3014490)))
def AW:R:=L B (S A0 U)
def AJ:R:=T l U
def As:R:=L B (S (S (S (A A0 CU) l) (M 16 i)) (M 3 j))
def Ea:E:=A (S A0 Bg) Bh
def A7:R:=L B Ea
def FJ:R:=L B (A (S U l) B7)
def C5:E:=M 8 r
def Bk:R:=T Ac Ag
def BM:R:=T q B
def B1:R:=T Ac U
def AO:R:=L B (A A0 A4)
def At:R:=L B (S r i)
def f:R:=L B (S k U)
def C6:R:=L BL Ac
def C7:R:=L B (S U q)
def CE:R:=L U r
def Ec:E:=S DT CX
def FN:R:=L B (A Ec A4)
def Ed:R:=L B (S (S (S AN i) l) q)
def Ee:E:=S (A Ac Bn) q
def CF:E:=S (A (A i q) j) AI
def Eg:R:=L B (S (S (S AB i) l) q)
def FS:R:=L B (A (S U CF) AB)
def FT:R:=L B (S (S (S AN l) k) j)
def Bb:R:=L B (A A0 (K 12))
def FW:R:=L B (S (S (S AB q) l) k)
def FX:R:=L B (S (.neg (A (S (A r Bn) q) CF)) U)
def B2:R:=L B (S CA U)
def CG:E:=S (A (A q l) i) Bi
def B3:R:=L B (A (S U CG) AI)
def Ei:E:=S (A r Bh) l
def F0:R:=L B (A CT A4)
def BE:R:=L Ag i
def F2:R:=L B (S AB FA)
def F4:R:=L B (A (S (A CA Bn) Cd) By)
def F5:R:=L B (S (S (S AN q) k) l)
def F6:E:=S (A Ac Bh) l
def F7:R:=L B (A (S U CG) AB)
def F8:R:=L B (S (S (S Bi i) l) q)
def F9:R:=L B (S (.neg (S (A j Bg) i)) U)
def Ga:R:=L B (A (S DT (M 8 q)) A4)
def Gb:R:=L B (A (S U (S (A (A i l) j) B7)) AI)
def Ej:R:=L B (S CQ U)
def Gf:R:=L B (S (.neg (A (S (A k Bg) r) (S (A (A i r) j) A2))) U)
def CH:E:=S A0 l
def C9:R:=L B (A CH (K 11))
def Cj:R:=L BL q
def Gk:R:=L B (S (S CO k) CR)
def Gl:R:=L B (S (S (S U q) i) (M 6 j))
def B4:E:=S (A A2 (M 5 q)) Be
def AX:R:=L B (S i BF)
def AK:R:=L B (S (S j l) U)
def AY:R:=L B (S Ar (A (S CM (M 283376 AG)) B))
def Eo:E:=S (A A0 Bh) Bg
def Bo:R:=L B (A Eo By)
def Au:R:=L B (S U AG)
def Bp:R:=L Bw A5
def Ck:R:=L A4 BD
def AZ:R:=L B (S Ar (A (S CN (M 280376 AG)) B))
def Bc:R:=L B (S Ar (A CM (K 6291243)))
def v:R:=L B (A Ac U)
def Cl:R:=L B (S q Bz)
def AD:R:=L B AG
def Ay:R:=L B CH
def o:R:=L B (A D9 U)
def Bq:R:=L U B4
def Br:R:=L B (S AP i)
def Al:R:=L Ag AG
def BN:R:=L B (A Ea (K 12))
def Da:R:=L Ar B4
def An:R:=L B (S D9 Bz)
def AS:R:=L B (S Bz A5)
def Cn:E:=.neg AG
def Cm:R:=L B Cn
def Gr:E:=S (S CH (M 16 i)) (M 3 j)
def Db:R:=L B (A Gr AP)
def Gs:E:=S (S A0 CB) (M 32 i)
def Dc:R:=L B (A Gs BF)
def Gv:R:=L B (S (.neg BD) U)
def AL:R:=L B (A CH CU)
def AE:R:=L B (S Eo Bn)
def A8:R:=L B (.neg (A (S AR l) Bz))
def Co:R:=L B AR
def BO:R:=L AP AG
def Dd:R:=T BD U
def Bd:R:=L B (S Ar (A CN (K 6291243)))
def Gz:R:=L B (A Gs (K 15))
def GB:R:=L B (A (S U q) Bz)
def Cp:R:=T AG B
def GC:R:=L B (A Eo (K 12))
def GD:R:=L B (A Gr (K 11))
def Ah:R:=L Cy B
def De:E:=M 6392000 AA
def Ep:E:=A (M 1553212 Ao) De
def AT:E:=M 1443200 i
def BP:E:=M 138872 j
def GK:E:=A (A (S Ep (M 4001624 r)) AT) BP
def B5:E:=M 1445824 AG
def A9:E:=M 413600 AR
def Av:E:=M 56791 q
def Aw:E:=M 224671 l
def CI:E:=M 2007176 k
def Ai:R:=L (.neg q) B
def Cq:E:=.neg AR
def GN:R:=L (S (A (S (S (S Cq Ao) j) AA) AB) U) B
def Cr:R:=L (S j U) B
def Er:E:=M 20 AA
def GO:R:=L (A (A (S (M (-8) Ao) Er) C5) U) B
def AM:R:=L (M (-2) k) B
def GQ:R:=L (A CC AN) B
def Aq:R:=L CL B
def Cs:R:=L (S Ao U) Ar
def CJ:E:=.neg Ac
def GR:R:=L (A CJ Ag) B
def Df:E:=M 6392000 Ao
def Es:E:=M 4001624 AA
def Ct:E:=M 1443200 k
def Et:E:=M 138872 r
def GV:E:=S (S (M (-2) AR) j) r
def Dg:E:=M 2 AA
def GU:R:=L (S (A (A (S GV Ao) Dg) i) Ag) B
def Cu:R:=L (A (A (A (M (-2) i) j) k) r) B
def Bs:R:=L CC B
def Dh:R:=L (A Cn AA) B
def GW:R:=L (A (A (S (M (-8) j) (M 20 Ao)) (M 8 AA)) U) B
def G0:R:=L (M (-2) Ac) B
def Di:R:=L (S j U) Ar
def Eu:E:=.neg Ao
def G1:R:=L (A Eu AP) B
def BQ:R:=L C2 B
def G2:R:=L (S (A (S (S (S Cq i) r) Ao) Dg) U) B
def G3:R:=L (S (A (S (M (-7) i) (M 20 Ao)) (M 8 AA)) (M 3 r)) B
def G4:R:=L (A (S (S CL k) r) AN) B
def G5:R:=L (S (S i Bi) U) B
def Bt:R:=L (A CJ U) B
def Cv:R:=L (S r U) Ar
def Dj:E:=M 4001624 Ac
def G9:R:=L (S (A (S (S (S Cq k) j) r) AN) U) B
def Hb:R:=L (A (S (M (-8) k) (M 20 r)) (M 8 Ac)) B
def Ev:E:=M (-2) Ao
def Dk:R:=L (A Cn Ac) B
def He:R:=L (A CJ Dg) B
def Cw:R:=L (A (.neg AA) Ag) B
def Dl:E:=M 6392000 Ac
def Hh:R:=T (A (A (A (A (A (A (A (S (A (M 1553212 j) Dl) (M 4001624 Ao)) Ct) Et) B5) A9) Av) Aw) (M 2007176 AA)) B
def Dm:R:=L (S (A (A (S GV Ac) Cg) i) Ag) B
def Dn:R:=L (A Cn Ao) B
def Do:R:=L (A (S (M (-8) j) (M 20 Ac)) (M 8 Ao)) B
def Dp:R:=L (M (-2) AA) B
def Dq:R:=L (A CJ AP) B
def Hm:R:=L (S (A (S (S (S Cq k) j) AA) AN) U) B
def Hn:R:=L (S (A (S (M (-4) k) Er) (M 8 Ac)) Ba) B
def Hp:R:=L (M (-2) r) B
def Hr:R:=L (A CJ Cg) B
def Bu:R:=L (A Eu Ag) B
def Ew:E:=A (M 1567612 Ao) De
def BR:E:=M 138272 j
def Hs:E:=A (A (S Ew (M 4006424 r)) AT) BR
def B6:E:=M 1450624 AG
def CK:E:=M 1978376 k
def Ex:E:=M 4006424 AA
def Ey:E:=M 138272 r
def Dr:E:=M 4006424 Ac
def Hw:R:=T (A (A (A (A (A (A (A (S (A (M 1567612 j) Dl) (M 4006424 Ao)) Ct) Ey) B6) A9) Av) Aw) (M 1978376 AA)) B
def Cx:R:=L B (A Ea (K 16))
def HA:E:=A (M 1553212 r) Dl
def Hz:R:=T (A (A (A (A (A (A (A (S HA Es) AT) BP) (M 1445824 AR)) (M 413600 Ao)) Av) Aw) CI) B
def Ds:R:=L (A Cq AA) B
def HD:E:=S (M (-2) r) (M 5 Ac)
def Dt:R:=L (A (A HD Dg) Ag) B
def AF:R:=L (.neg j) B
def Du:R:=L r B
def HF:E:=A (M 1567612 r) Dl
def HE:R:=T (A (A (A (A (A (A (A (S HF Ex) AT) BR) (M 1450624 AR)) (M 413600 Ao)) Av) Aw) CK) B
def HH:R:=L B (A CH (K 13))
def Dv:R:=T AG Ar
def Dw:R:=T A5 Ag
def Dx:R:=T AG By
def HJ:R:=L B (A A5 AG)
def HL:R:=L B (A (S U A5) Bz)
def Dy:R:=T A5 BL
def HM:R:=L (A C2 AB) B
def HP:E:=S (M (-4) Ao) Er
def HO:R:=L (A (S (A HP CX) Ba) Bh) B
def BS:R:=L (A Cq U) B
def Dz:E:=M 413600 AA
def HT:R:=T (A (A (A (A (A (A (A (S (A (M 1553212 Ao) (M 6392000 AR)) Dj) AT) BP) DN) Dz) Av) Aw) CI) B
def BT:R:=L (S (A CC Ac) Ag) B
def DA:R:=L (A (A (S Ev (M 5 AR)) AN) Ag) B
def DB:R:=L (A (S (A (A r j) Ac) Cg) Ag) Ar
def HV:R:=T (A (A (A (A (A (A (A (S HA (M 4001624 Ao)) AT) BP) (M 1445824 AR)) Dz) Av) Aw) CI) B
def DC:R:=L (A (A HD Cg) Ag) B
def DD:R:=L (A Cq Ao) B
def DE:R:=L (A (.neg AA) U) B
def DF:R:=L (A (S (A (A Ao j) AA) AN) Ag) Ar
def HW:R:=T (A (A (A (A (A (A (A (S Ep Dj) AT) BP) DN) A9) Av) Aw) CI) B
def DG:R:=L (A (A (S Ev (M 5 AA)) AN) Ag) B
def HX:R:=L (A (S (A HP C5) Ba) Bh) B
def HY:R:=L (S (A C2 r) Ag) B
def DH:R:=L Ao B
def HZ:R:=L (S (A (S (M (-4) j) (M 20 Ac)) (M 8 Ao)) Bn) B
def H0:R:=T (A (A (A (A (A (A (A (S (A (M 1567612 Ao) (M 6392000 AR)) Dr) AT) BR) DO) Dz) Av) Aw) CK) B
def H1:R:=T (A (A (A (A (A (A (A (S HF (M 4006424 Ao)) AT) BR) (M 1450624 AR)) Dz) Av) Aw) CK) B
def H2:R:=T (A (A (A (A (A (A (A (S Ew Dr) AT) BR) DO) A9) Av) Aw) CK) B
def H3:R:=T A5 (K (-5))
abbrev δa_c:List C:=[0xc11~[Am,Ab],0xc11~[Am,B9],0xc11~[Am,(L AP l)],0xc11~[(L B (S Ar l)),W],0xc11~[(L B (S Cy U)),B9],0xc11~[Ab,Am],0xc11~[(L l B),(L Cy Ar)]]
def δa:=@ξT1 δa_c (by decide +kernel)
abbrev δb_c:List C:=[0xc11~[(L (A Cy q) B),(L (S l q) Bw)],0x20c11~[FJ,(L BL l),(T q Ag)],0x20c11~[Bv,Ab,Ak],0x20c11~[Bv,(L B (S l BF)),B8],0x20c11~[Bv,B9,Ak],0x20c11~[Bv,(L AP l),(T q Ag)],0x20c11~[DK,s,(L Ag q)],0x20c11~[(L B (S A4 l)),s,Cj],0x20c11~[(L B (S l BF)),Bv,B8],0x20c11~[(L B (S l (K 9))),Bv,(T q BF)],0x20c11~[s,DK,(L Ag q)],0x20c11~[s,(T l B),t]]
def δb:=@ξT2 δb_c (by decide +kernel)
abbrev δc_c:List C:=[0x430c11~[AO,(L B (S (K 6) l)),z,(T q Bw)],0x411c11~[AO,z,(T l Ag),BM],0xc11~[AO,(T B4 Ar)],0x611411~[AV,A3,W,g],0x611411~[Bb,A3,W,BE],0x611411~[(L B (A (S U (A l q)) Be)),Q,B9,A1],0x2186029~[C9,(L B (S (K (-5)) A0)),z,(T q Bw)],0xc1412~[C9,(L B (S l BX)),(T B4 B)],0x620c11~[EO,DR,(L Ag q),A1],0x620c11~[EO,DR,Cj,BK],0x611411~[Aj,A3,Ab,BE],0x611411~[Aj,A3,W,g],0xc11~[DQ,(L U CP)],0xc11~[DQ,(L BX CP)],0xc11~[DQ,(L (K 9) CP)],0xc11~[(L B (S A0 (K (-3)))),(T B4 B)],0xc11~[AW,(T B4 U)],0x1060a004a~[Ab,(L B (A (S ES BV) A4)),(L B (S (S (S U q) i) CR)),t],0x620c11~[Ab,(L B (A (S q l) Be)),Ak,A1],0xc41c19~[Ab,CW,AQ,BI],0xc41c19~[W,CW,t,BI]]
def δc:=@ξT3 δc_c (by decide +kernel)
abbrev δd_c:List C:=[0x4641411~[AV,BW,AU,g,W],0xc241411~[Bb,BW,AU,W,BE],0xc820c11~[Bl,BU,AQ,N,DJ],0xc820c11~[Bl,BU,AQ,(L AP j),BK],0xc820c11~[Bl,BU,t,(L Ag j),A1],0xc11~[Ca,(T BG Bw)],0xc11~[Ca,(T BG Ar)],0xc11~[Ca,(T BG B)],0x4831411~[Aj,BW,g,AU,Ab],0x4831411~[Aj,BW,g,AU,W],0xc241411~[Aj,BW,AU,Ab,BE],0x62206029~[Ab,CV,(L B (S (.neg (A (A (A Ba (M 3 q)) Bh) U)) U)),AQ,z],0x21860a004a~[s,CV,Ce,z,Q],0x82186029~[s,Bx,y,Q,BC],0x82186029~[s,Bx,y,BZ,(T j AP)],0x21860a004a~[s,Bx,Ce,z,Q],0x21860a004a~[s,Bx,Ce,BE,Q],0x220c3021~[s,(L B (S (.neg (A (A (A Bh (M 3 i)) Bg) U)) U)),g,N,t],0x220c3021~[s,(L B (S (.neg (S (A i Bg) j)) U)),BI,BC,Q],0x220c3021~[s,F9,y,Bf,Q],0x220c3021~[s,F9,CD,Bf,Q],0x21860a004a~[s,Ej,Ce,BI,Q],0x82186029~[s,Ej,A1,BZ,(T j AP)],0x88182c83a~[s,D7,Ce,BC,Q],0x20830381a~[s,D7,(T (S (A Be (M 5 j)) A2) U),Q,BC],0x82186029~[s,D7,BJ,Q,BC],0x220c3821~[s,Ce,g,Bf,Q],0xc440c11~[s,(L B (S (S CO l) (M 6 i))),N,t,g],0xc820c11~[W,BU,AQ,N,DJ],0xc820c11~[W,BU,AQ,N,A1]]
def δd:=@ξT4 δd_c (by decide +kernel)
abbrev δe_c:List C:=[0xc820c11~[W,BU,t,N,DJ],0xc820c11~[W,BU,t,Bf,A1],0x10620c11~[W,F8,t,g,BC],0x208305422~[W,(L Ag (S (A B7 (M 5 i)) Bi)),(T CG Bw),t,(T j AP)]]
def δe:=@ξT4 δe_c (by decide +kernel)
abbrev δf_c:List C:=[0x28c811411~[Bb,CS,W,N,y,Bj],0x50c11~[Cz,Ca,BY],0x50c11~[Cz,Ca,(T k Ar)],0x50c11~[Cz,Ca,Bj],0x50c11~[Cz,(L Ag BG),Af],0x50c11~[Cz,(L BL BG),(T k Ag)],0x10a20c1412~[Bl,C7,(L B (S (S (S Be k) l) q)),(L B (S (.neg (S (A i Bh) q)) U)),m,(L Ag j)],0x2904182803a~[Am,(L B (S (S ES BV) U)),(L B (A (S U (S (A (A q j) i) A2)) AI)),Q,Bf,Af],0x214221c11~[Aj,CS,BW,W,Bj,N],0x28c811411~[Aj,CS,W,N,y,Bj],0x194811411~[Aj,D6,W,N,(T k Ar),BJ],0x8a40c1412~[Aj,BW,D6,N,Bj,Ak],0x5204502412~[Aj,A3,CS,W,N,Bj],0x8a40c1412~[Aj,A3,D6,N,Bj,Ak],0x1061141412~[DR,(L B (S (S q i) U)),(L B (S (S (S AI i) q) l)),(L B (S (.neg (S (A k Bh) l)) U)),z,AU],0x622060a02a~[DK,(L U (S (A Bi (M 5 k)) A2)),(L B (S Be (S (A (A j q) k) A2))),N,AQ,(T i Ar)],0x2886182803a~[(L B (S A4 l)),CV,(L B (S AI (S (A (A i q) j) A2))),BI,AQ,BY],0x50c11~[(L B (S BG AI)),(T BG B),m],0xa20c15032~[Ab,(L B (A (S (S CA (M 3 q)) (M 32 j)) BF)),B3,t,Bj],0x194820c11~[Ab,(L B (S Be (S (A (A q l) j) AI))),AQ,Bf,(T k AP),(T i B)],0x428861c19~[Ab,(L B (S (.neg (A (A (A Ba CB) Bn) U)) U)),Fh,t,m,Bf],0x883286029~[s,F0,CZ,g,N,Q],0x21860a02a~[s,(L B FA),Gk,CD,Q],0x865206029~[s,Bx,D0,f,z,Q],0x865206029~[s,Bx,D0,m,z,Q],0x865206029~[s,Bx,D0,m,BE,Q],0x21860a02a~[s,CZ,(L B FA),CD,Q],0x883286029~[s,(L B (S CT U)),CZ,z,Bf,Q],0x228c818039~[s,(L B (S CT j)),CZ,g,Af,Q],0x21860a02a~[s,Gk,(L B FA),CD,Q]]
def δf:=@ξT5 δf_c (by decide +kernel)
abbrev δg_c:List C:=[0xa41060a02a~[W,Ga,Gb,(L B (.neg q)),(T j Bw),(T k Ag)],0x14430c15032~[W,Ga,Gb,(L AP i),(L B (.neg q)),Af],0x14430c1412~[W,C7,F8,g,(L B (S (.neg (S (A j Bn) q)) U)),(L Ag k)],0xc440c1412~[W,C7,(L B (S (S (S AI j) l) q)),AU,(L B (S (.neg (S (A k Ba) q)) U)),g],0x288830c11~[W,(L B (S B7 (S (A (A i l) j) AI))),z,Bf,(T q Ar),(T k AP)],0x14412414032~[W,B2,B3,CW,t,Bj],0x8a12414032~[W,B2,B3,CW,BY,Q],0x288302414033~[W,B2,Gl,B3,t,Bj],0x288302414033~[W,B2,Gl,B3,Q,BY]]
def δg:=@ξT5 δg_c (by decide +kernel)
abbrev δh_c:List C:=[0x1194861411~[AV,Fk,Fl,AU,D3,g,W],0x1194861411~[AV,Fk,Fl,N,D3,g,W],0x10451860a82a~[Bl,(L B (A CA (K 12))),FW,(L B (S (.neg (A (S (A r Bh) k) DY)) U)),f,t,(L Ag j)],0x62290305022~[Bl,FN,Eg,FX,(L (K 26) (S (A r Bn) q)),AQ,z],0x8832860a82a~[Bl,(L B (A (S E1 (M 8 q)) A4)),Fw,Fx,g,N,AQ],0x530c820c11~[Bl,(L B (S (S (S AB j) l) q)),AQ,Fo,z,(L B (S CC U)),Bm],0x230c8182803a~[Bv,F0,F2,N,g,(T r By),(T q BL)],0x4431461819~[Bv,(L B (S Bi (S (A (A k i) r) A2))),z,m,CE,(T j Ar),(T q Ag)],0x230c8182803a~[Bv,(L B (S CT U)),F2,Bf,z,(T r By),(T q BL)],0x4298430c11~[Am,(L B (.neg (S (S (S AI i) r) l))),(L B (A (S q i) Bi)),C7,BB,(L Ag k),(T j Ag)],0x11411~[(L B (S (A l C0) AB)),(L B (S AB C0)),(T l B)],0x31045186029~[s,CV,Fm,h,Q,BC,BB],0x8c408e0a02a~[s,BA,EL,EM,Cc,I,Q],0x21845186029~[s,Bx,Fm,h,Q,BB,BC],0x1146182c03a~[s,Bx,Gf,BE,Bm,Q],0x231061819~[s,(L B (S (.neg (A (S (A j Bg) k) (S (A (A i k) r) A2))) U)),g,Bf,CE,Q],0x1146182c03a~[s,Ej,Gf,BI,Bm,Q],0x288c3206029~[s,(L B (S (S (A (M 8 j) (M 20 r)) BV) U)),(L B (A (S i j) AI)),CD,BB,Q,Af],0x8a61903821~[s,(L B (S (S CO r) CR)),Fo,z,I,Bm,Q],0x8c408e0a02a~[s,z,EL,EM,Cc,I,Q],0xa3110305822~[W,(L B (A (S (A Ec Bg) Ba) By)),Eg,FX,AQ,g,(L Ag k)],0x44194305822~[W,(L B (A (S (A (S E1 (M 8 q)) Bg) Bh) By)),Fw,Fx,g,AU,AQ],0x18642860a02a~[W,(L B CA),FW,m,N,(T i B),(T r Ag)],0x14c21860b02a~[W,B2,B3,(L B (S (.neg (A Ei CG)) U)),Q,CE,BY],0x14c208e0b02a~[W,B2,B3,(L B (S (.neg Ei) U)),Q,CE,BY],0x14c208e0b02a~[W,B2,(L B (S AI CG)),(T Ei (K 28)),Q,CE,BY]]
def δh:=@ξT6 δh_c (by decide +kernel)
abbrev δi_c:List C:=[0x23102581c12~[AV,D3,FT,(L B (S (S AB Cf) Ac)),AU,BH,Ak],0x47310650d031~[FJ,(L B (S (S (A CX (M 20 l)) C5) U)),B0,z,N,I,Bk,BM],0x186221c305022~[Bl,FN,Ed,(T Ee (K 26)),(L B (S AB CF)),AQ,z,(T r By)],0x8c409cb05422~[Aj,(L B (A (S A0 Bg) Bn)),FT,(L B (S (.neg (A (S (A Ac Ba) j) Cf)) U)),(L B (S AB Cf)),N,BH,Ak],0x46394241c11~[Aj,(L B (S AN Cf)),N,(L B (A (S k l) AB)),h,AH,BB,Ak],0x18271411~[(L B (S A2 C0)),(L B (S (A (A AB C0) Ag) Ac)),Az,(T l By),(T r BF)],0x308612c14032~[Ab,F4,F5,F7,(L B (S (.neg (A F6 CG)) U)),t,BH],0x308272c14032~[Ab,F4,F5,(L B (S (.neg F6) U)),F7,t,BH],0xa4398430c11~[Ab,(L B (S AI (S (A (A i l) r) AN))),Fh,t,I,(T Ac AP),Bf,Bj],0x4520ce182c03a~[s,(L B (A D5 A4)),CY,B0,BA,AU,m,Q],0x4520ce182c03a~[s,(L B (A (S (A D5 Ba) Bn) By)),CY,B0,z,AU,m,Q],0x44384a38281a~[s,BA,(L B (S (S (S AB Ac) i) k)),f,(L B (S (.neg (A (S (A r Bh) k) (S (A (A Ac k) l) Bi))) U)),d,AU,t],0x110c128e0a82a~[s,BA,B0,(L B Ft),Fr,BB,Cc,Q],0x110c138e0a82a~[s,BA,B0,CY,(L B Ft),BB,Cc,Q],0x4430ce182c03a~[s,(L B CT),(L B (S (.neg (A (S (A Ac Bg) r) (S (A (A j r) k) A2))) U)),(L B (S (S (S AN j) i) r)),z,I,N,Q],0x8c4194383d03a~[s,(L B (S D5 k)),CY,B0,BA,AU,BB,Q],0x8c4184b050042~[s,(L B (S D5 k)),B0,Fr,BA,Cc,BB,Q],0x438865306029~[s,(L B (S (S (A C5 (M 20 i)) BV) U)),(L B (A (S k r) AN)),h,(L B (A (S U i) Bi)),BZ,B1,BC],0x184519c305022~[W,(L B CA),EU,(L B (S (.neg (A EW DY)) U)),EY,m,t,BH],0x184519c305022~[W,(L B CA),EU,(L B (S (.neg EW) U)),EY,m,t,BH],0x186221c305022~[W,(L B (S Ec U)),Ed,(L B (S (.neg (A Ee CF)) U)),FS,t,z,BH],0x186221c305022~[W,(L B (S Ec U)),Ed,(L B (S (.neg Ee) U)),FS,t,z,BH],0x3208a70c11~[W,(L B (S (S (S AN j) l) q)),(L B (S (A (A Be EQ) Ag) Ac)),(T EQ Bw),t,N,A1]]
def δi:=@ξT7 δi_c (by decide +kernel)
abbrev δj_c:List C:=[0x819841241412~[Bl,(L B (A (S U (A CF r)) AN)),(L B (A CF r)),Eg,AQ,(L B (A (S U (A Ac r)) Cg)),z,(T Ao Bw)],0x2394c408e0a02a~[s,BA,Fc,(L B (S (.neg Fd) U)),Cc,Ff,m,Az,Q]]
def δj:=@ξT8 δj_c (by decide +kernel)
abbrev δk_c:List C:=[0x23a4a6090705022~[s,BA,Fc,AU,(L B (S (.neg (A Fd (S (A (A r j) AA) A2))) U)),Ff,m,D,Az,Q]]
def δk:=@ξT9 δk_c (by decide +kernel)
abbrev δl_c:List C:=[0x32994722501ea1509c12~[e,A7,Ad,H,D,N,d,O,I,V,g],0x32994722501ea1509c12~[e,A7,Ad,H,D,N,d,O,I,V,BI],0x198e42a5011469bc9412~[e,Aj,A7,P,H,D,m,N,d,I,y],0x26228a74a050bded2d022~[e,AW,Ad,H,D,d,V,P,N,I,AJ],0x3298874a1411411~[e,Ap,P,O,H,D,d,N,a,V,AX],0x41311471a4a8c19~[e,H,m,D,A3,d,P,N,I,W,Q],0x229887504694411~[e,H,D,Bp,P,O,AC,N,I,V,Q],0x122866114e94411~[e,H,D,o,h,AW,a,AX,P,N,AJ],0x2394c4504694411~[e,H,D,o,P,O,N,I,V,Bk,Q],0x33114509c494411~[e,H,D,AL,v,(L A4 l),h,O,N,I,y],0x321945384494411~[e,H,D,As,P,d,V,O,a,N,AX],0x2394c408d494411~[e,H,D,P,o,Am,N,I,V,Bk,Q],0x2394c408d494411~[e,H,D,P,o,AJ,N,I,V,Bk,Q],0x33102a388a94411~[e,H,D,m,Aj,d,P,Am,N,I,y],0x20988a38ca94411~[e,H,D,m,Aj,d,P,N,I,Am,Ak],0x20988a38ca94411~[e,H,D,m,AW,d,P,N,I,AJ,Ak],0x33102a388a94411~[e,H,D,m,AW,d,P,AJ,N,I,y],0x208cc451ca94411~[e,H,D,m,d,O,N,I,y,W,Q],0x208cc451ca94411~[e,H,D,m,AC,O,N,I,y,W,Q],0x2298811a8e94411~[e,H,D,d,P,Bp,AJ,N,I,V,Q],0x41982a115274411~[e,H,(L (S (M 8 i) (K 6)) (M 5 Ac)),D,m,Aj,P,Am,a,(L (K 6) i),N],0x1988a395280c11~[e,Bq,H,D,Bm,d,O,N,I,y],0x20cca395280c11~[x,AO,H,D,m,v,O,I,y,(L B (S j BF))],0x1988a395280c11~[x,(L B B4),H,D,m,v,O,b,I,y],0x228e54a061fa05c12~[x,g,AO,At,H,D,f,C6,O,b],0x11433152209d1c21~[x,H,o,Ay,Ak,D,h,a,AX,O,b],0x8ca38c244951c21~[x,H,f,D,GC,Ay,g,v,O,I,BM],0xc86128e14951c21~[x,H,f,D,GD,v,O,BM,I,b,g],0x209145198e94411~[x,H,D,o,a,AV,h,P,AK,W,Q],0x2394c4504694411~[x,H,D,o,P,O,b,I,h,Bk,Q]]
def δl:=@ξT10 δl_c (by decide +kernel)
abbrev δm_c:List C:=[0x222825198e94411~[x,H,D,o,At,AO,h,P,O,b,Q],0x228c24328e94411~[x,H,D,v,P,I,AK,Ad,g,h,t],0x31188a384a94411~[x,H,D,f,Gz,v,O,b,I,BM,g],0x21848651ca94411~[x,H,D,f,v,P,I,AK,W,BK,t],0x2184c451ca94411~[x,H,D,f,AC,P,b,I,W,BJ,Q],0x208cc451ca94411~[x,H,D,m,v,O,b,I,y,W,t],0x208cc451ca94411~[x,H,D,m,v,O,b,I,y,(L BF l),(L Bw q)],0x110a940c2a3c6bb09412~[Bd,Bb,o,P,Cx,a,H,D,h,b,Q],0x228e54a061fa05c12~[Bd,g,Bb,At,H,D,f,Az,O,b],0x222825198e94411~[Bd,H,D,o,a,Ay,h,P,O,b,Q],0x2184c451ca94411~[Bd,H,D,f,Az,P,b,a,W,Br,Q],0x32994722501ea1509c12~[c,A7,Ad,H,D,N,d,O,I,V,g],0x32994722501ea1509c12~[c,A7,Ad,H,D,N,d,O,I,V,BI],0x198e42a50114317c9412~[c,Aj,A7,P,H,D,m,N,d,I,y],0x26228a74a050c0452d022~[c,AW,Ad,H,D,d,V,P,N,I,AJ],0x3298874a1411411~[c,Ap,P,O,H,D,d,N,a,V,AX],0x41311471a4a8c19~[c,H,m,D,A3,d,P,N,I,W,Q],0x229887504694411~[c,H,D,Bp,P,O,AC,N,I,V,Q],0x122866288e94411~[c,H,D,o,Aj,V,a,AX,P,N,Am],0x122866114e94411~[c,H,D,o,h,AW,a,AX,P,N,AJ],0x2394c4504694411~[c,H,D,o,P,O,N,I,V,Bk,Q],0x33114509c494411~[c,H,D,AL,v,(L A4 l),h,O,N,I,y],0x321945384494411~[c,H,D,As,P,d,V,O,a,N,AX],0x2394c408d494411~[c,H,D,P,o,Am,N,I,V,Bk,Q],0x2394c408d494411~[c,H,D,P,o,AJ,N,I,V,Bk,Q],0x33102a388a94411~[c,H,D,m,Aj,d,P,Am,N,I,y],0x20988a38ca94411~[c,H,D,m,Aj,d,P,N,I,Am,Ak],0x20988a38ca94411~[c,H,D,m,AW,d,P,N,I,AJ,Ak],0x33102a388a94411~[c,H,D,m,AW,d,P,AJ,N,I,y],0x208cc451ca94411~[c,H,D,m,d,O,N,I,y,W,Q]]
def δm:=@ξT10 δm_c (by decide +kernel)
abbrev δn_c:List C:=[0x208cc451ca94411~[c,H,D,m,AC,O,N,I,y,W,Q],0x2298811a8e94411~[c,H,D,d,P,Bp,AJ,N,I,V,Q],0x1988a395280c11~[c,Bq,H,D,Bm,d,O,N,I,y],0x20cca395280c11~[w,AO,H,D,m,v,O,I,y,(L B (S j BF))],0x1988a395280c11~[w,(L B B4),H,D,m,v,O,b,I,y],0x228e54a061fa05c12~[w,g,AO,At,H,D,f,C6,O,b],0x11433152209d1c21~[w,H,o,Ay,Ak,D,h,a,AX,O,b],0x8ca38c244951c21~[w,H,f,D,GC,Ay,g,v,O,I,BM],0xc86128e14951c21~[w,H,f,D,GD,v,O,BM,I,b,g],0x209145198e94411~[w,H,D,o,a,AV,h,P,AK,W,Q],0x2394c4504694411~[w,H,D,o,P,O,b,I,h,Bk,Q],0x222825198e94411~[w,H,D,o,At,AO,h,P,O,b,Q],0x228c24328e94411~[w,H,D,v,P,I,AK,Ad,g,h,t],0x31188a384a94411~[w,H,D,f,Gz,v,O,b,I,BM,g],0x21848651ca94411~[w,H,D,f,v,P,I,AK,W,BK,t],0x2184c451ca94411~[w,H,D,f,AC,P,b,I,W,BJ,Q],0x208cc451ca94411~[w,H,D,m,v,O,b,I,y,W,t],0x208cc451ca94411~[w,H,D,m,v,O,b,I,y,(L BF l),(L Bw q)],0x110a940c2a3c33709412~[Bc,Bb,o,P,Cx,a,H,D,h,b,Q],0x228e54a061fa05c12~[Bc,g,Bb,At,H,D,f,Az,O,b],0x222825198e94411~[Bc,H,D,o,a,Ay,h,P,O,b,Q],0x2184c451ca94411~[Bc,H,D,f,Az,P,b,a,W,Br,Q],0x662a48241c3388bdb67c9a~[Ah,DB,HV,DC,DD,Ai,AF,DE,AM,Cv,Aq],0x662a48241c3388bdb67c9a~[Ah,DB,HV,DC,DD,Ai,AF,DE,AM,Du,Aq],0x662a48241c3388bdb67c9a~[Ah,DB,H1,DC,DD,Ai,AF,DE,AM,Cv,Aq],0x662a48241c3388bdb67c9a~[Ah,DB,H1,DC,DD,Ai,AF,DE,AM,Du,Aq],0x682a8823983388bdb67c9a~[Ah,DF,HW,BT,DG,Ai,AF,BS,AM,Cs,Aq],0x682a8823983388bdb67c9a~[Ah,DF,HW,BT,DG,Ai,AF,BS,AM,DH,Aq],0x682a8823983388bdb67c9a~[Ah,DF,H2,BT,DG,Ai,AF,BS,AM,Cs,Aq],0x682a8823983388bdb67c9a~[Ah,DF,H2,BT,DG,Ai,AF,BS,AM,DH,Aq]]
def δn:=@ξT10 δn_c (by decide +kernel)
abbrev δo_c:List C:=[0x14441c622a43f40bdb67c9a~[Ah,BQ,(T (A (A (A (A (A GK (M 1445824 k)) Cb) Av) Aw) (M 2007176 AR)) B),HX,HY,Ai,Aq,Bt,Bu,AF,BS],0x14441c622a43f40bdb67c9a~[Ah,BQ,(T (A (A (A (A (A Hs (M 1450624 k)) Cb) Av) Aw) (M 1978376 AR)) B),HX,HY,Ai,Aq,Bt,Bu,AF,BS],0x682a4823983f40bdb67c9a~[Ah,Bs,HT,BT,DA,Ai,AF,Cw,AM,Cs,Aq],0x682a4823983f40bdb67c9a~[Ah,Bs,HT,BT,DA,Ai,AF,Cw,AM,DH,Aq],0x682a4823983f40bdb67c9a~[Ah,Bs,H0,BT,DA,Ai,AF,Cw,AM,Cs,Aq],0x682a4823983f40bdb67c9a~[Ah,Bs,H0,BT,DA,Ai,AF,Cw,AM,DH,Aq],0x662a0823a541db67c99~[Ah,Hz,Ds,Dt,Bt,Ai,AF,Bu,AM,Cv,Aq],0x662a0823a541db67c99~[Ah,Hz,Ds,Dt,Bt,Ai,AF,Bu,AM,Du,Aq],0x662a0823a541db67c99~[Ah,HE,Ds,Dt,Bt,Ai,AF,Bu,AM,Cv,Aq],0x662a0823a541db67c99~[Ah,HE,Ds,Dt,Bt,Ai,AF,Bu,AM,Du,Aq]]
def δo:=@ξT10 δo_c (by decide +kernel)
abbrev δp_c:List C:=[0x165228664a0223c11~[e,o,AL,W,H,D,At,Ae,O,N,h,Al],0x4b228254a0663c11~[e,o,a,Ap,H,D,Af,A8,Co,N,n,Q],0x64299495a0223c11~[e,o,As,Aa,H,n,D,O,I,V,N,g],0x16538cca22501ea1509c12~[e,A7,An,H,D,N,O,I,z,AH,Af,AD],0x6b328a74a022b02c09c12~[e,A7,AW,Aa,H,D,d,V,O,I,n,A1],0xd66514e940450fe002dc22~[e,AL,AE,Aa,H,D,d,Af,O,I,n,A1],0x5994521d280c1bfdcb4393a05f02b~[e,AL,AE,An,H,D,AH,N,V,O,I,Al],0x2988b524e80c1bfdcb7d907199f03b~[e,AL,Ap,An,H,AH,D,O,Al,N,I,V],0x166205474a0584570cc7d907199f03b~[e,AL,Ap,Dy,H,D,v,A8,(L BL l),N,I,Al],0xc45a8a93a0306ff72d926a24c6833~[e,AL,As,An,H,AH,D,V,O,Al,N,I],0x430988a4a0ab3c11~[e,u,p,m,H,D,P,N,a,W,(L B (S A4 i)),BZ],0x621d2828563172d8f29022~[e,Aj,A7,Dd,p,P,V,H,D,d,N,I],0x163298874a02a933a896c1a~[e,Aj,P,HL,H,D,d,N,I,m,y,Cp],0x163298874a02a933a896c1a~[e,Aj,P,AS,H,D,d,N,I,m,y,Cp],0xc40a8e9415631411~[e,Aj,Dd,p,V,H,D,d,P,Am,N,I],0x6b298874a02a933a896c1a~[e,AW,A8,(T A5 AP),H,D,d,N,I,Bm,n,y],0xcab31d280915fe0eca412~[e,AW,P,Aa,Dw,H,D,v,I,n,Bm,y],0x2ca3311274045267512d022~[e,AE,o,P,H,d,D,N,a,Ae,m,BO],0x1661a8e522501ea1509c12~[e,AE,Ad,H,D,N,V,d,O,Ae,I,n],0x1661a8a722501ea1509c12~[e,AE,Ad,H,D,N,d,Af,O,Ae,I,n],0x1671994522501ea1509c12~[e,AE,An,H,D,N,V,O,I,g,AH,AD],0x1671994522501ea1509c12~[e,AE,An,H,D,N,Af,O,I,z,AH,AD],0x163328e522501ea1509c12~[e,AE,Ax,H,D,N,V,d,O,I,g,AD],0x1632988a3a501f9b009c12~[e,Ap,Ad,H,D,d,O,N,I,V,Ae,n],0x1632988a3a501f9b009c12~[e,Ap,Ad,H,D,d,O,N,I,Af,Ae,n],0x6b2988752501f9b009c12~[e,Ap,An,H,D,O,AH,N,I,V,AD,g],0x6b310e94142a933a886342a~[e,As,A8,Dy,m,H,D,v,N,I,Al,z],0x5994519d2809203780ac12~[e,As,Aa,Dw,H,D,v,z,Af,O,I,n],0xb1988a29d280f50a805f42a~[e,As,Ad,H,D,d,V,O,N,I,Ae,n],0xb1988551d280f50a805f42a~[e,As,Ad,H,D,d,O,Af,N,I,Ae,n]]
def δp:=@ξT11 δp_c (by decide +kernel)
abbrev δq_c:List C:=[0x33116a2a4e80f50a805f42a~[e,As,An,H,AH,D,V,O,AD,N,I,g],0x4b2282548cc74411~[e,H,o,a,As,D,Af,A8,Co,N,n,Q],0x45311411a5674411~[e,H,u,p,D,Bp,P,O,N,I,V,Q],0x822a823325674411~[e,H,u,p,D,At,AL,P,O,V,BZ,N],0x25328e458c494411~[e,H,D,Bp,Ck,Aa,N,d,P,I,V,Am],0x16229141198e94411~[e,H,D,o,a,AE,A8,Co,N,m,Q,n],0x825a8a3098e94411~[e,H,D,o,a,(L Ag B4),Ae,V,O,Al,Q,N],0x4b28cc1228e94411~[e,H,D,o,O,Aa,B9,a,Br,Af,n,Q],0x163314820a8e94411~[e,H,D,o,P,A7,Q,N,V,a,Ae,BO],0x653116a384494411~[e,H,D,AL,Aa,d,O,Al,N,I,Af,A1],0x472182a2ac694411~[e,H,D,u,p,V,P,W,I,N,B1,Q],0x413114558ce94411~[e,H,D,u,C4,p,V,P,N,I,W,Q],0x25328e458c494411~[e,H,D,Ad,C1,Aa,N,d,P,I,V,Am],0x25328e458c494411~[e,H,D,Ad,C1,Aa,N,d,P,I,V,AJ],0x16339422311494411~[e,H,D,O,N,I,An,(T l BL),h,AH,z,n],0x41311472ac694411~[e,H,D,Gv,p,h,d,P,N,I,W,Q],0x4b29887504694411~[e,H,D,Ax,P,O,Az,N,I,V,A6,Q],0x4b29887504694411~[e,H,D,Ax,P,O,AC,N,I,V,A6,Q],0x1622994119c894411~[e,H,D,AE,o,a,A8,O,I,m,Ak,n],0x6559947204494411~[e,H,D,Ap,Aa,N,v,O,I,n,Af,z],0x6559947204494411~[e,H,D,Ap,Aa,N,d,O,I,n,V,g],0x6559947204494411~[e,H,D,Ap,Aa,N,d,O,I,n,Af,z],0x6559947204494411~[e,H,D,Ap,Aa,N,Az,O,I,n,V,g],0x163288c451c294411~[e,H,D,Ap,d,O,N,I,Ak,Af,Ae,n],0x163114c451c294411~[e,H,D,Ap,Az,O,N,a,V,B8,Ae,BO],0x653116a384494411~[e,H,D,As,Aa,Az,O,n,N,I,V,g],0x59066289470a51c21~[e,H,D,As,d,O,Ak,Af,I,Ae,N,n],0x58c86128a70a51c21~[e,H,D,As,Az,V,O,B8,a,N,Ae,BO],0x4b2988708d494411~[e,H,D,P,Ax,Am,Az,N,I,V,A6,Q],0x4b2988708d494411~[e,H,D,P,Ax,Am,AC,N,I,V,A6,Q]]
def δq:=@ξT11 δq_c (by decide +kernel)
abbrev δr_c:List C:=[0x4b2988708d494411~[e,H,D,P,Ax,AJ,AC,N,I,V,A6,Q],0xe121563119494411~[e,H,D,P,I,u,Ck,p,V,N,Am,B1],0x16328446228e94411~[e,H,D,d,O,N,I,Ax,(T l Ag),h,z,n],0x41214cb1a8e94411~[e,H,D,d,P,FC,p,I,m,N,W,Q],0x4b298811a8e94411~[e,H,D,Az,P,Ax,AJ,N,I,V,A6,Q],0x41311472ac694411~[e,H,D,C4,p,V,d,P,N,I,W,Q],0x47310a94046a8a2f616c1a~[e,Ck,P,u,p,H,D,V,N,I,B1,Q],0x2c854a06111e35d814f168d2b023~[x,BN,AO,o,AS,P,a,H,D,f,b,Dx],0x10a940c2259effcc14d82a52b023~[x,BN,AO,u,p,H3,P,At,H,D,f,b],0x1632994722501ea1509c12~[x,BN,Ax,H,D,b,AC,O,I,V,z,Al],0x194509169408f0bded2d022~[x,AV,o,HJ,H,D,Aa,AK,P,h,O,I],0x622d43395280f50a805f42a~[x,C9,Ax,H,D,V,AC,y,O,Al,b,I],0x2450cc24a0ab3c11~[x,u,p,f,H,D,AV,a,AX,P,AK,W],0x20943305282acfc21~[x,u,p,f,H,D,Ay,a,AX,O,Ak,b],0x4650c244a0ab3c11~[x,u,p,f,H,D,AK,AV,BE,O,I,Ak],0x430988a4a0ab3c11~[x,u,p,f,H,D,P,b,I,W,BJ,Q],0x82504664a0ab3c11~[x,u,p,f,H,D,At,Ay,P,O,Q,b],0x82504664a0ab3c11~[x,u,p,f,H,D,At,Bq,P,O,Q,b],0x8a199220a0ab3c11~[x,u,p,f,H,Bq,Q,D,a,AX,O,b],0x116a09528188f3823d2d022~[x,Ay,o,AS,a,H,D,f,P,O,Dx,b],0x198894142a59e685fe18c1a~[x,A3,u,p,P,Bq,f,H,D,b,a,g],0x8a44a02a32cfe3f025422~[x,p,u,(L BX BD),a,P,Bp,H,D,b,h,Q],0x8b285474a046fa05c12~[x,g,a,Da,H,D,(L BX Ac),P,p,f,(T AG U),b],0x245152818967fa05c12~[x,g,An,AS,AV,At,H,D,f,P,AK,W],0x4b19945484e44411~[x,H,BN,o,AO,D,h,O,a,Ae,Al,Ak],0x162298830a9274411~[x,H,C3,D,O,Ad,Ae,b,I,h,t,n],0x162298830a9274411~[x,H,Ci,D,O,Ad,Ae,b,I,h,t,n],0x588aa1992121d1c21~[x,H,u,Aa,Ay,D,a,Br,O,h,t,Al],0x4b2a866090e94411~[x,H,D,o,Aa,Bq,a,Br,O,h,Al,t],0x4b51481198e94411~[x,H,D,o,At,AO,Aa,b,h,O,Al,t]]
def δr:=@ξT11 δr_c (by decide +kernel)
abbrev δs_c:List C:=[0x472054558cc94411~[x,H,D,a,u,p,h,P,W,b,(T Ac BX),Cj],0x41228e558cc94411~[x,H,D,a,(T BD (K 9)),p,h,AC,P,b,W,Q],0x162298830a8e94411~[x,H,D,Ch,O,Ad,Ae,b,I,h,t,n],0x8b128a1198e94411~[x,H,D,u,a,Da,Aa,h,O,Cj,n,b],0x41228ab198e94411~[x,H,D,u,a,(T BD BX),p,h,P,b,W,Q],0x16251481198e94411~[x,H,D,u,At,Ay,Aa,b,h,O,t,Al],0x4b2902a198e94411~[x,H,D,An,a,Ax,P,W,b,h,A6,Q],0x451848652ce94411~[x,H,D,An,AS,P,I,AK,Ad,g,h,t],0x41190ca2ace94411~[x,H,D,An,AS,f,P,a,AK,Br,W,Q],0x9655250131c9383b4a412~[Bd,Bb,Cx,o,a,AS,H,D,O,f,Dv,Ak],0x20cc94142259f77648c12~[Bd,Bb,u,p,Cx,P,f,H,D,a,(L A4 i),b],0x3116a1952809f19208c12~[Bd,Bb,An,HH,H,D,V,y,O,AD,b,I],0x82504664a0ab3c11~[Bd,u,p,f,H,D,a,Ay,P,O,Q,b],0x96451528184fa04f0a412~[Bd,Ay,o,AS,a,H,D,f,O,b,Dv,Ak],0x59142398614951c21~[Bd,H,f,D,Ay,a,I,v,GB,O,b,Cp],0x1622988a08ce94411~[Bd,H,D,v,Ad,P,O,b,I,h,Cl,AD],0x162184c451ca94411~[Bd,H,D,f,v,P,b,I,W,BK,Cl,AD],0x162184c451ca94411~[Bd,H,D,m,v,P,b,I,W,y,Cl,AD],0x165228664a0223c11~[c,o,AL,W,H,D,At,Ae,O,N,h,Al],0x4b228254a0663c11~[c,o,a,Ap,H,D,Af,A8,Co,N,n,Q],0x64299495a0223c11~[c,o,As,Aa,H,n,D,O,I,V,N,g],0x16538cca22501ea1509c12~[c,A7,An,H,D,N,O,I,z,AH,Af,AD],0x6b328a74a022b02c09c12~[c,A7,AW,Aa,H,D,d,V,O,I,n,A1],0xd66514e940450fe002dc22~[c,AL,AE,Aa,H,D,d,Af,O,I,n,A1],0x5994521d280c145fcb43dea05f02b~[c,AL,AE,An,H,D,AH,N,V,O,I,Al],0x2988b524e80c145fcb7da20599f03b~[c,AL,Ap,An,H,AH,D,O,Al,N,I,V],0x166205474a0583922cc7da20599f03b~[c,AL,Ap,Dy,H,D,v,A8,(L BL l),N,I,Al],0xc45a8a93a030517f2d92e404c6833~[c,AL,As,An,H,AH,D,V,O,Al,N,I],0x430988a4a0ab3c11~[c,u,p,m,H,D,P,N,a,W,(L B (S A4 i)),BZ],0x621d282856316f2f729022~[c,Aj,A7,Dd,p,P,V,H,D,d,N,I]]
def δs:=@ξT11 δs_c (by decide +kernel)
abbrev δt_c:List C:=[0x163298874a02a93ab096c1a~[c,Aj,P,HL,H,D,d,N,I,m,y,Cp],0x163298874a02a93ab096c1a~[c,Aj,P,AS,H,D,d,N,I,m,y,Cp],0xc40a8e9415631411~[c,Aj,Dd,p,V,H,D,d,P,Am,N,I],0x6b298874a02a93ab096c1a~[c,AW,A8,(T A5 AP),H,D,d,N,I,Bm,n,y],0xcab31d280915ff3aca412~[c,AW,P,Aa,Dw,H,D,v,I,n,Bm,y],0x2ca3311274045275612d022~[c,AE,o,P,H,d,D,N,a,Ae,m,BO],0x1661a8e522501ea1509c12~[c,AE,Ad,H,D,N,V,d,O,Ae,I,n],0x1661a8a722501ea1509c12~[c,AE,Ad,H,D,N,d,Af,O,Ae,I,n],0x1671994522501ea1509c12~[c,AE,An,H,D,N,V,O,I,g,AH,AD],0x1671994522501ea1509c12~[c,AE,An,H,D,N,Af,O,I,z,AH,AD],0x163328e522501ea1509c12~[c,AE,Ax,H,D,N,V,d,O,I,g,AD],0x1632988a3a501f9b009c12~[c,Ap,Ad,H,D,d,O,N,I,V,Ae,n],0x1632988a3a501f9b009c12~[c,Ap,Ad,H,D,d,O,N,I,Af,Ae,n],0x6b2988752501f9b009c12~[c,Ap,An,H,D,O,AH,N,I,V,AD,g],0x6b310e94142a93ab086342a~[c,As,A8,Dy,m,H,D,v,N,I,Al,z],0x5994519d2809203780ac12~[c,As,Aa,Dw,H,D,v,z,Af,O,I,n],0xb1988a29d280f50a805f42a~[c,As,Ad,H,D,d,V,O,N,I,Ae,n],0xb1988551d280f50a805f42a~[c,As,Ad,H,D,d,O,Af,N,I,Ae,n],0x33116a2a4e80f50a805f42a~[c,As,An,H,AH,D,V,O,AD,N,I,g],0x4b2282548cc74411~[c,H,o,a,As,D,Af,A8,Co,N,n,Q],0x45311411a5674411~[c,H,u,p,D,Bp,P,O,N,I,V,Q],0x822a823325674411~[c,H,u,p,D,At,AL,P,O,V,BZ,N],0x25328e458c494411~[c,H,D,Bp,Ck,Aa,N,d,P,I,V,Am],0x16229141198e94411~[c,H,D,o,a,AE,A8,Co,N,m,Q,n],0x825a8a3098e94411~[c,H,D,o,a,(L Ag B4),Ae,V,O,Al,Q,N],0x4b28cc1228e94411~[c,H,D,o,O,Aa,B9,a,Br,Af,n,Q],0x163308a40a8e94411~[c,H,D,o,P,A7,N,V,Q,a,Ae,BO],0x653116a384494411~[c,H,D,AL,Aa,d,O,Al,N,I,Af,A1],0x472182a2ac694411~[c,H,D,u,p,V,P,W,I,N,B1,Q],0x413114558ce94411~[c,H,D,u,C4,p,V,P,N,I,W,Q]]
def δt:=@ξT11 δt_c (by decide +kernel)
abbrev δu_c:List C:=[0x25328e458c494411~[c,H,D,Ad,C1,Aa,N,d,P,I,V,Am],0x25328e458c494411~[c,H,D,Ad,C1,Aa,N,d,P,I,V,AJ],0x16339422311494411~[c,H,D,O,N,I,An,(T l BL),h,AH,z,n],0x41311472ac694411~[c,H,D,Gv,p,h,d,P,N,I,W,Q],0x4b29887504694411~[c,H,D,Ax,P,O,Az,N,I,V,A6,Q],0x4b29887504694411~[c,H,D,Ax,P,O,AC,N,I,V,A6,Q],0x1622994119c894411~[c,H,D,AE,o,a,A8,O,I,m,Ak,n],0x6559947204494411~[c,H,D,Ap,Aa,N,v,O,I,n,Af,z],0x6559947204494411~[c,H,D,Ap,Aa,N,d,O,I,n,V,g],0x6559947204494411~[c,H,D,Ap,Aa,N,d,O,I,n,Af,z],0x6559947204494411~[c,H,D,Ap,Aa,N,Az,O,I,n,V,g],0x163288c451c294411~[c,H,D,Ap,d,O,N,I,Ak,Af,Ae,n],0x163114c451c294411~[c,H,D,Ap,Az,O,N,a,V,B8,Ae,BO],0x653116a384494411~[c,H,D,As,Aa,Az,O,n,N,I,V,g],0x59066289470a51c21~[c,H,D,As,d,O,Ak,Af,I,Ae,N,n],0x58c86128a70a51c21~[c,H,D,As,Az,V,O,B8,a,N,Ae,BO],0x4b2988708d494411~[c,H,D,P,Ax,Am,Az,N,I,V,A6,Q],0x4b2988708d494411~[c,H,D,P,Ax,Am,AC,N,I,V,A6,Q],0x4b2988708d494411~[c,H,D,P,Ax,AJ,AC,N,I,V,A6,Q],0xe121563119494411~[c,H,D,P,I,u,Ck,p,V,N,Am,B1],0x16328446228e94411~[c,H,D,d,O,N,I,Ax,(T l Ag),h,z,n],0x41214cb1a8e94411~[c,H,D,d,P,FC,p,I,m,N,W,Q],0x4b298811a8e94411~[c,H,D,Az,P,Ax,AJ,N,I,V,A6,Q],0x41311472ac694411~[c,H,D,C4,p,V,d,P,N,I,W,Q],0x47310a94046a86f6616c1a~[c,Ck,P,u,p,H,D,V,N,I,B1,Q],0x2c854a06111e19b814f4ecd2b023~[w,BN,AO,o,AS,P,a,H,D,f,b,Dx],0x10a940c2259ee3ac14dbae52b023~[w,BN,AO,u,p,H3,P,At,H,D,f,b],0x1632994722501ea1509c12~[w,BN,Ax,H,D,b,AC,O,I,V,z,Al],0x194509169408f0c0452d022~[w,AV,o,HJ,H,D,Aa,AK,P,h,O,I],0x622d43395280f50a805f42a~[w,C9,Ax,H,D,V,AC,y,O,Al,b,I]]
def δu:=@ξT11 δu_c (by decide +kernel)
abbrev δv_c:List C:=[0x2450cc24a0ab3c11~[w,u,p,f,H,D,AV,a,AX,P,AK,W],0x20943305282acfc21~[w,u,p,f,H,D,Ay,a,AX,O,Ak,b],0x4650c244a0ab3c11~[w,u,p,f,H,D,AK,AV,BE,O,I,Ak],0x430988a4a0ab3c11~[w,u,p,f,H,D,P,b,I,W,BJ,Q],0x82504664a0ab3c11~[w,u,p,f,H,D,At,Ay,P,O,Q,b],0x82504664a0ab3c11~[w,u,p,f,H,D,At,Bq,P,O,Q,b],0x8a199220a0ab3c11~[w,u,p,f,H,Bq,Q,D,a,AX,O,b],0x116a09528188f3823d2d022~[w,Ay,o,AS,a,H,D,f,P,O,Dx,b],0x198894142a59e7129e18c1a~[w,A3,u,p,P,Bq,f,H,D,b,a,g],0x114894054659e1c3027422~[w,p,u,(L BX BD),a,P,Bp,H,D,b,h,Q],0x8b285474a046fa05c12~[w,g,a,Da,H,D,(L BX Ac),P,p,f,(T AG U),b],0x245152818967fa05c12~[w,g,An,AS,AV,At,H,D,f,P,AK,W],0x4b19945484e44411~[w,H,BN,o,AO,D,h,O,a,Ae,Al,Ak],0x162298830a9274411~[w,H,C3,D,O,Ad,Ae,b,I,h,t,n],0x162298830a9274411~[w,H,Ci,D,O,Ad,Ae,b,I,h,t,n],0x588aa1992121d1c21~[w,H,u,Aa,Ay,D,a,Br,O,h,t,Al],0x4b2a866090e94411~[w,H,D,o,Aa,Bq,a,Br,O,h,Al,t],0x4b51481198e94411~[w,H,D,o,At,AO,Aa,b,h,O,Al,t],0x472054558cc94411~[w,H,D,a,u,p,h,P,W,b,(T Ac BX),Cj],0x41228e558cc94411~[w,H,D,a,(T BD (K 9)),p,h,AC,P,b,W,Q],0x162298830a8e94411~[w,H,D,Ch,O,Ad,Ae,b,I,h,t,n],0x8b128a1198e94411~[w,H,D,u,a,Da,Aa,h,O,Cj,n,b],0x41228ab198e94411~[w,H,D,u,a,(T BD BX),p,h,P,b,W,Q],0x16251481198e94411~[w,H,D,u,At,Ay,Aa,b,h,O,t,Al],0x4b2902a198e94411~[w,H,D,An,a,Ax,P,W,b,h,A6,Q],0x451848652ce94411~[w,H,D,An,AS,P,I,AK,Ad,g,h,t],0x41190ca2ace94411~[w,H,D,An,AS,f,P,a,AK,Br,W,Q],0x9655250131c9383b4a412~[Bc,Bb,Cx,o,a,AS,H,D,O,f,Dv,Ak],0x198894142259f3f248c12~[Bc,Bb,u,p,Cx,P,f,H,D,b,a,(L A4 i)],0x3116a1952809f19208c12~[Bc,Bb,An,HH,H,D,V,y,O,AD,b,I]]
def δv:=@ξT11 δv_c (by decide +kernel)
abbrev δw_c:List C:=[0x82504664a0ab3c11~[Bc,u,p,f,H,D,a,Ay,P,O,Q,b],0x96451528184fa04f0a412~[Bc,Ay,o,AS,a,H,D,f,O,b,Dv,Ak],0x59142398614951c21~[Bc,H,f,D,Ay,a,I,v,GB,O,b,Cp],0x1622988a08ce94411~[Bc,H,D,v,Ad,P,O,b,I,h,Cl,AD],0x162184c451ca94411~[Bc,H,D,f,v,P,b,I,W,BK,Cl,AD],0x162184c451ca94411~[Bc,H,D,m,v,P,b,I,W,y,Cl,AD],0x261a964125053c11~[AZ,C3,f,H,D,Bo,N,Au,O,BK,I,Ab],0x2a3aca44a062fa05c12~[AZ,g,Bo,a,H,D,N,f,Au,C6,O,Ab],0x2a3aca44a062fa05c12~[AZ,g,Bo,At,H,D,N,f,Au,v,O,Ab],0x4122866595274411~[AZ,H,Ci,D,h,Au,a,A3,O,N,Ab,Q],0x412906652d274411~[AZ,H,Ci,D,Au,O,a,Ad,N,h,Ab,Q],0x14130d65208e94411~[AZ,H,D,Ch,Bo,N,h,Au,a,I,Ab,(T AR U)],0x472988a08d694411~[AZ,H,D,Au,Ch,Ab,O,N,I,h,Bk,Q],0x6130947590a94411~[AZ,H,D,f,Bo,Au,v,O,A3,I,Ab,g],0x6620547588a94411~[AZ,H,D,f,Dc,Cm,d,O,W,N,I,g],0x6622827588a94411~[AZ,H,D,f,Dc,Au,v,Ab,O,N,I,g],0x64328e1588a94411~[AZ,H,D,f,Db,Cm,W,d,O,I,N,g],0x64328eb088a94411~[AZ,H,D,f,Db,Ab,Au,v,O,I,N,g],0x430988a3aca94411~[AZ,H,D,f,Au,AC,O,N,I,Ab,BJ,Q],0x6620547588a94411~[AZ,H,D,m,Aj,Cm,d,P,Am,N,I,y],0x411988a3aca94411~[AZ,H,D,m,Au,v,O,N,I,y,Ab,t],0x261a964125053c11~[AY,C3,f,H,D,Bo,N,Au,O,BK,I,Ab],0x2a3aca44a062fa05c12~[AY,g,Bo,a,H,D,N,f,Au,C6,O,Ab],0x2a3aca44a062fa05c12~[AY,g,Bo,At,H,D,N,f,Au,v,O,Ab],0x4122866595274411~[AY,H,Ci,D,h,Au,a,A3,O,N,Ab,Q],0x412906652d274411~[AY,H,Ci,D,Au,O,a,Ad,N,h,Ab,Q],0x14130d65208e94411~[AY,H,D,Ch,Bo,N,h,Au,a,I,Ab,(T AR U)],0x472988a08d694411~[AY,H,D,Au,Ch,Ab,O,N,I,h,Bk,Q],0x6130947590a94411~[AY,H,D,f,Bo,Au,v,O,A3,I,Ab,g],0x6620547588a94411~[AY,H,D,f,Dc,Cm,d,O,W,N,I,g]]
def δw:=@ξT11 δw_c (by decide +kernel)
abbrev δx_c:List C:=[0x6622827588a94411~[AY,H,D,f,Dc,Au,v,Ab,O,N,I,g],0x64328e1588a94411~[AY,H,D,f,Db,Cm,W,d,O,I,N,g],0x64328eb088a94411~[AY,H,D,f,Db,Ab,Au,v,O,I,N,g],0x430988a3aca94411~[AY,H,D,f,Au,AC,O,N,I,Ab,BJ,Q],0x6620547588a94411~[AY,H,D,m,Aj,Cm,d,P,Am,N,I,y],0x411988a3aca94411~[AY,H,D,m,Au,v,O,N,I,y,Ab,t],0x288838c462a43f40bdb67c9a~[Ah,HM,(T (A (A (A (A (A (A (A (S Ep (M 4001624 k)) AT) BP) B5) Cb) Av) Aw) (M 2007176 AR)) B),HO,(L (A Cn k) B),(L (A CC U) B),Ai,Aq,Bt,Bu,AF,BS],0x288838c462a43f40bdb67c9a~[Ah,HM,(T (A (A (A (A (A (A (A (S Ew (M 4006424 k)) AT) BR) B6) Cb) Av) Aw) (M 1978376 AR)) B),HO,(L (A Cn k) B),(L (A CC U) B),Ai,Aq,Bt,Bu,AF,BS],0xe92984820d41b8eb12db67c9a~[Ah,Do,Hh,Dm,Cu,HZ,Dn,Ai,Bs,BQ,Dp,Dq],0xe92984820d41bff312db67c9a~[Ah,Do,Hw,Dm,Cu,HZ,Dn,Ai,Bs,BQ,Dp,Dq],0x18e820ca95a841db67c99~[Ah,(T (A (A (A (A (A (A (A (S (A (M 1553212 i) Df) Es) Ct) Et) B5) A9) Av) Aw) (M 2007176 j)) B),Ai,G2,Dh,G3,G4,G5,Di,(L (A Eu U) B),Bt,Cv],0x14e44a1661a841db67c99~[Ah,Hh,Ai,Dm,Cu,Bs,Dn,Do,Dp,(L j B),Dq,BQ],0x15043a5661a841db67c99~[Ah,(T (A (A (A (A (A (A (A (S (A (M 1553212 j) Df) Es) Ct) Et) B5) A9) Av) Aw) (M 2007176 Ac)) B),Ai,GU,Cu,Bs,Dh,GW,G0,Di,G1,BQ],0x24a33ad0622841db67c99~[Ah,(T (A (A (A (A (A (A (A (S (A (M 1553212 k) (M 6392000 r)) Dj) AT) BP) B5) A9) Av) Aw) (M 2007176 Ao)) B),Ai,G9,Cr,Hb,(L Ev B),Dk,He,Aq,(L k B),Cw],0x20eb310654a841db67c99~[Ah,(T (A (A (A (A (A (A (A (S (A (M 1553212 k) De) Dj) AT) BP) B5) A9) Av) Aw) (M 2007176 r)) B),Ai,Hm,Hn,(L (S k AB) U),Aq,Cr,Hp,Dk,Hr,Bu],0x1d0332ca922841db67c99~[Ah,(T (A (A (A (A (A GK B5) A9) Av) Aw) CI) B),Ai,GN,Cr,GO,AM,(L (A Cn r) B),GQ,Aq,Cs,GR],0x18e820ca95a841db67c99~[Ah,(T (A (A (A (A (A (A (A (S (A (M 1567612 i) Df) Ex) Ct) Ey) B6) A9) Av) Aw) (M 1978376 j)) B),Ai,G2,Dh,G3,G4,G5,Di,(L (A Eu U) B),Bt,Cv],0x14e44a1661a841db67c99~[Ah,Hw,Ai,Dm,Cu,Bs,Dn,Do,Dp,(L j B),Dq,BQ],0x15043a5661a841db67c99~[Ah,(T (A (A (A (A (A (A (A (S (A (M 1567612 j) Df) Ex) Ct) Ey) B6) A9) Av) Aw) (M 1978376 Ac)) B),Ai,GU,Cu,Bs,Dh,GW,G0,Di,G1,BQ],0x24a33ad0622841db67c99~[Ah,(T (A (A (A (A (A (A (A (S (A (M 1567612 k) (M 6392000 r)) Dr) AT) BR) B6) A9) Av) Aw) (M 1978376 Ao)) B),Ai,G9,Cr,Hb,(L Ev B),Dk,He,Aq,(L k B),Cw],0x20eb310654a841db67c99~[Ah,(T (A (A (A (A (A (A (A (S (A (M 1567612 k) De) Dr) AT) BR) B6) A9) Av) Aw) (M 1978376 r)) B),Ai,Hm,Hn,(L (S k AB) U),Aq,Cr,Hp,Dk,Hr,Bu],0x1d0332ca922841db67c99~[Ah,(T (A (A (A (A (A Hs B6) A9) Av) Aw) CK) B),Ai,GN,Cr,GO,AM,(L (A Cn r) B),GQ,Aq,Cs,GR]]
def δx:=@ξT11 δx_c (by decide +kernel)
end
end ProximityPrize.SubmissionBinaryLower.W75.VCBetaReceiptEarlyZero76
open ProximityPrize.SubmissionBinaryLower.W75.VCBetaReceiptEarlyZero76
noncomputable section
open ProximityPrize.SubmissionBinaryLower.CutSumF
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
def wi7:Rate:=⟨6291243,3014490,3936928,1003588,56791,283376,224671⟩
private theorem Fhj {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:wdd j a ρ τ y t φ) (lev:j=0):
 0<=319600*((8*a+20*ρ-8*τ))+1443200*(H)+138872*(y)-1444824*(τ)+1445824*((wci 2 τ))+413600*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+6291243:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol⟩:=s.z rfl
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have floor0:=info.floor.first lev
 unfold zz at floor0
 have f4:0<=(a%2)/\0<=1-(a%2):=by omega
 have f5:0<= a-(a%2):=by clear*-ha;omega
 have f6:0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=by clear*-tt0;omega
 have f7:0<= a:=by clear*-ha;omega
 have f9:0<= i:=by clear*-hn;omega
 have f10:0<= m:=by clear*-mn;omega
 have f11:0<=τ-2*(τ/2)/\0<=-(τ-2*(τ/2)):=by clear*-dv;omega
 have f12:0<=(ρ)-2*(ρ/2)/\0<=1-(ρ)+2*(ρ/2):=by omega
 have f13:0<= H+1:=by clear*-mh;omega
 have f14:0<=(8*a+20*ρ-8*τ)+12:=by clear*-d;omega
 have f15:0<=(wci 2 τ):=by unfold wci ucQ;split_ifs<;>omega
 have f16:0<=(wci 2 τ)-τ+2:=by unfold wci ucQ;split_ifs<;>omega
 have f19:0<= y/\0<=1-y:=by clear*-hy;split_ifs at hy<;>omega
 have f20:0<=-τ/\0<=-y\/0<=τ-1/\0<= y-1:=by clear*-hy;split_ifs at hy<;>omega
 have f22:0<=τ-1\/0<=(8*a+20*ρ-8*τ)-a+13:=by clear*-pol;omega
 have f23:0<=-τ\/0<=(8*a+20*ρ-8*τ)-a\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(16):=by clear*-pol;omega
 have f25:0<=((a+y+ρ-2*τ))-2*((a+y+ρ-2*τ)/2)/\0<=1-((a+y+ρ-2*τ))+2*((a+y+ρ-2*τ)/2):=by omega
 have f27:0<=φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2):=by clear*-floor0;omega
 have f28:0<=φ+1:=by clear*-floor0;omega
 have f37:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by
  clear*-info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.1
   simp only[zz,wd1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f40:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=φ+(a+y+ρ-2*τ)+1\/0<=2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear*-info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,wd1,wfi,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98:0<=(wci 2 τ):=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f111:0<=2*t-a-H-y/\0<= a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have f112:0<=τ:=by exact s.ht
 have f104:0<=3-τ\/0<=τ-5\/0<=(wci 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f108:0<=7-τ\/0<=τ-9\/0<=(wci 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 by_contra! zB
 have bad:0<=-1-(319600*((8*a+20*ρ-8*τ))+1443200*(H)+138872*(y)-1444824*(τ)+1445824*((wci 2 τ))+413600*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+6291243):=by clear*-zB;omega
 obtain hh0|hh0:=lt_or_ge (ρ/2) 0
 ·obtain hh1|hh1:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
  ·obtain f20|f20:=f20
   ·exact δf 0 f14 f25.2 f7 f19.1 f20.1 hh1
   ·obtain f23|f23|f23:=f23
    ·exact δa 5 f20.1 f23
    ·linarith only[bad,f10,f12,f13,f16,f20,f23,f25,f28,f4,f9,hh0,hh1]
    ·first | linarith only[bad,f10,f12,f14,f15,f20,f23,f25,f28,f4,f9,hh0,hh1] | (unfold wci ucQ at zB;split_ifs at zB<;>omega)
  ·obtain f20|f20:=f20
   ·obtain f22|f22:=f22
    ·exact δa 0 f20.1 f22
    ·exact δv 29 bad f14 f27 f22 f9 f10 f20.2 f20.1 f4.2 hh1 f13 f15
   ·obtain f23|f23|f23:=f23
    ·exact δa 5 f20.1 f23
    ·exact δw 2 bad f9 f20.2 f10 f23 f16 f15 f28 f12.2 f4.2 f13 hh0
    ·linarith only[bad,f10,f12,f14,f15,f19,f20,f23,f27,f4,f9,hh0,hh1]
 ·obtain f20|f20:=f20
  ·exact δw 5 bad f9 f10 f19.1 f28 f5 f13 f15 f7 f20.1 f12.1 hh0
  ·obtain f37|f37|f37|f37|f37|f37|f37|f37:=f37
   ·exact δa 5 f20.1 f37
   ·exact δd 2 f13 f6.1 f20.2 f7 f37
   ·exact δd 27 f12.1 f37 f7 hh0 f20.1
   ·exact δd 17 f12.1 f37 f20.2 f7 hh0
   ·linarith only[bad,f10,f12,f13,f15,f19,f28,f37,f5,f6,f7,f9,hh0]
   ·exact δi 11 f12.1 f13 f6.1 f20.2 f37 f7 f20.1 hh0
   ·exact δw 3 bad f9 f10 f28 f37 f5 f4.2 f13 f15 f19.2 f12.1 hh0
   ·obtain hh3|hh3:=lt_or_ge (a+y+ρ-2*τ) (-1)
    ·obtain hh4|hh4:=lt_or_ge τ 2
     ·exact δw 4 bad f9 f10 f20.2 f28 f5 f13 f15 f7 hh4 f12.1 hh0
     ·obtain f40|f40|f40|f40|f40|f40|f40|f40|f40:=f40
      ·exact δa 5 f20.1 f40
      ·exact δd 2 f13 f6.1 f20.2 f7 f40
      ·exact δc 4 f14 f40 f7 hh4
      ·exact δd 1 f14 f40 f20.2 f7 hh4
      ·exact δf 6 f13 f19.2 f6.1 f40 f7 hh4
      ·exact δh 2 f13 f14 f6.1 f40 f20.2 f7 hh4
      ·exact δd 6 f40 hh3
      ·obtain hh6|hh6:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
       ·obtain hh7|hh7:=lt_or_ge ρ 1
        ·obtain f23|f23|f23:=f23
         ·exact δa 5 f20.1 f23
         ·exact δw 1 bad f23 f40 f37 f16 f9 f10 f20.2 f4.2 f13 hh6 hh7
         ·exact δv 27 bad f14 f23 f40 f16 f37 f9 f10 f4.2 f20.2 hh6 hh7
        ·obtain f23|f23|f23:=f23
         ·exact δa 5 f20.1 f23
         ·exact δn 20 bad f9 f10 f40 f16 f23 f19.2 f5 f4.2 f13 hh7
         ·exact δn 18 bad f14 f40 f5 f23 f16 f9 f10 f19.2 f13 hh7
       ·obtain hh7|hh7:=lt_or_ge H 0
        ·obtain hh8|hh8:=lt_or_ge t 1
         ·linarith only[bad,f10,f13,f15,f19,f25,f28,f5,f6,f9,hh4,hh6,hh8]
         ·linarith only[bad,f10,f12,f13,f16,f19,f25,f4,f40,f6,f9,hh0,hh6,hh8]
        ·linarith only[bad,f10,f12,f15,f19,f25,f4,f40,f9,hh0,hh4,hh6,hh7]
      ·obtain hh6|hh6:=lt_or_ge φ 1
       ·linarith only[bad,f10,f12,f13,f15,f19,f4,f40,f6,f9,hh0,hh4,hh6]
       ·obtain hh7|hh7:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
        ·obtain hh8|hh8:=lt_or_ge ρ 1
         ·obtain f23|f23|f23:=f23
          ·exact δa 5 f20.1 f23
          ·linarith only[bad,f10,f13,f16,f20,f23,f37,f4,f40,f6,f9,hh7,hh8]
          ·linarith only[bad,f10,f14,f16,f20,f23,f37,f4,f40,f6,f9,hh7,hh8]
         ·obtain f104|f104|f104:=f104
          ·exact δn 21 bad f9 f10 f20.2 hh6 f5 f13 f16 f7 f104 hh8
          ·obtain hh10|hh10:=lt_or_ge (τ/2) 3
           ·exact δb 8 f104 f11.2 hh10
           ·obtain hh11|hh11:=lt_or_ge (ρ/2) 1
            ·obtain f23|f23|f23:=f23
             ·exact δa 5 f20.1 f23
             ·linarith only[bad,f10,f11,f12,f13,f16,f20,f23,f4,f40,f6,f9,hh10,hh11]
             ·linarith only[bad,f10,f11,f12,f14,f16,f20,f23,f4,f40,f6,f9,hh10,hh11]
            ·obtain hh12|hh12:=lt_or_ge τ 7
             ·linarith only[bad,f10,f12,f13,f16,f20,f40,f5,f6,f7,f9,hh11,hh12]
             ·obtain f23|f23|f23:=f23
              ·exact δa 5 f20.1 f23
              ·exact δw 0 bad f40 f6.1 f20.2 f9 f10 f16 f23 f5 f4.2 hh8 f13
              ·exact δv 28 bad f14 f40 f6.1 f23 f5 f20.2 f9 f10 f13 f16 hh12
          ·exact δn 19 bad f20.1 f14 f104 f9 f10 f20.2 hh6 f4.2 f13
        ·obtain hh8|hh8:=lt_or_ge t 1
         ·linarith only[bad,f10,f13,f15,f19,f25,f5,f6,f9,hh4,hh6,hh7,hh8]
         ·linarith only[bad,f10,f12,f13,f16,f19,f25,f4,f6,f9,hh0,hh6,hh7,hh8]
    ·linarith only[bad,f10,f12,f13,f15,f19,f27,f37,f4,f5,f9,hh0,hh3]
private theorem Fot {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:wdd j a ρ τ y t φ) (lev:j=0):
 0<=319600*((8*a+20*ρ-8*τ))+1443200*(H)+138872*(y)-1444824*(τ)+1445824*((wci 2 τ))+413600*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+3014490:=by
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
 have floor0:=info.floor.first lev
 unfold zz at floor0
 have f3:0<=(a%2)-a+2*(a/2)/\0<=-((a%2)-a+2*(a/2)):=by omega
 have f4:0<=(a%2)/\0<=1-(a%2):=by omega
 have f5:0<= a-(a%2):=by clear*-ha;omega
 have f6:0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=by clear*-tt0;omega
 have f7:0<= a:=by clear*-ha;omega
 have f8:0<=τ:=by clear*-ht;omega
 have f9:0<= i:=by clear*-hn;omega
 have f10:0<= m:=by clear*-mn;omega
 have f11:0<=τ-2*(τ/2)/\0<=-(τ-2*(τ/2)):=by clear*-dv;omega
 have f12:0<=(ρ)-2*(ρ/2)/\0<=1-(ρ)+2*(ρ/2):=by omega
 have f13:0<= H+1:=by clear*-mh;omega
 have f14:0<=(8*a+20*ρ-8*τ)+8:=by clear*-d;omega
 have f15:0<=(wci 2 τ):=by unfold wci ucQ;split_ifs<;>omega
 have f16:0<=(wci 2 τ)-τ+2:=by unfold wci ucQ;split_ifs<;>omega
 have f17:0<=3-τ\/0<=τ-5\/0<=(wci 2 τ)-τ:=by unfold wci ucQ;split_ifs<;>omega
 have f19:0<= y/\0<=1-y:=by clear*-hy;split_ifs at hy<;>omega
 have f20:0<=-τ/\0<=-y\/0<=τ-1/\0<= y-1:=by clear*-hy;split_ifs at hy<;>omega
 have f21:0<=-τ\/0<=(8*a+20*ρ-8*τ)+4*H-4*a+12\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+11\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+15:=by clear*-hp;omega
 have f23:0<=-τ\/0<=(8*a+20*ρ-8*τ)-a\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(12):=by clear*-pol;omega
 have f24:0<=(8*a+20*ρ-8*τ)-a+11\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(12):=by clear*-pol;omega
 have f26:0<=(8*a+20*ρ-8*τ)+7\/0<= H-a-1/\0<=τ-1:=by clear*-d pos;omega
 have f27:0<=(8*a+20*ρ-8*τ)-(-3)\/0<=(-5)-(8*a+20*ρ-8*τ)\/0<=τ-(1)\/0<=(-1)-τ\/0<= a-(8)\/0<=(6)-a\/0<= H-5:=by clear*-first;omega
 have f31:0<=((a+y+ρ-2*τ))-2*((a+y+ρ-2*τ)/2)/\0<=1-((a+y+ρ-2*τ))+2*((a+y+ρ-2*τ)/2):=by omega
 have f32:0<=(t)-2*(t/2)/\0<=1-(t)+2*(t/2):=by omega
 have f33:0<=φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2):=by clear*-floor0;omega
 have f34:0<=φ+1:=by clear*-floor0;omega
 have f35:0<=((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\0<=1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by omega
 have f38:0<=(((a+y+ρ-2*τ+t)/2)+t)-2*(((a+y+ρ-2*τ+t)/2+t)/2)/\0<=1-(((a+y+ρ-2*τ+t)/2)+t)+2*(((a+y+ρ-2*τ+t)/2+t)/2):=by omega
 have f43:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by
  clear*-info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.1
   simp only[zz,wd1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f44:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)+t\/0<=2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t:=by
  clear*-info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.2
   simp only[zz,wd1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f45:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=φ+(a+y+ρ-2*τ)\/0<=4*φ+4*(a+y+ρ-2*τ)+4-(3*a+1)+1\/0<=4*φ+4*(a+y+ρ-2*τ)+4-(4*a+3*y+4*ρ+1)+1\/0<=2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y)\/0<=2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y+(a+y+ρ-2*τ))\/0<=2*φ+2*(a+y+ρ-2*τ)+2-t\/0<=2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear*-info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,wd1,wfi,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f46:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=φ+(a+y+ρ-2*τ)+1\/0<=2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear*-info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,wd1,wfi,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98:0<=(wci 2 τ):=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f111:0<=2*t-a-H-y/\0<= a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have f112:0<=τ:=by exact s.ht
 have f104:0<=3-τ\/0<=τ-5\/0<=(wci 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f108:0<=7-τ\/0<=τ-9\/0<=(wci 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 by_contra! zB
 have bad:0<=-1-(319600*((8*a+20*ρ-8*τ))+1443200*(H)+138872*(y)-1444824*(τ)+1445824*((wci 2 τ))+413600*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+3014490):=by clear*-zB;omega
 obtain hh0|hh0:=lt_or_ge ρ 0
 ·obtain f26|f26:=f26
  ·obtain hh2|hh2:=lt_or_ge (ρ/2) 0
   ·obtain hh3|hh3:=lt_or_ge a 2
    ·exact δc 1 f26 f8 hh3 hh0
    ·obtain hh4|hh4:=lt_or_ge t 1
     ·exact δd 4 f13 f6.1 f19.1 hh3 hh4
     ·obtain f20|f20:=f20
      ·obtain hh6|hh6:=lt_or_ge (a/2) 1
       ·exact δc 8 f3.1 f4.2 hh3 hh6
       ·obtain hh7|hh7:=lt_or_ge ((a+y+ρ-2*τ+t)/2) 1
        ·linarith only[bad,f10,f15,f19,f20,f26,f3,f34,f35,f6,f9,hh4,hh6,hh7]
        ·obtain hh8|hh8:=lt_or_ge (((a+y+ρ-2*τ+t)/2+t)/2) 1
         ·exact δc 5 f38.2 hh4 hh7 hh8
         ·obtain hh9|hh9:=lt_or_ge a 3
          ·linarith only[bad,f10,f15,f20,f26,f3,f34,f6,f9,hh4,hh6,hh9]
          ·obtain hh10|hh10:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
           ·exact δg 1 f19.1 f26 f31.2 hh9 f20.1 hh10
           ·obtain hh11|hh11:=lt_or_ge (t/2) 1
            ·linarith only[bad,f10,f13,f15,f20,f31,f32,f34,f4,f6,f8,f9,hh10,hh11]
            ·obtain hh12|hh12:=lt_or_ge (((a+y+ρ-2*τ+t)/2+t)/2) 2
             ·linarith only[bad,f10,f15,f19,f20,f26,f32,f33,f35,f38,f4,f6,f9,hh10,hh11,hh12]
             ·obtain hh13|hh13:=lt_or_ge (2*a+5*ρ-2*τ) 0
              ·obtain hh14|hh14:=lt_or_ge φ 2
               ·obtain hh15|hh15:=lt_or_ge ρ (-2)
                ·obtain f24|f24:=f24
                 ·obtain f27|f27|f27|f27|f27|f27|f27:=f27
                  ·exact δc 15 f27 hh13
                  ·exact δc 6 f24 f27 f8 hh15
                  ·exact δa 0 f20.1 f27
                  ·exact δa 3 f27 f8
                  ·exact δc 7 f24 f27 hh13
                  ·exact δc 0 f26 f27 f8 hh15
                  ·exact δn 3 bad f26 f9 f10 f19.1 f34 f4.2 f15 f20.1 f27
                 ·first | linarith only[bad,f10,f15,f19,f24,f26,f34,f4,f8,f9,hh15] | (unfold wci ucQ at zB;split_ifs at zB<;>omega)
                ·obtain hh16|hh16:=lt_or_ge a 5
                 ·obtain hh17|hh17:=lt_or_ge (a/2) 2
                  ·linarith only[bad,f10,f13,f15,f20,f3,f31,f34,f4,f8,f9,hh10,hh17]
                  ·linarith only[bad,f10,f15,f20,f3,f32,f34,f4,f6,f9,hh11,hh15,hh17]
                 ·exact δn 17 bad f9 f10 f19.1 f34 f4.2 f13 f15 f20.1 hh16 hh15
               ·obtain hh15|hh15:=lt_or_ge ((a+y+ρ-2*τ)/2) 2
                ·obtain hh16|hh16:=lt_or_ge ρ (-2)
                 ·exact δg 0 f19.1 f26 f31.2 f20.1 hh16 hh15
                 ·linarith only[bad,f10,f15,f20,f26,f32,f4,f6,f9,hh11,hh14,hh16]
                ·obtain f24|f24:=f24
                 ·exact δu 29 bad f24 f31.1 f9 f10 f20.2 hh14 f20.1 f4.2 hh15 f13 f15
                 ·exact δu 27 bad f24 f31.1 f9 f10 f13 hh14 f4.2 f15 f20.2 f8 hh15
              ·exact δn 4 bad hh13 f9 f10 f19.1 f34 f4.2 f13 f15 f20.1
      ·obtain f23|f23|f23:=f23
       ·exact δa 5 f20.1 f23
       ·obtain f21|f21|f21|f21:=f21
        ·exact δa 5 f20.1 f21
        ·exact δn 7 bad f9 f20.2 f10 f21 f23 f20.1 f34 f4.2 f15 hh0
        ·exact δn 8 bad f9 f20.2 f10 f21 f34 f4.2 hh0 f15 f13 f20.1
        ·exact δn 13 bad f9 f10 f20.2 f21 f34 f4.2 f13 f15 hh0 f20.1
       ·first | linarith only[bad,f10,f15,f20,f23,f26,f34,f4,f9,hh0] | (unfold wci ucQ at zB;split_ifs at zB<;>omega)
   ·exact δb 11 f12.1 hh0 hh2
  ·first | linarith only[bad,f10,f14,f15,f19,f26,f34,f4,f9,hh0] | (unfold wci ucQ at zB;split_ifs at zB<;>omega)
 ·obtain f20|f20:=f20
  ·exact δn 16 bad f9 f10 f19.1 f34 f4.2 f13 f15 f20.1 f7 hh0
  ·obtain f26|f26:=f26
   ·obtain hh3|hh3:=lt_or_ge (τ/2) 1
    ·exact δb 2 f11.2 f20.1 hh3
    ·obtain f46|f46|f46|f46|f46|f46|f46|f46|f46:=f46
     ·exact δa 5 f20.1 f46
     ·exact δd 2 f13 f6.1 f20.2 f7 f46
     ·exact δd 12 f11.1 f26 f46 f7 hh3
     ·exact δf 21 f11.1 f26 f46 f20.2 f7 hh3
     ·exact δh 12 f11.1 f13 f6.1 f46 f19.2 f7 hh3
     ·exact δi 9 f11.1 f26 f46 f6.1 f13 f20.2 f7 hh3
     ·obtain f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45:=f45
      ·exact δa 5 f20.1 f45
      ·exact δd 2 f13 f6.1 f20.2 f7 f45
      ·exact δf 29 f11.1 f45 f46 f19.2 hh3
      ·exact δf 26 f11.1 f45 f46 f19.2 hh3
      ·linarith only[bad,f10,f11,f13,f15,f19,f34,f4,f45,f46,f6,f9,hh3]
      ·linarith only[bad,f10,f11,f13,f15,f19,f34,f4,f45,f46,f6,f9,hh3]
      ·exact δv 20 bad f9 f10 f45 f4.2 f46 f11.1 f13 f15 f19.2 hh0 hh3
      ·exact δv 14 bad f9 f45 f10 f4.2 f46 f11.1 f13 f15 f19.2 hh0 hh3
      ·exact δv 13 bad f9 f45 f10 f4.2 f46 f11.1 f13 f15 f19.2 hh0 hh3
      ·linarith only[bad,f10,f11,f13,f15,f19,f4,f45,f46,f6,f9,hh0,hh3]
      ·linarith only[bad,f10,f11,f13,f15,f19,f4,f45,f46,f6,f9,hh0,hh3]
      ·linarith only[bad,f10,f11,f13,f15,f19,f4,f45,f46,f6,f9,hh0,hh3]
      ·linarith only[bad,f10,f11,f13,f15,f19,f4,f45,f46,f6,f9,hh0,hh3]
     ·obtain hh5|hh5:=lt_or_ge ρ 1
      ·obtain f23|f23|f23:=f23
       ·exact δa 5 f20.1 f23
       ·obtain f43|f43|f43|f43|f43|f43|f43|f43:=f43
        ·exact δa 5 f20.1 f43
        ·exact δd 2 f13 f6.1 f20.2 f7 f43
        ·exact δd 23 f11.1 f23 f43 hh5 hh3
        ·exact δf 28 f11.1 f23 f43 f20.2 hh5 hh3
        ·exact δi 16 f11.1 f23 f6.1 f43 f13 f19.2 hh5 hh3
        ·exact δi 15 f11.1 f23 f43 f6.1 f13 f20.2 hh5 hh3
        ·obtain f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45:=f45
         ·exact δa 5 f20.1 f45
         ·exact δd 2 f13 f6.1 f20.2 f7 f45
         ·exact δf 22 f11.1 f43 f45 f19.2 hh3
         ·exact δf 26 f11.1 f45 f43 f19.2 hh3
         ·exact δi 12 f11.1 f13 f6.1 f43 f45 hh5 f19.2 hh3
         ·exact δi 13 f11.1 f13 f6.1 f45 f43 hh5 f19.2 hh3
         ·exact δv 20 bad f9 f10 f45 f4.2 f43 f11.1 f13 f15 f19.2 hh0 hh3
         ·exact δv 14 bad f9 f45 f10 f4.2 f43 f11.1 f13 f15 f19.2 hh0 hh3
         ·exact δv 13 bad f9 f45 f10 f4.2 f43 f11.1 f13 f15 f19.2 hh0 hh3
         ·linarith only[bad,f10,f11,f13,f15,f19,f4,f43,f45,f6,f9,hh0,hh3]
         ·linarith only[bad,f10,f11,f13,f15,f19,f4,f43,f45,f6,f9,hh0,hh3]
         ·linarith only[bad,f10,f11,f13,f15,f19,f4,f43,f45,f6,f9,hh0,hh3]
         ·linarith only[bad,f10,f11,f13,f15,f19,f4,f43,f45,f6,f9,hh0,hh3]
        ·obtain hh8|hh8:=lt_or_ge (2*a+5*ρ-2*τ) 1
         ·exact δd 24 f11.1 f23 hh8 hh3 hh5
         ·obtain hh9|hh9:=lt_or_ge a 3
          ·exact δd 25 f11.1 f23 hh9 hh3 hh5
          ·obtain hh10|hh10:=lt_or_ge t 2
           ·exact δd 3 f13 f6.1 f20.2 hh9 hh10
           ·obtain f17|f17|f17:=f17
            ·exact δv 16 bad f9 f10 f46 f6.2 hh8 f16 f17 f4.2 f19.2 hh10 hh0
            ·exact δn 6 bad f9 f46 f23 hh5 f10 f19.2 f16 f17 f4.2 f13
            ·exact δv 17 bad f9 f10 f46 f17 f26 f6.2 f13 f19.2 f4.2 hh10 hh0
       ·obtain hh7|hh7:=lt_or_ge (a/2) 1
        ·exact δh 11 f11.1 f26 f3.1 f4.2 hh3 hh5 hh7
        ·obtain hh8|hh8:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
         ·obtain f43|f43|f43|f43|f43|f43|f43|f43:=f43
          ·exact δa 5 f20.1 f43
          ·exact δh 5 f13 f6.1 f20.2 f3.2 f4.1 f43 hh7
          ·exact δh 18 f11.1 f43 f3.2 f4.1 hh0 hh7 hh3
          ·exact δf 20 f20.2 f43 f3.2 f4.1 hh0 hh7
          ·exact δj 1 f11.1 f13 f6.1 f43 f19.2 f3.2 f4.1 hh7 hh3
          ·exact δk 0 f11.1 f13 f6.1 f20.2 f43 f3.2 f4.1 hh0 hh7 hh3
          ·exact δf 3 f31.2 f43 hh8
          ·obtain hh10|hh10:=lt_or_ge τ 3
           ·exact δi 8 f20.2 f43 f3.2 f4.1 hh0 hh10 hh7 hh8
           ·obtain hh11|hh11:=lt_or_ge (τ/2) 2
            ·exact δb 5 f11.2 hh10 hh11
            ·exact δv 12 bad f9 f23 f46 f26 f10 f19.2 f4.2 f16 f11.1 hh11 hh5
         ·linarith only[bad,f10,f13,f15,f19,f3,f31,f33,f4,f9,hh0,hh7,hh8]
      ·obtain hh6|hh6:=lt_or_ge φ 2
       ·exact δn 10 bad f9 f10 f46 f5 f4.2 f13 f15 f19.2 hh6 hh5
       ·obtain hh7|hh7:=lt_or_ge (t+4*τ-y) 9
        ·exact δv 19 bad f9 f10 f16 hh7 f6.1 f19.2 hh6 f5 f13 f7 hh5
        ·obtain hh8|hh8:=lt_or_ge τ 3
         ·exact δn 15 bad f9 f10 f20.2 hh6 f5 f13 f15 f7 hh8 hh5
         ·obtain hh9|hh9:=lt_or_ge (τ/2) 2
          ·exact δb 5 f11.2 hh8 hh9
          ·obtain f17|f17|f17:=f17
           ·exact δb 10 f11.1 f17 hh9
           ·obtain hh11|hh11:=lt_or_ge (τ/2) 3
            ·exact δb 3 f11.2 f17 hh11
            ·obtain hh12|hh12:=lt_or_ge (ρ/2) 1
             ·obtain f23|f23|f23:=f23
              ·exact δa 5 f20.1 f23
              ·linarith only[bad,f10,f11,f12,f13,f16,f19,f23,f4,f46,f9,hh11,hh12]
              ·linarith only[bad,f10,f11,f12,f16,f19,f23,f26,f4,f46,f9,hh11,hh12]
             ·obtain hh13|hh13:=lt_or_ge ((a+y+ρ-2*τ)/2) (-4)
              ·obtain f43|f43|f43|f43|f43|f43|f43|f43:=f43
               ·exact δa 5 f20.1 f43
               ·exact δd 2 f13 f6.1 f20.2 f7 f43
               ·exact δc 17 f20.1 f26 f43 f7
               ·exact δd 11 f20.1 f26 f43 f20.2 f7
               ·exact δc 14 f43 hh7
               ·exact δh 4 f13 f26 f6.1 f43 f20.2 f7 f20.1
               ·exact δf 1 f31.2 f43 hh13
               ·obtain f23|f23|f23:=f23
                ·exact δa 5 f20.1 f23
                ·exact δv 7 bad f23 f46 f43 f16 f9 f10 f20.2 f5 f4.2 hh13 f13
                ·exact δu 25 bad f23 f26 f46 f43 f5 f16 f9 f10 f20.2 f13 hh13
              ·linarith only[bad,f10,f11,f12,f13,f16,f19,f31,f4,f46,f9,hh11,hh12,hh13]
           ·exact δn 11 bad f9 f10 f46 f17 f26 f19.2 f5 f4.2 f13 hh5
     ·obtain hh5|hh5:=lt_or_ge ρ 1
      ·obtain f23|f23|f23:=f23
       ·exact δa 5 f20.1 f23
       ·obtain f43|f43|f43|f43|f43|f43|f43|f43:=f43
        ·exact δa 5 f20.1 f43
        ·exact δd 2 f13 f6.1 f20.2 f7 f43
        ·exact δd 23 f11.1 f23 f43 hh5 hh3
        ·exact δf 28 f11.1 f23 f43 f20.2 hh5 hh3
        ·exact δi 16 f11.1 f23 f6.1 f43 f13 f19.2 hh5 hh3
        ·exact δi 15 f11.1 f23 f43 f6.1 f13 f20.2 hh5 hh3
        ·linarith only[bad,f10,f11,f13,f15,f19,f4,f43,f46,f6,f9,hh0,hh3]
        ·obtain hh8|hh8:=lt_or_ge (2*a+5*ρ-2*τ) 1
         ·exact δd 24 f11.1 f23 hh8 hh3 hh5
         ·obtain hh9|hh9:=lt_or_ge a 3
          ·exact δd 25 f11.1 f23 hh9 hh3 hh5
          ·obtain hh10|hh10:=lt_or_ge t 2
           ·exact δd 3 f13 f6.1 f20.2 hh9 hh10
           ·obtain f17|f17|f17:=f17
            ·exact δv 15 bad f9 f46 f6.2 f23 f10 f16 f17 f4.2 f19.2 hh0 hh10
            ·exact δv 1 bad f46 f6.1 f20.2 f9 f10 f23 f16 f17 f4.2 hh5 f13
            ·exact δv 23 bad f9 f10 f46 f17 f23 f6.2 f13 f19.2 f4.2 hh0 hh10
       ·obtain hh7|hh7:=lt_or_ge (a/2) 1
        ·exact δh 11 f11.1 f26 f3.1 f4.2 hh3 hh5 hh7
        ·obtain hh8|hh8:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
         ·obtain f43|f43|f43|f43|f43|f43|f43|f43:=f43
          ·exact δa 5 f20.1 f43
          ·exact δh 5 f13 f6.1 f20.2 f3.2 f4.1 f43 hh7
          ·exact δh 18 f11.1 f43 f3.2 f4.1 hh0 hh7 hh3
          ·exact δf 20 f20.2 f43 f3.2 f4.1 hh0 hh7
          ·exact δj 1 f11.1 f13 f6.1 f43 f19.2 f3.2 f4.1 hh7 hh3
          ·exact δk 0 f11.1 f13 f6.1 f20.2 f43 f3.2 f4.1 hh0 hh7 hh3
          ·linarith only[bad,f10,f13,f15,f19,f3,f4,f43,f46,f6,f9,hh0,hh7]
          ·obtain hh10|hh10:=lt_or_ge τ 3
           ·exact δi 8 f20.2 f43 f3.2 f4.1 hh0 hh10 hh7 hh8
           ·obtain hh11|hh11:=lt_or_ge (τ/2) 2
            ·exact δb 5 f11.2 hh10 hh11
            ·linarith only[bad,f10,f11,f16,f20,f23,f26,f4,f46,f6,f9,hh11,hh5]
         ·linarith only[bad,f10,f13,f15,f19,f3,f31,f33,f4,f9,hh0,hh7,hh8]
      ·obtain hh6|hh6:=lt_or_ge (((a+y+ρ-2*τ+t)/2+t)/2) 0
       ·obtain hh7|hh7:=lt_or_ge (t+4*τ-y) 8
        ·exact δv 22 bad f9 f10 f46 f16 hh7 f6.1 f19.2 f5 f13 f7 hh5
        ·obtain hh8|hh8:=lt_or_ge (2*a+5*ρ-2*τ) 1
         ·obtain hh9|hh9:=lt_or_ge τ 3
          ·exact δv 3 bad f46 f6.1 f20.2 f9 f10 f5 f13 f15 f7 hh9 hh5
          ·obtain hh10|hh10:=lt_or_ge (τ/2) 2
           ·exact δb 5 f11.2 hh9 hh10
           ·obtain f17|f17|f17:=f17
            ·exact δb 10 f11.1 f17 hh10
            ·obtain hh12|hh12:=lt_or_ge (τ/2) 3
             ·exact δb 3 f11.2 f17 hh12
             ·obtain hh13|hh13:=lt_or_ge (ρ/2) 1
              ·obtain f23|f23|f23:=f23
               ·exact δa 5 f20.1 f23
               ·linarith only[bad,f10,f11,f12,f13,f16,f20,f23,f4,f46,f6,f9,hh12,hh13]
               ·linarith only[bad,f10,f11,f12,f16,f20,f23,f26,f4,f46,f6,f9,hh12,hh13]
              ·obtain hh14|hh14:=lt_or_ge φ 4
               ·linarith only[bad,f10,f11,f13,f16,f19,f4,f46,f6,f9,hh12,hh14,hh5]
               ·obtain hh15|hh15:=lt_or_ge ((a+y+ρ-2*τ)/2) (-4)
                ·obtain f43|f43|f43|f43|f43|f43|f43|f43:=f43
                 ·exact δa 5 f20.1 f43
                 ·exact δd 2 f13 f6.1 f20.2 f7 f43
                 ·exact δc 17 f20.1 f26 f43 f7
                 ·exact δd 11 f20.1 f26 f43 f20.2 f7
                 ·exact δc 13 f43 hh7
                 ·exact δh 4 f13 f26 f6.1 f43 f20.2 f7 f20.1
                 ·exact δf 1 f31.2 f43 hh15
                 ·obtain hh17|hh17:=lt_or_ge (((a+y+ρ-2*τ+t)/2+t)/2) (-2)
                  ·obtain hh18|hh18:=lt_or_ge (t+4*τ-y) 26
                   ·exact δi 2 f13 f26 f6.1 hh18 f43 f20.2 f7 hh15
                   ·obtain f44|f44|f44|f44|f44|f44|f44|f44:=f44
                    ·exact δa 5 f20.1 f44
                    ·exact δd 2 f13 f6.1 f20.2 f7 f44
                    ·exact δc 17 f20.1 f26 f44 f7
                    ·exact δd 11 f20.1 f26 f44 f20.2 f7
                    ·exact δc 13 f44 hh7
                    ·exact δh 3 f13 f26 f6.1 f44 hh18 f20.2 f7
                    ·exact δj 0 f13 f35.2 f44 f6.1 f20.2 f38.2 f7 hh17
                    ·obtain hh20|hh20:=lt_or_ge (τ/2) 4
                     ·exact δh 6 f11.2 f26 f43 f7 f20.2 hh15 hh20
                     ·obtain f108|f108|f108:=f108
                      ·exact δb 7 f108 f11.1 hh20
                      ·obtain hh22|hh22:=lt_or_ge (τ/2) 5
                       ·exact δb 9 f108 f11.2 hh22
                       ·obtain hh23|hh23:=lt_or_ge ρ 4
                        ·obtain f23|f23|f23:=f23
                         ·exact δa 5 f20.1 f23
                         ·linarith only[bad,f10,f11,f13,f16,f20,f23,f4,f46,f6,f9,hh22,hh23]
                         ·linarith only[bad,f10,f11,f16,f20,f23,f26,f4,f46,f6,f9,hh22,hh23]
                        ·obtain hh24|hh24:=lt_or_ge (ρ/2) 2
                         ·exact δb 1 f12.2 hh23 hh24
                         ·obtain hh25|hh25:=lt_or_ge (2*a+5*ρ-2*τ) (-1)
                          ·exact δc 2 f26 hh25
                          ·obtain hh26|hh26:=lt_or_ge φ 8
                           ·exact δv 18 bad f9 f10 f16 f46 f6.1 f19.2 f5 f7 f13 hh26 hh23
                           ·obtain hh27|hh27:=lt_or_ge t 1
                            ·exact δv 10 bad f20.1 f16 hh25 f9 f10 hh26 f5 f6.1 f20.2 hh27 f13
                            ·exact δv 21 bad f9 f10 f46 f16 hh25 f6.2 f19.2 f4.2 hh23 hh27 f13
                      ·exact δn 5 bad f20.1 f26 f108 f9 f10 f20.2 hh14 f4.2 f13
                  ·obtain hh18|hh18:=lt_or_ge (t+4*τ-y) 27
                   ·linarith only[bad,f10,f16,f20,f26,f35,f38,f43,f46,f5,f6,f9,hh15,hh17,hh18]
                   ·obtain hh19|hh19:=lt_or_ge a 1
                    ·linarith only[bad,f10,f16,f19,f26,f35,f38,f43,f5,f6,f9,hh14,hh15,hh17,hh19]
                    ·obtain f23|f23|f23:=f23
                     ·exact δa 5 f20.1 f23
                     ·linarith only[bad,f10,f13,f16,f19,f23,f35,f38,f4,f43,f46,f6,f9,hh15,hh17]
                     ·obtain f108|f108|f108:=f108
                      ·exact δf 16 f108 f26 f43 hh19 f20.2 hh15
                      ·linarith only[bad,f10,f108,f16,f19,f23,f26,f35,f38,f4,f46,f6,f9,hh17]
                      ·exact δn 5 bad f20.1 f26 f108 f9 f10 f20.2 hh14 f4.2 f13
                ·obtain hh16|hh16:=lt_or_ge t 1
                 ·linarith only[bad,f10,f11,f13,f16,f19,f31,f4,f6,f9,hh12,hh14,hh15,hh16]
                 ·linarith only[bad,f10,f12,f13,f16,f19,f31,f4,f6,f9,hh13,hh14,hh15,hh16]
            ·obtain hh12|hh12:=lt_or_ge (a+y+ρ-2*τ) (-5)
             ·obtain f23|f23|f23:=f23
              ·exact δa 5 f20.1 f23
              ·exact δv 4 bad f46 f6.1 f20.2 f9 f10 f17 f23 f5 f4.2 hh5 f13
              ·exact δu 26 bad f23 f26 f46 f6.1 hh12 f5 f17 f9 f10 f20.2 f13
             ·linarith only[bad,f10,f11,f13,f17,f19,f46,f5,f6,f9,hh10,hh12,hh5]
         ·obtain hh9|hh9:=lt_or_ge (a+y+ρ-2*τ) (-2)
          ·obtain hh10|hh10:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
           ·obtain f43|f43|f43|f43|f43|f43|f43|f43:=f43
            ·exact δa 5 f20.1 f43
            ·exact δd 2 f13 f6.1 f20.2 f7 f43
            ·exact δv 8 bad f43 f46 f6.1 f5 hh8 f20.2 f9 f10 f13 f16 f20.1
            ·linarith only[bad,f10,f13,f16,f20,f31,f43,f46,f5,f6,f9,hh10,hh8]
            ·exact δc 13 f43 hh7
            ·linarith only[bad,f10,f13,f16,f20,f31,f43,f46,f5,f6,f9,hh10,hh8]
            ·exact δd 5 f43 hh9
            ·obtain f17|f17|f17:=f17
             ·exact δf 15 f17 hh8 f43 f7 f20.2 hh10
             ·exact δv 6 bad f46 f6.1 f20.2 f9 hh8 hh5 f10 f16 f17 f4.2 f13
             ·exact δv 5 bad f46 f6.1 f20.2 f9 f10 f17 hh8 f5 f4.2 hh5 f13
           ·exact δv 24 bad f9 f10 f33 f16 f31.1 f5 f7 f13 f19.2 hh10 hh5
          ·exact δv 9 bad f6.1 f46 hh7 f16 f5 hh9 f9 f10 f13 f19.2 hh5
       ·obtain f24|f24:=f24
        ·obtain f23|f23|f23:=f23
         ·exact δa 5 f20.1 f23
         ·linarith only[bad,f10,f13,f16,f19,f23,f35,f38,f4,f46,f6,f9,hh5,hh6]
         ·linarith only[bad,f10,f13,f16,f19,f23,f35,f38,f4,f46,f6,f9,hh5,hh6]
        ·linarith only[bad,f10,f13,f16,f19,f24,f35,f38,f4,f46,f6,f9,hh5,hh6]
   ·obtain f43|f43|f43|f43|f43|f43|f43|f43:=f43
    ·exact δa 5 f20.1 f43
    ·exact δd 2 f13 f6.1 f20.2 f7 f43
    ·exact δc 3 f14 f43 f7 f26.2
    ·exact δd 0 f14 f43 f20.2 f26.2 f7
    ·exact δf 14 f19.2 f26.1 f6.1 f43 f7 f26.2
    ·exact δh 0 f14 f43 f6.1 f20.2 f26.1 f26.2 f7
    ·exact δn 12 bad f9 f10 f34 f5 f15 f26.1 f43 f26.2 f19.2 hh0
    ·obtain f46|f46|f46|f46|f46|f46|f46|f46|f46:=f46
     ·exact δa 5 f20.1 f46
     ·exact δd 2 f13 f6.1 f20.2 f7 f46
     ·exact δc 3 f14 f46 f7 f26.2
     ·exact δd 0 f14 f46 f20.2 f26.2 f7
     ·exact δf 14 f19.2 f26.1 f6.1 f46 f7 f26.2
     ·exact δh 0 f14 f46 f6.1 f20.2 f26.1 f26.2 f7
     ·exact δv 25 bad f9 f10 f33 f43 f5 f15 f26.1 f46 f26.2 f19.2 hh0
     ·obtain hh5|hh5:=lt_or_ge ((a+y+ρ-2*τ+t)/2) 0
      ·obtain f44|f44|f44|f44|f44|f44|f44|f44:=f44
       ·exact δa 5 f20.1 f44
       ·exact δd 2 f13 f6.1 f20.2 f7 f44
       ·exact δc 3 f14 f44 f7 f26.2
       ·exact δd 0 f14 f44 f20.2 f26.2 f7
       ·exact δf 14 f19.2 f26.1 f6.1 f44 f7 f26.2
       ·exact δh 1 f14 f44 f6.1 f19.1 f26.1 f26.2 f7
       ·exact δu 28 bad f14 f46 f44 f9 f10 f6.2 f26.1 f5 f19.2 f4.2 f15
       ·obtain hh7|hh7:=lt_or_ge ρ 1
        ·exact δi 0 f14 f26.1 f6.1 f44 f20.2 hh5 hh7
        ·exact δn 9 bad f9 f10 f46 f16 f14 f19.2 f5 f26.1 f7 hh7
      ·linarith only[bad,f10,f14,f15,f16,f19,f26,f35,f46,f5,f6,f9,hh5]
     ·obtain hh5|hh5:=lt_or_ge τ 2
      ·exact δn 14 bad f9 f10 f20.2 f34 f5 f15 f26.1 f7 hh5 hh0
      ·obtain hh6|hh6:=lt_or_ge ρ 1
       ·exact δv 2 bad f46 f6.1 f20.2 f9 f10 f26.1 f14 hh5 f4.2 f15 hh6
       ·obtain f17|f17|f17:=f17
        ·exact δv 26 bad f9 f10 f33 f43 f20.2 f5 f16 f26.1 f17 f7 hh6
        ·exact δv 0 bad f46 f6.1 f20.2 f9 f10 f14 f16 f17 f5 f26.1 f7
        ·exact δv 11 bad f26.2 f33 f43 f14 f17 f9 f10 f20.2 f5 f26.1 f7
private theorem FSM {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:wdd j a ρ τ y t φ) (lev:j=0):
 0<=319600*((8*a+20*ρ-8*τ))+1443200*(H)+138872*(y)-1444824*(τ)+1445824*((wci 2 τ))+413600*(φ)+56791*(i)+224671*(m)-1003588*((a%2))-283376*(if (1:ℤ)<= a then (1:ℤ) else 0)+0:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl
 have hp:=s.umi
 have floor0:=info.floor.first lev
 unfold zz at floor0
 have f3:0<=(a%2)-a+2*(a/2)/\0<=-((a%2)-a+2*(a/2)):=by omega
 have f4:0<=(a%2)/\0<=1-(a%2):=by omega
 have f5:0<= a-(a%2):=by clear*-ha;omega
 have f6:0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=by clear*-tt0;omega
 have f7:0<= a:=by clear*-ha;omega
 have f8:0<=τ:=by clear*-ht;omega
 have f9:0<= i:=by clear*-hn;omega
 have f10:0<= m:=by clear*-mn;omega
 have f11:0<=τ-2*(τ/2)/\0<=-(τ-2*(τ/2)):=by clear*-dv;omega
 have f13:0<= H:=by clear*-mh;omega
 have f14:0<=(8*a+20*ρ-8*τ):=by clear*-d;omega
 have f15:0<=(wci 2 τ):=by unfold wci ucQ;split_ifs<;>omega
 have f16:0<=(wci 2 τ)-τ+2:=by unfold wci ucQ;split_ifs<;>omega
 have f19:0<= y/\0<=1-y:=by clear*-hy;split_ifs at hy<;>omega
 have f20:0<=-τ/\0<=-y\/0<=τ-1/\0<= y-1:=by clear*-hy;split_ifs at hy<;>omega
 have f21:0<=-τ\/0<=(8*a+20*ρ-8*τ)+4*H-4*a+(-4)\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+3\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+5:=by clear*-hp;omega
 have f22:0<=τ-1\/0<=(8*a+20*ρ-8*τ)-a+0:=by clear*-pol;omega
 have f26:0<=-a/\0<=-(if (1:ℤ)<= a then (1:ℤ) else 0)\/0<= a-1/\0<=(if (1:ℤ)<= a then (1:ℤ) else 0)-1/\0<=1-(if (1:ℤ)<= a then (1:ℤ) else 0):=by split_ifs<;>omega
 have f27:0<=1-(if (1:ℤ)<= a then (1:ℤ) else 0):=by split_ifs<;>omega
 have f35:0<=((a+y+ρ-2*τ))-2*((a+y+ρ-2*τ)/2)/\0<=1-((a+y+ρ-2*τ))+2*((a+y+ρ-2*τ)/2):=by omega
 have f37:0<=φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2):=by clear*-floor0;omega
 have f38:0<=φ+1:=by clear*-floor0;omega
 have f47:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by
  clear*-info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.1
   simp only[zz,wd1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f49:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=φ+(a+y+ρ-2*τ)\/0<=4*φ+4*(a+y+ρ-2*τ)+4-(3*a+1)+1\/0<=4*φ+4*(a+y+ρ-2*τ)+4-(4*a+3*y+4*ρ+1)+1\/0<=2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y)\/0<=2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y+(a+y+ρ-2*τ))\/0<=2*φ+2*(a+y+ρ-2*τ)+2-t\/0<=2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear*-info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,wd1,wfi,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f50:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=φ+(a+y+ρ-2*τ)+1\/0<=2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear*-info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,wd1,wfi,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98:0<=(wci 2 τ):=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f111:0<=2*t-a-H-y/\0<= a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have f112:0<=τ:=by exact s.ht
 have f104:0<=3-τ\/0<=τ-5\/0<=(wci 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f108:0<=7-τ\/0<=τ-9\/0<=(wci 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 by_contra! zB
 have bad:0<=-1-(319600*((8*a+20*ρ-8*τ))+1443200*(H)+138872*(y)-1444824*(τ)+1445824*((wci 2 τ))+413600*(φ)+56791*(i)+224671*(m)-1003588*((a%2))-283376*(if (1:ℤ)<= a then (1:ℤ) else 0)+0):=by clear*-zB;omega
 obtain f26|f26:=f26
 ·obtain hh1|hh1:=lt_or_ge φ 0
  ·obtain hh2|hh2:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
   ·obtain f20|f20:=f20
    ·exact δf 9 f14 f35.2 f7 f19.1 f20.1 hh2
    ·obtain f21|f21|f21|f21:=f21
     ·exact δa 5 f20.1 f21
     ·obtain f47|f47|f47|f47|f47|f47|f47|f47:=f47
      ·exact δa 5 f20.1 f47
      ·exact δd 28 f13 f6.1 f20.2 f7 f47
      ·exact δc 11 f14 f47 f7 f20.1
      ·exact δd 9 f14 f47 f20.1 f20.2 f7
      ·exact δi 7 f20.2 f21 f6.1 f47 f35.2 f7 hh2
      ·exact δi 6 f20.2 f21 f6.1 f35.2 f47 f7 hh2
      ·exact δf 3 f35.2 f47 hh2
      ·exact δh 10 f37 f47 hh1
     ·linarith only[bad,f10,f13,f15,f20,f21,f26,f35,f38,f4,f7,f9,hh2]
     ·exact δf 18 f20.2 f21 f35.2 f7 hh2
   ·obtain f20|f20:=f20
    ·linarith only[bad,f10,f13,f15,f20,f26,f37,f4,f8,f9,hh1,hh2]
    ·linarith only[bad,f10,f13,f15,f19,f20,f26,f35,f38,f4,f9,hh2]
  ·obtain f20|f20:=f20
   ·exact δx 4 bad f9 f10 f19.1 f14 f26.2 hh1 f5 f26.1 f13 f15 f20.1
   ·obtain f21|f21|f21|f21:=f21
    ·exact δa 5 f20.1 f21
    ·obtain hh4|hh4:=lt_or_ge (τ/2) 1
     ·exact δb 2 f11.2 f20.1 hh4
     ·obtain f50|f50|f50|f50|f50|f50|f50|f50|f50:=f50
      ·exact δa 5 f20.1 f50
      ·exact δd 28 f13 f6.1 f20.2 f7 f50
      ·exact δd 15 f11.1 f14 f50 f7 hh4
      ·exact δf 23 f11.1 f14 f50 f20.2 f7 hh4
      ·exact δh 19 f11.1 f13 f6.1 f50 f19.2 f7 hh4
      ·exact δi 10 f11.1 f21 f50 f6.1 f13 f20.2 f7 hh4
      ·linarith only[bad,f10,f11,f13,f15,f19,f26,f4,f50,f9,hh1,hh4]
      ·obtain hh6|hh6:=lt_or_ge φ 2
       ·obtain hh7|hh7:=lt_or_ge t 1
        ·exact δd 29 f13 f6.1 f20.2 f7 hh7
        ·linarith only[bad,f10,f11,f15,f19,f26,f5,f50,f6,f9,hh4,hh6,hh7]
       ·obtain hh7|hh7:=lt_or_ge ρ 1
        ·exact δd 13 f11.1 f14 f26.1 hh4 hh7
        ·obtain hh8|hh8:=lt_or_ge t 1
         ·exact δd 29 f13 f6.1 f20.2 f7 hh8
         ·obtain hh9|hh9:=lt_or_ge (2*a+5*ρ-2*τ) 1
          ·obtain hh10|hh10:=lt_or_ge τ 3
           ·linarith only[bad,f10,f15,f19,f26,f5,f6,f7,f9,hh10,hh6,hh7,hh8]
           ·obtain hh11|hh11:=lt_or_ge (τ/2) 2
            ·exact δb 5 f11.2 hh10 hh11
            ·linarith only[bad,f10,f11,f14,f16,f19,f26,f5,f50,f6,f9,hh11,hh8]
          ·have divided:τ % 4=0\/τ % 4=2:=by clear*-dv;omega
           rcases divided with zP|zP
           ·by_cases hExc:1<= a
            ·have w60:(if 1<= a then (1:ℤ) else 0)<=(0:ℤ):=by clear*-f26 zP dv ht hExc;omega
             have w84: -(if 1<= a then (1:ℤ) else 0)<=(-1:ℤ):=by clear*-zP dv ht hExc;omega
             exact δa 6 w60 w84
            ·have zL:1553212*a+6392000*ρ-4001624*τ+1443200*H+138872*y+1445824*(wci 2 τ)+413600*φ+56791*i+224671*m+2007176*((a)/2)-283376*(if 1<= a then (1:ℤ) else 0) < 0:=by clear*-zB;omega
             have w2: -m<=(0:ℤ):=by clear*-mn zP dv ht hExc;omega
             have w3: -i<=(0:ℤ):=by clear*-hn zP dv ht hExc;omega
             have w4:2*t-a-H-y<=(0:ℤ):=by clear*-tt0 zP dv ht hExc;omega
             have w23: -2*((a)/2)<=(0:ℤ):=by clear*-f5 zP dv ht hExc;omega
             have w39:y-1<=(0:ℤ):=by clear*-f19 zP dv ht hExc;omega
             have w59:a<=(0:ℤ):=by clear*-f26 zP dv ht hExc;omega
             have w60:(if 1<= a then (1:ℤ) else 0)<=(0:ℤ):=by clear*-f26 zP dv ht hExc;omega
             have w67: -φ+2<=(0:ℤ):=by clear*-hh6 zP dv ht hExc;omega
             have w68: -ρ+1<=(0:ℤ):=by clear*-hh7 zP dv ht hExc;omega
             have w69: -t+1<=(0:ℤ):=by clear*-hh8 zP dv ht hExc;omega
             have w70: -2*a-5*ρ+2*τ+1<=(0:ℤ):=by clear*-hh9 zP dv ht hExc;omega
             have w82: -(wci 2 τ)+τ<=(0:ℤ):=by clear*-zP dv ht hExc;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
             linarith only[w2,w3,w4,w23,w39,w59,w60,w67,w68,w69,w70,w82,zL]
           ·by_cases hExc:1<= a
            ·have w60:(if 1<= a then (1:ℤ) else 0)<=(0:ℤ):=by clear*-f26 zP dv ht hExc;omega
             have w84: -(if 1<= a then (1:ℤ) else 0)<=(-1:ℤ):=by clear*-zP dv ht hExc;omega
             exact δa 6 w60 w84
            ·have zL:1553212*a+6392000*ρ-4001624*τ+1443200*H+138872*y+1445824*(wci 2 τ)+413600*φ+56791*i+224671*m+2007176*((a)/2)-283376*(if 1<= a then (1:ℤ) else 0) < 0:=by clear*-zB;omega
             have w2: -m<=(0:ℤ):=by clear*-mn zP dv ht hExc;omega
             have w3: -i<=(0:ℤ):=by clear*-hn zP dv ht hExc;omega
             have w4:2*t-a-H-y<=(0:ℤ):=by clear*-tt0 zP dv ht hExc;omega
             have w23: -2*((a)/2)<=(0:ℤ):=by clear*-f5 zP dv ht hExc;omega
             have w37: -(wci 2 τ)+τ-2<=(0:ℤ):=by clear*-f16 zP dv ht hExc;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
             have w39:y-1<=(0:ℤ):=by clear*-f19 zP dv ht hExc;omega
             have w59:a<=(0:ℤ):=by clear*-f26 zP dv ht hExc;omega
             have w60:(if 1<= a then (1:ℤ) else 0)<=(0:ℤ):=by clear*-f26 zP dv ht hExc;omega
             have w67: -φ+2<=(0:ℤ):=by clear*-hh6 zP dv ht hExc;omega
             have w68: -ρ+1<=(0:ℤ):=by clear*-hh7 zP dv ht hExc;omega
             have w69: -t+1<=(0:ℤ):=by clear*-hh8 zP dv ht hExc;omega
             have w70: -2*a-5*ρ+2*τ+1<=(0:ℤ):=by clear*-hh9 zP dv ht hExc;omega
             linarith only[w2,w3,w4,w23,w37,w39,w59,w60,w67,w68,w69,w70,zL]
      ·obtain hh6|hh6:=lt_or_ge φ 1
       ·linarith only[bad,f10,f11,f13,f15,f19,f26,f4,f50,f6,f9,hh4,hh6]
       ·obtain hh7|hh7:=lt_or_ge ρ 1
        ·exact δd 13 f11.1 f14 f26.1 hh4 hh7
        ·obtain hh8|hh8:=lt_or_ge t 1
         ·exact δd 29 f13 f6.1 f20.2 f7 hh8
         ·obtain hh9|hh9:=lt_or_ge (t+4*τ-y) 9
          ·linarith only[bad,f10,f16,f19,f26,f5,f6,f7,f9,hh6,hh7,hh8,hh9]
          ·obtain hh10|hh10:=lt_or_ge (a+y+ρ-2*τ) (-2)
           ·obtain hh11|hh11:=lt_or_ge τ 3
            ·linarith only[bad,f10,f15,f19,f26,f5,f6,f7,f9,hh11,hh6,hh7,hh8]
            ·obtain hh12|hh12:=lt_or_ge (τ/2) 2
             ·exact δb 5 f11.2 hh11 hh12
             ·obtain f104|f104|f104:=f104
              ·exact δb 6 f104 f11.1 hh12
              ·obtain hh14|hh14:=lt_or_ge (τ/2) 3
               ·exact δb 8 f104 f11.2 hh14
               ·linarith only[bad,f10,f11,f14,f16,f19,f26,f5,f50,f6,f9,hh14,hh8]
              ·have divided:τ % 4=0\/τ % 4=2:=by clear*-dv;omega
               rcases divided with zP|zP
               ·by_cases hExc:1<= a
                ·have w60:(if 1<= a then (1:ℤ) else 0)<=(0:ℤ):=by clear*-f26 zP dv ht hExc;omega
                 have w88: -(if 1<= a then (1:ℤ) else 0)<=(-1:ℤ):=by clear*-zP dv ht hExc;omega
                 exact δa 6 w60 w88
                ·have zL:1553212*a+6392000*ρ-4001624*τ+1443200*H+138872*y+1445824*(wci 2 τ)+413600*φ+56791*i+224671*m+2007176*((a)/2)-283376*(if 1<= a then (1:ℤ) else 0) < 0:=by clear*-zB;omega
                 have w2: -m<=(0:ℤ):=by clear*-mn zP dv ht hExc;omega
                 have w3: -i<=(0:ℤ):=by clear*-hn zP dv ht hExc;omega
                 have w4:2*t-a-H-y<=(0:ℤ):=by clear*-tt0 zP dv ht hExc;omega
                 have w23: -2*((a)/2)<=(0:ℤ):=by clear*-f5 zP dv ht hExc;omega
                 have w31: -τ+2*((τ)/2)<=(0:ℤ):=by clear*-f11 zP dv ht hExc;omega
                 have w39:y-1<=(0:ℤ):=by clear*-f19 zP dv ht hExc;omega
                 have w59:a<=(0:ℤ):=by clear*-f26 zP dv ht hExc;omega
                 have w60:(if 1<= a then (1:ℤ) else 0)<=(0:ℤ):=by clear*-f26 zP dv ht hExc;omega
                 have w64: -4*a-20*ρ+8*τ-4*H+4<=(0:ℤ):=by clear*-f21 zP dv ht hExc;omega
                 have w66: -2*φ-a-y-ρ+2*τ+t-2<=(0:ℤ):=by clear*-f50 zP dv ht hExc;omega
                 have w69: -t+1<=(0:ℤ):=by clear*-hh8 zP dv ht hExc;omega
                 have w73: -((τ)/2)+2<=(0:ℤ):=by clear*-hh12 zP dv ht hExc;omega
                 have w74: -(wci 2 τ)+τ<=(0:ℤ):=by clear*-f104 zP dv ht hExc;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                 linarith only[w2,w3,w4,w23,w31,w39,w59,w60,w64,w66,w69,w73,w74,zL]
               ·by_cases hExc:1<= a
                ·have w74: -(wci 2 τ)+τ<=(0:ℤ):=by clear*-f104 zP dv ht hExc;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                 have w85:(wci 2 τ)-τ<=(-2:ℤ):=by clear*-zP dv ht hExc;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                 exact δb 0 w74 w85
                ·have w74: -(wci 2 τ)+τ<=(0:ℤ):=by clear*-f104 zP dv ht hExc;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                 have w85:(wci 2 τ)-τ<=(-2:ℤ):=by clear*-zP dv ht hExc;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                 exact δb 0 w74 w85
           ·linarith only[bad,f10,f16,f19,f26,f5,f6,f9,hh10,hh6,hh8,hh9]
    ·exact δx 1 bad f9 f10 f20.2 f21 f26.2 f7 hh1 f4.2 f15 f13 f20.1
    ·exact δw 29 bad f9 f10 f20.2 f21 f26.2 hh1 f4.2 f7 f13 f15 f20.1
 ·obtain hh1|hh1:=lt_or_ge t 1
  ·exact δe 2 f13 f6.1 f19.1 f26.1 hh1
  ·obtain f20|f20:=f20
   ·obtain f22|f22:=f22
    ·exact δa 0 f20.1 f22
    ·obtain hh4|hh4:=lt_or_ge ρ 0
     ·obtain hh5|hh5:=lt_or_ge t 2
      ·exact δh 22 f13 f14 f6.1 f19.1 f8 hh4 hh5
      ·obtain hh6|hh6:=lt_or_ge H 1
       ·obtain hh7|hh7:=lt_or_ge (a/2) 2
        ·exact δh 9 f20.2 f6.2 f3.1 f4.2 hh6 hh5 hh7
        ·obtain hh8|hh8:=lt_or_ge t 3
         ·linarith only[bad,f10,f13,f15,f19,f20,f22,f27,f3,f38,f6,f9,hh7,hh8]
         ·linarith only[bad,f10,f13,f15,f20,f22,f27,f38,f4,f6,f9,hh8]
       ·linarith only[bad,f10,f15,f20,f22,f27,f38,f4,f6,f9,hh5,hh6]
     ·exact δx 5 bad f9 f10 f19.1 f27 f38 f4.2 f13 f15 f20.1 f26.1 hh4
   ·obtain f21|f21|f21|f21:=f21
    ·exact δa 5 f20.1 f21
    ·obtain f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49:=f49
     ·exact δa 5 f20.1 f49
     ·exact δa 4 f49 hh1
     ·exact δw 28 bad f9 f10 f20.2 f21 f27 f38 f4.2 f49 f15 f26.1 f20.1
     ·exact δd 8 f14 f49 f20.1 f20.2 f26.1
     ·exact δg 3 f13 f19.2 f6.1 f26.1 f49 f20.1
     ·exact δh 21 f13 f21 f6.1 f49 f20.2 f26.1 f20.1
     ·obtain hh5|hh5:=lt_or_ge (τ/2) 1
      ·exact δb 2 f11.2 f20.1 hh5
      ·obtain hh6|hh6:=lt_or_ge (a%2) 1
       ·exact δw 26 bad f9 f10 f49 f21 f13 f19.2 f27 f16 f15 f26.1 hh6
       ·obtain hh7|hh7:=lt_or_ge ρ 1
        ·linarith only[bad,f10,f11,f14,f15,f19,f21,f27,f4,f49,f9,hh5,hh7]
        ·obtain hh8|hh8:=lt_or_ge (t+4*τ-y) 9
         ·linarith only[bad,f10,f13,f16,f19,f26,f27,f4,f49,f9,hh1,hh7,hh8]
         ·obtain hh9|hh9:=lt_or_ge φ 2
          ·exact δw 27 bad f9 f10 f27 f49 f26.1 f4.2 f13 f15 f19.2 hh9 hh7
          ·obtain hh10|hh10:=lt_or_ge (a+y+ρ-2*τ) (-1)
           ·obtain hh11|hh11:=lt_or_ge τ 3
            ·exact δx 3 bad f9 f10 f20.2 f27 hh9 f4.2 f13 f15 f26.1 hh11 hh7
            ·obtain hh12|hh12:=lt_or_ge (τ/2) 2
             ·exact δb 5 f11.2 hh11 hh12
             ·linarith only[bad,f10,f11,f13,f16,f19,f21,f26,f27,f4,f49,f9,hh12]
           ·linarith only[bad,f10,f13,f16,f19,f27,f4,f6,f9,hh10,hh7,hh8,hh9]
     ·obtain hh5|hh5:=lt_or_ge (τ/2) 1
      ·exact δb 2 f11.2 f20.1 hh5
      ·obtain hh6|hh6:=lt_or_ge (a%2) 1
       ·obtain hh7|hh7:=lt_or_ge (a/2) 1
        ·exact δc 18 f26.1 f3.1 hh6 hh7
        ·linarith only[bad,f10,f13,f16,f20,f21,f27,f3,f38,f4,f9,hh7]
       ·obtain hh7|hh7:=lt_or_ge ρ 1
        ·linarith only[bad,f10,f11,f14,f15,f19,f21,f27,f4,f49,f9,hh5,hh7]
        ·obtain hh8|hh8:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
         ·obtain f47|f47|f47|f47|f47|f47|f47|f47:=f47
          ·exact δa 5 f20.1 f47
          ·exact δa 4 f47 hh1
          ·exact δw 24 bad f9 f49 f10 f19.2 f27 f16 f47 f4.2 f13 f26.1 hh7
          ·exact δc 19 f20.2 f47 f26.1 hh7
          ·linarith only[bad,f10,f13,f16,f19,f26,f27,f4,f47,f49,f9,hh1,hh7]
          ·linarith only[bad,f10,f13,f16,f19,f26,f27,f4,f47,f49,f9,hh1,hh7]
          ·exact δw 25 bad f9 f49 f10 f27 f4.2 f16 f47 f13 f19.2 f26.1 hh7
          ·obtain hh10|hh10:=lt_or_ge τ 3
           ·exact δf 19 f20.2 f47 f26.1 hh7 hh10 hh8
           ·obtain hh11|hh11:=lt_or_ge (τ/2) 2
            ·exact δb 5 f11.2 hh10 hh11
            ·linarith only[bad,f10,f11,f13,f16,f19,f21,f26,f27,f4,f49,f9,hh11]
         ·linarith only[bad,f10,f11,f13,f15,f19,f27,f35,f38,f4,f9,hh5,hh7,hh8]
     ·obtain hh5|hh5:=lt_or_ge τ 2
      ·exact δw 21 bad f49 f20.2 f9 f10 f21 f13 f27 f4.2 hh5 f15 f26.1
      ·obtain hh6|hh6:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
       ·obtain f47|f47|f47|f47|f47|f47|f47|f47:=f47
        ·exact δa 5 f20.1 f47
        ·exact δa 4 f47 hh1
        ·exact δc 10 f14 f47 f26.1 hh5
        ·exact δd 10 f14 f47 f20.2 f26.1 hh5
        ·exact δg 2 f13 f19.2 f6.1 f26.1 f47 hh5
        ·exact δh 20 f13 f21 f6.1 f47 f20.2 f26.1 hh5
        ·exact δf 3 f35.2 f47 hh6
        ·linarith only[bad,f10,f13,f16,f20,f21,f26,f27,f4,f47,f49,f9,hh6]
       ·linarith only[bad,f10,f13,f15,f19,f21,f27,f35,f37,f4,f9,hh5,hh6]
     ·linarith only[bad,f10,f13,f15,f19,f20,f21,f26,f27,f4,f49,f6,f9]
     ·linarith only[bad,f10,f13,f15,f16,f19,f21,f26,f27,f4,f49,f6,f9]
     ·obtain hh5|hh5:=lt_or_ge (τ/2) 1
      ·exact δb 2 f11.2 f20.1 hh5
      ·obtain hh6|hh6:=lt_or_ge (a%2) 1
       ·obtain hh7|hh7:=lt_or_ge (a/2) 1
        ·exact δc 18 f26.1 f3.1 hh6 hh7
        ·linarith only[bad,f10,f13,f16,f20,f21,f27,f3,f38,f4,f9,hh7]
       ·obtain hh7|hh7:=lt_or_ge ρ 1
        ·linarith only[bad,f10,f11,f14,f15,f19,f21,f27,f4,f49,f6,f9,hh5,hh7]
        ·obtain hh8|hh8:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
         ·obtain f47|f47|f47|f47|f47|f47|f47|f47:=f47
          ·exact δa 5 f20.1 f47
          ·exact δa 4 f47 hh1
          ·linarith only[bad,f10,f13,f16,f19,f26,f27,f4,f47,f49,f9,hh1,hh7]
          ·exact δc 19 f20.2 f47 f26.1 hh7
          ·linarith only[bad,f10,f13,f16,f19,f26,f27,f4,f47,f49,f9,hh1,hh7]
          ·linarith only[bad,f10,f13,f16,f19,f26,f27,f4,f47,f49,f9,hh1,hh7]
          ·linarith only[bad,f10,f13,f16,f19,f26,f27,f4,f47,f49,f9,hh1,hh7]
          ·obtain hh10|hh10:=lt_or_ge τ 3
           ·exact δf 19 f20.2 f47 f26.1 hh7 hh10 hh8
           ·obtain hh11|hh11:=lt_or_ge (τ/2) 2
            ·exact δb 5 f11.2 hh10 hh11
            ·linarith only[bad,f10,f11,f13,f16,f19,f21,f26,f27,f4,f49,f6,f9,hh11]
         ·linarith only[bad,f10,f11,f13,f15,f19,f27,f35,f38,f4,f9,hh5,hh7,hh8]
     ·obtain hh5|hh5:=lt_or_ge (τ/2) 1
      ·exact δb 2 f11.2 f20.1 hh5
      ·obtain hh6|hh6:=lt_or_ge (a/2) 1
       ·obtain hh7|hh7:=lt_or_ge ρ 1
        ·exact δh 13 f11.1 f14 f3.1 f4.2 hh5 hh6 hh7
        ·obtain hh8|hh8:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
         ·obtain f47|f47|f47|f47|f47|f47|f47|f47:=f47
          ·exact δa 5 f20.1 f47
          ·exact δa 4 f47 hh1
          ·exact δd 26 f11.1 f47 f26.1 hh7 hh5
          ·exact δc 19 f20.2 f47 f26.1 hh7
          ·exact δd 20 f11.1 f47 f19.2 hh1 hh5
          ·exact δh 15 f11.1 f47 f26.1 hh1 hh7 hh5
          ·linarith only[bad,f10,f11,f13,f15,f19,f27,f4,f47,f49,f9,hh1,hh5,hh7]
          ·obtain hh10|hh10:=lt_or_ge τ 3
           ·exact δf 19 f20.2 f47 f26.1 hh7 hh10 hh8
           ·obtain hh11|hh11:=lt_or_ge (τ/2) 2
            ·exact δb 5 f11.2 hh10 hh11
            ·obtain f104|f104|f104:=f104
             ·exact δb 6 f104 f11.1 hh11
             ·obtain hh13|hh13:=lt_or_ge (τ/2) 3
              ·exact δb 8 f104 f11.2 hh13
              ·obtain hh14|hh14:=lt_or_ge φ 4
               ·linarith only[bad,f10,f11,f13,f16,f19,f27,f4,f49,f6,f9,hh13,hh14,hh7]
               ·exact δw 22 bad f20.1 f21 f16 f9 f10 f13 f20.2 f27 hh14 f4.2 f26.1
             ·exact δw 23 bad f20.1 f21 f104 f9 f10 f13 f20.2 f27 f38 f4.2 f26.1
         ·linarith only[bad,f10,f11,f13,f15,f19,f27,f35,f38,f4,f9,hh5,hh7,hh8]
       ·linarith only[bad,f10,f13,f16,f20,f21,f27,f3,f38,f4,f9,hh6]
    ·exact δx 2 bad f9 f10 f20.2 f21 f26.1 f27 f38 f4.2 f15 f13 f20.1
    ·exact δx 0 bad f9 f10 f20.2 f21 f27 f38 f26.1 f4.2 f13 f15 f20.1
private theorem FMj {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:wdd j a ρ τ y t φ) (lev:j=0):
 0<=319600*((8*a+20*ρ-8*τ))+1443200*(H)+138872*(y)-1444824*(τ)+1445824*((wci 2 τ))+413600*(φ)+56791*(i)+224671*(m)-1003588*((a%2))-3936928:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have floor0:=info.floor.first lev
 unfold zz at floor0
 have f4:0<=(a%2)/\0<=1-(a%2):=by omega
 have f6:0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=by clear*-tt0;omega
 have f9:0<= i:=by clear*-hn;omega
 have f10:0<= m:=by clear*-mn;omega
 have f11:0<=τ-2*(τ/2)/\0<=-(τ-2*(τ/2)):=by clear*-dv;omega
 have f13:0<= H:=by clear*-mh;omega
 have f14:0<=(8*a+20*ρ-8*τ)-16:=by clear*-d;omega
 have f15:0<=(wci 2 τ):=by unfold wci ucQ;split_ifs<;>omega
 have f16:0<=(wci 2 τ)-τ+2:=by unfold wci ucQ;split_ifs<;>omega
 have f19:0<= y/\0<=1-y:=by clear*-hy;split_ifs at hy<;>omega
 have f20:0<=-τ/\0<=-y\/0<=τ-1/\0<= y-1:=by clear*-hy;split_ifs at hy<;>omega
 have f22:0<= a-1/\0<=-(a-1):=by clear*-sim;omega
 have f26:0<=φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2):=by clear*-floor0;omega
 have f27:0<=φ+1:=by clear*-floor0;omega
 have f36:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by
  clear*-info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.1
   simp only[zz,wd1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f38:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=φ+(a+y+ρ-2*τ)\/0<=4*φ+4*(a+y+ρ-2*τ)+4-(3*a+1)+1\/0<=4*φ+4*(a+y+ρ-2*τ)+4-(4*a+3*y+4*ρ+1)+1\/0<=2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y)\/0<=2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y+(a+y+ρ-2*τ))\/0<=2*φ+2*(a+y+ρ-2*τ)+2-t\/0<=2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear*-info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,wd1,wfi,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98:0<=(wci 2 τ):=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f111:0<=2*t-a-H-y/\0<= a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have f112:0<=τ:=by exact s.ht
 have f118:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2):=by omega
 have f115:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by
  have ha0:=s.ha
  clear*-info ha0
  by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.1
   unfold zz at law;omega
  unfold uiu ufA at eq;omega
 have f104:0<=3-τ\/0<=τ-5\/0<=(wci 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f108:0<=7-τ\/0<=τ-9\/0<=(wci 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 by_contra! zB
 have bad:0<=-1-(319600*((8*a+20*ρ-8*τ))+1443200*(H)+138872*(y)-1444824*(τ)+1445824*((wci 2 τ))+413600*(φ)+56791*(i)+224671*(m)-1003588*((a%2))-3936928):=by clear*-zB;omega
 exact _go 120 (_B 6 (_B 3 (_B 1 (_L (a%2)) (_B 2 (_L (t)) (_L (a)))) (_B 4 (_L (H)) (_B 5 (_L (y)) (_L (i))))) (_B 9 (_B 7 (_L (m)) (_B 8 (_L (τ)) (_L (τ/2)))) (_B 11 (_B 10 (_L (ρ)) (_L (((wci 2 τ))))) (_B 12 (_L (φ)) (_L ((a+y+ρ-2*τ)/2)))))) (_B 17 (_B 8 (_B 4 (_B 2 (_B 1 (_L (_p _v0)) (_L (_p (_s (_n 1) _v0)))) (_B 3 (_L (_p (_s (_s (_s (_m 2 _v1) _v2) _v3) _v4))) (_L (_p (_g (_s (_s (_s (_m 2 _v1) _v2) _v3) _v4)))))) (_B 6 (_B 5 (_L (_p _v5)) (_L (_p _v6))) (_B 7 (_L (_p (_s _v7 (_m 2 _v8)))) (_L (_p (_g (_s _v7 (_m 2 _v8)))))))) (_B 12 (_B 10 (_B 9 (_L (_p _v3)) (_L (_p (_s (_s (_a (_m 8 _v2) (_m 20 _v9)) (_m 8 _v7)) (_n 16))))) (_B 11 (_L (_p _v10)) (_L (_p (_a (_s _v10 _v7) (_n 2)))))) (_B 14 (_B 13 (_L (_p _v4)) (_L (_p (_s (_n 1) _v4)))) (_B 15 (_L (_al (_bo (_p (_g _v7)) (_p (_g _v4))) (_bo (_p (_s _v7 (_n 1))) (_p (_s _v4 (_n 1)))))) (_B 16 (_L (_p (_s _v2 (_n 1)))) (_L (_p (_g (_s _v2 (_n 1)))))))))) (_B 26 (_B 21 (_B 19 (_B 18 (_L (_p (_s (_a _v11 (_s (_a (_a _v2 _v4) _v9) (_m 2 _v7))) (_m 2 _v12)))) (_L (_p (_a _v11 (_n 1))))) (_B 20 (_L (_al (_p (_g _v7)) (_al (_p (_s (_g _v1) (_n 1))) (_al (_p (_s (_s (_s (_n 1) _v2) _v9) (_m 6 _v7))) (_al (_p (_s (_g (_a (_a (_a (_m 4 _v2) (_m 3 _v4)) (_m 4 _v9)) (_n 1))) (_n 1))) (_al (_p (_s (_g (_s (_a _v1 (_m 4 _v7)) _v4)) (_n 1))) (_al (_p (_s (_g (_a (_s (_a _v1 (_m 4 _v7)) _v4) (_s (_a (_a _v2 _v4) _v9) (_m 2 _v7)))) (_n 1))) (_al (_p (_s (_a (_a _v2 _v4) _v9) (_m 2 _v7))) (_p (_s (_m 2 _v12) (_s (_a (_a _v2 _v4) _v9) (_m 2 _v7)))))))))))) (_L (_al (_p (_g _v7)) (_al (_p (_s (_g _v1) (_n 1))) (_al (_p (_s (_s (_s (_n 1) _v2) _v9) (_m 6 _v7))) (_al (_p (_s (_g (_a (_a (_a (_m 4 _v2) (_m 3 _v4)) (_m 4 _v9)) (_n 1))) (_n 1))) (_al (_p (_s (_g (_s (_a _v1 (_m 4 _v7)) _v4)) (_n 1))) (_al (_p (_s (_g (_a (_s (_a _v1 (_m 4 _v7)) _v4) (_s (_a (_a _v2 _v4) _v9) (_m 2 _v7)))) (_n 1))) (_al (_p (_a _v11 (_s (_a (_a _v2 _v4) _v9) (_m 2 _v7)))) (_al (_p (_a (_s (_a (_a (_m 4 _v11) (_m 4 (_s (_a (_a _v2 _v4) _v9) (_m 2 _v7)))) (_n 4)) (_a (_m 3 _v2) (_n 1))) (_n 1))) (_al (_p (_a (_s (_a (_a (_m 4 _v11) (_m 4 (_s (_a (_a _v2 _v4) _v9) (_m 2 _v7)))) (_n 4)) (_a (_a (_a (_m 4 _v2) (_m 3 _v4)) (_m 4 _v9)) (_n 1))) (_n 1))) (_al (_p (_s (_a (_a (_m 2 _v11) (_m 2 (_s (_a (_a _v2 _v4) _v9) (_m 2 _v7)))) (_n 2)) (_s (_a _v1 (_m 4 _v7)) _v4))) (_al (_p (_s (_a (_a (_m 2 _v11) (_m 2 (_s (_a (_a _v2 _v4) _v9) (_m 2 _v7)))) (_n 2)) (_a (_s (_a _v1 (_m 4 _v7)) _v4) (_s (_a (_a _v2 _v4) _v9) (_m 2 _v7))))) (_al (_p (_s (_a (_a (_m 2 _v11) (_m 2 (_s (_a (_a _v2 _v4) _v9) (_m 2 _v7)))) (_n 2)) _v1)) (_p (_s (_a (_a (_m 2 _v11) (_s (_a (_a _v2 _v4) _v9) (_m 2 _v7))) (_n 2)) _v1))))))))))))))))) (_B 23 (_B 22 (_L (_p (_s (_s (_a (_a _v2 _v4) _v9) (_m 2 _v7)) (_m 2 _v12)))) (_L (_al (_p (_s (_n 3) _v7)) (_al (_p (_s _v7 (_n 5))) (_p (_s _v10 _v7)))))) (_B 24 (_L (_al (_p (_s (_n 7) _v7)) (_al (_p (_s _v7 (_n 9))) (_p (_s _v10 _v7))))) (_B 25 (_L (_p (_s (_g (_n 1)) (_s (_s (_a (_a (_a (_a (_s (_a (_a (_m 319600 (_s (_a (_m 8 _v2) (_m 20 _v9)) (_m 8 _v7))) (_m 1443200 _v3)) (_m 138872 _v4)) (_m 1444824 _v7)) (_m 1445824 _v10)) (_m 413600 _v11)) (_m 56791 _v5)) (_m 224671 _v6)) (_m 1003588 _v0)) (_n 3936928))))) (_L _0))))) (_B 30 (_B 28 (_B 27 (_L _0) (_L _0)) (_B 29 (_L _0) (_L _0))) (_B 32 (_B 31 (_L _0) (_L _0)) (_B 33 (_L _0) (_B 34 (_L _0) (_L _0))))))) (_E _v1 0 (_V 5 0x2190102010f010c0108) (_J 14 (_V 12 0xb02c00399ddd70a105816003830f50440e04193e803921605800e404f9c2039a160bd80e38583f0038a04e0700e240db67c3850118) (_E _v8 0 (_V 3 0x21b010e0107) (_E _v12 (-1) (_J 19 (_Z 14 19) (_J 19 (_Z 19 25) (_J 19 (_V 5 0x40029b14130c0f01098006) (_J 19 (_V 6 0x101b05130c0f0f1a01090806) (_J 19 (_V 5 0x81b01190113010d0406) (_J 19 (_V 6 0x601b141914130c0f01093006) (_J 19 (_V 12 0x430114049bddd70a103d41103816188c00e4c193e803923a85400e417da92038d160fc00e285816003888602280e180db67c3850118) (_J 20 (_Z 14 20) (_J 20 (_Z 20 25) (_J 20 (_V 4 0x14140c0f800e0109) (_J 20 (_V 5 0x5140c0f0f1a080e0109) (_J 20 (_V 7 0x281c1419141414130c0f300e0109) (_J 20 (_V 5 0x141914140c0f300e0109) (_J 20 (_E _v9 1 (_V 5 0x141d101b081001090806) (_J 22 (_V 11 0x5b39200e77775c2840f50440e04193e8039420b3e00e3c10c4a038d160fc00e2c5816003881a60580e580db67c3850118) (_J 22 (_E _v8 2 (_V 3 0x21e01070116) (_V 12 0x50e74039eddd70a103d4110381064fa00e500f25803900431280e34583f0038b048fa80e245816003880a1ce80e180db67c3850118)) (_V 11 0xddd70a103d4110381064fa00e4c193e80391021e780e680fa028e04e0700e24581600388160fc00e580db67c3850118)))) (_J 20 (_E _v9 1 (_V 5 0x141d101b081001090806) (_J 22 (_V 11 0x5b39200e77775c2840f50440e04064fa0394256f980e3c10c4a038d160fc00e2c5816003881a60580e580db67c3850118) (_J 22 (_E _v8 2 (_V 3 0x21e01070116) (_V 12 0x50e74039eddd70a103d41103810193e80e53c96028f0431280e34583f0038b048fa80e245816003880a1ce80e180db67c3850118)) (_V 11 0xddd70a103d4110381064fa00e4c193e80391021e780e680fa028e04e0700e24581600388160fc00e580db67c3850118)))) (_J 20 (_E _v9 1 (_V 5 0x141d101b081001090806) (_V 11 0x1f97e40e77775c2840f50440e04064fa03940ca3280e3e2a4029a160fc00e2c0d302c3891605800e200db67c3850118)) (_J 20 (_V 13 0x71acc80e70327d0039903775c0e10f504403810c9f400e50e3599039312f4bc0e3c6dca1039a583f000e2c5458943895816000e2036d9f03850418) (_J 20 (_E _v9 1 (_V 5 0x141d101b081001090806) (_V 12 0xb0dc9039d0327d00e67775c2840f50440e040c9f403940fcaf80e3c10c4a038d160fc00e2c0a085c3891605800e200db67c3850118)) (_J 20 (_E _v9 1 (_V 5 0x141d101b081001090806) (_J 22 (_V 12 0x16ce48039d0327d00e67775c2840f50440e040c9f4039420b3e00e3c10c4a038d160fc00e2c5816003881a60580e580db67c3850118) (_J 22 (_E _v8 2 (_V 3 0x21e01070116) (_V 13 0x1439d00e780c9f40399ddd70a103d41103810327d00e500f25803900431280e34583f0038b048fa80e245816003880a1ce80e180db67c3850118)) (_V 11 0xddd70a103d4110381064fa00e4c193e80391021e780e680fa028e04e0700e24581600388160fc00e580db67c3850118)))) (_E _v9 1 (_V 5 0x141d101b081001090806) (_J 22 (_V 12 0x17983c039d0327d00e67775c2840f50440e040c9f4039423dbb00e3c04256038d160fc00e2c58160038820aff80e580db67c3850118) (_J 22 (_E _v8 2 (_V 3 0x21e01070116) (_E _v12 (-4) (_E _v7 6 (_V 6 0x281f202014130c0f141a0109) (_E _v8 3 (_V 3 0x22101200107) (_J 23 (_V 3 0x22101060117) (_J 23 (_E _v8 4 (_V 3 0x22201070117) (_V 13 0xa20d00e880c9f40399ddd70a103d41103810327d00e500792c03900109580e34583f0038b04b80c0e245816003880510680e180db67c3850118)) (_V 11 0xddd70a103d4110381064fa00e4c193e80391021e780e680fa028e04e0700e24581600388160fc00e5c0db67c3850118))))) (_V 13 0xc311800e7c04e08f4049eddd70a103d4110381064fa00e44ea15003905f6a480e34583f0038b1605800e216ce4803959c11e80e180db67c3850118))) (_V 11 0xddd70a103d4110381064fa00e4c193e80391021e780e680fa028e04e0700e24581600388160fc00e580db67c3850118))))))))))))))))))))))) (_V 13 0xc311800e700430114049bddd70a103d4110381064fa00e44ea15003905f6a480e34583f0038a1605800e216ce4803958602280e180db67c3850118))))) 25 ⟨⟨⟨⟨⟨f4.1,f4.2⟩,⟨f6.1,f6.2⟩⟩,⟨⟨f9,f10⟩,⟨f11.1,f11.2⟩⟩⟩,⟨⟨⟨f13,f14⟩,⟨f15,f16⟩⟩,⟨⟨f19.1,f19.2⟩,⟨f20,⟨f22.1,f22.2⟩⟩⟩⟩⟩,⟨⟨⟨⟨f26,f27⟩,⟨f36,f38⟩⟩,⟨⟨f118,f104⟩,⟨f108,⟨bad,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem Vbw {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:wdd j a ρ τ y t φ) (lev:j=0):
 0<=319600*((8*a+20*ρ-8*τ))+1443200*(H)+138872*(y)-1444824*(τ)+1445824*((wci 2 τ))+413600*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+0:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have ext0:=s.uuO
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have floor0:=info.floor.first lev
 unfold zz at floor0
 have f3:0<=(a%2)-a+2*(a/2)/\0<=-((a%2)-a+2*(a/2)):=by omega
 have f4:0<=(a%2)/\0<=1-(a%2):=by omega
 have f5:0<= a-(a%2):=by clear*-ha;omega
 have f6:0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=by clear*-tt0;omega
 have f7:0<= a:=by clear*-ha;omega
 have f8:0<=τ:=by clear*-ht;omega
 have f9:0<= i:=by clear*-hn;omega
 have f10:0<= m:=by clear*-mn;omega
 have f11:0<=τ-2*(τ/2)/\0<=-(τ-2*(τ/2)):=by clear*-dv;omega
 have f12:0<=(ρ)-2*(ρ/2)/\0<=1-(ρ)+2*(ρ/2):=by omega
 have f13:0<= H:=by clear*-mh;omega
 have f14:0<=(8*a+20*ρ-8*τ):=by clear*-d;omega
 have f15:0<=(wci 2 τ):=by unfold wci ucQ;split_ifs<;>omega
 have f16:0<=(wci 2 τ)-τ+2:=by unfold wci ucQ;split_ifs<;>omega
 have f19:0<= y/\0<=1-y:=by clear*-yl yh;omega
 have f20:0<=-τ\/0<=-y:=by clear*-yu;omega
 have f22:0<=(8*a+20*ρ-8*τ)-a+3*y\/0<=(8*a+20*ρ-8*τ)-4*a+4*H:=by clear*-pol;omega
 have f30:0<=(8*a+20*ρ-8*τ)-1\/0<=τ-1\/0<=-a:=by have hn70:=s.ht;clear*-d e0 hn70;omega
 have f31:0<=(8*a+20*ρ-8*τ)+4*H-4*a-4*y\/0<=(8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H\/0<=(8*a+20*ρ-8*τ)+5*y-3*a-32*τ:=by clear*-ext0;omega
 have f33:0<=((a+y+ρ-2*τ))-2*((a+y+ρ-2*τ)/2)/\0<=1-((a+y+ρ-2*τ))+2*((a+y+ρ-2*τ)/2):=by omega
 have f35:0<=φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2):=by clear*-floor0;omega
 have f36:0<=φ+1:=by clear*-floor0;omega
 have f45:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by
  clear*-info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.1
   simp only[zz,wd1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f48:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=φ+(a+y+ρ-2*τ)+1\/0<=2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear*-info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,wd1,wfi,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98:0<=(wci 2 τ):=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f111:0<=2*t-a-H-y/\0<= a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have f112:0<=τ:=by exact s.ht
 have f104:0<=3-τ\/0<=τ-5\/0<=(wci 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f108:0<=7-τ\/0<=τ-9\/0<=(wci 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 by_contra! zB
 have bad:0<=-1-(319600*((8*a+20*ρ-8*τ))+1443200*(H)+138872*(y)-1444824*(τ)+1445824*((wci 2 τ))+413600*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+0):=by clear*-zB;omega
 obtain hh0|hh0:=lt_or_ge φ 0
 ·obtain hh1|hh1:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
  ·obtain f45|f45|f45|f45|f45|f45|f45|f45:=f45
   ·exact δf 9 f14 f33.2 f7 f19.1 f45 hh1
   ·exact δe 0 f13 f6.1 f19.1 f7 f45
   ·exact δf 12 f14 f45 f33.2 f7 f19.1 hh1
   ·exact δf 8 f14 f33.2 f45 f7 hh1 f19.1
   ·exact δi 19 f13 f14 f6.1 f45 f33.2 f19.1 f7 hh1
   ·exact δi 18 f13 f14 f6.1 f45 f33.2 f19.1 f7 hh1
   ·exact δf 3 f33.2 f45 hh1
   ·exact δh 10 f35 f45 hh0
  ·obtain hh2|hh2:=lt_or_ge t 1
   ·linarith only[bad,f10,f13,f15,f35,f4,f6,f7,f8,f9,hh0,hh1,hh2]
   ·obtain f30|f30|f30:=f30
    ·obtain hh4|hh4:=lt_or_ge (a+y+ρ-2*τ) 2
     ·obtain hh5|hh5:=lt_or_ge y 1
      ·obtain f22|f22:=f22
       ·obtain f31|f31|f31:=f31
        ·exact δt 9 bad f31 f35 f9 f10 f13 hh5 f4.2 f15 f8 hh0 hh1
        ·exact δt 15 bad f31 f6.2 hh4 f9 f10 f36 f8 hh5 f4.2 f15 hh2
        ·exact δu 7 bad f9 f10 f31 f6.2 f13 f36 f4.2 f15 hh2 hh5 f8
       ·exact δs 21 bad f22 f35 f9 f10 f13 f4.2 f15 f8 hh0 hh5 hh1
      ·obtain f20|f20:=f20
       ·exact δt 4 bad f30 f5 f6.2 hh4 f9 f10 f36 f15 hh2 hh5 f20
       ·exact δa 1 f20 hh5
     ·obtain hh5|hh5:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
      ·exact δf 4 f33.2 hh4 hh5
      ·obtain hh6|hh6:=lt_or_ge (ρ/2) 0
       ·obtain hh7|hh7:=lt_or_ge a 4
        ·first | exact δu 2 bad f9 f10 f4.2 f13 f15 f35 hh7 f19.2 hh0 f8 hh5 | (unfold wci ucQ at zB;split_ifs at zB<;>omega)
        ·obtain hh8|hh8:=lt_or_ge (a/2) 2
         ·exact δc 9 f3.1 f4.2 hh7 hh8
         ·obtain f22|f22:=f22
          ·obtain hh10|hh10:=lt_or_ge (a+y+ρ-2*τ) 4
           ·obtain f31|f31|f31:=f31
            ·linarith only[bad,f10,f12,f15,f19,f22,f3,f31,f36,f4,f9,hh6,hh8]
            ·exact δt 14 bad f31 f3.2 hh10 f19.1 f9 f10 f36 f13 f15 hh8 f8
            ·exact δs 26 bad f22 f31 hh10 f9 f10 f36 f3.2 hh7 f13 f15 hh8
           ·obtain hh11|hh11:=lt_or_ge ((a+y+ρ-2*τ)/2) 2
            ·exact δf 5 f33.2 hh10 hh11
            ·obtain hh12|hh12:=lt_or_ge a 7
             ·linarith only[bad,f10,f13,f15,f19,f3,f35,f8,f9,hh0,hh11,hh12,hh8]
             ·obtain f20|f20:=f20
              ·first | exact δm 21 bad f9 f10 f22 f36 hh12 f19.2 f4.2 f13 f15 f20 | (unfold wci ucQ at zB;split_ifs at zB<;>omega)
              ·obtain f31|f31|f31:=f31
               ·exact δs 24 bad f22 f31 f35 f9 f10 hh0 f13 f20 f4.2 f15 hh11
               ·exact δs 27 bad f22 f31 f35 f9 hh0 f10 f20 f4.2 hh11 f13 f15
               ·exact δs 25 bad f22 f31 f35 f9 hh0 f10 f4.2 hh11 f13 f15 f20
          ·linarith only[bad,f10,f13,f15,f19,f22,f3,f35,f4,f9,hh0,hh5,hh8]
       ·linarith only[bad,f10,f12,f13,f15,f19,f33,f36,f4,f8,f9,hh5,hh6]
    ·obtain f20|f20:=f20
     ·exact δa 0 f20 f30
     ·obtain f31|f31|f31:=f31
      ·exact δt 8 bad f31 f35 f9 f10 f13 f20 f4.2 f15 f30 hh0 hh1
      ·exact δt 18 bad f31 f35 f9 hh0 f10 f20 f4.2 hh1 f13 f15 f30
      ·exact δt 13 bad f31 f35 f9 f10 f4.2 hh0 f13 f15 f20 hh1 f30
    ·linarith only[bad,f10,f14,f15,f19,f30,f33,f36,f5,f6,f9,hh1,hh2]
 ·obtain f22|f22:=f22
  ·obtain f30|f30|f30:=f30
   ·obtain hh3|hh3:=lt_or_ge a 1
    ·obtain hh4|hh4:=lt_or_ge (a+y+ρ-2*τ) 0
     ·obtain hh5|hh5:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
      ·obtain f45|f45|f45|f45|f45|f45|f45|f45:=f45
       ·exact δm 28 bad f9 f10 f19.1 f30 hh0 f5 hh3 f13 f15 f45
       ·exact δe 0 f13 f6.1 f19.1 f7 f45
       ·exact δg 7 f19.1 f30 f45 f33.2 f7 hh5
       ·exact δg 5 f19.1 f30 f33.2 f45 f7 hh5
       ·exact δi 21 f13 f30 f6.1 f45 f33.2 f19.1 f7 hh5
       ·exact δi 20 f13 f30 f6.1 f45 f33.2 f19.1 f7 hh5
       ·exact δd 7 f45 hh4
       ·obtain hh7|hh7:=lt_or_ge ρ 1
        ·exact δm 27 bad f9 f10 f19.1 f30 hh0 f5 f13 f15 hh3 hh7
        ·obtain f48|f48|f48|f48|f48|f48|f48|f48|f48:=f48
         ·exact δm 29 bad f9 f10 f19.1 hh0 f4.2 f13 f15 f48 f7 hh7
         ·exact δe 0 f13 f6.1 f19.1 f7 f48
         ·exact δm 16 bad f9 f19.1 f10 f48 hh0 f5 f13 f15 f7 hh7
         ·exact δc 20 f19.1 f48 f7 hh7
         ·exact δu 3 bad f9 f10 f48 f6.1 f19.2 hh0 f5 f13 f15 f7 hh7
         ·exact δu 21 bad f9 f10 hh0 f5 f48 f6.1 f15 f19.1 f13 f7 hh7
         ·exact δd 7 f48 hh4
         ·obtain hh9|hh9:=lt_or_ge φ 2
          ·obtain f20|f20:=f20
           ·exact δm 29 bad f9 f10 f19.1 hh0 f4.2 f13 f15 f20 f7 hh7
           ·exact δm 24 bad f9 f10 f5 f48 hh3 f13 f15 f20 hh9 hh7
          ·obtain hh10|hh10:=lt_or_ge (2*a+5*ρ-2*τ) 2
           ·obtain hh11|hh11:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
            ·obtain hh12|hh12:=lt_or_ge τ 3
             ·exact δg 4 f19.1 f45 f7 hh7 hh11 hh12
             ·obtain hh13|hh13:=lt_or_ge (τ/2) 2
              ·exact δb 5 f11.2 hh12 hh13
              ·obtain f104|f104|f104:=f104
               ·exact δb 6 f104 f11.1 hh13
               ·exact δm 19 bad f9 f10 f48 f19.2 f30 f16 f104 f5 f13 hh3
               ·have divided:τ % 4=0\/τ % 4=2:=by clear*-dv;omega
                rcases divided with zP|zP
                ·have zL:1553212*a+6392000*ρ-4001624*τ+1443200*H+138872*y+1445824*(wci 2 τ)+413600*φ+56791*i+224671*m+2007176*((a)/2) < 0:=by clear*-zB;omega
                 have w2: -m<=(0:ℤ):=by clear*-mn zP dv ht;omega
                 have w3: -i<=(0:ℤ):=by clear*-hn zP dv ht;omega
                 have w6: -H<=(0:ℤ):=by clear*-mh zP dv ht;omega
                 have w8:y-1<=(0:ℤ):=by clear*-yh zP dv ht;omega
                 have w25: -2*((a)/2)<=(0:ℤ):=by clear*-f5 zP dv ht;omega
                 have w33: -τ+2*((τ)/2)<=(0:ℤ):=by clear*-f11 zP dv ht;omega
                 have w64: -8*a-20*ρ+8*τ+1<=(0:ℤ):=by clear*-f30 zP dv ht;omega
                 have w65:a-1<=(-1:ℤ):=by clear*-hh3 zP dv ht;omega
                 have w70: -φ-a-y-ρ+2*τ-1<=(0:ℤ):=by clear*-f48 zP dv ht;omega
                 have w75: -((τ)/2)+2<=(0:ℤ):=by clear*-hh13 zP dv ht;omega
                 have w76: -(wci 2 τ)+τ<=(0:ℤ):=by clear*-f104 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                 exact δx 15 w2 zL w3 w70 w8 w64 w25 w76 w33 w6 w65 w75
                ·have w76: -(wci 2 τ)+τ<=(0:ℤ):=by clear*-f104 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                 have w87:(wci 2 τ)-τ<=(-2:ℤ):=by clear*-zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                 exact δb 0 w76 w87
            ·obtain f20|f20:=f20
             ·exact δn 0 bad f9 f10 f19.1 hh9 f4.2 f13 f15 f20 f7 hh7
             ·exact δu 18 bad f9 f10 f5 f33.1 hh3 hh9 f13 f15 f20 hh11 hh7
           ·have divided:τ % 4=0\/τ % 4=2:=by clear*-dv;omega
            rcases divided with zP|zP
            ·have zL:1553212*a+6392000*ρ-4001624*τ+1443200*H+138872*y+1445824*(wci 2 τ)+413600*φ+56791*i+224671*m+2007176*((a)/2) < 0:=by clear*-zB;omega
             have w2: -m<=(0:ℤ):=by clear*-mn zP dv ht;omega
             have w3: -i<=(0:ℤ):=by clear*-hn zP dv ht;omega
             have w6: -H<=(0:ℤ):=by clear*-mh zP dv ht;omega
             have w7: -y<=(0:ℤ):=by clear*-yl zP dv ht;omega
             have w25: -2*((a)/2)<=(0:ℤ):=by clear*-f5 zP dv ht;omega
             have w65:a-1<=(-1:ℤ):=by clear*-hh3 zP dv ht;omega
             have w69: -ρ+1<=(0:ℤ):=by clear*-hh7 zP dv ht;omega
             have w71: -φ+2<=(0:ℤ):=by clear*-hh9 zP dv ht;omega
             have w72: -2*a-5*ρ+2*τ+2<=(0:ℤ):=by clear*-hh10 zP dv ht;omega
             have w84: -(wci 2 τ)+τ<=(0:ℤ):=by clear*-zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
             exact δo 6 w2 zL w84 w72 w69 w3 w7 w71 w25 w65 w6
            ·have zL:1553212*a+6392000*ρ-4001624*τ+1443200*H+138872*y+1445824*(wci 2 τ)+413600*φ+56791*i+224671*m+2007176*((a)/2) < 0:=by clear*-zB;omega
             have w2: -m<=(0:ℤ):=by clear*-mn zP dv ht;omega
             have w3: -i<=(0:ℤ):=by clear*-hn zP dv ht;omega
             have w6: -H<=(0:ℤ):=by clear*-mh zP dv ht;omega
             have w7: -y<=(0:ℤ):=by clear*-yl zP dv ht;omega
             have w25: -2*((a)/2)<=(0:ℤ):=by clear*-f5 zP dv ht;omega
             have w42: -(wci 2 τ)<=(0:ℤ):=by clear*-f15 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
             have w43: -(wci 2 τ)+τ-2<=(0:ℤ):=by clear*-f16 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
             have w65:a-1<=(-1:ℤ):=by clear*-hh3 zP dv ht;omega
             have w71: -φ+2<=(0:ℤ):=by clear*-hh9 zP dv ht;omega
             have w72: -2*a-5*ρ+2*τ+2<=(0:ℤ):=by clear*-hh10 zP dv ht;omega
             exact δo 2 w2 w42 zL w43 w72 w3 w7 w71 w25 w65 w6
         ·obtain f20|f20:=f20
          ·exact δm 29 bad f9 f10 f19.1 hh0 f4.2 f13 f15 f20 f7 hh7
          ·obtain hh10|hh10:=lt_or_ge (t+4*τ-y) 7
           ·exact δt 29 bad f9 f10 f48 hh10 f6.1 f20 f5 f13 f15 f7 hh7
           ·obtain hh11|hh11:=lt_or_ge (2*a+5*ρ-2*τ) 2
            ·obtain hh12|hh12:=lt_or_ge φ 1
             ·exact δt 28 bad f9 f10 f48 f6.1 f20 f5 f7 f15 f13 hh12 hh7
             ·obtain hh13|hh13:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
              ·obtain hh14|hh14:=lt_or_ge τ 3
               ·exact δg 4 f19.1 f45 f7 hh7 hh13 hh14
               ·obtain hh15|hh15:=lt_or_ge (τ/2) 2
                ·exact δb 5 f11.2 hh14 hh15
                ·obtain f104|f104|f104:=f104
                 ·exact δb 6 f104 f11.1 hh15
                 ·obtain hh17|hh17:=lt_or_ge (τ/2) 3
                  ·exact δb 8 f104 f11.2 hh17
                  ·obtain hh18|hh18:=lt_or_ge ρ 3
                   ·exact δd 22 f11.1 f30 hh3 hh17 hh18
                   ·obtain f108|f108|f108:=f108
                    ·exact δs 28 bad f48 f6.1 f19.1 f9 f10 f5 f13 f16 f7 f108 hh18
                    ·obtain hh20|hh20:=lt_or_ge (τ/2) 5
                     ·exact δb 9 f108 f11.2 hh20
                     ·linarith only[bad,f10,f11,f13,f16,f19,f30,f48,f5,f6,f9,hh20,hh3]
                    ·have divided:τ % 4=0\/τ % 4=2:=by clear*-dv;omega
                     rcases divided with zP|zP
                     ·have zL:1553212*a+6392000*ρ-4001624*τ+1443200*H+138872*y+1445824*(wci 2 τ)+413600*φ+56791*i+224671*m+2007176*((a)/2) < 0:=by clear*-zB;omega
                      have w2: -m<=(0:ℤ):=by clear*-mn zP dv ht;omega
                      have w3: -i<=(0:ℤ):=by clear*-hn zP dv ht;omega
                      have w5: -2*t+a+H+y<=(0:ℤ):=by clear*-tt0 zP dv ht;omega
                      have w6: -H<=(0:ℤ):=by clear*-mh zP dv ht;omega
                      have w7: -y<=(0:ℤ):=by clear*-yl zP dv ht;omega
                      have w25: -2*((a)/2)<=(0:ℤ):=by clear*-f5 zP dv ht;omega
                      have w64: -8*a-20*ρ+8*τ+1<=(0:ℤ):=by clear*-f30 zP dv ht;omega
                      have w65:a-1<=(-1:ℤ):=by clear*-hh3 zP dv ht;omega
                      have w70: -2*φ-a-y-ρ+2*τ+t-2<=(0:ℤ):=by clear*-f48 zP dv ht;omega
                      have w80: -ρ+3<=(0:ℤ):=by clear*-hh18 zP dv ht;omega
                      have w81: -(wci 2 τ)+τ<=(0:ℤ):=by clear*-f108 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                      exact δx 12 w2 zL w3 w70 w5 w7 w81 w64 w25 w65 w80 w6
                     ·have w81: -(wci 2 τ)+τ<=(0:ℤ):=by clear*-f108 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                      have w92:(wci 2 τ)-τ<=(-2:ℤ):=by clear*-zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                      exact δb 0 w81 w92
                 ·have divided:τ % 4=0\/τ % 4=2:=by clear*-dv;omega
                  rcases divided with zP|zP
                  ·have zL:1553212*a+6392000*ρ-4001624*τ+1443200*H+138872*y+1445824*(wci 2 τ)+413600*φ+56791*i+224671*m+2007176*((a)/2) < 0:=by clear*-zB;omega
                   have w2: -m<=(0:ℤ):=by clear*-mn zP dv ht;omega
                   have w3: -i<=(0:ℤ):=by clear*-hn zP dv ht;omega
                   have w5: -2*t+a+H+y<=(0:ℤ):=by clear*-tt0 zP dv ht;omega
                   have w6: -H<=(0:ℤ):=by clear*-mh zP dv ht;omega
                   have w7: -y<=(0:ℤ):=by clear*-yl zP dv ht;omega
                   have w25: -2*((a)/2)<=(0:ℤ):=by clear*-f5 zP dv ht;omega
                   have w33: -τ+2*((τ)/2)<=(0:ℤ):=by clear*-f11 zP dv ht;omega
                   have w64: -8*a-20*ρ+8*τ+1<=(0:ℤ):=by clear*-f30 zP dv ht;omega
                   have w65:a-1<=(-1:ℤ):=by clear*-hh3 zP dv ht;omega
                   have w70: -2*φ-a-y-ρ+2*τ+t-2<=(0:ℤ):=by clear*-f48 zP dv ht;omega
                   have w77: -((τ)/2)+2<=(0:ℤ):=by clear*-hh15 zP dv ht;omega
                   have w78: -(wci 2 τ)+τ<=(0:ℤ):=by clear*-f104 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                   linarith only[w2,w3,w5,w6,w7,w25,w33,w64,w65,w70,w77,w78,zL]
                  ·have w78: -(wci 2 τ)+τ<=(0:ℤ):=by clear*-f104 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                   have w89:(wci 2 τ)-τ<=(-2:ℤ):=by clear*-zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                   exact δb 0 w78 w89
              ·exact δu 22 bad f9 f10 hh12 f5 f33.1 hh3 f13 f15 f20 hh13 hh7
            ·obtain hh12|hh12:=lt_or_ge (a+y+ρ-2*τ) (-2)
             ·obtain hh13|hh13:=lt_or_ge φ 1
              ·exact δi 22 f13 f6.1 f48 hh12 f19.1 f7 hh13
              ·have divided:τ % 4=0\/τ % 4=2:=by clear*-dv;omega
               rcases divided with zP|zP
               ·have zL:1553212*a+6392000*ρ-4001624*τ+1443200*H+138872*y+1445824*(wci 2 τ)+413600*φ+56791*i+224671*m+2007176*((a)/2) < 0:=by clear*-zB;omega
                have w2: -m<=(0:ℤ):=by clear*-mn zP dv ht;omega
                have w3: -i<=(0:ℤ):=by clear*-hn zP dv ht;omega
                have w6: -H<=(0:ℤ):=by clear*-mh zP dv ht;omega
                have w7: -y<=(0:ℤ):=by clear*-yl zP dv ht;omega
                have w25: -2*((a)/2)<=(0:ℤ):=by clear*-f5 zP dv ht;omega
                have w65:a-1<=(-1:ℤ):=by clear*-hh3 zP dv ht;omega
                have w73: -2*a-5*ρ+2*τ+2<=(0:ℤ):=by clear*-hh11 zP dv ht;omega
                have w74:a+y+ρ-2*τ+2<=(-1:ℤ):=by clear*-hh12 zP dv ht;omega
                have w75: -φ+1<=(0:ℤ):=by clear*-hh13 zP dv ht;omega
                have w87: -(wci 2 τ)+τ<=(0:ℤ):=by clear*-zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                exact δn 22 w2 w74 zL w73 w87 w3 w7 w75 w25 w65 w6
               ·have zL:1553212*a+6392000*ρ-4001624*τ+1443200*H+138872*y+1445824*(wci 2 τ)+413600*φ+56791*i+224671*m+2007176*((a)/2) < 0:=by clear*-zB;omega
                have w2: -m<=(0:ℤ):=by clear*-mn zP dv ht;omega
                have w3: -i<=(0:ℤ):=by clear*-hn zP dv ht;omega
                have w6: -H<=(0:ℤ):=by clear*-mh zP dv ht;omega
                have w7: -y<=(0:ℤ):=by clear*-yl zP dv ht;omega
                have w25: -2*((a)/2)<=(0:ℤ):=by clear*-f5 zP dv ht;omega
                have w43: -(wci 2 τ)+τ-2<=(0:ℤ):=by clear*-f16 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                have w65:a-1<=(-1:ℤ):=by clear*-hh3 zP dv ht;omega
                have w73: -2*a-5*ρ+2*τ+2<=(0:ℤ):=by clear*-hh11 zP dv ht;omega
                have w74:a+y+ρ-2*τ+2<=(-1:ℤ):=by clear*-hh12 zP dv ht;omega
                have w75: -φ+1<=(0:ℤ):=by clear*-hh13 zP dv ht;omega
                exact δn 26 w2 w74 zL w43 w73 w3 w7 w75 w25 w65 w6
             ·exact δn 1 bad f9 f10 hh0 f5 hh12 hh3 f13 f15 f20 hh7
      ·exact δf 17 f33.1 hh4 hh5
     ·obtain f20|f20:=f20
      ·exact δm 28 bad f9 f10 f19.1 f30 hh0 f5 hh3 f13 f15 f20
      ·exact δm 14 bad f30 hh4 f9 f10 hh0 f20 f5 f13 f15 hh3
    ·obtain hh4|hh4:=lt_or_ge t 1
     ·exact δe 1 f13 f6.1 f19.1 hh3 hh4
     ·obtain hh5|hh5:=lt_or_ge y 1
      ·obtain hh6|hh6:=lt_or_ge τ 1
       ·obtain f31|f31|f31:=f31
        ·exact δs 23 bad f22 f31 f6.2 f9 f10 hh0 hh5 f4.2 f15 hh4 hh6
        ·obtain hh8|hh8:=lt_or_ge (a/2) 1
         ·linarith only[bad,f10,f15,f3,f30,f4,f6,f9,hh0,hh4,hh5,hh6,hh8]
         ·obtain hh9|hh9:=lt_or_ge (ρ/2) 0
          ·obtain hh10|hh10:=lt_or_ge t 2
           ·exact δi 1 f12.2 f30 f6.1 f13 f19.1 f8 hh10 hh9
           ·exact δt 27 bad f9 f10 f22 f6.2 hh0 f4.2 hh10 f13 f15 hh5 hh6
          ·linarith only[bad,f10,f12,f13,f15,f19,f3,f4,f9,hh0,hh6,hh8,hh9]
        ·exact δu 9 bad f9 f10 f31 f6.2 f13 hh0 f4.2 f15 hh4 hh5 f8
       ·obtain hh7|hh7:=lt_or_ge (τ/2) 1
        ·exact δb 4 f11.2 hh6 hh7
        ·obtain f48|f48|f48|f48|f48|f48|f48|f48|f48:=f48
         ·exact δa 1 f48 hh6
         ·exact δa 4 f48 hh4
         ·exact δd 21 f11.1 f30 f48 hh3 hh7
         ·exact δf 27 f11.1 f30 f48 f19.1 hh3 hh7
         ·exact δd 18 f11.1 f48 hh4 hh5 hh7
         ·exact δh 16 f11.1 f30 f48 hh3 hh4 hh7
         ·obtain f31|f31|f31:=f31
          ·exact δt 7 bad f31 f48 f9 f10 f13 hh0 hh5 f4.2 f11.1 f15 hh7
          ·exact δt 17 bad f31 f48 f9 f10 hh0 f4.2 hh5 f13 f15 f11.1 hh7
          ·exact δt 12 bad f31 f48 f9 f10 hh0 f4.2 f13 f15 hh5 f11.1 hh7
         ·obtain hh9|hh9:=lt_or_ge (a/2) 1
          ·obtain hh10|hh10:=lt_or_ge ρ 1
           ·exact δh 17 f11.1 f30 f3.1 f4.2 hh10 hh7 hh9
           ·obtain f104|f104|f104:=f104
            ·exact δt 25 bad f9 f10 f48 f4.2 f6.2 hh3 f16 f104 hh5 hh4 hh10
            ·linarith only[bad,f10,f104,f16,f3,f30,f4,f48,f6,f9,hh4,hh5,hh9]
            ·have divided:τ % 4=0\/τ % 4=2:=by clear*-dv;omega
             rcases divided with zP|zP
             ·have zL:1553212*a+6392000*ρ-4001624*τ+1443200*H+138872*y+1445824*(wci 2 τ)+413600*φ+56791*i+224671*m+2007176*((a)/2) < 0:=by clear*-zB;omega
              have w2: -m<=(0:ℤ):=by clear*-mn zP dv ht;omega
              have w3: -i<=(0:ℤ):=by clear*-hn zP dv ht;omega
              have w24:a-2*((a)/2)-1<=(0:ℤ):=by clear*-f4 zP dv ht;omega
              have w60: -a-H-y+2*t<=(0:ℤ):=by clear*-f111 zP dv ht;omega
              have w63: -7*a-20*ρ+8*τ-3*y<=(0:ℤ):=by clear*-f22 zP dv ht;omega
              have w66: -t+1<=(0:ℤ):=by clear*-hh4 zP dv ht;omega
              have w67:y-1<=(-1:ℤ):=by clear*-hh5 zP dv ht;omega
              have w70: -φ-a-y-ρ+2*τ-1<=(0:ℤ):=by clear*-f48 zP dv ht;omega
              have w71:((a)/2)-1<=(-1:ℤ):=by clear*-hh9 zP dv ht;omega
              have w72: -ρ+1<=(0:ℤ):=by clear*-hh10 zP dv ht;omega
              have w73: -(wci 2 τ)+τ<=(0:ℤ):=by clear*-f104 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
              exact δx 10 w2 zL w3 w70 w73 w63 w60 w24 w71 w72 w66 w67
             ·have w73: -(wci 2 τ)+τ<=(0:ℤ):=by clear*-f104 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
              have w84:(wci 2 τ)-τ<=(-2:ℤ):=by clear*-zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
              exact δb 0 w73 w84
          ·obtain hh10|hh10:=lt_or_ge ρ 1
           ·obtain f31|f31|f31:=f31
            ·exact δu 6 bad f9 f10 f31 f48 f16 f3.2 f4.2 f15 f19.1 hh10 hh9
            ·exact δu 14 bad f9 f10 f31 hh0 f4.2 hh10 hh5 f15 f11.1 f13 hh7
            ·exact δu 11 bad f9 f10 f31 hh0 f4.2 f13 f15 hh10 hh5 f11.1 hh7
           ·obtain f31|f31|f31:=f31
            ·exact δt 23 bad f9 f10 f48 f16 f31 f3.2 f4.1 f13 f19.1 hh10 hh9
            ·exact δt 19 bad f9 f48 f16 f31 f10 hh5 f3.2 f4.1 f13 hh9 hh10
            ·exact δs 19 bad f48 f16 f31 f9 f10 hh5 f3.2 f4.1 f13 hh9 hh10
         ·obtain hh9|hh9:=lt_or_ge (a/2) 1
          ·obtain hh10|hh10:=lt_or_ge ρ 1
           ·exact δh 17 f11.1 f30 f3.1 f4.2 hh10 hh7 hh9
           ·obtain hh11|hh11:=lt_or_ge (2*a+5*ρ-2*τ) 2
            ·obtain hh12|hh12:=lt_or_ge (τ/2) 2
             ·linarith only[bad,f10,f11,f15,f4,f6,f9,hh0,hh10,hh12,hh3,hh4,hh5]
             ·obtain f104|f104|f104:=f104
              ·exact δb 6 f104 f11.1 hh12
              ·obtain hh14|hh14:=lt_or_ge (τ/2) 3
               ·exact δb 8 f104 f11.2 hh14
               ·obtain hh15|hh15:=lt_or_ge (ρ/2) 1
                ·exact δi 17 f11.1 f30 f3.1 f4.2 f12.2 hh14 hh9 hh15
                ·obtain hh16|hh16:=lt_or_ge ((a+y+ρ-2*τ)/2) (-4)
                 ·obtain f45|f45|f45|f45|f45|f45|f45|f45:=f45
                  ·exact δa 1 f45 hh6
                  ·exact δa 4 f45 hh4
                  ·exact δg 8 f19.1 f30 f45 f33.2 hh3 hh16
                  ·exact δg 6 f19.1 f30 f33.2 f45 hh16 hh3
                  ·exact δh 24 f19.1 f30 f33.2 f45 hh3 hh4 hh16
                  ·exact δh 23 f19.1 f30 f33.2 f45 hh3 hh4 hh16
                  ·exact δf 1 f33.2 f45 hh16
                  ·obtain hh18|hh18:=lt_or_ge φ 5
                   ·exact δi 5 f45 f48 hh4 hh16 hh18
                   ·obtain hh19|hh19:=lt_or_ge (t+4*τ-y) 28
                    ·exact δh 25 f19.1 f30 f45 hh19 hh3 hh4 hh16
                    ·obtain hh20|hh20:=lt_or_ge (τ/2) 4
                     ·exact δh 8 f11.2 f30 f45 hh3 f19.1 hh16 hh20
                     ·linarith only[bad,f10,f11,f16,f3,f30,f4,f48,f6,f9,hh20,hh4,hh5,hh9]
                 ·linarith only[bad,f10,f11,f16,f3,f33,f4,f6,f9,hh0,hh14,hh16,hh4,hh5,hh9]
              ·have divided:τ % 4=0\/τ % 4=2:=by clear*-dv;omega
               rcases divided with zP|zP
               ·have zL:1553212*a+6392000*ρ-4001624*τ+1443200*H+138872*y+1445824*(wci 2 τ)+413600*φ+56791*i+224671*m+2007176*((a)/2) < 0:=by clear*-zB;omega
                have w2: -m<=(0:ℤ):=by clear*-mn zP dv ht;omega
                have w3: -i<=(0:ℤ):=by clear*-hn zP dv ht;omega
                have w4:2*t-a-H-y<=(0:ℤ):=by clear*-tt0 zP dv ht;omega
                have w24:a-2*((a)/2)-1<=(0:ℤ):=by clear*-f4 zP dv ht;omega
                have w33: -τ+2*((τ)/2)<=(0:ℤ):=by clear*-f11 zP dv ht;omega
                have w63: -7*a-20*ρ+8*τ-3*y<=(0:ℤ):=by clear*-f22 zP dv ht;omega
                have w66: -t+1<=(0:ℤ):=by clear*-hh4 zP dv ht;omega
                have w67:y-1<=(-1:ℤ):=by clear*-hh5 zP dv ht;omega
                have w70: -2*φ-a-y-ρ+2*τ+t-2<=(0:ℤ):=by clear*-f48 zP dv ht;omega
                have w71:((a)/2)-1<=(-1:ℤ):=by clear*-hh9 zP dv ht;omega
                have w74: -((τ)/2)+2<=(0:ℤ):=by clear*-hh12 zP dv ht;omega
                have w75: -(wci 2 τ)+τ<=(0:ℤ):=by clear*-f104 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                linarith only[w2,w3,w4,w24,w33,w63,w66,w67,w70,w71,w74,w75,zL]
               ·have w75: -(wci 2 τ)+τ<=(0:ℤ):=by clear*-f104 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                have w86:(wci 2 τ)-τ<=(-2:ℤ):=by clear*-zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                exact δb 0 w75 w86
            ·linarith only[bad,f10,f16,f3,f4,f48,f6,f9,hh10,hh11,hh4,hh5,hh9]
          ·obtain hh10|hh10:=lt_or_ge ρ 1
           ·obtain f31|f31|f31:=f31
            ·linarith only[bad,f10,f15,f16,f19,f3,f31,f4,f48,f6,f9,hh10,hh9]
            ·exact δu 14 bad f9 f10 f31 hh0 f4.2 hh10 hh5 f15 f11.1 f13 hh7
            ·exact δu 11 bad f9 f10 f31 hh0 f4.2 f13 f15 hh10 hh5 f11.1 hh7
           ·obtain f31|f31|f31:=f31
            ·linarith only[bad,f10,f13,f16,f19,f3,f31,f4,f48,f9,hh10,hh4,hh9]
            ·linarith only[bad,f10,f13,f16,f3,f31,f4,f48,f9,hh10,hh4,hh5,hh9]
            ·linarith only[bad,f10,f13,f16,f3,f31,f4,f48,f9,hh10,hh4,hh5,hh9]
      ·obtain hh6|hh6:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
       ·obtain f20|f20:=f20
        ·exact δf 7 f20 f30 f33.2 hh3 hh5 hh6
        ·exact δa 1 f20 hh5
       ·obtain hh7|hh7:=lt_or_ge a 2
        ·exact δu 20 bad f9 f10 hh0 f4.2 f13 f15 f33.1 hh7 f19.2 f8 hh6
        ·obtain hh8|hh8:=lt_or_ge (a/2) 1
         ·exact δc 8 f3.1 f4.2 hh7 hh8
         ·obtain f20|f20:=f20
          ·obtain hh10|hh10:=lt_or_ge (a+y+ρ-2*τ) 3
           ·exact δt 3 bad f30 f3.2 hh10 f9 f10 hh0 f13 f15 hh5 hh8 f20
           ·obtain hh11|hh11:=lt_or_ge (ρ/2) 0
            ·obtain hh12|hh12:=lt_or_ge (2*a+5*ρ-2*τ) 1
             ·exact δc 16 f30 hh12
             ·exact δn 2 bad hh12 f9 f10 hh5 hh0 f4.2 f13 f15 f20
            ·linarith only[bad,f10,f12,f13,f15,f20,f3,f9,hh0,hh11,hh5,hh7,hh8]
          ·exact δa 1 f20 hh5
   ·obtain hh3|hh3:=lt_or_ge (τ/2) 1
    ·exact δb 2 f11.2 f30 hh3
    ·obtain f48|f48|f48|f48|f48|f48|f48|f48|f48:=f48
     ·exact δa 5 f30 f48
     ·exact δe 0 f13 f6.1 f19.1 f7 f48
     ·exact δd 15 f11.1 f14 f48 f7 hh3
     ·exact δf 24 f11.1 f14 f48 f19.1 f7 hh3
     ·exact δh 19 f11.1 f13 f6.1 f48 f19.2 f7 hh3
     ·exact δi 14 f11.1 f14 f48 f6.1 f13 f19.1 f7 hh3
     ·obtain f20|f20:=f20
      ·exact δa 0 f20 f30
      ·obtain f31|f31|f31:=f31
       ·exact δt 6 bad f31 f48 f9 f10 f13 f20 hh0 f4.2 f11.1 f15 hh3
       ·exact δt 16 bad f31 f48 f9 f10 hh0 f20 f4.2 f13 f15 f11.1 hh3
       ·exact δt 11 bad f31 f48 f9 f10 hh0 f4.2 f13 f15 f20 f11.1 hh3
     ·obtain hh5|hh5:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
      ·obtain f45|f45|f45|f45|f45|f45|f45|f45:=f45
       ·exact δa 5 f30 f45
       ·exact δe 0 f13 f6.1 f19.1 f7 f45
       ·exact δd 15 f11.1 f14 f45 f7 hh3
       ·exact δf 24 f11.1 f14 f45 f19.1 f7 hh3
       ·exact δh 19 f11.1 f13 f6.1 f45 f19.2 f7 hh3
       ·exact δi 14 f11.1 f14 f45 f6.1 f13 f19.1 f7 hh3
       ·exact δf 2 f33.2 f45 hh5
       ·obtain hh7|hh7:=lt_or_ge τ 3
        ·exact δf 10 f14 f45 f7 f19.1 hh5 hh7
        ·obtain hh8|hh8:=lt_or_ge (τ/2) 2
         ·exact δb 5 f11.2 hh7 hh8
         ·obtain f104|f104|f104:=f104
          ·exact δb 6 f104 f11.1 hh8
          ·obtain f20|f20:=f20
           ·exact δa 0 f20 f30
           ·obtain f31|f31|f31:=f31
            ·obtain hh12|hh12:=lt_or_ge (τ/2) 3
             ·exact δb 8 f104 f11.2 hh12
             ·exact δt 5 bad f31 f48 f5 f9 hh0 f10 f13 f16 f11.1 f19.1 hh12
            ·exact δm 22 bad f9 f10 f31 f5 hh0 f20 f4.2 f16 f13 f104
            ·exact δm 15 bad f31 f5 f4.2 f9 f10 hh0 f13 f16 f20 f104
          ·exact δs 18 bad f48 f22 f7 f9 f10 f104 f11.1 f4.2 f13 f19.2 hh8
      ·obtain f20|f20:=f20
       ·exact δa 0 f20 f30
       ·obtain hh7|hh7:=lt_or_ge t 1
        ·linarith only[bad,f10,f11,f13,f15,f20,f33,f5,f6,f9,hh0,hh3,hh5,hh7]
        ·obtain f31|f31|f31:=f31
         ·obtain hh9|hh9:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
          ·obtain hh10|hh10:=lt_or_ge a 2
           ·linarith only[bad,f10,f11,f15,f20,f33,f5,f6,f9,hh0,hh10,hh3,hh5,hh7]
           ·obtain f45|f45|f45|f45|f45|f45|f45|f45:=f45
            ·exact δa 5 f30 f45
            ·exact δa 4 f45 hh7
            ·exact δd 16 f11.1 f14 f45 hh10 hh3
            ·exact δf 25 f11.1 f14 f45 f19.1 hh10 hh3
            ·exact δd 19 f11.1 f45 f20 hh7 hh3
            ·exact δh 14 f11.1 f14 f45 hh10 hh7 hh3
            ·exact δf 3 f33.2 f45 hh9
            ·obtain hh12|hh12:=lt_or_ge (a/2) 1
             ·exact δc 8 f3.1 f4.2 hh10 hh12
             ·linarith only[bad,f10,f13,f16,f19,f3,f31,f45,f48,f9,hh10,hh12,hh9]
          ·exact δt 10 bad f31 f33.1 f9 f10 f13 f20 hh0 f4.2 f15 f30 hh9
         ·exact δs 20 bad f48 f31 f6.2 f9 hh7 f10 f4.2 f15 f20 f13 f30
         ·exact δu 8 bad f9 f10 f31 f6.2 f13 hh0 f4.2 f15 hh7 f20 f30
     ·obtain hh5|hh5:=lt_or_ge φ 1
      ·obtain f20|f20:=f20
       ·exact δa 0 f20 f30
       ·obtain f31|f31|f31:=f31
        ·linarith only[bad,f10,f11,f13,f15,f20,f31,f4,f48,f6,f9,hh3,hh5]
        ·linarith only[bad,f10,f11,f13,f15,f20,f31,f4,f48,f6,f9,hh3,hh5]
        ·linarith only[bad,f10,f11,f13,f15,f20,f31,f4,f48,f6,f9,hh3,hh5]
      ·obtain hh6|hh6:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
       ·obtain f45|f45|f45|f45|f45|f45|f45|f45:=f45
        ·exact δa 5 f30 f45
        ·exact δe 0 f13 f6.1 f19.1 f7 f45
        ·exact δd 15 f11.1 f14 f45 f7 hh3
        ·exact δf 24 f11.1 f14 f45 f19.1 f7 hh3
        ·exact δh 19 f11.1 f13 f6.1 f45 f19.2 f7 hh3
        ·exact δi 14 f11.1 f14 f45 f6.1 f13 f19.1 f7 hh3
        ·exact δf 2 f33.2 f45 hh6
        ·obtain hh8|hh8:=lt_or_ge τ 3
         ·exact δf 10 f14 f45 f7 f19.1 hh6 hh8
         ·obtain hh9|hh9:=lt_or_ge (τ/2) 2
          ·exact δb 5 f11.2 hh8 hh9
          ·obtain f104|f104|f104:=f104
           ·exact δb 6 f104 f11.1 hh9
           ·obtain hh11|hh11:=lt_or_ge (τ/2) 3
            ·exact δb 8 f104 f11.2 hh11
            ·obtain hh12|hh12:=lt_or_ge ρ 3
             ·obtain f20|f20:=f20
              ·exact δa 0 f20 f30
              ·obtain f31|f31|f31:=f31
               ·obtain hh15|hh15:=lt_or_ge (ρ/2) 1
                ·linarith only[bad,f10,f11,f12,f16,f19,f22,f31,f4,f48,f6,f9,hh11,hh15]
                ·obtain hh16|hh16:=lt_or_ge ((a+y+ρ-2*τ)/2) (-4)
                 ·linarith only[bad,f10,f16,f19,f22,f31,f4,f45,f48,f6,f9,hh12,hh16]
                 ·linarith only[bad,f10,f11,f12,f13,f16,f20,f33,f4,f48,f6,f9,hh11,hh15,hh16]
               ·exact δu 15 bad f9 f10 f31 hh5 f20 f4.2 hh12 f16 f13 f11.1 hh11
               ·exact δu 12 bad f9 f10 f31 hh5 f4.2 f13 f16 f20 hh12 f11.1 hh11
             ·obtain f20|f20:=f20
              ·exact δa 0 f20 f30
              ·obtain f108|f108|f108:=f108
               ·exact δs 28 bad f48 f6.1 f19.1 f9 f10 f5 f13 f16 f7 f108 hh12
               ·obtain hh15|hh15:=lt_or_ge (τ/2) 5
                ·exact δb 9 f108 f11.2 hh15
                ·obtain f31|f31|f31:=f31
                 ·linarith only[bad,f10,f11,f13,f16,f19,f22,f31,f48,f5,f6,f9,hh15]
                 ·linarith only[bad,f10,f11,f13,f16,f20,f31,f48,f5,f6,f9,hh12,hh15]
                 ·linarith only[bad,f10,f11,f13,f16,f20,f31,f48,f5,f6,f9,hh12,hh15]
               ·exact δt 21 bad f9 f48 f6.1 f10 f108 f22 f5 f4.2 f20 hh12 f13
           ·obtain f20|f20:=f20
            ·exact δa 0 f20 f30
            ·linarith only[bad,f10,f104,f11,f13,f20,f22,f4,f48,f5,f6,f9,hh9]
       ·obtain f20|f20:=f20
        ·exact δa 0 f20 f30
        ·obtain hh8|hh8:=lt_or_ge t 1
         ·linarith only[bad,f10,f11,f13,f15,f20,f33,f4,f6,f9,hh3,hh5,hh6,hh8]
         ·obtain f31|f31|f31:=f31
          ·obtain hh10|hh10:=lt_or_ge a 2
           ·linarith only[bad,f10,f11,f15,f20,f33,f5,f6,f9,hh10,hh3,hh5,hh6,hh8]
           ·obtain hh11|hh11:=lt_or_ge (a/2) 1
            ·exact δc 8 f3.1 f4.2 hh10 hh11
            ·have divided:τ % 4=0\/τ % 4=2:=by clear*-dv;omega
             rcases divided with zP|zP
             ·have zL:1553212*a+6392000*ρ-4001624*τ+1443200*H+138872*y+1445824*(wci 2 τ)+413600*φ+56791*i+224671*m+2007176*((a)/2) < 0:=by clear*-zB;omega
              have w2: -m<=(0:ℤ):=by clear*-mn zP dv ht;omega
              have w3: -i<=(0:ℤ):=by clear*-hn zP dv ht;omega
              have w6: -H<=(0:ℤ):=by clear*-mh zP dv ht;omega
              have w7: -y<=(0:ℤ):=by clear*-yl zP dv ht;omega
              have w33: -τ+2*((τ)/2)<=(0:ℤ):=by clear*-f11 zP dv ht;omega
              have w65: -((τ)/2)+1<=(0:ℤ):=by clear*-hh3 zP dv ht;omega
              have w67: -φ+1<=(0:ℤ):=by clear*-hh5 zP dv ht;omega
              have w71: -4*a-20*ρ+8*τ-4*H+4*y<=(0:ℤ):=by clear*-f31 zP dv ht;omega
              have w72: -a+2<=(0:ℤ):=by clear*-hh10 zP dv ht;omega
              have w73: -((a)/2)+1<=(0:ℤ):=by clear*-hh11 zP dv ht;omega
              have w85: -(wci 2 τ)+τ<=(0:ℤ):=by clear*-zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
              exact δx 6 w2 w33 zL w71 w85 w65 w3 w6 w67 w72 w7 w73
             ·have zL:1553212*a+6392000*ρ-4001624*τ+1443200*H+138872*y+1445824*(wci 2 τ)+413600*φ+56791*i+224671*m+2007176*((a)/2) < 0:=by clear*-zB;omega
              have w2: -m<=(0:ℤ):=by clear*-mn zP dv ht;omega
              have w3: -i<=(0:ℤ):=by clear*-hn zP dv ht;omega
              have w6: -H<=(0:ℤ):=by clear*-mh zP dv ht;omega
              have w7: -y<=(0:ℤ):=by clear*-yl zP dv ht;omega
              have w42: -(wci 2 τ)<=(0:ℤ):=by clear*-f15 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
              have w43: -(wci 2 τ)+τ-2<=(0:ℤ):=by clear*-f16 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
              have w67: -φ+1<=(0:ℤ):=by clear*-hh5 zP dv ht;omega
              have w71: -4*a-20*ρ+8*τ-4*H+4*y<=(0:ℤ):=by clear*-f31 zP dv ht;omega
              have w72: -a+2<=(0:ℤ):=by clear*-hh10 zP dv ht;omega
              have w73: -((a)/2)+1<=(0:ℤ):=by clear*-hh11 zP dv ht;omega
              exact δo 0 w2 w42 zL w71 w43 w3 w6 w67 w72 w7 w73
          ·exact δu 13 bad f9 f10 f31 f6.2 hh5 f4.2 hh8 f13 f15 f20 f30
          ·exact δu 10 bad f9 f10 f31 f6.2 f13 hh5 f4.2 f15 hh8 f20 f30
   ·obtain hh3|hh3:=lt_or_ge (t+4*τ-y) 1
    ·obtain f20|f20:=f20
     ·exact δm 25 bad f9 f10 f19.1 f14 hh0 f5 f30 f13 f15 f20
     ·exact δt 2 bad f14 hh3 f6.1 f20 f9 f10 hh0 f5 f30 f13 f15
    ·obtain hh4|hh4:=lt_or_ge (a+y+ρ-2*τ) 0
     ·obtain hh5|hh5:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
      ·obtain f45|f45|f45|f45|f45|f45|f45|f45:=f45
       ·exact δm 25 bad f9 f10 f19.1 f14 hh0 f5 f30 f13 f15 f45
       ·exact δe 0 f13 f6.1 f19.1 f7 f45
       ·exact δf 12 f14 f45 f33.2 f7 f19.1 hh5
       ·exact δf 8 f14 f33.2 f45 f7 hh5 f19.1
       ·exact δc 12 f45 hh3
       ·exact δi 18 f13 f14 f6.1 f45 f33.2 f19.1 f7 hh5
       ·exact δd 7 f45 hh4
       ·obtain hh7|hh7:=lt_or_ge ρ 1
        ·exact δm 26 bad f9 f10 f19.1 f14 hh0 f5 f13 f15 f30 hh7
        ·obtain f48|f48|f48|f48|f48|f48|f48|f48|f48:=f48
         ·exact δm 29 bad f9 f10 f19.1 hh0 f4.2 f13 f15 f48 f7 hh7
         ·exact δe 0 f13 f6.1 f19.1 f7 f48
         ·exact δm 16 bad f9 f19.1 f10 f48 hh0 f5 f13 f15 f7 hh7
         ·exact δc 20 f19.1 f48 f7 hh7
         ·exact δc 12 f48 hh3
         ·exact δu 21 bad f9 f10 hh0 f5 f48 f6.1 f15 f19.1 f13 f7 hh7
         ·exact δd 7 f48 hh4
         ·obtain hh9|hh9:=lt_or_ge φ 2
          ·obtain f20|f20:=f20
           ·exact δm 29 bad f9 f10 f19.1 hh0 f4.2 f13 f15 f20 f7 hh7
           ·exact δm 23 bad f9 f10 f5 f48 f30 f13 f15 f20 hh9 hh7
          ·obtain hh10|hh10:=lt_or_ge (2*a+5*ρ-2*τ) 2
           ·obtain hh11|hh11:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
            ·obtain hh12|hh12:=lt_or_ge τ 3
             ·exact δg 4 f19.1 f45 f7 hh7 hh11 hh12
             ·obtain hh13|hh13:=lt_or_ge (τ/2) 2
              ·exact δb 5 f11.2 hh12 hh13
              ·obtain f104|f104|f104:=f104
               ·exact δb 6 f104 f11.1 hh13
               ·obtain f20|f20:=f20
                ·exact δa 2 f20 hh12
                ·exact δm 18 bad f9 f10 f48 f14 f20 f16 f104 f5 f13 f30
               ·have divided:τ % 4=0\/τ % 4=2:=by clear*-dv;omega
                rcases divided with zP|zP
                ·have zL:1553212*a+6392000*ρ-4001624*τ+1443200*H+138872*y+1445824*(wci 2 τ)+413600*φ+56791*i+224671*m+2007176*((a)/2) < 0:=by clear*-zB;omega
                 have w2: -m<=(0:ℤ):=by clear*-mn zP dv ht;omega
                 have w3: -i<=(0:ℤ):=by clear*-hn zP dv ht;omega
                 have w6: -H<=(0:ℤ):=by clear*-mh zP dv ht;omega
                 have w8:y-1<=(0:ℤ):=by clear*-yh zP dv ht;omega
                 have w9: -8*a-20*ρ+8*τ<=(0:ℤ):=by clear*-d zP dv ht;omega
                 have w25: -2*((a)/2)<=(0:ℤ):=by clear*-f5 zP dv ht;omega
                 have w33: -τ+2*((τ)/2)<=(0:ℤ):=by clear*-f11 zP dv ht;omega
                 have w64:a<=(0:ℤ):=by clear*-f30 zP dv ht;omega
                 have w70: -φ-a-y-ρ+2*τ-1<=(0:ℤ):=by clear*-f48 zP dv ht;omega
                 have w75: -((τ)/2)+2<=(0:ℤ):=by clear*-hh13 zP dv ht;omega
                 have w76: -(wci 2 τ)+τ<=(0:ℤ):=by clear*-f104 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                 exact δx 13 w2 zL w3 w70 w8 w9 w25 w76 w33 w6 w64 w75
                ·have w76: -(wci 2 τ)+τ<=(0:ℤ):=by clear*-f104 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                 have w87:(wci 2 τ)-τ<=(-2:ℤ):=by clear*-zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                 exact δb 0 w76 w87
            ·obtain f20|f20:=f20
             ·exact δn 0 bad f9 f10 f19.1 hh9 f4.2 f13 f15 f20 f7 hh7
             ·exact δu 17 bad f9 f10 f5 f33.1 f30 hh9 f13 f15 f20 hh11 hh7
           ·have divided:τ % 4=0\/τ % 4=2:=by clear*-dv;omega
            rcases divided with zP|zP
            ·have zL:1553212*a+6392000*ρ-4001624*τ+1443200*H+138872*y+1445824*(wci 2 τ)+413600*φ+56791*i+224671*m+2007176*((a)/2) < 0:=by clear*-zB;omega
             have w2: -m<=(0:ℤ):=by clear*-mn zP dv ht;omega
             have w3: -i<=(0:ℤ):=by clear*-hn zP dv ht;omega
             have w6: -H<=(0:ℤ):=by clear*-mh zP dv ht;omega
             have w7: -y<=(0:ℤ):=by clear*-yl zP dv ht;omega
             have w25: -2*((a)/2)<=(0:ℤ):=by clear*-f5 zP dv ht;omega
             have w64:a<=(0:ℤ):=by clear*-f30 zP dv ht;omega
             have w69: -ρ+1<=(0:ℤ):=by clear*-hh7 zP dv ht;omega
             have w71: -φ+2<=(0:ℤ):=by clear*-hh9 zP dv ht;omega
             have w72: -2*a-5*ρ+2*τ+2<=(0:ℤ):=by clear*-hh10 zP dv ht;omega
             have w84: -(wci 2 τ)+τ<=(0:ℤ):=by clear*-zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
             exact δo 7 w2 zL w84 w72 w69 w3 w7 w71 w25 w64 w6
            ·have zL:1553212*a+6392000*ρ-4001624*τ+1443200*H+138872*y+1445824*(wci 2 τ)+413600*φ+56791*i+224671*m+2007176*((a)/2) < 0:=by clear*-zB;omega
             have w2: -m<=(0:ℤ):=by clear*-mn zP dv ht;omega
             have w3: -i<=(0:ℤ):=by clear*-hn zP dv ht;omega
             have w6: -H<=(0:ℤ):=by clear*-mh zP dv ht;omega
             have w7: -y<=(0:ℤ):=by clear*-yl zP dv ht;omega
             have w25: -2*((a)/2)<=(0:ℤ):=by clear*-f5 zP dv ht;omega
             have w42: -(wci 2 τ)<=(0:ℤ):=by clear*-f15 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
             have w43: -(wci 2 τ)+τ-2<=(0:ℤ):=by clear*-f16 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
             have w64:a<=(0:ℤ):=by clear*-f30 zP dv ht;omega
             have w71: -φ+2<=(0:ℤ):=by clear*-hh9 zP dv ht;omega
             have w72: -2*a-5*ρ+2*τ+2<=(0:ℤ):=by clear*-hh10 zP dv ht;omega
             exact δo 3 w2 w42 zL w43 w72 w3 w7 w71 w25 w64 w6
         ·obtain f20|f20:=f20
          ·exact δm 29 bad f9 f10 f19.1 hh0 f4.2 f13 f15 f20 f7 hh7
          ·obtain hh10|hh10:=lt_or_ge (t+4*τ-y) 7
           ·exact δu 23 bad f9 f10 hh10 f6.1 f20 hh0 f5 f13 f15 f7 hh7
           ·obtain hh11|hh11:=lt_or_ge (2*a+5*ρ-2*τ) 2
            ·obtain hh12|hh12:=lt_or_ge φ 1
             ·exact δu 19 bad f9 f10 f5 f15 f48 hh10 f6.1 f20 f13 f30 hh12
             ·obtain hh13|hh13:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
              ·obtain hh14|hh14:=lt_or_ge τ 3
               ·exact δg 4 f19.1 f45 f7 hh7 hh13 hh14
               ·obtain hh15|hh15:=lt_or_ge (τ/2) 2
                ·exact δb 5 f11.2 hh14 hh15
                ·obtain f104|f104|f104:=f104
                 ·exact δb 6 f104 f11.1 hh15
                 ·obtain hh17|hh17:=lt_or_ge (τ/2) 3
                  ·exact δb 8 f104 f11.2 hh17
                  ·obtain hh18|hh18:=lt_or_ge ρ 3
                   ·exact δd 14 f11.1 f14 f30 hh17 hh18
                   ·obtain f108|f108|f108:=f108
                    ·exact δs 28 bad f48 f6.1 f19.1 f9 f10 f5 f13 f16 f7 f108 hh18
                    ·obtain hh20|hh20:=lt_or_ge (τ/2) 5
                     ·exact δb 9 f108 f11.2 hh20
                     ·linarith only[bad,f10,f11,f13,f14,f16,f19,f30,f48,f5,f6,f9,hh20]
                    ·have divided:τ % 4=0\/τ % 4=2:=by clear*-dv;omega
                     rcases divided with zP|zP
                     ·have zL:1553212*a+6392000*ρ-4001624*τ+1443200*H+138872*y+1445824*(wci 2 τ)+413600*φ+56791*i+224671*m+2007176*((a)/2) < 0:=by clear*-zB;omega
                      have w2: -m<=(0:ℤ):=by clear*-mn zP dv ht;omega
                      have w3: -i<=(0:ℤ):=by clear*-hn zP dv ht;omega
                      have w5: -2*t+a+H+y<=(0:ℤ):=by clear*-tt0 zP dv ht;omega
                      have w6: -H<=(0:ℤ):=by clear*-mh zP dv ht;omega
                      have w7: -y<=(0:ℤ):=by clear*-yl zP dv ht;omega
                      have w9: -8*a-20*ρ+8*τ<=(0:ℤ):=by clear*-d zP dv ht;omega
                      have w25: -2*((a)/2)<=(0:ℤ):=by clear*-f5 zP dv ht;omega
                      have w64:a<=(0:ℤ):=by clear*-f30 zP dv ht;omega
                      have w70: -2*φ-a-y-ρ+2*τ+t-2<=(0:ℤ):=by clear*-f48 zP dv ht;omega
                      have w80: -ρ+3<=(0:ℤ):=by clear*-hh18 zP dv ht;omega
                      have w81: -(wci 2 τ)+τ<=(0:ℤ):=by clear*-f108 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                      exact δx 11 w2 zL w3 w70 w5 w7 w81 w9 w25 w64 w80 w6
                     ·have w81: -(wci 2 τ)+τ<=(0:ℤ):=by clear*-f108 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                      have w92:(wci 2 τ)-τ<=(-2:ℤ):=by clear*-zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                      exact δb 0 w81 w92
                 ·have divided:τ % 4=0\/τ % 4=2:=by clear*-dv;omega
                  rcases divided with zP|zP
                  ·have zL:1553212*a+6392000*ρ-4001624*τ+1443200*H+138872*y+1445824*(wci 2 τ)+413600*φ+56791*i+224671*m+2007176*((a)/2) < 0:=by clear*-zB;omega
                   have w2: -m<=(0:ℤ):=by clear*-mn zP dv ht;omega
                   have w3: -i<=(0:ℤ):=by clear*-hn zP dv ht;omega
                   have w5: -2*t+a+H+y<=(0:ℤ):=by clear*-tt0 zP dv ht;omega
                   have w6: -H<=(0:ℤ):=by clear*-mh zP dv ht;omega
                   have w7: -y<=(0:ℤ):=by clear*-yl zP dv ht;omega
                   have w9: -8*a-20*ρ+8*τ<=(0:ℤ):=by clear*-d zP dv ht;omega
                   have w25: -2*((a)/2)<=(0:ℤ):=by clear*-f5 zP dv ht;omega
                   have w33: -τ+2*((τ)/2)<=(0:ℤ):=by clear*-f11 zP dv ht;omega
                   have w64:a<=(0:ℤ):=by clear*-f30 zP dv ht;omega
                   have w70: -2*φ-a-y-ρ+2*τ+t-2<=(0:ℤ):=by clear*-f48 zP dv ht;omega
                   have w77: -((τ)/2)+2<=(0:ℤ):=by clear*-hh15 zP dv ht;omega
                   have w78: -(wci 2 τ)+τ<=(0:ℤ):=by clear*-f104 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                   linarith only[w2,w3,w5,w6,w7,w9,w25,w33,w64,w70,w77,w78,zL]
                  ·have w78: -(wci 2 τ)+τ<=(0:ℤ):=by clear*-f104 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                   have w89:(wci 2 τ)-τ<=(-2:ℤ):=by clear*-zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                   exact δb 0 w78 w89
              ·exact δu 16 bad f9 f10 f5 f33.1 f30 hh12 f13 f15 f20 hh13 hh7
            ·obtain hh12|hh12:=lt_or_ge (a+y+ρ-2*τ) (-2)
             ·obtain hh13|hh13:=lt_or_ge φ 1
              ·exact δi 22 f13 f6.1 f48 hh12 f19.1 f7 hh13
              ·have divided:τ % 4=0\/τ % 4=2:=by clear*-dv;omega
               rcases divided with zP|zP
               ·have zL:1553212*a+6392000*ρ-4001624*τ+1443200*H+138872*y+1445824*(wci 2 τ)+413600*φ+56791*i+224671*m+2007176*((a)/2) < 0:=by clear*-zB;omega
                have w2: -m<=(0:ℤ):=by clear*-mn zP dv ht;omega
                have w3: -i<=(0:ℤ):=by clear*-hn zP dv ht;omega
                have w6: -H<=(0:ℤ):=by clear*-mh zP dv ht;omega
                have w7: -y<=(0:ℤ):=by clear*-yl zP dv ht;omega
                have w25: -2*((a)/2)<=(0:ℤ):=by clear*-f5 zP dv ht;omega
                have w64:a<=(0:ℤ):=by clear*-f30 zP dv ht;omega
                have w73: -2*a-5*ρ+2*τ+2<=(0:ℤ):=by clear*-hh11 zP dv ht;omega
                have w74:a+y+ρ-2*τ+2<=(-1:ℤ):=by clear*-hh12 zP dv ht;omega
                have w75: -φ+1<=(0:ℤ):=by clear*-hh13 zP dv ht;omega
                have w87: -(wci 2 τ)+τ<=(0:ℤ):=by clear*-zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                exact δn 23 w2 w74 zL w73 w87 w3 w7 w75 w25 w64 w6
               ·have zL:1553212*a+6392000*ρ-4001624*τ+1443200*H+138872*y+1445824*(wci 2 τ)+413600*φ+56791*i+224671*m+2007176*((a)/2) < 0:=by clear*-zB;omega
                have w2: -m<=(0:ℤ):=by clear*-mn zP dv ht;omega
                have w3: -i<=(0:ℤ):=by clear*-hn zP dv ht;omega
                have w6: -H<=(0:ℤ):=by clear*-mh zP dv ht;omega
                have w7: -y<=(0:ℤ):=by clear*-yl zP dv ht;omega
                have w25: -2*((a)/2)<=(0:ℤ):=by clear*-f5 zP dv ht;omega
                have w43: -(wci 2 τ)+τ-2<=(0:ℤ):=by clear*-f16 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                have w64:a<=(0:ℤ):=by clear*-f30 zP dv ht;omega
                have w73: -2*a-5*ρ+2*τ+2<=(0:ℤ):=by clear*-hh11 zP dv ht;omega
                have w74:a+y+ρ-2*τ+2<=(-1:ℤ):=by clear*-hh12 zP dv ht;omega
                have w75: -φ+1<=(0:ℤ):=by clear*-hh13 zP dv ht;omega
                exact δn 27 w2 w74 zL w43 w73 w3 w7 w75 w25 w64 w6
             ·exact δt 22 bad f9 f10 hh12 hh10 f6.2 f13 hh0 f5 f15 f20 f30
      ·exact δf 17 f33.1 hh4 hh5
     ·obtain f20|f20:=f20
      ·exact δm 25 bad f9 f10 f19.1 f14 hh0 f5 f30 f13 f15 f20
      ·exact δu 0 bad f9 f10 hh4 hh3 f6.2 f13 hh0 f5 f15 f20 f30
  ·obtain hh2|hh2:=lt_or_ge (t+4*τ-y) 1
   ·obtain f20|f20:=f20
    ·exact δm 13 bad f14 f22 f5 f9 f10 f19.1 f13 hh0 f15 f20
    ·exact δs 29 bad f14 f22 hh2 f6.1 f5 f20 f9 f10 hh0 f13 f15
   ·obtain hh3|hh3:=lt_or_ge (a+y+ρ-2*τ) 0
    ·obtain hh4|hh4:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
     ·obtain f45|f45|f45|f45|f45|f45|f45|f45:=f45
      ·exact δt 0 bad f14 f5 f33.2 f9 f10 hh0 f13 f15 f19.1 f45 hh4
      ·exact δe 0 f13 f6.1 f19.1 f7 f45
      ·exact δf 12 f14 f45 f33.2 f7 f19.1 hh4
      ·exact δf 8 f14 f33.2 f45 f7 hh4 f19.1
      ·exact δc 12 f45 hh2
      ·exact δi 18 f13 f14 f6.1 f45 f33.2 f19.1 f7 hh4
      ·exact δd 7 f45 hh3
      ·obtain hh6|hh6:=lt_or_ge ρ 1
       ·obtain f48|f48|f48|f48|f48|f48|f48|f48|f48:=f48
        ·exact δt 1 bad f14 f5 f45 f9 f10 hh0 f13 f15 f19.1 f48 hh4
        ·exact δe 0 f13 f6.1 f19.1 f7 f48
        ·exact δf 13 f14 f48 f45 f19.1 hh4 hh6
        ·exact δf 11 f14 f48 f45 f19.1 hh4 hh6
        ·exact δc 12 f48 hh2
        ·exact δi 3 f14 f22 f6.1 f48 f45 f19.1 hh4 hh6
        ·exact δd 7 f48 hh3
        ·obtain hh8|hh8:=lt_or_ge (a/2) 1
         ·exact δi 4 f14 f45 f19.1 f3.1 f4.2 hh4 hh8 hh6
         ·first | linarith only[bad,f10,f15,f16,f19,f22,f3,f4,f9,hh0,hh6,hh8] | (unfold wci ucQ at zB;split_ifs at zB<;>omega)
        ·obtain hh8|hh8:=lt_or_ge (a/2) 1
         ·exact δi 4 f14 f45 f19.1 f3.1 f4.2 hh4 hh8 hh6
         ·first | linarith only[bad,f10,f15,f16,f19,f22,f3,f4,f9,hh0,hh6,hh8] | (unfold wci ucQ at zB;split_ifs at zB<;>omega)
       ·obtain f48|f48|f48|f48|f48|f48|f48|f48|f48:=f48
        ·exact δm 29 bad f9 f10 f19.1 hh0 f4.2 f13 f15 f48 f7 hh6
        ·exact δe 0 f13 f6.1 f19.1 f7 f48
        ·exact δm 16 bad f9 f19.1 f10 f48 hh0 f5 f13 f15 f7 hh6
        ·exact δc 20 f19.1 f48 f7 hh6
        ·exact δc 12 f48 hh2
        ·exact δu 21 bad f9 f10 hh0 f5 f48 f6.1 f15 f19.1 f13 f7 hh6
        ·exact δd 7 f48 hh3
        ·obtain hh8|hh8:=lt_or_ge φ 2
         ·obtain f20|f20:=f20
          ·exact δm 29 bad f9 f10 f19.1 hh0 f4.2 f13 f15 f20 f7 hh6
          ·exact δm 20 bad f9 f10 f48 f5 f4.2 f13 f15 f20 hh8 hh6
         ·obtain hh9|hh9:=lt_or_ge (2*a+5*ρ-2*τ) 2
          ·obtain hh10|hh10:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
           ·obtain hh11|hh11:=lt_or_ge τ 3
            ·exact δg 4 f19.1 f45 f7 hh6 hh10 hh11
            ·obtain hh12|hh12:=lt_or_ge (τ/2) 2
             ·exact δb 5 f11.2 hh11 hh12
             ·obtain f104|f104|f104:=f104
              ·exact δb 6 f104 f11.1 hh12
              ·obtain f20|f20:=f20
               ·exact δa 2 f20 hh11
               ·obtain hh15|hh15:=lt_or_ge (τ/2) 3
                ·exact δb 8 f104 f11.2 hh15
                ·exact δt 26 bad f9 f10 f48 f5 f22 f13 f20 hh6 f16 f11.1 hh15
              ·have divided:τ % 4=0\/τ % 4=2:=by clear*-dv;omega
               rcases divided with zP|zP
               ·have zL:1553212*a+6392000*ρ-4001624*τ+1443200*H+138872*y+1445824*(wci 2 τ)+413600*φ+56791*i+224671*m+2007176*((a)/2) < 0:=by clear*-zB;omega
                have w2: -m<=(0:ℤ):=by clear*-mn zP dv ht;omega
                have w3: -i<=(0:ℤ):=by clear*-hn zP dv ht;omega
                have w6: -H<=(0:ℤ):=by clear*-mh zP dv ht;omega
                have w8:y-1<=(0:ℤ):=by clear*-yh zP dv ht;omega
                have w19:a-2*((a)/2)<=(1:ℤ):=by clear*-f3 zP dv ht;omega
                have w25: -2*((a)/2)<=(0:ℤ):=by clear*-f5 zP dv ht;omega
                have w33: -τ+2*((τ)/2)<=(0:ℤ):=by clear*-f11 zP dv ht;omega
                have w63: -4*a-20*ρ+8*τ-4*H<=(0:ℤ):=by clear*-f22 zP dv ht;omega
                have w69: -φ-a-y-ρ+2*τ-1<=(0:ℤ):=by clear*-f48 zP dv ht;omega
                have w74: -((τ)/2)+2<=(0:ℤ):=by clear*-hh12 zP dv ht;omega
                have w75: -(wci 2 τ)+τ<=(0:ℤ):=by clear*-f104 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                exact δx 14 w2 zL w3 w69 w63 w19 w6 w8 w25 w75 w33 w74
               ·have w75: -(wci 2 τ)+τ<=(0:ℤ):=by clear*-f104 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                have w86:(wci 2 τ)-τ<=(-2:ℤ):=by clear*-zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                exact δb 0 w75 w86
           ·obtain f20|f20:=f20
            ·exact δn 0 bad f9 f10 f19.1 hh8 f4.2 f13 f15 f20 f7 hh6
            ·exact δu 5 bad f9 f10 f33.1 f5 f4.2 hh8 f13 f15 f20 hh10 hh6
          ·obtain hh10|hh10:=lt_or_ge (a+y+ρ-2*τ) (-2)
           ·obtain hh11|hh11:=lt_or_ge τ 3
            ·exact δe 3 f19.1 hh9 hh10 f7 hh11
            ·obtain f20|f20:=f20
             ·exact δa 2 f20 hh11
             ·obtain hh13|hh13:=lt_or_ge (τ/2) 2
              ·exact δb 5 f11.2 hh11 hh13
              ·exact δt 24 bad f9 f10 f48 f16 hh9 f11.1 f20 f4.2 hh13 hh6 f13
           ·obtain f20|f20:=f20
            ·exact δn 0 bad f9 f10 f19.1 hh8 f4.2 f13 f15 f20 f7 hh6
            ·exact δm 17 bad f9 f10 hh10 f5 f4.2 hh8 f13 f15 f20 hh6
        ·obtain f20|f20:=f20
         ·exact δm 29 bad f9 f10 f19.1 hh0 f4.2 f13 f15 f20 f7 hh6
         ·obtain hh9|hh9:=lt_or_ge (t+4*τ-y) 7
          ·exact δu 23 bad f9 f10 hh9 f6.1 f20 hh0 f5 f13 f15 f7 hh6
          ·obtain hh10|hh10:=lt_or_ge (2*a+5*ρ-2*τ) 2
           ·obtain hh11|hh11:=lt_or_ge φ 1
            ·exact δu 24 bad hh9 f5 f48 f6.1 f9 f10 f20 f13 f15 hh11 hh6
            ·obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
             ·obtain hh13|hh13:=lt_or_ge τ 3
              ·exact δg 4 f19.1 f45 f7 hh6 hh12 hh13
              ·obtain hh14|hh14:=lt_or_ge (τ/2) 2
               ·exact δb 5 f11.2 hh13 hh14
               ·obtain f104|f104|f104:=f104
                ·exact δb 6 f104 f11.1 hh14
                ·obtain hh16|hh16:=lt_or_ge (τ/2) 3
                 ·exact δb 8 f104 f11.2 hh16
                 ·obtain hh17|hh17:=lt_or_ge ρ 3
                  ·obtain hh18|hh18:=lt_or_ge (ρ/2) 1
                   ·linarith only[bad,f10,f11,f12,f14,f16,f19,f22,f4,f9,hh11,hh16,hh18]
                   ·obtain hh19|hh19:=lt_or_ge ((a+y+ρ-2*τ)/2) (-4)
                    ·linarith only[bad,f10,f14,f16,f19,f22,f4,f45,f48,f6,f9,hh17,hh19]
                    ·linarith only[bad,f10,f11,f12,f13,f16,f20,f33,f4,f48,f6,f9,hh16,hh18,hh19]
                  ·obtain f108|f108|f108:=f108
                   ·exact δs 28 bad f48 f6.1 f19.1 f9 f10 f5 f13 f16 f7 f108 hh17
                   ·obtain hh19|hh19:=lt_or_ge (τ/2) 5
                    ·exact δb 9 f108 f11.2 hh19
                    ·linarith only[bad,f10,f11,f13,f14,f16,f19,f22,f48,f5,f6,f9,hh19]
                   ·have divided:τ % 4=0\/τ % 4=2:=by clear*-dv;omega
                    rcases divided with zP|zP
                    ·have zL:1553212*a+6392000*ρ-4001624*τ+1443200*H+138872*y+1445824*(wci 2 τ)+413600*φ+56791*i+224671*m+2007176*((a)/2) < 0:=by clear*-zB;omega
                     have w2: -m<=(0:ℤ):=by clear*-mn zP dv ht;omega
                     have w3: -i<=(0:ℤ):=by clear*-hn zP dv ht;omega
                     have w5: -2*t+a+H+y<=(0:ℤ):=by clear*-tt0 zP dv ht;omega
                     have w6: -H<=(0:ℤ):=by clear*-mh zP dv ht;omega
                     have w7: -y<=(0:ℤ):=by clear*-yl zP dv ht;omega
                     have w9: -8*a-20*ρ+8*τ<=(0:ℤ):=by clear*-d zP dv ht;omega
                     have w25: -2*((a)/2)<=(0:ℤ):=by clear*-f5 zP dv ht;omega
                     have w63: -4*a-20*ρ+8*τ-4*H<=(0:ℤ):=by clear*-f22 zP dv ht;omega
                     have w69: -2*φ-a-y-ρ+2*τ+t-2<=(0:ℤ):=by clear*-f48 zP dv ht;omega
                     have w79: -ρ+3<=(0:ℤ):=by clear*-hh17 zP dv ht;omega
                     have w80: -(wci 2 τ)+τ<=(0:ℤ):=by clear*-f108 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                     exact δx 8 w2 w9 zL w69 w5 w63 w80 w3 w7 w6 w25 w79
                    ·have w80: -(wci 2 τ)+τ<=(0:ℤ):=by clear*-f108 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                     have w91:(wci 2 τ)-τ<=(-2:ℤ):=by clear*-zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                     exact δb 0 w80 w91
                ·have divided:τ % 4=0\/τ % 4=2:=by clear*-dv;omega
                 rcases divided with zP|zP
                 ·have zL:1553212*a+6392000*ρ-4001624*τ+1443200*H+138872*y+1445824*(wci 2 τ)+413600*φ+56791*i+224671*m+2007176*((a)/2) < 0:=by clear*-zB;omega
                  have w2: -m<=(0:ℤ):=by clear*-mn zP dv ht;omega
                  have w3: -i<=(0:ℤ):=by clear*-hn zP dv ht;omega
                  have w5: -2*t+a+H+y<=(0:ℤ):=by clear*-tt0 zP dv ht;omega
                  have w6: -H<=(0:ℤ):=by clear*-mh zP dv ht;omega
                  have w7: -y<=(0:ℤ):=by clear*-yl zP dv ht;omega
                  have w9: -8*a-20*ρ+8*τ<=(0:ℤ):=by clear*-d zP dv ht;omega
                  have w25: -2*((a)/2)<=(0:ℤ):=by clear*-f5 zP dv ht;omega
                  have w33: -τ+2*((τ)/2)<=(0:ℤ):=by clear*-f11 zP dv ht;omega
                  have w63: -4*a-20*ρ+8*τ-4*H<=(0:ℤ):=by clear*-f22 zP dv ht;omega
                  have w69: -2*φ-a-y-ρ+2*τ+t-2<=(0:ℤ):=by clear*-f48 zP dv ht;omega
                  have w76: -((τ)/2)+2<=(0:ℤ):=by clear*-hh14 zP dv ht;omega
                  have w77: -(wci 2 τ)+τ<=(0:ℤ):=by clear*-f104 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                  linarith only[w2,w3,w5,w6,w7,w9,w25,w33,w63,w69,w76,w77,zL]
                 ·have w77: -(wci 2 τ)+τ<=(0:ℤ):=by clear*-f104 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                  have w88:(wci 2 τ)-τ<=(-2:ℤ):=by clear*-zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                  exact δb 0 w77 w88
             ·exact δu 4 bad f9 f10 f33.1 f5 f4.2 hh11 f13 f15 f20 hh12 hh6
           ·obtain hh11|hh11:=lt_or_ge (a+y+ρ-2*τ) (-2)
            ·obtain hh12|hh12:=lt_or_ge φ 1
             ·exact δi 22 f13 f6.1 f48 hh11 f19.1 f7 hh12
             ·obtain hh13|hh13:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
              ·obtain f104|f104|f104:=f104
               ·obtain hh15|hh15:=lt_or_ge (τ/2) 2
                ·exact δh 7 f11.2 f45 f19.1 f7 hh6 hh13 hh15
                ·exact δb 6 f104 f11.1 hh15
               ·obtain hh15|hh15:=lt_or_ge (τ/2) 3
                ·exact δb 8 f104 f11.2 hh15
                ·linarith only[bad,f10,f11,f13,f16,f19,f4,f48,f6,f9,hh10,hh15,hh6]
               ·have divided:τ % 4=0\/τ % 4=2:=by clear*-dv;omega
                rcases divided with zP|zP
                ·have zL:1553212*a+6392000*ρ-4001624*τ+1443200*H+138872*y+1445824*(wci 2 τ)+413600*φ+56791*i+224671*m+2007176*((a)/2) < 0:=by clear*-zB;omega
                 have w2: -m<=(0:ℤ):=by clear*-mn zP dv ht;omega
                 have w3: -i<=(0:ℤ):=by clear*-hn zP dv ht;omega
                 have w5: -2*t+a+H+y<=(0:ℤ):=by clear*-tt0 zP dv ht;omega
                 have w6: -H<=(0:ℤ):=by clear*-mh zP dv ht;omega
                 have w7: -y<=(0:ℤ):=by clear*-yl zP dv ht;omega
                 have w19:a-2*((a)/2)<=(1:ℤ):=by clear*-f3 zP dv ht;omega
                 have w25: -2*((a)/2)<=(0:ℤ):=by clear*-f5 zP dv ht;omega
                 have w67: -2*((a+ρ-2*τ+y)/2)+a+y+ρ-2*τ<=(0:ℤ):=by clear*-f45 zP dv ht;omega
                 have w69: -2*φ-a-y-ρ+2*τ+t-2<=(0:ℤ):=by clear*-f48 zP dv ht;omega
                 have w72: -2*a-5*ρ+2*τ+2<=(0:ℤ):=by clear*-hh10 zP dv ht;omega
                 have w75:((a+ρ-2*τ+y)/2)+1<=(-1:ℤ):=by clear*-hh13 zP dv ht;omega
                 have w76: -(wci 2 τ)+τ<=(0:ℤ):=by clear*-f104 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                 linarith only[w2,w3,w5,w6,w7,w19,w25,w67,w69,w72,w75,w76,zL]
                ·have w76: -(wci 2 τ)+τ<=(0:ℤ):=by clear*-f104 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                 have w87:(wci 2 τ)-τ<=(-2:ℤ):=by clear*-zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                 exact δb 0 w76 w87
              ·exact δu 4 bad f9 f10 f33.1 f5 f4.2 hh12 f13 f15 f20 hh13 hh6
            ·exact δt 20 bad f9 f48 f6.1 f10 hh11 f5 f4.2 f13 f15 f20 hh6
     ·exact δf 17 f33.1 hh3 hh4
    ·obtain f20|f20:=f20
     ·exact δm 13 bad f14 f22 f5 f9 f10 f19.1 f13 hh0 f15 f20
     ·obtain f30|f30|f30:=f30
      ·obtain hh6|hh6:=lt_or_ge a 1
       ·exact δu 1 bad f9 f10 hh3 hh2 f6.2 f13 hh0 f5 f15 f20 hh6
       ·obtain hh7|hh7:=lt_or_ge t 1
        ·exact δe 1 f13 f6.1 f19.1 hh6 hh7
        ·obtain hh8|hh8:=lt_or_ge τ 1
         ·exact δs 22 bad f22 f30 f6.2 f9 f10 hh0 f20 f4.2 f15 hh7 hh8
         ·exact δm 12 bad f22 hh3 f9 f10 f13 hh0 f4.2 f15 f20 hh8
      ·exact δm 11 bad f22 hh3 f9 f10 f13 hh0 f4.2 f15 f20 f30
      ·exact δu 0 bad f9 f10 hh3 hh2 f6.2 f13 hh0 f5 f15 f20 f30
theorem VAS {j:ℕ} (lev:j=0):
 zj9 ⟨319600,1443200,0,138872,-1444824,1445824,413600⟩ wi7 2 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have cap:=s.kind
 interval_cases k
 ·have v:=Fhj s div info lev
  norm_num [wi7,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=Fot s div info lev
  norm_num [wi7,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=FSM s div info lev
  by_cases ap:(1:ℤ)<= a<;>norm_num [wi7,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢<;>linarith only[v]
 ·have v:=FMj s div info lev
  norm_num [wi7,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=Vbw s div info lev
  norm_num [wi7,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
end ProximityPrize.SubmissionBinaryLower.ufn.J60
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
def wgP:Rate:=⟨6291243,3014490,3936928,989188,56791,280376,224671⟩
private theorem qL6 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:wdd j a ρ τ y t φ) (lev:j=0):
 0<=319600*((8*a+20*ρ-8*τ))+1443200*(H)+138272*(y)-1449624*(τ)+1450624*((wci 2 τ))+413600*(φ)+56791*(i)+224671*(m)-989188*((a%2))+6291243:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol⟩:=s.z rfl
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have floor0:=info.floor.first lev
 unfold zz at floor0
 have f4:0<=(a%2)/\0<=1-(a%2):=by omega
 have f5:0<= a-(a%2):=by clear*-ha;omega
 have f6:0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=by clear*-tt0;omega
 have f7:0<= a:=by clear*-ha;omega
 have f9:0<= i:=by clear*-hn;omega
 have f10:0<= m:=by clear*-mn;omega
 have f11:0<=τ-2*(τ/2)/\0<=-(τ-2*(τ/2)):=by clear*-dv;omega
 have f12:0<=(ρ)-2*(ρ/2)/\0<=1-(ρ)+2*(ρ/2):=by omega
 have f13:0<= H+1:=by clear*-mh;omega
 have f14:0<=(8*a+20*ρ-8*τ)+12:=by clear*-d;omega
 have f15:0<=(wci 2 τ):=by unfold wci ucQ;split_ifs<;>omega
 have f16:0<=(wci 2 τ)-τ+2:=by unfold wci ucQ;split_ifs<;>omega
 have f19:0<= y/\0<=1-y:=by clear*-hy;split_ifs at hy<;>omega
 have f20:0<=-τ/\0<=-y\/0<=τ-1/\0<= y-1:=by clear*-hy;split_ifs at hy<;>omega
 have f22:0<=τ-1\/0<=(8*a+20*ρ-8*τ)-a+13:=by clear*-pol;omega
 have f23:0<=-τ\/0<=(8*a+20*ρ-8*τ)-a\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(16):=by clear*-pol;omega
 have f25:0<=((a+y+ρ-2*τ))-2*((a+y+ρ-2*τ)/2)/\0<=1-((a+y+ρ-2*τ))+2*((a+y+ρ-2*τ)/2):=by omega
 have f27:0<=φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2):=by clear*-floor0;omega
 have f28:0<=φ+1:=by clear*-floor0;omega
 have f37:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by
  clear*-info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.1
   simp only[zz,wd1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f40:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=φ+(a+y+ρ-2*τ)+1\/0<=2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear*-info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,wd1,wfi,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98:0<=(wci 2 τ):=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f111:0<=2*t-a-H-y/\0<= a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have f112:0<=τ:=by exact s.ht
 have f104:0<=3-τ\/0<=τ-5\/0<=(wci 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f108:0<=7-τ\/0<=τ-9\/0<=(wci 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 by_contra! zB
 have bad:0<=-1-(319600*((8*a+20*ρ-8*τ))+1443200*(H)+138272*(y)-1449624*(τ)+1450624*((wci 2 τ))+413600*(φ)+56791*(i)+224671*(m)-989188*((a%2))+6291243):=by clear*-zB;omega
 obtain hh0|hh0:=lt_or_ge (ρ/2) 0
 ·obtain hh1|hh1:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
  ·obtain f20|f20:=f20
   ·exact δf 0 f14 f25.2 f7 f19.1 f20.1 hh1
   ·obtain f23|f23|f23:=f23
    ·exact δa 5 f20.1 f23
    ·linarith only[bad,f10,f12,f13,f16,f20,f23,f25,f28,f4,f9,hh0,hh1]
    ·first | linarith only[bad,f10,f12,f14,f15,f20,f23,f25,f28,f4,f9,hh0,hh1] | (unfold wci ucQ at zB;split_ifs at zB<;>omega)
  ·obtain f20|f20:=f20
   ·obtain f22|f22:=f22
    ·exact δa 0 f20.1 f22
    ·exact δs 11 bad f14 f27 f22 f9 f10 f20.2 f20.1 f4.2 hh1 f13 f15
   ·obtain f23|f23|f23:=f23
    ·exact δa 5 f20.1 f23
    ·exact δs 14 bad f9 f20.2 f10 f23 f16 f15 f28 f12.2 f4.2 f13 hh0
    ·linarith only[bad,f10,f12,f14,f15,f19,f20,f23,f27,f4,f9,hh0,hh1]
 ·obtain f20|f20:=f20
  ·exact δs 17 bad f9 f10 f19.1 f28 f5 f13 f15 f7 f20.1 f12.1 hh0
  ·obtain f37|f37|f37|f37|f37|f37|f37|f37:=f37
   ·exact δa 5 f20.1 f37
   ·exact δd 2 f13 f6.1 f20.2 f7 f37
   ·exact δd 27 f12.1 f37 f7 hh0 f20.1
   ·exact δd 17 f12.1 f37 f20.2 f7 hh0
   ·linarith only[bad,f10,f12,f13,f15,f19,f28,f37,f5,f6,f7,f9,hh0]
   ·exact δi 11 f12.1 f13 f6.1 f20.2 f37 f7 f20.1 hh0
   ·exact δs 15 bad f9 f10 f28 f37 f5 f4.2 f13 f15 f19.2 f12.1 hh0
   ·obtain hh3|hh3:=lt_or_ge (a+y+ρ-2*τ) (-1)
    ·obtain hh4|hh4:=lt_or_ge τ 2
     ·exact δs 16 bad f9 f10 f20.2 f28 f5 f13 f15 f7 hh4 f12.1 hh0
     ·obtain f40|f40|f40|f40|f40|f40|f40|f40|f40:=f40
      ·exact δa 5 f20.1 f40
      ·exact δd 2 f13 f6.1 f20.2 f7 f40
      ·exact δc 4 f14 f40 f7 hh4
      ·exact δd 1 f14 f40 f20.2 f7 hh4
      ·exact δf 6 f13 f19.2 f6.1 f40 f7 hh4
      ·exact δh 2 f13 f14 f6.1 f40 f20.2 f7 hh4
      ·exact δd 6 f40 hh3
      ·obtain hh6|hh6:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
       ·obtain hh7|hh7:=lt_or_ge ρ 1
        ·obtain f23|f23|f23:=f23
         ·exact δa 5 f20.1 f23
         ·exact δs 13 bad f23 f40 f37 f16 f9 f10 f20.2 f4.2 f13 hh6 hh7
         ·exact δs 9 bad f14 f23 f40 f16 f37 f9 f10 f4.2 f20.2 hh6 hh7
        ·obtain f23|f23|f23:=f23
         ·exact δa 5 f20.1 f23
         ·exact δm 9 bad f9 f10 f40 f16 f23 f19.2 f5 f4.2 f13 hh7
         ·exact δm 7 bad f14 f40 f5 f23 f16 f9 f10 f19.2 f13 hh7
       ·obtain hh7|hh7:=lt_or_ge H 0
        ·obtain hh8|hh8:=lt_or_ge t 1
         ·linarith only[bad,f10,f13,f15,f19,f25,f28,f5,f6,f9,hh4,hh6,hh8]
         ·linarith only[bad,f10,f12,f13,f16,f19,f25,f4,f40,f6,f9,hh0,hh6,hh8]
        ·linarith only[bad,f10,f12,f15,f19,f25,f4,f40,f9,hh0,hh4,hh6,hh7]
      ·obtain hh6|hh6:=lt_or_ge φ 1
       ·linarith only[bad,f10,f12,f13,f15,f19,f4,f40,f6,f9,hh0,hh4,hh6]
       ·obtain hh7|hh7:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
        ·obtain hh8|hh8:=lt_or_ge ρ 1
         ·obtain f23|f23|f23:=f23
          ·exact δa 5 f20.1 f23
          ·linarith only[bad,f10,f13,f16,f20,f23,f37,f4,f40,f6,f9,hh7,hh8]
          ·linarith only[bad,f10,f14,f16,f20,f23,f37,f4,f40,f6,f9,hh7,hh8]
         ·obtain f104|f104|f104:=f104
          ·exact δm 10 bad f9 f10 f20.2 hh6 f5 f13 f16 f7 f104 hh8
          ·obtain hh10|hh10:=lt_or_ge (τ/2) 3
           ·exact δb 8 f104 f11.2 hh10
           ·obtain hh11|hh11:=lt_or_ge (ρ/2) 1
            ·obtain f23|f23|f23:=f23
             ·exact δa 5 f20.1 f23
             ·linarith only[bad,f10,f11,f12,f13,f16,f20,f23,f4,f40,f6,f9,hh10,hh11]
             ·linarith only[bad,f10,f11,f12,f14,f16,f20,f23,f4,f40,f6,f9,hh10,hh11]
            ·obtain hh12|hh12:=lt_or_ge τ 7
             ·linarith only[bad,f10,f12,f13,f16,f20,f40,f5,f6,f7,f9,hh11,hh12]
             ·obtain f23|f23|f23:=f23
              ·exact δa 5 f20.1 f23
              ·exact δs 12 bad f40 f6.1 f20.2 f9 f10 f16 f23 f5 f4.2 hh8 f13
              ·exact δs 10 bad f14 f40 f6.1 f23 f5 f20.2 f9 f10 f16 hh12 f13
          ·exact δm 8 bad f20.1 f14 f104 f9 f10 f20.2 hh6 f4.2 f13
        ·obtain hh8|hh8:=lt_or_ge t 1
         ·linarith only[bad,f10,f13,f15,f19,f25,f5,f6,f9,hh4,hh6,hh7,hh8]
         ·linarith only[bad,f10,f12,f13,f16,f19,f25,f4,f6,f9,hh0,hh6,hh7,hh8]
    ·linarith only[bad,f10,f12,f13,f15,f19,f27,f37,f4,f5,f9,hh0,hh3]
private theorem qHs {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:wdd j a ρ τ y t φ) (lev:j=0):
 0<=319600*((8*a+20*ρ-8*τ))+1443200*(H)+138272*(y)-1449624*(τ)+1450624*((wci 2 τ))+413600*(φ)+56791*(i)+224671*(m)-989188*((a%2))+3014490:=by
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
 have floor0:=info.floor.first lev
 unfold zz at floor0
 have f3:0<=(a%2)-a+2*(a/2)/\0<=-((a%2)-a+2*(a/2)):=by omega
 have f4:0<=(a%2)/\0<=1-(a%2):=by omega
 have f5:0<= a-(a%2):=by clear*-ha;omega
 have f6:0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=by clear*-tt0;omega
 have f7:0<= a:=by clear*-ha;omega
 have f8:0<=τ:=by clear*-ht;omega
 have f9:0<= i:=by clear*-hn;omega
 have f10:0<= m:=by clear*-mn;omega
 have f11:0<=τ-2*(τ/2)/\0<=-(τ-2*(τ/2)):=by clear*-dv;omega
 have f12:0<=(ρ)-2*(ρ/2)/\0<=1-(ρ)+2*(ρ/2):=by omega
 have f13:0<= H+1:=by clear*-mh;omega
 have f14:0<=(8*a+20*ρ-8*τ)+8:=by clear*-d;omega
 have f15:0<=(wci 2 τ):=by unfold wci ucQ;split_ifs<;>omega
 have f16:0<=(wci 2 τ)-τ+2:=by unfold wci ucQ;split_ifs<;>omega
 have f17:0<=3-τ\/0<=τ-5\/0<=(wci 2 τ)-τ:=by unfold wci ucQ;split_ifs<;>omega
 have f19:0<= y/\0<=1-y:=by clear*-hy;split_ifs at hy<;>omega
 have f20:0<=-τ/\0<=-y\/0<=τ-1/\0<= y-1:=by clear*-hy;split_ifs at hy<;>omega
 have f21:0<=-τ\/0<=(8*a+20*ρ-8*τ)+4*H-4*a+12\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+11\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+15:=by clear*-hp;omega
 have f23:0<=-τ\/0<=(8*a+20*ρ-8*τ)-a\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(12):=by clear*-pol;omega
 have f24:0<=(8*a+20*ρ-8*τ)-a+11\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(12):=by clear*-pol;omega
 have f26:0<=(8*a+20*ρ-8*τ)+7\/0<= H-a-1/\0<=τ-1:=by clear*-d pos;omega
 have f27:0<=(8*a+20*ρ-8*τ)-(-3)\/0<=(-5)-(8*a+20*ρ-8*τ)\/0<=τ-(1)\/0<=(-1)-τ\/0<= a-(8)\/0<=(6)-a\/0<= H-5:=by clear*-first;omega
 have f31:0<=((a+y+ρ-2*τ))-2*((a+y+ρ-2*τ)/2)/\0<=1-((a+y+ρ-2*τ))+2*((a+y+ρ-2*τ)/2):=by omega
 have f32:0<=(t)-2*(t/2)/\0<=1-(t)+2*(t/2):=by omega
 have f33:0<=φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2):=by clear*-floor0;omega
 have f34:0<=φ+1:=by clear*-floor0;omega
 have f35:0<=((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\0<=1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by omega
 have f38:0<=(((a+y+ρ-2*τ+t)/2)+t)-2*(((a+y+ρ-2*τ+t)/2+t)/2)/\0<=1-(((a+y+ρ-2*τ+t)/2)+t)+2*(((a+y+ρ-2*τ+t)/2+t)/2):=by omega
 have f43:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by
  clear*-info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.1
   simp only[zz,wd1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f44:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)+t\/0<=2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t:=by
  clear*-info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.2
   simp only[zz,wd1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f45:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=φ+(a+y+ρ-2*τ)\/0<=4*φ+4*(a+y+ρ-2*τ)+4-(3*a+1)+1\/0<=4*φ+4*(a+y+ρ-2*τ)+4-(4*a+3*y+4*ρ+1)+1\/0<=2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y)\/0<=2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y+(a+y+ρ-2*τ))\/0<=2*φ+2*(a+y+ρ-2*τ)+2-t\/0<=2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear*-info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,wd1,wfi,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f46:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=φ+(a+y+ρ-2*τ)+1\/0<=2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear*-info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,wd1,wfi,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98:0<=(wci 2 τ):=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f111:0<=2*t-a-H-y/\0<= a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have f112:0<=τ:=by exact s.ht
 have f104:0<=3-τ\/0<=τ-5\/0<=(wci 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f108:0<=7-τ\/0<=τ-9\/0<=(wci 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 by_contra! zB
 have bad:0<=-1-(319600*((8*a+20*ρ-8*τ))+1443200*(H)+138272*(y)-1449624*(τ)+1450624*((wci 2 τ))+413600*(φ)+56791*(i)+224671*(m)-989188*((a%2))+3014490):=by clear*-zB;omega
 obtain hh0|hh0:=lt_or_ge ρ 0
 ·obtain f26|f26:=f26
  ·obtain hh2|hh2:=lt_or_ge (ρ/2) 0
   ·obtain hh3|hh3:=lt_or_ge a 2
    ·exact δc 1 f26 f8 hh3 hh0
    ·obtain hh4|hh4:=lt_or_ge t 1
     ·exact δd 4 f13 f6.1 f19.1 hh3 hh4
     ·obtain f20|f20:=f20
      ·obtain hh6|hh6:=lt_or_ge (a/2) 1
       ·exact δc 8 f3.1 f4.2 hh3 hh6
       ·obtain hh7|hh7:=lt_or_ge ((a+y+ρ-2*τ+t)/2) 1
        ·linarith only[bad,f10,f15,f19,f20,f26,f3,f34,f35,f6,f9,hh4,hh6,hh7]
        ·obtain hh8|hh8:=lt_or_ge (((a+y+ρ-2*τ+t)/2+t)/2) 1
         ·exact δc 5 f38.2 hh4 hh7 hh8
         ·obtain hh9|hh9:=lt_or_ge a 3
          ·linarith only[bad,f10,f15,f20,f26,f3,f34,f6,f9,hh4,hh6,hh9]
          ·obtain hh10|hh10:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
           ·exact δg 1 f19.1 f26 f31.2 hh9 f20.1 hh10
           ·obtain hh11|hh11:=lt_or_ge (t/2) 1
            ·linarith only[bad,f10,f13,f15,f20,f31,f32,f34,f4,f6,f8,f9,hh10,hh11]
            ·obtain hh12|hh12:=lt_or_ge (((a+y+ρ-2*τ+t)/2+t)/2) 2
             ·linarith only[bad,f10,f15,f19,f20,f26,f32,f33,f35,f38,f4,f6,f9,hh10,hh11,hh12]
             ·obtain hh13|hh13:=lt_or_ge (2*a+5*ρ-2*τ) 0
              ·obtain hh14|hh14:=lt_or_ge φ 2
               ·obtain hh15|hh15:=lt_or_ge ρ (-2)
                ·obtain f24|f24:=f24
                 ·obtain f27|f27|f27|f27|f27|f27|f27:=f27
                  ·exact δc 15 f27 hh13
                  ·exact δc 6 f24 f27 f8 hh15
                  ·exact δa 0 f20.1 f27
                  ·exact δa 3 f27 f8
                  ·exact δc 7 f24 f27 hh13
                  ·exact δc 0 f26 f27 f8 hh15
                  ·exact δl 22 bad f26 f9 f10 f19.1 f34 f4.2 f15 f20.1 f27
                 ·first | linarith only[bad,f10,f15,f19,f24,f26,f34,f4,f8,f9,hh15] | (unfold wci ucQ at zB;split_ifs at zB<;>omega)
                ·obtain hh16|hh16:=lt_or_ge a 5
                 ·obtain hh17|hh17:=lt_or_ge (a/2) 2
                  ·linarith only[bad,f10,f13,f15,f20,f3,f31,f34,f4,f8,f9,hh10,hh17]
                  ·linarith only[bad,f10,f15,f20,f3,f32,f34,f4,f6,f9,hh11,hh15,hh17]
                 ·exact δm 6 bad f9 f10 f19.1 f34 f4.2 f13 f15 f20.1 hh16 hh15
               ·obtain hh15|hh15:=lt_or_ge ((a+y+ρ-2*τ)/2) 2
                ·obtain hh16|hh16:=lt_or_ge ρ (-2)
                 ·exact δg 0 f19.1 f26 f31.2 f20.1 hh16 hh15
                 ·linarith only[bad,f10,f15,f20,f26,f32,f4,f6,f9,hh11,hh14,hh16]
                ·obtain f24|f24:=f24
                 ·exact δr 11 bad f24 f31.1 f9 f10 f20.2 hh14 f20.1 f4.2 hh15 f13 f15
                 ·exact δr 9 bad f24 f31.1 f9 f10 f13 hh14 f4.2 f15 f20.2 f8 hh15
              ·exact δl 23 bad hh13 f9 f10 f19.1 f34 f4.2 f13 f15 f20.1
      ·obtain f23|f23|f23:=f23
       ·exact δa 5 f20.1 f23
       ·obtain f21|f21|f21|f21:=f21
        ·exact δa 5 f20.1 f21
        ·exact δl 26 bad f9 f20.2 f10 f21 f23 f20.1 f34 f4.2 f15 hh0
        ·exact δl 27 bad f9 f20.2 f10 f21 f34 f4.2 hh0 f15 f13 f20.1
        ·exact δm 2 bad f9 f10 f20.2 f21 f34 f4.2 f13 f15 hh0 f20.1
       ·first | linarith only[bad,f10,f15,f20,f23,f26,f34,f4,f9,hh0] | (unfold wci ucQ at zB;split_ifs at zB<;>omega)
   ·exact δb 11 f12.1 hh0 hh2
  ·first | linarith only[bad,f10,f14,f15,f19,f26,f34,f4,f9,hh0] | (unfold wci ucQ at zB;split_ifs at zB<;>omega)
 ·obtain f20|f20:=f20
  ·exact δm 5 bad f9 f10 f19.1 f34 f4.2 f13 f15 f20.1 f7 hh0
  ·obtain f26|f26:=f26
   ·obtain hh3|hh3:=lt_or_ge (τ/2) 1
    ·exact δb 2 f11.2 f20.1 hh3
    ·obtain f46|f46|f46|f46|f46|f46|f46|f46|f46:=f46
     ·exact δa 5 f20.1 f46
     ·exact δd 2 f13 f6.1 f20.2 f7 f46
     ·exact δd 12 f11.1 f26 f46 f7 hh3
     ·exact δf 21 f11.1 f26 f46 f20.2 f7 hh3
     ·exact δh 12 f11.1 f13 f6.1 f46 f19.2 f7 hh3
     ·exact δi 9 f11.1 f26 f46 f6.1 f13 f20.2 f7 hh3
     ·obtain f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45:=f45
      ·exact δa 5 f20.1 f45
      ·exact δd 2 f13 f6.1 f20.2 f7 f45
      ·exact δf 29 f11.1 f45 f46 f19.2 hh3
      ·exact δf 26 f11.1 f45 f46 f19.2 hh3
      ·linarith only[bad,f10,f11,f13,f15,f19,f34,f4,f45,f46,f6,f9,hh3]
      ·linarith only[bad,f10,f11,f13,f15,f19,f34,f4,f45,f46,f6,f9,hh3]
      ·exact δs 2 bad f9 f10 f45 f4.2 f46 f11.1 f13 f15 f19.2 hh0 hh3
      ·exact δr 26 bad f9 f45 f10 f4.2 f46 f11.1 f13 f15 f19.2 hh0 hh3
      ·exact δr 25 bad f9 f45 f10 f4.2 f46 f11.1 f13 f15 f19.2 hh0 hh3
      ·linarith only[bad,f10,f11,f13,f15,f19,f4,f45,f46,f6,f9,hh0,hh3]
      ·linarith only[bad,f10,f11,f13,f15,f19,f4,f45,f46,f6,f9,hh0,hh3]
      ·linarith only[bad,f10,f11,f13,f15,f19,f4,f45,f46,f6,f9,hh0,hh3]
      ·linarith only[bad,f10,f11,f13,f15,f19,f4,f45,f46,f6,f9,hh0,hh3]
     ·obtain hh5|hh5:=lt_or_ge ρ 1
      ·obtain f23|f23|f23:=f23
       ·exact δa 5 f20.1 f23
       ·obtain f43|f43|f43|f43|f43|f43|f43|f43:=f43
        ·exact δa 5 f20.1 f43
        ·exact δd 2 f13 f6.1 f20.2 f7 f43
        ·exact δd 23 f11.1 f23 f43 hh5 hh3
        ·exact δf 28 f11.1 f23 f43 f20.2 hh5 hh3
        ·exact δi 16 f11.1 f23 f6.1 f43 f13 f19.2 hh5 hh3
        ·exact δi 15 f11.1 f23 f43 f6.1 f13 f20.2 hh5 hh3
        ·obtain f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45:=f45
         ·exact δa 5 f20.1 f45
         ·exact δd 2 f13 f6.1 f20.2 f7 f45
         ·exact δf 22 f11.1 f43 f45 f19.2 hh3
         ·exact δf 26 f11.1 f45 f43 f19.2 hh3
         ·exact δi 12 f11.1 f13 f6.1 f43 f45 hh5 f19.2 hh3
         ·exact δi 13 f11.1 f13 f6.1 f45 f43 hh5 f19.2 hh3
         ·exact δs 2 bad f9 f10 f45 f4.2 f43 f11.1 f13 f15 f19.2 hh0 hh3
         ·exact δr 26 bad f9 f45 f10 f4.2 f43 f11.1 f13 f15 f19.2 hh0 hh3
         ·exact δr 25 bad f9 f45 f10 f4.2 f43 f11.1 f13 f15 f19.2 hh0 hh3
         ·linarith only[bad,f10,f11,f13,f15,f19,f4,f43,f45,f6,f9,hh0,hh3]
         ·linarith only[bad,f10,f11,f13,f15,f19,f4,f43,f45,f6,f9,hh0,hh3]
         ·linarith only[bad,f10,f11,f13,f15,f19,f4,f43,f45,f6,f9,hh0,hh3]
         ·linarith only[bad,f10,f11,f13,f15,f19,f4,f43,f45,f6,f9,hh0,hh3]
        ·obtain hh8|hh8:=lt_or_ge (2*a+5*ρ-2*τ) 1
         ·exact δd 24 f11.1 f23 hh8 hh3 hh5
         ·obtain hh9|hh9:=lt_or_ge a 3
          ·exact δd 25 f11.1 f23 hh9 hh3 hh5
          ·obtain hh10|hh10:=lt_or_ge t 2
           ·exact δd 3 f13 f6.1 f20.2 hh9 hh10
           ·obtain f17|f17|f17:=f17
            ·exact δr 28 bad f9 f10 f46 f6.2 hh8 f16 f17 f4.2 f19.2 hh10 hh0
            ·exact δl 25 bad f9 f46 f23 hh5 f10 f19.2 f16 f17 f4.2 f13
            ·exact δr 29 bad f9 f10 f46 f17 f26 f6.2 f13 f19.2 f4.2 hh10 hh0
       ·obtain hh7|hh7:=lt_or_ge (a/2) 1
        ·exact δh 11 f11.1 f26 f3.1 f4.2 hh3 hh5 hh7
        ·obtain hh8|hh8:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
         ·obtain f43|f43|f43|f43|f43|f43|f43|f43:=f43
          ·exact δa 5 f20.1 f43
          ·exact δh 5 f13 f6.1 f20.2 f3.2 f4.1 f43 hh7
          ·exact δh 18 f11.1 f43 f3.2 f4.1 hh0 hh7 hh3
          ·exact δf 20 f20.2 f43 f3.2 f4.1 hh0 hh7
          ·exact δj 1 f11.1 f13 f6.1 f43 f19.2 f3.2 f4.1 hh7 hh3
          ·exact δk 0 f11.1 f13 f6.1 f20.2 f43 f3.2 f4.1 hh0 hh7 hh3
          ·exact δf 3 f31.2 f43 hh8
          ·obtain hh10|hh10:=lt_or_ge τ 3
           ·exact δi 8 f20.2 f43 f3.2 f4.1 hh0 hh10 hh7 hh8
           ·obtain hh11|hh11:=lt_or_ge (τ/2) 2
            ·exact δb 5 f11.2 hh10 hh11
            ·exact δr 24 bad f9 f23 f46 f26 f10 f19.2 f4.2 f16 f11.1 hh11 hh5
         ·linarith only[bad,f10,f13,f15,f19,f3,f31,f33,f4,f9,hh0,hh7,hh8]
      ·obtain hh6|hh6:=lt_or_ge φ 2
       ·exact δl 29 bad f9 f10 f46 f5 f4.2 f13 f15 f19.2 hh6 hh5
       ·obtain hh7|hh7:=lt_or_ge (t+4*τ-y) 9
        ·exact δs 1 bad f9 f10 f16 hh7 f6.1 f19.2 hh6 f5 f13 f7 hh5
        ·obtain hh8|hh8:=lt_or_ge τ 3
         ·exact δm 4 bad f9 f10 f20.2 hh6 f5 f13 f15 f7 hh8 hh5
         ·obtain hh9|hh9:=lt_or_ge (τ/2) 2
          ·exact δb 5 f11.2 hh8 hh9
          ·obtain f17|f17|f17:=f17
           ·exact δb 10 f11.1 f17 hh9
           ·obtain hh11|hh11:=lt_or_ge (τ/2) 3
            ·exact δb 3 f11.2 f17 hh11
            ·obtain hh12|hh12:=lt_or_ge (ρ/2) 1
             ·obtain f23|f23|f23:=f23
              ·exact δa 5 f20.1 f23
              ·linarith only[bad,f10,f11,f12,f13,f16,f19,f23,f4,f46,f9,hh11,hh12]
              ·linarith only[bad,f10,f11,f12,f16,f19,f23,f26,f4,f46,f9,hh11,hh12]
             ·obtain hh13|hh13:=lt_or_ge ((a+y+ρ-2*τ)/2) (-4)
              ·obtain f43|f43|f43|f43|f43|f43|f43|f43:=f43
               ·exact δa 5 f20.1 f43
               ·exact δd 2 f13 f6.1 f20.2 f7 f43
               ·exact δc 17 f20.1 f26 f43 f7
               ·exact δd 11 f20.1 f26 f43 f20.2 f7
               ·exact δc 14 f43 hh7
               ·exact δh 4 f13 f26 f6.1 f43 f20.2 f7 f20.1
               ·exact δf 1 f31.2 f43 hh13
               ·obtain f23|f23|f23:=f23
                ·exact δa 5 f20.1 f23
                ·exact δr 19 bad f23 f46 f43 f16 f9 f10 f20.2 f5 f4.2 hh13 f13
                ·exact δr 7 bad f23 f26 f46 f43 f5 f16 f9 f10 f20.2 f13 hh13
              ·linarith only[bad,f10,f11,f12,f13,f16,f19,f31,f4,f46,f9,hh11,hh12,hh13]
           ·exact δm 0 bad f9 f10 f46 f17 f26 f19.2 f5 f4.2 f13 hh5
     ·obtain hh5|hh5:=lt_or_ge ρ 1
      ·obtain f23|f23|f23:=f23
       ·exact δa 5 f20.1 f23
       ·obtain f43|f43|f43|f43|f43|f43|f43|f43:=f43
        ·exact δa 5 f20.1 f43
        ·exact δd 2 f13 f6.1 f20.2 f7 f43
        ·exact δd 23 f11.1 f23 f43 hh5 hh3
        ·exact δf 28 f11.1 f23 f43 f20.2 hh5 hh3
        ·exact δi 16 f11.1 f23 f6.1 f43 f13 f19.2 hh5 hh3
        ·exact δi 15 f11.1 f23 f43 f6.1 f13 f20.2 hh5 hh3
        ·linarith only[bad,f10,f11,f13,f15,f19,f4,f43,f46,f6,f9,hh0,hh3]
        ·obtain hh8|hh8:=lt_or_ge (2*a+5*ρ-2*τ) 1
         ·exact δd 24 f11.1 f23 hh8 hh3 hh5
         ·obtain hh9|hh9:=lt_or_ge a 3
          ·exact δd 25 f11.1 f23 hh9 hh3 hh5
          ·obtain hh10|hh10:=lt_or_ge t 2
           ·exact δd 3 f13 f6.1 f20.2 hh9 hh10
           ·obtain f17|f17|f17:=f17
            ·exact δr 27 bad f9 f46 f6.2 f23 f10 f16 f17 f4.2 f19.2 hh0 hh10
            ·exact δr 13 bad f46 f6.1 f20.2 f9 f10 f23 f16 f17 f4.2 hh5 f13
            ·exact δs 5 bad f9 f10 f46 f17 f23 f6.2 f13 f19.2 f4.2 hh0 hh10
       ·obtain hh7|hh7:=lt_or_ge (a/2) 1
        ·exact δh 11 f11.1 f26 f3.1 f4.2 hh3 hh5 hh7
        ·obtain hh8|hh8:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
         ·obtain f43|f43|f43|f43|f43|f43|f43|f43:=f43
          ·exact δa 5 f20.1 f43
          ·exact δh 5 f13 f6.1 f20.2 f3.2 f4.1 f43 hh7
          ·exact δh 18 f11.1 f43 f3.2 f4.1 hh0 hh7 hh3
          ·exact δf 20 f20.2 f43 f3.2 f4.1 hh0 hh7
          ·exact δj 1 f11.1 f13 f6.1 f43 f19.2 f3.2 f4.1 hh7 hh3
          ·exact δk 0 f11.1 f13 f6.1 f20.2 f43 f3.2 f4.1 hh0 hh7 hh3
          ·linarith only[bad,f10,f13,f15,f19,f3,f4,f43,f46,f6,f9,hh0,hh7]
          ·obtain hh10|hh10:=lt_or_ge τ 3
           ·exact δi 8 f20.2 f43 f3.2 f4.1 hh0 hh10 hh7 hh8
           ·obtain hh11|hh11:=lt_or_ge (τ/2) 2
            ·exact δb 5 f11.2 hh10 hh11
            ·linarith only[bad,f10,f11,f16,f20,f23,f26,f4,f46,f6,f9,hh11,hh5]
         ·linarith only[bad,f10,f13,f15,f19,f3,f31,f33,f4,f9,hh0,hh7,hh8]
      ·obtain hh6|hh6:=lt_or_ge (((a+y+ρ-2*τ+t)/2+t)/2) 0
       ·obtain hh7|hh7:=lt_or_ge (t+4*τ-y) 8
        ·exact δs 4 bad f9 f10 f46 f16 hh7 f6.1 f19.2 f5 f13 f7 hh5
        ·obtain hh8|hh8:=lt_or_ge (2*a+5*ρ-2*τ) 1
         ·obtain hh9|hh9:=lt_or_ge τ 3
          ·exact δr 15 bad f46 f6.1 f20.2 f9 f10 f5 f13 f15 f7 hh9 hh5
          ·obtain hh10|hh10:=lt_or_ge (τ/2) 2
           ·exact δb 5 f11.2 hh9 hh10
           ·obtain f17|f17|f17:=f17
            ·exact δb 10 f11.1 f17 hh10
            ·obtain hh12|hh12:=lt_or_ge (τ/2) 3
             ·exact δb 3 f11.2 f17 hh12
             ·obtain hh13|hh13:=lt_or_ge (ρ/2) 1
              ·obtain f23|f23|f23:=f23
               ·exact δa 5 f20.1 f23
               ·linarith only[bad,f10,f11,f12,f13,f16,f20,f23,f4,f46,f6,f9,hh12,hh13]
               ·linarith only[bad,f10,f11,f12,f16,f20,f23,f26,f4,f46,f6,f9,hh12,hh13]
              ·obtain hh14|hh14:=lt_or_ge φ 4
               ·linarith only[bad,f10,f11,f13,f16,f19,f4,f46,f6,f9,hh12,hh14,hh5]
               ·obtain hh15|hh15:=lt_or_ge ((a+y+ρ-2*τ)/2) (-4)
                ·obtain f43|f43|f43|f43|f43|f43|f43|f43:=f43
                 ·exact δa 5 f20.1 f43
                 ·exact δd 2 f13 f6.1 f20.2 f7 f43
                 ·exact δc 17 f20.1 f26 f43 f7
                 ·exact δd 11 f20.1 f26 f43 f20.2 f7
                 ·exact δc 13 f43 hh7
                 ·exact δh 4 f13 f26 f6.1 f43 f20.2 f7 f20.1
                 ·exact δf 1 f31.2 f43 hh15
                 ·obtain hh17|hh17:=lt_or_ge (((a+y+ρ-2*τ+t)/2+t)/2) (-2)
                  ·obtain hh18|hh18:=lt_or_ge (t+4*τ-y) 26
                   ·exact δi 2 f13 f26 f6.1 hh18 f43 f20.2 f7 hh15
                   ·obtain f44|f44|f44|f44|f44|f44|f44|f44:=f44
                    ·exact δa 5 f20.1 f44
                    ·exact δd 2 f13 f6.1 f20.2 f7 f44
                    ·exact δc 17 f20.1 f26 f44 f7
                    ·exact δd 11 f20.1 f26 f44 f20.2 f7
                    ·exact δc 13 f44 hh7
                    ·exact δh 3 f13 f26 f6.1 f44 hh18 f20.2 f7
                    ·exact δj 0 f13 f35.2 f44 f6.1 f20.2 f38.2 f7 hh17
                    ·obtain hh20|hh20:=lt_or_ge (τ/2) 4
                     ·exact δh 6 f11.2 f26 f43 f7 f20.2 hh15 hh20
                     ·obtain f108|f108|f108:=f108
                      ·exact δb 7 f108 f11.1 hh20
                      ·obtain hh22|hh22:=lt_or_ge (τ/2) 5
                       ·exact δb 9 f108 f11.2 hh22
                       ·obtain hh23|hh23:=lt_or_ge ρ 4
                        ·obtain f23|f23|f23:=f23
                         ·exact δa 5 f20.1 f23
                         ·linarith only[bad,f10,f11,f13,f16,f20,f23,f4,f46,f6,f9,hh22,hh23]
                         ·linarith only[bad,f10,f11,f16,f20,f23,f26,f4,f46,f6,f9,hh22,hh23]
                        ·obtain hh24|hh24:=lt_or_ge (ρ/2) 2
                         ·exact δb 1 f12.2 hh23 hh24
                         ·obtain hh25|hh25:=lt_or_ge (2*a+5*ρ-2*τ) (-1)
                          ·exact δc 2 f26 hh25
                          ·obtain hh26|hh26:=lt_or_ge φ 8
                           ·exact δs 0 bad f9 f10 f16 f46 f6.1 f19.2 f5 f7 f13 hh26 hh23
                           ·obtain hh27|hh27:=lt_or_ge t 1
                            ·exact δr 22 bad f20.1 f16 hh25 f9 f10 hh26 f5 f6.1 f20.2 hh27 f13
                            ·exact δs 3 bad f9 f10 f46 f16 hh25 f6.2 f19.2 f4.2 hh23 hh27 f13
                      ·exact δl 24 bad f20.1 f26 f108 f9 f10 f20.2 hh14 f4.2 f13
                  ·obtain hh18|hh18:=lt_or_ge (t+4*τ-y) 27
                   ·linarith only[bad,f10,f16,f20,f26,f35,f38,f43,f46,f5,f6,f9,hh15,hh17,hh18]
                   ·obtain hh19|hh19:=lt_or_ge a 1
                    ·linarith only[bad,f10,f16,f19,f26,f35,f38,f43,f5,f6,f9,hh14,hh15,hh17,hh19]
                    ·obtain f23|f23|f23:=f23
                     ·exact δa 5 f20.1 f23
                     ·linarith only[bad,f10,f13,f16,f19,f23,f35,f38,f4,f43,f46,f6,f9,hh15,hh17]
                     ·obtain f108|f108|f108:=f108
                      ·exact δf 16 f108 f26 f43 hh19 f20.2 hh15
                      ·linarith only[bad,f10,f108,f16,f19,f23,f26,f35,f38,f4,f46,f6,f9,hh17]
                      ·exact δl 24 bad f20.1 f26 f108 f9 f10 f20.2 hh14 f4.2 f13
                ·obtain hh16|hh16:=lt_or_ge t 1
                 ·linarith only[bad,f10,f11,f13,f16,f19,f31,f4,f6,f9,hh12,hh14,hh15,hh16]
                 ·linarith only[bad,f10,f12,f13,f16,f19,f31,f4,f6,f9,hh13,hh14,hh15,hh16]
            ·obtain hh12|hh12:=lt_or_ge (a+y+ρ-2*τ) (-5)
             ·obtain f23|f23|f23:=f23
              ·exact δa 5 f20.1 f23
              ·exact δr 16 bad f46 f6.1 f20.2 f9 f10 f17 f23 f5 f4.2 hh5 f13
              ·exact δr 8 bad f23 f26 f46 f6.1 hh12 f5 f17 f9 f10 f20.2 f13
             ·linarith only[bad,f10,f11,f13,f17,f19,f46,f5,f6,f9,hh10,hh12,hh5]
         ·obtain hh9|hh9:=lt_or_ge (a+y+ρ-2*τ) (-2)
          ·obtain hh10|hh10:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
           ·obtain f43|f43|f43|f43|f43|f43|f43|f43:=f43
            ·exact δa 5 f20.1 f43
            ·exact δd 2 f13 f6.1 f20.2 f7 f43
            ·exact δr 20 bad f43 f46 f6.1 f5 hh8 f20.2 f9 f10 f13 f16 f20.1
            ·linarith only[bad,f10,f13,f16,f20,f31,f43,f46,f5,f6,f9,hh10,hh8]
            ·exact δc 13 f43 hh7
            ·linarith only[bad,f10,f13,f16,f20,f31,f43,f46,f5,f6,f9,hh10,hh8]
            ·exact δd 5 f43 hh9
            ·obtain f17|f17|f17:=f17
             ·exact δf 15 f17 hh8 f43 f7 f20.2 hh10
             ·exact δr 18 bad f46 f6.1 f20.2 f9 hh8 hh5 f10 f16 f17 f4.2 f13
             ·exact δr 17 bad f46 f6.1 f20.2 f9 f10 f17 hh8 f5 f4.2 hh5 f13
           ·exact δs 6 bad f9 f10 f33 f16 f31.1 f5 f7 f13 f19.2 hh10 hh5
          ·exact δr 21 bad f6.1 f46 hh7 f16 f5 hh9 f9 f10 f13 f19.2 hh5
       ·obtain f24|f24:=f24
        ·obtain f23|f23|f23:=f23
         ·exact δa 5 f20.1 f23
         ·linarith only[bad,f10,f13,f16,f19,f23,f35,f38,f4,f46,f6,f9,hh5,hh6]
         ·linarith only[bad,f10,f13,f16,f19,f23,f35,f38,f4,f46,f6,f9,hh5,hh6]
        ·linarith only[bad,f10,f13,f16,f19,f24,f35,f38,f4,f46,f6,f9,hh5,hh6]
   ·obtain f43|f43|f43|f43|f43|f43|f43|f43:=f43
    ·exact δa 5 f20.1 f43
    ·exact δd 2 f13 f6.1 f20.2 f7 f43
    ·exact δc 3 f14 f43 f7 f26.2
    ·exact δd 0 f14 f43 f20.2 f26.2 f7
    ·exact δf 14 f19.2 f26.1 f6.1 f43 f7 f26.2
    ·exact δh 0 f14 f43 f6.1 f20.2 f26.1 f26.2 f7
    ·exact δm 1 bad f9 f10 f34 f5 f15 f26.1 f43 f26.2 f19.2 hh0
    ·obtain f46|f46|f46|f46|f46|f46|f46|f46|f46:=f46
     ·exact δa 5 f20.1 f46
     ·exact δd 2 f13 f6.1 f20.2 f7 f46
     ·exact δc 3 f14 f46 f7 f26.2
     ·exact δd 0 f14 f46 f20.2 f26.2 f7
     ·exact δf 14 f19.2 f26.1 f6.1 f46 f7 f26.2
     ·exact δh 0 f14 f46 f6.1 f20.2 f26.1 f26.2 f7
     ·exact δs 7 bad f9 f10 f33 f43 f5 f15 f26.1 f46 f26.2 f19.2 hh0
     ·obtain hh5|hh5:=lt_or_ge ((a+y+ρ-2*τ+t)/2) 0
      ·obtain f44|f44|f44|f44|f44|f44|f44|f44:=f44
       ·exact δa 5 f20.1 f44
       ·exact δd 2 f13 f6.1 f20.2 f7 f44
       ·exact δc 3 f14 f44 f7 f26.2
       ·exact δd 0 f14 f44 f20.2 f26.2 f7
       ·exact δf 14 f19.2 f26.1 f6.1 f44 f7 f26.2
       ·exact δh 1 f14 f44 f6.1 f19.1 f26.1 f26.2 f7
       ·exact δr 10 bad f14 f46 f44 f9 f10 f6.2 f26.1 f5 f19.2 f4.2 f15
       ·obtain hh7|hh7:=lt_or_ge ρ 1
        ·exact δi 0 f14 f26.1 f6.1 f44 f20.2 hh5 hh7
        ·exact δl 28 bad f9 f10 f46 f16 f14 f19.2 f5 f26.1 f7 hh7
      ·linarith only[bad,f10,f14,f15,f16,f19,f26,f35,f46,f5,f6,f9,hh5]
     ·obtain hh5|hh5:=lt_or_ge τ 2
      ·exact δm 3 bad f9 f10 f20.2 f34 f5 f15 f26.1 f7 hh5 hh0
      ·obtain hh6|hh6:=lt_or_ge ρ 1
       ·exact δr 14 bad f46 f6.1 f20.2 f9 f10 f26.1 f14 hh5 f4.2 f15 hh6
       ·obtain f17|f17|f17:=f17
        ·exact δs 8 bad f9 f10 f33 f43 f20.2 f5 f16 f26.1 f17 f7 hh6
        ·exact δr 12 bad f46 f6.1 f20.2 f9 f10 f14 f16 f17 f5 f26.1 f7
        ·exact δr 23 bad f26.2 f33 f43 f14 f17 f9 f10 f20.2 f5 f26.1 f7
private theorem qIs {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:wdd j a ρ τ y t φ) (lev:j=0):
 0<=319600*((8*a+20*ρ-8*τ))+1443200*(H)+138272*(y)-1449624*(τ)+1450624*((wci 2 τ))+413600*(φ)+56791*(i)+224671*(m)-989188*((a%2))-280376*(if (1:ℤ)<= a then (1:ℤ) else 0)+0:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl
 have hp:=s.umi
 have floor0:=info.floor.first lev
 unfold zz at floor0
 have f3:0<=(a%2)-a+2*(a/2)/\0<=-((a%2)-a+2*(a/2)):=by omega
 have f4:0<=(a%2)/\0<=1-(a%2):=by omega
 have f5:0<= a-(a%2):=by clear*-ha;omega
 have f6:0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=by clear*-tt0;omega
 have f7:0<= a:=by clear*-ha;omega
 have f8:0<=τ:=by clear*-ht;omega
 have f9:0<= i:=by clear*-hn;omega
 have f10:0<= m:=by clear*-mn;omega
 have f11:0<=τ-2*(τ/2)/\0<=-(τ-2*(τ/2)):=by clear*-dv;omega
 have f13:0<= H:=by clear*-mh;omega
 have f14:0<=(8*a+20*ρ-8*τ):=by clear*-d;omega
 have f15:0<=(wci 2 τ):=by unfold wci ucQ;split_ifs<;>omega
 have f16:0<=(wci 2 τ)-τ+2:=by unfold wci ucQ;split_ifs<;>omega
 have f19:0<= y/\0<=1-y:=by clear*-hy;split_ifs at hy<;>omega
 have f20:0<=-τ/\0<=-y\/0<=τ-1/\0<= y-1:=by clear*-hy;split_ifs at hy<;>omega
 have f21:0<=-τ\/0<=(8*a+20*ρ-8*τ)+4*H-4*a+(-4)\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+3\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+5:=by clear*-hp;omega
 have f22:0<=τ-1\/0<=(8*a+20*ρ-8*τ)-a+0:=by clear*-pol;omega
 have f26:0<=-a/\0<=-(if (1:ℤ)<= a then (1:ℤ) else 0)\/0<= a-1/\0<=(if (1:ℤ)<= a then (1:ℤ) else 0)-1/\0<=1-(if (1:ℤ)<= a then (1:ℤ) else 0):=by split_ifs<;>omega
 have f27:0<=1-(if (1:ℤ)<= a then (1:ℤ) else 0):=by split_ifs<;>omega
 have f35:0<=((a+y+ρ-2*τ))-2*((a+y+ρ-2*τ)/2)/\0<=1-((a+y+ρ-2*τ))+2*((a+y+ρ-2*τ)/2):=by omega
 have f37:0<=φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2):=by clear*-floor0;omega
 have f38:0<=φ+1:=by clear*-floor0;omega
 have f47:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by
  clear*-info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.1
   simp only[zz,wd1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f49:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=φ+(a+y+ρ-2*τ)\/0<=4*φ+4*(a+y+ρ-2*τ)+4-(3*a+1)+1\/0<=4*φ+4*(a+y+ρ-2*τ)+4-(4*a+3*y+4*ρ+1)+1\/0<=2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y)\/0<=2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y+(a+y+ρ-2*τ))\/0<=2*φ+2*(a+y+ρ-2*τ)+2-t\/0<=2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear*-info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,wd1,wfi,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f50:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=φ+(a+y+ρ-2*τ)+1\/0<=2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear*-info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,wd1,wfi,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98:0<=(wci 2 τ):=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f111:0<=2*t-a-H-y/\0<= a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have f112:0<=τ:=by exact s.ht
 have f104:0<=3-τ\/0<=τ-5\/0<=(wci 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f108:0<=7-τ\/0<=τ-9\/0<=(wci 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 by_contra! zB
 have bad:0<=-1-(319600*((8*a+20*ρ-8*τ))+1443200*(H)+138272*(y)-1449624*(τ)+1450624*((wci 2 τ))+413600*(φ)+56791*(i)+224671*(m)-989188*((a%2))-280376*(if (1:ℤ)<= a then (1:ℤ) else 0)+0):=by clear*-zB;omega
 obtain f26|f26:=f26
 ·obtain hh1|hh1:=lt_or_ge φ 0
  ·obtain hh2|hh2:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
   ·obtain f20|f20:=f20
    ·exact δf 9 f14 f35.2 f7 f19.1 f20.1 hh2
    ·obtain f21|f21|f21|f21:=f21
     ·exact δa 5 f20.1 f21
     ·obtain f47|f47|f47|f47|f47|f47|f47|f47:=f47
      ·exact δa 5 f20.1 f47
      ·exact δd 28 f13 f6.1 f20.2 f7 f47
      ·exact δc 11 f14 f47 f7 f20.1
      ·exact δd 9 f14 f47 f20.1 f20.2 f7
      ·exact δi 7 f20.2 f21 f6.1 f47 f35.2 f7 hh2
      ·exact δi 6 f20.2 f21 f6.1 f35.2 f47 f7 hh2
      ·exact δf 3 f35.2 f47 hh2
      ·exact δh 10 f37 f47 hh1
     ·linarith only[bad,f10,f13,f15,f20,f21,f26,f35,f38,f4,f7,f9,hh2]
     ·exact δf 18 f20.2 f21 f35.2 f7 hh2
   ·obtain f20|f20:=f20
    ·linarith only[bad,f10,f13,f15,f20,f26,f37,f4,f8,f9,hh1,hh2]
    ·linarith only[bad,f10,f13,f15,f19,f20,f26,f35,f38,f4,f9,hh2]
  ·obtain f20|f20:=f20
   ·exact δw 19 bad f9 f10 f19.1 f14 f26.2 hh1 f5 f26.1 f13 f15 f20.1
   ·obtain f21|f21|f21|f21:=f21
    ·exact δa 5 f20.1 f21
    ·obtain hh4|hh4:=lt_or_ge (τ/2) 1
     ·exact δb 2 f11.2 f20.1 hh4
     ·obtain f50|f50|f50|f50|f50|f50|f50|f50|f50:=f50
      ·exact δa 5 f20.1 f50
      ·exact δd 28 f13 f6.1 f20.2 f7 f50
      ·exact δd 15 f11.1 f14 f50 f7 hh4
      ·exact δf 23 f11.1 f14 f50 f20.2 f7 hh4
      ·exact δh 19 f11.1 f13 f6.1 f50 f19.2 f7 hh4
      ·exact δi 10 f11.1 f21 f50 f6.1 f13 f20.2 f7 hh4
      ·linarith only[bad,f10,f11,f13,f15,f19,f26,f4,f50,f9,hh1,hh4]
      ·obtain hh6|hh6:=lt_or_ge φ 2
       ·obtain hh7|hh7:=lt_or_ge t 1
        ·exact δd 29 f13 f6.1 f20.2 f7 hh7
        ·linarith only[bad,f10,f11,f15,f19,f26,f5,f50,f6,f9,hh4,hh6,hh7]
       ·obtain hh7|hh7:=lt_or_ge ρ 1
        ·exact δd 13 f11.1 f14 f26.1 hh4 hh7
        ·obtain hh8|hh8:=lt_or_ge t 1
         ·exact δd 29 f13 f6.1 f20.2 f7 hh8
         ·obtain hh9|hh9:=lt_or_ge (2*a+5*ρ-2*τ) 1
          ·obtain hh10|hh10:=lt_or_ge τ 3
           ·linarith only[bad,f10,f15,f19,f26,f5,f6,f7,f9,hh10,hh6,hh7,hh8]
           ·obtain hh11|hh11:=lt_or_ge (τ/2) 2
            ·exact δb 5 f11.2 hh10 hh11
            ·linarith only[bad,f10,f11,f14,f16,f19,f26,f5,f50,f6,f9,hh11,hh8]
          ·have divided:τ % 4=0\/τ % 4=2:=by clear*-dv;omega
           rcases divided with zP|zP
           ·by_cases hExc:1<= a
            ·have w60:(if 1<= a then (1:ℤ) else 0)<=(0:ℤ):=by clear*-f26 zP dv ht hExc;omega
             have w84: -(if 1<= a then (1:ℤ) else 0)<=(-1:ℤ):=by clear*-zP dv ht hExc;omega
             exact δa 6 w60 w84
            ·have zL:1567612*a+6392000*ρ-4006424*τ+1443200*H+138272*y+1450624*(wci 2 τ)+413600*φ+56791*i+224671*m+1978376*((a)/2)-280376*(if 1<= a then (1:ℤ) else 0) < 0:=by clear*-zB;omega
             have w2: -m<=(0:ℤ):=by clear*-mn zP dv ht hExc;omega
             have w3: -i<=(0:ℤ):=by clear*-hn zP dv ht hExc;omega
             have w4:2*t-a-H-y<=(0:ℤ):=by clear*-tt0 zP dv ht hExc;omega
             have w23: -2*((a)/2)<=(0:ℤ):=by clear*-f5 zP dv ht hExc;omega
             have w39:y-1<=(0:ℤ):=by clear*-f19 zP dv ht hExc;omega
             have w59:a<=(0:ℤ):=by clear*-f26 zP dv ht hExc;omega
             have w60:(if 1<= a then (1:ℤ) else 0)<=(0:ℤ):=by clear*-f26 zP dv ht hExc;omega
             have w67: -φ+2<=(0:ℤ):=by clear*-hh6 zP dv ht hExc;omega
             have w68: -ρ+1<=(0:ℤ):=by clear*-hh7 zP dv ht hExc;omega
             have w69: -t+1<=(0:ℤ):=by clear*-hh8 zP dv ht hExc;omega
             have w70: -2*a-5*ρ+2*τ+1<=(0:ℤ):=by clear*-hh9 zP dv ht hExc;omega
             have w82: -(wci 2 τ)+τ<=(0:ℤ):=by clear*-zP dv ht hExc;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
             linarith only[w2,w3,w4,w23,w39,w59,w60,w67,w68,w69,w70,w82,zL]
           ·by_cases hExc:1<= a
            ·have w60:(if 1<= a then (1:ℤ) else 0)<=(0:ℤ):=by clear*-f26 zP dv ht hExc;omega
             have w84: -(if 1<= a then (1:ℤ) else 0)<=(-1:ℤ):=by clear*-zP dv ht hExc;omega
             exact δa 6 w60 w84
            ·have zL:1567612*a+6392000*ρ-4006424*τ+1443200*H+138272*y+1450624*(wci 2 τ)+413600*φ+56791*i+224671*m+1978376*((a)/2)-280376*(if 1<= a then (1:ℤ) else 0) < 0:=by clear*-zB;omega
             have w2: -m<=(0:ℤ):=by clear*-mn zP dv ht hExc;omega
             have w3: -i<=(0:ℤ):=by clear*-hn zP dv ht hExc;omega
             have w4:2*t-a-H-y<=(0:ℤ):=by clear*-tt0 zP dv ht hExc;omega
             have w23: -2*((a)/2)<=(0:ℤ):=by clear*-f5 zP dv ht hExc;omega
             have w37: -(wci 2 τ)+τ-2<=(0:ℤ):=by clear*-f16 zP dv ht hExc;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
             have w39:y-1<=(0:ℤ):=by clear*-f19 zP dv ht hExc;omega
             have w59:a<=(0:ℤ):=by clear*-f26 zP dv ht hExc;omega
             have w60:(if 1<= a then (1:ℤ) else 0)<=(0:ℤ):=by clear*-f26 zP dv ht hExc;omega
             have w67: -φ+2<=(0:ℤ):=by clear*-hh6 zP dv ht hExc;omega
             have w68: -ρ+1<=(0:ℤ):=by clear*-hh7 zP dv ht hExc;omega
             have w69: -t+1<=(0:ℤ):=by clear*-hh8 zP dv ht hExc;omega
             have w70: -2*a-5*ρ+2*τ+1<=(0:ℤ):=by clear*-hh9 zP dv ht hExc;omega
             linarith only[w2,w3,w4,w23,w37,w39,w59,w60,w67,w68,w69,w70,zL]
      ·obtain hh6|hh6:=lt_or_ge φ 1
       ·linarith only[bad,f10,f11,f13,f15,f19,f26,f4,f50,f6,f9,hh4,hh6]
       ·obtain hh7|hh7:=lt_or_ge ρ 1
        ·exact δd 13 f11.1 f14 f26.1 hh4 hh7
        ·obtain hh8|hh8:=lt_or_ge t 1
         ·exact δd 29 f13 f6.1 f20.2 f7 hh8
         ·obtain hh9|hh9:=lt_or_ge (t+4*τ-y) 9
          ·linarith only[bad,f10,f16,f19,f26,f5,f6,f7,f9,hh6,hh7,hh8,hh9]
          ·obtain hh10|hh10:=lt_or_ge (a+y+ρ-2*τ) (-2)
           ·obtain hh11|hh11:=lt_or_ge τ 3
            ·linarith only[bad,f10,f15,f19,f26,f5,f6,f7,f9,hh11,hh6,hh7,hh8]
            ·obtain hh12|hh12:=lt_or_ge (τ/2) 2
             ·exact δb 5 f11.2 hh11 hh12
             ·obtain f104|f104|f104:=f104
              ·exact δb 6 f104 f11.1 hh12
              ·obtain hh14|hh14:=lt_or_ge (τ/2) 3
               ·exact δb 8 f104 f11.2 hh14
               ·linarith only[bad,f10,f11,f14,f16,f19,f26,f5,f50,f6,f9,hh14,hh8]
              ·have divided:τ % 4=0\/τ % 4=2:=by clear*-dv;omega
               rcases divided with zP|zP
               ·by_cases hExc:1<= a
                ·have w60:(if 1<= a then (1:ℤ) else 0)<=(0:ℤ):=by clear*-f26 zP dv ht hExc;omega
                 have w88: -(if 1<= a then (1:ℤ) else 0)<=(-1:ℤ):=by clear*-zP dv ht hExc;omega
                 exact δa 6 w60 w88
                ·have zL:1567612*a+6392000*ρ-4006424*τ+1443200*H+138272*y+1450624*(wci 2 τ)+413600*φ+56791*i+224671*m+1978376*((a)/2)-280376*(if 1<= a then (1:ℤ) else 0) < 0:=by clear*-zB;omega
                 have w2: -m<=(0:ℤ):=by clear*-mn zP dv ht hExc;omega
                 have w3: -i<=(0:ℤ):=by clear*-hn zP dv ht hExc;omega
                 have w4:2*t-a-H-y<=(0:ℤ):=by clear*-tt0 zP dv ht hExc;omega
                 have w23: -2*((a)/2)<=(0:ℤ):=by clear*-f5 zP dv ht hExc;omega
                 have w31: -τ+2*((τ)/2)<=(0:ℤ):=by clear*-f11 zP dv ht hExc;omega
                 have w39:y-1<=(0:ℤ):=by clear*-f19 zP dv ht hExc;omega
                 have w59:a<=(0:ℤ):=by clear*-f26 zP dv ht hExc;omega
                 have w60:(if 1<= a then (1:ℤ) else 0)<=(0:ℤ):=by clear*-f26 zP dv ht hExc;omega
                 have w64: -4*a-20*ρ+8*τ-4*H+4<=(0:ℤ):=by clear*-f21 zP dv ht hExc;omega
                 have w66: -2*φ-a-y-ρ+2*τ+t-2<=(0:ℤ):=by clear*-f50 zP dv ht hExc;omega
                 have w69: -t+1<=(0:ℤ):=by clear*-hh8 zP dv ht hExc;omega
                 have w73: -((τ)/2)+2<=(0:ℤ):=by clear*-hh12 zP dv ht hExc;omega
                 have w74: -(wci 2 τ)+τ<=(0:ℤ):=by clear*-f104 zP dv ht hExc;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                 linarith only[w2,w3,w4,w23,w31,w39,w59,w60,w64,w66,w69,w73,w74,zL]
               ·by_cases hExc:1<= a
                ·have w74: -(wci 2 τ)+τ<=(0:ℤ):=by clear*-f104 zP dv ht hExc;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                 have w85:(wci 2 τ)-τ<=(-2:ℤ):=by clear*-zP dv ht hExc;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                 exact δb 0 w74 w85
                ·have w74: -(wci 2 τ)+τ<=(0:ℤ):=by clear*-f104 zP dv ht hExc;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                 have w85:(wci 2 τ)-τ<=(-2:ℤ):=by clear*-zP dv ht hExc;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                 exact δb 0 w74 w85
           ·linarith only[bad,f10,f16,f19,f26,f5,f6,f9,hh10,hh6,hh8,hh9]
    ·exact δw 16 bad f9 f10 f20.2 f21 f26.2 f7 hh1 f4.2 f15 f13 f20.1
    ·exact δw 14 bad f9 f10 f20.2 f21 f26.2 hh1 f4.2 f7 f13 f15 f20.1
 ·obtain hh1|hh1:=lt_or_ge t 1
  ·exact δe 2 f13 f6.1 f19.1 f26.1 hh1
  ·obtain f20|f20:=f20
   ·obtain f22|f22:=f22
    ·exact δa 0 f20.1 f22
    ·obtain hh4|hh4:=lt_or_ge ρ 0
     ·obtain hh5|hh5:=lt_or_ge t 2
      ·exact δh 22 f13 f14 f6.1 f19.1 f8 hh4 hh5
      ·obtain hh6|hh6:=lt_or_ge H 1
       ·obtain hh7|hh7:=lt_or_ge (a/2) 2
        ·exact δh 9 f20.2 f6.2 f3.1 f4.2 hh6 hh5 hh7
        ·obtain hh8|hh8:=lt_or_ge t 3
         ·linarith only[bad,f10,f13,f15,f19,f20,f22,f27,f3,f38,f6,f9,hh7,hh8]
         ·linarith only[bad,f10,f13,f15,f20,f22,f27,f38,f4,f6,f9,hh8]
       ·linarith only[bad,f10,f15,f20,f22,f27,f38,f4,f6,f9,hh5,hh6]
     ·exact δw 20 bad f9 f10 f19.1 f27 f38 f4.2 f13 f15 f20.1 f26.1 hh4
   ·obtain f21|f21|f21|f21:=f21
    ·exact δa 5 f20.1 f21
    ·obtain f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49:=f49
     ·exact δa 5 f20.1 f49
     ·exact δa 4 f49 hh1
     ·exact δw 13 bad f9 f10 f20.2 f21 f27 f38 f4.2 f49 f15 f26.1 f20.1
     ·exact δd 8 f14 f49 f20.1 f20.2 f26.1
     ·exact δg 3 f13 f19.2 f6.1 f26.1 f49 f20.1
     ·exact δh 21 f13 f21 f6.1 f49 f20.2 f26.1 f20.1
     ·obtain hh5|hh5:=lt_or_ge (τ/2) 1
      ·exact δb 2 f11.2 f20.1 hh5
      ·obtain hh6|hh6:=lt_or_ge (a%2) 1
       ·exact δw 11 bad f9 f10 f49 f21 f13 f19.2 f27 f16 f15 f26.1 hh6
       ·obtain hh7|hh7:=lt_or_ge ρ 1
        ·linarith only[bad,f10,f11,f14,f15,f19,f21,f27,f4,f49,f9,hh5,hh7]
        ·obtain hh8|hh8:=lt_or_ge (t+4*τ-y) 9
         ·linarith only[bad,f10,f13,f16,f19,f26,f27,f4,f49,f9,hh1,hh7,hh8]
         ·obtain hh9|hh9:=lt_or_ge φ 2
          ·exact δw 12 bad f9 f10 f27 f49 f26.1 f4.2 f13 f15 f19.2 hh9 hh7
          ·obtain hh10|hh10:=lt_or_ge (a+y+ρ-2*τ) (-1)
           ·obtain hh11|hh11:=lt_or_ge τ 3
            ·exact δw 18 bad f9 f10 f20.2 f27 hh9 f4.2 f13 f15 f26.1 hh11 hh7
            ·obtain hh12|hh12:=lt_or_ge (τ/2) 2
             ·exact δb 5 f11.2 hh11 hh12
             ·linarith only[bad,f10,f11,f13,f16,f19,f21,f26,f27,f4,f49,f9,hh12]
           ·linarith only[bad,f10,f13,f16,f19,f27,f4,f6,f9,hh10,hh7,hh8,hh9]
     ·obtain hh5|hh5:=lt_or_ge (τ/2) 1
      ·exact δb 2 f11.2 f20.1 hh5
      ·obtain hh6|hh6:=lt_or_ge (a%2) 1
       ·obtain hh7|hh7:=lt_or_ge (a/2) 1
        ·exact δc 18 f26.1 f3.1 hh6 hh7
        ·linarith only[bad,f10,f13,f16,f20,f21,f27,f3,f38,f4,f9,hh7]
       ·obtain hh7|hh7:=lt_or_ge ρ 1
        ·linarith only[bad,f10,f11,f14,f15,f19,f21,f27,f4,f49,f9,hh5,hh7]
        ·obtain hh8|hh8:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
         ·obtain f47|f47|f47|f47|f47|f47|f47|f47:=f47
          ·exact δa 5 f20.1 f47
          ·exact δa 4 f47 hh1
          ·exact δw 9 bad f9 f49 f10 f19.2 f27 f16 f47 f4.2 f13 f26.1 hh7
          ·exact δc 19 f20.2 f47 f26.1 hh7
          ·linarith only[bad,f10,f13,f16,f19,f26,f27,f4,f47,f49,f9,hh1,hh7]
          ·linarith only[bad,f10,f13,f16,f19,f26,f27,f4,f47,f49,f9,hh1,hh7]
          ·exact δw 10 bad f9 f49 f10 f27 f4.2 f16 f47 f13 f19.2 f26.1 hh7
          ·obtain hh10|hh10:=lt_or_ge τ 3
           ·exact δf 19 f20.2 f47 f26.1 hh7 hh10 hh8
           ·obtain hh11|hh11:=lt_or_ge (τ/2) 2
            ·exact δb 5 f11.2 hh10 hh11
            ·linarith only[bad,f10,f11,f13,f16,f19,f21,f26,f27,f4,f49,f9,hh11]
         ·linarith only[bad,f10,f11,f13,f15,f19,f27,f35,f38,f4,f9,hh5,hh7,hh8]
     ·obtain hh5|hh5:=lt_or_ge τ 2
      ·exact δw 6 bad f49 f20.2 f9 f10 f21 f13 f27 f4.2 hh5 f15 f26.1
      ·obtain hh6|hh6:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
       ·obtain f47|f47|f47|f47|f47|f47|f47|f47:=f47
        ·exact δa 5 f20.1 f47
        ·exact δa 4 f47 hh1
        ·exact δc 10 f14 f47 f26.1 hh5
        ·exact δd 10 f14 f47 f20.2 f26.1 hh5
        ·exact δg 2 f13 f19.2 f6.1 f26.1 f47 hh5
        ·exact δh 20 f13 f21 f6.1 f47 f20.2 f26.1 hh5
        ·exact δf 3 f35.2 f47 hh6
        ·linarith only[bad,f10,f13,f16,f20,f21,f26,f27,f4,f47,f49,f9,hh6]
       ·linarith only[bad,f10,f13,f15,f19,f21,f27,f35,f37,f4,f9,hh5,hh6]
     ·linarith only[bad,f10,f13,f15,f19,f20,f21,f26,f27,f4,f49,f6,f9]
     ·linarith only[bad,f10,f13,f15,f16,f19,f21,f26,f27,f4,f49,f6,f9]
     ·obtain hh5|hh5:=lt_or_ge (τ/2) 1
      ·exact δb 2 f11.2 f20.1 hh5
      ·obtain hh6|hh6:=lt_or_ge (a%2) 1
       ·obtain hh7|hh7:=lt_or_ge (a/2) 1
        ·exact δc 18 f26.1 f3.1 hh6 hh7
        ·linarith only[bad,f10,f13,f16,f20,f21,f27,f3,f38,f4,f9,hh7]
       ·obtain hh7|hh7:=lt_or_ge ρ 1
        ·linarith only[bad,f10,f11,f14,f15,f19,f21,f27,f4,f49,f6,f9,hh5,hh7]
        ·obtain hh8|hh8:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
         ·obtain f47|f47|f47|f47|f47|f47|f47|f47:=f47
          ·exact δa 5 f20.1 f47
          ·exact δa 4 f47 hh1
          ·linarith only[bad,f10,f13,f16,f19,f26,f27,f4,f47,f49,f9,hh1,hh7]
          ·exact δc 19 f20.2 f47 f26.1 hh7
          ·linarith only[bad,f10,f13,f16,f19,f26,f27,f4,f47,f49,f9,hh1,hh7]
          ·linarith only[bad,f10,f13,f16,f19,f26,f27,f4,f47,f49,f9,hh1,hh7]
          ·linarith only[bad,f10,f13,f16,f19,f26,f27,f4,f47,f49,f9,hh1,hh7]
          ·obtain hh10|hh10:=lt_or_ge τ 3
           ·exact δf 19 f20.2 f47 f26.1 hh7 hh10 hh8
           ·obtain hh11|hh11:=lt_or_ge (τ/2) 2
            ·exact δb 5 f11.2 hh10 hh11
            ·linarith only[bad,f10,f11,f13,f16,f19,f21,f26,f27,f4,f49,f6,f9,hh11]
         ·linarith only[bad,f10,f11,f13,f15,f19,f27,f35,f38,f4,f9,hh5,hh7,hh8]
     ·obtain hh5|hh5:=lt_or_ge (τ/2) 1
      ·exact δb 2 f11.2 f20.1 hh5
      ·obtain hh6|hh6:=lt_or_ge (a/2) 1
       ·obtain hh7|hh7:=lt_or_ge ρ 1
        ·exact δh 13 f11.1 f14 f3.1 f4.2 hh5 hh6 hh7
        ·obtain hh8|hh8:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
         ·obtain f47|f47|f47|f47|f47|f47|f47|f47:=f47
          ·exact δa 5 f20.1 f47
          ·exact δa 4 f47 hh1
          ·exact δd 26 f11.1 f47 f26.1 hh7 hh5
          ·exact δc 19 f20.2 f47 f26.1 hh7
          ·exact δd 20 f11.1 f47 f19.2 hh1 hh5
          ·exact δh 15 f11.1 f47 f26.1 hh1 hh7 hh5
          ·linarith only[bad,f10,f11,f13,f15,f19,f27,f4,f47,f49,f9,hh1,hh5,hh7]
          ·obtain hh10|hh10:=lt_or_ge τ 3
           ·exact δf 19 f20.2 f47 f26.1 hh7 hh10 hh8
           ·obtain hh11|hh11:=lt_or_ge (τ/2) 2
            ·exact δb 5 f11.2 hh10 hh11
            ·obtain f104|f104|f104:=f104
             ·exact δb 6 f104 f11.1 hh11
             ·obtain hh13|hh13:=lt_or_ge (τ/2) 3
              ·exact δb 8 f104 f11.2 hh13
              ·obtain hh14|hh14:=lt_or_ge φ 4
               ·linarith only[bad,f10,f11,f13,f16,f19,f27,f4,f49,f6,f9,hh13,hh14,hh7]
               ·exact δw 7 bad f20.1 f21 f16 f9 f10 f13 f20.2 f27 hh14 f4.2 f26.1
             ·exact δw 8 bad f20.1 f21 f104 f9 f10 f13 f20.2 f27 f38 f4.2 f26.1
         ·linarith only[bad,f10,f11,f13,f15,f19,f27,f35,f38,f4,f9,hh5,hh7,hh8]
       ·linarith only[bad,f10,f13,f16,f20,f21,f27,f3,f38,f4,f9,hh6]
    ·exact δw 17 bad f9 f10 f20.2 f21 f26.1 f27 f38 f4.2 f15 f13 f20.1
    ·exact δw 15 bad f9 f10 f20.2 f21 f27 f38 f26.1 f4.2 f13 f15 f20.1
private theorem qSs {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:wdd j a ρ τ y t φ) (lev:j=0):
 0<=319600*((8*a+20*ρ-8*τ))+1443200*(H)+138272*(y)-1449624*(τ)+1450624*((wci 2 τ))+413600*(φ)+56791*(i)+224671*(m)-989188*((a%2))-3936928:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have floor0:=info.floor.first lev
 unfold zz at floor0
 have f4:0<=(a%2)/\0<=1-(a%2):=by omega
 have f6:0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=by clear*-tt0;omega
 have f9:0<= i:=by clear*-hn;omega
 have f10:0<= m:=by clear*-mn;omega
 have f11:0<=τ-2*(τ/2)/\0<=-(τ-2*(τ/2)):=by clear*-dv;omega
 have f13:0<= H:=by clear*-mh;omega
 have f14:0<=(8*a+20*ρ-8*τ)-16:=by clear*-d;omega
 have f15:0<=(wci 2 τ):=by unfold wci ucQ;split_ifs<;>omega
 have f16:0<=(wci 2 τ)-τ+2:=by unfold wci ucQ;split_ifs<;>omega
 have f19:0<= y/\0<=1-y:=by clear*-hy;split_ifs at hy<;>omega
 have f20:0<=-τ/\0<=-y\/0<=τ-1/\0<= y-1:=by clear*-hy;split_ifs at hy<;>omega
 have f22:0<= a-1/\0<=-(a-1):=by clear*-sim;omega
 have f26:0<=φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2):=by clear*-floor0;omega
 have f27:0<=φ+1:=by clear*-floor0;omega
 have f36:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by
  clear*-info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.1
   simp only[zz,wd1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f38:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=φ+(a+y+ρ-2*τ)\/0<=4*φ+4*(a+y+ρ-2*τ)+4-(3*a+1)+1\/0<=4*φ+4*(a+y+ρ-2*τ)+4-(4*a+3*y+4*ρ+1)+1\/0<=2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y)\/0<=2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y+(a+y+ρ-2*τ))\/0<=2*φ+2*(a+y+ρ-2*τ)+2-t\/0<=2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear*-info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,wd1,wfi,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98:0<=(wci 2 τ):=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f111:0<=2*t-a-H-y/\0<= a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have f112:0<=τ:=by exact s.ht
 have f118:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2):=by omega
 have f115:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by
  have ha0:=s.ha
  clear*-info ha0
  by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.1
   unfold zz at law;omega
  unfold uiu ufA at eq;omega
 have f104:0<=3-τ\/0<=τ-5\/0<=(wci 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f108:0<=7-τ\/0<=τ-9\/0<=(wci 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 by_contra! zB
 have bad:0<=-1-(319600*((8*a+20*ρ-8*τ))+1443200*(H)+138272*(y)-1449624*(τ)+1450624*((wci 2 τ))+413600*(φ)+56791*(i)+224671*(m)-989188*((a%2))-3936928):=by clear*-zB;omega
 exact _go 120 (_B 6 (_B 3 (_B 1 (_L (a%2)) (_B 2 (_L (t)) (_L (a)))) (_B 4 (_L (H)) (_B 5 (_L (y)) (_L (i))))) (_B 9 (_B 7 (_L (m)) (_B 8 (_L (τ)) (_L (τ/2)))) (_B 11 (_B 10 (_L (ρ)) (_L (((wci 2 τ))))) (_B 12 (_L (φ)) (_L ((a+y+ρ-2*τ)/2)))))) (_B 17 (_B 8 (_B 4 (_B 2 (_B 1 (_L (_p _v0)) (_L (_p (_s (_n 1) _v0)))) (_B 3 (_L (_p (_s (_s (_s (_m 2 _v1) _v2) _v3) _v4))) (_L (_p (_g (_s (_s (_s (_m 2 _v1) _v2) _v3) _v4)))))) (_B 6 (_B 5 (_L (_p _v5)) (_L (_p _v6))) (_B 7 (_L (_p (_s _v7 (_m 2 _v8)))) (_L (_p (_g (_s _v7 (_m 2 _v8)))))))) (_B 12 (_B 10 (_B 9 (_L (_p _v3)) (_L (_p (_s (_s (_a (_m 8 _v2) (_m 20 _v9)) (_m 8 _v7)) (_n 16))))) (_B 11 (_L (_p _v10)) (_L (_p (_a (_s _v10 _v7) (_n 2)))))) (_B 14 (_B 13 (_L (_p _v4)) (_L (_p (_s (_n 1) _v4)))) (_B 15 (_L (_al (_bo (_p (_g _v7)) (_p (_g _v4))) (_bo (_p (_s _v7 (_n 1))) (_p (_s _v4 (_n 1)))))) (_B 16 (_L (_p (_s _v2 (_n 1)))) (_L (_p (_g (_s _v2 (_n 1)))))))))) (_B 26 (_B 21 (_B 19 (_B 18 (_L (_p (_s (_a _v11 (_s (_a (_a _v2 _v4) _v9) (_m 2 _v7))) (_m 2 _v12)))) (_L (_p (_a _v11 (_n 1))))) (_B 20 (_L (_al (_p (_g _v7)) (_al (_p (_s (_g _v1) (_n 1))) (_al (_p (_s (_s (_s (_n 1) _v2) _v9) (_m 6 _v7))) (_al (_p (_s (_g (_a (_a (_a (_m 4 _v2) (_m 3 _v4)) (_m 4 _v9)) (_n 1))) (_n 1))) (_al (_p (_s (_g (_s (_a _v1 (_m 4 _v7)) _v4)) (_n 1))) (_al (_p (_s (_g (_a (_s (_a _v1 (_m 4 _v7)) _v4) (_s (_a (_a _v2 _v4) _v9) (_m 2 _v7)))) (_n 1))) (_al (_p (_s (_a (_a _v2 _v4) _v9) (_m 2 _v7))) (_p (_s (_m 2 _v12) (_s (_a (_a _v2 _v4) _v9) (_m 2 _v7)))))))))))) (_L (_al (_p (_g _v7)) (_al (_p (_s (_g _v1) (_n 1))) (_al (_p (_s (_s (_s (_n 1) _v2) _v9) (_m 6 _v7))) (_al (_p (_s (_g (_a (_a (_a (_m 4 _v2) (_m 3 _v4)) (_m 4 _v9)) (_n 1))) (_n 1))) (_al (_p (_s (_g (_s (_a _v1 (_m 4 _v7)) _v4)) (_n 1))) (_al (_p (_s (_g (_a (_s (_a _v1 (_m 4 _v7)) _v4) (_s (_a (_a _v2 _v4) _v9) (_m 2 _v7)))) (_n 1))) (_al (_p (_a _v11 (_s (_a (_a _v2 _v4) _v9) (_m 2 _v7)))) (_al (_p (_a (_s (_a (_a (_m 4 _v11) (_m 4 (_s (_a (_a _v2 _v4) _v9) (_m 2 _v7)))) (_n 4)) (_a (_m 3 _v2) (_n 1))) (_n 1))) (_al (_p (_a (_s (_a (_a (_m 4 _v11) (_m 4 (_s (_a (_a _v2 _v4) _v9) (_m 2 _v7)))) (_n 4)) (_a (_a (_a (_m 4 _v2) (_m 3 _v4)) (_m 4 _v9)) (_n 1))) (_n 1))) (_al (_p (_s (_a (_a (_m 2 _v11) (_m 2 (_s (_a (_a _v2 _v4) _v9) (_m 2 _v7)))) (_n 2)) (_s (_a _v1 (_m 4 _v7)) _v4))) (_al (_p (_s (_a (_a (_m 2 _v11) (_m 2 (_s (_a (_a _v2 _v4) _v9) (_m 2 _v7)))) (_n 2)) (_a (_s (_a _v1 (_m 4 _v7)) _v4) (_s (_a (_a _v2 _v4) _v9) (_m 2 _v7))))) (_al (_p (_s (_a (_a (_m 2 _v11) (_m 2 (_s (_a (_a _v2 _v4) _v9) (_m 2 _v7)))) (_n 2)) _v1)) (_p (_s (_a (_a (_m 2 _v11) (_s (_a (_a _v2 _v4) _v9) (_m 2 _v7))) (_n 2)) _v1))))))))))))))))) (_B 23 (_B 22 (_L (_p (_s (_s (_a (_a _v2 _v4) _v9) (_m 2 _v7)) (_m 2 _v12)))) (_L (_al (_p (_s (_n 3) _v7)) (_al (_p (_s _v7 (_n 5))) (_p (_s _v10 _v7)))))) (_B 24 (_L (_al (_p (_s (_n 7) _v7)) (_al (_p (_s _v7 (_n 9))) (_p (_s _v10 _v7))))) (_B 25 (_L (_p (_s (_g (_n 1)) (_s (_s (_a (_a (_a (_a (_s (_a (_a (_m 319600 (_s (_a (_m 8 _v2) (_m 20 _v9)) (_m 8 _v7))) (_m 1443200 _v3)) (_m 138272 _v4)) (_m 1449624 _v7)) (_m 1450624 _v10)) (_m 413600 _v11)) (_m 56791 _v5)) (_m 224671 _v6)) (_m 989188 _v0)) (_n 3936928))))) (_L _0))))) (_B 30 (_B 28 (_B 27 (_L _0) (_L _0)) (_B 29 (_L _0) (_L _0))) (_B 32 (_B 31 (_L _0) (_L _0)) (_B 33 (_L _0) (_B 34 (_L _0) (_L _0))))))) (_E _v1 0 (_V 5 0x2190102010f010c0108) (_J 14 (_V 12 0xb02c00399ddd70a105816003830f18040e04193e803921605800e404fa58039a161e980e38588a0038a04e0700e240db67c3850118) (_E _v8 0 (_V 3 0x21b010e0107) (_E _v12 (-1) (_J 19 (_Z 14 19) (_J 19 (_Z 19 25) (_J 19 (_V 5 0x40029b14130c0f01098006) (_J 19 (_V 6 0x101b05130c0f0f1a01090806) (_J 19 (_V 5 0x81b01190113010d0406) (_J 19 (_V 6 0x601b141914130c0f01093006) (_J 19 (_V 12 0x42f7b4049bddd70a103c60103816188c00e4c193e803923a85400e417db28038d1622800e2858160038885ef680e180db67c3850118) (_J 20 (_Z 14 20) (_J 20 (_Z 20 25) (_J 20 (_V 4 0x14140c0f800e0109) (_J 20 (_V 5 0x5140c0f0f1a080e0109) (_J 20 (_V 7 0x281c1419141414130c0f300e0109) (_J 20 (_V 5 0x141914140c0f300e0109) (_J 20 (_E _v9 1 (_V 5 0x141d101b081001090806) (_J 22 (_V 11 0x5b39200e77775c2840f18040e04193e8039420b3e00e3c10ce0038d1622800e2c5816003881a60580e580db67c3850118) (_J 22 (_E _v8 2 (_V 3 0x21e01070116) (_V 12 0x50e74039eddd70a103c6010381064fa00e500f25803900433800e34588a0038b048fa80e245816003880a1ce80e180db67c3850118)) (_V 11 0xddd70a103c6010381064fa00e4c193e80391021c200e680fa028e04e0700e245816003881622800e580db67c3850118)))) (_J 20 (_E _v9 1 (_V 5 0x141d101b081001090806) (_J 22 (_V 11 0x5b39200e77775c2840f18040e04064fa0394256f980e3c10ce0038d1622800e2c5816003881a60580e580db67c3850118) (_J 22 (_E _v8 2 (_V 3 0x21e01070116) (_V 12 0x50e74039eddd70a103c60103810193e80e53c96028f0433800e34588a0038b048fa80e245816003880a1ce80e180db67c3850118)) (_V 11 0xddd70a103c6010381064fa00e4c193e80391021c200e680fa028e04e0700e245816003881622800e580db67c3850118)))) (_J 20 (_E _v9 1 (_V 5 0x141d101b081001090806) (_V 11 0x1f97e40e77775c2840f18040e04064fa03940ca3280e3e20e029a1622800e2c0d302c3891605800e200db67c3850118)) (_J 20 (_V 13 0x71acc80e70327d0039903775c0e10f180403810c9f400e50e3599039312f4bc0e3c6da49039a588a000e2c5458943895816000e2036d9f03850418) (_J 20 (_E _v9 1 (_V 5 0x141d101b081001090806) (_V 12 0xb0dc9039d0327d00e67775c2840f18040e040c9f403940fcaf80e3c10ce0038d1622800e2c0a085c3891605800e200db67c3850118)) (_J 20 (_E _v9 1 (_V 5 0x141d101b081001090806) (_J 22 (_V 12 0x16ce48039d0327d00e67775c2840f18040e040c9f4039420b3e00e3c10ce0038d1622800e2c5816003881a60580e580db67c3850118) (_J 22 (_E _v8 2 (_V 3 0x21e01070116) (_V 13 0x1439d00e780c9f40399ddd70a103c60103810327d00e500f25803900433800e34588a0038b048fa80e245816003880a1ce80e180db67c3850118)) (_V 11 0xddd70a103c6010381064fa00e4c193e80391021c200e680fa028e04e0700e245816003881622800e580db67c3850118)))) (_E _v9 1 (_V 5 0x141d101b081001090806) (_J 22 (_V 12 0x17983c039d0327d00e67775c2840f18040e040c9f4039423dbb00e3c042ec038d1622800e2c58160038820aff80e580db67c3850118) (_J 22 (_E _v8 2 (_V 3 0x21e01070116) (_E _v12 (-4) (_E _v7 6 (_V 6 0x281f202014130c0f141a0109) (_E _v8 3 (_V 3 0x22101200107) (_J 23 (_V 3 0x22101060117) (_J 23 (_E _v8 4 (_V 3 0x22201070117) (_V 13 0xa20d00e880c9f40399ddd70a103c60103810327d00e500792c0390010bb00e34588a0038b04b80c0e245816003880510680e180db67c3850118)) (_V 11 0xddd70a103c6010381064fa00e4c193e80391021c200e680fa028e04e0700e245816003881622800e5c0db67c3850118))))) (_V 13 0xc311800e7c04e08f4049eddd70a103c6010381064fa00e44ea15003905f6ca00e34588a0038b1605800e216ce4803959c11e80e180db67c3850118))) (_V 11 0xddd70a103c6010381064fa00e4c193e80391021c200e680fa028e04e0700e245816003881622800e580db67c3850118))))))))))))))))))))))) (_V 13 0xc311800e70042f7b4049bddd70a103c6010381064fa00e44ea15003905f6ca00e34588a0038a1605800e216ce48039585ef680e180db67c3850118))))) 25 ⟨⟨⟨⟨⟨f4.1,f4.2⟩,⟨f6.1,f6.2⟩⟩,⟨⟨f9,f10⟩,⟨f11.1,f11.2⟩⟩⟩,⟨⟨⟨f13,f14⟩,⟨f15,f16⟩⟩,⟨⟨f19.1,f19.2⟩,⟨f20,⟨f22.1,f22.2⟩⟩⟩⟩⟩,⟨⟨⟨⟨f26,f27⟩,⟨f36,f38⟩⟩,⟨⟨f118,f104⟩,⟨f108,⟨bad,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem qHH {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:wdd j a ρ τ y t φ) (lev:j=0):
 0<=319600*((8*a+20*ρ-8*τ))+1443200*(H)+138272*(y)-1449624*(τ)+1450624*((wci 2 τ))+413600*(φ)+56791*(i)+224671*(m)-989188*((a%2))+0:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have ext0:=s.uuO
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have floor0:=info.floor.first lev
 unfold zz at floor0
 have f3:0<=(a%2)-a+2*(a/2)/\0<=-((a%2)-a+2*(a/2)):=by omega
 have f4:0<=(a%2)/\0<=1-(a%2):=by omega
 have f5:0<= a-(a%2):=by clear*-ha;omega
 have f6:0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=by clear*-tt0;omega
 have f7:0<= a:=by clear*-ha;omega
 have f8:0<=τ:=by clear*-ht;omega
 have f9:0<= i:=by clear*-hn;omega
 have f10:0<= m:=by clear*-mn;omega
 have f11:0<=τ-2*(τ/2)/\0<=-(τ-2*(τ/2)):=by clear*-dv;omega
 have f12:0<=(ρ)-2*(ρ/2)/\0<=1-(ρ)+2*(ρ/2):=by omega
 have f13:0<= H:=by clear*-mh;omega
 have f14:0<=(8*a+20*ρ-8*τ):=by clear*-d;omega
 have f15:0<=(wci 2 τ):=by unfold wci ucQ;split_ifs<;>omega
 have f16:0<=(wci 2 τ)-τ+2:=by unfold wci ucQ;split_ifs<;>omega
 have f19:0<= y/\0<=1-y:=by clear*-yl yh;omega
 have f20:0<=-τ\/0<=-y:=by clear*-yu;omega
 have f22:0<=(8*a+20*ρ-8*τ)-a+3*y\/0<=(8*a+20*ρ-8*τ)-4*a+4*H:=by clear*-pol;omega
 have f30:0<=(8*a+20*ρ-8*τ)-1\/0<=τ-1\/0<=-a:=by have hn70:=s.ht;clear*-d e0 hn70;omega
 have f31:0<=(8*a+20*ρ-8*τ)+4*H-4*a-4*y\/0<=(8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H\/0<=(8*a+20*ρ-8*τ)+5*y-3*a-32*τ:=by clear*-ext0;omega
 have f33:0<=((a+y+ρ-2*τ))-2*((a+y+ρ-2*τ)/2)/\0<=1-((a+y+ρ-2*τ))+2*((a+y+ρ-2*τ)/2):=by omega
 have f35:0<=φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2):=by clear*-floor0;omega
 have f36:0<=φ+1:=by clear*-floor0;omega
 have f45:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by
  clear*-info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.1
   simp only[zz,wd1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f48:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=φ+(a+y+ρ-2*τ)+1\/0<=2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear*-info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,wd1,wfi,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98:0<=(wci 2 τ):=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f111:0<=2*t-a-H-y/\0<= a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have f112:0<=τ:=by exact s.ht
 have f104:0<=3-τ\/0<=τ-5\/0<=(wci 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f108:0<=7-τ\/0<=τ-9\/0<=(wci 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 by_contra! zB
 have bad:0<=-1-(319600*((8*a+20*ρ-8*τ))+1443200*(H)+138272*(y)-1449624*(τ)+1450624*((wci 2 τ))+413600*(φ)+56791*(i)+224671*(m)-989188*((a%2))+0):=by clear*-zB;omega
 obtain hh0|hh0:=lt_or_ge φ 0
 ·obtain hh1|hh1:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
  ·obtain f45|f45|f45|f45|f45|f45|f45|f45:=f45
   ·exact δf 9 f14 f33.2 f7 f19.1 f45 hh1
   ·exact δe 0 f13 f6.1 f19.1 f7 f45
   ·exact δf 12 f14 f45 f33.2 f7 f19.1 hh1
   ·exact δf 8 f14 f33.2 f45 f7 hh1 f19.1
   ·exact δi 19 f13 f14 f6.1 f45 f33.2 f19.1 f7 hh1
   ·exact δi 18 f13 f14 f6.1 f45 f33.2 f19.1 f7 hh1
   ·exact δf 3 f33.2 f45 hh1
   ·exact δh 10 f35 f45 hh0
  ·obtain hh2|hh2:=lt_or_ge t 1
   ·linarith only[bad,f10,f13,f15,f35,f4,f6,f7,f8,f9,hh0,hh1,hh2]
   ·obtain f30|f30|f30:=f30
    ·obtain hh4|hh4:=lt_or_ge (a+y+ρ-2*τ) 2
     ·obtain hh5|hh5:=lt_or_ge y 1
      ·obtain f22|f22:=f22
       ·obtain f31|f31|f31:=f31
        ·exact δp 21 bad f31 f35 f9 f10 f13 hh5 f4.2 f15 f8 hh0 hh1
        ·exact δp 27 bad f31 f6.2 hh4 f9 f10 f36 f8 hh5 f4.2 f15 hh2
        ·exact δq 19 bad f9 f10 f31 f6.2 f13 f36 f4.2 f15 hh2 hh5 f8
       ·exact δp 3 bad f22 f35 f9 f10 f13 f4.2 f15 f8 hh0 hh5 hh1
      ·obtain f20|f20:=f20
       ·exact δp 16 bad f30 f5 f6.2 hh4 f9 f10 f36 f15 hh2 hh5 f20
       ·exact δa 1 f20 hh5
     ·obtain hh5|hh5:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
      ·exact δf 4 f33.2 hh4 hh5
      ·obtain hh6|hh6:=lt_or_ge (ρ/2) 0
       ·obtain hh7|hh7:=lt_or_ge a 4
        ·first | exact δq 14 bad f9 f10 f4.2 f13 f15 f35 hh7 f19.2 hh0 f8 hh5 | (unfold wci ucQ at zB;split_ifs at zB<;>omega)
        ·obtain hh8|hh8:=lt_or_ge (a/2) 2
         ·exact δc 9 f3.1 f4.2 hh7 hh8
         ·obtain f22|f22:=f22
          ·obtain hh10|hh10:=lt_or_ge (a+y+ρ-2*τ) 4
           ·obtain f31|f31|f31:=f31
            ·linarith only[bad,f10,f12,f15,f19,f22,f3,f31,f36,f4,f9,hh6,hh8]
            ·exact δp 26 bad f31 f3.2 hh10 f19.1 f9 f10 f36 f13 f15 hh8 f8
            ·exact δp 8 bad f22 f31 hh10 f9 f10 f36 f3.2 hh7 f13 f15 hh8
           ·obtain hh11|hh11:=lt_or_ge ((a+y+ρ-2*τ)/2) 2
            ·exact δf 5 f33.2 hh10 hh11
            ·obtain hh12|hh12:=lt_or_ge a 7
             ·linarith only[bad,f10,f13,f15,f19,f3,f35,f8,f9,hh0,hh11,hh12,hh8]
             ·obtain f20|f20:=f20
              ·first | exact δl 9 bad f9 f10 f22 f36 hh12 f19.2 f4.2 f13 f15 f20 | (unfold wci ucQ at zB;split_ifs at zB<;>omega)
              ·obtain f31|f31|f31:=f31
               ·exact δp 6 bad f22 f31 f35 f9 f10 hh0 f13 f20 f4.2 f15 hh11
               ·exact δp 9 bad f22 f31 f35 f9 hh0 f10 f20 f4.2 hh11 f13 f15
               ·exact δp 7 bad f22 f31 f35 f9 hh0 f10 f4.2 hh11 f13 f15 f20
          ·linarith only[bad,f10,f13,f15,f19,f22,f3,f35,f4,f9,hh0,hh5,hh8]
       ·linarith only[bad,f10,f12,f13,f15,f19,f33,f36,f4,f8,f9,hh5,hh6]
    ·obtain f20|f20:=f20
     ·exact δa 0 f20 f30
     ·obtain f31|f31|f31:=f31
      ·exact δp 20 bad f31 f35 f9 f10 f13 f20 f4.2 f15 f30 hh0 hh1
      ·exact δq 0 bad f31 f35 f9 hh0 f10 f20 f4.2 hh1 f13 f15 f30
      ·exact δp 25 bad f31 f35 f9 f10 f4.2 hh0 f13 f15 f20 hh1 f30
    ·linarith only[bad,f10,f14,f15,f19,f30,f33,f36,f5,f6,f9,hh1,hh2]
 ·obtain f22|f22:=f22
  ·obtain f30|f30|f30:=f30
   ·obtain hh3|hh3:=lt_or_ge a 1
    ·obtain hh4|hh4:=lt_or_ge (a+y+ρ-2*τ) 0
     ·obtain hh5|hh5:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
      ·obtain f45|f45|f45|f45|f45|f45|f45|f45:=f45
       ·exact δl 16 bad f9 f10 f19.1 f30 hh0 f5 hh3 f13 f15 f45
       ·exact δe 0 f13 f6.1 f19.1 f7 f45
       ·exact δg 7 f19.1 f30 f45 f33.2 f7 hh5
       ·exact δg 5 f19.1 f30 f33.2 f45 f7 hh5
       ·exact δi 21 f13 f30 f6.1 f45 f33.2 f19.1 f7 hh5
       ·exact δi 20 f13 f30 f6.1 f45 f33.2 f19.1 f7 hh5
       ·exact δd 7 f45 hh4
       ·obtain hh7|hh7:=lt_or_ge ρ 1
        ·exact δl 15 bad f9 f10 f19.1 f30 hh0 f5 f13 f15 hh3 hh7
        ·obtain f48|f48|f48|f48|f48|f48|f48|f48|f48:=f48
         ·exact δl 17 bad f9 f10 f19.1 hh0 f4.2 f13 f15 f48 f7 hh7
         ·exact δe 0 f13 f6.1 f19.1 f7 f48
         ·exact δl 5 bad f9 f19.1 f10 f48 hh0 f5 f13 f15 f7 hh7
         ·exact δc 20 f19.1 f48 f7 hh7
         ·exact δq 15 bad f9 f10 f48 f6.1 f19.2 hh0 f5 f13 f15 f7 hh7
         ·exact δr 3 bad f9 f10 hh0 f5 f48 f6.1 f15 f19.1 f13 f7 hh7
         ·exact δd 7 f48 hh4
         ·obtain hh9|hh9:=lt_or_ge φ 2
          ·obtain f20|f20:=f20
           ·exact δl 17 bad f9 f10 f19.1 hh0 f4.2 f13 f15 f20 f7 hh7
           ·exact δl 12 bad f9 f10 f5 f48 hh3 f13 f15 f20 hh9 hh7
          ·obtain hh10|hh10:=lt_or_ge (2*a+5*ρ-2*τ) 2
           ·obtain hh11|hh11:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
            ·obtain hh12|hh12:=lt_or_ge τ 3
             ·exact δg 4 f19.1 f45 f7 hh7 hh11 hh12
             ·obtain hh13|hh13:=lt_or_ge (τ/2) 2
              ·exact δb 5 f11.2 hh12 hh13
              ·obtain f104|f104|f104:=f104
               ·exact δb 6 f104 f11.1 hh13
               ·exact δl 7 bad f9 f10 f48 f19.2 f30 f16 f104 f5 f13 hh3
               ·have divided:τ % 4=0\/τ % 4=2:=by clear*-dv;omega
                rcases divided with zP|zP
                ·have zL:1567612*a+6392000*ρ-4006424*τ+1443200*H+138272*y+1450624*(wci 2 τ)+413600*φ+56791*i+224671*m+1978376*((a)/2) < 0:=by clear*-zB;omega
                 have w2: -m<=(0:ℤ):=by clear*-mn zP dv ht;omega
                 have w3: -i<=(0:ℤ):=by clear*-hn zP dv ht;omega
                 have w6: -H<=(0:ℤ):=by clear*-mh zP dv ht;omega
                 have w8:y-1<=(0:ℤ):=by clear*-yh zP dv ht;omega
                 have w25: -2*((a)/2)<=(0:ℤ):=by clear*-f5 zP dv ht;omega
                 have w33: -τ+2*((τ)/2)<=(0:ℤ):=by clear*-f11 zP dv ht;omega
                 have w64: -8*a-20*ρ+8*τ+1<=(0:ℤ):=by clear*-f30 zP dv ht;omega
                 have w65:a-1<=(-1:ℤ):=by clear*-hh3 zP dv ht;omega
                 have w70: -φ-a-y-ρ+2*τ-1<=(0:ℤ):=by clear*-f48 zP dv ht;omega
                 have w75: -((τ)/2)+2<=(0:ℤ):=by clear*-hh13 zP dv ht;omega
                 have w76: -(wci 2 τ)+τ<=(0:ℤ):=by clear*-f104 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                 exact δx 21 w2 zL w3 w70 w8 w64 w25 w76 w33 w6 w65 w75
                ·have w76: -(wci 2 τ)+τ<=(0:ℤ):=by clear*-f104 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                 have w87:(wci 2 τ)-τ<=(-2:ℤ):=by clear*-zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                 exact δb 0 w76 w87
            ·obtain f20|f20:=f20
             ·exact δl 18 bad f9 f10 f19.1 hh9 f4.2 f13 f15 f20 f7 hh7
             ·exact δr 0 bad f9 f10 f5 f33.1 hh3 hh9 f13 f15 f20 hh11 hh7
           ·have divided:τ % 4=0\/τ % 4=2:=by clear*-dv;omega
            rcases divided with zP|zP
            ·have zL:1567612*a+6392000*ρ-4006424*τ+1443200*H+138272*y+1450624*(wci 2 τ)+413600*φ+56791*i+224671*m+1978376*((a)/2) < 0:=by clear*-zB;omega
             have w2: -m<=(0:ℤ):=by clear*-mn zP dv ht;omega
             have w3: -i<=(0:ℤ):=by clear*-hn zP dv ht;omega
             have w6: -H<=(0:ℤ):=by clear*-mh zP dv ht;omega
             have w7: -y<=(0:ℤ):=by clear*-yl zP dv ht;omega
             have w25: -2*((a)/2)<=(0:ℤ):=by clear*-f5 zP dv ht;omega
             have w65:a-1<=(-1:ℤ):=by clear*-hh3 zP dv ht;omega
             have w69: -ρ+1<=(0:ℤ):=by clear*-hh7 zP dv ht;omega
             have w71: -φ+2<=(0:ℤ):=by clear*-hh9 zP dv ht;omega
             have w72: -2*a-5*ρ+2*τ+2<=(0:ℤ):=by clear*-hh10 zP dv ht;omega
             have w84: -(wci 2 τ)+τ<=(0:ℤ):=by clear*-zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
             exact δo 8 w2 zL w84 w72 w69 w3 w7 w71 w25 w65 w6
            ·have zL:1567612*a+6392000*ρ-4006424*τ+1443200*H+138272*y+1450624*(wci 2 τ)+413600*φ+56791*i+224671*m+1978376*((a)/2) < 0:=by clear*-zB;omega
             have w2: -m<=(0:ℤ):=by clear*-mn zP dv ht;omega
             have w3: -i<=(0:ℤ):=by clear*-hn zP dv ht;omega
             have w6: -H<=(0:ℤ):=by clear*-mh zP dv ht;omega
             have w7: -y<=(0:ℤ):=by clear*-yl zP dv ht;omega
             have w25: -2*((a)/2)<=(0:ℤ):=by clear*-f5 zP dv ht;omega
             have w42: -(wci 2 τ)<=(0:ℤ):=by clear*-f15 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
             have w43: -(wci 2 τ)+τ-2<=(0:ℤ):=by clear*-f16 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
             have w65:a-1<=(-1:ℤ):=by clear*-hh3 zP dv ht;omega
             have w71: -φ+2<=(0:ℤ):=by clear*-hh9 zP dv ht;omega
             have w72: -2*a-5*ρ+2*τ+2<=(0:ℤ):=by clear*-hh10 zP dv ht;omega
             exact δo 4 w2 w42 zL w43 w72 w3 w7 w71 w25 w65 w6
         ·obtain f20|f20:=f20
          ·exact δl 17 bad f9 f10 f19.1 hh0 f4.2 f13 f15 f20 f7 hh7
          ·obtain hh10|hh10:=lt_or_ge (t+4*τ-y) 7
           ·exact δq 11 bad f9 f10 f48 hh10 f6.1 f20 f5 f13 f15 f7 hh7
           ·obtain hh11|hh11:=lt_or_ge (2*a+5*ρ-2*τ) 2
            ·obtain hh12|hh12:=lt_or_ge φ 1
             ·exact δq 10 bad f9 f10 f48 f6.1 f20 f5 f7 f15 f13 hh12 hh7
             ·obtain hh13|hh13:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
              ·obtain hh14|hh14:=lt_or_ge τ 3
               ·exact δg 4 f19.1 f45 f7 hh7 hh13 hh14
               ·obtain hh15|hh15:=lt_or_ge (τ/2) 2
                ·exact δb 5 f11.2 hh14 hh15
                ·obtain f104|f104|f104:=f104
                 ·exact δb 6 f104 f11.1 hh15
                 ·obtain hh17|hh17:=lt_or_ge (τ/2) 3
                  ·exact δb 8 f104 f11.2 hh17
                  ·obtain hh18|hh18:=lt_or_ge ρ 3
                   ·exact δd 22 f11.1 f30 hh3 hh17 hh18
                   ·obtain f108|f108|f108:=f108
                    ·exact δp 10 bad f48 f6.1 f19.1 f9 f10 f5 f13 f16 f7 f108 hh18
                    ·obtain hh20|hh20:=lt_or_ge (τ/2) 5
                     ·exact δb 9 f108 f11.2 hh20
                     ·linarith only[bad,f10,f11,f13,f16,f19,f30,f48,f5,f6,f9,hh20,hh3]
                    ·have divided:τ % 4=0\/τ % 4=2:=by clear*-dv;omega
                     rcases divided with zP|zP
                     ·have zL:1567612*a+6392000*ρ-4006424*τ+1443200*H+138272*y+1450624*(wci 2 τ)+413600*φ+56791*i+224671*m+1978376*((a)/2) < 0:=by clear*-zB;omega
                      have w2: -m<=(0:ℤ):=by clear*-mn zP dv ht;omega
                      have w3: -i<=(0:ℤ):=by clear*-hn zP dv ht;omega
                      have w5: -2*t+a+H+y<=(0:ℤ):=by clear*-tt0 zP dv ht;omega
                      have w6: -H<=(0:ℤ):=by clear*-mh zP dv ht;omega
                      have w7: -y<=(0:ℤ):=by clear*-yl zP dv ht;omega
                      have w25: -2*((a)/2)<=(0:ℤ):=by clear*-f5 zP dv ht;omega
                      have w64: -8*a-20*ρ+8*τ+1<=(0:ℤ):=by clear*-f30 zP dv ht;omega
                      have w65:a-1<=(-1:ℤ):=by clear*-hh3 zP dv ht;omega
                      have w70: -2*φ-a-y-ρ+2*τ+t-2<=(0:ℤ):=by clear*-f48 zP dv ht;omega
                      have w80: -ρ+3<=(0:ℤ):=by clear*-hh18 zP dv ht;omega
                      have w81: -(wci 2 τ)+τ<=(0:ℤ):=by clear*-f108 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                      exact δx 18 w2 zL w3 w70 w5 w7 w81 w64 w25 w65 w80 w6
                     ·have w81: -(wci 2 τ)+τ<=(0:ℤ):=by clear*-f108 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                      have w92:(wci 2 τ)-τ<=(-2:ℤ):=by clear*-zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                      exact δb 0 w81 w92
                 ·have divided:τ % 4=0\/τ % 4=2:=by clear*-dv;omega
                  rcases divided with zP|zP
                  ·have zL:1567612*a+6392000*ρ-4006424*τ+1443200*H+138272*y+1450624*(wci 2 τ)+413600*φ+56791*i+224671*m+1978376*((a)/2) < 0:=by clear*-zB;omega
                   have w2: -m<=(0:ℤ):=by clear*-mn zP dv ht;omega
                   have w3: -i<=(0:ℤ):=by clear*-hn zP dv ht;omega
                   have w5: -2*t+a+H+y<=(0:ℤ):=by clear*-tt0 zP dv ht;omega
                   have w6: -H<=(0:ℤ):=by clear*-mh zP dv ht;omega
                   have w7: -y<=(0:ℤ):=by clear*-yl zP dv ht;omega
                   have w25: -2*((a)/2)<=(0:ℤ):=by clear*-f5 zP dv ht;omega
                   have w33: -τ+2*((τ)/2)<=(0:ℤ):=by clear*-f11 zP dv ht;omega
                   have w64: -8*a-20*ρ+8*τ+1<=(0:ℤ):=by clear*-f30 zP dv ht;omega
                   have w65:a-1<=(-1:ℤ):=by clear*-hh3 zP dv ht;omega
                   have w70: -2*φ-a-y-ρ+2*τ+t-2<=(0:ℤ):=by clear*-f48 zP dv ht;omega
                   have w77: -((τ)/2)+2<=(0:ℤ):=by clear*-hh15 zP dv ht;omega
                   have w78: -(wci 2 τ)+τ<=(0:ℤ):=by clear*-f104 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                   linarith only[w2,w3,w5,w6,w7,w25,w33,w64,w65,w70,w77,w78,zL]
                  ·have w78: -(wci 2 τ)+τ<=(0:ℤ):=by clear*-f104 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                   have w89:(wci 2 τ)-τ<=(-2:ℤ):=by clear*-zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                   exact δb 0 w78 w89
              ·exact δr 4 bad f9 f10 hh12 f5 f33.1 hh3 f13 f15 f20 hh13 hh7
            ·obtain hh12|hh12:=lt_or_ge (a+y+ρ-2*τ) (-2)
             ·obtain hh13|hh13:=lt_or_ge φ 1
              ·exact δi 22 f13 f6.1 f48 hh12 f19.1 f7 hh13
              ·have divided:τ % 4=0\/τ % 4=2:=by clear*-dv;omega
               rcases divided with zP|zP
               ·have zL:1567612*a+6392000*ρ-4006424*τ+1443200*H+138272*y+1450624*(wci 2 τ)+413600*φ+56791*i+224671*m+1978376*((a)/2) < 0:=by clear*-zB;omega
                have w2: -m<=(0:ℤ):=by clear*-mn zP dv ht;omega
                have w3: -i<=(0:ℤ):=by clear*-hn zP dv ht;omega
                have w6: -H<=(0:ℤ):=by clear*-mh zP dv ht;omega
                have w7: -y<=(0:ℤ):=by clear*-yl zP dv ht;omega
                have w25: -2*((a)/2)<=(0:ℤ):=by clear*-f5 zP dv ht;omega
                have w65:a-1<=(-1:ℤ):=by clear*-hh3 zP dv ht;omega
                have w73: -2*a-5*ρ+2*τ+2<=(0:ℤ):=by clear*-hh11 zP dv ht;omega
                have w74:a+y+ρ-2*τ+2<=(-1:ℤ):=by clear*-hh12 zP dv ht;omega
                have w75: -φ+1<=(0:ℤ):=by clear*-hh13 zP dv ht;omega
                have w87: -(wci 2 τ)+τ<=(0:ℤ):=by clear*-zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                exact δn 24 w2 w74 zL w73 w87 w3 w7 w75 w25 w65 w6
               ·have zL:1567612*a+6392000*ρ-4006424*τ+1443200*H+138272*y+1450624*(wci 2 τ)+413600*φ+56791*i+224671*m+1978376*((a)/2) < 0:=by clear*-zB;omega
                have w2: -m<=(0:ℤ):=by clear*-mn zP dv ht;omega
                have w3: -i<=(0:ℤ):=by clear*-hn zP dv ht;omega
                have w6: -H<=(0:ℤ):=by clear*-mh zP dv ht;omega
                have w7: -y<=(0:ℤ):=by clear*-yl zP dv ht;omega
                have w25: -2*((a)/2)<=(0:ℤ):=by clear*-f5 zP dv ht;omega
                have w43: -(wci 2 τ)+τ-2<=(0:ℤ):=by clear*-f16 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                have w65:a-1<=(-1:ℤ):=by clear*-hh3 zP dv ht;omega
                have w73: -2*a-5*ρ+2*τ+2<=(0:ℤ):=by clear*-hh11 zP dv ht;omega
                have w74:a+y+ρ-2*τ+2<=(-1:ℤ):=by clear*-hh12 zP dv ht;omega
                have w75: -φ+1<=(0:ℤ):=by clear*-hh13 zP dv ht;omega
                exact δn 28 w2 w74 zL w43 w73 w3 w7 w75 w25 w65 w6
             ·exact δl 19 bad f9 f10 hh0 f5 hh12 hh3 f13 f15 f20 hh7
      ·exact δf 17 f33.1 hh4 hh5
     ·obtain f20|f20:=f20
      ·exact δl 16 bad f9 f10 f19.1 f30 hh0 f5 hh3 f13 f15 f20
      ·exact δl 3 bad f30 hh4 f9 f10 hh0 f20 f5 f13 f15 hh3
    ·obtain hh4|hh4:=lt_or_ge t 1
     ·exact δe 1 f13 f6.1 f19.1 hh3 hh4
     ·obtain hh5|hh5:=lt_or_ge y 1
      ·obtain hh6|hh6:=lt_or_ge τ 1
       ·obtain f31|f31|f31:=f31
        ·exact δp 5 bad f22 f31 f6.2 f9 f10 hh0 hh5 f4.2 f15 hh4 hh6
        ·obtain hh8|hh8:=lt_or_ge (a/2) 1
         ·linarith only[bad,f10,f15,f3,f30,f4,f6,f9,hh0,hh4,hh5,hh6,hh8]
         ·obtain hh9|hh9:=lt_or_ge (ρ/2) 0
          ·obtain hh10|hh10:=lt_or_ge t 2
           ·exact δi 1 f12.2 f30 f6.1 f13 f19.1 f8 hh10 hh9
           ·exact δq 9 bad f9 f10 f22 f6.2 hh0 f4.2 hh10 f13 f15 hh5 hh6
          ·linarith only[bad,f10,f12,f13,f15,f19,f3,f4,f9,hh0,hh6,hh8,hh9]
        ·exact δq 21 bad f9 f10 f31 f6.2 f13 hh0 f4.2 f15 hh4 hh5 f8
       ·obtain hh7|hh7:=lt_or_ge (τ/2) 1
        ·exact δb 4 f11.2 hh6 hh7
        ·obtain f48|f48|f48|f48|f48|f48|f48|f48|f48:=f48
         ·exact δa 1 f48 hh6
         ·exact δa 4 f48 hh4
         ·exact δd 21 f11.1 f30 f48 hh3 hh7
         ·exact δf 27 f11.1 f30 f48 f19.1 hh3 hh7
         ·exact δd 18 f11.1 f48 hh4 hh5 hh7
         ·exact δh 16 f11.1 f30 f48 hh3 hh4 hh7
         ·obtain f31|f31|f31:=f31
          ·exact δp 19 bad f31 f48 f9 f10 f13 hh0 hh5 f4.2 f11.1 f15 hh7
          ·exact δp 29 bad f31 f48 f9 f10 hh0 f4.2 hh5 f13 f15 f11.1 hh7
          ·exact δp 24 bad f31 f48 f9 f10 hh0 f4.2 f13 f15 hh5 f11.1 hh7
         ·obtain hh9|hh9:=lt_or_ge (a/2) 1
          ·obtain hh10|hh10:=lt_or_ge ρ 1
           ·exact δh 17 f11.1 f30 f3.1 f4.2 hh10 hh7 hh9
           ·obtain f104|f104|f104:=f104
            ·exact δq 7 bad f9 f10 f48 f4.2 f6.2 hh3 f16 f104 hh5 hh4 hh10
            ·linarith only[bad,f10,f104,f16,f3,f30,f4,f48,f6,f9,hh4,hh5,hh9]
            ·have divided:τ % 4=0\/τ % 4=2:=by clear*-dv;omega
             rcases divided with zP|zP
             ·have zL:1567612*a+6392000*ρ-4006424*τ+1443200*H+138272*y+1450624*(wci 2 τ)+413600*φ+56791*i+224671*m+1978376*((a)/2) < 0:=by clear*-zB;omega
              have w2: -m<=(0:ℤ):=by clear*-mn zP dv ht;omega
              have w3: -i<=(0:ℤ):=by clear*-hn zP dv ht;omega
              have w24:a-2*((a)/2)-1<=(0:ℤ):=by clear*-f4 zP dv ht;omega
              have w60: -a-H-y+2*t<=(0:ℤ):=by clear*-f111 zP dv ht;omega
              have w63: -7*a-20*ρ+8*τ-3*y<=(0:ℤ):=by clear*-f22 zP dv ht;omega
              have w66: -t+1<=(0:ℤ):=by clear*-hh4 zP dv ht;omega
              have w67:y-1<=(-1:ℤ):=by clear*-hh5 zP dv ht;omega
              have w70: -φ-a-y-ρ+2*τ-1<=(0:ℤ):=by clear*-f48 zP dv ht;omega
              have w71:((a)/2)-1<=(-1:ℤ):=by clear*-hh9 zP dv ht;omega
              have w72: -ρ+1<=(0:ℤ):=by clear*-hh10 zP dv ht;omega
              have w73: -(wci 2 τ)+τ<=(0:ℤ):=by clear*-f104 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
              exact δx 16 w2 zL w3 w70 w73 w63 w60 w24 w71 w72 w66 w67
             ·have w73: -(wci 2 τ)+τ<=(0:ℤ):=by clear*-f104 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
              have w84:(wci 2 τ)-τ<=(-2:ℤ):=by clear*-zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
              exact δb 0 w73 w84
          ·obtain hh10|hh10:=lt_or_ge ρ 1
           ·obtain f31|f31|f31:=f31
            ·exact δq 18 bad f9 f10 f31 f48 f16 f3.2 f4.2 f15 f19.1 hh10 hh9
            ·exact δq 26 bad f9 f10 f31 hh0 f4.2 hh10 hh5 f15 f11.1 f13 hh7
            ·exact δq 23 bad f9 f10 f31 hh0 f4.2 f13 f15 hh10 hh5 f11.1 hh7
           ·obtain f31|f31|f31:=f31
            ·exact δq 5 bad f9 f10 f48 f16 f31 f3.2 f4.1 f13 f19.1 hh10 hh9
            ·exact δq 1 bad f9 f48 f16 f31 f10 hh5 f3.2 f4.1 f13 hh9 hh10
            ·exact δp 1 bad f48 f16 f31 f9 f10 hh5 f3.2 f4.1 f13 hh9 hh10
         ·obtain hh9|hh9:=lt_or_ge (a/2) 1
          ·obtain hh10|hh10:=lt_or_ge ρ 1
           ·exact δh 17 f11.1 f30 f3.1 f4.2 hh10 hh7 hh9
           ·obtain hh11|hh11:=lt_or_ge (2*a+5*ρ-2*τ) 2
            ·obtain hh12|hh12:=lt_or_ge (τ/2) 2
             ·linarith only[bad,f10,f11,f15,f4,f6,f9,hh0,hh10,hh12,hh3,hh4,hh5]
             ·obtain f104|f104|f104:=f104
              ·exact δb 6 f104 f11.1 hh12
              ·obtain hh14|hh14:=lt_or_ge (τ/2) 3
               ·exact δb 8 f104 f11.2 hh14
               ·obtain hh15|hh15:=lt_or_ge (ρ/2) 1
                ·exact δi 17 f11.1 f30 f3.1 f4.2 f12.2 hh14 hh9 hh15
                ·obtain hh16|hh16:=lt_or_ge ((a+y+ρ-2*τ)/2) (-4)
                 ·obtain f45|f45|f45|f45|f45|f45|f45|f45:=f45
                  ·exact δa 1 f45 hh6
                  ·exact δa 4 f45 hh4
                  ·exact δg 8 f19.1 f30 f45 f33.2 hh3 hh16
                  ·exact δg 6 f19.1 f30 f33.2 f45 hh16 hh3
                  ·exact δh 24 f19.1 f30 f33.2 f45 hh3 hh4 hh16
                  ·exact δh 23 f19.1 f30 f33.2 f45 hh3 hh4 hh16
                  ·exact δf 1 f33.2 f45 hh16
                  ·obtain hh18|hh18:=lt_or_ge φ 5
                   ·exact δi 5 f45 f48 hh4 hh16 hh18
                   ·obtain hh19|hh19:=lt_or_ge (t+4*τ-y) 28
                    ·exact δh 25 f19.1 f30 f45 hh19 hh3 hh4 hh16
                    ·obtain hh20|hh20:=lt_or_ge (τ/2) 4
                     ·exact δh 8 f11.2 f30 f45 hh3 f19.1 hh16 hh20
                     ·linarith only[bad,f10,f11,f16,f3,f30,f4,f48,f6,f9,hh20,hh4,hh5,hh9]
                 ·linarith only[bad,f10,f11,f16,f3,f33,f4,f6,f9,hh0,hh14,hh16,hh4,hh5,hh9]
              ·have divided:τ % 4=0\/τ % 4=2:=by clear*-dv;omega
               rcases divided with zP|zP
               ·have zL:1567612*a+6392000*ρ-4006424*τ+1443200*H+138272*y+1450624*(wci 2 τ)+413600*φ+56791*i+224671*m+1978376*((a)/2) < 0:=by clear*-zB;omega
                have w2: -m<=(0:ℤ):=by clear*-mn zP dv ht;omega
                have w3: -i<=(0:ℤ):=by clear*-hn zP dv ht;omega
                have w4:2*t-a-H-y<=(0:ℤ):=by clear*-tt0 zP dv ht;omega
                have w24:a-2*((a)/2)-1<=(0:ℤ):=by clear*-f4 zP dv ht;omega
                have w33: -τ+2*((τ)/2)<=(0:ℤ):=by clear*-f11 zP dv ht;omega
                have w63: -7*a-20*ρ+8*τ-3*y<=(0:ℤ):=by clear*-f22 zP dv ht;omega
                have w66: -t+1<=(0:ℤ):=by clear*-hh4 zP dv ht;omega
                have w67:y-1<=(-1:ℤ):=by clear*-hh5 zP dv ht;omega
                have w70: -2*φ-a-y-ρ+2*τ+t-2<=(0:ℤ):=by clear*-f48 zP dv ht;omega
                have w71:((a)/2)-1<=(-1:ℤ):=by clear*-hh9 zP dv ht;omega
                have w74: -((τ)/2)+2<=(0:ℤ):=by clear*-hh12 zP dv ht;omega
                have w75: -(wci 2 τ)+τ<=(0:ℤ):=by clear*-f104 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                linarith only[w2,w3,w4,w24,w33,w63,w66,w67,w70,w71,w74,w75,zL]
               ·have w75: -(wci 2 τ)+τ<=(0:ℤ):=by clear*-f104 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                have w86:(wci 2 τ)-τ<=(-2:ℤ):=by clear*-zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                exact δb 0 w75 w86
            ·linarith only[bad,f10,f16,f3,f4,f48,f6,f9,hh10,hh11,hh4,hh5,hh9]
          ·obtain hh10|hh10:=lt_or_ge ρ 1
           ·obtain f31|f31|f31:=f31
            ·linarith only[bad,f10,f15,f16,f19,f3,f31,f4,f48,f6,f9,hh10,hh9]
            ·exact δq 26 bad f9 f10 f31 hh0 f4.2 hh10 hh5 f15 f11.1 f13 hh7
            ·exact δq 23 bad f9 f10 f31 hh0 f4.2 f13 f15 hh10 hh5 f11.1 hh7
           ·obtain f31|f31|f31:=f31
            ·linarith only[bad,f10,f13,f16,f19,f3,f31,f4,f48,f9,hh10,hh4,hh9]
            ·linarith only[bad,f10,f13,f16,f3,f31,f4,f48,f9,hh10,hh4,hh5,hh9]
            ·linarith only[bad,f10,f13,f16,f3,f31,f4,f48,f9,hh10,hh4,hh5,hh9]
      ·obtain hh6|hh6:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
       ·obtain f20|f20:=f20
        ·exact δf 7 f20 f30 f33.2 hh3 hh5 hh6
        ·exact δa 1 f20 hh5
       ·obtain hh7|hh7:=lt_or_ge a 2
        ·exact δr 2 bad f9 f10 hh0 f4.2 f13 f15 f33.1 hh7 f19.2 f8 hh6
        ·obtain hh8|hh8:=lt_or_ge (a/2) 1
         ·exact δc 8 f3.1 f4.2 hh7 hh8
         ·obtain f20|f20:=f20
          ·obtain hh10|hh10:=lt_or_ge (a+y+ρ-2*τ) 3
           ·exact δp 15 bad f30 f3.2 hh10 f9 f10 hh0 f13 f15 hh5 hh8 f20
           ·obtain hh11|hh11:=lt_or_ge (ρ/2) 0
            ·obtain hh12|hh12:=lt_or_ge (2*a+5*ρ-2*τ) 1
             ·exact δc 16 f30 hh12
             ·exact δl 21 bad hh12 f9 f10 hh5 hh0 f4.2 f13 f15 f20
            ·linarith only[bad,f10,f12,f13,f15,f20,f3,f9,hh0,hh11,hh5,hh7,hh8]
          ·exact δa 1 f20 hh5
   ·obtain hh3|hh3:=lt_or_ge (τ/2) 1
    ·exact δb 2 f11.2 f30 hh3
    ·obtain f48|f48|f48|f48|f48|f48|f48|f48|f48:=f48
     ·exact δa 5 f30 f48
     ·exact δe 0 f13 f6.1 f19.1 f7 f48
     ·exact δd 15 f11.1 f14 f48 f7 hh3
     ·exact δf 24 f11.1 f14 f48 f19.1 f7 hh3
     ·exact δh 19 f11.1 f13 f6.1 f48 f19.2 f7 hh3
     ·exact δi 14 f11.1 f14 f48 f6.1 f13 f19.1 f7 hh3
     ·obtain f20|f20:=f20
      ·exact δa 0 f20 f30
      ·obtain f31|f31|f31:=f31
       ·exact δp 18 bad f31 f48 f9 f10 f13 f20 hh0 f4.2 f11.1 f15 hh3
       ·exact δp 28 bad f31 f48 f9 f10 hh0 f20 f4.2 f13 f15 f11.1 hh3
       ·exact δp 23 bad f31 f48 f9 f10 hh0 f4.2 f13 f15 f20 f11.1 hh3
     ·obtain hh5|hh5:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
      ·obtain f45|f45|f45|f45|f45|f45|f45|f45:=f45
       ·exact δa 5 f30 f45
       ·exact δe 0 f13 f6.1 f19.1 f7 f45
       ·exact δd 15 f11.1 f14 f45 f7 hh3
       ·exact δf 24 f11.1 f14 f45 f19.1 f7 hh3
       ·exact δh 19 f11.1 f13 f6.1 f45 f19.2 f7 hh3
       ·exact δi 14 f11.1 f14 f45 f6.1 f13 f19.1 f7 hh3
       ·exact δf 2 f33.2 f45 hh5
       ·obtain hh7|hh7:=lt_or_ge τ 3
        ·exact δf 10 f14 f45 f7 f19.1 hh5 hh7
        ·obtain hh8|hh8:=lt_or_ge (τ/2) 2
         ·exact δb 5 f11.2 hh7 hh8
         ·obtain f104|f104|f104:=f104
          ·exact δb 6 f104 f11.1 hh8
          ·obtain f20|f20:=f20
           ·exact δa 0 f20 f30
           ·obtain f31|f31|f31:=f31
            ·obtain hh12|hh12:=lt_or_ge (τ/2) 3
             ·exact δb 8 f104 f11.2 hh12
             ·exact δp 17 bad f31 f48 f5 f9 hh0 f10 f13 f16 f11.1 f19.1 hh12
            ·exact δl 10 bad f9 f10 f31 f5 hh0 f20 f4.2 f16 f13 f104
            ·exact δl 4 bad f31 f5 f4.2 f9 f10 hh0 f13 f16 f20 f104
          ·exact δp 0 bad f48 f22 f7 f9 f10 f104 f11.1 f4.2 f13 f19.2 hh8
      ·obtain f20|f20:=f20
       ·exact δa 0 f20 f30
       ·obtain hh7|hh7:=lt_or_ge t 1
        ·linarith only[bad,f10,f11,f13,f15,f20,f33,f5,f6,f9,hh0,hh3,hh5,hh7]
        ·obtain f31|f31|f31:=f31
         ·obtain hh9|hh9:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
          ·obtain hh10|hh10:=lt_or_ge a 2
           ·linarith only[bad,f10,f11,f15,f20,f33,f5,f6,f9,hh0,hh10,hh3,hh5,hh7]
           ·obtain f45|f45|f45|f45|f45|f45|f45|f45:=f45
            ·exact δa 5 f30 f45
            ·exact δa 4 f45 hh7
            ·exact δd 16 f11.1 f14 f45 hh10 hh3
            ·exact δf 25 f11.1 f14 f45 f19.1 hh10 hh3
            ·exact δd 19 f11.1 f45 f20 hh7 hh3
            ·exact δh 14 f11.1 f14 f45 hh10 hh7 hh3
            ·exact δf 3 f33.2 f45 hh9
            ·obtain hh12|hh12:=lt_or_ge (a/2) 1
             ·exact δc 8 f3.1 f4.2 hh10 hh12
             ·linarith only[bad,f10,f13,f16,f19,f3,f31,f45,f48,f9,hh10,hh12,hh9]
          ·exact δp 22 bad f31 f33.1 f9 f10 f13 f20 hh0 f4.2 f15 f30 hh9
         ·exact δp 2 bad f48 f31 f6.2 f9 hh7 f10 f4.2 f15 f20 f13 f30
         ·exact δq 20 bad f9 f10 f31 f6.2 f13 hh0 f4.2 f15 hh7 f20 f30
     ·obtain hh5|hh5:=lt_or_ge φ 1
      ·obtain f20|f20:=f20
       ·exact δa 0 f20 f30
       ·obtain f31|f31|f31:=f31
        ·linarith only[bad,f10,f11,f13,f15,f20,f31,f4,f48,f6,f9,hh3,hh5]
        ·linarith only[bad,f10,f11,f13,f15,f20,f31,f4,f48,f6,f9,hh3,hh5]
        ·linarith only[bad,f10,f11,f13,f15,f20,f31,f4,f48,f6,f9,hh3,hh5]
      ·obtain hh6|hh6:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
       ·obtain f45|f45|f45|f45|f45|f45|f45|f45:=f45
        ·exact δa 5 f30 f45
        ·exact δe 0 f13 f6.1 f19.1 f7 f45
        ·exact δd 15 f11.1 f14 f45 f7 hh3
        ·exact δf 24 f11.1 f14 f45 f19.1 f7 hh3
        ·exact δh 19 f11.1 f13 f6.1 f45 f19.2 f7 hh3
        ·exact δi 14 f11.1 f14 f45 f6.1 f13 f19.1 f7 hh3
        ·exact δf 2 f33.2 f45 hh6
        ·obtain hh8|hh8:=lt_or_ge τ 3
         ·exact δf 10 f14 f45 f7 f19.1 hh6 hh8
         ·obtain hh9|hh9:=lt_or_ge (τ/2) 2
          ·exact δb 5 f11.2 hh8 hh9
          ·obtain f104|f104|f104:=f104
           ·exact δb 6 f104 f11.1 hh9
           ·obtain hh11|hh11:=lt_or_ge (τ/2) 3
            ·exact δb 8 f104 f11.2 hh11
            ·obtain hh12|hh12:=lt_or_ge ρ 3
             ·obtain f20|f20:=f20
              ·exact δa 0 f20 f30
              ·obtain f31|f31|f31:=f31
               ·obtain hh15|hh15:=lt_or_ge (ρ/2) 1
                ·linarith only[bad,f10,f11,f12,f16,f19,f22,f31,f4,f48,f6,f9,hh11,hh15]
                ·obtain hh16|hh16:=lt_or_ge ((a+y+ρ-2*τ)/2) (-4)
                 ·linarith only[bad,f10,f16,f19,f22,f31,f4,f45,f48,f6,f9,hh12,hh16]
                 ·linarith only[bad,f10,f11,f12,f13,f16,f20,f33,f4,f48,f6,f9,hh11,hh15,hh16]
               ·exact δq 27 bad f9 f10 f31 hh5 f20 f4.2 hh12 f16 f13 f11.1 hh11
               ·exact δq 24 bad f9 f10 f31 hh5 f4.2 f13 f16 f20 hh12 f11.1 hh11
             ·obtain f20|f20:=f20
              ·exact δa 0 f20 f30
              ·obtain f108|f108|f108:=f108
               ·exact δp 10 bad f48 f6.1 f19.1 f9 f10 f5 f13 f16 f7 f108 hh12
               ·obtain hh15|hh15:=lt_or_ge (τ/2) 5
                ·exact δb 9 f108 f11.2 hh15
                ·obtain f31|f31|f31:=f31
                 ·linarith only[bad,f10,f11,f13,f16,f19,f22,f31,f48,f5,f6,f9,hh15]
                 ·linarith only[bad,f10,f11,f13,f16,f20,f31,f48,f5,f6,f9,hh12,hh15]
                 ·linarith only[bad,f10,f11,f13,f16,f20,f31,f48,f5,f6,f9,hh12,hh15]
               ·exact δq 3 bad f9 f48 f6.1 f10 f108 f22 f5 f4.2 f20 hh12 f13
           ·obtain f20|f20:=f20
            ·exact δa 0 f20 f30
            ·linarith only[bad,f10,f104,f11,f13,f20,f22,f4,f48,f5,f6,f9,hh9]
       ·obtain f20|f20:=f20
        ·exact δa 0 f20 f30
        ·obtain hh8|hh8:=lt_or_ge t 1
         ·linarith only[bad,f10,f11,f13,f15,f20,f33,f4,f6,f9,hh3,hh5,hh6,hh8]
         ·obtain f31|f31|f31:=f31
          ·obtain hh10|hh10:=lt_or_ge a 2
           ·linarith only[bad,f10,f11,f15,f20,f33,f5,f6,f9,hh10,hh3,hh5,hh6,hh8]
           ·obtain hh11|hh11:=lt_or_ge (a/2) 1
            ·exact δc 8 f3.1 f4.2 hh10 hh11
            ·have divided:τ % 4=0\/τ % 4=2:=by clear*-dv;omega
             rcases divided with zP|zP
             ·have zL:1567612*a+6392000*ρ-4006424*τ+1443200*H+138272*y+1450624*(wci 2 τ)+413600*φ+56791*i+224671*m+1978376*((a)/2) < 0:=by clear*-zB;omega
              have w2: -m<=(0:ℤ):=by clear*-mn zP dv ht;omega
              have w3: -i<=(0:ℤ):=by clear*-hn zP dv ht;omega
              have w6: -H<=(0:ℤ):=by clear*-mh zP dv ht;omega
              have w7: -y<=(0:ℤ):=by clear*-yl zP dv ht;omega
              have w33: -τ+2*((τ)/2)<=(0:ℤ):=by clear*-f11 zP dv ht;omega
              have w65: -((τ)/2)+1<=(0:ℤ):=by clear*-hh3 zP dv ht;omega
              have w67: -φ+1<=(0:ℤ):=by clear*-hh5 zP dv ht;omega
              have w71: -4*a-20*ρ+8*τ-4*H+4*y<=(0:ℤ):=by clear*-f31 zP dv ht;omega
              have w72: -a+2<=(0:ℤ):=by clear*-hh10 zP dv ht;omega
              have w73: -((a)/2)+1<=(0:ℤ):=by clear*-hh11 zP dv ht;omega
              have w85: -(wci 2 τ)+τ<=(0:ℤ):=by clear*-zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
              exact δx 7 w2 w33 zL w71 w85 w65 w3 w6 w67 w72 w7 w73
             ·have zL:1567612*a+6392000*ρ-4006424*τ+1443200*H+138272*y+1450624*(wci 2 τ)+413600*φ+56791*i+224671*m+1978376*((a)/2) < 0:=by clear*-zB;omega
              have w2: -m<=(0:ℤ):=by clear*-mn zP dv ht;omega
              have w3: -i<=(0:ℤ):=by clear*-hn zP dv ht;omega
              have w6: -H<=(0:ℤ):=by clear*-mh zP dv ht;omega
              have w7: -y<=(0:ℤ):=by clear*-yl zP dv ht;omega
              have w42: -(wci 2 τ)<=(0:ℤ):=by clear*-f15 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
              have w43: -(wci 2 τ)+τ-2<=(0:ℤ):=by clear*-f16 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
              have w67: -φ+1<=(0:ℤ):=by clear*-hh5 zP dv ht;omega
              have w71: -4*a-20*ρ+8*τ-4*H+4*y<=(0:ℤ):=by clear*-f31 zP dv ht;omega
              have w72: -a+2<=(0:ℤ):=by clear*-hh10 zP dv ht;omega
              have w73: -((a)/2)+1<=(0:ℤ):=by clear*-hh11 zP dv ht;omega
              exact δo 1 w2 w42 zL w71 w43 w3 w6 w67 w72 w7 w73
          ·exact δq 25 bad f9 f10 f31 f6.2 hh5 f4.2 hh8 f13 f15 f20 f30
          ·exact δq 22 bad f9 f10 f31 f6.2 f13 hh5 f4.2 f15 hh8 f20 f30
   ·obtain hh3|hh3:=lt_or_ge (t+4*τ-y) 1
    ·obtain f20|f20:=f20
     ·exact δl 13 bad f9 f10 f19.1 f14 hh0 f5 f30 f13 f15 f20
     ·exact δp 14 bad f14 hh3 f6.1 f20 f9 f10 hh0 f5 f30 f13 f15
    ·obtain hh4|hh4:=lt_or_ge (a+y+ρ-2*τ) 0
     ·obtain hh5|hh5:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
      ·obtain f45|f45|f45|f45|f45|f45|f45|f45:=f45
       ·exact δl 13 bad f9 f10 f19.1 f14 hh0 f5 f30 f13 f15 f45
       ·exact δe 0 f13 f6.1 f19.1 f7 f45
       ·exact δf 12 f14 f45 f33.2 f7 f19.1 hh5
       ·exact δf 8 f14 f33.2 f45 f7 hh5 f19.1
       ·exact δc 12 f45 hh3
       ·exact δi 18 f13 f14 f6.1 f45 f33.2 f19.1 f7 hh5
       ·exact δd 7 f45 hh4
       ·obtain hh7|hh7:=lt_or_ge ρ 1
        ·exact δl 14 bad f9 f10 f19.1 f14 hh0 f5 f13 f15 f30 hh7
        ·obtain f48|f48|f48|f48|f48|f48|f48|f48|f48:=f48
         ·exact δl 17 bad f9 f10 f19.1 hh0 f4.2 f13 f15 f48 f7 hh7
         ·exact δe 0 f13 f6.1 f19.1 f7 f48
         ·exact δl 5 bad f9 f19.1 f10 f48 hh0 f5 f13 f15 f7 hh7
         ·exact δc 20 f19.1 f48 f7 hh7
         ·exact δc 12 f48 hh3
         ·exact δr 3 bad f9 f10 hh0 f5 f48 f6.1 f15 f19.1 f13 f7 hh7
         ·exact δd 7 f48 hh4
         ·obtain hh9|hh9:=lt_or_ge φ 2
          ·obtain f20|f20:=f20
           ·exact δl 17 bad f9 f10 f19.1 hh0 f4.2 f13 f15 f20 f7 hh7
           ·exact δl 11 bad f9 f10 f5 f48 f30 f13 f15 f20 hh9 hh7
          ·obtain hh10|hh10:=lt_or_ge (2*a+5*ρ-2*τ) 2
           ·obtain hh11|hh11:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
            ·obtain hh12|hh12:=lt_or_ge τ 3
             ·exact δg 4 f19.1 f45 f7 hh7 hh11 hh12
             ·obtain hh13|hh13:=lt_or_ge (τ/2) 2
              ·exact δb 5 f11.2 hh12 hh13
              ·obtain f104|f104|f104:=f104
               ·exact δb 6 f104 f11.1 hh13
               ·obtain f20|f20:=f20
                ·exact δa 2 f20 hh12
                ·have ht6:6<=τ:=by clear*-f104 dv;omega
                 have hphi:8*τ-6<=5*φ:=by clear*-f48 f30 f7 f19 f20 hh10;omega
                 exact δl 20 bad f9 hphi f10 f19.1 f14 f5 f30 f16 ht6 f13
               ·have divided:τ % 4=0\/τ % 4=2:=by clear*-dv;omega
                rcases divided with zP|zP
                ·have zL:1567612*a+6392000*ρ-4006424*τ+1443200*H+138272*y+1450624*(wci 2 τ)+413600*φ+56791*i+224671*m+1978376*((a)/2) < 0:=by clear*-zB;omega
                 have w2: -m<=(0:ℤ):=by clear*-mn zP dv ht;omega
                 have w3: -i<=(0:ℤ):=by clear*-hn zP dv ht;omega
                 have w6: -H<=(0:ℤ):=by clear*-mh zP dv ht;omega
                 have w8:y-1<=(0:ℤ):=by clear*-yh zP dv ht;omega
                 have w9: -8*a-20*ρ+8*τ<=(0:ℤ):=by clear*-d zP dv ht;omega
                 have w25: -2*((a)/2)<=(0:ℤ):=by clear*-f5 zP dv ht;omega
                 have w33: -τ+2*((τ)/2)<=(0:ℤ):=by clear*-f11 zP dv ht;omega
                 have w64:a<=(0:ℤ):=by clear*-f30 zP dv ht;omega
                 have w70: -φ-a-y-ρ+2*τ-1<=(0:ℤ):=by clear*-f48 zP dv ht;omega
                 have w75: -((τ)/2)+2<=(0:ℤ):=by clear*-hh13 zP dv ht;omega
                 have w76: -(wci 2 τ)+τ<=(0:ℤ):=by clear*-f104 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                 exact δx 19 w2 zL w3 w70 w8 w9 w25 w76 w33 w6 w64 w75
                ·have w76: -(wci 2 τ)+τ<=(0:ℤ):=by clear*-f104 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                 have w87:(wci 2 τ)-τ<=(-2:ℤ):=by clear*-zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                 exact δb 0 w76 w87
            ·obtain f20|f20:=f20
             ·exact δl 18 bad f9 f10 f19.1 hh9 f4.2 f13 f15 f20 f7 hh7
             ·exact δq 29 bad f9 f10 f5 f33.1 f30 hh9 f13 f15 f20 hh11 hh7
           ·have divided:τ % 4=0\/τ % 4=2:=by clear*-dv;omega
            rcases divided with zP|zP
            ·have zL:1567612*a+6392000*ρ-4006424*τ+1443200*H+138272*y+1450624*(wci 2 τ)+413600*φ+56791*i+224671*m+1978376*((a)/2) < 0:=by clear*-zB;omega
             have w2: -m<=(0:ℤ):=by clear*-mn zP dv ht;omega
             have w3: -i<=(0:ℤ):=by clear*-hn zP dv ht;omega
             have w6: -H<=(0:ℤ):=by clear*-mh zP dv ht;omega
             have w7: -y<=(0:ℤ):=by clear*-yl zP dv ht;omega
             have w25: -2*((a)/2)<=(0:ℤ):=by clear*-f5 zP dv ht;omega
             have w64:a<=(0:ℤ):=by clear*-f30 zP dv ht;omega
             have w69: -ρ+1<=(0:ℤ):=by clear*-hh7 zP dv ht;omega
             have w71: -φ+2<=(0:ℤ):=by clear*-hh9 zP dv ht;omega
             have w72: -2*a-5*ρ+2*τ+2<=(0:ℤ):=by clear*-hh10 zP dv ht;omega
             have w84: -(wci 2 τ)+τ<=(0:ℤ):=by clear*-zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
             exact δo 9 w2 zL w84 w72 w69 w3 w7 w71 w25 w64 w6
            ·have zL:1567612*a+6392000*ρ-4006424*τ+1443200*H+138272*y+1450624*(wci 2 τ)+413600*φ+56791*i+224671*m+1978376*((a)/2) < 0:=by clear*-zB;omega
             have w2: -m<=(0:ℤ):=by clear*-mn zP dv ht;omega
             have w3: -i<=(0:ℤ):=by clear*-hn zP dv ht;omega
             have w6: -H<=(0:ℤ):=by clear*-mh zP dv ht;omega
             have w7: -y<=(0:ℤ):=by clear*-yl zP dv ht;omega
             have w25: -2*((a)/2)<=(0:ℤ):=by clear*-f5 zP dv ht;omega
             have w42: -(wci 2 τ)<=(0:ℤ):=by clear*-f15 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
             have w43: -(wci 2 τ)+τ-2<=(0:ℤ):=by clear*-f16 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
             have w64:a<=(0:ℤ):=by clear*-f30 zP dv ht;omega
             have w71: -φ+2<=(0:ℤ):=by clear*-hh9 zP dv ht;omega
             have w72: -2*a-5*ρ+2*τ+2<=(0:ℤ):=by clear*-hh10 zP dv ht;omega
             exact δo 5 w2 w42 zL w43 w72 w3 w7 w71 w25 w64 w6
         ·obtain f20|f20:=f20
          ·exact δl 17 bad f9 f10 f19.1 hh0 f4.2 f13 f15 f20 f7 hh7
          ·obtain hh10|hh10:=lt_or_ge (t+4*τ-y) 7
           ·exact δr 5 bad f9 f10 hh10 f6.1 f20 hh0 f5 f13 f15 f7 hh7
           ·obtain hh11|hh11:=lt_or_ge (2*a+5*ρ-2*τ) 2
            ·obtain hh12|hh12:=lt_or_ge φ 1
             ·exact δr 1 bad f9 f10 f5 f15 f48 hh10 f6.1 f20 f13 f30 hh12
             ·obtain hh13|hh13:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
              ·obtain hh14|hh14:=lt_or_ge τ 3
               ·exact δg 4 f19.1 f45 f7 hh7 hh13 hh14
               ·obtain hh15|hh15:=lt_or_ge (τ/2) 2
                ·exact δb 5 f11.2 hh14 hh15
                ·obtain f104|f104|f104:=f104
                 ·exact δb 6 f104 f11.1 hh15
                 ·obtain hh17|hh17:=lt_or_ge (τ/2) 3
                  ·exact δb 8 f104 f11.2 hh17
                  ·obtain hh18|hh18:=lt_or_ge ρ 3
                   ·exact δd 14 f11.1 f14 f30 hh17 hh18
                   ·obtain f108|f108|f108:=f108
                    ·exact δp 10 bad f48 f6.1 f19.1 f9 f10 f5 f13 f16 f7 f108 hh18
                    ·obtain hh20|hh20:=lt_or_ge (τ/2) 5
                     ·exact δb 9 f108 f11.2 hh20
                     ·linarith only[bad,f10,f11,f13,f14,f16,f19,f30,f48,f5,f6,f9,hh20]
                    ·have divided:τ % 4=0\/τ % 4=2:=by clear*-dv;omega
                     rcases divided with zP|zP
                     ·have zL:1567612*a+6392000*ρ-4006424*τ+1443200*H+138272*y+1450624*(wci 2 τ)+413600*φ+56791*i+224671*m+1978376*((a)/2) < 0:=by clear*-zB;omega
                      have w2: -m<=(0:ℤ):=by clear*-mn zP dv ht;omega
                      have w3: -i<=(0:ℤ):=by clear*-hn zP dv ht;omega
                      have w5: -2*t+a+H+y<=(0:ℤ):=by clear*-tt0 zP dv ht;omega
                      have w6: -H<=(0:ℤ):=by clear*-mh zP dv ht;omega
                      have w7: -y<=(0:ℤ):=by clear*-yl zP dv ht;omega
                      have w9: -8*a-20*ρ+8*τ<=(0:ℤ):=by clear*-d zP dv ht;omega
                      have w25: -2*((a)/2)<=(0:ℤ):=by clear*-f5 zP dv ht;omega
                      have w64:a<=(0:ℤ):=by clear*-f30 zP dv ht;omega
                      have w70: -2*φ-a-y-ρ+2*τ+t-2<=(0:ℤ):=by clear*-f48 zP dv ht;omega
                      have w80: -ρ+3<=(0:ℤ):=by clear*-hh18 zP dv ht;omega
                      have w81: -(wci 2 τ)+τ<=(0:ℤ):=by clear*-f108 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                      exact δx 17 w2 zL w3 w70 w5 w7 w81 w9 w25 w64 w80 w6
                     ·have w81: -(wci 2 τ)+τ<=(0:ℤ):=by clear*-f108 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                      have w92:(wci 2 τ)-τ<=(-2:ℤ):=by clear*-zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                      exact δb 0 w81 w92
                 ·have divided:τ % 4=0\/τ % 4=2:=by clear*-dv;omega
                  rcases divided with zP|zP
                  ·have zL:1567612*a+6392000*ρ-4006424*τ+1443200*H+138272*y+1450624*(wci 2 τ)+413600*φ+56791*i+224671*m+1978376*((a)/2) < 0:=by clear*-zB;omega
                   have w2: -m<=(0:ℤ):=by clear*-mn zP dv ht;omega
                   have w3: -i<=(0:ℤ):=by clear*-hn zP dv ht;omega
                   have w5: -2*t+a+H+y<=(0:ℤ):=by clear*-tt0 zP dv ht;omega
                   have w6: -H<=(0:ℤ):=by clear*-mh zP dv ht;omega
                   have w7: -y<=(0:ℤ):=by clear*-yl zP dv ht;omega
                   have w9: -8*a-20*ρ+8*τ<=(0:ℤ):=by clear*-d zP dv ht;omega
                   have w25: -2*((a)/2)<=(0:ℤ):=by clear*-f5 zP dv ht;omega
                   have w33: -τ+2*((τ)/2)<=(0:ℤ):=by clear*-f11 zP dv ht;omega
                   have w64:a<=(0:ℤ):=by clear*-f30 zP dv ht;omega
                   have w70: -2*φ-a-y-ρ+2*τ+t-2<=(0:ℤ):=by clear*-f48 zP dv ht;omega
                   have w77: -((τ)/2)+2<=(0:ℤ):=by clear*-hh15 zP dv ht;omega
                   have w78: -(wci 2 τ)+τ<=(0:ℤ):=by clear*-f104 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                   linarith only[w2,w3,w5,w6,w7,w9,w25,w33,w64,w70,w77,w78,zL]
                  ·have w78: -(wci 2 τ)+τ<=(0:ℤ):=by clear*-f104 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                   have w89:(wci 2 τ)-τ<=(-2:ℤ):=by clear*-zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                   exact δb 0 w78 w89
              ·exact δq 28 bad f9 f10 f5 f33.1 f30 hh12 f13 f15 f20 hh13 hh7
            ·obtain hh12|hh12:=lt_or_ge (a+y+ρ-2*τ) (-2)
             ·obtain hh13|hh13:=lt_or_ge φ 1
              ·exact δi 22 f13 f6.1 f48 hh12 f19.1 f7 hh13
              ·have divided:τ % 4=0\/τ % 4=2:=by clear*-dv;omega
               rcases divided with zP|zP
               ·have zL:1567612*a+6392000*ρ-4006424*τ+1443200*H+138272*y+1450624*(wci 2 τ)+413600*φ+56791*i+224671*m+1978376*((a)/2) < 0:=by clear*-zB;omega
                have w2: -m<=(0:ℤ):=by clear*-mn zP dv ht;omega
                have w3: -i<=(0:ℤ):=by clear*-hn zP dv ht;omega
                have w6: -H<=(0:ℤ):=by clear*-mh zP dv ht;omega
                have w7: -y<=(0:ℤ):=by clear*-yl zP dv ht;omega
                have w25: -2*((a)/2)<=(0:ℤ):=by clear*-f5 zP dv ht;omega
                have w64:a<=(0:ℤ):=by clear*-f30 zP dv ht;omega
                have w73: -2*a-5*ρ+2*τ+2<=(0:ℤ):=by clear*-hh11 zP dv ht;omega
                have w74:a+y+ρ-2*τ+2<=(-1:ℤ):=by clear*-hh12 zP dv ht;omega
                have w75: -φ+1<=(0:ℤ):=by clear*-hh13 zP dv ht;omega
                have w87: -(wci 2 τ)+τ<=(0:ℤ):=by clear*-zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                exact δn 25 w2 w74 zL w73 w87 w3 w7 w75 w25 w64 w6
               ·have zL:1567612*a+6392000*ρ-4006424*τ+1443200*H+138272*y+1450624*(wci 2 τ)+413600*φ+56791*i+224671*m+1978376*((a)/2) < 0:=by clear*-zB;omega
                have w2: -m<=(0:ℤ):=by clear*-mn zP dv ht;omega
                have w3: -i<=(0:ℤ):=by clear*-hn zP dv ht;omega
                have w6: -H<=(0:ℤ):=by clear*-mh zP dv ht;omega
                have w7: -y<=(0:ℤ):=by clear*-yl zP dv ht;omega
                have w25: -2*((a)/2)<=(0:ℤ):=by clear*-f5 zP dv ht;omega
                have w43: -(wci 2 τ)+τ-2<=(0:ℤ):=by clear*-f16 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                have w64:a<=(0:ℤ):=by clear*-f30 zP dv ht;omega
                have w73: -2*a-5*ρ+2*τ+2<=(0:ℤ):=by clear*-hh11 zP dv ht;omega
                have w74:a+y+ρ-2*τ+2<=(-1:ℤ):=by clear*-hh12 zP dv ht;omega
                have w75: -φ+1<=(0:ℤ):=by clear*-hh13 zP dv ht;omega
                exact δn 29 w2 w74 zL w43 w73 w3 w7 w75 w25 w64 w6
             ·exact δq 4 bad f9 f10 hh12 hh10 f6.2 f13 hh0 f5 f15 f20 f30
      ·exact δf 17 f33.1 hh4 hh5
     ·obtain f20|f20:=f20
      ·exact δl 13 bad f9 f10 f19.1 f14 hh0 f5 f30 f13 f15 f20
      ·exact δq 12 bad f9 f10 hh4 hh3 f6.2 f13 hh0 f5 f15 f20 f30
  ·obtain hh2|hh2:=lt_or_ge (t+4*τ-y) 1
   ·obtain f20|f20:=f20
    ·exact δl 2 bad f14 f22 f5 f9 f10 f19.1 f13 hh0 f15 f20
    ·exact δp 11 bad f14 f22 hh2 f6.1 f5 f20 f9 f10 hh0 f13 f15
   ·obtain hh3|hh3:=lt_or_ge (a+y+ρ-2*τ) 0
    ·obtain hh4|hh4:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
     ·obtain f45|f45|f45|f45|f45|f45|f45|f45:=f45
      ·exact δp 12 bad f14 f5 f33.2 f9 f10 hh0 f13 f15 f19.1 f45 hh4
      ·exact δe 0 f13 f6.1 f19.1 f7 f45
      ·exact δf 12 f14 f45 f33.2 f7 f19.1 hh4
      ·exact δf 8 f14 f33.2 f45 f7 hh4 f19.1
      ·exact δc 12 f45 hh2
      ·exact δi 18 f13 f14 f6.1 f45 f33.2 f19.1 f7 hh4
      ·exact δd 7 f45 hh3
      ·obtain hh6|hh6:=lt_or_ge ρ 1
       ·obtain f48|f48|f48|f48|f48|f48|f48|f48|f48:=f48
        ·exact δp 13 bad f14 f5 f45 f9 f10 hh0 f13 f15 f19.1 f48 hh4
        ·exact δe 0 f13 f6.1 f19.1 f7 f48
        ·exact δf 13 f14 f48 f45 f19.1 hh4 hh6
        ·exact δf 11 f14 f48 f45 f19.1 hh4 hh6
        ·exact δc 12 f48 hh2
        ·exact δi 3 f14 f22 f6.1 f48 f45 f19.1 hh4 hh6
        ·exact δd 7 f48 hh3
        ·obtain hh8|hh8:=lt_or_ge (a/2) 1
         ·exact δi 4 f14 f45 f19.1 f3.1 f4.2 hh4 hh8 hh6
         ·first | linarith only[bad,f10,f15,f16,f19,f22,f3,f4,f9,hh0,hh6,hh8] | (unfold wci ucQ at zB;split_ifs at zB<;>omega)
        ·obtain hh8|hh8:=lt_or_ge (a/2) 1
         ·exact δi 4 f14 f45 f19.1 f3.1 f4.2 hh4 hh8 hh6
         ·first | linarith only[bad,f10,f15,f16,f19,f22,f3,f4,f9,hh0,hh6,hh8] | (unfold wci ucQ at zB;split_ifs at zB<;>omega)
       ·obtain f48|f48|f48|f48|f48|f48|f48|f48|f48:=f48
        ·exact δl 17 bad f9 f10 f19.1 hh0 f4.2 f13 f15 f48 f7 hh6
        ·exact δe 0 f13 f6.1 f19.1 f7 f48
        ·exact δl 5 bad f9 f19.1 f10 f48 hh0 f5 f13 f15 f7 hh6
        ·exact δc 20 f19.1 f48 f7 hh6
        ·exact δc 12 f48 hh2
        ·exact δr 3 bad f9 f10 hh0 f5 f48 f6.1 f15 f19.1 f13 f7 hh6
        ·exact δd 7 f48 hh3
        ·obtain hh8|hh8:=lt_or_ge φ 2
         ·obtain f20|f20:=f20
          ·exact δl 17 bad f9 f10 f19.1 hh0 f4.2 f13 f15 f20 f7 hh6
          ·exact δl 8 bad f9 f10 f48 f5 f4.2 f13 f15 f20 hh8 hh6
         ·obtain hh9|hh9:=lt_or_ge (2*a+5*ρ-2*τ) 2
          ·obtain hh10|hh10:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
           ·obtain hh11|hh11:=lt_or_ge τ 3
            ·exact δg 4 f19.1 f45 f7 hh6 hh10 hh11
            ·obtain hh12|hh12:=lt_or_ge (τ/2) 2
             ·exact δb 5 f11.2 hh11 hh12
             ·obtain f104|f104|f104:=f104
              ·exact δb 6 f104 f11.1 hh12
              ·obtain f20|f20:=f20
               ·exact δa 2 f20 hh11
               ·obtain hh15|hh15:=lt_or_ge (τ/2) 3
                ·exact δb 8 f104 f11.2 hh15
                ·exact δq 8 bad f9 f10 f48 f5 f22 hh6 f13 f20 f16 f11.1 hh15
              ·have divided:τ % 4=0\/τ % 4=2:=by clear*-dv;omega
               rcases divided with zP|zP
               ·have zL:1567612*a+6392000*ρ-4006424*τ+1443200*H+138272*y+1450624*(wci 2 τ)+413600*φ+56791*i+224671*m+1978376*((a)/2) < 0:=by clear*-zB;omega
                have w2: -m<=(0:ℤ):=by clear*-mn zP dv ht;omega
                have w3: -i<=(0:ℤ):=by clear*-hn zP dv ht;omega
                have w6: -H<=(0:ℤ):=by clear*-mh zP dv ht;omega
                have w8:y-1<=(0:ℤ):=by clear*-yh zP dv ht;omega
                have w19:a-2*((a)/2)<=(1:ℤ):=by clear*-f3 zP dv ht;omega
                have w25: -2*((a)/2)<=(0:ℤ):=by clear*-f5 zP dv ht;omega
                have w33: -τ+2*((τ)/2)<=(0:ℤ):=by clear*-f11 zP dv ht;omega
                have w63: -4*a-20*ρ+8*τ-4*H<=(0:ℤ):=by clear*-f22 zP dv ht;omega
                have w69: -φ-a-y-ρ+2*τ-1<=(0:ℤ):=by clear*-f48 zP dv ht;omega
                have w74: -((τ)/2)+2<=(0:ℤ):=by clear*-hh12 zP dv ht;omega
                have w75: -(wci 2 τ)+τ<=(0:ℤ):=by clear*-f104 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                exact δx 20 w2 zL w3 w69 w63 w19 w6 w8 w25 w75 w33 w74
               ·have w75: -(wci 2 τ)+τ<=(0:ℤ):=by clear*-f104 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                have w86:(wci 2 τ)-τ<=(-2:ℤ):=by clear*-zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                exact δb 0 w75 w86
           ·obtain f20|f20:=f20
            ·exact δl 18 bad f9 f10 f19.1 hh8 f4.2 f13 f15 f20 f7 hh6
            ·exact δq 17 bad f9 f10 f33.1 f5 f4.2 hh8 f13 f15 f20 hh10 hh6
          ·obtain hh10|hh10:=lt_or_ge (a+y+ρ-2*τ) (-2)
           ·obtain hh11|hh11:=lt_or_ge τ 3
            ·exact δe 3 f19.1 hh9 hh10 f7 hh11
            ·obtain f20|f20:=f20
             ·exact δa 2 f20 hh11
             ·obtain hh13|hh13:=lt_or_ge (τ/2) 2
              ·exact δb 5 f11.2 hh11 hh13
              ·exact δq 6 bad f9 f10 f48 f16 hh9 f11.1 f20 f4.2 hh13 hh6 f13
           ·obtain f20|f20:=f20
            ·exact δl 18 bad f9 f10 f19.1 hh8 f4.2 f13 f15 f20 f7 hh6
            ·exact δl 6 bad f9 f10 hh10 f5 f4.2 hh8 f13 f15 f20 hh6
        ·obtain f20|f20:=f20
         ·exact δl 17 bad f9 f10 f19.1 hh0 f4.2 f13 f15 f20 f7 hh6
         ·obtain hh9|hh9:=lt_or_ge (t+4*τ-y) 7
          ·exact δr 5 bad f9 f10 hh9 f6.1 f20 hh0 f5 f13 f15 f7 hh6
          ·obtain hh10|hh10:=lt_or_ge (2*a+5*ρ-2*τ) 2
           ·obtain hh11|hh11:=lt_or_ge φ 1
            ·exact δr 6 bad hh9 f5 f48 f6.1 f9 f10 f20 f13 f15 hh11 hh6
            ·obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
             ·obtain hh13|hh13:=lt_or_ge τ 3
              ·exact δg 4 f19.1 f45 f7 hh6 hh12 hh13
              ·obtain hh14|hh14:=lt_or_ge (τ/2) 2
               ·exact δb 5 f11.2 hh13 hh14
               ·obtain f104|f104|f104:=f104
                ·exact δb 6 f104 f11.1 hh14
                ·obtain hh16|hh16:=lt_or_ge (τ/2) 3
                 ·exact δb 8 f104 f11.2 hh16
                 ·obtain hh17|hh17:=lt_or_ge ρ 3
                  ·obtain hh18|hh18:=lt_or_ge (ρ/2) 1
                   ·linarith only[bad,f10,f11,f12,f14,f16,f19,f22,f4,f9,hh11,hh16,hh18]
                   ·obtain hh19|hh19:=lt_or_ge ((a+y+ρ-2*τ)/2) (-4)
                    ·linarith only[bad,f10,f14,f16,f19,f22,f4,f45,f48,f6,f9,hh17,hh19]
                    ·linarith only[bad,f10,f11,f12,f13,f16,f20,f33,f4,f48,f6,f9,hh16,hh18,hh19]
                  ·obtain f108|f108|f108:=f108
                   ·exact δp 10 bad f48 f6.1 f19.1 f9 f10 f5 f13 f16 f7 f108 hh17
                   ·obtain hh19|hh19:=lt_or_ge (τ/2) 5
                    ·exact δb 9 f108 f11.2 hh19
                    ·linarith only[bad,f10,f11,f13,f14,f16,f19,f22,f48,f5,f6,f9,hh19]
                   ·have divided:τ % 4=0\/τ % 4=2:=by clear*-dv;omega
                    rcases divided with zP|zP
                    ·have zL:1567612*a+6392000*ρ-4006424*τ+1443200*H+138272*y+1450624*(wci 2 τ)+413600*φ+56791*i+224671*m+1978376*((a)/2) < 0:=by clear*-zB;omega
                     have w2: -m<=(0:ℤ):=by clear*-mn zP dv ht;omega
                     have w3: -i<=(0:ℤ):=by clear*-hn zP dv ht;omega
                     have w5: -2*t+a+H+y<=(0:ℤ):=by clear*-tt0 zP dv ht;omega
                     have w6: -H<=(0:ℤ):=by clear*-mh zP dv ht;omega
                     have w7: -y<=(0:ℤ):=by clear*-yl zP dv ht;omega
                     have w9: -8*a-20*ρ+8*τ<=(0:ℤ):=by clear*-d zP dv ht;omega
                     have w25: -2*((a)/2)<=(0:ℤ):=by clear*-f5 zP dv ht;omega
                     have w63: -4*a-20*ρ+8*τ-4*H<=(0:ℤ):=by clear*-f22 zP dv ht;omega
                     have w69: -2*φ-a-y-ρ+2*τ+t-2<=(0:ℤ):=by clear*-f48 zP dv ht;omega
                     have w79: -ρ+3<=(0:ℤ):=by clear*-hh17 zP dv ht;omega
                     have w80: -(wci 2 τ)+τ<=(0:ℤ):=by clear*-f108 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                     exact δx 9 w2 w9 zL w69 w5 w63 w80 w3 w7 w6 w25 w79
                    ·have w80: -(wci 2 τ)+τ<=(0:ℤ):=by clear*-f108 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                     have w91:(wci 2 τ)-τ<=(-2:ℤ):=by clear*-zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                     exact δb 0 w80 w91
                ·have divided:τ % 4=0\/τ % 4=2:=by clear*-dv;omega
                 rcases divided with zP|zP
                 ·have zL:1567612*a+6392000*ρ-4006424*τ+1443200*H+138272*y+1450624*(wci 2 τ)+413600*φ+56791*i+224671*m+1978376*((a)/2) < 0:=by clear*-zB;omega
                  have w2: -m<=(0:ℤ):=by clear*-mn zP dv ht;omega
                  have w3: -i<=(0:ℤ):=by clear*-hn zP dv ht;omega
                  have w5: -2*t+a+H+y<=(0:ℤ):=by clear*-tt0 zP dv ht;omega
                  have w6: -H<=(0:ℤ):=by clear*-mh zP dv ht;omega
                  have w7: -y<=(0:ℤ):=by clear*-yl zP dv ht;omega
                  have w9: -8*a-20*ρ+8*τ<=(0:ℤ):=by clear*-d zP dv ht;omega
                  have w25: -2*((a)/2)<=(0:ℤ):=by clear*-f5 zP dv ht;omega
                  have w33: -τ+2*((τ)/2)<=(0:ℤ):=by clear*-f11 zP dv ht;omega
                  have w63: -4*a-20*ρ+8*τ-4*H<=(0:ℤ):=by clear*-f22 zP dv ht;omega
                  have w69: -2*φ-a-y-ρ+2*τ+t-2<=(0:ℤ):=by clear*-f48 zP dv ht;omega
                  have w76: -((τ)/2)+2<=(0:ℤ):=by clear*-hh14 zP dv ht;omega
                  have w77: -(wci 2 τ)+τ<=(0:ℤ):=by clear*-f104 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                  linarith only[w2,w3,w5,w6,w7,w9,w25,w33,w63,w69,w76,w77,zL]
                 ·have w77: -(wci 2 τ)+τ<=(0:ℤ):=by clear*-f104 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                  have w88:(wci 2 τ)-τ<=(-2:ℤ):=by clear*-zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                  exact δb 0 w77 w88
             ·exact δq 16 bad f9 f10 f33.1 f5 f4.2 hh11 f13 f15 f20 hh12 hh6
           ·obtain hh11|hh11:=lt_or_ge (a+y+ρ-2*τ) (-2)
            ·obtain hh12|hh12:=lt_or_ge φ 1
             ·exact δi 22 f13 f6.1 f48 hh11 f19.1 f7 hh12
             ·obtain hh13|hh13:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
              ·obtain f104|f104|f104:=f104
               ·obtain hh15|hh15:=lt_or_ge (τ/2) 2
                ·exact δh 7 f11.2 f45 f19.1 f7 hh6 hh13 hh15
                ·exact δb 6 f104 f11.1 hh15
               ·obtain hh15|hh15:=lt_or_ge (τ/2) 3
                ·exact δb 8 f104 f11.2 hh15
                ·linarith only[bad,f10,f11,f13,f16,f19,f4,f48,f6,f9,hh10,hh15,hh6]
               ·have divided:τ % 4=0\/τ % 4=2:=by clear*-dv;omega
                rcases divided with zP|zP
                ·have zL:1567612*a+6392000*ρ-4006424*τ+1443200*H+138272*y+1450624*(wci 2 τ)+413600*φ+56791*i+224671*m+1978376*((a)/2) < 0:=by clear*-zB;omega
                 have w2: -m<=(0:ℤ):=by clear*-mn zP dv ht;omega
                 have w3: -i<=(0:ℤ):=by clear*-hn zP dv ht;omega
                 have w5: -2*t+a+H+y<=(0:ℤ):=by clear*-tt0 zP dv ht;omega
                 have w6: -H<=(0:ℤ):=by clear*-mh zP dv ht;omega
                 have w7: -y<=(0:ℤ):=by clear*-yl zP dv ht;omega
                 have w19:a-2*((a)/2)<=(1:ℤ):=by clear*-f3 zP dv ht;omega
                 have w25: -2*((a)/2)<=(0:ℤ):=by clear*-f5 zP dv ht;omega
                 have w67: -2*((a+ρ-2*τ+y)/2)+a+y+ρ-2*τ<=(0:ℤ):=by clear*-f45 zP dv ht;omega
                 have w69: -2*φ-a-y-ρ+2*τ+t-2<=(0:ℤ):=by clear*-f48 zP dv ht;omega
                 have w72: -2*a-5*ρ+2*τ+2<=(0:ℤ):=by clear*-hh10 zP dv ht;omega
                 have w75:((a+ρ-2*τ+y)/2)+1<=(-1:ℤ):=by clear*-hh13 zP dv ht;omega
                 have w76: -(wci 2 τ)+τ<=(0:ℤ):=by clear*-f104 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                 linarith only[w2,w3,w5,w6,w7,w19,w25,w67,w69,w72,w75,w76,zL]
                ·have w76: -(wci 2 τ)+τ<=(0:ℤ):=by clear*-f104 zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                 have w87:(wci 2 τ)-τ<=(-2:ℤ):=by clear*-zP dv ht;first | omega | (unfold wci ucQ at *;split_ifs at *<;>omega)
                 exact δb 0 w76 w87
              ·exact δq 16 bad f9 f10 f33.1 f5 f4.2 hh12 f13 f15 f20 hh13 hh6
            ·exact δq 2 bad f9 f48 f6.1 f10 hh11 f5 f4.2 f13 f15 f20 hh6
     ·exact δf 17 f33.1 hh3 hh4
    ·obtain f20|f20:=f20
     ·exact δl 2 bad f14 f22 f5 f9 f10 f19.1 f13 hh0 f15 f20
     ·obtain f30|f30|f30:=f30
      ·obtain hh6|hh6:=lt_or_ge a 1
       ·exact δq 13 bad f9 f10 hh3 hh2 f6.2 f13 hh0 f5 f15 f20 hh6
       ·obtain hh7|hh7:=lt_or_ge t 1
        ·exact δe 1 f13 f6.1 f19.1 hh6 hh7
        ·obtain hh8|hh8:=lt_or_ge τ 1
         ·exact δp 4 bad f22 f30 f6.2 f9 f10 hh0 f20 f4.2 f15 hh7 hh8
         ·exact δl 1 bad f22 hh3 f9 f10 f13 hh0 f4.2 f15 f20 hh8
      ·exact δl 0 bad f22 hh3 f9 f10 f13 hh0 f4.2 f15 f20 f30
      ·exact δq 12 bad f9 f10 hh3 hh2 f6.2 f13 hh0 f5 f15 f20 f30
theorem qFt {j:ℕ} (lev:j=0):
 zj9 ⟨319600,1443200,0,138272,-1449624,1450624,413600⟩ wgP 2 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have cap:=s.kind
 interval_cases k
 ·have v:=qL6 s div info lev
  norm_num [wgP,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=qHs s div info lev
  norm_num [wgP,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=qIs s div info lev
  by_cases ap:(1:ℤ)<= a<;>norm_num [wgP,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢<;>linarith only[v]
 ·have v:=qSs s div info lev
  norm_num [wgP,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=qHH s div info lev
  norm_num [wgP,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
theorem zxm {W A R H Y₀ S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Y₀ S U C B) (uc:4*U<= W+n0+n1)
 (paid:(⟨6291243,3014490,3936928,989188,56791,280376,224671⟩:Rate).total
  ((⟨319600,1443200,0,138272,-1449624,1450624,413600⟩:Mix).eval
   (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m):
  wcE ⟨6291243,3014490,3936928,989188,56791,280376,224671⟩
   4006410 1000 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold wcE
 simp only[Rate.total,Mix.eval] at paid
 norm_num
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,ha,paid,uc]
end ProximityPrize.SubmissionBinaryLower.ufn.J60
