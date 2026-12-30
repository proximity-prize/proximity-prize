import ProximityPrize.SubmissionBinaryLower.Nr78P
import ProximityPrize.SubmissionBinaryLower.Half78
import ProximityPrize.SubmissionBinaryLower.IntSum73
import ProximityPrize.SubmissionBinaryLower.P6Bill74x0
import ProximityPrize.SubmissionBinaryLower.P6Bill74x1
import ProximityPrize.SubmissionBinaryLower.P6Bill74x2
import ProximityPrize.SubmissionBinaryLower.P6Bill74x3
import ProximityPrize.SubmissionBinaryLower.P6Bill74x4
import ProximityPrize.SubmissionBinaryLower.P6Bill74x5
import ProximityPrize.SubmissionBinaryLower.P6Bill74x6
import ProximityPrize.SubmissionBinaryLower.P6Bill74x7
import ProximityPrize.SubmissionBinaryLower.P6Bill74x8
import ProximityPrize.SubmissionBinaryLower.P6Bill74x9
import ProximityPrize.SubmissionBinaryLower.P6Bill74x10
import ProximityPrize.SubmissionBinaryLower.P6Bill74x11
import ProximityPrize.SubmissionBinaryLower.P6Bill74x12
import ProximityPrize.SubmissionBinaryLower.P6Bill74x13
import ProximityPrize.SubmissionBinaryLower.P6Bill74x14
import ProximityPrize.SubmissionBinaryLower.P6Bill74x15
import ProximityPrize.SubmissionBinaryLower.P6Bill74x16
import ProximityPrize.SubmissionBinaryLower.P6Bill74x17
import ProximityPrize.SubmissionBinaryLower.P6Bill74x18
import ProximityPrize.SubmissionBinaryLower.P6Bill74x19
import ProximityPrize.SubmissionBinaryLower.P6Bill74x20
import ProximityPrize.SubmissionBinaryLower.P6Bill74x21
import ProximityPrize.SubmissionBinaryLower.P6Bill74x22
import ProximityPrize.SubmissionBinaryLower.P6Bill74x23
import ProximityPrize.SubmissionBinaryLower.P6Bill74x24
import ProximityPrize.SubmissionBinaryLower.P6Bill74x25
import ProximityPrize.SubmissionBinaryLower.P6Bill74x26
import ProximityPrize.SubmissionBinaryLower.P6Bill74x27
import ProximityPrize.SubmissionBinaryLower.P6Bill74x28
import ProximityPrize.SubmissionBinaryLower.P6Bill74x29
import ProximityPrize.SubmissionBinaryLower.P6Bill74x30
import ProximityPrize.SubmissionBinaryLower.P6Bill74x31
import ProximityPrize.SubmissionBinaryLower.P6Site74
import ProximityPrize.SubmissionBinaryLower.P6Global74
import ProximityPrize.SubmissionBinaryLower.CpBoost62
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionNormalized6432
import ProximityPrize.SubmissionBinaryLower.CompanionHaX68
import ProximityPrize.SubmissionBinaryLower.CompanionCharge69
import ProximityPrize.SubmissionBinaryLower.CompanionCharge67
import ProximityPrize.SubmissionBinaryLower.CompanionFourM68
import ProximityPrize.SubmissionBinaryLower.CompanionEight68
import ProximityPrize.SubmissionBinaryLower.CompanionQa65
import ProximityPrize.SubmissionBinaryLower.CompanionEb65
import ProximityPrize.SubmissionBinaryLower.CompanionFourU63
import ProximityPrize.SubmissionBinaryLower.CompanionNqRoot68
import ProximityPrize.SubmissionBinaryLower.CompanionNqFourthFlat68
import ProximityPrize.SubmissionBinaryLower.CompanionNqFourthRoot68
import ProximityPrize.SubmissionBinaryLower.CompanionNrFlat68
import ProximityPrize.SubmissionBinaryLower.CompanionEa64
import ProximityPrize.SubmissionBinaryLower.CompanionNr66
import ProximityPrize.SubmissionBinaryLower.CompanionNq66
import ProximityPrize.SubmissionBinaryLower.CompanionFourM65
import ProximityPrize.SubmissionBinaryLower.CompanionEightF64
import ProximityPrize.SubmissionBinaryLower.CompanionNrRoot67
import ProximityPrize.SubmissionBinaryLower.CompanionQb63
local notation "OB" a:arg => (by clear * - a;omega)
local notation "OF" a:arg b:arg c:arg d:arg e:arg => (by clear * - a b c d e;omega)
local notation "OC" a:arg b:arg => (by clear * - a b;omega)
set_option Elab.async false
set_option linter.all false
section
open ProximityPrize.SubmissionBinaryLower
namespace Cvt0Projection68
def AA:=Int.Internal.Linear.Expr.add
def Ar:=Int.Internal.Linear.Expr.num
def Ak:=Int.Internal.Linear.Expr.var
def AD:=Int.Internal.Linear.Expr.mulL
def AC:=ugQ.Lh.le
def AG:=ugQ.Lh.alt
def AE:=@Lean.RArray.branch ugQ.Lh
def AF:=@Lean.RArray.leaf ugQ.Lh
def AB:=Ar 0
def A0:=Ak 0
def Ex:=AF (AC AB A0)
def Ad:=Ak 1
def Bt:=AD (-1) Ad
def AY:=Ar 1
def FP:=AC AB (AA Bt AY)
def AZ:=Ak 3
def FY:=AF (AC AB AZ)
def Ao:=AD (-1) AZ
def F1:=AC AB (AA Ao AY)
def AR:=Ak 4
def BY:=AD (-1) AR
def Gv:=AF (AC AB (AA BY AY))
def Ae:=Ak 7
def AX:=Ak 8
def BA:=Ak 15
def F2:=AF (AC AB BA)
def AS:=Ak 2
def By:=AD 4 AS
def Bk:=AD 2 AZ
def F3:=AA By Bk
def AK:=Ak 5
def Bn:=AD 4 AK
def BK:=AD (-1) BA
def Gw:=AC AB (AA (AA F3 Bn) BK)
def A4:=Ak 16
def A2:=AD 2 A4
def F4:=AF (AC AB (AA BK A2))
def Ay:=Ak 17
def A9:=Ak 18
def Ap:=AD (-1) A9
def F5:=AF (AC AB (AA Ap AY))
def AJ:=Ak 19
def Cx:=Ak 20
def EF:=AD (-1) Cx
def F6:=AF (AC AB (AA AJ EF))
def BI:=Ak 21
def AU:=AD (-1) AJ
def Bo:=AD (-1) BI
def Eo:=AA (AA A9 AU) Bo
def EG:=AD (-2) A0
def Bf:=AA EG Bt
def F7:=AA Bf By
def DU:=AA F7 Bk
def F8:=AC AB (AA (AA DU AR) AJ)
def EH:=AD 2 A0
def B8:=AA EH Ad
def AI:=Ak 9
def Al:=AD 2 AI
def Ep:=AA B8 Al
def AM:=Ak 13
def Dh:=AA Ep AM
def Aq:=AD (-1) A4
def CJ:=AD (-2) BI
def Fe:=AA (AA (AA Dh Aq) AJ) CJ
def Gy:=AC AB (AA (AA Ep Aq) AJ)
def B2:=AD (-2) AS
def Gz:=AA B8 B2
def DV:=AA Gz Ao
def BJ:=AD (-2) AK
def DW:=AA DV BJ
def HA:=AA DW Al
def HB:=AA HA BA
def Ff:=AA HB AJ
def Fg:=AF (AG Gy (AC AB Ff))
def Fh:=AD 4 A0
def C2:=AD 2 Ad
def Cz:=AA Fh C2
def CD:=AD 5 AI
def AQ:=Ak 10
def Ai:=AD (-2) AQ
def Az:=AD 2 AM
def AP:=Ak 11
def EJ:=AA AS AP
def An:=AD (-2) AI
def EK:=AA Bf An
def AL:=Ak 14
def AT:=AD (-1) AM
def F9:=AA EK AT
def Er:=AA F9 AL
def Fa:=AG (AC AB (AA EK AL)) (AC AB Er)
def BL:=AD (-1) Ae
def Df:=AA AK BL
def B9:=AD 2 AS
def Bz:=AA B9 AZ
def BF:=AD 2 AK
def C1:=AA Bz BF
def A1:=AD (-1) AL
def Fb:=AA (AA (AA C1 AI) Ai) A1
def A8:=AD (-1) AK
def Aa:=AD (-1) AX
def AN:=Ak 6
def AW:=AD (-1) AN
def Ah:=Ak 12
def Aw:=AD (-1) Ah
def Fc:=AF (AC AB (AA Ah Ay))
def Fd:=AD 13 A0
def Dg:=AD 6 Ad
def Am:=AD (-1) AS
def Cy:=AD (-4) AZ
def Gx:=AA (AA (AA Fd Dg) Am) Cy
def Bp:=AD (-4) AK
def EI:=AD 12 AI
def DX:=AD 3 AP
def HI:=AA (AA (AA Gx Bp) EI) DX
def Dk:=AD 4 AL
def HJ:=AA (AA HI (AD 6 AM)) Dk
def B0:=AD (-1) Ay
def HK:=AA (AA HJ B0) (AD 14 AJ)
def Fn:=AA (AA HK (AD (-3) Cx)) (AD (-12) BI)
def Dl:=AD 3 A0
def Ev:=AA Dl Ad
def HL:=AA (AA (AA Ev AS) Al) AP
def CK:=AD 2 AJ
def HM:=AA (AA (AA HL AM) B0) CK
def Fo:=AF (AC AB (AA HM CJ))
def A5:=AD (-1) AQ
def DA:=Ak 27
def EN:=AD (-4) Ad
def Bl:=AD (-4) AS
def EO:=AD (-12) AI
def BT:=AD 8 AQ
def Dm:=AD (-4) AP
def AH:=Ar (-1)
def EP:=AD (-1) DA
def HN:=AC AB (AA AZ AH)
def Ew:=AG HN (AC AB Ao)
def Bq:=AA B2 Ao
def A6:=AD (-1) AI
def HC:=AC AB (AA (AA Dh CJ) AH)
def C3:=AD 2 BI
def Fi:=AG HC (AC AB (AA F9 C3))
def HD:=AC AB (AA (AA Am A4) AH)
def Fj:=AG (AC AB (AA AS Aq)) HD
def Aj:=AD 2 AQ
def C4:=AA AS AK
def C5:=AA Am A8
def HF:=AC AB (AA (AA Am Ay) AH)
def Fk:=AG HF (AC AB (AA AS B0))
def Es:=AA AI A4
def Et:=AA A6 Aq
def Fl:=AG (AC AB (AA Es AH)) (AC AB Et)
def HG:=AC AB (AA Ad AH)
def Eu:=AG HG (AC AB Bt)
def Ac:=Ar (-2)
def A7:=AD (-1) AP
def Bg:=AD 4 AI
def B3:=AD (-4) AI
def Fm:=AG (AC AB (AA AJ AH)) (AC AB AU)
def Di:=AD (-3) AQ
def Dj:=AD 3 AQ
def EL:=AA A0 AI
def BZ:=AD (-1) A0
def EM:=AA BZ A6
def HH:=AA Bf B9
def D1:=AA HH AZ
def D2:=AA D1 BF
def ES:=AA D2 A6
def ET:=AA DW AI
def A3:=AD (-2) A4
def HR:=AC AB (AA AK AH)
def Ey:=AG HR (AC AB A8)
def Ba:=AD 3 AI
def Bb:=AD (-3) AI
def HS:=AC AB (AA (AA Bz AI) AH)
def Fx:=AG HS (AC AB (AA Bq A6))
def Bi:=AD (-2) AZ
def Fy:=AA (AA Bl Bi) AM
def Fz:=AG (AC AB (AA Fy AH)) (AC AB (AA F3 AT))
def C6:=AA Bq BJ
def HT:=AC AB (AA (AA C6 BA) AH)
def GA:=AG (AC AB (AA C1 BK)) HT
def D3:=AD (-4) AQ
def D4:=AD 4 AQ
def HU:=AC AB (AA (AA An AL) AH)
def GB:=AG HU (AC AB (AA Al A1))
def C7:=Ar (-3)
def HV:=AA (AA (AA D2 An) BK) AU
def GC:=AG (AC AB HV) (AC AB (AA Ff AH))
def Bs:=AA BZ Bt
def Do:=AA Bs B9
def Br:=AA A0 Ad
def Dn:=AA Br B2
def HO:=AC AB (AA (AA Dn Ao) AH)
def Fp:=AG (AC AB (AA Do AZ)) HO
def Bh:=AD 2 AN
def CQ:=AD 6 AI
def B4:=AD (-2) AN
def CR:=AD (-6) AI
def Fq:=AG (AC AB (AA AN AH)) (AC AB AW)
def DY:=AD (-3) AS
def DB:=AD 3 AS
def DZ:=AA A0 Am
def D0:=AA BZ AS
def Fr:=AG (AC AB DZ) (AC AB (AA D0 AH))
def Fs:=AG (AC AB Es) (AC AB (AA Et AH))
def Ft:=AG (AC AB AI) (AC AB (AA A6 AH))
def EQ:=AD 2 Ah
def ER:=AD (-2) Ah
def HP:=AC AB (AA (AA C1 Al) AH)
def Fu:=AG HP (AC AB (AA C6 An))
def HQ:=AC AB (AA (AA Bl AM) AH)
def Fv:=AG HQ (AC AB (AA By AT))
def Fw:=AG (AC AB (AA C1 AH)) (AC AB C6)
def BM:=AD (-16) AQ
def BN:=AD (-4) AN
def BG:=AD 4 AN
def AO:=Ak 23
def B1:=AD (-2) AO
def B5:=AD 2 AO
def Bc:=Ak 24
def BS:=Ak 25
def EY:=AD (-2) BS
def B6:=AD 16 AQ
def At:=Ak 29
def CT:=Ak 30
def Bd:=Ak 22
def BO:=AD (-2) Ae
def D7:=Ak 26
def D8:=AD (-1) D7
def Cc:=AD (-6) AK
def D9:=AD 6 AL
def HY:=AD (-8) A0
def EZ:=AA HY EN
def Da:=AD (-8) AI
def Ax:=AD (-2) AL
def BH:=AD (-1) At
def Bj:=AD (-1) BS
def B7:=AD (-8) AQ
def AV:=AD (-1) AO
def GF:=AA A0 B2
def GG:=AA BZ B9
def CF:=AA Dl C2
def D5:=AD (-3) A0
def C8:=AD (-2) Ad
def CE:=AA D5 C8
def EU:=AA C4 AI
def EV:=AA C5 A6
def GD:=AG (AC AB AO) (AC AB (AA AV AH))
def GE:=AD (-4) A0
def Dp:=AA GE C8
def Au:=AD (-2) AP
def BB:=AD (-2) AM
def Dq:=AD (-4) AJ
def D6:=AD (-1) Bd
def As:=AD 2 AP
def Dr:=AD 4 AJ
def C9:=AA AS AZ
def Ca:=AA Am Ao
def Cb:=AD (-2) AJ
def CS:=AD (-1) Bc
def EW:=AA GG AZ
def EX:=AA GF Ao
def Ez:=AA Br Am
def HW:=AA (AA Ez Ao) A8
def FA:=AA (AA HW AI) A4
def FB:=AA Bs AS
def HX:=AA (AA FB AZ) AK
def FC:=AA (AA HX A6) Aq
def Av:=AD 2 AL
def E4:=AA EH C2
def E5:=AA EG C8
def GM:=AA (AA (AA B9 BG) Al) BM
def GN:=AA (AA (AA B2 BN) An) B6
def Ci:=AD (-3) AK
def Cj:=AD 3 AK
def E6:=AA BZ Ad
def E7:=AA A0 Bt
def H0:=AA (AA (AA Br Ao) A8) AP
def GO:=AA (AA (AA H0 AL) CK) Bo
def H1:=AA (AA (AA Bs AZ) AK) A7
def GP:=AA (AA (AA H1 A1) Cb) BI
def GQ:=AA (AA (AA B2 AM) AV) AH
def GR:=AC AB (AA (AA B9 AT) AO)
def Db:=AD (-1) CT
def GS:=AA (AA (AA CF AS) A8) AI
def GT:=AA (AA (AA CE Am) AK) A6
def E8:=AD (-6) A0
def FE:=AD 5 Ad
def BP:=AD 2 Ae
def E9:=AD (-9) AI
def CW:=AD 7 AL
def Dt:=AD 6 A0
def FF:=AD (-5) Ad
def DE:=AD 6 AK
def E0:=AD (-8) AN
def CU:=AD (-7) AL
def Cd:=AD 3 Ad
def Be:=AD 3 AL
def DC:=AD (-3) Ad
def Bu:=AD (-3) AL
def E1:=AD (-3) AP
def Ce:=AD 3 A9
def Cf:=AD (-3) A9
def GH:=AA (AA (AA A8 Ae) A6) B7
def Bm:=AD 3 AZ
def CG:=AD 4 AR
def Ds:=AA E8 DC
def CV:=AD 10 AS
def Cg:=AD 5 AZ
def DD:=AD 10 AK
def CL:=AD (-4) AR
def E2:=AD 8 AS
def Ch:=AD 4 AZ
def E3:=AD 8 AR
def GI:=AA (AA (AA Ds E2) Ch) E3
def Bv:=AD 8 AK
def GJ:=AA Dp By
def GK:=AA (AA (AA GJ AZ) E3) Bv
def FD:=AA GJ Bk
def HZ:=AA FD CG
def GZ:=AA HZ Bn
def G0:=AA (AA (AA B8 A5) AM) A1
def BW:=AD (-2) A9
def BX:=AD 2 A9
def G1:=AA (AA (AA AR A8) AN) AX
def FK:=AD (-10) Ah
def CM:=AD (-2) AR
def H2:=AA DV CM
def G2:=AA H2 BJ
def FL:=AA (AA G2 Bh) Al
def H3:=AA (AA CE By) Bk
def FM:=AA (AA H3 CG) Bn
def H4:=AA (AA CF Bl) Bi
def FN:=AA (AA H4 CL) Bp
def CN:=AD 2 AR
def FO:=AA (AA D1 CN) BF
def Co:=AD (-10) AS
def DM:=AD (-5) AZ
def De:=AD (-10) AK
def Af:=AD (-6) Ae
def BC:=AD (-5) AL
def Ag:=AD 6 Ae
def BD:=AD 5 AL
def G3:=AD 9 A0
def Cp:=AD (-16) AS
def Cq:=AD (-8) AZ
def GU:=AA (AA (AA G3 Cd) Cp) Cq
def DF:=AD (-17) AR
def DG:=AD (-16) AK
def Ck:=AD 3 AN
def DH:=AD 17 AI
def GV:=AD (-9) A0
def Cl:=AD 16 AS
def Cm:=AD 8 AZ
def GW:=AA (AA (AA GV DC) Cl) Cm
def DI:=AD 17 AR
def DJ:=AD 16 AK
def Cn:=AD (-3) AN
def DK:=AD (-17) AI
def FG:=AD 7 A0
def GX:=AA FG Cd
def Dc:=AD (-14) AS
def FH:=AA GX Dc
def BU:=AD (-15) AR
def BQ:=AD 15 AI
def FI:=AD (-7) A0
def GY:=AA FI DC
def Dd:=AD 14 AS
def FJ:=AA GY Dd
def BV:=AD 15 AR
def BR:=AD (-15) AI
def DL:=AD (-7) AZ
def Bw:=AD (-14) AK
def Ha:=AA (AA (AA FH DL) BU) Bw
def Gb:=AA (AA (AA Ha AN) Af) Aa
def DP:=AD 7 AZ
def Bx:=AD 14 AK
def Hb:=AA (AA (AA FJ DP) BV) Bx
def Gc:=AA (AA (AA Hb AW) Ag) AX
def Ec:=AD 5 A0
def DQ:=AD (-12) AS
def CB:=AD (-6) AZ
def Gd:=AA (AA (AA Ec C2) DQ) CB
def Ed:=AD (-13) AR
def Cs:=AD (-12) AK
def Ee:=AD 13 AI
def Ef:=AD (-5) A0
def DR:=AD 12 AS
def CC:=AD 6 AZ
def Ge:=AA (AA (AA Ef C8) DR) CC
def Eg:=AD 13 AR
def Ct:=AD 12 AK
def Eh:=AD (-13) AI
def Hc:=AA A0 A5
def Ei:=AA Hc AP
def Hd:=AA BZ AQ
def Ej:=AA Hd A7
def He:=AA (AA (AA FH CB) BU) Bw
def H5:=AA (AA (AA He AN) Af) Aa
def G4:=AA (AA (AA H5 BQ) BC) A2
def H6:=AA (AA (AA FJ CC) BV) Bx
def H7:=AA (AA (AA H6 AW) Ag) AX
def G5:=AA (AA (AA H7 BR) BD) A3
def CX:=AA Ec Cd
def CY:=AA Ef DC
def Ea:=AD 4 Ad
def Du:=AA FG Ea
def Dv:=AA FI EN
def G6:=AA (AA (AA D1 CG) Bn) B3
def G7:=AA (AA (AA DV CL) Bp) Bg
def FQ:=AA (AA GZ BN) B3
def H8:=AA Cz Bl
def Eb:=AA H8 Bi
def H9:=AA (AA Eb CL) Bp
def FR:=AA (AA H9 BG) Bg
def Cr:=AD 6 AS
def DN:=AD (-6) AS
def CA:=AD (-3) AZ
def G8:=AA (AA (AA Dt Cd) DN) CA
def G9:=AA (AA (AA B8 Am) BY) A8
def Ga:=AA (AA (AA Bf AS) AR) AK
def DO:=AD (-8) AK
def Dw:=AA G3 FE
def FS:=AA Dw Dc
def ED:=AD (-6) AL
def EE:=AA GV FF
def FV:=AA EE Dd
def Gm:=AA (AA (AA A0 CL) Bn) A5
def Gn:=AA (AA (AA BZ CG) Bp) AQ
def Cu:=AD (-11) AR
def DS:=AD 11 AI
def Cv:=AD 11 AR
def DT:=AD (-11) AI
def FW:=AA (AA Dp Cr) Bm
def FX:=AA (AA Cz DN) CA
def Cw:=AD 5 AK
def Go:=AA (AA FD (AD 3 AR)) Cw
def Ek:=AD (-3) AR
def C0:=AD (-5) AK
def Hn:=AA B8 Bl
def El:=AA Hn Bi
def CH:=AD (-4) A9
def Gp:=AA (AD (-11) A0) (AD (-6) Ad)
def CI:=AD 4 A9
def Ho:=AA (AA (AA Du DQ) DM) Cu
def Hp:=AA (AA (AA Ho Cs) AN) Af
def Gq:=AA (AA (AA Hp AX) DS) Ai
def Hq:=AA (AA (AA Dv DR) Cg) Cv
def Hr:=AA (AA (AA Hq Ct) AW) Ag
def Gr:=AA (AA (AA Hr Aa) DT) Aj
def Hf:=AA (AA (AA E5 By) Bk) Bv
def Gf:=AA (AA (AA Hf BN) B3) As
def Hg:=AA (AA (AA E4 Bl) Bi) DO
def Gg:=AA (AA (AA Hg BG) Bg) Au
def CO:=AD 5 AR
def Dx:=AD 7 AK
def CP:=AD (-5) AR
def Dy:=AD (-7) AK
def Gh:=AA (AA (AA CE Cr) Bm) CO
def CZ:=AD (-5) AI
def Gi:=AA (AA (AA CF DN) CA) CP
def FT:=AA (AA Dw Cp) Cq
def FU:=AA (AA EE Cl) Cm
def Gj:=AA (AD (-19) A0) (AD (-10) Ad)
def Gk:=AA (AD 19 A0) (AD 10 Ad)
def Dz:=AD 13 AS
def EA:=AD (-13) AS
def EB:=AD 5 AS
def Hh:=AA (AA (AA Bf EB) Bk) CO
def Hi:=AA (AA (AA Hh Cw) AW) BP
def Hj:=AA (AA (AA Hi CZ) A5) AP
def Gl:=AA (AA (AA Hj AM) AL) A3
def EC:=AD (-5) AS
def Hk:=AA (AA (AA B8 EC) Bi) CP
def Hl:=AA (AA (AA Hk C0) AN) BO
def Hm:=AA (AA (AA Hl CD) AQ) A7
def Gs:=AA (AA (AA Hm AT) A1) A2
def Em:=AD (-7) AR
def Hs:=AA (AA (AA FS CB) BU) Bw
def Gt:=AA (AA (AA Hs AN) Af) Aa
def Ht:=AA (AA (AA FV CC) BV) Bx
def Gu:=AA (AA (AA Ht AW) Ag) AX
def En:=AD (-9) AK
def FZ:=AA Fd (AD 7 Ad)
def F0:=AA (AD (-13) A0) (AD (-7) Ad)
end Cvt0Projection68
end
open Cvt0Projection68
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
def HRv (k l s a d j z p b R v:ℤ):Prop:=
 0≤16*k-2*l-16*s+6*a+4*d-2*j-10*z+60*p-32*b+4*R+8*v
def urg (t:AML) (k l s a d j z p b y R v B u e o E:ℤ):Prop:=match t with
 | .mX=>(0≤-8388580+36*p+(-4)*o+B+(-48)*v+12*(k+4*v)+4*e∧0≤-4194276+92*p+18*R+(-4)*j+8*d+B+(-12)*v+(-14)*s+(-30)*z+(-54)*b+14*a+20*(k+4*v)∧0≤-25165740+156*p+(-12)*o+4*j+8*d+3*B+(-72)*v+(-4)*s+4*z+(-68)*b+36*(k+4*v)+12*e∧0≤-1048576+5*p+(-1)*o+(-1)*d+(-5)*v+s+(-2)*z+(-1)*b+(k+4*v)+e∧(0≤40*p+(-44)*v+(-6)*z+2*a+12*(k+4*v)+4*e+(-4)*o+1*B+ -8388580∨0≤20*p+(-22)*v+(-3)*z+1*a+6*(k+4*v)+1*e+1*B+ -4194276)∧0≤(k+4*v)+(-3)*v+(-1)*s+a+(-2)*z+5*p+(-4)*b+R∧0≤2*a+3*j+10*(k+4*v)-6*(1048576+o-e)-12*d+48*p-43*v-18*z)∨
    (0≤-4194276+92*p+18*R+(-4)*j+8*d+B+(-12)*v+(-14)*s+(-30)*z+(-54)*b+14*a+20*(k+4*v)∧0≤-4194276+18*p+B+(-24)*v+6*(k+4*v)+e∧0≤-100662484+624*p+20*o+16*j+32*d+29*B+(-288)*v+(-16)*s+16*z+(-272)*b+144*(k+4*v)+14*e∧0≤-16777188+80*p+(-12)*o+(-16)*d+B+(-80)*v+16*s+(-32)*z+(-16)*b+16*(k+4*v)+14*e∧(0≤40*p+(-44)*v+(-6)*z+2*a+12*(k+4*v)+4*e+(-4)*o+1*B+ -8388580∨0≤20*p+(-22)*v+(-3)*z+1*a+6*(k+4*v)+1*e+1*B+ -4194276)∧0≤(k+4*v)+(-3)*v+(-1)*s+a+(-2)*z+5*p+(-4)*b+R∧0≤2*a+3*j+10*(k+4*v)-6*(1048576+o-e)-12*d+48*p-43*v-18*z)∨
    (0≤-12582828+76*p+12*R+(-8)*j+24*d+3*B+(-88)*v+(-12)*s+4*z+(-8)*b+12*a+24*(k+4*v)∧0≤-4194276+28*p+4*R+4*d+B+(-32)*v+(-4)*s+(-4)*z+4*a+8*(k+4*v)∧0≤6*p+(-2)*v+(-3)*z+(-4)*b+1*a+1*(k+4*v)+1*R+(-1)*s∧0≤36*p+(-28)*v+(-12)*z+4*a+8*(k+4*v)+2*e+(-2)*o+4*R+2*j+(-4)*d+B+-6291428)
 | .eighth52=>(0≤-3145728+59*p+(-3)*o+2*R+(-5)*j+10*d+(-61)*v+(-16)*s+(-6)*z+(-16)*b+5*a+17*(k+4*v)+3*e∧0≤40*p+8*j+(-12)*d+108*v+(-12)*s+(-12)*z+2*a+9*(k+4*v)∧0≤-2097152+30*p+(-2)*o+2*R+(-3)*j+4*d+(-28)*v+(-6)*s+(-4)*z+(-16)*b+3*a+8*(k+4*v)+2*e∧0≤29*p+2*R+j+(-30)*v+(-10)*s+(-4)*z+(-15)*b+3*a+8*(k+4*v)∧HRv k l s a d j z p b R v∧0≤-1048576+8*(k+4*v)+(-8)*v+(-1)*o+e+(-8)*s+3*a+9*d+(-4)*j+(-5)*z+31*p+(-17)*b+2*R∧0≤a+5*z+(-6)*E+34*p+(-32)*v+(-6)*z+2*a+9*(k+4*v)+2*e+(-2)*o+(-8)*s+-2097152+34*p+(-32)*v+(-6)*z+2*a+9*(k+4*v)+2*e+(-2)*o+(-8)*s+-2097152∧0≤34*p+(-32)*v+(-6)*z+2*a+9*(k+4*v)+2*e+(-2)*o+(-8)*s+-2097152∧0≤3*a+11*(k+4*v)-14*s-9*j+22*d+R+36*p-8*b-7*E-2*z)∨
    (0≤-3145728+59*p+(-3)*o+2*R+(-5)*j+10*d+(-61)*v+(-16)*s+(-6)*z+(-16)*b+5*a+17*(k+4*v)+3*e∧0≤-1048576+31*p+(-1)*o+2*R+(-4)*j+9*d+(-8)*v+(-8)*s+(-5)*z+(-17)*b+3*a+8*(k+4*v)+e∧0≤-1048562+4*p+(-1)*o+(-1)*R+2*j+2*y+2*u+(-2)*d+(-4)*v+(-1)*z+(-2)*b+(k+4*v)+e∧0≤2*k-2*l+s-a+d-z+8*p+y+u-R+7∧0≤20*p+(-20)*v+(-4)*z+(-8)*b+5*(k+4*v)+4*e+(-4)*o+(-2)*R+j+4*y+3*u+-4194283)∨
    (0≤-1048576+31*p+(-1)*o+2*R+(-4)*j+9*d+(-8)*v+(-8)*s+(-5)*z+(-17)*b+3*a+8*(k+4*v)+e∧0≤-1048576+23*p+(-1)*o+R+(-1)*j+3*d+(-27)*v+(-7)*s+(-1)*z+(-8)*b+2*a+7*(k+4*v)+e∧0≤-2097152+17*p+(-2)*o+R+(-3)*d+(-15)*v+(-1)*s+(-5)*z+(-8)*b+2*a+4*(k+4*v)+2*e∧0≤-1048569+5*p+(-1)*o+(-1)*R+2*j+y+u+(-4)*d+(-8)*v+(-1)*s+z+2*(k+4*v)+e∧0≤7*k-5*l+s+2*a+3*d-5*j-4*z+26*p-8*b+R+4*v∧0≤-1048569+2*(k+4*v)+(-8)*v+(-1)*o+e+(-1)*s+d+6*p+y+(-1)*R+u∧0≤-3145728+17*(k+4*v)+(-61)*v+(-3)*o+3*e+(-16)*s+5*a+10*d+(-5)*j+(-6)*z+59*p+(-16)*b+2*R∧0≤81*p+(-64)*v+(-23)*z+5*a+19*(k+4*v)+4*e+(-4)*o+(-17)*s+-4194304∧0≤2*a-3*j+4*d+4*(k+4*v)-2*(1048576+o-e)+R+9*p-5*b-14*E+5*z)
 | .root41=>(0≤-29360017+148*p+(-28)*o+(-8)*R+(-20)*j+37*y+37*u+40*d+(-168)*v+(-20)*s+(-8)*z+20*a+46*(k+4*v)+28*e∧0≤-2097152+10*p+(-2)*o+(-8)*v+(-1)*z+(-1)*b+a+2*(k+4*v)+2*e∧0≤-1048573+5*p+(-1)*o+(-1)*j+y+u+2*d+(-4)*v+(-1)*z+(-1)*b+a+(k+4*v)+e∧0≤3*k-2*l+7*d-4*j+5*z+13*p-8*b+2*y-R+2*v+(u-y+3)∧0≤26*p+(-18)*v+7*z+(-14)*b+a+6*(k+4*v)+4*e+(-4)*o+(-10)*j+16*d+-4194304)∨
    (0≤-1572858+8*p+(-1)*o+R+2*y+2*u+(-8)*v+z+(-1)*b+2*(k+4*v)+e∧0≤111+100*p+4*j+37*y+37*u+42*d+(-100)*v+(-50)*s+(-23)*z+23*a+25*(k+4*v)∧0≤-1048576+7*p+(-1)*o+(-1)*R+(-6)*v+(-1)*s+z+(-2)*b+2*(k+4*v)+e∧0≤10*p+(-12)*v+1*a+3*(k+4*v)+1*e+(-1)*o+2*y+2*u+2*d+(-3)*s+ -1048570∧0≤23*p+(-16)*v+5*z+(-12)*b+5*(k+4*v)+e+(-1)*o+(-2)*R+y+u+4*d+(-6)*s+-1048573∧0≤49*p-46*v-11*z-2*b+6*a+12*(k+4*v)+R+7*j+11*y+11*u-d-17*s-1048543∧0≤2*a+5*(k+4*v)-5*(1048576+o-e)+s-4*j+6*d+8*y-R+21*p-6*b-15*v+z+4*(u-y+3))∨
    (0≤-1048573+8*p+(-1)*o+(-1)*j+y+u+2*d+(-7)*v+(-1)*s+(-2)*z+(-3)*b+a+2*(k+4*v)+e∧0≤-1048567+12*p+(-1)*o+(-2)*R+2*j+4*y+3*u+2*d+(-3)*v+(-2)*s+(-5)*b+(-1)*a+2*(k+4*v)+e∧0≤2*k-l-s+a+2*d-j-z+7*p-3*b+2*y+(u-y+3)∧0≤a+3*j-2*d+4*(k+4*v)-(1048576+o-e)-4*s+6*y+17*p-9*b-4*z+3*(u-y+3))
 | .DFG=>(0≤-1048576+7*p+(-1)*o+2*d+(-4)*v+(-4)*z+2*a+(k+4*v)+e∧0≤-2097152+10*p+(-2)*o+(-8)*v+(-1)*z+(-2)*b+a+2*(k+4*v)+2*e∧0≤12*p+(-12)*v+(-6)*z+4*a+3*(k+4*v)+2*e+(-2)*o+(-6)*j+12*d+ -2097152)
 | .even=>(0≤-12582912+48*p+(-4)*R+8*j+(-8)*y+8*u+(-16)*d+3*B+(-48)*v+16*(k+4*v)+4*e∧0≤-12582912+64*p+(-4)*R+(-8)*j+(-8)*y+8*u+16*d+3*B+(-40)*v+(-8)*z+(-16)*b+8*a+16*(k+4*v)+4*e∧0≤224*p+(-168)*v+(-56)*z+16*a+56*(k+4*v)+8*e+(-8)*o+28*R+32*j+(-72)*d+7*B+-37748736∧0≤8*(a+3*(k+4*v)-s+10*p-3*v-z)+3*(B+4*R-4194304))∨
    (0≤-4194304+28*p+4*R+4*y+4*d+B+(-32)*v+(-4)*s+(-4)*z+4*a+8*(k+4*v)∧0≤-4194304+24*p+4*R+B+(-32)*v+(-4)*s+4*a+8*(k+4*v))
 | .product=>(0≤-18874368+96*p+24*R+12*j+(-8)*d+3*B+(-96)*v+(-4)*z+(-16)*b+8*a+24*(k+4*v)∧0≤-20971520+92*p+20*R+2*j+5*B+(-48)*v+6*s+(-26)*b+12*a+22*(k+4*v)∧0≤4*p+(-4)*v+(-1)*s+(-2)*z+a+(k+4*v)∧0≤28*p+(-32)*v+(-4)*z+4*a+8*(k+4*v)+4*R+1*B+(-4)*s+ -4194304)∨
    (0≤-6291456+28*p+(-2)*o+2*j+(-2)*d+B+(-18)*v+(-2)*z+(-4)*b+2*a+8*(k+4*v)+2*e∧0≤-18874368+96*p-96*v-4*z-16*b+8*a+24*(k+4*v)+24*R+12*j-8*d+3*B)∨
    (0≤-3145728+14*p+o+j+(-1)*d+B+(-9)*v+(-1)*z+(-2)*b+a+4*(k+4*v)∧0≤96*p+(-96)*v+(-4)*z+(-16)*b+8*a+24*(k+4*v)+24*R+12*j+(-8)*d+3*B+ -18874368)∨
    (0≤-2097152+8*p+4*j+B+(-8)*v+2*(k+4*v)∧0≤-29360128+142*p+56*j+14*y+(-70)*d+14*B+(-77)*v+(-42)*z+(-2)*b+14*a+28*(k+4*v)∧0≤-524288+2*p+(-1)*o+j+(-2)*v+(k+4*v)∧0≤-2097152+8*p+4*j+2*y+(-2)*d+B+(-8)*v+2*z+(-2)*b+2*(k+4*v)∧0≤-2097152+8*p-8*v+2*(k+4*v)+4*j+2*y-2*d+1*B∧0≤-7864320+11*(k+4*v)+(-42)*v+3*a+2*d+j+(-2)*z+51*p+(-15)*b+7*R+2*B∧0≤18*p+(-20)*v+(-2)*b+a+5*(k+4*v)+3*R+j+2*y+B+-3670016∧0≤-4194304+16*p+(-16)*v+4*(k+4*v)+8*j+4*y+(-4)*d+2*B∧(0≤8*(k+4*v)+2*j+24*p+B-6291456-2*o+2*e∨0≤8*(k+4*v)+2*j+24*p+2*B-6291456+2*o))∨
    (0≤-2097152+8*p+4*j+B+(-8)*v+2*(k+4*v)∧0≤-29360128+142*p+56*j+14*y+(-70)*d+14*B+(-77)*v+(-42)*z+(-2)*b+14*a+28*(k+4*v)∧0≤-7864320+51*p+7*R+j+2*d+2*B+(-42)*v+(-2)*z+(-15)*b+3*a+11*(k+4*v)∧0≤-7340032+74*p+14*R+10*j+(-12)*y+12*u+(-12)*d+(-55)*v+(-8)*s+(-12)*z+(-18)*b+6*a+14*(k+4*v)∧0≤-7864320+22*p+15*R+13*j+(-13)*y+14*u+(-12)*d+(-15)*v+4*s+2*z+(-6)*b+3*a+5*(k+4*v)∧(0≤2*p+(-2)*v+1*(k+4*v)+(-1)*o+1*j+ -524288∨0≤4*p+(-4)*v+1*(k+4*v)+2*R+2*j+(-2)*y+2*u+ -1048576)∧0≤-2097152+8*p-8*v+2*z-2*b+2*(k+4*v)+4*j+2*y-2*d+B∧0≤-2097152+2*(k+4*v)+(-8)*v+(-2)*d+4*j+8*p+2*y+B)
 | .quotient=>(0≤-3145728+13*p+(-3)*o+(-2)*R+(-12)*v+(-1)*a+4*(k+4*v)+3*e∧0≤-3145727+13*p+(-3)*o+2*R+(-12)*v+a+3*(k+4*v)+3*e)∨
    (0≤-3145728+13*p+(-3)*o+(-2)*R+(-12)*v+(-1)*a+4*(k+4*v)+3*e∧0≤-3145727+13*p+(-3)*o+2*R+(-12)*v+a+3*(k+4*v)+3*e)∨
    (0≤-3145728+13*p+(-1)*o+(-2)*y+2*u+(-12)*v+(-1)*a+4*(k+4*v)+2*e)∨
    (0≤-3145728+13*p+(-1)*o+(-2)*y+2*u+(-12)*v+(-1)*a+4*(k+4*v)+2*e)∨
    (0≤-1048576+23*p+(-1)*o+(-2)*R+3*j+4*y+4*u+2*d+(-10)*v+(-4)*s+(-2)*z+(-15)*b+3*(k+4*v)+e)
 | .logarithm=>(0≤-1048576+5*p+(-1)*o+j+(-2)*d+(-4)*v+(-1)*z+(k+4*v)+e∧0≤-1048576+5*p-4*v-1*b+1*(k+4*v)+1*e-1*o)

def ICT (k l s a d j z p b y R v B h P E u e o fo:ℤ):Prop:=
 (0≤-4194304+16*p+4*R+4*d+4*P+B+(-16)*v+4*(k+4*v))∨
    (0≤-3145728+24*p+(-3)*o+(-2)*R+2*j+(-1)*d+3*P+(-26)*v+(-6)*s+7*(k+4*v)+3*e∧0≤-4718592+49*p+(-4)*o+(-1)*R+4*d+4*P+(-48)*v+(-10)*s+(-1)*z+(-8)*b+a+12*(k+4*v)+4*e∧0≤-16777216+88*p+(-4)*o+8*R+8*j+16*P+3*B+(-32)*v+(-8)*z+(-24)*b+8*a+16*(k+4*v)+4*e∧0≤28*p+(-32)*v+(-2)*z+2*a+8*(k+4*v)+3*e+(-3)*o+(-2)*R+1*j+2*d+4*P+(-8)*s+2*E+ -3145728∧0≤-6291456+57*p-63*v-4*z-b+4*a+16*(k+4*v)+6*e-6*o-4*R+j+6*d+8*P-16*s+E∧0≤4*p+(-4)*v+(-1)*z+a+(k+4*v)+d+P+(-2)*s∧0≤-3145728+7*(k+4*v)+(-28)*v+(-3)*o+3*e+(-6)*s+a+3*d+(-1)*z+25*p+(-1)*b+3*P+(-2)*R∧0≤4*(2*a+2*(k+4*v)+j+4*(R-524288)+11*p-2*b-2*z+2*P)+2*(B-4*R))∨
    (0≤-6291456+24*p+(-6)*o+(-4)*R+(-1)*j+4*y+46*u+13*d+7*P+(-9)*v+(-6)*s+(-5)*z+(-2)*b+6*a+5*(k+4*v)+6*e)∨
    (0≤-5242880+49*p+(-5)*o+(-8)*R+3*j+6*d+12*P+(-50)*v+(-19)*s+(-7)*z+7*a+14*(k+4*v)+5*e∧0≤-20971520+144*p+(-16)*o+(-16)*R+4*j+16*d+24*P+B+(-120)*v+(-24)*s+(-12)*z+(-16)*b+12*a+32*(k+4*v)+16*e∧0≤18*p+(-20)*v+(-1)*z+1*a+5*(k+4*v)+1*e+(-1)*o+(-1)*j+4*d+2*P+(-6)*s+ -1048576∧0≤-2097152+12*p-10*v+3*(k+4*v)+1*e-1*o+1*j+1*d+3*P-2*s)∨
    (0≤-2097152+4*p+(-2)*o+2*j+10*u+(-7)*d+2*P+5*fo+(-2)*z+2*a+2*e∧0≤-5767168+12*p-4*v-2*z+2*a+1*(k+4*v)+4*e-4*o+2*R-2*j+24*u-1*d+6*P+12*fo)∨
    (0≤-5242880+53*p+(-5)*o+(-8)*R+3*j+7*d+13*P+(-54)*v+(-21)*s+(-7)*z+7*a+15*(k+4*v)+5*e∧0≤152*p+(-152)*v+(-19)*z+(-21)*b+19*a+38*(k+4*v)+1*R+38*d+38*P+(-75)*s∧0≤-2097152+12*p-10*v+3*(k+4*v)+1*e-1*o+1*j+1*d+3*P-2*s)∨
    (0≤-5242880+49*p+(-5)*o+(-8)*R+3*j+6*d+12*P+(-50)*v+(-19)*s+(-7)*z+7*a+14*(k+4*v)+5*e∧0≤-524288+2*p+2*R+6*u+(-1)*d+3*fo+(-2)*z+2*a∧0≤46*p+(-18)*z+(-2)*b+18*a+2*R+38*u+37*d+48*P+19*fo+(-42)*s)∨
    (0≤-30408704+351*p+(-25)*o+(-19)*j+49*d+11*P+B+(-416)*v+(-89)*s+(-25)*z+(-32)*b+25*a+104*(k+4*v)+25*e∧0≤-8388608+70*p+(-8)*o+(-12)*R+5*j+10*P+(-51)*v+(-22)*s+(-8)*z+(-13)*b+8*a+21*(k+4*v)+8*e∧0≤-3145728+34*p+(-3)*o+(-3)*R+j+2*d+4*P+(-39)*v+(-11)*s+(-5)*z+(-10)*b+5*a+10*(k+4*v)+3*e∧0≤14*p+(-16)*v+(-1)*z+1*a+4*(k+4*v)+1*e+(-1)*o+(-1)*R+2*d+2*P+(-5)*s+ -1048576∧0≤0+4*p+2*v-1*z+1*a+3*d+3*P-2*s+2*E∧0≤72*p+(-63)*v+(-13)*z+(-24)*b+13*a+16*(k+4*v)+5*e+(-5)*o+3*R+3*j+16*d+22*P+(-15)*s+E+-10485760∧0≤2*(k+4*v)+e-o+j-2097152+8*p+2*P)∨
    (0≤-30408704+351*p+(-25)*o+(-19)*j+49*d+11*P+B+(-416)*v+(-89)*s+(-25)*z+(-32)*b+25*a+104*(k+4*v)+25*e∧0≤-2097152+4*p+(-2)*o+6*u+d+4*P+3*fo+(-2)*z+2*a+2*e∧0≤-4194304+12*p-16*v+4*(k+4*v)+4*e-4*o-4*R+6*u-3*d+3*fo∧0≤8*p+(-1)*z+a+2*e+(-2)*o+(-2)*j+10*u+2*d+3*P+5*fo+-2097152)∨
    (0≤-37748736+264*p+(-32)*o+(-20)*R+(-4)*j+52*d+44*P+B+(-88)*v+(-44)*s+(-4)*z+(-84)*b+4*a+60*(k+4*v)+32*e∧0≤-2097152+6*p+(-2)*o+6*u+d+4*P+3*fo+(-2)*z+2*a+2*e∧0≤-1048576+3*p+(-1)*o+(-1)*R+2*u+(-1)*d+fo+(-4)*v+(k+4*v)+e∧0≤4*p+(-4)*v+(-1)*z+1*a+1*(k+4*v)+1*d+1*P+(-2)*s∧0≤12*p+(-2)*z+2*a+2*e+(-2)*o+(-2)*j+10*u+3*d+2*P+5*fo+2*E+-2097152)∨
    (0≤-3145728+25*p+(-3)*o+(-2)*R+3*d+3*P+(-28)*v+(-6)*s+(-1)*z+(-1)*b+a+7*(k+4*v)+3*e∧0≤-22020096+130*p+(-21)*o+(-31)*R+24*j+(-10)*d+38*P+(-131)*v+(-43)*s+(-17)*z+(-8)*b+17*a+38*(k+4*v)+21*e∧0≤-1048576+6*p+(-1)*o+(-1)*R+(-7)*v+(-1)*s+2*(k+4*v)+e∧0≤-4194304+28*p+4*R+4*d+4*P+B+(-32)*v+(-4)*s+(-4)*z+4*a+8*(k+4*v)∧0≤220*p+(-240)*v+(-28)*z+28*a+60*(k+4*v)+20*e+(-20)*o+(-12)*R+(-4)*j+56*d+48*P+1*B+(-68)*s+ -25165824∧0≤4*k-l-4*s+a+d-z+14*p-4*b+P∧0≤4*(98*k-35*l-113*s+45*a+56*d+25*j-45*z+392*p+106*P-59*R+42*v+28*(R-524288))+9*(B-2097152-4*(R-524288))∧0≤-4718592+12*(k+4*v)+(-48)*v+(-4)*o+4*e+(-10)*s+a+4*d+(-1)*z+49*p+(-8)*b+4*P+(-1)*R∧0≤-16777216+96*p+(-96)*v+(-16)*z+16*a+24*(k+4*v)+4*e+(-4)*o+12*R+4*j+12*d+20*P+3*B+(-12)*s)∨
    (0≤-205520896+1568*p+(-140)*o+(-160)*R+100*j+224*d+424*P+9*B+(-1400)*v+(-452)*s+(-180)*z+180*a+392*(k+4*v)+140*e∧0≤-10485760+168*p+(-6)*o+(-2)*R+2*j+26*d+30*P+B+(-152)*v+(-50)*s+(-16)*z+(-34)*b+16*a+38*(k+4*v)+6*e∧0≤-1572864+9*p+(-1)*o+(-1)*R+j+d+3*P+(-6)*v+(-2)*s+E+2*(k+4*v)+e∧0≤19*p+(-18)*v+(-1)*z+1*a+5*(k+4*v)+1*e+(-1)*o+1*R+1*j+2*d+4*P+(-4)*s+ -2621440)∨
    (0≤-3145728+25*p+(-3)*o+(-2)*R+3*d+3*P+(-28)*v+(-6)*s+(-1)*z+(-1)*b+a+7*(k+4*v)+3*e∧0≤-22020096+130*p+(-21)*o+(-31)*R+24*j+(-10)*d+38*P+(-131)*v+(-43)*s+(-17)*z+(-8)*b+17*a+38*(k+4*v)+21*e∧0≤-4194304+36*p+4*R+4*d+4*P+B+(-32)*v+(-4)*s+(-4)*z+(-8)*b+4*a+8*(k+4*v)∧0≤-1048576+6*p+(-1)*o+(-1)*R+(-7)*v+(-1)*s+2*(k+4*v)+e∧0≤220*p+(-240)*v+(-28)*z+28*a+60*(k+4*v)+20*e+(-20)*o+(-12)*R+(-4)*j+56*d+48*P+1*B+(-68)*s+ -25165824∧0≤4*k-l-4*s+a+d-z+14*p-4*b+P∧0≤4*(98*k-35*l-113*s+45*a+56*d+25*j-45*z+392*p+106*P-59*R+42*v+28*(R-524288))+9*(B-2097152-4*(R-524288))∧0≤64*p+(-48)*v+(-8)*z+(-16)*b+8*a+12*(k+4*v)+4*R+4*j+8*d+12*P+B+(-16)*s+-4194304)∨
    (0≤-20971520+132*p+(-16)*o+(-20)*R+16*j+(-4)*d+28*P+B+(-76)*v+(-24)*s+(-8)*z+(-36)*b+8*a+28*(k+4*v)+16*e∧0≤-4194304+28*p+4*R+4*d+4*P+B+(-32)*v+(-4)*s+(-4)*z+4*a+8*(k+4*v))∨
    (0≤-20971520+132*p+(-16)*o+(-20)*R+16*j+(-4)*d+28*P+B+(-76)*v+(-24)*s+(-8)*z+(-36)*b+8*a+28*(k+4*v)+16*e∧0≤-2097152+6*p+(-2)*o+6*u+d+4*P+3*fo+(-2)*z+2*a+2*e∧0≤5*p+(-1)*z+1*a+1*e+(-1)*o+2*u+1*d+2*P+1*fo+ -1048576∧0≤40*p+(-24)*v+(-12)*b+6*(k+4*v)+4*e+(-4)*o+4*R+(-4)*j+6*u+17*d+12*P+3*fo+(-4)*s+-6291456)∨
    (0≤-4194304+20*p+(-2)*o+2*R+(-2)*j+4*y+24*u+10*d+2*P+(-2)*v+(-2)*z+(-6)*b+3*a+h+2*(k+4*v)+2*e∧0≤-6291456+38*(k+4*v)+(-152)*v+(-6)*o+6*e+(-44)*s+11*a+22*d+(-6)*j+(-10)*z+131*p+(-15)*b+4*y+6*P+(-1)*R+h)∨
    (0≤-543162368+8304*p+(-428)*o+96*R+(-378)*j+76*y+1228*d+396*P+20*B+(-9552)*v+(-2428)*s+(-636)*z+(-1160)*b+655*a+19*h+2388*(k+4*v)+428*e∧0≤32*P-8*R+24*(R-524288)+48*a-136*b+96*d+528*p+120*k+16*j-176*s+96*y-48*z+12*(a+h-2*j-4*y)+3*(B-2097152-4*(R-524288))∧0≤2000*p+(-1968)*v+(-124)*z+(-436)*b+131*a+7*h+492*(k+4*v)+72*e+(-72)*o+28*R+(-14)*j+28*y+236*d+180*P+11*B+(-556)*s+36*E+-121634816∧0≤-12582912+32*P+3*B+4*R+60*a+(-136)*b+96*d+528*p+120*(k+4*v)+(-480)*v+(-8)*j+(-176)*s+12*h+48*y+(-48)*z)∨
    (0≤-46137344+936*p+(-44)*o+(-4)*R+(-42)*j+20*y+152*d+48*P+(-840)*v+(-308)*s+(-72)*z+(-216)*b+77*a+5*h+268*(k+4*v)+44*e∧0≤-1048576+4*p+(-1)*o+(-1)*j+6*u+2*d+(-4)*v+(-1)*z+a+(k+4*v)+e∧0≤12*p+(-4)*v+a+h+2*(k+4*v)+(-2)*R+(-4)*j+4*y+24*d+10*P+(-10)*s∧0≤267400*a+1121948*(k+4*v)-167596*(1048576+o-e)-1267556*s-106068*j+806728*d+320428*y-54892*R+99120*(R-524288)+4000000*p-554892*b-3346936*v-267400*z+275192*P+36897*(a+h-2*j-4*y))∨
    (0≤-46137344+936*p+(-44)*o+(-4)*R+(-42)*j+20*y+152*d+48*P+(-840)*v+(-308)*s+(-72)*z+(-216)*b+77*a+5*h+268*(k+4*v)+44*e∧0≤-1111490560+15156*p+(-1060)*o+(-284)*R+(-786)*j+332*y+544*u+2472*d+548*P+(-17412)*v+(-4344)*s+(-1076)*z+(-1724)*b+1159*a+83*h+4356*(k+4*v)+1060*e∧0≤-2097152+16*p+(-2)*o+(-2)*R+4*y+4*u+4*d+2*P+2*fo+(-12)*v+(-6)*s+4*E+(-2)*z+3*a+h+4*(k+4*v)+2*e∧0≤52*p+(-28)*v+(-4)*z+(-4)*b+7*a+3*h+8*(k+4*v)+4*e+(-4)*o+(-8)*R+(-6)*j+12*y+20*u+26*d+12*P+10*fo+(-20)*s+ -4194304∧0≤0+4*p-4*v-1*z+1*a+1*(k+4*v)+1*j-1*d+1*P-2*s)∨
    (0≤-46137344+936*p+(-44)*o+(-4)*R+(-42)*j+20*y+152*d+48*P+(-840)*v+(-308)*s+(-72)*z+(-216)*b+77*a+5*h+268*(k+4*v)+44*e∧0≤-4194304+74*p+(-4)*o+(-2)*R+(-2)*j+4*y+11*d+3*P+(-84)*v+(-24)*s+(-4)*z+(-8)*b+5*a+h+21*(k+4*v)+4*e∧0≤-4194304+56*p+4*R+12*d+12*P+B+(-48)*v+(-16)*s+(-12)*z+12*a+12*(k+4*v)∧0≤824*p+(-832)*v+(-100)*z+(-100)*b+101*a+1*h+208*(k+4*v)+64*R+30*j+4*y+140*d+196*P+16*B+(-280)*s+ -67108864)∨
    (0≤-2360084711604224+50321516179*p+(-2250752174)*o+(-148966949)*R+(-2152912586)*j+320186228*y+8691034426*d+4065023026*P+(-57173819856)*v+(-17382068852)*s+(-4456381378)*z+(-7066027454)*b+4536427935*a+80046557*h+14293454964*(k+4*v)+2250752174*e∧0≤138*p+(-139)*v+(-17)*z+(-21)*b+17*a+35*(k+4*v)+1*R+(-1)*j+34*d+32*P+(-67)*s∧0≤184*p+(-176)*v+(-16)*z+(-124)*b+23*a+7*h+44*(k+4*v)+(-8)*R+(-6)*j+28*y+64*d+52*P+(-104)*s∧0≤1200*p+(-1184)*v+(-96)*z+(-248)*b+97*a+h+296*(k+4*v)+20*e+(-20)*o+(-22)*j+4*y+244*d+188*P+(-480)*s+36*E+-20971520∧0≤4*p+(-4)*v+(-1)*z+a+(k+4*v)+d+P+(-2)*s∧0≤360*p+(-352)*v+(-20)*z+33*a+13*h+88*(k+4*v)+(-8)*R+(-18)*j+52*y+100*d+60*P+(-176)*s∧0≤4*(22*a+64*(k+4*v)-4*(1048576+o-e)-106*s-4*j+53*d+2*y+242*p-38*b-145*v-22*z+43*P)+a+h-2*j-4*y)∨
    (0≤-6291456+131*p+(-6)*o+(-1)*R+(-6)*j+4*y+22*d+6*P+(-152)*v+(-44)*s+(-10)*z+(-15)*b+11*a+h+38*(k+4*v)+6*e∧0≤-29360128+320*p+(-16)*o+4*R+(-2)*j+12*y+32*d+16*P+3*B+(-144)*v+(-52)*s+(-16)*z+(-100)*b+19*a+3*h+68*(k+4*v)+16*e∧0≤-4194304+32*p+4*R+4*j+(-4)*d+4*P+B+(-32)*v+(-4)*s+(-4)*z+4*a+8*(k+4*v)∧0≤44*p+(-32)*v+(-4)*z+4*a+8*(k+4*v)+4*R+4*j+8*P+1*B+(-8)*s+ -4194304∧0≤-4194304+21*(k+4*v)+(-84)*v+(-4)*o+4*e+(-24)*s+5*a+11*d+(-4)*z+74*p+(-8)*b+4*y+3*P+(-2)*R+h+(-2)*j∧0≤56*p+(-40)*v+(-6)*z+(-28)*b+6*a+10*(k+4*v)+6*R+12*d+8*P+B+(-10)*s+-4194304)∨
    (0≤-6291456+131*p+(-6)*o+(-1)*R+(-6)*j+4*y+22*d+6*P+(-152)*v+(-44)*s+(-10)*z+(-15)*b+11*a+h+38*(k+4*v)+6*e∧0≤-29360128+320*p+(-16)*o+4*R+(-2)*j+12*y+32*d+16*P+3*B+(-144)*v+(-52)*s+(-16)*z+(-100)*b+19*a+3*h+68*(k+4*v)+16*e∧0≤4*p+6*j+4*y+12*u+(-10)*d+6*fo+4*v+(-4)*s+(-4)*z+5*a+h∧0≤-3145728+18*p-4*z+5*a+1*h+2*e-2*o-2*j+6*y+18*u+3*d+2*P+9*fo∧0≤17*p+(-1)*z+(-6)*b+a+2*(k+4*v)+2*e+(-2)*o+2*R+(-2)*j+y+8*u+4*d+3*P+4*fo+-3145728)∨
    (0≤-4194304+74*p+(-4)*o+(-2)*R+(-2)*j+4*y+11*d+3*P+(-84)*v+(-24)*s+(-4)*z+(-8)*b+5*a+h+21*(k+4*v)+4*e∧0≤-29360128+320*p+(-16)*o+4*R+(-2)*j+12*y+32*d+16*P+3*B+(-144)*v+(-52)*s+(-16)*z+(-100)*b+19*a+3*h+68*(k+4*v)+16*e∧0≤16*p+2*j+4*y+4*u+(-2)*d+2*fo+(-16)*v+(-8)*s+(-4)*z+5*a+h+4*(k+4*v)∧0≤16*p+(-16)*v+(-4)*z+5*a+1*h+4*(k+4*v)+(-2)*j+4*y+8*u+4*d+4*fo+(-8)*s∧0≤-6291456+131*p-152*v-10*z-15*b+11*a+h+38*(k+4*v)+6*e-6*o-R-6*j+4*y+22*d+6*P-44*s∧0≤16*p+(-16)*v+(-2)*z+3*a+h+4*(k+4*v)+2*e+(-2)*o+(-2)*R+(-2)*j+4*y+6*u+7*d+2*P+3*fo+(-6)*s+-2097152)∨
    (0≤-54525952+1136*p+(-52)*o+(-12)*R+(-34)*j+68*y+172*d+36*P+(-1288)*v+(-376)*s+(-84)*z+(-136)*b+101*a+17*h+322*(k+4*v)+52*e∧0≤-12582912+144*p+(-4)*o+(-8)*R+10*j+20*y+12*d+8*P+2*B+(-96)*v+(-40)*s+(-8)*z+12*b+13*a+5*h+36*(k+4*v)+4*e∧0≤-20971520+240*p+(-8)*o+8*R+(-2)*j+12*y+40*d+28*P+3*B+(-192)*v+(-68)*s+(-24)*z+(-36)*b+27*a+3*h+64*(k+4*v)+8*e∧0≤74*p+(-84)*v+(-4)*z+(-8)*b+5*a+1*h+21*(k+4*v)+4*e+(-4)*o+(-2)*R+(-2)*j+4*y+11*d+3*P+(-24)*s+ -4194304∧0≤0+1*p+1*j∧0≤21*p+(-24)*v+(-1)*z+a+6*(k+4*v)+3*j+(-8)*s∧0≤4*(a+4*(k+4*v)-(1048576+o-e)-2*s+d+2*(R-524288)+14*p-12*v-z+P)+B-4*R)∨
    (0≤-2097152+32*p+(-2)*o+(-2)*R+2*j+4*y+2*d+2*P+(-32)*v+(-10)*s+(-2)*z+(-8)*b+3*a+h+8*(k+4*v)+2*e∧0≤-4194304+72*p+(-4)*o+(-4)*R+2*j+4*y+8*d+8*P+(-28)*v+(-16)*s+(-4)*z+(-28)*b+5*a+h+12*(k+4*v)+4*e∧0≤-4194304+40*p+4*R+B+(-48)*v+(-8)*s+(-4)*z+4*a+12*(k+4*v)∧0≤4*(a+k+6*v-(1048576+o-e)+4*d+2*y-524288+10*p-5*b-z+2*P)+a+h-2*j-4*y)∨
    (0≤-6291456+32*p+(-6)*o+6*j+2*d+14*P+(-20)*v+(-4)*s+(-2)*z+(-4)*a+5*(k+4*v)+6*e)
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
set_option maxHeartbeats 22000000
set_option maxRecDepth 6800
theorem Rp4
  (t p v z n₀ LG a h k e c o r j y u d P fo b Zz E:ℤ) (ee:0≤E)
  (nz:0≤z) (zt:z≤t) (za:z≤a) (qa:2*o+1≤a+h) (n0:0≤n₀) (n1:0≤LG) (nv:0≤v)
  (parts:p=n₀+LG) (m6:0≤u) (y0:0≤y)
  (m8:a≤t) (m9:h+2≤t) (m10:0≤c)
  (m11:k+c+5≤2*t) (m12:2*o+c+3≤2*t) (m13:o=j+2*y)
  (YY:2097152-b-4*u≤4*Zz) (YZ:4*u+2*d≤j)
  (comp:e≤o+t-4∨e≤2*o+2*c-2)
  (OJ:e≤k∨e≤2*a+4*r) (rev:2*a+4*r≤k∨2*a+4*r≤e)
  (Uu:b=max (t-a-4) (max (4*c-4) (h-a+2*c-2)))
  (Sk:2*(a+r+fo-j-y)≤t-2∨4*(a+r+fo-j-y)≤2*(a+t-o)-c-7)
  (Us:524288+4*v≤r+k+3*p)
  (Yn:1048576+o-e+2*Zz+j-2*d≤3*k+10*p-12*v+a-z)
  (den:fo≤d+2*u) (ru:4*r≤b)
  (u1B:1000*t+1300*(2*n₀+LG)≤318958000+1197*v)
  (a4:1000000*t+2294668*n₀+1147192*LG-1103801*v-96674*z<287576000000)
  (eft:1000000*t+1978040*n₀+988800*LG-987960*v-163660*z<274041000000)
  (qat:1000000*t+2231880*n₀+1115773*LG-1113741*v-115585*z<283415000000)
  (h26:(E+3*v≤289412∧1787065694<t+3288*z+2770*(n₀+LG)+66*v+2770*E)∨1000000*t+2438450*n₀+1219161*LG-1153087*v-81240*z<294334364934)
  (EIz:1000000000*t+2246651244*n₀+1123188082*LG-1097591944*v+68343*E-110896016*z<283637019468858)
  (EZj:1000000000*t+2223964814*n₀+1111842735*LG-1083104381*v+73460*E-110696827*z<283350877644621)
  (EZk:1000000000*t+2189912031*n₀+1094808402*LG-1075363045*v+67521*E-116731495*z<281893760098114)
  (EZm:1000000000*t+1745290501*n₀+860744369*LG-904078446*v-22928456*E-209346728*z<267466372316496)
  (Eto:1000000000*t+2310488046*n₀+1155108769*LG-1107094153*v+14742103*E-94208102*z<287995171436508)
  (EZl:1000000000*t+2301585446*n₀+1150674946*LG-1097206117*v+91574*E-94301310*z<287909382506373)
  (EZn:1000000000*t+2383658936*n₀+1191724540*LG-1133920972*v+88614*E-87274424*z<291000183861883)
  (EZo:1000000000*t+1997652168*n₀+998622254*LG-996276035*v+26503*E-154708126*z<274736413400806)
  (EZp:1000000000*t+2028550398*n₀+1014078844*LG-1011340558*v+31945*E-149351425*z<275642756071740)
  (DFE:0≤281972834250+(-1000000)*t+1059403*v+116374*z+(-2170494)*n₀+(-1085083)*LG)
  (Eai:0≤280249856897+(-1000000)*t+1080019*v+124132*z+(-2149203)*n₀+(-1074423)*LG)
  (GY5:(0≤-574241068+1*t+2122*n₀+2122*LG+1952*v+2074*E+2973*z∨0≤272311285775519+(-1000000000)*t+(-1919898428)*n₀+(-959314212)*LG+959276640*v+599884*E+171411608*z))
  (GY6:(0≤-525949284+1*t+2090*n₀+2090*LG+1928*v+2040*E+2963*z∨0≤271778865693273+(-1000000000)*t+(-1901719224)*n₀+(-949727848)*LG+951163660*v+1565815*E+175321543*z))
  (EYb:(0≤-1241436141+t+530*v+1576*E+2510*z+2238*n₀+2238*LG∨0≤288867162649398+(-1000000000)*t+1097861693*v+(-19751674)*E+91522917*z+(-2312719386)*n₀+(-1156215107)*LG))
  (Hac:(0≤-1301186055+t+504*v+1674*E+2622*z+2330*n₀+2330*LG∨0≤289093055323824+(-1000000000)*t+1101088056*v+(-19823068)*E+90825385*z+(-2320632483)*n₀+(-1160179016)*LG))
  (GSQ:1000000*t+1924341*n₀+961526*LG-961668*v-592*E-171022*z<272428344348)
  (GUW:1000000*t+1980449*n₀+989979*LG-989228*v+11*E-163876*z<273849043895)
  (Fkr:1000000*t+2282276*n₀+1140995*LG-1098913*v-99221*z+95*E<286427429033)
  (FkF:(0≤283414097943-1000000*t+1112974*v+110522*z-2228049*n₀-1113873*LG-92*E∨0≤-1304178515+2796*z+2400*(n₀+LG)-414*v+2398*E∨0≤-1304178516+2795*z+t+2400*(n₀+LG)-414*v+2398*E))
  (GST:1000000*t+2062239*n₀+1030870*LG-1026443*v+42*E-145541*z<276502747430)
  (FIB:0≤289807212048+(-1000000)*t+1087569*v+89769*z+(-2308008)*n₀+(-1153875)*LG)
  (branch:
   (a+h=3*j-2*d∧fo=d+2*y∧2*(524288+j+y)-e≤2*Zz∧
    3*(1048576+o-e)+18*Zz+max (4*LG) (LG+3*z)≤18*k+4*a+6*d+60*p-72*v∧
    0≤15*(k-4*v)-20*Zz+3*a+6*d+2*j-z+50*p-2*LG∧
    z≤j-d+p∧
    ((((Cp60.urg .mX (k-4*v) (1048576+o-e) Zz a d j z p LG y r v b u e o E∧
     0≤17*(k-4*v)-22*Zz+5*a+6*d-5*z+58*p-8*LG+y+2*r+5*v∧
     0≤40*(k-4*v)-8*(1048576+o-e)-28*Zz+12*a+20*d-12*j-8*z+132*p-16*LG+8*y+(b+4*r-4194304)+28+4*r+8*v∧
     0≤9*(k-4*v)-(1048576+o-e)-10*Zz+2*a+4*d-j-3*z+31*p+3*v∧
     0≤9*(k-4*v)-12*(Zz)+2*(a)+4*(d)-2*(z)+30*(p)+2*(v)∧
     0≤16*(k-4*v)-2*(1048576+o-e)-8*Zz+8*a+8*d-6*j-4*z+52*p-16*LG+4*y+4*r+(b+4*r-4194304+28)∨
     Cp60.urg .eighth52 (k-4*v) (1048576+o-e) Zz a d j z p LG y r v b u e o E∧
     0≤17*(k-4*v)-22*Zz+5*a+6*d-5*z+58*p-8*LG+y+2*r+5*v∧
     0≤17*(k-4*v)-(1048576+o-e)-20*Zz+5*a+10*d-3*j-3*z+56*p-8*LG+y+2*r+4*v∧
     0≤9*(k-4*v)-(1048576+o-e)-10*Zz+2*a+4*d-j-3*z+31*p+3*v∧
     0≤7*(k-4*v)-2*(1048576+o-e)-5*Zz+2*a-2*z+24*p-8*LG+r∧
     0≤22*(k-4*v)-9*(1048576+o-e)-10*Zz+9*a+14*d-12*j+69*p-30*LG+y+4*r+4*v)∨
     Cp60.urg .root41 (k-4*v) (1048576+o-e) Zz a d j z p LG y r v b u e o E∧
     0≤10*(k-4*v)-7*(1048576+o-e)-Zz+4*a+9*d-7*j-2*z+39*p-6*LG+10*y+5*(u-y+3)∧
     0≤10*(k-4*v)-2*(1048576+o-e)-10*(Zz)+3*(a)+6*(d)-2*(j)-1*(z)+34*(p)-2*(LG)+4*(y)+2*(u-y+3)+1*(v)∧
     0≤11*(k-4*v)-16*Zz+4*a+8*d-2*z+40*p-4*LG+8*y+4*(u-y+3)∧
     0≤3*(k-4*v)-1*(1048576+o-e)-3*(Zz)+2*(a)+2*(d)-3*(z)+13*(p)-1*(LG)+6*(y)+3*(u-y+3)∧
     0≤13*(k-4*v)-20*Zz+6*a+12*d-4*z+52*p-8*LG+16*y+8*(u-y+3)∨
     Cp60.urg .DFG (k-4*v) (1048576+o-e) Zz a d j z p LG y r v b u e o E∧
     0≤3*(k-4*v)-(1048576+o-e)-2*Zz+a+6*d-3*j+z+10*p-2*LG+2*y∧
     0≤3*(k-4*v)-1*(1048576+o-e)-2*(Zz)+1*(a)+4*(d)-2*(j)+9*(p)+1*(y)∧
     0≤16*(k-4*v)-8*(1048576+o-e)+4*a-4*z+56*p+4*y+(b+4*r-4194304)∧
     0≤10*(k-4*v)-3*(1048576+o-e)+6*(a)+2*(d)-4*(z)+36*(p)-13*(LG)+5*(y)+1*(b+4*r-4194304)+4*(r)∧
     0≤3*(k-4*v)-2*(1048576+o-e)+a+2*d-j-2*z+11*p)∨
     Cp60.urg .even (k-4*v) (1048576+o-e) Zz a d j z p LG y r v b u e o E∧
     0≤3*(k-4*v)-4*(Zz)+2*(a)+2*(d)-4*(z)+12*(p)∧
     0≤9*(k-4*v)-(1048576+o-e)-2*Zz+3*a+3*d-2*j-z+33*p-5*LG+y+(b+4*r-4194304)∧
     0≤48*(k-4*v)-8*Zz+16*a+184*p-40*LG+7*(b+4*r-4194304)+8*(E+v)∧
     0≤48*(k-4*v)-24*Zz+16*a+8*d+176*p-32*LG+5*(b+4*r-4194304)∧
     0≤54*(k-4*v)-2*(1048576+o-e)-12*Zz+18*a+12*d-6*j-10*z+172*p+7*(b+4*r-4194304))∨
    Cp60.urg .product (k-4*v) (1048576+o-e) Zz a d j z p LG y r v b u e o E∧
     0≤6*(k-4*v)+3*a-z+20*p-2*LG+b+4*r-4194304∧
     0≤12*(k-4*v)-1*(1048576+o-e)-6*(Zz)+4*(a)-1*(j)-1*(z)+40*(p)-3*(LG)+1*(b+4*r-4194304)∧
     0≤6*(k-4*v)+4*a+2*d-4*z+22*p-2*LG+(b+4*r-4194304)∧
     0≤9*(k-4*v)-4*(Zz)+3*(a)+d-1*(z)+30*(p)-2*(LG)+1*(b+4*r-4194304)∧
     0≤6*(k-4*v)+2*a-z+20*p-LG+3*v+(b+4*r-4194304)∨
     Cp60.urg .quotient (k-4*v) (1048576+o-e) Zz a d j z p LG y r v b u e o E∧
     0≤7*(k-4*v)-4*(1048576+o-e)-2*Zz+2*a+4*d-3*j+25*p-3*LG+4*y+2*(u-y)∧0≤k-4*v-2*Zz+a+2*d-z+6*p-2*LG+4*y+2*(u-y)∧
     (0≤41*(k-4*v)-8*(1048576+o-e)-39*Zz+8*a+19*d-5*j+6*z+137*p-14*LG+6*y+3*(u-y)∨
     0≤40*(k-4*v)-24*(1048576+o-e)+8*a+16*d-16*j+144*p-16*LG+16*y+8*(u-y)+(b+4*r-4194304))∨
     Cp60.urg .logarithm (k-4*v) (1048576+o-e) Zz a d j z p LG y r v b u e o E∧
     0≤k-4*v-(1048576+o-e)+d+5*p-LG+y+0))∨
   (2*P+j+1≤a+h∧
    2*(1048576+o-e)+2*Zz≤4*k+P+d+14*p-16*v∧d≤fo∧
    0≤6*(k-4*v)-4*(1048576+o-e)-2*Zz+a+11*d-4*j-z+28*p-6*LG+3*P∧
    (4*(u+y)≤a+h-2*j+2*(fo-d)∨2*d+4*(u+y)≤2*P)∧
    (2*(P+r)≤2*y+t-4∨4*(P+r)≤4*y+2*(h+t-o)-c-7)∧
    (2097152-b-2*(fo-d)≤4*Zz∨524288-r-u≤Zz)∧
    0≤4*(k-4*v)-(1048576+o-e)-4*Zz+a+3*d-j-z+14*p+P∧
    0≤6*(k-4*v)-2*(1048576+o-e)-6*Zz+a+3*d-z+22*p+3*P∧
    0≤a+(k-4*v)+d+4*p+P-2*Zz-z∧
    Cp60.ICT (k-4*v) (1048576+o-e) Zz a d j z p LG y r v b h P E u e o fo)):
  299336*1000000≤1000000*t+2436490*n₀+1218181*LG-1087331*v-67688*z∨
  301874*1000000≤1000000*t+2490636*n₀+1245221*LG-1108016*v-63613*z∨
  280138*1000000≤1000000*t+2157363*n₀+1078506*LG-1072975*v-131578*z+63*E∨
  283796*1000000≤1000000*t+2244772*n₀+1122289*LG-1101832*v-109671*z+128*E∨
  284810*1000000≤1000000*t+2280921*n₀+1140374*LG-1126357*v-109203*z+126*E∨
  285002*1000000≤1000000*t+2284487*n₀+1142110*LG-1125920*v-108072*z+117*E∨
  287047*1000000≤1000000*t+2316888*n₀+1158323*LG-1124016*v-98910*z+129*E∨
  296483*1000000≤1000000*t+2460846*n₀+1230349*LG-1146553*v-75293*z+144*E∨
  285071*1000000≤1000000*t+2276421*n₀+1138094*LG-1113172*v-105408*z+125*E∨
  298003*1000000≤1000000*t+2478426*n₀+1239127*LG-1147673*v-72576*z+22780*E∨
  295767*1000000≤1000000*t+2434298*n₀+1217079*LG-1122903*v-74742*z+31034*E∨
  279377*1000000≤1000000*t+2137647*n₀+1068663*LG-1070781*v-129025*z+104*E∨
  301918*1000000≤1000000*t+2521551*n₀+1260696*LG-1162101*v-67279*z+146*E∨
  294189*1000000≤1000000*t+2409906*n₀+1204858*LG-1123419*v-78860*z+147*E∨
  290794*1000000≤1000000*t+2355789*n₀+1177788*LG-1116839*v-87874*z+139*E∨
  291180*1000000≤1000000*t+2350477*n₀+1175133*LG-1103560*v-85519*z+146*E∨
  296003*1000000≤1000000*t+2446384*n₀+1223102*LG-1143624*v-74742*z+147*E∨
  289742*1000000≤1000000*t+2325379*n₀+1162566*LG-1100485*v-89951*z+135*E∨
  294832*1000000≤1000000*t+2418879*n₀+1209322*LG-1118652*v-76475*z+30003*E∨
  289270*1000000≤1000000*t+2336795*n₀+1168273*LG-1114047*v-90374*z+119*E:=by
 have I7X:e≤2*t+c-5:=by
  rcases comp with h|h
  ·linarith only[h,m10,m12]
  ·linarith only[h,m12]
 have ZT:2*e-2*o-2*t+7-c≤0∨(e≤2*o+2*c-2∧e≤2*a+4*r):=by
  rcases comp with h1|h2
  ·left;linarith only[h1,m10]
  rcases OJ with q1|q2
  ·left;linarith only[h2,q1,m11]
  exact Or.inr ⟨h2,q2⟩
 have Uc:b-t+a-2*c+4≤0∨b≤4*c-4:=by
  rw[Uu]
  rcases max_choice (t-a-4) (max (4*c-4) (h-a+2*c-2)) with w|w<;>rw[w]
  ·left;linarith only[m10]
  rcases max_choice (4*c-4) (h-a+2*c-2) with w|w<;>rw[w]
  ·exact Or.inr le_rfl
  ·left;linarith only[m9]
 have fu:b-t+a-4*c+4≤0:=by
  rcases Uc with f|f
  ·linarith only[f,m10]
  ·linarith only[f,m8]
 have ss:4*(a+r+fo-j-y-t)+2*o+c+7≤0:=by
  rcases Sk with w|w
  ·linarith only[w,m12]
  ·linarith only[w,m8]
 by_contra fail
 push Not at fail
 obtain ⟨obj0,obj1,obj2,obj3,obj4,obj5,obj6,obj7,obj8,obj9,obj10,obj11,obj12,obj13,obj14,obj15,obj16,obj17,obj18,obj19⟩:=fail
 have L9:0≤E:=OB ee
 have Q8:0≤z:=OB nz
 have Q9:0≤t+(-1)*z:=OB zt
 have Uq:0≤(-1)*z+a:=OB za
 have RK:0≤-1+(-2)*o+a+h:=OB qa
 have K5:0≤n₀:=OB n0
 have Mp:0≤LG:=OB n1
 have Lq:0≤v:=OB nv
 have K6:0≤(-1)*p+n₀+LG:=OB parts
 have i5:0≤p+(-1)*n₀+(-1)*LG:=OB parts
 have Rf:0≤u:=OB m6
 have MT:0≤y:=OB y0
 have K9:0≤t+(-1)*a:=OB m8
 have L7:0≤-2+t+(-1)*h:=OB m9
 have P5:0≤c:=OB m10
 have K3:0≤-5+2*t+(-1)*c+(-1)*k:=OB m11
 have Qn:0≤-3+2*t+(-1)*c+(-2)*o:=OB m12
 have Nt:0≤(-1)*o+j+2*y:=OB m13
 have Kj:0≤o+(-1)*j+(-2)*y:=OB m13
 have L5:0≤-2097152+4*u+b+4*Zz:=OB YY
 have K4:0≤j+(-4)*u+(-2)*d:=OB YZ
 have Lg:0≤-524288+3*p+r+(-4)*v+k:=OB Us
 have Te:0≤-1048576+10*p+(-1)*o+(-1)*j+2*d+(-12)*v+(-2)*Zz+(-1)*z+a+3*k+e:=OB Yn
 have Q6:0≤2*u+d+(-1)*fo:=OB den
 have P6:0≤(-4)*r+b:=OB ru
 have Zh:0≤318958000+(-1000)*t+1197*v+(-2600)*n₀+(-1300)*LG:=OB u1B
 have Ud:0≤287575999999+(-1000000)*t+1103801*v+96674*z+(-2294668)*n₀+(-1147192)*LG:=OB a4
 have SE:0≤274040999999+(-1000000)*t+987960*v+163660*z+(-1978040)*n₀+(-988800)*LG:=OB eft
 have Zk:0≤283414999999+(-1000000)*t+1113741*v+115585*z+(-2231880)*n₀+(-1115773)*LG:=OB qat
 have Tf:(0≤-1787065695+t+66*v+2770*E+3288*z+2770*n₀+2770*LG∨0≤294334364933+(-1000000)*t+1153087*v+81240*z+(-2438450)*n₀+(-1219161)*LG):=OB h26
 have Zn:0≤299335999999+(-1000000)*t+1087331*v+67688*z+(-2436490)*n₀+(-1218181)*LG:=OB obj0
 have Y5:0≤301873999999+(-1000000)*t+1108016*v+63613*z+(-2490636)*n₀+(-1245221)*LG:=OB obj1
 have N9:0≤283795999999+(-1000000)*t+1101832*v+(-128)*E+109671*z+(-2244772)*n₀+(-1122289)*LG:=OB obj3
 have Zo:0≤284809999999+(-1000000)*t+1126357*v+(-126)*E+109203*z+(-2280921)*n₀+(-1140374)*LG:=OB obj4
 have Rh:0≤285001999999+(-1000000)*t+1125920*v+(-117)*E+108072*z+(-2284487)*n₀+(-1142110)*LG:=OB obj5
 have NL:0≤287046999999+(-1000000)*t+1124016*v+(-129)*E+98910*z+(-2316888)*n₀+(-1158323)*LG:=OB obj6
 have Q7:0≤296482999999+(-1000000)*t+1146553*v+(-144)*E+75293*z+(-2460846)*n₀+(-1230349)*LG:=OB obj7
 have Ue:0≤285070999999+(-1000000)*t+1113172*v+(-125)*E+105408*z+(-2276421)*n₀+(-1138094)*LG:=OB obj8
 have SF:0≤298002999999+(-1000000)*t+1147673*v+(-22780)*E+72576*z+(-2478426)*n₀+(-1239127)*LG:=OB obj9
 have To:0≤295766999999+(-1000000)*t+1122903*v+(-31034)*E+74742*z+(-2434298)*n₀+(-1217079)*LG:=OB obj10
 have SS:0≤279376999999+(-1000000)*t+1070781*v+(-104)*E+129025*z+(-2137647)*n₀+(-1068663)*LG:=OB obj11
 have Ug:0≤301917999999+(-1000000)*t+1162101*v+(-146)*E+67279*z+(-2521551)*n₀+(-1260696)*LG:=OB obj12
 have Uh:0≤291179999999+(-1000000)*t+1103560*v+(-146)*E+85519*z+(-2350477)*n₀+(-1175133)*LG:=OB obj15
 have Zp:0≤296003*1000000-(1000000*t+2446384*n₀+1223102*LG-1143624*v-74742*z+147*E)-1:=OB obj16
 have Pe:0≤294831999999+(-1000000)*t+1118652*v+(-30003)*E+76475*z+(-2418879)*n₀+(-1209322)*LG:=OB obj18
 have Nz:0≤289269999999+(-1000000)*t+1114047*v+(-119)*E+90374*z+(-2336795)*n₀+(-1168273)*LG:=OB obj19
 have S3:0≤272428344347-(1000000*t+1924341*n₀+961526*LG-961668*v-592*E-171022*z):=OB GSQ
 have Sm:0≤273849043894-(1000000*t+1980449*n₀+989979*LG-989228*v+11*E-163876*z):=OB GUW
 have N1:0≤286427429032-1000000*t+1098913*v+99221*z-2282276*n₀-1140995*LG-95*E:=OB Fkr
 have Yt:(0≤283414097943-1000000*t+1112974*v+110522*z-2228049*n₀-1113873*LG-92*E∨0≤-1304178515+2796*z+2400*(n₀+LG)-414*v+2398*E∨0≤-1304178516+2795*z+t+2400*(n₀+LG)-414*v+2398*E):=FkF
 have Sn:0≤276502747429-(1000000*t+2062239*n₀+1030870*LG-1026443*v+42*E-145541*z):=OB GST
 have On:0≤4+(-1)*t+a+b:=OB Uu
 have K8:0≤-4+t+4*c+(-1)*b+(-1)*a:=OB fu
 have LR:0≤-7+4*t+(-1)*c+(-2)*o+(-4)*r+4*j+4*y+(-4)*fo+(-4)*a:=OB ss
 have LP:0≤-5+2*t+c+(-1)*e:=OB I7X
 have Zq:0≤4+(-4)*c+b:=OB Uu
 have Tq:(0≤-4+t+(-1)*b+(-1)*a∨(0≤-4+4*c+(-1)*b∨0≤-2+2*c+(-1)*b+(-1)*a+h)):=OB Uu
 have L8:(0≤-4+t+o+(-1)*e∨0≤-2+2*c+2*o+(-1)*e):=OB comp
 have Ln:(0≤k+(-1)*e∨0≤4*r+2*a+(-1)*e):=OB OJ
 have Rt:(0≤(-4)*r+(-2)*a+k∨0≤(-4)*r+(-2)*a+e):=OB rev
 have Y7:(0≤-2+t+(-2)*r+2*j+2*y+(-2)*fo+(-2)*a∨0≤-7+2*t+(-1)*c+(-2)*o+(-4)*r+4*j+4*y+(-4)*fo+(-2)*a):=OB Sk
 rcases branch with ⟨yh,m16,m17,APy,m20,jd,rows⟩ | ⟨m27,m28,df,m30,LRQ,first,poles,p7b,paid47,p78,MG⟩
 ·have Yd:3*(1048576+o-e)+18*Zz+4*LG≤18*k+4*a+6*d+60*p-72*v:=by
   linarith only[APy,le_max_left (4*LG) (LG+3*z)]
  have i6:3*(1048576+o-e)+18*Zz+(LG+3*z)≤18*k+4*a+6*d+60*p-72*v:=by
   linarith only[APy,le_max_right (4*LG) (LG+3*z)]
  have O0:0≤3*j+(-2)*d+(-1)*a+(-1)*h:=OB yh
  have Mx:0≤(-3)*j+2*d+a+h:=OB yh
  have N0:0≤(-2)*y+(-1)*d+fo:=OB m16
  have Md:0≤-1048576+(-2)*j+(-2)*y+2*Zz+e:=OB m17
  have ft:0≤-3145728+60*p+(-3)*o+6*d+(-72)*v+(-18)*Zz+(-4)*LG+4*a+18*k+3*e:=OB Yd
  have i2:0≤15*(k-4*v)-20*Zz+3*a+6*d+2*j-z+50*p-2*LG:=OB m20
  have Y6:0≤p+j+(-1)*d+(-1)*z:=OB jd
  rcases rows with (ABc|⟨MG,u0,u1,u2,u3,u4⟩)|⟨MG,u0,u1,u2,u3,u4⟩|⟨MG,u0,u1,alt⟩|⟨MG,u0⟩
  ·rcases ABc with (⟨MG,u0,u1,u2,u3,u4⟩|⟨MG,u0,u1,u2,u3,u4⟩)|⟨MG,u0,u1,u2,u3,u4⟩|⟨MG,u0,u1,u2,u3,u4⟩
   ·simp only [Cp60.urg,sub_add_cancel] at MG
    rcases MG with ⟨pcH74,pcH75,pcH76,pcH89,pcH605,ct_bonus66,ct_price77Df1⟩|⟨pcH75,pcH90,pcH91,pcH92,pcH606,ct_bonus66,ct_price77Df2⟩|⟨pcH93,pcH94,pcH856,ct_price77Df3⟩
    ·exact ujG.Szd yh ct_bonus66 (by linarith only[K4,O0,Mx]) ct_price77Df1 pcH74 pcH76 L9 MT K9 L7 K3 L5 K4 On P6 N9 K5 K8 LP Md K6 L8
    ·exact ujG.Sze yh ct_bonus66 (by linarith only[K4,O0,Mx]) ct_price77Df2 pcH90 pcH91 L9 MT L7 K3 L5 K4 On P6 N9 RK K5 K8 LP Md Tq K6 L8
    ·exact ujG.Szf ct_price77Df3 pcH856 pcH93 L9 Rf MT K3 Kj L5 K4 P6 Rh K5 K8 LR LP O0 N0 Md Lq Tq K6
   ·have i3:0≤-1048576+31*p+(-1)*o+(-1)*j+4*d+(-33)*v+(-10)*Zz+(-3)*z+2*a+9*k+e:=OF u0 u1 u2 u3 u4
    simp only [Cp60.urg,Cp60.HRv,sub_add_cancel] at MG
    rcases MG with ⟨pcH98,pcH99,pcH100,pcH101,pcH1766,ct_bonus68,ct_exc338,ct_pay258x7,ct_eight78W⟩|⟨pcH98,pcH102,pcH103,pcHbonusX,ct_price77Dfx⟩|⟨pcH102,pcH104,pcH105,pcH106,pcHbonusY,ct_bonus64,ct_ufk,ct_price77Dfy,ct_eight78⟩
    ·exact ujG.S0Y ee EZm ct_eight78W ct_bonus68 (by linarith only[K4,O0,Mx]) ct_exc338 ct_pay258x7 pcH98 pcH99 (OC pcH1766 parts) K9 L7 K3 Qn Nt S3 Sm Sn L5 K4 P6 K5 K8 LR LP N0 Md Lq K6 L8 Ln Rt GY5 GY6
    ·exact ujG.S0Z ct_price77Dfx pcH102 (OB pcHbonusX) Q8 K3 S3 Kj L5 K4 Lg On RK Pe K5 K8 LP O0 Md Lq K6 L8
    ·exact ujG.S0a m13 ct_eight78 ct_bonus64 ct_price77Dfy ct_ufk pcH102 pcH106 K9 K3 Nt S3 L5 K4 On Pe K5 K8 LR LP N0 Md Lq K6 L8 Ln
   ·simp only [Cp60.urg,sub_add_cancel] at MG
    rcases MG with ⟨pcH112,pcH113,pcH114,pcHhaRoot,ct_price77Dgg⟩|⟨pcH115,pcH116,pcH117,pcH911,ct_price77Dgh,ct_haPay,ct_ha78H⟩|⟨pcH118,pcH119,pcHhbRaw,ct_hb78I⟩
    ·exact ujG.S1G u4 EIz h26 m17 m20 obj9 m20 ct_price77Dgg pcH112 pcH113 pcH114 L9 MT K9 K3 Kj L5 K4 Lg On N9 Rh NL RK K5 K8 LR LP O0 N0 Lq K6 L8 Ln
    ·exact ujG.S1H Us yh EZo EZp ct_haPay ct_ha78H ct_price77Dgh pcH115 pcH116 pcH117 L9 MT K9 K3 Nt Sm Sn Kj L5 K4 RK SS K5 K8 LR LP O0 N0 Md Lq K6 L8 Ln
    ·exact ujG.S1I qa m9 obj9 yh ct_hb78I (by linarith only[pcHhbRaw]) L9 Rf pcH118 pcH119 K3 S3 Sm Kj L5 K4 Lg On K5 K8 LP Lq K6
   ·have Xb:0≤-1048576+10*p+(-1)*o+(-3)*j+2*y+6*d+(-12)*v+(-2)*Zz+z+(-2)*LG+a+3*k+e:=OF u0 u1 u2 u3 u4
    have Yz:0≤-7340032+36*p+(-3)*o+8*r+5*y+2*d+b+(-40)*v+(-4)*z+(-13)*LG+6*a+10*k+3*e:=OF u0 u1 u2 u3 u4
    simp only [Cp60.urg,sub_add_cancel] at MG
    rcases MG with ⟨pcH125,pcH126,pcH918⟩
    ·exact ujG.S1J EIz L9 Q8 MT K9 Xb pcH126 P5 K3 Kj N9 Rh NL SS K5 LR LP N0 Md Lq K6 L8 Ln pcH918
  ·have Xf:0≤-31457280+172*p+(-2)*o+28*r+(-6)*j+12*d+7*b+(-216)*v+(-12)*Zz+(-10)*z+18*a+54*k+2*e:=OF u0 u1 u2 u3 u4
   simp only [Cp60.urg,sub_add_cancel] at MG
   rcases MG with ⟨pcH132,pcH133,ct_price77Dfz,ct_ea78Z⟩|⟨pcH134,pcH135⟩
   ·exact ujG.S0b EZn ct_ea78Z (by linarith only[K4,O0,Mx]) ct_price77Dfz Xf pcH132 pcH133 L9 K9 L7 K3 Nt K4 On Tf NL Pe K5 K8 LP Md Lq K6 L8
   ·exact ujG.Szc L9 Q8 K9 pcH134 pcH135 K3 Nt Kj L5 K4 P6 Q7 SF K5 K8 LR LP N0 Md Lq K6 L8 Rt
  ·have Z2:0≤-4194304+20*p+4*r+b+(-24)*v+(-1)*z+(-2)*LG+3*a+6*k:=OF u0 u1 u2 u3 u4
   have Xs:0≤-5242880+40*p+(-1)*o+4*r+(-1)*j+b+(-48)*v+(-6)*Zz+(-1)*z+(-3)*LG+4*a+12*k+e:=OF u0 u1 u2 u3 u4
   have Xv:0≤-4194304+22*p+4*r+2*d+b+(-24)*v+(-4)*z+(-2)*LG+4*a+6*k:=OF u0 u1 u2 u3 u4
   have Z3:0≤-4194304+30*p+4*r+d+b+(-36)*v+(-4)*Zz+(-1)*z+(-2)*LG+3*a+9*k:=OF u0 u1 u2 u3 u4
   have Z5:0≤-4194304+20*p+4*r+b+(-21)*v+(-1)*z+(-1)*LG+2*a+6*k:=OF u0 u1 u2 u3 u4
   simp only [Cp60.urg,sub_add_cancel] at MG
   rcases MG with ⟨pcH141,pcH142,pcH143,pcH636⟩|⟨pcH144,pcH1914⟩|⟨pcH145,pcH904⟩|⟨pcH146,pcH147,pcH148,pcH149,Ep4,ct_bonus68,ct_price77Z,ct_extra76gZ,ct_pb78⟩|⟨pcH146,pcH147,pcH150,pcH151,pcH152,pcH640,pcH1913,ct_extra76gZ⟩
   ·exact ujG.S06 L9 MT K9 L7 Xs pcH141 pcH142 K3 Kj Te P6 NL RK SF Ug K5 K8 LP Mx pcH636 Md Y6 K6 Rt
   ·exact ujG.S07 L9 Q8 K9 L7 Xv P5 pcH144 K3 Nt pcH1914 Te P6 NL Q7 K5 K8 LR Mx N0 Md K6 L8
   ·exact ujG.S08 u2 L9 Q8 K9 L7 pcH145 K3 Nt L5 K4 Te P6 Tf Rh To K5 K8 LR LP Mx N0 K6 L8 pcH904
   ·exact ujG.S09 ct_pb78 I7X obj9 ct_bonus68 ct_extra76gZ ct_price77Z pcH147 pcH148 L9 MT K9 L7 K3 Kj NL Q7 K5 K8 Mx Lq K6 L8 Rt
   ·exact ujG.S1A (by linarith only[K4,O0,Mx]) ct_extra76gZ L9 MT K9 L7 pcH146 pcH147 K3 pcH150 pcH151 pcH152 Nt Tf NL Q7 To K5 K8 LP Mx Md pcH640 Lq K6 L8 Rt
  ·have Rd:0≤6*p+2*y+2*u+2*d+(-4)*v+(-2)*Zz+(-1)*z+(-2)*LG+a+k:=OC u0 u1
   simp only [Cp60.urg,sub_add_cancel] at MG
   rcases MG with ⟨pcH156,pcH157⟩|⟨pcH156,pcH157⟩|pcH158|pcH158|pcH159
   ·exact ujG.S1B L9 K9 P5 K3 Rd pcH156 pcH157 Nt Kj L5 K4 NL Q7 K5 Nz K8 LR LP N0 Md K6 L8 Ln
   ·exact ujG.S1C L9 K9 P5 K3 Rd pcH156 pcH157 Nt Kj L5 K4 NL Q7 K5 Nz K8 LR LP N0 Md K6 L8 Ln
   ·exact ujG.S1D L9 Q8 K9 L7 K3 Rd pcH158 Kj L5 K4 SE Uh K5 Nz K8 LP Mx K6
   ·exact ujG.S1E L9 Q8 K9 L7 K3 Rd pcH158 Kj L5 K4 SE Uh K5 Nz K8 LP Mx K6
   ·exact ujG.S1F K9 P5 K3 Rd pcH159 Kj L5 K4 Lg SE RK K5 K8 LP Mp O0 Md Lq K6
  ·have Xx:0≤-1048576+5*p+(-1)*o+y+d+(-4)*v+(-1)*LG+k+e:=OB u0
   simp only [Cp60.urg,sub_add_cancel] at MG
   obtain ⟨pcH161,EWI⟩:=MG
   exact ujG.Szg obj6 obj7 (by linarith only[EWI]) L9 Rf MT P5 K3 Xx pcH161 N1 Kj K4 Lg Uq SF Ug K5 LR LP N0 Lq K6 L8
 ·have bb:4*(P+r-y-t)+2*o+c+11≤0:=by
   rcases first with w|w
   ·clear * - w m12;omega
   ·clear * - w m9;omega
  have Lw:0≤-11+4*t+(-1)*c+(-2)*o+(-4)*r+4*y+(-4)*P:=OB bb
  have Lo:0≤-1+(-1)*j+(-2)*P+a+h:=OB m27
  have ZB:0≤-2097152+14*p+(-2)*o+d+P+(-16)*v+(-2)*Zz+4*k+2*e:=OB m28
  have N6:0≤(-1)*d+fo:=OB df
  have O2:0≤-4194304+28*p+(-4)*o+(-4)*j+11*d+3*P+(-24)*v+(-2)*Zz+(-1)*z+(-6)*LG+a+6*k+4*e:=OB m30
  have ZH:(0≤2*y+t-4-2*(P+r)∨0≤4*y+2*(h+t-o)-c-7-4*P-4*r):=OB first
  have PR:(0≤-2097152+(-2)*d+2*fo+b+4*Zz∨0≤-524288+r+u+Zz):=OB poles
  have N7:0≤-1048576+14*p+(-1)*o+(-1)*j+3*d+P+(-16)*v+(-4)*Zz+(-1)*z+a+4*k+e:=OB p7b
  have Xy:0≤-2097152+22*p+(-2)*o+3*d+3*P+(-24)*v+(-6)*Zz+(-1)*z+a+6*k+2*e:=OB paid47
  simp only [Cp60.ICT,sub_add_cancel] at MG
  rcases MG with pcH172|⟨pcH173,pcH174,pcH175,pcH863,pcH1911,ct_price77Df6,ct_bonus65,ct_nq78F⟩|pcH176|⟨pcH178,pcH179,pcH612,DPN⟩|⟨pcH177,EWJ⟩|⟨pcH181,pcH614,DPN⟩|⟨pcH178,pcH180,pcH615⟩|⟨pcH183,pcH185,pcH186,pcH616,EWK,ct_price77DgC,ct_nq78C⟩|⟨pcH183,pcH184,Ep1,ct_price77DgD⟩|⟨pcH187,pcH188,pcH189,pcH618,ct_price77DgE⟩|⟨pcH193,pcH194,pcH196,pcH197,pcH878,D2m,b76gFHigh,ct_payoff,extraV76⟩|⟨pcH190,pcH191,pcH192,pcH620⟩|⟨pcH193,pcH194,pcH195,pcH196,pcH891,HeE,b76gHHigh,ct_price77DgH⟩|⟨pcH198,pcH197⟩|⟨pcH198,pcH188,pcH623,ct_price77DgJ⟩|⟨pcH199,ct_ufk⟩|⟨pcH200,Etf,ct_price77L,ct_b76gL⟩|⟨pcH201,pcH202,ct_price77DgM,ct_nr78M⟩|⟨pcH201,pcH203,pcH204,pcH627,EWL⟩|⟨pcH201,pcH206,pcH207,pcH628⟩|⟨pcH208,pcH629,ct_price77DgP14,ct_price77DgP1,ct_price77DgP13,ct_price77DgP17,ct_nr78P⟩|⟨pcH209,pcH210,pcH214,pcH630,ct_bonus68,ct_price77DgQ⟩|⟨pcH209,pcH210,pcH211,Ep2,ct_price77DgR⟩|⟨pcH206,pcH210,pcH213,pcH632,pcH1912,ct_price77DgS⟩|⟨pcH215,pcH216,pcH217,pcH901,Ep3,ct_price77DgT,ct_nr78T⟩|⟨pcH218,pcH219,pcH220,ct_nr78U⟩|pcH221
  ·exact ujG.Szh L9 Rf L7 K3 Lw Lo N6 pcH172 Kj K4 P6 Uq Q7 SF K5 K8 LR Lq K6
  ·exact ujG.Szi ct_nq78F ct_bonus65 ct_price77Df6 pcH174 pcH175 L9 K9 L7 K3 Lw Lo PR N7 N1 Kj L5 K4 Lg N9 K5 K8 LR LP K6 L8 Ln
  ·exact ujG.Szj L9 K9 L7 P5 K3 Lw Lo O2 PR N7 pcH176 Kj L5 K4 Lg Ud N9 NL K5 Nz K8 LR LP Lq K6 L8 Ln
  ·exact ujG.Szk p78 (by linarith only[DPN]) L9 K9 L7 K3 Lw Lo pcH178 Kj EYb L5 Q9 K4 Lg K5 Nz K8 Mp pcH612 Lq K6 L8 Ln
  ·exact ujG.Szl (by linarith only[EWJ]) MT K9 L7 P5 K3 Lo O2 N7 Kj L5 Q9 K4 Lg FIB Q6 K5 K8 LR LP Mp K6 L8
  ·exact ujG.S0k (by linarith only[DPN]) L9 K9 L7 K3 Lw Lo N6 N1 Kj L5 Q9 K4 Lg K5 K8 LR Mp pcH614 K6 L8 Ln
  ·exact ujG.S0l L9 MT K9 L7 K3 Qn Lw Lo O2 N7 pcH178 Kj L5 K4 Lg SE N9 K5 K8 LR LP pcH615 K6
  ·exact ujG.S0m p78 ct_nq78C ct_price77DgC (by linarith only[EWK]) pcH616 K9 L7 K3 Lw Lo N1 Kj EYb L5 Q9 K4 Lg Pe K5 K8 Mp Lq K6 L8 Ln
  ·exact ujG.S0n ct_price77DgD pcH183 pcH184 L9 K9 L7 K3 Lw Lo O2 Kj L5 K4 Lg On Q6 Ue K5 K8 LR LP K6 L8 Ln
  ·exact ujG.S0o m30 ct_price77DgE pcH187 pcH189 pcH618 MT K9 L7 K3 Lw Lo N7 N1 Kj L5 K4 Lg Q6 Pe K5 K8 LR LP K6 L8 Ln Eai
  ·exact ujG.S0p EZj EZk pcH878 poles ct_payoff extraV76 (by linarith only[D2m]) (by linarith only[b76gFHigh]) pcH196 L9 K9 L7 K3 Lw Lo N6 Kj L5 K4 Lg N9 K5 K8 LR Lq K6 L8 Ln Eai
  ·exact ujG.S0q p78 K9 L7 K3 Lw Lo N6 Kj L5 pcH190 pcH191 pcH192 Q9 K4 FIB K5 Nz K8 LR Mp pcH620 K6 L8 Ln
  ·exact ujG.S0r n1 FkF obj9 poles ss ct_price77DgH (by linarith only[b76gHHigh]) pcH195 pcH196 pcH891 L9 MT K9 L7 K3 Lw Lo N1 Kj L5 K4 Lg K5 K8 Lq K6 L8 Ln Eai
  ·exact ujG.S0s L9 K9 L7 K3 Lw Lo O2 N7 Kj L5 pcH197 pcH198 K4 Lg N9 SS K5 K8 Mp Lq K6 L8 Ln
  ·exact ujG.S0t p78 N1 ct_price77DgJ pcH198 pcH623 L9 K9 L7 K3 Lw Lo PR N7 Kj L5 Q9 K4 Lg On Q6 K5 Nz K8 LR LP K6 L8 Ln
  ·exact ujG.S0u OJ ct_ufk L9 K9 L7 K3 Lw Lo N6 O2 PR N7 N1 Kj L5 pcH199 K4 Lg K5 Nz K8 LR LP K6 L8 DFE
  ·exact ujG.S0v m8 ct_b76gL ct_price77L L7 K3 Lw Lo N6 O2 PR Sn N1 Kj EYb L5 K4 Lg Pe K5 K8 LR LP Mp Lq Tq K6 Ln
  ·exact ujG.S0w DFE ct_nr78M m12 ct_price77DgM pcH201 pcH202 MT K9 L7 K3 Lw Lo N6 PR N7 Kj L5 K4 Lg K5 K8 LP Mp Lq K6 L8 Ln Y7 Eai
  ·exact ujG.S0x Fkr zt (by linarith only[EWL]) MT K9 L7 K3 Lw Lo N6 Kj L5 K4 pcH201 pcH203 pcH204 Lg Q6 Ud K5 Nz K8 LR Mp pcH627 Lq K6 L8 Ln
  ·exact ujG.S0y L9 K9 L7 K3 Qn Lw Lo Kj L5 K4 Lg N9 SS K5 K8 Mp pcH628 Lq K6
  ·exact ujG.S0z EZl ct_nr78P pcH208 ct_price77DgP1 ct_price77DgP13 ct_price77DgP14 ct_price77DgP17 pcH629 K9 L7 K3 Lw Lo N6 Kj EYb L5 K4 Lg Pe K5 K8 LR Mp Lq K6 L8 Ln
  ·exact ujG.S00 comp nz poles Uc ct_bonus68 ct_price77DgQ pcH210 pcH630 L9 MT K9 L7 K3 Qn Lw Lo N6 Kj L5 K4 Lg N9 K5 K8 LR K6 Ln Eai
  ·exact ujG.S01 ct_price77DgR pcH209 L9 K9 L7 K3 Lw Lo N1 Kj L5 K4 Lg FIB Q6 K5 K8 LR LP Mp K6 L8 Ln
  ·exact ujG.S02 ct_price77DgS pcH210 pcH632 K9 L7 K3 Qn Lw Lo N7 Kj L5 K4 Lg Q6 K5 K8 LR LP Mp K6 Ln DFE
  ·exact ujG.S03 m6 DFE ct_nr78T ct_price77DgT pcH216 pcH217 pcH901 L9 K9 L7 K3 Lw Lo PR N1 Kj EYb L5 K4 Lg Pe K5 K8 LR LP Mp K6 L8 Ln
  ·exact ujG.S04 ct_nr78U L9 K9 L7 K3 Qn Lw Lo O2 PR Kj L5 K4 pcH218 pcH219 pcH220 Rh NL Ue K5 K8 LR LP Lq K6 L8 Ln
  ·exact ujG.S05 L9 Rf K9 L7 P5 K3 Lw Lo N6 O2 N7 Xy Kj L5 Q9 K4 Lg pcH221 Y5 To K5 K8 LR K6 L8 Ln
end
end ProximityPrize.SubmissionBinaryLower.ubQ
section ProofsCompanionGather63
section UnitCompanionCharge68
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open scoped Classical BigOperators
open ucs
set_option maxHeartbeats 2400000
set_option maxRecDepth 6400
variable {o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w MO ZJ:ℤ}
def ufQ (c:Tag) (flag flat pure:Bool) (k l s a d o z i b yy P R H T v w MO SL:ℤ):ℤ:=match c with
 | .four=>if flag then 10*k-7*s+7*a+4*d-2*o-15*z+46*i-27*b+7*R+34*H+2*v else 0
 | .eight=>8*k-1*l-8*s+3*a+9*d-4*o-5*z+31*i-17*b+2*R+24*H
 | .ha=>0
 | .hb=>2*k-1*l-2*s-1*a+2*d+2*o+12*i-5*b+7*yy-2*R+5*H+3*v
 | .eb=>0
 | .pb=>11*k+3*a+2*d+1*o-2*z+51*i-15*b+2*H-1*T+8*v
 | .qa=>0
 | .qb=>0
 | .lg=>0
 | .nq=>if flat then (if pure then 38*k-21*l-43*s+17*a-10*d+24*o-17*z+130*i-8*b+38*P-31*R+21*H+32*w else 7*k-4*l-6*s+2*a-1*d+4*o-2*z+33*i-9*b+7*P-6*R+9*H+2*T+7*w+1*SL) else 4*k-1*l+2*a+2*o-2*z+22*i-6*b+4*P-1*R+8*H+6*T+1*w+3*SL
 | .nr=>if flat then 21*k-4*l-24*s+4*a+11*d-4*z+74*i-8*b+8*yy+3*P-2*R+4*v else 0
 | _=>0

theorem MvZ {c:Tag} {flag active flat pure:Bool} {SL:ℤ} (r:Cell c o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w)
    (p:AHb c k l s a d o i b yy P R H T v)
    (AXs:ulN c flag active (k+4*H) o l a g yy R T v w MO)
    (BAy:e=1→i=0→a=1→∀ j:ℤ,h=4*j→2*j<m→m≤1)
    (common:c.zero=false→d+2*min g KI≤P) (root:u2s c flat R T SL∧(c=.nq→u0s flat pure R T SL))
    (AD2:0≤ZJ) (AFG:e=1→i=0→H=0→0<a→1≤ZJ):
    0≤ufQ c flag flat pure k l s a d o (a%2) i b yy P R H T v w MO SL:=by
  have Cql:e=1→i=0→a=1→h=0→m≤1:=by
   intro en iz an hn
   by_contra! hm
   exact (not_le.mpr hm) (BAy en iz an 0 (OB hn) (by omega))

  cases c with
  | nq=>
    have Re:=root.2 rfl
    cases flat
    ·exact Sgd r p ZJ AD2 AFG SL Re (common rfl) Cql
    simp only [u0s,ite_true] at Re
    cases pure
    ·exact Sgc r p ZJ AD2 AFG SL Re.1 Re.2 (common rfl) BAy Cql
    ·exact M2r r p ZJ AD2 AFG Re.2 (common rfl) BAy Cql
  | eb=>exact le_refl (0:ℤ)
  | pb=>exact Pdm r p
  | lg=>exact le_refl (0:ℤ)
  | hb=>exact Pdl r p
  | qb=>exact le_refl (0:ℤ)
  | eight=>exact Jq5 r p AXs
  | four=>
    cases flag
    ·exact le_refl (0:ℤ)
    ·exact Sge r p AXs
  | ha=>exact le_refl (0:ℤ)
  | qa=>exact le_refl (0:ℤ)
  | nr=>
    cases flat
    ·exact le_refl (0:ℤ)
    ·exact u5H r p (root.1 rfl) (common rfl) BAy
  | _=>exact le_refl (0:ℤ)

theorem SKi {F:Type} (c:Tag) (flag flat pure:Bool) (set:Finset F) (k l s a d o z i b yy P R H T v w MO SL:F→ℤ):
    (∑ x∈set,ufQ c flag flat pure (k x) (l x) (s x) (a x) (d x) (o x) (z x) (i x) (b x) (yy x) (P x) (R x) (H x) (T x) (v x) (w x) (MO x) (SL x))=
    ufQ c flag flat pure (∑ x∈set,k x) (∑ x∈set,l x) (∑ x∈set,s x) (∑ x∈set,a x) (∑ x∈set,d x) (∑ x∈set,o x) (∑ x∈set,z x)
     (∑ x∈set,i x) (∑ x∈set,b x) (∑ x∈set,yy x) (∑ x∈set,P x) (∑ x∈set,R x) (∑ x∈set,H x) (∑ x∈set,T x)
     (∑ x∈set,v x) (∑ x∈set,w x) (∑ x∈set,MO x) (∑ x∈set,SL x):=by
  cases c<;>cases flag<;>cases flat<;>cases pure<;>simp only[ufQ,Bool.false_eq_true,ite_false,ite_true,Finset.sum_const_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]

theorem SKh (c:Tag) (flag flat pure:Bool) (k l s a d o z i b yy P R H T v w MO SL j ALt W₀ AFP AS6:ℤ)
    (r:0≤ufQ c flag flat pure k l s a d o z i b yy P R H T v w MO SL) (ij:i≤j) (vv:v≤ALt) (ww:w≤W₀) (ff:MO≤AFP) (ef:SL≤AS6):
    0≤ufQ c flag flat pure k l s a d o z j b yy P R H T ALt W₀ AFP AS6:=by
  cases c<;>cases flag<;>cases flat<;>cases pure<;>simp only[ufQ,Bool.false_eq_true,ite_false,ite_true] at*<;>omega

end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end UnitCompanionCharge68

section UnitCompanionGather63
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxHeartbeats 1200000
variable {o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w MO:ℤ}

theorem Sga (r:Cell .eight o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w)
    {flag active:Bool} (AXs:ulN .eight flag active (k+4*H) o l a g yy R T v w MO):
    0≤k+2*d+3*i+T:=by
 have tp:=r.tp
 by_cases pos:0≤d
 ·omega
 have A4W:d= -1∧o= -1∧i=1∧e=1∧a=0∧y=1:=by
  have se:=r.data.site
  have an:=r.data.leading
  have hn:=r.data.middle
  have eq:=r.data.factor
  have so:=r.data.source
  have ss:=r.data.ABq
  have fo:=r.data.Zd
  omega
 have gp:0<g:=by
  have gy:=(r.node A4W.2.2.2.1).1
  split at gy<;>omega
 have yr:yy=0:=r.red.resolve_left (ne_of_gt gp)
 obtain ⟨xr,_,_,zr,eq,_,_,ez,_,_,pick⟩:=r.raw.AHq
 have pt:=pick.yL rfl
 simp only [Tag.kM,AML.jJ] at pt
 obtain ⟨_,_,_,AF7,_,_,_,ez₀,info⟩:=AXs
 simp only [unC] at info
 have i4:AF7%4=0:=info.2.1
 have k4:k%4=0:=by omega
 have t4:T%4=3:=by omega
 omega

end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end EarlierProof

namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
section
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
variable {o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w MO:ℤ}
def ufP (c:Tag) (flag:Bool) (k l s a d o z i b yy P R H T v w MO:ℤ):ℤ:=match c with
 | .ea=>2*k-l-d+o+6*i-R+2*H+v+2*w
 | .eight=>4*k-2*l-s+a+d-o-4*z+17*i-8*b+R+4*H
 | .four=>if flag then 3*k-l+9*i-R+v+4*MO else 2*k-s+a+d+6*i+v
 | .ha=>if flag then 2*k-2*l+a-z+10*i-b+4*MO else k-l+a+2*d-o-z+4*i+4*yy+2*v
 | .hb=>2*k-l-s+a-3*z+9*i+2*yy+H+v
 | .nq=>5*k-2*l-4*s+a+o-z+18*i-4*b+2*P+2*w
 | .pb=>k+a-d+2*o-z+4*i-2*T+2*v
 | .qa=>k-d+o+2*z+3*i-2*b+T
 | .qb=>2*k-l+a+2*d-o-z+9*i-3*b+4*yy+T+2*v
 | .Aap=>3*k-2*l+4*a+12*d-6*o-6*z+12*i
 | _=>0

theorem MvU {c:Tag} {flag active:Bool} (r:Cell c o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w)
    (p:AHb c k l s a d o i b yy P R H T v)
    (AXs:ulN c flag active (k+4*H) o l a g yy R T v w MO):
    0≤ufP c flag k l s a d o (a%2) i b yy P R H T v w MO:=by
  cases c with
  | ea=>exact PdS r p
  | eight=>exact G3r r p
  | four=>
    cases flag
    ·exact SgO r p AXs
    ·exact M8Z r p AXs
  | ha=>
    cases flag
    ·exact O3P r p AXs
    ·exact O3O r p AXs
  | hb=>exact PdT r p
  | nq=>exact IyS r p
  | pb=>exact PdU r p
  | qa=>exact PdV r p
  | qb=>exact PdW r p
  | Aap=>exact SgP r p
  | _=>exact le_refl (0:ℤ)

variable {ZJ:ℤ}
theorem Pda (r:Cell .ns o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w):
 0≤k-2*d+o+a%2+2*i+T:=by
 obtain ⟨AFb,y₀,Kc,AF7,_,_,hu,_,_,_,pick⟩:=r.raw.AHq
 have ht:=r.tp
 have site:=r.data.site
 have fac:=r.data.Zd
 have src:=r.data.ABq
 have ke:=r.ke
 have even:Kc%2=0:=(show EvA (g-yy) (R-T) AFb y₀ Kc AF7 from pick.new).e
 omega
def ufT (c:Tag) (flag active:Bool) (k l s a d o z i b yy P R H T v w MO ZJ:ℤ):ℤ:=match c with
 | .eight=>if active then
     (if flag then 2*k-1*l-1*s+1*d+6*i+2*yy-1*R+1*w+4*MO
      else 2*k-2*l+1*s-1*a+1*d-1*z+8*i+2*yy-1*R+1*w)
    else 7*k-9*s+2*a+3*d-2*z+24*i-8*b+1*R+2*H
 | .pb=>k+a+3*i-2*T+2*v+2*o-4*d
 | .ea=>2*k-1*l-2*d+1*o+6*i-1*R+2*H+1*v+2*w
 | .eb=>1*k+1*a+1*d+1*z+1*i+1*v
 | .hb=>2*k-1*l-1*s+1*a-3*z+9*i-1*b+2*yy+1*H+1*v
 | .nr=>17*k-3*l-19*s+4*a+7*d+1*o-4*z+60*i-8*b+8*yy+1*P-1*R+4*v
 | .nq=>8*k-3*l-8*s+2*a+2*d+1*o-2*z+28*i+4*P-2*R+2*w+2*ZJ
 | .qa=>2*k+1*a+3*z+6*i-4*b+2*T
 | .ns=>k-2*d+o+z+2*i+T
 | .ha=>if flag then 0 else 2*k-1*l+1*z+8*i-1*b+4*yy+1*T+2*v
 | .four=>if flag then 2*k-2*s+2*a+1*d-2*z+8*i-8*b+2*R else 3*k+2*a-4*z+12*i+2*v
 | _=>0
theorem MvV {c:Tag} {flag active:Bool} (r:Cell c o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w)
    (p:AHb c k l s a d o i b yy P R H T v)
    (AXs:ulN c flag active (k+4*H) o l a g yy R T v w MO)
    (AD2:0≤ZJ) (AFG:e=1→i=0→H=0→0<a→1≤ZJ):
    0≤ufT c flag active k l s a d o (a%2) i b yy P R H T v w MO ZJ:=by
  cases c with
  | eight=>
    cases active
    ·exact M2l r p AXs
    cases flag
    ·exact M2k r p AXs
    ·exact SgQ r p AXs
  | pb=>exact Hgh r p
  | ea=>exact PdX r p
  | eb=>exact PdY r p
  | hb=>exact PdZ r p
  | nr=>exact IyT r p
  | nq=>exact LqB r p ZJ AD2 AFG
  | qa=>exact Pdb r p
  | ns=>exact Pda r
  | ha=>
    cases flag
    ·exact O3Q r p AXs
    ·exact le_refl (0:ℤ)
  | four=>
    cases flag
    ·exact SgS r p AXs
    ·exact SgR r p AXs
  | _=>exact le_refl (0:ℤ)

def ufK (c:Tag) (flag active:Bool) (k l s a d o z i b yy P R H T v w MO ZJ:ℤ):ℤ:=match c with
 | .hb=>2*k-1*l-1*s+1*a+2*d-1*o-2*z+8*i-3*b+2*yy+1*H+1*v
 | .qb=>1*k-1*l+1*o-2*z+5*i+2*yy-1*R+1*v
 | .Aap=>2*k-2*l+1*a-1*z+10*i-2*b+2*w
 | .ea=>2*k-1*l-1*s+1*z+7*i-1*b-1*R+2*H+2*w
 | .eb=>1*k-1*s+1*d+2*z+1*i
 | .qa=>2*k-1*l+1*a+2*d-1*o+9*i-3*b+4*yy+1*T+2*v
 | .nr=>74*k-8*l-92*s+24*a+38*d+6*o-24*z+265*i-56*b+50*yy-3*R+25*v
 | .ns=>2*k-1*l-2*s+1*o+8*i+2*P
 | .ha=>if flag then 0 else 3*k-1*l-3*s+1*a+2*d+10*i+4*yy+2*v
 | .nq=>7*k-3*l-6*s+1*a+3*d-1*z+25*i-1*b+3*P-2*R+2*w
 | .four=>if flag then 4*k-1*s+2*a+2*d-1*o-2*z+14*i-4*b+1*R+1*H+2*v else 1*k-1*s+1*a-3*z+6*i-4*b+1*R+2*H
 | .eight=>4*k-2*l-1*s+2*a-3*d-5*z+17*i-8*b+1*R+1*H
 | _=>0
theorem uz8 {c:Tag} {flag active:Bool} (r:Cell c o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w)
    (p:AHb c k l s a d o i b yy P R H T v)
    (AXs:ulN c flag active (k+4*H) o l a g yy R T v w MO)
    (AD2:0≤ZJ) (AFG:e=1→i=0→H=0→0<a→1≤ZJ):
    0≤ufK c flag active k l s a d o (a%2) i b yy P R H T v w MO ZJ:=by
  cases c with
  | hb=>exact Pde r p
  | qb=>exact Pdg r p
  | Aap=>exact SgV r p
  | ea=>exact Pdc r p
  | eb=>exact Pdd r p
  | qa=>exact Pdf r p
  | nr=>exact EJb r p
  | ns=>exact GeV r p
  | ha=>
    cases flag
    ·exact O3R r p AXs
    ·exact le_refl (0:ℤ)
  | nq=>exact IyU r p ZJ AD2 AFG
  | four=>
    cases flag
    ·exact SgU r p AXs
    ·exact SgT r p AXs
  | eight=>exact M2m r p AXs
  | _=>exact le_refl (0:ℤ)

def ufb (c:Tag) (flag active:Bool) (k l s a d o z i b yy P R H T v w MO ZJ:ℤ):ℤ:=match c with
 | .four=>if flag then 1*k-1*s+1*a-2*z+5*i-4*b+1*R+1*H else 3*k-1*l+1*a-1*d-3*z+12*i+1*H+1*v
 | .ha=>if flag then 0 else 1*k-1*l+1*a+6*d-2*o+7*i+2*yy+1*v
 | .ea=>3*k-2*s+1*a+2*d-1*o+9*i+1*H+2*v
 | .eb=>1*k+1*d+2*z+3*i-2*b+1*v
 | .pb=>3*k+3*a-4*d+6*o-9*z+18*i-6*T+6*v
 | .nr=>161*k-26*l-188*s+42*a+86*d-42*z+568*i-68*b+68*yy+18*P-6*R+34*v
 | .nq=>16*k-6*l-16*s+4*a+6*d+1*o-4*z+57*i-1*b+8*P-4*R+1*H+4*w+1*ZJ
 | .eight=>7*k-2*l-5*s+2*a+3*d-2*o-2*z+24*i-8*b+1*R+2*H
 | _=>0

theorem IAs {c:Tag} {flag active:Bool} (r:Cell c o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w)
    (p:AHb c k l s a d o i b yy P R H T v)
    (AXs:ulN c flag active (k+4*H) o l a g yy R T v w MO)
    (BAy:e=1→i=0→a=1→∀ j:ℤ,h=4*j→2*j<m→m≤1)
    (AD2:0≤ZJ) (AFG:e=1→i=0→H=0→0<a→1≤ZJ):
    0≤ufb c flag active k l s a d o (a%2) i b yy P R H T v w MO ZJ:=by
  have Cql:e=1→i=0→a=1→h=0→m≤1:=by
   intro en iz an hn
   by_contra! hm
   exact (not_le.mpr hm) (BAy en iz an 0 (OB hn) (by omega))
  have IyP:e=1→i=0→a=1→h=4→m≤2:=by
   intro en iz an hn
   by_contra! hm
   have le:=BAy en iz an 1 (OB hn) (by omega)
   exact OC le hm
  cases c with
  | four=>
    cases flag
    ·exact SgX r p AXs
    ·exact SgW r p AXs
  | ha=>
    cases flag
    ·exact LX5 r p AXs
    ·exact le_refl (0:ℤ)
  | ea=>exact Pdh r p
  | eb=>exact Pdi r p
  | pb=>exact Pdk r p
  | nr=>exact LqC r p IyP
  | nq=>exact Pdj r p Cql ZJ AD2 AFG
  | eight=>exact M2p r p
  | _=>exact le_refl (0:ℤ)

def ufp (c:Tag) (flag active:Bool) (k l s a d o z i b yy P R H T v w MO ZJ:ℤ):ℤ:=match c with
 | .eight=>7*k-5*l+1*s+2*a+3*d-5*o-4*z+26*i-8*b+1*R+4*H
 | .ha=>if flag then 0 else 3*k-5*s+1*a+3*d+1*o+12*i+2*yy+1*v
 | .pb=>1*k+2*o+4*i-2*T+2*v
 | _=>0

theorem MvW {c:Tag} {flag active:Bool} (r:Cell c o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w)
    (p:AHb c k l s a d o i b yy P R H T v)
    (AXs:ulN c flag active (k+4*H) o l a g yy R T v w MO)
    (BAy:e=1→i=0→a=1→∀ j:ℤ,h=4*j→2*j<m→m≤1)
    (AD2:0≤ZJ) (AFG:e=1→i=0→H=0→0<a→1≤ZJ):
    0≤ufp c flag active k l s a d o (a%2) i b yy P R H T v w MO ZJ:=by
  cases c with
  | ha=>
    cases flag
    ·exact M2o r p AXs
    ·exact le_refl (0:ℤ)
  | pb=>exact O3S r p
  | eight=>exact M2n r p
  | _=>exact le_refl (0:ℤ)

def ufh (c:Tag) (flag active:Bool) (k l s a d o z i b yy P R H T v w MO ZJ:ℤ):ℤ:=match c with
 | .eight=>1*k+2*d+3*i+1*T
 | .ha=>if flag then 0 else 3*k-5*s+3*a+6*d-1*o-4*z+15*i-3*b+5*yy-1*R+7*H+2*v+2*w
 | .pb=>10*k+1*s+1*a-3*d+18*o-1*z+42*i-3*b+1*yy+10*H-18*T+19*v
 | _=>0

theorem MvY {c:Tag} {flag active:Bool} (r:Cell c o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w)
    (p:AHb c k l s a d o i b yy P R H T v)
    (AXs:ulN c flag active (k+4*H) o l a g yy R T v w MO)
    (BAy:e=1→i=0→a=1→∀ j:ℤ,h=4*j→2*j<m→m≤1)
    (AD2:0≤ZJ) (AFG:e=1→i=0→H=0→0<a→1≤ZJ):
    0≤ufh c flag active k l s a d o (a%2) i b yy P R H T v w MO ZJ:=by
  cases c with
  | ha=>
    cases flag
    ·exact Sgb r p AXs
    ·exact le_refl (0:ℤ)
  | pb=>exact O3T r p
  | eight=>simpa only [ufh,one_mul] using Sga r AXs
  | _=>exact le_refl (0:ℤ)

end

section
open scoped Classical BigOperators
open Polynomial ubl ubY ucB ucP ucs
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 1800000
set_option maxRecDepth 6400

theorem SKU {F:Type} (c:Tag) (flag:Bool) (set:Finset F) (k l s a d o z i b yy P R H T v w MO:F→ℤ):
    (∑ x∈set,ufP c flag (k x) (l x) (s x) (a x) (d x) (o x) (z x) (i x) (b x) (yy x) (P x) (R x) (H x) (T x) (v x) (w x) (MO x))=
    ufP c flag (∑ x∈set,k x) (∑ x∈set,l x) (∑ x∈set,s x) (∑ x∈set,a x) (∑ x∈set,d x) (∑ x∈set,o x) (∑ x∈set,z x)
     (∑ x∈set,i x) (∑ x∈set,b x) (∑ x∈set,yy x) (∑ x∈set,P x) (∑ x∈set,R x) (∑ x∈set,H x) (∑ x∈set,T x)
     (∑ x∈set,v x) (∑ x∈set,w x) (∑ x∈set,MO x):=by
  cases c<;>cases flag<;>simp only[ufP,Bool.false_eq_true,ite_false,ite_true,Finset.sum_const_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]

theorem SKT (c:Tag) (flag:Bool) (k l s a d o z i b yy P R H T v w MO j ALt W₀ AFP:ℤ)
    (r:0≤ufP c flag k l s a d o z i b yy P R H T v w MO) (ij:i≤j) (vv:v≤ALt) (ww:w≤W₀) (ff:MO≤AFP):
    0≤ufP c flag k l s a d o z j b yy P R H T ALt W₀ AFP:=by
  cases c<;>cases flag<;>simp only[ufP,Bool.false_eq_true,ite_false,ite_true] at*<;>omega

theorem SKW {F:Type} (c:Tag) (flag active:Bool) (set:Finset F) (k l s a d o z i b yy P R H T v w MO ZJ:F→ℤ):
    (∑ x∈set,ufT c flag active (k x) (l x) (s x) (a x) (d x) (o x) (z x) (i x) (b x) (yy x) (P x) (R x) (H x) (T x) (v x) (w x) (MO x) (ZJ x))=
    ufT c flag active (∑ x∈set,k x) (∑ x∈set,l x) (∑ x∈set,s x) (∑ x∈set,a x) (∑ x∈set,d x) (∑ x∈set,o x) (∑ x∈set,z x)
     (∑ x∈set,i x) (∑ x∈set,b x) (∑ x∈set,yy x) (∑ x∈set,P x) (∑ x∈set,R x) (∑ x∈set,H x) (∑ x∈set,T x)
     (∑ x∈set,v x) (∑ x∈set,w x) (∑ x∈set,MO x) (∑ x∈set,ZJ x):=by
  cases c<;>cases flag<;>cases active<;>simp only[ufT,Bool.false_eq_true,ite_false,ite_true,Finset.sum_const_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]

theorem SKV (c:Tag) (flag active:Bool) (k l s a d o z i b yy P R H T v w MO ZJ j ALt W₀ AFP AS6:ℤ)
    (r:0≤ufT c flag active k l s a d o z i b yy P R H T v w MO ZJ) (ij:i≤j) (vv:v≤ALt) (ww:w≤W₀) (ff:MO≤AFP) (ef:ZJ≤AS6):
    0≤ufT c flag active k l s a d o z j b yy P R H T ALt W₀ AFP AS6:=by
  cases c<;>cases flag<;>cases active<;>simp only[ufT,Bool.false_eq_true,ite_false,ite_true] at*<;>omega

theorem SKY {F:Type} (c:Tag) (flag active:Bool) (set:Finset F) (k l s a d o z i b yy P R H T v w MO ZJ:F→ℤ):
    (∑ x∈set,ufK c flag active (k x) (l x) (s x) (a x) (d x) (o x) (z x) (i x) (b x) (yy x) (P x) (R x) (H x) (T x) (v x) (w x) (MO x) (ZJ x))=
    ufK c flag active (∑ x∈set,k x) (∑ x∈set,l x) (∑ x∈set,s x) (∑ x∈set,a x) (∑ x∈set,d x) (∑ x∈set,o x) (∑ x∈set,z x)
     (∑ x∈set,i x) (∑ x∈set,b x) (∑ x∈set,yy x) (∑ x∈set,P x) (∑ x∈set,R x) (∑ x∈set,H x) (∑ x∈set,T x)
     (∑ x∈set,v x) (∑ x∈set,w x) (∑ x∈set,MO x) (∑ x∈set,ZJ x):=by
  cases c<;>cases flag<;>cases active<;>simp only[ufK,Bool.false_eq_true,ite_false,ite_true,Finset.sum_const_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]

theorem SKX (c:Tag) (flag active:Bool) (k l s a d o z i b yy P R H T v w MO ZJ j ALt W₀ AFP AS6:ℤ)
    (r:0≤ufK c flag active k l s a d o z i b yy P R H T v w MO ZJ) (ij:i≤j) (vv:v≤ALt) (ww:w≤W₀) (ff:MO≤AFP) (ef:ZJ≤AS6):
    0≤ufK c flag active k l s a d o z j b yy P R H T ALt W₀ AFP AS6:=by
  cases c<;>cases flag<;>cases active<;>simp only[ufK,Bool.false_eq_true,ite_false,ite_true] at*<;>omega

theorem SKa {F:Type} (c:Tag) (flag active:Bool) (set:Finset F) (k l s a d o z i b yy P R H T v w MO ZJ:F→ℤ):
    (∑ x∈set,ufb c flag active (k x) (l x) (s x) (a x) (d x) (o x) (z x) (i x) (b x) (yy x) (P x) (R x) (H x) (T x) (v x) (w x) (MO x) (ZJ x))=
    ufb c flag active (∑ x∈set,k x) (∑ x∈set,l x) (∑ x∈set,s x) (∑ x∈set,a x) (∑ x∈set,d x) (∑ x∈set,o x) (∑ x∈set,z x)
     (∑ x∈set,i x) (∑ x∈set,b x) (∑ x∈set,yy x) (∑ x∈set,P x) (∑ x∈set,R x) (∑ x∈set,H x) (∑ x∈set,T x)
     (∑ x∈set,v x) (∑ x∈set,w x) (∑ x∈set,MO x) (∑ x∈set,ZJ x):=by
  cases c<;>cases flag<;>cases active<;>simp only[ufb,Bool.false_eq_true,ite_false,ite_true,Finset.sum_const_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]

theorem SKZ (c:Tag) (flag active:Bool) (k l s a d o z i b yy P R H T v w MO ZJ j ALt W₀ AFP AS6:ℤ)
    (r:0≤ufb c flag active k l s a d o z i b yy P R H T v w MO ZJ) (ij:i≤j) (vv:v≤ALt) (ww:w≤W₀) (ff:MO≤AFP) (ef:ZJ≤AS6):
    0≤ufb c flag active k l s a d o z j b yy P R H T ALt W₀ AFP AS6:=by
  cases c<;>cases flag<;>cases active<;>simp only[ufb,Bool.false_eq_true,ite_false,ite_true] at*<;>omega

theorem SKc {F:Type} (c:Tag) (flag active:Bool) (set:Finset F) (k l s a d o z i b yy P R H T v w MO ZJ:F→ℤ):
    (∑ x∈set,ufp c flag active (k x) (l x) (s x) (a x) (d x) (o x) (z x) (i x) (b x) (yy x) (P x) (R x) (H x) (T x) (v x) (w x) (MO x) (ZJ x))=
    ufp c flag active (∑ x∈set,k x) (∑ x∈set,l x) (∑ x∈set,s x) (∑ x∈set,a x) (∑ x∈set,d x) (∑ x∈set,o x) (∑ x∈set,z x)
     (∑ x∈set,i x) (∑ x∈set,b x) (∑ x∈set,yy x) (∑ x∈set,P x) (∑ x∈set,R x) (∑ x∈set,H x) (∑ x∈set,T x)
     (∑ x∈set,v x) (∑ x∈set,w x) (∑ x∈set,MO x) (∑ x∈set,ZJ x):=by
  cases c<;>cases flag<;>cases active<;>simp only[ufp,Bool.false_eq_true,ite_false,ite_true,Finset.sum_const_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]

theorem SKb (c:Tag) (flag active:Bool) (k l s a d o z i b yy P R H T v w MO ZJ j ALt W₀ AFP AS6:ℤ)
    (r:0≤ufp c flag active k l s a d o z i b yy P R H T v w MO ZJ) (ij:i≤j) (vv:v≤ALt) (ww:w≤W₀) (ff:MO≤AFP) (ef:ZJ≤AS6):
    0≤ufp c flag active k l s a d o z j b yy P R H T ALt W₀ AFP AS6:=by
  cases c<;>cases flag<;>cases active<;>simp only[ufp,Bool.false_eq_true,ite_false,ite_true] at*<;>omega

theorem SKg {F:Type} (c:Tag) (flag active:Bool) (set:Finset F) (k l s a d o z i b yy P R H T v w MO ZJ:F→ℤ):
    (∑ x∈set,ufh c flag active (k x) (l x) (s x) (a x) (d x) (o x) (z x) (i x) (b x) (yy x) (P x) (R x) (H x) (T x) (v x) (w x) (MO x) (ZJ x))=
    ufh c flag active (∑ x∈set,k x) (∑ x∈set,l x) (∑ x∈set,s x) (∑ x∈set,a x) (∑ x∈set,d x) (∑ x∈set,o x) (∑ x∈set,z x)
     (∑ x∈set,i x) (∑ x∈set,b x) (∑ x∈set,yy x) (∑ x∈set,P x) (∑ x∈set,R x) (∑ x∈set,H x) (∑ x∈set,T x)
     (∑ x∈set,v x) (∑ x∈set,w x) (∑ x∈set,MO x) (∑ x∈set,ZJ x):=by
  cases c<;>cases flag<;>cases active<;>simp only[ufh,Bool.false_eq_true,ite_false,ite_true,Finset.sum_const_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]

theorem SKf (c:Tag) (flag active:Bool) (k l s a d o z i b yy P R H T v w MO ZJ j ALt W₀ AFP AS6:ℤ)
    (r:0≤ufh c flag active k l s a d o z i b yy P R H T v w MO ZJ) (ij:i≤j) (vv:v≤ALt) (ww:w≤W₀) (ff:MO≤AFP) (ef:ZJ≤AS6):
    0≤ufh c flag active k l s a d o z j b yy P R H T ALt W₀ AFP AS6:=by
  cases c<;>cases flag<;>cases active<;>simp only[ufh,Bool.false_eq_true,ite_false,ite_true] at*<;>omega

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
attribute [local irreducible] LY

private theorem Uo (p:K[X]) (pn:p≠0):KT p≠0:=
  fun z=>pn ((IsFractionRing.injective K[X] E) (by simpa [KT] using z))
private noncomputable def LC (u:G):Finset L:=
  (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset
private theorem PL (u:E) (un:u≠0) (s:Finset L) (h:LC (ext u)⊆s):
    (∑ x∈s,ord x (ext u))=Mb u:=by
  rw[ujp _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)]
  exact uec jK u un

private noncomputable def Nn (D:Mt):Finset L:=
 (ujU D).map
  ⟨fun i=>(algebraMap K L) (BinaryIRSProfile.domain i),fun _ _ h=>
   BinaryIRSProfile.domain.injective ((algebraMap K L).injective h)⟩
private noncomputable def AT2 (D:Mt) (x:L):ℤ:=
 if x∈Nn D then 1 else 0
private theorem Pn (D:Mt) (S:Finset L):
  (∑ x∈S,AT2 D x)≤(ucu.sK D:ℤ):=by
 unfold AT2
 rw[← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
 have sub:S.filter (·∈Nn D)⊆Nn D:=
  fun _ h=>(Finset.mem_filter.mp h).2
 have le:=Finset.card_le_card sub
 have eq:(Nn D).card=ucu.sK D:=by
  rw[Nn,Finset.card_map,urY];unfold ucu.sK;congr 1
 rw[eq] at le
 exact_mod_cast le
private theorem Wd (D:Mt) (s:Finset L) (inc:((D.gj 2).map jK).roots.toFinset ⊆ s):
    (∑ x∈s,AT2 D x)=(ucu.sK D:ℤ):=by
 have su:Nn D⊆s:=by
  intro x hx
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
  have hi0:=(Finset.mem_filter.mp hi).2.2
  apply inc
  rw[Multiset.mem_toFinset,Polynomial.mem_roots (Polynomial.map_ne_zero D.ucc),Polynomial.IsRoot.def]
  change ((D.gj 2).map jK).eval (jK (BinaryIRSProfile.domain i))=0
  rw[Polynomial.eval_map_apply,hi0,map_zero]
 have eq:s.filter (·∈Nn D)=Nn D:=by
  ext x
  rw[Finset.mem_filter]
  exact ⟨And.right,fun h=>⟨su h,h⟩⟩
 unfold AT2
 rw[← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,eq,Nn,Finset.card_map,urY]
 unfold ucu.sK
 rfl
private theorem WC {D:Mt} {x:L} {e:ℤ} (he:ord x (ext (KT LY))=e):
    AT2 D x=0∨(AT2 D x=1∧e=1∧oM D x=0∧udQ D x=0∧0<ord x (ext (KT (D.gj 2)))):=by
 by_cases hx:x∈Nn D
 · right
   refine ⟨if_pos hx,?_⟩
   obtain ⟨i,hi,hix⟩:=Finset.mem_map.mp hx
   obtain ⟨hi2,hie⟩:=(Finset.mem_filter.mp hi).2
   have jx:x=jK (BinaryIRSProfile.domain i):=hix.symm
   refine ⟨he.symm.trans (ulo x ⟨i,jx⟩),?_,?_,?_⟩
   · rw[u3I jx,hi2];decide
   · rw[upg D i x jx,hi2];decide
   · rw[jx,ucj,←eq_rootMultiplicity_map (jK).injective]
     have a:=(rootMultiplicity_pos D.ucc).mpr hie
     omega
 · exact .inl (if_neg hx)
private theorem Nr {D:Mt} {x:L} (Kw:∀ i,D.k i≤3)
  (n:ord x (ext (KT LY))=1)
  (lo:oM D x=0) (hi:udQ D x=0)
  (a:0<ord x (ext (KT (D.gj 2)))):1≤AT2 D x:=by
 have node:∃ j:BinaryIRSProfile.Index,x=jK (BinaryIRSProfile.domain j):=by
  by_contra h
  rw[usX x h] at n
  exact zero_ne_one n
 obtain ⟨j,jx⟩:=node
 rw[u3I jx] at lo
 rw[upg D j x jx] at hi
 have two:D.k j=2:=by
  have ca:=Kw j
  split_ifs at lo hi<;>omega
 have root:(D.gj 2).eval (BinaryIRSProfile.domain j)=0:=by
  rw[jx,ucj,←eq_rootMultiplicity_map (jK).injective] at a
  exact (rootMultiplicity_pos D.ucc).mp (by omega)
 have mem:x∈Nn D:=Finset.mem_map.mpr
  ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,two,root⟩,jx.symm⟩
 simp only[AT2,if_pos mem,le_refl]

section
variable {o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w:ℤ}
def ufS (c:Tag) (k l s a d o z i b yy P R H T v w:ℤ):ℤ:=match c with
 | .Aap=>k-l+2*a+2*d-4*z+7*i+w
 | .eb=>2*k-s+a-d+o+6*i+2*v
 | .four=>3*k-2*s+a+d+z+8*i+v
 | .eight=>10*k-6*l+3*a+4*d-6*o-11*z+49*i-21*b+2*R+9*H
 | .ha=>12*k-17*s+6*a-d+7*o-11*z+49*i-2*b+22*yy-R+2*H+2*T+11*v+2*w
 | .hb=>2*k-l-s+a-2*z+8*i-2*b+2*yy+v
 | .qa=>2*k+d+z+7*i-2*b+2*T
 | .nq=>12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w
 | .nr=>83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v
 | _=>ABY c k l s a d o z i b yy P R H T v w

theorem IAr {c:Tag} (r:Cell c o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w)
    (p:AHb c k l s a d o i b yy P R H T v):
    0≤ufS c k l s a d o (a%2) i b yy P R H T v w:=by
  cases c with
  | Aap=>exact O4A r p
  | eb=>exact Imm r p
  | four=>exact EYi r p
  | eight=>exact EsF r p
  | ha=>exact LYV r p
  | hb=>exact Imn r p
  | qa=>exact Haw r p
  | nq=>exact CqM r p
  | nr=>exact EYj r p
  | _=>exact charge r p

end
inductive FIq where
 | c75gN
 | c75gS
 | c75f1
 | c75gW
 | c75f8
 | c75gA
 | c75gB
 | c75gC
 | c75gE
 | c75gG
 | c75gJ
 | c75gO
 | c75gP
 | c75gQ
 | fourth0_0
 | FD6
 | fourth2_0
 | FD7
 | eighth520_0
 | EGy
 | EV2
 | DzY
 | eighth520_1
 | EVj
 | eighth521_0
 | FD9
 | eighth522_0
 | price78Eight
 | FEA
 | root410_0
 | FEL
 | EWI
 | DPN
 | EWJ
 | EWK
 | Ep1
 | EWL
 | Ep2
 | Ep3
 | Ep4
 | rootHa76
 | FF1
 | EOS
 | FF2
 | Etf
 | D2m
 | root411_0
 | FJ0
 | FEB
 | FKC
 | FKD
 | FEM
 | even1_0
 | product0_0
 | product3_0
 | logarithm0_0
 | nq2_low_s2_0
 | nq2_low_g4_0
 | nq2_tpl_s2_0
 | nq2_tpl_g4_0
 | nq3_s2_1
 | FED
 | nq3_g4_1
 | FKr
 | FEC
 | nq4_1
 | FEE
 | nq4_2
 | nq5_s2_1
 | nq5_s2_3
 | nq5_s4_1
 | FEF
 | nq5_s4_2
 | extra76F
 | nq5_g8_1
 | nq5_g8_2
 | nq6_s1_0
 | FKs
 | FD8
 | FEG
 | nq6_g2_1
 | nr3_1
 | nr6_s1_0
 | FDT
 | FDS
 | FDR
 | FKt
 | FDq
 | FKv
 | FKu
 | FEK
 | EI8
 | EGj
 | FEI
 | nr6_s2_0
 | FEJ
 | nr6_g4_0
 | FEH

def utO (t:ARr):Prop:=match t with
 | .two=>False
 | _=>True
def uzm (t:ARr):Prop:=match t with
 | .two | .four=>False
 | _=>True

inductive Ae4:FIq→Tag→Bool→Bool→Bool→Bool→Bool→Bool→Bool→Bool→ARr→Prop where
 | c75gN {flag active:Bool}:Ae4 .c75gN .nr flag active true true true true true false .eight
 | c75gS {flag active deeper top:Bool}:Ae4 .c75gS .nr flag active true true false true deeper top .two
 | c75f1 {active flat pure ABP even deeper top:Bool} {PI:ARr}:Ae4 .c75f1 .four true active flat pure ABP even deeper top PI
 | c75gW {active flat pure ABP even deeper top:Bool} {PI:ARr}:Ae4 .c75gW .pa false active flat pure ABP even deeper top PI
 | c75f8 {flag active:Bool} {PI:ARr} (lv:utO PI):Ae4 .c75f8 .nq flag active true true true true true false PI
 | c75gA {flag active:Bool} {PI:ARr} (lv:utO PI):Ae4 .c75gA .nq flag active true true true true true true PI
 | c75gB {flag active:Bool}:Ae4 .c75gB .nq flag active true true true true true true .two
 | c75gC {flag active top:Bool} {PI:ARr} (lv:utO PI):Ae4 .c75gC .nq flag active true true true true false top PI
 | c75gE {flag active deeper top:Bool} {PI:ARr}:Ae4 .c75gE .nq flag active true true false false deeper top PI
 | c75gG {flag active deeper top:Bool}:Ae4 .c75gG .nq flag active true true false true deeper top .two
 | c75gJ {flag active ABP deeper top:Bool} {PI:ARr}:Ae4 .c75gJ .nq flag active true false ABP false deeper top PI
 | FF1 {flag active top:Bool} {PI:ARr}:Ae4 .FF1 .nr flag active true true true true false top PI
 | EOS {flag active flat pure ABP even deeper top:Bool} {PI:ARr}:Ae4 .EOS .pb flag active flat pure ABP even deeper top PI
 | FF2 {flag active flat pure ABP even deeper top:Bool} {PI:ARr}:Ae4 .FF2 .pb flag active flat pure ABP even deeper top PI
 | Etf {flag active top:Bool} {PI:ARr}:Ae4 .Etf .nr flag active true true true true false top PI
 | c75gO {flag active:Bool}:Ae4 .c75gO .nr flag active true true true true true false .full
 | c75gP {flag active:Bool} {PI:ARr}:Ae4 .c75gP .nr flag active true true true true true true PI
 | c75gQ {flag active deeper top:Bool} {PI:ARr} (lv:utO PI):Ae4 .c75gQ .nr flag active true true false true deeper top PI
 | fourth0_0 {active flat pure ABP even deeper top:Bool} {PI:ARr}:Ae4 .fourth0_0 .four true active flat pure ABP even deeper top PI
 | FD6 {active flat pure ABP even deeper top:Bool} {PI:ARr}:Ae4 .FD6 .four true active flat pure ABP even deeper top PI
 | fourth2_0 {active flat pure ABP even deeper top:Bool} {PI:ARr}:Ae4 .fourth2_0 .four false active flat pure ABP even deeper top PI
 | FD7 {active flat pure ABP even deeper top:Bool} {PI:ARr}:Ae4 .FD7 .four false active flat pure ABP even deeper top PI
 | eighth520_0 {flag flat pure ABP even deeper top:Bool} {PI:ARr}:Ae4 .eighth520_0 .eight flag false flat pure ABP even deeper top PI
 | EGy {flag flat pure ABP even deeper top:Bool} {PI:ARr}:Ae4 .EGy .eight flag false flat pure ABP even deeper top PI
 | EV2 {flag flat pure ABP even deeper top:Bool} {PI:ARr}:Ae4 .EV2 .eight flag false flat pure ABP even deeper top PI
 | DzY {flag flat pure ABP even deeper top:Bool} {PI:ARr}:Ae4 .DzY .eight flag false flat pure ABP even deeper top PI
 | eighth520_1 {flag flat pure ABP even deeper top:Bool} {PI:ARr}:Ae4 .eighth520_1 .eight flag false flat pure ABP even deeper top PI
 | EVj {flag flat pure ABP even deeper top:Bool} {PI:ARr}:Ae4 .EVj .eight flag false flat pure ABP even deeper top PI
 | eighth521_0 {flat pure ABP even deeper top:Bool} {PI:ARr}:Ae4 .eighth521_0 .eight false true flat pure ABP even deeper top PI
 | FD9 {flat pure ABP even deeper top:Bool} {PI:ARr}:Ae4 .FD9 .eight false true flat pure ABP even deeper top PI
 | eighth522_0 {flat pure ABP even deeper top:Bool} {PI:ARr}:Ae4 .eighth522_0 .eight true true flat pure ABP even deeper top PI
 | price78Eight {flat pure ABP even deeper top:Bool} {PI:ARr}:Ae4 .price78Eight .eight true true flat pure ABP even deeper top PI
 | FEA {flat pure ABP even deeper top:Bool} {PI:ARr}:Ae4 .FEA .eight true true flat pure ABP even deeper top PI
 | root410_0 {active flat pure ABP even deeper top:Bool} {PI:ARr}:Ae4 .root410_0 .ha true active flat pure ABP even deeper top PI
 | FEL {active flat pure ABP even deeper top:Bool} {PI:ARr}:Ae4 .FEL .ha true active flat pure ABP even deeper top PI
 | EWI {flag active flat pure ABP even deeper top:Bool} {PI:ARr}:Ae4 .EWI .lg flag active flat pure ABP even deeper top PI
 | DPN {flag active:Bool} {PI:ARr} (lv:utO PI):Ae4 .DPN .nq flag active true true true true true false PI
 | EWJ {flag active:Bool}:Ae4 .EWJ .nq flag active true true true true true false .two
 | extra76gA {flag active:Bool} {PI:ARr} (lv:utO PI):Ae4 .DPN .nq flag active true true true true true true PI
 | EWK {flag active top:Bool} {PI:ARr} (lv:utO PI):Ae4 .EWK .nq flag active true true true true false top PI
 | Ep1 {flag active top:Bool}:Ae4 .Ep1 .nq flag active true true true true false top .two
 | EWL {flag active:Bool}:Ae4 .EWL .nr flag active true true true true true false .eight
 | Ep2 {flag active deeper top:Bool} {PI:ARr}:Ae4 .Ep2 .nr flag active true true false false deeper top PI
 | Ep3 {flag active ABP even deeper top:Bool} {PI:ARr}:Ae4 .Ep3 .nr flag active true false ABP even deeper top PI
 | Ep4 {flag active flat pure ABP even deeper top:Bool} {PI:ARr}:Ae4 .Ep4 .pb flag active flat pure ABP even deeper top PI
 | rootHa76 {active flat pure ABP even deeper top:Bool} {PI:ARr}:Ae4 .rootHa76 .ha true active flat pure ABP even deeper top PI
 | root411_0 {active flat pure ABP even deeper top:Bool} {PI:ARr}:Ae4 .root411_0 .ha false active flat pure ABP even deeper top PI
 | FJ0 {flag active flat pure ABP even deeper top:Bool} {PI:ARr}:Ae4 .FJ0 .ea flag active flat pure ABP even deeper top PI
 | FEB {flag active flat pure ABP even deeper top:Bool} {PI:ARr}:Ae4 .FEB .ea flag active flat pure ABP even deeper top PI
 | FKC {active flat pure ABP even deeper top:Bool} {PI:ARr}:Ae4 .FKC .ha false active flat pure ABP even deeper top PI
 | FKD {flag active flat pure ABP even deeper top:Bool} {PI:ARr}:Ae4 .FKD .hb flag active flat pure ABP even deeper top PI
 | FEM {active flat pure ABP even deeper top:Bool} {PI:ARr}:Ae4 .FEM .ha false active flat pure ABP even deeper top PI
 | even1_0 {flag active flat pure ABP even deeper top:Bool} {PI:ARr}:Ae4 .even1_0 .eb flag active flat pure ABP even deeper top PI
 | product0_0 {active flat pure ABP even deeper top:Bool} {PI:ARr}:Ae4 .product0_0 .pa false active flat pure ABP even deeper top PI
 | product3_0 {flag active flat pure ABP even deeper top:Bool} {PI:ARr}:Ae4 .product3_0 .pb flag active flat pure ABP even deeper top PI
 | logarithm0_0 {flag active flat pure ABP even deeper top:Bool} {PI:ARr}:Ae4 .logarithm0_0 .lg flag active flat pure ABP even deeper top PI
 | nq2_low_s2_0 {flag active:Bool}:Ae4 .nq2_low_s2_0 .nq flag active true true true true true false .two
 | nq2_low_g4_0 {flag active:Bool} {PI:ARr} (lv:utO PI):Ae4 .nq2_low_g4_0 .nq flag active true true true true true false PI
 | nq2_tpl_s2_0 {flag active:Bool}:Ae4 .nq2_tpl_s2_0 .nq flag active true true true true true true .two
 | nq2_tpl_g4_0 {flag active:Bool} {PI:ARr} (lv:utO PI):Ae4 .nq2_tpl_g4_0 .nq flag active true true true true true true PI
 | nq3_s2_1 {flag active top:Bool}:Ae4 .nq3_s2_1 .nq flag active true true true true false top .two
 | FED {flag active top:Bool}:Ae4 .FED .nq flag active true true true true false top .two
 | nq3_g4_1 {flag active top:Bool} {PI:ARr} (lv:utO PI):Ae4 .nq3_g4_1 .nq flag active true true true true false top PI
 | FKr {flag active top:Bool} {PI:ARr} (lv:utO PI):Ae4 .FKr .nq flag active true true true true false top PI
 | FEC {flag active top:Bool} {PI:ARr} (lv:utO PI):Ae4 .FEC .nq flag active true true true true false top PI
 | nq4_1 {flag active deeper top:Bool} {PI:ARr}:Ae4 .nq4_1 .nq flag active true true false false deeper top PI
 | FEE {flag active deeper top:Bool} {PI:ARr}:Ae4 .FEE .nq flag active true true false false deeper top PI
 | nq4_2 {flag active deeper top:Bool} {PI:ARr}:Ae4 .nq4_2 .nq flag active true true false false deeper top PI
 | nq5_s2_1 {flag active deeper top:Bool}:Ae4 .nq5_s2_1 .nq flag active true true false true deeper top .two
 | nq5_s2_3 {flag active deeper top:Bool}:Ae4 .nq5_s2_3 .nq flag active true true false true deeper top .two
 | nq5_s4_1 {flag active deeper top:Bool}:Ae4 .nq5_s4_1 .nq flag active true true false true deeper top .four
 | FEF {flag active deeper top:Bool}:Ae4 .FEF .nq flag active true true false true deeper top .four
 | HeE {flag active deeper top:Bool}:Ae4 .D2m .nq flag active true true false true deeper top .four
 | nq5_s4_2 {flag active deeper top:Bool}:Ae4 .nq5_s4_2 .nq flag active true true false true deeper top .four
 | extra76F {flag active deeper top:Bool} {PI:ARr} (lv:uzm PI):Ae4 .extra76F .nq flag active true true false true deeper top PI
 | nq5_g8_1 {flag active deeper top:Bool} {PI:ARr} (lv:uzm PI):Ae4 .nq5_g8_1 .nq flag active true true false true deeper top PI
 | D2m {flag active deeper top:Bool} {PI:ARr} (lv:uzm PI):Ae4 .D2m .nq flag active true true false true deeper top PI
 | nq5_g8_2 {flag active deeper top:Bool} {PI:ARr} (lv:uzm PI):Ae4 .nq5_g8_2 .nq flag active true true false true deeper top PI
 | FKs {flag active pure ABP even deeper top:Bool} {PI:ARr}:Ae4 .FKs .nq flag active false pure ABP even deeper top PI
 | FD8 {flag active pure ABP even deeper top:Bool} {PI:ARr}:Ae4 .FD8 .nq flag active false pure ABP even deeper top PI
 | nq6_s1_0 {flag active ABP deeper top:Bool} {PI:ARr}:Ae4 .nq6_s1_0 .nq flag active true false ABP false deeper top PI
 | FEG {flag active ABP deeper top:Bool} {PI:ARr}:Ae4 .FEG .nq flag active true false ABP false deeper top PI
 | nq6_g2_1 {flag active ABP deeper top:Bool} {PI:ARr}:Ae4 .nq6_g2_1 .nq flag active true false ABP true deeper top PI
 | nr3_1 {flag active:Bool}:Ae4 .nr3_1 .nr flag active true true true true true false .eight
 | EI8 {flag active:Bool} {PI:ARr}:Ae4 .EI8 .nr flag active true true true true true false PI
 | EGj {flag active:Bool} {PI:ARr}:Ae4 .EGj .nr flag active true true true true true false PI
 | FKv {flag active pure ABP even deeper top:Bool} {PI:ARr}:Ae4 .FKv .nr flag active false pure ABP even deeper top PI
 | FKu {flag active ABP even deeper top:Bool} {PI:ARr}:Ae4 .FKu .nr flag active true false ABP even deeper top PI
 | FEK {flag active ABP even deeper top:Bool} {PI:ARr}:Ae4 .FEK .nr flag active true false ABP even deeper top PI
 | FKt {flag active:Bool} {PI:ARr}:Ae4 .FKt .nr flag active true true true true true true PI
 | FDq {flag active:Bool} {PI:ARr}:Ae4 .FDq .nr flag active true true true true true true PI
 | FDR {flag active:Bool} {PI:ARr}:Ae4 .FDR .nr flag active true true true true true true PI
 | FDS {flag active:Bool} {PI:ARr}:Ae4 .FDS .nr flag active true true true true true true PI
 | FDT {flag active:Bool} {PI:ARr}:Ae4 .FDT .nr flag active true true true true true true PI
 | nr6_s1_0 {flag active deeper top:Bool} {PI:ARr}:Ae4 .nr6_s1_0 .nr flag active true true false false deeper top PI
 | FEI {flag active deeper top:Bool} {PI:ARr}:Ae4 .FEI .nr flag active true true false false deeper top PI
 | nr6_s2_0 {flag active deeper top:Bool}:Ae4 .nr6_s2_0 .nr flag active true true false true deeper top .two
 | FEJ {flag active deeper top:Bool}:Ae4 .FEJ .nr flag active true true false true deeper top .two
 | nr6_g4_0 {flag active deeper top:Bool} {PI:ARr} (lv:utO PI):Ae4 .nr6_g4_0 .nr flag active true true false true deeper top PI
 | FEH {flag active deeper top:Bool} {PI:ARr} (lv:utO PI):Ae4 .FEH .nr flag active true true false true deeper top PI

def ufq (c:FIq) (k l s a d o z i b yy P R H T v w MO SL ZJ sec:ℤ):ℤ:=match c with
 | .c75gN=>2*k+(-1)*l+(-5)*s+1*a+9*d+(-1)*z+13*i+(-1)*b+6*yy+3*P+(-2)*R+1*H+3*v+5*sec
 | .c75gS=>1*k+(-2)*s+1*a+2*d+(-1)*z+4*i+2*yy+1*v+2*sec
 | .c75f1=>6*k+(-2)*l+20*i+(-2)*R+2*v+8*MO+1*a+(-3)*z+2*H
 | .c75gW=>2*k+(-1)*s+1*a+(-1)*z+7*i+1*v
 | .c75f8=>5*k+(-1)*l+(-6)*s+1*a+4*d+(-1)*o+(-1)*z+18*i+2*P
 | .c75gA=>38*k+(-75)*s+19*a+38*d+(-19)*z+152*i+(-21)*b+38*P+1*R
 | .c75gB=>(-21)*s+9*a+28*d+(-9)*z+23*i+(-1)*b+24*P+1*R+19*sec
 | .c75gC=>4*k+(-1)*l+(-5)*s+1*a+2*d+(-1)*z+14*i+2*P+(-1)*R+1*w
 | .c75gE=>1*k+(-2)*s+1*a+1*d+(-1)*z+4*i+1*P
 | .c75gG=>5*k+(-1)*l+(-4)*s+1*a+2*d+1*o+(-1)*z+19*i+4*P+(-2)*R+2*H+3*T+2*w
 | .c75gJ=>(-1)*l+1*a+2*d+(-1)*z+5*i+2*P+2*sec
 | .FF1=>0+(123)*k+(-18)*l+(-139)*s+(31)*a+(59)*d+(-31)*z+(500)*i+(-109)*b+(14)*yy+(45)*P+(-4)*R+(22)*T+(7)*v+(11)*SL+(9)*ZJ
 | .EOS=>4*(k+4*H)+o-2*R+12*i+2*v-l+2*MO
 | .FF2=>0+(5)*k+(1)*a+(1)*o+(18)*i+(-2)*b+(2)*yy+(-1)*T+(4)*v
 | .Etf=>8*P+3*SL-2*R+6*T+12*a-34*b+24*d+132*i+30*k+4*o-44*s+12*v+24*yy-12*z
 | .c75gO=>52*k+(-70)*s+25*a+35*d+8*o+(-25)*z+206*i+(-25)*b+2*yy+49*P+32*T+1*v+16*SL
 | .c75gP=>35*k+(-67)*s+17*a+34*d+(-1)*o+(-17)*z+138*i+(-21)*b+32*P+1*R+1*H
 | .c75gQ=>2*k+(-2)*s+1*a+1*o+(-1)*z+11*i+2*P+2*T+1*SL
 | .fourth0_0=>0+1*k+(-1)*l+1*s+(-1)*d+(-2)*z+5*i+(-1)*b+(-1)*H+1*MO
 | .FD6=>2*a+3*o+10*k-6*l-12*d+48*i-3*H-18*z
 | .fourth2_0=>0+2*k+(-1)*s+1*a+1*d+(-1)*z+7*i+1*v
 | .FD7=>0+(4)*k+(-1)*l+(2)*a+(-2)*d+(1)*o+(-6)*z+(18)*i+(2)*H+(2)*v
 | .eighth520_0=>0+8*k+(-2)*l+(-6)*s+3*a+4*d+(-3)*o+(-4)*z+30*i+(-16)*b+2*R+4*H
 | .EGy=>3*a+11*(k+4*H)-14*s-9*o+22*d+R+36*i-8*b-7*ZJ-2*z
 | .EV2=>0+(9)*k+(-2)*l+(-8)*s+(2)*a+(-6)*z+(34)*i+(4)*H
 | .DzY=>2*(0+(9)*k+(-2)*l+(-8)*s+(2)*a+(-6)*z+(34)*i+(4)*H)+a+5*z+(-6)*ZJ
 | .eighth520_1=>0+8*k+(-10)*s+3*a+1*o+(-4)*z+29*i+(-15)*b+2*R+2*H
 | .EVj=>16*k-2*l-16*s+6*a+4*d-2*o-10*z+60*i-32*b+4*R+8*H
 | .eighth521_0=>0+1*k+(-1)*l+(-2)*d+2*o+(-1)*z+4*i+(-2)*b+4*yy+(-1)*R+2*w
 | .FD9=>0+(5)*k+(-4)*l+(1)*o+(-4)*z+(20)*i+(-8)*b+(7)*yy+(-2)*R+(3)*w
 | .eighth522_0=>0+2*k+(-1)*l+(-1)*s+(-4)*d+2*o+1*z+5*i+2*yy+(-1)*R+1*w+4*MO
 | .price78Eight=>2*a-3*o+4*d+4*(k+4*H)-2*l+R+9*i-5*b-14*ZJ+5*z
 | .FEA=>0+(19)*k+(-4)*l+(-17)*s+(5)*a+(-23)*z+(81)*i+(12)*H
 | .root410_0=>0+1*k+(-1)*l+1*a+2*d+(-1)*o+(-1)*z+5*i+(-1)*b+2*yy+1*v+1*MO
 | .FEL=>0+(6)*k+(-4)*l+(1)*a+(16)*d+(-10)*o+(7)*z+(26)*i+(-14)*b+(6)*H
 | .EWI=>1*k-1*l+5*i-1*b+1*v
 | .DPN=>3*k-1*l-2*s+1*d+1*o+12*i+3*P-2*R+2*H+2*T+2*w
 | .EWJ=>1*k-4*l+2*a+11*d-2*o-2*z+12*i+6*P-1*R+3*T+2*w+24*sec
 | .EWK=> -2*s+1*a+3*d-1*z+4*i+3*P+2*H+2*ZJ
 | .Ep1=>2*k-2*l+6*i-2*R+2*w+3*sec
 | .EWL=>1*k-2*s+1*a-1*d+1*o-1*z+4*i+1*P
 | .Ep2=> -1*l+2*a+6*d-2*z+9*i+5*yy+1*P-1*R+1*T+2*v+9*sec
 | .Ep3=>1*o+1*i
 | .Ep4=>1*k-1*d+2*o+4*i+1*yy-2*T+2*v
 | .rootHa76=>3*k-2*l+7*d-4*o+5*z+13*i-8*b+2*yy-R+2*H+v+2*w
 | .root411_0=>0+2*k+(-1)*l+(-1)*s+1*z+7*i+(-2)*b+(-1)*R+2*H+2*w
 | .FJ0=>a+3*(k+4*H)-s+10*i-3*H-z+3*v
 | .FEB=>0+(7)*k+(-1)*l+(2)*a+(-9)*d+(4)*o+(-7)*z+(28)*i+(7)*H+(7)*v
 | .FKC=>2*a+5*(k+4*H)-5*l+s-4*o+6*d+8*yy-R+21*i-6*b-15*H+z+4*v+2*w
 | .FKD=>a+3*o-2*d+4*(k+4*H)-l-4*s+6*yy+17*i-9*b-4*z+3*v
 | .FEM=>0+(5)*k+(-1)*l+(-6)*s+(4)*d+(5)*z+(23)*i+(-12)*b+(2)*yy+(-2)*R+(4)*H+(1)*v+(4)*w
 | .even1_0=>0+2*k+(-1)*s+1*a+6*i+2*v
 | .product0_0=>0+1*k+(-1)*s+1*a+(-2)*z+4*i
 | .product3_0=>0+1*k+(-1)*d+2*o+1*z+4*i+(-1)*b+1*yy+(-2)*T+2*v
 | .logarithm0_0=>0+1*k+(-1)*l+(-2)*d+1*o+(-1)*z+5*i+1*v
 | .nq2_low_s2_0=>0+(-1)*l+1*a+(-1)*d+1*o+(-1)*z+2*i+1*P+5*sec
 | .nq2_low_g4_0=>0+8*k+(-4)*l+(-6)*s+3*a+4*d+1*o+(-3)*z+36*i+(-4)*b+6*P+(-5)*R+2*H+2*T+5*w+1*SL
 | .nq2_tpl_s2_0=>0+2*a+2*d+(-2)*z+2*i+1*R+1*T+6*sec
 | .nq2_tpl_g4_0=>0+15*k+(-5)*l+(-21)*s+7*a+7*d+3*o+(-7)*z+53*i+13*P+(-8)*R+6*H+8*w
 | .nq3_s2_1=>0+(-1)*l+1*a+2*d+(-1)*z+2*i+2*P+3*sec
 | .FED=>0+(-2)*l+(1)*a+(7)*d+(-2)*o+(-1)*z+(8)*i+(3)*P+(10)*sec
 | .nq3_g4_1=>0+10*k+(-3)*l+(-11)*s+5*a+2*d+1*o+(-5)*z+34*i+(-10)*b+4*P+(-3)*R+1*H+4*w
 | .FKr=>2*(k+4*H)-l+o-2*R+2*T+8*i+2*P+2*w
 | .FEC=>0+(16)*k+(-5)*l+(-15)*s+(13)*a+(16)*d+(3)*o+(-13)*z+(72)*i+(-24)*b+(22)*P+(-7)*R+(1)*H+(10)*T+(8)*w+(1)*ZJ
 | .nq4_1=>0+(-1)*l+1*a+2*d+(-1)*z+3*i+2*P+3*sec
 | .FEE=>0+(-1)*l+(1)*a+(4)*d+(-1)*o+(-1)*z+(6)*i+(1)*P+(1)*ZJ+(5)*sec
 | .nq4_2=>0+1*k+(-1)*l+3*i+(-1)*R+1*w+2*sec
 | .nq5_s2_1=>0+19*k+(-3)*l+(-25)*s+8*a+13*d+1*o+(-8)*z+84*i+(-17)*b+15*P+(-3)*R+4*T+4*w+2*SL
 | .nq5_s2_3=>0+2*k+(-1)*l+(-2)*s+1*d+1*o+9*i+3*P+(-2)*R+2*H+1*T+2*w+1*ZJ
 | .nq5_s4_1=>0+2*k+(-1)*s+1*a+1*d+(-1)*z+9*i+(-2)*b+1*P+2*T+1*SL
 | .FEF=>0+(3)*k+(-4)*s+(2)*a+(2)*d+(1)*o+(-2)*z+(16)*i+(-4)*b+(3)*P+(2)*T+(1)*SL
 | .nq5_s4_2=>0+2*k+(-1)*l+(-1)*s+6*i+(-1)*R+1*H+1*w
 | .extra76F=>0+6*k+(-1)*l+(-3)*s+4*a+3*d+1*o+(-4)*z+24*i+5*P+6*T+3*SL
 | .nq5_g8_1=>0+2*k+(-1)*s+1*a+1*d+(-1)*z+7*i+1*P+2*T+1*SL
 | .D2m=>4*k-l-4*s+a+d-z+14*i-4*b+P+w
 | .nq5_g8_2=>0+2*k+(-1)*l+(-1)*s+6*i+(-1)*R+1*H+1*w
 | .FKs=>2*a+2*(k+4*H)+o+4*T+11*i-2*b-2*z+2*P+2*SL
 | .FD8=>0+(1)*k+(-2)*s+(1)*a+(1)*d+(-1)*z+(4)*i+(1)*P
 | .nq6_s1_0=>0+(-1)*l+1*a+2*d+(-1)*z+3*i+2*P+3*sec
 | .FEG=>0+(3)*k+(-2)*l+(-2)*s+(10)*d+(-2)*o+(20)*i+(-6)*b+(6)*P+(2)*T+(3)*sec
 | .nq6_g2_1=>0+2*k+(-1)*s+1*a+1*d+(-1)*z+7*i+1*P+2*T+1*SL
 | .nr3_1=>0+2*k+(-1)*l+(-3)*s+1*a+3*d+1*o+(-1)*z+8*i+4*yy+1*P+(-1)*R+2*H+2*v+2*ZJ+2*sec
 | .EI8=>66850*a+280487*(k+4*H)-41899*l-316889*s-26517*o+201682*d+80107*yy-13723*R+24780*T+1000000*i-138723*b-836734*H-66850*z+68798*P+36897*v
 | .EGj=>0+(1)*k+(-5)*s+(12)*d+(-1)*o+(6)*i+(4)*yy+(5)*P+(-1)*R+(2)*H+(2)*v
 | .FKv=>a+k+6*H-l+4*d+2*yy-R+T+10*i-5*b-z+2*P+v
 | .FKu=>a+4*(k+4*H)-l-2*s+d+2*T+14*i-12*H-z+P+SL
 | .FEK=>0+(6)*k+(-8)*s+(1)*a+(3)*o+(-1)*z+(21)*i
 | .FKt=>22*a+64*(k+4*H)-4*l-106*s-4*o+53*d+2*yy+242*i-38*b-145*H-22*z+43*P+v
 | .FDq=>0+(74)*k+(-5)*l+(-120)*s+(24)*a+(61)*d+(-5)*o+(-24)*z+(300)*i+(-62)*b+(2)*yy+(47)*P+(1)*v+(9)*ZJ
 | .FDR=>0+(1)*k+(-2)*s+(1)*a+(1)*d+(-1)*z+(4)*i+(1)*P
 | .FDS=>0+(11)*k+(-26)*s+(4)*a+(16)*d+(2)*o+(-4)*z+(46)*i+(-31)*b+(14)*yy+(13)*P+(-2)*R+(7)*v
 | .FDT=>0+(22)*k+(-44)*s+(5)*a+(25)*d+(2)*o+(-5)*z+(90)*i+(26)*yy+(15)*P+(-2)*R+(13)*v
 | .nr6_s1_0=>0+(-1)*s+1*a+(-1)*d+2*o+(-1)*z+1*i+2*yy+1*H+1*v+3*sec
 | .FEI=>0+(2)*k+(-2)*l+(1)*a+(8)*d+(-2)*o+(-1)*z+(17)*i+(-6)*b+(1)*yy+(3)*P+(8)*H+(2)*T+(8)*sec
 | .nr6_s2_0=>0+1*k+(-2)*s+1*a+1*o+(-1)*z+4*i+2*yy+1*v+1*sec
 | .FEJ=>0+(2)*k+(-1)*l+(-3)*s+(1)*a+(5)*d+(-1)*z+(8)*i+(4)*yy+(1)*P+(-1)*R+(2)*v+(3)*sec
 | .nr6_g4_0=>0+2*k+(-1)*s+1*a+(-1)*d+1*o+(-1)*z+8*i+1*P+2*T+1*SL
 | .FEH=>0+(5)*k+(-5)*s+(3)*a+(6)*d+(-3)*z+(28)*i+(-14)*b+(4)*P+(1)*R+(4)*T+(2)*SL
theorem SKq {F:Type} (c:FIq) (set:Finset F) (k l s a d o z i b yy P R H T v w MO SL ZJ sec:F→ℤ):
    (∑ x∈set,ufq c (k x) (l x) (s x) (a x) (d x) (o x) (z x) (i x) (b x) (yy x) (P x) (R x) (H x) (T x) (v x) (w x) (MO x) (SL x) (ZJ x) (sec x))=
    ufq c (∑ x∈set,k x) (∑ x∈set,l x) (∑ x∈set,s x) (∑ x∈set,a x) (∑ x∈set,d x) (∑ x∈set,o x) (∑ x∈set,z x)
     (∑ x∈set,i x) (∑ x∈set,b x) (∑ x∈set,yy x) (∑ x∈set,P x) (∑ x∈set,R x) (∑ x∈set,H x) (∑ x∈set,T x)
     (∑ x∈set,v x) (∑ x∈set,w x) (∑ x∈set,MO x) (∑ x∈set,SL x) (∑ x∈set,ZJ x) (∑ x∈set,sec x):=by
  cases c<;>simp only[ufq,Finset.sum_const_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]

theorem SKp (c:FIq) (k l s a d o z i b yy P R H T v w MO SL ZJ sec j ALt W₀ AFP AS6 Age AOG:ℤ)
    (r:0≤ufq c k l s a d o z i b yy P R H T v w MO SL ZJ sec) (ij:i≤j) (vv:v≤ALt) (ww:w≤W₀) (ff:MO≤AFP) (ef:SL≤AS6) (ex:ZJ=Age) (se:sec≤AOG):
    0≤ufq c k l s a d o z j b yy P R H T ALt W₀ AFP AS6 Age AOG:=by
  cases c<;>simp only[ufq] at* <;>omega

open ProximityPrize.SubmissionBinaryLower.uhf
set_option maxHeartbeats 4800000
set_option maxRecDepth 6500
private theorem K2 {c zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw} (KY:Cell c zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw):uev ze zi zb zH:=by
 have b:=KY.bs;have H:=KY.h0;have h:=KY.hc;have e:=KY.hh;have U:=KY.data.site
 clear * - b H h e U; unfold uev; omega
theorem M8j {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8:ℤ} {A8N:Bool}
 (KY:Cell .four zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw)
 (AAo:AHb .four zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (det:ulN .four true false (zk+4*zH) zo zl za zg KQ zR zT zv zw YM)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd False)
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (g66:0≤ufT .four true A8N zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM OR)
 (g68:0≤ufb .four true A8N zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM OR)
 :0≤(((((((((0+(1*zk))+((-1)*zl))+(1*zs))+((-1)*zd))+((-2)*(za%2)))+(5*zi))+((-1)*zb))+((-1)*zH))+(1*YM)):=by
 have st:=K2 KY
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have zer:=KY.ze rfl
 have yL:=pick.yL rfl
 have new:=pick.new
 obtain ⟨x,y,u,z,cx',cy',cu',cz',dt⟩:=det
 have hx:x=zX:=by omega
 have hy:y=zY:=by omega
 have hu:u=zU:=by omega
 have hz:z=NN:=by omega
 rw[hx,hy,hu,hz] at dt
 simp only [unC,ujk,if_true,Bool.false_eq_true,if_false] at dt
 simp only [Tag.extra] at new
 simp only [Tag.kM,AML.jJ] at yL
 obtain ⟨_,BgZ,pe⟩:=(AAo.2 rfl).2
 have pe0:=pe (by intro h;cases h)
 rcases yL with ⟨_,_,or4,ov,og,ox,oy⟩
 exact Rny (zF:=zF) (zH:=zH) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (NN:=NN) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (YM:=YM) (zg:=zg) (Ki:=Ki) (zh:=zh) (zi:=zi) (zk:=zk) (zl:=zl) (zm:=zm) (zo:=zo) (NQ:=NQ) (zs:=zs) (NC:=NC) (zy:=zy) (KQ:=KQ) (LO:=LO) st
  KY.data.leading
  KY.data.middle
  KY.data.factor
  KY.data.tX
  KY.data.Sk
  KY.data.AD6
  KY.data.oA
  KY.data.ADp
  (by have a:=KY.data.source;omega)
  (by have a:=KY.data.source;omega)
  KY.data.Px
  KY.data.Zd
  KY.data.ADu
  KY.data.polar
  KY.data.AEc
  KY.data.AJY
  KY.data.Uu
  (by have a:=KY.data.mX;omega)
  (by intro a;have e:=KY.data.AFy a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  KY.g0
  KY.node
  KY.s0
  KY.tp
  KY.ro
  KY.WW
  KY.yr
  KY.red
  cx
  cy
  cu
  cz
  cf
  cg
  ACr
  zer.1
  zer.2.1
  zer.2.2.1
  zer.2.2.2.2.1
  zer.2.2.2.2.2
  (AAo.2 rfl).1
  g66
  g68
  og
  or4
  (OB ox)
  (OB oy)
  dt.1
  dt.2.1
  dt.2.2.Kc
  dt.2.2.AFb
  dt.2.2.Kl
  dt.2.2.BGU
theorem O5e {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8:ℤ} {A8N:Bool}
 (KY:Cell .four zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw)
 (AAo:AHb .four zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (det:ulN .four true false (zk+4*zH) zo zl za zg KQ zR zT zv zw YM)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd False)
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (g66:0≤ufT .four true A8N zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM OR)
 (g68:0≤ufb .four true A8N zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM OR)
 :0≤(((((((0+(7*zk))+((-4)*zl))+(2*za))+((-6)*zd))+((-12)*(za%2)))+(33*zi))+((-1)*zb)):=by
 have st:=K2 KY
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have zer:=KY.ze rfl
 have yL:=pick.yL rfl
 have new:=pick.new
 obtain ⟨x,y,u,z,cx',cy',cu',cz',dt⟩:=det
 have hx:x=zX:=by omega
 have hy:y=zY:=by omega
 have hu:u=zU:=by omega
 have hz:z=NN:=by omega
 rw[hx,hy,hu,hz] at dt
 simp only [unC,ujk,if_true,Bool.false_eq_true,if_false] at dt
 simp only [Tag.extra] at new
 simp only [Tag.kM,AML.jJ] at yL
 obtain ⟨_,BgZ,pe⟩:=(AAo.2 rfl).2
 have pe0:=pe (by intro h;cases h)
 rcases yL with ⟨_,_,or4,ov,og,ox,oy⟩
 have oji:0≤zo+zi:=by have a:=KY.data.leading;have m:=KY.data.middle;have y:=KY.data.source;have g:=KY.data.factor;have e:=KY.bs;clear * - a m y g e;omega
 have dji:0≤zd+zi:=by have e:=KY.data.Zd;have z:=KY.data.ABq;have bs:=KY.bs;clear * - bs e z oji;omega
 exact OpW (OR:=OR) (zF:=zF) (zH:=zH) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (NN:=NN) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (YM:=YM) (zg:=zg) (Ki:=Ki) (zh:=zh) (zi:=zi) (zk:=zk) (zl:=zl) (zm:=zm) (zo:=zo) (NQ:=NQ) (zs:=zs) (NC:=NC) (zy:=zy) (KQ:=KQ) (LO:=LO) st
  KY.par
  dji
  KY.data.ALS
  (by have p:=KY.data.ABq;clear * - p;omega)
  KY.data.AJY
  cf
  KY.ke
  KY.yr
  KY.data.ADu
  KY.data.Uu
  KY.node
  cg
  KY.tp
  cu
  KY.data.leading
  KY.data.factor
  KY.data.mX
  KY.Ov
  KY.data.leading
  KY.data.middle
  KY.data.factor
  KY.data.tX
  KY.data.Sk
  KY.data.AD6
  KY.data.oA
  KY.data.ADp
  (by have a:=KY.data.source;omega)
  (by have a:=KY.data.source;omega)
  KY.data.Px
  KY.data.Zd
  KY.data.ADu
  KY.data.polar
  KY.data.AEc
  KY.data.AJY
  KY.data.Uu
  (by have a:=KY.data.mX;omega)
  (by intro a;have e:=KY.data.AFy a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  KY.g0
  KY.node
  KY.s0
  KY.tp
  KY.ro
  KY.WW
  KY.yr
  KY.red
  cx
  cy
  cu
  cz
  cf
  cg
  ACr
  zer.1
  zer.2.1
  zer.2.2.1
  zer.2.2.2.2.1
  zer.2.2.2.2.2
  (AAo.2 rfl).1
  g66
  g68
  og
  or4
  (OB ox)
  (OB oy)
  dt.1
  dt.2.1
  dt.2.2.Kc
  dt.2.2.AFb
  dt.2.2.Kl
  dt.2.2.BGU
theorem SmA {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8:ℤ} {A8N K7:Bool}
 (KY:Cell .four zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw)
 (AAo:AHb .four zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (det:ulN .four false false (zk+4*zH) zo zl za zg KQ zR zT zv zw YM)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd False)
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (g65:0≤ufP .four false zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM)
 (g66:0≤ufT .four false A8N zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM OR)
 (g68:0≤ufb .four false A8N zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM OR)
 (g69:0≤ufH .four false K7 zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW)
 :0≤(((((((0+(2*zk))+((-1)*zs))+(1*za))+(1*zd))+((-1)*(za%2)))+(7*zi))+(1*zv)):=by
 have st:=K2 KY
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have zer:=KY.ze rfl
 have yL:=pick.yL rfl
 have new:=pick.new
 obtain ⟨x,y,u,z,cx',cy',cu',cz',dt⟩:=det
 have hx:x=zX:=by omega
 have hy:y=zY:=by omega
 have hu:u=zU:=by omega
 have hz:z=NN:=by omega
 rw[hx,hy,hu,hz] at dt
 simp only [unC,ujk,if_true,Bool.false_eq_true,if_false] at dt
 simp only [Tag.extra] at new
 simp only [Tag.kM,AML.jJ] at yL
 obtain ⟨_,BgZ,pe⟩:=(AAo.2 rfl).2
 have pe0:=pe (by intro h;cases h)
 rcases yL with ⟨_,_,or4,ov,og,ox,oy⟩
 exact Rnz (zF:=zF) (zH:=zH) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (NN:=NN) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (Ki:=Ki) (zh:=zh) (zi:=zi) (zk:=zk) (zl:=zl) (zm:=zm) (zo:=zo) (zs:=zs) (NC:=NC) (zv:=zv) (zy:=zy) (KQ:=KQ) (LO:=LO) st
  (fun h=>KY.data.ALS h.1 h.2)
  KY.data.leading
  KY.data.middle
  KY.data.factor
  KY.data.tX
  KY.data.AD6
  KY.data.oA
  KY.data.ADp
  (by have a:=KY.data.source;omega)
  KY.data.Px
  KY.data.Zd
  KY.data.ADu
  KY.data.polar
  KY.data.AJY
  KY.g0
  KY.tp
  KY.WW
  cx
  cu
  cz
  cf
  cg
  (by intro h;exact small h.1 h.2.1 h.2.2.1 (zh/4) (OB h) (OB h))
  ACr
  zer.1
  zer.2.1
  zer.2.2.1
  zer.2.2.2.2.1
  zer.2.2.2.2.2
  (AAo.2 rfl).1
  g65
  g66
  g68
  g69
  or4
  (OB ox)
  ov
  dt.2.2.1
theorem O5f {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8:ℤ} {A8N K7:Bool}
 (KY:Cell .four zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw)
 (AAo:AHb .four zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (det:ulN .four false false (zk+4*zH) zo zl za zg KQ zR zT zv zw YM)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd False)
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (g65:0≤ufP .four false zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM)
 (g66:0≤ufT .four false A8N zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM OR)
 (g68:0≤ufb .four false A8N zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM OR)
 (g69:0≤ufH .four false K7 zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW)
 :0≤(((((((((0+(4*zk))+((-1)*zl))+(2*za))+((-2)*zd))+(1*zo))+((-6)*(za%2)))+(18*zi))+(2*zH))+(2*zv)):=by
 have st:=K2 KY
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have zer:=KY.ze rfl
 have yL:=pick.yL rfl
 have new:=pick.new
 obtain ⟨x,y,u,z,cx',cy',cu',cz',dt⟩:=det
 have hx:x=zX:=by omega
 have hy:y=zY:=by omega
 have hu:u=zU:=by omega
 have hz:z=NN:=by omega
 rw[hx,hy,hu,hz] at dt
 simp only [unC,ujk,if_true,Bool.false_eq_true,if_false] at dt
 simp only [Tag.extra] at new
 simp only [Tag.kM,AML.jJ] at yL
 obtain ⟨_,BgZ,pe⟩:=(AAo.2 rfl).2
 have pe0:=pe (by intro h;cases h)
 rcases yL with ⟨_,_,or4,ov,og,ox,oy⟩
 have oji:0≤zo+zi:=by have a:=KY.data.leading;have m:=KY.data.middle;have y:=KY.data.source;have g:=KY.data.factor;have e:=KY.bs;clear * - a m y g e;omega
 have dji:0≤zd+zi:=by have e:=KY.data.Zd;have z:=KY.data.ABq;have bs:=KY.bs;clear * - bs e z oji;omega
 exact OpX (NQ:=NQ) (OR:=OR) (zF:=zF) (zH:=zH) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (NN:=NN) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (Ki:=Ki) (zh:=zh) (zi:=zi) (zk:=zk) (zl:=zl) (zm:=zm) (zo:=zo) (zs:=zs) (NC:=NC) (zv:=zv) (zy:=zy) (KQ:=KQ) (LO:=LO) st
  dji
  KY.yr
  (by have p:=KY.data.source;clear * - p;omega)
  (by have p:=KY.data.ABq;clear * - p;omega)
  KY.red
  tr.1
  cy
  KY.g0
  zer.2.2.2.2.1
  KY.node
  cf
  cg
  zer.2.2.1
  KY.data.Zd
  (fun h=>KY.data.ALS h.1 h.2)
  KY.data.leading
  KY.data.middle
  KY.data.factor
  KY.data.tX
  KY.data.AD6
  KY.data.oA
  KY.data.ADp
  (by have a:=KY.data.source;omega)
  KY.data.Px
  KY.data.Zd
  KY.data.ADu
  KY.data.polar
  KY.data.AJY
  KY.g0
  KY.tp
  KY.WW
  cx
  cu
  cz
  cf
  cg
  (by intro h;exact small h.1 h.2.1 h.2.2.1 (zh/4) (OB h) (OB h))
  ACr
  zer.1
  zer.2.1
  zer.2.2.1
  zer.2.2.2.2.1
  zer.2.2.2.2.2
  (AAo.2 rfl).1
  g65
  g66
  g68
  g69
  or4
  (OB ox)
  ov
  dt.2.2.1
theorem M8i {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8:ℤ} {Lx LI LL K7 L6 M8:Bool} {PI:ARr}
 (KY:Cell .eight zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw)
 (AAo:AHb .eight zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (det:ulN .eight false false (zk+4*zH) zo zl za zg KQ zR zT zv zw YM)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd False)
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (Mc:0≤ABY .eight zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw)
 (MP:0≤ufS .eight zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw)
 (M9:0≤ufP .eight false zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM)
 (Ls:0≤ufK .eight false false zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM OR)
 (QL:0≤ufH .eight false K7 zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW)
 (P8:0≤ufL .eight false K7 L6 LL LI zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW OR O8)
 (P9:0≤ufY .eight false false K7 L6 LL LI true Lx M8 PI zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW OR O8)
 :0≤(((((((((((0+(8*zk))+((-2)*zl))+((-6)*zs))+(3*za))+(4*zd))+((-3)*zo))+((-4)*(za%2)))+(30*zi))+((-16)*zb))+(2*zR))+(4*zH)):=by
 have st:=K2 KY
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have zer:=KY.ze rfl
 have yL:=pick.yL rfl
 have new:=pick.new
 obtain ⟨x,y,u,z,cx',cy',cu',cz',dt⟩:=det
 have hx:x=zX:=by omega
 have hy:y=zY:=by omega
 have hu:u=zU:=by omega
 have hz:z=NN:=by omega
 rw[hx,hy,hu,hz] at dt
 simp only [unC,ujk,if_true,Bool.false_eq_true,if_false] at dt
 simp only [Tag.extra] at new
 simp only [Tag.kM,AML.jJ] at yL
 obtain ⟨_,BgZ,pe⟩:=(AAo.2 rfl).2
 have pe0:=pe (by intro h;cases h)
 rcases yL with ⟨_,_,_,or8,og,ox,oy⟩
 exact Rnt (zF:=zF) (zH:=zH) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (Ki:=Ki) (zh:=zh) (zi:=zi) (zk:=zk) (zl:=zl) (zm:=zm) (zo:=zo) (NQ:=NQ) (zs:=zs) (NC:=NC) (zy:=zy) (KQ:=KQ) (LO:=LO) st
  (fun h=>KY.data.ALS h.1 h.2)
  KY.data.leading
  KY.data.middle
  KY.data.factor
  KY.data.tX
  KY.data.Sk
  KY.data.AD6
  KY.data.oA
  KY.data.ADp
  (by have a:=KY.data.source;omega)
  (by have a:=KY.data.source;omega)
  KY.data.Px
  KY.data.Zd
  KY.data.ADu
  KY.data.polar
  KY.data.AEc
  KY.data.AJY
  KY.data.Uu
  (by have a:=KY.data.mX;omega)
  (by intro a;have e:=KY.data.AFy a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  KY.g0
  KY.node
  KY.s0
  (fun h=>KY.Ov h.1 h.2)
  KY.tp
  KY.ro
  (fun h=>KY.one h.1 h.2.1 h.2.2)
  cx
  cy
  cu
  cf
  ACr
  zer.1
  zer.2.1
  zer.2.2.2.2.1
  zer.2.2.2.2.2
  (OB ox)
  dt.1
  Mc
  MP
  M9
  Ls
  QL
  P8
  P9
theorem IFP {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8:ℤ} {Lx LI LL K7 L6 M8:Bool} {PI:ARr}
 (KY:Cell .eight zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw)
 (AAo:AHb .eight zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (det:ulN .eight false false (zk+4*zH) zo zl za zg KQ zR zT zv zw YM)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd False)
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (Mc:0≤ABY .eight zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw)
 (g77:0≤ufQ .eight false K7 L6 zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW)
 (M9:0≤ufP .eight false zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM)
 (Ls:0≤ufK .eight false false zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM OR)
 (QL:0≤ufH .eight false K7 zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW)
 (P8:0≤ufL .eight false K7 L6 LL LI zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW OR O8)
 (P9:0≤ufY .eight false false K7 L6 LL LI true Lx M8 PI zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW OR O8)
 :0≤(((((((((0+(8*zk))+((-10)*zs))+(3*za))+(1*zo))+((-4)*(za%2)))+(29*zi))+((-15)*zb))+(2*zR))+(2*zH)):=by
 have st:=K2 KY
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have zer:=KY.ze rfl
 have yL:=pick.yL rfl
 have new:=pick.new
 obtain ⟨x,y,u,z,cx',cy',cu',cz',dt⟩:=det
 have hx:x=zX:=by omega
 have hy:y=zY:=by omega
 have hu:u=zU:=by omega
 have hz:z=NN:=by omega
 rw[hx,hy,hu,hz] at dt
 simp only [unC,ujk,if_true,Bool.false_eq_true,if_false] at dt
 simp only [Tag.extra] at new
 simp only [Tag.kM,AML.jJ] at yL
 obtain ⟨_,BgZ,pe⟩:=(AAo.2 rfl).2
 have pe0:=pe (by intro h;cases h)
 rcases yL with ⟨_,_,_,or8,og,ox,oy⟩
 exact Rnu (zF:=zF) (zH:=zH) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (NN:=NN) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (Ki:=Ki) (zh:=zh) (zi:=zi) (zk:=zk) (zl:=zl) (zm:=zm) (zo:=zo) (NQ:=NQ) (zs:=zs) (NC:=NC) (zy:=zy) (KQ:=KQ) (LO:=LO) st
  (fun h=>KY.data.ALS h.1 h.2)
  KY.data.leading
  KY.data.middle
  KY.data.factor
  KY.data.tX
  KY.data.Sk
  KY.data.AD6
  KY.data.oA
  KY.data.ADp
  (by have a:=KY.data.source;omega)
  (by have a:=KY.data.source;omega)
  (by have a:=KY.data.ABq;omega)
  KY.data.Px
  KY.data.Zd
  KY.data.ADu
  KY.data.polar
  KY.data.AEc
  KY.data.AJY
  KY.data.Uu
  (by have a:=KY.data.mX;omega)
  (by intro a;have e:=KY.data.AFy a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  KY.g0
  KY.node
  KY.s0
  (fun h=>KY.Ov h.1 h.2)
  KY.tp
  KY.ro
  (fun h=>KY.one h.1 h.2.1 h.2.2)
  KY.red
  cx
  cy
  cu
  cz
  cf
  cg
  zer.1
  zer.2.1
  zer.2.2.1
  zer.2.2.2.2.1
  zer.2.2.2.2.2
  (AAo.2 rfl).1
  or8
  (OB ox)
  (OB oy)
  (BgZ true).1
  (BgZ false).2
  (BgZ true).2
  Mc
  g77
  M9
  Ls
  QL
  P8
  P9
theorem Sl7 {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8:ℤ} {Lx LI LL K7 L6 M8:Bool} {PI:ARr}
 (KY:Cell .eight zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw)
 (AAo:AHb .eight zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (det:ulN .eight false true (zk+4*zH) zo zl za zg KQ zR zT zv zw YM)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd False)
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (Ls:0≤ufQ .eight false K7 L6 zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW)
 (S0:0≤ufP .eight false zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM)
 (Mr:0≤ufT .eight false true zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM OR)
 (U4:0≤ufK .eight false true zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM OR)
 (P9:0≤ufh .eight false true zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM OR)
 (U6:0≤ufH .eight false K7 zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW)
 (U7:0≤ufY .eight false true K7 L6 LL LI true Lx M8 PI zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW OR O8)
 :0≤((((((((((0+(1*zk))+((-1)*zl))+((-2)*zd))+(2*zo))+((-1)*(za%2)))+(4*zi))+((-2)*zb))+(4*KQ))+((-1)*zR))+(2*zw)):=by
 have st:=K2 KY
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have zer:=KY.ze rfl
 have yL:=pick.yL rfl
 have new:=pick.new
 obtain ⟨x,y,u,z,cx',cy',cu',cz',dt⟩:=det
 have hx:x=zX:=by omega
 have hy:y=zY:=by omega
 have hu:u=zU:=by omega
 have hz:z=NN:=by omega
 rw[hx,hy,hu,hz] at dt
 simp only [unC,ujk,if_true,Bool.false_eq_true,if_false] at dt
 simp only [Tag.extra] at new
 simp only [Tag.kM,AML.jJ] at yL
 obtain ⟨_,BgZ,pe⟩:=(AAo.2 rfl).2
 have pe0:=pe (by intro h;cases h)
 rcases yL with ⟨_,_,_,or8,og,ox,oy⟩
 exact Rnv (zF:=zF) (zH:=zH) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (NN:=NN) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (Ki:=Ki) (zh:=zh) (zi:=zi) (zk:=zk) (zl:=zl) (zm:=zm) (zo:=zo) (NQ:=NQ) (zs:=zs) (NC:=NC) (zw:=zw) (zy:=zy) (KQ:=KQ) (LO:=LO) st
  (fun h=>KY.data.ALS h.1 h.2)
  KY.data.leading
  KY.data.middle
  KY.data.factor
  KY.data.tX
  KY.data.Sk
  KY.data.AD6
  KY.data.oA
  KY.data.ADp
  (by have a:=KY.data.source;omega)
  (by have a:=KY.data.source;omega)
  (by have a:=KY.data.ABq;omega)
  KY.data.Px
  KY.data.Zd
  KY.data.ADu
  KY.data.polar
  KY.data.AEc
  KY.data.AJY
  KY.data.Uu
  (by have a:=KY.data.mX;omega)
  (by intro a;have e:=KY.data.AFy a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  KY.g0
  KY.g1
  KY.node
  KY.par
  KY.s0
  (fun h=>KY.Ov h.1 h.2)
  KY.tp
  KY.ro
  KY.WW
  KY.yr
  KY.red
  cx
  cy
  cu
  cz
  cf
  cg
  ACr
  zer.1
  zer.2.1
  zer.2.2.1
  zer.2.2.2.2.1
  zer.2.2.2.2.2
  (AAo.2 rfl).1
  or8
  og
  (OB ox)
  (OB oy)
  dt.2.1
  dt.2.2.1
  dt.2.2.2.1
  dt.2.2.2.2.1
  dt.2.2.2.2.2
  (BgZ true).1
  pe0
  Ls
  S0
  Mr
  U4
  P9
  U6
  U7
theorem O5d {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8:ℤ} {Lx LI LL K7 L6 M8:Bool} {PI:ARr}
 (KY:Cell .eight zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw)
 (AAo:AHb .eight zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (det:ulN .eight false true (zk+4*zH) zo zl za zg KQ zR zT zv zw YM)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd False)
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (Ls:0≤ufQ .eight false K7 L6 zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW)
 (S0:0≤ufP .eight false zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM)
 (Mr:0≤ufT .eight false true zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM OR)
 (U4:0≤ufK .eight false true zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM OR)
 (P9:0≤ufh .eight false true zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM OR)
 (U6:0≤ufH .eight false K7 zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW)
 (U7:0≤ufY .eight false true K7 L6 LL LI true Lx M8 PI zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW OR O8)
 :0≤(((((((((0+(5*zk))+((-4)*zl))+(1*zo))+((-4)*(za%2)))+(20*zi))+((-8)*zb))+(7*KQ))+((-2)*zR))+(3*zw)):=by
 have st:=K2 KY
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have zer:=KY.ze rfl
 have yL:=pick.yL rfl
 have new:=pick.new
 obtain ⟨x,y,u,z,cx',cy',cu',cz',dt⟩:=det
 have hx:x=zX:=by omega
 have hy:y=zY:=by omega
 have hu:u=zU:=by omega
 have hz:z=NN:=by omega
 rw[hx,hy,hu,hz] at dt
 simp only [unC,ujk,if_true,Bool.false_eq_true,if_false] at dt
 simp only [Tag.extra] at new
 simp only [Tag.kM,AML.jJ] at yL
 obtain ⟨_,BgZ,pe⟩:=(AAo.2 rfl).2
 have pe0:=pe (by intro h;cases h)
 rcases yL with ⟨_,_,_,or8,og,ox,oy⟩
 have oji:0≤zo+zi:=by have a:=KY.data.leading;have m:=KY.data.middle;have y:=KY.data.source;have g:=KY.data.factor;have e:=KY.bs;clear * - a m y g e;omega
 have dji:0≤zd+zi:=by have e:=KY.data.Zd;have z:=KY.data.ABq;have bs:=KY.bs;clear * - bs e z oji;omega
 exact OpU (OR:=OR) (zF:=zF) (zH:=zH) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (NN:=NN) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (Ki:=Ki) (zh:=zh) (zi:=zi) (zk:=zk) (zl:=zl) (zm:=zm) (zo:=zo) (NQ:=NQ) (zs:=zs) (NC:=NC) (zw:=zw) (zy:=zy) (KQ:=KQ) (LO:=LO) st
  (by have p:=KY.data.ABq;clear * - p;omega)
  KY.data.Zd
  tr.1
  cf
  dji
  zer.2.2.2.2.1
  (by have p:=KY.data.source;clear * - p;omega)
  KY.data.AFy
  KY.node
  cg
  ACr
  KY.data.ADu
  KY.data.AJY
  cz
  KY.data.ADp
  KY.data.Uu
  KY.red
  (fun h=>KY.data.ALS h.1 h.2)
  KY.data.leading
  KY.data.middle
  KY.data.factor
  KY.data.tX
  KY.data.Sk
  KY.data.AD6
  KY.data.oA
  KY.data.ADp
  (by have a:=KY.data.source;omega)
  (by have a:=KY.data.source;omega)
  (by have a:=KY.data.ABq;omega)
  KY.data.Px
  KY.data.Zd
  KY.data.ADu
  KY.data.polar
  KY.data.AEc
  KY.data.AJY
  KY.data.Uu
  (by have a:=KY.data.mX;omega)
  (by intro a;have e:=KY.data.AFy a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  KY.g0
  KY.g1
  KY.node
  KY.par
  KY.s0
  (fun h=>KY.Ov h.1 h.2)
  KY.tp
  KY.ro
  KY.WW
  KY.yr
  KY.red
  cx
  cy
  cu
  cz
  cf
  cg
  ACr
  zer.1
  zer.2.1
  zer.2.2.1
  zer.2.2.2.2.1
  zer.2.2.2.2.2
  (AAo.2 rfl).1
  or8
  og
  (OB ox)
  (OB oy)
  dt.2.1
  dt.2.2.1
  dt.2.2.2.1
  dt.2.2.2.2.1
  dt.2.2.2.2.2
  (BgZ true).1
  pe0
  Ls
  S0
  Mr
  U4
  P9
  U6
  U7
theorem Sl8 {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8:ℤ} {LI LL K7 L6:Bool}
 (KY:Cell .eight zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw)
 (AAo:AHb .eight zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (det:ulN .eight true true (zk+4*zH) zo zl za zg KQ zR zT zv zw YM)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd False)
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (Ls:0≤ABY .eight zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw)
 (QL:0≤ufT .eight true true zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM OR)
 (P8:0≤ufK .eight true true zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM OR)
 (UD:0≤ufL .eight true K7 L6 LL LI zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW OR O8)
 :0≤(((((((((((0+(2*zk))+((-1)*zl))+((-1)*zs))+((-4)*zd))+(2*zo))+(1*(za%2)))+(5*zi))+(2*KQ))+((-1)*zR))+(1*zw))+(4*YM)):=by
 have st:=K2 KY
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have zer:=KY.ze rfl
 have yL:=pick.yL rfl
 have new:=pick.new
 obtain ⟨x,y,u,z,cx',cy',cu',cz',dt⟩:=det
 have hx:x=zX:=by omega
 have hy:y=zY:=by omega
 have hu:u=zU:=by omega
 have hz:z=NN:=by omega
 rw[hx,hy,hu,hz] at dt
 simp only [unC,ujk,if_true,Bool.false_eq_true,if_false] at dt
 simp only [Tag.extra] at new
 simp only [Tag.kM,AML.jJ] at yL
 obtain ⟨_,BgZ,pe⟩:=(AAo.2 rfl).2
 have pe0:=pe (by intro h;cases h)
 rcases yL with ⟨_,_,_,or8,og,ox,oy⟩
 exact Rnw (zF:=zF) (zH:=zH) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (NN:=NN) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (YM:=YM) (zg:=zg) (Ki:=Ki) (zh:=zh) (zi:=zi) (zk:=zk) (zl:=zl) (zm:=zm) (zo:=zo) (NQ:=NQ) (zs:=zs) (NC:=NC) (zw:=zw) (zy:=zy) (KQ:=KQ) (LO:=LO) st
  KY.data.leading
  KY.data.middle
  KY.data.factor
  KY.data.tX
  KY.data.Sk
  KY.data.AD6
  KY.data.oA
  KY.data.ADp
  (by have a:=KY.data.source;omega)
  (by have a:=KY.data.source;omega)
  KY.data.Px
  KY.data.Zd
  KY.data.ADu
  KY.data.polar
  KY.data.AEc
  KY.data.AJY
  KY.data.Uu
  (by have a:=KY.data.mX;omega)
  (by intro a;have e:=KY.data.AFy a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  KY.g0
  KY.node
  KY.s0
  KY.tp
  KY.ro
  KY.WW
  cx
  cy
  cu
  cz
  cf
  cg
  ACr
  zer.1
  zer.2.1
  zer.2.2.1
  zer.2.2.2.2.1
  zer.2.2.2.2.2
  (AAo.2 rfl).1
  or8
  og
  (OB ox)
  (OB oy)
  dt.2.1
  dt.2.2.1
  dt.2.2.2.Kc
  dt.2.2.2.AFb
  dt.2.2.2.y₀
  (BgZ false).1
  (BgZ true).1
  Ls
  QL
  P8
  UD
theorem LYt {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8:ℤ} {LI LL K7 L6:Bool}
 (KY:Cell .eight zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw)
 (AAo:AHb .eight zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (det:ulN .eight true true (zk+4*zH) zo zl za zg KQ zR zT zv zw YM)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd False)
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (Ls:0≤ABY .eight zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw)
 (QL:0≤ufT .eight true true zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM OR)
 (P8:0≤ufK .eight true true zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM OR)
 (UD:0≤ufL .eight true K7 L6 LL LI zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW OR O8)
 :0≤(((((((0+(19*zk))+((-4)*zl))+((-17)*zs))+(5*za))+((-23)*(za%2)))+(81*zi))+(12*zH)):=by
 have st:=K2 KY
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have zer:=KY.ze rfl
 have yL:=pick.yL rfl
 have new:=pick.new
 obtain ⟨x,y,u,z,cx',cy',cu',cz',dt⟩:=det
 have hx:x=zX:=by omega
 have hy:y=zY:=by omega
 have hu:u=zU:=by omega
 have hz:z=NN:=by omega
 rw[hx,hy,hu,hz] at dt
 simp only [unC,ujk,if_true,Bool.false_eq_true,if_false] at dt
 simp only [Tag.extra] at new
 simp only [Tag.kM,AML.jJ] at yL
 obtain ⟨_,BgZ,pe⟩:=(AAo.2 rfl).2
 have pe0:=pe (by intro h;cases h)
 rcases yL with ⟨_,_,_,or8,og,ox,oy⟩
 have oji:0≤zo+zi:=by have a:=KY.data.leading;have m:=KY.data.middle;have y:=KY.data.source;have g:=KY.data.factor;have e:=KY.bs;clear * - a m y g e;omega
 have dji:0≤zd+zi:=by have e:=KY.data.Zd;have z:=KY.data.ABq;have bs:=KY.bs;clear * - bs e z oji;omega
 exact OpV (OR:=OR) (zF:=zF) (zH:=zH) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (NN:=NN) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (YM:=YM) (zg:=zg) (Ki:=Ki) (zh:=zh) (zi:=zi) (zk:=zk) (zl:=zl) (zm:=zm) (zo:=zo) (NQ:=NQ) (zs:=zs) (NC:=NC) (zw:=zw) (zy:=zy) (KQ:=KQ) (LO:=LO) st
  KY.ke
  KY.par
  dji
  KY.data.ALS
  (by have p:=KY.data.ABq;clear * - p;omega)
  KY.data.Zd
  KY.data.ADu
  KY.data.Uu
  tr.1
  (by have a:=KY.data.ABq;clear * - a;omega)
  KY.node
  cf
  cg
  (by have a:=KY.data.source;clear * - a;omega)
  KY.WW
  (by have a:=dt.1;have p:=KY.ke;have f:=KY.data.Zd;clear * - a p f cu;omega)
  (by have p:=KY.par;clear * - ox cx p;omega)
  KY.yr
  KY.data.factor
  KY.data.ADp
  KY.red
  KY.ro
  zer.2.2.2.2.1
  KY.Ov
  KY.ZU.1
  KY.data.leading
  KY.data.middle
  KY.data.factor
  KY.data.tX
  KY.data.Sk
  KY.data.AD6
  KY.data.oA
  KY.data.ADp
  (by have a:=KY.data.source;omega)
  (by have a:=KY.data.source;omega)
  KY.data.Px
  KY.data.Zd
  KY.data.ADu
  KY.data.polar
  KY.data.AEc
  KY.data.AJY
  KY.data.Uu
  (by have a:=KY.data.mX;omega)
  (by intro a;have e:=KY.data.AFy a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  KY.g0
  KY.node
  KY.s0
  KY.tp
  KY.ro
  KY.WW
  cx
  cy
  cu
  cz
  cf
  cg
  ACr
  zer.1
  zer.2.1
  zer.2.2.1
  zer.2.2.2.2.1
  zer.2.2.2.2.2
  (AAo.2 rfl).1
  or8
  og
  (OB ox)
  (OB oy)
  dt.2.1
  dt.2.2.1
  dt.2.2.2.Kc
  dt.2.2.2.AFb
  dt.2.2.2.y₀
  (BgZ false).1
  (BgZ true).1
  Ls
  QL
  P8
  UD
theorem SmF {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8:ℤ} {A8N Lx LI LL K7 L6 M8:Bool} {PI:ARr}
 (KY:Cell .ha zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw)
 (AAo:AHb .ha zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (det:ulN .ha true false (zk+4*zH) zo zl za zg KQ zR zT zv zw YM)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd False)
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (UE:0≤ufY .ha true A8N K7 L6 LL LI false Lx M8 PI zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW OR O8)
 (UN:0≤ufY .ha true A8N K7 L6 LL LI true Lx M8 PI zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW OR O8)
 :0≤(((((((((((0+(1*zk))+((-1)*zl))+(1*za))+(2*zd))+((-1)*zo))+((-1)*(za%2)))+(5*zi))+((-1)*zb))+(2*KQ))+(1*zv))+(1*YM)):=by
 have st:=K2 KY
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have zer:=KY.ze rfl
 have yL:=pick.yL rfl
 have new:=pick.new
 obtain ⟨x,y,u,z,cx',cy',cu',cz',dt⟩:=det
 have hx:x=zX:=by omega
 have hy:y=zY:=by omega
 have hu:u=zU:=by omega
 have hz:z=NN:=by omega
 rw[hx,hy,hu,hz] at dt
 simp only [unC,ujk,if_true,Bool.false_eq_true,if_false] at dt
 simp only [Tag.extra] at new
 simp only [Tag.kM,AML.jJ] at yL
 obtain ⟨_,BgZ,pe⟩:=(AAo.2 rfl).2
 have pe0:=pe (by intro h;cases h)
 exact RoO (zF:=zF) (zH:=zH) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (NN:=NN) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (YM:=YM) (zg:=zg) (Ki:=Ki) (zh:=zh) (zi:=zi) (zk:=zk) (zl:=zl) (zm:=zm) (zo:=zo) (NQ:=NQ) (zs:=zs) (NC:=NC) (zv:=zv) (zy:=zy) (KQ:=KQ) (LO:=LO) st
  KY.data.leading
  KY.data.middle
  KY.data.factor
  KY.data.tX
  KY.data.Sk
  KY.data.AD6
  KY.data.oA
  KY.data.ADp
  (by have a:=KY.data.source;omega)
  (by have a:=KY.data.source;omega)
  KY.data.Px
  KY.data.Zd
  KY.data.ADu
  KY.data.polar
  KY.data.AEc
  KY.data.AJY
  KY.data.Uu
  (by have a:=KY.data.mX;omega)
  KY.g0
  KY.node
  KY.s0
  (fun h=>KY.Ov h.1 h.2)
  KY.tp
  KY.red
  cx
  cy
  cu
  cz
  cf
  cg
  zer.1
  zer.2.1
  zer.2.2.1
  zer.2.2.2.2.1
  zer.2.2.2.2.2
  (AAo.2 rfl).1
  new.1.a
  new.1.c
  new.1.e
  new.1.f
  yL.2.1
  yL.2.2.2
  dt.a
  dt.b
  (BgZ false).1
  (BgZ true).2
  pe0
  UE
  UN
  (by have t:=KY.data.factor;unfold ue5.BZJ;rw [show za+zh-2*zo=zy by omega];exact tr.1)
  (by have t:=KY.data.Zd;unfold ue5.CAC;rw [show zo-2*zd=zF by omega];exact tr.2.1)
theorem O5k {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8:ℤ} {A8N Lx LI LL K7 L6 M8:Bool} {PI:ARr}
 (KY:Cell .ha zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw)
 (AAo:AHb .ha zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (det:ulN .ha true false (zk+4*zH) zo zl za zg KQ zR zT zv zw YM)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd False)
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (UE:0≤ufY .ha true A8N K7 L6 LL LI false Lx M8 PI zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW OR O8)
 (UN:0≤ufY .ha true A8N K7 L6 LL LI true Lx M8 PI zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW OR O8)
 :0≤(((((((((0+(6*zk))+((-4)*zl))+(1*za))+(16*zd))+((-10)*zo))+(7*(za%2)))+(26*zi))+((-14)*zb))+(6*zH)):=by
 have st:=K2 KY
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have zer:=KY.ze rfl
 have yL:=pick.yL rfl
 have new:=pick.new
 obtain ⟨x,y,u,z,cx',cy',cu',cz',dt⟩:=det
 have hx:x=zX:=by omega
 have hy:y=zY:=by omega
 have hu:u=zU:=by omega
 have hz:z=NN:=by omega
 rw[hx,hy,hu,hz] at dt
 simp only [unC,ujk,if_true,Bool.false_eq_true,if_false] at dt
 simp only [Tag.extra] at new
 simp only [Tag.kM,AML.jJ] at yL
 obtain ⟨_,BgZ,pe⟩:=(AAo.2 rfl).2
 have pe0:=pe (by intro h;cases h)
 have oji:0≤zo+zi:=by have a:=KY.data.leading;have m:=KY.data.middle;have y:=KY.data.source;have g:=KY.data.factor;have e:=KY.bs;clear * - a m y g e;omega
 have dji:0≤zd+zi:=by have e:=KY.data.Zd;have z:=KY.data.ABq;have bs:=KY.bs;clear * - bs e z oji;omega
 exact Oph (OR:=OR) (zF:=zF) (zH:=zH) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (NN:=NN) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (YM:=YM) (zg:=zg) (Ki:=Ki) (zh:=zh) (zi:=zi) (zk:=zk) (zl:=zl) (zm:=zm) (zo:=zo) (NQ:=NQ) (zs:=zs) (NC:=NC) (zv:=zv) (zy:=zy) (KQ:=KQ) (LO:=LO) st
  KY.ke
  KY.par
  dji
  KY.yr
  KY.data.ADp
  KY.data.Uu
  KY.data.AFy
  cf
  cg
  KY.data.factor
  KY.node
  KY.data.ALS
  KY.data.polar
  KY.Ov
  KY.data.leading
  KY.data.middle
  KY.data.factor
  KY.data.tX
  KY.data.Sk
  KY.data.AD6
  KY.data.oA
  KY.data.ADp
  (by have a:=KY.data.source;omega)
  (by have a:=KY.data.source;omega)
  KY.data.Px
  KY.data.Zd
  KY.data.ADu
  KY.data.polar
  KY.data.AEc
  KY.data.AJY
  KY.data.Uu
  (by have a:=KY.data.mX;omega)
  KY.g0
  KY.node
  KY.s0
  (fun h=>KY.Ov h.1 h.2)
  KY.tp
  KY.red
  cx
  cy
  cu
  cz
  cf
  cg
  zer.1
  zer.2.1
  zer.2.2.1
  zer.2.2.2.2.1
  zer.2.2.2.2.2
  (AAo.2 rfl).1
  new.1.a
  new.1.c
  new.1.e
  new.1.f
  yL.2.1
  yL.2.2.2
  dt.a
  dt.b
  (BgZ false).1
  (BgZ true).2
  pe0
  UE
  UN
  (by have t:=KY.data.factor;unfold ue5.BZJ;rw [show za+zh-2*zo=zy by omega];exact tr.1)
  (by have t:=KY.data.Zd;unfold ue5.CAC;rw [show zo-2*zd=zF by omega];exact tr.2.1)
theorem SmG {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8:ℤ}
 (KY:Cell .ha zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw)
 (AAo:AHb .ha zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (det:ulN .ha false false (zk+4*zH) zo zl za zg KQ zR zT zv zw YM)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd False)
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 :0≤(((((((((0+(2*zk))+((-1)*zl))+((-1)*zs))+(1*(za%2)))+(7*zi))+((-2)*zb))+((-1)*zR))+(2*zH))+(2*zw)):=by
 have st:=K2 KY
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have zer:=KY.ze rfl
 have yL:=pick.yL rfl
 have new:=pick.new
 obtain ⟨x,y,u,z,cx',cy',cu',cz',dt⟩:=det
 have hx:x=zX:=by omega
 have hy:y=zY:=by omega
 have hu:u=zU:=by omega
 have hz:z=NN:=by omega
 rw[hx,hy,hu,hz] at dt
 simp only [unC,ujk,if_true,Bool.false_eq_true,if_false] at dt
 simp only [Tag.extra] at new
 simp only [Tag.kM,AML.jJ] at yL
 obtain ⟨_,BgZ,pe⟩:=(AAo.2 rfl).2
 have pe0:=pe (by intro h;cases h)
 exact RoP (zF:=zF) (zH:=zH) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (NN:=NN) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (Ki:=Ki) (zh:=zh) (zi:=zi) (zk:=zk) (zl:=zl) (zm:=zm) (zo:=zo) (NQ:=NQ) (zs:=zs) (NC:=NC) (zw:=zw) (zy:=zy) (KQ:=KQ) (LO:=LO) st
  KY.data.leading
  KY.data.middle
  KY.data.factor
  KY.data.tX
  KY.data.Sk
  KY.data.AD6
  KY.data.oA
  KY.data.ADp
  (by have a:=KY.data.source;omega)
  (by have a:=KY.data.source;omega)
  KY.data.Px
  KY.data.Zd
  KY.data.ADu
  KY.data.polar
  KY.data.AEc
  KY.data.AJY
  KY.data.Uu
  (by have a:=KY.data.mX;omega)
  (by intro a;have e:=KY.data.AFy a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  KY.g0
  KY.node
  KY.par
  KY.s0
  (fun h=>KY.Ov h.1 h.2)
  KY.tp
  KY.ro
  (fun h=>KY.one h.1 h.2.1 h.2.2)
  KY.WW
  KY.yr
  KY.red
  cx
  cy
  cu
  cz
  cf
  cg
  zer.1
  zer.2.1
  zer.2.2.1
  zer.2.2.2.2.1
  zer.2.2.2.2.2
  (AAo.2 rfl).1
  new.1.a
  new.1.b
  new.1.c
  new.1.d
  new.1.e
  new.1.f
  new.2.1.AFb
  new.2.1.y₀
  new.2.1.Kl
  (by have t:=KY.data.factor;unfold ue5.BZJ;rw [show za+zh-2*zo=zy by omega];exact tr.1)
theorem Ov8 {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8:ℤ}
 (KY:Cell .ea zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw)
 (AAo:AHb .ea zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd False)
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 :0≤(((((((((0+(7*zk))+((-1)*zl))+(2*za))+((-9)*zd))+(4*zo))+((-7)*(za%2)))+(28*zi))+(7*zH))+(7*zv)):=by
 have st:=K2 KY
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have zer:=KY.ze rfl
 have yL:=pick.yL rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 simp only [Tag.kM,AML.jJ] at yL
 obtain ⟨_,BgZ,pe⟩:=(AAo.2 rfl).2
 have pe0:=pe (by intro h;cases h)
 have oji:0≤zo+zi:=by have a:=KY.data.leading;have m:=KY.data.middle;have y:=KY.data.source;have g:=KY.data.factor;have e:=KY.bs;clear * - a m y g e;omega
 have dji:0≤zd+zi:=by have e:=KY.data.Zd;have z:=KY.data.ABq;have bs:=KY.bs;clear * - bs e z oji;omega
 exact Opi (zv:=zv) (OR:=OR) (zF:=zF) (zH:=zH) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (NN:=NN) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (Ki:=Ki) (zh:=zh) (zi:=zi) (zk:=zk) (zl:=zl) (zm:=zm) (zo:=zo) (NQ:=NQ) (zs:=zs) (NC:=NC) (zw:=zw) (zy:=zy) (KQ:=KQ) (LO:=LO) st
  KY.ke
  dji
  KY.data.ALS
  (by obtain ⟨q,f,g⟩:=yL.2.2.2.2;clear * - f g;omega)
  zer.2.2.2.2.2
  (by have p:=KY.data.source;clear * - p;omega)
  KY.data.ADu
  KY.red
  KY.node
  tr.2.1
  cu
  cz
  cg
  (by have p:=KY.data.ABq;clear * - p;omega)
  KY.data.factor
  KY.data.tX
  KY.data.Uu
  cx
  cy
  cf
  KY.ro
  KY.WW
  (fun he hi hf => pair he hi zd (by have e:=KY.data.Zd;clear * - e hf;omega))
  KY.tr
  zer.2.2.2.2.1
  KY.data.leading
  KY.data.middle
  KY.data.factor
  KY.data.tX
  KY.data.Sk
  KY.data.AD6
  KY.data.oA
  KY.data.ADp
  (by have a:=KY.data.source;omega)
  (by have a:=KY.data.source;omega)
  KY.data.Px
  KY.data.Zd
  KY.data.ADu
  KY.data.polar
  KY.data.AEc
  KY.data.AJY
  KY.data.Uu
  (by have a:=KY.data.mX;omega)
  (by intro a;have e:=KY.data.AFy a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  KY.g0
  KY.node
  KY.par
  KY.s0
  (fun h=>KY.Ov h.1 h.2)
  KY.tp
  KY.ro
  (fun h=>KY.one h.1 h.2.1 h.2.2)
  KY.WW
  KY.yr
  KY.red
  cx
  cy
  cu
  cz
  cf
  cg
  zer.1
  zer.2.1
  zer.2.2.1
  zer.2.2.2.2.1
  zer.2.2.2.2.2
  (AAo.2 rfl).1
  new.1.a
  new.1.b
  new.1.c
  new.1.d
  new.1.e
  new.1.f
  new.2.AFb
  new.2.y₀
  new.2.Kl
  (by have t:=KY.data.factor;unfold ue5.BZJ;rw [show za+zh-2*zo=zy by omega];exact tr.1)
theorem LYu {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8:ℤ}
 (KY:Cell .ha zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw)
 (AAo:AHb .ha zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (det:ulN .ha false false (zk+4*zH) zo zl za zg KQ zR zT zv zw YM)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd False)
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 :0≤((((((((((((0+(5*zk))+((-1)*zl))+((-6)*zs))+(4*zd))+(5*(za%2)))+(23*zi))+((-12)*zb))+(2*KQ))+((-2)*zR))+(4*zH))+(1*zv))+(4*zw)):=by
 have st:=K2 KY
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have zer:=KY.ze rfl
 have yL:=pick.yL rfl
 have new:=pick.new
 obtain ⟨x,y,u,z,cx',cy',cu',cz',dt⟩:=det
 have hx:x=zX:=by omega
 have hy:y=zY:=by omega
 have hu:u=zU:=by omega
 have hz:z=NN:=by omega
 rw[hx,hy,hu,hz] at dt
 simp only [unC,ujk,if_true,Bool.false_eq_true,if_false] at dt
 simp only [Tag.extra] at new
 simp only [Tag.kM,AML.jJ] at yL
 obtain ⟨_,BgZ,pe⟩:=(AAo.2 rfl).2
 have pe0:=pe (by intro h;cases h)
 have oji:0≤zo+zi:=by have a:=KY.data.leading;have m:=KY.data.middle;have y:=KY.data.source;have g:=KY.data.factor;have e:=KY.bs;clear * - a m y g e;omega
 have dji:0≤zd+zi:=by have e:=KY.data.Zd;have z:=KY.data.ABq;have bs:=KY.bs;clear * - bs e z oji;omega
 exact Opj (zv:=zv) (OR:=OR) (zF:=zF) (zH:=zH) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (NN:=NN) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (Ki:=Ki) (zh:=zh) (zi:=zi) (zk:=zk) (zl:=zl) (zm:=zm) (zo:=zo) (NQ:=NQ) (zs:=zs) (NC:=NC) (zw:=zw) (zy:=zy) (KQ:=KQ) (LO:=LO) st
  oji
  dji
  (by have p:=KY.data.ABq;clear * - p;omega)
  KY.data.AEc
  KY.data.Uu
  (by have a:=KY.data.ABq;clear * - a;omega)
  dt.1
  (by have g:=yL.2.2.2;clear * - g;omega)
  (by have h:=dt.2.1;have p:=new.1.c;clear * - h p;omega)
  (by have h:=dt.2.2.2;have p:=new.1.f;clear * - h p;omega)
  new.2.2
  (by have p:=KY.data.source;clear * - p;omega)
  KY.data.polar
  KY.red
  KY.node
  cz
  cg
  (by have a:=KY.data.source;clear * - a;omega)
  zer.2.2.2.2.2
  KY.data.ALS
  KY.data.Zd
  KY.data.ADu
  KY.data.AFy
  ACr
  cx
  cf
  KY.WW
  KY.tr
  zer.2.2.2.2.1
  KY.data.ADp
  KY.ke
  KY.data.leading
  KY.data.middle
  KY.data.factor
  KY.data.tX
  KY.data.Sk
  KY.data.AD6
  KY.data.oA
  KY.data.ADp
  (by have a:=KY.data.source;omega)
  (by have a:=KY.data.source;omega)
  KY.data.Px
  KY.data.Zd
  KY.data.ADu
  KY.data.polar
  KY.data.AEc
  KY.data.AJY
  KY.data.Uu
  (by have a:=KY.data.mX;omega)
  (by intro a;have e:=KY.data.AFy a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  KY.g0
  KY.node
  KY.par
  KY.s0
  (fun h=>KY.Ov h.1 h.2)
  KY.tp
  KY.ro
  (fun h=>KY.one h.1 h.2.1 h.2.2)
  KY.WW
  KY.yr
  KY.red
  cx
  cy
  cu
  cz
  cf
  cg
  zer.1
  zer.2.1
  zer.2.2.1
  zer.2.2.2.2.1
  zer.2.2.2.2.2
  (AAo.2 rfl).1
  new.1.a
  new.1.b
  new.1.c
  new.1.d
  new.1.e
  new.1.f
  new.2.1.AFb
  new.2.1.y₀
  new.2.1.Kl
  (by have t:=KY.data.factor;unfold ue5.BZJ;rw [show za+zh-2*zo=zy by omega];exact tr.1)
theorem Sl9 {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8:ℤ} {LI LL Ayy K7 L6:Bool}
 (KY:Cell .eb zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw)
 (AAo:AHb .eb zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (det:ulN .eb false false (zk+4*zH) zo zl za zg KQ zR zT zv zw YM)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd False)
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (M9:0≤ABY .eb zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw)
 (Ls:0≤ufS .eb zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw)
 (P8:0≤ufH .eb Ayy K7 zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW)
 (P9:0≤ufi .eb Ayy K7 L6 LL LI zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW OR O8)
 :0≤(((((0+(2*zk))+((-1)*zs))+(1*za))+(6*zi))+(2*zv)):=by
 have st:=K2 KY
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have zer:=KY.ze rfl
 have yL:=pick.yL rfl
 have new:=pick.new
 obtain ⟨x,y,u,z,cx',cy',cu',cz',dt⟩:=det
 have hx:x=zX:=by omega
 have hy:y=zY:=by omega
 have hu:u=zU:=by omega
 have hz:z=NN:=by omega
 rw[hx,hy,hu,hz] at dt
 simp only [unC,ujk,if_true,Bool.false_eq_true,if_false] at dt
 simp only [Tag.extra] at new
 simp only [Tag.kM,AML.jJ] at yL
 obtain ⟨_,BgZ,pe⟩:=(AAo.2 rfl).2
 have pe0:=pe (by intro h;cases h)
 obtain ⟨j,hj,hv⟩:=yL.2.2.2.2
 exact Rnx (zF:=zF) (zH:=zH) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (NN:=NN) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (Ki:=Ki) (zh:=zh) (zi:=zi) (zk:=zk) (zl:=zl) (zm:=zm) (zo:=zo) (NQ:=NQ) (zs:=zs) (NC:=NC) (zv:=zv) (zy:=zy) (KQ:=KQ) (LO:=LO) st
  (fun h=>KY.data.ALS h.1 h.2)
  KY.data.leading
  KY.data.middle
  KY.data.factor
  KY.data.tX
  KY.data.Sk
  KY.data.AD6
  KY.data.oA
  (by have a:=KY.data.source;omega)
  KY.data.Px
  KY.data.Zd
  KY.data.ADu
  KY.data.polar
  KY.data.AEc
  KY.data.AJY
  KY.data.Uu
  (by have a:=KY.data.mX;omega)
  (by intro a;have e:=KY.data.AFy a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  KY.g0
  KY.node
  KY.par
  KY.s0
  KY.tp
  KY.ro
  KY.WW
  KY.red
  cx
  cy
  cu
  cz
  cf
  cg
  ACr
  zer.1
  zer.2.1
  zer.2.2.1
  zer.2.2.2.2.2
  (AAo.2 rfl).1
  new.1.b
  new.2.1
  new.2.2.1
  new.2.2.2
  (OC hj hv)
  (BgZ false).2
  (BgZ true).2
  pe0
  M9
  Ls
  P8
  P9
theorem M8r {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw:ℤ} (KY:Cell .pa zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw) {active:Bool} {YM:ℤ} (det:ulN .pa false active (zk+4*zH) zo zl za zg KQ zR zT zv zw YM):
  0≤(((((0+(1*zk))+((-1)*zs))+(1*za))+((-2)*(za%2)))+(4*zi)):=by
 have st:=K2 KY
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have zer:=KY.ze rfl
 have yL:=pick.yL rfl
 have new:=pick.new
 obtain ⟨x,y,u,z,cx',cy',cu',cz',dt⟩:=det
 have hx:x=zX:=by omega
 have hy:y=zY:=by omega
 have hu:u=zU:=by omega
 have hz:z=NN:=by omega
 subst x y u z
 change (zg-KQ)%2=0∧zX%2=0∧zY%2=0 at dt
 exact RoL (zF:=zF) (zH:=zH) (zR:=zR) (zT:=zT) (zX:=zX) (zY:=zY) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (Ki:=Ki) (zh:=zh) (zi:=zi) (zk:=zk) (zl:=zl) (zm:=zm) (zo:=zo) (NQ:=NQ) (zs:=zs) (NC:=NC) (zy:=zy) (LO:=LO) st
  (fun h=>KY.data.ALS h.1 h.2)
  KY.data.leading
  KY.data.middle
  KY.data.factor
  KY.data.tX
  KY.data.Sk
  KY.data.oA
  KY.data.ADp
  (by have a:=KY.data.source;omega)
  KY.data.Px
  KY.data.Zd
  KY.data.Uu
  (by have a:=KY.data.mX;omega)
  (by intro a;have e:=KY.data.AFy a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  KY.g0
  KY.node
  cx
  cy
  cf
  zer.1
  zer.2.2.1
  zer.2.2.2.2.1
  dt.2.2
theorem IFQ {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw:ℤ} (KY:Cell .pb zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw):
  0≤(((((((((0+(1*zk))+((-1)*zd))+(2*zo))+(1*(za%2)))+(4*zi))+((-1)*zb))+(1*KQ))+((-2)*zT))+(2*zv)):=by
 have st:=K2 KY
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have zer:=KY.ze rfl
 have yL:=pick.yL rfl
 have new:=pick.new
 change zU%2=0∧(NN=1→zX≤1) at new
 exact RoM (zF:=zF) (zH:=zH) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (NN:=NN) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (Ki:=Ki) (zh:=zh) (zi:=zi) (zk:=zk) (zl:=zl) (zm:=zm) (zo:=zo) (NQ:=NQ) (NC:=NC) (zv:=zv) (zy:=zy) (KQ:=KQ) (LO:=LO) st
  KY.data.middle
  KY.data.factor
  KY.data.tX
  KY.data.Sk
  KY.data.AD6
  KY.data.oA
  KY.data.ADp
  (by have a:=KY.data.source;omega)
  (by have a:=KY.data.source;omega)
  KY.data.Px
  KY.data.Zd
  KY.data.Uu
  (by have a:=KY.data.mX;omega)
  KY.g0
  KY.node
  (fun h=>KY.Ov h.1 h.2)
  KY.ro
  cx
  cy
  cu
  cz
  cf
  cg
  zer.2.1
  zer.2.2.2.2.2
  yL
  new.1
  new.2
theorem M8k {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw:ℤ} (KY:Cell .lg zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw):
  0≤(((((((0+(1*zk))+((-1)*zl))+((-2)*zd))+(1*zo))+((-1)*(za%2)))+(5*zi))+(1*zv)):=by
 have st:=K2 KY
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have zer:=KY.ze rfl
 have yL:=pick.yL rfl
 have new:=pick.new
 change (zg-KQ)%2=0∧(zX+2*zR)-(zX+2*zR)%2-(zY-(zg-KQ)+2*zR)-(zg-KQ)≤zv∧ -((zY-(zg-KQ)+2*zR)%2)≤zv at yL
 exact Rn0 (zF:=zF) (zH:=zH) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (NN:=NN) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (Ki:=Ki) (zh:=zh) (zi:=zi) (zk:=zk) (zl:=zl) (zm:=zm) (zo:=zo) (NQ:=NQ) (NC:=NC) (zv:=zv) (zy:=zy) (KQ:=KQ) (LO:=LO) st
  KY.data.leading
  KY.data.middle
  KY.data.factor
  KY.data.tX
  KY.data.Sk
  KY.data.oA
  KY.data.ADp
  (by have a:=KY.data.source;omega)
  KY.data.Px
  KY.data.Zd
  KY.data.Uu
  KY.g0
  KY.node
  KY.tp
  KY.ro
  cx
  cy
  cu
  cz
  cf
  cg
  zer.2.1
  zer.2.2.2.2.2
  (by have h:=yL.2.1;omega)
  yL.2.2
theorem M8l {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8 WA:ℤ}
 (KY:Cell .nq zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw)
 (AAo:AHb .nq zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:zd+2*min zg Ki≤zP)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd True)
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (ACP:zs=max 0 (-WA))
 (joint:uoL zo zl zg Ki KQ LO zR zT zP zd WA)
 (OJ:uoO za ze zi zm zo zd Ki KQ LO)
 (root:(zR-zT)%32=0)
 (sg:Ki%2=0) (sz:LO%2=0)
 (Ag7:zR-zT-(zR-zT)%64≤VW)
 (down:Ki-Ki%4≤O8) (con:upC 2 Ki LO O8 zR zT WA)
 :0≤((((((((0+((-1)*zl))+(1*za))+((-1)*zd))+(1*zo))+((-1)*(za%2)))+(2*zi))+(1*zP))+(5*O8)):=by
 have st:=K2 KY
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have non:=KY.nz rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have choice:LO+zR=Ki+zT∨zs=max 0 (-min (LO+zR) (Ki+zT)):=by
  have tr0:=joint.1
  unfold Tri at tr0
  clear * - tr0 ACP
  omega
 exact Rn2 (zF:=zF) (zH:=zH) (zP:=zP) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zY:=zY) (NN:=NN) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (Ki:=Ki) (zh:=zh) (zi:=zi) (zl:=zl) (zm:=zm) (zo:=zo) (O8:=O8) (NC:=NC) (zy:=zy) (KQ:=KQ) (LO:=LO) st
  KY.data.leading
  KY.data.middle
  KY.data.factor
  KY.data.tX
  KY.data.AD6
  KY.data.ADp
  (by have a:=KY.data.source;omega)
  (by have a:=KY.data.ABq;omega)
  KY.data.Zd
  KY.data.ADu
  KY.data.polar
  KY.data.AJY
  KY.g0
  KY.g1
  KY.AIl
  KY.yr
  cy
  cu
  cz
  cg
  ACr
  non.2.2.2
  gd
  (OC sg sz)
  (OB root)
  down
theorem SmB {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8 WA:ℤ} {A8N Ayy:Bool}
 (KY:Cell .nq zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw)
 (AAo:AHb .nq zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:zd+2*min zg Ki≤zP)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd True)
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (ACP:zs=max 0 (-WA))
 (joint:uoL zo zl zg Ki KQ LO zR zT zP zd WA)
 (OJ:uoO za ze zi zm zo zd Ki KQ LO)
 (root:(zR-zT)%32=0)
 (sg:Ki%4=0) (sz:LO%4=0)
 (Ag7:zR-zT-(zR-zT)%64≤VW)
 (g73:0≤ABY .nq zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw)
 (MZ:0≤ufS .nq zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw)
 (Mc:0≤ufQ .nq Ayy true true zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW)
 (MP:0≤ufP .nq Ayy zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM)
 (M9:0≤ufK .nq Ayy A8N zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM OR)
 (Ls:0≤ufH .nq Ayy true zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW)
 (Mr:0≤ufL .nq Ayy true true true true zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW OR O8)
 :0≤(((((((((((((((0+(8*zk))+((-4)*zl))+((-6)*zs))+(3*za))+(4*zd))+(1*zo))+((-3)*(za%2)))+(36*zi))+((-4)*zb))+(6*zP))+((-5)*zR))+(2*zH))+(2*zT))+(5*zw))+(1*VW)):=by
 have st:=K2 KY
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have non:=KY.nz rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have choice:LO+zR=Ki+zT∨zs=max 0 (-min (LO+zR) (Ki+zT)):=by
  have tr0:=joint.1
  unfold Tri at tr0
  clear * - tr0 ACP
  omega
 exact Rn1 (zF:=zF) (zH:=zH) (zP:=zP) (VW:=VW) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (NN:=NN) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (Ki:=Ki) (zh:=zh) (zi:=zi) (zk:=zk) (zl:=zl) (zm:=zm) (zo:=zo) (WA:=WA) (NQ:=NQ) (zs:=zs) (NC:=NC) (zw:=zw) (zy:=zy) (KQ:=KQ) (LO:=LO) st
  (fun h=>KY.data.ALS h.1 h.2)
  KY.data.leading
  KY.data.middle
  KY.data.factor
  KY.data.tX
  KY.data.Sk
  KY.data.AD6
  KY.data.oA
  KY.data.ADp
  (by have a:=KY.data.source;omega)
  (by have a:=KY.data.source;omega)
  (by have a:=KY.data.ABq;omega)
  (by have a:=KY.data.ABq;omega)
  KY.data.Px
  KY.data.Zd
  KY.data.ADu
  KY.data.polar
  KY.data.AEc
  KY.data.AJY
  KY.data.Uu
  (by have a:=KY.data.mX;omega)
  (by intro a;have e:=KY.data.AFy a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  KY.g0
  KY.g1
  KY.node
  KY.par
  KY.s0
  (fun h=>KY.Ov h.1 h.2)
  KY.tp
  KY.ro
  KY.WW
  KY.AIl
  KY.yr
  cx
  cy
  cu
  cz
  cf
  cg
  ACr
  non.1
  non.2.1
  non.2.2.2
  gd
  (AAo.1 rfl)
  (OB root)
  (OB root)
  (OC sg sz)
  (OB root)
  new.2.1
  new.2.2.AFb
  g73
  MZ
  Mc
  MP
  M9
  Ls
  Mr
  joint.2.2.2
  choice
  (OB root)
  Ag7
  (OC sg sz)
  (by have t:=KY.data.factor;unfold ue5.BZJ;rw [show za+zh-2*zo=zy by omega];exact tr.1)
  (by have t:=KY.data.Zd;unfold ue5.CAC;rw [show zo-2*zd=zF by omega];exact tr.2.1)
  ACP
  (by unfold ue5.CSj;rw[sub_add_cancel];exact joint.1)
  joint.2.1
  (by unfold ue5.CYB;rw[sub_add_cancel,sub_add_cancel];exact joint.2.2.1)
theorem M8e {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8 WA:ℤ}
 (KY:Cell .nq zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw)
 (AAo:AHb .nq zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:zd+2*min zg Ki≤zP)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd True)
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (ACP:zs=max 0 (-WA))
 (joint:uoL zo zl zg Ki KQ LO zR zT zP zd WA)
 (OJ:uoO za ze zi zm zo zd Ki KQ LO)
 (root:(zR-zT)%64=0)
 (sg:Ki%2=0) (sz:LO%2=0)
 (down:Ki-Ki%4≤O8) (con:upC 2 Ki LO O8 zR zT WA)
 :0≤(((((((0+(2*za))+(2*zd))+((-2)*(za%2)))+(2*zi))+(1*zR))+(1*zT))+(6*O8)):=by
 have st:=K2 KY
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have non:=KY.nz rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have choice:LO+zR=Ki+zT∨zs=max 0 (-min (LO+zR) (Ki+zT)):=by
  have tr0:=joint.1
  unfold Tri at tr0
  clear * - tr0 ACP
  omega
 exact Rn4 (zF:=zF) (zH:=zH) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (NN:=NN) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (Ki:=Ki) (zh:=zh) (zi:=zi) (zk:=zk) (zm:=zm) (zo:=zo) (NQ:=NQ) (O8:=O8) (NC:=NC) (zy:=zy) (KQ:=KQ) (LO:=LO) st
  KY.data.leading
  KY.data.middle
  KY.data.factor
  KY.data.tX
  KY.data.Sk
  KY.data.AD6
  KY.data.oA
  (by have a:=KY.data.source;omega)
  (by have a:=KY.data.ABq;omega)
  (by have a:=KY.data.ABq;omega)
  KY.data.Zd
  KY.data.ADu
  KY.data.AJY
  KY.data.Uu
  (by have a:=KY.data.mX;omega)
  KY.g1
  KY.AIl
  KY.yr
  cx
  cu
  cz
  cf
  cg
  ACr
  (OC sg sz)
  (OB root)
  down
theorem SmC {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8 WA:ℤ} {A8N Ayy:Bool}
 (KY:Cell .nq zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw)
 (AAo:AHb .nq zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:zd+2*min zg Ki≤zP)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd True)
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (ACP:zs=max 0 (-WA))
 (joint:uoL zo zl zg Ki KQ LO zR zT zP zd WA)
 (OJ:uoO za ze zi zm zo zd Ki KQ LO)
 (root:(zR-zT)%64=0)
 (sg:Ki%4=0) (sz:LO%4=0)
 (g73:0≤ABY .nq zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw)
 (MZ:0≤ufS .nq zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw)
 (Mc:0≤ufQ .nq Ayy true true zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW)
 (MP:0≤ufP .nq Ayy zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM)
 (M9:0≤ufK .nq Ayy A8N zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM OR)
 (Ls:0≤ufH .nq Ayy true zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW)
 (Mr:0≤ufL .nq Ayy true true true true zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW OR O8)
 :0≤((((((((((((0+(15*zk))+((-5)*zl))+((-21)*zs))+(7*za))+(7*zd))+(3*zo))+((-7)*(za%2)))+(53*zi))+(13*zP))+((-8)*zR))+(6*zH))+(8*zw)):=by
 have st:=K2 KY
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have non:=KY.nz rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have choice:LO+zR=Ki+zT∨zs=max 0 (-min (LO+zR) (Ki+zT)):=by
  have tr0:=joint.1
  unfold Tri at tr0
  clear * - tr0 ACP
  omega
 exact Rn3 (zF:=zF) (zH:=zH) (zP:=zP) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (NN:=NN) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (Ki:=Ki) (zh:=zh) (zi:=zi) (zk:=zk) (zl:=zl) (zm:=zm) (zo:=zo) (NQ:=NQ) (zs:=zs) (NC:=NC) (zw:=zw) (zy:=zy) (KQ:=KQ) (LO:=LO) st
  (fun h=>KY.data.ALS h.1 h.2)
  KY.data.leading
  KY.data.middle
  KY.data.factor
  KY.data.tX
  KY.data.Sk
  KY.data.AD6
  KY.data.oA
  KY.data.ADp
  (by have a:=KY.data.source;omega)
  (by have a:=KY.data.source;omega)
  (by have a:=KY.data.ABq;omega)
  (by have a:=KY.data.ABq;omega)
  KY.data.Px
  KY.data.Zd
  KY.data.ADu
  KY.data.polar
  KY.data.AEc
  KY.data.AJY
  KY.data.Uu
  (by have a:=KY.data.mX;omega)
  (by intro a;have e:=KY.data.AFy a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  KY.g0
  KY.g1
  KY.node
  KY.s0
  KY.tp
  KY.ro
  KY.WW
  KY.AIl
  KY.yr
  KY.red
  cx
  cy
  cu
  cz
  cf
  cg
  (by intro h;exact pair h.1 h.2.1 (zo/2) (OB h))
  ACr
  non.1
  non.2.1
  gd
  (AAo.1 rfl)
  (OC sg sz)
  (OB root)
  new.2.1
  new.2.2.AFb
  new.2.2.y₀
  g73
  MZ
  Mc
  MP
  M9
  Ls
  Mr
  joint.2.2.2
  choice
  (OB root)
theorem M8g {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8 WA:ℤ}
 (KY:Cell .nq zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw)
 (AAo:AHb .nq zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:zd+2*min zg Ki≤zP)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd True)
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (ACP:zs=max 0 (-WA))
 (joint:uoL zo zl zg Ki KQ LO zR zT zP zd WA)
 (OJ:uoO za ze zi zm zo zd Ki KQ LO)
 (root:(zR-zT)%16=0)
 (sg:Ki%2=0) (sz:LO%2=0)
 (Ag7:zR-zT-(zR-zT)%32≤VW)
 (down:Ki-Ki%4≤O8) (con:upC 2 Ki LO O8 zR zT WA)
 :0≤(((((((0+((-1)*zl))+(1*za))+(2*zd))+((-1)*(za%2)))+(2*zi))+(2*zP))+(3*O8)):=by
 have st:=K2 KY
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have non:=KY.nz rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have choice:LO+zR=Ki+zT∨zs=max 0 (-min (LO+zR) (Ki+zT)):=by
  have tr0:=joint.1
  unfold Tri at tr0
  clear * - tr0 ACP
  omega
 exact Rn6 (zF:=zF) (zH:=zH) (zP:=zP) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (NN:=NN) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (Ki:=Ki) (zh:=zh) (zi:=zi) (zk:=zk) (zl:=zl) (zm:=zm) (zo:=zo) (O8:=O8) (NC:=NC) (zy:=zy) (KQ:=KQ) (LO:=LO) st
  KY.data.leading
  KY.data.middle
  KY.data.factor
  KY.data.tX
  KY.data.Sk
  KY.data.AD6
  KY.data.oA
  KY.data.ADp
  (by have a:=KY.data.source;omega)
  (by have a:=KY.data.ABq;omega)
  KY.data.Zd
  KY.data.ADu
  KY.data.polar
  KY.data.AJY
  KY.g1
  KY.node
  KY.AIl
  KY.yr
  cx
  cu
  cz
  cf
  cg
  ACr
  non.2.2.2
  gd
  (OB root)
  (OC sg sz)
  down
theorem O5a {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8 WA:ℤ}
 (KY:Cell .nq zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw)
 (AAo:AHb .nq zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:zd+2*min zg Ki≤zP)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd True)
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (ACP:zs=max 0 (-WA))
 (joint:uoL zo zl zg Ki KQ LO zR zT zP zd WA)
 (OJ:uoO za ze zi zm zo zd Ki KQ LO)
 (root:(zR-zT)%16=0)
 (sg:Ki%2=0) (sz:LO%2=0)
 (Ag7:zR-zT-(zR-zT)%32≤VW)
 (down:Ki-Ki%4≤O8) (con:upC 2 Ki LO O8 zR zT WA)
 :0≤((((((((0+((-2)*zl))+(1*za))+(7*zd))+((-2)*zo))+((-1)*(za%2)))+(8*zi))+(3*zP))+(10*O8)):=by
 have st:=K2 KY
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have non:=KY.nz rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have choice:LO+zR=Ki+zT∨zs=max 0 (-min (LO+zR) (Ki+zT)):=by
  have tr0:=joint.1
  unfold Tri at tr0
  clear * - tr0 ACP
  omega
 have oji:0≤zo+zi:=by have a:=KY.data.leading;have m:=KY.data.middle;have y:=KY.data.source;have g:=KY.data.factor;have e:=KY.bs;clear * - a m y g e;omega
 have dji:0≤zd+zi:=by have e:=KY.data.Zd;have z:=KY.data.ABq;have bs:=KY.bs;clear * - bs e z oji;omega
 exact OpZ (WA:=WA) (NQ:=NQ) (zs:=zs) (OR:=OR) (zF:=zF) (zH:=zH) (zP:=zP) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (NN:=NN) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (Ki:=Ki) (zh:=zh) (zi:=zi) (zk:=zk) (zl:=zl) (zm:=zm) (zo:=zo) (O8:=O8) (NC:=NC) (zy:=zy) (KQ:=KQ) (LO:=LO) st
  KY.par
  non.2.2.1
  gd
  KY.g0
  KY.data.Px
  non.1
  joint.2.2.2
  tr.1
  tr.2.1
  KY.data.factor
  KY.data.Zd
  cy
  (by have p:=KY.data.source;clear * - p;omega)
  (by have p:=KY.data.ABq;clear * - p;omega)
  KY.red
  dji
  OJ.2.2
  KY.node
  oji
  non.2.1
  cg
  KY.data.polar
  non.2.2.2
  joint.1
  joint.2.2.1
  KY.data.leading
  KY.data.middle
  KY.data.factor
  KY.data.tX
  KY.data.Sk
  KY.data.AD6
  KY.data.oA
  KY.data.ADp
  (by have a:=KY.data.source;omega)
  (by have a:=KY.data.ABq;omega)
  KY.data.Zd
  KY.data.ADu
  KY.data.polar
  KY.data.AJY
  KY.g1
  KY.node
  KY.AIl
  KY.yr
  cx
  cu
  cz
  cf
  cg
  ACr
  non.2.2.2
  gd
  (OB root)
  (OC sg sz)
  down
theorem M8f {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8 WA:ℤ} {A8N Ayy:Bool}
 (KY:Cell .nq zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw)
 (AAo:AHb .nq zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:zd+2*min zg Ki≤zP)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd True)
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (ACP:zs=max 0 (-WA))
 (joint:uoL zo zl zg Ki KQ LO zR zT zP zd WA)
 (OJ:uoO za ze zi zm zo zd Ki KQ LO)
 (root:(zR-zT)%16=0)
 (sg:Ki%4=0) (sz:LO%4=0)
 (Ag7:zR-zT-(zR-zT)%32≤VW)
 (g73:0≤ABY .nq zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw)
 (MZ:0≤ufS .nq zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw)
 (Mc:0≤ufQ .nq Ayy true true zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW)
 (MP:0≤ufP .nq Ayy zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM)
 (M9:0≤ufK .nq Ayy A8N zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM OR)
 (Ls:0≤ufH .nq Ayy true zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW)
 (Mr:0≤ufL .nq Ayy true true true true zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW OR O8)
 :0≤(((((((((((((0+(10*zk))+((-3)*zl))+((-11)*zs))+(5*za))+(2*zd))+(1*zo))+((-5)*(za%2)))+(34*zi))+((-10)*zb))+(4*zP))+((-3)*zR))+(1*zH))+(4*zw)):=by
 have st:=K2 KY
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have non:=KY.nz rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have choice:LO+zR=Ki+zT∨zs=max 0 (-min (LO+zR) (Ki+zT)):=by
  have tr0:=joint.1
  unfold Tri at tr0
  clear * - tr0 ACP
  omega
 exact Rn5 (zF:=zF) (zH:=zH) (zP:=zP) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (NN:=NN) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (Ki:=Ki) (zh:=zh) (zi:=zi) (zk:=zk) (zl:=zl) (zm:=zm) (zo:=zo) (WA:=WA) (NQ:=NQ) (zs:=zs) (NC:=NC) (zw:=zw) (zy:=zy) (KQ:=KQ) (LO:=LO) st
  KY.data.leading
  KY.data.middle
  KY.data.factor
  KY.data.tX
  KY.data.Sk
  KY.data.AD6
  KY.data.oA
  KY.data.ADp
  (by have a:=KY.data.source;omega)
  (by have a:=KY.data.source;omega)
  (by have a:=KY.data.ABq;omega)
  (by have a:=KY.data.ABq;omega)
  KY.data.Px
  KY.data.Zd
  KY.data.ADu
  KY.data.polar
  KY.data.AEc
  KY.data.AJY
  KY.data.Uu
  (by have a:=KY.data.mX;omega)
  (by intro a;have e:=KY.data.AFy a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  KY.g0
  KY.g1
  KY.node
  (fun h=>KY.Ov h.1 h.2)
  KY.tp
  KY.ro
  (fun h=>KY.one h.1 h.2.1 h.2.2)
  KY.WW
  KY.AIl
  KY.yr
  KY.red
  cx
  cy
  cu
  cz
  cf
  cg
  ACr
  non.1
  non.2.1
  gd
  (AAo.1 rfl)
  (OB root)
  (OB root)
  (OB root)
  new.2.1
  new.2.2.AFb
  g73
  MZ
  Mc
  MP
  M9
  Ls
  Mr
  joint.2.2.2
  (OC sg sz)
  (by have t:=KY.data.factor;unfold ue5.BZJ;rw [show za+zh-2*zo=zy by omega];exact tr.1)
  (by have t:=KY.data.Zd;unfold ue5.CAC;rw [show zo-2*zd=zF by omega];exact tr.2.1)
  (by have t:=KY.data.factor;have u:=KY.data.Zd;unfold ue5.DdR;rw [show za+zh-2*zo=zy by omega,show zo-2*zd=zF by omega];exact tr.2.2 trivial)
  ACP
  (by unfold ue5.CSj;rw[sub_add_cancel];exact joint.1)
  joint.2.1
  (by unfold ue5.CYB;rw[sub_add_cancel,sub_add_cancel];exact joint.2.2.1)
  OJ.1
  OJ.2.1
  (by rw[sub_add_cancel];exact OJ.2.2)
theorem O5Z {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8 WA:ℤ} {A8N Ayy:Bool}
 (KY:Cell .nq zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw)
 (AAo:AHb .nq zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:zd+2*min zg Ki≤zP)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd True)
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (ACP:zs=max 0 (-WA))
 (joint:uoL zo zl zg Ki KQ LO zR zT zP zd WA)
 (OJ:uoO za ze zi zm zo zd Ki KQ LO)
 (root:(zR-zT)%16=0)
 (sg:Ki%4=0) (sz:LO%4=0)
 (Ag7:zR-zT-(zR-zT)%32≤VW)
 (g73:0≤ABY .nq zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw)
 (MZ:0≤ufS .nq zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw)
 (Mc:0≤ufQ .nq Ayy true true zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW)
 (MP:0≤ufP .nq Ayy zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM)
 (M9:0≤ufK .nq Ayy A8N zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM OR)
 (Ls:0≤ufH .nq Ayy true zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW)
 (Mr:0≤ufL .nq Ayy true true true true zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW OR O8)
 :0≤(((((((((((((((0+(16*zk))+((-5)*zl))+((-15)*zs))+(13*za))+(16*zd))+(3*zo))+((-13)*(za%2)))+(72*zi))+((-24)*zb))+(22*zP))+((-7)*zR))+(1*zH))+(10*zT))+(8*zw))+(1*OR)):=by
 have st:=K2 KY
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have non:=KY.nz rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have choice:LO+zR=Ki+zT∨zs=max 0 (-min (LO+zR) (Ki+zT)):=by
  have tr0:=joint.1
  unfold Tri at tr0
  clear * - tr0 ACP
  omega
 have oji:0≤zo+zi:=by have a:=KY.data.leading;have m:=KY.data.middle;have y:=KY.data.source;have g:=KY.data.factor;have e:=KY.bs;clear * - a m y g e;omega
 have dji:0≤zd+zi:=by have e:=KY.data.Zd;have z:=KY.data.ABq;have bs:=KY.bs;clear * - bs e z oji;omega
 exact OpY (OR:=OR) (zF:=zF) (zH:=zH) (zP:=zP) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (NN:=NN) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (Ki:=Ki) (zh:=zh) (zi:=zi) (zk:=zk) (zl:=zl) (zm:=zm) (zo:=zo) (WA:=WA) (NQ:=NQ) (zs:=zs) (NC:=NC) (zw:=zw) (zy:=zy) (KQ:=KQ) (LO:=LO) st
  AD2
  KY.ke
  KY.par
  non.2.2.1
  joint.1
  joint.2.1
  KY.data.AJY
  dji
  oji
  OJ.2.2
  AFG
  sg
  ACr
  KY.s0
  (tr.2.2 trivial)
  cf
  cg
  ACP
  KY.data.ADp
  cx
  cy
  cu
  KY.data.Uu
  KY.node
  KY.AIl
  (fun he hi hf => pair he hi zd (by have e:=KY.data.Zd;clear * - e hf;omega))
  non.2.2.2
  KY.tr
  joint.2.2.1
  KY.red
  KY.g0
  KY.data.factor
  KY.data.ADu
  (by have p:=KY.data.source;clear * - p;omega)
  cz
  KY.data.leading
  KY.data.middle
  KY.data.factor
  KY.data.tX
  KY.data.Sk
  KY.data.AD6
  KY.data.oA
  KY.data.ADp
  (by have a:=KY.data.source;omega)
  (by have a:=KY.data.source;omega)
  (by have a:=KY.data.ABq;omega)
  (by have a:=KY.data.ABq;omega)
  KY.data.Px
  KY.data.Zd
  KY.data.ADu
  KY.data.polar
  KY.data.AEc
  KY.data.AJY
  KY.data.Uu
  (by have a:=KY.data.mX;omega)
  (by intro a;have e:=KY.data.AFy a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  KY.g0
  KY.g1
  KY.node
  (fun h=>KY.Ov h.1 h.2)
  KY.tp
  KY.ro
  (fun h=>KY.one h.1 h.2.1 h.2.2)
  KY.WW
  KY.AIl
  KY.yr
  KY.red
  cx
  cy
  cu
  cz
  cf
  cg
  ACr
  non.1
  non.2.1
  gd
  (AAo.1 rfl)
  (OB root)
  (OB root)
  (OB root)
  new.2.1
  new.2.2.AFb
  g73
  MZ
  Mc
  MP
  M9
  Ls
  Mr
  joint.2.2.2
  (OC sg sz)
  (by have t:=KY.data.factor;unfold ue5.BZJ;rw [show za+zh-2*zo=zy by omega];exact tr.1)
  (by have t:=KY.data.Zd;unfold ue5.CAC;rw [show zo-2*zd=zF by omega];exact tr.2.1)
  (by have t:=KY.data.factor;have u:=KY.data.Zd;unfold ue5.DdR;rw [show za+zh-2*zo=zy by omega,show zo-2*zd=zF by omega];exact tr.2.2 trivial)
  ACP
  (by unfold ue5.CSj;rw[sub_add_cancel];exact joint.1)
  joint.2.1
  (by unfold ue5.CYB;rw[sub_add_cancel,sub_add_cancel];exact joint.2.2.1)
  OJ.1
  OJ.2.1
  (by rw[sub_add_cancel];exact OJ.2.2)
theorem Slh {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8 WA:ℤ}
 (KY:Cell .nq zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw)
 (AAo:AHb .nq zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:zd+2*min zg Ki≤zP)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd True)
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (ACP:zs=max 0 (-WA))
 (joint:uoL zo zl zg Ki KQ LO zR zT zP zd WA)
 (OJ:uoO za ze zi zm zo zd Ki KQ LO)
 (root:(zR-zT)%8=0)
 (sg:Ki%1=0) (sz:LO%1=0)
 (Ag7:zR-zT-(zR-zT)%16≤VW)
 (down:Ki-Ki%2≤O8) (con:upC 1 Ki LO O8 zR zT WA)
 :0≤(((((((0+((-1)*zl))+(1*za))+(2*zd))+((-1)*(za%2)))+(3*zi))+(2*zP))+(3*O8)):=by
 have st:=K2 KY
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have non:=KY.nz rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have choice:LO+zR=Ki+zT∨zs=max 0 (-min (LO+zR) (Ki+zT)):=by
  have tr0:=joint.1
  unfold Tri at tr0
  clear * - tr0 ACP
  omega
 exact Rn7 (zF:=zF) (zH:=zH) (zP:=zP) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zY:=zY) (NN:=NN) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (Ki:=Ki) (zh:=zh) (zi:=zi) (zl:=zl) (zm:=zm) (zo:=zo) (O8:=O8) (NC:=NC) (zy:=zy) (KQ:=KQ) st
  KY.data.leading
  KY.data.middle
  KY.data.factor
  KY.data.tX
  KY.data.Sk
  KY.data.AD6
  KY.data.ADp
  (by have a:=KY.data.source;omega)
  (by have a:=KY.data.ABq;omega)
  KY.data.Zd
  KY.data.ADu
  KY.data.polar
  KY.data.AJY
  KY.g1
  KY.node
  KY.AIl
  KY.yr
  cy
  cu
  cz
  cg
  non.2.2.2
  gd
  (OB root)
  down
theorem O5b {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8 WA:ℤ}
 (KY:Cell .nq zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw)
 (AAo:AHb .nq zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:zd+2*min zg Ki≤zP)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd True)
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (ACP:zs=max 0 (-WA))
 (joint:uoL zo zl zg Ki KQ LO zR zT zP zd WA)
 (OJ:uoO za ze zi zm zo zd Ki KQ LO)
 (root:(zR-zT)%8=0)
 (sg:Ki%1=0) (sz:LO%1=0)
 (Ag7:zR-zT-(zR-zT)%16≤VW)
 (down:Ki-Ki%2≤O8) (con:upC 1 Ki LO O8 zR zT WA)
 :0≤(((((((((0+((-1)*zl))+(1*za))+(4*zd))+((-1)*zo))+((-1)*(za%2)))+(6*zi))+(1*zP))+(1*OR))+(5*O8)):=by
 have st:=K2 KY
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have non:=KY.nz rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have choice:LO+zR=Ki+zT∨zs=max 0 (-min (LO+zR) (Ki+zT)):=by
  have tr0:=joint.1
  unfold Tri at tr0
  clear * - tr0 ACP
  omega
 have oji:0≤zo+zi:=by have a:=KY.data.leading;have m:=KY.data.middle;have y:=KY.data.source;have g:=KY.data.factor;have e:=KY.bs;clear * - a m y g e;omega
 have dji:0≤zd+zi:=by have e:=KY.data.Zd;have z:=KY.data.ABq;have bs:=KY.bs;clear * - bs e z oji;omega
 exact Opa (zX:=zX) (zk:=zk) (WA:=WA) (NQ:=NQ) (zs:=zs) (LO:=LO) (OR:=OR) (zF:=zF) (zH:=zH) (zP:=zP) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zY:=zY) (NN:=NN) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (Ki:=Ki) (zh:=zh) (zi:=zi) (zl:=zl) (zm:=zm) (zo:=zo) (O8:=O8) (NC:=NC) (zy:=zy) (KQ:=KQ) st
  AD2
  ACr
  KY.g0
  KY.data.Px
  non.1
  tr.1
  joint.1
  ACP
  KY.data.factor
  KY.data.Zd
  cx
  (by have p:=KY.data.source;clear * - p;omega)
  (by have p:=KY.data.ABq;clear * - p;omega)
  KY.data.oA
  KY.data.polar
  KY.data.Uu
  KY.data.AFy
  KY.red
  tr.2.1
  cf
  dji
  oji
  OJ.2.2
  AFG
  KY.par
  joint.2.2.2
  KY.tp
  KY.data.mX
  KY.node
  KY.WW
  non.2.1
  cg
  KY.data.AEc
  non.2.2.2
  KY.data.leading
  KY.data.middle
  KY.data.factor
  KY.data.tX
  KY.data.Sk
  KY.data.AD6
  KY.data.ADp
  (by have a:=KY.data.source;omega)
  (by have a:=KY.data.ABq;omega)
  KY.data.Zd
  KY.data.ADu
  KY.data.polar
  KY.data.AJY
  KY.g1
  KY.node
  KY.AIl
  KY.yr
  cy
  cu
  cz
  cg
  non.2.2.2
  gd
  (OB root)
  down
theorem Sli {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8 WA:ℤ}
 (KY:Cell .nq zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw)
 (AAo:AHb .nq zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:zd+2*min zg Ki≤zP)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd True)
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (ACP:zs=max 0 (-WA))
 (joint:uoL zo zl zg Ki KQ LO zR zT zP zd WA)
 (OJ:uoO za ze zi zm zo zd Ki KQ LO)
 (root:(zR-zT)%8=0)
 (sg:Ki%1=0) (sz:LO%1=0)
 (Ag7:zR-zT-(zR-zT)%16≤VW)
 (down:Ki-Ki%2≤O8) (con:upC 1 Ki LO O8 zR zT WA)
 :0≤((((((0+(1*zk))+((-1)*zl))+(3*zi))+((-1)*zR))+(1*zw))+(2*O8)):=by
 have st:=K2 KY
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have non:=KY.nz rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have choice:LO+zR=Ki+zT∨zs=max 0 (-min (LO+zR) (Ki+zT)):=by
  have tr0:=joint.1
  unfold Tri at tr0
  clear * - tr0 ACP
  omega
 exact Rn8 (zF:=zF) (zH:=zH) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (NN:=NN) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (Ki:=Ki) (zh:=zh) (zi:=zi) (zk:=zk) (zl:=zl) (zm:=zm) (zo:=zo) (NQ:=NQ) (O8:=O8) (NC:=NC) (zw:=zw) (zy:=zy) (KQ:=KQ) st
  KY.data.leading
  KY.data.middle
  KY.data.factor
  KY.data.tX
  KY.data.Sk
  KY.data.AD6
  KY.data.oA
  KY.data.ADp
  (by have a:=KY.data.source;omega)
  (by have a:=KY.data.ABq;omega)
  KY.data.Zd
  KY.data.ADu
  KY.data.polar
  KY.data.AJY
  KY.data.Uu
  (by have a:=KY.data.mX;omega)
  KY.g1
  KY.yr
  cx
  cy
  cu
  cz
  cf
  cg
  (OB root)
  down
  new.2.1
  new.2.2.AFb
theorem Slk {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8 WA:ℤ} {A8N Ayy:Bool}
 (KY:Cell .nq zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw)
 (AAo:AHb .nq zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:zd+2*min zg Ki≤zP)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd True)
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (ACP:zs=max 0 (-WA))
 (joint:uoL zo zl zg Ki KQ LO zR zT zP zd WA)
 (OJ:uoO za ze zi zm zo zd Ki KQ LO)
 (root:(zR-zT)%8=0)
 (sg:Ki%2=0) (sz:LO%2=0)
 (Ag7:zR-zT-(zR-zT)%16≤VW)
 (down:Ki-Ki%4≤O8) (con:upC 2 Ki LO O8 zR zT WA)
 (g73:0≤ABY .nq zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw)
 (MZ:0≤ufS .nq zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw)
 (Mc:0≤ufQ .nq Ayy true true zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW)
 (MP:0≤ufP .nq Ayy zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM)
 (M9:0≤ufK .nq Ayy A8N zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM OR)
 (Ls:0≤ufH .nq Ayy true zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW)
 (S0:0≤ufi .nq Ayy true true false true zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW OR O8)
 (Mr:0≤ufL .nq Ayy true true false true zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW OR O8)
 :0≤((((((((((((((0+(19*zk))+((-3)*zl))+((-25)*zs))+(8*za))+(13*zd))+(1*zo))+((-8)*(za%2)))+(84*zi))+((-17)*zb))+(15*zP))+((-3)*zR))+(4*zT))+(4*zw))+(2*VW)):=by
 have st:=K2 KY
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have non:=KY.nz rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have choice:LO+zR=Ki+zT∨zs=max 0 (-min (LO+zR) (Ki+zT)):=by
  have tr0:=joint.1
  unfold Tri at tr0
  clear * - tr0 ACP
  omega
 exact RoB (zF:=zF) (zH:=zH) (zP:=zP) (VW:=VW) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (NN:=NN) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (Ki:=Ki) (zh:=zh) (zi:=zi) (zk:=zk) (zl:=zl) (zm:=zm) (zo:=zo) (WA:=WA) (NQ:=NQ) (zs:=zs) (NC:=NC) (zw:=zw) (zy:=zy) (KQ:=KQ) (LO:=LO) st
  KY.data.leading
  KY.data.middle
  KY.data.factor
  KY.data.tX
  KY.data.Sk
  KY.data.AD6
  KY.data.oA
  KY.data.ADp
  (by have a:=KY.data.source;omega)
  (by have a:=KY.data.source;omega)
  (by have a:=KY.data.ABq;omega)
  (by have a:=KY.data.ABq;omega)
  KY.data.Px
  KY.data.Zd
  KY.data.ADu
  KY.data.polar
  KY.data.AEc
  KY.data.AJY
  KY.data.Uu
  (by have a:=KY.data.mX;omega)
  (by intro a;have e:=KY.data.AFy a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  KY.g0
  KY.g1
  KY.node
  KY.par
  KY.s0
  (fun h=>KY.Ov h.1 h.2)
  KY.tp
  KY.ro
  KY.WW
  KY.AIl
  KY.yr
  KY.red
  cx
  cy
  cu
  cz
  cf
  cg
  ACr
  non.1
  non.2.1
  non.2.2.2
  gd
  (AAo.1 rfl)
  (OB root)
  (OB root)
  Ag7
  (OC sg sz)
  (OB root)
  new.2.1
  new.2.2.AFb
  new.2.2.y₀
  new.2.2.Kl
  g73
  MZ
  Mc
  MP
  M9
  Ls
  S0
  Mr
  joint.2.2.2
  choice
  (by have t:=KY.data.factor;unfold ue5.BZJ;rw [show za+zh-2*zo=zy by omega];exact tr.1)
  (by have t:=KY.data.Zd;unfold ue5.CAC;rw [show zo-2*zd=zF by omega];exact tr.2.1)
  (by have t:=KY.data.factor;have u:=KY.data.Zd;unfold ue5.DdR;rw [show za+zh-2*zo=zy by omega,show zo-2*zd=zF by omega];exact tr.2.2 trivial)
  ACP
  (by unfold ue5.CSj;rw[sub_add_cancel];exact joint.1)
  joint.2.1
  (by unfold ue5.CYB;rw[sub_add_cancel,sub_add_cancel];exact joint.2.2.1)
  OJ.1
  (by rw[sub_add_cancel];exact OJ.2.2)
theorem Sll {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8 WA:ℤ} {A8N Ayy:Bool}
 (KY:Cell .nq zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw)
 (AAo:AHb .nq zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:zd+2*min zg Ki≤zP)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd True)
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (ACP:zs=max 0 (-WA))
 (joint:uoL zo zl zg Ki KQ LO zR zT zP zd WA)
 (OJ:uoO za ze zi zm zo zd Ki KQ LO)
 (root:(zR-zT)%8=0)
 (sg:Ki%2=0) (sz:LO%2=0)
 (Ag7:zR-zT-(zR-zT)%16≤VW)
 (down:Ki-Ki%4≤O8) (con:upC 2 Ki LO O8 zR zT WA)
 (g73:0≤ABY .nq zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw)
 (MZ:0≤ufS .nq zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw)
 (Mc:0≤ufQ .nq Ayy true true zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW)
 (MP:0≤ufP .nq Ayy zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM)
 (g77:0≤ufT .nq Ayy A8N zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM OR)
 (YT:0≤ufb .nq Ayy A8N zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM OR)
 (Ls:0≤ufH .nq Ayy true zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW)
 (Mr:0≤ufL .nq Ayy true true false true zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW OR O8)
 :0≤((((((((((((0+(2*zk))+((-1)*zl))+((-2)*zs))+(1*zd))+(1*zo))+(9*zi))+(3*zP))+((-2)*zR))+(2*zH))+(1*zT))+(2*zw))+(1*OR)):=by
 have st:=K2 KY
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have non:=KY.nz rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have choice:LO+zR=Ki+zT∨zs=max 0 (-min (LO+zR) (Ki+zT)):=by
  have tr0:=joint.1
  unfold Tri at tr0
  clear * - tr0 ACP
  omega
 exact RoC (zF:=zF) (zH:=zH) (zP:=zP) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (NN:=NN) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (OR:=OR) (zg:=zg) (Ki:=Ki) (zh:=zh) (zi:=zi) (zk:=zk) (zl:=zl) (zm:=zm) (zo:=zo) (WA:=WA) (NQ:=NQ) (zs:=zs) (NC:=NC) (zw:=zw) (zy:=zy) (KQ:=KQ) (LO:=LO) st
  (fun h=>KY.data.ALS h.1 h.2)
  KY.data.leading
  KY.data.middle
  KY.data.factor
  KY.data.tX
  KY.data.Sk
  KY.data.AD6
  KY.data.oA
  KY.data.ADp
  (by have a:=KY.data.source;omega)
  (by have a:=KY.data.source;omega)
  (by have a:=KY.data.ABq;omega)
  (by have a:=KY.data.ABq;omega)
  KY.data.Px
  KY.data.Zd
  KY.data.ADu
  KY.data.polar
  KY.data.AEc
  KY.data.AJY
  KY.data.Uu
  (by have a:=KY.data.mX;omega)
  (by intro a;have e:=KY.data.AFy a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  KY.g0
  KY.g1
  KY.node
  KY.par
  KY.s0
  KY.tp
  KY.ro
  KY.WW
  KY.AIl
  KY.yr
  KY.red
  cx
  cy
  cu
  cz
  cf
  cg
  AD2
  (fun h=>AFG h.1 h.2.1 h.2.2.1 h.2.2.2)
  ACr
  non.1
  non.2.1
  non.2.2.1
  non.2.2.2
  gd
  (AAo.1 rfl)
  (OB root)
  (OB root)
  new.2.1
  new.2.2.AFb
  new.2.2.y₀
  g73
  MZ
  Mc
  MP
  g77
  YT
  Ls
  Mr
  joint.2.2.2
  choice
  (OC sg sz)
  (OC sg sz)
  (by have t:=KY.data.factor;unfold ue5.BZJ;rw [show za+zh-2*zo=zy by omega];exact tr.1)
  (by have t:=KY.data.Zd;unfold ue5.CAC;rw [show zo-2*zd=zF by omega];exact tr.2.1)
  (by have t:=KY.data.factor;have u:=KY.data.Zd;unfold ue5.DdR;rw [show za+zh-2*zo=zy by omega,show zo-2*zd=zF by omega];exact tr.2.2 trivial)
  ACP
  (by unfold ue5.CSj;rw[sub_add_cancel];exact joint.1)
  joint.2.1
  (by unfold ue5.CYB;rw[sub_add_cancel,sub_add_cancel];exact joint.2.2.1)
  con.2.2.1
  OJ.1
  (by rw[sub_add_cancel];exact OJ.2.2)
theorem Slm {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8 WA:ℤ}
 (KY:Cell .nq zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw)
 (AAo:AHb .nq zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:zd+2*min zg Ki≤zP)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd True)
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (ACP:zs=max 0 (-WA))
 (joint:uoL zo zl zg Ki KQ LO zR zT zP zd WA)
 (OJ:uoO za ze zi zm zo zd Ki KQ LO)
 (root:(zR-zT)%8=0)
 (sg:Ki%4=0) (sz:LO%4=0)
 (Ag7:zR-zT-(zR-zT)%16≤VW)
 (down:Ki-Ki%8≤O8) (con:upC 4 Ki LO O8 zR zT WA)
 :0≤((((((((((0+(2*zk))+((-1)*zs))+(1*za))+(1*zd))+((-1)*(za%2)))+(9*zi))+((-2)*zb))+(1*zP))+(2*zT))+(1*VW)):=by
 have st:=K2 KY
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have non:=KY.nz rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have choice:LO+zR=Ki+zT∨zs=max 0 (-min (LO+zR) (Ki+zT)):=by
  have tr0:=joint.1
  unfold Tri at tr0
  clear * - tr0 ACP
  omega
 exact RoD (zF:=zF) (zH:=zH) (zP:=zP) (VW:=VW) (zQ:=zQ) (zR:=zR) (zT:=zT) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (Ki:=Ki) (zh:=zh) (zi:=zi) (zk:=zk) (zm:=zm) (zo:=zo) (NQ:=NQ) (zs:=zs) (NC:=NC) (zy:=zy) (KQ:=KQ) (LO:=LO) st
  KY.data.leading
  KY.data.middle
  KY.data.factor
  KY.data.tX
  KY.data.Sk
  KY.data.AD6
  KY.data.oA
  (by have a:=KY.data.source;omega)
  (by have a:=KY.data.source;omega)
  (by have a:=KY.data.ABq;omega)
  KY.data.Px
  KY.data.Zd
  KY.data.ADu
  KY.data.polar
  KY.data.AEc
  KY.data.AJY
  KY.data.Uu
  (by have a:=KY.data.mX;omega)
  (by intro a;have e:=KY.data.AFy a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  KY.g0
  KY.g1
  KY.node
  (fun h=>KY.Ov h.1 h.2)
  KY.AIl
  KY.yr
  (by intro h;exact pair h.1 h.2.1 (zo/2) (OB h))
  (OB root)
  Ag7
  joint.2.2.2
  (OC sg sz)
theorem O5c {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8 WA:ℤ}
 (KY:Cell .nq zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw)
 (AAo:AHb .nq zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:zd+2*min zg Ki≤zP)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd True)
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (ACP:zs=max 0 (-WA))
 (joint:uoL zo zl zg Ki KQ LO zR zT zP zd WA)
 (OJ:uoO za ze zi zm zo zd Ki KQ LO)
 (root:(zR-zT)%8=0)
 (sg:Ki%4=0) (sz:LO%4=0)
 (Ag7:zR-zT-(zR-zT)%16≤VW)
 (down:Ki-Ki%8≤O8) (con:upC 4 Ki LO O8 zR zT WA)
 :0≤(((((((((((0+(3*zk))+((-4)*zs))+(2*za))+(2*zd))+(1*zo))+((-2)*(za%2)))+(16*zi))+((-4)*zb))+(3*zP))+(2*zT))+(1*VW)):=by
 have st:=K2 KY
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have non:=KY.nz rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have choice:LO+zR=Ki+zT∨zs=max 0 (-min (LO+zR) (Ki+zT)):=by
  have tr0:=joint.1
  unfold Tri at tr0
  clear * - tr0 ACP
  omega
 have oji:0≤zo+zi:=by have a:=KY.data.leading;have m:=KY.data.middle;have y:=KY.data.source;have g:=KY.data.factor;have e:=KY.bs;clear * - a m y g e;omega
 have dji:0≤zd+zi:=by have e:=KY.data.Zd;have z:=KY.data.ABq;have bs:=KY.bs;clear * - bs e z oji;omega
 exact Opb (zU:=zU) (zX:=zX) (zY:=zY) (NN:=NN) (zl:=zl) (WA:=WA) (OR:=OR) (zF:=zF) (zH:=zH) (zP:=zP) (VW:=VW) (zQ:=zQ) (zR:=zR) (zT:=zT) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (Ki:=Ki) (zh:=zh) (zi:=zi) (zk:=zk) (zm:=zm) (zo:=zo) (NQ:=NQ) (zs:=zs) (NC:=NC) (zy:=zy) (KQ:=KQ) (LO:=LO) st
  ACr
  non.1
  tr.1
  tr.2.1
  KY.tp
  (by have p:=KY.data.ABq;clear * - p;omega)
  KY.data.AEc
  KY.red
  dji
  OJ.2.2
  non.2.2.2
  KY.ke
  KY.node
  oji
  KY.ro
  KY.AIl
  (fun he hi hf => pair he hi zd (by have e:=KY.data.Zd;clear * - e hf;omega))
  joint.2.2.2
  cg
  joint.1
  ACP
  cx
  cu
  cz
  cf
  non.2.1
  KY.data.Zd
  KY.data.polar
  KY.data.Uu
  KY.Ov
  KY.data.leading
  KY.data.middle
  KY.data.factor
  KY.data.tX
  KY.data.Sk
  KY.data.AD6
  KY.data.oA
  (by have a:=KY.data.source;omega)
  (by have a:=KY.data.source;omega)
  (by have a:=KY.data.ABq;omega)
  KY.data.Px
  KY.data.Zd
  KY.data.ADu
  KY.data.polar
  KY.data.AEc
  KY.data.AJY
  KY.data.Uu
  (by have a:=KY.data.mX;omega)
  (by intro a;have e:=KY.data.AFy a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  KY.g0
  KY.g1
  KY.node
  (fun h=>KY.Ov h.1 h.2)
  KY.AIl
  KY.yr
  (by intro h;exact pair h.1 h.2.1 (zo/2) (OB h))
  (OB root)
  Ag7
  joint.2.2.2
  (OC sg sz)
theorem M8m {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8 WA:ℤ}
 (KY:Cell .nq zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw)
 (AAo:AHb .nq zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:zd+2*min zg Ki≤zP)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd True)
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (ACP:zs=max 0 (-WA))
 (joint:uoL zo zl zg Ki KQ LO zR zT zP zd WA)
 (OJ:uoO za ze zi zm zo zd Ki KQ LO)
 (root:(zR-zT)%8=0)
 (sg:Ki%4=0) (sz:LO%4=0)
 (Ag7:zR-zT-(zR-zT)%16≤VW)
 (down:Ki-Ki%8≤O8) (con:upC 4 Ki LO O8 zR zT WA)
 (g73:0≤ABY .nq zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw)
 :0≤(((((((0+(2*zk))+((-1)*zl))+((-1)*zs))+(6*zi))+((-1)*zR))+(1*zH))+(1*zw)):=by
 have st:=K2 KY
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have non:=KY.nz rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have choice:LO+zR=Ki+zT∨zs=max 0 (-min (LO+zR) (Ki+zT)):=by
  have tr0:=joint.1
  unfold Tri at tr0
  clear * - tr0 ACP
  omega
 exact RoE (zF:=zF) (zH:=zH) (zP:=zP) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (NN:=NN) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (Ki:=Ki) (zh:=zh) (zi:=zi) (zk:=zk) (zl:=zl) (zm:=zm) (zo:=zo) (NQ:=NQ) (zs:=zs) (NC:=NC) (zw:=zw) (zy:=zy) (KQ:=KQ) (LO:=LO) st
  KY.data.leading
  KY.data.middle
  KY.data.factor
  KY.data.tX
  KY.data.Sk
  KY.data.AD6
  KY.data.oA
  KY.data.ADp
  (by have a:=KY.data.source;omega)
  (by have a:=KY.data.ABq;omega)
  KY.data.Px
  KY.data.Zd
  KY.data.ADu
  KY.data.AJY
  KY.data.Uu
  (by intro a;have e:=KY.data.AFy a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  KY.g1
  KY.node
  KY.s0
  KY.tp
  KY.yr
  cx
  cy
  cu
  cz
  cf
  cg
  (OB root)
  new.2.1
  new.2.2.AFb
  g73
  joint.2.2.2
  (OC sg sz)
theorem Slj {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8 WA:ℤ}
 (KY:Cell .nq zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw)
 (AAo:AHb .nq zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:zd+2*min zg Ki≤zP)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd True)
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (ACP:zs=max 0 (-WA))
 (joint:uoL zo zl zg Ki KQ LO zR zT zP zd WA)
 (OJ:uoO za ze zi zm zo zd Ki KQ LO)
 (root:(zR-zT)%8=0)
 (sg:Ki%8=0) (sz:LO%8=0)
 (Ag7:zR-zT-(zR-zT)%16≤VW)
 :0≤(((((((((0+(2*zk))+((-1)*zs))+(1*za))+(1*zd))+((-1)*(za%2)))+(7*zi))+(1*zP))+(2*zT))+(1*VW)):=by
 have st:=K2 KY
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have non:=KY.nz rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have choice:LO+zR=Ki+zT∨zs=max 0 (-min (LO+zR) (Ki+zT)):=by
  have tr0:=joint.1
  unfold Tri at tr0
  clear * - tr0 ACP
  omega
 exact Rn9 (zF:=zF) (zH:=zH) (zP:=zP) (VW:=VW) (zQ:=zQ) (zR:=zR) (zT:=zT) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (Ki:=Ki) (zh:=zh) (zi:=zi) (zk:=zk) (zm:=zm) (zo:=zo) (NQ:=NQ) (zs:=zs) (NC:=NC) (zy:=zy) (LO:=LO) st
  KY.data.leading
  KY.data.middle
  KY.data.factor
  KY.data.tX
  KY.data.Sk
  KY.data.AD6
  KY.data.oA
  (by have a:=KY.data.source;omega)
  (by have a:=KY.data.ABq;omega)
  KY.data.Px
  KY.data.Zd
  KY.data.ADu
  KY.data.polar
  KY.data.AEc
  KY.data.AJY
  KY.data.Uu
  (by have a:=KY.data.mX;omega)
  (by intro a;have e:=KY.data.AFy a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  KY.node
  KY.AIl
  (by intro h;exact pair h.1 h.2.1 (zo/2) (OB h))
  non.1
  non.2.1
  non.2.2.2
  (OB root)
  Ag7
  (OC sg sz)
theorem PfF {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8 WA:ℤ}
 (KY:Cell .nq zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw)
 (AAo:AHb .nq zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:zd+2*min zg Ki≤zP)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd True)
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (ACP:zs=max 0 (-WA))
 (joint:uoL zo zl zg Ki KQ LO zR zT zP zd WA)
 (OJ:uoO za ze zi zm zo zd Ki KQ LO)
 (root:(zR-zT)%8=0)
 (sg:Ki%8=0) (sz:LO%8=0)
 (Ag7:zR-zT-(zR-zT)%16≤VW)
 :0≤(((((((((((0+(6*zk))+((-1)*zl))+((-3)*zs))+(4*za))+(3*zd))+(1*zo))+((-4)*(za%2)))+(24*zi))+(5*zP))+(6*zT))+(3*VW)):=by
 have st:uev ze zi zb zH:=by
  have b:=KY.bs
  have H:=KY.h0
  have h:=KY.hc
  have e:=KY.hh
  have U:=KY.data.site
  unfold uev
  omega
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have non:=KY.nz rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have choice:LO+zR=Ki+zT∨zs=max 0 (-min (LO+zR) (Ki+zT)):=by
  have tr0:=joint.1
  unfold Tri at tr0
  clear * - tr0 ACP
  omega
 exact PfE (zF:=zF) (zH:=zH) (zP:=zP) (VW:=VW) (zQ:=zQ) (zR:=zR) (zT:=zT) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (Ki:=Ki) (zh:=zh) (zi:=zi) (zk:=zk) (zm:=zm) (zo:=zo) (NQ:=NQ) (zs:=zs) (NC:=NC) (zy:=zy) (LO:=LO) (zl:=zl) (KQ:=KQ) (zX:=zX) (zY:=zY) (zU:=zU) (NN:=NN) (WA:=WA) (OR:=OR) st OJ.2.1 gd ACr KY.yr KY.g0 KY.g1 KY.s0 tr.2.1 cf cg joint.2.1 ACP KY.data.tX KY.data.ADp cx cy cu cz OJ.1 joint.2.2.2 (tr.2.2 trivial) joint.1 joint.2.2.1 KY.data.factor tr.1 KY.tr KY.data.Zd
  KY.data.leading
  KY.data.middle
  KY.data.factor
  KY.data.tX
  KY.data.Sk
  KY.data.AD6
  KY.data.oA
  (by have a:=KY.data.source;omega)
  (by have a:=KY.data.ABq;omega)
  KY.data.Px
  KY.data.Zd
  KY.data.ADu
  KY.data.polar
  KY.data.AEc
  KY.data.AJY
  KY.data.Uu
  (by have a:=KY.data.mX;omega)
  (by intro a;have e:=KY.data.AFy a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  KY.node
  KY.AIl
  (by intro h;exact pair h.1 h.2.1 (zo/2) (OB h))
  non.1
  non.2.1
  non.2.2.2
  (OB root)
  Ag7
  (OC sg sz)
theorem M8h {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8 WA:ℤ}
 (KY:Cell .nq zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw)
 (AAo:AHb .nq zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:zd+2*min zg Ki≤zP)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd True)
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (ACP:zs=max 0 (-WA))
 (joint:uoL zo zl zg Ki KQ LO zR zT zP zd WA)
 (OJ:uoO za ze zi zm zo zd Ki KQ LO)
 (root:(zR-zT)%8=0)
 (sg:Ki%8=0) (sz:LO%8=0)
 (Ag7:zR-zT-(zR-zT)%16≤VW)
 :0≤(((((((0+(2*zk))+((-1)*zl))+((-1)*zs))+(6*zi))+((-1)*zR))+(1*zH))+(1*zw)):=by
 have st:=K2 KY
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have non:=KY.nz rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have choice:LO+zR=Ki+zT∨zs=max 0 (-min (LO+zR) (Ki+zT)):=by
  have tr0:=joint.1
  unfold Tri at tr0
  clear * - tr0 ACP
  omega
 exact RoA (zF:=zF) (zH:=zH) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (NN:=NN) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (Ki:=Ki) (zh:=zh) (zi:=zi) (zk:=zk) (zl:=zl) (zm:=zm) (zo:=zo) (NQ:=NQ) (zs:=zs) (NC:=NC) (zw:=zw) (zy:=zy) (KQ:=KQ) (LO:=LO) st
  KY.data.leading
  KY.data.middle
  KY.data.factor
  KY.data.tX
  KY.data.Sk
  KY.data.AD6
  KY.data.oA
  KY.data.ADp
  (by have a:=KY.data.source;omega)
  (by have a:=KY.data.source;omega)
  (by have a:=KY.data.ABq;omega)
  KY.data.Px
  KY.data.Zd
  KY.data.ADu
  KY.data.polar
  KY.data.AEc
  KY.data.AJY
  KY.data.Uu
  (by have a:=KY.data.mX;omega)
  (by intro a;have e:=KY.data.AFy a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  KY.g0
  KY.g1
  KY.yr
  cx
  cy
  cu
  cz
  cf
  cg
  (OB root)
  new.2.1
  new.2.2.AFb
  (OC sg sz)
theorem M8n {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8 WA:ℤ}
 (KY:Cell .nq zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw)
 (AAo:AHb .nq zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:zd+2*min zg Ki≤zP)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd True)
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (ACP:zs=max 0 (-WA))
 (joint:uoL zo zl zg Ki KQ LO zR zT zP zd WA)
 (OJ:uoO za ze zi zm zo zd Ki KQ LO)
 (root:(zR-zT)%4=0)
 (sg:Ki%1=0) (sz:LO%1=0)
 (Ag7:zR-zT-(zR-zT)%8≤VW)
 (down:Ki-Ki%2≤O8) (con:upC 1 Ki LO O8 zR zT WA)
 :0≤(((((((0+((-1)*zl))+(1*za))+(2*zd))+((-1)*(za%2)))+(3*zi))+(2*zP))+(3*O8)):=by
 have st:=K2 KY
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have non:=KY.nz rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have choice:LO+zR=Ki+zT∨zs=max 0 (-min (LO+zR) (Ki+zT)):=by
  have tr0:=joint.1
  unfold Tri at tr0
  clear * - tr0 ACP
  omega
 exact RoG (zF:=zF) (zH:=zH) (zP:=zP) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zY:=zY) (NN:=NN) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (Ki:=Ki) (zh:=zh) (zi:=zi) (zl:=zl) (zm:=zm) (zo:=zo) (O8:=O8) (NC:=NC) (zy:=zy) (KQ:=KQ) (LO:=LO) st
  KY.data.leading
  KY.data.middle
  KY.data.factor
  KY.data.tX
  KY.data.Sk
  KY.data.AD6
  KY.data.ADp
  (by have a:=KY.data.source;omega)
  (by have a:=KY.data.ABq;omega)
  (by have a:=KY.data.ABq;omega)
  KY.data.Px
  KY.data.Zd
  KY.data.ADu
  KY.data.polar
  KY.data.AJY
  KY.g1
  KY.node
  KY.AIl
  cy
  cu
  cz
  cg
  non.2.2.2
  (OB root)
  joint.2.2.2
  down
  (by have t:=KY.data.factor;unfold ue5.BZJ;rw [show za+zh-2*zo=zy by omega];exact tr.1)
theorem Ov7 {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8 WA:ℤ}
 (KY:Cell .nq zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw)
 (AAo:AHb .nq zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:zd+2*min zg Ki≤zP)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd True)
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (ACP:zs=max 0 (-WA))
 (joint:uoL zo zl zg Ki KQ LO zR zT zP zd WA)
 (OJ:uoO za ze zi zm zo zd Ki KQ LO)
 (root:(zR-zT)%1=0)
 (Ag7:zR-zT-(zR-zT)%4≤VW)
 :0≤(((((((0+(1*zk))+((-2)*zs))+(1*za))+(1*zd))+((-1)*(za%2)))+(4*zi))+(1*zP)):=by
 have st:=K2 KY
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have non:=KY.nz rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have choice:LO+zR=Ki+zT∨zs=max 0 (-min (LO+zR) (Ki+zT)):=by
  have tr0:=joint.1
  unfold Tri at tr0
  clear * - tr0 ACP
  omega
 have oji:0≤zo+zi:=by have a:=KY.data.leading;have m:=KY.data.middle;have y:=KY.data.source;have g:=KY.data.factor;have e:=KY.bs;clear * - a m y g e;omega
 have dji:0≤zd+zi:=by have e:=KY.data.Zd;have z:=KY.data.ABq;have bs:=KY.bs;clear * - bs e z oji;omega
 exact Okf (VW:=VW) (zX:=zX) (zk:=zk) (WA:=WA) (NQ:=NQ) (zs:=zs) (zw:=zw) (OR:=OR) (zF:=zF) (zH:=zH) (zP:=zP) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zY:=zY) (NN:=NN) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (Ki:=Ki) (zh:=zh) (zi:=zi) (zl:=zl) (zm:=zm) (zo:=zo) (O8:=O8) (NC:=NC) (zy:=zy) (KQ:=KQ) (LO:=LO) st
  non.1
  (AAo.1 rfl)
  tr.1
  joint.1
  joint.2.1
  joint.2.2.1
  ACP
  KY.data.factor
  cx
  KY.tp
  KY.data.oA
  KY.data.AEc
  KY.data.AJY
  KY.data.Uu
  KY.data.mX
  KY.data.AFy
  cf
  dji
  oji
  OJ.2.2
  gd
  KY.tr
  cg
  KY.data.ADp
  cz
  KY.red
  KY.node
  KY.ro
  (by have a:=KY.data.source;clear * - a;omega)
  KY.WW
  (fun he hi hf => pair he hi zd (by have e:=KY.data.Zd;clear * - e hf;omega))
  joint.2.2.2
  KY.ke
  non.2.1
  (tr.2.2 trivial)
  KY.Ov
  KY.AIl
  non.2.2.2
  KY.data.leading
  KY.data.middle
  KY.data.factor
  KY.data.tX
  KY.data.Sk
  KY.data.AD6
  KY.data.ADp
  (by have a:=KY.data.source;omega)
  (by have a:=KY.data.ABq;omega)
  (by have a:=KY.data.ABq;omega)
  KY.data.Px
  KY.data.Zd
  KY.data.ADu
  KY.data.polar
  KY.data.AJY
  KY.g1
  KY.node
  KY.AIl
  cy
  cu
  cz
  cg
  non.2.2.2
  (by omega)
  joint.2.2.2
  (by omega)
  (by have t:=KY.data.factor;unfold ue5.BZJ;rw [show za+zh-2*zo=zy by omega];exact tr.1)
theorem O5g {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8 WA:ℤ}
 (KY:Cell .nq zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw)
 (AAo:AHb .nq zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:zd+2*min zg Ki≤zP)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd True)
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (ACP:zs=max 0 (-WA))
 (joint:uoL zo zl zg Ki KQ LO zR zT zP zd WA)
 (OJ:uoO za ze zi zm zo zd Ki KQ LO)
 (root:(zR-zT)%4=0)
 (sg:Ki%1=0) (sz:LO%1=0)
 (Ag7:zR-zT-(zR-zT)%8≤VW)
 (down:Ki-Ki%2≤O8) (con:upC 1 Ki LO O8 zR zT WA)
 :0≤((((((((((0+(3*zk))+((-2)*zl))+((-2)*zs))+(10*zd))+((-2)*zo))+(20*zi))+((-6)*zb))+(6*zP))+(2*zT))+(3*O8)):=by
 have st:=K2 KY
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have non:=KY.nz rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have choice:LO+zR=Ki+zT∨zs=max 0 (-min (LO+zR) (Ki+zT)):=by
  have tr0:=joint.1
  unfold Tri at tr0
  clear * - tr0 ACP
  omega
 have oji:0≤zo+zi:=by have a:=KY.data.leading;have m:=KY.data.middle;have y:=KY.data.source;have g:=KY.data.factor;have e:=KY.bs;clear * - a m y g e;omega
 have dji:0≤zd+zi:=by have e:=KY.data.Zd;have z:=KY.data.ABq;have bs:=KY.bs;clear * - bs e z oji;omega
 exact Opc (zX:=zX) (zk:=zk) (WA:=WA) (NQ:=NQ) (zs:=zs) (OR:=OR) (zF:=zF) (zH:=zH) (zP:=zP) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zY:=zY) (NN:=NN) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (Ki:=Ki) (zh:=zh) (zi:=zi) (zl:=zl) (zm:=zm) (zo:=zo) (O8:=O8) (NC:=NC) (zy:=zy) (KQ:=KQ) (LO:=LO) st
  KY.ke
  KY.par
  ACr
  KY.yr
  KY.g0
  non.1
  tr.2.1
  cf
  cg
  joint.1
  ACP
  KY.data.factor
  cx
  cz
  KY.tp
  KY.data.oA
  KY.data.Uu
  KY.data.mX
  KY.red
  dji
  oji
  KY.ro
  (by have a:=KY.data.source;clear * - a;omega)
  OJ.2.2
  KY.tr
  joint.2.2.2
  joint.2.1
  joint.2.2.1
  KY.node
  (fun he hi hf => pair he hi zd (by have e:=KY.data.Zd;clear * - e hf;omega))
  non.2.2.1
  gd
  non.2.1
  non.2.2.2
  (tr.2.2 trivial)
  KY.data.polar
  KY.data.AEc
  KY.Ov
  KY.data.leading
  KY.data.middle
  KY.data.factor
  KY.data.tX
  KY.data.Sk
  KY.data.AD6
  KY.data.ADp
  (by have a:=KY.data.source;omega)
  (by have a:=KY.data.ABq;omega)
  (by have a:=KY.data.ABq;omega)
  KY.data.Px
  KY.data.Zd
  KY.data.ADu
  KY.data.polar
  KY.data.AJY
  KY.g1
  KY.node
  KY.AIl
  cy
  cu
  cz
  cg
  non.2.2.2
  (OB root)
  joint.2.2.2
  down
  (by have t:=KY.data.factor;unfold ue5.BZJ;rw [show za+zh-2*zo=zy by omega];exact tr.1)
theorem SmD {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8 WA:ℤ}
 (KY:Cell .nq zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw)
 (AAo:AHb .nq zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:zd+2*min zg Ki≤zP)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd True)
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (ACP:zs=max 0 (-WA))
 (joint:uoL zo zl zg Ki KQ LO zR zT zP zd WA)
 (OJ:uoO za ze zi zm zo zd Ki KQ LO)
 (root:(zR-zT)%4=0)
 (sg:Ki%2=0) (sz:LO%2=0)
 (Ag7:zR-zT-(zR-zT)%8≤VW)
 :0≤(((((((((0+(2*zk))+((-1)*zs))+(1*za))+(1*zd))+((-1)*(za%2)))+(7*zi))+(1*zP))+(2*zT))+(1*VW)):=by
 have st:=K2 KY
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have non:=KY.nz rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have choice:LO+zR=Ki+zT∨zs=max 0 (-min (LO+zR) (Ki+zT)):=by
  have tr0:=joint.1
  unfold Tri at tr0
  clear * - tr0 ACP
  omega
 exact RoF (zF:=zF) (zH:=zH) (zP:=zP) (VW:=VW) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (NN:=NN) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (Ki:=Ki) (zh:=zh) (zi:=zi) (zk:=zk) (zm:=zm) (zo:=zo) (NQ:=NQ) (zs:=zs) (NC:=NC) (zy:=zy) (KQ:=KQ) (LO:=LO) st
  KY.data.leading
  KY.data.middle
  KY.data.factor
  KY.data.tX
  KY.data.Sk
  KY.data.AD6
  KY.data.oA
  (by have a:=KY.data.source;omega)
  (by have a:=KY.data.source;omega)
  (by have a:=KY.data.ABq;omega)
  (by have a:=KY.data.ABq;omega)
  KY.data.Px
  KY.data.Zd
  KY.data.ADu
  KY.data.polar
  KY.data.AEc
  KY.data.AJY
  KY.data.Uu
  (by have a:=KY.data.mX;omega)
  (by intro a;have e:=KY.data.AFy a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  KY.g0
  KY.g1
  KY.node
  KY.tp
  KY.AIl
  KY.yr
  cx
  cu
  cz
  cf
  cg
  non.1
  non.2.1
  non.2.2.2
  (OB root)
  Ag7
  joint.2.2.2
  (OC sg sz)
theorem SmE {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8 WA:ℤ} {A8N Ayy:Bool}
 (KY:Cell .nr zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw)
 (AAo:AHb .nr zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:zd+2*min zg Ki≤zP)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd True)
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (ACP:zs=max 0 (-WA))
 (joint:uoL zo zl zg Ki KQ LO zR zT zP zd WA)
 (OJ:uoO za ze zi zm zo zd Ki KQ LO)
 (root:(zR-zT)%32=0)
 (sg:Ki%8=0) (sz:LO%8=0)
 (Ag7:zR-zT-(zR-zT)%64≤VW)
 (down:Ki-Ki%16≤O8) (con:upC 8 Ki LO O8 zR zT WA)
 (g71:0≤ABY .nr zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw)
 (Rv:0≤ue7 .nr zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw)
 (MZ:0≤ufQ .nr Ayy true true zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW)
 (Mc:0≤ufT .nr Ayy A8N zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM OR)
 (MP:0≤ufK .nr Ayy A8N zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM OR)
 (g77:0≤ufb .nr Ayy A8N zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM OR)
 (M9:0≤ufH .nr Ayy true zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW)
 (Ls:0≤ufL .nr Ayy true true true true zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW OR O8)
 :0≤(((((((((((((((0+(2*zk))+((-1)*zl))+((-3)*zs))+(1*za))+(3*zd))+(1*zo))+((-1)*(za%2)))+(8*zi))+(4*KQ))+(1*zP))+((-1)*zR))+(2*zH))+(2*zv))+(2*OR))+(2*O8)):=by
 have st:=K2 KY
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have non:=KY.nz rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have choice:LO+zR=Ki+zT∨zs=max 0 (-min (LO+zR) (Ki+zT)):=by
  have tr0:=joint.1
  unfold Tri at tr0
  clear * - tr0 ACP
  omega
 exact RoH (zF:=zF) (zH:=zH) (zP:=zP) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (NN:=NN) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (OR:=OR) (zg:=zg) (Ki:=Ki) (zh:=zh) (zi:=zi) (zk:=zk) (zl:=zl) (zm:=zm) (zo:=zo) (WA:=WA) (NQ:=NQ) (zs:=zs) (O8:=O8) (NC:=NC) (zv:=zv) (zy:=zy) (KQ:=KQ) (LO:=LO) st
  (fun h=>KY.data.ALS h.1 h.2)
  KY.data.leading
  KY.data.middle
  KY.data.factor
  KY.data.tX
  KY.data.Sk
  KY.data.AD6
  KY.data.oA
  KY.data.ADp
  (by have a:=KY.data.source;omega)
  (by have a:=KY.data.source;omega)
  (by have a:=KY.data.ABq;omega)
  (by have a:=KY.data.ABq;omega)
  KY.data.Px
  KY.data.Zd
  KY.data.ADu
  KY.data.polar
  KY.data.AEc
  KY.data.AJY
  KY.data.Uu
  (by have a:=KY.data.mX;omega)
  (by intro a;have e:=KY.data.AFy a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  KY.g0
  KY.g1
  KY.node
  KY.par
  KY.tp
  KY.ro
  KY.WW
  KY.AIl
  KY.yr
  KY.red
  cx
  cy
  cu
  cz
  cf
  cg
  AD2
  (fun h=>AFG h.1 h.2.1 h.2.2.1 h.2.2.2)
  ACr
  non.1
  non.2.1
  non.2.2.1
  non.2.2.2
  gd
  (AAo.1 rfl)
  new.2.1
  new.2.2.a
  new.2.2.b
  (pick.quo rfl)
  g71
  Rv
  MZ
  Mc
  MP
  g77
  M9
  Ls
  joint.2.2.2
  choice
  (OB root)
  (OC sg sz)
  (OC sg sz)
  down
  (by have t:=KY.data.factor;unfold ue5.BZJ;rw [show za+zh-2*zo=zy by omega];exact tr.1)
  (by have t:=KY.data.Zd;unfold ue5.CAC;rw [show zo-2*zd=zF by omega];exact tr.2.1)
  (max_le con.2.1 (by rw[ACP];exact con.2.2.2.2))
  ACP
  (by unfold ue5.CSj;rw[sub_add_cancel];exact joint.1)
  joint.2.1
  (by unfold ue5.CYB;rw[sub_add_cancel,sub_add_cancel];exact joint.2.2.1)
  con.2.2.1
  con.2.2.2.1
  OJ.1
  OJ.2.1
  (by rw[sub_add_cancel];exact OJ.2.2)
theorem M8p {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8 WA:ℤ}
 (KY:Cell .nr zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw)
 (AAo:AHb .nr zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:zd+2*min zg Ki≤zP)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd True)
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (ACP:zs=max 0 (-WA))
 (joint:uoL zo zl zg Ki KQ LO zR zT zP zd WA)
 (OJ:uoO za ze zi zm zo zd Ki KQ LO)
 (root:(zR-zT)%8=0)
 (sg:Ki%1=0) (sz:LO%1=0)
 (Ag7:zR-zT-(zR-zT)%16≤VW)
 (down:Ki-Ki%2≤O8) (con:upC 1 Ki LO O8 zR zT WA)
 :0≤((((((((((0+((-1)*zs))+(1*za))+((-1)*zd))+(2*zo))+((-1)*(za%2)))+(1*zi))+(2*KQ))+(1*zH))+(1*zv))+(3*O8)):=by
 have st:=K2 KY
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have non:=KY.nz rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have choice:LO+zR=Ki+zT∨zs=max 0 (-min (LO+zR) (Ki+zT)):=by
  have tr0:=joint.1
  unfold Tri at tr0
  clear * - tr0 ACP
  omega
 exact RoJ (zF:=zF) (zH:=zH) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (NN:=NN) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (Ki:=Ki) (zh:=zh) (zi:=zi) (zk:=zk) (zm:=zm) (zo:=zo) (NQ:=NQ) (zs:=zs) (O8:=O8) (NC:=NC) (zv:=zv) (zy:=zy) (KQ:=KQ) (LO:=LO) st
  KY.data.leading
  KY.data.middle
  KY.data.factor
  KY.data.tX
  KY.data.Sk
  KY.data.AD6
  KY.data.oA
  (by have a:=KY.data.source;omega)
  (by have a:=KY.data.ABq;omega)
  KY.data.Px
  KY.data.Zd
  KY.data.ADu
  KY.data.Uu
  (by have a:=KY.data.mX;omega)
  (by intro a;have e:=KY.data.AFy a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  KY.g1
  KY.node
  KY.WW
  KY.AIl
  KY.yr
  cx
  cu
  cz
  cf
  cg
  (OB root)
  new.2.2.a
  (pick.quo rfl)
  down
theorem LJc {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8 WA:ℤ}
 (KY:Cell .nr zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw)
 (AAo:AHb .nr zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:zd+2*min zg Ki≤zP)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd True)
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (ACP:zs=max 0 (-WA))
 (joint:uoL zo zl zg Ki KQ LO zR zT zP zd WA)
 (OJ:uoO za ze zi zm zo zd Ki KQ LO)
 (root:(zR-zT)%64=0)
 (sg:Ki%2=0) (sz:LO%2=0)
 (CM9:0≤zk-5*zs+12*zd-zo+6*zi+4*KQ+5*zP-zR+2*zH+2*zv)
 (Br9:0≤35*zk-67*zs+17*za+34*zd-zo-17*(za%2)+138*zi-21*zb+32*zP+zR+zH)
 (Ed2:0≤4*zk-zl-5*zs+za+zd+2*zo-za%2+16*zi-3*zb+zP-zR+2*(zv+2*KQ))
 :0≤(((((((((((0+(22*zk))+((-44)*zs))+(5*za))+(25*zd))+(2*zo))+((-5)*(za%2)))+(90*zi))+(26*KQ))+(15*zP))+((-2)*zR))+(13*zv)):=by
 have st:=K2 KY
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have non:=KY.nz rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have choice:LO+zR=Ki+zT∨zs=max 0 (-min (LO+zR) (Ki+zT)):=by
  have tr0:=joint.1
  unfold Tri at tr0
  clear * - tr0 ACP
  omega
 have oji:0≤zo+zi:=by have a:=KY.data.leading;have m:=KY.data.middle;have y:=KY.data.source;have g:=KY.data.factor;have e:=KY.bs;clear * - a m y g e;omega
 have dji:0≤zd+zi:=by have e:=KY.data.Zd;have z:=KY.data.ABq;have bs:=KY.bs;clear * - bs e z oji;omega
 exact OZr (zP:=zP) (zl:=zl) (WA:=WA) (OR:=OR) (zF:=zF) (zH:=zH) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (NN:=NN) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (Ki:=Ki) (zh:=zh) (zi:=zi) (zk:=zk) (zm:=zm) (zo:=zo) (NQ:=NQ) (zs:=zs) (O8:=O8) (NC:=NC) (zv:=zv) (zy:=zy) (KQ:=KQ) (LO:=LO) st
  gd
  cy
  root
  non.1
  ACr
  (AAo.1 rfl)
  joint.2.2.2
  tr.1
  tr.2.1
  (tr.2.2 trivial)
  KY.par
  non.2.2.1
  new.2.2.b
  cf
  cg
  KY.data.factor
  KY.data.Zd
  KY.data.ADp
  cx
  KY.tp
  (by have p:=KY.data.source;clear * - p;omega)
  KY.data.Uu
  KY.red
  dji
  KY.ro
  (by have a:=KY.data.ABq;clear * - a;omega)
  OJ.2.2
  non.2.2.2
  CM9
  Br9
  Ed2
  sg
  joint.1
  joint.2.1
  ACP
  KY.data.AEc
  KY.node
  oji
  new.2.1
  KY.data.ADu
  non.2.1
  KY.data.polar
  joint.2.2.1
  KY.data.tX
  KY.data.ADp
  KY.Ov
  KY.ZU.2
  KY.data.leading
  KY.data.middle
  KY.data.factor
  KY.data.tX
  KY.data.Sk
  KY.data.AD6
  KY.data.oA
  (by have a:=KY.data.source;omega)
  (by have a:=KY.data.ABq;omega)
  KY.data.Px
  KY.data.Zd
  KY.data.ADu
  KY.data.Uu
  (by have a:=KY.data.mX;omega)
  (by intro a;have e:=KY.data.AFy a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  KY.g1
  KY.node
  KY.WW
  KY.AIl
  KY.yr
  cx
  cu
  cz
  cf
  cg
  (OB root)
  new.2.2.a
  (pick.quo rfl)
  (by omega)
theorem LJb {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8 WA:ℤ}
 (KY:Cell .nr zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw)
 (AAo:AHb .nr zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:zd+2*min zg Ki≤zP)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd True)
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (ACP:zs=max 0 (-WA))
 (joint:uoL zo zl zg Ki KQ LO zR zT zP zd WA)
 (OJ:uoO za ze zi zm zo zd Ki KQ LO)
 (root:(zR-zT)%64=0)
 (sg:Ki%2=0) (sz:LO%2=0)
 (CM9:0≤zk-5*zs+12*zd-zo+6*zi+4*KQ+5*zP-zR+2*zH+2*zv)
 (Br9:0≤35*zk-67*zs+17*za+34*zd-zo-17*(za%2)+138*zi-21*zb+32*zP+zR+zH)
 :0≤((((((((((((0+(11*zk))+((-26)*zs))+(4*za))+(16*zd))+(2*zo))+((-4)*(za%2)))+(46*zi))+((-31)*zb))+(14*KQ))+(13*zP))+((-2)*zR))+(7*zv)):=by
 have st:=K2 KY
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have non:=KY.nz rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have choice:LO+zR=Ki+zT∨zs=max 0 (-min (LO+zR) (Ki+zT)):=by
  have tr0:=joint.1
  unfold Tri at tr0
  clear * - tr0 ACP
  omega
 have oji:0≤zo+zi:=by have a:=KY.data.leading;have m:=KY.data.middle;have y:=KY.data.source;have g:=KY.data.factor;have e:=KY.bs;clear * - a m y g e;omega
 have dji:0≤zd+zi:=by have e:=KY.data.Zd;have z:=KY.data.ABq;have bs:=KY.bs;clear * - bs e z oji;omega
 exact OZq (zP:=zP) (zl:=zl) (WA:=WA) (OR:=OR) (zF:=zF) (zH:=zH) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (NN:=NN) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (Ki:=Ki) (zh:=zh) (zi:=zi) (zk:=zk) (zm:=zm) (zo:=zo) (NQ:=NQ) (zs:=zs) (O8:=O8) (NC:=NC) (zv:=zv) (zy:=zy) (KQ:=KQ) (LO:=LO) st
  gd
  cy
  root
  non.1
  (AAo.1 rfl)
  tr.1
  non.2.2.1
  new.2.2.b
  joint.2.2.1
  ACP
  KY.data.Zd
  KY.data.ADp
  cx
  KY.tp
  (by have p:=KY.data.source;clear * - p;omega)
  KY.data.polar
  KY.data.AEc
  KY.red
  dji
  (by have a:=KY.data.ABq;clear * - a;omega)
  OJ.2.2
  non.2.2.2
  CM9
  Br9
  ACr
  (tr.2.2 trivial)
  joint.1
  KY.data.Uu
  KY.node
  oji
  KY.ro
  joint.2.2.2
  cf
  KY.data.tX
  sg
  non.2.1
  KY.ke
  new.2.1
  KY.data.factor
  KY.Ov
  KY.AIl
  KY.one
  KY.data.leading
  KY.data.middle
  KY.data.factor
  KY.data.tX
  KY.data.Sk
  KY.data.AD6
  KY.data.oA
  (by have a:=KY.data.source;omega)
  (by have a:=KY.data.ABq;omega)
  KY.data.Px
  KY.data.Zd
  KY.data.ADu
  KY.data.Uu
  (by have a:=KY.data.mX;omega)
  (by intro a;have e:=KY.data.AFy a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  KY.g1
  KY.node
  KY.WW
  KY.AIl
  KY.yr
  cx
  cu
  cz
  cf
  cg
  (OB root)
  new.2.2.a
  (pick.quo rfl)
  (by omega)
theorem Okk {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8 WA:ℤ}
 (KY:Cell .nr zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw)
 (AAo:AHb .nr zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:zd+2*min zg Ki≤zP)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd True)
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (ACP:zs=max 0 (-WA))
 (joint:uoL zo zl zg Ki KQ LO zR zT zP zd WA)
 (OJ:uoO za ze zi zm zo zd Ki KQ LO)
 (root:(zR-zT)%64=0)
 (sg:Ki%2=0) (sz:LO%2=0)
 (Br9:0≤35*zk-67*zs+17*za+34*zd-zo-17*(za%2)+138*zi-21*zb+32*zP+zR+zH)
 :0≤(((((((0+(1*zk))+((-2)*zs))+(1*za))+(1*zd))+((-1)*(za%2)))+(4*zi))+(1*zP)):=by
 have st:=K2 KY
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have non:=KY.nz rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have choice:LO+zR=Ki+zT∨zs=max 0 (-min (LO+zR) (Ki+zT)):=by
  have tr0:=joint.1
  unfold Tri at tr0
  clear * - tr0 ACP
  omega
 have oji:0≤zo+zi:=by have a:=KY.data.leading;have m:=KY.data.middle;have y:=KY.data.source;have g:=KY.data.factor;have e:=KY.bs;clear * - a m y g e;omega
 have dji:0≤zd+zi:=by have e:=KY.data.Zd;have z:=KY.data.ABq;have bs:=KY.bs;clear * - bs e z oji;omega
 exact OZp (zP:=zP) (zl:=zl) (WA:=WA) (OR:=OR) (zF:=zF) (zH:=zH) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (NN:=NN) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (Ki:=Ki) (zh:=zh) (zi:=zi) (zk:=zk) (zm:=zm) (zo:=zo) (NQ:=NQ) (zs:=zs) (O8:=O8) (NC:=NC) (zv:=zv) (zy:=zy) (KQ:=KQ) (LO:=LO) st
  cy
  non.1
  (AAo.1 rfl)
  joint.2.2.2
  joint.2.2.1
  ACP
  KY.data.Zd
  KY.data.ADu
  cx
  KY.tp
  KY.data.AJY
  KY.data.Uu
  dji
  (by have a:=KY.data.ABq;clear * - a;omega)
  non.2.2.2
  Br9
  cf
  joint.2.1
  KY.data.ADp
  KY.data.polar
  KY.node
  oji
  KY.WW
  OJ.2.2
  gd
  ACr
  (tr.2.2 trivial)
  KY.ke
  (fun he hi hf => pair he hi zd (by have e:=KY.data.Zd;clear * - e hf;omega))
  non.2.1
  joint.1
  KY.data.AFy
  KY.Ov
  KY.data.leading
  KY.data.middle
  KY.data.factor
  KY.data.tX
  KY.data.Sk
  KY.data.AD6
  KY.data.oA
  (by have a:=KY.data.source;omega)
  (by have a:=KY.data.ABq;omega)
  KY.data.Px
  KY.data.Zd
  KY.data.ADu
  KY.data.Uu
  (by have a:=KY.data.mX;omega)
  (by intro a;have e:=KY.data.AFy a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  KY.g1
  KY.node
  KY.WW
  KY.AIl
  KY.yr
  cx
  cu
  cz
  cf
  cg
  (OB root)
  new.2.2.a
  (pick.quo rfl)
  (by omega)
theorem LLD {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8 WA:ℤ}
 (KY:Cell .nr zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw)
 (AAo:AHb .nr zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:zd+2*min zg Ki≤zP)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd True)
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (ACP:zs=max 0 (-WA))
 (joint:uoL zo zl zg Ki KQ LO zR zT zP zd WA)
 (OJ:uoO za ze zi zm zo zd Ki KQ LO)
 (root:(zR-zT)%64=0)
 (sg:Ki%2=0) (sz:LO%2=0)
 (CM9:0≤zk-5*zs+12*zd-zo+6*zi+4*KQ+5*zP-zR+2*zH+2*zv)
 (Br9:0≤35*zk-67*zs+17*za+34*zd-zo-17*(za%2)+138*zi-21*zb+32*zP+zR+zH)
 (Ed2:0≤4*zk-zl-5*zs+za+zd+2*zo-za%2+16*zi-3*zb+zP-zR+2*(zv+2*KQ))
 :0≤(((((((((((((0+(74*zk))+((-5)*zl))+((-120)*zs))+(24*za))+(61*zd))+((-5)*zo))+((-24)*(za%2)))+(300*zi))+((-62)*zb))+(2*KQ))+(47*zP))+(1*zv))+(9*OR)):=by
 have st:=K2 KY
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have non:=KY.nz rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have choice:LO+zR=Ki+zT∨zs=max 0 (-min (LO+zR) (Ki+zT)):=by
  have tr0:=joint.1
  unfold Tri at tr0
  clear * - tr0 ACP
  omega
 have oji:0≤zo+zi:=by have a:=KY.data.leading;have m:=KY.data.middle;have y:=KY.data.source;have g:=KY.data.factor;have e:=KY.bs;clear * - a m y g e;omega
 have dji:0≤zd+zi:=by have e:=KY.data.Zd;have z:=KY.data.ABq;have bs:=KY.bs;clear * - bs e z oji;omega
 exact OgM (zP:=zP) (zl:=zl) (WA:=WA) (OR:=OR) (zF:=zF) (zH:=zH) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (NN:=NN) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (Ki:=Ki) (zh:=zh) (zi:=zi) (zk:=zk) (zm:=zm) (zo:=zo) (NQ:=NQ) (zs:=zs) (O8:=O8) (NC:=NC) (zv:=zv) (zy:=zy) (KQ:=KQ) (LO:=LO) st
  AD2
  gd
  cy
  root
  non.1
  ACr
  (AAo.1 rfl)
  joint.2.2.2
  tr.1
  tr.2.1
  KY.ke
  non.2.2.1
  new.2.2.b
  cf
  cg
  joint.1
  joint.2.1
  ACP
  KY.data.factor
  KY.data.Zd
  KY.data.ADp
  cx
  KY.tp
  (by have p:=KY.data.source;clear * - p;omega)
  KY.data.polar
  KY.data.Uu
  KY.red
  dji
  (by have a:=KY.data.ABq;clear * - a;omega)
  OJ.2.2
  non.2.2.2
  CM9
  Br9
  Ed2
  AFG
  (tr.2.2 trivial)
  KY.node
  oji
  KY.ro
  (fun he hi hf => pair he hi zd (by have e:=KY.data.Zd;clear * - e hf;omega))
  sg
  KY.data.tX
  cu
  non.2.1
  KY.data.AEc
  KY.data.AJY
  KY.Ov
  KY.one
  KY.data.leading
  KY.data.middle
  KY.data.factor
  KY.data.tX
  KY.data.Sk
  KY.data.AD6
  KY.data.oA
  (by have a:=KY.data.source;omega)
  (by have a:=KY.data.ABq;omega)
  KY.data.Px
  KY.data.Zd
  KY.data.ADu
  KY.data.Uu
  (by have a:=KY.data.mX;omega)
  (by intro a;have e:=KY.data.AFy a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  KY.g1
  KY.node
  KY.WW
  KY.AIl
  KY.yr
  cx
  cu
  cz
  cf
  cg
  (OB root)
  new.2.2.a
  (pick.quo rfl)
  (by omega)
theorem LS4 {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8 WA:ℤ}
 (KY:Cell .nr zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw)
 (AAo:AHb .nr zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:zd+2*min zg Ki≤zP)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd True)
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (ACP:zs=max 0 (-WA))
 (joint:uoL zo zl zg Ki KQ LO zR zT zP zd WA)
 (OJ:uoO za ze zi zm zo zd Ki KQ LO)
 (root:(zR-zT)%4=0)
 (Ag7:zR-zT-(zR-zT)%8≤VW)
 :0≤((((((0+(6*zk))+((-8)*zs))+(1*za))+(3*zo))+((-1)*(za%2)))+(21*zi)):=by
 have st:=K2 KY
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have non:=KY.nz rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have choice:LO+zR=Ki+zT∨zs=max 0 (-min (LO+zR) (Ki+zT)):=by
  have tr0:=joint.1
  unfold Tri at tr0
  clear * - tr0 ACP
  omega
 have oji:0≤zo+zi:=by have a:=KY.data.leading;have m:=KY.data.middle;have y:=KY.data.source;have g:=KY.data.factor;have e:=KY.bs;clear * - a m y g e;omega
 have dji:0≤zd+zi:=by have e:=KY.data.Zd;have z:=KY.data.ABq;have bs:=KY.bs;clear * - bs e z oji;omega
 exact Okh (zP:=zP) (VW:=VW) (zl:=zl) (WA:=WA) (OR:=OR) (zF:=zF) (zH:=zH) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (NN:=NN) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (Ki:=Ki) (zh:=zh) (zi:=zi) (zk:=zk) (zm:=zm) (zo:=zo) (NQ:=NQ) (zs:=zs) (O8:=O8) (NC:=NC) (zv:=zv) (zy:=zy) (KQ:=KQ) (LO:=LO) st
  cy
  tr.1
  cg
  KY.data.ADp
  cx
  KY.tp
  KY.data.polar
  KY.data.AJY
  KY.data.Uu
  KY.red
  oji
  KY.AIl
  OJ.2.2
  KY.ke
  KY.data.Zd
  KY.data.AEc
  KY.node
  dji
  KY.ro
  (fun he hi hf => pair he hi zd (by have e:=KY.data.Zd;clear * - e hf;omega))
  non.1
  cf
  joint.2.2.1
  ACP
  non.2.1
  joint.2.2.2
  KY.data.AFy
  KY.ZU.1
  KY.Ov
  KY.data.leading
  KY.data.middle
  KY.data.factor
  KY.data.tX
  KY.data.Sk
  KY.data.AD6
  KY.data.oA
  (by have a:=KY.data.source;omega)
  (by have a:=KY.data.ABq;omega)
  KY.data.Px
  KY.data.Zd
  KY.data.ADu
  KY.data.Uu
  (by have a:=KY.data.mX;omega)
  (by intro a;have e:=KY.data.AFy a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  KY.g1
  KY.node
  KY.WW
  KY.AIl
  KY.yr
  cx
  cu
  cz
  cf
  cg
  (by omega)
  new.2.2.a
  (pick.quo rfl)
  (by omega)
theorem EXr {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8 WA:ℤ}
 (KY:Cell .nr zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw)
 (AAo:AHb .nr zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:zd+2*min zg Ki≤zP)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd True)
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (ACP:zs=max 0 (-WA))
 (joint:uoL zo zl zg Ki KQ LO zR zT zP zd WA)
 (OJ:uoO za ze zi zm zo zd Ki KQ LO)
 (root:(zR-zT)%32=0)
 (sg:Ki%2=0) (sz:LO%2=0)
 (Ag7:zR-zT-(zR-zT)%64≤VW)
 :0≤((((((((((0+(1*zk))+((-5)*zs))+(12*zd))+((-1)*zo))+(6*zi))+(4*KQ))+(5*zP))+((-1)*zR))+(2*zH))+(2*zv)):=by
 have st:=K2 KY
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have non:=KY.nz rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have choice:LO+zR=Ki+zT∨zs=max 0 (-min (LO+zR) (Ki+zT)):=by
  have tr0:=joint.1
  unfold Tri at tr0
  clear * - tr0 ACP
  omega
 have oji:0≤zo+zi:=by have a:=KY.data.leading;have m:=KY.data.middle;have y:=KY.data.source;have g:=KY.data.factor;have e:=KY.bs;clear * - a m y g e;omega
 have dji:0≤zd+zi:=by have e:=KY.data.Zd;have z:=KY.data.ABq;have bs:=KY.bs;clear * - bs e z oji;omega
 exact Okg (zP:=zP) (VW:=VW) (zl:=zl) (WA:=WA) (OR:=OR) (zF:=zF) (zH:=zH) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (NN:=NN) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (Ki:=Ki) (zh:=zh) (zi:=zi) (zk:=zk) (zm:=zm) (zo:=zo) (NQ:=NQ) (zs:=zs) (O8:=O8) (NC:=NC) (zv:=zv) (zy:=zy) (KQ:=KQ) (LO:=LO) st
  cy
  root
  non.1
  (AAo.1 rfl)
  joint.2.2.2
  tr.1
  tr.2.1
  (tr.2.2 trivial)
  KY.ke
  KY.par
  new.2.1
  new.2.2.b
  KY.s0
  cf
  cg
  joint.1
  ACP
  KY.data.factor
  KY.data.Zd
  KY.data.ADp
  cx
  KY.tp
  (by have p:=KY.data.source;clear * - p;omega)
  KY.data.Uu
  KY.red
  ACr
  dji
  (by have a:=KY.data.ABq;clear * - a;omega)
  OJ.2.2
  non.2.2.2
  gd
  sg
  non.2.2.1
  cu
  KY.node
  oji
  KY.ro
  KY.AIl
  (fun he hi hf => pair he hi zd (by have e:=KY.data.Zd;clear * - e hf;omega))
  non.2.1
  KY.data.polar
  KY.data.tX
  KY.Ov
  KY.ZU.1
  KY.one
  KY.data.leading
  KY.data.middle
  KY.data.factor
  KY.data.tX
  KY.data.Sk
  KY.data.AD6
  KY.data.oA
  (by have a:=KY.data.source;omega)
  (by have a:=KY.data.ABq;omega)
  KY.data.Px
  KY.data.Zd
  KY.data.ADu
  KY.data.Uu
  (by have a:=KY.data.mX;omega)
  (by intro a;have e:=KY.data.AFy a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  KY.g1
  KY.node
  KY.WW
  KY.AIl
  KY.yr
  cx
  cu
  cz
  cf
  cg
  (OB root)
  new.2.2.a
  (pick.quo rfl)
  (by omega)
theorem O5i {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8 WA:ℤ}
 (KY:Cell .nr zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw)
 (AAo:AHb .nr zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:zd+2*min zg Ki≤zP)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd True)
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (ACP:zs=max 0 (-WA))
 (joint:uoL zo zl zg Ki KQ LO zR zT zP zd WA)
 (OJ:uoO za ze zi zm zo zd Ki KQ LO)
 (root:(zR-zT)%8=0)
 (sg:Ki%1=0) (sz:LO%1=0)
 (Ag7:zR-zT-(zR-zT)%16≤VW)
 (down:Ki-Ki%2≤O8) (con:upC 1 Ki LO O8 zR zT WA)
 :0≤(((((((((((((0+(2*zk))+((-2)*zl))+(1*za))+(8*zd))+((-2)*zo))+((-1)*(za%2)))+(17*zi))+((-6)*zb))+(1*KQ))+(3*zP))+(8*zH))+(2*zT))+(8*O8)):=by
 have st:=K2 KY
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have non:=KY.nz rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have choice:LO+zR=Ki+zT∨zs=max 0 (-min (LO+zR) (Ki+zT)):=by
  have tr0:=joint.1
  unfold Tri at tr0
  clear * - tr0 ACP
  omega
 have oji:0≤zo+zi:=by have a:=KY.data.leading;have m:=KY.data.middle;have y:=KY.data.source;have g:=KY.data.factor;have e:=KY.bs;clear * - a m y g e;omega
 have dji:0≤zd+zi:=by have e:=KY.data.Zd;have z:=KY.data.ABq;have bs:=KY.bs;clear * - bs e z oji;omega
 exact Opf (zP:=zP) (zl:=zl) (WA:=WA) (OR:=OR) (zF:=zF) (zH:=zH) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (NN:=NN) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (Ki:=Ki) (zh:=zh) (zi:=zi) (zk:=zk) (zm:=zm) (zo:=zo) (NQ:=NQ) (zs:=zs) (O8:=O8) (NC:=NC) (zv:=zv) (zy:=zy) (KQ:=KQ) (LO:=LO) st
  KY.ke
  KY.par
  gd
  ACr
  KY.g0
  non.1
  tr.1
  tr.2.1
  cg
  KY.data.factor
  KY.data.Zd
  KY.data.ADu
  KY.data.ADp
  cy
  KY.tp
  (by have p:=KY.data.source;clear * - p;omega)
  KY.red
  dji
  (by have a:=KY.data.ABq;clear * - a;omega)
  OJ.2.2
  non.2.2.2
  non.2.2.1
  joint.2.2.2
  cf
  cu
  KY.node
  KY.data.polar
  non.2.1
  KY.data.tX
  KY.data.ADp
  KY.data.Uu
  KY.Ov
  KY.data.leading
  KY.data.middle
  KY.data.factor
  KY.data.tX
  KY.data.Sk
  KY.data.AD6
  KY.data.oA
  (by have a:=KY.data.source;omega)
  (by have a:=KY.data.ABq;omega)
  KY.data.Px
  KY.data.Zd
  KY.data.ADu
  KY.data.Uu
  (by have a:=KY.data.mX;omega)
  (by intro a;have e:=KY.data.AFy a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  KY.g1
  KY.node
  KY.WW
  KY.AIl
  KY.yr
  cx
  cu
  cz
  cf
  cg
  (OB root)
  new.2.2.a
  (pick.quo rfl)
  down
theorem M8q {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8 WA:ℤ} {A8N Ayy:Bool}
 (KY:Cell .nr zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw)
 (AAo:AHb .nr zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:zd+2*min zg Ki≤zP)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd True)
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (ACP:zs=max 0 (-WA))
 (joint:uoL zo zl zg Ki KQ LO zR zT zP zd WA)
 (OJ:uoO za ze zi zm zo zd Ki KQ LO)
 (root:(zR-zT)%8=0)
 (sg:Ki%2=0) (sz:LO%2=0)
 (Ag7:zR-zT-(zR-zT)%16≤VW)
 (down:Ki-Ki%4≤O8) (con:upC 2 Ki LO O8 zR zT WA)
 (g69:0≤ABY .nr zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw)
 (Rv:0≤ufQ .nr Ayy true true zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW)
 (MZ:0≤ufK .nr Ayy A8N zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM OR)
 (MP:0≤ufH .nr Ayy true zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW)
 (M9:0≤ufL .nr Ayy true true false true zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW OR O8)
 :0≤(((((((((0+(1*zk))+((-2)*zs))+(1*za))+(1*zo))+((-1)*(za%2)))+(4*zi))+(2*KQ))+(1*zv))+(1*O8)):=by
 have st:=K2 KY
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have non:=KY.nz rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have choice:LO+zR=Ki+zT∨zs=max 0 (-min (LO+zR) (Ki+zT)):=by
  have tr0:=joint.1
  unfold Tri at tr0
  clear * - tr0 ACP
  omega
 exact RoK (zF:=zF) (zH:=zH) (zP:=zP) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (NN:=NN) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (Ki:=Ki) (zh:=zh) (zi:=zi) (zk:=zk) (zl:=zl) (zm:=zm) (zo:=zo) (WA:=WA) (NQ:=NQ) (zs:=zs) (O8:=O8) (NC:=NC) (zv:=zv) (zy:=zy) (KQ:=KQ) (LO:=LO) st
  (fun h=>KY.data.ALS h.1 h.2)
  KY.data.leading
  KY.data.middle
  KY.data.factor
  KY.data.tX
  KY.data.Sk
  KY.data.AD6
  KY.data.oA
  KY.data.ADp
  (by have a:=KY.data.source;omega)
  (by have a:=KY.data.source;omega)
  (by have a:=KY.data.ABq;omega)
  (by have a:=KY.data.ABq;omega)
  KY.data.Px
  KY.data.Zd
  KY.data.ADu
  KY.data.polar
  KY.data.AEc
  KY.data.AJY
  KY.data.Uu
  (by have a:=KY.data.mX;omega)
  (by intro a;have e:=KY.data.AFy a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  KY.g0
  KY.g1
  KY.node
  KY.s0
  KY.tp
  KY.WW
  KY.AIl
  KY.yr
  KY.red
  cx
  cy
  cu
  cz
  cf
  cg
  ACr
  non.2.1
  non.2.2.1
  non.2.2.2
  gd
  (AAo.1 rfl)
  (OB root)
  (OB root)
  (OB root)
  new.2.1
  new.2.2.a
  new.2.2.b
  (pick.quo rfl)
  g69
  Rv
  MZ
  MP
  M9
  joint.2.2.2
  (OC sg sz)
  down
  (by have t:=KY.data.factor;unfold ue5.BZJ;rw [show za+zh-2*zo=zy by omega];exact tr.1)
  (by have t:=KY.data.Zd;unfold ue5.CAC;rw [show zo-2*zd=zF by omega];exact tr.2.1)
  (by have t:=KY.data.factor;have u:=KY.data.Zd;unfold ue5.DdR;rw [show za+zh-2*zo=zy by omega,show zo-2*zd=zF by omega];exact tr.2.2 trivial)
  (max_le con.2.1 (by rw[ACP];exact con.2.2.2.2))
  ACP
  (by unfold ue5.CSj;rw[sub_add_cancel];exact joint.1)
  (by unfold ue5.CYB;rw[sub_add_cancel,sub_add_cancel];exact joint.2.2.1)
  con.2.2.1
  con.2.2.2.1
  OJ.1
  OJ.2.1
  (by rw[sub_add_cancel];exact OJ.2.2)
theorem O5j {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8 WA:ℤ} {A8N Ayy:Bool}
 (KY:Cell .nr zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw)
 (AAo:AHb .nr zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:zd+2*min zg Ki≤zP)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd True)
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (ACP:zs=max 0 (-WA))
 (joint:uoL zo zl zg Ki KQ LO zR zT zP zd WA)
 (OJ:uoO za ze zi zm zo zd Ki KQ LO)
 (root:(zR-zT)%8=0)
 (sg:Ki%2=0) (sz:LO%2=0)
 (Ag7:zR-zT-(zR-zT)%16≤VW)
 (down:Ki-Ki%4≤O8) (con:upC 2 Ki LO O8 zR zT WA)
 (g69:0≤ABY .nr zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw)
 (Rv:0≤ufQ .nr Ayy true true zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW)
 (MZ:0≤ufK .nr Ayy A8N zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM OR)
 (MP:0≤ufH .nr Ayy true zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW)
 (M9:0≤ufL .nr Ayy true true false true zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW OR O8)
 :0≤((((((((((((0+(2*zk))+((-1)*zl))+((-3)*zs))+(1*za))+(5*zd))+((-1)*(za%2)))+(8*zi))+(4*KQ))+(1*zP))+((-1)*zR))+(2*zv))+(3*O8)):=by
 have st:=K2 KY
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have non:=KY.nz rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have choice:LO+zR=Ki+zT∨zs=max 0 (-min (LO+zR) (Ki+zT)):=by
  have tr0:=joint.1
  unfold Tri at tr0
  clear * - tr0 ACP
  omega
 have oji:0≤zo+zi:=by have a:=KY.data.leading;have m:=KY.data.middle;have y:=KY.data.source;have g:=KY.data.factor;have e:=KY.bs;clear * - a m y g e;omega
 have dji:0≤zd+zi:=by have e:=KY.data.Zd;have z:=KY.data.ABq;have bs:=KY.bs;clear * - bs e z oji;omega
 exact Opg (OR:=OR) (zF:=zF) (zH:=zH) (zP:=zP) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (NN:=NN) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (Ki:=Ki) (zh:=zh) (zi:=zi) (zk:=zk) (zl:=zl) (zm:=zm) (zo:=zo) (WA:=WA) (NQ:=NQ) (zs:=zs) (O8:=O8) (NC:=NC) (zv:=zv) (zy:=zy) (KQ:=KQ) (LO:=LO) st
  KY.s0
  non.1
  joint.2.2.2
  tr.2.1
  cf
  cg
  joint.1
  ACP
  dji
  oji
  gd
  joint.2.2.1
  cy
  KY.data.AEc
  KY.node
  new.2.1
  cu
  KY.red
  KY.AIl
  KY.par
  ACr
  KY.g0
  KY.data.ADu
  KY.ke
  non.2.1
  KY.data.tX
  cz
  KY.data.ADp
  KY.Ov
  OJ.2.2
  (fun h=>KY.data.ALS h.1 h.2)
  KY.data.leading
  KY.data.middle
  KY.data.factor
  KY.data.tX
  KY.data.Sk
  KY.data.AD6
  KY.data.oA
  KY.data.ADp
  (by have a:=KY.data.source;omega)
  (by have a:=KY.data.source;omega)
  (by have a:=KY.data.ABq;omega)
  (by have a:=KY.data.ABq;omega)
  KY.data.Px
  KY.data.Zd
  KY.data.ADu
  KY.data.polar
  KY.data.AEc
  KY.data.AJY
  KY.data.Uu
  (by have a:=KY.data.mX;omega)
  (by intro a;have e:=KY.data.AFy a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  KY.g0
  KY.g1
  KY.node
  KY.s0
  KY.tp
  KY.WW
  KY.AIl
  KY.yr
  KY.red
  cx
  cy
  cu
  cz
  cf
  cg
  ACr
  non.2.1
  non.2.2.1
  non.2.2.2
  gd
  (AAo.1 rfl)
  (OB root)
  (OB root)
  (OB root)
  new.2.1
  new.2.2.a
  new.2.2.b
  (pick.quo rfl)
  g69
  Rv
  MZ
  MP
  M9
  joint.2.2.2
  (OC sg sz)
  down
  (by have t:=KY.data.factor;unfold ue5.BZJ;rw [show za+zh-2*zo=zy by omega];exact tr.1)
  (by have t:=KY.data.Zd;unfold ue5.CAC;rw [show zo-2*zd=zF by omega];exact tr.2.1)
  (by have t:=KY.data.factor;have u:=KY.data.Zd;unfold ue5.DdR;rw [show za+zh-2*zo=zy by omega,show zo-2*zd=zF by omega];exact tr.2.2 trivial)
  (max_le con.2.1 (by rw[ACP];exact con.2.2.2.2))
  ACP
  (by unfold ue5.CSj;rw[sub_add_cancel];exact joint.1)
  (by unfold ue5.CYB;rw[sub_add_cancel,sub_add_cancel];exact joint.2.2.1)
  con.2.2.1
  con.2.2.2.1
  OJ.1
  OJ.2.1
  (by rw[sub_add_cancel];exact OJ.2.2)
theorem M8o {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8 WA:ℤ}
 (KY:Cell .nr zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw)
 (AAo:AHb .nr zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:zd+2*min zg Ki≤zP)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd True)
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (ACP:zs=max 0 (-WA))
 (joint:uoL zo zl zg Ki KQ LO zR zT zP zd WA)
 (OJ:uoO za ze zi zm zo zd Ki KQ LO)
 (root:(zR-zT)%8=0)
 (sg:Ki%4=0) (sz:LO%4=0)
 (Ag7:zR-zT-(zR-zT)%16≤VW)
 :0≤((((((((((0+(2*zk))+((-1)*zs))+(1*za))+((-1)*zd))+(1*zo))+((-1)*(za%2)))+(8*zi))+(1*zP))+(2*zT))+(1*VW)):=by
 have st:=K2 KY
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have non:=KY.nz rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have choice:LO+zR=Ki+zT∨zs=max 0 (-min (LO+zR) (Ki+zT)):=by
  have tr0:=joint.1
  unfold Tri at tr0
  clear * - tr0 ACP
  omega
 exact RoI (zF:=zF) (zH:=zH) (zP:=zP) (VW:=VW) (zQ:=zQ) (zR:=zR) (zT:=zT) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (Ki:=Ki) (zh:=zh) (zi:=zi) (zk:=zk) (zm:=zm) (zo:=zo) (NQ:=NQ) (zs:=zs) (NC:=NC) (zy:=zy) (KQ:=KQ) (LO:=LO) st
  KY.data.leading
  KY.data.middle
  KY.data.factor
  KY.data.tX
  KY.data.Sk
  KY.data.AD6
  KY.data.oA
  (by have a:=KY.data.source;omega)
  (by have a:=KY.data.ABq;omega)
  KY.data.Px
  KY.data.Zd
  KY.data.ADu
  KY.data.polar
  KY.data.AEc
  KY.data.AJY
  KY.data.Uu
  (by have a:=KY.data.mX;omega)
  (by intro a;have e:=KY.data.AFy a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  KY.g0
  KY.g1
  KY.AIl
  KY.yr
  (by intro h;exact pair h.1 h.2.1 (zo/2) (OB h))
  (OB root)
  Ag7
  joint.2.2.2
  (OC sg sz)
theorem O5h {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8 WA:ℤ}
 (KY:Cell .nr zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw)
 (AAo:AHb .nr zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:zd+2*min zg Ki≤zP)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd True)
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (ACP:zs=max 0 (-WA))
 (joint:uoL zo zl zg Ki KQ LO zR zT zP zd WA)
 (OJ:uoO za ze zi zm zo zd Ki KQ LO)
 (root:(zR-zT)%8=0)
 (sg:Ki%4=0) (sz:LO%4=0)
 (Ag7:zR-zT-(zR-zT)%16≤VW)
 :0≤(((((((((((0+(5*zk))+((-5)*zs))+(3*za))+(6*zd))+((-3)*(za%2)))+(28*zi))+((-14)*zb))+(4*zP))+(1*zR))+(4*zT))+(2*VW)):=by
 have st:=K2 KY
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have non:=KY.nz rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have choice:LO+zR=Ki+zT∨zs=max 0 (-min (LO+zR) (Ki+zT)):=by
  have tr0:=joint.1
  unfold Tri at tr0
  clear * - tr0 ACP
  omega
 have oji:0≤zo+zi:=by have a:=KY.data.leading;have m:=KY.data.middle;have y:=KY.data.source;have g:=KY.data.factor;have e:=KY.bs;clear * - a m y g e;omega
 have dji:0≤zd+zi:=by have e:=KY.data.Zd;have z:=KY.data.ABq;have bs:=KY.bs;clear * - bs e z oji;omega
 exact Opd (zU:=zU) (zX:=zX) (zY:=zY) (NN:=NN) (zl:=zl) (WA:=WA) (zv:=zv) (OR:=OR) (zF:=zF) (zH:=zH) (zP:=zP) (VW:=VW) (zQ:=zQ) (zR:=zR) (zT:=zT) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (Ki:=Ki) (zh:=zh) (zi:=zi) (zk:=zk) (zm:=zm) (zo:=zo) (NQ:=NQ) (zs:=zs) (NC:=NC) (zy:=zy) (KQ:=KQ) (LO:=LO) st
  ACr
  non.1
  joint.2.2.2
  tr.1
  tr.2.1
  (tr.2.2 trivial)
  cf
  cg
  joint.1
  ACP
  KY.data.Zd
  KY.data.ADp
  cx
  cy
  cu
  cz
  KY.tp
  KY.red
  dji
  oji
  (by have a:=KY.data.ABq;clear * - a;omega)
  OJ.2.2
  non.2.2.2
  non.2.2.1
  new.2.1
  KY.data.factor
  (by have p:=KY.data.source;clear * - p;omega)
  KY.data.Uu
  KY.node
  KY.ro
  (fun he hi hf => pair he hi zd (by have e:=KY.data.Zd;clear * - e hf;omega))
  non.2.1
  KY.data.polar
  KY.data.AJY
  KY.ke
  KY.tr
  KY.Ov
  KY.one
  (AAo.1 rfl)
  KY.ZU.1
  KY.data.leading
  KY.data.middle
  KY.data.factor
  KY.data.tX
  KY.data.Sk
  KY.data.AD6
  KY.data.oA
  (by have a:=KY.data.source;omega)
  (by have a:=KY.data.ABq;omega)
  KY.data.Px
  KY.data.Zd
  KY.data.ADu
  KY.data.polar
  KY.data.AEc
  KY.data.AJY
  KY.data.Uu
  (by have a:=KY.data.mX;omega)
  (by intro a;have e:=KY.data.AFy a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  KY.g0
  KY.g1
  KY.AIl
  KY.yr
  (by intro h;exact pair h.1 h.2.1 (zo/2) (OB h))
  (OB root)
  Ag7
  joint.2.2.2
  (OC sg sz)
def AqF (even pure ABP:Bool) (PI:ARr) (g z cost R T u:ℤ):Prop:=
 if even then match PI with
 | .two=>upC 2 g z cost R T u
 | .four=>pure=true→upC 4 g z cost R T u
 | .eight=>pure=true→ABP=true→upC 8 g z cost R T u
 | .full=>True
 else upC 1 g z cost R T u
structure Buf (c:Tag) (flag active flat pure ABP even deeper top:Bool) (PI:ARr) (k l s a d o z i b yy P R H T v w MO SL ZJ sec:ℤ):Prop where
 g60:0≤ABY c k l s a d o z i b yy P R H T v w
 g61:0≤ue7 c k l s a d o z i b yy P R H T v w
 g62:0≤ufS c k l s a d o z i b yy P R H T v w
 g63:0≤ufP c flag k l s a d o z i b yy P R H T v w MO
 g64:0≤ufT c flag active k l s a d o z i b yy P R H T v w MO ZJ
 g65:0≤ufK c flag active k l s a d o z i b yy P R H T v w MO ZJ
 g66:0≤ufb c flag active k l s a d o z i b yy P R H T v w MO ZJ
 F1h:0≤ufp c flag active k l s a d o z i b yy P R H T v w MO ZJ
 Hrq:0≤ufh c flag active k l s a d o z i b yy P R H T v w MO ZJ
 g67:0≤ufH c flag flat k l s a d o z i b yy P R H T v w MO SL
 g68:0≤ufQ c flag flat pure k l s a d o z i b yy P R H T v w MO SL
 g69:0≤ufi c flag flat pure ABP even k l s a d o z i b yy P R H T v w MO SL ZJ sec
 g70:0≤ufL c flag flat pure ABP even k l s a d o z i b yy P R H T v w MO SL ZJ sec
 g71:∀ alt:Bool,0≤ufY c flag active flat pure ABP even alt deeper top PI k l s a d o z i b yy P R H T v w MO SL ZJ sec
set_option maxHeartbeats 16000000
set_option maxRecDepth 12000
theorem Oht {flag active:Bool}
 {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8 WA:ℤ}

 (KY:Cell Tag.nr zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw) (AAo:AHb Tag.nr zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (det:ulN Tag.nr flag active (zk+4*zH) zo zl za zg KQ zR zT zv zw YM)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:Tag.nr.zero=false→zd+2*min zg Ki≤zP)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd (Tag.nr.zero=false))
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (ACP:zs=max 0 (-WA))
 (joint:Tag.nr.zero=false→uoL zo zl zg Ki KQ LO zR zT zP zd WA)
 (OJ:uoO za ze zi zm zo zd Ki KQ LO)
 (deep:(Tag.nr=.nq∨Tag.nr=.nr)→uwk true true true zR zT VW)
 (Ow:true=true→if true then (zR-zT)%32=0∧(if false then (zR-zT)%64=0 else zR-zT-(zR-zT)%64≤VW) else zR-zT-(zR-zT)%32≤VW)
 (ABc:if true then (Ki-LO)%2=0∧Ki%2=0 else Ki-(Ki-LO)%2≤O8∧Ki-Ki%2≤O8)
 (site:true=true→utv .eight Ki LO O8)
 (contract:(Tag.nr=.nq∨Tag.nr=.nr)→true=true→AqF true true true .eight Ki LO O8 zR zT WA)
 (g:Buf Tag.nr flag active true true true true true false .eight zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW OR O8):0≤2*zk+(-1)*zl+(-5)*zs+1*za+9*zd+(-1)*(za%2)+13*zi+(-1)*zb+6*KQ+3*zP+(-2)*zR+1*zH+3*zv+5*O8:=by
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have non:=KY.nz rfl
 have j0:=joint rfl
 have d0:=deep (by simp)
 have sb:=contract (by simp) rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have MM:=g.g60
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at MM
 have N4:=g.g61
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at N4
 have MN:=g.g64
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at MN
 have M5:=g.g65
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at M5
 have Su:=g.g67
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at Su
 have N5:=g.g68
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at N5
 have Q1:=g.g70
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at Q1
 have Q3:=g.g71 false
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at Q3
 have Q4:=g.g71 true
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at Q4
 suffices ans:0≤((((((((((((((0+(2*zk))+((-1)*zl))+((-5)*zs))+(1*za))+(9*zd))+((-1)*(za%2)))+(13*zi))+((-1)*zb))+(6*KQ))+(3*zP))+((-2)*zR))+(1*zH))+(3*zv))+(5*O8)) by omega
 refine ubP.Trace75.AgN.MG (ze:=ze) (zi:=zi) (zz:=(za%2)) (za:=za) (zm:=zm) (zh:=zh) (zo:=zo) (zy:=zy) (VT:=NC) (zg:=zg) (zk:=zk) (zl:=zl) (zf:=zF) (LO:=LO) (zd:=zd) (zQ:=zQ) (Ki:=Ki) (zR:=zR) (NQ:=NQ) (zT:=zT) (zs:=zs) (zb:=zb) (zH:=zH) (KQ:=KQ) (zx:=zX) (zY:=zY) (zU:=zU) (zZ:=NN) (OR:=OR) (zP:=zP) (yD:=WA) (zv:=zv) (VW:=VW) (O8:=O8) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·first | exact KY.data.site | (have w0:=KY.data.site; clear * - w0; omega)
 ·first | exact KY.data.site | (have w0:=KY.data.site; clear * - w0; omega)
 ·first | exact KY.data.site | (have w0:=KY.data.site; clear * - w0; omega)
 ·first | exact KY.data.site | (have w0:=KY.data.site; clear * - w0; omega)
 ·rfl
 ·exact fun h=>KY.data.ALS h.1 h.2
 ·first | exact KY.data.leading | (have w0:=KY.data.leading; clear * - w0; omega)
 ·first | exact KY.data.middle | (have w0:=KY.data.middle; clear * - w0; omega)
 ·first | exact KY.data.factor | (have w0:=KY.data.factor; clear * - w0; omega)
 ·first | exact KY.data.tX | (have w0:=KY.data.tX; clear * - w0; omega)
 ·first | exact KY.data.Sk | (have w0:=KY.data.Sk; clear * - w0; omega)
 ·first | exact KY.data.AD6 | (have w0:=KY.data.AD6; clear * - w0; omega)
 ·first | exact KY.data.oA | (have w0:=KY.data.oA; clear * - w0; omega)
 ·first | exact KY.data.ADp | (have w0:=KY.data.ADp; clear * - w0; omega)
 ·first | exact KY.data.source | (have w0:=KY.data.source; clear * - w0; omega)
 ·first | exact KY.data.source | (have w0:=KY.data.source; clear * - w0; omega)
 ·first | exact KY.data.ABq | (have w0:=KY.data.ABq; clear * - w0; omega)
 ·first | exact KY.data.ABq | (have w0:=KY.data.ABq; clear * - w0; omega)
 ·first | exact KY.data.Px | (have w0:=KY.data.Px; clear * - w0; omega)
 ·first | exact KY.data.Zd | (have w0:=KY.data.Zd; clear * - w0; omega)
 ·first | exact KY.data.ADu | (have w0:=KY.data.ADu; clear * - w0; omega)
 ·first | exact KY.data.polar | (have w0:=KY.data.polar; clear * - w0; omega)
 ·first | exact KY.data.AEc | (have w0:=KY.data.AEc; clear * - w0; omega)
 ·first | exact KY.data.Uu | (have w0:=KY.data.Uu; clear * - w0; omega)
 ·first | exact KY.data.mX | (have w0:=KY.data.mX; clear * - w0; omega)
 ·intro t;have q:=KY.data.AFy t;clear * - q;omega
 ·first | exact KY.bs.1 | (have w0:=KY.bs.1; clear * - w0; omega)
 ·first | exact KY.bs.2 | (have w0:=KY.bs.2; clear * - w0; omega)
 ·first | exact KY.g0 | (have w0:=KY.g0; clear * - w0; omega)
 ·first | exact KY.g1 | (have w0:=KY.g1; clear * - w0; omega)
 ·first | exact KY.node | (have w0:=KY.node; clear * - w0; omega)
 ·first | exact KY.s0 | (have w0:=KY.s0; clear * - w0; omega)
 ·exact fun h=>KY.Ov h.1 h.2
 ·first | exact KY.h0 | (have w0:=KY.h0; clear * - w0; omega)
 ·first | exact KY.hc | (have w0:=KY.hc; clear * - w0; omega)
 ·first | exact KY.hh | (have w0:=KY.hh; clear * - w0; omega)
 ·first | exact KY.tp | (have w0:=KY.tp; clear * - w0; omega)
 ·first | exact KY.ro | (have w0:=KY.ro; clear * - w0; omega)
 ·first | exact KY.WW | (have w0:=KY.WW; clear * - w0; omega)
 ·first | exact KY.AIl | (have w0:=KY.AIl; clear * - w0; omega)
 ·first | exact KY.yr | (have w0:=KY.yr; clear * - w0; omega)
 ·first | exact KY.red | (have w0:=KY.red; clear * - w0; omega)
 ·first | exact cx | (have w0:=cx; clear * - w0; omega)
 ·first | exact cy | (have w0:=cy; clear * - w0; omega)
 ·first | exact cu | (have w0:=cu; clear * - w0; omega)
 ·first | exact cz | (have w0:=cz; clear * - w0; omega)
 ·first | exact cf.1 | (have w0:=cf.1; clear * - w0; omega)
 ·first | exact cf.2.1 | (have w0:=cf.2.1; clear * - w0; omega)
 ·first | exact cf.2.2 | (have w0:=cf.2.2; clear * - w0; omega)
 ·first | exact cg.1 | (have w0:=cg.1; clear * - w0; omega)
 ·first | exact cg.2.1 | (have w0:=cg.2.1; clear * - w0; omega)
 ·first | exact cg.2.2 | (have w0:=cg.2.2; clear * - w0; omega)
 ·first | exact ACr | (have w0:=ACr; clear * - w0; omega)
 ·first | exact non.1 | (have w0:=non.1; clear * - w0; omega)
 ·first | exact non.2.1 | (have w0:=non.2.1; clear * - w0; omega)
 ·first | exact non.2.2.2 | (have w0:=non.2.2.2; clear * - w0; omega)
 ·first | exact gd rfl | (have w0:=gd rfl; clear * - w0; omega)
 ·first | exact AAo.1 rfl | (have w0:=AAo.1 rfl; clear * - w0; omega)
 ·first | exact OJ.1 | (have w0:=OJ.1; clear * - w0; omega)
 ·first | exact OJ.2.1 | (have w0:=OJ.2.1; clear * - w0; omega)
 ·first | exact OJ.2.2 | (have w0:=OJ.2.2; clear * - w0; omega)
 ·first | exact tr.1.1 | (have w0:=tr.1.1; clear * - w0; omega)
 ·first | exact tr.1.2.1 | (have w0:=tr.1.2.1; clear * - w0; omega)
 ·first | exact tr.1.2.2 | (have w0:=tr.1.2.2; clear * - w0; omega)
 ·first | exact tr.2.1.1 | (have w0:=tr.2.1.1; clear * - w0; omega)
 ·first | exact tr.2.1.2.1 | (have w0:=tr.2.1.2.1; clear * - w0; omega)
 ·first | exact tr.2.1.2.2 | (have w0:=tr.2.1.2.2; clear * - w0; omega)
 ·first | exact (tr.2.2 rfl).1 | (have w0:=(tr.2.2 rfl).1; clear * - w0; omega)
 ·first | exact (tr.2.2 rfl).2.1 | (have w0:=(tr.2.2 rfl).2.1; clear * - w0; omega)
 ·first | exact (tr.2.2 rfl).2.2 | (have w0:=(tr.2.2 rfl).2.2; clear * - w0; omega)
 ·first | exact ACP | (have w0:=ACP; clear * - w0; omega)
 ·first | exact j0.1.1 | (have w0:=j0.1.1; clear * - w0; omega)
 ·first | exact j0.1.2.1 | (have w0:=j0.1.2.1; clear * - w0; omega)
 ·first | exact j0.1.2.2 | (have w0:=j0.1.2.2; clear * - w0; omega)
 ·first | exact j0.2.1.1 | (have w0:=j0.2.1.1; clear * - w0; omega)
 ·first | exact j0.2.1.2.1 | (have w0:=j0.2.1.2.1; clear * - w0; omega)
 ·first | exact j0.2.1.2.2 | (have w0:=j0.2.1.2.2; clear * - w0; omega)
 ·first | exact j0.2.2.1.1 | (have w0:=j0.2.2.1.1; clear * - w0; omega)
 ·first | exact j0.2.2.1.2.1 | (have w0:=j0.2.2.1.2.1; clear * - w0; omega)
 ·first | exact j0.2.2.1.2.2 | (have w0:=j0.2.2.1.2.2; clear * - w0; omega)
 ·first | exact j0.2.2.2.1 | (have w0:=j0.2.2.2.1; clear * - w0; omega)
 ·first | exact j0.2.2.2.2.1 | (have w0:=j0.2.2.2.2.1; clear * - w0; omega)
 ·first | exact j0.2.2.2.2.2 | (have w0:=j0.2.2.2.2.2; clear * - w0; omega)
 ·first | exact new.2.1 | (have w0:=new.2.1; clear * - w0; omega)
 ·first | exact pick.quo rfl | (have w0:=pick.quo rfl; clear * - w0; omega)
 ·first | exact new.2.2.a | (have w0:=new.2.2.a; clear * - w0; omega)
 ·first | exact new.2.2.b | (have w0:=new.2.2.b; clear * - w0; omega)
 ·clear * - d0 Ow ABc site sb ACP
  simp only [uwk,u0s,AqF,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at* <;>omega
 ·clear * - d0 Ow ABc site sb ACP
  simp only [uwk,u0s,AqF,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at* <;>omega
 ·clear * - d0 Ow ABc site sb ACP
  simp only [uwk,u0s,AqF,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at* <;>omega
 ·clear * - d0 Ow ABc site sb ACP
  simp only [uwk,u0s,AqF,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at* <;>omega
 ·clear * - d0 Ow ABc site sb ACP
  simp only [uwk,u0s,AqF,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at* <;>omega
 ·clear * - d0 Ow ABc site sb ACP
  simp only [uwk,u0s,AqF,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at* <;>omega
 ·clear * - d0 Ow ABc site sb ACP
  simp only [uwk,u0s,AqF,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at* <;>omega
 ·clear * - d0 Ow ABc site sb ACP
  simp only [uwk,u0s,AqF,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at* <;>omega
 ·first | exact MM | (have w0:=MM; clear * - w0; omega)
 ·first | exact N4 | (have w0:=N4; clear * - w0; omega)
 ·first | exact MN | (have w0:=MN; clear * - w0; omega)
 ·first | exact M5 | (have w0:=M5; clear * - w0; omega)
 ·first | exact Su | (have w0:=Su; clear * - w0; omega)
 ·first | exact N5 | (have w0:=N5; clear * - w0; omega)
 ·first | exact Q1 | (have w0:=Q1; clear * - w0; omega)
 ·first | exact Q3 | (have w0:=Q3; clear * - w0; omega)
 ·first | exact Q4 | (have w0:=Q4; clear * - w0; omega)
theorem Ohw {flag active deeper top:Bool}
 {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8 WA:ℤ}

 (KY:Cell Tag.nr zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw) (AAo:AHb Tag.nr zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (det:ulN Tag.nr flag active (zk+4*zH) zo zl za zg KQ zR zT zv zw YM)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:Tag.nr.zero=false→zd+2*min zg Ki≤zP)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd (Tag.nr.zero=false))
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (ACP:zs=max 0 (-WA))
 (joint:Tag.nr.zero=false→uoL zo zl zg Ki KQ LO zR zT zP zd WA)
 (OJ:uoO za ze zi zm zo zd Ki KQ LO)
 (deep:(Tag.nr=.nq∨Tag.nr=.nr)→uwk true true false zR zT VW)
 (Ow:false=true→if deeper then (zR-zT)%32=0∧(if top then (zR-zT)%64=0 else zR-zT-(zR-zT)%64≤VW) else zR-zT-(zR-zT)%32≤VW)
 (ABc:if true then (Ki-LO)%2=0∧Ki%2=0 else Ki-(Ki-LO)%2≤O8∧Ki-Ki%2≤O8)
 (site:true=true→utv .two Ki LO O8)
 (contract:(Tag.nr=.nq∨Tag.nr=.nr)→true=true→AqF true true false .two Ki LO O8 zR zT WA)
 (g:Buf Tag.nr flag active true true false true deeper top .two zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW OR O8):0≤1*zk+(-2)*zs+1*za+2*zd+(-1)*(za%2)+4*zi+2*KQ+1*zv+2*O8:=by
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have non:=KY.nz rfl
 have j0:=joint rfl
 have d0:=deep (by simp)
 have sb:=contract (by simp) rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have MM:=g.g60
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at MM
 have MN:=g.g64
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at MN
 have M5:=g.g65
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at M5
 have Q0:0≤ufq .nr6_s2_0 zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW OR O8:=by
   exact M8q (YM:=YM) (VW:=VW) (OR:=OR) (O8:=O8) (Ayy:=flag) (A8N:=active) KY AAo small pair (gd rfl) ACr ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ AD2 AFG ACP (joint rfl) OJ (deep (Or.inr rfl)).1.2 (site rfl).1 (site rfl).2.1 ((deep (Or.inr rfl)).2 rfl rfl) (site rfl).2.2 (contract (Or.inr rfl) rfl) g.g60 g.g68 g.g65 g.g67 g.g70
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at Q0
 have Q1:=g.g70
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at Q1
 suffices ans:0≤(((((((((0+(1*zk))+((-2)*zs))+(1*za))+(2*zd))+((-1)*(za%2)))+(4*zi))+(2*KQ))+(1*zv))+(2*O8)) by omega
 refine ubP.Trace75.AgS.MG (ze:=ze) (zi:=zi) (zz:=(za%2)) (za:=za) (zm:=zm) (zh:=zh) (zo:=zo) (zy:=zy) (VT:=NC) (zg:=zg) (zk:=zk) (zl:=zl) (zf:=zF) (LO:=LO) (zd:=zd) (zQ:=zQ) (Ki:=Ki) (zR:=zR) (NQ:=NQ) (zT:=zT) (zs:=zs) (zb:=zb) (zH:=zH) (KQ:=KQ) (zx:=zX) (zY:=zY) (zU:=zU) (zZ:=NN) (OR:=OR) (zP:=zP) (yD:=WA) (zv:=zv) (VW:=VW) (O8:=O8) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·first | exact KY.data.site | (have w0:=KY.data.site; clear * - w0; omega)
 ·first | exact KY.data.site | (have w0:=KY.data.site; clear * - w0; omega)
 ·first | exact KY.data.site | (have w0:=KY.data.site; clear * - w0; omega)
 ·first | exact KY.data.site | (have w0:=KY.data.site; clear * - w0; omega)
 ·rfl
 ·first | exact KY.data.leading | (have w0:=KY.data.leading; clear * - w0; omega)
 ·first | exact KY.data.middle | (have w0:=KY.data.middle; clear * - w0; omega)
 ·first | exact KY.data.factor | (have w0:=KY.data.factor; clear * - w0; omega)
 ·first | exact KY.data.tX | (have w0:=KY.data.tX; clear * - w0; omega)
 ·first | exact KY.data.Sk | (have w0:=KY.data.Sk; clear * - w0; omega)
 ·first | exact KY.data.AD6 | (have w0:=KY.data.AD6; clear * - w0; omega)
 ·first | exact KY.data.oA | (have w0:=KY.data.oA; clear * - w0; omega)
 ·first | exact KY.data.ADp | (have w0:=KY.data.ADp; clear * - w0; omega)
 ·first | exact KY.data.source | (have w0:=KY.data.source; clear * - w0; omega)
 ·first | exact KY.data.source | (have w0:=KY.data.source; clear * - w0; omega)
 ·first | exact KY.data.ABq | (have w0:=KY.data.ABq; clear * - w0; omega)
 ·first | exact KY.data.ABq | (have w0:=KY.data.ABq; clear * - w0; omega)
 ·first | exact KY.data.Px | (have w0:=KY.data.Px; clear * - w0; omega)
 ·first | exact KY.data.Zd | (have w0:=KY.data.Zd; clear * - w0; omega)
 ·first | exact KY.data.ADu | (have w0:=KY.data.ADu; clear * - w0; omega)
 ·first | exact KY.data.polar | (have w0:=KY.data.polar; clear * - w0; omega)
 ·first | exact KY.data.AEc | (have w0:=KY.data.AEc; clear * - w0; omega)
 ·first | exact KY.data.Uu | (have w0:=KY.data.Uu; clear * - w0; omega)
 ·first | exact KY.data.mX | (have w0:=KY.data.mX; clear * - w0; omega)
 ·intro t;have q:=KY.data.AFy t;clear * - q;omega
 ·first | exact KY.bs.1 | (have w0:=KY.bs.1; clear * - w0; omega)
 ·first | exact KY.bs.2 | (have w0:=KY.bs.2; clear * - w0; omega)
 ·first | exact KY.g0 | (have w0:=KY.g0; clear * - w0; omega)
 ·first | exact KY.g1 | (have w0:=KY.g1; clear * - w0; omega)
 ·first | exact KY.node | (have w0:=KY.node; clear * - w0; omega)
 ·first | exact KY.par | (have w0:=KY.par; clear * - w0; omega)
 ·first | exact KY.s0 | (have w0:=KY.s0; clear * - w0; omega)
 ·first | exact KY.h0 | (have w0:=KY.h0; clear * - w0; omega)
 ·first | exact KY.hc | (have w0:=KY.hc; clear * - w0; omega)
 ·first | exact KY.hh | (have w0:=KY.hh; clear * - w0; omega)
 ·first | exact KY.tp | (have w0:=KY.tp; clear * - w0; omega)
 ·first | exact KY.WW | (have w0:=KY.WW; clear * - w0; omega)
 ·first | exact KY.AIl | (have w0:=KY.AIl; clear * - w0; omega)
 ·first | exact KY.yr | (have w0:=KY.yr; clear * - w0; omega)
 ·first | exact KY.red | (have w0:=KY.red; clear * - w0; omega)
 ·first | exact cx | (have w0:=cx; clear * - w0; omega)
 ·first | exact cy | (have w0:=cy; clear * - w0; omega)
 ·first | exact cu | (have w0:=cu; clear * - w0; omega)
 ·first | exact cz | (have w0:=cz; clear * - w0; omega)
 ·first | exact cf.1 | (have w0:=cf.1; clear * - w0; omega)
 ·first | exact cf.2.1 | (have w0:=cf.2.1; clear * - w0; omega)
 ·first | exact cf.2.2 | (have w0:=cf.2.2; clear * - w0; omega)
 ·first | exact cg.1 | (have w0:=cg.1; clear * - w0; omega)
 ·first | exact cg.2.1 | (have w0:=cg.2.1; clear * - w0; omega)
 ·first | exact cg.2.2 | (have w0:=cg.2.2; clear * - w0; omega)
 ·first | exact ACr | (have w0:=ACr; clear * - w0; omega)
 ·first | exact non.1 | (have w0:=non.1; clear * - w0; omega)
 ·first | exact non.2.1 | (have w0:=non.2.1; clear * - w0; omega)
 ·first | exact non.2.2.1 | (have w0:=non.2.2.1; clear * - w0; omega)
 ·first | exact gd rfl | (have w0:=gd rfl; clear * - w0; omega)
 ·first | exact AAo.1 rfl | (have w0:=AAo.1 rfl; clear * - w0; omega)
 ·first | exact OJ.1 | (have w0:=OJ.1; clear * - w0; omega)
 ·first | exact OJ.2.2 | (have w0:=OJ.2.2; clear * - w0; omega)
 ·first | exact tr.1.1 | (have w0:=tr.1.1; clear * - w0; omega)
 ·first | exact tr.1.2.1 | (have w0:=tr.1.2.1; clear * - w0; omega)
 ·first | exact tr.2.1.1 | (have w0:=tr.2.1.1; clear * - w0; omega)
 ·first | exact tr.2.1.2.2 | (have w0:=tr.2.1.2.2; clear * - w0; omega)
 ·first | exact (tr.2.2 rfl).1 | (have w0:=(tr.2.2 rfl).1; clear * - w0; omega)
 ·first | exact ACP | (have w0:=ACP; clear * - w0; omega)
 ·first | exact j0.1.1 | (have w0:=j0.1.1; clear * - w0; omega)
 ·first | exact j0.1.2.1 | (have w0:=j0.1.2.1; clear * - w0; omega)
 ·first | exact j0.1.2.2 | (have w0:=j0.1.2.2; clear * - w0; omega)
 ·first | exact j0.2.1.1 | (have w0:=j0.2.1.1; clear * - w0; omega)
 ·first | exact j0.2.1.2.2 | (have w0:=j0.2.1.2.2; clear * - w0; omega)
 ·first | exact j0.2.2.1.2.1 | (have w0:=j0.2.2.1.2.1; clear * - w0; omega)
 ·first | exact j0.2.2.1.2.2 | (have w0:=j0.2.2.1.2.2; clear * - w0; omega)
 ·first | exact j0.2.2.2.1 | (have w0:=j0.2.2.2.1; clear * - w0; omega)
 ·first | exact j0.2.2.2.2.2 | (have w0:=j0.2.2.2.2.2; clear * - w0; omega)
 ·first | exact new.2.1 | (have w0:=new.2.1; clear * - w0; omega)
 ·first | exact pick.quo rfl | (have w0:=pick.quo rfl; clear * - w0; omega)
 ·first | exact new.2.2.a | (have w0:=new.2.2.a; clear * - w0; omega)
 ·first | exact new.2.2.b | (have w0:=new.2.2.b; clear * - w0; omega)
 ·clear * - d0 Ow ABc site sb ACP
  simp only [uwk,u0s,AqF,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at* <;>omega
 ·clear * - d0 Ow ABc site sb ACP
  simp only [uwk,u0s,AqF,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at* <;>omega
 ·clear * - d0 Ow ABc site sb ACP
  simp only [uwk,u0s,AqF,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at* <;>omega
 ·clear * - d0 Ow ABc site sb ACP
  simp only [uwk,u0s,AqF,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at* <;>omega
 ·clear * - d0 Ow ABc site sb ACP
  simp only [uwk,u0s,AqF,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at* <;>omega
 ·clear * - d0 Ow ABc site sb ACP
  simp only [uwk,u0s,AqF,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at* <;>omega
 ·first | exact MM | (have w0:=MM; clear * - w0; omega)
 ·first | exact MN | (have w0:=MN; clear * - w0; omega)
 ·first | exact M5 | (have w0:=M5; clear * - w0; omega)
 ·first | exact Q0 | (have w0:=Q0; clear * - w0; omega)
 ·first | exact Q1 | (have w0:=Q1; clear * - w0; omega)
theorem Ohk {active flat pure ABP even deeper top:Bool} {PI:ARr}
 {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8 WA:ℤ}

 (KY:Cell Tag.four zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw) (AAo:AHb Tag.four zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (det:ulN Tag.four true active (zk+4*zH) zo zl za zg KQ zR zT zv zw YM)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:Tag.four.zero=false→zd+2*min zg Ki≤zP)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd (Tag.four.zero=false))
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (ACP:zs=max 0 (-WA))
 (joint:Tag.four.zero=false→uoL zo zl zg Ki KQ LO zR zT zP zd WA)
 (OJ:uoO za ze zi zm zo zd Ki KQ LO)
 (deep:(Tag.four=.nq∨Tag.four=.nr)→uwk flat pure ABP zR zT VW)
 (Ow:ABP=true→if deeper then (zR-zT)%32=0∧(if top then (zR-zT)%64=0 else zR-zT-(zR-zT)%64≤VW) else zR-zT-(zR-zT)%32≤VW)
 (ABc:if even then (Ki-LO)%2=0∧Ki%2=0 else Ki-(Ki-LO)%2≤O8∧Ki-Ki%2≤O8)
 (site:even=true→utv PI Ki LO O8)
 (contract:(Tag.four=.nq∨Tag.four=.nr)→flat=true→AqF even pure ABP PI Ki LO O8 zR zT WA)
 (g:Buf Tag.four true active flat pure ABP even deeper top PI zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW OR O8):0≤6*zk+(-2)*zl+20*zi+(-2)*zR+2*zv+8*YM+1*za+(-3)*(za%2)+2*zH:=by
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have zer:=KY.ze rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have T7:=g.g60
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at T7
 have T8:=g.g62
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at T8
 have T9:0≤ufq .fourth0_0 zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW OR O8:=by
   exact M8j (YM:=YM) (VW:=VW) (OR:=OR) (O8:=O8) (A8N:=active) KY AAo det small pair ACr ⟨tr.1,tr.2.1,fun h=>False.elim h⟩ AD2 AFG g.g64 g.g66
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at T9
 have TH:=g.g65
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at TH
 have TR:=g.g66
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at TR
 have TT:=g.g68
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at TT
 have N8:=g.g71 false
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at N8
 have IvK:=M8Z KY AAo det
 obtain ⟨xa,ya,ua,zaa,x1,y1,u1,z1,dt⟩:=det
 have hx:xa=zX:=by omega
 have hy:ya=zY:=by omega
 have hu:ua=zU:=by omega
 have hz:zaa=NN:=by omega
 rw[hx,hy,hu,hz] at dt
 simp only [unC,ujk,if_true,if_false,Bool.false_eq_true] at dt
 suffices ans:0≤(((((((((0+(6*zk))+((-2)*zl))+(20*zi))+((-2)*zR))+(2*zv))+(8*YM))+(1*za))+((-3)*(za%2)))+(2*zH)) by omega
 refine ubP.Trace75.Af1.MG (ze:=ze) (zi:=zi) (zz:=(za%2)) (za:=za) (zm:=zm) (zh:=zh) (zo:=zo) (zy:=zy) (VT:=NC) (zg:=zg) (zk:=zk) (zl:=zl) (zf:=zF) (LO:=LO) (zd:=zd) (zQ:=zQ) (Ki:=Ki) (zR:=zR) (NQ:=NQ) (zT:=zT) (zs:=zs) (zb:=zb) (zH:=zH) (KQ:=KQ) (zx:=zX) (zY:=zY) (zU:=zU) (zZ:=NN) (OR:=OR) (zv:=zv) (YM:=YM) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·first | exact KY.data.site | (have w0:=KY.data.site; clear * - w0; omega)
 ·first | exact KY.data.site | (have w0:=KY.data.site; clear * - w0; omega)
 ·first | exact KY.data.site | (have w0:=KY.data.site; clear * - w0; omega)
 ·first | exact KY.data.site | (have w0:=KY.data.site; clear * - w0; omega)
 ·rfl
 ·exact fun h=>KY.data.ALS h.1 h.2
 ·first | exact KY.data.leading | (have w0:=KY.data.leading; clear * - w0; omega)
 ·first | exact KY.data.middle | (have w0:=KY.data.middle; clear * - w0; omega)
 ·first | exact KY.data.factor | (have w0:=KY.data.factor; clear * - w0; omega)
 ·first | exact KY.data.tX | (have w0:=KY.data.tX; clear * - w0; omega)
 ·first | exact KY.data.Sk | (have w0:=KY.data.Sk; clear * - w0; omega)
 ·first | exact KY.data.AD6 | (have w0:=KY.data.AD6; clear * - w0; omega)
 ·first | exact KY.data.oA | (have w0:=KY.data.oA; clear * - w0; omega)
 ·first | exact KY.data.ADp | (have w0:=KY.data.ADp; clear * - w0; omega)
 ·first | exact KY.data.source | (have w0:=KY.data.source; clear * - w0; omega)
 ·first | exact KY.data.source | (have w0:=KY.data.source; clear * - w0; omega)
 ·first | exact KY.data.Px | (have w0:=KY.data.Px; clear * - w0; omega)
 ·first | exact KY.data.Zd | (have w0:=KY.data.Zd; clear * - w0; omega)
 ·first | exact KY.data.ADu | (have w0:=KY.data.ADu; clear * - w0; omega)
 ·first | exact KY.data.polar | (have w0:=KY.data.polar; clear * - w0; omega)
 ·first | exact KY.data.AEc | (have w0:=KY.data.AEc; clear * - w0; omega)
 ·first | exact KY.data.Uu | (have w0:=KY.data.Uu; clear * - w0; omega)
 ·first | exact KY.data.mX | (have w0:=KY.data.mX; clear * - w0; omega)
 ·intro t;have q:=KY.data.AFy t;clear * - q;omega
 ·first | exact KY.bs.1 | (have w0:=KY.bs.1; clear * - w0; omega)
 ·first | exact KY.bs.2 | (have w0:=KY.bs.2; clear * - w0; omega)
 ·first | exact KY.g0 | (have w0:=KY.g0; clear * - w0; omega)
 ·first | exact KY.g1 | (have w0:=KY.g1; clear * - w0; omega)
 ·first | exact KY.node | (have w0:=KY.node; clear * - w0; omega)
 ·first | exact KY.par | (have w0:=KY.par; clear * - w0; omega)
 ·first | exact KY.s0 | (have w0:=KY.s0; clear * - w0; omega)
 ·first | exact KY.h0 | (have w0:=KY.h0; clear * - w0; omega)
 ·first | exact KY.tp | (have w0:=KY.tp; clear * - w0; omega)
 ·first | exact KY.ro | (have w0:=KY.ro; clear * - w0; omega)
 ·first | exact KY.WW | (have w0:=KY.WW; clear * - w0; omega)
 ·first | exact KY.red | (have w0:=KY.red; clear * - w0; omega)
 ·first | exact cx | (have w0:=cx; clear * - w0; omega)
 ·first | exact cy | (have w0:=cy; clear * - w0; omega)
 ·first | exact cu | (have w0:=cu; clear * - w0; omega)
 ·first | exact cz | (have w0:=cz; clear * - w0; omega)
 ·first | exact cf.1 | (have w0:=cf.1; clear * - w0; omega)
 ·first | exact cf.2.1 | (have w0:=cf.2.1; clear * - w0; omega)
 ·first | exact cf.2.2 | (have w0:=cf.2.2; clear * - w0; omega)
 ·first | exact cg.1 | (have w0:=cg.1; clear * - w0; omega)
 ·first | exact cg.2.1 | (have w0:=cg.2.1; clear * - w0; omega)
 ·first | exact cg.2.2 | (have w0:=cg.2.2; clear * - w0; omega)
 ·first | exact ACr | (have w0:=ACr; clear * - w0; omega)
 ·first | exact zer | (have w0:=zer; clear * - w0; omega)
 ·first | exact zer | (have w0:=zer; clear * - w0; omega)
 ·first | exact zer | (have w0:=zer; clear * - w0; omega)
 ·first | exact zer | (have w0:=zer; clear * - w0; omega)
 ·first | exact zer | (have w0:=zer; clear * - w0; omega)
 ·first | exact OJ.1 | (have w0:=OJ.1; clear * - w0; omega)
 ·first | exact tr.1.1 | (have w0:=tr.1.1; clear * - w0; omega)
 ·first | exact tr.1.2.1 | (have w0:=tr.1.2.1; clear * - w0; omega)
 ·first | exact tr.1.2.2 | (have w0:=tr.1.2.2; clear * - w0; omega)
 ·first | exact tr.2.1.2.2 | (have w0:=tr.2.1.2.2; clear * - w0; omega)
 ·have w0:=pick.yL rfl;clear * - w0;simp only [Tag.kM,AML.jJ] at w0 <;> omega
 ·have w0:=pick.yL rfl;clear * - w0;simp only [Tag.kM,AML.jJ] at w0 <;> omega
 ·have w0:=pick.yL rfl;clear * - w0;simp only [Tag.kM,AML.jJ] at w0 <;> omega
 ·have w0:=pick.yL rfl;clear * - w0;simp only [Tag.kM,AML.jJ] at w0 <;> omega
 ·have w0:=pick.yL rfl;clear * - w0;simp only [Tag.kM,AML.jJ] at w0 <;> omega
 ·have w0:=pick.yL rfl;clear * - w0;simp only [Tag.kM,AML.jJ] at w0 <;> omega
 ·first | exact dt.1 | (have w0:=dt.1; clear * - w0; omega)
 ·first | exact dt.2.1 | (have w0:=dt.2.1; clear * - w0; omega)
 ·first | exact dt.2.2.Kc | (have w0:=dt.2.2.Kc; clear * - w0; omega)
 ·first | exact dt.2.2.AFb | (have w0:=dt.2.2.AFb; clear * - w0; omega)
 ·first | exact dt.2.2.y₀ | (have w0:=dt.2.2.y₀; clear * - w0; omega)
 ·first | exact dt.2.2.Kl | (have w0:=dt.2.2.Kl; clear * - w0; omega)
 ·first | exact IvK | (have w0:=IvK; clear * - w0; omega)
 ·first | exact T7 | (have w0:=T7; clear * - w0; omega)
 ·first | exact T8 | (have w0:=T8; clear * - w0; omega)
 ·first | exact T9 | (have w0:=T9; clear * - w0; omega)
 ·first | exact TH | (have w0:=TH; clear * - w0; omega)
 ·first | exact TR | (have w0:=TR; clear * - w0; omega)
 ·first | exact TT | (have w0:=TT; clear * - w0; omega)
 ·first | exact N8 | (have w0:=N8; clear * - w0; omega)
theorem Ohx {active flat pure ABP even deeper top:Bool} {PI:ARr}
 {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8 WA:ℤ}

 (KY:Cell Tag.pa zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw) (AAo:AHb Tag.pa zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (det:ulN Tag.pa false active (zk+4*zH) zo zl za zg KQ zR zT zv zw YM)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:Tag.pa.zero=false→zd+2*min zg Ki≤zP)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd (Tag.pa.zero=false))
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (ACP:zs=max 0 (-WA))
 (joint:Tag.pa.zero=false→uoL zo zl zg Ki KQ LO zR zT zP zd WA)
 (OJ:uoO za ze zi zm zo zd Ki KQ LO)
 (deep:(Tag.pa=.nq∨Tag.pa=.nr)→uwk flat pure ABP zR zT VW)
 (Ow:ABP=true→if deeper then (zR-zT)%32=0∧(if top then (zR-zT)%64=0 else zR-zT-(zR-zT)%64≤VW) else zR-zT-(zR-zT)%32≤VW)
 (ABc:if even then (Ki-LO)%2=0∧Ki%2=0 else Ki-(Ki-LO)%2≤O8∧Ki-Ki%2≤O8)
 (site:even=true→utv PI Ki LO O8)
 (contract:(Tag.pa=.nq∨Tag.pa=.nr)→flat=true→AqF even pure ABP PI Ki LO O8 zR zT WA)
 (g:Buf Tag.pa false active flat pure ABP even deeper top PI zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW OR O8):0≤2*zk+(-1)*zs+1*za+(-1)*(za%2)+7*zi+1*zv:=by
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have zer:=KY.ze rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have T2:0≤ufq .product0_0 zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW OR O8:=by
   exact M8r (active:=active) KY det
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at T2
 have T4:=g.g69
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at T4
 obtain ⟨xa,ya,ua,zaa,x1,y1,u1,z1,dt⟩:=det
 have hx:xa=zX:=by omega
 have hy:ya=zY:=by omega
 have hu:ua=zU:=by omega
 have hz:zaa=NN:=by omega
 rw[hx,hy,hu,hz] at dt
 simp only [unC,ujk,if_true,if_false,Bool.false_eq_true] at dt
 suffices ans:0≤((((((0+(2*zk))+((-1)*zs))+(1*za))+((-1)*(za%2)))+(7*zi))+(1*zv)) by omega
 refine ubP.Trace75.AgW.MG (ze:=ze) (zi:=zi) (zz:=(za%2)) (za:=za) (zm:=zm) (zh:=zh) (zo:=zo) (zy:=zy) (VT:=NC) (zg:=zg) (zk:=zk) (zl:=zl) (zf:=zF) (LO:=LO) (zd:=zd) (zQ:=zQ) (Ki:=Ki) (zR:=zR) (NQ:=NQ) (zT:=zT) (zs:=zs) (zb:=zb) (zH:=zH) (KQ:=KQ) (zx:=zX) (zY:=zY) (zU:=zU) (zZ:=NN) (OR:=OR) (zv:=zv) (zw:=zw) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·first | exact KY.data.site | (have w0:=KY.data.site; clear * - w0; omega)
 ·first | exact KY.data.site | (have w0:=KY.data.site; clear * - w0; omega)
 ·first | exact KY.data.site | (have w0:=KY.data.site; clear * - w0; omega)
 ·first | exact KY.data.site | (have w0:=KY.data.site; clear * - w0; omega)
 ·rfl
 ·first | exact KY.data.leading | (have w0:=KY.data.leading; clear * - w0; omega)
 ·first | exact KY.data.middle | (have w0:=KY.data.middle; clear * - w0; omega)
 ·first | exact KY.data.factor | (have w0:=KY.data.factor; clear * - w0; omega)
 ·first | exact KY.data.tX | (have w0:=KY.data.tX; clear * - w0; omega)
 ·first | exact KY.data.Sk | (have w0:=KY.data.Sk; clear * - w0; omega)
 ·first | exact KY.data.AD6 | (have w0:=KY.data.AD6; clear * - w0; omega)
 ·first | exact KY.data.oA | (have w0:=KY.data.oA; clear * - w0; omega)
 ·first | exact KY.data.ADp | (have w0:=KY.data.ADp; clear * - w0; omega)
 ·first | exact KY.data.source | (have w0:=KY.data.source; clear * - w0; omega)
 ·first | exact KY.data.source | (have w0:=KY.data.source; clear * - w0; omega)
 ·first | exact KY.data.Px | (have w0:=KY.data.Px; clear * - w0; omega)
 ·first | exact KY.data.Zd | (have w0:=KY.data.Zd; clear * - w0; omega)
 ·first | exact KY.data.ADu | (have w0:=KY.data.ADu; clear * - w0; omega)
 ·first | exact KY.data.polar | (have w0:=KY.data.polar; clear * - w0; omega)
 ·first | exact KY.data.AEc | (have w0:=KY.data.AEc; clear * - w0; omega)
 ·first | exact KY.data.Uu | (have w0:=KY.data.Uu; clear * - w0; omega)
 ·first | exact KY.data.mX | (have w0:=KY.data.mX; clear * - w0; omega)
 ·intro t;have q:=KY.data.AFy t;clear * - q;omega
 ·first | exact KY.bs.1 | (have w0:=KY.bs.1; clear * - w0; omega)
 ·first | exact KY.g0 | (have w0:=KY.g0; clear * - w0; omega)
 ·first | exact KY.node | (have w0:=KY.node; clear * - w0; omega)
 ·first | exact KY.h0 | (have w0:=KY.h0; clear * - w0; omega)
 ·first | exact KY.hc | (have w0:=KY.hc; clear * - w0; omega)
 ·first | exact KY.hh | (have w0:=KY.hh; clear * - w0; omega)
 ·first | exact KY.tp | (have w0:=KY.tp; clear * - w0; omega)
 ·first | exact KY.ro | (have w0:=KY.ro; clear * - w0; omega)
 ·first | exact KY.WW | (have w0:=KY.WW; clear * - w0; omega)
 ·first | exact cx | (have w0:=cx; clear * - w0; omega)
 ·first | exact cy | (have w0:=cy; clear * - w0; omega)
 ·first | exact cu | (have w0:=cu; clear * - w0; omega)
 ·first | exact cz | (have w0:=cz; clear * - w0; omega)
 ·first | exact cf.1 | (have w0:=cf.1; clear * - w0; omega)
 ·first | exact cf.2.1 | (have w0:=cf.2.1; clear * - w0; omega)
 ·first | exact cf.2.2 | (have w0:=cf.2.2; clear * - w0; omega)
 ·first | exact cg.1 | (have w0:=cg.1; clear * - w0; omega)
 ·first | exact cg.2.2 | (have w0:=cg.2.2; clear * - w0; omega)
 ·first | exact ACr | (have w0:=ACr; clear * - w0; omega)
 ·first | exact zer | (have w0:=zer; clear * - w0; omega)
 ·first | exact zer | (have w0:=zer; clear * - w0; omega)
 ·first | exact zer | (have w0:=zer; clear * - w0; omega)
 ·first | exact zer | (have w0:=zer; clear * - w0; omega)
 ·first | exact zer | (have w0:=zer; clear * - w0; omega)
 ·first | exact (AAo.2 rfl).1 | (have w0:=(AAo.2 rfl).1; clear * - w0; omega)
 ·first | exact OJ.1 | (have w0:=OJ.1; clear * - w0; omega)
 ·first | exact tr.1.1 | (have w0:=tr.1.1; clear * - w0; omega)
 ·first | exact tr.1.2.1 | (have w0:=tr.1.2.1; clear * - w0; omega)
 ·first | exact tr.2.1.2.2 | (have w0:=tr.2.1.2.2; clear * - w0; omega)
 ·have w0:=pick.yL rfl;clear * - w0;simp only [Tag.kM,AML.jJ] at w0 <;> omega
 ·first | exact dt | (have w0:=dt; clear * - w0; omega)
 ·first | exact dt | (have w0:=dt; clear * - w0; omega)
 ·first | exact T2 | (have w0:=T2; clear * - w0; omega)
 ·first | exact T4 | (have w0:=T4; clear * - w0; omega)
theorem Ohl {flag active:Bool} {PI:ARr} (lv:utO PI)
 {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8 WA:ℤ}

 (KY:Cell Tag.nq zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw) (AAo:AHb Tag.nq zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (det:ulN Tag.nq flag active (zk+4*zH) zo zl za zg KQ zR zT zv zw YM)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:Tag.nq.zero=false→zd+2*min zg Ki≤zP)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd (Tag.nq.zero=false))
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (ACP:zs=max 0 (-WA))
 (joint:Tag.nq.zero=false→uoL zo zl zg Ki KQ LO zR zT zP zd WA)
 (OJ:uoO za ze zi zm zo zd Ki KQ LO)
 (deep:(Tag.nq=.nq∨Tag.nq=.nr)→uwk true true true zR zT VW)
 (Ow:true=true→if true then (zR-zT)%32=0∧(if false then (zR-zT)%64=0 else zR-zT-(zR-zT)%64≤VW) else zR-zT-(zR-zT)%32≤VW)
 (ABc:if true then (Ki-LO)%2=0∧Ki%2=0 else Ki-(Ki-LO)%2≤O8∧Ki-Ki%2≤O8)
 (site:true=true→utv PI Ki LO O8)
 (contract:(Tag.nq=.nq∨Tag.nq=.nr)→true=true→AqF true true true PI Ki LO O8 zR zT WA)
 (g:Buf Tag.nq flag active true true true true true false PI zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW OR O8):0≤5*zk+(-1)*zl+(-6)*zs+1*za+4*zd+(-1)*zo+(-1)*(za%2)+18*zi+2*zP:=by
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have non:=KY.nz rfl
 have j0:=joint rfl
 have d0:=deep (by simp)
 have sb:=contract (by simp) rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 suffices ans:0≤(((((((((0+(5*zk))+((-1)*zl))+((-6)*zs))+(1*za))+(4*zd))+((-1)*zo))+((-1)*(za%2)))+(18*zi))+(2*zP)) by omega
 refine ubP.Trace75.Af8.MG (ze:=ze) (zi:=zi) (zz:=(za%2)) (za:=za) (zm:=zm) (zh:=zh) (zo:=zo) (zy:=zy) (VT:=NC) (zg:=zg) (zk:=zk) (zl:=zl) (zf:=zF) (LO:=LO) (zd:=zd) (zQ:=zQ) (Ki:=Ki) (zR:=zR) (NQ:=NQ) (zT:=zT) (zs:=zs) (zb:=zb) (zH:=zH) (KQ:=KQ) (zx:=zX) (zY:=zY) (zU:=zU) (zZ:=NN) (OR:=OR) (zP:=zP) (yD:=WA) (zw:=zw) (VW:=VW) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·first | exact KY.data.site | (have w0:=KY.data.site; clear * - w0; omega)
 ·first | exact KY.data.site | (have w0:=KY.data.site; clear * - w0; omega)
 ·first | exact KY.data.site | (have w0:=KY.data.site; clear * - w0; omega)
 ·first | exact KY.data.site | (have w0:=KY.data.site; clear * - w0; omega)
 ·rfl
 ·first | exact KY.data.leading | (have w0:=KY.data.leading; clear * - w0; omega)
 ·first | exact KY.data.middle | (have w0:=KY.data.middle; clear * - w0; omega)
 ·first | exact KY.data.factor | (have w0:=KY.data.factor; clear * - w0; omega)
 ·first | exact KY.data.tX | (have w0:=KY.data.tX; clear * - w0; omega)
 ·first | exact KY.data.Sk | (have w0:=KY.data.Sk; clear * - w0; omega)
 ·first | exact KY.data.AD6 | (have w0:=KY.data.AD6; clear * - w0; omega)
 ·first | exact KY.data.oA | (have w0:=KY.data.oA; clear * - w0; omega)
 ·first | exact KY.data.ADp | (have w0:=KY.data.ADp; clear * - w0; omega)
 ·first | exact KY.data.source | (have w0:=KY.data.source; clear * - w0; omega)
 ·first | exact KY.data.source | (have w0:=KY.data.source; clear * - w0; omega)
 ·first | exact KY.data.ABq | (have w0:=KY.data.ABq; clear * - w0; omega)
 ·first | exact KY.data.ABq | (have w0:=KY.data.ABq; clear * - w0; omega)
 ·first | exact KY.data.Px | (have w0:=KY.data.Px; clear * - w0; omega)
 ·first | exact KY.data.Zd | (have w0:=KY.data.Zd; clear * - w0; omega)
 ·first | exact KY.data.ADu | (have w0:=KY.data.ADu; clear * - w0; omega)
 ·first | exact KY.data.polar | (have w0:=KY.data.polar; clear * - w0; omega)
 ·first | exact KY.data.AEc | (have w0:=KY.data.AEc; clear * - w0; omega)
 ·first | exact KY.data.Uu | (have w0:=KY.data.Uu; clear * - w0; omega)
 ·first | exact KY.data.mX | (have w0:=KY.data.mX; clear * - w0; omega)
 ·intro t;have q:=KY.data.AFy t;clear * - q;omega
 ·first | exact KY.bs.1 | (have w0:=KY.bs.1; clear * - w0; omega)
 ·first | exact KY.g0 | (have w0:=KY.g0; clear * - w0; omega)
 ·first | exact KY.g1 | (have w0:=KY.g1; clear * - w0; omega)
 ·first | exact KY.node | (have w0:=KY.node; clear * - w0; omega)
 ·first | exact KY.par | (have w0:=KY.par; clear * - w0; omega)
 ·first | exact KY.h0 | (have w0:=KY.h0; clear * - w0; omega)
 ·first | exact KY.hc | (have w0:=KY.hc; clear * - w0; omega)
 ·first | exact KY.hh | (have w0:=KY.hh; clear * - w0; omega)
 ·first | exact KY.tp | (have w0:=KY.tp; clear * - w0; omega)
 ·first | exact KY.ro | (have w0:=KY.ro; clear * - w0; omega)
 ·first | exact KY.WW | (have w0:=KY.WW; clear * - w0; omega)
 ·first | exact KY.AIl | (have w0:=KY.AIl; clear * - w0; omega)
 ·first | exact KY.yr | (have w0:=KY.yr; clear * - w0; omega)
 ·first | exact KY.red | (have w0:=KY.red; clear * - w0; omega)
 ·first | exact cx | (have w0:=cx; clear * - w0; omega)
 ·first | exact cy | (have w0:=cy; clear * - w0; omega)
 ·first | exact cu | (have w0:=cu; clear * - w0; omega)
 ·first | exact cz | (have w0:=cz; clear * - w0; omega)
 ·first | exact cf.1 | (have w0:=cf.1; clear * - w0; omega)
 ·first | exact cf.2.1 | (have w0:=cf.2.1; clear * - w0; omega)
 ·first | exact cf.2.2 | (have w0:=cf.2.2; clear * - w0; omega)
 ·first | exact cg.1 | (have w0:=cg.1; clear * - w0; omega)
 ·first | exact cg.2.1 | (have w0:=cg.2.1; clear * - w0; omega)
 ·first | exact cg.2.2 | (have w0:=cg.2.2; clear * - w0; omega)
 ·first | exact ACr | (have w0:=ACr; clear * - w0; omega)
 ·first | exact non.1 | (have w0:=non.1; clear * - w0; omega)
 ·first | exact non.2.1 | (have w0:=non.2.1; clear * - w0; omega)
 ·first | exact non.2.2.2 | (have w0:=non.2.2.2; clear * - w0; omega)
 ·first | exact gd rfl | (have w0:=gd rfl; clear * - w0; omega)
 ·first | exact AAo.1 rfl | (have w0:=AAo.1 rfl; clear * - w0; omega)
 ·intro h;exact pair h.1 h.2.1 (zo/2) (by omega)
 ·first | exact OJ.1 | (have w0:=OJ.1; clear * - w0; omega)
 ·first | exact OJ.2.2 | (have w0:=OJ.2.2; clear * - w0; omega)
 ·first | exact tr.1.1 | (have w0:=tr.1.1; clear * - w0; omega)
 ·first | exact tr.1.2.1 | (have w0:=tr.1.2.1; clear * - w0; omega)
 ·first | exact tr.1.2.2 | (have w0:=tr.1.2.2; clear * - w0; omega)
 ·first | exact tr.2.1.1 | (have w0:=tr.2.1.1; clear * - w0; omega)
 ·first | exact tr.2.1.2.1 | (have w0:=tr.2.1.2.1; clear * - w0; omega)
 ·first | exact tr.2.1.2.2 | (have w0:=tr.2.1.2.2; clear * - w0; omega)
 ·first | exact (tr.2.2 rfl).1 | (have w0:=(tr.2.2 rfl).1; clear * - w0; omega)
 ·first | exact (tr.2.2 rfl).2.1 | (have w0:=(tr.2.2 rfl).2.1; clear * - w0; omega)
 ·first | exact (tr.2.2 rfl).2.2 | (have w0:=(tr.2.2 rfl).2.2; clear * - w0; omega)
 ·first | exact ACP | (have w0:=ACP; clear * - w0; omega)
 ·first | exact j0.1.1 | (have w0:=j0.1.1; clear * - w0; omega)
 ·first | exact j0.1.2.1 | (have w0:=j0.1.2.1; clear * - w0; omega)
 ·first | exact j0.1.2.2 | (have w0:=j0.1.2.2; clear * - w0; omega)
 ·first | exact j0.2.1.1 | (have w0:=j0.2.1.1; clear * - w0; omega)
 ·first | exact j0.2.1.2.1 | (have w0:=j0.2.1.2.1; clear * - w0; omega)
 ·first | exact j0.2.1.2.2 | (have w0:=j0.2.1.2.2; clear * - w0; omega)
 ·first | exact j0.2.2.1.1 | (have w0:=j0.2.2.1.1; clear * - w0; omega)
 ·first | exact j0.2.2.1.2.2 | (have w0:=j0.2.2.1.2.2; clear * - w0; omega)
 ·first | exact j0.2.2.2.1 | (have w0:=j0.2.2.2.1; clear * - w0; omega)
 ·first | exact j0.2.2.2.2.1 | (have w0:=j0.2.2.2.2.1; clear * - w0; omega)
 ·first | exact j0.2.2.2.2.2 | (have w0:=j0.2.2.2.2.2; clear * - w0; omega)
theorem Ohm {flag active:Bool} {PI:ARr} (lv:utO PI)
 {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8 WA:ℤ}

 (KY:Cell Tag.nq zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw) (AAo:AHb Tag.nq zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (det:ulN Tag.nq flag active (zk+4*zH) zo zl za zg KQ zR zT zv zw YM)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:Tag.nq.zero=false→zd+2*min zg Ki≤zP)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd (Tag.nq.zero=false))
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (ACP:zs=max 0 (-WA))
 (joint:Tag.nq.zero=false→uoL zo zl zg Ki KQ LO zR zT zP zd WA)
 (OJ:uoO za ze zi zm zo zd Ki KQ LO)
 (deep:(Tag.nq=.nq∨Tag.nq=.nr)→uwk true true true zR zT VW)
 (Ow:true=true→if true then (zR-zT)%32=0∧(if true then (zR-zT)%64=0 else zR-zT-(zR-zT)%64≤VW) else zR-zT-(zR-zT)%32≤VW)
 (ABc:if true then (Ki-LO)%2=0∧Ki%2=0 else Ki-(Ki-LO)%2≤O8∧Ki-Ki%2≤O8)
 (site:true=true→utv PI Ki LO O8)
 (contract:(Tag.nq=.nq∨Tag.nq=.nr)→true=true→AqF true true true PI Ki LO O8 zR zT WA)
 (g:Buf Tag.nq flag active true true true true true true PI zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW OR O8):0≤38*zk+(-75)*zs+19*za+38*zd+(-19)*(za%2)+152*zi+(-21)*zb+38*zP+1*zR:=by
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have non:=KY.nz rfl
 have j0:=joint rfl
 have d0:=deep (by simp)
 have sb:=contract (by simp) rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 suffices ans:0≤(((((((((0+(38*zk))+((-75)*zs))+(19*za))+(38*zd))+((-19)*(za%2)))+(152*zi))+((-21)*zb))+(38*zP))+(1*zR)) by omega
 refine ubP.Trace75.AgA.MG (ze:=ze) (zi:=zi) (zz:=(za%2)) (za:=za) (zm:=zm) (zh:=zh) (zo:=zo) (zy:=zy) (VT:=NC) (zg:=zg) (zk:=zk) (zl:=zl) (zf:=zF) (LO:=LO) (zd:=zd) (zQ:=zQ) (Ki:=Ki) (zR:=zR) (NQ:=NQ) (zT:=zT) (zs:=zs) (zb:=zb) (zH:=zH) (KQ:=KQ) (zx:=zX) (zY:=zY) (zU:=zU) (zZ:=NN) (OR:=OR) (zP:=zP) (yD:=WA) (zw:=zw) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·first | exact KY.data.site | (have w0:=KY.data.site; clear * - w0; omega)
 ·first | exact KY.data.site | (have w0:=KY.data.site; clear * - w0; omega)
 ·first | exact KY.data.site | (have w0:=KY.data.site; clear * - w0; omega)
 ·first | exact KY.data.site | (have w0:=KY.data.site; clear * - w0; omega)
 ·rfl
 ·first | exact KY.data.leading | (have w0:=KY.data.leading; clear * - w0; omega)
 ·first | exact KY.data.middle | (have w0:=KY.data.middle; clear * - w0; omega)
 ·first | exact KY.data.factor | (have w0:=KY.data.factor; clear * - w0; omega)
 ·first | exact KY.data.tX | (have w0:=KY.data.tX; clear * - w0; omega)
 ·first | exact KY.data.Sk | (have w0:=KY.data.Sk; clear * - w0; omega)
 ·first | exact KY.data.AD6 | (have w0:=KY.data.AD6; clear * - w0; omega)
 ·first | exact KY.data.oA | (have w0:=KY.data.oA; clear * - w0; omega)
 ·first | exact KY.data.ADp | (have w0:=KY.data.ADp; clear * - w0; omega)
 ·first | exact KY.data.source | (have w0:=KY.data.source; clear * - w0; omega)
 ·first | exact KY.data.source | (have w0:=KY.data.source; clear * - w0; omega)
 ·first | exact KY.data.ABq | (have w0:=KY.data.ABq; clear * - w0; omega)
 ·first | exact KY.data.ABq | (have w0:=KY.data.ABq; clear * - w0; omega)
 ·first | exact KY.data.Px | (have w0:=KY.data.Px; clear * - w0; omega)
 ·first | exact KY.data.Zd | (have w0:=KY.data.Zd; clear * - w0; omega)
 ·first | exact KY.data.ADu | (have w0:=KY.data.ADu; clear * - w0; omega)
 ·first | exact KY.data.polar | (have w0:=KY.data.polar; clear * - w0; omega)
 ·first | exact KY.data.AEc | (have w0:=KY.data.AEc; clear * - w0; omega)
 ·first | exact KY.data.Uu | (have w0:=KY.data.Uu; clear * - w0; omega)
 ·first | exact KY.data.mX | (have w0:=KY.data.mX; clear * - w0; omega)
 ·intro t;have q:=KY.data.AFy t;clear * - q;omega
 ·first | exact KY.bs.1 | (have w0:=KY.bs.1; clear * - w0; omega)
 ·first | exact KY.bs.2 | (have w0:=KY.bs.2; clear * - w0; omega)
 ·first | exact KY.g0 | (have w0:=KY.g0; clear * - w0; omega)
 ·first | exact KY.g1 | (have w0:=KY.g1; clear * - w0; omega)
 ·first | exact KY.node | (have w0:=KY.node; clear * - w0; omega)
 ·first | exact KY.par | (have w0:=KY.par; clear * - w0; omega)
 ·exact fun h=>KY.Ov h.1 h.2
 ·first | exact KY.h0 | (have w0:=KY.h0; clear * - w0; omega)
 ·first | exact KY.hc | (have w0:=KY.hc; clear * - w0; omega)
 ·first | exact KY.hh | (have w0:=KY.hh; clear * - w0; omega)
 ·first | exact KY.tp | (have w0:=KY.tp; clear * - w0; omega)
 ·first | exact KY.ro | (have w0:=KY.ro; clear * - w0; omega)
 ·exact fun h=>KY.one h.1 h.2.1 h.2.2
 ·first | exact KY.WW | (have w0:=KY.WW; clear * - w0; omega)
 ·first | exact KY.AIl | (have w0:=KY.AIl; clear * - w0; omega)
 ·first | exact KY.yr | (have w0:=KY.yr; clear * - w0; omega)
 ·first | exact KY.red | (have w0:=KY.red; clear * - w0; omega)
 ·first | exact cx | (have w0:=cx; clear * - w0; omega)
 ·first | exact cy | (have w0:=cy; clear * - w0; omega)
 ·first | exact cu | (have w0:=cu; clear * - w0; omega)
 ·first | exact cz | (have w0:=cz; clear * - w0; omega)
 ·first | exact cf.1 | (have w0:=cf.1; clear * - w0; omega)
 ·first | exact cf.2.1 | (have w0:=cf.2.1; clear * - w0; omega)
 ·first | exact cf.2.2 | (have w0:=cf.2.2; clear * - w0; omega)
 ·first | exact cg.1 | (have w0:=cg.1; clear * - w0; omega)
 ·first | exact cg.2.1 | (have w0:=cg.2.1; clear * - w0; omega)
 ·first | exact cg.2.2 | (have w0:=cg.2.2; clear * - w0; omega)
 ·first | exact ACr | (have w0:=ACr; clear * - w0; omega)
 ·first | exact non.1 | (have w0:=non.1; clear * - w0; omega)
 ·first | exact non.2.1 | (have w0:=non.2.1; clear * - w0; omega)
 ·first | exact non.2.2.2 | (have w0:=non.2.2.2; clear * - w0; omega)
 ·first | exact AAo.1 rfl | (have w0:=AAo.1 rfl; clear * - w0; omega)
 ·first | exact OJ.1 | (have w0:=OJ.1; clear * - w0; omega)
 ·first | exact OJ.2.2 | (have w0:=OJ.2.2; clear * - w0; omega)
 ·first | exact tr.1.1 | (have w0:=tr.1.1; clear * - w0; omega)
 ·first | exact tr.1.2.2 | (have w0:=tr.1.2.2; clear * - w0; omega)
 ·first | exact tr.2.1.1 | (have w0:=tr.2.1.1; clear * - w0; omega)
 ·first | exact tr.2.1.2.1 | (have w0:=tr.2.1.2.1; clear * - w0; omega)
 ·first | exact tr.2.1.2.2 | (have w0:=tr.2.1.2.2; clear * - w0; omega)
 ·first | exact (tr.2.2 rfl).1 | (have w0:=(tr.2.2 rfl).1; clear * - w0; omega)
 ·first | exact (tr.2.2 rfl).2.1 | (have w0:=(tr.2.2 rfl).2.1; clear * - w0; omega)
 ·first | exact (tr.2.2 rfl).2.2 | (have w0:=(tr.2.2 rfl).2.2; clear * - w0; omega)
 ·first | exact ACP | (have w0:=ACP; clear * - w0; omega)
 ·first | exact j0.1.1 | (have w0:=j0.1.1; clear * - w0; omega)
 ·first | exact j0.1.2.1 | (have w0:=j0.1.2.1; clear * - w0; omega)
 ·first | exact j0.1.2.2 | (have w0:=j0.1.2.2; clear * - w0; omega)
 ·first | exact j0.2.1.1 | (have w0:=j0.2.1.1; clear * - w0; omega)
 ·first | exact j0.2.1.2.1 | (have w0:=j0.2.1.2.1; clear * - w0; omega)
 ·first | exact j0.2.1.2.2 | (have w0:=j0.2.1.2.2; clear * - w0; omega)
 ·first | exact j0.2.2.1.1 | (have w0:=j0.2.2.1.1; clear * - w0; omega)
 ·first | exact j0.2.2.1.2.1 | (have w0:=j0.2.2.1.2.1; clear * - w0; omega)
 ·first | exact j0.2.2.2.1 | (have w0:=j0.2.2.2.1; clear * - w0; omega)
 ·clear * - d0 Ow ABc site sb ACP lv
  cases PI<;>simp only [uwk,u0s,AqF,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at* <;>omega
theorem Ohn {flag active:Bool}
 {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8 WA:ℤ}

 (KY:Cell Tag.nq zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw) (AAo:AHb Tag.nq zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (det:ulN Tag.nq flag active (zk+4*zH) zo zl za zg KQ zR zT zv zw YM)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:Tag.nq.zero=false→zd+2*min zg Ki≤zP)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd (Tag.nq.zero=false))
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (ACP:zs=max 0 (-WA))
 (joint:Tag.nq.zero=false→uoL zo zl zg Ki KQ LO zR zT zP zd WA)
 (OJ:uoO za ze zi zm zo zd Ki KQ LO)
 (deep:(Tag.nq=.nq∨Tag.nq=.nr)→uwk true true true zR zT VW)
 (Ow:true=true→if true then (zR-zT)%32=0∧(if true then (zR-zT)%64=0 else zR-zT-(zR-zT)%64≤VW) else zR-zT-(zR-zT)%32≤VW)
 (ABc:if true then (Ki-LO)%2=0∧Ki%2=0 else Ki-(Ki-LO)%2≤O8∧Ki-Ki%2≤O8)
 (site:true=true→utv .two Ki LO O8)
 (contract:(Tag.nq=.nq∨Tag.nq=.nr)→true=true→AqF true true true .two Ki LO O8 zR zT WA)
 (g:Buf Tag.nq flag active true true true true true true .two zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW OR O8):0≤(-21)*zs+9*za+28*zd+(-9)*(za%2)+23*zi+(-1)*zb+24*zP+1*zR+19*O8:=by
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have non:=KY.nz rfl
 have j0:=joint rfl
 have d0:=deep (by simp)
 have sb:=contract (by simp) rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have N5:0≤ufq .nq2_tpl_s2_0 zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW OR O8:=by
   exact M8e (YM:=YM) (VW:=VW) (OR:=OR) (O8:=O8) KY AAo small pair (gd rfl) ACr ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ AD2 AFG ACP (joint rfl) OJ (Ow rfl).2 (site rfl).1 (site rfl).2.1  (site rfl).2.2 (contract (Or.inl rfl) rfl)
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at N5
 suffices ans:0≤(((((((((0+((-21)*zs))+(9*za))+(28*zd))+((-9)*(za%2)))+(23*zi))+((-1)*zb))+(24*zP))+(1*zR))+(19*O8)) by omega
 refine ubP.Trace75.AgB.MG (ze:=ze) (zi:=zi) (zz:=(za%2)) (za:=za) (zm:=zm) (zh:=zh) (zo:=zo) (zy:=zy) (VT:=NC) (zg:=zg) (zk:=zk) (zl:=zl) (zf:=zF) (LO:=LO) (zd:=zd) (zQ:=zQ) (Ki:=Ki) (zR:=zR) (NQ:=NQ) (zT:=zT) (zs:=zs) (zb:=zb) (zH:=zH) (KQ:=KQ) (zx:=zX) (zY:=zY) (zU:=zU) (zZ:=NN) (OR:=OR) (zP:=zP) (yD:=WA) (zw:=zw) (O8:=O8) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·first | exact KY.data.site | (have w0:=KY.data.site; clear * - w0; omega)
 ·first | exact KY.data.site | (have w0:=KY.data.site; clear * - w0; omega)
 ·first | exact KY.data.site | (have w0:=KY.data.site; clear * - w0; omega)
 ·first | exact KY.data.site | (have w0:=KY.data.site; clear * - w0; omega)
 ·rfl
 ·first | exact KY.data.leading | (have w0:=KY.data.leading; clear * - w0; omega)
 ·first | exact KY.data.middle | (have w0:=KY.data.middle; clear * - w0; omega)
 ·first | exact KY.data.factor | (have w0:=KY.data.factor; clear * - w0; omega)
 ·first | exact KY.data.tX | (have w0:=KY.data.tX; clear * - w0; omega)
 ·first | exact KY.data.Sk | (have w0:=KY.data.Sk; clear * - w0; omega)
 ·first | exact KY.data.AD6 | (have w0:=KY.data.AD6; clear * - w0; omega)
 ·first | exact KY.data.oA | (have w0:=KY.data.oA; clear * - w0; omega)
 ·first | exact KY.data.ADp | (have w0:=KY.data.ADp; clear * - w0; omega)
 ·first | exact KY.data.source | (have w0:=KY.data.source; clear * - w0; omega)
 ·first | exact KY.data.source | (have w0:=KY.data.source; clear * - w0; omega)
 ·first | exact KY.data.ABq | (have w0:=KY.data.ABq; clear * - w0; omega)
 ·first | exact KY.data.ABq | (have w0:=KY.data.ABq; clear * - w0; omega)
 ·first | exact KY.data.Px | (have w0:=KY.data.Px; clear * - w0; omega)
 ·first | exact KY.data.Zd | (have w0:=KY.data.Zd; clear * - w0; omega)
 ·first | exact KY.data.ADu | (have w0:=KY.data.ADu; clear * - w0; omega)
 ·first | exact KY.data.polar | (have w0:=KY.data.polar; clear * - w0; omega)
 ·first | exact KY.data.AEc | (have w0:=KY.data.AEc; clear * - w0; omega)
 ·first | exact KY.data.Uu | (have w0:=KY.data.Uu; clear * - w0; omega)
 ·first | exact KY.data.mX | (have w0:=KY.data.mX; clear * - w0; omega)
 ·intro t;have q:=KY.data.AFy t;clear * - q;omega
 ·first | exact KY.bs.1 | (have w0:=KY.bs.1; clear * - w0; omega)
 ·first | exact KY.bs.2 | (have w0:=KY.bs.2; clear * - w0; omega)
 ·first | exact KY.g0 | (have w0:=KY.g0; clear * - w0; omega)
 ·first | exact KY.g1 | (have w0:=KY.g1; clear * - w0; omega)
 ·first | exact KY.node | (have w0:=KY.node; clear * - w0; omega)
 ·first | exact KY.par | (have w0:=KY.par; clear * - w0; omega)
 ·first | exact KY.h0 | (have w0:=KY.h0; clear * - w0; omega)
 ·first | exact KY.tp | (have w0:=KY.tp; clear * - w0; omega)
 ·first | exact KY.ro | (have w0:=KY.ro; clear * - w0; omega)
 ·first | exact KY.WW | (have w0:=KY.WW; clear * - w0; omega)
 ·first | exact KY.AIl | (have w0:=KY.AIl; clear * - w0; omega)
 ·first | exact KY.yr | (have w0:=KY.yr; clear * - w0; omega)
 ·first | exact KY.red | (have w0:=KY.red; clear * - w0; omega)
 ·first | exact cx | (have w0:=cx; clear * - w0; omega)
 ·first | exact cy | (have w0:=cy; clear * - w0; omega)
 ·first | exact cu | (have w0:=cu; clear * - w0; omega)
 ·first | exact cz | (have w0:=cz; clear * - w0; omega)
 ·first | exact cf.2.1 | (have w0:=cf.2.1; clear * - w0; omega)
 ·first | exact cf.2.2 | (have w0:=cf.2.2; clear * - w0; omega)
 ·first | exact cg.1 | (have w0:=cg.1; clear * - w0; omega)
 ·first | exact cg.2.1 | (have w0:=cg.2.1; clear * - w0; omega)
 ·first | exact cg.2.2 | (have w0:=cg.2.2; clear * - w0; omega)
 ·first | exact ACr | (have w0:=ACr; clear * - w0; omega)
 ·first | exact non.1 | (have w0:=non.1; clear * - w0; omega)
 ·first | exact non.2.1 | (have w0:=non.2.1; clear * - w0; omega)
 ·first | exact non.2.2.2 | (have w0:=non.2.2.2; clear * - w0; omega)
 ·first | exact gd rfl | (have w0:=gd rfl; clear * - w0; omega)
 ·first | exact AAo.1 rfl | (have w0:=AAo.1 rfl; clear * - w0; omega)
 ·first | exact OJ.1 | (have w0:=OJ.1; clear * - w0; omega)
 ·first | exact OJ.2.1 | (have w0:=OJ.2.1; clear * - w0; omega)
 ·first | exact OJ.2.2 | (have w0:=OJ.2.2; clear * - w0; omega)
 ·first | exact tr.1.1 | (have w0:=tr.1.1; clear * - w0; omega)
 ·first | exact tr.1.2.1 | (have w0:=tr.1.2.1; clear * - w0; omega)
 ·first | exact tr.1.2.2 | (have w0:=tr.1.2.2; clear * - w0; omega)
 ·first | exact tr.2.1.1 | (have w0:=tr.2.1.1; clear * - w0; omega)
 ·first | exact tr.2.1.2.1 | (have w0:=tr.2.1.2.1; clear * - w0; omega)
 ·first | exact tr.2.1.2.2 | (have w0:=tr.2.1.2.2; clear * - w0; omega)
 ·first | exact (tr.2.2 rfl).1 | (have w0:=(tr.2.2 rfl).1; clear * - w0; omega)
 ·first | exact (tr.2.2 rfl).2.1 | (have w0:=(tr.2.2 rfl).2.1; clear * - w0; omega)
 ·first | exact (tr.2.2 rfl).2.2 | (have w0:=(tr.2.2 rfl).2.2; clear * - w0; omega)
 ·first | exact ACP | (have w0:=ACP; clear * - w0; omega)
 ·first | exact j0.1.1 | (have w0:=j0.1.1; clear * - w0; omega)
 ·first | exact j0.1.2.1 | (have w0:=j0.1.2.1; clear * - w0; omega)
 ·first | exact j0.1.2.2 | (have w0:=j0.1.2.2; clear * - w0; omega)
 ·first | exact j0.2.1.1 | (have w0:=j0.2.1.1; clear * - w0; omega)
 ·first | exact j0.2.1.2.2 | (have w0:=j0.2.1.2.2; clear * - w0; omega)
 ·first | exact j0.2.2.1.1 | (have w0:=j0.2.2.1.1; clear * - w0; omega)
 ·first | exact j0.2.2.1.2.2 | (have w0:=j0.2.2.1.2.2; clear * - w0; omega)
 ·first | exact j0.2.2.2.1 | (have w0:=j0.2.2.2.1; clear * - w0; omega)
 ·first | exact j0.2.2.2.2.1 | (have w0:=j0.2.2.2.2.1; clear * - w0; omega)
 ·first | exact j0.2.2.2.2.2 | (have w0:=j0.2.2.2.2.2; clear * - w0; omega)
 ·clear * - d0 Ow ABc site sb ACP
  simp only [uwk,u0s,AqF,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at* <;>omega
 ·clear * - d0 Ow ABc site sb ACP
  simp only [uwk,u0s,AqF,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at* <;>omega
 ·clear * - d0 Ow ABc site sb ACP
  simp only [uwk,u0s,AqF,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at* <;>omega
 ·clear * - d0 Ow ABc site sb ACP
  simp only [uwk,u0s,AqF,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at* <;>omega
 ·clear * - d0 Ow ABc site sb ACP
  simp only [uwk,u0s,AqF,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at* <;>omega
 ·first | exact N5 | (have w0:=N5; clear * - w0; omega)
theorem Oho {flag active top:Bool} {PI:ARr} (lv:utO PI)
 {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8 WA:ℤ}

 (KY:Cell Tag.nq zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw) (AAo:AHb Tag.nq zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (det:ulN Tag.nq flag active (zk+4*zH) zo zl za zg KQ zR zT zv zw YM)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:Tag.nq.zero=false→zd+2*min zg Ki≤zP)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd (Tag.nq.zero=false))
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (ACP:zs=max 0 (-WA))
 (joint:Tag.nq.zero=false→uoL zo zl zg Ki KQ LO zR zT zP zd WA)
 (OJ:uoO za ze zi zm zo zd Ki KQ LO)
 (deep:(Tag.nq=.nq∨Tag.nq=.nr)→uwk true true true zR zT VW)
 (Ow:true=true→if false then (zR-zT)%32=0∧(if top then (zR-zT)%64=0 else zR-zT-(zR-zT)%64≤VW) else zR-zT-(zR-zT)%32≤VW)
 (ABc:if true then (Ki-LO)%2=0∧Ki%2=0 else Ki-(Ki-LO)%2≤O8∧Ki-Ki%2≤O8)
 (site:true=true→utv PI Ki LO O8)
 (contract:(Tag.nq=.nq∨Tag.nq=.nr)→true=true→AqF true true true PI Ki LO O8 zR zT WA)
 (g:Buf Tag.nq flag active true true true true false top PI zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW OR O8):0≤4*zk+(-1)*zl+(-5)*zs+1*za+2*zd+(-1)*(za%2)+14*zi+2*zP+(-1)*zR+1*zw:=by
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have non:=KY.nz rfl
 have j0:=joint rfl
 have d0:=deep (by simp)
 have sb:=contract (by simp) rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have Po:=g.g60
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at Po
 have Pq:=g.g62
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at Pq
 have N2:=g.g63
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at N2
 have MM:=g.g65
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at MM
 have Mo:=g.g67
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at Mo
 have MN:0≤ufq .nq3_g4_1 zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW OR O8:=by
   have d:(Ki%4=0∧LO%4=0):=by
    have p:=site rfl
    clear * - p lv
    cases PI<;>simp only [utv,utO,uzm] at* <;>omega
   obtain ⟨sg,sz⟩:=d
   exact M8f (YM:=YM) (VW:=VW) (OR:=OR) (O8:=O8) (Ayy:=flag) (A8N:=active) KY AAo small pair (gd rfl) ACr ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ AD2 AFG ACP (joint rfl) OJ ((deep (Or.inl rfl)).2 rfl rfl) sg sz (Ow rfl) g.g60 g.g62 g.g68 g.g63 g.g65 g.g67 g.g70
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at MN
 have M5:=g.g68
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at M5
 have Sq:=g.g70
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at Sq
 suffices ans:0≤((((((((((0+(4*zk))+((-1)*zl))+((-5)*zs))+(1*za))+(2*zd))+((-1)*(za%2)))+(14*zi))+(2*zP))+((-1)*zR))+(1*zw)) by omega
 refine ubP.Trace75.AgC.MG (ze:=ze) (zi:=zi) (zz:=(za%2)) (za:=za) (zm:=zm) (zh:=zh) (zo:=zo) (zy:=zy) (VT:=NC) (zg:=zg) (zk:=zk) (zl:=zl) (zf:=zF) (LO:=LO) (zd:=zd) (zQ:=zQ) (Ki:=Ki) (zR:=zR) (NQ:=NQ) (zT:=zT) (zs:=zs) (zb:=zb) (zH:=zH) (KQ:=KQ) (zx:=zX) (zY:=zY) (zU:=zU) (zZ:=NN) (OR:=OR) (zP:=zP) (yD:=WA) (zw:=zw) (VW:=VW) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·first | exact KY.data.site | (have w0:=KY.data.site; clear * - w0; omega)
 ·first | exact KY.data.site | (have w0:=KY.data.site; clear * - w0; omega)
 ·first | exact KY.data.site | (have w0:=KY.data.site; clear * - w0; omega)
 ·first | exact KY.data.site | (have w0:=KY.data.site; clear * - w0; omega)
 ·rfl
 ·first | exact KY.data.leading | (have w0:=KY.data.leading; clear * - w0; omega)
 ·first | exact KY.data.middle | (have w0:=KY.data.middle; clear * - w0; omega)
 ·first | exact KY.data.factor | (have w0:=KY.data.factor; clear * - w0; omega)
 ·first | exact KY.data.tX | (have w0:=KY.data.tX; clear * - w0; omega)
 ·first | exact KY.data.Sk | (have w0:=KY.data.Sk; clear * - w0; omega)
 ·first | exact KY.data.AD6 | (have w0:=KY.data.AD6; clear * - w0; omega)
 ·first | exact KY.data.oA | (have w0:=KY.data.oA; clear * - w0; omega)
 ·first | exact KY.data.ADp | (have w0:=KY.data.ADp; clear * - w0; omega)
 ·first | exact KY.data.source | (have w0:=KY.data.source; clear * - w0; omega)
 ·first | exact KY.data.source | (have w0:=KY.data.source; clear * - w0; omega)
 ·first | exact KY.data.ABq | (have w0:=KY.data.ABq; clear * - w0; omega)
 ·first | exact KY.data.ABq | (have w0:=KY.data.ABq; clear * - w0; omega)
 ·first | exact KY.data.Px | (have w0:=KY.data.Px; clear * - w0; omega)
 ·first | exact KY.data.Zd | (have w0:=KY.data.Zd; clear * - w0; omega)
 ·first | exact KY.data.ADu | (have w0:=KY.data.ADu; clear * - w0; omega)
 ·first | exact KY.data.polar | (have w0:=KY.data.polar; clear * - w0; omega)
 ·first | exact KY.data.AEc | (have w0:=KY.data.AEc; clear * - w0; omega)
 ·first | exact KY.data.Uu | (have w0:=KY.data.Uu; clear * - w0; omega)
 ·first | exact KY.data.mX | (have w0:=KY.data.mX; clear * - w0; omega)
 ·intro t;have q:=KY.data.AFy t;clear * - q;omega
 ·first | exact KY.bs.1 | (have w0:=KY.bs.1; clear * - w0; omega)
 ·first | exact KY.g0 | (have w0:=KY.g0; clear * - w0; omega)
 ·first | exact KY.g1 | (have w0:=KY.g1; clear * - w0; omega)
 ·first | exact KY.node | (have w0:=KY.node; clear * - w0; omega)
 ·first | exact KY.h0 | (have w0:=KY.h0; clear * - w0; omega)
 ·first | exact KY.hc | (have w0:=KY.hc; clear * - w0; omega)
 ·first | exact KY.hh | (have w0:=KY.hh; clear * - w0; omega)
 ·first | exact KY.tp | (have w0:=KY.tp; clear * - w0; omega)
 ·first | exact KY.ro | (have w0:=KY.ro; clear * - w0; omega)
 ·first | exact KY.WW | (have w0:=KY.WW; clear * - w0; omega)
 ·first | exact KY.AIl | (have w0:=KY.AIl; clear * - w0; omega)
 ·first | exact KY.yr | (have w0:=KY.yr; clear * - w0; omega)
 ·first | exact KY.red | (have w0:=KY.red; clear * - w0; omega)
 ·first | exact cx | (have w0:=cx; clear * - w0; omega)
 ·first | exact cy | (have w0:=cy; clear * - w0; omega)
 ·first | exact cu | (have w0:=cu; clear * - w0; omega)
 ·first | exact cz | (have w0:=cz; clear * - w0; omega)
 ·first | exact cf.1 | (have w0:=cf.1; clear * - w0; omega)
 ·first | exact cf.2.1 | (have w0:=cf.2.1; clear * - w0; omega)
 ·first | exact cf.2.2 | (have w0:=cf.2.2; clear * - w0; omega)
 ·first | exact cg.1 | (have w0:=cg.1; clear * - w0; omega)
 ·first | exact cg.2.1 | (have w0:=cg.2.1; clear * - w0; omega)
 ·first | exact cg.2.2 | (have w0:=cg.2.2; clear * - w0; omega)
 ·first | exact ACr | (have w0:=ACr; clear * - w0; omega)
 ·first | exact non.1 | (have w0:=non.1; clear * - w0; omega)
 ·first | exact non.2.1 | (have w0:=non.2.1; clear * - w0; omega)
 ·first | exact non.2.2.2 | (have w0:=non.2.2.2; clear * - w0; omega)
 ·first | exact gd rfl | (have w0:=gd rfl; clear * - w0; omega)
 ·first | exact AAo.1 rfl | (have w0:=AAo.1 rfl; clear * - w0; omega)
 ·first | exact OJ.1 | (have w0:=OJ.1; clear * - w0; omega)
 ·first | exact OJ.2.2 | (have w0:=OJ.2.2; clear * - w0; omega)
 ·first | exact tr.1.1 | (have w0:=tr.1.1; clear * - w0; omega)
 ·first | exact tr.1.2.1 | (have w0:=tr.1.2.1; clear * - w0; omega)
 ·first | exact tr.2.1.1 | (have w0:=tr.2.1.1; clear * - w0; omega)
 ·first | exact tr.2.1.2.1 | (have w0:=tr.2.1.2.1; clear * - w0; omega)
 ·first | exact tr.2.1.2.2 | (have w0:=tr.2.1.2.2; clear * - w0; omega)
 ·first | exact (tr.2.2 rfl).1 | (have w0:=(tr.2.2 rfl).1; clear * - w0; omega)
 ·first | exact (tr.2.2 rfl).2.1 | (have w0:=(tr.2.2 rfl).2.1; clear * - w0; omega)
 ·first | exact (tr.2.2 rfl).2.2 | (have w0:=(tr.2.2 rfl).2.2; clear * - w0; omega)
 ·first | exact ACP | (have w0:=ACP; clear * - w0; omega)
 ·first | exact j0.1.2.2 | (have w0:=j0.1.2.2; clear * - w0; omega)
 ·first | exact j0.2.1.1 | (have w0:=j0.2.1.1; clear * - w0; omega)
 ·first | exact j0.2.1.2.1 | (have w0:=j0.2.1.2.1; clear * - w0; omega)
 ·first | exact j0.2.1.2.2 | (have w0:=j0.2.1.2.2; clear * - w0; omega)
 ·first | exact j0.2.2.1.1 | (have w0:=j0.2.2.1.1; clear * - w0; omega)
 ·first | exact j0.2.2.1.2.1 | (have w0:=j0.2.2.1.2.1; clear * - w0; omega)
 ·first | exact j0.2.2.2.2.1 | (have w0:=j0.2.2.2.2.1; clear * - w0; omega)
 ·first | exact j0.2.2.2.2.2 | (have w0:=j0.2.2.2.2.2; clear * - w0; omega)
 ·first | exact new.2.1 | (have w0:=new.2.1; clear * - w0; omega)
 ·first | exact new.2.2.AFb | (have w0:=new.2.2.AFb; clear * - w0; omega)
 ·first | exact new.2.2.y₀ | (have w0:=new.2.2.y₀; clear * - w0; omega)
 ·first | exact Po | (have w0:=Po; clear * - w0; omega)
 ·first | exact Pq | (have w0:=Pq; clear * - w0; omega)
 ·first | exact N2 | (have w0:=N2; clear * - w0; omega)
 ·first | exact MM | (have w0:=MM; clear * - w0; omega)
 ·first | exact Mo | (have w0:=Mo; clear * - w0; omega)
 ·first | exact MN | (have w0:=MN; clear * - w0; omega)
 ·first | exact M5 | (have w0:=M5; clear * - w0; omega)
 ·first | exact Sq | (have w0:=Sq; clear * - w0; omega)
theorem Ohp {flag active deeper top:Bool} {PI:ARr}
 {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8 WA:ℤ}

 (KY:Cell Tag.nq zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw) (AAo:AHb Tag.nq zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (det:ulN Tag.nq flag active (zk+4*zH) zo zl za zg KQ zR zT zv zw YM)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:Tag.nq.zero=false→zd+2*min zg Ki≤zP)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd (Tag.nq.zero=false))
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (ACP:zs=max 0 (-WA))
 (joint:Tag.nq.zero=false→uoL zo zl zg Ki KQ LO zR zT zP zd WA)
 (OJ:uoO za ze zi zm zo zd Ki KQ LO)
 (deep:(Tag.nq=.nq∨Tag.nq=.nr)→uwk true true false zR zT VW)
 (Ow:false=true→if deeper then (zR-zT)%32=0∧(if top then (zR-zT)%64=0 else zR-zT-(zR-zT)%64≤VW) else zR-zT-(zR-zT)%32≤VW)
 (ABc:if false then (Ki-LO)%2=0∧Ki%2=0 else Ki-(Ki-LO)%2≤O8∧Ki-Ki%2≤O8)
 (site:false=true→utv PI Ki LO O8)
 (contract:(Tag.nq=.nq∨Tag.nq=.nr)→true=true→AqF false true false PI Ki LO O8 zR zT WA)
 (g:Buf Tag.nq flag active true true false false deeper top PI zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW OR O8):0≤1*zk+(-2)*zs+1*za+1*zd+(-1)*(za%2)+4*zi+1*zP:=by
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have non:=KY.nz rfl
 have j0:=joint rfl
 have d0:=deep (by simp)
 have sb:=contract (by simp) rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 suffices ans:0≤(((((((0+(1*zk))+((-2)*zs))+(1*za))+(1*zd))+((-1)*(za%2)))+(4*zi))+(1*zP)) by omega
 refine ubP.Trace75.AgE.MG (ze:=ze) (zi:=zi) (zz:=(za%2)) (za:=za) (zm:=zm) (zh:=zh) (zo:=zo) (zy:=zy) (VT:=NC) (zg:=zg) (zk:=zk) (zl:=zl) (zf:=zF) (LO:=LO) (zd:=zd) (zQ:=zQ) (Ki:=Ki) (zR:=zR) (NQ:=NQ) (zT:=zT) (zs:=zs) (zb:=zb) (zH:=zH) (KQ:=KQ) (zx:=zX) (zY:=zY) (zU:=zU) (zZ:=NN) (OR:=OR) (zP:=zP) (yD:=WA) (zw:=zw) (VW:=VW) (O8:=O8) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·first | exact KY.data.site | (have w0:=KY.data.site; clear * - w0; omega)
 ·first | exact KY.data.site | (have w0:=KY.data.site; clear * - w0; omega)
 ·first | exact KY.data.site | (have w0:=KY.data.site; clear * - w0; omega)
 ·first | exact KY.data.site | (have w0:=KY.data.site; clear * - w0; omega)
 ·rfl
 ·first | exact KY.data.leading | (have w0:=KY.data.leading; clear * - w0; omega)
 ·first | exact KY.data.middle | (have w0:=KY.data.middle; clear * - w0; omega)
 ·first | exact KY.data.factor | (have w0:=KY.data.factor; clear * - w0; omega)
 ·first | exact KY.data.tX | (have w0:=KY.data.tX; clear * - w0; omega)
 ·first | exact KY.data.Sk | (have w0:=KY.data.Sk; clear * - w0; omega)
 ·first | exact KY.data.AD6 | (have w0:=KY.data.AD6; clear * - w0; omega)
 ·first | exact KY.data.oA | (have w0:=KY.data.oA; clear * - w0; omega)
 ·first | exact KY.data.ADp | (have w0:=KY.data.ADp; clear * - w0; omega)
 ·first | exact KY.data.source | (have w0:=KY.data.source; clear * - w0; omega)
 ·first | exact KY.data.ABq | (have w0:=KY.data.ABq; clear * - w0; omega)
 ·first | exact KY.data.ABq | (have w0:=KY.data.ABq; clear * - w0; omega)
 ·first | exact KY.data.Px | (have w0:=KY.data.Px; clear * - w0; omega)
 ·first | exact KY.data.Zd | (have w0:=KY.data.Zd; clear * - w0; omega)
 ·first | exact KY.data.ADu | (have w0:=KY.data.ADu; clear * - w0; omega)
 ·first | exact KY.data.AEc | (have w0:=KY.data.AEc; clear * - w0; omega)
 ·first | exact KY.data.Uu | (have w0:=KY.data.Uu; clear * - w0; omega)
 ·first | exact KY.data.mX | (have w0:=KY.data.mX; clear * - w0; omega)
 ·intro t;have q:=KY.data.AFy t;clear * - q;omega
 ·first | exact KY.bs.1 | (have w0:=KY.bs.1; clear * - w0; omega)
 ·first | exact KY.g0 | (have w0:=KY.g0; clear * - w0; omega)
 ·first | exact KY.g1 | (have w0:=KY.g1; clear * - w0; omega)
 ·first | exact KY.node | (have w0:=KY.node; clear * - w0; omega)
 ·first | exact KY.h0 | (have w0:=KY.h0; clear * - w0; omega)
 ·first | exact KY.tp | (have w0:=KY.tp; clear * - w0; omega)
 ·first | exact KY.WW | (have w0:=KY.WW; clear * - w0; omega)
 ·first | exact KY.yr | (have w0:=KY.yr; clear * - w0; omega)
 ·first | exact KY.red | (have w0:=KY.red; clear * - w0; omega)
 ·first | exact cx | (have w0:=cx; clear * - w0; omega)
 ·first | exact cy | (have w0:=cy; clear * - w0; omega)
 ·first | exact cu | (have w0:=cu; clear * - w0; omega)
 ·first | exact cz | (have w0:=cz; clear * - w0; omega)
 ·first | exact cf.2.1 | (have w0:=cf.2.1; clear * - w0; omega)
 ·first | exact cf.2.2 | (have w0:=cf.2.2; clear * - w0; omega)
 ·first | exact cg.1 | (have w0:=cg.1; clear * - w0; omega)
 ·first | exact ACr | (have w0:=ACr; clear * - w0; omega)
 ·first | exact non.2.1 | (have w0:=non.2.1; clear * - w0; omega)
 ·first | exact non.2.2.2 | (have w0:=non.2.2.2; clear * - w0; omega)
 ·first | exact AAo.1 rfl | (have w0:=AAo.1 rfl; clear * - w0; omega)
 ·first | exact OJ.1 | (have w0:=OJ.1; clear * - w0; omega)
 ·first | exact OJ.2.2 | (have w0:=OJ.2.2; clear * - w0; omega)
 ·first | exact tr.1.1 | (have w0:=tr.1.1; clear * - w0; omega)
 ·first | exact tr.2.1.2.1 | (have w0:=tr.2.1.2.1; clear * - w0; omega)
 ·first | exact ACP | (have w0:=ACP; clear * - w0; omega)
 ·first | exact j0.1.1 | (have w0:=j0.1.1; clear * - w0; omega)
 ·first | exact j0.2.1.2.2 | (have w0:=j0.2.1.2.2; clear * - w0; omega)
 ·first | exact j0.2.2.2.1 | (have w0:=j0.2.2.2.1; clear * - w0; omega)
 ·first | exact j0.2.2.2.2.1 | (have w0:=j0.2.2.2.2.1; clear * - w0; omega)
theorem Ohq {flag active deeper top:Bool}
 {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8 WA:ℤ}

 (KY:Cell Tag.nq zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw) (AAo:AHb Tag.nq zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (det:ulN Tag.nq flag active (zk+4*zH) zo zl za zg KQ zR zT zv zw YM)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:Tag.nq.zero=false→zd+2*min zg Ki≤zP)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd (Tag.nq.zero=false))
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (ACP:zs=max 0 (-WA))
 (joint:Tag.nq.zero=false→uoL zo zl zg Ki KQ LO zR zT zP zd WA)
 (OJ:uoO za ze zi zm zo zd Ki KQ LO)
 (deep:(Tag.nq=.nq∨Tag.nq=.nr)→uwk true true false zR zT VW)
 (Ow:false=true→if deeper then (zR-zT)%32=0∧(if top then (zR-zT)%64=0 else zR-zT-(zR-zT)%64≤VW) else zR-zT-(zR-zT)%32≤VW)
 (ABc:if true then (Ki-LO)%2=0∧Ki%2=0 else Ki-(Ki-LO)%2≤O8∧Ki-Ki%2≤O8)
 (site:true=true→utv .two Ki LO O8)
 (contract:(Tag.nq=.nq∨Tag.nq=.nr)→true=true→AqF true true false .two Ki LO O8 zR zT WA)
 (g:Buf Tag.nq flag active true true false true deeper top .two zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW OR O8):0≤5*zk+(-1)*zl+(-4)*zs+1*za+2*zd+1*zo+(-1)*(za%2)+19*zi+4*zP+(-2)*zR+2*zH+3*zT+2*zw:=by
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have non:=KY.nz rfl
 have j0:=joint rfl
 have d0:=deep (by simp)
 have sb:=contract (by simp) rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have Mo:=g.g60
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at Mo
 have M5:=g.g63
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at M5
 have Q0:=g.g65
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at Q0
 have N5:=g.g67
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at N5
 have Q4:=g.g68
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at Q4
 have Sz:=g.g70
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at Sz
 suffices ans:0≤(((((((((((((0+(5*zk))+((-1)*zl))+((-4)*zs))+(1*za))+(2*zd))+(1*zo))+((-1)*(za%2)))+(19*zi))+(4*zP))+((-2)*zR))+(2*zH))+(3*zT))+(2*zw)) by omega
 refine ubP.Trace75.AgG.MG (ze:=ze) (zi:=zi) (zz:=(za%2)) (za:=za) (zm:=zm) (zh:=zh) (zo:=zo) (zy:=zy) (VT:=NC) (zg:=zg) (zk:=zk) (zl:=zl) (zf:=zF) (LO:=LO) (zd:=zd) (zQ:=zQ) (Ki:=Ki) (zR:=zR) (NQ:=NQ) (zT:=zT) (zs:=zs) (zb:=zb) (zH:=zH) (KQ:=KQ) (zx:=zX) (zY:=zY) (zU:=zU) (zZ:=NN) (OR:=OR) (zP:=zP) (yD:=WA) (zw:=zw) (VW:=VW) (O8:=O8) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·first | exact KY.data.site | (have w0:=KY.data.site; clear * - w0; omega)
 ·first | exact KY.data.site | (have w0:=KY.data.site; clear * - w0; omega)
 ·first | exact KY.data.site | (have w0:=KY.data.site; clear * - w0; omega)
 ·first | exact KY.data.site | (have w0:=KY.data.site; clear * - w0; omega)
 ·rfl
 ·first | exact KY.data.leading | (have w0:=KY.data.leading; clear * - w0; omega)
 ·first | exact KY.data.middle | (have w0:=KY.data.middle; clear * - w0; omega)
 ·first | exact KY.data.factor | (have w0:=KY.data.factor; clear * - w0; omega)
 ·first | exact KY.data.tX | (have w0:=KY.data.tX; clear * - w0; omega)
 ·first | exact KY.data.Sk | (have w0:=KY.data.Sk; clear * - w0; omega)
 ·first | exact KY.data.AD6 | (have w0:=KY.data.AD6; clear * - w0; omega)
 ·first | exact KY.data.oA | (have w0:=KY.data.oA; clear * - w0; omega)
 ·first | exact KY.data.ADp | (have w0:=KY.data.ADp; clear * - w0; omega)
 ·first | exact KY.data.source | (have w0:=KY.data.source; clear * - w0; omega)
 ·first | exact KY.data.source | (have w0:=KY.data.source; clear * - w0; omega)
 ·first | exact KY.data.ABq | (have w0:=KY.data.ABq; clear * - w0; omega)
 ·first | exact KY.data.ABq | (have w0:=KY.data.ABq; clear * - w0; omega)
 ·first | exact KY.data.Px | (have w0:=KY.data.Px; clear * - w0; omega)
 ·first | exact KY.data.Zd | (have w0:=KY.data.Zd; clear * - w0; omega)
 ·first | exact KY.data.ADu | (have w0:=KY.data.ADu; clear * - w0; omega)
 ·first | exact KY.data.polar | (have w0:=KY.data.polar; clear * - w0; omega)
 ·first | exact KY.data.Uu | (have w0:=KY.data.Uu; clear * - w0; omega)
 ·first | exact KY.data.mX | (have w0:=KY.data.mX; clear * - w0; omega)
 ·intro t;have q:=KY.data.AFy t;clear * - q;omega
 ·first | exact KY.bs.1 | (have w0:=KY.bs.1; clear * - w0; omega)
 ·first | exact KY.g0 | (have w0:=KY.g0; clear * - w0; omega)
 ·first | exact KY.g1 | (have w0:=KY.g1; clear * - w0; omega)
 ·first | exact KY.node | (have w0:=KY.node; clear * - w0; omega)
 ·first | exact KY.s0 | (have w0:=KY.s0; clear * - w0; omega)
 ·first | exact KY.h0 | (have w0:=KY.h0; clear * - w0; omega)
 ·first | exact KY.hc | (have w0:=KY.hc; clear * - w0; omega)
 ·first | exact KY.hh | (have w0:=KY.hh; clear * - w0; omega)
 ·first | exact KY.tp | (have w0:=KY.tp; clear * - w0; omega)
 ·first | exact KY.ro | (have w0:=KY.ro; clear * - w0; omega)
 ·first | exact KY.WW | (have w0:=KY.WW; clear * - w0; omega)
 ·first | exact KY.AIl | (have w0:=KY.AIl; clear * - w0; omega)
 ·first | exact KY.yr | (have w0:=KY.yr; clear * - w0; omega)
 ·first | exact KY.red | (have w0:=KY.red; clear * - w0; omega)
 ·first | exact cx | (have w0:=cx; clear * - w0; omega)
 ·first | exact cy | (have w0:=cy; clear * - w0; omega)
 ·first | exact cu | (have w0:=cu; clear * - w0; omega)
 ·first | exact cz | (have w0:=cz; clear * - w0; omega)
 ·first | exact cf.1 | (have w0:=cf.1; clear * - w0; omega)
 ·first | exact cf.2.1 | (have w0:=cf.2.1; clear * - w0; omega)
 ·first | exact cf.2.2 | (have w0:=cf.2.2; clear * - w0; omega)
 ·first | exact cg.1 | (have w0:=cg.1; clear * - w0; omega)
 ·first | exact cg.2.1 | (have w0:=cg.2.1; clear * - w0; omega)
 ·first | exact cg.2.2 | (have w0:=cg.2.2; clear * - w0; omega)
 ·first | exact ACr | (have w0:=ACr; clear * - w0; omega)
 ·first | exact non.1 | (have w0:=non.1; clear * - w0; omega)
 ·first | exact non.2.1 | (have w0:=non.2.1; clear * - w0; omega)
 ·first | exact non.2.2.2 | (have w0:=non.2.2.2; clear * - w0; omega)
 ·first | exact AAo.1 rfl | (have w0:=AAo.1 rfl; clear * - w0; omega)
 ·first | exact OJ.1 | (have w0:=OJ.1; clear * - w0; omega)
 ·first | exact OJ.2.1 | (have w0:=OJ.2.1; clear * - w0; omega)
 ·first | exact OJ.2.2 | (have w0:=OJ.2.2; clear * - w0; omega)
 ·first | exact tr.1.1 | (have w0:=tr.1.1; clear * - w0; omega)
 ·first | exact tr.1.2.1 | (have w0:=tr.1.2.1; clear * - w0; omega)
 ·first | exact tr.2.1.1 | (have w0:=tr.2.1.1; clear * - w0; omega)
 ·first | exact tr.2.1.2.1 | (have w0:=tr.2.1.2.1; clear * - w0; omega)
 ·first | exact tr.2.1.2.2 | (have w0:=tr.2.1.2.2; clear * - w0; omega)
 ·first | exact (tr.2.2 rfl).1 | (have w0:=(tr.2.2 rfl).1; clear * - w0; omega)
 ·first | exact (tr.2.2 rfl).2.1 | (have w0:=(tr.2.2 rfl).2.1; clear * - w0; omega)
 ·first | exact (tr.2.2 rfl).2.2 | (have w0:=(tr.2.2 rfl).2.2; clear * - w0; omega)
 ·first | exact ACP | (have w0:=ACP; clear * - w0; omega)
 ·first | exact j0.1.1 | (have w0:=j0.1.1; clear * - w0; omega)
 ·first | exact j0.1.2.1 | (have w0:=j0.1.2.1; clear * - w0; omega)
 ·first | exact j0.1.2.2 | (have w0:=j0.1.2.2; clear * - w0; omega)
 ·first | exact j0.2.1.2.1 | (have w0:=j0.2.1.2.1; clear * - w0; omega)
 ·first | exact j0.2.1.2.2 | (have w0:=j0.2.1.2.2; clear * - w0; omega)
 ·first | exact j0.2.2.2.1 | (have w0:=j0.2.2.2.1; clear * - w0; omega)
 ·first | exact j0.2.2.2.2.1 | (have w0:=j0.2.2.2.2.1; clear * - w0; omega)
 ·first | exact j0.2.2.2.2.2 | (have w0:=j0.2.2.2.2.2; clear * - w0; omega)
 ·first | exact new.2.1 | (have w0:=new.2.1; clear * - w0; omega)
 ·first | exact new.2.2.AFb | (have w0:=new.2.2.AFb; clear * - w0; omega)
 ·first | exact new.2.2.y₀ | (have w0:=new.2.2.y₀; clear * - w0; omega)
 ·first | exact new.2.2.Kl | (have w0:=new.2.2.Kl; clear * - w0; omega)
 ·clear * - d0 Ow ABc site sb ACP
  simp only [uwk,u0s,AqF,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at* <;>omega
 ·clear * - d0 Ow ABc site sb ACP
  simp only [uwk,u0s,AqF,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at* <;>omega
 ·clear * - d0 Ow ABc site sb ACP
  simp only [uwk,u0s,AqF,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at* <;>omega
 ·first | exact Mo | (have w0:=Mo; clear * - w0; omega)
 ·first | exact M5 | (have w0:=M5; clear * - w0; omega)
 ·first | exact Q0 | (have w0:=Q0; clear * - w0; omega)
 ·first | exact N5 | (have w0:=N5; clear * - w0; omega)
 ·first | exact Q4 | (have w0:=Q4; clear * - w0; omega)
 ·first | exact Sz | (have w0:=Sz; clear * - w0; omega)
theorem Ohr {flag active ABP deeper top:Bool} {PI:ARr}
 {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8 WA:ℤ}

 (KY:Cell Tag.nq zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw) (AAo:AHb Tag.nq zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (det:ulN Tag.nq flag active (zk+4*zH) zo zl za zg KQ zR zT zv zw YM)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:Tag.nq.zero=false→zd+2*min zg Ki≤zP)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd (Tag.nq.zero=false))
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (ACP:zs=max 0 (-WA))
 (joint:Tag.nq.zero=false→uoL zo zl zg Ki KQ LO zR zT zP zd WA)
 (OJ:uoO za ze zi zm zo zd Ki KQ LO)
 (deep:(Tag.nq=.nq∨Tag.nq=.nr)→uwk true false ABP zR zT VW)
 (Ow:ABP=true→if deeper then (zR-zT)%32=0∧(if top then (zR-zT)%64=0 else zR-zT-(zR-zT)%64≤VW) else zR-zT-(zR-zT)%32≤VW)
 (ABc:if false then (Ki-LO)%2=0∧Ki%2=0 else Ki-(Ki-LO)%2≤O8∧Ki-Ki%2≤O8)
 (site:false=true→utv PI Ki LO O8)
 (contract:(Tag.nq=.nq∨Tag.nq=.nr)→true=true→AqF false false ABP PI Ki LO O8 zR zT WA)
 (g:Buf Tag.nq flag active true false ABP false deeper top PI zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW OR O8):0≤(-1)*zl+1*za+2*zd+(-1)*(za%2)+5*zi+2*zP+2*O8:=by
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have non:=KY.nz rfl
 have j0:=joint rfl
 have d0:=deep (by simp)
 have sb:=contract (by simp) rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have Q3:0≤ufq .nq6_s1_0 zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW OR O8:=by
   exact M8n (YM:=YM) (VW:=VW) (OR:=OR) (O8:=O8) KY AAo small pair (gd rfl) ACr ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ AD2 AFG ACP (joint rfl) OJ (deep (Or.inl rfl)).1.1 (by omega) (by omega) (deep (Or.inl rfl)).1.2 ABc.2 (contract (Or.inl rfl) rfl)
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at Q3
 suffices ans:0≤(((((((0+((-1)*zl))+(1*za))+(2*zd))+((-1)*(za%2)))+(5*zi))+(2*zP))+(2*O8)) by omega
 refine ubP.Trace75.AgJ.MG (ze:=ze) (zi:=zi) (zz:=(za%2)) (za:=za) (zm:=zm) (zh:=zh) (zo:=zo) (zy:=zy) (VT:=NC) (zg:=zg) (zk:=zk) (zl:=zl) (zf:=zF) (LO:=LO) (zd:=zd) (zQ:=zQ) (Ki:=Ki) (zR:=zR) (NQ:=NQ) (zT:=zT) (zs:=zs) (zb:=zb) (zH:=zH) (KQ:=KQ) (zx:=zX) (zY:=zY) (zU:=zU) (zZ:=NN) (OR:=OR) (zP:=zP) (yD:=WA) (zw:=zw) (VW:=VW) (O8:=O8) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·first | exact KY.data.site | (have w0:=KY.data.site; clear * - w0; omega)
 ·first | exact KY.data.site | (have w0:=KY.data.site; clear * - w0; omega)
 ·first | exact KY.data.site | (have w0:=KY.data.site; clear * - w0; omega)
 ·first | exact KY.data.site | (have w0:=KY.data.site; clear * - w0; omega)
 ·rfl
 ·first | exact KY.data.leading | (have w0:=KY.data.leading; clear * - w0; omega)
 ·first | exact KY.data.middle | (have w0:=KY.data.middle; clear * - w0; omega)
 ·first | exact KY.data.factor | (have w0:=KY.data.factor; clear * - w0; omega)
 ·first | exact KY.data.tX | (have w0:=KY.data.tX; clear * - w0; omega)
 ·first | exact KY.data.AD6 | (have w0:=KY.data.AD6; clear * - w0; omega)
 ·first | exact KY.data.oA | (have w0:=KY.data.oA; clear * - w0; omega)
 ·first | exact KY.data.ADp | (have w0:=KY.data.ADp; clear * - w0; omega)
 ·first | exact KY.data.source | (have w0:=KY.data.source; clear * - w0; omega)
 ·first | exact KY.data.source | (have w0:=KY.data.source; clear * - w0; omega)
 ·first | exact KY.data.ABq | (have w0:=KY.data.ABq; clear * - w0; omega)
 ·first | exact KY.data.Px | (have w0:=KY.data.Px; clear * - w0; omega)
 ·first | exact KY.data.Zd | (have w0:=KY.data.Zd; clear * - w0; omega)
 ·first | exact KY.data.ADu | (have w0:=KY.data.ADu; clear * - w0; omega)
 ·first | exact KY.data.polar | (have w0:=KY.data.polar; clear * - w0; omega)
 ·first | exact KY.data.Uu | (have w0:=KY.data.Uu; clear * - w0; omega)
 ·first | exact KY.g0 | (have w0:=KY.g0; clear * - w0; omega)
 ·first | exact KY.g1 | (have w0:=KY.g1; clear * - w0; omega)
 ·first | exact KY.node | (have w0:=KY.node; clear * - w0; omega)
 ·first | exact KY.h0 | (have w0:=KY.h0; clear * - w0; omega)
 ·first | exact KY.WW | (have w0:=KY.WW; clear * - w0; omega)
 ·first | exact KY.AIl | (have w0:=KY.AIl; clear * - w0; omega)
 ·first | exact KY.yr | (have w0:=KY.yr; clear * - w0; omega)
 ·first | exact KY.red | (have w0:=KY.red; clear * - w0; omega)
 ·first | exact cx | (have w0:=cx; clear * - w0; omega)
 ·first | exact cy | (have w0:=cy; clear * - w0; omega)
 ·first | exact cu | (have w0:=cu; clear * - w0; omega)
 ·first | exact cz | (have w0:=cz; clear * - w0; omega)
 ·first | exact cf.2.2 | (have w0:=cf.2.2; clear * - w0; omega)
 ·first | exact cg.1 | (have w0:=cg.1; clear * - w0; omega)
 ·first | exact cg.2.2 | (have w0:=cg.2.2; clear * - w0; omega)
 ·first | exact non.1 | (have w0:=non.1; clear * - w0; omega)
 ·first | exact non.2.1 | (have w0:=non.2.1; clear * - w0; omega)
 ·first | exact non.2.2.2 | (have w0:=non.2.2.2; clear * - w0; omega)
 ·first | exact gd rfl | (have w0:=gd rfl; clear * - w0; omega)
 ·first | exact OJ.1 | (have w0:=OJ.1; clear * - w0; omega)
 ·first | exact OJ.2.2 | (have w0:=OJ.2.2; clear * - w0; omega)
 ·first | exact tr.1.1 | (have w0:=tr.1.1; clear * - w0; omega)
 ·first | exact tr.1.2.1 | (have w0:=tr.1.2.1; clear * - w0; omega)
 ·first | exact tr.2.1.1 | (have w0:=tr.2.1.1; clear * - w0; omega)
 ·first | exact tr.2.1.2.1 | (have w0:=tr.2.1.2.1; clear * - w0; omega)
 ·first | exact j0.1.2.1 | (have w0:=j0.1.2.1; clear * - w0; omega)
 ·first | exact j0.1.2.2 | (have w0:=j0.1.2.2; clear * - w0; omega)
 ·first | exact j0.2.1.2.1 | (have w0:=j0.2.1.2.1; clear * - w0; omega)
 ·first | exact j0.2.1.2.2 | (have w0:=j0.2.1.2.2; clear * - w0; omega)
 ·first | exact j0.2.2.2.1 | (have w0:=j0.2.2.2.1; clear * - w0; omega)
 ·first | exact j0.2.2.2.2.1 | (have w0:=j0.2.2.2.2.1; clear * - w0; omega)
 ·first | exact j0.2.2.2.2.2 | (have w0:=j0.2.2.2.2.2; clear * - w0; omega)
 ·clear * - d0 Ow ABc site sb ACP
  cases PI<;>simp only [uwk,u0s,AqF,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at* <;>omega
 ·clear * - d0 Ow ABc site sb ACP
  cases PI<;>simp only [uwk,u0s,AqF,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at* <;>omega
 ·clear * - d0 Ow ABc site sb ACP
  cases PI<;>simp only [uwk,u0s,AqF,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at* <;>omega
 ·clear * - d0 Ow ABc site sb ACP
  cases PI<;>simp only [uwk,u0s,AqF,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at* <;>omega
 ·first | exact Q3 | (have w0:=Q3; clear * - w0; omega)
theorem Ohu {flag active:Bool}
 {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8 WA:ℤ}

 (KY:Cell Tag.nr zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw) (AAo:AHb Tag.nr zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (det:ulN Tag.nr flag active (zk+4*zH) zo zl za zg KQ zR zT zv zw YM)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:Tag.nr.zero=false→zd+2*min zg Ki≤zP)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd (Tag.nr.zero=false))
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (ACP:zs=max 0 (-WA))
 (joint:Tag.nr.zero=false→uoL zo zl zg Ki KQ LO zR zT zP zd WA)
 (OJ:uoO za ze zi zm zo zd Ki KQ LO)
 (deep:(Tag.nr=.nq∨Tag.nr=.nr)→uwk true true true zR zT VW)
 (Ow:true=true→if true then (zR-zT)%32=0∧(if false then (zR-zT)%64=0 else zR-zT-(zR-zT)%64≤VW) else zR-zT-(zR-zT)%32≤VW)
 (ABc:if true then (Ki-LO)%2=0∧Ki%2=0 else Ki-(Ki-LO)%2≤O8∧Ki-Ki%2≤O8)
 (site:true=true→utv .full Ki LO O8)
 (contract:(Tag.nr=.nq∨Tag.nr=.nr)→true=true→AqF true true true .full Ki LO O8 zR zT WA)
 (g:Buf Tag.nr flag active true true true true true false .full zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW OR O8):0≤52*zk+(-70)*zs+25*za+35*zd+8*zo+(-25)*(za%2)+206*zi+(-25)*zb+2*KQ+49*zP+32*zT+1*zv+16*VW:=by
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have non:=KY.nz rfl
 have j0:=joint rfl
 have d0:=deep (by simp)
 have sb:=contract (by simp) rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have N8:=g.g60
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at N8
 have N2:=g.g65
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at N2
 have Py:=g.g66
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at Py
 have N4:=g.g68
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at N4
 have Mo:=g.g70
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at Mo
 have MN:=g.g71 false
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at MN
 have M5:=g.g71 true
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at M5
 suffices ans:0≤(((((((((((((0+(52*zk))+((-70)*zs))+(25*za))+(35*zd))+(8*zo))+((-25)*(za%2)))+(206*zi))+((-25)*zb))+(2*KQ))+(49*zP))+(32*zT))+(1*zv))+(16*VW)) by omega
 refine ubP.Trace75.AgO.MG (ze:=ze) (zi:=zi) (zz:=(za%2)) (za:=za) (zm:=zm) (zh:=zh) (zo:=zo) (zy:=zy) (VT:=NC) (zg:=zg) (zk:=zk) (zl:=zl) (zf:=zF) (LO:=LO) (zd:=zd) (zQ:=zQ) (Ki:=Ki) (zR:=zR) (NQ:=NQ) (zT:=zT) (zs:=zs) (zb:=zb) (zH:=zH) (KQ:=KQ) (zx:=zX) (zY:=zY) (zU:=zU) (zZ:=NN) (OR:=OR) (zP:=zP) (yD:=WA) (zv:=zv) (VW:=VW) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·first | exact KY.data.site | (have w0:=KY.data.site; clear * - w0; omega)
 ·first | exact KY.data.site | (have w0:=KY.data.site; clear * - w0; omega)
 ·first | exact KY.data.site | (have w0:=KY.data.site; clear * - w0; omega)
 ·first | exact KY.data.site | (have w0:=KY.data.site; clear * - w0; omega)
 ·rfl
 ·first | exact KY.data.leading | (have w0:=KY.data.leading; clear * - w0; omega)
 ·first | exact KY.data.middle | (have w0:=KY.data.middle; clear * - w0; omega)
 ·first | exact KY.data.factor | (have w0:=KY.data.factor; clear * - w0; omega)
 ·first | exact KY.data.tX | (have w0:=KY.data.tX; clear * - w0; omega)
 ·first | exact KY.data.Sk | (have w0:=KY.data.Sk; clear * - w0; omega)
 ·first | exact KY.data.AD6 | (have w0:=KY.data.AD6; clear * - w0; omega)
 ·first | exact KY.data.oA | (have w0:=KY.data.oA; clear * - w0; omega)
 ·first | exact KY.data.ADp | (have w0:=KY.data.ADp; clear * - w0; omega)
 ·first | exact KY.data.source | (have w0:=KY.data.source; clear * - w0; omega)
 ·first | exact KY.data.source | (have w0:=KY.data.source; clear * - w0; omega)
 ·first | exact KY.data.ABq | (have w0:=KY.data.ABq; clear * - w0; omega)
 ·first | exact KY.data.ABq | (have w0:=KY.data.ABq; clear * - w0; omega)
 ·first | exact KY.data.Px | (have w0:=KY.data.Px; clear * - w0; omega)
 ·first | exact KY.data.Zd | (have w0:=KY.data.Zd; clear * - w0; omega)
 ·first | exact KY.data.ADu | (have w0:=KY.data.ADu; clear * - w0; omega)
 ·first | exact KY.data.polar | (have w0:=KY.data.polar; clear * - w0; omega)
 ·first | exact KY.data.AEc | (have w0:=KY.data.AEc; clear * - w0; omega)
 ·first | exact KY.data.Uu | (have w0:=KY.data.Uu; clear * - w0; omega)
 ·first | exact KY.data.mX | (have w0:=KY.data.mX; clear * - w0; omega)
 ·intro t;have q:=KY.data.AFy t;clear * - q;omega
 ·first | exact KY.bs.1 | (have w0:=KY.bs.1; clear * - w0; omega)
 ·first | exact KY.bs.2 | (have w0:=KY.bs.2; clear * - w0; omega)
 ·first | exact KY.g0 | (have w0:=KY.g0; clear * - w0; omega)
 ·first | exact KY.g1 | (have w0:=KY.g1; clear * - w0; omega)
 ·first | exact KY.node | (have w0:=KY.node; clear * - w0; omega)
 ·first | exact KY.s0 | (have w0:=KY.s0; clear * - w0; omega)
 ·exact fun h=>KY.Ov h.1 h.2
 ·first | exact KY.h0 | (have w0:=KY.h0; clear * - w0; omega)
 ·first | exact KY.hc | (have w0:=KY.hc; clear * - w0; omega)
 ·first | exact KY.hh | (have w0:=KY.hh; clear * - w0; omega)
 ·first | exact KY.tp | (have w0:=KY.tp; clear * - w0; omega)
 ·first | exact KY.ro | (have w0:=KY.ro; clear * - w0; omega)
 ·exact fun h=>KY.one h.1 h.2.1 h.2.2
 ·first | exact KY.WW | (have w0:=KY.WW; clear * - w0; omega)
 ·first | exact KY.AIl | (have w0:=KY.AIl; clear * - w0; omega)
 ·first | exact KY.yr | (have w0:=KY.yr; clear * - w0; omega)
 ·first | exact KY.red | (have w0:=KY.red; clear * - w0; omega)
 ·first | exact cx | (have w0:=cx; clear * - w0; omega)
 ·first | exact cy | (have w0:=cy; clear * - w0; omega)
 ·first | exact cu | (have w0:=cu; clear * - w0; omega)
 ·first | exact cz | (have w0:=cz; clear * - w0; omega)
 ·first | exact cf.1 | (have w0:=cf.1; clear * - w0; omega)
 ·first | exact cf.2.1 | (have w0:=cf.2.1; clear * - w0; omega)
 ·first | exact cf.2.2 | (have w0:=cf.2.2; clear * - w0; omega)
 ·first | exact cg.1 | (have w0:=cg.1; clear * - w0; omega)
 ·first | exact cg.2.1 | (have w0:=cg.2.1; clear * - w0; omega)
 ·first | exact cg.2.2 | (have w0:=cg.2.2; clear * - w0; omega)
 ·first | exact ACr | (have w0:=ACr; clear * - w0; omega)
 ·first | exact non.1 | (have w0:=non.1; clear * - w0; omega)
 ·first | exact non.2.1 | (have w0:=non.2.1; clear * - w0; omega)
 ·first | exact non.2.2.1 | (have w0:=non.2.2.1; clear * - w0; omega)
 ·first | exact non.2.2.2 | (have w0:=non.2.2.2; clear * - w0; omega)
 ·first | exact gd rfl | (have w0:=gd rfl; clear * - w0; omega)
 ·first | exact AAo.1 rfl | (have w0:=AAo.1 rfl; clear * - w0; omega)
 ·first | exact OJ.1 | (have w0:=OJ.1; clear * - w0; omega)
 ·first | exact OJ.2.2 | (have w0:=OJ.2.2; clear * - w0; omega)
 ·first | exact tr.1.1 | (have w0:=tr.1.1; clear * - w0; omega)
 ·first | exact tr.1.2.1 | (have w0:=tr.1.2.1; clear * - w0; omega)
 ·first | exact tr.1.2.2 | (have w0:=tr.1.2.2; clear * - w0; omega)
 ·first | exact tr.2.1.1 | (have w0:=tr.2.1.1; clear * - w0; omega)
 ·first | exact tr.2.1.2.1 | (have w0:=tr.2.1.2.1; clear * - w0; omega)
 ·first | exact tr.2.1.2.2 | (have w0:=tr.2.1.2.2; clear * - w0; omega)
 ·first | exact (tr.2.2 rfl).1 | (have w0:=(tr.2.2 rfl).1; clear * - w0; omega)
 ·first | exact (tr.2.2 rfl).2.1 | (have w0:=(tr.2.2 rfl).2.1; clear * - w0; omega)
 ·first | exact (tr.2.2 rfl).2.2 | (have w0:=(tr.2.2 rfl).2.2; clear * - w0; omega)
 ·first | exact ACP | (have w0:=ACP; clear * - w0; omega)
 ·first | exact j0.1.1 | (have w0:=j0.1.1; clear * - w0; omega)
 ·first | exact j0.1.2.1 | (have w0:=j0.1.2.1; clear * - w0; omega)
 ·first | exact j0.1.2.2 | (have w0:=j0.1.2.2; clear * - w0; omega)
 ·first | exact j0.2.1.1 | (have w0:=j0.2.1.1; clear * - w0; omega)
 ·first | exact j0.2.1.2.1 | (have w0:=j0.2.1.2.1; clear * - w0; omega)
 ·first | exact j0.2.1.2.2 | (have w0:=j0.2.1.2.2; clear * - w0; omega)
 ·first | exact j0.2.2.1.1 | (have w0:=j0.2.2.1.1; clear * - w0; omega)
 ·first | exact j0.2.2.1.2.1 | (have w0:=j0.2.2.1.2.1; clear * - w0; omega)
 ·first | exact j0.2.2.1.2.2 | (have w0:=j0.2.2.1.2.2; clear * - w0; omega)
 ·first | exact j0.2.2.2.1 | (have w0:=j0.2.2.2.1; clear * - w0; omega)
 ·first | exact j0.2.2.2.2.1 | (have w0:=j0.2.2.2.2.1; clear * - w0; omega)
 ·first | exact j0.2.2.2.2.2 | (have w0:=j0.2.2.2.2.2; clear * - w0; omega)
 ·first | exact new.2.1 | (have w0:=new.2.1; clear * - w0; omega)
 ·first | exact pick.quo rfl | (have w0:=pick.quo rfl; clear * - w0; omega)
 ·first | exact new.2.2.a | (have w0:=new.2.2.a; clear * - w0; omega)
 ·first | exact new.2.2.b | (have w0:=new.2.2.b; clear * - w0; omega)
 ·clear * - d0 Ow ABc site sb ACP
  simp only [uwk,u0s,AqF,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at* <;>omega
 ·clear * - d0 Ow ABc site sb ACP
  simp only [uwk,u0s,AqF,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at* <;>omega
 ·clear * - d0 Ow ABc site sb ACP
  simp only [uwk,u0s,AqF,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at* <;>omega
 ·clear * - d0 Ow ABc site sb ACP
  simp only [uwk,u0s,AqF,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at* <;>omega
 ·first | exact N8 | (have w0:=N8; clear * - w0; omega)
 ·first | exact N2 | (have w0:=N2; clear * - w0; omega)
 ·first | exact Py | (have w0:=Py; clear * - w0; omega)
 ·first | exact N4 | (have w0:=N4; clear * - w0; omega)
 ·first | exact Mo | (have w0:=Mo; clear * - w0; omega)
 ·first | exact MN | (have w0:=MN; clear * - w0; omega)
 ·first | exact M5 | (have w0:=M5; clear * - w0; omega)
theorem EWE {flag active:Bool} {PI:ARr}
 {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8 WA:ℤ}

 (KY:Cell Tag.nr zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw) (AAo:AHb Tag.nr zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (det:ulN Tag.nr flag active (zk+4*zH) zo zl za zg KQ zR zT zv zw YM)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:Tag.nr.zero=false→zd+2*min zg Ki≤zP)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd (Tag.nr.zero=false))
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (ACP:zs=max 0 (-WA))
 (joint:Tag.nr.zero=false→uoL zo zl zg Ki KQ LO zR zT zP zd WA)
 (OJ:uoO za ze zi zm zo zd Ki KQ LO)
 (deep:(Tag.nr=.nq∨Tag.nr=.nr)→uwk true true true zR zT VW)
 (Ow:true=true→if true then (zR-zT)%32=0∧(if true then (zR-zT)%64=0 else zR-zT-(zR-zT)%64≤VW) else zR-zT-(zR-zT)%32≤VW)
 (ABc:if true then (Ki-LO)%2=0∧Ki%2=0 else Ki-(Ki-LO)%2≤O8∧Ki-Ki%2≤O8)
 (site:true=true→utv PI Ki LO O8)
 (contract:(Tag.nr=.nq∨Tag.nr=.nr)→true=true→AqF true true true PI Ki LO O8 zR zT WA)
 (g:Buf Tag.nr flag active true true true true true true PI zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW OR O8):0≤35*zk+(-67)*zs+17*za+34*zd+(-1)*zo+(-17)*(za%2)+138*zi+(-21)*zb+32*zP+1*zR+1*zH:=by
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have non:=KY.nz rfl
 have j0:=joint rfl
 have d0:=deep (by simp)
 have sb:=contract (by simp) rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 suffices ans:0≤(((((((((((0+(35*zk))+((-67)*zs))+(17*za))+(34*zd))+((-1)*zo))+((-17)*(za%2)))+(138*zi))+((-21)*zb))+(32*zP))+(1*zR))+(1*zH)) by omega
 refine ubP.Trace75.AgP.MG (ze:=ze) (zi:=zi) (zz:=(za%2)) (za:=za) (zm:=zm) (zh:=zh) (zo:=zo) (zy:=zy) (VT:=NC) (zg:=zg) (zk:=zk) (zl:=zl) (zf:=zF) (LO:=LO) (zd:=zd) (zQ:=zQ) (Ki:=Ki) (zR:=zR) (NQ:=NQ) (zT:=zT) (zs:=zs) (zb:=zb) (zH:=zH) (KQ:=KQ) (zx:=zX) (zY:=zY) (zU:=zU) (zZ:=NN) (OR:=OR) (zP:=zP) (yD:=WA) (zv:=zv) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·first | exact KY.data.site | (have w0:=KY.data.site; clear * - w0; omega)
 ·first | exact KY.data.site | (have w0:=KY.data.site; clear * - w0; omega)
 ·first | exact KY.data.site | (have w0:=KY.data.site; clear * - w0; omega)
 ·first | exact KY.data.site | (have w0:=KY.data.site; clear * - w0; omega)
 ·rfl
 ·first | exact KY.data.leading | (have w0:=KY.data.leading; clear * - w0; omega)
 ·first | exact KY.data.middle | (have w0:=KY.data.middle; clear * - w0; omega)
 ·first | exact KY.data.factor | (have w0:=KY.data.factor; clear * - w0; omega)
 ·first | exact KY.data.tX | (have w0:=KY.data.tX; clear * - w0; omega)
 ·first | exact KY.data.Sk | (have w0:=KY.data.Sk; clear * - w0; omega)
 ·first | exact KY.data.AD6 | (have w0:=KY.data.AD6; clear * - w0; omega)
 ·first | exact KY.data.oA | (have w0:=KY.data.oA; clear * - w0; omega)
 ·first | exact KY.data.ADp | (have w0:=KY.data.ADp; clear * - w0; omega)
 ·first | exact KY.data.source | (have w0:=KY.data.source; clear * - w0; omega)
 ·first | exact KY.data.source | (have w0:=KY.data.source; clear * - w0; omega)
 ·first | exact KY.data.ABq | (have w0:=KY.data.ABq; clear * - w0; omega)
 ·first | exact KY.data.ABq | (have w0:=KY.data.ABq; clear * - w0; omega)
 ·first | exact KY.data.Px | (have w0:=KY.data.Px; clear * - w0; omega)
 ·first | exact KY.data.Zd | (have w0:=KY.data.Zd; clear * - w0; omega)
 ·first | exact KY.data.ADu | (have w0:=KY.data.ADu; clear * - w0; omega)
 ·first | exact KY.data.polar | (have w0:=KY.data.polar; clear * - w0; omega)
 ·first | exact KY.data.AEc | (have w0:=KY.data.AEc; clear * - w0; omega)
 ·first | exact KY.data.Uu | (have w0:=KY.data.Uu; clear * - w0; omega)
 ·first | exact KY.data.mX | (have w0:=KY.data.mX; clear * - w0; omega)
 ·intro t;have q:=KY.data.AFy t;clear * - q;omega
 ·first | exact KY.bs.1 | (have w0:=KY.bs.1; clear * - w0; omega)
 ·first | exact KY.bs.2 | (have w0:=KY.bs.2; clear * - w0; omega)
 ·first | exact KY.g0 | (have w0:=KY.g0; clear * - w0; omega)
 ·first | exact KY.g1 | (have w0:=KY.g1; clear * - w0; omega)
 ·first | exact KY.node | (have w0:=KY.node; clear * - w0; omega)
 ·first | exact KY.s0 | (have w0:=KY.s0; clear * - w0; omega)
 ·exact fun h=>KY.Ov h.1 h.2
 ·first | exact KY.h0 | (have w0:=KY.h0; clear * - w0; omega)
 ·first | exact KY.hc | (have w0:=KY.hc; clear * - w0; omega)
 ·first | exact KY.hh | (have w0:=KY.hh; clear * - w0; omega)
 ·first | exact KY.tp | (have w0:=KY.tp; clear * - w0; omega)
 ·first | exact KY.ro | (have w0:=KY.ro; clear * - w0; omega)
 ·exact fun h=>KY.one h.1 h.2.1 h.2.2
 ·first | exact KY.WW | (have w0:=KY.WW; clear * - w0; omega)
 ·first | exact KY.AIl | (have w0:=KY.AIl; clear * - w0; omega)
 ·first | exact KY.yr | (have w0:=KY.yr; clear * - w0; omega)
 ·first | exact KY.red | (have w0:=KY.red; clear * - w0; omega)
 ·first | exact cx | (have w0:=cx; clear * - w0; omega)
 ·first | exact cy | (have w0:=cy; clear * - w0; omega)
 ·first | exact cu | (have w0:=cu; clear * - w0; omega)
 ·first | exact cz | (have w0:=cz; clear * - w0; omega)
 ·first | exact cf.1 | (have w0:=cf.1; clear * - w0; omega)
 ·first | exact cf.2.1 | (have w0:=cf.2.1; clear * - w0; omega)
 ·first | exact cf.2.2 | (have w0:=cf.2.2; clear * - w0; omega)
 ·first | exact cg.1 | (have w0:=cg.1; clear * - w0; omega)
 ·first | exact cg.2.1 | (have w0:=cg.2.1; clear * - w0; omega)
 ·first | exact cg.2.2 | (have w0:=cg.2.2; clear * - w0; omega)
 ·first | exact ACr | (have w0:=ACr; clear * - w0; omega)
 ·first | exact non.1 | (have w0:=non.1; clear * - w0; omega)
 ·first | exact non.2.1 | (have w0:=non.2.1; clear * - w0; omega)
 ·first | exact non.2.2.2 | (have w0:=non.2.2.2; clear * - w0; omega)
 ·first | exact gd rfl | (have w0:=gd rfl; clear * - w0; omega)
 ·first | exact AAo.1 rfl | (have w0:=AAo.1 rfl; clear * - w0; omega)
 ·first | exact OJ.1 | (have w0:=OJ.1; clear * - w0; omega)
 ·first | exact OJ.2.2 | (have w0:=OJ.2.2; clear * - w0; omega)
 ·first | exact tr.1.1 | (have w0:=tr.1.1; clear * - w0; omega)
 ·first | exact tr.1.2.1 | (have w0:=tr.1.2.1; clear * - w0; omega)
 ·first | exact tr.2.1.1 | (have w0:=tr.2.1.1; clear * - w0; omega)
 ·first | exact tr.2.1.2.1 | (have w0:=tr.2.1.2.1; clear * - w0; omega)
 ·first | exact tr.2.1.2.2 | (have w0:=tr.2.1.2.2; clear * - w0; omega)
 ·first | exact (tr.2.2 rfl).1 | (have w0:=(tr.2.2 rfl).1; clear * - w0; omega)
 ·first | exact (tr.2.2 rfl).2.1 | (have w0:=(tr.2.2 rfl).2.1; clear * - w0; omega)
 ·first | exact (tr.2.2 rfl).2.2 | (have w0:=(tr.2.2 rfl).2.2; clear * - w0; omega)
 ·first | exact ACP | (have w0:=ACP; clear * - w0; omega)
 ·first | exact j0.1.1 | (have w0:=j0.1.1; clear * - w0; omega)
 ·first | exact j0.1.2.1 | (have w0:=j0.1.2.1; clear * - w0; omega)
 ·first | exact j0.1.2.2 | (have w0:=j0.1.2.2; clear * - w0; omega)
 ·first | exact j0.2.1.1 | (have w0:=j0.2.1.1; clear * - w0; omega)
 ·first | exact j0.2.1.2.1 | (have w0:=j0.2.1.2.1; clear * - w0; omega)
 ·first | exact j0.2.1.2.2 | (have w0:=j0.2.1.2.2; clear * - w0; omega)
 ·first | exact j0.2.2.1.1 | (have w0:=j0.2.2.1.1; clear * - w0; omega)
 ·first | exact j0.2.2.1.2.1 | (have w0:=j0.2.2.1.2.1; clear * - w0; omega)
 ·first | exact j0.2.2.1.2.2 | (have w0:=j0.2.2.1.2.2; clear * - w0; omega)
 ·first | exact j0.2.2.2.1 | (have w0:=j0.2.2.2.1; clear * - w0; omega)
 ·first | exact j0.2.2.2.2.1 | (have w0:=j0.2.2.2.2.1; clear * - w0; omega)
 ·first | exact j0.2.2.2.2.2 | (have w0:=j0.2.2.2.2.2; clear * - w0; omega)
 ·first | exact new.2.1 | (have w0:=new.2.1; clear * - w0; omega)
 ·clear * - d0 Ow ABc site sb ACP
  cases PI<;>simp only [uwk,u0s,AqF,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at* <;>omega
theorem Ohv {flag active deeper top:Bool} {PI:ARr} (lv:utO PI)
 {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8 WA:ℤ}

 (KY:Cell Tag.nr zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw) (AAo:AHb Tag.nr zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (det:ulN Tag.nr flag active (zk+4*zH) zo zl za zg KQ zR zT zv zw YM)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:Tag.nr.zero=false→zd+2*min zg Ki≤zP)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd (Tag.nr.zero=false))
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (ACP:zs=max 0 (-WA))
 (joint:Tag.nr.zero=false→uoL zo zl zg Ki KQ LO zR zT zP zd WA)
 (OJ:uoO za ze zi zm zo zd Ki KQ LO)
 (deep:(Tag.nr=.nq∨Tag.nr=.nr)→uwk true true false zR zT VW)
 (Ow:false=true→if deeper then (zR-zT)%32=0∧(if top then (zR-zT)%64=0 else zR-zT-(zR-zT)%64≤VW) else zR-zT-(zR-zT)%32≤VW)
 (ABc:if true then (Ki-LO)%2=0∧Ki%2=0 else Ki-(Ki-LO)%2≤O8∧Ki-Ki%2≤O8)
 (site:true=true→utv PI Ki LO O8)
 (contract:(Tag.nr=.nq∨Tag.nr=.nr)→true=true→AqF true true false PI Ki LO O8 zR zT WA)
 (g:Buf Tag.nr flag active true true false true deeper top PI zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW OR O8):0≤2*zk+(-2)*zs+1*za+1*zo+(-1)*(za%2)+11*zi+2*zP+2*zT+1*VW:=by
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have non:=KY.nz rfl
 have j0:=joint rfl
 have d0:=deep (by simp)
 have sb:=contract (by simp) rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have MM:0≤ufq .nr6_g4_0 zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW OR O8:=by
   have d:(Ki%4=0∧LO%4=0):=by
    have p:=site rfl
    clear * - p lv
    cases PI<;>simp only [utv,utO,uzm] at* <;>omega
   obtain ⟨sg,sz⟩:=d
   exact M8o (YM:=YM) (VW:=VW) (OR:=OR) (O8:=O8) KY AAo small pair (gd rfl) ACr ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ AD2 AFG ACP (joint rfl) OJ (deep (Or.inr rfl)).1.2 sg sz ((deep (Or.inr rfl)).2 rfl rfl)
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at MM
 suffices ans:0≤(((((((((0+(2*zk))+((-2)*zs))+(1*za))+(1*zo))+((-1)*(za%2)))+(11*zi))+(2*zP))+(2*zT))+(1*VW)) by omega
 refine ubP.Trace75.AgQ.MG (ze:=ze) (zi:=zi) (zz:=(za%2)) (za:=za) (zm:=zm) (zh:=zh) (zo:=zo) (zy:=zy) (VT:=NC) (zg:=zg) (zk:=zk) (zl:=zl) (zf:=zF) (LO:=LO) (zd:=zd) (zQ:=zQ) (Ki:=Ki) (zR:=zR) (NQ:=NQ) (zT:=zT) (zs:=zs) (zb:=zb) (zH:=zH) (KQ:=KQ) (zx:=zX) (zY:=zY) (zU:=zU) (zZ:=NN) (OR:=OR) (zP:=zP) (yD:=WA) (zv:=zv) (VW:=VW) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·first | exact KY.data.site | (have w0:=KY.data.site; clear * - w0; omega)
 ·first | exact KY.data.site | (have w0:=KY.data.site; clear * - w0; omega)
 ·first | exact KY.data.site | (have w0:=KY.data.site; clear * - w0; omega)
 ·first | exact KY.data.site | (have w0:=KY.data.site; clear * - w0; omega)
 ·rfl
 ·first | exact KY.data.leading | (have w0:=KY.data.leading; clear * - w0; omega)
 ·first | exact KY.data.middle | (have w0:=KY.data.middle; clear * - w0; omega)
 ·first | exact KY.data.factor | (have w0:=KY.data.factor; clear * - w0; omega)
 ·first | exact KY.data.tX | (have w0:=KY.data.tX; clear * - w0; omega)
 ·first | exact KY.data.Sk | (have w0:=KY.data.Sk; clear * - w0; omega)
 ·first | exact KY.data.AD6 | (have w0:=KY.data.AD6; clear * - w0; omega)
 ·first | exact KY.data.oA | (have w0:=KY.data.oA; clear * - w0; omega)
 ·first | exact KY.data.ADp | (have w0:=KY.data.ADp; clear * - w0; omega)
 ·first | exact KY.data.source | (have w0:=KY.data.source; clear * - w0; omega)
 ·first | exact KY.data.source | (have w0:=KY.data.source; clear * - w0; omega)
 ·first | exact KY.data.ABq | (have w0:=KY.data.ABq; clear * - w0; omega)
 ·first | exact KY.data.ABq | (have w0:=KY.data.ABq; clear * - w0; omega)
 ·first | exact KY.data.Px | (have w0:=KY.data.Px; clear * - w0; omega)
 ·first | exact KY.data.Zd | (have w0:=KY.data.Zd; clear * - w0; omega)
 ·first | exact KY.data.ADu | (have w0:=KY.data.ADu; clear * - w0; omega)
 ·first | exact KY.data.polar | (have w0:=KY.data.polar; clear * - w0; omega)
 ·first | exact KY.data.AEc | (have w0:=KY.data.AEc; clear * - w0; omega)
 ·first | exact KY.data.Uu | (have w0:=KY.data.Uu; clear * - w0; omega)
 ·first | exact KY.data.mX | (have w0:=KY.data.mX; clear * - w0; omega)
 ·intro t;have q:=KY.data.AFy t;clear * - q;omega
 ·first | exact KY.bs.1 | (have w0:=KY.bs.1; clear * - w0; omega)
 ·first | exact KY.g0 | (have w0:=KY.g0; clear * - w0; omega)
 ·first | exact KY.g1 | (have w0:=KY.g1; clear * - w0; omega)
 ·first | exact KY.node | (have w0:=KY.node; clear * - w0; omega)
 ·first | exact KY.h0 | (have w0:=KY.h0; clear * - w0; omega)
 ·first | exact KY.hh | (have w0:=KY.hh; clear * - w0; omega)
 ·first | exact KY.tp | (have w0:=KY.tp; clear * - w0; omega)
 ·first | exact KY.ro | (have w0:=KY.ro; clear * - w0; omega)
 ·first | exact KY.WW | (have w0:=KY.WW; clear * - w0; omega)
 ·first | exact KY.AIl | (have w0:=KY.AIl; clear * - w0; omega)
 ·first | exact KY.yr | (have w0:=KY.yr; clear * - w0; omega)
 ·first | exact KY.red | (have w0:=KY.red; clear * - w0; omega)
 ·first | exact cx | (have w0:=cx; clear * - w0; omega)
 ·first | exact cy | (have w0:=cy; clear * - w0; omega)
 ·first | exact cu | (have w0:=cu; clear * - w0; omega)
 ·first | exact cz | (have w0:=cz; clear * - w0; omega)
 ·first | exact cf.1 | (have w0:=cf.1; clear * - w0; omega)
 ·first | exact cf.2.1 | (have w0:=cf.2.1; clear * - w0; omega)
 ·first | exact cf.2.2 | (have w0:=cf.2.2; clear * - w0; omega)
 ·first | exact cg.1 | (have w0:=cg.1; clear * - w0; omega)
 ·first | exact cg.2.1 | (have w0:=cg.2.1; clear * - w0; omega)
 ·first | exact cg.2.2 | (have w0:=cg.2.2; clear * - w0; omega)
 ·first | exact ACr | (have w0:=ACr; clear * - w0; omega)
 ·first | exact non.1 | (have w0:=non.1; clear * - w0; omega)
 ·first | exact non.2.1 | (have w0:=non.2.1; clear * - w0; omega)
 ·first | exact non.2.2.1 | (have w0:=non.2.2.1; clear * - w0; omega)
 ·first | exact non.2.2.2 | (have w0:=non.2.2.2; clear * - w0; omega)
 ·first | exact AAo.1 rfl | (have w0:=AAo.1 rfl; clear * - w0; omega)
 ·first | exact OJ.1 | (have w0:=OJ.1; clear * - w0; omega)
 ·first | exact OJ.2.2 | (have w0:=OJ.2.2; clear * - w0; omega)
 ·first | exact tr.1.1 | (have w0:=tr.1.1; clear * - w0; omega)
 ·first | exact tr.1.2.1 | (have w0:=tr.1.2.1; clear * - w0; omega)
 ·first | exact tr.2.1.1 | (have w0:=tr.2.1.1; clear * - w0; omega)
 ·first | exact tr.2.1.2.1 | (have w0:=tr.2.1.2.1; clear * - w0; omega)
 ·first | exact tr.2.1.2.2 | (have w0:=tr.2.1.2.2; clear * - w0; omega)
 ·first | exact (tr.2.2 rfl).1 | (have w0:=(tr.2.2 rfl).1; clear * - w0; omega)
 ·first | exact (tr.2.2 rfl).2.1 | (have w0:=(tr.2.2 rfl).2.1; clear * - w0; omega)
 ·first | exact ACP | (have w0:=ACP; clear * - w0; omega)
 ·first | exact j0.1.2.1 | (have w0:=j0.1.2.1; clear * - w0; omega)
 ·first | exact j0.1.2.2 | (have w0:=j0.1.2.2; clear * - w0; omega)
 ·first | exact j0.2.1.1 | (have w0:=j0.2.1.1; clear * - w0; omega)
 ·first | exact j0.2.1.2.1 | (have w0:=j0.2.1.2.1; clear * - w0; omega)
 ·first | exact j0.2.2.1.1 | (have w0:=j0.2.2.1.1; clear * - w0; omega)
 ·first | exact j0.2.2.1.2.1 | (have w0:=j0.2.2.1.2.1; clear * - w0; omega)
 ·first | exact j0.2.2.1.2.2 | (have w0:=j0.2.2.1.2.2; clear * - w0; omega)
 ·first | exact j0.2.2.2.1 | (have w0:=j0.2.2.2.1; clear * - w0; omega)
 ·first | exact j0.2.2.2.2.1 | (have w0:=j0.2.2.2.2.1; clear * - w0; omega)
 ·first | exact j0.2.2.2.2.2 | (have w0:=j0.2.2.2.2.2; clear * - w0; omega)
 ·first | exact new.2.1 | (have w0:=new.2.1; clear * - w0; omega)
 ·clear * - d0 Ow ABc site sb ACP lv
  cases PI<;>simp only [uwk,u0s,AqF,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at* <;>omega
 ·clear * - d0 Ow ABc site sb ACP lv
  cases PI<;>simp only [uwk,u0s,AqF,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at* <;>omega
 ·clear * - d0 Ow ABc site sb ACP lv
  cases PI<;>simp only [uwk,u0s,AqF,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at* <;>omega
 ·first | exact MM | (have w0:=MM; clear * - w0; omega)
private theorem Ut (k l s a d o idx tag R H f:ℤ)
 (factor:o=2*d+f) (shift:l%2=f) (source:f=0∨f=1)
 (Wf:(0≤tag)∧(tag≤ idx)) (W2:0≤H) (X3:H+idx≤1)
 (Eue:0≤8*k-2*l-6*s+3*a+4*d-3*o-4*(a%2)+30*idx-16*tag+2*R+4*H)
 (S5:0≤8*k-10*s+3*a+o-4*(a%2)+29*idx-15*tag+2*R+2*H):
  0≤16*k-2*l-16*s+6*a+4*d-2*o-10*(a%2)+60*idx-32*tag+4*R+8*H:=by
 let c0:ℤ:=8*k-2*l-6*s+3*a+4*d-3*o-4*(a%2)+30*idx-16*tag+2*R+4*H
 let c1:ℤ:=8*k-10*s+3*a+o-4*(a%2)+29*idx-15*tag+2*R+2*H
 change 0≤c0 at Eue
 change 0≤c1 at S5
 have mm:(c0+c1)%4=(2*a+3*idx+tag+2*H)%4:=by dsimp only[c0,c1];omega
 have rr:2*(a%2)-2*H-idx+tag≤c0+c1:=by clear * - mm Eue S5 Wf W2 X3;omega
 dsimp only[c0,c1] at rr
 linarith only[rr]
private theorem Wg {active flat pure ABP even deeper top:Bool} {PI:ARr}
 {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8:ℤ}
 (KY:Cell .ha zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw)
 (AAo:AHb .ha zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (tr:ulQ ze zy zF zg Ki KQ LO zP zd False)
 (OJ:uoO za ze zi zm zo zd Ki KQ LO)
 (g:Buf .ha true active flat pure ABP even deeper top PI zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW OR O8):
  0≤3*zk-2*zl+7*zd-4*zo+5*(za%2)+13*zi-8*zb+2*KQ-1*zR+2*zH+1*zv+2*zw:=by
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have zer:=KY.ze rfl
 have yL:=pick.yL rfl
 have new:=pick.new
 simp only [Tag.kM,AML.jJ] at yL
 simp only [Tag.extra] at new
 have bound:=ubP.Trace75.HAgg.MG (ze:=ze) (zi:=zi) (zz:=(za%2)) (za:=za) (zm:=zm) (zh:=zh) (zo:=zo) (zy:=zy) (VT:=NC) (zg:=zg) (zk:=zk) (zl:=zl) (zf:=zF) (LO:=LO) (zd:=zd) (zQ:=zQ) (Ki:=Ki) (zR:=zR) (NQ:=NQ) (zT:=zT) (zs:=zs) (zb:=zb) (zH:=zH) (KQ:=KQ) (zx:=zX) (zY:=zY) (zU:=zU) (zZ:=NN) (OR:=OR) (zv:=zv) (zw:=zw) (YM:=YM)
  (h0:=by have a:=KY.data.site;omega)
  (h1:=by have a:=KY.data.site;omega)
  (h2:=by have a:=KY.data.site;omega)
  (h3:=by have a:=KY.data.site;omega)
  (h4:=rfl)
  (h6:=KY.data.leading)
  (h7:=KY.data.middle)
  (h8:=KY.data.factor)
  (h9:=KY.data.tX)
  (TD:=KY.data.Sk)
  (Qr:=KY.data.AD6)
  (UJ:=KY.data.oA)
  (yR:=KY.data.ADp)
  (YF:=by have a:=KY.data.ABq;omega)
  (Vd:=by have a:=KY.data.ABq;omega)
  (Wr:=KY.data.Zd)
  (W3:=KY.data.ADu)
  (Pb:=KY.data.polar)
  (YH:=KY.data.AEc)
  (h23:=KY.data.Uu)
  (h24:=by have a:=KY.data.mX;omega)
  (h26:=KY.bs.1)
  (h27:=KY.bs.2)
  (h28:=KY.g0)
  (h30:=KY.node)
  (h32:=KY.s0)
  (h33:=fun h=>KY.Ov h.1 h.2)
  (h34:=KY.h0)
  (h35:=KY.hc)
  (h36:=KY.hh)
  (h37:=KY.tp)
  (h38:=KY.ro)
  (h39:=fun h=>KY.one h.1 h.2.1 h.2.2)
  (h40:=KY.WW)
  (h42:=KY.yr)
  (h43:=KY.red)
  (h44:=cx)
  (h45:=cy)
  (h46:=cu)
  (h47:=cz)
  (h48:=cf.1)
  (h49:=cf.2.1)
  (h50:=cf.2.2)
  (h51:=cg.1)
  (h52:=cg.2.1)
  (h53:=cg.2.2)
  (h58:=zer.1)
  (h59:=zer.2.1)
  (h60:=zer.2.2.1)
  (h62:=zer.2.2.2.2.1)
  (h63:=zer.2.2.2.2.2)
  (h64:=by have a:=(AAo.2 rfl).1;linarith only[a])
  (h66:=OJ.1)
  (h67:=OJ.2.1)
  (h72:=tr.2.1.1)
  (h73:=tr.2.1.2.1)
  (h74:=tr.2.1.2.2)
  (h75:=new.1.a)
  (h76:=yL.2.1)
  (h77:=new.1.c)
  (h78:=new.1.d)
  (h79:=new.1.e)
  (h80:=new.1.f)
  (h81:=yL.2.2.2)
  (h83:=new.2.1.AFb)
  (h84:=new.2.1.y₀)
  (h85:=new.2.1.Kl)
  (h86:=new.2.1.BGU)
  (h87:=new.2.2)
  (h89:=by have a:=g.g61;simp only [ue7] at a;linarith only[a])
  (h90:=by have a:=g.g62;simp only [ufS] at a;linarith only[a])
  (h94:=by have a:=g.g71 true;simp only [ufY,if_true] at a;linarith only[a])
 linarith only[bound]
private theorem Ua {flag active deeper top:Bool} {PI:ARr}
 {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8 WA:ℤ}

 (KY:Cell Tag.nq zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw)
 (AAo:AHb Tag.nq zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:Tag.nq.zero=false→zd+2*min zg Ki≤zP)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd (Tag.nq.zero=false))
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (ACP:zs=max 0 (-WA))
 (joint:Tag.nq.zero=false→uoL zo zl zg Ki KQ LO zR zT zP zd WA)
 (OJ:uoO za ze zi zm zo zd Ki KQ LO)
 (deep:(Tag.nq=.nq∨Tag.nq=.nr)→uwk true true false zR zT VW)
 (g:Buf Tag.nq flag active true true false true deeper top PI zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW OR O8)
 (EHs:0≤ufq .nq5_g8_2 zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW OR O8):0≤4*zk-1*zl-4*zs+1*za+1*zd-1*(za%2)+14*zi-4*zb+1*zP+1*zw:=by
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have non:=KY.nz rfl
 have j0:=joint rfl
 have d0:=deep (by simp)
 have new:=pick.new
 simp only [Tag.extra] at new
 have bound:=ubP.Trace75.B76gF.MG (ze:=ze) (zi:=zi) (zz:=(za%2)) (za:=za) (zm:=zm) (zh:=zh) (zo:=zo) (zy:=zy) (VT:=NC) (zg:=zg) (zk:=zk) (zl:=zl) (zf:=zF) (LO:=LO) (zd:=zd) (zQ:=zQ) (Ki:=Ki) (zR:=zR) (NQ:=NQ) (zT:=zT) (zs:=zs) (zb:=zb) (zH:=zH) (KQ:=KQ) (zx:=zX) (zY:=zY) (zU:=zU) (zZ:=NN) (OR:=OR) (zP:=zP) (yD:=WA) (zw:=zw) (VW:=VW)
  (h0:=by have a:=KY.data.site;clear * - a;omega)
  (h1:=by have a:=KY.data.site;clear * - a;omega)
  (h2:=by have a:=KY.data.site;clear * - a;omega)
  (h3:=by have a:=KY.data.site;clear * - a;omega)
  (h4:=rfl)
  (h6:=KY.data.leading)
  (h7:=KY.data.middle)
  (h8:=KY.data.factor)
  (h9:=KY.data.tX)
  (TD:=KY.data.Sk)
  (Qr:=KY.data.AD6)
  (UJ:=KY.data.oA)
  (yR:=KY.data.ADp)
  (Zl:=by have a:=KY.data.source;clear * - a;omega)
  (vX:=by have a:=KY.data.source;clear * - a;omega)
  (YF:=by have a:=KY.data.ABq;clear * - a;omega)
  (Vd:=by have a:=KY.data.ABq;clear * - a;omega)
  (Qe:=KY.data.Px)
  (Wr:=KY.data.Zd)
  (W3:=KY.data.ADu)
  (Pb:=KY.data.polar)
  (YH:=KY.data.AEc)
  (h23:=KY.data.Uu)
  (h24:=by have a:=KY.data.mX;clear * - a;omega)
  (h25:=by intro t;have q:=KY.data.AFy t;clear * - q;omega)
  (h27:=KY.bs.2)
  (h28:=KY.g0)
  (h29:=KY.g1)
  (h30:=KY.node)
  (h33:=fun h=>KY.Ov h.1 h.2)
  (h34:=KY.h0)
  (h35:=KY.hc)
  (h36:=KY.hh)
  (h37:=KY.tp)
  (h38:=KY.ro)
  (h39:=fun h=>KY.one h.1 h.2.1 h.2.2)
  (h40:=KY.WW)
  (h41:=KY.AIl)
  (h42:=KY.yr)
  (h43:=KY.red)
  (h44:=cx)
  (h45:=cy)
  (h46:=cu)
  (h47:=cz)
  (h48:=cf.1)
  (h49:=cf.2.1)
  (h50:=cf.2.2)
  (h51:=cg.1)
  (h53:=cg.2.2)
  (h57:=ACr)
  (h58:=non.1)
  (h59:=non.2.1)
  (h63:=by have a:=(AAo.1 rfl);clear * - a;omega)
  (h67:=OJ.2.2)
  (h73:=tr.2.1.2.2)
  (h75:=(tr.2.2 rfl).2.1)
  (h77:=ACP)
  (h80:=by have a:=j0.1.2.2;clear * - a;omega)
  (h81:=by have a:=j0.2.1.1;clear * - a;omega)
  (h82:=by have a:=j0.2.1.2.1;clear * - a;omega)
  (h84:=by have a:=j0.2.2.1.1;clear * - a;omega)
  (h85:=by have a:=j0.2.2.1.2.1;clear * - a;omega)
  (h86:=by have a:=j0.2.2.1.2.2;clear * - a;omega)
  (h87:=by have a:=j0.2.2.2.1;clear * - a;omega)
  (h89:=by have a:=j0.2.2.2.2.2;clear * - a;omega)
  (h90:=new.2.1)
  (h96:=d0.1.2)
  (B6f:=by have a:=g.g60;simp only [ABY,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;linarith only[a])
  (CZL:=by have a:=g.g62;simp only [ufS,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;linarith only[a])
  (B2u:=by have a:=g.g63;simp only [ufP,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;linarith only[a])
  (COh:=by have a:=g.g65;simp only [ufK,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;linarith only[a])
  (CfC:=by have a:=g.g67;simp only [ufH,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;linarith only[a])
  (B6g:=by have a:=EHs;simp only [ufq,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;linarith only[a])
  (D7C:=by have a:=g.g68;simp only [ufQ,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;linarith only[a])
  (FRZ:=by have a:=g.g70;simp only [ufL,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;linarith only[a])
 linarith only[bound]
theorem Ohs {flag active top:Bool} {PI:ARr}
 {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8 WA:ℤ}

 (KY:Cell Tag.nr zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw) (AAo:AHb Tag.nr zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (det:ulN Tag.nr flag active (zk+4*zH) zo zl za zg KQ zR zT zv zw YM)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:Tag.nr.zero=false→zd+2*min zg Ki≤zP)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd (Tag.nr.zero=false))
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (ACP:zs=max 0 (-WA))
 (joint:Tag.nr.zero=false→uoL zo zl zg Ki KQ LO zR zT zP zd WA)
 (OJ:uoO za ze zi zm zo zd Ki KQ LO)
 (deep:(Tag.nr=.nq∨Tag.nr=.nr)→uwk true true true zR zT VW)
 (Ow:true=true→if false then (zR-zT)%32=0∧(if top then (zR-zT)%64=0 else zR-zT-(zR-zT)%64≤VW) else zR-zT-(zR-zT)%32≤VW)
 (ABc:if true then (Ki-LO)%2=0∧Ki%2=0 else Ki-(Ki-LO)%2≤O8∧Ki-Ki%2≤O8)
 (site:true=true→utv PI Ki LO O8)
 (contract:(Tag.nr=.nq∨Tag.nr=.nr)→true=true→AqF true true true PI Ki LO O8 zR zT WA)
 (g:Buf Tag.nr flag active true true true true false top PI zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW OR O8):0≤12*zk+(-18)*zs+4*za+12*zd+(-4)*(za%2)+52*zi+(-12)*zb+8*KQ+4*zP+2*zT+4*zv+1*VW:=by
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have non:=KY.nz rfl
 have j0:=joint rfl
 have d0:=deep (by simp)
 have sb:=contract (by simp) rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have N8:=g.g60
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at N8
 have Td:=g.g61
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at Td
 have Po:=g.g62
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at Po
 have Pq:=g.g64
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at Pq
 have N2:=g.g65
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at N2
 have Py:=g.g66
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at Py
 have MM:=g.g67
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at MM
 have N4:=g.g68
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at N4
 have Mo:=g.g70
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at Mo
 have MN:=g.g71 false
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at MN
 have M5:=g.g71 true
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at M5
 suffices ans:0≤((((((((((((0+(12*zk))+((-18)*zs))+(4*za))+(12*zd))+((-4)*(za%2)))+(52*zi))+((-12)*zb))+(8*KQ))+(4*zP))+(2*zT))+(4*zv))+(1*VW)) by omega
 refine ubP.TraceL77.AgL.MG (ze:=ze) (zi:=zi) (zz:=(za%2)) (za:=za) (zm:=zm) (zh:=zh) (zo:=zo) (zy:=zy) (VT:=NC) (zg:=zg) (zk:=zk) (zl:=zl) (zf:=zF) (LO:=LO) (zd:=zd) (zQ:=zQ) (Ki:=Ki) (zR:=zR) (NQ:=NQ) (zT:=zT) (zs:=zs) (zb:=zb) (zH:=zH) (KQ:=KQ) (zx:=zX) (zY:=zY) (zU:=zU) (zZ:=NN) (OR:=OR) (zP:=zP) (yD:=WA) (zv:=zv) (VW:=VW) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·first | exact KY.data.site | (have w0:=KY.data.site; clear * - w0; omega)
 ·first | exact KY.data.site | (have w0:=KY.data.site; clear * - w0; omega)
 ·first | exact KY.data.site | (have w0:=KY.data.site; clear * - w0; omega)
 ·first | exact KY.data.site | (have w0:=KY.data.site; clear * - w0; omega)
 ·rfl
 ·exact fun h=>KY.data.ALS h.1 h.2
 ·first | exact KY.data.leading | (have w0:=KY.data.leading; clear * - w0; omega)
 ·first | exact KY.data.middle | (have w0:=KY.data.middle; clear * - w0; omega)
 ·first | exact KY.data.factor | (have w0:=KY.data.factor; clear * - w0; omega)
 ·first | exact KY.data.tX | (have w0:=KY.data.tX; clear * - w0; omega)
 ·first | exact KY.data.Sk | (have w0:=KY.data.Sk; clear * - w0; omega)
 ·first | exact KY.data.AD6 | (have w0:=KY.data.AD6; clear * - w0; omega)
 ·first | exact KY.data.oA | (have w0:=KY.data.oA; clear * - w0; omega)
 ·first | exact KY.data.ADp | (have w0:=KY.data.ADp; clear * - w0; omega)
 ·first | exact KY.data.source | (have w0:=KY.data.source; clear * - w0; omega)
 ·first | exact KY.data.source | (have w0:=KY.data.source; clear * - w0; omega)
 ·first | exact KY.data.ABq | (have w0:=KY.data.ABq; clear * - w0; omega)
 ·first | exact KY.data.ABq | (have w0:=KY.data.ABq; clear * - w0; omega)
 ·first | exact KY.data.Px | (have w0:=KY.data.Px; clear * - w0; omega)
 ·first | exact KY.data.Zd | (have w0:=KY.data.Zd; clear * - w0; omega)
 ·first | exact KY.data.ADu | (have w0:=KY.data.ADu; clear * - w0; omega)
 ·first | exact KY.data.polar | (have w0:=KY.data.polar; clear * - w0; omega)
 ·first | exact KY.data.AEc | (have w0:=KY.data.AEc; clear * - w0; omega)
 ·first | exact KY.data.Uu | (have w0:=KY.data.Uu; clear * - w0; omega)
 ·first | exact KY.data.mX | (have w0:=KY.data.mX; clear * - w0; omega)
 ·intro t;have q:=KY.data.AFy t;clear * - q;omega
 ·first | exact KY.bs.1 | (have w0:=KY.bs.1; clear * - w0; omega)
 ·first | exact KY.bs.2 | (have w0:=KY.bs.2; clear * - w0; omega)
 ·first | exact KY.g0 | (have w0:=KY.g0; clear * - w0; omega)
 ·first | exact KY.g1 | (have w0:=KY.g1; clear * - w0; omega)
 ·first | exact KY.node | (have w0:=KY.node; clear * - w0; omega)
 ·first | exact KY.par | (have w0:=KY.par; clear * - w0; omega)
 ·first | exact KY.s0 | (have w0:=KY.s0; clear * - w0; omega)
 ·exact fun h=>KY.Ov h.1 h.2
 ·first | exact KY.h0 | (have w0:=KY.h0; clear * - w0; omega)
 ·first | exact KY.hc | (have w0:=KY.hc; clear * - w0; omega)
 ·first | exact KY.hh | (have w0:=KY.hh; clear * - w0; omega)
 ·first | exact KY.tp | (have w0:=KY.tp; clear * - w0; omega)
 ·first | exact KY.ro | (have w0:=KY.ro; clear * - w0; omega)
 ·exact fun h=>KY.one h.1 h.2.1 h.2.2
 ·first | exact KY.WW | (have w0:=KY.WW; clear * - w0; omega)
 ·first | exact KY.AIl | (have w0:=KY.AIl; clear * - w0; omega)
 ·first | exact KY.yr | (have w0:=KY.yr; clear * - w0; omega)
 ·first | exact KY.red | (have w0:=KY.red; clear * - w0; omega)
 ·first | exact cx | (have w0:=cx; clear * - w0; omega)
 ·first | exact cy | (have w0:=cy; clear * - w0; omega)
 ·first | exact cu | (have w0:=cu; clear * - w0; omega)
 ·first | exact cz | (have w0:=cz; clear * - w0; omega)
 ·first | exact cf.1 | (have w0:=cf.1; clear * - w0; omega)
 ·first | exact cf.2.1 | (have w0:=cf.2.1; clear * - w0; omega)
 ·first | exact cf.2.2 | (have w0:=cf.2.2; clear * - w0; omega)
 ·first | exact cg.1 | (have w0:=cg.1; clear * - w0; omega)
 ·first | exact cg.2.1 | (have w0:=cg.2.1; clear * - w0; omega)
 ·first | exact cg.2.2 | (have w0:=cg.2.2; clear * - w0; omega)
 ·intro h;exact small h.1 h.2.1 h.2.2.1 (zh/4) (by omega) (by omega)
 ·first | exact ACr | (have w0:=ACr; clear * - w0; omega)
 ·first | exact non.1 | (have w0:=non.1; clear * - w0; omega)
 ·first | exact non.2.1 | (have w0:=non.2.1; clear * - w0; omega)
 ·first | exact non.2.2.2 | (have w0:=non.2.2.2; clear * - w0; omega)
 ·first | exact gd rfl | (have w0:=gd rfl; clear * - w0; omega)
 ·first | exact AAo.1 rfl | (have w0:=AAo.1 rfl; clear * - w0; omega)
 ·intro h;exact pair h.1 h.2.1 (zo/2) (by omega)
 ·first | exact OJ.1 | (have w0:=OJ.1; clear * - w0; omega)
 ·first | exact OJ.2.2 | (have w0:=OJ.2.2; clear * - w0; omega)
 ·first | exact tr.1.1 | (have w0:=tr.1.1; clear * - w0; omega)
 ·first | exact tr.1.2.1 | (have w0:=tr.1.2.1; clear * - w0; omega)
 ·first | exact tr.1.2.2 | (have w0:=tr.1.2.2; clear * - w0; omega)
 ·first | exact tr.2.1.1 | (have w0:=tr.2.1.1; clear * - w0; omega)
 ·first | exact tr.2.1.2.1 | (have w0:=tr.2.1.2.1; clear * - w0; omega)
 ·first | exact tr.2.1.2.2 | (have w0:=tr.2.1.2.2; clear * - w0; omega)
 ·first | exact (tr.2.2 rfl).1 | (have w0:=(tr.2.2 rfl).1; clear * - w0; omega)
 ·first | exact (tr.2.2 rfl).2.1 | (have w0:=(tr.2.2 rfl).2.1; clear * - w0; omega)
 ·first | exact (tr.2.2 rfl).2.2 | (have w0:=(tr.2.2 rfl).2.2; clear * - w0; omega)
 ·first | exact ACP | (have w0:=ACP; clear * - w0; omega)
 ·first | exact j0.1.1 | (have w0:=j0.1.1; clear * - w0; omega)
 ·first | exact j0.1.2.1 | (have w0:=j0.1.2.1; clear * - w0; omega)
 ·first | exact j0.1.2.2 | (have w0:=j0.1.2.2; clear * - w0; omega)
 ·first | exact j0.2.1.1 | (have w0:=j0.2.1.1; clear * - w0; omega)
 ·first | exact j0.2.1.2.1 | (have w0:=j0.2.1.2.1; clear * - w0; omega)
 ·first | exact j0.2.1.2.2 | (have w0:=j0.2.1.2.2; clear * - w0; omega)
 ·first | exact j0.2.2.1.1 | (have w0:=j0.2.2.1.1; clear * - w0; omega)
 ·first | exact j0.2.2.1.2.1 | (have w0:=j0.2.2.1.2.1; clear * - w0; omega)
 ·first | exact j0.2.2.1.2.2 | (have w0:=j0.2.2.1.2.2; clear * - w0; omega)
 ·first | exact j0.2.2.2.1 | (have w0:=j0.2.2.2.1; clear * - w0; omega)
 ·first | exact j0.2.2.2.2.1 | (have w0:=j0.2.2.2.2.1; clear * - w0; omega)
 ·first | exact j0.2.2.2.2.2 | (have w0:=j0.2.2.2.2.2; clear * - w0; omega)
 ·first | exact new.2.1 | (have w0:=new.2.1; clear * - w0; omega)
 ·first | exact pick.quo rfl | (have w0:=pick.quo rfl; clear * - w0; omega)
 ·first | exact new.2.2.a | (have w0:=new.2.2.a; clear * - w0; omega)
 ·first | exact new.2.2.b | (have w0:=new.2.2.b; clear * - w0; omega)
 ·clear * - d0 Ow ABc site sb ACP
  cases PI<;>simp only [uwk,u0s,AqF,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at* <;>omega
 ·clear * - d0 Ow ABc site sb ACP
  cases PI<;>simp only [uwk,u0s,AqF,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at* <;>omega
 ·clear * - d0 Ow ABc site sb ACP
  cases PI<;>simp only [uwk,u0s,AqF,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at* <;>omega
 ·first | exact N8 | (have w0:=N8; clear * - w0; omega)
 ·first | exact Td | (have w0:=Td; clear * - w0; omega)
 ·first | exact Po | (have w0:=Po; clear * - w0; omega)
 ·first | exact Pq | (have w0:=Pq; clear * - w0; omega)
 ·first | exact N2 | (have w0:=N2; clear * - w0; omega)
 ·first | exact Py | (have w0:=Py; clear * - w0; omega)
 ·first | exact MM | (have w0:=MM; clear * - w0; omega)
 ·first | exact N4 | (have w0:=N4; clear * - w0; omega)
 ·first | exact Mo | (have w0:=Mo; clear * - w0; omega)
 ·first | exact MN | (have w0:=MN; clear * - w0; omega)
 ·first | exact M5 | (have w0:=M5; clear * - w0; omega)
private theorem Wl {flag active top:Bool} {PI:ARr}
 {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8 WA:ℤ}

 (KY:Cell Tag.nr zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw) (AAo:AHb Tag.nr zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (det:ulN Tag.nr flag active (zk+4*zH) zo zl za zg KQ zR zT zv zw YM)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:Tag.nr.zero=false→zd+2*min zg Ki≤zP)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd (Tag.nr.zero=false))
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (ACP:zs=max 0 (-WA))
 (joint:Tag.nr.zero=false→uoL zo zl zg Ki KQ LO zR zT zP zd WA)
 (OJ:uoO za ze zi zm zo zd Ki KQ LO)
 (deep:(Tag.nr=.nq∨Tag.nr=.nr)→uwk true true true zR zT VW)
 (Ow:true=true→if false then (zR-zT)%32=0∧(if top then (zR-zT)%64=0 else zR-zT-(zR-zT)%64≤VW) else zR-zT-(zR-zT)%32≤VW)
 (ABc:if true then (Ki-LO)%2=0∧Ki%2=0 else Ki-(Ki-LO)%2≤O8∧Ki-Ki%2≤O8)
 (site:true=true→utv PI Ki LO O8)
 (contract:(Tag.nr=.nq∨Tag.nr=.nr)→true=true→AqF true true true PI Ki LO O8 zR zT WA)
 (g:Buf Tag.nr flag active true true true true false top PI zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW OR O8):0≤8*zP+3*VW-2*zR+6*zT+12*za-34*zb+24*zd+132*zi+30*zk+4*zo-44*zs+12*zv+24*KQ-12*(za%2):=by
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have non:=KY.nz rfl
 have j0:=joint rfl
 have d0:=deep (by simp)
 have sb:=contract (by simp) rfl
 have ps:=site rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have bound:=ubP.Trace75.Mixed76gL.MG (ze:=ze) (zi:=zi) (zz:=(za%2)) (za:=za) (zm:=zm) (zh:=zh) (zo:=zo) (zy:=zy) (VT:=NC) (zg:=zg) (zk:=zk) (zl:=zl) (zf:=zF) (LO:=LO) (zd:=zd) (zQ:=zQ) (Ki:=Ki) (zR:=zR) (NQ:=NQ) (zT:=zT) (zs:=zs) (zb:=zb) (zH:=zH) (KQ:=KQ) (zx:=zX) (zY:=zY) (zU:=zU) (zZ:=NN) (OR:=OR) (zP:=zP) (yD:=WA) (zv:=zv) (VW:=VW)
  (h0:=by have a:=KY.data.site; clear * - a; omega)
  (h1:=by have a:=KY.data.site; clear * - a; omega)
  (h2:=by have a:=KY.data.site; clear * - a; omega)
  (h3:=by have a:=KY.data.site; clear * - a; omega)
  (h4:=rfl)
  (h6:=KY.data.leading)
  (h7:=KY.data.middle)
  (h8:=KY.data.factor)
  (h9:=KY.data.tX)
  (TD:=KY.data.Sk)
  (Qr:=KY.data.AD6)
  (UJ:=KY.data.oA)
  (yR:=KY.data.ADp)
  (Zl:=by have a:=KY.data.source; clear * - a; omega)
  (vX:=by have a:=KY.data.source; clear * - a; omega)
  (YF:=by have a:=KY.data.ABq; clear * - a; omega)
  (Vd:=by have a:=KY.data.ABq; clear * - a; omega)
  (Qe:=KY.data.Px)
  (Wr:=KY.data.Zd)
  (W3:=KY.data.ADu)
  (Pb:=KY.data.polar)
  (YH:=KY.data.AEc)
  (h23:=KY.data.Uu)
  (h24:=by have a:=KY.data.mX; clear * - a; omega)
  (h25:=by intro t;have q:=KY.data.AFy t;clear * - q;omega)
  (h26:=KY.bs.1)
  (h27:=KY.bs.2)
  (h28:=KY.g0)
  (h29:=KY.g1)
  (h30:=KY.node)
  (h32:=KY.s0)
  (h33:=fun h=>KY.Ov h.1 h.2)
  (h34:=KY.h0)
  (h35:=KY.hc)
  (h36:=KY.hh)
  (h37:=KY.tp)
  (h38:=KY.ro)
  (h39:=fun h=>KY.one h.1 h.2.1 h.2.2)
  (h40:=KY.WW)
  (h41:=KY.AIl)
  (h42:=KY.yr)
  (h43:=KY.red)
  (h44:=cx)
  (h45:=cy)
  (h46:=cu)
  (h47:=cz)
  (h48:=cf.1)
  (h49:=cf.2.1)
  (h50:=cf.2.2)
  (h51:=cg.1)
  (h52:=cg.2.1)
  (h53:=cg.2.2)
  (h57:=ACr)
  (h58:=non.1)
  (h59:=non.2.1)
  (h61:=non.2.2.2)
  (h62:=gd rfl)
  (h63:=by have a:=(AAo.1 rfl); clear * - a; omega)
  (h65:=OJ.1)
  (h66:=OJ.2.1)
  (h67:=OJ.2.2)
  (h68:=tr.1.1)
  (h69:=tr.1.2.1)
  (h70:=tr.1.2.2)
  (h71:=tr.2.1.1)
  (h72:=tr.2.1.2.1)
  (h73:=tr.2.1.2.2)
  (h74:=(tr.2.2 rfl).1)
  (h75:=(tr.2.2 rfl).2.1)
  (h76:=(tr.2.2 rfl).2.2)
  (h77:=ACP)
  (h78:=by have a:=j0.1.1; clear * - a; omega)
  (h79:=by have a:=j0.1.2.1; clear * - a; omega)
  (h80:=by have a:=j0.1.2.2; clear * - a; omega)
  (h81:=by have a:=j0.2.1.1; clear * - a; omega)
  (h83:=by have a:=j0.2.1.2.2; clear * - a; omega)
  (h84:=by have a:=j0.2.2.1.1; clear * - a; omega)
  (h85:=by have a:=j0.2.2.1.2.1; clear * - a; omega)
  (h86:=by have a:=j0.2.2.1.2.2; clear * - a; omega)
  (h87:=by have a:=j0.2.2.2.1; clear * - a; omega)
  (h88:=by have a:=j0.2.2.2.2.1; clear * - a; omega)
  (h89:=by have a:=j0.2.2.2.2.2; clear * - a; omega)
  (h90:=new.2.1)
  (h91:=pick.quo rfl)
  (h92:=new.2.2.a)
  (h93:=new.2.2.b)
  (h94:=d0.2 rfl rfl)
  (h95:=Ow rfl)
  (h96:=ABc.2)
  (h99:=by have a:=g.g61;simp only [ue7,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;linarith only[a])
  (B6f:=by have a:=g.g62;simp only [ufS,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;linarith only[a])
  (B2u:=by have a:=g.g65;simp only [ufK,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;linarith only[a])
  (DIX:=by have a:=g.g66;simp only [ufb,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;linarith only[a])
  (COh:=by have a:=g.g67;simp only [ufH,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;linarith only[a])
  (DIY:=by have a:=g.g68;simp only [ufQ,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;linarith only[a])
  (CfC:=by have a:=g.g70;simp only [ufL,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;linarith only[a])
  (DIZ:=by have a:=g.g71 false;simp only [ufY,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;linarith only[a])
  (B6g:=by have a:=g.g71 true;simp only [ufY,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;linarith only[a])
 linarith only[bound]

private theorem Uv {flag active flat pure ABP even deeper top:Bool} {PI:ARr} 
 {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8 WA:ℤ}
 (KY:Cell Tag.lg zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw) (AAo:AHb Tag.lg zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (det:ulN Tag.lg flag active (zk+4*zH) zo zl za zg KQ zR zT zv zw YM)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:Tag.lg.zero=false→zd+2*min zg Ki≤zP)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd (Tag.lg.zero=false))
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (ACP:zs=max 0 (-WA))
 (joint:Tag.lg.zero=false→uoL zo zl zg Ki KQ LO zR zT zP zd WA)
 (OJ:uoO za ze zi zm zo zd Ki KQ LO)
 (deep:(Tag.lg=.nq∨Tag.lg=.nr)→uwk flat pure ABP zR zT VW)
 (Ow:ABP=true→if deeper then (zR-zT)%32=0∧(if top then (zR-zT)%64=0 else zR-zT-(zR-zT)%64≤VW) else zR-zT-(zR-zT)%32≤VW)
 (ABc:if even then (Ki-LO)%2=0∧Ki%2=0 else Ki-(Ki-LO)%2≤O8∧Ki-Ki%2≤O8)
 (site:even=true→utv PI Ki LO O8)
 (contract:(Tag.lg=.nq∨Tag.lg=.nr)→flat=true→AqF even pure ABP PI Ki LO O8 zR zT WA)
 (g:Buf Tag.lg flag active flat pure ABP even deeper top PI zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW OR O8)
 (BK8:0≤ufq .logarithm0_0 zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW OR O8):0≤1*zk-1*zl+5*zi-1*zb+1*zv:=by
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have zer:=KY.ze rfl
 have yL:=pick.yL rfl
 simp only[Tag.kM,AML.jJ] at yL
 have bound:=ubP.Trace75.Extra76f4.MG (ze:=ze) (zi:=zi) (zz:=(za%2)) (za:=za) (zm:=zm) (zh:=zh) (zo:=zo) (zy:=zy) (VT:=NC) (zg:=zg) (zk:=zk) (zl:=zl) (zf:=zF) (LO:=LO) (zd:=zd) (zQ:=zQ) (Ki:=Ki) (zR:=zR) (NQ:=NQ) (zT:=zT) (zs:=zs) (zb:=zb) (zH:=zH) (KQ:=KQ) (zx:=zX) (zY:=zY) (zU:=zU) (zZ:=NN) (OR:=OR) (zv:=zv)
  (h0:=by have a:=KY.data.site;clear * - a;omega)
  (h1:=by have a:=KY.data.site;clear * - a;omega)
  (h3:=by have a:=KY.data.site;clear * - a;omega)
  (h4:=rfl)
  (h6:=KY.data.leading)
  (h7:=KY.data.middle)
  (h8:=KY.data.factor)
  (h9:=KY.data.tX)
  (TD:=KY.data.Sk)
  (UJ:=KY.data.oA)
  (yR:=KY.data.ADp)
  (Wr:=KY.data.Zd)
  (h23:=KY.data.Uu)
  (h27:=KY.bs.2)
  (h28:=KY.g0)
  (h30:=KY.node)
  (h33:=fun h=>KY.Ov h.1 h.2)
  (h34:=KY.h0)
  (h35:=KY.hc)
  (h38:=KY.ro)
  (h39:=fun h=>KY.one h.1 h.2.1 h.2.2)
  (h43:=KY.red)
  (h44:=cx)
  (h45:=cy)
  (h48:=cf.1)
  (h58:=zer.1)
  (h59:=zer.2.1)
  (h60:=zer.2.2.1)
  (h63:=zer.2.2.2.2.2)
  (h64:=by have a:=(AAo.2 rfl).1;clear * - a;omega)
  (h74:=tr.2.1.2.2)
  (h76:=by have a:=yL.2.1;clear * - a;omega)
  (h77:=by have a:=yL.2.2;clear * - a;omega)
  (h78:=by first | (have a:=g.g60;simp only[ABY,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;linarith only[a]) | (have a:=g.g61;simp only[ue7,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;linarith only[a]))
  (h79:=by have a:=BK8;simp only[ufq,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;linarith only[a])
 linarith only[bound]

private theorem V1 {flag active:Bool} {PI:ARr} (lv:utO PI)
 {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8 WA:ℤ}
 (KY:Cell Tag.nq zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw) (AAo:AHb Tag.nq zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (det:ulN Tag.nq flag active (zk+4*zH) zo zl za zg KQ zR zT zv zw YM)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:Tag.nq.zero=false→zd+2*min zg Ki≤zP)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd (Tag.nq.zero=false))
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (ACP:zs=max 0 (-WA))
 (joint:Tag.nq.zero=false→uoL zo zl zg Ki KQ LO zR zT zP zd WA)
 (OJ:uoO za ze zi zm zo zd Ki KQ LO)
 (deep:(Tag.nq=.nq∨Tag.nq=.nr)→uwk true true true zR zT VW)
 (Ow:true=true→if true then (zR-zT)%32=0∧(if false then (zR-zT)%64=0 else zR-zT-(zR-zT)%64≤VW) else zR-zT-(zR-zT)%32≤VW)
 (ABc:if true then (Ki-LO)%2=0∧Ki%2=0 else Ki-(Ki-LO)%2≤O8∧Ki-Ki%2≤O8)
 (site:true=true→utv PI Ki LO O8)
 (contract:(Tag.nq=.nq∨Tag.nq=.nr)→true=true→AqF true true true PI Ki LO O8 zR zT WA)
 (g:Buf Tag.nq flag active true true true true true false PI zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW OR O8):0≤3*zk-1*zl-2*zs+1*zd+1*zo+12*zi+3*zP-2*zR+2*zH+2*zT+2*zw:=by
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have non:=KY.nz rfl
 have j0:=joint rfl
 have new:=pick.new
 simp only[Tag.extra] at new
 have d0:=deep (by simp)
 have sb:=contract (by simp) rfl
 have bound:=ubP.Trace75.Extra76f8.MG (ze:=ze) (zi:=zi) (zz:=(za%2)) (za:=za) (zm:=zm) (zh:=zh) (zo:=zo) (zy:=zy) (VT:=NC) (zg:=zg) (zk:=zk) (zl:=zl) (zf:=zF) (LO:=LO) (zd:=zd) (zQ:=zQ) (Ki:=Ki) (zR:=zR) (NQ:=NQ) (zT:=zT) (zs:=zs) (zb:=zb) (zH:=zH) (KQ:=KQ) (zx:=zX) (zY:=zY) (zU:=zU) (zZ:=NN) (OR:=OR) (zP:=zP) (yD:=WA) (zw:=zw) (VW:=VW)
  (h0:=by have a:=KY.data.site;clear * - a;omega)
  (h1:=by have a:=KY.data.site;clear * - a;omega)
  (h2:=by have a:=KY.data.site;clear * - a;omega)
  (h3:=by have a:=KY.data.site;clear * - a;omega)
  (h4:=rfl)
  (h6:=KY.data.leading)
  (h7:=KY.data.middle)
  (h8:=KY.data.factor)
  (h9:=KY.data.tX)
  (TD:=KY.data.Sk)
  (Qr:=KY.data.AD6)
  (UJ:=KY.data.oA)
  (yR:=KY.data.ADp)
  (Zl:=by have a:=KY.data.source;clear * - a;omega)
  (vX:=by have a:=KY.data.source;clear * - a;omega)
  (YF:=by have a:=KY.data.ABq;clear * - a;omega)
  (Vd:=by have a:=KY.data.ABq;clear * - a;omega)
  (Qe:=KY.data.Px)
  (Wr:=KY.data.Zd)
  (W3:=KY.data.ADu)
  (Pb:=KY.data.polar)
  (YH:=KY.data.AEc)
  (h23:=KY.data.Uu)
  (h24:=by have a:=KY.data.mX;clear * - a;omega)
  (h25:=by intro t;have q:=KY.data.AFy t;clear * - q;omega)
  (h26:=KY.bs.1)
  (h28:=KY.g0)
  (h29:=KY.g1)
  (h30:=KY.node)
  (h34:=KY.h0)
  (h35:=KY.hc)
  (h36:=KY.hh)
  (h37:=KY.tp)
  (h38:=KY.ro)
  (h40:=KY.WW)
  (h41:=KY.AIl)
  (h42:=KY.yr)
  (h43:=KY.red)
  (h44:=cx)
  (h45:=cy)
  (h46:=cu)
  (h47:=cz)
  (h48:=cf.1)
  (h49:=cf.2.1)
  (h50:=cf.2.2)
  (h51:=cg.1)
  (h52:=cg.2.1)
  (h53:=cg.2.2)
  (h57:=ACr)
  (h58:=non.1)
  (h59:=non.2.1)
  (h60:=non.2.2.1)
  (h63:=by have a:=(AAo.1 rfl);clear * - a;omega)
  (h65:=OJ.1)
  (h66:=OJ.2.1)
  (h67:=OJ.2.2)
  (h68:=tr.1.1)
  (h69:=tr.1.2.1)
  (h70:=tr.1.2.2)
  (h71:=tr.2.1.1)
  (h72:=tr.2.1.2.1)
  (h73:=tr.2.1.2.2)
  (h74:=(tr.2.2 rfl).1)
  (h75:=(tr.2.2 rfl).2.1)
  (h76:=(tr.2.2 rfl).2.2)
  (h77:=ACP)
  (h78:=by have a:=j0.1.1;clear * - a;omega)
  (h79:=by have a:=j0.1.2.1;clear * - a;omega)
  (h80:=by have a:=j0.1.2.2;clear * - a;omega)
  (h82:=by have a:=j0.2.1.2.1;clear * - a;omega)
  (h83:=by have a:=j0.2.1.2.2;clear * - a;omega)
  (h84:=by have a:=j0.2.2.1.1;clear * - a;omega)
  (h86:=by have a:=j0.2.2.1.2.2;clear * - a;omega)
  (h87:=by have a:=j0.2.2.2.1;clear * - a;omega)
  (h88:=by have a:=j0.2.2.2.2.1;clear * - a;omega)
  (h89:=by have a:=j0.2.2.2.2.2;clear * - a;omega)
  (h90:=new.2.1)
  (h92:=new.2.2.AFb)
  (h93:=new.2.2.y₀)
  (h95:=new.2.2.BGU)
  (h96:=by clear * - d0 Ow ABc site sb ACP lv; cases PI <;> simp only [uwk,u0s,AqF,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega)
  (h98:=by clear * - d0 Ow ABc site sb ACP lv; cases PI <;> simp only [uwk,u0s,AqF,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega)
  (B6f:=by first | (have a:=g.g60;simp only[ABY,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;linarith only[a]) | (have a:=g.g61;simp only[ue7,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;linarith only[a]))
  (CZL:=by have a:=g.g62;simp only[ufS,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;linarith only[a])
  (B2u:=by have a:=g.g63;simp only[ufP,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;linarith only[a])
  (COh:=by have a:=g.g65;simp only[ufK,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;linarith only[a])
  (CfC:=by have a:=g.g67;simp only[ufH,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;linarith only[a])
  (B6g:=by have a:=g.g68;simp only[ufQ,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;linarith only[a])
  (D7C:=by have a:=g.g70;simp only[ufL,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;linarith only[a])
  (DeK:=by have a:=g.g71 false;simp only[ufY,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;linarith only[a])
 linarith only[bound]

private theorem V2 {flag active:Bool} 
 {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8 WA:ℤ}
 (KY:Cell Tag.nq zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw) (AAo:AHb Tag.nq zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (det:ulN Tag.nq flag active (zk+4*zH) zo zl za zg KQ zR zT zv zw YM)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:Tag.nq.zero=false→zd+2*min zg Ki≤zP)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd (Tag.nq.zero=false))
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (ACP:zs=max 0 (-WA))
 (joint:Tag.nq.zero=false→uoL zo zl zg Ki KQ LO zR zT zP zd WA)
 (OJ:uoO za ze zi zm zo zd Ki KQ LO)
 (deep:(Tag.nq=.nq∨Tag.nq=.nr)→uwk true true true zR zT VW)
 (Ow:true=true→if true then (zR-zT)%32=0∧(if false then (zR-zT)%64=0 else zR-zT-(zR-zT)%64≤VW) else zR-zT-(zR-zT)%32≤VW)
 (ABc:if true then (Ki-LO)%2=0∧Ki%2=0 else Ki-(Ki-LO)%2≤O8∧Ki-Ki%2≤O8)
 (site:true=true→utv .two Ki LO O8)
 (contract:(Tag.nq=.nq∨Tag.nq=.nr)→true=true→AqF true true true .two Ki LO O8 zR zT WA)
 (g:Buf Tag.nq flag active true true true true true false .two zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW OR O8)
 (BK8:0≤ufq .nq2_low_s2_0 zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW OR O8):0≤1*zk-4*zl+2*za+11*zd-2*zo-2*(za%2)+12*zi+6*zP-1*zR+3*zT+2*zw+24*O8:=by
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have non:=KY.nz rfl
 have j0:=joint rfl
 have new:=pick.new
 simp only[Tag.extra] at new
 have d0:=deep (by simp)
 have sb:=contract (by simp) rfl
 have bound:=ubP.Trace75.Extra76f9.MG (ze:=ze) (zi:=zi) (zz:=(za%2)) (za:=za) (zm:=zm) (zh:=zh) (zo:=zo) (zy:=zy) (VT:=NC) (zg:=zg) (zk:=zk) (zl:=zl) (zf:=zF) (LO:=LO) (zd:=zd) (zQ:=zQ) (Ki:=Ki) (zR:=zR) (NQ:=NQ) (zT:=zT) (zs:=zs) (zb:=zb) (zH:=zH) (KQ:=KQ) (zx:=zX) (zY:=zY) (zU:=zU) (zZ:=NN) (OR:=OR) (zP:=zP) (yD:=WA) (zw:=zw) (VW:=VW) (O8:=O8)
  (h0:=by have a:=KY.data.site;clear * - a;omega)
  (h1:=by have a:=KY.data.site;clear * - a;omega)
  (h2:=by have a:=KY.data.site;clear * - a;omega)
  (h3:=by have a:=KY.data.site;clear * - a;omega)
  (h4:=rfl)
  (h6:=KY.data.leading)
  (h7:=KY.data.middle)
  (h8:=KY.data.factor)
  (h9:=KY.data.tX)
  (TD:=KY.data.Sk)
  (Qr:=KY.data.AD6)
  (UJ:=KY.data.oA)
  (yR:=KY.data.ADp)
  (Zl:=by have a:=KY.data.source;clear * - a;omega)
  (vX:=by have a:=KY.data.source;clear * - a;omega)
  (Qe:=KY.data.Px)
  (Wr:=KY.data.Zd)
  (W3:=KY.data.ADu)
  (Pb:=KY.data.polar)
  (YH:=KY.data.AEc)
  (h23:=KY.data.Uu)
  (h24:=by have a:=KY.data.mX;clear * - a;omega)
  (h25:=by intro t;have q:=KY.data.AFy t;clear * - q;omega)
  (h26:=KY.bs.1)
  (h28:=KY.g0)
  (h29:=KY.g1)
  (h30:=KY.node)
  (h31:=KY.par)
  (h32:=KY.s0)
  (h34:=KY.h0)
  (h35:=KY.hc)
  (h36:=KY.hh)
  (h37:=KY.tp)
  (h38:=KY.ro)
  (h40:=KY.WW)
  (h41:=KY.AIl)
  (h42:=KY.yr)
  (h43:=KY.red)
  (h44:=cx)
  (h45:=cy)
  (h46:=cu)
  (h47:=cz)
  (h48:=cf.1)
  (h49:=cf.2.1)
  (h50:=cf.2.2)
  (h51:=cg.1)
  (h52:=cg.2.1)
  (h53:=cg.2.2)
  (h57:=ACr)
  (h58:=non.1)
  (h59:=non.2.1)
  (h61:=non.2.2.2)
  (h63:=by have a:=(AAo.1 rfl);clear * - a;omega)
  (h65:=OJ.1)
  (h66:=OJ.2.1)
  (h67:=OJ.2.2)
  (h68:=tr.1.1)
  (h69:=tr.1.2.1)
  (h70:=tr.1.2.2)
  (h71:=tr.2.1.1)
  (h72:=tr.2.1.2.1)
  (h73:=tr.2.1.2.2)
  (h74:=(tr.2.2 rfl).1)
  (h75:=(tr.2.2 rfl).2.1)
  (h76:=(tr.2.2 rfl).2.2)
  (h77:=ACP)
  (h78:=by have a:=j0.1.1;clear * - a;omega)
  (h79:=by have a:=j0.1.2.1;clear * - a;omega)
  (h80:=by have a:=j0.1.2.2;clear * - a;omega)
  (h81:=by have a:=j0.2.1.1;clear * - a;omega)
  (h82:=by have a:=j0.2.1.2.1;clear * - a;omega)
  (h83:=by have a:=j0.2.1.2.2;clear * - a;omega)
  (h84:=by have a:=j0.2.2.1.1;clear * - a;omega)
  (h85:=by have a:=j0.2.2.1.2.1;clear * - a;omega)
  (h86:=by have a:=j0.2.2.1.2.2;clear * - a;omega)
  (h87:=by have a:=j0.2.2.2.1;clear * - a;omega)
  (h88:=by have a:=j0.2.2.2.2.1;clear * - a;omega)
  (h89:=by have a:=j0.2.2.2.2.2;clear * - a;omega)
  (h90:=new.2.1)
  (h92:=new.2.2.AFb)
  (h93:=new.2.2.y₀)
  (h94:=new.2.2.Kl)
  (h95:=new.2.2.BGU)
  (h96:=by clear * - d0 Ow ABc site sb ACP; simp only [uwk,u0s,AqF,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega)
  (B6f:=by clear * - d0 Ow ABc site sb ACP; simp only [uwk,u0s,AqF,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega)
  (B2u:=by clear * - d0 Ow ABc site sb ACP; simp only [uwk,u0s,AqF,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega)
  (DIX:=by clear * - d0 Ow ABc site sb ACP; simp only [uwk,u0s,AqF,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega)
  (COh:=by clear * - d0 Ow ABc site sb ACP; simp only [uwk,u0s,AqF,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega)
  (DIY:=by clear * - d0 Ow ABc site sb ACP; simp only [uwk,u0s,AqF,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega)
  (CfC:=by first | (have a:=g.g60;simp only[ABY,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;linarith only[a]) | (have a:=g.g61;simp only[ue7,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;linarith only[a]))
  (DIZ:=by have a:=g.g62;simp only[ufS,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;linarith only[a])
  (B6g:=by have a:=g.g63;simp only[ufP,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;linarith only[a])
  (DeK:=by have a:=g.g65;simp only[ufK,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;linarith only[a])
  (D7D:=by have a:=g.g67;simp only[ufH,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;linarith only[a])
  (Ed4:=by have a:=BK8;simp only[ufq,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;linarith only[a])
  (Drp:=by have a:=g.g68;simp only[ufQ,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;linarith only[a])
  (F1i:=by have a:=g.g70;simp only[ufL,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;linarith only[a])
  (MDr:=by have a:=g.g71 false;simp only[ufY,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;linarith only[a])
 linarith only[bound]

private theorem V3 {flag active:Bool} {PI:ARr} (lv:utO PI)
 {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8 WA:ℤ}
 (KY:Cell Tag.nq zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw) (AAo:AHb Tag.nq zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (det:ulN Tag.nq flag active (zk+4*zH) zo zl za zg KQ zR zT zv zw YM)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:Tag.nq.zero=false→zd+2*min zg Ki≤zP)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd (Tag.nq.zero=false))
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (ACP:zs=max 0 (-WA))
 (joint:Tag.nq.zero=false→uoL zo zl zg Ki KQ LO zR zT zP zd WA)
 (OJ:uoO za ze zi zm zo zd Ki KQ LO)
 (deep:(Tag.nq=.nq∨Tag.nq=.nr)→uwk true true true zR zT VW)
 (Ow:true=true→if true then (zR-zT)%32=0∧(if true then (zR-zT)%64=0 else zR-zT-(zR-zT)%64≤VW) else zR-zT-(zR-zT)%32≤VW)
 (ABc:if true then (Ki-LO)%2=0∧Ki%2=0 else Ki-(Ki-LO)%2≤O8∧Ki-Ki%2≤O8)
 (site:true=true→utv PI Ki LO O8)
 (contract:(Tag.nq=.nq∨Tag.nq=.nr)→true=true→AqF true true true PI Ki LO O8 zR zT WA)
 (g:Buf Tag.nq flag active true true true true true true PI zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW OR O8):0≤3*zk-1*zl-2*zs+1*zd+1*zo+12*zi+3*zP-2*zR+2*zH+2*zT+2*zw:=by
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have non:=KY.nz rfl
 have j0:=joint rfl
 have new:=pick.new
 simp only[Tag.extra] at new
 have d0:=deep (by simp)
 have sb:=contract (by simp) rfl
 have bound:=ubP.Trace75.Extra76f8.MG (ze:=ze) (zi:=zi) (zz:=(za%2)) (za:=za) (zm:=zm) (zh:=zh) (zo:=zo) (zy:=zy) (VT:=NC) (zg:=zg) (zk:=zk) (zl:=zl) (zf:=zF) (LO:=LO) (zd:=zd) (zQ:=zQ) (Ki:=Ki) (zR:=zR) (NQ:=NQ) (zT:=zT) (zs:=zs) (zb:=zb) (zH:=zH) (KQ:=KQ) (zx:=zX) (zY:=zY) (zU:=zU) (zZ:=NN) (OR:=OR) (zP:=zP) (yD:=WA) (zw:=zw) (VW:=VW)
  (h0:=by have a:=KY.data.site;clear * - a;omega)
  (h1:=by have a:=KY.data.site;clear * - a;omega)
  (h2:=by have a:=KY.data.site;clear * - a;omega)
  (h3:=by have a:=KY.data.site;clear * - a;omega)
  (h4:=rfl)
  (h6:=KY.data.leading)
  (h7:=KY.data.middle)
  (h8:=KY.data.factor)
  (h9:=KY.data.tX)
  (TD:=KY.data.Sk)
  (Qr:=KY.data.AD6)
  (UJ:=KY.data.oA)
  (yR:=KY.data.ADp)
  (Zl:=by have a:=KY.data.source;clear * - a;omega)
  (vX:=by have a:=KY.data.source;clear * - a;omega)
  (YF:=by have a:=KY.data.ABq;clear * - a;omega)
  (Vd:=by have a:=KY.data.ABq;clear * - a;omega)
  (Qe:=KY.data.Px)
  (Wr:=KY.data.Zd)
  (W3:=KY.data.ADu)
  (Pb:=KY.data.polar)
  (YH:=KY.data.AEc)
  (h23:=KY.data.Uu)
  (h24:=by have a:=KY.data.mX;clear * - a;omega)
  (h25:=by intro t;have q:=KY.data.AFy t;clear * - q;omega)
  (h26:=KY.bs.1)
  (h28:=KY.g0)
  (h29:=KY.g1)
  (h30:=KY.node)
  (h34:=KY.h0)
  (h35:=KY.hc)
  (h36:=KY.hh)
  (h37:=KY.tp)
  (h38:=KY.ro)
  (h40:=KY.WW)
  (h41:=KY.AIl)
  (h42:=KY.yr)
  (h43:=KY.red)
  (h44:=cx)
  (h45:=cy)
  (h46:=cu)
  (h47:=cz)
  (h48:=cf.1)
  (h49:=cf.2.1)
  (h50:=cf.2.2)
  (h51:=cg.1)
  (h52:=cg.2.1)
  (h53:=cg.2.2)
  (h57:=ACr)
  (h58:=non.1)
  (h59:=non.2.1)
  (h60:=non.2.2.1)
  (h63:=by have a:=(AAo.1 rfl);clear * - a;omega)
  (h65:=OJ.1)
  (h66:=OJ.2.1)
  (h67:=OJ.2.2)
  (h68:=tr.1.1)
  (h69:=tr.1.2.1)
  (h70:=tr.1.2.2)
  (h71:=tr.2.1.1)
  (h72:=tr.2.1.2.1)
  (h73:=tr.2.1.2.2)
  (h74:=(tr.2.2 rfl).1)
  (h75:=(tr.2.2 rfl).2.1)
  (h76:=(tr.2.2 rfl).2.2)
  (h77:=ACP)
  (h78:=by have a:=j0.1.1;clear * - a;omega)
  (h79:=by have a:=j0.1.2.1;clear * - a;omega)
  (h80:=by have a:=j0.1.2.2;clear * - a;omega)
  (h82:=by have a:=j0.2.1.2.1;clear * - a;omega)
  (h83:=by have a:=j0.2.1.2.2;clear * - a;omega)
  (h84:=by have a:=j0.2.2.1.1;clear * - a;omega)
  (h86:=by have a:=j0.2.2.1.2.2;clear * - a;omega)
  (h87:=by have a:=j0.2.2.2.1;clear * - a;omega)
  (h88:=by have a:=j0.2.2.2.2.1;clear * - a;omega)
  (h89:=by have a:=j0.2.2.2.2.2;clear * - a;omega)
  (h90:=new.2.1)
  (h92:=new.2.2.AFb)
  (h93:=new.2.2.y₀)
  (h95:=new.2.2.BGU)
  (h96:=by clear * - d0 Ow ABc site sb ACP lv; cases PI <;> simp only [uwk,u0s,AqF,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega)
  (h98:=by clear * - d0 Ow ABc site sb ACP lv; cases PI <;> simp only [uwk,u0s,AqF,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega)
  (B6f:=by first | (have a:=g.g60;simp only[ABY,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;linarith only[a]) | (have a:=g.g61;simp only[ue7,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;linarith only[a]))
  (CZL:=by have a:=g.g62;simp only[ufS,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;linarith only[a])
  (B2u:=by have a:=g.g63;simp only[ufP,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;linarith only[a])
  (COh:=by have a:=g.g65;simp only[ufK,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;linarith only[a])
  (CfC:=by have a:=g.g67;simp only[ufH,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;linarith only[a])
  (B6g:=by have a:=g.g68;simp only[ufQ,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;linarith only[a])
  (D7C:=by have a:=g.g70;simp only[ufL,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;linarith only[a])
  (DeK:=by have a:=g.g71 false;simp only[ufY,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;linarith only[a])
 linarith only[bound]

private theorem UR {flag active top:Bool} {PI:ARr} (lv:utO PI)
 {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8 WA:ℤ}
 (KY:Cell Tag.nq zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw) (AAo:AHb Tag.nq zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (det:ulN Tag.nq flag active (zk+4*zH) zo zl za zg KQ zR zT zv zw YM)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:Tag.nq.zero=false→zd+2*min zg Ki≤zP)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd (Tag.nq.zero=false))
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (ACP:zs=max 0 (-WA))
 (joint:Tag.nq.zero=false→uoL zo zl zg Ki KQ LO zR zT zP zd WA)
 (OJ:uoO za ze zi zm zo zd Ki KQ LO)
 (deep:(Tag.nq=.nq∨Tag.nq=.nr)→uwk true true true zR zT VW)
 (Ow:true=true→if false then (zR-zT)%32=0∧(if top then (zR-zT)%64=0 else zR-zT-(zR-zT)%64≤VW) else zR-zT-(zR-zT)%32≤VW)
 (ABc:if true then (Ki-LO)%2=0∧Ki%2=0 else Ki-(Ki-LO)%2≤O8∧Ki-Ki%2≤O8)
 (site:true=true→utv PI Ki LO O8)
 (contract:(Tag.nq=.nq∨Tag.nq=.nr)→true=true→AqF true true true PI Ki LO O8 zR zT WA)
 (g:Buf Tag.nq flag active true true true true false top PI zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW OR O8):0≤-2*zs+1*za+3*zd-1*(za%2)+4*zi+3*zP+2*zH+2*OR:=by
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have non:=KY.nz rfl
 have j0:=joint rfl
 have bound:=ubP.Trace75.Extra76gC.MG (ze:=ze) (zi:=zi) (zz:=(za%2)) (za:=za) (zm:=zm) (zh:=zh) (zo:=zo) (zy:=zy) (VT:=NC) (zg:=zg) (zk:=zk) (zl:=zl) (zf:=zF) (LO:=LO) (zd:=zd) (zQ:=zQ) (Ki:=Ki) (zR:=zR) (NQ:=NQ) (zT:=zT) (zs:=zs) (zb:=zb) (zH:=zH) (KQ:=KQ) (zx:=zX) (zY:=zY) (zU:=zU) (zZ:=NN) (OR:=OR) (zP:=zP) (yD:=WA) (zw:=zw) (VW:=VW)
  (h0:=by have a:=KY.data.site;clear * - a;omega)
  (h1:=by have a:=KY.data.site;clear * - a;omega)
  (h2:=by have a:=KY.data.site;clear * - a;omega)
  (h3:=by have a:=KY.data.site;clear * - a;omega)
  (h4:=rfl)
  (h6:=KY.data.leading)
  (h7:=KY.data.middle)
  (h8:=KY.data.factor)
  (h9:=KY.data.tX)
  (TD:=KY.data.Sk)
  (Qr:=KY.data.AD6)
  (UJ:=KY.data.oA)
  (Zl:=by have a:=KY.data.source;clear * - a;omega)
  (vX:=by have a:=KY.data.source;clear * - a;omega)
  (YF:=by have a:=KY.data.ABq;clear * - a;omega)
  (Vd:=by have a:=KY.data.ABq;clear * - a;omega)
  (Qe:=KY.data.Px)
  (Wr:=KY.data.Zd)
  (W3:=KY.data.ADu)
  (Pb:=KY.data.polar)
  (YH:=KY.data.AEc)
  (h23:=KY.data.Uu)
  (h24:=by have a:=KY.data.mX;clear * - a;omega)
  (h25:=by intro t;have q:=KY.data.AFy t;clear * - q;omega)
  (h28:=KY.g0)
  (h29:=KY.g1)
  (h30:=KY.node)
  (h34:=KY.h0)
  (h38:=KY.ro)
  (h40:=KY.WW)
  (h41:=KY.AIl)
  (h42:=KY.yr)
  (h43:=KY.red)
  (h44:=cx)
  (h45:=cy)
  (h46:=cu)
  (h49:=cf.2.1)
  (h50:=cf.2.2)
  (h55:=AD2)
  (h56:=fun h=>AFG h.1 h.2.1 h.2.2.1 h.2.2.2)
  (h57:=ACr)
  (h58:=non.1)
  (h59:=non.2.1)
  (h60:=non.2.2.1)
  (h61:=non.2.2.2)
  (h62:=gd rfl)
  (h65:=OJ.1)
  (h67:=OJ.2.2)
  (h68:=tr.1.1)
  (h69:=tr.1.2.1)
  (h70:=tr.1.2.2)
  (h71:=tr.2.1.1)
  (h72:=tr.2.1.2.1)
  (h73:=tr.2.1.2.2)
  (h74:=(tr.2.2 rfl).1)
  (h76:=(tr.2.2 rfl).2.2)
  (h77:=ACP)
  (h79:=by have a:=j0.1.2.1;clear * - a;omega)
  (h81:=by have a:=j0.2.1.1;clear * - a;omega)
  (h82:=by have a:=j0.2.1.2.1;clear * - a;omega)
  (h88:=by have a:=j0.2.2.2.2.1;clear * - a;omega)
 linarith only[bound]

private theorem Ve {flag active top:Bool} 
 {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8 WA:ℤ}
 (KY:Cell Tag.nq zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw) (AAo:AHb Tag.nq zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (det:ulN Tag.nq flag active (zk+4*zH) zo zl za zg KQ zR zT zv zw YM)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:Tag.nq.zero=false→zd+2*min zg Ki≤zP)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd (Tag.nq.zero=false))
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (ACP:zs=max 0 (-WA))
 (joint:Tag.nq.zero=false→uoL zo zl zg Ki KQ LO zR zT zP zd WA)
 (OJ:uoO za ze zi zm zo zd Ki KQ LO)
 (deep:(Tag.nq=.nq∨Tag.nq=.nr)→uwk true true true zR zT VW)
 (Ow:true=true→if false then (zR-zT)%32=0∧(if top then (zR-zT)%64=0 else zR-zT-(zR-zT)%64≤VW) else zR-zT-(zR-zT)%32≤VW)
 (ABc:if true then (Ki-LO)%2=0∧Ki%2=0 else Ki-(Ki-LO)%2≤O8∧Ki-Ki%2≤O8)
 (site:true=true→utv .two Ki LO O8)
 (contract:(Tag.nq=.nq∨Tag.nq=.nr)→true=true→AqF true true true .two Ki LO O8 zR zT WA)
 (g:Buf Tag.nq flag active true true true true false top .two zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW OR O8)
 (BK8:0≤ufq .nq3_s2_1 zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW OR O8):0≤2*zk-2*zl+6*zi-2*zR+2*zw+3*O8:=by
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have non:=KY.nz rfl
 have j0:=joint rfl
 have new:=pick.new
 simp only[Tag.extra] at new
 have d0:=deep (by simp)
 have sb:=contract (by simp) rfl
 have bound:=ubP.Trace75.Extra76gD.MG (ze:=ze) (zi:=zi) (zz:=(za%2)) (za:=za) (zm:=zm) (zh:=zh) (zo:=zo) (zy:=zy) (VT:=NC) (zg:=zg) (zk:=zk) (zl:=zl) (zf:=zF) (LO:=LO) (zd:=zd) (zQ:=zQ) (Ki:=Ki) (zR:=zR) (NQ:=NQ) (zT:=zT) (zs:=zs) (zb:=zb) (zH:=zH) (KQ:=KQ) (zx:=zX) (zY:=zY) (zU:=zU) (zZ:=NN) (OR:=OR) (zP:=zP) (yD:=WA) (zw:=zw) (VW:=VW) (O8:=O8)
  (h0:=by have a:=KY.data.site;clear * - a;omega)
  (h1:=by have a:=KY.data.site;clear * - a;omega)
  (h2:=by have a:=KY.data.site;clear * - a;omega)
  (h3:=by have a:=KY.data.site;clear * - a;omega)
  (h4:=rfl)
  (h6:=KY.data.leading)
  (h7:=KY.data.middle)
  (h8:=KY.data.factor)
  (h9:=KY.data.tX)
  (TD:=KY.data.Sk)
  (Qr:=KY.data.AD6)
  (UJ:=KY.data.oA)
  (yR:=KY.data.ADp)
  (Zl:=by have a:=KY.data.source;clear * - a;omega)
  (vX:=by have a:=KY.data.source;clear * - a;omega)
  (Qe:=KY.data.Px)
  (Wr:=KY.data.Zd)
  (W3:=KY.data.ADu)
  (Pb:=KY.data.polar)
  (YH:=KY.data.AEc)
  (h23:=KY.data.Uu)
  (h24:=by have a:=KY.data.mX;clear * - a;omega)
  (h26:=KY.bs.1)
  (h28:=KY.g0)
  (h29:=KY.g1)
  (h30:=KY.node)
  (h31:=KY.par)
  (h32:=KY.s0)
  (h34:=KY.h0)
  (h35:=KY.hc)
  (h36:=KY.hh)
  (h37:=KY.tp)
  (h38:=KY.ro)
  (h40:=KY.WW)
  (h42:=KY.yr)
  (h43:=KY.red)
  (h44:=cx)
  (h45:=cy)
  (h46:=cu)
  (h47:=cz)
  (h48:=cf.1)
  (h49:=cf.2.1)
  (h50:=cf.2.2)
  (h51:=cg.1)
  (h52:=cg.2.1)
  (h53:=cg.2.2)
  (h57:=ACr)
  (h65:=OJ.1)
  (h66:=OJ.2.1)
  (h68:=tr.1.1)
  (h69:=tr.1.2.1)
  (h70:=tr.1.2.2)
  (h75:=(tr.2.2 rfl).2.1)
  (h78:=by have a:=j0.1.1;clear * - a;omega)
  (h80:=by have a:=j0.1.2.2;clear * - a;omega)
  (h88:=by have a:=j0.2.2.2.2.1;clear * - a;omega)
  (h89:=by have a:=j0.2.2.2.2.2;clear * - a;omega)
  (h90:=new.2.1)
  (h92:=new.2.2.AFb)
  (h93:=new.2.2.y₀)
  (h95:=new.2.2.BGU)
  (h96:=by clear * - d0 Ow ABc site sb ACP; simp only [uwk,u0s,AqF,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega)
  (h98:=by clear * - d0 Ow ABc site sb ACP; simp only [uwk,u0s,AqF,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega)
  (B6f:=by clear * - d0 Ow ABc site sb ACP; simp only [uwk,u0s,AqF,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega)
  (B2u:=by clear * - d0 Ow ABc site sb ACP; simp only [uwk,u0s,AqF,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega)
  (B6g:=by have a:=g.g63;simp only[ufP,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;linarith only[a])
  (D7D:=by have a:=g.g67;simp only[ufH,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;linarith only[a])
  (Ed4:=by have a:=BK8;simp only[ufq,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;linarith only[a])
  (Drp:=by have a:=g.g68;simp only[ufQ,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;linarith only[a])
 linarith only[bound]

private theorem Vn {flag active:Bool} 
 {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8 WA:ℤ}
 (KY:Cell Tag.nr zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw) (AAo:AHb Tag.nr zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (det:ulN Tag.nr flag active (zk+4*zH) zo zl za zg KQ zR zT zv zw YM)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:Tag.nr.zero=false→zd+2*min zg Ki≤zP)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd (Tag.nr.zero=false))
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (ACP:zs=max 0 (-WA))
 (joint:Tag.nr.zero=false→uoL zo zl zg Ki KQ LO zR zT zP zd WA)
 (OJ:uoO za ze zi zm zo zd Ki KQ LO)
 (deep:(Tag.nr=.nq∨Tag.nr=.nr)→uwk true true true zR zT VW)
 (Ow:true=true→if true then (zR-zT)%32=0∧(if false then (zR-zT)%64=0 else zR-zT-(zR-zT)%64≤VW) else zR-zT-(zR-zT)%32≤VW)
 (ABc:if true then (Ki-LO)%2=0∧Ki%2=0 else Ki-(Ki-LO)%2≤O8∧Ki-Ki%2≤O8)
 (site:true=true→utv .eight Ki LO O8)
 (contract:(Tag.nr=.nq∨Tag.nr=.nr)→true=true→AqF true true true .eight Ki LO O8 zR zT WA)
 (g:Buf Tag.nr flag active true true true true true false .eight zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW OR O8):0≤1*zk-2*zs+1*za-1*zd+1*zo-1*(za%2)+4*zi+1*zP:=by
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have non:=KY.nz rfl
 have j0:=joint rfl
 have d0:=deep (by simp)
 have sb:=contract (by simp) rfl
 have bound:=ubP.Trace75.Extra76gN.MG (ze:=ze) (zi:=zi) (zz:=(za%2)) (za:=za) (zm:=zm) (zh:=zh) (zo:=zo) (zy:=zy) (VT:=NC) (zg:=zg) (zk:=zk) (zl:=zl) (zf:=zF) (LO:=LO) (zd:=zd) (zQ:=zQ) (Ki:=Ki) (zR:=zR) (NQ:=NQ) (zT:=zT) (zs:=zs) (zb:=zb) (zH:=zH) (KQ:=KQ) (zx:=zX) (zY:=zY) (zU:=zU) (zZ:=NN) (OR:=OR) (zP:=zP) (yD:=WA) (zv:=zv) (VW:=VW) (O8:=O8)
  (h0:=by have a:=KY.data.site;clear * - a;omega)
  (h1:=by have a:=KY.data.site;clear * - a;omega)
  (h2:=by have a:=KY.data.site;clear * - a;omega)
  (h3:=by have a:=KY.data.site;clear * - a;omega)
  (h4:=rfl)
  (h6:=KY.data.leading)
  (h7:=KY.data.middle)
  (h8:=KY.data.factor)
  (h9:=KY.data.tX)
  (TD:=KY.data.Sk)
  (Qr:=KY.data.AD6)
  (UJ:=KY.data.oA)
  (yR:=KY.data.ADp)
  (Zl:=by have a:=KY.data.source;clear * - a;omega)
  (vX:=by have a:=KY.data.source;clear * - a;omega)
  (YF:=by have a:=KY.data.ABq;clear * - a;omega)
  (Vd:=by have a:=KY.data.ABq;clear * - a;omega)
  (Qe:=KY.data.Px)
  (Wr:=KY.data.Zd)
  (W3:=KY.data.ADu)
  (Pb:=KY.data.polar)
  (YH:=KY.data.AEc)
  (h23:=KY.data.Uu)
  (h24:=by have a:=KY.data.mX;clear * - a;omega)
  (h26:=KY.bs.1)
  (h28:=KY.g0)
  (h29:=KY.g1)
  (h30:=KY.node)
  (h34:=KY.h0)
  (h35:=KY.hc)
  (h37:=KY.tp)
  (h38:=KY.ro)
  (h40:=KY.WW)
  (h41:=KY.AIl)
  (h42:=KY.yr)
  (h43:=KY.red)
  (h44:=cx)
  (h45:=cy)
  (h49:=cf.2.1)
  (h57:=ACr)
  (h59:=non.2.1)
  (h61:=non.2.2.2)
  (h63:=by have a:=(AAo.1 rfl);clear * - a;omega)
  (h67:=OJ.2.2)
  (h68:=tr.1.1)
  (h72:=tr.2.1.2.1)
  (h75:=(tr.2.2 rfl).2.1)
  (h77:=ACP)
  (h80:=by have a:=j0.1.2.2;clear * - a;omega)
  (h82:=by have a:=j0.2.1.2.1;clear * - a;omega)
  (h83:=by have a:=j0.2.1.2.2;clear * - a;omega)
  (h84:=by have a:=j0.2.2.1.1;clear * - a;omega)
  (h87:=by have a:=j0.2.2.2.1;clear * - a;omega)
  (h88:=by have a:=j0.2.2.2.2.1;clear * - a;omega)
  (h89:=by have a:=j0.2.2.2.2.2;clear * - a;omega)
  (h99:=by clear * - d0 Ow ABc site sb ACP; simp only [uwk,u0s,AqF,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega)
 linarith only[bound]

private theorem Vq {flag active deeper top:Bool} {PI:ARr} 
 {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8 WA:ℤ}
 (KY:Cell Tag.nr zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw) (AAo:AHb Tag.nr zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (det:ulN Tag.nr flag active (zk+4*zH) zo zl za zg KQ zR zT zv zw YM)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:Tag.nr.zero=false→zd+2*min zg Ki≤zP)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd (Tag.nr.zero=false))
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (ACP:zs=max 0 (-WA))
 (joint:Tag.nr.zero=false→uoL zo zl zg Ki KQ LO zR zT zP zd WA)
 (OJ:uoO za ze zi zm zo zd Ki KQ LO)
 (deep:(Tag.nr=.nq∨Tag.nr=.nr)→uwk true true false zR zT VW)
 (Ow:false=true→if deeper then (zR-zT)%32=0∧(if top then (zR-zT)%64=0 else zR-zT-(zR-zT)%64≤VW) else zR-zT-(zR-zT)%32≤VW)
 (ABc:if false then (Ki-LO)%2=0∧Ki%2=0 else Ki-(Ki-LO)%2≤O8∧Ki-Ki%2≤O8)
 (site:false=true→utv PI Ki LO O8)
 (contract:(Tag.nr=.nq∨Tag.nr=.nr)→true=true→AqF false true false PI Ki LO O8 zR zT WA)
 (g:Buf Tag.nr flag active true true false false deeper top PI zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW OR O8)
 (BK8:0≤ufq .nr6_s1_0 zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW OR O8):0≤-1*zl+2*za+6*zd-2*(za%2)+9*zi+5*KQ+1*zP-1*zR+1*zT+2*zv+9*O8:=by
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have non:=KY.nz rfl
 have j0:=joint rfl
 have new:=pick.new
 simp only[Tag.extra] at new
 have d0:=deep (by simp)
 have sb:=contract (by simp) rfl
 have bound:=ubP.Trace75.Extra76gR.MG (ze:=ze) (zi:=zi) (zz:=(za%2)) (za:=za) (zm:=zm) (zh:=zh) (zo:=zo) (zy:=zy) (VT:=NC) (zg:=zg) (zk:=zk) (zl:=zl) (zf:=zF) (LO:=LO) (zd:=zd) (zQ:=zQ) (Ki:=Ki) (zR:=zR) (NQ:=NQ) (zT:=zT) (zs:=zs) (zb:=zb) (zH:=zH) (KQ:=KQ) (zx:=zX) (zY:=zY) (zU:=zU) (zZ:=NN) (OR:=OR) (zP:=zP) (yD:=WA) (zv:=zv) (VW:=VW) (O8:=O8)
  (h0:=by have a:=KY.data.site;clear * - a;omega)
  (h1:=by have a:=KY.data.site;clear * - a;omega)
  (h2:=by have a:=KY.data.site;clear * - a;omega)
  (h3:=by have a:=KY.data.site;clear * - a;omega)
  (h4:=rfl)
  (h5:=fun h=>KY.data.ALS h.1 h.2)
  (h6:=KY.data.leading)
  (h7:=KY.data.middle)
  (h8:=KY.data.factor)
  (h9:=KY.data.tX)
  (TD:=KY.data.Sk)
  (Qr:=KY.data.AD6)
  (UJ:=KY.data.oA)
  (yR:=KY.data.ADp)
  (Zl:=by have a:=KY.data.source;clear * - a;omega)
  (vX:=by have a:=KY.data.source;clear * - a;omega)
  (YF:=by have a:=KY.data.ABq;clear * - a;omega)
  (Vd:=by have a:=KY.data.ABq;clear * - a;omega)
  (Qe:=KY.data.Px)
  (Wr:=KY.data.Zd)
  (W3:=KY.data.ADu)
  (Pb:=KY.data.polar)
  (YH:=KY.data.AEc)
  (h23:=KY.data.Uu)
  (h24:=by have a:=KY.data.mX;clear * - a;omega)
  (h25:=by intro t;have q:=KY.data.AFy t;clear * - q;omega)
  (h26:=KY.bs.1)
  (h27:=KY.bs.2)
  (h28:=KY.g0)
  (h29:=KY.g1)
  (h30:=KY.node)
  (h31:=KY.par)
  (h32:=KY.s0)
  (h34:=KY.h0)
  (h35:=KY.hc)
  (h36:=KY.hh)
  (h37:=KY.tp)
  (h40:=KY.WW)
  (h41:=KY.AIl)
  (h42:=KY.yr)
  (h43:=KY.red)
  (h44:=cx)
  (h45:=cy)
  (h46:=cu)
  (h47:=cz)
  (h48:=cf.1)
  (h49:=cf.2.1)
  (h50:=cf.2.2)
  (h51:=cg.1)
  (h52:=cg.2.1)
  (h53:=cg.2.2)
  (h57:=ACr)
  (h58:=non.1)
  (h59:=non.2.1)
  (h60:=non.2.2.1)
  (h61:=non.2.2.2)
  (h62:=gd rfl)
  (h64:=by intro h;exact pair h.1 h.2.1 (zo/2) (by omega))
  (h65:=OJ.1)
  (h67:=OJ.2.2)
  (h68:=tr.1.1)
  (h69:=tr.1.2.1)
  (h71:=tr.2.1.1)
  (h72:=tr.2.1.2.1)
  (h73:=tr.2.1.2.2)
  (h74:=(tr.2.2 rfl).1)
  (h75:=(tr.2.2 rfl).2.1)
  (h76:=(tr.2.2 rfl).2.2)
  (h77:=ACP)
  (h78:=by have a:=j0.1.1;clear * - a;omega)
  (h79:=by have a:=j0.1.2.1;clear * - a;omega)
  (h80:=by have a:=j0.1.2.2;clear * - a;omega)
  (h81:=by have a:=j0.2.1.1;clear * - a;omega)
  (h82:=by have a:=j0.2.1.2.1;clear * - a;omega)
  (h83:=by have a:=j0.2.1.2.2;clear * - a;omega)
  (h84:=by have a:=j0.2.2.1.1;clear * - a;omega)
  (h85:=by have a:=j0.2.2.1.2.1;clear * - a;omega)
  (h86:=by have a:=j0.2.2.1.2.2;clear * - a;omega)
  (h87:=by have a:=j0.2.2.2.1;clear * - a;omega)
  (h88:=by have a:=j0.2.2.2.2.1;clear * - a;omega)
  (h89:=by have a:=j0.2.2.2.2.2;clear * - a;omega)
  (h91:=pick.quo rfl)
  (h92:=new.2.2.a)
  (h93:=new.2.2.b)
  (h94:=by clear * - d0 Ow ABc site sb ACP; cases PI <;> simp only [uwk,u0s,AqF,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega)
  (h98:=by clear * - d0 Ow ABc site sb ACP; cases PI <;> simp only [uwk,u0s,AqF,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega)
  (h99:=by clear * - d0 Ow ABc site sb ACP; cases PI <;> simp only [uwk,u0s,AqF,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega)
  (CZL:=by clear * - d0 Ow ABc site sb ACP; cases PI <;> simp only [uwk,u0s,AqF,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega)
  (B2u:=by clear * - d0 Ow ABc site sb ACP; cases PI <;> simp only [uwk,u0s,AqF,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega)
  (DIX:=by clear * - d0 Ow ABc site sb ACP; cases PI <;> simp only [uwk,u0s,AqF,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega)
  (DIY:=by have a:=g.g60;simp only[ABY,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;linarith only[a])
  (D7C:=by have a:=g.g65;simp only[ufK,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;linarith only[a])
  (DeK:=by have a:=g.g66;simp only[ufb,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;linarith only[a])
  (FRZ:=by have a:=BK8;simp only[ufq,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;linarith only[a])
  (Drp:=by have a:=g.g70;simp only[ufL,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;linarith only[a])
 linarith only[bound]

private theorem Vv {flag active ABP even deeper top:Bool} {PI:ARr} 
 {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8 WA:ℤ}
 (KY:Cell Tag.nr zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw) (AAo:AHb Tag.nr zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (det:ulN Tag.nr flag active (zk+4*zH) zo zl za zg KQ zR zT zv zw YM)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:Tag.nr.zero=false→zd+2*min zg Ki≤zP)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd (Tag.nr.zero=false))
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (ACP:zs=max 0 (-WA))
 (joint:Tag.nr.zero=false→uoL zo zl zg Ki KQ LO zR zT zP zd WA)
 (OJ:uoO za ze zi zm zo zd Ki KQ LO)
 (deep:(Tag.nr=.nq∨Tag.nr=.nr)→uwk true false ABP zR zT VW)
 (Ow:ABP=true→if deeper then (zR-zT)%32=0∧(if top then (zR-zT)%64=0 else zR-zT-(zR-zT)%64≤VW) else zR-zT-(zR-zT)%32≤VW)
 (ABc:if even then (Ki-LO)%2=0∧Ki%2=0 else Ki-(Ki-LO)%2≤O8∧Ki-Ki%2≤O8)
 (site:even=true→utv PI Ki LO O8)
 (contract:(Tag.nr=.nq∨Tag.nr=.nr)→true=true→AqF even false ABP PI Ki LO O8 zR zT WA)
 (g:Buf Tag.nr flag active true false ABP even deeper top PI zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW OR O8):0≤1*zo+1*zi:=by
 have a:=KY.data.leading
 have y:=KY.data.source
 have h:=KY.data.middle
 have f:=KY.data.factor
 have i:=KY.data.site
 clear * - a y h f i
 omega

private theorem W1 {flag active flat pure ABP even deeper top:Bool} {PI:ARr} 
 {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8 WA:ℤ}
 (KY:Cell Tag.pb zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw) (AAo:AHb Tag.pb zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (det:ulN Tag.pb flag active (zk+4*zH) zo zl za zg KQ zR zT zv zw YM)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:Tag.pb.zero=false→zd+2*min zg Ki≤zP)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd (Tag.pb.zero=false))
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (ACP:zs=max 0 (-WA))
 (joint:Tag.pb.zero=false→uoL zo zl zg Ki KQ LO zR zT zP zd WA)
 (OJ:uoO za ze zi zm zo zd Ki KQ LO)
 (deep:(Tag.pb=.nq∨Tag.pb=.nr)→uwk flat pure ABP zR zT VW)
 (Ow:ABP=true→if deeper then (zR-zT)%32=0∧(if top then (zR-zT)%64=0 else zR-zT-(zR-zT)%64≤VW) else zR-zT-(zR-zT)%32≤VW)
 (ABc:if even then (Ki-LO)%2=0∧Ki%2=0 else Ki-(Ki-LO)%2≤O8∧Ki-Ki%2≤O8)
 (site:even=true→utv PI Ki LO O8)
 (contract:(Tag.pb=.nq∨Tag.pb=.nr)→flat=true→AqF even pure ABP PI Ki LO O8 zR zT WA)
 (g:Buf Tag.pb flag active flat pure ABP even deeper top PI zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW OR O8)
 (BK8:0≤ufq .product3_0 zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW OR O8):0≤1*zk-1*zd+2*zo+4*zi+1*KQ-2*zT+2*zv:=by
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have zer:=KY.ze rfl
 have yL:=pick.yL rfl
 simp only[Tag.kM,AML.jJ] at yL
 have bound:=ubP.Trace75.Extra76gZ.MG (ze:=ze) (zi:=zi) (zz:=(za%2)) (za:=za) (zm:=zm) (zh:=zh) (zo:=zo) (zy:=zy) (VT:=NC) (zg:=zg) (zk:=zk) (zl:=zl) (zf:=zF) (LO:=LO) (zd:=zd) (zQ:=zQ) (Ki:=Ki) (zR:=zR) (NQ:=NQ) (zT:=zT) (zs:=zs) (zb:=zb) (zH:=zH) (KQ:=KQ) (zx:=zX) (zY:=zY) (zU:=zU) (zZ:=NN) (OR:=OR) (zv:=zv)
  (h1:=by have a:=KY.data.site;clear * - a;omega)
  (h3:=by have a:=KY.data.site;clear * - a;omega)
  (h7:=KY.data.middle)
  (h8:=KY.data.factor)
  (h9:=KY.data.tX)
  (TD:=KY.data.Sk)
  (UJ:=KY.data.oA)
  (yR:=KY.data.ADp)
  (Vd:=by have a:=KY.data.ABq;clear * - a;omega)
  (Wr:=KY.data.Zd)
  (YH:=KY.data.AEc)
  (h26:=KY.bs.1)
  (h28:=KY.g0)
  (h34:=KY.h0)
  (h35:=KY.hc)
  (h36:=KY.hh)
  (h37:=KY.tp)
  (h42:=KY.yr)
  (h45:=cy)
  (h46:=cu)
  (h47:=cz)
  (h52:=cg.2.1)
  (h59:=zer.2.1)
  (h71:=tr.1.2.2)
  (h75:=yL)
  (h82:=by have a:=g.F1h;simp only[ufp,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;linarith only[a])
  (h86:=by have a:=BK8;simp only[ufq,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;linarith only[a])
  (h87:=by have a:=g.g71 false;simp only[ufY,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;linarith only[a])
 linarith only[bound]

namespace Nq78F
set_option maxHeartbeats 62000000
set_option maxRecDepth 9000
private def Xo:Lean.RArray ugQ.Lh:=(AE 73 (AE 36 (AE 18 (AE 9 (AE 4 (AE 2 (AE 1 Ex (AF (AC AB Ad))) (AE 3 (AF FP) FY)) (AE 6 (AE 5 (AF F1) Gv) (AE 7 (AF (AC AB Ae)) (AE 8 (AF (AC AB AX)) F2)))) (AE 13 (AE 11 (AE 10 (AF Gw) F4) (AE 12 (AF (AC AB Ay)) F5)) (AE 15 (AE 14 (AF (AC AB AJ)) F6) (AE 16 (AF (AC AB BI)) (AE 17 (AF (AC AB Eo)) (AF F8)))))) (AE 27 (AE 22 (AE 20 (AE 19 (AF (AC AB Fe)) Fg) (AE 21 (AF (AC AB (AA (AA (AA (AA (AA Cz CD) Ai) Az) (AD 3 AJ)) (AD (-4) BI)))) (AF (AC AB EJ)))) (AE 24 (AE 23 (AF Fa) (AF (AG (AC AB (AA Df Ai)) (AC AB Fb)))) (AE 25 (AF (AG (AC AB (AA (AA A8 Aa) AP)) (AC AB (AA (AA AW BL) AP)))) (AE 26 (AF (AG (AC AB (AA (AA (AA AN AI) Ai) Aw)) (AC AB (AA (AA AN Aa) Ai)))) Fc)))) (AE 31 (AE 29 (AE 28 (AF (AC AB Fn)) Fo) (AE 30 (AF (AC AB (AA (AA A5 (AD 2 (Ak 28))) AY))) (AF (AC AB (AA DA (AD (-4) (Ak 28))))))) (AE 33 (AE 32 (AF (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AD (-12) A0) EN) Bl) Ao) EO) BT) Dm) (AD (-4) AM)) (AD (-11) AJ)) (AD 2 Cx)) (AD (-2) DA)) AH))) (AF (AG (AC AB DA) (AC AB (AA EP AH))))) (AE 34 (AF Ew) (AE 35 (AF (AG (AC AB (AA Bz AI)) (AC AB (AA (AA Bq A6) AH)))) (AF Fi))))))) (AE 54 (AE 45 (AE 40 (AE 38 (AE 37 (AF (AG (AC AB (AA (AA Am AX) AH)) (AC AB (AA AS Aa)))) (AF Fj)) (AE 39 (AF (AG (AC AB (AA (AA AS AN) AH)) (AC AB (AA Am AW)))) (AF (AG (AC AB (AA (AA AS AI) Ai)) (AC AB (AA (AA (AA Am A6) Aj) AH)))))) (AE 42 (AE 41 (AF (AG (AC AB (AA C4 AH)) (AC AB C5))) (AF Fk)) (AE 43 (AF Fl) (AE 44 (AF Eu) (AF (AG (AC AB (AA AQ Ac)) (AC AB (AA A5 AY)))))))) (AE 49 (AE 47 (AE 46 (AF (AG (AC AB (AA (AA AL A4) AH)) (AC AB (AA A1 Aq)))) (AF (AG (AC AB (AA (Ak 28) AH)) (AC AB (AD (-1) (Ak 28)))))) (AE 48 (AF (AG (AC AB (AA (AA AK AX) A7)) (AC AB (AA (AA (AA A8 Aa) AP) AH)))) (AF (AG (AC AB (AA Bg BA)) (AC AB (AA (AA B3 BK) AH)))))) (AE 51 (AE 50 (AF Fm) (AF (AG (AC AB (AA (AA AS Aq) AH)) (AC AB (AA Am A4))))) (AE 52 (AF (AG (AC AB (AA Di BA)) (AC AB (AA (AA Dj BK) AH)))) (AE 53 (AF (AG (AC AB (AA (AA AI AQ) AH)) (AC AB (AA A6 A5)))) (AF (AG (AC AB (AA EL Bo)) (AC AB (AA (AA EM BI) AH))))))))) (AE 63 (AE 58 (AE 56 (AE 55 (AF (AG (AC AB (AA AQ Aq)) (AC AB (AA (AA A5 A4) AH)))) (AF (AG (AC AB (AA (AA A8 AQ) AH)) (AC AB (AA AK A5))))) (AE 57 (AF (AG (AC AB (AA (AA AN AI) Ai)) (AC AB (AA (AA (AA AW A6) Aj) AH)))) (AF (AG (AC AB (AA (AA ES Ai) AH)) (AC AB (AA ET Aj)))))) (AE 60 (AE 59 (AF (AG (AC AB (AA AM BK)) (AC AB (AA (AA AT BA) AH)))) (AF (AG (AC AB (AA AM A3)) (AC AB (AA (AA AT A2) AH))))) (AE 61 (AF Ey) (AE 62 (AF (AG (AC AB (AA (AA Ba AM) AH)) (AC AB (AA Bb AT)))) (AF (AG (AC AB (AA (AA AM B0) AH)) (AC AB (AA AT Ay)))))))) (AE 68 (AE 65 (AE 64 (AF Fx) (AF (AG (AC AB (AA A0 AH)) (AC AB BZ)))) (AE 66 (AF (AG (AC AB (AA Di AM)) (AC AB (AA (AA Dj AT) AH)))) (AE 67 (AF Fz) (AF (AG (AC AB (AA AK AI)) (AC AB (AA (AA A8 A6) AH))))))) (AE 70 (AE 69 (AF GA) (AF (AG (AC AB (AA (AA D2 D3) AY)) (AC AB (AA (AA DW D4) Ac))))) (AE 71 (AF (AG (AC AB (AA EJ AH)) (AC AB (AA Am A7)))) (AE 72 (AF (AG (AC AB (AA AI Ay)) (AC AB (AA (AA A6 B0) AH)))) (AF (AG (AC AB (AA Fb AH)) (AC AB (AA (AA (AA C6 A6) Aj) AL))))))))))) (AE 110 (AE 91 (AE 82 (AE 77 (AE 75 (AE 74 (AF (AG (AC AB (AA A5 AY)) (AC AB (AA AQ Ac)))) (AF (AG (AC AB (AA AL DA)) (AC AB (AA (AA A1 EP) AH))))) (AE 76 (AF (AG (AC AB (AA C4 Ac)) (AC AB (AA C5 AY)))) (AF (AG (AC AB (AA EJ Ac)) (AC AB (AA (AA Am A7) AY)))))) (AE 79 (AE 78 (AF GB) (AF (AG (AC AB (AA (AA AI A1) AH)) (AC AB (AA A6 AL))))) (AE 80 (AF (AG (AC AB (AA (AA AN Ba) AH)) (AC AB (AA AW Bb)))) (AE 81 (AF (AG (AC AB (AA Cx AH)) (AC AB EF))) (AF (AG (AC AB (AA Al A4)) (AC AB (AA (AA An Aq) AH)))))))) (AE 86 (AE 84 (AE 83 (AF (AG (AC AB (AA Es Ac)) (AC AB (AA Et AY)))) (AF (AG (AC AB (AA BA A3)) (AC AB (AA (AA BK A2) AH))))) (AE 85 (AF (AG (AC AB (AA (AA A3 DA) (Ar 4))) (AC AB (AA (AA A2 EP) (Ar (-5)))))) (AF (AG (AC AB (AA (AA AL (AD 2 BA)) (Ar (-6)))) (AC AB (AA (AA A1 (AD (-2) BA)) (Ar 5))))))) (AE 88 (AE 87 (AF (AG (AC AB (AA (AA AQ BK) (Ar 2))) (AC AB (AA (AA A5 BA) C7)))) (AF GC)) (AE 89 (AF (AG (AC AB (AA AQ AH)) (AC AB A5))) (AE 90 (AF Fp) (AF (AG (AC AB (AA (AA (AA AS Bh) CQ) AH)) (AC AB (AA (AA Am B4) CR))))))))) (AE 100 (AE 95 (AE 93 (AE 92 (AF (AG (AC AB (AA (AA AI AP) AH)) (AC AB (AA A6 A7)))) (AF Fq)) (AE 94 (AF (AG (AC AB (AA (AA (AA (AA Bf Bl) Bi) An) AL)) (AC AB (AA (AA (AA (AA (AA B8 By) Bk) Al) A1) AH)))) (AF (AG (AC AB (AA (AA DY Aj) AH)) (AC AB (AA DB Ai)))))) (AE 97 (AE 96 (AF (AG (AC AB (AA Bl BA)) (AC AB (AA (AA By BK) AH)))) (AF (AG (AC AB (AA AN Ba)) (AC AB (AA (AA AW Bb) AH))))) (AE 98 (AF (AG (AC AB (AA (AA EL Bo) AH)) (AC AB (AA EM BI)))) (AE 99 (AF (AG (AC AB (AA DZ AH)) (AC AB D0))) (AF (AG (AC AB (AA Ai A4)) (AC AB (AA (AA Aj Aq) AH)))))))) (AE 105 (AE 102 (AE 101 (AF (AG (AC AB (AA (AA BA Aq) Ac)) (AC AB (AA (AA BK A4) AY)))) (AF (AG (AC AB (AA (AA Ah BA) AH)) (AC AB (AA Aw BK))))) (AE 103 (AF Fr) (AE 104 (AF (AG (AC AB (AA (AA Ai Ay) AH)) (AC AB (AA Aj B0)))) (AF Fs)))) (AE 107 (AE 106 (AF (AG (AC AB (AA D2 D3)) (AC AB (AA (AA DW D4) AH)))) (AF (AG (AC AB (AA (AA DY AN) AH)) (AC AB (AA DB AW))))) (AE 108 (AF Ft) (AE 109 (AF (AG (AC AB (AA A0 AS)) (AC AB (AA (AA BZ Am) AH)))) (AF (AG (AC AB (AA (AA Ba Aj) AH)) (AC AB (AA Bb Ai)))))))))) (AE 128 (AE 119 (AE 114 (AE 112 (AE 111 (AF (AG (AC AB (AA BA (AD (-2) Ay))) (AC AB (AA (AA BK (AD 2 Ay)) AH)))) (AF (AG (AC AB (AA (AA Ah (AD 2 Ay)) Ac)) (AC AB (AA (AA Aw (AD (-2) Ay)) AY))))) (AE 113 (AF (AG (AC AB (AA A8 AQ)) (AC AB (AA (AA AK A5) AH)))) (AF (AG (AC AB (AA (AA AK AI) AH)) (AC AB (AA A8 A6)))))) (AE 116 (AE 115 (AF (AG (AC AB (AA (AA BJ Aj) A7)) (AC AB (AA (AA (AA BF Ai) AP) AH)))) (AF (AG (AC AB (AA Ah A4)) (AC AB (AA (AA Aw Aq) AH))))) (AE 117 (AF (AG (AC AB (AA A4 B0)) (AC AB (AA (AA Aq Ay) AH)))) (AE 118 (AF (AG (AC AB (AA (AA AQ Ah) AY)) (AC AB (AA (AA A5 Aw) Ac)))) (AF (AG (AC AB (AA (AA Aj AL) Ac)) (AC AB (AA (AA Ai A1) AY)))))))) (AE 123 (AE 121 (AE 120 (AF (AG (AC AB (AA (AA A3 Ay) AY)) (AC AB (AA (AA A2 B0) Ac)))) (AF (AG (AC AB (AA Aj Ah)) (AC AB (AA (AA Ai Aw) AH))))) (AE 122 (AF (AG (AC AB (AA (AA Ba BA) AH)) (AC AB (AA Bb BK)))) (AF (AG (AC AB (AA (AA Al Ay) AH)) (AC AB (AA An B0)))))) (AE 125 (AE 124 (AF (AG (AC AB (AA (AA A0 AS) AH)) (AC AB (AA BZ Am)))) (AF (AG (AC AB (AA Al Ay)) (AC AB (AA (AA An B0) AH))))) (AE 126 (AF (AG (AC AB (AA (AA EQ BA) (Ar 2))) (AC AB (AA (AA ER BK) C7)))) (AE 127 (AF (AG (AC AB (AA (AA A4 B0) AY)) (AC AB (AA (AA Aq Ay) Ac)))) (AF (AG (AC AB (AA (AA Ah A2) AH)) (AC AB (AA Aw A3))))))))) (AE 137 (AE 132 (AE 130 (AE 129 (AF (AG (AC AB (AA (AA AQ Ah) (Ar 2))) (AC AB (AA (AA A5 Aw) C7)))) (AF (AG (AC AB (AA (AA Al A4) AY)) (AC AB (AA (AA An Aq) Ac))))) (AE 131 (AF (AG (AC AB (AA AX AI)) (AC AB (AA (AA Aa A6) AH)))) (AF (AG (AC AB (AA ES Ai)) (AC AB (AA (AA ET Aj) AH)))))) (AE 134 (AE 133 (AF Fu) (AF (AG (AC AB (AA (AA AS Bh) CQ)) (AC AB (AA (AA (AA Am B4) CR) AH))))) (AE 135 (AF (AG (AC AB (AA (AA AI D4) AH)) (AC AB (AA A6 D3)))) (AE 136 (AF (AG (AC AB (AA (AA D2 D3) (Ar 2))) (AC AB (AA (AA DW D4) C7)))) (AF (AG (AC AB (AA (AA Ba Aj) AY)) (AC AB (AA (AA Bb Ai) Ac)))))))) (AE 142 (AE 139 (AE 138 (AF (AG (AC AB (AA AI D4)) (AC AB (AA (AA A6 D3) AH)))) (AF Fv)) (AE 140 (AF (AG (AC AB (AA (AA Ba Aj) Ac)) (AC AB (AA (AA Bb Ai) AY)))) (AE 141 (AF (AG (AC AB (AA DA AH)) (AC AB EP))) (AF (AG (AC AB (AA (AA BZ BA) AH)) (AC AB (AA A0 BK))))))) (AE 144 (AE 143 (AF (AG (AC AB (AA Bl AM)) (AC AB (AA (AA By AT) AH)))) (AF (AG (AC AB (Ak 28)) (AC AB (AA (AD (-1) (Ak 28)) AH))))) (AE 145 (AF (AG (AC AB (AA BZ BA)) (AC AB (AA (AA A0 BK) AH)))) (AE 146 (AF (AG (AC AB (AA (AA AI Ai) AH)) (AC AB (AA A6 Aj)))) (AF Fw)))))))))
private abbrev KA:=ugQ.Proof.step
private abbrev BE:=ugQ.Proof.c
private abbrev KM:=KA 19
private abbrev Kz:=KA 33
private abbrev Lm:=KA 38
private abbrev ML:=KA 98
private abbrev Mw:=KA 23
private abbrev NK:=KA 91
private abbrev llg:=BE 668561
private abbrev llh:=BE 398223
private abbrev OU:=KA 49
private abbrev O4:=KA 37
private abbrev lll:=BE 394127
private abbrev llo:=BE 533393
private abbrev llp:=BE 533395
private abbrev llr:=BE 398226
private abbrev lls:=BE 668562
private abbrev llt:=BE 398225
private abbrev llu:=BE 394126
private abbrev llv:=BE 533392
private abbrev llx:=BE 398224
private def Zu:=KA 34 (llg 0xc7836e1c787027f8e09a020387322b8) (BE 803730 0xb1f076f0f1f0f0d191fe3cd8583c3c248c578)
private def ddb:=BE 393871 0xe410007dad23b845198c01e6
private def ddc:=llp 0xcf0c16787bc1e21f8c22411787888158
private def ddd:=KA 40 (lls 0x1c01fb060c3a3e1831e14ff1c292140fc22b8) (BE 664464 0x4c03f2c46916171967790504502d0698)
private def dde:=llo 0x18c047d0410d30411c23f8c25d0158
private def ddf:=BE 668559 0x5c008047e82325186c52877b271a2698
private def V6:=KA 69 (BE 799632 0x81808f9b18c92b04c11e18f78e04c9357998) (KA 70 dde ddf)
private def ddh:=llg 0xe03dd01040c3a2e0811a0cef1421b15e12
private def ddi:=BE 394385 0x59266001068c1831208f81344d4050
private def ddj:=lll 0x1bf9100871c21ae0848a70a
private def ddk:=BE 398220 0x7059c56043c24200844570
private def ddl:=llp 0x606bd651450c1e114104d4f8c1ea185558
private def ddm:=BE 398222 0x81bf04000fdcb983af105537b0
private def ddn:=Lm (BE 398222 0x110197b020f274f105d4048) (BE 398477 0x40cbdd00802717079f080b820)
private def ddo:=BE 394381 0x2d905de4013160c2c70201a903
private def ddp:=BE 938897 0x5c02bab82ee90502c2e131984c2e6b4af150b35c94570
private def ddq:=BE 668564 0x1c047b060c3871e1c39b027f8e14a0c1e4c08b0
private def ddr:=KA 96 (BE 394372 0x7008c28f88) (BE 799634 0x36e04df80874142030e05c9705c7361ce78260376)
private def dds:=llt 0x81c780a30842609788486f010
private def ddt:=BE 529552 0x9c06bf18101c21820a261025a4000
private def ddu:=llv 0x26e805f7e4307c7bc13f8c367a00148
private def ddv:=ML (BE 394381 0x1c3065ed480262c1cf02021131) (BE 398477 0x1400cbdd6009c5c1e7c202c050)
private def ddw:=BE 533389 0xcb2406cf382a119720b0
private def ddx:=BE 668818 0x14c37240afe0d028170818080c3026c6f0a7c06c154
private def ddy:=BE 132741 0x486e78080
private def ddz:=llh 0x880cbd810793907c42d0248
private def ddA:=BE 533137 0x1c0cb6c14410043568d00fe7e6011e009a4
private def ddB:=Kz (ML ddx ddy) (Lm ddz ddA)
private def ddC:=BE 1069970 0x478b804f8b82ee90502c2e131984c2e6b4578a859ae445172
private def ddD:=KA 79 (NK ddB ddo) ddC
private def ddE:=llx 0x1041ef81078ee13f101462e812
private def ddF:=BE 938901 0x36083d7d1cae0f0383c1bcb786f07488b47fc7cec361383416232
private def ddG:=BE 533645 0x1814fa408fa0c0f7c1880fc34030130
private def ddH:=KA 43 (BE 529298 0x2c1b7803f94051842728145444b6102c) (BE 803984 0x2763029f92aadc1e07ef1c3c12130ff0f1a050465)
private def ddI:=KM (NK ddG ddH) (llh 0x7061c021e0007ee5cc1c47c4e6e204)
private def ddJ:=BE 934801 0x4f5e4e121605f13d9b8539f04ec84853d48289b8
private def ddK:=BE 394380 0x3061e29a9004c5839e068130
private def ddL:=KM (Lm ddJ ddK) (llr 0x7061e021e028c2109825e2637500b8)
private def ddM:=BE 394378 0x16b22025834e068130
private def ddN:=BE 668819 0x114eb2e0dfe0d8381f0818080828c38887f0e7802321
private def ddO:=BE 935055 0x2ab02cf233e010f10282404ee5e16220c185a08641
private def ddP:=BE 529301 0xb059ce047ca028c21384609111149086102c
private def ddQ:=KA 109 (NK ddG ddN) (KA 53 ddO ddP)
private def ddR:=llh 0x8217a40d08c29e20b612138
private def ddS:=KA 36 (BE 668564 0xc177c65dd04ab85c326041861bc50244df1811758) (BE 668563 0x20bfca36a030244a850a68293e184245385da2)
private def ddT:=BE 394383 0xdd0100ec589065c0821604d992
private def ddU:=Kz (KA 41 ddS ddT) (BE 664468 0x182ef4027c0589570b8cb0430c6f0582524b87c68f8)
private def ddV:=BE 934548 0x3c1a3333001770e95cb06e1b8273c330b6d1a5c381300ce
private def ddW:=BE 668564 0x802bf06bc3831e0c287043f8e189811e0b84898
private def ddX:=llh 0xe107c000fdcb98388f880a6e204
private def ddY:=KA 67 (llg 0x810f414132e29502246f1421915c5028b8) (llh 0x810f040ce2509f880e2e272)
private def ddZ:=BE 1074062 0x21040c32dc2304c5f4af8540c10cf7208ff0
private def Bsd:=BE 938901 0xde023dc0d79c960f098278f8fc3e1f3582450cff8f990483f0431b4
private def BnP:=llu 0x1085dd2067086b82122da098
private theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c Xo):False:=
 ugQ.WO c Xo (KA 32 (KA 22 (KA 25 (KA 24 (Mw (KM Zu (Kz (KA 35 (KA 36 (llr 0x1c4a0670ee108f882a009c415b8) ddb) (BE 803729 0x38a0482003fb14e1c142c086789353b02221d0)) (O4 (KA 39 (llo 0x5b05b0470c03f8c12c1c1200158) (BE 525201 0x14dc30201fc97061081f06d481900501a)) ddc))) (KM ddd (KA 68 V6 (KA 40 (KA 71 (KA 72 (Kz (BE 664467 0x3c203df624e0787ca49c832fc206a4014e4278) (lls 0x7026e8082061d173c930babc5085418af08f0)) (KA 45 (Kz (KA 73 (lll 0xc107f9100871c21ae0848a70a) (llg 0xc06ff00de8282f171cc82eaf141944974848f0)) (llg 0xe017d01040c3a2e39905d5e2832892f08f0)) (KA 44 (KA 46 (KA 75 (Kz (KA 51 (BE 668560 0x380bf6023c0a0a0bc5e505d5e2822a8315e52) (llg 0x3017ec04fa0a0bc5c50a3429de282322ba06b8)) (llg 0xe019d0a0a1d170408d06778a10d8af08f0)) (BE 664465 0x7da031ef01de02d24585c651de5384b5900b8)) (BE 132483 0x2139d)) (KA 64 (Kz (BE 668560 0x4067f05dcf9b28282e4954877c6006a42) ddh) (BE 668816 0x14f404be8273cdc801992018b808e098d7082))))) (KA 48 (KA 45 (KA 44 (llg 0x1506019d0505e2e2911e578a0ca04ba46b8) (BE 525202 0x502dc9083660238830f1c0c75e0c495049f38)) (KA 44 (KA 54 ddi (KA 57 (BE 668817 0xe8036c40a05d174e05caf0a0c2a0415c90d70) (KA 76 (BE 533389 0xc06f8021d0c1f33d3e305b07678) (BE 394636 0x7262e542f461ec41622260e0)))) (BE 394129 0x605b96db011c021c75ae0885829b098))) (KA 42 (KA 77 (Kz (KA 64 (llt 0x3815f00ae083c70008012f10561744) (KA 46 (KA 61 (KA 52 (llu 0x818ec0a700871828ce0855a0d8) (BE 525457 0x58953e1030547450123030920041721370)) (KA 80 (llg 0x10880f7e01dd050e8b825419de158c574858b0) (BE 939153 0x4c03ffe2ab9bf920981644f010041f0203f758053c921472))) (llu 0xed9781008f1d6b8225798))) (KA 81 (llh 0x4e045e011c2083c71475e2135f38) (KA 83 (KA 75 (KA 84 (llh 0x2d17057cce2509f880a4ec12) (llu 0x1065c1018f1c21ae084c970a)) (BE 263814 0x145e0c85709)) (llr 0x8c09bc023841078e21270ebc4071792)))) (OU (BE 398479 0x6fe8a0081d1c41803f09017670) (BE 132486 0xee0662a49))) (KA 85 (KA 64 (Kz (KA 44 (lls 0x1809f5ca602bb0e0fc7c50a3c177f8e7030be98d2) ddj) ddh) (llp 0x2029e6057dca011c0434c1368c5098451788746a)) (OU (KA 86 (BE 668817 0xc093e21f840a05d1702021a063bc299738021e0) (BE 668817 0xb84023f68a840a05d1718254172bc28e830574a2)) (llo 0x408fcd8dc03f406c10c505b784d2cd212)))))) (KA 87 (KA 42 (KA 59 (llv 0xc043bcdc03f406c30cb4412f1c9ab0b8) (BE 533390 0x3012f803f406c30cdebe101728f0)) (KA 57 (BE 398480 0x1fa19e019d241cbc235085ca1060) (KA 43 (KA 88 ddk (BE 669072 0x9c0124d550e3d010642a071ef0d04828868902)) (KA 80 (KA 35 (BE 394130 0x4049c825c6c021c60829be33011694) (BE 799888 0x66ab2b4c043d5a172a043633ec942a925061c8e0)) (BE 803730 0x1c093e0332e00ff418c49584e2c5c18bdec4302c55a34))))) (BE 394128 0x182eec03f2066186dae0808825a4d8)))))) (KA 89 (KA 35 (Mw (KA 90 (KA 79 (NK (Kz (O4 ddl (KM (KA 66 (BE 533394 0xc816f80e75d43078c70c345b78c36c62a8c8) (KA 63 (BE 799633 0x301bf406ff3804c271c7870e652782616ee20cb8) (BE 800142 0x3824ec444bf7022010080c8a24303248401))) ddm)) ddn) ddo) ddp) (KM (KA 50 ddq (Kz (KA 92 (BE 938897 0x17c8c2a073d21304f89ee61539f13039285429e56710) (BE 394378 0xc1d78020098b073c080d)) (KA 80 (llo 0x4023bc167cd0c1e31c30d13f8bb041d50) (KA 43 (KA 94 (BE 668563 0xd1504dcb22027e161c1f1c7870e6c09fe3856eae8) (BE 1069970 0x1e61027ed011e43102239238238f9bc1a70f043126f9401a230)) (KA 48 (KA 66 (BE 1205139 0x7e083816f3808ff803ffe1984e04f853ca9e14f13a1f6e9f067814be39d2d1) (Lm (BE 803729 0xa04fd4513d2be70f07f1fbf0f3fe3c1c90dfa73) (BE 1069711 0x317016d6037ade59b031984c758e31c04fbf0c66002f59))) (KA 95 (BE 664723 0x22b7c603be7897986b14180f0c3830646cdf4879131) ddr)))))) dds)) (KA 90 (KA 79 (KA 77 (KA 43 (BE 803986 0xc93023f63c8d41605e121904834624be1606eda101a90) (NK (O4 (KA 97 ddt (llh 0x55c80cfd4107011e9620a826068)) (KM (ML (BE 529549 0x26d0ac1cf8101de091e1016124b1) (KA 97 ddt (BE 533645 0x483d70805be9628041a10445b70))) (BE 398480 0x425c087cb0207586181cbc2052a40))) ddo)) (NK (Kz (ML (BE 263814 0xc84b36114281) (llt 0x1740df84208380800327883e2d8)) ddn) ddo)) ddp) (KA 50 (KM ddq (llr 0x4047c051842000807e2021c850)) (KM (Lm ddu (BE 934800 0x1817832eaf4cc61339670cf6cf3c198025153a2b1)) (Lm (Kz (KA 42 (KA 54 (llt 0x1c07f781041e3884613f1014deb8) (KA 99 (KA 55 (BE 664469 0xc0afe019f3d0180b0b8c70c0f881eaf05845a47b470) (BE 394128 0x821ec08770100871c21ae0848b748)) (BE 664470 0x2009e8117403fa90c0585c4006181633422bc404a4cba58))) (BE 938902 0x302ee8ee6980683016171381c0e1b0f9dc0659e02002980cb6732)) (KA 53 (BE 1074065 0x3024f78077cd41030170bc0310c030bcd7497864246bc8c3) (KA 43 (KA 58 (KA 100 (KA 101 (KA 42 (KA 102 (BE 398481 0x5e382df70a144081c21820962f0815a6) (llx 0x2077e015c10711842b2f105d2138)) (BE 656789 0x16b3f9ef9a04028080180e018460781e4d8ce048102481a278c62)) (BE 1069718 0x279d00ad60719c5411c4787f4fe5c5c3c3cac10c01f5f0ae00f7042ba482a)) (lll 0xc1ef74819861a61ae0819a098)) (KA 57 (BE 664469 0x3dd0404bec8607845040b881ea7186599680060) (KA 55 (BE 529300 0x94402bc10388c21000ceaa2029cc20) (BE 795540 0x1481ee82532ca7029c04201631c30cc1cf0893d60)))) (KA 54 (BE 394129 0x14001dde008718411213c0b4da0a0) (KA 103 (KA 78 (BE 799638 0x1301bc8057e045ea56c06c3705c1060c09ce0cb78e1088522688b) (llx 0x1022f47c083c71383af10553743)) (BE 394129 0x301bc822ec0a704021a61875ae0899c228)))))) ddv))))) (Lm ddw (llv 0x80cbe496092cac2c26a7c600fd10a048))) (Mw (KA 35 (KA 104 (KM (KA 90 ddD (NK (BE 803730 0x17810c038e20c160bc18981a5960ef1a0a00ff014e48) (KA 106 (OU (BE 803986 0x181b7addb1a82c0bc2c360b0590c241be167b01080320) (KA 107 (BE 263302 0x607610bc2b86) (llo 0x7c62b06dda047808699a0b38bc200ff0c1a52))) (KA 107 (BE 935052 0x11e0601ff6073fa0611b89b81bcb7868192c3) (BE 533138 0x36811f42118ce31801e8887e600fe04a))))) (KA 108 (KA 110 (llu 0x12c25f20461875ae0888b683) (BE 934803 0xe26097cac511d9d0d0d03b7c1a1235e0adb1ab8915042)) (llv 0x2c09700e3a0003fc7143085e134f0813a8))) (Lm (KM ddE (BE 668563 0xe083d7b4132e3930e0c08de2802a04a7045052)) (KM ddF (BE 803475 0x160898a908a4c891215188266792007a825e0d22)))) (OU (ML ddI ddL) ddM)) (KA 35 (KA 104 (KM (KA 90 (KA 79 (NK (Kz (ML ddx ddy) (KA 111 (BE 664466 0x404f967037e0c0585c64827963782c4c868b8) (llr 0x809f8c0d7b90820e9c42d1f10dd0a58))) ddo) ddC) (O4 (KA 48 (BE 1074068 0x1503c0a3c4015d171d0480703c3b1ec3b03cc74978941a288cf2880f2) (BE 668820 0x5fdc0a3e2af4606060e0e1e0e0e364fc38392078970e2)) (Kz (ML (BE 939156 0x10ab717035f388c0501c0e82a1a82a0a8cc020781af0a9ea0e02c4) ddy) (KA 106 (BE 1073812 0x1900fcc034fc3594baa8ac2bcacd62b158027e1c0d7cac01fac608b298) (Lm (BE 938896 0x2007f1819f79175585c17e2fbb85cefc5c16cbe96172) (BE 930702 0x600fe40cfa48a85e05d2f95f0bf68d1bf05e023d5)))))) (KA 48 (KA 112 (Lm (KA 113 (KA 54 (BE 394130 0x40b7008bd01fde008718619213e0b4da0a0) (BE 398227 0x21016e022f016e08388c215807c42d0228)) (KA 99 (lll 0x20cb8013de00871d6b82220da098) (BE 398230 0x701be013d41478087041c4610842700f884a70248))) (KA 114 (BE 668566 0x5018f00a38009f5582020c172b85c5060d00de28130540240) (KA 115 (BE 394128 0xc33c0b760cbba40af30cf04000fd84f8) (BE 398227 0x24e05ba828e009f6041c397118503e264228)))) (KA 82 (llt 0xd032e08388c215807c42d0228) (BE 668564 0x1303bd818f8080010a34285481418de29c3a0c80b0))) (KA 67 (KA 42 (KA 114 (BE 668563 0x5c0c7e02bf811720818705cae170b8e1daf14132e9170) (Kz (KA 116 (ML (BE 398483 0x808ffc482efa8081ca082289c247c278241cc0) ddy) (KA 117 (BE 934807 0x1e1e087d54cc04741802308e34047c3c240494240c63c5853781a138) (KA 118 (KA 119 (BE 1069975 0x1fc24117f15d602391cfc0fe1fe13e0e170b85c0c60e443251ff827b21dc0a532) (KA 81 (BE 397973 0x22020d4107010c21c9000001f103e401f022) (BE 533398 0x88045d2037e047d0c1e31c30c13c3047e33cf0492))) (KA 103 (BE 1201047 0x1c487019c6f047c83031e2011c47226826c26e10f01068341a9c0384c66f047be1b426482) (BE 668819 0xa0ed5f600afb021f6140a05c481b0a0a02581be28211d0))))) (KA 116 (BE 394128 0x181ae41bf00811861d609e08598328) (KA 62 (KA 120 (KA 74 (BE 397969 0xe0b780cf00ec400bb8e5448f9007dc218) (BE 533651 0x603debe407ff4010181e7830a3c185e080360c930)) (KA 121 (KA 122 (BE 398475 0x43058f0207071abc20243) (BE 668565 0xf8a8f830e9823e8282e28d0a1520506378a6aba0c80b0)) (BE 803734 0x240cd80c3a784027ec02ba8582f1e360e0e92080c34c5803f70611270))) (KA 123 (llh 0x4143c02b820e2308565e20ba43) (OU (BE 668820 0x33f0c8005ca40a05c28602021003008730a78024a0) (BE 529554 0x28819fd85094f008101c2880e10dc288a2))))))) (BE 803734 0xcc0c7c7b4ac18040c347434342c2c98991de34d8bd0922170)) (KA 123 (Kz (Lm (BE 1069974 0x9810f1819723c2198811c23c140a0b05817c5ce21d28f88811d380445f752) (BE 799890 0x6012f0ea065e954884000102514a094c08028678138a004)) (KA 124 (KA 59 (BE 664214 0x2c3410f80ef00df02c5c4584210944318584d001f009200f) (BE 664469 0xb0010f40579601fc037e02c2e113041041196bb0589a2412)) (KA 125 (BE 394125 0x4b0b5c815875ae0888b683) (KA 93 (KA 126 (llp 0x3c40b0b5d0c14d8787c587847e304e2784b2) (BE 803734 0x5948097300aea07bdc3c1f85664242414ec24147f8f38022905173)) (ML (BE 1209239 0xd013f915f181cd1306ffd0040641801831680086a0d41a90186404ace5e2fa032d4095d) (BE 264069 0x18843550082)))))) (OU (KA 101 (Kz (KA 108 (llh 0x27036ea03f8410711842b2f1007f6) (BE 131977 0x20a3c17f2022412)) (BE 938646 0x2c0879808f800fc40a1c2e17cb9b84711c027508e0cf79d003e21e91c1a8a)) (Kz (BE 1340054 0x1d810f6c0473001fe81345617c17f08388c14f358d608f803ee9066b790401342b5806aca) (KA 127 (BE 938646 0x22033940879808f800fc40a1c2e17cb9b84711c027508e0cf79d004de91c1a8a) (KA 128 (BE 664980 0x1f02f6bdc6d6389edc1004005c0c03c07880cf0220162aa0) (BE 664209 0x3180b67d822f02c5c5d5ec6b40c42d0023800f))))) (KA 114 (BE 939413 0x11211f1f55289d0280801605c0470a3811c08e0b8170a01c78222402471e02) (KA 115 (lll 0x60bfb045c81587086b821329904a) (KA 129 (llx 0xe037c205dec11f041c46c097884cc2) (BE 394122 0x2de127f03be93904c865a))))))))) (Lm (KM ddE (BE 938647 0x96107b802ed0d0d1b2707071f1f411903013be0c00fa022f809c8ba)) (KM ddF (BE 1069719 0x8708398e3233994850811e23ca8f85a2db1121c5092c890c5aa88a7a)))) (OU (ML (KM ddQ (BE 1069975 0x77061d001bce430887c0fe4e070381c3e24f2f0f84063e166f33840c0050)) (Lm ddw ddK)) ddM))))) (KA 24 (Mw (KM (Kz (KA 60 (BE 533394 0x6037f059e32c1147e3048101e3041378) (llv 0x301ae860803fc5e304fe30c81073470)) (KA 131 (BE 398222 0x1061e0819dc27e202081f38) (BE 397967 0x1062e000fbae50f91006dc1018))) (Kz (KA 108 (BE 668304 0x304ae0a1003ebabb42e1379465400f5c29a) (llv 0x784be8000ff1c50c21784d3c20880d8)) (O4 (KA 104 ddR (BE 533394 0x2c23fc1643158c1241f8ce0450c01032)) ddc))) (KM ddd (KA 68 V6 (KA 40 (KA 44 (KA 65 (KA 75 (BE 525200 0x1c04f3043c828b97243af0a2118536c02a) (KA 46 (BE 525456 0x2c9812ffe10357310637030436172412110) (BE 132483 0x2139d))) (KA 54 ddi (KA 76 (BE 668559 0xc02bb021e8282f383063d3f1412f206b8) (BE 533648 0x1ab53c0b7804191e1831bcbe0802bca1e0)))) (KA 42 (llu 0x32cb011c021c75ae0895b098) (KA 64 (Kz ddj ddh) (BE 525200 0x1409f32a740470020e1c4069c0b446d422)))) (KA 132 (llo 0x181ff406fbc03f406c30cf27841292c92b0b8) (KA 130 (BE 664464 0x425859eb807e588d22c2e32cef20a3a2698) (KA 43 (KA 134 (KA 88 ddk (BE 264068 0x18a7a007)) (KA 57 (lll 0x6043b00fc819c61ae0808825a4d8) (BE 939152 0x4820fa547010fb9e2040ca2882e330e3c4e128601891c2))) (KA 80 (KA 135 (llh 0x206dd405f011f81a5183af12e01b38) (KA 47 (KA 136 (KA 35 (BE 394129 0x141270ac6c021c608293e3c45a6c8) (BE 660368 0x1036160c796083979f8b807f37c1f771badc5841)) (BE 803728 0x405cf257c03fb053334a082c708832a2031c494)) (BE 664465 0x241075da015d08303ea089633bc2b315d4678))) (BE 787345 0x19063c7049cc5d807e681982950982c8e187bb04b06f4ec))))))))) (KM (KA 56 (BE 533390 0x180bfc16cb0c81f8c13b00c098) (llg 0x5c0bfe0d671cb8704c91fc73830271c0972)) (KA 43 (KA 137 (Mw ddU (Kz (KA 41 (BE 1069718 0x182fe7007c00b65800f39438873e007ec15c91b7951b550528710e4920a0c) (BE 1069973 0x182ff43807e4d05b16338a1c21c7cf605756f1502e94b8a81450e10ef63b0)) (BE 799636 0x182ef0013e013115384ef830610678263910229c2711158))) ddV) (Mw ddW (BE 664214 0x402b2c800f09e1e64382c4de4320804f0f12234)))))) (KA 25 (KA 24 (Mw (KM (O4 (KA 104 ddR (llg 0x5c23fe0db871e1c13247f1cd52a8e1c0972)) (lls 0x3a504dc38b060c1831bc504bc383086b8)) (Kz (ML ddX (lll 0x6103a04000fd96486b82122db258)) ddY)) ddZ) (KA 89 (KA 35 (Mw (KA 50 (KM ddq (BE 394382 0x1f32201d8b127c086226c9012)) (Kz (NK (O4 ddl (KM (KA 97 ddt (BE 668813 0x3ebc380cfe948183a18291a6080250)) ddm)) (KM (KA 104 (BE 934803 0x16019cdcb81bf602b1c0e1e0ae55c2b8576e167de0ec532bb32) (llp 0x2c077c09be023d0410c31c30cd0cfe33861c54)) ddm)) (KA 42 (O4 (llx 0x148cc10711842011fc4274850) (KM (KA 97 ddt (BE 533650 0x1376833f988148a0c0f0c38306468425867cad0)) dds)) (KM (KA 90 (Lm (llx 0x204ddc03f9bc0820f1dc27e2067b0) (BE 529289 0x4005deecf002dd657800)) (KA 95 (KA 139 (BE 803732 0x2c0afb2482b06bc4745c3c1f8665986614c434ff8f3635471) (BE 533394 0xc0afb6fc177db1d8c12c70c349bf8cdaf459)) ddr)) (BE 533394 0x605df64b04b1c30c33c12f8c328027e))))) (KA 50 (KM ddq (BE 668310 0x28077d10831c5345141051003f72866441a90248)) (Lm (KM ddu (BE 799635 0x9e9081c0fc4e1831e0c395f04c114cd3a80c4b8)) ddv))) (KM (BE 938899 0x481af593c12030384c6613099bc0273e2660100cd0e190) (Mw (lls 0x3035eca822a34285024c0012bc5307d1070) (BE 803733 0xa06bd8a414040c2c6c2c2c0000600004b18b303b440f0)))) (Mw (KA 35 (KA 57 (KA 90 ddD (KA 105 (Kz (ML (KM Bsd (BE 398479 0x4d70a0e3e025c607051f08e4508c0)) ddy) (Lm (NK (BE 803983 0x17808280cbcc881505817c58a837c2c0c7a2450) (KM (BE 803729 0xe26065dfe50b05f1fbb093be2c1c90505fa90d2) BnP)) (KM (BE 934805 0xd032e7e8c5c3c240c1c11ca384706823e33e09d8080987a118) (llr 0x7f01c780a30850100f880870228)))) (KA 138 (Kz (O4 (KM (BE 668564 0x3033efbe0c1830e1c7870e6c09fe385244a279d2) (BE 534160 0x1410fcfcd3f82814808004e0621e0106f000d82)) (ML (KM (BE 803988 0xd6300cfd02a230302409c343a0d068cc081463bc34fa0461e4) ddX) ddy)) (KA 104 (KM (KA 133 (KA 140 (NK (BE 803730 0x2061d7810c037ea2c160bc18981a5960ef1a0a00ff1248) (BE 1205138 0x28c8695814f7dc96073ea00c07053ca9e14f0ff808f4f82ac64cffad8072)) (OU (BE 799889 0xbb3053fd3abce81785f4e23e6037c0bbf000b080330) (BE 664463 0x47440afc209fe01fcf20607cd994803fc19948))) (KA 34 (BE 787346 0x1504057e006dfe0a8100e0a0a850a81405008f483c3b8a6aa) (BE 398482 0x5c035f81c8081c2182092151f09e05450))) (KA 110 (llt 0x4053c0df820470e1eb88f882a9b8a58) (BE 664467 0x209bcb111e70c303de1843782da6b8840050))) (KM (OU (llp 0x3406fcd0c1e31c30d1107e33041c02050) (BE 656276 0x7043e60dbac07f791838783938383ca949783ba1a1384a1a)) (BE 803732 0xb02ee602bc4a410a464242414f01c0c678939022f03242)))) (KA 106 (BE 1745555 0x5bc03fe8e01f98a06d9e8a250cf84644662613308984107600fc0d19e657b33f007c83b0cf5072) (KA 48 (KA 141 (O4 (BE 132742 0x19b3b418002) (KA 142 (KM (BE 1074066 0x17023f982278d19060170bc12e52e12e1748ce5e31091972600b2) (BE 934805 0x2017f00201ff0031e4180c1c387838312008d418d05283c29072)) (BE 1209236 0x16819f02069fea0105013c13f14c6985309ebf4028e8e2884469e0144e0272))) (BE 1069971 0x45065ea12028e4501ffa120383c0ee4ee0ee1e67290cbc12c1d9e125)) (KA 96 (BE 665221 0x6277157a64f08) (Lm (BE 803728 0x180ff1010f6065d5d104070f44eed2f890864e908f2) (BE 1201297 0x44083cc8581379804bd1f21889b013493714dc137430a21adc09b888443)))))))) (llo 0x180afcb04b1c30c1f61f8c1bae22050)) (OU (ML ddI ddL) ddM)) (KA 35 (KA 112 (BE 529298 0x1c0b701af3b040e23084216b88274c20) (KA 79 (KA 108 (Kz (BE 668560 0xc039c815f82850505c418103184bc506f66) (KA 142 (KA 140 (BE 938896 0x2407fdc0738c0bfa81617098cc261735a578a859ae4a3) (BE 803727 0x2c5407fd7025df809f605bd0482c17cb64e9419ac13d)) (Lm (BE 533391 0x34e8197c83010d33526109b2822) (BE 1057683 0x878cc09717832e9f5082413c0a421828ca8c28c2c3135305300fd018d)))) (BE 799891 0x14812f37240afe0d0280b840c04061811b15e14f806c0a9d30)) (ML (KM Bsd (BE 398479 0xfae10bc081ddc607087c200a4804)) (KA 105 (Lm (NK (BE 668815 0x332e29240a3c99028178a241bc2829d1250) (KM (BE 664465 0x1fc795c1977f2181f1f7816df19c30be9b11a) BnP)) (BE 398477 0x1400cbdd6009c5c1dc1f0a0450)) (OU (KM (llp 0x3030ef01bf343078c70c344fe33041c90470) (BE 668310 0xa061a2037688418e29a28a082886b72801e400fa90278)) (NK (BE 803986 0x1265e2c9302ef10302c0bc0c2603258983bc3416762510) (KA 96 (BE 394125 0x3283ae404cb0c5011f8206a83) (KA 104 (KM (BE 533391 0x1afcecf04fe010e8058e1ae6f0805788ba) (BE 664467 0x4d79d9704fcf021d00b1c312c16a02d4e1399911a)) (KM (BE 394889 0xc5e439cba4840a118142) (BE 263817 0xc60045f01d08064042)))))))))) (OU (ML (KM ddQ (BE 799635 0xf830f00439081c0fd60c138e0c3831be09b68c11b0)) (KM (Lm ddJ ddK) (BE 803478 0x9030d80435080c3893224481024c08355c9003c400f94804f8))) ddM))))) (KA 24 (Mw (KM Zu (Kz (KA 36 (BE 668563 0x1ce826e1c583060c18de2822204b83086b8) ddb) ddY)) ddZ) (KM (KA 53 (BE 799634 0x3014fc1af0e5c3811231c70e404070e050b8) (lls 0xb814fc1af0e5c382648ce39c181c3812e2b8)) (KA 43 (KA 137 (Mw ddU (BE 1073813 0x60d1d615005eb1583c1e2b1183c3e0a39f2b0f23d562b05210a6c)) ddV) (Mw ddW (BE 799381 0x100ac990017e386182e70c704df099935c704847c))))))) (KA 143 (BE 264067 0x7b8021e) (KM (KA 104 (BE 393868 0xe09b6123013807dcee12009c4c) (KA 144 (BE 525199 0x2c7826f61238831e01fb990ebc1be25044a) (KA 145 (KA 53 (BE 529294 0x1082d780af040e01f9d1d4c412a2783) (BE 525198 0x1830b5fc0af1061c03f7321d9b839044a)) (KA 53 (BE 529548 0x85e167ce057c081ee7092e101643) (BE 525198 0x7859f60578831e01fb990e8c1b831044a))))) (KA 146 (BE 397966 0x15e1bf08f00fbb0f790b401b0a) (KA 53 (BE 529293 0x3c2cf3815e083c03f3a3ab88254683) (lll 0x5c2cfa057804700fd981a20b215022)))))) h (by decide+kernel)
theorem Ikp {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw VW OR WA:ℤ}
 (KY:Cell .nq zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw)
 (AAo:AHb .nq zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd True)
 (ACP:zs=max 0 (-WA))
 (joint:uoL zo zl zg Ki KQ LO zR zT zP zd WA)
 (OJ:uoO za ze zi zm zo zd Ki KQ LO)
 (Ag7:zR-zT-(zR-zT)%4≤VW)
 :0≤2*za+2*(zk+4*zH)+zo+4*zT+11*zi-2*zb-2*(za%2)+2*zP+2*VW:=by
 have st:0≤zi∧0≤zb∧zb≤zi∧0≤ze∧ze≤1∧0≤zH∧zi+zH≤ze:=by
  have b:=KY.bs;have H:=KY.h0;have h:=KY.hc;have e:=KY.hh;have U:=KY.data.site
  clear * - b H h e U
  omega
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have non:=KY.nz rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have Um:=new.2.1
 have Un:=new.2.2.AFb
 have YD:=new.2.2.y₀
 have YE:=new.2.2.BGU
 have BSd:=tr.1
 have CMa:=tr.2.1
 have CMb:=tr.2.2 True.intro
 have D6F:=AAo.1 rfl
 obtain ⟨Bjw,joint2,joint3,joint4⟩:=joint
 have Ci0:=Ci0 rfl KY OJ joint4.1
 have DgT:=OJ.2.2
 unfold Tri at cf cg BSd CMa CMb Bjw joint2 joint3 joint4
 have oji:0≤zo+zi:=by have a:=KY.data.leading;have m:=KY.data.middle;have y:=KY.data.source;have g:=KY.data.factor;have e:=KY.bs;clear * - a m y g e;omega
 have dji:0≤zd+zi:=by have e:=KY.data.Zd;have z:=KY.data.ABq;have bs:=KY.bs;clear * - bs e z oji;omega
 have Ccu:=KY.Ov
 have DSI:=KY.data.ALS
 have cone:=KY.one
 have ca:=KY.data.leading
 have ch:=KY.data.middle
 have cm:=KY.data.Sk
 have cmu:=KY.data.AD6
 have CIC:=KY.data.oA
 have cl:=KY.data.ADp
 have cpl:=KY.data.AEc
 have CAK:=KY.data.polar
 have cpi:=KY.data.Uu
 have cft:=KY.data.mX
 have CAL:=KY.data.AFy
 have cf0:=KY.data.ABq
 have cy0:=KY.data.source
 have cg0:=KY.g0
 have cG0:=KY.g1
 have cs:=KY.s0
 have Bmf:=KY.node
 have ctp:=KY.tp
 have cro:=KY.ro
 have Ccx:=KY.WW
 have CxB:=KY.AIl
 have caa:=KY.yr
 have cbb:=KY.data.Px
 have B6F:=KY.red
 have UG:(zR-zT)%2=0∧(zP-zd)%2=0∧
   zo=2*zd+zF∧za+zh=2*zo+zy∧NC=zo+2*zg∧zQ=zd+2*Ki∧
   2*zX=zk+4*zH-2*za-4*zR∧2*zY=zo+2*zg-zl-2*za-4*zR∧
   zU=zo+2*zg+zT-za-2*zR∧NN=zo+zg+KQ-za-zR:=by
  have a:=KY.data.factor
  have b:=KY.data.tX
  have c:=KY.data.Zd
  have d:=KY.data.ADu
  clear * - a b c d new non cx cy cu cz
  omega
 by_contra! KG
 have x0:0≤(za/2):=OC UG ca
 have x1:0≤(za%2):=OB UG
 have x2:0≤(-1)*(za%2)+1:=OB UG
 have x3:0≤(zF):=OC UG cf0
 have x4:0≤(-1)*(zF)+1:=OC UG cf0
 have x5:0≤(-1)*(zy)+1:=OC UG cy0
 have x6:0≤(KQ):=OC UG caa
 have x7:0≤(LO):=OC UG cbb
 have x8:0≤(zm):=OC UG cm
 have x9:0≤4*(zd)+2*(zF)+4*(zg)+(-1)*(zm):=OC UG cmu
 have KW:0≤(-1)*(zm)+2*((zm+1)/2):=OB UG
 have LH:0≤(zs):=OC UG cs
 have LS:0≤(-1)*(ze)+1:=OC UG st
 have LU:0≤(zi):=OC UG st
 have Kp:0≤(zi)+(-1)*(zb):=OC UG st
 have KN:0≤(zH):=OC UG st
 have La:0≤(ze)+(-1)*(zi)+(-1)*(zH):=OC UG st
 have Ku:0≤(-2)*(za/2)+(-1)*(za%2)+4*(zd)+2*(zF)+(zy)+(zi):=OC UG ch
 have KV:0≤2*(za/2)+(za%2)+2*(zR)+(zX)+(-1)*((zm+1)/2)+(zi)+(-2)*(zH):=OC UG CIC
 have KL:(0≤2*(za/2)+(za%2)+2*(zR)+(-1)*((zm+1)/2)+(zi)∨0≤2*(za/2)+(za%2)+(-2)*(zd)+(-1)*(zF)+(-2)*(zg)+2*(zR)+(zm)+(zi)):=OC UG cpl
 have MI:0≤4*(za/2)+2*(za%2)+5*(zR)+(-2)*((zR-zT)/2)+2*(zX)+3*(zi)+(-4)*(zH):=OC UG ctp
 have MU:0≤(zd)+((zP-zd)/2):=OC UG non
 have MJ:(0≤(-2)*(za/2)+(-1)*(za%2)+(-2)*(zR)+((zo+2*zg-zl)/2)∨0≤(-2)*(za/2)+(-1)*(za%2)+(-2)*(zR)+(-1)*(zX)+((zo+2*zg-zl)/2)):=OC UG cf
 have MD:(0≤(zg)+(-1)*(KQ)+(-2)*((zR-zT)/2)∨0≤2*(zd)+(zF)+2*(zg)+(zR)+(-2)*((zR-zT)/2)+(-1)*((zo+2*zg-zl)/2)):=OC UG cg
 have Mq:(0≤(-1)*(zg)+(-1)*(LO)+((zP-zd)/2)∨0≤(-1)*(Ki)+(-1)*(KQ)+((zP-zd)/2)):=OC UG joint4
 have NJ:(0≤(Ki)+(zR)+(-2)*((zR-zT)/2)+(-1)*(WA)∨0≤(Ki)+(-1)*(LO)+(-2)*((zR-zT)/2)):=OC UG Bjw
 have Ms:0≤(WA)+(zs):=OC UG ACP
 have Lr:0≤13*(za/2)+6*(za%2)+(-1)*(zd)+(-4)*(zF)+(-4)*(zg)+12*(zR)+3*((zP-zd)/2)+6*(zX)+4*((zo+2*zg-zl)/2)+(-1)*(zs)+14*(zi)+(-3)*(zb)+(-12)*(zH):=OC UG D6F
 have NP:0≤3*(za/2)+(za%2)+(zd)+2*(zR)+((zP-zd)/2)+(zX)+(-1)*(zs)+2*(zi)+(-2)*(zH):=OC UG Ci0
 have Nb:0≤(-1)*((zR-zT)/2)+2*((zR-zT)/4)+1:=OB UG
 have Nk:0≤(VW)+(-4)*((zR-zT)/4):=OC UG Ag7
 have OV:0≤(-12)*(za/2)+(-4)*(za%2)+(-4)*(zd)+(-1)*(zF)+(-12)*(zR)+8*((zR-zT)/2)+(-4)*((zP-zd)/2)+(-4)*(zX)+(-11)*(zi)+2*(zb)+(-2)*(VW)+(-1):=OC UG KG
 have PK:(0≤(VW)∨0≤(-1)*(VW)+(-1)):=OB ca
 have O9:(0≤(zF)+(-1)∨0≤(-1)*(zF)):=OB ca
 have RG:(0≤2*(zd)+(zF)+(zR)∨0≤(-2)*(zd)+(-1)*(zF)+(-1)*(zR)+(-1)):=OB ca
 have Ri:(0≤2*(za/2)+(za%2)+2*(zR)+(zX)+(-2)*(zH)+(-1)∨0≤(-2)*(za/2)+(-1)*(za%2)+(-2)*(zR)+(-1)*(zX)+2*(zH)):=OB ca
 have TU:(0≤(-1)*(zd)+(LO)+(-1)∨0≤(zd)+(-1)*(LO)):=OB ca
 have TG:(0≤(zd)+(-1)*((zm+1)/2)∨0≤(-1)*(zd)+((zm+1)/2)+(-1)):=OB ca
 have VE:(0≤(zd)+(Ki)+(-1)∨0≤(-1)*(zd)+(-1)*(Ki)):=OB ca
 have VX:(0≤(zd)+(zR)+(-2)*((zR-zT)/2)∨0≤(-1)*(zd)+(-1)*(zR)+2*((zR-zT)/2)+(-1)):=OB ca
 have Xa:(0≤(zd)+(zg)+(-1)∨0≤(-1)*(zd)+(-1)*(zg)):=OB ca
 have Xd:(0≤(-1)*(zd)+(zs)+(-1)∨0≤(zd)+(-1)*(zs)):=OB ca
 have Xk:(0≤(zR)+((zm+1)/2)+(-1)∨0≤(-1)*(zR)+(-1)*((zm+1)/2)):=OB ca
 have pQ:(0≤(za%2)+(-1)∨0≤(-1)*(za%2)):=OB ca
 have sN:(0≤((zR-zT)/2)+(-2)∨0≤(-1)*((zR-zT)/2)+1):=OB ca
 have sO:(0≤((zo+2*zg-zl)/2)+((zm+1)/2)+(-1)∨0≤(-1)*((zo+2*zg-zl)/2)+(-1)*((zm+1)/2)):=OB ca
 have x46:(0≤((zR-zT)/4)+(-1)∨0≤(-1)*((zR-zT)/4)):=OB ca
 have x47:(0≤(zg)+(LO)+(-1)*((zP-zd)/2)∨0≤(-1)*(zg)+(-1)*(LO)+((zP-zd)/2)+(-1)):=OB ca
 have yM:(0≤4*(zR)+(zm)∨0≤(-4)*(zR)+(-1)*(zm)+(-1)):=OB ca
 have x49:(0≤(zi)+(-1)∨0≤(-1)*(zi)):=OB ca
 have x50:(0≤(zd)+(-1)*((zm+1)/2)+(-1)∨0≤(-1)*(zd)+((zm+1)/2)):=OB ca
 have x51:(0≤(-3)*((zR-zT)/2)+(zm)∨0≤3*((zR-zT)/2)+(-1)*(zm)+(-1)):=OB ca
 have x52:(0≤(zR)+((zR-zT)/2)+(-1)∨0≤(-1)*(zR)+(-1)*((zR-zT)/2)):=OB ca
 have x53:(0≤(za/2)+(zR)+(-1)*(zH)∨0≤(-1)*(za/2)+(-1)*(zR)+(zH)+(-1)):=OB ca
 have x54:(0≤((zR-zT)/2)+(-1)*((zm+1)/2)∨0≤(-1)*((zR-zT)/2)+((zm+1)/2)+(-1)):=OB ca
 have x55:(0≤(-1)*(zg)+((zR-zT)/2)+(-1)∨0≤(zg)+(-1)*((zR-zT)/2)):=OB ca
 have x56:(0≤(Ki)+(zR)+(-2)*((zR-zT)/2)∨0≤(-1)*(Ki)+(-1)*(zR)+2*((zR-zT)/2)+(-1)):=OB ca
 have x57:(0≤(-2)*(za/2)+(-1)*(za%2)+2*(zd)+(zF)+2*(zg)+(-1)*(zR)+(-2)*((zR-zT)/2)+(-1)∨0≤2*(za/2)+(za%2)+(-2)*(zd)+(-1)*(zF)+(-2)*(zg)+(zR)+2*((zR-zT)/2)):=OB ca
 have x58:(0≤(zX)+(-1)*(zm)∨0≤(-1)*(zX)+(zm)+(-1)):=OB ca
 have x59:(0≤(zX)+(-2)*((zm+1)/2)∨0≤(-1)*(zX)+2*((zm+1)/2)+(-1)):=OB ca
 have x60:(0≤(zg)+(-1)∨0≤(-1)*(zg)):=OB ca
 have x61:(0≤3*(zR)+(zX)+(-1)∨0≤(-3)*(zR)+(-1)*(zX)):=OB ca
 have x62:(0≤(zX)+(-1)*(zs)+(-1)∨0≤(-1)*(zX)+(zs)):=OB ca
 have x63:(0≤2*(zd)+(zF)+(zR)+(-1)∨0≤(-2)*(zd)+(-1)*(zF)+(-1)*(zR)):=OB ca
 have x64:(0≤(za/2)+(-1)∨0≤(-1)*(za/2)):=OB ca
 have x65:(0≤(-3)*((zR-zT)/2)+(zX)∨0≤3*((zR-zT)/2)+(-1)*(zX)+(-1)):=OB ca
 have x66:(0≤(-4)*(zd)+(-2)*(zF)+(zX)+(-1)∨0≤4*(zd)+2*(zF)+(-1)*(zX)):=OB ca
 have x67:(0≤(zg)+(zR)∨0≤(-1)*(zg)+(-1)*(zR)+(-1)):=OB ca
 have x68:(0≤2*(zd)+(zF)+2*(zg)+(-1)*(zm)∨0≤(-2)*(zd)+(-1)*(zF)+(-2)*(zg)+(zm)+(-1)):=OB ca
 have x69:(0≤(-2)*(za/2)+(-1)*(za%2)+2*(zd)+(zF)+2*(zg)+(-4)*((zR-zT)/2)+1∨0≤2*(za/2)+(za%2)+(-2)*(zd)+(-1)*(zF)+(-2)*(zg)+4*((zR-zT)/2)+(-2)):=OB ca
 have x70:(0≤(zd)+((zP-zd)/2)+(-1)∨0≤(-1)*(zd)+(-1)*((zP-zd)/2)):=OB ca
 have x71:(0≤(zR)+(zs)∨0≤(-1)*(zR)+(-1)*(zs)+(-1)):=OB ca
 have x72:(0≤2*(zd)+(zF)+2*(zg)+(zR)+(-2)*((zR-zT)/2)+(-1)*((zo+2*zg-zl)/2)+(-1)∨0≤(-2)*(zd)+(-1)*(zF)+(-2)*(zg)+(-1)*(zR)+2*((zR-zT)/2)+((zo+2*zg-zl)/2)):=OB ca
 have x73:(0≤(-1)*((zR-zT)/2)+1∨0≤((zR-zT)/2)+(-2)):=OB ca
 have x74:(0≤((zo+2*zg-zl)/2)+(VW)∨0≤(-1)*((zo+2*zg-zl)/2)+(-1)*(VW)+(-1)):=OB ca
 have x75:(0≤(zd)+(zg)+(-2)∨0≤(-1)*(zd)+(-1)*(zg)+1):=OB ca
 have x76:(0≤(zd)+((zP-zd)/2)+(-2)∨0≤(-1)*(zd)+(-1)*((zP-zd)/2)+1):=OB ca
 have x77:(0≤(-2)*(zR)+((zo+2*zg-zl)/2)+(-1)∨0≤2*(zR)+(-1)*((zo+2*zg-zl)/2)):=OB ca
 have x78:(0≤(zR)+(-1)*((zo+2*zg-zl)/2)+(-1)∨0≤(-1)*(zR)+((zo+2*zg-zl)/2)):=OB ca
 have x79:(0≤(Ki)+3*(zR)+(-1)∨0≤(-1)*(Ki)+(-3)*(zR)):=OB ca
 have x80:(0≤(zb)+(-1)∨0≤(-1)*(zb)):=OB ca
 have x81:(0≤2*(zR)+((zm+1)/2)∨0≤(-2)*(zR)+(-1)*((zm+1)/2)+(-1)):=OB ca
 have x82:(0≤(zR)+((zm+1)/2)+(-2)∨0≤(-1)*(zR)+(-1)*((zm+1)/2)+1):=OB ca
 have x83:(0≤(zm)+(-2)*((zm+1)/2)∨0≤(-1)*(zm)+2*((zm+1)/2)+(-1)):=OB ca
 have x84:(0≤(-2)*((zm+1)/2)+(VW)+4∨0≤2*((zm+1)/2)+(-1)*(VW)+(-5)):=OB ca
 have x85:(0≤((zo+2*zg-zl)/2)+2*(zm)+(-6)∨0≤(-1)*((zo+2*zg-zl)/2)+(-2)*(zm)+5):=OB ca
 have x86:(0≤((zR-zT)/2)+(-1)*(zm)+2∨0≤(-1)*((zR-zT)/2)+(zm)+(-3)):=OB ca
 have x87:(0≤(-2)*(za/2)+(-1)*(za%2)+2*(zd)+(zF)+2*(zg)+(-2)*(zR)+(-1)*(zm)+(-1)*(zi)∨0≤2*(za/2)+(za%2)+(-2)*(zd)+(-1)*(zF)+(-2)*(zg)+2*(zR)+(zm)+(zi)+(-1)):=OB ca
 have x88:(0≤((zR-zT)/2)+(-1)∨0≤(-1)*((zR-zT)/2)):=OB ca
 have x89:(0≤(-1)*(za/2)+(-1)*(za%2)+2*(zd)+(zF)∨0≤(za/2)+(za%2)+(-2)*(zd)+(-1)*(zF)+(-1)):=OB ca
 have x90:(0≤(zd)+2*(Ki)+6*(zR)+(-1)∨0≤(-1)*(zd)+(-2)*(Ki)+(-6)*(zR)):=OB ca
 have x91:(0≤(zR)+((zP-zd)/2)+(-1)∨0≤(-1)*(zR)+(-1)*((zP-zd)/2)):=OB ca
 have x92:(0≤(Ki)+(-1)∨0≤(-1)*(Ki)):=OB ca
 have x93:(0≤(-2)*(za/2)+(-1)*(za%2)+(-4)*(zd)+(-2)*(zF)+(-2)*(zR)+((zo+2*zg-zl)/2)∨0≤2*(za/2)+(za%2)+4*(zd)+2*(zF)+2*(zR)+(-1)*((zo+2*zg-zl)/2)+(-1)):=OB ca
 have x94:(0≤(-3)*(zd)+2*((zR-zT)/2)+(-1)∨0≤3*(zd)+(-2)*((zR-zT)/2)):=OB ca
 have x95:(0≤(-4)*(zd)+(zm)∨0≤4*(zd)+(-1)*(zm)+(-1)):=OB ca
 have x96:(0≤(Ki)+3*(zR)∨0≤(-1)*(Ki)+(-3)*(zR)+(-1)):=OB ca
 have x97:(0≤(za/2)+(zR)+(-1)*(zH)+(-1)∨0≤(-1)*(za/2)+(-1)*(zR)+(zH)):=OB ca
 have x98:(0≤(za/2)+(-1)*(zd)+(-1)∨0≤(-1)*(za/2)+(zd)):=OB ca
 have x99:(0≤(-2)*((zR-zT)/2)+((zm+1)/2)∨0≤2*((zR-zT)/2)+(-1)*((zm+1)/2)+(-1)):=OB ca
 have BWC:(0≤(zm)+(-1)*((zm+1)/2)+(-2)∨0≤(-1)*(zm)+((zm+1)/2)+1):=OB ca
 have BWD:(0≤(WA)+(zm)+(-1)∨0≤(-1)*(WA)+(-1)*(zm)):=OB ca
 have BZ0:(0≤(za/2)+(-1)*(zd)∨0≤(-1)*(za/2)+(zd)+(-1)):=OB ca
 have BZ1:(0≤(-2)*((zR-zT)/2)+(zs)+(-1)∨0≤2*((zR-zT)/2)+(-1)*(zs)):=OB ca
 have BeO:(0≤(zR)+((zm+1)/2)∨0≤(-1)*(zR)+(-1)*((zm+1)/2)+(-1)):=OB ca
 have BeP:(0≤(-2)*(za/2)+(-1)*(za%2)+2*(zd)+(zF)+2*(zg)+(-4)*((zR-zT)/2)∨0≤2*(za/2)+(za%2)+(-2)*(zd)+(-1)*(zF)+(-2)*(zg)+4*((zR-zT)/2)+(-1)):=OB ca
 have BeQ:(0≤(-3)*(zd)+(Ki)+(-1)∨0≤3*(zd)+(-1)*(Ki)):=OB ca
 have BeR:(0≤(zR)∨0≤(-1)*(zR)+(-1)):=OB ca
 have BeS:(0≤(za/2)+(zd)∨0≤(-1)*(za/2)+(-1)*(zd)+(-1)):=OB ca
 have BeT:(0≤3*(zR)+2*((zR-zT)/2)+(-1)∨0≤(-3)*(zR)+(-2)*((zR-zT)/2)):=OB ca
 have BeU:(0≤(zm)+(-2)*(zs)∨0≤(-1)*(zm)+2*(zs)+(-1)):=OB ca
 have BeV:(0≤(WA)+2*(zs)+(-2)∨0≤(-1)*(WA)+(-2)*(zs)+1):=OB ca
 have Biz:(0≤(-1)*(zg)+((zR-zT)/2)∨0≤(zg)+(-1)*((zR-zT)/2)+(-1)):=OB ca
 have Bnv:(0≤(zg)+(zR)+(-1)∨0≤(-1)*(zg)+(-1)*(zR)):=OB ca
 have Bnw:(0≤(-2)*(zg)+2*((zR-zT)/2)+(-1)*((zP-zd)/2)∨0≤2*(zg)+(-2)*((zR-zT)/2)+((zP-zd)/2)+(-1)):=OB ca
 have Bnx:(0≤(WA)+((zm+1)/2)∨0≤(-1)*(WA)+(-1)*((zm+1)/2)+(-1)):=OB ca
 have Bny:(0≤((zm+1)/2)+(-1)*(zs)∨0≤(-1)*((zm+1)/2)+(zs)+(-1)):=OB ca
 have Bnz:(0≤((zR-zT)/2)+(WA)+1∨0≤(-1)*((zR-zT)/2)+(-1)*(WA)+(-2)):=OB ca
 have Bn0:(0≤2*((zR-zT)/2)+((zo+2*zg-zl)/2)+(-2)∨0≤(-2)*((zR-zT)/2)+(-1)*((zo+2*zg-zl)/2)+1):=OB ca
 have Bn1:(0≤(-2)*((zm+1)/2)+(zs)+1∨0≤2*((zm+1)/2)+(-1)*(zs)+(-2)):=OB ca
 have Bn2:(0≤2*((zR-zT)/2)+(WA)∨0≤(-2)*((zR-zT)/2)+(-1)*(WA)+(-1)):=OB ca
 have Bn3:(0≤3*(zR)+(zm)+(-1)∨0≤(-3)*(zR)+(-1)*(zm)):=OB ca
 have Bn4:(0≤2*(zR)+(zs)+(-1)∨0≤(-2)*(zR)+(-1)*(zs)):=OB ca
 have Bn5:(0≤(za/2)+(zd)+(-1)∨0≤(-1)*(za/2)+(-1)*(zd)):=OB ca
 have Bn6:(0≤2*(zR)+(zs)∨0≤(-2)*(zR)+(-1)*(zs)+(-1)):=OB ca
 have Bn7:(0≤2*(WA)+(zm)+2∨0≤(-2)*(WA)+(-1)*(zm)+(-3)):=OB ca
 have Bn8:(0≤((zm+1)/2)+(-1)*(zs)+1∨0≤(-1)*((zm+1)/2)+(zs)+(-2)):=OB ca
 have BtQ:(0≤(WA)+2*((zm+1)/2)+(-1)∨0≤(-1)*(WA)+(-2)*((zm+1)/2)):=OB ca
 have BtR:(0≤((zR-zT)/2)+(WA)+2∨0≤(-1)*((zR-zT)/2)+(-1)*(WA)+(-3)):=OB ca
 have BtS:(0≤2*(zR)+((zm+1)/2)+1∨0≤(-2)*(zR)+(-1)*((zm+1)/2)+(-2)):=OB ca
 have BtT:(0≤(LO)+(zR)∨0≤(-1)*(LO)+(-1)*(zR)+(-1)):=OB ca
 have BtU:(0≤(-2)*(za/2)+(-1)*(za%2)+2*(zd)+(zF)+2*(zg)+(-1)*(zR)+(-2)*((zR-zT)/2)∨0≤2*(za/2)+(za%2)+(-2)*(zd)+(-1)*(zF)+(-2)*(zg)+(zR)+2*((zR-zT)/2)+(-1)):=OB ca
 have BtV:(0≤2*(zd)+(zF)+2*(zg)+2*(zR)+(-1)∨0≤(-2)*(zd)+(-1)*(zF)+(-2)*(zg)+(-2)*(zR)):=OB ca
 have BtW:(0≤(zd)+2*(Ki)+6*(zR)∨0≤(-1)*(zd)+(-2)*(Ki)+(-6)*(zR)+(-1)):=OB ca
 have BtX:(0≤(zR)+4*((zR-zT)/2)+(-1)∨0≤(-1)*(zR)+(-4)*((zR-zT)/2)):=OB ca
 have B7L:(0≤(-2)*(za/2)+(-1)*(za%2)+2*(zd)+(zF)+2*(zg)+(-4)*((zR-zT)/2)+2∨0≤2*(za/2)+(za%2)+(-2)*(zd)+(-1)*(zF)+(-2)*(zg)+4*((zR-zT)/2)+(-3)):=OB ca
 have B7M:(0≤3*(zR)+2*((zR-zT)/2)+1∨0≤(-3)*(zR)+(-2)*((zR-zT)/2)+(-2)):=OB ca
 have B7N:(0≤(zR)+4*((zR-zT)/2)∨0≤(-1)*(zR)+(-4)*((zR-zT)/2)+(-1)):=OB ca
 have B7O:(0≤(-4)*(zd)+(zX)+(-1)∨0≤4*(zd)+(-1)*(zX)):=OB ca
 have B7P:(0≤3*(zR)+2*((zR-zT)/2)+(-2)∨0≤(-3)*(zR)+(-2)*((zR-zT)/2)+1):=OB ca
 have B7Q:(0≤(VW)+(-1)∨0≤(-1)*(VW)):=OB ca
 have CFQ:(0≤(-1)*(za/2)+(zm)+(-1)∨0≤(za/2)+(-1)*(zm)):=OB ca
 have CFR:(0≤(-4)*(zd)+(zX)∨0≤4*(zd)+(-1)*(zX)+(-1)):=OB ca
 have CFS:(0≤((zR-zT)/4)∨0≤(-1)*((zR-zT)/4)+(-1)):=OB ca
 have CFT:(0≤(-1)*(za/2)+(zm)∨0≤(za/2)+(-1)*(zm)+(-1)):=OB ca
 have CPT:(0≤(zR)+(-2)*((zR-zT)/2)+(-1)∨0≤(-1)*(zR)+2*((zR-zT)/2)):=OB ca
 have CaI:(0≤2*(zd)+(zF)+2*(zg)+(-1)∨0≤(-2)*(zd)+(-1)*(zF)+(-2)*(zg)):=OB ca
 exact cert (.branch 15 (.branch 7 (.branch 3 (.branch 1 (.leaf (za/2)) (.branch 2 (.leaf (za%2)) (.leaf (zd)))) (.branch 5 (.branch 4 (.leaf (zF)) (.leaf (zy))) (.branch 6 (.leaf (zg)) (.leaf (Ki))))) (.branch 11 (.branch 9 (.branch 8 (.leaf (KQ)) (.leaf (LO))) (.branch 10 (.leaf (zR)) (.leaf ((zR-zT)/2)))) (.branch 13 (.branch 12 (.leaf ((zP-zd)/2)) (.leaf (WA))) (.branch 14 (.leaf (zX)) (.leaf ((zo+2*zg-zl)/2)))))) (.branch 23 (.branch 19 (.branch 17 (.branch 16 (.leaf (zm)) (.leaf ((zm+1)/2))) (.branch 18 (.leaf (zs)) (.leaf (ze)))) (.branch 21 (.branch 20 (.leaf (zi)) (.leaf (zb))) (.branch 22 (.leaf (zH)) (.leaf (zw))))) (.branch 27 (.branch 25 (.branch 24 (.leaf (zX/2)) (.leaf (zY/2))) (.branch 26 (.leaf ((zg-KQ)/2)) (.leaf (OR)))) (.branch 29 (.branch 28 (.leaf (VW)) (.leaf ((zR-zT)/4))) (.branch 30 (.leaf ((zX+zU)/2)) (.leaf ((zX+zY+(zg-KQ))/2))))))) ⟨⟨⟨⟨⟨⟨⟨x0,x1⟩,⟨x2,x3⟩⟩,⟨⟨x4,x5⟩,⟨x6,⟨x7,x8⟩⟩⟩⟩,⟨⟨⟨x9,KW⟩,⟨LH,LS⟩⟩,⟨⟨LU,Kp⟩,⟨KN,⟨La,Ku⟩⟩⟩⟩⟩,⟨⟨⟨⟨KV,KL⟩,⟨MI,MU⟩⟩,⟨⟨MJ,MD⟩,⟨Mq,⟨NJ,Ms⟩⟩⟩⟩,⟨⟨⟨Lr,NP⟩,⟨Nb,Nk⟩⟩,⟨⟨OV,PK⟩,⟨O9,⟨RG,Ri⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨TU,TG⟩,⟨VE,VX⟩⟩,⟨⟨Xa,Xd⟩,⟨Xk,⟨pQ,sN⟩⟩⟩⟩,⟨⟨⟨sO,x46⟩,⟨x47,yM⟩⟩,⟨⟨x49,x50⟩,⟨x51,⟨x52,x53⟩⟩⟩⟩⟩,⟨⟨⟨⟨x54,x55⟩,⟨x56,x57⟩⟩,⟨⟨x58,x59⟩,⟨x60,⟨x61,x62⟩⟩⟩⟩,⟨⟨⟨x63,x64⟩,⟨x65,⟨x66,x67⟩⟩⟩,⟨⟨x68,x69⟩,⟨x70,⟨x71,x72⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨x73,x74⟩,⟨x75,x76⟩⟩,⟨⟨x77,x78⟩,⟨x79,⟨x80,x81⟩⟩⟩⟩,⟨⟨⟨x82,x83⟩,⟨x84,x85⟩⟩,⟨⟨x86,x87⟩,⟨x88,⟨x89,x90⟩⟩⟩⟩⟩,⟨⟨⟨⟨x91,x92⟩,⟨x93,x94⟩⟩,⟨⟨x95,x96⟩,⟨x97,⟨x98,x99⟩⟩⟩⟩,⟨⟨⟨BWC,BWD⟩,⟨BZ0,⟨BZ1,BeO⟩⟩⟩,⟨⟨BeP,BeQ⟩,⟨BeR,⟨BeS,BeT⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨BeU,BeV⟩,⟨Biz,Bnv⟩⟩,⟨⟨Bnw,Bnx⟩,⟨Bny,⟨Bnz,Bn0⟩⟩⟩⟩,⟨⟨⟨Bn1,Bn2⟩,⟨Bn3,Bn4⟩⟩,⟨⟨Bn5,Bn6⟩,⟨Bn7,⟨Bn8,BtQ⟩⟩⟩⟩⟩,⟨⟨⟨⟨BtR,BtS⟩,⟨BtT,BtU⟩⟩,⟨⟨BtV,BtW⟩,⟨BtX,⟨B7L,B7M⟩⟩⟩⟩,⟨⟨⟨B7N,B7O⟩,⟨B7P,⟨B7Q,CFQ⟩⟩⟩,⟨⟨CFR,CFS⟩,⟨CFT,⟨CPT,CaI⟩⟩⟩⟩⟩⟩⟩⟩
end Nq78F
namespace Nq78C
set_option maxHeartbeats 62000000
set_option maxRecDepth 9000
private def Xo:Lean.RArray ugQ.Lh:=(AE 96 (AE 48 (AE 24 (AE 12 (AE 6 (AE 3 (AE 1 Ex (AE 2 (AF (AC AB Ad)) (AF FP))) (AE 4 FY (AE 5 (AF F1) (AF (AC AB AR))))) (AE 9 (AE 7 Gv (AE 8 (AF (AC AB (AA AS AJ))) (AF (AC AB (AA Bz AJ))))) (AE 10 (AF (AC AB Ae)) (AE 11 (AF (AC AB AK)) (AF (AC AB AX)))))) (AE 18 (AE 15 (AE 13 F2 (AE 14 (AF Gw) F4)) (AE 16 (AF (AC AB Ay)) (AE 17 F5 (AF (AC AB AJ))))) (AE 21 (AE 19 (AF (AC AB Cx)) (AE 20 F6 (AF (AC AB BI)))) (AE 22 (AF (AC AB Eo)) (AE 23 (AF F8) (AF (AC AB Fe))))))) (AE 36 (AE 30 (AE 27 (AE 25 Fg (AE 26 (AF (AC AB (AA (AA (AA (AA (AA Cz CD) BM) Az) (AD 3 AJ)) (AD (-4) BI)))) (AF (AC AB AP)))) (AE 28 (AF (AC AB EJ)) (AE 29 (AF (AG (AC AB (AA Dh A1)) (AC AB AM))) (AF Fa)))) (AE 33 (AE 31 (AF (AG (AC AB (AA Df BM)) (AC AB (AA (AA (AA C1 AI) BM) A1)))) (AE 32 (AF (AG (AC AB (AA (AA A8 (AD (-4) AX)) AP)) (AC AB (AA (AA BN BL) AP)))) (AF (AG (AC AB (AA (AA (AA BG AI) BM) Aw)) (AC AB (AA (AA AN Aa) D3)))))) (AE 34 (AF (AG (AC AB (AA (AA (AA (AA (AA Bq A8) BG) A6) A7) AL)) (AC AB (AA (AA (AA C6 BG) Aw) AL)))) (AE 35 Fc (AF (AC AB (AA AM B1))))))) (AE 42 (AE 39 (AE 37 (AF (AC AB (AA (AA AT B5) AY))) (AE 38 (AF (AC AB (AA (AA EK AL) (AD (-2) Bc)))) (AF (AC AB (AA (AA (AA Ep A1) (AD 2 Bc)) AY))))) (AE 40 (AF (AC AB (AA Df EY))) (AE 41 (AF (AC AB (AA (AA (AA A8 Ae) (AD 2 BS)) AY))) (AF (AC AB (AA (AA (AA (AA ET B6) AT) (AD 2 At)) AY)))))) (AE 45 (AE 43 (AF (AC AB (AA (AA (AA (AA (AA (AA Bf AK) BL) An) AM) AL) (AD (-2) CT)))) (AE 44 (AF (AC AB (AA (AA (AA (AA (AA (AA (AA B8 A8) Ae) Al) AT) A1) (AD 2 CT)) AY))) (AF (AC AB (AA (AA (AA (AA ES BM) AM) Bd) (AD (-2) At)))))) (AE 46 (AF (AG (AC AB (AA (AA (AA (AA EK AM) AL) Bd) B1)) (AC AB (AA (AA (AA (AA (AA Bq BO) A6) AL) Bd) EY)))) (AE 47 (AF (AC AB Fn)) Fo)))))) (AE 72 (AE 60 (AE 54 (AE 51 (AE 49 (AF (AC AB (AA Eo D8))) (AE 50 (AF (AC AB (AA B8 D8))) (AF (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AD 28 A0) (AD 14 Ad)) Ao) Cc) (AD 26 AI)) (AD 6 AP)) (AD 14 AM)) D9) (AD (-6) Ay)) (AD 24 AJ)) (AD (-26) BI)) (AD 2 Bd)))))) (AE 52 (AF (AC AB (AA (AA (AA (AA (AA (AA A0 DB) DX) B0) CK) BI) D7))) (AE 53 (AF (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA EZ B2) BF) Da) (AD 32 AQ)) Dm) (AD (-4) AM)) Ax) (AD (-8) AJ)) (AD (-2) Bd)) AH))) (AF (AG (AC AB (AA AL At)) (AC AB (AA (AA A1 BH) AH))))))) (AE 57 (AE 55 (AF (AG (AC AB Fy) (AC AB (AA (AA F3 AT) AH)))) (AE 56 (AF (AG (AC AB (AA (AA C4 BH) AH)) (AC AB (AA C5 At)))) (AF Ew))) (AE 58 (AF (AG (AC AB (AA A9 AH)) (AC AB Ap))) (AE 59 (AF Fm) (AF (AG (AC AB (AA C4 BM)) (AC AB (AA (AA C5 B6) AH)))))))) (AE 66 (AE 63 (AE 61 (AF (AG (AC AB (AA (AA (AA (AA (AA AS (AD (-2) AX)) AP) AJ) Bj) AH)) (AC AB (AA (AA (AA (AA Am (AD 2 AX)) A7) AU) BS)))) (AE 62 (AF (AG (AC AB (AA B7 BS)) (AC AB (AA (AA BT Bj) AH)))) (AF Fs))) (AE 64 (AF (AG (AC AB (AA BJ AO)) (AC AB (AA (AA BF AV) AH)))) (AE 65 (AF (AG (AC AB GF) (AC AB (AA GG AH)))) (AF (AG (AC AB (AA AS AH)) (AC AB Am)))))) (AE 69 (AE 67 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA CF Am) Ao) A8) Ba) AJ) CJ) AO) At) AY)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA CE AS) AZ) AK) Bb) AU) C3) AV) BH) Ac)))) (AE 68 (AF Eu) (AF Fx))) (AE 70 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA A0 A8) AI) BT) AT) AO) At)) (AC AB (AA (AA (AA (AA (AA (AA (AA BZ AK) A6) B7) AM) AV) BH) AH)))) (AE 71 (AF (AG (AC AB (AA (AA D2 (AD (-32) AQ)) AH)) (AC AB (AA DW (AD 32 AQ))))) (AF (AG (AC AB (AA AR AH)) (AC AB BY)))))))) (AE 84 (AE 78 (AE 75 (AE 73 (AF (AG (AC AB (AA (AA C4 AW) AH)) (AC AB (AA C5 AN)))) (AE 74 (AF (AG (AC AB (AA (AA EU BH) AH)) (AC AB (AA EV At)))) (AF GD))) (AE 76 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA Dp Am) AK) B3) B6) Au) BB) A1) Dq) D6) AH)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA Cz AS) A8) Bg) BM) As) Az) AL) Dr) Bd)))) (AE 77 (AF (AG (AC AB (AA (AA A8 BT) Bj)) (AC AB (AA (AA (AA AK B7) BS) AH)))) (AF (AG (AC AB (AA (AA AK AP) AH)) (AC AB (AA A8 A7))))))) (AE 81 (AE 79 (AF (AG (AC AB (AA (AA C9 AJ) AH)) (AC AB (AA Ca AU)))) (AE 80 (AF (AG (AC AB (AA Dh A1)) (AC AB (AA Er AH)))) (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA B8 B9) A8) AI) BT) AP) CK) Bj) At)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA Bf B2) AK) A6) B7) A7) Cb) BS) BH) AH)))))) (AE 82 (AF Fj) (AE 83 (AF Fu) (AF (AG (AC AB (AA (AA Dh A1) AH)) (AC AB Er))))))) (AE 90 (AE 87 (AE 85 (AF Fi) (AE 86 (AF (AG (AC AB (AA Al At)) (AC AB (AA (AA An BH) AH)))) (AF (AG (AC AB (AA C1 Al)) (AC AB (AA (AA C6 An) AH)))))) (AE 88 (AF (AG (AC AB (AA (AA (AA (AA (AA EG An) AT) AL) AO) CS)) (AC AB (AA (AA (AA (AA (AA (AA EH Al) AM) A1) AV) Bc) AH)))) (AE 89 (AF (AG (AC AB (AA EV AH)) (AC AB EU))) (AF (AG (AC AB (AA (AA (AA EW AR) AJ) AH)) (AC AB (AA (AA EX BY) AU))))))) (AE 93 (AE 91 (AF (AG (AC AB (AA (AA A4 AV) AH)) (AC AB (AA Aq AO)))) (AE 92 (AF Fv) (AF (AG (AC AB FA) (AC AB (AA FC AH)))))) (AE 94 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA Dp B2) Ao) A8) B3) A7) AT) Av) BA) AU) Bo) AO)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA Cz B9) AZ) AK) Bg) AP) AM) Ax) BK) AJ) BI) AV) AH)))) (AE 95 (AF (AG (AC AB (AA (AA Bq BF) AH)) (AC AB (AA Bz BJ)))) (AF (AG (AC AB (AA BF AL)) (AC AB (AA (AA BJ A1) AH))))))))))) (AE 144 (AE 120 (AE 108 (AE 102 (AE 99 (AE 97 (AF (AG (AC AB (AA (AA C9 A8) AH)) (AC AB (AA Ca AK)))) (AE 98 (AF Fz) (AF (AG (AC AB EU) (AC AB (AA EV AH)))))) (AE 100 (AF (AG (AC AB (AA (AA Br AU) D8)) (AC AB (AA (AA (AA Bs AJ) D7) AH)))) (AE 101 (AF (AG (AC AB (AA (AA (AA (AA Br A9) AU) D8) AH)) (AC AB (AA (AA (AA Bs Ap) AJ) D7)))) (AF (AG (AC AB (AA (AA C4 Al) B6)) (AC AB (AA (AA (AA C5 An) BM) AH))))))) (AE 105 (AE 103 (AF GA) (AE 104 (AF (AG (AC AB (AA Bd (AD (-2) At))) (AC AB (AA (AA D6 (AD 2 At)) AH)))) (AF (AG (AC AB (AA (AA Ad AO) CS)) (AC AB (AA (AA (AA Bt AV) Bc) AH)))))) (AE 106 (AF (AG (AC AB (AA (AA C1 BK) Aq)) (AC AB (AA (AA (AA C6 BA) A4) AH)))) (AE 107 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA E4 B9) A8) AI) AP) AT) (AD 3 AJ)) EF) B5) At) AY)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA E5 B2) AK) A6) A7) AM) (AD (-3) AJ)) Cx) B1) BH) Ac)))) (AF (AG (AC AB (AA AI AO)) (AC AB (AA (AA A6 AV) AH)))))))) (AE 114 (AE 111 (AE 109 (AF (AG (AC AB (AA AI AP)) (AC AB (AA (AA A6 A7) AH)))) (AE 110 (AF (AG (AC AB C9) (AC AB (AA Ca AH)))) (AF (AG (AC AB (AA AI Bc)) (AC AB (AA (AA A6 CS) AH)))))) (AE 112 (AF Fw) (AE 113 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA AZ AT) AL) BA) Aq) AJ) Bo) AO)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA Ao AM) A1) BK) A4) AU) BI) AV) AH)))) (AF (AG (AC AB (AA (AA BG Ba) AH)) (AC AB (AA BN Bb))))))) (AE 117 (AE 115 (AF (AG (AC AB (AA (AA (AA ES BM) Ay) AH)) (AC AB (AA (AA ET B6) B0)))) (AE 116 (AF (AG (AC AB (AA A6 Bd)) (AC AB (AA (AA AI D6) AH)))) (AF (AG (AC AB GM) (AC AB (AA GN AH)))))) (AE 118 (AF (AG (AC AB (AA (AA Ci B6) AH)) (AC AB (AA Cj BM)))) (AE 119 (AF (AG (AC AB (AA (AA (AA A8 BT) Bj) AH)) (AC AB (AA (AA AK B7) BS)))) (AF (AG (AC AB (AA (AA (AA (AA (AA (AA D0 AZ) AK) B7) AO) BH) AH)) (AC AB (AA (AA (AA (AA (AA DZ Ao) A8) BT) AV) At))))))))) (AE 132 (AE 126 (AE 123 (AE 121 (AF (AG (AC AB (AA (AA Bl BA) AH)) (AC AB (AA By BK)))) (AE 122 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA E6 Am) Ao) A8) A6) BT) AT) AL) AO) CS) At) AY)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA E7 AS) AZ) AK) AI) B7) AM) A1) AV) Bc) BH) Ac)))) (AF (AG (AC AB (AA EU AH)) (AC AB EV))))) (AE 124 (AF (AG (AC AB (AA GO AO)) (AC AB (AA (AA GP AV) AH)))) (AE 125 (AF (AG (AC AB (AA (AA GO AO) CS)) (AC AB (AA (AA (AA GP AV) Bc) AH)))) (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA CF AS) Ao) A8) AI) As) CK) BI) Bc)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA CE Am) AZ) AK) A6) Au) Cb) Bo) CS) AH))))))) (AE 129 (AE 127 (AF (AG (AC AB (AA (AA (AA (AA DV A8) BL) AI) AM)) (AC AB (AA (AA (AA (AA (AA D1 AK) Ae) A6) AT) AH)))) (AE 128 (AF (AG (AC AB EW) (AC AB (AA EX AH)))) (AF (AG (AC AB (AA (AA (AA (AA (AA (AA Br A8) AP) AL) AJ) Bo) AO)) (AC AB (AA (AA (AA (AA (AA (AA (AA Bs AK) A7) A1) AU) BI) AV) AH)))))) (AE 130 (AF (AG (AC AB (AA EW AJ)) (AC AB (AA (AA EX AU) AH)))) (AE 131 (AF (AG (AC AB GQ) GR)) (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA Br AS) A8) A6) As) AT) AL) AJ) BI) AO)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA Bs Am) AK) AI) Au) AM) A1) AU) Bo) AV) AH)))))))) (AE 138 (AE 135 (AE 133 (AF (AG GR (AC AB GQ))) (AE 134 (AF (AG (AC AB (AA (AA (AA (AA Am B4) A6) BT) AH)) (AC AB (AA (AA (AA AS Bh) AI) B7)))) (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA C2 B9) Ci) BG) Ae) BB) AL) Ay) Bd) BS) At) CT) AY)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA C8 B2) Cj) BN) BL) Az) A1) B0) D6) Bj) BH) Db) Ac)))))) (AE 136 (AF (AG (AC AB (AA (AA AS AT) B5)) (AC AB (AA (AA (AA Am AM) B1) AH)))) (AE 137 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA EG An) AM) AL) CS) BS) Db)) (AC AB (AA (AA (AA (AA (AA (AA (AA EH Al) AT) A1) Bc) Bj) CT) AH)))) (AF (AG (AC AB (AA (AA (AA (AA GS As) CK) BI) Bc)) (AC AB (AA (AA (AA (AA (AA GT Au) Cb) Bo) CS) AH))))))) (AE 141 (AE 139 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA E8 FE) B9) Cc) (AD 8 AN)) BP) E9) As) Az) CW) (AD 2 Ay)) Dr) C3) (AD 2 Bd)) B1) (AD (-7) Bc)) (AD 2 BS)) (AD 2 At)) AY)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA Dt FF) B2) DE) E0) BO) (AD 9 AI)) Au) BB) CU) (AD (-2) Ay)) Dq) CJ) (AD (-2) Bd)) B5) (AD 7 Bc)) EY) (AD (-2) At)) Ac)))) (AE 140 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA Cd BJ) BG) Bb) As) Az) Be) Ay) Dr) C3) (AD (-3) Bc)) Bj) At) Db)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA DC BF) BN) Ba) Au) BB) Bu) B0) Dq) CJ) (AD 3 Bc)) BS) BH) CT) AH)))) (AF (AG (AC AB (AA (AA (AA Ad CS) Bj) CT)) (AC AB (AA (AA (AA (AA Bt Bc) BS) Db) AH)))))) (AE 142 (AF GB) (AE 143 (AF Ft) (AF (AG (AC AB (AA (AA BJ B6) A7)) (AC AB (AA (AA (AA BF BM) AP) AH)))))))))) (AE 168 (AE 156 (AE 150 (AE 147 (AE 145 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA E6 DB) AZ) B4) Ae) An) B7) DX) AT) AO) BH) CT) AH)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA E7 DY) Ao) Bh) BL) Al) BT) E1) AM) AV) At) Db)))) (AE 146 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA Ev DB) Bi) A8) BG) Al) BM) (AD 4 AP)) AM) AL) Dr) EF) CJ) AO) BH) AY)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA D5 Bt) DY) Bk) AK) BN) An) B6) Dm) AT) A1) Dq) Cx) C3) AV) At) Ac)))) (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA Do Ao) BJ) BG) A6) As) Av) Ce) AJ) CJ) AO)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA Dn AZ) BF) BN) AI) Au) Ax) Cf) AU) C3) AV) AH)))))) (AE 148 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA Ad Ao) BJ) BG) A6) As) AT) AL) Ay) AH)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA Bt AZ) BF) BN) AI) Au) AM) A1) B0)))) (AE 149 (AF Fl) (AF (AG (AC AB (AA FA AJ)) (AC AB (AA (AA FC AU) AH))))))) (AE 153 (AE 151 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA Dp AZ) AK) B3) A7) AT) AL) AU) Bo) AO) AH)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA Cz Ao) A8) Bg) AP) AM) A1) AJ) BI) AV)))) (AE 152 (AF (AG (AC AB (AA (AA FA AJ) AH)) (AC AB (AA FC AU)))) (AF (AG (AC AB (AA (AA C6 (AD 2 BA)) AH)) (AC AB (AA C1 (AD (-2) BA))))))) (AE 154 (AF (AG (AC AB Bd) (AC AB (AA D6 AH)))) (AE 155 (AF (AG (AC AB (AA BH AH)) (AC AB At))) (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA E4 B9) AR) A8) Al) AP) CK) Bo) B5) AY)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA E5 B2) BY) AK) An) A7) Cb) BI) B1) Ac)))))))) (AE 162 (AE 159 (AE 157 (AF (AG (AC AB (AA (AA Bz AR) D8)) (AC AB (AA (AA (AA Bq BY) D7) AH)))) (AE 158 (AF (AG (AC AB (AA (AA (AA GS As) AJ) AO)) (AC AB (AA (AA (AA (AA GT Au) AU) AV) AH)))) (AF Fp))) (AE 160 (AF (AG (AC AB (AA (AA (AA (AA (AA Ad AZ) BB) B5) At) AY)) (AC AB (AA (AA (AA (AA (AA Bt Ao) Az) B1) BH) Ac)))) (AE 161 (AF (AG (AC AB (AA (AA AZ AT) At)) (AC AB (AA (AA (AA Ao AM) BH) AH)))) (AF (AG (AC AB Bz) (AC AB (AA Bq AH))))))) (AE 165 (AE 163 (AF (AG (AC AB (AA (AA (AA (AA (AA Ez A8) AI) A4) AJ) AH)) (AC AB (AA (AA (AA (AA FB AK) A6) Aq) AU)))) (AE 164 (AF (AG (AC AB (AA (AA (AA EM AT) BI) AO)) (AC AB (AA (AA (AA (AA EL AM) Bo) AV) AH)))) (AF (AG (AC AB (AA (AA (AA C4 Al) B6) AH)) (AC AB (AA (AA C5 An) BM)))))) (AE 166 (AF (AG (AC AB (AA Ae BS)) (AC AB (AA (AA BL Bj) AH)))) (AE 167 (AF (AG (AC AB (AA A8 BT)) (AC AB (AA (AA AK B7) AH)))) (AF (AG (AC AB EL) (AC AB (AA EM AH))))))))) (AE 180 (AE 174 (AE 171 (AE 169 (AF (AG (AC AB (AA (AA (AA C9 AK) AI) AH)) (AC AB (AA (AA Ca A8) A6)))) (AE 170 (AF (AG (AC AB (AA (AA BG AI) BM)) (AC AB (AA (AA (AA BN A6) B6) AH)))) (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA B8 Bh) Ba) BM) AM) Ay) CK) CJ) AH)) (AC AB (AA (AA (AA (AA (AA (AA (AA Bf B4) Bb) B6) AT) B0) Cb) C3)))))) (AE 172 (AF GC) (AE 173 (AF (AG (AC AB (AA (AA (AA Ez A8) B6) AH)) (AC AB (AA (AA FB AK) BM)))) (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA A0 AS) A8) B4) Ae) BT) AP) AJ) BS)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA BZ Am) AK) Bh) BL) B7) A7) AU) Bj) AH))))))) (AE 177 (AE 175 (AF (AG (AC AB (AA (AA (AA (AA AK B4) B7) AP) AH)) (AC AB (AA (AA (AA A8 Bh) BT) A7)))) (AE 176 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA CF BJ) Al) B7) AM) AL) (AD 3 AJ)) CJ) Bd) CT) AY)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA CE BF) An) BT) AT) A1) (AD (-3) AJ)) C3) D6) Db) Ac)))) (AF (AG (AC AB (AA (AA Ba B6) AH)) (AC AB (AA Bb BM)))))) (AE 178 (AF (AG (AC AB (AA AV At)) (AC AB (AA (AA AO BH) AH)))) (AE 179 (AF Fk) (AF (AG (AC AB (AA By BM)) (AC AB (AA (AA Bl B6) AH)))))))) (AE 186 (AE 183 (AE 181 (AF (AG (AC AB (AA (AA BN B6) AH)) (AC AB (AA BG BM)))) (AE 182 (AF (AG (AC AB (AA GM AH)) (AC AB GN))) (AF (AG (AC AB (AA (AA (AA GH AP) BS) At)) (AC AB (AA (AA (AA (AA (AA (AA Df AI) BT) A7) Bj) BH) AH)))))) (AE 184 (AF (AG (AC AB (AA (AA (AA GH AJ) BS) At)) (AC AB (AA (AA (AA (AA (AA (AA Df AI) BT) AU) Bj) BH) AH)))) (AE 185 (AF (AG (AC AB (AA (AA C9 A9) AH)) (AC AB (AA Ca Ap)))) (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA Bf B2) Ao) BO) Bb) Av) (AD 2 Bd)) EY) BH)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA B8 B9) AZ) BP) Ba) Ax) (AD (-2) Bd)) (AD 2 BS)) At) AH))))))) (AE 189 (AE 187 (AF Ey) (AE 188 (AF (AG (AC AB (AA (AA B4 BT) AH)) (AC AB (AA Bh B7)))) (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA A8 BG) BL) B7) AL) Ay) AJ) Bj) At) AH)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA AK BN) Ae) BT) A1) B0) AU) BS) BH)))))) (AE 190 (AF (AG (AC AB (AA Ci BG)) (AC AB (AA (AA Cj BN) AH)))) (AE 191 (AF (AG (AC AB (AA Br D8)) (AC AB (AA (AA Bs D7) AH)))) (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA Bq A8) BG) BL) B7) Aw) AL) Bj) At) AH)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA Bz AK) BN) Ae) BT) Ah) A1) BS) BH))))))))))))
private abbrev KA:=ugQ.Proof.step
private abbrev BE:=ugQ.Proof.c
private abbrev KM:=KA 75
private abbrev Kz:=KA 28
private abbrev Lm:=KA 30
private abbrev ML:=KA 58
private abbrev Mw:=KA 29
private abbrev NK:=KA 32
private abbrev Nv:=KA 56
private abbrev llm:=BE 132997
private abbrev llp:=BE 132998
private def Zu:=BE 938899 0x19c04160f520fc033dcf04c6ddcb888181c05fb391c9e1a0
private def ddb:=BE 934803 0x1a5e70a6021e5e829e6e262651e6c8c04441fc04f11
private def ddc:=BE 398476 0xa46a248e1823f5860fb
private def ddd:=KA 62 (BE 533647 0x18e0830ca12604d89f1f14019060) ddc
private def dde:=BE 799887 0x1032c35031325270b09712e97e1fcd0170
private def ddf:=BE 132738 0x2b34
private def V6:=BE 132740 0xa6c4203
private def ddh:=KA 78 (BE 398730 0x2c87851e0c370c4f549) V6
private def ddi:=BE 398476 0x231a89627281cbd64867
private def ddj:=BE 1205138 0x300fc073ac708829f9be9fa1ee2111c88393bc2cfdf3080e08803f
private def ddk:=BE 935055 0x402c073c868691a92484e061115917e27c4c267
private def ddl:=BE 132739 0x19439c
private def ddm:=BE 132230 0x10afe019c83
private def ddn:=BE 795794 0x2fd170c38d7f172410c0b8533ae98148a91ee05c49aa1
private def ddo:=llm 0xc4230f0401
private def ddp:=BE 132229 0x86af22881
private def ddq:=BE 398732 0x155420fc04b0c1000083318ea1
private def ddr:=BE 1205141 0x38c17fcc047c206bac04f4e4072f51f12fc17e4bf097a0d1703c35f67b17e976
private def dds:=BE 132995 0x803167
private def ddt:=BE 529298 0x2069ce04b9040080a8ba11810b3ecd1803f
private def ddu:=BE 398734 0x2ebe64a120c891094162f2aa8081
private def ddv:=BE 132996 0xfc1d0009
private def ddw:=KA 165 (BE 398473 0x3870f1ad8e193e3ca8) ddv
private def ddx:=BE 398476 0x1c87aa18a072b95152867
private def ddy:=KA 165 (BE 660880 0x1e0f7f747a0a61df057096001000ee50b04103) ddv
private theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c Xo):False:=
 ugQ.WO c Xo (KA 45 (KA 33 (KA 24 (KA 31 (Lm (KA 53 (KA 54 (KA 55 (BE 1069970 0x27880441ecd089711a87f0d4e239c047ff9681460c50110) Zu) (Nv (BE 1340307 0x511060cc29a9c129e88d809e57c472903152739ac470ebf98e2dd578420) (BE 1340563 0xe427408c13424cbcc58525dc398c180a8028e5f9470f700208205df1e69))) (Mw (ML (Nv (KA 59 ddb (KA 60 (KA 61 (BE 664720 0xf03c3326d1ab0222c2b32c40807e5060) (BE 132483 0x3425e)) (BE 132487 0x214870d1047))) ddd) (BE 533647 0x7d3f6fac1f3c0850fd40208383126)) (ML (Nv (KA 59 ddb dde) ddd) (BE 1074066 0x2548c16111233452343c2303c6d16d3c71d3fc63045043)))) (KA 53 (KA 54 (KA 55 (BE 799887 0xc001408f45125d6113952df2002540a0) Zu) (Nv (ML (BE 529552 0x2a403c449d400025a8207d82020) (KA 63 (KA 64 (BE 1074069 0x7616780a461a812249220b308806f59b839a1bcd9d49b05095096bd8cab1) (KA 65 (BE 533647 0x1b1368c99306047f2440407e5060) (BE 131459 0x101fc))) (KA 66 (BE 1336211 0x36d4ad988a16870a3846026c06732f63472e570126473cbef35040698) (BE 132487 0x27404294081)))) (BE 1205395 0xe04206207820979140931d0b0480446c7911a258080900c7e5c0720))) (Mw (ML (KA 62 (BE 668813 0x236546a8a4a3a1a023be2f960e0) ddc) (BE 529547 0xf47d9ea099c11bd4002c)) (ML (KA 59 (BE 533644 0x409432849990627ac181fb) dde) (KA 67 (BE 1205393 0xea0f23a0842193b19c4ec998120401ec3f92cf45c6cfd760) (KA 68 (KA 69 (BE 1340563 0x9404126c8940dca3c1bd17099c0b805051c14c907c578878d9fcdc01070) (BE 132741 0x400064224)) (BE 1205393 0x75266a3a0542311d19c4749682404c35490da5235bc8e03a7))))))) (KA 70 (Kz (KA 72 (KA 62 (BE 533648 0xc29f4a7c59ee35278c470a4cf5058a6) (BE 1049750 0x1713b77b94350f1872877d71d128f1e500f0a116d1ff12f20f08e18e2d126d4071)) (BE 1074068 0x37188047c4242e659803f746b23411e973e9cd40b12cab00c23528150)) (NK (KM (BE 803729 0xa018e0465050d208121c42022092c057e0502511) ddf) (KA 73 (BE 664721 0x9814f4f8917c1f82e4a904c46afe2b816904020) (Nv (BE 398475 0x231e29e18dc64fa867) (KM (BE 938899 0x8676021d0a05f94401fec766a6261304f2b1d385098ccb64b6) ddf))))) (NK (KA 77 (KA 76 (Lm (ML ddh (BE 398479 0x383811f9478a09a182493ea0827)) (ML ddh (BE 398479 0x383811f9478a099c5c2493ea0827))) (KA 79 (KA 80 (KM (BE 795796 0x60c5813818f442c8f91b64605c1183b883fc83bb016082241) ddf) (BE 132746 0x20250214083a302047)) (Kz (BE 1666 0xc9c) (KM (BE 533394 0x4f4005be596d82182d24903f015d601111) ddf)))) (KA 55 (Kz (Lm (BE 1069970 0x23815fb29091366d4d8dc6e170d8cc4e76069825533890047) (BE 1069970 0x41815f929095326c4c89432050f81649058f66e8e3d5f804f)) (Lm (BE 787344 0x1d02be142e2da10ba8948ea0a411ad1601fa282453) (BE 668562 0x7c0af7d31094fa51a14282e132999ee6b803f5ec3))) (BE 529554 0x1015fb915415d431d4a677129009148c13c050))) (KA 77 (ML (KA 81 (BE 398478 0x405be51e29e18dc64f5042963) (BE 803986 0x1202de6563e8b4fa0f02335e3201038043be3c28c24226)) (KA 82 (Kz (BE 529552 0x16c023e3c53ac3e1323a8855f8cc20806) (BE 799890 0x22e008fa3d153d05f0464c4c4027c816f8a3060a006)) (BE 398481 0x48e04bdd478a786582187d410a1826))) (KA 63 (BE 935060 0x2fd580c2632fc5f0b1d82c16053357290980a44a417c23c2ce21) (BE 533647 0x13dd4194637824b92caeb0603c50a7)))))) (KA 31 (Lm (KA 83 (Mw (KA 84 (BE 529551 0x203fe35121c258227944003f1867) (ML (BE 668817 0x1018f6566e8e4e0e021e24c1b2dd70107f1e068) (BE 1336212 0x1a781e6063c03b18aa61836011db55c113bc2b0450b221e08088d702d811))) (BE 1666 0xd5d)) (KA 85 (BE 1471382 0x16f21c07bde1146242585b007f2d08dc6155014491cc9d010d32c14146f9c238546d41ab8) (KA 86 (Nv ddi (Kz ddj ddk)) (KA 88 (BE 660622 0xe901ef9a08a4a0f11c208a7500d) (BE 131971 0x482973))))) (KA 83 (Mw (ML (KM (KA 90 (BE 529551 0x1fa021e65074380018272bc7d82020) (BE 529552 0xfd010f32d3800180733ac10fd82020)) ddf) (KA 92 (KM (KA 93 (BE 935312 0x381284ba60284a49b8245500bc4de2231300c0efaa40) (BE 398731 0x4020406088a024900b00)) ddf) (BE 132742 0x30a11224101))) (BE 1666 0xd5d)) (KA 63 (BE 791700 0x8813f3741c218c680450f280789304650d202201278820) (KA 94 (ML (KA 95 (KA 78 (BE 803987 0x16641013f52b1a008242412c7e1d0080c5fd4457e581a0) V6) (BE 533642 0x605581dfe1c173c28004c)) (BE 799635 0x6015c80c7ea9981228d0bda000937a0afa8155050)) (Kz (Nv (KA 96 (BE 1074322 0x108107c2a40a08214644f40004614049b88a020208fdecd09003e0) (BE 132739 0x1052b8)) (BE 1070225 0xe01efe99c378404ea0b2873000442f12564a0947cf9703a0)) (ML (BE 668819 0x50013f244546800204a4a3a1a00022dd40af940a0) (KA 74 (BE 799891 0x5641da8445468002092e14b806c9bae15f3a540a0) ddl))))))) (NK (KA 97 (KA 57 (Lm (ML (KA 98 (Kz (BE 398483 0x1027f551e29dc5c2181c808017512c010a3) (BE 533651 0x409ff2a7c59f0e0c281e5016006eb11e084143)) (BE 930709 0x8c13f13a3642003146300d029140d4025725238e1dbdccdd66)) (KA 84 (KA 99 (BE 1069974 0x2a2300ce7303ff61500a99d19f10c15c10c26c5554150e0ded2dd2918eb8463) (BE 132743 0x1a0400360c701)) (BE 935059 0x2bc57033f66aa112b89cd61b05988c08e20103b02d8394c0e0))) (ML ddh (KA 81 (BE 394640 0x6ff64506282221202262a96023208483) (KA 100 (BE 1069975 0x890403f98c0b75ad02200527a27eb81ac5c13622a80438c0c7dc45089b247186) (BE 132743 0x1a4007006c901))))) (Lm (KA 101 (BE 803736 0x29d813f5b1c1c9cfcbd9c3c1c178d5904e043836d9496269126131) (BE 926615 0x661609f93c1f1863997a2fc6e03c1b847d8223e3de811a382b03f51)) (KA 102 (BE 529304 0x2e2c13fac84a6747d05883c55a21088cd23c5cc821) (BE 529303 0x2c167a42533a3e82c41e2a0788fd151c15bd4821)))) (KA 103 (Lm (Kz (KA 85 (BE 394383 0x23ec1078715060014040c37a0d8830) (KM (BE 795796 0xbd26c0c7a4803488a412e080b81b0c303221cf48c45826) ddf)) (KA 85 (BE 668566 0x2e047ce083d0a3401f96a0b8a118e35b20c89428a661988530d8) (KM (BE 795794 0x2f49b031e94991762e080b81b0c303221cf48c45826) ddf))) (Kz (KM (BE 668816 0x1c063c168a9a82828170212066cc81d708027) ddf) (KA 74 (BE 1074068 0xea880b7ec057a820a3a63b16128161884a7d8b21994dd064ca6232803f) ddl))) (BE 1069972 0x455a059e42123919d10f4c321302dbc824620475174435142d807e31))) (KA 105 (Lm (KA 63 (BE 939155 0x29829fbfab80e138d7fae21821c2e0a73af438280a0bbc2e199461) (Kz (KA 82 (BE 533396 0x8077ac824a24b1f1358e2864f4125f33091803f) (KA 106 (KM (BE 1205143 0x20800b70588b031c5484172591f35fc5e7a8a80f818509904a303897f3782a00fc30) ddf) (BE 132237 0x840f24820082f9842b1))) (KA 107 (BE 1074324 0x2cc6e029f154a00d09a3a594f0a4510d260315f09a06854f1a40d19e05e0) (KA 74 (BE 529808 0x3857ebd631dd096081022102f294908103) ddl)))) (KA 107 (BE 668565 0x4e581a780c59a6033fe3a9044527d61610bf3c1a01c098) (Mw (KA 108 (Kz (KA 109 (BE 934804 0x50903b06de589c047457e0624040667c2409c08e7d92f13216) ddm) (KA 109 (BE 934803 0x50903b06de589c047457e06440667c2409c08e7d92f13216) ddm)) (BE 799635 0x26a81a78c4c04726f8133e0b8e05430033ec2e248123)) (KA 110 (Kz (llm 0x82c500071c) (BE 799638 0x8ead836f001f9344da30b5f021c5083e08990cc01cf4cae248123)) (KA 111 (BE 938901 0x500c8606dd0d1608cc8211e2667048c812c1065ec8a3ccc52046) (KA 112 (BE 664718 0x204190034f4d990c83c7000053aae) (BE 132232 0x58113cd402b13))))))) (KA 84 (BE 533651 0x1607fd3e2cf83e0f4c281021f92c8001f8bc7026) (BE 668818 0x4c0a7f01ff67e2e7e0fc1f3e260bc187f5c0c1fc5f266)))))) (KA 24 (KA 31 (Lm (KA 63 ddn (KA 114 (KM (BE 1205142 0x16026e52818e11881603e4fa588678309c1b8233a2c9c688a219f9304c57c3a0) ddf) (Kz (KM (BE 1074321 0x1a026f8965b002408988f82008607c2e1236900dfe3001b0007) ddf) (KA 74 (BE 664722 0x409fd1a149b6961890a02ccf4410605e381027) ddl)))) (KA 115 (Mw (BE 398219 0x81f700a78c6309fd083c05f) (BE 529035 0x207d80539999ab805c41e02f)) (Nv (KA 117 (KA 119 (BE 795540 0x2320207120108026c8c10a8ce01b2698214ebe22cf8) (BE 132742 0x21ba161d101)) (KA 121 (KM (BE 1069972 0x266818013f29812f5009e2098135709229438b8890653ca0847c77a6388) ddf) (BE 263048 0x1a045e318103fc51))) (KA 63 (BE 525457 0x1833ff63336b83533f030d3f2526161f850b0) (KA 122 (BE 529547 0x1045f1a890eb23ca5fcc070) (BE 803731 0x2bcfc19f76d326b06699cf4b056f27f5c5c2fa7670f0)))))) (KA 122 (KA 116 (Kz (KA 84 (BE 664468 0x1607f9207fe989a0210d38629a85053351807e9dc4d098) (BE 1344660 0x912ad80ffa0f03ff0c03f00780fc7da8ed0cf827c3f62df1589217d7d808491a1ad02370)) (KA 84 (BE 664468 0x581fe481ffa63865a638629a85053351807e9dc4d098) (BE 787347 0x5e9607fce07f9c4048a6d37970b98d3e919a80af1816245f168))) (KA 91 (ML (Lm (Kz (BE 803733 0x140ffb2b8814888595a08f878f878ba90db015df891220141) (KA 78 (BE 668563 0x815f4033d252a55a851a0c491203380ae980000221) V6)) (KA 78 (KM (KA 124 (KA 125 (BE 934805 0x10102df25e02fc888185c1c9d186424640d2cd8225cb4803f21) (BE 132238 0x1085e60a8600a94110a00)) (BE 131725 0x420e015804e08202b94a0)) ddf) V6)) (Mw (KA 126 (Lm (KA 127 (BE 656275 0x9056503dc609b922525272424a4268dce848564142403f) ddo) (KM (KA 127 (KA 128 (BE 533648 0x40019fe037f040428d020c04893e41e087) (BE 262796 0xc027e80ad5155027a0171c8)) ddo) ddf)) (Lm (BE 398225 0x11701077a494ad08c084f015e007a1) (KM (KA 128 (BE 668562 0xc0d3f01bf44852ad428d068c80fe8003fa240201) (BE 263309 0xc22f94d228228a04fd0101c10)) ddf))) (Lm (KA 129 (BE 398225 0x204be041fe9252b4230acde844e7c03f) ddp) (KA 130 (KA 131 (KA 127 (BE 664722 0x2044811fa041e9ac4c45916d830e0408f25758577) ddo) (BE 263311 0x1848f191711411458690101c10)) (BE 132739 0x199ba3))))) (KA 113 (NK (KA 132 (Kz (KM (BE 533394 0x2071f01bf8c01088e0821904a7d200ff5451) ddf) (KA 74 (KA 134 (KA 135 (KA 136 (KA 129 (KA 137 (KA 138 (KA 139 (KA 140 (BE 1340310 0x8010020547791123a099fd21b73d83d17763563506a036f487cee696803f35f648bb1) (BE 132486 0x4307c30486a1)) (BE 803989 0x580408c2c0f7cc057cce6270e8744e03018ec4e486547900118420)) (BE 529554 0x41043058f8c369400069788af0080cc20)) (BE 263310 0x6157d16934116929d0101c10)) ddp) (BE 132486 0x42efc10886a1)) (BE 132740 0x84e52a4)) (BE 262795 0xb856d44000ba000735d)) ddl)) (BE 132739 0x1a1b24)) (BE 1340311 0x4652d015f2c09bc710e8bc2794f45e2bc1785a7042de91ce2ac0d8d8fa544a85a7242d1b6)) (Lm (Kz (KA 103 (KA 129 (BE 1074323 0xecd294310e9440cbda27618c689230f60ec3783f0d222c94fa6faa23) ddp) (BE 1209492 0xc80979b5a5026f7211027a2fa2c26e60e61e60ae16a5181b2cb71d9721828c13c1)) (KA 71 (KA 133 (KA 89 (BE 1205396 0x1f52603de507b024fa4853914e453b14e053890e1f85601e18c937d20e5d8970961) (BE 132741 0x516010781)) (BE 132994 0x9074)) (NK (BE 939156 0xe52882053ec012f613a2c8b26e8320182a08842248981c7201d3ddc1) (BE 1480085 0x137165ec1c1351a4cb041e135c2bb85771a6e04dc0f7f07dc21c04d709460eafa3dfc3f7040629ac1)))) (KM (BE 931221 0xd52795e0842e1800c88649012f017849c04a441206bc4c72712080341) ddf))))) (Lm (NK (KA 63 (BE 795796 0x7f43c30e33f587060c67c0783336e488c8991ae03c72a1) (ML (KA 110 (BE 398476 0x2b7067f28f1474b8c9e04be070) (KA 142 (BE 799638 0x1f03fd3833e96084ec4cf1a146872e244811974082361096) (BE 934805 0x1e027c40ff9ad08a91a23d61202161644e5c145469e909117a56))) (KA 111 (KM (BE 668817 0x4a0047f8043d1c160a1a80020280889b3ae000a7) ddf) (BE 533646 0x2ac0bff2650ca3461428aea041e8)))) (KA 63 ddn (Nv (BE 938901 0x166e10a142653428ac161f09814b62f4e7011fe39008554a0b0) (ML (KA 81 (BE 803732 0x1e02ded544164a594143c24149c4454adda1a0f1f563) (BE 668563 0x6051db031d1659804766f866ca87021029711f2c2096)) (KA 143 (BE 533645 0xb029f01d7e40a19465492412112f499) (BE 1069973 0x6c053fc0ffc4727711a93d13f5c2e37398cc12291b7d2090ae043296)))))) (KA 55 (Mw (Kz (KA 57 (Nv (KA 144 (KA 145 (KA 146 (KM (BE 935316 0x8020055502eff2540312c0382006884220021003c2478481818c9) ddf) (BE 263309 0x858f94200a0504d601e054)) (BE 668819 0x1702ded842fe200c2c0204127a15c1725c086767c10b2db4)) ddq) (KA 74 ddr (BE 132740 0xca1801c))) (BE 1069975 0x4f081f83f2c8040e212e814aa9d13183193184393a88341d5015cc649604801)) (Nv (KA 144 (KM (BE 1065879 0x602bc760bb94c097c01fbb2b2228611018c209b0b1906219932a21cbbb67226) ddf) ddq) (KA 74 ddr ddl))) (ML (KA 147 (KM (BE 1205653 0x2ac4805df306078e289101885889102680683180b806824d84911100efea8c2205ac0) ddf) (BE 263562 0xe1085f5a190220007ca1)) (Kz (BE 1209236 0x8a07fd79332582351780d24e8bc698531a61cc4480b40636b80af4c618036) (BE 1209236 0x8a07fd793325823512817262894698531a61cc4480b40636b80af4c618036)))) (Mw (BE 934807 0x12e8a481980825807e23212322e2de4c20dd99b341282a464a889c238) (BE 1065878 0x37a149033127ab690919191379d023b819b311911a919202138238)))))) (KA 31 (Mw (KA 83 (Nv (Lm ddi (KA 149 (KM (KA 150 (BE 930704 0x1c2824fa03bd8122013c9c551303e93ec0833fb9d0) (BE 263562 0x80093f24a84250114b00)) ddf) (BE 132230 0x10f9e612441))) (KA 53 (Lm (BE 935059 0x80d790ac087911a49c0cb00b117970940419f13099480a0) (BE 799888 0x42e047a2292e04b01c47c8a93000df940a0)) (Lm (BE 799636 0x180d744c13532950b8e1d0a82600a7b028df3c0886) (ML (KA 151 (BE 529550 0x83178d4487000300089ec0fea0) (llp 0xdc011f090c01)) (BE 398473 0x1d1eea024c00dd8d))))) (Lm (KA 152 (BE 529550 0x1044f80f78f152709965752803f1867) (KA 55 (Kz (BE 529296 0x3a34e9438842547a2fcc083) (BE 529295 0x1d1a74a1c46547a2fcc083)) (BE 934805 0x783075f5ca40a05e01faaa858b2a6b046a3cc1104061a8aad8148))) (KA 103 (KA 153 (BE 1070480 0x11c22fdaf480300000c8fc1883004964aa9181bfce00540380) (Kz (KA 154 (llm 0xf00a00801c) dds) (KA 154 (llm 0xf00a00001c) dds))) (BE 791955 0x1b323e0e08310e887a47801422604628648044005fa6040)))) (Lm (KA 85 (BE 1471382 0x16f041ef08a31212c2d803f96846e3080745014491cc9d010d32c14146f9c238546d41ab8) (KA 86 (Nv ddi (Kz ddj ddk)) (ML (KA 78 (BE 398475 0x4067c6a2589ca072f5929) V6) (BE 935054 0x801bf32c840a464477a1431274d345080010e3)))) (KA 153 (BE 1340561 0x860c9f2421462810d10c853c1881885d07092a78a012e1d3f9860f80) (KA 103 (Kz (KA 154 (BE 131975 0x221afda6880e7) dds) (KA 154 (llm 0xf00a00009c) dds)) (BE 791699 0x1a0cbc384321d21f23c0022311304650d202200bf9820))))) (KA 114 (Nv (Lm ddi (Kz (KA 104 (KA 155 (Mw (KA 156 (KM (KA 128 ddt (BE 398227 0x37fc23f59100677308c6e41cd234913438)) ddf) (BE 132487 0x10d5f019043285)) (KA 157 (KM (BE 660370 0x41479604bd252140a8591846232e5eed1803f) ddf) (BE 1074071 0x2165f032e9f05ff73103f1fcc40108429cff0fc7f01c4a204d745dbf27d1d0558))) (BE 132239 0x1065f071e8084014302100800)) (llm 0xc200071a81)) (Mw (KM (KA 128 ddt (BE 533396 0xf847eb98e019de70c71bcc1e00480d274c84c858)) ddf) (KM (KA 74 (BE 664471 0x3c2e047a98c0116125b0c703c170f0f8079609f32111) ddl) ddf)))) (KA 84 (Lm (KA 158 (BE 398478 0x824fc07fc48a29a0860a7c9ddde1) (BE 398479 0x824fc07fc48a29a08609e1f29dca6)) (Mw (KM (KA 109 (KA 123 (BE 799891 0x6d6043e4c0dff0a0616200f070f0424100cfae2020121) (BE 668564 0x6e0bf9012ecce3cc80477cf0e3c67643037595938f5a450)) ddm) ddf) (Kz (KM (KA 87 (KA 159 (BE 533648 0x414ff012f51850220d830e0020927eb028) (BE 132999 0xc7ad0201051a83)) (BE 132741 0x710018dc1)) ddf) (KA 160 (BE 398224 0x70cfdd925009f08ca6097d240c1) (llm 0xf60a001983))))) (Lm (ML (Kz (BE 934804 0x1037f0ba24a568af7878f8199502b460e023774d14c10916) (BE 934805 0x40dfda909253746fbc3c7c0fca821a9027023d76517c1391223)) ddu) (ML (KA 161 (KA 162 (BE 398478 0x1001a3c3121a218218268bea9) (llp 0xe721090a0101)) (KA 78 (llp 0x529522808390) V6)) ddu)))) (Lm (NK (KA 55 (Kz (KA 53 (BE 656530 0xd075e7178118a03728b40609068245e258bbdc1a017) (BE 1344659 0x540ebd1c27e06808c927468649d0d880cc0fa0b104e856c0aa10f25c7a53e14e8)) (BE 533393 0x303aef4327a238e182cbea8900fe6014a3)) (BE 263313 0x103afc87650450491003d01402c77)) (KA 85 (BE 799891 0x501cfe041f020442c0cec77c0bd3b2413677c4b82052d0130) (KM (BE 1205396 0x2d247818f108583116e42c2e81d03e0940e8b602809c921c3e121c2800c7) ddf))) (KA 73 (Mw (Kz (BE 525204 0xe0a3a814e38d9432e1cb8d1c210435001fb83805048) (BE 525204 0xe0a3a814e38d9432e1cb8d0a210435001fb83805048)) (KA 111 (KA 148 (KA 84 (BE 533650 0x101df807fd0010207461c18706449d2cf81301) (Kz (KA 163 (BE 803734 0x1f80ef2043c80f7ba40f8057b0b1b06140a1b1902020e2c9ac8884968) (BE 132996 0xce2f2201)) (BE 394388 0x1410fa03bf00ff86304502141008400748d200015870))) (Kz (BE 803988 0x9021f41201d7a84092890d028340c0881826041d3542500c047) (BE 533396 0x3c10fc9025eb029c64e4470c708848bbd92d30513))) (KA 164 (BE 1069971 0x481a72b83af513274023f45e0f1781ac247ad6b995781d083d03b8) (BE 1205141 0x9c0d3c604bfb014f50989d9ba9d8ae0b8ae04ba22da6579cd4091249702d0e3)))) (ML (BE 1074325 0x2b028f2dd71600804e4029f90e20c43882f125c7727cd8700e2c40c1990660) (BE 1070228 0x3c051e4fe23ae42522c1b11c8b0a1410a28503e900541cdda825810a29d7)))))))) (KA 33 (KA 24 (KA 31 ddw (KA 70 (Kz (KA 166 (BE 1479573 0x2d3c2ffdc808f2780cc00203334da26da3631b2918a5c5bad0911f81b84dc2d5e36e00fd4e11b0) (KA 167 (KA 82 (KA 168 (BE 398225 0x418780479a9672e9c3a891d0456026) (BE 132995 0xd54e03)) (BE 1209492 0x7ac1070a7f4d69c047e40448c881c8218a181cad585633b61edc5a8a695c8ad91071)) (BE 803733 0x860c17fb008f7104d4d6d1d24619a7e5c59c50f1f26e9c9410a))) (NK (KA 55 (KA 169 (BE 656526 0xb0e3ef21314ce058593c8287243c410843) (KA 170 (KA 129 (KM (BE 661133 0xa8b525b81244248033411449ca2c00483) ddf) ddp) (BE 132486 0x4010df8661d1))) ddx) (KA 55 (KM (BE 664721 0x3013f4e719219ef02c8d1410a0ae596f14ca143) ddf) ddx))) (NK (KA 143 (Lm (KA 73 (Kz (KA 171 (BE 803732 0x1e037df845fe029cc4114dc155414142c299918f59a5f3cbbd43) (KA 165 (BE 799637 0x12a702be82d7a210980af468502e58502ea8219752231c1826) ddv)) (BE 1467539 0x51f08bec8e053c3f4330020cc63c60388ccc078e68fc5b8c5f1e11e47f2e118122a1628b21)) (Mw (BE 1074069 0x3608be7014f008e8584a48816b78de17832028fe569e7eac2b0ae0ab2c803f) (BE 1479575 0x21208bf12029e0623131180083404db0012d3c69e14f07e0120518d5dcf61c9acd762bb166824f807e111))) (KA 165 (BE 398477 0x1c0afc16bc6ae182281c24fa828) ddv)) (Kz (KA 71 (KA 67 (KA 172 (KA 173 (BE 1475732 0x19e03bec6097f6aec208b0a54255e9de523f003011f85d897c4d22b50d29d1ab95a881840a0) (BE 132489 0x10041fc80d1864040)) (BE 132996 0xe5023f03)) (KA 169 (KA 174 (BE 668560 0x5f183176023db74ecf9e4fb4cb601fc184f9e0de) (BE 132996 0x9e6f1509)) (KA 89 (Lm (BE 938902 0x280cf381af5f02bee01ddc214ca655617058741e3f04357367ab15947a5f433) (BE 934806 0x5019ee06bd7c0af2f01df8450ce19db04f160b63c4fc21a2f6cf6c6ca3d2fa33)) (BE 132741 0x516010781)))) (BE 533647 0x1823fac097a6c999e2f278e158ade0c2b8e7)) (KA 175 (KM (BE 795539 0x20c7ca818e16280920090a9324c13402d2c0573220941) ddf) (BE 263051 0x881e9138221003fa2c1)))) (KA 73 (Kz (KA 176 (BE 529551 0x20f7e34931c3e0f23d46001f1981c27) (KA 177 (KA 141 (BE 918419 0x3d047cb043f040a7198cb020cb3c9e8de2caa84bb45225de79a4489b) (BE 533646 0x3c11fa087f80a7874f8a633258e80f306a03)) (KA 107 (BE 533645 0x16113fe087de053c323c091f1a12e82243) (KA 165 (BE 939156 0x2600a99c1cfcc0dbd86c8d27282e0588a0e81e0d8a61df8b856298823) ddv)))) (BE 664465 0x26053ad9923007ff83d2a84c8dbf95c1721010)) (ML (KA 169 (BE 398477 0x41bbe51a4a238dcbd6189c28) (BE 664465 0xc1bbebb1f0f00fdf8f93c228ff4101f27a4b3)) (KA 55 (BE 668817 0x338095246a320a760032044309877861c266) (BE 529299 0x3aba280882b015e335a9ba92a824a546a1))))))) (KA 31 ddw (Lm (NK (Kz (KM (BE 664721 0x1e063c2604483296258160850400b9d2e04847) ddf) (KM (BE 930709 0x9c0c72547872e1d48c91823045832004a1e843702a2aa1) ddf)) (KA 120 (ML (KA 178 (KA 62 (BE 398479 0x8e51a49fc238dcbd4103c5c28) (BE 1069972 0x2c1cfcccab210a640e470c804f691fcdc182c193d4808c9e98483)) (BE 398219 0x1077f5352019dcd3e56b3)) (KA 84 (BE 533394 0x1607fada600ffe34c50411fa5a001f979c16) (BE 398982 0x2399b8a2019c7))) (KA 118 (BE 132996 0xcd09138a) (KM (BE 795539 0x43815736063a880f43c047be0bcc61873a44bbbe4fa883) ddf)))) (NK (Kz (KM (BE 668815 0x7018f04a4a5a1a0a021204005ce9708047) ddf) (KM (BE 930709 0x9c0c725444c52a02748c91823045832004a1e843702a2aa1) ddf)) (KA 179 (KA 91 (Mw (KA 98 (BE 668560 0x7050fda81376dd3806f7cd04d4eb94007c3a33) (KA 81 (BE 1074320 0x23050f54cb79af81cf58f68ad5120dc2b729988a757820d5700a6) (BE 668562 0x10187ae073b6e9c01fae1232583e18feb91022b95536))) (BE 1184659 0x21c2bf2ec13712446849a24c05702c13e51b45a842d427204280be09203ba1)) (KA 73 (KM (BE 1332115 0x280cfc939b80b7aa3c057a18e1e00fe2b822b307718ee827920ee2b926aae413) ddf) (KA 101 (BE 398736 0x24d17a0794e1704370c07178a14472c3) (KA 165 (BE 934800 0x2783fea013c409bcb13811e4e09c68306840d3d65718203) ddv)))) (ML (KA 98 (BE 533395 0x1027faada600ffe33c807807f7183e5e11083) (BE 529294 0x204feb63c380cef27010ff0ce843)) (BE 664717 0xc1e3e350c913be19521f0f89608237))))))) (KA 31 ddw (KA 103 (Lm (Kz (NK (KM (BE 664721 0x1e063c260448329625816085066cc83ae04827) ddf) (KA 73 (KA 177 (KA 181 (BE 1074065 0xf84077c464c531504011841f174735b5a8c675738cd063) (BE 1209493 0xe0d8f0cff8c053e304791d8188dd8f186f82f839705ac028768029b3f8e5c5ef0f207a7)) (KM (BE 664467 0x1832f3c0c714b47d430c704ca05c47350aad8856) ddf)) (KA 24 (KA 182 (BE 1205142 0x2ec277000cb92e494b80a752b58160d865883c3a03bcb63efc383b1ecac1a81b6) (llp 0xeca009029189)) (Mw (KA 182 (BE 1205141 0x2ec277e00cbfa22a5c03922d18463188825192b42c328fdf962cc23174256) (llp 0xeca009029189)) ddy)))) (NK (KA 177 (KA 73 (KA 180 (KA 129 (BE 787859 0x4c197d5ca3d0e841152a6654088030020d43084b18a1ad5b8851063) ddp) (BE 525456 0x1c357c814f1633403872a2043267b054210010)) (KA 74 (BE 1475222 0x101c24e42e0734070fc053ae0300740c20c22a013ec8750c636444abb2b2009cf6a4c01196396200d891) ddl)) (BE 664462 0x270f9c64d30a271738e6580be786ca05e)) (KA 73 (BE 1069973 0x901de87029dc2048995c454a050bf8358c8acc03fc9176dfcb0c1864c42030) (KA 24 (Mw (KA 57 (KA 183 (KA 184 (BE 930711 0x101309fc01971321200baed428d1426e4540b90316c8d1a548133) (llp 0xfe23000b0403)) (llp 0xeda009148187)) (KA 129 (KA 185 (BE 1205144 0x340df9606fc8b01fd34ac0b0044b3dc9b0355705c5715c4cf3d817687095edc3714a26803f) (llp 0xd13980020b9d)) ddp)) (Nv (BE 398473 0x231a4b1c64fa867) (KA 109 (BE 1205141 0x16047ca7021dc3a844525d42cd8362d8b62719ac0af218cc7010ac6b26c836) ddm))) (Mw (KM (BE 664975 0x6d921dc028a0024288000b001de6030008) ddf) ddy))))) (Kz (KM (BE 668815 0x7018f04a4a5a0a1a0e12066cc81d708027) ddf) (KM (BE 934803 0xc06f99818e4463e661ea560ac9583b320ed568001fa58e07511) ddf))) (KA 24 (KA 186 (KA 180 (NK (KA 126 (KA 187 (BE 934804 0x2f079cc05b88197943324e04c9e999331aa65030e9401fa58018221c1) (BE 133250 0x20cb4)) (KA 188 (BE 533646 0x103df0127d262c5002a0439527eb3a1) (BE 132999 0xd4390a80001788))) (BE 264323 0x93c530b)) (BE 1340308 0x76b6c1338b032f5846a05025e88b80ab4c29895f75c62a507015cb58b60e54b82f0)) (BE 799380 0x4f0a5a706593009d04171bdc1701bb763854f682784aa58b807d9)) (KA 189 (Lm (BE 938901 0x2e0abea065e82148829a9845560b147132474ae10d77a4f500d1c990803f) (BE 938900 0x5c157d40cbd0428962a697560b147133472ae10d77a19403472652c03f)) (KA 84 (Lm (KA 190 (BE 664469 0x20d3cf03fe0570490d504502de28618d6934a2eb6) (BE 132487 0x1119f01b080381)) (KA 129 (BE 398477 0x8167c07fc4864960860a7ca779) ddp)) (NK (Lm (KA 61 (BE 1344406 0xbc157ab809775016eadc047841074ad0a324b62f02b003478eb801c18301d9f78115b8931302743) (BE 132483 0x3425e)) (KA 191 (BE 1340311 0x3783576a03ff3009020024ea85523a046eef2de1748a7ac0055d537b540519fb1f9060841) (llm 0xd7390b0020))) (BE 1475479 0x87055eba025cf407fe508b2408143ae508158908909bf04e6cb3d7201c98281adbbc8537e4ddc1579286))))))))) h (by decide+kernel)
theorem Ikp {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw OR WA:ℤ}
 (KY:Cell .nq zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw)
 (AAo:AHb .nq zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd True)
 (ACP:zs=max 0 (-WA))
 (joint:uoL zo zl zg Ki KQ LO zR zT zP zd WA)
 (OJ:uoO za ze zi zm zo zd Ki KQ LO)
 (g60:0≤7*zk-3*zl-6*zs-zd+2*zo+24*zi+3*zP-2*zR+2*zH+2*zw)
 (YN:0≤-2*zs+za+3*zd-za%2+4*zi+3*zP+2*zH+2*OR)
 (Bhd:OR=0∨(OR=1∧ze=1∧zi=0∧zH=0∧0<za))
 (root:(zR-zT)%16=0) (sg:Ki%4=0) (sz:LO%4=0)
 :0≤2*(zk+4*zH)-zl+zo-2*zR+2*zT+8*zi+2*zP+2*zw:=by
 have st:0≤zi∧0≤zb∧zb≤zi∧0≤ze∧ze≤1∧0≤zH∧zi+zH≤ze:=by
  have b:=KY.bs;have H:=KY.h0;have h:=KY.hc;have e:=KY.hh;have U:=KY.data.site
  clear * - b H h e U
  omega
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have non:=KY.nz rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have Um:=new.2.1
 have Un:=new.2.2.AFb
 have YD:=new.2.2.y₀
 have YE:=new.2.2.BGU
 have BSd:=tr.1
 have CMa:=tr.2.1
 have CMb:=tr.2.2 True.intro
 have D6F:=AAo.1 rfl
 obtain ⟨Bjw,joint2,joint3,joint4⟩:=joint
 have Ci0:=Ci0 rfl KY OJ joint4.1
 have DgT:=OJ.2.2
 unfold Tri at cf cg BSd CMa CMb Bjw joint2 joint3 joint4
 have oji:0≤zo+zi:=by have a:=KY.data.leading;have m:=KY.data.middle;have y:=KY.data.source;have g:=KY.data.factor;have e:=KY.bs;clear * - a m y g e;omega
 have dji:0≤zd+zi:=by have e:=KY.data.Zd;have z:=KY.data.ABq;have bs:=KY.bs;clear * - bs e z oji;omega
 have Ccu:=KY.Ov
 have DSI:=KY.data.ALS
 have cone:=KY.one
 have ca:=KY.data.leading
 have ch:=KY.data.middle
 have cm:=KY.data.Sk
 have cmu:=KY.data.AD6
 have CIC:=KY.data.oA
 have cl:=KY.data.ADp
 have cpl:=KY.data.AEc
 have CAK:=KY.data.polar
 have cpi:=KY.data.Uu
 have cft:=KY.data.mX
 have CAL:=KY.data.AFy
 have cf0:=KY.data.ABq
 have cy0:=KY.data.source
 have cg0:=KY.g0
 have cG0:=KY.g1
 have cs:=KY.s0
 have Bmf:=KY.node
 have ctp:=KY.tp
 have cro:=KY.ro
 have Ccx:=KY.WW
 have CxB:=KY.AIl
 have caa:=KY.yr
 have cbb:=KY.data.Px
 have B6F:=KY.red
 have UG:(zR-zT)%16=0∧Ki%4=0∧LO%4=0∧(zR-zT)%2=0∧(zP-zd)%2=0∧
   zo=2*zd+zF∧za+zh=2*zo+zy∧NC=zo+2*zg∧zQ=zd+2*Ki∧
   2*zX=zk+4*zH-2*za-4*zR∧2*zY=zo+2*zg-zl-2*za-4*zR∧
   zU=zo+2*zg+zT-za-2*zR∧NN=zo+zg+KQ-za-zR:=by
  have a:=KY.data.factor
  have b:=KY.data.tX
  have c:=KY.data.Zd
  have d:=KY.data.ADu
  clear * - a b c d new non cx cy cu cz root sg sz
  omega
 by_contra! KG
 have x0:0≤(za/2):=OC UG ca
 have x1:0≤(za%2):=OB UG
 have x2:0≤(-1)*(za%2)+1:=OB UG
 have x3:0≤(zF):=OC UG cf0
 have x4:0≤(-1)*(zF)+1:=OC UG cf0
 have x5:0≤(zy):=OC UG cy0
 have x6:0≤(-1)*(zy)+1:=OC UG cy0
 have x7:0≤(zd)+(zi):=OC UG dji
 have x8:0≤2*(zd)+(zF)+(zi):=OC UG oji
 have x9:0≤(KQ):=OC UG caa
 have KW:0≤(zg):=OC UG cg0
 have LH:0≤(LO/4):=OC UG cbb
 have LS:0≤(zm):=OC UG cm
 have LU:0≤4*(zd)+2*(zF)+4*(zg)+(-1)*(zm):=OC UG cmu
 have Kp:0≤(-1)*(zm)+2*((zm+1)/2):=OB UG
 have KN:0≤(zs):=OC UG cs
 have La:0≤(-1)*(ze)+1:=OC UG st
 have Ku:0≤(zi):=OC UG st
 have KV:0≤(zb):=OC UG st
 have KL:0≤(zi)+(-1)*(zb):=OC UG st
 have MI:0≤(zH):=OC UG st
 have MU:0≤(ze)+(-1)*(zi)+(-1)*(zH):=OC UG st
 have MJ:0≤(-2)*(za/2)+(-1)*(za%2)+4*(zd)+2*(zF)+(zy)+(zi):=OC UG ch
 have MD:0≤2*(za/2)+(za%2)+2*(zR)+(zX)+(-1)*((zm+1)/2)+(zi)+(-2)*(zH):=OC UG CIC
 have Mq:(0≤2*(za/2)+(za%2)+2*(zR)+(-1)*((zm+1)/2)+(zi)∨0≤2*(za/2)+(za%2)+(-2)*(zd)+(-1)*(zF)+(-2)*(zg)+2*(zR)+(zm)+(zi)):=OC UG cpl
 have NJ:0≤4*(za/2)+2*(za%2)+5*(zR)+(-16)*((zR-zT)/16)+2*(zX)+3*(zi)+(-4)*(zH):=OC UG ctp
 have Ms:0≤((zP-zd)/2):=OC UG non
 have Lr:0≤(zd)+((zP-zd)/2):=OC UG non
 have NP:(0≤2*(za/2)+(za%2)+2*(zR)+(zX)+(-1)*((zo+2*zg-zl)/2)∨0≤(zX)):=OC UG cf
 have Nb:(0≤(-2)*(za/2)+(-1)*(za%2)+(-2)*(zR)+((zo+2*zg-zl)/2)∨0≤(-2)*(za/2)+(-1)*(za%2)+(-2)*(zR)+(-1)*(zX)+((zo+2*zg-zl)/2)):=OC UG cf
 have Nk:(0≤(zg)+(-1)*(KQ)+(-16)*((zR-zT)/16)∨0≤2*(zd)+(zF)+2*(zg)+(zR)+(-16)*((zR-zT)/16)+(-1)*((zo+2*zg-zl)/2)):=OC UG cg
 have OV:(0≤(-1)*(zg)+(-4)*(LO/4)+((zP-zd)/2)∨0≤(-4)*(Ki/4)+(-1)*(KQ)+((zP-zd)/2)):=OC UG joint4
 have PK:(0≤4*(Ki/4)+(zR)+(-16)*((zR-zT)/16)+(-1)*(WA)∨0≤(Ki/4)+(-1)*(LO/4)+(-4)*((zR-zT)/16)):=OC UG Bjw
 have O9:(0≤(-2)*(zd)+(-1)*(zF)+(-1)*(zg)+4*(Ki/4)+(-1)*(zR)+(-1)*((zP-zd)/2)+((zo+2*zg-zl)/2)∨0≤(-2)*(zd)+(-1)*(zF)+(-2)*(zg)+4*(Ki/4)+(-1)*(WA)+((zo+2*zg-zl)/2)):=OC UG joint3
 have RG:0≤(WA)+(zs):=OC UG ACP
 have Ri:0≤(zX)+(-2)*(zX/2):=OB UG
 have TU:0≤(-1)*(zX)+2*(zX/2)+1:=OB UG
 have TG:0≤(-2)*(za/2)+(-1)*(za%2)+(-2)*(zR)+((zo+2*zg-zl)/2)+(-2)*(zY/2):=OB UG
 have VE:0≤2*(za/2)+(za%2)+2*(zR)+(-1)*((zo+2*zg-zl)/2)+2*(zY/2)+1:=OB UG
 have VX:0≤(zg)+(-1)*(KQ)+(-2)*((zg-KQ)/2):=OB UG
 have Xa:0≤(-1)*(zg)+(KQ)+2*((zg-KQ)/2)+1:=OB UG
 have Xd:0≤2*(za/2)+(za%2)+(-2)*(zd)+(-1)*(zF)+(-2)*(zg)+(zR)+16*((zR-zT)/16)+(-1)*(zX)+2*((zX+zU)/2)+1:=OB UG
 have Xk:0≤(-2)*(za/2)+(-1)*(za%2)+(zg)+(-1)*(KQ)+(-2)*(zR)+(zX)+((zo+2*zg-zl)/2)+(-2)*((zX+zY+(zg-KQ))/2):=OB UG
 have pQ:0≤2*(za/2)+(za%2)+(-1)*(zg)+(KQ)+2*(zR)+(-1)*(zX)+(-1)*((zo+2*zg-zl)/2)+2*((zX+zY+(zg-KQ))/2)+1:=OB UG
 have sN:0≤(-2)*(za/2)+(-1)*(za%2)+2*(zd)+(zF)+2*(zg)+(-1)*(zR)+(-16)*((zR-zT)/16)+(zX)+(zw)+(-2)*((zX+zU)/2):=OC UG Um
 have sO:(0≤(-2)*(za/2)+(-1)*(za%2)+(-2)*(zR)+(zX)+((zo+2*zg-zl)/2)+(zw)+(-2)*(zX/2)∨0≤(-2)*(zd)+(-1)*(zF)+(-2)*(KQ)+(-1)*(zR)+((zo+2*zg-zl)/2)+(zw)+(-2)*((zg-KQ)/2)):=OC UG Un
 have x46:0≤13*(za/2)+6*(za%2)+(-1)*(zd)+(-4)*(zF)+(-4)*(zg)+12*(zR)+3*((zP-zd)/2)+6*(zX)+4*((zo+2*zg-zl)/2)+(-1)*(zs)+14*(zi)+(-3)*(zb)+(-12)*(zH):=OC UG D6F
 have x47:0≤3*(za/2)+(za%2)+(zd)+2*(zR)+((zP-zd)/2)+(zX)+(-1)*(zs)+2*(zi)+(-2)*(zH):=OC UG Ci0
 have yM : 0 ≤ (ze)+(-1)*(zi)+(-1)*(zH)+(-1)*(OR) := by clear * - UG Bhd st; omega
 have x49 : 0 ≤ 2*(za/2)+(za%2)+(-1)*(OR) := by clear * - UG Bhd ca; omega
 have x50:0≤28*(za/2)+14*(za%2)+(-1)*(zF)+(-6)*(zg)+26*(zR)+6*((zP-zd)/2)+14*(zX)+6*((zo+2*zg-zl)/2)+(-6)*(zs)+24*(zi)+(-26)*(zH)+2*(zw):=OC UG g60
 have x51:0≤(za/2)+3*(zd)+3*((zP-zd)/2)+(-1)*(zs)+2*(zi)+(zH)+(OR):=OC UG YN
 have x52:0≤(-8)*(za/2)+(-4)*(za%2)+(-2)*(zd)+2*(zg)+(-8)*(zR)+32*((zR-zT)/16)+(-4)*((zP-zd)/2)+(-4)*(zX)+(-2)*((zo+2*zg-zl)/2)+(-8)*(zi)+(-2)*(zw)+(-1):=OC UG KG
 have x53:(0≤((zo+2*zg-zl)/2)+((zX+zU)/2)∨0≤(-1)*((zo+2*zg-zl)/2)+(-1)*((zX+zU)/2)+(-1)):=OB ca
 have x54:(0≤(-4)*(zd)+(-2)*(zF)+(zX)∨0≤4*(zd)+2*(zF)+(-1)*(zX)+(-1)):=OB ca
 have x55:(0≤(zd)+(zg)+(-1)*((zX+zU)/2)+(-1)∨0≤(-1)*(zd)+(-1)*(zg)+((zX+zU)/2)):=OB ca
 have x56:(0≤(zF)+(-1)∨0≤(-1)*(zF)):=OB ca
 have x57:(0≤(ze)+(-1)∨0≤(-1)*(ze)):=OB ca
 have x58:(0≤(zi)+(-1)∨0≤(-1)*(zi)):=OB ca
 have x59:(0≤(zd)+(zg)+(-16)*((zR-zT)/16)∨0≤(-1)*(zd)+(-1)*(zg)+16*((zR-zT)/16)+(-1)):=OB ca
 have x60:(0≤(zd)+(-2)*(LO/4)+((zP-zd)/2)+(zi)+(-1)*((zg-KQ)/2)+(-1)∨0≤(-1)*(zd)+2*(LO/4)+(-1)*((zP-zd)/2)+(-1)*(zi)+((zg-KQ)/2)):=OB ca
 have x61:(0≤(-8)*((zR-zT)/16)+((zg-KQ)/2)∨0≤8*((zR-zT)/16)+(-1)*((zg-KQ)/2)+(-1)):=OB ca
 have x62:(0≤(zR)+((zm+1)/2)∨0≤(-1)*(zR)+(-1)*((zm+1)/2)+(-1)):=OB ca
 have x63:(0≤(-2)*(zg)+(zX/2)∨0≤2*(zg)+(-1)*(zX/2)+(-1)):=OB ca
 have x64:(0≤(za/2)+(-2)*(zd)∨0≤(-1)*(za/2)+2*(zd)+(-1)):=OB ca
 have x65:(0≤(zd)+(-1)∨0≤(-1)*(zd)):=OB ca
 have x66:(0≤3*(za/2)+2*(za%2)+(-1)*(zd)+(-1)*(zF)+(-1)*(zg)+3*(zR)+(zi)+(-2)*(zH)+(zX/2)+((zX+zU)/2)+1∨0≤(-3)*(za/2)+(-2)*(za%2)+(zd)+(zF)+(zg)+(-3)*(zR)+(-1)*(zi)+2*(zH)+(-1)*(zX/2)+(-1)*((zX+zU)/2)+(-2)):=OB ca
 have x67:(0≤(za%2)+(-1)∨0≤(-1)*(za%2)):=OB ca
 have x68:(0≤2*(zd)+(zF)+(zR)+(-1)∨0≤(-2)*(zd)+(-1)*(zF)+(-1)*(zR)):=OB ca
 have x69:(0≤(za/2)+(-1)*(zg)+(zR)+8*((zR-zT)/16)+(-1)*(zX)+(zX/2)+((zX+zU)/2)∨0≤(-1)*(za/2)+(zg)+(-1)*(zR)+(-8)*((zR-zT)/16)+(zX)+(-1)*(zX/2)+(-1)*((zX+zU)/2)+(-1)):=OB ca
 have x70:(0≤(-2)*(za/2)+(-1)*(za%2)+2*(zd)+(zF)+2*(zg)+(-32)*((zR-zT)/16)+(-1)∨0≤2*(za/2)+(za%2)+(-2)*(zd)+(-1)*(zF)+(-2)*(zg)+32*((zR-zT)/16)):=OB ca
 have x71:(0≤(zy)+(-1)∨0≤(-1)*(zy)):=OB ca
 have x72:(0≤(zd)+(zg)+(-1)*(Ki/4)+(-1)∨0≤(-1)*(zd)+(-1)*(zg)+(Ki/4)):=OB ca
 have x73:(0≤(zd)+(zg)+(zR)+(-1)*((zX+zU)/2)+(-1)∨0≤(-1)*(zd)+(-1)*(zg)+(-1)*(zR)+((zX+zU)/2)):=OB ca
 have x74:(0≤(zX/2)∨0≤(-1)*(zX/2)+(-1)):=OB ca
 have x75:(0≤(-4)*(za/2)+(-2)*(za%2)+(-1)*(zd)+(zg)+(-4)*(zR)+16*((zR-zT)/16)+(-2)*((zP-zd)/2)+(-2)*(zX)+(-1)*((zo+2*zg-zl)/2)+(-4)*(zi)+(-1)*(zw)+(-1)∨0≤4*(za/2)+2*(za%2)+(zd)+(-1)*(zg)+4*(zR)+(-16)*((zR-zT)/16)+2*((zP-zd)/2)+2*(zX)+((zo+2*zg-zl)/2)+4*(zi)+(zw)):=OB ca
 have x76:(0≤(-1)*(zg)+8*((zR-zT)/16)+(-1)*((zg-KQ)/2)∨0≤(zg)+(-8)*((zR-zT)/16)+((zg-KQ)/2)+(-1)):=OB ca
 have x77:(0≤(zg)+((zP-zd)/2)+(-1)∨0≤(-1)*(zg)+(-1)*((zP-zd)/2)):=OB ca
 have x78:(0≤(zd)+(zF)+(zi)+(-1)∨0≤(-1)*(zd)+(-1)*(zF)+(-1)*(zi)):=OB ca
 have x79:(0≤2*(za/2)+(za%2)+2*(zR)+(zX)+(-1)*((zo+2*zg-zl)/2)∨0≤(-2)*(za/2)+(-1)*(za%2)+(-2)*(zR)+(-1)*(zX)+((zo+2*zg-zl)/2)+(-1)):=OB ca
 have x80:(0≤2*(za/2)+(za%2)+2*(zd)+(-1)*(zg)+(zR)+8*((zR-zT)/16)+((zP-zd)/2)+2*(zi)+(-1)*((zg-KQ)/2)+((zX+zU)/2)∨0≤(-2)*(za/2)+(-1)*(za%2)+(-2)*(zd)+(zg)+(-1)*(zR)+(-8)*((zR-zT)/16)+(-1)*((zP-zd)/2)+(-2)*(zi)+((zg-KQ)/2)+(-1)*((zX+zU)/2)+(-1)):=OB ca
 have x81:(0≤(zd)+(-1)*((zm+1)/2)∨0≤(-1)*(zd)+((zm+1)/2)+(-1)):=OB ca
 have x82:(0≤2*(zd)+(zF)+2*(zg)+2*(zR)+(-1)∨0≤(-2)*(zd)+(-1)*(zF)+(-2)*(zg)+(-2)*(zR)):=OB ca
 have x83:(0≤2*(za/2)+(za%2)+2*(zR)+(zX)+(-1)*((zo+2*zg-zl)/2)+(-1)∨0≤(-2)*(za/2)+(-1)*(za%2)+(-2)*(zR)+(-1)*(zX)+((zo+2*zg-zl)/2)):=OB ca
 have x84:(0≤2*(za/2)+(za%2)+2*(zR)+(zX)+(-2)*(zH)+(-1)∨0≤(-2)*(za/2)+(-1)*(za%2)+(-2)*(zR)+(-1)*(zX)+2*(zH)):=OB ca
 have x85:(0≤2*(zR)+((zX+zU)/2)∨0≤(-2)*(zR)+(-1)*((zX+zU)/2)+(-1)):=OB ca
 have x86:(0≤2*(zd)+(zF)+2*(zg)+2*(zR)∨0≤(-2)*(zd)+(-1)*(zF)+(-2)*(zg)+(-2)*(zR)+(-1)):=OB ca
 have x87:(0≤(-2)*(za/2)+(-2)*(zR)+(-1)*(zX)+((zo+2*zg-zl)/2)+(zX/2)+(-1)*(zY/2)∨0≤2*(za/2)+2*(zR)+(zX)+(-1)*((zo+2*zg-zl)/2)+(-1)*(zX/2)+(zY/2)+(-1)):=OB ca
 have x88:(0≤(-1)*(zd)+(-1)*(zg)+(-1)*(zR)+(-1)∨0≤(zd)+(zg)+(zR)):=OB ca
 have x89:(0≤(-1)*(za/2)+2*(zd)+(zF)+(zy)+(zi)+(-1)∨0≤(za/2)+(-2)*(zd)+(-1)*(zF)+(-1)*(zy)+(-1)*(zi)):=OB ca
 have x90:(0≤((zm+1)/2)+(-1)*(zX/2)+(-1)∨0≤(-1)*((zm+1)/2)+(zX/2)):=OB ca
 have x91:(0≤(-4)*(zd)+(zX)+(-1)∨0≤4*(zd)+(-1)*(zX)):=OB ca
 have x92:(0≤(za/2)+(za%2)+(-1)*(zd)+(-1)*(zF)+(-1)*(zg)+(zR)+((zm+1)/2)∨0≤(-1)*(za/2)+(-1)*(za%2)+(zd)+(zF)+(zg)+(-1)*(zR)+(-1)*((zm+1)/2)+(-1)):=OB ca
 have x93:(0≤(-4)*(za/2)+(-2)*(za%2)+(-2)*(zd)+(-1)*(zF)+(-1)*(zg)+(-4)*(zR)+(-1)*((zP-zd)/2)+(-1)*(zX)+2*((zo+2*zg-zl)/2)+(zm)+(-1)*(zi)+(-1)*(zH)+(zX/2)∨0≤4*(za/2)+2*(za%2)+2*(zd)+(zF)+(zg)+4*(zR)+((zP-zd)/2)+(zX)+(-2)*((zo+2*zg-zl)/2)+(-1)*(zm)+(zi)+(zH)+(-1)*(zX/2)+(-1)):=OB ca
 have x94:(0≤(-2)*(zd)+(-1)*(zF)+2*(zg)+(-1)∨0≤2*(zd)+(zF)+(-2)*(zg)):=OB ca
 have x95:(0≤2*(zg)+((zo+2*zg-zl)/2)∨0≤(-2)*(zg)+(-1)*((zo+2*zg-zl)/2)+(-1)):=OB ca
 have x96:(0≤(zd)+(zF)+(-1)*(zg)+(-1)∨0≤(-1)*(zd)+(-1)*(zF)+(zg)):=OB ca
 have x97:(0≤(-4)*(zd)+(-2)*(zF)+(zX)+(-1)∨0≤4*(zd)+2*(zF)+(-1)*(zX)):=OB ca
 have x98:(0≤(zd)+(zg)+(zR)∨0≤(-1)*(zd)+(-1)*(zg)+(-1)*(zR)+(-1)):=OB ca
 have x99:(0≤(za/2)+(za%2)+(-1)*(zi)+(-1)*(OR)∨0≤(-1)*(za/2)+(-1)*(za%2)+(zi)+(OR)+(-1)):=OB ca
 have BWC:(0≤(za/2)+(za%2)+(ze)+(-1)*(zi)+(-1)*(OR)+(-1)∨0≤(-1)*(za/2)+(-1)*(za%2)+(-1)*(ze)+(zi)+(OR)):=OB ca
 have BWD:(0≤(zd)+(zg)+2*(zR)+16*((zR-zT)/16)∨0≤(-1)*(zd)+(-1)*(zg)+(-2)*(zR)+(-16)*((zR-zT)/16)+(-1)):=OB ca
 have BZ0:(0≤2*(zd)+(zF)+2*(zg)+(-1)*(zm)∨0≤(-2)*(zd)+(-1)*(zF)+(-2)*(zg)+(zm)+(-1)):=OB ca
 have BZ1:(0≤(zw)+(-2)*((zX+zU)/2)∨0≤(-1)*(zw)+2*((zX+zU)/2)+(-1)):=OB ca
 have BeO:(0≤(za%2)+(zX/2)+(-1)*(zY/2)∨0≤(-1)*(za%2)+(-1)*(zX/2)+(zY/2)+(-1)):=OB ca
 have BeP:(0≤2*(zd)+(zF)+2*(zg)+(-1)*(zm)+(-1)*((zm+1)/2)∨0≤(-2)*(zd)+(-1)*(zF)+(-2)*(zg)+(zm)+((zm+1)/2)+(-1)):=OB ca
 have BeQ:(0≤2*(za/2)+2*(za%2)+2*(zd)+(-1)*(zg)+(zR)+((zP-zd)/2)+(-1)*(zX)+3*(zi)+(-1)*(zb)+2*(zX/2)+((zX+zU)/2)+1∨0≤(-2)*(za/2)+(-2)*(za%2)+(-2)*(zd)+(zg)+(-1)*(zR)+(-1)*((zP-zd)/2)+(zX)+(-3)*(zi)+(zb)+(-2)*(zX/2)+(-1)*((zX+zU)/2)+(-2)):=OB ca
 have BeR:(0≤(zR)+(zX/2)∨0≤(-1)*(zR)+(-1)*(zX/2)+(-1)):=OB ca
 have BeS:(0≤(zR)+((zP-zd)/2)∨0≤(-1)*(zR)+(-1)*((zP-zd)/2)+(-1)):=OB ca
 have BeT:(0≤(zd)+(zF)∨0≤(-1)*(zd)+(-1)*(zF)+(-1)):=OB ca
 have BeU:(0≤(zR)+(zY/2)∨0≤(-1)*(zR)+(-1)*(zY/2)+(-1)):=OB ca
 have BeV:(0≤2*(zd)+(zF)+2*(zg)+(-1)∨0≤(-2)*(zd)+(-1)*(zF)+(-2)*(zg)):=OB ca
 have Biz:(0≤(zF)+(-1)*(zX)+((zo+2*zg-zl)/2)+(zm)+(-1)*((zm+1)/2)+(zi)+(-1)*(zH)+(zX/2)∨0≤(-1)*(zF)+(zX)+(-1)*((zo+2*zg-zl)/2)+(-1)*(zm)+((zm+1)/2)+(-1)*(zi)+(zH)+(-1)*(zX/2)+(-1)):=OB ca
 have Bnv:(0≤4*(Ki/4)+3*(zR)+(-1)∨0≤(-4)*(Ki/4)+(-3)*(zR)):=OB ca
 have Bnw:(0≤(-2)*(za/2)+(-1)*(za%2)+2*(zd)+(zF)+2*(zg)+(-1)*(zR)+(-16)*((zR-zT)/16)+(zs)+(-1)∨0≤2*(za/2)+(za%2)+(-2)*(zd)+(-1)*(zF)+(-2)*(zg)+(zR)+16*((zR-zT)/16)+(-1)*(zs)):=OB ca
 have Bnx:(0≤(-1)*(zR)+(zw)∨0≤(zR)+(-1)*(zw)+(-1)):=OB ca
 have Bny:(0≤2*(zd)+4*(Ki/4)+2*(zR)+(-16)*((zR-zT)/16)∨0≤(-2)*(zd)+(-4)*(Ki/4)+(-2)*(zR)+16*((zR-zT)/16)+(-1)):=OB ca
 have Bnz:(0≤(-3)*(zg)+16*((zR-zT)/16)+(-1)∨0≤3*(zg)+(-16)*((zR-zT)/16)):=OB ca
 have Bn0:(0≤(-1)*(zg)+8*((zR-zT)/16)+(-1)*((zg-KQ)/2)+(-1)∨0≤(zg)+(-8)*((zR-zT)/16)+((zg-KQ)/2)):=OB ca
 have Bn1:(0≤(-1)*(za/2)+(zd)+(zF)+(zg)+(-8)*((zR-zT)/16)+(zX/2)+(-1)*((zX+zU)/2)+(-1)∨0≤(za/2)+(-1)*(zd)+(-1)*(zF)+(-1)*(zg)+8*((zR-zT)/16)+(-1)*(zX/2)+((zX+zU)/2)):=OB ca
 have Bn2:(0≤(-4)*(zd)+(zm)+(-1)∨0≤4*(zd)+(-1)*(zm)):=OB ca
 have Bn3:(0≤(-1)*(za/2)+(za%2)+(-1)*(zd)+(-1)*(zF)+(-1)*(zg)+(-1)*(zR)+8*((zR-zT)/16)+(-1)*(zX)+((zo+2*zg-zl)/2)+(zX/2)+(-1)*(zY/2)+((zX+zU)/2)+1∨0≤(za/2)+(-1)*(za%2)+(zd)+(zF)+(zg)+(zR)+(-8)*((zR-zT)/16)+(zX)+(-1)*((zo+2*zg-zl)/2)+(-1)*(zX/2)+(zY/2)+(-1)*((zX+zU)/2)+(-2)):=OB ca
 have Bn4:(0≤(zd)+(zg)+(zR)+(-1)∨0≤(-1)*(zd)+(-1)*(zg)+(-1)*(zR)):=OB ca
 have Bn5:(0≤(za/2)+(za%2)+(-1)*(zF)+(-1)*(zg)+((zP-zd)/2)+((zo+2*zg-zl)/2)+2*(zi)+(-1)*(zH)+(zX/2)∨0≤(-1)*(za/2)+(-1)*(za%2)+(zF)+(zg)+(-1)*((zP-zd)/2)+(-1)*((zo+2*zg-zl)/2)+(-2)*(zi)+(zH)+(-1)*(zX/2)+(-1)):=OB ca
 have Bn6:(0≤(za/2)+(za%2)+(-1)*(zF)+(-1)*(zg)+((zP-zd)/2)+((zo+2*zg-zl)/2)+2*(zi)+(-1)*(zH)+(zX/2)+(-1)*(zY/2)∨0≤(-1)*(za/2)+(-1)*(za%2)+(zF)+(zg)+(-1)*((zP-zd)/2)+(-1)*((zo+2*zg-zl)/2)+(-2)*(zi)+(zH)+(-1)*(zX/2)+(zY/2)+(-1)):=OB ca
 have Bn7:(0≤3*(za/2)+2*(za%2)+(zd)+(-1)*(zF)+(-1)*(zg)+(zR)+2*((zP-zd)/2)+2*(zi)+(zH)+(zY/2)∨0≤(-3)*(za/2)+(-2)*(za%2)+(-1)*(zd)+(zF)+(zg)+(-1)*(zR)+(-2)*((zP-zd)/2)+(-2)*(zi)+(-1)*(zH)+(-1)*(zY/2)+(-1)):=OB ca
 have Bn8:(0≤2*(za/2)+(za%2)+(-2)*(zd)+(-1)*(zF)+(-1)*(zg)+(-1)*(KQ)+(zR)+(zX)∨0≤(-2)*(za/2)+(-1)*(za%2)+2*(zd)+(zF)+(zg)+(KQ)+(-1)*(zR)+(-1)*(zX)+(-1)):=OB ca
 have BtQ:(0≤(-1)*(za/2)+2*(zd)+(zF)∨0≤(za/2)+(-2)*(zd)+(-1)*(zF)+(-1)):=OB ca
 have BtR:(0≤(za/2)+(za%2)+(-1)*(zg)+((zP-zd)/2)+((zo+2*zg-zl)/2)+(zi)+(-1)*(zH)+(zX/2)∨0≤(-1)*(za/2)+(-1)*(za%2)+(zg)+(-1)*((zP-zd)/2)+(-1)*((zo+2*zg-zl)/2)+(-1)*(zi)+(zH)+(-1)*(zX/2)+(-1)):=OB ca
 have BtS:(0≤(-1)*(za/2)+2*(zd)+(zF)+(zi)∨0≤(za/2)+(-2)*(zd)+(-1)*(zF)+(-1)*(zi)+(-1)):=OB ca
 have BtT:(0≤(-2)*(zd)+(zX)+(-1)*(zX/2)+(-1)∨0≤2*(zd)+(-1)*(zX)+(zX/2)):=OB ca
 have BtU:(0≤(za/2)+(za%2)+(zd)+(-1)*(zg)+(-1)*(zR)+2*((zP-zd)/2)+(-1)*(zX)+((zo+2*zg-zl)/2)+(zi)+(zH)+(zX/2)∨0≤(-1)*(za/2)+(-1)*(za%2)+(-1)*(zd)+(zg)+(zR)+(-2)*((zP-zd)/2)+(zX)+(-1)*((zo+2*zg-zl)/2)+(-1)*(zi)+(-1)*(zH)+(-1)*(zX/2)+(-1)):=OB ca
 have BtV:(0≤2*(zd)+(-1)*(zX)+(zX/2)∨0≤(-2)*(zd)+(zX)+(-1)*(zX/2)+(-1)):=OB ca
 have BtW:(0≤(-1)*(zd)+(-2)*(Ki/4)+(-1)*(zR)+8*((zR-zT)/16)+(-1)∨0≤(zd)+2*(Ki/4)+(zR)+(-8)*((zR-zT)/16)):=OB ca
 have BtX:(0≤2*(za%2)+2*(zd)+(-3)*(zg)+4*(Ki/4)+(KQ)+(-2)*(zX)+((zo+2*zg-zl)/2)+(zs)+(zw)+((zg-KQ)/2)+((zX+zU)/2)+((zX+zY+(zg-KQ))/2)+1∨0≤(-2)*(za%2)+(-2)*(zd)+3*(zg)+(-4)*(Ki/4)+(-1)*(KQ)+2*(zX)+(-1)*((zo+2*zg-zl)/2)+(-1)*(zs)+(-1)*(zw)+(-1)*((zg-KQ)/2)+(-1)*((zX+zU)/2)+(-1)*((zX+zY+(zg-KQ))/2)+(-2)):=OB ca
 have B7L:(0≤(zd)+(-1)*(zX)+2*(zX/2)∨0≤(-1)*(zd)+(zX)+(-2)*(zX/2)+(-1)):=OB ca
 have B7M:(0≤(-2)*(za/2)+(-2)*(zR)+(zX)+((zo+2*zg-zl)/2)+(-1)*(zY/2)+((zg-KQ)/2)+(-1)*((zX+zY+(zg-KQ))/2)∨0≤2*(za/2)+2*(zR)+(-1)*(zX)+(-1)*((zo+2*zg-zl)/2)+(zY/2)+(-1)*((zg-KQ)/2)+((zX+zY+(zg-KQ))/2)+(-1)):=OB ca
 have B7N:(0≤3*(za/2)+2*(za%2)+(zd)+(-1)*(zg)+(zR)+2*((zP-zd)/2)+2*(zi)+(zH)+(zY/2)∨0≤(-3)*(za/2)+(-2)*(za%2)+(-1)*(zd)+(zg)+(-1)*(zR)+(-2)*((zP-zd)/2)+(-2)*(zi)+(-1)*(zH)+(-1)*(zY/2)+(-1)):=OB ca
 have B7O:(0≤(-6)*(za/2)+5*(za%2)+2*(zd)+(-6)*(zg)+8*(Ki/4)+2*(KQ)+(-9)*(zR)+2*((zP-zd)/2)+2*(zX)+7*((zo+2*zg-zl)/2)+2*(zs)+4*(zi)+2*(zH)+2*(zw)+(-2)*(zX/2)+(-7)*(zY/2)+2*((zg-KQ)/2)+2*((zX+zU)/2)+1∨0≤6*(za/2)+(-5)*(za%2)+(-2)*(zd)+6*(zg)+(-8)*(Ki/4)+(-2)*(KQ)+9*(zR)+(-2)*((zP-zd)/2)+(-2)*(zX)+(-7)*((zo+2*zg-zl)/2)+(-2)*(zs)+(-4)*(zi)+(-2)*(zH)+(-2)*(zw)+2*(zX/2)+7*(zY/2)+(-2)*((zg-KQ)/2)+(-2)*((zX+zU)/2)+(-2)):=OB ca
 have B7P:(0≤3*(za%2)+(-2)*(zg)+4*(Ki/4)+(-3)*(zR)+2*((zP-zd)/2)+2*(zX)+3*((zo+2*zg-zl)/2)+(zs)+4*(zi)+2*(zH)+(-3)*(zY/2)+(-1)*((zg-KQ)/2)+((zX+zU)/2)+(-1)*((zX+zY+(zg-KQ))/2)∨0≤(-3)*(za%2)+2*(zg)+(-4)*(Ki/4)+3*(zR)+(-2)*((zP-zd)/2)+(-2)*(zX)+(-3)*((zo+2*zg-zl)/2)+(-1)*(zs)+(-4)*(zi)+(-2)*(zH)+3*(zY/2)+((zg-KQ)/2)+(-1)*((zX+zU)/2)+((zX+zY+(zg-KQ))/2)+(-1)):=OB ca
 have B7Q:(0≤(za%2)+(-1)*(zY/2)+(-1)*((zg-KQ)/2)+((zX+zY+(zg-KQ))/2)∨0≤(-1)*(za%2)+(zY/2)+((zg-KQ)/2)+(-1)*((zX+zY+(zg-KQ))/2)+(-1)):=OB ca
 have CFQ:(0≤(-2)*(zR)+((zo+2*zg-zl)/2)+(-1)∨0≤2*(zR)+(-1)*((zo+2*zg-zl)/2)):=OB ca
 have CFR:(0≤(zR)∨0≤(-1)*(zR)+(-1)):=OB ca
 have CFS:(0≤(-2)*(zg)+16*((zR-zT)/16)+(-1)*((zP-zd)/2)∨0≤2*(zg)+(-16)*((zR-zT)/16)+((zP-zd)/2)+(-1)):=OB ca
 have CFT:(0≤(-1)*(za/2)+(za%2)+3*(zd)+(zF)+(-2)*(Ki/4)+(KQ)+(-2)*(zR)+(-8)*((zR-zT)/16)+3*((zP-zd)/2)+(-1)*(zX)+(zX/2)+(-1)*((zX+zU)/2)+((zX+zY+(zg-KQ))/2)+(-1)∨0≤(za/2)+(-1)*(za%2)+(-3)*(zd)+(-1)*(zF)+2*(Ki/4)+(-1)*(KQ)+2*(zR)+8*((zR-zT)/16)+(-3)*((zP-zd)/2)+(zX)+(-1)*(zX/2)+((zX+zU)/2)+(-1)*((zX+zY+(zg-KQ))/2)):=OB ca
 have CPT:(0≤3*(za/2)+(za%2)+3*(zd)+(-2)*(zF)+(-1)*(zg)+4*(Ki/4)+2*(zR)+(-16)*((zR-zT)/16)+4*((zP-zd)/2)+(zX)+((zo+2*zg-zl)/2)+4*(zi)+(-1)*(zb)+(-2)*(zH)+(zX/2)+(-1)*((zX+zU)/2)+1∨0≤(-3)*(za/2)+(-1)*(za%2)+(-3)*(zd)+2*(zF)+(zg)+(-4)*(Ki/4)+(-2)*(zR)+16*((zR-zT)/16)+(-4)*((zP-zd)/2)+(-1)*(zX)+(-1)*((zo+2*zg-zl)/2)+(-4)*(zi)+(zb)+2*(zH)+(-1)*(zX/2)+((zX+zU)/2)+(-2)):=OB ca
 have CaI:(0≤(-1)*(za/2)+(-1)*(za%2)+2*(zd)+(-1)*(zF)+(-2)*(zg)+4*(Ki/4)+(-1)*(zR)+2*((zP-zd)/2)+2*((zo+2*zg-zl)/2)+3*(ze)+(zi)+(-2)*(zH)+(zX/2)∨0≤(za/2)+(za%2)+(-2)*(zd)+(zF)+2*(zg)+(-4)*(Ki/4)+(zR)+(-2)*((zP-zd)/2)+(-2)*((zo+2*zg-zl)/2)+(-3)*(ze)+(-1)*(zi)+2*(zH)+(-1)*(zX/2)+(-1)):=OB ca
 have Cmo:(0≤(za%2)+(-1)*(zF)+(-2)*(zg)+4*(Ki/4)+(-1)*(zR)+2*((zP-zd)/2)+(-1)*(zX)+((zo+2*zg-zl)/2)+(zs)+(-1)∨0≤(-1)*(za%2)+(zF)+2*(zg)+(-4)*(Ki/4)+(zR)+(-2)*((zP-zd)/2)+(zX)+(-1)*((zo+2*zg-zl)/2)+(-1)*(zs)):=OB ca
 have Cmp:(0≤(zR)+((zm+1)/2)+(-1)∨0≤(-1)*(zR)+(-1)*((zm+1)/2)):=OB ca
 have Cmq:(0≤(za/2)+(za%2)+(-1)*(zd)+(-1)*(zF)+(-1)*(zg)+(zR)+((zm+1)/2)+(zi)∨0≤(-1)*(za/2)+(-1)*(za%2)+(zd)+(zF)+(zg)+(-1)*(zR)+(-1)*((zm+1)/2)+(-1)*(zi)+(-1)):=OB ca
 have Cmr:(0≤(-4)*(za/2)+(-2)*(za%2)+(zF)+(zg)+(-4)*(zR)+(-1)*((zP-zd)/2)+(-1)*(zX)+((zo+2*zg-zl)/2)+(-1)*(zi)+(-1)*(zH)+(zX/2)+(-1)∨0≤4*(za/2)+2*(za%2)+(-1)*(zF)+(-1)*(zg)+4*(zR)+((zP-zd)/2)+(zX)+(-1)*((zo+2*zg-zl)/2)+(zi)+(zH)+(-1)*(zX/2)):=OB ca
 have Cms:(0≤(za/2)+(za%2)+(-1)*(zd)+(-1)*(zF)+(-1)*(zg)+(zR)+((zm+1)/2)+(zi)+(-1)∨0≤(-1)*(za/2)+(-1)*(za%2)+(zd)+(zF)+(zg)+(-1)*(zR)+(-1)*((zm+1)/2)+(-1)*(zi)):=OB ca
 have Cmt:(0≤(-2)*(zd)+(-1)*(zF)+(-2)*(zg)+2*(zm)+(-1)∨0≤2*(zd)+(zF)+2*(zg)+(-2)*(zm)):=OB ca
 have C2n:(0≤(zw)∨0≤(-1)*(zw)+(-1)):=OB ca
 have C2o:(0≤(-1)*((zX+zU)/2)+(-1)∨0≤((zX+zU)/2)):=OB ca
 have C2p:(0≤2*(za/2)+2*(za%2)+2*(zd)+(zy)+(-1)*(zg)+2*(zR)+((zP-zd)/2)+2*(zi)+(-1)*(zH)+2*(zX/2)+1∨0≤(-2)*(za/2)+(-2)*(za%2)+(-2)*(zd)+(-1)*(zy)+(zg)+(-2)*(zR)+(-1)*((zP-zd)/2)+(-2)*(zi)+(zH)+(-2)*(zX/2)+(-2)):=OB ca
 have C2q:(0≤2*(zd)+(zF)+(zy)+(-1)*(OR)∨0≤(-2)*(zd)+(-1)*(zF)+(-1)*(zy)+(OR)+(-1)):=OB ca
 have C2r:(0≤3*(za/2)+2*(za%2)+(zd)+(-1)*(zg)+(zR)+2*((zP-zd)/2)+(zi)+(zX/2)∨0≤(-3)*(za/2)+(-2)*(za%2)+(-1)*(zd)+(zg)+(-1)*(zR)+(-2)*((zP-zd)/2)+(-1)*(zi)+(-1)*(zX/2)+(-1)):=OB ca
 have DKU:(0≤(-1)*(za/2)+(-1)*(za%2)+2*(zd)+(zF)∨0≤(za/2)+(za%2)+(-2)*(zd)+(-1)*(zF)+(-1)):=OB ca
 have DKV:(0≤(za%2)+(zF)+(-2)*(zX)+2*(zX/2)+((zX+zU)/2)+1∨0≤(-1)*(za%2)+(-1)*(zF)+2*(zX)+(-2)*(zX/2)+(-1)*((zX+zU)/2)+(-2)):=OB ca
 have DKW:(0≤(zF)+(-1)*(zX)+((zX+zU)/2)∨0≤(-1)*(zF)+(zX)+(-1)*((zX+zU)/2)+(-1)):=OB ca
 have DKX:(0≤2*(zd)+(zF)∨0≤(-2)*(zd)+(-1)*(zF)+(-1)):=OB ca
 have DKY:(0≤(za/2)+(za%2)+(-1)*(zd)+(-1)*(zg)+(zR)+((zm+1)/2)+(zi)+(-1)∨0≤(-1)*(za/2)+(-1)*(za%2)+(zd)+(zg)+(-1)*(zR)+(-1)*((zm+1)/2)+(-1)*(zi)):=OB ca
 have DKZ:(0≤(-1)*(za/2)+(-1)*(zR)+(-1)*(zX)+(zH)+(zX/2)∨0≤(za/2)+(zR)+(zX)+(-1)*(zH)+(-1)*(zX/2)+(-1)):=OB ca
 have DKa:(0≤(zd)+(zg)+2*(zR)+16*((zR-zT)/16)+(-1)∨0≤(-1)*(zd)+(-1)*(zg)+(-2)*(zR)+(-16)*((zR-zT)/16)):=OB ca
 have DKb:(0≤(KQ)+((zg-KQ)/2)∨0≤(-1)*(KQ)+(-1)*((zg-KQ)/2)+(-1)):=OB ca
 have DKc:(0≤(-1)*(zg)+8*((zR-zT)/16)∨0≤(zg)+(-8)*((zR-zT)/16)+(-1)):=OB ca
 have DKd:(0≤(za/2)+(zR)∨0≤(-1)*(za/2)+(-1)*(zR)+(-1)):=OB ca
 have DKe:(0≤(zd)+(zF)+(zg)+(zR)+(-1)∨0≤(-1)*(zd)+(-1)*(zF)+(-1)*(zg)+(-1)*(zR)):=OB ca
 have DKf:(0≤4*(Ki/4)+(zR)+(-16)*((zR-zT)/16)∨0≤(-4)*(Ki/4)+(-1)*(zR)+16*((zR-zT)/16)+(-1)):=OB ca
 have DKg:(0≤2*(za/2)+(za%2)+2*(Ki/4)+3*(zR)+(-16)*((zR-zT)/16)+(zX)+(zs)+2*(zi)+(-2)*(zH)+(-1)∨0≤(-2)*(za/2)+(-1)*(za%2)+(-2)*(Ki/4)+(-3)*(zR)+16*((zR-zT)/16)+(-1)*(zX)+(-1)*(zs)+(-2)*(zi)+2*(zH)):=OB ca
 have DKh:(0≤(-2)*(za/2)+(-1)*(za%2)+2*(zd)+(zF)+2*(zg)+(-2)*(zR)+(-1)*(zm)+(-1)*(zi)∨0≤2*(za/2)+(za%2)+(-2)*(zd)+(-1)*(zF)+(-2)*(zg)+2*(zR)+(zm)+(zi)+(-1)):=OB ca
 have DKi:(0≤(za/2)+(za%2)+(-1)*(zd)+(-1)*(zg)+16*((zR-zT)/16)+(-1)∨0≤(-1)*(za/2)+(-1)*(za%2)+(zd)+(zg)+(-16)*((zR-zT)/16)):=OB ca
 have DKj:(0≤(za/2)+(zd)+(-1)*(zg)+(-2)*(Ki/4)+(KQ)+8*((zR-zT)/16)+((zP-zd)/2)+(zi)+((zg-KQ)/2)∨0≤(-1)*(za/2)+(-1)*(zd)+(zg)+2*(Ki/4)+(-1)*(KQ)+(-8)*((zR-zT)/16)+(-1)*((zP-zd)/2)+(-1)*(zi)+(-1)*((zg-KQ)/2)+(-1)):=OB ca
 have DKk:(0≤(zg)+(-2)*(Ki/4)+(-8)*((zR-zT)/16)+((zP-zd)/2)+(-1)∨0≤(-1)*(zg)+2*(Ki/4)+8*((zR-zT)/16)+(-1)*((zP-zd)/2)):=OB ca
 have DKl:(0≤3*(za/2)+2*(za%2)+(-2)*(zg)+2*(zR)+(-8)*((zR-zT)/16)+(zX)+((zo+2*zg-zl)/2)+3*(zi)+(-2)*(zH)+(zw)+((zX+zY+(zg-KQ))/2)+1∨0≤(-3)*(za/2)+(-2)*(za%2)+2*(zg)+(-2)*(zR)+8*((zR-zT)/16)+(-1)*(zX)+(-1)*((zo+2*zg-zl)/2)+(-3)*(zi)+2*(zH)+(-1)*(zw)+(-1)*((zX+zY+(zg-KQ))/2)+(-2)):=OB ca
 have DKm:(0≤3*(zR)+16*((zR-zT)/16)+(-1)∨0≤(-3)*(zR)+(-16)*((zR-zT)/16)):=OB ca
 have Dgt:(0≤(-1)*(zX/2)+((zX+zU)/2)∨0≤(zX/2)+(-1)*((zX+zU)/2)+(-1)):=OB ca
 have Dgu:(0≤(-1)*(zd)+(zs)+(-1)∨0≤(zd)+(-1)*(zs)):=OB ca
 have Dgv:(0≤4*(zd)+(-16)*((zR-zT)/16)∨0≤(-4)*(zd)+16*((zR-zT)/16)+(-1)):=OB ca
 have Dgw:(0≤(-4)*(Ki/4)+16*((zR-zT)/16)+(-1)∨0≤4*(Ki/4)+(-16)*((zR-zT)/16)):=OB ca
 have Dgx:(0≤2*(zd)+4*(Ki/4)+2*(zR)+(-16)*((zR-zT)/16)+(-1)∨0≤(-2)*(zd)+(-4)*(Ki/4)+(-2)*(zR)+16*((zR-zT)/16)):=OB ca
 have Dgy:(0≤(-1)*(zg)+(KQ)+(-1)*(zR)+(-8)*((zR-zT)/16)+((zP-zd)/2)+((zg-KQ)/2)+((zX+zU)/2)∨0≤(zg)+(-1)*(KQ)+(zR)+8*((zR-zT)/16)+(-1)*((zP-zd)/2)+(-1)*((zg-KQ)/2)+(-1)*((zX+zU)/2)+(-1)):=OB ca
 have Dgz:(0≤(-1)*(zg)+(KQ)+(-1)*(zR)+(-8)*((zR-zT)/16)+(zi)+((zg-KQ)/2)+((zX+zU)/2)∨0≤(zg)+(-1)*(KQ)+(zR)+8*((zR-zT)/16)+(-1)*(zi)+(-1)*((zg-KQ)/2)+(-1)*((zX+zU)/2)+(-1)):=OB ca
 have Dg0:(0≤(zd)+(zF)+(ze)+(-1)∨0≤(-1)*(zd)+(-1)*(zF)+(-1)*(ze)):=OB ca
 have Dg1:(0≤(-2)*(za/2)+(-1)*(za%2)+(-2)*(zd)+(-1)*(zF)+(-2)*(KQ)+(-3)*(zR)+2*((zo+2*zg-zl)/2)+2*(zw)+(-2)*((zg-KQ)/2)+(-1)*((zX+zU)/2)∨0≤2*(za/2)+(za%2)+2*(zd)+(zF)+2*(KQ)+3*(zR)+(-2)*((zo+2*zg-zl)/2)+(-2)*(zw)+2*((zg-KQ)/2)+((zX+zU)/2)+(-1)):=OB ca
 have Dg2:(0≤(zg)+(-1)∨0≤(-1)*(zg)):=OB ca
 have Dg3:(0≤(-2)*(Ki/4)+8*((zR-zT)/16)+(-1)∨0≤2*(Ki/4)+(-8)*((zR-zT)/16)):=OB ca
 have Dg4:(0≤(-1)*(zg)+4*(Ki/4)+(-1)*(KQ)+(-8)*((zR-zT)/16)+((zo+2*zg-zl)/2)+(zs)+(zi)+(-1)*((zg-KQ)/2)+((zX+zU)/2)+(-1)∨0≤(zg)+(-4)*(Ki/4)+(KQ)+8*((zR-zT)/16)+(-1)*((zo+2*zg-zl)/2)+(-1)*(zs)+(-1)*(zi)+((zg-KQ)/2)+(-1)*((zX+zU)/2)):=OB ca
 have Dg5:(0≤(-3)*(zg)+4*(Ki/4)∨0≤3*(zg)+(-4)*(Ki/4)+(-1)):=OB ca
 have Dg6:(0≤(za/2)+(za%2)+(-1)*(OR)∨0≤(-1)*(za/2)+(-1)*(za%2)+(OR)+(-1)):=OB ca
 have Dg7:(0≤(-2)*(zd)+(-1)*(zF)+(-1)*(zg)+4*(Ki/4)+(-1)*(KQ)+(-8)*((zR-zT)/16)+(-1)*(WA)+((zo+2*zg-zl)/2)+(-1)*((zg-KQ)/2)+((zX+zU)/2)+(-1)∨0≤2*(zd)+(zF)+(zg)+(-4)*(Ki/4)+(KQ)+8*((zR-zT)/16)+(WA)+(-1)*((zo+2*zg-zl)/2)+((zg-KQ)/2)+(-1)*((zX+zU)/2)):=OB ca
 exact cert (.branch 15 (.branch 7 (.branch 3 (.branch 1 (.leaf (za/2)) (.branch 2 (.leaf (za%2)) (.leaf (zd)))) (.branch 5 (.branch 4 (.leaf (zF)) (.leaf (zy))) (.branch 6 (.leaf (zg)) (.leaf (Ki/4))))) (.branch 11 (.branch 9 (.branch 8 (.leaf (KQ)) (.leaf (LO/4))) (.branch 10 (.leaf (zR)) (.leaf ((zR-zT)/16)))) (.branch 13 (.branch 12 (.leaf ((zP-zd)/2)) (.leaf (WA))) (.branch 14 (.leaf (zX)) (.leaf ((zo+2*zg-zl)/2)))))) (.branch 23 (.branch 19 (.branch 17 (.branch 16 (.leaf (zm)) (.leaf ((zm+1)/2))) (.branch 18 (.leaf (zs)) (.leaf (ze)))) (.branch 21 (.branch 20 (.leaf (zi)) (.leaf (zb))) (.branch 22 (.leaf (zH)) (.leaf (zw))))) (.branch 27 (.branch 25 (.branch 24 (.leaf (zX/2)) (.leaf (zY/2))) (.branch 26 (.leaf ((zg-KQ)/2)) (.leaf (OR)))) (.branch 29 (.branch 28 (.leaf (0)) (.leaf ((zR-zT)/4))) (.branch 30 (.leaf ((zX+zU)/2)) (.leaf ((zX+zY+(zg-KQ))/2))))))) ⟨⟨⟨⟨⟨⟨⟨x0,⟨x1,x2⟩⟩,⟨x3,⟨x4,x5⟩⟩⟩,⟨⟨x6,⟨x7,x8⟩⟩,⟨x9,⟨KW,LH⟩⟩⟩⟩,⟨⟨⟨LS,⟨LU,Kp⟩⟩,⟨KN,⟨La,Ku⟩⟩⟩,⟨⟨KV,⟨KL,MI⟩⟩,⟨MU,⟨MJ,MD⟩⟩⟩⟩⟩,⟨⟨⟨⟨Mq,⟨NJ,Ms⟩⟩,⟨Lr,⟨NP,Nb⟩⟩⟩,⟨⟨Nk,⟨OV,PK⟩⟩,⟨O9,⟨RG,Ri⟩⟩⟩⟩,⟨⟨⟨TU,⟨TG,VE⟩⟩,⟨VX,⟨Xa,Xd⟩⟩⟩,⟨⟨Xk,⟨pQ,sN⟩⟩,⟨sO,⟨x46,x47⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨yM,⟨x49,x50⟩⟩,⟨x51,⟨x52,x53⟩⟩⟩,⟨⟨x54,⟨x55,x56⟩⟩,⟨x57,⟨x58,x59⟩⟩⟩⟩,⟨⟨⟨x60,⟨x61,x62⟩⟩,⟨x63,⟨x64,x65⟩⟩⟩,⟨⟨x66,⟨x67,x68⟩⟩,⟨x69,⟨x70,x71⟩⟩⟩⟩⟩,⟨⟨⟨⟨x72,⟨x73,x74⟩⟩,⟨x75,⟨x76,x77⟩⟩⟩,⟨⟨x78,⟨x79,x80⟩⟩,⟨x81,⟨x82,x83⟩⟩⟩⟩,⟨⟨⟨x84,⟨x85,x86⟩⟩,⟨x87,⟨x88,x89⟩⟩⟩,⟨⟨x90,⟨x91,x92⟩⟩,⟨x93,⟨x94,x95⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨x96,⟨x97,x98⟩⟩,⟨x99,⟨BWC,BWD⟩⟩⟩,⟨⟨BZ0,⟨BZ1,BeO⟩⟩,⟨BeP,⟨BeQ,BeR⟩⟩⟩⟩,⟨⟨⟨BeS,⟨BeT,BeU⟩⟩,⟨BeV,⟨Biz,Bnv⟩⟩⟩,⟨⟨Bnw,⟨Bnx,Bny⟩⟩,⟨Bnz,⟨Bn0,Bn1⟩⟩⟩⟩⟩,⟨⟨⟨⟨Bn2,⟨Bn3,Bn4⟩⟩,⟨Bn5,⟨Bn6,Bn7⟩⟩⟩,⟨⟨Bn8,⟨BtQ,BtR⟩⟩,⟨BtS,⟨BtT,BtU⟩⟩⟩⟩,⟨⟨⟨BtV,⟨BtW,BtX⟩⟩,⟨B7L,⟨B7M,B7N⟩⟩⟩,⟨⟨B7O,⟨B7P,B7Q⟩⟩,⟨CFQ,⟨CFR,CFS⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨CFT,⟨CPT,CaI⟩⟩,⟨Cmo,⟨Cmp,Cmq⟩⟩⟩,⟨⟨Cmr,⟨Cms,Cmt⟩⟩,⟨C2n,⟨C2o,C2p⟩⟩⟩⟩,⟨⟨⟨C2q,⟨C2r,DKU⟩⟩,⟨DKV,⟨DKW,DKX⟩⟩⟩,⟨⟨DKY,⟨DKZ,DKa⟩⟩,⟨DKb,⟨DKc,DKd⟩⟩⟩⟩⟩,⟨⟨⟨⟨DKe,⟨DKf,DKg⟩⟩,⟨DKh,⟨DKi,DKj⟩⟩⟩,⟨⟨DKk,⟨DKl,DKm⟩⟩,⟨Dgt,⟨Dgu,Dgv⟩⟩⟩⟩,⟨⟨⟨Dgw,⟨Dgx,Dgy⟩⟩,⟨Dgz,⟨Dg0,Dg1⟩⟩⟩,⟨⟨Dg2,⟨Dg3,Dg4⟩⟩,⟨Dg5,⟨Dg6,Dg7⟩⟩⟩⟩⟩⟩⟩⟩
end Nq78C
namespace Half78ea
set_option maxHeartbeats 60000000
set_option maxRecDepth 9000
private def Xo:Lean.RArray ugQ.Lh:=(AE 97 (AE 48 (AE 24 (AE 12 (AE 6 (AE 3 (AE 1 Ex (AE 2 (AF FP) FY)) (AE 4 (AF (AC AB AR)) (AE 5 (AF (AC AB AQ)) (AF (AC AB (AA A5 As)))))) (AE 9 (AE 7 (AF (AC AB AL)) (AE 8 F2 (AF (AC AB A4)))) (AE 10 (AF (AC AB (AA (AA AM A1) Aq))) (AE 11 (AF (AC AB (AA (AA F7 Bm) AL))) (AF (AC AB (AA (AA (AA (AA (AA (AA (AA DU CG) Bn) BP) B3) A7) AL) A3))))))) (AE 18 (AE 15 (AE 13 (AF (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA Ds CV) Cg) (AD 10 AR)) DD) B4) (AD 4 Ae)) (AD (-10) AI)) Be) (AD (-4) A4)))) (AE 14 (AF (AC AB (AA (AA (AA (AA (AA D1 CG) BF) (AD 2 AX)) B3) Ah))) (AF (AG (AC AB Aw) (AC AB (AA (AA (AA (AA (AA DV CL) BJ) (AD (-2) AX)) Bg) Aw)))))) (AE 16 (AF (AG (AC AB (AA (AA (AA (AA (AA GI Bv) E0) Da) Be) AY)) (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA EZ E2) Ch) E3) Bv) E0) Da) D4) AT) Dk) AY)) (AC AB (AA (AA (AA (AA (AA GK E0) Da) Aj) Av) AY))))) (AE 17 (AF (AG (AC AB (AA (AA (AA (AA (AA GI Bv) Da) AT) Be) AY)) (AG (AC AB (AA (AA (AA (AA GZ B3) Aj) AT) Av)) (AC AB (AA (AA (AA (AA (AA GK Da) Aj) AT) Av) AY))))) (AF (AC AB (AA G0 BW)))))) (AE 21 (AE 19 (AF (AG (AC AB A5) (AG (AC AB G0) (AC AB (AA (AA (AA (AA Bf AQ) AT) AL) BX))))) (AE 20 (AF (AG (AC AB BL) (AC AB Aa))) (AF (AG (AC AB (AA G1 A6)) (AC AB (AA AX A6)))))) (AE 22 (AF (AG (AC AB (AA (AA (AD (-8) AR) Bv) AT)) (AC AB (AA Ao Bv)))) (AE 23 (AF (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AD (-27) A0) (AD (-14) Ad)) (AD 65 AS)) (AD 31 AZ)) (AD 60 AR)) (AD 60 AK)) (AD 30 Ae)) (AD (-60) AI)) FK) (AD 25 AL)) BK) (AD (-30) A4)))) (AF (AC AB (AA (AA AW B5) AY)))))))) (AE 36 (AE 30 (AE 27 (AE 25 (AF (AC AB (AA (AA FL AJ) B1))) (AE 26 (AF (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AD 10 A0) Dg) (AD (-24) AS)) (AD (-12) AZ)) (AD (-24) AR)) (AD (-24) AK)) (AD (-12) Ae)) (AD 24 AI)) Ah) (AD (-10) AL)) (AD 3 A4)) (AD (-3) AJ)) AH))) (AF (AG (AC AB AJ) (AC AB (AA AU AH)))))) (AE 28 (AF GD) (AE 29 (AF (AG (AC AB Ae) (AC AB (AA BL AH)))) (AF (AG (AC AB (AA AM AH)) (AC AB AT)))))) (AE 33 (AE 31 (AF (AG (AC AB (AA AI AH)) (AC AB A6))) (AE 32 (AF Fr) (AF (AG (AC AB (AA (AA CL Bn) AH)) (AC AB (AA CG Bp)))))) (AE 34 (AF (AG (AC AB (AA (AA FM B3) Av)) (AC AB (AA (AA (AA FN Bg) Ax) AH)))) (AE 35 (AF (AG (AC AB (AA (AA (AA FO B4) An) AH)) (AC AB FL))) (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA CF Co) DM) (AD (-9) AR)) De) AW) Af) AX) (AD 9 AI)) Ah) BC) A2) AU) AV) Ac)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA CE CV) Cg) (AD 9 AR)) DD) AN) Ag) Aa) E9) Aw) BD) A3) AJ) AO) AY)))))))) (AE 42 (AE 39 (AE 37 (AF Eu) (AE 38 (AF (AG (AC AB (AA Ae AY)) (AC AB (AA BL Ac)))) (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA GU DF) DG) Ck) Af) Aa) DH) BC) A2) AU) AV) AY)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA GW DI) DJ) Cn) Ag) AX) DK) BD) A3) AJ) AO) Ac)))))) (AE 40 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA FH Cq) BU) Cc) AN) Af) Aa) BQ) BC) A2) AU) AV)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA FJ Cm) BV) DE) AW) Ag) AX) BR) BD) A3) AJ) AO) AH)))) (AE 41 (AF (AG (AC AB (AA (AA (AA (AA (AA Gb BQ) BC) A2) AU) AV)) (AC AB (AA (AA (AA (AA (AA (AA Gc BR) BD) A3) AJ) AO) AH)))) (AF (AG (AC AB (AA AZ Ac)) F1))))) (AE 45 (AE 43 (AF Ey) (AE 44 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA Gd Ed) Cs) AW) Af) Aa) Ee) BC) A2) Cb) AH)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA Ge Eg) Ct) AN) Ag) AX) Eh) BD) A3) CK)))) (AF (AG (AC AB (AA (AA (AA FM B3) AT) Av)) (AC AB (AA (AA (AA (AA FN Bg) AM) Ax) AH)))))) (AE 46 (AF Ew) (AE 47 (AF (AG (AC AB (AA (AA (AA Ei AM) A1) Ap)) (AC AB (AA (AA (AA (AA Ej AT) AL) A9) AH)))) (AF (AG (AC AB (AA (AA (AA G4 AU) AV) AH)) (AC AB (AA (AA G5 AJ) AO)))))))))) (AE 72 (AE 60 (AE 54 (AE 51 (AE 49 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA CX Co) Cy) BU) Bw) AN) Af) Aa) BQ) Bu) A2) AU) AV) AH)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA CY CV) Ch) BV) Bx) AW) Ag) AX) BR) Be) A3) AJ) AO)))) (AE 50 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA Du Dc) DL) BU) Bw) AN) Af) Aa) BQ) BC) A2) AU) AV) AH)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA Dv Dd) DP) BV) Bx) AW) Ag) AX) BR) BD) A3) AJ) AO)))) (AF (AG (AC AB (AA AL AH)) (AC AB A1))))) (AE 52 (AF (AG (AC AB (AA (AA G6 AQ) AL)) (AC AB (AA (AA (AA G7 A5) A1) AH)))) (AE 53 (AF (AG (AC AB (AA (AA EW AL) AH)) (AC AB (AA EX A1)))) (AF (AG (AC AB (AA (AA Bz Bn) A5)) (AC AB (AA (AA (AA Bq Bp) AQ) AH))))))) (AE 57 (AE 55 (AF (AG (AC AB (AA AZ C7)) (AC AB (AA Ao (Ar 2))))) (AE 56 (AF (AG (AC AB (AA (AA FO An) AH)) (AC AB (AA G2 Al)))) (AF (AG (AC AB (AA (AA FQ Aj) Av)) (AC AB (AA (AA (AA FR Ai) Ax) AH)))))) (AE 58 (AF (AG (AC AB (AA (AA Ei AM) A1)) (AC AB (AA (AA (AA Ej AT) AL) AH)))) (AE 59 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA Ds Cr) Bm) (AD 6 AR)) DE) AW) BP) CR) AQ) AT) Be) A3) BX) AH)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA G8 (AD (-6) AR)) Cc) AN) BO) CQ) A5) AM) Bu) A2) BW)))) (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA G9 AI) A5) AP) AM) A1) Ap) Ac)) (AC AB (AA (AA (AA (AA (AA (AA (AA Ga A6) AQ) A7) AT) AL) A9) AY)))))))) (AE 66 (AE 63 (AE 61 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA FD Bv) BN) B3) Aj) AT) Av)) (AC AB (AA (AA (AA (AA (AA (AA (AA Eb DO) BG) Bg) Ai) AM) Ax) AH)))) (AE 62 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA Ds Cr) Bm) CG) Bv) (AD (-6) AN)) CR) Dj) AT) Be)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA G8 CL) DO) (AD 6 AN)) CQ) Di) AM) Bu) AH)))) (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA FS DL) BU) Bw) AN) Af) Aa) BQ) A5) AM) ED) A2) BW) AU) AV) AH)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA FV DP) BV) Bx) AW) Ag) AX) BR) AQ) AT) D9) A3) BX) AJ) AO)))))) (AE 64 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA BZ C8) B9) AZ) AR) Cj) Cn) An) As) AL) AY)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA A0 C2) B2) Ao) BY) Ci) Ck) Al) Au) A1) Ac)))) (AE 65 (AF (AG (AC AB (AA (AA Bs AP) A9)) (AC AB (AA (AA (AA Br A7) Ap) AH)))) (AF (AG (AC AB (AA (AA Gm AP) Ap)) (AC AB (AA (AA (AA Gn A7) A9) AH))))))) (AE 69 (AE 67 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA D5 DC) B9) AZ) AR) Cj) Cn) An) Aj) AT) Av) A9) AY)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA Dl Cd) B2) Ao) BY) Ci) Ck) Al) Ai) AM) Ax) Ap) Ac)))) (AE 68 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA CX Dc) DL) BU) Bw) AN) Af) Aa) BQ) AQ) AT) (AD (-4) AL)) A2) BX) AU) AV) AH)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA CY Dd) DP) BV) Bx) AW) Ag) AX) BR) A5) AM) Dk) A3) BW) AJ) AO)))) (AF (AG (AC AB (AA (AA (AA (AA Bz Bn) A5) A7) AH)) (AC AB (AA (AA (AA Bq Bp) AQ) AP)))))) (AE 70 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA G9 AN) AI) A5) AP) AM) A1) Ap) AV) AH)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA Ga AW) A6) AQ) A7) AT) AL) A9) AO)))) (AE 71 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA B8 Am) Ao) BY) A8) AN) AI) A5) AP) AM) A1) Ap) AV)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA Bf AS) AZ) AR) AK) AW) A6) AQ) A7) AT) AL) A9) AO) AH)))) (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA CX DQ) CB) Cu) Cs) AN) Af) AX) DS) Ah) BC) A2) AU) AV) AH)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA CY DR) CC) Cv) Ct) AW) Ag) Aa) DT) Aw) BD) A3) AJ) AO))))))))) (AE 84 (AE 78 (AE 75 (AE 73 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA FW CG) Bv) BP) B3) A5) AP) Av) A3) BX) AV) Ac)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA FX CL) DO) BO) Bg) AQ) A7) Ax) A2) BW) AO) AY)))) (AE 74 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA Go AN) BP) Bb) A5) DX) Av) A3) Ce) AV) Ac)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA Eb Ek) C0) AW) BO) Ba) AQ) E1) Ax) A2) Cf) AO) AY)))) (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA DU CN) DE) Ae) An) A5) AL) Aq) A9) Ac)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA El CM) Cc) BL) Al) AQ) A1) A4) Ap) AY)))))) (AE 76 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AD 11 A0) Dg) (AD (-18) AS)) (AD (-9) AZ)) Ed) (AD (-22) AK)) AN) Af) AX) Ee) As) Ah) Az) CU) A2) CH) AU) AV) AH)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA Gp (AD 18 AS)) (AD 9 AZ)) Eg) (AD 22 AK)) AW) Ag) Aa) Eh) Au) Aw) BB) CW) A3) CI) AJ) AO)))) (AE 77 (AF (AG (AC AB (AA Gm AP)) (AC AB (AA (AA Gn A7) AH)))) (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA GU DF) DG) AN) Af) Aa) DH) BC) A2) AU) AV) AY)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA GW DI) DJ) AW) Ag) AX) DK) BD) A3) AJ) AO) Ac))))))) (AE 81 (AE 79 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA CX Cp) Cq) DF) DG) AN) Af) Aa) DH) Aj) BB) Bu) A2) CI) AU) AV) AH)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA CY Cl) Cm) DI) DJ) AW) Ag) AX) DK) Ai) Az) Be) A3) CH) AJ) AO)))) (AE 80 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA Gq As) Ah) Az) CU) A4) BW) AU) AV) AH)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA Gr Au) Aw) BB) CW) Aq) BX) AJ) AO)))) (AF (AG (AC AB (AA (AA (AA DZ BY) A8) AI)) (AC AB (AA (AA (AA (AA D0 AR) AK) A6) AH)))))) (AE 82 (AF (AG (AC AB (AA (AA Gf AL) AY)) (AC AB (AA (AA Gg A1) Ac)))) (AE 83 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AD 11 A0) Dg) Dc) DL) Ed) Bw) AN) Af) AX) Ee) Ai) Ah) Az) CU) A2) CH) AU) AV) AH)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA Gp Dd) DP) Eg) Bx) AW) Ag) Aa) Eh) Aj) Aw) BB) CW) A3) CI) AJ) AO)))) (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA CX DQ) CB) BU) De) AN) Af) Aa) BQ) BC) A4) BX) AU) AV) AH)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA CY DR) CC) BV) DD) AW) Ag) AX) BR) BD) Aq) BW) AJ) AO)))))))) (AE 90 (AE 87 (AE 85 (AF (AG (AC AB (AA (AA (AA BZ AP) A9) AH)) (AC AB (AA (AA A0 A7) Ap)))) (AE 86 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA Bs CL) Bn) AP) AT) AL) A9)) (AC AB (AA (AA (AA (AA (AA (AA (AA Br CG) Bp) A7) AM) A1) Ap) AH)))) (AF (AG (AC AB (AA (AA (AA (AA E7 CM) BF) A5) As)) (AC AB (AA (AA (AA (AA (AA E6 CN) BJ) AQ) Au) AH)))))) (AE 88 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA E5 CM) BF) As) AT) AL) BX)) (AC AB (AA (AA (AA (AA (AA (AA (AA E4 CN) BJ) Au) AM) A1) BW) AH)))) (AE 89 (AF (AG (AC AB (AA (AA (AA (AA E7 BY) AK) A5) As)) (AC AB (AA (AA (AA (AA (AA E6 AR) A8) AQ) Au) AH)))) (AF (AG (AC AB (AA (AA Gf AL) BW)) (AC AB (AA (AA (AA Gg A1) BX) AH))))))) (AE 93 (AE 91 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AD (-9375) A0) (AD (-4764) Ad)) (AD (-511) AS)) (AD (-260) AZ)) (AD 743 AR)) (AD (-656) AK)) (AD 164 AN)) (AD 46 Ae)) (AD (-42) AX)) (AD 392 AI)) (AD 4653 AQ)) (AD 636 AP)) (AD (-4) Ah)) (AD (-4995) AM)) (AD 5009 AL)) (AD (-46) A4)) (AD 9934 A9)) (AD 315 AJ)) (AD 597 AO)) (Ar 570))) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AD 9375 A0) (AD 4764 Ad)) (AD 511 AS)) (AD 260 AZ)) (AD (-743) AR)) (AD 656 AK)) (AD (-164) AN)) (AD (-46) Ae)) (AD 42 AX)) (AD (-392) AI)) (AD (-4653) AQ)) (AD (-636) AP)) (AD 4 Ah)) (AD 4995 AM)) (AD (-5009) AL)) (AD 46 A4)) (AD (-9934) A9)) (AD (-315) AJ)) (AD (-597) AO)) (Ar (-571)))))) (AE 92 (AF (AG (AC AB (AA Ae AH)) (AC AB BL))) (AF Fq))) (AE 95 (AE 94 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA Br A5) AP) AM) A1) Ap) AH)) (AC AB (AA (AA (AA (AA (AA Bs AQ) A7) AT) AL) A9)))) (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA D5 EN) Cr) Bm) CO) Dx) B4) BP) CR) As) Be) A3) AJ) B1) (Ar 2))) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA Dl Ea) DN) CA) CP) Dy) Bh) BO) CQ) Au) Bu) A2) AU) B5) C7))))) (AE 96 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA Gh Dx) AW) BP) CZ) A5) AP) Av) A3)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA Gi Dy) AN) BO) CD) AQ) A7) Ax) A2) AH)))) (AF (AG (AC AB (AA (AA (AA (AA (AA (AA DZ BY) A8) AN) AI) AV) AH)) (AC AB (AA (AA (AA (AA (AA D0 AR) AK) AW) A6) AO))))))))))) (AE 146 (AE 121 (AE 109 (AE 103 (AE 100 (AE 98 (AF (AG (AC AB (AA (AA (AA DU CN) BF) An)) (AC AB (AA (AA (AA (AA El CM) BJ) Al) AH)))) (AE 99 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA FT BU) (AD (-18) AK)) AN) Af) Aa) BQ) Az) CU) A4) BW) AU) AV) Ac)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA FU BV) (AD 18 AK)) AW) Ag) AX) BR) BB) CW) Aq) BX) AJ) AO) AY)))) (AF (AG (AC AB (AA (AA (AA Am BJ) AP) AH)) (AC AB (AA (AA AS BF) A7)))))) (AE 101 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA FT (AD (-23) AR)) De) AN) Af) Aa) BQ) BC) A2) BW) AU) AV) Ac)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA FU (AD 23 AR)) DD) AW) Ag) AX) BR) BD) A3) BX) AJ) AO) AY)))) (AE 102 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA FW CO) Cw) BN) CZ) AQ) AP) Av) Ap)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA FX CP) C0) BG) CD) A5) A7) Ax) A9) AH)))) (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA Du (AD (-8) AS)) CA) (AD (-9) AR)) De) AN) Af) AX) (AD 9 AI)) Ai) Ah) Az) CU) A2) CH) AU) AV) AH)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA Dv E2) Bm) (AD 9 AR)) DD) AW) Ag) Aa) E9) Aj) Aw) BB) CW) A3) CI) AJ) AO))))))) (AE 106 (AE 104 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA Du DQ) CB) Cu) Cs) AN) Af) AX) DS) A5) Ah) AM) ED) A2) BW) AU) AV) AH)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA Dv DR) CC) Cv) Ct) AW) Ag) Aa) DT) AQ) Aw) AT) D9) A3) BX) AJ) AO)))) (AE 105 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA Gj (AD 37 AS)) (AD 18 AZ)) (AD 35 AR)) (AD 34 AK)) AN) (AD 18 Ae)) (AD (-35) AI)) AQ) As) (AD (-5) Ah)) BB) (AD 17 AL)) (AD (-18) A4)) CI) AJ) B1) AH)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA Gk (AD (-37) AS)) (AD (-18) AZ)) (AD (-35) AR)) (AD (-34) AK)) AW) (AD (-18) Ae)) (AD 35 AI)) A5) Au) (AD 5 Ah)) Az) (AD (-17) AL)) (AD 18 A4)) CH) AU) B5)))) (AF (AG (AC AB (AA Ae Ac)) (AC AB (AA BL AY)))))) (AE 107 (AF (AG (AC AB (AA AI Ac)) (AC AB (AA A6 AY)))) (AE 108 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA DV BY) A8) AI) A5) AP) AM) A1) Ap) AH)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA D1 AR) AK) A6) AQ) A7) AT) AL) A9)))) (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA GE DC) Cr) Bm) CG) Bv) (AD (-6) AN)) CR) AQ) As) Av) AY)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA Fh Cd) DN) CA) CL) DO) (AD 6 AN)) CQ) A5) Au) Ax) Ac)))))))) (AE 115 (AE 112 (AE 110 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA Gh Dx) B4) BP) CR) As) Be) A3) AJ) B1)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA Gi Dy) Bh) BO) CQ) Au) Bu) A2) AU) B5) AH)))) (AE 111 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA GX Cp) Cq) BU) (AD (-18) AK)) AN) Af) Aa) BQ) As) BC) A2) AU) AV) AH)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA GY Cl) Cm) BV) (AD 18 AK)) AW) Ag) AX) BR) Au) BD) A3) AJ) AO)))) (AF (AG (AC AB (AA (AA G4 AU) AV)) (AC AB (AA (AA (AA G5 AJ) AO) AH)))))) (AE 113 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA Br Co) Cy) BU) Bw) AN) Af) Aa) BQ) Aj) BB) Ax) A2) CI) AU) AV) AH)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA Bs CV) Ch) BV) Bx) AW) Ag) AX) BR) Ai) Az) Av) A3) CH) AJ) AO)))) (AE 114 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA CX Cp) Cq) BU) (AD (-15) AK)) AN) Af) Aa) (AD 16 AI)) AQ) AP) AT) (AD (-4) AL)) A2) Ce) AU) AV) Ac)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA CY Cl) Cm) BV) (AD 15 AK)) AW) Ag) AX) (AD (-16) AI)) A5) A7) AM) Dk) A3) Cf) AJ) AO) AY)))) (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA Gb BQ) AP) BC) A2) A9) AU) AV) AH)) (AC AB (AA (AA (AA (AA (AA (AA (AA Gc BR) A7) BD) A3) Ap) AJ) AO))))))) (AE 118 (AE 116 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AD 11 A0) (AD (-54) Ad)) Dz) DP) (AD 12 AR)) Ct) Ag) EO) BM) (AD 80 AP)) ER) (AD 4 AM)) AL) (AD (-6) A4)) (AD 48 A9)) Ac)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AD (-11) A0) (AD 54 Ad)) EA) DL) (AD (-12) AR)) Cs) Af) EI) B6) (AD (-80) AP)) EQ) (AD (-4) AM)) A1) (AD 6 A4)) (AD (-48) A9)) AY)))) (AE 117 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA El Ek) Bp) AN) BL) Aa) Bg) A5) As) AM) A1) Aq) AV) Ac)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA DU (AD 3 AR)) Bn) AW) Ae) AX) B3) AQ) Au) AT) AL) A4) AO) AY)))) (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AD 52 A0) (AD 8 Ad)) (AD 39 AS)) (AD 18 AZ)) E3) Cc) BG) Ag) (AD (-2) AX)) B3) (AD (-17) AQ)) As) (AD (-4) Ah)) (AD 17 AM)) Bu) (AD (-8) A4)) (AD (-32) A9)) B1) (Ar 4))) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AD (-52) A0) (AD (-8) Ad)) (AD (-39) AS)) (AD (-18) AZ)) (AD (-8) AR)) DE) BN) Af) (AD 2 AX)) Bg) (AD 17 AQ)) Au) (AD 4 Ah)) (AD (-17) AM)) Be) (AD 8 A4)) (AD 32 A9)) B5) (Ar (-5)))))))) (AE 119 (AF (AG (AC AB (AA (AA Cn AQ) AH)) (AC AB (AA Ck A5)))) (AE 120 (AF (AG (AC AB (AA (AA Ae AJ) AY)) (AC AB (AA (AA BL AU) Ac)))) (AF (AG (AC AB (AA Gl Ap)) (AC AB (AA (AA Gs A9) AH))))))))) (AE 133 (AE 127 (AE 124 (AE 122 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA E8 (AD (-81) Ad)) (AD (-47) AS)) (AD (-23) AZ)) (AD (-49) AR)) (AD (-52) AK)) (AD 5 AN)) (AD (-45) AX)) (AD 65 AI)) (AD (-50) AQ)) (AD 156 AP)) FK) (AD 50 AM)) (AD (-49) AL)) (AD (-6) A4)) (AD 56 A9)) (AD 15 AJ)) (AD 25 AO)) (Ar 28))) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA Dt (AD 81 Ad)) (AD 47 AS)) (AD 23 AZ)) (AD 49 AR)) (AD 52 AK)) (AD (-5) AN)) (AD 45 AX)) (AD (-65) AI)) (AD 50 AQ)) (AD (-156) AP)) (AD 10 Ah)) (AD (-50) AM)) (AD 49 AL)) (AD 6 A4)) (AD (-56) A9)) (AD (-15) AJ)) (AD (-25) AO)) (Ar (-29)))))) (AE 123 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AD (-18) A0) (AD (-48) Ad)) By) Bk) CM) Ci) Ck) (AD 12 Ae)) (AD (-23) AX)) (AD 10 AI)) (AD (-23) AQ)) (AD 78 AP)) FK) (AD 23 AM)) (AD (-12) AL)) (AD (-17) A4)) (AD 32 A9)) (AD 7 AJ)) (AD 12 AO)) (Ar 13))) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AD 18 A0) (AD 48 Ad)) Bl) Bi) CN) Cj) Cn) (AD (-12) Ae)) (AD 23 AX)) (AD (-10) AI)) (AD 23 AQ)) (AD (-78) AP)) (AD 10 Ah)) (AD (-23) AM)) (AD 12 AL)) (AD 17 A4)) (AD (-32) A9)) (AD (-7) AJ)) (AD (-12) AO)) (Ar (-14)))))) (AF (AG (AC AB (AA Al A9)) (AC AB (AA (AA An Ap) AH)))))) (AE 125 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA Dw Co) Cy) BU) Bw) AN) Af) Aa) BQ) Ai) Az) BC) A2) CH) AU) AV) AH)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA EE CV) Ch) BV) Bx) AW) Ag) AX) BR) Aj) BB) BD) A3) CI) AJ) AO)))) (AE 126 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA FG C2) DN) CA) Em) Ci) AN) BO) Aa) CQ) A5) AP) AM) Ax) Ap) AV) AH)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA FI C8) Cr) Bm) (AD 7 AR)) Cj) AW) BP) AX) CR) AQ) A7) AT) Av) A9) AO)))) (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA Dt C2) DQ) CB) Cu) De) Bh) (AD (-4) Ae)) Aa) EI) AQ) AP) AT) Ax) A4) Ce) B1) Ac)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA E8 C8) DR) CC) Cv) DD) B4) (AD 4 Ae)) AX) EO) A5) A7) AM) Av) Aq) Cf) B5) AY))))))) (AE 130 (AE 128 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA CE B9) AZ) Bn) B4) An) AQ) AP) AT) Av) A9)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA CF B2) Ao) Bp) Bh) Al) A5) A7) AM) Ax) Ap) AH)))) (AE 129 (AF (AG (AC AB (AA (AA (AA Ei AM) Ap) AH)) (AC AB (AA (AA Ej AT) A9)))) (AF (AG (AC AB (AA (AA CM BF) AH)) (AC AB (AA CN BJ)))))) (AE 131 (AF (AG (AC AB Ad) (AC AB (AA Bt AH)))) (AE 132 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA Gt BQ) Ai) As) BC) A2) BW) AU) AV) Ac)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA Gu BR) Aj) Au) BD) A3) BX) AJ) AO) AY)))) (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA D5 Bt) By) Bk) CO) Cj) AW) BP) CZ) AP) Av) A3) AH)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA Ev Bl) Bi) CP) Ci) AN) BO) CD) A7) Ax) A2)))))))) (AE 139 (AE 136 (AE 134 (AF (AG (AC AB (AA (AA DZ BJ) AH)) (AC AB (AA D0 BF)))) (AE 135 (AF (AG (AC AB (AA (AA (AA Ca BJ) AP) AH)) (AC AB (AA (AA C9 BF) A7)))) (AF (AG (AC AB (AA (AA (AA FQ Aj) AT) Av)) (AC AB (AA (AA (AA (AA FR Ai) AM) Ax) AH)))))) (AE 137 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA Gq As) Ah) BC) A2) BW) AU) AV) AH)) (AC AB (AA (AA (AA (AA (AA (AA (AA Gr Au) Aw) BD) A3) BX) AJ) AO)))) (AE 138 (AF (AG (AC AB (AA (AA Do Bk) AL)) (AC AB (AA (AA (AA Dn Bi) A1) AH)))) (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA Bt AS) AZ) BY) A8) AN) AI) AL) AV)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA Ad Am) Ao) AR) AK) AW) A6) A1) AO) AH))))))) (AE 142 (AE 140 (AF (AG (AC AB (AA Ei Ap)) (AC AB (AA (AA Ej A9) AH)))) (AE 141 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA C9 BY) A8) AN) AI) AL) AV) AH)) (AC AB (AA (AA (AA (AA (AA (AA Ca AR) AK) AW) A6) A1) AO)))) (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA Dl (AD (-8) AS)) CA) Cu) Cs) AN) Af) AX) DS) Ah) Bu) A2) AU) AV) AY)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA D5 E2) Bm) Cv) Ct) AW) Ag) Aa) DT) Aw) Be) A3) AJ) AO) Ac)))))) (AE 144 (AE 143 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA FW (AD 6 AR)) DE) AW) BP) CR) Av) A3) AH)) (AC AB (AA (AA (AA (AA (AA (AA (AA FX (AD (-6) AR)) Cc) AN) BO) CQ) Ax) A2)))) (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA Ds (AD 9 AS)) Cg) (AD 9 AR)) (AD 9 AK)) (AD (-5) AN)) BP) E9) AQ) AP) AM) Av) (AD (-3) A4)) Ap)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA Dt Cd) (AD (-9) AS)) DM) (AD (-9) AR)) En) (AD 5 AN)) BO) (AD 9 AI)) A5) A7) AT) Ax) (AD 3 A4)) A9) AH))))) (AE 145 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA FZ Cp) CB) DF) DG) AN) Af) Aa) DH) Ai) Az) CU) A2) CH) AU) AV) AH)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA F0 Cl) CC) DI) DJ) AW) Ag) AX) DK) Aj) BB) CW) A3) CI) AJ) AO)))) (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA FT DF) DG) AN) Af) Aa) DH) BC) A2) AU) AV) AH)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA FU DI) DJ) AW) Ag) AX) DK) BD) A3) AJ) AO)))))))))) (AE 170 (AE 158 (AE 152 (AE 149 (AE 147 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA CE EB) Bk) CO) (AD 9 AK)) AW) BP) CZ) Av) A3)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA CF EC) Bi) CP) En) AN) BO) CD) Ax) A2) AH)))) (AE 148 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA Do AZ) CN) Bn) Ae) An) AL) Aq) AH)) (AC AB (AA (AA (AA (AA (AA (AA (AA Dn Ao) CM) Bp) BL) Al) A1) A4)))) (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA FS Cq) BU) Cc) AN) Af) Aa) BQ) Ai) As) Az) CU) A4) BW) AU) AV) AH)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA FV Cm) BV) DE) AW) Ag) AX) BR) Aj) Au) BB) CW) Aq) BX) AJ) AO)))))) (AE 150 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA DU (AD 3 AR)) Cw) BN) Bb) AQ) Av)) (AC AB (AA (AA (AA (AA (AA (AA (AA El Ek) C0) BG) Ba) A5) Ax) AH)))) (AE 151 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA Du Co) DM) Cu) DO) AN) Af) AX) DS) Ai) Ah) AM) ED) A2) AU) AV) AH)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA Dv CV) Cg) Cv) Bv) AW) Ag) Aa) DT) Aj) Aw) AT) D9) A3) AJ) AO)))) (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA B8 AS) AR) Cw) B4) A6) A5) AP) AM) AO)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA Bf Am) BY) C0) Bh) AI) AQ) A7) AT) AV) AH))))))) (AE 155 (AE 153 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA Dw EA) DL) (AD (-14) AR)) En) AW) Af) Aa) (AD 14 AI)) A5) AP) AM) BC) A2) AU) AH)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA EE Dz) DP) (AD 14 AR)) (AD 9 AK)) AN) Ag) AX) (AD (-14) AI)) AQ) A7) AT) BD) A3) AJ)))) (AE 154 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA B8 EB) Ch) CO) Cw) BP) CZ) Di) DX) Az) AL) A3) AJ) B1) AH)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA Bf EC) Cy) CP) C0) BO) CD) Dj) E1) BB) A1) A2) AU) B5)))) (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA FZ EA) CB) BU) De) Ck) (AD (-5) Ae)) Aa) BQ) Di) As) Az) BC) A4) AJ) (AD (-4) AO)) Ac)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA F0 Dz) CC) BV) DD) Cn) (AD 5 Ae)) AX) BR) Dj) Au) BB) BD) Aq) AU) (AD 4 AO)) AY)))))) (AE 156 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA Go BN) Bb) Aj) AT) Be) A9)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA Eb Ek) C0) BG) Ba) Ai) AM) Bu) Ap) AH)))) (AE 157 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA CF Co) DM) Cu) DO) AN) Af) AX) DS) Ah) BC) A4) BX) AU) AV) AH)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA CE CV) Cg) Cv) Bv) AW) Ag) Aa) DT) Aw) BD) Aq) BW) AJ) AO)))) (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA Bs (AD 7 AS)) Cg) (AD 7 AR)) Dx) B4) BP) (AD (-7) AI)) Ai) (AD 4 AP)) AM) Av) A3) Cf) AJ) B1)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA Br (AD (-7) AS)) DM) Em) Dy) Bh) BO) (AD 7 AI)) Aj) Dm) AT) Ax) A2) Ce) AU) B5) AH)))))))) (AE 164 (AE 161 (AE 159 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA FZ Cp) Cq) DF) DG) AN) Af) Aa) DH) Ai) Az) CU) A2) CH) AU) AV) AH)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA F0 Cl) Cm) DI) DJ) AW) Ag) AX) DK) Aj) BB) CW) A3) CI) AJ) AO)))) (AE 160 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA EZ CV) Cg) (AD 7 AR)) (AD 13 AK)) Cn) BP) (AD (-7) AI)) Aj) BB) BD) A3) Ce) AJ) B1)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AD 8 A0) Ea) Co) DM) Em) (AD (-13) AK)) Ck) BO) (AD 7 AI)) Ai) Az) BC) A2) Cf) AU) B5) AH)))) (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA EZ (AD 7 AS)) Bk) (AD 7 AR)) (AD 19 AK)) Cn) BP) (AD (-7) AI)) Aj) DX) BB) BD) A3) Ce) AJ) B1)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AD 8 A0) Ea) (AD (-7) AS)) Bi) Em) (AD (-19) AK)) Ck) BO) (AD 7 AI)) Ai) E1) Az) BC) A2) Cf) AU) B5) AH)))))) (AE 162 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AD 26 A0) (AD 13 Ad)) Cr) Bm) CO) Dx) (AD 6 AN)) CZ) (AD (-18) AQ)) (AD 11 AP)) (AD 13 AM)) (AD (-9) AL)) (AD (-3) A4)) (AD (-27) A9)) Dr) (AD (-8) AO)) C7)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AD (-26) A0) (AD (-13) Ad)) DN) CA) CP) Dy) (AD (-6) AN)) CD) (AD 18 AQ)) (AD (-11) AP)) (AD (-13) AM)) (AD 9 AL)) (AD 3 A4)) (AD 27 A9)) Dq) (AD 8 AO)) (Ar 2))))) (AE 163 (AF (AG (AC AB (AA AP AH)) (AC AB A7))) (AF (AG (AC AB (AA AM Ac)) (AC AB (AA AT AY))))))) (AE 167 (AE 165 (AF (AG (AC AB (AA (AA (AA FQ Aj) Av) AH)) (AC AB (AA (AA FR Ai) Ax)))) (AE 166 (AF (AG (AC AB (AA (AA (AA (AA (AA FO B4) An) AQ) AL) AH)) (AC AB (AA (AA FL A5) A1)))) (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA DB AZ) AR) (AD 9 AK)) AW) A6) A5) AP) AM) BW) AH)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA DY Ao) BY) En) AN) AI) AQ) A7) AT) BX)))))) (AE 168 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA DB Bk) AR) AK) AW) A6) A5) AP) AM) AH)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA DY Bi) BY) A8) AN) AI) AQ) A7) AT)))) (AE 169 (AF (AG (AC AB (AA Bn AH)) (AC AB Bp))) (AF (AG (AC AB (AA BF AH)) (AC AB BJ)))))))) (AE 182 (AE 176 (AE 173 (AE 171 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA Ec FE) Co) Cy) BU) Bw) AN) Af) Aa) BQ) Bu) A2) AU) AV) C7)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA Ef FF) CV) Ch) BV) Bx) AW) Ag) AX) BR) Be) A3) AJ) AO) (Ar 2))))) (AE 172 (AF (AG (AC AB (AA (AA (AA Do Bk) AL) AH)) (AC AB (AA (AA Dn Bi) A1)))) (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA Bz CN) BF) Ae) An) A5) AP) AM) Aq) Ap) AH)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA Bq CM) BJ) BL) Al) AQ) A7) AT) A4) A9)))))) (AE 174 (AF (AG (AC AB (AA (AA (AA Bz A5) AP) Ap)) (AC AB (AA (AA (AA (AA Bq AQ) A7) A9) AH)))) (AE 175 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA Bf EB) Bm) CO) Cw) AW) BP) CZ) A5) AP) AL) A3)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA B8 EC) CA) CP) C0) AN) BO) CD) AQ) A7) A1) A2) AH)))) (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA CE EB) Bm) CO) Cw) AW) BP) CZ) Av) A3)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA CF EC) CA) CP) C0) AN) BO) CD) Ax) A2) AH))))))) (AE 179 (AE 177 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA Dw DQ) Cy) BU) Bw) AN) Af) Aa) BQ) Ai) AP) AM) ED) A2) Cf) AU) AV) AH)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA EE DR) Ch) BV) Bx) AW) Ag) AX) BR) Aj) A7) AT) D9) A3) Ce) AJ) AO)))) (AE 178 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA CX Cp) CB) DF) DG) AN) Af) Aa) DH) Aj) BB) Bu) A2) CI) AU) AV) AH)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA CY Cl) CC) DI) DJ) AW) Ag) AX) DK) Ai) Az) Be) A3) CH) AJ) AO)))) (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA Gj (AD 37 AS)) (AD 19 AZ)) (AD 35 AR)) (AD 34 AK)) AN) (AD 18 Ae)) (AD (-35) AI)) (AD 4 AP)) (AD (-5) Ah)) BB) (AD 17 AL)) (AD (-18) A4)) CI) AJ) B1) AH)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA Gk (AD (-37) AS)) (AD (-19) AZ)) (AD (-35) AR)) (AD (-34) AK)) AW) (AD (-18) Ae)) (AD 35 AI)) Dm) (AD 5 Ah)) Az) (AD (-17) AL)) (AD 18 A4)) CH) AU) B5)))))) (AE 180 (AF (AG (AC AB (AA (AA Gl Ap) AH)) (AC AB (AA Gs A9)))) (AE 181 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA Gt BQ) A5) AM) ED) A2) BW) AU) AV) AH)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA Gu BR) AQ) AT) D9) A3) BX) AJ) AO)))) (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AD 191 A0) (AD 58 Ad)) (AD 193 AS)) (AD 99 AZ)) (AD (-16) AR)) (AD 90 AK)) BN) (AD 10 Ae)) (AD (-30) AX)) (AD 16 AI)) (AD (-142) AQ)) (AD 98 AP)) (AD (-8) Ah)) (AD 52 AM)) (AD (-35) AL)) (AD (-12) A4)) (AD (-198) A9)) (AD 14 AJ)) (AD 10 AO)) (Ar 16))) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AD (-191) A0) (AD (-58) Ad)) (AD (-193) AS)) (AD (-99) AZ)) (AD 16 AR)) (AD (-90) AK)) BG) (AD (-10) Ae)) (AD 30 AX)) (AD (-16) AI)) (AD 142 AQ)) (AD (-98) AP)) (AD 8 Ah)) (AD (-52) AM)) (AD 35 AL)) (AD 12 A4)) (AD 198 A9)) (AD (-14) AJ)) (AD (-10) AO)) (Ar (-17)))))))))) (AE 188 (AE 185 (AE 183 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA Ef (AD (-6) Ad)) Dz) Bm) (AD 12 AR)) Ct) Ag) EO) ER) BD) (AD (-6) A4)) (Ar 3))) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA Ec Dg) EA) CA) (AD (-12) AR)) Cs) Af) EI) EQ) BC) (AD 6 A4)) (Ar (-4)))))) (AE 184 (AF (AG (AC AB (AA AQ Au)) (AC AB (AA (AA A5 As) AH)))) (AF (AG (AC AB (AA (AA AQ Aw) AH)) (AC AB (AA A5 Ah)))))) (AE 186 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA C9 CN) AK) AX) An) Ap) AH)) (AC AB (AA (AA (AA (AA (AA Ca CM) A8) Aa) Al) A9)))) (AE 187 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA CX Dc) CB) BU) Bw) AN) Af) Aa) BQ) As) BB) Bu) A2) BX) AU) AV) AH)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA CY Dd) CC) BV) Bx) AW) Ag) AX) BR) Au) Az) Be) A3) BW) AJ) AO)))) (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA CX EA) CB) Ed) (AD (-13) AK)) AN) Af) Ee) Ah) AT) (AD (-4) AL)) A2) A9) AU) AV) AH)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA CY Dz) CC) Eg) (AD 13 AK)) AW) Ag) Eh) Aw) AM) Dk) A3) Ap) AJ) AO))))))) (AE 191 (AE 189 (AF (AG (AC AB (AA (AA (AA (AA A0 Ai) AP) Ah) Ap)) (AC AB (AA (AA (AA (AA (AA BZ Aj) A7) Aw) A9) AH)))) (AE 190 (AF (AG (AC AB (AA A0 CK)) (AC AB (AA (AA BZ Cb) AH)))) (AF (AG (AC AB (AA (AA (AA G6 AQ) AT) AL)) (AC AB (AA (AA (AA (AA G7 A5) AM) A1) AH)))))) (AE 193 (AE 192 (AF (AG (AC AB (AA (AA (AA (AA (AA BY AK) AW) Aa) AI) AH)) (AC AB (AA G1 A6)))) (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AD 171 A0) (AD 83 Ad)) (AD (-125) AS)) (AD (-62) AZ)) (AD (-126) AR)) (AD (-126) AK)) (AD 214 AN)) (AD 24 Ae)) (AD 126 AI)) (AD 27 AP)) ER) (AD 34 AL)) (AD (-35) A4)) (AD 111 AJ)) (AD (-206) AO)) (Ar (-5)))) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AD (-171) A0) (AD (-83) Ad)) (AD 125 AS)) (AD 62 AZ)) (AD 126 AR)) (AD 126 AK)) (AD (-214) AN)) (AD (-24) Ae)) (AD (-126) AI)) (AD (-27) AP)) EQ) (AD (-34) AL)) (AD 35 A4)) (AD (-111) AJ)) (AD 206 AO)) (Ar 4)))))) (AE 194 (AF (AG (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA Gd Cu) Cs) AN) Af) AX) DS) Ah) BC) A2) AU) AV)) (AC AB (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (AA Ge Cv) Ct) AW) Ag) Aa) DT) Aw) BD) A3) AJ) AO) AH)))) (AF (AG (AC AB (AA (AA FM B3) AL)) (AC AB (AA (AA (AA FN Bg) A1) AH))))))))))))
private abbrev KA:=ugQ.Proof.step
private abbrev BE:=ugQ.Proof.c
private abbrev KM:=KA 18
private abbrev Kz:=KA 20
private abbrev Lm:=KA 14
private abbrev lld:=BE 132230
private abbrev Mw:=KA 19
private abbrev NK:=KA 16
private abbrev Nv:=KA 21
private abbrev llj:=BE 132231
private abbrev llp:=BE 263048
private def Zu:=BE 533641 0x4014096511c1021a0
private def ddb:=BE 664714 0x330c10198010513d58060
private def ddc:=BE 529294 0x1e3e1200f1fc72289c250070
private def ddd:=BE 795278 0x185ee0b8bc0369d33514d26190cd9
private def dde:=KA 28 ddc ddd
private def ddf:=BE 795280 0x667b82e3f403c01f9d2fa3b82e17419
private def V6:=KA 33 (BE 533388 0x5564081695096a2a0813) (BE 132229 0x1362481)
private def ddh:=BE 660366 0x70b8ec2e00e8ed4cd24541f221
private def ddi:=BE 795534 0x2e8bcc75902076931a442a07c441
private def ddj:=BE 1069966 0x1d0b815f24c004105f5f318804d69a14d9f3
private def ddk:=BE 263303 0x136002451b1
private def ddl:=BE 795280 0x4f705c7e807803f3a5ee27a3c2e17419
private def ddm:=KA 43 (BE 803727 0x76313533f0f27314664425990c0c073) (llj 0x60e0514d1)
private def ddn:=BE 799630 0x5704c30562bbe58593738329806db1
private def ddo:=BE 799377 0xce50c232ba071d62d3778ced06de59
private def ddp:=BE 799376 0x2394308c8f71d62d3770cac06de59
private def ddq:=Kz (Lm ddn ddo) (Lm ddn ddp)
private def ddr:=BE 799377 0xce50c232ba071d62d3770cac06e019
private def dds:=Kz (Lm ddn ddr) (Lm ddn ddp)
private def ddt:=BE 1475220 0x34f8661ec1a78d3e0b81c3ce97d3992ff06c3e09b105c500bf3ce01c379
private def ddu:=BE 1471123 0x1a7c663d834f1a7c2e0e11cfafae64bfc362f89770b810705fe48379
private def ddv:=Mw (Nv ddq dds) (Nv ddt ddu)
private def ddw:=KA 28 (BE 799631 0x185f044405e2fec309b8c182f9e06dc1) (BE 795279 0x30bdc1717806d3a662114d261908d9)
private def ddx:=BE 132485 0x37009148
private def ddy:=BE 132487 0x360090e1066
private def ddz:=BE 132487 0x21cc02451a1
private def ddA:=Nv (BE 799377 0x27ac171fa07003d96978c4145221718e59) (BE 795281 0x9ee0b8fd00f007e74bcc627a3c2e6419)
private def ddB:=BE 529544 0x58805904a711160
private def ddC:=BE 934798 0x200e767020e066843c64dc4bd0849cf2f0
private def ddD:=lld 0x104de800861
private def ddE:=BE 131973 0x41475016
private def ddF:=BE 529295 0x87bc0007719861104d0650
private def ddG:=lld 0x105be800861
private def ddH:=lld 0x1049e0348a8
private def ddI:=lld 0x1053e02cca8
private def ddJ:=BE 132739 0x19828f
private def ddK:=BE 132486 0xf070020c1
private def ddL:=BE 263559 0xe9e800d8c208
private def ddM:=BE 132742 0x34a80a00181
private def ddN:=BE 1471123 0x56033b4fa25e1c787c0724fe0af803c508e4c5d16050ac5038ac89fda63f8
private def ddO:=BE 132744 0xf16c0090a0a1c1
private def ddP:=lld 0x3c0494d1
private def ddQ:=BE 132994 0x7eaa
private def ddR:=BE 131973 0x43f73301
private def ddS:=BE 529038 0x1780071e01b125d140a161
private def ddT:=KA 28 (BE 656268 0x1858f8600078fe3104503e01) ddd
private theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c Xo):False:=
 ugQ.WO c Xo (KA 26 (Kz (Nv (Lm Zu (BE 799630 0xb86603ab1607c80924c8e1c3970)) (Lm Zu (BE 799629 0x170cc07562c0fa8e4b8e1c40f0))) (Lm Zu (NK (BE 799630 0x2e1a7302c97901249b05c171c4050) (NK (BE 664461 0x585330525c8129341630cb0) (BE 1335953 0x2ce768333801e214d2574411040c185095845c9c140d02bc))))) (KA 15 (KA 27 (Kz (Nv (Lm ddb (BE 934798 0x2bc38582ba202f881628e8837617940d0)) (Lm ddb (BE 926605 0x27c602e13d405f301728ef5ec180f8))) (Lm ddb (NK (BE 934798 0x2bc38582bb2f64021628e8837617940d0) (NK (BE 664464 0xf84103de60008e18812a471010) (BE 1471123 0x13fe6302ce27fa2cf7003c706c1d93471d91c3314164e9ee100c004cc))))) (NK (Lm dde (KA 29 (Kz (Nv (BE 799376 0x867ac171fa07003d9697d1d60b85ce59) ddf) V6) (Nv (KA 28 (Kz (BE 1061775 0x3a0be21e0be181dc3fc80e6372d0ae07f38b1) ddh) (KA 34 (Kz (BE 799633 0xebc38b02e0f901d5937202c9320d83638b1) (KA 35 (BE 938896 0x5b2c82110b93cc22d26b2109f350d0681e271) (lld 0x21802888))) (KA 36 (KA 37 (Kz (BE 1065871 0x2fa2fce1e7930b07f900731b9342b81fc7131) ddi) (KA 38 (Kz (BE 799631 0x14387603c401107c80ea04da215673) ddj) ddk)) (KA 37 (Kz (BE 1065871 0x2f8312fce1e7930b07f900731b9342b81fc73) (BE 795534 0x2e012f31d64081da4c6910a81f13)) (Kz (BE 799633 0x70631b8b02e0f901d5899044059400073) (BE 934800 0x5838c8047702f05ebcc45c4ac488855a4040f3)))))) (Kz ddl (KA 28 ddh (KA 36 (KA 34 ddm (KA 38 (KA 37 (BE 795533 0x102e212731d69076931b8a81b13) ddj) ddk)) (KA 34 (BE 938896 0x38ad56470b85c9e6113935908559a868340f3) (KA 44 (BE 529295 0x2013ecb20285aa86118550013) (BE 132229 0x1733126))))))))) (NK ddv (Lm ddw (KA 45 (KA 47 (KA 48 (KA 49 (BE 1200786 0x592e14027b7f13e39e0c017e213c1855de0ae4181342acdad1) ddx) ddy) ddz) (KA 36 (Kz ddA (KA 51 (KA 52 (BE 529038 0x880beb40a2e802e4ba314099) (BE 132485 0x262190c6)) (BE 131974 0x411760132))) (BE 1205137 0x4a011dbf3381de1cf01ab86182ae170703090187c05586c4a2))))))) (KA 15 (Nv (KA 27 (Lm ddB (KA 53 (Kz (KA 30 (KA 54 (KA 55 (KA 56 (KM ddC (KM (KA 57 (BE 934544 0x400601bc9d705e6911e00bb92d0547b0bd68) ddD) (KA 58 (BE 799375 0x1303dd0030642681d1399c8092013eb8) (BE 131973 0x50127d56)))) ddE) (KA 59 (KA 60 (KA 61 (Mw (KA 62 (KM ddF (KM (KA 57 (KA 63 (BE 934801 0xa2e6603bdecd0208122b060674320beb34c87895b) (BE 263302 0x2228093cc4e1)) ddD) (KA 64 (BE 664464 0xc705601be7ac12c305405d4e40c73) ddG))) ddH) (KA 65 (KM (BE 803729 0x104a600c7970c2c2cad89610b325e7030ab17270) (KM (KA 57 (BE 1069969 0x3e7d01ae8f970478479303bc23c20ee51f5af24d07125f281) ddD) (KA 66 (KA 67 (BE 1336213 0x54c3806acc8282002dc54d2a60fe84061032e49db2a60648d0410aa61009d191) ddI) (BE 263813 0x4405241081)))) (lld 0x1057e350061))) (BE 132739 0x10160f)) ddJ) (llj 0x260024f38045))) (KA 68 (KA 56 (KA 69 (KA 70 (KM ddC (KM (KA 71 (BE 668303 0x702befba039690e587efd639e59) (BE 132741 0x6d0028208)) (KA 72 (KA 73 (KA 74 (KA 67 (Mw (KA 46 (BE 1208977 0x9e01584009c98097bd4f0fc8913c1f314013ea09aafd32a790a178) ddK) (BE 1479570 0xae0035c780572300e7f1963c2ce23104870b31e0a239805963f92c963c4b20db0)) ddI) (BE 132740 0x820d41b)) (BE 263051 0x8080053c011ec10040d)) (BE 263050 0x9001063ea200405)))) (BE 132488 0xbdb0461c0085)) (BE 132232 0x415784c700842)) ddE) (KA 56 (KA 55 (BE 1204883 0x1a019ec0318ea33383bc32c0c0a011912524516d818e01a6702925c) (KA 75 (Mw (KM (BE 1208979 0xf403356031e74efa9c7720c1137c6247400f71d5e3ef019a45380a658) (KM (KA 76 (BE 934546 0x1200fd812e5e013705e17de0bc2441cb857afd2147c91) (lld 0x106de258061)) (KA 46 (KA 77 (KA 78 (BE 799633 0x20024073b00ffd001105c90e07e21260bac288f3) (BE 263559 0xd9e800b8c288)) (BE 263559 0xd5e801214361)) ddK))) (KA 79 (KM (BE 1344148 0x1b806706031c6f009a78ef1de03c2305de42f10fc9853cf79931b1c0f2b685cc78) (KM (KA 81 (KA 57 (BE 934800 0x1402fc400067a3cb04708e441dc23cb12f05eb5ce117b) ddD) (lld 0x1077e292671)) (KA 82 (KA 83 (KA 36 (KA 84 (KA 85 (KA 86 (KA 87 (KA 88 (BE 799634 0x30603de11010f55a302e0ba3e38b262c0fa8e4973) (BE 131973 0x48287300)) (lld 0x110020fb071)) (llj 0x200042f58e10)) (lld 0x107fe258061)) (BE 132742 0x37911000105)) (KA 89 (KA 29 (BE 934802 0x2b380cf027010e2ae0a6604e0bd2782f056ec48c5943cf3) (KA 90 (KA 91 (BE 1205141 0x15e4b523c124280b78004fbac41c2bc20e03155c28e6135c3d08caab0181a6af3) (BE 2552724 0x1221f8002e0776d86cd7d006b02afb07d478b810d214392f2906409470c6ba712ee80495ff47eeac9bed38f05e3215c30c1ee0b997b)) (BE 2118549 0x198a035e03d011e0433a010300193203a54114501fcb00103fd804f9887cab888028df40018008b191e86b))) (lld 0x1069fe1c535))) (BE 132488 0xf7b0058c4808)) ddL))) (BE 131977 0x41af06b382aa))) (BE 263560 0x4db1e800d8c208))) ddE))) (KA 36 (KA 93 (KA 60 (KA 61 (KM ddF (KM (KA 94 (BE 529546 0x40e7cf0b1003942394523) (BE 398216 0x81070127a94a09c9)) (KA 95 (BE 664210 0x4a03f803da8f5058ac8007a61a8d16408) ddM))) (BE 132739 0x10160f)) ddJ) (BE 132742 0x3c120e00105)) (KA 56 (KA 96 (BE 1069970 0x2813f191c043ad724b7360448c8044aa2135bce80824b24d0) (BE 132741 0x7b1204a82)) ddE))) (Mw (BE 795533 0x19803032c78d3132e790879430) ddN)) (KA 91 (Mw (BE 1922 0x2393) (KA 92 (KA 97 (KA 56 (KA 30 (KA 98 (Kz (KA 99 (KA 100 (KA 101 (KA 102 (KM (BE 1332115 0x2c84c41c7045c69819e57dc8053843a10e8c85455f834f0afba844b19409a48d8) (KM (KA 76 (BE 1069713 0x26027800672f804de0be17e4f85f0a8a1e4964d47d2af929) (lld 0x106de258061)) (KA 103 (KA 104 (KA 105 (KA 106 (BE 1201040 0x9e89f09dc9f0778381049f04fd1dd10289070c1ac360f0) (KA 46 (BE 1467285 0x338841f1701b0860053d91d832e66605799a855d00007887c3f054b635294fd5178001505700b) ddK)) (BE 1340308 0x4fc0b08a4600581802ce6405b917bac0b3cbe62469814754c48307e2ec4784b0)) (BE 263051 0x1804ae91f40300180)) (lld 0x109be034c88)))) (llp 0x3108fc06d90aa)) (lld 0x1304ff0a005)) (BE 131977 0x20bbc0df02ba51e)) (BE 132740 0xdabc102)) (BE 1411 0x2413)) (BE 132744 0xd96c0068412008)) (KA 46 (KM (BE 1201042 0x14b220b3822e55819eafaa2c19a260a290854957011ea15009d7e042258) (KM (Kz (KA 57 (BE 938898 0x28bb021e70180cf5349150208d89c2aaa1a81ca34a3ad3261) ddD) (BE 934801 0x2fa7e08b900cf5f52e7414c18a81b953d14377652d7b9d1)) (BE 1069972 0x49a6f045ca013ee01fd7e863303b8398082c96b20b8085ee0208357f261))) ddK)) ddE) (KA 107 (Kz (KM (BE 1335955 0xf8dc0ff66e323b066d1c0867039e70a6069d088160e007ce0b237c) (KM (KA 81 (KA 108 (KA 109 (BE 529289 0x1051eb201d4475193) (lld 0x10053fd9405)) (BE 132742 0x2d3e0424181)) (lld 0x1077e292671)) (KA 110 (KA 111 (KA 112 (KA 60 (KA 113 (KA 42 (BE 1065874 0x144c10f9bc0871284284783130239b314825872d2830b4b0b0) (KA 64 (KA 114 (KA 41 (KA 115 (KA 116 (KA 62 (BE 2012053 0xa0e00408f1017fb62234d2724808f4b4f01480438f178324f05f81b908a0f89fa83c5e4c93d466f82fc1f641050afb7b) ddH) (BE 132495 0x2251b54e084064080060043)) (BE 1193610 0x8ca1f59920101f1d80600011fc4a0c0)) (KA 117 (KA 30 (KA 118 (KA 45 (KA 119 (BE 1610645 0x12bc2cce8a02103282171d9106c05ff2a250268043706b0598abbce84ce8a6ce543906b0331a397b) (KA 120 (BE 1475733 0x10e05f283818791b9b539b451ff6e6497022f823380d81a83ee1551bf84d5caebc06c13e290f3) (BE 131976 0x213b80bf420105))) (KA 121 (KA 122 (KA 123 (BE 1877141 0xe78012391a0178e11180ad032fe09ca70a1e8811f22fa06774101070412aaa27be4cad189877295ba080805f09400f3) (BE 1340309 0x13d099b714e085cd809f16041c16701c0c0a718670c1d8771481084070a807c567b)) (lld 0x10402cf8f47)) (BE 1188752 0x1362017fe7c0af02c08f18c166022cca5e827a80090be12))) (BE 1209237 0x6a64c25813033ec8047a7e038087e60ad80e4ac54773c2085f1041d280e038bf9430)) (BE 2016661 0x1b0ed1c573b3a12db6cf0d989160270474946cfe5b4700883c010e033107dea1adf82662e09df056abc010e03158570ae3)) (BE 926608 0x8d5c03b85831e8e0dc0874446149989400484d6c8))) (BE 132743 0x1c730012143c0)) ddG)) (llp 0x350a3c05d948b)) ddJ) (BE 263303 0x856f005cc3448)) (llj 0x2157c0929611)) ddO))) (KA 65 (KA 56 (KA 124 (KM (BE 1475475 0x8f09f022eec039de5c0284f81e590f0150af0af0ed527f22e02a145603ccafd12f8) (KM (BE 529038 0x1040d681401f2404ba281591) (KA 113 (KA 125 (KA 126 (KA 127 (KA 46 (KA 62 (BE 938644 0x12004407be803f40097f5d1d012b141e004e62826bd4081af230) ddH) ddK) (BE 263815 0xfd6e8208000301)) (llj 0x20b058f2fa50)) (BE 398986 0x14b2fa8048187828270bc0)) (llp 0x350a3c05d948b)))) (llp 0x218b80da1a42e)) ddE) (lld 0x1057e350061))) (lld 0x1904ff38045))) (BE 1475218 0x147c6f03fe1bdb3086e9383626de017db1a64ec1b0c3509c4f236f63c0f8))) (KA 29 (KA 32 (KA 129 (BE 1340050 0x36812f9c0976c03396f7184ae19f04804e61cda071fae090903626dd5c2f8) (BE 132994 0xe020)) (BE 132483 0x221d5)) (KA 130 (KA 45 (KA 131 (KA 132 (KM (BE 394376 0x43c18b56415838) (KM (KA 133 (BE 1200786 0x5814e7025c602fb4b3e89e1de3c0c115d1116e00fb7c18da13df9) (BE 132487 0x109ff1cf28b101)) (KA 67 (BE 1205141 0x1c05027ef80bf24c06f140679be89f1f80602190ee7029c262505aa03040a715c230) ddI))) (BE 131974 0x241338147505)) (BE 131978 0x2157c07fb06a518d)) (KA 134 (KA 135 (KA 136 (KM (BE 263304 0x1a7c1c11558418) (KM (BE 1340051 0xa82bf055f7041e783be1df038aeaa802e842bf2685837481c7055fcda259) (BE 1340053 0x3b8760b382afb816ed004f260b3877c0e162ee007bb4d1c440e09f640e081cb3d402a8))) (BE 131978 0x4357b06b418aa)) (BE 132995 0xe90d0f)) (BE 132996 0xd0072705))) (BE 1204883 0x2604dbe04b920339bece0ef3f018100232bc4c88319030a024ce05318)))))) (NK (Kz (Lm dde (BE 799376 0x4f582e3f40e007b2d2f60a2910b85ce59)) (KA 28 (Lm ddc (BE 529040 0x3cd8701a6e801e74a4e2600a8)) (Lm ddd (KA 71 (KA 34 (BE 934800 0x1e049ed6cfc0bd7988f9359109b2560d41a8f171) (KA 37 (BE 664464 0x4087e5b56906d270a58c06a410441) (BE 934544 0x3c087b52013f82fbc00f13e4ac92226e4083cb9))) (BE 132741 0x6d0028208))))) (NK (Mw ddq ddt) (Lm (KA 138 (BE 660367 0x20dddf0081a1fd192e0109c8a0b14) (lld 0x10dfe168c91)) (KA 140 (KA 49 (BE 1204882 0x1782d64f815d5f89f1cf03005dc5386c1eeb82b903070f4064a129) ddx) (BE 132229 0x871f0b466)))))) (KA 27 (Lm ddB (KA 53 (KA 92 (Kz (KA 55 (KA 142 (BE 799628 0x7031ec10bb02e0b901d58f38f40f0) (BE 132996 0xd62a0506)) (KA 143 (KA 144 (Mw (KM (BE 934544 0x10e093f01dec2388e902f4def16a3df1ef23c44bc) (KM (KA 145 (KA 80 (KA 146 (KA 147 (BE 795280 0x3283ae7d815343cc29111617a6c2c01e9) (BE 132996 0x80350b50)) (BE 132229 0x87cf41481)) (BE 132740 0xb0d0001)) (BE 132486 0x42cffd009148)) (KA 82 (KA 148 (KA 36 (KA 40 (KA 80 (BE 799629 0x813fe78023975c2880e0d8cb8e42b0) (BE 132740 0xb0d0001)) ddP) (BE 1069970 0x6600181e7b016f780473f90810c3cbe1f035a28606a07f553595)) (BE 131977 0x43d702ba482d)) ddL))) (KM (BE 938640 0xf8126f01be3d5847842e769e16a3d78f791e11b8) (KM (KA 149 (KA 150 (KA 151 (KA 152 (KA 40 (KA 153 (KA 154 (KA 49 (BE 1204881 0x791c0ef47c15718047d807e578a7a3043c3c00f9d661efbbf63067c12) ddx) (BE 398472 0x1c2086073e043fb022e)) (BE 263051 0xb01c7021f5801d28252)) ddP) (lld 0x1087df024a8)) (BE 132233 0x44177c07fc2000385)) (BE 132487 0x10c1fec0164108)) (BE 132998 0xdd0122020806)) (KA 155 (KA 91 (KA 156 (KA 95 (KA 157 (BE 1065619 0x1163c02f302fc9200f27841f419c3ba81d2265e280669830d2b00f80) (BE 263051 0x83de046eb006232ea20)) ddM) (BE 132488 0x4337fb005903808)) (KA 158 (KA 159 (KA 160 (KA 40 (KA 161 (KA 64 (BE 1746321 0x3b803983cf1a2b019ffcb03176a7b5d793f1b0104f1179e01dc0629c46384433811ff168fe8) ddG) (BE 795531 0x84042e4417085caea642022891d)) ddP) (BE 263047 0x110fd52908d5)) (BE 263558 0x869fdc4b0810c)) (BE 263559 0x4337de800d88288))) (BE 132998 0xe30122020806))))) (llp 0x10b1d03bc06d14ba)) (BE 131975 0x43ef122b22))) (Mw (BE 803725 0x8207765038e40d107cf0912911050) ddN)) (NK (Kz (BE 795535 0x7c2077e30c0fa007b4712e909740430) (BE 664462 0x6081df08207bcc144b404b31010)) (NK (Mw (Kz (BE 799377 0x5e1038e50c2380e3a259267245b9a019) (BE 664208 0x7840e32084401f8d05249905b2729)) (BE 1335954 0x28f04db6033cff2b02dc4fe9e02243e3508709bc68d261e25003da029d)) (BE 1205137 0x77840eef99c0ef21a9c7d8760481c17680c220748a05c1b0)))) (KA 162 (KA 163 (Kz (KA 164 (KA 165 (Mw (BE 1073808 0x3f089f7298ec3e441383c0134d3fec3a38fd08070b8) (KA 166 (KM (BE 799629 0x1f4bc4375e581740389f6c97a8f40f0) (KM (KA 39 (KA 167 (KA 40 (BE 1471123 0x1323961f3ba09805e4fee6069a13f85d09f803c9911152beacd0b8b2090e5a618) ddP) (BE 132229 0x88497dc85)) (llj 0x7402b14d1)) (KA 40 (BE 1475219 0x1d05621f38300cfbcc2842b0efc1f5de074013b92b3e021d8b07c3182b18e4b38) ddP))) (BE 131974 0x4047fbe45))) (BE 131458 0x4149)) (BE 133251 0x401260f)) (Mw (BE 795536 0x4084375e702ec78ce0c99a9e502e479430) (KA 128 (KM (BE 1201040 0x3a0b386ce9019eef913c1de4604240d74d6756781a28060438) (KM (BE 1335956 0x4010fbef45387dd0c140af82bc757c2b4ddc40de7031c037695f7c148) (BE 1204885 0xa045ea0c9b2eea1433b018281ce15e34a006a83c40f96064d14e743148))) (BE 132998 0x22ee0a000301)))) (KA 45 (KA 36 (KA 168 (KA 169 (Kz (KA 42 (Mw (BE 1340561 0x1b28dbf16f1c604ae067c048b398c386d00e0fd701204806c35c0be0) (KA 141 (KA 40 (BE 938896 0x40c5d1cf0f0011ce5f057011685560082ffc0408a90) ddP) (BE 263304 0x21cfc0282441531))) ddQ) (Mw (BE 660366 0x86eb9816c714896053910e410) (KA 42 (KA 110 (KA 170 (BE 1335954 0x1703bd1043cd3810c4687f444e1e43045c02e2c422646b26878550645b958) (BE 263304 0x2217fa0090d1056)) ddO) ddQ))) (BE 131458 0x4151)) (BE 132995 0xfa1715)) (KA 168 (KA 171 (KA 169 (KA 42 (Mw (BE 1070225 0xb0367a945756aa603b81dc022e9ba02c8083a300816051120) (BE 1336466 0x83af9ca2ceba284f81df03be068877af601de0e8120d9f0341300e24a0)) ddQ) (BE 131458 0x4151)) (BE 132997 0xfd08190306)) (BE 132995 0xfa1715))) (KA 55 (BE 1204881 0x2706afb2480df383bc3bc0c08011f63b567818ec128a01821c) (KA 56 (KA 134 (KA 172 (KA 173 (KM (BE 1188753 0x59c34f19d046067bbe44f0779c011489acd6718616b8d01524b8) (KM (KA 137 (KA 174 (Kz (KA 175 (BE 799884 0x707075f6ac023ebc580b90072b171478) (BE 131973 0x45175301)) (Mw (BE 1204882 0xbc093f51ee1ab4cd8018a2a5e0419583d1e204abd54804c8306218) (BE 799631 0x7024fcb826f6015e008f5e5817480f8e8c8fa8f0fb))) (lld 0x1a090f29842)) ddR) (KA 176 (KA 177 (KA 178 (KA 29 (Mw (BE 1741716 0x1a30117c14f2b1c2c71a7407f7c9874085b06178198560495f6451f487cc0f272630ab8c0cd6e60f30) (KA 179 (KA 180 (KA 181 (KA 182 (KA 183 (BE 1475475 0x97c10091f847f43e019c87c43fbf227f05fe04805c6fc137e7fa4ff81204f3671450) (BE 1876628 0x68bc6580060f67886c78b80fc42ca49fe3cbe245f0e807b923be21e7b702633d6edf7b4f0e81eb802f188)) (BE 529798 0x12223ffb0e0bf040)) (BE 1188755 0x2149292c47f0560ae0770008e4772919024036b24004c532e18)) (BE 131975 0x44d706a55a)) (BE 132486 0x442fcf2c4185))) (KA 184 (Mw (BE 795539 0x36c1326097e09bc00ae4407fcc0220b9049d8303eaa9d31) (KA 185 (KA 139 (KA 186 (BE 1340564 0x6f077427024fbe0a5eed470409f83014703be01c0383dc0dc92c2b3c4ef86e700e0ee56e0) (BE 131978 0x44e7b05b518aa)) (lld 0x10dbeb50061)) (llj 0x20135eb19862))) (KA 187 (KA 119 (Mw (BE 1606804 0x64790f2191e6a40abce1e0fbf3043137ca011f33388d894c188139788f8c1c279b05b0eedc14cc62f0) (BE 1336467 0x9f926b9c0d3c7783efed4e008f9df29c2b80e08ef1ec7d8670f6090e0b95700af0)) (KA 31 (Mw (BE 1340563 0x18dd7c097cf826fb05136910c70db1630670090070b30812ff0c9041b0125461) (KA 188 (BE 1475732 0x2b83ec0d3d0c137e0140ad0b0cc8489cbec1de02700f85dc2a233b0cd84a1c299c09ca6e1) (llj 0x27135eb50061))) (Mw (BE 1885075 0x237008e20e0bbe898604bedac13796301b880bf95b15a1470f0c2312fb1f631c8932ef1513e516c341fe8351) (BE 1340308 0x1574fc0c7e500eea40fbca018f007a21ab095c1c04c3ac6a9b51ca2654749071278671)))) (BE 132233 0x904d78c0548462)))) (BE 263052 0x1057c0dbd23e806006a20)) (llp 0x10f3d03bc05d94ba)) (llp 0x29127c06514ba)))) (BE 132486 0x520ebf6c6105)) (BE 132232 0x64243ca100405)) (BE 132996 0xd0072705)) ddE)))) (BE 1467025 0x9dc367a80cebae1a03bc2eb4b0d002eca21b4b0c88a30b227740471c)))) (NK (KA 29 (Kz (Lm ddS ddf) (Lm ddS V6)) (Kz (Lm ddT ddl) (Lm ddT (KA 28 ddh (KA 36 (KA 34 ddm (KA 37 ddi (KA 189 (BE 799628 0x509ae5c04769cc0b12e804924b881) (BE 803726 0x9097fe00fe4cc1f87e9cc04c7ca83ec7181)))) (KA 44 (BE 529294 0x2021d64050b5512cc2a6050513) (BE 132229 0x1733126))))))) (NK (Mw dds ddu) (KA 29 (KA 137 (BE 1201041 0xa835fe0b7e44f077873c0d7863055c306cf030b0156365a1) ddR) (KA 140 (Lm (BE 529038 0x8386f40a3c03624b42681421) (KA 190 (KA 48 (KA 40 (BE 1201298 0x54237ee712f1bf1400b1073c06588bc018157113c2e101806302ac364) ddP) ddy) (BE 132228 0x4507b1a2))) (BE 132229 0x871f0b466))))))) (KA 27 (BE 1200783 0x3be89e1de8c01b721dc1dc49b3c1898ea50b8d8) (NK (Lm dde (KA 50 (Kz (Nv (BE 799376 0x8816e7ac171fa07003d9697b0518b85ce59) (BE 795280 0x7816e7b82e3f403c01f9d2f713e2e17419)) (BE 529039 0x405b5a0517400f125a138a1491)) (Nv (KA 28 (BE 1336209 0x30c0af4fe31784ee2706ce33f80d4b7810d312de0df80c49228251) (KA 191 (KA 49 (KA 192 (Kz (BE 2178 0xaa14) (KA 37 (KA 34 (BE 2266003 0xaf08ee4c4f80ee383bd163de1b3de01e2484fb040cc0fc7fe2f1fd9040cc5b59601e061ed837db41bcda0909f224679) (BE 795533 0x182017cba2fb5a41da4c6e1a24441)) (BE 935055 0xf5db3c05e5e311d80ec44136320e0703c2e1))) (BE 1328015 0x2051f14ee2a809e01610569800960002781ba06e930b1)) ddx) (BE 799376 0x3851f3d60b8fd0009b2d2f60a2910b85ce59))) (Kz ddl (KA 28 (BE 664462 0xc057ae3b0b801d1da4cd221a34441) (KA 36 (KA 193 (KA 34 (BE 934800 0x1e139dc6d6cfc0bd7988f9359109b2560d41a8f3) (KA 37 (BE 795534 0x108ef80672e012fb5a41da4c695068913) (BE 935054 0x3c23bd196070f27c05e5e310f84d4841369e3))) (lld 0x114fe0510d1)) (KA 194 (BE 529293 0x10a6eb20285aa896a26050513) (BE 132485 0x113bf4c6008)))))))) (NK ddv (Lm ddw (KA 45 (KA 47 (KA 48 (KA 40 (BE 1201042 0x1705368033b7e50058873c0d785e0182ae7816581809a0ab1b4) ddP) ddy) ddz) (Kz ddA (KA 29 (KA 137 (BE 529295 0x416f803f8564050b530896a28a013) ddR) (KA 137 (KA 190 (BE 529296 0x40d3c16fc047ac80a16aa259854c0a013) (BE 132228 0x4507b1a2)) ddR))))))))))) h (by decide+kernel)
theorem OcC {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw OR:ℤ}
 (KY:Cell .ea zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw)
 (AAo:AHb .ea zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (tr:ulQ ze zy zF zg Ki KQ LO zP zd False)
 (Bhd:OR=0∨(OR=1∧ze=1∧zi=0∧zH=0∧0<za))
 :0≤za+3*(zk+4*zH)-zs+10*zi-3*zH-za%2+3*zv:=by
 have st:0≤zi∧0≤zb∧zb≤zi∧0≤ze∧ze≤1∧0≤zH∧zi+zH≤ze:=by
  have b:=KY.bs;have H:=KY.h0;have h:=KY.hc;have e:=KY.hh;have U:=KY.data.site
  clear * - b H h e U
  omega
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have zer:=KY.ze rfl
 have yL:=pick.yL rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 simp only [Tag.kM,AML.jJ] at yL
 rcases yL with ⟨_,_,_,_,v78,uv,vp'⟩
 have vp:=And.intro uv vp'
 have Bv8:=new.1
 have mx1:=new.2.Kc
 have mx2:=new.2.AFb
 have mx3:=new.2.y₀
 have mx4:=new.2.Kl
 have mx5:=new.2.BGU
 have oji:0≤zo+zi:=by have a:=KY.data.leading;have m:=KY.data.middle;have y:=KY.data.source;have g:=KY.data.factor;have e:=KY.bs;clear * - a m y g e;omega
 have dji:0≤zd+zi:=by have e:=KY.data.Zd;have z:=KY.data.ABq;have bs:=KY.bs;clear * - bs e z oji;omega
 have Ccu:=KY.Ov
 have DSI:=KY.data.ALS
 have cone:=KY.one
 have ca:=KY.data.leading
 have ch:=KY.data.middle
 have cm:=KY.data.Sk
 have cmu:=KY.data.AD6
 have CIC:=KY.data.oA
 have cl:=KY.data.ADp
 have cpl:=KY.data.AEc
 have CAK:=KY.data.polar
 have cpi:=KY.data.Uu
 have cft:=KY.data.mX
 have CAL:=KY.data.AFy
 have cf0:=KY.data.ABq
 have cg0:=KY.g0
 have cs:=KY.s0
 have Bmf:=KY.node
 have ctp:=KY.tp
 have cro:=KY.ro
 have Ccx:=KY.WW
 have CxB:=KY.AIl
 have caa:=KY.yr
 have B6F:=KY.red
 have cl0:=zer.2.2.1
 have cl1:=zer.2.2.2.2.1
 have DrH:=(AAo.2 rfl).1
 have BSd:=tr.1
 unfold Tri at cf cg BSd
 have UG:zg%2=0∧KQ%2=0∧(zR-zT)%2=0∧zX%2=0∧zY%2=0∧NN%2=0∧zU%2=0∧
   zo=2*zd+zF∧za+zh=2*zo+zF∧NC=zo+2*zg∧zQ=zd+2*zg∧
   Ki=zg∧LO=KQ∧zy=zF∧
   2*zX=zk+4*zH-2*za-4*zR∧2*zY=zo+2*zg-zl-2*za-4*zR∧
   zU=zo+2*zg+zT-za-2*zR∧NN=zo+zg+KQ-za-zR:=by
  have a:=KY.data.factor
  have b:=KY.data.tX
  have c:=KY.data.Zd
  have d:=KY.data.ADu
  obtain ⟨fa,fb,fc,fd,fe,ff⟩:=Bv8
  clear * - a b c d fa fb fc fd fe ff zer B6F cx cy cu cz
  omega
 by_contra! KG
 have x0:0≤(za/2):=OC UG ca
 have x1:0≤(-1)*(za%2)+1:=OB UG
 have x2:0≤(zF):=OC UG cf0
 have x3:0≤(KQ/2):=OC UG caa
 have x4:0≤(zm):=OC UG cm
 have x5:0≤(-1)*(zm)+2*((zm+1)/2):=OB UG
 have x6:0≤(zi):=OC UG st
 have x7:0≤(zb):=OC UG st
 have x8:0≤(zH):=OC UG st
 have x9:0≤(ze)+(-1)*(zi)+(-1)*(zH):=OC UG st
 have KW:0≤(-2)*(za/2)+(-1)*(za%2)+4*(zd)+3*(zF)+(zi):=OC UG ch
 have LH:0≤(-2)*(za/2)+(-1)*(za%2)+4*(zd)+2*(zF)+4*(KQ/2)+4*(zg/2)+2*(zX/2)+(-4)*(NN/2)+(-1)*((zm+1)/2)+(zi)+(-2)*(zH):=OC UG CIC
 have LS:0≤(-6)*(za/2)+(-3)*(za%2)+10*(zd)+5*(zF)+10*(KQ/2)+10*(zg/2)+(-2)*((zR-zT)/2)+4*(zX/2)+(-10)*(NN/2)+3*(zi)+(-4)*(zH):=OC UG ctp
 have LU:0≤(-2)*(za/2)+(-1)*(za%2)+2*(zd)+(zF)+4*(KQ/2)+2*(zg/2)+2*(zY/2)+(-4)*(NN/2)+(zs):=OC UG cl0
 have Kp:(0≤(-1)*(zs)∨0≤2*(za/2)+(za%2)+(-2)*(zd)+(-1)*(zF)+(-4)*(KQ/2)+(-2)*(zg/2)+(-2)*(zY/2)+4*(NN/2)+(-1)*(zs)):=OC UG cl1
 have KN : (0 ≤ (-6)*(za/2)+(-3)*(za%2)+8*(zd)+4*(zF)+8*(KQ/2)+8*(zg/2)+(-8)*((zR-zT)/2)+(-8)*(NN/2)+3*(zi)+1 ∨ (0 ≤ (-8)*(za/2)+(-4)*(za%2)+8*(zd)+4*(zF)+8*(KQ/2)+8*(zg/2)+(-8)*((zR-zT)/2)+(-8)*(NN/2)+4*(zm)+(-1)*(ze)+4*(zi)+1 ∨ 0 ≤ (-4)*(za/2)+(-2)*(za%2)+4*(zd)+(zF)+8*(KQ/2)+8*(zg/2)+(-8)*((zR-zT)/2)+(-8)*(NN/2)+2*(zm)+2*(zi)+1)) := by clear * - UG cft cpi; omega
 have La : (0 ≤ (-6)*(za/2)+(-3)*(za%2)+8*(zd)+4*(zF)+8*(KQ/2)+8*(zg/2)+(-8)*(NN/2)+(-1)*(ze)+3*(zi)+1 ∨ (0 ≤ (-4)*(za/2)+(-2)*(za%2)+4*(zd)+2*(zF)+4*(KQ/2)+4*(zg/2)+(-4)*(NN/2)+2*(zm)+(-1)*(ze)+2*(zi) ∨ 0 ≤ (-4)*(za/2)+(-2)*(za%2)+4*(zd)+(zF)+8*(KQ/2)+8*(zg/2)+(-8)*(NN/2)+2*(zm)+(-1)*(ze)+2*(zi)+1)) := by clear * - UG cro cpi; omega
 have Ku:0≤2*(za/2)+(za%2)+(-1)*(zm)+(ze)+(-1)*(zi)+(-2)*((za+ze-zi-zm)/2):=OB UG
 have KV:(0≤(-1)*(zm)∨(0≤2*(za/2)+(za%2)+(-1)*(zm)+(ze)+(-1)*(zi)∨0≤(-2)*(za/2)+(-1)*(za%2)+(zm)+(-1)*(ze)+(zi)+2*((za+ze-zi-zm)/2))):=OC UG DSI
 have KL:(0≤(-1)*(zX/2)∨0≤(-1)*(zY/2)):=OC UG cf
 have MI:(0≤(KQ/2)+(-1)*(zg/2)+((zR-zT)/2)+(zY/2)+(-1)*(NN/2)∨0≤(zY/2)+(-1)*(NN/2)):=OC UG cg
 have MU:(0≤(-8)*(KQ/2)+8*(zg/2)+(-1)*(ze)∨0≤(-1)*(zF)+8*(zg/2)):=OC UG BSd
 have MJ:0≤(-27)*(za/2)+(-14)*(za%2)+65*(zd)+31*(zF)+60*(KQ/2)+60*(zg/2)+30*(zX/2)+(-60)*(NN/2)+(-10)*(zs)+25*(zi)+(-1)*(zb)+(-30)*(zH):=OC UG DrH
 have MD:0≤(-1)*((zR-zT)/2)+2*((zR-zT)/4)+1:=OB UG
 have Mq:0≤2*(za/2)+(za%2)+(-2)*(zd)+(-1)*(zF)+(-2)*(KQ/2)+(-2)*(zg/2)+2*((zR-zT)/2)+2*(NN/2)+(zv)+(-2)*((zR-zT)/4):=OC UG vp
 have NJ:0≤10*(za/2)+6*(za%2)+(-24)*(zd)+(-12)*(zF)+(-24)*(KQ/2)+(-24)*(zg/2)+(-12)*(zX/2)+24*(NN/2)+(zs)+(-10)*(zi)+3*(zH)+(-3)*(zv)+(-1):=OC UG KG
 have Ms:(0≤(zv)∨0≤(-1)*(zv)+(-1)):=OB ca
 have Lr:(0≤((zR-zT)/4)∨0≤(-1)*((zR-zT)/4)+(-1)):=OB ca
 have NP:(0≤(zX/2)∨0≤(-1)*(zX/2)+(-1)):=OB ca
 have Nb:(0≤(ze)+(-1)∨0≤(-1)*(ze)):=OB ca
 have Nk:(0≤(NN/2)+(-1)∨0≤(-1)*(NN/2)):=OB ca
 have OV:(0≤(za/2)+(-1)*(zd)∨0≤(-1)*(za/2)+(zd)+(-1)):=OB ca
 have PK:(0≤(-4)*(KQ/2)+4*(zg/2)+(-1)∨0≤4*(KQ/2)+(-4)*(zg/2)):=OB ca
 have O9:(0≤(-3)*(za/2)+(-2)*(za%2)+4*(zd)+2*(zF)+4*(KQ/2)+4*(zg/2)+(-4)*(NN/2)+2*(zi)∨0≤3*(za/2)+2*(za%2)+(-4)*(zd)+(-2)*(zF)+(-4)*(KQ/2)+(-4)*(zg/2)+4*(NN/2)+(-2)*(zi)+(-1)):=OB ca
 have RG:(0≤(-2)*(za/2)+(-1)*(za%2)+2*(zd)+(zF)+2*(KQ/2)+2*(zg/2)+(-2)*((zR-zT)/2)+(-2)*(NN/2)+(-1)∨0≤2*(za/2)+(za%2)+(-2)*(zd)+(-1)*(zF)+(-2)*(KQ/2)+(-2)*(zg/2)+2*((zR-zT)/2)+2*(NN/2)):=OB ca
 have Ri:(0≤3*(za/2)+2*(za%2)+(-10)*(zd)+(-5)*(zF)+(-9)*(KQ/2)+(-10)*(zg/2)+(-1)*((zR-zT)/2)+(-6)*(zX/2)+(zY/2)+9*(NN/2)+(zs)+(-5)*(zi)+2*(zH)+(-1)*(zv)+(-1)*((zR-zT)/4)+(-2)∨0≤(-3)*(za/2)+(-2)*(za%2)+10*(zd)+5*(zF)+9*(KQ/2)+10*(zg/2)+((zR-zT)/2)+6*(zX/2)+(-1)*(zY/2)+(-9)*(NN/2)+(-1)*(zs)+5*(zi)+(-2)*(zH)+(zv)+((zR-zT)/4)+1):=OB ca
 have TU:(0≤(za%2)+(-1)∨0≤(-1)*(za%2)):=OB ca
 have TG:(0≤(zX/2)+1∨0≤(-1)*(zX/2)+(-2)):=OB ca
 have VE:(0≤9*(za/2)+3*(za%2)+(-16)*(zd)+(-8)*(zF)+(-17)*(KQ/2)+(-16)*(zg/2)+3*((zR-zT)/2)+(-6)*(zX/2)+(-1)*(zY/2)+17*(NN/2)+(-5)*(zi)+2*(zH)+(-1)*(zv)+(-1)*((zR-zT)/4)+1∨0≤(-9)*(za/2)+(-3)*(za%2)+16*(zd)+8*(zF)+17*(KQ/2)+16*(zg/2)+(-3)*((zR-zT)/2)+6*(zX/2)+(zY/2)+(-17)*(NN/2)+5*(zi)+(-2)*(zH)+(zv)+((zR-zT)/4)+(-2)):=OB ca
 have VX:(0≤7*(za/2)+3*(za%2)+(-14)*(zd)+(-8)*(zF)+(-15)*(KQ/2)+(-6)*(zg/2)+((zR-zT)/2)+(-6)*(zX/2)+(-1)*(zY/2)+15*(NN/2)+(-5)*(zi)+2*(zH)+(-1)*(zv)+(-1)*((zR-zT)/4)∨0≤(-7)*(za/2)+(-3)*(za%2)+14*(zd)+8*(zF)+15*(KQ/2)+6*(zg/2)+(-1)*((zR-zT)/2)+6*(zX/2)+(zY/2)+(-15)*(NN/2)+5*(zi)+(-2)*(zH)+(zv)+((zR-zT)/4)+(-1)):=OB ca
 have Xa:(0≤7*(za/2)+3*(za%2)+(-14)*(zd)+(-7)*(zF)+(-15)*(KQ/2)+(-14)*(zg/2)+((zR-zT)/2)+(-6)*(zX/2)+(-1)*(zY/2)+15*(NN/2)+(-5)*(zi)+2*(zH)+(-1)*(zv)+(-1)*((zR-zT)/4)∨0≤(-7)*(za/2)+(-3)*(za%2)+14*(zd)+7*(zF)+15*(KQ/2)+14*(zg/2)+(-1)*((zR-zT)/2)+6*(zX/2)+(zY/2)+(-15)*(NN/2)+5*(zi)+(-2)*(zH)+(zv)+((zR-zT)/4)+(-1)):=OB ca
 have Xd:(0≤(zF)+(-2)∨0≤(-1)*(zF)+1):=OB ca
 have Xk:(0≤(zg/2)+(-1)∨0≤(-1)*(zg/2)):=OB ca
 have pQ:(0≤5*(za/2)+2*(za%2)+(-12)*(zd)+(-6)*(zF)+(-13)*(KQ/2)+(-12)*(zg/2)+(-1)*((zR-zT)/2)+(-6)*(zX/2)+(-1)*(zY/2)+13*(NN/2)+(-5)*(zi)+2*(zH)+(-2)*(zv)+(-1)∨0≤(-5)*(za/2)+(-2)*(za%2)+12*(zd)+6*(zF)+13*(KQ/2)+12*(zg/2)+((zR-zT)/2)+6*(zX/2)+(zY/2)+(-13)*(NN/2)+5*(zi)+(-2)*(zH)+2*(zv)):=OB ca
 have sN:(0≤(-3)*(za/2)+(-2)*(za%2)+4*(zd)+2*(zF)+4*(KQ/2)+4*(zg/2)+(-4)*(NN/2)+(-1)*(ze)+2*(zi)∨0≤3*(za/2)+2*(za%2)+(-4)*(zd)+(-2)*(zF)+(-4)*(KQ/2)+(-4)*(zg/2)+4*(NN/2)+(ze)+(-2)*(zi)+(-1)):=OB ca
 have sO:(0≤(zF)+(-1)∨0≤(-1)*(zF)):=OB ca
 have x46:(0≤(za/2)+(-1)*(zm)+((zm+1)/2)+(ze)+(-1)*(zi)+(-1)*((za+ze-zi-zm)/2)∨0≤(-1)*(za/2)+(zm)+(-1)*((zm+1)/2)+(-1)*(ze)+(zi)+((za+ze-zi-zm)/2)+(-1)):=OB ca
 have x47:(0≤7*(za/2)+3*(za%2)+(-14)*(zd)+(-6)*(zF)+(-15)*(KQ/2)+(-14)*(zg/2)+((zR-zT)/2)+(-6)*(zX/2)+(-1)*(zY/2)+15*(NN/2)+(-5)*(zi)+2*(zH)+(-1)*(zv)+(-1)*((zR-zT)/4)+(-1)∨0≤(-7)*(za/2)+(-3)*(za%2)+14*(zd)+6*(zF)+15*(KQ/2)+14*(zg/2)+(-1)*((zR-zT)/2)+6*(zX/2)+(zY/2)+(-15)*(NN/2)+5*(zi)+(-2)*(zH)+(zv)+((zR-zT)/4)):=OB ca
 have yM:(0≤5*(za/2)+3*(za%2)+(-10)*(zd)+(-4)*(zF)+(-15)*(KQ/2)+(-14)*(zg/2)+((zR-zT)/2)+(-6)*(zX/2)+(-1)*(zY/2)+15*(NN/2)+(-3)*(zi)+2*(zH)+(-1)*(zv)+(-1)*((zR-zT)/4)+(-1)∨0≤(-5)*(za/2)+(-3)*(za%2)+10*(zd)+4*(zF)+15*(KQ/2)+14*(zg/2)+(-1)*((zR-zT)/2)+6*(zX/2)+(zY/2)+(-15)*(NN/2)+3*(zi)+(-2)*(zH)+(zv)+((zR-zT)/4)):=OB ca
 have x49:(0≤7*(za/2)+4*(za%2)+(-14)*(zd)+(-7)*(zF)+(-15)*(KQ/2)+(-14)*(zg/2)+((zR-zT)/2)+(-6)*(zX/2)+(-1)*(zY/2)+15*(NN/2)+(-5)*(zi)+2*(zH)+(-1)*(zv)+(-1)*((zR-zT)/4)+(-1)∨0≤(-7)*(za/2)+(-4)*(za%2)+14*(zd)+7*(zF)+15*(KQ/2)+14*(zg/2)+(-1)*((zR-zT)/2)+6*(zX/2)+(zY/2)+(-15)*(NN/2)+5*(zi)+(-2)*(zH)+(zv)+((zR-zT)/4)):=OB ca
 have x50:(0≤(zi)+(-1)∨0≤(-1)*(zi)):=OB ca
 have x51:(0≤(-2)*(za/2)+(-1)*(za%2)+2*(zd)+(zF)+4*(KQ/2)+4*(zg/2)+(-4)*(NN/2)+(zm)+(zi)∨0≤2*(za/2)+(za%2)+(-2)*(zd)+(-1)*(zF)+(-4)*(KQ/2)+(-4)*(zg/2)+4*(NN/2)+(-1)*(zm)+(-1)*(zi)+(-1)):=OB ca
 have x52:(0≤(-1)*(za/2)+2*(zd)+(zF)+(zi)+(-1)∨0≤(za/2)+(-2)*(zd)+(-1)*(zF)+(-1)*(zi)):=OB ca
 have x53:(0≤2*(zd)+(zF)+4*(zg/2)+(-1)*(zm)∨0≤(-2)*(zd)+(-1)*(zF)+(-4)*(zg/2)+(zm)+(-1)):=OB ca
 have x54:(0≤(zF)+(-3)∨0≤(-1)*(zF)+2):=OB ca
 have x55:(0≤(-2)*(za/2)+(-1)*(za%2)+2*(zd)+(zF)+2*(KQ/2)+2*(zg/2)+(-2)*(NN/2)+(-1)∨0≤2*(za/2)+(za%2)+(-2)*(zd)+(-1)*(zF)+(-2)*(KQ/2)+(-2)*(zg/2)+2*(NN/2)):=OB ca
 have x56:(0≤(-4)*(za/2)+(-2)*(za%2)+4*(zd)+2*(zF)+4*(KQ/2)+4*(zg/2)+(-4)*((zR-zT)/2)+(-4)*(NN/2)+2*(zm)+2*(zi)∨0≤4*(za/2)+2*(za%2)+(-4)*(zd)+(-2)*(zF)+(-4)*(KQ/2)+(-4)*(zg/2)+4*((zR-zT)/2)+4*(NN/2)+(-2)*(zm)+(-2)*(zi)+(-1)):=OB ca
 have x57:(0≤(za/2)+(-1)*(zm)+((zm+1)/2)+(ze)+(-1)*(zi)∨0≤(-1)*(za/2)+(zm)+(-1)*((zm+1)/2)+(-1)*(ze)+(zi)+(-1)):=OB ca
 have x58:(0≤(-6)*(za/2)+(-3)*(za%2)+6*(zd)+3*(zF)+6*(KQ/2)+6*(zg/2)+(-1)*((zR-zT)/2)+2*(zX/2)+(-6)*(NN/2)+(zm)+(-1)*(ze)+3*(zi)+(-2)*(zH)+2*((za+ze-zi-zm)/2)+(-1)∨0≤6*(za/2)+3*(za%2)+(-6)*(zd)+(-3)*(zF)+(-6)*(KQ/2)+(-6)*(zg/2)+((zR-zT)/2)+(-2)*(zX/2)+6*(NN/2)+(-1)*(zm)+(ze)+(-3)*(zi)+2*(zH)+(-2)*((za+ze-zi-zm)/2)):=OB ca
 have x59:(0≤2*(za/2)+(za%2)+(-1)*(zd)+(-1)*(KQ/2)+(-1)*(zg/2)+(NN/2)+(-1)*(zm)+((zm+1)/2)+(ze)+(-1)*(zi)+(-1)*((za+ze-zi-zm)/2)+(-2)∨0≤(-2)*(za/2)+(-1)*(za%2)+(zd)+(KQ/2)+(zg/2)+(-1)*(NN/2)+(zm)+(-1)*((zm+1)/2)+(-1)*(ze)+(zi)+((za+ze-zi-zm)/2)+1):=OB ca
 have x60:(0≤(-4)*(za/2)+(-2)*(za%2)+4*(zd)+2*(zF)+8*(zg/2)+(-4)*((zR-zT)/2)+(-4)*(NN/2)+2*(zm)+(-1)*(ze)+2*(zi)∨0≤4*(za/2)+2*(za%2)+(-4)*(zd)+(-2)*(zF)+(-8)*(zg/2)+4*((zR-zT)/2)+4*(NN/2)+(-2)*(zm)+(ze)+(-2)*(zi)+(-1)):=OB ca
 have x61:(0≤(-6)*(za/2)+(-3)*(za%2)+6*(zd)+3*(zF)+4*(KQ/2)+8*(zg/2)+(-6)*((zR-zT)/2)+(-6)*(NN/2)+3*(zm)+(-1)*(ze)+3*(zi)∨0≤6*(za/2)+3*(za%2)+(-6)*(zd)+(-3)*(zF)+(-4)*(KQ/2)+(-8)*(zg/2)+6*((zR-zT)/2)+6*(NN/2)+(-3)*(zm)+(ze)+(-3)*(zi)+(-1)):=OB ca
 have x62:(0≤9*(za/2)+5*(za%2)+(-14)*(zd)+(-7)*(zF)+(-15)*(KQ/2)+(-14)*(zg/2)+((zR-zT)/2)+(-6)*(zX/2)+(-1)*(zY/2)+15*(NN/2)+(-1)*(zm)+(ze)+(-6)*(zi)+2*(zH)+(-2)*((za+ze-zi-zm)/2)+(-1)*(zv)+(-1)*((zR-zT)/4)+(-1)∨0≤(-9)*(za/2)+(-5)*(za%2)+14*(zd)+7*(zF)+15*(KQ/2)+14*(zg/2)+(-1)*((zR-zT)/2)+6*(zX/2)+(zY/2)+(-15)*(NN/2)+(zm)+(-1)*(ze)+6*(zi)+(-2)*(zH)+2*((za+ze-zi-zm)/2)+(zv)+((zR-zT)/4)):=OB ca
 have x63:(0≤(-1)*(za/2)+(-2)*(za%2)+2*(zd)+(zF)+(KQ/2)+3*(zg/2)+(-3)*((zR-zT)/2)+(-2)*(NN/2)+2*((zm+1)/2)+(zi)+1∨0≤(za/2)+2*(za%2)+(-2)*(zd)+(-1)*(zF)+(-1)*(KQ/2)+(-3)*(zg/2)+3*((zR-zT)/2)+2*(NN/2)+(-2)*((zm+1)/2)+(-1)*(zi)+(-2)):=OB ca
 have x64:(0≤(-1)*(za/2)+(-1)*(za%2)+((zm+1)/2)+((za+ze-zi-zm)/2)∨0≤(za/2)+(za%2)+(-1)*((zm+1)/2)+(-1)*((za+ze-zi-zm)/2)+(-1)):=OB ca
 have x65:(0≤(za/2)+(-4)*(KQ/2)+4*(zg/2)+(-1)*(zm)+((zm+1)/2)+(-1)*((za+ze-zi-zm)/2)∨0≤(-1)*(za/2)+4*(KQ/2)+(-4)*(zg/2)+(zm)+(-1)*((zm+1)/2)+((za+ze-zi-zm)/2)+(-1)):=OB ca
 have x66:(0≤(-3)*(za/2)+(-3)*(za%2)+2*(zd)+(zF)+(KQ/2)+3*(zg/2)+(-3)*((zR-zT)/2)+(-2)*(NN/2)+2*(zm)+(-1)*(ze)+2*(zi)+((za+ze-zi-zm)/2)+1∨0≤3*(za/2)+3*(za%2)+(-2)*(zd)+(-1)*(zF)+(-1)*(KQ/2)+(-3)*(zg/2)+3*((zR-zT)/2)+2*(NN/2)+(-2)*(zm)+(ze)+(-2)*(zi)+(-1)*((za+ze-zi-zm)/2)+(-2)):=OB ca
 have x67:(0≤5*(za/2)+3*(za%2)+(-14)*(zd)+(-7)*(zF)+(-15)*(KQ/2)+(-14)*(zg/2)+((zR-zT)/2)+(-6)*(zX/2)+(-1)*(zY/2)+15*(NN/2)+(zm)+(-1)*(ze)+(-4)*(zi)+2*(zH)+2*((za+ze-zi-zm)/2)+(-1)*(zv)+(-1)*((zR-zT)/4)+(-1)∨0≤(-5)*(za/2)+(-3)*(za%2)+14*(zd)+7*(zF)+15*(KQ/2)+14*(zg/2)+(-1)*((zR-zT)/2)+6*(zX/2)+(zY/2)+(-15)*(NN/2)+(-1)*(zm)+(ze)+4*(zi)+(-2)*(zH)+(-2)*((za+ze-zi-zm)/2)+(zv)+((zR-zT)/4)):=OB ca
 have x68:(0≤2*(zd)+(zF)+4*(zg/2)+(-1)*(zm)+(-1)*((zm+1)/2)+(-1)∨0≤(-2)*(zd)+(-1)*(zF)+(-4)*(zg/2)+(zm)+((zm+1)/2)):=OB ca
 have x69:(0≤2*(za/2)+(za%2)+(-1)*(zd)+(-1)*(KQ/2)+(-1)*(zg/2)+((zR-zT)/2)+(NN/2)+(-1)*(zm)+((zm+1)/2)+(ze)+(-1)*(zi)+(-1)*((za+ze-zi-zm)/2)+(-1)*((zR-zT)/4)+(-1)∨0≤(-2)*(za/2)+(-1)*(za%2)+(zd)+(KQ/2)+(zg/2)+(-1)*((zR-zT)/2)+(-1)*(NN/2)+(zm)+(-1)*((zm+1)/2)+(-1)*(ze)+(zi)+((za+ze-zi-zm)/2)+((zR-zT)/4)):=OB ca
 have x70:(0≤2*(za/2)+(za%2)+(-1)*(zd)+(-1)*(zF)+(-1)*(KQ/2)+(-1)*(zg/2)+((zR-zT)/2)+(NN/2)+(-1)*(zm)+((zm+1)/2)+(ze)+(-1)*(zi)+(-1)*((za+ze-zi-zm)/2)+(-1)*((zR-zT)/4)∨0≤(-2)*(za/2)+(-1)*(za%2)+(zd)+(zF)+(KQ/2)+(zg/2)+(-1)*((zR-zT)/2)+(-1)*(NN/2)+(zm)+(-1)*((zm+1)/2)+(-1)*(ze)+(zi)+((za+ze-zi-zm)/2)+((zR-zT)/4)+(-1)):=OB ca
 have x71:(0≤5*(za/2)+3*(za%2)+(-12)*(zd)+(-6)*(zF)+(-11)*(KQ/2)+(-12)*(zg/2)+((zR-zT)/2)+(-6)*(zX/2)+(zY/2)+11*(NN/2)+(zs)+(-5)*(zi)+2*(zH)+(-1)*(zv)+(-1)*((zR-zT)/4)+(-1)∨0≤(-5)*(za/2)+(-3)*(za%2)+12*(zd)+6*(zF)+11*(KQ/2)+12*(zg/2)+(-1)*((zR-zT)/2)+6*(zX/2)+(-1)*(zY/2)+(-11)*(NN/2)+(-1)*(zs)+5*(zi)+(-2)*(zH)+(zv)+((zR-zT)/4)):=OB ca
 have x72:(0≤(-4)*(za/2)+(-2)*(za%2)+6*(zd)+3*(zF)+4*(KQ/2)+8*(zg/2)+2*(zX/2)+(-4)*(NN/2)+(-1)*(zm)+((zm+1)/2)+2*(zi)+(-2)*(zH)+2*((za+ze-zi-zm)/2)+(-1)*((zR-zT)/4)+(-2)∨0≤4*(za/2)+2*(za%2)+(-6)*(zd)+(-3)*(zF)+(-4)*(KQ/2)+(-8)*(zg/2)+(-2)*(zX/2)+4*(NN/2)+(zm)+(-1)*((zm+1)/2)+(-2)*(zi)+2*(zH)+(-2)*((za+ze-zi-zm)/2)+((zR-zT)/4)+1):=OB ca
 have x73:(0≤(-4)*(za/2)+(-2)*(za%2)+4*(zd)+2*(zF)+3*(KQ/2)+5*(zg/2)+((zR-zT)/2)+2*(zX/2)+(-3)*(NN/2)+(-1)*(zm)+3*((zm+1)/2)+2*(zi)+(-2)*(zH)+3*((za+ze-zi-zm)/2)+(-1)*((zR-zT)/4)+(-2)∨0≤4*(za/2)+2*(za%2)+(-4)*(zd)+(-2)*(zF)+(-3)*(KQ/2)+(-5)*(zg/2)+(-1)*((zR-zT)/2)+(-2)*(zX/2)+3*(NN/2)+(zm)+(-3)*((zm+1)/2)+(-2)*(zi)+2*(zH)+(-3)*((za+ze-zi-zm)/2)+((zR-zT)/4)+1):=OB ca
 have x74:(0≤(-2)*(za/2)+(-1)*(za%2)+4*(zd)+2*(zF)+2*(KQ/2)+6*(zg/2)+(zX/2)+(-2)*(NN/2)+(-1)*(zm)+(zi)+(-1)*(zH)+((za+ze-zi-zm)/2)+(-2)∨0≤2*(za/2)+(za%2)+(-4)*(zd)+(-2)*(zF)+(-2)*(KQ/2)+(-6)*(zg/2)+(-1)*(zX/2)+2*(NN/2)+(zm)+(-1)*(zi)+(zH)+(-1)*((za+ze-zi-zm)/2)+1):=OB ca
 have x75:(0≤11*(za/2)+6*(za%2)+(-18)*(zd)+(-9)*(zF)+(-13)*(KQ/2)+(-22)*(zg/2)+((zR-zT)/2)+(-6)*(zX/2)+(zY/2)+13*(NN/2)+2*((zm+1)/2)+(zs)+2*(ze)+(-7)*(zi)+2*(zH)+(-4)*((za+ze-zi-zm)/2)+(-1)*(zv)+(-1)*((zR-zT)/4)+(-1)∨0≤(-11)*(za/2)+(-6)*(za%2)+18*(zd)+9*(zF)+13*(KQ/2)+22*(zg/2)+(-1)*((zR-zT)/2)+6*(zX/2)+(-1)*(zY/2)+(-13)*(NN/2)+(-2)*((zm+1)/2)+(-1)*(zs)+(-2)*(ze)+7*(zi)+(-2)*(zH)+4*((za+ze-zi-zm)/2)+(zv)+((zR-zT)/4)):=OB ca
 have x76:(0≤(za/2)+(-4)*(KQ/2)+4*(zg/2)+(-1)*(zm)+((zm+1)/2)∨0≤(-1)*(za/2)+4*(KQ/2)+(-4)*(zg/2)+(zm)+(-1)*((zm+1)/2)+(-1)):=OB ca
 have x77:(0≤9*(za/2)+3*(za%2)+(-16)*(zd)+(-8)*(zF)+(-17)*(KQ/2)+(-16)*(zg/2)+((zR-zT)/2)+(-6)*(zX/2)+(-1)*(zY/2)+17*(NN/2)+(-5)*(zi)+2*(zH)+(-1)*(zv)+(-1)*((zR-zT)/4)+1∨0≤(-9)*(za/2)+(-3)*(za%2)+16*(zd)+8*(zF)+17*(KQ/2)+16*(zg/2)+(-1)*((zR-zT)/2)+6*(zX/2)+(zY/2)+(-17)*(NN/2)+5*(zi)+(-2)*(zH)+(zv)+((zR-zT)/4)+(-2)):=OB ca
 have x78:(0≤5*(za/2)+3*(za%2)+(-16)*(zd)+(-8)*(zF)+(-17)*(KQ/2)+(-16)*(zg/2)+((zR-zT)/2)+(-6)*(zX/2)+(-1)*(zY/2)+17*(NN/2)+2*(zm)+(-2)*(ze)+(-3)*(zi)+2*(zH)+4*((za+ze-zi-zm)/2)+(-1)*(zv)+(-1)*((zR-zT)/4)+(-1)∨0≤(-5)*(za/2)+(-3)*(za%2)+16*(zd)+8*(zF)+17*(KQ/2)+16*(zg/2)+(-1)*((zR-zT)/2)+6*(zX/2)+(zY/2)+(-17)*(NN/2)+(-2)*(zm)+2*(ze)+3*(zi)+(-2)*(zH)+(-4)*((za+ze-zi-zm)/2)+(zv)+((zR-zT)/4)):=OB ca
 have x79:(0≤7*(za/2)+4*(za%2)+(-12)*(zd)+(-5)*(zF)+(-11)*(KQ/2)+(-12)*(zg/2)+((zR-zT)/2)+(-6)*(zX/2)+(zY/2)+11*(NN/2)+(-2)*(zm)+2*((zm+1)/2)+(zs)+2*(ze)+(-7)*(zi)+(zH)+(-2)*((za+ze-zi-zm)/2)+(-1)*(zv)+(-1)*((zR-zT)/4)+(-1)∨0≤(-7)*(za/2)+(-4)*(za%2)+12*(zd)+5*(zF)+11*(KQ/2)+12*(zg/2)+(-1)*((zR-zT)/2)+6*(zX/2)+(-1)*(zY/2)+(-11)*(NN/2)+2*(zm)+(-2)*((zm+1)/2)+(-1)*(zs)+(-2)*(ze)+7*(zi)+(-1)*(zH)+2*((za+ze-zi-zm)/2)+(zv)+((zR-zT)/4)):=OB ca
 have x80:(0≤(za/2)+(-1)*(zd)+(-1)*(KQ/2)+(-1)*(zg/2)+(NN/2)∨0≤(-1)*(za/2)+(zd)+(KQ/2)+(zg/2)+(-1)*(NN/2)+(-1)):=OB ca
 have x81:(0≤(-2)*(za/2)+(-2)*(za%2)+4*(zd)+2*(zF)+8*(zg/2)+(-4)*((zR-zT)/2)+(-4)*(NN/2)+2*((zm+1)/2)+(zi)+1∨0≤2*(za/2)+2*(za%2)+(-4)*(zd)+(-2)*(zF)+(-8)*(zg/2)+4*((zR-zT)/2)+4*(NN/2)+(-2)*((zm+1)/2)+(-1)*(zi)+(-2)):=OB ca
 have x82:(0≤11*(za/2)+6*(za%2)+(-14)*(zd)+(-7)*(zF)+(-13)*(KQ/2)+(-14)*(zg/2)+((zR-zT)/2)+(-6)*(zX/2)+(zY/2)+13*(NN/2)+(-2)*(zm)+(zs)+2*(ze)+(-7)*(zi)+2*(zH)+(-4)*((za+ze-zi-zm)/2)+(-1)*(zv)+(-1)*((zR-zT)/4)+(-1)∨0≤(-11)*(za/2)+(-6)*(za%2)+14*(zd)+7*(zF)+13*(KQ/2)+14*(zg/2)+(-1)*((zR-zT)/2)+6*(zX/2)+(-1)*(zY/2)+(-13)*(NN/2)+2*(zm)+(-1)*(zs)+(-2)*(ze)+7*(zi)+(-2)*(zH)+4*((za+ze-zi-zm)/2)+(zv)+((zR-zT)/4)):=OB ca
 have x83:(0≤5*(za/2)+3*(za%2)+(-12)*(zd)+(-6)*(zF)+(-15)*(KQ/2)+(-10)*(zg/2)+((zR-zT)/2)+(-6)*(zX/2)+(-1)*(zY/2)+15*(NN/2)+(-5)*(zi)+(zH)+2*((za+ze-zi-zm)/2)+(-1)*(zv)+(-1)*((zR-zT)/4)+(-1)∨0≤(-5)*(za/2)+(-3)*(za%2)+12*(zd)+6*(zF)+15*(KQ/2)+10*(zg/2)+(-1)*((zR-zT)/2)+6*(zX/2)+(zY/2)+(-15)*(NN/2)+5*(zi)+(-1)*(zH)+(-2)*((za+ze-zi-zm)/2)+(zv)+((zR-zT)/4)):=OB ca
 have x84:(0≤(-1)*(za/2)+((zm+1)/2)+((za+ze-zi-zm)/2)+(-1)∨0≤(za/2)+(-1)*((zm+1)/2)+(-1)*((za+ze-zi-zm)/2)):=OB ca
 have x85:(0≤(-1)*(za/2)+(-1)*(za%2)+(-4)*(KQ/2)+4*(zg/2)+((zm+1)/2)+(-1)*(ze)+(zi)+((za+ze-zi-zm)/2)∨0≤(za/2)+(za%2)+4*(KQ/2)+(-4)*(zg/2)+(-1)*((zm+1)/2)+(ze)+(-1)*(zi)+(-1)*((za+ze-zi-zm)/2)+(-1)):=OB ca
 have x86:(0≤(za/2)+(-1)*(za%2)+(-2)*(KQ/2)+2*(zg/2)+(-1)*(zm)+2*((zm+1)/2)∨0≤(-1)*(za/2)+(za%2)+2*(KQ/2)+(-2)*(zg/2)+(zm)+(-2)*((zm+1)/2)+(-1)):=OB ca
 have x87:(0≤(-2)*(za/2)+(-2)*(za%2)+(-2)*(KQ/2)+2*(zg/2)+2*((zm+1)/2)+(-1)*(ze)+(zi)+2*((za+ze-zi-zm)/2)∨0≤2*(za/2)+2*(za%2)+2*(KQ/2)+(-2)*(zg/2)+(-2)*((zm+1)/2)+(ze)+(-1)*(zi)+(-2)*((za+ze-zi-zm)/2)+(-1)):=OB ca
 have x88:(0≤(za/2)+(-1)*(za%2)+(-1)*(KQ/2)+(zg/2)+(-1)*(zm)+2*((zm+1)/2)∨0≤(-1)*(za/2)+(za%2)+(KQ/2)+(-1)*(zg/2)+(zm)+(-2)*((zm+1)/2)+(-1)):=OB ca
 have x89:(0≤(-2)*(za/2)+(-2)*(za%2)+4*(zd)+2*(zF)+8*(zg/2)+(-4)*((zR-zT)/2)+(-4)*(NN/2)+2*((zm+1)/2)+(zi)+(-2)*((za+ze-zi-zm)/2)∨0≤2*(za/2)+2*(za%2)+(-4)*(zd)+(-2)*(zF)+(-8)*(zg/2)+4*((zR-zT)/2)+4*(NN/2)+(-2)*((zm+1)/2)+(-1)*(zi)+2*((za+ze-zi-zm)/2)+(-1)):=OB ca
 have x90:(0≤(-9375)*(za/2)+(-4764)*(za%2)+(-511)*(zd)+(-260)*(zF)+743*(KQ/2)+(-656)*(zg/2)+164*((zR-zT)/2)+46*(zX/2)+(-42)*(zY/2)+392*(NN/2)+4653*(zm)+636*((zm+1)/2)+(-4)*(zs)+(-4995)*(ze)+5009*(zi)+(-46)*(zH)+9934*((za+ze-zi-zm)/2)+315*(zv)+597*((zR-zT)/4)+570∨0≤9375*(za/2)+4764*(za%2)+511*(zd)+260*(zF)+(-743)*(KQ/2)+656*(zg/2)+(-164)*((zR-zT)/2)+(-46)*(zX/2)+42*(zY/2)+(-392)*(NN/2)+(-4653)*(zm)+(-636)*((zm+1)/2)+4*(zs)+4995*(ze)+(-5009)*(zi)+46*(zH)+(-9934)*((za+ze-zi-zm)/2)+(-315)*(zv)+(-597)*((zR-zT)/4)+(-571)):=OB ca
 have x91:(0≤(zX/2)+(-1)∨0≤(-1)*(zX/2)):=OB ca
 have x92:(0≤((zR-zT)/2)+(-1)∨0≤(-1)*((zR-zT)/2)):=OB ca
 have x93:(0≤(za/2)+(za%2)+(-1)*(zm)+((zm+1)/2)+(ze)+(-1)*(zi)+(-1)*((za+ze-zi-zm)/2)+(-1)∨0≤(-1)*(za/2)+(-1)*(za%2)+(zm)+(-1)*((zm+1)/2)+(-1)*(ze)+(zi)+((za+ze-zi-zm)/2)):=OB ca
 have x94:(0≤(-3)*(za/2)+(-4)*(za%2)+6*(zd)+3*(zF)+5*(KQ/2)+7*(zg/2)+(-2)*((zR-zT)/2)+2*(zX/2)+(-6)*(NN/2)+2*((zm+1)/2)+3*(zi)+(-2)*(zH)+(zv)+(-2)*((zR-zT)/4)+2∨0≤3*(za/2)+4*(za%2)+(-6)*(zd)+(-3)*(zF)+(-5)*(KQ/2)+(-7)*(zg/2)+2*((zR-zT)/2)+(-2)*(zX/2)+6*(NN/2)+(-2)*((zm+1)/2)+(-3)*(zi)+2*(zH)+(-1)*(zv)+2*((zR-zT)/4)+(-3)):=OB ca
 have x95:(0≤(-3)*(za/2)+(-2)*(za%2)+6*(zd)+3*(zF)+5*(KQ/2)+7*(zg/2)+(-1)*((zR-zT)/2)+2*(zX/2)+(-5)*(NN/2)+(-1)*(zm)+((zm+1)/2)+2*(zi)+(-2)*(zH)∨0≤3*(za/2)+2*(za%2)+(-6)*(zd)+(-3)*(zF)+(-5)*(KQ/2)+(-7)*(zg/2)+((zR-zT)/2)+(-2)*(zX/2)+5*(NN/2)+(zm)+(-1)*((zm+1)/2)+(-2)*(zi)+2*(zH)+(-1)):=OB ca
 have x96:(0≤(za/2)+(-1)*(zd)+(-1)*(KQ/2)+(-1)*(zg/2)+((zR-zT)/2)+(NN/2)+(-1)*((zR-zT)/4)+(-1)∨0≤(-1)*(za/2)+(zd)+(KQ/2)+(zg/2)+(-1)*((zR-zT)/2)+(-1)*(NN/2)+((zR-zT)/4)):=OB ca
 have x97:(0≤(-2)*(za/2)+(-1)*(za%2)+4*(zd)+2*(zF)+2*(KQ/2)+2*(zg/2)+(-2)*(NN/2)∨0≤2*(za/2)+(za%2)+(-4)*(zd)+(-2)*(zF)+(-2)*(KQ/2)+(-2)*(zg/2)+2*(NN/2)+(-1)):=OB ca
 have x98:(0≤9*(za/2)+5*(za%2)+(-16)*(zd)+(-8)*(zF)+(-15)*(KQ/2)+(-18)*(zg/2)+((zR-zT)/2)+(-6)*(zX/2)+(-1)*(zY/2)+15*(NN/2)+2*(ze)+(-7)*(zi)+(zH)+(-2)*((za+ze-zi-zm)/2)+(-1)*(zv)+(-1)*((zR-zT)/4)+(-2)∨0≤(-9)*(za/2)+(-5)*(za%2)+16*(zd)+8*(zF)+15*(KQ/2)+18*(zg/2)+(-1)*((zR-zT)/2)+6*(zX/2)+(zY/2)+(-15)*(NN/2)+(-2)*(ze)+7*(zi)+(-1)*(zH)+2*((za+ze-zi-zm)/2)+(zv)+((zR-zT)/4)+1):=OB ca
 have x99:(0≤(-1)*(zd)+(-2)*(zg/2)+((zm+1)/2)+(-1)∨0≤(zd)+2*(zg/2)+(-1)*((zm+1)/2)):=OB ca
 have BWC:(0≤9*(za/2)+5*(za%2)+(-16)*(zd)+(-8)*(zF)+(-23)*(KQ/2)+(-10)*(zg/2)+((zR-zT)/2)+(-6)*(zX/2)+(-1)*(zY/2)+15*(NN/2)+(-5)*(zi)+2*(zH)+(-2)*((za+ze-zi-zm)/2)+(-1)*(zv)+(-1)*((zR-zT)/4)+(-2)∨0≤(-9)*(za/2)+(-5)*(za%2)+16*(zd)+8*(zF)+23*(KQ/2)+10*(zg/2)+(-1)*((zR-zT)/2)+6*(zX/2)+(zY/2)+(-15)*(NN/2)+5*(zi)+(-2)*(zH)+2*((za+ze-zi-zm)/2)+(zv)+((zR-zT)/4)+1):=OB ca
 have BWD:(0≤(-4)*(za/2)+(-2)*(za%2)+6*(zd)+3*(zF)+5*(KQ/2)+5*(zg/2)+(-4)*((zR-zT)/2)+(-5)*(NN/2)+(zm)+((zm+1)/2)+2*(zi)+(-1)*((za+ze-zi-zm)/2)∨0≤4*(za/2)+2*(za%2)+(-6)*(zd)+(-3)*(zF)+(-5)*(KQ/2)+(-5)*(zg/2)+4*((zR-zT)/2)+5*(NN/2)+(-1)*(zm)+(-1)*((zm+1)/2)+(-2)*(zi)+((za+ze-zi-zm)/2)+(-1)):=OB ca
 have BZ0:(0≤7*(za/2)+4*(za%2)+(-8)*(zd)+(-3)*(zF)+(-9)*(KQ/2)+(-10)*(zg/2)+((zR-zT)/2)+(-6)*(zX/2)+(zY/2)+9*(NN/2)+(-2)*(zm)+(zs)+2*(ze)+(-7)*(zi)+2*(zH)+(-4)*((za+ze-zi-zm)/2)+(-1)*(zv)+(-1)*((zR-zT)/4)+(-1)∨0≤(-7)*(za/2)+(-4)*(za%2)+8*(zd)+3*(zF)+9*(KQ/2)+10*(zg/2)+(-1)*((zR-zT)/2)+6*(zX/2)+(-1)*(zY/2)+(-9)*(NN/2)+2*(zm)+(-1)*(zs)+(-2)*(ze)+7*(zi)+(-2)*(zH)+4*((za+ze-zi-zm)/2)+(zv)+((zR-zT)/4)):=OB ca
 have BZ1:(0≤7*(za/2)+4*(za%2)+(-12)*(zd)+(-6)*(zF)+(-11)*(KQ/2)+(-12)*(zg/2)+((zR-zT)/2)+(-6)*(zX/2)+(zY/2)+11*(NN/2)+(-1)*(zm)+(zs)+(ze)+(-6)*(zi)+2*(zH)+(-2)*((za+ze-zi-zm)/2)+(-1)*(zv)+(-1)*((zR-zT)/4)+(-1)∨0≤(-7)*(za/2)+(-4)*(za%2)+12*(zd)+6*(zF)+11*(KQ/2)+12*(zg/2)+(-1)*((zR-zT)/2)+6*(zX/2)+(-1)*(zY/2)+(-11)*(NN/2)+(zm)+(-1)*(zs)+(-1)*(ze)+6*(zi)+(-2)*(zH)+2*((za+ze-zi-zm)/2)+(zv)+((zR-zT)/4)):=OB ca
 have BeO:(0≤(-19)*(za/2)+(-10)*(za%2)+37*(zd)+18*(zF)+35*(KQ/2)+34*(zg/2)+((zR-zT)/2)+18*(zX/2)+(-35)*(NN/2)+(zm)+2*((zm+1)/2)+(-5)*(zs)+(-2)*(ze)+17*(zi)+(-18)*(zH)+4*((za+ze-zi-zm)/2)+(zv)+(-2)*((zR-zT)/4)+(-1)∨0≤19*(za/2)+10*(za%2)+(-37)*(zd)+(-18)*(zF)+(-35)*(KQ/2)+(-34)*(zg/2)+(-1)*((zR-zT)/2)+(-18)*(zX/2)+35*(NN/2)+(-1)*(zm)+(-2)*((zm+1)/2)+5*(zs)+2*(ze)+(-17)*(zi)+18*(zH)+(-4)*((za+ze-zi-zm)/2)+(-1)*(zv)+2*((zR-zT)/4)):=OB ca
 have BeP:(0≤(zX/2)+(-2)∨0≤(-1)*(zX/2)+1):=OB ca
 have BeQ:(0≤(NN/2)+(-2)∨0≤(-1)*(NN/2)+1):=OB ca
 have BeR:(0≤2*(za/2)+(za%2)+(-2)*(zd)+(-1)*(zF)+(-1)*(KQ/2)+(-1)*(zg/2)+(NN/2)+(-1)*(zm)+((zm+1)/2)+(ze)+(-1)*(zi)+(-1)*((za+ze-zi-zm)/2)+(-1)∨0≤(-2)*(za/2)+(-1)*(za%2)+2*(zd)+(zF)+(KQ/2)+(zg/2)+(-1)*(NN/2)+(zm)+(-1)*((zm+1)/2)+(-1)*(ze)+(zi)+((za+ze-zi-zm)/2)):=OB ca
 have BeS:(0≤(-4)*(za/2)+(-3)*(za%2)+6*(zd)+3*(zF)+4*(KQ/2)+8*(zg/2)+(-6)*((zR-zT)/2)+(-6)*(NN/2)+(zm)+2*((zm+1)/2)+2*(zi)+1∨0≤4*(za/2)+3*(za%2)+(-6)*(zd)+(-3)*(zF)+(-4)*(KQ/2)+(-8)*(zg/2)+6*((zR-zT)/2)+6*(NN/2)+(-1)*(zm)+(-2)*((zm+1)/2)+(-2)*(zi)+(-2)):=OB ca
 have BeT:(0≤(-3)*(za/2)+(-2)*(za%2)+6*(zd)+3*(zF)+5*(KQ/2)+7*(zg/2)+(-2)*((zR-zT)/2)+2*(zX/2)+(-6)*(NN/2)+2*((zm+1)/2)+3*(zi)+(-2)*(zH)+(zv)+(-2)*((zR-zT)/4)∨0≤3*(za/2)+2*(za%2)+(-6)*(zd)+(-3)*(zF)+(-5)*(KQ/2)+(-7)*(zg/2)+2*((zR-zT)/2)+(-2)*(zX/2)+6*(NN/2)+(-2)*((zm+1)/2)+(-3)*(zi)+2*(zH)+(-1)*(zv)+2*((zR-zT)/4)+(-1)):=OB ca
 have BeU:(0≤7*(za/2)+3*(za%2)+(-16)*(zd)+(-8)*(zF)+(-15)*(KQ/2)+(-18)*(zg/2)+((zR-zT)/2)+(-6)*(zX/2)+(-1)*(zY/2)+15*(NN/2)+2*((zm+1)/2)+(-5)*(zi)+2*(zH)+(-1)*(zv)+(-1)*((zR-zT)/4)+(-1)∨0≤(-7)*(za/2)+(-3)*(za%2)+16*(zd)+8*(zF)+15*(KQ/2)+18*(zg/2)+(-1)*((zR-zT)/2)+6*(zX/2)+(zY/2)+(-15)*(NN/2)+(-2)*((zm+1)/2)+5*(zi)+(-2)*(zH)+(zv)+((zR-zT)/4)):=OB ca
 have BeV:(0≤7*(za/2)+3*(za%2)+(-14)*(zd)+(-6)*(zF)+(-15)*(KQ/2)+(-14)*(zg/2)+((zR-zT)/2)+(-6)*(zX/2)+(-1)*(zY/2)+15*(NN/2)+(-5)*(zi)+2*(zH)+(-1)*(zv)+(-1)*((zR-zT)/4)∨0≤(-7)*(za/2)+(-3)*(za%2)+14*(zd)+6*(zF)+15*(KQ/2)+14*(zg/2)+(-1)*((zR-zT)/2)+6*(zX/2)+(zY/2)+(-15)*(NN/2)+5*(zi)+(-2)*(zH)+(zv)+((zR-zT)/4)+(-1)):=OB ca
 have Biz:(0≤(za/2)+(za%2)+(-10)*(zd)+(-4)*(zF)+(-15)*(KQ/2)+(-14)*(zg/2)+((zR-zT)/2)+(-6)*(zX/2)+(-1)*(zY/2)+15*(NN/2)+2*(zm)+(-2)*(ze)+(-2)*(zi)+2*(zH)+4*((za+ze-zi-zm)/2)+(-1)*(zv)+(-1)*((zR-zT)/4)+(-1)∨0≤(-1)*(za/2)+(-1)*(za%2)+10*(zd)+4*(zF)+15*(KQ/2)+14*(zg/2)+(-1)*((zR-zT)/2)+6*(zX/2)+(zY/2)+(-15)*(NN/2)+(-2)*(zm)+2*(ze)+2*(zi)+(-2)*(zH)+(-4)*((za+ze-zi-zm)/2)+(zv)+((zR-zT)/4)):=OB ca
 have Bnv:(0≤5*(za/2)+3*(za%2)+(-16)*(zd)+(-8)*(zF)+(-15)*(KQ/2)+(-15)*(zg/2)+((zR-zT)/2)+(-6)*(zX/2)+(-1)*(zY/2)+16*(NN/2)+(zm)+((zm+1)/2)+(-1)*(ze)+(-4)*(zi)+2*(zH)+3*((za+ze-zi-zm)/2)+(-1)*(zv)+(-1)*((zR-zT)/4)+(-2)∨0≤(-5)*(za/2)+(-3)*(za%2)+16*(zd)+8*(zF)+15*(KQ/2)+15*(zg/2)+(-1)*((zR-zT)/2)+6*(zX/2)+(zY/2)+(-16)*(NN/2)+(-1)*(zm)+(-1)*((zm+1)/2)+(ze)+4*(zi)+(-2)*(zH)+(-3)*((za+ze-zi-zm)/2)+(zv)+((zR-zT)/4)+1):=OB ca
 have Bnw:(0≤7*(za/2)+3*(za%2)+(-14)*(zd)+(-7)*(zF)+(-15)*(KQ/2)+(-14)*(zg/2)+((zR-zT)/2)+(-6)*(zX/2)+(-1)*(zY/2)+15*(NN/2)+((zm+1)/2)+(-5)*(zi)+2*(zH)+((za+ze-zi-zm)/2)+(-1)*(zv)+(-1)*((zR-zT)/4)+(-1)∨0≤(-7)*(za/2)+(-3)*(za%2)+14*(zd)+7*(zF)+15*(KQ/2)+14*(zg/2)+(-1)*((zR-zT)/2)+6*(zX/2)+(zY/2)+(-15)*(NN/2)+(-1)*((zm+1)/2)+5*(zi)+(-2)*(zH)+(-1)*((za+ze-zi-zm)/2)+(zv)+((zR-zT)/4)):=OB ca
 have Bnx:(0≤11*(za/2)+(-54)*(za%2)+13*(zd)+7*(zF)+12*(KQ/2)+12*(zg/2)+6*(zX/2)+(-12)*(NN/2)+(-16)*(zm)+80*((zm+1)/2)+(-2)*(zs)+4*(ze)+(zi)+(-6)*(zH)+48*((za+ze-zi-zm)/2)+(-2)∨0≤(-11)*(za/2)+54*(za%2)+(-13)*(zd)+(-7)*(zF)+(-12)*(KQ/2)+(-12)*(zg/2)+(-6)*(zX/2)+12*(NN/2)+16*(zm)+(-80)*((zm+1)/2)+2*(zs)+(-4)*(ze)+(-1)*(zi)+6*(zH)+(-48)*((za+ze-zi-zm)/2)+1):=OB ca
 have Bny:(0≤2*(za/2)+(za%2)+(-4)*(zd)+(-2)*(zF)+(-3)*(KQ/2)+(-4)*(zg/2)+((zR-zT)/2)+(-1)*(zX/2)+(-1)*(zY/2)+4*(NN/2)+(-1)*(zm)+2*((zm+1)/2)+(ze)+(-1)*(zi)+(-1)*(zH)+(-1)*((zR-zT)/4)+(-2)∨0≤(-2)*(za/2)+(-1)*(za%2)+4*(zd)+2*(zF)+3*(KQ/2)+4*(zg/2)+(-1)*((zR-zT)/2)+(zX/2)+(zY/2)+(-4)*(NN/2)+(zm)+(-2)*((zm+1)/2)+(-1)*(ze)+(zi)+(zH)+((zR-zT)/4)+1):=OB ca
 have Bnz:(0≤52*(za/2)+8*(za%2)+39*(zd)+18*(zF)+8*(KQ/2)+(-6)*(zg/2)+4*((zR-zT)/2)+6*(zX/2)+(-2)*(zY/2)+(-4)*(NN/2)+(-17)*(zm)+2*((zm+1)/2)+(-4)*(zs)+17*(ze)+(-3)*(zi)+(-8)*(zH)+(-32)*((za+ze-zi-zm)/2)+(-2)*((zR-zT)/4)+4∨0≤(-52)*(za/2)+(-8)*(za%2)+(-39)*(zd)+(-18)*(zF)+(-8)*(KQ/2)+6*(zg/2)+(-4)*((zR-zT)/2)+(-6)*(zX/2)+2*(zY/2)+4*(NN/2)+17*(zm)+(-2)*((zm+1)/2)+4*(zs)+(-17)*(ze)+3*(zi)+8*(zH)+32*((za+ze-zi-zm)/2)+2*((zR-zT)/4)+(-5)):=OB ca
 have Bn0:(0≤(-3)*((zR-zT)/2)+(zm)+(-1)∨0≤3*((zR-zT)/2)+(-1)*(zm)):=OB ca
 have Bn1:(0≤(zX/2)+(zv)+1∨0≤(-1)*(zX/2)+(-1)*(zv)+(-2)):=OB ca
 have Bn2:(0≤(-2)*(za/2)+(-1)*(za%2)+5*(zd)+2*(zF)+5*(KQ/2)+5*(zg/2)+(-1)*((zR-zT)/2)+2*(zX/2)+(-5)*(NN/2)+(-1)*(zm)+((zm+1)/2)+(ze)+(zi)+(-2)*(zH)+(-1)*((za+ze-zi-zm)/2)∨0≤2*(za/2)+(za%2)+(-5)*(zd)+(-2)*(zF)+(-5)*(KQ/2)+(-5)*(zg/2)+((zR-zT)/2)+(-2)*(zX/2)+5*(NN/2)+(zm)+(-1)*((zm+1)/2)+(-1)*(ze)+(-1)*(zi)+2*(zH)+((za+ze-zi-zm)/2)+(-1)):=OB ca
 have Bn3:(0≤(-6)*(za/2)+(-81)*(za%2)+(-47)*(zd)+(-23)*(zF)+(-49)*(KQ/2)+(-52)*(zg/2)+5*((zR-zT)/2)+(-45)*(zY/2)+65*(NN/2)+(-50)*(zm)+156*((zm+1)/2)+(-10)*(zs)+50*(ze)+(-49)*(zi)+(-6)*(zH)+56*((za+ze-zi-zm)/2)+15*(zv)+25*((zR-zT)/4)+28∨0≤6*(za/2)+81*(za%2)+47*(zd)+23*(zF)+49*(KQ/2)+52*(zg/2)+(-5)*((zR-zT)/2)+45*(zY/2)+(-65)*(NN/2)+50*(zm)+(-156)*((zm+1)/2)+10*(zs)+(-50)*(ze)+49*(zi)+6*(zH)+(-56)*((za+ze-zi-zm)/2)+(-15)*(zv)+(-25)*((zR-zT)/4)+(-29)):=OB ca
 have Bn4:(0≤(-18)*(za/2)+(-48)*(za%2)+4*(zd)+2*(zF)+(-2)*(KQ/2)+(-3)*(zg/2)+3*((zR-zT)/2)+12*(zX/2)+(-23)*(zY/2)+10*(NN/2)+(-23)*(zm)+78*((zm+1)/2)+(-10)*(zs)+23*(ze)+(-12)*(zi)+(-17)*(zH)+32*((za+ze-zi-zm)/2)+7*(zv)+12*((zR-zT)/4)+13∨0≤18*(za/2)+48*(za%2)+(-4)*(zd)+(-2)*(zF)+2*(KQ/2)+3*(zg/2)+(-3)*((zR-zT)/2)+(-12)*(zX/2)+23*(zY/2)+(-10)*(NN/2)+23*(zm)+(-78)*((zm+1)/2)+10*(zs)+(-23)*(ze)+12*(zi)+17*(zH)+(-32)*((za+ze-zi-zm)/2)+(-7)*(zv)+(-12)*((zR-zT)/4)+(-14)):=OB ca
 have Bn5:(0≤2*(NN/2)+((za+ze-zi-zm)/2)∨0≤(-2)*(NN/2)+(-1)*((za+ze-zi-zm)/2)+(-1)):=OB ca
 have Bn6:(0≤9*(za/2)+5*(za%2)+(-10)*(zd)+(-4)*(zF)+(-15)*(KQ/2)+(-14)*(zg/2)+((zR-zT)/2)+(-6)*(zX/2)+(-1)*(zY/2)+15*(NN/2)+(-2)*(zm)+2*(ze)+(-5)*(zi)+2*(zH)+(-4)*((za+ze-zi-zm)/2)+(-1)*(zv)+(-1)*((zR-zT)/4)+(-1)∨0≤(-9)*(za/2)+(-5)*(za%2)+10*(zd)+4*(zF)+15*(KQ/2)+14*(zg/2)+(-1)*((zR-zT)/2)+6*(zX/2)+(zY/2)+(-15)*(NN/2)+2*(zm)+(-2)*(ze)+5*(zi)+(-2)*(zH)+4*((za+ze-zi-zm)/2)+(zv)+((zR-zT)/4)):=OB ca
 have Bn7:(0≤7*(za/2)+2*(za%2)+(-6)*(zd)+(-3)*(zF)+(-7)*(KQ/2)+(-3)*(zg/2)+((zR-zT)/2)+(-2)*(zX/2)+(-1)*(zY/2)+6*(NN/2)+(-1)*(zm)+((zm+1)/2)+(ze)+(-2)*(zi)+(-1)*((za+ze-zi-zm)/2)+(-1)*((zR-zT)/4)+(-1)∨0≤(-7)*(za/2)+(-2)*(za%2)+6*(zd)+3*(zF)+7*(KQ/2)+3*(zg/2)+(-1)*((zR-zT)/2)+2*(zX/2)+(zY/2)+(-6)*(NN/2)+(zm)+(-1)*((zm+1)/2)+(-1)*(ze)+2*(zi)+((za+ze-zi-zm)/2)+((zR-zT)/4)):=OB ca
 have Bn8:(0≤6*(za/2)+2*(za%2)+(-12)*(zd)+(-6)*(zF)+(-11)*(KQ/2)+(-10)*(zg/2)+2*((zR-zT)/2)+(-4)*(zX/2)+(-1)*(zY/2)+12*(NN/2)+(zm)+((zm+1)/2)+(-1)*(ze)+(-2)*(zi)+(zH)+3*((za+ze-zi-zm)/2)+(-2)*((zR-zT)/4)+(-2)∨0≤(-6)*(za/2)+(-2)*(za%2)+12*(zd)+6*(zF)+11*(KQ/2)+10*(zg/2)+(-2)*((zR-zT)/2)+4*(zX/2)+(zY/2)+(-12)*(NN/2)+(-1)*(zm)+(-1)*((zm+1)/2)+(ze)+2*(zi)+(-1)*(zH)+(-3)*((za+ze-zi-zm)/2)+2*((zR-zT)/4)+1):=OB ca
 have BtQ:(0≤(-3)*(za/2)+(-2)*(za%2)+2*(zd)+(zF)+4*(zg/2)+(-2)*((zR-zT)/2)+(-2)*(NN/2)+(zm)+((zm+1)/2)+(-1)*(ze)+2*(zi)+((za+ze-zi-zm)/2)∨0≤3*(za/2)+2*(za%2)+(-2)*(zd)+(-1)*(zF)+(-4)*(zg/2)+2*((zR-zT)/2)+2*(NN/2)+(-1)*(zm)+(-1)*((zm+1)/2)+(ze)+(-2)*(zi)+(-1)*((za+ze-zi-zm)/2)+(-1)):=OB ca
 have BtR:(0≤(za/2)+(-1)*(zm)+((zm+1)/2)+(ze)+(-1)*((za+ze-zi-zm)/2)+(-1)∨0≤(-1)*(za/2)+(zm)+(-1)*((zm+1)/2)+(-1)*(ze)+((za+ze-zi-zm)/2)):=OB ca
 have BtS:(0≤(-2)*(KQ/2)+2*(zg/2)+(-1)∨0≤2*(KQ/2)+(-2)*(zg/2)):=OB ca
 have BtT:(0≤(za%2)∨0≤(-1)*(za%2)+(-1)):=OB ca
 have BtU:(0≤9*(za/2)+5*(za%2)+(-14)*(zd)+(-6)*(zF)+(-15)*(KQ/2)+(-14)*(zg/2)+((zR-zT)/2)+(-6)*(zX/2)+(-1)*(zY/2)+15*(NN/2)+(-2)*(zm)+2*((zm+1)/2)+(-5)*(zi)+2*(zH)+(-2)*((za+ze-zi-zm)/2)+(-1)*(zv)+(-1)*((zR-zT)/4)+(-2)∨0≤(-9)*(za/2)+(-5)*(za%2)+14*(zd)+6*(zF)+15*(KQ/2)+14*(zg/2)+(-1)*((zR-zT)/2)+6*(zX/2)+(zY/2)+(-15)*(NN/2)+2*(zm)+(-2)*((zm+1)/2)+5*(zi)+(-2)*(zH)+2*((za+ze-zi-zm)/2)+(zv)+((zR-zT)/4)+1):=OB ca
 have BtV:(0≤(-3)*(za/2)+(-1)*(za%2)+4*(zd)+2*(zF)+5*(KQ/2)+3*(zg/2)+(-1)*((zR-zT)/2)+2*(zX/2)+(-5)*(NN/2)+((zm+1)/2)+2*(zi)+(-2)*(zH)+(-1)∨0≤3*(za/2)+(za%2)+(-4)*(zd)+(-2)*(zF)+(-5)*(KQ/2)+(-3)*(zg/2)+((zR-zT)/2)+(-2)*(zX/2)+5*(NN/2)+(-1)*((zm+1)/2)+(-2)*(zi)+2*(zH)):=OB ca
 have BtW:(0≤(za/2)+(-1)*(zd)+(-2)*(zg/2)+(-1)∨0≤(-1)*(za/2)+(zd)+2*(zg/2)):=OB ca
 have BtX:(0≤(-1)*(zd)+(-1)*(zF)+(-2)*(zg/2)+((zm+1)/2)+(-1)∨0≤(zd)+(zF)+2*(zg/2)+(-1)*((zm+1)/2)):=OB ca
 have B7L:(0≤(-4)*(za/2)+(-2)*(za%2)+4*(zd)+2*(zF)+4*(KQ/2)+4*(zg/2)+(-4)*((zR-zT)/2)+(-4)*(NN/2)+2*(zm)+(-1)*(ze)+2*(zi)∨0≤4*(za/2)+2*(za%2)+(-4)*(zd)+(-2)*(zF)+(-4)*(KQ/2)+(-4)*(zg/2)+4*((zR-zT)/2)+4*(NN/2)+(-2)*(zm)+(ze)+(-2)*(zi)+(-1)):=OB ca
 have B7M:(0≤7*(za/2)+4*(za%2)+(-12)*(zd)+(-5)*(zF)+(-11)*(KQ/2)+(-12)*(zg/2)+((zR-zT)/2)+(-6)*(zX/2)+(zY/2)+11*(NN/2)+(-2)*(zm)+2*((zm+1)/2)+(zs)+(-5)*(zi)+2*(zH)+(-2)*((za+ze-zi-zm)/2)+(-1)*(zv)+(-1)*((zR-zT)/4)+(-1)∨0≤(-7)*(za/2)+(-4)*(za%2)+12*(zd)+5*(zF)+11*(KQ/2)+12*(zg/2)+(-1)*((zR-zT)/2)+6*(zX/2)+(-1)*(zY/2)+(-11)*(NN/2)+2*(zm)+(-2)*((zm+1)/2)+(-1)*(zs)+5*(zi)+(-2)*(zH)+2*((za+ze-zi-zm)/2)+(zv)+((zR-zT)/4)):=OB ca
 have B7N:(0≤(-1)*(za/2)+(-1)*(za%2)+2*(zd)+2*(zF)+(zi)∨0≤(za/2)+(za%2)+(-2)*(zd)+(-2)*(zF)+(-1)*(zi)+(-1)):=OB ca
 have B7O:(0≤(-1)*(za%2)+(zd)+(zF)+(-1)*(KQ/2)+(-1)*(zg/2)+((zR-zT)/2)+(NN/2)+(zi)+(-1)*((zR-zT)/4)∨0≤(za%2)+(-1)*(zd)+(-1)*(zF)+(KQ/2)+(zg/2)+(-1)*((zR-zT)/2)+(-1)*(NN/2)+(-1)*(zi)+((zR-zT)/4)+(-1)):=OB ca
 have B7P:(0≤(za/2)+(-1)*(zm)+((zm+1)/2)+(-1)*((za+ze-zi-zm)/2)∨0≤(-1)*(za/2)+(zm)+(-1)*((zm+1)/2)+((za+ze-zi-zm)/2)+(-1)):=OB ca
 have B7Q:(0≤(zd)+(zF)+(-1)*(KQ/2)+(-1)*(zg/2)+((zR-zT)/2)+(NN/2)+(zi)+(-1)*((zR-zT)/4)+(-1)∨0≤(-1)*(zd)+(-1)*(zF)+(KQ/2)+(zg/2)+(-1)*((zR-zT)/2)+(-1)*(NN/2)+(-1)*(zi)+((zR-zT)/4)):=OB ca
 have CFQ:(0≤3*(za/2)+(-8)*(zd)+(-3)*(zF)+(-11)*(KQ/2)+(-12)*(zg/2)+((zR-zT)/2)+(-6)*(zX/2)+(zY/2)+11*(NN/2)+(zs)+(-3)*(zi)+2*(zH)+(-1)*(zv)+(-1)*((zR-zT)/4)+1∨0≤(-3)*(za/2)+8*(zd)+3*(zF)+11*(KQ/2)+12*(zg/2)+(-1)*((zR-zT)/2)+6*(zX/2)+(-1)*(zY/2)+(-11)*(NN/2)+(-1)*(zs)+3*(zi)+(-2)*(zH)+(zv)+((zR-zT)/4)+(-2)):=OB ca
 have CFR:(0≤(-4)*(za/2)+(-2)*(za%2)+6*(zd)+3*(zF)+6*(KQ/2)+6*(zg/2)+(-1)*((zR-zT)/2)+2*(zX/2)+(-6)*(NN/2)+2*(zi)+(-2)*(zH)+(-1)∨0≤4*(za/2)+2*(za%2)+(-6)*(zd)+(-3)*(zF)+(-6)*(KQ/2)+(-6)*(zg/2)+((zR-zT)/2)+(-2)*(zX/2)+6*(NN/2)+(-2)*(zi)+2*(zH)):=OB ca
 have CFS:(0≤(-6)*(za/2)+(-3)*(za%2)+9*(zd)+5*(zF)+9*(KQ/2)+9*(zg/2)+(-5)*((zR-zT)/2)+2*(zX/2)+(-9)*(NN/2)+(zm)+((zm+1)/2)+(ze)+2*(zi)+(-3)*(zH)+(-1)*((za+ze-zi-zm)/2)∨0≤6*(za/2)+3*(za%2)+(-9)*(zd)+(-5)*(zF)+(-9)*(KQ/2)+(-9)*(zg/2)+5*((zR-zT)/2)+(-2)*(zX/2)+9*(NN/2)+(-1)*(zm)+(-1)*((zm+1)/2)+(-1)*(ze)+(-2)*(zi)+3*(zH)+((za+ze-zi-zm)/2)+(-1)):=OB ca
 have CFT:(0≤13*(za/2)+7*(za%2)+(-16)*(zd)+(-6)*(zF)+(-17)*(KQ/2)+(-16)*(zg/2)+((zR-zT)/2)+(-6)*(zX/2)+(-1)*(zY/2)+17*(NN/2)+(-2)*(zm)+2*(ze)+(-7)*(zi)+2*(zH)+(-4)*((za+ze-zi-zm)/2)+(-1)*(zv)+(-1)*((zR-zT)/4)+(-1)∨0≤(-13)*(za/2)+(-7)*(za%2)+16*(zd)+6*(zF)+17*(KQ/2)+16*(zg/2)+(-1)*((zR-zT)/2)+6*(zX/2)+(zY/2)+(-17)*(NN/2)+2*(zm)+(-2)*(ze)+7*(zi)+(-2)*(zH)+4*((za+ze-zi-zm)/2)+(zv)+((zR-zT)/4)):=OB ca
 have CPT:(0≤9*(za/2)+5*(za%2)+(-16)*(zd)+(-8)*(zF)+(-17)*(KQ/2)+(-16)*(zg/2)+((zR-zT)/2)+(-6)*(zX/2)+(-1)*(zY/2)+17*(NN/2)+(-5)*(zi)+2*(zH)+(-1)*(zv)+(-1)*((zR-zT)/4)+(-1)∨0≤(-9)*(za/2)+(-5)*(za%2)+16*(zd)+8*(zF)+17*(KQ/2)+16*(zg/2)+(-1)*((zR-zT)/2)+6*(zX/2)+(zY/2)+(-17)*(NN/2)+5*(zi)+(-2)*(zH)+(zv)+((zR-zT)/4)):=OB ca
 have CaI:(0≤(-3)*(za/2)+(-2)*(za%2)+5*(zd)+2*(zF)+5*(KQ/2)+9*(zg/2)+(-1)*((zR-zT)/2)+2*(zX/2)+(-5)*(NN/2)+2*(zi)+(-2)*(zH)∨0≤3*(za/2)+2*(za%2)+(-5)*(zd)+(-2)*(zF)+(-5)*(KQ/2)+(-9)*(zg/2)+((zR-zT)/2)+(-2)*(zX/2)+5*(NN/2)+(-2)*(zi)+2*(zH)+(-1)):=OB ca
 have Cmo:(0≤(-1)*(za/2)+(-1)*(za%2)+2*(zd)+(zF)+2*(KQ/2)+4*(zg/2)+(zX/2)+(-2)*(NN/2)+(zi)+(-1)*(zH)+(-1)∨0≤(za/2)+(za%2)+(-2)*(zd)+(-1)*(zF)+(-2)*(KQ/2)+(-4)*(zg/2)+(-1)*(zX/2)+2*(NN/2)+(-1)*(zi)+(zH)):=OB ca
 have Cmp:(0≤9*(za/2)+5*(za%2)+(-14)*(zd)+(-8)*(zF)+(-15)*(KQ/2)+(-6)*(zg/2)+((zR-zT)/2)+(-6)*(zX/2)+(-1)*(zY/2)+15*(NN/2)+(-2)*(zm)+2*((zm+1)/2)+2*(ze)+(-7)*(zi)+(zH)+(-2)*((za+ze-zi-zm)/2)+(-1)*(zv)+(-1)*((zR-zT)/4)+(-1)∨0≤(-9)*(za/2)+(-5)*(za%2)+14*(zd)+8*(zF)+15*(KQ/2)+6*(zg/2)+(-1)*((zR-zT)/2)+6*(zX/2)+(zY/2)+(-15)*(NN/2)+2*(zm)+(-2)*((zm+1)/2)+(-2)*(ze)+7*(zi)+(-1)*(zH)+2*((za+ze-zi-zm)/2)+(zv)+((zR-zT)/4)):=OB ca
 have Cmq:(0≤(-2)*(za/2)+(-1)*(za%2)+4*(zd)+2*(zF)+3*(KQ/2)+5*(zg/2)+(-4)*((zR-zT)/2)+(-3)*(NN/2)+(zm)+2*(zi)∨0≤2*(za/2)+(za%2)+(-4)*(zd)+(-2)*(zF)+(-3)*(KQ/2)+(-5)*(zg/2)+4*((zR-zT)/2)+3*(NN/2)+(-1)*(zm)+(-2)*(zi)+(-1)):=OB ca
 have Cmr:(0≤7*(za/2)+4*(za%2)+(-10)*(zd)+(-5)*(zF)+(-11)*(KQ/2)+(-8)*(zg/2)+((zR-zT)/2)+(-6)*(zX/2)+(zY/2)+11*(NN/2)+(-2)*(zm)+(zs)+(ze)+(-6)*(zi)+2*(zH)+(-1)*(zv)+(-1)*((zR-zT)/4)+(-1)∨0≤(-7)*(za/2)+(-4)*(za%2)+10*(zd)+5*(zF)+11*(KQ/2)+8*(zg/2)+(-1)*((zR-zT)/2)+6*(zX/2)+(-1)*(zY/2)+(-11)*(NN/2)+2*(zm)+(-1)*(zs)+(-1)*(ze)+6*(zi)+(-2)*(zH)+(zv)+((zR-zT)/4)):=OB ca
 have Cms:(0≤2*(za/2)+(za%2)+(zd)+(KQ/2)+5*(zg/2)+(-2)*((zR-zT)/2)+(-1)*(NN/2)+(-1)*(zm)+((zm+1)/2)+(ze)+((zR-zT)/4)∨0≤(-2)*(za/2)+(-1)*(za%2)+(-1)*(zd)+(-1)*(KQ/2)+(-5)*(zg/2)+2*((zR-zT)/2)+(NN/2)+(zm)+(-1)*((zm+1)/2)+(-1)*(ze)+(-1)*((zR-zT)/4)+(-1)):=OB ca
 have Cmt:(0≤9*(za/2)+5*(za%2)+(-13)*(zd)+(-7)*(zF)+(-14)*(KQ/2)+(-9)*(zg/2)+(-1)*((zR-zT)/2)+(-6)*(zX/2)+(-1)*(zY/2)+14*(NN/2)+(-1)*(zm)+((zm+1)/2)+(ze)+(-5)*(zi)+2*(zH)+(-1)*(zv)+(-1)∨0≤(-9)*(za/2)+(-5)*(za%2)+13*(zd)+7*(zF)+14*(KQ/2)+9*(zg/2)+((zR-zT)/2)+6*(zX/2)+(zY/2)+(-14)*(NN/2)+(zm)+(-1)*((zm+1)/2)+(-1)*(ze)+5*(zi)+(-2)*(zH)+(zv)):=OB ca
 have C2n:(0≤2*(za/2)+(za%2)+5*(zd)+4*(zF)+5*(KQ/2)+5*(zg/2)+2*(zX/2)+(-5)*(NN/2)+(-3)*(zm)+3*((zm+1)/2)+2*(ze)+(zi)+(-2)*(zH)+(zv)+(-2)*((zR-zT)/4)+(-1)∨0≤(-2)*(za/2)+(-1)*(za%2)+(-5)*(zd)+(-4)*(zF)+(-5)*(KQ/2)+(-5)*(zg/2)+(-2)*(zX/2)+5*(NN/2)+3*(zm)+(-3)*((zm+1)/2)+(-2)*(ze)+(-1)*(zi)+2*(zH)+(-1)*(zv)+2*((zR-zT)/4)):=OB ca
 have C2o:(0≤13*(za/2)+7*(za%2)+(-13)*(zd)+(-6)*(zF)+(-15)*(KQ/2)+(-10)*(zg/2)+3*((zR-zT)/2)+(-5)*(zX/2)+(-1)*(zY/2)+15*(NN/2)+(-3)*(zm)+2*((zm+1)/2)+2*(ze)+(-5)*(zi)+(zH)+(zv)+(-4)*((zR-zT)/4)+(-2)∨0≤(-13)*(za/2)+(-7)*(za%2)+13*(zd)+6*(zF)+15*(KQ/2)+10*(zg/2)+(-3)*((zR-zT)/2)+5*(zX/2)+(zY/2)+(-15)*(NN/2)+3*(zm)+(-2)*((zm+1)/2)+(-2)*(ze)+5*(zi)+(-1)*(zH)+(-1)*(zv)+4*((zR-zT)/4)+1):=OB ca
 have C2p:(0≤(-4)*(za/2)+(-2)*(za%2)+4*(zd)+2*(zF)+3*(KQ/2)+5*(zg/2)+(-4)*((zR-zT)/2)+(-3)*(NN/2)+2*(zm)+(-1)*(ze)+3*(zi)+((za+ze-zi-zm)/2)∨0≤4*(za/2)+2*(za%2)+(-4)*(zd)+(-2)*(zF)+(-3)*(KQ/2)+(-5)*(zg/2)+4*((zR-zT)/2)+3*(NN/2)+(-2)*(zm)+(ze)+(-3)*(zi)+(-1)*((za+ze-zi-zm)/2)+(-1)):=OB ca
 have C2q:(0≤3*(za/2)+2*(za%2)+(-10)*(zd)+(-5)*(zF)+(-11)*(KQ/2)+(-8)*(zg/2)+((zR-zT)/2)+(-6)*(zX/2)+(zY/2)+11*(NN/2)+(zs)+(-5)*(zi)+(zH)+2*((za+ze-zi-zm)/2)+(-1)*(zv)+(-1)*((zR-zT)/4)+(-1)∨0≤(-3)*(za/2)+(-2)*(za%2)+10*(zd)+5*(zF)+11*(KQ/2)+8*(zg/2)+(-1)*((zR-zT)/2)+6*(zX/2)+(-1)*(zY/2)+(-11)*(NN/2)+(-1)*(zs)+5*(zi)+(-1)*(zH)+(-2)*((za+ze-zi-zm)/2)+(zv)+((zR-zT)/4)):=OB ca
 have C2r:(0≤(-1)*(za/2)+(-1)*(za%2)+7*(zd)+5*(zF)+7*(KQ/2)+7*(zg/2)+(-2)*((zR-zT)/2)+2*(zX/2)+(-7)*(NN/2)+(-2)*(zm)+4*((zm+1)/2)+(ze)+2*(zi)+(-2)*(zH)+(-3)*((za+ze-zi-zm)/2)+(zv)+(-2)*((zR-zT)/4)∨0≤(za/2)+(za%2)+(-7)*(zd)+(-5)*(zF)+(-7)*(KQ/2)+(-7)*(zg/2)+2*((zR-zT)/2)+(-2)*(zX/2)+7*(NN/2)+2*(zm)+(-4)*((zm+1)/2)+(-1)*(ze)+(-2)*(zi)+2*(zH)+3*((za+ze-zi-zm)/2)+(-1)*(zv)+2*((zR-zT)/4)+(-1)):=OB ca
 have DKU:(0≤13*(za/2)+7*(za%2)+(-16)*(zd)+(-8)*(zF)+(-17)*(KQ/2)+(-16)*(zg/2)+((zR-zT)/2)+(-6)*(zX/2)+(-1)*(zY/2)+17*(NN/2)+(-2)*(zm)+2*(ze)+(-7)*(zi)+2*(zH)+(-4)*((za+ze-zi-zm)/2)+(-1)*(zv)+(-1)*((zR-zT)/4)+(-1)∨0≤(-13)*(za/2)+(-7)*(za%2)+16*(zd)+8*(zF)+17*(KQ/2)+16*(zg/2)+(-1)*((zR-zT)/2)+6*(zX/2)+(zY/2)+(-17)*(NN/2)+2*(zm)+(-2)*(ze)+7*(zi)+(-2)*(zH)+4*((za+ze-zi-zm)/2)+(zv)+((zR-zT)/4)):=OB ca
 have DKV:(0≤(-8)*(za/2)+(-4)*(za%2)+10*(zd)+5*(zF)+7*(KQ/2)+13*(zg/2)+(-3)*((zR-zT)/2)+2*(zX/2)+(-7)*(NN/2)+2*(zm)+(-2)*(ze)+5*(zi)+(-2)*(zH)+3*((za+ze-zi-zm)/2)+(zv)+(-2)*((zR-zT)/4)∨0≤8*(za/2)+4*(za%2)+(-10)*(zd)+(-5)*(zF)+(-7)*(KQ/2)+(-13)*(zg/2)+3*((zR-zT)/2)+(-2)*(zX/2)+7*(NN/2)+(-2)*(zm)+2*(ze)+(-5)*(zi)+2*(zH)+(-3)*((za+ze-zi-zm)/2)+(-1)*(zv)+2*((zR-zT)/4)+(-1)):=OB ca
 have DKW:(0≤(-8)*(za/2)+(-4)*(za%2)+7*(zd)+2*(zF)+7*(KQ/2)+19*(zg/2)+(-3)*((zR-zT)/2)+2*(zX/2)+(-7)*(NN/2)+2*(zm)+3*((zm+1)/2)+(-2)*(ze)+5*(zi)+(-2)*(zH)+3*((za+ze-zi-zm)/2)+(zv)+(-2)*((zR-zT)/4)∨0≤8*(za/2)+4*(za%2)+(-7)*(zd)+(-2)*(zF)+(-7)*(KQ/2)+(-19)*(zg/2)+3*((zR-zT)/2)+(-2)*(zX/2)+7*(NN/2)+(-2)*(zm)+(-3)*((zm+1)/2)+2*(ze)+(-5)*(zi)+2*(zH)+(-3)*((za+ze-zi-zm)/2)+(-1)*(zv)+2*((zR-zT)/4)+(-1)):=OB ca
 have DKX:(0≤26*(za/2)+13*(za%2)+6*(zd)+3*(zF)+5*(KQ/2)+7*(zg/2)+6*((zR-zT)/2)+(-5)*(NN/2)+(-18)*(zm)+11*((zm+1)/2)+13*(ze)+(-9)*(zi)+(-3)*(zH)+(-27)*((za+ze-zi-zm)/2)+4*(zv)+(-8)*((zR-zT)/4)+(-3)∨0≤(-26)*(za/2)+(-13)*(za%2)+(-6)*(zd)+(-3)*(zF)+(-5)*(KQ/2)+(-7)*(zg/2)+(-6)*((zR-zT)/2)+5*(NN/2)+18*(zm)+(-11)*((zm+1)/2)+(-13)*(ze)+9*(zi)+3*(zH)+27*((za+ze-zi-zm)/2)+(-4)*(zv)+8*((zR-zT)/4)+2):=OB ca
 have DKY:(0≤((zm+1)/2)+(-1)∨0≤(-1)*((zm+1)/2)):=OB ca
 have DKZ:(0≤(ze)+(-2)∨0≤(-1)*(ze)+1):=OB ca
 have DKa:(0≤(-4)*(za/2)+(-2)*(za%2)+4*(zd)+2*(zF)+4*(KQ/2)+4*(zg/2)+(-4)*((zR-zT)/2)+(-4)*(NN/2)+2*(zm)+2*(zi)+(-1)∨0≤4*(za/2)+2*(za%2)+(-4)*(zd)+(-2)*(zF)+(-4)*(KQ/2)+(-4)*(zg/2)+4*((zR-zT)/2)+4*(NN/2)+(-2)*(zm)+(-2)*(zi)):=OB ca
 have DKb:(0≤(-2)*(za/2)+(-1)*(za%2)+2*(zd)+(zF)+2*(KQ/2)+2*(zg/2)+(-2)*((zR-zT)/2)+(-2)*(NN/2)+(zm)+(zi)+(-1)∨0≤2*(za/2)+(za%2)+(-2)*(zd)+(-1)*(zF)+(-2)*(KQ/2)+(-2)*(zg/2)+2*((zR-zT)/2)+2*(NN/2)+(-1)*(zm)+(-1)*(zi)):=OB ca
 have DKc:(0≤3*(zd)+(zF)+(KQ/2)+9*(zg/2)+(-1)*((zR-zT)/2)+(-1)*(NN/2)+(-1)*(zm)+((zm+1)/2)+(ze)+(-2)*((za+ze-zi-zm)/2)+(-1)∨0≤(-3)*(zd)+(-1)*(zF)+(-1)*(KQ/2)+(-9)*(zg/2)+((zR-zT)/2)+(NN/2)+(zm)+(-1)*((zm+1)/2)+(-1)*(ze)+2*((za+ze-zi-zm)/2)):=OB ca
 have DKd:(0≤3*(zd)+2*(zF)+(KQ/2)+(zg/2)+(-1)*((zR-zT)/2)+(-1)*(NN/2)+(-1)*(zm)+((zm+1)/2)+(ze)+(-1)∨0≤(-3)*(zd)+(-2)*(zF)+(-1)*(KQ/2)+(-1)*(zg/2)+((zR-zT)/2)+(NN/2)+(zm)+(-1)*((zm+1)/2)+(-1)*(ze)):=OB ca
 have DKe:(0≤4*(zg/2)+(-1)∨0≤(-4)*(zg/2)):=OB ca
 have DKf:(0≤2*(zg/2)+(-1)∨0≤(-2)*(zg/2)):=OB ca
 have DKg:(0≤5*(za/2)+5*(za%2)+(-10)*(zd)+(-4)*(zF)+(-15)*(KQ/2)+(-14)*(zg/2)+((zR-zT)/2)+(-6)*(zX/2)+(-1)*(zY/2)+15*(NN/2)+(-3)*(zi)+2*(zH)+(-1)*(zv)+(-1)*((zR-zT)/4)+(-3)∨0≤(-5)*(za/2)+(-5)*(za%2)+10*(zd)+4*(zF)+15*(KQ/2)+14*(zg/2)+(-1)*((zR-zT)/2)+6*(zX/2)+(zY/2)+(-15)*(NN/2)+3*(zi)+(-2)*(zH)+(zv)+((zR-zT)/4)+2):=OB ca
 have DKh:(0≤(-1)*(za/2)+(-1)*(za%2)+2*(zd)+2*(zF)+(zi)+(-1)∨0≤(za/2)+(za%2)+(-2)*(zd)+(-2)*(zF)+(-1)*(zi)):=OB ca
 have DKi:(0≤2*(zd)+(zF)+2*(KQ/2)+2*(zg/2)+(zX/2)+(-2)*(NN/2)+(-1)*(zm)+((zm+1)/2)+(ze)+(-1)*(zH)+(-1)*((za+ze-zi-zm)/2)+(-1)∨0≤(-2)*(zd)+(-1)*(zF)+(-2)*(KQ/2)+(-2)*(zg/2)+(-1)*(zX/2)+2*(NN/2)+(zm)+(-1)*((zm+1)/2)+(-1)*(ze)+(zH)+((za+ze-zi-zm)/2)):=OB ca
 have DKj:(0≤2*(zd)+(zF)+(-1)*(zm)+((zm+1)/2)+(-1)*((za+ze-zi-zm)/2)∨0≤(-2)*(zd)+(-1)*(zF)+(zm)+(-1)*((zm+1)/2)+((za+ze-zi-zm)/2)+(-1)):=OB ca
 have DKk:(0≤(-2)*(za/2)+(-1)*(za%2)+5*(zd)+3*(zF)+5*(KQ/2)+5*(zg/2)+(-1)*((zR-zT)/2)+2*(zX/2)+(-5)*(NN/2)+(-1)*(zm)+((zm+1)/2)+(zi)+(-2)*(zH)∨0≤2*(za/2)+(za%2)+(-5)*(zd)+(-3)*(zF)+(-5)*(KQ/2)+(-5)*(zg/2)+((zR-zT)/2)+(-2)*(zX/2)+5*(NN/2)+(zm)+(-1)*((zm+1)/2)+(-1)*(zi)+2*(zH)+(-1)):=OB ca
 have DKl:(0≤(-3)*(za/2)+(-2)*(za%2)+5*(zd)+3*(zF)+5*(KQ/2)+5*(zg/2)+(-1)*((zR-zT)/2)+2*(zX/2)+(-5)*(NN/2)+2*(zi)+(-2)*(zH)∨0≤3*(za/2)+2*(za%2)+(-5)*(zd)+(-3)*(zF)+(-5)*(KQ/2)+(-5)*(zg/2)+((zR-zT)/2)+(-2)*(zX/2)+5*(NN/2)+(-2)*(zi)+2*(zH)+(-1)):=OB ca
 have DKm:(0≤9*(za/2)+5*(za%2)+(-12)*(zd)+(-4)*(zF)+(-15)*(KQ/2)+(-14)*(zg/2)+((zR-zT)/2)+(-6)*(zX/2)+(-1)*(zY/2)+15*(NN/2)+(-2)*(zm)+((zm+1)/2)+(ze)+(-6)*(zi)+2*(zH)+(-3)*((za+ze-zi-zm)/2)+(-1)*(zv)+(-1)*((zR-zT)/4)+(-1)∨0≤(-9)*(za/2)+(-5)*(za%2)+12*(zd)+4*(zF)+15*(KQ/2)+14*(zg/2)+(-1)*((zR-zT)/2)+6*(zX/2)+(zY/2)+(-15)*(NN/2)+2*(zm)+(-1)*((zm+1)/2)+(-1)*(ze)+6*(zi)+(-2)*(zH)+3*((za+ze-zi-zm)/2)+(zv)+((zR-zT)/4)):=OB ca
 have Dgt:(0≤5*(za/2)+3*(za%2)+(-16)*(zd)+(-6)*(zF)+(-17)*(KQ/2)+(-16)*(zg/2)+((zR-zT)/2)+(-6)*(zX/2)+(-1)*(zY/2)+17*(NN/2)+2*(zm)+(-2)*(ze)+(-3)*(zi)+2*(zH)+4*((za+ze-zi-zm)/2)+(-1)*(zv)+(-1)*((zR-zT)/4)+(-1)∨0≤(-5)*(za/2)+(-3)*(za%2)+16*(zd)+6*(zF)+17*(KQ/2)+16*(zg/2)+(-1)*((zR-zT)/2)+6*(zX/2)+(zY/2)+(-17)*(NN/2)+(-2)*(zm)+2*(ze)+3*(zi)+(-2)*(zH)+(-4)*((za+ze-zi-zm)/2)+(zv)+((zR-zT)/4)):=OB ca
 have Dgu:(0≤(-19)*(za/2)+(-10)*(za%2)+37*(zd)+19*(zF)+35*(KQ/2)+34*(zg/2)+((zR-zT)/2)+18*(zX/2)+(-35)*(NN/2)+4*((zm+1)/2)+(-5)*(zs)+(-2)*(ze)+17*(zi)+(-18)*(zH)+4*((za+ze-zi-zm)/2)+(zv)+(-2)*((zR-zT)/4)+(-1)∨0≤19*(za/2)+10*(za%2)+(-37)*(zd)+(-19)*(zF)+(-35)*(KQ/2)+(-34)*(zg/2)+(-1)*((zR-zT)/2)+(-18)*(zX/2)+35*(NN/2)+(-4)*((zm+1)/2)+5*(zs)+2*(ze)+(-17)*(zi)+18*(zH)+(-4)*((za+ze-zi-zm)/2)+(-1)*(zv)+2*((zR-zT)/4)):=OB ca
 have Dgv:(0≤(-2)*(za/2)+(-1)*(za%2)+5*(zd)+2*(zF)+5*(KQ/2)+5*(zg/2)+(-1)*((zR-zT)/2)+2*(zX/2)+(-5)*(NN/2)+(-1)*(zm)+((zm+1)/2)+(ze)+(zi)+(-2)*(zH)+(-1)*((za+ze-zi-zm)/2)+(-1)∨0≤2*(za/2)+(za%2)+(-5)*(zd)+(-2)*(zF)+(-5)*(KQ/2)+(-5)*(zg/2)+((zR-zT)/2)+(-2)*(zX/2)+5*(NN/2)+(zm)+(-1)*((zm+1)/2)+(-1)*(ze)+(-1)*(zi)+2*(zH)+((za+ze-zi-zm)/2)):=OB ca
 have Dgw:(0≤9*(za/2)+5*(za%2)+(-14)*(zd)+(-6)*(zF)+(-15)*(KQ/2)+(-14)*(zg/2)+((zR-zT)/2)+(-6)*(zX/2)+(-1)*(zY/2)+15*(NN/2)+(-1)*(zm)+(ze)+(-6)*(zi)+2*(zH)+(-2)*((za+ze-zi-zm)/2)+(-1)*(zv)+(-1)*((zR-zT)/4)+(-1)∨0≤(-9)*(za/2)+(-5)*(za%2)+14*(zd)+6*(zF)+15*(KQ/2)+14*(zg/2)+(-1)*((zR-zT)/2)+6*(zX/2)+(zY/2)+(-15)*(NN/2)+(zm)+(-1)*(ze)+6*(zi)+(-2)*(zH)+2*((za+ze-zi-zm)/2)+(zv)+((zR-zT)/4)):=OB ca
 have Dgx:(0≤191*(za/2)+58*(za%2)+193*(zd)+99*(zF)+(-16)*(KQ/2)+90*(zg/2)+(-4)*((zR-zT)/2)+10*(zX/2)+(-30)*(zY/2)+16*(NN/2)+(-142)*(zm)+98*((zm+1)/2)+(-8)*(zs)+52*(ze)+(-35)*(zi)+(-12)*(zH)+(-198)*((za+ze-zi-zm)/2)+14*(zv)+10*((zR-zT)/4)+16∨0≤(-191)*(za/2)+(-58)*(za%2)+(-193)*(zd)+(-99)*(zF)+16*(KQ/2)+(-90)*(zg/2)+4*((zR-zT)/2)+(-10)*(zX/2)+30*(zY/2)+(-16)*(NN/2)+142*(zm)+(-98)*((zm+1)/2)+8*(zs)+(-52)*(ze)+35*(zi)+12*(zH)+198*((za+ze-zi-zm)/2)+(-14)*(zv)+(-10)*((zR-zT)/4)+(-17)):=OB ca
 have Dgy:(0≤(-5)*(za/2)+(-6)*(za%2)+13*(zd)+3*(zF)+12*(KQ/2)+12*(zg/2)+6*(zX/2)+(-12)*(NN/2)+(-2)*(zs)+5*(zi)+(-6)*(zH)+3∨0≤5*(za/2)+6*(za%2)+(-13)*(zd)+(-3)*(zF)+(-12)*(KQ/2)+(-12)*(zg/2)+(-6)*(zX/2)+12*(NN/2)+2*(zs)+(-5)*(zi)+6*(zH)+(-4)):=OB ca
 have Dgz:(0≤(zm)+(-2)*((zm+1)/2)∨0≤(-1)*(zm)+2*((zm+1)/2)+(-1)):=OB ca
 have Dg0:(0≤(zm)+(-1)*(zs)+(-1)∨0≤(-1)*(zm)+(zs)):=OB ca
 have Dg1:(0≤(zd)+(zF)+2*(KQ/2)+(zg/2)+(zY/2)+(-2)*(NN/2)+(-1)*((za+ze-zi-zm)/2)+(-1)∨0≤(-1)*(zd)+(-1)*(zF)+(-2)*(KQ/2)+(-1)*(zg/2)+(-1)*(zY/2)+2*(NN/2)+((za+ze-zi-zm)/2)):=OB ca
 have Dg2:(0≤5*(za/2)+3*(za%2)+(-14)*(zd)+(-6)*(zF)+(-15)*(KQ/2)+(-14)*(zg/2)+((zR-zT)/2)+(-6)*(zX/2)+(-1)*(zY/2)+15*(NN/2)+2*((zm+1)/2)+(-2)*(ze)+(-3)*(zi)+2*(zH)+2*((za+ze-zi-zm)/2)+(-1)*(zv)+(-1)*((zR-zT)/4)+(-1)∨0≤(-5)*(za/2)+(-3)*(za%2)+14*(zd)+6*(zF)+15*(KQ/2)+14*(zg/2)+(-1)*((zR-zT)/2)+6*(zX/2)+(zY/2)+(-15)*(NN/2)+(-2)*((zm+1)/2)+2*(ze)+3*(zi)+(-2)*(zH)+(-2)*((za+ze-zi-zm)/2)+(zv)+((zR-zT)/4)):=OB ca
 have Dg3:(0≤5*(za/2)+3*(za%2)+(-13)*(zd)+(-6)*(zF)+(-13)*(KQ/2)+(-13)*(zg/2)+((zR-zT)/2)+(-6)*(zX/2)+13*(NN/2)+(zs)+(-1)*(ze)+(-4)*(zi)+2*(zH)+((za+ze-zi-zm)/2)+(-1)*(zv)+(-1)*((zR-zT)/4)+(-1)∨0≤(-5)*(za/2)+(-3)*(za%2)+13*(zd)+6*(zF)+13*(KQ/2)+13*(zg/2)+(-1)*((zR-zT)/2)+6*(zX/2)+(-13)*(NN/2)+(-1)*(zs)+(ze)+4*(zi)+(-2)*(zH)+(-1)*((za+ze-zi-zm)/2)+(zv)+((zR-zT)/4)):=OB ca
 have Dg4:(0≤(za/2)+(-2)*(zm)+((zm+1)/2)+(zs)+(-1)*((za+ze-zi-zm)/2)∨0≤(-1)*(za/2)+2*(zm)+(-1)*((zm+1)/2)+(-1)*(zs)+((za+ze-zi-zm)/2)+(-1)):=OB ca
 have Dg5:(0≤(za/2)+2*(zv)∨0≤(-1)*(za/2)+(-2)*(zv)+(-1)):=OB ca
 have Dg6:(0≤(-2)*(za/2)+(-1)*(za%2)+2*(zd)+(zF)+4*(KQ/2)+4*(zg/2)+(-4)*(NN/2)+(zm)+(-1)*(ze)+(zi)∨0≤2*(za/2)+(za%2)+(-2)*(zd)+(-1)*(zF)+(-4)*(KQ/2)+(-4)*(zg/2)+4*(NN/2)+(-1)*(zm)+(ze)+(-1)*(zi)+(-1)):=OB ca
 have Dg7:(0≤(-1)*(KQ/2)+(zg/2)+(-1)*((zR-zT)/2)+(-1)*(zY/2)+(NN/2)+(-1)∨0≤(KQ/2)+(-1)*(zg/2)+((zR-zT)/2)+(zY/2)+(-1)*(NN/2)):=OB ca
 have D9K:(0≤171*(za/2)+83*(za%2)+(-125)*(zd)+(-62)*(zF)+(-126)*(KQ/2)+(-126)*(zg/2)+214*((zR-zT)/2)+24*(zX/2)+126*(NN/2)+27*((zm+1)/2)+(-2)*(zs)+34*(zi)+(-35)*(zH)+111*(zv)+(-206)*((zR-zT)/4)+(-5)∨0≤(-171)*(za/2)+(-83)*(za%2)+125*(zd)+62*(zF)+126*(KQ/2)+126*(zg/2)+(-214)*((zR-zT)/2)+(-24)*(zX/2)+(-126)*(NN/2)+(-27)*((zm+1)/2)+2*(zs)+(-34)*(zi)+35*(zH)+(-111)*(zv)+206*((zR-zT)/4)+4):=OB ca
 have D9L:(0≤5*(za/2)+2*(za%2)+(-12)*(zd)+(-6)*(zF)+(-11)*(KQ/2)+(-12)*(zg/2)+((zR-zT)/2)+(-6)*(zX/2)+(zY/2)+11*(NN/2)+(zs)+(-5)*(zi)+2*(zH)+(-1)*(zv)+(-1)*((zR-zT)/4)∨0≤(-5)*(za/2)+(-2)*(za%2)+12*(zd)+6*(zF)+11*(KQ/2)+12*(zg/2)+(-1)*((zR-zT)/2)+6*(zX/2)+(-1)*(zY/2)+(-11)*(NN/2)+(-1)*(zs)+5*(zi)+(-2)*(zH)+(zv)+((zR-zT)/4)+(-1)):=OB ca
 have D9M:(0≤(-3)*(za/2)+(-2)*(za%2)+4*(zd)+2*(zF)+4*(KQ/2)+4*(zg/2)+(-4)*(NN/2)+(zi)∨0≤3*(za/2)+2*(za%2)+(-4)*(zd)+(-2)*(zF)+(-4)*(KQ/2)+(-4)*(zg/2)+4*(NN/2)+(-1)*(zi)+(-1)):=OB ca
 exact cert (.branch 15 (.branch 7 (.branch 3 (.branch 1 (.leaf (za/2)) (.branch 2 (.leaf (za%2)) (.leaf (zd)))) (.branch 5 (.branch 4 (.leaf (zF)) (.leaf (KQ/2))) (.branch 6 (.leaf (zg/2)) (.leaf ((zR-zT)/2))))) (.branch 11 (.branch 9 (.branch 8 (.leaf (zX/2)) (.leaf (zY/2))) (.branch 10 (.leaf (NN/2)) (.leaf (zm)))) (.branch 13 (.branch 12 (.leaf ((zm+1)/2)) (.leaf (zs))) (.branch 14 (.leaf (ze)) (.leaf (zi)))))) (.branch 23 (.branch 19 (.branch 17 (.branch 16 (.leaf (zb)) (.leaf (zH))) (.branch 18 (.leaf (OR)) (.leaf ((za+ze-zi-zm)/2)))) (.branch 21 (.branch 20 (.leaf (zv)) (.leaf (zw))) (.branch 22 (.leaf ((zg-KQ)/4)) (.leaf (0))))) (.branch 27 (.branch 25 (.branch 24 (.leaf ((zR-zT)/4)) (.leaf (zX/4))) (.branch 26 (.leaf (zY/4)) (.leaf (NN/4)))) (.branch 29 (.branch 28 (.leaf ((zX+zU)/4)) (.leaf ((zX+zY+(zg-KQ))/4))) (.branch 30 (.leaf ((zX+zU+(zR-zT))/4)) (.leaf (zU/4))))))) ⟨⟨⟨⟨⟨⟨⟨x0,⟨x1,x2⟩⟩,⟨x3,⟨x4,x5⟩⟩⟩,⟨⟨x6,⟨x7,x8⟩⟩,⟨x9,⟨KW,LH⟩⟩⟩⟩,⟨⟨⟨LS,⟨LU,Kp⟩⟩,⟨KN,⟨La,Ku⟩⟩⟩,⟨⟨KV,⟨KL,MI⟩⟩,⟨MU,⟨MJ,MD⟩⟩⟩⟩⟩,⟨⟨⟨⟨Mq,⟨NJ,Ms⟩⟩,⟨Lr,⟨NP,Nb⟩⟩⟩,⟨⟨Nk,⟨OV,PK⟩⟩,⟨O9,⟨RG,Ri⟩⟩⟩⟩,⟨⟨⟨TU,⟨TG,VE⟩⟩,⟨VX,⟨Xa,Xd⟩⟩⟩,⟨⟨Xk,⟨pQ,sN⟩⟩,⟨sO,⟨x46,x47⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨yM,⟨x49,x50⟩⟩,⟨x51,⟨x52,x53⟩⟩⟩,⟨⟨x54,⟨x55,x56⟩⟩,⟨x57,⟨x58,x59⟩⟩⟩⟩,⟨⟨⟨x60,⟨x61,x62⟩⟩,⟨x63,⟨x64,x65⟩⟩⟩,⟨⟨x66,⟨x67,x68⟩⟩,⟨x69,⟨x70,x71⟩⟩⟩⟩⟩,⟨⟨⟨⟨x72,⟨x73,x74⟩⟩,⟨x75,⟨x76,x77⟩⟩⟩,⟨⟨x78,⟨x79,x80⟩⟩,⟨x81,⟨x82,x83⟩⟩⟩⟩,⟨⟨⟨x84,⟨x85,x86⟩⟩,⟨x87,⟨x88,x89⟩⟩⟩,⟨⟨x90,⟨x91,x92⟩⟩,⟨⟨x93,x94⟩,⟨x95,x96⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨x97,⟨x98,x99⟩⟩,⟨BWC,⟨BWD,BZ0⟩⟩⟩,⟨⟨BZ1,⟨BeO,BeP⟩⟩,⟨BeQ,⟨BeR,BeS⟩⟩⟩⟩,⟨⟨⟨BeT,⟨BeU,BeV⟩⟩,⟨Biz,⟨Bnv,Bnw⟩⟩⟩,⟨⟨Bnx,⟨Bny,Bnz⟩⟩,⟨Bn0,⟨Bn1,Bn2⟩⟩⟩⟩⟩,⟨⟨⟨⟨Bn3,⟨Bn4,Bn5⟩⟩,⟨Bn6,⟨Bn7,Bn8⟩⟩⟩,⟨⟨BtQ,⟨BtR,BtS⟩⟩,⟨BtT,⟨BtU,BtV⟩⟩⟩⟩,⟨⟨⟨BtW,⟨BtX,B7L⟩⟩,⟨B7M,⟨B7N,B7O⟩⟩⟩,⟨⟨B7P,⟨B7Q,CFQ⟩⟩,⟨⟨CFR,CFS⟩,⟨CFT,CPT⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨CaI,⟨Cmo,Cmp⟩⟩,⟨Cmq,⟨Cmr,Cms⟩⟩⟩,⟨⟨Cmt,⟨C2n,C2o⟩⟩,⟨C2p,⟨C2q,C2r⟩⟩⟩⟩,⟨⟨⟨DKU,⟨DKV,DKW⟩⟩,⟨DKX,⟨DKY,DKZ⟩⟩⟩,⟨⟨DKa,⟨DKb,DKc⟩⟩,⟨DKd,⟨DKe,DKf⟩⟩⟩⟩⟩,⟨⟨⟨⟨DKg,⟨DKh,DKi⟩⟩,⟨DKj,⟨DKk,DKl⟩⟩⟩,⟨⟨DKm,⟨Dgt,Dgu⟩⟩,⟨Dgv,⟨Dgw,Dgx⟩⟩⟩⟩,⟨⟨⟨Dgy,⟨Dgz,Dg0⟩⟩,⟨Dg1,⟨Dg2,Dg3⟩⟩⟩,⟨⟨Dg4,⟨Dg5,Dg6⟩⟩,⟨⟨Dg7,D9K⟩,⟨D9L,D9M⟩⟩⟩⟩⟩⟩⟩⟩
end Half78ea
theorem HUz {n:FIq} {c:Tag} {flag active flat pure ABP even deeper top:Bool} {PI:ARr}
 {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8 WA:ℤ}

 (gate:Ae4 n c flag active flat pure ABP even deeper top PI)
 (KY:Cell c zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw) (AAo:AHb c zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (det:ulN c flag active (zk+4*zH) zo zl za zg KQ zR zT zv zw YM)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:c.zero=false→zd+2*min zg Ki≤zP)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd (c.zero=false))
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (Bhd:OR=0∨(OR=1∧ze=1∧zi=0∧zH=0∧0<za))
 (ACP:zs=max 0 (-WA))
 (joint:c.zero=false→uoL zo zl zg Ki KQ LO zR zT zP zd WA)
 (OJ:uoO za ze zi zm zo zd Ki KQ LO)
 (deep:(c=.nq∨c=.nr)→uwk flat pure ABP zR zT VW)
 (Ow:ABP=true→if deeper then (zR-zT)%32=0∧(if top then (zR-zT)%64=0 else zR-zT-(zR-zT)%64≤VW) else zR-zT-(zR-zT)%32≤VW)
 (ABc:if even then (Ki-LO)%2=0∧Ki%2=0 else Ki-(Ki-LO)%2≤O8∧Ki-Ki%2≤O8)
 (site:even=true→utv PI Ki LO O8)
 (contract:(c=.nq∨c=.nr)→flat=true→AqF even pure ABP PI Ki LO O8 zR zT WA)
 (g:Buf c flag active flat pure ABP even deeper top PI zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW OR O8) (UA:n≠.EGy):
  0≤ufq n zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW OR O8:=by
 cases gate with
 | @c75gN flag active=>
  exact Oht KY AAo det small pair gd ACr tr AD2 AFG ACP joint OJ deep Ow ABc site contract g
 | @c75gS flag active deeper top=>
  exact Ohw KY AAo det small pair gd ACr tr AD2 AFG ACP joint OJ deep Ow ABc site contract g
 | @c75f1 active flat pure ABP even deeper top PI=>
  exact Ohk KY AAo det small pair gd ACr tr AD2 AFG ACP joint OJ deep Ow ABc site contract g
 | @c75gW active flat pure ABP even deeper top PI=>
  exact Ohx KY AAo det small pair gd ACr tr AD2 AFG ACP joint OJ deep Ow ABc site contract g
 | @c75f8 flag active PI lv=>
  exact Ohl lv KY AAo det small pair gd ACr tr AD2 AFG ACP joint OJ deep Ow ABc site contract g
 | @c75gA flag active PI lv=>
  exact Ohm lv KY AAo det small pair gd ACr tr AD2 AFG ACP joint OJ deep Ow ABc site contract g
 | @c75gB flag active=>
  exact Ohn KY AAo det small pair gd ACr tr AD2 AFG ACP joint OJ deep Ow ABc site contract g
 | @c75gC flag active top PI lv=>
  exact Oho lv KY AAo det small pair gd ACr tr AD2 AFG ACP joint OJ deep Ow ABc site contract g
 | @c75gE flag active deeper top PI=>
  exact Ohp KY AAo det small pair gd ACr tr AD2 AFG ACP joint OJ deep Ow ABc site contract g
 | @c75gG flag active deeper top=>
  exact Ohq KY AAo det small pair gd ACr tr AD2 AFG ACP joint OJ deep Ow ABc site contract g
 | @c75gJ flag active ABP deeper top PI=>
  exact Ohr KY AAo det small pair gd ACr tr AD2 AFG ACP joint OJ deep Ow ABc site contract g
 | @c75gO flag active=>
  exact Ohu KY AAo det small pair gd ACr tr AD2 AFG ACP joint OJ deep Ow ABc site contract g
 | @c75gP flag active PI=>
  exact EWE KY AAo det small pair gd ACr tr AD2 AFG ACP joint OJ deep Ow ABc site contract g
 | @c75gQ flag active deeper top PI lv=>
  exact Ohv lv KY AAo det small pair gd ACr tr AD2 AFG ACP joint OJ deep Ow ABc site contract g
 | @fourth0_0 active flat pure ABP even deeper top PI=>
  exact M8j (YM:=YM) (VW:=VW) (OR:=OR) (O8:=O8) (A8N:=active) KY AAo det small pair ACr ⟨tr.1,tr.2.1,fun h=>False.elim h⟩ AD2 AFG g.g64 g.g66
 | @FD6 active flat pure ABP even deeper top PI=>
  refine Four78.OmP KY AAo det ⟨tr.1,tr.2.1,fun v=>False.elim v⟩ ?_
    (by simpa [ufb] using g.g66)
  have C7X:=O5e (YM:=YM) (VW:=VW) (OR:=OR) (O8:=O8) (A8N:=active) KY AAo det small pair ACr ⟨tr.1,tr.2.1,fun h=>False.elim h⟩ AD2 AFG g.g64 g.g66
  clear * - C7X
  omega
 | @fourth2_0 active flat pure ABP even deeper top PI=>
  exact SmA (YM:=YM) (VW:=VW) (OR:=OR) (O8:=O8) (A8N:=active) (K7:=flat) KY AAo det small pair ACr ⟨tr.1,tr.2.1,fun h=>False.elim h⟩ AD2 AFG g.g63 g.g64 g.g66 g.g67
 | @FD7 active flat pure ABP even deeper top PI=>
  exact O5f (YM:=YM) (VW:=VW) (OR:=OR) (O8:=O8) (A8N:=active) (K7:=flat) KY AAo det small pair ACr ⟨tr.1,tr.2.1,fun h=>False.elim h⟩ AD2 AFG g.g63 g.g64 g.g66 g.g67
 | @eighth520_0 flag flat pure ABP even deeper top PI=>
  exact M8i (YM:=YM) (VW:=VW) (OR:=OR) (O8:=O8) (K7:=flat) (L6:=pure) (LL:=ABP) (LI:=even) (Lx:=deeper) (M8:=top) (PI:=PI) KY AAo det small pair ACr ⟨tr.1,tr.2.1,fun h=>False.elim h⟩ AD2 AFG g.g60 g.g62 g.g63 g.g65 g.g67 g.g70 (g.g71 true)
 | @EGy flag flat pure ABP even deeper top PI=>exact (UA rfl).elim
 | @EV2 flag flat pure ABP even deeper top PI=>
  have Tu:=IFP (YM:=YM) (VW:=VW) (OR:=OR) (O8:=O8) (K7:=flat) (L6:=pure) (LL:=ABP) (LI:=even) (Lx:=deeper) (M8:=top) (PI:=PI) KY AAo det small pair ACr ⟨tr.1,tr.2.1,fun h=>False.elim h⟩ AD2 AFG g.g60 g.g68 g.g63 g.g65 g.g67 g.g70 (g.g71 true)
  have st:=K2 KY
  obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
  have zer:=KY.ze rfl
  have yL:=pick.yL rfl
  have new:=pick.new
  obtain ⟨x,y,u,z,cx',cy',cu',cz',dt⟩:=det
  have hx:x=zX:=by omega
  have hy:y=zY:=by omega
  have hu:u=zU:=by omega
  have hz:z=NN:=by omega
  rw[hx,hy,hu,hz] at dt
  simp only [unC,ujk,if_true,Bool.false_eq_true,if_false] at dt
  simp only [Tag.extra] at new
  simp only [Tag.kM,AML.jJ] at yL
  obtain ⟨_,BgZ,pe⟩:=(AAo.2 rfl).2
  have pe0:=pe (by intro h;cases h)
  rcases yL with ⟨_,_,_,or8,og,ox,oy⟩
  exact LH4 (NN:=NN) (OR:=OR) (zF:=zF) (zH:=zH) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (Ki:=Ki) (zh:=zh) (zi:=zi) (zk:=zk) (zl:=zl) (zm:=zm) (zo:=zo) (NQ:=NQ) (zs:=zs) (NC:=NC) (zy:=zy) (KQ:=KQ) (LO:=LO) st
   zer.2.2.1
   (by have h:=(BgZ true).1;simp only [score,Tag.kM,if_true] at h;linarith only[h])
   zer.2.2.2.2.1
   (by linarith only[Tu])
   cf
   cx
   cy
   (fun h=>KY.data.ALS h.1 h.2)
   KY.data.leading
   KY.data.middle
   KY.data.factor
   KY.data.tX
   KY.data.Sk
   KY.data.AD6
   KY.data.oA
   KY.data.ADp
   (by have a:=KY.data.source;omega)
   (by have a:=KY.data.source;omega)
   KY.data.Px
   KY.data.Zd
   KY.data.ADu
   KY.data.polar
   KY.data.AEc
   KY.data.AJY
   KY.data.Uu
   (by have a:=KY.data.mX;omega)
   (by intro a;have e:=KY.data.AFy a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
   KY.g0
   KY.node
   KY.s0
   (fun h=>KY.Ov h.1 h.2)
   KY.tp
   KY.ro
   (fun h=>KY.one h.1 h.2.1 h.2.2)
   cx
   cy
   cu
   cf
   ACr
   zer.1
   zer.2.1
   zer.2.2.2.2.1
   zer.2.2.2.2.2
   (OB ox)
   dt.1
   g.g60
   g.g62
   g.g63
   g.g65
   g.g67
   g.g70
   (g.g71 true)
 | @DzY flag flat pure ABP even deeper top PI=>
  have Tu:=IFP (YM:=YM) (VW:=VW) (OR:=OR) (O8:=O8) (K7:=flat) (L6:=pure) (LL:=ABP) (LI:=even) (Lx:=deeper) (M8:=top) (PI:=PI) KY AAo det small pair ACr ⟨tr.1,tr.2.1,fun h=>False.elim h⟩ AD2 AFG g.g60 g.g68 g.g63 g.g65 g.g67 g.g70 (g.g71 true)
  have st:=K2 KY
  obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
  have zer:=KY.ze rfl
  have yL:=pick.yL rfl
  have new:=pick.new
  obtain ⟨x,y,u,z,cx',cy',cu',cz',dt⟩:=det
  have hx:x=zX:=by omega
  have hy:y=zY:=by omega
  have hu:u=zU:=by omega
  have hz:z=NN:=by omega
  rw[hx,hy,hu,hz] at dt
  simp only [unC,ujk,if_true,Bool.false_eq_true,if_false] at dt
  simp only [Tag.extra] at new
  simp only [Tag.kM,AML.jJ] at yL
  obtain ⟨_,BgZ,pe⟩:=(AAo.2 rfl).2
  have pe0:=pe (by intro h;cases h)
  rcases yL with ⟨_,_,_,or8,og,ox,oy⟩
  have XX:=OVa (NN:=NN) (OR:=OR) (zF:=zF) (zH:=zH) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (Ki:=Ki) (zh:=zh) (zi:=zi) (zk:=zk) (zl:=zl) (zm:=zm) (zo:=zo) (NQ:=NQ) (zs:=zs) (NC:=NC) (zy:=zy) (KQ:=KQ) (LO:=LO) st
   zer.2.2.1
   (by have h:=(BgZ true).1;simp only [score,Tag.kM,if_true] at h;linarith only[h])
   zer.2.2.2.2.1
   (by linarith only[Tu])
   cf
   cx
   cy
   (fun h=>KY.data.ALS h.1 h.2)
   KY.data.leading
   KY.data.middle
   KY.data.factor
   KY.data.tX
   KY.data.Sk
   KY.data.AD6
   KY.data.oA
   KY.data.ADp
   (by have a:=KY.data.source;omega)
   (by have a:=KY.data.source;omega)
   KY.data.Px
   KY.data.Zd
   KY.data.ADu
   KY.data.polar
   KY.data.AEc
   KY.data.AJY
   KY.data.Uu
   (by have a:=KY.data.mX;omega)
   (by intro a;have e:=KY.data.AFy a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
   KY.g0
   KY.node
   KY.s0
   (fun h=>KY.Ov h.1 h.2)
   KY.tp
   KY.ro
   (fun h=>KY.one h.1 h.2.1 h.2.2)
   cx
   cy
   cu
   cf
   ACr
   zer.1
   zer.2.1
   zer.2.2.2.2.1
   zer.2.2.2.2.2
   (OB ox)
   dt.1
   g.g60
   g.g62
   g.g63
   g.g65
   g.g67
   g.g70
   (g.g71 true)
   or8 Bhd
  simp only[ufq]
  rw[mul_comm 2]
  exact XX
 | @eighth520_1 flag flat pure ABP even deeper top PI=>
  exact IFP (YM:=YM) (VW:=VW) (OR:=OR) (O8:=O8) (K7:=flat) (L6:=pure) (LL:=ABP) (LI:=even) (Lx:=deeper) (M8:=top) (PI:=PI) KY AAo det small pair ACr ⟨tr.1,tr.2.1,fun h=>False.elim h⟩ AD2 AFG g.g60 g.g68 g.g63 g.g65 g.g67 g.g70 (g.g71 true)
 | @EVj flag flat pure ABP even deeper top PI=>
  have Eue:=M8i (YM:=YM) (VW:=VW) (OR:=OR) (O8:=O8) (K7:=flat) (L6:=pure) (LL:=ABP) (LI:=even) (Lx:=deeper) (M8:=top) (PI:=PI) KY AAo det small pair ACr ⟨tr.1,tr.2.1,fun h=>False.elim h⟩ AD2 AFG g.g60 g.g62 g.g63 g.g65 g.g67 g.g70 (g.g71 true)
  have S5:=IFP (YM:=YM) (VW:=VW) (OR:=OR) (O8:=O8) (K7:=flat) (L6:=pure) (LL:=ABP) (LI:=even) (Lx:=deeper) (M8:=top) (PI:=PI) KY AAo det small pair ACr ⟨tr.1,tr.2.1,fun h=>False.elim h⟩ AD2 AFG g.g60 g.g68 g.g63 g.g65 g.g67 g.g70 (g.g71 true)
  have rows:=Ut zk zl zs za zd zo zi zb zR zH zF KY.data.Zd KY.par KY.data.ABq KY.bs KY.h0 KY.hc
    (by linarith only[Eue]) (by linarith only[S5])
  simp only[ufq]
  linarith only[rows]
 | @eighth521_0 flat pure ABP even deeper top PI=>
  exact Sl7 (YM:=YM) (VW:=VW) (OR:=OR) (O8:=O8) (K7:=flat) (L6:=pure) (LL:=ABP) (LI:=even) (Lx:=deeper) (M8:=top) (PI:=PI) KY AAo det small pair ACr ⟨tr.1,tr.2.1,fun h=>False.elim h⟩ AD2 AFG g.g68 g.g63 g.g64 g.g65 g.Hrq g.g67 (g.g71 true)
 | @FD9 flat pure ABP even deeper top PI=>
  exact O5d (YM:=YM) (VW:=VW) (OR:=OR) (O8:=O8) (K7:=flat) (L6:=pure) (LL:=ABP) (LI:=even) (Lx:=deeper) (M8:=top) (PI:=PI) KY AAo det small pair ACr ⟨tr.1,tr.2.1,fun h=>False.elim h⟩ AD2 AFG g.g68 g.g63 g.g64 g.g65 g.Hrq g.g67 (g.g71 true)
 | @eighth522_0 flat pure ABP even deeper top PI=>
  exact Sl8 (YM:=YM) (VW:=VW) (OR:=OR) (O8:=O8) (K7:=flat) (L6:=pure) (LL:=ABP) (LI:=even) KY AAo det small pair ACr ⟨tr.1,tr.2.1,fun h=>False.elim h⟩ AD2 AFG g.g60 g.g64 g.g65 g.g70
 | @price78Eight flat pure ABP even deeper top PI=>
  refine Eight78.OhC KY AAo det ⟨tr.1,tr.2.1,fun v=>False.elim v⟩ Bhd ?_

    (by simpa [ufQ] using g.g68)
    (by simpa [ufP] using g.g63)
    (by simpa [ufK] using g.g65)
    (by simpa [ufb] using g.g66)
    (by simpa [ufp] using g.F1h)
    (by simpa [ufh] using g.Hrq)
    (by simpa [ufS] using g.g62)
    (by simpa [ABY] using g.g60)
  have C7X:=LYt (YM:=YM) (VW:=VW) (OR:=OR) (O8:=O8) (K7:=flat) (L6:=pure) (LL:=ABP) (LI:=even) KY AAo det small pair ACr ⟨tr.1,tr.2.1,fun h=>False.elim h⟩ AD2 AFG g.g60 g.g64 g.g65 g.g70
  clear * - C7X
  omega
 | @FEA flat pure ABP even deeper top PI=>
  exact LYt (YM:=YM) (VW:=VW) (OR:=OR) (O8:=O8) (K7:=flat) (L6:=pure) (LL:=ABP) (LI:=even) KY AAo det small pair ACr ⟨tr.1,tr.2.1,fun h=>False.elim h⟩ AD2 AFG g.g60 g.g64 g.g65 g.g70
 | @D2m flag active deeper top PI lv=>
  have d:(Ki%8=0∧LO%8=0):=by
   have p:=site rfl
   clear * - p lv
   cases PI<;>simp only [utv,utO,uzm] at* <;>omega
  obtain ⟨sg,sz⟩:=d
  have EHs:=M8h (YM:=YM) (VW:=VW) (OR:=OR) (O8:=O8) KY AAo small pair (gd rfl) ACr ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ AD2 AFG ACP (joint rfl) OJ (deep (Or.inl rfl)).1.2 sg sz ((deep (Or.inl rfl)).2 rfl rfl)
  have q:=Ua KY AAo small pair gd ACr tr AD2 AFG ACP joint OJ deep g EHs
  simp only[ufq]
  linarith only[q]
 | @HeE flag active deeper top=>
  have EHs:=M8m (YM:=YM) (VW:=VW) (OR:=OR) (O8:=O8) KY AAo small pair (gd rfl) ACr ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ AD2 AFG ACP (joint rfl) OJ (deep (Or.inl rfl)).1.2 (site rfl).1 (site rfl).2.1 ((deep (Or.inl rfl)).2 rfl rfl) (site rfl).2.2 (contract (Or.inl rfl) rfl rfl) g.g60
  have q:=Ua KY AAo small pair gd ACr tr AD2 AFG ACP joint OJ deep g EHs
  simp only[ufq]
  linarith only[q]
 | @FF1 flag active top PI=>
  have FLb:=Ohs KY AAo det small pair gd ACr tr AD2 AFG ACP joint OJ deep Ow ABc site contract g
  have BEs:(zR-zT)%16=0:=(deep (Or.inr rfl)).2 rfl rfl
  have root:(zR-zT)%8=0:=OB BEs
  have sg:Ki%2=0:=ABc.2
  have Ag7:zR-zT-(zR-zT)%32≤VW:=Ow rfl
  have Brn:ze=1→zi=0→zF=0→zm≤za∨2*zm≤zh:=by
   intro h1 h2 h3
   exact pair h1 h2 zd (by have e:=KY.data.Zd;clear * - e h3;omega)
  have gd:=gd rfl
  have joint:=joint rfl
  have h1:=KY.data.leading
  have h2:=KY.data.middle
  have h3:=KY.data.source
  have h4:=KY.data.factor
  have h5:=KY.bs
  have h6:=KY.data.Zd
  have h7:=KY.data.ABq
  have oji:0≤zo+zi:=OF h1 h2 h3 h4 h5
  have dji:0≤zd+zi:=by clear * - oji h5 h6 h7;omega
  have g60:=g.g60
  simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at g60
  have g62:=g.g62
  simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at g62
  have g64:=g.g64
  simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at g64
  have g65:=g.g65
  simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at g65
  have g66:=g.g66
  simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at g66
  have g67:=g.g67
  simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at g67
  have g68:=g.g68
  simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at g68
  have g70:=g.g70
  simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at g70
  have Eza:=g.g71 true
  simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at Eza
  have D28:=g.g71 false
  simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at D28
  have st:=K2 KY
  obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
  have non:=KY.nz rfl
  have new:=pick.new
  simp only [Tag.extra] at new
  have choice:LO+zR=Ki+zT∨zs=max 0 (-min (LO+zR) (Ki+zT)):=by
   have tr0:=joint.1
   unfold Tri at tr0
   clear * - tr0 ACP
   omega
  exact Ope (zP:=zP) (VW:=VW) (zl:=zl) (WA:=WA) (OR:=OR) (zF:=zF) (zH:=zH) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (NN:=NN) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (Ki:=Ki) (zh:=zh) (zi:=zi) (zk:=zk) (zm:=zm) (zo:=zo) (NQ:=NQ) (zs:=zs) (O8:=Ki) (NC:=NC) (zv:=zv) (zy:=zy) (KQ:=KQ) (LO:=LO) st
   AD2
   gd
   cy
   BEs
   sg
   Ag7
   non.1
   ACr
   (by have b:=(AAo.1 rfl);clear * - b;omega)
   (by have b:=g68;clear * - b;omega)
   (by have b:=g70;clear * - b;omega)
   joint.2.2.2
   tr.1
   tr.2.1
   KY.ke
   non.2.2.1
   new.2.1
   new.2.2.b
   cf
   cg
   joint.1
   joint.2.2.1
   ACP
   KY.data.factor
   KY.data.Zd
   KY.data.ADu
   KY.data.ADp
   cx
   KY.g0
   (by have p:=KY.data.source;clear * - p;omega)
   (by have p:=KY.data.ABq;clear * - p;omega)
   KY.red
   KY.tp
   KY.ro
   KY.data.polar
   (by have b:=D28;clear * - b;omega)
   (by have b:=Eza;clear * - b;omega)
   OJ.2.2
   non.2.2.2
   oji
   dji
   (by have b:=FLb;clear * - b;omega)
   AFG
   (by have b:=g60;clear * - b;omega)
   KY.s0
   cu
   Brn
   KY.data.ALS
   KY.par
   non.2.1
   KY.data.tX
   KY.Ov
   KY.one
   KY.data.leading
   KY.data.middle
   KY.data.factor
   KY.data.tX
   KY.data.Sk
   KY.data.AD6
   KY.data.oA
   (by have a:=KY.data.source;omega)
   (by have a:=KY.data.ABq;omega)
   KY.data.Px
   KY.data.Zd
   KY.data.ADu
   KY.data.Uu
   (by have a:=KY.data.mX;omega)
   (by intro a;have e:=KY.data.AFy a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
   KY.g1
   KY.node
   KY.WW
   KY.AIl
   KY.yr
   cx
   cu
   cz
   cf
   cg
   (OB root)
   new.2.2.a
   (pick.quo rfl)
   (by omega)
 | @EOS flag active flat pure ABP even deeper top PI=>
  have FD4:=IFQ KY
  have Aw1:=KY.red
  have dji:0≤zd+zi:=by have e:=KY.data.Zd;have a:=KY.data.leading;have m:=KY.data.middle;have f:=KY.data.factor;have y:=KY.data.source;have b:=KY.data.ABq;have bs:=KY.bs;clear * - bs e a m f y b;omega
  have FEr:=g.g60
  simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at FEr
  have EGY:=g.g64
  simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at EGY
  have EVt:=g.F1h
  simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at EVt
  have EV1:=g.g68
  simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at EV1
  have Eq8:=g.g71 false
  simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at Eq8
  have st:=K2 KY
  obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
  have zer:=KY.ze rfl
  have yL:=pick.yL rfl
  have new:=pick.new
  change zU%2=0∧(NN=1→zX≤1) at new
  have pz:=LLC (zs:=zs) (OR:=OR) (zF:=zF) (zH:=zH) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (NN:=NN) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (Ki:=Ki) (zh:=zh) (zi:=zi) (zk:=zk) (zl:=zl) (zm:=zm) (zo:=zo) (NQ:=NQ) (NC:=NC) (zv:=zv) (zy:=zy) (KQ:=KQ) (LO:=LO) st
   KY.ke
   KY.yr
   (by have b:=EGY;clear * - b;omega)
   (by have b:=EVt;clear * - b;omega)
   (by have b:=EV1;clear * - b;omega)
   (by have b:=FD4;clear * - b;omega)
   (by have b:=Eq8;clear * - b;omega)
   Aw1
   KY.tp
   tr.1
   zer.2.1
   KY.data.Zd
   dji
   KY.data.leading
   zer.2.2.1
   (by have b:=FEr;clear * - b;omega)
   (by have b:=(AAo.2 rfl).1;clear * - b;omega)
   KY.data.middle
   KY.data.factor
   KY.data.tX
   KY.data.Sk
   KY.data.AD6
   KY.data.oA
   KY.data.ADp
   (by have a:=KY.data.source;omega)
   (by have a:=KY.data.source;omega)
   KY.data.Px
   KY.data.Zd
   KY.data.Uu
   (by have a:=KY.data.mX;omega)
   KY.g0
   KY.node
   (fun h=>KY.Ov h.1 h.2)
   KY.ro
   cx
   cy
   cu
   cz
   cf
   cg
   zer.2.1
   zer.2.2.2.2.2
   yL
   new.1
   new.2
  exact Pb78.OyQ KY AAo det (by simpa [ufp] using g.F1h) (OB pz)
 | @FF2 flag active flat pure ABP even deeper top PI=>
  have FD4:=IFQ KY
  have Aw1:=KY.red
  have dji:0≤zd+zi:=by have e:=KY.data.Zd;have a:=KY.data.leading;have m:=KY.data.middle;have f:=KY.data.factor;have y:=KY.data.source;have b:=KY.data.ABq;have bs:=KY.bs;clear * - bs e a m f y b;omega
  have FEr:=g.g60
  simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at FEr
  have EGY:=g.g64
  simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at EGY
  have EVt:=g.F1h
  simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at EVt
  have EV1:=g.g68
  simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at EV1
  have Eq8:=g.g71 false
  simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,ABY,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at Eq8
  have st:=K2 KY
  obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
  have zer:=KY.ze rfl
  have yL:=pick.yL rfl
  have new:=pick.new
  change zU%2=0∧(NN=1→zX≤1) at new
  exact LLC (zs:=zs) (OR:=OR) (zF:=zF) (zH:=zH) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (NN:=NN) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (Ki:=Ki) (zh:=zh) (zi:=zi) (zk:=zk) (zl:=zl) (zm:=zm) (zo:=zo) (NQ:=NQ) (NC:=NC) (zv:=zv) (zy:=zy) (KQ:=KQ) (LO:=LO) st
   KY.ke
   KY.yr
   (by have b:=EGY;clear * - b;omega)
   (by have b:=EVt;clear * - b;omega)
   (by have b:=EV1;clear * - b;omega)
   (by have b:=FD4;clear * - b;omega)
   (by have b:=Eq8;clear * - b;omega)
   Aw1
   KY.tp
   tr.1
   zer.2.1
   KY.data.Zd
   dji
   KY.data.leading
   zer.2.2.1
   (by have b:=FEr;clear * - b;omega)
   (by have b:=(AAo.2 rfl).1;clear * - b;omega)
   KY.data.middle
   KY.data.factor
   KY.data.tX
   KY.data.Sk
   KY.data.AD6
   KY.data.oA
   KY.data.ADp
   (by have a:=KY.data.source;omega)
   (by have a:=KY.data.source;omega)
   KY.data.Px
   KY.data.Zd
   KY.data.Uu
   (by have a:=KY.data.mX;omega)
   KY.g0
   KY.node
   (fun h=>KY.Ov h.1 h.2)
   KY.ro
   cx
   cy
   cu
   cz
   cf
   cg
   zer.2.1
   zer.2.2.2.2.2
   yL
   new.1
   new.2
 | @Etf flag active top PI=>
  have q:=Wl KY AAo det small pair gd ACr tr AD2 AFG ACP joint OJ deep Ow ABc site contract g
  simp only[ufq]
  linarith only[q]
 | @EWI flag active flat pure ABP even deeper top PI=>
  have BK8:=M8k KY
  have q:=Uv KY AAo det small pair gd ACr tr AD2 AFG ACP joint OJ deep Ow ABc site contract g BK8
  simp only[ufq]
  linarith only[q]
 | @DPN flag active PI lv=>
  have q:=V1 lv KY AAo det small pair gd ACr tr AD2 AFG ACP joint OJ deep Ow ABc site contract g
  simp only[ufq]
  linarith only[q]
 | @EWJ flag active=>
  have BK8:=M8l (YM:=YM) (VW:=VW) (OR:=OR) (O8:=O8) KY AAo small pair (gd rfl) ACr ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ AD2 AFG ACP (joint rfl) OJ (Ow rfl).1 (site rfl).1 (site rfl).2.1 (Ow rfl).2 (site rfl).2.2 (contract (Or.inl rfl) rfl)
  have q:=V2 KY AAo det small pair gd ACr tr AD2 AFG ACP joint OJ deep Ow ABc site contract g BK8
  simp only[ufq]
  linarith only[q]
 | @extra76gA flag active PI lv=>
  have q:=V3 lv KY AAo det small pair gd ACr tr AD2 AFG ACP joint OJ deep Ow ABc site contract g
  simp only[ufq]
  linarith only[q]
 | @EWK flag active top PI lv=>
  have q:=UR lv KY AAo det small pair gd ACr tr AD2 AFG ACP joint OJ deep Ow ABc site contract g
  simp only[ufq]
  linarith only[q]
 | @Ep1 flag active top=>
  have BK8:=M8g (YM:=YM) (VW:=VW) (OR:=OR) (O8:=O8) KY AAo small pair (gd rfl) ACr ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ AD2 AFG ACP (joint rfl) OJ ((deep (Or.inl rfl)).2 rfl rfl) (site rfl).1 (site rfl).2.1 (Ow rfl) (site rfl).2.2 (contract (Or.inl rfl) rfl)
  have q:=Ve KY AAo det small pair gd ACr tr AD2 AFG ACP joint OJ deep Ow ABc site contract g BK8
  simp only[ufq]
  linarith only[q]
 | @EWL flag active=>
  have q:=Vn KY AAo det small pair gd ACr tr AD2 AFG ACP joint OJ deep Ow ABc site contract g
  simp only[ufq]
  linarith only[q]
 | @Ep2 flag active deeper top PI=>
  have BK8:=M8p (YM:=YM) (VW:=VW) (OR:=OR) (O8:=O8) KY AAo small pair (gd rfl) ACr ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ AD2 AFG ACP (joint rfl) OJ (deep (Or.inr rfl)).1.2 (by omega) (by omega) ((deep (Or.inr rfl)).2 rfl rfl) ABc.2 (contract (Or.inr rfl) rfl)
  have q:=Vq KY AAo det small pair gd ACr tr AD2 AFG ACP joint OJ deep Ow ABc site contract g BK8
  simp only[ufq]
  linarith only[q]
 | @Ep3 flag active ABP even deeper top PI=>
  have q:=Vv KY AAo det small pair gd ACr tr AD2 AFG ACP joint OJ deep Ow ABc site contract g
  simp only[ufq]
  linarith only[q]
 | @Ep4 flag active flat pure ABP even deeper top PI=>
  have BK8:=IFQ KY
  have q:=W1 KY AAo det small pair gd ACr tr AD2 AFG ACP joint OJ deep Ow ABc site contract g BK8
  simp only[ufq]
  linarith only[q]
 | @rootHa76 active flat pure ABP even deeper top PI=>
  have q:=Wg KY AAo ⟨tr.1,tr.2.1,fun h=>False.elim h⟩ OJ g
  simp only[ufq]
  linarith only[q]
 | @root410_0 active flat pure ABP even deeper top PI=>
  exact SmF (YM:=YM) (VW:=VW) (OR:=OR) (O8:=O8) (A8N:=active) (K7:=flat) (L6:=pure) (LL:=ABP) (LI:=even) (Lx:=deeper) (M8:=top) (PI:=PI) KY AAo det small pair ACr ⟨tr.1,tr.2.1,fun h=>False.elim h⟩ AD2 AFG (g.g71 false) (g.g71 true)
 | @FEL active flat pure ABP even deeper top PI=>
  exact O5k (YM:=YM) (VW:=VW) (OR:=OR) (O8:=O8) (A8N:=active) (K7:=flat) (L6:=pure) (LL:=ABP) (LI:=even) (Lx:=deeper) (M8:=top) (PI:=PI) KY AAo det small pair ACr ⟨tr.1,tr.2.1,fun h=>False.elim h⟩ AD2 AFG (g.g71 false) (g.g71 true)
 | @root411_0 active flat pure ABP even deeper top PI=>
  exact SmG (YM:=YM) (VW:=VW) (OR:=OR) (O8:=O8) KY AAo det small pair ACr ⟨tr.1,tr.2.1,fun h=>False.elim h⟩ AD2 AFG
 | @FJ0 flag active flat pure ABP even deeper top PI=>
  exact Half78ea.OcC KY AAo ⟨tr.1,tr.2.1,fun v=>False.elim v⟩ Bhd
 | @FEB flag active flat pure ABP even deeper top PI=>
  exact Ov8 (YM:=YM) (VW:=VW) (OR:=OR) (O8:=O8) KY AAo small pair ACr ⟨tr.1,tr.2.1,fun h=>False.elim h⟩ AD2 AFG
 | @FKC active flat pure ABP even deeper top PI=>
  have prev:=LYu (YM:=YM) (VW:=VW) (OR:=OR) (O8:=O8) KY AAo det small pair ACr ⟨tr.1,tr.2.1,fun h=>False.elim h⟩ AD2 AFG
  exact Half78ha.OcD KY AAo det ⟨tr.1,tr.2.1,fun v=>False.elim v⟩ Bhd
    (by simpa [ufP] using g.g63)
    (by simpa [ufK] using g.g65)
    (by simpa [ufY] using g.g71 false)
    (OB prev)
 | @FKD flag active flat pure ABP even deeper top PI=>
  exact Half78hb.OcE KY AAo ⟨tr.1,tr.2.1,fun v=>False.elim v⟩ Bhd
    (by simpa [ABY] using g.g60)
 | @FEM active flat pure ABP even deeper top PI=>
  exact LYu (YM:=YM) (VW:=VW) (OR:=OR) (O8:=O8) KY AAo det small pair ACr ⟨tr.1,tr.2.1,fun h=>False.elim h⟩ AD2 AFG
 | @even1_0 flag active flat pure ABP even deeper top PI=>
  exact Sl9 (YM:=YM) (VW:=VW) (OR:=OR) (O8:=O8) (Ayy:=flag) (K7:=flat) (L6:=pure) (LL:=ABP) (LI:=even) KY AAo det small pair ACr ⟨tr.1,tr.2.1,fun h=>False.elim h⟩ AD2 AFG g.g60 g.g62 g.g67 g.g69
 | @product0_0 active flat pure ABP even deeper top PI=>
  exact M8r (active:=active) KY det
 | @product3_0 flag active flat pure ABP even deeper top PI=>
  exact IFQ KY
 | @logarithm0_0 flag active flat pure ABP even deeper top PI=>
  exact M8k KY
 | @nq2_low_s2_0 flag active=>
  exact M8l (YM:=YM) (VW:=VW) (OR:=OR) (O8:=O8) KY AAo small pair (gd rfl) ACr ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ AD2 AFG ACP (joint rfl) OJ (Ow rfl).1 (site rfl).1 (site rfl).2.1 (Ow rfl).2 (site rfl).2.2 (contract (Or.inl rfl) rfl)
 | @nq2_low_g4_0 flag active PI lv=>
  have d:(Ki%4=0∧LO%4=0):=by
   have p:=site rfl
   clear * - p lv
   cases PI<;>simp only [utv,utO,uzm] at* <;>omega
  obtain ⟨sg,sz⟩:=d
  exact SmB (YM:=YM) (VW:=VW) (OR:=OR) (O8:=O8) (Ayy:=flag) (A8N:=active) KY AAo small pair (gd rfl) ACr ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ AD2 AFG ACP (joint rfl) OJ (Ow rfl).1 sg sz (Ow rfl).2 g.g60 g.g62 g.g68 g.g63 g.g65 g.g67 g.g70
 | @nq2_tpl_s2_0 flag active=>
  exact M8e (YM:=YM) (VW:=VW) (OR:=OR) (O8:=O8) KY AAo small pair (gd rfl) ACr ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ AD2 AFG ACP (joint rfl) OJ (Ow rfl).2 (site rfl).1 (site rfl).2.1  (site rfl).2.2 (contract (Or.inl rfl) rfl)
 | @nq2_tpl_g4_0 flag active PI lv=>
  have d:(Ki%4=0∧LO%4=0):=by
   have p:=site rfl
   clear * - p lv
   cases PI<;>simp only [utv,utO,uzm] at* <;>omega
  obtain ⟨sg,sz⟩:=d
  exact SmC (YM:=YM) (VW:=VW) (OR:=OR) (O8:=O8) (Ayy:=flag) (A8N:=active) KY AAo small pair (gd rfl) ACr ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ AD2 AFG ACP (joint rfl) OJ (Ow rfl).2 sg sz  g.g60 g.g62 g.g68 g.g63 g.g65 g.g67 g.g70
 | @nq3_s2_1 flag active top=>
  exact M8g (YM:=YM) (VW:=VW) (OR:=OR) (O8:=O8) KY AAo small pair (gd rfl) ACr ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ AD2 AFG ACP (joint rfl) OJ ((deep (Or.inl rfl)).2 rfl rfl) (site rfl).1 (site rfl).2.1 (Ow rfl) (site rfl).2.2 (contract (Or.inl rfl) rfl)
 | @FED flag active top=>
  exact O5a (YM:=YM) (VW:=VW) (OR:=OR) (O8:=O8) KY AAo small pair (gd rfl) ACr ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ AD2 AFG ACP (joint rfl) OJ ((deep (Or.inl rfl)).2 rfl rfl) (site rfl).1 (site rfl).2.1 (Ow rfl) (site rfl).2.2 (contract (Or.inl rfl) rfl)
 | @nq3_g4_1 flag active top PI lv=>
  have d:(Ki%4=0∧LO%4=0):=by
   have p:=site rfl
   clear * - p lv
   cases PI<;>simp only [utv,utO,uzm] at* <;>omega
  obtain ⟨sg,sz⟩:=d
  exact M8f (YM:=YM) (VW:=VW) (OR:=OR) (O8:=O8) (Ayy:=flag) (A8N:=active) KY AAo small pair (gd rfl) ACr ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ AD2 AFG ACP (joint rfl) OJ ((deep (Or.inl rfl)).2 rfl rfl) sg sz (Ow rfl) g.g60 g.g62 g.g68 g.g63 g.g65 g.g67 g.g70
 | @FKr flag active top PI lv=>
  have d:(Ki%4=0∧LO%4=0):=by
   have p:=site rfl
   clear * - p lv
   cases PI<;>simp only [utv,utO,uzm] at* <;>omega
  have q:=UR lv KY AAo det small pair gd ACr tr AD2 AFG ACP joint OJ deep Ow ABc site contract g
  exact Nq78C.Ikp KY AAo ACr ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ ACP (joint rfl) OJ
   (by simpa only [ABY] using g.g60) (OB q) Bhd ((deep (Or.inl rfl)).2 rfl rfl) d.1 d.2
 | @FEC flag active top PI lv=>
  have d:(Ki%4=0∧LO%4=0):=by
   have p:=site rfl
   clear * - p lv
   cases PI<;>simp only [utv,utO,uzm] at* <;>omega
  obtain ⟨sg,sz⟩:=d
  exact O5Z (YM:=YM) (VW:=VW) (OR:=OR) (O8:=O8) (Ayy:=flag) (A8N:=active) KY AAo small pair (gd rfl) ACr ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ AD2 AFG ACP (joint rfl) OJ ((deep (Or.inl rfl)).2 rfl rfl) sg sz (Ow rfl) g.g60 g.g62 g.g68 g.g63 g.g65 g.g67 g.g70
 | @nq4_1 flag active deeper top PI=>
  exact Slh (YM:=YM) (VW:=VW) (OR:=OR) (O8:=O8) KY AAo small pair (gd rfl) ACr ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ AD2 AFG ACP (joint rfl) OJ (deep (Or.inl rfl)).1.2 (by omega) (by omega) ((deep (Or.inl rfl)).2 rfl rfl) ABc.2 (contract (Or.inl rfl) rfl)
 | @FEE flag active deeper top PI=>
  exact O5b (YM:=YM) (VW:=VW) (OR:=OR) (O8:=O8) KY AAo small pair (gd rfl) ACr ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ AD2 AFG ACP (joint rfl) OJ (deep (Or.inl rfl)).1.2 (by omega) (by omega) ((deep (Or.inl rfl)).2 rfl rfl) ABc.2 (contract (Or.inl rfl) rfl)
 | @nq4_2 flag active deeper top PI=>
  exact Sli (YM:=YM) (VW:=VW) (OR:=OR) (O8:=O8) KY AAo small pair (gd rfl) ACr ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ AD2 AFG ACP (joint rfl) OJ (deep (Or.inl rfl)).1.2 (by omega) (by omega) ((deep (Or.inl rfl)).2 rfl rfl) ABc.2 (contract (Or.inl rfl) rfl)
 | @nq5_s2_1 flag active deeper top=>
  exact Slk (YM:=YM) (VW:=VW) (OR:=OR) (O8:=O8) (Ayy:=flag) (A8N:=active) KY AAo small pair (gd rfl) ACr ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ AD2 AFG ACP (joint rfl) OJ (deep (Or.inl rfl)).1.2 (site rfl).1 (site rfl).2.1 ((deep (Or.inl rfl)).2 rfl rfl) (site rfl).2.2 (contract (Or.inl rfl) rfl) g.g60 g.g62 g.g68 g.g63 g.g65 g.g67 g.g69 g.g70
 | @nq5_s2_3 flag active deeper top=>
  exact Sll (YM:=YM) (VW:=VW) (OR:=OR) (O8:=O8) (Ayy:=flag) (A8N:=active) KY AAo small pair (gd rfl) ACr ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ AD2 AFG ACP (joint rfl) OJ (deep (Or.inl rfl)).1.2 (site rfl).1 (site rfl).2.1 ((deep (Or.inl rfl)).2 rfl rfl) (site rfl).2.2 (contract (Or.inl rfl) rfl) g.g60 g.g62 g.g68 g.g63 g.g64 g.g66 g.g67 g.g70
 | @nq5_s4_1 flag active deeper top=>
  exact Slm (YM:=YM) (VW:=VW) (OR:=OR) (O8:=O8) KY AAo small pair (gd rfl) ACr ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ AD2 AFG ACP (joint rfl) OJ (deep (Or.inl rfl)).1.2 (site rfl).1 (site rfl).2.1 ((deep (Or.inl rfl)).2 rfl rfl) (site rfl).2.2 (contract (Or.inl rfl) rfl rfl)
 | @FEF flag active deeper top=>
  exact O5c (YM:=YM) (VW:=VW) (OR:=OR) (O8:=O8) KY AAo small pair (gd rfl) ACr ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ AD2 AFG ACP (joint rfl) OJ (deep (Or.inl rfl)).1.2 (site rfl).1 (site rfl).2.1 ((deep (Or.inl rfl)).2 rfl rfl) (site rfl).2.2 (contract (Or.inl rfl) rfl rfl)
 | @nq5_s4_2 flag active deeper top=>
  exact M8m (YM:=YM) (VW:=VW) (OR:=OR) (O8:=O8) KY AAo small pair (gd rfl) ACr ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ AD2 AFG ACP (joint rfl) OJ (deep (Or.inl rfl)).1.2 (site rfl).1 (site rfl).2.1 ((deep (Or.inl rfl)).2 rfl rfl) (site rfl).2.2 (contract (Or.inl rfl) rfl rfl) g.g60
 | @extra76F flag active deeper top PI lv=>
  have d:(Ki%8=0∧LO%8=0):=by
   have p:=site rfl
   clear * - p lv
   cases PI<;>simp only [utv,utO,uzm] at* <;>omega
  obtain ⟨sg,sz⟩:=d
  exact PfF (YM:=YM) (VW:=VW) (OR:=OR) (O8:=O8) KY AAo small pair (gd rfl) ACr ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ AD2 AFG ACP (joint rfl) OJ (deep (Or.inl rfl)).1.2 sg sz ((deep (Or.inl rfl)).2 rfl rfl)
 | @nq5_g8_1 flag active deeper top PI lv=>
  have d:(Ki%8=0∧LO%8=0):=by
   have p:=site rfl
   clear * - p lv
   cases PI<;>simp only [utv,utO,uzm] at* <;>omega
  obtain ⟨sg,sz⟩:=d
  exact Slj (YM:=YM) (VW:=VW) (OR:=OR) (O8:=O8) KY AAo small pair (gd rfl) ACr ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ AD2 AFG ACP (joint rfl) OJ (deep (Or.inl rfl)).1.2 sg sz ((deep (Or.inl rfl)).2 rfl rfl)
 | @nq5_g8_2 flag active deeper top PI lv=>
  have d:(Ki%8=0∧LO%8=0):=by
   have p:=site rfl
   clear * - p lv
   cases PI<;>simp only [utv,utO,uzm] at* <;>omega
  obtain ⟨sg,sz⟩:=d
  exact M8h (YM:=YM) (VW:=VW) (OR:=OR) (O8:=O8) KY AAo small pair (gd rfl) ACr ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ AD2 AFG ACP (joint rfl) OJ (deep (Or.inl rfl)).1.2 sg sz ((deep (Or.inl rfl)).2 rfl rfl)
 | @FKs flag active pure ABP even deeper top PI=>
  exact Nq78F.Ikp (OR:=OR) KY AAo ACr ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ ACP (joint rfl) OJ
   (deep (Or.inl rfl)).1
 | @FD8 flag active pure ABP even deeper top PI=>
  exact Ov7 (YM:=YM) (VW:=VW) (OR:=OR) (O8:=O8) KY AAo small pair (gd rfl) ACr ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ AD2 AFG ACP (joint rfl) OJ (by omega) (deep (Or.inl rfl)).1
 | @nq6_s1_0 flag active ABP deeper top PI=>
  exact M8n (YM:=YM) (VW:=VW) (OR:=OR) (O8:=O8) KY AAo small pair (gd rfl) ACr ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ AD2 AFG ACP (joint rfl) OJ (deep (Or.inl rfl)).1.1 (by omega) (by omega) (deep (Or.inl rfl)).1.2 ABc.2 (contract (Or.inl rfl) rfl)
 | @FEG flag active ABP deeper top PI=>
  exact O5g (YM:=YM) (VW:=VW) (OR:=OR) (O8:=O8) KY AAo small pair (gd rfl) ACr ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ AD2 AFG ACP (joint rfl) OJ (deep (Or.inl rfl)).1.1 (by omega) (by omega) (deep (Or.inl rfl)).1.2 ABc.2 (contract (Or.inl rfl) rfl)
 | @nq6_g2_1 flag active ABP deeper top PI=>
  have d:(Ki%2=0∧LO%2=0):=by
   have p:=site rfl
   clear * - p
   cases PI<;>simp only [utv,utO,uzm] at* <;>omega
  obtain ⟨sg,sz⟩:=d
  exact SmD (YM:=YM) (VW:=VW) (OR:=OR) (O8:=O8) KY AAo small pair (gd rfl) ACr ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ AD2 AFG ACP (joint rfl) OJ (deep (Or.inl rfl)).1.1 sg sz (deep (Or.inl rfl)).1.2
 | @nr3_1 flag active=>
  exact SmE (YM:=YM) (VW:=VW) (OR:=OR) (O8:=O8) (Ayy:=flag) (A8N:=active) KY AAo small pair (gd rfl) ACr ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ AD2 AFG ACP (joint rfl) OJ (Ow rfl).1 (site rfl).1 (site rfl).2.1 (Ow rfl).2 (site rfl).2.2 (contract (Or.inr rfl) rfl rfl rfl) g.g60 g.g61 g.g68 g.g64 g.g65 g.g66 g.g67 g.g70
 | @EI8 flag active PI=>
  have bz:LO%2=0:=by have p:(Ki-LO)%2=0∧Ki%2=0:=ABc;clear * - p;omega
  have UZ:=EXr (YM:=YM) (VW:=VW) (OR:=OR) (O8:=O8) KY AAo small pair (gd rfl) ACr ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ AD2 AFG ACP (joint rfl) OJ (Ow rfl).1 ABc.2 bz (Ow rfl).2
  exact Nr78M.FHb KY AAo ACr ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ ACP (joint rfl) OJ
    (by simpa [ABY] using g.g60)
    (by simpa [ue7] using g.g61)
    (by simpa [ufK] using g.g65)
    (by simpa [ufS] using g.g62)
    (by simpa [ufT] using g.g64)
    (by simpa [ufb] using g.g66)
    (by simpa [ufQ] using g.g68)
    (by simpa [ufL] using g.g70)
    (by simpa [ufY] using g.g71 false)
    (OB UZ) (Ow rfl).1 ABc.2 bz
 | @EGj flag active PI=>
  have bz:LO%2=0:=by have p:(Ki-LO)%2=0∧Ki%2=0:=ABc;clear * - p;omega
  exact EXr (YM:=YM) (VW:=VW) (OR:=OR) (O8:=O8) KY AAo small pair (gd rfl) ACr ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ AD2 AFG ACP (joint rfl) OJ (Ow rfl).1 ABc.2 bz (Ow rfl).2
 | @FKv flag active pure ABP even deeper top PI=>
  refine Nr78U.FHb KY AAo ACr ⟨tr.1,tr.2.1,fun v=>tr.2.2 rfl⟩ ACP (joint rfl) OJ
    (by simpa [ABY] using g.g60) (by simpa [ue7] using g.g61)
    (by simpa [ufK] using g.g65) (by simpa [ufL] using g.g70)
 | @FKu flag active ABP even deeper top PI=>
  have UZ:=LS4 (YM:=YM) (VW:=VW) (OR:=OR) (O8:=O8) KY AAo small pair (gd rfl) ACr ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ AD2 AFG ACP (joint rfl) OJ (deep (Or.inr rfl)).1.1 (deep (Or.inr rfl)).1.2
  exact Nr78T.FHb KY AAo ACr ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ ACP (joint rfl) OJ
    (OB UZ) AD2 Bhd (deep (Or.inr rfl)).1.1 (deep (Or.inr rfl)).1.2
 | @FEK flag active ABP even deeper top PI=>
  exact LS4 (YM:=YM) (VW:=VW) (OR:=OR) (O8:=O8) KY AAo small pair (gd rfl) ACr ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ AD2 AFG ACP (joint rfl) OJ (deep (Or.inr rfl)).1.1 (deep (Or.inr rfl)).1.2
 | @FKt flag active PI=>
  have bz:LO%2=0:=by have p:(Ki-LO)%2=0∧Ki%2=0:=ABc;clear * - p;omega
  have pm:=EXr (YM:=YM) (VW:=zR-zT) (OR:=OR) (O8:=O8) KY AAo small pair (gd rfl) ACr ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ AD2 AFG ACP (joint rfl) OJ (Ow rfl).1 ABc.2 bz (by omega)
  have MG:=EWE KY AAo det small pair gd ACr tr AD2 AFG ACP joint OJ deep Ow ABc site contract g
  have h1:=LLD (YM:=YM) (VW:=VW) (OR:=OR) (O8:=O8) KY AAo small pair (gd rfl) ACr ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ AD2 AFG ACP (joint rfl) OJ (Ow rfl).2 ABc.2 bz
    (by have q:=EXr (YM:=YM) (VW:=zR-zT) (OR:=OR) (O8:=O8) KY AAo small pair (gd rfl) ACr ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ AD2 AFG ACP (joint rfl) OJ (Ow rfl).1 ABc.2 bz (by omega);clear * - q;omega)
    (by have q:=EWE KY AAo det small pair gd ACr tr AD2 AFG ACP joint OJ deep Ow ABc site contract g;clear * - q;omega)
    (by have q:=g.g60;simp only [ABY,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at q;clear * - q;omega)
  have Zl:=LJb (YM:=YM) (VW:=VW) (OR:=OR) (O8:=O8) KY AAo small pair (gd rfl) ACr ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ AD2 AFG ACP (joint rfl) OJ (Ow rfl).2 ABc.2 bz
    (by have q:=EXr (YM:=YM) (VW:=zR-zT) (OR:=OR) (O8:=O8) KY AAo small pair (gd rfl) ACr ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ AD2 AFG ACP (joint rfl) OJ (Ow rfl).1 ABc.2 bz (by omega);clear * - q;omega)
    (by have q:=EWE KY AAo det small pair gd ACr tr AD2 AFG ACP joint OJ deep Ow ABc site contract g;clear * - q;omega)
  have Vd:=LJc (YM:=YM) (VW:=VW) (OR:=OR) (O8:=O8) KY AAo small pair (gd rfl) ACr ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ AD2 AFG ACP (joint rfl) OJ (Ow rfl).2 ABc.2 bz
    (by have q:=EXr (YM:=YM) (VW:=zR-zT) (OR:=OR) (O8:=O8) KY AAo small pair (gd rfl) ACr ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ AD2 AFG ACP (joint rfl) OJ (Ow rfl).1 ABc.2 bz (by omega);clear * - q;omega)
    (by have q:=EWE KY AAo det small pair gd ACr tr AD2 AFG ACP joint OJ deep Ow ABc site contract g;clear * - q;omega)
    (by have q:=g.g60;simp only [ABY,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at q;clear * - q;omega)
  exact Nr78P.FHb KY AAo ACr ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ ACP (joint rfl) OJ
    (by simpa [ABY] using g.g60)
    (by simpa [ue7] using g.g61)
    (by simpa [ufK] using g.g65)
    (by simpa [ufS] using g.g62)
    (by simpa [ufT] using g.g64)
    (by simpa [ufb] using g.g66)
    (by simpa [ufQ] using g.g68)
    (by simpa [ufL] using g.g70)
    (by simpa [ufY] using g.g71 false)
    (OB pm)
    (by simpa [ufH] using g.g67)
    (OB MG)
    (OB Zl)
    (OB Vd)
    (OB h1)
    (Ow rfl).2 ABc.2 bz AD2 AFG Bhd
 | @FDq flag active PI=>
  have bz:LO%2=0:=by have p:(Ki-LO)%2=0∧Ki%2=0:=ABc;clear * - p;omega
  exact LLD (YM:=YM) (VW:=VW) (OR:=OR) (O8:=O8) KY AAo small pair (gd rfl) ACr ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ AD2 AFG ACP (joint rfl) OJ (Ow rfl).2 ABc.2 bz
    (by have q:=EXr (YM:=YM) (VW:=zR-zT) (OR:=OR) (O8:=O8) KY AAo small pair (gd rfl) ACr ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ AD2 AFG ACP (joint rfl) OJ (Ow rfl).1 ABc.2 bz (by omega);clear * - q;omega)
    (by have q:=EWE KY AAo det small pair gd ACr tr AD2 AFG ACP joint OJ deep Ow ABc site contract g;clear * - q;omega)
    (by have q:=g.g60;simp only [ABY,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at q;clear * - q;omega)
 | @FDR flag active PI=>
  have bz:LO%2=0:=by have p:(Ki-LO)%2=0∧Ki%2=0:=ABc;clear * - p;omega
  exact Okk (YM:=YM) (VW:=VW) (OR:=OR) (O8:=O8) KY AAo small pair (gd rfl) ACr ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ AD2 AFG ACP (joint rfl) OJ (Ow rfl).2 ABc.2 bz
    (by have q:=EWE KY AAo det small pair gd ACr tr AD2 AFG ACP joint OJ deep Ow ABc site contract g;clear * - q;omega)
 | @FDS flag active PI=>
  have bz:LO%2=0:=by have p:(Ki-LO)%2=0∧Ki%2=0:=ABc;clear * - p;omega
  exact LJb (YM:=YM) (VW:=VW) (OR:=OR) (O8:=O8) KY AAo small pair (gd rfl) ACr ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ AD2 AFG ACP (joint rfl) OJ (Ow rfl).2 ABc.2 bz
    (by have q:=EXr (YM:=YM) (VW:=zR-zT) (OR:=OR) (O8:=O8) KY AAo small pair (gd rfl) ACr ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ AD2 AFG ACP (joint rfl) OJ (Ow rfl).1 ABc.2 bz (by omega);clear * - q;omega)
    (by have q:=EWE KY AAo det small pair gd ACr tr AD2 AFG ACP joint OJ deep Ow ABc site contract g;clear * - q;omega)
 | @FDT flag active PI=>
  have bz:LO%2=0:=by have p:(Ki-LO)%2=0∧Ki%2=0:=ABc;clear * - p;omega
  exact LJc (YM:=YM) (VW:=VW) (OR:=OR) (O8:=O8) KY AAo small pair (gd rfl) ACr ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ AD2 AFG ACP (joint rfl) OJ (Ow rfl).2 ABc.2 bz
    (by have q:=EXr (YM:=YM) (VW:=zR-zT) (OR:=OR) (O8:=O8) KY AAo small pair (gd rfl) ACr ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ AD2 AFG ACP (joint rfl) OJ (Ow rfl).1 ABc.2 bz (by omega);clear * - q;omega)
    (by have q:=EWE KY AAo det small pair gd ACr tr AD2 AFG ACP joint OJ deep Ow ABc site contract g;clear * - q;omega)
    (by have q:=g.g60;simp only [ABY,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at q;clear * - q;omega)
 | @nr6_s1_0 flag active deeper top PI=>
  exact M8p (YM:=YM) (VW:=VW) (OR:=OR) (O8:=O8) KY AAo small pair (gd rfl) ACr ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ AD2 AFG ACP (joint rfl) OJ (deep (Or.inr rfl)).1.2 (by omega) (by omega) ((deep (Or.inr rfl)).2 rfl rfl) ABc.2 (contract (Or.inr rfl) rfl)
 | @FEI flag active deeper top PI=>
  exact O5i (YM:=YM) (VW:=VW) (OR:=OR) (O8:=O8) KY AAo small pair (gd rfl) ACr ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ AD2 AFG ACP (joint rfl) OJ (deep (Or.inr rfl)).1.2 (by omega) (by omega) ((deep (Or.inr rfl)).2 rfl rfl) ABc.2 (contract (Or.inr rfl) rfl)
 | @nr6_s2_0 flag active deeper top=>
  exact M8q (YM:=YM) (VW:=VW) (OR:=OR) (O8:=O8) (Ayy:=flag) (A8N:=active) KY AAo small pair (gd rfl) ACr ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ AD2 AFG ACP (joint rfl) OJ (deep (Or.inr rfl)).1.2 (site rfl).1 (site rfl).2.1 ((deep (Or.inr rfl)).2 rfl rfl) (site rfl).2.2 (contract (Or.inr rfl) rfl) g.g60 g.g68 g.g65 g.g67 g.g70
 | @FEJ flag active deeper top=>
  exact O5j (YM:=YM) (VW:=VW) (OR:=OR) (O8:=O8) (Ayy:=flag) (A8N:=active) KY AAo small pair (gd rfl) ACr ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ AD2 AFG ACP (joint rfl) OJ (deep (Or.inr rfl)).1.2 (site rfl).1 (site rfl).2.1 ((deep (Or.inr rfl)).2 rfl rfl) (site rfl).2.2 (contract (Or.inr rfl) rfl) g.g60 g.g68 g.g65 g.g67 g.g70
 | @nr6_g4_0 flag active deeper top PI lv=>
  have d:(Ki%4=0∧LO%4=0):=by
   have p:=site rfl
   clear * - p lv
   cases PI<;>simp only [utv,utO,uzm] at* <;>omega
  obtain ⟨sg,sz⟩:=d
  exact M8o (YM:=YM) (VW:=VW) (OR:=OR) (O8:=O8) KY AAo small pair (gd rfl) ACr ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ AD2 AFG ACP (joint rfl) OJ (deep (Or.inr rfl)).1.2 sg sz ((deep (Or.inr rfl)).2 rfl rfl)
 | @FEH flag active deeper top PI lv=>
  have d:(Ki%4=0∧LO%4=0):=by
   have p:=site rfl
   clear * - p lv
   cases PI<;>simp only [utv,utO,uzm] at* <;>omega
  obtain ⟨sg,sz⟩:=d
  exact O5h (YM:=YM) (VW:=VW) (OR:=OR) (O8:=O8) KY AAo small pair (gd rfl) ACr ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ AD2 AFG ACP (joint rfl) OJ (deep (Or.inr rfl)).1.2 sg sz ((deep (Or.inr rfl)).2 rfl rfl)
theorem Rnr {n:FIq} {c:Tag} {flag active flat pure ABP even deeper top:Bool} {PI:ARr}
 {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8 WA:ℤ}

 (gate:Ae4 n c flag active flat pure ABP even deeper top PI)
 (KY:Cell c zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw) (AAo:AHb c zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (det:ulN c flag active (zk+4*zH) zo zl za zg KQ zR zT zv zw YM)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:c.zero=false→zd+2*min zg Ki≤zP)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd (c.zero=false))
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (Bhd:OR=0∨(OR=1∧ze=1∧zi=0∧zH=0∧0<za))
 (ACP:zs=max 0 (-WA))
 (joint:c.zero=false→uoL zo zl zg Ki KQ LO zR zT zP zd WA)
 (OJ:uoO za ze zi zm zo zd Ki KQ LO)
 (deep:(c=.nq∨c=.nr)→uwk flat pure ABP zR zT VW)
 (Ow:ABP=true→if deeper then (zR-zT)%32=0∧(if top then (zR-zT)%64=0 else zR-zT-(zR-zT)%64≤VW) else zR-zT-(zR-zT)%32≤VW)
 (ABc:if even then (Ki-LO)%2=0∧Ki%2=0 else Ki-(Ki-LO)%2≤O8∧Ki-Ki%2≤O8)
 (site:even=true→utv PI Ki LO O8)
 (contract:(c=.nq∨c=.nr)→flat=true→AqF even pure ABP PI Ki LO O8 zR zT WA)
 (g:Buf c flag active flat pure ABP even deeper top PI zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW OR O8):
  0≤ufq n zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW OR O8:=by
 by_cases UZ:n=.EGy
 · subst n
   cases gate with
   | @EGy flag flat pure ABP even deeper top PI=>
    have C7X:=HUz (n:=.EV2) .EV2 KY AAo det small pair gd ACr tr AD2 AFG Bhd ACP joint OJ deep Ow ABc site contract g (by intro heq;cases heq)
    have Ub:=HUz (n:=.DzY) .DzY KY AAo det small pair gd ACr tr AD2 AFG Bhd ACP joint OJ deep Ow ABc site contract g (by intro heq;cases heq)
    have Xz:=HUz (n:=.EVj) .EVj KY AAo det small pair gd ACr tr AD2 AFG Bhd ACP joint OJ deep Ow ABc site contract g (by intro heq;cases heq)
    exact Eight78W.OcB KY AAo det ⟨tr.1,tr.2.1,fun v=>False.elim v⟩ Bhd
     (by clear * - C7X;simp only [ufq] at C7X;omega)
     (by clear * - Ub;simp only [ufq] at Ub;omega)
     (by simpa only [ufq] using Xz)
     (by simpa [ufL] using g.g70)
     (by simpa [ufY] using g.g71 false)
     (by simpa [ufQ] using g.g68)
     (by simpa [ufP] using g.g63)
     (by simpa [ufK] using g.g65)
     (by simpa [ufb] using g.g66)
     (by simpa [ufp] using g.F1h)
     (by simpa [ufh] using g.Hrq)
     (by simpa [ufS] using g.g62)
     (by simpa [ABY] using g.g60)
 · exact HUz gate KY AAo det small pair gd ACr tr AD2 AFG Bhd ACP joint OJ deep Ow ABc site contract g UZ
theorem OyI {n:FIq} {c:Tag} {flag active flat pure ABP even deeper top:Bool} {PI:ARr}
 {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw YM VW OR O8 WA:ℤ}

 (gate:Ae4 n c flag active flat pure ABP even deeper top PI)
 (KY:Cell c zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw) (AAo:AHb c zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (det:ulN c flag active (zk+4*zH) zo zl za zg KQ zR zT zv zw YM)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:c.zero=false→zd+2*min zg Ki≤zP)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd (c.zero=false))
 (AD2:0≤OR) (AFG:ze=1→zi=0→zH=0→0<za→1≤OR)
 (Bhd:OR=0∨(OR=1∧ze=1∧zi=0∧zH=0∧0<za))
 (ACP:zs=max 0 (-WA))
 (joint:c.zero=false→uoL zo zl zg Ki KQ LO zR zT zP zd WA)
 (OJ:uoO za ze zi zm zo zd Ki KQ LO)
 (root:u2s c flat zR zT VW)
 (deep:(c=.nq∨c=.nr)→uwk flat pure ABP zR zT VW)
 (Ow:ABP=true→if deeper then (zR-zT)%32=0∧(if top then (zR-zT)%64=0 else zR-zT-(zR-zT)%64≤VW) else zR-zT-(zR-zT)%32≤VW)
 (ABc:if even then (Ki-LO)%2=0∧Ki%2=0 else Ki-(Ki-LO)%2≤O8∧Ki-Ki%2≤O8)
 (site:even=true→utv PI Ki LO O8)
 (contract:(c=.nq∨c=.nr)→flat=true→AqF even pure ABP PI Ki LO O8 zR zT WA)
 :0≤ufq n zk zl zs za zd zo (za%2) zi zb KQ zP zR zH zT zv zw YM VW OR O8:=by
 refine Rnr gate KY AAo det small pair gd ACr tr AD2 AFG Bhd ACP joint OJ deep Ow ABc site contract ?_
 exact ⟨
  charge KY AAo,
  G1C KY AAo,
  IAr KY AAo,
  MvU KY AAo det,
  MvV KY AAo det AD2 AFG,
  uz8 KY AAo det AD2 AFG,
  IAs KY AAo det small AD2 AFG,
  MvW KY AAo det small AD2 AFG,
  MvY KY AAo det small AD2 AFG,
  MvX KY AAo det small gd root AD2 AFG,
  MvZ KY AAo det small gd ⟨root,fun e=>(deep (Or.inl e)).1⟩ AD2 AFG,
  Mva KY AAo det small gd ⟨root,deep⟩ AD2 AFG ⟨ACr,ABc⟩,
  Mvb KY AAo det small gd ⟨root,deep⟩ AD2 AFG ⟨ACr,ABc⟩,
  fun alt=>Mvc KY AAo det small gd ⟨root,deep⟩ pair AD2 AFG ⟨ACr,ABc⟩ Ow site⟩
theorem SGl {even pure ABP:Bool} {PI:ARr} {R T g z KX cost:G}
 (rn:R≠0) (tn:T≠0) (nz:z*R+g*T≠0)
 (ch:Mst even PI g z cost)
 (deep:∀ x:L,uwk true pure ABP (ord x R) (ord x T) (ord x KX)) (x:L):
 AqF even pure ABP PI (ord x g) (ord x z) (ord x cost) (ord x R) (ord x T) (ord x (z*R+g*T)):=by
 cases even
 ·apply ch R T rn tn nz _ x
  intro y
  have h:(ord y R-ord y T)%4=0:=(deep y).1.1
  omega
 cases PI
 ·exact ch R T rn tn nz (fun y=>(deep y).1.1) x
 ·intro pp
  subst pure
  exact ch R T rn tn nz (fun y=>(deep y).1.2) x
 ·intro pp ff
  subst pure ABP
  exact ch R T rn tn nz (fun y=>(deep y).2 rfl rfl) x
 ·exact True.intro
set_option maxHeartbeats 22000000 in
theorem Rpm {D:Mt} {s:Ra D}
    {p q:K[X]} {R T:E} (A:Ym s p q R T)
    (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q)
    (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0) (r:K[X])
    (p2:p^2=(D.gj 2*D.gj 0).derivative)
    (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
    (Rn:R≠0) (Tn:T≠0) (Φn:A.Akq B≠0)
    (norm:(D.f1.map KT).eval (iV s)/KT (D.gj 2)=
     (KT LY)^3*R^4+(KT LY)^4*T^4)
    (width:D.Mg+1-5*wY+2*(D.n0+D.n1)<531403)
    (Kw:∀ i,D.k i≤3)
    (ADn:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0∨
     D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    {c:Tag} {v w:G} (j:Pass A r c v w):
    let k:=Mb (udG p q r)-4*(D.n3:ℤ)
    let l:= -Mb (ud5 s q r)
    let Qw:ℤ:=A.secondPhiPoleDegree B
    let i:ℤ:=(D.n0+D.n1:ℕ)
    let a:ℤ:=(D.gj 2).natDegree
    let d:=Mb B.next
    let o:=Mb A.Ow.next
    let b:ℤ:=D.n1
    let z:ℤ:=(uby.Px (D.gj 2)).natDegree
    let y:ℤ:=A.Ow.den.natDegree
    ∃ flag active:Bool,0≤ufP c flag k l Qw a d o z i b y (Mb A.P) (Mb R) D.n3 (Mb T)
     (Mb v)
     (c.limit (Ym.Aaa D s) (distance A) (height A))
     (AvC c flag (Ym.Aaa D s) (distance A))∧
    0≤ufT c flag active k l Qw a d o z i b y (Mb A.P) (Mb R) D.n3 (Mb T)
     (Mb v)
     (c.limit (Ym.Aaa D s) (distance A) (height A))
     (AvC c flag (Ym.Aaa D s) (distance A)) (ucu.sK D:ℤ)∧
    0≤ufK c flag active k l Qw a d o z i b y (Mb A.P) (Mb R) D.n3 (Mb T)
     (Mb v)
     (c.limit (Ym.Aaa D s) (distance A) (height A))
     (AvC c flag (Ym.Aaa D s) (distance A)) (ucu.sK D:ℤ)∧
    0≤ufb c flag active k l Qw a d o z i b y (Mb A.P) (Mb R) D.n3 (Mb T)
     (Mb v)
     (c.limit (Ym.Aaa D s) (distance A) (height A))
     (AvC c flag (Ym.Aaa D s) (distance A)) (ucu.sK D:ℤ)∧
    0≤ufp c flag active k l Qw a d o z i b y (Mb A.P) (Mb R) D.n3 (Mb T)
     (Mb v)
     (c.limit (Ym.Aaa D s) (distance A) (height A))
     (AvC c flag (Ym.Aaa D s) (distance A)) (ucu.sK D:ℤ)∧
    0≤ufh c flag active k l Qw a d o z i b y (Mb A.P) (Mb R) D.n3 (Mb T)
     (Mb v)
     (c.limit (Ym.Aaa D s) (distance A) (height A))
     (AvC c flag (Ym.Aaa D s) (distance A)) (ucu.sK D:ℤ)∧
    ∃ flat pure ABP even:Bool,
    0≤ufH c flag flat k l Qw a d o z i b y (Mb A.P) (Mb R) D.n3 (Mb T)
     (Mb v)
     (c.limit (Ym.Aaa D s) (distance A) (height A))
     (AvC c flag (Ym.Aaa D s) (distance A)) ((Ym.Aaa D s-2097152-4*Mb T)/4)∧
    0≤ufQ c flag flat pure k l Qw a d o z i b y (Mb A.P) (Mb R) D.n3 (Mb T)
     (Mb v)
     (c.limit (Ym.Aaa D s) (distance A) (height A))
     (AvC c flag (Ym.Aaa D s) (distance A)) ((Ym.Aaa D s-2097152-4*Mb T)/4)∧
    0≤ufi c flag flat pure ABP even k l Qw a d o z i b y (Mb A.P) (Mb R) D.n3 (Mb T)
     (Mb v)
     (c.limit (Ym.Aaa D s) (distance A) (height A))
     (AvC c flag (Ym.Aaa D s) (distance A)) ((Ym.Aaa D s-2097152-4*Mb T)/4) (ucu.sK D:ℤ) (2*(max B.num.natDegree B.den.natDegree:ℤ))∧
    0≤ufL c flag flat pure ABP even k l Qw a d o z i b y (Mb A.P) (Mb R) D.n3 (Mb T)
     (Mb v)
     (c.limit (Ym.Aaa D s) (distance A) (height A))
     (AvC c flag (Ym.Aaa D s) (distance A)) ((Ym.Aaa D s-2097152-4*Mb T)/4) (ucu.sK D:ℤ) (2*(max B.num.natDegree B.den.natDegree:ℤ))∧
    ∃ (deeper top:Bool) (PI:ARr),(∀ alt,0≤ufY c flag active flat pure ABP even alt deeper top PI k l Qw a d o z i b y (Mb A.P) (Mb R) D.n3 (Mb T)
     (Mb v)
     (c.limit (Ym.Aaa D s) (distance A) (height A))
     (AvC c flag (Ym.Aaa D s) (distance A)) ((Ym.Aaa D s-2097152-4*Mb T)/4) (ucu.sK D:ℤ) (2*(max B.num.natDegree B.den.natDegree:ℤ)))∧
    ∀ n,Ae4 n c flag active flat pure ABP even deeper top PI→0≤ufq n k l Qw a d o z i b y (Mb A.P) (Mb R) D.n3 (Mb T)
     (Mb v)
     (c.limit (Ym.Aaa D s) (distance A) (height A))
     (AvC c flag (Ym.Aaa D s) (distance A)) ((Ym.Aaa D s-2097152-4*Mb T)/4) (ucu.sK D:ℤ) ((max B.num.natDegree B.den.natDegree:ℤ)+B.den.natDegree):=by
  obtain ⟨flag,active,extra,_,limit,info⟩:=j.AB3
  obtain ⟨flat,pure,ABP,deeper,top,charge,_,bound67,at67,GWr⟩:=Sjv A j Rn Tn norm
  obtain ⟨even,PI,cost2,_,lim2,charge2,at2⟩:=Skj A B (A.uln B bn width).1
  refine ⟨flag,active,?_⟩
  let k:=udG p q r
  let u:=ud5 s q r
  let a:=KT (D.gj 2)
  let Φ:=ext (A.Akq B)
  let pΦ:=(ratModel Φ).denom.roots.toFinset
  let Ay0:=LC (ext k)∪LC (ext u)
  let BB2:=LC (ext B.next)∪(LC (ext A.P)∪LC (ext a))
  let ADK:=((D.gj 2).map jK).roots.toFinset
  let CNN:=(pΦ∪uil D)∪((ui8 D∪ADK)∪LC (ext A.Ow.next))
  let den:=KT A.Ow.den
  let Cdi:=LC (ext den)∪(LC v∪((LC (ext R)∪LC (ext T))∪(LC w∪(LC extra∪(LC charge∪LC cost2)))))
  let set:=(Ay0∪BB2)∪(CNN∪Cdi)
  have ck:LC (ext k)⊆set:=
   Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have cu:LC (ext u)⊆set:=
   Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have cf:LC (ext B.next)⊆set:=
   Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_left)
  have cp:LC (ext A.P)⊆set:=Finset.subset_union_left.trans
   (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_left))
  have ca:LC (ext a)⊆set:=Finset.subset_union_right.trans
   (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_left))
  have AtV:CNN⊆set:=Finset.subset_union_left.trans Finset.subset_union_right;have BgG:Cdi⊆set:=Finset.subset_union_right.trans Finset.subset_union_right;have cd:LC (ext den)⊆set:=Finset.subset_union_left.trans BgG;have cv:LC v⊆set:=Finset.subset_union_left.trans (Finset.subset_union_right.trans BgG)
  have crt:LC (ext R)∪LC (ext T)⊆set:=
   Finset.subset_union_left.trans (Finset.subset_union_right.trans (Finset.subset_union_right.trans BgG))
  have U1:LC w∪(LC extra∪(LC charge∪LC cost2))⊆set:=
   Finset.subset_union_right.trans (Finset.subset_union_right.trans (Finset.subset_union_right.trans BgG))
  have cw:LC w⊆set:=Finset.subset_union_left.trans U1
  have ce:LC extra⊆set:=Finset.subset_union_left.trans (Finset.subset_union_right.trans U1)
  have Uk:LC charge∪LC cost2⊆set:=Finset.subset_union_right.trans (Finset.subset_union_right.trans U1)
  have Uj:LC charge⊆set:=Finset.subset_union_left.trans Uk
  have Ur:LC cost2⊆set:=Finset.subset_union_right.trans Uk
  have SW:(∑ x∈set,ord x cost2)=Mb cost2:=
   ujp cost2 set (Finset.subset_union_left.trans Ur) (Finset.subset_union_right.trans Ur)
  have Qv:(∑ x∈set,ord x charge)=Mb charge:=
   ujp charge set (Finset.subset_union_left.trans Uj) (Finset.subset_union_right.trans Uj)
  have cr:LC (ext R)⊆set:=Finset.subset_union_left.trans crt;have tsT:=PL T Tn set (Finset.subset_union_right.trans crt);have rs:=PL R Rn set cr;have ct:pΦ⊆set:=Finset.subset_union_left.trans (Finset.subset_union_left.trans AtV)
  have cc:uil D⊆set:=Finset.subset_union_right.trans (Finset.subset_union_left.trans AtV);have co:ui8 D∪ADK⊆set:=Finset.subset_union_left.trans (Finset.subset_union_right.trans AtV);have cl:LC (ext A.Ow.next)⊆set:=Finset.subset_union_right.trans (Finset.subset_union_right.trans AtV);have ks:=PL k (ukF s p q r p2 q2 r2) set ck
  have us:=PL u (ukT s p0 q r q2 r2) set cu;have fs:=PL B.next B.next_ne set cf;have ts:=uxK Φ set ct;have three:=uo9 D Kw set cc
  have slots:=umP D set;have Ay7:=PL a (Uo _ D.ucc) set ca
  have BbB:(∑ x∈set,ord x (ext a))=((D.gj 2).natDegree:ℤ):=by
   dsimp only[a] at Ay7
   rw[AAJ] at Ay7
   exact Ay7
  let z:ℤ:=(uby.Px (D.gj 2)).natDegree
  let odd (x:L):=ord x (ext a)%2
  have Ar7:(∑ x∈set,odd x)=z:=by
   have h:=unq jK (D.gj 2) D.ucc set
    (Finset.subset_union_right.trans co)
   unfold z
   rw[h,Nat.cast_sum]
   apply Finset.sum_congr rfl
   intro x _
   dsimp only[odd,a]
   rw[ucj];omega
  let b:=uem D
  have bs:(∑ x∈set,b x)=(D.n1:ℤ):=urE D set (Finset.subset_union_left.trans co);have ls:=PL A.Ow.next A.Ow.next_ne _ cl
  let Qw (x:L):=((-ord x Φ).toNat:ℤ)
  have zs:(∑ x∈set,Qw x)=((A.secondPhiPoleDegree B):ℤ):=by
   dsimp only[Qw]
   rw[← Nat.cast_sum,ts]
   rfl
  have pn (x:L):Qw x=max 0 (-ord x Φ):=by dsimp only[Qw];omega
  let val (x:L):=ord x (ext k)-4*udQ D x
  have vs:(∑ x∈set,val x)=Mb k-4*(D.n3:ℤ):=by
   dsimp only[val]
   rw[Finset.sum_sub_distrib,← Finset.mul_sum,ks,three]
  have ds:(∑ x∈set,ord x (ext den))=(A.Ow.den.natDegree:ℤ):=by
   have h:=PL den (Uo _ A.Ow.ASI) set cd
   dsimp only[den] at h
   rwa [AAJ] at h
  have dv:(∑ x∈set,ord x v)=Mb v:=
   ujp v set (Finset.subset_union_left.trans cv) (Finset.subset_union_right.trans cv)
  have dw:(∑ x∈set,ord x w)=Mb w:=
   ujp w set (Finset.subset_union_left.trans cw) (Finset.subset_union_right.trans cw)
  have de:(∑ x∈set,ord x extra)=Mb extra:=
   ujp extra set (Finset.subset_union_left.trans ce) (Finset.subset_union_right.trans ce)
  have ps:(∑ x∈set,ord x (ext A.P))=Mb A.P:=by
   by_cases h:A.P=0
   ·rw[ujp _ _ (Finset.subset_union_left.trans cp) (Finset.subset_union_right.trans cp),
      h,map_zero]
    simp[Mb]
   exact PL A.P h set cp
  constructor
  ·have row (x:L) (_:x∈set):
     0≤ufP c flag (val x) (-ord x (ext u)) (Qw x) (ord x (ext a)) (ord x (ext B.next))
      (ord x (ext A.Ow.next)) (odd x) (oM D x) (b x) (ord x (ext den))
      (ord x (ext A.P)) (ord x (ext R)) (udQ D x) (ord x (ext T)) (ord x v) (ord x w) (ord x extra):=by
    obtain ⟨e,m,KZ,Bmq⟩:=site A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width Kw ADn x j
    rw[pn]
    refine MvU (active:=active) Bmq (AAo A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width Kw ADn x j) ?_
    dsimp only[val]
    rw[sub_add_cancel]
    exact info x
   have cost:=Finset.sum_nonneg row;have form:=SKU c flag set val (fun x=> -ord x (ext u)) Qw (fun x=>ord x (ext a))
      (fun x=>ord x (ext B.next)) (fun x=>ord x (ext A.Ow.next)) odd (oM D) b
      (fun x=>ord x (ext den)) (fun x=>ord x (ext A.P)) (fun x=>ord x (ext R)) (udQ D)
      (fun x=>ord x (ext T)) (fun x=>ord x v) (fun x=>ord x w) (fun x=>ord x extra)
   rw[form,vs,Finset.sum_neg_distrib,us,zs,BbB,fs,ls,Ar7,bs,ds,ps,rs,three,tsT,dv,dw,de] at cost
   exact SKT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cost slots (le_refl _) j.lc limit
  constructor
  ·have row (x:L) (_:x∈set):
     0≤ufT c flag active (val x) (-ord x (ext u)) (Qw x) (ord x (ext a)) (ord x (ext B.next))
      (ord x (ext A.Ow.next)) (odd x) (oM D x) (b x) (ord x (ext den))
      (ord x (ext A.P)) (ord x (ext R)) (udQ D x) (ord x (ext T)) (ord x v) (ord x w) (ord x extra) (AT2 D x):=by
    obtain ⟨e,m,KZ,me,_,_,Bmq⟩:=D16 A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width Kw ADn x j
    rw[pn]
    refine MvV Bmq (AAo A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width Kw ADn x j) ?_ (by unfold AT2;split<;>decide) ?_
    ·dsimp only[val]
     rw[sub_add_cancel]
     exact info x
    ·intro he hi hv ha
     exact Nr Kw (me.trans he) hi hv ha
   have cost:=Finset.sum_nonneg row;have form:=SKW c flag active set val (fun x=> -ord x (ext u)) Qw (fun x=>ord x (ext a))
      (fun x=>ord x (ext B.next)) (fun x=>ord x (ext A.Ow.next)) odd (oM D) b
      (fun x=>ord x (ext den)) (fun x=>ord x (ext A.P)) (fun x=>ord x (ext R)) (udQ D)
      (fun x=>ord x (ext T)) (fun x=>ord x v) (fun x=>ord x w) (fun x=>ord x extra) (AT2 D)
   rw[form,vs,Finset.sum_neg_distrib,us,zs,BbB,fs,ls,Ar7,bs,ds,ps,rs,three,tsT,dv,dw,de] at cost
   exact SKV _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cost slots (le_refl _) j.lc limit (Pn D set)
  constructor
  ·have row (x:L) (_:x∈set):
     0≤ufK c flag active (val x) (-ord x (ext u)) (Qw x) (ord x (ext a)) (ord x (ext B.next))
      (ord x (ext A.Ow.next)) (odd x) (oM D x) (b x) (ord x (ext den))
      (ord x (ext A.P)) (ord x (ext R)) (udQ D x) (ord x (ext T)) (ord x v) (ord x w) (ord x extra) (AT2 D x):=by
    obtain ⟨e,m,KZ,me,_,_,Bmq⟩:=D16 A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width Kw ADn x j
    rw[pn]
    refine uz8 Bmq (AAo A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width Kw ADn x j) ?_ (by unfold AT2;split<;>decide) ?_
    ·dsimp only[val]
     rw[sub_add_cancel]
     exact info x
    ·intro he hi hv ha
     exact Nr Kw (me.trans he) hi hv ha
   have cost:=Finset.sum_nonneg row;have form:=SKY c flag active set val (fun x=> -ord x (ext u)) Qw (fun x=>ord x (ext a))
      (fun x=>ord x (ext B.next)) (fun x=>ord x (ext A.Ow.next)) odd (oM D) b
      (fun x=>ord x (ext den)) (fun x=>ord x (ext A.P)) (fun x=>ord x (ext R)) (udQ D)
      (fun x=>ord x (ext T)) (fun x=>ord x v) (fun x=>ord x w) (fun x=>ord x extra) (AT2 D)
   rw[form,vs,Finset.sum_neg_distrib,us,zs,BbB,fs,ls,Ar7,bs,ds,ps,rs,three,tsT,dv,dw,de] at cost
   exact SKX _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cost slots (le_refl _) j.lc limit (Pn D set)
  constructor
  ·have row (x:L) (_:x∈set):
     0≤ufb c flag active (val x) (-ord x (ext u)) (Qw x) (ord x (ext a)) (ord x (ext B.next))
      (ord x (ext A.Ow.next)) (odd x) (oM D x) (b x) (ord x (ext den))
      (ord x (ext A.P)) (ord x (ext R)) (udQ D x) (ord x (ext T)) (ord x v) (ord x w) (ord x extra) (AT2 D x):=by
    obtain ⟨e,m,KZ,me,BAy,_,Bmq⟩:=D16 A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width Kw ADn x j
    rw[pn]
    refine IAs Bmq (AAo A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width Kw ADn x j) ?_ BAy (by unfold AT2;split<;>decide) ?_
    ·dsimp only[val]
     rw[sub_add_cancel]
     exact info x
    ·intro he hi hv ha
     exact Nr Kw (me.trans he) hi hv ha
   have cost:=Finset.sum_nonneg row;have form:=SKa c flag active set val (fun x=> -ord x (ext u)) Qw (fun x=>ord x (ext a))
      (fun x=>ord x (ext B.next)) (fun x=>ord x (ext A.Ow.next)) odd (oM D) b
      (fun x=>ord x (ext den)) (fun x=>ord x (ext A.P)) (fun x=>ord x (ext R)) (udQ D)
      (fun x=>ord x (ext T)) (fun x=>ord x v) (fun x=>ord x w) (fun x=>ord x extra) (AT2 D)
   rw[form,vs,Finset.sum_neg_distrib,us,zs,BbB,fs,ls,Ar7,bs,ds,ps,rs,three,tsT,dv,dw,de] at cost
   exact SKZ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cost slots (le_refl _) j.lc limit (Pn D set)
  constructor
  ·have row (x:L) (_:x∈set):
     0≤ufp c flag active (val x) (-ord x (ext u)) (Qw x) (ord x (ext a)) (ord x (ext B.next))
      (ord x (ext A.Ow.next)) (odd x) (oM D x) (b x) (ord x (ext den))
      (ord x (ext A.P)) (ord x (ext R)) (udQ D x) (ord x (ext T)) (ord x v) (ord x w) (ord x extra) (AT2 D x):=by
    obtain ⟨e,m,KZ,me,BAy,_,Bmq⟩:=D16 A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width Kw ADn x j
    rw[pn]
    refine MvW Bmq (AAo A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width Kw ADn x j) ?_ BAy (by unfold AT2;split<;>decide) ?_
    ·dsimp only[val]
     rw[sub_add_cancel]
     exact info x
    ·intro he hi hv ha
     exact Nr Kw (me.trans he) hi hv ha
   have cost:=Finset.sum_nonneg row;have form:=SKc c flag active set val (fun x=> -ord x (ext u)) Qw (fun x=>ord x (ext a))
      (fun x=>ord x (ext B.next)) (fun x=>ord x (ext A.Ow.next)) odd (oM D) b
      (fun x=>ord x (ext den)) (fun x=>ord x (ext A.P)) (fun x=>ord x (ext R)) (udQ D)
      (fun x=>ord x (ext T)) (fun x=>ord x v) (fun x=>ord x w) (fun x=>ord x extra) (AT2 D)
   rw[form,vs,Finset.sum_neg_distrib,us,zs,BbB,fs,ls,Ar7,bs,ds,ps,rs,three,tsT,dv,dw,de] at cost
   exact SKb _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cost slots (le_refl _) j.lc limit (Pn D set)
  constructor
  ·have row (x:L) (_:x∈set):
     0≤ufh c flag active (val x) (-ord x (ext u)) (Qw x) (ord x (ext a)) (ord x (ext B.next))
      (ord x (ext A.Ow.next)) (odd x) (oM D x) (b x) (ord x (ext den))
      (ord x (ext A.P)) (ord x (ext R)) (udQ D x) (ord x (ext T)) (ord x v) (ord x w) (ord x extra) (AT2 D x):=by
    obtain ⟨e,m,KZ,me,BAy,_,Bmq⟩:=D16 A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width Kw ADn x j
    rw[pn]
    refine MvY Bmq (AAo A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width Kw ADn x j) ?_ BAy (by unfold AT2;split<;>decide) ?_
    ·dsimp only[val]
     rw[sub_add_cancel]
     exact info x
    ·intro he hi hv ha
     exact Nr Kw (me.trans he) hi hv ha
   have cost:=Finset.sum_nonneg row;have form:=SKg c flag active set val (fun x=> -ord x (ext u)) Qw (fun x=>ord x (ext a))
      (fun x=>ord x (ext B.next)) (fun x=>ord x (ext A.Ow.next)) odd (oM D) b
      (fun x=>ord x (ext den)) (fun x=>ord x (ext A.P)) (fun x=>ord x (ext R)) (udQ D)
      (fun x=>ord x (ext T)) (fun x=>ord x v) (fun x=>ord x w) (fun x=>ord x extra) (AT2 D)
   rw[form,vs,Finset.sum_neg_distrib,us,zs,BbB,fs,ls,Ar7,bs,ds,ps,rs,three,tsT,dv,dw,de] at cost
   exact SKf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cost slots (le_refl _) j.lc limit (Pn D set)
  ·refine ⟨flat,pure,ABP,even,?_⟩
   constructor
   ·have row (x:L) (_:x∈set):
      0≤ufH c flag flat (val x) (-ord x (ext u)) (Qw x) (ord x (ext a)) (ord x (ext B.next))
       (ord x (ext A.Ow.next)) (odd x) (oM D x) (b x) (ord x (ext den))
       (ord x (ext A.P)) (ord x (ext R)) (udQ D x) (ord x (ext T)) (ord x v) (ord x w) (ord x extra) (ord x charge):=by
     obtain ⟨e,m,KZ,me,BAy,_,Bmq⟩:=D16 A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width Kw ADn x j
     rw[pn]
     refine MvX (active:=active) Bmq (AAo A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width Kw ADn x j) ?_ BAy ?_ (at67 x).1 (show 0≤AT2 D x by unfold AT2;split<;>decide) ?_
     ·dsimp only[val]
      rw[sub_add_cancel]
      exact info x
     ·intro no
      have P7:A.P≠0:=fun eq=>Bool.false_ne_true (no.symm.trans (j.oY.mpr eq))
      exact F9U A B x P7
     ·intro he hi hv ha
      exact Nr Kw (me.trans he) hi hv ha
    have cost:=Finset.sum_nonneg row;have form:=SKe c flag flat set val (fun x=> -ord x (ext u)) Qw (fun x=>ord x (ext a))
       (fun x=>ord x (ext B.next)) (fun x=>ord x (ext A.Ow.next)) odd (oM D) b
       (fun x=>ord x (ext den)) (fun x=>ord x (ext A.P)) (fun x=>ord x (ext R)) (udQ D)
       (fun x=>ord x (ext T)) (fun x=>ord x v) (fun x=>ord x w) (fun x=>ord x extra) (fun x=>ord x charge)
    rw[form,vs,Finset.sum_neg_distrib,us,zs,BbB,fs,ls,Ar7,bs,ds,ps,rs,three,tsT,dv,dw,de,Qv] at cost
    exact SKd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cost slots (le_refl _) j.lc limit (OB bound67)
   ·constructor
    ·have row (x:L) (_:x∈set):
       0≤ufQ c flag flat pure (val x) (-ord x (ext u)) (Qw x) (ord x (ext a)) (ord x (ext B.next))
        (ord x (ext A.Ow.next)) (odd x) (oM D x) (b x) (ord x (ext den))
        (ord x (ext A.P)) (ord x (ext R)) (udQ D x) (ord x (ext T)) (ord x v) (ord x w) (ord x extra) (ord x charge):=by
      obtain ⟨e,m,KZ,me,BAy,_,Bmq⟩:=D16 A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width Kw ADn x j
      rw[pn]
      refine MvZ (active:=active) Bmq (AAo A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width Kw ADn x j) ?_ BAy ?_ ⟨(at67 x).1,fun e=>((at67 x).2 (Or.inl e)).1⟩ (show 0≤AT2 D x by unfold AT2;split<;>decide) ?_
      ·dsimp only[val]
       rw[sub_add_cancel]
       exact info x
      ·intro no
       have P7:A.P≠0:=fun eq=>Bool.false_ne_true (no.symm.trans (j.oY.mpr eq))
       exact F9U A B x P7
      ·intro he hi hv ha
       exact Nr Kw (me.trans he) hi hv ha
     have cost:=Finset.sum_nonneg row;have form:=SKi c flag flat pure set val (fun x=> -ord x (ext u)) Qw (fun x=>ord x (ext a))
        (fun x=>ord x (ext B.next)) (fun x=>ord x (ext A.Ow.next)) odd (oM D) b
        (fun x=>ord x (ext den)) (fun x=>ord x (ext A.P)) (fun x=>ord x (ext R)) (udQ D)
        (fun x=>ord x (ext T)) (fun x=>ord x v) (fun x=>ord x w) (fun x=>ord x extra) (fun x=>ord x charge)
     rw[form,vs,Finset.sum_neg_distrib,us,zs,BbB,fs,ls,Ar7,bs,ds,ps,rs,three,tsT,dv,dw,de,Qv] at cost
     exact SKh _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cost slots (le_refl _) j.lc limit (OB bound67)
    ·constructor
     ·have row (x:L) (_:x∈set):
        0≤ufi c flag flat pure ABP even (val x) (-ord x (ext u)) (Qw x) (ord x (ext a)) (ord x (ext B.next))
         (ord x (ext A.Ow.next)) (odd x) (oM D x) (b x) (ord x (ext den))
         (ord x (ext A.P)) (ord x (ext R)) (udQ D x) (ord x (ext T)) (ord x v) (ord x w) (ord x extra) (ord x charge) (AT2 D x) (ord x cost2):=by
       obtain ⟨e,m,KZ,me,BAy,_,Bmq⟩:=D16 A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width Kw ADn x j
       rw[pn]
       refine Mva (active:=active) Bmq (AAo A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width Kw ADn x j) ?_ BAy ?_ (at67 x) (show 0≤AT2 D x by unfold AT2;split<;>decide) ?_ (at2 x).1
       ·dsimp only[val]
        rw[sub_add_cancel]
        exact info x
       ·intro no
        have P7:A.P≠0:=fun eq=>Bool.false_ne_true (no.symm.trans (j.oY.mpr eq))
        exact F9U A B x P7
       ·intro he hi hv ha
        exact Nr Kw (me.trans he) hi hv ha
      have cost:=Finset.sum_nonneg row;have form:=SKk c flag flat pure ABP even set val (fun x=> -ord x (ext u)) Qw (fun x=>ord x (ext a))
         (fun x=>ord x (ext B.next)) (fun x=>ord x (ext A.Ow.next)) odd (oM D) b
         (fun x=>ord x (ext den)) (fun x=>ord x (ext A.P)) (fun x=>ord x (ext R)) (udQ D)
         (fun x=>ord x (ext T)) (fun x=>ord x v) (fun x=>ord x w) (fun x=>ord x extra) (fun x=>ord x charge) (AT2 D) (fun x=>ord x cost2)
      rw[form,vs,Finset.sum_neg_distrib,us,zs,BbB,fs,ls,Ar7,bs,ds,ps,rs,three,tsT,dv,dw,de,Qv,SW] at cost
      exact SKj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cost slots (le_refl _) j.lc limit (OB bound67) (Pn D set) (OB lim2)
     ·constructor
      ·have row (x:L) (_:x∈set):
         0≤ufL c flag flat pure ABP even (val x) (-ord x (ext u)) (Qw x) (ord x (ext a)) (ord x (ext B.next))
          (ord x (ext A.Ow.next)) (odd x) (oM D x) (b x) (ord x (ext den))
          (ord x (ext A.P)) (ord x (ext R)) (udQ D x) (ord x (ext T)) (ord x v) (ord x w) (ord x extra) (ord x charge) (AT2 D x) (ord x cost2):=by
        obtain ⟨e,m,KZ,me,BAy,_,Bmq⟩:=D16 A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width Kw ADn x j
        rw[pn]
        refine Mvb (active:=active) Bmq (AAo A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width Kw ADn x j) ?_ BAy ?_ (at67 x) (show 0≤AT2 D x by unfold AT2;split<;>decide) ?_ (at2 x).1
        ·dsimp only[val]
         rw[sub_add_cancel]
         exact info x
        ·intro no
         have P7:A.P≠0:=fun eq=>Bool.false_ne_true (no.symm.trans (j.oY.mpr eq))
         exact F9U A B x P7
        ·intro he hi hv ha
         exact Nr Kw (me.trans he) hi hv ha
       have cost:=Finset.sum_nonneg row;have form:=SKm c flag flat pure ABP even set val (fun x=> -ord x (ext u)) Qw (fun x=>ord x (ext a))
          (fun x=>ord x (ext B.next)) (fun x=>ord x (ext A.Ow.next)) odd (oM D) b
          (fun x=>ord x (ext den)) (fun x=>ord x (ext A.P)) (fun x=>ord x (ext R)) (udQ D)
          (fun x=>ord x (ext T)) (fun x=>ord x v) (fun x=>ord x w) (fun x=>ord x extra) (fun x=>ord x charge) (AT2 D) (fun x=>ord x cost2)
       rw[form,vs,Finset.sum_neg_distrib,us,zs,BbB,fs,ls,Ar7,bs,ds,ps,rs,three,tsT,dv,dw,de,Qv,SW] at cost
       exact SKl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cost slots (le_refl _) j.lc limit (OB bound67) (Pn D set) (OB lim2)
      ·refine ⟨deeper,top,PI,?_,?_⟩
       ·intro alt
        have row (x:L) (_:x∈set):
          0≤ufY c flag active flat pure ABP even alt deeper top PI (val x) (-ord x (ext u)) (Qw x) (ord x (ext a)) (ord x (ext B.next))
           (ord x (ext A.Ow.next)) (odd x) (oM D x) (b x) (ord x (ext den))
           (ord x (ext A.P)) (ord x (ext R)) (udQ D x) (ord x (ext T)) (ord x v) (ord x w) (ord x extra) (ord x charge) (AT2 D x) (ord x cost2):=by
         obtain ⟨e,m,KZ,me,BAy,BhY,Bmq⟩:=D16 A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width Kw ADn x j
         rw[pn]
         refine Mvc (active:=active) Bmq (AAo A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width Kw ADn x j) ?_ BAy ?_ (at67 x) BhY (show 0≤AT2 D x by unfold AT2;split<;>decide) ?_ (at2 x).1 (fun he=>GWr he x) (at2 x).2
         ·dsimp only[val]
          rw[sub_add_cancel]
          exact info x
         ·intro no
          have P7:A.P≠0:=fun eq=>Bool.false_ne_true (no.symm.trans (j.oY.mpr eq))
          exact F9U A B x P7
         ·intro he hi hv ha
          exact Nr Kw (me.trans he) hi hv ha
        have cost:=Finset.sum_nonneg row;have form:=SKo c flag active flat pure ABP even alt deeper top PI set val (fun x=> -ord x (ext u)) Qw (fun x=>ord x (ext a))
           (fun x=>ord x (ext B.next)) (fun x=>ord x (ext A.Ow.next)) odd (oM D) b
           (fun x=>ord x (ext den)) (fun x=>ord x (ext A.P)) (fun x=>ord x (ext R)) (udQ D)
           (fun x=>ord x (ext T)) (fun x=>ord x v) (fun x=>ord x w) (fun x=>ord x extra) (fun x=>ord x charge) (AT2 D) (fun x=>ord x cost2)
        rw[form,vs,Finset.sum_neg_distrib,us,zs,BbB,fs,ls,Ar7,bs,ds,ps,rs,three,tsT,dv,dw,de,Qv,SW] at cost
        exact SKn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cost slots (le_refl _) j.lc limit (OB bound67) (Pn D set) (OB lim2)

       ·intro n gate
        have row (x:L) (_:x∈set):
          0≤ufq n (val x) (-ord x (ext u)) (Qw x) (ord x (ext a)) (ord x (ext B.next))
           (ord x (ext A.Ow.next)) (odd x) (oM D x) (b x) (ord x (ext den))
           (ord x (ext A.P)) (ord x (ext R)) (udQ D x) (ord x (ext T)) (ord x v) (ord x w) (ord x extra) (ord x charge) (AT2 D x) (ord x cost2):=by
         obtain ⟨e,m,KZ,me,BAy,BhY,pol74,FWN,joint74,Bmq⟩:=LYa A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm
          (A.uln B bn width).1 (A.FWo bn width).1 Kw ADn x j
         have non (t:c.zero=false):A.P≠0:=fun eq=>Bool.false_ne_true (t.symm.trans (j.oY.mpr eq))
         rw[pn]
         refine OyI gate Bmq (AAo A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width Kw ADn x j) ?_ BAy BhY
           (fun no=>F9U A B x (non no)) (at2 x).1.1 ⟨FWN.1,FWN.2.1,fun no=>FWN.2.2 (non no)⟩
           (show 0≤AT2 D x by unfold AT2;split<;>decide) ?_ (WC (D:=D) me) rfl (fun no=>joint74 (non no))
           pol74 (at67 x).1 (at67 x).2 (fun he=>GWr he x) (at2 x).1.2 (at2 x).2 ?_
         ·dsimp only[val]
          rw[sub_add_cancel]
          exact info x
         ·intro he hi hv ha
          exact Nr Kw (me.trans he) hi hv ha
         ·intro tg Gbw
          have Ul:ext (A.Akq B)=ext (KT B.den)*ext R+ext (KT (A.WT B))*ext T:=by
           simp only[Ym.Akq,map_add,map_mul]
          have Up:=(_root_.map_ne_zero ext).mpr Φn
          rw[Ul] at Up
          dsimp only[Φ]
          rw[Ul]
          exact SGl (KX:=charge) ((_root_.map_ne_zero ext).mpr Rn) ((_root_.map_ne_zero ext).mpr Tn)
            Up charge2 (fun y=>by have h:=(at67 y).2 tg;rw[Gbw] at h;exact h) x
        have cost:=Finset.sum_nonneg row;have form:=SKq n set val (fun x=> -ord x (ext u)) Qw (fun x=>ord x (ext a))
           (fun x=>ord x (ext B.next)) (fun x=>ord x (ext A.Ow.next)) odd (oM D) b
           (fun x=>ord x (ext den)) (fun x=>ord x (ext A.P)) (fun x=>ord x (ext R)) (udQ D)
           (fun x=>ord x (ext T)) (fun x=>ord x v) (fun x=>ord x w) (fun x=>ord x extra) (fun x=>ord x charge) (AT2 D) (fun x=>ord x cost2)
        rw[form,vs,Finset.sum_neg_distrib,us,zs,BbB,fs,ls,Ar7,bs,ds,ps,rs,three,tsT,dv,dw,de,Qv,SW] at cost
        exact SKp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cost slots (le_refl _) j.lc limit (OB bound67) (Wd D set (Finset.subset_union_right.trans co)) lim2

end

end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end UnitCompanionGather63
end ProofsCompanionGather63
