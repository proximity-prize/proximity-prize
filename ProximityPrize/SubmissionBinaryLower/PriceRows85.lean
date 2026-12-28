import ProximityPrize.SubmissionBinaryLower.QTree74
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
structure wb9 where
 JB:ℚ
 back:ℚ
 boost:ℚ
 cash:ℚ
 cr:ℚ
 db:ℚ
 dt:ℚ
 du:ℚ
 g:ℚ
 ix:ℚ
 j:ℚ
 joint:ℚ
 l:ℚ
 mix:ℚ
 sl:ℚ
 sr:ℚ
 trial:ℚ
 x1:ℚ
 x10:ℚ
 x11:ℚ
 x12:ℚ
 x13:ℚ
 x14:ℚ
 x15:ℚ
 x16:ℚ
 x17:ℚ
 x18:ℚ
 x19:ℚ
 x20:ℚ
 x23:ℚ
 x27:ℚ
 x4:ℚ
 x5:ℚ
 x6:ℚ
 x8:ℚ
 x9:ℚ
 xr:ℚ
def coords (z:wb9) : List ℚ := [z.JB,z.back,z.boost,z.cash,z.cr,z.db,z.dt,z.du,z.g,z.ix,z.j,z.joint,z.l,z.mix,z.sl,z.sr,z.trial,z.x1,z.x10,z.x11,z.x12,z.x13,z.x14,z.x15,z.x16,z.x17,z.x18,z.x19,z.x20,z.x23,z.x27,z.x4,z.x5,z.x6,z.x8,z.x9,z.xr]
section
local infixr:65 " & " => a
local infixl:70 " ~ " => m
private abbrev rV0:=v 0
private abbrev rV1:=v 1
private abbrev rV2:=v 2
private abbrev rV3:=v 3
private abbrev rV4:=v 4
private abbrev rV5:=v 5
private abbrev rV6:=v 6
private abbrev rV7:=v 7
private abbrev rV8:=v 8
private abbrev rV9:=v 9
private abbrev rV10:=v 10
private abbrev rV11:=v 11
private abbrev rV12:=v 12
private abbrev rV13:=v 13
private abbrev rV14:=v 14
private abbrev rV15:=v 15
private abbrev rV16:=v 16
private abbrev rV17:=v 17
private abbrev rV18:=v 18
private abbrev rV19:=v 19
private abbrev rV20:=v 20
private abbrev rV21:=v 21
private abbrev rV22:=v 22
private abbrev rV23:=v 23
private abbrev rV24:=v 24
private abbrev rV25:=v 25
private abbrev rV26:=v 26
private abbrev rV27:=v 27
private abbrev rV28:=v 28
private abbrev rV29:=v 29
private abbrev rV30:=v 30
private abbrev rV31:=v 31
private abbrev rV32:=v 32
private abbrev rV33:=v 33
private abbrev rV34:=v 34
private abbrev rV35:=v 35
private abbrev rV36:=v 36
def R0:=q (k (-0x4b4284cedd880)&84921040~rV1&7665929200~rV5&1850840640~rV6&(-4263474240)~rV7&(-20840000000)~rV8&6793683200~rV9&18059411353~rV10&12200000000~rV12&4178553200~rV17&2717975113~rV31&4976208520~rV32&(-5074039447)~rV33)
def F0 (z:wb9):=holds (coords z) R0
def R1:=q (k (-0x497f3b1035b80)&87101680~rV1&7862777960~rV5&2103794880~rV6&(-4167526080)~rV7&(-20840000000)~rV8&6968134400~rV9&19906763251~rV10&12200000000~rV12&4080424400~rV17&2577184851~rV31&2789394400~rV32&(-4978354149)~rV33)
def F1 (z:wb9):=holds (coords z) R1
def R2:=q (k (-0x44b46277e7980)&93175120~rV1&8411034840~rV5&2808313920~rV6&(-3900294720)~rV7&(-20840000000)~rV8&7454009600~rV9&17745870769~rV10&12200000000~rV12&3807119600~rV17&2173094689~rV31&3814346440~rV32&(-4687838271)~rV33)
def F2 (z:wb9):=holds (coords z) R2
def R3:=q (k (-0x3f8cfe355e280)&99921360~rV1&9020027000~rV5&3590877760~rV6&(-3603460160)~rV7&(-20840000000)~rV8&7993708800~rV9&17109353017~rV10&12200000000~rV12&3503538800~rV17&1729438377~rV31&2868127840~rV32&(-4375527543)~rV33)
def F3 (z:wb9):=holds (coords z) R3
def R4:=q (k (-697490683324928)&40019120~rV1&3612576080~rV5&642217920~rV6&(-2239158720)~rV7&(-10420000000)~rV8&3201529600~rV9&8962773259~rV10&3800000000~rV12&2199139600~rV17&2739462679~rV31&2836964300~rV32&(-2657615581)~rV33)
def F4 (z:wb9):=holds (coords z) R4
def R5:=q (k (-697490035324928)&40019120~rV1&3612576080~rV5&642217920~rV6&(-2239158720)~rV7&(-10420000000)~rV8&3201529600~rV9&8962720559~rV10&6100000000~rV12&2199139600~rV17&1523324659~rV31&2836964300~rV32&(-2657615581)~rV33)
def F5 (z:wb9):=holds (coords z) R5
def R6:=q (k (-0xce71fcabbd80)&19728080~rV1&19728080~rV2&1780878472~rV5&688457280~rV6&(-731964480)~rV7&(-4168000000)~rV8&1578246400~rV9&3450656241~rV10&2440000000~rV12&712236400~rV17&362684105~rV31&609456576~rV32&(-886871559)~rV33)
def F6 (z:wb9):=holds (coords z) R6
def R7:=q (k (-0x8351024ba400)&12141520~rV1&12141520~rV2&1192289985~rV5&408416320~rV6&(-465773120)~rV7&(-3400000000)~rV8&971321600~rV9&2175881914~rV10&2246000000~rV12&453631600~rV17&(-171189851)~rV31&407487055~rV32&(-563153901)~rV33)
def F7 (z:wb9):=holds (coords z) R7
def R8:=t (k (-290135000000)&1000000~rV17&(-85519)~rV30&2350477~rV31&1175133~rV32&(-1103560)~rV33)
def F8 (z:wb9):=holds (coords z) R8
def R9:=t (k (-288774609891)&1000000~rV17&(-89769)~rV30&2308008~rV31&1153875~rV32&(-1087569)~rV33)
def F9 (z:wb9):=holds (coords z) R9
def R10:=t (k (-286580000000)&1000000~rV17&(-96674)~rV30&2294668~rV31&1147192~rV32&(-1103801)~rV33)
def F10 (z:wb9):=holds (coords z) R10
def R11:=t (k (-285851331335)&1000000~rV17&(-99008)~rV30&2277384~rV31&1138549~rV32&(-1095446)~rV33)
def F11 (z:wb9):=holds (coords z) R11
def R12:=t (k (-282908000000)&1000000~rV17&(-109671)~rV30&2244772~rV31&1122289~rV32&(-1101832)~rV33)
def F12 (z:wb9):=holds (coords z) R12
def R13:=t (k (-279936805965)&1000000~rV17&(-123822)~rV30&2143824~rV31&1071734~rV32&(-1075335)~rV33)
def F13 (z:wb9):=holds (coords z) R13
def R14:=t (k (-34402312800)&2009~rV1&110000~rV17&142500~rV31&139500~rV32&(-135475)~rV33)
def F14 (z:wb9):=holds (coords z) R14
def R15:=t (k (-1377040512)&80~rV1&4400~rV17&5732~rV31&5612~rV32&(-5387)~rV33)
def F15 (z:wb9):=holds (coords z) R15
def R16:=t (k (-1375908512)&80~rV1&4400~rV17&5700~rV31&5580~rV32&(-5419)~rV33)
def F16 (z:wb9):=holds (coords z) R16
def R17:=q (k (-1373840512)&80~rV1&80~rV2&(-32000)~rV5&(-38720)~rV6&(-4480)~rV7&48000~rV8&(-33600)~rV9&(-22079)~rV10&(-32400)~rV12&4400~rV17&15453~rV31&5652~rV32&(-5347)~rV33)
def F17 (z:wb9):=holds (coords z) R17
def R18:=q (k (-158567500)&500~rV17&1266~rV31&633~rV32&(-593)~rV33)
def F18 (z:wb9):=holds (coords z) R18
def R19:=q (k (-158372500)&500~rV17&1278~rV31&639~rV32&(-605)~rV33)
def F19 (z:wb9):=holds (coords z) R19
def R20:=q (k (-12673880)&40~rV17&102~rV31&51~rV32&(-48)~rV33)
def F20 (z:wb9):=holds (coords z) R20
def R21:=q (k (-2190000)&6~rV17&4~rV22&3~rV23&(-6)~rV27&(-2)~rV30&10~rV31&10~rV32&(-4)~rV33&2~rV34)
def F21 (z:wb9):=holds (coords z) R21
def R22:=q (k (-2097152)&320~rV11&(-133)~rV23&266~rV27)
def F22 (z:wb9):=holds (coords z) R22
def R23:=q (k (-2097152)&320~rV11&(-69)~rV23&138~rV27)
def F23 (z:wb9):=holds (coords z) R23
def R24:=q (k (-2097152)&448~rV11&(-199)~rV23&398~rV27)
def F24 (z:wb9):=holds (coords z) R24
def R25:=q (k (-2097152)&576~rV11&(-265)~rV23&530~rV27)
def F25 (z:wb9):=holds (coords z) R25
def R26:=q (k (-2097152)&7552~rV11&(-3771)~rV23&7542~rV27)
def F26 (z:wb9):=holds (coords z) R26
def R27:=q (k (-1048577)&4~rV17&(-1)~rV30&5~rV31&5~rV32)
def F27 (z:wb9):=holds (coords z) R27
def R28:=q (k (-1048576)&256~rV11&(-1)~rV26&rV27)
def F28 (z:wb9):=holds (coords z) R28
def R29:=q (k (-1048576)&512~rV11&(-1)~rV26&rV27)
def F29 (z:wb9):=holds (coords z) R29
def R30:=q (k (-1048576)&1024~rV11&(-1)~rV26&rV27)
def F30 (z:wb9):=holds (coords z) R30
def R31:=q (k (-1048576)&4096~rV11&(-1)~rV26&rV27)
def F31 (z:wb9):=holds (coords z) R31
def R32:=q (k (-449688)&(-26)~rV3&500~rV11&(-97)~rV23&17~rV26&177~rV27)
def F32 (z:wb9):=holds (coords z) R32
def R33:=q (k (-449688)&500~rV11&(-123)~rV23&69~rV26&177~rV27)
def F33 (z:wb9):=holds (coords z) R33
def R34:=t (k (-195350)&rV30)
def F34 (z:wb9):=holds (coords z) R34
def R35:=q (k (-150000)&2~rV22&3~rV23&(-6)~rV27&2~rV31&2~rV32)
def F35 (z:wb9):=holds (coords z) R35
def R36:=q (k (-61439)&15~rV11&(-1)~rV23&2~rV27)
def F36 (z:wb9):=holds (coords z) R36
def R37:=q (k (-53247)&13~rV11&(-1)~rV23&2~rV27)
def F37 (z:wb9):=holds (coords z) R37
def R38:=q (k (-30783)&1024~rV11&(-139)~rV23&278~rV27)
def F38 (z:wb9):=holds (coords z) R38
def R39:=q (k (-28735)&512~rV11&(-176)~rV23&352~rV27)
def F39 (z:wb9):=holds (coords z) R39
def R40:=q (k (-28735)&512~rV11&(-148)~rV23&296~rV27)
def F40 (z:wb9):=holds (coords z) R40
def R41:=q (k (-25794)&7~rV11&(-1)~rV23&2~rV27)
def F41 (z:wb9):=holds (coords z) R41
def R42:=q (k (-24576)&128~rV11&(-65)~rV23&130~rV27)
def F42 (z:wb9):=holds (coords z) R42
def R43:=q (k (-24100)&rV31&rV32&rV33)
def F43 (z:wb9):=holds (coords z) R43
def R44:=q (k (-20928)&rV23&(-2)~rV27)
def F44 (z:wb9):=holds (coords z) R44
def R45:=q (k (-20480)&11~rV11&(-3)~rV23&6~rV27)
def F45 (z:wb9):=holds (coords z) R45
def R46:=q (k (-21750)&rV33)
def F46 (z:wb9):=holds (coords z) R46
def R47:=q (k (-17248)&rV23&(-2)~rV27)
def F47 (z:wb9):=holds (coords z) R47
def R48:=q (k (-15744)&rV23&(-2)~rV27)
def F48 (z:wb9):=holds (coords z) R48
def R49:=q (k (-15104)&rV23&(-2)~rV27)
def F49 (z:wb9):=holds (coords z) R49
def R50:=q (k (-14016)&rV23&(-2)~rV27)
def F50 (z:wb9):=holds (coords z) R50
def R51:=q (k (-12736)&rV23&(-2)~rV27)
def F51 (z:wb9):=holds (coords z) R51
def R52:=q (k (-12416)&rV23&(-2)~rV27)
def F52 (z:wb9):=holds (coords z) R52
def R53:=q (k (-9344)&rV23&(-2)~rV27)
def F53 (z:wb9):=holds (coords z) R53
def R54:=q (k (-8960)&rV23&(-2)~rV27)
def F54 (z:wb9):=holds (coords z) R54
def R55:=q (k (-8656)&4~rV11&(-1)~rV23&2~rV27)
def F55 (z:wb9):=holds (coords z) R55
def R56:=q (k (-8448)&rV23&(-2)~rV27)
def F56 (z:wb9):=holds (coords z) R56
def R57:=q (k (-7808)&rV26&(-1)~rV27)
def F57 (z:wb9):=holds (coords z) R57
def R58:=q (k (-7488)&rV26&(-1)~rV27)
def F58 (z:wb9):=holds (coords z) R58
def R59:=q (k (-7040)&rV23&(-2)~rV27)
def F59 (z:wb9):=holds (coords z) R59
def R60:=q (k (-7000)&rV23&(-2)~rV27)
def F60 (z:wb9):=holds (coords z) R60
def R61:=q (k (-6144)&rV23&(-2)~rV27)
def F61 (z:wb9):=holds (coords z) R61
def R62:=q (k (-5504)&rV23&(-2)~rV27)
def F62 (z:wb9):=holds (coords z) R62
def R63:=q (k (-4629)&128~rV11&(-66)~rV23&132~rV27)
def F63 (z:wb9):=holds (coords z) R63
def R64:=q (k (-4608)&rV23&(-2)~rV27)
def F64 (z:wb9):=holds (coords z) R64
def R65:=q (k (-4550)&3~rV11&(-1)~rV23&2~rV27)
def F65 (z:wb9):=holds (coords z) R65
def R66:=q (k (-4400)&8~rV11&rV26&(-1)~rV27)
def F66 (z:wb9):=holds (coords z) R66
def R67:=q (k (-4352)&32~rV11&(-17)~rV23&34~rV27)
def F67 (z:wb9):=holds (coords z) R67
def R68:=q (k (-4096)&4~rV11&rV26&(-1)~rV27)
def F68 (z:wb9):=holds (coords z) R68
def R69:=q (k (-4096)&rV23&(-2)~rV27)
def F69 (z:wb9):=holds (coords z) R69
def R70:=q (k (-3840)&rV23&(-2)~rV27)
def F70 (z:wb9):=holds (coords z) R70
def R71:=q (k (-3584)&rV23&(-2)~rV27)
def F71 (z:wb9):=holds (coords z) R71
def R72:=q (k (-3072)&rV23&(-2)~rV27)
def F72 (z:wb9):=holds (coords z) R72
def R73:=q (k (-2816)&rV26&(-1)~rV27)
def F73 (z:wb9):=holds (coords z) R73
def R74:=q (k (-2560)&rV23&(-2)~rV27)
def F74 (z:wb9):=holds (coords z) R74
def R75:=q (k (-2432)&rV23&(-2)~rV27)
def F75 (z:wb9):=holds (coords z) R75
def R76:=q (k (-2304)&rV23&(-2)~rV27)
def F76 (z:wb9):=holds (coords z) R76
def R77:=q (k (-2048)&rV23&(-2)~rV27)
def F77 (z:wb9):=holds (coords z) R77
def R78:=t (k (-2048)&rV23&(-2)~rV27)
def F78 (z:wb9):=holds (coords z) R78
def R79:=q (k (-1800)&rV11)
def F79 (z:wb9):=holds (coords z) R79
def R80:=q (k (-1792)&rV23&(-2)~rV27)
def F80 (z:wb9):=holds (coords z) R80
def R81:=q (k (-1536)&rV23&(-2)~rV27)
def F81 (z:wb9):=holds (coords z) R81
def R82:=q (k (-1408)&rV23&(-2)~rV27)
def F82 (z:wb9):=holds (coords z) R82
def R83:=q (k (-1280)&rV23&(-2)~rV27)
def F83 (z:wb9):=holds (coords z) R83
def R84:=q (k (-1048)&rV11)
def F84 (z:wb9):=holds (coords z) R84
def R85:=q (k (-1024)&rV23&(-2)~rV27)
def F85 (z:wb9):=holds (coords z) R85
def R86:=q (k (-1024)&rV26&(-1)~rV27)
def F86 (z:wb9):=holds (coords z) R86
def R87:=q (k (-834)&rV11)
def F87 (z:wb9):=holds (coords z) R87
def R88:=q (k (-768)&rV23&(-2)~rV27)
def F88 (z:wb9):=holds (coords z) R88
def R89:=q (k (-768)&rV26&(-1)~rV27)
def F89 (z:wb9):=holds (coords z) R89
def R90:=q (k (-698)&rV11)
def F90 (z:wb9):=holds (coords z) R90
def R91:=q (k (-596)&rV11)
def F91 (z:wb9):=holds (coords z) R91
def R92:=q (k (-560)&rV11)
def F92 (z:wb9):=holds (coords z) R92
def R93:=q (k (-550)&rV11)
def F93 (z:wb9):=holds (coords z) R93
def R94:=q (k (-532)&rV11)
def F94 (z:wb9):=holds (coords z) R94
def R95:=q (k (-512)&rV23&(-2)~rV27)
def F95 (z:wb9):=holds (coords z) R95
def R96:=t (k (-512)&rV23&(-2)~rV27)
def F96 (z:wb9):=holds (coords z) R96
def R97:=q (k (-512)&rV26&(-1)~rV27)
def F97 (z:wb9):=holds (coords z) R97
def R98:=q (k (-400)&5~rV11&(-2)~rV23&4~rV27)
def F98 (z:wb9):=holds (coords z) R98
def R99:=q (k (-350)&rV11)
def F99 (z:wb9):=holds (coords z) R99
def zaP:=q (k (-316)&rV11)
def zJi (z:wb9):=holds (coords z) zaP
def wf4:=q (k (-278)&rV11)
def wnB (z:wb9):=holds (coords z) wf4
def woJ:=q (k (-266)&rV11)
def qGD (z:wb9):=holds (coords z) woJ
def zE3:=q (k (-256)&rV23&(-2)~rV27)
def xS7 (z:wb9):=holds (coords z) zE3
def wsL:=q (k (-256)&rV26&(-1)~rV27)
def zq3 (z:wb9):=holds (coords z) wsL
def zad:=q (k (-249)&rV11)
def zHR (z:wb9):=holds (coords z) zad
def wue:=q (k (-240)&4~rV11&(-2)~rV23&rV26&3~rV27)
def zSp (z:wb9):=holds (coords z) wue
def zai:=q (k (-210)&rV11)
def zLy (z:wb9):=holds (coords z) zai
def wqa:=q (k (-205)&rV11)
def qo4 (z:wb9):=holds (coords z) wqa
def woG:=q (k (-172)&rV11)
def qGh (z:wb9):=holds (coords z) woG
def zaq:=q (k (-161)&rV11)
def zKu (z:wb9):=holds (coords z) zaq
def wp3:=q (k (-128)&rV11)
def qpk (z:wb9):=holds (coords z) wp3
def weE:=q (k (-64)&rV11)
def wt9 (z:wb9):=holds (coords z) weE
def wev:=q (k (-1)&rV11)
def woD (z:wb9):=holds (coords z) wev
def zjP:=q (k 1&2~rV21&(-1)~rV34&(-1)~rV35)
def zzA (z:wb9):=holds (coords z) zjP
def wcI:=q (k 1&rV23&2~rV25&(-1)~rV34&(-1)~rV35)
def wsn (z:wb9):=holds (coords z) wcI
def xVv:=q (k 2&2~rV9&rV14&(-1)~rV17&rV35)
def F116 (z:wb9):=holds (coords z) xVv
def wfj:=q (k 2&2~rV9&(-1)~rV17&rV35)
def wqj (z:wb9):=holds (coords z) wfj
def wcL:=q (k 2&(-1)~rV17&rV35)
def wmh (z:wb9):=holds (coords z) wcL
def wvF:=q (k 2&rV19&(-2)~rV20&(-2)~rV21)
def F119 (z:wb9):=holds (coords z) wvF
def zDP:=q (k 3&5~rV9&(-2)~rV17&rV20&2~rV21)
def zKt (z:wb9):=holds (coords z) zDP
def zTp:=q (k 3&7~rV9&(-2)~rV17&2~rV21)
def qu7 (z:wb9):=holds (coords z) zTp
def wgr:=q (k 3&(-2)~rV17&rV20&2~rV21)
def wnh (z:wb9):=holds (coords z) wgr
def wwM:=q (k 4&(-1)~rV17&rV19&(-1)~rV21)
def F123 (z:wb9):=holds (coords z) wwM
def zDX:=q (k 4&(-1)~rV17&2~rV22&(-2)~rV24&2~rV25)
def F124 (z:wb9):=holds (coords z) zDX
def wfm:=q (k 5&3~rV9&(-2)~rV17&rV18&rV20)
def zjo (z:wb9):=holds (coords z) wfm
def wfe:=q (k 5&5~rV9&(-2)~rV17&rV18)
def wsD (z:wb9):=holds (coords z) wfe
def wcD:=q (k 5&(-2)~rV17&rV18&rV20)
def ww4 (z:wb9):=holds (coords z) wcD
def zCJ:=q (k 7&(-2)~rV17&rV20&2~rV21&4~rV22&(-4)~rV24&4~rV25&(-2)~rV35)
def F128 (z:wb9):=holds (coords z) zCJ
def wzb:=q (k 9&(-3)~rV17&2~rV19&(-1)~rV20&(-2)~rV21&rV25&rV26)
def zEU (z:wb9):=holds (coords z) wzb
def wcH:=q (k 24&(-9)~rV17&4~rV18&4~rV22&rV23&(-2)~rV26&rV34)
def whK (z:wb9):=holds (coords z) wcH
def whU:=q (k 32&2~rV4&(-1)~rV23&2~rV27)
def qVh (z:wb9):=holds (coords z) whU
def wn6:=q (k 32&(-1)~rV23&2~rV26)
def xXN (z:wb9):=holds (coords z) wn6
def weS:=q (k 52&28~rV9&(-17)~rV17&8~rV19&(-4)~rV20&(-16)~rV24&16~rV25&(-7)~rV34)
def wus (z:wb9):=holds (coords z) weS
def wdm:=q (k 52&(-17)~rV17&8~rV19&(-4)~rV20&(-16)~rV24&16~rV25&(-7)~rV34)
def wmq (z:wb9):=holds (coords z) wdm
def VBf:=q (k 64&rV0&(-1)~rV23&(-2)~rV26&4~rV27)
def FQO (z:wb9):=holds (coords z) VBf
def wgV:=q (k 64&2~rV4&(-1)~rV23&2~rV27)
def zC1 (z:wb9):=holds (coords z) wgV
def wiK:=q (k 64&(-1)~rV23&2~rV26)
def ztg (z:wb9):=holds (coords z) wiK
def wv2:=q (k 70&25~rV9&(-22)~rV17&16~rV19&(-15)~rV20&(-13)~rV21&(-6)~rV24&9~rV25&3~rV26&(-3)~rV34)
def qmw (z:wb9):=holds (coords z) wv2
def wlp:=q (k 70&(-22)~rV17&16~rV19&(-15)~rV20&(-13)~rV21&(-6)~rV24&9~rV25&3~rV26&(-3)~rV34)
def ziz (z:wb9):=holds (coords z) wlp
def wfJ:=q (k 108&(-39)~rV17&8~rV18&14~rV19&(-14)~rV21&4~rV22&7~rV25&7~rV26&2~rV34)
def zrH (z:wb9):=holds (coords z) wfJ
def R141:=q (k 128&rV0&(-2)~rV23&(-4)~rV26&8~rV27)
def F141 (z:wb9):=holds (coords z) R141
def Fzg:=q (k 128&(-1)~rV3)
def F142 (z:wb9):=holds (coords z) Fzg
def wgf:=q (k 128&2~rV4&(-1)~rV23&2~rV27)
def qTI (z:wb9):=holds (coords z) wgf
def wih:=q (k 128&(-1)~rV23&2~rV26)
def zJ6 (z:wb9):=holds (coords z) wih
def woH:=q (k 160&2~rV11&(-1)~rV23&2~rV27)
def zuR (z:wb9):=holds (coords z) woH
def qd5:=q (k 160&2~rV13&(-4)~rV18&8~rV22&3~rV23&8~rV25&(-12)~rV26&14~rV27)
def F146 (z:wb9):=holds (coords z) qd5
def zmS:=q (k 160&2~rV13&(-5)~rV23&(-8)~rV26&18~rV27)
def F147 (z:wb9):=holds (coords z) zmS
def qfg:=q (k 160&2~rV13&(-5)~rV23&(-4)~rV26&14~rV27)
def F148 (z:wb9):=holds (coords z) qfg
def wi0:=q (k 192&(-3)~rV23&6~rV27&4~rV36)
def znl (z:wb9):=holds (coords z) wi0
def Vri:=q (k 256&(-1)~rV3)
def Vr2 (z:wb9):=holds (coords z) Vri
def wf2:=q (k 256&2~rV4&(-1)~rV23&2~rV27)
def zFB (z:wb9):=holds (coords z) wf2
def whR:=q (k 256&(-1)~rV23&2~rV26)
def zGP (z:wb9):=holds (coords z) whR
def wmu:=q (k 256&(-1)~rV23&2~rV27)
def zl1 (z:wb9):=holds (coords z) wmu
def zq8:=q (k 256&(-1)~rV26&rV27)
def qTG (z:wb9):=holds (coords z) zq8
def xIK:=q (k 320&2~rV13&(-4)~rV18&8~rV22&3~rV23&8~rV25&(-12)~rV26&14~rV27)
def Vst (z:wb9):=holds (coords z) xIK
def zuy:=q (k 320&2~rV13&(-5)~rV23&(-8)~rV26&18~rV27)
def F156 (z:wb9):=holds (coords z) zuy
def xT0:=q (k 320&2~rV13&(-5)~rV23&(-4)~rV26&14~rV27)
def VSP (z:wb9):=holds (coords z) xT0
def zqt:=q (k 384&rV15&(-6)~rV23&(-12)~rV26&24~rV27)
def F158 (z:wb9):=holds (coords z) zqt
def wjU:=q (k 384&(-3)~rV23&6~rV27&4~rV36)
def zVf (z:wb9):=holds (coords z) wjU
def wgc:=q (k 512&2~rV4&(-1)~rV23&2~rV27)
def xz6 (z:wb9):=holds (coords z) wgc
def whQ:=q (k 512&(-1)~rV23&2~rV26)
def qfS (z:wb9):=holds (coords z) whQ
def wg7:=q (k 512&(-1)~rV23&2~rV27)
def wy9 (z:wb9):=holds (coords z) wg7
def wfB:=t (k 512&(-1)~rV23&2~rV27)
def zaH (z:wb9):=holds (coords z) wfB
def zr3:=q (k 512&(-1)~rV26&rV27)
def qUA (z:wb9):=holds (coords z) zr3
def qSH:=q (k 640&2~rV13&(-4)~rV18&8~rV22&3~rV23&8~rV25&(-12)~rV26&14~rV27)
def F165 (z:wb9):=holds (coords z) qSH
def zpL:=q (k 640&2~rV13&(-5)~rV23&(-8)~rV26&18~rV27)
def F166 (z:wb9):=holds (coords z) zpL
def qTS:=q (k 640&2~rV13&(-5)~rV23&(-4)~rV26&14~rV27)
def F167 (z:wb9):=holds (coords z) qTS
def wys:=q (k 672&4~rV15&(-24)~rV18&48~rV22&27~rV23&48~rV25&(-90)~rV26&84~rV27)
def F168 (z:wb9):=holds (coords z) wys
def wym:=q (k 672&4~rV15&(-21)~rV23&(-42)~rV26&84~rV27)
def F169 (z:wb9):=holds (coords z) wym
def zty:=q (k 768&rV15&(-6)~rV23&(-12)~rV26&24~rV27)
def F170 (z:wb9):=holds (coords z) zty
def wga:=q (k 768&(-1)~rV23&2~rV27)
def wr5 (z:wb9):=holds (coords z) wga
def zrz:=q (k 768&(-1)~rV26&rV27)
def qTV (z:wb9):=holds (coords z) zrz
def qhU:=q (k 1024&(-1)~rV3)
def VDP (z:wb9):=holds (coords z) qhU
def wgC:=q (k 1024&2~rV4&(-1)~rV23&2~rV27)
def jMh (z:wb9):=holds (coords z) wgC
def wgd:=q (k 1024&(-1)~rV23&2~rV26)
def qzM (z:wb9):=holds (coords z) wgd
def wfp:=q (k 1024&(-1)~rV23&2~rV27)
def wqC (z:wb9):=holds (coords z) wfp
def xsu:=q (k 1280&2~rV13&(-4)~rV18&8~rV22&3~rV23&8~rV25&(-12)~rV26&14~rV27)
def F177 (z:wb9):=holds (coords z) xsu
def zmJ:=q (k 1280&2~rV13&(-5)~rV23&(-8)~rV26&18~rV27)
def F178 (z:wb9):=holds (coords z) zmJ
def qWv:=q (k 1280&2~rV13&(-5)~rV23&(-4)~rV26&14~rV27)
def Xmb (z:wb9):=holds (coords z) qWv
def zaw:=q (k 1280&(-1)~rV23&2~rV27)
def zI7 (z:wb9):=holds (coords z) zaw
def wyo:=q (k 1344&4~rV15&(-24)~rV18&48~rV22&27~rV23&48~rV25&(-90)~rV26&84~rV27)
def xPO (z:wb9):=holds (coords z) wyo
def wy6:=q (k 1344&4~rV15&(-21)~rV23&(-42)~rV26&84~rV27)
def jzu (z:wb9):=holds (coords z) wy6
def wmd:=q (k 1370&2~rV11&(-1)~rV23&2~rV27)
def zdG (z:wb9):=holds (coords z) wmd
def wyg:=q (k 1460&2~rV11&(-1)~rV23&2~rV27)
def zEQ (z:wb9):=holds (coords z) wyg
def zuf:=q (k 1536&rV15&(-6)~rV23&(-12)~rV26&24~rV27)
def xxK (z:wb9):=holds (coords z) zuf
def wft:=q (k 1536&(-1)~rV23&2~rV27)
def wtz (z:wb9):=holds (coords z) wft
def zaK:=q (k 1792&(-1)~rV23&2~rV27)
def zJI (z:wb9):=holds (coords z) zaK
def qEs:=q (k 2000&2~rV11&(-1)~rV23&2~rV27)
def F188 (z:wb9):=holds (coords z) qEs
def wgI:=q (k 2048&2~rV4&(-1)~rV23&2~rV27)
def F189 (z:wb9):=holds (coords z) wgI
def wfX:=q (k 2048&(-1)~rV23&2~rV26)
def qou (z:wb9):=holds (coords z) wfX
def wd9:=q (k 2048&(-1)~rV23&2~rV27)
def wnd (z:wb9):=holds (coords z) wd9
def qDo:=t (k 2048&(-1)~rV23&2~rV27)
def F192 (z:wb9):=holds (coords z) qDo
def woY:=q (k 2304&(-1)~rV23&2~rV27)
def zun (z:wb9):=holds (coords z) woY
def jqZ:=q (k 2560&2~rV13&(-4)~rV18&8~rV22&3~rV23&8~rV25&(-12)~rV26&14~rV27)
def F194 (z:wb9):=holds (coords z) jqZ
def zqc:=q (k 2560&2~rV13&(-5)~rV23&(-8)~rV26&18~rV27)
def VXY (z:wb9):=holds (coords z) zqc
def jca:=q (k 2560&2~rV13&(-5)~rV23&(-4)~rV26&14~rV27)
def F196 (z:wb9):=holds (coords z) jca
def wmv:=q (k 2560&(-1)~rV23&2~rV27)
def zDG (z:wb9):=holds (coords z) wmv
def wyr:=q (k 2688&4~rV15&(-24)~rV18&48~rV22&27~rV23&48~rV25&(-90)~rV26&84~rV27)
def F198 (z:wb9):=holds (coords z) wyr
def wyQ:=q (k 2688&4~rV15&(-21)~rV23&(-42)~rV26&84~rV27)
def F199 (z:wb9):=holds (coords z) wyQ
def zsh:=q (k 3072&rV15&(-6)~rV23&(-12)~rV26&24~rV27)
def F200 (z:wb9):=holds (coords z) zsh
def wfn:=q (k 3072&(-1)~rV23&2~rV27)
def ww2 (z:wb9):=holds (coords z) wfn
def wk1:=q (k 3584&(-1)~rV23&2~rV27)
def zvP (z:wb9):=holds (coords z) wk1
def qoW:=q (k 4096&(-1)~rV3)
def xSF (z:wb9):=holds (coords z) qoW
def whx:=q (k 4096&2~rV4&(-1)~rV23&2~rV27)
def F204 (z:wb9):=holds (coords z) whx
def weO:=q (k 4096&(-1)~rV23&2~rV26)
def zlc (z:wb9):=holds (coords z) weO
def wdY:=q (k 4096&(-1)~rV23&2~rV27)
def wkX (z:wb9):=holds (coords z) wdY
def XlK:=q (k 5120&2~rV13&(-4)~rV18&8~rV22&3~rV23&8~rV25&(-12)~rV26&14~rV27)
def F207 (z:wb9):=holds (coords z) XlK
def zLI:=q (k 5120&2~rV13&(-5)~rV23&(-8)~rV26&18~rV27)
def F208 (z:wb9):=holds (coords z) zLI
def VSK:=q (k 5120&2~rV13&(-5)~rV23&(-4)~rV26&14~rV27)
def F209 (z:wb9):=holds (coords z) VSK
def whq:=q (k 5120&(-1)~rV23&2~rV27)
def zsm (z:wb9):=holds (coords z) whq
def zlU:=t (k 5120&(-1)~rV23&2~rV27)
def F211 (z:wb9):=holds (coords z) zlU
def wxa:=q (k 5376&4~rV15&(-24)~rV18&48~rV22&27~rV23&48~rV25&(-90)~rV26&84~rV27)
def VpJ (z:wb9):=holds (coords z) wxa
def wxd:=q (k 5376&4~rV15&(-21)~rV23&(-42)~rV26&84~rV27)
def Fnx (z:wb9):=holds (coords z) wxd
def qwz:=q (k 5568&(-1)~rV23&2~rV27)
def F214 (z:wb9):=holds (coords z) qwz
def zsy:=q (k 6144&rV15&(-6)~rV23&(-12)~rV26&24~rV27)
def F215 (z:wb9):=holds (coords z) zsy
def wjn:=q (k 6400&(-1)~rV23&2~rV27)
def zah (z:wb9):=holds (coords z) wjn
def zNZ:=t (k 7040&(-1)~rV23&2~rV27)
def F217 (z:wb9):=holds (coords z) zNZ
def zzu:=q (k 7104&(-1)~rV23&2~rV27)
def Fq8 (z:wb9):=holds (coords z) zzu
def qs2:=t (k 7424&(-1)~rV23&2~rV27)
def F219 (z:wb9):=holds (coords z) qs2
def wyi:=q (k 7936&(-1)~rV23&2~rV27)
def zFR (z:wb9):=holds (coords z) wyi
def wmK:=q (k 8192&(-1)~rV23&2~rV26)
def zNb (z:wb9):=holds (coords z) wmK
def zq5:=q (k 8192&(-1)~rV23&2~rV27)
def Fwh (z:wb9):=holds (coords z) zq5
def qe3:=q (k 8448&(-1)~rV23&2~rV27)
def F223 (z:wb9):=holds (coords z) qe3
def wfh:=q (k 8704&(-1)~rV23&2~rV27)
def wzv (z:wb9):=holds (coords z) wfh
def zvx:=q (k 9472&(-1)~rV23&2~rV27)
def Fea (z:wb9):=holds (coords z) zvx
def VKg:=q (k 10240&2~rV13&(-4)~rV18&8~rV22&3~rV23&8~rV25&(-12)~rV26&14~rV27)
def F226 (z:wb9):=holds (coords z) VKg
def zO7:=q (k 10240&2~rV13&(-5)~rV23&(-8)~rV26&18~rV27)
def F227 (z:wb9):=holds (coords z) zO7
def VfO:=q (k 10240&2~rV13&(-5)~rV23&(-4)~rV26&14~rV27)
def F228 (z:wb9):=holds (coords z) VfO
def wpT:=q (k 10240&(-1)~rV23&2~rV27)
def qye (z:wb9):=holds (coords z) wpT
def wzQ:=q (k 10752&4~rV15&(-24)~rV18&48~rV22&27~rV23&48~rV25&(-90)~rV26&84~rV27)
def F230 (z:wb9):=holds (coords z) wzQ
def wzq:=q (k 10752&4~rV15&(-21)~rV23&(-42)~rV26&84~rV27)
def F231 (z:wb9):=holds (coords z) wzq
def Xc1:=q (k 10752&(-1)~rV23&2~rV27)
def F232 (z:wb9):=holds (coords z) Xc1
def zbi:=q (k 12032&(-1)~rV23&2~rV27)
def xM8 (z:wb9):=holds (coords z) zbi
def zo9:=q (k 12288&rV15&(-6)~rV23&(-12)~rV26&24~rV27)
def F234 (z:wb9):=holds (coords z) zo9
def zpS:=q (k 13520&(-1)~rV23&2~rV27)
def xPJ (z:wb9):=holds (coords z) zpS
def xUx:=q (k 13568&(-1)~rV23&2~rV27)
def F236 (z:wb9):=holds (coords z) xUx
def zMT:=q (k 14976&(-1)~rV23&2~rV27)
def xSa (z:wb9):=holds (coords z) zMT
def woU:=t (k 15000&(-1)~rV31)
def F238 (z:wb9):=holds (coords z) woU
def xDt:=q (k 15808&(-1)~rV23&2~rV27)
def FO7 (z:wb9):=holds (coords z) xDt
def wnR:=t (k 16500&(-1)~rV31&(-1)~rV32&(-1)~rV33)
def F240 (z:wb9):=holds (coords z) wnR
def R241:=q (k 18624&(-1)~rV23&2~rV27)
def F241 (z:wb9):=holds (coords z) R241
def wn5:=t (k 19610&(-1)~rV31&(-1)~rV32)
def F242 (z:wb9):=holds (coords z) wn5
def wm7:=t (k 21750&(-1)~rV33)
def jfq (z:wb9):=holds (coords z) wm7
def jZH:=q (k 20480&2~rV13&(-4)~rV18&8~rV22&3~rV23&8~rV25&(-12)~rV26&14~rV27)
def F244 (z:wb9):=holds (coords z) jZH
def qWx:=q (k 20480&2~rV13&(-5)~rV23&(-8)~rV26&18~rV27)
def F245 (z:wb9):=holds (coords z) qWx
def jLd:=q (k 20480&2~rV13&(-5)~rV23&(-4)~rV26&14~rV27)
def F246 (z:wb9):=holds (coords z) jLd
def zf0:=q (k 21504&4~rV15&(-24)~rV18&48~rV22&27~rV23&48~rV25&(-90)~rV26&84~rV27)
def F247 (z:wb9):=holds (coords z) zf0
def zfV:=q (k 21504&4~rV15&(-21)~rV23&(-42)~rV26&84~rV27)
def F248 (z:wb9):=holds (coords z) zfV
def wm3:=t (k 24100&(-1)~rV31&(-1)~rV32&(-1)~rV33)
def F249 (z:wb9):=holds (coords z) wm3
def zmv:=q (k 24576&rV15&(-6)~rV23&(-12)~rV26&24~rV27)
def F250 (z:wb9):=holds (coords z) zmv
def qva:=q (k 25088&(-1)~rV23&2~rV27)
def FYq (z:wb9):=holds (coords z) qva
def woC:=q (k 32500&(-2)~rV17&3~rV30&(-4)~rV31&(-4)~rV32)
def F252 (z:wb9):=holds (coords z) woC
def zHb:=q (k 32767&(-1)~rV23&2~rV27)
def jrX (z:wb9):=holds (coords z) zHb
def wfx:=q (k 32768&(-1)~rV23&2~rV27)
def qg5 (z:wb9):=holds (coords z) wfx
def wsi:=q (k 34368&(-1)~rV23&2~rV27)
def F255 (z:wb9):=holds (coords z) wsi
def zf1:=q (k 43008&4~rV15&(-24)~rV18&48~rV22&27~rV23&48~rV25&(-90)~rV26&84~rV27)
def F256 (z:wb9):=holds (coords z) zf1
def zhV:=q (k 43008&4~rV15&(-21)~rV23&(-42)~rV26&84~rV27)
def F257 (z:wb9):=holds (coords z) zhV
def zuW:=q (k 86016&4~rV15&(-24)~rV18&48~rV22&27~rV23&48~rV25&(-90)~rV26&84~rV27)
def F258 (z:wb9):=holds (coords z) zuW
def zs4:=q (k 86016&4~rV15&(-21)~rV23&(-42)~rV26&84~rV27)
def F259 (z:wb9):=holds (coords z) zs4
def woB:=t (k 106850&(-1)~rV17&rV30&(-1)~rV31&(-1)~rV32)
def F260 (z:wb9):=holds (coords z) woB
def wnL:=t (k 150000&(-2)~rV22&(-3)~rV23&6~rV27&(-2)~rV31&(-2)~rV32)
def F261 (z:wb9):=holds (coords z) wnL
def wmn:=t (k 348200&(-1)~rV17&(-3)~rV31&(-3)~rV32)
def FKB (z:wb9):=holds (coords z) wmn
def FD3:=q (k 1048576&(-2)~rV18&(-2)~rV22&rV26&(-1)~rV27&(-6)~rV31&(-4)~rV32&8~rV33)
def F263 (z:wb9):=holds (coords z) FD3
def qgj:=q (k 1048576&(-1)~rV18&(-2)~rV22&2~rV23&(-2)~rV25&rV26&(-7)~rV27&(-4)~rV31&(-4)~rV32&(-4)~rV33)
def F264 (z:wb9):=holds (coords z) qgj
def wnb:=t (k 1048577&(-4)~rV17&rV30&(-5)~rV31&(-5)~rV32)
def F265 (z:wb9):=holds (coords z) wnb
def woN:=t (k 1640000&(-150)~rV5&(-230)~rV6&(-183)~rV9&(-90)~rV31)
def F266 (z:wb9):=holds (coords z) woN
def wmO:=t (k 2190000&(-6)~rV17&(-4)~rV22&(-3)~rV23&6~rV27&2~rV30&(-10)~rV31&(-10)~rV32&4~rV33&(-2)~rV34)
def F267 (z:wb9):=holds (coords z) wmO
def zDh:=t (k 3145727&(-8)~rV17&(-6)~rV22&(-8)~rV23&16~rV27&6~rV30&(-14)~rV31&(-14)~rV32&6~rV33&(-6)~rV34)
def F268 (z:wb9):=holds (coords z) zDh
def woL:=t (k 4194303&(-12)~rV17&(-8)~rV22&(-6)~rV23&12~rV27&4~rV30&(-20)~rV31&(-20)~rV32&8~rV33&(-4)~rV34)
def F269 (z:wb9):=holds (coords z) woL
def wsz:=q (k 5242880&(-4)~rV18&(-2)~rV22&(-8)~rV23&(-8)~rV25&rV26&7~rV27&2~rV29&(-20)~rV31&(-20)~rV32&8~rV33)
def zrD (z:wb9):=holds (coords z) wsz
def wpf:=q (k 5242880&(-4)~rV18&(-2)~rV22&(-8)~rV23&(-8)~rV25&rV26&7~rV27&(-20)~rV31&(-20)~rV32&10~rV33)
def qYb (z:wb9):=holds (coords z) wpf
def FDq:=q (k 20971520&(-12)~rV18&(-40)~rV22&(-35)~rV23&(-50)~rV25&14~rV26&6~rV27&(-72)~rV31&(-72)~rV32&120~rV33)
def F272 (z:wb9):=holds (coords z) FDq
def FEf:=q (k 23068672&(-12)~rV18&(-44)~rV22&(-27)~rV23&(-60)~rV25&16~rV26&(-22)~rV27&(-120)~rV31&(-112)~rV32&52~rV33)
def VEN (z:wb9):=holds (coords z) FEf
def zMy:=q (k 41943040&(-40)~rV18&(-80)~rV22&(-45)~rV23&(-60)~rV25&30~rV26&(-200)~rV31&(-184)~rV32&176~rV33)
def qEd (z:wb9):=holds (coords z) zMy
def zG3:=q (k 232783872&(-208)~rV18&(-228)~rV22&(-253)~rV23&(-380)~rV25&132~rV26&(-6)~rV27&(-1040)~rV31&(-1040)~rV32&1040~rV33)
def jCZ (z:wb9):=holds (coords z) zG3
def R276:=q (k 0)
def F276 (z:wb9):=holds (coords z) R276
def quN:=q (k 45880746002784&(-10439262)~rV4&283087288~rV5&(-21174624)~rV6&165478166~rV7&63408~rV11&(-761934)~rV15&(-39280416)~rV18&(-39048290)~rV22&78497424~rV23&(-86917334)~rV25&43755233~rV26&(-287667415)~rV27&31704~rV30&(-200000000)~rV31&(-117609122)~rV32&200000000~rV33&(-31704)~rV34&(-4268416)~rV36)
def FFQ (z:wb9):=holds (coords z) quN
def R278:=q (k 0)
def F278 (z:wb9):=holds (coords z) R278
def wmM:=t (k 849242964675072&40019120~rV1&3612576080~rV5&3441644320~rV6&1760841280~rV7&(-4001912000)~rV9&5262720559~rV10&(-1800860400)~rV17&(-4376675341)~rV31&(-17263035700)~rV32&(-6457615581)~rV33)
def F279 (z:wb9):=holds (coords z) wmM
def FaQ:=q (rV0)
def FXi (z:wb9):=holds (coords z) FaQ
def Fgx:=q (rV0&rV3&(-1)~rV23&(-2)~rV26&4~rV27)
def F281 (z:wb9):=holds (coords z) Fgx
def Vlo:=q (rV0&2~rV3&(-2)~rV23&(-4)~rV26&8~rV27)
def VC2 (z:wb9):=holds (coords z) Vlo
def R283:=q (rV0&(-1)~rV23&(-2)~rV26&4~rV27)
def F283 (z:wb9):=holds (coords z) R283
def wvX:=q ((-1)~rV1)
def zS1 (z:wb9):=holds (coords z) wvX
def wgi:=q ((-1)~rV2)
def zfl (z:wb9):=holds (coords z) wgi
def zgx:=q (rV2&(-50)~rV6)
def zkh (z:wb9):=holds (coords z) zgx
def R287:=q (rV3&(-1)~rV23&2~rV26)
def F287 (z:wb9):=holds (coords z) R287
def Xkr:=q (5~rV3&2~rV13&(-4)~rV18&8~rV22&3~rV23&8~rV25&(-12)~rV26&14~rV27)
def XlH (z:wb9):=holds (coords z) Xkr
def R289:=q (5~rV3&2~rV13&(-5)~rV23&(-4)~rV26&14~rV27)
def F289 (z:wb9):=holds (coords z) R289
def VGE:=q (21~rV3&4~rV15&(-24)~rV18&48~rV22&27~rV23&48~rV25&(-90)~rV26&84~rV27)
def VJZ (z:wb9):=holds (coords z) VGE
def R291:=q (21~rV3&4~rV15&(-21)~rV23&(-42)~rV26&84~rV27)
def F291 (z:wb9):=holds (coords z) R291
def wdw:=q (rV4)
def wh4 (z:wb9):=holds (coords z) wdw
def wdj:=q (4~rV4&(-1)~rV23&(-2)~rV26&4~rV27)
def wfz (z:wb9):=holds (coords z) wdj
def wcw:=q ((-1)~rV5)
def wpN (z:wb9):=holds (coords z) wcw
def wjX:=q ((-1)~rV5&rV7)
def zom (z:wb9):=holds (coords z) wjX
def wkE:=q ((-1)~rV5&rV8)
def zmd (z:wb9):=holds (coords z) wkE
def wji:=q ((-2)~rV6&(-1)~rV7&(-1)~rV28&(-1)~rV30&rV34)
def zl4 (z:wb9):=holds (coords z) wji
def wde:=q ((-1)~rV6)
def wek (z:wb9):=holds (coords z) wde
def wr9:=q ((-1)~rV6&rV10)
def xcS (z:wb9):=holds (coords z) wr9
def wda:=q (rV6)
def wyT (z:wb9):=holds (coords z) wda
def wiw:=q (4~rV6&rV30&(-1)~rV34)
def qpM (z:wb9):=holds (coords z) wiw
def wcz:=q ((-1)~rV7)
def ww7 (z:wb9):=holds (coords z) wcz
def wim:=q ((-1)~rV8)
def wwT (z:wb9):=holds (coords z) wim
def wnN:=q ((-1)~rV9)
def zGb (z:wb9):=holds (coords z) wnN
def wf5:=q (4~rV9&rV14&(-1)~rV17&rV34)
def woQ (z:wb9):=holds (coords z) wf5
def whE:=q ((-1)~rV10)
def zlQ (z:wb9):=holds (coords z) whE
def wc3:=q (rV11&(-1)~rV23&2~rV27)
def whW (z:wb9):=holds (coords z) wc3
def zOr:=q (4~rV11&(-3)~rV23&6~rV27)
def F308 (z:wb9):=holds (coords z) zOr
def wez:=q (20~rV11&(-11)~rV23&22~rV27)
def qve (z:wb9):=holds (coords z) wez
def za6:=q (25~rV11&(-13)~rV23&26~rV27)
def F310 (z:wb9):=holds (coords z) za6
def wp6:=q ((-1)~rV12)
def zdy (z:wb9):=holds (coords z) wp6
def wgx:=q (rV12&(-1)~rV31)
def wuB (z:wb9):=holds (coords z) wgx
def wf6:=q ((-1)~rV14)
def woM (z:wb9):=holds (coords z) wf6
def zij:=q (rV15&(-4)~rV18&8~rV22&2~rV23&8~rV25&(-20)~rV26&24~rV27)
def VJn (z:wb9):=holds (coords z) zij
def qfi:=q (rV15&(-6)~rV23&(-12)~rV26&24~rV27)
def F315 (z:wb9):=holds (coords z) qfi
def wiH:=q (2~rV15&(-4)~rV18&8~rV22&3~rV23&8~rV25&(-12)~rV26&14~rV27)
def F316 (z:wb9):=holds (coords z) wiH
def wjx:=q (2~rV15&(-5)~rV23&(-8)~rV26&18~rV27)
def VwG (z:wb9):=holds (coords z) wjx
def wiE:=q (2~rV15&(-5)~rV23&(-4)~rV26&14~rV27)
def F318 (z:wb9):=holds (coords z) wiE
def R319:=q (4~rV16&(-3)~rV23&(-6)~rV26&12~rV27)
def F319 (z:wb9):=holds (coords z) R319
def wcv:=q ((-1)~rV17&rV34)
def wro (z:wb9):=holds (coords z) wcv
def wfG:=q ((-1)~rV18&rV19)
def zFr (z:wb9):=holds (coords z) wfG
def wdO:=q ((-1)~rV18&2~rV22&2~rV23&2~rV25&(-2)~rV26)
def zOs (z:wb9):=holds (coords z) wdO
def wey:=q ((-1)~rV18&4~rV22&2~rV34)
def zGk (z:wb9):=holds (coords z) wey
def wdF:=q (rV18&(-1)~rV19)
def zD6 (z:wb9):=holds (coords z) wdF
def wfo:=q (rV18&(-4)~rV22&(-2)~rV34)
def qW0 (z:wb9):=holds (coords z) wfo
def xWX:=t (rV18&(-2)~rV22&(-2)~rV23&(-2)~rV25&2~rV26)
def F326 (z:wb9):=holds (coords z) xWX
def wc1:=q ((-1)~rV19&2~rV22&2~rV23&2~rV24&rV25&(-1)~rV26)
def wl3 (z:wb9):=holds (coords z) wc1
def whv:=q ((-1)~rV19&4~rV22&2~rV34)
def qGw (z:wb9):=holds (coords z) whv
def whk:=q (rV19&(-4)~rV22&(-2)~rV34)
def xsW (z:wb9):=holds (coords z) whk
def wha:=q (rV19&(-2)~rV22&(-2)~rV23&(-2)~rV24&(-1)~rV25&rV26)
def wmS (z:wb9):=holds (coords z) wha
def wc8:=q ((-1)~rV20)
def wkP (z:wb9):=holds (coords z) wc8
def wj5:=q ((-1)~rV21&rV23&2~rV24)
def wrX (z:wb9):=holds (coords z) wj5
def wff:=q (rV21&(-1)~rV23&(-2)~rV24)
def zhX (z:wb9):=holds (coords z) wff
def wiU:=q ((-3)~rV23&(-4)~rV24&2~rV26&rV34&rV35)
def xtU (z:wb9):=holds (coords z) wiU
def wjv:=q ((-2)~rV23&(-2)~rV25&2~rV26&rV34&rV35)
def VFQ (z:wb9):=holds (coords z) wjv
def wmk:=q ((-1)~rV23&(-4)~rV24&2~rV25)
def jb9 (z:wb9):=holds (coords z) wmk
def wcW:=q ((-1)~rV23&(-4)~rV26&6~rV27&4~rV36)
def wkb (z:wb9):=holds (coords z) wcW
def wiY:=q (rV23&4~rV24&(-2)~rV25)
def xMo (z:wb9):=holds (coords z) wiY
def weV:=q (2~rV23&2~rV25&(-2)~rV26&(-1)~rV34&(-1)~rV35)
def zF7 (z:wb9):=holds (coords z) weV
def weG:=q (3~rV23&4~rV24&(-2)~rV26&(-1)~rV34&(-1)~rV35)
def qdO (z:wb9):=holds (coords z) weG
def wcx:=q ((-1)~rV26&rV27)
def weB (z:wb9):=holds (coords z) wcx
def qCC:=t ((-1)~rV26&rV27)
def F342 (z:wb9):=holds (coords z) qCC
def wcO:=q (rV26&(-1)~rV27)
def we9 (z:wb9):=holds (coords z) wcO
def qBX:=t (rV26&(-1)~rV27)
def F344 (z:wb9):=holds (coords z) qBX
def wk8:=q ((-1)~rV28&(-1)~rV30&rV34)
def xQl (z:wb9):=holds (coords z) wk8
def wdX:=q (rV28&rV30&(-1)~rV34)
def wuy (z:wb9):=holds (coords z) wdX
def wuA:=q (rV30&(-1)~rV34)
def zu1 (z:wb9):=holds (coords z) wuA
def wcA:=q ((-1)~rV31)
def wjD (z:wb9):=holds (coords z) wcA
def wdc:=q ((-1)~rV32)
def wf9 (z:wb9):=holds (coords z) wdc
def wcV:=q ((-1)~rV33)
def whS (z:wb9):=holds (coords z) wcV
def wfF:=q (rV36)
def zdx (z:wb9):=holds (coords z) wfF
def xTb:=q (k 71303472&(-50)~rV4&384~rV5&768~rV6&224~rV7&(-608)~rV11&(-4)~rV15&(-61)~rV18&(-38)~rV22&122~rV23&(-102)~rV25&56~rV26&(-402)~rV27&80~rV30&(-160)~rV31&448~rV33&(-80)~rV34)
def VXH (z:wb9):=holds (coords z) xTb
def xyB:=q (k 74448896&(-36)~rV4&520~rV5&544~rV6&248~rV7&(-224)~rV11&(-65)~rV18&(-142)~rV22&130~rV23&(-118)~rV25&71~rV26&(-449)~rV27&24~rV30&(-272)~rV31&(-272)~rV32&496~rV33&(-24)~rV34)
def F353 (z:wb9):=holds (coords z) xyB
def zpr:=q (k 277872640&(-110)~rV4&1696~rV5&1888~rV6&896~rV7&(-992)~rV11&(-216)~rV18&(-368)~rV22&432~rV23&(-464)~rV25&265~rV26&(-1593)~rV27&(-800)~rV31&(-800)~rV32&1792~rV33&(-54)~rV36)
def F354 (z:wb9):=holds (coords z) zpr
def zSO:=q (k 2941261440&(-656)~rV4&17984~rV5&21184~rV6&9792~rV7&(-19584)~rV11&(-207)~rV15&(-2404)~rV18&(-3384)~rV22&4808~rV23&(-4984)~rV25&2805~rV26&(-17405)~rV27&(-8192)~rV31&(-8192)~rV32&19584~rV33&(-268)~rV36)
def F355 (z:wb9):=holds (coords z) zSO
def zuo:=q (k 3281005760&(-818)~rV4&19392~rV5&22912~rV6&11456~rV7&(-53)~rV15&(-2758)~rV18&(-2420)~rV22&5516~rV23&(-5940)~rV25&3129~rV26&(-20101)~rV27&(-7936)~rV31&(-7936)~rV32&22912~rV33&(-272)~rV36)
def xgN (z:wb9):=holds (coords z) zuo
def qlY:=q (k 12277909696&(-12625)~rV4&66656~rV5&82880~rV6&41440~rV7&(-25216)~rV11&(-1010)~rV15&(-10557)~rV18&(-4102)~rV22&21114~rV23&(-20326)~rV25&8679~rV26&(-71233)~rV27&(-25216)~rV31&82880~rV33)
def F357 (z:wb9):=holds (coords z) qlY
def zTP:=q (k 20260659968&(-2492)~rV4&124672~rV5&150528~rV6&68800~rV7&(-1733)~rV15&(-17026)~rV18&(-21820)~rV22&34052~rV23&(-34748)~rV25&19322~rV26&(-122174)~rV27&(-68800)~rV31&(-68800)~rV32&137600~rV33&(-1366)~rV36)
def F358 (z:wb9):=holds (coords z) zTP
def xqH:=q (k 25846625280&(-26975)~rV4&137728~rV5&172544~rV6&86272~rV7&(-121088)~rV11&(-2158)~rV15&(-21568)~rV18&(-8320)~rV22&43136~rV23&(-43136)~rV25&18175~rV26&(-147583)~rV27&(-51456)~rV31&(-51456)~rV32&172544~rV33)
def VZA (z:wb9):=holds (coords z) xqH
def zPD:=q (k 34108284032&(-9187)~rV4&203904~rV5&227328~rV6&113664~rV7&(-137088)~rV11&(-929)~rV13&(-33208)~rV18&(-23824)~rV22&66416~rV23&(-47248)~rV25&29203~rV26&(-209283)~rV27&(-180480)~rV31&(-90240)~rV32&137088~rV33&(-4851)~rV36)
def xIl (z:wb9):=holds (coords z) zPD
def zzi:=q (k 39186787712&(-3632)~rV4&227008~rV5&296512~rV6&130880~rV7&(-261760)~rV11&(-2626)~rV15&(-29604)~rV18&(-36920)~rV22&59208~rV23&(-71672)~rV25&37371~rV26&(-227459)~rV27&(-96128)~rV31&261760~rV33)
def xxV (z:wb9):=holds (coords z) zzi
def zso:=q (k 40394802880&(-3295)~rV4&230784~rV5&307840~rV6&134656~rV7&(-269312)~rV11&(-2726)~rV15&(-29771)~rV18&(-36586)~rV22&59542~rV23&(-75114)~rV25&38523~rV26&(-232721)~rV27&(-96128)~rV31&(-96128)~rV32&269312~rV33)
def qmi (z:wb9):=holds (coords z) zso
def zsA:=q (k 45312157408&(-6438)~rV4&269508~rV5&52~rV6&154706~rV7&(-8)~rV11&(-1486)~rV15&(-31592)~rV18&(-51618)~rV22&63164~rV23&(-91522)~rV25&43209~rV26&(-261059)~rV27&2714~rV30&(-200008)~rV31&(-200008)~rV32&187478~rV33&(-2714)~rV34&(-3590)~rV36)
def xsx (z:wb9):=holds (coords z) zsA
def qyY:=q (k 45406586656&(-1988)~rV4&258936~rV5&60~rV6&155174~rV7&(-8)~rV11&(-518)~rV13&(-1998)~rV15&(-31649)~rV18&(-40464)~rV22&63276~rV23&(-91876)~rV25&43299~rV26&(-261727)~rV27&8~rV30&(-200008)~rV31&(-200008)~rV32&187736~rV33&(-8)~rV34&(-8)~rV36)
def F364 (z:wb9):=holds (coords z) qyY
def xzM:=q (k 51755166720&(-52475)~rV4&274816~rV5&343808~rV6&171904~rV7&(-343808)~rV11&(-4198)~rV15&(-42976)~rV18&(-16960)~rV22&85952~rV23&(-85952)~rV25&36763~rV26&(-294619)~rV27&(-102912)~rV31&(-102912)~rV32&343808~rV33)
def Fg1 (z:wb9):=holds (coords z) xzM
def Vtf:=q (k 77303120000&(-1728)~rV1&(-32492)~rV4&445288~rV5&535864~rV6&245288~rV7&(-8)~rV11&(-3832)~rV15&(-52009)~rV18&(-95982)~rV22&(-186550)~rV23&(-141270)~rV25&73718~rV26&158112~rV27&5168~rV30&(-200008)~rV31&(-200008)~rV32&490540~rV33&(-5168)~rV34&(-5652)~rV36)
def F366 (z:wb9):=holds (coords z) Vtf
def zG8:=q (k 78043175040&(-8688)~rV4&452608~rV5&588800~rV6&260352~rV7&(-520704)~rV11&(-5342)~rV15&(-58382)~rV18&(-75492)~rV22&116764~rV23&(-143588)~rV25&74427~rV26&(-451543)~rV27&(-192256)~rV31&520704~rV33)
def F367 (z:wb9):=holds (coords z) zG8
def zHL:=q (k 80780298016&(-22204)~rV4&458054~rV5&58~rV6&258054~rV7&(-316086)~rV11&(-5388)~rV13&(-1220)~rV15&(-58625)~rV18&(-82750)~rV22&117228~rV23&(-140804)~rV25&77034~rV26&(-452294)~rV27&8~rV30&(-200008)~rV31&(-329252)~rV32&516072~rV33&(-8)~rV34&(-998)~rV36)
def jLa (z:wb9):=holds (coords z) zHL
def zsx:=q (k 81584555808&(-22714)~rV4&460466~rV5&54~rV6&260466~rV7&(-320912)~rV11&(-5998)~rV13&(-1194)~rV15&(-58072)~rV18&(-83856)~rV22&116124~rV23&(-144322)~rV25&77801~rV26&(-454371)~rV27&8~rV30&(-200008)~rV31&(-200008)~rV32&411122~rV33&(-8)~rV34)
def Fbd (z:wb9):=holds (coords z) zsx
def R370:=q (k 0)
def F370 (z:wb9):=holds (coords z) R370
def zz9:=q (k 269642451328&(-187225)~rV4&1470720~rV5&1786880~rV6&893440~rV7&(-1786880)~rV11&(-16302)~rV13&(-5166)~rV15&(-230630)~rV18&(-116020)~rV22&461260~rV23&(-432180)~rV25&208242~rV26&(-1562942)~rV27&(-577280)~rV31&(-577280)~rV32&1786880~rV33&(-2104)~rV36)
def VdF (z:wb9):=holds (coords z) zz9
def zLo:=q (k 273750630016&(-160995)~rV4&1544000~rV5&1851520~rV6&925760~rV7&(-14654)~rV13&(-6102)~rV15&(-245290)~rV18&(-127660)~rV22&490580~rV23&(-435180)~rV25&217104~rV26&(-1633444)~rV27&(-618240)~rV31&(-618240)~rV32&1851520~rV33&(-7748)~rV36)
def Fh1 (z:wb9):=holds (coords z) zLo
def xFx:=q (k 284711856704&(-287475)~rV4&1559024~rV5&(-12042612196)~rV6&955248~rV7&(-1251776)~rV11&(-22998)~rV15&(-248246)~rV18&(-107284)~rV22&496492~rV23&(-458756)~rV25&202527~rV26&(-1654267)~rV27&(-603776)~rV31&1910496~rV33)
def Xeu (z:wb9):=holds (coords z) xFx
def zl8:=q (k 322143966720&(-24290)~rV4&1850368~rV5&2458624~rV6&1077248~rV7&(-2154496)~rV11&(-21707)~rV15&(-239896)~rV18&(-293328)~rV22&479792~rV23&(-597456)~rV25&307213~rV26&(-1864253)~rV27&(-773120)~rV31&(-773120)~rV32&2154496~rV33&(-1349)~rV36)
def qfd (z:wb9):=holds (coords z) zl8
def zml:=q (k 326435902208&(-58188)~rV4&1982976~rV5&2383360~rV6&1091584~rV7&(-1291776)~rV11&(-26180)~rV15&(-267206)~rV18&(-356980)~rV22&534412~rV23&(-557172)~rV25&311311~rV26&(-1937307)~rV27&(-891392)~rV31&(-891392)~rV32&2183168~rV33&(-22338)~rV36)
def F375 (z:wb9):=holds (coords z) zml
def zp2:=q (k 646996444160&(-49390)~rV4&3710464~rV5&4946432~rV6&2164224~rV7&(-2782208)~rV11&(-43741)~rV15&(-476748)~rV18&(-592744)~rV22&953496~rV23&(-1210728)~rV25&617009~rV26&(-3734729)~rV27&(-1546240)~rV31&(-1546240)~rV32&4328448~rV33&(-1207)~rV36)
def qK4 (z:wb9):=holds (coords z) zp2
def zOa:=q (k 796561124096&(-132188)~rV4&4935424~rV5&5381504~rV6&2690752~rV7&(-2031616)~rV11&(-65533)~rV15&(-670770)~rV18&(-903132)~rV22&1341540~rV23&(-1349212)~rV25&759658~rV26&(-4791950)~rV27&(-2244672)~rV31&(-213056)~rV32&5381504~rV33&(-53734)~rV36)
def F377 (z:wb9):=holds (coords z) zOa
def zNf:=q (k 2477642481664&(-1152523)~rV4&17778003~rV5&(-9984548619)~rV6&8307346~rV7&(-50)~rV11&(-2368936)~rV18&(-4732785)~rV22&(-2390170)~rV23&(-3569474)~rV25&2362864~rV26&(-1151998)~rV27&888994~rV30&(-11101732)~rV31&(-549685)~rV32&16613490~rV33&(-888994)~rV34)
def xgx (z:wb9):=holds (coords z) zNf
def VDf:=q (k 4201647388544&(-247563)~rV1&(-1096271)~rV4&21352511~rV5&28822035~rV6&13607501~rV7&(-50)~rV11&(-296353)~rV15&(-1818050)~rV18&(-4108910)~rV22&3635500~rV23&(-9971401)~rV25&4006989~rV26&(-21249390)~rV27&(-18490982)~rV31&(-17534051)~rV32&16468080~rV33&(-366767)~rV36)
def F379 (z:wb9):=holds (coords z) VDf
def Vfg:=q (k 4264955066880&(-250064)~rV1&(-886355)~rV4&21589938~rV5&30032520~rV6&13745056~rV7&(-50)~rV11&(-464750)~rV15&(-2130528)~rV18&(-3583826)~rV22&4260456~rV23&(-9484000)~rV25&3510016~rV26&(-21514928)~rV27&(-17961176)~rV31&(-17710747)~rV32&16635241~rV33&(-345476)~rV36)
def F380 (z:wb9):=holds (coords z) Vfg
def qfb:=q (k 4512770799072&(-2145535)~rV4&25620804~rV5&(-9964352780)~rV6&15317006~rV7&(-10779273)~rV11&(-119194)~rV15&(-3593358)~rV18&(-3117082)~rV22&7186116~rV23&(-8130290)~rV25&4303689~rV26&(-26806211)~rV27&(-34911842)~rV31&(-2456046)~rV32&30632811~rV33)
def FL7 (z:wb9):=holds (coords z) qfb
def R382:=q (k 4529229247968&(-4133687)~rV4&25191969~rV5&(-9963923945)~rV6&15317006~rV7&(-50)~rV11&(-330691)~rV15&(-4055522)~rV18&(-1763919)~rV22&(-1711952)~rV23&(-7205962)~rV25&3327312~rV26&(-7109370)~rV27&(-35266273)~rV31&(-2633261)~rV32&30632811~rV33)
def F382 (z:wb9):=holds (coords z) R382
def R383:=q (k 4532444594176&(-2033175)~rV4&32647564~rV5&(-9971564228)~rV6&15270834~rV7&(-13132240)~rV11&(-4352460)~rV18&(-8671810)~rV22&8704320~rV23&(-6565914)~rV25&4322476~rV26&(-28297030)~rV27&1053123~rV30&(-35060363)~rV31&(-2529007)~rV32&30540468~rV33&(-1053123)~rV34)
def F383 (z:wb9):=holds (coords z) R383
def qX5:=q (k 4544683823040&(-391555)~rV4&26717727~rV5&(-9965449703)~rV6&15317006~rV7&(-17865810)~rV11&(-310904)~rV15&(-3461212)~rV18&(-4478297)~rV22&6921824~rV23&(-8394582)~rV25&4334117~rV26&(-26572347)~rV27&(-11400971)~rV31&(-2506679)~rV32&30632811~rV33)
def ViD (z:wb9):=holds (coords z) qX5
def R385:=q (k 4546268448640&(-595210)~rV4&28470068~rV5&(-19966257268)~rV6&15553200~rV7&(-11637336)~rV11&(-441608)~rV15&(-3846751)~rV18&(-5223366)~rV22&7692302~rV23&(-7859698)~rV25&4335634~rV26&(-27579936)~rV27&(-20000900)~rV31&(-700)~rV32&18817840~rV33&(-153628)~rV36)
def F385 (z:wb9):=holds (coords z) R385
def xS4:=q (k 4602531862784&(-242152)~rV4&26923646~rV5&(-19964516750)~rV6&15601724~rV7&(-100)~rV11&(-311382)~rV15&(-3510745)~rV18&(-4300432)~rV22&(-3094696)~rV23&(-8580234)~rV25&4389245~rV26&(-6780087)~rV27&(-20000900)~rV31&(-700)~rV32&18876556~rV33)
def F386 (z:wb9):=holds (coords z) xS4
def Ful:=q (k 4602585788928&(-242152)~rV4&26923646~rV5&(-19964516750)~rV6&15601724~rV7&(-100)~rV11&(-311382)~rV15&(-3510745)~rV18&(-4300432)~rV22&(-3094696)~rV23&(-8580234)~rV25&4389245~rV26&(-6780087)~rV27&(-20000900)~rV31&(-700)~rV32&18876556~rV33)
def F387 (z:wb9):=holds (coords z) Ful
def R388:=q (k 4602693641216&(-242152)~rV4&26923646~rV5&(-19964516750)~rV6&15601724~rV7&(-100)~rV11&(-311382)~rV15&(-3510745)~rV18&(-4300432)~rV22&(-3094696)~rV23&(-8580234)~rV25&4389245~rV26&(-6780087)~rV27&(-20000900)~rV31&(-700)~rV32&18876556~rV33)
def F388 (z:wb9):=holds (coords z) R388
def R389:=q (k 4602909345792&(-242152)~rV4&26923646~rV5&(-19964516750)~rV6&15601724~rV7&(-100)~rV11&(-311382)~rV15&(-3510745)~rV18&(-4300432)~rV22&(-3094696)~rV23&(-8580234)~rV25&4389245~rV26&(-6780087)~rV27&(-20000900)~rV31&(-700)~rV32&18876556~rV33)
def F389 (z:wb9):=holds (coords z) R389
def xzN:=q (k 4700600404992&(-2142696)~rV4&26664928~rV5&(-19964258032)~rV6&15601724~rV7&(-20401364)~rV11&(-119034)~rV15&(-3809261)~rV18&(-3444682)~rV22&7617322~rV23&(-7983202)~rV25&4482807~rV26&(-27700653)~rV27&(-20000900)~rV31&(-700)~rV32&18876556~rV33)
def F390 (z:wb9):=holds (coords z) xzN
def zfT:=q (k 4758563613408&(-1054845)~rV4&27141148~rV5&(-9966286620)~rV6&15213632~rV7&(-35141889)~rV11&(-237155)~rV15&(-3665995)~rV18&(-4595526)~rV22&7331390~rV23&(-7881642)~rV25&4538092~rV26&(-27082514)~rV27&2357837~rV30&(-34805262)~rV31&(-2399847)~rV32&30426064~rV33&(-2357837)~rV34)
def xmw (z:wb9):=holds (coords z) zfT
def VjU:=q (k 5218554085376&(-2451858)~rV4&37475682~rV5&32537206~rV6&17509222~rV7&(-4000)~rV11&(-5000429)~rV18&(-9965602)~rV22&5050386~rV23&(-7508364)~rV25&4976801~rV26&(-22585937)~rV27&(-28430884)~rV31&(-22214694)~rV32&21368604~rV33)
def F392 (z:wb9):=holds (coords z) VjU
def qVI:=q (k 7222835710976&(-301796)~rV4&41896912~rV5&(-19943612408)~rV6&24571126~rV7&(-100)~rV11&(-506998)~rV15&(-5365409)~rV18&(-6594968)~rV22&10729616~rV23&(-13840308)~rV25&6888133~rV26&(-42187673)~rV27&(-62703602)~rV31&(-31352052)~rV32&49139850~rV33)
def FLO (z:wb9):=holds (coords z) qVI
def xKk:=q (k 7231644761600&(-4250494)~rV4&39781538~rV5&(-19941497042)~rV6&24571124~rV7&(-100)~rV11&(-236134)~rV15&(-5493721)~rV18&(-4222972)~rV22&10986242~rV23&(-13583682)~rV25&6896538~rV26&(-42452704)~rV27&(-62507042)~rV31&(-31253772)~rV32&49139850~rV33)
def FQd (z:wb9):=holds (coords z) xKk
def xSN:=q (k 7252630487296&(-7692558)~rV4&39020166~rV5&(-19940735670)~rV6&24571124~rV7&(-100)~rV11&(-615396)~rV15&(-6142706)~rV18&(-2163630)~rV22&12284212~rV23&(-12285712)~rV25&5070363~rV26&(-41924499)~rV27&(-62703602)~rV31&(-31352052)~rV32&49139850~rV33)
def F395 (z:wb9):=holds (coords z) xSN
def R396:=q (k 7288834355200&(-4311094)~rV4&39910818~rV5&(-19941626322)~rV6&24571124~rV7&(-100)~rV11&(-239500)~rV15&(-5558361)~rV18&(-4222972)~rV22&(-5173732)~rV23&(-13454402)~rV25&6951078~rV26&(-10058016)~rV27&(-62703602)~rV31&(-31352052)~rV32&49139850~rV33)
def F396 (z:wb9):=holds (coords z) R396
def qbS:=q (k 7301407107264&(-276360)~rV4&41945602~rV5&(-19943661098)~rV6&24571126~rV7&(-15962538)~rV11&(-488322)~rV15&(-5465953)~rV18&(-6442570)~rV22&10930704~rV23&(-13639220)~rV25&6963121~rV26&(-42463749)~rV27&(-62703602)~rV31&(-31352052)~rV32&49139850~rV33&(-5888)~rV36)
def xqN (z:wb9):=holds (coords z) qbS
def jiF:=q (k 7320089211904&(-450468)~rV4&42035760~rV5&(-19943751256)~rV6&24571126~rV7&(-32326446)~rV11&(-500408)~rV15&(-5404605)~rV18&(-6655424)~rV22&10808008~rV23&(-13761916)~rV25&6980619~rV26&(-42358551)~rV27&(-62408762)~rV31&(-31204632)~rV32&49139850~rV33)
def F398 (z:wb9):=holds (coords z) jiF
def xsH:=q (k 7320447903744&(-450468)~rV4&42035760~rV5&(-19943751256)~rV6&24571126~rV7&(-32326446)~rV11&(-500408)~rV15&(-5404605)~rV18&(-6655424)~rV22&10808008~rV23&(-13761916)~rV25&6980619~rV26&(-42358551)~rV27&(-62408762)~rV31&(-31204632)~rV32&49139850~rV33)
def F399 (z:wb9):=holds (coords z) xsH
def qzW:=q (k 7321165287424&(-450468)~rV4&42035760~rV5&(-19943751256)~rV6&24571126~rV7&(-32326446)~rV11&(-500408)~rV15&(-5404605)~rV18&(-6655424)~rV22&10808008~rV23&(-13761916)~rV25&6980619~rV26&(-42358551)~rV27&(-62408762)~rV31&(-31204632)~rV32&49139850~rV33)
def F400 (z:wb9):=holds (coords z) qzW
def xZa:=q (k 7339371696896&(-1498618)~rV4&44802728~rV5&(-19946518232)~rV6&24571124~rV7&(-18381216)~rV11&(-554858)~rV15&(-5890677)~rV18&(-8450250)~rV22&11780154~rV23&(-12789770)~rV25&6999343~rV26&(-43349421)~rV27&(-62703602)~rV31&(-31352052)~rV32&49139850~rV33&(-580646)~rV36)
def F401 (z:wb9):=holds (coords z) xZa
def qsR:=q (k 7339857080320&(-7612590)~rV4&39179668~rV5&(-19940895172)~rV6&24571124~rV7&(-28934228)~rV11&(-609000)~rV15&(-6142706)~rV18&(-2323132)~rV22&12284212~rV23&(-12285712)~rV25&5172505~rV26&(-42026641)~rV27&(-62703602)~rV31&(-31352052)~rV32&49139850~rV33)
def F402 (z:wb9):=holds (coords z) qsR
def qSt:=q (k 7340182331392&(-7612590)~rV4&39179668~rV5&(-19940895172)~rV6&24571124~rV7&(-28934228)~rV11&(-609000)~rV15&(-6142706)~rV18&(-2323132)~rV22&12284212~rV23&(-12285712)~rV25&5172505~rV26&(-42026641)~rV27&(-62703602)~rV31&(-31352052)~rV32&49139850~rV33)
def F403 (z:wb9):=holds (coords z) qSt
def jok:=q (k 7340832833536&(-7612590)~rV4&39179668~rV5&(-19940895172)~rV6&24571124~rV7&(-28934228)~rV11&(-609000)~rV15&(-6142706)~rV18&(-2323132)~rV22&12284212~rV23&(-12285712)~rV25&5172505~rV26&(-42026641)~rV27&(-62703602)~rV31&(-31352052)~rV32&49139850~rV33)
def F404 (z:wb9):=holds (coords z) jok
def qfp:=q (k 7386855253632&(-825902)~rV4&42085494~rV5&(-19943800990)~rV6&24571126~rV7&(-28157340)~rV11&(-489234)~rV15&(-5229199)~rV18&(-7055970)~rV22&10457196~rV23&(-14112728)~rV25&7044594~rV26&(-42071714)~rV27&(-17514866)~rV31&(-31253772)~rV32&49139850~rV33)
def xub (z:wb9):=holds (coords z) qfp
def R406:=q (k 7548181676032&(-3581460)~rV4&53947798~rV5&(-19953091070)~rV6&25214182~rV7&(-100)~rV11&(-7168036)~rV18&(-14397544)~rV22&(-7248104)~rV23&(-10878110)~rV25&7198507~rV26&(-3580409)~rV27&2357838~rV30&(-64805712)~rV31&(-32400198)~rV32&50425964~rV33&(-2357838)~rV34)
def F406 (z:wb9):=holds (coords z) R406
def FjY:=q (k 7548346302464&(-3556958)~rV4&54049780~rV5&(-19953092764)~rV6&25239254~rV7&(-21646298)~rV11&(-7206393)~rV18&(-14397740)~rV22&14411586~rV23&(-10826468)~rV25&7198664~rV26&(-46848304)~rV27&1785986~rV30&(-44831560)~rV31&(-12413828)~rV32&50476106~rV33&(-1785986)~rV34)
def F407 (z:wb9):=holds (coords z) FjY
def Xi4:=q (k 7637796126720&(-3923418)~rV4&54136352~rV5&(-19953279624)~rV6&25214182~rV7&(-100)~rV11&(-7176745)~rV18&(-14568680)~rV22&(-7111146)~rV23&(-10860692)~rV25&7283970~rV26&(-3922370)~rV27&2357838~rV30&(-64805712)~rV31&(-32400198)~rV32&50425964~rV33&(-2357838)~rV34)
def F408 (z:wb9):=holds (coords z) Xi4
def qtA:=q (k 7939507179904&(-3572120)~rV4&41548692~rV5&(-19940691972)~rV6&25214180~rV7&(-55141938)~rV11&(-198446)~rV15&(-5805843)~rV18&(-4722826)~rV22&11610488~rV23&(-13602494)~rV25&7571650~rV26&(-44395120)~rV27&2357838~rV30&(-64805712)~rV31&(-32400198)~rV32&50425964~rV33&(-2357838)~rV34)
def Ftz (z:wb9):=holds (coords z) qtA
def Fdl:=q (k 8016918975040&(-488608)~rV1&(-1251404)~rV4&44008834~rV5&54488846~rV6&26856454~rV7&(-100)~rV11&(-1047358)~rV15&(-4554853)~rV18&(-8042674)~rV22&9108506~rV23&(-17746748)~rV25&6944119~rV26&(-42907879)~rV27&(-38362946)~rV31&(-34607530)~rV32&32500442~rV33&(-202466)~rV36)
def F410 (z:wb9):=holds (coords z) Fdl
def FX3:=q (k 8098472758848&(-494658)~rV1&(-4946114)~rV4&39759824~rV5&57417612~rV6&27189268~rV7&(-100)~rV11&(-280036)~rV15&(-4584629)~rV18&(-3401298)~rV22&9168058~rV23&(-18020010)~rV25&7723282~rV26&(-44079408)~rV27&(-37081080)~rV31&(-35035046)~rV32&32904888~rV33&(-189248)~rV36)
def F411 (z:wb9):=holds (coords z) FX3
def jEJ:=q (k 8182146596352&(-501900)~rV1&(-287038)~rV4&42953742~rV5&60922842~rV6&27587590~rV7&(-100)~rV11&(-501516)~rV13&(-333418)~rV15&(-4527347)~rV18&(-6311458)~rV22&9053494~rV23&(-18532896)~rV25&7803058~rV26&(-44442942)~rV27&(-35546908)~rV31&(-35546708)~rV32&33388940~rV33)
def jTS (z:wb9):=holds (coords z) jEJ
def R413:=q (k 8190941231680&(-501900)~rV1&(-4812452)~rV4&43410526~rV5&60922846~rV6&27587590~rV7&(-100)~rV11&(-427830)~rV15&(-6571981)~rV18&(-2678974)~rV22&13142762~rV23&(-14443628)~rV25&6527955~rV26&(-47257107)~rV27&(-35546908)~rV31&(-35546708)~rV32&33388940~rV33&(-1071042)~rV36)
def F413 (z:wb9):=holds (coords z) R413
def xLC:=q (k 8226260123648&(-498874)~rV1&(-1573410)~rV4&43883558~rV5&59457762~rV6&27421104~rV7&(-100)~rV11&(-702052)~rV15&(-3967370)~rV18&(-8527714)~rV22&7933540~rV23&(-19486364)~rV25&7845173~rV26&(-43198617)~rV27&(-36188146)~rV31&(-35332848)~rV32&33186620~rV33&(-281420)~rV36)
def Fab (z:wb9):=holds (coords z) xLC
def FJm:=q (k 8345691962176&(-507870)~rV1&(-4004892)~rV4&43280710~rV5&63811574~rV6&27915854~rV7&(-100)~rV11&(-398530)~rV13&(-220458)~rV15&(-6359680)~rV18&(-2645496)~rV22&12718162~rV23&(-15196494)~rV25&6763439~rV26&(-47396257)~rV27&(-34282566)~rV31&(-35968378)~rV32&33787856~rV33&(-630892)~rV36)
def F415 (z:wb9):=holds (coords z) FJm
def R416:=q (k 8423669315072&(-493948)~rV1&(-9280142)~rV4&37122136~rV5&57073272~rV6&27150138~rV7&(-100)~rV11&(-756576)~rV15&(-4985999)~rV18&9970798~rV23&(-17178140)~rV25&5763484~rV26&(-42883220)~rV27&(-37231792)~rV31&(-31412840)~rV32&32857336~rV33&(-354336)~rV36)
def F416 (z:wb9):=holds (coords z) R416
def Fl1:=q (k 8637545181184&(-8915648)~rV4&46794026~rV5&(-19930229434)~rV6&29141148~rV7&(-100)~rV11&(-713244)~rV15&(-7402007)~rV18&(-2848864)~rV22&(-2549794)~rV23&(-14337134)~rV25&6096225~rV26&(-15333771)~rV27&(-65406306)~rV31&(-2703402)~rV32&58279898~rV33)
def F417 (z:wb9):=holds (coords z) Fl1
def FqO:=q (k 8786457156096&(-502950)~rV1&(-5769364)~rV4&40732478~rV5&61430890~rV6&27645322~rV7&(-42201790)~rV11&(-320514)~rV15&(-4841073)~rV18&(-3405010)~rV22&9680946~rV23&(-17963176)~rV25&8379390~rV26&(-45704458)~rV27&(-35324546)~rV31&(-35620868)~rV32&33459098~rV33)
def F418 (z:wb9):=holds (coords z) FqO
def FD5:=q (k 8942384844352&(-502910)~rV1&(-7344620)~rV4&40716632~rV5&61411764~rV6&27643150~rV7&(-55284198)~rV11&(-621506)~rV13&(-141438)~rV15&(-5583983)~rV18&(-1905516)~rV22&11166766~rV23&(-16475184)~rV25&6663547~rV26&(-45472263)~rV27&(-35332918)~rV31&(-35618076)~rV32&33456456~rV33)
def F419 (z:wb9):=holds (coords z) FD5
def zCK:=q (k 8993069296576&(-432056)~rV4&53595794~rV5&(-19931059754)~rV6&30634010~rV7&(-21124892)~rV11&(-513782)~rV15&(-7130991)~rV18&(-8699802)~rV22&14260784~rV23&(-16372028)~rV25&8576410~rV26&(-53470006)~rV27&(-70532546)~rV31&(-5266522)~rV32&61265622~rV33)
def qM5 (z:wb9):=holds (coords z) zCK
def xSc:=q (k 9106133876736&(-4223494)~rV4&65806704~rV5&(-19943686944)~rV6&30529940~rV7&(-100)~rV11&(-8939157)~rV18&(-17398450)~rV22&(-8556734)~rV23&(-12651626)~rV25&8684286~rV26&(-4222444)~rV27&2373762~rV30&(-35277264)~rV31&(-5031532)~rV32&61057478~rV33&(-2373762)~rV34)
def XfS (z:wb9):=holds (coords z) xSc
def xhP:=q (k 9114897874944&(-4251156)~rV4&65359268~rV5&(-19943198476)~rV6&30540198~rV7&(-100)~rV11&(-8709879)~rV18&(-17399312)~rV22&(-8781488)~rV23&(-13120440)~rV25&8692644~rV26&(-4250108)~rV27&2139786~rV30&(-70114168)~rV31&(-5054694)~rV32&61077996~rV33&(-2139786)~rV34)
def F422 (z:wb9):=holds (coords z) xhP
def jDs:=q (k 9337259950080&(-5166218)~rV4&67432930~rV5&(-19945616914)~rV6&30454004~rV7&(-60905908)~rV11&(-9584708)~rV18&(-17809510)~rV22&19168216~rV23&(-11284588)~rV25&8904705~rV26&(-58525725)~rV27&4105758~rV30&(-69690484)~rV31&(-4840426)~rV32&60905608~rV33&(-4105758)~rV34)
def F423 (z:wb9):=holds (coords z) jDs
def R424:=q (k 0xa76141ad540&(-1257436)~rV4&70585824~rV5&(-9914113948)~rV6&39117969~rV7&(-50)~rV11&(-1019641)~rV15&(-9652359)~rV18&(-12163137)~rV22&19304117~rV23&(-19813251)~rV25&10969374~rV26&(-69390859)~rV27&2335810~rV30&(-80652459)~rV31&(-30323473)~rV32&47251074~rV33&(-2335810)~rV34&(-664315)~rV36)
def F424 (z:wb9):=holds (coords z) R424
def FB0:=q (k 0xcd489a00000&(-6563435)~rV4&102462799~rV5&(-9916703549)~rV6&45628496~rV7&(-15565055)~rV11&(-14152344)~rV18&(-26906982)~rV22&2646507~rV23&(-18946441)~rV25&13453466~rV26&(-37692921)~rV27&(-1622633)~rV30&(-146106668)~rV31&(-48041644)~rV32&94501058~rV33&1622633~rV34)
def F425 (z:wb9):=holds (coords z) FB0
def jLn:=q (k 0)
def F426 (z:wb9):=holds (coords z) jLn
def qID:=q (k 0xd18ef2e1e80&(-773739)~rV4&85830724~rV5&(-85600248)~rV6&50057619~rV7&100000000~rV11&(-498445)~rV13&(-342736)~rV15&(-9397917)~rV18&(-16977271)~rV22&(-114329033)~rV23&(-31261785)~rV25&13705829~rV26&183690452~rV27&7428029~rV28&(-50744401)~rV31&(-16934062)~rV32&100000000~rV33&(-29044)~rV36)
def F427 (z:wb9):=holds (coords z) qID
def qxS:=q (k 0)
def F428 (z:wb9):=holds (coords z) qxS
def qVj:=q (k 0)
def xrX (z:wb9):=holds (coords z) qVj
def zS3:=q (k 0xd8328cfcf00&(-2242107)~rV4&90891784~rV5&(-90734408)~rV6&50039344~rV7&3114286~rV11&(-1274517)~rV15&(-12351628)~rV18&(-16149184)~rV22&(-14715499)~rV23&(-25336088)~rV25&12522192~rV26&(-8427282)~rV27&(-100000000)~rV31&(-4547970)~rV32&100000000~rV33&(-847497)~rV36)
def VY2 (z:wb9):=holds (coords z) zS3
def jU3:=q (k 0xd8992100000&(-6917188)~rV4&107911030~rV5&(-107251086)~rV6&50164986~rV7&(-14595552)~rV18&(-28554940)~rV22&29026118~rV23&(-20973882)~rV25&14194977~rV26&(-93221095)~rV27&(-5768749)~rV28&(-100000000)~rV31&(-65275436)~rV32&100000000~rV33)
def F431 (z:wb9):=holds (coords z) jU3
def xrL:=q (k 0xd9775800000&(-7051567)~rV4&107072946~rV5&(-107833762)~rV6&49607333~rV7&17~rV11&(-14246628)~rV18&(-28567431)~rV22&11893287~rV23&(-21519003)~rV25&14251864~rV26&(-59557441)~rV27&(-404926)~rV30&(-57895058)~rV31&(-63722333)~rV32&100000000~rV33&404926~rV34)
def xRj (z:wb9):=holds (coords z) xrL
def qGV:=q (k 0xd9775800000&(-7051567)~rV4&107072946~rV5&(-107023910)~rV6&50012259~rV7&17~rV11&(-14246628)~rV18&(-28567431)~rV22&11893287~rV23&(-21519003)~rV25&14251864~rV26&(-59557441)~rV27&404926~rV28&(-57895058)~rV31&(-63722333)~rV32&100000000~rV33)
def F433 (z:wb9):=holds (coords z) qGV
def FHJ:=q (k 0)
def F434 (z:wb9):=holds (coords z) FHJ
def qa1:=q (k 0)
def F435 (z:wb9):=holds (coords z) qa1
def R436:=q (k 0)
def F436 (z:wb9):=holds (coords z) R436
def XdO:=q (k 0xdc032600000&(-7984447)~rV4&107840518~rV5&(-107015070)~rV6&50206362~rV7&(-69014319)~rV11&(-14295171)~rV18&(-29043814)~rV22&(-27673460)~rV23&(-21616020)~rV25&14418726~rV26&19312174~rV27&(-14393139)~rV28&(-100000000)~rV31&(-206362)~rV32&100000000~rV33)
def F437 (z:wb9):=holds (coords z) XdO
def ViY:=q (k 0xdc032600000&(-7984447)~rV4&107840518~rV5&(-107015070)~rV6&50206362~rV7&(-69014319)~rV11&(-14295171)~rV18&(-29043814)~rV22&(-27673460)~rV23&(-21616020)~rV25&14418726~rV26&19312174~rV27&14393139~rV30&(-100000000)~rV31&(-206362)~rV32&100000000~rV33&(-14393139)~rV34)
def VKy (z:wb9):=holds (coords z) ViY
def qzc:=q (k 0)
def F439 (z:wb9):=holds (coords z) qzc
def qHh:=q (k 0)
def F440 (z:wb9):=holds (coords z) qHh
def qoL:=q (k 0xddb5eeefa00&(-2227281)~rV4&89712281~rV5&(-86979633)~rV6&50683162~rV7&(-100000000)~rV11&(-229560)~rV13&(-860433)~rV15&(-11753651)~rV18&(-15521817)~rV22&23443004~rV23&(-27175860)~rV25&14529962~rV26&(-88591830)~rV27&3255101~rV30&(-100000000)~rV31&(-7812228)~rV32&100000000~rV33&(-3255101)~rV34&(-14576)~rV36)
def qAp (z:wb9):=holds (coords z) qoL
def R442:=q (k 0)
def F442 (z:wb9):=holds (coords z) R442
def XlR:=q (k 0)
def F443 (z:wb9):=holds (coords z) XlR
def xCZ:=q (k 0xe7712f0c800&(-3327377)~rV4&99952771~rV5&(-82889555)~rV6&54265804~rV7&83084900~rV11&(-1178834)~rV15&(-12737130)~rV18&(-20212707)~rV22&25321910~rV23&(-28791544)~rV25&(-34832495)~rV26&(-44602869)~rV27&(-100000000)~rV31&(-152350)~rV32&100000000~rV33)
def F444 (z:wb9):=holds (coords z) xCZ
def xWz:=q (k 0)
def F445 (z:wb9):=holds (coords z) xWz
def Fkm:=q (k 0)
def F446 (z:wb9):=holds (coords z) Fkm
def R447:=q (k 0)
def F447 (z:wb9):=holds (coords z) R447
def xIL:=q (k 20240098394112&(-9472589)~rV4&145669930~rV5&(-9880493874)~rV6&64850070~rV7&(-50)~rV11&(-19663499)~rV18&(-38604974)~rV22&(-19120679)~rV23&(-28410960)~rV25&19302462~rV26&(-9472064)~rV27&(-2887888)~rV30&(-83707998)~rV31&(-72780253)~rV32&135474716~rV33&2887888~rV34)
def Xed (z:wb9):=holds (coords z) xIL
def Fbn:=q (k 0)
def F449 (z:wb9):=holds (coords z) Fbn
def FfT:=q (k 20585873670144&(-10067052)~rV4&147228879~rV5&(-9876512453)~rV6&66895690~rV7&(-50)~rV11&(-19750934)~rV18&(-39264488)~rV22&(-19263173)~rV23&(-28960655)~rV25&19632219~rV26&(-10066528)~rV27&(-1566833)~rV30&(-162612507)~rV31&(-76298920)~rV32&84725426~rV33&1566833~rV34)
def F450 (z:wb9):=holds (coords z) FfT
def R451:=q (k 0)
def F451 (z:wb9):=holds (coords z) R451
def R452:=q (k 0)
def F452 (z:wb9):=holds (coords z) R452
def jkv:=q (k 21508159884736&(-11495864)~rV4&123435216~rV5&(-9835838076)~rV6&71899285~rV7&(-70042072)~rV11&(-995798)~rV15&(-19878101)~rV18&(-11779729)~rV22&39755601~rV23&(-32143083)~rV25&17524245~rV26&(-129178530)~rV27&(-51536180)~rV31&(-94734527)~rV32&143797368~rV33&(-1903317)~rV36)
def F453 (z:wb9):=holds (coords z) jkv
def FdL:=q (k 22738324675264&(-12954346)~rV4&128447325~rV5&(-118128049)~rV6&77580069~rV7&(-50)~rV11&(-719683)~rV15&(-17763149)~rV18&(-15340958)~rV22&(-16756207)~rV23&(-42053771)~rV25&21684858~rV26&(-30226215)~rV27&(-100000360)~rV31&(-350)~rV32&93793538~rV33)
def F454 (z:wb9):=holds (coords z) FdL
def Fy5:=q (k 22961654333440&(-11188665)~rV4&164407449~rV5&(-9862433133)~rV6&74583365~rV7&(-50)~rV11&(-22103863)~rV18&(-43795930)~rV22&(-21452933)~rV23&(-32196067)~rV25&21897940~rV26&(-11188141)~rV27&(-1820428)~rV30&(-167421866)~rV31&(-83703824)~rV32&82177633~rV33&1820428~rV34)
def F455 (z:wb9):=holds (coords z) Fy5
def qAX:=q (k 23540816002480&(-6356848)~rV4&146969343~rV5&(-7468639)~rV6&84875176~rV7&5498372~rV11&(-783638)~rV13&(-638099)~rV15&(-22897759)~rV18&(-16298649)~rV22&45681726~rV23&(-39079658)~rV25&19757952~rV26&(-150201062)~rV27&(-100000000)~rV31&(-62094167)~rV32&100000000~rV33&(-1683161)~rV36)
def F456 (z:wb9):=holds (coords z) qAX
def Vaz:=q (k 0)
def F457 (z:wb9):=holds (coords z) Vaz
def jkQ:=q (k 0)
def F458 (z:wb9):=holds (coords z) jkQ
def R459:=q (k 24505572677056&(-972922)~rV0&(-1812613)~rV1&(-1812613)~rV2&(-3368318)~rV4&112413723~rV5&235904427~rV6&77838662~rV7&(-100000000)~rV11&(-1672202)~rV13&(-666658)~rV15&(-9837538)~rV18&(-14899985)~rV22&19671764~rV23&(-58163586)~rV25&23370153~rV26&(-120877267)~rV27&(-90249074)~rV31&(-82105056)~rV32&95804925~rV33)
def F459 (z:wb9):=holds (coords z) R459
def R460:=q (k 0)
def F460 (z:wb9):=holds (coords z) R460
def VqJ:=q (k 0)
def F461 (z:wb9):=holds (coords z) VqJ
def jEG:=q (k 0)
def F462 (z:wb9):=holds (coords z) jEG
def zNO:=q (k 0)
def Fgz (z:wb9):=holds (coords z) zNO
def R464:=q (k 0)
def F464 (z:wb9):=holds (coords z) R464
def zRZ:=q (k 25729142732896&(-1117124)~rV4&146846976~rV5&180569920~rV6&87968000~rV7&(-315178)~rV13&(-1130510)~rV15&(-17961592)~rV18&(-22955792)~rV22&35923184~rV23&(-52044816)~rV25&24537169~rV26&(-148428353)~rV27&(-112423104)~rV31&(-112423104)~rV32&106441280~rV33)
def FZb (z:wb9):=holds (coords z) zRZ
def FNV:=q (k 0)
def F466 (z:wb9):=holds (coords z) FNV
def Fqz:=q (k 0)
def F467 (z:wb9):=holds (coords z) Fqz
def FYe:=q (k 0)
def F468 (z:wb9):=holds (coords z) FYe
def Vgf:=q (k 0)
def XiM (z:wb9):=holds (coords z) Vgf
def R470:=q (k 0)
def F470 (z:wb9):=holds (coords z) R470
def R471:=q (k 0)
def F471 (z:wb9):=holds (coords z) R471
def R472:=q (k 0)
def F472 (z:wb9):=holds (coords z) R472
def VRj:=q (k 27017687859200&(-1562330)~rV1&(-17161766)~rV4&175650736~rV5&(-231938144)~rV6&85928148~rV7&(-200000000)~rV11&(-19090096)~rV18&(-51542396)~rV22&30550324~rV23&(-47747956)~rV25&25766075~rV26&(-134614679)~rV27&(-115895158)~rV31&(-7609374)~rV32&171835802~rV33)
def F473 (z:wb9):=holds (coords z) VRj
def FOn:=q (k 0)
def F474 (z:wb9):=holds (coords z) FOn
def R475:=q (k 27188361477120&(-200000000)~rV4&155931384~rV5&(-191824984)~rV6&91026600~rV7&(-200000000)~rV11&(-1816268)~rV15&(-20084534)~rV18&(-24735716)~rV22&40161378~rV23&(-50857532)~rV25&25924495~rV26&(-157104783)~rV27&(-8977246)~rV28&(-200000000)~rV31&(-115391936)~rV32&181822532~rV33&(-23092)~rV36)
def F475 (z:wb9):=holds (coords z) R475
def Vpz:=q (k 0)
def F476 (z:wb9):=holds (coords z) Vpz
def R477:=q (k 0)
def F477 (z:wb9):=holds (coords z) R477
def Ve9:=q (k 27910320616448&(-200000000)~rV4&169620642~rV5&(-196144570)~rV6&93369018~rV7&(-200000000)~rV11&(-2207968)~rV15&(-23004024)~rV18&(-30243576)~rV22&45934060~rV23&(-47360970)~rV25&(-73383133)~rV26&(-65845957)~rV27&(-9208260)~rV28&(-200000000)~rV31&(-118361356)~rV32&185504888~rV33&(-1923228)~rV36)
def F478 (z:wb9):=holds (coords z) Ve9
def xum:=q (k 0)
def F479 (z:wb9):=holds (coords z) xum
def qUD:=q (k 28623038085184&(-25222512)~rV4&165101428~rV5&(-163808292)~rV6&100323284~rV7&(-2150474)~rV15&(-26621254)~rV18&(-11535636)~rV22&53230962~rV23&(-47080776)~rV25&20810901~rV26&(-174353601)~rV27&(-80820)~rV28&(-200000000)~rV31&(-16315594)~rV32&200000000~rV33)
def F480 (z:wb9):=holds (coords z) qUD
def xM0:=q (k 28623038085184&(-25222512)~rV4&165101428~rV5&(-163808292)~rV6&100323284~rV7&(-2150474)~rV15&(-26621254)~rV18&(-11535636)~rV22&53230962~rV23&(-47080776)~rV25&20810901~rV26&(-174353601)~rV27&80820~rV30&(-200000000)~rV31&(-16315594)~rV32&200000000~rV33&(-80820)~rV34)
def F481 (z:wb9):=holds (coords z) xM0
def jcO:=q (k 0)
def F482 (z:wb9):=holds (coords z) jcO
def xUs:=q (k 0)
def F483 (z:wb9):=holds (coords z) xUs
def R484:=q (k 0)
def F484 (z:wb9):=holds (coords z) R484
def R485:=q (k 29083114144896&(-764132)~rV1&(-1764932)~rV4&173136340~rV5&225819472~rV6&100211082~rV7&(-1614560)~rV15&(-21792847)~rV18&(-29339564)~rV22&(-24293250)~rV23&(-56625388)~rV25&27631824~rV26&(-35670712)~rV27&(-125956142)~rV31&(-211082)~rV32&200000000~rV33)
def F485 (z:wb9):=holds (coords z) R485
def jHN:=q (k 0)
def F486 (z:wb9):=holds (coords z) jHN
def jjP:=q (k 29295751204864&(-1573420)~rV4&175770862~rV5&(-174841190)~rV6&100232418~rV7&61715440~rV11&(-1870608)~rV15&(-22950753)~rV18&(-29636938)~rV22&45669088~rV23&(-54330912)~rV25&(-72067035)~rV26&(-73602053)~rV27&(-116210)~rV28&(-200000000)~rV31&(-929674)~rV32&200000000~rV33)
def F487 (z:wb9):=holds (coords z) jjP
def R488:=q (k 0)
def F488 (z:wb9):=holds (coords z) R488
def R489:=q (k 0)
def F489 (z:wb9):=holds (coords z) R489
def Fce:=q (k 0)
def F490 (z:wb9):=holds (coords z) Fce
def R491:=q (k 0)
def F491 (z:wb9):=holds (coords z) R491
def R492:=q (k 0)
def F492 (z:wb9):=holds (coords z) R492
def xZl:=q (k 29494294268032&(-2856521)~rV1&(-24585123)~rV4&106356301~rV5&223162511~rV6&93643697~rV7&28057121~rV11&(-1401116)~rV15&(-7251639)~rV18&1790674~rV22&14469216~rV23&(-79140419)~rV25&28127440~rV26&(-136206291)~rV27&(-100000000)~rV31&(-85231226)~rV32&100000000~rV33)
def jXU (z:wb9):=holds (coords z) xZl
def R494:=q (k 29520783076160&(-2031914)~rV4&173245150~rV5&(-172407270)~rV6&100209470~rV7&200000000~rV11&(-27117085)~rV18&(-18801510)~rV22&54024700~rV23&(-45975300)~rV25&27245696~rV26&(-181270396)~rV27&(-6807778)~rV28&(-97394272)~rV29&(-200000000)~rV31&(-130760898)~rV32&200000000~rV33&(-1821040)~rV36)
def F494 (z:wb9):=holds (coords z) R494
def R495:=q (k 0)
def F495 (z:wb9):=holds (coords z) R495
def qTs:=q (k 0)
def F496 (z:wb9):=holds (coords z) qTs
def VAn:=q (k 0)
def F497 (z:wb9):=holds (coords z) VAn
def R498:=q (k 0)
def F498 (z:wb9):=holds (coords z) R498
def qyQ:=q (k 0)
def F499 (z:wb9):=holds (coords z) qyQ
def qzt:=q (k 29601800041472&(-16476322)~rV4&164575264~rV5&(-164431440)~rV6&100035956~rV7&33718892~rV11&(-951308)~rV15&(-23039903)~rV18&(-18459502)~rV22&12360912~rV23&(-53956150)~rV25&28229190~rV26&(-106907164)~rV27&(-200000000)~rV31&(-35956)~rV32&200000000~rV33)
def F500 (z:wb9):=holds (coords z) qzt
def R501:=q (k 0)
def F501 (z:wb9):=holds (coords z) R501
def jwn:=q (k 29650112569152&(-2830936)~rV4&174121430~rV5&(-174081302)~rV6&100010032~rV7&26176582~rV11&(-2316984)~rV13&(-443558)~rV15&(-22264995)~rV18&(-29581408)~rV22&(-41428948)~rV23&(-55480042)~rV25&28276516~rV26&(-898662)~rV27&662~rV28&(-200000000)~rV31&(-127493482)~rV32&200000000~rV33&(-11998)~rV36)
def F502 (z:wb9):=holds (coords z) jwn
def Fyw:=q (k 0)
def F503 (z:wb9):=holds (coords z) Fyw
def zTj:=q (k 0)
def F504 (z:wb9):=holds (coords z) zTj
def xsq:=q (k 0)
def F505 (z:wb9):=holds (coords z) xsq
def jvM:=q (k 0)
def Fm7 (z:wb9):=holds (coords z) jvM
def qHP:=q (k 29713757517504&(-13992940)~rV4&170765158~rV5&(-170677382)~rV6&100021944~rV7&(-1322608)~rV13&(-648522)~rV15&(-27346407)~rV18&(-16050400)~rV22&(-14365002)~rV23&(-45329130)~rV25&24303496~rV26&(-40902622)~rV27&(-224092)~rV28&(-175037884)~rV31&(-47525910)~rV32&200000000~rV33&(-924842)~rV36)
def F507 (z:wb9):=holds (coords z) qHP
def R508:=q (k 0)
def F508 (z:wb9):=holds (coords z) R508
def qwq:=q (k 29716882705920&(-16995284)~rV4&163200866~rV5&(-163169106)~rV6&100007940~rV7&(-955766)~rV15&(-22886218)~rV18&(-17420490)~rV22&45764496~rV23&(-54235504)~rV25&28339581~rV26&(-174104077)~rV27&(-3970)~rV28&(-200000000)~rV31&(-130987684)~rV32&200000000~rV33&(-75584)~rV36)
def F509 (z:wb9):=holds (coords z) qwq
def qKn:=q (k 29716882705920&(-16995284)~rV4&163200866~rV5&(-163169106)~rV6&100007940~rV7&(-955766)~rV15&(-22886218)~rV18&(-17420490)~rV22&45764496~rV23&(-54235504)~rV25&28339581~rV26&(-174104077)~rV27&3970~rV30&(-200000000)~rV31&(-130987684)~rV32&200000000~rV33&(-3970)~rV34&(-75584)~rV36)
def xfK (z:wb9):=holds (coords z) qKn
def qoK:=q (k 29740060207104&(-28519558)~rV4&163123502~rV5&(-160444654)~rV6&100669712~rV7&14754884~rV11&(-2372006)~rV15&(-25312481)~rV18&(-11828828)~rV22&50535668~rV23&(-50044750)~rV25&21015478~rV26&(-172131564)~rV27&(-200000000)~rV31&(-89294)~rV32&200000000~rV33)
def F511 (z:wb9):=holds (coords z) qoK
def qnD:=q (k 0)
def F512 (z:wb9):=holds (coords z) qnD
def FTK:=q (k 0)
def F513 (z:wb9):=holds (coords z) FTK
def jO4:=q (k 0)
def F514 (z:wb9):=holds (coords z) jO4
def xRs:=q (k 0)
def FeQ (z:wb9):=holds (coords z) xRs
def qqM:=q (k 0)
def F516 (z:wb9):=holds (coords z) qqM
def R517:=q (k 0)
def F517 (z:wb9):=holds (coords z) R517
def qpb:=q (k 0)
def F518 (z:wb9):=holds (coords z) qpb
def qf5:=q (k 0)
def F519 (z:wb9):=holds (coords z) qf5
def VC9:=q (k 0)
def F520 (z:wb9):=holds (coords z) VC9
def xHl:=q (k 0)
def F521 (z:wb9):=holds (coords z) xHl
def R522:=q (k 0)
def F522 (z:wb9):=holds (coords z) R522
def qtZ:=q (k 0)
def Fgt (z:wb9):=holds (coords z) qtZ
def xaH:=q (k 0)
def F524 (z:wb9):=holds (coords z) xaH
def R525:=q (k 0)
def F525 (z:wb9):=holds (coords z) R525
def qkP:=q (k 29801789403136&(-80610356)~rV4&180910746~rV5&(-180910322)~rV6&100000106~rV7&(-1292804)~rV15&(-22356241)~rV18&(-36198158)~rV22&44712376~rV23&(-55287624)~rV25&28421029~rV26&(-173133405)~rV27&(-200000000)~rV31&(-130978390)~rV32&200000000~rV33&(-3003134)~rV36)
def F526 (z:wb9):=holds (coords z) qkP
def VyF:=q (k 0)
def F527 (z:wb9):=holds (coords z) VyF
def zTQ:=q (k 29815087947776&(-4344002)~rV4&181399490~rV5&(-180465378)~rV6&100233528~rV7&(-2480788)~rV15&(-24724354)~rV18&(-31717254)~rV22&49420686~rV23&(-50784820)~rV25&11369261~rV26&(-160995453)~rV27&(-200000000)~rV31&(-131263826)~rV32&200000000~rV33&(-1871902)~rV36)
def F528 (z:wb9):=holds (coords z) zTQ
def XaR:=q (k 0)
def F529 (z:wb9):=holds (coords z) XaR
def XjI:=q (k 0)
def F530 (z:wb9):=holds (coords z) XjI
def xnw:=q (k 0)
def F531 (z:wb9):=holds (coords z) xnw
def R532:=q (k 0)
def F532 (z:wb9):=holds (coords z) R532
def R533:=q (k 0)
def F533 (z:wb9):=holds (coords z) R533
def jAq:=q (k 0)
def F534 (z:wb9):=holds (coords z) jAq
def qQE:=q (k 0)
def F535 (z:wb9):=holds (coords z) qQE
def xKf:=q (k 0)
def F536 (z:wb9):=holds (coords z) xKf
def R537:=q (k 0)
def F537 (z:wb9):=holds (coords z) R537
def jJN:=q (k 0)
def F538 (z:wb9):=holds (coords z) jJN
def Ffq:=q (k 0)
def F539 (z:wb9):=holds (coords z) Ffq
def qxw:=q (k 29866381402112&(-22373330)~rV4&163866282~rV5&(-163770202)~rV6&100024020~rV7&(-1933210)~rV13&(-533616)~rV15&(-25641287)~rV18&(-12559688)~rV22&51234534~rV23&(-48741446)~rV25&(-71518510)~rV26&(-79692004)~rV27&(-200000000)~rV31&(-127530626)~rV32&200000000~rV33&(-74762)~rV36)
def F540 (z:wb9):=holds (coords z) qxw
def FIv:=q (k 0)
def F541 (z:wb9):=holds (coords z) FIv
def FbV:=q (k 0)
def Fgn (z:wb9):=holds (coords z) FbV
def xVL:=q (k 0)
def F543 (z:wb9):=holds (coords z) xVL
def xAC:=q (k 0)
def jph (z:wb9):=holds (coords z) xAC
def qxb:=q (k 29904964591616&(-17410410)~rV4&163463536~rV5&(-162336232)~rV6&100281826~rV7&(-967082)~rV15&(-22894090)~rV18&(-17393530)~rV22&45459384~rV23&(-54493646)~rV25&28516983~rV26&(-173929397)~rV27&(-200000000)~rV31&(-131322884)~rV32&200000000~rV33)
def F545 (z:wb9):=holds (coords z) qxb
def VhB:=q (k 0)
def F546 (z:wb9):=holds (coords z) VhB
def R547:=q (k 0)
def F547 (z:wb9):=holds (coords z) R547
def Fui:=q (k 29938597515136&(-4380662)~rV4&176471768~rV5&(-176471496)~rV6&100000068~rV7&(-337042)~rV15&(-24449033)~rV18&(-27573634)~rV22&(-28484554)~rV23&(-51102002)~rV25&28551636~rV26&(-22684530)~rV27&(-200000000)~rV31&(-127500088)~rV32&200000000~rV33&(-3369740)~rV36)
def F548 (z:wb9):=holds (coords z) Fui
def qgJ:=q (k 29950568875520&(-22731002)~rV4&163219084~rV5&(-162583684)~rV6&100158850~rV7&(-1951364)~rV13&(-541068)~rV15&(-25338800)~rV18&(-12382634)~rV22&20103832~rV23&(-49481250)~rV25&22691323~rV26&(-112380237)~rV27&(-200000000)~rV31&(-131172506)~rV32&200000000~rV33)
def F549 (z:wb9):=holds (coords z) qgJ
def FEr:=q (k 29973065760768&(-14475038)~rV4&214621664~rV5&(-214256688)~rV6&100091244~rV7&(-28635045)~rV18&(-57260330)~rV22&(-28465330)~rV23&(-42821154)~rV25&28584543~rV26&(-14475037)~rV27&(-7184560)~rV28&(-200000000)~rV31&(-127082548)~rV32&200000000~rV33)
def F550 (z:wb9):=holds (coords z) FEr
def zWh:=q (k 30000779624448&(-8092540)~rV4&184157054~rV5&(-183858990)~rV6&100074516~rV7&(-200000000)~rV11&(-1730578)~rV15&(-23236759)~rV18&(-37609020)~rV22&44908702~rV23&(-53600998)~rV25&25609653~rV26&(-169028055)~rV27&(-200000000)~rV31&(-1694910)~rV32&200000000~rV33&(-1569452)~rV36)
def F551 (z:wb9):=holds (coords z) zWh
def R552:=q (k 0)
def F552 (z:wb9):=holds (coords z) R552
def zMd:=q (k 0)
def F553 (z:wb9):=holds (coords z) zMd
def xVf:=q (k 0)
def F554 (z:wb9):=holds (coords z) xVf
def R555:=q (k 0)
def F555 (z:wb9):=holds (coords z) R555
def qs5:=q (k 0)
def VJy (z:wb9):=holds (coords z) qs5
def qox:=q (k 30044338520064&(-7741506)~rV4&181783724~rV5&(-181773340)~rV6&100002596~rV7&(-199999258)~rV11&(-1237310)~rV15&(-22540872)~rV18&(-36699384)~rV22&45081002~rV23&(-54920852)~rV25&28652149~rV26&(-173735005)~rV27&(-9268)~rV28&(-200000000)~rV31&(-127502620)~rV32&200000000~rV33&(-3158844)~rV36)
def xNt (z:wb9):=holds (coords z) qox
def qLa:=q (k 0)
def F558 (z:wb9):=holds (coords z) qLa
def R559:=q (k 0)
def F559 (z:wb9):=holds (coords z) R559
def zUj:=q (k 30163885727744&(-16212924)~rV4&168213148~rV5&(-159494628)~rV6&102179630~rV7&50924666~rV11&(-948074)~rV15&(-23430194)~rV18&(-19173130)~rV22&44317486~rV23&(-55319242)~rV25&28763743~rV26&(-172717957)~rV27&(-200000000)~rV31&(-51896)~rV32&200000000~rV33)
def F560 (z:wb9):=holds (coords z) zUj
def R561:=q (k 0)
def F561 (z:wb9):=holds (coords z) R561
def R562:=q (k 0)
def F562 (z:wb9):=holds (coords z) R562
def R563:=q (k 0)
def F563 (z:wb9):=holds (coords z) R563
def R564:=q (k 0)
def F564 (z:wb9):=holds (coords z) R564
def R565:=q (k 0)
def F565 (z:wb9):=holds (coords z) R565
def jgQ:=q (k 0)
def F566 (z:wb9):=holds (coords z) jgQ
def qr2:=q (k 0)
def F567 (z:wb9):=holds (coords z) qr2
def R568:=q (k 0)
def F568 (z:wb9):=holds (coords z) R568
def R569:=q (k 0)
def F569 (z:wb9):=holds (coords z) R569
def VRk:=q (k 0)
def F570 (z:wb9):=holds (coords z) VRk
def qxo:=q (k 30585998273024&(-6922946)~rV4&191898750~rV5&(-180806270)~rV6&102773120~rV7&(-198514400)~rV11&(-2109392)~rV15&(-25981963)~rV18&(-37161704)~rV22&50478326~rV23&(-50809194)~rV25&26816920~rV26&(-178582766)~rV27&(-200000000)~rV31&(-396160)~rV32&200000000~rV33&(-2601240)~rV36)
def F571 (z:wb9):=holds (coords z) qxo
def jCx:=q (k 0)
def F572 (z:wb9):=holds (coords z) jCx
def R573:=q (k 0)
def F573 (z:wb9):=holds (coords z) R573
def FL8:=q (k 30613657623424&(-14844700)~rV4&175883446~rV5&(-173407118)~rV6&100619082~rV7&(-182318300)~rV11&(-1322712)~rV15&(-28176309)~rV18&(-18911746)~rV22&56338052~rV23&(-44266464)~rV25&25183456~rV26&(-182126024)~rV27&28179532~rV30&(-200000000)~rV31&(-128534002)~rV32&200000000~rV33&(-28179532)~rV34&(-3014254)~rV36)
def F574 (z:wb9):=holds (coords z) FL8
def jc5:=q (k 30617756508416&(-16904262)~rV4&164627252~rV5&(-164596796)~rV6&100007614~rV7&(-197419968)~rV11&(-946950)~rV15&(-22356895)~rV18&(-19905848)~rV22&44706176~rV23&(-55293824)~rV25&29199211~rV26&(-173905387)~rV27&(-31145420)~rV28&(-200000000)~rV31&(-135980488)~rV32&200000000~rV33&(-7598)~rV36)
def F575 (z:wb9):=holds (coords z) jc5
def R576:=q (k 0)
def F576 (z:wb9):=holds (coords z) R576
def xwG:=q (k 30622748483584&(-15095274)~rV4&174392286~rV5&(-156721774)~rV6&104417628~rV7&81080266~rV11&(-916390)~rV15&(-23998673)~rV18&(-21977312)~rV22&47893400~rV23&(-56420282)~rV25&29198772~rV26&(-181405854)~rV27&(-51972)~rV28&(-200000000)~rV31&(-103944)~rV32&200000000~rV33&(-193496)~rV36)
def F577 (z:wb9):=holds (coords z) xwG
def R578:=q (k 0)
def F578 (z:wb9):=holds (coords z) R578
def R579:=q (k 0)
def F579 (z:wb9):=holds (coords z) R579
def R580:=q (k 31127762225664&(-1818184)~rV1&(-200000000)~rV4&144997854~rV5&(-144997262)~rV6&100000148~rV7&(-200000000)~rV11&(-1138342)~rV13&(-1990236)~rV15&(-12780727)~rV18&(-19436252)~rV22&25561156~rV23&(-74438694)~rV25&29684820~rV26&(-155245826)~rV27&(-130272922)~rV31&(-127545644)~rV32&122432000~rV33)
def F580 (z:wb9):=holds (coords z) R580
def R581:=q (k 0)
def F581 (z:wb9):=holds (coords z) R581
def XeI:=q (k 0)
def F582 (z:wb9):=holds (coords z) XeI
def VGM:=q (k 31474156830720&(-1819182)~rV1&(-10799012)~rV4&158363886~rV5&56002~rV6&100032000~rV7&(-132603204)~rV11&(-2087236)~rV15&(-13077904)~rV18&(-32176078)~rV22&26123808~rV23&(-73876192)~rV25&30015995~rV26&(-156139803)~rV27&(-130278728)~rV31&(-127551454)~rV32&122425818~rV33&(-3027662)~rV36)
def F583 (z:wb9):=holds (coords z) VGM
def R584:=q (k 0)
def F584 (z:wb9):=holds (coords z) R584
def qNu:=q (k 31690291006784&(-993372)~rV4&194951472~rV5&(-142025472)~rV6&113231500~rV7&(-1871640)~rV13&(-959712)~rV15&(-24954745)~rV18&(-31810482)~rV22&49081854~rV23&(-63322010)~rV25&30222181~rV26&(-191707899)~rV27&(-200000000)~rV31&(-81719972)~rV32&200000000~rV33)
def VoT (z:wb9):=holds (coords z) qNu
def jot:=q (k 0)
def Xl5 (z:wb9):=holds (coords z) jot
def jXB:=q (k 0)
def F587 (z:wb9):=holds (coords z) jXB
def qQV:=q (k 32721308254432&(-6428227)~rV4&206965270~rV5&41454878~rV6&112105037~rV7&31002930~rV11&(-1446670)~rV15&(-25938069)~rV18&(-42984095)~rV22&(-56855793)~rV23&(-60228899)~rV25&31175094~rV26&22307593~rV27&(-3850827)~rV28&(-100000000)~rV31&(-72391)~rV32&100000000~rV33&(-1925413)~rV36)
def F588 (z:wb9):=holds (coords z) qQV
def xqP:=q (k 32721308254432&(-6428227)~rV4&206965270~rV5&41454878~rV6&112105037~rV7&31002930~rV11&(-1446670)~rV15&(-25938069)~rV18&(-42984095)~rV22&(-56855793)~rV23&(-60228899)~rV25&31175094~rV26&22307593~rV27&3850827~rV30&(-100000000)~rV31&(-72391)~rV32&100000000~rV33&(-3850827)~rV34&(-1925413)~rV36)
def xHr (z:wb9):=holds (coords z) xqP
def R590:=q (k 33036010782720&(-2134556)~rV1&(-21482104)~rV4&212366744~rV5&208340652~rV6&104627286~rV7&(-200000000)~rV11&(-22346732)~rV18&(-63045994)~rV22&44658660~rV23&(-59933822)~rV25&31505595~rV26&(-180756737)~rV27&2166506~rV30&(-119583162)~rV31&(-110462950)~rV32&128891186~rV33&(-2166506)~rV34)
def F590 (z:wb9):=holds (coords z) R590
def R591:=q (k 0)
def F591 (z:wb9):=holds (coords z) R591
def VkW:=q (k 0)
def F592 (z:wb9):=holds (coords z) VkW
def R593:=q (k 33122898399232&(-6417822)~rV4&166785110~rV5&(-166526566)~rV6&100064636~rV7&200000000~rV11&(-587956)~rV15&(-25271515)~rV18&(-16177444)~rV22&50478394~rV23&(-49521606)~rV25&29634596~rV26&(-180112990)~rV27&(-3905366)~rV28&(-149017432)~rV29&(-200000000)~rV31&(-200000000)~rV32&200000000~rV33&(-176872)~rV36)
def F593 (z:wb9):=holds (coords z) R593
def R594:=q (k 33161740288000&(-17063686)~rV4&237817253~rV5&200011999~rV6&109460313~rV7&(-2000)~rV11&(-32549970)~rV18&(-63257000)~rV22&(-29464593)~rV23&(-44360373)~rV25&31625500~rV26&(-17056687)~rV27&10235403~rV30&(-201320523)~rV31&(-140648635)~rV32&145932044~rV33&(-10235403)~rV34)
def F594 (z:wb9):=holds (coords z) R594
def jjN:=q (k 33234428369472&(-8960379)~rV1&(-9528499)~rV4&100563586~rV5&412791810~rV6&100281793~rV7&(-100000000)~rV11&(-1391934)~rV13&(-1752984)~rV15&(-4864117)~rV18&9446441~rV22&9446441~rV23&(-90553559)~rV25&26968760~rV26&(-136415201)~rV27&33560411~rV30&(-100000000)~rV31&100000000~rV33&(-33560411)~rV34&(-2681967)~rV36)
def VJq (z:wb9):=holds (coords z) jjN
def qsp:=q (k 33836245549056&(-6084240)~rV4&222707082~rV5&(-138003358)~rV6&121131894~rV7&340~rV11&(-28678930)~rV18&(-44129254)~rV22&57181374~rV23&(-63862108)~rV25&32268757~rV26&(-210493613)~rV27&(-88074)~rV30&(-200000000)~rV31&(-101487114)~rV32&200000000~rV33&88074~rV34&(-6949554)~rV36)
def qIq (z:wb9):=holds (coords z) qsp
def qUp:=q (k 33836245549056&(-6084240)~rV4&222707082~rV5&(-137827210)~rV6&121219968~rV7&340~rV11&(-28678930)~rV18&(-44129254)~rV22&57181374~rV23&(-63862108)~rV25&32268757~rV26&(-210493613)~rV27&88074~rV28&(-200000000)~rV31&(-101487114)~rV32&200000000~rV33&(-6949554)~rV36)
def F597 (z:wb9):=holds (coords z) qUp
def R598:=q (k 0)
def F598 (z:wb9):=holds (coords z) R598
def R599:=q (k 34937003464192&(-9634348)~rV4&169030916~rV5&(-165738996)~rV6&100822980~rV7&200000000~rV11&(-39312)~rV15&(-25103369)~rV18&(-18001198)~rV22&50187374~rV23&(-50616242)~rV25&33317057~rV26&(-184308047)~rV27&(-200000000)~rV29&(-200000000)~rV31&(-143140864)~rV32&200000000~rV33)
def F599 (z:wb9):=holds (coords z) R599
def R600:=q (k 0)
def F600 (z:wb9):=holds (coords z) R600
def VZg:=q (k 0)
def F601 (z:wb9):=holds (coords z) VZg
def R602:=q (k 0)
def F602 (z:wb9):=holds (coords z) R602
def qtC:=q (k 35422675664896&(-16682508)~rV4&253978452~rV5&(-19790954512)~rV6&113051892~rV7&(-100)~rV11&(-33977441)~rV18&(-67563492)~rV22&(-4809970)~rV23&(-50505196)~rV25&33781696~rV26&(-74666952)~rV27&(-5408186)~rV30&(-278669590)~rV31&(-129322140)~rV32&201579856~rV33&5408186~rV34)
def Fgp (z:wb9):=holds (coords z) qtC
def R604:=q (k 0)
def F604 (z:wb9):=holds (coords z) R604
def xfS:=q (k 0)
def F605 (z:wb9):=holds (coords z) xfS
def R606:=q (k 0)
def F606 (z:wb9):=holds (coords z) R606
def Vzi:=q (k 38495086460160&(-1935930)~rV1&(-25200250)~rV4&173909456~rV5&(-77112984)~rV6&124199118~rV7&(-98086856)~rV11&(-1428202)~rV15&(-19142363)~rV18&(-11425612)~rV22&38263008~rV23&(-85914392)~rV25&36711238~rV26&(-199151646)~rV27&(-200000000)~rV31&(-200000000)~rV32&98108574~rV33&(-623830)~rV36)
def VX5 (z:wb9):=holds (coords z) Vzi
def R608:=q (k 0)
def F608 (z:wb9):=holds (coords z) R608
def FMZ:=q (k 39512507631104&(-1713834)~rV1&(-32439422)~rV4&184132380~rV5&(-74240988)~rV6&127472848~rV7&(-108096470)~rV11&(-2850182)~rV13&(-886534)~rV15&(-25358173)~rV18&(-5943186)~rV22&50635256~rV23&(-76756502)~rV25&29009346~rV26&(-207036360)~rV27&(-200000000)~rV31&(-200000000)~rV32&101322226~rV33&(-569930)~rV36)
def F609 (z:wb9):=holds (coords z) FMZ
def jDc:=q (k 0)
def F610 (z:wb9):=holds (coords z) jDc
def jMT:=q (k 39852789418752&(-13356907)~rV4&240321225~rV5&(-9683128337)~rV6&139298222~rV7&(-1309219)~rV15&(-37301965)~rV18&(-26419073)~rV22&74603890~rV23&(-64694292)~rV25&34052709~rV26&(-247954781)~rV27&(-143378272)~rV31&(-109703944)~rV32&269915584~rV33&(-4598336)~rV36)
def F611 (z:wb9):=holds (coords z) jMT
def FR0:=q (k 40194256100352&(-6524630)~rV4&244671392~rV5&(-19705305808)~rV6&134841396~rV7&(-171812734)~rV11&(-3262266)~rV15&(-33166563)~rV18&(-43496870)~rV22&66331924~rV23&(-68508270)~rV25&34589286~rV26&(-235761404)~rV27&(-300000900)~rV31&(-174447874)~rV32&269680390~rV33&(-2718554)~rV36)
def F612 (z:wb9):=holds (coords z) FR0
def xsL:=q (k 40194952050688&(-6524630)~rV4&244671392~rV5&(-19705305808)~rV6&134841396~rV7&(-171812734)~rV11&(-3262266)~rV15&(-33166563)~rV18&(-43496870)~rV22&66331924~rV23&(-68508270)~rV25&34589286~rV26&(-235761404)~rV27&(-300000900)~rV31&(-174447874)~rV32&269680390~rV33&(-2718554)~rV36)
def jnm (z:wb9):=holds (coords z) xsL
def qKZ:=q (k 40196343951360&(-6524630)~rV4&244671392~rV5&(-19705305808)~rV6&134841396~rV7&(-171812734)~rV11&(-3262266)~rV15&(-33166563)~rV18&(-43496870)~rV22&66331924~rV23&(-68508270)~rV25&34589286~rV26&(-235761404)~rV27&(-300000900)~rV31&(-174447874)~rV32&269680390~rV33&(-2718554)~rV36)
def F614 (z:wb9):=holds (coords z) qKZ
def R615:=q (k 40282296350976&(-1607886)~rV0&(-2951756)~rV1&(-2951756)~rV2&(-6751646)~rV4&180382796~rV5&386034112~rV6&126795002~rV7&(-200000000)~rV11&(-2956054)~rV15&(-14539117)~rV18&(-24509560)~rV22&29077128~rV23&(-97716768)~rV25&38415897~rV26&(-194286921)~rV27&(-144956524)~rV31&(-133784516)~rV32&156059038~rV33)
def F615 (z:wb9):=holds (coords z) R615
def R616:=q (k 0)
def F616 (z:wb9):=holds (coords z) R616
def R617:=q (k 0)
def F617 (z:wb9):=holds (coords z) R617
def R618:=q (k 0)
def F618 (z:wb9):=holds (coords z) R618
def VGK:=q (k 0)
def F619 (z:wb9):=holds (coords z) VGK
def R620:=q (k 0)
def F620 (z:wb9):=holds (coords z) R620
def R621:=q (k 42764114360000&(-1540198)~rV0&(-3126310)~rV1&(-3126310)~rV2&(-7963802)~rV4&202046786~rV5&399999998~rV6&134018158~rV7&(-200000000)~rV11&(-2524842)~rV13&(-1114428)~rV15&(-20125319)~rV18&(-27777990)~rV22&40242950~rV23&(-93767520)~rV25&40782866~rV26&(-215036286)~rV27&(-158187438)~rV31&(-141118230)~rV32&164968102~rV33)
def F621 (z:wb9):=holds (coords z) R621
def XhK:=q (k 42970000654336&(-4188402)~rV1&(-28850904)~rV4&273526290~rV5&282102930~rV6&138564322~rV7&200000000~rV11&(-25758401)~rV18&(-83445166)~rV22&50030408~rV23&(-87047520)~rV25&40979386~rV26&(-228087722)~rV27&3066230~rV30&(-200000000)~rV31&(-1486394)~rV32&200000000~rV33&(-3066230)~rV34)
def F622 (z:wb9):=holds (coords z) XhK
def zRS:=q (k 43313861641728&(-17195780)~rV4&239722066~rV5&(-82289586)~rV6&139358120~rV7&(-1596292)~rV13&(-478366)~rV15&(-37788357)~rV18&(-24787232)~rV22&(-14194586)~rV23&(-63781406)~rV25&34869990~rV26&(-70262224)~rV27&(-363948)~rV28&(-200000000)~rV31&(-179080186)~rV32&200000000~rV33&(-2470460)~rV36)
def FxV (z:wb9):=holds (coords z) zRS
def jf2:=q (k 0)
def F624 (z:wb9):=holds (coords z) jf2
def xZX:=q (k 43537711236608&(-41811146)~rV4&228944520~rV5&(-19658712184)~rV6&142558084~rV7&(-255316128)~rV11&(-3344884)~rV15&(-35639446)~rV18&(-15107544)~rV22&71277690~rV23&(-71279192)~rV25&31485855~rV26&(-245320427)~rV27&28294050~rV30&(-86386934)~rV31&(-188794666)~rV32&285113764~rV33&(-28294050)~rV34)
def F625 (z:wb9):=holds (coords z) xZX
def FO4:=q (k 0)
def F626 (z:wb9):=holds (coords z) FO4
def R627:=q (k 0)
def F627 (z:wb9):=holds (coords z) R627
def R628:=q (k 0)
def F628 (z:wb9):=holds (coords z) R628
def zUg:=q (k 45611751943360&(-5398380)~rV4&286316438~rV5&(-265677886)~rV6&155160138~rV7&(-100)~rV11&(-4285250)~rV15&(-40168130)~rV18&(-50820040)~rV22&(-37972160)~rV23&(-74823878)~rV25&43498681~rV26&(-42378239)~rV27&(-200000720)~rV31&(-700)~rV32&187587076~rV33&(-330186)~rV36)
def F629 (z:wb9):=holds (coords z) zUg
def FFw:=q (k 45667469657408&(-2624406)~rV1&(-13704390)~rV4&230276320~rV5&290967352~rV6&144248734~rV7&(-3157754)~rV15&(-20540448)~rV18&(-44946690)~rV22&(-33351224)~rV23&(-103167838)~rV25&43551839~rV26&(-80017229)~rV27&(-200000000)~rV31&(-200000000)~rV32&174568870~rV33)
def F630 (z:wb9):=holds (coords z) FFw
def qVt:=q (k 45732090317312&(-40355984)~rV4&258599896~rV5&(-237961344)~rV6&155160138~rV7&(-101835748)~rV11&(-3232480)~rV15&(-42022439)~rV18&(-19394880)~rV22&84043678~rV23&(-71115260)~rV25&33915932~rV26&(-273118548)~rV27&(-200000720)~rV31&(-700)~rV32&187587076~rV33)
def jUT (z:wb9):=holds (coords z) qVt
def R632:=q (k 0)
def F632 (z:wb9):=holds (coords z) R632
def jIe:=q (k 0)
def F633 (z:wb9):=holds (coords z) jIe
def R634:=q (k 0)
def F634 (z:wb9):=holds (coords z) R634
def R635:=q (k 0)
def F635 (z:wb9):=holds (coords z) R635
def Vu9:=q (k 0)
def F636 (z:wb9):=holds (coords z) Vu9
def FWU:=q (k 47182263284480&(-4556346)~rV1&(-9928556)~rV4&205801666~rV5&349775306~rV6&147883120~rV7&(-200000000)~rV11&(-6436318)~rV15&(-13954377)~rV18&(-30009792)~rV22&27803534~rV23&(-119974366)~rV25&35188116~rV26&(-210769550)~rV27&(-200000000)~rV31&(-182522540)~rV32&186436184~rV33&(-2343702)~rV36)
def F637 (z:wb9):=holds (coords z) FWU
def R638:=q (k 47205129912320&(-2744010)~rV1&(-29462474)~rV4&304794258~rV5&(-101112058)~rV6&150920550~rV7&(-141178784)~rV11&(-31855513)~rV18&(-90162682)~rV22&57048460~rV23&(-87209524)~rV25&45018320~rV26&(-246324764)~rV27&(-200000000)~rV31&(-200000000)~rV32&200000000~rV33)
def F638 (z:wb9):=holds (coords z) R638
def XfP:=q (k 0)
def F639 (z:wb9):=holds (coords z) XfP
def zPQ:=q (k 48154836915776&(-2413900)~rV4&292766880~rV5&(-31609848)~rV6&165289258~rV7&(-2555454)~rV15&(-39222822)~rV18&(-49031978)~rV22&(-38344526)~rV23&(-86843614)~rV25&45923875~rV26&(-56078437)~rV27&(-200000000)~rV31&(-72642)~rV32&200000000~rV33)
def FJd (z:wb9):=holds (coords z) zPQ
def jBO:=q (k 48702233193856&(-3698770)~rV1&(-16871782)~rV4&232623500~rV5&370834576~rV6&153526398~rV7&(-200000000)~rV11&(-3580484)~rV15&(-16082723)~rV18&(-46931656)~rV22&32064280~rV23&(-121360952)~rV25&46446052~rV26&(-231935564)~rV27&(-187975824)~rV31&(-156351572)~rV32&189381488~rV33&(-4360200)~rV36)
def F641 (z:wb9):=holds (coords z) jBO
def R642:=q (k 48857166092416&(-1543876)~rV0&(-3770462)~rV1&(-3770462)~rV2&(-2488932)~rV4&236866884~rV5&501478768~rV6&162537978~rV7&(-2391862)~rV13&(-1896220)~rV15&(-22684834)~rV18&(-28959238)~rV22&45362002~rV23&(-117168310)~rV25&46593621~rV26&(-254485935)~rV27&(-181100648)~rV31&(-172104044)~rV32&200000000~rV33)
def F642 (z:wb9):=holds (coords z) R642
def Fgv:=q (k 0)
def F643 (z:wb9):=holds (coords z) Fgv
def R644:=q (k 49414349361152&(-1949896)~rV0&(-3640958)~rV1&(-3640958)~rV2&(-7198130)~rV4&222419612~rV5&476060408~rV6&156393378~rV7&(-200000000)~rV11&(-3706500)~rV15&(-18321558)~rV18&(-29383118)~rV22&36635212~rV23&(-119750262)~rV25&47124833~rV26&(-240145519)~rV27&(-178805084)~rV31&(-165007254)~rV32&192489230~rV33)
def F644 (z:wb9):=holds (coords z) R644
def R645:=q (k 0)
def F645 (z:wb9):=holds (coords z) R645
def R646:=q (k 0)
def F646 (z:wb9):=holds (coords z) R646
def VWH:=q (k 49534907808768&(-32239914)~rV4&282795434~rV5&447881666~rV6&165705130~rV7&(-200000000)~rV11&(-2891030)~rV15&(-44093359)~rV18&(-28903586)~rV22&39520060~rV23&(-77518412)~rV25&37939188~rV26&(-194497720)~rV27&17173352~rV30&(-200000000)~rV31&(-200000000)~rV32&200000000~rV33&(-17173352)~rV34&(-2565742)~rV36)
def F647 (z:wb9):=holds (coords z) VWH
def R648:=q (k 0)
def F648 (z:wb9):=holds (coords z) R648
def Vjf:=q (k 0)
def F649 (z:wb9):=holds (coords z) Vjf
def jqd:=q (k 49766173027328&(-6658064)~rV1&(-200000000)~rV4&173267114~rV5&416350982~rV6&152453294~rV7&200000000~rV11&(-4826790)~rV15&2466063~rV18&(-25745946)~rV22&(-5005644)~rV23&(-157385420)~rV25&(-52541086)~rV26&(-94833046)~rV27&(-196781200)~rV31&(-18797922)~rV32&200000000~rV33&(-3863052)~rV36)
def F650 (z:wb9):=holds (coords z) jqd
def R651:=q (k 49857704505472&(-1951978)~rV0&(-3774576)~rV1&(-3774576)~rV2&(-4153402)~rV4&231621384~rV5&491272356~rV6&162548638~rV7&(-3220422)~rV13&(-1596198)~rV15&(-20074279)~rV18&(-28924188)~rV22&40143070~rV23&(-122400080)~rV25&47547635~rV26&(-250233855)~rV27&(-194170020)~rV31&(-171943564)~rV32&200000000~rV33)
def F651 (z:wb9):=holds (coords z) R651
def R652:=q (k 50104799657472&(-2938016)~rV1&(-4806460)~rV4&234230208~rV5&9237496~rV6&160866926~rV7&(-198119452)~rV11&(-1581424)~rV13&(-3297522)~rV15&(-20887467)~rV18&(-31588348)~rV22&41772142~rV23&(-119091992)~rV25&47782222~rV26&(-250418498)~rV27&(-200000000)~rV31&(-200000000)~rV32&198122244~rV33)
def F652 (z:wb9):=holds (coords z) R652
def R653:=q (k 50392257263616&(-2477334)~rV1&(-57003162)~rV4&223583080~rV5&30387752~rV6&163492708~rV7&200000000~rV11&(-4662376)~rV15&(-30045186)~rV18&60033960~rV23&(-103402336)~rV25&(-51947695)~rV26&(-171522561)~rV27&(-200000000)~rV31&(-200000000)~rV32&200000000~rV33&(-1405754)~rV36)
def F653 (z:wb9):=holds (coords z) R653
def R654:=q (k 50577483446272&(-1452)~rV0&(-3802778)~rV1&(-3802778)~rV2&(-3020558)~rV4&230034102~rV5&479467342~rV6&162436678~rV7&(-5124040)~rV13&(-1515514)~rV15&(-21492168)~rV18&(-24613088)~rV22&42980174~rV23&(-119452342)~rV25&40007239~rV26&(-245419929)~rV27&(-192474942)~rV31&(-170427546)~rV32&200000000~rV33&(-26534)~rV36)
def F654 (z:wb9):=holds (coords z) R654
def VRo:=q (k 0)
def F655 (z:wb9):=holds (coords z) VRo
def jnd:=q (k 50689560314880&(-4476548)~rV1&(-92583502)~rV4&229924000~rV5&396185088~rV6&159882918~rV7&780~rV11&(-6041606)~rV15&(-17036912)~rV18&(-35967258)~rV22&34006432~rV23&(-125809094)~rV25&(-51659899)~rV26&(-142162059)~rV27&(-185646320)~rV31&(-134519452)~rV32&200000000~rV33&(-4857062)~rV36)
def F656 (z:wb9):=holds (coords z) jnd
def R657:=q (k 0)
def F657 (z:wb9):=holds (coords z) R657
def joT:=q (k 0)
def F658 (z:wb9):=holds (coords z) joT
def xvg:=q (k 50819245277184&(-25410558)~rV4&365300436~rV5&(-94294816)~rV6&166959450~rV7&(-187642608)~rV11&(-49894753)~rV18&(-96967570)~rV22&16651804~rV23&(-68753854)~rV25&48465009~rV26&(-150522471)~rV27&(-1583910)~rV30&(-200000000)~rV31&(-66306410)~rV32&200000000~rV33&1583910~rV34)
def jlJ (z:wb9):=holds (coords z) xvg
def qT3:=q (k 50819245277184&(-25410558)~rV4&365300436~rV5&(-91126996)~rV6&168543360~rV7&(-187642608)~rV11&(-49894753)~rV18&(-96967570)~rV22&16651804~rV23&(-68753854)~rV25&48465009~rV26&(-150522471)~rV27&1583910~rV28&(-200000000)~rV31&(-66306410)~rV32&200000000~rV33)
def F660 (z:wb9):=holds (coords z) qT3
def Fyt:=q (k 0)
def F661 (z:wb9):=holds (coords z) Fyt
def VUh:=q (k 0)
def F662 (z:wb9):=holds (coords z) VUh
def R663:=q (k 50917750979840&(-24128)~rV0&(-3818300)~rV1&(-3818300)~rV2&(-4369550)~rV4&236786852~rV5&466627456~rV6&162391030~rV7&(-199978558)~rV11&(-5336776)~rV13&(-418384)~rV15&(-24014053)~rV18&(-26367716)~rV22&48006662~rV23&(-114362924)~rV25&39293163~rV26&(-249669411)~rV27&(-199199320)~rV31&(-169629540)~rV32&200000000~rV33&(-2425102)~rV36)
def F663 (z:wb9):=holds (coords z) R663
def VNH:=q (k 0)
def F664 (z:wb9):=holds (coords z) VNH
def R665:=q (k 50965497739008&(-2291464)~rV0&(-3837264)~rV1&(-3837264)~rV2&(-5980814)~rV4&228908326~rV5&461093978~rV6&162327030~rV7&(-199981040)~rV11&(-4044326)~rV13&(-964266)~rV15&(-19416398)~rV18&(-27748500)~rV22&38813836~rV23&(-123494234)~rV25&48603649~rV26&(-249725555)~rV27&(-191244834)~rV31&(-168631316)~rV32&200000000~rV33)
def F665 (z:wb9):=holds (coords z) R665
def XeD:=q (k 0)
def F666 (z:wb9):=holds (coords z) XeD
def R667:=q (k 0)
def F667 (z:wb9):=holds (coords z) R667
def R668:=q (k 0)
def F668 (z:wb9):=holds (coords z) R668
def R669:=q (k 0)
def F669 (z:wb9):=holds (coords z) R669
def R670:=q (k 0)
def F670 (z:wb9):=holds (coords z) R670
def VsH:=q (k 51412896579584&(-27532258)~rV4&368658932~rV5&(-93845716)~rV6&168703304~rV7&35962772~rV11&(-50924470)~rV18&(-98106688)~rV22&(-266854364)~rV23&(-66854364)~rV25&49031159~rV26&417823205~rV27&(-3930380)~rV28&(-200000000)~rV31&(-54732632)~rV32&200000000~rV33)
def F671 (z:wb9):=holds (coords z) VsH
def jMy:=q (k 51412896579584&(-27532258)~rV4&368658932~rV5&(-93845716)~rV6&168703304~rV7&35962772~rV11&(-50924470)~rV18&(-98106688)~rV22&(-266854364)~rV23&(-66854364)~rV25&49031159~rV26&417823205~rV27&3930380~rV30&(-200000000)~rV31&(-54732632)~rV32&200000000~rV33&(-3930380)~rV34)
def jLz (z:wb9):=holds (coords z) jMy
def R673:=q (k 0)
def F673 (z:wb9):=holds (coords z) R673
def Fie:=q (k 51472975364096&(-4544750)~rV1&(-15253980)~rV4&236469440~rV5&404912444~rV6&163729500~rV7&19799466~rV11&(-3612848)~rV15&(-13366494)~rV18&(-46006952)~rV22&26629614~rV23&(-136996512)~rV25&49040625~rV26&(-239296365)~rV27&(-200000000)~rV31&(-182888056)~rV32&200000000~rV33&(-6372314)~rV36)
def F674 (z:wb9):=holds (coords z) Fie
def R675:=q (k 0)
def F675 (z:wb9):=holds (coords z) R675
def R676:=q (k 0)
def F676 (z:wb9):=holds (coords z) R676
def R677:=q (k 52001980364032&(-2592022)~rV0&(-4882420)~rV1&(-4882420)~rV2&(-7352838)~rV4&222478286~rV5&542361894~rV6&166661904~rV7&200840~rV11&(-5265176)~rV13&(-328484)~rV15&(-15409841)~rV18&(-24996700)~rV22&30618840~rV23&(-135842222)~rV25&49592040~rV26&(-246671942)~rV27&(-200000000)~rV31&(-195818512)~rV32&200000000~rV33&(-85336)~rV36)
def F677 (z:wb9):=holds (coords z) R677
def R678:=q (k 0)
def F678 (z:wb9):=holds (coords z) R678
def Xmr:=q (k 52038635608064&(-51258722)~rV4&282441150~rV5&481286450~rV6&175394126~rV7&(-4206064)~rV15&(-43867111)~rV18&(-19312802)~rV22&87627136~rV23&(-87659904)~rV25&(-50376588)~rV26&(-212537588)~rV27&15642182~rV30&(-200000000)~rV31&(-200000000)~rV32&200000000~rV33&(-15642182)~rV34)
def F679 (z:wb9):=holds (coords z) Xmr
def FE0:=q (k 0)
def F680 (z:wb9):=holds (coords z) FE0
def R681:=q (k 0)
def F681 (z:wb9):=holds (coords z) R681
def FN9:=q (k 0)
def F682 (z:wb9):=holds (coords z) FN9
def R683:=q (k 0)
def F683 (z:wb9):=holds (coords z) R683
def R684:=q (k 0)
def F684 (z:wb9):=holds (coords z) R684
def R685:=q (k 0)
def F685 (z:wb9):=holds (coords z) R685
def R686:=q (k 0)
def F686 (z:wb9):=holds (coords z) R686
def R687:=q (k 52912504374016&(-7266)~rV0&(-4241136)~rV1&(-4241136)~rV2&(-4676078)~rV4&232308974~rV5&478051570~rV6&167285818~rV7&(-200000000)~rV11&(-4133016)~rV13&(-2374386)~rV15&(-19725387)~rV18&(-25572382)~rV22&39429956~rV23&(-127835044)~rV25&49178884~rV26&(-255873840)~rV27&(-200000000)~rV31&(-179452650)~rV32&199615610~rV33&(-135070)~rV36)
def F687 (z:wb9):=holds (coords z) R687
def R688:=q (k 53380044029952&(-17494622)~rV1&(-66053222)~rV4&182295756~rV5&(-118641136)~rV6&92025340~rV7&115871476~rV11&30099015~rV18&(-102691816)~rV22&(-157506216)~rV23&(-200000000)~rV25&50907177~rV26&64105255~rV27&(-47776630)~rV30&(-200000000)~rV31&(-200000000)~rV32&23930494~rV33&47776630~rV34)
def F688 (z:wb9):=holds (coords z) R688
def FE5:=q (k 53456260409088&(-5277040)~rV1&(-15122288)~rV4&228550532~rV5&424021644~rV6&167061770~rV7&(-200000000)~rV11&(-4428536)~rV15&(-10427584)~rV18&(-40633594)~rV22&20684356~rV23&(-146206602)~rV25&50924345~rV26&(-238499659)~rV27&(-200000000)~rV31&(-112844566)~rV32&200000000~rV33&(-4271068)~rV36)
def F689 (z:wb9):=holds (coords z) FE5
def R690:=q (k 0)
def F690 (z:wb9):=holds (coords z) R690
def R691:=q (k 0)
def F691 (z:wb9):=holds (coords z) R691
def R692:=q (k 0)
def F692 (z:wb9):=holds (coords z) R692
def Vq6:=q (k 0)
def F693 (z:wb9):=holds (coords z) Vq6
def jxg:=q (k 0)
def F694 (z:wb9):=holds (coords z) jxg
def Vm5:=q (k 56242701598720&(-8274958)~rV4&356302022~rV5&44101194~rV6&200100804~rV7&4393268~rV11&(-2247036)~rV15&(-43324651)~rV18&(-69551916)~rV22&86548498~rV23&(-113451502)~rV25&53589968~rV26&(-340138466)~rV27&12781068~rV30&(-200000000)~rV31&(-156201218)~rV32&200000000~rV33&(-12781068)~rV34&(-6135480)~rV36)
def F695 (z:wb9):=holds (coords z) Vm5
def jhr:=q (k 56341945724416&(-7123074)~rV1&(-14238014)~rV4&201921316~rV5&465544352~rV6&172127104~rV7&1210~rV11&(-5361118)~rV15&105967~rV18&(-30006146)~rV22&(-206273426)~rV23&(-172339038)~rV25&53730772~rV26&186477042~rV27&(-200000000)~rV31&(-145317000)~rV32&200000000~rV33&(-3963196)~rV36)
def F696 (z:wb9):=holds (coords z) jhr
def R697:=q (k 0)
def F697 (z:wb9):=holds (coords z) R697
def xdq:=q (k 0)
def F698 (z:wb9):=holds (coords z) xdq
def R699:=q (k 0)
def F699 (z:wb9):=holds (coords z) R699
def qXr:=q (k 57887578652672&(-29356922)~rV4&410956624~rV5&355062040~rV6&191510666~rV7&(-4000)~rV11&(-54511082)~rV18&(-110423794)~rV22&(-54175738)~rV23&(-82488502)~rV25&55205897~rV26&(-29342923)~rV27&9252852~rV30&(-326436920)~rV31&(-243190358)~rV32&382609862~rV33&(-9252852)~rV34)
def VXa (z:wb9):=holds (coords z) qXr
def R701:=q (k 0)
def F701 (z:wb9):=holds (coords z) R701
def R702:=q (k 0)
def F702 (z:wb9):=holds (coords z) R702
def xBG:=q (k 58822430294016&(-25037080)~rV4&432404396~rV5&(-234990060)~rV6&199354084~rV7&(-175634312)~rV11&(-60427665)~rV18&(-112194982)~rV22&120854130~rV23&(-78498754)~rV25&56097441~rV26&(-376304455)~rV27&19205618~rV30&(-314878674)~rV31&(-57416400)~rV32&370272688~rV33&(-19205618)~rV34)
def VKq (z:wb9):=holds (coords z) xBG
def XfJ:=q (k 0)
def F704 (z:wb9):=holds (coords z) XfJ
def FVb:=q (k 0)
def F705 (z:wb9):=holds (coords z) FVb
def Xkm:=q (k 0)
def F706 (z:wb9):=holds (coords z) Xkm
def qLh:=q (k 61608365554560&(-9991474)~rV4&378521216~rV5&(-9547793600)~rV6&207681904~rV7&(-83547741)~rV11&(-5351479)~rV15&(-51101298)~rV18&(-68636716)~rV22&30395878~rV23&(-105479308)~rV25&53498674~rV26&(-219769738)~rV27&(-298262753)~rV31&(-109817879)~rV32&415363707~rV33&(-3481622)~rV36)
def F707 (z:wb9):=holds (coords z) qLh
def FRr:=q (k 61718694379520&(-9253780)~rV1&(-5646562)~rV4&188443856~rV5&164119320~rV6&188140794~rV7&200000000~rV11&(-7712690)~rV13&(-2038080)~rV15&5929603~rV18&(-12162268)~rV22&(-12465332)~rV23&(-200000000)~rV25&(-41161065)~rV26&(-133908271)~rV27&(-200000000)~rV31&(-200000000)~rV32&200000000~rV33)
def F708 (z:wb9):=holds (coords z) FRr
def FnU:=q (k 0)
def F709 (z:wb9):=holds (coords z) FnU
def R710:=q (k 0)
def F710 (z:wb9):=holds (coords z) R710
def jBU:=q (k 63651477658112&(-8258960)~rV1&(-60143198)~rV4&204920840~rV5&551606416~rV6&195079162~rV7&(-199784816)~rV11&(-5354902)~rV13&(-1299382)~rV15&(-16607649)~rV18&23373620~rV22&33000114~rV23&(-161863864)~rV25&44314048~rV26&(-272178140)~rV27&(-200000000)~rV31&(-173672632)~rV32&200000000~rV33&(-4498784)~rV36)
def F711 (z:wb9):=holds (coords z) jBU
def R712:=q (k 64740265033728&(-34621322)~rV4&463464248~rV5&(-19614085888)~rV6&212344590~rV7&(-182231782)~rV11&(-63818651)~rV18&(-123482356)~rV22&64856288~rV23&(-84707288)~rV25&61741128~rV26&(-276160992)~rV27&3692930~rV30&(-484953408)~rV31&(-242455998)~rV32&307791112~rV33&(-3692930)~rV34)
def F712 (z:wb9):=holds (coords z) R712
def R713:=q (k 64740265033728&(-34621322)~rV4&463464248~rV5&(-19614085888)~rV6&212344590~rV7&(-182231782)~rV11&(-63818651)~rV18&(-123482356)~rV22&64856288~rV23&(-84707288)~rV25&61741128~rV26&(-276160992)~rV27&3692930~rV30&(-368015828)~rV31&(-242455998)~rV32&307791112~rV33&(-3692930)~rV34)
def F713 (z:wb9):=holds (coords z) R713
def zqY:=q (k 65314208467200&(-3773191)~rV4&379701515~rV5&(-9487436447)~rV6&223066267~rV7&(-4312376)~rV15&(-47304308)~rV18&(-62026632)~rV22&94608576~rV23&(-128457651)~rV25&62288111~rV26&(-379962914)~rV27&(-313270656)~rV31&(-195836407)~rV32&445689955~rV33&(-234907)~rV36)
def zHG (z:wb9):=holds (coords z) zqY
def znW:=q (k 65494264805024&(-6050555)~rV4&389612015~rV5&304876873~rV6&223622222~rV7&(-50)~rV11&(-4323844)~rV15&(-50000100)~rV18&(-65989593)~rV22&99999600~rV23&(-123622022)~rV25&62460097~rV26&(-386081319)~rV27&3424552~rV30&(-576214657)~rV31&(-288103274)~rV32&272386279~rV33&(-3424552)~rV34&(-3025253)~rV36)
def Fd5 (z:wb9):=holds (coords z) znW
def qpn:=q (k 69007423007120&(-23916583)~rV4&400161264~rV5&281381868~rV6&220385783~rV7&(-260995235)~rV11&(-5417335)~rV15&(-50000100)~rV18&(-79775281)~rV22&99999600~rV23&(-120385583)~rV25&65810559~rV26&(-386195342)~rV27&(-462809532)~rV31&(-179775701)~rV32&368229252~rV33&(-3130016)~rV36)
def Vb7 (z:wb9):=holds (coords z) qpn
def R717:=q (k 69906651639264&(-22169212)~rV4&429588010~rV5&724513418~rV6&230376646~rV7&127205538~rV11&(-3923170)~rV15&(-54526217)~rV18&(-90158930)~rV22&(-272170896)~rV23&(-121324212)~rV25&66298449~rV26&356719131~rV27&61756664~rV30&(-200000000)~rV31&(-200000000)~rV32&200000000~rV33&(-61756664)~rV34)
def F717 (z:wb9):=holds (coords z) R717
def zSs:=q (k 73267719000320&(-41654698)~rV4&399333032~rV5&(-16529656)~rV6&245701344~rV7&(-163323506)~rV11&(-2314144)~rV15&(-54133908)~rV18&(-45363872)~rV22&108266618~rV23&(-137433528)~rV25&69873161~rV26&(-423839925)~rV27&(-627027748)~rV31&(-313514214)~rV32&491400292~rV33)
def jsV (z:wb9):=holds (coords z) zSs
def xBk:=q (k 0)
def F719 (z:wb9):=holds (coords z) xBk
def R720:=q (k 0)
def F720 (z:wb9):=holds (coords z) R720
def VZC:=q (k 75167770345472&(-36098116)~rV4&536382414~rV5&(-79533782222)~rV6&250650548~rV7&(-214293762)~rV11&(-71175335)~rV18&(-143381196)~rV22&142349470~rV23&(-108299878)~rV25&71685572~rV26&(-464684390)~rV27&21570136~rV30&(-649938314)~rV31&(-324944316)~rV32&501298696~rV33&(-21570136)~rV34)
def F721 (z:wb9):=holds (coords z) VZC
def R722:=q (k 0)
def F722 (z:wb9):=holds (coords z) R722
def R723:=q (k 77035534125312&(-9128316)~rV1&(-9128316)~rV2&(-41839288)~rV4&264647736~rV5&882410836~rV6&234401472~rV7&(-200000000)~rV11&(-3142788)~rV13&(-1569006)~rV15&(-17200736)~rV18&4155208~rV22&(-84330884)~rV23&(-200000000)~rV25&58333033~rV26&(-89671265)~rV27&(-200000000)~rV31&(-200000000)~rV32&200000000~rV33&(-5924560)~rV36)
def F723 (z:wb9):=holds (coords z) R723
def qAU:=q (k 77912992876672&(-80530575)~rV4&415573988~rV5&521055240~rV6&260527620~rV7&(-153679288)~rV11&(-6442446)~rV15&(-65131905)~rV18&(-24782558)~rV22&130263810~rV23&(-130263810)~rV25&54974623~rV26&(-445766053)~rV27&(-155046368)~rV31&(-155046368)~rV32&521055240~rV33)
def F724 (z:wb9):=holds (coords z) qAU
def R725:=q (k 0)
def F725 (z:wb9):=holds (coords z) R725
def R726:=q (k 0)
def F726 (z:wb9):=holds (coords z) R726
def qeu:=q (k 80695690603200&(-44960744)~rV4&476149390~rV5&229355738~rV6&276376282~rV7&117342490~rV11&(-4043098)~rV13&(-1405542)~rV15&(-75149413)~rV18&(-49474282)~rV22&(-157018810)~rV23&(-126077456)~rV25&64147175~rV26&123812989~rV27&(-200000000)~rV31&(-226892)~rV32&200000000~rV33)
def xh4 (z:wb9):=holds (coords z) qeu
def wmG:=q (k 83079357236768&(-8424277)~rV4&474187296~rV5&634379104~rV6&277141600~rV7&(-279983424)~rV11&(-5512186)~rV15&(-58915841)~rV18&(-79214014)~rV22&117831682~rV23&(-159309918)~rV25&79230197~rV26&(-474203479)~rV27&(-197045696)~rV31&(-197045696)~rV32&554283200~rV33)
def qp1 (z:wb9):=holds (coords z) wmG
def R729:=q (k 0)
def F729 (z:wb9):=holds (coords z) R729
def zt2:=q (k 86136593580032&(-17771506)~rV4&527807232~rV5&582045696~rV6&291022848~rV7&(-194779904)~rV11&(-4123494)~rV15&(-65975904)~rV18&(-104832576)~rV22&131951808~rV23&(-159071040)~rV25&82146257~rV26&(-505120913)~rV27&(-236784384)~rV31&(-36377856)~rV32&582045696~rV33&(-7464150)~rV36)
def jCW (z:wb9):=holds (coords z) zt2
def zML:=q (k 86814570682816&(-3177542)~rV4&531460010~rV5&(-19321022370)~rV6&302609410~rV7&(-7867302)~rV15&(-71572176)~rV18&(-85706248)~rV22&143144272~rV23&(-159465058)~rV25&80844331~rV26&(-526597933)~rV27&(-302609770)~rV31&(-239918552)~rV32&605218618~rV33&(-2727632)~rV36)
def F731 (z:wb9):=holds (coords z) zML
def Fay:=q (k 87509736357888&(-41635942)~rV4&626069764~rV5&(-19457315324)~rV6&292188610~rV7&(-212085398)~rV11&(-83484739)~rV18&(-166911676)~rV22&146534294~rV23&(-125219132)~rV25&83455788~rV26&(-501743508)~rV27&15738126~rV30&(-418396952)~rV31&(-269493570)~rV32&499859522~rV33&(-15738126)~rV34)
def F732 (z:wb9):=holds (coords z) Fay
def VHK:=q (k 0)
def F733 (z:wb9):=holds (coords z) VHK
def R734:=q (k 89174145019648&(-5835646)~rV1&(-37665050)~rV4&418340644~rV5&700389854~rV6&286871864~rV7&(-5000)~rV11&(-3834217)~rV13&(-1446332)~rV15&(-57056400)~rV18&(-17355980)~rV22&114096800~rV23&(-172759064)~rV25&73537542~rV26&(-474490206)~rV27&(-358362232)~rV31&(-250819430)~rV32&349537901~rV33&(-11847343)~rV36)
def F734 (z:wb9):=holds (coords z) R734
def R735:=q (k 90979112929024&(-5903619)~rV1&(-87258919)~rV4&394074207~rV5&733288889~rV6&290610391~rV7&(-354089061)~rV11&(-7235551)~rV15&(-51731908)~rV18&103447816~rV23&(-187146575)~rV25&65056340~rV26&(-459098547)~rV27&(-343962956)~rV31&(-255621738)~rV32&354081061~rV33&(-6370938)~rV36)
def F735 (z:wb9):=holds (coords z) R735
def jK2:=q (k 91358741135360&(-4844332)~rV1&(-55043546)~rV4&596050744~rV5&524706596~rV6&293463780~rV7&(-440870868)~rV11&(-64166961)~rV18&(-174253042)~rV22&123486962~rV23&(-165129858)~rV25&87126485~rV26&(-499230267)~rV27&3350502~rV30&(-461023584)~rV31&(-377412778)~rV32&355883836~rV33&(-3350502)~rV34)
def VM4 (z:wb9):=holds (coords z) jK2
def zs5:=q (k 93059219274240&(-11945624)~rV4&543555220~rV5&(-19338198500)~rV6&283815356~rV7&(-3926302)~rV15&(-64174731)~rV18&(-96342754)~rV22&58254088~rV23&(-190513542)~rV25&88747073~rV26&(-395768791)~rV27&(-35047648)~rV30&(-392526698)~rV31&(-317266936)~rV32&434844040~rV33&35047648~rV34&(-3708716)~rV36)
def XkY (z:wb9):=holds (coords z) zs5
def zuD:=q (k 93060366758912&(-11945624)~rV4&543555220~rV5&(-19338198500)~rV6&283815356~rV7&(-3926302)~rV15&(-64174731)~rV18&(-96342754)~rV22&58254088~rV23&(-190513542)~rV25&88747073~rV26&(-395768791)~rV27&(-35047648)~rV30&(-392526698)~rV31&(-317266936)~rV32&434844040~rV33&35047648~rV34&(-3708716)~rV36)
def jZB (z:wb9):=holds (coords z) zuD
def zE1:=q (k 93062661728256&(-11945624)~rV4&543555220~rV5&(-19338198500)~rV6&283815356~rV7&(-3926302)~rV15&(-64174731)~rV18&(-96342754)~rV22&58254088~rV23&(-190513542)~rV25&88747073~rV26&(-395768791)~rV27&(-35047648)~rV30&(-392526698)~rV31&(-317266936)~rV32&434844040~rV33&35047648~rV34&(-3708716)~rV36)
def qCP (z:wb9):=holds (coords z) zE1
def qLs:=q (k 93067251666944&(-11945624)~rV4&543555220~rV5&(-19338198500)~rV6&283815356~rV7&(-3926302)~rV15&(-64174731)~rV18&(-96342754)~rV22&58254088~rV23&(-190513542)~rV25&88747073~rV26&(-395768791)~rV27&(-35047648)~rV30&(-392526698)~rV31&(-317266936)~rV32&434844040~rV33&35047648~rV34&(-3708716)~rV36)
def F740 (z:wb9):=holds (coords z) qLs
def qNq:=q (k 93076431544320&(-11945624)~rV4&543555220~rV5&(-19338198500)~rV6&283815356~rV7&(-3926302)~rV15&(-64174731)~rV18&(-96342754)~rV22&58254088~rV23&(-190513542)~rV25&88747073~rV26&(-395768791)~rV27&(-35047648)~rV30&(-392526698)~rV31&(-317266936)~rV32&434844040~rV33&35047648~rV34&(-3708716)~rV36)
def F741 (z:wb9):=holds (coords z) qNq
def R742:=q (k 98226011111424&(-4969618)~rV1&(-55833914)~rV4&651325240~rV5&585345532~rV6&319643426~rV7&(-100)~rV11&(-71949313)~rV18&(-187783188)~rV22&142725286~rV23&(-175744800)~rV25&93675624~rV26&(-554870996)~rV27&5726508~rV30&(-483115766)~rV31&(-410578548)~rV32&388128750~rV33&(-5726508)~rV34)
def F742 (z:wb9):=holds (coords z) R742
def qUw:=q (k 0x5d670a672900&(-18893500)~rV4&623801024~rV5&(-19298309100)~rV6&311900532~rV7&(-5612598)~rV15&(-70963007)~rV18&(-131029580)~rV22&45694104~rV23&(-208919416)~rV25&97939382~rV26&(-398247006)~rV27&(-38944898)~rV30&(-436661034)~rV31&(-348431480)~rV32&499040684~rV33&38944898~rV34&(-8409468)~rV36)
def F743 (z:wb9):=holds (coords z) qUw
def qHb:=q (k 0x5d67182e5200&(-18893500)~rV4&623801024~rV5&(-19298309100)~rV6&311900532~rV7&(-5612598)~rV15&(-70963007)~rV18&(-131029580)~rV22&45694104~rV23&(-208919416)~rV25&97939382~rV26&(-398247006)~rV27&(-38944898)~rV30&(-436661034)~rV31&(-348431480)~rV32&499040684~rV33&38944898~rV34&(-8409468)~rV36)
def F744 (z:wb9):=holds (coords z) qHb
def xbv:=q (k 0x5d6733bca400&(-18893500)~rV4&623801024~rV5&(-19298309100)~rV6&311900532~rV7&(-5612598)~rV15&(-70963007)~rV18&(-131029580)~rV22&45694104~rV23&(-208919416)~rV25&97939382~rV26&(-398247006)~rV27&(-38944898)~rV30&(-436661034)~rV31&(-348431480)~rV32&499040684~rV33&38944898~rV34&(-8409468)~rV36)
def F745 (z:wb9):=holds (coords z) xbv
def xhx:=q (k 0x5d676ad94800&(-18893500)~rV4&623801024~rV5&(-19298309100)~rV6&311900532~rV7&(-5612598)~rV15&(-70963007)~rV18&(-131029580)~rV22&45694104~rV23&(-208919416)~rV25&97939382~rV26&(-398247006)~rV27&(-38944898)~rV30&(-436661034)~rV31&(-348431480)~rV32&499040684~rV33&38944898~rV34&(-8409468)~rV36)
def Fs1 (z:wb9):=holds (coords z) xhx
def xba:=q (k 0x5d67d9129000&(-18893500)~rV4&623801024~rV5&(-19298309100)~rV6&311900532~rV7&(-5612598)~rV15&(-70963007)~rV18&(-131029580)~rV22&45694104~rV23&(-208919416)~rV25&97939382~rV26&(-398247006)~rV27&(-38944898)~rV30&(-436661034)~rV31&(-348431480)~rV32&499040684~rV33&38944898~rV34&(-8409468)~rV36)
def F747 (z:wb9):=holds (coords z) xba
def R748:=q (k 0)
def F748 (z:wb9):=holds (coords z) R748
def jtv:=q (k 0x5f6998809c00&(-14884354)~rV4&647705310~rV5&710283274~rV6&355145636~rV7&(-10000)~rV11&(-9182144)~rV15&(-88521965)~rV18&(-115515744)~rV22&(-89861170)~rV23&(-178101706)~rV25&100046353~rV26&(-98425719)~rV27&(-454551454)~rV31&(-6000)~rV32&429681500~rV33&(-5600672)~rV36)
def F749 (z:wb9):=holds (coords z) jtv
def wtC:=q (k 0x63dd7b31d680&(-892332)~rV4&645249454~rV5&(-19122998998)~rV6&380565014~rV7&(-7457888)~rV15&(-83831344)~rV18&(-97021752)~rV22&167661408~rV23&(-212902326)~rV25&104715543~rV26&(-652940685)~rV27&(-529371002)~rV31&(-331368938)~rV32&730048498~rV33&(-338472)~rV36)
def qkD (z:wb9):=holds (coords z) wtC
def qEE:=q (k 0x6e80b343bd80&(-20202650)~rV4&734836776~rV5&(-19168145148)~rV6&367418408~rV7&(-6586586)~rV15&(-82544294)~rV18&(-153820782)~rV22&55944176~rV23&(-250838818)~rV25&115870343~rV26&(-478597513)~rV27&(-48508998)~rV30&(-637819062)~rV31&(-409760252)~rV32&643986098~rV33&48508998~rV34&(-9452718)~rV36)
def F751 (z:wb9):=holds (coords z) qEE
def qAl:=q (k 0x6f657bfcaa80&(-121836730)~rV4&660603726~rV5&(-18999148502)~rV6&415363806~rV7&(-9735088)~rV15&(-98924652)~rV18&(-47390616)~rV22&109088400~rV23&(-217514502)~rV25&87601715~rV26&(-523293017)~rV27&(-413666598)~rV31&(-219635758)~rV32&830727414~rV33)
def VMn (z:wb9):=holds (coords z) qAl
def xRT:=q (k 0x6fd64b0c6000&(-124147200)~rV4&662095408~rV5&(-19000640184)~rV6&415363806~rV7&(-20799642)~rV11&(-10037986)~rV15&(-101417763)~rV18&(-43896076)~rV22&(-21792762)~rV23&(-212528280)~rV25&87145600~rV26&(-256088356)~rV27&(-329391420)~rV31&(-219635758)~rV32&830727414~rV33)
def F753 (z:wb9):=holds (coords z) xRT
def jpb:=q (k 0x6fd8783a9200&(-70779220)~rV4&676242664~rV5&(-19014787440)~rV6&415363806~rV7&(-55007318)~rV11&(-3992380)~rV15&(-93639859)~rV18&(-73599140)~rV22&(-34374560)~rV23&(-228084088)~rV25&117275996~rV26&(-276610964)~rV27&(-445105120)~rV31&(-219635758)~rV32&830727414~rV33)
def VW8 (z:wb9):=holds (coords z) jpb
def qxM:=q (k 0x769966383000&(-107282972)~rV4&727533706~rV5&(-18947439002)~rV6&445026076~rV7&(-9031356)~rV15&(-112044175)~rV18&(-58419280)~rV22&224087070~rV23&(-220937726)~rV25&97243705~rV26&(-766355571)~rV27&(-363508960)~rV31&(-282510392)~rV32&890048352~rV33&(-4264414)~rV36)
def F755 (z:wb9):=holds (coords z) qxM
def zu2:=q (k 0x7e6fcce8e1a0&(-79611182)~rV4&731394146~rV5&627405486~rV6&439699908~rV7&(-478622132)~rV11&(-4422838)~rV15&(-100000200)~rV18&(-91693838)~rV22&125446298~rV23&(-239699508)~rV25&132578335~rV26&(-623170439)~rV27&(-892969060)~rV31&(-326223524)~rV32&819713822~rV33)
def F756 (z:wb9):=holds (coords z) zu2
def ztN:=q (k 0x7ef1c67117e0&(-61718122)~rV4&761979066~rV5&738759742~rV6&475184702~rV7&(-100)~rV11&(-3428778)~rV15&(-100000200)~rV18&(-86793964)~rV22&199999200~rV23&(-275184302)~rV25&133110575~rV26&(-808293277)~rV27&(-1225024324)~rV31&(-612512502)~rV32&579395484~rV33)
def F757 (z:wb9):=holds (coords z) ztN
def zPz:=q (k 0x844b27f95140&(-61781820)~rV4&764675622~rV5&957041078~rV6&466642056~rV7&(-100)~rV11&(-3432318)~rV15&(-100000200)~rV18&(-98033166)~rV22&(-121790232)~rV23&(-266641656)~rV25&121095187~rV26&(-144156379)~rV27&(-675447524)~rV31&(-611493320)~rV32&576417474~rV33)
def VL6 (z:wb9):=holds (coords z) zPz
def VzI:=q (k 0xa08662d8f100&(-11479068)~rV1&(-44445700)~rV4&880581260~rV5&1338059880~rV6&563171430~rV7&(-686244056)~rV11&(-18960928)~rV15&(-82596599)~rV18&(-152216632)~rV22&165161198~rV23&(-397978232)~rV25&151311725~rV26&(-879612353)~rV27&(-757444632)~rV31&(-488058262)~rV32&686228056~rV33&(-15064802)~rV36)
def F759 (z:wb9):=holds (coords z) VzI
def VeU:=q (k 0xa21f329b5000&(-11586922)~rV1&(-43056102)~rV4&882059348~rV5&1359944256~rV6&569103336~rV7&(-825212662)~rV11&(-19416070)~rV15&(-81532786)~rV18&(-149890440)~rV22&163033572~rV23&(-406037764)~rV25&150822929~rV26&(-882927837)~rV27&(-734597356)~rV31&(-495678066)~rV32&693436672~rV33&(-15523616)~rV36)
def F760 (z:wb9):=holds (coords z) VeU
def VNp:=q (k 0xa34aad1bf200&(-11675226)~rV1&(-86250140)~rV4&835276744~rV5&1402683912~rV6&573960116~rV7&(-699354762)~rV11&(-8414082)~rV13&(-2818228)~rV15&(-113748945)~rV18&(-33818738)~rV22&227465888~rV23&(-346462226)~rV25&145978537~rV26&(-947372539)~rV27&(-715891032)~rV31&(-501916818)~rV32&699338762~rV33&(-20942424)~rV36)
def F761 (z:wb9):=holds (coords z) VNp
def jTP:=q (k 0xa9c74c961800&(-12038022)~rV1&(-143918408)~rV4&761348508~rV5&1578276820~rV6&593913854~rV7&(-1187773710)~rV11&(-7995468)~rV15&(-71718665)~rV18&(-23997324)~rV22&143405330~rV23&(-450476524)~rV25&107938167~rV26&(-845225351)~rV27&(-639037390)~rV31&(-527548304)~rV32&723587090~rV33)
def F762 (z:wb9):=holds (coords z) jTP
def qLp:=q (k 0xb6b7a9d00000&(-73822408)~rV4&1473552910~rV5&(-18689442374)~rV6&696027634~rV7&(-100)~rV11&(-193693297)~rV18&(-390138682)~rV22&387385396~rV23&(-308641040)~rV25&191593117~rV26&(-1275004949)~rV27&40749170~rV30&(-1000000900)~rV31&(-782617370)~rV32&999999800~rV33&(-40749170)~rV34)
def Vyr (z:wb9):=holds (coords z) qLp
def wyn:=q (k 0xc6d8911d8b00&(-14468279)~rV4&1254106880~rV5&1676748032~rV6&732713728~rV7&(-936272384)~rV11&(-14914782)~rV15&(-161371259)~rV18&(-198650634)~rV22&322742518~rV23&(-409971210)~rV25&208494839~rV26&(-1263951085)~rV27&(-521393152)~rV31&(-521393152)~rV32&1465427456~rV33)
def zCN (z:wb9):=holds (coords z) wyn
def xpv:=q (k 0xc7fda8700000&(-102943120)~rV4&1575738028~rV5&(-18629680836)~rV6&736514298~rV7&(-100)~rV11&(-209798571)~rV18&(-419626588)~rV22&269285828~rV23&(-316917156)~rV25&209705607~rV26&(-1065194419)~rV27&13777538~rV30&(-1000000900)~rV31&(-811668954)~rV32&999999800~rV33&(-13777538)~rV34)
def VF4 (z:wb9):=holds (coords z) xpv
def xGO:=q (k 0xc80972f00000&(-99969900)~rV4&1580018210~rV5&(-18623093634)~rV6&739231144~rV7&(-100)~rV11&(-210455547)~rV18&(-419875972)~rV22&264909220~rV23&(-318320050)~rV25&209753903~rV26&(-1057892393)~rV27&11778142~rV30&(-840787566)~rV31&(-858026812)~rV32&999999800~rV33&(-11778142)~rV34)
def F766 (z:wb9):=holds (coords z) xGO
def zFn:=q (k 0xfb59f46fda00&(-14539466)~rV4&1594539656~rV5&1540496648~rV6&933759576~rV7&(-100)~rV11&(-18768906)~rV15&(-206027533)~rV18&(-248725014)~rV22&412053866~rV23&(-521704510)~rV25&263557732~rV26&(-1609369974)~rV27&(-2007230068)~rV31&(-803615374)~rV32&1128913796~rV33&(-456354)~rV36)
def qDC (z:wb9):=holds (coords z) zFn
def XcT:=q (k 287043564339200&(-20418184)~rV1&(-187961480)~rV4&1839877052~rV5&1747946604~rV6&907078820~rV7&(-1846191422)~rV11&(-192647041)~rV18&(-547504150)~rV22&352986264~rV23&(-521784738)~rV25&273746075~rV26&(-1501503341)~rV27&4798752~rV30&(-1705596980)~rV31&(-41879320)~rV32&1814087638~rV33&(-4798752)~rV34)
def F768 (z:wb9):=holds (coords z) XcT
def jZI:=q (k 402086256316032&(-29056903)~rV1&(-152005347)~rV4&1888828262~rV5&3175810508~rV6&1298683599~rV7&(-5000)~rV11&(-15990174)~rV13&(-6300521)~rV15&(-257269204)~rV18&(-75606255)~rV22&514522408~rV23&(-784145191)~rV25&335482022~rV26&(-2148672029)~rV27&(-1597285302)~rV31&(-994486403)~rV32&1592110262~rV33&(-57940522)~rV36)
def VJJ (z:wb9):=holds (coords z) jZI
def qzp:=q (k 412477245679296&(-65757662)~rV4&2248633492~rV5&(-17061409276)~rV6&1153633570~rV7&(-3653204)~rV15&(-139702363)~rV18&(-529250228)~rV22&(-674240828)~rV23&(-1160573812)~rV25&341342396~rV26&(-153434552)~rV27&(-286344968)~rV30&(-2116789612)~rV31&(-1381345252)~rV32&1729492008~rV33&286344968~rV34)
def F770 (z:wb9):=holds (coords z) qzp
def R771:=q (k 416460984811520&(-23367056)~rV1&(-268812681)~rV4&2764266957~rV5&2209909557~rV6&1319882919~rV7&(-1788309899)~rV11&(-325019874)~rV18&(-794344290)~rV22&418550345~rV23&(-669843171)~rV25&397168145~rV26&(-1904112006)~rV27&4380964~rV30&(-1832886221)~rV31&(-1700111931)~rV32&1597977550~rV33&(-4380964)~rV34)
def F771 (z:wb9):=holds (coords z) R771
def jTO:=q (k 420940696874240&(-27849232)~rV1&(-23862469)~rV4&1980520397~rV5&3419419223~rV6&1370281928~rV7&(-5000)~rV11&(-46951184)~rV13&(-5249180)~rV15&(-179721786)~rV18&(-250794897)~rV22&359427572~rV23&(-1010838356)~rV25&401433472~rV26&(-2131126972)~rV27&(-1652568929)~rV31&(-1202857080)~rV32&1729251902~rV33)
def VAb (z:wb9):=holds (coords z) jTO
def R773:=q (k 421709388892160&(-24683277)~rV1&(-447693488)~rV4&1850580545~rV5&2846960461~rV6&1356709613~rV7&(-10)~rV11&(-36694337)~rV15&(-246935466)~rV18&493863912~rV23&(-862838681)~rV25&(-1039677825)~rV26&(-810888680)~rV27&(-1864460724)~rV31&(-1748271510)~rV32&1641936221~rV33&(-21971481)~rV36)
def F773 (z:wb9):=holds (coords z) R773
def R774:=q (k 427378991151104&(-27899027)~rV1&(-32756540)~rV4&1965098453~rV5&3443519773~rV6&1373020626~rV7&(-2746014253)~rV11&(-47722381)~rV13&(-5323562)~rV15&(-168652776)~rV18&(-254772275)~rV22&337289553~rV23&(-1035715074)~rV25&407552718~rV26&(-2117846898)~rV27&(-1642020581)~rV31&(-1206375063)~rV32&1732580043~rV33)
def F774 (z:wb9):=holds (coords z) R774
def FZG:=q (k 427570258296832&(-25016586)~rV1&(-90682351)~rV4&2154184927~rV5&3008281999~rV6&1375041606~rV7&(-10)~rV11&(-45580176)~rV15&(-211417316)~rV18&(-356308689)~rV22&422827612~rV23&(-952206974)~rV25&(-1332437392)~rV26&(-465424806)~rV27&(-1793853387)~rV31&(-1771819788)~rV32&1759797004~rV33&(-37128190)~rV36)
def F775 (z:wb9):=holds (coords z) FZG
def Vhp:=q (k 440900678111232&(-25779071)~rV1&(-132817855)~rV4&2213447976~rV5&3377151686~rV6&1416967984~rV7&(-1073355697)~rV11&(-25964111)~rV15&(-177112797)~rV18&(-442254398)~rV22&354209594~rV23&(-1062742390)~rV25&(-1010562838)~rV26&(-760598740)~rV27&(-1860595789)~rV31&(-1825630537)~rV32&1715168114~rV33&(-55022373)~rV36)
def F776 (z:wb9):=holds (coords z) Vhp
def zFO:=q (k 457819243846528&(-35275668)~rV4&2580050862~rV5&(-16849857190)~rV6&1294703950~rV7&(-18910142)~rV15&(-240108907)~rV18&(-529440162)~rV22&(-546586440)~rV23&(-1090175072)~rV25&436607823~rV26&(-433610015)~rV27&(-275688936)~rV30&(-2064040996)~rV31&(-1561036206)~rV32&1886126686~rV33&275688936~rV34&(-814244)~rV36)
def ju4 (z:wb9):=holds (coords z) zFO
def zez:=q (k 463240487279232&(-34003886)~rV4&2612235460~rV5&(-16805488744)~rV6&1314593406~rV7&(-19053046)~rV15&(-245203487)~rV18&(-533048534)~rV22&(-552038316)~rV23&(-1098372978)~rV25&441779199~rV26&(-436075545)~rV27&(-274186546)~rV30&(-2065901078)~rV31&(-1585017102)~rV32&1908210544~rV33&274186546~rV34&(-1305136)~rV36)
def qQM (z:wb9):=holds (coords z) zez
def VHt:=q (k 475099083870208&(-27914468)~rV1&(-41897426)~rV4&2220272882~rV5&56002~rV6&1535272754~rV7&(-10000)~rV11&(-36138596)~rV15&(-195510764)~rV18&(-293978600)~rV22&390989528~rV23&(-1144251226)~rV25&453031311~rV26&(-2379261593)~rV27&(-2000006000)~rV31&(-1958135798)~rV32&1879617168~rV33&(-15903982)~rV36)
def F779 (z:wb9):=holds (coords z) VHt
def jRx:=q (k 475506749657088&(-29714468)~rV1&(-41722720)~rV4&2217065524~rV5&3839691164~rV6&1535272754~rV7&(-10000)~rV11&(-36435180)~rV15&(-194443981)~rV18&(-292904808)~rV22&388855962~rV23&(-1146384792)~rV25&453361111~rV26&(-2377457827)~rV27&(-2000006000)~rV31&(-1958135798)~rV32&1879617168~rV33&(-15184230)~rV36)
def Fr4 (z:wb9):=holds (coords z) jRx
def xjn:=q (k 550783198224128&(-189720728)~rV4&3003669418~rV5&(-15914790974)~rV6&1647707560~rV7&(-757677716)~rV11&(-9402378)~rV15&(-268940348)~rV18&(-569057060)~rV22&39832414~rV23&(-1358850966)~rV25&492217427~rV26&(-1930733221)~rV27&(-249024102)~rV30&(-2314335500)~rV31&(-1896731984)~rV32&2278077184~rV33&249024102~rV34)
def F781 (z:wb9):=holds (coords z) xjn
def qEO:=q (k 550789578866176&(-189720728)~rV4&3003669418~rV5&(-15914790974)~rV6&1647707560~rV7&(-757677716)~rV11&(-9402378)~rV15&(-268940348)~rV18&(-569057060)~rV22&39832414~rV23&(-1358850966)~rV25&492217427~rV26&(-1930733221)~rV27&(-249024102)~rV30&(-2314335500)~rV31&(-1896731984)~rV32&2278077184~rV33&249024102~rV34)
def F782 (z:wb9):=holds (coords z) qEO
def qWQ:=q (k 550802340150272&(-189720728)~rV4&3003669418~rV5&(-15914790974)~rV6&1647707560~rV7&(-757677716)~rV11&(-9402378)~rV15&(-268940348)~rV18&(-569057060)~rV22&39832414~rV23&(-1358850966)~rV25&492217427~rV26&(-1930733221)~rV27&(-249024102)~rV30&(-2314335500)~rV31&(-1896731984)~rV32&2278077184~rV33&249024102~rV34)
def F783 (z:wb9):=holds (coords z) qWQ
def qYX:=q (k 550827862718464&(-189720728)~rV4&3003669418~rV5&(-15914790974)~rV6&1647707560~rV7&(-757677716)~rV11&(-9402378)~rV15&(-268940348)~rV18&(-569057060)~rV22&39832414~rV23&(-1358850966)~rV25&492217427~rV26&(-1930733221)~rV27&(-249024102)~rV30&(-2314335500)~rV31&(-1896731984)~rV32&2278077184~rV33&249024102~rV34)
def F784 (z:wb9):=holds (coords z) qYX
def xiM:=q (k 550878907854848&(-189720728)~rV4&3003669418~rV5&(-15914790974)~rV6&1647707560~rV7&(-757677716)~rV11&(-9402378)~rV15&(-268940348)~rV18&(-569057060)~rV22&39832414~rV23&(-1358850966)~rV25&492217427~rV26&(-1930733221)~rV27&(-249024102)~rV30&(-2314335500)~rV31&(-1896731984)~rV32&2278077184~rV33&249024102~rV34)
def F785 (z:wb9):=holds (coords z) xiM
def R786:=q (k 584791158161408&(-278202680)~rV4&4234505677~rV5&(-96424109865)~rV6&1952598953~rV7&(-583253004)~rV18&(-1115400716)~rV22&204633812~rV23&(-786092945)~rV25&557700308~rV26&(-1753060877)~rV27&246281655~rV30&(-3841928214)~rV31&(-2115855192)~rV32&2345176817~rV33&(-246281655)~rV34)
def F786 (z:wb9):=holds (coords z) R786
def xrw:=q (k 588036506110976&(-200103362)~rV4&3205331574~rV5&(-15615534334)~rV6&1777852644~rV7&(-534183316)~rV11&(-11116854)~rV15&(-302142515)~rV18&(-584000568)~rV22&(-201470338)~rV23&(-1412760946)~rV25&525454203~rV26&(-1535274473)~rV27&(-239193332)~rV30&(-2542539316)~rV31&(-2030345888)~rV32&2422581174~rV33&239193332~rV34)
def F787 (z:wb9):=holds (coords z) xrw
def xKX:=q (k 594699048976384&(-291568088)~rV4&4239360790~rV5&3068757802~rV6&1977030148~rV7&(-1081285120)~rV11&(-564016062)~rV18&(-1134298518)~rV22&1128030924~rV23&(-848998024)~rV25&567149209~rV26&(-3672209081)~rV27&190466504~rV30&(-4706162898)~rV31&(-2152850950)~rV32&2420743364~rV33&(-190466504)~rV34)
def Fya (z:wb9):=holds (coords z) xKX
def jfO:=q (k 609507954562304&(-471849264)~rV4&3271028356~rV5&(-15457683892)~rV6&1835933060~rV7&(-37747942)~rV15&(-400281737)~rV18&(-399725710)~rV22&(-463310852)~rV23&(-1270175698)~rV25&468026738~rV26&(-811580732)~rV27&(-234806112)~rV30&(-3271769982)~rV31&(-2213601016)~rV32&2487069604~rV33&234806112~rV34)
def F789 (z:wb9):=holds (coords z) jfO
def zv1:=q (k 612841701769216&(-279588895)~rV4&4457199718~rV5&(-96149926082)~rV6&2076818409~rV7&(-595568220)~rV18&(-1189244869)~rV22&832410462~rV23&(-885681969)~rV25&584451391~rV26&(-3134954284)~rV27&144473643~rV30&(-3807284291)~rV31&(-1098177978)~rV32&4153636319~rV33&(-144473643)~rV34)
def xcl (z:wb9):=holds (coords z) zv1
def qLY:=q (k 628191577014016&(-124638544)~rV4&3792219470~rV5&(-15747259362)~rV6&1896109754~rV7&(-34642184)~rV15&(-439809118)~rV18&(-786230934)~rV22&(-689177852)~rV23&(-1246752064)~rV25&576682381~rV26&(-445078741)~rV27&(-230260546)~rV30&(-3040539292)~rV31&(-2172929734)~rV32&2553885590~rV33&230260546~rV34&(-51963276)~rV36)
def F791 (z:wb9):=holds (coords z) qLY
def R792:=q (k 652029724727712&(-128019346)~rV4&3988902883~rV5&4746941213~rV6&2183964024~rV7&(-5000)~rV11&(-50919473)~rV15&(-532477584)~rV18&(-739983691)~rV22&(-572412796)~rV23&(-1119008856)~rV25&621823611~rV26&(-596006875)~rV27&(-3275035500)~rV31&(-2773539577)~rV32&2668628273~rV33&(-51152140)~rV36)
def F792 (z:wb9):=holds (coords z) R792
def jRs:=q (k 672594783607552&(-523272634)~rV4&3608359968~rV5&(-14908620184)~rV6&2066229854~rV7&(-41861812)~rV15&(-455341077)~rV18&(-414037776)~rV22&(-494386262)~rV23&(-1372957884)~rV25&515843567~rV26&(-900028927)~rV27&(-217410184)~rV30&(-2787902144)~rV31&(-2283640356)~rV32&2742775040~rV33&217410184~rV34)
def F793 (z:wb9):=holds (coords z) jRs
def jLL:=q (k 672602492188160&(-523272634)~rV4&3608359968~rV5&(-14908620184)~rV6&2066229854~rV7&(-41861812)~rV15&(-455341077)~rV18&(-414037776)~rV22&(-494386262)~rV23&(-1372957884)~rV25&515843567~rV26&(-900028927)~rV27&(-217410184)~rV30&(-2787902144)~rV31&(-2283640356)~rV32&2742775040~rV33&217410184~rV34)
def F794 (z:wb9):=holds (coords z) jLL
def jOa:=q (k 672617909349376&(-523272634)~rV4&3608359968~rV5&(-14908620184)~rV6&2066229854~rV7&(-41861812)~rV15&(-455341077)~rV18&(-414037776)~rV22&(-494386262)~rV23&(-1372957884)~rV25&515843567~rV26&(-900028927)~rV27&(-217410184)~rV30&(-2787902144)~rV31&(-2283640356)~rV32&2742775040~rV33&217410184~rV34)
def F795 (z:wb9):=holds (coords z) jOa
def jrW:=q (k 672648743671808&(-523272634)~rV4&3608359968~rV5&(-14908620184)~rV6&2066229854~rV7&(-41861812)~rV15&(-455341077)~rV18&(-414037776)~rV22&(-494386262)~rV23&(-1372957884)~rV25&515843567~rV26&(-900028927)~rV27&(-217410184)~rV30&(-2787902144)~rV31&(-2283640356)~rV32&2742775040~rV33&217410184~rV34)
def F796 (z:wb9):=holds (coords z) jrW
def jhy:=q (k 672710412316672&(-523272634)~rV4&3608359968~rV5&(-14908620184)~rV6&2066229854~rV7&(-41861812)~rV15&(-455341077)~rV18&(-414037776)~rV22&(-494386262)~rV23&(-1372957884)~rV25&515843567~rV26&(-900028927)~rV27&(-217410184)~rV30&(-2787902144)~rV31&(-2283640356)~rV32&2742775040~rV33&217410184~rV34)
def F797 (z:wb9):=holds (coords z) jhy
def wqG:=q (k 712583021679616&(-44119437)~rV4&4132696064~rV5&4917886976~rV6&2400796672~rV7&(-1548093440)~rV11&(-48127382)~rV15&(-537342736)~rV18&(-657213920)~rV22&1074685472~rV23&(-1326111200)~rV25&679556218~rV26&(-4155038362)~rV27&(-1731899392)~rV31&(-300099584)~rV32&4801593344~rV33&(-2704682)~rV36)
def zfX (z:wb9):=holds (coords z) wqG
def R799:=q (k 720629184593920&(-323669303)~rV4&5190663084~rV5&(-95489409972)~rV6&2425313278~rV7&(-657364105)~rV11&(-695429308)~rV18&(-1374491190)~rV22&(-41651348)~rV23&(-1034454662)~rV25&687245545~rV26&(-1638397511)~rV27&170018314~rV30&(-3043779282)~rV31&(-1552694167)~rV32&4572197481~rV33&(-170018314)~rV34)
def F799 (z:wb9):=holds (coords z) R799
def xOH:=q (k 727159894004992&(-609413188)~rV4&3897231768~rV5&(-14456825188)~rV6&2258664522~rV7&(-48753056)~rV15&(-513947569)~rV18&(-407797862)~rV22&(-466331848)~rV23&(-1433643630)~rV25&547210748~rV26&(-1048190682)~rV27&(-202874246)~rV30&(-2929920270)~rV31&(-2522122406)~rV32&2956441028~rV33&202874246~rV34)
def F800 (z:wb9):=holds (coords z) xOH
def R801:=q (k 804905810919424&(-57498643)~rV1&(-540250782)~rV4&5093022774~rV5&4842262512~rV6&2530222014~rV7&(-3544084980)~rV11&(-513782281)~rV18&(-1535236198)~rV22&962406271~rV23&(-1502657452)~rV25&767617999~rV26&(-4195087993)~rV27&(-3513088182)~rV31&(-2733838471)~rV32&3104216793~rV33)
def F801 (z:wb9):=holds (coords z) R801
def R802:=q (k 809278880730624&(-57719568)~rV1&(-181520602)~rV4&3898135986~rV5&6160809894~rV6&2575684116~rV7&(-10000)~rV11&(-91934256)~rV15&(-345170709)~rV18&(-632110452)~rV22&(-865298834)~rV23&(-1885342698)~rV25&771778808~rV26&(-926523838)~rV27&(-3278084966)~rV31&(-2819424702)~rV32&3157870652~rV33&(-67657024)~rV36)
def F802 (z:wb9):=holds (coords z) R802
def FXW:=q (k 811232428065792&(-57943804)~rV1&(-174810354)~rV4&3909413608~rV5&6269340112~rV6&2588017094~rV7&(-10000)~rV11&(-91562958)~rV15&(-346573513)~rV18&(-628249488)~rV22&693115028~rV23&(-1894870068)~rV25&(-2356798162)~rV26&(-924301962)~rV27&(-3230583374)~rV31&(-2835266974)~rV32&3172858026~rV33&(-72382004)~rV36)
def F803 (z:wb9):=holds (coords z) FXW
def jro:=q (k 812131074541568&(-57946534)~rV1&(-179595084)~rV4&3908619366~rV5&6270662026~rV6&2588167312~rV7&(-10000)~rV11&(-91148492)~rV15&(-344122791)~rV18&(-632206472)~rV22&688213584~rV23&(-1899921730)~rV25&(-2347607057)~rV26&(-928741841)~rV27&(-3230004796)~rV31&(-2263158118)~rV32&3173040574~rV33&(-74086276)~rV36)
def F804 (z:wb9):=holds (coords z) jro
def VG6:=q (k 833444627580928&(-59199500)~rV1&(-699069398)~rV4&3573950246~rV5&6877096910~rV6&2657080368~rV7&(-4397252858)~rV11&(-59461142)~rV15&(-458434939)~rV18&916837878~rV23&(-1740210490)~rV25&616345644~rV26&(-4190231890)~rV27&(-2964579904)~rV31&(-2923981886)~rV32&3256785598~rV33&(-88389776)~rV36)
def F805 (z:wb9):=holds (coords z) VG6
def xDr:=q (k 836254270816320&(-57967724)~rV1&(-178175144)~rV4&3909734944~rV5&6280917596~rV6&2589332718~rV7&(-10000)~rV11&(-36436594)~rV13&(-35415542)~rV15&(-374834672)~rV18&(-570732882)~rV22&(-4428964094)~rV23&(-1839663374)~rV25&797510405~rV26&6220754409~rV27&(-3225516130)~rV31&(-2264655134)~rV32&3174456806~rV33)
def jO1 (z:wb9):=holds (coords z) xDr
def jut:=q (k 842714984263680&(-55003890)~rV1&(-249863370)~rV4&4143518006~rV5&6502664590~rV6&2702362280~rV7&(-10000)~rV11&(-51279034)~rV15&(-308905305)~rV18&(-823345116)~rV22&617778612~rV23&(-2084551670)~rV25&803675100~rV26&(-4123783994)~rV27&(-3452274694)~rV31&(-2356642502)~rV32&3412080210~rV33&(-105117888)~rV36)
def F807 (z:wb9):=holds (coords z) jut
def R808:=q (k 849102544830464&(-54426934)~rV1&(-562835312)~rV4&5577603540~rV5&5031706108~rV6&2676289842~rV7&(-3945648550)~rV11&(-640883560)~rV18&(-1619546578)~rV22&932307890~rV23&(-1394522722)~rV25&809767289~rV26&(-4068905791)~rV27&25163120~rV30&(-4035740944)~rV31&(-2472530182)~rV32&4644487010~rV33&(-25163120)~rV34)
def F808 (z:wb9):=holds (coords z) R808
def R809:=q (k 850767617612800&(-55813552)~rV1&(-55662460)~rV4&3926847788~rV5&6894541064~rV6&2746893698~rV7&(-10000)~rV11&(-97313834)~rV13&(-9580906)~rV15&(-337863939)~rV18&(-504226212)~rV22&675695878~rV23&(-2071165820)~rV25&811300405~rV26&(-4233857981)~rV27&(-3280757892)~rV31&(-2413845130)~rV32&3466196002~rV33)
def F809 (z:wb9):=holds (coords z) R809
def FXI:=q (k 856398077362176&(-50086300)~rV1&(-255566246)~rV4&4296874642~rV5&6042277678~rV6&2753005222~rV7&(-20)~rV11&(-49914638)~rV15&(-342762827)~rV18&(-858343766)~rV22&685511612~rV23&(-2067479568)~rV25&816714851~rV26&(-4255217643)~rV27&(-3576452390)~rV31&(-3547393030)~rV32&3331978424~rV33&(-108630066)~rV36)
def F810 (z:wb9):=holds (coords z) FXI
def FrS:=q (k 857407587614720&(-50054502)~rV1&(-262059844)~rV4&4306052944~rV5&6026887840~rV6&2751256376~rV7&(-3257645070)~rV11&(-50752822)~rV15&(-345922992)~rV18&(-862950584)~rV22&691831944~rV23&(-2059410392)~rV25&817677595~rV26&(-4260751875)~rV27&(-3583188224)~rV31&(-3545146558)~rV32&3329853180~rV33&(-105221734)~rV36)
def F811 (z:wb9):=holds (coords z) FrS
def VAw:=q (k 857889019126528&(-49950660)~rV1&(-272798768)~rV4&4347582068~rV5&5976627572~rV6&2745544982~rV7&(-3487962892)~rV11&(-57279334)~rV15&(-363839649)~rV18&(-874357788)~rV22&727665258~rV23&(-2017865684)~rV25&818136668~rV26&(-4291332868)~rV27&(-3605186178)~rV31&(-3537810014)~rV32&3487902872~rV33&(-81535618)~rV36)
def F812 (z:wb9):=holds (coords z) VAw
def R813:=q (k 858381501049344&(-50102308)~rV1&(-577584192)~rV4&3996198336~rV5&6050025724~rV6&2753885682~rV7&(-4014929686)~rV11&(-52028378)~rV13&(-11970460)~rV15&(-549333572)~rV18&(-143645510)~rV22&1098653102~rV23&(-1655218538)~rV25&662497803~rV26&(-4515022545)~rV27&(-3573061218)~rV31&(-3548524020)~rV32&3333048382~rV33&(-73718412)~rV36)
def F813 (z:wb9):=holds (coords z) R813
def VVv:=q (k 871683768189952&(-56460832)~rV1&(-839978136)~rV4&3753995974~rV5&7207975174~rV6&2782519180~rV7&(-4855597112)~rV11&(-69808288)~rV15&(-485738397)~rV18&971444792~rV23&(-1811042386)~rV25&621851840~rV26&(-4375783810)~rV27&(-3143599304)~rV31&(-2459648068)~rV32&3390307912~rV33&(-65250940)~rV36)
def F814 (z:wb9):=holds (coords z) VVv
def FdX:=q (k 872976096827904&(-51805694)~rV1&(-50272808)~rV4&4189713298~rV5&6874118810~rV6&2847551358~rV7&(-10000)~rV11&(-88349726)~rV13&(-16210584)~rV15&(-397118013)~rV18&(-547925914)~rV22&794204026~rV23&(-2053315332)~rV25&832521320~rV26&(-4474244704)~rV27&(-3668750662)~rV31&(-3668750662)~rV32&3446882022~rV33)
def XkS (z:wb9):=holds (coords z) FdX
def qXn:=q (k 876849527933056&(-54953054)~rV1&(-282502004)~rV4&4158268990~rV5&6478059862~rV6&2699566288~rV7&(-10000)~rV11&(-69821570)~rV15&(-360745012)~rV18&(-737212678)~rV22&(-4677610554)~rV23&(-1978076264)~rV25&836226433~rV26&6540918411~rV27&(-3463043712)~rV31&(-2353050922)~rV32&3408682444~rV33)
def xd0 (z:wb9):=holds (coords z) qXn
def FmM:=q (k 880224724165120&(-50843582)~rV1&(-307426756)~rV4&4613097058~rV5&6415618050~rV6&2794635786~rV7&(-3399746112)~rV11&(-87147102)~rV15&(-448730729)~rV18&(-920999814)~rV22&897429460~rV23&(-1897174328)~rV25&839447468~rV26&(-4531480716)~rV27&(-3866799778)~rV31&(-3600773886)~rV32&3382582886~rV33&(-72045656)~rV36)
def F817 (z:wb9):=holds (coords z) FmM
def R818:=q (k 881045961441280&(-52345680)~rV1&(-446479740)~rV4&6218291978~rV5&5335306002~rV6&2967703394~rV7&(-760041308)~rV18&(-1730505968)~rV22&954295274~rV23&(-1447620778)~rV25&840230905~rV26&(-4196442231)~rV27&7246824~rV30&(-4738588434)~rV31&(-3827895998)~rV32&3591176004~rV33&(-7246824)~rV34)
def F818 (z:wb9):=holds (coords z) R818
def jxu:=q (k 881540205051904&(-57068678)~rV1&(-676885016)~rV4&3591180724~rV5&7502171956~rV6&2815950632~rV7&(-601700848)~rV11&(-37604724)~rV15&(-342288099)~rV18&(-90653894)~rV22&(-693509098)~rV23&(-2131374434)~rV25&836195211~rV26&(-1580551449)~rV27&(-3014835024)~rV31&(-2502592290)~rV32&3430934724~rV33)
def F819 (z:wb9):=holds (coords z) jxu
def FU3:=q (k 892919815533952&(-51758470)~rV1&(-397490180)~rV4&4374892772~rV5&6858424400~rV6&2844954690~rV7&(-3314341448)~rV11&(-38578308)~rV13&(-13139344)~rV15&(-610809257)~rV18&(-308319568)~rV22&1221586514~rV23&(-1623336176)~rV25&735816419~rV26&(-4802325623)~rV27&(-3672991948)~rV31&(-3665410804)~rV32&3443731790~rV33&(-90641296)~rV36)
def F820 (z:wb9):=holds (coords z) FU3
def FFN:=q (k 898918872339456&(-52564388)~rV1&(-75321052)~rV4&4158535916~rV5&7241326208~rV6&2889279472~rV7&(-5778504944)~rV11&(-30595160)~rV13&(-57832526)~rV15&(-359080969)~rV18&(-551094506)~rV22&718129938~rV23&(-2171117534)~rV25&857219675~rV26&(-4464597085)~rV27&(-3508031038)~rV31&(-3722352322)~rV32&3497591164~rV33)
def F821 (z:wb9):=holds (coords z) FFN
def FZy:=q (k 899293194301440&(-52628028)~rV1&(-568712038)~rV4&4141391906~rV5&7272128234~rV6&2892779702~rV7&(-2323822352)~rV11&(-51625448)~rV13&(-10295934)~rV15&(-562530500)~rV18&(-123551204)~rV22&1125029000~rV23&(-1767718702)~rV25&(-2631020985)~rV26&(-1386755717)~rV27&(-3494549586)~rV31&(-3726848526)~rV32&3501844738~rV33&(-91436532)~rV36)
def F822 (z:wb9):=holds (coords z) FZy
def jbV:=q (k 915951373960464&(-52364543)~rV1&(-205291602)~rV4&4542724441~rV5&6139569473~rV6&2878215062~rV7&(-721773751)~rV11&(-57406570)~rV15&(-455411028)~rV18&(-753687323)~rV22&(-415053440)~rV23&(-1967393006)~rV25&873517477~rV26&(-2010803603)~rV27&(-4158180365)~rV31&(-3708783597)~rV32&3483441227~rV33)
def F823 (z:wb9):=holds (coords z) jbV
def ztx:=q (k 0x3950ad6f4eca0&(-157869042)~rV4&5856740848~rV5&7587294352~rV6&3361008800~rV7&(-2947171680)~rV11&(-22450579)~rV13&(-29457446)~rV15&(-900454110)~rV18&(-694823828)~rV22&1800908220~rV23&(-1560100580)~rV25&894233649~rV26&(-6056150669)~rV27&(-2495732048)~rV31&(-2495732048)~rV32&6722017600~rV33&(-68781715)~rV36)
def qpV (z:wb9):=holds (coords z) ztx
def Xef:=q (k 0x3b3e5a3e00000&(-55184422)~rV1&(-636144726)~rV4&6768502210~rV5&6590192142~rV6&3339679588~rV7&(-5062261458)~rV11&(-720463233)~rV18&(-1987896156)~rV22&1440894464~rV23&(-1898753122)~rV25&993942078~rV26&(-5774484128)~rV27&67101218~rV30&(-3428825020)~rV31&(-3167097218)~rV32&6679289172~rV33&(-67101218)~rV34)
def F825 (z:wb9):=holds (coords z) Xef
def VIz:=q (k 0x3e9a6ae95fa00&(-638515140)~rV4&6000023999~rV5&8746213685~rV6&3686562421~rV7&(-5000)~rV11&(-35473063)~rV15&(-815884036)~rV18&(-681693506)~rV22&(-807620644)~rV23&(-2054794349)~rV25&1050304549~rV26&(-1489857610)~rV27&81080829~rV30&(-5364728585)~rV31&(-4681786279)~rV32&4504698101~rV33&(-81080829)~rV34)
def F826 (z:wb9):=holds (coords z) VIz
def qyB:=q (k 0x46c5142ec5940&(-81033752)~rV4&7165537734~rV5&9572407626~rV6&4184492340~rV7&(-2652741412)~rV11&(-86626068)~rV15&(-916938091)~rV18&(-1147169212)~rV22&1833844182~rV23&(-2350616158)~rV25&1187317362~rV26&(-7205621884)~rV27&(-6084099636)~rV31&(-5314122306)~rV32&5113110978~rV33)
def xNN (z:wb9):=holds (coords z) qyB
def xWu:=q (k 0x724b090dac080&(-134983922)~rV1&(-681465328)~rV4&10160834476~rV5&15147090624~rV6&6398296630~rV7&(-6066596250)~rV11&(-141356074)~rV15&(-847840659)~rV18&(-2066856528)~rV22&1695649318~rV23&(-4702615312)~rV25&1917519997~rV26&(-10011433945)~rV27&25574266~rV30&(-8232689570)~rV31&(-7185236874)~rV32&7832697130~rV33&(-25574266)~rV34&(-163378588)~rV36)
def xMG (z:wb9):=holds (coords z) xWu
def VQ5:=q (k 0x7263ae747ac40&(-52339180)~rV1&(-2304739433)~rV4&10171790293~rV5&16785605739~rV6&6739349108~rV7&(-120)~rV11&(-184379155)~rV15&(-1537290463)~rV18&(-357860259)~rV22&(-533301819)~rV23&(-3664768182)~rV25&1365986974~rV26&(-3964151518)~rV27&495001128~rV30&(-7169639453)~rV31&(-3000)~rV32&13478694416~rV33&(-495001128)~rV34)
def F829 (z:wb9):=holds (coords z) VQ5
def XhQ:=q (k 0x7268d70a58800&(-52339180)~rV1&(-2304739433)~rV4&10171790293~rV5&16785605739~rV6&6739349108~rV7&(-120)~rV11&(-184379155)~rV15&(-1537290463)~rV18&(-357860259)~rV22&(-533301819)~rV23&(-3664768182)~rV25&1365986974~rV26&(-3964151518)~rV27&495001128~rV30&(-7169639453)~rV31&(-3000)~rV32&13478694416~rV33&(-495001128)~rV34)
def F830 (z:wb9):=holds (coords z) XhQ
def qpi:=q (k 0x79b4fb3d83400&(-131174520)~rV4&12296476910~rV5&16458014410~rV6&7188623030~rV7&(-4593030528)~rV11&(-146306444)~rV15&(-1579597192)~rV18&(-1948659496)~rV22&3159193584~rV23&(-4029428646)~rV25&2041853979~rV26&(-12389669793)~rV27&(-10124562094)~rV31&(-9061500858)~rV32&8896316606~rV33)
def xrV (z:wb9):=holds (coords z) qpi
def zGj:=q (k 0x79b5be5606800&(-131174520)~rV4&12296476910~rV5&16458014410~rV6&7188623030~rV7&(-4593030528)~rV11&(-146306444)~rV15&(-1579597192)~rV18&(-1948659496)~rV22&3159193584~rV23&(-4029428646)~rV25&2041853979~rV26&(-12389669793)~rV27&(-10124562094)~rV31&(-9061500858)~rV32&8896316606~rV33)
def qeC (z:wb9):=holds (coords z) zGj
def qoG:=q (k 0x79ba50e91a000&(-131174520)~rV4&12296476910~rV5&16458014410~rV6&7188623030~rV7&(-4593030528)~rV11&(-146306444)~rV15&(-1579597192)~rV18&(-1948659496)~rV22&3159193584~rV23&(-4029428646)~rV25&2041853979~rV26&(-12389669793)~rV27&(-10124562094)~rV31&(-9061500858)~rV32&8896316606~rV33)
def F833 (z:wb9):=holds (coords z) qoG
def zPN:=q (k 0x7b42c0d6b2720&(-1315859082)~rV4&11448797270~rV5&13797668082~rV6&6898838042~rV7&(-4967150350)~rV11&(-113316330)~rV13&(-30663988)~rV15&(-1772579655)~rV18&(-1004799918)~rV22&3545127310~rV23&(-3353678732)~rV25&1728019010~rV26&(-12171952362)~rV27&(-10000006000)~rV31&(-8830477734)~rV32&8347549310~rV33&(-17206156)~rV36)
def F834 (z:wb9):=holds (coords z) zPN
def FDX:=q (k 0x7d2a7d25aa600&(-1285995994)~rV4&12000001200~rV5&17486041016~rV6&7371510754~rV7&(-240)~rV11&(-71444222)~rV15&(-1685645624)~rV18&(-1257199198)~rV22&(-1549737472)~rV23&(-4000219506)~rV25&2099912147~rV26&(-3000656709)~rV27&(-10755048710)~rV31&(-9376604196)~rV32&8989580710~rV33)
def F835 (z:wb9):=holds (coords z) FDX
def jKM:=q (k 0x7d2adc6e54c00&(-1285995994)~rV4&12000001200~rV5&17486041016~rV6&7371510754~rV7&(-240)~rV11&(-71444222)~rV15&(-1685645624)~rV18&(-1257199198)~rV22&(-1549737472)~rV23&(-4000219506)~rV25&2099912147~rV26&(-3000656709)~rV27&(-10755048710)~rV31&(-9376604196)~rV32&8989580710~rV33)
def F836 (z:wb9):=holds (coords z) jKM
def VoJ:=q (k 0x7d2b9affa9800&(-1285995994)~rV4&12000001200~rV5&17486041016~rV6&7371510754~rV7&(-240)~rV11&(-71444222)~rV15&(-1685645624)~rV18&(-1257199198)~rV22&(-1549737472)~rV23&(-4000219506)~rV25&2099912147~rV26&(-3000656709)~rV27&(-10755048710)~rV31&(-9376604196)~rV32&8989580710~rV33)
def F837 (z:wb9):=holds (coords z) VoJ
def R838:=q (k 0x7fd5c4eadc280&(-2413473994)~rV4&12000048002~rV5&18070009102~rV6&7517520276~rV7&(-10000)~rV11&(-193077920)~rV15&(-1879380069)~rV18&(-723767588)~rV22&(-586542006)~rV23&(-3758760138)~rV25&1565477045~rV26&(-4151153171)~rV27&322010298~rV30&(-11096256728)~rV31&(-9546949638)~rV32&9185837290~rV33&(-322010298)~rV34)
def F838 (z:wb9):=holds (coords z) R838
def qur:=q (k 0x90db67f400000&(-1192652084)~rV4&18340710928~rV5&(-7184953556156)~rV6&8164993072~rV7&(-10000)~rV11&(-2475753207)~rV18&(-4860608200)~rV22&(-2407378958)~rV23&(-3577089900)~rV25&2430298100~rV26&(-1192630084)~rV27&(-363603242)~rV30&(-18341890468)~rV31&(-8260482606)~rV32&12310337786~rV33&363603242~rV34)
def VGy (z:wb9):=holds (coords z) qur
def jvK:=q (k 0x94f76fab00000&(-1246265840)~rV4&18748999984~rV5&16254039816~rV6&8750765950~rV7&(-10000)~rV11&(-2499867070)~rV18&(-4998499894)~rV22&2504733970~rV23&(-3751031810)~rV25&2499243947~rV26&(-11259743697)~rV27&(-14229001038)~rV31&(-11113127932)~rV32&10692776988~rV33)
def F840 (z:wb9):=holds (coords z) jvK
def Xi8:=q (k 0x9561684b00000&(-1258703206)~rV4&18816787584~rV5&16247427192~rV6&8766053894~rV7&(-240)~rV11&(-2519177770)~rV18&(-5012378150)~rV22&(-2443018160)~rV23&(-3727698354)~rV25&2506188875~rV26&(-1347850909)~rV27&(-14267915394)~rV31&(-11132582702)~rV32&10711495906~rV33)
def F841 (z:wb9):=holds (coords z) Xi8
def Vnj:=q (k 0xa23cf254b0c20&(-73905548)~rV1&(-666492052)~rV4&15453530264~rV5&19785706848~rV6&9061865406~rV7&(-10000)~rV11&(-271909488)~rV15&(-1905129942)~rV18&(-2581404974)~rV22&(-2424765270)~rV23&(-5251605522)~rV25&2721898393~rV26&(-3123973375)~rV27&454659936~rV30&(-11888679658)~rV31&(-11888679658)~rV32&10791040188~rV33&(-454659936)~rV34)
def F842 (z:wb9):=holds (coords z) Vnj
def zBY:=q (k 0xacedc2aae4d80&(-633071294)~rV4&18801891136~rV5&(-177958006880)~rV6&10210971264~rV7&(-14804005678)~rV11&(-269616170)~rV15&(-2498004044)~rV18&(-3594911784)~rV22&4996007288~rV23&(-5214963176)~rV25&2799597551~rV26&(-18006575303)~rV27&(-23139246506)~rV31&(-1569626254)~rV32&20421934928~rV33&(-146373884)~rV36)
def jIx (z:wb9):=holds (coords z) zBY
def zNq:=q (k 0xad7072c084400&(-1769494220)~rV4&16943087612~rV5&(-176099203356)~rV6&10210971264~rV7&(-13334520704)~rV11&(-98305234)~rV15&(-2379629865)~rV18&(-1972856618)~rV22&4759258930~rV23&(-5451711534)~rV25&2909814070~rV26&(-17880043464)~rV27&(-23139246506)~rV31&(-1569626254)~rV32&20421934928~rV33)
def VQp (z:wb9):=holds (coords z) zNq
def zSl:=q (k 0xaf845a5776180&(-637184068)~rV4&18827606442~rV5&(-57983722186)~rV6&10210971264~rV7&(-13993465322)~rV11&(-275523040)~rV15&(-2589478744)~rV18&(-3437677690)~rV22&5178956688~rV23&(-5032013776)~rV25&2627971899~rV26&(-18017899051)~rV27&(-23206757054)~rV31&(-1603381528)~rV32&20421934928~rV33&(-39495150)~rV36)
def xVH (z:wb9):=holds (coords z) zSl
def VYC:=q (k 0xb440fd0600000&(-411447546)~rV1&(-2346015690)~rV4&18584098460~rV5&19565816556~rV6&9750617742~rV7&(-80000000240)~rV11&(-1392582201)~rV18&(-6048316316)~rV22&2785163602~rV23&(-6965453340)~rV25&3024157958~rV26&(-15559938502)~rV27&(-10732412830)~rV31&(-6000)~rV32&12665079200~rV33)
def F846 (z:wb9):=holds (coords z) VYC
def zJk:=q (k 0xb50df7ff11b80&(-1365321160)~rV4&17376694160~rV5&23191526504~rV6&10142055366~rV7&(-240)~rV11&(-75851176)~rV15&(-2499618374)~rV18&(-2235402046)~rV22&(-18428656448)~rV23&(-5142818618)~rV25&3037579607~rV26&28676914671~rV27&1571891632~rV30&(-23203213784)~rV31&(-1599670738)~rV32&20284103134~rV33&(-1571891632)~rV34)
def jz3 (z:wb9):=holds (coords z) zJk
def zpB:=q (k 0xc46a7fa5c8520&(-2476788654)~rV4&18110587112~rV5&25594214808~rV6&10926200480~rV7&(-13793751774)~rV11&(-211257656)~rV13&(-54644012)~rV15&(-2576237525)~rV18&(-2031911582)~rV22&4278212514~rV23&(-5773725430)~rV25&2661537436~rV26&(-16991687894)~rV27&(-7184387192)~rV31&(-7184387192)~rV32&19999999400~rV33)
def F848 (z:wb9):=holds (coords z) zpB
def Xnc:=q (k 0xc46f3f9800000&(-38243561)~rV1&(-1701811832)~rV4&24523310567~rV5&21674434921~rV6&11549436852~rV7&(-3132121037)~rV18&(-6709631641)~rV22&(-3439504119)~rV23&(-5285194778)~rV25&3295625112~rV26&(-1701811652)~rV27&193488184~rV30&(-13178993633)~rV31&(-9279409746)~rV32&23098862985~rV33&(-193488184)~rV34)
def F849 (z:wb9):=holds (coords z) Xnc
def jkm:=q (k 0xd6b81a11d4b20&(-218259938)~rV1&(-1977927156)~rV4&18933130190~rV5&25591493842~rV6&11996625574~rV7&(-7696007398)~rV11&(-109884842)~rV15&(-2234746599)~rV18&(-2467011418)~rV22&4469461196~rV23&(-7527132376)~rV25&3602383924~rV26&(-20068438692)~rV27&(-17331973618)~rV31&(-15458453836)~rV32&14519226340~rV33)
def F850 (z:wb9):=holds (coords z) jkm
def XmG:=q (k 0xdf40e53c17b00&(-104026482)~rV1&(-461740962)~rV4&23453515356~rV5&30461222940~rV6&13478684774~rV7&(-240)~rV11&(-440233434)~rV15&(-2862786722)~rV18&(-4249257138)~rV22&5725572644~rV23&(-7753111330)~rV25&(-15462156459)~rV26&(-3742100159)~rV27&339711450~rV30&(-14569489618)~rV31&(-6000)~rV32&26291590108~rV33&(-339711450)~rV34&(-132483844)~rV36)
def F851 (z:wb9):=holds (coords z) XmG
def zG7:=q (k 0xe1689c9a28c00&(-154930316)~rV4&23067230550~rV5&(-369131008614)~rV6&13484061484~rV7&(-10000)~rV11&(-275169244)~rV15&(-2997079796)~rV18&(-3589009474)~rV22&5994127592~rV23&(-7489901892)~rV25&3781685337~rV26&(-23259842413)~rV27&(-54889440890)~rV31&(-17444723444)~rV32&26968052968~rV33&(-18717096)~rV36)
def qUj (z:wb9):=holds (coords z) zG7
def xPk:=q (k 0xe34ac92099e00&(-199371850)~rV4&23136668338~rV5&(-369200446402)~rV6&13484061484~rV7&(-10286722144)~rV11&(-275963594)~rV15&(-3006147007)~rV18&(-3640312840)~rV22&6012262014~rV23&(-7471767470)~rV25&3813284955~rV26&(-23309576453)~rV27&(-54889440890)~rV31&(-17444723444)~rV32&26968052968~rV33&(-18852716)~rV36)
def F853 (z:wb9):=holds (coords z) xPk
def zM6:=q (k 0xe4f77e37e8100&(-2351865608)~rV4&21950746872~rV5&30312935700~rV6&13484030284~rV7&(-18187760940)~rV11&(-130659200)~rV15&(-3083557330)~rV18&(-2299601928)~rV22&6167113860~rV23&(-7316915624)~rV25&3841380283~rV26&(-23492523627)~rV27&(-8466722188)~rV31&(-17385755386)~rV32&26968052968~rV33)
def xQ6 (z:wb9):=holds (coords z) zM6
def qBe:=q (k 0xe4f82caad0200&(-2351865608)~rV4&21950746872~rV5&30312935700~rV6&13484030284~rV7&(-18187760940)~rV11&(-130659200)~rV15&(-3083557330)~rV18&(-2299601928)~rV22&6167113860~rV23&(-7316915624)~rV25&3841380283~rV26&(-23492523627)~rV27&(-8466722188)~rV31&(-17385755386)~rV32&26968052968~rV33)
def F855 (z:wb9):=holds (coords z) qBe
def qCY:=q (k 0xe4fc435c40800&(-2351865608)~rV4&21950746872~rV5&30312935700~rV6&13484030284~rV7&(-18187760940)~rV11&(-130659200)~rV15&(-3083557330)~rV18&(-2299601928)~rV22&6167113860~rV23&(-7316915624)~rV25&3841380283~rV26&(-23492523627)~rV27&(-8466722188)~rV31&(-17385755386)~rV32&26968052968~rV33)
def F856 (z:wb9):=holds (coords z) qCY
def xFq:=q (k 0xeb1054a700000&(-1918493000)~rV4&29649798214~rV5&(-74224311302)~rV6&13856371828~rV7&(-1498204654)~rV11&(-3952997086)~rV18&(-7887432214)~rV22&4031884256~rV23&(-5950377656)~rV25&3943716007~rV26&(-17957862175)~rV27&(-43166142909)~rV31&(-15793429186)~rV32&21165737236~rV33)
def jzH (z:wb9):=holds (coords z) xFq
def R858:=q (k 0xf7cce90700000&(-95707496)~rV1&(-1875403068)~rV4&31753899614~rV5&27416080674~rV6&14792495272~rV7&(-240)~rV11&(-4285009282)~rV18&(-8391385778)~rV22&(-4252237794)~rV23&(-6222476708)~rV25&4157401351~rV26&(-1875402471)~rV27&1324658106~rV30&(-20884649892)~rV31&(-1688508726)~rV32&27873171674~rV33&(-1324658106)~rV34)
def F858 (z:wb9):=holds (coords z) R858
def qrw:=q (k 0xfd9a0ad4d8600&(-2579062004)~rV4&24483132576~rV5&35764389288~rV6&15061883426~rV7&(-6625911864)~rV11&(-145455590)~rV15&(-3383300220)~rV18&(-2654648710)~rV22&3385927636~rV23&(-8295282986)~rV25&4254682147~rV26&(-19321820405)~rV27&(-12607258736)~rV31&(-9466843764)~rV32&30078187760~rV33)
def xQ2 (z:wb9):=holds (coords z) qrw
def qjm:=q (k 0xfd9ac13eb0c00&(-2579062004)~rV4&24483132576~rV5&35764389288~rV6&15061883426~rV7&(-6625911864)~rV11&(-145455590)~rV15&(-3383300220)~rV18&(-2654648710)~rV22&3385927636~rV23&(-8295282986)~rV25&4254682147~rV26&(-19321820405)~rV27&(-12607258736)~rV31&(-9466843764)~rV32&30078187760~rV33)
def VRv (z:wb9):=holds (coords z) qjm
def qPk:=q (k 0xfd9c2e1261800&(-2579062004)~rV4&24483132576~rV5&35764389288~rV6&15061883426~rV7&(-6625911864)~rV11&(-145455590)~rV15&(-3383300220)~rV18&(-2654648710)~rV22&3385927636~rV23&(-8295282986)~rV25&4254682147~rV26&(-19321820405)~rV27&(-12607258736)~rV31&(-9466843764)~rV32&30078187760~rV33)
def F861 (z:wb9):=holds (coords z) qPk
def qFh:=q (k 0xfd9f07b9c3000&(-2579062004)~rV4&24483132576~rV5&35764389288~rV6&15061883426~rV7&(-6625911864)~rV11&(-145455590)~rV15&(-3383300220)~rV18&(-2654648710)~rV22&3385927636~rV23&(-8295282986)~rV25&4254682147~rV26&(-19321820405)~rV27&(-12607258736)~rV31&(-9466843764)~rV32&30078187760~rV33)
def F862 (z:wb9):=holds (coords z) qFh
def qnF:=q (k 0xfda4bb0886000&(-2579062004)~rV4&24483132576~rV5&35764389288~rV6&15061883426~rV7&(-6625911864)~rV11&(-145455590)~rV15&(-3383300220)~rV18&(-2654648710)~rV22&3385927636~rV23&(-8295282986)~rV25&4254682147~rV26&(-19321820405)~rV27&(-12607258736)~rV31&(-9466843764)~rV32&30078187760~rV33)
def F863 (z:wb9):=holds (coords z) qnF
def XcE:=q (k 4567282282012672&(-4598273182)~rV4&24412297284~rV5&35675259736~rV6&15334587436~rV7&(-367861856)~rV15&(-3741669314)~rV18&(-1594371220)~rV22&(-1596775744)~rV23&(-7851248808)~rV25&3251332073~rV26&(-7909029393)~rV27&(-18548378248)~rV31&(-17755252852)~rV32&18417666788~rV33)
def F864 (z:wb9):=holds (coords z) XcE
def zDU:=q (k 4613212831379712&(-2554418936)~rV4&25257484936~rV5&35621342456~rV6&15499554700~rV7&(-6057106888)~rV11&(-146390988)~rV15&(-3424335887)~rV18&(-2909258462)~rV22&2565828758~rV23&(-8650882926)~rV25&4399476386~rV26&(-18182016828)~rV27&(-16373971126)~rV31&(-11278791498)~rV32&30999087962~rV33)
def xz7 (z:wb9):=holds (coords z) zDU
def qYg:=q (k 4632383984056320&(-2641981318)~rV4&25679009722~rV5&(-163081198250)~rV6&15649453068~rV7&(-10564888754)~rV11&(-146776740)~rV15&(-3613606071)~rV18&(-2802344512)~rV22&7227211344~rV23&(-8422240926)~rV25&4417735881~rV26&(-27294399495)~rV27&(-11622358598)~rV31&(-6000)~rV32&18935831246~rV33)
def F866 (z:wb9):=holds (coords z) qYg
def zT1:=q (k 4632436138471424&(-2641981318)~rV4&25679009722~rV5&(-163081198250)~rV6&15649453068~rV7&(-10564888754)~rV11&(-146776740)~rV15&(-3613606071)~rV18&(-2802344512)~rV22&7227211344~rV23&(-8422240926)~rV25&4417735881~rV26&(-27294399495)~rV27&(-11622358598)~rV31&(-6000)~rV32&18935831246~rV33)
def Vnb (z:wb9):=holds (coords z) zT1
def qrh:=q (k 4664481572658432&(-288017304)~rV4&26870674262~rV5&35568492742~rV6&15661255606~rV7&(-2644510902)~rV11&(-315212006)~rV15&(-3485367945)~rV18&(-4238682766)~rV22&(-455248632)~rV23&(-8690519716)~rV25&4448340525~rV26&(-12228362977)~rV27&(-20855151050)~rV31&(-20174785122)~rV32&18810012906~rV33&(-21248172)~rV36)
def F868 (z:wb9):=holds (coords z) qrh
def R869:=q (k 4763104020791296&(-279134692)~rV1&(-2819276464)~rV4&31209918492~rV5&29564180600~rV6&15352408338~rV7&(-240)~rV11&(-3384421588)~rV18&(-9088666978)~rV22&5758637942~rV23&(-8583565162)~rV25&4542449971~rV26&(-24643291017)~rV27&(-20000006000)~rV31&(-19581303976)~rV32&18796225682~rV33)
def F869 (z:wb9):=holds (coords z) R869
def R870:=q (k 4772268992364544&(-279134692)~rV1&(-2852354742)~rV4&31950316354~rV5&27575715974~rV6&15352408338~rV7&(-17786154352)~rV11&(-3747763439)~rV18&(-9102381138)~rV22&5004525918~rV23&(-7856881460)~rV25&4551190369~rV26&(-22417123665)~rV27&(-16597913616)~rV31&(-19581303976)~rV32&30704809074~rV33)
def F870 (z:wb9):=holds (coords z) R870
def R871:=q (k 4786876953233920&(-281964922)~rV1&(-395177232)~rV4&22605414772~rV5&(-120851026404)~rV6&15438597292~rV7&(-18388977742)~rV11&(-465769310)~rV13&(-98871878)~rV15&(-2058638848)~rV18&(-3049539784)~rV22&4117276896~rV23&(-11321319596)~rV25&4564975359~rV26&(-24120848747)~rV27&(-17317559920)~rV31&(-19578953368)~rV32&25555788580~rV33)
def F871 (z:wb9):=holds (coords z) R871
def xsy:=q (k 4821804491994752&(-766384302)~rV4&29355456888~rV5&35396348528~rV6&16187954314~rV7&(-5388802092)~rV11&(-395271228)~rV15&(-3979864386)~rV18&(-5207773802)~rV22&1232471122~rV23&(-8228225542)~rV25&4097426187~rV26&(-14790593973)~rV27&(-21790692870)~rV31&(-18102268404)~rV32&19442606504~rV33&(-319804924)~rV36)
def F872 (z:wb9):=holds (coords z) xsy
def Fbt:=q (k 4821815020481792&(-766384302)~rV4&29355456888~rV5&35396348528~rV6&16187954314~rV7&(-5388802092)~rV11&(-395271228)~rV15&(-3979864386)~rV18&(-5207773802)~rV22&1232471122~rV23&(-8228225542)~rV25&4097426187~rV26&(-14790593973)~rV27&(-21790692870)~rV31&(-18102268404)~rV32&19442606504~rV33&(-319804924)~rV36)
def F873 (z:wb9):=holds (coords z) Fbt
def xF3:=q (k 4821878191404032&(-766384302)~rV4&29355456888~rV5&35396348528~rV6&16187954314~rV7&(-5388802092)~rV11&(-395271228)~rV15&(-3979864386)~rV18&(-5207773802)~rV22&1232471122~rV23&(-8228225542)~rV25&4097426187~rV26&(-14790593973)~rV27&(-21790692870)~rV31&(-18102268404)~rV32&19442606504~rV33&(-319804924)~rV36)
def F874 (z:wb9):=holds (coords z) xF3
def jX6:=q (k 4821962419300352&(-766384302)~rV4&29355456888~rV5&35396348528~rV6&16187954314~rV7&(-5388802092)~rV11&(-395271228)~rV15&(-3979864386)~rV18&(-5207773802)~rV22&1232471122~rV23&(-8228225542)~rV25&4097426187~rV26&(-14790593973)~rV27&(-21790692870)~rV31&(-18102268404)~rV32&19442606504~rV33&(-319804924)~rV36)
def F875 (z:wb9):=holds (coords z) jX6
def zOz:=q (k 4897243179981632&(-279134692)~rV1&(-865117754)~rV4&23234390596~rV5&37372729736~rV6&15352408336~rV7&(-24653607752)~rV11&(-374802426)~rV15&(-2296733890)~rV18&(-3288514480)~rV22&4593466980~rV23&(-10758940556)~rV25&4670354593~rV26&(-24616229109)~rV27&(-20000006000)~rV31&(-16535163018)~rV32&18796225682~rV33)
def qjD (z:wb9):=holds (coords z) zOz
def VTg:=q (k 4897505283145728&(-632476585)~rV1&(-20000000000)~rV4&29089477666~rV5&31510811646~rV6&15150072428~rV7&(-20000000120)~rV11&(-2299077516)~rV18&(-9341250206)~rV22&4598154632~rV23&(-10551917396)~rV25&4670625003~rV26&(-24418851663)~rV27&444348993~rV30&(-20000003000)~rV31&(-3000)~rV32&19999997000~rV33&(-444348993)~rV34)
def F877 (z:wb9):=holds (coords z) VTg
def R878:=q (k 5113959853064192&(-279134692)~rV1&(-3124403652)~rV4&33137305052~rV5&32416375308~rV6&16388420290~rV7&(-240)~rV11&(-3496721552)~rV18&(-9755441658)~rV22&6993442304~rV23&(-9394977186)~rV25&4877052167~rV26&(-28258913961)~rV27&345337318~rV30&(-21795187082)~rV31&(-21376485058)~rV32&19486900318~rV33&(-345337318)~rV34)
def F878 (z:wb9):=holds (coords z) R878
def VfV:=q (k 5257664589416704&(-492551390)~rV1&(-1462099460)~rV4&23383045394~rV5&40687172406~rV6&16617034604~rV7&(-6561211418)~rV11&(-407019404)~rV15&(-1196261098)~rV18&(-4373488594)~rV22&2392490196~rV23&(-14224512408)~rV25&5014082477~rV26&(-24023575277)~rV27&(-20000006000)~rV31&(-6000)~rV32&19999994000~rV33&(-477525912)~rV36)
def F879 (z:wb9):=holds (coords z) VfV
def FYt:=q (k 6448498116395008&(-2966606424)~rV4&46160419330~rV5&36470304158~rV6&21036219866~rV7&(-12204618682)~rV11&(-6114180757)~rV18&(-12299550066)~rV22&2859804514~rV23&(-9404146236)~rV25&6149767033~rV26&(-21273522297)~rV27&(-596287884)~rV30&(-66659318528)~rV31&(-21961030310)~rV32&43264927498~rV33&596287884~rV34)
def F880 (z:wb9):=holds (coords z) FYt
def wzD:=q (k 6842937989072000&(-390442744)~rV4&39376710568~rV5&52864195456~rV6&23060227466~rV7&(-2304070548)~rV11&(-432865522)~rV15&(-5091863207)~rV18&(-6132756688)~rV22&(-2601141602)~rV23&(-12876501052)~rV25&6525910097~rV26&(-14200127945)~rV27&188141170~rV30&(-24549534960)~rV31&(-16316520062)~rV32&46120433492~rV33&(-188141170)~rV34&(-46918310)~rV36)
def zTc (z:wb9):=holds (coords z) wzD
def zrj:=q (k 6956468192274240&(-3580377198)~rV4&37882772164~rV5&52814603196~rV6&23420938920~rV7&(-6343043322)~rV11&(-198909846)~rV15&(-5035204393)~rV18&(-4391424458)~rV22&658475384~rV23&(-13350530134)~rV25&6634180729~rV26&(-21301661631)~rV27&(-24089083562)~rV31&(-15901455958)~rV32&46554397938~rV33)
def xqr (z:wb9):=holds (coords z) zrj
def js7:=q (k 7030986710473856&(-476659045)~rV1&(-1346192221)~rV4&35011775145~rV5&54274780555~rV6&22674841613~rV7&(-5000)~rV11&(-809860763)~rV15&(-3339450633)~rV18&(-5658032266)~rV22&6678885266~rV23&(-15995940347)~rV25&6705231885~rV26&(-36058942764)~rV27&(-30000003000)~rV31&(-17654439558)~rV32&27686573758~rV33&(-532872265)~rV36)
def F883 (z:wb9):=holds (coords z) js7
def qkq:=q (k 7267061140770240&(-729735046)~rV4&43318332514~rV5&52579285514~rV6&24437455686~rV7&(-427159894)~rV11&(-649850186)~rV15&(-5840446282)~rV18&(-7199984264)~rV22&(-5888009632)~rV23&(-12756563122)~rV25&6930391507~rV26&(-7910935365)~rV27&(-28145618624)~rV31&(-19981374296)~rV32&47774429422~rV33&(-224195998)~rV36)
def Fye (z:wb9):=holds (coords z) qkq
def xs0:=q (k 7274367041344192&(-643144284)~rV4&44089720278~rV5&54190482002~rV6&24570056570~rV7&(-10000)~rV11&(-681854540)~rV15&(-6091435566)~rV18&(-7336792576)~rV22&(-6136967438)~rV23&(-12387185438)~rV25&5455307421~rV26&(-5568557983)~rV27&(-42309588310)~rV31&(-11154797154)~rV32&49140043140~rV33&(-101636010)~rV36)
def F885 (z:wb9):=holds (coords z) xs0
def qCA:=q (k 7317835578167296&(-461057854)~rV4&42010887112~rV5&(-343730684832)~rV6&24570056570~rV7&(-16168031164)~rV11&(-497640106)~rV15&(-5381490481)~rV18&(-6677849580)~rV22&10762948962~rV23&(-13807075608)~rV25&6978644888~rV26&(-42311618420)~rV27&(-62407868408)~rV31&(-31203937204)~rV32&49140043140~rV33)
def F886 (z:wb9):=holds (coords z) qCA
def qKB:=q (k 7370636674718208&(-601222604)~rV4&42110080604~rV5&(-343829878324)~rV6&24570056570~rV7&(-33431636082)~rV11&(-497399944)~rV15&(-5432177391)~rV18&(-6675669252)~rV22&(-4844100276)~rV23&(-13705701788)~rV25&7029098110~rV26&(-11046599346)~rV27&(-62407868408)~rV31&(-31203937204)~rV32&49140043140~rV33)
def xSp (z:wb9):=holds (coords z) qKB
def zNm:=q (k 7443110105401856&(-485465306)~rV4&42940687698~rV5&57059314702~rV6&25000000800~rV7&(-32823725640)~rV11&(-507813780)~rV15&(-5541254825)~rV18&(-6858177248)~rV22&11082508850~rV23&(-13917491150)~rV25&7098218461~rV26&(-43180727311)~rV27&(-43750006000)~rV31&(-11875006000)~rV32&49999994000~rV33)
def xGi (z:wb9):=holds (coords z) zNm
def wxT:=q (k 7444438714720256&(-485465306)~rV4&42940687698~rV5&57059314702~rV6&25000000800~rV7&(-32823725640)~rV11&(-507813780)~rV15&(-5541254825)~rV18&(-6858177248)~rV22&11082508850~rV23&(-13917491150)~rV25&7098218461~rV26&(-43180727311)~rV27&(-43750006000)~rV31&(-11875006000)~rV32&49999994000~rV33)
def F889 (z:wb9):=holds (coords z) wxT
def zSH:=q (k 7474907946950400&(-2772245274)~rV4&42771832230~rV5&(-147723318830)~rV6&23762134350~rV7&(-23550328908)~rV11&(-396035040)~rV15&(-5148463509)~rV18&(-8712770862)~rV22&5332691106~rV23&(-13465207332)~rV25&7128624605~rV26&(-31259214149)~rV27&(-58019369762)~rV31&(-19009687882)~rV32&36818804512~rV33&(-396035040)~rV36)
def VAJ (z:wb9):=holds (coords z) zSH
def ju9:=q (k 7509257862066176&(-817711642)~rV1&(-2138195444)~rV4&30374115800~rV5&59217499048~rV6&23349452090~rV7&(-10000)~rV11&(-637519982)~rV15&(-834826163)~rV18&(-5355011384)~rV22&1669620328~rV23&(-21679799764)~rV25&7160835787~rV26&(-32179876207)~rV27&(-24000006000)~rV31&(-6000)~rV32&23999994000~rV33&(-705115766)~rV36)
def F891 (z:wb9):=holds (coords z) ju9
def R892:=q (k 7561963113106560&(-798963576)~rV1&(-3273111490)~rV4&31340885219~rV5&54087932475~rV6&23660077368~rV7&(-30000005000)~rV11&(-326579925)~rV13&(-14393263)~rV15&(-3754044574)~rV18&(-172718703)~rV22&7508073148~rV23&(-16151988220)~rV25&6118971058~rV26&(-37287105574)~rV27&(-30000003000)~rV31&(-30000003000)~rV32&29999997000~rV33&(-1531915571)~rV36)
def F892 (z:wb9):=holds (coords z) R892
def VUV:=q (k 7624939094089216&(-908615435)~rV1&(-3558134681)~rV4&29233399259~rV5&62872924197~rV6&23702852980~rV7&(-5000)~rV11&(-352309526)~rV15&(-3156323769)~rV18&782101259~rV22&6312631538~rV23&(-17390205442)~rV25&(-7728897583)~rV26&(-22286570935)~rV27&(-27843561767)~rV31&(-30000003000)~rV32&29999997000~rV33&(-1691468797)~rV36)
def F893 (z:wb9):=holds (coords z) VUV
def XbF:=q (k 7664870869363712&(-545261953)~rV1&(-30000000000)~rV4&33719009868~rV5&62557643612~rV6&24476119545~rV7&(-30000005000)~rV11&(-371717383)~rV13&(-458371876)~rV15&(-2507649411)~rV18&(-4227591501)~rV22&5015282822~rV23&(-19460820723)~rV25&7308805482~rV26&(-36800191849)~rV27&(-27946993183)~rV31&(-26847897382)~rV32&29999997000~rV33)
def F894 (z:wb9):=holds (coords z) XbF
def FRF:=q (k 7686338104162816&(-598568751)~rV1&(-40000000000)~rV4&33758556227~rV5&61087197567~rV6&24404059836~rV7&(-40000000120)~rV11&(-391859546)~rV13&(-54060014)~rV15&(-4352888114)~rV18&(-648720163)~rV22&8705775828~rV23&(-15698283608)~rV25&(-12670255068)~rV26&(-20439580196)~rV27&(-28483374605)~rV31&(-24370909273)~rV32&39999997000~rV33&(-1133473909)~rV36)
def F895 (z:wb9):=holds (coords z) FRF
def VBp:=q (k 7876795913074048&(-548192364)~rV1&(-4885921767)~rV4&33493286699~rV5&63939955349~rV6&24855314699~rV7&(-40000000120)~rV11&(-279376785)~rV15&(-3201478862)~rV18&(-2235014276)~rV22&6402957324~rV23&(-18452356975)~rV25&7511843781~rV26&(-38770115404)~rV27&(-28091377886)~rV31&(-26704594742)~rV32&30444914684~rV33&(-285720709)~rV36)
def F896 (z:wb9):=holds (coords z) VBp
def zR4:=q (k 8273835149520896&(-5534756257)~rV4&46372370432~rV5&58480278016~rV6&27852955648~rV7&(-15037795328)~rV11&(-485929500)~rV13&(-156999218)~rV15&(-7374450584)~rV18&(-3770513616)~rV22&11974534448~rV23&(-13104054480)~rV25&6432667132~rV26&(-43485790508)~rV27&(-21293781504)~rV31&(-3481619456)~rV32&55705911296~rV33&(-136729678)~rV36)
def VbT (z:wb9):=holds (coords z) zR4
def R898:=q (k 8649593022553088&(-818312003)~rV1&(-3728324814)~rV4&36791548358~rV5&69299096412~rV6&27334728027~rV7&(-5000)~rV11&(-373305664)~rV13&(-32145581)~rV15&(-4535536719)~rV18&(-385746893)~rV22&9071057438~rV23&(-18263654589)~rV25&(-6751736750)~rV26&(-29654032715)~rV27&(-30000003000)~rV31&(-30000003000)~rV32&29766848874~rV33&(-1683118477)~rV36)
def F898 (z:wb9):=holds (coords z) R898
def jkj:=q (k 8673110887996928&(-1296757304)~rV1&(-919057829)~rV4&26196643579~rV5&74769441691~rV6&26196635579~rV7&(-30000005000)~rV11&(-1003477568)~rV13&(-334531139)~rV15&787378342~rV18&(-1574764684)~rV22&(-1574772684)~rV23&(-27771392263)~rV25&8270960772~rV26&(-32892807667)~rV27&(-30000003000)~rV31&(-30000003000)~rV32&29999997000~rV33)
def F899 (z:wb9):=holds (coords z) jkj
def zO5:=q (k 9628750007238656&(-4497211400)~rV4&69342599990~rV5&(-143215957374)~rV6&30818933462~rV7&(-237465822)~rV11&(-9355582271)~rV18&(-18387047602)~rV22&(-8871885922)~rV23&(-13533223304)~rV25&9182691581~rV26&(-4972143041)~rV27&(-1425454384)~rV30&(-46594380416)~rV31&(-36056177672)~rV32&38727251558~rV33&1425454384~rV34)
def F900 (z:wb9):=holds (coords z) zO5
def jJk:=q (k 0x24f0e5401db800&(-1467349263)~rV1&(-3097632815)~rV4&39720661272~rV5&83273546164~rV6&31745614342~rV7&(-30000005000)~rV11&(-1561771521)~rV15&(-872803171)~rV18&(-6229440588)~rV22&(-8000)~rV23&(-30000008000)~rV25&(-5084568469)~rV26&(-24915423531)~rV27&(-30000003000)~rV31&(-3000)~rV32&29547674549~rV33&(-835403219)~rV36)
def F901 (z:wb9):=holds (coords z) jJk
def jdu:=q (k 0x28ee7ea17a9800&(-1731496871)~rV1&(-7047605905)~rV4&34629951420~rV5&98695321148~rV6&34629943420~rV7&(-5000)~rV11&(-701803591)~rV13&(-250324856)~rV15&(-2314967710)~rV18&4629927420~rV22&(-8000)~rV23&(-30000008000)~rV25&8880132890~rV26&(-38880124890)~rV27&(-30000003000)~rV31&(-3000)~rV32&29999997000~rV33&(-1940062516)~rV36)
def F902 (z:wb9):=holds (coords z) jdu
def XeV:=q (k 0x29ca54348bce00&(-2789806370)~rV1&(-5303817516)~rV4&35065818702~rV5&97044936858~rV6&35065802702~rV7&(-60000010000)~rV11&(-553389586)~rV13&56999867~rV18&(-114015734)~rV22&(-114031734)~rV23&(-35179802436)~rV25&9557577245~rV26&(-44509316213)~rV27&(-60000006000)~rV31&(-10131547404)~rV32&59999994000~rV33&(-3227104606)~rV36)
def F903 (z:wb9):=holds (coords z) XeV
def qd3:=q (k 0x2a7393e1c68b00&(-6976744186)~rV4&65116280270~rV5&(-65116277870)~rV6&40000000800~rV7&(-53953488612)~rV11&(-387596900)~rV15&(-9147287022)~rV18&(-6821705426)~rV22&18294573244~rV23&(-21705426756)~rV25&11395348627~rV26&(-69689921871)~rV27&(-80000006000)~rV31&(-25116285070)~rV32&79999994000~rV33)
def jzc (z:wb9):=holds (coords z) qd3
def zHn:=q (k 0x2a73f4e9aa2c00&(-6976744186)~rV4&65116280270~rV5&(-65116277870)~rV6&40000000800~rV7&(-53953488612)~rV11&(-387596900)~rV15&(-9147287022)~rV18&(-6821705426)~rV22&18294573244~rV23&(-21705426756)~rV25&11395348627~rV26&(-69689921871)~rV27&(-80000006000)~rV31&(-25116285070)~rV32&79999994000~rV33)
def FcR (z:wb9):=holds (coords z) zHn
def qmC:=q (k 0x2a747649845800&(-6976744186)~rV4&65116280270~rV5&(-65116277870)~rV6&40000000800~rV7&(-53953488612)~rV11&(-387596900)~rV15&(-9147287022)~rV18&(-6821705426)~rV22&18294573244~rV23&(-21705426756)~rV25&11395348627~rV26&(-69689921871)~rV27&(-80000006000)~rV31&(-25116285070)~rV32&79999994000~rV33)
def F906 (z:wb9):=holds (coords z) qmC
def zp6:=q (k 0x2a75790938b000&(-6976744186)~rV4&65116280270~rV5&(-65116277870)~rV6&40000000800~rV7&(-53953488612)~rV11&(-387596900)~rV15&(-9147287022)~rV18&(-6821705426)~rV22&18294573244~rV23&(-21705426756)~rV25&11395348627~rV26&(-69689921871)~rV27&(-80000006000)~rV31&(-25116285070)~rV32&79999994000~rV33)
def F907 (z:wb9):=holds (coords z) zp6
def xqC:=q (k 0x2bc9ba3aec9800&(-2155979515)~rV1&(-1767988613)~rV4&37274510100~rV5&105742415778~rV6&37274509900~rV7&(-120)~rV11&(-1068955042)~rV15&1362745150~rV18&(-2725490500)~rV22&(-2725490700)~rV23&(-40000000200)~rV25&11750563058~rV26&(-46299581858)~rV27&(-29479599510)~rV31&(-3000)~rV32&39999997000~rV33&(-1201708367)~rV36)
def VKN (z:wb9):=holds (coords z) xqC
def FPe:=q (k 0x316459617a4800&(-310980602)~rV1&(-11199890730)~rV4&69675196402~rV5&101946717286~rV6&45686688784~rV7&(-240)~rV11&(-968345860)~rV13&(-281275576)~rV15&(-10306600117)~rV18&(-3375307384)~rV22&20613199434~rV23&(-25073488550)~rV25&10352824931~rV26&(-76652712349)~rV27&(-69905394544)~rV31&(-27559460486)~rV32&79999994000~rV33&(-120583396)~rV36)
def F909 (z:wb9):=holds (coords z) FPe
def VRL:=q (k 0x330bec8e2bcc00&(-2647240914)~rV1&(-2908824016)~rV4&43911699724~rV5&123853799772~rV6&43911683724~rV7&(-10000)~rV11&(-223755694)~rV15&895016211~rV18&(-1790048422)~rV22&(-1790064422)~rV23&(-45701716146)~rV25&13701646107~rV26&(-55823233409)~rV27&(-27563877160)~rV31&(-60000006000)~rV32&59999994000~rV33&(-3391172888)~rV36)
def F910 (z:wb9):=holds (coords z) VRL
def VGo:=q (k 0x340f1256f6d000&(-2109966962)~rV1&(-3217979182)~rV4&53958647240~rV5&123200165276~rV6&45649556088~rV7&(-60000010000)~rV11&(-357553242)~rV15&(-4154545576)~rV18&8309059152~rV23&(-37340464936)~rV25&(-16031190275)~rV26&(-37927392965)~rV27&(-60000006000)~rV31&(-6000)~rV32&59999994000~rV33&(-3676144378)~rV36)
def F911 (z:wb9):=holds (coords z) VGo
def xYG:=q (k 0x34b78c65f95100&(-2257745182)~rV1&(-10797055400)~rV4&45154931640~rV5&127336827864~rV6&45154915640~rV7&(-10000)~rV11&(-1028653704)~rV13&(-353590276)~rV15&(-3190796784)~rV18&6381577568~rV22&6381561568~rV23&(-38773322072)~rV25&11064839697~rV26&(-62601284905)~rV27&(-60000006000)~rV31&(-60000006000)~rV32&59999994000~rV33&(-2000690154)~rV36)
def F912 (z:wb9):=holds (coords z) xYG
def Fv4:=q (k 0x350dfcd1876800&(-2196235262)~rV1&(-1387066302)~rV4&45364347956~rV5&129554535376~rV6&45364347556~rV7&(-240)~rV11&(-1757650250)~rV13&(-553394270)~rV15&1313537963~rV18&(-2627076326)~rV22&(-2627076726)~rV23&(-47991423482)~rV25&14240485516~rV26&(-56977755546)~rV27&(-31440174676)~rV31&(-31440174676)~rV32&59999994000~rV33)
def F913 (z:wb9):=holds (coords z) Fv4
def VPC:=q (k 0x355995bcfd8680&(-1709270448)~rV1&(-16048858360)~rV4&60385092324~rV5&116279301488~rV6&46954898284~rV7&(-54510659342)~rV11&(-1303908570)~rV15&(-7484816471)~rV18&1539438902~rV22&14969600942~rV23&(-31985265342)~rV25&10409220346~rV26&(-72333687572)~rV27&(-60000006000)~rV31&(-21200795222)~rV32&59999994000~rV33&(-499997552)~rV36)
def F914 (z:wb9):=holds (coords z) VPC
def R915:=q (k 0x35a973ace17b00&(-1636343034)~rV1&(-7054163018)~rV4&61818026922~rV5&121106903514~rV6&47196335844~rV7&(-60000010000)~rV11&(-687460904)~rV15&(-7310845539)~rV18&14621659080~rV23&(-32574644766)~rV25&12177920365~rV26&(-73995883291)~rV27&(-60000006000)~rV31&(-60000006000)~rV32&59999994000~rV33&(-3078196562)~rV36)
def F915 (z:wb9):=holds (coords z) R915
def FyM:=q (k 0x369013a513ae00&(-1090789054)~rV1&(-1420676464)~rV4&67904246724~rV5&124692254804~rV6&48951658298~rV7&(-60000010000)~rV11&(-687385106)~rV13&(-945562040)~rV15&(-5148042627)~rV18&(-8656503172)~rV22&10296053254~rV23&(-38655573044)~rV25&14646101570~rV26&(-73893781122)~rV27&(-56230419956)~rV31&(-53682663652)~rV32&59999994000~rV33)
def F916 (z:wb9):=holds (coords z) FyM
def R917:=q (k 0x36a2367261e680&(-1094065774)~rV1&(-15715816674)~rV4&64833437956~rV5&122371002208~rV6&48277813052~rV7&(-80000000240)~rV11&(-1296220674)~rV15&(-8308083378)~rV18&60541852~rV22&16616165956~rV23&(-31661646296)~rV25&10776837701~rV26&(-75670815909)~rV27&(-57313659828)~rV31&(-50471669216)~rV32&79999994000~rV33&(-973883504)~rV36)
def F917 (z:wb9):=holds (coords z) R917
def R918:=q (k 0x37057355909400&(-1163585894)~rV1&(-1132582132)~rV4&69141125710~rV5&120528865530~rV6&49702773238~rV7&(-10000)~rV11&(-2009661734)~rV13&(-47424084)~rV15&(-5415308308)~rV18&(-8607735856)~rV22&10830584616~rV23&(-38872156622)~rV25&14769149779~rV26&(-75302475633)~rV27&(-60000006000)~rV31&(-60000006000)~rV32&59999994000~rV33)
def F918 (z:wb9):=holds (coords z) R918
def R919:=q (k 0x3b78b834854000&(-1178873530)~rV1&(-14197241786)~rV4&71850954874~rV5&135037610302~rV6&53346340420~rV7&(-80000000240)~rV11&(-1204222654)~rV15&(-9252307227)~rV18&18504613652~rV23&(-34841725966)~rV25&4816890403~rV26&(-76667843673)~rV27&(-62040377754)~rV31&(-57343396736)~rV32&65349989042~rV33&(-1711082762)~rV36)
def F919 (z:wb9):=holds (coords z) R919
def xiY:=q (k 0x3ba956987dd5c0&(-1378012884)~rV1&(-2906074010)~rV4&77319228744~rV5&128477956700~rV6&52439743314~rV7&(-80000000240)~rV11&(-2027071600)~rV13&(-7166552869)~rV18&(-10546379692)~rV22&14333104940~rV23&(-38106637576)~rV25&16015184816~rV26&(-82788032272)~rV27&(-60876900854)~rV31&(-60876900854)~rV32&64208286756~rV33)
def xrG (z:wb9):=holds (coords z) xiY
def Fx3:=q (k 0x3c813bb9d36000&(-782614826)~rV1&(-11384641226)~rV4&77693211234~rV5&136016682574~rV6&54960612876~rV7&(-80000000240)~rV11&(-638155140)~rV15&(-8813678525)~rV18&(-5105241308)~rV22&17627356248~rV23&(-37333255826)~rV25&16241405747~rV26&(-88829374069)~rV27&(-55632245706)~rV31&(-50269215364)~rV32&79999994000~rV33&(-204302574)~rV36)
def VQF (z:wb9):=holds (coords z) Fx3
def qNB:=q (k 0x3ffc1de9387e00&(-10588783112)~rV4&97880795902~rV5&(-97880793502)~rV6&60000000800~rV7&(-104635761830)~rV11&(-588265728)~rV15&(-13823468743)~rV18&(-10233857616)~rV22&27646936686~rV23&(-32353063314)~rV25&17175599956~rV26&(-104822536642)~rV27&(-120000006000)~rV31&(-78521058632)~rV32&119999994000~rV33)
def xcg (z:wb9):=holds (coords z) qNB
def xm0:=q (k 0x4381b3cba4fc80&(-578919590)~rV1&(-98779794)~rV4&105052857808~rV5&153620432780~rV6&65038661108~rV7&(-240)~rV11&(-1969995974)~rV13&(-59814864)~rV15&(-12708981370)~rV18&(-14596233960)~rV22&25417961940~rV23&(-39620698368)~rV25&18121107429~rV26&(-108577729677)~rV27&(-80000006000)~rV31&(-57960709300)~rV32&79999994000~rV33)
def xtl (z:wb9):=holds (coords z) xm0
def jmh:=q (k 0x449e92235cee80&(-1727995620)~rV1&(-7768675878)~rV4&87424185622~rV5&139368518638~rV6&60992049102~rV7&(-71180344872)~rV11&(-781617902)~rV13&(-56021580)~rV15&(-11492019193)~rV18&(-3448098134)~rV22&22984037584~rV23&(-38008010716)~rV25&15804628458~rV26&(-99780714342)~rV27&(-80000006000)~rV31&(-80000006000)~rV32&68191711656~rV33&(-3666966334)~rV36)
def F924 (z:wb9):=holds (coords z) jmh
def VHO:=q (k 0x44afdd49300000&(-1550317264)~rV1&(-9763427674)~rV4&90893801422~rV5&144920741450~rV6&58953635918~rV7&(-240)~rV11&(-929691972)~rV15&(-5084580538)~rV18&(-21771004428)~rV22&(-110932410024)~rV23&(-48784474842)~rV25&18438018185~rV26&154642327021~rV27&1597150032~rV30&(-80000006000)~rV31&(-80000006000)~rV32&61723783492~rV33&(-1597150032)~rV34&(-2245934874)~rV36)
def VLM (z:wb9):=holds (coords z) VHO
def Xjq:=q (k 0x451bd894b00000&(-2019024548)~rV1&(-13980826816)~rV4&115368192442~rV5&125528427990~rV6&60224155308~rV7&(-80000000240)~rV11&(-9020773236)~rV18&(-37102490662)~rV22&18041545672~rV23&(-42182608836)~rV25&18551245131~rV26&(-96816945311)~rV27&4747365606~rV30&(-55144042734)~rV31&(-6000)~rV32&79999994000~rV33&(-4747365606)~rV34)
def F926 (z:wb9):=holds (coords z) Xjq
def xRB:=q (k 0x46cd0b18f36a00&(-1448353560)~rV1&(-1333082588)~rV4&94138542006~rV5&160874504402~rV6&65291275258~rV7&(-240)~rV11&(-2651869268)~rV13&(-8284590393)~rV18&(-12278085962)~rV22&16569179986~rV23&(-48722094472)~rV25&19005335583~rV26&(-100865790027)~rV27&(-79429821264)~rV31&(-73746232418)~rV32&79999994000~rV33)
def jyC (z:wb9):=holds (coords z) xRB
def jmA:=q (k 0x48532252cdf000&(-2263470596)~rV1&(-24000000000)~rV4&62646570124~rV5&181161433240~rV6&62646569724~rV7&(-240)~rV11&(-1043614418)~rV15&(-2093377763)~rV18&4186755126~rV22&4186754726~rV23&(-58459814198)~rV25&(-20591185695)~rV26&(-46242137955)~rV27&(-76465193794)~rV31&(-80000006000)~rV32&79999994000~rV33)
def F928 (z:wb9):=holds (coords z) jmA
def R929:=q (k 0x4863a960800000&(-1033796068)~rV1&(-11920031864)~rV4&134071202082~rV5&129250234470~rV6&65830359338~rV7&(-240)~rV11&(-14665598443)~rV18&(-38909645858)~rV22&29331196086~rV23&(-36499162452)~rV25&19431855624~rV26&(-114593410248)~rV27&1205241904~rV30&(-80000006000)~rV31&(-80000006000)~rV32&79999994000~rV33&(-1205241904)~rV34)
def F929 (z:wb9):=holds (coords z) R929
def jlI:=q (k 0x493bac23e10e80&(-1464519288)~rV1&(-16174915612)~rV4&84866934646~rV5&164124980402~rV6&65513343006~rV7&(-61990484638)~rV11&(-898606422)~rV15&(-8026177800)~rV18&(-3301236040)~rV22&16052354800~rV23&(-49460987406)~rV25&19658221149~rV26&(-101223918155)~rV27&(-77434375672)~rV31&(-72076291282)~rV32&79999994000~rV33)
def FvY (z:wb9):=holds (coords z) jlI
def jHc:=q (k 0x4a16a13ab4f780&(-2195080710)~rV1&(-18953112068)~rV4&81833213058~rV5&160856118274~rV6&62867413734~rV7&(-240)~rV11&(-1615216692)~rV13&(-412365524)~rV15&(-9689104149)~rV18&412408974~rV22&(-106356618370)~rV23&(-43489205436)~rV25&15042209278~rV26&154181822026~rV27&(-80000006000)~rV31&(-32682429144)~rV32&79999994000~rV33)
def F931 (z:wb9):=holds (coords z) jHc
def zvC:=q (k 0x51d498f59b7400&(-9415880646)~rV4&130838646856~rV5&(-18621614568)~rV6&78054264072~rV7&(-10000)~rV11&(-884177056)~rV13&(-365019376)~rV15&(-20573774918)~rV18&(-11636832948)~rV22&41147517836~rV23&(-36906714236)~rV25&19313617617~rV26&(-138515367525)~rV27&(-100000006000)~rV31&(-100000006000)~rV32&94428337572~rV33&(-1082548866)~rV36)
def FmY (z:wb9):=holds (coords z) zvC
def jJl:=q (k 0x51f2aa86bd1400&(-3392946534)~rV1&(-15284165260)~rV4&69462449198~rV5&197744437806~rV6&69462433198~rV7&(-10000)~rV11&(-1492064410)~rV13&(-559774802)~rV15&(-4731208599)~rV18&9462401198~rV22&(-16000)~rV23&(-60000016000)~rV25&(-8004216575)~rV26&(-51995767425)~rV27&(-48365793736)~rV31&(-60000006000)~rV32&51857224462~rV33&(-3374630938)~rV36)
def F933 (z:wb9):=holds (coords z) jJl
def VXZ:=q (k 0x5c4f50a0e12000&(-5394749368)~rV1&(-6053521350)~rV4&93371182516~rV5&211187455188~rV6&80177869026~rV7&(-240)~rV11&(-88934313)~rV18&(-13015444864)~rV22&(-400)~rV23&(-80000000400)~rV25&24774120987~rV26&(-104774120587)~rV27&(-80000006000)~rV31&(-6000)~rV32&79999994000~rV33&(-8692169454)~rV36)
def F934 (z:wb9):=holds (coords z) VXZ
def zbb:=q (k 0xde41be04290000&(-4073727925)~rV4&359512019968~rV5&480235011072~rV6&209936757760~rV7&(-144985747456)~rV11&(-4237923718)~rV15&(-46193992920)~rV18&(-57187276368)~rV22&92387985840~rV23&(-117548771920)~rV25&59660164226~rV26&(-361984907826)~rV27&(-149575262208)~rV31&(-149575262208)~rV32&419873515520~rV33&(-117893546)~rV36)
def xq0 (z:wb9):=holds (coords z) zbb
def VS6:=q (k 0x2111f405e200000&(-70739495672)~rV4&0xf83c91a592~rV5&923436113518~rV6&497401051248~rV7&(-4000)~rV11&(-142348376383)~rV18&(-284070263460)~rV22&6315437040~rV23&(-212704298482)~rV25&142035125730~rV26&(-367370298292)~rV27&(-808974286044)~rV31&(-631681682420)~rV32&754594782682~rV33)
def F936 (z:wb9):=holds (coords z) VS6
def jZX:=q (k 0x2114636ba900000&(-71037993356)~rV4&0xf818ead43c~rV5&923493937636~rV6&497265973496~rV7&(-4000)~rV11&(-142075992713)~rV18&(-284151973426)~rV22&(-142075994714)~rV23&(-213113988070)~rV25&142075980713~rV26&(-71037979355)~rV27&(-808631155660)~rV31&(-631510138462)~rV32&607624107940~rV33)
def F937 (z:wb9):=holds (coords z) jZX
def qpX:=q (k 0x3f9d78b789c9590&(-10368723011)~rV4&1658020564384~rV5&2273108932832~rV6&982782374304~rV7&(-21464940858)~rV13&(-207616317966)~rV18&(-260005554148)~rV22&415232635932~rV23&(-567549738372)~rV25&273224272466~rV26&(-1671239282702)~rV27&69611097696~rV30&(-1261226765088)~rV31&(-1261226765088)~rV32&1186755644160~rV33&(-69611097696)~rV34)
def FTv (z:wb9):=holds (coords z) qpX
def FwK:=q (k 0xb75bdc8412cb04a0&(-743952391168)~rV1&(-4561084674908)~rV4&66425308429824~rV5&94950890487424~rV6&40892050374592~rV7&(-81784100749184)~rV11&(-1242646893238)~rV15&(-6732740467862)~rV18&(-0xaf9bf918514)~rV22&0xc3f2d35392c~rV23&(-27426569438868)~rV25&0xb75bc39cd41~rV26&(-66957828294189)~rV27&(-48595782181440)~rV31&(-48595782181440)~rV32&81784100749184~rV33&(-751417289778)~rV36)
def F939 (z:wb9):=holds (coords z) FwK
def XgE:=q (k 0xb7fa5f06007f21c20&(-0xd3b4ba463c0)~rV1&(-0x9f8cdbe3f8d1)~rV4&914409412949056~rV5&0x5bf74b288d900~rV6&650997504727360~rV7&(-0x4a0285609b280)~rV11&(-0xd2dfbae93ee)~rV15&(-0x6e081a74aa36)~rV18&(-21449742927508)~rV22&0xdc1034e9546c~rV23&(-409035339433172)~rV25&0x9070302fdfa5~rV26&(-0x3bc94901e0d51)~rV27&(-714409930403648)~rV31&(-714409930403648)~rV32&0x4a0285609b280~rV33&(-0xa63dc44809c)~rV36)
def F940 (z:wb9):=holds (coords z) XgE
def qsL:=q (k 0x1e873060e0b19398e0&(-0x801a82637cbe)~rV4&0xbeb014155f260~rV5&0xd4ee84f2731c0~rV6&0x6a774279398e0~rV7&(-0x7349fba6591c0)~rV11&(-0xd1bd139d6aa)~rV15&(-546867243115350)~rV18&(-387913698939604)~rV22&0x3e2bee787c6ac~rV23&(-779232696062516)~rV25&483328061698919~rV26&(-0xc41c8a488d2f3)~rV27&(-0x5438d19c25980)~rV31&(-0x5438d19c25980)~rV32&0xd4ee84f2731c0~rV33&(-78625447542046)~rV36)
def jUP (z:wb9):=holds (coords z) qsL
def qey:=q (k 0x118ef4603b2984f1400&(-5271797243564984)~rV4&0x62b40d14becc00~rV5&0x7b721b59d16800~rV6&0x3db90dace8b400~rV7&46323430400~rV11&(-423370204539996)~rV15&(-0xf80c0eaee180c)~rV18&(-0x5f97d91f9e7e8)~rV22&8727381428416536~rV23&(-8646060537578472)~rV25&0xd0b967eb07f43~rV26&(-0x69c6260175635b)~rV27&(-0x24faff67d61800)~rV31&0x7b721b59d16800~rV33)
def F942 (z:wb9):=holds (coords z) qey
def znb:=q (k 0x11b3cc7ca895c766200&(-822823355635462)~rV4&0x71a4e7d8af4ce8~rV5&0x8097e522fe61f8~rV6&0x3e85333d732d40~rV7&(-0x2edc8cdba5c178)~rV11&(-435305513273248)~rV15&(-0xf6952618cd40e)~rV18&(-5714229980198796)~rV22&8675854391027740~rV23&(-8922049285817636)~rV25&4982684168466101~rV26&(-0x6f0b9190708411)~rV27&(-0x34981ecc05449c)~rV31&(-0x7d0a667ae65a8)~rV32&0x7d0a667ae65a80~rV33&(-324481758394654)~rV36)
def F943 (z:wb9):=holds (coords z) znb
def zpm:=q (k 0x11b3df696d7cd9cc400&(-822823355635462)~rV4&0x71a4e7d8af4ce8~rV5&0x8097e522fe61f8~rV6&0x3e85333d732d40~rV7&(-0x2edc8cdba5c178)~rV11&(-435305513273248)~rV15&(-0xf6952618cd40e)~rV18&(-5714229980198796)~rV22&8675854391027740~rV23&(-8922049285817636)~rV25&4982684168466101~rV26&(-0x6f0b9190708411)~rV27&(-0x34981ecc05449c)~rV31&(-0x7d0a667ae65a8)~rV32&0x7d0a667ae65a80~rV33&(-324481758394654)~rV36)
def VtT (z:wb9):=holds (coords z) zpm
def zmh:=q (k 0x11b40542f74afe98800&(-822823355635462)~rV4&0x71a4e7d8af4ce8~rV5&0x8097e522fe61f8~rV6&0x3e85333d732d40~rV7&(-0x2edc8cdba5c178)~rV11&(-435305513273248)~rV15&(-0xf6952618cd40e)~rV18&(-5714229980198796)~rV22&8675854391027740~rV23&(-8922049285817636)~rV25&4982684168466101~rV26&(-0x6f0b9190708411)~rV27&(-0x34981ecc05449c)~rV31&(-0x7d0a667ae65a8)~rV32&0x7d0a667ae65a80~rV33&(-324481758394654)~rV36)
def F945 (z:wb9):=holds (coords z) zmh
def jcI:=q (k 0x1302cbbc8202b65f0e0&(-0xf408967bd360)~rV1&(-730538206539231)~rV4&0x64066c2ddb8610~rV5&0x9a576156c78fd0~rV6&0x40492bb87d6230~rV7&(-0x5cd516fb9ca080)~rV11&(-667139667373477)~rV13&(-0xa641410b563ae)~rV18&(-0xef51853f35c84)~rV22&5849574219106140~rV23&(-0x2b810397129ad4)~rV25&5351060640360120~rV26&(-0x681416be8c1044)~rV27&(-0x477a80eabc47c0)~rV31&(-0x414a4aae5cbc80)~rV32&0x5cd516fb9ca080~rV33)
def F946 (z:wb9):=holds (coords z) jcI
def zpQ:=q (k 0x136e464779590f1a450&(-0x6d016c80b9b10)~rV4&0x77e9b14c6c4918~rV5&0x8ce51aa760f108~rV6&0x4133b2fcf34e88~rV7&(-0x4584395961e490)~rV11&(-336562757531819)~rV15&(-0xfb2356ef6363c)~rV18&(-6563618171424280)~rV22&8836134430600312~rV23&(-9516582896591376)~rV25&5469269286639289~rV26&(-0x74066357e291b9)~rV27&(-0x3ce32ca084b880)~rV31&(-0x3ce32ca084b880)~rV32&0x7c3a37a8dadf20~rV33&(-488367496711020)~rV36)
def F947 (z:wb9):=holds (coords z) zpQ
def wrf:=q (k 0x97ca37644a8c5d11400&(-0x996e9acd2966b)~rV4&0x3953283fe388400~rV5&0x42e5d26dc39e800~rV6&0x2172e936e1cf400~rV7&(-74777351141520384)~rV11&(-0xabf978bfaa98c)~rV15&(-0x763b8303c54904)~rV18&(-0x918cea8890fdf8)~rV22&0xec7706078a9208~rV23&(-84081360998916600)~rV25&0x97c84b581f565f~rV26&(-0x39b6de4cdc6dc67)~rV27&(-0x17e03f0901b9000)~rV31&0x42e5d26dc39e800~rV33)
def F948 (z:wb9):=holds (coords z) wrf
def zhW:=q (k 0x5d0079a5d86bcdb15a00&(-0x60ab97e3f1a62c)~rV4&0x230020c29635ba00~rV5&0x2edaff68f527be00~rV6&0x1476c80ae2d75e00~rV7&(-0x963c28f8ffd3c00)~rV11&(-0x6a82d751fd7ba4)~rV15&(-0x47d97d105e8a5cd)~rV18&(-0x58e2915a78d1066)~rV22&0x8fb2fa20bd14b9a~rV23&(-0xb7b9868d7061266)~rV25&0x5cfe26a3ab7fd42~rV26&(-0x2341da172960a6dc)~rV27&(-0xe8958b7b35e5c00)~rV31&(-0xe8958b7b35e5c00)~rV32&0x28ed9015c5aebc00~rV33)
def zM4 (z:wb9):=holds (coords z) zhW
def xQL:=q (k 0x8b3cd001eb3f4f39d400&(-0x9746ac17f308b41)~rV4&0x3114c6265b2a7500~rV5&0x3d42f96142f15a00~rV6&0x1ea17cb0a178ad00~rV7&(-0xc1a8b62ff964ba)~rV15&(-0x7bad2759e17dd08)~rV18&(-0x2fda48a7d820df0)~rV22&(-0x2ab80b200a239f0)~rV23&(-0xf2bd7c56548f2f0)~rV25&0x66ec6985d3e2ffb~rV26&(-0x10439cf9c142af0b)~rV27&(-0x12734975b9b1c800)~rV31&0x3d42f96142f15a00~rV33)
def F950 (z:wb9):=holds (coords z) xQL
def wqr:=q (k 0xa56a79616e77df20d800&(-0xa92e262af7553d)~rV4&0x3e6b290d5c590400~rV5&0x48e0fc32a9905800~rV6&0x24707e1954c82c00~rV7&(-0x10fc1e14972b7800)~rV11&(-0xbdf2ed63c630d0)~rV15&(-0x808a4f2ccc45f58)~rV18&(-0x9e9610e6e081950)~rV22&0x101149e59988beb0~rV23&(-0x145f3433bb3f6d50)~rV25&0xa56661410a0ec10~rV26&(-0x3ed82e12fef1d6c0)~rV27&(-0x19faaaf40790d800)~rV31&0x48e0fc32a9905800~rV33)
def F951 (z:wb9):=holds (coords z) wqr
def xkS:=q (k 0x2fec9ce6facef40ce7fe47f1cd00&(-0x4232de8bf9e893a1fa3800)~rV1&(-0x113a3cf0e0ad503645f30d0)~rV4&0xde2fe7c00f6db2e0225e580~rV5&0x1777e484714c0067c1b44080~rV6&0x9877bef783e835b54d922c0~rV7&(-0x130ef7def07d06b6a9b24580)~rV11&(-0x450127b77ea0ed6dc85de3)~rV15&(-0xf7b42a789172ca43ed9588)~rV18&(-0x26c1a379795723e257197b0)~rV22&0x1ef6854f122e59487db2b10~rV23&(-0x798139a871b9dc6ccfdf7b0)~rV25&0x2fec93fd832788eafcb0cc8~rV26&(-0xe75ad844193e17e8c7f5a98)~rV27&(-0xaa7c87478c183539cef9e80)~rV31&(-0xaa7c87478c183539cef9e80)~rV32&0x130ef7def07d06b6a9b24580~rV33&(-0x26a4f3d52885ee4e3a917)~rV36)
def xIR (z:wb9):=holds (coords z) xkS
def R953:=q (k 0x862842d5a4a9df9a1d16c10e7a60&(-0xa99a7fcf21f8a8fc6c9540)~rV1&(-0x7f49144bbcd0d3c1462a2d0)~rV4&0x279ebb20b878803ace4b1e00~rV5&0x47ace1d8010bf9c4bb423680~rV6&0x1ca401d1840c1b947eb37700~rV7&(-0x3e26a9b70d00600f0ceba00)~rV11&(-0xaa905cb0aeb8f6ef4f2239)~rV15&(-0x55c0d1ce64e68c0cb609203)~rV18&(-0x429f1567cf9324b8d682fa)~rV22&0xab81a39cc9cd18196c12406~rV23&(-0x11ebe797b76f4a12e7f252fa)~rV25&0x662ced04080ec68efd4ea3a~rV26&(-0x2dbeeadb9129d97f05498540)~rV27&(-0xafab94f346c64a64f97a700)~rV31&(-0xd6c326deec54ab62dc74330)~rV32&0x394803a308183728fd66ee00~rV33&(-0xbef683c975f5a535f511f1)~rV36)
def F953 (z:wb9):=holds (coords z) R953
def qBR:=q (k 0xe920e78b54204936e3cc165cde000&(-0x25b3250fb24729056a864000)~rV1&(-0x222dd0919ab0e358dc975447)~rV4&0x2e678b2d45e53d5a3aa668000~rV5&0x84313ea6cab450ed2b82a2000~rV6&0x2e678b2d45e53d5a3aa668000~rV7&0x4a4e92401295e7f4b0000~rV11&(-0x1310e819000dfda922f7f402)~rV15&0x151a7942da6d55b6ee81c0c8~rV18&(-0x2a34f285b4daab6ddd038190)~rV22&(-0x2a34f285b4daab6ddd038190)~rV23&(-0x310ada55a132e8111876a0190)~rV25&0xe9164c67b806af51bdc2a672~rV26&(-0x3a55a0cb6617fd9878b25a4e2)~rV27&(-0x1fc664c5018dde42d3724c000)~rV31&(-0x1fc664c5018dde42d3724c000)~rV32&0x3d08b1958a3c9c71a1da84000~rV33&(-0x1b8f16f01e75276461791eb6)~rV36)
def F954 (z:wb9):=holds (coords z) qBR
def FdQ:=q (k 0x2b4af7dddd2ab9268cf3f4eb343400&(-0x1156e65d1c1ecdce69ab3800)~rV1&(-0x61a016b679137c32f0ae273dc)~rV4&0xeff528232378f2dfc889d8200~rV5&0x161e7c63cff7de14a1add4ae00~rV6&0x9545b637acf21524944b73200~rV7&(-0x12a8b6c6f59e42a492896e6400)~rV11&(-0x36eee079c23f689fbca8e357)~rV15&(-0x1b619a8a4cf494958bce40004)~rV18&(-0x23ec3cd6dc9db4901ca1e4ff8)~rV22&0x36c3351499e9292b179c80008~rV23&(-0x5e8281231308ebf97caef31f8)~rV25&0x2b4aab42837390b99cb494273~rV26&(-0xf753968eca4ecf09489c8747b)~rV27&(-0x7c47d03fdd028c7b20fa21800)~rV31&(-0x7c47d03fdd028c7b20fa21800)~rV32&0xcdb11db83fd972d427231a400~rV33&(-0x33f6fea0f8d753237d16205)~rV36)
def F955 (z:wb9):=holds (coords z) FdQ
def Fbg:=q (k 0x68af8b0977e60f40592a5cf7500000&(-0x339922ef50b39c06e3ca45383)~rV4&0x3124ddb297fbb15c93ddf93500~rV5&0xf23e1ed6afe39eb245d7b04060~rV6&0x16f740e41193975139dc9e2b00~rV7&0x2ed47c3af8d8107a90b800~rV11&(-0x686e571b82f6d8e4ba37b190a)~rV18&(-0xd1fd1eb16093eeec2ba64d7ec)~rV22&0xd0dcae3705edb1c9746f63214~rV23&(-0x9e97600a134bc34a295a7f8ec)~rV25&0x68af8b0977e60f40592a5cf75~rV26&(-0x2a9004781970d361d6b63a2c89)~rV27&0x32af1538dd995d610499fb6a18~rV30&(-0x1a2d9cce86681a0b5a015b0a00)~rV31&(-0x1a2d9cce86681a0b5a015b0a00)~rV32&0x2dee81c823272ea273b93c5600~rV33&(-0x32af1538dd995d610499fb6a18)~rV34)
def F956 (z:wb9):=holds (coords z) Fbg
def FFC:=q (k 0x49b6eff7ca5bce078438502b7a00000&(-0x24632ec8d0a4a08089f87a2235)~rV4&0x22a7cfd7b7206accac059806200~rV5&0x45c4c4ac04e6d679d1979ae5c40~rV6&0x102e7af22bab8689673b63df000~rV7&0x1046b8ebfb2708012c79600~rV11&(-0x49a499aa6524e2f2ed8be30d04)~rV18&(-0x944c1b03ed047e4e718b7c57f8)~rV22&0x93493354ca49c5e5db17c61a08~rV23&(-0x6f9e7bcdf06ea2b0989e77d5f8)~rV25&0x49b6eff7ca5bce078438502b7a~rV26&(-0x1dfe7d26f4f5dfc83d306543582)~rV27&0x1191937b08467fa0e1cff1c69b4~rV30&(-0x127954e58b74e44344ca3427200)~rV31&(-0x127954e58b74e44344ca3427200)~rV32&0x205cf5e457570d12ce76c7be000~rV33&(-0x1191937b08467fa0e1cff1c69b4)~rV34)
def F957 (z:wb9):=holds (coords z) FFC
def R958:=q (k 0xa9f3574f800803cc9c2d6f5672700000&(-0x54cf33924c4bb21d2f3f7b0824c)~rV4&0x4fbdfd47e8a236987c565cb07800~rV5&0x2f34ad0f52725b57d839d9ae01018~rV6&0x2533de7737018465e7b7bc705800~rV7&0xa2e032c92701e3f8c0a67800~rV11&(-0xaa1de2b4111f36ccd289ff77ff8)~rV18&(-0x1546627a2f7ccb58fa4d60512010)~rV22&0x1543bc568223e6d99a513feefff0~rV23&(-0xff02220b4dd9d8c4d667c815810)~rV25&0xa9f3574f800803cc9c2d6f56727~rV26&(-0x4516d042b125eb7c4bcbd354bf17)~rV27&0xb081c47fc4dfea48446e7674acac~rV30&(-0x5def5091594f282a9c801dce7020)~rV31&(-0x2a8a1ed0b1a0b232949ea0402000)~rV32&0x4a67bcee6e0308cbcf6f78e0b000~rV33&(-0xb081c47fc4dfea48446e7674acac)~rV34)
def F958 (z:wb9):=holds (coords z) R958
def VPc:=q (k 0x70e16948816508470c1c80ea628e96cc00&(-0xce2fb7754a7d13ee51db175cd600)~rV1&(-0x335c883d0011f08738523b3bea00d)~rV4&0x1e8e7dcc8aeea8965b5e1a49683400~rV5&0x3c5b63507eb2bc77cd32c4a9d32200~rV6&0x17551c10da6037127ce19c0e547600~rV7&0x7fa44fb4d56ed269f6bda04800~rV11&(-0x525af3c20ff17478e858056e4776)~rV15&(-0x39cb0ddd84738c1ef3e3f1d89df00)~rV18&0x73961bbb08e7183de7c7e3b13be00~rV23&(-0x101bba5529d1c58e9e651dd340b800)~rV25&0x5f114eb6752092c3b0f05370db409~rV26&(-0x247f92b7f240b1c2966d1f8075e809)~rV27&(-0x73961bbb08e7183de7c7e3b13be00)~rV31&(-0x73961bbb08e7183de7c7e3b13be00)~rV32&0x2eaa3821b4c06e24f9c3381ca8ec00~rV33&(-0x19741e9e05803c142b24aa3e2d980)~rV36)
def F959 (z:wb9):=holds (coords z) VPc
def qVb:=q (k 0x1bc506381f355f1c06aa2febcaf65d872e000&(-0x43370ff357db06a1d776797dc5f9800)~rV1&(-0xfb5006bab32ab169a47a10f64f9d1c34)~rV4&0x5d48dee48b03596dd829656707d05000~rV5&0xf8c194c38bdad98f727d86b246875300~rV6&0x58a6d96a5c6a90dc12bebea21fa41800~rV7&(-0x11e872cc027990c7f239e02b0a0fda000)~rV11&(-0x244bab137547b7ff229f0a37732d927)~rV15&0xefa0d971c30ee2dc901fd4f22ca13c~rV18&(-0x681472d121ee6577e8ae66ecc857a78)~rV22&(-0x1df41b2e3861dc5b9203fa9e4594278)~rV23&(-0x5a861b1d3ff0aea1cbdefe4c03fd5a78)~rV25&0x1bc4683994106085e574bc7bab17b8fd~rV26&(-0x728bfff10cf4d39c3f133b73e6628e85)~rV27&(-0x4a2057a2e98c891c56aa6c4e82c3800)~rV31&0xb14db2d4b8d521b8257d7d443f483000~rV33&(-0x2f4628cd6bcea5a08d25d99d6c50521)~rV36)
def jgb (z:wb9):=holds (coords z) qVb
def jgZ:=q (k 0x48f73af24134701fb6fc9d1ef587c53f48140&(-0x65a14e0593cadac453c77c7097ea880)~rV1&(-0x4cfd4ac8fca1e7b2c1234dd6d822e55d)~rV4&0x124ff601bdb8a0b00bf18cbc4b21edf80~rV5&0x27955ba8f19e18e54da32096019d23200~rV6&0xec357cd3b06e0bc4f1c9dffe52f18d00~rV7&(-0x19fa1165f35c0184e1644d43646b5c780)~rV11&(-0x6a533af26c8720b48eb0a783429a402)~rV13&(-0x20693c1780d389e1a1ce702914c8994)~rV15&(-0x202ce630ca62e25e15031833f7fa2e26)~rV18&0x78fe91969a9c5805cb744a190c709cc~rV22&0x4059cc6194c5c4bc2a063067eff45c4c~rV23&(-0xabdbb0721ba84708c7c3af9662fd30b4)~rV25&0x35077c4fee1769a8435f158866a96c47~rV26&(-0x16196c585334b3a295f2f25eea98f5593)~rV27&(-0x1086166aa122453535a827d8806b68440)~rV31&(-0x1086166aa122453535a827d8806b68440)~rV32&0x17bea9f41b024313478432eab95cef540~rV33)
def F961 (z:wb9):=holds (coords z) jgZ
def qVG:=q (k 0x257ab1f93464cc0ec892e17548688d363b44fe9800&(-0x60c64435be0a81b0dd7ad5f872a3dedcdc00)~rV1&(-0x17f94ae34c662677ca2ef606da3e117750c4c)~rV4&0x7774bc325694f8165163a01ead8247189f900~rV5&0x1546dd1096a8498959f79be26862f5d9cede80~rV6&0x7774bc325694f8165163a01ead8247189f900~rV7&(-0xfb0240eb64eb4062be769afc69590a0cdaa00)~rV11&(-0x359d9758476bc5fc73deb06129c468dc3001)~rV15&0x507793c3d25c3f091f4e310e449a0ca4834c~rV18&(-0xa0ef2787a4b87e123e9c621c893419490698)~rV22&(-0xa0ef2787a4b87e123e9c621c893419490698)~rV23&(-0x8183aeaad0e07ff7754d6640761588ad2ff98)~rV25&0x257a7dce539fd39d1ea98a1111109f69e521f~rV26&(-0x92e047882fe943d24c23640df5ffa4edf4487)~rV27&(-0xd9be1978eb97a3cdf254616f01f0b570ef000)~rV31&(-0xd9be1978eb97a3cdf254616f01f0b570ef000)~rV32&0xeee97864ad29f02ca2c7403d5b048e313f200~rV33&(-0x2e2a68aad84e3acced8a509e90dc7bb47d9f)~rV36)
def jve (z:wb9):=holds (coords z) qVG
def VFP:=q (k 0x723412ef9f77cc7d03080722b00e185460ddf6b6d9400&(-0xcdf4945693034e08b7cd1254c29f55fe8f4ca00)~rV1&(-0x343242c459f7a7e2621c97dfd74607bd62d8f91d)~rV4&0x1e9a84f672a994e02efd9c176b3a50cf02af39800~rV5&0x3be34ba78ec40d2bd2b9917f78802bd60175b8400~rV6&0x1758d0469b12eb7c6eacd0c3053761c372f09b000~rV7&(-0x39af55a010ebc5ba5ef35286476cfa39f9c821e00)~rV11&(-0x544cdabf2c08eb469277866bbc5c6085fa1b130)~rV13&(-0x6ed84bd97698cd7d10379b6ff8412eec82bb9a)~rV15&(-0x397da170f3b92bc91c2048779df1dc2d37e0a208)~rV18&(-0x120081b91f83ea9cccc2457244b385e8c28a3f0)~rV22&0x72fb42e1e7725792384090ef3be3b85a6fc14410~rV23&(-0x10291c187c9bc6034b28c7b41179263dcbf486bf0)~rV25&0x6090ed6313708923d4188324d45f030dad79eee7~rV26&(-0x2491934aeac11987cf726204463b8d79f4c44e2f7)~rV27&(-0xdf2e8e3a10777b18ca82438069314b6bf735b800)~rV31&(-0xdf2e8e3a10777b18ca82438069314b6bf735b800)~rV32&0x2eb1a08d3625d6f8dd59a1860a6ec386e5e136000~rV33&(-0x18ba7e7ae8170b08924044a407f2c03d0607f5da)~rV36)
def F963 (z:wb9):=holds (coords z) VFP
def xgv:=q (k 0)
def xsP (z:wb9):=holds (coords z) xgv
def wg5:=t (k (-173455859680)&11709~rV1&555120~rV17&620980~rV31&632908~rV32&(-690400)~rV33)
def VlW (z:wb9):=holds (coords z) wg5
def wdy:=t (k (-43393589920)&2916~rV1&138780~rV17&156245~rV31&159227~rV32&(-171600)~rV33)
def qb9 (z:wb9):=holds (coords z) wdy
def wg6:=t (k (-43358214920)&2916~rV1&138780~rV17&155245~rV31&158227~rV32&(-172600)~rV33)
def FE3 (z:wb9):=holds (coords z) wg6
def wvP:=q (k (-346689873040)&24642~rV1&20000~rV2&(-8415800)~rV5&(-9361528)~rV6&(-1135752)~rV7&12000000~rV8&(-8028640)~rV9&(-5557986)~rV10&(-8100000)~rV12&1111110~rV17&3607940~rV31&1226099~rV32&(-1369501)~rV33)
def wvH (z:wb9):=holds (coords z) wvP
def zAq:=q (k (-0x44b448ae32680)&93175120~rV1&104094928~rV2&8851636600~rV5&2808313920~rV6&(-3900294720)~rV7&(-24000000000)~rV8&7454009600~rV9&17745886689~rV10&16200000000~rV12&3807119600~rV17&(-73710311)~rV31&3814347280~rV32&(-4687838871)~rV33)
def zzG (z:wb9):=holds (coords z) zAq
def qbe:=q (k (-0x497efeb408d80)&87101680~rV1&107738992~rV2&8698989720~rV5&2103794880~rV6&(-4167526080)~rV7&(-30720000000)~rV8&6968134400~rV9&18020494251~rV10&20736000000~rV12&4080424400~rV17&(-2563082469)~rV31&4675690320~rV32&(-4978354989)~rV33)
def qcj (z:wb9):=holds (coords z) qbe
def FXQ:=q (k (-0x44b42e30df580)&93175120~rV1&104094928~rV2&9310778800~rV5&2808313920~rV6&(-3900294720)~rV7&(-31040000000)~rV8&7454009600~rV9&17745903529~rV10&20952000000~rV12&3807119600~rV17&(-3045495511)~rV31&3814348240~rV32&(-4687839791)~rV33)
def Vdt (z:wb9):=holds (coords z) FXQ
def Vdu:=q (k (-621511843910272)&45339280~rV1&52796432~rV2&4307231600~rV5&1259356480~rV6&(-2005071680)~rV7&(-12000000000)~rV8&3627142400~rV9&8928874901~rV10&8100000000~rV12&1959732400~rV17&41450601~rV31&2093983820~rV32&(-2413249739)~rV33)
def FBo (z:wb9):=holds (coords z) Vdu
def xaJ:=q (k 5242880&(-4)~rV18&(-2)~rV22&(-8)~rV23&(-8)~rV25&rV26&7~rV27&2~rV29&(-20)~rV31&(-20)~rV32&12~rV33)
def xbX (z:wb9):=holds (coords z) xaJ
def qcr:=q (k 5242880&(-4)~rV18&(-2)~rV22&(-8)~rV23&(-8)~rV25&rV26&7~rV27&(-20)~rV31&(-20)~rV32&14~rV33)
def qdJ (z:wb9):=holds (coords z) qcr
def xmd:=q (k 5242880&(-4)~rV18&(-2)~rV22&(-10)~rV23&(-8)~rV25&rV26&11~rV27&2~rV29&(-20)~rV31&(-20)~rV32&14~rV33)
def xdi (z:wb9):=holds (coords z) xmd
end
def qU0 (z:wb9) : Prop := (F15 z/\(F240 z/\qb9 z))\/((F14 z/\F15 z)/\(VlW z/\qb9 z))\/((F15 z/\F16 z)/\(qb9 z/\FE3 z))
def zlR (z:wb9) : Prop := zD6 z\/qW0 z\/zD6 z
def F967 (z:wb9) : Prop := (F70 z/\(zuR z/\wqC z))\/(F88 z/\(wnB z/\wr5 z))\/zah z\/(F61 z/\wkX z)\/((woD z/\wh4 z)/\(we9 z/\zdx z))\/((F95 z/\wnB z)/\(wy9 z/\(wh4 z/\we9 z)))
def xD5 (z:wb9) : Prop := (F85 z/\(zLy z/\wqC z))\/(zdG z/\(zEQ z/\zun z))\/(F70 z/\(zdG z/\zun z))\/zFR z\/F95 z\/((F80 z/\F99 z)/\(qTV z/\zJI z))\/((F88 z/\zKu z)/\(qTG z/\wr5 z))\/(F81 z/\(zJi z/\wtz z))\/((F66 z/\F77 z)/\(F93 z/\wnd z))\/((F83 z/\zHR z)/\(qUA z/\zI7 z))
def jZv (z:wb9) : Prop := (F81 z/\(wtz z/\we9 z))\/(F77 z/\(wnd z/\we9 z))\/(F92 z/\we9 z)\/(F72 z/\(F84 z/\we9 z))\/(F91 z/\(zvP z/\we9 z))\/F88 z\/F40 z\/wkX z
def zPJ (z:wb9) : Prop := xM8 z\/F64 z\/(zlc z/\qye z)\/F33 z
def F971 (z:wb9) : Prop := (F70 z/\wqC z)\/(wnB z/\wr5 z)\/zah z\/wkX z\/((woD z/\wh4 z)/\(we9 z/\zdx z))\/((F95 z/\wnB z)/\(wh4 z/\we9 z))
def F972 (z:wb9) : Prop := (zLy z/\wqC z)\/(zdG z/\zEQ z)\/(F70 z/\zdG z)\/zFR z\/F95 z\/(F99 z/\(qTV z/\zJI z))\/(zKu z/\(qTG z/\wr5 z))\/(zJi z/\wtz z)\/(F66 z/\(F93 z/\wnd z))\/(zHR z/\(qUA z/\zI7 z))
def xr6 (z:wb9) : Prop := (F90 z/\ww2 z)\/(F90 z/\wkX z)\/zsm z\/(qGD z/\wnd z)\/(qGh z/\wtz z)\/(wt9 z/\(wqC z/\wh4 z))\/((woD z/\wy9 z)/\(wh4 z/\zdx z))
def zy8 (z:wb9) : Prop := F59 z\/qg5 z\/(F42 z/\qve z)\/(F48 z/\qve z)
def xWq (z:wb9) : Prop := F79 z\/wh4 z\/F342 z\/F344 z\/F192 z\/F78 z
def xnr (z:wb9) : Prop := F67 z\/(F77 z/\(wnd z/\we9 z))\/F82 z\/Fq8 z
def VQQ (z:wb9) : Prop := ((woD z/\wqC z)/\(wh4 z/\(we9 z/\zdx z)))\/((qpk z/\wnd z)/\(wh4 z/\we9 z))\/(F68 z/\wkX z)\/(qo4 z/\ww2 z)\/zsm z
def F978 (z:wb9) : Prop := xsP z\/xsP z\/xsP z
def Vzg (z:wb9) : Prop := ((F15 z/\F240 z)/\(wyT z/\qb9 z))\/((F14 z/\F15 z)/\(wyT z/\(VlW z/\qb9 z)))\/((F15 z/\F16 z)/\(wyT z/\(qb9 z/\FE3 z)))
def xKC (z:wb9) : Prop := F124 z\/F128 z
def qpA (z:wb9) : Prop := F123 z\/F119 z
def F982 (z:wb9) : Prop := zFr z\/zFr z\/qGw z
def F983 (z:wb9) : Prop := wkX z\/(woD z/\wh4 z)
def F984 (z:wb9) : Prop := (F70 z/\(zuR z/\wqC z))\/(F88 z/\(wnB z/\wr5 z))\/zah z\/(F61 z/\wkX z)\/(woD z/\(zl1 z/\we9 z))\/((F95 z/\wnB z)/\(wy9 z/\we9 z))
def F985 (z:wb9) : Prop := (F81 z/\(wtz z/\we9 z))\/(F77 z/\(wnd z/\we9 z))\/(F92 z/\(zDG z/\we9 z))\/(F72 z/\(F84 z/\we9 z))\/(F91 z/\(zvP z/\we9 z))\/F88 z\/F40 z\/wkX z
def jll (z:wb9) : Prop := (zFr z/\zGk z)\/(zFr z/\zGk z)\/qGw z
def F987 (z:wb9) : Prop := (xtU z/\(zF7 z/\qdO z))\/(zF7 z/\qdO z)\/(xtU z/\jb9 z)
def F988 (z:wb9) : Prop := (F70 z/\wqC z)\/(F88 z/\(wnB z/\wr5 z))\/zah z\/wkX z\/((woD z/\zl1 z)/\(wh4 z/\we9 z))\/((F95 z/\wnB z)/\(wy9 z/\(wh4 z/\we9 z)))
def F989 (z:wb9) : Prop := (zLy z/\wqC z)\/(zdG z/\(zEQ z/\zun z))\/(F70 z/\(zdG z/\zun z))\/zFR z\/F95 z\/(F99 z/\(qTV z/\zJI z))\/((F88 z/\zKu z)/\(qTG z/\wr5 z))\/(F81 z/\(zJi z/\wtz z))\/((F66 z/\F77 z)/\(F93 z/\wnd z))\/(zHR z/\(qUA z/\zI7 z))
def F990 (z:wb9) : Prop := (F81 z/\(wtz z/\we9 z))\/(F77 z/\(wnd z/\we9 z))\/(F92 z/\we9 z)\/(F72 z/\we9 z)\/(F91 z/\(zvP z/\we9 z))\/F88 z\/F40 z\/wkX z
def VE9 (z:wb9) : Prop := zGk z\/zGk z\/qGw z
def Fdw (z:wb9) : Prop := (F90 z/\ww2 z)\/(F90 z/\wkX z)\/zsm z\/(qGD z/\wnd z)\/(qGh z/\wtz z)\/(wt9 z/\(wqC z/\wh4 z))\/(woD z/\(wy9 z/\wh4 z))
def F993 (z:wb9) : Prop := qg5 z\/(F26 z/\FYq z)\/F26 z\/F44 z
def xA2 (z:wb9) : Prop := (zF7 z/\qdO z)\/(zF7 z/\qdO z)\/jb9 z
def VIS (z:wb9) : Prop := (zFr z/\zGk z)\/(zFr z/\(zGk z/\qW0 z))\/qGw z
def Xip (z:wb9) : Prop := ((woD z/\wqC z)/\(wh4 z/\we9 z))\/((qpk z/\wnd z)/\(wh4 z/\we9 z))\/(F68 z/\wkX z)\/(qo4 z/\ww2 z)\/zsm z
def jEV (z:wb9) : Prop := zF7 z\/zF7 z\/jb9 z
def XiQ (z:wb9) : Prop := (woD z/\(wqC z/\wh4 z))\/(qpk z/\(wnd z/\wh4 z))\/(F68 z/\wkX z)\/(qo4 z/\ww2 z)\/zsm z
def VXl (z:wb9) : Prop := (F70 z/\wqC z)\/(F88 z/\(wnB z/\wr5 z))\/zah z\/(F61 z/\wkX z)\/((woD z/\zl1 z)/\(wh4 z/\(we9 z/\zdx z)))\/((F95 z/\wnB z)/\(wy9 z/\(wh4 z/\we9 z)))
def FyC (z:wb9) : Prop := (F81 z/\(wtz z/\we9 z))\/(F77 z/\(wnd z/\we9 z))\/(F92 z/\(zDG z/\we9 z))\/(F84 z/\(ww2 z/\we9 z))\/(F91 z/\(zvP z/\we9 z))\/F88 z\/F40 z\/wkX z
def wrH (z:wb9) : Prop := zD6 z\/qW0 z\/(zD6 z/\xsW z)
def FMl (z:wb9) : Prop := (F70 z/\zuR z)\/(F88 z/\(wnB z/\wr5 z))\/zah z\/(F61 z/\(F73 z/\wkX z))\/((woD z/\zl1 z)/\(wh4 z/\zdx z))\/((F95 z/\wnB z)/\(wy9 z/\wh4 z))
def FAr (z:wb9) : Prop := F85 z\/zEQ z\/F70 z\/zFR z\/F95 z\/F80 z\/(F88 z/\wr5 z)\/F81 z\/F77 z\/F83 z
def F1004 (z:wb9) : Prop := (zLy z/\wqC z)\/(zdG z/\zEQ z)\/(F70 z/\zdG z)\/zFR z\/F95 z\/(F99 z/\(qTV z/\zJI z))\/(zKu z/\(qTG z/\wr5 z))\/(zJi z/\wtz z)\/(F93 z/\wnd z)\/(zHR z/\(qUA z/\zI7 z))
def zqx (z:wb9) : Prop := F255 z\/(F22 z/\F25 z)\/F22 z
def Vwn (z:wb9) : Prop := (F15 z/\qb9 z)\/(F15 z/\qb9 z)\/(F15 z/\qb9 z)
def jwL (z:wb9) : Prop := (F90 z/\ww2 z)\/(F90 z/\wkX z)\/zsm z\/(qGD z/\wnd z)\/(qGh z/\wtz z)\/((wt9 z/\wqC z)/\(wh4 z/\we9 z))\/((woD z/\wy9 z)/\(wh4 z/\we9 z))
def F1008 (z:wb9) : Prop := zF7 z\/zF7 z\/xMo z
def FSA (z:wb9) : Prop := ((woD z/\wqC z)/\(wh4 z/\we9 z))\/((qpk z/\wnd z)/\(wh4 z/\we9 z))\/(F68 z/\(F86 z/\wkX z))\/(qo4 z/\ww2 z)\/zsm z
def zVY (z:wb9) : Prop := (zGk z/\zD6 z)\/(zGk z/\qW0 z)\/(zD6 z/\qGw z)
def zwV (z:wb9) : Prop := (zF7 z/\qdO z)\/(VFQ z/\(zF7 z/\qdO z))\/xMo z
def xGY (z:wb9) : Prop := wkX z\/(woD z/\wnd z)
def qiO (z:wb9) : Prop := (zFr z/\(zGk z/\zD6 z))\/(zFr z/\(zGk z/\qW0 z))\/(zD6 z/\(qGw z/\xsW z))
def qRl (z:wb9) : Prop := (zFr z/\zGk z)\/(zFr z/\zGk z)\/(qGw z/\xsW z)
def xK2 (z:wb9) : Prop := (F70 z/\(zuR z/\wqC z))\/(F88 z/\(wnB z/\wr5 z))\/zah z\/(F61 z/\(zSp z/\wkX z))\/((woD z/\zl1 z)/\(wh4 z/\(we9 z/\zdx z)))\/((F95 z/\wnB z)/\(wy9 z/\(wh4 z/\we9 z)))
def FiF (z:wb9) : Prop := ((F85 z/\zq3 z)/\(zLy z/\wqC z))\/(zdG z/\(zEQ z/\zun z))\/(F70 z/\(zdG z/\zun z))\/zFR z\/F95 z\/((F80 z/\F99 z)/\(qTV z/\zJI z))\/((F88 z/\zq3 z)/\(zKu z/\(qTG z/\wr5 z)))\/((F81 z/\F97 z)/\(zJi z/\wtz z))\/(F66 z/\(F77 z/\wnd z))\/((F83 z/\F97 z)/\(zHR z/\(qUA z/\zI7 z)))
def F1017 (z:wb9) : Prop := (F81 z/\(wtz z/\we9 z))\/(F77 z/\(wnd z/\we9 z))\/(F92 z/\we9 z)\/(F84 z/\we9 z)\/(F91 z/\we9 z)\/F88 z\/F40 z\/wkX z
def Fo9 (z:wb9) : Prop := (F70 z/\wqC z)\/(wnB z/\wr5 z)\/zah z\/wkX z\/((woD z/\wh4 z)/\(we9 z/\zdx z))\/((F95 z/\wnB z)/\(wy9 z/\(wh4 z/\we9 z)))
def jAT (z:wb9) : Prop := (zq3 z/\(zLy z/\wqC z))\/(zdG z/\zEQ z)\/(F70 z/\zdG z)\/zFR z\/F95 z\/((F89 z/\F99 z)/\(qTV z/\zJI z))\/((zq3 z/\zKu z)/\(qTG z/\wr5 z))\/(zJi z/\wtz z)\/(F66 z/\(F89 z/\wnd z))\/(zHR z/\(qUA z/\zI7 z))
def FQC (z:wb9) : Prop := (F70 z/\zuR z)\/(wnB z/\wr5 z)\/zah z\/zSp z\/((woD z/\zl1 z)/\(wh4 z/\zdx z))\/(wnB z/\(wy9 z/\wh4 z))
def jrr (z:wb9) : Prop := (F70 z/\(zuR z/\wqC z))\/(F88 z/\(wnB z/\wr5 z))\/zah z\/(F61 z/\wkX z)\/((woD z/\zl1 z)/\(wh4 z/\(we9 z/\zdx z)))\/((F95 z/\wnB z)/\(wy9 z/\(wh4 z/\we9 z)))
def jhn (z:wb9) : Prop := ((F85 z/\zq3 z)/\(zLy z/\wqC z))\/(zdG z/\(zEQ z/\zun z))\/(F70 z/\(zdG z/\zun z))\/zFR z\/F95 z\/((F80 z/\F89 z)/\(F99 z/\zJI z))\/((F88 z/\zq3 z)/\(zKu z/\wr5 z))\/((F81 z/\F97 z)/\(zJi z/\wtz z))\/((F66 z/\F77 z)/\(F89 z/\wnd z))\/((F83 z/\F97 z)/\(zHR z/\zI7 z))
def VyJ (z:wb9) : Prop := (F70 z/\(zuR z/\wqC z))\/(F88 z/\(wnB z/\wr5 z))\/zah z\/(F61 z/\(F73 z/\wkX z))\/((woD z/\zl1 z)/\(wh4 z/\(we9 z/\zdx z)))\/((F95 z/\wnB z)/\(wy9 z/\(wh4 z/\we9 z)))
def Fwo (z:wb9) : Prop := ((F85 z/\zq3 z)/\(zLy z/\wqC z))\/(zdG z/\(zEQ z/\zun z))\/(F70 z/\(zdG z/\zun z))\/zFR z\/F95 z\/((F80 z/\F89 z)/\(F99 z/\zJI z))\/((F88 z/\zq3 z)/\(zKu z/\wr5 z))\/((F81 z/\F97 z)/\(zJi z/\wtz z))\/((F66 z/\F77 z)/\(F89 z/\(F93 z/\wnd z)))\/((F83 z/\F97 z)/\(zHR z/\zI7 z))
def qqH (z:wb9) : Prop := zaH z\/F96 z\/wt9 z
def Vrg (z:wb9) : Prop := xM8 z\/F64 z\/qye z\/F33 z
def Vv3 (z:wb9) : Prop := ((woD z/\zl1 z)/\(wh4 z/\(we9 z/\zdx z)))\/((F95 z/\wnB z)/\(wy9 z/\(wh4 z/\we9 z)))\/(F88 z/\(wnB z/\wr5 z))\/wkX z\/zah z\/(F70 z/\wqC z)
def Vfa (z:wb9) : Prop := ((F66 z/\F77 z)/\(F89 z/\wnd z))\/(F97 z/\(zHR z/\zI7 z))\/(F89 z/\(F99 z/\zJI z))\/((F81 z/\F97 z)/\(zJi z/\wtz z))\/(zq3 z/\(zLy z/\wqC z))\/F95 z\/(F70 z/\(zdG z/\zun z))\/(zdG z/\(zEQ z/\zun z))\/zFR z\/((F88 z/\zq3 z)/\(zKu z/\wr5 z))
def xGg (z:wb9) : Prop := wkX z\/(F81 z/\(wtz z/\we9 z))\/(F77 z/\(wnd z/\we9 z))\/(zDG z/\we9 z)\/(ww2 z/\we9 z)\/(F91 z/\(zvP z/\we9 z))\/F40 z\/F88 z
def xFC (z:wb9) : Prop := F33 z\/(zlc z/\qye z)\/xM8 z\/F64 z
def jpy (z:wb9) : Prop := F64 z\/xM8 z\/F32 z\/(xSF z/\F232 z)\/(xSF z/\(zNb z/\qye z))
def FiD (z:wb9) : Prop := ((woD z/\zl1 z)/\(wh4 z/\zdx z))\/((F95 z/\wnB z)/\(wy9 z/\wh4 z))\/(wnB z/\wr5 z)\/wkX z\/zah z\/(F70 z/\wqC z)
def FTb (z:wb9) : Prop := (F66 z/\(F93 z/\wnd z))\/(zHR z/\(qUA z/\zI7 z))\/(F99 z/\(qTV z/\zJI z))\/(zJi z/\wtz z)\/(zLy z/\wqC z)\/F95 z\/(F70 z/\zdG z)\/(zdG z/\zEQ z)\/zFR z\/(zKu z/\(qTG z/\wr5 z))
def Vhe (z:wb9) : Prop := (woD z/\(wh4 z/\we9 z))\/((F95 z/\wnB z)/\(wy9 z/\(wh4 z/\we9 z)))\/(F88 z/\(wnB z/\wr5 z))\/(F61 z/\wkX z)\/zah z\/(F70 z/\wqC z)
def VcH (z:wb9) : Prop := ((F66 z/\F77 z)/\(F89 z/\wnd z))\/((F83 z/\F97 z)/\(zHR z/\zI7 z))\/((F80 z/\F89 z)/\(F99 z/\zJI z))\/((F81 z/\F97 z)/\(zJi z/\wtz z))\/((F85 z/\zq3 z)/\(zLy z/\wqC z))\/F95 z\/(F70 z/\(zdG z/\zun z))\/(zdG z/\(zEQ z/\zun z))\/zFR z\/((F88 z/\zq3 z)/\(zKu z/\wr5 z))
def FM2 (z:wb9) : Prop := F283 z\/xsP z\/FXi z
def FWN (z:wb9) : Prop := F64 z\/xM8 z\/F32 z\/(xSF z/\F232 z)\/(xSF z/\qye z)
def Vrv (z:wb9) : Prop := (woD z/\(wh4 z/\we9 z))\/((F95 z/\wnB z)/\(wy9 z/\(wh4 z/\we9 z)))\/(wnB z/\wr5 z)\/wkX z\/zah z\/(F70 z/\wqC z)
def FC3 (z:wb9) : Prop := (F66 z/\(F93 z/\wnd z))\/(F97 z/\(zHR z/\zI7 z))\/(F99 z/\zJI z)\/(F97 z/\(zJi z/\wtz z))\/(zq3 z/\(zLy z/\wqC z))\/F95 z\/(F70 z/\zdG z)\/(zdG z/\zEQ z)\/zFR z\/(zq3 z/\(zKu z/\wr5 z))
def VzQ (z:wb9) : Prop := (F70 z/\wqC z)\/(F88 z/\(wnB z/\wr5 z))\/zah z\/wkX z\/((woD z/\zl1 z)/\(wh4 z/\(we9 z/\zdx z)))\/((F95 z/\wnB z)/\(wy9 z/\(wh4 z/\we9 z)))
def jAI (z:wb9) : Prop := (zq3 z/\(zLy z/\wqC z))\/(zdG z/\(zEQ z/\zun z))\/(F70 z/\(zdG z/\zun z))\/zFR z\/F95 z\/(F89 z/\(F99 z/\zJI z))\/((F88 z/\zq3 z)/\(zKu z/\wr5 z))\/((F81 z/\F97 z)/\(zJi z/\wtz z))\/((F66 z/\F77 z)/\(F89 z/\wnd z))\/(F97 z/\(zHR z/\zI7 z))
def FtV (z:wb9) : Prop := ((F85 z/\zq3 z)/\(zLy z/\wqC z))\/(zdG z/\(zEQ z/\zun z))\/(F70 z/\(zdG z/\zun z))\/zFR z\/F95 z\/(F80 z/\(F99 z/\zJI z))\/((F88 z/\zq3 z)/\(zKu z/\wr5 z))\/((F81 z/\F97 z)/\(zJi z/\wtz z))\/((F66 z/\F77 z)/\(F93 z/\wnd z))\/((F83 z/\F97 z)/\(zHR z/\zI7 z))
def F1043 (z:wb9) : Prop := (F70 z/\zuR z)\/(wnB z/\wr5 z)\/zah z\/(F61 z/\zSp z)\/((woD z/\zl1 z)/\(wh4 z/\(we9 z/\zdx z)))\/((wnB z/\wy9 z)/\(wh4 z/\we9 z))
def F1044 (z:wb9) : Prop := (zq3 z/\(zLy z/\wqC z))\/(zdG z/\zEQ z)\/(F70 z/\zdG z)\/zFR z\/F95 z\/(F99 z/\zJI z)\/(zq3 z/\(zKu z/\wr5 z))\/(F97 z/\(zJi z/\wtz z))\/(F66 z/\wnd z)\/(F97 z/\(zHR z/\zI7 z))
def jez (z:wb9) : Prop := F255 z\/(F22 z/\F25 z)\/(F22 z/\F47 z)
def F1046 (z:wb9) : Prop := zD6 z\/xsP z\/zD6 z
def F1047 (z:wb9) : Prop := (xtU z/\zF7 z)\/zF7 z\/xtU z
def Fip (z:wb9) : Prop := jrX z\/(F22 z/\F25 z)\/F22 z
def qZS (z:wb9) : Prop := (zFr z/\zD6 z)\/(zFr z/\qW0 z)\/zD6 z
def jko (z:wb9) : Prop := (F90 z/\ww2 z)\/(F90 z/\wkX z)\/zsm z\/(qGD z/\wnd z)\/(qGh z/\wtz z)\/((wt9 z/\wqC z)/\(wh4 z/\we9 z))\/((woD z/\wy9 z)/\(wh4 z/\(we9 z/\zdx z)))
def F1051 (z:wb9) : Prop := (zF7 z/\qdO z)\/(zF7 z/\qdO z)\/xMo z
def F1052 (z:wb9) : Prop := (F90 z/\ww2 z)\/(F90 z/\wkX z)\/zsm z\/(F74 z/\(qGD z/\wnd z))\/(F81 z/\qGh z)\/((wt9 z/\wqC z)/\(wh4 z/\we9 z))\/((woD z/\wy9 z)/\(wh4 z/\(we9 z/\zdx z)))
def F1053 (z:wb9) : Prop := zF7 z\/zF7 z\/xsP z
def F1054 (z:wb9) : Prop := (F71 z/\(F90 z/\ww2 z))\/(F64 z/\(F90 z/\wkX z))\/zsm z\/(qGD z/\wnd z)\/(F81 z/\qGh z)\/((wt9 z/\wqC z)/\(wh4 z/\we9 z))\/((woD z/\wy9 z)/\(wh4 z/\(we9 z/\zdx z)))
def FDd (z:wb9) : Prop := F51 z\/F241 z\/(F23 z/\(F49 z/\F58 z))\/FO7 z\/(F48 z/\F57 z)\/F50 z
def jIn (z:wb9) : Prop := qg5 z\/(F26 z/\FYq z)\/(F23 z/\F26 z)\/F44 z
def zRH (z:wb9) : Prop := F59 z\/qg5 z\/(F48 z/\qve z)\/(F42 z/\qve z)
def xeV (z:wb9) : Prop := (F77 z/\we9 z)\/F67 z\/F82 z\/Fq8 z
def xao (z:wb9) : Prop := qg5 z\/(F23 z/\F26 z)\/(F26 z/\FYq z)\/F44 z
def FwY (z:wb9) : Prop := F51 z\/F241 z\/(F49 z/\F58 z)\/FO7 z\/(F48 z/\F57 z)\/F50 z
def jmY (z:wb9) : Prop := ((woD z/\wqC z)/\(wh4 z/\(we9 z/\zdx z)))\/((qpk z/\wnd z)/\(wh4 z/\we9 z))\/(F68 z/\(F86 z/\wkX z))\/(F72 z/\(qo4 z/\ww2 z))\/zsm z
def qSa (z:wb9) : Prop := ((woD z/\wqC z)/\(wh4 z/\(we9 z/\zdx z)))\/((qpk z/\wnd z)/\(wh4 z/\we9 z))\/(F68 z/\(F86 z/\wkX z))\/(qo4 z/\ww2 z)\/zsm z
def F1063 (z:wb9) : Prop := ((woD z/\wh4 z)/\(we9 z/\zdx z))\/((qpk z/\wnd z)/\(wh4 z/\we9 z))\/(F68 z/\(F86 z/\wkX z))\/(qo4 z/\ww2 z)\/zsm z
def F1064 (z:wb9) : Prop := (woD z/\(wqC z/\zdx z))\/(qpk z/\wnd z)\/(F68 z/\wkX z)\/(qo4 z/\ww2 z)\/zsm z
def F1065 (z:wb9) : Prop := ((woD z/\wqC z)/\(wh4 z/\(we9 z/\zdx z)))\/((qpk z/\wnd z)/\(wh4 z/\we9 z))\/((F68 z/\F69 z)/\(F86 z/\wkX z))\/(F72 z/\(qo4 z/\ww2 z))\/zsm z
def FUv (z:wb9) : Prop := (zFr z/\(zGk z/\zD6 z))\/(zFr z/\zGk z)\/(zD6 z/\(qGw z/\xsW z))
def qYa (z:wb9) : Prop := qg5 z\/F76 z\/(F63 z/\F310 z)\/(F53 z/\F63 z)
def xxT (z:wb9) : Prop := xSa z\/F52 z\/(F41 z/\qou z)\/(F41 z/\zlc z)\/F55 z\/zNb z
def qNH (z:wb9) : Prop := F60 z\/F236 z\/F45 z\/(xSF z/\zNb z)\/(F56 z/\zlc z)\/((F36 z/\F54 z)/\(VDP z/\zlc z))\/(F36 z/\(VDP z/\zlc z))\/(F36 z/\(zlc z/\Fea z))\/(F37 z/\(zlc z/\qye z))
def jCQ (z:wb9) : Prop := F60 z\/F236 z\/F45 z\/(xSF z/\zNb z)\/(F56 z/\zlc z)\/((F36 z/\F54 z)/\(VDP z/\zlc z))\/(F36 z/\(VDP z/\zlc z))\/(F36 z/\zlc z)\/(F37 z/\(zlc z/\qye z))
def F1071 (z:wb9) : Prop := (zq3 z/\(zLy z/\wqC z))\/(zdG z/\(zEQ z/\zun z))\/(F70 z/\(zdG z/\zun z))\/zFR z\/F95 z\/(F99 z/\zJI z)\/((F88 z/\zq3 z)/\(zKu z/\wr5 z))\/((F81 z/\F97 z)/\(zJi z/\wtz z))\/((F66 z/\F77 z)/\(F93 z/\wnd z))\/(F97 z/\(zHR z/\zI7 z))
def F1072 (z:wb9) : Prop := (F81 z/\(wtz z/\we9 z))\/(F77 z/\(wnd z/\we9 z))\/(F92 z/\(zDG z/\we9 z))\/(ww2 z/\we9 z)\/(F91 z/\(zvP z/\we9 z))\/F88 z\/F40 z\/wkX z
def Vke (z:wb9) : Prop := (F70 z/\wqC z)\/(F88 z/\(wnB z/\wr5 z))\/zah z\/wkX z\/((woD z/\zl1 z)/\(wh4 z/\zdx z))\/((F95 z/\wnB z)/\(wy9 z/\wh4 z))
def F1074 (z:wb9) : Prop := (zLy z/\wqC z)\/(zdG z/\(zEQ z/\zun z))\/(F70 z/\(zdG z/\zun z))\/zFR z\/F95 z\/(F99 z/\(qTV z/\zJI z))\/((F88 z/\zKu z)/\(qTG z/\wr5 z))\/(F81 z/\(zJi z/\wtz z))\/(F77 z/\(F93 z/\wnd z))\/(zHR z/\(qUA z/\zI7 z))
def F1075 (z:wb9) : Prop := (F81 z/\wtz z)\/(F77 z/\wnd z)\/F92 z\/(F72 z/\F84 z)\/(F91 z/\zvP z)\/F88 z\/F40 z\/wkX z
def F1076 (z:wb9) : Prop := (zq3 z/\(zLy z/\wqC z))\/(zdG z/\zEQ z)\/(F70 z/\zdG z)\/zFR z\/F95 z\/(F99 z/\zJI z)\/(zq3 z/\(zKu z/\wr5 z))\/(F97 z/\(zJi z/\wtz z))\/(F66 z/\(F93 z/\wnd z))\/(F97 z/\(zHR z/\zI7 z))
def F1077 (z:wb9) : Prop := xPJ z\/F24 z
def jj5 (z:wb9) : Prop := zah z\/((F61 z/\F73 z)/\(zSp z/\wkX z))\/((woD z/\zl1 z)/\(wh4 z/\we9 z))\/(F70 z/\zuR z)\/((wnB z/\wy9 z)/\(wh4 z/\we9 z))\/(wnB z/\wr5 z)
def qvw (z:wb9) : Prop := F61 z\/Fwh z\/(F188 z/\zah z)
def zql (z:wb9) : Prop := wzv z\/F98 z\/F70 z
def qFH (z:wb9) : Prop := F61 z\/F39 z\/F223 z
def F1082 (z:wb9) : Prop := zah z\/zSp z\/(woD z/\zl1 z)\/(F70 z/\zuR z)\/(wnB z/\wy9 z)\/(wnB z/\wr5 z)
def FjF (z:wb9) : Prop := zah z\/wkX z\/(woD z/\(zl1 z/\wh4 z))\/(F70 z/\(zuR z/\wqC z))\/(wnB z/\(wy9 z/\wh4 z))\/(wnB z/\wr5 z)
def F1084 (z:wb9) : Prop := zah z\/(F61 z/\wkX z)\/(woD z/\(zl1 z/\wh4 z))\/(F70 z/\zuR z)\/(wnB z/\(wy9 z/\wh4 z))\/(wnB z/\wr5 z)
def FQr (z:wb9) : Prop := zFr z\/xsW z
def FEF (z:wb9) : Prop := (F90 z/\ww2 z)\/(qGh z/\wtz z)\/((wt9 z/\wqC z)/\(wh4 z/\we9 z))\/((woD z/\wy9 z)/\(wh4 z/\we9 z))\/(F90 z/\wkX z)\/(qGD z/\wnd z)\/zsm z
def zEJ (z:wb9) : Prop := we9 z\/F211 z\/F38 z
def xgt (z:wb9) : Prop := (zF7 z/\qdO z)\/(zF7 z/\qdO z)\/(jb9 z/\xMo z)
def zHJ (z:wb9) : Prop := F59 z\/(F42 z/\qve z)\/qve z\/qg5 z
def ze8 (z:wb9) : Prop := F59 z\/(F42 z/\qve z)\/(F48 z/\qve z)\/qg5 z
def F1091 (z:wb9) : Prop := ((woD z/\wqC z)/\(wh4 z/\we9 z))\/(wnd z/\(wh4 z/\we9 z))\/zsm z\/(F86 z/\wkX z)\/ww2 z
def jcP (z:wb9) : Prop := wkX z\/(woD z/\(wnd z/\wh4 z))
def xEv (z:wb9) : Prop := zah z\/wkX z\/((woD z/\zl1 z)/\(wh4 z/\we9 z))\/(F70 z/\(zuR z/\wqC z))\/((wnB z/\wy9 z)/\(wh4 z/\we9 z))\/(wnB z/\wr5 z)
def xYc (z:wb9) : Prop := F59 z\/qve z\/qve z\/qg5 z
def FPm (z:wb9) : Prop := (zFr z/\(zGk z/\zD6 z))\/(zFr z/\zGk z)\/(zD6 z/\qGw z)
def F1096 (z:wb9) : Prop := F219 z\/F62 z\/F214 z
def jJZ (z:wb9) : Prop := F75 z\/F217 z\/(F59 z/\F308 z)
def F1098 (z:wb9) : Prop := zah z\/(zSp z/\wkX z)\/((woD z/\zl1 z)/\(wh4 z/\we9 z))\/(F70 z/\zuR z)\/((wnB z/\wy9 z)/\(wh4 z/\we9 z))\/(wnB z/\wr5 z)
def zH6 (z:wb9) : Prop := (zGk z/\zD6 z)\/(zGk z/\qW0 z)\/(zD6 z/\(qGw z/\xsW z))
def xIT (z:wb9) : Prop := zah z\/(F61 z/\(zSp z/\wkX z))\/(woD z/\(zl1 z/\wh4 z))\/(F70 z/\zuR z)\/(wnB z/\(wy9 z/\wh4 z))\/(wnB z/\wr5 z)
def F1101 (z:wb9) : Prop := zah z\/(zSp z/\wkX z)\/((xS7 z/\woD z)/\(wh4 z/\we9 z))\/(F70 z/\zuR z)\/((F95 z/\wnB z)/\(wh4 z/\we9 z))\/wnB z
def F1102 (z:wb9) : Prop := zah z\/(zSp z/\wkX z)\/(xS7 z/\(woD z/\wh4 z))\/(F70 z/\zuR z)\/(F95 z/\(wnB z/\wh4 z))\/wnB z
def FUR (z:wb9) : Prop := zah z\/(F61 z/\(F73 z/\wkX z))\/((xS7 z/\woD z)/\(wh4 z/\we9 z))\/(F70 z/\wqC z)\/((F95 z/\wnB z)/\(wh4 z/\we9 z))\/(F88 z/\(wnB z/\wr5 z))
def jId (z:wb9) : Prop := (zdG z/\(zEQ z/\zun z))\/(F70 z/\(zdG z/\zun z))\/zFR z\/((F66 z/\F77 z)/\(F89 z/\wnd z))\/((F85 z/\zq3 z)/\(zLy z/\wqC z))\/((F88 z/\zq3 z)/\(zKu z/\wr5 z))\/((F81 z/\F97 z)/\(zJi z/\wtz z))\/((F83 z/\F97 z)/\(zHR z/\zI7 z))\/((F80 z/\F89 z)/\(F99 z/\zJI z))\/F95 z
def jy2 (z:wb9) : Prop := F88 z\/F40 z\/((F81 z/\F94 z)/\(wtz z/\we9 z))\/((F77 z/\F87 z)/\(wnd z/\we9 z))\/(F92 z/\(zDG z/\we9 z))\/(F84 z/\(ww2 z/\we9 z))\/(F91 z/\(zvP z/\we9 z))\/wkX z
def VyE (z:wb9) : Prop := zah z\/(F61 z/\wkX z)\/((xS7 z/\woD z)/\(wh4 z/\we9 z))\/(F70 z/\wqC z)\/((F95 z/\wnB z)/\(wh4 z/\we9 z))\/(F88 z/\(wnB z/\wr5 z))
def FBV (z:wb9) : Prop := (zdG z/\(zEQ z/\zun z))\/(F70 z/\(zdG z/\zun z))\/zFR z\/((F66 z/\F77 z)/\(F93 z/\wnd z))\/(F85 z/\(zLy z/\wqC z))\/((F88 z/\zKu z)/\(qTG z/\wr5 z))\/(F81 z/\(zJi z/\wtz z))\/((F83 z/\zHR z)/\(qUA z/\zI7 z))\/((F80 z/\F99 z)/\(qTV z/\zJI z))\/F95 z
def FAE (z:wb9) : Prop := F88 z\/F40 z\/(F81 z/\(wtz z/\we9 z))\/(F77 z/\(wnd z/\we9 z))\/(F92 z/\(zDG z/\we9 z))\/(F72 z/\(ww2 z/\we9 z))\/(F91 z/\(zvP z/\we9 z))\/wkX z
def VCu (z:wb9) : Prop := zah z\/(F61 z/\wkX z)\/((woD z/\zl1 z)/\(wh4 z/\we9 z))\/(F70 z/\zuR z)\/((wnB z/\wy9 z)/\(wh4 z/\we9 z))\/(wnB z/\wr5 z)
def xfu (z:wb9) : Prop := (F90 z/\ww2 z)\/(qGh z/\wtz z)\/((wt9 z/\wqC z)/\(wh4 z/\we9 z))\/(woD z/\(wh4 z/\we9 z))\/(F90 z/\wkX z)\/(qGD z/\wnd z)\/zsm z
def zNS (z:wb9) : Prop := qdO z\/(VFQ z/\qdO z)\/xMo z
def ql7 (z:wb9) : Prop := ((woD z/\wqC z)/\(wh4 z/\we9 z))\/((qpk z/\wnd z)/\(wh4 z/\we9 z))\/zsm z\/(F68 z/\(F86 z/\wkX z))\/(qo4 z/\ww2 z)
def F1113 (z:wb9) : Prop := (woD z/\(wqC z/\wh4 z))\/(qpk z/\(wnd z/\wh4 z))\/zsm z\/(F68 z/\wkX z)\/(qo4 z/\ww2 z)
def FHA (z:wb9) : Prop := wkX z\/(woD z/\(wnd z/\zdx z))
def joS (z:wb9) : Prop := wkX z\/(woD z/\(wh4 z/\zdx z))
def qRM (z:wb9) : Prop := zah z\/(F61 z/\(F73 z/\zSp z))\/((woD z/\zl1 z)/\(wh4 z/\(we9 z/\zdx z)))\/(F70 z/\zuR z)\/((wnB z/\wy9 z)/\(wh4 z/\we9 z))\/(wnB z/\wr5 z)
def FPp (z:wb9) : Prop := (zFr z/\zD6 z)\/(zFr z/\qW0 z)\/(zD6 z/\xsW z)
def FEv (z:wb9) : Prop := zah z\/((F61 z/\F73 z)/\(zSp z/\wkX z))\/((woD z/\zl1 z)/\(wh4 z/\we9 z))\/(F70 z/\wqC z)\/((wnB z/\wy9 z)/\(wh4 z/\we9 z))\/(F88 z/\(wnB z/\wr5 z))
def Vg6 (z:wb9) : Prop := F88 z\/F40 z\/(F94 z/\(wtz z/\we9 z))\/(F87 z/\(wnd z/\we9 z))\/(F92 z/\(zDG z/\we9 z))\/(F84 z/\(ww2 z/\we9 z))\/(F91 z/\(zvP z/\we9 z))\/wkX z
def xuq (z:wb9) : Prop := F33 z\/qye z\/xM8 z\/F64 z
def F1121 (z:wb9) : Prop := zah z\/(F61 z/\wkX z)\/((woD z/\zl1 z)/\(wh4 z/\we9 z))\/(F70 z/\wqC z)\/((F95 z/\wnB z)/\(wy9 z/\(wh4 z/\we9 z)))\/(F88 z/\(wnB z/\wr5 z))
def FEL (z:wb9) : Prop := zEQ z\/F70 z\/zFR z\/(F77 z/\wnd z)\/(F85 z/\wqC z)\/(F88 z/\wr5 z)\/(F81 z/\wtz z)\/F83 z\/F80 z\/F95 z
def F1123 (z:wb9) : Prop := zah z\/zSp z\/((woD z/\zl1 z)/\(wh4 z/\we9 z))\/(F70 z/\zuR z)\/((wnB z/\wy9 z)/\(wh4 z/\we9 z))\/(wnB z/\wr5 z)
def F1124 (z:wb9) : Prop := zah z\/wkX z\/((woD z/\zl1 z)/\(wh4 z/\we9 z))\/(F70 z/\zuR z)\/((wnB z/\wy9 z)/\(wh4 z/\we9 z))\/(wnB z/\wr5 z)
def F1125 (z:wb9) : Prop := zah z\/(F61 z/\(zSp z/\wkX z))\/((woD z/\zl1 z)/\(wh4 z/\(we9 z/\zdx z)))\/(F70 z/\zuR z)\/((wnB z/\wy9 z)/\(wh4 z/\we9 z))\/(wnB z/\wr5 z)
def jJx (z:wb9) : Prop := zah z\/zSp z\/(woD z/\(zl1 z/\zdx z))\/(F70 z/\zuR z)\/(wnB z/\wy9 z)\/(wnB z/\wr5 z)
def F1127 (z:wb9) : Prop := jrX z\/(F22 z/\F25 z)\/(F22 z/\F47 z)
def zmL (z:wb9) : Prop := (F90 z/\ww2 z)\/(qGh z/\wtz z)\/((wt9 z/\wqC z)/\(wh4 z/\we9 z))\/((woD z/\wy9 z)/\(wh4 z/\(we9 z/\zdx z)))\/(F90 z/\wkX z)\/(qGD z/\wnd z)\/zsm z
def zQr (z:wb9) : Prop := ((woD z/\wh4 z)/\(we9 z/\zdx z))\/((qpk z/\wnd z)/\(wh4 z/\we9 z))\/zsm z\/(F68 z/\(F86 z/\wkX z))\/(qo4 z/\ww2 z)
def Fvk (z:wb9) : Prop := ((woD z/\wh4 z)/\(we9 z/\zdx z))\/((qpk z/\wnd z)/\(wh4 z/\we9 z))\/zsm z\/(F68 z/\wkX z)\/(qo4 z/\ww2 z)
def xJ4 (z:wb9) : Prop := zah z\/(zSp z/\wkX z)\/((woD z/\zl1 z)/\(wh4 z/\(we9 z/\zdx z)))\/(F70 z/\zuR z)\/((wnB z/\wy9 z)/\(wh4 z/\we9 z))\/(wnB z/\wr5 z)
def F1132 (z:wb9) : Prop := zah z\/(zSp z/\wkX z)\/((woD z/\zl1 z)/\(wh4 z/\(we9 z/\zdx z)))\/zuR z\/((wnB z/\wy9 z)/\(wh4 z/\we9 z))\/(wnB z/\wr5 z)
def Vie (z:wb9) : Prop := zah z\/(zSp z/\wkX z)\/(woD z/\(zl1 z/\wh4 z))\/(F70 z/\zuR z)\/(wnB z/\(wy9 z/\wh4 z))\/(wnB z/\wr5 z)
def F1134 (z:wb9) : Prop := zah z\/wkX z\/((woD z/\zl1 z)/\(wh4 z/\zdx z))\/(F70 z/\zuR z)\/(wnB z/\(wy9 z/\wh4 z))\/(wnB z/\wr5 z)
def Fx4 (z:wb9) : Prop := (F90 z/\ww2 z)\/(qGh z/\wtz z)\/(wt9 z/\(wqC z/\wh4 z))\/((woD z/\wy9 z)/\(wh4 z/\zdx z))\/(F90 z/\wkX z)\/(qGD z/\wnd z)\/zsm z
end ProximityPrize.SubmissionBinaryLower.uga.Frame
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame.Lift85
open FQ RationalRows ProximityPrize.SubmissionBinaryLower.uga.Frame
private structure znK where
  ok : Bool
  mask : Nat
private def ieq (a b : Int) : Bool :=
  @Int.casesOn (fun _ => Bool) a
    (fun x => @Int.casesOn (fun _ => Bool) b (fun y => Nat.beq x y) (fun _ => false))
    (fun x => @Int.casesOn (fun _ => Bool) b (fun _ => false) (fun y => Nat.beq x y))
private def zBV (mR : Int) (t : Nat -> Int) : E -> znK
  | .k c => ⟨ieq (Int.mul mR c) (Int.neg (t 0)), 1⟩
  | .v i => ⟨Bool.and (Nat.ble i 36) (ieq mR (Int.neg (t (Nat.succ i)))), Nat.shiftLeft 1 (Nat.succ i)⟩
  | .mul c (.v i) =>
    ⟨Bool.and (Nat.ble i 36) (ieq (Int.mul mR c) (Int.neg (t (Nat.succ i)))), Nat.shiftLeft 1 (Nat.succ i)⟩
  | .add a b =>
    @znK.casesOn (fun _ => znK) (zBV mR t a) fun oka ma =>
      @Bool.casesOn (fun _ => znK) oka ⟨false, 0⟩
        (@znK.casesOn (fun _ => znK) (zBV mR t b) fun okb mb =>
          @Bool.casesOn (fun _ => znK) okb ⟨false, 0⟩
            ⟨Nat.beq (Nat.land ma mb) 0, Nat.lor ma mb⟩)
  | _ => ⟨false, 0⟩
private def zx8 (t : Nat -> Int) (mask : Nat) : Nat -> Bool
  | 0 => true
  | j + 1 =>
    @Bool.casesOn (fun _ => Bool)
      (@Bool.casesOn (fun _ => Bool) (Nat.beq (Nat.land (Nat.shiftRight mask j) 1) 0)
        true (ieq (t j) 0))
      false (zx8 t mask j)
private def xnz (mR : Nat) (t : Nat -> Int) (r : R) : Bool :=
  @Bool.casesOn (fun _ => Bool) (Nat.beq mR 0)
    (@R.casesOn (fun _ => Bool) r
      (fun a b =>
        @E.casesOn (fun _ => Bool) b
          (fun _ => false)
          (fun cb =>
            @Bool.casesOn (fun _ => Bool) (ieq cb 0) false
              (@znK.casesOn (fun _ => Bool) (zBV (Int.ofNat mR) t a) fun oka ma =>
                @Bool.casesOn (fun _ => Bool) oka false (zx8 t ma 38)))
          (fun _ _ => false) (fun _ _ => false) (fun _ _ => false) (fun _ _ => false) (fun _ => false))
      (fun _ _ => false) (fun _ _ => false) (fun _ _ => false) (fun _ _ => false))
    false
private noncomputable def xcG (dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds P C eJ eX eT cz : Int)
    (boost useX20 : Bool) : Nat -> Int :=
  let doff : Int := @Int.casesOn (fun _ => Int) da (fun _ => 0) (fun _ => 1)
  let c0  := Int.mul 2 (Int.sub (Int.mul 524288 (Int.add dw dg)) (Int.mul dl P))
  let c1  := Int.mul 2 eJ
  let c2  := Int.mul 2 dp
  let c3  := @Bool.casesOn (fun _ => Int) boost 0 c2
  let c5  := Int.mul 2 dc
  let c6  := Int.mul 2 (Int.add (Int.sub (Int.mul (-2) dk) dr) dw)
  let dao := Int.mul da doff
  let c7  := Int.sub (Int.mul 2 (Int.add (Int.sub (Int.sub (Int.sub (Int.mul (-2) dk) (Int.mul 3 dr)) dw) (Int.mul 2 dao)) (Int.mul 2 dt))) (Int.mul 2 cz)
  let c8  := Int.sub (Int.mul 2 (Int.sub (Int.sub (Int.neg dk) dr) dao)) cz
  let c12 := Int.mul 2 dj
  let c14 := Int.mul 2 C
  let c16 := Int.mul 2 ds
  let c17 := Int.mul 2 eT
  let c19 := dk
  let c23 := Int.mul (-2) dw
  let c24 := Int.mul 2 (Int.add dr de)
  let c26 := Int.mul 2 dr
  let wgz := Int.add (Int.add dw dg) dz
  let c27 := wgz
  let c28 := Int.sub (Int.sub (Int.mul (-2) dr) (Int.mul 4 de)) wgz
  let cda := Int.mul 2 da
  let c29 := @Bool.casesOn (fun _ => Int) useX20 0 cda
  let c30 := Int.mul 2 eX
  let c31 := @Bool.casesOn (fun _ => Int) useX20 (Int.neg cda) 0
  let c32 := Int.mul 2 dn
  let c33 := Int.mul 2 db
  let c34 := Int.mul 2 dv
  let c35 := @Bool.casesOn (fun _ => Int) useX20 cda 0
  let c37 := Int.mul 2 dx
  fun
    | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | 5 => c5 | 6 => c6 | 7 => c7 | 8 => c8
    | 12 => c12 | 14 => c14 | 16 => c16 | 17 => c17 | 19 => c19 | 23 => c23
    | 24 => c24 | 26 => c26 | 27 => c27 | 28 => c28 | 29 => c29 | 30 => c30
    | 31 => c31 | 32 => c32 | 33 => c33 | 34 => c34 | 35 => c35 | 37 => c37
    | _ => 0
def chk (r : R) (mR : Nat) (dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds P C eJ eX eT cz : Int)
    (boost useX20 : Bool) : Bool :=
  xnz mR (xcG dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds P C eJ eX eT cz boost useX20) r
noncomputable def wzN (dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds doff P : Int)
    (zdb zdt zback zδ zR zz zK zU zy zlow zb zv za zj zc zx zS : ℚ) : ℚ :=
  dn*(zlow-zb)+db*zb+dv*zv+dk*(zK/2-2*zdb-zdt)+dr*(zU-zdb-zdt-zδ)+de*zy+
  dw*(524288+zz-zR+zdb-zδ)+da*(za-doff*zdt)+dc*zc+dj*zj+dp*zback+dt*(2*zδ)+
  dg*(524288+zz)+dz*zz+dl*(-(P:ℚ))+dx*zx+ds*zS
section Soundness
private noncomputable def basis (xs : List ℚ) : Nat -> ℚ
  | 0 => 1
  | j + 1 => coord xs j
private noncomputable def zuv (xs : List ℚ) (t : Nat -> Int) : Nat -> ℚ
  | 0 => 0
  | j + 1 => zuv xs t j + (t j : ℚ) * basis xs j
private noncomputable def wpS (xs : List ℚ) (t : Nat -> Int) (mask : Nat) : Nat -> ℚ
  | 0 => 0
  | j + 1 =>
    wpS xs t mask j +
      if Nat.land (Nat.shiftRight mask j) 1 = 1 then (t j : ℚ) * basis xs j else 0
private theorem qjq {a b : Int} (h : ieq a b = true) : a = b := by
  cases a <;> cases b <;> simp [ieq] at h <;> rw [h]
private theorem zr2 (m j : Nat) :
    (Nat.land (Nat.shiftRight m j) 1 = 1) ↔ m.testBit j = true := by
  change ((m >>> j) &&& 1 = 1) ↔ m.testBit j = true
  rw [Nat.testBit, Nat.and_one_is_mod]
  constructor
  · intro h; simp [h]
  · intro h; simp at h; omega
private theorem zfH (xs : List ℚ) (t : Nat -> Int) (k : Nat) :
    ∀ n : Nat, wpS xs t (Nat.shiftLeft 1 k) n = if k < n then (t k : ℚ) * basis xs k else 0 := by
  intro n
  induction n with
  | zero => simp [wpS]
  | succ j ih =>
    simp only [wpS, ih, zr2]
    have htb : (Nat.shiftLeft 1 k).testBit j = decide (k = j) := by
      change (1 <<< k).testBit j = decide (k = j)
      rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
    rw [htb]
    by_cases hkj : k = j
    · subst hkj; simp
    · have hlt : (k < j + 1) ↔ (k < j) := by omega
      simp [hkj, hlt]
private theorem qr6 (xs : List ℚ) (t : Nat -> Int) {m1 m2 : Nat}
    (hdisj : Nat.land m1 m2 = 0) :
    ∀ n : Nat, wpS xs t (Nat.lor m1 m2) n = wpS xs t m1 n + wpS xs t m2 n := by
  intro n
  induction n with
  | zero => simp [wpS]
  | succ j ih =>
    simp only [wpS, ih, zr2]
    have hlor : (Nat.lor m1 m2).testBit j = (m1.testBit j || m2.testBit j) := by
      change (m1 ||| m2).testBit j = _; exact Nat.testBit_or m1 m2 j
    have hand : (m1.testBit j && m2.testBit j) = false := by
      have h0 : (m1 &&& m2).testBit j = false := by
        have : m1 &&& m2 = 0 := hdisj
        rw [this]; exact Nat.zero_testBit j
      rwa [Nat.testBit_and] at h0
    rw [hlor]
    cases hb1 : m1.testBit j <;> cases hb2 : m2.testBit j
    · simp
    · simp; ring
    · simp; ring
    · rw [hb1, hb2] at hand; cases hand
private theorem zCj (xs : List ℚ) (t : Nat -> Int) (mask : Nat) :
    ∀ n : Nat, zx8 t mask n = true -> wpS xs t mask n = zuv xs t n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ j ih =>
    intro h
    unfold zx8 at h
    cases hb : Nat.beq (Nat.land (Nat.shiftRight mask j) 1) 0
    · rw [hb] at h; dsimp only at h
      have h1 : Nat.land (Nat.shiftRight mask j) 1 = 1 := by
        have hlt : Nat.land (Nat.shiftRight mask j) 1 <= 1 := by
          change (mask >>> j) &&& 1 <= 1; rw [Nat.and_one_is_mod]; omega
        have hne : Nat.land (Nat.shiftRight mask j) 1 ≠ 0 := by
          intro hz; rw [hz] at hb; cases hb
        omega
      simp only [wpS, zuv, h1, ↓reduceIte, ih h]
    · rw [hb] at h; dsimp only at h
      cases hz : ieq (t j) 0
      · rw [hz] at h; cases h
      · rw [hz] at h; dsimp only at h
        have ht0 : t j = 0 := qjq hz
        have h0 : Nat.land (Nat.shiftRight mask j) 1 = 0 := Nat.beq_eq.mp hb
        simp only [wpS, zuv, h0, ht0, Int.cast_zero, zero_mul, ih h]
        split <;> simp_all
private theorem quk (xs : List ℚ) (mR : Int) (t : Nat -> Int) :
    ∀ e : E, (zBV mR t e).ok = true ->
      (mR : ℚ) * qval xs e + wpS xs t (zBV mR t e).mask 38 = 0 := by
  intro e
  induction e with
  | k c =>
    intro h
    have heq : Int.mul mR c = Int.neg (t 0) := qjq h
    change (mR : ℚ) * (c : ℚ) + wpS xs t (Nat.shiftLeft 1 0) 38 = 0
    rw [zfH]
    simp only [Nat.zero_lt_succ, ↓reduceIte, basis, mul_one]
    have hq : ((Int.mul mR c : Int) : ℚ) = ((Int.neg (t 0) : Int) : ℚ) := by rw [heq]
    change ((mR * c : Int) : ℚ) = ((-t 0 : Int) : ℚ) at hq
    push_cast at hq; linarith
  | v i =>
    intro h
    simp only [zBV, Bool.and_eq_true, Nat.ble_eq] at h
    have hi : i + 1 < 38 := by omega
    have heq : mR = Int.neg (t (i + 1)) := qjq h.2
    change (mR : ℚ) * coord xs i + wpS xs t (Nat.shiftLeft 1 (i + 1)) 38 = 0
    rw [zfH, if_pos hi]
    simp only [basis]
    have hq : (mR : ℚ) = ((Int.neg (t (i + 1)) : Int) : ℚ) := by rw [heq]
    change (mR : ℚ) = ((-t (i + 1) : Int) : ℚ) at hq
    push_cast at hq; rw [hq]; ring
  | mul c a _ =>
    cases a with
    | v i =>
      intro h
      simp only [zBV, Bool.and_eq_true, Nat.ble_eq] at h
      have hi : i + 1 < 38 := by omega
      have heq : Int.mul mR c = Int.neg (t (i + 1)) := qjq h.2
      change (mR : ℚ) * ((c : ℚ) * coord xs i) + wpS xs t (Nat.shiftLeft 1 (i + 1)) 38 = 0
      rw [zfH, if_pos hi]
      simp only [basis]
      have hq : ((Int.mul mR c : Int) : ℚ) = ((Int.neg (t (i + 1)) : Int) : ℚ) := by rw [heq]
      change ((mR * c : Int) : ℚ) = ((-t (i + 1) : Int) : ℚ) at hq
      push_cast at hq; rw [<- mul_assoc, hq]; ring
    | k _ => intro h; cases h
    | add _ _ => intro h; cases h
    | sub _ _ => intro h; cases h
    | mul _ _ => intro h; cases h
    | mulr _ _ => intro h; cases h
    | neg _ => intro h; cases h
  | add a b iha ihb =>
    intro h
    unfold zBV at h
    cases ha : zBV mR t a with
    | mk oka ma =>
      rw [ha] at h; dsimp only at h
      cases oka
      · cases h
      · dsimp only at h
        cases hb : zBV mR t b with
        | mk okb mb =>
          rw [hb] at h; dsimp only at h
          cases okb
          · cases h
          · dsimp only at h
            have hdisj : Nat.land ma mb = 0 := Nat.beq_eq.mp h
            have hA := iha (by rw [ha])
            have hB := ihb (by rw [hb])
            rw [ha] at hA; rw [hb] at hB; dsimp only at hA hB
            have hmask : (zBV mR t (.add a b)).mask = Nat.lor ma mb := by
              unfold zBV; rw [ha, hb]
            rw [hmask, qr6 xs t hdisj]
            change (mR : ℚ) * (qval xs a + qval xs b) + (wpS xs t ma 38 + wpS xs t mb 38) = 0
            linarith
  | sub _ _ _ _ => intro h; cases h
  | mulr _ _ _ => intro h; cases h
  | neg _ _ => intro h; cases h
private theorem zJV (xs : List ℚ) (mR : Nat) (t : Nat -> Int) (r : R)
    (hc : xnz mR t r = true) (hs : 0 <= zuv xs t 38) : holds xs r := by
  unfold xnz at hc
  cases hm : Nat.beq mR 0
  · rw [hm] at hc; dsimp only at hc
    have hmpos : (0 : ℚ) < (mR : ℚ) := by
      have hne : mR ≠ 0 := fun hz => by rw [hz] at hm; cases hm
      exact_mod_cast Nat.pos_of_ne_zero hne
    cases r with
    | le a b =>
      dsimp only at hc
      cases b with
      | k cb =>
        dsimp only at hc
        cases hcb : ieq cb 0
        · rw [hcb] at hc; cases hc
        · rw [hcb] at hc; dsimp only at hc
          have hcb0 : cb = 0 := qjq hcb
          subst hcb0
          cases hsc : zBV (Int.ofNat mR) t a with
          | mk oka ma =>
            rw [hsc] at hc; dsimp only at hc
            cases oka
            · cases hc
            · dsimp only at hc
              have hse := quk xs (Int.ofNat mR) t a (by rw [hsc])
              rw [hsc] at hse; dsimp only at hse
              rw [zCj xs t ma 38 hc] at hse
              change qval xs a <= (0 : ℚ)
              have hcast : ((Int.ofNat mR : Int) : ℚ) = (mR : ℚ) := by simp
              rw [hcast] at hse
              nlinarith
      | v _ => cases hc
      | add _ _ => cases hc
      | sub _ _ => cases hc
      | mul _ _ => cases hc
      | mulr _ _ => cases hc
      | neg _ => cases hc
    | lt _ _ => cases hc
    | ge _ _ => cases hc
    | gt _ _ => cases hc
    | eq _ _ => cases hc
  · rw [hm] at hc; cases hc
private theorem zRq (z : wb9)
    (dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds P C eJ eX eT cz : Int)
    (boost useX20 : Bool) :
    zuv (coords z) (xcG dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds P C eJ eX eT cz boost useX20) 38 =
      2 * (wzN dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds
            (if da < 0 then 1 else 0) P
            z.db (2*z.dt+z.du) (if boost then z.back+z.boost else z.back)
            z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19)
            (z.x4+z.x5) z.x5 z.x6 (if useX20 then z.x20 else z.x8-z.x27)
            z.joint z.cr z.xr z.sr
          + C*z.mix + eJ*z.JB + eX*z.x23 + eT*z.trial) - cz*(2*z.dt+z.du) := by
  have hoff : (@Int.casesOn (fun _ => Int) da (fun _ => 0) (fun _ => 1)) = (if da < 0 then 1 else 0) := by
    cases da with
    | ofNat m => simp
    | negSucc m => simp [Int.negSucc_lt_zero]
  have hadd : ∀ a b : Int, Int.add a b = a + b := fun _ _ => rfl
  have hsub : ∀ a b : Int, Int.sub a b = a - b := fun _ _ => rfl
  have hmul : ∀ a b : Int, Int.mul a b = a * b := fun _ _ => rfl
  have hneg : ∀ a : Int, Int.neg a = -a := fun _ => rfl
  dsimp only [zuv, basis, coords, coord, xcG, wzN]
  simp only [hadd, hsub, hmul, hneg, hoff]
  cases boost <;> cases useX20 <;> (
    simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_zero, zero_mul, add_zero, zero_add]
    push_cast
    ring)
private theorem wwv {z : wb9} {r : R} {mR : Nat}
    {dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds P C eJ eX eT cz : Int}
    {boost useX20 : Bool}
    (hc : chk r mR dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds P C eJ eX eT cz boost useX20 = true)
    (h : 0 <= wzN dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds
            (if da < 0 then 1 else 0) P
            z.db (2*z.dt+z.du) (if boost then z.back+z.boost else z.back)
            z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19)
            (z.x4+z.x5) z.x5 z.x6 (if useX20 then z.x20 else z.x8-z.x27)
            z.joint z.cr z.xr z.sr
          + C*z.mix + eJ*z.JB + eX*z.x23 + eT*z.trial)
    (hcz : cz * (2*z.dt+z.du) = 0) : holds (coords z) r := by
  apply zJV (coords z) mR _ r hc
  rw [zRq, hcz, sub_zero]
  linarith
end Soundness
theorem lf0 {z : wb9} {r : R} {mR : Nat} {dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds P : Int}
    (hc : chk r mR dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds P 0 0 0 0 0 false false = true)
    (h : 0 <= wzN dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds (if da < 0 then 1 else 0) P
      z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19)
      (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) : holds (coords z) r :=
  wwv hc (by simpa using h) (by simp)
theorem lfC {z : wb9} {r : R} {mR : Nat} {dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds P C : Int}
    (hc : chk r mR dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds P C 0 0 0 0 false false = true)
    (h : 0 <= wzN dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds (if da < 0 then 1 else 0) P
      z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19)
      (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr + C*z.mix) : holds (coords z) r :=
  wwv hc (by simpa using h) (by simp)
theorem lfB {z : wb9} {r : R} {mR : Nat} {dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds P C E : Int}
    (hc : chk r mR dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds P C E 0 0 0 true false = true)
    (h : 0 <= wzN dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds (if da < 0 then 1 else 0) P
      z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19)
      (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr + C*z.mix + E*z.JB) : holds (coords z) r :=
  wwv hc (by simpa using h) (by simp)
theorem lfX {z : wb9} {r : R} {mR : Nat} {dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds P E : Int}
    (hc : chk r mR dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds P 0 0 E 0 0 false false = true)
    (h : 0 <= wzN dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds (if da < 0 then 1 else 0) P
      z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19)
      (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr + E*z.x23) : holds (coords z) r :=
  wwv hc (by simpa using h) (by simp)
theorem FMm {z : wb9} {r : R} {mR : Nat} {dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds P : Int}
    (hc : chk r mR dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds P 0 0 0 0 0 false true = true)
    (ha : z.x20 = z.x8 - z.x27)
    (h : 0 <= wzN dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds (if da < 0 then 1 else 0) P
      z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19)
      (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) : holds (coords z) r :=
  wwv hc (by simpa [ha] using h) (by simp)
theorem VLI {z : wb9} {r : R} {mR : Nat} {dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds P C : Int}
    (hc : chk r mR dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds P C 0 0 0 0 false true = true)
    (ha : z.x20 = z.x8 - z.x27)
    (h : 0 <= wzN dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds (if da < 0 then 1 else 0) P
      z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19)
      (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr + C*z.mix) : holds (coords z) r :=
  wwv hc (by simpa [ha] using h) (by simp)
theorem lfXa {z : wb9} {r : R} {mR : Nat} {dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds P E : Int}
    (hc : chk r mR dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds P 0 0 E 0 0 false true = true)
    (ha : z.x20 = z.x8 - z.x27)
    (h : 0 <= wzN dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds (if da < 0 then 1 else 0) P
      z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19)
      (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr + E*z.x23) : holds (coords z) r :=
  wwv hc (by simpa [ha] using h) (by simp)
theorem FP3 {z : wb9} {r : R} {mR : Nat} {dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds P cz : Int}
    (hc : chk r mR dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds P 0 0 0 0 cz false true = true)
    (ha : z.x20 = z.x8 - z.x27) (hz : 2*z.dt+z.du = 0)
    (h : 0 <= wzN dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds (if da < 0 then 1 else 0) P
      z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19)
      (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) : holds (coords z) r :=
  wwv hc (by simpa [ha] using h) (by rw [hz, mul_zero])
theorem jI5 {z : wb9} {r : R} {mR : Nat} {dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds P C cz : Int}
    (hc : chk r mR dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds P C 0 0 0 cz false true = true)
    (ha : z.x20 = z.x8 - z.x27) (hz : 2*z.dt+z.du = 0)
    (h : 0 <= wzN dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds (if da < 0 then 1 else 0) P
      z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19)
      (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr + C*z.mix) : holds (coords z) r :=
  wwv hc (by simpa [ha] using h) (by rw [hz, mul_zero])
end ProximityPrize.SubmissionBinaryLower.uga.Frame.Lift85
